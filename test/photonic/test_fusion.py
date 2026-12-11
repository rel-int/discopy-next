import pytest
from discopy.photonic.modes import DualRail, FusionTypeI, FusionTypeII, Phase, HadamardBS
from discopy.photonic.qubits import Z, Scalar
from discopy.photonic.channel import qmode, bit
from discopy.photonic.classical import PostselectBit, BitControlledGate
from discopy.photonic.modes import Id
from discopy.photonic import channel
import numpy as np

def test_fusion_ii():
    correction = BitControlledGate(
        HadamardBS() >>
        (Phase(0.5) @ qmode) >>
        HadamardBS()
    )

    channel_bell = (
        Z(0, 2) @ Scalar(0.5**0.5) >> DualRail(1) @ DualRail(1)
    )

    teleportation = (
        DualRail(1) @ channel_bell >>
        FusionTypeII() @ qmode**2 >>
        PostselectBit(1) @ correction >>
        DualRail(1).dagger()
    )

    array_teleportation = (teleportation.double().to_tensor().to_quimb()^...).data

    array_id = (
        Id(1) @ Scalar(0.5**0.5)
    ).double().to_tensor().eval().array

    assert np.allclose(array_teleportation, array_id)


def test_fusion_i():
    correction = BitControlledGate(
        Phase(0.5) @ qmode
    )

    spider = (
        DualRail(1) @ DualRail(1) >>
        FusionTypeI() >>
        qmode**2 @ PostselectBit(1) @ bit >>
        qmode @ channel.Swap(qmode, bit) >>
        channel.Swap(qmode, bit) @ qmode >>
        correction >>
        DualRail(1).dagger()
    )

    spider_arr = (spider.double().to_tensor().to_quimb()^...).data
    spider_logical_arr = Z(2, 1).double().to_tensor().eval().array
    assert np.allclose(spider_arr, spider_logical_arr)

@pytest.mark.slow
def test_boosted_fusion_ii():
    """On the four Bell states, ZZ is always read right and XX three times
    out of four: the counts of the optics, read by the box's own function."""
    from itertools import product
    from discopy.photonic.core import diagram, zw
    from discopy.photonic.modes import BoostedFusionTypeII
    from discopy.photonic.utils.misc import occupation_numbers
    read = {"zz": 0, "xx": 0}
    for z, x in product((0, 1), repeat=2):
        rails = [(1, 0, 1 - z, z), (0, 1, z, 1 - z)]
        bell = channel.Channel("Bell", (
            zw.Create(*rails[0]) + zw.Create(*rails[1]) @ diagram.Scalar((-1) ** x)
        ) @ diagram.Scalar(.5 ** .5))
        optics = bell @ BoostedFusionTypeII.ancilla()\
            >> BoostedFusionTypeII.network()
        amplitudes = np.asarray(
            optics.get_kraus().to_path().eval(0).array).ravel()
        for counts, amplitude in zip(occupation_numbers(4, 8), amplitudes):
            if abs(amplitude) < 1e-9:
                continue
            zk, zz, xk, xx = BoostedFusionTypeII.outcome(counts)
            assert zk and zz == z and (not xk or xx == x)
            read["zz"] += abs(amplitude) ** 2 / 4
            read["xx"] += xk * abs(amplitude) ** 2 / 4
    assert np.isclose(read["zz"], 1) and np.isclose(read["xx"], .75)
