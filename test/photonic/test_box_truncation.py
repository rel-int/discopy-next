import numpy as np
import pytest

from discopy.photonic.core.diagram import Box, Id, Spider, Ty, bit, mode


def test_mode_spiders_fuse_before_truncation():
    snake = mode @ Spider(0, 2, mode) >> Spider(2, 0, mode) @ mode
    unit = Spider(0, 1, mode) @ mode >> Spider(2, 1, mode)
    for diagram in (snake, unit):
        assert diagram.to_hypergraph() == Id(mode).to_hypergraph()
        np.testing.assert_array_equal(diagram.to_tensor([4]).eval().array,
                                      np.eye(4))


def test_mode_spider_fusion_does_not_turn_a_box_into_feedback():
    array = np.diag([1, 2, 3])
    f = Box("f", mode, mode, array=array)
    diagram = Spider(1, 2, mode) >> f @ mode >> Spider(2, 1, mode)
    np.testing.assert_array_equal(diagram.to_tensor([3]).eval().array, array)


def test_array_state_infers_dims_from_array_shape():
    """optyx#28: a state (empty dom) with a mode cod wire used to be
    hardcoded to Dim(2) regardless of the array it carries."""
    state = Box("rho", Ty(), mode, array=np.array([1., 0., 0.]))
    tensor_box = state.to_tensor([])
    assert tensor_box.cod == tensor_box.cod.__class__(3)
    assert np.allclose(tensor_box.eval().array, [1., 0., 0.])


def test_array_endomorphism_respects_input_dims():
    """optyx#28 symptom B: dom/cod stayed Dim(2) even when the caller
    asked for a mode wire at a higher cutoff."""
    box = Box("f", mode, mode, array=np.eye(3))
    tensor_box = box.to_tensor([3])
    assert tensor_box.dom == tensor_box.dom.__class__(3)
    assert tensor_box.cod == tensor_box.cod.__class__(3)
    assert np.allclose(tensor_box.eval().array, np.eye(3))


def test_array_bit_wires_stay_at_two():
    state = Box("psi", Ty(), bit, array=np.array([1., 0.]))
    tensor_box = state.to_tensor([])
    assert tensor_box.cod == tensor_box.cod.__class__(2)


def test_array_size_mismatch_raises():
    box = Box("f", mode, mode, array=np.eye(3))
    with pytest.raises(ValueError):
        box.to_tensor([2])


def test_bit_controlled_box_that_adds_a_photon():
    from discopy.photonic.core import zx
    from discopy.photonic.core.zw import Create, W, Id
    from discopy.photonic.core.control import (
        BitControlledBox, PhotonThresholdDetector)
    add = Id(1) @ Create(1) >> W(2).dagger()
    on = Create(1) >> PhotonThresholdDetector()
    for n in (1, 2):
        direct = (Create(n) >> add).to_tensor().eval().array
        controlled = (
            on @ Create(n) >> BitControlledBox(add)).to_tensor().eval().array
        assert controlled.shape == direct.shape
        assert np.allclose(controlled, direct)
        direct = (Create(n) >> add >> W(2)).to_tensor().eval().array
        controlled = (on @ Create(n) >> BitControlledBox(add) >> W(2))\
            .to_tensor().eval().array
        assert controlled.shape == direct.shape
        assert np.allclose(controlled, direct)
        outer = BitControlledBox(
            zx.Z(1, 2) @ Id(1) >> bit @ BitControlledBox(add))
        direct = (on @ Create(n) >> bit @ add).to_tensor().eval().array
        nested = (on @ on @ Create(n) >> outer).to_tensor().eval().array
        assert nested.shape == direct.shape
        assert np.allclose(nested, direct)


def _detections():
    from discopy.photonic.core.zw import Create, W
    from discopy.photonic.core.control import Mod2, PhotonThresholdDetector
    return [
        Create(2) >> PhotonThresholdDetector(),
        Create(3) >> Mod2(),
        Create(2) >> W(2) >> PhotonThresholdDetector() ** 2]


@pytest.mark.parametrize("diagram", _detections())
def test_dagger_of_a_detector_is_the_conjugate_transpose(diagram):
    state = diagram.to_tensor().eval().array
    effect = diagram.dagger().to_tensor().eval().array
    assert np.allclose(effect, state.conj())
