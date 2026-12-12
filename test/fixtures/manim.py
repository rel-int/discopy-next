"""
The helpers of the tests of manim scenes, see :mod:`discopy.manim`.

A test checks the term of a scene with :func:`assert_script`, which needs no
manim, against control data in ``test/fixtures/manim/``: the code of the
script, written when missing and rewritten when
``discopy.config.OVERRIDE_DOCTEST_IMAGES`` is ``True``. What the term does
not say, what DisCoPy draws at each time of a move, e.g. the numbers of a
simulation, it checks on the mobject data of the scene at sampled times with
:func:`sample`, against the scene it should equal, or against control data
with :func:`assert_frames`.
"""

from pathlib import Path

import numpy as np

from discopy import config

CONTROL = Path(__file__).parent / "manim"
""" The control data of the scenes the tests check. """


def assert_script(rewrite, name: str, **params):
    """
    Check the script of a rewrite, see
    :meth:`~discopy.rewrite.Rewrite.to_script`, against its code at
    ``test/fixtures/manim/<name>.py``, see
    :meth:`~discopy.manim.Script.check`.

    Parameters:
        rewrite : The rewrite, e.g. a step.
        name : The name of the control data.
        params : Passed to :meth:`~discopy.rewrite.Rewrite.to_script`.
    """
    return rewrite.to_script(**params).check(str(CONTROL / f"{name}.py"))


def sample(scene, times) -> list[list[tuple]]:
    """
    The mobject data of the ``animation`` of a scene at each of the
    ``times``, in seconds and in increasing order, with no rendering: for
    each part with points, in the order manim draws them, its points, the
    colours of its stroke and of its fill and its ``z_index``.

    Parameters:
        scene : The scene, e.g. of :meth:`~discopy.rewrite.Rewrite.to_manim`.
        times : The times to sample.
    """
    animation, result = scene.animation, []
    animation._setup_scene(scene)  # pylint: disable=protected-access
    animation.begin()
    for time in times:
        animation.interpolate(min(1., time / animation.run_time))
        result.append([
            (part.points.copy(), part.get_stroke_rgbas().copy(),
             part.get_fill_rgbas().copy(), part.z_index)
            for part in animation.mobject.family_members_with_points()])
    return result


def assert_same_frames(first, second, atol: float = 1e-9):
    """ Two samples of mobject data are equal, up to ``atol``. """
    assert [len(frame) for frame in first] == [len(frame) for frame in second]
    for frame, other in zip(first, second):
        for part, expected in zip(frame, other):
            *arrays, z_index = part
            assert z_index == expected[-1]
            for array, control in zip(arrays, expected):
                np.testing.assert_allclose(array, control, atol=atol)


def assert_frames(scene, name: str, times, atol: float = 1e-6):
    """
    Check the mobject data of a scene at the ``times``, see :func:`sample`,
    against the control data at ``test/fixtures/manim/<name>.npz``, written
    when missing and rewritten when
    ``discopy.config.OVERRIDE_DOCTEST_IMAGES`` is ``True``. For what the
    script of the scene cannot say, e.g. the numbers of a simulation.

    Parameters:
        scene : The scene.
        name : The name of the control data.
        times : The times to sample.
        atol : The absolute tolerance on each number.
    """
    path, frames = CONTROL / f"{name}.npz", sample(scene, times)
    arrays = {
        f"{i}_{j}_{k}": np.asarray(value)
        for i, frame in enumerate(frames) for j, part in enumerate(frame)
        for k, value in enumerate(part)}
    if config.OVERRIDE_DOCTEST_IMAGES or not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        np.savez_compressed(path, times=np.asarray(times), **arrays)
        return
    with np.load(path) as control:
        np.testing.assert_allclose(control["times"], times)
        assert set(control.files) == set(arrays) | {"times"}, (
            f"{path} has other parts than the scene: delete it, or set "
            "discopy.config.OVERRIDE_DOCTEST_IMAGES = True, to write it again.")
        for key, value in arrays.items():
            np.testing.assert_allclose(value, control[key], atol=atol)
