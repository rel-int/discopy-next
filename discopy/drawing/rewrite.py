"""
Choose the motion of a rewrite step.

.. autosummary::
    :template: function.rst
    :toctree:

    interpolate
"""

from discopy.drawing.braided import as_braid_sliding
from discopy.drawing.planegraph import Drawing
from discopy.rewrite import Step


def interpolate(step: Step, t: float) -> Drawing | None:
    """
    Draw a step at time ``t``, returning ``None`` for a substitution.

    >>> from discopy.monoidal import Box, Ty
    >>> X = Ty("X")
    >>> f = Box("f", X, X)
    >>> assert interpolate(Step("double", f, f >> f), .5) is None
    """
    if step.draw_as_braid_sliding:
        if (slide := as_braid_sliding(step)) is not None:
            return slide.frame(t)
        if (slide := as_braid_sliding(step.dagger())) is not None:
            return slide.frame(1 - t)
    try:
        return step.dom.to_drawing().interpolate(step.cod.to_drawing(), t)
    except ValueError:
        return None
