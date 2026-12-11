# -*- coding: utf-8 -*-

"""
Traced closed categories, a module for each level of
:mod:`~discopy.feedback.closed` with the delay the identity: their wires
carry no time step and their feedback is the trace. The traced levels with
duals sit under them: :mod:`~discopy.pivotal` under ``monoidal``,
:mod:`~discopy.ribbon` under ``balanced``, :mod:`~discopy.compact` under
``symmetric`` and :mod:`~discopy.frobenius` under ``copydiscard``.

.. autosummary::
    :template: module.rst
    :toctree: ../_api

    monoidal
    balanced
    symmetric
    copydiscard
"""

from discopy.traced.closed import (  # noqa: F401
    monoidal, balanced, symmetric, copydiscard)
