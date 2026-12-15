# -*- coding: utf-8 -*-

"""
Traced categories, one module per level of :mod:`~discopy.feedback` with
the identity as delay. Feedback is the trace and wait is the identity.

.. autosummary::
    :template: module.rst
    :toctree: ../_api

    cat
    monoidal
    spacial
    balanced
    symmetric
    copydiscard
    comarkov
    biproduct
    closed
"""

from discopy.traced import (  # noqa: F401
    monoidal, cat, spacial, balanced, symmetric, copydiscard, comarkov,
    biproduct, closed)
