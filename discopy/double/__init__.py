# -*- coding: utf-8 -*-

"""
Double categories, one module per level of the hierarchy, beginning with
:mod:`~discopy.double.monoidal`, the free double category, then
:mod:`~discopy.double.symmetric`, which adds permutations, and
:mod:`~discopy.double.rigid`, which adds cups and caps.

.. autosummary::
    :template: module.rst
    :toctree: ../_api

    monoidal
    rigid
    symmetric
"""

from discopy.double import monoidal, rigid, symmetric  # noqa: F401
