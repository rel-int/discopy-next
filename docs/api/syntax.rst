syntax
======

DisCoPy's mathematical core: a zoo of diagrams, categories and functors.

.. raw:: html
    :file: architecture.html

The diagram shows the syntax, the free categories of each level. Going down
the first two columns adds structure to the tensor: scalars that slide,
braids, twists, symmetry, copies, then copies and merges; going right along a
row adds structure to the category: ``feedback`` a delay and a trace,
``closed`` exponentials, and the last column duals, i.e. cups and caps. In the
last two columns, the first row has no trace and the second adds one:
``feedback.closed`` adds a delay and a trace to ``closed.monoidal``, and from
``pivotal`` down, the trace at delay zero is a cap and a cup. A module imports
the ones above it in its column, except that ``closed.symmetric`` and
``closed.markov`` import ``closed.monoidal`` and not ``feedback.closed``;
``feedback.closed`` imports ``feedback`` and ``closed.monoidal``, and each
module with duals from ``pivotal`` down imports the level of
``feedback.closed`` it extends. Forgetful functors between the categories go
the other way. The table leaves out ``comarkov`` and ``feedback.comarkov``,
which add merges where ``markov`` adds copies, ``linear``, which adds a bang,
and ``dataflow``, which adds the head, tail and followed-by of streams. Each
module is pictured by its characteristic generator or equation, drawn by the
module itself: ``docs/architecture.py`` draws the pictures and writes the
table.

.. currentmodule:: discopy

.. autosummary::
    :template: module.rst
    :toctree: ../_api

    abc
    cat
    monoidal
    spacial
    braided
    feedback
    dataflow
    balanced
    symmetric
    markov
    comarkov
    biproduct
    closed
    linear
    rigid
    pivotal
    ribbon
    compact
    frobenius
    cmap
    hypergraph
    rewrite
