syntax
======

DisCoPy's mathematical core: a zoo of diagrams, categories and functors.

.. raw:: html
    :file: architecture.html

The diagram shows the syntax, the free categories of each level. Going down
the first two columns adds structure to the tensor: scalars that slide,
braids, twists, symmetry, copies, discards that are natural, then copies and
merges; going right along a row adds structure to the category: ``feedback`` a
delay and a trace, ``closed`` exponentials, and the last column duals, i.e.
cups and caps. In the last two columns, the first row has no trace and the
second adds one: ``feedback.closed.monoidal`` adds a delay and a trace to
``closed.monoidal``, and from ``pivotal`` down, the trace at delay zero is a
cap and a cup. A module extends the one above it in its column, except where
it skips one: ``braided`` and ``feedback.balanced`` skip ``spacial`` and
``feedback.spacial``, ``feedback.monoidal`` skips ``feedback.cat``,
``closed.symmetric`` and ``closed.copydiscard`` skip
``feedback.closed.monoidal``, and ``biproduct`` skips ``markov``.
``biproduct`` also extends ``comarkov``.
``feedback.closed.monoidal`` extends ``feedback.monoidal`` and
``closed.monoidal``. From ``pivotal`` down, each module with duals extends
the corresponding level of the ``feedback.closed`` package, e.g. ``pivotal``
extends ``feedback.closed.monoidal`` and ``ribbon`` extends
``feedback.closed.balanced``. Forgetful functors go the other way.

The table leaves out ``comarkov`` and
``feedback.comarkov``, which add merges where ``copydiscard`` adds copies,
``linear``, which adds a bang, ``dataflow``, which adds the head, tail and
followed-by of streams, and ``traced``, whose levels are those of
``feedback`` but its deprecated ``markov`` aliases, with the identity as delay,
so that feedback is the trace. Each module is pictured by its characteristic
generator or equation, drawn by the module itself: ``docs/architecture.py``
draws the pictures and writes the table.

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
    traced
    dataflow
    balanced
    symmetric
    copydiscard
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
