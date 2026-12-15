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
second adds one: ``feedback.closed`` adds a delay and a trace to
``closed.monoidal``, and from ``pivotal`` down, the trace at delay zero is a
cap and a cup. A module extends the one above it in its column, except where
it skips one: ``braided`` and ``feedback.balanced`` skip ``spacial`` and
``feedback.spacial``, ``feedback`` skips ``feedback.cat``,
``closed.symmetric`` and ``closed.copydiscard`` skip ``feedback.closed``, and
``biproduct`` skips ``markov``; ``biproduct`` also extends ``comarkov``,
``feedback.closed`` extends ``feedback`` and ``closed.monoidal``, and each
module with duals from ``pivotal`` down extends the level of
``feedback.closed`` with its structure. Forgetful functors between the
categories go the other way. The table leaves out ``comarkov`` and
``feedback.comarkov``, which add merges where ``copydiscard`` adds copies,
``linear``, which adds a bang, ``dataflow``, which adds the head, tail and
followed-by of streams, and ``traced``, whose levels are those of
``feedback`` but its deprecated ``markov`` aliases, with the identity as delay,
so that feedback is the trace. The table also leaves out ``cartesian``, which
makes copying natural in ``markov``, and ``cocartesian``, which makes merging
and noise natural in ``comarkov``.

Each module is pictured by its characteristic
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
    cartesian
    comarkov
    cocartesian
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
