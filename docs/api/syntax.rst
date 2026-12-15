syntax
======

DisCoPy's mathematical core: a zoo of diagrams, categories and functors.

.. raw:: html
    :file: architecture.html

The diagram shows the syntax, the free categories of each level. Going down
the first two columns adds structure to the tensor: scalars that slide,
braids, twists, symmetry, copies, discards that are natural, then copies and
merges. The ``traced`` column adds a trace from ``traced.monoidal`` down.
Its delay is the identity, so feedback is the trace. The ``closed`` column
adds exponentials and the last column adds duals, i.e. cups and caps.
``traced.closed.monoidal`` adds a trace to ``closed.monoidal``. From
``pivotal`` down, a cap and a cup give the trace at delay zero.

A module extends the one above it in its column, with some exceptions.
``braided`` and ``traced.balanced`` skip ``spacial`` and ``traced.spacial``,
``traced.monoidal`` skips ``traced.cat``, and ``closed.symmetric`` skips
``traced.closed.monoidal``. ``biproduct`` skips ``markov`` and also extends
``comarkov``. Forgetful functors go the other way.

For a delay that need not be the identity, see :mod:`~discopy.feedback`.
From ``pivotal`` down, each module with duals extends the corresponding
level of ``feedback.closed``, e.g. ``pivotal`` extends
``feedback.closed.monoidal`` and ``ribbon`` extends ``feedback.closed.balanced``.
The table also leaves out ``comarkov`` and ``traced.comarkov``, which add
merges where ``copydiscard`` adds copies, ``linear``, which adds a bang,
and ``dataflow``, which adds the head, tail and followed-by of streams.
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
