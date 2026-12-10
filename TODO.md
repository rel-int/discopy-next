> Handle these doc fixes for the peirce module in rel-int/discopy-next:
>
> 1. In `docs/index.rst`, move `api/peirce` right after `api/lambek`, and move `api/neural` to the last position in the Reference API toctree.
> 2. In `discopy/peirce/__init__.py` (and any other peirce docstrings/examples using it), prefer the syntax `X.exists(lambda x: ...)` instead of `Exists(X)(lambda x: ...)`.
> 3. In `discopy/peirce/alpha.py`, fix the module docstring where it wrongly says "composition is ∃ over the middle wire". There are no wires in alpha: composition is tensor is conjunction in white, and black composition is black tensor is disjunction.

- [WIP] @T-01a25f19-938b-716d-b7e0-ca3495c99771-2026-12-10 08:41 Move api/peirce after api/lambek and api/neural last in docs/index.rst
- [ ] Prefer X.exists / X.forall syntax in discopy/peirce docstrings and examples
- [ ] Fix discopy/peirce/alpha.py module docstring (no wires in alpha)
