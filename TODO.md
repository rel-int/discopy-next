> In rel-int/discopy-next, duplicate the `discopy/feedback/` subpackage into a `discopy/traced/` subpackage with the same structure (cat, balanced, symmetric, copydiscard, markov, closed/…, and so on), adapted from feedback categories to traced categories. There is already a single module `discopy/traced.py`; decide how it fits, for example by becoming the subpackage's `__init__`, and keep existing imports working. The earlier thread "traced closed hierarchy, diagram first" (T-f1b236df-0311-4ba6-b767-baecae6803f2) worked in this area, so read what it did first.

- [x] traced.py becomes traced/__init__.py, the monoidal level, with the existing imports kept
- [x] one submodule per level of feedback, with the delay the identity
- [ ] the rewrite steps of the traced levels go in a stacked pull request
