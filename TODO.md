# TODO

> `Axiom.canonical` calls the law outside a Hypothesis test, so a law that calls `hypothesis.reject()` emits `HypothesisDeprecationWarning` there. `test_canonical_instances` shows it today with `str_transparency`, which is already on main.
>
> Possible fixes: `canonical` catches the rejection and reports the law as having no canonical instance on those arguments, or the laws check a flag before they reject.

(#1278, fix (a) picked by @gottfried-wilhelm.)

- [ ] `canonical` evaluates the law with the warning of `reject` outside a test ignored, keeping `NotImplemented` for a rejection
- [ ] `test_canonical_instances` turns `HypothesisDeprecationWarning` into an error
- [ ] changelog fragment
