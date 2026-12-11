> cubic-dev-ai's review of a57a0035 on #1131:
>
> 1. discopy/traced/closed/symmetric.py:88 [P1] The symmetric traced-closed level inherits the feedback/delayed `Box` and closed constructors because it never defines traced replacements.
> 2. discopy/traced/closed/balanced.py:49 [P1] This balanced traced-closed level never installs the traced object and box classes.
> 3. discopy/traced/__init__.py:68 [P2] `traced.wait` is the feedback term helper, not an identity wait.
> 4. discopy/traced/cat.py:92 [P2] `traced.Box` accepts a nonzero `time_step` from the feedback constructor, but its `delay` is the identity, so `reset()` never clears it. A functor applied to such a box then recurses forever.
> 5. discopy/traced/closed/__init__.py:7 [P3] This docstring claims the traced dual levels sit at `discopy.pivotal`, `discopy.ribbon`, `discopy.compact` and `discopy.frobenius`, but those modules are the feedback-based versions.
> 6. docs/api/syntax.rst:31 [P3] The documentation overstates `discopy.traced` as containing every `feedback` level.
> 7. discopy/traced/closed/symmetric.py:81 [P3] This `Exp` example asserts on the enclosing `Ty`, so it never checks the exponential itself.

- [x] closed.symmetric constructors: check they are traced
- [ ] closed.balanced ob and Box: check they are traced
- [ ] traced.wait: keep or drop
- [ ] reject a nonzero time_step in traced boxes
- [ ] drop the dual levels from traced.closed's docstring
- [ ] say which feedback levels traced has
- [ ] check the Exp itself in the Exp examples
