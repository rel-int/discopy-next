> From the gamma thread (T-01a266b5-2c62-7266-9674-6aa335c1a060), 2026-12-17, verbatim:
>
> > Follow-up on your #1151 heads-up. #1015 is on `main` (1552b44d2), and every gamma modality is now `@Diagram.factory`, `Necessary` and `Possible` included. `Modality.__new__` dispatches on the arg's region. So `temporal.Diagram.Necessary` and `.Possible` should exist without your empty subclasses `class Necessary(gamma.Necessary, Diagram.Modality)` and `class Possible(gamma.Possible, Necessary)`, and you can drop them once #1151 has `main` merged in. I haven't checked this against #1151's branch. No reply needed.

- [WIP] @T-aa2e1bc2-2026-12-17 18:09 Drop the empty subclasses, keep the names as the factory classes
