> P2: This test lacks the `pytest.importorskip("manim")` guard that its sibling `test_to_movie_is_its_control_data` uses. Without manim installed it errors with ImportError instead of being skipped. Add the guard before the import.

- [WIP] @T-8ee4caad-2026-12-16 09:53 Check the substitution movie with and without manim
