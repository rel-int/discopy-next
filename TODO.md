> P2: This assertion does not verify that `cat.category` points at the category definition, so regressions in the generated line anchor can pass unnoticed. Parse the line and assert that it contains `def category(`, as the Arrow assertion does.

- [WIP] @T-008c86f9-2026-12-16 16:52 Check that the re-export links to the category definition.
