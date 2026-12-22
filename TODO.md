> blocking: `proptest` fails on ab71499, at `proptest/test_rules.py::test_rule[kraus.Ty.then]`: `TypeError: Ty.strategy() got an unexpected keyword argument 'dom'`

- [WIP] @T-3908ac4a-2026-12-22 00:23 kraus.Ty.strategy takes dom and cod like interaction.Ty, with a test of kraus.Ty.rules["then"] that runs every time
