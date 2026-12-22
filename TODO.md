> blocking: `proptest` fails on ab71499, at `proptest/test_rules.py::test_rule[kraus.Ty.then]`: `TypeError: Ty.strategy() got an unexpected keyword argument 'dom'`

- [x] kraus.Ty.strategy takes dom and cod like interaction.Ty, with a test of kraus.Ty.rules["then"] that runs every time
