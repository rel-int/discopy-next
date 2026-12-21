> toumix's rulings (live through Puck): #1276 yes, refuse composing terms of two categories, even though every variable then needs a subscript. #1277: fix it. Record both rulings on their issues, do each in its own PR from main, and merge once CI is green, Gottfried approves and no thread is open. Any new public name goes to toumix first.

- [x] #1277: `Testable.enrolled` skips a class its module does not reach by its qualified name, e.g. one defined in a doctest; regression test in `test/testable.py`; matrix unchanged (10,929 cells)
