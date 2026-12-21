> toumix's rulings (live through Puck): #1276 yes, refuse composing terms of two categories, even though every variable then needs a subscript. #1277: fix it. Record both rulings on their issues, do each in its own PR from main, and merge once CI is green, Gottfried approves and no thread is open. Any new public name goes to toumix first.

- [x] #1276: `TermBase.__new__` refuses a term part of another category; doctests, `test_term_of_a_subclass` expects the refusal, ADR 2026-12-21, changelog fragment
