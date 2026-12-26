`discopy.montague` gave a parser step that absorbs punctuation the type of its other input even
when the step changes it, e.g. `S[dcl] , → S/S`, so applying the modifier raised `TypeError`
([next#1652](https://github.com/rel-int/discopy-next/pull/1652)).
