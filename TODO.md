> drop the name cut altogether it was never needed
>
> not sure why we need method and name at all, can't we just have the decorator use introspection?

- [x] rule infers the operation it types by introspection: no name= or method=, rules named id, then and tensor
- [x] Lean fields of rules that share an operation's name get the suffix _typed; regenerate ABC.lean and update the hand-written proofs
