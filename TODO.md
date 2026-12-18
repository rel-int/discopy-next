Coding task in the rel-int/discopy-next repo, worktree /home/user/workspace/repos/dn-1202-hypergraph-section on branch amp/1202-hypergraph-section (cut from origin/main 9f70bc113). Do not create other worktrees or touch other directories under /home/user/workspace/repos.

Issue rel-int/discopy-next#1202 (read it and its comment fully: `gh issue view 1202 -R rel-int/discopy-next --comments`): the property `ribbon.Diagram.hypergraph_section` fails: `f.to_hypergraph().to_diagram()` raises AxiomError in `CMap.step` ("cannot sweep past ...") on a diagram whose boxes carry `locations`; with empty locations decoding succeeds. The comment has a shrunk reproduction where only boxes `p` and `q` share a location. The round trip should recover an isomorphic hypergraph.

- [ ] reproduce the shrunk example and find the cause
- [ ] fix the sweep so that the round trip holds
- [ ] regression test, changelog fragment
- [ ] targeted tests, replay of the cell, pflake8, ruff, ty
