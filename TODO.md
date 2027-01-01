Alexis (toumix), relayed by the Space coordinator thread:

> dogfooding: implement the slides as a marimo notebook as natural language sentences parsed into discopy diagrams (left-to-right, with colours and bubbles as needd) for the pipeline, autoformalising the autoformalisation
>
> your four questions sound great, I think it's nice to include my suggestions even if people can disagree
> 1. let's focus on completeness results for diagrammatic languages
> 2. montague compiles to lambda terms with Lean constructs as constants
> 3. correctness is judged first by a fresh agent session with high critical mode, then by the team at the next meeting
> 4. language models allowed everywhere but with the requirement to use bobcat to parse sentences, inspect the result and call the mcp back with feedback for sentences it judges are not correct

> - let's implement quality assurance on the LLM-generated data where Gottfried reviews it and sends some private messages to team members on slack asking them to judge whether a parse is correct (with a mix of the ones it flagged as suspicious and some random uniform sampling)
> - MCP should return CCG diagrams by default but we judge the quality of the parse based on the ACG parse, i.e. the lambda term

- [x] four slides in `docs/notebooks/paper-to-proof.md`, every diagram Bobcat's parse of its sentence, every claim an `assert`
- [ ] Alexis reviews and corrects the deck before the call of 23 December
- [ ] decide whether the notebook belongs in the docs after the call, or in `content/alexis/` on the wiki: it downloads Bobcat's 1.7 GB of weights when the docs build runs it
- [x] `uv run python docs/export_notebooks.py --check paper-to-proof` passes on a Mac with the `lambek` and `notebooks` groups
