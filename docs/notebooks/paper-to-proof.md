---
title: From Paper to Proof
marimo-version: 0.23.16
width: full
---

# From the text of a paper to a Lean proof

Five slides for the Rel Int call of 23 December 2026, autoformalising the
autoformalisation, written for [Marp](https://marp.app) with the template of
the weekly meeting decks of
[rel-int/memory](https://github.com/rel-int/memory/blob/main/meetings/weekly/2026-12-21-deck.md).
The slides are four pictures, the span of lexicons, the graph of the words of
one paper, the graph of papers and the concepts they share, and the pipeline,
then Alexis's four questions. Their speaker notes keep the rest: where we
stand, and under each question the decisions the team has to take, with
Alexis's suggestions, open to disagreement. Apart from the span, drawn by hand and labelled so, every
sentence the notebook diagrams describes our pipeline, and the diagram is what
Bobcat, [`discopy.lambek.bobcat`](../_api/discopy.lambek.bobcat.html), gives
when this notebook parses it. A red box is a node of the derivation that
Bobcat built by a rule outside the combinatory rules, which
[`discopy.montague`](../_api/discopy.montague.html) reads as a word called
`rule`: a failure, shown as one.

```python {.marimo}
import base64
import tempfile
from functools import cache
from pathlib import Path

import marimo as mo
import matplotlib.pyplot as plt

from discopy.drawing.backend import Matplotlib
from discopy.lambek.bobcat import Parser
from discopy.montague import Lexicon
```

Bobcat's weights, 1.7 GB, come from the Hugging Face Hub on the first run.

```python {.marimo}
parser = Parser.from_pretrained()
```

`parse` gives the derivation with explicit conjunctions,
[`conjoin`](../_api/discopy.lambek.bobcat.Derivation.html), and the nodes
built by a rule montague does not know; `image` draws a diagram as a PNG data
URI at 200 dots per inch, since Marp takes no SVG data URI, and `figure` the foliation of the categorial diagram of a
sentence, top to bottom, the words in the first row and those nodes in red. The
slides leave the categories off the wires so that the words stay legible on a
shared screen.

```python {.marimo}
def nodes(derivation):
    yield derivation
    for child in derivation.children:
        yield from nodes(child)


@cache
def parse(text):
    derivation = parser.derive(text).conjoin()
    unknown = [node for node in nodes(derivation) if node.rule == "rule"]
    return derivation, unknown


def image(diagram, figsize, **params):
    _, axis = plt.subplots(figsize=figsize, dpi=200, facecolor="white")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "diagram.png"
        diagram.draw(path=str(path), backend=Matplotlib(axis=axis),
                     figsize=figsize, **params)
        data = base64.b64encode(path.read_bytes()).decode()
    return f"data:image/png;base64,{data}"


def figure(text, width, squash=.45):
    foliated = parse(text)[0].to_diagram().foliation()
    for box in foliated.boxes:
        if box.name == "rule":
            box.color = "#f2b8b5"
    drawing = foliated.to_drawing()
    figsize = (drawing.width, drawing.height * squash)
    return f"![w:{width}]({image(foliated, figsize, wire_labels=False)})"
```

## The template

The front matter and the style of the weekly deck of 21 December, as they are,
with one rule added: a diagram is drawn black on white, so the deck inverts it
to white on the black of the template, its red kept red.

```python {.marimo}
TEMPLATE = """---
marp: true
theme: gaia
backgroundColor: #000
paginate: true
size: 16:9
class: split
---

<style>
* {
  text-align: justify;
  color: white;
  font-family: "Montserrat", sans-serif;
  font-weight: 200;
  font-size: 24pt;
}
h1, strong, a {
  color: rgb(190, 40, 40);
  font-weight: bold;
  text-decoration: none;
}
h2, h3 {
  font-weight: bold;
  color: rgb(30, 130, 30);
}
img {
  display: block;
  margin-left: auto;
  margin-right: auto;
}
h1 {
  background-repeat: no-repeat;
  background-position: right;
  background-size: auto 40px;
}
section table thead th {
  background-color: black;
  border-color: black;
  vertical-align: bottom;
}
section table tr:nth-child(odd) {
  background-color: rgb(33, 33, 33);
}
section table td {
  border-width: 0;
}
em {
  color: #ccc;
  font-style: italic;
}

/* Weekly deck: "Said" next to "Did" in two columns */
section.split { columns: 2; column-gap: 44px; }
section.split h1 { column-span: all; }
section.split h3:nth-of-type(2) { break-before: column; }
li { text-align: left; }

/* Paper to proof: diagrams drawn black on white, shown white on black */
img { filter: invert(1) hue-rotate(180deg); }
</style>
"""
SMALL = "<style scoped>* { font-size: 17pt; }</style>"
```

## Slide 1: the goal

Alexis's shape of the pipeline is a span out of the abstract terms, to
English, to Lean and to `peirce`, with a fourth arrow from `peirce` to Lean so
that the triangle of lexicons commutes. Each arrow is a lexicon, named. The
pasting diagrams of
[next#1329](https://github.com/rel-int/discopy-next/pull/1329) would draw it,
but that pull request holds only its plan, so the picture is drawn by hand
with matplotlib, what does not exist yet dashed in red: the direct lexicon
into Lean and the equation of the triangle. The two example sentences are
checked to parse.

```python {.marimo}
HEADLINE = ("Diagrams are a sound and complete axiomatisation of first-order"
            " logic")
INFORMAL = "Hadzihasanovic proves the completeness of the ZW calculus"
assert not parse(HEADLINE)[1] and not parse(INFORMAL)[1]

OPEN = "#8a6a00"
POINTS = {"abstract": (0, 0), "English": (1, 1), "peirce": (1, -1),
          "Lean": (2, 0)}
LEXICONS = [("abstract", "English", "concrete", (-.36, .2),
             "back: #1333 + #1374", False),
            ("abstract", "peirce", "montague", (-.36, -.12),
             "back: #1374", False),
            ("peirce", "Lean", "to_lean", (.36, -.12),
             "both ways: #1385", False),
            ("abstract", "Lean", "Lean lexicon", (0, .13), "#1385", True)]


def commutative():
    figure, axis = plt.subplots(figsize=(12, 6.8), dpi=200,
                                facecolor="white")
    axis.set_xlim(-.25, 2.25)
    axis.set_ylim(-1.2, 1.2)
    axis.axis("off")
    for name, (x, y) in POINTS.items():
        axis.text(x, y, name, ha="center", va="center", fontsize=34)
    for source, target, name, (dx, dy), pending, opened in LEXICONS:
        colour = OPEN if opened else "black"
        axis.annotate("", xy=POINTS[target], xytext=POINTS[source],
                      arrowprops={"arrowstyle": "-|>", "lw": 2.5,
                                  "color": colour, "mutation_scale": 30,
                                  "linestyle": "--" if opened else "-",
                                  "shrinkA": 70, "shrinkB": 55})
        (x0, y0), (x1, y1) = POINTS[source], POINTS[target]
        x, y = (x0 + x1) / 2 + dx, (y0 + y1) / 2 + dy
        axis.text(x, y, name, ha="center", va="center", fontsize=26,
                  color=colour, family="monospace")
        if not opened:
            axis.text(x, y - .13, pending, ha="center", va="center",
                      fontsize=18, color=OPEN)
    axis.text(1, -.36, "=", ha="center", va="center", fontsize=48,
              color=OPEN)
    axis.text(1, -.54, "326 of NPR, #1385", ha="center",
              va="center", fontsize=18, color=OPEN)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "span.png"
        figure.savefig(path, facecolor="white")
        plt.close(figure)
        return base64.b64encode(path.read_bytes()).decode()


span_picture = commutative()

goal = f"""{SMALL}

# Autoformalisation is a span

### English ← abstract → Lean, gamma


*Alexis's suggestion, hand-built with DisCoPy, not a parse. Red: not yet.*

### Two sentences

*Diagrams are a sound and complete axiomatisation of first-order logic*

- Lean: `Headline S`, proved
- gamma: **not yet**

*Hadzihasanovic proves the completeness of the ZW calculus*

- Lean: `sorry`, **not yet**
- gamma holds what it says: **not yet**

Back to English: **built, not merged**, 979 of NPR's 1,130 parses (next#1333)

<!--
The span, drawn by hand: next#1329's pasting module has only its plan, no
code. Black is on main, dark yellow dashed is in an open pull request, none
merged yet. Arrows: concrete, abstract to English, forward in next#1333 (open),
backwards once next#1333 and next#1374 both merge; montague, abstract to
peirce, on main, backwards by Lexicon.preimage in next#1374, approved and
waiting on the names; to_lean, peirce to Lean, on main as a printer, a
lexicon running both ways in next#1385, in review; the Lean lexicon, abstract
to Lean, is montague.Lexicon() >> to_lean in next#1385, and going through
peirce equals going directly on all 326 formulas of NPR. So the triangle
commutes by construction in next#1385, checked on those 326, not on main.
A Lean lexicon into Lean's dependent types of its own exists only
hand-written for one sentence (next#622). Design:
https://ampcode.com/artifacts/two-way-lexicons-design-f89940d8-fc0d-4610-ac7a-af1660107d9d
peirce is beta today: montague does not produce gamma
diagrams. A gamma diagram does reach Lean on main, through its beta diagram
with its worlds on a wire: Believe(p).to_beta().to_formula().to_lean()
prints fun x0 : W => fun x1 : A => ¬(∃ x2 : W, Believe x0 x1 x2 ∧ ¬p x2);
to_formula on a modality directly is refused. For an informal
sentence, the arrow from its gamma diagram to Lean would give sorry.
A gamma diagram has a constant for each Lean object, and records comments,
open problems, papers and who proves what citing whom.
Each leg is a lexicon, a functor out of one abstract vocabulary
(discopy.lambek.abstract, next#622). Bobcat inverts the English leg.
Lexicon.from_categorial (next#1333, open, not merged) builds the lexicon back
to English from categorial parses: on NPR's 1,130 Bobcat parses, with one
lexicon built per parse, 979 give back their exact words in order, 147 come
back in another order and 4 raise an error; one lexicon for the whole paper
raises an error. Those figures use the term of
abstract.Diagram.from_categorial; the word graph's terms come from
montague.to_term, which drops punctuation, so they are not the same terms.
Until next#1333 merges, only next#622's hand-written lexicon maps a term back
to English, for its one sentence. First measure on a real
paper, NPR (arXiv:2505.05306), formulas read as X: Bobcat parsed 1,130 of
1,138 sentences and 1,030 became abstract terms; an agent judged 31 of 40
random lambda terms right, no person has checked; 326 got a formula printed as Lean,
none checked by Lean, since their words have no Lean definition; 578
mathematical sentences are not covered and 234 informal ones are shown as
sorry. Graph of the abstract constants:
https://ampcode.com/artifacts/paper-word-graph-ef7e94a8-880f-4d4b-b70e-ee57f04dbc55
Lexicon.parse (next#713) inverts the Lean leg. Today montague sends a term to
a peirce.beta formula, printed as Lean by to_lean. peirce.gamma exists on main,
with completeness results proved in discolean, but montague does not produce
gamma diagrams, gamma reaches Lean only through to_beta, and no lexicon sends
a sentence to sorry.
discolean's Audit.lean rejects sorry only in the theorems of Statements and
Monoidal.Rewrite and what they use; a sorry elsewhere in DisCoLean passes, and
lake build only warns. The design note proposes keeping the sorry images in a
second Lean library that DisCoLean never imports, a choice for the team:
https://ampcode.com/artifacts/knowledge-as-gamma-diagrams-48079f27-b3ea-4e74-99e0-c38997dd5d8c
-->
"""
```

## Slide 2: the paper as a graph

The slide shows the word graph of a whole paper, *The calculus of
neo-Peircean relations*, from
[rel-int/wiki#286](https://github.com/rel-int/wiki/pull/286): a picture of
the published page, whose live version the slide links to. Its speaker notes
keep the measures of that paper and of the headline below.

The headline of `discopy.peirce.beta` goes through every step. Its Lean
statement is ``Headline`` in `discolean/DisCoLean/Statements/Peirce.lean`,
proved by ``headline`` ([next#1197](https://github.com/rel-int/discopy-next/pull/1197)):
the notebook checks that the statement it prints is that one, word for word,
once the sort of individuals `E` is set to the calculi on diagrams by hand.

```python {.marimo}
PEIRCE = Path("../../discolean/DisCoLean/Statements/Peirce.lean").read_text(
    encoding="utf-8")

derivation, unknown = parse(HEADLINE)
formula, = Lexicon().readings(derivation)
printed = formula.to_lean(ob={"E": "Calculus S"})
_, statement = PEIRCE.split("def Headline (S : Signature) : Prop :=\n")
statement, _ = statement.split("\n\n", 1)
assert not unknown and printed.split() == statement.split()

defined = [line.split()[1] for line in PEIRCE.split("## The headline")[1]
           .split("def Headline")[0].splitlines() if line.startswith("def ")]
raw_unknown = [node for node in nodes(parser.derive(HEADLINE))
               if node.rule == "rule"]
assert raw_unknown and defined[0] == "Calculus"
```

```python {.marimo}
DECK = [
    HEADLINE,
    "We focus on completeness results for diagrammatic languages",
    "Montague compiles parses to lambda terms with Lean constructs as "
    "constants",
    "A fresh agent judges each statement before the team does",
    "Language models add words to the lexicon, then search for proofs"]
clean = sum(not parse(text)[1] for text in DECK)

GRAPH = "https://ampcode.com/artifacts/paper-word-graph-ef7e94a8-880f-4d4b-b70e-ee57f04dbc55"
picture = base64.b64encode(
    Path("../_static/paper-to-proof/word-graph.png").read_bytes()).decode()

graph = f"""{SMALL}
<style scoped>p {{ column-span: all; text-align: center; }}</style>

# One paper as a graph of its words

![w:800](data:image/png;base64,{picture})

A word per node, a line when two words share a sentence. Bobcat's parses: **no person has checked them**. [Live graph]({GRAPH})

<!--
The graph of The calculus of neo-Peircean relations (arXiv:2505.05306), built
by rel-int/wiki#286, as published, with the shape theory, complete,
non-contradictory, henkin selected: a shape is words that are all joined and
share a sentence, here 3 sentences, 1 with a formula. NPR, the whole paper:
1,130 of 1,138 sentences parse; 1,030 become terms, of which an agent judged
31 of 40 right, reading their lambda terms, no person yet; 326 printed as Lean, none checked by Lean; 578
mathematical sentences not covered, 234 informal. The headline, proved: it
prints Headline S word for word, Lean proves it by headline, {len(defined) - 1}
of its words defined in Lean by hand.
Lean proves Headline in CI; Python checks, token by token, that it prints
Headline (next#1197, 16 December); it never runs Lean on what it prints. The
printed statement, with E set to Calculus S by hand:
{printed}
Each word gets its Lean meaning by hand: {len(defined) - 1} definitions in
Peirce.lean, where logic is True and of the identity. Bobcat reads "and" by a
rule montague does not know until conjoin rewrites it; montague has one sort
of individuals. Of the {len(DECK)} sentences diagrammed in this deck, {clean}
parse without an unknown rule. NPR: formulas read as X, pieces under four
words left out; parsed is not parsed correctly, and printed as Lean is not
checked by Lean, the 326 statements using words with no Lean definition.
Second route: discopy.lambek.abstract (next#622) prints Lean from a
hand-written lexicon for "DisCoPy diagrams are the arrows of the free
premonoidal category", proved in English.lean, its universal property a
hand-written template; Lexicon.parse (next#713) reads Lean back to English.
Tommaso's read-back test on 24 statements: judges scored 0.990 on our English
and 1.000 on raw Lean, so it failed its stop test, the statements too easy to
tell the conditions apart; that page is unpushed.
-->
"""
```

## Slide 3: papers as a graph

The same picture one level up: papers as nodes, joined by the concepts they
share, from the paper graph of Selinger's survey and the papers it cites, five of them. The
picture shows the graph alone: the page quotes the survey, whose licence does
not allow reuse, so its sentences stay on the page, which opens for the Rel
Int workspace only.

```python {.marimo}
PAPERS = "https://ampcode.com/artifacts/paper-concept-graph-aebe5b57-eed1-4ad0-aaa3-72359b46b795"
papers_picture = base64.b64encode(
    Path("../_static/paper-to-proof/paper-graph.png").read_bytes()).decode()

papers = f"""{SMALL}

# Papers as a graph of the concepts they share

### The graph

![w:500](data:image/png;base64,{papers_picture})

### What it shows

- Blue arrows are citations, read from the papers' bibliographies; grey lines join papers by the concepts they share, nouns and adjectives a paper uses at least 30 times as often as everyday English, thicker when more
- Clicking an arrow lists the sentences that cite the paper; clicking a line or inside a triangle opens the graph of the concepts those papers share, its lexicons' intersection; "← All papers" goes back. Only Bonchi et al. show their sentences: the other four papers have no open licence. Eleven deep learning papers, on a separate page: https://ampcode.com/artifacts/deep-learning-paper-graph-424bf491-f093-4eb3-b0f4-8b4ab009e5d4
- **No person has checked the parses**: an agent read 40 random terms from the first two papers: 7 wrong in the survey, 9 in NPR
- [Live graph]({PAPERS})

<!--
Built from Selinger's survey of graphical languages and the papers it cites
that are on arXiv: the survey, The calculus of neo-Peircean relations,
Barrett and Westbury 1999, Abramsky and Coecke 2004 and Baez and Dolan 1995,
with 151 concepts shared by two papers or more and five citations among them.
A link to one intersection, the survey with Barrett and Westbury:
https://ampcode.com/artifacts/paper-concept-graph-aebe5b57-eed1-4ad0-aaa3-72359b46b795#Barrett%20%26%20Westbury%201999+Selinger%202009/
The agent's sample of 40 terms per paper covers only the first two. It does not cover the papers that prove the coherence
theorems: most are not on arXiv, and none is in it yet. The page opens for
the Rel Int workspace only, since it quotes the survey.
-->
"""
```

## Slide 4: the pipeline

One `discopy.double` diagram of the whole pipeline, drawn by
[next#1341](https://github.com/rel-int/discopy-next/pull/1341) from
`docs/design/pipeline/pipeline.py` on its branch, filling the slide to its
edges.

```python {.marimo}
PIPELINE = "https://github.com/rel-int/discopy-next/pull/1341"
pipeline_picture = base64.b64encode(
    Path("../_static/paper-to-proof/pipeline.png").read_bytes()).decode()

pipeline = f"""<!-- _class: '' -->
<!-- _paginate: false -->
<style scoped>section {{ padding: 0; display: flex; align-items: center;
justify-content: center; }}</style>

[![h:720](data:image/png;base64,{pipeline_picture})]({PIPELINE})

<!--
One discopy.double diagram, checked to compose and drawn by DisCoPy, built by
hand: not a parse, its box positions chosen by hand. A horizontal wire is one
sentence in its successive forms; a vertical wire is what all sentences and
papers share: the treebank of judged parses, the lexicon, the Lean library.
Top and bottom have the same types, so the diagram composes with itself: one
paper feeds the next. White is on main; yellow is built and waits for the
pull request it names (infra#305, next#1333); red does not exist. The black
node is the span: one abstract term to English, to Lean through peirce.beta,
and to peirce.gamma; the direct arrow from term to Lean of the first slide is
not drawn, being the path through peirce. montague has one sort today;
many-sorted is the plan.
-->
"""
```

## The last slide: the questions

Alexis's four questions, in his words, alone on the slide. The decisions the
team has to take, with his suggestions, open to disagreement, and the
alternatives, are in its speaker notes, each under the question it belongs
to. His own words for decision 2 hit an unknown rule; a rewording parses.

```python {.marimo}
REWORDED = "Montague compiles each parse to a lambda term with Lean constants"
assert parse(DECK[2])[1] and not parse(REWORDED)[1]

QUESTIONS = ["How do we decide what to formalise?",
             "How do we judge the quality of a formalisation?",
             "How do we improve our parser and our lexicons?",
             "How do we distribute the work to a swarm of agents?"]
LIST = "\n".join(f"- {question}" for question in QUESTIONS)
HYPOTHESIS = ("**Hypothesis:** DisCoPy reduces what agents spend, in tokens"
              " and compute, to formalise a body of work. How do we test that"
              " properly?")

questions = f"""<!-- _class: questions -->
<!-- _paginate: false -->
<style scoped>section {{ display: flex; flex-direction: column;
justify-content: center; }} li {{ font-size: 30pt; margin: .3em 0; }}
p {{ font-size: 28pt; text-align: left; margin-top: .8em; padding-top: .6em;
border-top: 2px solid rgb(30, 130, 30); }}</style>

{LIST}

{HYPOTHESIS or ""}

<!--
Suggestions open to disagreement: they become decisions when the team agrees
on the call.

{QUESTIONS[0]}
Alexis: {DECK[1]}. NPR (arXiv:2505.05306, next#1197) and ZW (arXiv:1709.08086,
Thm 5.27, Alex) are proved in discolean, neither from the text of its paper,
so the lexicon may fit the answer. Or a paper we have not proved: the proof
becomes the bottleneck. Mathlib has monoidal categories and string diagrams,
but not premonoidal ones, NPR or ZW. The literature review is
rel-int/wiki#232, open.

{QUESTIONS[1]}
Alexis: {DECK[3]}, in high critical mode: a fresh agent session judges first,
then the team at the next meeting. Planned: Gottfried asks team members on
Slack to judge parses, a mix of those it flags and a uniform sample, built in
its own thread. A verdict, from a person or an agent, is on Bobcat's
derivation written as a categorial term, the lambda term stored beside it. Or it only type-checks: says nothing of meaning. Or Lean
proves it equal to a reference: strongest, needs the reference. Or a person
reads it back in English: Tommaso's read-back test scored 0.990 on our English
and 1.000 on raw Lean, statements too easy to tell apart.

{QUESTIONS[2]}
Montague to Lean. Alexis: {DECK[2]}, many-sorted from the start; reworded so
that it parses: {REWORDED}. Lean constants in the terms needs a new codomain
for Lexicon and a Lean constant per word, as next#622 has for one sentence.
Many sorts: montague fixes one sort, E = Sort("E"); peirce.beta and
peirce.gamma accept many sorts and to_lean prints each as its own Lean type,
but the soundness and completeness proofs in discolean cover one sort, a beta
Model having one carrier X and a gamma Kripke model one domain D, so going
many-sorted reopens them; how a parsed noun phrase gets its sort is not
worked out. Or compile formulas with to_lean: works today, words by hand. Or
a model writes the Lean: nothing explains why. Design note:
https://ampcode.com/artifacts/knowledge-as-gamma-diagrams-48079f27-b3ea-4e74-99e0-c38997dd5d8c
Where models act. Alexis: Bobcat parses each sentence; {DECK[4]}; models
inspect Bobcat's parse and send feedback through the MCP when they judge it
wrong. That MCP is built, not live: mcp.discopy.org lists parse_sentence,
render_diagram and picture_to_discopy, none accepts a correction;
rel-int/infra#305, open, not deployed, adds submit_verdict per parse_id; a
verdict is on the categorial term of Bobcat's derivation, the lambda term
stored beside it. That server change is not live. Or
models only add words to the lexicon: easier to check, slower. Or models only
search for proofs: a person writes each statement. Learning the lexicon from
English/Lean pairs is rel-int/wiki#206, a November brief with a $50 budget,
not started.

{QUESTIONS[3]}
Nothing we have covers it yet: no decision, design or measure on how to split
the work between agents.

Hypothesis, Alexis's, settled: DisCoPy reduces what agents spend, in tokens
and compute, to formalise a body of work. The measure is everything the
agents spend, tokens and compute, failed attempts included. The test compares two swarms of agents,
with and without DisCoPy, both free to use category theory. The swarm
without DisCoPy does not get discolean either, and the parts of discolean
the other swarm uses count towards what it spent. The test design thread is
reworking its proposal around what agents spend; its first result measured
the size of finished code, so it is not evidence about what they spend. Test design:
https://ampcode.com/artifacts/discopy-proof-size-test-fd6e8538-24d7-46d6-b7f3-2cf54e4fa4d7
To show the questions without it, set
HYPOTHESIS = None.
-->
"""
```

## The deck

Four pictures, each as large as it fits, the graphs linked to their live
pages, then the questions. The text of the earlier slides moves to their
speaker notes, so that it is at hand during the call.

```python {.marimo}
def notes(*texts):
    kept = [line for text in texts for line in text.splitlines()
            if not line.startswith("<style") and "](data:" not in line]
    body = "\n".join(kept).replace("<!--", "").replace("-->", "")
    return f"<!--\n{body.strip()}\n-->"


def picture_slide(data, link, *texts):
    picture = f"![h:680](data:image/png;base64,{data})"
    return f"""<!-- _class: '' -->
<!-- _paginate: false -->
<style scoped>section {{ padding: 16px; display: flex;
align-items: center; justify-content: center; }}</style>

{f"[{picture}]({link})" if link else picture}

{notes(*texts)}
"""


slides = [picture_slide(span_picture, None, goal),
          picture_slide(picture, GRAPH, graph),
          picture_slide(papers_picture, PAPERS, papers), pipeline,
          questions]
marp = TEMPLATE + "\n---\n".join(slides)
mo.carousel([mo.md(slide) for slide in slides])
```
