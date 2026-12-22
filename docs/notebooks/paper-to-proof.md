---
title: From Paper to Proof
marimo-version: 0.23.16
width: full
---

# From the text of a paper to a Lean proof

Four slides for the Rel Int call of 23 December 2026, autoformalising the
autoformalisation: every sentence beside a diagram on the slides describes
our pipeline, and the diagram is what Bobcat,
[`discopy.lambek.bobcat`](../_api/discopy.lambek.bobcat.html), gives when this
notebook parses it, drawn left to right. A red box is a node of the
derivation that Bobcat built by a rule outside the combinatory rules, which
[`discopy.montague`](../_api/discopy.montague.html) reads as a word called
`rule`: a failure, shown as one. The first two slides are the goal and where we
stand, the last two the decisions the team has to take, with Alexis's
suggestions, open to disagreement.

```python {.marimo}
import base64
import html
import tempfile
from functools import cache
from pathlib import Path

import marimo as mo

from discopy.lambek.bobcat import Parser
from discopy.montague import Lexicon
```

Bobcat's weights, 1.7 GB, come from the Hugging Face Hub on the first run.

```python {.marimo}
parser = Parser.from_pretrained()
```

`parse` gives the derivation with explicit conjunctions,
[`conjoin`](../_api/discopy.lambek.bobcat.Derivation.html), and the nodes
built by a rule montague does not know; `picture` draws the foliation of its
categorial diagram left to right, the words in the first column, with those
nodes in red, at the size in inches it takes on a slide. The slides leave the
categories off the wires so that the words stay legible on a shared screen;
the cell of the first slide prints each word with its category.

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


def picture(derivation, figsize, fontsize=14):
    foliated = derivation.to_diagram().foliation()
    for box in foliated.boxes:
        if box.name == "rule":
            box.color = "#f2b8b5"
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "diagram.svg"
        foliated.draw(left_to_right=True, path=str(path), figsize=figsize,
                      fontsize=fontsize, wire_labels=False, margins=(0.22, 0.04))
        return base64.b64encode(path.read_bytes()).decode()


def sentence(text):
    mark = "bad" if parse(text)[1] else "ok"
    return f'<p class="said {mark}">{html.escape(text)}</p>'


def diagram(text, figsize, fontsize=14):
    return (f'<img alt="Bobcat\'s parse of: {html.escape(text)}" '
            f'src="data:image/svg+xml;base64,'
            f'{picture(parse(text)[0], figsize, fontsize)}">')
```

## Slide 1: the goal

```python {.marimo}
PIPELINE = [
    ("Bobcat parses each sentence of the paper", "discopy.lambek.bobcat"),
    ("Montague reads the parse as a formula", "discopy.montague"),
    ("DisCoPy prints a Lean statement of the formula",
     "Formula.to_lean of discopy.peirce.beta"),
    ("Lean checks the proof of the statement", "discolean/, on Mathlib"),
]
assert not any(parse(text)[1] for text, _ in PIPELINE)
print(*(" ".join(f"{node.word}:{node.cat}" for node in nodes(parse(text)[0])
                 if node.word is not None) for text, _ in PIPELINE), sep="\n")

goal = f"""
<section id="goal">
<h1>The goal: from the text of a paper to a Lean proof of its main
theorem</h1>
<div class="grid4">
{"".join(f'<div class="step"><span class="n">{i}</span>{sentence(text)}'
         f'{diagram(text, (2.7, 3.1))}<small>{html.escape(where)}</small>'
         '</div>' for i, (text, where) in enumerate(PIPELINE, 1))}
</div>
<p class="source">Each diagram is Bobcat's parse of the sentence above it, as
DisCoPy draws it when this notebook runs. Montague reads every one of them.</p>
<aside>Four steps, four sentences. Each step exists in the code today; the
next slide follows one sentence through all four and shows where the chain
breaks.</aside>
</section>
"""
```

## Slide 2: where we stand

The headline of `discopy.peirce.beta` goes through every step. Its Lean
statement is ``Headline`` in `discolean/DisCoLean/Statements/Peirce.lean`,
proved by ``headline`` ([next#1197](https://github.com/rel-int/discopy-next/pull/1197)):
the notebook checks that the statement it prints is that one, word for word,
once the sort of individuals `E` is set to the calculi on diagrams by hand.

```python {.marimo}
HEADLINE = ("Diagrams are a sound and complete axiomatisation of first-order"
            " logic")
PEIRCE = Path("../../discolean/DisCoLean/Statements/Peirce.lean").read_text(
    encoding="utf-8")

derivation, unknown = parse(HEADLINE)
formula, = Lexicon().readings(derivation)
printed = formula.to_lean(ob={"E": "Calculus S"})
_, statement = PEIRCE.split("def Headline (S : Signature) : Prop :=\n")
statement, _ = statement.split("\n\n", 1)
assert not unknown and printed.split() == statement.split()

proof, = [line for line in PEIRCE.splitlines()
          if line.startswith("theorem headline :")]
defined = [line.split()[1] for line in PEIRCE.split("## The headline")[1]
           .split("def Headline")[0].splitlines() if line.startswith("def ")]
raw_unknown = [node for node in nodes(parser.derive(HEADLINE))
               if node.rule == "rule"]
assert raw_unknown and defined[0] == "Calculus"
```

```python {.marimo}
DECK = [text for text, _ in PIPELINE] + [
    HEADLINE,
    "We focus on completeness results for diagrammatic languages",
    "Montague compiles parses to lambda terms with Lean constructs as "
    "constants",
    "A fresh agent judges each statement before the team does",
    "Language models parse every sentence with Bobcat"]
clean = sum(not parse(text)[1] for text in DECK)

stand = f"""
<section id="stand">
<h1>Today one sentence goes all the way, its words defined by hand</h1>
<div class="stand">
<div>{sentence(HEADLINE)}{diagram(HEADLINE, (5.6, 3.2))}</div>
<div class="lean">
<p class="label">DisCoPy prints, with <code>E</code> set to
<code>Calculus S</code> by hand</p>
<pre>{html.escape(printed)}</pre>
<p class="label">Lean proves it in <code>discolean</code>, in CI</p>
<pre>{html.escape(proof)}</pre>
</div>
</div>
<ul class="breaks">
<li>It is the headline of DisCoPy's docs, not a sentence of a paper: no paper
has been parsed whole, and we have no count of how many of a paper's sentences
parse.</li>
<li>Each word gets its Lean meaning by hand: {len(defined) - 1} definitions in
<code>Peirce.lean</code>, where <code>logic</code> is <code>True</code> and
<code>of</code> the identity.</li>
<li>Bobcat reads <i>and</i> by a rule montague does not know until
<code>conjoin</code> rewrites it; montague has one sort of individuals.</li>
<li>Of the {len(DECK)} sentences diagrammed in this deck, {clean} parse
without an unknown rule.</li>
</ul>
<p class="source">Python checks the printed statement against
<code>Headline</code> word for word (next#1197, 16 December).</p>
<aside>Second route: discopy.lambek.abstract (next#622) prints Lean from a
hand-written lexicon for "DisCoPy diagrams are the arrows of the free
premonoidal category", proved in English.lean, its universal property a
hand-written template; Lexicon.parse (next#713) reads Lean back to English.
Tommaso's read-back test on 24 statements: judges scored 0.990 on our English
and 1.000 on raw Lean, so it failed its stop test, the statements too easy to
tell the conditions apart; that page is unpushed.</aside>
</section>
"""
```

## Slides 3 and 4: the decisions

Each decision shows Alexis's suggestion, parsed, then the other options with
what each costs. Alexis's own words for the second one hit an unknown rule,
shown in red; a rewording parses.

```python {.marimo}
REWORDED = "Montague compiles each parse to a lambda term with Lean constants"
assert parse(DECK[6])[1] and not parse(REWORDED)[1]


def options(rows):
    return "<table>" + "".join(
        f"<tr><th>{option}</th><td>{cost}</td></tr>"
        for option, cost in rows) + "</table>"


first = f"""
<section id="first">
<h1>Decide which theorem comes first, and how montague reaches Lean</h1>
<div class="decisions">
<div>
<h2>1. Which paper and theorem first?</h2>
<div class="suggest">{diagram(DECK[5], (2.9, 3.0), 12)}
<div><p class="who">Alexis suggests</p>{sentence(DECK[5])}
<p>Proved in <code>discolean</code>, neither from its paper's text: NPR,
arXiv:2505.05306 (next#1197), and ZW, arXiv:1709.08086 (Alex).</p></div></div>
{options([
    ("Completeness, proof in hand",
     "A reference to check against; we may fit the lexicon to the answer."),
    ("Definitions in Mathlib",
     "No string diagrams or premonoidal categories there; proof to write."),
    ("A new paper", "The proof becomes the bottleneck."),
])}
</div>
<div>
<h2>2. How does montague reach Lean?</h2>
<div class="suggest">{diagram(DECK[6], (2.9, 3.0), 12)}
<div><p class="who">Alexis suggests</p>{sentence(DECK[6])}
<p>Reworded, it parses: <i>{html.escape(REWORDED)}</i>.</p></div></div>
{options([
    ("Lean constants in the terms",
     "<code>Lexicon</code> fixes <code>cod = Syntax</code>: a new codomain, "
     "and a Lean constant per word, as next#622 has for one sentence."),
    ("Today: <code>Formula.to_lean</code>",
     "Works now; one sort, each word defined in Lean by hand."),
    ("A model writes Lean",
     "Fast; the parse no longer explains the statement."),
])}
</div>
</div>
<p class="source">Suggestions open to disagreement: they become decisions
when the team agrees on the call.</p>
<aside>Learning the lexicon from English/Lean pairs is rel-int/wiki#206, a
November brief with a $50 budget, not started. The literature review is
rel-int/wiki#232, open.</aside>
</section>
"""
```

```python {.marimo}
second = f"""
<section id="second">
<h1>Then decide who judges a statement, and where models may act</h1>
<div class="decisions">
<div>
<h2>3. What counts as a correct statement?</h2>
<div class="suggest">{diagram(DECK[7], (2.9, 3.0), 12)}
<div><p class="who">Alexis suggests</p>{sentence(DECK[7])}
<p>A fresh agent in high critical mode, then the team at the next meeting.
<b>Planned:</b> Gottfried asks us on Slack to judge flagged and random
parses.</p></div></div>
{options([
    ("It type-checks", "Cheap; says nothing about what it means."),
    ("Proved equal to a reference",
     "Strongest; needs a reference, which both candidates have."),
    ("English read back",
     "Judges: 0.990 on our English, 1.000 on raw Lean: too easy."),
])}
</div>
<div>
<h2>4. Where may language models act?</h2>
<div class="suggest">{diagram(DECK[8], (2.9, 3.0), 12)}
<div><p class="who">Alexis suggests</p>{sentence(DECK[8])}
<p>Everywhere, if they parse with Bobcat and send the MCP feedback on wrong
parses. <b>Built, not live:</b> CCG by default, the lambda term and
<code>submit_verdict</code> (infra#305).</p></div></div>
{options([
    ("The live MCP",
     "Three tools, pregroup text out; none takes a correction until "
     "infra#305 ships."),
    ("Only lexicon and definitions",
     "Every step checkable; slower, more by hand."),
    ("Only proof search", "Lean checks it; the statement stays by hand."),
])}
</div>
</div>
<p class="source">Suggestions open to disagreement: they become decisions
when the team agrees on the call.</p>
<aside>mcp.discopy.org still lists three tools, parse_sentence,
render_diagram and picture_to_discopy, and none accepts a correction to a
parse. rel-int/infra#305, open and not deployed, makes parse_sentence return
the CCG diagram and the lambda term montague reads, with a parse_id, and adds
submit_verdict, stored per parse.
parse_sentence returns a pregroup diagram as text;
montague reads a Bobcat derivation, a categorial diagram or term, or an
abstract term, so the library's Bobcat is what feeds it today. Gottfried's
Slack review is being built in its own thread.</aside>
</section>
"""
```

## The deck

```python {.marimo}
STYLE = """
main > section { --bg: #ffffff; --text: #17222b; padding: 40px 56px 28px;
  gap: 18px; font-size: 22px; line-height: 1.3; }
section h1 { font-size: 38px; line-height: 1.12; margin: 0; }
section h2 { font-size: 22px; margin: 0 0 6px; }
section p, section ul { margin: 0; }
section code, section pre { font-family: ui-monospace, Menlo, monospace; }
section .source { font-size: 17px; color: #555; }
section small { font-size: 17px; color: #555; }
section img { display: block; max-width: 100%; height: auto; }
.said { font-weight: 600; }
.said.bad { color: #b3261e; }
.grid4 { display: grid; grid-template-columns: repeat(4, 1fr); gap: 28px;
  min-height: 0; }
.step { display: flex; flex-direction: column; gap: 6px; min-height: 0; }
.step .said { min-height: 3.9em; }
.step .n { display: block; width: 32px; height: 32px;
  border-radius: 50%; background: #1f5fbf; color: #fff; text-align: center;
  font-size: 20px; line-height: 32px; font-weight: 600; }
.stand { display: grid; grid-template-columns: 1fr 1fr; gap: 28px;
  min-height: 0; }
.lean pre { font-size: 15px; white-space: pre-wrap; background: #f4f4f3;
  padding: 8px 12px; margin: 4px 0 10px; border-radius: 6px; }
.lean .label { font-size: 18px; color: #555; }
.breaks { padding-left: 24px; font-size: 20px; }
.breaks li::marker { color: #b3261e; }
.decisions { display: grid; grid-template-columns: 1fr 1fr; gap: 36px;
  min-height: 0; font-size: 17px; }
.suggest { border-left: 4px solid #1f5fbf; padding: 4px 0 4px 14px;
  margin-bottom: 8px; display: grid; grid-template-columns: 290px 1fr;
  gap: 14px; }
.suggest p + p { margin-top: 6px; }
.suggest .who { color: #1f5fbf; font-weight: 600; font-size: 16px; }
.decisions table { border-collapse: collapse; width: 100%; }
.decisions th, .decisions td { text-align: left; vertical-align: top;
  padding: 3px 8px 3px 0; border-top: 1px solid #dededb; }
.decisions th { width: 34%; font-weight: 600; }
"""
FRAME = """
section { box-sizing: border-box; width: 1280px; height: 720px;
  display: grid; grid-template-rows: auto 1fr auto; overflow: hidden;
  background: #fff; color: #17222b; font-family: system-ui, sans-serif; }
section > aside { display: none; }
"""
slides = [goal, stand, first, second]
mo.carousel([
    mo.Html(f"<style>{FRAME}{STYLE.replace('main > section', 'section')}"
            f"</style>{slide}") for slide in slides])
```
