---
title: From Paper to Proof
marimo-version: 0.23.16
width: full
---

# From the text of a paper to a Lean proof

Four slides for the Rel Int call of 23 December 2026, autoformalising the
autoformalisation: apart from the span of the first slide, drawn by hand and
labelled so, every sentence beside a diagram describes our pipeline, and the
diagram is what Bobcat,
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

Alexis's shape of the pipeline is a span, English ← abstract term → formal,
where the formal side is a Lean statement and a `peirce.gamma` diagram of what
the sentence says. The span is drawn by hand with DisCoPy, not parsed: one
abstract term, copied to its three images, the leg that does not exist yet in
red. The two example sentences are Bobcat's, checked to parse.

```python {.marimo}
from discopy.copydiscard import Box, Diagram, Ty

HEADLINE = ("Diagrams are a sound and complete axiomatisation of first-order"
            " logic")
INFORMAL = "Hadzihasanovic proves the completeness of the ZW calculus"
assert not parse(HEADLINE)[1] and not parse(INFORMAL)[1]

TERM, ENGLISH, LEAN, GAMMA = map(Ty, ("abstract", "English", "Lean", "gamma"))
gamma_leg = Box("gamma", TERM, GAMMA)
gamma_leg.color = "#f2b8b5"
span = (Diagram.copy(TERM, 3) >> Box("concrete", TERM, ENGLISH)
        @ Box("montague", TERM, LEAN) @ gamma_leg).foliation()
with tempfile.TemporaryDirectory() as _tmp:
    _path = Path(_tmp) / "span.svg"
    span.draw(left_to_right=True, path=str(_path), figsize=(6.4, 4.4),
              fontsize=18, fontsize_types=16, margins=(0.12, 0.06))
    span_svg = base64.b64encode(_path.read_bytes()).decode()


def row(leg, image, status):
    mark = "yes" if status == "exists" else "no"
    return (f'<tr><th>{leg}</th><td>{image}</td>'
            f'<td class="{mark}">{status}</td></tr>')


def example(kind, text, rows):
    return (f'<div class="example"><p class="who">{kind}</p>'
            f'<p class="said">{html.escape(text)}</p><table>'
            + "".join(row(*r) for r in rows) + "</table></div>")


goal = f"""
<section id="goal">
<h1>Autoformalisation is a span: English ← abstract term → Lean and
gamma</h1>
<div class="span">
<figure><img alt="One abstract term copied to three legs: concrete to
English, montague to Lean, gamma to a gamma diagram"
src="data:image/svg+xml;base64,{span_svg}">
<figcaption>Hand-built with DisCoPy, not a parse. <span class="no">Red:
does not exist yet.</span> The concrete leg runs one way today: Bobcat
parses English to a term.</figcaption></figure>
<div>
{example("A formal sentence", HEADLINE, [
    ("English", "Bobcat parses it; nothing maps the term back", "one way"),
    ("Lean", "<code>Headline S</code>, proved in <code>discolean</code>",
     "exists"),
    ("gamma", "the claim, its paper, who proves it", "not yet")])}
{example("An informal sentence", INFORMAL, [
    ("English", "Bobcat parses it; nothing maps the term back", "one way"),
    ("Lean", "<code>sorry</code>: nothing to state", "not yet"),
    ("gamma", "who proves what: the content lives here", "not yet")])}
</div>
</div>
<p class="source">Alexis's suggestion. A gamma diagram has a constant for each
Lean object, and records comments, open problems, papers and who proves what
citing whom.</p>
<aside>Each leg is a lexicon, a functor out of one abstract vocabulary
(discopy.lambek.abstract, next#622). Bobcat inverts the English leg, but for
its parses no lexicon maps the term back to English: only next#622's
hand-written lexicon does, for its one sentence. First measure on a real paper,
NPR (arXiv:2505.05306), formulas read as X: Bobcat parsed 1,130 of 1,138
sentences and 1,030 became abstract terms; an agent judged 31 of 40 random
terms right, no person has checked; 326 got a formula printed as Lean, none
checked by Lean, since their words have no Lean definition; 578 mathematical
sentences are not covered and 234 informal ones are shown as sorry. Graph of
the abstract constants:
https://ampcode.com/artifacts/paper-word-graph-ef7e94a8-880f-4d4b-b70e-ee57f04dbc55
Lexicon.parse (next#713) inverts the Lean leg. Today montague sends a term to
a peirce.beta formula, printed as Lean by to_lean. peirce.gamma exists on main,
with completeness results proved in discolean, but montague does not produce
gamma diagrams, gamma has no to_lean, and no lexicon sends a sentence to sorry.
discolean's Audit.lean rejects sorry only in the theorems of Statements and
Monoidal.Rewrite and what they use; a sorry elsewhere in DisCoLean passes, and
lake build only warns. The design note proposes keeping the sorry images in a
second Lean library that DisCoLean never imports, a choice for the team:
https://ampcode.com/artifacts/knowledge-as-gamma-diagrams-48079f27-b3ea-4e74-99e0-c38997dd5d8c</aside>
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
DECK = [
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
<li>It is the headline of DisCoPy's docs. On NPR's 1,138 sentences, Bobcat
parsed 1,130 and 326 were printed as Lean; none is checked by Lean yet.</li>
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
<aside>NPR, the first paper run whole (formulas read as X, pieces under four
words left out): parsed is not parsed correctly, 1,030 of the 1,130 parses
became abstract terms and an agent judged 31 of 40 random ones right, with no
person checking; printed as Lean is not checked by Lean, the 326 statements
using words with no Lean definition. Second route: discopy.lambek.abstract (next#622) prints Lean from a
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
assert parse(DECK[2])[1] and not parse(REWORDED)[1]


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
<div class="suggest">{diagram(DECK[1], (2.9, 3.0), 12)}
<div><p class="who">Alexis suggests</p>{sentence(DECK[1])}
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
<div class="suggest">{diagram(DECK[2], (2.9, 3.0), 12)}
<div><p class="who">Alexis suggests</p>{sentence(DECK[2])}
<p>Reworded, it parses: <i>{html.escape(REWORDED)}</i>.</p>
<p><b>Many-sorted from the start.</b></p></div></div>
{options([
    ("Lean constants in the terms",
     "A new codomain for <code>Lexicon</code>, a Lean constant per word, and "
     "sorts in place of the one sort <code>E</code>."),
    ("Today: <code>Formula.to_lean</code>",
     "Works now; one sort, each word defined in Lean by hand."),
    ("A model writes Lean",
     "Fast; the parse no longer explains the statement."),
])}
</div>
</div>
<p class="source">Suggestions open to disagreement: they become decisions
when the team agrees on the call.</p>
<aside>Many sorts: montague fixes one sort, E = Sort("E"), but peirce.beta
formulas already take many sorts and to_lean prints each as its own Lean type,
so a many-sorted lexicon changes montague, not the logic. next#622's lexicon
has Lean constants for its one sentence. Learning the lexicon from English/Lean pairs is rel-int/wiki#206, a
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
<div class="suggest">{diagram(DECK[3], (2.9, 3.0), 12)}
<div><p class="who">Alexis suggests</p>{sentence(DECK[3])}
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
<div class="suggest">{diagram(DECK[4], (2.9, 3.0), 12)}
<div><p class="who">Alexis suggests</p>{sentence(DECK[4])}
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
.span { display: grid; grid-template-columns: 600px 1fr; gap: 36px;
  min-height: 0; align-items: center; }
.span figcaption { font-size: 17px; color: #555; }
.example { margin-bottom: 18px; }
.example .who { color: #1f5fbf; font-weight: 600; font-size: 17px; }
.example table { border-collapse: collapse; width: 100%; font-size: 18px;
  margin-top: 4px; }
.example th, .example td { text-align: left; vertical-align: top;
  padding: 3px 10px 3px 0; border-top: 1px solid #dededb; }
.example th { width: 80px; }
.yes { color: #1f5fbf; white-space: nowrap; }
.no { color: #b3261e; white-space: nowrap; }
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
