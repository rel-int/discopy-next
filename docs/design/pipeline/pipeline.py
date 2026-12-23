"""
The pipeline from the text of papers to Lean proofs, as one double diagram.

A horizontal wire is one sentence, in one form after another. A vertical wire
is what all sentences and papers share: every square on it reads it and hands
it on, so the diagram composes with itself, one round above the next.

White is on ``main``, yellow is built and waits for its pull request, red
does not exist. The diagram is built by hand: it is not a parse.

    uv run python docs/design/pipeline/pipeline.py [PATH]

``pipeline-automatic.png`` is what this draws. ``pipeline.png`` is the picture
on the slides, whose boxes were placed by hand, by the version of this file at
commit 8fe4c5d07.
"""

import sys

from discopy.double.monoidal import Box, Diagram, Ty, Wire

PENDING, MISSING = "#f0c348", "#f2b8b5"


def sentence(name):
    """ A horizontal wire, one form of a sentence. """
    return Ty(Wire(name, is_horizontal=True))


text, term, english, beta, gamma, statement, proof, sorry = map(sentence, (
    "paper\ntext", "abstract\nterm", "English", "peirce\n.beta",
    "peirce\n.gamma", "Lean\nstatement", "Lean\nproof", "Lean\nsorry"))
treebank, lexicon, library = map(Ty, ("treebank", "lexicon", "Lean\nlibrary"))
unit = Ty()

parse = Box("Bobcat", treebank, treebank, text, term)
flag = Box("LLM flags\nwrong parses\ninfra#305", treebank, treebank,
           color=PENDING)
ask = Box("Gottfried asks\nthe team about\nflagged and\nrandom parses",
          treebank, treebank, color=MISSING)
span = Box("span", unit, unit, term, term @ term @ term,
           draw_as_spider=True, drawing_name="", color="black")
add = Box("LLM adds\nwords", lexicon, lexicon, color=MISSING)
to_beta = Box("montague\n(one sort)", lexicon, lexicon, term, beta)
to_gamma = Box("montague\nto gamma", lexicon, lexicon, term, gamma,
               color=MISSING)
to_english = Box("English\nlexicon\nnext#1333", lexicon, lexicon, term,
                 english, color=PENDING)
to_lean = Box("Formula\n.to_lean", unit, unit, beta, statement)
to_sorry = Box("informal\n↦ sorry", unit, unit, gamma, gamma @ sorry,
               color=MISSING)
prove = Box("LLM proves,\nLean checks", library, unit, statement, proof,
            color=MISSING)
judged = english @ gamma @ sorry @ proof
agent = Box("fresh\ncritical\nagent\njudges", unit, unit, judged, judged,
            color=MISSING)
team = Box("team\njudges\nat next\nmeeting", unit, library, judged,
           judged[1:], color=MISSING)

pipeline = (parse >> flag >> ask) @ span\
    @ (add >> to_beta >> to_gamma >> to_english)\
    @ ((to_lean @ prove) >> to_sorry >> Diagram.id(english)) @ agent @ team

shared = treebank @ lexicon @ library
assert pipeline.sides() == (shared, gamma @ sorry @ proof, shared, text)
assert (pipeline >> pipeline).sides()[0] == shared

if __name__ == "__main__":
    pipeline.draw(
        figsize=(25.6, 14.4), fontsize=18, linewidth=2.5, nodesize=4,
        path=(sys.argv[1:] or ["pipeline-automatic.png"])[0], show=False)
