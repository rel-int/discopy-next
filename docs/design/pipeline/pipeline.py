"""
The pipeline from the text of papers to Lean proofs, as one double diagram.

A horizontal wire is one sentence, in one form after another. A vertical wire
is what all sentences and papers share: every square on it reads it and hands
it on, so the diagram composes with itself, one round above the next.

White is on ``main``, yellow is built and waits for its pull request, red
does not exist. The diagram is built by hand: it is not a parse.

    uv run python docs/design/pipeline/pipeline.py [PATH]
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

# The left, bottom, right and top of each square, on a page of 1280 by 720.
layout = {}


def square(name, dom, cod, left, right, rectangle, **params):
    """ A square, whose place on the page is kept in ``layout``. """
    box = Box(name, dom, cod, left, right, **params)
    layout[box.inside.boxes[0]] = rectangle
    return box


# The rows, from top to bottom, and where the lanes run in them.
TOP, LEAN, PEIRCE, ENGLISH = (580, 660), (420, 535), (250, 365), (70, 185)

parse = square("Bobcat", treebank, treebank, text, term,
               (72, LEAN[0], 250, TOP[1]))
flag = square("LLM flags\nwrong parses\ninfra#305", treebank, treebank,
              unit, unit, (72, PEIRCE[0], 250, PEIRCE[1]), color=PENDING)
ask = square("Gottfried asks\nthe team about\nflagged and\nrandom parses",
             treebank, treebank, unit, unit, (72, ENGLISH[0], 250, ENGLISH[1]),
             color=MISSING)
span = square("span", unit, unit, term, term @ term @ term,
              (336, ENGLISH[0], 404, LEAN[1]), draw_as_spider=True,
              color="black")
add = square("LLM adds\nwords", lexicon, lexicon, unit, unit,
             (404, TOP[0], 530, TOP[1]), color=MISSING)
to_beta = square("montague\n(one sort)", lexicon, lexicon, term, beta,
                 (404, LEAN[0], 530, LEAN[1]))
to_gamma = square("montague\nto gamma", lexicon, lexicon, term, gamma,
                  (404, PEIRCE[0], 530, PEIRCE[1]), color=MISSING)
to_english = square("English\nlexicon\nnext#1333", lexicon, lexicon, term,
                    english, (404, ENGLISH[0], 530, ENGLISH[1]),
                    color=PENDING)
to_lean = square("Formula\n.to_lean", unit, unit, beta, statement,
                 (612, LEAN[0], 714, LEAN[1]))
to_sorry = square("informal\n↦ sorry", unit, unit, gamma, gamma @ sorry,
                  (612, PEIRCE[0], 714, PEIRCE[1]), color=MISSING)
prove = square("LLM proves,\nLean checks", library, unit, statement, proof,
               (812, LEAN[0], 940, TOP[1]), color=MISSING)
judged = english @ gamma @ sorry @ proof
agent = square("fresh\ncritical\nagent\njudges", unit, unit, judged, judged,
               (1002, ENGLISH[0], 1086, TOP[1]), color=MISSING)
team = square("team\njudges\nat next\nmeeting", unit, library, judged,
              judged[1:], (1108, ENGLISH[0], 1194, TOP[1]), color=MISSING)

pipeline = (parse >> flag >> ask) @ span\
    @ (add >> to_beta >> to_gamma >> to_english)\
    @ ((to_lean @ prove) >> to_sorry >> Diagram.id(english)) @ agent @ team

shared = treebank @ lexicon @ library
assert pipeline.sides() == (shared, gamma @ sorry @ proof, shared, text)
assert (pipeline >> pipeline).sides()[0] == shared

lanes = {proof.inside[0]: sum(LEAN) / 2, sorry.inside[0]: 335,
         gamma.inside[0]: 280, english.inside[0]: sum(ENGLISH) / 2}

if __name__ == "__main__":
    pipeline.draw(
        [layout[box] for box in pipeline.inside.boxes], size=(1280, 720),
        wires=lanes, figsize=(25.6, 14.4), fontsize=28, fontsize_types=26,
        linewidth=3.2, nodesize=4, path=(sys.argv[1:] or ["pipeline.png"])[0],
        show=False)
