# -*- coding: utf-8 -*-

r"""
A categorial grammar of LaTeX formulae, a prototype: :meth:`Grammar.parse`
gives every reading of a formula as a
:class:`~discopy.lambek.bobcat.Derivation`, and :func:`derive` puts them in
the place of the formulae in Bobcat's derivation of the sentence around them.

A symbol has the category an English word would have. A relation is a
transitive verb, ``(S[dcl]\NP)/NP``, so that ``c \leq d`` is a sentence like
*Alice loves Bob*, and it is also a preposition, ``(NP\NP)/NP``, so that
``n \in N`` is a noun phrase, the *n* that is in *N*, as in *for all n in N*.
The second one reads a chain: ``a \leq b \leq c`` is *a* below the *b* that is
below *c*. The two categories are those of Ganesalingam, `The Language of
Mathematics (2013) <https://doi.org/10.1007/978-3-642-37012-0>`_.

>>> grammar = Grammar()
>>> for cat, trees in grammar.parse(r"c \leq d").items():
...     print(cat, *map(brackets, trees))
NP (c (\leq d))
S[dcl] (c (\leq d))

A symbol also has a level, how tightly it binds. Two operations of the same
level bracket either way, and the formula then has several readings:

>>> print(*map(brackets, grammar.parse(r"a \cup b \cap c")["NP"]))
(a (\cup (b (\cap c)))) ((a (\cup b)) (\cap c))

Summary
-------

.. autosummary::
    :template: class.rst
    :nosignatures:
    :toctree:

    Symbol
    Reading
    Grammar
    FormulaError

.. admonition:: Functions

    .. autosummary::
        :template: function.rst
        :nosignatures:
        :toctree:

        brackets
        macros
        expand
        nest
        splice
        derive
        meaning
"""

from __future__ import annotations

import re
from collections.abc import Collection
from dataclasses import dataclass, field, replace
from itertools import chain, count, product

from discopy.lambek.bobcat import Derivation, Parser, render, structure
from discopy.montague import (
    E, Predicate, Quantifier, coordinator, copula, negation)
from discopy.peirce.beta import Eq, Formula, Prop, Sort

NP, S = "NP", "S[dcl]"
VERB, PREPOSITION = r"(S[dcl]\NP)/NP", r"(NP\NP)/NP"

(SUCH_THAT, SEPARATOR, ENTAILS, BINDER, IMPLIES, OR, AND, NOT, RELATION, COMMA,
 ARROW, SUM, BIG, PRODUCT, JUXTAPOSED, SCRIPT, CLOSED) = range(17)
""" How tightly a symbol binds, from the loosest to the tightest. """

OPENERS = frozenset({"if", "then", "that", "since", "iff", "thus", "hence",
                     "because", "whenever", "when"})
""" Words that a sentence follows, for the ``openers`` of :func:`derive`. """

BRACKETS = {"{": "}", "(": ")", "[": "]", r"\{": r"\}",
            r"\langle": r"\rangle"}
SPACES = re.compile(
    r"\\(?:[,;:! ]|(?:left|right|displaystyle|small|tiny|limits|nolimits"
    r"|qedhere|nonumber)(?![A-Za-z])|(?:label|hspace|vspace|tag|scalebox)\*?"
    r"\s*\{(?:[^{}]|\{[^{}]*\})*\})")


class FormulaError(ValueError):
    """
    A formula the grammar does not read, with the reason.

    >>> Grammar().parse("(a, b")
    Traceback (most recent call last):
    ...
    discopy.lambek.latex.FormulaError: unbalanced brackets
    """


@dataclass(frozen=True)
class Symbol:
    """
    An entry of the lexicon of a :class:`Grammar`.

    Parameters:
        kind : ``"atom"``, ``"function"``, ``"font"``, ``"operation"``,
            ``"relation"``, ``"entailment"``, ``"connective"``,
            ``"negation"``, ``"binder"``, ``"big"``, ``"comma"``,
            ``"stack"`` or ``"diagram"``.
        level : How tightly it binds.
        arity : The number of its arguments in braces.
        square : The number of its arguments in square brackets, each of
            which may be missing.
        signs : How many of them, the first ones, are part of its name, e.g.
            one for ``\\seq[+]``. The others are arguments.

    >>> SYMBOLS[r"\\cup"].level < SYMBOLS[r"\\times"].level
    True
    """
    kind: str
    level: int = CLOSED
    arity: int = 0
    square: int = 0
    signs: int = 0


SYMBOLS = {name: symbol for names, symbol in [
    (r"= \neq \ne < > \leq \le \geq \ge \leqq \lesssim \gtrsim \subseteq "
     r"\subset \supseteq \supset \sqsubseteq \sqsupseteq \in \ni \notin "
     r"\equiv \cong \simeq \sim \approx \Vdash \dashv : := "
     r"\colon \coloneqq \preceq \succeq \mid",
     Symbol("relation", RELATION)),
    (r"\vdash \models", Symbol("entailment", ENTAILS)),
    (r"\to \rightarrow \longrightarrow \mapsto \hookrightarrow \multimap",
     Symbol("operation", ARROW)),
    (r"+ - \cup \cap \sqcup \sqcap \oplus \setminus",
     Symbol("operation", SUM)),
    (r"* / \times \otimes \cdot \circ \bullet \rtimes \ltimes ;",
     Symbol("operation", PRODUCT)),
    (r"\Rightarrow \Leftarrow \Leftrightarrow \implies \iff \text{iff}",
     Symbol("connective", IMPLIES)),
    (r"\vee \lor \text{or}", Symbol("connective", OR)),
    (r"\wedge \land \text{and}", Symbol("connective", AND)),
    (r"\neg \lnot", Symbol("negation", NOT)),
    (r"\forall \exists", Symbol("binder", BINDER)),
    (r"\bigcup \bigcap \bigsqcup \bigotimes \bigoplus \sum \prod",
     Symbol("big", BIG)),
    (r", \quad \qquad", Symbol("comma", SEPARATOR)),
    (r"\mathbb \mathcal \mathbf \mathsf \mathrm \mathtt \mathfrak \mathit "
     r"\mathds \texttt \operatorname \text \textup \mbox",
     Symbol("font", arity=1)),
    (r"\overline \vec \hat \widehat \tilde \widetilde \bar \sqrt",
     Symbol("function", arity=1)),
    (r"\frac", Symbol("function", arity=2)),
    (r"\stackrel", Symbol("stack", arity=2)),
    (r"\tikzfig \begin ARRAY & \\", Symbol("diagram"))]
    for name in names.split()}
""" The symbols of standard LaTeX. """


@dataclass(frozen=True)
class Reading:
    """
    A reading of part of a formula.

    Parameters:
        tree : Its derivation.
        level : How tightly its last symbol binds.
        head : That symbol, empty for a letter or a formula in brackets.
        kind : ``"operator"`` for a symbol that waits for its arguments,
            ``"bracket"`` for a formula in brackets, ``"predicate"`` for a
            letter read as a sentence inside a connective, ``"script"`` for
            a script, ``"stop"`` for a full stop, ``"bare"`` for a symbol
            read as its own name, ``"list"`` for a relation of a list and
            ``""`` otherwise.

    >>> reading, = Grammar().readings(["a", "+", "b"])
    >>> print(reading.cat, reading.level == SUM)
    NP True
    """
    tree: Derivation
    level: int = CLOSED
    head: str = ""
    kind: str = ""

    @property
    def cat(self) -> str:
        """ The category of the derivation. """
        return self.tree.cat


def split(cat: str) -> tuple[str, str, str]:
    r"""
    The slash, the result and the argument of a category, its slash empty if
    it is an atom.

    >>> print(*split(r"(NP\NP)/NP"))
    / NP\NP NP
    """
    parts = structure(cat)
    if not isinstance(parts, tuple):
        return "", cat, ""
    return parts[0], render(parts[1]), render(parts[2])


def leaf(word: str, cat: str) -> Derivation:
    """
    The derivation of a word.

    >>> print(leaf("x", "NP").cat)
    NP
    """
    return Derivation(cat, word=word)


def forward(function: Derivation, argument: Derivation) -> Derivation:
    """
    Forward application.

    >>> print(forward(leaf("f", "NP/NP"), leaf("x", "NP")).cat)
    NP
    """
    return Derivation(split(function.cat)[1], children=(function, argument))


def backward(argument: Derivation, function: Derivation) -> Derivation:
    r"""
    Backward application.

    >>> print(backward(leaf("x", "NP"), leaf("commutes", r"S\NP")).cat)
    S
    """
    return Derivation(split(function.cat)[1], children=(argument, function))


def over(cat: str, *arguments: str) -> str:
    """
    A category that takes arguments on its right, the first one first.

    >>> print(over("NP", "N", "PP"))
    (NP/PP)/N
    """
    for argument in reversed(arguments):
        cat = render(("/", structure(cat), structure(argument)))
    return cat


def brackets(tree: Derivation) -> str:
    """
    The words of a derivation, bracketed as it joins them.

    >>> print(brackets(Grammar().parse("f(x)")["NP"][0]))
    (f (( (x ))))
    """
    if tree.word is not None:
        return tree.word
    inside = " ".join(map(brackets, tree.children))
    return inside if len(tree.children) == 1 else f"({inside})"


def closing(text: str, start: int) -> int:
    """
    The index after the bracket that closes the one at ``start``.

    >>> closing("{a{b}}c", 0)
    6
    """
    left, depth, i = text[start], 0, start
    while i < len(text):
        if text[i] == "\\":
            i += 2
            continue
        depth += (text[i] == left) - (text[i] == BRACKETS[left])
        i += 1
        if depth == 0:
            return i
    raise FormulaError("unbalanced brackets")


def macros(source: str) -> dict[str, tuple[int, str]]:
    r"""
    The macros that a LaTeX source defines with ``\newcommand``, each with the
    number of its arguments and its body.

    >>> macros(r"\newcommand{\dual}[1]{#1^\bot} \newcommand\N{\mathbb{N}}")
    {'\\dual': (1, '#1^\\bot'), '\\N': (0, '\\mathbb{N}')}
    """
    source, result = re.sub(r"(?<!\\)%.*", "", source), {}
    for match in re.finditer(
            r"\\(?:re)?newcommand\*?\s*\{?\s*(\\[A-Za-z]+)\s*\}?\s*"
            r"(?:\[(\d)\])?\s*(?=\{)", source):
        body = source[match.end() + 1:closing(source, match.end()) - 1]
        result[match[1]] = int(match[2] or 0), body.strip()
    return result


def expand(formula: str, definitions: dict[str, tuple[int, str]]) -> str:
    r"""
    A formula with its macros replaced by their bodies.

    >>> print(expand(r"\dual{a} \in \N", {
    ...     r"\dual": (1, r"#1^\bot"), r"\N": (0, r"\mathbb{N}")}))
    {a}^\bot \in \mathbb{N}
    """
    token, start = re.compile(r"\\(?:[A-Za-z]+|.)", re.DOTALL), 0
    for _ in range(1000):
        match = token.search(formula, start)
        if match is None:
            return formula
        if match[0] not in definitions:
            start = match.end()
            continue
        (arity, body), end = definitions[match[0]], match.end()
        for i in range(arity):
            end += len(formula[end:]) - len(formula[end:].lstrip())
            if end >= len(formula):
                raise FormulaError(f"no argument for {match[0]}")
            stop = closing(formula, end) if formula[end] == "{"\
                else re.compile(r"\\[A-Za-z]+|.").match(formula, end).end()
            argument, end = formula[end:stop], stop
            if argument[0] != "{":
                argument = "{" + argument + "}"
            body = body.replace(f"{{#{i + 1}}}", argument)\
                .replace(f"#{i + 1}", argument)
        start = match.start()
        space = " " if re.search(r"\\[A-Za-z]+$", body)\
            and formula[end:end + 1].isalpha() else ""
        formula = formula[:start] + body + space + formula[end:]
    raise FormulaError("a macro that calls itself")


def nest(tokens: list[str]) -> list:
    r"""
    The tokens of a formula as a tree, a pair for each pair of brackets.

    >>> nest(["f", "(", "x", ")"])
    ['f', ('(', ['x'])]
    """
    stack: list = [(None, [])]
    for token in tokens:
        if token in BRACKETS:
            stack.append((token, []))
        elif token in BRACKETS.values():
            left, inside = stack.pop()
            if left is None or BRACKETS[left] != token:
                raise FormulaError("unbalanced brackets")
            stack[-1][1].append((left, inside))
        else:
            stack[-1][1].append(token)
    if len(stack) > 1:
        raise FormulaError("unbalanced brackets")
    return stack[0][1]


def is_empty(node) -> bool:
    """
    Whether a node of :func:`nest` is a pair of braces around nothing.

    >>> print(*map(is_empty, nest(["{", "{", "}", "}", "x"])))
    True False
    """
    return isinstance(node, tuple) and node[0] == "{"\
        and all(map(is_empty, node[1]))


def source(node) -> str:
    """
    The LaTeX of a node of :func:`nest`.

    >>> print(source(("(", ["x", ("{", ["y"])])))
    (x{y})
    """
    if isinstance(node, str):
        return node
    left, inside = node
    return left + "".join(map(source, inside)) + BRACKETS[left]


@dataclass
class Grammar:
    r"""
    A grammar of the formulae of a paper.

    Parameters:
        notation : The symbols of the paper, added to :data:`SYMBOLS`.
        definitions : The macros of the paper, see :func:`macros`, replaced
            by their bodies unless they are in the notation.
        names : The names of several letters, e.g. ``id`` or the index
            ``pq``, upright or not.
        multiply : Whether two terms side by side are multiplied, as in
            ``P v``. Otherwise they are not read.
        most : The number of readings kept for a part of a formula.

    Example
    -------
    >>> grammar = Grammar({r"\seq": Symbol(
    ...     "operation", PRODUCT, square=3, signs=1)})
    >>> tree, = grammar.parse(r"a \seq[+] b \colon X \to Y")["S[dcl]"]
    >>> print(brackets(tree))
    ((a (\seq[+] b)) (\colon (X (\to Y))))
    >>> tree, = Grammar(multiply=True).parse(r"a \circ P v_q")["NP"]
    >>> print(brackets(tree))
    (a (\circ (P (\cdot (v (_ q))))))
    """
    notation: dict[str, Symbol] = field(default_factory=dict)
    definitions: dict[str, tuple[int, str]] = field(default_factory=dict)
    names: tuple[str, ...] = ()
    multiply: bool = False
    most: int = 50

    def __post_init__(self):
        self.symbols = SYMBOLS | self.notation
        self.token = re.compile("|".join(
            [re.escape(x) for x in sorted(self.names, key=len, reverse=True)]
            + [r"\\not\\[A-Za-z]+", r"\\[A-Za-z]+", r"\\.", r"ARRAY",
               r":=", r"\d+(?:\.\d+)?", r"\S"]))

    def tokenise(self, formula: str) -> list[str]:
        r"""
        The tokens of a formula, its macros expanded and its spaces and final
        punctuation dropped.

        >>> print(*Grammar(names=("id", )).tokenise(r"\left( id_X \right)."))
        ( id _ X )
        """
        definitions = {name: body for name, body in self.definitions.items()
                       if name not in self.symbols}
        formula = SPACES.sub(" ", expand(formula, definitions))
        formula = re.sub(r"\\text\{\s*(.*?)\s*\}", r"\\text{\1}", formula)
        formula = re.sub(r"\\text\{([.,;:]?)\}", r"\1", formula)
        word, space = r",|\\text\{\w+\}", r"(?:\\q?quad\s*)+"
        formula = re.sub(rf"({word})\s*{space}", r"\1 ", formula)
        formula = re.sub(rf"{space}(?={word})", " ", formula)
        formula = re.sub(r"(\\q?quad)(\s*\\q?quad)+", r"\1", formula)
        formula = re.sub(r"\\not\s+(?=\\)", r"\\not", formula)
        tokens = self.token.findall(formula)
        while tokens and tokens[-1] in (".", ",", ";", r"\quad", r"\qquad"):
            tokens.pop()
        return tokens

    def parse(self, formula: str) -> dict[str, list[Derivation]]:
        r"""
        The derivations of a formula, by category.

        >>> for cat in Grammar().parse(r"\leq d"):
        ...     print(cat)
        NP\NP
        S[dcl]\NP
        >>> Grammar().parse("fg")
        Traceback (most recent call last):
        ...
        discopy.lambek.latex.FormulaError: no reading
        """
        result: dict[str, list[Derivation]] = {}
        for reading in self.readings(nest(self.tokenise(formula))):
            if reading.kind not in ("predicate", "script", "stop"):
                trees = result.setdefault(reading.cat, [])
                if reading.tree not in trees:
                    trees.append(reading.tree)
        if not result:
            raise FormulaError("no reading")
        whole = {cat: trees for cat, trees in result.items()
                 if cat in (NP, S)}
        return dict(sorted((whole or result).items()))

    def readings(self, nodes: list) -> list[Reading]:
        """ The readings of a list of nodes, by the CKY algorithm. """
        cells = self.elements(nodes)
        if not cells:
            raise FormulaError("empty")
        chart = {(i, i + 1): cell for i, cell in enumerate(cells)}
        for width in range(2, len(cells) + 1):
            for i in range(len(cells) - width + 1):
                chart[i, i + width] = list(dict.fromkeys(
                    reading for j in range(i + 1, i + width)
                    for left in chart[i, j] for right in chart[j, i + width]
                    for reading in combine(left, right)))[:self.most]
        return chart[0, len(cells)]

    def argument(self, nodes: list) -> list[Reading]:
        """
        The readings of an argument, the group in braces or the token at the
        front of the nodes, which it takes off them.
        """
        node = nodes.pop(0)
        inside = node[1] if isinstance(node, tuple) and node[0] in "{["\
            else [node]
        symbol = self.symbols.get(node) if isinstance(node, str) else None
        if symbol is not None:  # e.g. a font takes its own argument
            inside += [nodes.pop(0) for _ in range(symbol.arity) if nodes]
        readings = [replace(x, level=CLOSED, head="", kind="")
                    for x in self.readings(inside) if x.kind != "predicate"]
        return [x for x in readings if x.cat == NP] or readings

    def elements(self, nodes: list) -> list[list[Reading]]:
        """ The readings of each symbol with its arguments and brackets. """
        result: list[list[Reading]] = []
        nodes = list(nodes)
        while nodes:
            node = nodes.pop(0)
            if node == "'" and result:
                self.prime(result)
            elif node in ("_", "^"):
                if not nodes:
                    raise FormulaError("a script with nothing in it")
                if is_empty(nodes[0]):
                    nodes.pop(0)
                    continue
                result.append([Reading(x.tree, SCRIPT, node, "script")
                               for x in self.argument(nodes)])
            elif isinstance(node, tuple):
                if not is_empty(node):
                    result.append(self.group(*node))
            elif node == ".":
                result.append([Reading(leaf(node, "."), kind="stop")])
            else:
                result.append(self.symbol(node, nodes))
        return self.juxtapose(result) if self.multiply else result

    @staticmethod
    def prime(cells: list[list[Reading]]):
        r"""
        Put a prime on the last term, before its scripts: ``x_1'`` is
        ``x'_1``. On a term of several symbols it is a script.

        >>> for formula in ("x_1'", r"\hat x'"):
        ...     print(*map(brackets, Grammar().parse(formula)["NP"]))
        (x' (_ 1))
        ((\hat x) (^ \prime))
        """
        i = len(cells) - 1
        while i > 0 and cells[i] and cells[i][0].kind == "script":
            i -= 1
        if all(x.tree.word for x in cells[i]):
            cells[i] = [replace(x, tree=leaf(f"{x.tree.word}'", x.cat))
                        for x in cells[i]]
        else:
            cells.append([Reading(leaf(r"\prime", NP), SCRIPT, "^", "script")])

    @staticmethod
    def juxtapose(cells: list[list[Reading]]) -> list[list[Reading]]:
        r"""
        The same cells with a product between two terms side by side, unless
        one is a bar or dots: ``|x|`` is no product.

        >>> grammar = Grammar(multiply=True)
        >>> len(grammar.juxtapose(grammar.elements(["x", "y"])))
        3
        """
        def stands(cell: list[Reading], *kinds: str) -> bool:
            return all(x.kind not in ("operator", "stop", *kinds)
                       and x.tree.word not in (
                           "|", r"\|", r"\dots", r"\ldots") for x in cell)
        result: list[list[Reading]] = []
        for cell in cells:
            if result and stands(result[-1])\
                    and stands(cell, "script", "bracket"):
                result.append([Reading(leaf(r"\cdot", PREPOSITION), JUXTAPOSED,
                                       "operation", "operator")])
            result.append(cell)
        return result

    def group(self, left: str, inside: list) -> list[Reading]:
        """ The readings of a formula in brackets. """
        if left == "{":
            cells = self.elements(inside)
            return cells[0] if len(cells) == 1\
                else self.argument([(left, inside)])
        result, right = [], leaf(BRACKETS[left], "RRB")
        inside = [":such that" if left == r"\{" and node in (":", r"\mid", "|")
                  else node for node in inside]
        for x in self.readings(inside):
            if x.kind in ("predicate", "script", "stop"):
                continue
            tree = Derivation(x.cat, children=(x.tree, right))
            if left == "(":
                tree = Derivation(x.cat, children=(leaf(left, "LRB"), tree))
            elif x.cat == NP:
                tree = forward(leaf(left, over(NP, NP)), tree)
            else:
                continue
            result.append(Reading(
                tree, kind="" if left == r"\{" else "bracket"))
        return result

    def symbol(self, token: str, nodes: list) -> list[Reading]:
        """
        The readings of a symbol, which takes its own arguments off the nodes
        that follow it.
        """
        if token == ":such that":
            return [Reading(leaf("|", rf"(NP\NP)/{S}"), SUCH_THAT, token,
                            "operator")]
        symbol = self.symbols.get(
            re.sub(r"^\\not(?=\\)", "", token), Symbol("atom"))
        if symbol.kind == "diagram":
            raise FormulaError(
                "a table" if token in ("ARRAY", "&", r"\\") else "a diagram")
        word, square = token, []
        if token in self.notation:
            while len(square) < symbol.square and nodes and isinstance(
                    nodes[0], tuple) and nodes[0][0] == "[":
                square.append(nodes.pop(0))
            word += "".join(map(source, square[:symbol.signs]))
            square = [x for x in square[symbol.signs:] if x[1]]
        if len(nodes) < symbol.arity:
            raise FormulaError(f"no argument for {token}")
        groups = [nodes.pop(0) for _ in range(symbol.arity)]
        if symbol.kind == "font":
            word += "".join(source(x) if isinstance(x, tuple)
                            else "{" + x + "}" for x in groups)
            symbol = self.symbols.get(word, Symbol("atom"))
            if token in (r"\text", r"\textup", r"\mbox")\
                    and symbol.kind == "atom"\
                    and word[len(token) + 1:-1] not in self.names\
                    and re.search("[A-Za-z]{2}", word[len(token):]):
                raise FormulaError("English in the formula")
        elif symbol.kind == "stack":
            top, base = (source(x).strip("{}") for x in groups)
            word, symbol = rf"\stackrel{{{top}}}{{{base}}}", self.symbols.get(
                base, Symbol("atom"))
            token = base
        elif symbol.kind in ("atom", "function"):
            square = square + groups
        else:
            square = square + groups
            if square:  # an operation written in front of its arguments
                symbol = Symbol("function", arity=len(square))
        if symbol.kind in ("atom", "function"):
            return self.apply(word, NP, [
                self.argument([node]) for node in square]) + (
                [] if square else [Reading(leaf(word, S), kind="predicate")])
        scripts, arguments = "", []
        while nodes and nodes[0] in ("_", "^") and len(nodes) > 1:
            script = nodes.pop(0)
            if is_empty(nodes[0]):
                nodes.pop(0)
                continue
            scripts += script
            arguments.append(self.argument(nodes))
        word += scripts
        result = [] if symbol.kind == "comma"\
            else [replace(x, kind="bare")
                  for x in self.apply(word, NP, arguments)]
        cats = {"operation": [PREPOSITION],
                "relation": [VERB, PREPOSITION],
                "entailment": [rf"({S}\NP)/{S}", rf"({S}\{S})/{S}"],
                "connective": [rf"({S}\{S})/{S}"],
                "negation": [over(S, S)], "binder": [over(S, NP, S)],
                "big": [over(NP, NP)],
                "comma": [PREPOSITION, rf"({S}\{S})/{S}"]}[symbol.kind]
        if word == "-":
            cats = cats + [over(NP, NP)]
        for cat in cats:
            result += [Reading(x.tree, symbol.level, symbol.kind + token,
                               "operator")
                       for x in self.apply(word, cat, arguments)]
        return result

    @staticmethod
    def apply(word: str, cat: str, cells: list[list[Reading]]
              ) -> list[Reading]:
        """
        The readings of a word of a category applied to its arguments, each
        given by its readings.
        """
        result = []
        for arguments in product(*cells):
            tree = leaf(word, over(cat, *(x.cat for x in arguments)))
            for x in arguments:
                tree = forward(tree, x.tree)
            result.append(Reading(tree))
        return result


def fits(function: Reading, x: Reading, right: bool) -> bool:
    """
    Whether an argument binds tightly enough for the symbol that takes it, on
    its right or on its left.

    >>> plus = Reading(leaf("+", PREPOSITION), SUM, "+", "operator")
    >>> total = Reading(leaf("a + b", "NP"), SUM, "+")
    >>> print(fits(plus, total, right=False), fits(plus, total, right=True))
    True False
    """
    kind = function.head
    level = function.level
    prefix = x.cat == S and x.level in (BINDER, NOT) or x.level == BIG
    if kind.startswith("relation"):
        return x.level > COMMA or (
            x.level == RELATION and x.kind != "list" if right
            else x.level == COMMA)
    if kind.startswith("comma") and x.cat == NP:
        return x.level > COMMA or x.level == RELATION if right\
            else x.level in (RELATION, SEPARATOR) if level == RELATION\
            else x.level >= COMMA
    if kind.startswith("comma"):
        return x.kind != "predicate" and x.level > SEPARATOR\
            or not right and x.level == SEPARATOR
    if kind == ":such that":
        return x.level > SUCH_THAT
    if kind.startswith("entailment"):
        return x.level > ENTAILS and (right or x.kind != "predicate")
    if kind.startswith("binder"):
        return x.level >= (BINDER if x.cat == S else SEPARATOR)
    if kind.startswith(("negation", "big")):
        return x.level >= level
    if x.level != level:
        return x.level > level or right and prefix
    first = right if level in (ARROW, IMPLIES) else not right
    return first or x.head != function.head


def combine(x: Reading, y: Reading) -> list[Reading]:
    """
    The readings of two parts of a formula side by side: a term applied to a
    bracket or with a script, or a symbol applied to an argument.

    >>> x, script = Reading(leaf("x", "NP")), Reading(
    ...     leaf("2", "NP"), SCRIPT, "^", "script")
    >>> print(*(brackets(reading.tree) for reading in combine(x, script)))
    (x (^ 2))
    """
    if y.kind == "script" and x.kind not in ("operator", "script")\
            and x.level >= SCRIPT:
        script = leaf(y.head, rf"({x.cat}\{x.cat})/{y.cat}")
        return [Reading(backward(x.tree, forward(script, y.tree)), SCRIPT,
                        kind="" if x.kind == "bracket" else x.kind)]
    if x.cat == over(S, S) and x.tree.word is None\
            and y.tree.word in (".", ","):
        stop = leaf(y.tree.word, y.tree.word)
        return [replace(x, tree=Derivation(x.cat, children=(x.tree, stop)))]
    if {"script", "stop"} & {x.kind, y.kind}:
        return []
    if y.kind == "bracket" and x.cat == NP and x.level >= SCRIPT\
            and x.kind not in ("bare", "operator") and y.cat == NP:
        return [Reading(forward(recast(x.tree, over(cat, NP)), y.tree),
                        SCRIPT, kind=kind)
                for cat, kind in ((NP, ""), (S, "predicate"))]
    result = []
    slash, _, argument = split(x.cat)
    if x.kind == "operator" and slash == "/" and y.kind != "operator"\
            and argument == y.cat and fits(x, y, True):
        tree = forward(x.tree, y.tree)
        done = not split(tree.cat)[0]
        result.append(settle(replace(
            x, tree=tree, kind="" if done else "operator"), y))
    slash, _, argument = split(y.cat)
    if y.kind == "operator" and slash == "\\" and x.kind != "operator"\
            and argument == x.cat and fits(y, x, False):
        result.append(settle(replace(
            y, tree=backward(x.tree, y.tree), kind=""), x))
    return result


def settle(result: Reading, argument: Reading) -> Reading:
    """
    The reading with the level of a comma: a list of terms binds tighter than
    a relation, unless one of them is itself a relation, *x in X, y in Y*. A
    relation of a list, *x, y in X*, is of kind ``"list"``.

    >>> x = Reading(leaf("x", "NP"))
    >>> pair = Reading(leaf("x, y", "NP"), SEPARATOR, "comma,")
    >>> print(settle(pair, x).level == COMMA)
    True
    """
    if result.level == RELATION and not result.kind\
            and argument.level == COMMA:
        return replace(result, kind="list")
    if not result.head.startswith("comma") or NP not in result.cat:
        return result
    loose = argument.level <= RELATION or result.level == RELATION
    return replace(result, level=RELATION if loose and result.kind
                   else SEPARATOR if loose else COMMA)


def recast(tree: Derivation, cat: str, depth: int = 0) -> Derivation:
    r"""
    A derivation with another category once its last symbol has taken its
    ``depth`` arguments, e.g. ``NP/NP`` for a term that is applied to another.

    >>> tree, = Grammar().parse("f_1")["NP"]
    >>> print(recast(tree, "NP/NP").children[1].children[0].cat)
    ((NP/NP)\NP)/NP
    """
    def replaced(old: str, depth: int) -> str:
        slash, target, argument = split(old)
        return cat if depth == 0 else render((
            slash, structure(replaced(target, depth - 1)),
            structure(argument)))
    result = replaced(tree.cat, depth)
    if tree.word is not None:
        return replace(tree, cat=result)
    left, right = tree.children
    if left.cat == "LRB":
        children = left, recast(right, cat, depth)
    elif right.cat == "RRB":
        children = recast(left, cat, depth), right
    elif split(left.cat)[::2] == ("/", right.cat):
        children = recast(left, cat, depth + 1), right
    else:
        children = left, recast(right, cat, depth + 1)
    return replace(tree, cat=result, children=children)


def splice(tree: Derivation, formulae: dict[int, dict[str, list[Derivation]]]
           ) -> Derivation:
    r"""
    Bobcat's derivation of a sentence with the first reading of each formula
    in the place of the word that stood for it.

    A formula in the place of a sentence is read as one. In the place of a
    noun phrase, or of any word Bobcat makes a noun phrase of, it is a noun
    phrase. In the place of a noun or of its modifier, e.g. *the theory T*,
    a unary rule ``u`` takes the noun phrase to that category. A formula that
    is only ever a sentence, e.g. an implication, becomes a noun phrase by the
    same rule, *the claim that*. Anywhere else the word stays as it is.

    Parameters:
        tree : The derivation of the sentence.
        formulae : The readings of the formulae, see :meth:`Grammar.parse`,
            keyed by the position of their word.

    >>> tree = Derivation("S[dcl]", children=(
    ...     Derivation("NP", children=(Derivation("N", word="X"), )),
    ...     Derivation(r"S[dcl]\NP", word="commutes")))
    >>> tree = splice(tree, {0: Grammar().parse(r"f \otimes g")})
    >>> print(brackets(tree), tree.children[0].cat)
    ((f (\otimes g)) commutes) NP
    """
    position = count()

    def visit(node: Derivation) -> Derivation:
        leaf = node.children[0] if len(node.children) == 1\
            and node.cat == NP else node
        if leaf.word is None:
            return replace(node, children=tuple(map(visit, node.children)))
        readings = formulae.get(next(position), {})
        if node.cat.startswith("S[") and S in readings:
            return readings[S][0]
        if not {NP, S} & set(readings) or node.cat not in (
                NP, "N", r"N\N", r"NP\NP"):
            return node
        noun = readings[NP][0] if NP in readings\
            else Derivation(NP, children=(readings[S][0], ))
        return noun if node.cat == NP\
            else Derivation(node.cat, node.score, children=(noun, ))
    return visit(tree)


def best(*lists) -> list[tuple[str, float]]:
    """
    The labels of several lists with the best score of each.

    >>> print(best([("N", -2.), ("NP", -1.)], [("N", -.5)]))
    [('N', -0.5), ('NP', -1.0)]
    """
    scores: dict[str, float] = {}
    for label, score in chain(*lists):
        scores[label] = max(score, scores.get(label, score))
    return sorted(scores.items(), key=lambda item: -item[1])


def derive(parser: Parser, words: list[str],
           formulae: dict[int, dict[str, list[Derivation]]],
           openers: Collection[str] = ()) -> Derivation | None:
    r"""
    Bobcat's derivation of a sentence with formulae in it, each formula read
    as :func:`splice` does, ``None`` if there is none.

    Bobcat reads the word ``X`` for each formula. A formula with a reading as
    a sentence may be one for Bobcat too, for the score it gives *X holds* in
    its place: the parser scores both sentences, and each word and each span
    keeps the better score of the two.

    Parameters:
        parser : The parser, see
            :meth:`~discopy.lambek.bobcat.Parser.from_pretrained`.
        words : The words of the sentence, any word for a formula with a
            reading and ``X`` for one without.
        formulae : The readings of the formulae, see :meth:`Grammar.parse`,
            keyed by the position of their word.
        openers : The words, in lower case, after which a formula that can be
            a sentence has to be one, e.g. :data:`OPENERS`. By default none:
            Bobcat chooses everywhere.

    >>> parser = Parser.from_json({"binary": [
    ...     ["S[dcl]/S[dcl]", "S[dcl]", "S[dcl]"],
    ...     ["N", r"S[dcl]\N", "S[dcl]"]], "root_categories": ["S[dcl]"]})
    >>> scores = {"Hence": [("S[dcl]/S[dcl]", 0.)], "X": [("N", 0.)],
    ...           "holds": [(r"S[dcl]\N", 0.)]}
    >>> parser.decode = lambda sentences: [
    ...     ([scores[word] for word in words], {}) for words in sentences]
    >>> print(brackets(derive(
    ...     parser, ["Hence", "?"], {1: Grammar().parse(r"a \leq b")})))
    (Hence (a (\leq b)))
    """
    said = ["X" if i in formulae else word for i, word in enumerate(words)]
    claims: list[str] = []
    starts = []
    for i, word in enumerate(said):
        starts.append(len(claims))
        claims += [word, "holds"] if S in formulae.get(i, {}) else [word]
    starts.append(len(claims))
    (tags, spans), (more_tags, more_spans) = parser.decode([said, claims])
    if len(more_tags) < len(claims):
        raise ValueError("a sentence longer than the encoder reads")
    tags = [best(tag, more_tags[start]) for tag, start in zip(tags, starts)]
    for i, (start, end) in enumerate(zip(starts, starts[1:])):
        if end == start + 2:
            cell = parser.chart(claims[start:end], more_tags[start:end], {
                (0, 2): more_spans.get((start, end), []),
                (0, 1): more_spans.get((start, start + 1), []),
                (1, 2): more_spans.get((start + 1, end), [])})
            claim = cell.get((0, 2), {}).get(S)
            forced = claim and i and words[i - 1].lower() in openers
            tags[i] = best([] if forced else tags[i],
                           [(S, claim.score)] if claim else [])
    positions = {start: i for i, start in enumerate(starts)}
    for (start, end), labels in more_spans.items():
        if start in positions and end in positions:
            span = positions[start], positions[end]
            spans[span] = best(spans.get(span, []), labels)
    tree = parser.parse(said, tags, spans, missing=False)\
        or parser.parse(said, tags, spans)
    return None if tree is None else splice(tree, formulae)


def meaning(word: str, symbols: dict[str, Symbol] | None = None):
    r"""
    The meaning of a symbol, or of the rule ``u`` of :func:`splice`, for the
    ``ar_map`` of a :class:`~discopy.montague.Lexicon`: a function from its
    semantic type to a formula, or ``None`` to leave it to the lexicon.

    >>> from discopy.montague import Lexicon
    >>> tree, = Grammar().parse(r"a \leq b \otimes c \leq d")["S[dcl]"]
    >>> words = ("a", r"\leq", r"\otimes")
    >>> print(Lexicon(ar_map={w: meaning(w) for w in words})(tree))
    \leq(\otimes(b, c), d) & \leq(a, \otimes(b, c))
    """
    name = word.rstrip("_^")
    symbol = (symbols or SYMBOLS).get(name.split("[")[0], Symbol("atom"))
    connectives = {
        r"\wedge": "and", r"\land": "and", r"\text{and}": "and", ",": "and",
        r"\quad": "and", r"\qquad": "and", r"\vee": "or", r"\lor": "or",
        r"\text{or}": "or"}

    def equals(noun: Formula, x: Formula) -> Formula:
        return noun(lambda y: Eq(x, y))

    def entry(typ: Sort) -> Formula | None:
        if word == "u":
            return {
                Quantifier >> Predicate: lambda: Quantifier(
                    lambda Q: E(lambda x: equals(Q, x))),
                Quantifier >> (Predicate >> Predicate): lambda: Quantifier(
                    lambda Q: Predicate(lambda P: E(
                        lambda x: P(x) & equals(Q, x)))),
                Quantifier >> (Quantifier >> Quantifier): lambda: Quantifier(
                    lambda Q: Quantifier(lambda R: Predicate(lambda P: R(
                        lambda x: equals(Q, x) & P(x)))))
            }.get(typ, lambda: None)()
        if word == "=" and typ == Quantifier >> (Quantifier >> Prop):
            return copula()
        if symbol.kind == "negation" and typ == Prop >> Prop:
            return negation(Prop)
        if name in (r"\Rightarrow", r"\implies")\
                and typ == Prop >> (Prop >> Prop):
            return Prop(lambda p: Prop(lambda q: p <= q))
        if name in connectives and typ == Prop >> (Prop >> Prop):
            return coordinator(connectives[name])
        arity, cod = 0, typ
        while cod != Quantifier and cod.is_exp and cod.exponent == Quantifier:
            arity, cod = arity + 1, cod.base
        if not arity or cod != Quantifier:
            return None
        return operation(word, arity, symbol.kind == "relation")
    return entry


def operation(name: str, arity: int, restrict: bool = False) -> Formula:
    r"""
    An operation from noun phrases to a noun phrase, ``λX Y P. X(λx. Y(λy.
    P(name(x, y))))``, or for a relation the first noun phrase restricted by
    it, ``λX Y P. X(λx. Y(λy. name(x, y) ∧ P(x)))``.

    >>> from discopy.lambek.abstract import Ty
    >>> from discopy.montague import Lexicon
    >>> np, s = Ty("NP"), Ty("S")
    >>> term = (np >> s)("commutes")((np >> np)("f")(np("a")))
    >>> print(Lexicon(ar_map={"f": operation("f", 1)})(term))
    commutes(f(a))
    """
    typ = Prop if restrict else E
    for _ in range(arity):
        typ = E >> typ
    nouns = [Sort.Variable(f"X{i}", Quantifier) for i in range(arity)]
    terms = [Sort.Variable(f"x{i}", E) for i in range(arity)]
    predicate = Sort.Variable("P", Predicate)
    value = typ(name)(*terms)
    body = value & predicate(terms[0]) if restrict else predicate(value)
    for noun, term in zip(reversed(nouns), reversed(terms)):
        body = noun(Sort.Kappa(term, body))
    body = Sort.Kappa(predicate, body)
    for noun in reversed(nouns):
        body = Sort.Kappa(noun, body)
    return body
