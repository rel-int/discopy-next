---
title: Neural Sudoku
marimo-version: 0.23.16
---

# Solving sudokus by message passing on a combinatorial map

This notebook comes from
[discopy/discopy#401](https://github.com/discopy/discopy/pull/401), which
wrote it against a module of bidirectional networks that `discopy.neural`
has since replaced: that module's compact closed diagrams of networks are
gone, and the message passing it ran is written out below in a few lines of
torch over a `tensor.Map`. For the library's own solver of constraint
satisfaction problems, sudoku included, see the [constraint satisfaction
notebook](constraint-satisfaction.html).

A combinatorial map with one box per node and one wire per edge is a
**graph neural network**: give every box a module that reads one message on
each of its ports and writes one message on each, and let the messages
travel along the wires of the map, the edge involution, round after round.
This is the *execution formula* of the geometry of interaction, unrolled
(see Abramsky's *Retracing some paths in process algebra*).

We encode sudoku grids as closed combinatorial maps — one box per cell,
wired to its peers — and train the resulting graph neural network to solve
4x4 puzzles. Everything is generic in the block size $n$.

```python {.marimo}
import random
import time

import marimo as mo

import matplotlib.pyplot as plt
import numpy as np
import torch

from discopy import tensor

torch.set_num_threads(1)


def mlp(width):
    return torch.nn.Sequential(
        torch.nn.Linear(width, 2 * width), torch.nn.Tanh(),
        torch.nn.Linear(2 * width, width))
```

The sudoku encoding is experiment code rather than library code: the peers
of each cell, a backtracking solver and generator, a checker and a decoder.

```python {.marimo}
def sudoku_peers(n=2):
    """The sorted peers of each cell of an ``n ** 2 x n ** 2`` grid, i.e.
    the cells sharing a row, column or ``n x n`` block with it."""
    size = n * n

    def block(cell):
        return (cell // size // n) * n + (cell % size) // n

    return tuple(
        tuple(sorted(
            other for other in range(size * size) if other != cell and (
                other // size == cell // size
                or other % size == cell % size
                or block(other) == block(cell))))
        for cell in range(size * size))


def solve_sudoku(grid, n=2, digits=None):
    """Solve a grid by backtracking, with 0 for blanks, or ``None``."""
    size, peers = n * n, sudoku_peers(n)
    digits = tuple(range(1, size + 1)) if digits is None else digits
    grid = list(grid)

    def fill(cell):
        if cell == size * size:
            return True
        if grid[cell]:
            return all(grid[peer] != grid[cell] for peer in peers[cell])\
                and fill(cell + 1)
        for digit in digits:
            if all(grid[peer] != digit for peer in peers[cell]):
                grid[cell] = digit
                if fill(cell + 1):
                    return True
        grid[cell] = 0
        return False

    return tuple(grid) if fill(0) else None


def random_sudoku(n=2, n_clues=8, seed=0):
    """A random puzzle and its solution: backtracking with a shuffled digit
    order, then blanking random cells."""
    size, generator = n * n, random.Random(seed)
    digits = list(range(1, size + 1))
    generator.shuffle(digits)
    solution = solve_sudoku(size * size * (0, ), n, digits=tuple(digits))
    cells = list(range(size * size))
    generator.shuffle(cells)
    clues = list(solution)
    for cell in cells[:size * size - n_clues]:
        clues[cell] = 0
    return tuple(clues), solution


def check_sudoku(grid, n=2):
    """Whether a completed grid satisfies all the sudoku constraints."""
    size, peers = n * n, sudoku_peers(n)
    return all(digit in range(1, size + 1) for digit in grid) and all(
        grid[cell] != grid[peer]
        for cell in range(size * size) for peer in peers[cell])


def decode_sudoku(logits, clues):
    """Keep the clues and take the most likely digit of each blank."""
    return tuple(clue if clue else 1 + int(row.argmax())
                 for row, clue in zip(logits, clues))


_clues, _solution = random_sudoku()
assert check_sudoku(_solution) and solve_sudoku(_clues) is not None
assert all(c in (0, s) for c, s in zip(_clues, _solution))
assert sum(map(bool, _clues)) == 8
print("the generator gives 8-clue puzzles with valid solutions: OK")
```

## Sudoku grids as combinatorial maps

A sudoku grid is a *closed* map: one box per cell, one wire between each
pair of *peers* — cells sharing a row, column or block. On a 4x4 grid
every cell has 7 peers, on 9x9 it has 20. `Map.from_wiring` takes the
boxes and the wires between their ports, and checks that every port is
wired exactly once. A cell is a box with no input and one output per peer,
which a wire can join to another output because the dimensions of
`discopy.tensor` are self-dual. The graph is highly non-planar.

```python {.marimo}
def sudoku(n=2, dim=8):
    """The closed map of an ``n ** 2 x n ** 2`` grid, port ``k`` of each
    cell wired to its ``k``-th peer."""
    peers = sudoku_peers(n)
    cell = tensor.Box(
        "cell", tensor.Dim(1), tensor.Dim(dim) ** len(peers[0]))
    wires = [
        ((c, peers[c].index(other)), (other, peers[other].index(c)))
        for c in range(n ** 4) for other in peers[c] if c < other]
    return tensor.Map.from_wiring(n ** 4 * (cell, ), wires)


peers = sudoku_peers(n=2)
grid = sudoku(n=2)
assert peers[0] == (1, 2, 3, 4, 5, 8, 12)
assert (len(grid.boxes), grid.n_ports // 2) == (16, 56)
assert not grid.is_planar and len(sudoku(n=3).boxes) == 81
print(f"{len(grid.boxes)} cells, {grid.n_ports // 2} wires,"
      f" genus {grid.genus}")
```

## Message passing is the execution formula

Every port carries one message of width `dim`. The clues of a puzzle enter
as *initial messages*: each cell's ports start with a learned embedding of
its digit (0 for blank), re-injected at every round so the clues act as a
persistent source. Each round, the one shared cell module reads the seven
incoming messages of every cell side by side and writes seven outgoing
ones; then every message crosses its wire. Read in the logical order of
the cells' ports, the wires of the map are a permutation `route` of the
messages, a fixpoint-free involution, so crossing them is one indexing,
`incoming = outgoing[route] + init`.
After the last round a linear head reads each cell's outgoing messages,
giving one logit per digit.

```python {.marimo}
def routing(cmap):
    """The wires of a closed map, as a permutation of the messages on the
    ports of its boxes in logical order."""
    box_ports, start = [], len(cmap.dom)
    for box in cmap.boxes:
        box_ports += [start + offset for offset in cmap.logical_order(
            len(box.dom), len(box.cod))]
        start += len(box.dom) + len(box.cod)
    position = {port: k for k, port in enumerate(box_ports)}
    return torch.tensor([position[cmap.edges[port]] for port in box_ports])


class SudokuSolver(torch.nn.Module):
    def __init__(self, n=2, dim=8, n_rounds=6):
        super().__init__()
        self.n_rounds, self.dim = n_rounds, dim
        self.route = routing(sudoku(n, dim))
        self.n_peers = len(sudoku_peers(n)[0])
        self.cell = mlp(self.n_peers * dim)
        self.embedding = torch.nn.Embedding(n * n + 1, dim)
        self.readout = torch.nn.Linear(self.n_peers * dim, n * n)

    def forward(self, clues):
        batch, n_cells = clues.shape
        init = self.embedding(clues).repeat(1, 1, self.n_peers)
        incoming = init
        for _ in range(self.n_rounds):
            outgoing = self.cell(incoming)
            incoming = outgoing.reshape(batch, -1, self.dim)[:, self.route]\
                .reshape(batch, n_cells, -1) + init
        return self.readout(outgoing)


def n_params(model):
    return sum(p.numel() for p in model.parameters())


_route = routing(grid)
assert sorted(_route.tolist()) == list(range(grid.n_ports))
assert (_route[_route] == torch.arange(grid.n_ports)).all()
assert (_route != torch.arange(grid.n_ports)).all()
assert all(_route[7 * _c + _k] // 7 == peers[_c][_k]
           for _c in range(16) for _k in range(7))
torch.manual_seed(42)
assert n_params(SudokuSolver()) == 12980
print("the wires are a fixpoint-free involution, port k of a cell"
      " goes to its k-th peer: OK")
```

## Data and training

We generate puzzles by backtracking with a shuffled digit order, then blank
random cells. This is a pipeline demo rather than a serious benchmark: 4x4
sudokus only have 288 completed grids, so the point is to watch the graph
neural network learn to propagate constraints, not to compete with solvers.

```python {.marimo}
puzzles = [random_sudoku(n=2, n_clues=8, seed=seed) for seed in range(256)]
train, test = puzzles[:192], puzzles[192:]
clues = torch.tensor([clue for clue, _ in train])
targets = torch.tensor([solution for _, solution in train]) - 1
test_clues = torch.tensor([clue for clue, _ in test])


def train_solver(make_model, seed, steps=300, lr=0.01, batch=32):
    torch.manual_seed(seed)
    model = make_model()
    optimizer, losses = torch.optim.Adam(model.parameters(), lr=lr), []
    for _ in range(steps):
        idx = torch.randint(0, len(train), (batch, ))
        optimizer.zero_grad()
        loss = torch.nn.functional.cross_entropy(
            model(clues[idx]).reshape(-1, 4), targets[idx].reshape(-1))
        loss.backward()
        optimizer.step()
        losses.append(loss.item())
    return model, losses


def score(model):
    """The cell accuracy and the rate of valid grids on the test set."""
    with torch.no_grad():
        logits = model(test_clues)
    decoded = [decode_sudoku(logits[i], test[i][0])
               for i in range(len(test))]
    cell_acc = sum(
        d == e for grid, (_, sol) in zip(decoded, test)
        for d, e in zip(grid, sol)) / (16 * len(test))
    return cell_acc, sum(map(check_sudoku, decoded)) / len(test), decoded


_start = time.time()
model, losses = train_solver(SudokuSolver, seed=42)
cell_accuracy, solved, decoded = score(model)
assert sum(losses[-20:]) < sum(losses[:20]) / 10
assert cell_accuracy > 0.95 and solved > 0.8
print(f"cell accuracy: {cell_accuracy:.0%}, valid grids: {solved:.0%}"
      f" ({time.time() - _start:.0f}s)")
plt.figure(figsize=(6, 3))
plt.plot(losses)
plt.xlabel("step"), plt.ylabel("cross-entropy")
plt.title("training loss")
plt.gca()
```

`decode_sudoku` keeps the clues fixed and takes the most likely digit for
each blank cell; `check_sudoku` verifies the result against the rules.

```python {.marimo}
def show(grid):
    return "\n".join(
        " ".join(str(digit) if digit else "." for digit in grid[row:row + 4])
        for row in range(0, 16, 4))


_example = next(i for i, grid in enumerate(decoded) if check_sudoku(grid))
assert decoded[_example] == test[_example][1]
print(show(test[_example][0]), "\n\n" + show(decoded[_example]))
```

## Does the combinatorial map buy us anything? A vanilla GNN baseline

The map above *is* a graph neural network, but an unusual one. Each cell
emits a **distinct message on every port** — one per peer — and reads its
neighbours' messages port by port; nowhere is there a
permutation-invariant pool. This is what the combinatorial map gives for
free: a rotation system that addresses every wire individually, and the
execution formula routes one message per port along it.

The workhorse of the GNN literature is *isotropic*: a cell keeps a single
hidden vector, computes **one** shared message from it, and folds its
neighbours' messages together with a permutation-invariant aggregator —
sum, mean or max — before a shared update. The neighbourhood is a set, not
a tuple of addressed ports. We hold everything else fixed — the same peer
graph, the same clue injection, the same number of rounds, a **comparable
parameter budget** (the baseline ~4% larger) — and swap only the
message-passing mechanism.

```python {.marimo}
class VanillaGNN(torch.nn.Module):
    """An isotropic message-passing GNN over the peer graph: one hidden
    vector per cell, a shared message MLP, a permutation-invariant
    aggregator over peers and a shared residual update, with the clues
    re-injected every round as in the map."""

    def __init__(self, n=2, hidden=36, n_rounds=6, aggr="sum"):
        super().__init__()
        self.n_rounds, self.aggr = n_rounds, aggr
        peers = sudoku_peers(n)
        self.register_buffer("src", torch.tensor(
            [u for v in range(len(peers)) for u in peers[v]]))
        self.register_buffer("dst", torch.tensor(
            [v for v in range(len(peers)) for u in peers[v]]))
        self.embedding = torch.nn.Embedding(n * n + 1, hidden)
        self.message = mlp(hidden)
        self.update = torch.nn.Sequential(
            torch.nn.Linear(2 * hidden, 2 * hidden), torch.nn.Tanh(),
            torch.nn.Linear(2 * hidden, hidden))
        self.readout = torch.nn.Linear(hidden, n * n)

    def forward(self, clues):
        clue_embed = self.embedding(clues)
        h, (batch, n_cells, hidden) = clue_embed, clue_embed.shape
        index = self.dst.view(1, -1, 1).expand(batch, -1, hidden)
        for _ in range(self.n_rounds):
            messages = self.message(h)[:, self.src, :]
            if self.aggr == "max":
                agg = torch.full_like(h, -1e4).scatter_reduce(
                    1, index, messages, reduce="amax", include_self=True)
            else:
                agg = torch.zeros_like(h).scatter_add(1, index, messages)
                if self.aggr == "mean":
                    agg = agg / (len(self.src) / n_cells)
            h = h + self.update(torch.cat([h, agg], dim=-1)) + clue_embed
        return self.readout(h)


models = {
    "Map (port-addressed)": SudokuSolver,
    "vanilla sum": lambda: VanillaGNN(hidden=36, aggr="sum"),
    "vanilla mean": lambda: VanillaGNN(hidden=36, aggr="mean"),
    "vanilla max": lambda: VanillaGNN(hidden=36, aggr="max"),
    "vanilla sum, 2.5x params": lambda: VanillaGNN(hidden=56, aggr="sum"),
}
seeds, results, _start = range(3), {}, time.time()
for _name, _make in models.items():
    _scores = [score(train_solver(_make, _seed)[0])[:2] for _seed in seeds]
    results[_name] = (n_params(_make()), *np.mean(_scores, axis=0))
    print(f"{_name:<26} {results[_name][0]:>6} params"
          f"  cell {results[_name][1]:.3f}  solved {results[_name][2]:.3f}")
print(f"({time.time() - _start:.0f}s)")
_port_addressed = results["Map (port-addressed)"][1]
assert all(_port_addressed > _cell for _name, (_, _cell, _) in results.items()
           if _name.startswith("vanilla"))
```

**A modest but consistent advantage, and not one of capacity.** Averaged
over the seeds, the port-addressed map mislabels fewer cells than *any* of
the isotropic aggregators at a comparable parameter budget, the baseline
~4% larger — and making the vanilla GNN 2.5x wider does not close the gap,
so the edge is structural rather than a matter of size. The valid-grid rate, where a single wrong
cell fails the whole puzzle, is printed alongside but not asserted: there
the map stays ahead of sum and max aggregation and about even with mean,
within a puzzle or two out of 64.

Why would port structure help at all? A sudoku constraint is
*all-different among peers*, and the useful message from a peer is "here
is the digit I currently believe". A permutation-invariant sum or mean
collapses the seven incoming beliefs into one vector before the cell can
compare them — an information bottleneck. The combinatorial map never
pools: every peer keeps its own wire, the cell sees the seven beliefs side
by side, and the rotation system tells it which belief came from which
peer. That is the inductive bias a constraint-satisfaction graph wants,
and it is the same structure — a distinct message per port, addressed
rather than summed — that lets the map implement the execution formula of
the geometry of interaction in the first place.

This is a single small task rather than a benchmark — 4x4 sudoku has only
288 completed grids — so read it as an existence proof, not a leaderboard.

## Where to go from here

Nothing above is specific to 4x4 grids: `sudoku(n=3)` gives the 81-cell
map with 20 ports per cell, and the same solver trains on 9x9 puzzles
given more capacity, more rounds and a real dataset. More generally, any
closed map built with `Map.from_wiring` becomes a trainable graph neural
network by the twenty lines of `routing` and `SudokuSolver.forward`: string
diagrams as neural architectures, with the geometry of interaction as
their operational semantics.
