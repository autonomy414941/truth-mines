#!/usr/bin/env python3
"""Independent verifier for a forbidden-cell neighborhood grammar bounding Klarner's constant.

Semantics checked here (all arithmetic exact, fractions.Fraction):

A state is a pair (occ, forb) of disjoint finite cell sets in Z^2.  Its class is the set of
finite animals A (non-empty, 4-connected) with occ <= A and A & forb == {}.  Its weight is
F(state) = sum over the class of zeta^|A|.  A catalogue entry (K, E, w) names the state
(occ_K, forb_K | E) and claims F <= w.

Rules of a derivation tree, each a combinatorial injection that keeps |A|:
  split c   : F = F(forb+c) + F(occ+c).  If c is already forbidden only the empty branch exists.
  closed    : every neighbour of occ lies in occ|forb, so A == occ and F <= zeta^|occ|.
  relax K   : an isometry g of Z^2 with g(occ_K | ...) == occ exactly and g(forb_K | E) <= forb.
  peel B    : the one-group cut with no assigned sites.
  cut       : block B <= occ, groups G_1..G_m partition occ - B, assigned sites s -> i.
              Seeds S_i = G_i + (assigned_i & A); deterministic multi-source growth inside
              A - B splits it into connected parts A_i >= S_i.  Child i is
              (G_i, forb | B | other groups | other groups' assigned sites).
              F <= zeta^|B| * prod F(child_i), each child relaxed to its named part.
Induction on area: a leaf below a peel/cut with a non-empty block or >= 2 groups only sees
strictly smaller animals.  The remaining zero-shift edges must form a DAG, or every entry on a
zero-shift cycle must have strict slack (then the zero-shift matrix has spectral radius < 1).
Root injection: the goal's single occupied cell is the lexicographic minimum, under some
lattice isometry, of every fixed polyomino placed there, so sum_n a_n zeta^n <= w(goal).
"""

from __future__ import annotations

import argparse
import copy
import gzip
import json
import sys
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Iterable

Cell = tuple[int, int]
WEIGHT_DENOMINATOR = 10**12

# The eight linear isometries of Z^2 as (a, b, c, d): (x, y) -> (a x + b y, c x + d y).
ISOMETRIES: tuple[tuple[int, int, int, int], ...] = (
    (1, 0, 0, 1), (0, -1, 1, 0), (-1, 0, 0, -1), (0, 1, -1, 0),
    (1, 0, 0, -1), (-1, 0, 0, 1), (0, 1, 1, 0), (0, -1, -1, 0),
)


class VerificationError(Exception):
    pass


def apply(g: tuple[int, int, int, int], p: Cell) -> Cell:
    a, b, c, d = g
    return (a * p[0] + b * p[1], c * p[0] + d * p[1])


def apply_inverse(g: tuple[int, int, int, int], p: Cell) -> Cell:
    a, b, c, d = g  # orthogonal matrix: inverse is the transpose
    return (a * p[0] + c * p[1], b * p[0] + d * p[1])


def neighbours(p: Cell) -> tuple[Cell, Cell, Cell, Cell]:
    x, y = p
    return ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))


def components(cells: Iterable[Cell]) -> list[frozenset[Cell]]:
    rest = set(cells)
    out = []
    while rest:
        start = rest.pop()
        comp = {start}
        stack = [start]
        while stack:
            for n in neighbours(stack.pop()):
                if n in rest:
                    rest.remove(n)
                    comp.add(n)
                    stack.append(n)
        out.append(frozenset(comp))
    return out


def is_connected(cells: Iterable[Cell]) -> bool:
    return len(components(cells)) == 1


def cell(raw) -> Cell:
    if not (isinstance(raw, list) and len(raw) == 2 and all(type(v) is int for v in raw)):
        raise VerificationError(f"malformed cell {raw!r}")
    return (raw[0], raw[1])


def cell_set(raw, what: str) -> frozenset[Cell]:
    cells = [cell(c) for c in raw]
    if len(set(cells)) != len(cells):
        raise VerificationError(f"duplicate cell in {what}")
    return frozenset(cells)


def parse_fraction(text: str) -> Fraction:
    if not isinstance(text, str):
        raise VerificationError(f"rational must be a string, got {text!r}")
    num, _, den = text.partition("/")
    value = Fraction(int(num), int(den) if den else 1)
    return value


@dataclass(frozen=True)
class Pattern:
    name: str
    occ: frozenset[Cell]
    forb: frozenset[Cell]


@dataclass(frozen=True)
class Entry:
    base: str
    extra: frozenset[Cell]
    weight: Fraction


@dataclass
class Grammar:
    goal: str
    patterns: dict[str, Pattern]
    derivations: dict[str, dict]
    zeta: Fraction
    cert: dict[str, Fraction]


def load_grammar(path: str) -> Grammar:
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt") as fh:
        raw = json.load(fh)
    return grammar_from_json(raw)


def grammar_from_json(raw: dict) -> Grammar:
    if set(raw) != {"goal", "patterns", "derivations", "zeta", "cert"}:
        raise VerificationError(f"unexpected top-level keys {sorted(raw)}")
    patterns = {}
    for name, p in raw["patterns"].items():
        if set(p) != {"occ", "forb"}:
            raise VerificationError(f"pattern {name}: unexpected keys {sorted(p)}")
        occ = cell_set(p["occ"], f"{name}.occ")
        forb = cell_set(p["forb"], f"{name}.forb")
        if not occ:
            raise VerificationError(f"pattern {name}: empty occ (class would be infinite)")
        if occ & forb:
            raise VerificationError(f"pattern {name}: occ and forb overlap")
        patterns[name] = Pattern(name, occ, forb)
    if not (set(patterns) == set(raw["derivations"]) == set(raw["cert"])):
        raise VerificationError("patterns, derivations and cert have different key sets")
    cert = {k: parse_fraction(v) for k, v in raw["cert"].items()}
    for k, v in cert.items():
        if v < 0:
            raise VerificationError(f"negative certificate value for {k}")
    zeta = parse_fraction(raw["zeta"])
    if not 0 < zeta < 1:
        raise VerificationError("zeta must lie in (0, 1)")
    if raw["goal"] not in patterns:
        raise VerificationError("goal is not a pattern")
    return Grammar(raw["goal"], patterns, raw["derivations"], zeta, cert)


# ---------------------------------------------------------------------------------------------
# Catalogue of (base, extra forbidden cells, weight) states.


def catalogue_from_cert(grammar: Grammar) -> dict[str, list[Entry]]:
    return {k: [Entry(k, frozenset(), v)] for k, v in grammar.cert.items()}


def load_witnesses(path: str, grammar: Grammar) -> dict[str, list[Entry]]:
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt") as fh:
        return parse_witnesses(fh, grammar, path)


def parse_witnesses(lines: Iterable[str], grammar: Grammar, path: str = "<witnesses>") -> dict[str, list[Entry]]:
    """Parse 'BASE WEIGHT X1 Y1 X2 Y2 ...' lines; WEIGHT is an integer over 10^12."""
    cat: dict[str, list[Entry]] = defaultdict(list)
    seen: set[tuple[str, frozenset[Cell]]] = set()
    for lineno, line in enumerate(lines, 1):
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        tok = line.split()
        where = f"{path}:{lineno}"
        if len(tok) < 2 or len(tok) % 2 != 0:
            raise VerificationError(f"{where}: expected BASE WEIGHT and coordinate pairs")
        base = tok[0]
        if base not in grammar.patterns:
            raise VerificationError(f"{where}: unknown base {base}")
        try:
            weight_int = int(tok[1])
            coords = [int(t) for t in tok[2:]]
        except ValueError as exc:
            raise VerificationError(f"{where}: non-integer field ({exc})") from None
        if weight_int < 0:
            raise VerificationError(f"{where}: negative weight")
        extra_list = [(coords[i], coords[i + 1]) for i in range(0, len(coords), 2)]
        if extra_list != sorted(extra_list) or len(set(extra_list)) != len(extra_list):
            raise VerificationError(f"{where}: extra sites not strictly lex sorted")
        extra = frozenset(extra_list)
        pat = grammar.patterns[base]
        if extra & pat.occ:
            raise VerificationError(f"{where}: extra site lies in the base occ mask")
        if extra & pat.forb:
            raise VerificationError(f"{where}: extra site already forbidden in base")
        if (base, extra) in seen:
            raise VerificationError(f"{where}: duplicate state")
        seen.add((base, extra))
        cat[base].append(Entry(base, extra, Fraction(weight_int, WEIGHT_DENOMINATOR)))
    return dict(cat)


def sort_catalogue(cat: dict[str, list[Entry]]) -> dict[str, list[Entry]]:
    return {k: sorted(v, key=lambda e: (e.weight, len(e.extra), sorted(e.extra))) for k, v in cat.items()}


# ---------------------------------------------------------------------------------------------
# Placement of a named base pattern onto an actual occupied set.


def normal_form(cells: Iterable[Cell]) -> tuple[Cell, tuple[Cell, ...]]:
    cells = sorted(cells)
    m = cells[0]
    return m, tuple((x - m[0], y - m[1]) for x, y in cells)


class Placer:
    def __init__(self, patterns: dict[str, Pattern]):
        self.patterns = patterns
        self._images: dict[str, list[tuple[tuple[int, int, int, int], Cell, tuple[Cell, ...]]]] = {}

    def images(self, name: str):
        if name not in self._images:
            out = []
            for g in ISOMETRIES:
                m, shape = normal_form(apply(g, p) for p in self.patterns[name].occ)
                out.append((g, m, shape))
            self._images[name] = out
        return self._images[name]

    def placements(self, name: str, occ: frozenset[Cell]):
        """Yield (g, t) with g(occ_K) + t == occ exactly."""
        m_occ, shape = normal_form(occ)
        for g, m, img in self.images(name):
            if img == shape:
                yield g, (m_occ[0] - m[0], m_occ[1] - m[1])

    @staticmethod
    def pullback(g, t: Cell, cells: Iterable[Cell]) -> frozenset[Cell]:
        return frozenset(apply_inverse(g, (c[0] - t[0], c[1] - t[1])) for c in cells)


# ---------------------------------------------------------------------------------------------
# Rule checks.


def check_cut_geometry(occ, forb, block, groups, assign, path):
    """Validate a block/partition step; return the child forbidden sets."""
    if not block <= occ:
        raise VerificationError(f"{path}: block not inside occ")
    covered = set(block)
    for i, g in enumerate(groups):
        if not g:
            raise VerificationError(f"{path}: group {i} empty")
        if covered & g:
            raise VerificationError(f"{path}: group {i} overlaps block or another group")
        covered |= g
        if not is_connected(g):
            raise VerificationError(f"{path}: group {i} is not connected")
    if covered != occ:
        raise VerificationError(f"{path}: block and groups do not partition occ")
    assigned: dict[int, set[Cell]] = defaultdict(set)
    all_assigned: set[Cell] = set()
    for site, idx in assign:
        if not (type(idx) is int and 0 <= idx < len(groups)):
            raise VerificationError(f"{path}: assigned site {site} has bad group index {idx}")
        if site in all_assigned:
            raise VerificationError(f"{path}: site {site} assigned twice")
        if site in occ:
            raise VerificationError(f"{path}: assigned site {site} is occupied")
        all_assigned.add(site)
        if site in forb:
            continue  # never present; harmless
        if not any(n in groups[idx] for n in neighbours(site)):
            raise VerificationError(f"{path}: assigned site {site} not adjacent to its group {idx}")
        assigned[idx].add(site)
    if block:
        for b in block:
            for n in neighbours(b):
                if n in block or n in occ or n in forb or n in all_assigned:
                    continue
                raise VerificationError(f"{path}: unknown neighbour {n} of the block is unassigned")
    child_forb = []
    for i in range(len(groups)):
        extra = set(block)
        for j, g in enumerate(groups):
            if j != i:
                extra |= g
                extra |= assigned[j]
        child_forb.append(frozenset(forb | extra))
    return child_forb


class Evaluator:
    """Evaluates catalogue entries through the published derivation trees."""

    def __init__(self, grammar: Grammar, catalogue: dict[str, list[Entry]], zeta: Fraction):
        self.g = grammar
        self.cat = sort_catalogue(catalogue)
        self.zeta = zeta
        self.placer = Placer(grammar.patterns)
        self.split_on_forbidden = 0
        self._zpow: dict[int, Fraction] = {}

    def zp(self, n: int) -> Fraction:
        if n not in self._zpow:
            self._zpow[n] = self.zeta**n
        return self._zpow[n]

    def best_fit(self, name: str, occ, forb, path) -> Entry:
        if name not in self.g.patterns:
            raise VerificationError(f"{path}: unknown pattern {name}")
        entries = self.cat.get(name)
        if not entries:
            raise VerificationError(f"{path}: no catalogue state for base {name}")
        base_forb = self.g.patterns[name].forb
        best = None
        for g, t in self.placer.placements(name, occ):
            pre = Placer.pullback(g, t, forb)
            if not base_forb <= pre:
                continue
            for e in entries:  # sorted by weight
                if best is not None and e.weight >= best.weight:
                    break
                if e.extra <= pre:
                    best = e
                    break
        if best is None:
            raise VerificationError(f"{path}: no isometry places {name} on the state (occ exact, all forb inside)")
        return best

    def evaluate(self, entry: Entry):
        pat = self.g.patterns[entry.base]
        edges: list[Entry] = []
        value = self._node(self.g.derivations[entry.base], pat.occ, pat.forb | entry.extra,
                           False, edges, entry.base)
        return value, edges

    def _node(self, node, occ, forb, shifted, edges, path) -> Fraction:
        rule = node.get("rule") if isinstance(node, dict) else None
        keys = set(node) if isinstance(node, dict) else set()
        if rule == "split":
            if keys != {"rule", "at", "empty", "full"}:
                raise VerificationError(f"{path}: split keys {sorted(keys)}")
            c = cell(node["at"])
            if c in occ:
                raise VerificationError(f"{path}: split at occupied cell {c}")
            empty = self._node(node["empty"], occ, forb | {c}, shifted, edges, f"{path}/E{c}")
            if c in forb:
                self.split_on_forbidden += 1
                return empty
            return empty + self._node(node["full"], occ | {c}, forb, shifted, edges, f"{path}/F{c}")
        if rule == "closed":
            if keys != {"rule"}:
                raise VerificationError(f"{path}: closed keys {sorted(keys)}")
            for p in occ:
                for n in neighbours(p):
                    if n not in occ and n not in forb:
                        raise VerificationError(f"{path}: closed but {n} is unknown")
            return self.zp(len(occ)) if is_connected(occ) else Fraction(0)
        if rule == "relax":
            if keys != {"rule", "to"}:
                raise VerificationError(f"{path}: relax keys {sorted(keys)}")
            e = self.best_fit(node["to"], occ, forb, path)
            if not shifted:
                edges.append(e)
            return e.weight
        if rule == "peel":
            if keys != {"rule", "block", "then"}:
                raise VerificationError(f"{path}: peel keys {sorted(keys)}")
            block = cell_set(node["block"], f"{path} block")
            rest = occ - block
            if not rest:
                raise VerificationError(f"{path}: peel removes every occupied cell")
            child_forb = check_cut_geometry(occ, forb, block, [rest], [], path)[0]
            return self.zp(len(block)) * self._node(node["then"], rest, child_forb,
                                                    shifted or bool(block), edges, f"{path}/peel")
        if rule == "cut":
            if not ({"rule", "groups", "assign", "parts"} <= keys <= {"rule", "block", "groups", "assign", "parts"}):
                raise VerificationError(f"{path}: cut keys {sorted(keys)}")
            block = cell_set(node.get("block", []), f"{path} block")
            groups = [cell_set(gr, f"{path} group") for gr in node["groups"]]
            assign = []
            for item in node["assign"]:
                if not (isinstance(item, list) and len(item) == 2):
                    raise VerificationError(f"{path}: malformed assignment {item!r}")
                assign.append((cell(item[0]), item[1]))
            parts = node["parts"]
            if len(parts) != len(groups) or not groups:
                raise VerificationError(f"{path}: parts and groups differ in number")
            child_forb = check_cut_geometry(occ, forb, block, groups, assign, path)
            strict = shifted or bool(block) or len(groups) >= 2
            value = self.zp(len(block))
            for i, name in enumerate(parts):
                e = self.best_fit(name, groups[i], child_forb[i], f"{path}/part{i}")
                if not strict:
                    edges.append(e)
                value *= e.weight
            return value
        raise VerificationError(f"{path}: unknown rule {rule!r}")


# ---------------------------------------------------------------------------------------------
# Root injection and induction structure.


def lex_below(g, c: Cell) -> bool:
    x, y = apply(g, c)
    return x < 0 or (x == 0 and y < 0)


def root_injection_ok(pattern: Pattern, extra: frozenset[Cell]) -> bool:
    """Every fixed polyomino has a translate in the class: some isometric lex order makes the
    single occupied cell the minimum and puts every forbidden cell strictly below it."""
    if len(pattern.occ) != 1:
        return False
    (o,) = pattern.occ
    forb = [(f[0] - o[0], f[1] - o[1]) for f in pattern.forb | extra]
    return any(all(lex_below(g, f) for f in forb) for g in ISOMETRIES)


def strongly_connected_components(nodes, succ) -> list[list]:
    index: dict = {}
    low: dict = {}
    on_stack: set = set()
    stack: list = []
    out: list[list] = []
    counter = [0]
    for root in nodes:
        if root in index:
            continue
        work = [(root, iter(succ.get(root, ())))]
        index[root] = low[root] = counter[0]
        counter[0] += 1
        stack.append(root)
        on_stack.add(root)
        while work:
            v, it = work[-1]
            advanced = False
            for w in it:
                if w not in index:
                    index[w] = low[w] = counter[0]
                    counter[0] += 1
                    stack.append(w)
                    on_stack.add(w)
                    work.append((w, iter(succ.get(w, ()))))
                    advanced = True
                    break
                if w in on_stack:
                    low[v] = min(low[v], index[w])
            if advanced:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                comp = []
                while True:
                    w = stack.pop()
                    on_stack.discard(w)
                    comp.append(w)
                    if w == v:
                        break
                out.append(comp)
    return out


@dataclass
class Report:
    ok: bool
    errors: list[str]
    entries: int
    tight: int
    min_slack: Fraction | None
    min_rel_slack: Fraction | None
    cyclic_nodes: int
    root_weight: Fraction | None
    root_entry: Entry | None
    lam: Fraction
    split_on_forbidden: int

    def lines(self) -> list[str]:
        out = [
            f"lambda bound tested : {self.lam} = {float(self.lam):.10f}",
            f"catalogue states    : {self.entries}",
            f"tight inequalities  : {self.tight}",
            f"min absolute slack  : {float(self.min_slack):.3e}" if self.min_slack is not None
            else "min absolute slack  : n/a",
            f"min relative slack  : {float(self.min_rel_slack):.3e}" if self.min_rel_slack is not None else "min relative slack  : n/a",
            f"zero-shift cyclic   : {self.cyclic_nodes} states on zero-shift cycles",
            f"splits on forbidden : {self.split_on_forbidden}",
        ]
        if self.root_entry is not None:
            out.append(f"root state          : {self.root_entry.base} + {sorted(self.root_entry.extra)} "
                       f"weight {float(self.root_weight):.12f}")
        out.append("RESULT: " + ("PASS" if self.ok else "FAIL"))
        out.extend("  error: " + e for e in self.errors[:40])
        if len(self.errors) > 40:
            out.append(f"  ... {len(self.errors) - 40} more errors")
        return out


def verify(grammar: Grammar, catalogue: dict[str, list[Entry]], zeta: Fraction) -> Report:
    ev = Evaluator(grammar, catalogue, zeta)
    errors: list[str] = []
    succ: dict[Entry, list[Entry]] = {}
    slack: dict[Entry, Fraction] = {}
    all_entries = [e for k in sorted(ev.cat) for e in ev.cat[k]]
    for e in all_entries:
        try:
            value, edges = ev.evaluate(e)
        except VerificationError as exc:
            errors.append(f"{e.base}+{sorted(e.extra)}: {exc}")
            continue
        succ[e] = edges
        slack[e] = e.weight - value
        if value > e.weight:
            errors.append(f"{e.base}+{sorted(e.extra)}: derived {float(value):.15g} exceeds weight "
                          f"{float(e.weight):.15g} (excess {float(value - e.weight):.3e})")
    cyclic = 0
    for comp in strongly_connected_components(list(succ), succ):
        if len(comp) > 1 or comp[0] in succ.get(comp[0], ()):
            cyclic += len(comp)
            for e in comp:
                if not slack.get(e, Fraction(0)) > 0:
                    errors.append(f"{e.base}+{sorted(e.extra)}: on a zero-shift cycle without strict slack")
    root_entry = None
    goal_entries = [e for e in ev.cat.get(grammar.goal, []) if root_injection_ok(grammar.patterns[grammar.goal], e.extra)]
    if not goal_entries:
        errors.append(f"goal {grammar.goal}: no catalogue state passes the root-injection check")
    else:
        root_entry = goal_entries[0]
    tight = sum(1 for s in slack.values() if s == 0)
    rel = [s / e.weight for e, s in slack.items() if e.weight > 0]
    return Report(
        ok=not errors, errors=errors, entries=len(all_entries), tight=tight,
        min_slack=min(slack.values()) if slack else None, min_rel_slack=min(rel) if rel else None,
        cyclic_nodes=cyclic, root_weight=root_entry.weight if root_entry else None, root_entry=root_entry,
        lam=1 / zeta, split_on_forbidden=ev.split_on_forbidden,
    )


# ---------------------------------------------------------------------------------------------
# Brute-force cross-checks on small animals (Redelmeier enumeration).


def enumerate_animals(occ: frozenset[Cell], forb: frozenset[Cell], max_size: int,
                      visit: Callable[[frozenset[Cell]], None]) -> None:
    """Call visit(A) once for every animal A >= occ avoiding forb with |A| <= max_size."""
    start = components(occ)[0]
    if len(start) > max_size:
        return
    need = len(occ)
    seen = set(start) | set(forb)
    cur = list(start)
    have = [sum(1 for c in cur if c in occ)]

    def emit():
        if have[0] == need:
            visit(frozenset(cur))

    untried = []
    for s in start:
        for n in neighbours(s):
            if n not in seen:
                seen.add(n)
                untried.append(n)
    emit()

    def rec(untried: list[Cell]):
        untried = list(untried)
        while untried:
            c = untried.pop()
            cur.append(c)
            inc = c in occ
            have[0] += inc
            # prune: the missing occupied cells cannot all be reached in time
            if need - have[0] <= max_size - len(cur):
                emit()
                if len(cur) < max_size:
                    new = []
                    for n in neighbours(c):
                        if n not in seen:
                            seen.add(n)
                            new.append(n)
                    rec(untried + new)
                    for n in new:
                        seen.discard(n)
            have[0] -= inc
            cur.pop()

    rec(untried)


def count_animals(occ, forb, max_size) -> list[int]:
    counts = [0] * (max_size + 1)

    def visit(a):
        counts[len(a)] += 1

    enumerate_animals(occ, forb, max_size, visit)
    return counts


def grow_partition(animal: frozenset[Cell], block, groups, assigned) -> list[set[Cell]] | None:
    """Deterministic multi-source BFS growth of A - block from the seeds; None if a cell is left."""
    owner: dict[Cell, int] = {}
    queue: list[Cell] = []
    for i, g in enumerate(groups):
        for c in sorted(g):
            owner[c] = i
            queue.append(c)
    for site, i in sorted(assigned):
        if site in animal:
            owner[site] = i
            queue.append(site)
    head = 0
    while head < len(queue):
        c = queue[head]
        head += 1
        for n in neighbours(c):
            if n in animal and n not in block and n not in owner:
                owner[n] = owner[c]
                queue.append(n)
    if len(owner) != len(animal - block):
        return None
    parts = [set() for _ in groups]
    for c, i in owner.items():
        parts[i].add(c)
    return parts


# ---------------------------------------------------------------------------------------------
# Self tests: positive checks on small exact cases and negative controls.


def _expect_fail(label: str, fn) -> tuple[bool, str]:
    try:
        rep = fn()
    except VerificationError as exc:
        return True, f"{label}: rejected ({exc})"
    if isinstance(rep, Report) and not rep.ok:
        return True, f"{label}: rejected ({rep.errors[0]})"
    return False, f"{label}: NOT rejected"


def _find_nodes(derivation, rule, occ, forb, path=""):
    """Yield (node, occ, forb) for nodes of the given rule with their states."""
    r = derivation["rule"]
    if r == rule:
        yield derivation, occ, forb, path
    if r == "split":
        c = cell(derivation["at"])
        yield from _find_nodes(derivation["empty"], rule, occ, forb | {c}, path + "E")
        if c not in forb:
            yield from _find_nodes(derivation["full"], rule, occ | {c}, forb, path + "F")
    elif r == "peel":
        b = cell_set(derivation["block"], "block")
        yield from _find_nodes(derivation["then"], rule, occ - b, forb | b, path + "P")


def selftest(grammar: Grammar, max_size: int, sample: int) -> bool:
    ok_all = True
    say = print

    def check(cond: bool, msg: str):
        nonlocal ok_all
        ok_all &= cond
        say(("ok   " if cond else "FAIL ") + msg)

    z = grammar.zeta
    # 1. closed-form values on the smallest patterns
    for k in ("T023", "T002"):
        ev = Evaluator(grammar, catalogue_from_cert(grammar), z)
        v, _ = ev.evaluate(Entry(k, frozenset(), grammar.cert[k]))
        brute = count_animals(grammar.patterns[k].occ, grammar.patterns[k].forb, 12)
        exact = sum(Fraction(c) * z**n for n, c in enumerate(brute))
        check(v == exact, f"{k}: derived value equals brute-force F (finite class, {brute})")

    # 2. root injection of the goal: every fixed polyomino of size <= 8 has exactly one
    # translate in the goal class with the occupied cell at its lex-minimum
    goal = grammar.patterns[grammar.goal]
    fixed = [0, 1, 2, 6, 19, 63, 216, 760, 2725]
    lexmin_counts = [0] * 9

    def visit(a):
        if min(a) == next(iter(goal.occ)):
            lexmin_counts[len(a)] += 1

    enumerate_animals(goal.occ, goal.forb, 8, visit)
    check(lexmin_counts == fixed, f"goal class contains every fixed polyomino once via its lex-min cell {lexmin_counts}")
    check(root_injection_ok(goal, frozenset()), "goal passes the root-injection predicate")
    bad_goal = Pattern("bad", goal.occ, goal.forb | {(1, 0)})
    check(not root_injection_ok(bad_goal, frozenset()), "root predicate rejects a goal forbidding (1,0)")

    # 3. truncated F of the goal stays below its certified value
    counts = count_animals(goal.occ, goal.forb, 9)
    partial = sum(Fraction(c) * z**n for n, c in enumerate(counts))
    check(partial <= grammar.cert[grammar.goal],
          f"goal: sum_(n<=9) F_n zeta^n = {float(partial):.6f} <= cert {float(grammar.cert[grammar.goal]):.6f}")

    # 4. brute-force the injections behind every relax/cut/peel on sampled patterns
    names = sorted(grammar.patterns, key=lambda k: (len(grammar.patterns[k].occ), k))
    step = max(1, len(names) // sample)
    checked = defaultdict(int)
    violations = []
    placer = Placer(grammar.patterns)

    def embed_ok(name, occ, forb, part):
        pk = grammar.patterns[name]
        for g, t in placer.placements(name, occ):
            pre = Placer.pullback(g, t, forb)
            if pk.forb <= pre:
                img = Placer.pullback(g, t, part)
                if pk.occ <= img and not (img & pk.forb) and is_connected(img):
                    return True
        return False

    for name in names[::step]:
        pat = grammar.patterns[name]
        der = grammar.derivations[name]
        for node, occ, forb, path in _find_nodes(der, "relax", pat.occ, pat.forb):
            if len(occ) > max_size - 1:
                continue
            size = len(occ) + 3
            def visit_relax(a, node=node, occ=occ, forb=forb):
                if not embed_ok(node["to"], occ, forb, a):
                    violations.append(f"{name}{path} relax {node['to']}: {sorted(a)}")
            enumerate_animals(occ, forb, min(size, max_size), visit_relax)
            checked["relax"] += 1
        for rule in ("cut", "peel"):
            for node, occ, forb, path in _find_nodes(der, rule, pat.occ, pat.forb):
                if len(occ) > max_size - 1:
                    continue
                block = cell_set(node.get("block", []), "block")
                if rule == "cut":
                    groups = [cell_set(g, "g") for g in node["groups"]]
                    assign = [(cell(s), i) for s, i in node["assign"]]
                    parts = node["parts"]
                else:
                    groups = [occ - block]
                    assign = []
                    parts = None
                child_forb = check_cut_geometry(occ, forb, block, groups, assign, path)
                images: dict[tuple, frozenset] = {}
                def visit_cut(a, node=node, occ=occ, forb=forb, block=block, groups=groups,
                              assign=assign, parts=parts, child_forb=child_forb, rule=rule):
                    split = grow_partition(a, block, groups, assign)
                    if split is None:
                        violations.append(f"{name}{path} {rule}: growth leaves cells of {sorted(a)}")
                        return
                    key = tuple(frozenset(p) for p in split)
                    if key in images:
                        violations.append(f"{name}{path} {rule}: not injective")
                    images[key] = a
                    for i, p in enumerate(split):
                        if not is_connected(p) or not groups[i] <= p or p & child_forb[i]:
                            violations.append(f"{name}{path} {rule}: part {i} invalid for {sorted(a)}")
                        elif parts is not None and not embed_ok(parts[i], groups[i], child_forb[i], p):
                            violations.append(f"{name}{path} {rule}: part {i} does not embed in {parts[i]}")
                enumerate_animals(occ, forb, min(len(occ) + 3, max_size), visit_cut)
                checked[rule] += 1
    check(not violations, f"brute-force injections hold on sampled nodes {dict(checked)}"
          + ("" if not violations else f"; first violation {violations[0]}"))

    # 4b. truncated sums of every pattern stay below its certified weight
    over = []
    for name, pat in grammar.patterns.items():
        counts = count_animals(pat.occ, pat.forb, len(pat.occ) + 3)
        part = sum(Fraction(c) * z**n for n, c in enumerate(counts))
        if part > grammar.cert[name]:
            over.append(name)
    check(not over, f"sum over |A| <= |occ|+3 of zeta^|A| <= cert for all {len(grammar.patterns)} patterns"
          + (f"; violated by {over[:5]}" if over else ""))

    # 5. negative controls: each mutation must be rejected
    base_raw = grammar_to_json(grammar)

    def run(raw):
        g2 = grammar_from_json(raw)
        return verify(g2, catalogue_from_cert(g2), g2.zeta)

    # 5a. a real relax leaf whose target gains a forbidden cell that is unknown at the leaf
    node, occ, forb, path = next(_find_nodes(grammar.derivations[grammar.goal], "relax",
                                             goal.occ, goal.forb))
    target = node["to"]
    u = next(n for p in sorted(occ) for n in neighbours(p) if n not in occ and n not in forb)
    fits = [(g_, t_) for g_, t_ in placer.placements(target, occ)
            if grammar.patterns[target].forb <= Placer.pullback(g_, t_, forb)]
    added = {apply_inverse(g_, (u[0] - t_[0], u[1] - t_[1])) for g_, t_ in fits}
    raw = copy.deepcopy(base_raw)
    raw["patterns"][target]["forb"] += [list(c) for c in sorted(added)]
    good, msg = _expect_fail(f"goal leaf {path} relaxed to {target} with extra forbidden {sorted(added)}",
                             lambda: run(raw))
    check(good, msg)
    witness = []
    enumerate_animals(occ | {u}, forb, len(occ) + 2, lambda a: witness.append(a) if not witness else None)
    if witness:
        mut = Pattern(target, grammar.patterns[target].occ, grammar.patterns[target].forb | added)
        check(not any(Placer.pullback(g_, t_, witness[0]) & mut.forb == frozenset() for g_, t_ in fits),
              f"counterexample animal {sorted(witness[0])} of the leaf has no image in the mutated {target}")

    # 5a'. closed rule with an unknown neighbour; dropping a forbidden cell enlarges the class
    raw = copy.deepcopy(base_raw)
    lost = sorted(grammar.patterns["T023"].forb)[-1]
    raw["patterns"]["T023"]["forb"] = [list(c) for c in sorted(grammar.patterns["T023"].forb - {lost})]
    good, msg = _expect_fail("T023 closed after forgetting a forbidden neighbour", lambda: run(raw))
    check(good, msg)
    weaker = count_animals(grammar.patterns["T023"].occ, grammar.patterns["T023"].forb - {lost}, 3)
    strong = count_animals(grammar.patterns["T023"].occ, grammar.patterns["T023"].forb, 3)
    check(weaker[2] > strong[2],
          f"counterexample: dropping forb {lost} of T023 gives {weaker[2]} > {strong[2]} two-cell animals, "
          f"so relaxing such a state onto T023's weight is false")

    # 5b. self-relaxation (zero-shift cycle) with an absurd weight
    raw = copy.deepcopy(base_raw)
    raw["derivations"][grammar.goal] = {"rule": "relax", "to": grammar.goal}
    raw["cert"][grammar.goal] = "1/1000"
    good, msg = _expect_fail("goal relaxed to itself with weight 0.001", lambda: run(raw))
    check(good and partial > Fraction(1, 1000), msg + f" (true truncated F already {float(partial):.3f})")

    # 5c. the entry with least slack, lowered just below its derived value
    ev = Evaluator(grammar, catalogue_from_cert(grammar), z)
    derived = {k: ev.evaluate(Entry(k, frozenset(), v))[0] for k, v in grammar.cert.items()}
    k_min = min(derived, key=lambda k: grammar.cert[k] - derived[k])
    raw = copy.deepcopy(base_raw)
    lowered = derived[k_min] - Fraction(1, 10**15)
    raw["cert"][k_min] = f"{lowered.numerator}/{lowered.denominator}"
    good, msg = _expect_fail(f"{k_min} (slack {float(grammar.cert[k_min] - derived[k_min]):.2e}) "
                             f"lowered to derived value - 1e-15", lambda: run(raw))
    check(good, msg)

    # 5c'. a split on an already forbidden cell keeps only the empty branch
    raw = copy.deepcopy(base_raw)
    f0 = sorted(grammar.patterns["T023"].forb)[0]
    raw["derivations"]["T023"] = {"rule": "split", "at": list(f0), "empty": {"rule": "closed"},
                                  "full": {"rule": "relax", "to": "no-such-pattern"}}
    rep = run(raw)
    check(rep.ok, "split on a forbidden cell ignores the impossible full branch")

    # 5d. peel with an unknown neighbour of the block: A = L-tromino splits into two pieces
    occ = frozenset({(0, 0), (0, 1)})
    forb = grammar.patterns[grammar.goal].forb
    good, msg = _expect_fail("peel (0,0) while (1,0) is unknown",
                             lambda: check_cut_geometry(occ, forb, frozenset({(0, 0)}), [frozenset({(0, 1)})], [], "peel"))
    check(good, msg)
    tromino = frozenset({(0, 0), (0, 1), (1, 0)})
    check(not is_connected(tromino - {(0, 0)}), "counterexample: L-tromino minus (0,0) is disconnected")

    # 5e. assigned site not adjacent to its group
    occ = frozenset({(0, 0), (1, 0), (3, 0)})
    good, msg = _expect_fail("assigned site (4,1) not adjacent to group {(1,0)}",
                             lambda: check_cut_geometry(occ, frozenset(), frozenset(),
                                                        [frozenset({(0, 0)}), frozenset({(1, 0)}), frozenset({(3, 0)})],
                                                        [((4, 1), 1)], "cut"))
    check(good, msg)
    # counterexample: A = {(0,0),(1,0),(2,0),(3,0),(4,0),(4,1)}; group 1's seed {(1,0),(4,1)}
    # is disconnected, and its grown part cannot connect (4,1) without passing group 2.
    a = frozenset({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)})
    split = grow_partition(a, frozenset(), [frozenset({(0, 0)}), frozenset({(1, 0)}), frozenset({(3, 0)})], [((4, 1), 1)])
    check(split is not None and not is_connected(split[1]),
          f"counterexample: part of group 1 is {sorted(split[1]) if split else None}, disconnected")

    # 5f. groups that do not cover occ
    good, msg = _expect_fail("cut whose groups omit an occupied cell",
                             lambda: check_cut_geometry(frozenset({(0, 0), (1, 0)}), frozenset(), frozenset(),
                                                        [frozenset({(0, 0)})], [], "cut"))
    check(good, msg)

    # 5g. split on an occupied cell
    raw = copy.deepcopy(base_raw)
    raw["derivations"]["T023"] = {"rule": "split", "at": [0, 0], "empty": {"rule": "closed"}, "full": {"rule": "closed"}}
    good, msg = _expect_fail("split at an occupied cell", lambda: run(raw))
    check(good, msg)

    # 5h. refined witness with a weight below its derived value, and malformed extra sites
    cat = parse_witnesses(["T023 1"], grammar)
    good, msg = _expect_fail("witness T023 with weight 1e-12", lambda: _restricted_verify(grammar, cat, z, ["T023"]))
    check(good, msg)
    for label, line in (("an extra site inside occ", "T023 1 0 0"),
                        ("unsorted extra sites", "T023 1 5 5 1 1"),
                        ("an extra site already forbidden", "T023 1 1 0"),
                        ("an odd coordinate count", "T023 1 5")):
        good, msg = _expect_fail(f"witness with {label}", lambda line=line: parse_witnesses([line], grammar))
        check(good, msg)

    # 5i. the base catalogue rounded up to the 10^-12 witness grid
    rounded = parse_witnesses(base_witness_lines(grammar), grammar)
    rep = verify(grammar, rounded, z)
    check(rep.ok, f"unrefined catalogue on the 10^-12 grid verifies at the published zeta "
                  f"(min slack {float(rep.min_slack):.2e})" + ("" if rep.ok else f"; {rep.errors[0]}"))

    # 6. refined states lower weights only through cells really forbidden at the leaf
    base_cat = catalogue_from_cert(grammar)
    ev = Evaluator(grammar, base_cat, z)
    occ = grammar.patterns["T023"].occ
    forb = grammar.patterns["T023"].forb
    refined = {**base_cat, "T023": base_cat["T023"] + [Entry("T023", frozenset({(5, 5)}), Fraction(1, 10**12))]}
    ev2 = Evaluator(grammar, refined, z)
    pick = ev2.best_fit("T023", occ, forb, "test")
    check(pick.extra == frozenset(), "a refined state whose extra site is not forbidden at the leaf is not chosen")
    pick = ev2.best_fit("T023", occ, forb | {(5, 5)}, "test")
    check(pick.extra == frozenset({(5, 5)}), "a refined state is chosen when the leaf forbids its extra site")

    # 6b. end to end: refine the targets of the goal's relax leaves by the forbidden cells really
    # present there (within one king step of the target's occ), certify each refined state through
    # its base tree, then verify the enlarged catalogue and compare the goal's derived value.
    refs = set()
    leaves = [(node["to"], occ, forb) for node, occ, forb, _ in
              _find_nodes(grammar.derivations[grammar.goal], "relax", goal.occ, goal.forb)]
    for node, occ, forb, path in _find_nodes(grammar.derivations[grammar.goal], "cut", goal.occ, goal.forb):
        groups = [cell_set(g_, "g") for g_ in node["groups"]]
        child = check_cut_geometry(occ, forb, cell_set(node.get("block", []), "b"), groups,
                                   [(cell(s), i) for s, i in node["assign"]], path)
        leaves += [(node["parts"][i], groups[i], child[i]) for i in range(len(groups))]
    for target, occ, forb in leaves:
        pk = grammar.patterns[target]
        ring = {(p[0] + dx, p[1] + dy) for p in pk.occ for dx in (-1, 0, 1) for dy in (-1, 0, 1)}
        for g_, t_ in placer.placements(target, occ):
            pre = Placer.pullback(g_, t_, forb)
            if pk.forb <= pre:
                extra = frozenset((pre - pk.forb - pk.occ) & ring)
                if extra:
                    refs.add((target, extra))
    lines = list(base_witness_lines(grammar))
    for target, extra in sorted(refs, key=lambda r: (r[0], sorted(r[1]))):
        v, _ = ev.evaluate(Entry(target, extra, Fraction(0)))
        lines.append(" ".join([target, str(ceil_weight(v))] + [f"{x} {y}" for x, y in sorted(extra)]))
    refined_cat = parse_witnesses(lines, grammar)
    rep = verify(grammar, refined_cat, z)
    goal_entry = Entry(grammar.goal, frozenset(), grammar.cert[grammar.goal])
    before = ev.evaluate(goal_entry)[0]
    after = Evaluator(grammar, refined_cat, z).evaluate(goal_entry)[0]
    check(rep.ok and after < before,
          f"{len(refs)} refined states from the goal's cut parts verify; goal derived value drops by "
          f"{float(before - after):.3e}" + ("" if rep.ok else f"; {rep.errors[0]}"))
    return ok_all


def _restricted_verify(grammar, catalogue, zeta, names):
    ev = Evaluator(grammar, catalogue, zeta)
    for k in names:
        for e in ev.cat.get(k, []):
            v, _ = ev.evaluate(e)
            if v > e.weight:
                raise VerificationError(f"{k}: derived {float(v):.6g} exceeds weight {float(e.weight):.6g}")
    return None


def grammar_to_json(g: Grammar) -> dict:
    return {
        "goal": g.goal,
        "patterns": {k: {"occ": [list(c) for c in sorted(p.occ)], "forb": [list(c) for c in sorted(p.forb)]}
                     for k, p in g.patterns.items()},
        "derivations": copy.deepcopy(g.derivations),
        "zeta": f"{g.zeta.numerator}/{g.zeta.denominator}",
        "cert": {k: f"{v.numerator}/{v.denominator}" for k, v in g.cert.items()},
    }


def ceil_weight(v: Fraction) -> int:
    v = v * WEIGHT_DENOMINATOR
    return -((-v.numerator) // v.denominator)


def base_witness_lines(grammar: Grammar) -> list[str]:
    """The unrefined catalogue with weights rounded up to the 10^-12 grid."""
    return [f"{k}\t{ceil_weight(grammar.cert[k])}" for k in sorted(grammar.cert)]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("certificate", nargs="?", default="certificate.json.gz")
    ap.add_argument("--witnesses", help="refined-state catalogue: BASE WEIGHT X1 Y1 ... per line")
    ap.add_argument("--bound", nargs=2, type=int, metavar=("NUM", "DEN"),
                    help="test lambda = NUM/DEN, i.e. zeta = DEN/NUM (default: the certificate's zeta)")
    ap.add_argument("--selftest", action="store_true", help="run brute-force cross-checks and negative controls")
    ap.add_argument("--max-size", type=int, default=8, help="largest animal in brute-force checks")
    ap.add_argument("--sample", type=int, default=60, help="patterns sampled for brute-force checks")
    ap.add_argument("--write-base-witnesses", metavar="PATH", help="write the unrefined catalogue on the 10^-12 grid")
    ap.add_argument("--series", nargs=2, metavar=("PATTERN", "N"),
                    help="print brute-force class sizes of PATTERN up to N cells and partial sums at zeta")
    args = ap.parse_args(argv)

    grammar = load_grammar(args.certificate)
    if args.series:
        name, top = args.series[0], int(args.series[1])
        pat = grammar.patterns[name]
        counts = count_animals(pat.occ, pat.forb, top)
        partial = Fraction(0)
        for n, c in enumerate(counts):
            partial += c * grammar.zeta**n
            ratio = counts[n] / counts[n - 1] if n and counts[n - 1] else float("nan")
            print(f"{n}\t{c}\tterm {float(c * grammar.zeta**n):.6f}\tratio {ratio:.4f}\tpartial {float(partial):.6f}")
        print(f"cert[{name}] = {float(grammar.cert[name]):.6f}")
        return 0
    zeta = grammar.zeta
    if args.bound:
        num, den = args.bound
        if not (num > den > 0):
            print("--bound needs NUM > DEN > 0", file=sys.stderr)
            return 2
        zeta = Fraction(den, num)
    if args.write_base_witnesses:
        with open(args.write_base_witnesses, "w") as fh:
            fh.write("\n".join(base_witness_lines(grammar)) + "\n")
        print(f"wrote {args.write_base_witnesses}")
        return 0
    if args.selftest:
        return 0 if selftest(grammar, args.max_size, args.sample) else 1
    catalogue = load_witnesses(args.witnesses, grammar) if args.witnesses else catalogue_from_cert(grammar)
    report = verify(grammar, catalogue, zeta)
    print("\n".join(report.lines()))
    if report.ok:
        print(f"CONCLUSION: sum_n a_n zeta^n <= {float(report.root_weight):.12f} at zeta = {zeta}, "
              f"hence Klarner's constant <= {report.lam} = {float(report.lam):.6f}")
    return 0 if report.ok else 1


if __name__ == "__main__":
    sys.exit(main())
