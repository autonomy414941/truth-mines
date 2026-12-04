"""Openly disjoint cycles through a vertex of a digraph.

A digraph is a dict: vertex -> set of out-neighbours. A pair of opposite arcs is a cycle of
length two. Cycles through v are openly disjoint when any two of them share only v.
"""
from collections import deque


def cycles_through(out, v):
    """Largest number of openly disjoint cycles through v (unit-capacity maximum flow)."""
    # Node (u, 0) is "u in", (u, 1) is "u out". Source is (v, 1), sink is (v, 0).
    cap = {}

    def add(a, b):
        cap.setdefault(a, {})[b] = 1
        cap.setdefault(b, {}).setdefault(a, 0)

    for u in out:
        if u != v:
            add((u, 0), (u, 1))
        for w in out[u]:
            add((u, 1), (w, 0))
    source, sink = (v, 1), (v, 0)
    flow = 0
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            a = queue.popleft()
            for b, c in cap.get(a, {}).items():
                if c > 0 and b not in parent:
                    parent[b] = a
                    queue.append(b)
        if sink not in parent:
            return flow
        b = sink
        while parent[b] is not None:
            a = parent[b]
            cap[a][b] -= 1
            cap[b][a] += 1
            b = a
        flow += 1


def largest_count(out):
    """c(D): the largest number of openly disjoint cycles through one vertex."""
    return max(cycles_through(out, v) for v in out)


def meets_every_cycle(out, v, separator):
    """True when v is not in separator and every cycle through v contains a vertex of it."""
    if v in separator:
        return False
    seen = set()
    stack = [w for w in out[v] if w not in separator]
    while stack:
        u = stack.pop()
        if u == v:
            return False
        if u in seen:
            continue
        seen.add(u)
        stack.extend(w for w in out[u] if w not in separator and w not in seen)
    return True


def degree_defects(vertex_list, arc_list, r):
    """Problems that stop the arc list from being a simple r-regular digraph; empty when none."""
    problems = []
    if not vertex_list:
        problems.append("there is no vertex")
    known = set(vertex_list)
    if len(known) != len(vertex_list):
        problems.append("a vertex is listed twice")
    if len(set(arc_list)) != len(arc_list):
        problems.append("an arc occurs twice")
    out_degree = dict.fromkeys(vertex_list, 0)
    in_degree = dict.fromkeys(vertex_list, 0)
    for u, w in arc_list:
        if u not in known or w not in known:
            problems.append(f"arc {u} -> {w} leaves the vertex set")
            continue
        if u == w:
            problems.append(f"loop at {u}")
        out_degree[u] += 1
        in_degree[w] += 1
    for u in vertex_list:
        if out_degree[u] != r or in_degree[u] != r:
            problems.append(f"{u} has out-degree {out_degree[u]} and in-degree {in_degree[u]}")
    return problems
