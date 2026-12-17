#!/usr/bin/env python3
"""Independent checker: shortest word w with q not in Q.w, strong connectivity,
synchronization, by plain BFS over frozensets (no bit tricks)."""
import sys, json
from collections import deque

def apply(S, f):
    return frozenset(f[x] for x in S)

def shortest_avoid(letters, q):
    n = len(letters[0])
    Q = frozenset(range(n))
    prev = {Q: None}
    dq = deque([Q])
    while dq:
        S = dq.popleft()
        if q not in S:
            w = []
            while prev[S] is not None:
                P, l = prev[S]
                w.append(l)
                S = P
            return w[::-1]
        for l, f in enumerate(letters):
            T = apply(S, f)
            if T not in prev:
                prev[T] = (S, l)
                dq.append(T)
    return None

def strongly_connected(letters):
    n = len(letters[0])
    adj = [set(f[x] for f in letters) for x in range(n)]
    def reach(src, g):
        seen = {src}; st = [src]
        while st:
            x = st.pop()
            for y in g[x]:
                if y not in seen:
                    seen.add(y); st.append(y)
        return seen
    radj = [set() for _ in range(n)]
    for x in range(n):
        for y in adj[x]:
            radj[y].add(x)
    return len(reach(0, adj)) == n and len(reach(0, radj)) == n

def synchronizing(letters):
    n = len(letters[0])
    Q = frozenset(range(n))
    seen = {Q}; dq = deque([Q])
    while dq:
        S = dq.popleft()
        if len(S) == 1:
            return True
        for f in letters:
            T = apply(S, f)
            if T not in seen:
                seen.add(T); dq.append(T)
    return False

def check_word(letters, q, w):
    S = set(range(len(letters[0])))
    for l in w:
        S = {letters[l][x] for x in S}
    return q not in S

if __name__ == "__main__":
    data = json.loads(sys.argv[1])  # {"letters": [[...],[...]], "q": int}
    L, q = data["letters"], data["q"]
    n = len(L[0])
    w = shortest_avoid(L, q)
    thr = {p: (len(x) if (x := shortest_avoid(L, p)) is not None else None) for p in range(n)}
    print("n", n, "q", q, "shortest", w, "len", None if w is None else len(w),
          "word_ok", w is not None and check_word(L, q, w),
          "SC", strongly_connected(L), "sync", synchronizing(L), "all_thr", thr)
