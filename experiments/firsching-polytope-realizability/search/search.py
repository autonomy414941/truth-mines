"""Random-restart search for a realization (MODE free) or an inscribed realization (MODE sphere).

Usage: search.py MODE FACETS SEED SECONDS OUT_JSONL [START_JSON]
Each restart places the vertices one at a time, each at a point with positive margin, and gives up when a
vertex has no room. A complete placement is then improved by coordinate sweeps and sequential linear
programming, written to OUT_JSONL, and ends the run. With
START_JSON the run only improves the given configuration; in mode free it then raises the margin that
rounding the coordinates must respect (see Search.slp).
"""
import json
import sys
import time

import numpy as np

from search_tools import Search, Sphere, read_facets


def main():
    mode, facets, seed, seconds, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
    S = Sphere(read_facets(facets))
    rng = np.random.default_rng(seed)
    search = Search(S, mode, rng)
    end = time.time() + seconds
    with open(out, "w") as f:
        def record(P, **info):
            f.write(json.dumps(dict(info, points=P.tolist())) + "\n")
            f.flush()

        if len(sys.argv) > 6:
            P = np.array(json.load(open(sys.argv[6]))["points"], dtype=float)
            P, m = search.improve(P, rounds=1000, patience=8)
            if mode == "free":
                P = search.slp(P, steps=3000, robust=True)
            m, r = S.values(P).min(), S.robust_values(P).min()
            record(P, seed=seed, margin=m, robust_margin=r)
            print("polished", m, r, flush=True)
            return
        tries, depths = 0, [0] * (S.n + 1)
        while time.time() < end:
            tries += 1
            P, depth = search.incremental()
            depths[depth] += 1
            if P is None or S.values(P).min() <= 0:
                if tries % 200 == 0:
                    print(json.dumps({"tries": tries, "depths": depths}), flush=True)
                continue
            m0 = S.values(P).min()
            P, m = search.improve(P)
            record(P, seed=seed, tries=tries, margin=m, placed_margin=m0)
            print("FOUND", seed, tries, m0, m, flush=True)
            return
        print(json.dumps({"none": seed, "tries": tries, "depths": depths}), flush=True)


if __name__ == "__main__":
    main()
