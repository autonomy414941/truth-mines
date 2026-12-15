"""Self-contained cross-checks for leafed.c, trees.c, and core_leaves.c.

Generates complete small catalogues of connected graphs (orders 1..5) and trees
(orders 2..9) in pure Python, pipes them through the compiled C engines and the
brute-force verifiers, and supports genuine tampered negative checks plus the
full nauty+PARI search runner for the heavy claim.
"""
import argparse
from itertools import permutations
from pathlib import Path
import shutil
import subprocess
import sys

# OEIS A001349: connected unlabeled graphs on n vertices.
CONNECTED_COUNTS = {1: 1, 2: 1, 3: 2, 4: 6, 5: 21}

# OEIS A000055: unlabeled trees on n vertices.
TREE_COUNTS = {2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def encode_graph6(n, edges):
    edge_set = set()
    for u, v in edges:
        if u > v:
            u, v = v, u
        edge_set.add((u, v))
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (i, j) in edge_set else 0)
    while len(bits) % 6 != 0:
        bits.append(0)
    chars = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        val = 0
        for b in bits[k : k + 6]:
            val = (val << 1) | b
        chars.append(chr(val + 63))
    return "".join(chars)


def is_connected(n, adj):
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def canonical_graph_edges(n, edges):
    best = None
    for perm in permutations(range(n)):
        mapped = tuple(sorted((min(perm[u], perm[v]), max(perm[u], perm[v])) for u, v in edges))
        if best is None or mapped < best:
            best = mapped
    return best


def all_connected_graph6(n):
    if n == 1:
        return ["@"]
    pairs = [(i, j) for j in range(1, n) for i in range(j)]
    seen = set()
    result = []
    for mask in range(1 << len(pairs)):
        if mask.bit_count() < n - 1:
            continue
        adj = [set() for _ in range(n)]
        edges = []
        for bit, (u, v) in enumerate(pairs):
            if (mask >> bit) & 1:
                adj[u].add(v)
                adj[v].add(u)
                edges.append((u, v))
        if not is_connected(n, adj):
            continue
        canon = canonical_graph_edges(n, edges)
        if canon not in seen:
            seen.add(canon)
            result.append(encode_graph6(n, canon))
    require(
        len(result) == CONNECTED_COUNTS[n],
        f"connected graph count mismatch at order {n}: {len(result)} != {CONNECTED_COUNTS[n]}",
    )
    return sorted(result)


def tree_canonical_signature(parents):
    n = len(parents)
    adj = [set() for _ in range(n)]
    for v in range(1, n):
        p = parents[v] - 1
        adj[v].add(p)
        adj[p].add(v)

    # Peel leaves to locate the 1 or 2 tree centers.
    deg = [len(adj[v]) for v in range(n)]
    alive = set(range(n))
    while len(alive) > 2:
        leaves = [v for v in alive if deg[v] <= 1]
        for u in leaves:
            alive.remove(u)
            for w in adj[u]:
                if w in alive:
                    deg[w] -= 1

    def ahu(root, parent):
        children = sorted(ahu(w, root) for w in adj[root] if w != parent)
        return tuple(children)

    return min(ahu(center, -1) for center in alive)


def all_trees_parent_arrays(max_order):
    by_order = {2: [(0, 1)]}
    for n in range(3, max_order + 1):
        seen = set()
        next_trees = []
        for parent in by_order[n - 1]:
            for attach in range(1, n):
                cand = parent + (attach,)
                sig = tree_canonical_signature(cand)
                if sig not in seen:
                    seen.add(sig)
                    next_trees.append(cand)
        require(
            len(next_trees) == TREE_COUNTS[n],
            f"tree count mismatch at order {n}: {len(next_trees)} != {TREE_COUNTS[n]}",
        )
        by_order[n] = next_trees
    return by_order


def run_checked(argv, stdin_text):
    proc = subprocess.run(argv, input=stdin_text, text=True, capture_output=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"command failed ({proc.returncode}): {' '.join(argv)}\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout, proc.stderr


def parse_checked_count(stdout_text, label):
    lines = [line.strip() for line in stdout_text.splitlines() if line.strip()]
    require(len(lines) == 1 and lines[0].startswith("checked "), f"{label}: unexpected output {stdout_text!r}")
    return int(lines[0].split()[1])


def verify_c_engines(family_dir, leafed_exe, trees_exe, core_exe):
    py = [sys.executable, "-E", "-B", "-O"]
    brute_leafed = str(family_dir / "brute_check.py")
    brute_trees = str(family_dir / "brute_check_trees.py")
    brute_core = str(family_dir / "brute_check_core.py")

    leafed_a_total = 0
    leafed_g_total = 0
    for m in (2, 3, 4, 5):
        g6_text = "\n".join(all_connected_graph6(m)) + "\n"
        out_a, _ = run_checked([leafed_exe, "-a"], g6_text)
        chk_a, _ = run_checked(py + [brute_leafed], out_a)
        cnt_a = parse_checked_count(chk_a, f"leafed -a order {m}")
        expected_a = CONNECTED_COUNTS[m] * m
        require(cnt_a == expected_a, f"leafed -a order {m}: checked {cnt_a} != {expected_a}")
        leafed_a_total += cnt_a

        out_g, _ = run_checked([leafed_exe, "-g"], g6_text)
        chk_g, _ = run_checked(py + [brute_leafed], out_g)
        cnt_g = parse_checked_count(chk_g, f"leafed -g order {m}")
        require(cnt_g > 0, f"leafed -g order {m}: checked {cnt_g} == 0")
        leafed_g_total += cnt_g

    trees_by_order = all_trees_parent_arrays(9)
    trees_total = 0
    for n in range(2, 10):
        tree_text = "\n".join(" ".join(str(x) for x in t) for t in trees_by_order[n]) + "\n"
        out_t, _ = run_checked([trees_exe, "-a"], tree_text)
        chk_t, _ = run_checked(py + [brute_trees], out_t)
        cnt_t = parse_checked_count(chk_t, f"trees -a order {n}")
        require(cnt_t == TREE_COUNTS[n], f"trees -a order {n}: checked {cnt_t} != {TREE_COUNTS[n]}")
        trees_total += cnt_t

        out_filter, _ = run_checked([trees_exe], tree_text)
        for line in out_filter.splitlines():
            require(not line.startswith("NOT_SUNLIKE"), f"unexpected NOT_SUNLIKE tree at order {n}: {line}")

    core_total = 0
    for r, max_m in ((1, 4), (2, 4), (3, 3), (4, 2), (5, 1)):
        g6_text = "\n".join(all_connected_graph6(r)) + "\n"
        out_c, _ = run_checked([core_exe, str(max_m), "-a"], g6_text)
        chk_c, _ = run_checked(py + [brute_core], out_c)
        cnt_c = parse_checked_count(chk_c, f"core_leaves r={r} M={max_m}")
        expected_c = CONNECTED_COUNTS[r] * ((max_m + 1) ** r) - (1 if r == 1 else 0)
        require(cnt_c == expected_c, f"core_leaves r={r} M={max_m}: checked {cnt_c} != {expected_c}")
        core_total += cnt_c

    print(
        f"PASS c-engines: leafed_a={leafed_a_total} leafed_g={leafed_g_total} "
        f"trees={trees_total} core_leaves={core_total}"
    )


def run_negative(family_dir, mode, leafed_exe, trees_exe, core_exe):
    py = [sys.executable, "-E", "-B", "-O"]
    if mode == "negative-leafed":
        g6_text = "\n".join(all_connected_graph6(4)) + "\n"
        out_a, _ = run_checked([leafed_exe, "-a"], g6_text)
        lines = out_a.splitlines()
        require(len(lines) > 0, "empty leafed -a output")
        parts = lines[0].split()
        parts[3] = str(int(parts[3]) + 1)
        lines[0] = " ".join(parts)
        proc = subprocess.run(
            py + [str(family_dir / "brute_check.py")],
            input="\n".join(lines) + "\n",
            text=True,
            capture_output=True,
        )
    elif mode == "negative-trees":
        trees_6 = all_trees_parent_arrays(6)[6]
        tree_text = "\n".join(" ".join(str(x) for x in t) for t in trees_6) + "\n"
        out_t, _ = run_checked([trees_exe, "-a"], tree_text)
        lines = out_t.splitlines()
        require(len(lines) > 0, "empty trees -a output")
        head, parents, flag = lines[0].split(" | ")
        flipped = "0" if flag.strip() == "1" else "1"
        lines[0] = f"{head} | {parents} | {flipped}"
        proc = subprocess.run(
            py + [str(family_dir / "brute_check_trees.py")],
            input="\n".join(lines) + "\n",
            text=True,
            capture_output=True,
        )
    elif mode == "negative-core":
        g6_text = "\n".join(all_connected_graph6(3)) + "\n"
        out_c, _ = run_checked([core_exe, "2", "-a"], g6_text)
        lines = out_c.splitlines()
        require(len(lines) > 0, "empty core_leaves output")
        head, graph, flag = lines[0].split(" | ")
        head_parts = head.split()
        head_parts[2] = str(int(head_parts[2]) + 1)
        lines[0] = f"{' '.join(head_parts)} | {graph} | {flag}"
        proc = subprocess.run(
            py + [str(family_dir / "brute_check_core.py")],
            input="\n".join(lines) + "\n",
            text=True,
            capture_output=True,
        )
    else:
        raise RuntimeError(f"unknown negative mode: {mode}")

    if proc.stdout:
        sys.stdout.write(proc.stdout)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    sys.exit(proc.returncode)


def find_tool(candidates):
    for name in candidates:
        path = shutil.which(name)
        if path:
            return path
    raise RuntimeError(f"required external tool not found on PATH: {', '.join(candidates)}")


def run_nauty_pipeline(family_dir, tmp_dir, leafed_exe, trees_exe, core_exe):
    geng = find_tool(["geng", "nauty-geng"])
    gentreeg = find_tool(["gentreeg", "nauty-gentreeg"])
    py = [sys.executable, "-E", "-B", "-O"]
    tmp = Path(tmp_dir)
    tmp.mkdir(parents=True, exist_ok=True)

    def pipe_to_file(gen_argv, engine_argv, out_path):
        with out_path.open("w", encoding="utf-8") as fout:
            p1 = subprocess.Popen(gen_argv, stdout=subprocess.PIPE)
            p2 = subprocess.Popen(engine_argv, stdin=p1.stdout, stdout=fout)
            if p1.stdout is not None:
                p1.stdout.close()
            rc2 = p2.wait()
            rc1 = p1.wait()
            require(rc1 == 0 and rc2 == 0, f"pipeline failed: {gen_argv} | {engine_argv} ({rc1}, {rc2})")

    # 1. Connected graphs up to order 10 (whole) and orders 11..12 (with a leaf).
    for m in range(2, 11):
        out = tmp / f"whole-{m}.txt"
        pipe_to_file([geng, "-cq", str(m)], [leafed_exe, "-g"], out)
        run_checked(py + [str(family_dir / "real_roots.py"), str(out)], "")
    for m in (10, 11):
        out = tmp / f"leafed-H{m}.txt"
        pipe_to_file([geng, "-cq", str(m)], [leafed_exe, "-d"], out)
        run_checked(py + [str(family_dir / "real_roots.py"), str(out)], "")

    # 2. All trees up to order 24.
    for n in range(2, 25):
        out = tmp / f"trees-{n}.txt"
        pipe_to_file([gentreeg, "-pq", str(n)], [trees_exe], out)
        run_checked(py + [str(family_dir / "real_roots_tagged.py"), str(out)], "")

    # 3. Core graphs: r <= 8 with M = 4, and r = 9 with M = 2.
    for r in range(1, 9):
        out = tmp / f"core-r{r}-M4.txt"
        pipe_to_file([geng, "-cq", str(r)], [core_exe, "4"], out)
        run_checked(py + [str(family_dir / "real_roots_tagged.py"), str(out)], "")
    out_r9 = tmp / "core-r9-M2.txt"
    pipe_to_file([geng, "-cq", "9"], [core_exe, "2"], out_r9)
    run_checked(py + [str(family_dir / "real_roots_tagged.py"), str(out_r9)], "")

    print("PASS exhaustive-oboudi-search: connected<=12, trees<=24, cores r<=8 M=4 and r=9 M=2")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leafed_exe")
    parser.add_argument("trees_exe")
    parser.add_argument("core_exe")
    parser.add_argument(
        "--mode",
        choices=["positive", "negative-leafed", "negative-trees", "negative-core", "nauty-search"],
        default="positive",
    )
    parser.add_argument("--tmp-dir", default=".")
    args = parser.parse_args()
    family_dir = Path(__file__).resolve().parent

    if args.mode == "positive":
        verify_c_engines(family_dir, args.leafed_exe, args.trees_exe, args.core_exe)
    elif args.mode == "nauty-search":
        run_nauty_pipeline(family_dir, args.tmp_dir, args.leafed_exe, args.trees_exe, args.core_exe)
    else:
        run_negative(family_dir, args.mode, args.leafed_exe, args.trees_exe, args.core_exe)


if __name__ == "__main__":
    main()
