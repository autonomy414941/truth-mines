"""Check that a list of words is a neighbourly k-code, and report triangles.

    python3 check_code.py k FILE     (FILE may be - for standard input)
    python3 check_code.py            (self-check C_1..C_7 and bundled 5-codes)
"""
import itertools
import pathlib
import sys


def check(words, k):
    if not words:
        raise ValueError("empty code")
    n = len(words[0])
    if not all(len(w) == n for w in words):
        raise ValueError("inconsistent word lengths")
    if not all(set(w) <= set("01*") for w in words):
        raise ValueError("invalid alphabet letters")
    if not all(sum(ch != "*" for ch in w) == k for w in words):
        raise ValueError(f"word weight does not equal k={k}")
    sup = [frozenset(i for i, ch in enumerate(w) if ch != "*") for w in words]
    if len(set(sup)) != len(words):
        raise ValueError("duplicate supports")
    for u, v in itertools.combinations(words, 2):
        conf = sum(1 for a, b in zip(u, v) if {a, b} == {"0", "1"})
        if conf != 1:
            raise ValueError(f"expected exactly 1 conflict, got {conf}: {(u, v)}")
    tri = 0
    for u, v, w in itertools.combinations(words, 3):
        same = sum(1 for a, b, c in zip(u, v, w) if a == b == c and a != "*")
        if same >= k - 2:
            tri += 1
    return tri


def pad(words, k):
    """Give each word private columns (bit 0) until it has weight k."""
    extra = [k - sum(ch != "*" for ch in w) for w in words]
    if any(e < 0 for e in extra):
        raise ValueError(f"word has weight exceeding k={k}")
    total = sum(extra)
    out, pos = [], 0
    for w, e in zip(words, extra):
        tail = ["*"] * total
        for j in range(e):
            tail[pos + j] = "0"
        pos += e
        out.append(w + "".join(tail))
    return out


def read_words(lines):
    return [line.strip() for line in lines if line.strip() and not line.lstrip().startswith("#")]


def self_check():
    here = pathlib.Path(__file__).resolve().parent
    if str(here) not in sys.path:
        sys.path.insert(0, str(here))
    import tree_code

    for k in range(1, 8):
        words = pad(tree_code.render(tree_code.tree_code(k)), k)
        expected = (2 ** (k + 1)) // 3
        if len(words) != expected:
            raise RuntimeError(f"C_{k}: expected {expected} words, got {len(words)}")
        tri = check(words, k)
        if tri != 0:
            raise RuntimeError(f"C_{k}: expected 0 triangles, got {tri}")
        print(f"C_{k}: {len(words)} words, triangle-free neighbourly {k}-code OK")

    for filename, expected_n in (
        ("sat-found-21-word-code.txt", 21),
        ("four-word-obstruction-code.txt", 4),
    ):
        with (here / filename).open(encoding="utf-8") as fh:
            words = pad(read_words(fh), 5)
        if len(words) != expected_n:
            raise RuntimeError(f"{filename}: expected {expected_n} words, got {len(words)}")
        tri = check(words, 5)
        if tri != 0:
            raise RuntimeError(f"{filename}: expected 0 triangles, got {tri}")
        print(f"{filename}: {len(words)} words, triangle-free neighbourly 5-code OK")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        self_check()
    else:
        if len(sys.argv) != 3:
            raise SystemExit("Usage: python3 check_code.py [k FILE]")
        k = int(sys.argv[1])
        if sys.argv[2] == "-":
            words = pad(read_words(sys.stdin), k)
        else:
            with open(sys.argv[2], encoding="utf-8") as fh:
                words = pad(read_words(fh), k)
        print(len(words), "words, neighbourly", k, "code; triangles:", check(words, k))
