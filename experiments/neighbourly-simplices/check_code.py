"""Check that a list of words is a neighbourly k-code, and report triangles.

    python3 check_code.py k FILE     (FILE may be - for standard input)
"""
import itertools, sys
def check(words, k):
    n = len(words[0])
    assert all(len(w) == n for w in words)
    assert all(set(w) <= set("01*") for w in words), "letters"
    assert all(sum(ch != '*' for ch in w) == k for w in words), "weight"
    sup = [frozenset(i for i, ch in enumerate(w) if ch != '*') for w in words]
    assert len(set(sup)) == len(words), "supports"
    for u, v in itertools.combinations(words, 2):
        conf = sum(1 for a, b in zip(u, v) if {a, b} == {'0', '1'})
        assert conf == 1, (u, v, conf)
    tri = 0
    for u, v, w in itertools.combinations(words, 3):
        same = sum(1 for a, b, c in zip(u, v, w) if a == b == c and a != '*')
        if same >= k - 2:
            tri += 1
    return tri
def pad(words, k):
    """Give each word private columns (bit 0) until it has weight k."""
    extra = [k - sum(ch != '*' for ch in w) for w in words]
    total = sum(extra)
    out, pos = [], 0
    for w, e in zip(words, extra):
        tail = ['*'] * total
        for j in range(e):
            tail[pos + j] = '0'
        pos += e
        out.append(w + ''.join(tail))
    return out
if __name__ == "__main__":
    k = int(sys.argv[1])
    source = sys.stdin if sys.argv[2] == "-" else open(sys.argv[2])
    words = pad([l.strip() for l in source if l.strip()], k)
    print(len(words), "words, neighbourly", k, "code; triangles:", check(words, k))
