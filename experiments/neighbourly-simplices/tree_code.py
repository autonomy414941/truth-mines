"""Triangle-free neighbourly k-codes with floor(2^(k+1)/3) words.

C_1 is one word of weight 1 and C_2 = {00*, 1*0}.  For k >= 3, C_k consists of
- the 2^(k-1) leaves of a complete binary tree of depth k-1 with a distinct
  position at each internal node; each leaf records its path, and gets bit 0
  at a position alpha if it is a left child and at a position beta otherwise;
- the words 1 (alpha) 1 (beta) w for w in C_(k-2), on fresh positions.
So |C_k| = 2^(k-1) + |C_(k-2)|.

    python3 tree_code.py k      # prints C_k, one word per line
"""
import itertools
import sys


def tree_code(k):
    """Return C_k as a list of dicts {position: bit}; positions are tuples."""
    if k == 1:
        return [{("p",): 0}]
    if k == 2:
        return [{("p",): 0, ("q",): 0}, {("p",): 1, ("r",): 0}]
    words = []
    for path in itertools.product((0, 1), repeat=k - 1):
        word = {("node",) + path[:i]: path[i] for i in range(k - 1)}
        word[("alpha",) if path[-1] == 0 else ("beta",)] = 0
        words.append(word)
    for w in tree_code(k - 2):
        word = {("alpha",): 1, ("beta",): 1}
        word.update({("sub",) + pos: bit for pos, bit in w.items()})
        words.append(word)
    return words


def render(words):
    positions = sorted({p for w in words for p in w}, key=str)
    return ["".join(str(w[p]) if p in w else "*" for p in positions) for w in words]


if __name__ == "__main__":
    print("\n".join(render(tree_code(int(sys.argv[1])))))
