"""Exact checks for the three-player circuit with encoded transmissions.

Each of the six directed edges carries a logical qubit. Every Bell label is a
pair of X and Z masks. The classical reversible network gives exact affine
wire values in all X masks, and an exact character for every Z mask. No
large tensor needs to be replaced by a floating point approximation.
"""

from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

PLAYERS = "ABC"
PAIRS = tuple(combinations(PLAYERS, 2))
DIRECTED = tuple((u, v) for u in PLAYERS for v in PLAYERS if u != v)


def gf2_rank(rows):
    basis = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j in basis:
                row ^= basis[j]
            else:
                basis[j] = row
                break
    return len(basis)


def tensor_mask(mask, word):
    return (mask & word).bit_count() & 1


class Circuit:
    """An integer is an affine linear form. Bit 0 is its constant term.

    Bits 1,2 are the free input, and each later bit is a separate X fault.
    For each wire we retain its value immediately before X. This is exactly
    the coefficient of the paired phase fault in the branch character.
    """

    def __init__(self, k, rhs):
        self.k = k
        self.owner = []
        self.before = []
        self.packets = {}
        self.extra = {u: [] for u in PLAYERS}

        # First round. B and C send the two input qubits to A.
        x, y = 2, 4
        xb = self.send("B", "A", self.wire("B", x))
        yc = self.send("C", "A", self.wire("C", y))

        # Second round. A evaluates the parity and crosses the routes.
        xa = self.receive("B", "A", xb)
        ya = self.receive("C", "A", yc)
        za = self.wire("A", 0) ^ rhs ^ xa ^ ya
        xc = self.send("A", "C", xa)
        yb = self.send("A", "B", ya)

        # Third round. B and C relay the messages back to their owners.
        xx = self.send("C", "B", self.receive("A", "C", xc))
        yy = self.send("B", "C", self.receive("A", "B", yb))
        self.reports = {"A": za, "B": self.receive("C", "B", xx),
                        "C": self.receive("B", "C", yy)}

    def wire(self, vertex, value):
        self.owner.append(vertex)
        self.before.append(value)
        return value ^ (1 << (len(self.owner) + 2))

    def send(self, u, v, value):
        # A fresh reversible repetition encoder. Each ancilla has its
        # own input label, plus each outgoing transmission has a label.
        src = [value] + [value ^ self.wire(u, 0) for _ in range(self.k - 1)]
        self.packets[u, v] = [(x, self.wire(u, x)) for x in src]
        return [x for _, x in self.packets[u, v]]

    def receive(self, u, v, packet):
        decoded = [self.wire(v, x) for x in packet]
        self.extra[v].extend(x ^ decoded[0] for x in decoded[1:])
        return decoded[0]

    def variables(self, u):
        return sum(1 << (j + 3) for j, player in enumerate(self.owner) if player == u)

    def syndromes(self, u, v):
        rows = [a for _, a in self.packets[u, v]]
        return [a ^ rows[0] for a in rows[1:]]


def check_circuit(k, rhs):
    c = Circuit(k, rhs)
    assert set(c.packets) == set(DIRECTED)
    assert len(c.before) == len(c.owner) == 3 * (6*k - 1)
    assert all(a < 1 << (j + 3) for j, a in enumerate(c.before))
    for v in PLAYERS:
        assert c.variables(v).bit_count() == 6*k - 1
        assert len(c.extra[v]) == 2 * (k - 1)
        assert not any(f & 7 for f in c.extra[v])
    assert [a & 7 for a in c.reports.values()] == [rhs ^ 2 ^ 4, 2, 4]
    histories = {tuple(tensor_mask(a, 1 | (x << 1) | (y << 2))
                       for a in c.reports.values()) for x, y in product(range(2), repeat=2)}
    assert len(histories) == 4 and min(map(sum, histories)) == rhs
    for pair in PAIRS:
        assert any(all(not word[PLAYERS.index(p)] for p in pair) for word in histories)
    for v in PLAYERS:
        full = []
        for u in PLAYERS:
            if u != v:
                rows = c.syndromes(v, u)
                assert all((r & ~c.variables(v)) == 0 for r in rows)
                assert gf2_rank(rows) == k - 1
                full.extend(rows)
        assert gf2_rank(full) == 2 * (k - 1)
    return c


def check_bell_chart(k):
    """The transmitted input side of |Phi_(a,b)> has value y=x XOR a.

    Removing the common normalization, the change of basis is
    (-1)^<b,x> times that indicator. Exact orthogonality on each shift
    sector gives the unitary after division by sqrt(2^k). Projecting the
    second half to the repetition space is computed in both bases below.
    """
    n = 1 << k
    words = range(n)
    valid = {0, n - 1}
    # The scalar product of any two columns with common shift depends
    # only on the XOR of their phase indices.
    for b in words:
        assert sum((-1) ** tensor_mask(b, x) for x in words) == n * (b == 0)
    # A basis-valued sender emits x. At identity phase the projection
    # onto valid symbols can be evaluated by a Fourier sum. Other phases
    # follow by multiplying by their common character.
    for a, x in product(words, repeat=2):
        total = sum((-1) ** tensor_mask(b, x ^ z ^ a) for b in words for z in valid)
        assert total == n * ((x ^ a) in valid)
    # At fixed upstream x the open incoming symbol is uniform.
    for x in words:
        assert {x ^ a for a in words} == set(words)
    return n**2


def ratios(k, odds):
    """Upper and lower certificates at common squared group odds."""
    d = 4 ** (6*k - 1)
    t = 2 ** (k - 1)
    rho2 = odds / (d - 1)
    # Each nonzero group has d-1 choices. An unchecked packet imposes
    # k-1 independent syndrome equations on the group's 2(6k-1) bits.
    u = rho2 * (d // t - 1)
    v = rho2 * (d // (t*t) - 1)
    # A matching clean term has overlap squared 1/(1+total tail) with
    # a normalized annihilated vector. Three vertex, edge and output tests.
    no_upper = (1 - 1 / (1 + v) + 1 - 1 / (1 + u)**2) / 3
    assert no_upper <= min(1, 2 * odds / t)
    cap = 4 * t
    if rho2 <= 1:
        # Lower bound on an output measurement restricted to an edge kernel.
        p = F(1, 2) * (rho2 / (rho2 + (1 - rho2) * F(cap, d)))**2
    else:
        p = F(1, 2) - 2 * F(cap, d)
    # Single edge plus its terminal output, each weighted by 1/9.
    yes_lower = p / 18
    assert 0 < yes_lower <= F(1, 36)
    assert no_upper * no_upper <= 3600 * yes_lower
    return no_upper, yes_lower


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for k in range(1, 7):
        print(f"k={k}, verified {check_bell_chart(k)} shift and input pairs")
    for k in (2, 3, 4, 8, 16, 32, 64, 128):
        yes = check_circuit(k, 0)
        no = check_circuit(k, 1)
        assert yes.before == no.before and yes.packets == no.packets
        m = 4 ** (6*k - 1)
        t = 2 ** (k - 1)
        for odds in (F(1, 1000), F(1), F(t, 10), F(t), F(2*t), F(isqrt(m)),
                     F(m-1), F(m), F(123 * m)):
            ratios(k, odds)
        upper, _ = ratios(k, F(1))
        assert upper < F(1, t)
        print(f"k={k}, group width {6*k-1}, flagged qubits {3*(14*k-3)}, "
              f"unit odds: NO energy < 1/{t}")
    print("Every comparison above used integers or rational arithmetic.")


if __name__ == "__main__":
    main()
