"""Independent NumPy replay of the affine search, using Table A1 coset data."""

from pathlib import Path
import json
import numpy as np

def paf(w):
    p = len(w)
    return np.array([int(np.dot(w, np.roll(w, -s))) for s in range(p)])


def reindex(w, m, c):
    p = len(w)
    t = np.arange(p)
    return w[(m * t + c) % p]


def search(words, stop_at_first=True):
    words = [np.asarray(w, dtype=np.int64) for w in words]
    p = len(words[0])
    units = list(range(1, p))
    pafs = [paf(w) for w in words]
    sidx = np.arange(1, p)
    # PAF of w(m t) at shift s equals PAF_w(m s)
    P = [np.array([pf[(m * sidx) % p] for m in units]) for pf in pafs]
    table4 = {}
    for k, m4 in enumerate(units):
        table4.setdefault(P[3][k].tobytes(), []).append(m4)
    triples = []
    for k2, m2 in enumerate(units):
        base = P[0][0] + P[1][k2]  # row 0 of P[0] is m1 = 1
        need = -(base[None, :] + P[2])
        for k3, m3 in enumerate(units):
            for m4 in table4.get(need[k3].tobytes(), ()):
                triples.append((m2, m3, m4))
    # dedupe triples by the reindexed words up to rotation
    def canon(u):
        bits = (u < 0).astype(np.uint8)
        return min(np.roll(bits, -c).tobytes() for c in range(p))

    seen = {}
    for tr in triples:
        key = tuple(canon(reindex(words[i + 1], tr[i], 0)) for i in range(3))
        seen.setdefault(key, tr)
    distinct = list(seen.values())

    b1 = (words[0] < 0).astype(np.uint8)
    sols = []
    for (m2, m3, m4) in distinct:
        u2 = (reindex(words[1], m2, 0) < 0).astype(np.uint8)
        u3 = (reindex(words[2], m3, 0) < 0).astype(np.uint8)
        u4 = (reindex(words[3], m4, 0) < 0).astype(np.uint8)
        C3 = np.array([np.roll(u3, -c) for c in range(p)])
        look = {}
        for c4 in range(p):
            r = np.roll(u4, -c4)
            look.setdefault(np.packbits(r).tobytes(), (c4, 0))
            look.setdefault(np.packbits(1 - r).tobytes(), (c4, 1))
        for c2 in range(p):
            base = b1 ^ np.roll(u2, -c2)
            M = np.packbits(base[None, :] ^ C3, axis=1)
            for c3 in range(p):
                hit = look.get(M[c3].tobytes())
                if hit is not None:
                    c4, flip = hit
                    # flip=0: u4 rot equals base^u3 -> XOR of all four is 0
                    # -> product +1; flip=1: product -1 -> negate word 4.
                    # rolled word: u_i(t + c) = w_i(m_i t + m_i c)
                    cc = (0, (m2 * c2) % p, (m3 * c3) % p, (m4 * c4) % p)
                    sols.append(((1, m2, m3, m4), cc, flip))
                    if stop_at_first:
                        return triples, distinct, sols
    return triples, distinct, sols


# Each pair records the sign at zero and the minus signs in the cyclic
# multiplicative cosets in Table A1. Bit j represents exponent j.
TABLE = {
    (223, 3, 3): [
        (-1, 0xeaeb2076751ac3c8b),
        (-1, 0x46c8cf774c2a23265d),
        (-1, 0x17eb2da32a49660909b),
        (-1, 0x22d4283879d6117f68),
    ],
    (283, 3, 3): [
        (1, 0xd3721c690d464be792a651c),
        (1, 0xb77290f48d3ca45256425ea),
        (1, 0x186dfeecb0c7153131440167),
        (1, 0xf0326dbc725180b04ea6ef7),
    ],
    (311, 5, 17): [
        (1, 0x145329a993487e53),
        (-1, 0x2c920207ae60f63f),
        (1, 0x47fc580b96aaf80),
        (1, 0x4c155574e78dce6),
    ],
    (487, 9, 3): [
        (-1, 0x2ed80e4e60a6d9),
        (1, 0x31577c24aab332),
        (-1, 0x1271316e49c89f),
        (1, 0x12295d62d848fc),
    ],
    (491, 7, 2): [
        (1, 0x2c6cea678266948fc0),
        (-1, 0xf9b831dc2b9454329),
        (1, 0x1787e1795217891d34),
        (-1, 0x1bde8c330be654511a),
    ],
}


def main():
    known = [np.array([1, 1, 1]), np.array([1, -1, 1]),
             np.array([1, 1, -1]), np.array([1, -1, -1])]
    if not search(known)[2] or search([np.ones(3, dtype=np.int64)] * 4)[2]:
        raise ValueError("positive or negative control failed")
    packed = json.loads(Path(__file__).with_name("table-a1.json").read_text())
    for (p, t, g), rows in TABLE.items():
        words = []
        for sign_zero, mask in rows:
            word = np.zeros(p, dtype=np.int64)
            word[0] = sign_zero
            period = (p - 1) // t
            for j in range(p - 1):
                word[pow(g, j, p)] = -1 if (mask >> (j % period)) & 1 else 1
            words.append(word)
        encoded = [sum(1 << j for j, value in enumerate(row) if value == -1)
                   for row in words]
        if any(np.any(row == 0) for row in words) or encoded != [int(s, 16) for s in packed[str(p)]]:
            raise ValueError("coset decoding or agreement with full input failed")
        if any(sum(paf(row)[1:] for row in words)):
            raise ValueError("invalid source correlation")
        triples, distinct, sols = search(words, stop_at_first=False)
        if len(triples) != 8 * t**3 or len(distinct) != 8 or sols:
            raise ValueError(f"disagreement in independent affine search at {p}")
        print(f"{p}: {len(triples)} raw multiplier triples, {len(distinct)} distinct, zero lifts")


if __name__ == "__main__":
    main()
