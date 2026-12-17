"""Finite arithmetic checks; no asymptotic construction enumeration."""
from itertools import product


def parity_h(y):
    b = tuple((y >> j) & 1 for j in range(5))
    return (b[0] & b[1] & b[2]) ^ (b[1] & b[3]) ^ b[4]


def main():
    o = [parity_h(s % 32) if s >= 32 else
         parity_h(s) ^ parity_h(s ^ 1) for s in range(64)]
    shifts = [1, 2, 3, 4, 5, 6, 7, 32, 33]
    witness = [sum(o[s ^ t] for t in shifts) % 2 for s in range(64)]
    if witness != [int(s >= 32) * (1 - parity_h(s % 32))
                   for s in range(64)]:
        raise ValueError("structured obstruction identity")
    if any(a and b for a, b in zip(o, witness)):
        raise ValueError("witness intersects odd support")
    intersection_count = 0
    for t in range(1, 64):
        overlap = sum(o[s] * o[s ^ t] for s in range(64))
        if overlap % 4:
            raise ValueError("odd-pair divisibility")
        for idx in range(32):
            e = [(j * j + idx * j + (j >> (idx % 5))) % 2 for j in range(64)]
            phase = [((j + idx).bit_count() ^ (j >> 1)) & 1 for j in range(64)]
            amp = [(-1)**phase[j] * (o[j] + 2 * e[j]) for j in range(64)]
            corr = sum(amp[s] * amp[s ^ t] for s in range(64) if s < (s ^ t))
            rhs = (overlap // 4 + sum(e[s] * o[s ^ t] for s in range(64))
                   + sum(phase[s] * o[s] * o[s ^ t] for s in range(64)))
            if corr % 4 != 2 * (rhs % 2):
                raise ValueError("mod-four incidence equation")
            intersection_count += 1

    for x in range(1, 128, 2):
        if len({j * (x + 2*j) % 16 for j in range(16)}) != 16:
            raise ValueError("normalization residue is not a permutation")
    for a in range(8, 513, 8):
        if 4*((a+1)**2 + (a-1)**2 - 2*a*a) != 8:
            raise ValueError("fine-scale correction")
    cases = 0
    for colors in product(range(4), repeat=6):
        repeated = sum(
            len({i, j, k, l}) < 4
            and colors[i] ^ colors[j] ^ colors[k] ^ colors[l] == 0
            for i, j, k, l in product(range(6), repeat=4)
        )
        same_pairs = sum(a == b for a, b in product(colors, repeat=2))
        if repeated > 6 * 6 * same_pairs:
            raise ValueError("quartet repetition bound")
        cases += 1
    print(f"{intersection_count} phase identities; 1088 residue checks; {cases} quartet cases")


if __name__ == "__main__":
    main()
