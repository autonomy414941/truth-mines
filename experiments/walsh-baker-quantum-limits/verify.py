"""Exact cyclic phase projections in a Fourier eigenbasis, plus a finite pair bound."""

from collections import defaultdict
from fractions import Fraction as Q


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def turn(word):
    return word[1:] + word[:1], (-1) ** int(word[0])


def conflict_count(pattern, offset):
    shifted = pattern[offset:] + pattern[:offset]
    return sum(left != "." and right != "." and left != right
               for left, right in zip(pattern, shifted))


def packet_orbit(pattern, correction):
    """The blank initial pair carries 3|00> + 4|11>, and the last site tunes parity."""
    packet = {pair + pattern[2:-1] + str(correction): weight
              for pair, weight in (("00", 3), ("11", 4))}
    orbit = []
    for _ in pattern:
        orbit.append(packet)
        successor = {}
        for word, weight in packet.items():
            shifted, sign = turn(word)
            successor[shifted] = weight * sign
        packet = successor
    central = (-1) ** next(iter(orbit[0])).count("1")
    require(packet == {word: central * w for word, w in orbit[0].items()},
            "wrong central character on the entangled packet")
    return orbit, central


def phase_coefficients(orbit, exponent):
    """A coefficient is (positive integer, power of the primitive 2k-th root)."""
    k = len(orbit)
    coefficients = {}
    for j, packet in enumerate(orbit):
        for word, weight in packet.items():
            require(word not in coefficients, "packet supports overlapped")
            phase = (-j * exponent + (k if weight < 0 else 0)) % (2 * k)
            coefficients[word] = abs(weight), phase
    return coefficients


def is_eigenvector(coefficients, exponent, twisted=True):
    for word, (weight, phase) in coefficients.items():
        k = len(word)
        shifted, sign = turn(word)
        output_phase = phase + (k if twisted and sign < 0 else 0) - exponent
        if coefficients.get(shifted) != (weight, output_phase % (2 * k)):
            return False
    return True


def reduced_prefix(coefficients, length):
    # Trace out equal suffixes. Only integer-real phases survive for this example.
    suffixes = defaultdict(list)
    k = len(next(iter(coefficients)))
    norm = sum(w * w for w, phase in coefficients.values())
    for word, (weight, phase) in coefficients.items():
        suffixes[word[length:]].append((word[:length], weight, phase))
    density = defaultdict(Q)
    for entries in suffixes.values():
        for row, a, phase_a in entries:
            for col, b, phase_b in entries:
                delta = (phase_a - phase_b) % (2 * k)
                require(delta in (0, k), "off-packet interference")
                density[row, col] += Q(a * b * (1 if delta == 0 else -1), norm)
    return {ij: x for ij, x in density.items() if x}


def mixture_prefix(orbit, length):
    result = defaultdict(Q)
    for packet in orbit:
        for a, w in packet.items():
            for b, v in packet.items():
                if a[length:] == b[length:]:
                    result[a[:length], b[:length]] += Q(w * v, 25 * len(orbit))
    return {ij: x for ij, x in result.items() if x}


def end_trace(density, drop_first):
    ans = defaultdict(Q)
    pos = 0 if drop_first else -1
    keep = slice(1, None) if drop_first else slice(None, -1)
    for (a, b), w in density.items():
        if a[pos] == b[pos]:
            ans[a[keep], b[keep]] += w
    return {ij: x for ij, x in ans.items() if x}


def verify_projection():
    pattern = "..010110000110011."
    k = len(pattern)
    require(min(conflict_count(pattern, j) for j in range(1, k)) == 4,
            "insufficient separation")
    require(conflict_count("01" * 9, 2) == 0, "periodic negative control")
    phases = 0
    for correction in (0, 1):
        orbit, central = packet_orbit(pattern, correction)
        for exponent in range(2 * k):
            coefficients = phase_coefficients(orbit, exponent)
            compatible = (-1) ** exponent == central
            require(is_eigenvector(coefficients, exponent) == compatible,
                    "central compatibility mismatch")
            if not compatible:
                continue
            phases += 1
            require(not is_eigenvector(coefficients, exponent, twisted=False),
                    "untwisted-shift negative control")
            prefix = {}
            for length in (1, 2, 3):
                prefix[length] = reduced_prefix(coefficients, length)
                require(prefix[length] == mixture_prefix(orbit, length),
                        "local coherence between translates")
                require(sum(w for (a, b), w in prefix[length].items() if a == b) == 1,
                        "normalization")
                require(all((a.count("1") - b.count("1")) % 2 == 0
                            for a, b in prefix[length]), "broken Fourier symmetry")
                if length > 1:
                    for left in (False, True):
                        require(end_trace(prefix[length], left) == prefix[length - 1],
                                "stationarity of reduced matrices")
            require(prefix[2]["00", "11"] == Q(12, 25 * k),
                    "lost within-packet quantum coherence")
    require(phases == 2 * k, "missing spectral sectors")
    return phases


def verify_pair_bound():
    # pi/4 = atan(1/2)+atan(1/3). Two alternating terms bound each from below.
    pi_lower = 4 * sum(t - t ** 3 / 3 for t in (Q(1, 2), Q(1, 3)))
    require(pi_lower > Q(31, 10), "arctangent lower bound")
    # Sum_{j=1}^8 2cos(j*pi/17) = csc(pi/34) - 1.
    # The sine is increasing here. The Taylor lower bound at 3.1/34 suffices.
    x = Q(31, 340)
    sine_lower = x - x ** 3 / 6
    energy_upper = 1 / sine_lower - 1
    require(energy_upper / 15 < Q(2, 3), "sixteen-site exclusion")
    require(Q(1, 2) * (1 + energy_upper / 15) < Q(5, 6),
            "Markov stay probability accepted")
    require(6 ** 6 > 2 ** 3 * 5 ** 5, "Markov entropy")
    # A ferromagnetic diagonal test lacking the Fourier twirl allows expectation 1.
    require(Q(1) > energy_upper / 15, "untwirled payoff negative control")
    return energy_upper / 15


def rotate(z, turns):
    x, y = z
    return ((x, y), (-y, x), (-x, -y), (y, -x))[turns % 4]


def fourier4_numerator(vector):
    # Entries are Gaussian integers; this is the positive-sign DFT times two.
    result = []
    for row in range(4):
        summands = [rotate(z, column * row) for column, z in enumerate(vector)]
        result.append(tuple(map(sum, zip(*summands))))
    return result


def verify_order_four():
    zero, one = (0, 0), (1, 0)
    for j in range(4):
        column = [one if x == j else zero for x in range(4)]
        twice = fourier4_numerator(fourier4_numerator(column))
        expected = [(4, 0) if (j + x) % 4 == 0 else zero for x in range(4)]
        require(twice == expected, "parity square of the four-digit Fourier matrix")
    odd = [zero, one, zero, (-1, 0)]
    image = fourier4_numerator(odd)
    require(image == [(2*x, 2*y) for x, y in (rotate(z, 1) for z in odd)],
            "positive imaginary primitive phase")
    require(image != [(2*x, 2*y) for x, y in (rotate(z, -1) for z in odd)],
            "opposite Fourier sign negative control")
    # An aperiodic word in the +1 and +i eigenspaces for each central charge.
    k = 7
    phases = set()
    for charge in range(4):
        count = charge or 4
        word = (1,) * count + (0,) * (k-count)
        for exponent in range(charge, 4*k, 4):
            orbit_phases = {}
            current, weight = word, 0
            for _ in range(k):
                require(current not in orbit_phases, "premature orbit closure")
                orbit_phases[current] = weight
                weight = (weight + k*current[0] - exponent) % (4*k)
                current = current[1:] + current[:1]
            require(current == word and weight == 0, "twisted phase failed to close")
            phases.add(exponent)
    require(phases == set(range(4*k)), "missing order-four phase")
    return len(phases)


if __name__ == "__main__":
    print(f"Exact projections in {verify_projection()} phases. All local and negative controls pass.")
    print(f"Four-digit Fourier parity and {verify_order_four()} twisted phases verified.")
    print(f"Sixteen-site correlation upper certificate {verify_pair_bound()} < 2/3.")
