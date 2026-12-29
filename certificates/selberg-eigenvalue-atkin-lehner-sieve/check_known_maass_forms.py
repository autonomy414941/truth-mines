"""Check the class trace formula against Maass forms listed in the LMFDB.

For a Maass form with spectral parameter R in a sign and parity class, every test
function g = f * f gives  S_class[g] >= h(R) = F(R)^2,  so the ratio S_class[g] / F(R)^2
is at least 1 in the class of the form.  A ratio below 1 for one f therefore proves that
no form with this spectral parameter lies in the class; a ratio of at least 1 is
necessary for the form to lie there, and the script says that the form is *seen*.

The script takes the lowest forms of levels 1, 2 and 6 from the LMFDB (collection
maass_rigor: spectral parameter, symmetry, Fricke eigenvalue; fetched from the LMFDB API
on 2026-12-06) and checks that each of them is seen in exactly one class of its level,
and that this class has the parity and the product of Atkin-Lehner signs (the Fricke
eigenvalue) that the LMFDB lists.  The data do not contain the single signs at level 6.

The single signs are tested through oldforms: a newform of level 2 with W_2 = e lies, as
an oldform of level 6, in the classes (W_2, W_3) = (e, 1) and (e, -1) of its parity and
in no other class (by oldform Atkin-Lehner sign decomposition).  With the formula of level 6 without the
newform sieve the script checks that every form of level 2 in the list is seen in these
two classes, and that for the four lowest ones the ratio is below 0.9 in each of the six
other classes of level 6.  (Higher up, other forms of level 6 lie too close for a test
function of this size to separate.)

This is a consistency check of the class trace formula with independent data, not a step
of the proof.  F(R) is evaluated in floating point; the trace is enclosed rigorously.
"""
import math
import sys
from fractions import Fraction

import ball
import level_certificates
import positivity_certificate
from class_trace import TraceEngine, product

SIZE = 24
OLDFORM_SIZE = 28
SEPARATED_BELOW = 9.0
# (level, spectral parameter, symmetry: 0 even / 1 odd, Fricke eigenvalue)
LMFDB_FORMS = [
    (1, 9.53369526135355, 1, 1),
    (2, 5.41733480684467, 1, -1),
    (2, 7.22087197595805, 1, 1),
    (2, 8.27366588958609, 1, -1),
    (2, 8.92287648699174, 0, 1),
    (2, 10.7127069006977, 1, -1),
    (2, 10.9203920029394, 0, 1),
    (2, 11.3176797014665, 1, 1),
    (2, 12.0929948750785, 0, -1),
    (6, 2.59237977171447, 1, -1),
    (6, 3.30881703029710, 1, -1),
    (6, 3.84467228500869, 0, 1),
    (6, 4.54845492142144, 1, 1),
    (6, 5.87168209249941, 1, -1),
    (6, 6.00033540887598, 0, 1),
    (6, 6.30636358622991, 0, 1),
    (6, 6.87436376054779, 0, -1),
]


def ratio_at(vector, size, delta, spectral_parameter):
    """Upper bound (up to float rounding of F) of min_x S[f * f] / F(R)^2 over the candidate x."""
    d = float(delta)
    half = d * spectral_parameter / 2
    weights = [d * (math.sin(half) / half) ** 2 * math.cos(j * d * spectral_parameter) for j in range(size)]
    matrix = positivity_certificate.gram_matrix(vector, size)
    shift = 1e-13 * sum(matrix[j][j] for j in range(size)) / size
    for j in range(size):
        matrix[j][j] += shift
    y = positivity_certificate.solve_linear(matrix, weights)
    x = [Fraction(v) for v in y]
    form = positivity_certificate.quadratic_form(vector, x)
    transform = sum(float(a) * w for a, w in zip(x, weights))
    return float(ball.upper_fraction(form)) / transform ** 2


def main():
    engine = TraceEngine(level_certificates.DELTA, 2 * SIZE - 1)
    checked = 0
    for level in (1, 2, 6):
        primes = level_certificates.prime_factors(level)
        cosets = engine.coset_vectors(primes, 2 * SIZE - 1)
        vectors = []
        for eps, parity in level_certificates.classes(primes):
            vec = engine.class_vector(primes, eps, parity, 2 * SIZE - 1, cosets)
            vectors.append((product(eps.values()), parity, vec))
        for lev, spectral_parameter, symmetry, fricke in LMFDB_FORMS:
            if lev != level:
                continue
            ratios = [(ratio_at(vec, SIZE, engine.basis.delta, spectral_parameter), sign, parity)
                      for sign, parity, vec in vectors]
            seen = [(r, sign, parity) for r, sign, parity in ratios if r >= 0.9]
            if len(seen) != 1:
                raise RuntimeError("level %d R=%.6f: seen in %d classes" % (level, spectral_parameter, len(seen)))
            ratio, sign, parity = seen[0]
            if parity != symmetry or sign != fricke:
                raise RuntimeError("level %d R=%.6f: seen in the wrong class" % (level, spectral_parameter))
            if not 0.999999 <= ratio <= 1.25:
                raise RuntimeError("level %d R=%.6f: ratio %.6f" % (level, spectral_parameter, ratio))
            others = max(r for r, _, _ in ratios if r < 0.9)
            print("level %d  R = %-17s parity %d  Fricke %+d  ratio in its class %.6f, in the other classes <= %.4f"
                  % (level, repr(spectral_parameter), symmetry, fricke, ratio, others))
            checked += 1
    if checked != len(LMFDB_FORMS):
        raise RuntimeError("not all forms were checked")

    # the forms of level 2 as oldforms of level 6: the sign of W_2 is kept, both signs of W_3 occur
    primes = (2, 3)
    wide = TraceEngine(level_certificates.DELTA, 2 * OLDFORM_SIZE - 1)
    cosets = wide.coset_vectors(primes, 2 * OLDFORM_SIZE - 1, False)
    full = {}
    for eps, parity in level_certificates.classes(primes):
        full[(eps[2], eps[3], parity)] = wide.class_vector(primes, eps, parity, 2 * OLDFORM_SIZE - 1, cosets, False)
    present_checked = 0
    absent_checked = 0
    for lev, spectral_parameter, symmetry, fricke in LMFDB_FORMS:
        if lev != 2:
            continue
        ratios = {key: ratio_at(vec, OLDFORM_SIZE, wide.basis.delta, spectral_parameter)
                  for key, vec in full.items()}
        home = [(fricke, 1, symmetry), (fricke, -1, symmetry)]
        present = min(ratios[key] for key in home)
        absent = max(value for key, value in ratios.items() if key not in home)
        if present < 0.999999:
            raise RuntimeError("level 2 form R=%.6f is not seen in a class with its sign of W_2" % spectral_parameter)
        present_checked += 1
        text = "not separated"
        if spectral_parameter < SEPARATED_BELOW:
            if absent >= 0.9:
                raise RuntimeError("level 2 form R=%.6f is seen in another class of level 6" % spectral_parameter)
            absent_checked += 1
            text = "<= %.4f" % absent
        print("level 2  R = %-17s W_2 %+d  as an oldform of level 6: ratio >= %.6f in its two classes;"
              " in the six other classes: %s" % (repr(spectral_parameter), fricke, present, text))
    if present_checked != 8 or absent_checked != 4:
        raise RuntimeError("not all forms of level 2 were checked as oldforms")
    print("PASS: %d LMFDB forms are seen in exactly one class, with the parity and Fricke sign of the LMFDB;"
          " %d forms of level 2 are seen at level 6 in the two classes with their parity and sign of W_2,"
          " and %d of them are excluded from the six other classes" % (checked, present_checked, absent_checked))
    return 0


if __name__ == "__main__":
    sys.exit(main())
