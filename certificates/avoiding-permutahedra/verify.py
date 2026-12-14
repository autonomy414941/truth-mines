"""Exact constant certificate for the eventual real-rootedness bound."""

import argparse
from fractions import Fraction as F
from math import isqrt


def require(condition, description):
    if not condition:
        raise ValueError(description)


def error_budget(d):
    root = isqrt(d)
    require(root * root == d and d > 60, "square endpoint above 60 required")
    # e^(-d/20) < 2^(-d/20). Check against 1/64 using integer exponents.
    power_bound = (d - 1).bit_length()
    require(d > 20 * (18 + 3 * power_bound), "periodic remainder exceeds budget")
    return F(35000, root) + F(14000000, d) + F(2**18, d * root) + F(1, 64)


def constants(cutoff_exp=32, max_budget=F(2, 3)):
    d = 2**cutoff_exp
    require(d >= 4096 and d//2 >= 17, "forward proof and variance ranges")
    require(d//4 >= 1024 and 15*(d//2) >= 16*1024, "large-index kernel ranges")
    require(F(d, 4)-1 >= F(d, 5) and F(d, 2)-1 >= F(d, 3), "integer tail cutoffs")
    require(4*72+1 <= 289, "middle-shift factor")
    square = 1024**3 * F(4, 5)**1024
    require(square < F(1, 72**2), "large-index bound at 1024")
    require(F(1025, 1024)**3 * F(4, 5) < 1, "large-index ratio")
    require(F(6, 5) + F(18, 5 * 72) == F(5, 4), "large-index coefficient")
    require(F(16, 15)**3 * 20**2 < 23**2, "upper convolution range")
    require(11 * 2**16 * 16**2 * 4 < d // 2, "lower convolution range")
    require(F(34, 256) < F(1, 4), "short-shift variance loss")
    require(F(256, 255)**3 * F(d, d-1)**2 < F(9, 8)**2, "short normalization")
    require(4 * F(22, 7) * F(d, d-1)**2 < 16, "full-term normalization")
    require(34 < 6**2 and 8**2 * 68 < 72**2, "variance factors")
    require(F(4, 3)**5 < F(21, 10)**2 and 2**5 < 6**2, "far-shift weights")
    require(F(5, 2)**2 * 5 < 6**2, "integrated tail")
    short = F(9, 8) * F(32, 3) * (176 + 176) * 6
    full = 16 * 24 * F(21, 10) * 11
    require(short == 25344 and short + full < 35000, "square-root budget")
    linear = 32 * (176 + 16) + 289 * 256 * 176 + 16 * 24 * 36
    require(linear < 14000000, "linear budget")
    budget = error_budget(d)
    require(budget - F(1, 64) < F(538, 1000), "algebraic terms at endpoint")
    require(budget < max_budget, "strict positivity")
    # At this smaller endpoint the stated error bound cannot certify its target.
    require(error_budget(2**30) >= F(2, 3), "cutoff negative control")
    print(f"Uniform error at d >= {d} is below {budget} < {max_budget}.")


def parameters(n, x):
    return [q*x / (2*n-q+q*x) for q in range(1, n)]


def mass(parameters):
    law = [F(1)]
    for p in parameters:
        law = [left*p + right*(1-p) for left, right in zip([0] + law, law + [0])]
    return law


def bernoulli_checks():
    comparisons = 0
    wrong_alignment = 0
    for d in (8, 17, 24, 33):
        for x in (F(1, 19), F(1), F(7, 3), F(15)):
            old = parameters(d, x)
            p_star = x/(1+x)
            var = sum(p * (1-p) for p in old)
            if d >= 17:
                require(34 * var >= d*p_star, "variance lower bound")
            law = mass(old)
            peak = max(law)
            require(sum(law) == 1 and (12*var+1)*peak**2 >= 1, "modal lower bound")
            require((1+var)*peak**2 <= 4, "modal upper bound")
            for s in (1, d//4, d//2):
                target = parameters(d-s, x)
                changes = [a-b for a, b in zip(old, [0]*s + target)]
                total = sum(changes)
                require(min(changes) >= 0, "right alignment")
                require(total == sum(old)-sum(target) and total <= s*p_star, "total change")
                # Pairing at the left end and deleting from the right loses monotonicity.
                wrong = sum(abs(a-b) for a, b in zip(old, target + [0]*s))
                wrong_alignment += wrong > total
                target_law = mass(target)
                if total <= var/4:
                    for k in (0, 1, 2):
                        for j in range(max(len(law), len(target_law)+k)):
                            prob = law[j] if j < len(law) else 0
                            shifted = target_law[j-k] if 0 <= j-k < len(target_law) else 0
                            require(abs(prob-shifted)*(1+var) <= F(8, 3)*(total+k),
                                    "telescoped point-mass difference")
                            comparisons += 1
    require(wrong_alignment and comparisons, "alignment negative control and smoothing coverage")
    print(f"Checked {comparisons} rational point-mass comparisons and "
          f"{wrong_alignment} strict alignment negative controls.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff-exp", type=int, default=32)
    parser.add_argument("--max-budget", default="2/3")
    args = parser.parse_args()
    constants(cutoff_exp=args.cutoff_exp, max_budget=F(args.max_budget))
    bernoulli_checks()
