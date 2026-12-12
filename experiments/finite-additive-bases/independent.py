"""Cross-check via Gaussian integer Laurent polynomials and interpolation."""

import json
from collections import defaultdict
from math import lcm
from pathlib import Path


N = 12
D = 100000000
B = 10**17 * lcm(*range(1, N + 1))  # includes the denominators of all d_j
EPS = 41 * (B // 1000000000)
UNIT = B // 1000000
SCALE = 8 * D**2


def check(ok):
    if not ok:
        raise ValueError("certificate rejected")


def integers(data):
    if isinstance(data, list):
        return all(integers(x) for x in data)
    return type(data) is int


def convolve(a, b):
    result = defaultdict(lambda: (0, 0))
    for j, (x, y) in a.items():
        for k, (u, v) in b.items():
            r, s = result[j+k]
            result[j+k] = r + x*u - y*v, s + x*v + y*u
    return result


def accumulate(series, rows, weight):
    # On the unit circle Z = exp(i theta), encode twice the row
    # and twice its weight. The resulting scale is 8 D^2.
    h = N // 2 - int(weight != "one")
    factor = {"one": {0: (2, 0)}, "cos": {1: (1, 0), -1: (1, 0)},
              "sin": {1: (0, -1), -1: (0, 1)}}[weight]
    for row in rows:
        check(len(row) == 2*h + 1)
        p = {k: (row[h+abs(k)], -row[h-abs(k)] if k > 0 else row[h-abs(k)])
             for k in range(-h, h+1)}
        p[0] = (2 * row[h], 0)
        q = convolve(convolve(p, p), factor)
        check(q[0][1] == 0)
        series[0] += q[0][0]
        for j in range(1, N + 1):
            x, y = q[j]
            check(q[-j] == (x, -y))
            series[j] += 2*x
            series[-j] -= 2*y


def local_loss(evaluate):
    """Constant minus the coefficient 1-norm of the nonconstant part."""
    zero = evaluate(0, 0)
    xp, xm = evaluate(1, 0), evaluate(-1, 0)
    yp, ym = evaluate(0, 1), evaluate(0, -1)
    mixed = evaluate(1, 1) - xp - yp + zero
    twice = abs(xp - xm) + abs(yp - ym) + abs(xp + xm - 2*zero) + abs(yp + ym - 2*zero)
    check(twice % 2 == 0)
    return zero - abs(mixed) - twice // 2


def certify(proof, target, phase, sign, endpoint, prior, lam, restricted):
    groups, disks, lines, cuts = proof
    check(len(groups) == (17 if restricted else 15))
    check(len(disks) == N and min(disks) >= 0)
    mu, nu = [0] * (2*N + 1), [0] * (2*N + 1)
    accumulate(mu, groups[0], "one")
    accumulate(mu, groups[1], "sin")
    accumulate(nu, groups[2], "one")
    if restricted:
        accumulate(mu, groups[15], "cos")
        accumulate(nu, groups[16], "sin")

    tangents, intervals = defaultdict(list), defaultdict(list)
    for j, p, a in lines:
        check(1 <= j <= N and a >= 0)
        tangents[j].append((p * (B // 100), a))
    for index, a in cuts:
        check(0 <= index < len(prior) and a >= 0)
        k, direction, low, high = prior[index]
        intervals[k].append((direction, low, high, a))

    # Evaluate the residual multiplied by SCALE * B^2. The only possible
    # mixed term at frequency j is C_j S_j. No operation mixes frequencies.
    r = B - lam * (B // 1000)
    margin = -sign * endpoint * SCALE * B
    margin -= (mu[0] * B + nu[0] * r + EPS * sum(map(abs, nu))) * B
    for j in range(1, N + 1):
        d = lam * 63661977236758 * (B // (j * 10**17)) if j % 2 else 0

        def evaluate(x, y):
            ans = sign * (x + phase*y) * SCALE * B**2 if j == target else 0
            ans -= (mu[j]*x + mu[-j]*y + nu[j]*(x*x - y*y)) * B**2
            ans -= nu[-j] * (2*x*y*B - d) * B
            ans -= 8 * B**2 * sum((a*y + b + c*x)**2 for a, b, c in groups[j+2])
            u = (x*x + y*y) * B
            penalty = disks[j-1] * (r + d - u + 2*EPS) * B
            for p, a in tangents[j]:
                penalty += a * (r*r - d*d + p*p - 2*p*u + 4*d*x*y*B + 5*EPS*B)
            for direction, low, high, a in intervals[j]:
                f = (x + direction*y) * B
                penalty += a * (f - low) * (high - f)
            return ans - 8*D * penalty

        margin += local_loss(evaluate)
    check(margin > 0)
    return margin


def run(filename, lam, restricted):
    data = json.loads(Path(__file__).with_name(filename).read_text())
    check(data and integers(data))
    prior, margins = [], []
    for row in data:
        j, phase, lower, upper, left, right = row
        check(1 <= j <= N and abs(phase) == 1)
        lo, hi = lower * UNIT, upper * UNIT
        check((lo > hi) == (len(prior) + 1 == len(data)))
        for proof, sign, bound in [(left, 1, lo), (right, -1, hi)]:
            margins.append(certify(proof, j, phase, sign, bound, prior, lam, restricted))
        prior.append((j, phase, lo, hi))
    print(filename, len(margins), "bounds, minimum margin in billionths",
          min(margins) * 10**9 // (SCALE * B**2))


if __name__ == "__main__":
    run("unrestricted.json", 868, False)
    run("restricted.json", 796, True)
