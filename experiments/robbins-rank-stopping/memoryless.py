"""Certified risk interval for the limiting memoryless Robbins rule."""
import argparse
import math

from flint import arb, ctx

SCALE = 10**12


def witness(n):
    """Only proposal generation uses binary floats. Return positive integers."""
    v = [1.] * n
    for _ in range(12):
        row_mass = sum(v) / n
        col_mass = sum(1 / x for x in v) / n
        suffix = [0.] * n
        for i in range(n-1, 0, -1):
            suffix[i-1] = suffix[i] + 1/(i*(i+1)*v[i])
        prefix = 0.
        update = []
        for i, x in enumerate(v):
            m = i + .5
            row = row_mass + (prefix + x*(.5*i*i+.25*i+1/24))/(n*m*m)
            col = col_mass + (m*m*suffix[i] + .5*m/((i+1)*x))/n
            update.append(math.sqrt(row/col))
            prefix += (i*i+i+1/3)*x
        v = [x/update[0] for x in update]
    return [round(x*SCALE) for x in v]


def enclose(weights):
    n = len(weights)
    if n < 4 or min(weights) <= 0:
        raise ValueError("expected at least four positive cell weights")
    v = [arb(k)/SCALE for k in weights]
    inv = [1/x for x in v]
    suffix = [arb(0)] * n
    for i in range(n-1, 0, -1):
        suffix[i-1] = suffix[i] + inv[i]/(i*(i+1))
    row_mass, col_mass = sum(v)/n, sum(inv)/n
    row_pad = arb(max(weights))/(2*n*SCALE)
    col_pad = arb(SCALE)/(n*min(weights))
    extra, prefix = arb(0), arb(0)
    qlo = qhi = None
    for i, x in enumerate(v):
        m = arb(2*i+1)/2
        row = row_mass + (prefix + x*(12*i*i+6*i+1)/24)/(n*m*m)
        col = col_mass + (m*m*suffix[i] + m*inv[i]/(2*(i+1)))/n
        if not (row > row_pad and col > col_pad):
            raise ArithmeticError("insufficient mesh resolution")
        lo = ((row-row_pad)*inv[i]**2/(col+col_pad)).lower()
        hi = ((row+row_pad)*inv[i]**2/(col-col_pad)).upper()
        qlo = lo if qlo is None else min(qlo, lo)
        qhi = hi if qhi is None else max(qhi, hi)
        if i:
            extra += prefix*inv[i]/(i*(i+1))
        extra += arb(3*i+1)/(6*(i+1))
        prefix += x*(3*i*i+3*i+1)/3
    value = 2*(row_mass*col_mass + extra/n**2)
    spread = qhi/qlo
    lower = value/(1 + spread*(spread-1)**2/2)
    return lower, value


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=524288)
    args = parser.parse_args()
    ctx.prec = 100
    lo, hi = enclose(witness(args.cells))
    print(f"{args.cells} cells: lower {lo}, upper {hi}", flush=True)
    if args.cells >= 524288 and not (lo > arb(232659907653)/10**11 and hi < arb(232659907659)/10**11):
        raise ArithmeticError("target enclosure width failed")
