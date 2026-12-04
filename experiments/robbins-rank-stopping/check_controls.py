"""Small exact cases and falsification controls for the two rank bounds."""
from fractions import Fraction
from flint import arb, ctx
import gate
import history
import memoryless
from independent import history_replay


def require(statement, reason):
    if not statement:
        raise ArithmeticError(reason)


def run():
    ctx.prec = 128
    uniform = [Fraction(1)] * 16
    lower, upper = gate.enclose(uniform)
    require(upper == Fraction(7, 3) and lower < upper, "hyperbolic baseline")
    for weights in ([3, 5] * 8, [1] * 15 + [2], [20] * 8 + [19] * 8):
        exact_lower, exact_upper = gate.enclose(list(map(Fraction, weights)))
        interval_lower, interval_upper = memoryless.enclose(weights)
        require((interval_upper * exact_upper.denominator).contains(arb(exact_upper.numerator)),
                "cell integral missed its exact value")
        exact = arb(exact_lower.numerator) / exact_lower.denominator
        # The extremum bounds are rounded out before forming the certificate.
        # This permits a lower endpoint strictly below the exact formula.
        require(not interval_lower > exact and abs(interval_lower - exact) < arb(1)/10**30,
                "directed lower certificate disagrees with exact calculation")
    try:
        memoryless.enclose([1, 1, 0, 1])
    except ValueError:
        pass
    else:
        raise ArithmeticError("a zero weight was accepted")
    require(gate.enclose(list(reversed(uniform[:8] + [Fraction(2)] * 8)))[1]
            != gate.enclose(uniform[:8] + [Fraction(2)] * 8)[1],
            "the orientation of the extra kernel term must matter")
    b = arb(11)/5
    mass, cost = history.mark_integrals(16, None, 16, b)
    require(mass == 0 and cost == 0, "no preceding marks at time zero")
    mass, cost = history.mark_integrals(8, 8, 16, b)
    require(mass == 0 and cost == 0, "marks below first feasible height")
    for i in (1, 7, 14, 15):
        for j in (1, 8, 14, 16):
            primary = history.mark_integrals(i, j, 16, b)
            blind = history_replay.primitives(i, j, 16, b)
            require(all(x.overlaps(y) for x, y in zip(primary, blind)),
                    "past-band integrals must agree across the fallback and baseline knots")
    at_b = history.mark_integrals(8, 16, 16, b)
    at_four = history.mark_integrals(8, None, 16, b)
    require((at_four[0]-at_b[0]-(4-b)).contains(0), "plateau mass")
    require((at_four[1]-at_b[1]-arb(4)/3*(1/b-arb(1)/4)).contains(0),
            "nonlinear tail cost")
    require(history.poisson_gain(arb(1), arb(0), arb(0), arb(0), arb(0), 5) == 1,
            "zero-mean count control")
    require(history.poisson_gain(arb(-1), arb(0), arb(0), arb(0), arb(0), 5) == 0,
            "reversing an unprofitable veto")
    # With the smaller count absent and L~Pois(1), (1-2L)_+ is 1{L=0}.
    gain = history.poisson_gain(arb(1), arb(0), arb(2), arb(0), arb(1), 3)
    require(gain.overlaps(arb(-1).exp()), "upper count must have a negative coefficient")
    require((1+b/2+1/(b*b-1)) > arb(232)/100, "veto disabled should fail the target")
    print("Passed exact cell, baseline, orientation, count, mark and sign controls.")


if __name__ == "__main__":
    run()
