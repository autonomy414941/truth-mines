"""Arb replay of the independent circulation certificate and its trial profile."""
from flint import arb, ctx

from memoryless_dual import balance_float


def enclose(n):
    trial, _ = balance_float(n)
    weights = [arb(float(x)) for x in trial]
    mean, inverse_mean = sum(weights)/n, sum(1/x for x in weights)/n
    prefix = [arb(0)]
    cell_area = arb(0)
    for i, x in enumerate(weights):
        moment = prefix[-1]
        alpha = moment/x - arb(i**3)/(3*n**3)
        if i:
            cell_area += alpha*n/(i*(i+1))
        cell_area += arb(2*i+1)/(6*n**2)
        prefix.append(moment + x*(3*i*i+3*i+1)/(3*n**3))
    value = 2*(mean*inverse_mean + cell_area)

    suffix = arb(0)
    pos, neg = arb(0), arb(0)
    for i in reversed(range(n)):
        x = weights[i]
        a = arb(i)/n
        b = arb(i+1)/n
        alpha = prefix[i]/x - a**3/3
        beta = x*suffix - 1/b
        constant = x*inverse_mean - mean/x
        left = constant + 2*a/3 + beta*a*a
        right = constant + 2*b/3 + beta*b*b
        second = 2*beta
        if i:
            left -= alpha/a**2
            right -= alpha/b**2
            inv_fourth = (1/b**4).union(1/a**4)
            second -= 6*alpha*inv_fourth
        interpolation_error = abs(second).upper()/(8*n*n)
        pos = max(pos, (x*(max(left.upper(), right.upper()) + interpolation_error)).upper())
        neg = max(neg, ((-min(left.lower(), right.lower()) + interpolation_error)/x).upper())
        if i:
            suffix += arb(n)/(i*(i+1)*x)
    return value - 2*pos*neg, value


if __name__ == "__main__":
    ctx.prec = 120
    lower, upper = enclose(524288)
    if not (lower > arb(23265990765773)/10**13 and upper < arb(23265990765810)/10**13):
        raise ArithmeticError("independent circulation enclosure missed the stated interval")
    print("Circulation lower and upper bounds:", lower, upper)
