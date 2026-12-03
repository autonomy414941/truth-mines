"""Exact check of a certificate that a system of linear matrix inequalities has no solution.

A system is (psd, eq, ineq): matrices G_k(v) that must be positive semidefinite, forms e_l(v)
that must vanish, and forms a_j(v) that must be nonnegative, all linear in unknown numbers v and
in the constant ONE = 1.  A certificate is a set of multipliers: a symmetric positive definite
matrix Z_k for every G_k, a number nu_j >= 0 for every a_j and a number mu_l for every e_l, with

    sum_k <Z_k, G_k(v)> + sum_j nu_j a_j(v) + sum_l mu_l e_l(v)  =  -kappa * ONE     for all v

and kappa > 0.  The left side is nonnegative at a solution, so there is none.

Everything here is exact rational arithmetic on fractions.Fraction.
"""
from moment_forms import ONE


class Rejected(Exception):
    """The data do not prove what they are meant to prove."""


def require(condition, reason):
    """Unlike an assert statement, this also runs under `python -O`."""
    if not condition:
        raise Rejected(reason)


def is_positive_definite(rows):
    """Exact test by elimination without pivoting: every pivot must be positive."""
    a = [list(r) for r in rows]
    n = len(a)
    for k in range(n):
        if a[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            if a[i][k] != 0:
                f = a[i][k] / a[k][k]
                for j in range(k, n):
                    a[i][j] -= f * a[k][j]
    return True


def combination(system, cert):
    """The form  sum <Z_k, G_k> + sum nu_j a_j + sum mu_l e_l  as a dict."""
    psd, eq, ineq = system
    out = {}

    def accumulate(weight, form):
        if weight != 0:
            for key, coef in form.items():
                out[key] = out.get(key, 0) + weight * coef

    for block, z in zip(psd, cert['Z']):
        n = len(block)
        for i in range(n):
            for j in range(n):
                accumulate(z[i][j], block[i][j])
    for name, form in ineq.items():
        accumulate(cert['nu'][name], form)
    for form, mu in zip(eq, cert['mu']):
        accumulate(mu, form)
    return out


def check_point(system, cert):
    """Return kappa > 0 if cert is a certificate for the system, else raise Rejected."""
    psd, eq, ineq = system
    require(len(cert['Z']) == len(psd) and len(cert['mu']) == len(eq), 'wrong number of multipliers')
    require(set(cert['nu']) == set(ineq), 'wrong set of inequality multipliers')
    for block, z in zip(psd, cert['Z']):
        n = len(block)
        require(len(z) == n and all(len(row) == n for row in z), 'Z has the wrong size')
        require(all(z[i][j] == z[j][i] for i in range(n) for j in range(i)), 'Z not symmetric')
        require(is_positive_definite(z), 'Z not positive definite')
    require(all(v >= 0 for v in cert['nu'].values()), 'negative multiplier')
    total = combination(system, cert)
    require(all(v == 0 for k, v in total.items() if k != ONE), 'the combination depends on the moments')
    kappa = -total.get(ONE, 0)
    require(kappa > 0, 'the constant is not negative')
    return kappa
