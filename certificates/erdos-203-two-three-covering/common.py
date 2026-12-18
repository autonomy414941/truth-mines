"""Shared helpers for the Erdos 203 covering-route computations.

A prime p >= 5 with target t covers {(k,l): 2^k 3^l = t mod p}, a coset of
L_p = {(k,l): 2^k 3^l = 1 mod p}.  With g a generator of <2,3> mod p (cyclic of
order n_p = lcm(ord_p 2, ord_p 3)) and 2 = g^a, 3 = g^b, the coset is
{a k + b l = c mod n_p}.  An event is stored as (label, n, a, b).
"""
import os
import pickle
from math import gcd, lcm

from sympy import discrete_log, primitive_root

HERE = os.path.dirname(os.path.abspath(__file__))


def table_path(bound):
    return os.path.join(HERE, "orders_%d.pkl" % bound)


def load_table(bound=20_000_000):
    """List of (p, ord_p 2, ord_p 3, n_p) for 5 <= p < bound (see orders.py)."""
    with open(table_path(bound), "rb") as fh:
        return pickle.load(fh)


def primes_for_period(table, n1, n2=None):
    """Primes usable by a covering with period n1 in k and n2 in l."""
    n2 = n1 if n2 is None else n2
    return [(p, o2, o3, n) for p, o2, o3, n in table if n1 % o2 == 0 and n2 % o3 == 0]


def events(table, period):
    out = []
    for p, _o2, _o3, n in primes_for_period(table, period):
        g = pow(primitive_root(p), (p - 1) // n, p)
        a = discrete_log(p, 2, g) % n
        b = discrete_log(p, 3, g) % n
        out.append(("p%d" % p, n, a, b))
    return out


def joint_index(e1, e2):
    """[Z^2 : L_1 + L_2] = order of the common cyclic quotient of the two events."""
    _, n1, a1, b1 = e1
    _, n2, a2, b2 = e2

    def order(x):
        return lcm(n1 // gcd(x[0], n1), n2 // gcd(x[1], n2))

    ou = order((a1, a2))
    span_u = {((i * a1) % n1, (i * a2) % n2) for i in range(ou)}
    j = 1
    while ((j * b1) % n1, (j * b2) % n2) not in span_u:
        j += 1
    return n1 * n2 // (ou * j)
