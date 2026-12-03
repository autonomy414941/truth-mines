"""Check a rational parameter substitution in Xu's two-layer comparison."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import product


def upward_events(size):
    for event in range(1, (1 << (1 << size)) - 1):
        if all(
            event >> (pattern | (1 << bit)) & 1
            for pattern in range(1 << size) if event >> pattern & 1
            for bit in range(size)
        ):
            yield [pattern for pattern in range(1 << size) if event >> pattern & 1]


def check(q):
    p = 1 - q
    gamma = Fraction('0.58371625')
    drop = Fraction('0.06743856')
    t = Fraction('0.33519756')
    z = Fraction('0.38894255')
    majority = Fraction('0.41013354')
    minority = Fraction('0.4734')

    def f(first, second):
        return (p + q*first) / (p + q*(first + second))

    a = 1 / (1 + q)
    a_gamma = 1 / (1 + gamma*q)
    b = 1 / q
    softened = q / (q*q + drop*(1 - q*q))
    inflation = 1 / (1 - 2*drop)
    branch = min(a, f(t, b))
    retained = min(a_gamma, f(t, gamma*b))
    scalar = (
        ('softened failure', 1 <= softened <= b),
        ('leaf lower bound', a_gamma >= a >= t),
        ('ordinary failure', all(1 <= 1/(1-h*p) <= b for h in (1, gamma))),
        ('branch invariant', f(t*t, b) >= t),
        ('type change', f(t*t, 1) >= minority >= z),
        ('failure side branch', f(retained*z, softened) >= z),
        ('success side branch', f(branch*z, inflation) >= z),
        ('absent side branch', f(branch*gamma*z, 1) >= z),
        ('terminal failure side branch', f(a_gamma*z, softened) >= majority),
        ('terminal success side branch', f(a*z, inflation) >= majority),
        ('terminal absent side branch', f(a*gamma*z, 1) >= majority),
        ('root bounds', max(z, majority, minority) <= 1 and 1 - q*q > q),
    )
    for label, valid in scalar:
        if not valid:
            raise ValueError(label)

    margins = []
    for m, k in product(range(3), range(2)):
        if m + k == 0:
            continue
        states = list(product((0, 1), repeat=m+k))
        given = {}
        for bits in states:
            known = dict.fromkeys(('01', '10', '11'), Fraction(0))
            count = sum(bits[:m])
            for parent in known:
                edge = p if parent == '01' else 1 - q*q
                mass = edge**count * (1-edge)**(m-count)
                if m == 2 and parent != '01':
                    if count == 2:
                        mass *= 1 - 2*drop
                    elif count == 1:
                        mass += drop * edge**2
                if k:
                    h = gamma if m == 2 and count == 1 else 1
                    child = p if parent == '10' else p + h*p*q
                    mass *= child if bits[-1] else 1-child
                known[parent] = mass
            given[bits] = known

        lower = majority if m == 2 else min(majority, gamma*minority)
        for v in (lower, Fraction(1)):
            differences = []
            for bits in states:
                row = given[bits]
                neutral = q**sum(bits) * p**(m+k-sum(bits))
                mixed = (q*row['01'] + q*v*row['10'] + p*row['11']) / (1+q*v)
                differences.append(mixed - neutral)
            if sum(differences) != 0:
                raise ValueError(f'invalid distribution at {(m,k,v)}')
            for event in upward_events(m+k):
                slack = sum(differences[i] for i in event)
                if slack <= 0:
                    raise ValueError(f'failed comparison at {(m,k,v)} on {event}')
                margins.append(slack)
    print(f'{len(margins)} upward-event margins (one type): min = {min(margins)}')
    print(f'Certified p_c >= {q}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--density', type=Fraction, default=Fraction('0.558551'))
    check(parser.parse_args().density)
