---
status: obstructed
---

# Serre's Conjecture II

Serre's Conjecture II in characteristic zero asks whether every torsor of a semisimple simply connected group over a field of cohomological dimension at most two is trivial. This note records three limitations of reductions that keep chosen auxiliary data in type $E_8$. All three examples use the split group over $K=\mathbb C(s,t)$, where the conjecture holds. The examples give lower bounds on extensions needed to preserve or trivialize that data and leave the general torsor question open.

## Literature checked on 2026-12-05

- Theorem 4.16 of [Izquierdo and Lucchini Arteche](https://arxiv.org/html/2308.00903v4) reduces the conjecture by type to countable fields of characteristic zero and cohomological dimension two. Corollary 4.17 leaves $E_6$, $E_7$, $E_8$, and trialitarian $D_4$. Corollary 4.14 with $q=0$ and Proposition 4.15 give zero-cycles of degree one for torsors of types $E_8$ and trialitarian $D_4$ in characteristic zero and cohomological dimension at most two. The degrees of the closed points in such a cycle have gcd one. The step from a zero-cycle to a rational point remains open here.
- [Gille](https://doi.org/10.1023/A:1002473132282) proves the conjecture for quasi-split simply connected absolutely almost simple groups outside type $E_8$ over perfect fields of cohomological dimension at most two. Theorem 1.6 of [de Jong, He and Starr](https://arxiv.org/abs/0809.5224v1) covers function fields of surfaces over algebraically closed fields. Theorem 8.2 of [Benoist](https://arxiv.org/html/2410.16809v2) covers fields of meromorphic functions on connected normal Stein surfaces. Theorem 1.3 of [Gille, Izquierdo and Lucchini Arteche](https://arxiv.org/html/2501.01403v3) covers complete discretely valued fields of dimension two in the sense of that paper. Theorem 1.2 of [Nguyen](https://arxiv.org/html/2603.08061v1) gives equivalence with the version for simply connected pseudo-semisimple groups.
- Theorem 0.1 of [Totaro](https://www.math.ucla.edu/~totaro/papers/public_html/e8.pdf#page=2) gives a separable splitting extension of degree dividing 2880 for an $E_8$-torsor over any field. Lemma 2.2 uses a root-line orbit of size 120 when the Weyl action on a maximal torus is full modulo the center. In §2, [Chernousov](https://www.math.uni-bielefeld.de/lag/man/201.pdf#page=2) also reduces via an invariant proper root subsystem. Section 8 of Totaro gives the stabilizer classification used below.
- In [Chernousov, Gille and Reichstein](https://arxiv.org/pdf/math/0404392v2#page=2), Theorem 1.1 gives reductions to finite subgroups. For groups defined over an algebraically closed field of characteristic zero and torsors over finitely generated extensions of that field, Theorem 1.3 gives an abelian extension over which the torsor is projective in their sense. Problem 1.2 asks for abelian or solvable splitting. An obstruction for a fixed maximal torus leaves this splitting question open.
- The ten-venue search for the conjecture and related terms found the [open Formal Conjectures issue](https://github.com/google-deepmind/formal-conjectures/issues/1818). Direct Hexagon searches for the conjecture, trialitarian groups, the Rost invariant, degree-one zero-cycles, and $E_8$ torsors returned no matching record. Principle 3.1 of [Leggett's Zenodo deposit](https://zenodo.org/records/17363941) assumes zero dissonance under the conjecture's hypotheses. With Definition 2.2 identifying dissonance with the cohomology pointed set, that premise already supplies the conclusion of Theorem 3.1.

## Preserving a chosen maximal torus

There is a maximal torus $T$ in split $E_8$ over $K$ with the following property. A positive integer $d$ occurs as the degree of a finite extension $L/K$ over which a proper connected reductive subgroup containing $T_L$ has a nonempty root system exactly when one of the following indices divides $d$.

| Root subsystem | Index |
| --- | ---: |
| $A_1 E_7$ | 120 |
| $D_8$ | 135 |
| $A_8$ | 960 |
| $A_2 E_6$ | 1120 |
| $D_4^2$ | 1575 |
| $A_1^8$ | 2025 |
| $A_2^4$ | 11200 |
| $A_4^2$ | 12096 |

The minimum is 120. The minimum degrees prime to 2, 3, and 5 are 135, 1120, and 12096, respectively. Every successful extension has a normal closure containing a specified Galois extension with group $O_8^+(2)$ and degree 348364800. This Galois extension itself works and no extension with solvable normal closure works.

Let $F=\mathbb C(s)$, $W=W(E_8)$, and choose a $W$-Galois extension $E/F$. The Riemann existence theorem supplies one by taking a punctured sphere whose free fundamental group surjects onto $W$. For a split maximal torus $T_0$ in $G=E_8$, lift the homomorphism $\rho:\Gamma_F\to W=N_G(T_0)/T_0$ set-theoretically to the normalizer. Its factor set defines the obstruction class in $H^2(F,{}^\rho T_0)$, with torus action twisted by $\rho$. This class vanishes. In fact, for every $F$-torus $U$, the Kummer sequence and $\operatorname{cd}(F)=1$ make multiplication by every positive integer injective on $H^2(F,U)$. Restriction to a finite splitting field gives zero because the Brauer group there is zero. Composing with corestriction kills $H^2(F,U)$ by the degree of that field, so $H^2(F,U)=0$. The lifted normalizer cocycle becomes trivial in $H^1(F,G)$ by Steinberg's theorem. Writing it as $g^{-1}\sigma(g)$ gives the descended maximal torus $gT_0g^{-1}$ with the prescribed Weyl action.

After extending scalars to $K=F(t)$, the extension $\mathcal E=E(t)$ still has Galois group $W$. The transcendence-degree bound gives $\operatorname{cd}(K)\le 2$, with equality since the symbol $(s,t)_2$ has nonzero residue at $t=0$.

Over a separable closure, a connected reductive subgroup containing $T$ is generated by $T$ and the root groups of its symmetric closed subsystem. Each Galois-stable subsystem gives a subgroup that descends by uniqueness. Every root subsystem in $E_8$ is closed under root addition: for roots $\alpha,\beta$ with $\alpha+\beta$ a root, one has $s_\alpha(\beta)=\alpha+\beta$.

In $\bar W=W/\{\pm1\}=O_8^+(2)$ the stabilizer of a nonempty proper subsystem is proper, by transitivity on the 120 root lines. It contains a reflection in one of its roots. The reflection has determinant $-1$ in $W$, and the central inversion has determinant $+1$, so the stabilizer is outside the determinant-one subgroup $\Omega_8^+(2)$. By [Totaro, §8](https://www.math.ucla.edu/~totaro/papers/public_html/e8.pdf#page=22), every maximal subgroup of the full quotient other than $\Omega_8^+(2)$ stabilizes one of the eight subsystems in the table, up to conjugacy. The list of indices also appears in [Jouve, Kowalski and Zywina, §3](https://people.math.ethz.ch/~kowalski/weyl-group-e8.pdf#page=8).

If a subgroup exists over $L$, the image $P$ of $\Gamma_L$ in $W$ stabilizes its subsystem. The index $[W:P]=[\mathcal E\cap L:K]$ divides $[L:K]$. The containment in a maximal subsystem stabilizer forces one of the eight indices to divide $[L:K]$. Conversely, taking the fixed field in $\mathcal E$ of a stabilizer in $W$ realizes its index. That field has the form $E^M(t)$. Adjoining a root of $X^r-t$, which is Eisenstein at $t$, realizes every positive multiple $r$ of the index.

The image of the absolute Galois group of the normal closure of $L$ is normal in $\bar W$ and contained in a proper subsystem stabilizer. The simple subgroup $\Omega_8^+(2)$ is transitive on root lines: composing with a reflection fixing a given line allows the determinant to be chosen when mapping that line to another. Every nontrivial normal subgroup of $\bar W$ contains $\Omega_8^+(2)$. Indeed, one intersecting $\Omega_8^+(2)$ trivially would centralize it. In the faithful action on root lines a centralizing permutation fixes any specified line, since its stabilizer in $\Omega_8^+(2)$ fixes only that line, by row $H_1$ of Totaro's table. Transitivity then makes the permutation trivial. The image of the normal closure must therefore be trivial, since $\Omega_8^+(2)$ cannot stabilize a nonempty proper subsystem. Thus the normal closure contains $\mathcal E^{\{\pm1\}}$. This field has degree $2\cdot2^{12}(2^4-1)\prod_{i=1}^3(2^{2i}-1)=348364800$. Over it all symmetric subsystems are stable.

## Lifting a chosen subgroup torsor to its simply connected cover

For each $p\in\{2,3,5\}$, split $E_8$ over $K$ has a split semisimple full-rank subgroup $H$ and a class $x\in H^1(K,H)$ whose restriction fails to lift to $H^1(L,H_{\rm sc})$ for every finite extension $L/K$ of degree prime to $p$.

Let $Z=Z(H_{\rm sc})$ and $C=\ker(H_{\rm sc}\to H)$. An $H_{\rm ad}$-class with connecting class $b\in H^2(K,Z)$ lifts to $H$ if the image of $b$ in $H^2(K,Z/C)$ is zero, by exactness for the central extension $1\to Z/C\to H\to H_{\rm ad}\to1$. For every resulting lift $x$, its own connecting class in $H^2(K,C)$ maps to $b$, by naturality for the two central extensions. Consequently a nonzero $b$ of order $p$ obstructs a lift even after a prime-to-$p$ extension by restriction and corestriction. Write $\beta_p=[(s,t)_p]$ for the Brauer class of the degree-$p$ cyclic algebra. It has order $p$ by the $t$-adic residue, the class of $s$ in $\mathbb C(s)^*/\mathbb C(s)^{*p}$.

- For $p=3$, use $A_8$. The coroot inclusion has index three by the Gram determinant 9, so $H=\mathrm{SL}_9/\mu_3$. The degree-nine algebra $M_3((s,t)_3)$ defines an adjoint class with boundary $\beta_3\in H^2(K,\mu_9)=\operatorname{Br}(K)[9]$. The quotient map identifies with $z\mapsto z^3$ from $\mu_9$ to $\mu_3$, so the image is $3\beta_3=0$.
- For $p=5$, use $A_4^2$. Each component has Gram determinant 5, so the inclusion has index five. The resulting kernel of order five in $\mu_5^2$ projects nontrivially to each factor. An axial kernel would give an integral index-five overlattice of one $A_4$ root lattice, with determinant $5/25=1/5$. Thus $C$ is the graph $z\mapsto(z,z^a)$ with $a\in\{1,2,3,4\}$. The degree-five algebras $(s,t)_5,(s,t^a)_5$ give boundary $(\beta_5,a\beta_5)$, in the image of $H^2(K,C)$.
- For $p=2$, use $A_1^8$ with roots $e_1\pm e_2,e_3\pm e_4,e_5\pm e_6,e_7\pm e_8$. Half the sum of the first four is $e_1+e_3$, an $E_8$ root. The kernel contains the diagonal $\mu_2$ on those four factors with identity in the others. Choose the quaternion algebra $(s,t)_2$ for the four corresponding factors of $\mathrm{PGL}_2^8$ and split algebras elsewhere. Its boundary comes from $H^2(K,C)$ by this diagonal inclusion.

These indices use the coroot lattice $Q(\Phi_H)$ inside the cocharacter lattice of the ambient maximal torus, which is the unimodular $E_8$ lattice. All the induced $E_8$-classes are neutral by de Jong, He and Starr. The lift obstructions persist for the specified subgroup torsors even in this case.

### The two obstructions on the same torus

The torus $T$ with full Weyl image also gives a lift obstruction after a prime-to-five extension that makes an $A_4^2$ subsystem stable. Take a Sylow 5-subgroup $P=C_5\times C_5$ of $W$ generated by a five-cycle in each factor of $W(A_4)^2$. Let $k=E^P$ and $L=k(t)$. Then $[L:K]$ is prime to five. The subgroup $H$ of type $A_4^2$ containing $T_L$ is defined over $k$ before adjoining $t$. Its form is inner, since the image $P$ acts through the two Weyl groups. It is split over $k$ by Steinberg's theorem. The preimage $\widetilde T$ of $T_L$ in $H_{\rm sc}$ is a product of two norm-one tori of cyclic quintic extensions $k_i(t)/L$. Indeed, on the coroot lattice of each $A_4$ the five-cycle acts on the sum-zero sublattice of $\mathbb Z^5$, the cocharacter lattice of the corresponding norm-one torus.

Write $k_i=k(\sqrt[5]{a_i})$. The classes of $a_1,a_2$ in $k^*/k^{*5}$ are independent since $E/k$ has group $P$ and the two five-cycles act on separate factors. Put $b=a_1/a_2$ and $Q(t)=t^5-b$. The polynomial $Q$ is irreducible over $k$ and is the norm of $t-\sqrt[5]{b}$ from $k(\sqrt[5]{b})(t)$. The cyclic algebra class

$$
\gamma=(a_1,Q(t))_5=(a_2,Q(t))_5\in \operatorname{Br}(L)[5]
$$

has nonzero residue at $Q$. The residue is the class of $a_1$ in $k(\sqrt[5]{b})^*/k(\sqrt[5]{b})^{*5}$, which is nonzero by Kummer independence. The two symbol expressions show that $\gamma$ restricts to zero over both $k_i(t)$.

In the sequence $1\to C\to\widetilde T\to T_L\to1$, again take $C=\mu_5$ embedded as $z\mapsto(z,z^a)$. On each norm-one factor the map from $H^2(L,C)$ to the Brauer group of $k_i(t)$ is restriction, with the second factor multiplied by $a$. The map from $H^2$ of the norm-one torus to that Brauer group is injective by Hilbert 90 and the norm exact sequence. Hence $\gamma$ lies in the kernel of $H^2(L,C)\to H^2(L,\widetilde T)$ and is the boundary of a class in $H^1(L,T_L)$. Its image in $H^1(L,H)$ has boundary $\gamma$ by naturality. This class cannot lift to $H_{\rm sc}$ after any further prime-to-five extension, although the ambient $E_8$ class is neutral.

## Vanishing of a chosen torus lift

For a second maximal torus $T'$ over $K$, the neutral fiber of $H^1(K,T')\to H^1(K,E_8)$ contains infinitely many independent classes of order two. Every nonzero linear combination remains nonzero after every odd-degree extension.

Use the split $A_1^8$ subgroup from above. Place the norm-one torus $U$ of $K(\sqrt{s})/K$ in each $\mathrm{SL}_2$ factor by multiplication on the quadratic algebra. Its image from $U^8$ is a maximal torus $T'$ in $E_8$. Both cocharacter lattices carry simultaneous inversion, so any integral Smith basis change is Galois-equivariant. The coroot inclusion has index 16 by the Gram determinants. Twice each vector of the $E_8$ lattice belongs to the $A_1^8$ lattice: twice an $E_8$ vector is integral with all eight coordinates of the same parity, and the latter lattice requires equal parity within each of the four coordinate pairs. The Smith factors are therefore $1,1,1,1,2,2,2,2$.

The norm exact sequence gives $H^1(K,U)=K^*/N(K(\sqrt{s})^*)$ of exponent two. In the Smith bases, the image of $H^1(K,U^8)$ in $H^1(K,T')$ is $H^1(K,U)^4$. This image maps to the neutral class via $H^1(K,\mathrm{SL}_2^8)=1$. The classes of $t-a$ for distinct $a\in\mathbb C$ are independent in $H^1(K,U)$, since at each valuation $t=a$ the quadratic extension is unramified and inert. Norms have even valuation there and $t-a$ has odd valuation only at its own place among this family. Restriction followed by corestriction on $H^1(K,T')$ is multiplication by the extension degree, so odd degrees preserve nonzero two-torsion classes. A descent proof using a torus lift must allow for the full neutral fiber or provide a special choice of lift.

## Integer verification

The script below generates the Weyl action on the 120 root lines and enumerates the eight subsystem orbits. It checks the lattice determinants and root identity used in the kernel examples. The classification step uses Totaro's §8 separately.

```python
from fractions import Fraction
from itertools import combinations, product
from sys import argv


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def unit_pair(i, j, a=2, b=-2):
    return tuple(a if k == i else b if k == j else 0 for k in range(8))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def line(root):
    return root if root > tuple(-x for x in root) else tuple(-x for x in root)


def reflect(a, b):
    q, r = divmod(dot(a, b), 4)
    require(r == 0, "nonintegral reflection")
    return tuple(y - q*x for x, y in zip(a, b))


def gram_det(basis):
    g = [[Fraction(dot(a, b), 4) for b in basis] for a in basis]
    det = 1
    for i, row in enumerate(g):
        pivot = row[i]
        require(pivot > 0, "dependent roots")
        det *= pivot
        for other in g[i+1:]:
            ratio = other[i] / pivot
            for j in range(i+1, len(row)):
                other[j] -= ratio * row[j]
    return det


def orbit(seed, moves):
    seen = {seed}
    queue = [seed]
    for item in queue:
        for move in moves:
            image = move(item)
            if image not in seen:
                seen.add(image)
                queue.append(image)
    return seen


ints = {unit_pair(i, j, a, b) for i, j in combinations(range(8), 2)
        for a, b in product((-2, 2), repeat=2)}
roots = ints | {x for x in product((-1, 1), repeat=8) if sum(x) % 4 == 0}
lines = {line(root) for root in roots}
require(len(roots) == 240 and len(lines) == 120, "wrong E8 root count")

simple = [(1,-1,-1,-1,-1,-1,-1,1), unit_pair(0, 1, 2, 2)]
simple += [unit_pair(i, i+1, -2, 2) for i in range(6)]
require(gram_det(simple) == 1, "wrong E8 lattice determinant")
if argv[1:] == ["--missing-reflection"]:
    simple = simple[1:]
elif argv[1:] not in ([], ["--wrong-chain"], ["--wrong-kernel"]):
    raise SystemExit("unknown control")
perms = [{b: line(reflect(a, b)) for b in lines} for a in simple]
require(all(set(p.values()) == lines for p in perms), "invalid reflection permutation")
line_moves = [p.__getitem__ for p in perms]
require(len(orbit(line(unit_pair(0, 1)), line_moves)) == 120, "root lines not transitive")


def subsystem(a):
    seeds = frozenset(line(b) for b in a)
    moves = [lambda b, v=v: line(reflect(v, b)) for v in a]
    result = frozenset().union(*(orbit(seed, moves) for seed in seeds))
    require(result <= lines, "invalid subsystem")
    return result


def complement(s):
    return frozenset(b for b in lines if all(dot(a, b) == 0 for a in s))


def chain(n):
    return [unit_pair(i, i+1) for i in range(n)]


def a2s(pool):
    for a, b in combinations(sorted(pool), 2):
        if abs(dot(a, b)) == 4:
            yield subsystem([a, b])


a1 = subsystem(chain(1))
a2 = subsystem(chain(2))
a4_basis = chain(4)
if "--wrong-chain" in argv:
    a4_basis[-1] = unit_pair(4, 5)
a4 = subsystem(a4_basis)
a8_basis = chain(6) + [unit_pair(6, 7, 2, 2), (-1,)*8]
doubled_a1_basis = [unit_pair(i, i+1, 2, b)
                    for i in range(0, 8, 2) for b in (2, -2)]
four_a2 = None
for second in a2s(complement(a2)):
    for third in a2s(complement(a2 | second)):
        fourth = complement(a2 | second | third)
        if len(fourth) == 3 and set(a2s(fourth)) == {fourth}:
            four_a2 = a2 | second | third | fourth
            break
    if four_a2 is not None:
        break
require(four_a2 is not None, "no four orthogonal A2 factors")

expected = [
    ("A1 E7", a1 | complement(a1), 64, 120),
    ("D8", frozenset(map(line, ints)), 56, 135),
    ("A8", subsystem(a8_basis), 36, 960),
    ("A2 E6", a2 | complement(a2), 39, 1120),
    ("D4 D4", frozenset(line(b) for b in ints
                        if not any(b[:4]) or not any(b[4:])), 24, 1575),
    ("A1^8", subsystem(doubled_a1_basis), 8, 2025),
    ("A2^4", four_a2, 12, 11200),
    ("A4 A4", a4 | complement(a4), 20, 12096),
]
indices = [index for _, _, _, index in expected]
require([min(i for i in indices if i % p) for p in (2, 3, 5)] ==
        [135, 1120, 12096], "wrong prime-to-p minima")
for label, seed, size, index in expected:
    require(len(seed) == size, f"{label}: wrong root-line count")
    moves = [lambda s, p=p: frozenset(p[b] for b in s) for p in perms]
    require(len(orbit(seed, moves)) == index, f"{label}: wrong orbit size")
    print(f"{label}: {size} root lines, index {index}")

require(gram_det(a8_basis) == 9, "wrong A8 determinant")
require(gram_det(a4_basis) == 5 and len(complement(a4)) == 10,
        "wrong A4 component")
require(gram_det(doubled_a1_basis) == 256, "wrong A1^8 determinant")
half_indices = (0, 1, 2, 3) if "--wrong-kernel" not in argv else (0, 1, 2)
half_sum_twice = tuple(sum(x) for x in zip(*(doubled_a1_basis[i] for i in half_indices)))
require(half_sum_twice in {tuple(2*x for x in b) for b in roots},
        "central element is not represented in the E8 lattice by the specified root")
print("Central-cover lattice data verified")
```

Save the block as `root_check.py` and run `python3 -E -B -O root_check.py`. Run it again with each of `--missing-reflection`, `--wrong-chain`, and `--wrong-kernel`. These controls must exit nonzero on the root-line orbit, subsystem size, and diagonal kernel checks, respectively.
