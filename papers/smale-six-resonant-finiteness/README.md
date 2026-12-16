# Six-body central configurations on two resonant mass curves

**Draft research candidate, not an accepted or machine-formalized theorem.**
We request specific early review of the two-valuation pole reduction,
the interfaces between the signed block balances and the exact order
queries, and the first-order exclusion of the last harmonic energy
coincidences. Do not merge this draft without review of those bridges.

## Claimed scope

Consider the planar Newtonian six-body problem with labelled positive
masses, modulo translations, orientation-preserving rotations, and
positive common scaling. One normalizes the central multiplier to one.
The claim is finiteness of the **physical** normalized fibre, not
finiteness of every signed complex fibre and not finiteness for all
positive masses.

After multiplying all masses by a positive common factor, take the
three fixed masses on either of the two curves

```text
(1, s², s²/(1+s)²)      harmonic resonance
(1, s², s³/(1+s²)²)     cube resonance
```

with positive algebraic parameter s. Suppose some finite valuation of
the field containing the masses makes the three fixed masses and all
nonempty subset sums units. In either statement the remaining three
masses are positive algebraic numbers, sufficiently small in the real
ordering (the threshold may depend on the fixed triple), with orders
proportional to (1,6,35). The separately replayed arithmetic
replacement allows (N,N+1,N+12) for N≥2048 and the explicit example
(132,133,144). No real light ratio hierarchy or reflection hypothesis
is used. The quarter point is the intersection of the two curves.

## External problem and prior work

[Smale, *Mathematical problems for the next century*](https://doi.org/10.1007/BF03025291)
asks for finiteness for arbitrary positive masses. Our claim addresses
individual fibres on two exceptional slices of the planar six-body
case. [Tomar, Hexagon 2611.00377v1, §7.3/§8](https://hexagonmath.org/pdf/2611.00377v1#page=27)
gives generic six-body finiteness; the exact projective witnesses
included here put both full resonant curves in the vanishing locus of
his sufficient polynomial, not in the open signed C4 system.
[Liu–Liu, arXiv:2612.21783v1](https://arxiv.org/abs/2612.21783) give
generic, hyperplane-generic and two-fixed-mass results; these do
not imply the particular three-fixed fibres addressed here.
[Xia, JDE 91 (1991), 168–179](https://doi.org/10.1016/0022-0396(91)90137-X)
treats sequentially separated small masses; overlap with the indicated
families is possible and no priority or disjointness claim is made.
[Moczurad–Zgliczyński, arXiv:2109.09110](https://arxiv.org/abs/2109.09110)
study physical light clusters, which are not the signed four-body
energy comparisons used here.

## Reading order and review points

1. The baseline [depth proof](corrected-proof.tex) and [quarter
   arithmetic](extension-round/quarter-order-relaxation.md) lead to
   the [joint centring cap](extension-round/prime-audit/prime-and-centering-addendum.md);
   the [near-level arithmetic](extension-round/ordinary-valuation-round/near-equal-arithmetic-valuation-family.md)
   is an alternative to the original profile.
2. The [base physical proof candidate](extension-round/quarter-resonance-arbitrary-v4.md)
   explains the constant physical energy and the signed block equations.
   Several local notes contain the complete honest and partially forced
   four-body arguments, including the interfaces to exact linear
   rational arithmetic. Earlier local notes deliberately stop at
   gaps discharged in later addenda; the scope asserted here is not
   the scope of those earlier notes in isolation.
3. The [moving-heavy proof](extension-round/moving-resonance-round/moving-heavy-resonance-addendum.md)
   verifies the original two projective witnesses and the coefficient
   use for moving heavy masses. The [energy criterion](extension-round/broad-resonance-round/heavy-energy-and-full-cube-arc.md)
   handles the whole cube curve and an initial harmonic interval.
4. The [harmonic eliminants](extension-round/harmonic-rational-round/rational-harmonic-completion.md)
   reduce to 36 exact polynomial checks and 40 normalized algebraic
   coincidences. The [placement and linear-energy work](extension-round/harmonic-next-order-round/support-and-linear-energy-exclusions.md)
   and the [last twelve exclusions](extension-round/harmonic-next-order-round/remaining-eight-and-four.md)
   compare actual first-order energy at the same physical component
   with that of its extracted signed blocks.

## Replay status

`replay.sh quick` runs the independent cycle and tree programs, verifies
the two projective witnesses, and rechecks the exact numerical
inequalities. `replay.sh full` additionally runs both exact QF_LRA
configurations and the symbolic modular/interval replays; it needs
Python 3 with SymPy, a C++20 compiler, and libz3.so.4. The two SMT
configurations use the same Z3 library, not independently checked
external proof objects. Interval checks in the harmonic phase use
rational endpoints and certified signs, not floating decisions.
Companion Lean files are standalone arithmetic checks, not a Lean
proof of the main statement. No replay classifies the entire
characteristic-zero curve-to-pole or Puiseux bridge by itself.

The early review requested here is: check transfer of the physical
energy through both valuation steps, exhaustivity of the signed
partial rows, and the first-order expansions in the twelve
outstanding energy coincidences of the preceding stage. Until then
the submission is a Draft and makes no claim of satisfying the
Ready certificate requirements.
