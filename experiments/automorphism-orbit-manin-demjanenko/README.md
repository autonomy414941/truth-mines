# Effective Mordell for automorphism orbits: the full Manin–Demjanenko range, explicitly

Garcia-Fritz and Pasten (arXiv:2503.10443v2, "GF–P") bound the height of the rational
points of a curve `X` of genus `g ≥ 2` with a group `H` of `n` automorphisms, when a
sphere-packing quantity `τ(g, r, n)` is positive; `r` is the rank of the Jacobian. Their
bound is explicit in Arakelov invariants. They write that their theorem and the classical
method of Manin and Demjanenko do not seem to contain each other.

This folder proves that, for the set of curves covered, their theorem is contained in
that method, and it makes the method explicit for automorphism orbits in its full range of
ranks when `X/H` has genus `0`. It also shows that the later criterion of Prakash
(arXiv:2509.22672v1) can hold only when a factor of the Jacobian has rank `0`. It does not
enlarge the class of curves for which Mordell's conjecture is effective: that class is the
one of Manin and Demjanenko.

## Reusable core and next barrier

- **Reusable core.** (1) The orbit inequality (Theorem 5): for `σ ∈ H` with `F_σ` rational
  fixed points, `⟨j(P), σ j(P)⟩ ≤ ((2 − F_σ)/(2g)) ĥ(j(P)) + ⟨j(P), s_σ⟩ + C_σ` with an
  explicit `C_σ`; it sharpens the explicit gap principle of GF–P on orbits, and it is
  two-sided when `X/H` has genus `0`. (2) Two local inequalities that carry it and hold on
  their own: `[D_P . D_{σP}]_𝔭 ≥ Σ_x [D_P . D_x]_𝔭` on the minimal regular model, and
  `Σ_x γ(P, x) − γ(P, σP) ≥ −a(F) sup γ` on a Riemann surface, where `a(0) = 1` and
  `a(F) = 2g + 3 − F` for `F ≥ 1`, with the integral
  formula behind it. (3) The matrix `A = (χ(σ^{-1}τ)/2g)`: its rank `R_H` and its
  eigenvalues `n m_ρ/(2g d_ρ)` give the rank condition and the leading constant, and
  `verify_orbit_characters.py` computes them exactly for hyperelliptic curves with
  automorphisms given by Möbius maps, and counts fixed points modulo `p` for the plane
  quartic of Proposition 9 with `t = 3`.
- **Next barrier.** (1) The two-sided bound needs `X/H` of genus `0`; for a quotient of
  positive genus one needs an explicit comparison of `ĥ(j(P))` with the height of the image
  point on `X/H`. (2) The constants contain `(ω̂.ω̂)` and the heights `ĥ(s_σ)` of the
  fixed-point classes, and assume the fixed points rational; an upper bound for
  `(ω̂.ω̂)` in terms of the Faltings height is known to us only in the semistable case.
  (3) No curve with certified ranks is exhibited where Theorem 6 applies and no earlier
  explicit bound does; this needs a simple factor of the Jacobian of dimension at least
  `2`. A candidate is the genus `5` curve with 12 automorphisms in the verifier: by the
  representation theory of its group, its Jacobian is isogenous to `E × B^2` with `B` an
  abelian surface. We did not check that `B` is simple, and its rank would have to be
  computed. (4) Beyond the Manin–Demjanenko range (`r_e ≥ R_e` for all `e` with
  `λ_e > 0`) the orbit method gives nothing; that is the range of Chabauty-type methods.

## Results

Statements are in `statement.md`, proofs in `proof.md`.

- **Theorem 2 (containment).** If `n ≥ 3`, `r ≥ 1` and `τ(g, r, n) > 0`, then `r < R_H`,
  where `R_H` is the dimension of the image of `Q[H]` in `End(J) ⊗ Q`. This is the
  hypothesis of Manin and Demjanenko for `R_H` morphisms `σ_i ∘ j : X → J`. The proof is
  short: the automorphisms give `n` unit vectors in `R^{R_H}` with pairwise cosines at
  most `1/g`.
- **Propositions 3 and 4 (local inequalities).** See above.
- **Theorem 5 (orbit inequality).** See above. For `F_σ = 0` it is the gap principle of
  GF–P; for `F_σ ≥ 1` the coefficient of the height is smaller.
- **Theorem 6 and Corollary 7 (explicit bound).** Assume `X/H` has genus `0` and the fixed
  points are rational over `K`. Let `e` be a central idempotent of `Q[H]`, `R_e = dim e Q[H]`,
  `r_e` the rank of `eJ` over the field `K_0 ⊆ K` of the points, and `λ_e` the smallest
  eigenvalue of `A` on `e R[H]`. If `λ_e > 0` and `r_e < R_e`, in particular if
  `rk J(K_0) < R_H`, then every `P ∈ X(K_0)` with trivial stabiliser has
  `λ_e ĥ(j(P)) ≤ B_H ĥ(j(P))^{1/2} + 2 C_H`, hence `ĥ(j(P)) ≤ (B_H^2 + 4 λ_e C_H)/λ_e^2`.
  For a primitive `e`, `λ_e = n m/(2g d)`, with `d` the degree and `m` the multiplicity in
  `H^1` of its complex constituents.
- **Proposition 11 (the averaged criterion of Prakash).** Prakash bounds the height when
  an average `S_μ` of the automorphisms has all eigenvalues above `1/g` on `J(K) ⊗ R`.
  Part 1: this, and even `β_μ > κ_μ`, forces a nonzero factor `eJ` of rank `0`, so the
  curve maps to an abelian variety with finitely many rational points. Part 2: the orbit
  inequality lowers the threshold from `1/g` to `κ_μ = Σ μ(σ)(2 − F_σ)/(2g)`, with an
  explicit bound, and this part does not need `X/H` of genus `0`.
- **Proposition 9 (the criteria differ).** For the smooth plane quartics
  `x^4 + y^4 + z^4 + t(x^2y^2 + y^2z^2 + z^2x^2) = 0` with the 24 rotations of the cube,
  `R_H = 9` and `τ(3, 6, 24) ≤ 0`. So for rank `6` the theorem of GF–P does not apply and
  Corollary 7 does, with constants over a field that contains the fixed points.

## What is not achieved

- **No new class of curves.** The hypothesis of Theorem 6 is the hypothesis of Manin and
  Demjanenko, whose method is effective in principle. The leading term of the orbit
  inequality is their classical computation (Proposition 8).
- **No new explicit case is exhibited.** For Jacobians isogenous to products of elliptic
  curves, Viada (arXiv:1609.04615v1) already has explicit bounds in the same range of
  ranks. This covers the plane quartics of Proposition 9 and the two genus `2` examples of
  GF–P. Theorem 6 is new as an explicit bound only when the factor `eJ` has simple parts
  of dimension at least `2`, and we give no such curve with proven ranks.
- **The cases of Proposition 11 are elementary for finiteness.** There the rational
  points map to the torsion points of a factor of rank `0`. Part 2 adds an explicit height
  bound in the Arakelov invariants, not a new class of curves.
- **No better constants than GF–P.** On their example `y^2 = x^6 + x^4 + x^2 + 1` we have
  `B_H = 0` and `λ_e = 2`, so the first inequality of Theorem 6 gives
  `ĥ(j(P)) ≤ C_H = 124 S_∞ + 5.5 (ω̂.ω̂) + 28.5 φ`, with constants over a field that contains
  the fixed points. Their bound, for the rank `2` of this curve, is
  `M(X)/(2gτ) ≈ 19.3 W + 7.2 φ` over `Q`, with `W` the upper bound of Wilms for `S_∞`. These numbers are computed by hand from the definitions, not by
  the scripts.
- **Stacking the Atkin–Lehner height bound of
  `experiments/szpiro-atkin-lehner-quotient/` gives no breakthrough.** This is a judgement,
  not a theorem, and it rests on a limited reading: the introduction of Fan and von Känel
  and the passage where they prove their explicit bounds, and only the abstract of
  Alpöge. The bounds of Fan and von Känel come from the effective Shafarevich theorem for
  abelian varieties of `GL_2`-type, with isogeny estimates, and are polynomial in a
  discriminant with large exponents; the abstract of Alpöge describes a result through
  abelian varieties of the same type. Our bound is for elliptic curves
  over `Q`, has an unknown constant, and saves a factor that depends only on the number
  of prime factors of the conductor. A projective curve of genus at least `2` is not a
  moduli space of elliptic curves, so the bound has no direct place in a Parshin
  construction for such a curve. We did not work out the two other routes named in the
  assignment, a bound for the Arakelov invariants of GF–P through Faltings heights and
  modular parametrisations. For the first, a bound with an unknown constant cannot make
  the constants of GF–P explicit.
- Effective Mordell in general stays open.

## Status of the proof

The proofs rest on statements that we cite and did not re-prove; `literature-notes.md`
gives the wording and the place of each.

- From GF–P: the Arakelov set-up on the minimal regular model, adjunction for sections,
  `(ω̂.ω̂) ≥ 0`, the fibral bounds, and the two identities that express `ĥ(j(P))` and
  `⟨j(P), j(Q)⟩` as intersection numbers. These rest in turn on Arakelov, Faltings,
  Hriljac, Lang and Sun.
- From Wilms (arXiv:1605.00847v3): the axioms of the Arakelov–Green function, the
  curvature form of the diagonal bundle, and the upper bound of the Green function.
- Proposition 8 and Proposition 10 use textbook facts on Weil heights that were not
  re-read at a source. They support the numerical experiment only.

## Verification

Run from this folder. Both scripts use the standard library only and take no arguments.

```
python3 -E -B -O verify_orbit_characters.py     # about 1 s
python3 -E -B -O verify_orbit_height_law.py     # about 6 s
python3 -B -m unittest test_verifiers           # 56 tests
```

- `verify_orbit_characters.py` works in exact arithmetic, except for the table of
  `τ(2, 2, n)`, which it compares in floating point. For five hyperelliptic curves of genus
  `2`, `2`, `4`, `5`, `2` (the two examples of GF–P and the example of Prakash among them)
  it computes the character on the differentials and the fixed points of every
  automorphism, independently. It checks `χ(σ) = 2 − F_σ`, `Σ χ = 0`, and that `A` is
  symmetric and positive semidefinite with entries at most `1/g` off the diagonal. The
  constituents `(d, m)` of `H^1` are entered by hand. The script computes the number of
  different constituents from `χ` and compares it with the number of pairs, and it compares
  the spectrum of `A` with the one Lemma 1 predicts from the pairs; for these curves the
  two checks together determine the pairs. For the plane quartic with `t = 3` it takes
  `χ = 2 tr` from the proof and checks that the 24 matrices preserve the equation, that the
  curve is smooth modulo `13, 37, 61`, and that `2 − 2 tr(σ)` is the number of fixed points
  modulo these primes. It reproduces the table of `τ(2, 2, n)` of GF–P, and it checks that
  the `16 × 16` matrix behind `τ(3, 6, 24) ≤ 0` is positive semidefinite of rank `6`.
  Controls: a map that is not an automorphism; a count of fixed points that changes when
  the equation gets a branch point at a fixed abscissa (with an equation that the map
  does not preserve); a matrix that does not preserve
  the quartic and two singular cases; a reflection, for which the count is `4` and not
  `2 − 2 tr`; another graph on the same 16 words.
- `verify_orbit_height_law.py` tests the orbit law on approximate canonical heights. On
  `y^2 = x^6 + a x^4 + a x^2 + 1`, `a = 1, 2, 5`, it takes ten points over quadratic fields
  and computes `⟨j(P), σ j(P)⟩` for `σ = (−x, y)` and `σ = (1/x, y/x^3)`, both with two
  fixed points. The law predicts bounded values. The script requires that `ĥ(j(P))`
  reaches `80`, that both pairings stay below `4` in absolute value, and that the
  parallelogram law holds to `10^-2`. Observed: `ĥ(j(P))` runs from `5` to `94`, the largest
  pairing is `2.16`, and the largest defect is `8·10^-4`; a coefficient `±1/2`, as for `0`
  or `4` fixed points, would give about `47` at the largest point. Control: with `y/x` in
  place of `y/x^3` in the chord formula the parallelogram law must fail by more than `1`
  on each of the first six points of each curve; the observed defect is at least `4.8`.
  The control covers the chord computation only. The bound on the pairings has no control
  of its own: in the group generated by `t`, `u` and the hyperelliptic involution, every
  element other than the identity and the hyperelliptic involution has two fixed points.
  This is evidence for the leading term, not a proof.

## Files

- `statement.md`, `proof.md`: statements and proofs.
- `literature-notes.md`: the cited statements, as read in the sources.
- `prior-work.md`: output of `tools/check_prior_art.py`.
- `orbit_algebra.py`: exact linear algebra and group closure for the verifiers.
- `verify_orbit_characters.py`, `verify_orbit_height_law.py`, `test_verifiers.py`.
