module

public import TruthMines.Core.NumberTheory.Sieve.MaynardVariational

/-!
# Statements for Multi-Body Rational Correlations and `M_53 > 3.9968`

Defines the multi-body rational trial family `multiBodyTrial`, the explicit 57-term 53-dimensional
4-body trial witness `witness53Trial`, and the Laplace–Bromwich energy certificate obligation
`MultiBody53EnergyCert`, together with the settled Rayleigh-admissibility and certified lower-bound
claims.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators
open TruthMines.Core.NumberTheory.Sieve

namespace TruthMines.Results.MaynardMultiBodySieve

/-- Single-coordinate rational Maynard–Polymath channel `u(x) = (1 + A x)⁻¹`. -/
noncomputable def rationalChannel (A x : ℝ) : ℝ :=
  (1 + A * x)⁻¹

/-- Full separable rational channel product `∏_{j=0}^{n-1} (1 + A t_j)⁻¹`. -/
noncomputable def rationalChannelProd {n : ℕ} (A : ℝ) (t : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, rationalChannel A (t j)

/-- `m`-th Newton power sum `P_m(A, t) = ∑_{j=0}^{n-1} (1 + A t_j)^{-m}` of the rational channels.
Polynomials in `P_1, P_2, …` generate all symmetric multi-body rational correlations on `R_n`. -/
noncomputable def channelPowerSum {n : ℕ} (A : ℝ) (m : ℕ) (t : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (rationalChannel A (t j)) ^ m

/-- Specification of one multi-body correlation basis term
`coeff * (1 - ∑ t_j)^collarDeg * (∏_j u_j) * ∏_{m ∈ modes} P_m(A, t)`. -/
structure MultiBodyTerm where
  /-- Exponent `d` on the simplex collar slack `(1 - ∑ t_j)^d`. -/
  collarDeg : ℕ
  /-- Multiset (represented as a list) of power-sum degrees `[m_1, …, m_r]` forming the `r`-body
  correlation factor `∏_{m ∈ modes} P_m(A, t)`. Empty list `[]` recovers a single-channel polynomial-collar rational term. -/
  modes : List ℕ
  /-- Real linear-combination weight. -/
  coeff : ℝ

/-- Evaluation of a single `MultiBodyTerm` at `t : Fin n → ℝ`. -/
noncomputable def evalMultiBodyTerm {n : ℕ} (A : ℝ) (term : MultiBodyTerm) (t : Fin n → ℝ) : ℝ :=
  term.coeff * (1 - ∑ j : Fin n, t j) ^ term.collarDeg *
    rationalChannelProd A t *
    (term.modes.map (fun m => channelPowerSum A m t)).prod

/-- Non-separable multi-body rational trial function on `ℝ^n` built from a finite list of
`MultiBodyTerm`s. -/
noncomputable def multiBodyTrial {n : ℕ} (A : ℝ) (terms : List MultiBodyTerm)
    (t : Fin n → ℝ) : ℝ :=
  (terms.map (fun term => evalMultiBodyTerm A term t)).sum

/-- Rational pole scale `A = 175` of the `k = 53` 4-body trial witness `witness_multibody53.json`. -/
def witness53A : ℝ := 175

/-- Explicit 57-term 4-body rational trial specification from `witness_multibody53.json`
(`coeff_den = 100000`, spanning 1-body through 4-body Newton power-sum correlations). -/
noncomputable def witness53Terms : List MultiBodyTerm := [
  { collarDeg := 0, modes := [], coeff := (38671863 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1], coeff := (-10532771 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1], coeff := (886748 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 1], coeff := (-30293 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 1, 1], coeff := (302 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 1, 2], coeff := (-693 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 1, 3], coeff := (-3 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 2], coeff := (61952 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 2, 2], coeff := (358 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 1, 3], coeff := (-6631 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 2], coeff := (-1305833 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 2, 2], coeff := (-23137 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 2, 3], coeff := (1981 : ℝ) / 100000 },
  { collarDeg := 0, modes := [1, 3], coeff := (102849 : ℝ) / 100000 },
  { collarDeg := 0, modes := [2], coeff := (10518538 : ℝ) / 100000 },
  { collarDeg := 0, modes := [2, 2], coeff := (43274 : ℝ) / 100000 },
  { collarDeg := 0, modes := [2, 2, 2], coeff := (-857 : ℝ) / 100000 },
  { collarDeg := 0, modes := [2, 3], coeff := (361065 : ℝ) / 100000 },
  { collarDeg := 0, modes := [3], coeff := (-2102697 : ℝ) / 100000 },
  { collarDeg := 0, modes := [3, 3], coeff := (-120477 : ℝ) / 100000 },
  { collarDeg := 1, modes := [], coeff := (109401849 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1], coeff := (-19653409 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1], coeff := (1342374 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1, 1], coeff := (-39319 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1, 1, 1], coeff := (410 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1, 1, 2], coeff := (-401 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1, 2], coeff := (27954 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 1, 3], coeff := (1426 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 2], coeff := (-607192 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 2, 2], coeff := (3315 : ℝ) / 100000 },
  { collarDeg := 1, modes := [1, 3], coeff := (-129860 : ℝ) / 100000 },
  { collarDeg := 1, modes := [2], coeff := (3343686 : ℝ) / 100000 },
  { collarDeg := 1, modes := [2, 2], coeff := (-53069 : ℝ) / 100000 },
  { collarDeg := 1, modes := [2, 3], coeff := (-29990 : ℝ) / 100000 },
  { collarDeg := 1, modes := [3], coeff := (2821905 : ℝ) / 100000 },
  { collarDeg := 2, modes := [], coeff := (24007327 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1], coeff := (-5783240 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 1], coeff := (290911 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 1, 1], coeff := (-8793 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 1, 1, 1], coeff := (219 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 1, 2], coeff := (-8048 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 2], coeff := (-102421 : ℝ) / 100000 },
  { collarDeg := 2, modes := [1, 3], coeff := (168682 : ℝ) / 100000 },
  { collarDeg := 2, modes := [2], coeff := (6225839 : ℝ) / 100000 },
  { collarDeg := 2, modes := [2, 2], coeff := (20484 : ℝ) / 100000 },
  { collarDeg := 2, modes := [3], coeff := (-3729956 : ℝ) / 100000 },
  { collarDeg := 3, modes := [], coeff := (64104429 : ℝ) / 100000 },
  { collarDeg := 3, modes := [1], coeff := (-6565664 : ℝ) / 100000 },
  { collarDeg := 3, modes := [1, 1], coeff := (341436 : ℝ) / 100000 },
  { collarDeg := 3, modes := [1, 1, 1], coeff := (-8046 : ℝ) / 100000 },
  { collarDeg := 3, modes := [1, 2], coeff := (255571 : ℝ) / 100000 },
  { collarDeg := 3, modes := [2], coeff := (-4944085 : ℝ) / 100000 },
  { collarDeg := 3, modes := [3], coeff := (-585198 : ℝ) / 100000 },
  { collarDeg := 4, modes := [], coeff := (9259979 : ℝ) / 100000 },
  { collarDeg := 4, modes := [1], coeff := (-737179 : ℝ) / 100000 },
  { collarDeg := 4, modes := [1, 1], coeff := (40867 : ℝ) / 100000 },
  { collarDeg := 4, modes := [2], coeff := (-1301842 : ℝ) / 100000 }
]

/-- The 53-dimensional coordinate-symmetric 4-body trial function on `R_{53}`. -/
noncomputable def witness53Trial : (Fin 53 → ℝ) → ℝ :=
  multiBodyTrial witness53A witness53Terms

/-- Finite Laplace–Bromwich interval-arithmetic certificate obligation discharged by
`certificates/maynard-multibody-sieve/` (`verify_multibody53.cpp` and `independent_multibody53.py`):
`I_{53}(witness53Trial) > 0` and `(39968 / 10000) * I_{53}(witness53Trial) < 53 * J_0(witness53Trial)`. -/
def MultiBody53EnergyCert : Prop :=
  0 < standardSimplexEnergy 53 witness53Trial ∧
    ((39968 : ℝ) / 10000) * standardSimplexEnergy 53 witness53Trial <
      (53 : ℝ) * standardMarginalEnergy (0 : Fin 53) witness53Trial

/-- For `0 ≤ A`, if `multiBodyTrial A terms` has positive `L^2` energy on `R_{k+1}`, it is an
admissible coordinate-symmetric test function yielding an immediate lower bound on `M_{k+1}`. -/
def Claim.standardMaynardConstant_ge_multiBodyTrial : Prop :=
  ∀ {k : ℕ} {A : ℝ}, 0 ≤ A →
    ∀ (terms : List MultiBodyTerm),
      0 < standardSimplexEnergy (k + 1) (multiBodyTrial (n := k + 1) A terms) →
      (((k : ℝ) + 1) * standardMarginalEnergy (0 : Fin (k + 1))
            (multiBodyTrial (n := k + 1) A terms)) /
          standardSimplexEnergy (k + 1) (multiBodyTrial (n := k + 1) A terms) ≤
        standardMaynardConstant k

/-- **Certified 4-Body Variational Lower Bound `M_53 > 39968 / 10000 = 3.9968`**:
Transfers `MultiBody53EnergyCert` directly via `standardMaynardConstant_ge_multiBodyTrial` to
`standardMaynardConstant 52` (`M_53`). -/
def Claim.standardMaynardConstant_52_gt_39968_div_10000 : Prop :=
  MultiBody53EnergyCert → (39968 : ℝ) / 10000 < standardMaynardConstant 52

end TruthMines.Results.MaynardMultiBodySieve
