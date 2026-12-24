import TruthMines.MaynardMultiBodySieve.MultiBodyCorrelations

/-!
# Explicit 57-Term 4-Body Rational Witness at `k = 53` (`M_{53} > 3.9968`)

Fixes the exact 57-term coordinate-symmetric 4-body rational trial specification
(`witness53A = 175`, `witness53Terms` with common denominator `100000`, `witness53Trial`)
verified by `certificates/maynard-multibody-sieve/` (Claim `multibody-lower-53`), reducing
`M_{53} > 39968 / 10000 = 3.9968` (`standardMaynardConstant_52_gt_39968_div_10000`) directly to
`MultiBody53EnergyCert`, surpassing Polymath8b Table 3 (`arXiv:1407.4897`, `M_{53} ≥ 3.98621`)
and Lewulis Table 1 (`arXiv:2610.41113`, `M_{53} ≥ 3.99017`).
-/

set_option autoImplicit false

open TruthMines.TwinPrimeActiveTubeBounds

open TruthMines.Core.NumberTheory.Sieve

namespace TruthMines.MaynardMultiBodySieve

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

/-- **Certified 4-Body Variational Lower Bound `M_{53} > 39968 / 10000 = 3.9968`**:
Transfers `MultiBody53EnergyCert` directly via `standardMaynardConstant_ge_multiBodyTrial` to
`standardMaynardConstant 52` (`M_{53}`), surpassing Polymath8b Table 3 (`3.98621`) and
Lewulis Table 1 (`3.99017`). -/
theorem standardMaynardConstant_52_gt_39968_div_10000 (hCert : MultiBody53EnergyCert) :
    (39968 : ℝ) / 10000 < standardMaynardConstant 52 := by
  have hle := standardMaynardConstant_ge_multiBodyTrial (k := 52) (A := witness53A)
    (by unfold witness53A; norm_num) witness53Terms hCert.1
  change ((((52 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 53) witness53Trial) /
      standardSimplexEnergy 53 witness53Trial) ≤ standardMaynardConstant 52 at hle
  have hlt : (39968 : ℝ) / 10000 <
      (((52 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 53) witness53Trial) /
        standardSimplexEnergy 53 witness53Trial := by
    rw [lt_div_iff₀ hCert.1]
    linarith [hCert.2]
  exact hlt.trans_le hle

end TruthMines.MaynardMultiBodySieve
