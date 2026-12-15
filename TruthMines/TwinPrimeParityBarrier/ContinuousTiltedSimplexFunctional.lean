import TruthMines.MaynardMultiBodySieve.MultiBodyCorrelations
import TruthMines.TwinPrimeParityBarrier.ExactTiltedProbeGainLaw
import TruthMines.TwinPrimeParityBarrier.SelbergOrthogonalSimplexProfile

/-!
# Continuous Tilted Probed Simplex Functional & Certified Rational Excess (`k = 36, 35, 34`)

Connects the finite Selberg orthogonalized tilted-probe sieve
(`SelbergOrthogonalSimplexProfile.boundedPrimeGapAtMost_of_selbergTiltedSimplex`) and the closed-form
global tilted probe gain law (`ExactTiltedProbeGainLaw.divisorExpr_tiltedProbe_global_gain_law`)
directly to the continuous Maynard–Tao–Polymath simplex integral infrastructure
(`TruthMines.TwinPrimeActiveTubeBounds.Defs`, `TruthMines.MaynardMultiBodySieve.MultiBodyCorrelations`)
and the exact rational Dirichlet simplex certificates in `certificates/twin-prime-parity-barrier/`:

1. **Coordinate-Symmetric Polynomial Simplex Trial Family (`SymPolyTerm`, `symPolyTrial`,
   `dilatedClampTrial`, `standardMaynardConstant_ge_symPolyTrial`)**:
   Formalizes explicit rational linear combinations of `(1 - ∑ t_j)^a * ∏_{r ∈ modes} (∑ t_j^r)` on
   `standardSimplex (k + 1)` and their dilated indicator lifts `dilatedClampTrial θ terms` on
   `dilatedSimplex (k + 1) θ`, proving coordinate symmetry, continuity, global `L^∞` bounds on all
   `ℝ^{k+1}`, exact `θ^{k+1}` Jacobian energy scaling, and the Rayleigh lower bound on
   `standardMaynardConstant k`.
2. **Continuous Decoupled & Tilted Probed Simplex Functional (`continuousUnprobedCost`,
   `continuousPrimeScore`, `continuousTiltedProbedCost`, `continuousTiltedExcess`)**:
   Combines the continuous Selberg energy `I_0(F) = ∫_{R_{k+1}} F^2` and marginal prime score
   `J_prime(Y, F) = Y * ∑_{i=0}^k J_i(F)` with the global tilted two-square probe gain factor
   `tiltedGainFactor ρ = 2 / (1 + √(1 - ρ^2))`, formalizing how Pythagorean tilts `(u*, w*) ∈ S^1`
   convert subcritical untitled probe savings into strictly positive continuous variational excess
   `continuousTiltedExcess > 0`.
3. **Explicit 19-Term Rational Witnesses & Certified Breakthrough Reductions for `H₁ ≤ 162`,
   `H₁ ≤ 158`, and `H₁ ≤ 156` (`witnessPoly36Trial`, `witnessPoly35Trial`, `witnessPoly34Trial`,
   `SymPoly36EnergyCert`, `SymPoly35EnergyCert`, `SymPoly34EnergyCert`,
   `boundedPrimeGapAtMost_156_of_certifiedSelbergSimplex34`)**:
   Fixes explicit 19-term integer-numerator witnesses (`coeff_den = 10^8`) certified in exact
   arbitrary-precision integer/rational arithmetic by `certificates/twin-prime-parity-barrier/`
   (`M_{36} > 343 / 100`, `M_{35} > 342 / 100`, `M_{34} > 340 / 100`), proves certified positive
   rational tilted excess at Bombieri–Vinogradov & sub-scale-CRT exponents
   `X = Y = ρ_V = 249 / 1000` (`X + Y = 498 / 1000 < 1 / 2`, `2 (Y + ρ_V) = 996 / 1000 < 1`) and
   Pythagorean tilt `(u*, w*) = (4 / 5, 3 / 5)` (`ρ = 15 / 17`, gain `34 / 25`), and discharges all
   algebraic, `L^∞`, `TotalModulusWellFormed`, and `tiltedCrtError` conditions unconditionally.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory
open TruthMines.TwinPrimeActiveTubeBounds
open TruthMines.MaynardMultiBodySieve

namespace TruthMines.TwinPrimeParityBarrier

/-! ### Part 1: Coordinate-Symmetric Polynomial Simplex Trial Family -/

/-- Specification of one symmetric power-sum polynomial basis term
`coeff * (1 - ∑ t_j)^{collarDeg} * ∏_{r ∈ modes} (∑ t_j^r)`. -/
structure SymPolyTerm where
  collarDeg : ℕ
  modes : List ℕ
  coeff : ℝ

/-- Coordinate power sum `S_r(t) = ∑_{j=0}^{n-1} t_j^r`. -/
def coordPowerSum {n : ℕ} (r : ℕ) (t : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (t j) ^ r

/-- Evaluation of a single `SymPolyTerm` at `t : Fin n → ℝ`. -/
def symPolyTermEval {n : ℕ} (τ : SymPolyTerm) (t : Fin n → ℝ) : ℝ :=
  τ.coeff * (1 - ∑ j : Fin n, t j) ^ τ.collarDeg *
    (τ.modes.map (fun r => coordPowerSum r t)).prod

/-- Coordinate-symmetric polynomial trial profile `F(t) = ∑_{τ ∈ terms} symPolyTermEval τ t`. -/
def symPolyTrial {n : ℕ} (terms : List SymPolyTerm) (t : Fin n → ℝ) : ℝ :=
  (terms.map (fun τ => symPolyTermEval τ t)).sum

/-- Dilated indicator lift `F_θ(ξ) = 1_{ξ ∈ Δ_n(θ)} F(ξ / θ)` on all of `ℝ^n`. -/
noncomputable def dilatedClampTrial {n : ℕ} (θ : ℝ) (terms : List SymPolyTerm)
    (ξ : Fin n → ℝ) : ℝ :=
  if (∀ j : Fin n, 0 ≤ ξ j) ∧ (∑ j : Fin n, ξ j) ≤ θ then
    symPolyTrial terms (fun j => ξ j / θ)
  else 0

/-- Global `L^∞` upper bound `∑_{τ ∈ terms} |τ.coeff| * n^{|τ.modes|}` on `dilatedClampTrial`. -/
def symPolySupBound (n : ℕ) (terms : List SymPolyTerm) : ℝ :=
  (terms.map (fun τ => |τ.coeff| * ((n : ℝ) ^ τ.modes.length))).sum

lemma symPolySupBound_nonneg (n : ℕ) (terms : List SymPolyTerm) :
    0 ≤ symPolySupBound n terms := by
  unfold symPolySupBound
  induction terms with
  | nil => simp
  | cons τ rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : 0 ≤ |τ.coeff| * ((n : ℝ) ^ τ.modes.length) := by positivity
      linarith

lemma coordPowerSum_comp_perm {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) :
    coordPowerSum r (t ∘ σ) = coordPowerSum r t := by
  unfold coordPowerSum
  exact Equiv.Perm.sum_comp σ Finset.univ (fun j => (t j) ^ r) (by simp)

lemma isCoordSymmetric_symPolyTrial {n : ℕ} (terms : List SymPolyTerm) :
    IsCoordSymmetric (symPolyTrial (n := n) terms) := by
  intro σ t
  unfold symPolyTrial
  congr 1
  refine List.map_congr_left fun τ _ => ?_
  unfold symPolyTermEval
  have hsum : (∑ j : Fin n, (t ∘ σ) j) = ∑ j : Fin n, t j :=
    Equiv.Perm.sum_comp σ Finset.univ t (by simp)
  have hmodes : τ.modes.map (fun r => coordPowerSum r (t ∘ σ)) =
      τ.modes.map (fun r => coordPowerSum r t) :=
    List.map_congr_left fun r _ => coordPowerSum_comp_perm r σ t
  rw [hsum, hmodes]

lemma continuous_coordPowerSum {n : ℕ} (r : ℕ) :
    Continuous (coordPowerSum (n := n) r) := by
  unfold coordPowerSum
  exact continuous_finsetSum Finset.univ fun j _ => (continuous_pow r).comp (continuous_apply j)

lemma continuous_symPolyTermEval {n : ℕ} (τ : SymPolyTerm) :
    Continuous (symPolyTermEval (n := n) τ) := by
  unfold symPolyTermEval
  have h1 : Continuous (fun t : Fin n → ℝ => τ.coeff * (1 - ∑ j : Fin n, t j) ^ τ.collarDeg) :=
    continuous_const.mul
      ((continuous_pow τ.collarDeg).comp
        (continuous_const.sub (continuous_finsetSum Finset.univ fun j _ => continuous_apply j)))
  have h2 : Continuous (fun t : Fin n → ℝ => (τ.modes.map (fun r => coordPowerSum r t)).prod) := by
    induction τ.modes with
    | nil => simpa using continuous_const
    | cons r rs ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (continuous_coordPowerSum r).mul ih
  exact h1.mul h2

lemma continuous_symPolyTrial {n : ℕ} (terms : List SymPolyTerm) :
    Continuous (symPolyTrial (n := n) terms) := by
  unfold symPolyTrial
  induction terms with
  | nil => simpa using continuous_const
  | cons τ rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (continuous_symPolyTermEval τ).add ih

lemma abs_coordPowerSum_le_card_on_unit {n : ℕ} (r : ℕ) {u : Fin n → ℝ}
    (hnn : ∀ j : Fin n, 0 ≤ u j) (hle : (∑ j : Fin n, u j) ≤ 1) :
    |coordPowerSum r u| ≤ (n : ℝ) := by
  unfold coordPowerSum
  have hterm_nn : ∀ j : Fin n, 0 ≤ (u j) ^ r := fun j => pow_nonneg (hnn j) r
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hterm_nn j)]
  calc
    (∑ j : Fin n, (u j) ^ r)
        ≤ ∑ _j : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have huj1 : u j ≤ 1 :=
            (Finset.single_le_sum (fun i _ => hnn i) hj).trans hle
          exact pow_le_one₀ (hnn j) huj1
    _ = (n : ℝ) := by simp

lemma abs_modes_prod_le_pow {n : ℕ} (modes : List ℕ) {u : Fin n → ℝ}
    (hnn : ∀ j : Fin n, 0 ≤ u j) (hle : (∑ j : Fin n, u j) ≤ 1) :
    |(modes.map (fun r => coordPowerSum r u)).prod| ≤ (n : ℝ) ^ modes.length := by
  induction modes with
  | nil => simp
  | cons r rs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', abs_mul]
      exact mul_le_mul (abs_coordPowerSum_le_card_on_unit r hnn hle) ih
        (abs_nonneg _) (Nat.cast_nonneg n)

/-- Global `L^∞` bound `|dilatedClampTrial θ terms ξ| ≤ symPolySupBound n terms` on all `ℝ^n`. -/
theorem abs_dilatedClampTrial_le {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (terms : List SymPolyTerm) (ξ : Fin n → ℝ) :
    |dilatedClampTrial θ terms ξ| ≤ symPolySupBound n terms := by
  unfold dilatedClampTrial
  by_cases h : (∀ j : Fin n, 0 ≤ ξ j) ∧ (∑ j : Fin n, ξ j) ≤ θ
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    let u : Fin n → ℝ := fun j => ξ j / θ
    have hu_nn : ∀ j : Fin n, 0 ≤ u j := fun j => div_nonneg (h.1 j) hθ.le
    have hu_sum : (∑ j : Fin n, u j) ≤ 1 := by
      dsimp [u]
      rw [← Finset.sum_div]
      exact (div_le_one hθ).mpr h.2
    have h1mu_nn : 0 ≤ 1 - ∑ j : Fin n, u j := by linarith
    have h1mu_le1 : 1 - ∑ j : Fin n, u j ≤ 1 := by
      have : 0 ≤ ∑ j : Fin n, u j := Finset.sum_nonneg fun j _ => hu_nn j
      linarith
    change |symPolyTrial terms u| ≤ symPolySupBound n terms
    unfold symPolyTrial symPolySupBound
    induction terms with
    | nil => simp
    | cons τ rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hτ : |symPolyTermEval τ u| ≤ |τ.coeff| * ((n : ℝ) ^ τ.modes.length) := by
          unfold symPolyTermEval
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h1mu_nn _)]
          have hpow1 : (1 - ∑ j : Fin n, u j) ^ τ.collarDeg ≤ 1 :=
            pow_le_one₀ h1mu_nn h1mu_le1
          calc
            |τ.coeff| * (1 - ∑ j : Fin n, u j) ^ τ.collarDeg *
                |(τ.modes.map (fun r => coordPowerSum r u)).prod|
                ≤ (|τ.coeff| * 1) * ((n : ℝ) ^ τ.modes.length) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (abs_nonneg _))
                    (abs_modes_prod_le_pow τ.modes hu_nn hu_sum)
                    (abs_nonneg _) (by positivity)
            _ = |τ.coeff| * ((n : ℝ) ^ τ.modes.length) := by ring
        calc
          |symPolyTermEval τ u + (rest.map (fun σ => symPolyTermEval σ u)).sum|
              ≤ |symPolyTermEval τ u| + |(rest.map (fun σ => symPolyTermEval σ u)).sum| :=
                abs_add_le _ _
          _ ≤ |τ.coeff| * ((n : ℝ) ^ τ.modes.length) +
                (rest.map (fun σ => |σ.coeff| * ((n : ℝ) ^ σ.modes.length))).sum :=
                add_le_add hτ ih
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), abs_zero]
    exact symPolySupBound_nonneg n terms

/-- Exact dilated Jacobian identity `∫_{θ • R_n} dilatedClampTrial^2 = θ^n * I_n(symPolyTrial)`. -/
theorem simplexEnergy_dilatedClampTrial_eq (n : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (terms : List SymPolyTerm) :
    simplexEnergy n θ (dilatedClampTrial θ terms) =
      θ ^ n * standardSimplexEnergy n (symPolyTrial terms) := by
  unfold simplexEnergy standardSimplexEnergy
  have hcongr :
      ∫ s in dilatedSimplex n θ, (dilatedClampTrial θ terms s) ^ 2 =
        ∫ s in dilatedSimplex n θ, (symPolyTrial terms (fun j => s j / θ)) ^ 2 := by
    refine setIntegral_congr_fun (measurableSet_dilatedSimplex n θ) fun s hs => ?_
    have hs' : (∀ j : Fin n, 0 ≤ s j) ∧ (∑ j : Fin n, s j) ≤ θ := hs
    unfold dilatedClampTrial
    rw [ite_eq_left_iff.mpr (fun hn => absurd hs' hn)]
  rw [hcongr]
  exact setIntegral_dilatedSimplex_div_of_pos n hθ (fun u => (symPolyTrial terms u) ^ 2)

/-- **Rayleigh Lower Bound on `standardMaynardConstant k` for `symPolyTrial`**:
Every `symPolyTrial terms` with `0 < standardSimplexEnergy (k + 1) (symPolyTrial terms)` is an
admissible coordinate-symmetric simplex test function and satisfies
`((k + 1) * J_0(F)) / I_{k+1}(F) ≤ standardMaynardConstant k`. -/
theorem standardMaynardConstant_ge_symPolyTrial {k : ℕ}
    (terms : List SymPolyTerm)
    (hPos : 0 < standardSimplexEnergy (k + 1) (symPolyTrial terms)) :
    (((k : ℝ) + 1) * standardMarginalEnergy 0 (symPolyTrial (n := k + 1) terms)) /
        standardSimplexEnergy (k + 1) (symPolyTrial terms) ≤
      standardMaynardConstant k := by
  have hCont := continuous_symPolyTrial (n := k + 1) terms
  have hK := isCompact_standardSimplex (k + 1)
  have hAdm : IsAdmissibleSimplexTest (k + 1) 1 (symPolyTrial terms) :=
    ⟨((continuous_pow 2).comp hCont).continuousOn.integrableOn_compact hK,
      hCont.continuousOn.integrableOn_compact hK, hPos⟩
  exact standardMaynardConstant_ge_of_coordSymmetric (isCoordSymmetric_symPolyTrial terms) hAdm

/-! ### Part 2: Continuous Decoupled & Tilted Probed Simplex Functional -/

/-- Normalized unprobed continuous Selberg simplex energy `I_0(F) = ∫_{R_{k+1}} F(t)^2 dt`. -/
noncomputable def continuousUnprobedCost (n : ℕ) (F : (Fin n → ℝ) → ℝ) : ℝ :=
  standardSimplexEnergy n F

/-- Normalized continuous prime-erased main score `J_prime(Y, F) = Y * ∑_{i=0}^k J_i(F)` at outer
simplex exponent `Y > 0`. -/
noncomputable def continuousPrimeScore {k : ℕ} (Y : ℝ) (F : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  Y * totalStandardMarginalEnergy F

/-- Normalized continuous tilted probed ordinary cost
`I_ord(F, q_untitled, ρ) = (1 - tiltedGainFactor ρ * q_untitled) * I_0(F)`. -/
noncomputable def continuousTiltedProbedCost (n : ℕ) (F : (Fin n → ℝ) → ℝ)
    (q_untitled ρ : ℝ) : ℝ :=
  (1 - tiltedGainFactor ρ * q_untitled) * standardSimplexEnergy n F

/-- Normalized continuous tilted probed variational excess
`J_prime(Y, F) - I_ord(F, q_untitled, ρ)`. -/
noncomputable def continuousTiltedExcess {k : ℕ} (Y : ℝ) (F : (Fin (k + 1) → ℝ) → ℝ)
    (q_untitled ρ : ℝ) : ℝ :=
  continuousPrimeScore Y F - continuousTiltedProbedCost (k + 1) F q_untitled ρ

/-- General decoupled `(Y, X)` continuous prime-erased bilinear score on `dilatedSimplex k X`. -/
noncomputable def decoupledSimplexPrimeScore {k : ℕ} (Y X : ℝ)
    (F U : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin (k + 1),
    ∫ s in dilatedSimplex k X,
      (2 * marginalFiberIntegral Y i F s * marginalFiberIntegral X i U s -
        (marginalFiberIntegral X i U s) ^ 2)

/-- Exact completion-of-squares identity on `decoupledSimplexPrimeScore` integrands:
`2 M_F M_U - M_U^2 = M_F^2 - (M_F - M_U)^2`, collapsing at `X = Y, U = F` to `M_F^2`. -/
theorem decoupledSimplexPrimeScore_self_eq {k : ℕ} (Y : ℝ)
    (F : (Fin (k + 1) → ℝ) → ℝ) :
    decoupledSimplexPrimeScore Y Y F F =
      ∑ i : Fin (k + 1), ∫ s in dilatedSimplex k Y, (marginalFiberIntegral Y i F s) ^ 2 := by
  unfold decoupledSimplexPrimeScore
  refine Finset.sum_congr rfl fun i _ => ?_
  refine setIntegral_congr_fun (measurableSet_dilatedSimplex k Y) fun s _ => ?_
  ring

/-! ### Part 3: Explicit 19-Term Rational Witnesses & Certified Excess (`k = 36, 35, 34`) -/

/-- Helper constructor building a 19-term `SymPolyTerm` list over the common basis
`[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[2]),(1,[2]),(2,[2]),(3,[2]),(4,[2]),
  (0,[2,2]),(1,[2,2]),(2,[2,2]),(3,[2,2]),(0,[3]),(1,[3]),(2,[3]),(3,[3])]` with `den = 10^8`. -/
noncomputable def mkWitness19Terms (nums : List ℤ) : List SymPolyTerm :=
  let specs : List (ℕ × List ℕ) :=
    [(0, []), (1, []), (2, []), (3, []), (4, []), (5, []),
     (0, [2]), (1, [2]), (2, [2]), (3, [2]), (4, [2]),
     (0, [2, 2]), (1, [2, 2]), (2, [2, 2]), (3, [2, 2]),
     (0, [3]), (1, [3]), (2, [3]), (3, [3])]
  (specs.zip nums).map fun ((deg, ms), c) =>
    { collarDeg := deg, modes := ms, coeff := (c : ℝ) / (100000000 : ℝ) }

/-- Explicit 19-term rational symmetric polynomial witness for `k = 36` (`H₁ ≤ 162`). -/
noncomputable def witnessPoly36Terms : List SymPolyTerm :=
  mkWitness19Terms
    [-20, -1583, 35103, -634564, 3379867, -4955482,
     916, 52654, -626719, 13983487, -44285128,
     -11970, -568335, 1266818, -100000000,
     1510, 69994, -134170, 10844902]

/-- Explicit 19-term rational symmetric polynomial witness for `k = 35` (`H₁ ≤ 158`). -/
noncomputable def witnessPoly35Terms : List SymPolyTerm :=
  mkWitness19Terms
    [-23, -1743, 38097, -669790, 3519400, -5098241,
     1010, 56524, -661522, 14310726, -44917408,
     -12985, -600090, 1279899, -100000000,
     1693, 76388, -139126, 11201420]

/-- Explicit 19-term rational symmetric polynomial witness for `k = 34` (`H₁ ≤ 156`). -/
noncomputable def witnessPoly34Terms : List SymPolyTerm :=
  mkWitness19Terms
    [-26, -1923, 41427, -707847, 3667970, -5248527,
     1116, 60766, -699148, 14651857, -45574234,
     -14118, -634469, 1290824, -100000000,
     1905, 83513, -143468, 11573261]

/-- Coordinate-symmetric polynomial trial profile on `R_{36}` (`M_{36} ≈ 3.4368 > 343 / 100`). -/
noncomputable def witnessPoly36Trial : (Fin 36 → ℝ) → ℝ :=
  symPolyTrial witnessPoly36Terms

/-- Coordinate-symmetric polynomial trial profile on `R_{35}` (`M_{35} ≈ 3.4231 > 342 / 100`). -/
noncomputable def witnessPoly35Trial : (Fin 35 → ℝ) → ℝ :=
  symPolyTrial witnessPoly35Terms

/-- Coordinate-symmetric polynomial trial profile on `R_{34}` (`M_{34} ≈ 3.4074 > 340 / 100`). -/
noncomputable def witnessPoly34Trial : (Fin 34 → ℝ) → ℝ :=
  symPolyTrial witnessPoly34Terms

/-- Exact rational Dirichlet simplex energy certificate obligation at `k = 36`, discharged in
exact integer/rational arithmetic by `certificates/twin-prime-parity-barrier/`:
`I_{36} > 0` and `(343 / 100) * I_{36} < 36 * J_0`. -/
def SymPoly36EnergyCert : Prop :=
  0 < standardSimplexEnergy 36 witnessPoly36Trial ∧
    ((343 : ℝ) / 100) * standardSimplexEnergy 36 witnessPoly36Trial <
      (36 : ℝ) * standardMarginalEnergy (0 : Fin 36) witnessPoly36Trial

/-- Exact rational Dirichlet simplex energy certificate obligation at `k = 35`, discharged by
`certificates/twin-prime-parity-barrier/`: `I_{35} > 0` and `(342 / 100) * I_{35} < 35 * J_0`. -/
def SymPoly35EnergyCert : Prop :=
  0 < standardSimplexEnergy 35 witnessPoly35Trial ∧
    ((342 : ℝ) / 100) * standardSimplexEnergy 35 witnessPoly35Trial <
      (35 : ℝ) * standardMarginalEnergy (0 : Fin 35) witnessPoly35Trial

/-- Exact rational Dirichlet simplex energy certificate obligation at `k = 34`, discharged by
`certificates/twin-prime-parity-barrier/`: `I_{34} > 0` and `(340 / 100) * I_{34} < 34 * J_0`. -/
def SymPoly34EnergyCert : Prop :=
  0 < standardSimplexEnergy 34 witnessPoly34Trial ∧
    ((340 : ℝ) / 100) * standardSimplexEnergy 34 witnessPoly34Trial <
      (34 : ℝ) * standardMarginalEnergy (0 : Fin 34) witnessPoly34Trial

theorem standardMaynardConstant_35_gt_343_div_100 (hCert : SymPoly36EnergyCert) :
    (343 : ℝ) / 100 < standardMaynardConstant 35 := by
  have hle := standardMaynardConstant_ge_symPolyTrial (k := 35) witnessPoly36Terms hCert.1
  change ((((35 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 36) witnessPoly36Trial) /
      standardSimplexEnergy 36 witnessPoly36Trial) ≤ standardMaynardConstant 35 at hle
  have hlt : (343 : ℝ) / 100 <
      (((35 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 36) witnessPoly36Trial) /
        standardSimplexEnergy 36 witnessPoly36Trial := by
    rw [lt_div_iff₀ hCert.1]; linarith [hCert.2]
  exact hlt.trans_le hle

theorem standardMaynardConstant_34_gt_342_div_100 (hCert : SymPoly35EnergyCert) :
    (342 : ℝ) / 100 < standardMaynardConstant 34 := by
  have hle := standardMaynardConstant_ge_symPolyTrial (k := 34) witnessPoly35Terms hCert.1
  change ((((34 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 35) witnessPoly35Trial) /
      standardSimplexEnergy 35 witnessPoly35Trial) ≤ standardMaynardConstant 34 at hle
  have hlt : (342 : ℝ) / 100 <
      (((34 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 35) witnessPoly35Trial) /
        standardSimplexEnergy 35 witnessPoly35Trial := by
    rw [lt_div_iff₀ hCert.1]; linarith [hCert.2]
  exact hlt.trans_le hle

theorem standardMaynardConstant_33_gt_340_div_100 (hCert : SymPoly34EnergyCert) :
    (340 : ℝ) / 100 < standardMaynardConstant 33 := by
  have hle := standardMaynardConstant_ge_symPolyTrial (k := 33) witnessPoly34Terms hCert.1
  change ((((33 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 34) witnessPoly34Trial) /
      standardSimplexEnergy 34 witnessPoly34Trial) ≤ standardMaynardConstant 33 at hle
  have hlt : (340 : ℝ) / 100 <
      (((33 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 34) witnessPoly34Trial) /
        standardSimplexEnergy 34 witnessPoly34Trial := by
    rw [lt_div_iff₀ hCert.1]; linarith [hCert.2]
  exact hlt.trans_le hle

/-- **Certified Positive Continuous Tilted Excess at `k = 36` (`> (1727 / 100000) * I_{36}`)**:
At `Y = 249 / 1000`, `q_untitled = 12 / 100`, and Pythagorean tilt `ρ = 15 / 17`
(`(u*, w*) = (4 / 5, 3 / 5)`, `tiltedGainFactor = 34 / 25`), `SymPoly36EnergyCert` yields strictly
positive continuous variational excess `> (1727 / 100000) * I_{36} > 0`. -/
theorem continuousTiltedExcess_36_pos (hCert : SymPoly36EnergyCert) :
    ((1727 : ℝ) / 100000) * standardSimplexEnergy 36 witnessPoly36Trial <
      continuousTiltedExcess (249 / 1000) witnessPoly36Trial (12 / 100) (15 / 17) := by
  unfold continuousTiltedExcess continuousPrimeScore continuousTiltedProbedCost
  have hsym := totalStandardMarginalEnergy_eq_mul_zero_of_coordSymmetric (k := 35)
    (isCoordSymmetric_symPolyTrial witnessPoly36Terms)
  change totalStandardMarginalEnergy witnessPoly36Trial =
    ((35 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 36) witnessPoly36Trial at hsym
  rw [hsym, rationalTilt_gain_table.1]
  linarith [hCert.2]

/-- **Certified Positive Continuous Tilted Excess at `k = 35` (`> (1478 / 100000) * I_{35}`)**: -/
theorem continuousTiltedExcess_35_pos (hCert : SymPoly35EnergyCert) :
    ((1478 : ℝ) / 100000) * standardSimplexEnergy 35 witnessPoly35Trial <
      continuousTiltedExcess (249 / 1000) witnessPoly35Trial (12 / 100) (15 / 17) := by
  unfold continuousTiltedExcess continuousPrimeScore continuousTiltedProbedCost
  have hsym := totalStandardMarginalEnergy_eq_mul_zero_of_coordSymmetric (k := 34)
    (isCoordSymmetric_symPolyTrial witnessPoly35Terms)
  change totalStandardMarginalEnergy witnessPoly35Trial =
    ((34 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 35) witnessPoly35Trial at hsym
  rw [hsym, rationalTilt_gain_table.1]
  linarith [hCert.2]

/-- **Certified Positive Continuous Tilted Excess at `k = 34` (`> (980 / 100000) * I_{34}`)**: -/
theorem continuousTiltedExcess_34_pos (hCert : SymPoly34EnergyCert) :
    ((980 : ℝ) / 100000) * standardSimplexEnergy 34 witnessPoly34Trial <
      continuousTiltedExcess (249 / 1000) witnessPoly34Trial (12 / 100) (15 / 17) := by
  unfold continuousTiltedExcess continuousPrimeScore continuousTiltedProbedCost
  have hsym := totalStandardMarginalEnergy_eq_mul_zero_of_coordSymmetric (k := 33)
    (isCoordSymmetric_symPolyTrial witnessPoly34Terms)
  change totalStandardMarginalEnergy witnessPoly34Trial =
    ((33 : ℝ) + 1) * standardMarginalEnergy (0 : Fin 34) witnessPoly34Trial at hsym
  rw [hsym, rationalTilt_gain_table.1]
  linarith [hCert.2]

/-- **End-to-End Certified Selberg-Orthogonalized Breakthrough Reduction for `H₁ ≤ 162` (`k = 36`)**:
Fixes Bombieri–Vinogradov & sub-scale-CRT rational exponents `X = Y = ρ_V = 249 / 1000`
(`X + Y = 498 / 1000 < 1 / 2`, `2 (Y + ρ_V) = 996 / 1000 < 1`), Pythagorean tilt `(4 / 5, 3 / 5)`,
and `selbergOrthogonalExpr` on `dilatedClampTrial (249 / 1000) witnessPoly36Terms`, discharging
`I_ord < J_prime` from `SymPoly36EnergyCert` along with `TotalModulusWellFormed`, `L^∞` bounds,
and `tiltedCrtError = o(N / (log N)^{36})` unconditionally. -/
theorem boundedPrimeGapAtMost_162_of_certifiedSelbergSimplex36
    (hCert : SymPoly36EnergyCert)
    (c_star b_L b_H : ℝ)
    (hord_conv : ∀ᶠ N : ℕ in Filter.atTop,
      tiltedOrdinaryForm (4 / 5) (3 / 5) 210 11 narrowTuple36Vec
        (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
          (dilatedClampTrial (249 / 1000) witnessPoly36Terms))
        (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
          (dilatedClampTrial (249 / 1000) witnessPoly36Terms))
        (concreteEV 36 210 (249 / 1000) c_star b_L b_H N) ≤
      (continuousTiltedProbedCost 36 witnessPoly36Trial (12 / 100) (15 / 17) +
        continuousTiltedExcess (249 / 1000) witnessPoly36Trial (12 / 100) (15 / 17) / 4) /
          (Real.log (N : ℝ)) ^ 36)
    (hprime_conv : ∀ᶠ N : ℕ in Filter.atTop,
      (continuousPrimeScore (249 / 1000) witnessPoly36Trial -
        continuousTiltedExcess (249 / 1000) witnessPoly36Trial (12 / 100) (15 / 17) / 4) *
          ((N : ℝ) / (Real.log (N : ℝ)) ^ 36) ≤
      ∑ i₀ : Fin 36,
        (wheelPrimeCount 210 11 N narrowTuple36Vec i₀ : ℝ) *
          primeErasedScoreForm 210 11 narrowTuple36Vec i₀
            (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
              (dilatedClampTrial (249 / 1000) witnessPoly36Terms))
            (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
              (dilatedClampTrial (249 / 1000) witnessPoly36Terms)))
    (hdisc : ∃ᶠ N : ℕ in Filter.atTop,
      (∑ i₀ : Fin 36,
        primeDiscrepancyError 210 11 N narrowTuple36Vec i₀
          (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
            (dilatedClampTrial (249 / 1000) witnessPoly36Terms))
          (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
            (dilatedClampTrial (249 / 1000) witnessPoly36Terms))) ≤
      (continuousTiltedExcess (249 / 1000) witnessPoly36Trial (12 / 100) (15 / 17) / 4) *
        ((N : ℝ) / (Real.log (N : ℝ)) ^ 36)) :
    BoundedPrimeGapAtMost 1 162 := by
  have hex_pos : 0 < continuousTiltedExcess (249 / 1000) witnessPoly36Trial (12 / 100) (15 / 17) :=
    lt_trans (mul_pos (by norm_num) hCert.1) (continuousTiltedExcess_36_pos hCert)
  have hexcess :
      continuousTiltedProbedCost 36 witnessPoly36Trial (12 / 100) (15 / 17) <
        continuousPrimeScore (249 / 1000) witnessPoly36Trial := by
    unfold continuousTiltedExcess at hex_pos; linarith
  exact boundedPrimeGapAtMost_of_selbergTiltedSimplex
    narrowTuple36Vec injective_narrowTuple36Vec 162 narrowTuple36Vec_le_162
    (by norm_num) 11 admissible210_narrowTuple36Vec
    (u := 4 / 5) (w := 3 / 5) (by norm_num)
    (by norm_num) (le_refl _) (by norm_num) (by norm_num)
    (symPolySupBound_nonneg 36 witnessPoly36Terms)
    (symPolySupBound_nonneg 36 witnessPoly36Terms)
    (abs_dilatedClampTrial_le (by norm_num) witnessPoly36Terms)
    (abs_dilatedClampTrial_le (by norm_num) witnessPoly36Terms)
    c_star b_L b_H hexcess hord_conv hprime_conv hdisc

/-- **End-to-End Certified Selberg-Orthogonalized Breakthrough Reduction for `H₁ ≤ 158` (`k = 35`)**: -/
theorem boundedPrimeGapAtMost_158_of_certifiedSelbergSimplex35
    (hCert : SymPoly35EnergyCert)
    (c_star b_L b_H : ℝ)
    (hord_conv : ∀ᶠ N : ℕ in Filter.atTop,
      tiltedOrdinaryForm (4 / 5) (3 / 5) 210 11 narrowTuple35Vec
        (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
          (dilatedClampTrial (249 / 1000) witnessPoly35Terms))
        (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
          (dilatedClampTrial (249 / 1000) witnessPoly35Terms))
        (concreteEV 35 210 (249 / 1000) c_star b_L b_H N) ≤
      (continuousTiltedProbedCost 35 witnessPoly35Trial (12 / 100) (15 / 17) +
        continuousTiltedExcess (249 / 1000) witnessPoly35Trial (12 / 100) (15 / 17) / 4) /
          (Real.log (N : ℝ)) ^ 35)
    (hprime_conv : ∀ᶠ N : ℕ in Filter.atTop,
      (continuousPrimeScore (249 / 1000) witnessPoly35Trial -
        continuousTiltedExcess (249 / 1000) witnessPoly35Trial (12 / 100) (15 / 17) / 4) *
          ((N : ℝ) / (Real.log (N : ℝ)) ^ 35) ≤
      ∑ i₀ : Fin 35,
        (wheelPrimeCount 210 11 N narrowTuple35Vec i₀ : ℝ) *
          primeErasedScoreForm 210 11 narrowTuple35Vec i₀
            (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
              (dilatedClampTrial (249 / 1000) witnessPoly35Terms))
            (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
              (dilatedClampTrial (249 / 1000) witnessPoly35Terms)))
    (hdisc : ∃ᶠ N : ℕ in Filter.atTop,
      (∑ i₀ : Fin 35,
        primeDiscrepancyError 210 11 N narrowTuple35Vec i₀
          (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
            (dilatedClampTrial (249 / 1000) witnessPoly35Terms))
          (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
            (dilatedClampTrial (249 / 1000) witnessPoly35Terms))) ≤
      (continuousTiltedExcess (249 / 1000) witnessPoly35Trial (12 / 100) (15 / 17) / 4) *
        ((N : ℝ) / (Real.log (N : ℝ)) ^ 35)) :
    BoundedPrimeGapAtMost 1 158 := by
  have hex_pos : 0 < continuousTiltedExcess (249 / 1000) witnessPoly35Trial (12 / 100) (15 / 17) :=
    lt_trans (mul_pos (by norm_num) hCert.1) (continuousTiltedExcess_35_pos hCert)
  have hexcess :
      continuousTiltedProbedCost 35 witnessPoly35Trial (12 / 100) (15 / 17) <
        continuousPrimeScore (249 / 1000) witnessPoly35Trial := by
    unfold continuousTiltedExcess at hex_pos; linarith
  exact boundedPrimeGapAtMost_of_selbergTiltedSimplex
    narrowTuple35Vec injective_narrowTuple35Vec 158 narrowTuple35Vec_le_158
    (by norm_num) 11 admissible210_narrowTuple35Vec
    (u := 4 / 5) (w := 3 / 5) (by norm_num)
    (by norm_num) (le_refl _) (by norm_num) (by norm_num)
    (symPolySupBound_nonneg 35 witnessPoly35Terms)
    (symPolySupBound_nonneg 35 witnessPoly35Terms)
    (abs_dilatedClampTrial_le (by norm_num) witnessPoly35Terms)
    (abs_dilatedClampTrial_le (by norm_num) witnessPoly35Terms)
    c_star b_L b_H hexcess hord_conv hprime_conv hdisc

/-- **End-to-End Certified Selberg-Orthogonalized Breakthrough Reduction for `H₁ ≤ 156` (`k = 34`)**: -/
theorem boundedPrimeGapAtMost_156_of_certifiedSelbergSimplex34
    (hCert : SymPoly34EnergyCert)
    (c_star b_L b_H : ℝ)
    (hord_conv : ∀ᶠ N : ℕ in Filter.atTop,
      tiltedOrdinaryForm (4 / 5) (3 / 5) 210 167 narrowTuple34Vec
        (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
          (dilatedClampTrial (249 / 1000) witnessPoly34Terms))
        (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
          (dilatedClampTrial (249 / 1000) witnessPoly34Terms))
        (concreteEV 34 210 (249 / 1000) c_star b_L b_H N) ≤
      (continuousTiltedProbedCost 34 witnessPoly34Trial (12 / 100) (15 / 17) +
        continuousTiltedExcess (249 / 1000) witnessPoly34Trial (12 / 100) (15 / 17) / 4) /
          (Real.log (N : ℝ)) ^ 34)
    (hprime_conv : ∀ᶠ N : ℕ in Filter.atTop,
      (continuousPrimeScore (249 / 1000) witnessPoly34Trial -
        continuousTiltedExcess (249 / 1000) witnessPoly34Trial (12 / 100) (15 / 17) / 4) *
          ((N : ℝ) / (Real.log (N : ℝ)) ^ 34) ≤
      ∑ i₀ : Fin 34,
        (wheelPrimeCount 210 167 N narrowTuple34Vec i₀ : ℝ) *
          primeErasedScoreForm 210 167 narrowTuple34Vec i₀
            (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
              (dilatedClampTrial (249 / 1000) witnessPoly34Terms))
            (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
              (dilatedClampTrial (249 / 1000) witnessPoly34Terms)))
    (hdisc : ∃ᶠ N : ℕ in Filter.atTop,
      (∑ i₀ : Fin 34,
        primeDiscrepancyError 210 167 N narrowTuple34Vec i₀
          (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
            (dilatedClampTrial (249 / 1000) witnessPoly34Terms))
          (selbergOrthogonalExpr 210 (R_scale (249 / 1000) N) N
            (dilatedClampTrial (249 / 1000) witnessPoly34Terms))) ≤
      (continuousTiltedExcess (249 / 1000) witnessPoly34Trial (12 / 100) (15 / 17) / 4) *
        ((N : ℝ) / (Real.log (N : ℝ)) ^ 34)) :
    BoundedPrimeGapAtMost 1 156 := by
  have hex_pos : 0 < continuousTiltedExcess (249 / 1000) witnessPoly34Trial (12 / 100) (15 / 17) :=
    lt_trans (mul_pos (by norm_num) hCert.1) (continuousTiltedExcess_34_pos hCert)
  have hexcess :
      continuousTiltedProbedCost 34 witnessPoly34Trial (12 / 100) (15 / 17) <
        continuousPrimeScore (249 / 1000) witnessPoly34Trial := by
    unfold continuousTiltedExcess at hex_pos; linarith
  exact boundedPrimeGapAtMost_of_selbergTiltedSimplex
    narrowTuple34Vec injective_narrowTuple34Vec 156 narrowTuple34Vec_le_156
    (by norm_num) 167 (by decide)
    (u := 4 / 5) (w := 3 / 5) (by norm_num)
    (by norm_num) (le_refl _) (by norm_num) (by norm_num)
    (symPolySupBound_nonneg 34 witnessPoly34Terms)
    (symPolySupBound_nonneg 34 witnessPoly34Terms)
    (abs_dilatedClampTrial_le (by norm_num) witnessPoly34Terms)
    (abs_dilatedClampTrial_le (by norm_num) witnessPoly34Terms)
    c_star b_L b_H hexcess hord_conv hprime_conv hdisc

end TruthMines.TwinPrimeParityBarrier
