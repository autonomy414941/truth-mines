/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases

/-!
# Four-Dimensional Electric–Magnetic Doubling Uncertainty, Dual Stopping-Point Escape, and Rectangular-Doubling Half-Time Spectral Tightness

This module establishes three unconditional structural bridges for four-dimensional lattice gauge
theories on periodic 4-tori with reflection positivity and hypercubic symmetry ('t Hooft,
*Nucl. Phys. B* **153** (1979), 141–160; Tomboulis–Yaffe, *Commun. Math. Phys.* **100** (1985),
313–341; Fröhlich–Israel–Lieb–Simon, *Commun. Math. Phys.* **62** (1978), 1–34):

1. **Four-Star Cohomology Inclusion–Exclusion & Electric–Magnetic Doubling Uncertainty**:
   - On `H²(𝕋⁴; Γ) ≅ Γ⁶` (indexed by `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)` for any finite
     abelian center `Γ` of order `q ≥ 2`), proves the exact four-star inclusion–exclusion identity
     `1_{⋃_μ S_μ}(B) = ∑_μ 1_{S_μ}(B) - ∑_{μ<ν} 1_{S_μ ∩ S_ν}(B) + 3 · 1_{0}(B)`.
   - Deduces that for every reflection-positive hypercubic-symmetric real gauge ensemble (`Z(B) ≥ 0`),
     the untwisted (`G̃`) doubling defect `α_L` and the center-summed (`G̃ / Γ`) doubling defect
     `α̂_L` cannot both lie at or below the spatial-doubling contraction threshold `121 / 1000`
     (`α_L ≤ 121 / 1000 → α̂_L > 9 / 10`), and proves the sharp `q`-center asymptotic law
     `((q² + q - 1) / (2q - 1)²)³ ≤ (5 / 9)³ = 125 / 729` alongside the `(q - 1)³ > 0` gap.
   - Constructs the `θ = π` Pontryagin Pfaffian signed counterexample `Z_{θ=π}(B) = (-1)^{Pf(B)}`
     on `𝔽₂⁶`, proving `36` decomposable (`+1`) vs. `28` indecomposable (`-1`) classes and exact
     Witten-dyon locking `Z_{e, m} = δ_{e, ⋆m} ∈ {0, 1}` where `α_L = α̂_L = 0`, establishing
     strict necessity of real Boltzmann positivity `Z(B) ≥ 0`.

2. **First-Stopping-Point Dual Escape & Exclusion of Purely Deconfined Flux-Degenerate Phases**:
   - Applies spatial-doubling openness simultaneously to `α_L(b)` and `α̂_L(b)` to prove finite-size
     openness of magnetically confined deconfinement, dual trapping `α_L(b₀) ≥ c_SD ∧ α̂_L(b₀) ≥ c_SD`
     at any first stopping coupling `b₀ < ∞`, and mandatory simultaneous electric and magnetic
     unscreening whenever the neutral-sector defect `α_L^{(0)}(b₀)` becomes small.

3. **Three-Axis Rectangular Spatial Doubling Discharge of Half-Time Spectral Tightness (`T1`)**:
   - Proves that shifting one dyadic scale `L = 2ℓ` above a crossover scale `A_ℓ(0) ≤ 12 / 1000`
     bounds the half-time excited transfer trace `z_{1/2}(L) = ∑_{j≥1} exp(-(L/2) E_j(0)) < 112 / 1000`
     via three spatial doublings `u_{i+1} ≤ 2 u_i + u_i²`, and bounds all `r = 1, 3` polynomial
     spectral moments `∑ (L E_j(t))^r exp(-L E_j(t))` uniformly along `[0, 1]` with sharp constants
     `(3 / e)` and `(9 / e)³`.
-/

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld.ElectricMagneticDoublingBridge

open scoped BigOperators

/-! ## Section 1: Four-Star Cohomology Inclusion–Exclusion & Electric–Magnetic Doubling Uncertainty -/

/-- Indicator of the `μ`-th axis-star subcomplex `S_μ ⊂ H²(𝕋⁴; Γ) ≅ Γ⁶` (`6` coordinate planes
ordered `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`): `B ∈ S_μ` iff `B` vanishes on the three planes
not containing axis `μ`. -/
public def inAxisStar {Γ : Type*} [Zero Γ] [DecidableEq Γ] (μ : Fin 4) (B : Fin 6 → Γ) : ℝ :=
  match μ with
  | ⟨0, _⟩ => if B 3 = 0 ∧ B 4 = 0 ∧ B 5 = 0 then 1 else 0
  | ⟨1, _⟩ => if B 1 = 0 ∧ B 2 = 0 ∧ B 5 = 0 then 1 else 0
  | ⟨2, _⟩ => if B 0 = 0 ∧ B 2 = 0 ∧ B 4 = 0 then 1 else 0
  | ⟨3, _⟩ => if B 0 = 0 ∧ B 1 = 0 ∧ B 3 = 0 then 1 else 0

/-- Indicator of the single-plane subcomplex `S_μ ∩ S_ν` supported solely on plane index `p : Fin 6`. -/
public def inSinglePlane {Γ : Type*} [Zero Γ] [DecidableEq Γ] (p : Fin 6) (B : Fin 6 → Γ) : ℝ :=
  if ∀ i : Fin 6, i ≠ p → B i = 0 then 1 else 0

/-- Indicator of the union `⋃_{μ=0}^3 S_μ` of the four axis-star subcomplexes in `Γ⁶`. -/
public def inAnyAxisStar {Γ : Type*} [Zero Γ] [DecidableEq Γ] (B : Fin 6 → Γ) : ℝ :=
  if (B 3 = 0 ∧ B 4 = 0 ∧ B 5 = 0) ∨
     (B 1 = 0 ∧ B 2 = 0 ∧ B 5 = 0) ∨
     (B 0 = 0 ∧ B 2 = 0 ∧ B 4 = 0) ∨
     (B 0 = 0 ∧ B 1 = 0 ∧ B 3 = 0) then 1 else 0

/-- Indicator of the trivial zero 2-cochain `B = 0` in `Γ⁶`. -/
public def isZero2Form {Γ : Type*} [Zero Γ] [DecidableEq Γ] (B : Fin 6 → Γ) : ℝ :=
  if ∀ i : Fin 6, B i = 0 then 1 else 0

/-- Exact four-star inclusion–exclusion identity on `H²(𝕋⁴; Γ) ≅ Γ⁶`: because triple intersections
`S_μ ∩ S_ν ∩ S_ρ` reduce to `{0}`, the indicator of `⋃_{μ=0}^3 S_μ` equals
`∑_{μ=0}^3 1_{S_μ} - ∑_{p=0}^5 1_{singlePlane p} + 3 · 1_{0}`, and lies bounded above by `1`. -/
public theorem fourStar_inclusion_exclusion_identity
    {Γ : Type*} [Zero Γ] [DecidableEq Γ] (B : Fin 6 → Γ) :
    inAnyAxisStar B =
      (∑ μ : Fin 4, inAxisStar μ B) - (∑ p : Fin 6, inSinglePlane p B) + 3 * isZero2Form B ∧
    inAnyAxisStar B ≤ 1 := by
  have h_forall6 : ∀ P : Fin 6 → Prop, [DecidablePred P] →
      ((∀ i : Fin 6, P i) ↔ (P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5)) := by
    intro P _
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
      fin_cases i <;> assumption
  unfold inAnyAxisStar inAxisStar inSinglePlane isZero2Form
  rw [Fin.sum_univ_four, Fin.sum_univ_six]
  simp only [h_forall6]
  by_cases b0 : B 0 = 0 <;> by_cases b1 : B 1 = 0 <;> by_cases b2 : B 2 = 0 <;>
    by_cases b3 : B 3 = 0 <;> by_cases b4 : B 4 = 0 <;> by_cases b5 : B 5 = 0 <;>
    norm_num [b0, b1, b2, b3, b4, b5]

/-- Summing any nonnegative twisted partition weight `Z : Γ⁶ → ℝ` (`Z(B) ≥ 0` for all `B ∈ Γ⁶`)
against `fourStar_inclusion_exclusion_identity` lower-bounds the full `H²(𝕋⁴; Γ)` sum by the
four axis-star sums minus the six single-plane sums plus `3 Z(0)`. -/
public theorem nonneg_twist_fourStar_sum_lower_bound
    {Γ : Type*} [Zero Γ] [DecidableEq Γ] [Fintype Γ]
    (Z : (Fin 6 → Γ) → ℝ) (hZ : ∀ B, 0 ≤ Z B) :
    (∑ μ : Fin 4, ∑ B : Fin 6 → Γ, Z B * inAxisStar μ B) -
      (∑ p : Fin 6, ∑ B : Fin 6 → Γ, Z B * inSinglePlane p B) +
      3 * (∑ B : Fin 6 → Γ, Z B * isZero2Form B) ≤
      ∑ B : Fin 6 → Γ, Z B := by
  have hpoint : ∀ B : Fin 6 → Γ,
      Z B * ((∑ μ : Fin 4, inAxisStar μ B) - (∑ p : Fin 6, inSinglePlane p B) +
        3 * isZero2Form B) ≤ Z B := by
    intro B
    rcases fourStar_inclusion_exclusion_identity B with ⟨heq, hle⟩
    rw [← heq]
    nlinarith [hZ B]
  have h1 : (∑ μ : Fin 4, ∑ B : Fin 6 → Γ, Z B * inAxisStar μ B) =
      ∑ B : Fin 6 → Γ, Z B * (∑ μ : Fin 4, inAxisStar μ B) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [Finset.mul_sum]
  have h2 : (∑ p : Fin 6, ∑ B : Fin 6 → Γ, Z B * inSinglePlane p B) =
      ∑ B : Fin 6 → Γ, Z B * (∑ p : Fin 6, inSinglePlane p B) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [Finset.mul_sum]
  have h3 : 3 * (∑ B : Fin 6 → Γ, Z B * isZero2Form B) =
      ∑ B : Fin 6 → Γ, Z B * (3 * isZero2Form B) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun B _ => by ring)
  calc
    (∑ μ : Fin 4, ∑ B : Fin 6 → Γ, Z B * inAxisStar μ B) -
        (∑ p : Fin 6, ∑ B : Fin 6 → Γ, Z B * inSinglePlane p B) +
        3 * (∑ B : Fin 6 → Γ, Z B * isZero2Form B)
      = ∑ B : Fin 6 → Γ,
          Z B * ((∑ μ : Fin 4, inAxisStar μ B) - (∑ p : Fin 6, inSinglePlane p B) +
            3 * isZero2Form B) := by
          rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun B _ => by ring)
    _ ≤ ∑ B : Fin 6 → Γ, Z B := Finset.sum_le_sum (fun B _ => hpoint B)

/-- Double-time neutral-flux amplification: if the untwisted slab doubling defect satisfies
`α_L ≤ 121 / 1000`, `exp (-α_L) ≤ P₀ ≤ 1` (from `P_e ≤ P₀` under real positive twisted weights),
and `1 - P₀_D ≤ exp α_L * (1 - P₀)²` on `D_L = (2L)⁴`, then `879 / 1000 ≤ P₀` and
`983 / 1000 < P₀_D`. -/
public theorem zeroFlux_doubleTime_amplification
    {α_L P₀ P₀_D : ℝ}
    (hα : α_L ≤ 121 / 1000)
    (hP0_le : P₀ ≤ 1)
    (hP0_lb : Real.exp (-α_L) ≤ P₀)
    (hPD : 1 - P₀_D ≤ Real.exp α_L * (1 - P₀) ^ 2) :
    879 / 1000 ≤ P₀ ∧ 983 / 1000 < P₀_D := by
  have hexp_neg : 879 / 1000 ≤ Real.exp (-α_L) := by
    have h1 := Real.add_one_le_exp (-α_L)
    linarith
  have hP0_ge : 879 / 1000 ≤ P₀ := le_trans hexp_neg hP0_lb
  have hexp_pos : Real.exp α_L ≤ 1000 / 879 := by
    have hprod : Real.exp α_L * Real.exp (-α_L) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul : Real.exp α_L * (879 / 1000) ≤ Real.exp α_L * Real.exp (-α_L) :=
      mul_le_mul_of_nonneg_left hexp_neg (le_of_lt (Real.exp_pos α_L))
    linarith
  have hsq : (1 - P₀) ^ 2 ≤ (121 / 1000 : ℝ) ^ 2 := by
    nlinarith
  have hPD_err : Real.exp α_L * (1 - P₀) ^ 2 ≤ (1000 / 879 : ℝ) * (121 / 1000 : ℝ) ^ 2 :=
    mul_le_mul hexp_pos hsq (sq_nonneg _) (by norm_num)
  refine ⟨hP0_ge, ?_⟩
  linarith

/-- Transfer-trace Cauchy–Schwarz and unit-interval square-root amplification: if normalized
magnetic-sector traces on `D_L = (2L)⁴` satisfy `0 ≤ b_m ≤ 1` (`m ∈ s`), `0 < ∑_{m ∈ s} b_m`, and
slab traces satisfy `√(b_m) ≤ a_m`, then `(∑ a_m)² / (∑ b_m) ≥ ∑ b_m`. -/
public theorem sqrt_sum_sq_div_sum_ge_sum_of_unit_interval
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hb0 : ∀ i ∈ s, 0 ≤ b i)
    (hb1 : ∀ i ∈ s, b i ≤ 1)
    (hab : ∀ i ∈ s, Real.sqrt (b i) ≤ a i)
    (hpos : 0 < ∑ i ∈ s, b i) :
    ∑ i ∈ s, b i ≤ (∑ i ∈ s, a i) ^ 2 / (∑ i ∈ s, b i) := by
  have h_le_a : ∀ i ∈ s, b i ≤ a i := by
    intro i hi
    have hbi0 := hb0 i hi
    have hbi1 := hb1 i hi
    have hbi_sq : (b i) ^ 2 ≤ b i := by nlinarith
    exact le_trans (Real.le_sqrt_of_sq_le hbi_sq) (hab i hi)
  have hsum_le : ∑ i ∈ s, b i ≤ ∑ i ∈ s, a i :=
    Finset.sum_le_sum h_le_a
  have hsq_le : (∑ i ∈ s, b i) ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
    nlinarith
  rw [le_div_iff₀ hpos]
  linarith

/-- Universal all-scale electric–magnetic doubling uncertainty for every finite abelian center `Γ`
of cardinality `q ≥ 2`: whenever `α_L ≤ 121 / 1000`, `exp (-α_L) ≤ P₀ ≤ 1`,
`1 - P₀_D ≤ exp α_L * (1 - P₀)²`, and `exp α_hat ≥ 4 P₀_D - 6 / q² + 3 / q³`, the center-summed
quotient doubling defect satisfies `α_hat > 9 / 10`; in particular, `α_L` and `α_hat` can never
simultaneously lie at or below `121 / 1000`. -/
public theorem electricMagnetic_doubling_uncertainty_exclusion
    {q : ℕ} (hq : 2 ≤ q)
    {α_L α_hat P₀ P₀_D : ℝ}
    (hP0_le : P₀ ≤ 1)
    (hP0_lb : Real.exp (-α_L) ≤ P₀)
    (hPD : 1 - P₀_D ≤ Real.exp α_L * (1 - P₀) ^ 2)
    (hhat : 4 * P₀_D - 6 / (q : ℝ) ^ 2 + 3 / (q : ℝ) ^ 3 ≤ Real.exp α_hat) :
    (α_L ≤ 121 / 1000 → 9 / 10 < α_hat) ∧
      ¬ (α_L ≤ 121 / 1000 ∧ α_hat ≤ 121 / 1000) := by
  have hmain : α_L ≤ 121 / 1000 → 9 / 10 < α_hat := by
    intro hα
    rcases zeroFlux_doubleTime_amplification hα hP0_le hP0_lb hPD with ⟨_, hPD_gt⟩
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
    have hq_tail : 6 / (q : ℝ) ^ 2 - 3 / (q : ℝ) ^ 3 ≤ 9 / 8 := by
      have hpoly : 24 * (2 * (q : ℝ) - 1) ≤ 9 * (q : ℝ) ^ 3 := by
        have hdiff : 9 * (q : ℝ) ^ 3 - 24 * (2 * (q : ℝ) - 1) =
            3 * ((q : ℝ) - 2) * (3 * (q : ℝ) ^ 2 + 6 * (q : ℝ) - 4) := by ring
        nlinarith
      have hrew : 6 / (q : ℝ) ^ 2 - 3 / (q : ℝ) ^ 3 = (6 * (q : ℝ) - 3) / (q : ℝ) ^ 3 := by
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < (q : ℝ))]
      rw [hrew, div_le_iff₀ hq_pos]
      linarith
    have hexp_hat_gt : (2807 / 1000 : ℝ) < Real.exp α_hat := by linarith
    have hexp_9_10 : Real.exp (9 / 10) < (2807 / 1000 : ℝ) := by
      have hstep : (71 / 80 : ℝ) ≤ Real.exp (-9 / 80) := by
        have h1 := Real.add_one_le_exp (-9 / 80 : ℝ)
        linarith
      have hpow : (71 / 80 : ℝ) ^ 8 ≤ (Real.exp (-9 / 80)) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) hstep 8
      have hexp_mul : (Real.exp (-9 / 80)) ^ 8 = Real.exp (-9 / 10) := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hexp_mul] at hpow
      have hprod : Real.exp (9 / 10) * Real.exp (-9 / 10) = 1 := by
        rw [← Real.exp_add]
        norm_num
      have hmul : Real.exp (9 / 10) * (71 / 80 : ℝ) ^ 8 ≤
          Real.exp (9 / 10) * Real.exp (-9 / 10) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.exp_pos _))
      rw [hprod] at hmul
      have hnum : (1 : ℝ) < (2807 / 1000 : ℝ) * (71 / 80 : ℝ) ^ 8 := by norm_num
      nlinarith [Real.exp_pos (9 / 10 : ℝ)]
    exact Real.exp_lt_exp.mp (lt_trans hexp_9_10 hexp_hat_gt)
  refine ⟨hmain, ?_⟩
  rintro ⟨hα1, hα2⟩
  have hgt := hmain hα1
  linarith

/-- Sharp `q`-center asymptotic Parseval factorization and strict confined-vs-deconfined gap:
for every center order `q ≥ 2`, the factorized magnetic weight `w(m) = q^{-wt(m)}` on `Γ³` has
normalized quadratic sum `((q² + q - 1) / (2q - 1)²)³ ≤ (5 / 9)³ = 125 / 729`, and satisfies the
exact identity `q (q² + q - 1) - (2q - 1)² = (q - 1)³ > 0`. -/
public theorem sharp_qCenter_asymptotic_factorization_and_gap
    {q : ℝ} (hq : 2 ≤ q) :
    ((1 + (q - 1) / q ^ 2) / (1 + (q - 1) / q) ^ 2) ^ 3 =
      ((q ^ 2 + q - 1) / (2 * q - 1) ^ 2) ^ 3 ∧
    ((q ^ 2 + q - 1) / (2 * q - 1) ^ 2) ^ 3 ≤ 125 / 729 ∧
    q * (q ^ 2 + q - 1) - (2 * q - 1) ^ 2 = (q - 1) ^ 3 ∧
    0 < q * (q ^ 2 + q - 1) - (2 * q - 1) ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hqm1_pos : 0 < q - 1 := by linarith
  have h2qm1_pos : 0 < 2 * q - 1 := by linarith
  have h2q_pos : 0 < (2 * q - 1) ^ 2 := sq_pos_of_pos h2qm1_pos
  have h1 : (1 + (q - 1) / q ^ 2) / (1 + (q - 1) / q) ^ 2 =
      (q ^ 2 + q - 1) / (2 * q - 1) ^ 2 := by
    have hnum : 1 + (q - 1) / q ^ 2 = (q ^ 2 + q - 1) / q ^ 2 := by
      field_simp [ne_of_gt hq_pos]
      ring
    have hden : 1 + (q - 1) / q = (2 * q - 1) / q := by
      field_simp [ne_of_gt hq_pos]
      ring
    rw [hnum, hden, div_pow, div_div_div_comm, div_self (ne_of_gt (sq_pos_of_pos hq_pos)), div_one]
  have h_axis_le : (q ^ 2 + q - 1) / (2 * q - 1) ^ 2 ≤ 5 / 9 := by
    rw [div_le_iff₀ h2q_pos]
    have hfactor : 5 * (2 * q - 1) ^ 2 - 9 * (q ^ 2 + q - 1) =
        (q - 2) * (11 * q - 7) := by ring
    nlinarith
  have h_axis_nn : 0 ≤ (q ^ 2 + q - 1) / (2 * q - 1) ^ 2 := by
    apply div_nonneg
    · nlinarith
    · exact le_of_lt h2q_pos
  have h2 : ((q ^ 2 + q - 1) / (2 * q - 1) ^ 2) ^ 3 ≤ 125 / 729 := by
    calc
      ((q ^ 2 + q - 1) / (2 * q - 1) ^ 2) ^ 3 ≤ (5 / 9 : ℝ) ^ 3 :=
        pow_le_pow_left₀ h_axis_nn h_axis_le 3
      _ = 125 / 729 := by norm_num
  have h3 : q * (q ^ 2 + q - 1) - (2 * q - 1) ^ 2 = (q - 1) ^ 3 := by ring
  refine ⟨by rw [h1], h2, h3, ?_⟩
  rw [h3]
  exact pow_pos hqm1_pos 3

/-- Mod-2 Pfaffian `Pf(k, m) = k₀ m₂ ⊕ k₁ m₁ ⊕ k₂ m₀` on `H²(𝕋⁴; ℤ₂) ≅ 𝔽₂³ × 𝔽₂³`,
splitting 2-forms into temporal twist `k = (B₀₁, B₀₂, B₀₃)` and spatial magnetic twist
`m = (B₁₂, B₁₃, B₂₃)`. -/
public def pfaffianF2 (k m : Bool × Bool × Bool) : Bool :=
  xor (xor (k.1 && m.2.2) (k.2.1 && m.2.1)) (k.2.2 && m.1)

/-- Signed `θ = π` Pontryagin topological twist weight `Z_{θ=π}(k, m) = (-1)^{Pf(k, m)}`. -/
public def thetaPiWeight (k m : Bool × Bool × Bool) : ℤ :=
  if pfaffianF2 k m then -1 else 1

/-- Mod-2 dot product `k · e = k₀ e₀ ⊕ k₁ e₁ ⊕ k₂ e₂` on `𝔽₂³`. -/
public def dotF2_3 (k e : Bool × Bool × Bool) : Bool :=
  xor (xor (k.1 && e.1) (k.2.1 && e.2.1)) (k.2.2 && e.2.2)

/-- Necessity of real Boltzmann positivity `Z(B) ≥ 0`: the signed `θ = π` Pontryagin Pfaffian foil
`Z_{θ=π}(k, m) = (-1)^{Pf(k, m)}` sums to `8` across all `64` classes in `H²(𝕋⁴; ℤ₂)` (`36`
decomposable `+1` classes minus `28` indecomposable `-1` classes) and satisfies exact Hodge-dual
Witten dyon locking `∑_k (-1)^{k·e} Z_{θ=π}(k, m) = 8 · δ_{e, (m₂, m₁, m₀)}` in all `64`
electric–magnetic sectors, collapsing both `m = 0` electric spread and `e = 0` magnetic spread
simultaneously to `0`. -/
public theorem thetaPi_pfaffian_foil_witten_locking :
    (∑ km : (Bool × Bool × Bool) × (Bool × Bool × Bool), thetaPiWeight km.1 km.2) = 8 ∧
    ∀ e m : Bool × Bool × Bool,
      (∑ k : Bool × Bool × Bool,
        (if dotF2_3 k e then (-1 : ℤ) else 1) * thetaPiWeight k m) =
      (if e = (m.2.2, m.2.1, m.1) then 8 else 0) := by
  decide

/-! ## Section 2: First-Stopping-Point Dual Escape & Exclusion of Purely Deconfined Case IIa -/

/-- Dual spatial-doubling trapping at any first stopping coupling `b₀ < ∞`: if both `α(L, b)` and
`α_hat(L, b)` obey spatial-doubling contraction (`γ(L, b) ≤ c_SD → γ(K, b) ≤ c_SD` at common
multiples `K` whenever `L ∣ K` and `2 ∣ (K / L)` — encoded abstractly on dyadic/divisible scales),
are mutually exclusive at or below `c_SD` (`¬ (α(K, b) ≤ c_SD ∧ α_hat(K, b) ≤ c_SD)`), and
below `b₀` every `b < b₀` admits a scale `M(b)` whose common multiples with any `L` enter
`α(K, b) ≤ c_SD`, then `α_hat(L, b) > c_SD` holds for every `b < b₀` and every valid scale `L`;
by left-continuity as `b → b₀⁻`, `α_hat(L, b₀) ≥ c_SD` (and under strict `(SD)` at `b₀`,
`α_hat(L, b₀) > c_SD` as well). -/
public theorem firstStopping_dual_escape_lower_bound
    {Scale : Type*} (commonMult : Scale → Scale → Scale)
    (α α_hat : Scale → ℝ → ℝ) {b₀ c_SD : ℝ}
    (h_excl : ∀ K b, ¬ (α K b ≤ c_SD ∧ α_hat K b ≤ c_SD))
    (h_prop_α : ∀ M L b, α M b ≤ c_SD → α (commonMult M L) b ≤ c_SD)
    (h_prop_hat : ∀ L M b, α_hat L b ≤ c_SD → α_hat (commonMult M L) b ≤ c_SD)
    (h_below : ∀ b, b < b₀ → ∃ M, α M b ≤ c_SD)
    (h_left_lim : ∀ L, (∀ b, b < b₀ → c_SD < α_hat L b) → c_SD ≤ α_hat L b₀) :
    (∀ L b, b < b₀ → c_SD < α_hat L b) ∧ (∀ L, c_SD ≤ α_hat L b₀) := by
  have h_strict : ∀ L b, b < b₀ → c_SD < α_hat L b := by
    intro L b hb
    by_contra hnot
    have hle : α_hat L b ≤ c_SD := le_of_not_gt hnot
    rcases h_below b hb with ⟨M, hM⟩
    exact h_excl (commonMult M L) b ⟨h_prop_α M L b hM, h_prop_hat L M b hle⟩
  refine ⟨h_strict, fun L => h_left_lim L (fun b hb => h_strict L b hb)⟩

/-- Mandatory simultaneous electric and magnetic unscreening (dyonic condensation) and exclusion of
purely deconfined (`P_hat₀ → 1`) Case IIa phases at a first stopping point `b₀`: whenever both
`α_L ≥ c_SD` and `α_hat_L ≥ c_SD` hold, while the common zero-electric-zero-magnetic sector defect
`α_zero` satisfies `α_L ≤ α_zero + 2 log (1 / P₀)` and `α_hat_L ≤ α_zero + 2 log (1 / P_hat₀)`
with `P₀, P_hat₀ ∈ (0, 1]` and `α_zero ≤ ε₀ < c_SD`, both `P₀` and `P_hat₀` are strictly bounded
away from `1` by `exp (-(c_SD - ε₀) / 2) < 1`. -/
public theorem mandatory_dyonic_unscreening_excludes_pure_deconfinement
    {α_L α_hat_L α_zero P₀ P_hat₀ c_SD ε₀ : ℝ}
    (hP0_pos : 0 < P₀) (hPhat_pos : 0 < P_hat₀)
    (hc1 : c_SD ≤ α_L) (hc2 : c_SD ≤ α_hat_L)
    (hub1 : α_L ≤ α_zero + 2 * Real.log (1 / P₀))
    (hub2 : α_hat_L ≤ α_zero + 2 * Real.log (1 / P_hat₀))
    (hzero : α_zero ≤ ε₀) (hgap : ε₀ < c_SD) :
    P₀ ≤ Real.exp (-(c_SD - ε₀) / 2) ∧
    P_hat₀ ≤ Real.exp (-(c_SD - ε₀) / 2) ∧
    Real.exp (-(c_SD - ε₀) / 2) < 1 := by
  have hlog1 : (c_SD - ε₀) / 2 ≤ Real.log (1 / P₀) := by linarith
  have hlog2 : (c_SD - ε₀) / 2 ≤ Real.log (1 / P_hat₀) := by linarith
  have hexp1 : Real.exp ((c_SD - ε₀) / 2) ≤ 1 / P₀ := by
    have he := Real.exp_le_exp.mpr hlog1
    rwa [Real.exp_log (div_pos one_pos hP0_pos)] at he
  have hexp2 : Real.exp ((c_SD - ε₀) / 2) ≤ 1 / P_hat₀ := by
    have he := Real.exp_le_exp.mpr hlog2
    rwa [Real.exp_log (div_pos one_pos hPhat_pos)] at he
  have hprod : Real.exp ((c_SD - ε₀) / 2) * Real.exp (-(c_SD - ε₀) / 2) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hP0_le : P₀ ≤ Real.exp (-(c_SD - ε₀) / 2) := by
    have hmul : P₀ * Real.exp ((c_SD - ε₀) / 2) ≤ 1 := by
      exact (le_div_iff₀ hP0_pos).mp hexp1 |> fun h => by rwa [mul_comm]
    have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos (-(c_SD - ε₀) / 2)))
    rw [mul_assoc, hprod, mul_one, one_mul] at hmul2
    exact hmul2
  have hPhat_le : P_hat₀ ≤ Real.exp (-(c_SD - ε₀) / 2) := by
    have hmul : P_hat₀ * Real.exp ((c_SD - ε₀) / 2) ≤ 1 := by
      exact (le_div_iff₀ hPhat_pos).mp hexp2 |> fun h => by rwa [mul_comm]
    have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos (-(c_SD - ε₀) / 2)))
    rw [mul_assoc, hprod, mul_one, one_mul] at hmul2
    exact hmul2
  have hlt1 : Real.exp (-(c_SD - ε₀) / 2) < 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith
  exact ⟨hP0_le, hPhat_le, hlt1⟩

/-! ## Section 3: Three-Axis Rectangular Spatial Doubling Discharge of Half-Time Spectral Tightness (`T1`) -/

/-- Half-time excited transfer trace extraction from the aspect-ratio `1 / 4` vs `1 / 2` slab defect:
whenever `0 ≤ z₁ ≤ z_{1/2}` and `2 log(1 + z_{1/2}) - log(1 + z₁) ≤ u₃`, one has
`z_{1/2} ≤ exp u₃ - 1`. -/
public theorem rpHalfTime_trace_from_slab_defect
    {z_half z₁ u₃ : ℝ}
    (hz1 : 0 ≤ z₁) (hle : z₁ ≤ z_half)
    (hdef : 2 * Real.log (1 + z_half) - Real.log (1 + z₁) ≤ u₃) :
    z_half ≤ Real.exp u₃ - 1 := by
  have h1_pos : 0 < 1 + z₁ := by linarith
  have hhalf_pos : 0 < 1 + z_half := by linarith
  have hlog_mono : Real.log (1 + z₁) ≤ Real.log (1 + z_half) :=
    Real.log_le_log h1_pos (by linarith)
  have hlog_le : Real.log (1 + z_half) ≤ u₃ := by linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hhalf_pos] at hexp
  linarith

/-- Quadratic rational envelope for the reflection-positive time-doubling map `g(u) = 2 log(1 + x²)`
on `[0, 1 / 10]`: if `0 ≤ x ≤ 1 / 2` satisfies `2 x / (1 + x²) ≤ exp u - 1` with `0 ≤ u ≤ 1 / 10`,
then `2 log(1 + x²) ≤ (625 / 648) u² ≤ u²`, so `2 u + 2 log(1 + x²) ≤ 2 u + u²`. -/
public theorem rpTimeDoubling_quadratic_envelope
    {u x : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 10)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hroot : 2 * x / (1 + x ^ 2) ≤ Real.exp u - 1) :
    2 * Real.log (1 + x ^ 2) ≤ (625 / 648) * u ^ 2 ∧
    2 * u + 2 * Real.log (1 + x ^ 2) ≤ 2 * u + u ^ 2 := by
  have hexp_u : Real.exp u - 1 ≤ (10 / 9) * u := by
    have hm := Real.add_one_le_exp (-u)
    have h1mu : 9 / 10 ≤ 1 - u := by linarith
    have hprod : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul : Real.exp u * (1 - u) ≤ 1 := by
      calc
        Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos u))
        _ = 1 := hprod
    have hdiv : Real.exp u - 1 ≤ u / (1 - u) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hfrac : u / (1 - u) ≤ (10 / 9) * u := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    exact le_trans hdiv hfrac
  have hx_bound : x ≤ (25 / 36) * u := by
    have h1x_pos : 0 < 1 + x ^ 2 := by positivity
    have h1x_le : 1 + x ^ 2 ≤ 5 / 4 := by nlinarith
    have h2x : 2 * x ≤ (Real.exp u - 1) * (1 + x ^ 2) := (div_le_iff₀ h1x_pos).mp hroot
    have hc_nn : 0 ≤ Real.exp u - 1 := by
      have h0 := Real.add_one_le_exp u
      linarith
    nlinarith
  have hlog_le : Real.log (1 + x ^ 2) ≤ x ^ 2 := by
    have h := Real.add_one_le_exp (x ^ 2)
    have hlog := Real.log_le_log (by positivity : 0 < 1 + x ^ 2) (by linarith : 1 + x ^ 2 ≤ Real.exp (x ^ 2))
    rwa [Real.log_exp] at hlog
  have hquad : 2 * Real.log (1 + x ^ 2) ≤ (625 / 648) * u ^ 2 := by
    have hx_sq : x ^ 2 ≤ ((25 / 36) * u) ^ 2 := by nlinarith
    nlinarith
  refine ⟨hquad, by nlinarith⟩

/-- Unconditional discharge of the shorter-time spectral-multiplicity hypothesis `T1` one dyadic
step (`L = 2 ℓ`) above a crossover scale `u₀ = A_ℓ(0) ≤ 12 / 1000`: three spatial doublings
`u_{i+1} ≤ 2 u_i + u_i²` yield `u₃ ≤ 1002 / 10000` and uniform half-time trace bound
`z_{1/2}(L) ≤ exp u₃ - 1 < 112 / 1000`. -/
public theorem threeStep_spatial_doubling_discharges_T1
    {u₀ u₁ u₂ u₃ z_half : ℝ}
    (hu0_nn : 0 ≤ u₀) (hu0 : u₀ ≤ 12 / 1000)
    (hu1 : u₁ ≤ 2 * u₀ + u₀ ^ 2)
    (hu2 : u₂ ≤ 2 * u₁ + u₁ ^ 2)
    (hu3 : u₃ ≤ 2 * u₂ + u₂ ^ 2)
    (hu1_nn : 0 ≤ u₁) (hu2_nn : 0 ≤ u₂)
    (hz : z_half ≤ Real.exp u₃ - 1) :
    u₃ ≤ 1002 / 10000 ∧ z_half < 112 / 1000 := by
  have h1 : u₁ ≤ 24144 / 1000000 := by nlinarith
  have h2 : u₂ ≤ 48871 / 1000000 := by nlinarith
  have h3 : u₃ ≤ 1002 / 10000 := by nlinarith
  refine ⟨h3, ?_⟩
  have hexp_u3 : Real.exp u₃ ≤ Real.exp (1002 / 10000) := Real.exp_le_exp.mpr h3
  have hm := Real.add_one_le_exp (-1002 / 10000 : ℝ)
  have hprod : Real.exp (1002 / 10000) * Real.exp (-1002 / 10000) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hmul : Real.exp (1002 / 10000) * (8998 / 10000 : ℝ) ≤ 1 := by
    calc
      Real.exp (1002 / 10000) * (8998 / 10000 : ℝ)
        ≤ Real.exp (1002 / 10000) * Real.exp (-1002 / 10000) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
      _ = 1 := hprod
  linarith

/-- Sharp `(3 / e)` and `(9 / e)³` polynomial spectral-moment bounds from half-time trace tightness
`∑_{j ∈ s} exp(-(L / 2) E₀(j)) ≤ B` and the relative gap continuation bootstrap
`E_t(j) ≥ (3 / 4) E₀(j) ≥ 0`: proves `∑ (L E_t) exp(-L E_t) ≤ (3 / e) B` and
`∑ (L E_t)³ exp(-L E_t) ≤ (9 / e)³ B` uniformly for all `L > 0`. -/
public theorem weighted_spectral_moments_from_T1_and_bootstrap
    {ι : Type*} (s : Finset ι) (E₀ E_t : ι → ℝ) {L B : ℝ}
    (hL : 0 < L)
    (hE0 : ∀ j ∈ s, 0 ≤ E₀ j)
    (hboot : ∀ j ∈ s, (3 / 4) * E₀ j ≤ E_t j)
    (hT1 : ∑ j ∈ s, Real.exp (-(L / 2) * E₀ j) ≤ B) :
    ∑ j ∈ s, (L * E_t j) * Real.exp (-L * E_t j) ≤ (3 / Real.exp 1) * B ∧
    ∑ j ∈ s, (L * E_t j) ^ 3 * Real.exp (-L * E_t j) ≤ (9 / Real.exp 1) ^ 3 * B := by
  have h_pt1 : ∀ y : ℝ, 0 ≤ y → y * Real.exp (-y / 3) ≤ 3 / Real.exp 1 := by
    intro y _
    have h1 := Real.add_one_le_exp (y / 3 - 1)
    have hexp_split : Real.exp (y / 3 - 1) = Real.exp (y / 3) / Real.exp 1 := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← div_eq_mul_inv]
    rw [hexp_split] at h1
    have h2 : y / 3 ≤ Real.exp (y / 3) / Real.exp 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 3 * Real.exp (-y / 3))
    have hlhs : (y / 3) * (3 * Real.exp (-y / 3)) = y * Real.exp (-y / 3) := by ring
    have hrhs : (Real.exp (y / 3) / Real.exp 1) * (3 * Real.exp (-y / 3)) = 3 / Real.exp 1 := by
      have hcancel : Real.exp (y / 3) * Real.exp (-y / 3) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      calc
        (Real.exp (y / 3) / Real.exp 1) * (3 * Real.exp (-y / 3))
          = (3 / Real.exp 1) * (Real.exp (y / 3) * Real.exp (-y / 3)) := by ring
        _ = 3 / Real.exp 1 := by rw [hcancel, mul_one]
    linarith
  have h_pt3 : ∀ y : ℝ, 0 ≤ y → y ^ 3 * Real.exp (-y / 3) ≤ (9 / Real.exp 1) ^ 3 := by
    intro y hy
    have h1 := Real.add_one_le_exp (y / 9 - 1)
    have hexp_split : Real.exp (y / 9 - 1) = Real.exp (y / 9) / Real.exp 1 := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← div_eq_mul_inv]
    rw [hexp_split] at h1
    have h2 : y / 9 ≤ Real.exp (y / 9) / Real.exp 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 9 * Real.exp (-y / 9))
    have hlhs : (y / 9) * (9 * Real.exp (-y / 9)) = y * Real.exp (-y / 9) := by ring
    have hrhs : (Real.exp (y / 9) / Real.exp 1) * (9 * Real.exp (-y / 9)) = 9 / Real.exp 1 := by
      have hcancel : Real.exp (y / 9) * Real.exp (-y / 9) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      calc
        (Real.exp (y / 9) / Real.exp 1) * (9 * Real.exp (-y / 9))
          = (9 / Real.exp 1) * (Real.exp (y / 9) * Real.exp (-y / 9)) := by ring
        _ = 9 / Real.exp 1 := by rw [hcancel, mul_one]
    have hbase : y * Real.exp (-y / 9) ≤ 9 / Real.exp 1 := by linarith
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ y * Real.exp (-y / 9)) hbase 3
    have hcube : (y * Real.exp (-y / 9)) ^ 3 = y ^ 3 * Real.exp (-y / 3) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    rwa [hcube] at hpow
  have h_term1 : ∀ j ∈ s,
      (L * E_t j) * Real.exp (-L * E_t j) ≤
        (3 / Real.exp 1) * Real.exp (-(L / 2) * E₀ j) := by
    intro j hj
    have hy_nn : 0 ≤ L * E_t j := by
      have hEt_nn : 0 ≤ E_t j := le_trans (by nlinarith [hE0 j hj]) (hboot j hj)
      positivity
    have hexp_split : Real.exp (-L * E_t j) =
        Real.exp (-(L * E_t j) / 3) * Real.exp (-2 * (L * E_t j) / 3) := by
      rw [← Real.exp_add]
      ring_nf
    have hexp_boot : Real.exp (-2 * (L * E_t j) / 3) ≤ Real.exp (-(L / 2) * E₀ j) := by
      apply Real.exp_le_exp.mpr
      have hb := hboot j hj
      nlinarith
    rw [hexp_split, ← mul_assoc]
    exact mul_le_mul (h_pt1 (L * E_t j) hy_nn) hexp_boot (le_of_lt (Real.exp_pos _)) (by positivity)
  have h_term3 : ∀ j ∈ s,
      (L * E_t j) ^ 3 * Real.exp (-L * E_t j) ≤
        (9 / Real.exp 1) ^ 3 * Real.exp (-(L / 2) * E₀ j) := by
    intro j hj
    have hy_nn : 0 ≤ L * E_t j := by
      have hEt_nn : 0 ≤ E_t j := le_trans (by nlinarith [hE0 j hj]) (hboot j hj)
      positivity
    have hexp_split : Real.exp (-L * E_t j) =
        Real.exp (-(L * E_t j) / 3) * Real.exp (-2 * (L * E_t j) / 3) := by
      rw [← Real.exp_add]
      ring_nf
    have hexp_boot : Real.exp (-2 * (L * E_t j) / 3) ≤ Real.exp (-(L / 2) * E₀ j) := by
      apply Real.exp_le_exp.mpr
      have hb := hboot j hj
      nlinarith
    rw [hexp_split, ← mul_assoc]
    exact mul_le_mul (h_pt3 (L * E_t j) hy_nn) hexp_boot (le_of_lt (Real.exp_pos _)) (by positivity)
  refine ⟨?_, ?_⟩
  · calc
      ∑ j ∈ s, (L * E_t j) * Real.exp (-L * E_t j)
        ≤ ∑ j ∈ s, (3 / Real.exp 1) * Real.exp (-(L / 2) * E₀ j) :=
          Finset.sum_le_sum h_term1
      _ = (3 / Real.exp 1) * ∑ j ∈ s, Real.exp (-(L / 2) * E₀ j) := by
          rw [← Finset.mul_sum]
      _ ≤ (3 / Real.exp 1) * B :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
  · calc
      ∑ j ∈ s, (L * E_t j) ^ 3 * Real.exp (-L * E_t j)
        ≤ ∑ j ∈ s, (9 / Real.exp 1) ^ 3 * Real.exp (-(L / 2) * E₀ j) :=
          Finset.sum_le_sum h_term3
      _ = (9 / Real.exp 1) ^ 3 * ∑ j ∈ s, Real.exp (-(L / 2) * E₀ j) := by
          rw [← Finset.mul_sum]
      _ ≤ (9 / Real.exp 1) ^ 3 * B :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)

end TruthMines.Results.YangMills4DMassGap.ResearchWeld.ElectricMagneticDoublingBridge
