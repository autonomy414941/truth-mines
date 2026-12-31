module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotically Circularized End Chart (`CircularEndChart S`)

Constructs `CircularEndChart S` for any `S : SmoothVacuumBlackHoleExterior` by:
1. Establishing closure of `SmoothAsymptoticDecay` under sums, products, `(1 + f)⁻¹ - 1`, and
   `SO(2)`-invariant quadratic division `divP2` / `divQ2` (via the exact 2D Laplacian integral
   identity `f(x) / p² = ∫₀¹ ∫₀¹ s u (Δ₁₂ f)(x₀, s u x₁, s u x₂, x₃, x₄) du ds`).
2. Solving the normalized nondegenerate `3 × 3` circularity linear system `G̃₁ A = M̃₁` on
   `endDomain R₁`, yielding `C^∞` `ℝ_t × U(1)²`-invariant shift 1-forms `ω_r` with
   `ω_0 = O_∞(r^{-α})` and `ω_1, ω_2 = O_∞(r^{-α-1})`.
3. Proving `dω_r = 0` on `endDomain R₁` from `circularity_flat_connection_of_regular_section`
   (applied on the regular quadrant `{p > 0, q₀ > 0}`) plus continuity and `axialRot5`-invariance.
4. Integrating `ω_r` radially from infinity to obtain `C^∞` invariant shift potentials `ψ_r`
   with `dψ_r = -ω_r` (differentiating under the improper integral only once, `k = 1`, so all
   higher derivatives inherit `SmoothAsymptoticDecay` directly from `-ω_r`).
5. Defining `endMap x := S.endChart (timeShift5 (ψ 0 x) (axialRot5 (ψ 1 x) (ψ 2 x) x))` and
   pulling back `S.g` by isometry equivariance:
   `g_circ(x)_{ij} = g_end(x)(U(x) e_i, U(x) e_j)` where `U(x) - I₅ = O_∞(r^{-α})`, yielding
   `endMap_decay`, `endMap_diffeo`, and `endMap_circular`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

/-! ## Section 1: `SmoothAsymptoticDecay` Calculus & Conic Homogeneity -/

theorem spatialRadius_nonneg (x : Coord5) : 0 ≤ spatialRadius x :=
  Real.sqrt_nonneg _

theorem spatialRadius_sq (x : Coord5) :
    spatialRadius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  unfold spatialRadius
  exact Real.sq_sqrt (by positivity)

theorem continuous_spatialRadius : Continuous spatialRadius := by
  unfold spatialRadius
  fun_prop

theorem isOpen_endDomain (R : ℝ) : IsOpen (endDomain R) :=
  isOpen_lt continuous_const continuous_spatialRadius

theorem endDomain_subset_endDomain {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    endDomain R₂ ⊆ endDomain R₁ := fun _ hx => lt_of_le_of_lt h hx

theorem spatialRadius_timeShift5 (s : ℝ) (x : Coord5) :
    spatialRadius (timeShift5 s x) = spatialRadius x := by
  unfold spatialRadius timeShift5
  congr 1
  simp

theorem spatialRadius_axialRot5 (θ₁ θ₂ : ℝ) (x : Coord5) :
    spatialRadius (axialRot5 θ₁ θ₂ x) = spatialRadius x := by
  unfold spatialRadius axialRot5
  congr 1
  have h1 : (Real.cos θ₁ * x 1 - Real.sin θ₁ * x 2) ^ 2 +
      (Real.sin θ₁ * x 1 + Real.cos θ₁ * x 2) ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₁]
  have h2 : (Real.cos θ₂ * x 3 - Real.sin θ₂ * x 4) ^ 2 +
      (Real.sin θ₂ * x 3 + Real.cos θ₂ * x 4) ^ 2 = x 3 ^ 2 + x 4 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₂]
  simp only [Matrix.cons_val_one, Matrix.cons_val]
  linarith

theorem axialRot5_add (a₁ a₂ b₁ b₂ : ℝ) (x : Coord5) :
    axialRot5 (a₁ + b₁) (a₂ + b₂) x = axialRot5 a₁ a₂ (axialRot5 b₁ b₂ x) := by
  ext i
  fin_cases i
  · rfl
  · change Real.cos (a₁ + b₁) * x 1 - Real.sin (a₁ + b₁) * x 2 =
      Real.cos a₁ * (Real.cos b₁ * x 1 - Real.sin b₁ * x 2) -
        Real.sin a₁ * (Real.sin b₁ * x 1 + Real.cos b₁ * x 2)
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.sin (a₁ + b₁) * x 1 + Real.cos (a₁ + b₁) * x 2 =
      Real.sin a₁ * (Real.cos b₁ * x 1 - Real.sin b₁ * x 2) +
        Real.cos a₁ * (Real.sin b₁ * x 1 + Real.cos b₁ * x 2)
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.cos (a₂ + b₂) * x 3 - Real.sin (a₂ + b₂) * x 4 =
      Real.cos a₂ * (Real.cos b₂ * x 3 - Real.sin b₂ * x 4) -
        Real.sin a₂ * (Real.sin b₂ * x 3 + Real.cos b₂ * x 4)
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.sin (a₂ + b₂) * x 3 + Real.cos (a₂ + b₂) * x 4 =
      Real.sin a₂ * (Real.cos b₂ * x 3 - Real.sin b₂ * x 4) +
        Real.cos a₂ * (Real.sin b₂ * x 3 + Real.cos b₂ * x 4)
    rw [Real.cos_add, Real.sin_add]; ring

theorem axialRot5_zero (x : Coord5) : axialRot5 0 0 x = x := by
  ext i; fin_cases i <;> simp [axialRot5]

theorem timeShift5_axialRot5_comm (s θ₁ θ₂ : ℝ) (x : Coord5) :
    timeShift5 s (axialRot5 θ₁ θ₂ x) = axialRot5 θ₁ θ₂ (timeShift5 s x) := by
  ext i; fin_cases i <;> simp [timeShift5, axialRot5]

/-- Linear isometry on `Coord5` given by `axialRot5 θ₁ θ₂`. -/
def axialRot5CLM (θ₁ θ₂ : ℝ) : Coord5 ≃L[ℝ] Coord5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := axialRot5 θ₁ θ₂
      invFun := axialRot5 (-θ₁) (-θ₂)
      left_inv := fun x => by rw [← axialRot5_add]; simp [axialRot5_zero]
      right_inv := fun x => by rw [← axialRot5_add]; simp [axialRot5_zero]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [axialRot5] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [axialRot5] <;> ring }

/-- Linear involution swapping the `(1, 2)` and `(3, 4)` spatial planes of `Coord5`. -/
def swapPlanes : Coord5 ≃L[ℝ] Coord5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => ![x 0, x 3, x 4, x 1, x 2]
      invFun := fun x => ![x 0, x 3, x 4, x 1, x 2]
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun c x => by ext i; fin_cases i <;> rfl }

theorem swapPlanes_norm (x : Coord5) : ‖swapPlanes x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i; fin_cases i <;> exact norm_le_pi_norm x _
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (swapPlanes x))]
    intro i; fin_cases i
    · exact norm_le_pi_norm (swapPlanes x) 0
    · exact norm_le_pi_norm (swapPlanes x) 3
    · exact norm_le_pi_norm (swapPlanes x) 4
    · exact norm_le_pi_norm (swapPlanes x) 1
    · exact norm_le_pi_norm (swapPlanes x) 2

theorem swapPlanes_opNorm_le : ‖(swapPlanes : Coord5 →L[ℝ] Coord5)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    show ‖swapPlanes x‖ ≤ 1 * ‖x‖
    rw [one_mul, swapPlanes_norm]

/-- `swapPlanes` as a `LinearIsometryEquiv` on `Coord5`. -/
def swapPlanesLI : Coord5 ≃ₗᵢ[ℝ] Coord5 where
  toLinearEquiv := swapPlanes.toLinearEquiv
  norm_map' := swapPlanes_norm

theorem spatialRadius_swapPlanes (x : Coord5) : spatialRadius (swapPlanes x) = spatialRadius x := by
  unfold spatialRadius; congr 1; simp [swapPlanes]; ring

theorem swapPlanes_axialRot5 (θ₁ θ₂ : ℝ) (x : Coord5) :
    swapPlanes (axialRot5 θ₁ θ₂ x) = axialRot5 θ₂ θ₁ (swapPlanes x) := by
  ext i; fin_cases i <;> simp [swapPlanes, axialRot5]

theorem swapPlanes_timeShift5 (s : ℝ) (x : Coord5) :
    swapPlanes (timeShift5 s x) = timeShift5 s (swapPlanes x) := by
  ext i; fin_cases i <;> simp [swapPlanes, timeShift5]

theorem smoothAsymptoticDecay_zero (α R : ℝ) (_hR : 0 ≤ R) :
    SmoothAsymptoticDecay α R (fun _ => (0 : ℝ)) := by
  intro k
  refine ⟨0, fun x hx => ?_⟩
  rw [zero_mul]
  have h0 : iteratedFDeriv ℝ k (fun _ : Coord5 => (0 : ℝ)) x = 0 := by
    rcases k with _ | k
    · ext; simp
    · exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0 : ℝ)) x
  rw [h0, norm_zero]

theorem smoothAsymptoticDecay_restrict {α R₁ R₂ : ℝ} (h : R₁ ≤ R₂) {f : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R₁ f) : SmoothAsymptoticDecay α R₂ f := fun k => by
  obtain ⟨C, hC⟩ := hf k
  exact ⟨C, fun x hx => hC x (lt_of_le_of_lt h hx)⟩

theorem smoothAsymptoticDecay_add {α R : ℝ} {f g : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R f) (hg : SmoothAsymptoticDecay α R g)
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R)) (hg_sm : ContDiffOn ℝ ∞ g (endDomain R)) :
    SmoothAsymptoticDecay α R (fun x => f x + g x) := by
  intro k
  obtain ⟨Cf, hCf⟩ := hf k
  obtain ⟨Cg, hCg⟩ := hg k
  refine ⟨Cf + Cg, fun x hx => ?_⟩
  have hmem := (isOpen_endDomain R).mem_nhds hx
  have hfa : ContDiffAt ℝ k f x := (hf_sm.contDiffAt hmem).of_le (by simp)
  have hga : ContDiffAt ℝ k g x := (hg_sm.contDiffAt hmem).of_le (by simp)
  change ‖iteratedFDeriv ℝ k (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply hfa hga]
  calc ‖iteratedFDeriv ℝ k f x + iteratedFDeriv ℝ k g x‖
      ≤ ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k g x‖ := norm_add_le _ _
    _ ≤ Cf * spatialRadius x ^ (-α - (k : ℝ)) + Cg * spatialRadius x ^ (-α - (k : ℝ)) :=
        add_le_add (hCf x hx) (hCg x hx)
    _ = (Cf + Cg) * spatialRadius x ^ (-α - (k : ℝ)) := by ring

theorem smoothAsymptoticDecay_const_mul {α R : ℝ} (c : ℝ) {f : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R f) (hf_sm : ContDiffOn ℝ ∞ f (endDomain R)) :
    SmoothAsymptoticDecay α R (fun x => c * f x) := by
  intro k
  obtain ⟨C, hC⟩ := hf k
  refine ⟨|c| * max C 0, fun x hx => ?_⟩
  have hmem := (isOpen_endDomain R).mem_nhds hx
  have hfa : ContDiffAt ℝ k f x := (hf_sm.contDiffAt hmem).of_le (by simp)
  have hsmul : iteratedFDeriv ℝ k (fun y => c * f y) x = c • iteratedFDeriv ℝ k f x := by
    change iteratedFDeriv ℝ k (c • f) x = c • iteratedFDeriv ℝ k f x
    exact iteratedFDeriv_const_smul_apply hfa
  rw [hsmul, norm_smul, Real.norm_eq_abs]
  have hC0 : ‖iteratedFDeriv ℝ k f x‖ ≤ max C 0 * spatialRadius x ^ (-α - (k : ℝ)) :=
    (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (Real.rpow_nonneg (spatialRadius_nonneg x) _))
  calc |c| * ‖iteratedFDeriv ℝ k f x‖
      ≤ |c| * (max C 0 * spatialRadius x ^ (-α - (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hC0 (abs_nonneg c)
    _ = |c| * max C 0 * spatialRadius x ^ (-α - (k : ℝ)) := by ring

theorem smoothAsymptoticDecay_neg {α R : ℝ} {f : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R f) (hf_sm : ContDiffOn ℝ ∞ f (endDomain R)) :
    SmoothAsymptoticDecay α R (fun x => -f x) := by
  have heq : (fun x => -f x) = fun x => (-1 : ℝ) * f x := by ext x; ring
  rw [heq]; exact smoothAsymptoticDecay_const_mul (-1) hf hf_sm

theorem smoothAsymptoticDecay_sub {α R : ℝ} {f g : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R f) (hg : SmoothAsymptoticDecay α R g)
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R)) (hg_sm : ContDiffOn ℝ ∞ g (endDomain R)) :
    SmoothAsymptoticDecay α R (fun x => f x - g x) := by
  have heq : (fun x => f x - g x) = fun x => f x + (-g x) := by ext x; ring
  rw [heq]
  exact smoothAsymptoticDecay_add hf (smoothAsymptoticDecay_neg hg hg_sm) hf_sm hg_sm.neg

theorem smoothAsymptoticDecay_sum {ι : Type} {α R : ℝ} (hR : 0 ≤ R) (s : Finset ι)
    {f : ι → Coord5 → ℝ} (hf : ∀ i ∈ s, SmoothAsymptoticDecay α R (f i))
    (hf_sm : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) (endDomain R)) :
    SmoothAsymptoticDecay α R (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smoothAsymptoticDecay_zero α R hR
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact smoothAsymptoticDecay_add
      (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hf_sm i (Finset.mem_insert_of_mem hi)))
      (hf_sm a (Finset.mem_insert_self a s))
      (ContDiffOn.sum fun i hi => hf_sm i (Finset.mem_insert_of_mem hi))

theorem smoothAsymptoticDecay_mono {α₁ α₂ R : ℝ} (hα : α₁ ≤ α₂) (hR : 1 ≤ R)
    {f : Coord5 → ℝ} (hf : SmoothAsymptoticDecay α₂ R f) :
    SmoothAsymptoticDecay α₁ R f := by
  intro k
  obtain ⟨C, hC⟩ := hf k
  refine ⟨max C 0, fun x hx => ?_⟩
  have hr1 : 1 ≤ spatialRadius x := le_trans hR (le_of_lt hx)
  have hr_pow : spatialRadius x ^ (-α₂ - (k : ℝ)) ≤ spatialRadius x ^ (-α₁ - (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hnn : 0 ≤ spatialRadius x ^ (-α₂ - (k : ℝ)) := Real.rpow_nonneg (by linarith) _
  calc ‖iteratedFDeriv ℝ k f x‖
      ≤ C * spatialRadius x ^ (-α₂ - (k : ℝ)) := hC x hx
    _ ≤ max C 0 * spatialRadius x ^ (-α₂ - (k : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ ≤ max C 0 * spatialRadius x ^ (-α₁ - (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hr_pow (le_max_right _ _)

theorem smoothAsymptoticDecay_const (R : ℝ) (_hR : 0 ≤ R) (c : ℝ) :
    SmoothAsymptoticDecay 0 R (fun _ => c) := by
  intro k
  rcases k with _ | k
  · refine ⟨|c|, fun x _ => ?_⟩
    simp [Real.rpow_zero]
  · refine ⟨0, fun x _ => ?_⟩
    rw [congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) c) x, Pi.zero_apply, norm_zero, zero_mul]

theorem smoothAsymptoticDecay_mul {α β R : ℝ} (hR : 0 ≤ R) {f g : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R f) (hg : SmoothAsymptoticDecay β R g)
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R)) (hg_sm : ContDiffOn ℝ ∞ g (endDomain R)) :
    SmoothAsymptoticDecay (α + β) R (fun x => f x * g x) := by
  intro k
  have hCf : ∀ i, ∃ C ≥ 0, ∀ x, R < spatialRadius x →
      ‖iteratedFDeriv ℝ i f x‖ ≤ C * spatialRadius x ^ (-α - (i : ℝ)) := by
    intro i; obtain ⟨C, hC⟩ := hf i
    exact ⟨max C 0, le_max_right _ _, fun x hx =>
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _))⟩
  have hCg : ∀ i, ∃ C ≥ 0, ∀ x, R < spatialRadius x →
      ‖iteratedFDeriv ℝ i g x‖ ≤ C * spatialRadius x ^ (-β - (i : ℝ)) := by
    intro i; obtain ⟨C, hC⟩ := hg i
    exact ⟨max C 0, le_max_right _ _, fun x hx =>
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _))⟩
  choose Cf hCf_nn hCf_bd using hCf
  choose Cg hCg_nn hCg_bd using hCg
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf i * Cg (k - i), fun x hx => ?_⟩
  have hopen := isOpen_endDomain R
  have huniq : UniqueDiffOn ℝ (endDomain R) := hopen.uniqueDiffOn
  have hle := norm_iteratedFDerivWithin_mul_le hf_sm hg_sm huniq hx (n := k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen k hopen hx] at hle
  refine hle.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i hopen hx, iteratedFDerivWithin_of_isOpen (k - i) hopen hx]
  have hr_pos : 0 < spatialRadius x := lt_of_le_of_lt hR hx
  have hexp : spatialRadius x ^ (-α - (i : ℝ)) * spatialRadius x ^ (-β - ((k - i : ℕ) : ℝ)) =
      spatialRadius x ^ (-(α + β) - (k : ℝ)) := by
    rw [← Real.rpow_add hr_pos]
    congr 1
    have hki : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub hi_le
    linarith
  have h1 := hCf_bd i x hx
  have h2 := hCg_bd (k - i) x hx
  have h3 : ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
      (Cf i * Cg (k - i)) * spatialRadius x ^ (-(α + β) - (k : ℝ)) := by
    calc ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
        ≤ (Cf i * spatialRadius x ^ (-α - (i : ℝ))) *
          (Cg (k - i) * spatialRadius x ^ (-β - ((k - i : ℕ) : ℝ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hCf_nn i) (Real.rpow_nonneg hr_pos.le _))
      _ = (Cf i * Cg (k - i)) * (spatialRadius x ^ (-α - (i : ℝ)) *
          spatialRadius x ^ (-β - ((k - i : ℕ) : ℝ))) := by ring
      _ = (Cf i * Cg (k - i)) * spatialRadius x ^ (-(α + β) - (k : ℝ)) := by rw [hexp]
  have hch : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
      = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖) := by ring
    _ ≤ (k.choose i : ℝ) * ((Cf i * Cg (k - i)) * spatialRadius x ^ (-(α + β) - (k : ℝ))) :=
        mul_le_mul_of_nonneg_left h3 hch
    _ = (k.choose i : ℝ) * Cf i * Cg (k - i) * spatialRadius x ^ (-(α + β) - (k : ℝ)) := by ring

/-- Spatial coordinates `x ↦ x i` (`i ≠ 0`) have `SmoothAsymptoticDecay (-1) R` for `R > 0`. -/
theorem smoothAsymptoticDecay_spatial_coord {R : ℝ} (hR : 0 < R) (i : Fin 5) (hi : i ≠ 0) :
    SmoothAsymptoticDecay (-1) R (fun x : Coord5 => x i) := by
  intro k
  let L : Coord5 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_le_pi_norm x i
  rcases k with _ | _ | k
  · refine ⟨1, fun x hx => ?_⟩
    have hr_pos : 0 < spatialRadius x := lt_trans hR hx
    have hsq := spatialRadius_sq x
    have hle : |x i| ≤ spatialRadius x := by
      have h1 : x i ^ 2 ≤ spatialRadius x ^ 2 := by
        rw [hsq]; fin_cases i
        · exact (hi rfl).elim
        · change x 1 ^ 2 ≤ _; nlinarith
        · change x 2 ^ 2 ≤ _; nlinarith
        · change x 3 ^ 2 ≤ _; nlinarith
        · change x 4 ^ 2 ≤ _; nlinarith
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    simp only [Nat.cast_zero, sub_zero, neg_neg, Real.rpow_one, one_mul, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs]
    exact hle
  · refine ⟨1, fun x hx => ?_⟩
    rw [norm_iteratedFDeriv_one, show fderiv ℝ (fun y : Coord5 => y i) x = L from L.fderiv]
    have hpow : spatialRadius x ^ (-(-1 : ℝ) - ((0 + 1 : ℕ) : ℝ)) = 1 := by
      norm_num
    rw [hpow, mul_one]
    exact hL_norm
  · refine ⟨0, fun x _ => ?_⟩
    have hfd : fderiv ℝ (L : Coord5 → ℝ) = fun _ => L := funext fun y => L.fderiv
    have h0 : iteratedFDeriv ℝ (k + 2) (L : Coord5 → ℝ) x = 0 := by
      have hrec := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := (L : Coord5 → ℝ)) (n := k + 1) (x := x)
      simp only [Function.comp_apply, hfd] at hrec
      rw [hrec, congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) L) x, Pi.zero_apply]
      ext m; simp
    change ‖iteratedFDeriv ℝ (k + 2) (L : Coord5 → ℝ) x‖ ≤ _
    rw [h0, norm_zero, zero_mul]

/-- Partial derivative along a fixed direction `v` raises the decay order by `+1`. -/
theorem smoothAsymptoticDecay_fderiv_apply {α R : ℝ} {f : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R f) (hf_sm : ContDiffOn ℝ ∞ f (endDomain R)) (v : Coord5) :
    SmoothAsymptoticDecay (α + 1) R (fun x => fderiv ℝ f x v) := by
  intro k
  obtain ⟨C, hC⟩ := hf (k + 1)
  refine ⟨max C 0 * ‖v‖, fun x hx => ?_⟩
  have heq : ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ f y v) x‖ ≤
      ‖iteratedFDeriv ℝ (k + 1) f x‖ * ‖v‖ := by
    let ev : (Coord5 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hev_norm : ‖ev‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun T => by
      simpa [ev, mul_comm] using T.le_opNorm v
    have hcomp : (fun y => fderiv ℝ f y v) = ev ∘ (fderiv ℝ f) := rfl
    have hfd_sm : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
      (hf_sm.fderiv_of_isOpen (isOpen_endDomain R) (m := ∞) (by simp)).contDiffAt
        ((isOpen_endDomain R).mem_nhds hx)
    rw [hcomp, ev.iteratedFDeriv_comp_left hfd_sm (by simp)]
    calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ k (fderiv ℝ f) x)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ = ‖ev‖ * ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
          rw [norm_iteratedFDeriv_fderiv]
      _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (k + 1) f x‖ :=
          mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (k + 1) f x‖ * ‖v‖ := mul_comm _ _
  have hnn : 0 ≤ spatialRadius x ^ (-α - ((k + 1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg (spatialRadius_nonneg x) _
  have hexp : -α - ((k + 1 : ℕ) : ℝ) = -(α + 1) - (k : ℝ) := by push_cast; ring
  calc ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ f y v) x‖
      ≤ ‖iteratedFDeriv ℝ (k + 1) f x‖ * ‖v‖ := heq
    _ ≤ (C * spatialRadius x ^ (-α - ((k + 1 : ℕ) : ℝ))) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg v)
    _ ≤ (max C 0 * spatialRadius x ^ (-α - ((k + 1 : ℕ) : ℝ))) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn) (norm_nonneg v)
    _ = max C 0 * ‖v‖ * spatialRadius x ^ (-(α + 1) - (k : ℝ)) := by rw [hexp]; ring

/-- If `f` is `C^∞` on `endDomain R` (`R ≥ 1`) with `SmoothAsymptoticDecay α R f` (`α ≥ 0`) and
`|f x| ≤ 1 / 2` on `endDomain R`, then `g x := (1 + f x)⁻¹ - 1` is `C^∞` and also satisfies
`SmoothAsymptoticDecay α R g`. Proved by strong induction on `k` via the Leibniz rule on
`(1 + f) * g = -f`. -/
theorem smoothAsymptoticDecay_inv_one_add {α R : ℝ} (hα : 0 ≤ α) (hR : 1 ≤ R)
    {f : Coord5 → ℝ} (hf : SmoothAsymptoticDecay α R f)
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R))
    (hf_half : ∀ x ∈ endDomain R, |f x| ≤ 1 / 2) :
    ContDiffOn ℝ ∞ (fun x => (1 + f x)⁻¹ - 1) (endDomain R) ∧
    SmoothAsymptoticDecay α R (fun x => (1 + f x)⁻¹ - 1) := by
  let g : Coord5 → ℝ := fun x => (1 + f x)⁻¹ - 1
  have h1f_ne : ∀ x ∈ endDomain R, 1 + f x ≠ 0 := fun x hx => by
    have := abs_le.mp (hf_half x hx); linarith
  have h1f_lb : ∀ x ∈ endDomain R, (1 / 2 : ℝ) ≤ |1 + f x| := fun x hx => by
    have := abs_le.mp (hf_half x hx)
    rw [abs_of_nonneg (by linarith)]; linarith
  have hg_sm : ContDiffOn ℝ ∞ g (endDomain R) :=
    ((contDiffOn_const.add hf_sm).inv h1f_ne).sub contDiffOn_const
  refine ⟨hg_sm, ?_⟩
  have hCf : ∀ i, ∃ C ≥ 0, ∀ x ∈ endDomain R,
      ‖iteratedFDeriv ℝ i f x‖ ≤ C * spatialRadius x ^ (-α - (i : ℝ)) := by
    intro i; obtain ⟨C, hC⟩ := hf i
    exact ⟨max C 0, le_max_right _ _, fun x hx =>
      (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (spatialRadius_nonneg x) _))⟩
  choose Cf hCf_nn hCf_bd using hCf
  have hstrong : ∀ k : ℕ, ∃ Cg ≥ 0, ∀ x ∈ endDomain R,
      ‖iteratedFDeriv ℝ k g x‖ ≤ Cg * spatialRadius x ^ (-α - (k : ℝ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | k'
      · refine ⟨2 * Cf 0, by linarith [hCf_nn 0], fun x hx => ?_⟩
        have hrel : (1 + f x) * g x = -f x := by
          dsimp only [g]; field_simp [h1f_ne x hx]; ring
        have hnorm : |1 + f x| * |g x| = |f x| := by
          rw [← abs_mul, hrel, abs_neg]
        have h0 := hCf_bd 0 x hx
        simp only [Nat.cast_zero, sub_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0 ⊢
        have hlb := h1f_lb x hx
        nlinarith [abs_nonneg (g x)]
      · let k := k' + 1
        have hprev : ∀ j ∈ Finset.range k, ∃ C ≥ 0, ∀ x ∈ endDomain R,
            ‖iteratedFDeriv ℝ j g x‖ ≤ C * spatialRadius x ^ (-α - (j : ℝ)) :=
          fun j hj => ih j (Finset.mem_range.mp hj)
        choose Cprev hCprev_nn hCprev_bd using hprev
        let B : ℝ := 2 * (Cf k + ∑ i ∈ Finset.Icc 1 k,
          (k.choose i : ℝ) * Cf i *
            (if hi : k - i ∈ Finset.range k then Cprev (k - i) hi else 0))
        have hB_nn : 0 ≤ B := by
          refine mul_nonneg (by norm_num) (add_nonneg (hCf_nn k) (Finset.sum_nonneg fun i hi => ?_))
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hsub : k - i ∈ Finset.range k := Finset.mem_range.mpr (by omega)
          simp only [hsub, ↓reduceDIte]
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCf_nn i)) (hCprev_nn (k - i) hsub)
        refine ⟨B, hB_nn, fun x hx => ?_⟩
        have hopen := isOpen_endDomain R
        have hnhds := hopen.mem_nhds hx
        have huniq : UniqueDiffOn ℝ (endDomain R) := hopen.uniqueDiffOn
        -- Isolate `(1 + f x) • D^k g x` by differentiating `(1 + f x) * g y = -f y - (f y - f x) * g y`!
        let φ : Coord5 → ℝ := fun y => f y - f x
        have hφ_sm : ContDiffOn ℝ ∞ φ (endDomain R) := hf_sm.sub contDiffOn_const
        have hφ_eq : (fun y => (1 + f x) * g y) =ᶠ[𝓝 x] (fun y => -f y - φ y * g y) := by
          filter_upwards [hnhds] with y hy
          have : (1 + f y) * g y = -f y := by dsimp only [g]; field_simp [h1f_ne y hy]; ring
          dsimp only [φ]; linarith
        have hD_lhs : iteratedFDeriv ℝ k (fun y => (1 + f x) * g y) x =
            (1 + f x) • iteratedFDeriv ℝ k g x := by
          change iteratedFDeriv ℝ k ((1 + f x) • g) x = _
          exact iteratedFDeriv_const_smul_apply ((hg_sm.contDiffAt hnhds).of_le (by simp))
        have hD_rhs : iteratedFDeriv ℝ k (fun y => -f y - φ y * g y) x =
            -(iteratedFDeriv ℝ k f x) - iteratedFDeriv ℝ k (fun y => φ y * g y) x := by
          have h1 : ContDiffAt ℝ k (fun y => -f y) x := ((hf_sm.neg).contDiffAt hnhds).of_le (by simp)
          have h2 : ContDiffAt ℝ k (fun y => φ y * g y) x := ((hφ_sm.mul hg_sm).contDiffAt hnhds).of_le (by simp)
          change iteratedFDeriv ℝ k ((fun y => -f y) - (fun y => φ y * g y)) x = _
          rw [iteratedFDeriv_sub_apply h1 h2]
          change iteratedFDeriv ℝ k (-f) x - _ = _
          rw [iteratedFDeriv_neg_apply]
        have hkey : (1 + f x) • iteratedFDeriv ℝ k g x =
            -(iteratedFDeriv ℝ k f x) - iteratedFDeriv ℝ k (fun y => φ y * g y) x := by
          rw [← hD_lhs, (hφ_eq.iteratedFDeriv ℝ k).eq_of_nhds, hD_rhs]
        have hφg_bd : ‖iteratedFDeriv ℝ k (fun y => φ y * g y) x‖ ≤
            (∑ i ∈ Finset.Icc 1 k, (k.choose i : ℝ) * Cf i *
              (if hi : k - i ∈ Finset.range k then Cprev (k - i) hi else 0)) *
              spatialRadius x ^ (-α - (k : ℝ)) := by
          have hle := norm_iteratedFDerivWithin_mul_le hφ_sm hg_sm huniq hx (n := k) (by simp)
          rw [iteratedFDerivWithin_of_isOpen k hopen hx] at hle
          refine hle.trans ?_
          have hr_split : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
            ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hr_split, Finset.sum_insert (by simp)]
          have h0_term : (k.choose 0 : ℝ) * ‖iteratedFDerivWithin ℝ 0 φ (endDomain R) x‖ *
              ‖iteratedFDerivWithin ℝ (k - 0) g (endDomain R) x‖ = 0 := by
            rw [iteratedFDerivWithin_of_isOpen 0 hopen hx, norm_iteratedFDeriv_zero]
            simp [φ]
          rw [h0_term, zero_add, Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi => ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
          have hsub : k - i ∈ Finset.range k := Finset.mem_range.mpr (by omega)
          simp only [hsub, ↓reduceDIte, iteratedFDerivWithin_of_isOpen i hopen hx,
              iteratedFDerivWithin_of_isOpen (k - i) hopen hx]
          have hDφ : iteratedFDeriv ℝ i φ x = iteratedFDeriv ℝ i f x := by
            have h1 : ContDiffAt ℝ i f x := (hf_sm.contDiffAt hnhds).of_le (by simp)
            have h2 : ContDiffAt ℝ i (fun _ : Coord5 => f x) x := contDiffAt_const
            change iteratedFDeriv ℝ i (f - fun _ => f x) x = _
            rw [iteratedFDeriv_sub_apply h1 h2, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
          rw [hDφ]
          have hr1 : 1 ≤ spatialRadius x := le_trans hR (le_of_lt hx)
          have hr_pos : 0 < spatialRadius x := lt_of_lt_of_le zero_lt_one hr1
          have hexp : spatialRadius x ^ (-α - (i : ℝ)) * spatialRadius x ^ (-α - ((k - i : ℕ) : ℝ)) ≤
              spatialRadius x ^ (-α - (k : ℝ)) := by
            rw [← Real.rpow_add hr_pos]
            apply Real.rpow_le_rpow_of_exponent_le hr1
            have hki : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub hik
            linarith
          have h1 := hCf_bd i x hx
          have h2 := hCprev_bd (k - i) hsub x hx
          have hmul : ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
              (Cf i * Cprev (k - i) hsub) * spatialRadius x ^ (-α - (k : ℝ)) := by
            calc ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
                ≤ (Cf i * spatialRadius x ^ (-α - (i : ℝ))) *
                  (Cprev (k - i) hsub * spatialRadius x ^ (-α - ((k - i : ℕ) : ℝ))) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hCf_nn i) (Real.rpow_nonneg hr_pos.le _))
              _ = (Cf i * Cprev (k - i) hsub) *
                  (spatialRadius x ^ (-α - (i : ℝ)) * spatialRadius x ^ (-α - ((k - i : ℕ) : ℝ))) := by ring
              _ ≤ (Cf i * Cprev (k - i) hsub) * spatialRadius x ^ (-α - (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left hexp (mul_nonneg (hCf_nn i) (hCprev_nn (k - i) hsub))
          calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
              = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖) := by ring
            _ ≤ (k.choose i : ℝ) * ((Cf i * Cprev (k - i) hsub) * spatialRadius x ^ (-α - (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
            _ = (k.choose i : ℝ) * Cf i * Cprev (k - i) hsub * spatialRadius x ^ (-α - (k : ℝ)) := by ring
        have hnorm_key : |1 + f x| * ‖iteratedFDeriv ℝ k g x‖ ≤
            ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k (fun y => φ y * g y) x‖ := by
          calc |1 + f x| * ‖iteratedFDeriv ℝ k g x‖
              = ‖(1 + f x) • iteratedFDeriv ℝ k g x‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ = ‖-(iteratedFDeriv ℝ k f x) - iteratedFDeriv ℝ k (fun y => φ y * g y) x‖ := by rw [hkey]
            _ ≤ ‖-(iteratedFDeriv ℝ k f x)‖ + ‖iteratedFDeriv ℝ k (fun y => φ y * g y) x‖ := norm_sub_le _ _
            _ = ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k (fun y => φ y * g y) x‖ := by rw [norm_neg]
        have hlb := h1f_lb x hx
        have hfk := hCf_bd k x hx
        have htot : |1 + f x| * ‖iteratedFDeriv ℝ k g x‖ ≤ (B / 2) * spatialRadius x ^ (-α - (k : ℝ)) := by
          have : B / 2 = Cf k + ∑ i ∈ Finset.Icc 1 k, (k.choose i : ℝ) * Cf i *
              (if hi : k - i ∈ Finset.range k then Cprev (k - i) hi else 0) := by dsimp only [B]; ring
          rw [this, add_mul]
          exact hnorm_key.trans (add_le_add hfk hφg_bd)
        nlinarith [norm_nonneg (iteratedFDeriv ℝ k g x)]
  intro k
  obtain ⟨Cg, _, hCg⟩ := hstrong k
  exact ⟨Cg, hCg⟩

/-- `SmoothAsymptoticDecay` of a conic homogeneous function on an open cone `W ⊆ {r > 0}`:
used to bound `(x 1 ^ 2 + x 2 ^ 2)⁻¹` on `{x | r x ^ 2 / 3 < x 1 ^ 2 + x 2 ^ 2}`. -/
theorem norm_iteratedFDeriv_inv_pSq_cone {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∃ C : ℝ, ∀ x : Coord5, R < spatialRadius x →
      spatialRadius x ^ 2 / 3 < x 1 ^ 2 + x 2 ^ 2 →
      ‖iteratedFDeriv ℝ k (fun y : Coord5 => (y 1 ^ 2 + y 2 ^ 2)⁻¹) x‖ ≤
        C * spatialRadius x ^ (-(2 : ℝ) - (k : ℝ)) := by
  let f : Coord5 → ℝ := fun y => (y 1 ^ 2 + y 2 ^ 2)⁻¹
  let U : Set Coord5 := {y : Coord5 | 0 < y 1 ^ 2 + y 2 ^ 2}
  have hU_open : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hf_sm : ContDiffOn ℝ ∞ f U := by
    refine ContDiffOn.inv ?_ (fun y hy => ne_of_gt hy)
    have hp1 : ContDiff ℝ ∞ (fun y : Coord5 => y 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun y : Coord5 => y 2) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).contDiff
    exact ((hp1.pow 2).add (hp2.pow 2)).contDiffOn
  let K : Set Coord5 := {u : Coord5 | u 0 = 0 ∧ spatialRadius u = 1 ∧ 1 / 3 ≤ u 1 ^ 2 + u 2 ^ 2}
  have hK_compact : IsCompact K := by
    have hclosed : IsClosed K :=
      (isClosed_eq (continuous_apply 0) continuous_const).inter
        ((isClosed_eq continuous_spatialRadius continuous_const).inter
          (isClosed_le continuous_const (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2))))
    have hbdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun u hu => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq := spatialRadius_sq u
      rw [hu.2.1, one_pow] at hsq
      fin_cases i
      · simp [hu.1]
      · change |u 1| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · change |u 2| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · change |u 3| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      · change |u 4| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hK_sub : K ⊆ U := fun u hu => by show 0 < u 1 ^ 2 + u 2 ^ 2; linarith [hu.2.2]
  have hcont : ContinuousOn (fun u => ‖iteratedFDeriv ℝ k f u‖) K := by
    have hcont_d := (hf_sm.continuousOn_iteratedFDerivWithin (m := k) (by simp)
      hU_open.uniqueDiffOn).mono hK_sub
    refine (continuous_norm.comp_continuousOn hcont_d).congr fun u hu => ?_
    change ‖iteratedFDeriv ℝ k f u‖ = ‖iteratedFDerivWithin ℝ k f U u‖
    rw [iteratedFDerivWithin_of_isOpen k hU_open (hK_sub hu)]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ u ∈ K, ‖iteratedFDeriv ℝ k f u‖ ≤ C := by
    have hne : K.Nonempty := ⟨![0, 1, 0, 0, 0], by
      refine ⟨rfl, ?_, by norm_num⟩
      unfold spatialRadius; norm_num⟩
    obtain ⟨u₀, _, hu₀⟩ := hK_compact.exists_isMaxOn hne hcont
    exact ⟨‖iteratedFDeriv ℝ k f u₀‖, fun u hu => hu₀ hu⟩
  refine ⟨C, fun x hx hcone => ?_⟩
  have hrx : 0 < spatialRadius x := lt_trans hR hx
  let t : ℝ := spatialRadius x
  let y : Coord5 := timeShift5 (-x 0) x
  let u : Coord5 := t⁻¹ • y
  have hy_r : spatialRadius y = t := spatialRadius_timeShift5 (-x 0) x
  have hy0 : y 0 = 0 := by simp [y, timeShift5]
  have hu_mem : u ∈ K := by
    refine ⟨by simp [u, hy0], ?_, ?_⟩
    · unfold spatialRadius
      have hsum : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 =
          (t⁻¹) ^ 2 * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2) := by
        simp [u]; ring
      rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hrx.le)]
      change t⁻¹ * spatialRadius y = 1
      rw [hy_r, inv_mul_cancel₀ hrx.ne']
    · have h1 : u 1 ^ 2 + u 2 ^ 2 = (x 1 ^ 2 + x 2 ^ 2) / t ^ 2 := by
        simp only [u, y, timeShift5, Pi.smul_apply, Pi.add_apply, Pi.single_apply,
          Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
        field_simp [hrx.ne']
      rw [h1, le_div_iff₀ (sq_pos_of_pos hrx)]
      linarith
  have hshift_eq : iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k f y := by
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) k (x 0 • Pi.single (0 : Fin 5) (1 : ℝ)) y
    have hyx : y + x 0 • Pi.single (0 : Fin 5) (1 : ℝ) = x := by
      ext i; fin_cases i <;> simp [y, timeShift5]
    rw [hyx] at h1
    have h2 : (fun z => f (z + x 0 • Pi.single (0 : Fin 5) (1 : ℝ))) = f := by
      ext z; simp [f]
    rw [h2] at h1; exact h1.symm
  -- Homogeneity: `f (t • z) = t⁻¹ ^ 2 * f z` around `u`, so `‖D^k f (t • u)‖ = t^(-2 - k) * ‖D^k f u‖`
  have hty : t • u = y := by
    change t • (t⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hrx.ne', one_smul]
  have hscale_ev : (fun z => f (t • z)) =ᶠ[𝓝 u] (fun z => t ^ (-(2 : ℝ)) * f z) := by
    filter_upwards [hU_open.mem_nhds (hK_sub hu_mem)] with z _
    simp only [f, Pi.smul_apply, smul_eq_mul]
    rw [show (t * z 1) ^ 2 + (t * z 2) ^ 2 = t ^ 2 * (z 1 ^ 2 + z 2 ^ 2) by ring,
        mul_inv, Real.rpow_neg hrx.le, Real.rpow_two]
  have hcomp_deriv : iteratedFDeriv ℝ k (fun z => f (t • z)) u =
      (t ^ k) • iteratedFDeriv ℝ k f y := by
    let scaleCLE : Coord5 ≃L[ℝ] Coord5 :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun z => t • z
          invFun := fun z => t⁻¹ • z
          left_inv := fun z => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hrx.ne', one_smul]
          right_inv := fun z => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hrx.ne', one_smul]
          map_add' := fun a b => smul_add t a b
          map_smul' := fun c a => smul_comm t c a }
    have hy_mem : scaleCLE u ∈ U := by
      change t • u ∈ U; rw [hty]; show 0 < y 1 ^ 2 + y 2 ^ 2
      have : y 1 ^ 2 + y 2 ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by simp [y, timeShift5]
      rw [this]; linarith [sq_pos_of_pos hrx]
    have hpre_open : IsOpen (scaleCLE ⁻¹' U) := hU_open.preimage scaleCLE.continuous
    have hsc := scaleCLE.iteratedFDerivWithin_comp_right f hU_open.uniqueDiffOn hy_mem k
    rw [iteratedFDerivWithin_of_isOpen k hpre_open hy_mem,
        iteratedFDerivWithin_of_isOpen k hU_open hy_mem] at hsc
    change iteratedFDeriv ℝ k (f ∘ scaleCLE) u = (t ^ k) • iteratedFDeriv ℝ k f y
    rw [hsc]
    have hsu : scaleCLE u = y := hty
    rw [hsu]
    ext m
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      _root_.smul_apply, ContinuousLinearEquiv.coe_coe, scaleCLE,
      LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrhs_deriv : iteratedFDeriv ℝ k (fun z => t ^ (-(2 : ℝ)) * f z) u =
      t ^ (-(2 : ℝ)) • iteratedFDeriv ℝ k f u := by
    change iteratedFDeriv ℝ k (t ^ (-(2 : ℝ)) • f) u = _
    exact iteratedFDeriv_const_smul_apply ((hf_sm.contDiffAt (hU_open.mem_nhds (hK_sub hu_mem))).of_le (by simp))
  have heq_d : (t ^ k) • iteratedFDeriv ℝ k f y = t ^ (-(2 : ℝ)) • iteratedFDeriv ℝ k f u := by
    rw [← hcomp_deriv, (hscale_ev.iteratedFDeriv ℝ k).eq_of_nhds, hrhs_deriv]
  have hnorm_y : ‖iteratedFDeriv ℝ k f y‖ = t ^ (-(2 : ℝ) - (k : ℝ)) * ‖iteratedFDeriv ℝ k f u‖ := by
    have h := congrArg norm heq_d
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hrx.le k),
        Real.norm_of_nonneg (Real.rpow_nonneg hrx.le _)] at h
    have htk_pos : 0 < t ^ k := pow_pos hrx k
    have hpow : t ^ (-(2 : ℝ)) / t ^ k = t ^ (-(2 : ℝ) - (k : ℝ)) := by
      rw [← Real.rpow_natCast t k, ← Real.rpow_sub hrx]
    calc ‖iteratedFDeriv ℝ k f y‖
        = (t ^ k * ‖iteratedFDeriv ℝ k f y‖) / t ^ k := by field_simp [htk_pos.ne']
      _ = (t ^ (-(2 : ℝ)) * ‖iteratedFDeriv ℝ k f u‖) / t ^ k := by rw [h]
      _ = (t ^ (-(2 : ℝ)) / t ^ k) * ‖iteratedFDeriv ℝ k f u‖ := by ring
      _ = t ^ (-(2 : ℝ) - (k : ℝ)) * ‖iteratedFDeriv ℝ k f u‖ := by rw [hpow]
  rw [hshift_eq, hnorm_y]
  calc t ^ (-(2 : ℝ) - (k : ℝ)) * ‖iteratedFDeriv ℝ k f u‖
      ≤ t ^ (-(2 : ℝ) - (k : ℝ)) * C :=
        mul_le_mul_of_nonneg_left (hC u hu_mem) (Real.rpow_nonneg hrx.le _)
    _ = C * spatialRadius x ^ (-(2 : ℝ) - (k : ℝ)) := mul_comm _ _

/-! ## Section 2: Parametric `[0, 1]`-Integral Smoothness & `SO(2)`-Invariant Division `divP2` / `divQ2` -/

/-- If `F : H → ℝ → E` is `C^∞` jointly on `U ×ˢ Set.univ` (for an open `U ⊆ H` in a proper normed
space `H` and Banach space `E`), then `x ↦ ∫ t in (0:ℝ)..1, F x t` is `C^∞` on `U` and its `k`-th
Fréchet derivative commutes with the integral. -/
theorem intervalIntegral_contDiffOn_and_norm_le
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set H} (hU : IsOpen U) {F : H → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (fun p : H × ℝ => F p.1 p.2) (U ×ˢ (Set.univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, F x t) U ∧
    ∀ (k : ℕ) (x : H), x ∈ U →
      iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, F y t) x =
        ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ k (fun y => F y t) x := by
  -- Helper: first derivative of `x ↦ ∫ t in 0..1, G x t` for ANY smooth `G : H → ℝ → E'`
  have hfirst : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
      {G : H → ℝ → E'},
      ContDiffOn ℝ ∞ (fun p : H × ℝ => G p.1 p.2) (U ×ˢ (Set.univ : Set ℝ)) →
      ContDiffOn ℝ ∞ (fun p : H × ℝ => fderiv ℝ (fun y => G y p.2) p.1) (U ×ˢ (Set.univ : Set ℝ)) ∧
      ∀ x ∈ U, HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, G y t)
        (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => G y t) x) x := by
    intro E' _ _ _ G hG
    let G' : H → ℝ → (H →L[ℝ] E') := fun x t => fderiv ℝ (fun y => G y t) x
    have hG'_sm : ContDiffOn ℝ ∞ (fun p : H × ℝ => G' p.1 p.2) (U ×ˢ (Set.univ : Set ℝ)) := by
      let incl : H →L[ℝ] (H × ℝ) := ContinuousLinearMap.inl ℝ H ℝ
      let post : ((H × ℝ) →L[ℝ] E') →L[ℝ] (H →L[ℝ] E') :=
        (ContinuousLinearMap.compL ℝ H (H × ℝ) E').flip incl
      have hfd_sm : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : H × ℝ => G p.1 p.2))
          (U ×ˢ (Set.univ : Set ℝ)) :=
        (hG.fderiv_of_isOpen (hU.prod isOpen_univ) (m := ∞) (by simp))
      have heq : Set.EqOn (fun p : H × ℝ => G' p.1 p.2)
          (post ∘ fderiv ℝ (fun p : H × ℝ => G p.1 p.2)) (U ×ˢ (Set.univ : Set ℝ)) := by
        intro p hp
        have hd : DifferentiableAt ℝ (fun q : H × ℝ => G q.1 q.2) p :=
          (hG.contDiffAt ((hU.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)
        have h1 : HasFDerivAt (fun y : H => (y, p.2)) incl p.1 :=
          (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
        exact (hd.hasFDerivAt.comp p.1 h1).fderiv
      exact (post.contDiff.comp_contDiffOn hfd_sm).congr heq
    refine ⟨hG'_sm, fun x hx => ?_⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU x hx
    let B : Set H := Metric.closedBall x (δ / 2)
    have hB_sub : B ⊆ U := fun y hy => hδ_sub (Metric.closedBall_subset_ball (by linarith) hy)
    have hK_comp : IsCompact (B ×ˢ Set.Icc (0 : ℝ) 1) :=
      (isCompact_closedBall x (δ / 2)).prod isCompact_Icc
    have hG'_cont : ContinuousOn (fun p : H × ℝ => G' p.1 p.2) (B ×ˢ Set.Icc (0 : ℝ) 1) :=
      hG'_sm.continuousOn.mono (Set.prod_mono hB_sub (Set.subset_univ _))
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG'_cont
    have hG_cont : ContinuousOn (fun p : H × ℝ => G p.1 p.2) (B ×ˢ Set.Icc (0 : ℝ) 1) :=
      hG.continuousOn.mono (Set.prod_mono hB_sub (Set.subset_univ _))
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (H := H) (E := E') (F := G) (F' := G')
      (s := B) (bound := fun _ : ℝ => max M 0)
      (Metric.closedBall_mem_nhds x (half_pos hδ_pos)) ?_ ?_ ?_ ?_
      (intervalIntegrable_const (μ := volume)) ?_
    · filter_upwards [Metric.closedBall_mem_nhds x (half_pos hδ_pos)] with y hy
      have hc : ContinuousOn (fun t => G y t) (Set.Icc 0 1) :=
        hG_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hy, ht⟩)
      rw [Set.uIoc_of_le zero_le_one]
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · have hc : ContinuousOn (fun t => G x t) (Set.Icc 0 1) :=
        hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨Metric.mem_closedBall_self (half_pos hδ_pos).le, ht⟩)
      exact hc.intervalIntegrable_of_Icc zero_le_one
    · have hc : ContinuousOn (fun t => G' x t) (Set.Icc 0 1) :=
        hG'_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨Metric.mem_closedBall_self (half_pos hδ_pos).le, ht⟩)
      rw [Set.uIoc_of_le zero_le_one]
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Filter.Eventually.of_forall fun t ht => fun y hy => ?_
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
      exact (hM (y, t) ⟨hy, ht'⟩).trans (le_max_left _ _)
    · refine Filter.Eventually.of_forall fun t _ => fun y hy => ?_
      have hd : DifferentiableAt ℝ (fun q : H × ℝ => G q.1 q.2) (y, t) :=
        (hG.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hB_sub hy, trivial⟩)).differentiableAt (by simp)
      have h1 : DifferentiableAt ℝ (fun z : H => (z, t)) y :=
        differentiableAt_id.prodMk (differentiableAt_const t)
      exact (hd.comp y h1).hasFDerivAt
  -- Prove the `k`-th derivative formula + `ContDiffOn ℝ k` by induction over ALL Banach spaces `E'`!
  have hind : ∀ (k : ℕ) {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
      {G : H → ℝ → E'},
      ContDiffOn ℝ ∞ (fun p : H × ℝ => G p.1 p.2) (U ×ˢ (Set.univ : Set ℝ)) →
      ContDiffOn ℝ k (fun x => ∫ t in (0 : ℝ)..1, G x t) U ∧
      ∀ x ∈ U, iteratedFDeriv ℝ k (fun y => ∫ t in (0 : ℝ)..1, G y t) x =
        ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ k (fun y => G y t) x := by
    intro k
    induction k with
    | zero =>
      intro E' _ _ _ G hG
      have hcont : ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, G x t) U := fun x hx =>
        ((hfirst hG).2 x hx).continuousAt.continuousWithinAt
      refine ⟨contDiffOn_zero.mpr hcont, fun x hx => ?_⟩
      -- At `k = 0`, `iteratedFDeriv ℝ 0 f x = continuousMultilinearCurryFin0.symm (f x)`
      let e0 : E' →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => H) E' :=
        (continuousMultilinearCurryFin0 ℝ H E').symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hG_int : IntervalIntegrable (fun t => G x t) volume (0 : ℝ) 1 := by
        have hc : ContinuousOn (fun t => G x t) (Set.Icc 0 1) :=
          hG.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun t _ => ⟨hx, trivial⟩)
        exact hc.intervalIntegrable_of_Icc zero_le_one
      have h0_eq : ∀ f : H → E', iteratedFDeriv ℝ 0 f x = e0 (f x) := fun f => by ext m; rfl
      rw [h0_eq, show (fun t => iteratedFDeriv ℝ 0 (fun y => G y t) x) = (fun t => e0 (G x t)) from
        funext fun t => h0_eq (fun y => G y t)]
      exact (e0.intervalIntegral_comp_comm hG_int).symm
    | succ k ih =>
      intro E' _ _ _ G hG
      let G' : H → ℝ → (H →L[ℝ] E') := fun x t => fderiv ℝ (fun y => G y t) x
      obtain ⟨hG'_sm, hfd_at⟩ := hfirst hG
      -- Apply the induction hypothesis `ih` to `G'`!
      obtain ⟨hG'_cd, hG'_iter⟩ := ih (G := G') hG'_sm
      have hfd_eq : Set.EqOn (fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, G y t))
          (fun x => ∫ t in (0 : ℝ)..1, G' x t) U := fun x hx => (hfd_at x hx).fderiv
      have hdiff_on : DifferentiableOn ℝ (fun y => ∫ t in (0 : ℝ)..1, G y t) U :=
        fun x hx => (hfd_at x hx).differentiableAt.differentiableWithinAt
      have hcd_succ : ContDiffOn ℝ (k + 1 : ℕ) (fun y => ∫ t in (0 : ℝ)..1, G y t) U := by
        rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast]
        rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
        exact ⟨hdiff_on, fun h => by simp at h, hG'_cd.congr hfd_eq⟩
      refine ⟨hcd_succ, fun x hx => ?_⟩
      -- `iteratedFDeriv (k + 1) f x` is `curryRight` of `iteratedFDeriv k (fderiv f) x`!
      let eR : ContinuousMultilinearMap ℝ (fun _ : Fin k => H) (H →L[ℝ] E') →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => H) E' :=
        (continuousMultilinearCurryRightEquiv' ℝ k H E').symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hcur_lhs : iteratedFDeriv ℝ (k + 1) (fun y => ∫ t in (0 : ℝ)..1, G y t) x =
          eR (iteratedFDeriv ℝ k (fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, G y t)) x) :=
        iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ)
          (f := fun y => ∫ t in (0 : ℝ)..1, G y t) (n := k) (x := x)
      have hcur_rhs : ∀ t : ℝ, iteratedFDeriv ℝ (k + 1) (fun y => G y t) x =
          eR (iteratedFDeriv ℝ k (fun y => G' y t) x) := fun t =>
        iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := fun y => G y t) (n := k) (x := x)
      have hev_fd : Filter.EventuallyEq (𝓝 x) (fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, G y t))
          (fun y => ∫ t in (0 : ℝ)..1, G' y t) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hfd_eq⟩
      have hG'_iter_int : IntervalIntegrable (fun t => iteratedFDeriv ℝ k (fun y => G' y t) x)
          volume (0 : ℝ) 1 := by
        have hc : ContinuousOn (fun t => iteratedFDeriv ℝ k (fun y => G' y t) x) (Set.Icc 0 1) := by
          let incl : H →L[ℝ] (H × ℝ) := ContinuousLinearMap.inl ℝ H ℝ
          let pull : ContinuousMultilinearMap ℝ (fun _ : Fin k => H × ℝ) (H →L[ℝ] E') →L[ℝ]
              ContinuousMultilinearMap ℝ (fun _ : Fin k => H) (H →L[ℝ] E') :=
            ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => incl)
          have hiter_cont : ContinuousOn
              (fun p : H × ℝ => iteratedFDeriv ℝ k (fun q : H × ℝ => G' q.1 q.2) p)
              (U ×ˢ (Set.univ : Set ℝ)) := by
            have hc_w := hG'_sm.continuousOn_iteratedFDerivWithin (m := k) (by simp)
              (hU.prod isOpen_univ).uniqueDiffOn
            refine hc_w.congr fun p hp => ?_
            exact (iteratedFDerivWithin_of_isOpen k (hU.prod isOpen_univ) hp).symm
          have hcomp_c : ContinuousOn
              (fun t : ℝ => pull (iteratedFDeriv ℝ k (fun q : H × ℝ => G' q.1 q.2) (x, t)))
              (Set.Icc 0 1) :=
            pull.continuous.comp_continuousOn
              (hiter_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hx, trivial⟩))
          refine hcomp_c.congr fun t _ => ?_
          let f₁ : H × ℝ → (H →L[ℝ] E') := fun q => G' q.1 (q.2 + t)
          have hf₁_sm : ContDiffOn ℝ ∞ f₁ (U ×ˢ (Set.univ : Set ℝ)) :=
            hG'_sm.comp (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const))
              (fun p hp => ⟨hp.1, trivial⟩)
          have hpre : incl ⁻¹' (U ×ˢ (Set.univ : Set ℝ)) = U := by ext y; simp [incl]
          have hlin := incl.iteratedFDerivWithin_comp_right (s := U ×ˢ (Set.univ : Set ℝ)) (x := x)
            hf₁_sm (hU.prod isOpen_univ).uniqueDiffOn
            (by rw [hpre]; exact hU.uniqueDiffOn) (by simp [incl, hx]) (i := k) (by simp)
          rw [hpre, iteratedFDerivWithin_of_isOpen k hU hx,
              iteratedFDerivWithin_of_isOpen k (hU.prod isOpen_univ) (by simp [incl, hx])] at hlin
          have hadd := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun q : H × ℝ => G' q.1 q.2) k (0, t) (incl x)
          have hf₁_eq : f₁ = fun q : H × ℝ => (fun r : H × ℝ => G' r.1 r.2) (q + (0, t)) := by
            ext q; simp [f₁]
          have hpt : incl x + (0, t) = (x, t) := by ext <;> simp [incl]
          have hf₁_comp : (f₁ ∘ incl) = (fun y => G' y t) := by ext y; simp [f₁, incl]
          rw [hf₁_comp, hf₁_eq, hadd, hpt] at hlin
          exact hlin
        exact hc.intervalIntegrable_of_Icc zero_le_one
      rw [hcur_lhs, (hev_fd.iteratedFDeriv ℝ k).eq_of_nhds, hG'_iter x hx,
          ← eR.intervalIntegral_comp_comm hG'_iter_int]
      simp_rw [hcur_rhs]
  refine ⟨contDiffOn_infty.mpr fun k => (hind k hF).1, fun k x hx => (hind k hF).2 x hx⟩

/-- Scaling of the `(1, 2)` plane by `t : ℝ`: `scaleP t x = ![x 0, t * x 1, t * x 2, x 3, x 4]`. -/
def scaleP (t : ℝ) : Coord5 →L[ℝ] Coord5 :=
  ({ toFun := fun x => ![x 0, t * x 1, t * x 2, x 3, x 4]
     map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring } : Coord5 →ₗ[ℝ] Coord5).toContinuousLinearMap

theorem scaleP_opNorm_le {t : ℝ} (ht : |t| ≤ 1) : ‖scaleP t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i; fin_cases i
    · exact norm_le_pi_norm x 0
    · change |t * x 1| ≤ ‖x‖
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans
        (by rw [one_mul]; exact norm_le_pi_norm x 1)
    · change |t * x 2| ≤ ‖x‖
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans
        (by rw [one_mul]; exact norm_le_pi_norm x 2)
    · exact norm_le_pi_norm x 3
    · exact norm_le_pi_norm x 4

theorem spatialRadius_scaleP_ge_q0 (t : ℝ) (x : Coord5) :
    Real.sqrt (x 3 ^ 2 + x 4 ^ 2) ≤ spatialRadius (scaleP t x) := by
  unfold spatialRadius
  apply Real.sqrt_le_sqrt
  simp only [scaleP, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (t * x 1), sq_nonneg (t * x 2)]

/-- 2D Laplacian in the `(1, 2)` plane: `Δ₁₂ f x = ∂₁₁ f x + ∂₂₂ f x`. -/
def laplacian12 (f : Coord5 → ℝ) (x : Coord5) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 1 1)) x (Pi.single 1 1) +
  fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 2 1)) x (Pi.single 2 1)

theorem laplacian12_contDiffOn {U : Set Coord5} (hU : IsOpen U) {f : Coord5 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (laplacian12 f) U := by
  have hpart : ∀ i : Fin 5, ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (Pi.single i 1)) U := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hU (by simp))
  have hpart2 : ∀ i : Fin 5, ContDiffOn ℝ ∞
      (fun x => fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single i 1)) U := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn
      ((hpart i).fderiv_of_isOpen hU (by simp))
  exact (hpart2 1).add (hpart2 2)

theorem laplacian12_decay {α R : ℝ} {f : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R f) (hf_sm : ContDiffOn ℝ ∞ f (endDomain R)) :
    SmoothAsymptoticDecay (α + 2) R (laplacian12 f) := by
  have hpart : ∀ i : Fin 5, ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (Pi.single i 1)) (endDomain R) := fun i => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) (endDomain R) :=
      hf_sm.fderiv_of_isOpen (isOpen_endDomain R) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Coord5)).contDiff.comp_contDiffOn hfd
  have hpart2 : ∀ i : Fin 5, ContDiffOn ℝ ∞
      (fun x => fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single i 1)) (endDomain R) := fun i => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1))) (endDomain R) :=
      (hpart i).fderiv_of_isOpen (isOpen_endDomain R) (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Coord5)).contDiff.comp_contDiffOn hfd
  have h1 : SmoothAsymptoticDecay (α + 2) R
      (fun x => fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 1 1)) x (Pi.single 1 1)) := by
    simpa [add_assoc, one_add_one_eq_two] using
      smoothAsymptoticDecay_fderiv_apply
        (smoothAsymptoticDecay_fderiv_apply hf hf_sm (Pi.single 1 1)) (hpart 1) (Pi.single 1 1)
  have h2 : SmoothAsymptoticDecay (α + 2) R
      (fun x => fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 2 1)) x (Pi.single 2 1)) := by
    simpa [add_assoc, one_add_one_eq_two] using
      smoothAsymptoticDecay_fderiv_apply
        (smoothAsymptoticDecay_fderiv_apply hf hf_sm (Pi.single 2 1)) (hpart 2) (Pi.single 2 1)
  exact smoothAsymptoticDecay_add h1 h2 (hpart2 1) (hpart2 2)

/-- Rotation invariance of `laplacian12`: for any `θ₁, θ₂`, if `f` is `axialRot5`-invariant
around `x`, then `laplacian12 f (axialRot5 θ₁ θ₂ x) = laplacian12 f x`. -/
theorem laplacian12_axialRot5 {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ endDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (θ₁ θ₂ : ℝ) {x : Coord5} (hx : x ∈ endDomain R) :
    laplacian12 f (axialRot5 θ₁ θ₂ x) = laplacian12 f x := by
  let A : Coord5 →L[ℝ] Coord5 := (axialRot5CLM θ₁ θ₂).toContinuousLinearMap
  have hinv_ev : (fun y => f (A y)) =ᶠ[𝓝 x] f := by
    filter_upwards [(isOpen_endDomain R).mem_nhds hx] with y hy
    exact hf_ax θ₁ θ₂ y hy
  have hfx : ContDiffAt ℝ 2 f (A x) := by
    have hAx : A x ∈ endDomain R := by
      show R < spatialRadius (axialRot5 θ₁ θ₂ x)
      rw [spatialRadius_axialRot5]; exact hx
    exact (hf_sm.contDiffAt ((isOpen_endDomain R).mem_nhds hAx)).of_le (by simp)
  have h1st : ∀ u : Coord5,
      (fun y => fderiv ℝ f y u) =ᶠ[𝓝 x] (fun y => fderiv ℝ f (A y) (A u)) := fun u => by
    filter_upwards [(isOpen_endDomain R).mem_nhds hx] with y hy
    have hAy : A y ∈ endDomain R := by
      show R < spatialRadius (axialRot5 θ₁ θ₂ y); rw [spatialRadius_axialRot5]; exact hy
    have hd : DifferentiableAt ℝ f (A y) :=
      (hf_sm.contDiffAt ((isOpen_endDomain R).mem_nhds hAy)).differentiableAt (by simp)
    have hinv_y : (fun z => f (A z)) =ᶠ[𝓝 y] f := by
      filter_upwards [(isOpen_endDomain R).mem_nhds hy] with z hz
      exact hf_ax θ₁ θ₂ z hz
    have hcomp := (hd.hasFDerivAt.comp y A.hasFDerivAt).fderiv
    change fderiv ℝ (fun z => f (A z)) y = fderiv ℝ f (A y) ∘L A at hcomp
    rw [hinv_y.fderiv_eq] at hcomp
    exact congrArg (fun T : Coord5 →L[ℝ] ℝ => T u) hcomp
  have h2nd : ∀ u v : Coord5,
      fderiv ℝ (fun y => fderiv ℝ f y u) x v =
        fderiv ℝ (fun y => fderiv ℝ f y (A u)) (A x) (A v) := fun u v => by
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (A u)) (A x) := by
      have hAx : A x ∈ endDomain R := by
        show R < spatialRadius (axialRot5 θ₁ θ₂ x); rw [spatialRadius_axialRot5]; exact hx
      have hsm1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (A u)) (endDomain R) :=
        (ContinuousLinearMap.apply ℝ ℝ (A u)).contDiff.comp_contDiffOn
          (hf_sm.fderiv_of_isOpen (isOpen_endDomain R) (m := ∞) (by simp))
      exact (hsm1.contDiffAt ((isOpen_endDomain R).mem_nhds hAx)).differentiableAt (by simp)
    have hcomp := (hd2.hasFDerivAt.comp x A.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => fderiv ℝ f (A y) (A u)) x = _ at hcomp
    rw [(h1st u).symm.fderiv_eq] at hcomp
    exact congrArg (fun T : Coord5 →L[ℝ] ℝ => T v) hcomp
  -- Express `A e₁ = cos θ₁ e₁ + sin θ₁ e₂`, `A e₂ = -sin θ₁ e₁ + cos θ₁ e₂`
  let e1 : Coord5 := Pi.single 1 1
  let e2 : Coord5 := Pi.single 2 1
  have hAe1 : A e1 = Real.cos θ₁ • e1 + Real.sin θ₁ • e2 := by
    ext i; fin_cases i <;> simp [A, axialRot5CLM, axialRot5, e1, e2]
  have hAe2 : A e2 = (-Real.sin θ₁) • e1 + Real.cos θ₁ • e2 := by
    ext i; fin_cases i <;> simp [A, axialRot5CLM, axialRot5, e1, e2]
  have hlin_u : ∀ (c₁ c₂ : ℝ) (v : Coord5),
      fderiv ℝ (fun y => fderiv ℝ f y (c₁ • e1 + c₂ • e2)) (A x) v =
        c₁ * fderiv ℝ (fun y => fderiv ℝ f y e1) (A x) v +
        c₂ * fderiv ℝ (fun y => fderiv ℝ f y e2) (A x) v := fun c₁ c₂ v => by
    have hAx : A x ∈ endDomain R := by
      show R < spatialRadius (axialRot5 θ₁ θ₂ x); rw [spatialRadius_axialRot5]; exact hx
    have hsm_e : ∀ w : Coord5, DifferentiableAt ℝ (fun y => fderiv ℝ f y w) (A x) := fun w =>
      (((ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp_contDiffOn
        (hf_sm.fderiv_of_isOpen (isOpen_endDomain R) (m := ∞) (by simp))).contDiffAt
        ((isOpen_endDomain R).mem_nhds hAx)).differentiableAt (by simp)
    have hfun : (fun y => fderiv ℝ f y (c₁ • e1 + c₂ • e2)) =
        (fun y => c₁ * fderiv ℝ f y e1 + c₂ * fderiv ℝ f y e2) := by
      funext y; simp [map_add, map_smul, smul_eq_mul]
    rw [hfun]
    have hfd := ((hsm_e e1).hasFDerivAt.const_mul c₁).fun_add ((hsm_e e2).hasFDerivAt.const_mul c₂)
    rw [hfd.fderiv]; simp [smul_eq_mul]
  -- Schwarz symmetry of second partial derivatives at `A x`
  have hsym12 : fderiv ℝ (fun y => fderiv ℝ f y e1) (A x) e2 =
      fderiv ℝ (fun y => fderiv ℝ f y e2) (A x) e1 := by
    have hAx : A x ∈ endDomain R := by
      show R < spatialRadius (axialRot5 θ₁ θ₂ x); rw [spatialRadius_axialRot5]; exact hx
    have h2at : ContDiffAt ℝ 2 f (A x) :=
      (hf_sm.contDiffAt ((isOpen_endDomain R).mem_nhds hAx)).of_le (by simp)
    have hsym := h2at.isSymmSndFDerivAt (by simp) e1 e2
    have hfd_eval : ∀ u v : Coord5,
        fderiv ℝ (fderiv ℝ f) (A x) v u = fderiv ℝ (fun y => fderiv ℝ f y u) (A x) v := fun u v => by
      have hd : DifferentiableAt ℝ (fderiv ℝ f) (A x) :=
        ((hf_sm.fderiv_of_isOpen (isOpen_endDomain R) (m := ∞) (by simp)).contDiffAt
          ((isOpen_endDomain R).mem_nhds hAx)).differentiableAt (by simp)
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp (A x) hd.hasFDerivAt).fderiv
      exact (congrArg (fun T : Coord5 →L[ℝ] ℝ => T v) hcomp).symm
    rw [← hfd_eval e1 e2, ← hfd_eval e2 e1, hsym]
  unfold laplacian12
  change fderiv ℝ (fun y => fderiv ℝ f y e1) (A x) e1 +
      fderiv ℝ (fun y => fderiv ℝ f y e2) (A x) e2 =
    fderiv ℝ (fun y => fderiv ℝ f y e1) x e1 + fderiv ℝ (fun y => fderiv ℝ f y e2) x e2
  rw [h2nd e1 e1, h2nd e2 e2, hAe1, hAe2, hlin_u, hlin_u]
  simp only [map_add, map_smul, smul_eq_mul, hsym12]
  have hsc := Real.sin_sq_add_cos_sq θ₁
  linear_combination -((fderiv ℝ (fun y => fderiv ℝ f y e1) (A x)) e1 +
    (fderiv ℝ (fun y => fderiv ℝ f y e2) (A x)) e2) * hsc

/-- Exact 2D polar integral identity for an `axialRot5`-invariant `C^∞` function `f` vanishing
at `x₁ = x₂ = 0`:
`f(x) = (x₁² + x₂²) * ∫₀¹ s * (∫₀¹ u * laplacian12 f (scaleP (s * u) x) du) ds`. -/
theorem eq_pSq_mul_double_integral_laplacian12 {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ endDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (hf_zero : ∀ y ∈ endDomain R, y 1 = 0 → y 2 = 0 → f y = 0)
    {x : Coord5} (hx_q0 : R < Real.sqrt (x 3 ^ 2 + x 4 ^ 2)) :
    f x = (x 1 ^ 2 + x 2 ^ 2) *
      ∫ s in (0 : ℝ)..1, s *
        ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x) := by
  let p : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
  have hp_nn : 0 ≤ p := Real.sqrt_nonneg _
  have hp_sq : p ^ 2 = x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hpt_mem : ∀ (a b : ℝ), (![x 0, a, b, x 3, x 4] : Coord5) ∈ endDomain R := fun a b => by
    show R < spatialRadius ![x 0, a, b, x 3, x 4]
    refine lt_of_lt_of_le hx_q0 ?_
    unfold spatialRadius; apply Real.sqrt_le_sqrt
    simp only [Matrix.cons_val_one, Matrix.cons_val]; nlinarith [sq_nonneg a, sq_nonneg b]
  have hx_mem : x ∈ endDomain R := by
    have : x = ![x 0, x 1, x 2, x 3, x 4] := by ext i; fin_cases i <;> rfl
    rw [this]; exact hpt_mem (x 1) (x 2)
  by_cases hp0 : p = 0
  · have h12 : x 1 = 0 ∧ x 2 = 0 := by
      have : x 1 ^ 2 + x 2 ^ 2 = 0 := by rw [← hp_sq, hp0]; norm_num
      exact ⟨by nlinarith, by nlinarith⟩
    rw [hf_zero x hx_mem h12.1 h12.2, h12.1, h12.2]; simp
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
    -- Rotate `(x 1, x 2)` to `(p, 0)` using `θ` with `cos θ = x 1 / p`, `sin θ = x 2 / p`
    let h : ℝ → ℝ := fun r => f ![x 0, r, 0, x 3, x 4]
    let emb : ℝ → Coord5 := fun r => ![x 0, r, 0, x 3, x 4]
    have hemb_sm : ContDiff ℝ ∞ emb := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact contDiff_const
      · exact contDiff_id
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
    have hh_sm : ContDiff ℝ ∞ h := by
      rw [contDiff_iff_contDiffAt]; intro r
      exact (hf_sm.contDiffAt ((isOpen_endDomain R).mem_nhds (hpt_mem r 0))).comp r hemb_sm.contDiffAt
    have hh_even : ∀ r, h (-r) = h r := fun r => by
      have hrot := hf_ax Real.pi 0 (emb r) (hpt_mem r 0)
      have hpt : axialRot5 Real.pi 0 (emb r) = emb (-r) := by
        ext i; fin_cases i <;> simp [axialRot5, emb, Real.cos_pi, Real.sin_pi]
      rw [hpt] at hrot; exact hrot
    have hh0 : h 0 = 0 := hf_zero (emb 0) (hpt_mem 0 0) rfl rfl
    -- Angle `φ` rotating `(p, 0)` to `(x 1, x 2)`
    obtain ⟨φ, hcosφ, hsinφ⟩ : ∃ φ : ℝ, Real.cos φ = x 1 / p ∧ Real.sin φ = x 2 / p := by
      have hsq : (x 1 / p) ^ 2 + (x 2 / p) ^ 2 = 1 := by
        field_simp [hp_pos.ne']; linarith [hp_sq]
      refine ⟨Complex.arg ⟨x 1 / p, x 2 / p⟩, ?_, ?_⟩
      · have hnorm : ‖(⟨x 1 / p, x 2 / p⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp only [← sq, hsq, Real.sqrt_one]
        have := Complex.cos_arg (x := (⟨x 1 / p, x 2 / p⟩ : ℂ)) (by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm)
        simpa [hnorm] using this
      · have hnorm : ‖(⟨x 1 / p, x 2 / p⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]; simp only [← sq, hsq, Real.sqrt_one]
        have := Complex.sin_arg (x := (⟨x 1 / p, x 2 / p⟩ : ℂ))
        simpa [hnorm] using this
    have hrot_scale : ∀ c : ℝ, axialRot5 φ 0 (emb (c * p)) = scaleP c x := fun c => by
      ext i; fin_cases i
      · rfl
      · simp [axialRot5, emb, scaleP, hcosφ]; field_simp [hp_pos.ne']
      · simp [axialRot5, emb, scaleP, hsinφ]; field_simp [hp_pos.ne']
      · simp [axialRot5, emb, scaleP]
      · simp [axialRot5, emb, scaleP]
    have hfx_eq : f x = h p := by
      have h1 := hf_ax φ 0 (emb p) (hpt_mem p 0)
      have h2 := hrot_scale 1
      simp only [one_mul] at h2
      have hsc1 : scaleP 1 x = x := by ext i; fin_cases i <;> simp [scaleP]
      rw [hsc1] at h2
      rw [h2] at h1; exact h1
    -- Key radial ODE identity: for all `r > 0`, `deriv (fun r => r * deriv h r) r = r * laplacian12 f (emb r)`!
    have hode : ∀ r : ℝ, 0 < r →
        HasDerivAt (fun t => t * deriv h t) (r * laplacian12 f (emb r)) r := by
      intro r hr
      -- 1. `deriv h r = fderiv f (emb r) e₁` and `deriv (deriv h) r = ∂₁₁ f (emb r)`
      have hemb_d : ∀ t, HasDerivAt emb (Pi.single 1 1) t := fun t => by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa [emb] using hasDerivAt_const t (x 0)
        · exact hasDerivAt_id' t
        · simpa [emb] using hasDerivAt_const t (0 : ℝ)
        · simpa [emb] using hasDerivAt_const t (x 3)
        · simpa [emb] using hasDerivAt_const t (x 4)
      have hh'_eq : ∀ t, deriv h t = fderiv ℝ f (emb t) (Pi.single 1 1) := fun t => by
        have hd : DifferentiableAt ℝ f (emb t) :=
          (hf_sm.contDiffAt ((isOpen_endDomain R).mem_nhds (hpt_mem t 0))).differentiableAt (by simp)
        exact (hd.hasFDerivAt.comp_hasDerivAt t (hemb_d t)).deriv
      have hh''_eq : HasDerivAt (deriv h)
          (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 1 1)) (emb r) (Pi.single 1 1)) r := by
        have hsm1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (Pi.single 1 1)) (endDomain R) :=
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single (1 : Fin 5) (1 : ℝ))).contDiff.comp_contDiffOn
            (hf_sm.fderiv_of_isOpen (isOpen_endDomain R) (by simp))
        have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single 1 1)) (emb r) :=
          (hsm1.contDiffAt ((isOpen_endDomain R).mem_nhds (hpt_mem r 0))).differentiableAt (by simp)
        have hfun : deriv h = (fun y => fderiv ℝ f y (Pi.single 1 1)) ∘ emb := funext hh'_eq
        rw [hfun]
        exact hd.hasFDerivAt.comp_hasDerivAt r (hemb_d r)
      -- 2. `∂₂₂ f (emb r) = deriv h r / r` by differentiating `y ↦ f ![x 0, r, y, x 3, x 4] = h (√(r² + y²))` twice at `y = 0`!
      have h22_eq : fderiv ℝ (fun z => fderiv ℝ f z (Pi.single 2 1)) (emb r) (Pi.single 2 1) =
          deriv h r / r := by
        let slice2 : ℝ → Coord5 := fun y => ![x 0, r, y, x 3, x 4]
        have hs2_0 : slice2 0 = emb r := by ext i; fin_cases i <;> rfl
        have hs2_d : ∀ y, HasDerivAt slice2 (Pi.single 2 1) y := fun y => by
          rw [hasDerivAt_pi]; intro i; fin_cases i
          · simpa [slice2] using hasDerivAt_const y (x 0)
          · simpa [slice2] using hasDerivAt_const y r
          · exact hasDerivAt_id' y
          · simpa [slice2] using hasDerivAt_const y (x 3)
          · simpa [slice2] using hasDerivAt_const y (x 4)
        -- For every `y`, `f (slice2 y) = h (√(r² + y²))` by `SO(2)`-invariance!
        have hrot2 : ∀ y : ℝ, f (slice2 y) = h (Real.sqrt (r ^ 2 + y ^ 2)) := fun y => by
          let ρ := Real.sqrt (r ^ 2 + y ^ 2)
          have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
          have hρ_sq : ρ ^ 2 = r ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
          have hsq1 : (r / ρ) ^ 2 + (y / ρ) ^ 2 = 1 := by field_simp [hρ_pos.ne']; linarith
          let α := Complex.arg ⟨r / ρ, y / ρ⟩
          have hnorm : ‖(⟨r / ρ, y / ρ⟩ : ℂ)‖ = 1 := by
            rw [Complex.norm_def, Complex.normSq_apply]; simp only [← sq, hsq1, Real.sqrt_one]
          have hca : Real.cos α = r / ρ := by
            have := Complex.cos_arg (x := (⟨r / ρ, y / ρ⟩ : ℂ)) (by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm)
            simpa [hnorm] using this
          have hsa : Real.sin α = y / ρ := by
            have := Complex.sin_arg (x := (⟨r / ρ, y / ρ⟩ : ℂ))
            simpa [hnorm] using this
          have hpt : axialRot5 α 0 (emb ρ) = slice2 y := by
            ext i; fin_cases i
            · rfl
            · simp [axialRot5, emb, slice2, hca]; field_simp [hρ_pos.ne']
            · simp [axialRot5, emb, slice2, hsa]; field_simp [hρ_pos.ne']
            · simp [axialRot5, emb, slice2]
            · simp [axialRot5, emb, slice2]
          rw [← hpt]; exact hf_ax α 0 (emb ρ) (hpt_mem ρ 0)
        -- First derivative in `y`: `fderiv f (slice2 y) e₂ = deriv h (√(r² + y²)) * (y / √(r² + y²))`
        have hd1 : ∀ y : ℝ, fderiv ℝ f (slice2 y) (Pi.single 2 1) =
            deriv h (Real.sqrt (r ^ 2 + y ^ 2)) * (y / Real.sqrt (r ^ 2 + y ^ 2)) := fun y => by
          have hL : HasDerivAt (fun t => f (slice2 t)) (fderiv ℝ f (slice2 y) (Pi.single 2 1)) y :=
            ((hf_sm.contDiffAt ((isOpen_endDomain R).mem_nhds (hpt_mem r y))).differentiableAt
              (by simp)).hasFDerivAt.comp_hasDerivAt y (hs2_d y)
          have hρ_ne : r ^ 2 + y ^ 2 ≠ 0 := by positivity
          have hsq_d : HasDerivAt (fun t => Real.sqrt (r ^ 2 + t ^ 2))
              (y / Real.sqrt (r ^ 2 + y ^ 2)) y := by
            have h1 : HasDerivAt (fun t : ℝ => r ^ 2 + t ^ 2) (2 * y) y := by
              simpa using (hasDerivAt_pow 2 y).const_add (r ^ 2)
            have h2 := h1.sqrt hρ_ne
            convert h2 using 1; field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < r ^ 2 + y ^ 2)]
          have hR : HasDerivAt (fun t => h (Real.sqrt (r ^ 2 + t ^ 2)))
              (deriv h (Real.sqrt (r ^ 2 + y ^ 2)) * (y / Real.sqrt (r ^ 2 + y ^ 2))) y :=
            ((hh_sm.differentiable (by simp) _).hasDerivAt).comp y hsq_d
          have hfun : (fun t => f (slice2 t)) = (fun t => h (Real.sqrt (r ^ 2 + t ^ 2))) := funext hrot2
          rw [hfun] at hL
          exact hL.unique hR
        -- Differentiate `hd1` at `y = 0`!
        have hL2 : HasDerivAt (fun y => fderiv ℝ f (slice2 y) (Pi.single 2 1))
            (fderiv ℝ (fun z => fderiv ℝ f z (Pi.single 2 1)) (emb r) (Pi.single 2 1)) 0 := by
          have hsm2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (Pi.single 2 1)) (endDomain R) := by
            have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) (endDomain R) :=
              hf_sm.fderiv_of_isOpen (isOpen_endDomain R) (by simp)
            exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single (2 : Fin 5) (1 : ℝ) : Coord5)).contDiff.comp_contDiffOn hfd
          have hd : DifferentiableAt ℝ (fun z => fderiv ℝ f z (Pi.single 2 1)) (emb r) :=
            (hsm2.contDiffAt ((isOpen_endDomain R).mem_nhds (hpt_mem r 0))).differentiableAt (by simp)
          rw [← hs2_0] at hd ⊢
          exact hd.hasFDerivAt.comp_hasDerivAt 0 (hs2_d 0)
        have hR2 : HasDerivAt (fun y => deriv h (Real.sqrt (r ^ 2 + y ^ 2)) * (y / Real.sqrt (r ^ 2 + y ^ 2)))
            (deriv h r / r) 0 := by
          have hsq0 : HasDerivAt (fun y => Real.sqrt (r ^ 2 + y ^ 2)) 0 0 := by
            have h1 : HasDerivAt (fun y : ℝ => r ^ 2 + y ^ 2) 0 0 := by
              simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (r ^ 2)
            simpa using h1.sqrt (by positivity)
          have ha : HasDerivAt (fun y => deriv h (Real.sqrt (r ^ 2 + y ^ 2))) 0 0 := by
            have hd_h' : DifferentiableAt ℝ (deriv h) (Real.sqrt (r ^ 2 + 0 ^ 2)) :=
              ((hh_sm.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).deriv' (n := 1)).differentiable (by simp) _
            have hcomp := hd_h'.hasDerivAt.comp (0 : ℝ) hsq0
            rw [mul_zero] at hcomp
            exact hcomp
          have hb : HasDerivAt (fun y => y / Real.sqrt (r ^ 2 + y ^ 2)) (1 / r) 0 := by
            have hdiv := (hasDerivAt_id' (0 : ℝ)).fun_div hsq0 (by simp [Real.sqrt_sq hr.le, hr.ne'])
            convert hdiv using 1
            rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le]
            field_simp [hr.ne']; ring
          have hmul := ha.mul hb
          convert hmul using 1
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le]; ring
        have hfun2 : (fun y => fderiv ℝ f (slice2 y) (Pi.single 2 1)) =
            (fun y => deriv h (Real.sqrt (r ^ 2 + y ^ 2)) * (y / Real.sqrt (r ^ 2 + y ^ 2))) :=
          funext hd1
        rw [hfun2] at hL2
        exact hL2.unique hR2
      have hprod : HasDerivAt (fun t => t * deriv h t)
          (1 * deriv h r + r * fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 1 1)) (emb r) (Pi.single 1 1)) r :=
        (hasDerivAt_id r).mul hh''_eq
      convert hprod using 1
      unfold laplacian12
      rw [h22_eq]; field_simp [hr.ne']; ring
    -- Integrate `hode` on `[0, s * p]` for `s ∈ (0, 1]`, then integrate `s` on `[0, 1]`!
    have hlap_cont : Continuous (fun r => r * laplacian12 f (emb r)) := by
      have hsm_l : ContDiffOn ℝ ∞ (laplacian12 f) (endDomain R) :=
        laplacian12_contDiffOn (isOpen_endDomain R) hf_sm
      have hc : Continuous (fun r => laplacian12 f (emb r)) := by
        rw [continuous_iff_continuousAt]; intro r
        exact ContinuousAt.comp (g := laplacian12 f) (f := emb)
          (hsm_l.continuousOn.continuousAt ((isOpen_endDomain R).mem_nhds (hpt_mem r 0)))
          hemb_sm.continuous.continuousAt
      exact continuous_id.mul hc
    have hstep1 : ∀ s : ℝ, 0 < s →
        p * deriv h (s * p) = p ^ 2 * s *
          ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x) := by
      intro s hs
      have hsp : 0 < s * p := mul_pos hs hp_pos
      have hftc : ∫ r in (0 : ℝ)..(s * p), r * laplacian12 f (emb r) =
          (s * p) * deriv h (s * p) - 0 * deriv h 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (f := fun r => r * deriv h r) hsp.le ?_ ?_ (hlap_cont.intervalIntegrable _ _)
        · exact (continuous_id.mul (hh_sm.continuous_deriv (by simp))).continuousOn
        · intro r hr; exact hode r hr.1
      simp only [zero_mul, sub_zero] at hftc
      -- Change variable `r = (s * p) * u`
      have hchg : ∫ r in (0 : ℝ)..(s * p), r * laplacian12 f (emb r) =
          (s * p) ^ 2 * ∫ u in (0 : ℝ)..1, u * laplacian12 f (emb (s * u * p)) := by
        have hcomp := intervalIntegral.integral_comp_mul_left
          (fun r => r * laplacian12 f (emb r)) (a := (0 : ℝ)) (b := 1) (c := s * p) hsp.ne'
        simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
        have h1 : ∫ r in (0 : ℝ)..(s * p), r * laplacian12 f (emb r) =
            (s * p) * ∫ u in (0 : ℝ)..1, (s * p * u) * laplacian12 f (emb (s * p * u)) := by
          rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hsp.ne', one_mul]
        rw [h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1; ext u
        rw [show s * p * u = s * u * p by ring]; ring
      rw [hchg] at hftc
      have hrot_lap : ∀ u : ℝ, laplacian12 f (emb (s * u * p)) = laplacian12 f (scaleP (s * u) x) := fun u => by
        rw [← hrot_scale (s * u)]
        exact (laplacian12_axialRot5 hf_sm hf_ax φ 0 (hpt_mem (s * u * p) 0)).symm
      simp_rw [hrot_lap] at hftc
      have : s * (p * deriv h (s * p)) =
          s * (p ^ 2 * s * ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x)) := by
        linarith
      exact mul_left_cancel₀ hs.ne' this
    -- Integrate `s ↦ p * deriv h (s * p)` from `0` to `1`!
    have hstep2 : ∫ s in (0 : ℝ)..1, p * deriv h (s * p) = h p - h 0 := by
      rw [show h p - h 0 = h (1 * p) - h (0 * p) by simp]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => h (s * p)) ?_ ?_
      · intro s _
        have h1 : HasDerivAt (fun t : ℝ => t * p) p s := by simpa using (hasDerivAt_id' s).mul_const p
        have h2 := ((hh_sm.differentiable (by simp) (s * p)).hasDerivAt).comp s h1
        rw [mul_comm] at h2
        exact h2
      · exact (continuous_const.mul ((hh_sm.continuous_deriv (by simp)).comp
          (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    rw [hh0, sub_zero] at hstep2
    have hcongr : ∫ s in (0 : ℝ)..1, p * deriv h (s * p) =
        ∫ s in (0 : ℝ)..1, p ^ 2 * s * ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne] with s hs_ne hs_mem
      rw [Set.uIoc_of_le zero_le_one] at hs_mem
      exact hstep1 s hs_mem.1
    rw [hfx_eq, ← hstep2, hcongr, ← hp_sq]
    have hpull : (fun s => p ^ 2 * s * ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x)) =
        (fun s => p ^ 2 * (s * ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x))) := by
      ext s; ring
    rw [hpull, intervalIntegral.integral_const_mul]

/-- Smooth division of an `axialRot5`-invariant function vanishing on `{x₁ = x₂ = 0}` by
`p² = x₁² + x₂²`. On `{x₁² + x₂² > 0}` it equals `f x / (x₁² + x₂²)`, and at `x₁ = x₂ = 0` it
equals `(1 / 4) * Δ₁₂ f x`. -/
def divP2 (f : Coord5 → ℝ) (x : Coord5) : ℝ :=
  if x 1 ^ 2 + x 2 ^ 2 = 0 then (1 / 4 : ℝ) * laplacian12 f x else f x / (x 1 ^ 2 + x 2 ^ 2)

/-- Smooth division of an `axialRot5`-invariant function vanishing on `{x₃ = x₄ = 0}` by
`q₀² = x₃² + x₄²`, defined by conjugating `divP2` with `swapPlanes`. -/
def divQ2 (f : Coord5 → ℝ) (x : Coord5) : ℝ :=
  divP2 (f ∘ swapPlanes) (swapPlanes x)

theorem divP2_mul_pSq {R : ℝ} {f : Coord5 → ℝ}
    (hf_zero : ∀ y ∈ endDomain R, y 1 = 0 → y 2 = 0 → f y = 0)
    {x : Coord5} (hx : x ∈ endDomain R) :
    (x 1 ^ 2 + x 2 ^ 2) * divP2 f x = f x := by
  unfold divP2
  split_ifs with h0
  · have h1 : x 1 = 0 := by nlinarith
    have h2 : x 2 = 0 := by nlinarith
    rw [h0, zero_mul, hf_zero x hx h1 h2]
  · exact mul_div_cancel₀ (f x) h0

theorem divP2_eq_integral {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ endDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (hf_zero : ∀ y ∈ endDomain R, y 1 = 0 → y 2 = 0 → f y = 0)
    {x : Coord5} (hx_q0 : R < Real.sqrt (x 3 ^ 2 + x 4 ^ 2)) :
    divP2 f x = ∫ s in (0 : ℝ)..1, s *
      ∫ u in (0 : ℝ)..1, u * laplacian12 f (scaleP (s * u) x) := by
  unfold divP2
  split_ifs with h0
  · have h1 : x 1 = 0 := by nlinarith
    have h2 : x 2 = 0 := by nlinarith
    have hsc : ∀ t : ℝ, scaleP t x = x := fun t => by
      ext i; fin_cases i <;> simp [scaleP, h1, h2]
    simp_rw [hsc, intervalIntegral.integral_mul_const]
    have hi : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by norm_num
    rw [hi]; ring
  · have h := eq_pSq_mul_double_integral_laplacian12 hf_sm hf_ax hf_zero hx_q0
    exact (div_eq_iff h0).mpr (by linarith)

/-- `divP2` preserves `C^∞` smoothness, `timeShift5`- and `axialRot5`-invariance, and raises
`SmoothAsymptoticDecay β R` to `SmoothAsymptoticDecay (β + 2) (2 * R)`! -/
theorem divP2_smooth_and_decay {β R : ℝ} (hR : 0 < R) (hβ : -2 ≤ β) {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R))
    (hf_dec : SmoothAsymptoticDecay β R f)
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ endDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (hf_zero : ∀ y ∈ endDomain R, y 1 = 0 → y 2 = 0 → f y = 0) :
    ContDiffOn ℝ ∞ (divP2 f) (endDomain (2 * R)) ∧
    SmoothAsymptoticDecay (β + 2) (2 * R) (divP2 f) := by
  let U1 : Set Coord5 := {x ∈ endDomain (2 * R) | spatialRadius x ^ 2 / 3 < x 1 ^ 2 + x 2 ^ 2}
  let U2 : Set Coord5 := {x ∈ endDomain (2 * R) | spatialRadius x ^ 2 / 3 < x 3 ^ 2 + x 4 ^ 2}
  have hU1_open : IsOpen U1 :=
    (isOpen_endDomain (2 * R)).inter
      (isOpen_lt ((continuous_spatialRadius.pow 2).div_const 3)
        (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)))
  have hU2_open : IsOpen U2 :=
    (isOpen_endDomain (2 * R)).inter
      (isOpen_lt ((continuous_spatialRadius.pow 2).div_const 3)
        (((continuous_apply 3).pow 2).add ((continuous_apply 4).pow 2)))
  have hcover : ∀ x ∈ endDomain (2 * R), x ∈ U1 ∨ x ∈ U2 := fun x hx => by
    have hsq := spatialRadius_sq x
    have hpos : 0 < spatialRadius x ^ 2 := sq_pos_of_pos (lt_trans (by linarith) hx)
    by_cases h1 : spatialRadius x ^ 2 / 3 < x 1 ^ 2 + x 2 ^ 2
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr ⟨hx, by linarith⟩
  have hU2_q0 : ∀ x ∈ U2, R < Real.sqrt (x 3 ^ 2 + x 4 ^ 2) := fun x hx => by
    have hr : 2 * R < spatialRadius x := hx.1
    have hsq : R ^ 2 < x 3 ^ 2 + x 4 ^ 2 := by nlinarith [hx.2]
    calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR.le).symm
      _ < Real.sqrt (x 3 ^ 2 + x 4 ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg R) hsq
  -- 1. Smoothness & decay on `U1` (`divP2 f = f * (x₁² + x₂²)⁻¹`)
  have h1_eq : Set.EqOn (divP2 f) (fun x => f x * (x 1 ^ 2 + x 2 ^ 2)⁻¹) U1 := fun x hx => by
    have hrx : 2 * R < spatialRadius x := hx.1
    have hr : 0 < spatialRadius x := by linarith
    have hp_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := lt_trans (by positivity) hx.2
    simp [divP2, hp_pos.ne', div_eq_mul_inv]
  have h1_inv_sm : ContDiffOn ℝ ∞ (fun x : Coord5 => (x 1 ^ 2 + x 2 ^ 2)⁻¹) U1 := by
    refine ContDiffOn.inv ?_ (fun x hx => by
      have hrx : 2 * R < spatialRadius x := hx.1
      have hr : 0 < spatialRadius x := by linarith
      exact ne_of_gt (lt_trans (by positivity) hx.2))
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).contDiff.pow 2).add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).contDiff.pow 2)).contDiffOn
  have h1_sm : ContDiffOn ℝ ∞ (divP2 f) U1 :=
    ((hf_sm.mono (fun x hx => by
      have hrx : 2 * R < spatialRadius x := hx.1
      show R < spatialRadius x; linarith)).mul h1_inv_sm).congr h1_eq
  -- 2. Smoothness & decay on `U2` via double `[0, 1]` parametric integral
  let lap := laplacian12 f
  have hlap_sm : ContDiffOn ℝ ∞ lap (endDomain R) := laplacian12_contDiffOn (isOpen_endDomain R) hf_sm
  have hlap_dec : SmoothAsymptoticDecay (β + 2) R lap := laplacian12_decay hf_dec hf_sm
  -- Inner parametric integral `I_in_raw (x, s) = ∫₀¹ u * lap (scaleP (s * u) x) du` is `C^∞` on `U2 ×ˢ univ`
  let F_u : (Coord5 × ℝ) → ℝ → ℝ := fun p u => u * lap (scaleP (p.2 * u) p.1)
  have hFu_sm : ContDiffOn ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => F_u q.1 q.2)
      ((U2 ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) := by
    have hmap : ContDiffOn ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => scaleP (q.1.2 * q.2) q.1.1)
        ((U2 ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) := by
      refine (contDiff_pi.mpr fun i => ?_).contDiffOn
      fin_cases i
      · change ContDiff ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => q.1.1 0)
        exact (contDiff_apply ℝ (fun _ => ℝ) 0).comp (contDiff_fst.comp contDiff_fst)
      · change ContDiff ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => (q.1.2 * q.2) * q.1.1 1)
        exact ((contDiff_snd.comp contDiff_fst).mul contDiff_snd).mul
          ((contDiff_apply ℝ (fun _ => ℝ) 1).comp (contDiff_fst.comp contDiff_fst))
      · change ContDiff ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => (q.1.2 * q.2) * q.1.1 2)
        exact ((contDiff_snd.comp contDiff_fst).mul contDiff_snd).mul
          ((contDiff_apply ℝ (fun _ => ℝ) 2).comp (contDiff_fst.comp contDiff_fst))
      · change ContDiff ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => q.1.1 3)
        exact (contDiff_apply ℝ (fun _ => ℝ) 3).comp (contDiff_fst.comp contDiff_fst)
      · change ContDiff ℝ ∞ (fun q : (Coord5 × ℝ) × ℝ => q.1.1 4)
        exact (contDiff_apply ℝ (fun _ => ℝ) 4).comp (contDiff_fst.comp contDiff_fst)
    have hmaps : Set.MapsTo (fun q : (Coord5 × ℝ) × ℝ => scaleP (q.1.2 * q.2) q.1.1)
        ((U2 ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) (endDomain R) :=
      fun q hq => lt_of_lt_of_le (hU2_q0 q.1.1 hq.1.1) (spatialRadius_scaleP_ge_q0 (q.1.2 * q.2) q.1.1)
    exact contDiff_snd.contDiffOn.mul (hlap_sm.comp hmap hmaps)
  have hIin_raw_sm : ContDiffOn ℝ ∞ (fun p : Coord5 × ℝ => ∫ u in (0 : ℝ)..1, F_u p u)
      (U2 ×ˢ (Set.univ : Set ℝ)) :=
    (intervalIntegral_contDiffOn_and_norm_le (hU2_open.prod isOpen_univ) hFu_sm).1
  let I_in : Coord5 → ℝ → ℝ := fun x s => s * ∫ u in (0 : ℝ)..1, u * lap (scaleP (s * u) x)
  have hIin_sm : ContDiffOn ℝ ∞ (fun p : Coord5 × ℝ => I_in p.1 p.2) (U2 ×ˢ (Set.univ : Set ℝ)) :=
    contDiff_snd.contDiffOn.mul hIin_raw_sm
  have houter := intervalIntegral_contDiffOn_and_norm_le hU2_open hIin_sm
  have h2_eq : Set.EqOn (divP2 f) (fun x => ∫ s in (0 : ℝ)..1, I_in x s) U2 := fun x hx =>
    divP2_eq_integral hf_sm hf_ax hf_zero (hU2_q0 x hx)
  have h2_sm : ContDiffOn ℝ ∞ (divP2 f) U2 := houter.1.congr h2_eq
  -- Combine `h1_sm` and `h2_sm` on `endDomain (2 * R) = U1 ∪ U2`
  have hsm_all : ContDiffOn ℝ ∞ (divP2 f) (endDomain (2 * R)) := by
    intro x hx
    rcases hcover x hx with h1 | h2
    · exact (h1_sm.contDiffAt (hU1_open.mem_nhds h1)).contDiffWithinAt
    · exact (h2_sm.contDiffAt (hU2_open.mem_nhds h2)).contDiffWithinAt
  refine ⟨hsm_all, fun k => ?_⟩
  -- Decay bound on `U1`: Leibniz rule on `f * (x₁² + x₂²)⁻¹`
  have hC1_ex : ∃ C1 : ℝ, ∀ x ∈ U1,
      ‖iteratedFDeriv ℝ k (divP2 f) x‖ ≤ C1 * spatialRadius x ^ (-(β + 2) - (k : ℝ)) := by
    have hCf : ∀ i, ∃ C ≥ 0, ∀ x, R < spatialRadius x →
        ‖iteratedFDeriv ℝ i f x‖ ≤ C * spatialRadius x ^ (-β - (i : ℝ)) := fun i => by
      obtain ⟨C, hC⟩ := hf_dec i
      exact ⟨max C 0, le_max_right _ _, fun x hx =>
        (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (spatialRadius_nonneg x) _))⟩
    have hCi : ∀ i, ∃ C ≥ 0, ∀ x, 2 * R < spatialRadius x →
        spatialRadius x ^ 2 / 3 < x 1 ^ 2 + x 2 ^ 2 →
        ‖iteratedFDeriv ℝ i (fun y : Coord5 => (y 1 ^ 2 + y 2 ^ 2)⁻¹) x‖ ≤
          C * spatialRadius x ^ (-(2 : ℝ) - (i : ℝ)) := fun i => by
      obtain ⟨C, hC⟩ := norm_iteratedFDeriv_inv_pSq_cone (by linarith : 0 < 2 * R) i
      exact ⟨max C 0, le_max_right _ _, fun x hx hcone =>
        (hC x hx hcone).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (spatialRadius_nonneg x) _))⟩
    choose Cf hCf_nn hCf_bd using hCf
    choose Ci hCi_nn hCi_bd using hCi
    refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Cf i * Ci (k - i), fun x hx => ?_⟩
    have hev : divP2 f =ᶠ[𝓝 x] (fun y => f y * (y 1 ^ 2 + y 2 ^ 2)⁻¹) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U1, hU1_open.mem_nhds hx, h1_eq⟩
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    have hle := norm_iteratedFDerivWithin_mul_le
      (hf_sm.mono (fun y hy => by have hry : 2 * R < spatialRadius y := hy.1; show R < spatialRadius y; linarith)) h1_inv_sm
      hU1_open.uniqueDiffOn hx (n := k) (by simp)
    rw [iteratedFDerivWithin_of_isOpen k hU1_open hx] at hle
    refine hle.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hU1_open hx,
        iteratedFDerivWithin_of_isOpen (k - i) hU1_open hx]
    have hrx : 2 * R < spatialRadius x := hx.1
    have hr_pos : 0 < spatialRadius x := by linarith
    have h1 := hCf_bd i x (by linarith)
    have h2 := hCi_bd (k - i) x hrx hx.2
    have hexp : spatialRadius x ^ (-β - (i : ℝ)) * spatialRadius x ^ (-(2 : ℝ) - ((k - i : ℕ) : ℝ)) =
        spatialRadius x ^ (-(β + 2) - (k : ℝ)) := by
      rw [← Real.rpow_add hr_pos]; congr 1
      have hki : ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) := Nat.cast_sub hi_le
      linarith
    have hmul : ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun y : Coord5 => (y 1 ^ 2 + y 2 ^ 2)⁻¹) x‖ ≤
        (Cf i * Ci (k - i)) * spatialRadius x ^ (-(β + 2) - (k : ℝ)) := by
      calc _ ≤ (Cf i * spatialRadius x ^ (-β - (i : ℝ))) *
              (Ci (k - i) * spatialRadius x ^ (-(2 : ℝ) - ((k - i : ℕ) : ℝ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hCf_nn i) (Real.rpow_nonneg hr_pos.le _))
        _ = (Cf i * Ci (k - i)) * (spatialRadius x ^ (-β - (i : ℝ)) *
              spatialRadius x ^ (-(2 : ℝ) - ((k - i : ℕ) : ℝ))) := by ring
        _ = (Cf i * Ci (k - i)) * spatialRadius x ^ (-(β + 2) - (k : ℝ)) := by rw [hexp]
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun y : Coord5 => (y 1 ^ 2 + y 2 ^ 2)⁻¹) x‖
        = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i f x‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun y : Coord5 => (y 1 ^ 2 + y 2 ^ 2)⁻¹) x‖) := by ring
      _ ≤ (k.choose i : ℝ) * ((Cf i * Ci (k - i)) * spatialRadius x ^ (-(β + 2) - (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
      _ = (k.choose i : ℝ) * Cf i * Ci (k - i) * spatialRadius x ^ (-(β + 2) - (k : ℝ)) := by ring
  -- Decay bound on `U2`: double integral bound using `‖scaleP (s * u)‖ ≤ 1` and `r(scaleP) ≥ r / √3`
  have hC2_ex : ∃ C2 : ℝ, ∀ x ∈ U2,
      ‖iteratedFDeriv ℝ k (divP2 f) x‖ ≤ C2 * spatialRadius x ^ (-(β + 2) - (k : ℝ)) := by
    obtain ⟨Clap, hClap⟩ := hlap_dec k
    let C2 : ℝ := max Clap 0 * Real.sqrt 3 ^ (β + 2 + (k : ℝ))
    have hC2_nn : 0 ≤ C2 := mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    refine ⟨C2, fun x hx => ?_⟩
    have hrx : 2 * R < spatialRadius x := hx.1
    have hr_pos : 0 < spatialRadius x := by linarith
    have hev : divP2 f =ᶠ[𝓝 x] (fun y => ∫ s in (0 : ℝ)..1, I_in y s) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U2, hU2_open.mem_nhds hx, h2_eq⟩
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, houter.2 k x hx]
    -- Bound the outer integrand `‖iteratedFDeriv ℝ k (fun y => I_in y s) x‖ ≤ C2 * r^(-(β+2)-k)` for `s ∈ [0, 1]`
    have houter_bd : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ k (fun y => I_in y s) x‖ ≤ C2 * spatialRadius x ^ (-(β + 2) - (k : ℝ)) := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hG_s : ContDiffOn ℝ ∞ (fun p : Coord5 × ℝ => (s * p.2) * lap (scaleP (s * p.2) p.1))
          (U2 ×ˢ (Set.univ : Set ℝ)) := by
        have hmap : ContDiffOn ℝ ∞ (fun p : Coord5 × ℝ => scaleP (s * p.2) p.1) (U2 ×ˢ Set.univ) := by
          refine (contDiff_pi.mpr fun i => ?_).contDiffOn
          fin_cases i
          · change ContDiff ℝ ∞ (fun p : Coord5 × ℝ => p.1 0)
            exact (contDiff_apply ℝ (fun _ => ℝ) 0).comp contDiff_fst
          · change ContDiff ℝ ∞ (fun p : Coord5 × ℝ => (s * p.2) * p.1 1)
            exact (contDiff_const.mul contDiff_snd).mul ((contDiff_apply ℝ (fun _ => ℝ) 1).comp contDiff_fst)
          · change ContDiff ℝ ∞ (fun p : Coord5 × ℝ => (s * p.2) * p.1 2)
            exact (contDiff_const.mul contDiff_snd).mul ((contDiff_apply ℝ (fun _ => ℝ) 2).comp contDiff_fst)
          · change ContDiff ℝ ∞ (fun p : Coord5 × ℝ => p.1 3)
            exact (contDiff_apply ℝ (fun _ => ℝ) 3).comp contDiff_fst
          · change ContDiff ℝ ∞ (fun p : Coord5 × ℝ => p.1 4)
            exact (contDiff_apply ℝ (fun _ => ℝ) 4).comp contDiff_fst
        have hmaps : Set.MapsTo (fun p : Coord5 × ℝ => scaleP (s * p.2) p.1) (U2 ×ˢ Set.univ) (endDomain R) :=
          fun p hp => lt_of_lt_of_le (hU2_q0 p.1 hp.1) (spatialRadius_scaleP_ge_q0 (s * p.2) p.1)
        exact (contDiff_const.mul contDiff_snd).contDiffOn.mul (hlap_sm.comp hmap hmaps)
      have hinner := (intervalIntegral_contDiffOn_and_norm_le hU2_open
        (F := fun y u => (s * u) * lap (scaleP (s * u) y)) hG_s).2 k x hx
      have hIin_eq : (fun y => I_in y s) = (fun y => ∫ u in (0 : ℝ)..1, (s * u) * lap (scaleP (s * u) y)) := by
        ext y; dsimp only [I_in]
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext u; ring
      rw [hIin_eq, hinner]
      have hinner_bd : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
          ‖iteratedFDeriv ℝ k (fun y => (s * u) * lap (scaleP (s * u) y)) x‖ ≤
            C2 * spatialRadius x ^ (-(β + 2) - (k : ℝ)) := by
        intro u hu
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hsu_nn : 0 ≤ s * u := mul_nonneg hs.1.le hu.1.le
        have hsu_le : s * u ≤ 1 := by
          calc s * u ≤ 1 * 1 := mul_le_mul hs.2 hu.2 hu.1.le zero_le_one
            _ = 1 := one_mul 1
        have hsu_abs : |s * u| ≤ 1 := by rwa [abs_of_nonneg hsu_nn]
        have hsc_mem : scaleP (s * u) x ∈ endDomain R :=
          lt_of_lt_of_le (hU2_q0 x hx) (spatialRadius_scaleP_ge_q0 (s * u) x)
        have hlap_at : ContDiffAt ℝ k lap (scaleP (s * u) x) :=
          (hlap_sm.contDiffAt ((isOpen_endDomain R).mem_nhds hsc_mem)).of_le (by simp)
        have hcomp_at : ContDiffAt ℝ k (fun y => lap (scaleP (s * u) y)) x :=
          hlap_at.comp x (scaleP (s * u)).contDiff.contDiffAt
        have hsmul_d : iteratedFDeriv ℝ k (fun y => (s * u) * lap (scaleP (s * u) y)) x =
            (s * u) • iteratedFDeriv ℝ k (fun y => lap (scaleP (s * u) y)) x := by
          change iteratedFDeriv ℝ k ((s * u) • (fun y => lap (scaleP (s * u) y))) x = _
          exact iteratedFDeriv_const_smul_apply hcomp_at
        have hpre_open : IsOpen ((scaleP (s * u)) ⁻¹' endDomain R) :=
          (isOpen_endDomain R).preimage (scaleP (s * u)).continuous
        have hlin_d : iteratedFDeriv ℝ k (fun y => lap (scaleP (s * u) y)) x =
            (iteratedFDeriv ℝ k lap (scaleP (s * u) x)).compContinuousLinearMap (fun _ => scaleP (s * u)) := by
          have h := (scaleP (s * u)).iteratedFDerivWithin_comp_right (s := endDomain R) (x := x)
            hlap_sm (isOpen_endDomain R).uniqueDiffOn hpre_open.uniqueDiffOn hsc_mem (i := k) (by simp)
          rwa [iteratedFDerivWithin_of_isOpen k hpre_open hsc_mem,
               iteratedFDerivWithin_of_isOpen k (isOpen_endDomain R) hsc_mem] at h
        rw [hsmul_d, hlin_d, norm_smul, Real.norm_eq_abs]
        have hcomp_le : ‖(iteratedFDeriv ℝ k lap (scaleP (s * u) x)).compContinuousLinearMap
            (fun _ => scaleP (s * u))‖ ≤ ‖iteratedFDeriv ℝ k lap (scaleP (s * u) x)‖ := by
          have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
            (iteratedFDeriv ℝ k lap (scaleP (s * u) x)) (fun _ : Fin k => scaleP (s * u))
          have hprod_le : ∏ _ : Fin k, ‖scaleP (s * u)‖ ≤ 1 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) (scaleP_opNorm_le hsu_abs)
          calc _ ≤ ‖iteratedFDeriv ℝ k lap (scaleP (s * u) x)‖ * ∏ _ : Fin k, ‖scaleP (s * u)‖ := h1
            _ ≤ ‖iteratedFDeriv ℝ k lap (scaleP (s * u) x)‖ * 1 :=
                mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
            _ = ‖iteratedFDeriv ℝ k lap (scaleP (s * u) x)‖ := mul_one _
        -- `r(scaleP (s * u) x) ≥ spatialRadius x / √3`
        have hr_lb : spatialRadius x / Real.sqrt 3 ≤ spatialRadius (scaleP (s * u) x) := by
          have h1 : spatialRadius x / Real.sqrt 3 ≤ Real.sqrt (x 3 ^ 2 + x 4 ^ 2) := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
            have hsq : spatialRadius x ^ 2 ≤ (Real.sqrt (x 3 ^ 2 + x 4 ^ 2) * Real.sqrt 3) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
              linarith [hx.2]
            have hnn : 0 ≤ Real.sqrt (x 3 ^ 2 + x 4 ^ 2) * Real.sqrt 3 := by positivity
            nlinarith
          exact h1.trans (spatialRadius_scaleP_ge_q0 (s * u) x)
        have hexp_neg : -(β + 2) - (k : ℝ) ≤ 0 := by
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        have hrpow_le : spatialRadius (scaleP (s * u) x) ^ (-(β + 2) - (k : ℝ)) ≤
            Real.sqrt 3 ^ (β + 2 + (k : ℝ)) * spatialRadius x ^ (-(β + 2) - (k : ℝ)) := by
          have hdiv_pos : 0 < spatialRadius x / Real.sqrt 3 := div_pos hr_pos (Real.sqrt_pos.mpr (by norm_num))
          have hmono := Real.rpow_le_rpow_of_nonpos hdiv_pos hr_lb hexp_neg
          refine hmono.trans_eq ?_
          rw [Real.div_rpow hr_pos.le (Real.sqrt_nonneg 3), div_eq_mul_inv,
              ← Real.rpow_neg (Real.sqrt_nonneg 3),
              show -(-(β + 2) - (k : ℝ)) = β + 2 + (k : ℝ) by ring, mul_comm]
        have hlap_bd : ‖iteratedFDeriv ℝ k lap (scaleP (s * u) x)‖ ≤
            C2 * spatialRadius x ^ (-(β + 2) - (k : ℝ)) := by
          have h0 := (hClap (scaleP (s * u) x) hsc_mem).trans
            (mul_le_mul_of_nonneg_right (le_max_left Clap 0)
              (Real.rpow_nonneg (spatialRadius_nonneg _) _))
          calc ‖iteratedFDeriv ℝ k lap (scaleP (s * u) x)‖
              ≤ max Clap 0 * spatialRadius (scaleP (s * u) x) ^ (-(β + 2) - (k : ℝ)) := h0
            _ ≤ max Clap 0 * (Real.sqrt 3 ^ (β + 2 + (k : ℝ)) * spatialRadius x ^ (-(β + 2) - (k : ℝ))) :=
                mul_le_mul_of_nonneg_left hrpow_le (le_max_right _ _)
            _ = C2 * spatialRadius x ^ (-(β + 2) - (k : ℝ)) := by dsimp only [C2]; ring
        calc |s * u| * ‖(iteratedFDeriv ℝ k lap (scaleP (s * u) x)).compContinuousLinearMap
              (fun _ => scaleP (s * u))‖
            ≤ 1 * ‖iteratedFDeriv ℝ k lap (scaleP (s * u) x)‖ :=
              mul_le_mul hsu_abs hcomp_le (norm_nonneg _) zero_le_one
          _ = ‖iteratedFDeriv ℝ k lap (scaleP (s * u) x)‖ := one_mul _
          _ ≤ C2 * spatialRadius x ^ (-(β + 2) - (k : ℝ)) := hlap_bd
      have hres := intervalIntegral.norm_integral_le_of_norm_le_const hinner_bd
      simpa using hres
    have hres := intervalIntegral.norm_integral_le_of_norm_le_const houter_bd
    simpa using hres
  obtain ⟨C1, hC1⟩ := hC1_ex
  obtain ⟨C2, hC2⟩ := hC2_ex
  refine ⟨max C1 C2, fun x hx => ?_⟩
  have hnn : 0 ≤ spatialRadius x ^ (-(β + 2) - (k : ℝ)) :=
    Real.rpow_nonneg (spatialRadius_nonneg x) _
  rcases hcover x hx with h1 | h2
  · exact (hC1 x h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  · exact (hC2 x h2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)

theorem divP2_axialRot5 {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ endDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (θ₁ θ₂ : ℝ) {x : Coord5} (hx : x ∈ endDomain R) :
    divP2 f (axialRot5 θ₁ θ₂ x) = divP2 f x := by
  have hp_inv : (axialRot5 θ₁ θ₂ x) 1 ^ 2 + (axialRot5 θ₁ θ₂ x) 2 ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    simp only [axialRot5, Matrix.cons_val_one, Matrix.cons_val]
    have hsc := Real.sin_sq_add_cos_sq θ₁
    linear_combination (x 1 ^ 2 + x 2 ^ 2) * hsc
  unfold divP2
  rw [hp_inv]
  split_ifs
  · rw [laplacian12_axialRot5 hf_sm hf_ax θ₁ θ₂ hx]
  · rw [hf_ax θ₁ θ₂ x hx]

theorem laplacian12_timeShift5 {R : ℝ} {f : Coord5 → ℝ}
    (hf_t : ∀ s y, y ∈ endDomain R → f (timeShift5 s y) = f y)
    (s : ℝ) {x : Coord5} (hx : x ∈ endDomain R) :
    laplacian12 f (timeShift5 s x) = laplacian12 f x := by
  have h1 : ∀ u : Coord5,
      (fun y => fderiv ℝ f (timeShift5 s y) u) =ᶠ[𝓝 x] (fun y => fderiv ℝ f y u) := fun u => by
    filter_upwards [(isOpen_endDomain R).mem_nhds hx] with y hy
    have hev : (fun z => f (timeShift5 s z)) =ᶠ[𝓝 y] f := by
      filter_upwards [(isOpen_endDomain R).mem_nhds hy] with z hz
      exact hf_t s z hz
    have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := y) (s • Pi.single (0 : Fin 5) (1 : ℝ))
    change fderiv ℝ (fun z => f (timeShift5 s z)) y = fderiv ℝ f (timeShift5 s y) at hcomp
    rw [hev.fderiv_eq] at hcomp
    exact (congrArg (fun T : Coord5 →L[ℝ] ℝ => T u) hcomp).symm
  have h2 : ∀ u : Coord5,
      fderiv ℝ (fun y => fderiv ℝ f y u) (timeShift5 s x) u =
        fderiv ℝ (fun y => fderiv ℝ f y u) x u := fun u => by
    have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := fun y => fderiv ℝ f y u) (x := x)
      (s • Pi.single (0 : Fin 5) (1 : ℝ))
    change fderiv ℝ (fun y => fderiv ℝ f (timeShift5 s y) u) x =
      fderiv ℝ (fun y => fderiv ℝ f y u) (timeShift5 s x) at hcomp
    rw [(h1 u).fderiv_eq] at hcomp
    exact (congrArg (fun T : Coord5 →L[ℝ] ℝ => T u) hcomp).symm
  unfold laplacian12
  rw [h2 (Pi.single 1 1), h2 (Pi.single 2 1)]

theorem divP2_timeShift5 {R : ℝ} {f : Coord5 → ℝ}
    (hf_t : ∀ s y, y ∈ endDomain R → f (timeShift5 s y) = f y)
    (s : ℝ) {x : Coord5} (hx : x ∈ endDomain R) :
    divP2 f (timeShift5 s x) = divP2 f x := by
  have hp_inv : (timeShift5 s x) 1 ^ 2 + (timeShift5 s x) 2 ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    simp [timeShift5]
  unfold divP2
  rw [hp_inv]
  split_ifs
  · rw [laplacian12_timeShift5 hf_t s hx]
  · rw [hf_t s x hx]

theorem divP2_zero_of_zero_q0 {R : ℝ} (hR : 0 ≤ R) {f : Coord5 → ℝ}
    (hf_zero : ∀ y ∈ endDomain R, y 3 = 0 → y 4 = 0 → f y = 0)
    {x : Coord5} (hx : x ∈ endDomain R) (h3 : x 3 = 0) (h4 : x 4 = 0) :
    divP2 f x = 0 := by
  have hp_ne : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
    have hsq := spatialRadius_sq x
    have hr : 0 < spatialRadius x := lt_of_le_of_lt hR hx
    nlinarith
  simp [divP2, hp_ne, hf_zero x hx h3 h4]

theorem smoothAsymptoticDecay_comp_swapPlanes {α R : ℝ} {f : Coord5 → ℝ}
    (hf : SmoothAsymptoticDecay α R f) (_hf_sm : ContDiffOn ℝ ∞ f (endDomain R)) :
    SmoothAsymptoticDecay α R (f ∘ swapPlanes) := by
  intro k
  obtain ⟨C, hC⟩ := hf k
  refine ⟨C, fun x hx => ?_⟩
  have hsx : swapPlanes x ∈ endDomain R := by
    show R < spatialRadius (swapPlanes x); rw [spatialRadius_swapPlanes]; exact hx
  have hnorm : ‖iteratedFDeriv ℝ k (f ∘ swapPlanes) x‖ = ‖iteratedFDeriv ℝ k f (swapPlanes x)‖ :=
    swapPlanesLI.norm_iteratedFDeriv_comp_right f x k
  rw [hnorm, ← spatialRadius_swapPlanes x]
  exact hC (swapPlanes x) hsx

theorem divQ2_mul_q0Sq {R : ℝ} {f : Coord5 → ℝ}
    (hf_zero : ∀ y ∈ endDomain R, y 3 = 0 → y 4 = 0 → f y = 0)
    {x : Coord5} (hx : x ∈ endDomain R) :
    (x 3 ^ 2 + x 4 ^ 2) * divQ2 f x = f x := by
  have hsz : ∀ y ∈ endDomain R, y 1 = 0 → y 2 = 0 → (f ∘ swapPlanes) y = 0 := fun y hy h1 h2 =>
    hf_zero (swapPlanes y) (by show R < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy)
      h1 h2
  have h := divP2_mul_pSq hsz (x := swapPlanes x)
    (by show R < spatialRadius (swapPlanes x); rw [spatialRadius_swapPlanes]; exact hx)
  have hsw : swapPlanes (swapPlanes x) = x := swapPlanes.symm_apply_apply x
  have hx5 : (![x 0, x 1, x 2, x 3, x 4] : Coord5) = x := by ext i; fin_cases i <;> rfl
  simpa [divQ2, swapPlanes, hsw, hx5] using h

theorem divQ2_smooth_and_decay {β R : ℝ} (hR : 0 < R) (hβ : -2 ≤ β) {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R))
    (hf_dec : SmoothAsymptoticDecay β R f)
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ endDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (hf_zero : ∀ y ∈ endDomain R, y 3 = 0 → y 4 = 0 → f y = 0) :
    ContDiffOn ℝ ∞ (divQ2 f) (endDomain (2 * R)) ∧
    SmoothAsymptoticDecay (β + 2) (2 * R) (divQ2 f) := by
  have hs_sm : ContDiffOn ℝ ∞ (f ∘ swapPlanes) (endDomain R) :=
    hf_sm.comp swapPlanes.contDiff.contDiffOn
      (fun y hy => by show R < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy)
  have hs_dec : SmoothAsymptoticDecay β R (f ∘ swapPlanes) :=
    smoothAsymptoticDecay_comp_swapPlanes hf_dec hf_sm
  have hs_ax : ∀ θ₁ θ₂ y, y ∈ endDomain R → (f ∘ swapPlanes) (axialRot5 θ₁ θ₂ y) = (f ∘ swapPlanes) y :=
    fun θ₁ θ₂ y hy => by
      simp only [Function.comp_apply, swapPlanes_axialRot5]
      exact hf_ax θ₂ θ₁ (swapPlanes y) (by show R < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy)
  have hs_z : ∀ y ∈ endDomain R, y 1 = 0 → y 2 = 0 → (f ∘ swapPlanes) y = 0 := fun y hy h1 h2 =>
    hf_zero (swapPlanes y) (by show R < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy) h1 h2
  obtain ⟨hdp_sm, hdp_dec⟩ := divP2_smooth_and_decay hR hβ hs_sm hs_dec hs_ax hs_z
  refine ⟨hdp_sm.comp swapPlanes.contDiff.contDiffOn
    (fun y hy => by show 2 * R < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy),
    smoothAsymptoticDecay_comp_swapPlanes hdp_dec hdp_sm⟩

theorem divQ2_axialRot5 {R : ℝ} {f : Coord5 → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f (endDomain R))
    (hf_ax : ∀ θ₁ θ₂ y, y ∈ endDomain R → f (axialRot5 θ₁ θ₂ y) = f y)
    (θ₁ θ₂ : ℝ) {x : Coord5} (hx : x ∈ endDomain R) :
    divQ2 f (axialRot5 θ₁ θ₂ x) = divQ2 f x := by
  have hs_sm : ContDiffOn ℝ ∞ (f ∘ swapPlanes) (endDomain R) :=
    hf_sm.comp swapPlanes.contDiff.contDiffOn
      (fun y hy => by show R < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy)
  have hs_ax : ∀ a b y, y ∈ endDomain R → (f ∘ swapPlanes) (axialRot5 a b y) = (f ∘ swapPlanes) y :=
    fun a b y hy => by
      simp only [Function.comp_apply, swapPlanes_axialRot5]
      exact hf_ax b a (swapPlanes y) (by show R < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy)
  unfold divQ2
  rw [swapPlanes_axialRot5]
  exact divP2_axialRot5 hs_sm hs_ax θ₂ θ₁
    (by show R < spatialRadius (swapPlanes x); rw [spatialRadius_swapPlanes]; exact hx)

theorem divQ2_timeShift5 {R : ℝ} {f : Coord5 → ℝ}
    (hf_t : ∀ s y, y ∈ endDomain R → f (timeShift5 s y) = f y)
    (s : ℝ) {x : Coord5} (hx : x ∈ endDomain R) :
    divQ2 f (timeShift5 s x) = divQ2 f x := by
  have hs_t : ∀ t y, y ∈ endDomain R → (f ∘ swapPlanes) (timeShift5 t y) = (f ∘ swapPlanes) y :=
    fun t y hy => by
      simp only [Function.comp_apply, swapPlanes_timeShift5]
      exact hf_t t (swapPlanes y) (by show R < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy)
  unfold divQ2
  rw [swapPlanes_timeShift5]
  exact divP2_timeShift5 hs_t s
    (by show R < spatialRadius (swapPlanes x); rw [spatialRadius_swapPlanes]; exact hx)

theorem divQ2_zero_of_zero_p {R : ℝ} (hR : 0 ≤ R) {f : Coord5 → ℝ}
    (hf_zero : ∀ y ∈ endDomain R, y 1 = 0 → y 2 = 0 → f y = 0)
    {x : Coord5} (hx : x ∈ endDomain R) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    divQ2 f x = 0 := by
  have hs_z : ∀ y ∈ endDomain R, y 3 = 0 → y 4 = 0 → (f ∘ swapPlanes) y = 0 := fun y hy h3 h4 =>
    hf_zero (swapPlanes y) (by show R < spatialRadius (swapPlanes y); rw [spatialRadius_swapPlanes]; exact hy) h3 h4
  exact divP2_zero_of_zero_q0 hR hs_z
    (by show R < spatialRadius (swapPlanes x); rw [spatialRadius_swapPlanes]; exact hx) h1 h2

/-- Key vanishing criterion for double division of `M_end 1 0` and `M_end 2 1`:
if `h_11, h_12, h_22` are `C^∞` on `endDomain R`, then the harmonic quadratic combination
`f(x) = -x₁ x₂ h₁₁(x) + (x₁² - x₂²) h₁₂(x) + x₁ x₂ h₂₂(x)` has `laplacian12 f x = 0` at every
`x ∈ endDomain R` with `x 1 = 0` and `x 2 = 0`, so `divP2 f` also vanishes at `x 1 = x 2 = 0`! -/
theorem divP2_harmonic_quad_zero {R : ℝ} {h11 h12 h22 : Coord5 → ℝ}
    (h11_sm : ContDiffOn ℝ ∞ h11 (endDomain R))
    (h12_sm : ContDiffOn ℝ ∞ h12 (endDomain R))
    (h22_sm : ContDiffOn ℝ ∞ h22 (endDomain R))
    {x : Coord5} (hx : x ∈ endDomain R) (hx1 : x 1 = 0) (hx2 : x 2 = 0) :
    divP2 (fun y => -y 1 * y 2 * h11 y + (y 1 ^ 2 - y 2 ^ 2) * h12 y + y 1 * y 2 * h22 y) x = 0 := by
  have hp0 : x 1 ^ 2 + x 2 ^ 2 = 0 := by simp [hx1, hx2]
  unfold divP2
  simp only [hp0, ↓reduceIte]
  -- Compute `laplacian12` via 1D second derivatives along `t ↦ x + t e₁` and `t ↦ x + t e₂`!
  let f : Coord5 → ℝ := fun y => -y 1 * y 2 * h11 y + (y 1 ^ 2 - y 2 ^ 2) * h12 y + y 1 * y 2 * h22 y
  have hf_sm : ContDiffOn ℝ ∞ f (endDomain R) := by
    have hp1 : ContDiffOn ℝ ∞ (fun y : Coord5 => y 1) (endDomain R) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (1 : Fin 5)).contDiff.contDiffOn
    have hp2 : ContDiffOn ℝ ∞ (fun y : Coord5 => y 2) (endDomain R) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) (2 : Fin 5)).contDiff.contDiffOn
    exact ((hp1.neg.mul hp2 |>.mul h11_sm).add ((hp1.pow 2 |>.sub (hp2.pow 2)).mul h12_sm)).add
      (hp1.mul hp2 |>.mul h22_sm)
  have hdir2 : ∀ (j : Fin 5),
      fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single j 1) =
        deriv (deriv (fun t : ℝ => f (x + t • Pi.single j 1))) 0 := fun j => by
    let γ : ℝ → Coord5 := fun t => x + t • Pi.single j 1
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ_d : ∀ t, HasDerivAt γ (Pi.single j 1) t := fun t => by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (Pi.single j (1 : ℝ))).const_add x
    have hγ_cont : Continuous γ := by fun_prop
    have hd1_ev : deriv (fun t => f (γ t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => fderiv ℝ f (γ t) (Pi.single j 1)) := by
      have hopen : γ ⁻¹' endDomain R ∈ 𝓝 (0 : ℝ) :=
        hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact (isOpen_endDomain R).mem_nhds hx)
      filter_upwards [hopen] with t ht
      have hdt : DifferentiableAt ℝ f (γ t) :=
        (hf_sm.contDiffAt ((isOpen_endDomain R).mem_nhds ht)).differentiableAt (by simp)
      exact (hdt.hasFDerivAt.comp_hasDerivAt t (hγ_d t)).deriv
    have hsm1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y (Pi.single j 1)) (endDomain R) := by
      have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) (endDomain R) :=
        hf_sm.fderiv_of_isOpen (isOpen_endDomain R) (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Coord5)).contDiff.comp_contDiffOn hfd
    have hd2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) (γ 0) :=
      (hsm1.contDiffAt ((isOpen_endDomain R).mem_nhds (by rw [hγ0]; exact hx))).differentiableAt (by simp)
    rw [hd1_ev.deriv_eq]
    have hc := (hd2.hasFDerivAt.comp_hasDerivAt 0 (hγ_d 0)).deriv
    rw [hγ0] at hc
    exact hc.symm
  -- Along `t ↦ x + t e₁`: `f (x + t e₁) = t² * h12 (x + t e₁)`, whose 2nd deriv at `0` is `2 * h12 x`!
  -- Along `t ↦ x + t e₂`: `f (x + t e₂) = -t² * h12 (x + t e₂)`, whose 2nd deriv at `0` is `-2 * h12 x`!
  have h2_of_t2 : ∀ (c : ℝ) (g : ℝ → ℝ), ContDiffAt ℝ 2 g 0 →
      deriv (deriv (fun t : ℝ => c * t ^ 2 * g t)) 0 = 2 * c * g 0 := by
    intro c g hg
    have hg1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (deriv g t) t := by
      have hev := hg.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)
      filter_upwards [hev] with t ht
      exact (ht.differentiableAt (by simp)).hasDerivAt
    have hd1 : deriv (fun t : ℝ => c * t ^ 2 * g t) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => 2 * c * t * g t + c * t ^ 2 * deriv g t) := by
      filter_upwards [hg1] with t ht
      have h1 : HasDerivAt (fun s : ℝ => c * s ^ 2) (2 * c * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul c using 1; ring
      exact (h1.mul ht).deriv
    rw [hd1.deriv_eq]
    have hg0 : HasDerivAt g (deriv g 0) 0 := (hg.differentiableAt (by simp)).hasDerivAt
    have hg'0 : DifferentiableAt ℝ (deriv g) 0 := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := hg.fderiv_right (m := 1) (by norm_num)
      have h2 : ContDiffAt ℝ 1 (fun t => fderiv ℝ g t 1) 0 :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 h1
      have heq : deriv g = fun t => fderiv ℝ g t 1 := funext fun t => (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := g) (x := t)).symm
      rw [heq]
      exact h2.differentiableAt (by simp)
    have hA : HasDerivAt (fun t : ℝ => 2 * c * t * g t) (2 * c * g 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * c * t) (2 * c) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * c)
      convert h1.mul hg0 using 1; ring
    have hB : HasDerivAt (fun t : ℝ => c * t ^ 2 * deriv g t) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => c * t ^ 2) 0 0 := by
        convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul c using 1; ring
      convert h1.mul hg'0.hasDerivAt using 1; ring
    have hAB : HasDerivAt (fun t : ℝ => 2 * c * t * g t + c * t ^ 2 * deriv g t) (2 * c * g 0) 0 := by
      simpa only [add_zero] using hA.fun_add hB
    exact hAB.deriv
  have hf1 : (fun t : ℝ => f (x + t • Pi.single (1 : Fin 5) (1 : ℝ))) =
      (fun t : ℝ => 1 * t ^ 2 * h12 (x + t • Pi.single (1 : Fin 5) (1 : ℝ))) := by
    ext t; simp [f, hx1, hx2]
  have hf2 : (fun t : ℝ => f (x + t • Pi.single (2 : Fin 5) (1 : ℝ))) =
      (fun t : ℝ => (-1) * t ^ 2 * h12 (x + t • Pi.single (2 : Fin 5) (1 : ℝ))) := by
    ext t; simp [f, hx1, hx2]
  have hg12_1 : ContDiffAt ℝ 2 (fun t : ℝ => h12 (x + t • Pi.single (1 : Fin 5) (1 : ℝ))) 0 :=
    ContDiffAt.comp 0
      (by simpa using (h12_sm.contDiffAt ((isOpen_endDomain R).mem_nhds hx)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hg12_2 : ContDiffAt ℝ 2 (fun t : ℝ => h12 (x + t • Pi.single (2 : Fin 5) (1 : ℝ))) 0 :=
    ContDiffAt.comp 0
      (by simpa using (h12_sm.contDiffAt ((isOpen_endDomain R).mem_nhds hx)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hlap0 : laplacian12 f x = 0 := by
    unfold laplacian12
    rw [hdir2 1, hdir2 2, hf1, hf2, h2_of_t2 1 _ hg12_1, h2_of_t2 (-1) _ hg12_2]
    simp
  change (1 / 4 : ℝ) * laplacian12 f x = 0
  rw [hlap0, mul_zero]

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
