module

public import TruthMines.Results.VacuumCumulativeContinuation.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Endpoint coercivity on the late interval from zeroth order growth -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {M : Type*} [TopologicalSpace M] {dev : VacuumDevelopment4 M}
  {R Λ t : ℝ} {Φ : V → M} {g : Sym2Field4} {p : V}

def baseline (g : Sym2Field4) (R Λ K t : ℝ) := amplitude g R Λ * growth g R K t

structure Late (g : Sym2Field4) (R Λ K t : ℝ) : Prop where
  reach : Reach R t (-t)
  room : reserve Λ * (-t) * low g t ≤ 1/2
  small : tolerance Λ * baseline g R Λ K t *
    (avgCoefficient K ^ 2 * growth g R K t ^ 2 * (-t)^(1/2:ℝ)) ≤ 1

def Below (g : Sym2Field4) (R Λ K μ t : ℝ) :=
  ∀ s ∈ Icc (-R) t, Λ * energy g 1 s ≤ allowance g R K μ s

variable {K μ : ℝ}

theorem baseline_pos (hΛ : 2 ≤ Λ) (g : Sym2Field4) (R K t : ℝ) :
    0 < baseline g R Λ K t :=
  mul_pos (zero_lt_one.trans_le (amp_one hΛ _ _)) (growth_pos _ _ _ _)

theorem baseline_bound (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    Λ * energy g 0 t ≤ baseline g R Λ K t := by
  intro g
  have hl : 0 < Λ := by linarith
  have he := sliceCurvEnergy4_zero_gronwall_le dev hR hΛ W le_rfl ht.1 ht.2
  have hi : growth g R (36*Λ) t ≤ growth g R K t :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [(drive_bounds hΛ hk).1])
      (spent_nn W ht))
  have h := he.trans (mul_le_mul_of_nonneg_right hi (energy_nn g 0 (-R)))
  refine (mul_le_mul_of_nonneg_left h hl.le).trans ?_
  change Λ*(growth g R K t * energy g 0 (-R)) ≤ (1+Λ*energy g 0 (-R))*growth g R K t
  linarith only [growth_pos g R K t]

theorem baseline_cap (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) :
    let g := dev.pullbackMetric Φ
    PastCap g R t 0 (baseline g R Λ K t) := by
  intro g s hs
  have hi := in_past ht hs
  exact (unweighted hΛ W hi 0).trans ((baseline_bound hR hΛ hk W hi).trans
    (mul_le_mul_of_nonneg_left
      (growth_mono W ht (drive_pos hΛ hk).le hs (right_mem_Icc.mpr ht.1) hs.2)
      (zero_le_one.trans (amp_one hΛ _ _))))

theorem upper_cap (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) (ht : t ∈ times R) (hμ : 0 ≤ μ)
    (hb : Below (dev.pullbackMetric Φ) R Λ K μ t) :
    let g := dev.pullbackMetric Φ
    PastCap g R t 1 (allowance g R K μ t) := by
  intro g s hs
  exact (unweighted hΛ W (in_past ht hs) 1).trans ((hb s hs).trans
    (allowance_mono W ht (drive_pos hΛ hk).le hμ hs (right_mem_Icc.mpr ht.1) hs.2))

theorem baseline_allowance (ht : t < 0) (hμ : amplitude g R Λ ≤ μ) (K : ℝ) :
    baseline g R Λ K t ≤ (-t) * allowance g R K μ t := by
  refine (mul_le_mul_of_nonneg_right hμ (growth_pos g R K t).le).trans_eq ?_
  unfold allowance
  field_simp [ht.ne]

theorem late_bound (hR : 0 < R) (hΛ : 2 ≤ Λ) (hk : driveRate Λ ≤ K)
    (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)
    (hμ : amplitude (dev.pullbackMetric Φ) R Λ ≤ μ)
    (hl : Late (dev.pullbackMetric Φ) R Λ K t)
    (hb : Below (dev.pullbackMetric Φ) R Λ K μ t) :
    let g := dev.pullbackMetric Φ
    let A := baseline g R Λ K t
    let X := allowance g R K μ t
    SafeSlice g t A X ∧ tolerance Λ * (A * quartic g t) ≤ X^2 := by
  intro g A X
  have ht := hl.reach.present
  have hm := (zero_le_one.trans (amp_one hΛ _ _)).trans hμ
  have h₀ := baseline_cap hR hΛ hk W ht
  have h₁ := upper_cap hΛ hk W ht hm hb
  have hs := baseline_allowance ht.2 hμ K
  have hA : 0 < A := baseline_pos hΛ _ _ _ _
  have hq := fourth_control hΛ W hl.reach 0 (drive_rate hΛ hk (by decide))
    (fun s hu => (h₀ s hu).trans hs) h₁
  have hc : tolerance Λ * (A * quartic g t) ≤ X^2 := by
    rw [← mul_assoc]
    have hh := mul_nonneg (zero_le_one.trans (tolerance_one Λ)) hA.le
    refine (mul_le_mul_of_nonneg_left hq hh).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (sq_nonneg _) hl.small
  have hx : (-t)⁻¹ * A ≤ X := (inv_mul_le_iff₀ (neg_pos.mpr ht.2)).mpr hs
  exact ⟨⟨hA,h₀ _ (right_mem_Icc.mpr ht.1),h₁ _ (right_mem_Icc.mpr ht.1),hx,
    (le_mul_of_one_le_left (mul_nonneg hA.le (fourth_nn _ _)) (tolerance_one Λ)).trans hc⟩,hc⟩

end TruthMines.Results.VacuumCumulativeContinuation
