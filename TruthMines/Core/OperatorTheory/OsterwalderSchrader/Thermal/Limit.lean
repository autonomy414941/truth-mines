module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Covariance
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Lehmann
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

/-!
# Physical connected decay from a thermal pressure estimate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace
open Filter
open scoped Topology NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit

variable {I : Type*} {l : Filter I}
variable {G : I → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)]
  [∀ i, CompleteSpace (G i)]
variable {a : I → ℝ} {p w n : I → ℕ} {m : ℝ}

/-- A bounded physical width and a fixed physical delay eventually fit with
room for four copies of the slab and for twice the delay. -/
theorem eventual_room (ha : ∀ i, 0 < a i)
    (hP : Tendsto (fun i => a i * p i) l atTop)
    (hw : ∃ B : ℝ, ∀ᶠ i in l, a i * w i ≤ B)
    {t : ℝ} (ht : Tendsto (fun i => a i * n i) l (𝓝 t)) :
    ∀ᶠ i in l, 4*w i < p i ∧ 2*w i + 2*n i < p i := by
  obtain ⟨B, hB⟩ := hw
  filter_upwards [hB, ht.eventually (gt_mem_nhds (show t < t+1 by linarith)),
    hP.eventually (eventually_gt_atTop (4*B)),
    hP.eventually (eventually_gt_atTop (2*B+2*(t+1)))] with i wi ni h₁ h₂
  constructor
  · have : a i * ((4*w i : ℕ) : ℝ) < a i * p i := by
      push_cast
      linarith only [wi, h₁]
    exact_mod_cast (lt_of_mul_lt_mul_left this (ha i).le)
  · have : a i * ((2*w i + 2*n i : ℕ) : ℝ) < a i * p i := by
      push_cast
      linarith only [wi, ni, h₂]
    exact_mod_cast (lt_of_mul_lt_mul_left this (ha i).le)

variable (T : ∀ i, ThermalTransfer (G i))

/-- A pure exponential bound on the reciprocal purity defect. -/
theorem defect_tendsto_zero (hm : 0 < m)
    (hP : Tendsto (fun i => a i * p i) l atTop)
    (hp : ∀ᶠ i in l, 0 < p i)
    (hd : ∀ᶠ i in l, (T i).defect (p i) ≤ Real.exp (-m * (a i * p i))) :
    Tendsto (fun i => (T i).defect (p i)) l (𝓝 0) := by
  have hu : Tendsto (fun i => Real.exp (-m * (a i * p i))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hP.const_mul_atTop_of_neg (neg_lt_zero.mpr hm))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hp.mono (fun i hi => (T i).defect_nonneg hi)) hd

variable [l.NeBot]

/-- Passage to positive physical times. The operator norms and the
four-slab traces are allowed to grow. Only their indicated weighted trace
condition is needed. -/
theorem pass_covariance (ha : ∀ i, 0 < a i) (hm : 0 < m)
    (hP : Tendsto (fun i => a i * p i) l atTop)
    (hw : ∃ B : ℝ, ∀ᶠ i in l, a i * w i ≤ B)
    {t : ℝ} (ht : Tendsto (fun i => a i * n i) l (𝓝 t))
    (hd : ∀ᶠ i in l, (T i).defect (p i) ≤ Real.exp (-m * (a i * p i)))
    (A : ∀ i, G i →L[ℂ] G i)
    (hD : Tendsto (fun i => (T i).defect (p i) * (T i).fourth (p i) (w i) (A i)) l (𝓝 0))
    {k : I → ℕ} (hk : ∀ᶠ i in l, 2*n i ≤ k i ∧ 2*w i + k i < p i)
    {c₀ c₁ c₂ : ℂ}
    (h₀ : Tendsto (fun i => (T i).covariance (p i) (w i) 0 (A i)) l (𝓝 c₀))
    (h₁ : Tendsto (fun i => (T i).covariance (p i) (w i) (n i) (A i)) l (𝓝 c₁))
    (h₂ : Tendsto (fun i => (T i).covariance (p i) (w i) (k i) (A i)) l (𝓝 c₂)) :
    ‖c₁‖ ≤ ‖c₀‖ * Real.exp (-m * t) := by
  have hroom := eventual_room ha hP hw ht
  have he := defect_tendsto_zero T hm hP (hroom.mono (fun i hi => by omega)) hd
  have hb : Tendsto (fun i => Real.exp (-m * (a i * n i))) l (𝓝 (Real.exp (-m * t))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul ht)
  have hroot := (Real.continuous_sqrt.tendsto _).comp
    (((Real.continuous_sqrt.tendsto _).comp hD).mul (h₀.norm.add h₂.norm))
  have hlim := ((he.add hb).mul h₀.norm).add hroot
  rw [zero_add, Real.sqrt_zero, zero_mul, Real.sqrt_zero, add_zero, mul_comm] at hlim
  apply le_of_tendsto_of_tendsto h₁.norm hlim
  filter_upwards [hroom, hd, hk] with i hi hdi hki
  have hpow (k : ℕ) : Real.exp (-m * (a i * k)) = Real.exp (-m * a i) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow] at hdi
  simp only [Function.comp_apply, hpow]
  refine ((T i).covariance_bound hi.1 hi.2 (Real.exp_pos _).le hdi (A i)).trans ?_
  exact add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    ((T i).pair_le_endpoints hki.1 hki.2 _) (Real.sqrt_nonneg _)))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

