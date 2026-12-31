/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.ResolventJet
public import TruthMines.Core.Analysis.HolderSpaces.Derivative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The sharp-order Hölder gain at the resolvent endpoint

The second derivative bound is integrated at small times, while the
third derivative bound controls spatial differences at large times.
Splitting time at the square of the distance gives exactly the original
Hölder exponent, with no loss and no smooth approximation assumption.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem small_power_integral {α r : ℝ} (ha : 0 < α) (hr : 0 < r) :
    (∫ t : ℝ in Ioc 0 (r^2), t^((α-2)/2)) = 2/α*r^α := by
  have hq : -1 < (α-2)/2 := by linarith
  rw [← intervalIntegral.integral_of_le (sq_nonneg r), integral_rpow (Or.inl hq),
    Real.zero_rpow (by linarith : (α-2)/2+1 ≠ 0), sub_zero]
  have hp : (r^2)^((α-2)/2+1) = r^α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [hp]
  have hz : (α-2)/2+1 ≠ 0 := by linarith
  field_simp [ha.ne', hz]
  ring

private theorem large_power_integral {α r : ℝ} (ha : α < 1) (hr : 0 < r) :
    r * (∫ t : ℝ in Ioi (r^2), t^((α-3)/2)) = 2/(1-α)*r^α := by
  have hq : (α-3)/2 < -1 := by linarith
  rw [integral_Ioi_rpow_of_lt hq (sq_pos_of_ne_zero hr.ne')]
  have hp : (r^2)^((α-3)/2+1) = r^(α-1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [hp, Real.rpow_sub_one hr.ne']
  have hz : (α-3)/2+1 ≠ 0 := by linarith
  have ho : 1-α ≠ 0 := by linarith
  have ho' : α-1 ≠ 0 := by linarith
  field_simp [hr.ne', hz, ho, ho']
  ring_nf
  calc
    _ = (-1+α)*(-1+α)⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ (by linarith : -1+α ≠ 0)

/-- Constant of the endpoint Schauder bound (no Hölder exponent loss). -/
def schauderHolderFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (α : ℝ≥0) : ℝ :=
  (4/(α:ℝ))*heatMoment E 2 α + (2/(1-(α:ℝ)))*heatMoment E 3 α

theorem schauderHolderFactor_nonneg {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 ≤ schauderHolderFactor E α := by
  have h₂ := heatMoment_nonneg (E := E) 2 α
  have h₃ := heatMoment_nonneg (E := E) 3 α
  have hA : (0:ℝ) < α := by exact_mod_cast hα₀
  have hB : (α:ℝ) < 1 := by exact_mod_cast hα₁
  unfold schauderHolderFactor
  positivity

/-- The integrated second derivative has the full Hölder exponent α.
Small times are controlled by second derivatives and large times by
third derivatives. -/
theorem resolventJet_two_diff_le {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (hH : HolderWith H α f)
    (x y : E) :
    ‖resolventJet lam 2 f x - resolventJet lam 2 f y‖ ≤
      (H:ℝ)*schauderHolderFactor E α*‖x-y‖^(α:ℝ) := by
  by_cases hxy : x = y
  · subst y
    have h := schauderHolderFactor_nonneg (E := E) hα₀ hα₁
    rw [sub_self, norm_zero, sub_self, norm_zero]
    positivity
  let r := ‖x-y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ha : (0:ℝ) < α := by exact_mod_cast hα₀
  have ha' : (α:ℝ) < 1 := by exact_mod_cast hα₁
  let g : ℝ → E [×(2:ℕ)]→L[ℝ] F := fun t =>
    Real.exp (-lam*t) • (heatJet t 2 f x-heatJet t 2 f y)
  have hg : IntegrableOn g (Ioi 0) := by
    have h₁ := resolventJet_integrable hlam hf hM hb hα₀ hα₁.le hH 2 le_rfl x
    have h₂ := resolventJet_integrable hlam hf hM hb hα₀ hα₁.le hH 2 le_rfl y
    have h := h₁.sub h₂
    apply h.congr_fun ?_ measurableSet_Ioi
    intro t ht
    change _ = Real.exp (-lam*t) • (heatJet t 2 f x - heatJet t 2 f y)
    rw [smul_sub]
    rfl
  have hsplit : (∫ t in Ioi 0, g t) = (∫ t in Ioc 0 (r^2), g t)+(∫ t in Ioi (r^2), g t) := by
    rw [← Ioc_union_Ioi_eq_Ioi (sq_nonneg r)]
    apply setIntegral_union (Set.disjoint_left.2 fun t ht ht' => ht'.not_ge ht.2)
      measurableSet_Ioi
    · exact hg.mono_set fun _ ht => ht.1
    · exact hg.mono_set fun _ ht => lt_of_le_of_lt (sq_nonneg r) ht
  have heq : resolventJet lam 2 f x - resolventJet lam 2 f y = ∫ t in Ioi 0, g t := by
    rw [resolventJet, resolventJet, ← integral_sub
      (resolventJet_integrable hlam hf hM hb hα₀ hα₁.le hH 2 le_rfl x)
      (resolventJet_integrable hlam hf hM hb hα₀ hα₁.le hH 2 le_rfl y)]
    simp only [g, smul_sub]
  let A := (2:ℝ)*(H:ℝ)*heatMoment E 2 α
  let B := (H:ℝ)*heatMoment E 3 α*r
  have hA : 0 ≤ A := by have := heatMoment_nonneg (E := E) 2 α; dsimp [A]; positivity
  have hB : 0 ≤ B := by have := heatMoment_nonneg (E := E) 3 α; dsimp [B]; positivity
  have hs : IntegrableOn (fun t : ℝ => t^(((α:ℝ)-2)/2)) (Ioc 0 (r^2)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (sq_nonneg r)]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hl : IntegrableOn (fun t : ℝ => t^(((α:ℝ)-3)/2)) (Ioi (r^2)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (sq_pos_of_ne_zero hr.ne')
  have hsmall : ‖∫ t in Ioc 0 (r^2), g t‖ ≤ A*(2/(α:ℝ)*r^(α:ℝ)) := by
    rw [← small_power_integral ha hr, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hs.const_mul A)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htpos := ht.1
    change ‖Real.exp (-lam*t) • (heatJet t 2 f x - heatJet t 2 f y)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ 1 * ‖heatJet t 2 f x - heatJet t 2 f y‖ := by
        gcongr
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ ≤ 1 * (‖heatJet t 2 f x‖ + ‖heatJet t 2 f y‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_one
      _ ≤ 1 * (((H:ℝ)*heatMoment E 2 α*t^(((α:ℝ)-2)/2))+
        ((H:ℝ)*heatMoment E 2 α*t^(((α:ℝ)-2)/2))) := by
        gcongr
        · exact_mod_cast norm_heatJet_succ_le htpos 1 hf hM hb hα₁.le hH x
        · exact_mod_cast norm_heatJet_succ_le htpos 1 hf hM hb hα₁.le hH y
      _ = _ := by dsimp [A]; ring
  have hlarge : ‖∫ t in Ioi (r^2), g t‖ ≤
      (H:ℝ)*heatMoment E 3 α*(2/(1-(α:ℝ))*r^(α:ℝ)) := by
    rw [← large_power_integral ha' hr]
    have he : (H:ℝ)*heatMoment E 3 α*(r*∫ t : ℝ in Ioi (r^2), t^(((α:ℝ)-3)/2)) =
       ∫ t in Ioi (r^2), B*t^(((α:ℝ)-3)/2) := by rw [integral_const_mul]; dsimp [B]; ring
    rw [he]
    apply norm_integral_le_of_norm_le (hl.const_mul B)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_of_le_of_lt (sq_nonneg r) ht
    change ‖Real.exp (-lam*t) • (heatJet t 2 f x - heatJet t 2 f y)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ 1 * ‖heatJet t 2 f x - heatJet t 2 f y‖ := by
        gcongr
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ ≤ 1*((H:ℝ)*heatMoment E 3 α*t^(((α:ℝ)-3)/2)*‖x-y‖) :=
        mul_le_mul_of_nonneg_left (heatJet_two_diff_le htpos hf hM hb hα₁.le hH x y) zero_le_one
      _ = _ := by dsimp [B,r]; ring
  rw [heq, hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hsmall hlarge).trans_eq ?_)
  dsimp [A,schauderHolderFactor,r]
  ring

theorem resolventJet_two_holderWith {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (hH : HolderWith H α f) :
    HolderWith (⟨(H:ℝ)*schauderHolderFactor E α,
      mul_nonneg H.coe_nonneg (schauderHolderFactor_nonneg hα₀ hα₁)⟩ : ℝ≥0)
      α (resolventJet lam 2 f) := by
  apply (holderWith_iff_differenceQuotient_le _ α _).2
  intro z
  have hp : 0 < dist z.val.1 z.val.2 ^ (α:ℝ) :=
    Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
  rw [differenceQuotient, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  change _ ≤ (H:ℝ)*schauderHolderFactor E α*dist z.val.1 z.val.2^(α:ℝ)
  rw [dist_eq_norm]
  exact resolventJet_two_diff_le hlam hf hM hb hα₀ hα₁ hH z.val.1 z.val.2

theorem heatResolvent_contDiff_two {lam : ℝ} (hlam : 0 < lam) {f : E → F}
    (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M)
    {H α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (hH : HolderWith H α f) :
    ContDiff ℝ 2 (heatResolvent lam f) := by
  apply (contDiff_nat_iff_continuous_differentiable (n := 2)).2
  constructor
  · intro n hn
    rw [iteratedFDeriv_heatResolvent hlam hf hM hb hα₀ hα₁.le hH n hn]
    by_cases he : n = 2
    · subst n
      exact (resolventJet_two_holderWith hlam hf hM hb hα₀ hα₁ hH).continuous hα₀
    · have hn' : n ≤ 1 := by omega
      exact continuous_iff_continuousAt.2 fun z =>
        (resolventJet_hasFDerivAt hlam hf hM hb hα₀ hα₁.le hH n hn' z).continuousAt
  · intro n hn
    rw [iteratedFDeriv_heatResolvent hlam hf hM hb hα₀ hα₁.le hH n (le_of_lt hn)]
    have hn' : n ≤ 1 := by omega
    exact fun z =>
      (resolventJet_hasFDerivAt hlam hf hM hb hα₀ hα₁.le hH n hn' z).differentiableAt

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
