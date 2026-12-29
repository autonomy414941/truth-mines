module
public import TruthMines.Results.MyersPerryRigidity.GradientCost
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Absorb the coupling before integrating. Only the unweighted sources
of the fixed cutoff fields are used on the transition region. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open UnadaptedReslicing MeasureTheory
namespace Multiplier

variable {V K T U : Set Vec5} {m : Sym2Field5} {f g e p : Scalar}

private theorem integral_step {D S : Set Vec4} {A B P Q : Vec4 → ℝ} {k l : ℝ}
    (hD : MeasurableSet D) (hS : MeasurableSet S) (hs : S ⊆ D)
    (ha : IntegrableOn A D) (hb : IntegrableOn B D)
    (hp : IntegrableOn P D) (hq : IntegrableOn Q D) (hl : 0 < l)
    (he : (∫ X in D, P X) ≤ ∫ X in D, Q X)
    (hin : ∀ X ∈ S, k*l*A X + Q X ≤ P X + l*B X)
    (hout : ∀ X ∈ D, X ∉ S → Q X ≤ P X + l*B X) :
    k * (∫ X in S, A X) ≤ ∫ X in D, B X := by
  have h₁ : IntegrableOn (fun X => k*l*S.indicator A X) D :=
    (ha.indicator hS).const_mul _
  have h₂ : IntegrableOn (fun X => l*B X) D := hb.const_mul _
  have h : (∫ X in D, k*l*S.indicator A X + Q X) ≤ ∫ X in D, P X + l*B X := by
    apply setIntegral_mono_on (h₁.add hq) (hp.add h₂) hD
    intro X hx
    simp only [Pi.add_apply]
    by_cases hX : X ∈ S
    · rw [indicator_of_mem hX]
      exact hin X hX
    · rw [indicator_of_notMem hX,mul_zero,zero_add]
      exact hout X hx hX
  rw [integral_add h₁ hq,integral_add hp h₂,integral_const_mul,integral_const_mul,
    setIntegral_indicator hS,inter_eq_self_of_subset_right hs] at h
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc,mul_comm l k]
  linarith only [h,he]

private theorem continuous_density (h : Patch m V) (hf : ContinuousOn f V) :
    ContinuousOn (density m f) (embed04CLM ⁻¹' V) :=
  ((nativeMetricDensity_smooth5 h.hg h.hd).continuousOn.mul hf).comp
    embed04CLM.continuous.continuousOn (fun _ hx => hx)

theorem estimate.inner (h : Patch m V) (hk : IsCompact K) (hi : K ⊆ V)
    (hu : IsOpen U) (ht : IsOpen T) (htu : T ⊆ U) (hK : ∀ x ∈ U, x 0 = 0 → x ∈ K)
    (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    {k l : ℝ} (hl : 0 < l) (he : estimate m U e p)
    (hin : ∀ x ∈ U, x 0 = 0 → x ∈ T → k*l*f x + p x ≤ e x + l*g x)
    (hout : ∀ x ∈ U, x 0 = 0 → x ∉ T → p x ≤ e x + l*g x) :
    k * (∫ X in embed04CLM ⁻¹' T, density m f X) ≤
      ∫ X in embed04CLM ⁻¹' U, density m g X := by
  obtain ⟨hs,hc⟩ := strip.closed_section hk hK
  have int {u : Scalar} (hh : ContinuousOn u V) :
      IntegrableOn (density m u) (embed04CLM ⁻¹' U) := by
    have hx : closure (embed04CLM ⁻¹' U) ⊆ embed04CLM ⁻¹' V := fun _ hy => hi (hs hy)
    exact ((continuous_density h hh).mono hx |>.integrableOn_compact hc).mono_set subset_closure
  have hz (X : Vec4) : embed04CLM X 0 = 0 := by rw [embed04CLM_apply]; rfl
  have hn {X : Vec4} (hX : X ∈ embed04CLM ⁻¹' U) :
      0 ≤ nativeMetricDensity5 m (embed04CLM X) :=
    (nativeMetricDensity_pos5 (h.hd _ (hi (hK _ hX (hz X))))).le
  apply integral_step (hu.preimage embed04CLM.continuous).measurableSet
    (ht.preimage embed04CLM.continuous).measurableSet (preimage_mono htu)
    (int hf) (int hg) he.1 he.2.1 hl he.2.2
  · intro X hX
    have hx : X ∈ embed04CLM ⁻¹' U := htu hX
    have H := mul_le_mul_of_nonneg_left (hin _ hx (hz X) hX) (hn hx)
    unfold density
    linarith only [H]
  · intro X hX hXt
    have H := mul_le_mul_of_nonneg_left (hout _ hX (hz X) hXt) (hn hX)
    unfold density
    linarith only [H]

theorem vanish_on_section (h : Patch m V) (hk : IsCompact K) (hi : K ⊆ V)
    (ht : IsOpen T) (hK : ∀ x ∈ T, x 0 = 0 → x ∈ K)
    (hf : ContinuousOn f V) (hn : ∀ x, 0 ≤ f x)
    {C : ℝ} (hb : ∀ k : ℝ, 0 < k → k * (∫ X in embed04CLM ⁻¹' T, density m f X) ≤ C) :
    ∀ X ∈ embed04CLM ⁻¹' T, f (embed04CLM X) = 0 := by
  let S := embed04CLM ⁻¹' T
  have ho : IsOpen S := ht.preimage embed04CLM.continuous
  obtain ⟨hs,hc⟩ := strip.closed_section hk hK
  have hv : closure S ⊆ embed04CLM ⁻¹' V := fun _ hy => hi (hs hy)
  have hsub : S ⊆ embed04CLM ⁻¹' V := subset_closure.trans hv
  have hg := continuous_density h hf
  have he : IntegrableOn (density m f) S :=
    ((hg.mono hv).integrableOn_compact hc).mono_set subset_closure
  have hp : 0 ≤ density m f := fun X => mul_nonneg (Real.sqrt_nonneg _) (hn _)
  have hz : (∫ X in S, density m f X) = 0 := by
    have h₀ : 0 ≤ ∫ X in S, density m f X := integral_nonneg hp
    by_contra hne
    have hpos := h₀.lt_of_ne (Ne.symm hne)
    obtain ⟨k,hk⟩ := exists_gt (max 0 (C/(∫ X in S, density m f X)))
    obtain ⟨hk₀,hk'⟩ := max_lt_iff.mp hk
    exact ((div_lt_iff₀ hpos).mp hk').not_ge (hb k hk₀)
  have heq := (integral_eq_zero_iff_of_nonneg hp he).mp hz
  have eq := Measure.eqOn_open_of_ae_eq heq ho (hg.mono hsub) continuousOn_const
  intro X hx
  exact (mul_eq_zero.mp (eq hx)).resolve_left (nativeMetricDensity_pos5 (h.hd _ (hsub hx))).ne'


end Multiplier

end TruthMines.Results.MyersPerryRigidity
