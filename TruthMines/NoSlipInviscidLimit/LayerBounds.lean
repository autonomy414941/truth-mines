module

public import TruthMines.NoSlipInviscidLimit.Layer

/-!
# Integral bounds for the wall layer velocity

At scale `h` the wall layer velocity has squared `L²` norm `O(h)`, and the interior field has
squared gradient norm `O(1/h)`, uniformly in time.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

variable (Ω : SmoothDomain)

theorem norm_unit (i : Fin 2) : ‖unit i‖ = 1 := by simp

theorem frob_self (A : Plane →L[ℝ] Plane) : frob A A = ∑ i, ‖A (unit i)‖ ^ 2 := by
  simp [frob]

theorem frob_self_nonneg (A : Plane →L[ℝ] Plane) : 0 ≤ frob A A := by
  rw [frob_self]
  positivity

theorem frob_self_le (A : Plane →L[ℝ] Plane) : frob A A ≤ 2 * ‖A‖ ^ 2 := by
  have h : ∀ i, ‖A (unit i)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    intro i
    have := A.le_opNorm (unit i)
    rw [norm_unit, mul_one] at this
    gcongr
  rw [frob_self, Fin.sum_univ_two]
  linarith [h 0, h 1]

/-- Pointwise bounds: the wall layer velocity is bounded and supported in the strip, and the
gradient of the interior field is bounded, except for a term of size `1/h` in the strip. -/
theorem exists_pointwise_bounds {f : ℝ → Plane → ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) (T : ℝ) :
    ∃ C h₀ : ℝ, 1 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ t ∈ Icc 0 T,
      (∀ z, Ω.ρ z = 0 → f t z = 0) → ∀ x ∈ Ω.carrier,
        ‖wallLayer Ω h (f t) x‖ ≤ (Ω.strip h).indicator (fun _ => C) x ∧
        ‖fderiv ℝ (innerField Ω h (f t)) x‖ ≤ C + (Ω.strip h).indicator (fun _ => C / h) x := by
  obtain ⟨C₁, δ, hC₁, hδ, hvan⟩ := exists_bound_of_vanishing Ω hf T
  obtain ⟨C₂, hC₂, hcut⟩ := exists_bound_cutoff Ω Ω.isCompact_closure 2
  obtain ⟨C₃, hC₃, hbd⟩ := exists_bound_param hf T Ω.isCompact_closure
  let r : ℝ := ‖rot‖
  have hr : 0 ≤ r := norm_nonneg rot
  let P : ℝ := C₃ + 2 * C₁ * C₂ ^ 2 + (C₂ * C₃ + 2 * C₂ ^ 2 * C₃ + 2 * C₂ ^ 3 * C₁)
  have hP₁ : C₃ + 2 * C₁ * C₂ ^ 2 ≤ P := by
    have : 0 ≤ C₂ * C₃ + 2 * C₂ ^ 2 * C₃ + 2 * C₂ ^ 3 * C₁ := by positivity
    simp only [P]
    linarith
  have hP₂ : C₂ * C₃ + 2 * C₂ ^ 2 * C₃ + 2 * C₂ ^ 3 * C₁ ≤ P := by
    have : 0 ≤ C₃ + 2 * C₁ * C₂ ^ 2 := by positivity
    simp only [P]
    linarith
  have hP₃ : C₃ ≤ P := by
    have : 0 ≤ 2 * C₁ * C₂ ^ 2 := by positivity
    linarith
  have hP : 0 ≤ P := by linarith
  have hC : 1 ≤ 1 + r * P := by nlinarith [mul_nonneg hr hP]
  refine ⟨1 + r * P, min 1 (δ / 2), hC, lt_min one_pos (by positivity), min_le_left _ _,
    fun h hh hle t ht hzero x hx => ?_⟩
  have hh1 : h ≤ 1 := hle.trans (min_le_left _ _)
  have hh2 : 2 * h ≤ δ := by
    have := hle.trans (min_le_right _ _)
    linarith
  have hxK : x ∈ closure Ω.carrier := subset_closure hx
  have hfs : ContDiff ℝ ∞ (f t) := contDiff_slice hf t
  have hζ : ContDiff ℝ ∞ (cutoff Ω h) := contDiff_cutoff Ω h
  have hf0 := hbd t ht x hxK 0 (by norm_num)
  have hf1 := hbd t ht x hxK 1 (by norm_num)
  have hf2 := hbd t ht x hxK 2 le_rfl
  by_cases hs : x ∈ Ω.strip h
  · rw [indicator_of_mem hs, indicator_of_mem hs]
    have hfx : |f t x| ≤ C₁ * (2 * h) :=
      (hvan t ht hzero x hx (hs.2.trans hh2)).trans (by gcongr; exact hs.2)
    have hc0 := hcut h hh hh1 0 (by norm_num) x hxK
    have hc1 := hcut h hh hh1 1 (by norm_num) x hxK
    have hc2 := hcut h hh hh1 2 le_rfl x hxK
    constructor
    · have h1 : wallLayer Ω h (f t) x = (1 - cutoff Ω h x) • rotGrad (f t) x +
          f t x • rotGrad (fun y => 1 - cutoff Ω h y) x := by
        rw [wallLayer]
        exact rotGrad_mul (a := fun y => 1 - cutoff Ω h y)
          (((contDiff_const.sub hζ).differentiable (by simp)) x) ((hfs.differentiable (by simp)) x)
      have h2 : ‖rotGrad (f t) x‖ ≤ r * C₃ := by
        rw [rotGrad_eq]
        refine (rot.le_opNorm _).trans ?_
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        gcongr
      have h3 : ‖rotGrad (fun y => 1 - cutoff Ω h y) x‖ ≤ r * (C₂ * (C₂ / h)) := by
        rw [rotGrad_eq, fderiv_const_sub]
        refine (rot.le_opNorm _).trans ?_
        rw [norm_neg, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        rw [pow_one] at hc1
        gcongr
      have h4 : ‖(1 - cutoff Ω h x)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [cutoff_nonneg Ω h x, cutoff_le_one Ω h x]
      rw [h1]
      calc ‖(1 - cutoff Ω h x) • rotGrad (f t) x + f t x • rotGrad (fun y => 1 - cutoff Ω h y) x‖
          ≤ ‖(1 - cutoff Ω h x)‖ * ‖rotGrad (f t) x‖ +
              |f t x| * ‖rotGrad (fun y => 1 - cutoff Ω h y) x‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs (f t x)]
        _ ≤ 1 * (r * C₃) + C₁ * (2 * h) * (r * (C₂ * (C₂ / h))) := by gcongr
        _ = r * (C₃ + 2 * C₁ * C₂ ^ 2) := by field_simp
        _ ≤ 1 + r * P := by
            have := mul_le_mul_of_nonneg_left hP₁ hr
            linarith
    · have h1 : ‖iteratedFDeriv ℝ 2 (fun y => cutoff Ω h y * f t y) x‖ ≤
          (C₂ * C₃ + 2 * C₂ ^ 2 * C₃ + 2 * C₂ ^ 3 * C₁) / h := by
        refine (norm_iteratedFDeriv_mul_le hζ hfs x (n := 2) (by norm_num)).trans ?_
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have hf0' : ‖iteratedFDeriv ℝ 0 (f t) x‖ ≤ C₁ * (2 * h) := by
          rw [norm_iteratedFDeriv_zero]
          exact hfx
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_one_right,
          Nat.cast_ofNat, Nat.choose_self, Nat.add_one_sub_one, pow_zero, mul_one,
          pow_one] at hc0 hc1 ⊢
        calc ‖iteratedFDeriv ℝ 0 (cutoff Ω h) x‖ * ‖iteratedFDeriv ℝ 2 (f t) x‖ +
              2 * ‖iteratedFDeriv ℝ 1 (cutoff Ω h) x‖ * ‖iteratedFDeriv ℝ 1 (f t) x‖ +
              ‖iteratedFDeriv ℝ 2 (cutoff Ω h) x‖ * ‖iteratedFDeriv ℝ 0 (f t) x‖
            ≤ C₂ * C₃ + 2 * (C₂ * (C₂ / h)) * C₃ + C₂ * (C₂ / h) ^ 2 * (C₁ * (2 * h)) := by gcongr
          _ = C₂ * C₃ + (2 * C₂ ^ 2 * C₃ + 2 * C₂ ^ 3 * C₁) / h := by
              field_simp
              ring
          _ ≤ C₂ * C₃ / h + (2 * C₂ ^ 2 * C₃ + 2 * C₂ ^ 3 * C₁) / h := by
              gcongr
              rw [le_div_iff₀ hh]
              exact mul_le_of_le_one_right (by positivity) hh1
          _ = _ := by ring
      have h2 := norm_fderiv_rotGrad_le (hζ.mul hfs) x
      calc ‖fderiv ℝ (innerField Ω h (f t)) x‖
          ≤ r * ((C₂ * C₃ + 2 * C₂ ^ 2 * C₃ + 2 * C₂ ^ 3 * C₁) / h) := h2.trans (by gcongr)
        _ ≤ r * (P / h) := by gcongr
        _ = r * P / h := by ring
        _ ≤ (1 + r * P) / h := by gcongr; linarith
        _ ≤ 1 + r * P + (1 + r * P) / h := by linarith
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, add_zero]
    have hfar : 2 * h < -(Ω.ρ x) := by
      by_contra hcon
      exact hs ⟨hx, not_lt.mp hcon⟩
    have hev := cutoff_eventuallyEq_one Ω hh hfar
    constructor
    · have h1 : (fun y => (1 - cutoff Ω h y) * f t y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hev] with y hy
        rw [hy]
        ring
      rw [wallLayer, rotGrad_eq, h1.fderiv_eq]
      simp
    · have h1 : (fun y => cutoff Ω h y * f t y) =ᶠ[𝓝 x] f t := by
        filter_upwards [hev] with y hy
        rw [hy, one_mul]
      have h2 := norm_fderiv_rotGrad_le (hζ.mul hfs) x
      rw [show iteratedFDeriv ℝ 2 (fun y => cutoff Ω h y * f t y) x = iteratedFDeriv ℝ 2 (f t) x from
        (h1.iteratedFDeriv ℝ 2).eq_of_nhds] at h2
      calc ‖fderiv ℝ (innerField Ω h (f t)) x‖ ≤ r * C₃ := h2.trans (by gcongr)
        _ ≤ r * P := by gcongr
        _ ≤ 1 + r * P := by linarith

/-- Integrals of functions bounded by a constant plus a multiple of the indicator of the strip. -/
theorem integral_le_of_strip {g : Plane → ℝ} {a b h : ℝ} (hg0 : ∀ x ∈ Ω.carrier, 0 ≤ g x)
    (hg : ∀ x ∈ Ω.carrier, g x ≤ a + (Ω.strip h).indicator (fun _ => b) x) :
    ∫ x in Ω.carrier, g x ≤ a * volume.real Ω.carrier + b * volume.real (Ω.strip h) := by
  have hstrip : Ω.carrier ∩ Ω.strip h = Ω.strip h := inter_eq_right.mpr fun x hx => hx.1
  have hi : Integrable (fun x => (Ω.strip h).indicator (fun _ => b) x)
      (volume.restrict Ω.carrier) := (integrable_const b).indicator (Ω.measurableSet_strip h)
  calc ∫ x in Ω.carrier, g x
      ≤ ∫ x in Ω.carrier, (a + (Ω.strip h).indicator (fun _ => b) x) :=
        integral_mono_of_nonneg (ae_restrict_of_forall_mem Ω.measurableSet_carrier hg0)
          ((integrable_const a).add hi) (ae_restrict_of_forall_mem Ω.measurableSet_carrier hg)
    _ = a * volume.real Ω.carrier + b * volume.real (Ω.strip h) := by
        rw [integral_add (integrable_const a) hi, setIntegral_indicator (Ω.measurableSet_strip h),
          hstrip, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
        ring

/-- Integral bounds, uniform in time and in the scale. -/
theorem exists_layer_bounds {f : ℝ → Plane → ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) (T : ℝ) :
    ∃ C h₀ : ℝ, 1 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ t ∈ Icc 0 T,
      (∀ z, Ω.ρ z = 0 → f t z = 0) →
        ∫ x in Ω.carrier, ‖wallLayer Ω h (f t) x‖ ≤ C * h ∧
        ∫ x in Ω.carrier, ‖wallLayer Ω h (f t) x‖ ^ 2 ≤ C * h ∧
        ∫ x in Ω.carrier, frob (fderiv ℝ (innerField Ω h (f t)) x)
          (fderiv ℝ (innerField Ω h (f t)) x) ≤ C / h := by
  obtain ⟨C₁, h₁, hC₁, hh₁, hh₁', hpt⟩ := exists_pointwise_bounds Ω hf T
  obtain ⟨C₀, h₂, hC₀, hh₂, hvol⟩ := Ω.exists_strip_volume
  let V : ℝ := volume.real Ω.carrier
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨1 + 4 * C₁ ^ 2 * (V + C₀), min h₁ h₂, ?_, lt_min hh₁ hh₂, (min_le_left _ _).trans hh₁',
    fun h hh hle t ht hzero => ?_⟩
  · have : 0 ≤ 4 * C₁ ^ 2 * (V + C₀) := by positivity
    linarith
  have hh1 : h ≤ 1 := hle.trans ((min_le_left _ _).trans hh₁')
  have hb := hpt h hh (hle.trans (min_le_left _ _)) t ht hzero
  have hs := hvol h hh (hle.trans (min_le_right _ _))
  have hs0 : 0 ≤ volume.real (Ω.strip h) := measureReal_nonneg
  have hC₁2 : C₁ ≤ C₁ ^ 2 := le_self_pow₀ hC₁ (by norm_num)
  have hmain : C₁ ^ 2 * (C₀ * h) ≤ (1 + 4 * C₁ ^ 2 * (V + C₀)) * h := by
    have h1 : 0 ≤ C₁ ^ 2 * V := by positivity
    have h2 : 0 ≤ C₁ ^ 2 * C₀ := by positivity
    calc C₁ ^ 2 * (C₀ * h) = C₁ ^ 2 * C₀ * h := by ring
      _ ≤ (1 + 4 * C₁ ^ 2 * (V + C₀)) * h := by
          gcongr
          nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc ∫ x in Ω.carrier, ‖wallLayer Ω h (f t) x‖
        ≤ 0 * V + C₁ * volume.real (Ω.strip h) :=
          integral_le_of_strip Ω (fun x _ => norm_nonneg _) fun x hx => by
            rw [zero_add]
            exact (hb x hx).1
      _ ≤ C₁ ^ 2 * (C₀ * h) := by
          rw [zero_mul, zero_add]
          gcongr
      _ ≤ _ := hmain
  · calc ∫ x in Ω.carrier, ‖wallLayer Ω h (f t) x‖ ^ 2
        ≤ 0 * V + C₁ ^ 2 * volume.real (Ω.strip h) :=
          integral_le_of_strip Ω (fun x _ => by positivity) fun x hx => by
            have h1 := (hb x hx).1
            rw [zero_add]
            by_cases hx' : x ∈ Ω.strip h
            · rw [indicator_of_mem hx'] at h1 ⊢
              gcongr
            · rw [indicator_of_notMem hx'] at h1 ⊢
              have : ‖wallLayer Ω h (f t) x‖ = 0 := le_antisymm h1 (norm_nonneg _)
              rw [this]
              norm_num
      _ ≤ C₁ ^ 2 * (C₀ * h) := by
          rw [zero_mul, zero_add]
          gcongr
      _ ≤ _ := hmain
  · calc ∫ x in Ω.carrier, frob (fderiv ℝ (innerField Ω h (f t)) x)
          (fderiv ℝ (innerField Ω h (f t)) x)
        ≤ 4 * C₁ ^ 2 * V + 4 * C₁ ^ 2 / h ^ 2 * volume.real (Ω.strip h) :=
          integral_le_of_strip Ω (fun x _ => frob_self_nonneg _) fun x hx => by
            have h1 := (hb x hx).2
            refine (frob_self_le _).trans ?_
            by_cases hx' : x ∈ Ω.strip h
            · rw [indicator_of_mem hx'] at h1 ⊢
              calc 2 * ‖fderiv ℝ (innerField Ω h (f t)) x‖ ^ 2
                  ≤ 2 * (C₁ + C₁ / h) ^ 2 := by gcongr
                _ ≤ 2 * (2 * (C₁ ^ 2 + (C₁ / h) ^ 2)) := by
                    gcongr
                    exact add_sq_le
                _ = 4 * C₁ ^ 2 + 4 * C₁ ^ 2 / h ^ 2 := by ring
            · rw [indicator_of_notMem hx', add_zero] at h1 ⊢
              calc 2 * ‖fderiv ℝ (innerField Ω h (f t)) x‖ ^ 2 ≤ 2 * C₁ ^ 2 := by gcongr
                _ ≤ 4 * C₁ ^ 2 := by nlinarith [sq_nonneg C₁]
      _ ≤ 4 * C₁ ^ 2 * V + 4 * C₁ ^ 2 / h ^ 2 * (C₀ * h) := by gcongr
      _ = 4 * C₁ ^ 2 * V + 4 * C₁ ^ 2 * C₀ / h := by field_simp
      _ ≤ 4 * C₁ ^ 2 * V / h + 4 * C₁ ^ 2 * C₀ / h := by
          gcongr
          rw [le_div_iff₀ hh]
          exact mul_le_of_le_one_right (by positivity) hh1
      _ = 4 * C₁ ^ 2 * (V + C₀) / h := by ring
      _ ≤ (1 + 4 * C₁ ^ 2 * (V + C₀)) / h := by
          gcongr
          linarith

end TruthMines.NoSlipInviscidLimit
