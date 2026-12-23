module

public import TruthMines.NoSlipInviscidLimit.Calculus

/-!
# Bounds for the wall cutoff

The cutoff at scale `h` has first and second derivatives bounded by `C / h` and `C / h²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace TruthMines.NoSlipInviscidLimit

/-- All derivatives of the smooth transition function are bounded. -/
theorem exists_bound_smoothTransition (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ i ≤ n, ∀ s : ℝ, ‖iteratedFDeriv ℝ i Real.smoothTransition s‖ ≤ C := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hone : ∀ i : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ s : ℝ, ‖iteratedFDeriv ℝ i Real.smoothTransition s‖ ≤ C := by
    intro i
    have hc : Continuous fun s => iteratedFDeriv ℝ i Real.smoothTransition s :=
      hsm.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max C 1, le_max_right _ _, fun s => ?_⟩
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · exact (hC s hs).trans (le_max_left _ _)
    · have hconst : ∃ c : ℝ, |c| ≤ 1 ∧ Real.smoothTransition =ᶠ[𝓝 s] fun _ => c := by
        rcases lt_or_ge s 0 with h | h
        · refine ⟨0, by simp, ?_⟩
          filter_upwards [Iio_mem_nhds h] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        · have h1 : 1 < s := by
            by_contra hcon
            exact hs ⟨h, not_lt.mp hcon⟩
          refine ⟨1, by simp, ?_⟩
          filter_upwards [Ioi_mem_nhds h1] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      obtain ⟨c, hc1, hce⟩ := hconst
      rw [(hce.iteratedFDeriv ℝ i).eq_of_nhds]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [norm_iteratedFDeriv_zero]
        exact hc1.trans (le_max_right _ _)
      · rw [iteratedFDeriv_const_of_ne (by lia)]
        simp only [Pi.zero_apply, norm_zero]
        positivity
  choose C hC1 hC using hone
  refine ⟨∑ i ∈ Finset.range (n + 1), C i, ?_, fun i hi s => ?_⟩
  · calc (1 : ℝ) ≤ C 0 := hC1 0
      _ ≤ _ := Finset.single_le_sum (f := C) (fun i _ => zero_le_one.trans (hC1 i))
          (Finset.mem_range.mpr (Nat.succ_pos n))
  · exact (hC i s).trans (Finset.single_le_sum (f := C) (fun i _ => zero_le_one.trans (hC1 i))
      (Finset.mem_range.mpr (by lia)))

variable (Ω : SmoothDomain)

theorem contDiff_cutoff (h : ℝ) : ContDiff ℝ ∞ (cutoff Ω h) :=
  Real.smoothTransition.contDiff.comp ((Ω.smooth.neg.div_const h).sub contDiff_const)

theorem cutoff_nonneg (h : ℝ) (x : Plane) : 0 ≤ cutoff Ω h x := Real.smoothTransition.nonneg _

theorem cutoff_le_one (h : ℝ) (x : Plane) : cutoff Ω h x ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_eq_zero {h : ℝ} (hh : 0 < h) {x : Plane} (hx : -(Ω.ρ x) ≤ h) : cutoff Ω h x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : -(Ω.ρ x) / h ≤ 1 := by rwa [div_le_one hh]
  linarith

theorem cutoff_eq_one {h : ℝ} (hh : 0 < h) {x : Plane} (hx : 2 * h ≤ -(Ω.ρ x)) :
    cutoff Ω h x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 2 ≤ -(Ω.ρ x) / h := by rwa [le_div_iff₀ hh]
  linarith

theorem cutoff_eventuallyEq_one {h : ℝ} (hh : 0 < h) {x : Plane} (hx : 2 * h < -(Ω.ρ x)) :
    cutoff Ω h =ᶠ[𝓝 x] fun _ => 1 := by
  have : {y | 2 * h < -(Ω.ρ y)} ∈ 𝓝 x :=
    (isOpen_lt continuous_const Ω.smooth.continuous.neg).mem_nhds hx
  filter_upwards [this] with y hy using cutoff_eq_one Ω hh (le_of_lt hy)

/-- Uniform derivative bounds for the cutoffs on a compact set. -/
theorem exists_bound_cutoff {K : Set Plane} (hK : IsCompact K) (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ h, 0 < h → h ≤ 1 → ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i (cutoff Ω h) x‖ ≤ C * (C / h) ^ i := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_bound_smoothTransition n
  have hρ : ∀ i : ℕ, ∃ R : ℝ, 1 ≤ R ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ i Ω.ρ x‖ ≤ R := by
    intro i
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
      (Ω.smooth.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
    exact ⟨max R 1, le_max_right _ _, fun x hx => (hR x hx).trans (le_max_left _ _)⟩
  choose R hR1 hR using hρ
  let S : ℝ := ∑ i ∈ Finset.range (n + 1), R i
  have hS1 : 1 ≤ S := (hR1 0).trans (Finset.single_le_sum (f := R)
    (fun i _ => zero_le_one.trans (hR1 i)) (Finset.mem_range.mpr (Nat.succ_pos n)))
  have hS : ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i Ω.ρ x‖ ≤ S := fun i hi x hx =>
    (hR i x hx).trans (Finset.single_le_sum (f := R) (fun i _ => zero_le_one.trans (hR1 i))
      (Finset.mem_range.mpr (by lia)))
  let D : ℝ := (n.factorial : ℝ) * C₁ * S
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have hCS : C₁ ≤ D ∧ S ≤ D ∧ (n.factorial : ℝ) * C₁ ≤ D := by
    have h1 : 1 ≤ (n.factorial : ℝ) * C₁ := one_le_mul_of_one_le_of_one_le hfac hC₁
    refine ⟨?_, ?_, ?_⟩
    · calc C₁ ≤ (n.factorial : ℝ) * C₁ := le_mul_of_one_le_left (by linarith) hfac
        _ ≤ D := le_mul_of_one_le_right (by linarith) hS1
    · exact le_mul_of_one_le_left (by linarith) h1
    · exact le_mul_of_one_le_right (by linarith) hS1
  refine ⟨D, hC₁.trans hCS.1, fun h hh hh1 i hi x hx => ?_⟩
  let f : Plane → ℝ := fun y => (-h⁻¹) • Ω.ρ y
  have hf : ContDiff ℝ ∞ f := Ω.smooth.const_smul (-h⁻¹)
  let g : ℝ → ℝ := fun s => Real.smoothTransition (s - 1)
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hcomp : cutoff Ω h = g ∘ f := by
    funext y
    simp only [cutoff, g, f, Function.comp_apply, smul_eq_mul]
    congr 1
    field_simp
  have hSh : 1 ≤ S / h := by
    rw [le_div_iff₀ hh]
    linarith
  have key := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) hg hf (n := i) (by exact_mod_cast le_top) x
    (C := C₁) (D := S / h) (fun j hj => ?_) (fun j hj1 hj => ?_)
  · rw [hcomp]
    have hfi : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
    calc ‖iteratedFDeriv ℝ i (g ∘ f) x‖ ≤ i.factorial * C₁ * (S / h) ^ i := key
      _ ≤ (n.factorial : ℝ) * C₁ * (D / h) ^ i := by
          gcongr
          exact hCS.2.1
      _ ≤ D * (D / h) ^ i := by
          gcongr
          exact hCS.2.2
  · simp only [g]
    rw [iteratedFDeriv_comp_sub]
    exact hb₁ j (hj.trans hi) _
  · simp only [f]
    rw [iteratedFDeriv_const_smul_apply' (Ω.smooth.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg hh.le]
    calc h⁻¹ * ‖iteratedFDeriv ℝ j Ω.ρ x‖ ≤ h⁻¹ * S := by
          gcongr
          exact hS j (hj.trans hi) x hx
      _ = S / h := by rw [div_eq_inv_mul]
      _ ≤ (S / h) ^ j := le_self_pow₀ hSh (by lia)

end TruthMines.NoSlipInviscidLimit
