module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Shell


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Metric

/-- Singular profiles for the unconstrained loop integral and for the
intermediate range of coarse momenta, respectively. -/
def ultraviolet := hom (-24) (-(32/3))
def intermediate := hom (-20) (-16)

def width (n : ℕ) := Real.sqrt n
def middle (n : ℕ) := ann (width n)⁻¹ 1

def remainder (n : ℕ) : X → ℝ :=
  zone.indicator (fun k =>
    bulk k + constraint n k - (middle n).indicator intermediate k)

lemma zone_meas : MeasurableSet zone := by
  rw [show zone = ⋂ i : Axis, {k : X | |k i| ≤ π} by ext; simp [zone]]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

lemma shell_meas (a : ℝ) : MeasurableSet (shell a) :=
  zone_meas.inter (measurableSet_lt measurable_const measurable_norm)

lemma zone_of_norm {k : X} (hk : ‖k‖ ≤ 1) : k ∈ zone := by
  intro i
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le k i).trans (hk.trans (by linarith [Real.two_le_pi]))

lemma width_lower {n : ℕ} (hn : 2 ≤ n) : 1 ≤ width n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  simpa [width] using Real.sqrt_le_sqrt hn'

lemma width_pos {n : ℕ} (hn : 2 ≤ n) : 0 < width n :=
  zero_lt_one.trans_le (width_lower hn)

lemma middle_subset (n : ℕ) : middle n ⊆ zone :=
  fun _ hk => zone_of_norm hk.2

lemma ann_shell {a b : ℝ} (hb : b ≤ 1) : ann a b ⊆ shell a :=
  fun _ hk => ⟨zone_of_norm (hk.2.trans hb), hk.1⟩

lemma annulus_coefficient {n : ℕ} (hn : 2 ≤ n) :
    (∫ k in middle n, intermediate k) =
    -(7 / (4 * π^2)) * Real.log n * (2 * π)^4 := by
  rw [middle, intermediate, hom_ann _ _ (inv_pos.mpr (width_pos hn))
    (inv_le_one_of_one_le₀ (width_lower hn)), one_div, inv_inv, width,
    Real.log_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

lemma bulk_coefficient {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (∫ k in ann (ε/n) ε, ultraviolet k) =
    -(11 / (3 * π^2)) * Real.log n * (2 * π)^4 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one h
  rw [ultraviolet, hom_ann _ _ (div_pos hε hn0) (div_le_self hε.le h),
    show ε / (ε / n) = (n : ℝ) by field_simp]
  field_simp
  ring

lemma cut_regroup {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) (hu : ε < (width n)⁻¹)
    (hb : ∀ a : ℝ, 0 < a → IntegrableOn bulk (shell a))
    (hz : IntegrableOn (constraint n) (shell ε)) :
    regulated n ε = -(1 - ((n : ℝ)^4)⁻¹) / 4 +
      ((∫ k in shell ε, remainder n k) +
        (∫ k in ann (ε / n) ε, bulk k - ultraviolet k)) / (2 * π)^4 -
      65 / (12 * π^2) * Real.log n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he1 := hu.le.trans (inv_le_one_of_one_le₀ (width_lower hn))
  have hen := div_le_self he.le hn'
  have ha := div_pos he (zero_lt_one.trans_le hn')
  have hb' : IntegrableOn bulk (ann (ε/n) ε) :=
    (hb _ ha).mono_set (ann_shell he1)
  have hm : Integrable ((middle n).indicator intermediate) :=
    (integrable_indicator_iff (ann_meas _ _)).mpr
      (hom_ann_int _ _ (inv_pos.mpr (width_pos hn)))
  have hm' : shell ε ∩ middle n = middle n :=
    inter_eq_self_of_subset_right fun k hk => ⟨middle_subset n hk, hu.trans hk.1⟩
  have hs : shell (ε/n) = ann (ε/n) ε ∪ shell ε := by
    ext k
    constructor
    · rintro ⟨hk,he'⟩
      rcases le_or_gt ‖k‖ ε with h | h
      · exact Or.inl ⟨he',h⟩
      · exact Or.inr ⟨hk,h⟩
    · rintro (h | h)
      · exact ann_shell he1 h
      · exact ⟨h.1, hen.trans_lt h.2⟩
  have hd : Disjoint (ann (ε/n) ε) (shell ε) := by
    exact Set.disjoint_left.mpr fun _ hk h => (not_lt.mpr hk.2) h.2
  have hr' : (∫ k in shell ε, remainder n k) =
      ((∫ k in shell ε, bulk k) + (∫ k in shell ε, constraint n k)) -
      (∫ k in middle n, intermediate k) := by
    unfold remainder
    rw [setIntegral_indicator zone_meas,
      inter_eq_self_of_subset_left (show shell ε ⊆ zone from fun _ h => h.1)]
    erw [integral_sub ((hb _ he).add hz) hm.integrableOn,
      integral_add (hb _ he) hz, setIntegral_indicator (ann_meas _ _), hm']
  have hv : IntegrableOn ultraviolet (ann (ε/n) ε) := hom_ann_int _ _ ha
  rw [regulated, hs, setIntegral_union hd (shell_meas ε) hb' (hb _ he), hr']
  rw [integral_sub hb' hv, annulus_coefficient hn, bulk_coefficient hn he]
  field_simp
  ring
end

end TruthMines.Results.WilsonThinSlope
