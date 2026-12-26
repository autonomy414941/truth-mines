module

public import TruthMines.Results.MahlerCount.Compare

/-!
# Uniqueness of a polynomial with a given description
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


variable {d n S t : ℕ} {T : ℝ}

private theorem modular_separation (h : Fine d S T) :
    T^3 * (10*(d:ℝ)*S^2 + 10*(d:ℝ)*S^2) < (d:ℝ)^6 := by
  have hd : (10:ℝ) ≤ d := by exact_mod_cast h.lower.trans h.le
  have hd0 : 0 < (d:ℝ) := by linarith
  have hs : (S:ℝ) ≤ d := by exact_mod_cast h.le
  have ht := h.separation
  calc
    _ = 4*T^3 * (5*(d:ℝ)*S^2) := by ring
    _ ≤ (d:ℝ) * (5*d*d^2) := by
      exact mul_le_mul (ht.le.trans hs) (by gcongr) (by positivity) (by positivity)
    _ = 5*(d:ℝ)^4 := by ring
    _ < (d:ℝ)^2*d^4 := mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    _ = _ := by ring

private theorem quiet_separation (h : Fine d S T) (hn : slots d S ≤ n) :
    T^3 * (2*((d:ℝ)/S^2) + 2*((d:ℝ)/S^2)) < n := by
  have hs0 : 0 < (S:ℝ) := by exact_mod_cast h.pos
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast h.degree
  have hdn : (d:ℝ) ≤ S*(n:ℝ) := by
    exact_mod_cast ((Nat.lt_mul_div_succ d h.pos).le.trans (Nat.mul_le_mul_left S hn))
  calc
    _ = 4*T^3 * ((d:ℝ)/S^2) := by ring
    _ < (S:ℝ) * ((d:ℝ)/S^2) := mul_lt_mul_of_pos_right h.separation (by positivity)
    _ = (d:ℝ)/S := by field_simp
    _ ≤ _ := (div_le_iff₀ hs0).mpr (by rwa [mul_comm])

/-- The extra word records the first few coefficients and any possible exceptional
indices. Elsewhere we can compare the two residuals using the filter descriptions. -/
theorem unique (h : Fine d S T) {p q : Polynomial ℤ}
    (P : RootData d T p) (Q : RootData d T q) {w : Word d S}
    (hw : IsSample P.z S w) (hw' : IsSample Q.z S w)
    (ht : (large P.z S).card ≤ t) (ht' : (large Q.z S).card ≤ t)
    (hl : p.leadingCoeff = q.leadingCoeff)
    (he : bits P.z S t = bits Q.z S t)
    (hp : patch p P.z S w = patch q Q.z S w) : p = q := by
  by_contra hn
  obtain ⟨i, hi, hid, hne, hprev⟩ := initial_index P.degree Q.degree hl hn
  have hb := discrepancy_bound h P Q w hid hprev
  have hT : 0 ≤ T^3 := pow_nonneg (zero_le_one.trans h.height) _
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  by_cases hr : i ∈ rare P.z S w
  · have hh := mul_le_mul_of_nonneg_left (add_le_add
      (crossed_global h.pos hid hw Q.z) (crossed_global h.pos hid hw' P.z)) hT
    exact (modular_separation h).not_ge ((patch_lower hp hr hne).trans
      ((le_mul_of_one_le_right (abs_nonneg _) hi').trans (hb.trans hh)))
  have hr' : i ∉ rare Q.z S w := by rwa [← rare_eq_of_patch hp]
  have hiS : slots d S ≤ i := le_of_not_gt fun hlt => hr (mem_union_left _ (mem_range.mpr hlt))
  have hh := mul_le_mul_of_nonneg_left (add_le_add
    (crossed_small h hid hw ht ht' he hr) (crossed_small h hid hw' ht' ht he.symm hr')) hT
  have hgap : (1:ℝ) ≤ |((p.coeff (d-i) - q.coeff (d-i) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  exact (quiet_separation h hiS).not_ge
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) hgap).trans (hb.trans hh))

end TruthMines.Results.MahlerCount
