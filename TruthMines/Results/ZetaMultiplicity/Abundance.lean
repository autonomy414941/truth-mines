module

public import TruthMines.Results.ZetaMultiplicity.Selection
public import TruthMines.Results.ZetaMultiplicity.Density
import Mathlib.Tactic.Linarith

/-! # From multiplicity-weighted density to separated sets of zeros -/

@[expose] public noncomputable section

open Finset Filter Real Topology
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

/-- At every large enough height, there are at least `c * T log T` ordinates
with pairwise spacing at least `1 / log T`, all of multiplicity at least `n`. -/
def ManySpaced (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
    ∃ S : Finset ℂ, c * (T * log T) ≤ S.card ∧ Spaced T S ∧
      ∀ z ∈ S, |z.im| ≤ T ∧ z.re = 1/2 ∧ zeta K z = 0 ∧
        ((n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (zeta K) z

private def high (n : ℕ) (T : ℝ) : Finset ℂ :=
  (zerosUpTo K T).filter fun z => 3 < |z.im| ∧ (n : ℤ) ≤ multiplicity K z

private lemma high_mass (n : ℕ) {T : ℝ} (hT : 3 ≤ T) :
    ∑ z ∈ high K n T, (multiplicity K z : ℝ) =
      heightCount (large n (multiplicity K)) T - heightCount (large n (multiplicity K)) 3 := by
  let S := zerosUpTo K T
  have he (t : ℝ) (ht : t ≤ T) (z : ℂ) (hz : |z.im| ≤ t) (hn : large n (multiplicity K) z ≠ 0) :
      z ∈ S := (mem_zerosUpTo K T z).mpr ⟨hz.trans ht, by
    intro e
    simp [large, e] at hn⟩
  rw [high, sum_filter, height_sum _ _ (he T le_rfl), height_sum _ _ (he 3 hT), ← sum_sub_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [ite_eq_left ((mem_zerosUpTo K T z).mp hz).1]
  by_cases ht : |z.im| ≤ 3
  · simp [ht, not_lt.mpr ht]
  simp [ht, lt_of_not_ge ht, large]

private lemma high_lower {n : ℕ} (h : 0 < liminf (proportion K n) atTop) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop,
      a * scale T ≤ ∑ z ∈ high K n T, (multiplicity K z : ℝ) := by
  obtain ⟨c, hc, hc'⟩ := exists_between h
  have hl : IsBoundedUnder (· ≥ ·) atTop (proportion K n) :=
    ⟨0, eventually_map.mpr (.of_forall fun x => (proportion_mem K n x).1)⟩
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  obtain ⟨d, hd₀, hd'⟩ := exists_between (show 0 < (Module.finrank ℚ K : ℝ)/π by positivity)
  have hp : 0 < c*d/2 := by positivity
  refine ⟨c*d/2, hp, ?_⟩
  filter_upwards [eventually_ge_atTop 3, eventually_lt_of_lt_liminf hc' hl,
    (riemannVonMangoldt K).eventually (lt_mem_nhds hd'),
    (scale_top.const_mul_atTop hp).eventually
      (eventually_ge_atTop (heightCount (large n (multiplicity K)) 3))] with T ht h₁ h₂ h₃
  have hs := scale_pos (show 1 < T by linarith)
  have hh := (lt_div_iff₀ hs).mp h₂
  have hn : 0 < heightCount (multiplicity K) T := lt_trans (by positivity) hh
  have hp' := (lt_div_iff₀ hn).mp h₁
  rw [high_mass K n ht]
  linarith only [hp', mul_lt_mul_of_pos_left hh hc, h₃]

private lemma card_lower {a b s m x : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hl : a*s ≤ m) (hu : m^2 ≤ 2*x*(b*s)) :
    a^2 / (2*b) * s ≤ x := by
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hu, pow_le_pow_left₀ (by positivity) hl 2]

theorem many_of_density (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1 / 2)
    {n : ℕ} (h : 0 < liminf (proportion K n) atTop) : ManySpaced K n := by
  obtain ⟨a, ha, hl⟩ := high_lower K h
  obtain ⟨b, hb, he⟩ := cell_square K line
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 he
  refine ⟨a^2 / (2*b), by positivity, ?_⟩
  filter_upwards [hl, resolutions n₀] with T hT hr
  obtain ⟨N, hn, hr⟩ := hr
  have hs (z : ℂ) (hz : z ∈ high K n T) : 3 < |z.im| ∧ |z.im| ≤ T ∧ multiplicity K z ≠ 0 :=
    ⟨(mem_filter.mp hz).2.1, (mem_zerosUpTo K T z).mp (mem_filter.mp hz).1⟩
  obtain ⟨U, hU, hsp, hu⟩ := select_cells K hr (high K n T) fun z hz => (hs z hz).2.1
  refine ⟨U, card_lower ha hb (scale_pos (by linarith [hr.three])) hT
    (hu.trans (mul_le_mul_of_nonneg_left (hn₀ N hn T hr _ hs) (by positivity))), hsp, ?_⟩
  intro z hz
  have hm := (hs z (hU hz)).2.2
  have hl := line z hm
  have hz' : multiplicity K z = zetaOrder K z := by
    rw [multiplicity, ite_eq_left (mult_strip K hm)]
  have hn : z ≠ 1 := by rintro rfl; norm_num at hl
  refine ⟨(hs z (hU hz)).2.1, hl, by_contra (fun he => ?_), ?_⟩
  · exact hm (hz'.trans ((order_zero_iff K hn).mpr he))
  rw [zeta_order, WithTop.coe_le_coe, ← hz']
  exact (mem_filter.mp (hU hz)).2.2

end TruthMines.ZetaMultiplicity
