module

public import TruthMines.RuzsaTypical.Basic
import TruthMines.RuzsaTypical.Local
import TruthMines.RuzsaTypical.Mass
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Large solution-free sets for typical genus-one equations

Fix the common sum `s` of the two pairs of coefficients. For all but a proportion
`O((log s)^(-η))` of the ordered pairs `0 < a,c < s`, for some absolute `η > 0`,
the equation `a x + (s-a) y = c z + (s-c) w` has solution-free exponent strictly
greater than two thirds. The size threshold and the excess over two thirds may
depend on the coefficients.
-/

open Filter Finset
open scoped Classical

@[expose] public section

namespace TruthMines.RuzsaTypical

/-- Count all exceptions at common sum `s`, even the symmetric forms. -/
noncomputable def exceptional (s : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioo 0 s) ×ˢ (Ioo 0 s)).filter fun v ↦ ¬ BeatsTwoThirds s v.1 v.2

/-- A power of a logarithm saving for the exceptional pairs at every large sum. -/
theorem typical_beats_two_thirds :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ s : ℕ in atTop,
      ((exceptional s).card : ℝ) * (Real.log s) ^ η ≤ (s : ℝ) ^ 2 := by
  obtain ⟨η, hη, habs⟩ := absorb_constants (show 0 < (524288 : ℕ) by decide)
  refine ⟨η, hη, ?_⟩
  have ht : Tendsto (fun s : ℕ ↦ Real.log s) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [habs, eventually_ge_atTop (2 ^ 32 : ℕ),
    ht.eventually (eventually_ge_atTop 32768)] with s hzero hmin hlog
  obtain ⟨Y, hy, hcut, hc⟩ := choose_scale hmin
  let P := usable s Y
  have hp : ∀ p ∈ P, Nat.Prime p := fun p h ↦ (mem_usable.mp h).1.2
  have hclasses (p) (h : p ∈ P) :=
    local_classes (hp p h) (mem_usable.mp h).2.1 (mem_usable.mp h).2.2
  choose! G hG hl hu hw using hclasses
  have hsub {x : ℕ × ℕ} (h : x ∈ exceptional s) : x ∈ square s := by
    obtain ⟨ha, hc⟩ := mem_product.mp (mem_filter.mp h).1
    exact mem_square.mpr ⟨(mem_Ioo.mp ha).2, (mem_Ioo.mp hc).2⟩
  have hsieve := sifted_bound hp hG (show 1 ≤ Y ^ 8 by exact Nat.one_le_pow _ Y (by omega))
    hcut (E := exceptional s) (fun _ hx ↦ hsub hx) (fun x hx p h hmem ↦ by
      obtain ⟨ha, hc⟩ := mem_square.mp (hsub hx)
      exact (mem_filter.mp hx).2 (hw p h x.1 x.2 ha.le hc.le hmem))
  have hm : 0 ≤ mass P (Y ^ 8) (density G) :=
    sum_nonneg fun U _ ↦ prod_nonneg fun p _ ↦ density_nonneg G p
  have hlower := mass_lower (s := s) (Y := Y) (by omega) hlog hy hc hl hu
  have hr := hzero _ (mul_nonneg (by norm_num) hm) hlower
  linarith only [hsieve, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ)
    (exceptional s).card)]

end TruthMines.RuzsaTypical
