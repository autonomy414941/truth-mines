module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BennettSlab
import Mathlib.Tactic

/-!
# From the absolute Bennett comparison to the matched Wilson test

This direction only uses the actual gate means and covariances.
No proximity between fillings and no spectral hypothesis on the
two-slab representation are required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Bennett

open _root_.MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a c : X → ℝ} {A B : ℝ} {τ : X ≃ᵐ X}

local notation "b" => (a ∘ τ)
local notation "d" => (c ∘ τ)
local notation "E" => moment μ a b c d
local notation "F" => apply4 a b c d

namespace Stage

theorem identity (h : Stage μ τ a c A B) :
    cov μ a c (mark a b) (mark c d) - B/A*cov μ b c (mark b a) (mark c d) =
    (A/B-1) * (expect μ a c (mark a b)*expect μ a c (mark c d)) := by
  obtain ⟨hl,hl'⟩ := h.exchange_left
  obtain ⟨hr,hr'⟩ := h.exchange_right
  obtain ⟨hj,hj'⟩ := exchange_both (μ := μ) (a := a) (c := c) (τ := τ)
  have ha := h.small
  have hb := h.large
  simp only [cov,expect,h.same,h.across,hl,hl',hr,hr',hj,hj']
  field_simp
  ring

theorem sufficient (h : Stage μ τ a c A B)
    (hl : 0 < min (expect μ a c (mark a b)) (expect μ a c (mark c d)))
    (hu : |cov μ a c (mark a b) (mark c d)| + B/A*|cov μ b c (mark b a) (mark c d)| ≤
      0.009892*(min (expect μ a c (mark a b)) (expect μ a c (mark c d)))^2) :
    |A/B-1| ≤ 0.009892 := by
  have hx := hl.trans_le (min_le_left _ _)
  have hy := hl.trans_le (min_le_right _ _)
  have hh := abs_sub (cov μ a c (mark a b) (mark c d))
    (B/A*cov μ b c (mark b a) (mark c d))
  rw [h.identity,abs_mul,abs_of_pos (mul_pos hx hy),abs_mul,
    abs_of_pos (div_pos h.large h.small)] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hx hy)
  apply (hh.trans hu).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (min_le_left _ _) (min_le_right _ _) hl.le hx.le) (by norm_num)

end Stage

open MidbandAffinity SlabContrast WilsonSlabExit MatchedAspect WilsonBallBridge.Geometry

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite μ] [SFinite ν]
  {Q : Pair} {L R : X × Y → ℝ}

theorem Bound.ratio (hh : Bound μ ν Q L R)
    (h : EndLaw μ ν Q L R) (hl : ∀ z, 0 < L z) (hr : ∀ z, 0 < R z) :
    Q.small^2/Q.big ≤ 1.009892 := by
  have hu := (stage h hl hr).sufficient (lt_of_lt_of_le (by norm_num : (0:ℝ)<0.495) hh.1) hh.2
  linarith only [(abs_le.mp hu).2]

theorem Bound.test (hh : Bound μ ν Q L R)
    (h : EndLaw μ ν Q L R) (hl : ∀ z, 0 < L z) (hr : ∀ z, 0 < R z)
    {N s : ℕ} [NeZero s] {β e : ℝ}
    (hm : Match (triple.pair N β s) Q e) (he : e ≤ 0.00008) : Test N β s := by
  apply Test.of_match hm (hh.ratio h hl hr)
  apply le_trans (mul_le_mul_of_nonneg_left
    ((Real.exp_le_exp.mpr he).trans (Real.exp_bound' (by norm_num) (by norm_num)
      (n := 3) (by decide))) (by norm_num : (0:ℝ) ≤ 1.009892))
  norm_num [Finset.sum_range_succ,Nat.factorial]

end TruthMines.Core.MeasureTheory.GaugeTheory.Bennett
