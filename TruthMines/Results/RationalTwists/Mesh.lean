module

public import TruthMines.Core.NumberTheory.PowerFree.BinaryForms
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Cells met by a real algebraic curve

A zero in a closed square forces either a zero on the left, top or
bottom edge, or a zero of the vertical derivative inside the square.
The reduction is uniform in the side length and location.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open scoped Polynomial.Bivariate

abbrev Curve := ℝ[X][Y]

def edge (d : ℝ) (i : ℤ) := (i : ℝ)*d

def slot (d : ℝ) (i : ℤ) := Set.Icc (edge d i) (edge d (i+1))

def cell (d : ℝ) (z : Point) := slot d z.1 ×ˢ slot d z.2

def touches (P : Curve) (d : ℝ) (z : Point) :=
  ∃ x ∈ slot d z.1, ∃ y ∈ slot d z.2, P.evalEval x y = 0

lemma edge_succ (d : ℝ) (i : ℤ) : edge d (i+1) = edge d i + d := by
  simp [edge,add_mul]

lemma edge_inj {d : ℝ} (hd : 0 < d) : Function.Injective (edge d) := by
  intro i j h
  exact Int.cast_injective (mul_right_cancel₀ hd.ne' h)

lemma edge_mem {d : ℝ} (hd : 0 < d) (i : ℤ) :
    edge d i ∈ slot d i ∧ edge d (i+1) ∈ slot d i :=
  ⟨Set.left_mem_Icc.mpr (by rw [edge_succ]; linarith),
   Set.right_mem_Icc.mpr (by rw [edge_succ]; linarith)⟩

lemma slot_floor {x d : ℝ} (hd : 0 < d) : x ∈ slot d ⌊x/d⌋ := by
  refine ⟨(le_div_iff₀ hd).mp (Int.floor_le _),?_⟩
  rw [edge,Int.cast_add,Int.cast_one]
  exact ((div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)).le

lemma slot_diff {x y d : ℝ} {i : ℤ} (hx : x ∈ slot d i) (hy : y ∈ slot d i) : |x-y| ≤ d := by
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  rw [edge_succ] at hx₂ hy₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma eval_second (P : Curve) (x : ℝ) : Continuous (fun y => P.evalEval x y) := by
  simp_rw [← map_evalRingHom_eval]
  exact Polynomial.continuous _

lemma eval_first (P : Curve) (y : ℝ) : Continuous (fun x => P.evalEval x y) :=
  Polynomial.continuous _

lemma same_sign {a b t : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (ht : t ∈ Set.Icc a b)
    (h : ∀ z ∈ Set.Icc a b, g z ≠ 0) : 0 < g a * g t := by
  have ha := h a ⟨le_rfl,ht.1.trans ht.2⟩
  have hs : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
  rcases ha.lt_or_gt with he|he
  · apply mul_pos_of_neg_of_neg he
    by_contra! h'
    obtain ⟨z,hz,h₀⟩ := intermediate_value_Icc ht.1 hg.continuousOn ⟨he.le,h'⟩
    exact h z (hs hz) h₀
  apply mul_pos he
  by_contra! h'
  obtain ⟨z,hz,h₀⟩ := intermediate_value_Icc' ht.1 hg.continuousOn ⟨h',he.le⟩
  exact h z (hs hz) h₀

lemma signs_chain {a b c : ℝ} (h : 0 < a*b) (h' : 0 < b*c) : 0 < a*c := by
  rcases mul_pos_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rcases mul_pos_iff.mp h' with ⟨hb',hc⟩|⟨hb',hc⟩
  · exact mul_pos ha hc
  · linarith
  · linarith
  · exact mul_pos_of_neg_of_neg ha hc

private lemma middle_zero {a b y : ℝ} {p : ℝ[X]} (hy : y ∈ Set.Icc a b)
    (he : p.eval y = 0) (hh : 0 < p.eval a * p.eval b) :
    ∃ z ∈ Set.Icc a b, (derivative p).eval z = 0 := by
  rcases mul_pos_iff.mp hh with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn ⟨y,hy⟩ p.continuousOn
    have hl : p.eval z ≤ p.eval y := hm hy
    have ha' : a < z := hz.1.lt_of_ne (by rintro rfl; linarith)
    have hb' : z < b := hz.2.lt_of_ne (by rintro rfl; linarith)
    refine ⟨z,hz,?_⟩
    rw [← Polynomial.deriv]
    exact (hm.isLocalMin (Icc_mem_nhds ha' hb')).deriv_eq_zero
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨y,hy⟩ p.continuousOn
  have hl : p.eval y ≤ p.eval z := hm hy
  have ha' : a < z := hz.1.lt_of_ne (by rintro rfl; linarith)
  have hb' : z < b := hz.2.lt_of_ne (by rintro rfl; linarith)
  refine ⟨z,hz,?_⟩
  rw [← Polynomial.deriv]
  exact (hm.isLocalMax (Icc_mem_nhds ha' hb')).deriv_eq_zero

theorem touch_split {d : ℝ} {P : Curve} {i j : ℤ} (hd : 0 < d) (h : touches P d (i,j)) :
    (∃ y ∈ slot d j, P.evalEval (edge d i) y = 0) ∨
    (∃ x ∈ slot d i, P.evalEval x (edge d j) = 0) ∨
    (∃ x ∈ slot d i, P.evalEval x (edge d (j+1)) = 0) ∨
    touches (derivative P) d (i,j) := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  by_cases h₁ : ∃ y ∈ slot d j, P.evalEval (edge d i) y = 0
  · exact Or.inl h₁
  by_cases h₂ : ∃ x ∈ slot d i, P.evalEval x (edge d j) = 0
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : ∃ x ∈ slot d i, P.evalEval x (edge d (j+1)) = 0
  · exact Or.inr (Or.inr (Or.inl h₃))
  push Not at h₁ h₂ h₃
  have hl := same_sign (eval_second P _) (edge_mem hd j).2 h₁
  have hb := same_sign (eval_first P _) hx h₂
  have ht := same_sign (eval_first P _) hx h₃
  rw [mul_comm] at hb
  have hs := signs_chain (signs_chain hb hl) ht
  simp only [← map_evalRingHom_eval] at hs he
  obtain ⟨z,hz,hz'⟩ := middle_zero hy he hs
  rw [derivative_map,map_evalRingHom_eval] at hz'
  exact Or.inr (Or.inr (Or.inr ⟨x,hx,z,hz,hz'⟩))

end RationalTwists
