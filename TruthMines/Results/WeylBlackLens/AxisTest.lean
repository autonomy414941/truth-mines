module

public import TruthMines.Results.WeylBlackLens.Tip
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Testing the primitive generator of the first finite axis
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

section

theorem Rod.X_generator {j : Rod} {x : ℝ} (h : j.frame x) (k : ℝ) :
    (j.X x k)ᵀ *ᵥ j.n = (k-x) • j.n := by
  have he : (j.b x + (k-x) • j.c) ⬝ᵥ j.n = 1+(k-x) := by
    rw [dotProduct_comm,dotProduct_add,dotProduct_smul,h.1,h.2,smul_eq_mul,mul_one]
  rw [X,transpose_add,transpose_neg,transpose_one,transpose_vecMulVec,
    add_mulVec,neg_mulVec,one_mulVec,vecMulVec_mulVec,he,op_smul_eq_smul,add_smul,
    one_smul,neg_add_cancel_left]

namespace Line

theorem turn_column {w : Weyl} {c : Line} {S : Finset ℝ} {k i : ℝ} (h : c.Regular w S)
    (d : End) (hi : i ∈ S) (hn : i ≠ 0) (hk : k ≠ i) :
    (c.turn d i k)ᵀ *ᵥ ((c.beside d i).X i k)ᵀ *ᵥ (c.beside d.other i).n =
      (k-i) • (c.beside d.other i).n := by
  rw [turn,Collar.jump,ite_eq_right hn,mul_one,mulVec_mulVec,← transpose_mul,← mul_assoc,
    Rod.invert' (h.junction _ i hi).1 hk,one_mul,Rod.X_generator (h.junction _ i hi).1]

theorem next_axis {w : Weyl} {c : Line} {S : Finset ℝ} {k i : ℝ} (h : c.Regular w S)
    (d : End) (hi : i ∈ S) (hn : i ≠ 0) (hk : k ∉ S)
    (hs : d.side S k = {i}) (hj : c.atRod k = c.beside d.other i)
    (P : Test) (hp : d.column P = ((c.beside d i).X i k)ᵀ *ᵥ (c.beside d.other i).n) :
    test (d.view (c.matrix d S k)) P P = (k-i)^2*(c.beside d.other i).scale k := by
  have ht : (c.turn d i k)ᵀ *ᵥ d.column P = (k-i) • (c.beside d.other i).n := by
    rw [hp]
    exact turn_column h d hi hn (fun he => hk (he ▸ hi))
  have hr := h.rod k hk
  rw [hj] at hr
  rw [test_as_product,reconstruction h hk,crossed,hs,walk_single,hj,mul_assoc,
    ← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,ht,mulVec_smul,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,Rod.generator hr]
  ring

end Line

namespace Exterior
variable {w : Weyl} {c : Line} {e : Rods} {t : ℝ}

theorem previous (h : Exterior w c e) (ht : t ∈ e.A.sites.erase e.A.tip)
    (hm : ∀ u ∈ e.A.sites.erase e.A.tip, u ≤ t) : adjacent e.A.sites t e.A.tip := by
  obtain ⟨hn,ht⟩ := Finset.mem_erase.mp ht
  refine ⟨lt_of_le_of_ne (((h.axes .left).bounds t ht).2) hn,fun u hu => ?_⟩
  rcases eq_or_ne u e.A.tip with he|he
  · exact Or.inr he.ge
  · exact Or.inl (hm _ (Finset.mem_erase.mpr ⟨he,hu⟩))

theorem inner_generator (h : Exterior w c e) (hl : e.h < e.A.tip) :
    (c.beside .right (e.h-e.A.tip)).n = rotation (1,e.n) := by
  have hA := h.axes .left
  obtain ⟨t,ht,hp⟩ := hA.preceding hl
  have hs : t ∈ e.A.sites.erase e.A.tip := Finset.mem_erase.mpr ⟨hp.1.ne,ht⟩
  have hm : ∀ i ∈ e.A.sites.erase e.A.tip, i ≤ t := by
    intro i hi
    obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
    exact (hp.2 i hi).resolve_right (lt_of_le_of_ne (hA.bounds i hi).2 hn).not_ge
  have he := congrArg Rod.n (hA.segment t ht _ hA.last hp)
  rw [hA.direction t ht] at he
  exact he.symm.trans (congrArg rotation (h.neighbour t hs hm))

end Exterior

end

/-! ## The period test in the global angular basis -/

namespace Exterior
variable {w : Weyl} {c : Line} {e : Rods} {x : ℝ}

theorem inner_column (h : Exterior w c e) (hl : e.h < e.A.tip) (x : ℝ) :
    End.left.column (Test.angular (-1) (e.A.f + e.n*(e.A.tip-x))) =
      ((c.beside .left (e.h-e.A.tip)).X (e.h-e.A.tip) (e.h-x))ᵀ *ᵥ
        (c.beside .right (e.h-e.A.tip)).n := by
  have he : c.beside .left (e.h-e.A.tip) = c.outer .left := (h.axes .left).outer
  have hf : (c.outer .left).b (e.h-e.A.tip) 1 = e.A.f := ((h.axes .left).potentials hl).2
  have hb : (c.outer .left).b (e.h-e.A.tip) 2 = 1 :=
    Rod.axis_potential (h.outer_frame .left) (h.regular.endFrame .left).1
  obtain ⟨hn,hc⟩ := h.regular.endFrame .left
  rw [he,h.inner_generator hl,Rod.X,hn,hc,transpose_add,transpose_neg,transpose_one,
    transpose_vecMulVec,add_mulVec,neg_mulVec,one_mulVec,vecMulVec_mulVec,op_smul_eq_smul]
  ext i
  fin_cases i <;> simp [End.column,End.labels,Test.angular,rotation,End.unit,End.index,
    dotProduct,Fin.sum_univ_succ,hf,hb]
  ring

theorem axis_formula (h : Exterior w c e) (hl : e.h < e.A.tip)
    (hk : e.h-x ∉ cuts e)
    (hs : End.left.side (cuts e) (e.h-x) = {e.h-e.A.tip})
    (hj : c.atRod (e.h-x) = c.beside .right (e.h-e.A.tip)) :
    e.neighbour (spectral c e .left) x =
      (e.A.tip-x)^2 * (c.beside .right (e.h-e.A.tip)).scale (e.h-x) := by
  have ha := h.axes .left
  have ht := Line.next_axis h.regular .left (End.left.at_site ha.last)
    (h.noncentral .left hl) hk hs hj _ (h.inner_column hl x)
  change _ = (e.h-x-(e.h-e.A.tip))^2 * (c.beside .right (e.h-e.A.tip)).scale (e.h-x) at ht
  rw [show e.h-x-(e.h-e.A.tip) = e.A.tip-x by ring] at ht
  exact ht

theorem neighbour_mero (h : Exterior w c e) (a : ℝ) :
    MeromorphicAt (e.neighbour (spectral c e .left)) a := by
  let F := spectral c e .left
  let f (x : ℝ) := e.A.f + e.n*(e.A.tip-x)
  have hm : MeromorphicAt f a := (mero_const e.A.f).fun_add
    ((mero_const (e.n:ℝ)).fun_mul ((mero_const e.A.tip).fun_sub (mero_id a)))
  have row (i : Fin 3) : MeromorphicAt (fun x => -F x i 1 + f x * F x i 2) a :=
    (h.mero .left a i 1).fun_neg.fun_add (hm.fun_mul (h.mero .left a i 2))
  unfold Rods.neighbour
  simpa [test,Test.angular,F,f] using! (row 1).fun_neg.fun_add (hm.fun_mul (row 2))

/-- The required period is tested from the actual interior of the
finite interval at the two different ends. -/
theorem balance (h : Exterior w c e) (hl : e.h < e.A.tip) :
    e.Balance (spectral c e .left) (c.angles .left).first (c.angles .left).next := by
  have ha := h.axes .left
  constructor
  · apply from_left ((h.neighbour_mero _).fun_div
      ((mero_const e.A.tip).fun_sub (mero_id _)))
    have ht := h.inner_scale (d := .left) ha.last (h.last_corner hl)
      (c.angles .left).first_pos zero_lt_one (h.first hl)
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards [h.below_cut (h.cut_at .left),self_mem_nhdsWithin] with x hx hu
    have hs := hx.2.2.2
    rw [h.tip_empty] at hs
    rw [h.axis_formula hl hx.1 hs hx.2.2.1]
    have hn : e.A.tip-x ≠ 0 := (sub_pos.mpr (mem_Iio.mp hu)).ne'
    change (e.A.tip-x)*_ = _
    rw [sq,mul_assoc,mul_div_cancel_left₀ _ hn]
    rfl
  · intro t ht hm hh
    apply from_right (((mero_id t).fun_sub (mero_const t)).fun_mul (h.neighbour_mero t))
    have hi := (Finset.mem_erase.mp ht).2
    have hc := ha.corner t (Finset.mem_erase.mpr ⟨hh.ne',hi⟩)
    have hp := h.previous ht hm
    have he := ha.segment _ hi _ ha.last hp
    have hh' := h.outer_scale hi hc (c.angles .left).first_pos
      (c.angles .left).next_pos (h.next t hi hh hp)
    rw [he] at hh'
    have hw : Tendsto (fun x => (e.A.tip-x)^2) (𝓝[>] t) (𝓝 ((e.A.tip-t)^2)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).const_sub _).pow _
    rw [mul_comm (c.angles .left).first,mul_div_assoc]
    apply (hw.mul hh').congr'
    have hm' : t ∈ End.left.cuts e := Side.near hi
    filter_upwards [h.above_cut hm'] with x hx
    have hs := hx.2.2.2.trans (h.one_corner (d := .left) hi hp)
    rw [h.axis_formula hl hx.1 hs (hx.2.2.1.trans he),mul_left_comm]
    rfl

end Exterior

end

end TruthMines.Results.WeylBlackLens
