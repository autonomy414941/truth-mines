/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianCoupling
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Actual high-fiber Woodbury denominator

The high aliases are separated into the four single flips and the eleven
multiple flips using their exact binary indices. All estimates are
uniform in the half-angle variables; no mesh or numerical eigenvalue
test is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

open Wegner Finset

def oneFlip : Finset Vertex := {1,2,4,8}
def manyFlip : Finset Vertex := {3,5,6,7,9,10,11,12,13,14,15}
def highAlias : Finset Vertex := Finset.univ.erase 0

theorem highAlias_union : highAlias=oneFlip∪manyFlip := by decide
theorem flip_disjoint : Disjoint oneFlip manyFlip := by decide

def flipCount (l : Vertex) : ℕ :=
  (Finset.univ.filter fun i : Axis=>vertexBit l i=true).card

theorem flipCount_one {l : Vertex} (hl : l∈oneFlip) : flipCount l=1 := by
  revert l
  decide

theorem flipCount_many {l : Vertex} (hl : l∈manyFlip) : 2≤flipCount l := by
  revert l
  decide

theorem flipCount_high {l : Vertex} (hl : l∈highAlias) : 1≤flipCount l := by
  revert l
  decide

theorem aliasSigma_lower_flipCount (s : Axis→ℝ) (hs : ∀ i,0≤s i) (l : Vertex) :
    (flipCount l:ℝ)-(∑ i,s i)≤aliasSigma s l := by
  have hc : (flipCount l:ℝ)=∑ i : Axis,if vertexBit l i then (1:ℝ) else 0 := by
    simp [flipCount,Finset.sum_boole]
  rw [hc,aliasSigma,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold aliasS aliasC
  split <;> linarith [hs i]

theorem aliasSigma_ge_base (s : Axis→ℝ) (hs : ∀ i,s i≤1/2) (l : Vertex) :
    (∑ i,s i)≤aliasSigma s l := by
  unfold aliasSigma
  apply Finset.sum_le_sum
  intro i _
  unfold aliasS aliasC
  split <;> linarith [hs i]

theorem aliasSigma_high_half (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1/2)
    {l : Vertex} (hl : l∈highAlias) : 1/2≤aliasSigma s l := by
  have hh : ∃ i,vertexBit l i=true := by
    contrapose! hl
    revert l
    decide
  obtain ⟨i,hi⟩ := hh
  have hterm : aliasS s l i=1-s i := by simp [aliasS,aliasC,hi]
  have hsum : aliasS s l i≤aliasSigma s l :=
    Finset.single_le_sum (fun j _=>aliasS_nonneg s hs (fun j=>(hs' j).trans (by norm_num)) l j)
      (Finset.mem_univ i)
  linarith [hs' i]

private theorem plane_univ : (Finset.univ : Finset PlaneAxes) =
    {⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
      ⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩} := by decide

private theorem mul_three_le {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : b≤1) (hd : c≤1) :
    a*b*c≤a := (mul_le_of_le_one_right (mul_nonneg ha hb) hd).trans (mul_le_of_le_one_right ha hc)

private theorem mul_four_le {a b c d : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hb' : b≤1) (hc' : c≤1) (hd' : d≤1) : a*b*c*d≤a :=
  (mul_le_of_le_one_right (mul_nonneg (mul_nonneg ha hb) hc) hd').trans (mul_three_le ha hb hb' hc')

theorem aliasAv_oneFlip_sum (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1) :
    (∑ l∈oneFlip,(aliasAv s l)^2)≤∑ i,s i^2 := by
  let b (i : Axis) := (1-s i)^2
  have hb (i : Axis) : 0≤b i := sq_nonneg _
  have hb' (i : Axis) : b i≤1 := by dsimp [b]; nlinarith [mul_nonneg (hs i) (sub_nonneg.mpr (hs' i))]
  have he : (∑ l∈oneFlip,(aliasAv s l)^2) =
      s 0^2*b 1*b 2*b 3+s 1^2*b 0*b 2*b 3+s 2^2*b 0*b 1*b 3+s 3^2*b 0*b 1*b 2 := by
    norm_num [oneFlip,aliasAv,aliasC,vertexBit,Fin.prod_univ_succ,b]
    ring
  rw [he]
  norm_num [Fin.sum_univ_succ]
  linarith [mul_four_le (sq_nonneg (s 0)) (hb 1) (hb 2) (hb' 1) (hb' 2) (hb' 3),
    mul_four_le (sq_nonneg (s 1)) (hb 0) (hb 2) (hb' 0) (hb' 2) (hb' 3),
    mul_four_le (sq_nonneg (s 2)) (hb 0) (hb 1) (hb' 0) (hb' 1) (hb' 3),
    mul_four_le (sq_nonneg (s 3)) (hb 0) (hb 1) (hb' 0) (hb' 1) (hb' 2)]

theorem aliasAv_manyFlip_sum (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1) :
    (∑ l∈manyFlip,(aliasAv s l)^2)≤∑ p : PlaneAxes,s p.1.1^2*s p.1.2^2 := by
  let a (i : Axis) := s i^2
  let b (i : Axis) := (1-s i)^2
  have ha (i : Axis) : 0≤a i := sq_nonneg _
  have hb (i : Axis) : 0≤b i := sq_nonneg _
  have hab (i : Axis) : a i+b i≤1 := by
    dsimp [a,b]
    nlinarith [mul_nonneg (hs i) (sub_nonneg.mpr (hs' i))]
  have hb' (i : Axis) : b i≤1 := by linarith [hab i,ha i]
  have he : (∑ l∈manyFlip,(aliasAv s l)^2) =
      a 0*a 1*(a 2+b 2)*(a 3+b 3)+a 0*a 2*b 1*(a 3+b 3)+a 0*a 3*b 1*b 2+
      a 1*a 2*b 0*(a 3+b 3)+a 1*a 3*b 0*b 2+a 2*a 3*b 0*b 1 := by
    norm_num [manyFlip,aliasAv,aliasC,vertexBit,Fin.prod_univ_succ,a,b]
    ring
  rw [he,plane_univ]
  simp
  change _≤a 0*a 1+(a 0*a 2+(a 0*a 3+(a 1*a 2+(a 1*a 3+a 2*a 3))))
  linarith [mul_three_le (mul_nonneg (ha 0) (ha 1)) (add_nonneg (ha 2) (hb 2)) (hab 2) (hab 3),
    mul_three_le (mul_nonneg (ha 0) (ha 2)) (hb 1) (hb' 1) (hab 3),
    mul_three_le (mul_nonneg (ha 0) (ha 3)) (hb 1) (hb' 1) (hb' 2),
    mul_three_le (mul_nonneg (ha 1) (ha 2)) (hb 0) (hb' 0) (hab 3),
    mul_three_le (mul_nonneg (ha 1) (ha 3)) (hb 0) (hb' 0) (hb' 2),
    mul_three_le (mul_nonneg (ha 2) (ha 3)) (hb 0) (hb' 0) (hb' 1)]

private theorem sum_sq_le_sq_sum {ι : Type*} [Fintype ι] (a : ι→ℝ) (ha : ∀ i,0≤a i) :
    (∑ i,a i^2)≤(∑ i,a i)^2 := by
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _=>ha j) (Finset.mem_univ i)) (ha i)

theorem aliasAv_manyFlip_cap (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1) :
    (∑ l∈manyFlip,(aliasAv s l)^2)≤9/64*(∑ i,s i)^4 := by
  refine (aliasAv_manyFlip_sum s hs hs').trans ?_
  let a (p : PlaneAxes) := s p.1.1*s p.1.2
  have ha (p : PlaneAxes) : 0≤a p := mul_nonneg (hs _) (hs _)
  have he : (∑ p : PlaneAxes,s p.1.1^2*s p.1.2^2)=∑ p,a p^2 := by
    apply Finset.sum_congr rfl
    intro p _
    dsimp [a]
    ring
  rw [he]
  refine (sum_sq_le_sq_sum a ha).trans ?_
  have h := pairProducts_le_three_eighth s
  have hh : 0≤∑ p,a p := Finset.sum_nonneg fun p _=>ha p
  have hsq := pow_le_pow_left₀ hh h 2
  convert hsq using 1; ring

theorem aliasAv_zero_floor (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1) :
    1-(∑ i,s i)≤aliasAv s 0 := by
  have h01 : 1-s 0-s 1≤(1-s 0)*(1-s 1) := by nlinarith [mul_nonneg (hs 0) (hs 1)]
  have h012 : 1-s 0-s 1-s 2≤(1-s 0)*(1-s 1)*(1-s 2) := by
    have hh := mul_le_mul_of_nonneg_right h01 (sub_nonneg.mpr (hs' 2))
    nlinarith [mul_nonneg (add_nonneg (hs 0) (hs 1)) (hs 2)]
  have h0123 : 1-s 0-s 1-s 2-s 3≤(1-s 0)*(1-s 1)*(1-s 2)*(1-s 3) := by
    have hh := mul_le_mul_of_nonneg_right h012 (sub_nonneg.mpr (hs' 3))
    nlinarith [mul_nonneg (add_nonneg (add_nonneg (hs 0) (hs 1)) (hs 2)) (hs 3)]
  norm_num [aliasAv,aliasC,vertexBit,Fin.prod_univ_succ,Fin.sum_univ_succ]
  linarith

theorem woodbury_high_sum (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1/2)
    (hσ : ∑ i,s i≤15/32) :
    (∑ l∈highAlias,4*(aliasAv s l)^2/(4*aliasSigma s l-15/8)) ≤
      32*(∑ i,s i)^2/(17-32*(∑ i,s i))+9*(∑ i,s i)^4/68 := by
  let σ := ∑ i,s i
  have hone : 0<(17-32*σ)/8 := by linarith
  have hmany : 0<(17/4:ℝ) := by norm_num
  have hden1 (l : Vertex) (hl : l∈oneFlip) : (17-32*σ)/8≤4*aliasSigma s l-15/8 := by
    have h := aliasSigma_lower_flipCount s hs l
    rw [flipCount_one hl] at h
    norm_num at h
    linarith
  have hden2 (l : Vertex) (hl : l∈manyFlip) : (17/4:ℝ)≤4*aliasSigma s l-15/8 := by
    have h := aliasSigma_lower_flipCount s hs l
    have h2 : (2:ℝ)≤flipCount l := by exact_mod_cast flipCount_many hl
    linarith
  have h1 : (∑ l∈oneFlip,4*(aliasAv s l)^2/(4*aliasSigma s l-15/8))≤
      32*σ^2/(17-32*σ) := by
    have h : (∑ l∈oneFlip,4*(aliasAv s l)^2/(4*aliasSigma s l-15/8))≤
      ∑ l∈oneFlip,4*(aliasAv s l)^2/((17-32*σ)/8) :=
      Finset.sum_le_sum (fun l hl=>div_le_div_of_nonneg_left (by positivity) hone (hden1 l hl))
    rw [← Finset.sum_div,← Finset.mul_sum] at h
    have hS := (aliasAv_oneFlip_sum s hs (fun i=>(hs' i).trans (by norm_num))).trans (sum_sq_le_sq_sum s hs)
    refine h.trans ?_
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by norm_num : (0:ℝ)≤4)) hone.le
    convert hh using 1
    field_simp
    ring
  have h2 : (∑ l∈manyFlip,4*(aliasAv s l)^2/(4*aliasSigma s l-15/8))≤9*σ^4/68 := by
    have h : (∑ l∈manyFlip,4*(aliasAv s l)^2/(4*aliasSigma s l-15/8))≤
      ∑ l∈manyFlip,4*(aliasAv s l)^2/(17/4:ℝ) :=
      Finset.sum_le_sum (fun l hl=>div_le_div_of_nonneg_left (by positivity) hmany (hden2 l hl))
    rw [← Finset.sum_div,← Finset.mul_sum] at h
    refine h.trans ?_
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (aliasAv_manyFlip_cap s hs (fun i=>(hs' i).trans (by norm_num))) (by norm_num : (0:ℝ)≤4)) hmany.le
    change 4*(∑ l∈manyFlip,(aliasAv s l)^2)/(17/4:ℝ)≤_
    convert hh using 1; ring
  rw [highAlias_union,Finset.sum_union flip_disjoint]
  exact add_le_add h1 h2

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
