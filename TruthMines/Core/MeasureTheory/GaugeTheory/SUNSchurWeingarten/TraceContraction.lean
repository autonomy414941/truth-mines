/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.WeingartenFunction
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Logic.Equiv.Prod

/-! # Genuine permutation trace contractions and elementary cycle splicing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Matrix Finset Equiv
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Rem (a : I) := {x : I // x≠a}

def splice (σ : Equiv.Perm I) (a : I) : Equiv.Perm I := Equiv.swap a (σ a)*σ

theorem splice_fixed (σ : Equiv.Perm I) (a : I) : splice σ a a=a := by
  simp [splice]

def erasePerm (σ : Equiv.Perm I) (a : I) : Equiv.Perm (Rem a) :=
  (splice σ a).subtypePerm (fun x => by
    constructor
    · intro h hx
      subst x
      exact h (splice_fixed σ a)
    · intro h hx
      exact h ((splice σ a).injective (hx.trans (splice_fixed σ a).symm)))

theorem erasePerm_val (σ : Equiv.Perm I) (a : I) (x : Rem a) :
    (erasePerm σ a x).val=splice σ a x.val := rfl

theorem erasePerm_of_ne_pred (σ : Equiv.Perm I) (a : I) (x : Rem a)
    (hx : x.val≠σ.symm a) :
    (erasePerm σ a x).val=σ x.val := by
  rw [erasePerm_val,splice,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne]
  · intro h
    exact hx (σ.injective (h.trans (σ.apply_symm_apply a).symm))
  · exact fun h => x.property (σ.injective h)

theorem pred_ne (σ : Equiv.Perm I) (a : I) (h : σ a≠a) : σ.symm a≠a := by
  intro he
  exact h ((congrArg σ he).symm.trans (σ.apply_symm_apply a))

def predRem (σ : Equiv.Perm I) (a : I) (h : σ a≠a) : Rem a :=
  ⟨σ.symm a,pred_ne σ a h⟩

theorem erasePerm_pred (σ : Equiv.Perm I) (a : I) (h : σ a≠a) :
    erasePerm σ a (predRem σ a h)=⟨σ a,h⟩ := by
  apply Subtype.ext
  rw [erasePerm_val,splice,Equiv.Perm.mul_apply]
  change Equiv.swap a (σ a) (σ (σ.symm a))=σ a
  rw [σ.apply_symm_apply,Equiv.swap_apply_left]

private theorem funSplitAt_at_index (a : I) (v : J×(Rem a→J)) :
    (Equiv.funSplitAt a J).symm v a=v.1 := by
  simp [Equiv.funSplitAt_symm_apply]

private theorem funSplitAt_at_complement (a : I) (v : J×(Rem a→J)) (x : Rem a) :
    (Equiv.funSplitAt a J).symm v x=v.2 x := by
  simp [Equiv.funSplitAt_symm_apply,x.property]

theorem prod_split {R : Type*} [CommMonoid R] (a : I) (f : I→R) :
    (∏ i, f i)=f a*∏ j : Rem a, f j := by
  rw [← Finset.prod_subtype (Finset.univ.erase a) (by intro x; simp) f]
  exact (Finset.mul_prod_erase _ _ (mem_univ _)).symm

def permTrace (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) : ℂ :=
  ∑ x : I→J, ∏ t, M t (x t) (x (σ t))

theorem permTrace_split (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) (a : I) :
    permTrace M σ=∑ v : J×(Rem a→J),
      ∏ t, M t ((Equiv.funSplitAt a J).symm v t) ((Equiv.funSplitAt a J).symm v (σ t)) := by
  unfold permTrace
  apply Fintype.sum_equiv (Equiv.funSplitAt a J)
  intro x
  rw [Equiv.symm_apply_apply]

theorem permTrace_fixed (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) (a : I)
    (ha : σ a=a) :
    permTrace M σ = (M a).trace*permTrace (fun j : Rem a => M j) (erasePerm σ a) := by
  rw [permTrace_split M σ a]
  have hs (t : Rem a) : (erasePerm σ a t).val=σ t.val := by
    apply erasePerm_of_ne_pred
    have he : σ.symm a=a := σ.symm_apply_eq.mpr ha.symm
    rw [he]
    exact t.property
  have hprod (v : J×(Rem a→J)) :
      (∏ t, M t ((Equiv.funSplitAt a J).symm v t) ((Equiv.funSplitAt a J).symm v (σ t))) =
      M a v.1 v.1*(∏ t : Rem a, M t (v.2 t) (v.2 (erasePerm σ a t))) := by
    rw [prod_split a,ha,funSplitAt_at_index]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    rw [← hs t,funSplitAt_at_complement,funSplitAt_at_complement]
  simp_rw [hprod,Fintype.sum_prod_type,← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rfl

def spliceMatrices (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) (a : I) (h : σ a≠a)
    (t : Rem a) : Matrix J J ℂ :=
  if t=predRem σ a h then M t*M a else M t

theorem permTrace_nonfixed (M : I→Matrix J J ℂ) (σ : Equiv.Perm I) (a : I)
    (h : σ a≠a) :
    permTrace M σ = permTrace (spliceMatrices M σ a h) (erasePerm σ a) := by
  let p := predRem σ a h
  let q : Rem a := ⟨σ a,h⟩
  let T := erasePerm σ a
  let F (f : Rem a→J) := ∏ t : Rem p, M t.val.val (f t.val) (f (T t.val))
  have hs (t : Rem p) : (T t.val).val=σ t.val.val := by
    apply erasePerm_of_ne_pred
    intro he
    exact t.property (Subtype.ext he)
  have hprod (v : J×(Rem a→J)) :
      (∏ t, M t ((Equiv.funSplitAt a J).symm v t) ((Equiv.funSplitAt a J).symm v (σ t))) =
      (M p.val (v.2 p) v.1 * M a v.1 (v.2 q))*F v.2 := by
    rw [prod_split a,funSplitAt_at_index]
    have hq : (Equiv.funSplitAt a J).symm v (σ a)=v.2 q := funSplitAt_at_complement a v q
    rw [hq,prod_split p]
    have hp1 : (Equiv.funSplitAt a J).symm v p.val=v.2 p := funSplitAt_at_complement a v p
    have hp2 : σ p.val=a := σ.apply_symm_apply a
    rw [hp1,hp2,funSplitAt_at_index]
    have hrest : (∏ t : Rem p, M t.val.val ((Equiv.funSplitAt a J).symm v t.val.val)
      ((Equiv.funSplitAt a J).symm v (σ t.val.val)))=F v.2 := by
      unfold F
      apply Finset.prod_congr rfl
      intro t _
      rw [← hs t,funSplitAt_at_complement,funSplitAt_at_complement]
    rw [hrest]
    ring
  rw [permTrace_split M σ a]
  simp_rw [hprod,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,← Matrix.mul_apply]
  unfold permTrace
  apply Finset.sum_congr rfl
  intro f _
  rw [prod_split p]
  have hp : T p=q := erasePerm_pred σ a h
  rw [hp,spliceMatrices,if_pos rfl]
  congr 1
  unfold F
  apply Finset.prod_congr rfl
  intro t _
  rw [spliceMatrices,if_neg t.property]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
