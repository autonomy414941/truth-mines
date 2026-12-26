module

public import TruthMines.Results.EDSAbelianUnits.ChartFactors
public import Mathlib.Data.Finset.Erase

/-! In a Cartesian chart, deleting a color restricts precisely its
own factor. All other factors still have their original paths. -/

@[expose] public section

namespace TruthMines.Results.EDSAbelianUnits.ProductPaths

open TruthMines.Results.EDSAbelianUnits.ChartProduct
open TruthMines.Results.EDSAbelianUnits.ChartFactors

variable {G P I V : Type*} [CommGroup G] (M : CoordinateAction G P I V)

def ChartAvoid (j : I) (x y : P) : Prop :=
  ∃ i, i ≠ j ∧ ∀ k, k ≠ i → M.read x k = M.read y k

def FactorAvoid (j : I) (u v : Factor M (name M j)) : Prop :=
  ∃ i : FactorName M (name M j), i.val ≠ j ∧
    ∀ k : FactorName M (name M j), k ≠ i → read M (name M j) u k = read M (name M j) v k

theorem project_avoiding (j : I) {x y : P}
    (h : Relation.ReflTransGen (ChartAvoid M j) x y) :
    Relation.ReflTransGen (FactorAvoid M j)
      (project M (name M j) x) (project M (name M j) y) := by
  classical
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ he ih =>
    obtain ⟨i,hi,hh⟩ := he
    by_cases heq : name M i = name M j
    · exact ih.tail ⟨⟨i,heq⟩,hi,fun k hk => hh k.val (fun e => hk (Subtype.ext e))⟩
    · have e : project M (name M j) x = project M (name M j) y := Quotient.sound
        (fun k hk => hh k (fun hki => heq (hki ▸ hk)))
      simpa only [e] using ih

variable [Fintype (Aggregate M)] [DecidableEq (Aggregate M)]
  (e : P ≃ ∀ o : Aggregate M, Factor M o) (he : ∀ x o, e x o = project M o x)

def adjust (x : P) (o : Aggregate M) (u : Factor M o) : P :=
  e.symm (Function.update (e x) o u)

omit [Fintype (Aggregate M)] in
include he in
theorem adjust_project (x : P) (o : Aggregate M) (u : Factor M o) (t : Aggregate M) :
    project M t (adjust M e x o u) = Function.update (e x) o u t := by
  rw [← he, adjust, Equiv.apply_symm_apply]

omit [Fintype (Aggregate M)] in
include he in
theorem adjust_self (x : P) (o : Aggregate M) :
    adjust M e x o (project M o x) = x := by
  rw [← he,adjust,Function.update_eq_self,Equiv.symm_apply_apply]

omit [Fintype (Aggregate M)] in
include he in
theorem adjust_edge (j : I) (x : P) (o : Aggregate M) {u v : Factor M o}
    {i : FactorName M o} (hi : i.val ≠ j)
    (h : ∀ k : FactorName M o, k ≠ i → read M o u k = read M o v k) :
    ChartAvoid M j (adjust M e x o u) (adjust M e x o v) := by
  classical
  refine ⟨i.val,hi,fun k hk => ?_⟩
  by_cases ho : name M k = o
  · change read M o (project M o (adjust M e x o u)) ⟨k,ho⟩ =
      read M o (project M o (adjust M e x o v)) ⟨k,ho⟩
    rw [adjust_project M e he,adjust_project M e he,Function.update_self,Function.update_self]
    exact h _ (fun hk' => hk (congrArg Subtype.val hk'))
  · change read M (name M k) (project M (name M k) (adjust M e x o u)) ⟨k,rfl⟩ =
      read M (name M k) (project M (name M k) (adjust M e x o v)) ⟨k,rfl⟩
    rw [adjust_project M e he,adjust_project M e he,Function.update_of_ne ho,Function.update_of_ne ho]

omit [Fintype (Aggregate M)] in
include he in
theorem adjust_avoiding (j : I) (x : P) {u v : Factor M (name M j)}
    (h : Relation.ReflTransGen (FactorAvoid M j) u v) :
    Relation.ReflTransGen (ChartAvoid M j) (adjust M e x (name M j) u) (adjust M e x (name M j) v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hw ih =>
    obtain ⟨k,hk,he'⟩ := hw
    exact ih.tail (adjust_edge M e he j x (name M j) hk he')

omit [Fintype (Aggregate M)] in
include he in
theorem adjust_other (j : I) (x : P) {o : Aggregate M} (ho : o ≠ name M j)
    {u v : Factor M o} (h : Relation.ReflTransGen (Edge (factorAction M o)) u v) :
    Relation.ReflTransGen (ChartAvoid M j) (adjust M e x o u) (adjust M e x o v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hw ih =>
    obtain ⟨k,hk⟩ := hw
    exact ih.tail (adjust_edge M e he j x o (fun h => ho (h ▸ k.property.symm)) hk)

include he in
theorem join_other_factors (j : I) (x y : P)
    (hC : ∀ o (u v : Factor M o), Relation.ReflTransGen (Edge (factorAction M o)) u v)
    (hSame : project M (name M j) x = project M (name M j) y) :
    Relation.ReflTransGen (ChartAvoid M j) x y := by
  classical
  let blend (s : Finset (Aggregate M)) : P :=
    e.symm (fun o => if o ∈ s then project M o y else project M o x)
  have tile (s : Finset (Aggregate M)) (o : Aggregate M) :
      project M o (blend s) = if o ∈ s then project M o y else project M o x := by
    rw [← he,show e (blend s) = _ from Equiv.apply_symm_apply e _]
  have hEmpty : blend ∅ = x := by
    apply e.injective
    funext o
    simp [he,tile]
  have hstep (s : Finset (Aggregate M)) (t : Aggregate M) (ht : t ∉ s) :
      adjust M e (blend s) t (project M t y) = blend (insert t s) := by
    apply e.injective
    funext o
    rw [he,he,adjust_project M e he,tile]
    by_cases ho : o = t
    · subst o
      simp
    · rw [Function.update_of_ne ho,he,tile]
      simp [ho]
  have walk (s : Finset (Aggregate M)) (hs : name M j ∉ s) :
      Relation.ReflTransGen (ChartAvoid M j) x (blend s) := by
    induction s using Finset.induction_on with
    | empty => rw [hEmpty]
    | insert t s ht ih =>
      have hts : t ≠ name M j := fun heq => hs (heq ▸ Finset.mem_insert_self _ _)
      have hs' : name M j ∉ s := fun hm => hs (Finset.mem_insert_of_mem hm)
      have hpath := adjust_other M e he j (blend s) hts (hC t (project M t (blend s)) (project M t y))
      rw [adjust_self M e he,hstep s t ht] at hpath
      exact (ih hs').trans hpath
  let S : Finset (Aggregate M) := Finset.univ.erase (name M j)
  have hFinal : blend S = y := by
    apply e.injective
    funext o
    rw [he,he,tile]
    by_cases ho : o = name M j
    · subst o
      simpa [S] using hSame
    · simp [S,ho]
  simpa only [hFinal] using walk S (by simp [S])

include he in
theorem avoids_iff_factor (j : I) (x y : P)
    (hC : ∀ o (u v : Factor M o), Relation.ReflTransGen (Edge (factorAction M o)) u v) :
    Relation.ReflTransGen (ChartAvoid M j) x y ↔
      Relation.ReflTransGen (FactorAvoid M j)
        (project M (name M j) x) (project M (name M j) y) := by
  constructor
  · exact project_avoiding M j
  · intro hp
    let z := adjust M e x (name M j) (project M (name M j) y)
    have hfirst := adjust_avoiding M e he j x hp
    rw [adjust_self M e he] at hfirst
    have hz : project M (name M j) z = project M (name M j) y := by
      change project M (name M j) (adjust M e x (name M j) (project M (name M j) y)) = _
      rw [adjust_project M e he,Function.update_self]
    exact hfirst.trans (join_other_factors M e he j z y hC hz)

end TruthMines.Results.EDSAbelianUnits.ProductPaths
