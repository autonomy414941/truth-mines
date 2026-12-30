module

public import TruthMines.Results.RepeatedSites.Statement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.RepeatedSites

open Finset
open scoped BigOperators Classical

variable {I P C J R : Type}

/-- An assignment e induces the supplier of every position by pulling
the slot placement back along e. -/
def named (σ : I → J) (e : I ≃ P) : P → J := σ ∘ e.symm

def split (σ : I → J) (f : P → J) (e : {e : I ≃ P // named σ e = f}) (j : J) :
    Local σ f j :=
  Equiv.subtypeEquiv e.val fun i => by
    rw [← congrFun e.property (e.val i)]
    simp [named]

def stitch (σ : I → J) (f : P → J) (τ : ∀ j, Local σ f j) : I ≃ P :=
  (Equiv.sigmaFiberEquiv σ).symm.trans
    ((Equiv.sigmaCongrRight τ).trans (Equiv.sigmaFiberEquiv f))

theorem stitch_at (σ : I → J) (f : P → J) (τ : ∀ j, Local σ f j)
    (j : J) (i : {u // σ u = j}) : stitch σ f τ i.val = (τ j i).val := by
  rcases i with ⟨i, rfl⟩
  rfl

theorem named_stitch (σ : I → J) (f : P → J) (τ : ∀ j, Local σ f j) :
    named σ (stitch σ f τ) = f := by
  funext p
  obtain ⟨i, rfl⟩ := (stitch σ f τ).surjective p
  unfold named
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact (τ (σ i) ⟨i, rfl⟩).property.symm

def splitEquiv (σ : I → J) (f : P → J) :
    {e : I ≃ P // named σ e = f} ≃ (∀ j, Local σ f j) where
  toFun := split σ f
  invFun τ := ⟨stitch σ f τ, named_stitch σ f τ⟩
  left_inv _ := by apply Subtype.ext; apply Equiv.ext; intro i; rfl
  right_inv τ := by
    funext j
    apply Equiv.ext
    intro i
    exact Subtype.ext (stitch_at σ f τ j i)

variable [Fintype I] [Fintype P] [Fintype C] [Fintype J] [CommSemiring R]

theorem separate (σ : I → J) (w : I → P → R) :
    (∑ e : I ≃ P, ∏ i, w i (e i)) = ∑ f : P → J, ∏ j, ∑ τ : Local σ f j,
      ∏ i : {u // σ u = j}, w i.val (τ i).val := by
  rw [← Fintype.sum_fiberwise (named σ) (fun e => ∏ i, w i (e i))]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (splitEquiv σ f) _ _ fun e => ?_
  exact (Fintype.prod_fiberwise σ (fun i => w i (e.val i))).symm

theorem regrouping_bound : Claim.regrouping := by
  intro I P C J R _ _ _ _ _ colour place w
  let v := fun (χ : I → C) (i : I) (p : P) => if χ i = colour p then w i p else 0
  calc
    _ = ∑ e : I ≃ P, ∑ χ : I → C, ∏ i, v χ i (e i) := by
      refine sum_congr rfl fun e _ => ?_
      symm
      rw [sum_eq_single (colour ∘ e)]
      · simp [v]
      · intro χ _ hχ
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hχ
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
      simp
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun χ _ => separate (place χ) (v χ)

end TruthMines.Results.RepeatedSites
