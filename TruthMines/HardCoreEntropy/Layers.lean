module

public import TruthMines.HardCoreEntropy.Matrix
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi

/-!
# Free and periodic stacks of layers

A state records the occupied sites of a finite cross-section. Two states are
compatible if they can occur on consecutive layers. A stack of length n+1
has n ordinary joins and, in the periodic case, one join across the seam.
-/

@[expose] public section

namespace TruthMines.HardCoreEntropy

open Finset Matrix
open scoped Classical

structure Layer where
  State : Type
  states : Fintype State
  ok : State → State → Prop
  symm : ∀ {x y}, ok x y → ok y x
  blank : State
  safe : ∀ x, ok blank x

attribute [instance] Layer.states

namespace Layer

variable (L : Layer)

def Fits (wrap : Bool) (n : ℕ) (f : Fin (n+1) → L.State) : Prop :=
  (∀ i : Fin n, L.ok (f i.castSucc) (f i.succ)) ∧
  (wrap = true → L.ok (f (Fin.last n)) (f 0))

noncomputable def stack (wrap : Bool) (n : ℕ) : Layer where
  State := {f // L.Fits wrap n f}
  states := inferInstance
  ok f g := ∀ i, L.ok (f.1 i) (g.1 i)
  symm h i := L.symm (h i)
  blank := ⟨fun _ => L.blank, fun _ => L.safe _, fun _ => L.safe _⟩
  safe _ _ := L.safe _

abbrev count := Fintype.card L.State

noncomputable def transfer : Matrix L.State L.State ℕ :=
  Matrix.of fun x y => if L.ok x y then 1 else 0

theorem transfer_symm : L.transferᵀ = L.transfer := by
  ext i j
  simp only [transpose_apply, transfer, of_apply]
  rw [show L.ok j i ↔ L.ok i j from ⟨L.symm, L.symm⟩]

abbrev Walk (n : ℕ) (x y : L.State) :=
  {f : Fin (n+1) → L.State // f 0 = x ∧ f (Fin.last n) = y ∧
    ∀ i : Fin n, L.ok (f i.castSucc) (f i.succ)}

variable {L}

private theorem sigma_ext {ι α : Type} {P : ι → α → Prop}
    (a b : Σ i : ι, {x // P i x}) (h : a.1 = b.1) (k : a.2.1 = b.2.1) : a = b := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  change i = j at h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext k)

def splitWalk (n : ℕ) (x y : L.State) :
    L.Walk (n+1) x y ≃ Σ z : {z // L.ok x z}, L.Walk n z.val y where
  toFun f := by
    refine ⟨⟨f.val (Fin.succ 0), ?_⟩, Fin.tail f.val, rfl, ?_, ?_⟩
    · simpa only [Fin.castSucc_zero, f.property.1] using f.property.2.2 0
    · exact f.property.2.1
    · exact fun i => f.property.2.2 i.succ
  invFun p := by
    obtain ⟨z,f⟩ := p
    refine ⟨Fin.cons x f.val, Fin.cons_zero _ _, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact f.property.2.1
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, f.property.1]
          using z.property
      | succ i => simpa only [Fin.castSucc_succ, Fin.cons_succ] using f.property.2.2 i
  left_inv f := by
    apply Subtype.ext
    change Fin.cons x (Fin.tail f.val) = f.val
    conv => lhs; arg 1; rw [← f.property.1]
    exact Fin.cons_self_tail f.val
  right_inv p := by
    refine sigma_ext _ _ (Subtype.ext ?_) ?_
    · exact (Fin.cons_succ (α := fun _ : Fin (n+2) => L.State) x p.2.val 0).trans p.2.property.1
    · exact Fin.tail_cons (α := fun _ : Fin (n+2) => L.State) x p.2.val

theorem zero_walks (x y : L.State) :
    Fintype.card (L.Walk 0 x y) = (1 : Matrix L.State L.State ℕ) x y := by
  rw [Matrix.one_apply]
  by_cases h : x = y
  · subst y
    have : Subsingleton (L.Walk 0 x x) := by
      refine ⟨fun f g => Subtype.ext (funext fun i => ?_)⟩
      rw [show i = 0 by omega, f.property.1, g.property.1]
    rw [ite_eq_left_iff.mpr (by simp)]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => x, rfl, rfl, Fin.elim0⟩, fun _ =>
      Subsingleton.elim _ _⟩
  · have : IsEmpty (L.Walk 0 x y) :=
      ⟨fun f => h (f.property.1.symm.trans f.property.2.1)⟩
    simp [h]

theorem card_walk (n : ℕ) (x y : L.State) :
    Fintype.card (L.Walk n x y) = (L.transfer ^ n) x y := by
  induction n generalizing x with
  | zero => rw [pow_zero]; exact zero_walks x y
  | succ n ih =>
    rw [Fintype.card_congr (splitWalk n x y), Fintype.card_sigma, pow_succ', mul_apply]
    simp_rw [ih, transfer, of_apply, ite_mul, one_mul, zero_mul, ← sum_filter]
    symm
    exact sum_subtype _ (fun z => by simp) _

/-- Cut a periodic stack at its seam. The last layer becomes the first
and last state of the resulting closed walk. -/
def closedWalk (L : Layer) (n : ℕ) :
    (L.stack true n).State ≃ Σ x : L.State, L.Walk (n+1) x x where
  toFun f := by
    let x := f.val (Fin.last n)
    refine ⟨x, Fin.cons x f.val, Fin.cons_zero _ _, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using f.property.2 rfl
      | succ i => simpa only [Fin.castSucc_succ, Fin.cons_succ] using f.property.1 i
  invFun p := by
    obtain ⟨x,f⟩ := p
    refine ⟨Fin.tail f.val, fun i => f.property.2.2 i.succ, fun _ => ?_⟩
    change L.ok (f.val (Fin.last (n+1))) (f.val (Fin.succ 0))
    rw [f.property.2.1.trans f.property.1.symm]
    exact f.property.2.2 0
  left_inv f := Subtype.ext (Fin.tail_cons (α := fun _ : Fin (n+2) => L.State) (f.val (Fin.last n)) f.val)
  right_inv p := by
    have e : Fin.tail p.2.val (Fin.last n) = p.1 := p.2.property.2.1
    refine sigma_ext _ _ e ?_
    change Fin.cons (Fin.tail p.2.val (Fin.last n)) (Fin.tail p.2.val) = p.2.val
    rw [e.trans p.2.property.1.symm]
    exact Fin.cons_self_tail p.2.val

theorem count_stack (L : Layer) (n : ℕ) :
    (L.stack true n).count = trace (L.transfer ^ (n+1)) := by
  rw [count, Fintype.card_congr (closedWalk L n), Fintype.card_sigma, trace]
  simp only [card_walk, diag_apply]

end Layer

end TruthMines.HardCoreEntropy
