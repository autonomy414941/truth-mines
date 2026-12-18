module

public import TruthMines.BooleanMinors.Lists
public import TruthMines.BooleanMinors.Algebraic
public import Mathlib.Logic.Equiv.Fintype

@[expose] public noncomputable section

namespace TruthMines.BooleanMinors

open Finset

/-- A finite Boolean promise constraint language. Existence of a unary homomorphism
is unnecessary for the structural statement, so we allow arbitrary pairs. -/
structure Template where
  size : ℕ
  arity : Fin size → ℕ
  strict : ∀ j, Set (Fin (arity j) → Bit)
  weak : ∀ j, Set (Fin (arity j) → Bit)

namespace Template
variable (P : Template)

/-- Coordinatewise application sends lists of strict tuples to weak tuples. -/
def Pol {n : ℕ} (f : Op (Fin n)) : Prop :=
  ∀ j, ∀ T : Fin n → Fin (P.arity j) → Bit, (∀ i, T i ∈ P.strict j) →
    (fun r => f (fun i => T i r)) ∈ P.weak j

theorem minor {n k : ℕ} {f : Op (Fin n)} (hf : P.Pol f) (p : Fin n → Fin k) :
    P.Pol (fun x => f (x ∘ p)) :=
  fun j T hT => hf j (T ∘ p) (fun i => hT (p i))

def AllOdd : Prop :=
  ∀ k : ℕ, Odd k → ∃ f : Op (Fin k), P.Pol f ∧ ∀ x y, wt x = wt y → f x = f y

def Layered : Prop :=
  ∃ B N : ℕ, 0 < N ∧ ∃ L : Lists, Bounded L B ∧
    ∀ a f p, Chain N a f p → 0 < a 0 → P.Pol (f 0) → Overlap L N a f p

theorem missing (d : ℕ)
    (hd : ∀ n : ℕ, 0 < n → ∀ f : Op (Fin n), P.Pol f → DegreeLE d f)
    (hm : ¬ P.AllOdd) : P.Layered := by
  unfold AllOdd at hm
  push Not at hm
  obtain ⟨k,hk,h⟩ := hm
  obtain ⟨B,N,hN,L,hL,hw⟩ := bounded_degree_lists d hk
  refine ⟨B,N,hN,L,hL,fun a f p hc ha hf => hw a f p hc (hd _ ha _ hf).low ?_⟩
  rintro ⟨q,hq⟩
  obtain ⟨x,y,hxy,he⟩ := h _ (P.minor hf q)
  exact he (hq x y hxy)

private theorem move_small {n : ℕ} (S : Finset (Fin n)) (hs : 2*S.card ≤ n) :
    ∃ p : Equiv.Perm (Fin n), ∀ i ∈ S, p i ∉ S := by
  have he : Fintype.card S ≤ Fintype.card ↥(Sᶜ : Finset (Fin n)) := by
    simp; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun i : S => i.val)
    (fun i => (e i).val) Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨p,fun i hi => ?_⟩
  have hu : p i = (e ⟨i,hi⟩).val := hp ⟨i,hi⟩
  exact hu.symm ▸ (mem_compl.mp (e ⟨i,hi⟩).property)

theorem exclusive (h : P.Layered) : ¬ P.AllOdd := by
  obtain ⟨B,N,_,L,hb,ho⟩ := h
  intro hall
  let k := 2*B+1
  obtain ⟨f,hf,hs⟩ := hall k ⟨B,rfl⟩
  obtain ⟨p,hp⟩ := move_small (L k f) (by exact (Nat.mul_le_mul_left 2 (hb k f)).trans (Nat.le_succ _))
  have hc : Chain N (fun _ => k) (fun _ => f) (fun _ => p) := by
    intro i hi x
    exact hs x (x ∘ p) (Equiv.sum_comp p (fun j => iv (x j))).symm
  obtain ⟨i,_,j,hj,hj'⟩ := ho _ _ _ hc (by unfold k; omega) hf
  exact hp j hj hj'

/-- The structural dichotomy for Boolean promise templates of bounded F₂ degree.
The algorithmic and hardness transfer theorems are separate literature results. -/
theorem boolean_pcsp_alternative (d : ℕ)
    (hd : ∀ n : ℕ, 0 < n → ∀ f : Op (Fin n), P.Pol f → DegreeLE d f) :
    P.Layered ↔ ¬ P.AllOdd :=
  ⟨P.exclusive, P.missing d hd⟩

end Template

end TruthMines.BooleanMinors
