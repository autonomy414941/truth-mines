module

public import TruthMines.Results.FixedOrderBases.Partners
public import TruthMines.Results.CyclicTripleBasis.Counting

/-! # Conditions on a finite cyclic quotient -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T U G H I : Type} {h : ℕ}

/-- A representation with one input per label. -/
def total [AddCommMonoid G] (A : T → U → G) (f : Fin h ↪ T) (x : Fin h → U) : G :=
  ∑ j, A (f j) (x j)

/-- Does varying one translation by x allow the witnesses to concur?
The set b indicates which witnesses use this translation. -/
def Concurrent [AddCommGroup G] (A : T → U → G) (P : I → Finset T) (b : Finset I)
    (v : I → G) (x : G) : Prop :=
  ∃ y : G, ∀ i, ∃ u : T → U, y = v i + (if i ∈ b then x else 0) + ∑ l ∈ P i, A l (u l)

def Sparse [AddCommGroup G] [Fintype G] (A : T → U → G) (P : I → Finset T) (b : Finset I)
    (ε : ℝ) : Prop := ∀ v, Rare ε (Concurrent A P b v)

structure Layer (T : Type) (h : ℕ) where
  q : ℕ
  U : Type
  fin : Fintype U
  pos : 0 < q
  nonempty : Nonempty U
  size : Fintype.card U ^ h ≤ q
  A : T → U → ZMod q

attribute [instance] Layer.fin Layer.nonempty

instance (B : Layer T h) : NeZero B.q := ⟨B.pos.ne'⟩

def Layer.Rich (B : Layer T h) (ε : ℝ) : Prop :=
  ∀ f : Fin h ↪ T, (1 - ε) * B.q ≤ ((outputs (total B.A f)).card : ℝ)

def Feasible (h : ℕ) (P : I → Finset T) (b : Finset I) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ B : Layer T h,
    L ≤ Fintype.card B.U ∧ B.Rich ε ∧ Sparse B.A P b ε

section Group
variable [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H)

lemma total_equiv [Fintype U] (A : T → U → G) (f : Fin h ↪ T) :
    (outputs (total (fun l u => e (A l u)) f)).card = (outputs (total A f)).card := by
  rw [← card_outputs_comp _ e.injective]
  congr 2
  ext
  simp [total]

lemma rare_equiv [Fintype G] [Fintype H] {ε : ℝ} (P : H → Prop)
    (hp : Rare ε (fun x => P (e x))) : Rare ε P := by
  have he : hits (fun x => P (e x)) = hits P :=
    e.toEquiv.sum_comp (fun y => if P y then (1 : ℝ) else 0)
  rw [Rare, he, Fintype.card_congr e.toEquiv] at hp
  exact hp

lemma sparse_equiv [Fintype G] [Fintype H] (A : T → U → G)
    {P : I → Finset T} {b : Finset I} {ε : ℝ} (hs : Sparse A P b ε) :
    Sparse (fun l u => e (A l u)) P b ε := by
  intro v
  apply rare_equiv e
  apply (hs (e.symm ∘ v)).of_imp
  rintro x ⟨y, hy⟩
  refine ⟨e.symm y, fun i => ?_⟩
  obtain ⟨u, hu⟩ := hy i
  exact ⟨u, by rw [hu]; simp [map_sum, apply_ite e.symm]⟩

end Group

end TruthMines.Results.FixedOrderBases
