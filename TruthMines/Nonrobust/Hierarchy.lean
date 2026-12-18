module

public import TruthMines.Nonrobust.Correct
public import TruthMines.Nonrobust.VerifierBound
public import TruthMines.Nonrobust.OracleBound
public import Mathlib.Data.Fintype.BigOperators

/-!
# A failure of robustness for the deterministic wait-free hierarchy
-/

@[expose] public noncomputable section

namespace TruthMines.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

theorem actor_count : Fintype.card Actor = 8912896 := by
  let e : Actor ≃ Bool × Bool × Fin 17 × (Fin 17 → Bool) :=
    ⟨fun p => (p.win,p.rest),fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  decide

/-- Single-type consensus with arbitrarily initialized copies and registers.
The impossibilities below hold even with snapshots and the log helpers. -/
def Can (P : Type) (T : Object) : Prop :=
  ∃ (I R V S : Type) (M : System P ⟨I,fun _ => T,R,V⟩ S Bool), M.Solves

/-- The selected register location is determined before the read. -/
def SingleReads {P S : Type} {K : Kit} (M : System P K S Bool) : Prop :=
  ∀ (p : P) (s : S) (f : (K.Key → K.Msg) → S),
    M.next p s = .ask .read f → ∃ k, ∀ a b, a k = b k → f a = f b

/-- The positive witness uses only the two types and individual registers.
Every returned bit belongs to a participating process. -/
def Together (P : Type) (T U : Object) : Prop :=
  ∃ (K : Kit) (_ : ∀ i, K.obj i = T ∨ K.obj i = U) (S : Type) (M : System P K S Bool),
    M.Ordinary ∧ SingleReads M ∧ M.Solves ∧
    ∀ u l p d, M.Decided (M.run u l) p d → ∃ q ∈ l, u q = d

theorem single : SingleReads Mixed.protocol := by
  intro p s f h
  change Mixed.next p s = _ at h
  cases s <;> cases h
  next w => exact ⟨w,fun _ _ e => congrArg Mixed.PC.halt e⟩

theorem together : Together Actor (device .X) (device .Y) := by
  refine ⟨Mixed.kit,?_,Mixed.PC,Mixed.protocol,Mixed.ordinary,single,Mixed.solves,
    fun _ _ _ _ => Mixed.participated⟩
  rintro (w|_|_)
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl

def FiniteType (T : Object) : Prop := Finite T.State ∧ Finite T.Op ∧ Finite T.Reply

theorem finite_device (k : Kind) : FiniteType (device k) :=
  ⟨inferInstanceAs (Finite State),inferInstanceAs (Finite Op),inferInstanceAs (Finite Reply)⟩

/-- At one finite process count, two finite, total deterministic object types
solve wait-free binary consensus jointly although neither suffices alone. -/
theorem nonrobust :
    ∃ (P : Type) (_ : Fintype P) (T U : Object), Fintype.card P = 8912896 ∧
      FiniteType T ∧ FiniteType U ∧ ¬ Can P T ∧ ¬ Can P U ∧ Together P T U := by
  refine ⟨Actor,inferInstance,device .X,device .Y,actor_count,finite_device _,finite_device _,
    ?_,?_,together⟩
  · rintro ⟨I,R,V,S,M,h⟩
    exact Verify.impossible M h
  · rintro ⟨I,R,V,S,M,h⟩
    exact Oracle.impossible M h

end TruthMines.Nonrobust
