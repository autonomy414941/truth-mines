module

public import TruthMines.Core.Complexity.SubexponentialSAT.StraightAtoms

/-! A finite list of simultaneous independent initialization writes,
executed sequentially without changing any of its source registers. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage

open FiniteStackTM2.Structured
variable {S A : Type} [DecidableEq S]

def Atom.Reads (a : Atom S) : S→Prop :=
  match a with
  | .const _ _ => fun _ => False
  | .assign _ _ x y => fun r => r=x ∨ r=y
  | .copy src _ _ => fun r => r=src

theorem Atom.value_apply_of_not_read (a b : Atom S) (M : Registers S A) (h : ¬a.Reads b.dst) :
    a.value (b.apply M)=a.value M := by
  cases a with
  | const dst n => rfl
  | assign op dst x y =>
    have hx : x≠b.dst := fun he => h (Or.inl he.symm)
    have hy : y≠b.dst := fun he => h (Or.inr he.symm)
    simp only [Atom.value,Atom.apply,Registers.scalar_set_ne _ hx,Registers.scalar_set_ne _ hy]
  | copy src dst hd =>
    have hs : src≠b.dst := fun he => h he.symm
    exact Registers.scalar_set_ne _ hs _

def Independent (as : List (Atom S)) : Prop :=
  (as.map Atom.dst).Nodup ∧ ∀ a∈as,∀ b∈as,¬a.Reads b.dst

omit [DecidableEq S] in
theorem Independent.tail {a : Atom S} {as : List (Atom S)} (h : Independent (a::as)) : Independent as :=
  ⟨(List.nodup_cons.mp h.1).2,fun b hb c hc => h.2 b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)⟩

theorem atomsGood_independent (as : List (Atom S)) (M : Registers S A) (B : ℕ)
    (h : Independent as) (hV : ∀ a∈as,a.value M≤B) : AtomsGood B M as := by
  induction as generalizing M with
  | nil => trivial
  | cons a as ih =>
    refine ⟨hV a List.mem_cons_self,ih _ h.tail ?_⟩
    intro b hb
    rw [b.value_apply_of_not_read a M (h.2 b (List.mem_cons_of_mem _ hb) a List.mem_cons_self)]
    exact hV _ (List.mem_cons_of_mem _ hb)

theorem atomsState_independent (as : List (Atom S)) (M : Registers S A) (h : Independent as)
    (a : Atom S) (ha : a∈as) : (atomsState M as).scalar a.dst=a.value M := by
  induction as generalizing M with
  | nil => contradiction
  | cons b as ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · have hn : ∀ u∈as,u.dst≠a.dst := by
        intro u hu he
        exact (List.nodup_cons.mp h.1).1 (List.mem_map.mpr ⟨u,hu,he⟩)
      rw [atomsState,atomsState_scalar _ _ _ hn]
      simp [Atom.apply]
    · rw [atomsState,ih (b.apply M) h.tail ha,a.value_apply_of_not_read b M
        (h.2 a (List.mem_cons_of_mem _ ha) b List.mem_cons_self)]

end TruthMines.Core.Complexity.SubexponentialSAT.BoundedLanguage
