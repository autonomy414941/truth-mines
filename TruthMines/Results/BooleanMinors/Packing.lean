module

public import TruthMines.Results.BooleanMinors.Tree
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
open Finset
variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

variable {b n : ℕ} {f : Op I}

omit [Fintype I] in
theorem union_bound {α : Type} [DecidableEq α] (s : Finset I) (p : I → Finset α)
    (h : ∀ i, (p i).card ≤ d) : (s.biUnion p).card ≤ s.card*d := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := s) (fun i _ => h i)

theorem pack (p : Fin b → I → Option (Tree b n)) (hp : ∀ i, Hit f b n (p i))
    (hsep : ∀ i j x, x ∈ live (p i) → x ∈ live (p j) → i = j) :
    Rich f b (n+1) := by
  classical
  let M (x : I) := ∃ i, (p i x).isSome
  let r (x : I) : Option (Fin b × Tree b n) :=
    if h : M x then (p h.choose x).map (fun z => (h.choose,z)) else none
  refine ⟨r,?_⟩
  intro i
  obtain ⟨g,hg,hpi⟩ := hp i
  refine ⟨g,hg,fun x t => Eq.trans (congrArg f ?_) (hpi x t)⟩
  ext u
  unfold Function.comp branch r put
  by_cases h : M u
  · rw [dite_eq_left h]
    have hne : p h.choose u ≠ none := by
      have := h.choose_spec
      exact Option.ne_none_iff_isSome.mpr this
    by_cases q : i = h.choose
    · subst i; cases p h.choose u <;> simp
    have hz : p i u = none := by
      by_contra hb
      exact q (hsep _ _ u (by simpa using hb) (by simpa using hne))
    cases he : p h.choose u <;> simp [hz,q]
  · rw [dite_eq_right h]
    have hz : p i u = none := by
      cases he : p i u
      · rfl
      · exact (h ⟨i,by simp [he]⟩).elim
    simp [hz]

/-- A small transversal unless the next branching level is already present. -/
theorem cover (hd : Low (d+1) f) (hn : ¬ Rich f b (n+1)) :
    ∃ S : Finset I, S.card ≤ b * cost b n d ∧
      ∀ p, Hit f b n p → ∃ x ∈ live p, x ∈ S := by
  classical
  by_contra! h
  have build (k : ℕ) (hk : k ≤ b) :
      ∃ p : Fin k → I → Option (Tree b n),
      (∀ i, Hit f b n (p i)) ∧ (∀ i, (live (p i)).card ≤ cost b n d) ∧
      (∀ i j x, x ∈ live (p i) → x ∈ live (p j) → i = j) := by
    induction k with
    | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨p,hp,hc,hs⟩ := ih (by omega)
      let S := univ.biUnion (fun i => live (p i))
      have hc' : S.card ≤ b * cost b n d := by
        refine (union_bound _ _ hc).trans (Nat.mul_le_mul_right _ ?_)
        simp; omega
      obtain ⟨q,hq,hq'⟩ := h S hc'
      obtain ⟨r,hr,hrs,hrc⟩ := hq.compress hd
      have no (i) (x) (hx : x ∈ live r) (hy : x ∈ live (p i)) : False :=
        hq' x (hrs hx) (mem_biUnion.mpr ⟨i,mem_univ _,hy⟩)
      refine ⟨Fin.cons r p,?_,?_,?_⟩
      · intro i; cases i using Fin.cases with
        | zero => exact hr
        | succ i => exact hp i
      · intro i; cases i using Fin.cases with
        | zero => exact hrc
        | succ i => exact hc i
      intro i j x
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
      · intros; trivial
      · exact fun a c => (no _ _ a c).elim
      · exact fun a c => (no _ _ c a).elim
      · exact fun a c => congrArg Fin.succ (hs _ _ _ a c)
  obtain ⟨p,hp,_,hs⟩ := build b le_rfl
  exact hn (pack p hp hs)

end TruthMines.Results.BooleanMinors
