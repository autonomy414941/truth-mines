module

public import TruthMines.Results.CycleAgreement.Specification

/-!
# Validity and the omitted proposal
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function

open Core.Distributed.LinearizableObjects

variable {k : ℕ} {V : Type} {h : History (Port k) V}

theorem Supported.bound {c : Cache k V} {s : Finset V} (hs : Supported c s)
    {i : Port k} (missing : c i = none) : s.card ≤ k := by
  let assign := fun x => if e : x ∈ s then (hs x e).choose else i
  have pick (x) (hx : x ∈ s) : ∃ v, c (assign x) = some (x,v) := by
    simpa only [assign,dite_eq_left hx] using (hs x hx).choose_spec
  have le : s.card ≤ (univ.erase i).card := by
    apply card_le_card_of_injOn assign
    · intro x hx
      obtain ⟨v,hv⟩ := pick x hx
      refine mem_erase.mpr ⟨fun e => ?_,mem_univ _⟩
      rw [e,missing] at hv; contradiction
    · intro x hx y hy e
      obtain ⟨v,hv⟩ := pick x hx
      obtain ⟨w,hw⟩ := pick y hy
      rw [e,hw] at hv
      exact (Prod.mk.inj (Option.some.inj hv)).1.symm
  simpa [card_erase_of_mem,Port] using le

theorem limit (hk : 0 < k) (h : History (Port k) V) :
    (answers (cyclic k V) h).card ≤ k := by
  induction h with
  | nil => simp [answers]
  | cons a h ih =>
    obtain ⟨i,v⟩ := a
    cases hi : cache h i with
    | some z =>
      have hz := (cache_seen (show cache h i = some (z.1,z.2) from hi)).2
      have hw : cyclic k V h (i,v) = z.2 := by simp [cyclic,reply,hi]
      rwa [answers,hw,insert_eq_of_mem hz]
    | none =>
      cases hn : cache h (succ i) with
      | none =>
        have ne : succ i ≠ i := no_loop (by decide) (by omega)
        apply (supported _).bound (i := succ i)
        simp [cache,put,hi,ne,hn]
      | some z =>
        apply Supported.bound _ hi
        intro x hx
        rw [answers] at hx
        rcases mem_insert.mp hx with rfl|e
        · exact ⟨succ i,z.2,by simp [cyclic,reply,hi,hn]⟩
        · exact supported _ _ e

/-- All finite sequential behaviors satisfy proposal validity and k-agreement. -/
theorem dlsa (k : ℕ) (hk : 0 < k) (V : Type) : DLSA (cyclic k V) k where
  valid h a := by
    obtain ⟨i,v⟩ := a
    have hm : cyclic k V h (i,v) ∈ answers (cyclic k V) ((i,v) :: h) := by
      rw [answers]; exact mem_insert_self _ _
    obtain ⟨p,x,hx⟩ := supported _ _ hm
    rcases List.mem_cons.mp (cache_seen hx).1 with e|e
    · exact .inl (Prod.mk.inj e).2
    · exact .inr ⟨_,e,rfl⟩
  bound := limit hk

end TruthMines.Results.CycleAgreement
