module

public import TruthMines.Results.TwoShotSeparation.Gate
public import Mathlib.Data.Finset.Max

/-!
# Wait-free two-shot consensus with the mixed finite bank
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type}

namespace Bank

variable {L : Log P} {c : P} {l : List P} {a b : P → ℕ} {input v out : P → Bool}

theorem Layer.agree (E : Layer L c l a b v out) (st : Start L) (hc : c ∉ l)
    (same : ∀ i ∈ l, ∀ j ∈ l, v i = v j) :
    ∃ w ∈ c :: l, ∀ p ∈ c :: l, out p = v w := by
  obtain ⟨w,hw,minf⟩ := Finset.exists_min_image (c :: l).toFinset E.f
    ⟨c,by simp⟩
  have hw' := List.mem_toFinset.mp hw
  have first (p : P) (hp : p ∈ c :: l) : E.f w ≤ E.f p := minf _ (List.mem_toFinset.mpr hp)
  have writes (k : ℕ) (p : P) (z : Bool) (h : L.At p k (put c (team c w) z)) :
      z = v w := by
    obtain ⟨hp,_,he,rfl⟩ := E.written h
    have eq : w = c ↔ p = c := by simpa [team] using (Bool.eq_iff_iff.mp he)
    by_cases h : w = c
    · rw [eq.mp h,h]
    exact same p ((List.mem_cons.mp hp).resolve_left (mt eq.mpr h))
      w ((List.mem_cons.mp hw').resolve_left h)
  refine ⟨w,hw',?_⟩
  intro p hp
  have he := E.before hp
  have hs : E.s p ≤ L.len := by omega
  have h := (E.invariant st hw' first hs).correct st hc hp
  rw [(E.tr p hp).verdict,h]
  have hw := E.before hw'
  have := first p hp
  exact stored (E.tr w hw').pub writes (by omega) he.2.2.2.le

theorem Field.agreement (st : Start L) (hl : l.Nodup) (hne : l ≠ [])
    (h : Field L l a b input out) :
    ∃ i ∈ l, ∀ p ∈ l, out p = input i := by
  induction l generalizing a b out with
  | nil => contradiction
  | cons c l ih =>
    obtain ⟨hc,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨v,m,hc',h',⟨E⟩⟩ := peel hc hl h
    have hs : ∀ i ∈ l, ∀ j ∈ l, v i = v j := by
      intro i hi j hj
      obtain ⟨_,_,hq⟩ := ih hl (List.ne_nil_of_mem hi) h'
      exact (hq i hi).trans (hq j hj).symm
    obtain ⟨w,hw,ha⟩ := E.agree st hc hs
    rcases List.mem_cons.mp hw with e | hw
    · subst w
      exact ⟨c,List.mem_cons_self,fun p hp => (ha p hp).trans hc'⟩
    · obtain ⟨i,hi,he⟩ := ih hl (List.ne_nil_of_mem hw) h'
      exact ⟨i,List.mem_cons_of_mem _ hi,fun p hp => (ha p hp).trans (he w hw)⟩

theorem finished [Fintype P] [Nonempty P] (hl : Full l) (input : P → Bool) (s : List P) :
    ∃ i, ∀ p d, (((contest l).start input).run s).pc p = .done d → d = input i := by
  let C := (contest l).start input
  have hb : C.Bound (steps l) := fun p => (run_cost p (input p) hl.1).short
  obtain ⟨m,hm⟩ := Config.finish (Config.bound_run hb s)
  rw [← Config.run_append] at hm
  choose out ho using hm
  let L := C.tape (s ++ m)
  have st : Start L := ⟨fun _ => rfl,fun _ _ => rfl⟩
  have h : Field L l (fun _ => 0) (fun _ => L.len) input out :=
    ⟨fun p _ => Config.did ho p,fun p _ _ ht _ _ _ => ⟨hl.2 p,Nat.zero_le _,ht.1⟩⟩
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  obtain ⟨i,_,hi⟩ := h.agreement st hl.1 (List.ne_nil_of_mem (hl.2 p₀))
  refine ⟨i,?_⟩
  intro p d hp
  have h' := ho p
  rw [Config.run_append,Config.retain hp] at h'
  exact (Tree.done.inj h').trans (hi p (hl.2 p))

theorem solves [Fintype P] [Nonempty P] (hl : Full l) : (contest l).Solves := by
  refine ⟨⟨steps l,fun u p => (run_cost p (u p) hl.1).short⟩,?_,?_,?_⟩
  · intro u p j
    exact ((run_cost p (u p) hl.1).shots j).mono (by unfold quota; split <;> decide)
  · intro u s p q d e hp hq
    obtain ⟨i,hi⟩ := finished hl u s
    exact (hi p d hp).trans (hi q e hq).symm
  · rintro u d ⟨s,p,hp⟩
    obtain ⟨i,hi⟩ := finished hl u s
    exact ⟨i,(hi p d hp).symm⟩

theorem mixed (P : Type) [Fintype P] [Nonempty P] : CanSolve P {gate,pair} := by
  let l := (Finset.univ : Finset P).toList
  have hl : Full l := ⟨Finset.nodup_toList _,by simp [l]⟩
  exact ⟨kit P,by intro i; change Id P at i; cases i with
      | inl => exact .inl rfl
      | inr => exact .inr rfl,
    contest l,solves hl,fun p u => (run_cost p u hl.1).plain⟩

end Bank

end TruthMines.Results.TwoShotSeparation
