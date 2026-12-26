module

public import TruthMines.Results.CycleLibrary.Wave

/-!
# Distinct reservations and the record after the batch
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V D : Type} {S : Set ℕ} {x y : Run Reader S I R V D} {i : I} {p q : Reader}
  {A : Finset Reader} {H : Pt → Run Reader S I R V D → Prop} {s : Trials} {k w : Keys}
  {m : ℕ}

structure Bundle (A : Finset Reader) (x : Run Reader S I R V D) (i : I) where
  role : Reader → Reader
  vert : Reader → Tag
  next : Reader → Output → Words Reader S I R V D
  ready : ∀ p ∈ A, x.pc p = .ask (.use i (.job (.reserve (role p) (vert p)))) (next p)
  inj : Set.InjOn role ↑A

theorem Wave.bundle (h : Wave H x i s k) (hc : Contrast A H)
    (hp : ∀ p ∈ A, Poised x i p) : Nonempty (Bundle A x i) := by
  have act (p : Reader) : ∃ r t f, p ∈ A → x.pc p = .ask (.use i (.job (.reserve r t))) f := by
    by_cases ha : p ∈ A
    · obtain ⟨r,t,f,e⟩ := hp p ha; exact ⟨r,t,f,fun _ => e⟩
    · exact ⟨none,⟨0,0⟩,fun _ => x.pc p,fun h => (ha h).elim⟩
  choose r t f hf using act
  refine ⟨⟨r,t,f,hf,?_⟩⟩
  intro p hpa q hqa he
  by_contra ne
  obtain ⟨l,v,hv⟩ := hc.apart
  let y (a : Pt) := change x p (f p (0,offer ⟨a,k⟩ (r p)))
  have hh (a) : H a (put (change (y a) q (f q (0,false,∅))) i .dead) := by
    have := hc.step _ _ (hc.step _ _ (h.has a k (agrees _ _)) p hpa) q hqa
    have eq : (y a).pc q = .ask (.use i (.job (.reserve (r q) (t q)))) (f q) := by
      simp only [y,change,Function.update]; simp [Ne.symm ne,hf q hqa]
    rw [live,put_moved (hf p hpa)] at this
    have no : ¬ Reserved ∅ (r p) := by simp [Reserved]
    simp only [act,ite_eq_right no] at this
    rw [put_moved eq] at this
    simp only [act,has_insert,he,true_or,ite_true] at this
    exact this
  refine hv _ _ (hh l) (hh v) rfl p q ?_
  intro j hj hk
  simp [y,change,Function.update,hj,hk]

namespace Bundle
variable (B : Bundle A x i)
def record (U : Set Reader) : Book := (fun j => (B.role j,B.vert j)) '' U

theorem reserved (U : Set Reader) (r : Reader) : Reserved (B.record U) r ↔ r ∈ B.role '' U := by
  constructor
  · rintro ⟨t,j,hj,e⟩; exact ⟨j,hj,congrArg Prod.fst e⟩
  · rintro ⟨j,hj,rfl⟩; exact ⟨_,j,hj,rfl⟩

def issue (a : Name) (U : Set Reader) : Run Reader S I R V D :=
  {x with pc := fun p => if p ∈ U then B.next p (0,offer a (B.role p)) else x.pc p}

def placed (a : Name) (s : Trials) (U : Set Reader) :=
  live (B.issue a U) i a (B.record U) s

theorem begin (a : Name) (s : Trials) : B.placed a s ∅ = live x i a ∅ s := by
  simp [placed,issue,record]

theorem add (a : Name) (s : Trials) {U : Set Reader} (h : U ⊆ ↑A) (hp : p ∈ A) (hn : p ∉ U) :
    (B.placed a s U).move p = B.placed a s (insert p U) := by
  have he : (B.issue a U).pc p =
      .ask (.use i (.job (.reserve (B.role p) (B.vert p)))) (B.next p) := by
    simp [issue,hn,B.ready p hp]
  have no : ¬ Reserved (B.record U) (B.role p) := by
    rw [B.reserved]
    rintro ⟨q,hq,eq⟩
    exact hn ((B.inj (h hq) hp eq) ▸ hq)
  rw [placed,live,put_moved he]
  simp only [act,ite_eq_right no]
  simp only [placed,live,record,Set.image_insert_eq]
  congr 1
  simp only [issue,change,Config.mk.injEq,true_and]
  funext j
  by_cases hj : j = p
  · subst j; simp
  · simp [Function.update,hj]

theorem deliver (hc : Contrast A H) {l : Pt} {a : Name} (ha : H l (live x i a ∅ s)) :
    H l (B.placed a s ↑A) := by
  suffices ∀ U : Finset Reader, U ⊆ A → H l (B.placed a s ↑U) from this A Subset.rfl
  intro U
  induction U using Finset.induction_on with
  | empty => simpa [B.begin] using ha
  | @insert p U hp ih =>
    intro h
    have sub := (subset_insert ..).trans h
    have hm := h (mem_insert_self p U)
    rw [coe_insert,←B.add a s (coe_subset.mpr sub) hm hp]
    exact hc.step _ _ (ih sub) _ hm

theorem misses : (missing (B.record ↑A)).card + A.card = Fintype.card Reader := by
  have eq : missing (B.record ↑A) = (A.image B.role)ᶜ := by
    ext p; simp [missing,B.reserved,←coe_image]
  rw [eq,card_compl,card_image_of_injOn B.inj,Nat.sub_add_cancel (card_le_univ A)]

end Bundle

end TruthMines.Results.CycleLibrary
