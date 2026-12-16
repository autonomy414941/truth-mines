module

public import TruthMines.SwapWait.Model

/-!
# Uncertainty moves from the overwritten slot into its recipient

A definite step on a fixed process preserves the bound on the number
of varying positions. Allowing both execution and omission costs at
most two varying positions, paid for by the new interval dimension.
-/

@[expose] public section

namespace TruthMines.SwapWait

open Finset Function
open SetAgreement (Box Chain unitTerm boundary)
open SetAgreement.Space (Ch On pt bind twice cancel cancel_left cancel_right
  pt_bind add_bind zero_bind sum_bind sum_eval bind_bind)

variable {X Y Z : Type}

variable {P A S D W : Type} [Fintype P] [DecidableEq P] [DecidableEq A]
  {k : ℕ}

variable {M : Protocol P A S D W} {i j : P} {U T : View P A S D W}
  {F : Frame X (History P A S D W)} {x : X}

omit [Fintype P] in
theorem Sparse.transfer {b : ℕ} (h : Sparse U b) (go : Go M i U) :
    Sparse (M.step i '' U) b ∧ Sparse (U ∪ M.step i '' U) (b+2) := by
  obtain ⟨I,J,size,priv,bank⟩ := h
  obtain ⟨s,hs⟩ := go.1
  have off (j : P) (hj : j ∉ I) (ne : j ≠ i) :
      Fixed (U ∪ M.step i '' U) j := by
    obtain ⟨z,hz⟩ := priv j hj
    refine ⟨z,?_⟩
    rintro y (hy|⟨x,hx,rfl⟩)
    · exact hz _ hy
    rw [M.other i j _ ne,hz _ hx]
  have pc (j : P) (hj : j ∉ insert i I) : Fixed (U ∪ M.step i '' U) j := by
    rw [mem_insert,not_or] at hj
    exact off j hj.2 hj.1
  have cases' (x : History P A S D W) (hx : x ∈ U) :
      M.step i x = match M.op i s with
        | .done _ => x
        | .silent t => ⟨x.input,x.mem,update x.pc i t,x.time+1⟩
        | .swap a w f => ⟨x.input,update x.mem a w,update x.pc i (f (x.mem a)),x.time+1⟩ := by
    rw [Protocol.step,hs x hx]
    cases M.op i s <;> rfl
  have inc := card_insert_le i I
  have same (a : A) (ha : a ∉ J) (e : ∀ x ∈ U, (M.step i x).mem a = x.mem a) :
      ∀ x ∈ U ∪ M.step i '' U, ∀ y ∈ U ∪ M.step i '' U, x.mem a = y.mem a := by
    rintro x (hx|⟨x,hx,rfl⟩) y (hy|⟨y,hy,rfl⟩) <;>
      simp only [e _ hx,e _ hy,bank a ha _ hx _ hy]
  have cost (J' : Finset A) (sz : I.card + J'.card ≤ b)
      (here : Fixed (M.step i '' U) i)
      (rest : ∀ a ∉ J', ∀ x ∈ M.step i '' U, ∀ y ∈ M.step i '' U, x.mem a = y.mem a) :
      Sparse (M.step i '' U) b := by
    refine ⟨I,J',sz,?_,rest⟩
    intro j hj
    by_cases ne : j = i
    · exact ne.symm ▸ here
    obtain ⟨z,hz⟩ := off j hj ne
    exact ⟨z,fun x hx => hz x (.inr hx)⟩
  have passive (e : ∀ x ∈ U, (M.step i x).mem = x.mem)
      (here : Fixed (M.step i '' U) i) :
      Sparse (M.step i '' U) b ∧ Sparse (U ∪ M.step i '' U) (b+2) := by
    have clean a ha := same a ha fun x hx => congrFun (e _ hx) a
    exact ⟨cost J size here (fun a ha x hx y hy => clean a ha x (.inr hx) y (.inr hy)),
      insert i I,J,by omega,pc,clean⟩
  cases eq : M.op i s with
  | done =>
    have e (x) (hx : x ∈ U) : M.step i x = x := by rw [cases' x hx,eq]
    refine passive (fun x hx => by rw [e x hx]) ⟨s,?_⟩
    rintro _ ⟨x,hx,rfl⟩; rw [e x hx,hs x hx]
  | silent t =>
    refine passive (fun x hx => by rw [cases' x hx,eq]) ⟨t,?_⟩
    rintro _ ⟨x,hx,rfl⟩; simp [cases' x hx,eq]
  | swap a w f =>
    have clean (q) (hq : q ∉ J) (ne : q ≠ a) :=
      same q hq (fun x hx => by simp [cases' x hx,eq,ne])
    have rest (q : A) (hq : q ∉ J.erase a) :
        ∀ x ∈ M.step i '' U, ∀ y ∈ M.step i '' U, x.mem q = y.mem q := by
      by_cases ne : q = a
      · subst q
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; simp [cases' x hx,cases' y hy,eq]
      exact fun x hx y hy => clean q (fun h => hq (mem_erase.mpr ⟨ne,h⟩)) ne x
        (.inr hx) y (.inr hy)
    refine ⟨?_,insert i I,insert a J,by have := card_insert_le a J; omega,pc,?_⟩
    · by_cases ej : a ∈ J
      · refine ⟨insert i I,J.erase a,by have := card_erase_add_one ej; omega,?_,rest⟩
        intro j hj
        obtain ⟨z,hz⟩ := pc j hj
        exact ⟨z,fun x hx => hz _ (.inr hx)⟩
      refine cost (J.erase a) (by rwa [erase_eq_of_notMem ej]) ?_ rest
      by_cases hu : U.Nonempty
      · obtain ⟨x,hx⟩ := hu
        refine ⟨f (x.mem a),?_⟩
        rintro _ ⟨y,hy,rfl⟩
        simp [cases' y hy,eq,bank a ej _ hy _ hx]
      exact ⟨s,by rintro _ ⟨x,hx,rfl⟩; exact (hu ⟨x,hx⟩).elim⟩
    intro q hq
    rw [mem_insert,not_or] at hq
    exact clean q hq.2 hq.1

def extend (F : Frame X (History P A S D W)) (M : Protocol P A S D W) (i : P) :=
  F.lift (M.step i) (Go M i) (stable M i)

omit [Fintype P] in
theorem Sound.extend (h : Sound F M) (i : P) : Sound (SwapWait.extend F M i) M := by
  intro z hz
  cases z with
  | low x => exact h x hz
  | high x =>
    obtain ⟨ne,reach,b⟩ := h x hz.1
    exact ⟨ne.image _,by rintro _ ⟨a,ha,rfl⟩; exact .step i (reach _ ha),
      (b.transfer hz.2).1⟩
  | bridge x =>
    obtain ⟨ne,reach,b⟩ := h x hz.1
    refine ⟨ne.mono Set.subset_union_left,?_,?_⟩
    · rintro a (ha|⟨b,hb,rfl⟩)
      · exact reach _ ha
      exact .step i (reach _ hb)
    change Sparse _ (2 * (F.dim x + 1))
    rw [Nat.mul_add,Nat.mul_one]
    exact (b.transfer hz.2).2

end TruthMines.SwapWait
