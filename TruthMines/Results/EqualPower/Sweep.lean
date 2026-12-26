module

public import TruthMines.Results.EqualPower.Background

/-!
# Stopping an actor at its next relevant enrollment
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

namespace Joint

variable {I K V : Type}

variable {x y : C I K V} {p q : Bool} {i : I} {s t : Dor} {n : ℕ}
  {a b : Ticket} {f g : Letter → Code I K V}

variable {v skip : Bool}

theorem awake (h : Opp x i s t) (p : Bool) : ∃ c f, x.pc p = .ask c f := by
  obtain ⟨v,l,r⟩ := h
  cases e : x.pc p with
  | ask => exact ⟨_,_,rfl⟩
  | done b =>
    have h₁ := l b ⟨[],p,e⟩
    have h₂ := r b ⟨[],p,e⟩
    have := h₁.symm.trans h₂
    cases v <;> contradiction

theorem sweep (e : p ≠ q) (h : Opp x i s t) (hf : Fuel x n)
    (hs : Pale skip s) (ht : Pale skip t) :
    ∃ (y : C I K V) (m : ℕ), m ≤ n ∧ Fuel y m ∧ Opp y i s t ∧
      y.pc q = x.pc q ∧ Target y i p skip ∧
      ∀ z r d, Pale skip r → Fixed (setD (setPC x q z) i r) d →
        Fixed (setD (setPC y q z) i r) d := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases next : Target x i p skip
    · exact ⟨x,n,le_rfl,hf,h,rfl,next,fun _ _ _ _ => id⟩
    obtain ⟨c,k,hp⟩ := awake h p
    obtain ⟨y,hy,hr⟩ := advance next ⟨c,k,hp⟩
    have hb : Fuel (setD x i .dead) n := hf
    obtain ⟨m,hm,hf'⟩ := hb.step (p := p) (c := c) (f := k) hp
    rw [← hy] at hf'
    obtain ⟨d,l,r⟩ := h
    have h' : Opp y i s t :=
      ⟨d,by rw [← hr _ hs]; exact l.next p,by rw [← hr _ ht]; exact r.next p⟩
    obtain ⟨w,j,hj,hg,ho,eq,hw,hh⟩ := ih m hm h' hf'
    have hq : y.pc q = x.pc q := by rw [hy,Config.other e.symm]; rfl
    refine ⟨w,j,hj.trans hm.le,hg,ho,eq.trans hq,hw,?_⟩
    intro z b v hb hv
    apply hh z b v hb
    have he : (setD (setPC x q z) i b).move p = setD (setPC y q z) i b := by
      change (setPC (setD x i b) q z).move p = setPC (setD y i b) q z
      rw [pc_move _ e,hr b hb]
    rw [← he]
    exact hv.next p

theorem two_steps (e : p ≠ q) (h : Opp x i s t) (hf : Fuel x n)
    (hp : x.pc p = .ask (put i a) f) (hq : x.pc q = .ask (put i b) g) :
    (s.add a).add b ≠ (t.add a).add b := by
  obtain ⟨k,_,hk⟩ := go_fuel hf hp
  have he := (go_other (x := x) (f := f) e.symm).trans hq
  obtain ⟨j,_,hj⟩ := go_fuel hk he
  exact ((h.step hp).step he).ne hj.bound

end Joint

end TruthMines.Results.EqualPower
