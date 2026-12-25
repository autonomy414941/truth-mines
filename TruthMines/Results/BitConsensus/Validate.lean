module

public import TruthMines.Results.BitConsensus.Pivot

/-!
# From observations to an actual configuration

The outer induction is on the number of potential writers. With
fewer writers we can certify the passes preceding a repeated flip.
This puts a bound on further opposing flips. Consequently, in a
long series some block fixes the highest still varying position.
An inner induction then descends through the remaining positions.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

namespace Trace

def Valid (E : Trace k) (v : Bool) (P : Finset (Worker k)) :=
  ∀ ⦃B : Finset (Bit k)⦄ ⦃a b⦄, B.card + P.card ≤ k → E.By P a b →
    Series (E.Observed v B) (rounds k) a b → ∃ t, a ≤ t ∧ t ≤ b ∧ E.All v B t

def Smaller (E : Trace k) (v : Bool) (P : Finset (Worker k)) :=
  ∀ Q : Finset (Worker k), Q.card < P.card → E.Valid v Q

theorem Law.few_late (h : E.Law) (ih : E.Smaller v P)
    (limit : B.card + P.card ≤ k) (writers : E.By P a b)
    (db : d ≤ b) (many : k < (E.flips x v a d).card)
    (high : ∀ y, x < y → y ∉ B → ∀ u, a ≤ u → u ≤ d → E.mem u y = v) :
    (E.flips x (!v) d b).card ≤ k := by
  obtain ⟨s,hs,t,ht,lt,eq⟩ :=
    h.twice (writers.sub le_rfl db) (x := x) (v := v) (by omega)
  obtain ⟨hw,_,hv⟩ := h.flip ht
  obtain ⟨at',td,_⟩ := mem_flips.mp ht
  have hp := writers t at' (td.trans_le db) hw
  have drop := card_erase_add_one hp
  have room : (insert x B).card + (P.erase (E.who t)).card ≤ k := by
    have := card_insert_le x B
    omega
  obtain ⟨c,r,ac,rt,hq,seq⟩ := h.passes hs ht lt eq high
  obtain ⟨u,cu,ur,all⟩ := ih (P.erase (E.who t)) (by omega) room
    (writers.without hq ac rt (td.le.trans db)) seq
  have ut := ur.trans rt
  have free := writers.free (s := u) (fun l hl => hq l (cu.trans hl)) (ac.trans cu) ut hw hv
  have bound := h.locked all room free
  have sub : E.flips x (!v) d b ⊆ E.against v u b := by
    intro l hl
    obtain ⟨dl,lb,_⟩ := mem_flips.mp hl
    obtain ⟨hw,_,hv⟩ := h.flip hl
    exact mem_against.mpr ⟨by omega,lb,hw,by simp [hv]⟩
  exact (card_le_card sub).trans (bound.trans (by omega))

theorem Law.descend (h : E.Law) (ih : E.Smaller v P)
    (limit : B.card + P.card ≤ k) (writers : E.By P a b)
    (dim : l ≤ 2*k) (frozen : ∀ y : Bit k, l ≤ y.val → E.Stable y a b)
    (seq : Series (E.Observed v B) ((4*(k+1))^l) a b) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ E.All v B t := by
  induction l generalizing a b with
  | zero =>
    obtain ⟨c,ac,_,obs⟩ := seq.one (by simp)
    refine ⟨a,le_rfl,seq.order,?_⟩
    intro y hy
    obtain ⟨u,cu,ub,eq⟩ := obs y hy
    exact (frozen y (Nat.zero_le _) u (ac.trans cu) ub).symm.trans eq
  | succ l lower =>
    let x : Bit k := ⟨l,dim⟩
    let m := (4*(k+1))^l
    by_cases found : ∃ c d, a ≤ c ∧ d ≤ b ∧
        Series (E.Observed v B) m c d ∧ E.Stable x c d
    · obtain ⟨c,d,ac,db,sub,hx⟩ := found
      have fixed : ∀ y : Bit k, l ≤ y.val → E.Stable y c d := by
        intro y hy
        rcases hy.eq_or_lt with eq|lt
        · exact (show y = x from Fin.ext eq.symm) ▸ hx
        exact (frozen y lt).sub ac db
      obtain ⟨t,ct,td,all⟩ := lower (writers.sub ac db) (by omega) fixed sub
      exact ⟨t,ac.trans ct,td.trans db,all⟩
    have varies : ∀ c d, a ≤ c → d ≤ b →
        Series (E.Observed v B) m c d → ¬ E.Stable x c d :=
      fun c d lo hi pass hx => found ⟨c,d,lo,hi,pass,hx⟩
    obtain ⟨r,ar,_,obs⟩ := seq.one (Nat.pow_pos (by omega))
    have len : (4*(k+1))^(l+1) = (m+m)*(k+1) + (m+m)*(k+1) := by
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.add_mul]
      change m * 4 * (k+1) = _
      rw [show m * 4 = m+m+(m+m) by omega,Nat.add_mul (m+m) (m+m),Nat.add_mul]
    rw [len] at seq
    obtain ⟨d,early,late⟩ := seq.split
    have up := many_flips v early (fun s t lo hi => varies s t lo (hi.trans late.order))
    have down := many_flips (!v) late (fun s t lo hi => varies s t (early.order.trans lo) hi)
    have bound := h.few_late ih limit writers late.order up (by
      intro y hy out u lo hi
      obtain ⟨s,rs,sb,eq⟩ := obs y out
      have fixed := frozen y hy
      exact (fixed u lo (hi.trans late.order)).trans ((fixed s (ar.trans rs) sb).symm.trans eq))
    omega

theorem Law.validate (h : E.Law) (v : Bool) (P : Finset (Worker k)) : E.Valid v P := by
  induction size : P.card using Nat.strong_induction_on generalizing P with
  | h n ih =>
    have small : E.Smaller v P := fun Q lt => ih Q.card (lt.trans_eq size) Q rfl
    intro B a b limit writers seq
    exact h.descend small limit writers le_rfl (fun y hy => (y.isLt.not_ge hy).elim) seq

end Trace

end TruthMines.Results.BitConsensus
