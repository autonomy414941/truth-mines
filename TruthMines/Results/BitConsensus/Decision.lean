module

public import TruthMines.Results.BitConsensus.Validate

/-!
# Agreement and participation from certified decisions

A decision has a unanimous observation and its process makes
no more swaps. Validation gives an actual unanimous point after
the last swap of this process. Two such points cannot disagree,
and a bit that has never been proposed cannot reach unanimity.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

namespace Trace

def Chosen (E : Trace k) (i : Worker k) (v : Bool) (t : ℕ) :=
  (∃ z, E.Certified i z (fun _ => v) t) ∧ ∀ b, E.Quiet i t b

def Balanced (w : Word k) := ∀ v, (positions w v).card = k

theorem Law.real (h : E.Law) (hc : E.Chosen i v t) :
    ∃ a, a ≤ t ∧ E.All v ∅ a ∧ ∀ b, E.Quiet i a b := by
  obtain ⟨⟨z,s,u,origin,ut,seq⟩,stop⟩ := hc
  have writers : E.By (univ.erase i) s u :=
    fun l lo hi hw => mem_erase.mpr ⟨origin.quiet l lo (hi.trans_le ut) hw,mem_univ _⟩
  have obs : Series (E.Observed v ∅) (rounds k) s u :=
    seq.convert fun _ _ _ _ _ read x _ => read x
  obtain ⟨a,sa,au,all⟩ := h.validate v _ (by simp) writers obs
  refine ⟨a,au.trans ut,all,?_⟩
  intro b l lo hi hw
  rcases lt_or_ge l t with lt|le
  · exact origin.quiet l (sa.trans lo) lt hw
  exact stop b l le hi hw

theorem Law.no_opposite (h : E.Law) (hk : 0 < k) (H : E.All v B a)
    (limit : B.card + P.card ≤ k) (free : E.Free v P a b)
    (le : a ≤ b) (other : E.All z ∅ b) : v = z := by
  by_contra ne
  have bound := h.locked H limit free
  have read : E.Read (fun _ => z) b b :=
    fun x => ⟨b,le_rfl,le_rfl,other x (notMem_empty _)⟩
  have := h.seen H le le_rfl read (Ne.symm ne)
  simp [positions] at this
  omega

theorem Law.agreement (h : E.Law) (hk : 0 < k)
    (hc : E.Chosen i v t) (hd : E.Chosen j z u) : v = z := by
  obtain ⟨a,_,ha,hq⟩ := h.real hc
  obtain ⟨b,_,hb,hr⟩ := h.real hd
  rcases le_total a b with e|e
  · apply h.no_opposite hk ha (P := univ.erase i) (by simp) _ e hb
    exact fun l lo hi ho _ => .inl (mem_erase.mpr ⟨hq b l lo hi ho.1,mem_univ _⟩)
  symm
  apply h.no_opposite hk hb (P := univ.erase j) (by simp) _ e ha
  exact fun l lo hi ho _ => .inl (mem_erase.mpr ⟨hr a l lo hi ho.1,mem_univ _⟩)

theorem Law.participation (h : E.Law) (hk : 0 < k)
    (balanced : Balanced (E.mem 0)) (hc : E.Chosen i v t) :
    ∃ s < t, E.input (E.who s) = v := by
  obtain ⟨a,at',ha,_⟩ := h.real hc
  by_contra none
  have start : E.All (!v) (positions (E.mem 0) v) 0 :=
    fun x hx => Bool.eq_not_of_ne (fun e => hx (mem_positions.mpr e))
  have free : E.Free (!v) ∅ 0 a := by
    intro l _ hi _ _
    exact .inr ⟨rfl,Bool.eq_not_of_ne (fun e => none ⟨l,hi.trans_le at',e⟩)⟩
  have := h.no_opposite hk start (by simp [balanced v]) free (Nat.zero_le _) ha
  simp at this

end Trace

end TruthMines.Results.BitConsensus
