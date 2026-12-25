module

public import TruthMines.Results.BitConsensus.Changes
public import TruthMines.Results.BitConsensus.Lock

/-!
# Reducing the number of competing writers

Consider a bit x with all higher required bits fixed at v. A
second flip to v by one process has a complete series of passes in
the interval. Every lower bit was read as v in those passes, by
the first-disagreement rule. We can therefore remove this process
from the writer set, at the cost of excepting x from the observations.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

namespace Trace

theorem Law.twice (h : E.Law) (writers : E.By P a b)
    (many : P.card < (E.flips x v a b).card) :
    ∃ s ∈ E.flips x v a b, ∃ t ∈ E.flips x v a b, s < t ∧ E.who s = E.who t := by
  have maps : Set.MapsTo E.who (E.flips x v a b) P := by
    intro t ht
    obtain ⟨lo,hi,_⟩ := mem_flips.mp ht
    exact writers t lo hi (h.flip ht).1
  obtain ⟨s,hs,t,ht,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to many maps
  rcases ne.lt_or_gt with lt|lt
  · exact ⟨s,hs,t,ht,lt,eq⟩
  exact ⟨t,ht,s,hs,lt,eq.symm⟩

theorem Law.passes (h : E.Law) (hs : s ∈ E.flips x v a b)
    (ht : t ∈ E.flips x v a b) (lt : s < t) (eq : E.who s = E.who t)
    (high : ∀ y, x < y → y ∉ B → ∀ u, a ≤ u → u ≤ b → E.mem u y = v) :
    ∃ c d, a ≤ c ∧ d ≤ t ∧ E.Quiet (E.who t) c t ∧
      Series (E.Observed v (insert x B)) (rounds k) c d := by
  obtain ⟨hw,hl,hv⟩ := h.flip ht
  obtain ⟨_,w,⟨c,d,origin,dt,seq⟩,_,_,early⟩ := h.evidence t hw
  have ac : a ≤ c := by
    have sc : s < c := by_contra fun e =>
      origin.quiet s (le_of_not_gt e) lt (h.flip hs).1 eq
    exact ((mem_flips.mp hs).1.trans sc.le)
  refine ⟨c,d,ac,dt,origin.quiet,seq.convert ?_⟩
  intro l r lo le hi read y hy
  have ne : y ≠ x := fun e => hy (mem_insert.mpr (.inl e))
  rcases ne.lt_or_gt with lt|lt
  · obtain ⟨u,hu,ur,eq⟩ := read y
    exact ⟨u,hu,ur,eq.trans ((early _ (hl.symm ▸ lt)).trans hv)⟩
  have out : y ∉ B := fun he => hy (mem_insert_of_mem he)
  exact ⟨l,le_rfl,le,high y lt out l (ac.trans lo)
    (le.trans (hi.trans (dt.trans (mem_flips.mp ht).2.1.le)))⟩

theorem By.without (writers : E.By P a b) (hq : E.Quiet i s t) (lo : a ≤ s)
    (hi : u ≤ t) (hi' : t ≤ b) : E.By (P.erase i) s u :=
  fun l hl he hw => mem_erase.mpr ⟨hq l hl (he.trans_le hi) hw,
    writers l (lo.trans hl) (he.trans_le (hi.trans hi')) hw⟩

/-- From time s through its flip at t the selected process cannot
oppose v. Afterwards its first swap since s is already spent. -/
theorem By.free (writers : E.By P a b) (hq : E.Quiet (E.who t) s t)
    (lo : a ≤ s) (st : s ≤ t) (hw : E.writes t = true) (hv : E.value t = v) :
    E.Free v (P.erase (E.who t)) s b := by
  intro l sl lb opp quiet
  refine .inl (mem_erase.mpr ⟨?_,writers l (lo.trans sl) lb opp.1⟩)
  rcases lt_trichotomy l t with e|e|e
  · exact hq l sl e opp.1
  · exact (opp.2 (e ▸ hv)).elim
  exact (quiet t st e hw).symm

end Trace

end TruthMines.Results.BitConsensus
