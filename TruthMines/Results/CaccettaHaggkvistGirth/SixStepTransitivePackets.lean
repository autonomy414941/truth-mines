module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepCompression
public import Mathlib.Data.Fintype.Sigma
public import TruthMines.Results.CaccettaHaggkvistGirth.IndependenceThreeOverlap

/-!
# Passing from integer weights to ordinary digraphs

Replace each vertex of positive weight by a totally ordered packet. Short cycles
project to short cycles, independent sets meet each packet at most once, and the
full mass of every outgoing original row is present as distinct out-neighbors.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*}

/-- Copies of v in its transitive packet. -/
abbrev Packet (w : V → ℕ) := (v : V) × Fin (w v)

/-- Interpacket arcs are complete; within a packet only strictly increasing arcs occur. -/
def packetGraph (D : Digraph V) (w : V → ℕ) : Digraph (Packet w) where
  Adj p q := D.Adj p.1 q.1 ∨ (p.1=q.1 ∧ p.2.val<q.2.val)
  loopless p := by simp [D.loopless]

private theorem packet_eq {w : V → ℕ} (p q : Packet w)
    (h : p.1=q.1) (hh : p.2.val=q.2.val) : p=q := by
  obtain ⟨v,i⟩ := p
  obtain ⟨v',j⟩ := q
  dsimp at h hh
  subst v'
  exact congrArg (Sigma.mk v) (Fin.ext hh)

/-- Project a walk by erasing all within-packet steps. A nonempty walk erased
entirely must strictly ascend in its packet, hence cannot be closed. -/
theorem contract_packet_walk {D : Digraph V} {w : V → ℕ} {p q : Packet w} {l : List (Packet w)}
    (h : (packetGraph D w).IsWalk p q l) :
    ∃ z : List V, D.IsWalk p.1 q.1 z ∧ z.length≤l.length ∧
      (z=[] → p.1=q.1 ∧ (l≠[] → p.2.val<q.2.val)) := by
  induction l generalizing p with
  | nil =>
    have hp : p=q := h
    subst p
    exact ⟨[],rfl,by simp,by simp⟩
  | cons r l ih =>
    obtain ⟨he,hr⟩ := h
    obtain ⟨s,hs,hslen,hzero⟩ := ih hr
    rcases he with he|⟨hpr,hlt⟩
    · exact ⟨r.1::s,⟨he,hs⟩,by simp; omega,by simp⟩
    · refine ⟨s,(hpr ▸ hs : _),by simp; omega,?_⟩
      intro hz
      obtain ⟨hrq,hh⟩ := hzero hz
      refine ⟨hpr.trans hrq,fun _ => ?_⟩
      by_cases hnil : l=[]
      · subst l
        have heq : r=q := hr
        exact hlt.trans_le (le_of_eq (congrArg (fun s : Packet w => s.2.val) heq))
      · exact hlt.trans (hh hnil)

/-- Transitive packets cannot introduce a new cycle at any girth threshold. -/
theorem hasCycleAtMost_of_packetGraph {D : Digraph V} {w : V → ℕ} {k : ℕ}
    (h : (packetGraph D w).HasCycleAtMost k) : D.HasCycleAtMost k := by
  obtain ⟨c,hc,hck⟩ := h
  cases c with
  | nil => exact hc.elim
  | cons p l =>
    obtain ⟨_,hw⟩ := hc
    obtain ⟨s,hs,hle,hzero⟩ := contract_packet_walk hw
    have hn : s≠[] := fun hz => (Nat.lt_irrefl _) ((hzero hz).2 (by simp))
    obtain ⟨C,hC,hCle⟩ := D.exists_isCycle_le_of_closedWalk rfl hn hs
    exact ⟨C,hC,hCle.trans (hle.trans (by simpa using hck))⟩

/-- Projection preserves cardinality on independent sets; the image is independent. -/
theorem independent_packet_image [DecidableEq V] {D : Digraph V} {w : V → ℕ}
    (T : Finset (Packet w)) (ht : ∀ p ∈ T, ∀ q ∈ T, ¬ (packetGraph D w).Adj p q) :
    (T.image Sigma.fst).card=T.card ∧
      ∀ a ∈ T.image Sigma.fst, ∀ z ∈ T.image Sigma.fst, ¬ D.Adj a z := by
  classical
  constructor
  · apply Finset.card_image_iff.mpr
    intro p hp q hq hpq
    apply packet_eq p q hpq
    by_contra he
    rcases lt_or_gt_of_ne he with hlt|hgt
    · exact ht p hp q hq (Or.inr ⟨hpq,hlt⟩)
    · exact ht q hq p hp (Or.inr ⟨hpq.symm,hgt⟩)
  · intro a ha z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact fun he => ht p hp q hq (Or.inl he)

instance packetAdjDec [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] (w : V → ℕ) :
    DecidableRel (packetGraph D w).Adj := fun p q => inferInstanceAs
      (Decidable (D.Adj p.1 q.1 ∨ (p.1=q.1 ∧ p.2.val<q.2.val)))

theorem packet_order [Fintype V] (w : V → ℕ) :
    Fintype.card (Packet w) = ∑ v : V, w v := by simp [Packet,Fintype.card_sigma]

theorem packet_nonempty (w : V → ℕ) [Nonempty V] (h : ∀ v, 0<w v) :
    Nonempty (Packet w) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨⟨v,⟨0,h v⟩⟩⟩

/-- A packet vertex sees at least the mass of its old row; internal transitive edges
can only increase its degree. -/
theorem packet_min_degree [Fintype V] [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    (w : V → ℕ) {d : ℕ} (hrow : ∀ v, d ≤ ∑ z ∈ D.outNeighbors v, w z) :
    (packetGraph D w).HasMinOutDegree d := by
  classical
  intro p
  let S := (D.outNeighbors p.1).sigma (fun v => (Finset.univ : Finset (Fin (w v))))
  have hS : S ⊆ (packetGraph D w).outNeighbors p := by
    intro q hq
    exact Digraph.mem_outNeighbors.mpr (Or.inl (Digraph.mem_outNeighbors.mp (Finset.mem_sigma.mp hq).1))
  have hcard : S.card = ∑ z ∈ D.outNeighbors p.1, w z := by simp [S,Finset.card_sigma]
  have hle := Finset.card_le_card hS
  rw [hcard] at hle
  exact (hrow _).trans hle

/-- Combining suppression and packet expansion produces an ordinary four-step
counterexample on the smaller independence class. This is the exact bridge in
the heptagon argument; no assumption about the original root is hidden in the graph. -/
theorem AtomicNeck.ordinary_four_step_counterexample [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {x u b : V} (N : AtomicNeck D x u b)
    (hg : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour) (w : V → ℕ)
    (hw : ∀ v, 0<w v) {d : ℕ} (hrow : ∀ v, ∑ z ∈ D.outNeighbors v, w z = d)
    (hu : w u=d) (hb : w b=d) (htot : ∑ z : V, w z ≤ 6*d) :
    let w' : AtomicNeck.Kept u b → ℕ := fun q => w q.val
    let G := packetGraph (N.suppress hg) w'
    Nonempty (Packet w') ∧ ¬ G.HasCycleAtMost 4 ∧
      (∀ T : Finset (Packet w'), (∀ a ∈ T, ∀ z ∈ T, ¬ G.Adj a z) → T.card≤3) ∧
      G.HasMinOutDegree d ∧ Fintype.card (Packet w') ≤ 4*d := by
  dsimp only
  let _ : Nonempty (AtomicNeck.Kept u b) := ⟨N.root⟩
  refine ⟨packet_nonempty _ (fun q => hw q.val),
    fun h => N.no_four hg (hasCycleAtMost_of_packetGraph h),?_,?_,?_⟩
  · intro T ht
    obtain ⟨hcard,hi⟩ := independent_packet_image T ht
    have bound := N.independence_three hg h4 (T.image Sigma.fst) hi
    rwa [hcard] at bound
  · exact packet_min_degree _ (fun p => (N.common_row_mass hg w hrow p).ge)
  · rw [packet_order]
    exact N.reduced_total w hu hb htot

private theorem noFour_of_independence_three {W : Type*} [DecidableEq W] {G : Digraph W}
    (hind : ∀ T : Finset W, (∀ p ∈ T, ∀ q ∈ T, ¬ G.Adj p q) → T.card≤3) :
    G.noIndependentFour := by
  classical
  intro a b c z hab hac haz hbc hbz hcz
  have h := hind ({a,b,c,z} : Finset W) (by
    intro p hp q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
    rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;>
      first | exact G.loopless _ | exact hab.2.1 | exact hab.2.2
            | exact hac.2.1 | exact hac.2.2 | exact haz.2.1 | exact haz.2.2
            | exact hbc.2.1 | exact hbc.2.2 | exact hbz.2.1 | exact hbz.2.2
            | exact hcz.2.1 | exact hcz.2.2)
  simp [hab.1,hac.1,haz.1,hbc.1,hbz.1,hcz.1] at h

/-- The heptagon contradiction all the way to the merged unrooted four-step
theorem. The remaining geometric task is producing these three full rows,
not supplying a conjectural bound for the compressed graph. -/
theorem no_three_consecutive_full_rows {W : Type} [Fintype W] [DecidableEq W]
    {G : Digraph W} [DecidableRel G.Adj] {x u b : W}
    (hg : ¬ G.HasCycleAtMost 6) (h4 : G.independenceAtMostFour) (w : W → ℕ)
    (hw : ∀ v, 0<w v) {d : ℕ} (hd : 0<d)
    (row : ∀ v, ∑ z ∈ G.outNeighbors v, w z = d) (htot : ∑ z : W, w z ≤ 6*d)
    (unique : Function.Injective G.outNeighbors) (xu : G.Adj x u) (ub : G.Adj u b) (xb : x≠b)
    (nextU : ∀ p, G.Adj x p → G.outNeighbors u ⊆ G.outNeighbors p)
    (nextB : ∀ p, G.Adj u p → G.outNeighbors b ⊆ G.outNeighbors p) : False := by
  obtain ⟨N,wu,wb⟩ := AtomicNeck.from_consecutive_full_rows w hw row unique xu ub xb nextU nextB
  obtain ⟨hne,hshort,hind,hdeg,hcard⟩ := N.ordinary_four_step_counterexample hg h4 w hw row wu wb htot
  let _ : Nonempty (Packet (fun q : AtomicNeck.Kept u b => w q.val)) := hne
  have lower := Digraph.fourStepIndependenceThree_verified (packetGraph (N.suppress hg) (fun q => w q.val))
    d hd hshort (noFour_of_independence_three hind) hdeg
  exact (not_lt_of_ge hcard) lower

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
