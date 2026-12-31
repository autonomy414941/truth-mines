module

public import TruthMines.Results.Interference.Rank

/-!
# Removing one piece by filling the pending cycle

At fixed rank and fixed completed log the only differential is deletion
of a pending event. A filling in that simplicial complex suffices.
All other faces of the lifted filling enter lower ranks.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch On pt bind cancel_left pt_bind zero_bind bind_bind)

open TruthMines.Core.Distributed.ExecutionCells (Box)

variable {P D S U V : Type} [Fintype P] [DecidableEq P] [DecidableEq U] [Nonempty D]
  {M : Protocol P D S U V} {R : Plan M}
  {l w : Log P D (P × U)} {c f : Cell P D (P × U)} {s a b : Finset (P × U)}
  {d : D} {B : Box P D} {e : P × U} {i : P}

variable [DecidableEq D]

open TruthMines.Core.Distributed.ExecutionCells.Space (Move)
open Batch

variable {N k n : ℕ}

namespace Cell

omit [Nonempty D] in
private theorem separate {Q : Cell P D (P × U) → Prop} {z : Ch (Cell P D (P × U))}
    (h : On Q z) (R : Plan M) :
    bind z (bd R.prior) = bind z (lower R) + bind z same := by
  rw [← h.distrib]
  exact h.cong (fun c _ => decompose R c)

omit [Fintype P] [Nonempty D] [DecidableEq D] in
private theorem pending_cycle {Q : Cell P D (P × U) → Prop} {z : Ch (Cell P D (P × U))}
    (h : On Q z) (he : bind z same = 0) : bind (bind z (pt ∘ pending)) del = 0 := by
  have g : bind (bind z same) (pt ∘ pending) = bind (bind z (pt ∘ pending)) del := by
    rw [bind_bind,bind_bind]
    apply h.cong
    intro x _
    simp only [same,bind_bind,includeAt,comp_apply,pt_bind,TruthMines.Core.Distributed.ExecutionCells.Space.bind_pt]
  rw [← g,he,zero_bind]

omit [Fintype P] [Nonempty D] [DecidableEq D] in
private theorem recover {z : Ch (Cell P D (P × U))} {v : Ch (Finset (P × U))}
    (h : On (fun x => x.past = l) z) (he : bind v del = bind z (pt ∘ pending)) :
    bind (bind v (includeAt l)) same = z := by
  have a : bind (bind v (includeAt l)) same = bind (bind v del) (includeAt l) := rfl
  rw [a,he,bind_bind]
  apply h.cong (G := pt)
  rintro ⟨x,s⟩ hx
  change x = l at hx
  subst x
  rfl

private theorem piece (cap : ∀ x, M.Reach x → x.time ≤ N)
    (h : c.Level M R B k) (fill : Fills (c.past.Allowed M R) c.pending.card) :
    Move (bd R.prior)
      (fun x => x.Level M R B k ∧ ¬x.Terminal M R ∧
        rank N k x = rank N k c ∧ x.past = c.past)
      (Level M R B (k+1)) (fun y => y.Terminal M R ∨ rank N k y < rank N k c) := by
  intro z hz hb
  have gone : bind z same = 0 := by
    rw [separate hz] at hb
    have low : On (fun y => y.Terminal M R ∨ rank N k y < rank N k c)
        (bind z (lower R)) := by
      apply hz.subst
      intro x hx
      apply (lower_on cap hx.1.1 (k := k) (by rw [hx.1.2]; omega)).mono
      exact fun _ hh => .inr (hh.trans_eq hx.2.2.1)
    have mid : On (fun y => ¬ y.Terminal M R ∧ rank N k y = rank N k c)
        (bind z same) := by
      apply hz.subst
      intro x hx
      apply (same_on x).mono
      intro y eq
      refine ⟨?_,(rank_eq eq).trans hx.2.2.1⟩
      unfold Terminal
      rw [eq]
      exact hx.2.1
    exact (mid.both (low.elim hb)).eq_zero fun _ hy =>
      (hy.1.2.not_lt (hy.2.resolve_left hy.1.1))
  have simpOn : On (Layer (c.past.Allowed M R) c.pending.card)
      (bind z (pt ∘ pending)) := by
    apply hz.subst
    intro x hx
    refine .atom ⟨?_,?_⟩
    · rw [← hx.2.2.2]; exact hx.1.1.allowed
    have e := hx.1.2.trans h.2.symm
    rw [dim,dim,hx.2.2.2] at e
    exact Nat.add_left_cancel e
  obtain ⟨v,hv,he⟩ := fill _ simpOn (pending_cycle hz gone)
  let w := bind v (includeAt c.past)
  have hw : On (Level M R B (k+1)) w := by
    apply hv.subst
    intro s hs
    refine .atom ⟨⟨h.1.legal,h.1.sub,hs.1⟩,?_⟩
    change c.past.dim + s.card = k+1
    rw [hs.2,← add_assoc,← h.2]
    rfl
  have eq : bind w same = z := recover (hz.mono fun _ hx => hx.2.2.2) he
  refine ⟨w,hw,?_⟩
  rw [separate hw,eq,add_comm (bind w _),cancel_left]
  apply ((hw.both (hv.subst (F := includeAt c.past) (R := fun x => x.past = c.past)
    (fun _ _ => .atom rfl)))).subst
  intro x hx
  exact (lower_on cap hx.1.1 (k := k) hx.1.2.le).mono
    fun _ hy => .inr (hy.trans_eq (rank_eq hx.2))

theorem move (bound : M.Bounded) (B : Box P D)
    (fill : ∀ c, Level M R B k c → ¬ c.Terminal M R →
      Fills (c.past.Allowed M R) c.pending.card) :
    Move (bd R.prior) (Level M R B k) (Level M R B (k+1)) (Terminal M R) := by
  obtain ⟨N,cap⟩ := bound
  apply Move.pieces (rank N k) (fun _ h => h.faces) (fun _ _ => square R.prior _)
  · intro x hx
    apply (Cell.faces R.prior x).mono
    intro y hy
    by_cases h : x.Terminal M R
    · exact .inl (hx.1.terminal hy h)
    refine .inr ⟨h,?_⟩
    rcases face_rank cap hx.1 (k := k) (by rw [hx.2]; omega) hy with g | g
    · exact g.le
    exact (rank_eq g).ge
  intro c hc hn
  refine ⟨fun x => x.past = c.past,rfl,?_,piece cap hc (fill c hc hn)⟩
  intro x hx
  apply (Cell.faces R.prior x).mono
  intro y hy he _ _
  have g := (face_rank cap hx.1 (k := k) (by rw [hx.2]; omega) hy).resolve_left he.not_lt
  simp only [g]

end Cell

end TruthMines.Results.Interference
