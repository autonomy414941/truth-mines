module

public import TruthMines.Results.RuskaiAudenaert.Drop

/-!
# Simultaneous rank reduction for both halves

Descend through the rank-sum sublevels down to rank plus input dimension.
At the final connected sublevel a closed cover and the complement involution
give a split satisfying both individual rank bounds.
-/
@[expose] public noncomputable section

namespace TruthMines.Results.RuskaiAudenaert

open Matrix Set Module
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder


variable {m n j : ℕ} {P X Y Z : Choi m n}

private theorem inherits (hx : X ∈ level P j) (hy : Y ∈ splits P) (hz : Z ∈ splits P)
    (seg : X ∈ openSegment ℝ Y Z) : segment ℝ Y Z ⊆ level P j := by
  intro U hu
  obtain ⟨ha, hb⟩ := rank_segment hy hz seg hu
  exact ⟨(splits_convex P).segment_subset hy hz hu,
    (Nat.add_le_add (rank_of_null_le ha) (rank_of_null_le hb)).trans hx.2⟩

private theorem descent (hm : 0 < m) (hj : P.rank + m ≤ j)
    (h : IsConnected (level P (j+1))) : IsConnected (level P j) := by
  refine connected_step (H := level P (j+1)) (compact_level P j) (fun X hx => ⟨hx.1, Nat.le_succ_of_le hx.2⟩) h
    (fun _ hx _ hy _ hz => inherits hx hy.1 hz.1) ?_
  intro X hx hn
  have high : P.rank + m < X.rank + (P-X).rank :=
    lt_of_le_of_lt hj (lt_of_not_ge (fun he => hn ⟨hx.1, he⟩))
  apply linked_of_rays (compact_level _ _) hn _ (directions X (P-X))
    (directions_dim hm hx.1 high)
  · exact fun _ hh => drop_on_ray hx hh
  · exact fun _ hy _ hz => chord_direction hx.1 hy.1 hz.1
  · exact fun _ hy Z hz e => hn (inherits hy hx.1 hz.1 e (left_mem_segment ℝ X Z))

theorem connected_level (hm : 0 < m) (hp : P.PosSemidef) (hj : P.rank + m ≤ j) :
    IsConnected (level P j) := by
  suffices ∀ k : ℕ, ∀ i ≥ P.rank + m, 2 * Fintype.card (Fin m × Fin n) ≤ i+k →
      IsConnected (level P i) from this _ j hj (Nat.le_add_left _ _)
  intro k
  induction k with
  | zero =>
    intro i _ hi
    have e : level P i = splits P := by
      ext X
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      have := rank_null X
      have := rank_null (P-X)
      omega
    rw [e]
    exact (splits_convex P).isConnected (splits_nonempty hp)
  | succ k ih =>
    intro i hi h
    exact descent hm hi (ih (i+1) (by omega) (by omega))

theorem balanced_split (hm : 0 < m) (hp : P.PosSemidef) :
    ∃ X ∈ splits P, X.rank ≤ (P.rank + m) / 2 ∧ (P-X).rank ≤ (P.rank + m) / 2 := by
  let j := P.rank + m
  let L := level P j
  let U := {X : Choi m n | X.rank ≤ j/2}
  let V := {X : Choi m n | (P-X).rank ≤ j/2}
  have conn : IsConnected L := connected_level hm hp le_rfl
  have cover : L ⊆ U ∪ V := by
    intro X hx
    change X.rank ≤ j/2 ∨ (P-X).rank ≤ j/2
    have := hx.2
    omega
  have left : (L ∩ U).Nonempty := by
    obtain ⟨X, hx⟩ := conn.nonempty
    rcases cover hx with hu | hv
    · exact ⟨X, hx, hu⟩
    · exact ⟨P-X, level_symm hx, hv⟩
  have right : (L ∩ V).Nonempty := by
    obtain ⟨X, hx, hu⟩ := left
    refine ⟨P-X, level_symm hx, ?_⟩
    change (P-(P-X)).rank ≤ j/2
    rw [sub_sub_cancel]
    exact hu
  have cv : IsClosed V := (closed_rank _).preimage
    (show Continuous (fun X => P-X) by fun_prop)
  obtain ⟨X, hx, hu, hv⟩ := isPreconnected_closed_iff.mp conn.isPreconnected U V
    (closed_rank _) cv cover left right
  exact ⟨X, hx.1, hu, hv⟩

end TruthMines.Results.RuskaiAudenaert
