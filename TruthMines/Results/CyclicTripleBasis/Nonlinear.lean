module

public import TruthMines.Results.CyclicTripleBasis.Savings
public import TruthMines.Results.CyclicTripleBasis.Linear

/-! # Every individual sparsity constraint is feasible -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

open Encoding

variable {T : Type} [Fintype T]

theorem feasible_skew (x y w : T) (hxy : x ≠ y) (hx : x ≠ w) (hy : y ≠ w) :
    Feasible (.inl ⟨(x, y, w), hx, hy⟩) := by
  classical
  intro ε hε n
  let K := Fintype.card (T × T)
  obtain ⟨L, hl⟩ := choose_length K hε
  obtain ⟨a⟩ := layout_exists w L
  obtain ⟨C, hC⟩ := a.bounded
  obtain ⟨R, hR, hc, _, hacc⟩ := choose_scale C (digits L K * 3)
    (n + 4 * (C + 1)) 0 hε
  obtain ⟨E⟩ := exists_encoding a hC R
  obtain ⟨e⟩ := E.cyclic (by omega)
  let f (i : T) : Tag T :=
    if i = x then .inl true else if i = y then .inl false else .inr i
  have hf : Function.Injective f := by
    intro i j h
    unfold f at h
    grind
  have hx' : f x = .inl true := by simp [f]
  have hy' : f y = .inl false := by simp [f, hxy.symm]
  have hw' : f w = .inr w := by simp [f, hx.symm, hy.symm]
  have hn := E.s.npos
  have hq : 0 < E.Q := lt_of_lt_of_le (by positivity) E.Q_bounds.1
  let A (i : T) := E.points (f i)
  let B : Block T := ⟨E.Q, E.U, inferInstance, hq, ⟨fun _ => ⟨0, hn⟩⟩,
    E.size_bound, fun i u => e (A i u)⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · change n ≤ Fintype.card E.U
    rw [E.card_U]
    exact le_trans (le_trans (by omega : n ≤ R) E.s.le_N)
      (Nat.le_self_pow (by unfold digits; omega) _)
  · intro i j k hij hik hjk
    change (1 - ε) * E.Q ≤ (sumCount (fun i u => e (A i u)) i j k : ℝ)
    rw [sumCount_map]
    exact (hacc E.s _ E.Q_bounds.2).trans (Nat.cast_le.mpr
      (E.sum_count _ _ _ (hf.ne hij) (hf.ne hik) (hf.ne hjk)))
  · change ((outputs (overlap (fun i u => e (A i u)) x y w)).card : ℝ) ≤ ε * E.Q
    rw [overlap_map]
    change ((outputs (overlap E.points (f x) (f y) (f w))).card : ℝ) ≤ ε * E.Q
    rw [hx', hy', hw']
    exact E.sparse (by omega) hε hl

theorem feasible (t : Test T) : Feasible t := by
  rcases t with ⟨⟨x, y, w⟩, hx, hy⟩ | ⟨p, hp⟩
  · by_cases h : x = y
    · subst y
      exact feasible_flat x w hx
    · exact feasible_skew x y w h hx hy
  · exact feasible_separate p hp

end TruthMines.Results.CyclicTripleBasis
