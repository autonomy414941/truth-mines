module

public import TruthMines.Results.KoszulRestriction.Statement

/-! Connecting lifts and vanishing along the cut sequence. -/

public section

namespace TruthMines.Results.KoszulRestriction

open Finset Module

universe u

variable {D e i j k n p q t u₀ : ℕ} {A B C : Strand.{u}}


namespace Short

variable (E : Short A B C)

/-- A cycle representative in the left complex whose image is a
boundary is itself a boundary if the next homology on the right is zero.
Injectivity even removes the need to assume it is a cycle. -/
theorem lift {x : A.C p} (hb : B.Boundary p (E.left p x))
    (hc : C.Vanish (p + 1)) : A.Boundary p x := by
  obtain ⟨y, hy⟩ := hb
  have hzero : C.Cycle (p + 1) (E.right (p + 1) y) := by
    change C.d p (E.right (p + 1) y) = 0
    rw [E.commR, hy]
    exact (E.ker _ _).2 ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := hc _ hzero
  obtain ⟨w, rfl⟩ := E.surj _ z
  have hker : E.right (p + 1) (y - B.d (p + 1) w) = 0 := by
    rw [map_sub, ← E.commR, hz, sub_self]
  obtain ⟨v, hv⟩ := (E.ker _ _).1 hker
  refine ⟨v, E.inj p ?_⟩
  rw [← E.commL, hv, map_sub, B.dd, sub_zero, hy]

include E in
theorem vanish_left (hb : B.Vanish p) (hc : C.Vanish (p + 1)) : A.Vanish p := by
  intro x hx
  apply E.lift _ hc
  apply hb
  cases p with
  | zero => trivial
  | succ k =>
    change A.d k x = 0 at hx
    change B.d k (E.left (k + 1) x) = 0
    rw [E.commL, hx, map_zero]

include E in
theorem vanish_zero (hb : B.Vanish 0) : C.Vanish 0 := by
  intro x _
  obtain ⟨y, rfl⟩ := E.surj _ x
  obtain ⟨z, hz⟩ := hb y trivial
  exact ⟨E.right 1 z, by rw [E.commR, hz]⟩

end Short

namespace Cuts

variable (R : Cuts.{u} D t)

theorem first (ht : 0 < t) : ∃ n, D + 1 ≤ n ∧ ¬ (R.K 1 n).Vanish 1 := by
  obtain ⟨n, hn, x, hx, hx'⟩ := R.seed
  exact ⟨n + 1, by omega, fun h => hx ((R.step 0 ht n).lift (hx' ht) h)⟩

/-- If every class on the next cut vanished high enough, a first
nonzero class would propagate forever in its own homology. -/
theorem advance (hj : 0 < j) (ht : j < t) (hn : D + j ≤ n)
    (hx : ¬ (R.K j n).Vanish j) :
    ∃ m, D + (j + 1) ≤ m ∧ ¬ (R.K (j + 1) m).Vanish (j + 1) := by
  by_contra! H
  have persist : ∀ k, ¬ (R.K j (n + k)).Vanish j := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      intro h
      exact ih ((R.step j ht (n + k)).vanish_left h (H _ (by omega)))
  obtain ⟨b, hb⟩ := R.bounded j hj ht
  exact persist (b + 1) (hb _ (by omega))

theorem rise_to (hj : j ≤ t) : ∃ n, D + j ≤ n ∧ ¬ (R.K j n).Vanish j := by
  induction j with
  | zero =>
    obtain ⟨n, hn, x, hx, _⟩ := R.seed
    exact ⟨n, hn, fun h => hx (h x trivial)⟩
  | succ j ih =>
    by_cases h : j = 0
    · subst j
      exact R.first hj
    obtain ⟨n, hn, hx⟩ := ih (by omega)
    exact R.advance (by omega) hj hn hx

end Cuts

end TruthMines.Results.KoszulRestriction
