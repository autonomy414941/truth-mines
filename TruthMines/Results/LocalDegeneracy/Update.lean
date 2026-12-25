module

public import TruthMines.Results.LocalDegeneracy.Available

/-!
# One step of the ordered coloring
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

open TruthMines.Core.Combinatorics

variable {K : Type*} {A : OrderData V} {x y : V}

namespace Scale

variable {P : Scale} {w : V → K → ℚ} {L : V → Finset K} {W : Finset V}

variable {D : Law K}

/-- The state for a rejected color in every column. -/
def skip (P : Scale) (A : OrderData V) (w : V → K → ℚ) (x : V)
    (D : Law K) (y : V) (c : K) : ℚ :=
  if x ∈ A.pred y ∧ w y c ≤ P.cap then w y c / (1 - D.mass c) else w y c

/-- The state after choosing color i at x. -/
def update (P : Scale) (A : OrderData V) (w : V → K → ℚ) (x : V)
    (D : Law K) (i : K) (y : V) (c : K) : ℚ :=
  if x ∈ A.pred y ∧ w y c ≤ P.cap ∧ i = c then 0 else P.skip A w x D y c

theorem Allowed.rest (ok : P.Allowed w x D) (c : K) : 0 < 1-D.mass c := by
  linarith [(ok.limit c).trans P.tiny]

theorem fixed (P : Scale) (h : x ∉ A.pred y) (w : V → K → ℚ) (D : Law K) (i c : K) :
    P.update A w x D i y c = w y c := by simp [update, skip, h]

theorem skip_fixed (P : Scale) (h : x ∉ A.pred y) (w : V → K → ℚ) (D : Law K) (c : K) :
    P.skip A w x D y c = w y c := by simp [skip, h]

theorem Allowed.mean (ok : P.Allowed w x D) (A : OrderData V) (y : V) (c : K) :
    D.mean (fun i => P.update A w x D i y c) = w y c := by
  by_cases e : x ∈ A.pred y ∧ w y c ≤ P.cap
  · simp only [update, skip, e.1, e.2, true_and, ite_true]
    rw [D.single]
    have := div_mul_cancel₀ (w y c) (ok.rest c).ne'
    linarith
  have eq (i : K) : P.update A w x D i y c = w y c := by
    have ne : ¬ (x ∈ A.pred y ∧ w y c ≤ P.cap ∧ i = c) := fun h => e ⟨h.1,h.2.1⟩
    simp only [update, skip, ite_eq_right e, ite_eq_right ne]
  simp [eq]

theorem Allowed.skip_bounds (ok : P.Allowed w x D) (h : P.Bounded w) (A : OrderData V) :
    P.Bounded (P.skip A w x D) := by
  intro y c
  unfold skip
  split
  next e =>
    refine ⟨div_nonneg (h y c).1 (ok.rest c).le, (div_le_iff₀ (ok.rest c)).mpr ?_⟩
    nlinarith only [e.2, P.cap_pos, mul_le_mul_of_nonneg_left
      ((ok.limit c).trans P.tiny) P.cap_pos.le]
  exact h y c

theorem Allowed.bounds (ok : P.Allowed w x D) (h : P.Bounded w) (A : OrderData V) (i : K) :
    P.Bounded (P.update A w x D i) := by
  intro y c
  unfold update
  split
  · exact ⟨le_rfl, mul_nonneg (by norm_num) P.cap_pos.le⟩
  exact ok.skip_bounds h A y c

theorem Allowed.below (ok : P.Allowed w x D) (h : P.Bounded w)
    (A : OrderData V) (i : K) (y : V) (c : K) :
    P.update A w x D i y c ≤ P.skip A w x D y c := by
  unfold update
  split
  · exact (ok.skip_bounds h A y c).1
  exact le_rfl

theorem Allowed.growth (ok : P.Allowed w x D) (h : P.Bounded w)
    (A : OrderData V) (i : K) (y : V) (c : K) :
    P.update A w x D i y c ≤ w y c * (1+2*w x c) := by
  apply (ok.below h A i y c).trans
  unfold skip
  split
  · rw [div_le_iff₀ (ok.rest c), mul_assoc]
    have small := (ok.limit c).trans P.tiny
    have le : 1 ≤ (1+2*D.mass c)*(1-D.mass c) := by
      nlinarith only [D.nn c, mul_le_mul_of_nonneg_left small (D.nn c)]
    exact le_mul_of_one_le_right (h y c).1 (le.trans
      (mul_le_mul_of_nonneg_right (by linarith [ok.weight c]) (ok.rest c).le))
  exact le_mul_of_one_le_right (h y c).1 (by linarith [(h x c).1])

end Scale

end TruthMines.Results.LocalDegeneracy
