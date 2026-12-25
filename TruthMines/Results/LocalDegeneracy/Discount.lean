module

public import TruthMines.Results.LocalDegeneracy.Update

/-!
# Why triangles are the only forbidden configurations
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

/-- The earlier neighbors of any vertex form an independent set. -/
def Sparse (A : OrderData V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ A.pred y → z ∈ A.pred y → x ∉ A.pred z

theorem Sparse.discount_fixed (tri : Sparse A) (he : x ∈ A.pred y)
    (w : V → K → ℚ) (P : Scale) (D : Law K) (i c : K) :
    (∑ z ∈ A.pred y, P.update A w x D i z c) = ∑ z ∈ A.pred y, w z c :=
  sum_congr rfl fun _ hz => P.fixed (tri he hz) w D i c

theorem discount_mean (P : Scale) (D : Law K) (f : K → ℚ) :
    P.discount (D.mean f) ≤ D.mean (fun i => P.discount (f i)) := by
  apply max_le
  · have le := D.mono (f := fun i => 1 - (1/(2*P.r))*f i)
      (g := fun i => P.discount (f i)) (fun _ => le_max_left _ _)
    rwa [D.sub, D.const, D.scale] at le
  exact D.nonneg fun _ => P.discount_nonneg _

theorem Allowed.score_mean (ok : P.Allowed w x D) (h : P.Bounded w)
    (tri : Sparse A) (y : V) (c : K) :
    P.score A w y c ≤ D.mean (fun i => P.score A (P.update A w x D i) y c) := by
  by_cases e : x ∈ A.pred y
  · simp only [score, tri.discount_fixed e w P D]
    rw [D.mul, ok.mean]
  simp only [score, P.fixed e]
  rw [D.scale]
  apply mul_le_mul_of_nonneg_left _ (h y c).1
  have law := P.discount_mean D (fun i => ∑ z ∈ A.pred y, P.update A w x D i z c)
  rw [D.sum] at law
  simpa only [ok.mean] using law

theorem Allowed.factor_mean (ok : P.Allowed w x D) (h : P.Bounded w)
    (tri : Sparse A) (y : V) (c : K) :
    D.mean (fun i => P.factor A (P.update A w x D i) y c) ≤ P.factor A w y c := by
  unfold factor
  rw [D.sub, D.const, D.scale]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ok.score_mean h tri y c)
    (Nat.cast_nonneg _)) _

/-- At a given vertex every color factor moves to the same side of the value
for rejection. The side depends on whether x is a predecessor of y. -/
theorem Allowed.side (ok : P.Allowed w x D) (h : P.Bounded w) (tri : Sparse A) (y : V) :
    (∀ i c, P.factor A (P.skip A w x D) y c ≤ P.factor A (P.update A w x D i) y c) ∨
    (∀ i c, P.factor A (P.update A w x D i) y c ≤ P.factor A (P.skip A w x D) y c) := by
  by_cases e : x ∈ A.pred y
  · left
    intro i c
    have eq : (∑ z ∈ A.pred y, P.skip A w x D z c) = ∑ z ∈ A.pred y, w z c :=
      sum_congr rfl fun _ hz => P.skip_fixed (tri e hz) w D c
    simp only [factor, score, tri.discount_fixed e w P D, eq]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (ok.below h A i y c) (P.discount_nonneg _))
      (Nat.cast_nonneg _)) _
  right
  intro i c
  simp only [factor, score, P.fixed e, P.skip_fixed e]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (P.discount_anti
      (sum_le_sum fun z _ => ok.below h A i z c)) (h y c).1) (Nat.cast_nonneg _)) _

end Scale

end TruthMines.Results.LocalDegeneracy
