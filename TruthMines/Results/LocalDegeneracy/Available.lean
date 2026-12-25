module

public import TruthMines.Results.LocalDegeneracy.Penalty
public import TruthMines.Results.LocalDegeneracy.Average

/-!
# Normalization and exclusion of stopped weights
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

/-- A record of the possible growth through processed predecessors. -/
def Paid (P : Scale) (A : OrderData V) (W : Finset V) (w : V → K → ℚ) : Prop :=
  ∀ y c, w y c ≤ P.a * ∏ z ∈ A.pred y ∩ W, (1+2*w z c)

theorem Paid.active (pay : P.Paid A W w) (h : P.Bounded w)
    {c : K} (pos : 0 < P.score A w x c) : w x c ≤ P.cap := by
  have bound : ∑ z ∈ A.pred x, w z c ≤ 2*(P.r:ℚ) := by
    by_contra! h'
    rw [score, P.discount_zero h'.le, mul_zero] at pos
    exact (lt_irrefl _ pos).elim
  have sum : 2 * ∑ z ∈ A.pred x ∩ W, 2*w z c ≤ ((8*P.r : ℕ) : ℚ) := by
    have le : ∑ z ∈ A.pred x ∩ W, w z c ≤ ∑ z ∈ A.pred x, w z c :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left fun z _ _ => (h z c).1
    rw [← mul_sum]
    push_cast
    linarith
  have hr := P.hr
  exact (pay x c).trans (mul_le_mul_of_nonneg_left
    (grow (by positivity) _ (fun z => 2*w z c)
      (fun z _ => mul_nonneg (by norm_num) (h z c).1) sum) P.pos.le)

/-- Draw one color from the current list, using its discounted weight. -/
def draw (h : P.Bounded w) (ok : P.penalty A L w x < 1) : Law K where
  choices := L x
  mass i := if i ∈ L x then P.score A w x i / ∑ c ∈ L x, P.score A w x c else 0
  nn i := by
    split
    · exact div_nonneg (h.score_bounds A x i).1 (zero_le_one.trans (h.enough ok).le)
    · exact le_rfl
  off i hi := ite_eq_right hi
  total := by
    have pos := zero_lt_one.trans (h.enough ok)
    simp only [div_eq_mul_inv]
    rw [sum_congr rfl (g := fun i => P.score A w x i * (∑ c ∈ L x, P.score A w x c)⁻¹)
        (fun i hi => ite_eq_left hi), ← sum_mul, mul_inv_cancel₀ pos.ne']

/-- Only supported choices matter in the final coloring. All choices,
including those of mass zero, have a well-defined transition. -/
structure Allowed (P : Scale) (w : V → K → ℚ) (x : V) (D : Law K) : Prop where
  weight : ∀ i, D.mass i ≤ w x i
  limit : ∀ i, D.mass i ≤ P.cap
  active : ∀ i, 0 < D.mass i → w x i ≤ P.cap

theorem allowed (h : P.Bounded w) (pay : P.Paid A W w) (ok : P.penalty A L w x < 1) :
    P.Allowed w x (draw h ok) := by
  have le (i) : (draw h ok).mass i ≤ P.score A w x i := by
    simp only [draw]
    split
    · exact div_le_self (h.score_bounds A x i).1 (h.enough ok).le
    · exact (h.score_bounds A x i).1
  have bound (i) := (le i).trans (h.score_bounds A x i).2
  have active (i) (p : 0 < (draw h ok).mass i) : w x i ≤ P.cap :=
    pay.active h (p.trans_le (le i))
  refine ⟨bound, ?_, active⟩
  intro i
  rcases le_or_gt ((draw h ok).mass i) 0 with hz | hp
  · exact hz.trans P.cap_pos.le
  exact (bound i).trans (active i hp)

end Scale

end TruthMines.Results.LocalDegeneracy
