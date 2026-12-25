module

public import TruthMines.Core.Combinatorics.GraphDegeneracy
public import TruthMines.Results.LocalDegeneracy.Exponential

/-!
# Color weights and the penalty of a vertex
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

open TruthMines.Core.Combinatorics

variable {K : Type*} {A : OrderData V} {x y : V}

/-- The factor 2^(8r) controls the largest usable weight. -/
structure Scale where
  n : ℕ
  r : ℕ
  a : ℚ
  hn : 0 < n
  hr : 0 < r
  pos : 0 < a
  small : 4 * (n : ℚ) * (a * 2^(8*r)) ≤ 1

namespace Scale

variable (P : Scale)

def cap : ℚ := P.a * 2^(8*P.r)

theorem start_le : P.a ≤ P.cap :=
  le_mul_of_one_le_right P.pos.le (one_le_pow₀ (by norm_num))

theorem cap_pos : 0 < P.cap := P.pos.trans_le P.start_le

theorem half : (P.n : ℚ) * (2*P.cap) ≤ 1/2 := by
  unfold cap
  linarith only [P.small]

theorem tiny : P.cap ≤ 1/4 := by
  have hn : (1 : ℚ) ≤ P.n := by exact_mod_cast P.hn
  nlinarith only [P.half, mul_le_mul_of_nonneg_right hn P.cap_pos.le]

def discount (P : Scale) (s : ℚ) : ℚ := max (1 - (1/(2*P.r))*s) 0

theorem discount_nonneg (s) : 0 ≤ P.discount s := le_max_right _ _

theorem discount_anti {s t : ℚ} (h : s ≤ t) : P.discount t ≤ P.discount s :=
  max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left h (by positivity)) _) le_rfl

theorem discount_le {s : ℚ} (h : 0 ≤ s) : P.discount s ≤ 1 :=
  (P.discount_anti h).trans (by norm_num [discount])

theorem discount_zero {s : ℚ} (h : 2*(P.r:ℚ) ≤ s) : P.discount s = 0 := by
  have hr := P.hr
  have eq : (1 : ℚ) / (2*P.r) * (2*P.r) = 1 := div_mul_cancel₀ _ (by positivity)
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1 : ℚ)/(2*P.r))
  exact max_eq_right (by linarith)

theorem discount_half {s : ℚ} (h : s ≤ P.r) : 1/2 ≤ P.discount s := by
  have hr := P.hr
  have eq : (1 : ℚ) / (2*P.r) * P.r = 1/2 := by field_simp
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1 : ℚ)/(2*P.r))
  exact le_max_of_le_left (by linarith)

def score (A : OrderData V) (w : V → K → ℚ) (y : V) (c : K) : ℚ :=
  w y c * P.discount (∑ z ∈ A.pred y, w z c)

def factor (A : OrderData V) (w : V → K → ℚ) (y : V) (c : K) : ℚ :=
  1 - P.n * P.score A w y c

def penalty (A : OrderData V) (L : V → Finset K) (w : V → K → ℚ) (y : V) : ℚ :=
  2^(4*P.n) * ∏ c ∈ L y, P.factor A w y c

def Bounded (w : V → K → ℚ) : Prop := ∀ y c, 0 ≤ w y c ∧ w y c ≤ 2*P.cap

variable {P} {w : V → K → ℚ} {L : V → Finset K}

theorem Bounded.score_bounds (h : P.Bounded w) (A : OrderData V) (y : V) (c : K) :
    0 ≤ P.score A w y c ∧ P.score A w y c ≤ w y c :=
  ⟨mul_nonneg (h y c).1 (P.discount_nonneg _), mul_le_of_le_one_right (h y c).1
    (P.discount_le (sum_nonneg fun z _ => (h z c).1))⟩

theorem Bounded.low (h : P.Bounded w) (A : OrderData V) (y : V) (c : K) :
    (P.n:ℚ)*P.score A w y c ≤ 1/2 :=
  (mul_le_mul_of_nonneg_left ((h.score_bounds A y c).2.trans (h y c).2)
    (Nat.cast_nonneg P.n)).trans P.half

theorem Bounded.factor_nn (h : P.Bounded w) (A : OrderData V) (y : V) (c : K) :
    0 ≤ P.factor A w y c := sub_nonneg.mpr ((h.low A y c).trans (by norm_num))

theorem Bounded.penalty_nn (h : P.Bounded w) (A : OrderData V) (L : V → Finset K) (y : V) :
    0 ≤ P.penalty A L w y :=
  mul_nonneg (by positivity) (prod_nonneg fun c _ => h.factor_nn A y c)

theorem Bounded.enough (h : P.Bounded w) (ok : P.penalty A L w x < 1) :
    1 < ∑ c ∈ L x, P.score A w x c := by
  by_contra! le
  exact ok.not_ge (shrink P.hn (L x) (P.score A w x)
    (fun c _ => ⟨(h.score_bounds A x c).1, h.low A x c⟩) le)

end Scale

end TruthMines.Results.LocalDegeneracy
