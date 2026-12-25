module

public import TruthMines.Results.LocalDegeneracy.Coloring
public import TruthMines.Results.LocalDegeneracy.Initial

/-!
# Starting weights and exponential decay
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

variable {m n r : ℕ}

def makeScale (hn : 0 < n) (hr : 0 < r) (large : 4*2^(8*r) ≤ m) : Scale where
  n := n
  r := r
  a := 1/(n*m:ℚ)
  hn := hn
  hr := hr
  pos := by
    have hm : 0 < m := lt_of_lt_of_le (by positivity) large
    positivity
  small := by
    have hm : 0 < m := lt_of_lt_of_le (by positivity) large
    have hh : (4 : ℚ)*2^(8*r) ≤ m := by exact_mod_cast large
    field_simp
    linarith

private theorem decay (hm : 0 < m) (n : ℕ) {q : ℕ} (size : 32*n*m ≤ q) :
    (1-1/(2*m:ℚ))^q ≤ (1/2:ℚ)^(16*n) := by
  let x := 1/(2*m:ℚ)
  have mp : (1:ℚ) ≤ m := by exact_mod_cast hm
  have pos : 0 < x := by unfold x; positivity
  have small : x ≤ 1 := by unfold x; rw [div_le_iff₀ (by positivity)]; linarith
  have low : 2 ≤ (1+x)^(2*m) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) _)
    have eq : 2*(m:ℚ)*x = 1 := mul_div_cancel₀ _ (by positivity)
    push_cast
    linarith
  have both : (1+x)^(2*m) * (1-x)^(2*m) ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])
  have nn := pow_nonneg (sub_nonneg.mpr small) (2*m)
  have block : (1-x)^(2*m) ≤ 1/2 :=
    by nlinarith only [both, mul_le_mul_of_nonneg_right low nn]
  have blocks : 2*m*(16*n) ≤ q := by nlinarith only [size]
  refine (pow_le_pow_of_le_one (sub_nonneg.mpr small) (by linarith) blocks).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ nn block _

theorem initial_bound (hn : 0 < n) (hr : 0 < r) (large : 4*2^(8*r) ≤ m)
    (limit : ∀ y, #(A.pred y) ≤ n*m*r) (size : ∀ y, 32*n*m ≤ #(L y)) (y : V) :
    let P := makeScale hn hr large
    0 ≤ P.penalty A L (fun _ _ => P.a) y ∧
      P.penalty A L (fun _ _ => P.a) y ≤ 1 / 2^(12*n) := by
  let P := makeScale hn hr large
  let w : V → K → ℚ := fun _ _ => P.a
  have bounds : P.Bounded w :=
    fun _ _ => ⟨P.pos.le, by dsimp [w]; linarith [P.start_le, P.cap_pos]⟩
  have hm : 0 < m := lt_of_lt_of_le (by positivity) large
  have eq : (n:ℚ)*m * P.a = 1 := mul_div_cancel₀ _ (by positivity)
  have small (c : K) : ∑ z ∈ A.pred y, w z c ≤ (P.r:ℚ) := by
    have lim : (#(A.pred y):ℚ) ≤ (n:ℚ)*m*r := by exact_mod_cast limit y
    simp only [w, sum_const, nsmul_eq_mul]
    change _ ≤ (r:ℚ)
    nlinarith only [mul_le_mul_of_nonneg_right lim P.pos.le,
      congrArg (fun t : ℚ => t*r) eq]
  have fac (c : K) : P.factor A w y c ≤ 1-1/(2*m:ℚ) := by
    have base : (1:ℚ)/(2*m) = (n:ℚ)*(P.a*(1/2)) := by
      field_simp
      nlinarith only [eq]
    rw [factor, base]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (P.discount_half (small c)) P.pos.le) (Nat.cast_nonneg _)) _
  have product := prod_le_prod₀ (s := L y) (fun c _ => bounds.factor_nn A y c) (fun c _ => fac c)
  rw [prod_const] at product
  refine ⟨bounds.penalty_nn A L y, le_trans (mul_le_mul_of_nonneg_left
    (product.trans (decay hm n (size y))) (by positivity : 0 ≤ (2:ℚ)^(4*n))) ?_⟩
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add, show (makeScale hn hr large).n = n by rfl, show 4*n+12*n = 16*n by omega]

end Scale

end TruthMines.Results.LocalDegeneracy
