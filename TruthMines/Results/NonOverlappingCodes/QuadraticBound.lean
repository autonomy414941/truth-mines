module

public import TruthMines.Results.NonOverlappingCodes.FractionalBound

/-!
# Recovering the quadratic slack

Write T = U + V and N = P W - T through the target degree. The
fractional argument retains the two nonnegative products W U (U+N)
and W V (V+N). A rank-one minorant for the coefficients of W converts
them into a scalar inequality in weighted masses. The test only needs
a lower weight Z and the upper weight W, both independent of U,V.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes
namespace FractionalBound

open PowerSeries Finset

variable {A B P U V W : PowerSeries ℕ} {a b k n M : ℕ}

variable {Z : PowerSeries ℕ} {h γ ρ : ℕ} {d : ℕ → ℕ}

/-- A test in the opposite direction. -/
def Below (n k : ℕ) (B Z : PowerSeries ℕ) : Prop :=
  ∀ i, i+k ≤ n → coeff i Z ≤ coeff i (1+B*Z)

lemma Below.mul_le (h : Below n k B Z) (hu : Starts k U) :
    coeff n (U*Z) ≤ coeff n U + coeff n (B*U*Z) := by
  have e : coeff n (Z*U) ≤ coeff n ((1+B*Z)*U) := by
    rw [coeff_mul, coeff_mul]
    apply sum_le_sum
    intro p hp
    have he := mem_antidiagonal.mp hp
    rcases lt_or_ge p.2 k with ht|ht
    · simp [hu _ ht]
    exact Nat.mul_le_mul_right _ (h _ (by omega))
  rw [mul_comm Z U, add_mul, one_mul, map_add, show B*Z*U = B*U*Z by ring] at e
  exact e

lemma residual_lower (hu : Starts k U) (hv : Starts k V) (r : Residual n A B P U V)
    (left : Below n k B Z) (right : Below n k A Z) :
    coeff n (P*Z) ≤ coeff n (U+V) := by
  have e := mul_congr (T := Z) r
  simp only [add_mul, map_add] at e
  rw [map_add]
  linarith only [e, left.mul_le hu, right.mul_le hv, Nat.zero_le (coeff n (U*V*Z))]

noncomputable def mass (k h : ℕ) (d : ℕ → ℕ) (T : PowerSeries ℕ) : ℕ :=
  ∑ i ∈ Icc k h, d i * coeff i T

lemma mass_add (U V : PowerSeries ℕ) :
    mass k h d (U+V) = mass k h d U + mass k h d V := by
  simp only [mass, map_add, mul_add, sum_add_distrib]

lemma mass_mono {F G : PowerSeries ℕ} (e : ∀ i ≤ h, coeff i F ≤ coeff i G) :
    mass k h d F ≤ mass k h d G :=
  sum_le_sum fun i hi => Nat.mul_le_mul_left _ (e i (mem_Icc.mp hi).2)

/-- A rank-one lower bound on the matrix of coefficients at complementary degrees. -/
def Minorant (n k h γ ρ : ℕ) (d : ℕ → ℕ) (W : PowerSeries ℕ) : Prop :=
  ∀ i ∈ Icc k h, ∀ j ∈ Icc k h, γ*d i*d j ≤ ρ*coeff (n-i-j) W

lemma Minorant.mul_le (e : Minorant n k h γ ρ d W) (hn : 2*h ≤ n)
    (U V : PowerSeries ℕ) :
    γ*mass k h d U * mass k h d V ≤ ρ*coeff n (U*V*W) := by
  rw [mul_assoc U V, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum,
    mass, mul_sum, sum_mul]
  have sub (t : ℕ) (ht : h ≤ t) : Icc k h ⊆ range t.succ := by
    intro i hi
    have := (mem_Icc.mp hi).2
    exact mem_range.mpr (by omega)
  apply le_trans _ (sum_le_sum_of_subset (sub n (by omega)))
  apply sum_le_sum
  intro i hi
  have hi' := (mem_Icc.mp hi).2
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, mul_sum,
    mass, mul_sum]
  apply le_trans _ (sum_le_sum_of_subset (sub (n-i) (by omega)))
  apply sum_le_sum
  intro j hj
  linarith only [Nat.mul_le_mul_right (coeff i U * coeff j V) (e i hi j hj)]

/-- The nonnegative same-side terms, including the slack of the previous
coefficient bounds, can be kept when charging the mixed term. -/
lemma retained {N : PowerSeries ℕ}
    (hu : Starts k U) (hv : Starts k V) (r : Residual n A B P U V)
    (left : Covers n k a b B P W) (right : Covers n k b a A P W)
    (gap : ∀ i ≤ n, coeff i (P*W) = coeff i (U+V+N)) :
    (a+b)*coeff n (U+V) + a*coeff n (U*(U+N)*W) + b*coeff n (V*(V+N)*W) ≤
      (a+b)*coeff n (P*W) := by
  have e := mul_congr (T := W) r
  simp only [add_mul, map_add] at e
  have hU := mul_congr (T := U*W) gap
  have hV := mul_congr (T := V*W) gap
  rw [show (U+V+N)*(U*W) = U*(U+N)*W + U*V*W by ring, ← mul_assoc, map_add] at hU
  rw [show (U+V+N)*(V*W) = V*(V+N)*W + U*V*W by ring, ← mul_assoc, map_add] at hV
  rw [map_add]
  linarith only [left.mul_le hu, right.mul_le hv, congrArg ((a+b)*·) e,
    congrArg (a*·) hU, congrArg (b*·) hV]

/-- Numerator of the saving, with lower mass l and upper mass H. -/
def saving (a b l H : ℕ) : ℕ := l * (a*b*H + (H-l)*(min a b)^2)

lemma saving_le (a b l x y w : ℕ) (hl : l ≤ x+y) :
    saving a b l (x+y+w) ≤ (a+b)*(a*(x*(x+w)) + b*(y*(y+w))) := by
  let c := min a b
  have ha : c ≤ a := min_le_left _ _
  have hb : c ≤ b := min_le_right _ _
  have hab : c^2 ≤ a*b := by rw [pow_two]; exact Nat.mul_le_mul ha hb
  have t : c^2*l ≤ a*b*(x+y+w) := Nat.mul_le_mul hab (by omega)
  have e : (x+y+w-l) = w+(x+y-l) := by omega
  unfold saving
  rw [e]
  apply le_trans (b := a*b*((x+y)*(x+y)) + (a*b+c^2)*(x+y)*w)
  · change l * (a*b*(x+y+w)+(w+(x+y-l))*c^2) ≤ _
    have g : c^2*l ≤ a*b*(x+y+w) + c^2*w := t.trans (Nat.le_add_right _ _)
    linarith only [Nat.mul_le_mul_right (x+y-l) g,
      congrArg ((a*b*(x+y+w)+c^2*w)*·) (Nat.sub_add_cancel hl)]
  have ea : c^2 ≤ a*a := by rw [pow_two]; exact Nat.mul_le_mul ha ha
  have eb : c^2 ≤ b*b := by rw [pow_two]; exact Nat.mul_le_mul hb hb
  linarith only [two_mul_le_add_sq (a*x) (b*y),
    Nat.mul_le_mul_right (x*w) ea, Nat.mul_le_mul_right (y*w) eb]

lemma Residual.gap (hk : 0 < k) (hm : 0 < a+b) (hu : Starts k U) (hv : Starts k V)
    (r : Residual n A B P U V) (left : Covers n k a b B P W)
    (right : Covers n k b a A P W) :
    ∃ N : PowerSeries ℕ, ∀ i ≤ n, coeff i (P*W) = coeff i (U+V+N) := by
  refine ⟨PowerSeries.mk (fun i => coeff i (P*W) - coeff i (U+V)), ?_⟩
  intro i hi
  have ht := residual_bound (n := i) hk hm hu hv (A := A) (B := B) (P := P) (W := W)
    (fun j hj => r j (by omega)) (fun j hj => left j (by omega)) (fun j hj => right j (by omega))
  rw [map_add, coeff_mk, Nat.add_sub_of_le ht]

/-- Every checked leaf that uses a quadratic correction satisfies this inequality. -/
theorem quadratic_bound (hk : 0 < k) (hm : 0 < a+b) (hu : Starts k U) (hv : Starts k V)
    (r : Residual n A B P U V) (left : Covers n k a b B P W)
    (right : Covers n k b a A P W) (hn : 2*h ≤ n) (lA : Below h k A Z) (lB : Below h k B Z)
    (w : Minorant n k h γ ρ d W) :
    ρ*(a+b)^2*coeff n (U+V) + γ*saving a b (mass k h d (P*Z)) (mass k h d (P*W)) ≤
      ρ*(a+b)^2*coeff n (P*W) := by
  obtain ⟨N,g⟩ := r.gap hk hm hu hv left right
  have H : mass k h d (P*W) = mass k h d U + mass k h d V + mass k h d N := by
    rw [← mass_add, ← mass_add]
    apply sum_congr rfl
    intro i hi
    have := (mem_Icc.mp hi).2
    rw [g i (by omega)]
  have L : mass k h d (P*Z) ≤ mass k h d U + mass k h d V := by
    rw [← mass_add]
    apply mass_mono
    intro i hi
    exact residual_lower hu hv (A := A) (B := B)
      (fun j hj => r j (by omega)) (fun j hj => lB j (by omega)) (fun j hj => lA j (by omega))
  have s := saving_le a b _ _ _ (mass k h d N) L
  have cl := w.mul_le hn U (U+N)
  have cr := w.mul_le hn V (V+N)
  rw [mass_add] at cl cr
  rw [H]
  linarith only [Nat.mul_le_mul_left γ s, Nat.mul_le_mul_left ((a+b)*a) cl,
    Nat.mul_le_mul_left ((a+b)*b) cr,
    Nat.mul_le_mul_left (ρ*(a+b)) (retained hu hv r left right g)]

end FractionalBound

end TruthMines.NonOverlappingCodes
