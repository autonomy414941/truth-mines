import TruthMines.BellRealignment.Signs

/-!
# A Bell functional from a Hilbert–Schmidt contraction

Only the joint probability of two yes answers enters. The functional charges
the players for the average frequency of that event. This is essential when
the quantum strategy uses very small effects.
-/
noncomputable section
namespace TruthMines.BellRealignment
open Finset
open scoped BigOperators ComplexConjugate

abbrev Phase := Bool × Bool

def phase (b : Phase) : ℂ :=
  (bit b.1 : ℂ) * (if b.2 then 1 else Complex.I)

@[simp] theorem norm_phase (b : Phase) : ‖phase b‖ = 1 := by
  unfold phase
  split <;> simp [Real.norm_eq_abs]

abbrev Question (A : Type) := Phase × Signs A × Signs A

def chi {A : Type} (q : Question A) (i : A × A) : ℂ :=
  phase q.1 * (bit (q.2.1 i.1) * bit (q.2.2 i.2) : ℝ)

def Response {X : Type} (f : X → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

variable {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

/-- The expected value of a real Bell functional on a table of joint yes probabilities. -/
def value (F : X → Y → ℝ) (P : X → Y → ℝ) : ℝ := 𝔼 x, 𝔼 y, F x y * P x y

/-- Validity for product response functions implies validity for their convex hull. -/
def ClassicalBound (F : X → Y → ℝ) (L : ℝ) : Prop :=
  ∀ (f : X → ℝ) (g : Y → ℝ), Response f → Response g →
    value F (fun x y => f x * g y) ≤ L

abbrev Witness (A B : Type) := (A × A) → (B × B) → ℂ

def contract (W : Witness A B) (v : B × B → ℂ) (i : A × A) :=
  ∑ j, W i j * v j

/-- Operator norm at most one on the vectorized matrix spaces. -/
def Contraction (W : Witness A B) : Prop :=
  ∀ v, ∑ i, ‖contract W v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2

lemma Contraction.pair {W : Witness A B} (h : Contraction W)
    (u : A × A → ℂ) (v : B × B → ℂ) :
    (∑ i, ∑ j, W i j * (u i * v j)).re ≤ len u * len v := by
  have he : (∑ i, ∑ j, W i j * (u i * v j)) = ∑ i, u i * contract W v i := by
    simp only [contract, mul_sum, mul_left_comm]
  rw [he]
  refine (Complex.re_le_norm _).trans ((norm_sum_le ..).trans ?_)
  simp only [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h v)) (len_nonneg u)

variable [DecidableEq A] [DecidableEq B]

def extract (f : Question A → ℝ) (i : A × A) := 𝔼 q, chi q i * (f q : ℂ)

lemma extract_bound (f : Question A → ℝ) (hf : Response f) {t : ℝ} (ht : 0 ≤ t) :
    len (extract f) ≤ t^2 * (𝔼 q, f q) + (t + Fintype.card A) * error t := by
  let G := fun b : Phase => fun x y => f (b, x, y)
  let v := fun b i => phase b * (second (G b) i : ℂ)
  have he : extract f = fun i => 𝔼 b, v b i := by
    funext i
    unfold extract
    rw [avg_pair]
    simp only [v, G, second, Complex.ofReal_expect, mul_expect, Complex.ofReal_mul]
    apply expect_congr rfl
    intro b _
    rw [avg_pair]
    simp only [chi, Complex.ofReal_mul, mul_assoc]
  have hv (b : Phase) : len (v b) = len (second (G b)) := by
    simp [len, v]
  rw [he, avg_pair, mul_expect, ← Fintype.expect_const (ι := Phase)
    ((t + Fintype.card A) * error t), ← expect_add_distrib]
  refine (len_expect_le v).trans (expect_le_expect fun b _ => ?_)
  rw [hv, avg_pair]
  exact second_bound (G b) (fun _ _ => (hf _).1) (fun _ _ => (hf _).2) ht

def correlation (W : Witness A B) (q : Question A) (r : Question B) : ℂ :=
  ∑ i, ∑ j, W i j * (chi q i * chi r j)

def bell (W : Witness A B) (t : ℝ) (q : Question A) (r : Question B) : ℝ :=
  (correlation W q r).re - t^4

def mixed (P : Question A → Question B → ℝ) (i : A × A) (j : B × B) : ℂ :=
  𝔼 q, 𝔼 r, (chi q i * chi r j) * (P q r : ℂ)

theorem bell_value (W : Witness A B) (t : ℝ) (P : Question A → Question B → ℝ) :
    value (bell W t) P =
    (∑ i, ∑ j, W i j * mixed P i j).re - t^4 * (𝔼 q, 𝔼 r, P q r) := by
  simp only [value, bell, sub_mul, expect_sub_distrib, mul_expect]
  congr 1
  simp only [correlation, mixed, mul_expect, Complex.re_expect, Complex.re_sum, sum_mul,
    expect_sum_comm, ← mul_assoc, Complex.re_mul_ofReal]

theorem bell_product (W : Witness A B) (t : ℝ) (f : Question A → ℝ) (g : Question B → ℝ) :
    value (bell W t) (fun q r => f q * g r) =
    (∑ i, ∑ j, W i j * (extract f i * extract g j)).re -
      t^4 * ((𝔼 q, f q) * 𝔼 r, g r) := by
  have h (i : A × A) (j : B × B) :
      mixed (fun q r => f q * g r) i j = extract f i * extract g j := by
    unfold mixed extract
    rw [Fintype.expect_mul_expect]
    refine expect_congr rfl fun q _ => expect_congr rfl fun r _ => ?_
    push_cast
    ring
  rw [bell_value, Fintype.expect_mul_expect]
  simp only [h]

private lemma product_estimate {t u v δ : ℝ}
    (ht : 1 ≤ t) (hu' : u ≤ 1) (hv' : v ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    (t^2 * u + δ) * (t^2 * v + δ) - t^4 * (u*v) ≤ 3 * t^2 * δ := by
  have ht' : 1 ≤ t^2 := one_le_pow₀ ht
  have h : δ * δ ≤ t^2 * δ := by gcongr; exact hd'.trans ht'
  linarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ t^2 * δ by positivity),
    mul_le_mul_of_nonneg_left hv' (show 0 ≤ t^2 * δ by positivity)]

theorem classical {W : Witness A B} (hW : Contraction W)
    {t δ : ℝ} (ht : 1 ≤ t) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (ha : (t + Fintype.card A) * error t ≤ δ)
    (hb : (t + Fintype.card B) * error t ≤ δ) :
    ClassicalBound (bell W t) (3 * t^2 * δ) := by
  intro f g hf hg
  rw [bell_product]
  have ht' : 0 ≤ t := le_trans zero_le_one ht
  have h1 := (extract_bound f hf ht').trans (add_le_add le_rfl ha)
  have h2 := (extract_bound g hg ht').trans (add_le_add le_rfl hb)
  have h := (hW.pair (extract f) (extract g)).trans
    (mul_le_mul h1 h2 (len_nonneg _) ((len_nonneg _).trans h1))
  exact (sub_le_sub h le_rfl).trans (product_estimate ht
    (expect_le univ_nonempty fun _ _ => (hf _).2)
    (expect_le univ_nonempty fun _ _ => (hg _).2) hd hd')

end TruthMines.BellRealignment
