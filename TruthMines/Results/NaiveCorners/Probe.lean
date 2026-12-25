module

public import TruthMines.Results.NaiveCorners.Grid

/-! # Uniform control of the centred error in the corner count -/

@[expose] public section

noncomputable section
namespace TruthMines.Results.NaiveCorners
open Finset
open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] {n : ℕ} [NeZero n]
local notation "T" => Fin n → G
local notation "B" => G → G → ℝ

def form (f u v : B) (t : G) : ℝ :=
  𝔼 x, 𝔼 y, f x y * (u (t*x) y * v x (t*y))

def probe (r a b : T) (g : G) (w : G → ℝ) : ℝ :=
  𝔼 j, 𝔼 l, 𝔼 i, w (r i * (a j * b l * g))

def flipped (v : B) : B := fun x y => v y x

private def pairs (u : B) (s t x y : G) : ℝ := u (s*x) y * u (t*x) y

private def gram (u v : B) (a b : T) (g s t : G) : ℝ :=
  grid (pairs u s t) (flipped (pairs (flipped v) s t)) a b g

omit [NeZero n] in
private lemma shifted (f u v : B) (bf : ∀ x y, |f x y| ≤ 1) (r : T) (t : G) :
    (𝔼 i, form f u v (r i * t))^2 ≤
    𝔼 i, 𝔼 k, 𝔼 x, 𝔼 y,
      pairs u (r i) (r k) (t*x) y * pairs (flipped v) (r i) (r k) (t*y) x := by
  unfold form
  rw [← swap3 (fun x y i => f x y * (u (r i*t*x) y * v x (r i*t*y)))]
  simp_rw [← mul_expect]
  refine (contract f _ bf).trans (le_of_eq ?_)
  simp_rw [sq_avg]
  rw [swap3]
  refine avg_eq fun i => ?_
  rw [swap3]
  refine avg_eq fun k => avg_eq fun x => avg_eq fun y => ?_
  simp only [pairs, flipped, mul_assoc]
  ring

private lemma probe_pow (f u v : B) (bf : ∀ x y, |f x y| ≤ 1) (r a b : T) (g : G) :
    ((probe r a b g (form f u v) ^ 2)^2)^2 ≤
      𝔼 i, 𝔼 k, (gram u v a b g (r i) (r k) ^ 2)^2 := by
  have sq1 : probe r a b g (form f u v) ^ 2 ≤
      𝔼 i, 𝔼 k, gram u v a b g (r i) (r k) := by
    refine (jensen _).trans ((avg_le fun j => (jensen _).trans
      (avg_le fun l => shifted f u v bf r (a j*b l*g))).trans (le_of_eq ?_))
    rw [swap3]
    exact avg_eq fun _ => swap3 ..
  have sq2 := (pow_le_pow_left₀ (sq_nonneg _) sq1 2).trans
    ((jensen _).trans (avg_le fun _ => jensen _))
  exact (pow_le_pow_left₀ (sq_nonneg _) sq2 2).trans
    ((jensen _).trans (avg_le fun _ => jensen _))

private lemma sample_means (qr : Quasirandom G n) (u : B) (bu : ∀ x y, |u x y| ≤ 1)
    (hu : ∀ y, 𝔼 x, u x y = 0) :
    (𝔼 r : T, 𝔼 i, 𝔼 k, 𝔼 y, (𝔼 x, pairs u (r i) (r k) x y)^2) ≤
      1 / (n:ℝ) + 1 / n := by
  apply sample (fun s t => 𝔼 y, (𝔼 x, pairs u s t x y)^2) (by positivity)
  · exact fun _ => bound fun _ => square_bound
      (avg_abs fun _ => prod_bound (bu ..) (bu ..))
  rw [swap3]
  refine bound fun y => ?_
  rw [expect_comm]
  refine bound fun t => ?_
  refine le_trans (le_of_eq ?_) (corr_mix qr (NeZero.pos n) (fun x => u x y)
    (hu y) (fun x => bu x y))
  refine Fintype.expect_equiv (Equiv.mulRight t⁻¹) _ _ fun s => ?_
  refine congrArg (· ^ 2) (Fintype.expect_equiv (Equiv.mulLeft t) _ _ fun x => ?_)
  change u (s*x) y * u (t*x) y = u (s*t⁻¹*(t*x)) y * u (t*x) y
  rw [mul_assoc,inv_mul_cancel_left]

/-- The suffix `g` can be chosen adversarially after seeing all the samples. -/
lemma probe_uniform (qr : Quasirandom G n) (f u v : B)
    (bf : ∀ x y, |f x y| ≤ 1) (bu : ∀ x y, |u x y| ≤ 1) (bv : ∀ x y, |v x y| ≤ 1)
    (hu : ∀ y, 𝔼 x, u x y = 0) (g : T → T → T → G) :
    (( (𝔼 r, 𝔼 a, 𝔼 b, probe r a b (g r a b) (form f u v)) ^ 2)^2)^2 ≤ 5 / n := by
  have jp (w : T → T → T → ℝ) :
      (𝔼 r, 𝔼 a, 𝔼 b, w r a b)^2 ≤ 𝔼 r, 𝔼 a, 𝔼 b, (w r a b)^2 :=
    (jensen _).trans (avg_le fun _ => (jensen _).trans (avg_le fun _ => jensen _))
  have p := (pow_le_pow_left₀ (sq_nonneg _)
    (jp (fun r a b => probe r a b (g r a b) (form f u v))) 2).trans (jp _)
  refine ((pow_le_pow_left₀ (sq_nonneg _) p 2).trans (jp _)).trans ?_
  refine (avg_le fun r => avg_le fun a => avg_le fun b =>
    probe_pow f u v bf r a b (g r a b)).trans ?_
  have step (r : T) :
      (𝔼 a, 𝔼 b, 𝔼 i, 𝔼 k, (gram u v a b (g r a b) (r i) (r k) ^ 2)^2) ≤
        1 / (n:ℝ) + (1 / (n:ℝ) + ((𝔼 i, 𝔼 k, 𝔼 y, (𝔼 x, pairs u (r i) (r k) x y)^2) +
          1 / (n:ℝ))) := by
    rw [swap3]
    refine le_trans (b := 𝔼 i, 𝔼 k, (1 / (n:ℝ) + (1 / (n:ℝ) +
      ((𝔼 y, (𝔼 x, pairs u (r i) (r k) x y)^2) + 1 / (n:ℝ))))) ?_ ?_
    · refine avg_le fun i => ?_
      rw [swap3]
      exact avg_le fun k => grid_bound qr (NeZero.pos n) (pairs u (r i) (r k))
        (flipped (pairs (flipped v) (r i) (r k)))
        (fun _ _ => prod_bound (bu ..) (bu ..)) (fun _ _ => prod_bound (bv ..) (bv ..)) (g r)
    · simp only [expect_add_distrib,Fintype.expect_const]
      exact le_rfl
  refine (avg_le step).trans ?_
  simp only [expect_add_distrib,Fintype.expect_const]
  have key := sample_means qr u bu hu
  simp only [div_eq_mul_inv] at key ⊢
  linarith only [key]

end TruthMines.Results.NaiveCorners
