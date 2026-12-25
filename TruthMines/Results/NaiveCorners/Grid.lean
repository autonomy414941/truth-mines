module

public import TruthMines.Results.NaiveCorners.Sampling
public import TruthMines.Results.NaiveCorners.Spectral
import Mathlib.Tactic.Group

/-! # A grid of translates for opposite shifts

An average in the column index precedes the first square. In the resulting
pair of columns, one relative shift is independent of the row index. The
other is a conjugate by the row element, independent of the final translate.
-/
@[expose] public section

noncomputable section
namespace TruthMines.Results.NaiveCorners
open Finset
open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] {n : ℕ} [NeZero n]
local notation "T" => Fin n → G

def grid (F H : G → G → ℝ) (a b : T) (g : G) : ℝ :=
  𝔼 i, 𝔼 j, 𝔼 x, 𝔼 y, F (a i * b j * g * x) y * H x (a i * b j * g * y)

def energy (F : G → G → ℝ) (a : T) (h : G) : ℝ :=
  𝔼 x, 𝔼 y, (𝔼 i, F (a i * h * (a i)⁻¹ * x) y)^2

private def twisted (F : G → G → ℝ) (t x y : G) : ℝ := F (t*x) (t⁻¹*y)

omit [NeZero n] in
private lemma grid_reindex (F H : G → G → ℝ) (a b : T) (g : G) :
    grid F H a b g =
    𝔼 i, 𝔼 x, 𝔼 y, H x y * 𝔼 j, twisted F (a i * b j * g) x y := by
  refine avg_eq fun i => ?_
  simp_rw [mul_expect]
  rw [swap3 (fun x y j => H x y * twisted F (a i*b j*g) x y)]
  refine avg_eq fun j => avg_eq fun x => Fintype.expect_equiv (Equiv.mulLeft (a i*b j*g))
    _ _ fun y => ?_
  change _ = H x (a i*b j*g*y) * F _ ((a i*b j*g)⁻¹ * (a i*b j*g*y))
  rw [inv_mul_cancel_left,mul_comm]

/-- The noncommutative cancellation behind the grid. -/
private lemma pair_reindex (F : G → G → ℝ) (a p q g : G) :
    (𝔼 x, 𝔼 y, twisted F (a*p*g) x y * twisted F (a*q*g) x y) =
    𝔼 x, 𝔼 y, F x y * F (a * (q*p⁻¹) * a⁻¹ * x) (g⁻¹ * q⁻¹ * p * g * y) := by
  refine Fintype.expect_equiv (Equiv.mulLeft (a*p*g)) _ _ fun x =>
    Fintype.expect_equiv (Equiv.mulLeft (a*p*g)⁻¹) _ _ fun y => ?_
  change F (a*p*g*x) ((a*p*g)⁻¹*y) * F (a*q*g*x) ((a*q*g)⁻¹*y) =
    F (a*p*g*x) ((a*p*g)⁻¹*y) *
    F (a*(q*p⁻¹)*a⁻¹*(a*p*g*x)) (g⁻¹*q⁻¹*p*g*((a*p*g)⁻¹*y))
  rw [show a*(q*p⁻¹)*a⁻¹*(a*p*g*x) = a*q*g*x by group,
    show g⁻¹*q⁻¹*p*g*((a*p*g)⁻¹*y) = (a*q*g)⁻¹*y by group]

omit [NeZero n] in
private lemma pair_bound (F : G → G → ℝ) (bf : ∀ x y, |F x y| ≤ 1) (a : T)
    (p q g : G) :
    (𝔼 i, 𝔼 x, 𝔼 y, twisted F (a i*p*g) x y * twisted F (a i*q*g) x y)^2 ≤
      energy F a (q*p⁻¹) := by
  simp_rw [pair_reindex]
  rw [← swap3 (fun x y i =>
    F x y * F (a i * (q*p⁻¹) * (a i)⁻¹ * x) (g⁻¹ * q⁻¹ * p * g * y))]
  simp_rw [← mul_expect]
  refine (contract F _ bf).trans (avg_le fun x => le_of_eq ?_)
  exact Fintype.expect_equiv (Equiv.mulLeft (g⁻¹*q⁻¹*p*g)) _ _ fun _ => rfl

lemma grid_fourth (F H : G → G → ℝ) (bf : ∀ x y, |F x y| ≤ 1)
    (bh : ∀ x y, |H x y| ≤ 1) (a b : T) (g : G) :
    (grid F H a b g ^ 2)^2 ≤ 𝔼 j, 𝔼 l, energy F a (b l * (b j)⁻¹) := by
  have one : grid F H a b g ^ 2 ≤
      𝔼 i, 𝔼 x, 𝔼 y, (𝔼 j, twisted F (a i * b j * g) x y)^2 := by
    rw [grid_reindex]
    exact (jensen _).trans (avg_le fun _ => contract H _ bh)
  refine (pow_le_pow_left₀ (sq_nonneg _) one 2).trans ?_
  let P (i j l : Fin n) (x y : G) :=
    twisted F (a i*b j*g) x y * twisted F (a i*b l*g) x y
  have exch (i) : (𝔼 x, 𝔼 y, (𝔼 j, twisted F (a i*b j*g) x y)^2) =
      𝔼 j, 𝔼 l, 𝔼 x, 𝔼 y, P i j l x y := by
    simp_rw [sq_avg]
    rw [swap3]
    exact avg_eq fun _ => swap3 ..
  simp_rw [exch]
  rw [← swap3 (fun j l i => 𝔼 x, 𝔼 y, P i j l x y)]
  exact (jensen _).trans (avg_le fun _ => (jensen _).trans
    (avg_le fun _ => pair_bound F bf a _ _ g))

variable {D : ℕ}

private lemma sample_energy (F : G → G → ℝ) (bf : ∀ x y, |F x y| ≤ 1) (h x y : G) :
    (𝔼 a : T, (𝔼 i, F (a i * h * (a i)⁻¹ * x) y)^2) ≤
      1 / (n:ℝ) + (𝔼 z : G, F (z*h*z⁻¹*x) y)^2 := by
  simp_rw [sq_avg]
  exact sample (fun z w => F (z*h*z⁻¹*x) y * F (w*h*w⁻¹*x) y)
    (by rw [← sq_avg]; positivity)
    (fun z => by rw [← sq]; exact square_bound (bf ..)) le_rfl

private lemma energy_bound (qr : Quasirandom G D) (pos : 0 < D)
    (F : G → G → ℝ) (bf : ∀ x y, |F x y| ≤ 1) :
    (𝔼 a : T, 𝔼 h, energy F a h) ≤
      1 / (n:ℝ) + ((𝔼 y, (𝔼 x, F x y)^2) + 1 / D) := by
  unfold energy
  rw [expect_comm]
  simp_rw [← swap3 (fun x y (a : T) => (𝔼 i, F (a i * _ * (a i)⁻¹ * x) y)^2)]
  refine (avg_le fun h => avg_le fun x => avg_le fun y =>
    sample_energy (n := n) F bf h x y).trans ?_
  simp_rw [expect_add_distrib,Fintype.expect_const]
  rw [swap3]
  refine add_le_add le_rfl ?_
  refine (avg_le fun y => conj_mix qr pos (fun x => F x y) (fun x => bf x y)).trans ?_
  rw [expect_add_distrib,Fintype.expect_const]

lemma grid_bound (qr : Quasirandom G D) (pos : 0 < D)
    (F H : G → G → ℝ) (bf : ∀ x y, |F x y| ≤ 1) (bh : ∀ x y, |H x y| ≤ 1)
    (g : T → T → G) :
    (𝔼 a, 𝔼 b, (grid F H a b (g a b) ^ 2)^2) ≤
      1 / (n:ℝ) + (1 / (n:ℝ) + ((𝔼 y, (𝔼 x, F x y)^2) + 1 / D)) := by
  have h (a : T) : (𝔼 b, (grid F H a b (g a b) ^ 2)^2) ≤
      1 / (n:ℝ) + 𝔼 x, energy F a x := by
    refine (avg_le fun b => grid_fourth F H bf bh a b (g a b)).trans ?_
    apply sample (fun p q => energy F a (q*p⁻¹)) (by unfold energy; positivity)
    · exact fun _ => bound fun _ => bound fun _ => square_bound (avg_abs fun _ => bf ..)
    · exact bound fun p => le_of_eq (avg_right p⁻¹ (energy F a))
  refine (avg_le h).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]
  exact add_le_add le_rfl (energy_bound qr pos F bf)

end TruthMines.Results.NaiveCorners
