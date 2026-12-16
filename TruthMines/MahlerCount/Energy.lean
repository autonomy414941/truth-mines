module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Finite coefficient energy and convolution
-/

@[expose] public section

noncomputable section
namespace TruthMines.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries


abbrev Series := PowerSeries ℂ

/-- The sum of squares up to and including degree `d`. -/
def energy (d : ℕ) (u : Series) : ℝ := ∑ k ∈ range (d+1), ‖coeff k u‖^2

theorem energy_nonneg (d : ℕ) (u : Series) : 0 ≤ energy d u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_mono {n d : ℕ} (h : n ≤ d) (u : Series) : energy n u ≤ energy d u :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) fun _ _ _ => sq_nonneg _

theorem coeff_sq_le_energy {n d : ℕ} (h : n ≤ d) (u : Series) :
    ‖coeff n u‖ ^ 2 ≤ energy d u :=
  single_le_sum (f := fun k => ‖coeff k u‖ ^ 2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le h))

theorem energy_sub (d : ℕ) (u v : Series) :
    energy d (u-v) ≤ 2 * energy d u + 2 * energy d v := by
  unfold energy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_sub]
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    (norm_sub_le (coeff k u) (coeff k v))
  nlinarith [sq_nonneg (‖coeff k u‖ - ‖coeff k v‖)]

theorem coeff_mul_bound {n d : ℕ} (hn : n ≤ d) (u v : Series) :
    ‖coeff n (u * v)‖^2 ≤ energy d u * energy d v := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i u * coeff j v)]
  calc
    _ ≤ (∑ k ∈ range (n+1), ‖coeff k u * coeff (n-k) v‖) ^ 2 := by
      gcongr; exact norm_sum_le _ _
    _ ≤ energy n u * energy n v := by
      simp_rw [norm_mul]
      have h := sum_mul_sq_le_sq_mul_sq (range (n+1)) (fun k => ‖coeff k u‖)
        (fun k => ‖coeff (n-k) v‖)
      have hr := sum_range_reflect (fun j => ‖coeff j v‖^2) (n+1)
      rw [Nat.add_sub_cancel] at hr
      rw [hr] at h
      exact h
    _ ≤ _ := mul_le_mul (energy_mono hn _) (energy_mono hn _) (energy_nonneg _ _)
      (energy_nonneg _ _)

theorem coeff_mul_le {n d : ℕ} (hn : n ≤ d) {u v : Series} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : energy d u ≤ a^2) (hv : energy d v ≤ b^2) :
    ‖coeff n (u*v)‖ ≤ a*b := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha hb)).mp
  rw [mul_pow]
  exact (coeff_mul_bound hn u v).trans (mul_le_mul hu hv (energy_nonneg _ _) (sq_nonneg _))

/-- Multiplication decreases the norm of every finite segment. -/
def Contractive (B : Series) : Prop := ∀ d v, energy d (B * v) ≤ energy d v

theorem Contractive.mul {B C : Series} (hb : Contractive B) (hc : Contractive C) :
    Contractive (B * C) := by
  intro d v
  rw [mul_assoc]
  exact (hb _ _).trans (hc _ _)

theorem Contractive.prod {ι : Type*} (s : Finset ι) (b : ι → Series)
    (hb : ∀ i ∈ s, Contractive (b i)) : Contractive (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => intro d v; simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hb i (mem_insert_self ..)).mul (ih fun j hj => hb j (mem_insert_of_mem hj))

theorem Contractive.energy_le {B : Series} (hb : Contractive B) (d : ℕ) :
    energy d B ≤ 1 := by
  simpa [energy, coeff_one, apply_ite (fun x : ℂ => ‖x‖), ite_pow] using hb d 1

theorem Contractive.coeff_le {B : Series} (hb : Contractive B) (n : ℕ) :
    ‖coeff n B‖ ≤ 1 := by
  have h := (coeff_sq_le_energy le_rfl B (n := n)).trans (hb.energy_le _)
  nlinarith

def euler (f : Series) : Series := X * derivative f

theorem coeff_euler (u : Series) (n : ℕ) : coeff n (euler u) = coeff n u * n := by
  cases n with
  | zero => simp [euler]
  | succ n => simp [euler, coeff_succ_X_mul, coeff_derivative]

theorem euler_mul (f g : Series) : euler (f*g) = f*euler g + g*euler f := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]
  ring

theorem Contractive.euler_le {B : Series} (hb : Contractive B) (d : ℕ) :
    energy d (euler B) ≤ (d : ℝ)^2 := by
  calc
    _ ≤ energy d B * (d : ℝ)^2 := by
      unfold energy
      rw [sum_mul]
      apply sum_le_sum
      intro k hk
      rw [coeff_euler, norm_mul, mul_pow, Complex.norm_natCast]
      gcongr
      exact Nat.le_of_lt_succ (mem_range.mp hk)
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (hb.energy_le _)

end TruthMines.MahlerCount
