module

public import TruthMines.Results.GeometricFractions.Agreement

/-!
# Finite products for the tails

Normalize each digit matrix by 1+t. Its leading entry is then one
and the resulting pairs have constant terms (1,0) at every depth.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

variable {K I : Type} [Field K]

structure Pattern (I K : Type) [Field K] where
  q : ℕ → ℕ
  grow : ∀ n, 2 ≤ q n
  t : ℕ → I → K
  unit : ∀ n i, 1 + t n i ≠ 0

def lower (t : K) := (1-t)/(1+t)

namespace Pattern

variable (b : Pattern I K)

theorem pos (n : ℕ) : 0 < b.q n := lt_of_lt_of_le (by decide : 0 < 2) (b.grow n)

def pair : ℕ → ℕ → I → K[X] × K[X]
  | 0, _, _ => (1,0)
  | k+1, n, i =>
    let p := pair k (n+1) i
    let t := b.t n i
    (Polynomial.expand K (b.q n) (p.1 + Polynomial.C (slope t) * p.2),
      Polynomial.X * Polynomial.expand K (b.q n)
        (Polynomial.C (-slope t) * p.1 + Polynomial.C (lower t) * p.2))

def h (k n : ℕ) (i : I) : K⟦X⟧ := (b.pair k n i).1
def g (k n : ℕ) (i : I) : K⟦X⟧ := (b.pair k n i).2

theorem h_step (k n : ℕ) (i : I) :
    b.h (k+1) n i = PowerSeries.expand (b.q n) (b.pos n).ne'
      (b.h k (n+1) i + PowerSeries.C (slope (b.t n i)) * b.g k (n+1) i) := by
  rw [h,pair]
  simp only [coe_expand (b.pos n),Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C]
  rfl

theorem g_step (k n : ℕ) (i : I) :
    b.g (k+1) n i = PowerSeries.X * PowerSeries.expand (b.q n) (b.pos n).ne'
      (PowerSeries.C (-slope (b.t n i)) * b.h k (n+1) i +
        PowerSeries.C (lower (b.t n i)) * b.g k (n+1) i) := by
  rw [g,pair]
  simp only [Polynomial.coe_mul,Polynomial.coe_X,coe_expand (b.pos n),Polynomial.coe_add,
    Polynomial.coe_C]
  rfl

@[simp] theorem g_zero (k n : ℕ) (i : I) : PowerSeries.constantCoeff (b.g k n i) = 0 := by
  cases k with
  | zero => simp [g,pair]
  | succ k => simp [g_step]

@[simp] theorem h_zero (k n : ℕ) (i : I) : PowerSeries.constantCoeff (b.h k n i) = 1 := by
  induction k generalizing n with
  | zero => simp [h,pair]
  | succ k ih => simp [h_step,ih]

theorem stable {k l : ℕ} (hkl : k ≤ l) (n : ℕ) (i : I) :
    Agree (k+1) (b.h k n i) (b.h l n i) ∧ Agree (k+1) (b.g k n i) (b.g l n i) := by
  induction k generalizing l n with
  | zero => simp [Agree.iff_coeff,PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k ih =>
    obtain _ | l := l
    · omega
    obtain ⟨hu,hv⟩ := ih (l := l) (by omega) (n+1)
    rw [h_step,h_step,g_step,g_step]
    exact ⟨(hu.add ((Agree.refl _ _).mul hv)).expand (b.grow n),
      (Agree.refl _ _).mul ((((Agree.refl _ _).mul hu).add
        ((Agree.refl _ _).mul hv)).expand (b.grow n))⟩

end Pattern

end TruthMines.GeometricFractions
