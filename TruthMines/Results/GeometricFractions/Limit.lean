module

public import TruthMines.Results.GeometricFractions.FiniteTails

/-!
# Formal limits of the pairs of polynomials

Take the diagonal of the stabilized coefficients. The formal recursion
passes through this limit without any analytic convergence assumptions.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

variable {K I : Type} [Field K]

namespace Pattern

variable (b : Pattern I K)

def H (n : ℕ) (i : I) := PowerSeries.mk fun k => PowerSeries.coeff k (b.h k n i)
def G (n : ℕ) (i : I) := PowerSeries.mk fun k => PowerSeries.coeff k (b.g k n i)

theorem agree_h (k n : ℕ) (i : I) : Agree (k+1) (b.H n i) (b.h k n i) := by
  apply Agree.iff_coeff.mpr
  intro l hl
  rw [H,PowerSeries.coeff_mk]
  exact Agree.iff_coeff.mp (b.stable (Nat.le_of_lt_succ hl) n i).1 _ (by omega)

theorem agree_g (k n : ℕ) (i : I) : Agree (k+1) (b.G n i) (b.g k n i) := by
  apply Agree.iff_coeff.mpr
  intro l hl
  rw [G,PowerSeries.coeff_mk]
  exact Agree.iff_coeff.mp (b.stable (Nat.le_of_lt_succ hl) n i).2 _ (by omega)

@[simp] theorem H_zero (n : ℕ) (i : I) : PowerSeries.constantCoeff (b.H n i) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,H,PowerSeries.coeff_mk,
    PowerSeries.coeff_zero_eq_constantCoeff,h_zero]

@[simp] theorem G_zero (n : ℕ) (i : I) : PowerSeries.constantCoeff (b.G n i) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,G,PowerSeries.coeff_mk,
    PowerSeries.coeff_zero_eq_constantCoeff,g_zero]

def numerator (n : ℕ) (i : I) :=
  PowerSeries.C (-slope (b.t n i)) * b.H (n+1) i +
    PowerSeries.C (lower (b.t n i)) * b.G (n+1) i

def denominator (n : ℕ) (i : I) :=
  b.H (n+1) i + PowerSeries.C (slope (b.t n i)) * b.G (n+1) i

theorem H_step (n : ℕ) (i : I) :
    b.H n i = PowerSeries.expand (b.q n) (b.pos n).ne' (b.denominator n i) := by
  ext k
  rw [Agree.iff_coeff.mp (b.agree_h (k+1) n i) k (by omega),h_step]
  symm
  exact Agree.iff_coeff.mp (((b.agree_h k (n+1) i).add
    ((Agree.refl _ _).mul (b.agree_g k (n+1) i))).expand (b.grow n)) k (by omega)

theorem G_step (n : ℕ) (i : I) :
    b.G n i = PowerSeries.X * PowerSeries.expand (b.q n) (b.pos n).ne' (b.numerator n i) := by
  ext k
  rw [Agree.iff_coeff.mp (b.agree_g (k+1) n i) k (by omega),g_step]
  symm
  refine (Agree.iff_coeff (m := k+2)).mp ?_ k (by omega)
  exact (Agree.refl _ _).mul ((((Agree.refl _ _).mul (b.agree_h k (n+1) i)).add
    ((Agree.refl _ _).mul (b.agree_g k (n+1) i))).expand (b.grow n))

def y (n : ℕ) (i : I) := b.G n i * (b.H n i)⁻¹
def w (n : ℕ) (i : I) := b.numerator n i * (b.denominator n i)⁻¹

theorem H_mul (n : ℕ) (i : I) : b.H n i * b.y n i = b.G n i := by
  rw [y,mul_left_comm,PowerSeries.mul_inv_cancel _ (by simp),mul_one]

theorem D_mul (n : ℕ) (i : I) : b.denominator n i * b.w n i = b.numerator n i := by
  rw [w,mul_left_comm,PowerSeries.mul_inv_cancel _ (by simp [denominator]),mul_one]

theorem H_ne (n : ℕ) (i : I) : b.H n i ≠ 0 :=
  fun h => one_ne_zero ((b.H_zero n i).symm.trans (by rw [h,map_zero]))

theorem scale (n : ℕ) : b.y n = dilate (b.pos n) (b.w n) := by
  funext i
  apply mul_left_cancel₀ (b.H_ne n i)
  rw [H_mul,G_step,H_step,dilate,mul_left_comm,← map_mul,D_mul]


theorem change (n : ℕ) (i : I) :
    let A := Frame.step (PowerSeries.C (b.t n i))
    A.low (b.y (n+1) i) * b.w n i = A.high (b.y (n+1) i) := by
  let c := PowerSeries.C (b.t n i)
  have hs : (1+c) * PowerSeries.C (slope (b.t n i)) = c := by
    have hh := congrArg (PowerSeries.C (R := K)) (mul_div_cancel₀ (b.t n i) (b.unit n i))
    simpa only [slope,c,map_mul,map_add,map_one] using hh
  have ht : (1+c) * PowerSeries.C (lower (b.t n i)) = 1-c := by
    have hh := congrArg (PowerSeries.C (R := K)) (mul_div_cancel₀ (1-b.t n i) (b.unit n i))
    simpa only [lower,c,map_mul,map_add,map_one,map_sub] using hh
  have hD : b.H (n+1) i * (1+c+c*b.y (n+1) i) = (1+c) * b.denominator n i := by
    rw [denominator,mul_add,mul_add (1+c),mul_left_comm _ c,H_mul,← mul_assoc,hs,mul_comm _ (1+c)]
  have hN : b.H (n+1) i * (-c+(1-c)*b.y (n+1) i) = (1+c) * b.numerator n i := by
    rw [numerator,map_neg,mul_add,mul_add (1+c),mul_left_comm _ (1-c),H_mul,
      ← mul_assoc,← mul_assoc (1+c),mul_neg (1+c),hs,ht,mul_comm _ (-c)]
  apply mul_left_cancel₀ (b.H_ne (n+1) i)
  change b.H (n+1) i * ((1+c+c*b.y (n+1) i) * b.w n i) = _
  rw [← mul_assoc,hD,mul_assoc,D_mul]
  exact hN.symm

def orbit : Orbit I K :=
  ⟨b.q,b.grow,b.t,b.unit,b.y,b.w,b.scale,b.change⟩

end Pattern

end TruthMines.GeometricFractions
