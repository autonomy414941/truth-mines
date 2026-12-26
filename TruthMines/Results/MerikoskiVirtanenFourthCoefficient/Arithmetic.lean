module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-! Exact arithmetic for the order-five counterexample. -/

@[expose] public section

open Matrix Polynomial BigOperators

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient

abbrev G := GaussianInt

def gi (r s : ℤ) : G := ⟨r, s⟩

def aZ : Fin 5 → G := ![gi 67 (-34), gi 33 (-46), gi 39 (-24), gi 71 6, gi (-40) 112]
def bZ : Fin 5 → G := ![gi 8 18, gi (-10) (-20), gi (-6) (-8), gi 6 (-8), gi 9 (-99)]

def vZ : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, -4, -4, -4, 0; 4, 1, -4, 4, 0; 4, 4, 1, -4, 0; 4, -4, 4, 1, 0; 0, 0, 0, 0, 7]

/-- The sum of the normal matrices after both spectra are multiplied by 49. -/
def sumZ : Matrix (Fin 5) (Fin 5) G :=
  !![gi 3131 (-2224), gi (-120) 152, gi 312 296, gi (-56) (-88), 0;
     gi (-120) 152, gi 1735 (-2242), gi 16 368, gi 288 464, 0;
     gi 312 296, gi 16 368, gi 1969 (-1344), gi 240 608, 0;
     gi (-56) (-88), gi 288 464, gi 240 608, gi 3357 126, 0;
     0, 0, 0, 0, gi (-1519) 637]

/-- Laplace expansion, executable in the kernel over the Gaussian integers. -/
def laplace : (n : ℕ) → Matrix (Fin n) (Fin n) G → G
  | 0, _ => 1
  | n+1, M => ∑ j : Fin (n+1), (-1)^(j : ℕ) * M 0 j *
      laplace n (M.submatrix Fin.succ j.succAbove)

theorem laplace_eq_det (n : ℕ) (M : Matrix (Fin n) (Fin n) G) :
    laplace n M = M.det := by
  induction n with
  | zero => simp [laplace]
  | succ n ih => simp only [laplace, Matrix.det_succ_row_zero, ih]

/-- A fourth-degree accurate centered difference with the exact leading-term
correction for a monic quintic. -/
private theorem quintic_difference {R : Type*} [CommRing R] (p : R[X])
    (hd : p.natDegree = 5) (hm : p.Monic) :
    12 * p.coeff 1 = 8 * (p.eval 1 - p.eval (-1)) - (p.eval 2 - p.eval (-2)) + 48 := by
  have h5 : p.coeff 5 = 1 := hd ▸ hm.coeff_natDegree
  have hv (t : R) : p.eval t = ∑ j ∈ Finset.range 6, p.coeff j * t^j := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp [hd, Polynomial.eval_finsetSum]
  rw [hv, hv, hv, hv]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h5]
  ring

private def atZ (t : G) : G := laplace 5 (Matrix.scalar (Fin 5) t - sumZ)

private theorem atZ_eq (t : G) : sumZ.charpoly.eval t = atZ t := by
  rw [Matrix.eval_charpoly, atZ, laplace_eq_det]

private theorem data1 : atZ 1 = gi (-127746829365012864) (-95306617065072000) := by decide
private theorem data2 : atZ (-1) = gi (-127785590203709152) (-95494937020927584) := by decide
private theorem data3 : atZ 2 = gi (-127727417056160155) (-95212372542177345) := by decide
private theorem data4 : atZ (-2) = gi (-127804938930644511) (-95589012088399473) := by decide

theorem sumZ_coeff : sumZ.charpoly.coeff 1 = gi 19380402923833 94160008385212 := by
  have h := quintic_difference sumZ.charpoly (by simp) sumZ.charpoly_monic
  simp only [atZ_eq, data1, data2, data3, data4] at h
  apply mul_left_cancel₀ (show (12 : G) ≠ 0 by decide)
  exact h.trans (by decide)

/-- A division-free expression for the fourth elementary symmetric function. -/
def fourthPoly {R : Type*} [CommRing R] (x0 x1 x2 x3 x4 : R) : R :=
    (x0*x1)*(x2*x3) + x4*((x0+x1)*(x2*x3)+(x0*x1)*(x2+x3))

def gain (i j k l m : Fin 5) : ℤ :=
  let z := fourthPoly (aZ 0+bZ i) (aZ 1+bZ j) (aZ 2+bZ k) (aZ 3+bZ l) (aZ 4+bZ m)
  (gi (-19) 15 * z).re

private def distinct (i j k l m : Fin 5) : Bool :=
  decide ([i,j,k,l,m].Nodup)

/-- All injective five-tuples are tested by ordinary kernel reduction. -/
private theorem allMatchings : ∀ i j k l m : Fin 5,
    distinct i j k l m = true → gain i j k l m ≤ -309144007 := by decide

theorem gain_perm (σ : Equiv.Perm (Fin 5)) :
    gain (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) ≤ -309144007 := by
  apply allMatchings
  simp [distinct]

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient
