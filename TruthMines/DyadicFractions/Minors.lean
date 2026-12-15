module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Moving systems and maximal minors

A system is recorded by its columns, one for each input coordinate.
Replacing a column in a pivot minor gives a linear combination of
the original equations, with the pivot positions diagonalized.
These identities hold before and after specialization.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical

open Matrix

variable {V R : Type} [CommRing R] {r : ℕ}

abbrev SystemOf (V : Type) (r : ℕ) (R : Type) := V → Fin r → R

def square (H : SystemOf V r R) (c : Fin r → V) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => H (c j) i

def minor (H : SystemOf V r R) (c : Fin r → V) := (square H c).det

def Full (H : SystemOf V r R) := ∃ c, minor H c ≠ 0

def Null [Fintype V] (H : SystemOf V r R) (w : V → R) :=
  ∀ i, ∑ v, w v * H v i = 0

theorem minor_map {S : Type} [CommRing S] (f : R →+* S) (H : SystemOf V r R) (c : Fin r → V) :
    f (minor H c) = minor (fun v i => f (H v i)) c :=
  f.map_det (square H c)

variable {H : SystemOf V r R} {c : Fin r → V}

theorem minor_injective (h : minor H c ≠ 0) : Function.Injective c := by
  intro i j he
  by_contra hn
  exact h (Matrix.det_zero_of_column_eq hn (fun k => by simp [square,he]))

theorem minor_update (H : SystemOf V r R) (c : Fin r → V) (i : Fin r) (v : V) :
    minor H (Function.update c i v) = (square H c).cramer (H v) i := by
  rw [cramer_apply,minor]
  congr 1
  ext j k
  by_cases hk : k = i
  · subst k
    simp [square]
  · simp [square,hk]

theorem minor_pivot (H : SystemOf V r R) (c : Fin r → V) (i j : Fin r) :
    minor H (Function.update c i (c j)) = if i = j then minor H c else 0 := by
  by_cases h : i = j
  · subst i; simp
  · rw [ite_eq_right h,minor_update,cramer_apply]
    exact Matrix.det_updateCol_eq_zero (M := square H c) (Ne.symm h)

theorem minor_expand (H : SystemOf V r R) (c : Fin r → V) (v : V) (i : Fin r) :
    minor H c * H v i = ∑ j, H (c j) i * minor H (Function.update c j v) := by
  simp only [minor_update]
  exact (congrFun (Matrix.mulVec_cramer (square H c) (H v)) i).symm

variable [Fintype V] {w : V → R}

theorem Null.minors (h : Null H w) (c : Fin r → V) (i : Fin r) :
    ∑ v, w v * minor H (Function.update c i v) = 0 := by
  have he : ∑ v, w v • H v = 0 := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,h j]
  have hs := congrArg (square H c).cramer he
  rw [map_sum,map_zero] at hs
  simpa only [minor_update,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    using congrFun hs i

theorem null_of_minors [IsDomain R] (hc : minor H c ≠ 0)
    (h : ∀ i, ∑ v, w v * minor H (Function.update c i v) = 0) : Null H w := by
  intro i
  apply (mul_eq_zero.mp (show minor H c * (∑ v, w v * H v i) = 0 from ?_)).resolve_left hc
  simp only [Finset.mul_sum,mul_left_comm (minor H c) (w _),minor_expand]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => by simp only [mul_left_comm (w _) (H _ _),← mul_sum,h,mul_zero]

end TruthMines.DyadicFractions
