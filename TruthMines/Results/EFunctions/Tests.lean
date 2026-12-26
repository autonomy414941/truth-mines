module

public import TruthMines.Results.EFunctions.Minors
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Testing a polynomial frame against power series

A determinant of tests is a linear form on the maximal minors. The
order comparison for invariant lines is consequently uniform in both
the polynomial frame and a nonsingular polynomial change of frame.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Finset

abbrev Test (I : Type) := (I → Poly) →ₗ[Poly] Series

variable {I J L : Type} [Fintype I] [Fintype J] [DecidableEq J]

def testRow (a : I → Series) : Test I where
  toFun x := ∑ i, x i • a i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

omit [Fintype I] in
def coord (i : I) : Test I := (Algebra.linearMap Poly Series).comp (LinearMap.proj i)

omit [Fintype I] in
lemma coord_apply (i : I) (x : I → Poly) : coord i x = (x i : Series) := rfl

omit [Fintype I] in
def testMat (f : L → Test I) (b : J → I → Poly) (u : J → L) : Matrix J J Series :=
  Matrix.of fun i j => f (u j) (b i)

omit [Fintype I] in
def testDet (f : L → Test I) (b : J → I → Poly) (u : J → L) := (testMat f b u).det

omit [Fintype I] in
theorem testDet_coord (b : J → I → Poly) (u : J → I) :
    testDet coord b u = (↑(minors b u) : Series) :=
  ((algebraMap Poly Series).map_det (minorMat b u)).symm

lemma testRow_apply (a : I → Series) (x : I → Poly) :
    testRow a x = ∑ i, algebraMap Poly Series (x i) * a i := rfl

lemma testRow_eq [DecidableEq I] (f : Test I) (x : I → Poly) :
    f x = testRow (fun i => f (Pi.single i 1)) x := by
  have he : x = ∑ i, x i • (Pi.single i (1 : Poly)) := by ext; simp [Pi.single_apply]
  conv => lhs; rw [he, map_sum]
  simp only [map_smul]
  rfl

theorem testDet_minor (f : L → Test I) (u : J → L) :
    ∃ F : Test (J → I), ∀ b : J → I → Poly, testDet f b u = F (minors b) := by
  classical
  refine ⟨testRow (fun t => ∏ j, f (u j) (Pi.single (t j) 1)), fun b => ?_⟩
  simp only [testDet, testMat, Matrix.det_apply', of_apply, testRow_eq (f _ ) (b _),
    testRow_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp only [minors, minorMat, Matrix.det_apply', of_apply, map_sum, map_mul, map_prod,
    map_intCast, sum_mul, mul_assoc]

omit [Fintype I] in
def mix (E : Matrix J J Poly) (b : J → I → Poly) (i : J) : I → Poly := ∑ t, E i t • b t

omit [Fintype I] in
lemma minors_mix (E : Matrix J J Poly) (b : J → I → Poly) (t : J → I) :
    minors (mix E b) t = E.det * minors b t := by
  rw [minors, minors, ← det_mul]
  congr 1
  ext i j : 1
  simp [minorMat, mix, Matrix.mul_apply]

omit [Fintype I] in
lemma testDet_mix (f : L → Test I) (E : Matrix J J Poly) (b : J → I → Poly) (u : J → L) :
    testDet f (mix E b) u = (E.det : Series) * testDet f b u := by
  change _ = algebraMap Poly Series E.det * _
  rw [testDet, testDet, RingHom.map_det, ← det_mul]
  congr 1
  ext i j : 1
  simp [testMat, mix, Matrix.mul_apply]
  simp [Algebra.smul_def]

theorem testDet_bound {g : Poly} (hg : g ≠ 0) (A : Matrix I I Poly)
    (f : L → Test I) (u : J → L) :
    ∃ B : ℕ, ∀ (b : J → I → Poly) (C : Matrix J J Poly),
      (∀ i, (Connection.coordinates g A).op (b i) = mix C b i) →
      ∀ (E : Matrix J J Poly), testDet f (mix E b) u ≠ 0 →
      ∀ t : J → I, minors (mix E b) t ≠ 0 →
        ord (testDet f (mix E b) u) ≤ (minors (mix E b) t).rootMultiplicity 0 + B := by
  classical
  obtain ⟨F,hF⟩ := testDet_minor f u
  obtain ⟨B,hB⟩ := (exterior g A J).order_le hg F
  refine ⟨B, fun b C h E hu t ht => ?_⟩
  rw [testDet_mix, hF] at hu
  rw [testDet_mix, hF, ← ord_poly ht, minors_mix]
  rw [minors_mix] at ht
  obtain ⟨he,hf⟩ := mul_ne_zero_iff.mp hu
  have hm : (↑(minors b t) : Series) ≠ 0 := mt Polynomial.coe_eq_zero_iff.mp
    (mul_ne_zero_iff.mp ht).2
  have hh : ord (F (minors b)) ≤ ord ↑(minors b t) + B :=
    hB _ (minors_invariant C h) hf (coord t) hm
  change _ ≤ ord (algebraMap Poly Series (E.det * minors b t)) + _
  rw [map_mul, ord_mul he hf]
  change _ ≤ ord ((E.det : Series) * ↑(minors b t)) + _
  rw [ord_mul he hm, add_assoc]
  exact Nat.add_le_add_left hh _

end TruthMines.EFunctions
