module

public import TruthMines.Results.LefschetzPrimitiveLifting.Operators
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.FieldTheory.Separable

/-!
# Adjoints and the algebra over the coefficient field

The grading gives a separable annihilating polynomial. The adjoint for
the possibly mixed-symmetry form preserves ordinary trace and squares
to the identity on even correspondences.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module Polynomial

variable {K U : Type*} [Field K] [CharZero K] [AddCommGroup U] [Module K U]
  [Module ℚ U] [IsScalarTower ℚ K U] {n : ℕ} {R : Subalgebra ℚ (End K U)}
  {h e ε : End K U} {D : End K (End K U)}

theorem rationalGrading.mem (hs : rationalGrading R h) : h ∈ R := by
  obtain ⟨I, p, hsum, hp⟩ := hs
  rw [← mul_one h, ← hsum, Finset.mul_sum]
  refine R.sum_mem fun i hi => ?_
  rw [(hp i hi).2.1, Int.cast_smul_eq_zsmul]
  exact R.zsmul_mem (hp i hi).1 _

theorem rationalGrading.semisimple (hs : rationalGrading R h) : h.IsSemisimple := by
  obtain ⟨I, p, hsum, hp⟩ := hs
  let g (i : ℤ) := X - C (i : K)
  have hd : (∏ i ∈ I, g i).Separable :=
    separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ he => Int.cast_injective he
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hd.squarefree
  rw [← mul_one (aeval h _), ← hsum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem g hi
  rw [hq, mul_comm, map_mul, mul_assoc, show g i = X - C (i : K) from rfl, map_sub,
    aeval_X, aeval_C, sub_mul, (hp i hi).2.1, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, sub_self, mul_zero]

/-- Adjoining the rational algebra produces exactly its coefficient span.
We use the image algebra, so no injectivity of base change is assumed. -/
def linearHull (R : Subalgebra ℚ (End K U)) : Subalgebra K (End K U) :=
  Algebra.adjoin K (R : Set (End K U))

theorem linearHull_span (R : Subalgebra ℚ (End K U)) :
    Submodule.span K (R : Set (End K U)) = (linearHull R).toSubmodule := by
  have hc : Submonoid.closure (R : Set (End K U)) = R.toSubmonoid :=
    R.toSubmonoid.closure_eq
  rw [linearHull, Algebra.adjoin_eq_span, hc]
  rfl

namespace Correspondences

variable (hr : Correspondences n R h e ε D)
include hr

theorem system : rationalSystem R (linearHull R) h e :=
  ⟨linearHull_span R, hr.rational, hr.grading.mem, hr.raising, hr.grading⟩

theorem unique (a b : End K U)
    (hb : ∀ B : LinearMap.BilinForm K U, B.Nondegenerate → (∀ v w, B w v = B (ε v) w) →
      (∀ c : End K U, IsAdjointPair B B c (D c)) → IsAdjointPair B B a b) :
    D a = b := by
  obtain ⟨B, hn, hs, hd⟩ := hr.form
  apply B.flip.isAdjointPair_unique_of_nondegenerate hn.flip a
  · exact fun x y => (hd a y x).symm
  · exact fun x y => (hb B hn hs hd y x).symm

theorem anti (a b : End K U) : D (a*b) = D b * D a :=
  hr.unique _ _ fun _ _ _ hd => (hd a).mul (hd b)

theorem unit : D 1 = 1 := hr.unique _ _ fun _ _ _ _ _ _ => rfl

theorem involutive {a : End K U} (ha : a ∈ R) : D (D a) = a := by
  refine hr.unique _ _ ?_
  intro B _ hs hd x y
  have he := LinearMap.congr_fun (hr.closure _ ha).2 y
  change ε (a y) = a (ε y) at he
  rw [hs y (D a x), ← hd a, ← he, ← hs]

theorem adjoint_trace [FiniteDimensional K U] (a : End K U) : trace K U (D a) = trace K U a := by
  obtain ⟨B, hn, _, hd⟩ := hr.form
  let L := B.toDual hn
  have hc : L.conj a = Module.Dual.transpose (D a) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := L.surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact LinearMap.ext (fun v => hd a x v)
  rw [← trace_transpose', ← hc, trace_conj']

theorem transpose [FiniteDimensional K U] : transposeOn R h e D :=
  ⟨hr.weight, hr.ample, fun a ha => ⟨(hr.closure _ ha).1, hr.involutive ha, hr.adjoint_trace a⟩,
    fun a _ b _ => hr.anti a b⟩

end Correspondences
end
end TruthMines.Results.LefschetzPrimitiveLifting
