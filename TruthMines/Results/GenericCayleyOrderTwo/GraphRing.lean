module

public import TruthMines.Results.GenericCayleyOrderTwo.DividedSquare

/-! Actual Laplacians and their projected binary group-ring operators. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo

open scoped Classical BigOperators Matrix
open AddMonoidAlgebra

variable {R : Type*} [CommRing R]

/-- Coefficients of the actual convolution operator of a Laplacian. -/
def laplacianCoeff (R : Type*) [CommRing R] {d : ℕ} (q : Vertex d → ℕ) (y : Vertex d) : R :=
  (if y=0 then ∑ z, (q z : R) else 0) - (q y : R)

theorem ringLaplacian_coeff {d : ℕ} (w : Vertex d → ℕ) (y : Vertex d) :
    (ringLaplacian R w).coeff y = laplacianCoeff R w y := by
  classical
  simp only [ringLaplacian, laplacianCoeff, coeff_sum, Finsupp.finsetSum_apply, coeff_sub,
    Finsupp.sub_apply, coeff_single, Finsupp.single_apply, Finset.sum_sub_distrib]
  by_cases hy : y=0
  · subst y
    simp
  · simp [hy,Ne.symm hy]

@[simp] theorem ringLaplacian_aug {d : ℕ} (w : Vertex d → ℕ) :
    augment (ringLaplacian R w)=0 := by
  simp [ringLaplacian,map_sum]

theorem ringLaplacian_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {d : ℕ} (w : Vertex d → ℕ) :
    AddMonoidAlgebra.mapRingHom _ f (ringLaplacian R w)=ringLaplacian S w := by
  simp [ringLaplacian,map_sum,map_sub]

theorem ringLaplacian_eq_of_weights {d : ℕ} (w q : Vertex d → ℕ)
    (h : ∀ v≠0, (w v : R)=(q v : R)) :
    ringLaplacian R w=ringLaplacian R q := by
  unfold ringLaplacian
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v=0
  · simp [hv]
  · rw [h v hv]

/-- The matrix representing multiplication by the actual group algebra
element, in its vertex coefficient coordinates. -/
def convolutionMatrix {d : ℕ} (a : BRing R d) :
    Matrix (Vertex d) (Vertex d) R := fun y z => a.coeff (y+z)

theorem coeff_product {d : ℕ} (a b : BRing R d) (y : Vertex d) :
    (a*b).coeff y = ∑ v, a.coeff (y+v)*b.coeff v := by
  conv_lhs => rw [sum_coeff_single b]
  simp only [Finset.mul_sum,coeff_sum,Finsupp.finsetSum_apply,coeff_mul_single_apply]
  apply Finset.sum_congr rfl
  intro v _
  have hv : -v=v := by rw [neg_eq_iff_add_eq_zero]; exact add_self_zero v
  rw [hv]

theorem convolutionMatrix_action {d : ℕ} (a b : BRing R d) :
    coeffCoordinates (a*b) = convolutionMatrix a *ᵥ coeffCoordinates b := by
  ext y
  simp [convolutionMatrix,Matrix.mulVec,dotProduct,coeff_product]

theorem convolutionMatrix_laplacian {d : ℕ} (w : Vertex d → ℕ) :
    convolutionMatrix (ringLaplacian R w) = laplacian R w := by
  ext y z
  have he : y+z=0 ↔ y=z := by
    rw [add_eq_zero_iff_eq_neg,show -z=z from neg_eq_iff_add_eq_zero.mpr (add_self_zero z)]
  simp [convolutionMatrix,ringLaplacian_coeff,laplacianCoeff,laplacian,he]

theorem sum_split {A : Type*} [AddCommMonoid A] {d : ℕ}
    (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d) (a : Vertex (d+1) → A) :
    ∑ v, a v = ∑ y : Vertex d, (a (e.symm (0,y)) + a (e.symm (1,y))) := by
  have hF : (Finset.univ : Finset (ZMod 2)) = {0,1} := by decide
  calc
    _ = ∑ p : ZMod 2 × Vertex d, a (e.symm p) :=
      Fintype.sum_equiv e.toEquiv _ _ (by simp)
    _ = _ := by rw [Fintype.sum_prod_type_right]; simp [hF]

theorem ringLap_first {d : ℕ} (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d)
    (w : Vertex (d+1) → ℕ) :
    (binaryCoordinates R e (ringLaplacian R w)).1 =
      ringLaplacian R (projectedWeights e w) := by
  simp only [ringLaplacian,map_sum,map_sub,Prod.fst_sum,Prod.fst_sub,binaryCoordinates_single]
  rw [sum_split e]
  apply Finset.sum_congr rfl
  intro y _
  simp [projectedWeights,Nat.cast_add,AddMonoidAlgebra.single_add]
  abel

theorem ringLap_second {d : ℕ} (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d)
    (w : Vertex (d+1) → ℕ) :
    (binaryCoordinates R e (ringLaplacian R w)).2 =
      -∑ y : Vertex d, single y (w (e.symm (1,y)) : R) := by
  simp only [ringLaplacian,map_sum,map_sub,Prod.snd_sum,Prod.snd_sub,binaryCoordinates_single]
  rw [sum_split e,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  simp

theorem ringLap_second_aug {d : ℕ} (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d)
    (w : Vertex (d+1) → ℕ) :
    augment (binaryCoordinates R e (ringLaplacian R w)).2 =
      -(∑ y : Vertex d, (w (e.symm (1,y)) : R)) := by
  rw [ringLap_second]
  simp [map_sum]

theorem generator_sum_split {d : ℕ} (e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d)
    (w : Vertex (d+1) → ℕ) :
    e (generatorSum w) =
      (∑ y : Vertex d, (w (e.symm (1,y)) : ZMod 2),
        generatorSum (projectedWeights e w)) := by
  simp only [generatorSum,map_sum,map_smul]
  apply Prod.ext
  · rw [Prod.fst_sum,sum_split e]
    simp
  · rw [Prod.snd_sum,sum_split e]
    simp [projectedWeights,Nat.cast_add,add_smul]

theorem quadratic_ringLap_iff (d : ℕ) (w : Vertex d → ℕ) :
    quadratic (ZMod 2) d (ringLaplacian (ZMod 2) w) ↔ ¬generic w := by
  induction d with
  | zero =>
    have hz : generatorSum w=0 := Subsingleton.elim _ _
    simp [quadratic,generic,hz]
  | succ d ih =>
    change quadratic (ZMod 2) d (binaryCoordinates _ (coordinateSplit d)
      (ringLaplacian _ w)).1 ∧ augment (binaryCoordinates _ (coordinateSplit d)
      (ringLaplacian _ w)).2=0 ↔ ¬generic w
    rw [ringLap_first,ringLap_second_aug,ih]
    simp only [generic,not_not,neg_eq_zero]
    have h :
        generatorSum w=0 ↔ (coordinateSplit d) (generatorSum w)=0 := by
      rw [← map_zero (coordinateSplit d)]
      exact (coordinateSplit d).injective.eq_iff.symm
    rw [h,generator_sum_split]
    exact ⟨fun ⟨x,y⟩ => Prod.ext y x, fun h => ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩⟩

def weightsOfBinary {d : ℕ} (a : BRing (ZMod 2) d) (v : Vertex d) : ℕ :=
  if v=0 then 0 else (a.coeff v).val+2

theorem ringLap_weightsOfBinary {d : ℕ} (a : BRing (ZMod 2) d)
    (ha : augment a=0) : ringLaplacian (ZMod 2) (weightsOfBinary a)=a := by
  unfold ringLaplacian
  calc
    _ = ∑ v : Vertex d, (single 0 (a.coeff v)-single v (a.coeff v)) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v=0
      · simp [hv]
      · simp [weightsOfBinary,hv,Nat.cast_add,ZMod.natCast_zmod_val,show (2:ZMod 2)=0 by decide]
    _ = single 0 (∑ v, a.coeff v) - ∑ v, single v (a.coeff v) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      exact (map_sum (AddMonoidAlgebra.singleAddHom (R := ZMod 2) (0 : Vertex d)) _ _).symm
    _ = a := by
      rw [← augment_sum,ha,AddMonoidAlgebra.single_zero,← sum_coeff_single,zero_sub]
      have h2 : (2 : BRing (ZMod 2) d)=0 := two_zero_bring (by decide) d
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← two_mul,h2,zero_mul]

end TruthMines.Results.GenericCayleyOrderTwo
