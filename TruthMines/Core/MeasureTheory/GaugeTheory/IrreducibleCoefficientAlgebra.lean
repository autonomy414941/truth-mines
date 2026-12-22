module

public import TruthMines.Core.MeasureTheory.GaugeTheory.IrreducibleCoefficientSpan
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Products of irreducible coefficients

Tensor products give multiplicative closure of the span of irreducible
matrix coefficients. Ordinary matrix entries and their conjugates are
in this same span. These are the coefficients needed for the actual
link-coordinate words of the finite graph Haar model.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace Matrix TensorProduct

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

open RepCoeff

variable {G : Type*} [Group G] [TopologicalSpace G]

section UnitaryEntries
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (ρ : G →* Matrix.unitaryGroup I ℂ)

def euclideanMatrixRep : Representation ℂ G (EuclideanSpace ℂ I) :=
  (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun I ℂ).toBasis).toMonoidHom.comp
    ((Matrix.unitaryGroup I ℂ).subtype.comp ρ)

omit [TopologicalSpace G] in
theorem euclideanMatrixRep_apply (g : G) :
    euclideanMatrixRep ρ g = ((ρ g).1 : Matrix I I ℂ).toEuclideanLin :=
  rfl

omit [TopologicalSpace G] in
theorem euclideanMatrixRep_preservesInner : PreservesInner (euclideanMatrixRep ρ) := by
  intro g x y
  rw [euclideanMatrixRep_apply]
  let M : Matrix I I ℂ := (ρ g).1
  have hU : star M * M = 1 := (Matrix.mem_unitaryGroup_iff'.1 (ρ g).prop)
  have hL : M.toEuclideanLin.adjoint * M.toEuclideanLin = 1 := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun I ℂ).toBasis) M.conjTranspose *
      (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun I ℂ).toBasis) M = 1
    rw [← map_mul, ← Matrix.star_eq_conjTranspose, hU, map_one]
  calc
    ⟪M.toEuclideanLin x, M.toEuclideanLin y⟫_ℂ =
        ⟪x, (M.toEuclideanLin.adjoint * M.toEuclideanLin) y⟫_ℂ :=
      (LinearMap.adjoint_inner_right M.toEuclideanLin x (M.toEuclideanLin y)).symm
    _ = ⟪x, y⟫_ℂ := by rw [hL]; rfl

theorem euclideanMatrixRep_continuousOrbits (hc : Continuous ρ) :
    ContinuousOrbits (euclideanMatrixRep ρ) := by
  intro y
  let A : (I → I → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I) :=
    Matrix.toEuclideanLin.toLinearMap
  let F := ((LinearMap.applyₗ (R := ℂ) y).comp A).toContinuousLinearMap
  have hM : Continuous (fun g : G => ((ρ g).1 : I → I → ℂ)) := continuous_subtype_val.comp hc
  have h := F.continuous.comp hM
  exact h

def finiteMatrixEntry (hc : Continuous ρ) (i j : I) : C(G, ℂ) := by
  have hM : Continuous (fun g : G => (ρ g).1) := continuous_subtype_val.comp hc
  have hRow : Continuous (fun g : G => (ρ g).1 i) := (continuous_apply i).comp hM
  exact ⟨fun g => (ρ g).1 i j, (continuous_apply j).comp hRow⟩

theorem finiteMatrixEntry_eq_coefficient (hc : Continuous ρ) (i j : I) :
    finiteMatrixEntry ρ hc i j =
      coefficient (euclideanMatrixRep ρ) (euclideanMatrixRep_continuousOrbits ρ hc)
        (EuclideanSpace.basisFun I ℂ i) (EuclideanSpace.basisFun I ℂ j) := by
  ext g
  let b := EuclideanSpace.basisFun I ℂ
  change (ρ g).1 i j = ⟪b i, (euclideanMatrixRep ρ) g (b j)⟫_ℂ
  rw [← b.repr_apply_apply]
  change (ρ g).1 i j = b.toBasis.repr ((euclideanMatrixRep ρ) g (b j)) i
  have h := LinearMap.toMatrix_apply b.toBasis b.toBasis
    (Matrix.toLin b.toBasis b.toBasis ((ρ g).1 : Matrix I I ℂ)) i j
  rw [LinearMap.toMatrix_toLin] at h
  exact h

theorem finiteMatrixEntry_mem_irrepSpan (hc : Continuous ρ) (i j : I) :
    finiteMatrixEntry ρ hc i j ∈ irrepCoefficientSpan := by
  rw [finiteMatrixEntry_eq_coefficient]
  exact unitaryCoefficient_mem_irrepSpan _ (euclideanMatrixRep_preservesInner ρ) _ _ _

end UnitaryEntries

section Tensor
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (ρ : Representation ℂ G H) (σ : Representation ℂ G K)

omit [TopologicalSpace G] in
private theorem tensor_preservesInner (hρ : PreservesInner ρ) (hσ : PreservesInner σ) :
    PreservesInner (ρ.tprod σ) := by
  intro g x y
  exact TensorProduct.inner_map_map ((ρ g).isometryOfInner (hρ g))
    ((σ g).isometryOfInner (hσ g)) x y

private theorem tensor_continuousOrbits (hρ : ContinuousOrbits ρ) (hσ : ContinuousOrbits σ) :
    ContinuousOrbits (ρ.tprod σ) := by
  intro v
  refine TensorProduct.inductionOn
    (motive := fun z => Continuous (fun g : G => (ρ.tprod σ) g z)) v ?_ ?_
  · intro x y
    have ht : Continuous (fun z : H × K => z.1 ⊗ₜ[ℂ] z.2) := TensorProduct.continuous_tmul
    have h := ht.comp ((hρ x).prodMk (hσ y))
    convert h using 1
    funext g
    simp [Representation.tprod_apply]
  · intro x y hx hy
    convert hx.add hy using 1
    funext g
    simp [map_add]

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem unitaryCoefficients_mul_mem (hρ : PreservesInner ρ) (hσ : PreservesInner σ)
    (hcρ : ContinuousOrbits ρ) (hcσ : ContinuousOrbits σ) (x y : H) (u v : K) :
    coefficient ρ hcρ x y * coefficient σ hcσ u v ∈ irrepCoefficientSpan := by
  have h := unitaryCoefficient_mem_irrepSpan (ρ.tprod σ) (tensor_preservesInner ρ σ hρ hσ)
    (tensor_continuousOrbits ρ σ hcρ hcσ) (x ⊗ₜ[ℂ] u) (y ⊗ₜ[ℂ] v)
  convert h using 1
  ext g
  simp only [coefficient, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
    Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.inner_tmul]

end Tensor

theorem finiteMatrixEntries_mul_mem {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (ρ : G →* Matrix.unitaryGroup I ℂ) (σ : G →* Matrix.unitaryGroup J ℂ)
    (hρ : Continuous ρ) (hσ : Continuous σ) (i j : I) (k l : J) :
    finiteMatrixEntry ρ hρ i j * finiteMatrixEntry σ hσ k l ∈ irrepCoefficientSpan := by
  rw [finiteMatrixEntry_eq_coefficient, finiteMatrixEntry_eq_coefficient]
  exact unitaryCoefficients_mul_mem _ _ (euclideanMatrixRep_preservesInner ρ)
    (euclideanMatrixRep_preservesInner σ) _ _ _ _ _ _

section Conjugate
variable {I : Type*} [Fintype I] [DecidableEq I]

def conjugateMatrixRep (ρ : G →* Matrix.unitaryGroup I ℂ) : G →* Matrix.unitaryGroup I ℂ where
  toFun g := Matrix.UnitaryGroup.map_star (ρ g)
  map_one' := by
    apply Subtype.ext
    change ((ρ 1).1 : Matrix I I ℂ).map (starRingEnd ℂ) = 1
    rw [map_one, Submonoid.coe_one, Matrix.map_one] <;> simp
  map_mul' g h := by
    apply Subtype.ext
    change ((ρ (g*h)).1 : Matrix I I ℂ).map (starRingEnd ℂ) =
      ((ρ g).1 : Matrix I I ℂ).map (starRingEnd ℂ) *
        ((ρ h).1 : Matrix I I ℂ).map (starRingEnd ℂ)
    rw [map_mul, Submonoid.coe_mul, Matrix.map_mul]

theorem conjugateMatrixRep_continuous (ρ : G →* Matrix.unitaryGroup I ℂ)
    (hρ : Continuous ρ) : Continuous (conjugateMatrixRep ρ) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun g : G => star ((ρ g).1 i j)
  exact continuous_star.comp (finiteMatrixEntry ρ hρ i j).continuous

theorem star_finiteMatrixEntry_mem_irrepSpan (ρ : G →* Matrix.unitaryGroup I ℂ)
    (hρ : Continuous ρ) (i j : I) :
    star (finiteMatrixEntry ρ hρ i j) ∈ irrepCoefficientSpan := by
  have h : star (finiteMatrixEntry ρ hρ i j) =
      finiteMatrixEntry (conjugateMatrixRep ρ) (conjugateMatrixRep_continuous ρ hρ) i j := by
    ext g
    rfl
  rw [h]
  exact finiteMatrixEntry_mem_irrepSpan _ _ _ _

end Conjugate

theorem one_mem_irrepCoefficientSpan : (1 : C(G, ℂ)) ∈ irrepCoefficientSpan := by
  let ρ : G →* Matrix.unitaryGroup (Fin 1) ℂ := 1
  have hρ : Continuous ρ := continuous_const
  have he : finiteMatrixEntry ρ hρ 0 0 = 1 := by
    ext g
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1
    simp
  rw [← he]
  exact finiteMatrixEntry_mem_irrepSpan ρ hρ 0 0

theorem mul_mem_irrepCoefficientSpan {f h : C(G, ℂ)}
    (hf : f ∈ irrepCoefficientSpan) (hh : h ∈ irrepCoefficientSpan) :
    f * h ∈ irrepCoefficientSpan := by
  refine Submodule.span_induction₂
    (p := fun x y _ _ => x * y ∈ irrepCoefficientSpan) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hh
  · rintro f' h' ⟨⟨a, i, j⟩, rfl⟩ ⟨⟨b, k, l⟩, rfl⟩
    have hm := finiteMatrixEntries_mul_mem
      a.representative.matrices b.representative.matrices
      a.representative.continuous_matrices b.representative.continuous_matrices i j k l
    have he :
        normalizedCoefficient a i j * normalizedCoefficient b k l =
          (irrepCoefficientScale a * irrepCoefficientScale b) •
            (finiteMatrixEntry a.representative.matrices a.representative.continuous_matrices i j *
             finiteMatrixEntry b.representative.matrices b.representative.continuous_matrices k l) := by
      ext g
      simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
        normalizedCoefficient_apply, finiteMatrixEntry, ContinuousMap.coe_mk]
      ring
    rw [he]
    exact Submodule.smul_mem _ _ hm
  · intro y _
    simpa only [zero_mul] using (irrepCoefficientSpan (G := G)).zero_mem
  · intro x _
    simpa only [mul_zero] using (irrepCoefficientSpan (G := G)).zero_mem
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  · intro r x y _ _ hxy
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hxy
  · intro r x y _ _ hxy
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hxy

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
