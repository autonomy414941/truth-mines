/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.SymmetricGrading
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-! # The scalar chart of the projective completion of a module

Dehomogenizing the symmetric algebra of M ⊕ R at its distinguished last
generator recovers Sym M, even for modules with torsion. No frame is chosen. -/
@[expose] public noncomputable section
open SymmetricAlgebra HomogeneousLocalization
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R M W : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W]
variable (e : W ≃ₗ[R] M × R)

def scalarCoordinate := ι R W (e.symm (0,1))

theorem scalarCoordinate_mem : scalarCoordinate e ∈ gradedPiece R W 1 := by
  simpa only [scalarCoordinate,gradedPiece,pow_one] using LinearMap.mem_range_self (ι R W) (e.symm (0,1))

/-- In the chart at the scalar summand, send its vector generator to one. -/
def scalarEvaluation : SymmetricAlgebra R W →ₐ[R] SymmetricAlgebra R M :=
  SymmetricAlgebra.lift ((((ι R M).comp (LinearMap.fst R M R)) +
    (Algebra.linearMap R _).comp (LinearMap.snd R M R)).comp e.toLinearMap)

@[simp] theorem scalarEvaluation_generator (w : W) :
    scalarEvaluation e (ι R W w) = ι R M (e w).1 + algebraMap R _ (e w).2 :=
  SymmetricAlgebra.lift_ι_apply _ _

@[simp] theorem scalarEvaluation_coordinate : scalarEvaluation e (scalarCoordinate e) = 1 := by
  simp [scalarCoordinate]

abbrev scalarChart := Away (gradedPiece R W) (scalarCoordinate e)

/-- Evaluate a degree-zero localized symmetric algebra when the selected
homogeneous generator maps to one in the target ring. -/
def chartAtOne {D : Type u} [CommRing D] (t : SymmetricAlgebra R W)
    (g : SymmetricAlgebra R W →+* D) (ht : g t = 1) : Away (gradedPiece R W) t →+* D :=
  (IsLocalization.Away.lift t (S := Localization.Away t) (g := g) (by rw [ht]; exact isUnit_one)).comp (algebraMap _ _)

theorem chartAtOne_mk {D : Type u} [CommRing D] (t : SymmetricAlgebra R W)
    (g : SymmetricAlgebra R W →+* D) (ht : g t = 1) (ht' : t ∈ gradedPiece R W 1)
    (n : ℕ) (p : SymmetricAlgebra R W) (hp : p ∈ gradedPiece R W (n • 1)) :
    chartAtOne t g ht (Away.mk _ ht' n p hp) = g p := by
  let L := Localization.Away t
  let F : L →+* D := IsLocalization.Away.lift t (g := g) (by rw [ht]; exact isUnit_one)
  let v : Submonoid.powers t := ⟨t^n,⟨n,rfl⟩⟩
  change F (Localization.mk p v) = _
  have h := congrArg F (IsLocalization.mk'_spec L p v)
  rw [map_mul] at h
  have hden : F (algebraMap (SymmetricAlgebra R W) L v) = 1 := by
    change IsLocalization.Away.lift t _ (algebraMap _ L (t^n)) = 1
    rw [IsLocalization.Away.lift_eq,map_pow,ht,one_pow]
  rw [hden,mul_one] at h
  rw [Localization.mk_eq_mk']
  exact h.trans (IsLocalization.Away.lift_eq _ _ _)

def scalarChartMap : scalarChart e →+* SymmetricAlgebra R M :=
  chartAtOne (scalarCoordinate e) (scalarEvaluation e).toRingHom (scalarEvaluation_coordinate e)

theorem scalarChartMap_mk (n : ℕ) (p : SymmetricAlgebra R W) (hp : p ∈ gradedPiece R W (n • 1)) :
    scalarChartMap e (Away.mk _ (scalarCoordinate_mem e) n p hp) = scalarEvaluation e p :=
  chartAtOne_mk _ _ _ _ n p hp

private theorem homogeneous_scale {S : Type*} [CommRing S] [Algebra R S]
    (f g : SymmetricAlgebra R W →ₐ[R] S) (u : S)
    (hg : ∀ w : W, f (ι R W w) = u*g (ι R W w))
    (n : ℕ) {p : SymmetricAlgebra R W} (hp : p ∈ gradedPiece R W n) :
    f p = u^n*g p := by
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add a b n ha hb ea eb => rw [map_add,map_add,ea,eb,mul_add]
  | mem_mul c hc n a ha ea =>
    obtain ⟨w,rfl⟩ := hc
    rw [map_mul,map_mul,hg,ea,pow_succ]
    ring

private theorem localized_num_eq_zero (n : ℕ) (p : SymmetricAlgebra R W)
    (hp : p ∈ gradedPiece R W n) (hz : scalarEvaluation e p = 0) :
    algebraMap _ (Localization.Away (scalarCoordinate e)) p = 0 := by
  let t := scalarCoordinate e
  let L := Localization.Away t
  let g := IsScalarTower.toAlgHom R (SymmetricAlgebra R W) L
  let u : L := IsLocalization.Away.invSelf (S := L) t
  have hut : g t*u = 1 := IsLocalization.Away.mul_invSelf t
  let I := e.symm.toLinearMap.comp (LinearMap.inl R M R)
  let f := SymmetricAlgebra.lift (u • (g.toLinearMap.comp ((ι R W).comp I)))
  have hf (w : W) : (f.comp (scalarEvaluation e)) (ι R W w) = u*g (ι R W w) := by
    let c := (e w).2
    have hw : w = I (e w).1 + c • e.symm (0,1) := by
      apply e.injective
      simp [I,c]
    rw [AlgHom.comp_apply,scalarEvaluation_generator,map_add,SymmetricAlgebra.lift_ι_apply,AlgHom.commutes]
    change u*g (ι R W (I (e w).1)) + algebraMap R L c = u*g (ι R W w)
    conv_rhs => rw [hw, map_add,map_add, map_smul,map_smul,Algebra.smul_def]
    change _ = u*(g (ι R W (I (e w).1)) + algebraMap R L c*g t)
    rw [mul_add,mul_left_comm u (algebraMap R L c),mul_comm u (g t),hut,mul_one]
  have h := homogeneous_scale (f.comp (scalarEvaluation e)) g u hf n hp
  have h0 : u^n*g p = 0 := h.symm.trans (by simp [hz])
  have h1 := congrArg (fun q : L ↦ (g t)^n*q) h0
  change g p = 0
  simpa only [←mul_assoc,←mul_pow,hut,one_pow,one_mul,mul_zero] using h1

theorem scalarChartMap_bijective : Function.Bijective (scalarChartMap e) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨n,p,hp,rfl⟩ := Away.mk_surjective _ (scalarCoordinate_mem e) z
    rw [scalarChartMap_mk] at hz
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk,HomogeneousLocalization.val_zero,Localization.mk_eq_mk',IsLocalization.mk'_eq_iff_eq_mul,zero_mul]
    exact localized_num_eq_zero e _ p hp hz
  · intro p
    change p ∈ (scalarChartMap e).range
    induction p using SymmetricAlgebra.induction with
    | algebraMap a =>
      refine ⟨Away.mk _ (scalarCoordinate_mem e) 0 (algebraMap R _ a) ?_,?_⟩
      · simp [gradedPiece]
      · rw [scalarChartMap_mk,AlgHom.commutes]
    | ι m =>
      refine ⟨Away.mk _ (scalarCoordinate_mem e) 1 (ι R W (e.symm (m,0))) ?_,?_⟩
      · simp [gradedPiece]
      · rw [scalarChartMap_mk,scalarEvaluation_generator]; simp
    | mul a b ha hb => exact mul_mem ha hb
    | add a b ha hb => exact add_mem ha hb

/-- Coordinate ring of the actual degree-zero localized Proj chart. -/
def scalarChartEquiv : scalarChart e ≃+* SymmetricAlgebra R M :=
  RingEquiv.ofBijective _ (scalarChartMap_bijective e)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
