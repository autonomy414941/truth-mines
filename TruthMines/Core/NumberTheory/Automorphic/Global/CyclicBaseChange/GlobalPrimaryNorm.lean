/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.LocalPrimaryHasse
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryLifting
import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
import TruthMines.Core.NumberTheory.Arith.Adele.Global
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Prime-degree local-global norm principle for GL(n)

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula*, I §1, Lemma 1.2 in prime cyclic degree. Actual local
norms at every place give the scalar norm condition at every primary
residue field via the Hasse norm theorem. The nonsemisimple powers are
then recovered by lifting across nilpotent ideals.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Polynomial Module Algebra IntermediateField
open scoped TensorProduct
open TruthMines.Core.LinearAlgebra.CyclicModules TruthMines.Core.LinearAlgebra.CyclicModules.Primary
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open MulAction
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryNorm
open PrimeDecomposition TensorNorm

variable {F E T M : Type} [Field F] [Field E] [Field T] [Field M]
  [NumberField F] [NumberField E] [NumberField T] [NumberField M]
  [Algebra F E] [Algebra F T] [Algebra F M] [Algebra E M] [Algebra T M]
  [IsScalarTower F E M] [IsScalarTower F T M]
  [IsGalois F E] [IsGalois T M]
variable {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
variable (p : β → F[X]) (k m : β → ℕ)
variable (e : (Σ i : Σ b,Fin (m b),Fin (primaryDegrees p k m i)) ≃ Fin n)
variable (hp : ∀ b, (p b).Monic ∧ Irreducible (p b))
variable (hk : ∀ b,0 < k b) (hinj : Function.Injective (fun b => (p b,k b)))

include hp hk hinj in
/-- Every primary root has a global scalar norm in the compositum, by
applying Hasse's theorem to the complete family of local norm witnesses. -/
theorem root_norm_in_compositum
    (hgen : Algebra.adjoin T (Set.range (algebraMap E M)) = ⊤)
    (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤) (hd : (Module.finrank F E).Prime)
    (u : GeneralLinearGroup (Fin n) F) (hu : u.val = primaryBlockMatrix p k m e)
    (hlocal : ∀ w : Place E, ∃ a : AdelicGL n E,
      adelicGLEval n w (twistedNorm (adelicGalois n σ) (orderOf σ) a) =
        adelicGLEval n w (rationalGL n E (GeneralLinearGroup.map (algebraMap F E) u)))
    (b : β) (z : Tˣ) (hz : (p b).eval₂ (algebraMap F T) z.val = 0) :
    ∃ y : Mˣ, Algebra.norm T y.val = z.val^m b := by
  classical
  let : IsCyclic Gal(E/F) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ,hσ⟩
  let : IsCyclic Gal(M/T) := isCyclic_of_injective _ (TensorCompositum.restrictAut_injective (F:=F) (E:=E) hgen)
  have he : z^m b ∈ (Units.map (Algebra.norm T) : Mˣ →* Tˣ).range := by
    apply (CFT.cyclic_norm_iff_every_local_norm (L:=M) (z^m b)).mpr
    intro v W hv
    rcases prime_decomposition (F:=F) (E:=E) hgen σ hσ hd W with hc | ⟨τ,hτ,hτgen,hord,hw⟩
    · exact norm_surjective_trivial_decomposition hv hc _
    · let := Place.mapAlgebra (algebraMap T M) hv
      let := Place.mapAlgebra_finite (algebraMap T M) hv
      let := Place.mapAlgebra_isGalois hv
      let : Algebra F v.Completion := ((algebraMap T v.Completion).comp (algebraMap F T)).toAlgebra
      let : IsScalarTower F T v.Completion := IsScalarTower.of_algebraMap_eq' rfl
      let : Algebra F W.Completion := ((algebraMap v.Completion W.Completion).comp
        (algebraMap F v.Completion)).toAlgebra
      let : IsScalarTower F v.Completion W.Completion := IsScalarTower.of_algebraMap_eq' rfl
      let r := algebraMap T v.Completion z.val
      obtain ⟨a,ha⟩ := hlocal (W.comap (algebraMap E M))
      obtain ⟨c,hc⟩ := completion_cyclic_norm_of_adelic σ n u hv τ hτ hord hw a ha
      let θ := Place.stabilizerEquiv hv τ
      have hθ : Subgroup.zpowers θ = ⊤ := completionGenerator hv τ hτgen
      have hr : (p b).eval₂ (algebraMap F v.Completion) r = 0 := by
        have he := congrArg (algebraMap T v.Completion) hz
        rw [Polynomial.hom_eval₂,map_zero] at he
        exact he
      have hm : ∃ c : PlaceGL n W,
          cyclicNorm θ n c = GeneralLinearGroup.map (algebraMap v.Completion W.Completion)
            (GeneralLinearGroup.map (algebraMap F v.Completion) u) := ⟨c,hc⟩
      obtain ⟨y,hy⟩ := local_primary_root_power_norm p k m e hp hk hinj θ hθ u hu hm b r hr
      refine ⟨y,Units.ext ?_⟩
      change Algebra.norm v.Completion y.val = algebraMap T v.Completion (z^m b).val
      rw [Units.val_pow_eq_pow_val,map_pow]
      exact hy
  obtain ⟨y,hy⟩ := he
  exact ⟨y,congrArg Units.val hy⟩

include hp hk hinj in
/-- The same global scalar norm condition in the true tensor algebra, with
no selected ambient field in the theorem's statement. -/
theorem root_tensor_norm (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ = ⊤)
    (hd : (Module.finrank F E).Prime)
    (u : GeneralLinearGroup (Fin n) F) (hu : u.val = primaryBlockMatrix p k m e)
    (hlocal : ∀ w : Place E, ∃ a : AdelicGL n E,
      adelicGLEval n w (twistedNorm (adelicGalois n σ) (orderOf σ) a) =
        adelicGLEval n w (rationalGL n E (GeneralLinearGroup.map (algebraMap F E) u)))
    (b : β) (z : Tˣ) (hz : (p b).eval₂ (algebraMap F T) z.val = 0) :
    ∃ y : (T ⊗[F] E)ˣ, Algebra.norm T y.val = z.val^m b := by
  classical
  let Ω := AlgebraicClosure F
  let jE : E →ₐ[F] Ω := IsAlgClosed.lift
  let jT : T →ₐ[F] Ω := IsAlgClosed.lift
  let E₀ := jE.fieldRange
  let T₀ := jT.fieldRange
  let M₀ := T₀ ⊔ E₀
  let : FiniteDimensional F E₀ := FiniteDimensional.of_surjective jE.equivFieldRange.toLinearMap jE.equivFieldRange.surjective
  let : FiniteDimensional F T₀ := FiniteDimensional.of_surjective jT.equivFieldRange.toLinearMap jT.equivFieldRange.surjective
  let : NumberField M₀ := NumberField.of_module_finite F M₀
  let iE : E →ₐ[F] M₀ := (IntermediateField.inclusion le_sup_right).comp jE.equivFieldRange.toAlgHom
  let iT : T →ₐ[F] M₀ := (IntermediateField.inclusion le_sup_left).comp jT.equivFieldRange.toAlgHom
  let : Algebra E M₀ := iE.toRingHom.toAlgebra
  let : Algebra T M₀ := iT.toRingHom.toAlgebra
  let : IsScalarTower F E M₀ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => (iE.commutes x).symm)
  let : IsScalarTower F T M₀ := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => (iT.commutes x).symm)
  have hA : (IsScalarTower.toAlgHom F E M₀).fieldRange = IntermediateField.restrict (le_sup_right : E₀ ≤ M₀) := by
    ext x
    rw [IntermediateField.mem_restrict]
    constructor
    · rintro ⟨y,rfl⟩
      exact (jE.equivFieldRange y).property
    · intro hx
      obtain ⟨y,hy⟩ := hx
      exact ⟨y,Subtype.ext hy⟩
  have hB : (IsScalarTower.toAlgHom F T M₀).fieldRange = IntermediateField.restrict (le_sup_left : T₀ ≤ M₀) := by
    ext x
    rw [IntermediateField.mem_restrict]
    constructor
    · rintro ⟨y,rfl⟩
      exact (jT.equivFieldRange y).property
    · intro hx
      obtain ⟨y,hy⟩ := hx
      exact ⟨y,Subtype.ext hy⟩
  have hAB : (IsScalarTower.toAlgHom F E M₀).fieldRange ⊔ (IsScalarTower.toAlgHom F T M₀).fieldRange = ⊤ := by
    rw [hA,hB]
    exact TensorCompositum.compositum_sup_base E₀ T₀
  let : IsGalois T M₀ := TensorCompositum.galois_of_fieldRange_sup hAB
  have hgen := TensorCompositum.generated_of_fieldRange_sup hAB
  obtain ⟨y,hy⟩ := root_norm_in_compositum p k m e hp hk hinj hgen σ hσ hd u hu hlocal b z hz
  let : IsCyclic Gal(E/F) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ,hσ⟩
  have hnorm : z^m b ∈ (Units.map (Algebra.norm T (S:=T ⊗[F] E))).range := by
    rw [TensorCompositum.tensorNorm_range_eq_compositum (F:=F) (E:=E) hgen]
    exact ⟨y,Units.ext hy⟩
  obtain ⟨x,hx⟩ := hnorm
  exact ⟨x,congrArg Units.val hx⟩

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryNorm
