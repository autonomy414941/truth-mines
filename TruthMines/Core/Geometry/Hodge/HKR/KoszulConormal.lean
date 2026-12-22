module

public import TruthMines.Core.Geometry.Hodge.HKR.KoszulFunctoriality
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# The conormal module of an exact augmented Koszul chart

The comparison is formed from the actual covector and the actual quotient
`I / I²`. Exactness in degree one identifies its kernel on the generating
module after reduction. The result tracks changes of generators, as
needed to compare charts of a smooth diagonal.
-/

@[expose] public section

noncomputable section

open TruthMines.Core.Geometry.Hodge.PolynomialHKR.Koszul
open scoped TensorProduct

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

variable {A V W : Type u} [CommRing A] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W]

/-- The generating covector, codomain-restricted to its ideal. -/
def covectorIntoIdeal (I : Ideal A) (f : V →ₗ[A] A) (h : LinearMap.range f = I) :
    V →ₗ[A] I :=
  f.codRestrict I fun v => by
    rw [← h]
    exact LinearMap.mem_range_self f v

theorem covectorIntoIdeal_surjective (I : Ideal A) (f : V →ₗ[A] A)
    (h : LinearMap.range f = I) : Function.Surjective (covectorIntoIdeal I f h) := by
  intro x
  have hx : (x : A) ∈ LinearMap.range f := by rw [h]; exact x.2
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hx
  exact ⟨v, Subtype.ext hv⟩

/-- Send a generator to its class in the actual conormal module. -/
def covectorConormalMap (I : Ideal A) (f : V →ₗ[A] A) (h : LinearMap.range f = I) :
    V →ₗ[A] I.Cotangent :=
  I.toCotangent.comp (covectorIntoIdeal I f h)

/-- The degree-two Koszul differential on a pair of exterior generators,
with degree one identified with the generating module. -/
theorem oneEquiv_contract_pair (f : V →ₗ[A] A) (v : Fin 2 → V) :
    exteriorPower.oneEquiv A V (contract f 1 (exteriorPower.ιMulti A 2 v)) =
      f (v 0) • v 1 - f (v 1) • v 0 := by
  let e := exteriorPower.oneEquiv A V
  have he (x : V) : (e.symm x : ExteriorAlgebra A V) = ExteriorAlgebra.ι A x := by
    have hv : e.symm x = exteriorPower.ιMulti A 1 (fun _ => x) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (exteriorPower.oneEquiv_ιMulti (fun _ : Fin 1 => x)).symm
    rw [hv, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
    simp only [ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  change e (contract f 1 (exteriorPower.ιMulti A 2 v)) = _
  apply e.symm.injective
  rw [e.symm_apply_apply]
  apply Subtype.ext
  rw [he, contract_coe, exteriorPower.ιMulti_apply_coe]
  simp [ExteriorAlgebra.ιMulti_succ_apply, ambientContract_mul]
  change f (v 0) • ExteriorAlgebra.ι A (v 1) -
      ExteriorAlgebra.ι A (v 0) * algebraMap A (ExteriorAlgebra A V) (f (v 1)) =
    f (v 0) • ExteriorAlgebra.ι A (v 1) - f (v 1) • ExteriorAlgebra.ι A (v 0)
  rw [← Algebra.commutes (f (v 1)) (ExteriorAlgebra.ι A (v 0)),
    ← Algebra.smul_def (f (v 1)) (ExteriorAlgebra.ι A (v 0))]

theorem range_contract_one_le (I : Ideal A) (f : V →ₗ[A] A) (h : LinearMap.range f ≤ I) :
    LinearMap.range ((exteriorPower.oneEquiv A V).toLinearMap.comp (contract f 1)) ≤
      (I • ⊤ : Submodule A V) := by
  let l := (exteriorPower.oneEquiv A V).toLinearMap.comp (contract f 1)
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A 2)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ => l y ∈ (I • ⊤ : Submodule A V))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    change exteriorPower.oneEquiv A V (contract f 1 (exteriorPower.ιMulti A 2 v)) ∈ _
    rw [oneEquiv_contract_pair]
    exact Submodule.sub_mem _
      (Submodule.smul_mem_smul (h (LinearMap.mem_range_self f (v 0))) Submodule.mem_top)
      (Submodule.smul_mem_smul (h (LinearMap.mem_range_self f (v 1))) Submodule.mem_top)
  · simpa only [map_zero] using (I • ⊤ : Submodule A V).zero_mem
  · intro x y _ _ hx hy
    simpa only [map_add] using (I • ⊤ : Submodule A V).add_mem hx hy
  · intro a x _ hx
    simpa only [map_smul] using (I • ⊤ : Submodule A V).smul_mem a hx

/-- In exterior degree one the first differential is the defining
covector, under the actual zero- and one-degree equivalences. -/
theorem zeroEquiv_contract_one (f : V →ₗ[A] A) (x : ⋀[A]^1 V) :
    exteriorPower.zeroEquiv A V (contract f 0 x) = f (exteriorPower.oneEquiv A V x) := by
  have h :
      (exteriorPower.zeroEquiv A V).toLinearMap.comp (contract f 0) =
        f.comp (exteriorPower.oneEquiv A V).toLinearMap := by
    apply exteriorPower.linearMap_ext
    ext v
    change exteriorPower.zeroEquiv A V (contract f 0 (exteriorPower.ιMulti A 1 v)) =
      f (exteriorPower.oneEquiv A V (exteriorPower.ιMulti A 1 v))
    have hv : contract f 0 (exteriorPower.ιMulti A 1 v) =
        f (v 0) • exteriorPower.ιMulti A 0 (Fin.elim0 : Fin 0 → V) := by
      apply Subtype.ext
      simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply, Algebra.smul_def]
    rw [hv, map_smul, exteriorPower.zeroEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti,
      smul_eq_mul, mul_one]
  exact LinearMap.congr_fun h x

/-- Exactness at the degree-one term of the actual Koszul complex
ensures that the relations among the generators lie in their ideal
multiple. -/
theorem ker_covector_le_of_exact (I : Ideal A) (f : V →ₗ[A] A) (h : LinearMap.range f ≤ I)
    (hex : Function.Exact (contract f 1) (contract f 0)) :
    LinearMap.ker f ≤ (I • ⊤ : Submodule A V) := by
  intro x hx
  let e := exteriorPower.oneEquiv A V
  have h0 : contract f 0 (e.symm x) = 0 := by
    apply (exteriorPower.zeroEquiv A V).injective
    rw [zeroEquiv_contract_one, map_zero]
    change f (e (e.symm x)) = 0
    rw [e.apply_symm_apply]
    exact LinearMap.mem_ker.mp hx
  obtain ⟨z, hz⟩ := (hex (e.symm x)).mp h0
  apply range_contract_one_le I f h
  exact ⟨z, by
    change e (contract f 1 z) = x
    rw [hz, e.apply_symm_apply]⟩

/-- If the degree-one relations lie in the ideal multiple, the
generating map induces precisely the conormal quotient. -/
theorem ker_covectorConormalMap (I : Ideal A) (f : V →ₗ[A] A)
    (h : LinearMap.range f = I) (hker : LinearMap.ker f ≤ (I • ⊤ : Submodule A V)) :
    LinearMap.ker (covectorConormalMap I f h) = (I • ⊤ : Submodule A V) := by
  let g := covectorIntoIdeal I f h
  have hg : Function.Surjective g := covectorIntoIdeal_surjective I f h
  have hmap : (I • ⊤ : Submodule A V).map g = (I • ⊤ : Submodule A I) := by
    rw [Submodule.map_smul'' I ⊤ g, Submodule.map_top, LinearMap.range_eq_top.mpr hg]
  have hmem (x : V) :
      x ∈ LinearMap.ker (covectorConormalMap I f h) ↔ g x ∈ (I • ⊤ : Submodule A I) := by
    change g x ∈ LinearMap.ker I.toCotangent ↔ _
    rw [Ideal.toCotangent, Submodule.ker_mkQ]
  ext x : 1
  rw [hmem, ← hmap]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have he : f x = f y := congrArg Subtype.val hyx.symm
    have hxy : x - y ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, he, sub_self]
    rw [← sub_add_cancel x y]
    exact Submodule.add_mem _ (hker hxy) hy
  · intro hx
    exact Submodule.mem_map_of_mem hx

/-- The conormal module, computed by reducing the generating module
of a Koszul complex with exact augmentation in degree one. -/
def covectorConormalEquiv (I : Ideal A) (f : V →ₗ[A] A)
    (h : LinearMap.range f = I) (hker : LinearMap.ker f ≤ (I • ⊤ : Submodule A V)) :
    (V ⧸ (I • ⊤ : Submodule A V)) ≃ₗ[A] I.Cotangent :=
  (Submodule.quotEquivOfEq _ _ (ker_covectorConormalMap I f h hker).symm).trans
    ((covectorConormalMap I f h).quotKerEquivOfSurjective
      (I.toCotangent_surjective.comp (covectorIntoIdeal_surjective I f h)))

@[simp] theorem covectorConormalEquiv_mk (I : Ideal A) (f : V →ₗ[A] A)
    (h : LinearMap.range f = I) (hker : LinearMap.ker f ≤ (I • ⊤ : Submodule A V)) (x : V) :
    covectorConormalEquiv I f h hker (Submodule.Quotient.mk x) = covectorConormalMap I f h x := rfl

/-- The generating maps of a comparison descend to the same actual
conormal classes when the underlying covectors commute. -/
theorem covectorConormalMap_comp (I : Ideal A) (f : V →ₗ[A] A) (g : W →ₗ[A] A)
    (hf : LinearMap.range f = I) (hg : LinearMap.range g = I)
    (m : V →ₗ[A] W) (hm : g.comp m = f) :
    (covectorConormalMap I g hg).comp m = covectorConormalMap I f hf := by
  apply LinearMap.ext
  intro x
  change I.toCotangent (covectorIntoIdeal I g hg (m x)) =
    I.toCotangent (covectorIntoIdeal I f hf x)
  congr 1
  apply Subtype.ext
  exact LinearMap.congr_fun hm x

/-- The degree-one base change of the generating module, as a module
over the actual diagonal quotient. -/
def covectorBaseChangeConormalEquiv (I : Ideal A) (f : V →ₗ[A] A)
    (h : LinearMap.range f = I) (hker : LinearMap.ker f ≤ (I • ⊤ : Submodule A V)) :
    (A ⧸ I) ⊗[A] V ≃ₗ[A ⧸ I] I.Cotangent := by
  let e := (TensorProduct.quotTensorEquivQuotSMul V I).trans
    (covectorConormalEquiv I f h hker)
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro r x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  change e (algebraMap A (A ⧸ I) a • x) = algebraMap A (A ⧸ I) a • e x
  simpa only [algebraMap_smul] using e.map_smul a x

@[simp] theorem covectorBaseChangeConormalEquiv_one_tmul
    (I : Ideal A) (f : V →ₗ[A] A) (h : LinearMap.range f = I)
    (hker : LinearMap.ker f ≤ (I • ⊤ : Submodule A V)) (x : V) :
    covectorBaseChangeConormalEquiv I f h hker ((1 : A ⧸ I) ⊗ₜ[A] x) =
      covectorConormalMap I f h x := by
  change covectorConormalEquiv I f h hker
    (TensorProduct.quotTensorEquivQuotSMul V I (1 ⊗ₜ[A] x)) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, covectorConormalEquiv_mk]

end TruthMines.Core.Geometry.Hodge.Hochschild
