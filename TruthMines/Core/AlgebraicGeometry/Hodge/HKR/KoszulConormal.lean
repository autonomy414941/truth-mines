module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulFunctoriality
public import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Conormal control from the first Koszul relations

The degree-two differential makes the relations among a positively exact
Koszul generating family lie in their ideal multiple. Degree zero and
degree one have their usual canonical scalar and generator identifications.
-/

@[expose] public section

noncomputable section

open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul
open scoped TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable {A V : Type u} [CommRing A] [AddCommGroup V] [Module A V]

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

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
