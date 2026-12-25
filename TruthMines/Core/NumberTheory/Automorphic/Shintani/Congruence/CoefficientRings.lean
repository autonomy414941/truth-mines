module

public import TruthMines.Core.NumberTheory.Arith.Local.Adic
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coefficient rings of principal congruence quotients

Lift an unramified residue basis to the integer ring and then
reduce it, together with the algebra automorphisms, at every level.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open IsLocalRing Module
open TruthMines.Core.NumberTheory.Arith.Local
open scoped TensorProduct

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

section

variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedAlgebra K L] [FiniteDimensional K L]

/-- A coefficientwise lift of a residue basis gives an actual integral
basis whenever the residue and field degrees are equal. -/
theorem exists_integer_basis_with_coe
    {ι : Type*} [Fintype ι] (b : Basis ι (res K) (res L)) (x : ι → integers L)
    (hx : ∀ i, residue _ (x i) = b i)
    (hd : Module.finrank (res K) (res L) = Module.finrank K L) :
    ∃ c : Basis ι (integers K) (integers L), ∀ i, c i = x i := by
  have hres : LinearIndependent (res K) (fun i ↦ residue _ (x i)) := by
    simpa only [hx] using b.linearIndependent
  have hfield := linearIndependent_of_res hres
  have hscalar : LinearIndependent (integers K) (fun i ↦ (x i : L)) :=
    hfield.restrict_scalars (fun a z h ↦ by
      apply Subtype.ext
      simpa only [smul_integers_apply, smul_eq_mul, mul_one] using h)
  let e := (IsScalarTower.toAlgHom (integers K) (integers L) L).toLinearMap
  have hind : LinearIndependent (integers K) x := hscalar.of_comp e
  have hcard : Fintype.card ι = Module.finrank K L :=
    (Module.finrank_eq_card_basis b).symm.trans hd
  have hspan : ⊤ ≤ Submodule.span (integers K) (Set.range x) := by
    intro y _
    obtain ⟨c, hc, -⟩ := exists_sum_int_of_res hres hcard y
    exact (Submodule.mem_span_range_iff_exists_fun (integers K)).mpr ⟨c, hc⟩
  exact ⟨Basis.mk hind hspan, Basis.mk_apply hind hspan⟩

end

section

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A basis of a finite free algebra descends to every extended ideal
quotient, without changing the chosen representatives. -/
def mappedIdealBasis (I : Ideal R) (b : Basis ι R S) :
    Basis ι (R ⧸ I) (S ⧸ I.map (algebraMap R S)) :=
  (b.baseChange (R ⧸ I)).map (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm.toLinearEquiv

@[simp]
theorem mappedIdealBasis_apply (I : Ideal R) (b : Basis ι R S) (i : ι) :
    mappedIdealBasis I b i = Ideal.Quotient.mk _ (b i) := by
  apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).injective
  simp [mappedIdealBasis]

variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [NormedField L]
  [IsUltrametricDist L] [NormedAlgebra K L] [FiniteDimensional K L]

/-- The quotient ideal is precisely the corresponding maximal-ideal
power in the extension, not just an arbitrary mapped ideal. -/
theorem map_maximalIdeal_pow_of_full_residue_degree
    (hd : Module.finrank (res K) (res L) = Module.finrank K L) (m : ℕ) :
    (maximalIdeal (integers K) ^ m).map (algebraMap (integers K) (integers L)) =
      maximalIdeal (integers L) ^ m := by
  rw [Ideal.map_pow, map_maximalIdeal_of_finrank_res_eq K L hd]

end

section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Every automorphism over the base induces the canonical compatible
automorphism over the corresponding coefficient quotient. -/
def quotientFrob (I : Ideal R) (σ : S ≃ₐ[R] S) :
    (S ⧸ I.map (algebraMap R S)) ≃ₐ[R ⧸ I] (S ⧸ I.map (algebraMap R S)) :=
  AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    (Ideal.quotientEquivAlg _ _ σ (by
      symm
      rw [Ideal.map_map]
      congr 1
      exact RingHom.ext σ.commutes))

@[simp]
theorem quotientFrob_mk (I : Ideal R) (σ : S ≃ₐ[R] S) (x : S) :
    quotientFrob I σ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (σ x) :=
  rfl

/-- Applying the quotient map to automorphisms preserves products. -/
def quotientFrobHom (I : Ideal R) :
    (S ≃ₐ[R] S) →* ((S ⧸ I.map (algebraMap R S)) ≃ₐ[R ⧸ I] (S ⧸ I.map (algebraMap R S))) where
  toFun := quotientFrob I
  map_one' := by
    ext x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_mul' σ τ := by
    ext x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

end

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
