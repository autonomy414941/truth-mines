import CasselsActualIdelePrimitiveFromOrbitsScratch
import CasselsNativeScalarLiftScratch

set_option autoImplicit false
noncomputable section

namespace CasselsScalarIdelePrimitiveScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsActualIdelePrimitiveFromOrbitsScratch CasselsActualIdeleSequenceScratch
open CasselsNativeUnitPrimitiveScratch CasselsNativeScalarLiftScratch
open CasselsScalarObstructionLiftScratch
open CategoryTheory Rep groupCohomology
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]
variable {A : Type} [CommGroup A] [MulDistribMulAction Gal(L/K) A]

/-- The actual idèle primitive for a scalar boundary, formed from
local equivariant evaluations on one representative in each place
orbit. Preserving only the finite set of boundary values suffices. -/
theorem exists_idele_primitive_from_local_evaluation
    (r : ∀ v : Place K, Place.Above (algebraMap K L) v)
    (b : ∀ v, A →* (r v).val.Completionˣ)
    (hStab : ∀ (v : Place K) (s : Gal(L/K)) (hs : s • (r v).val = (r v).val),
      ∀ a : A, Place.mapUnits (Place.stabilizer_comap ⟨s,hs⟩) (b v a) = b v (s • a))
    (i : Lˣ →* A) (hi : ∀ (g : Gal(L/K)) x, i (g • x) = g • i x)
    (hiLocal : ∀ (v : Place K) (x : Lˣ), b v (i x) = Idele.diag x (r v).val)
    (f : Gal(L/K) → Gal(L/K) → A)
    (u : Gal(L/K) → Gal(L/K) → Gal(L/K) → Lˣ)
    (hf : ∀ g h k, differential2 (MulDistribMulAction.toMulAut Gal(L/K) A) f g h k = i (u g h k)) :
    ∃ J : Gal(L/K) → Gal(L/K) → ideleRep K L,
      ∀ g h k, d₂ (action (ideleRep K L)) J g h k =
        (principalRepMap (K := K) (L := L)).hom (Additive.ofMul (u g h k)) := by
  let G := Gal(L/K)
  letI : Fintype G := AlgEquiv.fintype K L
  let S : Finset Lˣ := Finset.univ.image (fun p : G × G × G => u p.1 p.2.1 p.2.2)
  obtain ⟨e,he,heS⟩ := exists_idele_evaluation r b hStab i hi hiLocal S
  let J₀ (g h : G) := e (f g h)
  let P := MulDistribMulAction.toMulAut G (Idele L)
  have eP (g : G) (a : A) :
      e ((MulDistribMulAction.toMulAut G A) g a) = P g (e a) := he g a
  have hJ (g h k : G) : differential2 P J₀ g h k = Idele.diag (u g h k) := by
    change differential2 P (fun g h => e (f g h)) g h k = _
    rw [differential2_map (MulDistribMulAction.toMulAut G A) P e eP,hf]
    exact heS _ (Finset.mem_image.mpr ⟨(g,h,k),Finset.mem_univ _,rfl⟩)
  refine ⟨fun g h => Additive.ofMul (J₀ g h),fun g h k => ?_⟩
  have ha := congrArg Additive.ofMul (hJ g h k)
  change d₂ (action (ideleRep K L)) (fun g h => Additive.ofMul (J₀ g h)) g h k =
      Additive.ofMul (Idele.diag (u g h k))
  change Additive.ofMul (g • J₀ h k) - Additive.ofMul (J₀ (g*h) k) +
      Additive.ofMul (J₀ g (h*k)) - Additive.ofMul (J₀ g h) = _
  change Additive.ofMul ((g • J₀ h k) * (J₀ (g*h) k)⁻¹ * J₀ g (h*k) *
      (J₀ g h)⁻¹) = _ at ha
  simpa only [sub_eq_add_neg,ofMul_mul,ofMul_inv] using ha

#print axioms exists_idele_primitive_from_local_evaluation

end CasselsScalarIdelePrimitiveScratch
