/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.RingTheory.FiniteNormalization.CoordinateCover
public import TruthMines.Core.RingTheory.FiniteNormalization.SeparatingOverring

/-! # Recovering a fixed finite list of rational-function coefficients by Frobenius
Both the new polynomial ring and its field of fractions are concrete, and the
new ring remains finite over the old one when the set of variables is finite. -/
@[expose] public noncomputable section
open Algebra Function MvPolynomial
namespace TruthMines.Core.RingTheory.FiniteNormalization
variable {k k' σ : Type*} [Field k] [Field k'] [Algebra k k']

def fractionRootCover {q : ℕ} (hq : 0 < q) :
    FractionRing (MvPolynomial σ k) →+* FractionRing (MvPolynomial σ k') :=
  IsFractionRing.lift
    (g := (algebraMap (MvPolynomial σ k') (FractionRing (MvPolynomial σ k'))).comp (polynomialRootCover (σ := σ) (k := k) (k' := k') q))
    ((IsFractionRing.injective (MvPolynomial σ k') (FractionRing (MvPolynomial σ k'))).comp (polynomialRootCover_injective (k := k) (k' := k') (σ := σ) hq))

@[simp] theorem fractionRootCover_map {q : ℕ} (hq : 0 < q) (f : MvPolynomial σ k) :
    fractionRootCover (σ := σ) (k := k) (k' := k') hq (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) f) =
      algebraMap (MvPolynomial σ k') (FractionRing (MvPolynomial σ k')) (polynomialRootCover q f) :=
  IsFractionRing.lift_algebraMap _ _

/-- Any prescribed finite list of rational functions over an arbitrary
imperfect field gets actual q-th roots after a finite extension of constants
and the same q-th root of each independent coordinate. -/
theorem finite_fraction_root_cover (Ω : Type*) [Field Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    (p e : ℕ) [ExpChar k p] [ExpChar Ω p] [PerfectRing Ω p]
    (S : Finset (FractionRing (MvPolynomial σ k))) :
    ∃ T : IntermediateField k Ω, FiniteDimensional k T ∧
      ∀ z ∈ S, ∃ y : FractionRing (MvPolynomial σ T),
        y^(p^e) = fractionRootCover (k' := T) (pow_pos (expChar_pos k p) e) z := by
  classical
  let R := MvPolynomial σ k
  let K := FractionRing R
  choose a b hb hab using (fun z : K ↦ IsFractionRing.div_surjective (A := R) z)
  let P := S.image a ∪ S.image b
  let C := P.biUnion (fun f : R ↦ f.support.image f.coeff)
  obtain ⟨T,hT,ht⟩ := finite_constant_root_extension k Ω p e C
  have : ExpChar T p := expChar_of_injective_algebraMap (algebraMap k T).injective p
  let R' := MvPolynomial σ T
  let K' := FractionRing R'
  let q := p^e
  have hq : 0 < q := pow_pos (expChar_pos k p) _
  have roots (f : R) (hf : f ∈ P) : ∃ g : R', g^q = polynomialRootCover q f := by
    apply polynomialRootCover_has_root p e
    intro d
    by_cases hd : d ∈ f.support
    · apply ht; exact Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩
    · exact ⟨0,by rw [MvPolynomial.notMem_support_iff.mp hd,map_zero,zero_pow hq.ne']⟩
  refine ⟨T,hT,fun z hz ↦ ?_⟩
  obtain ⟨g,hg⟩ := roots (a z) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  obtain ⟨h,hh⟩ := roots (b z) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
  refine ⟨algebraMap R' K' g/algebraMap R' K' h,?_⟩
  change (_ / _) ^ q = fractionRootCover hq z
  rw [←hab z,map_div₀,fractionRootCover_map,fractionRootCover_map,div_pow,
    ←map_pow,←map_pow,hg,hh]

end TruthMines.Core.RingTheory.FiniteNormalization
