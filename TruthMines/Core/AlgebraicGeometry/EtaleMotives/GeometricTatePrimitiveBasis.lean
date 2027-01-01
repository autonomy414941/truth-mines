module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricTateCohomology
public import TruthMines.Core.NumberTheory.PadicHodge.TatePrimitiveTower

/-!
# Existence of the geometric Tate comparison

Connect the genuine arithmetic primitive root tower to the genuine
geometric Tate coefficient sheaves, proving that the basis in the
cohomology comparison exists for every coefficient prime invertible
in the base field.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open TruthMines.Core.NumberTheory.PadicHodge

noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (l : ℕ) [Fact l.Prime] [NeZero (l : Ω)]

/-- The existing actual primitive Tate tower gives geometric base roots,
without any extra assumption on the separable closure. -/
def primitiveGeometricTateRoots (n : ℕ) : rootsOfUnity (l^n) Ω := by
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  exact (primitiveTateTower K Ω l (NeZero.ne (l : Ω))).val n

theorem primitiveGeometricTateRoots_primitive (n : ℕ) :
    IsPrimitiveRoot (primitiveGeometricTateRoots K Ω l n : Ωˣ) (l^n) := by
  let _ : IsSepClosed Ω := IsSepClosure.sep_closed K
  exact primitiveTateTower_primitive K Ω l (NeZero.ne (l : Ω)) n

/-- The arithmetic tower respects every power transition of the genuine
geometric coefficient system, not just adjacent stages. -/
theorem primitiveGeometricTateRoots_compatible (m n : ℕ) (h : m ≤ n) :
    rootsPowerOfEq (l^n) (l^m) (l^(n-m)) (tatePrimePowerSplit l m n h)
      (primitiveGeometricTateRoots K Ω l n) = primitiveGeometricTateRoots K Ω l m := by
  let _ : IsSepClosed Ω := IsSepClosure.sep_closed K
  let a := primitiveTateTower K Ω l (NeZero.ne (l : Ω))
  have hs (n : ℕ) :
      (primitiveGeometricTateRoots K Ω l (n+1) : Ωˣ)^l =
        (primitiveGeometricTateRoots K Ω l n : Ωˣ) := by
    change tateStageUnit K Ω l (n+1) (a.val (n+1))^l =
      tateStageUnit K Ω l n (a.val n)
    rw [← a.prop n]
    exact (tateTransition_apply K Ω l n _).symm
  apply Subtype.ext
  rw [rootsPowerOfEq_val]
  induction h with
  | refl => simp
  | @step n h ih =>
      have e : l^(n+1-m) = l*l^(n-m) := by rw [Nat.succ_sub h, pow_succ']
      calc
        _ = (primitiveGeometricTateRoots K Ω l (n+1) : Ωˣ)^(l*l^(n-m)) :=
          congrArg (fun j : ℕ => (primitiveGeometricTateRoots K Ω l (n+1) : Ωˣ)^j) e
        _ = ((primitiveGeometricTateRoots K Ω l (n+1) : Ωˣ)^l)^(l^(n-m)) := pow_mul _ _ _
        _ = _ := by rw [hs n, ih]

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
local notation "Yg" => geometricScheme K Ω f
local notation "p" => pullback.snd f (fieldSpecMap K Ω)

/-- A geometric integral Tate basis exists unconditionally in the
standard prime-to-characteristic setting. -/
def geometricIntegralTateBasis : adicCoeff ℤ_[l] Yg ≅ integralTateSheaf Yg l := by
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  exact integralGeometricTateIso p l (primitiveGeometricTateRoots K Ω l)
    (primitiveGeometricTateRoots_primitive K Ω l)
    (primitiveGeometricTateRoots_compatible K Ω l)

/-- A geometric rational Tate basis exists unconditionally in the
standard prime-to-characteristic setting. -/
def geometricRationalTateBasis : adicCoeff ℚ_[l] Yg ≅ rationalTateSheaf Yg l := by
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  exact rationalGeometricTateIso p l (primitiveGeometricTateRoots K Ω l)
    (primitiveGeometricTateRoots_primitive K Ω l)
    (primitiveGeometricTateRoots_compatible K Ω l)

/-- Integral Tate cohomology comparison with the actual Galois pullback,
without a user-supplied compatible primitive root tower. -/
theorem geometricIntegralTateBasis_galois (σ : Ω ≃ₐ[K] Ω) (n : ℕ)
    (x : (Yg).EllAdicCohomology l n) :
    integralTateCohomPullback (geometricAutomorphism K Ω f σ) l n
        (Sheaf.H.map (geometricIntegralTateBasis K Ω l f).hom n x) =
      Sheaf.H.map (geometricIntegralTateBasis K Ω l f).hom n
        ((geometricCyclotomicCharacter K Ω l σ).val •
          geometricCohomologyRepresentation K Ω f ℤ_[l] n σ x) := by
  let _ : IsSepClosed Ω := IsSepClosure.sep_closed K
  exact integralGeometricTateCohomology_galois K Ω f l (primitiveGeometricTateRoots K Ω l)
    (primitiveGeometricTateRoots_primitive K Ω l)
    (primitiveGeometricTateRoots_compatible K Ω l) σ n x

/-- Rational Tate cohomology comparison in every degree with no extra
basis assumption. -/
theorem geometricRationalTateBasis_galois (σ : Ω ≃ₐ[K] Ω) (n : ℕ)
    (x : RationalEllAdicCohomology Yg l n) :
    rationalTateCohomPullback (geometricAutomorphism K Ω f σ) l n
        (Sheaf.H.map (geometricRationalTateBasis K Ω l f).hom n x) =
      Sheaf.H.map (geometricRationalTateBasis K Ω l f).hom n
        (twistedGeometricCohomology K Ω f l n 1 σ x) := by
  let _ : IsSepClosed Ω := IsSepClosure.sep_closed K
  exact rationalGeometricTateCohomology_galois K Ω f l (primitiveGeometricTateRoots K Ω l)
    (primitiveGeometricTateRoots_primitive K Ω l)
    (primitiveGeometricTateRoots_compatible K Ω l) σ n x

/-- The existing twist-one invariant space is exactly the fixed classes
of the actual rational Tate coefficient cohomology under the
chosen primitive basis. -/
theorem geometricRationalTateBasis_invariant_iff (n : ℕ)
    (x : RationalEllAdicCohomology Yg l n) :
    x ∈ geometricTateInvariants K Ω f l n 1 ↔
      ∀ σ : Ω ≃ₐ[K] Ω,
        rationalTateCohomPullback (geometricAutomorphism K Ω f σ) l n
            (Sheaf.H.map (geometricRationalTateBasis K Ω l f).hom n x) =
          Sheaf.H.map (geometricRationalTateBasis K Ω l f).hom n x := by
  let _ : IsSepClosed Ω := IsSepClosure.sep_closed K
  exact geometricTateInvariant_iff K Ω f l (primitiveGeometricTateRoots K Ω l)
    (primitiveGeometricTateRoots_primitive K Ω l)
    (primitiveGeometricTateRoots_compatible K Ω l) n x

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
