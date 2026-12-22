import CasselsTorsionRefinementMapsScratch
import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Primary

open CategoryTheory Rep
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

set_option autoImplicit false
noncomputable section

namespace CasselsTorsionKummerTransitionScratch

open CasselsTorsionRefinementMapsScratch

variable {G : Type} [Group G] (A : Rep ℤ G)

/-- Multiplication from the actual upper torsion to the actual lower
torsion in the same Mathlib representation category. -/
def torsionProjection (r n N : ℕ) (h : r*n = N) :
    repTorsion A N ⟶ repTorsion A n := by
  letI : Module ℤ (↥(multiplicationKernel A N)) := (multiplicationKernel A N).module
  letI : Module ℤ (↥(multiplicationKernel A n)) := (multiplicationKernel A n).module
  let f : (↥(multiplicationKernel A N)) →ₗ[ℤ] A :=
    (repMultiplication A r).hom.toLinearMap.comp (repTorsionInclusion A N).hom.toLinearMap
  refine Rep.ofHom ⟨f.codRestrict _ ?_, fun g => LinearMap.ext fun x => ?_⟩
  · intro x
    change n • (r • (x.val : A)) = 0
    rw [← mul_smul, Nat.mul_comm, h]
    exact x.prop
  · apply Subtype.ext
    change r • (A.ρ g x.val) = A.ρ g (r • x.val)
    rw [map_nsmul]

/-- The diagram with right arrow the identity. It is different from
the inclusion diagram with middle arrow the identity. -/
def projectionShortLevelHom (r n N : ℕ) (h : r*n = N) :
    multiplicationSequence A N ⟶ multiplicationSequence A n where
  τ₁ := torsionProjection A r n N h
  τ₂ := repMultiplication A r
  τ₃ := 𝟙 A
  comm₁₂ := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    rfl
  comm₂₃ := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    change n • (r • x) = N • x
    rw [← mul_smul,Nat.mul_comm,h]

/-- The genuine Kummer cocycle represented by an indicated division
point. This is merely the actual pointwise connecting-map formula. -/
def kummerAt (m : ℕ) (P : A) (hP : ∀ g : G, A.ρ g P = P)
    (Q : A) (hQ : m • Q = P) (g : G) : repTorsion A m :=
  ⟨A.ρ g Q - Q,by
    change m • (A.ρ g Q - Q) = 0
    rw [nsmul_sub,← map_nsmul,hQ,hP,sub_self]⟩

theorem kummerAt_cocycle (m : ℕ) (P : A) (hP : ∀ g : G, A.ρ g P = P)
    (Q : A) (hQ : m • Q = P) (g h : G) :
    kummerAt A m P hP Q hQ (g*h) = kummerAt A m P hP Q hQ g +
      (repTorsion A m).ρ g (kummerAt A m P hP Q hQ h) := by
  apply Subtype.ext
  change A.ρ (g*h) Q - Q = A.ρ g Q - Q + A.ρ g (A.ρ h Q - Q)
  rw [map_mul]
  change A.ρ g (A.ρ h Q) - Q = A.ρ g Q - Q + A.ρ g (A.ρ h Q - Q)
  rw [map_sub]
  abel

theorem kummerAt_locallyConstant [TopologicalSpace G]
    (hOrbit : ∀ Q : A, IsLocallyConstant (fun g : G => A.ρ g Q))
    (m : ℕ) (P : A) (hP : ∀ g : G, A.ρ g P = P)
    (Q : A) (hQ : m • Q = P) : IsLocallyConstant (kummerAt A m P hP Q hQ) :=
  IsLocallyConstant.desc _ Subtype.val ((hOrbit Q).comp (fun a => a-Q)) Subtype.val_injective

/-- Projection of compatible division points gives *equal cocycles*,
not just equal classes after mapping to the full point group. This
applies to the actual local Galois actions without any chosen class representative. -/
theorem kummerAt_projection (r n N : ℕ) (h : r*n = N) (P : A)
    (hP : ∀ g : G, A.ρ g P = P) (Q : A) (hQ : N • Q = P)
    (hQ' : n • (r • Q) = P) (g : G) :
    (torsionProjection A r n N h).hom (kummerAt A N P hP Q hQ g) =
      kummerAt A n P hP (r • Q) hQ' g := by
  apply Subtype.ext
  change r • (A.ρ g Q - Q) = A.ρ g (r • Q) - r • Q
  rw [nsmul_sub,map_nsmul]

open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith

section NumberField

variable {F : IntermediateField ℚ ℂ} [NumberField F]

/-- The comparison at arbitrary levels on the native continuous
Kummer class of an actual rational point. This does not replace the
primary inclusion diagram already present in Core. -/
theorem pointKummer_projection (W : WeierstrassCurve F) [W.IsElliptic]
    (r n N : ℕ) (h : r*n = N) (hn : n ≠ 0) (hN : N ≠ 0) (P : BasePoints W) :
    nativeCoeffMap (torsionProjection (pointRep W) r n N h) (pointKummerMap W N hN P) =
      pointKummerMap W n hn P := by
  let A := pointRep W
  let φ := projectionShortLevelHom A r n N h
  let X := multiplicationSequence A N
  let Y := multiplicationSequence A n
  have hX : X.ShortExact :=
    multiplicationSequence_shortExact A N (point_nsmul_surjective W N hN)
  have hY : Y.ShortExact :=
    multiplicationSequence_shortExact A n (point_nsmul_surjective W n hn)
  have hA := locallyConstant_pointOrbit W
  have hTS := repTorsion_locallyConstant A N hA
  have hTT := repTorsion_locallyConstant A n hA
  change nativeCoeffMap φ.τ₁ (nativeConnecting hX hTS hA (basePointsEquivInvariants W P)) =
    nativeConnecting hY hTT hA (basePointsEquivInvariants W P)
  rw [nativeConnecting_natural_int hX hY φ hTS hA hTT hA]
  rfl

end NumberField

#print axioms projectionShortLevelHom
#print axioms kummerAt_cocycle
#print axioms kummerAt_locallyConstant
#print axioms kummerAt_projection
#print axioms pointKummer_projection

end CasselsTorsionKummerTransitionScratch
