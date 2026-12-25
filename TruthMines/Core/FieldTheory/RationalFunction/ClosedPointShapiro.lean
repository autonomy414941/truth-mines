/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.ClosedPointCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousShapiro
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeEquivariantUnitTransport
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.IntegerCircleCohomology

/-! A finite closed-point permutation module is actual coinduction
from the open Galois stabilizer of one of its roots. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.FieldTheory.RationalFunction

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

local notation "Γ" => (Gal(L/K))

variable (c : ConjRootClass K L)

/-- Choose one actual root of the closed point's minimal polynomial. -/
def closedPointRoot : c.carrier := ⟨c.carrier_nonempty.choose,c.carrier_nonempty.choose_spec⟩

/-- The actual open subgroup fixing the chosen root. -/
def closedPointStabilizer : OpenSubgroup Γ :=
  ⟨MulAction.stabilizer Γ (closedPointRoot c).val,
    stabilizer_isOpen_of_isIntegral (closedPointRoot c).val⟩

local notation "S" => (closedPointStabilizer c)
local notation "Z" => (Rep.trivial IntRing0 S ℤ)
local notation "B" => (openCoinduced S Z)

private theorem stabilizer_smul (s : S) :
    (s.val : Γ) • closedPointRoot c = closedPointRoot c := Subtype.ext s.prop

theorem closedPoint_orbit_surj (b : c.carrier) :
    ∃ g : Γ, g⁻¹ • closedPointRoot c = b := by
  have he : minpoly K b.val = minpoly K (closedPointRoot c).val := by
    rw [← ConjRootClass.minpoly_mk, ← ConjRootClass.minpoly_mk,
      ConjRootClass.mem_carrier.mp b.prop, ConjRootClass.mem_carrier.mp (closedPointRoot c).prop]
  obtain ⟨g,hg⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 he
  refine ⟨g⁻¹, Subtype.ext ?_⟩
  change ((g⁻¹)⁻¹ : Γ) (closedPointRoot c).val = b.val
  simpa using hg

/-- The divisor function on a fiber gives a coinduced function by
evaluating at the inverse translate of its actual root. -/
def closedPointCoinducedMap : closedPointRep c ⟶ B :=
  Rep.ofHom {
    toLinearMap := {
      toFun d := ⟨fun g => (show c.carrier →₀ ℤ from d) (g⁻¹ • closedPointRoot c), by
        intro s g
        change (show c.carrier →₀ ℤ from d) (((s.val : Γ)*g)⁻¹ • closedPointRoot c) =
          (show c.carrier →₀ ℤ from d) (g⁻¹ • closedPointRoot c)
        have hs := stabilizer_smul c s⁻¹
        rw [mul_inv_rev, mul_smul]
        change (show c.carrier →₀ ℤ from d) (g⁻¹ • ((s⁻¹).val • closedPointRoot c)) = _
        rw [hs]⟩
      map_add' d e := rfl
      map_smul' r d := rfl }
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro d
      apply Subtype.ext
      funext x
      change (show c.carrier →₀ ℤ from (closedPointRep c).ρ g d) (x⁻¹ • closedPointRoot c) =
        (show c.carrier →₀ ℤ from d) ((x*g)⁻¹ • closedPointRoot c)
      have h : g • ((x*g)⁻¹ • closedPointRoot c) = x⁻¹ • closedPointRoot c := by
        rw [mul_inv_rev,mul_smul,smul_inv_smul]
      simpa only [h] using closedPointRep_apply c g (show c.carrier →₀ ℤ from d)
        ((x*g)⁻¹ • closedPointRoot c) }

theorem closedPointCoinducedMap_bijective :
    Function.Bijective (closedPointCoinducedMap c).hom := by
  classical
  refine ⟨?_,?_⟩
  · intro d e h
    apply Finsupp.ext
    intro b
    obtain ⟨g,hg⟩ := closedPoint_orbit_surj c b
    have hh := congrArg (fun f : B => f.val g) h
    change (show c.carrier →₀ ℤ from d) (g⁻¹ • closedPointRoot c) =
      (show c.carrier →₀ ℤ from e) (g⁻¹ • closedPointRoot c) at hh
    rwa [hg] at hh
  · intro f
    let chooseG (b : c.carrier) := (closedPoint_orbit_surj c b).choose
    have hchoose (b : c.carrier) :
        (chooseG b)⁻¹ • closedPointRoot c = b := (closedPoint_orbit_surj c b).choose_spec
    let d : c.carrier →₀ ℤ := Finsupp.equivFunOnFinite.symm (fun b => f.val (chooseG b))
    refine ⟨d,?_⟩
    apply Subtype.ext
    funext g
    change d (g⁻¹ • closedPointRoot c) = f.val g
    have hde := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
      (fun b : c.carrier => f.val (chooseG b))) (g⁻¹ • closedPointRoot c)
    change d (g⁻¹ • closedPointRoot c) = f.val (chooseG (g⁻¹ • closedPointRoot c)) at hde
    rw [hde]
    let h := chooseG (g⁻¹ • closedPointRoot c)
    have hh : h⁻¹ • closedPointRoot c = g⁻¹ • closedPointRoot c := hchoose _
    have hfix : (h*g⁻¹) • closedPointRoot c = closedPointRoot c := by
      rw [mul_smul, ← hh, smul_inv_smul]
    let s : S := ⟨h*g⁻¹, congrArg Subtype.val hfix⟩
    have hs := f.prop s g
    change f.val ((h*g⁻¹)*g) = f.val g at hs
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hs

/-- The actual finite divisor component equals the genuine coinduced module. -/
def closedPointCoinducedIso : closedPointRep c ≅ B := by
  let f := closedPointCoinducedMap c
  have h := closedPointCoinducedMap_bijective c
  letI : Mono f := (Rep.mono_iff_injective _).2 h.1
  letI : Epi f := (Rep.epi_iff_surjective _).2 h.2
  letI : IsIso f := isIso_of_mono_of_epi f
  exact asIso f

/-- The native all-degree Shapiro comparison for one actual closed point. -/
def closedPointShapiroEquiv (n : ℕ) :
    (continuousCohomology n (discreteTopRep (closedPointRep c)) : Type) ≃+
      (continuousCohomology n (discreteTopRep Z) : Type) := by
  let e := closedPointCoinducedIso c
  let F := tupleCoefficientFunctor (k := ULift.{0} ℤ) (G := Γ)
  let h := (homologyMapIso ((F).mapIso e) n).toLinearEquiv
  exact (nativeContinuousTupleCohomologyEquiv (closedPointRep c) n).toAddEquiv.trans
    (h.toAddEquiv.trans ((nativeContinuousTupleCohomologyEquiv B n).symm.toAddEquiv.trans
      (continuousShapiroEquiv S Z n).toAddEquiv))

/-- Shapiro's comparison is induced by the actual coefficient map,
followed by restriction and evaluation at the chosen root. -/
theorem closedPointShapiroEquiv_apply (n : ℕ)
    (x : continuousCohomology n (discreteTopRep (closedPointRep c))) :
    closedPointShapiroEquiv c n x =
      continuousShapiroEquiv S Z n
        (_root_.ContinuousCohomology.map (ContinuousMonoidHom.id Γ)
          (discreteTopHom (f := MonoidHom.id Γ) (closedPointCoinducedMap c)) n x) := by
  change continuousShapiroEquiv S Z n
    ((nativeContinuousTupleCohomologyEquiv B n).symm
      (homologyMap (tupleCoefficientMap (closedPointCoinducedMap c)) n
        (nativeContinuousTupleCohomologyEquiv (closedPointRep c) n x))) = _
  apply congrArg (continuousShapiroEquiv S Z n)
  apply (nativeContinuousTupleCohomologyEquiv B n).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (nativeContinuousTupleCohomologyEquiv_natural (closedPointCoinducedMap c) n x).symm

/-- The finite fiber is exactly the native coset set of the open
stabilizer. -/
def closedPointCosetEquiv : (Γ ⧸ (S).toSubgroup) ≃ c.carrier := by
  refine Equiv.ofBijective (fun q => (rightCosetSection S q)⁻¹ • closedPointRoot c) ⟨?_,?_⟩
  · intro q r h
    let x := rightCosetSection S q
    let y := rightCosetSection S r
    have hh : x⁻¹ • closedPointRoot c = y⁻¹ • closedPointRoot c := h
    have hs : x*y⁻¹ ∈ S := by
      change (x*y⁻¹) • (closedPointRoot c).val = (closedPointRoot c).val
      have h' : (x*y⁻¹) • closedPointRoot c = closedPointRoot c := by
        rw [mul_smul,← hh,smul_inv_smul]
      exact congrArg Subtype.val h'
    have hq := (rightCosetProjection_eq_iff S x y).2 hs
    simpa only [x,y,rightCosetProjection_section] using hq
  · intro b
    obtain ⟨g,hg⟩ := closedPoint_orbit_surj c b
    let q := rightCosetProjection S g
    let x := rightCosetSection S q
    refine ⟨q,?_⟩
    change x⁻¹ • closedPointRoot c = b
    have hq : rightCosetProjection S x = rightCosetProjection S g :=
      rightCosetProjection_section S q
    let s : S := ⟨x*g⁻¹,(rightCosetProjection_eq_iff S x g).1 hq⟩
    have hs : (s.val : Γ) • closedPointRoot c = closedPointRoot c := Subtype.ext s.prop
    change (x*g⁻¹) • closedPointRoot c = closedPointRoot c at hs
    calc
      x⁻¹ • closedPointRoot c = x⁻¹ • ((x*g⁻¹) • closedPointRoot c) := congrArg (fun y => x⁻¹ • y) hs.symm
      _ = g⁻¹ • closedPointRoot c := by rw [mul_smul,inv_smul_smul]
      _ = b := hg

/-- The actual order map at the chosen geometric root, equivariant
over its stabilizer. -/
def closedPointOrderMap :
    Rep.res (openSubgroupInclusion S).toMonoidHom (divisorRep K L) ⟶ Z :=
  ((Rep.resFunctor (openSubgroupInclusion S).toMonoidHom).map
    (closedPointProjection c ≫ closedPointCoinducedMap c)) ≫ openCoinducedEvaluation S Z

theorem closedPointOrderMap_apply (d : divisorRep K L) :
    (closedPointOrderMap c).hom d = (show L →₀ ℤ from d) (closedPointRoot c).val := by
  change (show c.carrier →₀ ℤ from (closedPointProjection c).hom d) ((1 : Γ)⁻¹ • closedPointRoot c) = _
  simp
  rfl

/-- Shapiro after the closed-point projection is exactly restriction
to the stabilizer followed by the order at its root. -/
theorem closedPointShapiroEquiv_projection (n : ℕ)
    (x : continuousCohomology n (discreteTopRep (divisorRep K L))) :
    closedPointShapiroEquiv c n (nativeDiscreteCohomologyMap (closedPointProjection c) n x) =
      _root_.ContinuousCohomology.map (openSubgroupInclusion S)
        (discreteTopHom (closedPointOrderMap c)) n x := by
  rw [closedPointShapiroEquiv_apply]
  change _root_.ContinuousCohomology.map (openSubgroupInclusion S)
    (discreteTopHom (openCoinducedEvaluation S Z)) n
      (nativeDiscreteCohomologyMap (closedPointCoinducedMap c) n
        (nativeDiscreteCohomologyMap (closedPointProjection c) n x)) = _
  rw [← nativeDiscreteCohomologyMap_comp_apply]
  let f := discreteTopHom (f := MonoidHom.id Γ) (X := divisorRep K L) (Y := B) (closedPointProjection c ≫ closedPointCoinducedMap c)
  let g := discreteTopHom (openCoinducedEvaluation S Z)
  have h := _root_.ContinuousCohomology.map_comp (ContinuousMonoidHom.id Γ)
    (openSubgroupInclusion S) f g n
  have h' : _root_.ContinuousCohomology.map ((ContinuousMonoidHom.id Γ).comp (openSubgroupInclusion S))
    ((TopRep.resFunctor (openSubgroupInclusion S).toMonoidHom).map f ≫ g) n =
      _root_.ContinuousCohomology.map (openSubgroupInclusion S) (discreteTopHom (closedPointOrderMap c)) n := by
    apply nativeCohomologyMap_congr
    · ext a; rfl
    · intro a; rfl
  exact congrArg (fun t => t x) (h.symm.trans h')

end TruthMines.Core.FieldTheory.RationalFunction
