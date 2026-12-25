/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.ClosedPointCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousShapiro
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
local instance : TopologicalSpace (ULift.{0} ℤ) := ⊥
local instance : DiscreteTopology (ULift.{0} ℤ) := ⟨rfl⟩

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

private theorem closedPoint_orbit_surj (b : c.carrier) :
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

end TruthMines.Core.FieldTheory.RationalFunction
