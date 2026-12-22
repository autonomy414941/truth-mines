import CasselsUnramifiedPrereq

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open CasselsFiniteNativeGlueScratch CasselsUnitInflationScratch
open CasselsNativeResidualScratch CasselsNativeCoboundaryScratch
open groupCohomology

set_option autoImplicit false

noncomputable section
namespace CasselsFiniteDescentScratch

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
  (h : (Place.fin w).comap (algebraMap K L) = Place.fin v)

local notation "Bv" => Place.Completion (Place.fin v)
local notation "Tw" => Place.Completion (Place.fin w)
local notation "Gv" => Field.absoluteGaloisGroup Bv

theorem restrict_surjective (j : letI := Place.mapAlgebra _ h; Tw →ₐ[Bv] AlgebraicClosure Bv) :
    letI := Place.mapAlgebra _ h
    letI := Place.mapAlgebra_finite _ h
    letI := Place.mapAlgebra_isGalois h
    Function.Surjective (restrictClosure Bv Tw j) := by
  let := Place.mapAlgebra _ h
  let := Place.mapAlgebra_finite _ h
  let := Place.mapAlgebra_isGalois h
  let : Algebra Tw (AlgebraicClosure Bv) := j.toAlgebra
  let : IsScalarTower Bv Tw (AlgebraicClosure Bv) :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  exact AlgEquiv.restrictNormalHom_surjective (F := Bv) (K₁ := Tw) (E := AlgebraicClosure Bv)

/-- Descent is checked as an equality of actual cochains. Unit values and
argument invariance allow descent with genuine finite completion coefficients. -/
theorem zero_of_finite_unit_model
    (he : w.relE (algebraMap K L) = 1)
    (j : letI := Place.mapAlgebra _ h; Tw →ₐ[Bv] AlgebraicClosure Bv)
    (r : Gv → Gv → AbsoluteUnitTop Bv)
    (hr : IsLocallyConstant (fun p : Gv × Gv => r p.1 p.2))
    (hd : ∀ s t u : Gv, (AbsoluteUnitTop Bv).ρ s (r t u) - r (s*t) u
      + r s (t*u) - r s t = 0)
    (hv : letI := Place.mapAlgebra _ h
      ∀ s t : Gv, ∃ x : valuationUnits w,
      Additive.ofMul (Units.map j.toRingHom.toMonoidHom x.val) = r s t)
    (hf : letI := Place.mapAlgebra _ h
      letI := Place.mapAlgebra_finite _ h
      letI := Place.mapAlgebra_isGalois h
      let q := restrictClosure Bv Tw j
      ∀ s t s' t' : Gv, q s = q s' → q t = q t' → r s t = r s' t') :
    nativeAbsoluteUnitClass r hr hd = 0 := by
  let := Place.mapAlgebra _ h
  let := Place.mapAlgebra_finite _ h
  let := Place.mapAlgebra_isGalois h
  let V := valuationUnitRep h
  let X := AbsoluteUnitTop Bv
  let q := restrictClosure Bv Tw j
  have hq := restrict_surjective h j
  let φ : V →ₗ[ℤ] X :=
    ((Units.map j.toRingHom.toMonoidHom).comp (valuationUnits w).subtype).toAdditive.toIntLinearMap
  have hφi : Function.Injective φ := by
    intro a b hab
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    apply j.injective
    exact congrArg (fun y : X => (show Additive (AlgebraicClosure Bv)ˣ from y).toMul.val) hab
  have hφc (s : Gv) (a : V) : φ (V.ρ (q s) a) = X.ρ s (φ a) := by
    apply Additive.toMul.injective
    apply Units.ext
    let x : Tw := (show Additive (valuationUnits w) from a).toMul.val.val
    change j ((q s) x) = closureAut Bv s (j x)
    exact restrictClosure_commutes Bv Tw j s x
  let lift (s : Gal(Tw/Bv)) := (hq s).choose
  have hlift (s : Gal(Tw/Bv)) : q (lift s) = s := (hq s).choose_spec
  let C (p : Gal(Tw/Bv) × Gal(Tw/Bv)) : V :=
    Additive.ofMul (hv (lift p.1) (lift p.2)).choose
  have hC (s t : Gv) : φ (C (q s,q t)) = r s t := by
    exact ((hv (lift (q s)) (lift (q t))).choose_spec).trans
      (hf (lift (q s)) (lift (q t)) s t (hlift _) (hlift _))
  have hCz : C ∈ cocycles₂ V := by
    apply (mem_cocycles₂_def C).2
    intro s t u
    obtain ⟨a,rfl⟩ := hq s
    obtain ⟨b,rfl⟩ := hq t
    obtain ⟨c,rfl⟩ := hq u
    apply hφi
    rw [map_zero,map_sub,map_add,map_sub,hφc,hC,← map_mul,← map_mul,hC,hC,hC]
    exact hd a b c
  let z : cocycles₂ V := ⟨C,hCz⟩
  have hEq : unitInflatedCocycle h j z = r := funext fun s => funext fun t => hC s t
  have hcongr (a b : Gv → Gv → AbsoluteUnitTop Bv)
      (ha : IsLocallyConstant (fun p : Gv × Gv => a p.1 p.2))
      (hb : IsLocallyConstant (fun p : Gv × Gv => b p.1 p.2))
      (had : ∀ s t u : Gv, (AbsoluteUnitTop Bv).ρ s (a t u) - a (s*t) u
        + a s (t*u) - a s t = 0)
      (hbd : ∀ s t u : Gv, (AbsoluteUnitTop Bv).ρ s (b t u) - b (s*t) u
        + b s (t*u) - b s t = 0) (heq : a = b) :
      nativeAbsoluteUnitClass a ha had = nativeAbsoluteUnitClass b hb hbd := by
    cases heq
    rfl
  obtain ⟨hr',hd',h0⟩ := nativeInflatedUnit_eq_zero h he j z
  exact (hcongr _ _ hr' hr hd' hd hEq).symm.trans h0

#print axioms zero_of_finite_unit_model

end CasselsFiniteDescentScratch
