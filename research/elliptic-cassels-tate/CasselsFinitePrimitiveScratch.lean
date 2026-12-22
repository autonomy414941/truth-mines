import CasselsFiniteDescentScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open CasselsFiniteNativeGlueScratch CasselsUnitInflationScratch
open CasselsNativeResidualScratch CasselsNativeCoboundaryScratch
open groupCohomology

set_option autoImplicit false

noncomputable section
namespace CasselsFinitePrimitiveScratch

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
  (h : (Place.fin w).comap (algebraMap K L) = Place.fin v)

local notation "Bv" => Place.Completion (Place.fin v)
local notation "Tw" => Place.Completion (Place.fin w)
local notation "Gv" => Field.absoluteGaloisGroup Bv

/-- Descent is checked as an equality of actual cochains. Unit values and
argument invariance allow descent with genuine finite completion coefficients. -/
theorem primitive_of_finite_unit_model
    (he : w.relE (algebraMap K L) = 1)
    (j : letI := Place.mapAlgebra _ h; Tw →ₐ[Bv] AlgebraicClosure Bv)
    (r : Gv → Gv → AbsoluteUnitTop Bv)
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
    ∃ a : Gv → AbsoluteUnitTop Bv, IsLocallyConstant a ∧
      ∀ s t : Gv, (AbsoluteUnitTop Bv).ρ s (a t) - a (s*t) + a s = r s t := by
  let := Place.mapAlgebra _ h
  let := Place.mapAlgebra_finite _ h
  let := Place.mapAlgebra_isGalois h
  let V := valuationUnitRep h
  let X := AbsoluteUnitTop Bv
  let q := restrictClosure Bv Tw j
  have hq := CasselsFiniteDescentScratch.restrict_surjective h j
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
  obtain ⟨u,hu,hdu⟩ := unramified_unit_cocycle_inflation h he j z
  refine ⟨u,hu,?_⟩
  intro s t
  exact (hdu s t).trans (hC s t)

#print axioms primitive_of_finite_unit_model

end CasselsFinitePrimitiveScratch
