import CasselsFinitePrimitiveScratch
import TruthMines.Core.NumberTheory.Arith.Adele.Ray

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open CasselsFiniteNativeGlueScratch CasselsUnitInflationScratch

set_option autoImplicit false
noncomputable section
namespace CasselsPlaceFinitePrimitiveScratch

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] {v : Place K} {w : Place L}
    {v₀ : FinPlace K} {w₀ : FinPlace L}

local notation "B" => Place.Completion v
local notation "T" => Place.Completion w
local notation "G" => Field.absoluteGaloisGroup B

/-- Parameterize the completions by actual places, instead of trying to
convert the full dependent cochain expression between two presentations. -/
theorem primitive_of_finite_place_models
    (ev : v = Place.fin v₀) (ew : w = Place.fin w₀)
    (h : w.comap (algebraMap K L) = v)
    (he : w₀.relE (algebraMap K L) = 1)
    (j : letI := Place.mapAlgebra _ h; T →ₐ[B] AlgebraicClosure B)
    (r : G → G → AbsoluteUnitTop B)
    (hd : ∀ s t u : G, (AbsoluteUnitTop B).ρ s (r t u) - r (s*t) u +
      r s (t*u) - r s t = 0)
    (hv : letI := Place.mapAlgebra _ h
      ∀ s t : G, ∃ x : w.subgroup,
      Additive.ofMul (Units.map j.toRingHom.toMonoidHom x.val) = r s t)
    (hf : letI := Place.mapAlgebra _ h
      letI := Place.mapAlgebra_finite _ h
      letI := Place.mapAlgebra_isGalois h
      let q := restrictClosure B T j
      ∀ s t s' t' : G, q s = q s' → q t = q t' → r s t = r s' t') :
    ∃ a : G → AbsoluteUnitTop B, IsLocallyConstant a ∧
      ∀ s t : G, (AbsoluteUnitTop B).ρ s (a t) - a (s*t) + a s = r s t := by
  subst ev
  subst ew
  let := Place.mapAlgebra _ h
  let := Place.mapAlgebra_finite _ h
  let := Place.mapAlgebra_isGalois h
  refine CasselsFinitePrimitiveScratch.primitive_of_finite_unit_model h he j r hd ?_ hf
  intro s t
  obtain ⟨x,hx⟩ := hv s t
  exact ⟨⟨x.val, Idele.mem_subgroup_ord.mpr x.prop⟩,hx⟩

#print axioms primitive_of_finite_place_models

end CasselsPlaceFinitePrimitiveScratch
