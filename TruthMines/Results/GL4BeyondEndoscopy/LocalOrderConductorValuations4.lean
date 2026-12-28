-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderGorensteinFiniteDual4
public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderIdealIndex4

/-! # The actual component valuations of the conductor -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Polynomial
open scoped Classical BigOperators Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "F" => Place.Completion (Place.fin v)
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => (monogenicLocalProductIntegers4 P v)

@[reducible] local instance localAboveNormedAlgebraConductor4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

@[reducible] local instance localProductAlgebraConductor4 : Algebra F B :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

attribute [local instance] Place.Above.finite

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "R₀" => (RingHom.range (monogenicLocalOrderIntoIntegers4 P v hP))

theorem localGorensteinConductor4_fullSupport (w : W) :
    ∃ x ∈ C₀, x.val w ≠ 0 := by
  obtain ⟨a,ha,ha',hc⟩ := monogenicLocalOrder_hasConductorScalar4 P v hP
  let x := scalarIntegralProduct4 P v a ha' 1
  have hx : x ∈ C₀ :=
    scalarRange_le_localGorensteinConductor4 P v hP a ha' hc ⟨1,rfl⟩
  refine ⟨x,hx,?_⟩
  change a • (1 : w.val.Completion) ≠ 0
  rw [Algebra.smul_def,mul_one]
  exact (map_ne_zero (algebraMap F w.val.Completion)).mpr ha

/-- Actual nonnegative component valuations of the true conductor
ideal, characterized by the principal ideal in the product DVR. -/
def localConductorValuations4 : W → ℕ :=
  Classical.choose (localProductIdeal_eq_valuationGenerator4 P v C₀
    (localGorensteinConductor4_fullSupport P v hP))

theorem localConductorValuations4_spec :
    C₀ = Ideal.span {localProductValuationGenerator4 P v (localConductorValuations4 P v hP)} :=
  Classical.choose_spec (localProductIdeal_eq_valuationGenerator4 P v C₀
    (localGorensteinConductor4_fullSupport P v hP))

/-- Principal ideal and actual multiplication range coincide. -/
theorem localValuationIdeal_eq_range4 (k : W → ℕ) :
    (Ideal.span {localProductValuationGenerator4 P v k}).toAddSubgroup =
      (valuationGeneratorMul4 P v k).toAddMonoidHom.range := by
  ext x
  change x ∈ Ideal.span {localProductValuationGenerator4 P v k} ↔ _
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,by change _*y=x; rw [mul_comm]; exact hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,by change _*y=x at hy; rw [mul_comm]; exact hy⟩

theorem localConductor4_index :
    (C₀).toAddSubgroup.index =
      v.asIdeal.absNorm^(∑ w : W, localProductInertiaDegree4 P v w * localConductorValuations4 P v hP w) := by
  rw [localConductorValuations4_spec,localValuationIdeal_eq_range4]
  exact valuationGeneratorMul4_range_index P v _

theorem localConductor4_le_embeddedOrder : (C₀).toAddSubgroup ≤ (R₀).toAddSubgroup := by
  intro x hx
  have he := localGorensteinConductor4_le_order P v hP hx
  obtain ⟨y,hy⟩ := he
  exact ⟨y,Subtype.ext hy⟩

/-- Every normalized stable lattice contains the exact conductor, not
merely a sufficiently deep scalar subideal. -/
theorem normalizedLocalOrderLattice4_containsExactConductor
    (M : NormalizedLocalOrderLattice4 P v hP) : (C₀).toAddSubgroup ≤ M.carrier := by
  let J : Ideal Z :=
    { carrier := {x | ∀ y ∈ C₀, y*x ∈ M.carrier}
      zero_mem' := fun y _ => by rw [mul_zero]; exact M.carrier.zero_mem
      add_mem' := fun hx hy z hz => by rw [mul_add]; exact M.carrier.add_mem (hx z hz) (hy z hz)
      smul_mem' := fun r x hx y hy => by
        change y*(r*x) ∈ M.carrier
        rw [← mul_assoc]
        exact hx (y*r) ((C₀).mul_mem_right r hy) }
  have hMJ : (M.carrier : Set Z) ⊆ J := by
    intro x hx y hy
    exact M.stable y (localConductor4_le_embeddedOrder P v hP hy) x hx
  have htop : (⊤ : Ideal Z) ≤ J := by
    rw [← M.saturated]
    exact Ideal.span_le.mpr hMJ
  have h1 : (1 : Z) ∈ J := htop (by simp)
  intro y hy
  have he := (show ∀ y ∈ C₀, y*1 ∈ M.carrier from h1) y hy
  simpa only [mul_one] using he

end Local

end TruthMines.Results.GL4BeyondEndoscopy
