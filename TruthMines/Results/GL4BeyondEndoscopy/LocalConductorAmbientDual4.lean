-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalConductorLatticeDual4

/-! # Ambient duality for the actual completed characteristic algebra

The exact conductor is principal in the maximal product order, with a
generator nonzero in every component. Consequently its full ambient
dual is the maximal product order: an ambient element pairing
integrally with the conductor preserves that conductor, and cancellation
of the conductor generator makes the element integral. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set NumberField
open scoped Classical Polynomial BigOperators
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

@[reducible] local instance localAboveNormedAlgebraAmbient4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

@[reducible] local instance localProductAlgebraAmbient4 : Algebra F B :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

attribute [local instance] Place.Above.finite

variable (hP : P.Monic)
local notation "C₀" => localGorensteinConductor4 P v hP
local notation "L" => localGorensteinPair4 P v hP

/-- The full ambient dual of the maximal integer product is the
actual conductor, because the full dual of the embedded order equals
that order. -/
theorem localAmbientDualMaximal4 (x : B) (hx : ∀ y : Z, L x y.val ∈ O) :
    ∃ z : Z, z ∈ C₀ ∧ z.val = x := by
  have hR := (localGorensteinPair4_selfDual P v hP x).mp (by
    intro y hy
    obtain ⟨u,rfl⟩ := hy
    let y' := monogenicLocalOrderIntoIntegers4 P v hP u
    exact hx y')
  have hZ : x ∈ monogenicLocalProductIntegers4 P v := by
    obtain ⟨u,rfl⟩ := hR
    exact monogenicLocalOrderEmbed4_integral P v hP u
  exact ⟨⟨x,hZ⟩,hx,rfl⟩

/-- The full ambient dual of the conductor is the maximal integer
product, including elements outside the integer product in the
quantification. -/
theorem localAmbientDualConductor4 (x : B) :
    (∀ y : Z, y ∈ C₀ → L x y.val ∈ O) ↔
      x ∈ monogenicLocalProductIntegers4 P v := by
  constructor
  · intro hx
    let k := localConductorValuations4 P v hP
    let z := localProductValuationGenerator4 P v k
    have hz : z ∈ C₀ := by
      rw [localConductorValuations4_spec]
      exact Ideal.mem_span_singleton_self _
    have hmul : ∀ y : Z, L (x*z.val) y.val ∈ O := by
      intro y
      rw [localGorensteinPair4_assoc]
      exact hx (z*y) ((C₀).mul_mem_right y hz)
    obtain ⟨c,hc,he⟩ := localAmbientDualMaximal4 P v hP (x*z.val) hmul
    rw [localConductorValuations4_spec] at hc
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp hc
    have hval := congrArg Subtype.val hu
    have hmul' : u.val*z.val = x*z.val := hval.trans he
    have hx' : x = u.val := by
      funext w
      have hw := congrFun hmul' w
      exact mul_right_cancel₀ (localProductValuationGenerator4_ne_zero P v k w) hw.symm
    rw [hx']
    exact u.property
  · intro hx y hy
    have he := hy (⟨x,hx⟩ : Z)
    rw [localGorensteinPair4_comm P v hP y.val x] at he
    exact he

/-- Stability and full support of the dual of a normalized stable lattice. -/
def localNormalizedDualIntegral4 (M : NormalizedLocalOrderLattice4 P v hP) :
    IntegralLocalOrderLattice4 P v hP where
  carrier := localConductorLatticeDual4 P v hP M.carrier
  stable r hr x hx y hy := by
    change L (r.val*x.val) y.val ∈ O
    rw [mul_comm r.val x.val,localGorensteinPair4_assoc]
    exact hx (r*y) (M.stable r hr y hy)
  fullSupport w := by
    obtain ⟨z,hz,hz0⟩ := localGorensteinConductor4_fullSupport P v hP w
    exact ⟨z,localConductorLatticeDual4_containsConductor P v hP M.carrier hz,hz0⟩

/-- Normalize the actual dual by its saturation valuation tuple. -/
def localNormalizedDual4 (M : NormalizedLocalOrderLattice4 P v hP) :
    NormalizedLocalOrderLattice4 P v hP × (W → ℕ) :=
  (integralLocalOrderLatticeEquiv4 P v hP).symm (localNormalizedDualIntegral4 P v hP M)

theorem localNormalizedDual4_spec (M : NormalizedLocalOrderLattice4 P v hP) :
    valuationMultiplyNormalized4 P v hP (localNormalizedDual4 P v hP M).1
      (localNormalizedDual4 P v hP M).2 = localNormalizedDualIntegral4 P v hP M :=
  (integralLocalOrderLatticeEquiv4 P v hP).apply_symm_apply _

/-- If dual M = pi^j N, then dual N = pi^j M. The non-integral division
used in the reverse direction is proved integral via ambient
conductor duality, rather than assumed to preserve the lattice. -/
theorem localNormalizedDual4_reciprocal (M : NormalizedLocalOrderLattice4 P v hP) :
    localNormalizedDualIntegral4 P v hP (localNormalizedDual4 P v hP M).1 =
      valuationMultiplyNormalized4 P v hP M (localNormalizedDual4 P v hP M).2 := by
  let N := (localNormalizedDual4 P v hP M).1
  let j := (localNormalizedDual4 P v hP M).2
  let z := localProductValuationGenerator4 P v j
  let A := valuationGeneratorMul4 P v j
  have he : N.carrier.map A.toAddMonoidHom = localConductorLatticeDual4 P v hP M.carrier :=
    congrArg IntegralLocalOrderLattice4.carrier (localNormalizedDual4_spec P v hP M)
  apply IntegralLocalOrderLattice4.ext
  ext y
  change y ∈ localConductorLatticeDual4 P v hP N.carrier ↔ y ∈ M.carrier.map A.toAddMonoidHom
  constructor
  · intro hy
    let x : B := fun w => y.val w / z.val w
    have hz : z.val*x = y.val := by
      funext w
      change z.val w * (y.val w/z.val w) = y.val w
      rw [mul_div_cancel₀ _ (localProductValuationGenerator4_ne_zero P v j w)]
    have hx (u : Z) (hu : u ∈ localConductorLatticeDual4 P v hP M.carrier) :
        L x u.val ∈ O := by
      rw [← he] at hu
      obtain ⟨n,hn,rfl⟩ := hu
      change L x (z.val*n.val) ∈ O
      rw [← localGorensteinPair4_assoc,mul_comm x z.val,hz]
      exact hy n hn
    have hxZ : x ∈ monogenicLocalProductIntegers4 P v :=
      (localAmbientDualConductor4 P v hP x).mp (fun u hu =>
        hx u (localConductorLatticeDual4_containsConductor P v hP _ hu))
    let x' : Z := ⟨x,hxZ⟩
    have hx' : x' ∈ M.carrier := by
      rw [← localConductorLatticeDual4_involutive P v hP M.carrier
        (normalizedLocalOrderLattice4_containsExactConductor P v hP M)]
      exact hx
    exact ⟨x',hx',Subtype.ext hz⟩
  · rintro ⟨x,hx,rfl⟩ n hn
    change L (z.val*x.val) n.val ∈ O
    rw [mul_comm z.val x.val,localGorensteinPair4_assoc,localGorensteinPair4_comm]
    have hu : A n ∈ localConductorLatticeDual4 P v hP M.carrier := by
      rw [←he]
      exact ⟨n,hn,rfl⟩
    exact hu x hx

theorem localNormalizedDual4_involutive (M : NormalizedLocalOrderLattice4 P v hP) :
    localNormalizedDual4 P v hP (localNormalizedDual4 P v hP M).1 =
      (M,(localNormalizedDual4 P v hP M).2) := by
  apply (integralLocalOrderLatticeEquiv4 P v hP).injective
  exact (localNormalizedDual4_spec P v hP _).trans (localNormalizedDual4_reciprocal P v hP M)

end Local
end TruthMines.Results.GL4BeyondEndoscopy
