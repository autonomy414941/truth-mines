-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderProduct4

/-! # Actual saturated lattice parametrization

Every full-support integral lattice stable under the actual order is
uniquely the product of a normalized lattice and the vector of
uniformizer powers of its saturation. The normalized factor is one of
the genuine finite family established by the conductor argument. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set
open scoped Classical Polynomial
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "Z" => (monogenicLocalProductIntegers4 P v)
local notation "R₀" => (monogenicLocalOrderIntoIntegers4 P v)

/-- Multiplication by the actual product uniformizer-power vector. -/
def valuationGeneratorMul4 (k : W → ℕ) : Z →ₗ[Z] Z where
  toFun x := localProductValuationGenerator4 P v k * x
  map_add' _ _ := mul_add _ _ _
  map_smul' r x := by
    change localProductValuationGenerator4 P v k*(r*x) = r*(localProductValuationGenerator4 P v k*x)
    exact mul_left_comm _ _ _

theorem valuationGeneratorMul4_injective (k : W → ℕ) :
    Function.Injective (valuationGeneratorMul4 P v k) := by
  intro x y h
  apply Subtype.ext
  funext w
  have he := congrArg (fun t : Z => t.val w) h
  change (localProductValuationGenerator4 P v k).val w * x.val w =
    (localProductValuationGenerator4 P v k).val w * y.val w at he
  exact mul_left_cancel₀ (localProductValuationGenerator4_ne_zero P v k w) he

/-- The normalized lattice family is not only saturated by definition:
each component can be nonzero, because otherwise its generated ideal
would lie in a proper coordinate kernel. -/
theorem normalizedLocalOrderLattice4_fullSupport
    (hP : P.Monic) (M : NormalizedLocalOrderLattice4 P v hP) (w : W) :
    ∃ x ∈ M.carrier, x.val w ≠ 0 := by
  by_contra! h
  let f : Z →+* w.val.Completion :=
    (Pi.evalRingHom (fun w : W => w.val.Completion) w).comp (Z).subtype
  have hle : Ideal.span (M.carrier : Set Z) ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro x hx
    exact h x hx
  rw [M.saturated] at hle
  have h1 : (1 : Z) ∈ RingHom.ker f := hle (by simp)
  change f 1 = 0 at h1
  rw [map_one] at h1
  exact one_ne_zero h1

/-- Multiplication by a valuation tuple sends any normalized lattice
to an actual full-support integral lattice. -/
@[ext] structure IntegralLocalOrderLattice4 (hP : P.Monic) where
  carrier : AddSubgroup Z
  stable : ∀ r ∈ (R₀ hP).range, ∀ m ∈ carrier, r*m ∈ carrier
  fullSupport : ∀ w : W, ∃ x ∈ carrier, x.val w ≠ 0

def valuationMultiplyNormalized4 (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (k : W → ℕ) :
    IntegralLocalOrderLattice4 P v hP where
  carrier := M.carrier.map (valuationGeneratorMul4 P v k).toAddMonoidHom
  stable r hr := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨r*x,M.stable r hr x hx,?_⟩
    change localProductValuationGenerator4 P v k*(r*x) = r*(localProductValuationGenerator4 P v k*x)
    exact mul_left_comm _ _ _
  fullSupport w := by
    obtain ⟨x,hx,hx0⟩ := normalizedLocalOrderLattice4_fullSupport P v hP M w
    refine ⟨valuationGeneratorMul4 P v k x,⟨x,hx,rfl⟩,?_⟩
    change (localProductValuationGenerator4 P v k).val w*x.val w ≠ 0
    exact mul_ne_zero (localProductValuationGenerator4_ne_zero P v k w) hx0

theorem valuationMultiplyNormalized4_span (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (k : W → ℕ) :
    Ideal.span ((valuationMultiplyNormalized4 P v hP M k).carrier : Set Z) =
      Ideal.span {localProductValuationGenerator4 P v k} := by
  let L := valuationGeneratorMul4 P v k
  let z := localProductValuationGenerator4 P v k
  have himg : ((valuationMultiplyNormalized4 P v hP M k).carrier : Set Z) =
      L '' (M.carrier : Set Z) := rfl
  have hspan : (Ideal.span {z} : Submodule Z Z) = (⊤ : Submodule Z Z).map L := by
    ext y
    change y ∈ Ideal.span {z} ↔ y ∈ (⊤ : Submodule Z Z).map L
    rw [Ideal.mem_span_singleton',Submodule.mem_map]
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨d,Submodule.mem_top,by change z*d=y; rw [mul_comm]; exact hd⟩
    · rintro ⟨d,_,hd⟩
      exact ⟨d,by change z*d=y at hd; rwa [mul_comm] at hd⟩
  rw [himg]
  change Submodule.span Z (L '' (M.carrier : Set Z)) = _
  rw [←Submodule.map_span]
  have hm : Submodule.span Z (M.carrier : Set Z) = ⊤ := M.saturated
  rw [hm]
  exact hspan.symm

/-- Normalization by the saturation generator, staying inside the
integer product. -/
def normalizeIntegralLocalOrderLattice4 (hP : P.Monic)
    (M : IntegralLocalOrderLattice4 P v hP) (k : W → ℕ)
    (hk : Ideal.span (M.carrier : Set Z) = Ideal.span {localProductValuationGenerator4 P v k}) :
    NormalizedLocalOrderLattice4 P v hP where
  carrier := M.carrier.comap (valuationGeneratorMul4 P v k).toAddMonoidHom
  stable r hr x hx := by
    change localProductValuationGenerator4 P v k*(r*x) ∈ M.carrier
    rw [mul_left_comm]
    exact M.stable r hr _ hx
  saturated := by
    let L := valuationGeneratorMul4 P v k
    let z := localProductValuationGenerator4 P v k
    let N := M.carrier.comap L.toAddMonoidHom
    have hLimg : L '' (N : Set Z) = M.carrier := by
      ext x
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact hu
      · intro hx
        have hspan : x ∈ Ideal.span {z} := hk ▸ Ideal.subset_span hx
        obtain ⟨u,hu⟩ := Ideal.mem_span_singleton'.mp hspan
        have he : L u = x := by change z*u=x; rw [mul_comm]; exact hu
        exact ⟨u,by change L u ∈ M.carrier; rwa [he],he⟩
    have hspan : (Submodule.span Z (N : Set Z)).map L =
        (Ideal.span (M.carrier : Set Z) : Submodule Z Z) := by
      rw [Submodule.map_span,hLimg]
    have hz : z ∈ (Submodule.span Z (N : Set Z)).map L := by
      rw [hspan,hk]
      exact Ideal.mem_span_singleton_self z
    obtain ⟨x,hx,hLx⟩ := Submodule.mem_map.mp hz
    have hx1 : x = 1 := valuationGeneratorMul4_injective P v k (hLx.trans (by change z=z*1; simp))
    rw [Ideal.eq_top_iff_one]
    change (1 : Z) ∈ Submodule.span Z (N : Set Z)
    simpa only [hx1] using hx

theorem valuationMultiply_normalize4 (hP : P.Monic)
    (M : IntegralLocalOrderLattice4 P v hP) (k : W → ℕ)
    (hk : Ideal.span (M.carrier : Set Z) = Ideal.span {localProductValuationGenerator4 P v k}) :
    valuationMultiplyNormalized4 P v hP (normalizeIntegralLocalOrderLattice4 P v hP M k hk) k = M := by
  apply IntegralLocalOrderLattice4.ext
  ext x
  change x ∈ (M.carrier.comap (valuationGeneratorMul4 P v k).toAddMonoidHom).map
        (valuationGeneratorMul4 P v k).toAddMonoidHom ↔ x ∈ M.carrier
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    have hspan : x ∈ Ideal.span {localProductValuationGenerator4 P v k} :=
      hk ▸ Ideal.subset_span hx
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton'.mp hspan
    have he : valuationGeneratorMul4 P v k y = x := by
      change localProductValuationGenerator4 P v k*y=x
      rw [mul_comm]
      exact hy
    exact ⟨y,by change valuationGeneratorMul4 P v k y ∈ M.carrier; rwa [he],he⟩

/-- The exact bijection between the finite normalized family times
all nonnegative valuation tuples and the actual integral lattices.
No extra integrality hypothesis is introduced. -/
def integralLocalOrderLatticeEquiv4 (hP : P.Monic) :
    (NormalizedLocalOrderLattice4 P v hP × (W → ℕ)) ≃ IntegralLocalOrderLattice4 P v hP :=
  Equiv.ofBijective (fun m => valuationMultiplyNormalized4 P v hP m.1 m.2) ⟨by
    rintro ⟨M,k⟩ ⟨N,l⟩ h
    have hspan := congrArg (fun I : IntegralLocalOrderLattice4 P v hP =>
      Ideal.span (I.carrier : Set Z)) h
    rw [valuationMultiplyNormalized4_span,valuationMultiplyNormalized4_span] at hspan
    have hkl : k = l := localProductValuationGenerator4_span_injective P v hspan
    subst l
    congr 1
    apply NormalizedLocalOrderLattice4.ext
    have hcar := congrArg IntegralLocalOrderLattice4.carrier h
    change M.carrier.map _ = N.carrier.map _ at hcar
    have hi : Function.Injective (valuationGeneratorMul4 P v k).toAddMonoidHom :=
      valuationGeneratorMul4_injective P v k
    have hh := congrArg (fun J : AddSubgroup Z => J.comap (valuationGeneratorMul4 P v k).toAddMonoidHom) hcar
    rwa [AddSubgroup.comap_map_eq_self_of_injective hi,AddSubgroup.comap_map_eq_self_of_injective hi] at hh,
    by
      intro M
      have hI (w : W) : ∃ x ∈ Ideal.span (M.carrier : Set Z), x.val w ≠ 0 := by
        obtain ⟨x,hx,hx0⟩ := M.fullSupport w
        exact ⟨x,Ideal.subset_span hx,hx0⟩
      obtain ⟨k,hk⟩ := localProductIdeal_eq_valuationGenerator4 P v _ hI
      exact ⟨⟨normalizeIntegralLocalOrderLattice4 P v hP M k hk,k⟩,
        valuationMultiply_normalize4 P v hP M k hk⟩⟩

end Local

end TruthMines.Results.GL4BeyondEndoscopy
