module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Int.ModEq
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import TruthMines.Core.Geometry.EtaleMotives.DiscreteSymbolRelations
public import TruthMines.Core.Geometry.EtaleMotives.DiscreteTameSymbol

/-!
# Uniform `2`-Indivisibility in the Tame Kernel `K₂ᵀ(E_u)` Across `u ≡ 4 (mod 8)`

Formal specification sharpening Theorem 1(2) and Corollary 10.9 (with Remark 10.10) of
Dummigan, Golyshev, de Jeu, and Kerr, *The `2`-part of the Bloch–Kato conjecture, and
indivisibility results, for `K₂` of some elliptic curves* (`arXiv:2605.11100v1`, May 2026),
on the split `2`-torsion elliptic family

  `E_u : y² = x(x + 1)(x + u²) = x³ + (u² + 1)x² + u²x`   over `ℚ`,

eliminating the `m_u = 2` exception across the remaining open regime where every prime divisor
`q ∣ (u + 1)` (`u > 0`, `u ≡ 4 (mod 8)`) satisfies `q ≡ 1 (mod 4)` (and extending to negative
`u ≡ 4 (mod 8)` via `α_u + α_{-u} = {-1, x + 1}`, Remark 10.3).

## Mathematical Definitions
* `MilnorK2 F`: Milnor `K₂` of a field `F`, defined as the quotient of the free abelian group on
  `Fˣ × Fˣ` by left/right multiplicativity (bilinearity of `Fˣ ⊗_ℤ Fˣ`) and the Steinberg relation
  `{a, b} = 0` whenever `(a : F) + (b : F) = 1`.
* `tameSymbolHom R`: The genuine signed discrete valuation tame symbol homomorphism
  `MilnorK2 K →+ Additive (IsLocalRing.ResidueField R)ˣ` induced by `DiscreteTame.symbol R` via
  `DiscreteTame.symbol_mul_left`, `DiscreteTame.symbol_mul_right`, and `DiscreteTame.symbol_steinberg`.
* `curveEu u` and `FuncFieldEu u`: The Weierstrass curve `E_u / ℚ` and its function field
  `ℚ(E_u) = FractionRing (ℚ[E_u])`.
* `TameKernelK2 u`: The tame kernel `K₂ᵀ(E_u) ⊆ MilnorK2 (ℚ(E_u))` (`arXiv:2605.11100v1`, (9.2)),
  consisting of all Milnor `K₂` classes whose tame symbol `tameSymbolHom R` vanishes at every
  discrete valuation `ℚ`-subalgebra `R ⊂ ℚ(E_u)` with fraction field `ℚ(E_u)` (canonically
  bijective with all closed points of the smooth projective curve `E_u / ℚ`, including both affine
  closed points of arbitrary residue degree and the point at infinity `O`).
* `alphaSymbol u`: The `4`-torsion-supported Milnor `K₂` class
  `α_u = {v_u, w_u} + {-1, h_u} ∈ MilnorK2 (ℚ(E_u))` (`arXiv:2605.11100v1`, Proposition 10.2(1)),
  where `v_u = (x + u²)/y`, `w_u = (u(x + 1) - y)/(u(x + 1) + y)`, and
  `h_u = (u(x + 1) + y)/(x + u)`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.EllipticK2TwoSaturation

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
open TruthMines.Core.Geometry.EtaleMotives

/-! ## Milnor `K₂` of a field and the discrete valuation tame symbol homomorphism -/

/-- Generating set of defining relations of Milnor `K₂(F)` inside `FreeAbelianGroup (Fˣ × Fˣ)`:
left multiplicativity `(ab, c) - (a, c) - (b, c)`, right multiplicativity
`(a, bc) - (a, b) - (a, c)`, and the Steinberg relation `(a, b)` for `(a : F) + (b : F) = 1`. -/
def milnorK2RelSet (F : Type*) [Field F] : Set (FreeAbelianGroup (Fˣ × Fˣ)) :=
  {z | ∃ a b c : Fˣ,
      z = FreeAbelianGroup.of (a * b, c) - FreeAbelianGroup.of (a, c) -
        FreeAbelianGroup.of (b, c)} ∪
  {z | ∃ a b c : Fˣ,
      z = FreeAbelianGroup.of (a, b * c) - FreeAbelianGroup.of (a, b) -
        FreeAbelianGroup.of (a, c)} ∪
  {z | ∃ a b : Fˣ, (a : F) + (b : F) = 1 ∧ z = FreeAbelianGroup.of (a, b)}

/-- Relation subgroup of `FreeAbelianGroup (Fˣ × Fˣ)` defining Milnor `K₂(F)`. -/
def milnorK2RelSubgroup (F : Type*) [Field F] : AddSubgroup (FreeAbelianGroup (Fˣ × Fˣ)) :=
  AddSubgroup.closure (milnorK2RelSet F)

/-- Milnor `K₂` of a field `F`: `(Fˣ ⊗_ℤ Fˣ) / ⟨{a, b} : a + b = 1⟩`. -/
abbrev MilnorK2 (F : Type*) [Field F] : Type _ :=
  FreeAbelianGroup (Fˣ × Fˣ) ⧸ milnorK2RelSubgroup F

/-- The Steinberg-quotient Milnor symbol `{a, b} ∈ MilnorK2 F` of two units `a, b ∈ Fˣ`. -/
def milnorSymbol {F : Type*} [Field F] (a b : Fˣ) : MilnorK2 F :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (a, b))

/-- Pre-quotient additive lift of `DiscreteTame.symbol R` to `FreeAbelianGroup (Kˣ × Kˣ)`. -/
def freeTameSymbolHom (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] :
    FreeAbelianGroup (Kˣ × Kˣ) →+ Additive (IsLocalRing.ResidueField R)ˣ :=
  FreeAbelianGroup.lift (fun p : Kˣ × Kˣ => Additive.ofMul (DiscreteTame.symbol R p.1 p.2))

/-- `DiscreteTame.symbol R` vanishes on all defining relations of `MilnorK2 K`. -/
lemma milnorK2RelSubgroup_le_ker_freeTameSymbolHom
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] :
    milnorK2RelSubgroup K ≤ (freeTameSymbolHom (K := K) R).ker := by
  rw [milnorK2RelSubgroup, AddSubgroup.closure_le]
  intro z hz
  rcases hz with (⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩) | ⟨a, b, hab, rfl⟩
  · change (freeTameSymbolHom (K := K) R) _ = 0
    simp only [map_sub, freeTameSymbolHom, FreeAbelianGroup.lift_apply_of]
    rw [DiscreteTame.symbol_mul_left, ofMul_mul]
    abel
  · change (freeTameSymbolHom (K := K) R) _ = 0
    simp only [map_sub, freeTameSymbolHom, FreeAbelianGroup.lift_apply_of]
    rw [DiscreteTame.symbol_mul_right, ofMul_mul]
    abel
  · change (freeTameSymbolHom (K := K) R) _ = 0
    simp only [freeTameSymbolHom, FreeAbelianGroup.lift_apply_of,
      DiscreteTame.symbol_steinberg R a b hab, ofMul_one]

/-- The genuine discrete valuation tame symbol homomorphism
`T_R : MilnorK2 K →+ Additive (IsLocalRing.ResidueField R)ˣ`. -/
def tameSymbolHom (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] :
    MilnorK2 K →+ Additive (IsLocalRing.ResidueField R)ˣ :=
  QuotientAddGroup.lift (milnorK2RelSubgroup K) (freeTameSymbolHom (K := K) R)
    (milnorK2RelSubgroup_le_ker_freeTameSymbolHom R)

/-! ## The elliptic curve family `E_u` and the `4`-torsion Milnor `K₂` class `α_u` -/

/-- The Weierstrass curve `E_u : y² = x(x + 1)(x + u²) = x³ + (u² + 1)x² + u²x` over `ℚ`
(`arXiv:2605.11100v1`, §10.1). -/
def curveEu (u : ℚ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := u ^ 2 + 1
  a₃ := 0
  a₄ := u ^ 2
  a₆ := 0

/-- The function field `ℚ(E_u)` of `E_u`. -/
abbrev FuncFieldEu (u : ℚ) : Type :=
  (curveEu u).toAffine.FunctionField

/-- Embedding of the affine coordinate ring `ℚ[E_u]` into `ℚ(E_u)` sends nonzero elements to
nonzero elements. -/
lemma coordToFuncField_ne_zero (u : ℚ) {f : (curveEu u).toAffine.CoordinateRing} (hf : f ≠ 0) :
    algebraMap (curveEu u).toAffine.CoordinateRing (FuncFieldEu u) f ≠ 0 := fun h =>
  hf (IsFractionRing.injective (curveEu u).toAffine.CoordinateRing (FuncFieldEu u)
    (h.trans (map_zero _).symm))

/-- The nonzero rational function `x - c ∈ ℚ(E_u)ˣ` as a unit of `ℚ(E_u)`. -/
def xSubConstUnit (u c : ℚ) : (FuncFieldEu u)ˣ :=
  Units.mk0
    (algebraMap (curveEu u).toAffine.CoordinateRing (FuncFieldEu u)
      (CoordinateRing.XClass (curveEu u).toAffine c))
    (coordToFuncField_ne_zero u (CoordinateRing.XClass_ne_zero c))

/-- The nonzero rational function `y - p(x) ∈ ℚ(E_u)ˣ` as a unit of `ℚ(E_u)`. -/
def ySubPolyUnit (u : ℚ) (p : ℚ[X]) : (FuncFieldEu u)ˣ :=
  Units.mk0
    (algebraMap (curveEu u).toAffine.CoordinateRing (FuncFieldEu u)
      (CoordinateRing.YClass (curveEu u).toAffine p))
    (coordToFuncField_ne_zero u (CoordinateRing.YClass_ne_zero p))

/-- The rational function `v_u = (x + u²) / y ∈ ℚ(E_u)ˣ` (`arXiv:2605.11100v1`, §10.1). -/
def vUnit (u : ℚ) : (FuncFieldEu u)ˣ :=
  xSubConstUnit u (-u ^ 2) / ySubPolyUnit u 0

/-- The rational function `w_u = (u(x + 1) - y) / (u(x + 1) + y) ∈ ℚ(E_u)ˣ`
(`arXiv:2605.11100v1`, §10.1). -/
def wUnit (u : ℚ) : (FuncFieldEu u)ˣ :=
  (-ySubPolyUnit u (C u * (X + 1))) / ySubPolyUnit u (-(C u * (X + 1)))

/-- The rational function `h_u = (u(x + 1) + y) / (x + u) ∈ ℚ(E_u)ˣ`
(`arXiv:2605.11100v1`, §10.1). -/
def hUnit (u : ℚ) : (FuncFieldEu u)ˣ :=
  ySubPolyUnit u (-(C u * (X + 1))) / xSubConstUnit u (-u)

/-- The Milnor `K₂` element `α_u = {v_u, w_u} + {-1, h_u} ∈ MilnorK2 (ℚ(E_u))`
(`arXiv:2605.11100v1`, Proposition 10.2(1)). -/
def alphaSymbol (u : ℚ) : MilnorK2 (FuncFieldEu u) :=
  milnorSymbol (vUnit u) (wUnit u) + milnorSymbol (-1) (hUnit u)

/-- The tame kernel `K₂ᵀ(E_u) ⊆ MilnorK2 (ℚ(E_u))` (`arXiv:2605.11100v1`, (9.2)):
the subgroup of all Milnor `K₂` classes with trivial discrete valuation tame symbol at every
discrete valuation `ℚ`-subalgebra `R ⊂ ℚ(E_u)` having fraction field `ℚ(E_u)` (equivalently,
at the local ring `𝒪_{E_u, P}` of every closed point `P` of the smooth projective curve `E_u / ℚ`). -/
def TameKernelK2 (u : ℚ) : AddSubgroup (MilnorK2 (FuncFieldEu u)) where
  carrier := {ξ | ∀ (R : Subalgebra ℚ (FuncFieldEu u))
    [hDVR : IsDiscreteValuationRing R] [hFrac : IsFractionRing R (FuncFieldEu u)],
    @tameSymbolHom R _ _ hDVR (FuncFieldEu u) _ _ hFrac ξ = 0}
  zero_mem' := by
    intro R hDVR hFrac
    exact map_zero (@tameSymbolHom R _ _ hDVR (FuncFieldEu u) _ _ hFrac)
  add_mem' := by
    intro ξ₁ ξ₂ h₁ h₂ R hDVR hFrac
    rw [map_add (@tameSymbolHom R _ _ hDVR (FuncFieldEu u) _ _ hFrac),
      h₁ R, h₂ R, add_zero]
  neg_mem' := by
    intro ξ h R hDVR hFrac
    rw [map_neg (@tameSymbolHom R _ _ hDVR (FuncFieldEu u) _ _ hFrac), h R, neg_zero]

/-! ## Headline Claim -/

/-- **Uniform Tame-Kernel `2`-Indivisibility Modulo Torsion Across `u ≡ 4 (mod 8)`**:
For every integer `u ≡ 4 (mod 8)` (including every `u > 0` for which every prime divisor
`q ∣ (u + 1)` satisfies `q ≡ 1 (mod 4)`, where `arXiv:2605.11100v1`, Corollary 10.9 and
Remark 10.10 gave `m_u = 2`), the curve `E_u : y² = x(x + 1)(x + u²)` is nonsingular elliptic
over `ℚ`, the symbol `α_u = {v_u, w_u} + {-1, h_u}` lies in the tame kernel `K₂ᵀ(E_u)`, and
`α_u ∉ 2 K₂ᵀ(E_u) + K₂ᵀ(E_u)_tor` (which in particular implies `α_u` has infinite order by taking
`β = 0` and `τ = α_u`). -/
def Claim.elliptic_k2_tameKernel_two_indivisibility_mod8 : Prop :=
  ∀ u : ℤ, u ≡ 4 [ZMOD 8] →
    (curveEu (u : ℚ)).IsElliptic ∧
    alphaSymbol (u : ℚ) ∈ TameKernelK2 (u : ℚ) ∧
    ∀ β ∈ TameKernelK2 (u : ℚ), ∀ τ ∈ TameKernelK2 (u : ℚ),
      IsOfFinAddOrder τ → alphaSymbol (u : ℚ) ≠ 2 • β + τ

end TruthMines.Results.EllipticK2TwoSaturation
