module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultContraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Smooth geometric Hochschild polyvector action and HKR comparison on compact complex tori

On a compact complex torus `ComplexTorus L = E ⧸ L`, this module constructs the genuine smooth
Dolbeault polyvector complex, lifts holomorphic `(1, 0)`-interior contraction and `(0, 1)`-exterior
multiplication to a `ℂ`-algebra action of the Hochschild–Kostant–Rosenberg (HKR) polyvector
exterior algebra on total smooth Dolbeault cohomology, and proves canonical intertwining with
coordinate `ExteriorAlgebra` HKR contraction models:

1. `TorusTotalDolbeault L`: the bigraded direct sum `⨁ pq : ℕ × ℕ, TorusDolbeaultCohomology L pq.1 pq.2`,
   equipped with `torusTotalInterior L : E →ₗ[ℂ] Module.End ℂ (TorusTotalDolbeault L)` and
   `torusTotalAntiWedge L : torusPureCovectors 0 1 →ₗ[ℂ] Module.End ℂ (TorusTotalDolbeault L)`.
2. `torusHochschildAction L`: the canonical `ℂ`-algebra action
   `ExteriorAlgebra ℂ (E × ↥(torusPureCovectors 0 1)) →ₐ[ℂ] Module.End ℂ (TorusTotalDolbeault L)`
   induced from genuine smooth differential-form contraction and exterior multiplication, together
   with its intrinsic cohomology-generator counterpart `torusIntrinsicHochschildAction L` on
   `ExteriorAlgebra ℂ (E × TorusDolbeaultCohomology L 0 1)`, the degree-`k` contraction operator
   `torusHochschildContraction L k γ`, and its dimension `torusHochschildContractionRank L k γ`.
3. `TorusPolyvectorDolbeaultCohomology L p q`: the smooth Dolbeault polyvector cohomology
   `H^{0, p}_{\bar\partial}(E ⧸ L, ⋀^q T^{1,0})` of the tensor-product Dolbeault complex
   `(A^{0, •}(E ⧸ L) ⊗_ℂ ⋀^q_ℂ E, ∂̄ ⊗ id)` in the canonical parallel holomorphic tangent frame.
4. `torusTotalHoloWedge L`, `torusTotalKoszulCAR`, and `torusCoordHKR_intertwines`: left `(1, 0)`
   exterior multiplication on `TorusTotalDolbeault L`, the Koszul canonical anticommutation
   relation `ι_z ∘ (ω ∧ ·) + (ω ∧ ·) ∘ ι_z = ω(z) · id` on actual smooth Dolbeault cohomology,
   and exact intertwining of Mathlib's `CliffordAlgebra.contractLeft` + `ExteriorAlgebra.ι`
   coordinate HKR contraction action with `torusHochschildAction L` for any complex basis of `E`.

Scope note:
This module formalizes the smooth differential-geometric HKR polyvector complex and its exterior
contraction action on smooth Dolbeault cohomology of `ComplexTorus L = E ⧸ L`; no derived-category
`Ext^*_{X × X}(𝒪_Δ, 𝒪_Δ)` comparison or general curved-manifold Duflo–Kontsevich twist is asserted.

References:
- A. Căldăraru, *The Mukai pairing, II: The Hochschild–Kostant–Rosenberg isomorphism*,
  Adv. Math. 191 (2005), 34–79.
- D. Calaque, C. A. Rossi, and M. Van den Bergh, *Căldăraru's conjecture and Tsygan's formality*,
  Ann. of Math. 176 (2012), 865–923.
- D. Huybrechts, *Fourier–Mukai Transforms in Algebraic Geometry*, §5.2–§5.3.
- D. Bhattacharjee and U. Bhattacharya, *Secant Objects for Weil Classes on Abelian Varieties*
  (2026), Setup 2.7.
-/

namespace TruthMines.Core.Geometry.Hodge

open TorusHodge TorusHodge.Spectral TorusDolbeaultSymbols TorusLefschetzWedge
open scoped DirectSum BigOperators ExteriorAlgebra TensorProduct

noncomputable section

local instance (priority := 2000) instAltAddCommGroup
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    AddCommGroup (Alt k F) :=
  ContinuousAlternatingMap.instAddCommGroup

section TotalDolbeaultHochschildAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L]

/-- Total smooth Dolbeault cohomology `⨁_{(p, q) ∈ ℕ × ℕ} H^{p, q}_{\bar\partial}(E ⧸ L)`. -/
public abbrev TorusTotalDolbeault : Type _ :=
  ⨁ pq : ℕ × ℕ, TorusDolbeaultCohomology L pq.1 pq.2

omit [FiniteDimensional ℝ E] in
public instance torusTotalDolbeaultSMulCommClass :
    SMulCommClass ℂ ℂ (TorusTotalDolbeault L) :=
  ⟨fun c₁ c₂ x => by rw [← mul_smul, mul_comm, mul_smul]⟩

/-- Canonical bidegree `(p, q)` inclusion into `TorusTotalDolbeault L`. -/
public def torusTotalDolbeaultLof (p q : ℕ) :
    TorusDolbeaultCohomology L p q →ₗ[ℂ] TorusTotalDolbeault L :=
  DirectSum.lof ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology L pq.1 pq.2) (p, q)

private def totalInteriorComponent (z : E) :
    (pq : ℕ × ℕ) → TorusDolbeaultCohomology L pq.1 pq.2 →ₗ[ℂ] TorusTotalDolbeault L
  | (0, _) => 0
  | (p + 1, q) => (torusTotalDolbeaultLof L p q).comp (torusDolbeaultInterior L p q z)

private def torusTotalInteriorFn (z : E) : Module.End ℂ (TorusTotalDolbeault L) :=
  DirectSum.toModule ℂ (ℕ × ℕ) (TorusTotalDolbeault L) (totalInteriorComponent L z)

private theorem torusTotalInteriorFn_lof_zero (z : E) (q : ℕ)
    (α : TorusDolbeaultCohomology L 0 q) :
    torusTotalInteriorFn L z (torusTotalDolbeaultLof L 0 q α) = 0 := by
  unfold torusTotalInteriorFn torusTotalDolbeaultLof
  rw [DirectSum.toModule_lof]
  rfl

private theorem torusTotalInteriorFn_lof_succ (z : E) (p q : ℕ)
    (α : TorusDolbeaultCohomology L (p + 1) q) :
    torusTotalInteriorFn L z (torusTotalDolbeaultLof L (p + 1) q α) =
      torusTotalDolbeaultLof L p q (torusDolbeaultInterior L p q z α) := by
  unfold torusTotalInteriorFn torusTotalDolbeaultLof
  rw [DirectSum.toModule_lof]
  rfl

/-- Holomorphic `(1, 0)`-interior contraction as a `ℂ`-linear endomorphism of
`TorusTotalDolbeault L`, depending `ℂ`-linearly on the tangent vector `z : E`. -/
public def torusTotalInterior : E →ₗ[ℂ] Module.End ℂ (TorusTotalDolbeault L) where
  toFun := torusTotalInteriorFn L
  map_add' z₁ z₂ := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨_ | p, q⟩ <;> (apply LinearMap.ext; intro α)
    · change torusTotalInteriorFn L (z₁ + z₂) (torusTotalDolbeaultLof L 0 q α) =
        torusTotalInteriorFn L z₁ (torusTotalDolbeaultLof L 0 q α) +
          torusTotalInteriorFn L z₂ (torusTotalDolbeaultLof L 0 q α)
      simp only [torusTotalInteriorFn_lof_zero, add_zero]
    · change torusTotalInteriorFn L (z₁ + z₂) (torusTotalDolbeaultLof L (p + 1) q α) =
        torusTotalInteriorFn L z₁ (torusTotalDolbeaultLof L (p + 1) q α) +
          torusTotalInteriorFn L z₂ (torusTotalDolbeaultLof L (p + 1) q α)
      simp only [torusTotalInteriorFn_lof_succ, torusDolbeaultInterior_add_vec, map_add]
  map_smul' c z := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨_ | p, q⟩ <;> (apply LinearMap.ext; intro α)
    · change torusTotalInteriorFn L (c • z) (torusTotalDolbeaultLof L 0 q α) =
        c • torusTotalInteriorFn L z (torusTotalDolbeaultLof L 0 q α)
      simp only [torusTotalInteriorFn_lof_zero, smul_zero]
    · change torusTotalInteriorFn L (c • z) (torusTotalDolbeaultLof L (p + 1) q α) =
        c • torusTotalInteriorFn L z (torusTotalDolbeaultLof L (p + 1) q α)
      simp only [torusTotalInteriorFn_lof_succ, torusDolbeaultInterior_smul_vec, map_smul]

@[simp]
public theorem torusTotalInterior_lof_zero (z : E) (q : ℕ)
    (α : TorusDolbeaultCohomology L 0 q) :
    torusTotalInterior L z (torusTotalDolbeaultLof L 0 q α) = 0 :=
  torusTotalInteriorFn_lof_zero L z q α

@[simp]
public theorem torusTotalInterior_lof_succ (z : E) (p q : ℕ)
    (α : TorusDolbeaultCohomology L (p + 1) q) :
    torusTotalInterior L z (torusTotalDolbeaultLof L (p + 1) q α) =
      torusTotalDolbeaultLof L p q (torusDolbeaultInterior L p q z α) :=
  torusTotalInteriorFn_lof_succ L z p q α

public theorem torusTotalInterior_sq_zero (z : E) :
    torusTotalInterior L z * torusTotalInterior L z = 0 := by
  apply DirectSum.linearMap_ext ℂ
  rintro ⟨p, q⟩
  apply LinearMap.ext
  intro α
  cases p with
  | zero =>
    change torusTotalInterior L z (torusTotalInterior L z (torusTotalDolbeaultLof L 0 q α)) = 0
    rw [torusTotalInterior_lof_zero, _root_.map_zero]
  | succ p =>
    cases p with
    | zero =>
      change torusTotalInterior L z (torusTotalInterior L z (torusTotalDolbeaultLof L 1 q α)) = 0
      rw [torusTotalInterior_lof_succ, torusTotalInterior_lof_zero]
    | succ p =>
      change torusTotalInterior L z
        (torusTotalInterior L z (torusTotalDolbeaultLof L (p + 2) q α)) = 0
      rw [torusTotalInterior_lof_succ, torusTotalInterior_lof_succ,
        torusDolbeaultInterior_self_zero, _root_.map_zero]

private def torusTotalAntiWedgeFn (ξ : torusPureCovectors (E := E) 0 1) :
    Module.End ℂ (TorusTotalDolbeault L) :=
  DirectSum.toModule ℂ (ℕ × ℕ) (TorusTotalDolbeault L) fun pq =>
    (torusTotalDolbeaultLof L pq.1 (pq.2 + 1)).comp (torusDolbeaultAntiWedge L pq.1 pq.2 ξ)

private theorem torusTotalAntiWedgeFn_lof (ξ : torusPureCovectors (E := E) 0 1) (p q : ℕ)
    (α : TorusDolbeaultCohomology L p q) :
    torusTotalAntiWedgeFn L ξ (torusTotalDolbeaultLof L p q α) =
      torusTotalDolbeaultLof L p (q + 1) (torusDolbeaultAntiWedge L p q ξ α) := by
  unfold torusTotalAntiWedgeFn torusTotalDolbeaultLof
  rw [DirectSum.toModule_lof]
  rfl

/-- Left exterior multiplication by a constant `(0, 1)`-form as a `ℂ`-linear endomorphism of
`TorusTotalDolbeault L`. -/
public def torusTotalAntiWedge :
    torusPureCovectors (E := E) 0 1 →ₗ[ℂ] Module.End ℂ (TorusTotalDolbeault L) where
  toFun := torusTotalAntiWedgeFn L
  map_add' ξ₁ ξ₂ := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨p, q⟩
    apply LinearMap.ext
    intro α
    change torusTotalAntiWedgeFn L (ξ₁ + ξ₂) (torusTotalDolbeaultLof L p q α) =
      torusTotalAntiWedgeFn L ξ₁ (torusTotalDolbeaultLof L p q α) +
        torusTotalAntiWedgeFn L ξ₂ (torusTotalDolbeaultLof L p q α)
    simp only [torusTotalAntiWedgeFn_lof, torusDolbeaultAntiWedge_add_cov, map_add]
  map_smul' c ξ := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨p, q⟩
    apply LinearMap.ext
    intro α
    change torusTotalAntiWedgeFn L (c • ξ) (torusTotalDolbeaultLof L p q α) =
      c • torusTotalAntiWedgeFn L ξ (torusTotalDolbeaultLof L p q α)
    simp only [torusTotalAntiWedgeFn_lof, torusDolbeaultAntiWedge_smul_cov, map_smul]

@[simp]
public theorem torusTotalAntiWedge_lof (ξ : torusPureCovectors (E := E) 0 1) (p q : ℕ)
    (α : TorusDolbeaultCohomology L p q) :
    torusTotalAntiWedge L ξ (torusTotalDolbeaultLof L p q α) =
      torusTotalDolbeaultLof L p (q + 1) (torusDolbeaultAntiWedge L p q ξ α) :=
  torusTotalAntiWedgeFn_lof L ξ p q α

public theorem torusTotalAntiWedge_sq_zero (ξ : torusPureCovectors (E := E) 0 1) :
    torusTotalAntiWedge L ξ * torusTotalAntiWedge L ξ = 0 := by
  apply DirectSum.linearMap_ext ℂ
  rintro ⟨p, q⟩
  apply LinearMap.ext
  intro α
  change torusTotalAntiWedge L ξ
    (torusTotalAntiWedge L ξ (torusTotalDolbeaultLof L p q α)) = 0
  rw [torusTotalAntiWedge_lof, torusTotalAntiWedge_lof,
    torusDolbeaultAntiWedge_self_zero, _root_.map_zero]

public theorem torusTotalInterior_antiWedge_anticomm (z : E)
    (ξ : torusPureCovectors (E := E) 0 1) :
    torusTotalInterior L z * torusTotalAntiWedge L ξ +
      torusTotalAntiWedge L ξ * torusTotalInterior L z = 0 := by
  apply DirectSum.linearMap_ext ℂ
  rintro ⟨_ | p, q⟩ <;> (apply LinearMap.ext; intro α)
  · change torusTotalInterior L z
        (torusTotalAntiWedge L ξ (torusTotalDolbeaultLof L 0 q α)) +
      torusTotalAntiWedge L ξ
        (torusTotalInterior L z (torusTotalDolbeaultLof L 0 q α)) = 0
    rw [torusTotalAntiWedge_lof, torusTotalInterior_lof_zero,
      torusTotalInterior_lof_zero, _root_.map_zero, add_zero]
  · change torusTotalInterior L z
        (torusTotalAntiWedge L ξ (torusTotalDolbeaultLof L (p + 1) q α)) +
      torusTotalAntiWedge L ξ
        (torusTotalInterior L z (torusTotalDolbeaultLof L (p + 1) q α)) = 0
    rw [torusTotalAntiWedge_lof, torusTotalInterior_lof_succ,
      torusTotalInterior_lof_succ, torusTotalAntiWedge_lof,
      ← map_add, torusDolbeaultInterior_antiWedge_add_eq_zero, _root_.map_zero]

/-- Degree-1 smooth geometric Hochschild polyvector space `T^{1,0} ⊕ A^{0,1}_{\mathrm{inv}}`. -/
@[ext]
public structure TorusHochschildGen (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] where
  /-- The holomorphic `(1, 0)`-tangent vector component in `E`. -/
  fst : E
  /-- The translation-invariant `(0, 1)`-covector component. -/
  snd : ↥(torusPureCovectors (E := E) 0 1)

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
public instance torusHochschildGenAddCommGroup : AddCommGroup (TorusHochschildGen E) where
  zero := ⟨0, 0⟩
  add a b := ⟨a.1 + b.1, a.2 + b.2⟩
  neg a := ⟨-a.1, -a.2⟩
  sub a b := ⟨a.1 - b.1, a.2 - b.2⟩
  nsmul n a := ⟨n • a.1, n • a.2⟩
  zsmul n a := ⟨n • a.1, n • a.2⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul_zero a := by ext <;> exact zero_smul ℕ _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ n
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' a := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
public instance torusHochschildGenModule : Module ℂ (TorusHochschildGen E) where
  smul c a := ⟨c • a.1, c • a.2⟩
  one_smul a := by ext <;> exact one_smul ℂ _
  mul_smul c₁ c₂ a := by ext <;> exact mul_smul c₁ c₂ _
  smul_zero c := by ext <;> exact smul_zero c
  smul_add c a b := by ext <;> exact smul_add c _ _
  add_smul c₁ c₂ a := by ext <;> exact add_smul c₁ c₂ _
  zero_smul a := by ext <;> exact zero_smul ℂ _

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
@[simp]
public theorem torusHochschildGen_fst_add (a b : TorusHochschildGen E) :
    (a + b).fst = a.fst + b.fst := rfl

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
@[simp]
public theorem torusHochschildGen_snd_add (a b : TorusHochschildGen E) :
    (a + b).snd = a.snd + b.snd := rfl

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
@[simp]
public theorem torusHochschildGen_fst_smul (c : ℂ) (a : TorusHochschildGen E) :
    (c • a).fst = c • a.fst := rfl

omit [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
@[simp]
public theorem torusHochschildGen_snd_smul (c : ℂ) (a : TorusHochschildGen E) :
    (c • a).snd = c • a.snd := rfl

/-- Full smooth geometric Hochschild polyvector exterior algebra
`⋀^*_ℂ (T^{1,0} ⊕ A^{0,1}_{\mathrm{inv}})`. -/
public abbrev TorusHochschildPolyvectors (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] : Type _ :=
  ExteriorAlgebra ℂ (TorusHochschildGen E)

/-- Degree-1 Hochschild generator operator `(z, ξ) ↦ ι_z + (ξ ∧ ·)` on `TorusTotalDolbeault L`. -/
public def torusHochschildGenOp :
    TorusHochschildGen E →ₗ[ℂ] Module.End ℂ (TorusTotalDolbeault L) where
  toFun v := torusTotalInterior L v.1 + torusTotalAntiWedge L v.2
  map_add' v₁ v₂ := by
    simp only [torusHochschildGen_fst_add, torusHochschildGen_snd_add, map_add]
    abel
  map_smul' c v := by
    simp only [torusHochschildGen_fst_smul, torusHochschildGen_snd_smul, map_smul,
      RingHom.id_apply, smul_add]

@[simp]
public theorem torusHochschildGenOp_apply (v : TorusHochschildGen E) :
    torusHochschildGenOp L v = torusTotalInterior L v.1 + torusTotalAntiWedge L v.2 := by
  unfold torusHochschildGenOp
  rfl

public theorem torusHochschildGenOp_sq_zero (v : TorusHochschildGen E) :
    torusHochschildGenOp L v * torusHochschildGenOp L v = 0 := by
  rw [torusHochschildGenOp_apply, mul_add, add_mul, add_mul,
    torusTotalInterior_sq_zero, torusTotalAntiWedge_sq_zero, zero_add, add_zero,
    add_comm (torusTotalAntiWedge L v.2 * torusTotalInterior L v.1)
      (torusTotalInterior L v.1 * torusTotalAntiWedge L v.2),
    torusTotalInterior_antiWedge_anticomm]

/-- **Genuine smooth geometric Hochschild polyvector action** on total smooth Dolbeault cohomology
`TorusTotalDolbeault L`, lifted via `ExteriorAlgebra.lift ℂ` from smooth differential-form
interior contraction `torusDolbeaultInterior` and `(0, 1)`-exterior multiplication
`torusDolbeaultAntiWedge`. -/
public def torusHochschildAction :
    TorusHochschildPolyvectors E →ₐ[ℂ] Module.End ℂ (TorusTotalDolbeault L) :=
  ExteriorAlgebra.lift ℂ ⟨torusHochschildGenOp L, torusHochschildGenOp_sq_zero L⟩

@[simp]
public theorem torusHochschildAction_ι (v : TorusHochschildGen E) :
    torusHochschildAction L (ExteriorAlgebra.ι ℂ v) =
      torusTotalInterior L v.1 + torusTotalAntiWedge L v.2 := by
  unfold torusHochschildAction
  exact (ExteriorAlgebra.lift_ι_apply ℂ (torusHochschildGenOp L)
    (torusHochschildGenOp_sq_zero L) v).trans (torusHochschildGenOp_apply L v)

/-- Degree-`k` geometric Hochschild contraction operator into a total smooth Dolbeault class `γ`. -/
public def torusHochschildContraction (k : ℕ) (γ : TorusTotalDolbeault L) :
    ↥(⋀[ℂ]^k (TorusHochschildGen E)) →ₗ[ℂ] TorusTotalDolbeault L where
  toFun w := torusHochschildAction L w.val γ
  map_add' w₁ w₂ := by
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' c w := by
    rw [RingHom.id_apply, Submodule.coe_smul, Algebra.smul_def, map_mul, AlgHom.commutes,
      Module.End.mul_apply, Module.algebraMap_end_apply]

@[simp]
public theorem torusHochschildContraction_apply (k : ℕ) (γ : TorusTotalDolbeault L)
    (w : ↥(⋀[ℂ]^k (TorusHochschildGen E))) :
    torusHochschildContraction L k γ w = torusHochschildAction L w.val γ := by
  unfold torusHochschildContraction
  rfl

/-- Genuine `ℂ`-dimension of the image of degree-`k` Hochschild contraction into `γ`. -/
public def torusHochschildContractionRank (k : ℕ) (γ : TorusTotalDolbeault L) : ℕ :=
  Module.finrank ℂ (LinearMap.range (torusHochschildContraction L k γ))

section IntrinsicCohomologyGenerators

variable [IsZLattice ℝ L]

/-- Intrinsic degree-1 Hochschild generator space `E × H^{0, 1}_{\bar\partial}(E ⧸ L)`. -/
public abbrev TorusIntrinsicHochschildGen : Type _ :=
  E × TorusDolbeaultCohomology L 0 1

/-- Intrinsic Hochschild polyvector exterior algebra `⋀^*_ℂ (E × H^{0, 1}_{\bar\partial}(E ⧸ L))`. -/
public abbrev TorusIntrinsicHochschildPolyvectors : Type _ :=
  ExteriorAlgebra ℂ (TorusIntrinsicHochschildGen L)

/-- Canonical `ℂ`-linear isomorphism between `TorusHochschildGen E` and
`E × H^{0, 1}_{\bar\partial}(E ⧸ L)` on a compact complex torus. -/
public def torusHochschildGenIntrinsicEquiv :
    TorusHochschildGen E ≃ₗ[ℂ] TorusIntrinsicHochschildGen L where
  toFun v := (v.1, torusDolbeaultEquiv L 0 1 v.2)
  map_add' _ _ := by
    ext <;> simp
  map_smul' _ _ := by
    ext <;> simp
  invFun w := ⟨w.1, (torusDolbeaultEquiv L 0 1).symm w.2⟩
  left_inv v := by
    ext <;> simp
  right_inv w := by
    ext <;> simp

/-- Canonical `ℂ`-algebra isomorphism between `TorusHochschildPolyvectors E` and
`ExteriorAlgebra ℂ (E × H^{0, 1}_{\bar\partial}(E ⧸ L))`. -/
public def torusHochschildPolyvectorsIntrinsicEquiv :
    TorusHochschildPolyvectors E ≃ₐ[ℂ] TorusIntrinsicHochschildPolyvectors L :=
  AlgEquiv.ofAlgHom
    (ExteriorAlgebra.map (torusHochschildGenIntrinsicEquiv L).toLinearMap)
    (ExteriorAlgebra.map (torusHochschildGenIntrinsicEquiv L).symm.toLinearMap)
    (by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro w
      simp)
    (by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      simp)

/-- Intrinsic Hochschild polyvector action of `⋀^*_ℂ (E × H^{0, 1}_{\bar\partial}(E ⧸ L))` on
`TorusTotalDolbeault L`. -/
public def torusIntrinsicHochschildAction :
    TorusIntrinsicHochschildPolyvectors L →ₐ[ℂ] Module.End ℂ (TorusTotalDolbeault L) :=
  (torusHochschildAction L).comp (torusHochschildPolyvectorsIntrinsicEquiv L).symm.toAlgHom

end IntrinsicCohomologyGenerators
end TotalDolbeaultHochschildAction


section PolyvectorDolbeaultComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]
variable (L : Submodule ℤ E) [DiscreteTopology L]

omit [IsScalarTower ℝ ℂ E] in
/-- Additive group structure on smooth pure `p`-forms on `ComplexTorus L`. -/
public instance torusPureFormsAddCommGroup (k p : ℕ) :
    AddCommGroup (torusPureForms (k := k) L p) :=
  letI : AddCommGroup (TorusSmoothForm L k) := (torusSmoothForms L k).addCommGroup
  Submodule.addCommGroup (torusPureForms (k := k) L p)

/-- Smooth `(0, p)`-forms on `ComplexTorus L` with values in `⋀^q_ℂ E` (the parallel holomorphic
polyvector bundle `⋀^q T^{1,0}(E ⧸ L)`). -/
public abbrev TorusPolyvectorForms (p q : ℕ) : Type _ :=
  ↥(torusPureForms (k := 0 + p) L 0) ⊗[ℂ] ↥(⋀[ℂ]^q E)

/-- The `∂̄ ⊗ id` differential on smooth `(0, p)` polyvector forms on `ComplexTorus L`. -/
public def torusPolyvectorDifferential (p q : ℕ) :
    TorusPolyvectorForms L p q →ₗ[ℂ] TorusPolyvectorForms L (p + 1) q :=
  (TorusDolbeault.differential (L := L) 0 p).rTensor ↥(⋀[ℂ]^q E)

@[simp]
public theorem torusPolyvectorDifferential_tmul (p q : ℕ)
    (η : torusPureForms (k := 0 + p) L 0) (v : ↥(⋀[ℂ]^q E)) :
    torusPolyvectorDifferential L p q (η ⊗ₜ[ℂ] v) =
      (TorusDolbeault.differential 0 p η) ⊗ₜ[ℂ] v := by
  unfold torusPolyvectorDifferential
  rfl

public theorem torusPolyvectorDifferential_squared (p q : ℕ) :
    (torusPolyvectorDifferential L (p + 1) q).comp (torusPolyvectorDifferential L p q) = 0 := by
  unfold torusPolyvectorDifferential
  rw [← LinearMap.rTensor_comp]
  have hsq :
      (TorusDolbeault.differential (L := L) 0 (p + 1)).comp
        (TorusDolbeault.differential (L := L) 0 p) = 0 := by
    apply LinearMap.ext
    intro η
    exact TorusDolbeault.differential_squared 0 p η
  rw [hsq, LinearMap.rTensor_zero]

/-- Smooth `∂̄`-closed `(0, p)` polyvector cycles on `ComplexTorus L`. -/
@[expose]
public def torusPolyvectorClosed (p q : ℕ) : Submodule ℂ (TorusPolyvectorForms L p q) :=
  LinearMap.ker (torusPolyvectorDifferential L p q)

public instance torusPolyvectorClosedAddCommGroup (p q : ℕ) :
    AddCommGroup (torusPolyvectorClosed L p q) :=
  Submodule.addCommGroup (torusPolyvectorClosed L p q)

private def polyvectorIncoming (p q : ℕ) :
    TorusPolyvectorForms L p q →ₗ[ℂ] torusPolyvectorClosed L (p + 1) q :=
  (torusPolyvectorDifferential L p q).codRestrict (torusPolyvectorClosed L (p + 1) q) fun x =>
    LinearMap.mem_ker.2 (LinearMap.congr_fun (torusPolyvectorDifferential_squared L p q) x)

/-- Smooth `∂̄`-exact `(0, p)` polyvector boundaries on `ComplexTorus L`. -/
public def torusPolyvectorExact :
    (p : ℕ) → (q : ℕ) → Submodule ℂ (torusPolyvectorClosed L p q)
  | 0, _ => ⊥
  | p + 1, q => LinearMap.range (polyvectorIncoming L p q)

/-- **Smooth Dolbeault polyvector cohomology** `HT^{p, q}_{\bar\partial}(E ⧸ L) =
H^{0, p}_{\bar\partial}(E ⧸ L, ⋀^q T^{1,0})` of the smooth polyvector complex on `ComplexTorus L`. -/
public abbrev TorusPolyvectorDolbeaultCohomology (p q : ℕ) : Type _ :=
  ↥(torusPolyvectorClosed L p q) ⧸ torusPolyvectorExact L p q

private def closedToPureZero (p : ℕ) :
    torusDolbeaultClosed L 0 p →ₗ[ℂ] torusPureForms (k := 0 + p) L 0 where
  toFun a := ⟨a.val, ((mem_torusDolbeaultClosed_iff L 0 p a.val).1 a.property).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem closedToPureZero_injective (p : ℕ) :
    Function.Injective (closedToPureZero L p) := by
  intro a b h
  exact Subtype.ext (congrArg (fun x : torusPureForms (k := 0 + p) L 0 => x.val) h)

private theorem closedToPureZero_exact (p : ℕ) :
    Function.Exact (closedToPureZero L p) (TorusDolbeault.differential (L := L) 0 p) := by
  rw [LinearMap.exact_iff]
  ext η
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hη
    have hd : TorusDolbeault.dTypeMinus 0 η.val = 0 := by
      have h := congrArg Subtype.val hη
      rwa [TorusDolbeault.differential_val] at h
    exact ⟨⟨η.val, (mem_torusDolbeaultClosed_iff L 0 p η.val).2 ⟨η.property, hd⟩⟩,
      Subtype.ext rfl⟩
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    rw [TorusDolbeault.differential_val]
    exact ((mem_torusDolbeaultClosed_iff L 0 p a.val).1 a.property).2

private def polyvectorClosedTensorEquiv (p q : ℕ) :
    (↥(torusDolbeaultClosed L 0 p) ⊗[ℂ] ↥(⋀[ℂ]^q E)) ≃ₗ[ℂ] ↥(torusPolyvectorClosed L p q) :=
  let V := ↥(⋀[ℂ]^q E)
  let ι := closedToPureZero L p
  have hinj : Function.Injective (ι.rTensor V) :=
    Module.Flat.rTensor_preserves_injective_linearMap ι (closedToPureZero_injective L p)
  have hex : Function.Exact (ι.rTensor V) (torusPolyvectorDifferential L p q) :=
    Module.Flat.rTensor_exact V (closedToPureZero_exact L p)
  (LinearEquiv.ofInjective (ι.rTensor V) hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.1 hex).symm)

private def dolbeaultIncomingZero (p : ℕ) :
    torusPureForms (k := 0 + p) L 0 →ₗ[ℂ] torusDolbeaultClosed L 0 (p + 1) where
  toFun η :=
    ⟨(TorusDolbeault.differential 0 p η).val,
      (mem_torusDolbeaultClosed_iff L 0 (p + 1) _).2
        ⟨(TorusDolbeault.differential 0 p η).property, by
          have h := congrArg Subtype.val (TorusDolbeault.differential_squared 0 p η)
          rwa [TorusDolbeault.differential_val] at h⟩⟩
  map_add' η₁ η₂ := by
    apply Subtype.ext
    change (TorusDolbeault.differential 0 p (η₁ + η₂)).val =
      (TorusDolbeault.differential 0 p η₁).val + (TorusDolbeault.differential 0 p η₂).val
    rw [map_add]
    rfl
  map_smul' c η := by
    apply Subtype.ext
    change (TorusDolbeault.differential 0 p (c • η)).val =
      c • (TorusDolbeault.differential 0 p η).val
    rw [map_smul]
    rfl

private theorem range_dolbeaultIncomingZero (p : ℕ) :
    LinearMap.range (dolbeaultIncomingZero L p) = torusDolbeaultExact L 0 (p + 1) := by
  ext a
  rw [mem_torusDolbeaultExact_succ_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨η, rfl⟩
    refine ⟨η, ?_⟩
    change TorusDolbeault.dTypeMinus 0 η.val = (TorusDolbeault.differential 0 p η).val
    rw [TorusDolbeault.differential_val]
  · rintro ⟨η, hη⟩
    refine ⟨η, Subtype.ext ?_⟩
    change (TorusDolbeault.differential 0 p η).val = a.val
    rwa [TorusDolbeault.differential_val]

/-- Canonical tensor-product comparison `H^{0, p}_{\bar\partial}(E ⧸ L) ⊗_ℂ ⋀^q_ℂ E ≃ₗ[ℂ]
HT^{p, q}_{\bar\partial}(E ⧸ L)` in the parallel holomorphic tangent frame. -/
public def torusPolyvectorDolbeaultTensorEquiv (p q : ℕ) :
    (TorusDolbeaultCohomology L 0 p ⊗[ℂ] ↥(⋀[ℂ]^q E)) ≃ₗ[ℂ]
      TorusPolyvectorDolbeaultCohomology L p q := by
  let V := ↥(⋀[ℂ]^q E)
  cases p with
  | zero =>
    let f₀ : PUnit.{1} →ₗ[ℂ] torusDolbeaultClosed L 0 0 := 0
    let g₀ := (torusDolbeaultExact L 0 0).mkQ
    have hfg₀ : Function.Exact f₀ g₀ := by
      rw [LinearMap.exact_iff, Submodule.ker_mkQ, torusDolbeaultExact_zero, LinearMap.range_zero]
    let eQ := (rTensor.equiv V hfg₀ (Submodule.mkQ_surjective _)).symm
    have hbot : LinearMap.range (f₀.rTensor V) = ⊥ := by
      have hf0 : f₀.rTensor V = 0 := LinearMap.rTensor_zero V
      rw [hf0, LinearMap.range_zero]
    refine eQ.trans (Submodule.Quotient.equiv _ _ (polyvectorClosedTensorEquiv L 0 q) ?_)
    rw [hbot, Submodule.map_bot]
    rfl
  | succ p =>
    let f₁ := dolbeaultIncomingZero L p
    let g₁ := (torusDolbeaultExact L 0 (p + 1)).mkQ
    have hfg₁ : Function.Exact f₁ g₁ := by
      rw [LinearMap.exact_iff, Submodule.ker_mkQ, range_dolbeaultIncomingZero]
    let eQ := (rTensor.equiv V hfg₁ (Submodule.mkQ_surjective _)).symm
    refine eQ.trans (Submodule.Quotient.equiv _ _ (polyvectorClosedTensorEquiv L (p + 1) q) ?_)
    have hcomp :
        (polyvectorClosedTensorEquiv L (p + 1) q).toLinearMap.comp (f₁.rTensor V) =
          polyvectorIncoming L p q := by
      apply TensorProduct.ext'
      intro η v
      apply Subtype.ext
      rfl
    rw [← LinearMap.range_comp, hcomp]
    rfl

/-- Harmonic invariant-form computation of smooth Dolbeault polyvector cohomology on a compact
complex torus: `A^{0, p}_{\mathrm{inv}} ⊗_ℂ ⋀^q_ℂ E ≃ₗ[ℂ] HT^{p, q}_{\bar\partial}(E ⧸ L)`. -/
public def torusPolyvectorDolbeaultEquiv [FiniteDimensional ℝ E] [IsZLattice ℝ L] (p q : ℕ) :
    (↥(torusPureCovectors (E := E) 0 p) ⊗[ℂ] ↥(⋀[ℂ]^q E)) ≃ₗ[ℂ]
      TorusPolyvectorDolbeaultCohomology L p q :=
  (LinearEquiv.rTensor ↥(⋀[ℂ]^q E) (torusDolbeaultEquiv L 0 p)).trans
    (torusPolyvectorDolbeaultTensorEquiv L p q)

end PolyvectorDolbeaultComplex

section KoszulAndCoordinateHKRComparison

section ModelAndCoordinateSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- Space of translation-invariant `(1, 0) ⊕ (0, 1)`-covectors on `E`. -/
@[ext]
public structure TorusInvOneForms (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] where
  /-- The `(1, 0)`-covector component. -/
  fst : ↥(torusPureCovectors (E := E) 1 0)
  /-- The `(0, 1)`-covector component. -/
  snd : ↥(torusPureCovectors (E := E) 0 1)

omit [IsScalarTower ℝ ℂ E] in
public instance torusInvOneFormsAddCommGroup : AddCommGroup (TorusInvOneForms E) where
  zero := ⟨0, 0⟩
  add a b := ⟨a.1 + b.1, a.2 + b.2⟩
  neg a := ⟨-a.1, -a.2⟩
  sub a b := ⟨a.1 - b.1, a.2 - b.2⟩
  nsmul n a := ⟨n • a.1, n • a.2⟩
  zsmul n a := ⟨n • a.1, n • a.2⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul_zero a := by ext <;> exact zero_smul ℕ _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ n
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' a := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _

omit [IsScalarTower ℝ ℂ E] in
public instance torusInvOneFormsModule : Module ℂ (TorusInvOneForms E) where
  smul c a := ⟨c • a.1, c • a.2⟩
  one_smul a := by ext <;> exact one_smul ℂ _
  mul_smul c₁ c₂ a := by ext <;> exact mul_smul c₁ c₂ _
  smul_zero c := by ext <;> exact smul_zero c
  smul_add c a b := by ext <;> exact smul_add c _ _
  add_smul c₁ c₂ a := by ext <;> exact add_smul c₁ c₂ _
  zero_smul a := by ext <;> exact zero_smul ℂ _

omit [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem torusInvOneForms_fst_zero : (0 : TorusInvOneForms E).fst = 0 := rfl

omit [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem torusInvOneForms_snd_zero : (0 : TorusInvOneForms E).snd = 0 := rfl

omit [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem torusInvOneForms_fst_add (a b : TorusInvOneForms E) :
    (a + b).fst = a.fst + b.fst := rfl

omit [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem torusInvOneForms_snd_add (a b : TorusInvOneForms E) :
    (a + b).snd = a.snd + b.snd := rfl

omit [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem torusInvOneForms_fst_smul (c : ℂ) (a : TorusInvOneForms E) :
    (c • a).fst = c • a.fst := rfl

omit [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem torusInvOneForms_snd_smul (c : ℂ) (a : TorusInvOneForms E) :
    (c • a).snd = c • a.snd := rfl

/-- Evaluation of the `(1, 0)`-component of `TorusInvOneForms E` on a tangent vector `z : E`. -/
public def torusHolEvalDual (z : E) : Module.Dual ℂ (TorusInvOneForms E) where
  toFun m := oneCovectorToCLM m.1.val z
  map_add' m₁ m₂ := by
    simp only [torusInvOneForms_fst_add, Submodule.coe_add, oneCovectorToCLM_apply,
      ContinuousAlternatingMap.add_apply]
  map_smul' c m := by
    simp only [torusInvOneForms_fst_smul, Submodule.coe_smul, oneCovectorToCLM_apply,
      ContinuousAlternatingMap.smul_apply, RingHom.id_apply, smul_eq_mul]

omit [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem torusHolEvalDual_apply (z : E) (m : TorusInvOneForms E) :
    torusHolEvalDual z m = oneCovectorToCLM m.1.val z := by
  unfold torusHolEvalDual
  rfl

/-- Degree-1 HKR generator operator `(z, ξ) ↦ ι_z + ((0, ξ) ∧ ·)` on
`ExteriorAlgebra ℂ (TorusInvOneForms E)` using Mathlib's `CliffordAlgebra.contractLeft`. -/
public def torusModelHochschildGenOp :
    TorusHochschildGen E →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ (TorusInvOneForms E)) where
  toFun v :=
    CliffordAlgebra.contractLeft (torusHolEvalDual v.1) +
      LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (⟨0, v.2⟩ : TorusInvOneForms E))
  map_add' v₁ v₂ := by
    apply LinearMap.ext
    intro x
    have hhol : torusHolEvalDual (v₁.1 + v₂.1) =
        torusHolEvalDual v₁.1 + torusHolEvalDual v₂.1 := by
      apply LinearMap.ext
      intro m
      exact (oneCovectorToCLM m.1.val).map_add v₁.1 v₂.1
    have hpair : (⟨0, v₁.2 + v₂.2⟩ : TorusInvOneForms E) =
        ⟨0, v₁.2⟩ + ⟨0, v₂.2⟩ := by
      ext <;> simp
    simp only [torusHochschildGen_fst_add, torusHochschildGen_snd_add, hhol, hpair, map_add,
      LinearMap.add_apply, LinearMap.mulLeft_apply, add_mul]
    abel
  map_smul' c v := by
    apply LinearMap.ext
    intro x
    have hr (r : ℝ) (u : E) : (r : ℂ) • u = r • u := by
      conv_rhs => rw [← one_smul ℂ u]
      rw [← smul_assoc, Complex.real_smul, mul_one]
    have hcs : c • v.1 = (c.re : ℝ) • v.1 + (c.im : ℝ) • (Complex.I • v.1) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, ← smul_eq_mul, smul_assoc, hr, hr]
    have hhol : torusHolEvalDual (c • v.1) = c • torusHolEvalDual v.1 := by
      apply LinearMap.ext
      intro m
      rw [torusHolEvalDual_apply, LinearMap.smul_apply, torusHolEvalDual_apply, smul_eq_mul, hcs]
      rw [(oneCovectorToCLM m.1.val).map_add, (oneCovectorToCLM m.1.val).map_smul,
        (oneCovectorToCLM m.1.val).map_smul, oneCovectorToCLM_holo_of_pure m.1 v.1,
        Complex.real_smul, Complex.real_smul]
      calc
        (c.re : ℂ) * oneCovectorToCLM m.1.val v.1 +
            (c.im : ℂ) * (Complex.I * oneCovectorToCLM m.1.val v.1)
          = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * oneCovectorToCLM m.1.val v.1 := by ring
        _ = c * oneCovectorToCLM m.1.val v.1 := by rw [Complex.re_add_im]
    have hpair : (⟨0, c • v.2⟩ : TorusInvOneForms E) =
        c • (⟨0, v.2⟩ : TorusInvOneForms E) := by
      ext <;> simp
    simp only [torusHochschildGen_fst_smul, torusHochschildGen_snd_smul, hhol, hpair, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, RingHom.id_apply,
      smul_mul_assoc, smul_add]

public theorem torusModelHochschildGenOp_sq_zero (v : TorusHochschildGen E) :
    torusModelHochschildGenOp v * torusModelHochschildGenOp v = 0 := by
  apply LinearMap.ext
  intro x
  let d := torusHolEvalDual v.1
  let m₀ : TorusInvOneForms E := ⟨0, v.2⟩
  simp only [Module.End.mul_apply, LinearMap.zero_apply, torusModelHochschildGenOp,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.mulLeft_apply]
  rw [map_add, mul_add]
  have h1 : CliffordAlgebra.contractLeft d
      (CliffordAlgebra.contractLeft d x) = 0 :=
    CliffordAlgebra.contractLeft_contractLeft d x
  have h2 : ExteriorAlgebra.ι ℂ m₀ * (ExteriorAlgebra.ι ℂ m₀ * x) = 0 := by
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  have h3 : CliffordAlgebra.contractLeft d (ExteriorAlgebra.ι ℂ m₀ * x) =
      - (ExteriorAlgebra.ι ℂ m₀ * CliffordAlgebra.contractLeft d x) := by
    have hc : CliffordAlgebra.contractLeft d (ExteriorAlgebra.ι ℂ m₀ * x) =
        d m₀ • x - ExteriorAlgebra.ι ℂ m₀ * CliffordAlgebra.contractLeft d x :=
      CliffordAlgebra.contractLeft_ι_mul d m₀ x
    have hd0 : d m₀ = 0 := by
      dsimp only [d, m₀]
      rw [torusHolEvalDual_apply, Submodule.coe_zero, oneCovectorToCLM_apply]
      rfl
    rw [hc, hd0, zero_smul, zero_sub]
  rw [h1, h2, h3]
  abel

/-- Intrinsic `ExteriorAlgebra` HKR polyvector action via `CliffordAlgebra.contractLeft`. -/
public def torusModelHochschildAction :
    TorusHochschildPolyvectors E →ₐ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ (TorusInvOneForms E)) :=
  ExteriorAlgebra.lift ℂ ⟨torusModelHochschildGenOp, torusModelHochschildGenOp_sq_zero⟩

@[simp]
public theorem torusModelHochschildAction_ι (v : TorusHochschildGen E) :
    torusModelHochschildAction (ExteriorAlgebra.ι ℂ v) = torusModelHochschildGenOp v := by
  unfold torusModelHochschildAction
  exact ExteriorAlgebra.lift_ι_apply ℂ torusModelHochschildGenOp
    torusModelHochschildGenOp_sq_zero v

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private def unitAlt0 : Alt 0 E :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ)

omit [IsScalarTower ℝ ℂ E] in
private def unitZeroCovector : torusPureCovectors (E := E) 0 0 :=
  ⟨unitAlt0, (mem_torusPureCovectors_iff 0 0 _).2 (by
    ext v
    have he : (Finset.univ : Finset (Fin (0 + 0))) = ∅ := rfl
    rw [K_apply, he, Finset.sum_empty, ContinuousAlternatingMap.smul_apply]
    simp [weight])⟩

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private def clmToAlt1 (l : E →L[ℝ] ℂ) : Alt 1 E :=
  leftWedge l unitAlt0

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem oneCovectorToCLM_clmToAlt1 (l : E →L[ℝ] ℂ) (w : E) :
    oneCovectorToCLM (clmToAlt1 l) w = l w := by
  rw [oneCovectorToCLM_apply, clmToAlt1, leftWedge_apply, Fin.sum_univ_one]
  have hu : unitAlt0 (E := E) (Fin.removeNth 0 (fun _ : Fin 1 => w)) = 1 := rfl
  rw [Fin.val_zero, pow_zero, one_smul, hu, mul_one]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem clmToAlt1_add (l₁ l₂ : E →L[ℝ] ℂ) :
    clmToAlt1 (l₁ + l₂) = clmToAlt1 l₁ + clmToAlt1 l₂ := by
  ext v
  rw [ContinuousAlternatingMap.add_apply, clmToAlt1, clmToAlt1, clmToAlt1,
    leftWedge_apply, leftWedge_apply, leftWedge_apply,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, _root_.add_apply]
  ring

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem clmToAlt1_smul (c : ℂ) (l : E →L[ℝ] ℂ) :
    clmToAlt1 (c • l) = c • clmToAlt1 l := by
  ext v
  rw [ContinuousAlternatingMap.smul_apply, clmToAlt1, clmToAlt1,
    leftWedge_apply, leftWedge_apply, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, _root_.smul_apply, smul_eq_mul, mul_assoc]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private def clmToAlt1LM : (E →L[ℝ] ℂ) →ₗ[ℂ] Alt 1 E where
  toFun := clmToAlt1
  map_add' := clmToAlt1_add
  map_smul' c l := by
    rw [RingHom.id_apply]
    exact clmToAlt1_smul c l

private theorem clmToAlt1_mem_holo (l : E →L[ℝ] ℂ)
    (hl : ∀ w, l (Complex.I • w) = Complex.I * l w) :
    clmToAlt1 l ∈ torusPureCovectors (E := E) 1 0 := by
  rw [mem_torusPureCovectors_iff]
  ext v
  rw [K_apply, Fin.sum_univ_one, Slots.J_apply, ContinuousAlternatingMap.smul_apply,
    clmToAlt1, leftWedge_apply, leftWedge_apply, Fin.sum_univ_one, Fin.sum_univ_one]
  have hu₁ : unitAlt0 (E := E) (Fin.removeNth 0 (Function.update v 0 (Complex.I • v 0))) = 1 := rfl
  have hu₂ : unitAlt0 (E := E) (Fin.removeNth 0 v) = 1 := rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Function.update_self, hu₁, hu₂, mul_one,
    hl (v 0), weight, Nat.cast_one, add_zero, smul_eq_mul]
  ring

private theorem clmToAlt1_mem_anti (l : E →L[ℝ] ℂ)
    (hl : ∀ w, l (Complex.I • w) = -Complex.I * l w) :
    clmToAlt1 l ∈ torusPureCovectors (E := E) 0 1 := by
  rw [mem_torusPureCovectors_iff]
  ext v
  rw [K_apply, Fin.sum_univ_one, Slots.J_apply, ContinuousAlternatingMap.smul_apply,
    clmToAlt1, leftWedge_apply, leftWedge_apply, Fin.sum_univ_one, Fin.sum_univ_one]
  have hu₁ : unitAlt0 (E := E) (Fin.removeNth 0 (Function.update v 0 (Complex.I • v 0))) = 1 := rfl
  have hu₂ : unitAlt0 (E := E) (Fin.removeNth 0 v) = 1 := rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Function.update_self, hu₁, hu₂, mul_one,
    hl (v 0), weight, Nat.cast_zero, Nat.cast_add, Nat.cast_one, mul_zero, zero_sub, smul_eq_mul]
  ring

section CoordinateMaps

variable [FiniteDimensional ℝ E]

omit [IsScalarTower ℝ ℂ E] in
private def basisHoloCLM {d : ℕ} (B : Module.Basis (Fin d) ℂ E) (i : Fin d) : E →L[ℝ] ℂ :=
  ((B.coord i).restrictScalars ℝ).toContinuousLinearMap

omit [IsScalarTower ℝ ℂ E] in
private def basisAntiCLM {d : ℕ} (B : Module.Basis (Fin d) ℂ E) (i : Fin d) : E →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (basisHoloCLM B i)

/-- Holomorphic `(1, 0)`-covector associated to coordinates `f : Fin d → ℂ` in a complex basis
`B : Module.Basis (Fin d) ℂ E`. -/
public def coordHoloCovector {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    (Fin d → ℂ) →ₗ[ℂ] torusPureCovectors (E := E) 1 0 where
  toFun f :=
    let l : E →L[ℝ] ℂ := ∑ i : Fin d, f i • basisHoloCLM B i
    ⟨clmToAlt1 l, clmToAlt1_mem_holo l fun w => by
      dsimp only [l]
      simp only [_root_.sum_apply, _root_.smul_apply, basisHoloCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
        map_smul, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring⟩
  map_add' f₁ f₂ := by
    have hsum :
        (∑ i : Fin d, (f₁ + f₂) i • basisHoloCLM B i) =
          (∑ i : Fin d, f₁ i • basisHoloCLM B i) +
            (∑ i : Fin d, f₂ i • basisHoloCLM B i) := by
      ext w
      simp only [_root_.sum_apply, _root_.smul_apply, _root_.add_apply, Pi.add_apply,
        smul_eq_mul, add_mul, Finset.sum_add_distrib]
    apply Subtype.ext
    change clmToAlt1 (∑ i : Fin d, (f₁ + f₂) i • basisHoloCLM B i) =
      clmToAlt1 (∑ i : Fin d, f₁ i • basisHoloCLM B i) +
        clmToAlt1 (∑ i : Fin d, f₂ i • basisHoloCLM B i)
    rw [hsum, clmToAlt1_add]
  map_smul' c f := by
    apply Subtype.ext
    rw [RingHom.id_apply]
    change clmToAlt1LM (∑ i : Fin d, (c * f i) • basisHoloCLM B i) =
      c • clmToAlt1LM (∑ i : Fin d, f i • basisHoloCLM B i)
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, map_smul]

/-- Antiholomorphic `(0, 1)`-covector associated to coordinates `h : Fin d → ℂ` in a complex basis
`B : Module.Basis (Fin d) ℂ E`. -/
public def coordAntiCovector {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    (Fin d → ℂ) →ₗ[ℂ] torusPureCovectors (E := E) 0 1 where
  toFun h :=
    let l : E →L[ℝ] ℂ := ∑ i : Fin d, h i • basisAntiCLM B i
    ⟨clmToAlt1 l, clmToAlt1_mem_anti l fun w => by
      dsimp only [l]
      simp only [_root_.sum_apply, _root_.smul_apply,
        basisAntiCLM, basisHoloCLM,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
        map_smul, smul_eq_mul, map_mul, Complex.conj_I, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring⟩
  map_add' h₁ h₂ := by
    have hsum :
        (∑ i : Fin d, (h₁ + h₂) i • basisAntiCLM B i) =
          (∑ i : Fin d, h₁ i • basisAntiCLM B i) +
            (∑ i : Fin d, h₂ i • basisAntiCLM B i) := by
      ext w
      simp only [_root_.sum_apply, _root_.smul_apply, _root_.add_apply, Pi.add_apply,
        smul_eq_mul, add_mul, Finset.sum_add_distrib]
    apply Subtype.ext
    change clmToAlt1 (∑ i : Fin d, (h₁ + h₂) i • basisAntiCLM B i) =
      clmToAlt1 (∑ i : Fin d, h₁ i • basisAntiCLM B i) +
        clmToAlt1 (∑ i : Fin d, h₂ i • basisAntiCLM B i)
    rw [hsum, clmToAlt1_add]
  map_smul' c h := by
    apply Subtype.ext
    rw [RingHom.id_apply]
    change clmToAlt1LM (∑ i : Fin d, (c * h i) • basisAntiCLM B i) =
      c • clmToAlt1LM (∑ i : Fin d, h i • basisAntiCLM B i)
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, map_smul]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
/-- Tangent vector in `E` corresponding to a dual holomorphic functional
`g : Module.Dual ℂ (Fin d → ℂ)` in a complex basis `B : Module.Basis (Fin d) ℂ E`. -/
public def coordTangentVec {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    Module.Dual ℂ (Fin d → ℂ) →ₗ[ℂ] E where
  toFun g := ∑ j : Fin d, g (Pi.single j 1) • B j
  map_add' g₁ g₂ := by
    simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]

public theorem oneCovectorToCLM_coordHolo_coordTangent {d : ℕ} (B : Module.Basis (Fin d) ℂ E)
    (f : Fin d → ℂ) (g : Module.Dual ℂ (Fin d → ℂ)) :
    oneCovectorToCLM (coordHoloCovector B f).val (coordTangentVec B g) = g f := by
  change oneCovectorToCLM (clmToAlt1 (∑ i : Fin d, f i • basisHoloCLM B i))
    (∑ j : Fin d, g (Pi.single j 1) • B j) = g f
  rw [oneCovectorToCLM_clmToAlt1]
  simp only [_root_.sum_apply, _root_.smul_apply, basisHoloCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
    map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    ∑ i : Fin d, f i * g (Pi.single i 1)
      = ∑ i : Fin d, g (f i • Pi.single i 1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, smul_eq_mul]
    _ = g (∑ i : Fin d, f i • Pi.single i 1) := (map_sum g _ _).symm
    _ = g f := by
          congr 1
          funext k
          simp [Pi.single_apply]

/-- Coordinate `(1, 0) ⊕ (0, 1)`-covector linear map into `TorusInvOneForms E`. -/
public def coordPairToInvOneForms {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    ((Fin d → ℂ) × (Fin d → ℂ)) →ₗ[ℂ] TorusInvOneForms E where
  toFun p := ⟨coordHoloCovector B p.1, coordAntiCovector B p.2⟩
  map_add' _ _ := by
    ext <;> simp
  map_smul' _ _ := by
    ext <;> simp

/-- Coordinate `ExteriorAlgebra` embedding into `ExteriorAlgebra ℂ (TorusInvOneForms E)`. -/
public def coordToInvExterior {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ)) →ₐ[ℂ] ExteriorAlgebra ℂ (TorusInvOneForms E) :=
  ExteriorAlgebra.map (coordPairToInvOneForms B)

/-- Coordinate degree-1 Hochschild generator linear map into `TorusHochschildGen E`. -/
public def coordPairToTorusHochschild {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) →ₗ[ℂ] TorusHochschildGen E where
  toFun p := ⟨coordTangentVec B p.1, coordAntiCovector B p.2⟩
  map_add' _ _ := by
    ext <;> simp
  map_smul' _ _ := by
    ext <;> simp

/-- Coordinate polyvector `ExteriorAlgebra` embedding into `TorusHochschildPolyvectors E`. -/
public def coordToTorusHochschild {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) →ₐ[ℂ]
      TorusHochschildPolyvectors E :=
  ExteriorAlgebra.map (coordPairToTorusHochschild B)

end CoordinateMaps
end ModelAndCoordinateSetup

/-- Coordinate degree-1 HKR generator operator on `ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))`. -/
public def coordHochschildGenOp (d : ℕ) :
    (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) →ₗ[ℂ]
      Module.End ℂ (ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) where
  toFun p :=
    CliffordAlgebra.contractLeft (p.1.comp (LinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ))) +
      LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), p.2))
  map_add' p₁ p₂ := by
    apply LinearMap.ext
    intro x
    have hpair : ((0 : Fin d → ℂ), p₁.2 + p₂.2) =
        ((0 : Fin d → ℂ), p₁.2) + ((0 : Fin d → ℂ), p₂.2) := by
      ext <;> simp
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_comp, hpair, map_add,
      LinearMap.add_apply, LinearMap.mulLeft_apply, add_mul]
    abel
  map_smul' c p := by
    apply LinearMap.ext
    intro x
    have hpair : ((0 : Fin d → ℂ), c • p.2) = c • ((0 : Fin d → ℂ), p.2) := by
      ext <;> simp
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_comp, hpair, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, RingHom.id_apply,
      smul_mul_assoc, smul_add]

public theorem coordHochschildGenOp_sq_zero (d : ℕ)
    (p : Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) :
    coordHochschildGenOp d p * coordHochschildGenOp d p = 0 := by
  apply LinearMap.ext
  intro x
  let δ := p.1.comp (LinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ))
  let m₀ : (Fin d → ℂ) × (Fin d → ℂ) := (0, p.2)
  simp only [Module.End.mul_apply, LinearMap.zero_apply, coordHochschildGenOp,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.mulLeft_apply]
  rw [map_add, mul_add]
  have h1 : CliffordAlgebra.contractLeft δ
      (CliffordAlgebra.contractLeft δ x) = 0 :=
    CliffordAlgebra.contractLeft_contractLeft δ x
  have h2 : ExteriorAlgebra.ι ℂ m₀ * (ExteriorAlgebra.ι ℂ m₀ * x) = 0 := by
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  have h3 : CliffordAlgebra.contractLeft δ (ExteriorAlgebra.ι ℂ m₀ * x) =
      - (ExteriorAlgebra.ι ℂ m₀ * CliffordAlgebra.contractLeft δ x) := by
    have hc : CliffordAlgebra.contractLeft δ (ExteriorAlgebra.ι ℂ m₀ * x) =
        δ m₀ • x - ExteriorAlgebra.ι ℂ m₀ * CliffordAlgebra.contractLeft δ x :=
      CliffordAlgebra.contractLeft_ι_mul δ m₀ x
    have hd0 : δ m₀ = 0 := by simp [δ, m₀]
    rw [hc, hd0, zero_smul, zero_sub]
  rw [h1, h2, h3]
  abel

/-- Coordinate `ExteriorAlgebra` HKR polyvector action in dimension `d`. -/
public def coordHochschildAction (d : ℕ) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) →ₐ[ℂ]
      Module.End ℂ (ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) :=
  ExteriorAlgebra.lift ℂ ⟨coordHochschildGenOp d, coordHochschildGenOp_sq_zero d⟩

@[simp]
public theorem coordHochschildAction_ι (d : ℕ)
    (p : Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) :
    coordHochschildAction d (ExteriorAlgebra.ι ℂ p) = coordHochschildGenOp d p := by
  unfold coordHochschildAction
  exact ExteriorAlgebra.lift_ι_apply ℂ (coordHochschildGenOp d)
    (coordHochschildGenOp_sq_zero d) p

section TorusRealizationAndIntertwining

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private theorem exteriorMap_contractLeft {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (φ : M₁ →ₗ[ℂ] M₂) (δ₂ : Module.Dual ℂ M₂)
    (x : ExteriorAlgebra ℂ M₁) :
    ExteriorAlgebra.map φ (CliffordAlgebra.contractLeft (δ₂.comp φ) x) =
      CliffordAlgebra.contractLeft δ₂ (ExteriorAlgebra.map φ x) := by
  refine CliffordAlgebra.left_induction _
    (P := fun y : ExteriorAlgebra ℂ M₁ =>
      ExteriorAlgebra.map φ (CliffordAlgebra.contractLeft (δ₂.comp φ) y) =
        CliffordAlgebra.contractLeft δ₂ (ExteriorAlgebra.map φ y))
    (fun r => by
      change ExteriorAlgebra.map φ
          (CliffordAlgebra.contractLeft (δ₂.comp φ) (algebraMap ℂ (ExteriorAlgebra ℂ M₁) r)) =
        CliffordAlgebra.contractLeft δ₂
          (ExteriorAlgebra.map φ (algebraMap ℂ (ExteriorAlgebra ℂ M₁) r))
      rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
        CliffordAlgebra.contractLeft_algebraMap, _root_.map_zero])
    (fun a b iha ihb => by
      simp only [map_add, iha, ihb])
    (fun y m ihy => ?_) x
  have hm : ExteriorAlgebra.map φ (ExteriorAlgebra.ι ℂ m * y) =
      ExteriorAlgebra.ι ℂ (φ m) * ExteriorAlgebra.map φ y := by
    rw [map_mul, ExteriorAlgebra.map_apply_ι]
  change ExteriorAlgebra.map φ (CliffordAlgebra.contractLeft (δ₂.comp φ) (CliffordAlgebra.ι _ m * y)) =
    CliffordAlgebra.contractLeft δ₂ (ExteriorAlgebra.map φ (ExteriorAlgebra.ι ℂ m * y))
  rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, hm]
  change (δ₂.comp φ m) • ExteriorAlgebra.map φ y -
      ExteriorAlgebra.map φ
        (ExteriorAlgebra.ι ℂ m * CliffordAlgebra.contractLeft (δ₂.comp φ) y) =
    CliffordAlgebra.contractLeft δ₂ (CliffordAlgebra.ι _ (φ m) * ExteriorAlgebra.map φ y)
  rw [CliffordAlgebra.contractLeft_ι_mul, LinearMap.comp_apply, ← ihy,
    map_mul, ExteriorAlgebra.map_apply_ι]

public theorem coordToInvExterior_intertwines [FiniteDimensional ℝ E]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ E)
    (u : ExteriorAlgebra ℂ (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ))) :
    (coordToInvExterior B).toLinearMap.comp (coordHochschildAction d u) =
      (torusModelHochschildAction (coordToTorusHochschild B u)).comp
        (coordToInvExterior B).toLinearMap := by
  induction u using ExteriorAlgebra.induction with
  | algebraMap r =>
    apply LinearMap.ext
    intro x
    simp only [AlgHom.commutes, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Module.algebraMap_end_apply, map_smul]
  | add u₁ u₂ ih₁ ih₂ =>
    apply LinearMap.ext
    intro x
    have h₁ := LinearMap.congr_fun ih₁ x
    have h₂ := LinearMap.congr_fun ih₂ x
    simp only [LinearMap.comp_apply] at h₁ h₂ ⊢
    simp only [map_add, LinearMap.add_apply, AlgHom.toLinearMap_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | mul u₁ u₂ ih₁ ih₂ =>
    apply LinearMap.ext
    intro x
    have h₂ := LinearMap.congr_fun ih₂ x
    have h₁ := LinearMap.congr_fun ih₁ (coordHochschildAction d u₂ x)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h₁ h₂ ⊢
    simp only [map_mul, Module.End.mul_apply, h₁, h₂]
  | ι p =>
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, coordHochschildAction_ι,
      coordToTorusHochschild, ExteriorAlgebra.map_apply_ι, torusModelHochschildAction_ι,
      coordHochschildGenOp, torusModelHochschildGenOp, coordPairToTorusHochschild,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add]
    congr 1
    · have hdual :
          (torusHolEvalDual (coordTangentVec B p.1)).comp (coordPairToInvOneForms B) =
            p.1.comp (LinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ)) := by
        apply LinearMap.ext
        rintro ⟨f, f'⟩
        exact oneCovectorToCLM_coordHolo_coordTangent B f p.1
      rw [← hdual]
      exact exteriorMap_contractLeft _ _ x
    · unfold coordToInvExterior
      rw [map_mul, ExteriorAlgebra.map_apply_ι]
      have hp0 : coordPairToInvOneForms B ((0 : Fin d → ℂ), p.2) =
          ⟨0, coordAntiCovector B p.2⟩ := by
        ext <;> simp [coordPairToInvOneForms]
      rw [hp0]

variable (L : Submodule ℤ E) [DiscreteTopology L] [FiniteDimensional ℝ E]

private def torusTotalHoloWedgeFn (ζ : torusPureCovectors (E := E) 1 0) :
    Module.End ℂ (TorusTotalDolbeault L) :=
  DirectSum.toModule ℂ (ℕ × ℕ) (TorusTotalDolbeault L) fun pq =>
    (torusTotalDolbeaultLof L (pq.1 + 1) pq.2).comp (torusDolbeaultHoloWedge L pq.1 pq.2 ζ)

private theorem torusTotalHoloWedgeFn_lof (ζ : torusPureCovectors (E := E) 1 0) (p q : ℕ)
    (α : TorusDolbeaultCohomology L p q) :
    torusTotalHoloWedgeFn L ζ (torusTotalDolbeaultLof L p q α) =
      torusTotalDolbeaultLof L (p + 1) q (torusDolbeaultHoloWedge L p q ζ α) := by
  unfold torusTotalHoloWedgeFn torusTotalDolbeaultLof
  rw [DirectSum.toModule_lof]
  rfl

/-- Left exterior multiplication by a constant `(1, 0)`-form on `TorusTotalDolbeault L`. -/
public def torusTotalHoloWedge :
    torusPureCovectors (E := E) 1 0 →ₗ[ℂ] Module.End ℂ (TorusTotalDolbeault L) where
  toFun := torusTotalHoloWedgeFn L
  map_add' ζ₁ ζ₂ := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨p, q⟩
    apply LinearMap.ext
    intro α
    change torusTotalHoloWedgeFn L (ζ₁ + ζ₂) (torusTotalDolbeaultLof L p q α) =
      torusTotalHoloWedgeFn L ζ₁ (torusTotalDolbeaultLof L p q α) +
        torusTotalHoloWedgeFn L ζ₂ (torusTotalDolbeaultLof L p q α)
    simp only [torusTotalHoloWedgeFn_lof, torusDolbeaultHoloWedge_add_cov, map_add]
  map_smul' c ζ := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨p, q⟩
    apply LinearMap.ext
    intro α
    change torusTotalHoloWedgeFn L (c • ζ) (torusTotalDolbeaultLof L p q α) =
      c • torusTotalHoloWedgeFn L ζ (torusTotalDolbeaultLof L p q α)
    simp only [torusTotalHoloWedgeFn_lof, torusDolbeaultHoloWedge_smul_cov, map_smul]

@[simp]
public theorem torusTotalHoloWedge_lof (ζ : torusPureCovectors (E := E) 1 0) (p q : ℕ)
    (α : TorusDolbeaultCohomology L p q) :
    torusTotalHoloWedge L ζ (torusTotalDolbeaultLof L p q α) =
      torusTotalDolbeaultLof L (p + 1) q (torusDolbeaultHoloWedge L p q ζ α) :=
  torusTotalHoloWedgeFn_lof L ζ p q α

public theorem torusTotalHoloWedge_sq_zero (ζ : torusPureCovectors (E := E) 1 0) :
    torusTotalHoloWedge L ζ * torusTotalHoloWedge L ζ = 0 := by
  apply DirectSum.linearMap_ext ℂ
  rintro ⟨p, q⟩
  apply LinearMap.ext
  intro α
  change torusTotalHoloWedge L ζ
    (torusTotalHoloWedge L ζ (torusTotalDolbeaultLof L p q α)) = 0
  rw [torusTotalHoloWedge_lof, torusTotalHoloWedge_lof,
    torusDolbeaultHoloWedge_self_zero, _root_.map_zero]

public theorem torusTotalHoloWedge_antiWedge_anticomm
    (ζ : torusPureCovectors (E := E) 1 0) (ξ : torusPureCovectors (E := E) 0 1) :
    torusTotalHoloWedge L ζ * torusTotalAntiWedge L ξ +
      torusTotalAntiWedge L ξ * torusTotalHoloWedge L ζ = 0 := by
  apply DirectSum.linearMap_ext ℂ
  rintro ⟨p, q⟩
  apply LinearMap.ext
  intro α
  change torusTotalHoloWedge L ζ
      (torusTotalAntiWedge L ξ (torusTotalDolbeaultLof L p q α)) +
    torusTotalAntiWedge L ξ
      (torusTotalHoloWedge L ζ (torusTotalDolbeaultLof L p q α)) = 0
  rw [torusTotalAntiWedge_lof, torusTotalHoloWedge_lof,
    torusTotalHoloWedge_lof, torusTotalAntiWedge_lof,
    ← map_add, torusDolbeaultHoloWedge_antiWedge_add_eq_zero, _root_.map_zero]

/-- **Koszul canonical anticommutation relation** on total smooth Dolbeault cohomology
`TorusTotalDolbeault L`: `ι_z ∘ (ζ ∧ ·) + (ζ ∧ ·) ∘ ι_z = ζ(z) • 1`. -/
public theorem torusTotalKoszulCAR (z : E) (ζ : torusPureCovectors (E := E) 1 0) :
    torusTotalInterior L z * torusTotalHoloWedge L ζ +
      torusTotalHoloWedge L ζ * torusTotalInterior L z =
      algebraMap ℂ (Module.End ℂ (TorusTotalDolbeault L)) (oneCovectorToCLM ζ.val z) := by
  apply DirectSum.linearMap_ext ℂ
  rintro ⟨_ | p, q⟩ <;> (apply LinearMap.ext; intro α)
  · change torusTotalInterior L z
        (torusTotalHoloWedge L ζ (torusTotalDolbeaultLof L 0 q α)) +
      torusTotalHoloWedge L ζ
        (torusTotalInterior L z (torusTotalDolbeaultLof L 0 q α)) =
      (oneCovectorToCLM ζ.val z) • torusTotalDolbeaultLof L 0 q α
    rw [torusTotalHoloWedge_lof, torusTotalInterior_lof_succ,
      torusTotalInterior_lof_zero, _root_.map_zero, add_zero,
      torusDolbeaultInterior_holoWedge_zero, map_smul]
  · change torusTotalInterior L z
        (torusTotalHoloWedge L ζ (torusTotalDolbeaultLof L (p + 1) q α)) +
      torusTotalHoloWedge L ζ
        (torusTotalInterior L z (torusTotalDolbeaultLof L (p + 1) q α)) =
      (oneCovectorToCLM ζ.val z) • torusTotalDolbeaultLof L (p + 1) q α
    rw [torusTotalHoloWedge_lof, torusTotalInterior_lof_succ,
      torusTotalInterior_lof_succ, torusTotalHoloWedge_lof,
      ← map_add, torusDolbeaultInterior_holoWedge_succ, map_smul]

/-- Left exterior multiplication by `(ζ, ξ) ∈ TorusInvOneForms E` on `TorusTotalDolbeault L`. -/
public def torusTotalOneWedge :
    TorusInvOneForms E →ₗ[ℂ] Module.End ℂ (TorusTotalDolbeault L) where
  toFun m := torusTotalHoloWedge L m.1 + torusTotalAntiWedge L m.2
  map_add' m₁ m₂ := by
    simp only [torusInvOneForms_fst_add, torusInvOneForms_snd_add, map_add]
    abel
  map_smul' c m := by
    simp only [torusInvOneForms_fst_smul, torusInvOneForms_snd_smul, map_smul,
      RingHom.id_apply, smul_add]

public theorem torusTotalOneWedge_sq_zero (m : TorusInvOneForms E) :
    torusTotalOneWedge L m * torusTotalOneWedge L m = 0 := by
  change (torusTotalHoloWedge L m.1 + torusTotalAntiWedge L m.2) *
    (torusTotalHoloWedge L m.1 + torusTotalAntiWedge L m.2) = 0
  rw [mul_add, add_mul, add_mul, torusTotalHoloWedge_sq_zero, torusTotalAntiWedge_sq_zero]
  trans (torusTotalHoloWedge L m.1 * torusTotalAntiWedge L m.2 +
    torusTotalAntiWedge L m.2 * torusTotalHoloWedge L m.1)
  · abel
  · exact torusTotalHoloWedge_antiWedge_anticomm L m.1 m.2

/-- Canonical `ℂ`-algebra action of `ExteriorAlgebra ℂ (TorusInvOneForms E)` on
`TorusTotalDolbeault L`. -/
public def torusInvExteriorAction :
    ExteriorAlgebra ℂ (TorusInvOneForms E) →ₐ[ℂ] Module.End ℂ (TorusTotalDolbeault L) :=
  ExteriorAlgebra.lift ℂ ⟨torusTotalOneWedge L, torusTotalOneWedge_sq_zero L⟩

@[simp]
public theorem torusInvExteriorAction_ι (m : TorusInvOneForms E) :
    torusInvExteriorAction L (ExteriorAlgebra.ι ℂ m) = torusTotalOneWedge L m := by
  unfold torusInvExteriorAction
  exact ExteriorAlgebra.lift_ι_apply ℂ (torusTotalOneWedge L) (torusTotalOneWedge_sq_zero L) m

omit [FiniteDimensional ℝ E] in
/-- Constant unit `(0, 0)` Dolbeault class `1 ∈ H^{0, 0}_{\bar\partial}(E ⧸ L)` inside
`TorusTotalDolbeault L`. -/
public def torusTotalUnit : TorusTotalDolbeault L :=
  torusTotalDolbeaultLof L 0 0 (torusDolbeaultClass L 0 0 (unitZeroCovector (E := E)))

/-- Canonical realization map `ExteriorAlgebra ℂ (TorusInvOneForms E) →ₗ[ℂ] TorusTotalDolbeault L`
acting on the unit `(0, 0)` Dolbeault class. -/
public def torusExteriorToDolbeault :
    ExteriorAlgebra ℂ (TorusInvOneForms E) →ₗ[ℂ] TorusTotalDolbeault L where
  toFun x := torusInvExteriorAction L x (torusTotalUnit L)
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply]
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def, map_mul, AlgHom.commutes,
      Module.End.mul_apply, Module.algebraMap_end_apply]

public theorem torusExteriorToDolbeault_contractLeft (z : E)
    (x : ExteriorAlgebra ℂ (TorusInvOneForms E)) :
    torusExteriorToDolbeault L
        (CliffordAlgebra.contractLeft (torusHolEvalDual z) x) =
      torusTotalInterior L z (torusExteriorToDolbeault L x) := by
  refine CliffordAlgebra.left_induction _
    (P := fun a : ExteriorAlgebra ℂ (TorusInvOneForms E) =>
      torusExteriorToDolbeault L (CliffordAlgebra.contractLeft (torusHolEvalDual z) a) =
        torusTotalInterior L z (torusExteriorToDolbeault L a))
    (fun r => by
      rw [CliffordAlgebra.contractLeft_algebraMap, _root_.map_zero]
      change 0 = torusTotalInterior L z
        (torusInvExteriorAction L (algebraMap ℂ _ r) (torusTotalUnit L))
      rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, torusTotalUnit,
        torusTotalInterior_lof_zero, smul_zero])
    (fun a b iha ihb => by
      simp only [map_add, iha, ihb])
    (fun a m iha => ?_) x
  have hmul : ∀ b : ExteriorAlgebra ℂ (TorusInvOneForms E),
      torusExteriorToDolbeault L (ExteriorAlgebra.ι ℂ m * b) =
        torusTotalOneWedge L m (torusExteriorToDolbeault L b) := by
    intro b
    change torusInvExteriorAction L (ExteriorAlgebra.ι ℂ m * b) (torusTotalUnit L) = _
    rw [map_mul, Module.End.mul_apply, torusInvExteriorAction_ι]
    rfl
  rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul]
  change (torusHolEvalDual z m) • torusExteriorToDolbeault L a -
      torusExteriorToDolbeault L
        (ExteriorAlgebra.ι ℂ m *
          CliffordAlgebra.contractLeft (torusHolEvalDual z) a) =
    torusTotalInterior L z (torusExteriorToDolbeault L (ExteriorAlgebra.ι ℂ m * a))
  rw [hmul, hmul, iha]
  let y := torusExteriorToDolbeault L a
  change (oneCovectorToCLM m.1.val z) • y -
      (torusTotalHoloWedge L m.1 (torusTotalInterior L z y) +
        torusTotalAntiWedge L m.2 (torusTotalInterior L z y)) =
    torusTotalInterior L z (torusTotalHoloWedge L m.1 y + torusTotalAntiWedge L m.2 y)
  have hcar :
      torusTotalInterior L z (torusTotalHoloWedge L m.1 y) +
        torusTotalHoloWedge L m.1 (torusTotalInterior L z y) =
      (oneCovectorToCLM m.1.val z) • y :=
    LinearMap.congr_fun (torusTotalKoszulCAR L z m.1) y
  have hanti :
      torusTotalInterior L z (torusTotalAntiWedge L m.2 y) +
        torusTotalAntiWedge L m.2 (torusTotalInterior L z y) = 0 :=
    LinearMap.congr_fun (torusTotalInterior_antiWedge_anticomm L z m.2) y
  rw [map_add, ← hcar, ← sub_eq_zero]
  trans (-(torusTotalInterior L z (torusTotalAntiWedge L m.2 y) +
    torusTotalAntiWedge L m.2 (torusTotalInterior L z y)))
  · abel
  · rw [hanti, neg_zero]

/-- **Basis-free HKR polyvector contraction intertwining**:
`torusExteriorToDolbeault L` intertwines Mathlib's `CliffordAlgebra.contractLeft` +
`ExteriorAlgebra.ι` HKR action (`torusModelHochschildAction`) with the genuine smooth Dolbeault
differential-form action `torusHochschildAction L`. -/
public theorem torusExteriorToDolbeault_intertwines_hochschildAction
    (u : TorusHochschildPolyvectors E) (x : ExteriorAlgebra ℂ (TorusInvOneForms E)) :
    torusExteriorToDolbeault L (torusModelHochschildAction u x) =
      torusHochschildAction L u (torusExteriorToDolbeault L x) := by
  suffices h :
      (torusExteriorToDolbeault L).comp (torusModelHochschildAction u) =
        (torusHochschildAction L u).comp (torusExteriorToDolbeault L) from
    LinearMap.congr_fun h x
  induction u using ExteriorAlgebra.induction with
  | algebraMap r =>
    apply LinearMap.ext
    intro y
    simp only [AlgHom.commutes, LinearMap.comp_apply, Module.algebraMap_end_apply, map_smul]
  | add u₁ u₂ ih₁ ih₂ =>
    apply LinearMap.ext
    intro y
    have h₁ := LinearMap.congr_fun ih₁ y
    have h₂ := LinearMap.congr_fun ih₂ y
    simp only [LinearMap.comp_apply] at h₁ h₂ ⊢
    simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul u₁ u₂ ih₁ ih₂ =>
    apply LinearMap.ext
    intro y
    have h₂ := LinearMap.congr_fun ih₂ y
    have h₁ := LinearMap.congr_fun ih₁ (torusModelHochschildAction u₂ y)
    simp only [LinearMap.comp_apply] at h₁ h₂ ⊢
    simp only [map_mul, Module.End.mul_apply, h₁, h₂]
  | ι v =>
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, torusModelHochschildAction_ι, torusHochschildAction_ι,
      torusModelHochschildGenOp,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.mulLeft_apply, map_add]
    congr 1
    · exact torusExteriorToDolbeault_contractLeft L v.1 y
    · change torusInvExteriorAction L
          (ExteriorAlgebra.ι ℂ (⟨0, v.2⟩ : TorusInvOneForms E) * y)
          (torusTotalUnit L) =
        torusTotalAntiWedge L v.2 (torusExteriorToDolbeault L y)
      rw [map_mul, Module.End.mul_apply, torusInvExteriorAction_ι]
      change (torusTotalHoloWedge L 0 + torusTotalAntiWedge L v.2)
          (torusExteriorToDolbeault L y) = _
      rw [(torusTotalHoloWedge L).map_zero, zero_add]

/-- Coordinate `ExteriorAlgebra` realization into `TorusTotalDolbeault L` attached to a complex
basis `B : Module.Basis (Fin d) ℂ E`. -/
public def coordDolbeaultMap {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ)) →ₗ[ℂ] TorusTotalDolbeault L :=
  (torusExteriorToDolbeault L).comp (coordToInvExterior B).toLinearMap

/-- **Coordinate `ExteriorAlgebra` HKR intertwining theorem**:
for any complex basis `B : Module.Basis (Fin d) ℂ E`, the coordinate `ExteriorAlgebra` HKR
contraction action `coordHochschildAction d` intertwines identically with the genuine smooth
differential-form Hochschild polyvector action `torusHochschildAction L` on
`TorusTotalDolbeault L`. -/
public theorem torusCoordHKR_intertwines
    {d : ℕ} (B : Module.Basis (Fin d) ℂ E)
    (u : ExteriorAlgebra ℂ (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)))
    (x : ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) :
    coordDolbeaultMap L B (coordHochschildAction d u x) =
      torusHochschildAction L (coordToTorusHochschild B u) (coordDolbeaultMap L B x) := by
  dsimp only [coordDolbeaultMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  have hc := LinearMap.congr_fun (coordToInvExterior_intertwines B u) x
  dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hc
  rw [hc]
  exact torusExteriorToDolbeault_intertwines_hochschildAction L (coordToTorusHochschild B u)
    (coordToInvExterior B x)

end TorusRealizationAndIntertwining
end KoszulAndCoordinateHKRComparison

end
end TruthMines.Core.Geometry.Hodge
