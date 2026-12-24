module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultContraction
public import TruthMines.Core.Geometry.Hodge.ComplexTori.Lefschetz
public import TruthMines.Core.Geometry.Hodge.HKR.SmoothAffineCap
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Harmonic and smooth Dolbeault polyvector contraction and HKR model equivalences on compact tori

On a compact complex torus `ComplexTorus L = E ⧸ L`, this module constructs the smooth Dolbeault
polyvector complex and its contraction pairing on smooth Dolbeault cohomology, lifts holomorphic
`(1, 0)`-interior contraction and `(0, 1)`-exterior multiplication to a `ℂ`-algebra action of the
harmonic polyvector exterior algebra on total smooth Dolbeault cohomology, and proves `ℂ`-linear
equivalences and intertwining theorems with `CliffordAlgebra.contractLeft` + `ExteriorAlgebra.ι`
HKR contraction models:

1. `TorusTotalDolbeault L`: the bigraded direct sum `⨁ pq : ℕ × ℕ, TorusDolbeaultCohomology L pq.1 pq.2`,
   shown under `[IsZLattice ℝ L]` to be finite-dimensional over `ℂ` of dimension
   `2 ^ (Module.finrank ℝ E) = 2 ^ (2 * Module.finrank ℂ E)` (`torusTotalDolbeaultFinite`,
   `finrank_torusTotalDolbeault`), equipped with `torusTotalInterior L` and `torusTotalAntiWedge L`.
2. `torusHochschildAction L`: the left `ℂ`-algebra action
   `TorusHochschildPolyvectors E →ₐ[ℂ] Module.End ℂ (TorusTotalDolbeault L)` of the harmonic
   polyvector exterior algebra `ExteriorAlgebra ℂ (TorusHochschildGen E)` (with
   `TorusHochschildGen E = LinearPair E ↥(torusPureCovectors 0 1)`), together with its intrinsic
   cohomology-generator counterpart `torusIntrinsicHochschildAction L` (`torusIntrinsicHochschildAction_ι`),
   the degree-`k` contraction operator `torusHochschildContraction L k γ`, and its `ℂ`-rank
   `torusHochschildContractionRank L k γ` matching Setup 2.7 of Bhattacharjee–Bhattacharya (2026),
   where `r(γ) = dim_ℂ im(− ⌟ γ : HT²(A) → H^{*,*}(A))` is the dimension of the image of degree-2
   polyvector contraction into `γ`.
3. `TorusPolyvectorDolbeaultCohomology L p q`: the smooth Dolbeault polyvector cohomology
   `H^{0, p}_{\bar\partial}(E ⧸ L, ⋀^q T^{1,0})` of `(A^{0, •}(E ⧸ L) ⊗_ℂ ⋀^q_ℂ E, ∂̄ ⊗ id)`,
   together with its smooth-form contraction pairing `torusPolyvectorCap`
   (`HT^{p, q} → H^{r, s} → H^{r - q, s + p}`), its degree-`k` and total `ℂ`-linear equivalences
   `torusPolyvectorDegreeEquiv` and `torusPolyvectorToHochschildEquiv` under `[IsZLattice ℝ L]`,
   and exact agreement `torusPolyvectorToHochschildEquiv_action` with `torusHochschildAction L`.
4. `torusExteriorToDolbeaultEquiv` and `coordDolbeaultEquiv`: canonical basis-free and
   complex-basis `ℂ`-linear equivalences identifying `ExteriorAlgebra ℂ (TorusInvOneForms E)` and
   `ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))` with `TorusTotalDolbeault L` under
   `[IsZLattice ℝ L]`, intertwining `torusHochschildAction L` with Mathlib's
   `CliffordAlgebra.contractLeft` + `ExteriorAlgebra.ι` HKR model and identifying
   `torusHochschildContractionRank L k` with the coordinate contraction rank
   (`torusHochschildContractionRank_eq_model`, `torusHochschildContractionRank_eq_coord`).

Multiplication and sign convention:
`torusHochschildAction L` is lifted as a left `ℂ`-algebra homomorphism into `Module.End ℂ`, so
`(u₁ * u₂) • α = u₁ • (u₂ • α)` and a decomposable tangent 2-vector `z ∧ w` acts as `ι_z ∘ ι_w`
(`w` acts first). By contrast, `Hochschild.exteriorContraction` in `HKR/SmoothAffineCap.lean`
follows the right-action Yoneda convention (`x ∧ y` acts as `ι_y ∘ ι_x`). On pure degree-`i`
tangent polyvectors the two conventions differ by the Koszul reversal sign
`(-1) ^ (i * (i - 1) / 2)`, proved in `leftDualExteriorAction_eq_signed_exteriorContraction`.

Scope note:
This module formalizes the smooth differential-geometric Dolbeault polyvector complex, its harmonic
exterior model, and their exterior contraction action on smooth Dolbeault cohomology of
`ComplexTorus L = E ⧸ L`; no derived-category `Ext^*_{X × X}(𝒪_Δ, 𝒪_Δ)` comparison, sheaf
cohomology comparison, or general curved-manifold Duflo–Kontsevich twist is asserted.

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

public instance (priority := 2000) instAltAddCommGroup
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    AddCommGroup (Alt k F) :=
  ContinuousAlternatingMap.instAddCommGroup

public instance (priority := 3000) instPureCovectorsAddCommGroup
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] (p q : ℕ) :
    AddCommGroup ↥(torusPureCovectors (E := F) p q) :=
  (torusPureCovectors (E := F) p q).addCommGroup

public instance (priority := 3000) instPureCovectorsAddCommMonoid
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] (p q : ℕ) :
    AddCommMonoid ↥(torusPureCovectors (E := F) p q) :=
  @AddCommGroup.toAddCommMonoid ↥(torusPureCovectors (E := F) p q)
    (instPureCovectorsAddCommGroup p q)

public instance (priority := 3000) instPureCovectorsModule
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] (p q : ℕ) :
    Module ℂ ↥(torusPureCovectors (E := F) p q) where
  smul c x := ⟨c • x.1, Submodule.smul_mem _ c x.2⟩
  one_smul x := Subtype.ext (one_smul ℂ x.1)
  mul_smul c₁ c₂ x := Subtype.ext (mul_smul c₁ c₂ x.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c x y := Subtype.ext (smul_add c x.1 y.1)
  add_smul c₁ c₂ x := Subtype.ext (add_smul c₁ c₂ x.1)
  zero_smul x := Subtype.ext (zero_smul ℂ x.1)

public instance (priority := 3000) instTorusSmoothFormAddCommGroup
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℤ F) [DiscreteTopology L] (k : ℕ) :
    AddCommGroup (TorusSmoothForm L k) :=
  letI : AddCommGroup ((x : ComplexTorus L) → (TorusTangent L x) [⋀^Fin k]→L[ℝ] ℂ) :=
    Pi.addCommGroup
  (torusSmoothForms L k).addCommGroup

public instance (priority := 3000) instTorusDolbeaultAddCommGroup
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] (L : Submodule ℤ F) [DiscreteTopology L] (p q : ℕ) :
    AddCommGroup (TorusDolbeaultCohomology L p q) :=
  Submodule.Quotient.addCommGroup (torusDolbeaultExact L p q)

public instance (priority := 3000) instTorusDolbeaultAddCommMonoid
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] (L : Submodule ℤ F) [DiscreteTopology L] (p q : ℕ) :
    AddCommMonoid (TorusDolbeaultCohomology L p q) :=
  @AddCommGroup.toAddCommMonoid (TorusDolbeaultCohomology L p q)
    (instTorusDolbeaultAddCommGroup L p q)

public instance (priority := 3000) instTorusDolbeaultModule
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] (L : Submodule ℤ F) [DiscreteTopology L] (p q : ℕ) :
    Module ℂ (TorusDolbeaultCohomology L p q) :=
  Submodule.Quotient.module' (torusDolbeaultExact L p q)

section LinearPairAndGenericModelAction

/-- Direct-sum pair of `ℂ`-modules avoiding `Prod` additive-instance diamonds when components carry
`local` `AddCommGroup` instances. -/
@[ext]
public structure LinearPair (A B : Type*) where
  /-- First component. -/
  fst : A
  /-- Second component. -/
  snd : B

section LinearPairInstances

variable {A B C D : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]

public instance linearPairAddCommGroup : AddCommGroup (LinearPair A B) where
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

public instance linearPairModule : Module ℂ (LinearPair A B) where
  smul c a := ⟨c • a.1, c • a.2⟩
  one_smul a := by ext <;> exact one_smul ℂ _
  mul_smul c₁ c₂ a := by ext <;> exact mul_smul c₁ c₂ _
  smul_zero c := by ext <;> exact smul_zero c
  smul_add c a b := by ext <;> exact smul_add c _ _
  add_smul c₁ c₂ a := by ext <;> exact add_smul c₁ c₂ _
  zero_smul a := by ext <;> exact zero_smul ℂ _

omit [Module ℂ A] [Module ℂ B] in
@[simp] public theorem LinearPair.fst_zero : (0 : LinearPair A B).fst = 0 := rfl

omit [Module ℂ A] [Module ℂ B] in
@[simp] public theorem LinearPair.snd_zero : (0 : LinearPair A B).snd = 0 := rfl

omit [Module ℂ A] [Module ℂ B] in
@[simp] public theorem LinearPair.fst_add (a b : LinearPair A B) :
    (a + b).fst = a.fst + b.fst := rfl

omit [Module ℂ A] [Module ℂ B] in
@[simp] public theorem LinearPair.snd_add (a b : LinearPair A B) :
    (a + b).snd = a.snd + b.snd := rfl

@[simp] public theorem LinearPair.fst_smul (c : ℂ) (a : LinearPair A B) :
    (c • a).fst = c • a.fst := rfl

@[simp] public theorem LinearPair.snd_smul (c : ℂ) (a : LinearPair A B) :
    (c • a).snd = c • a.snd := rfl

/-- First projection as a `ℂ`-linear map. -/
@[expose]
public def LinearPair.fstLM (A B : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] : LinearPair A B →ₗ[ℂ] A where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Second projection as a `ℂ`-linear map. -/
@[expose]
public def LinearPair.sndLM (A B : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] : LinearPair A B →ₗ[ℂ] B where
  toFun p := p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- First-factor inclusion `a ↦ ⟨a, 0⟩`. -/
@[expose]
public def LinearPair.inl (A B : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] : A →ₗ[ℂ] LinearPair A B where
  toFun a := ⟨a, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Second-factor inclusion `b ↦ ⟨0, b⟩`. -/
@[expose]
public def LinearPair.inr (A B : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] : B →ₗ[ℂ] LinearPair A B where
  toFun b := ⟨0, b⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp] public theorem LinearPair.fstLM_apply (p : LinearPair A B) :
    LinearPair.fstLM A B p = p.1 := by rfl

@[simp] public theorem LinearPair.sndLM_apply (p : LinearPair A B) :
    LinearPair.sndLM A B p = p.2 := by rfl

@[simp] public theorem LinearPair.inl_apply (a : A) :
    LinearPair.inl A B a = ⟨a, 0⟩ := by rfl

@[simp] public theorem LinearPair.inr_apply (b : B) :
    LinearPair.inr A B b = ⟨0, b⟩ := by rfl

/-- Canonical `ℂ`-linear equivalence `(A × B) ≃ₗ[ℂ] LinearPair A B`. -/
@[expose]
public def LinearPair.prodEquiv (A B : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] : (A × B) ≃ₗ[ℂ] LinearPair A B where
  toFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := (p.1, p.2)
  left_inv p := Prod.ext rfl rfl
  right_inv p := by ext <;> rfl

/-- Componentwise `ℂ`-linear equivalence on `LinearPair`. -/
@[expose]
public def LinearPair.congrEquiv (e₁ : A ≃ₗ[ℂ] C) (e₂ : B ≃ₗ[ℂ] D) :
    LinearPair A B ≃ₗ[ℂ] LinearPair C D where
  toFun p := ⟨e₁ p.1, e₂ p.2⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  invFun q := ⟨e₁.symm q.1, e₂.symm q.2⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp

end LinearPairInstances

/-- Lift a `ℂ`-linear equivalence `e : M₁ ≃ₗ[ℂ] M₂` to a `ℂ`-algebra equivalence on
`ExteriorAlgebra ℂ`. -/
@[expose]
public def exteriorAlgebraMapEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (e : M₁ ≃ₗ[ℂ] M₂) :
    ExteriorAlgebra ℂ M₁ ≃ₐ[ℂ] ExteriorAlgebra ℂ M₂ :=
  AlgEquiv.ofAlgHom
    (ExteriorAlgebra.map e.toLinearMap)
    (ExteriorAlgebra.map e.symm.toLinearMap)
    (by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro x
      simp)
    (by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro x
      simp)

@[simp]
public theorem exteriorAlgebraMapEquiv_toAlgHom {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (e : M₁ ≃ₗ[ℂ] M₂) :
    (exteriorAlgebraMapEquiv e).toAlgHom = ExteriorAlgebra.map e.toLinearMap := by
  rfl

@[simp]
public theorem exteriorAlgebraMapEquiv_symm {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (e : M₁ ≃ₗ[ℂ] M₂) :
    (exteriorAlgebraMapEquiv e).symm = exteriorAlgebraMapEquiv e.symm := by
  rfl

private theorem exteriorMap_ιMulti {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (f : M₁ →ₗ[ℂ] M₂) (k : ℕ) (g : Fin k → M₁) :
    ExteriorAlgebra.map f (ExteriorAlgebra.ιMulti ℂ k g) =
      ExteriorAlgebra.ιMulti ℂ k (f ∘ g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      map_mul, ExteriorAlgebra.map_apply_ι]
    congr 1
    exact ih (Matrix.vecTail g)

private theorem exteriorMap_mem_power {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (f : M₁ →ₗ[ℂ] M₂) (k : ℕ)
    {x : ExteriorAlgebra ℂ M₁} (hx : x ∈ ⋀[ℂ]^k M₁) :
    ExteriorAlgebra.map f x ∈ ⋀[ℂ]^k M₂ := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree ℂ k] at hx
  refine Submodule.span_induction (p := fun y _ => ExteriorAlgebra.map f y ∈ ⋀[ℂ]^k M₂)
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by simpa [map_add] using add_mem h₁ h₂)
    (fun c _ _ h₁ => by simpa [map_smul] using Submodule.smul_mem _ c h₁) hx
  rintro _ ⟨g, rfl⟩
  rw [exteriorMap_ιMulti]
  exact ExteriorAlgebra.ιMulti_range ℂ k (Set.mem_range_self _)

/-- Degree-`k` `ℂ`-linear equivalence induced on `⋀[ℂ]^k` by a `ℂ`-linear equivalence. -/
public def exteriorPowerMapEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (e : M₁ ≃ₗ[ℂ] M₂) (k : ℕ) :
    ↥(⋀[ℂ]^k M₁) ≃ₗ[ℂ] ↥(⋀[ℂ]^k M₂) where
  toFun x := ⟨ExteriorAlgebra.map e.toLinearMap x.val, exteriorMap_mem_power e.toLinearMap k x.2⟩
  map_add' x y := Subtype.ext (map_add (ExteriorAlgebra.map e.toLinearMap) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (ExteriorAlgebra.map e.toLinearMap) c x.val)
  invFun y :=
    ⟨ExteriorAlgebra.map e.symm.toLinearMap y.val, exteriorMap_mem_power e.symm.toLinearMap k y.2⟩
  left_inv x := Subtype.ext ((exteriorAlgebraMapEquiv e).left_inv x.val)
  right_inv y := Subtype.ext ((exteriorAlgebraMapEquiv e).right_inv y.val)

section UnifiedPairModelAction

/-- Generic degree-1 HKR model generator `(t, ω₂) ↦ ι_{ev(t)} + ((0, ω₂) ∧ ·)` on
`ExteriorAlgebra ℂ (LinearPair Ω₁ Ω₂)`. -/
public def pairHochschildGenOp {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup Ω₁] [Module ℂ Ω₁] [AddCommGroup Ω₂] [Module ℂ Ω₂]
    (ev : T →ₗ[ℂ] Module.Dual ℂ Ω₁) :
    LinearPair T Ω₂ →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ (LinearPair Ω₁ Ω₂)) where
  toFun p :=
    CliffordAlgebra.contractLeft ((ev p.1).comp (LinearPair.fstLM Ω₁ Ω₂)) +
      LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (LinearPair.inr Ω₁ Ω₂ p.2))
  map_add' p₁ p₂ := by
    apply LinearMap.ext
    intro x
    simp only [LinearPair.fst_add, LinearPair.snd_add, map_add, LinearMap.add_comp,
      LinearMap.add_apply, LinearMap.mulLeft_apply, add_mul]
    abel
  map_smul' c p := by
    apply LinearMap.ext
    intro x
    simp only [LinearPair.fst_smul, LinearPair.snd_smul, map_smul, LinearMap.smul_comp,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply, RingHom.id_apply,
      smul_mul_assoc, smul_add]

public theorem pairHochschildGenOp_sq_zero {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup Ω₁] [Module ℂ Ω₁] [AddCommGroup Ω₂] [Module ℂ Ω₂]
    (ev : T →ₗ[ℂ] Module.Dual ℂ Ω₁) (p : LinearPair T Ω₂) :
    pairHochschildGenOp ev p * pairHochschildGenOp ev p = 0 := by
  apply LinearMap.ext
  intro x
  let δ := (ev p.1).comp (LinearPair.fstLM Ω₁ Ω₂)
  let m₀ : LinearPair Ω₁ Ω₂ := LinearPair.inr Ω₁ Ω₂ p.2
  simp only [Module.End.mul_apply, LinearMap.zero_apply, pairHochschildGenOp,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.mulLeft_apply]
  rw [map_add, mul_add]
  have h1 : CliffordAlgebra.contractLeft δ (CliffordAlgebra.contractLeft δ x) = 0 :=
    CliffordAlgebra.contractLeft_contractLeft δ x
  have h2 : ExteriorAlgebra.ι ℂ m₀ * (ExteriorAlgebra.ι ℂ m₀ * x) = 0 := by
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  have h3 : CliffordAlgebra.contractLeft δ (ExteriorAlgebra.ι ℂ m₀ * x) =
      -(ExteriorAlgebra.ι ℂ m₀ * CliffordAlgebra.contractLeft δ x) := by
    have hc := CliffordAlgebra.contractLeft_ι_mul δ m₀ x
    have hd0 : δ m₀ = 0 := by simp [δ, m₀]
    rw [hc, hd0, zero_smul, zero_sub]
  rw [h1, h2, h3]
  abel

/-- Generic algebraic HKR polyvector action on `ExteriorAlgebra ℂ (LinearPair Ω₁ Ω₂)`. -/
public def pairHochschildAction {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup Ω₁] [Module ℂ Ω₁] [AddCommGroup Ω₂] [Module ℂ Ω₂]
    (ev : T →ₗ[ℂ] Module.Dual ℂ Ω₁) :
    ExteriorAlgebra ℂ (LinearPair T Ω₂) →ₐ[ℂ]
      Module.End ℂ (ExteriorAlgebra ℂ (LinearPair Ω₁ Ω₂)) :=
  ExteriorAlgebra.lift ℂ ⟨pairHochschildGenOp ev, pairHochschildGenOp_sq_zero ev⟩

@[simp]
public theorem pairHochschildAction_ι {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup Ω₁] [Module ℂ Ω₁] [AddCommGroup Ω₂] [Module ℂ Ω₂]
    (ev : T →ₗ[ℂ] Module.Dual ℂ Ω₁) (p : LinearPair T Ω₂) :
    pairHochschildAction ev (ExteriorAlgebra.ι ℂ p) = pairHochschildGenOp ev p :=
  ExteriorAlgebra.lift_ι_apply ℂ (pairHochschildGenOp ev) (pairHochschildGenOp_sq_zero ev) p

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
    (fun a b iha ihb => by simp only [map_add, iha, ihb])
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

public theorem pairHochschildAction_intertwines
    {T₁ Ω₁ Ω₂ T' Ω₁' Ω₂' : Type*}
    [AddCommGroup T₁] [Module ℂ T₁] [AddCommGroup Ω₁] [Module ℂ Ω₁] [AddCommGroup Ω₂] [Module ℂ Ω₂]
    [AddCommGroup T'] [Module ℂ T'] [AddCommGroup Ω₁'] [Module ℂ Ω₁']
    [AddCommGroup Ω₂'] [Module ℂ Ω₂']
    (ev : T₁ →ₗ[ℂ] Module.Dual ℂ Ω₁) (ev' : T' →ₗ[ℂ] Module.Dual ℂ Ω₁')
    (fT : T₁ →ₗ[ℂ] T') (f₁ : Ω₁ →ₗ[ℂ] Ω₁') (f₂ : Ω₂ →ₗ[ℂ] Ω₂')
    (hev : ∀ t w, ev' (fT t) (f₁ w) = ev t w)
    (u : ExteriorAlgebra ℂ (LinearPair T₁ Ω₂)) :
    let φΩ : LinearPair Ω₁ Ω₂ →ₗ[ℂ] LinearPair Ω₁' Ω₂' :=
      { toFun := fun p => ⟨f₁ p.1, f₂ p.2⟩
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp }
    let φT : LinearPair T₁ Ω₂ →ₗ[ℂ] LinearPair T' Ω₂' :=
      { toFun := fun p => ⟨fT p.1, f₂ p.2⟩
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp }
    (ExteriorAlgebra.map φΩ).toLinearMap.comp (pairHochschildAction ev u) =
      (pairHochschildAction ev' (ExteriorAlgebra.map φT u)).comp
        (ExteriorAlgebra.map φΩ).toLinearMap := by
  intro φΩ φT
  induction u using ExteriorAlgebra.induction with
  | algebraMap r =>
    apply LinearMap.ext; intro x
    simp only [AlgHom.commutes, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Module.algebraMap_end_apply, map_smul]
  | add u₁ u₂ ih₁ ih₂ =>
    apply LinearMap.ext; intro x
    have h₁ := LinearMap.congr_fun ih₁ x
    have h₂ := LinearMap.congr_fun ih₂ x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_add,
      LinearMap.add_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | mul u₁ u₂ ih₁ ih₂ =>
    apply LinearMap.ext; intro x
    have h₂ := LinearMap.congr_fun ih₂ x
    have h₁ := LinearMap.congr_fun ih₁ (pairHochschildAction ev u₂ x)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      Module.End.mul_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | ι p =>
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, pairHochschildAction_ι,
      ExteriorAlgebra.map_apply_ι, pairHochschildGenOp, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, LinearMap.mulLeft_apply, map_add]
    congr 1
    · have hdual : ((ev' (fT p.1)).comp (LinearPair.fstLM Ω₁' Ω₂')).comp φΩ =
          (ev p.1).comp (LinearPair.fstLM Ω₁ Ω₂) := by
        apply LinearMap.ext; intro q
        exact hev p.1 q.1
      rw [← hdual]
      exact exteriorMap_contractLeft φΩ _ x
    · rw [map_mul, ExteriorAlgebra.map_apply_ι]
      have hinr : φΩ (LinearPair.inr Ω₁ Ω₂ p.2) = LinearPair.inr Ω₁' Ω₂' (f₂ p.2) := by
        ext <;> simp [φΩ]
      rw [hinr]
      rfl

end UnifiedPairModelAction

section BasisFreeExteriorKunneth

private def exteriorParityInvolution (A : Type*) [AddCommGroup A] [Module ℂ A] :
    ExteriorAlgebra ℂ A →ₐ[ℂ] ExteriorAlgebra ℂ A :=
  ExteriorAlgebra.map (-LinearMap.id)

private def pairKunnethGenOp (B A : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] :
    LinearPair B A →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ A ⊗[ℂ] ExteriorAlgebra ℂ B) where
  toFun p :=
    TensorProduct.map (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ p.2)) LinearMap.id +
      TensorProduct.map (exteriorParityInvolution A).toLinearMap
        (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ p.1))
  map_add' p₁ p₂ := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearPair.fst_add, LinearPair.snd_add, map_add, LinearMap.add_apply,
      TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  map_smul' c p := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearPair.fst_smul, LinearPair.snd_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, RingHom.id_apply, smul_mul_assoc, TensorProduct.smul_tmul',
      smul_add]
    rw [← TensorProduct.smul_tmul c (exteriorParityInvolution A u)]

private theorem pairKunnethGenOp_sq_zero (B A : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (p : LinearPair B A) :
    pairKunnethGenOp B A p * pairKunnethGenOp B A p = 0 := by
  apply TensorProduct.ext'
  intro u v
  simp only [Module.End.mul_apply, LinearMap.zero_apply, pairKunnethGenOp,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, TensorProduct.map_tmul,
    LinearMap.mulLeft_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply]
  have h1 : ExteriorAlgebra.ι ℂ p.2 * (ExteriorAlgebra.ι ℂ p.2 * u) = 0 := by
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  have h2 : ExteriorAlgebra.ι ℂ p.1 * (ExteriorAlgebra.ι ℂ p.1 * v) = 0 := by
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  have h3 : exteriorParityInvolution A (ExteriorAlgebra.ι ℂ p.2 * u) =
      -(ExteriorAlgebra.ι ℂ p.2 * exteriorParityInvolution A u) := by
    unfold exteriorParityInvolution
    rw [map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.neg_apply, LinearMap.id_apply,
      map_neg, neg_mul]
  rw [h1, h2, h3, TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul]
  abel

private def pairKunnethInvMap (B A : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] :
    ExteriorAlgebra ℂ (LinearPair B A) →ₗ[ℂ] (ExteriorAlgebra ℂ A ⊗[ℂ] ExteriorAlgebra ℂ B) where
  toFun w :=
    ExteriorAlgebra.lift ℂ ⟨pairKunnethGenOp B A, pairKunnethGenOp_sq_zero B A⟩ w (1 ⊗ₜ[ℂ] 1)
  map_add' w₁ w₂ := by simp only [map_add, LinearMap.add_apply]
  map_smul' c w := by
    rw [RingHom.id_apply, Algebra.smul_def, map_mul, AlgHom.commutes,
      Module.End.mul_apply, Module.algebraMap_end_apply]

/-- Basis-free Künneth multiplication `(u, v) ↦ map inr u * map inl v` from
`ExteriorAlgebra ℂ A ⊗[ℂ] ExteriorAlgebra ℂ B` onto `ExteriorAlgebra ℂ (LinearPair B A)`. -/
public def linearPairExteriorEquiv (B A : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] :
    (ExteriorAlgebra ℂ A ⊗[ℂ] ExteriorAlgebra ℂ B) ≃ₗ[ℂ] ExteriorAlgebra ℂ (LinearPair B A) := by
  let ψ : (ExteriorAlgebra ℂ A ⊗[ℂ] ExteriorAlgebra ℂ B) →ₗ[ℂ]
      ExteriorAlgebra ℂ (LinearPair B A) :=
    TensorProduct.lift ((LinearMap.mul ℂ (ExteriorAlgebra ℂ (LinearPair B A))).compl₁₂
      (ExteriorAlgebra.map (LinearPair.inr B A)).toLinearMap
      (ExteriorAlgebra.map (LinearPair.inl B A)).toLinearMap)
  let φ := pairKunnethInvMap B A
  have hφ1 : φ 1 = 1 ⊗ₜ[ℂ] 1 := by
    change ExteriorAlgebra.lift ℂ ⟨pairKunnethGenOp B A, pairKunnethGenOp_sq_zero B A⟩
        1 (1 ⊗ₜ[ℂ] 1) = _
    rw [map_one, Module.End.one_apply]
  have hψ1 : ψ (1 ⊗ₜ[ℂ] 1) = 1 := by
    change ExteriorAlgebra.map (LinearPair.inr B A) 1 *
      ExteriorAlgebra.map (LinearPair.inl B A) 1 = 1
    simp
  have hφ_mul : ∀ (p : LinearPair B A) (w : ExteriorAlgebra ℂ (LinearPair B A)),
      φ (ExteriorAlgebra.ι ℂ p * w) = pairKunnethGenOp B A p (φ w) := by
    intro p w
    change ExteriorAlgebra.lift ℂ ⟨pairKunnethGenOp B A, pairKunnethGenOp_sq_zero B A⟩
        (ExteriorAlgebra.ι ℂ p * w) (1 ⊗ₜ[ℂ] 1) = _
    rw [map_mul, Module.End.mul_apply, ExteriorAlgebra.lift_ι_apply]
    rfl
  have hφ_inl : ∀ v : ExteriorAlgebra ℂ B,
      φ (ExteriorAlgebra.map (LinearPair.inl B A) v) = 1 ⊗ₜ[ℂ] v := by
    refine CliffordAlgebra.left_induction _
      (P := fun v => φ (ExteriorAlgebra.map (LinearPair.inl B A) v) = 1 ⊗ₜ[ℂ] v)
      (fun r => by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, hφ1,
          ← TensorProduct.tmul_smul, ← Algebra.algebraMap_eq_smul_one])
      (fun x y hx hy => by rw [map_add, map_add, hx, hy, TensorProduct.tmul_add])
      (fun v b ih => ?_)
    change φ (ExteriorAlgebra.map (LinearPair.inl B A) (ExteriorAlgebra.ι ℂ b * v)) = _
    rw [map_mul, ExteriorAlgebra.map_apply_ι, hφ_mul, ih]
    simp [pairKunnethGenOp, exteriorParityInvolution]
  have hleft : ∀ z : ExteriorAlgebra ℂ A ⊗[ℂ] ExteriorAlgebra ℂ B, φ (ψ z) = z := by
    intro z
    refine TensorProduct.inductionOn z ?_ (fun x y hx hy => by simp only [map_add, hx, hy])
    intro u v
    refine CliffordAlgebra.left_induction _
      (P := fun u' => φ (ψ (u' ⊗ₜ[ℂ] v)) = u' ⊗ₜ[ℂ] v)
      (fun r => by
        change φ (ExteriorAlgebra.map (LinearPair.inr B A) (algebraMap ℂ _ r) *
            ExteriorAlgebra.map (LinearPair.inl B A) v) = (algebraMap ℂ _ r) ⊗ₜ[ℂ] v
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          map_smul, hφ_inl, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one])
      (fun x y hx hy => by rw [TensorProduct.add_tmul, map_add, map_add, hx, hy])
      (fun u' a ih => ?_) u
    change φ (ExteriorAlgebra.map (LinearPair.inr B A) (ExteriorAlgebra.ι ℂ a * u') *
        ExteriorAlgebra.map (LinearPair.inl B A) v) = (ExteriorAlgebra.ι ℂ a * u') ⊗ₜ[ℂ] v
    rw [_root_.map_mul (ExteriorAlgebra.map (LinearPair.inr B A)), ExteriorAlgebra.map_apply_ι,
      mul_assoc, hφ_mul]
    change pairKunnethGenOp B A (LinearPair.inr B A a) (φ (ψ (u' ⊗ₜ[ℂ] v))) = _
    rw [ih]
    simp [pairKunnethGenOp]
  have hswap_parity : ∀ (b : B) (u : ExteriorAlgebra ℂ A),
      ExteriorAlgebra.map (LinearPair.inr B A) (exteriorParityInvolution A u) *
          ExteriorAlgebra.ι ℂ (LinearPair.inl B A b) =
        ExteriorAlgebra.ι ℂ (LinearPair.inl B A b) *
          ExteriorAlgebra.map (LinearPair.inr B A) u := by
    intro b
    refine CliffordAlgebra.left_induction _
      (P := fun u =>
        ExteriorAlgebra.map (LinearPair.inr B A) (exteriorParityInvolution A u) *
            ExteriorAlgebra.ι ℂ (LinearPair.inl B A b) =
          ExteriorAlgebra.ι ℂ (LinearPair.inl B A b) *
            ExteriorAlgebra.map (LinearPair.inr B A) u)
      (fun r => by
        rw [(exteriorParityInvolution A).commutes,
          (ExteriorAlgebra.map (LinearPair.inr B A)).commutes,
          Algebra.commutes])
      (fun x y hx hy => by simp only [map_add, add_mul, mul_add, hx, hy])
      (fun u a ih => ?_)
    change ExteriorAlgebra.map (LinearPair.inr B A)
        (exteriorParityInvolution A (ExteriorAlgebra.ι ℂ a * u)) *
          ExteriorAlgebra.ι ℂ (LinearPair.inl B A b) =
      ExteriorAlgebra.ι ℂ (LinearPair.inl B A b) *
        ExteriorAlgebra.map (LinearPair.inr B A) (ExteriorAlgebra.ι ℂ a * u)
    have hpar : exteriorParityInvolution A (ExteriorAlgebra.ι ℂ a * u) =
        -(ExteriorAlgebra.ι ℂ a * exteriorParityInvolution A u) := by
      unfold exteriorParityInvolution
      rw [map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.neg_apply, LinearMap.id_apply,
        map_neg, neg_mul]
    have hanti :
        ExteriorAlgebra.ι ℂ (LinearPair.inr B A a) *
            ExteriorAlgebra.ι ℂ (LinearPair.inl B A b) +
          ExteriorAlgebra.ι ℂ (LinearPair.inl B A b) *
            ExteriorAlgebra.ι ℂ (LinearPair.inr B A a) = 0 := by
      have hsq := ExteriorAlgebra.ι_sq_zero (R := ℂ) (⟨b, a⟩ : LinearPair B A)
      have hsplit : (⟨b, a⟩ : LinearPair B A) = LinearPair.inl B A b + LinearPair.inr B A a := by
        ext <;> simp
      rw [hsplit, map_add, mul_add, add_mul, add_mul,
        ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
      exact hsq
    have hneg :
        -(ExteriorAlgebra.ι ℂ (LinearPair.inr B A a) *
            ExteriorAlgebra.ι ℂ (LinearPair.inl B A b)) =
          ExteriorAlgebra.ι ℂ (LinearPair.inl B A b) *
            ExteriorAlgebra.ι ℂ (LinearPair.inr B A a) :=
      neg_eq_iff_add_eq_zero.2 hanti
    rw [hpar, map_neg, map_mul, ExteriorAlgebra.map_apply_ι, neg_mul, mul_assoc, ih,
      ← mul_assoc, ← neg_mul, hneg, mul_assoc, map_mul, ExteriorAlgebra.map_apply_ι]
  have hψ_gen : ∀ (p : LinearPair B A) (t : ExteriorAlgebra ℂ A ⊗[ℂ] ExteriorAlgebra ℂ B),
      ψ (pairKunnethGenOp B A p t) = ExteriorAlgebra.ι ℂ p * ψ t := by
    intro p t
    refine TensorProduct.inductionOn t ?_
      (fun x y hx hy => by simp only [map_add, mul_add, hx, hy])
    intro u v
    change ψ ((ExteriorAlgebra.ι ℂ p.2 * u) ⊗ₜ[ℂ] v +
        exteriorParityInvolution A u ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ p.1 * v)) = _
    rw [map_add]
    change ExteriorAlgebra.map (LinearPair.inr B A) (ExteriorAlgebra.ι ℂ p.2 * u) *
          ExteriorAlgebra.map (LinearPair.inl B A) v +
        ExteriorAlgebra.map (LinearPair.inr B A) (exteriorParityInvolution A u) *
          ExteriorAlgebra.map (LinearPair.inl B A) (ExteriorAlgebra.ι ℂ p.1 * v) =
      ExteriorAlgebra.ι ℂ p *
        (ExteriorAlgebra.map (LinearPair.inr B A) u *
          ExteriorAlgebra.map (LinearPair.inl B A) v)
    rw [map_mul, ExteriorAlgebra.map_apply_ι, map_mul, ExteriorAlgebra.map_apply_ι,
      ← mul_assoc (ExteriorAlgebra.map (LinearPair.inr B A) (exteriorParityInvolution A u)),
      hswap_parity p.1 u]
    have hp : p = LinearPair.inr B A p.2 + LinearPair.inl B A p.1 := by ext <;> simp
    conv_rhs => rw [hp, map_add, add_mul]
    simp only [mul_assoc]
  have hright : ∀ w : ExteriorAlgebra ℂ (LinearPair B A), ψ (φ w) = w := by
    refine CliffordAlgebra.left_induction _
      (P := fun w => ψ (φ w) = w)
      (fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hφ1, hψ1,
          ← Algebra.algebraMap_eq_smul_one])
      (fun x y hx hy => by simp only [map_add, hx, hy])
      (fun w p ih => by
        change ψ (φ (ExteriorAlgebra.ι ℂ p * w)) = ExteriorAlgebra.ι ℂ p * w
        rw [hφ_mul, hψ_gen, ih])
  exact LinearEquiv.ofLinearMap ψ φ (LinearMap.ext hright) (LinearMap.ext hleft)

@[simp]
public theorem linearPairExteriorEquiv_tmul (B A : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (u : ExteriorAlgebra ℂ A) (v : ExteriorAlgebra ℂ B) :
    linearPairExteriorEquiv B A (u ⊗ₜ[ℂ] v) =
      ExteriorAlgebra.map (LinearPair.inr B A) u *
        ExteriorAlgebra.map (LinearPair.inl B A) v := by
  rfl

end BasisFreeExteriorKunneth

section AffineHKRContractionSignBridge

/-- Left `ℂ`-algebra contraction action of `ExteriorAlgebra ℂ (Module.Dual ℂ V)` on
`ExteriorAlgebra ℂ V` via `CliffordAlgebra.contractLeft`, where `(f₁ * f₂) • w = f₁ • (f₂ • w)`. -/
public def leftDualExteriorAction (V : Type) [AddCommGroup V] [Module ℂ V] :
    ExteriorAlgebra ℂ (Module.Dual ℂ V) →ₐ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ V) :=
  ExteriorAlgebra.lift ℂ
    ⟨{ toFun := fun f => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) f
       map_add' := fun f₁ f₂ => LinearMap.ext fun x => by simp
       map_smul' := fun c f => LinearMap.ext fun x => by simp },
     fun f => LinearMap.ext fun x => CliffordAlgebra.contractLeft_contractLeft f x⟩

@[simp]
public theorem leftDualExteriorAction_ι (V : Type) [AddCommGroup V] [Module ℂ V]
    (f : Module.Dual ℂ V) (w : ExteriorAlgebra ℂ V) :
    leftDualExteriorAction V (ExteriorAlgebra.ι ℂ f) w =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ V)) f w := by
  unfold leftDualExteriorAction
  rw [ExteriorAlgebra.lift_ι_apply]
  rfl

private theorem contractLeft_comm_ιMulti (V : Type) [AddCommGroup V] [Module ℂ V]
    (f : Module.Dual ℂ V) :
    ∀ (j : ℕ) (g : Fin j → Module.Dual ℂ V) (z : ExteriorAlgebra ℂ V),
      CliffordAlgebra.contractLeft f
          (leftDualExteriorAction V (ExteriorAlgebra.ιMulti ℂ j g) z) =
        ((-1 : ℂ) ^ j) •
          leftDualExteriorAction V (ExteriorAlgebra.ιMulti ℂ j g)
            (CliffordAlgebra.contractLeft f z)
  | 0, g, z => by simp [ExteriorAlgebra.ιMulti_zero_apply]
  | j + 1, g, z => by
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, Module.End.mul_apply,
      leftDualExteriorAction_ι, CliffordAlgebra.contractLeft_comm,
      contractLeft_comm_ιMulti V f j (Matrix.vecTail g) z, map_smul,
      pow_succ', neg_mul, one_mul, neg_smul,
      Module.End.mul_apply, leftDualExteriorAction_ι]

private theorem contractLeft_comm_leftDualExteriorAction (V : Type) [AddCommGroup V] [Module ℂ V]
    (f : Module.Dual ℂ V) (j : ℕ) {y : ExteriorAlgebra ℂ (Module.Dual ℂ V)}
    (hy : y ∈ ⋀[ℂ]^j (Module.Dual ℂ V)) (z : ExteriorAlgebra ℂ V) :
    CliffordAlgebra.contractLeft f (leftDualExteriorAction V y z) =
      ((-1 : ℂ) ^ j) • leftDualExteriorAction V y (CliffordAlgebra.contractLeft f z) := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree ℂ j] at hy
  refine Submodule.span_induction
    (p := fun y _ => ∀ z : ExteriorAlgebra ℂ V,
      CliffordAlgebra.contractLeft f (leftDualExteriorAction V y z) =
        ((-1 : ℂ) ^ j) • leftDualExteriorAction V y (CliffordAlgebra.contractLeft f z))
    ?_ (fun _ => by simp)
    (fun u₁ u₂ _ _ h₁ h₂ z => by
      simp only [map_add, LinearMap.add_apply, h₁ z, h₂ z, smul_add])
    (fun c u _ hu z => by
      have hcu : c • u = algebraMap ℂ _ c * u := (Algebra.smul_def c u).symm
      simp only [hcu, map_mul, AlgHom.commutes, Module.End.mul_apply,
        Module.algebraMap_end_apply, map_smul, hu z, smul_comm c]) hy z
  rintro _ ⟨g, rfl⟩
  exact contractLeft_comm_ιMulti V f j g

private theorem koszulReversalExp_succ (j : ℕ) :
    j + j * (j - 1) / 2 = (j + 1) * j / 2 := by
  cases j with
  | zero => rfl
  | succ m =>
    have hmul : (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
    rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 2), Nat.add_comm]

private theorem gradeCast_coe {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
    (h : a = b) (w : ⋀[ℂ]^a V) :
    ((h ▸ w : ⋀[ℂ]^b V) : ExteriorAlgebra ℂ V) = w.val := by
  subst h
  rfl

private theorem gradeCast_symm_trans {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
    (h : a = b) (w : ⋀[ℂ]^a V) :
    h.symm ▸ (h ▸ w) = w := by
  subst h
  rfl

private theorem gradeCast_pairing {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
    (h : a = b) (x : ⋀[ℂ]^a (Module.Dual ℂ V)) (w : ⋀[ℂ]^a V) :
    exteriorPower.pairingDual ℂ V b (h ▸ x) (h ▸ w) =
      exteriorPower.pairingDual ℂ V a x w := by
  subst h
  rfl

private theorem exteriorContraction_gradeCast
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Module.Projective ℂ V]
    {i₁ i₂ : ℕ} (hi : i₁ = i₂) (l : ℕ)
    (x : ⋀[ℂ]^i₁ (Module.Dual ℂ V)) (v : ⋀[ℂ]^(i₂ + l) V) :
    (Hochschild.exteriorContraction ℂ V i₂ l (hi ▸ x) v).val =
      (Hochschild.exteriorContraction ℂ V i₁ l x ((congrArg (· + l) hi.symm) ▸ v)).val := by
  subst hi
  rfl

private theorem leftDualExteriorAction_ιMulti_eq_signed
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Module.Projective ℂ V] :
    ∀ (m : ℕ) (g : Fin m → Module.Dual ℂ V)
      (hu : ExteriorAlgebra.ιMulti ℂ m g ∈ ⋀[ℂ]^m (Module.Dual ℂ V))
      (l : ℕ) (v : ⋀[ℂ]^(m + l) V),
      leftDualExteriorAction V (ExteriorAlgebra.ιMulti ℂ m g) v.val =
        ((-1 : ℂ) ^ (m * (m - 1) / 2)) •
          (Hochschild.exteriorContraction ℂ V m l ⟨ExteriorAlgebra.ιMulti ℂ m g, hu⟩ v).val
  | 0, g, hu, l, v => by
    have h1 : (⟨ExteriorAlgebra.ιMulti ℂ 0 g, hu⟩ : ⋀[ℂ]^0 (Module.Dual ℂ V)) =
        exteriorPower.ιMulti ℂ 0 g := rfl
    have hext : Hochschild.exteriorContraction ℂ V 0 l (exteriorPower.ιMulti ℂ 0 g) v =
        (Nat.zero_add l) ▸ v := by
      apply Hochschild.exteriorPairing_separates ℂ V l
      intro y
      rw [Hochschild.exteriorContraction_pairing]
      let e := (Nat.zero_add l).symm
      have hw : e ▸ y =
          exteriorPower.wedge ℂ (Module.Dual ℂ V) 0 l (exteriorPower.ιMulti ℂ 0 g) y := by
        apply Subtype.ext
        rw [gradeCast_coe]
        simp [exteriorPower.wedge, DirectSum.gMulLHom_apply_apply,
          ExteriorAlgebra.ιMulti_zero_apply]
      have hp := gradeCast_pairing (Nat.zero_add l)
        (exteriorPower.wedge ℂ (Module.Dual ℂ V) 0 l (exteriorPower.ιMulti ℂ 0 g) y) v
      have hye : (Nat.zero_add l) ▸ (exteriorPower.wedge ℂ (Module.Dual ℂ V) 0 l
          (exteriorPower.ιMulti ℂ 0 g) y) = y := by
        rw [← hw]
        exact gradeCast_symm_trans e y
      rw [hye] at hp
      exact hp.symm
    rw [h1, hext, gradeCast_coe]
    simp [ExteriorAlgebra.ιMulti_zero_apply]
  | j + 1, g, hu, l, v => by
    let f := g 0
    let x₁ : ⋀[ℂ]^1 (Module.Dual ℂ V) := exteriorPower.ιMulti ℂ 1 (fun _ => f)
    let y : ⋀[ℂ]^j (Module.Dual ℂ V) := exteriorPower.ιMulti ℂ j (Matrix.vecTail g)
    have hx₁_val : x₁.val = ExteriorAlgebra.ι ℂ f := by
      change ExteriorAlgebra.ιMulti ℂ 1 (fun _ => f) = ExteriorAlgebra.ι ℂ f
      simp [ExteriorAlgebra.ιMulti_succ_apply]
    have he_add : 1 + j = j + 1 := Nat.add_comm 1 j
    have hwedge_eq :
        (he_add ▸ exteriorPower.wedge ℂ (Module.Dual ℂ V) 1 j x₁ y :
          ⋀[ℂ]^(j + 1) (Module.Dual ℂ V)) = ⟨ExteriorAlgebra.ιMulti ℂ (j + 1) g, hu⟩ := by
      apply Subtype.ext
      rw [gradeCast_coe]
      change x₁.val * y.val = ExteriorAlgebra.ιMulti ℂ (j + 1) g
      rw [hx₁_val, ExteriorAlgebra.ιMulti_succ_apply]
      rfl
    have hcast_ext :
        (Hochschild.exteriorContraction ℂ V (j + 1) l
          ⟨ExteriorAlgebra.ιMulti ℂ (j + 1) g, hu⟩ v).val =
        (Hochschild.exteriorContraction ℂ V (1 + j) l
          (exteriorPower.wedge ℂ (Module.Dual ℂ V) 1 j x₁ y)
          ((congrArg (· + l) he_add.symm) ▸ v)).val := by
      rw [← hwedge_eq]
      exact exteriorContraction_gradeCast he_add l _ v
    let v' : ⋀[ℂ]^(1 + (j + l)) V :=
      (Nat.add_assoc 1 j l) ▸ ((congrArg (· + l) he_add.symm) ▸ v)
    have hv'_eq : (Nat.add_assoc 1 j l).symm ▸ v' = (congrArg (· + l) he_add.symm) ▸ v :=
      gradeCast_symm_trans (Nat.add_assoc 1 j l) _
    have hstep := Hochschild.exteriorContraction_wedge ℂ V 1 j l x₁ y v'
    rw [hv'_eq] at hstep
    rw [hcast_ext, ← hstep]
    let w₁ := Hochschild.exteriorContraction ℂ V 1 (j + l) x₁ v'
    have hw₁_val : w₁.val = CliffordAlgebra.contractLeft f v.val := by
      dsimp only [w₁, x₁]
      rw [Hochschild.exteriorContraction_one, PolynomialHKR.Koszul.contract_coe,
        gradeCast_coe, gradeCast_coe, gradeCast_coe]
    have hy_ih := leftDualExteriorAction_ιMulti_eq_signed V j (Matrix.vecTail g) y.2 l w₁
    change leftDualExteriorAction V (ExteriorAlgebra.ιMulti ℂ (j + 1) g) v.val = _
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, Module.End.mul_apply,
      leftDualExteriorAction_ι]
    change CliffordAlgebra.contractLeft f (leftDualExteriorAction V y.val v.val) = _
    rw [contractLeft_comm_leftDualExteriorAction V f j y.2 v.val, ← hw₁_val]
    have hy_val : y.val = ExteriorAlgebra.ιMulti ℂ j (Matrix.vecTail g) := rfl
    rw [hy_val, hy_ih, smul_smul, ← pow_add, koszulReversalExp_succ]
    simp only [Nat.add_sub_cancel]
    rfl

/-- **Left-vs-right HKR contraction sign comparison**:
the left `ExteriorAlgebra.lift` contraction action `leftDualExteriorAction V` (`(x * y) • w =
x • (y • w)`) agrees with `Hochschild.exteriorContraction ℂ V` from `HKR/SmoothAffineCap.lean`
up to the exact Koszul reversal sign `(-1) ^ (i * (i - 1) / 2)`. -/
public theorem leftDualExteriorAction_eq_signed_exteriorContraction
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Module.Projective ℂ V]
    (i k : ℕ) (x : ⋀[ℂ]^i (Module.Dual ℂ V)) (w : ⋀[ℂ]^(i + k) V) :
    leftDualExteriorAction V x.val w.val =
      ((-1 : ℂ) ^ (i * (i - 1) / 2)) • (Hochschild.exteriorContraction ℂ V i k x w).val := by
  have hdeg :
      Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := Module.Dual ℂ V) i)) =
        ⋀[ℂ]^i (Module.Dual ℂ V) :=
    ExteriorAlgebra.ιMulti_span_fixedDegree ℂ i
  have hspan : x.val ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ i)) :=
    hdeg.symm ▸ x.2
  have hlin_zero : (Hochschild.exteriorContraction ℂ V i k 0 w).val = 0 := by
    rw [← Hochschild.exteriorContractionLinear_apply, map_zero, LinearMap.zero_apply,
      ZeroMemClass.coe_zero]
  have hlin_add (a b : ⋀[ℂ]^i (Module.Dual ℂ V)) :
      (Hochschild.exteriorContraction ℂ V i k (a + b) w).val =
        (Hochschild.exteriorContraction ℂ V i k a w).val +
          (Hochschild.exteriorContraction ℂ V i k b w).val := by
    rw [← Hochschild.exteriorContractionLinear_apply, map_add, LinearMap.add_apply,
      Hochschild.exteriorContractionLinear_apply, Hochschild.exteriorContractionLinear_apply,
      Submodule.coe_add]
  have hlin_smul (c : ℂ) (a : ⋀[ℂ]^i (Module.Dual ℂ V)) :
      (Hochschild.exteriorContraction ℂ V i k (c • a) w).val =
        c • (Hochschild.exteriorContraction ℂ V i k a w).val := by
    rw [← Hochschild.exteriorContractionLinear_apply, map_smul, LinearMap.smul_apply,
      Hochschild.exteriorContractionLinear_apply, Submodule.coe_smul]
  refine Submodule.span_induction
    (p := fun u _ => ∀ (hu : u ∈ ⋀[ℂ]^i (Module.Dual ℂ V)),
      leftDualExteriorAction V u w.val =
        ((-1 : ℂ) ^ (i * (i - 1) / 2)) •
          (Hochschild.exteriorContraction ℂ V i k ⟨u, hu⟩ w).val)
    (by
      rintro _ ⟨g, rfl⟩ hu
      exact leftDualExteriorAction_ιMulti_eq_signed V i g hu k w)
    (fun hu => by
      have h0 : (⟨0, hu⟩ : ⋀[ℂ]^i (Module.Dual ℂ V)) = 0 := rfl
      rw [map_zero, LinearMap.zero_apply, h0, hlin_zero, smul_zero])
    (fun u₁ u₂ hu₁ hu₂ ih₁ ih₂ hu => by
      have h₁ : u₁ ∈ ⋀[ℂ]^i (Module.Dual ℂ V) := hdeg ▸ hu₁
      have h₂ : u₂ ∈ ⋀[ℂ]^i (Module.Dual ℂ V) := hdeg ▸ hu₂
      have hadd : (⟨u₁ + u₂, hu⟩ : ⋀[ℂ]^i (Module.Dual ℂ V)) = ⟨u₁, h₁⟩ + ⟨u₂, h₂⟩ := rfl
      rw [hadd, hlin_add, map_add, LinearMap.add_apply, ih₁ h₁, ih₂ h₂, smul_add])
    (fun c u₁ hu₁ ih₁ hu => by
      have h₁ : u₁ ∈ ⋀[ℂ]^i (Module.Dual ℂ V) := hdeg ▸ hu₁
      have hsmul : (⟨c • u₁, hu⟩ : ⋀[ℂ]^i (Module.Dual ℂ V)) = c • ⟨u₁, h₁⟩ := rfl
      rw [hsmul, hlin_smul, _root_.map_smul, LinearMap.smul_apply, ih₁ h₁,
        smul_comm c])
    hspan x.2

end AffineHKRContractionSignBridge
end LinearPairAndGenericModelAction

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

omit [FiniteDimensional ℝ E] in
public instance (priority := 2000) torusTotalDolbeaultIsScalarTower :
    IsScalarTower ℂ ℂ (TorusTotalDolbeault L) :=
  ⟨fun c₁ c₂ x => mul_smul c₁ c₂ x⟩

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

/-- Degree-1 harmonic polyvector generator space `T^{1,0} ⊕ A^{0,1}_{\mathrm{inv}}`, realized via
the shared `LinearPair` wrapper. -/
public abbrev TorusHochschildGen (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] : Type _ :=
  LinearPair E ↥(torusPureCovectors (E := E) 0 1)

/-- Full harmonic polyvector exterior algebra `⋀^*_ℂ (T^{1,0} ⊕ A^{0,1}_{\mathrm{inv}})`. -/
public abbrev TorusHochschildPolyvectors (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] : Type _ :=
  ExteriorAlgebra ℂ (TorusHochschildGen E)

/-- Degree-1 Hochschild generator operator `(z, ξ) ↦ ι_z + (ξ ∧ ·)` on `TorusTotalDolbeault L`. -/
public def torusHochschildGenOp :
    TorusHochschildGen E →ₗ[ℂ] Module.End ℂ (TorusTotalDolbeault L) where
  toFun v := torusTotalInterior L v.1 + torusTotalAntiWedge L v.2
  map_add' v₁ v₂ := by
    simp only [LinearPair.fst_add, LinearPair.snd_add, map_add]
    abel
  map_smul' c v := by
    simp only [LinearPair.fst_smul, LinearPair.snd_smul, map_smul,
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

/-- **Harmonic polyvector exterior action** on total smooth Dolbeault cohomology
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

/-- Degree-`k` polyvector contraction operator into a total smooth Dolbeault class `γ`. -/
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

/-- `ℂ`-dimension of the image of degree-`k` polyvector contraction into `γ` (matching Setup 2.7 of
Bhattacharjee–Bhattacharya at `k = 2`). -/
public def torusHochschildContractionRank (k : ℕ) (γ : TorusTotalDolbeault L) : ℕ :=
  Module.finrank ℂ (LinearMap.range (torusHochschildContraction L k γ))

section IntrinsicCohomologyGenerators

variable [IsZLattice ℝ L]

/-- Intrinsic degree-1 polyvector generator space `E × H^{0, 1}_{\bar\partial}(E ⧸ L)`. -/
public abbrev TorusIntrinsicHochschildGen : Type _ :=
  E × TorusDolbeaultCohomology L 0 1

/-- Intrinsic polyvector exterior algebra `⋀^*_ℂ (E × H^{0, 1}_{\bar\partial}(E ⧸ L))`. -/
public abbrev TorusIntrinsicHochschildPolyvectors : Type _ :=
  ExteriorAlgebra ℂ (TorusIntrinsicHochschildGen L)

/-- Canonical `ℂ`-linear isomorphism between `TorusHochschildGen E` and
`E × H^{0, 1}_{\bar\partial}(E ⧸ L)` on a compact complex torus. -/
public def torusHochschildGenIntrinsicEquiv :
    TorusHochschildGen E ≃ₗ[ℂ] TorusIntrinsicHochschildGen L :=
  (LinearPair.congrEquiv (LinearEquiv.refl ℂ E) (torusDolbeaultEquiv L 0 1)).trans
    (LinearPair.prodEquiv E (TorusDolbeaultCohomology L 0 1)).symm

/-- Canonical `ℂ`-algebra isomorphism between `TorusHochschildPolyvectors E` and
`ExteriorAlgebra ℂ (E × H^{0, 1}_{\bar\partial}(E ⧸ L))`. -/
public def torusHochschildPolyvectorsIntrinsicEquiv :
    TorusHochschildPolyvectors E ≃ₐ[ℂ] TorusIntrinsicHochschildPolyvectors L :=
  exteriorAlgebraMapEquiv (torusHochschildGenIntrinsicEquiv L)

/-- Intrinsic polyvector action of `⋀^*_ℂ (E × H^{0, 1}_{\bar\partial}(E ⧸ L))` on
`TorusTotalDolbeault L`. -/
public def torusIntrinsicHochschildAction :
    TorusIntrinsicHochschildPolyvectors L →ₐ[ℂ] Module.End ℂ (TorusTotalDolbeault L) :=
  (torusHochschildAction L).comp (torusHochschildPolyvectorsIntrinsicEquiv L).symm.toAlgHom

@[simp]
public theorem torusIntrinsicHochschildAction_ι (w : TorusIntrinsicHochschildGen L) :
    torusIntrinsicHochschildAction L (ExteriorAlgebra.ι ℂ w) =
      torusTotalInterior L w.1 + torusTotalAntiWedge L ((torusDolbeaultEquiv L 0 1).symm w.2) := by
  unfold torusIntrinsicHochschildAction torusHochschildPolyvectorsIntrinsicEquiv
  simp [torusHochschildGenIntrinsicEquiv, LinearPair.congrEquiv, LinearPair.prodEquiv]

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

@[simp]
public theorem torusPolyvectorExact_zero (q : ℕ) :
    torusPolyvectorExact L 0 q = ⊥ := by
  rfl

public theorem mem_torusPolyvectorExact_succ_iff (p q : ℕ)
    (x : torusPolyvectorClosed L (p + 1) q) :
    x ∈ torusPolyvectorExact L (p + 1) q ↔
      ∃ y : TorusPolyvectorForms L p q, torusPolyvectorDifferential L p q y = x.val := by
  change x ∈ LinearMap.range (polyvectorIncoming L p q) ↔ _
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

/-- **Smooth Dolbeault polyvector cohomology** `HT^{p, q}_{\bar\partial}(E ⧸ L) =
H^{0, p}_{\bar\partial}(E ⧸ L, ⋀^q T^{1,0})` of the smooth polyvector complex on `ComplexTorus L`. -/
public abbrev TorusPolyvectorDolbeaultCohomology (p q : ℕ) : Type _ :=
  ↥(torusPolyvectorClosed L p q) ⧸ torusPolyvectorExact L p q

public instance (priority := 3000) instPolyvectorDolbeaultAddCommGroup (p q : ℕ) :
    AddCommGroup (TorusPolyvectorDolbeaultCohomology L p q) :=
  Submodule.Quotient.addCommGroup (torusPolyvectorExact L p q)

public instance (priority := 3000) instPolyvectorDolbeaultAddCommMonoid (p q : ℕ) :
    AddCommMonoid (TorusPolyvectorDolbeaultCohomology L p q) :=
  @AddCommGroup.toAddCommMonoid (TorusPolyvectorDolbeaultCohomology L p q)
    (instPolyvectorDolbeaultAddCommGroup L p q)

public instance (priority := 3000) instPolyvectorDolbeaultModule (p q : ℕ) :
    Module ℂ (TorusPolyvectorDolbeaultCohomology L p q) :=
  Submodule.Quotient.module' (torusPolyvectorExact L p q)

/-- Inclusion of `∂̄`-closed smooth `(0, p)`-forms into smooth pure `(0, p)`-forms. -/
@[expose]
public def closedToPureZero (p : ℕ) :
    torusDolbeaultClosed L 0 p →ₗ[ℂ] torusPureForms (k := 0 + p) L 0 where
  toFun a := ⟨a.val, ((mem_torusDolbeaultClosed_iff L 0 p a.val).1 a.property).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

public theorem closedPureZero_tmul_mem_polyvectorClosed (p q : ℕ)
    (a : torusDolbeaultClosed L 0 p) (v : ↥(⋀[ℂ]^q E)) :
    (closedToPureZero L p a) ⊗ₜ[ℂ] v ∈ torusPolyvectorClosed L p q := by
  rw [torusPolyvectorClosed, LinearMap.mem_ker, torusPolyvectorDifferential_tmul]
  have hd : TorusDolbeault.differential 0 p (closedToPureZero L p a) = 0 := by
    apply Subtype.ext
    rw [TorusDolbeault.differential_val]
    exact ((mem_torusDolbeaultClosed_iff L 0 p a.val).1 a.property).2
  rw [hd, TensorProduct.zero_tmul]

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

private theorem polyvectorClosedTensorEquiv_tmul (p q : ℕ)
    (a : torusDolbeaultClosed L 0 p) (v : ↥(⋀[ℂ]^q E)) :
    polyvectorClosedTensorEquiv L p q (a ⊗ₜ[ℂ] v) =
      ⟨closedToPureZero L p a ⊗ₜ[ℂ] v, closedPureZero_tmul_mem_polyvectorClosed L p q a v⟩ :=
  Subtype.ext rfl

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

private theorem exact_zero_dolbeaultMkQ :
    Function.Exact (0 : PUnit.{1} →ₗ[ℂ] torusDolbeaultClosed L 0 0)
      (torusDolbeaultExact L 0 0).mkQ := by
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, torusDolbeaultExact_zero, LinearMap.range_zero]

private theorem map_range_zero_polyvectorExact (q : ℕ) :
    Submodule.map (polyvectorClosedTensorEquiv L 0 q).toLinearMap
        (LinearMap.range
          ((0 : PUnit.{1} →ₗ[ℂ] torusDolbeaultClosed L 0 0).rTensor ↥(⋀[ℂ]^q E))) =
      torusPolyvectorExact L 0 q := by
  have hf0 :
      (0 : PUnit.{1} →ₗ[ℂ] torusDolbeaultClosed L 0 0).rTensor ↥(⋀[ℂ]^q E) = 0 :=
    LinearMap.rTensor_zero ↥(⋀[ℂ]^q E)
  rw [hf0, LinearMap.range_zero, Submodule.map_bot, torusPolyvectorExact_zero]

private theorem exact_succ_dolbeaultMkQ (p : ℕ) :
    Function.Exact (dolbeaultIncomingZero L p) (torusDolbeaultExact L 0 (p + 1)).mkQ := by
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, range_dolbeaultIncomingZero]

private theorem map_range_succ_polyvectorExact (p q : ℕ) :
    Submodule.map (polyvectorClosedTensorEquiv L (p + 1) q).toLinearMap
        (LinearMap.range ((dolbeaultIncomingZero L p).rTensor ↥(⋀[ℂ]^q E))) =
      torusPolyvectorExact L (p + 1) q := by
  have hcomp :
      (polyvectorClosedTensorEquiv L (p + 1) q).toLinearMap.comp
          ((dolbeaultIncomingZero L p).rTensor ↥(⋀[ℂ]^q E)) =
        polyvectorIncoming L p q := by
    apply TensorProduct.ext'
    intro η v
    apply Subtype.ext
    rfl
  rw [← LinearMap.range_comp, hcomp]
  rfl

/-- Canonical tensor-product comparison `H^{0, p}_{\bar\partial}(E ⧸ L) ⊗_ℂ ⋀^q_ℂ E ≃ₗ[ℂ]
HT^{p, q}_{\bar\partial}(E ⧸ L)` in the parallel holomorphic tangent frame. -/
public def torusPolyvectorDolbeaultTensorEquiv :
    (p : ℕ) → (q : ℕ) →
      (TorusDolbeaultCohomology L 0 p ⊗[ℂ] ↥(⋀[ℂ]^q E)) ≃ₗ[ℂ]
        TorusPolyvectorDolbeaultCohomology L p q
  | 0, q =>
    (rTensor.equiv ↥(⋀[ℂ]^q E) (exact_zero_dolbeaultMkQ L)
      (Submodule.mkQ_surjective _)).symm.trans
      (Submodule.Quotient.equiv _ _ (polyvectorClosedTensorEquiv L 0 q)
        (map_range_zero_polyvectorExact L q))
  | p + 1, q =>
    (rTensor.equiv ↥(⋀[ℂ]^q E) (exact_succ_dolbeaultMkQ L p)
      (Submodule.mkQ_surjective _)).symm.trans
      (Submodule.Quotient.equiv _ _ (polyvectorClosedTensorEquiv L (p + 1) q)
        (map_range_succ_polyvectorExact L p q))

private theorem rTensor_equiv_symm_zero_tmul (q : ℕ)
    (a : torusDolbeaultClosed L 0 0) (v : ↥(⋀[ℂ]^q E)) :
    (rTensor.equiv ↥(⋀[ℂ]^q E) (exact_zero_dolbeaultMkQ L)
        (Submodule.mkQ_surjective _)).symm
      ((torusDolbeaultExact L 0 0).mkQ a ⊗ₜ[ℂ] v) =
      Submodule.Quotient.mk (a ⊗ₜ[ℂ] v) := by
  apply (rTensor.equiv ↥(⋀[ℂ]^q E) (exact_zero_dolbeaultMkQ L)
    (Submodule.mkQ_surjective _)).injective
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem rTensor_equiv_symm_succ_tmul (p q : ℕ)
    (a : torusDolbeaultClosed L 0 (p + 1)) (v : ↥(⋀[ℂ]^q E)) :
    (rTensor.equiv ↥(⋀[ℂ]^q E) (exact_succ_dolbeaultMkQ L p)
        (Submodule.mkQ_surjective _)).symm
      ((torusDolbeaultExact L 0 (p + 1)).mkQ a ⊗ₜ[ℂ] v) =
      Submodule.Quotient.mk (a ⊗ₜ[ℂ] v) := by
  apply (rTensor.equiv ↥(⋀[ℂ]^q E) (exact_succ_dolbeaultMkQ L p)
    (Submodule.mkQ_surjective _)).injective
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem torusPolyvectorDolbeaultTensorEquiv_zero_mkQ_tmul (q : ℕ)
    (a : torusDolbeaultClosed L 0 0) (v : ↥(⋀[ℂ]^q E)) :
    torusPolyvectorDolbeaultTensorEquiv L 0 q
        ((torusDolbeaultExact L 0 0).mkQ a ⊗ₜ[ℂ] v) =
      (torusPolyvectorExact L 0 q).mkQ (polyvectorClosedTensorEquiv L 0 q (a ⊗ₜ[ℂ] v)) := by
  change Submodule.Quotient.equiv _ _ (polyvectorClosedTensorEquiv L 0 q)
      (map_range_zero_polyvectorExact L q)
      ((rTensor.equiv ↥(⋀[ℂ]^q E) (exact_zero_dolbeaultMkQ L)
          (Submodule.mkQ_surjective _)).symm
        ((torusDolbeaultExact L 0 0).mkQ a ⊗ₜ[ℂ] v)) = _
  rw [rTensor_equiv_symm_zero_tmul L q a v, Submodule.Quotient.equiv_apply]
  rfl

private theorem torusPolyvectorDolbeaultTensorEquiv_succ_mkQ_tmul (p q : ℕ)
    (a : torusDolbeaultClosed L 0 (p + 1)) (v : ↥(⋀[ℂ]^q E)) :
    torusPolyvectorDolbeaultTensorEquiv L (p + 1) q
        ((torusDolbeaultExact L 0 (p + 1)).mkQ a ⊗ₜ[ℂ] v) =
      (torusPolyvectorExact L (p + 1) q).mkQ
        (polyvectorClosedTensorEquiv L (p + 1) q (a ⊗ₜ[ℂ] v)) := by
  change Submodule.Quotient.equiv _ _ (polyvectorClosedTensorEquiv L (p + 1) q)
      (map_range_succ_polyvectorExact L p q)
      ((rTensor.equiv ↥(⋀[ℂ]^q E) (exact_succ_dolbeaultMkQ L p)
          (Submodule.mkQ_surjective _)).symm
        ((torusDolbeaultExact L 0 (p + 1)).mkQ a ⊗ₜ[ℂ] v)) = _
  rw [rTensor_equiv_symm_succ_tmul L p q a v, Submodule.Quotient.equiv_apply]
  rfl

@[simp]
public theorem torusPolyvectorDolbeaultTensorEquiv_mkQ_tmul (p q : ℕ)
    (a : torusDolbeaultClosed L 0 p) (v : ↥(⋀[ℂ]^q E)) :
    torusPolyvectorDolbeaultTensorEquiv L p q
        ((torusDolbeaultExact L 0 p).mkQ a ⊗ₜ[ℂ] v) =
      (torusPolyvectorExact L p q).mkQ
        ⟨closedToPureZero L p a ⊗ₜ[ℂ] v, closedPureZero_tmul_mem_polyvectorClosed L p q a v⟩ := by
  rw [← polyvectorClosedTensorEquiv_tmul L p q a v]
  cases p with
  | zero => exact torusPolyvectorDolbeaultTensorEquiv_zero_mkQ_tmul L q a v
  | succ p => exact torusPolyvectorDolbeaultTensorEquiv_succ_mkQ_tmul L p q a v

/-- Harmonic invariant-form computation of smooth Dolbeault polyvector cohomology on a compact
complex torus: `A^{0, p}_{\mathrm{inv}} ⊗_ℂ ⋀^q_ℂ E ≃ₗ[ℂ] HT^{p, q}_{\bar\partial}(E ⧸ L)`. -/
public def torusPolyvectorDolbeaultEquiv [FiniteDimensional ℝ E] [IsZLattice ℝ L] (p q : ℕ) :
    (↥(torusPureCovectors (E := E) 0 p) ⊗[ℂ] ↥(⋀[ℂ]^q E)) ≃ₗ[ℂ]
      TorusPolyvectorDolbeaultCohomology L p q :=
  (LinearEquiv.rTensor ↥(⋀[ℂ]^q E) (torusDolbeaultEquiv L 0 p)).trans
    (torusPolyvectorDolbeaultTensorEquiv L p q)

section SmoothPolyvectorContraction

/-- Total smooth differential forms `⨁_{k ∈ ℕ} A^k(E ⧸ L)` on `ComplexTorus L`. -/
public abbrev TorusTotalSmoothForm : Type _ :=
  ⨁ k : ℕ, TorusSmoothForm L k

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public instance torusTotalSmoothFormSMulCommClass :
    SMulCommClass ℂ ℂ (TorusTotalSmoothForm L) :=
  ⟨fun c₁ c₂ x => by rw [← mul_smul, mul_comm, mul_smul]⟩

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public instance (priority := 2000) torusTotalSmoothFormIsScalarTower :
    IsScalarTower ℂ ℂ (TorusTotalSmoothForm L) :=
  ⟨fun c₁ c₂ x => mul_smul c₁ c₂ x⟩

private def totalSmoothInteriorComp (z : E) :
    (k : ℕ) → TorusSmoothForm L k →ₗ[ℂ] TorusTotalSmoothForm L
  | 0 => 0
  | k + 1 =>
      (DirectSum.lof ℂ ℕ (fun m => TorusSmoothForm L m) k).comp (holomorphicInteriorForm L z)

/-- Smooth-form holomorphic `(1, 0)`-interior contraction lifted to `TorusTotalSmoothForm L`. -/
public def totalSmoothInterior : E →ₗ[ℂ] Module.End ℂ (TorusTotalSmoothForm L) where
  toFun z := DirectSum.toModule ℂ ℕ (TorusTotalSmoothForm L) (totalSmoothInteriorComp L z)
  map_add' z₁ z₂ := by
    apply DirectSum.linearMap_ext ℂ
    intro k
    cases k with
    | zero =>
      apply LinearMap.ext; intro ω
      simp [totalSmoothInteriorComp]
    | succ k =>
      apply LinearMap.ext; intro ω
      simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof,
        totalSmoothInteriorComp, ← map_add]
      congr 1
      apply TorusSmoothForm.ext_of_lift; funext x
      rw [lift_holomorphicInteriorForm, TorusSmoothForm.lift_add, Pi.add_apply,
        lift_holomorphicInteriorForm, lift_holomorphicInteriorForm, holomorphicInterior_add_vec]
  map_smul' c z := by
    apply DirectSum.linearMap_ext ℂ
    intro k
    cases k with
    | zero =>
      apply LinearMap.ext; intro ω
      simp [totalSmoothInteriorComp]
    | succ k =>
      apply LinearMap.ext; intro ω
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.toModule_lof,
        totalSmoothInteriorComp, RingHom.id_apply, ← map_smul]
      congr 1
      apply TorusSmoothForm.ext_of_lift; funext x
      rw [lift_holomorphicInteriorForm, holomorphicInterior_smul_vec,
        lift_holomorphicInteriorForm, TorusSmoothForm.lift_smul, Pi.smul_apply,
        holomorphicInterior_smul_form]

public theorem totalSmoothInterior_sq_zero (z : E) :
    totalSmoothInterior L z * totalSmoothInterior L z = 0 := by
  apply DirectSum.linearMap_ext ℂ
  intro k
  apply LinearMap.ext; intro ω
  cases k with
  | zero =>
    change totalSmoothInterior L z (totalSmoothInterior L z (DirectSum.lof ℂ ℕ _ 0 ω)) = 0
    simp [totalSmoothInterior, totalSmoothInteriorComp]
  | succ k =>
    cases k with
    | zero =>
      change totalSmoothInterior L z (totalSmoothInterior L z (DirectSum.lof ℂ ℕ _ 1 ω)) = 0
      simp [totalSmoothInterior, totalSmoothInteriorComp]
    | succ k =>
      change totalSmoothInterior L z
        (totalSmoothInterior L z (DirectSum.lof ℂ ℕ _ (k + 2) ω)) = 0
      simp [totalSmoothInterior, totalSmoothInteriorComp, holomorphicInteriorForm_self_zero]

/-- Smooth-form `ExteriorAlgebra ℂ E` tangent contraction action on `TorusTotalSmoothForm L`. -/
public def smoothTangentAction :
    ExteriorAlgebra ℂ E →ₐ[ℂ] Module.End ℂ (TorusTotalSmoothForm L) :=
  ExteriorAlgebra.lift ℂ ⟨totalSmoothInterior L, totalSmoothInterior_sq_zero L⟩

/-- Smooth `q`-polyvector interior contraction `⋀^q_ℂ E → A^{m + q}(E ⧸ L) → A^m(E ⧸ L)`. -/
public def smoothPolyvectorInterior (q m : ℕ) (v : ↥(⋀[ℂ]^q E)) :
    TorusSmoothForm L (m + q) →ₗ[ℂ] TorusSmoothForm L m :=
  (DirectSum.component ℂ ℕ (fun k => TorusSmoothForm L k) m).comp
    ((smoothTangentAction L v.val).comp
      (DirectSum.lof ℂ ℕ (fun k => TorusSmoothForm L k) (m + q)))

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem castForm_rfl {k : ℕ} (ω : TorusSmoothForm L k) :
    TorusSmoothForm.castForm L rfl ω = ω := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro u
  rw [TorusSmoothForm.lift_castForm_apply]
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem lof_smoothForm_castForm {k₁ k₂ : ℕ} (h : k₁ = k₂) (ω : TorusSmoothForm L k₁) :
    DirectSum.lof ℂ ℕ (fun k => TorusSmoothForm L k) k₂ (TorusSmoothForm.castForm L h ω) =
      DirectSum.lof ℂ ℕ (fun k => TorusSmoothForm L k) k₁ ω := by
  cases h
  rw [castForm_rfl]

section CohomologyPolyvectorCap

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem smoothPolyvectorInterior_add (q m : ℕ) (v₁ v₂ : ↥(⋀[ℂ]^q E)) :
    smoothPolyvectorInterior L q m (v₁ + v₂) =
      smoothPolyvectorInterior L q m v₁ + smoothPolyvectorInterior L q m v₂ := by
  apply LinearMap.ext; intro u
  dsimp only [smoothPolyvectorInterior, LinearMap.comp_apply, LinearMap.add_apply]
  rw [Submodule.coe_add, _root_.map_add, LinearMap.add_apply, LinearMap.map_add]

omit [FiniteDimensional ℝ E] in
private theorem smoothPolyvectorInterior_smul (q m : ℕ) (c : ℂ) (v : ↥(⋀[ℂ]^q E)) :
    smoothPolyvectorInterior L q m (c • v) =
      c • smoothPolyvectorInterior L q m v := by
  apply LinearMap.ext; intro u
  have hcv : c • v.val = algebraMap ℂ (ExteriorAlgebra ℂ E) c * v.val :=
    (Algebra.smul_def c v.val).symm
  dsimp only [smoothPolyvectorInterior, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [Submodule.coe_smul, hcv, _root_.map_mul, AlgHom.commutes, Module.End.mul_apply,
    Module.algebraMap_end_apply, LinearMap.map_smul]

private def smoothCapApply (p q r s : ℕ) (hq : q ≤ r)
    (η : torusPureForms (k := 0 + p) L 0) (v : ↥(⋀[ℂ]^q E)) :
    TorusSmoothForm L (r + s) →ₗ[ℂ] TorusSmoothForm L ((r - q) + (s + p)) where
  toFun ω :=
    TorusSmoothForm.castForm L (by omega : (0 + p) + ((r - q) + s) = (r - q) + (s + p))
      (TorusSmoothForm.wedge L η.val
        (smoothPolyvectorInterior L q ((r - q) + s) v
          (TorusSmoothForm.castForm L (by omega : r + s = ((r - q) + s) + q) ω)))
  map_add' ω₁ ω₂ := by
    rw [LinearMap.map_add, LinearMap.map_add, TorusSmoothForm.wedge_add_right, LinearMap.map_add]
  map_smul' c ω := by
    rw [RingHom.id_apply, LinearMap.map_smul, LinearMap.map_smul,
      TorusSmoothForm.wedge_smul_right, LinearMap.map_smul]

private def smoothCapCurried (p q r s : ℕ) (hq : q ≤ r)
    (η : torusPureForms (k := 0 + p) L 0) :
    ↥(⋀[ℂ]^q E) →ₗ[ℂ]
      TorusSmoothForm L (r + s) →ₗ[ℂ] TorusSmoothForm L ((r - q) + (s + p)) where
  toFun v := smoothCapApply L p q r s hq η v
  map_add' v₁ v₂ := by
    apply LinearMap.ext; intro ω
    dsimp only [smoothCapApply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [smoothPolyvectorInterior_add, LinearMap.add_apply,
      TorusSmoothForm.wedge_add_right, LinearMap.map_add]
  map_smul' c v := by
    apply LinearMap.ext; intro ω
    dsimp only [smoothCapApply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      RingHom.id_apply]
    rw [smoothPolyvectorInterior_smul, LinearMap.smul_apply,
      TorusSmoothForm.wedge_smul_right, LinearMap.map_smul]

private def smoothCapOuter (p q r s : ℕ) (hq : q ≤ r) :
    ↥(torusPureForms (k := 0 + p) L 0) →ₗ[ℂ]
      ↥(⋀[ℂ]^q E) →ₗ[ℂ]
        TorusSmoothForm L (r + s) →ₗ[ℂ] TorusSmoothForm L ((r - q) + (s + p)) where
  toFun η := smoothCapCurried L p q r s hq η
  map_add' η₁ η₂ := by
    apply LinearMap.ext; intro v; apply LinearMap.ext; intro ω
    change smoothCapApply L p q r s hq (η₁ + η₂) v ω =
      smoothCapApply L p q r s hq η₁ v ω + smoothCapApply L p q r s hq η₂ v ω
    unfold smoothCapApply
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.coe_add, TorusSmoothForm.wedge_add_left, LinearMap.map_add]
  map_smul' c η := by
    apply LinearMap.ext; intro v; apply LinearMap.ext; intro ω
    change smoothCapApply L p q r s hq (c • η) v ω =
      c • smoothCapApply L p q r s hq η v ω
    unfold smoothCapApply
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.coe_smul, TorusSmoothForm.wedge_smul_left, LinearMap.map_smul]

/-- Smooth-form polyvector contraction pairing
`TorusPolyvectorForms L p q → A^{r + s}(E ⧸ L) → A^{(r - q) + (s + p)}(E ⧸ L)` (`q ≤ r`),
contracting by the `⋀^q T^{1,0}` factor and left-wedging by the smooth `(0, p)`-form factor. -/
public def torusPolyvectorSmoothCap (p q r s : ℕ) (hq : q ≤ r) :
    TorusPolyvectorForms L p q →ₗ[ℂ]
      TorusSmoothForm L (r + s) →ₗ[ℂ] TorusSmoothForm L ((r - q) + (s + p)) :=
  TensorProduct.lift (smoothCapOuter L p q r s hq)

omit [FiniteDimensional ℝ E] in
private theorem castClosed_mem {m₁ m₂ s : ℕ} (hm : m₁ = m₂)
    (b : torusDolbeaultClosed L m₁ s) :
    TorusSmoothForm.castForm L (congrArg (· + s) hm) b.val ∈ torusDolbeaultClosed L m₂ s := by
  cases hm
  rw [castForm_rfl]
  exact b.property

private def castDolbeaultClosed {m₁ m₂ s : ℕ} (hm : m₁ = m₂)
    (b : torusDolbeaultClosed L m₁ s) : torusDolbeaultClosed L m₂ s :=
  ⟨TorusSmoothForm.castForm L (congrArg (· + s) hm) b.val, castClosed_mem L hm b⟩

omit [FiniteDimensional ℝ E] in
private theorem lof_mkQ_castDolbeaultClosed {m₁ m₂ s : ℕ} (hm : m₁ = m₂)
    (b : torusDolbeaultClosed L m₁ s) :
    torusTotalDolbeaultLof L m₂ s
        ((torusDolbeaultExact L m₂ s).mkQ (castDolbeaultClosed L hm b)) =
      torusTotalDolbeaultLof L m₁ s ((torusDolbeaultExact L m₁ s).mkQ b) := by
  cases hm
  congr 2
  apply Subtype.ext
  exact castForm_rfl L b.val

private theorem smoothTangentAction_ιMulti_on_closed :
    ∀ (q : ℕ) (g : Fin q → E) (hu : ExteriorAlgebra.ιMulti ℂ q g ∈ ⋀[ℂ]^q E)
      (m s : ℕ) (b : torusDolbeaultClosed L (m + q) s),
      let e_in : (m + q) + s = (m + s) + q := by omega
      let ω' := smoothPolyvectorInterior L q (m + s)
        ⟨ExteriorAlgebra.ιMulti ℂ q g, hu⟩ (TorusSmoothForm.castForm L e_in b.val)
      ∃ hω' : ω' ∈ torusDolbeaultClosed L m s,
        smoothTangentAction L (ExteriorAlgebra.ιMulti ℂ q g)
            (DirectSum.lof ℂ ℕ _ ((m + q) + s) b.val) =
          DirectSum.lof ℂ ℕ _ (m + s) ω' ∧
        torusHochschildAction L
            (ExteriorAlgebra.map (LinearPair.inl E ↥(torusPureCovectors (E := E) 0 1))
              (ExteriorAlgebra.ιMulti ℂ q g))
            (torusTotalDolbeaultLof L (m + q) s ((torusDolbeaultExact L (m + q) s).mkQ b)) =
          torusTotalDolbeaultLof L m s ((torusDolbeaultExact L m s).mkQ ⟨ω', hω'⟩)
  | 0, g, hu, m, s, b => by
    dsimp only
    have hid :
        smoothPolyvectorInterior L 0 (m + s) ⟨ExteriorAlgebra.ιMulti ℂ 0 g, hu⟩
          (TorusSmoothForm.castForm L (rfl : (m + 0) + s = (m + s) + 0) b.val) = b.val := by
      rw [castForm_rfl]
      simp [smoothPolyvectorInterior, ExteriorAlgebra.ιMulti_zero_apply]
    have hb_m : b.val ∈ torusDolbeaultClosed L m s := by
      simpa only [Nat.add_zero] using b.property
    have hc0 :
        smoothPolyvectorInterior L 0 (m + s) ⟨ExteriorAlgebra.ιMulti ℂ 0 g, hu⟩
          (TorusSmoothForm.castForm L (rfl : (m + 0) + s = (m + s) + 0) b.val) ∈
          torusDolbeaultClosed L m s := by
      rw [hid]; exact hb_m
    refine ⟨hc0, ?_, ?_⟩
    · rw [hid]
      simp [ExteriorAlgebra.ιMulti_zero_apply]
    · conv_lhs => rw [ExteriorAlgebra.ιMulti_zero_apply, map_one, map_one, Module.End.one_apply]
      rw [← lof_mkQ_castDolbeaultClosed L (Nat.add_zero m) b]
      congr 2
      apply Subtype.ext
      exact (castForm_rfl L b.val).trans hid.symm
  | q + 1, g, hu, m, s, b => by
    dsimp only
    let z := g 0
    let tail := ExteriorAlgebra.ιMulti ℂ q (Matrix.vecTail g)
    have htail_mem : tail ∈ ⋀[ℂ]^q E :=
      ExteriorAlgebra.ιMulti_range ℂ q (Set.mem_range_self _)
    have hm_eq : m + (q + 1) = (m + 1) + q := by omega
    let b' : torusDolbeaultClosed L ((m + 1) + q) s := castDolbeaultClosed L hm_eq b
    obtain ⟨hc₁, hs₁, hh₁⟩ :=
      smoothTangentAction_ιMulti_on_closed q (Matrix.vecTail g) htail_mem (m + 1) s b'
    let ω₁ := smoothPolyvectorInterior L q ((m + 1) + s) ⟨tail, htail_mem⟩
      (TorusSmoothForm.castForm L (by omega : ((m + 1) + q) + s = ((m + 1) + s) + q) b'.val)
    let b₁ : torusDolbeaultClosed L (m + 1) s := ⟨ω₁, hc₁⟩
    let b₂ : torusDolbeaultClosed L m s := torusDolbeaultClosedInterior L m s z b₁
    have hlof_b' :
        DirectSum.lof ℂ ℕ (fun k => TorusSmoothForm L k) (((m + 1) + q) + s) b'.val =
          DirectSum.lof ℂ ℕ (fun k => TorusSmoothForm L k) ((m + (q + 1)) + s) b.val :=
      lof_smoothForm_castForm L (congrArg (· + s) hm_eq) b.val
    have he₁ : (m + 1) + s = (m + s) + 1 := Nat.add_right_comm m 1 s
    have hact_smooth :
        smoothTangentAction L (ExteriorAlgebra.ιMulti ℂ (q + 1) g)
          (DirectSum.lof ℂ ℕ _ ((m + (q + 1)) + s) b.val) =
        DirectSum.lof ℂ ℕ _ (m + s) b₂.val := by
      rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, Module.End.mul_apply, ← hlof_b', hs₁]
      have hι : smoothTangentAction L (ExteriorAlgebra.ι ℂ z) = totalSmoothInterior L z :=
        ExteriorAlgebra.lift_ι_apply _ _ _ z
      rw [hι, ← lof_smoothForm_castForm L he₁ ω₁]
      change DirectSum.toModule ℂ ℕ (TorusTotalSmoothForm L) (totalSmoothInteriorComp L z)
          (DirectSum.lof ℂ ℕ _ ((m + s) + 1) (TorusSmoothForm.castForm L he₁ ω₁)) = _
      rw [DirectSum.toModule_lof]
      dsimp only [totalSmoothInteriorComp, LinearMap.comp_apply, b₂, b₁]
      rw [torusDolbeaultClosedInterior_val]
    let e_in : (m + (q + 1)) + s = (m + s) + (q + 1) := by omega
    have hω_eq :
        smoothPolyvectorInterior L (q + 1) (m + s) ⟨ExteriorAlgebra.ιMulti ℂ (q + 1) g, hu⟩
          (TorusSmoothForm.castForm L e_in b.val) = b₂.val := by
      unfold smoothPolyvectorInterior
      simp only [LinearMap.comp_apply, lof_smoothForm_castForm L e_in b.val,
        hact_smooth, DirectSum.component.of, dite_true]
    have hc₂ :
        smoothPolyvectorInterior L (q + 1) (m + s) ⟨ExteriorAlgebra.ιMulti ℂ (q + 1) g, hu⟩
          (TorusSmoothForm.castForm L e_in b.val) ∈ torusDolbeaultClosed L m s := by
      rw [hω_eq]; exact b₂.property
    have hsub₂ :
        (⟨smoothPolyvectorInterior L (q + 1) (m + s) ⟨ExteriorAlgebra.ιMulti ℂ (q + 1) g, hu⟩
            (TorusSmoothForm.castForm L e_in b.val), hc₂⟩ : torusDolbeaultClosed L m s) = b₂ :=
      Subtype.ext hω_eq
    refine ⟨hc₂, ?_, ?_⟩
    · rwa [hω_eq]
    · rw [hsub₂, ExteriorAlgebra.ιMulti_succ_apply, _root_.map_mul, _root_.map_mul,
        Module.End.mul_apply, ← lof_mkQ_castDolbeaultClosed L hm_eq b, hh₁,
        ExteriorAlgebra.map_apply_ι, torusHochschildAction_ι, LinearMap.add_apply,
        LinearPair.inl_apply, LinearMap.map_zero, LinearMap.zero_apply, add_zero,
        torusTotalInterior_lof_succ, torusDolbeaultInterior_mkQ]

private theorem smoothTangentAction_on_closed (q m s : ℕ) (v : ↥(⋀[ℂ]^q E))
    (b : torusDolbeaultClosed L (m + q) s) :
    let e_in : (m + q) + s = (m + s) + q := by omega
    let ω' := smoothPolyvectorInterior L q (m + s) v (TorusSmoothForm.castForm L e_in b.val)
    ∃ hω' : ω' ∈ torusDolbeaultClosed L m s,
      smoothTangentAction L v.val (DirectSum.lof ℂ ℕ _ ((m + q) + s) b.val) =
          DirectSum.lof ℂ ℕ _ (m + s) ω' ∧
        torusHochschildAction L
            (ExteriorAlgebra.map (LinearPair.inl E ↥(torusPureCovectors (E := E) 0 1)) v.val)
            (torusTotalDolbeaultLof L (m + q) s ((torusDolbeaultExact L (m + q) s).mkQ b)) =
          torusTotalDolbeaultLof L m s ((torusDolbeaultExact L m s).mkQ ⟨ω', hω'⟩) := by
  intro e_in
  have hdeg :
      Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ (M := E) q)) = ⋀[ℂ]^q E :=
    ExteriorAlgebra.ιMulti_span_fixedDegree ℂ q
  have hspan : v.val ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ q)) :=
    hdeg.symm ▸ v.2
  refine Submodule.span_induction
    (p := fun u _ => ∀ (hu : u ∈ ⋀[ℂ]^q E),
      let ω' := smoothPolyvectorInterior L q (m + s) ⟨u, hu⟩ (TorusSmoothForm.castForm L e_in b.val)
      ∃ hω' : ω' ∈ torusDolbeaultClosed L m s,
        smoothTangentAction L u (DirectSum.lof ℂ ℕ _ ((m + q) + s) b.val) =
            DirectSum.lof ℂ ℕ _ (m + s) ω' ∧
          torusHochschildAction L
              (ExteriorAlgebra.map (LinearPair.inl E ↥(torusPureCovectors (E := E) 0 1)) u)
              (torusTotalDolbeaultLof L (m + q) s ((torusDolbeaultExact L (m + q) s).mkQ b)) =
            torusTotalDolbeaultLof L m s ((torusDolbeaultExact L m s).mkQ ⟨ω', hω'⟩))
    (by
      rintro _ ⟨g, rfl⟩ hu
      exact smoothTangentAction_ιMulti_on_closed L q g hu m s b)
    (fun hu => by
      dsimp only
      have h0 : smoothPolyvectorInterior L q (m + s) ⟨0, hu⟩
          (TorusSmoothForm.castForm L e_in b.val) = 0 := by
        simp [smoothPolyvectorInterior]
      have hc0 : smoothPolyvectorInterior L q (m + s) ⟨0, hu⟩
          (TorusSmoothForm.castForm L e_in b.val) ∈ torusDolbeaultClosed L m s := by
        rw [h0]; exact Submodule.zero_mem _
      have hsub0 :
          (⟨smoothPolyvectorInterior L q (m + s) ⟨0, hu⟩
              (TorusSmoothForm.castForm L e_in b.val), hc0⟩ : torusDolbeaultClosed L m s) = 0 :=
        Subtype.ext h0
      refine ⟨hc0, ?_, ?_⟩
      · rw [h0, _root_.map_zero, LinearMap.zero_apply, LinearMap.map_zero]
      · rw [_root_.map_zero, _root_.map_zero, LinearMap.zero_apply, hsub0,
          LinearMap.map_zero, LinearMap.map_zero])
    (fun u₁ u₂ hu₁ hu₂ ih₁ ih₂ hu => by
      have h₁ : u₁ ∈ ⋀[ℂ]^q E := hdeg ▸ hu₁
      have h₂ : u₂ ∈ ⋀[ℂ]^q E := hdeg ▸ hu₂
      obtain ⟨hc₁, hs₁, hh₁⟩ := ih₁ h₁
      obtain ⟨hc₂, hs₂, hh₂⟩ := ih₂ h₂
      dsimp only at hc₁ hs₁ hh₁ hc₂ hs₂ hh₂ ⊢
      have hsum :
          smoothPolyvectorInterior L q (m + s) ⟨u₁ + u₂, hu⟩ (TorusSmoothForm.castForm L e_in b.val) =
            smoothPolyvectorInterior L q (m + s) ⟨u₁, h₁⟩ (TorusSmoothForm.castForm L e_in b.val) +
              smoothPolyvectorInterior L q (m + s) ⟨u₂, h₂⟩ (TorusSmoothForm.castForm L e_in b.val) :=
        LinearMap.congr_fun (smoothPolyvectorInterior_add L q (m + s) ⟨u₁, h₁⟩ ⟨u₂, h₂⟩) _
      have hc : smoothPolyvectorInterior L q (m + s) ⟨u₁ + u₂, hu⟩
          (TorusSmoothForm.castForm L e_in b.val) ∈ torusDolbeaultClosed L m s := by
        rw [hsum]; exact add_mem hc₁ hc₂
      have hsub_sum :
          (⟨smoothPolyvectorInterior L q (m + s) ⟨u₁ + u₂, hu⟩
              (TorusSmoothForm.castForm L e_in b.val), hc⟩ : torusDolbeaultClosed L m s) =
            ⟨smoothPolyvectorInterior L q (m + s) ⟨u₁, h₁⟩
                (TorusSmoothForm.castForm L e_in b.val), hc₁⟩ +
              ⟨smoothPolyvectorInterior L q (m + s) ⟨u₂, h₂⟩
                (TorusSmoothForm.castForm L e_in b.val), hc₂⟩ :=
        Subtype.ext hsum
      refine ⟨hc, ?_, ?_⟩
      · rw [hsum, _root_.map_add, LinearMap.add_apply, hs₁, hs₂, LinearMap.map_add]
      · rw [hsub_sum, _root_.map_add, _root_.map_add, LinearMap.add_apply, hh₁, hh₂,
          ← LinearMap.map_add, ← LinearMap.map_add])
    (fun c u₁ hu₁ ih₁ hu => by
      have h₁ : u₁ ∈ ⋀[ℂ]^q E := hdeg ▸ hu₁
      obtain ⟨hc₁, hs₁, hh₁⟩ := ih₁ h₁
      dsimp only at hc₁ hs₁ hh₁ ⊢
      have hsm :
          smoothPolyvectorInterior L q (m + s) ⟨c • u₁, hu⟩ (TorusSmoothForm.castForm L e_in b.val) =
            c • smoothPolyvectorInterior L q (m + s) ⟨u₁, h₁⟩
              (TorusSmoothForm.castForm L e_in b.val) :=
        LinearMap.congr_fun (smoothPolyvectorInterior_smul L q (m + s) c ⟨u₁, h₁⟩) _
      have hc : smoothPolyvectorInterior L q (m + s) ⟨c • u₁, hu⟩
          (TorusSmoothForm.castForm L e_in b.val) ∈ torusDolbeaultClosed L m s := by
        rw [hsm]; exact Submodule.smul_mem _ c hc₁
      have hsub_sm :
          (⟨smoothPolyvectorInterior L q (m + s) ⟨c • u₁, hu⟩
              (TorusSmoothForm.castForm L e_in b.val), hc⟩ : torusDolbeaultClosed L m s) =
            c • ⟨smoothPolyvectorInterior L q (m + s) ⟨u₁, h₁⟩
              (TorusSmoothForm.castForm L e_in b.val), hc₁⟩ := by
        apply Subtype.ext
        rw [Submodule.coe_smul]
        exact hsm
      refine ⟨hc, ?_, ?_⟩
      · rw [hsm, _root_.map_smul, LinearMap.smul_apply, hs₁, LinearMap.map_smul]
      · rw [hsub_sm, _root_.map_smul, _root_.map_smul, LinearMap.smul_apply,
          hh₁, ← LinearMap.map_smul, ← LinearMap.map_smul])
    hspan v.2

public theorem polyvectorSmoothCap_closed (p q r s : ℕ) (hq : q ≤ r)
    (z : torusPolyvectorClosed L p q) (b : torusDolbeaultClosed L r s) :
    torusPolyvectorSmoothCap L p q r s hq z.val b.val ∈
      torusDolbeaultClosed L (r - q) (s + p) := by
  have hz : z = polyvectorClosedTensorEquiv L p q
      ((polyvectorClosedTensorEquiv L p q).symm z) :=
    (LinearEquiv.apply_symm_apply _ z).symm
  rw [hz]
  generalize (polyvectorClosedTensorEquiv L p q).symm z = t
  refine TensorProduct.inductionOn t ?_ (fun t₁ t₂ h₁ h₂ => by
    have hval : (polyvectorClosedTensorEquiv L p q (t₁ + t₂)).val =
        (polyvectorClosedTensorEquiv L p q t₁).val +
          (polyvectorClosedTensorEquiv L p q t₂).val := by
      rw [map_add]; rfl
    rw [hval, map_add, LinearMap.add_apply]
    exact add_mem h₁ h₂)
  intro a v
  rw [polyvectorClosedTensorEquiv_tmul]
  have hm : (r - q) + q = r := Nat.sub_add_cancel hq
  let b' : torusDolbeaultClosed L ((r - q) + q) s := castDolbeaultClosed L hm.symm b
  obtain ⟨hc, _, _⟩ := smoothTangentAction_on_closed L q (r - q) s v b'
  let ω' := smoothPolyvectorInterior L q ((r - q) + s) v
    (TorusSmoothForm.castForm L (by omega : ((r - q) + q) + s = ((r - q) + s) + q) b'.val)
  have hω'_eq :
      smoothPolyvectorInterior L q ((r - q) + s) v
        (TorusSmoothForm.castForm L (by omega : r + s = ((r - q) + s) + q) b.val) = ω' := by
    dsimp only [ω', b', castDolbeaultClosed]
    congr 1
    apply TorusSmoothForm.ext_of_lift; funext x; apply ContinuousAlternatingMap.ext; intro u
    simp only [TorusSmoothForm.lift_castForm_apply]
    rfl
  let wClosed := torusDolbeaultClosedWedge L 0 p (r - q) s a ⟨ω', hc⟩
  have hform :
      torusPolyvectorSmoothCap L p q r s hq (closedToPureZero L p a ⊗ₜ[ℂ] v) b.val =
        TorusSmoothForm.castForm L (by omega : 0 + (r - q) + (p + s) = (r - q) + (s + p))
          wClosed.val := by
    dsimp only [torusPolyvectorSmoothCap, smoothCapOuter, smoothCapCurried, smoothCapApply]
    change TorusSmoothForm.castForm L _
        (TorusSmoothForm.wedge L a.val
          (smoothPolyvectorInterior L q ((r - q) + s) v (TorusSmoothForm.castForm L _ b.val))) = _
    rw [hω'_eq, torusDolbeaultClosedWedge_val]
    apply TorusSmoothForm.ext_of_lift; funext x; apply ContinuousAlternatingMap.ext; intro u
    simp only [TorusSmoothForm.lift_castForm_apply]
    rfl
  rw [hform, mem_torusDolbeaultClosed_iff]
  have hw := (mem_torusDolbeaultClosed_iff L (0 + (r - q)) (p + s) wClosed.val).1 wClosed.2
  have hpure :
      TorusSmoothForm.castForm L (by omega : 0 + (r - q) + (p + s) = (r - q) + (s + p))
        wClosed.val ∈ torusPureForms L (r - q) := by
    have hc_pure :=
      TorusSmoothForm.castForm_mem_pure L
        (by omega : 0 + (r - q) + (p + s) = (r - q) + (s + p)) hw.1
    simpa only [Nat.zero_add] using hc_pure
  refine ⟨hpure, ?_⟩
  rw [TorusSmoothForm.dTypeMinus_castForm]
  have hd_eq :
      TorusDolbeault.dTypeMinus (r - q) wClosed.val =
        TorusDolbeault.dTypeMinus (0 + (r - q)) wClosed.val :=
    congrFun (congrArg (fun m => TorusDolbeault.dTypeMinus m) (Nat.zero_add (r - q)).symm)
      wClosed.val
  rw [hd_eq, hw.2, map_zero]

private theorem polyvectorSmoothCap_exact_right (p q r s : ℕ) (hq : q ≤ r)
    (z : torusPolyvectorClosed L p q) {b : torusDolbeaultClosed L r s}
    (hb : b ∈ torusDolbeaultExact L r s) :
    ⟨torusPolyvectorSmoothCap L p q r s hq z.val b.val,
      polyvectorSmoothCap_closed L p q r s hq z b⟩ ∈
      torusDolbeaultExact L (r - q) (s + p) := by
  rw [← Submodule.ker_mkQ (torusDolbeaultExact L (r - q) (s + p)), LinearMap.mem_ker]
  have hz : z = polyvectorClosedTensorEquiv L p q
      ((polyvectorClosedTensorEquiv L p q).symm z) :=
    (LinearEquiv.apply_symm_apply _ z).symm
  suffices h : ∀ t : ↥(torusDolbeaultClosed L 0 p) ⊗[ℂ] ↥(⋀[ℂ]^q E),
      (torusDolbeaultExact L (r - q) (s + p)).mkQ
        ⟨torusPolyvectorSmoothCap L p q r s hq (polyvectorClosedTensorEquiv L p q t).val b.val,
          polyvectorSmoothCap_closed L p q r s hq (polyvectorClosedTensorEquiv L p q t) b⟩ = 0 by
    simpa only [← hz] using h ((polyvectorClosedTensorEquiv L p q).symm z)
  intro t
  refine TensorProduct.inductionOn t ?_ (fun t₁ t₂ h₁ h₂ => by
    have hadd :
        (⟨torusPolyvectorSmoothCap L p q r s hq
            (polyvectorClosedTensorEquiv L p q (t₁ + t₂)).val b.val,
            polyvectorSmoothCap_closed L p q r s hq
              (polyvectorClosedTensorEquiv L p q (t₁ + t₂)) b⟩ :
          torusDolbeaultClosed L (r - q) (s + p)) =
        ⟨torusPolyvectorSmoothCap L p q r s hq
            (polyvectorClosedTensorEquiv L p q t₁).val b.val,
            polyvectorSmoothCap_closed L p q r s hq
              (polyvectorClosedTensorEquiv L p q t₁) b⟩ +
          ⟨torusPolyvectorSmoothCap L p q r s hq
            (polyvectorClosedTensorEquiv L p q t₂).val b.val,
            polyvectorSmoothCap_closed L p q r s hq
              (polyvectorClosedTensorEquiv L p q t₂) b⟩ := by
      apply Subtype.ext
      change torusPolyvectorSmoothCap L p q r s hq
          (polyvectorClosedTensorEquiv L p q (t₁ + t₂)).val b.val = _
      rw [map_add]; simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
    rw [hadd, map_add, h₁, h₂, add_zero])
  intro a v
  have hm : (r - q) + q = r := Nat.sub_add_cancel hq
  let b' : torusDolbeaultClosed L ((r - q) + q) s := castDolbeaultClosed L hm.symm b
  obtain ⟨hc, _, hh⟩ := smoothTangentAction_on_closed L q (r - q) s v b'
  have hmk_b : (torusDolbeaultExact L r s).mkQ b = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hb
  have hlof_zero :
      torusTotalDolbeaultLof L ((r - q) + q) s
        ((torusDolbeaultExact L ((r - q) + q) s).mkQ b') = 0 := by
    rw [lof_mkQ_castDolbeaultClosed L hm.symm b, hmk_b, LinearMap.map_zero]
  rw [hlof_zero, LinearMap.map_zero] at hh
  have hmk_ω' : (torusDolbeaultExact L (r - q) s).mkQ ⟨_, hc⟩ = 0 := by
    have hc0 := congrArg
      (DirectSum.component ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology L pq.1 pq.2)
        (r - q, s)) hh.symm
    simpa [torusTotalDolbeaultLof] using hc0
  have hw_zero :
      torusDolbeaultCastEquiv L (Nat.zero_add (r - q)) (Nat.add_comm p s)
        (torusDolbeaultWedge L 0 p (r - q) s ((torusDolbeaultExact L 0 p).mkQ a)
          ((torusDolbeaultExact L (r - q) s).mkQ ⟨_, hc⟩)) = 0 := by
    rw [hmk_ω', LinearMap.map_zero, LinearEquiv.map_zero]
  rw [← hw_zero, torusDolbeaultWedge_mkQ, torusDolbeaultCastEquiv_mkQ]
  congr 1
  apply Subtype.ext
  dsimp only
  rw [polyvectorClosedTensorEquiv_tmul, torusDolbeaultClosedWedge_val]
  change TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L a.val _) = _
  apply TorusSmoothForm.ext_of_lift; funext x; apply ContinuousAlternatingMap.ext; intro u
  simp only [TorusSmoothForm.lift_castForm_apply]
  have hω'_eq :
      smoothPolyvectorInterior L q ((r - q) + s) v
        (TorusSmoothForm.castForm L (by omega : r + s = ((r - q) + s) + q) b.val) =
      smoothPolyvectorInterior L q ((r - q) + s) v
        (TorusSmoothForm.castForm L (by omega : ((r - q) + q) + s = ((r - q) + s) + q) b'.val) := by
    dsimp only [b', castDolbeaultClosed]
    congr 1
    apply TorusSmoothForm.ext_of_lift; funext y; apply ContinuousAlternatingMap.ext; intro w
    simp only [TorusSmoothForm.lift_castForm_apply]; rfl
  rw [hω'_eq]
  rfl

private theorem polyvectorSmoothCap_exact_left (p q r s : ℕ) (hq : q ≤ r)
    {z : torusPolyvectorClosed L p q} (hz : z ∈ torusPolyvectorExact L p q)
    (b : torusDolbeaultClosed L r s) :
    ⟨torusPolyvectorSmoothCap L p q r s hq z.val b.val,
      polyvectorSmoothCap_closed L p q r s hq z b⟩ ∈
      torusDolbeaultExact L (r - q) (s + p) := by
  cases p with
  | zero =>
    rw [torusPolyvectorExact_zero] at hz
    have hz0 : z = 0 := (Submodule.mem_bot ℂ).1 hz
    subst hz0
    convert Submodule.zero_mem (torusDolbeaultExact L (r - q) (s + 0))
    apply Subtype.ext
    simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
  | succ p₀ =>
    rw [mem_torusPolyvectorExact_succ_iff] at hz
    obtain ⟨y, hy⟩ := hz
    suffices h : ∀ y' : TorusPolyvectorForms L p₀ q,
        ∀ hc_y : torusPolyvectorSmoothCap L (p₀ + 1) q r s hq
            (torusPolyvectorDifferential L p₀ q y') b.val ∈
            torusDolbeaultClosed L (r - q) (s + (p₀ + 1)),
          (⟨torusPolyvectorSmoothCap L (p₀ + 1) q r s hq
              (torusPolyvectorDifferential L p₀ q y') b.val, hc_y⟩ :
            torusDolbeaultClosed L (r - q) (s + (p₀ + 1))) ∈
            torusDolbeaultExact L (r - q) (s + (p₀ + 1)) by
      have hc_y : torusPolyvectorSmoothCap L (p₀ + 1) q r s hq
          (torusPolyvectorDifferential L p₀ q y) b.val ∈
          torusDolbeaultClosed L (r - q) (s + (p₀ + 1)) := by
        rw [hy]; exact polyvectorSmoothCap_closed L (p₀ + 1) q r s hq z b
      have heq_sub :
          (⟨torusPolyvectorSmoothCap L (p₀ + 1) q r s hq z.val b.val,
              polyvectorSmoothCap_closed L (p₀ + 1) q r s hq z b⟩ :
            torusDolbeaultClosed L (r - q) (s + (p₀ + 1))) =
          ⟨torusPolyvectorSmoothCap L (p₀ + 1) q r s hq
              (torusPolyvectorDifferential L p₀ q y) b.val, hc_y⟩ := by
        apply Subtype.ext
        dsimp only
        rw [hy]
      rw [heq_sub]
      exact h y hc_y
    intro y'
    refine TensorProduct.inductionOn y' ?_ (fun y₁ y₂ h₁ h₂ hc_y => by
      have hc₁ := polyvectorSmoothCap_closed L (p₀ + 1) q r s hq
        (polyvectorIncoming L p₀ q y₁) b
      have hc₂ := polyvectorSmoothCap_closed L (p₀ + 1) q r s hq
        (polyvectorIncoming L p₀ q y₂) b
      have hadd_sub :
          (⟨torusPolyvectorSmoothCap L (p₀ + 1) q r s hq
              (torusPolyvectorDifferential L p₀ q (y₁ + y₂)) b.val, hc_y⟩ :
            torusDolbeaultClosed L (r - q) (s + (p₀ + 1))) =
          ⟨torusPolyvectorSmoothCap L (p₀ + 1) q r s hq
              (torusPolyvectorDifferential L p₀ q y₁) b.val, hc₁⟩ +
            ⟨torusPolyvectorSmoothCap L (p₀ + 1) q r s hq
              (torusPolyvectorDifferential L p₀ q y₂) b.val, hc₂⟩ := by
        apply Subtype.ext
        change torusPolyvectorSmoothCap L (p₀ + 1) q r s hq
            (torusPolyvectorDifferential L p₀ q (y₁ + y₂)) b.val =
          torusPolyvectorSmoothCap L (p₀ + 1) q r s hq
            (torusPolyvectorDifferential L p₀ q y₁) b.val +
            torusPolyvectorSmoothCap L (p₀ + 1) q r s hq
              (torusPolyvectorDifferential L p₀ q y₂) b.val
        rw [map_add, map_add, LinearMap.add_apply]
      rw [hadd_sub]
      exact add_mem (h₁ hc₁) (h₂ hc₂))
    intro η₀ v hc_y
    change (⟨_, hc_y⟩ : torusDolbeaultClosed L (r - q) ((s + p₀) + 1)) ∈
      torusDolbeaultExact L (r - q) ((s + p₀) + 1)
    rw [mem_torusDolbeaultExact_succ_iff]
    have hm : (r - q) + q = r := Nat.sub_add_cancel hq
    let b' : torusDolbeaultClosed L ((r - q) + q) s := castDolbeaultClosed L hm.symm b
    obtain ⟨hc_ω, _, _⟩ := smoothTangentAction_on_closed L q (r - q) s v b'
    let ω' := smoothPolyvectorInterior L q ((r - q) + s) v
      (TorusSmoothForm.castForm L (by omega : r + s = ((r - q) + s) + q) b.val)
    have hω'_mem : ω' ∈ torusDolbeaultClosed L (r - q) s := by
      convert hc_ω using 1
      dsimp only [ω', b', castDolbeaultClosed]
      congr 1
      apply TorusSmoothForm.ext_of_lift; funext x; apply ContinuousAlternatingMap.ext; intro u
      simp only [TorusSmoothForm.lift_castForm_apply]; rfl
    have hω'_split := (mem_torusDolbeaultClosed_iff L (r - q) s ω').1 hω'_mem
    let e₀ : (0 + p₀) + ((r - q) + s) = (r - q) + (s + p₀) := by omega
    let primRaw := TorusSmoothForm.castForm L e₀ (TorusSmoothForm.wedge L η₀.val ω')
    have hprim_pure : primRaw ∈ torusPureForms L (r - q) := by
      have hw :=
        TorusSmoothForm.castForm_mem_pure L e₀
          (TorusSmoothForm.wedge_mem_pure L η₀.property hω'_split.1)
      rwa [Nat.zero_add] at hw
    refine ⟨⟨primRaw, hprim_pure⟩, ?_⟩
    dsimp only [primRaw]
    rw [TorusSmoothForm.dTypeMinus_castForm]
    have hd_zero_eq :
        TorusDolbeault.dTypeMinus (r - q) (TorusSmoothForm.wedge L η₀.val ω') =
          TorusDolbeault.dTypeMinus (0 + (r - q)) (TorusSmoothForm.wedge L η₀.val ω') :=
      congrFun (congrArg (fun m => TorusDolbeault.dTypeMinus m) (Nat.zero_add (r - q)).symm)
        (TorusSmoothForm.wedge L η₀.val ω')
    have hd_wedge :=
      TorusDolbeault.dTypeMinus_wedge L (Nat.zero_le (0 + p₀)) (Nat.le_add_right (r - q) s)
        η₀.val η₀.property ω' hω'_split.1
    rw [hd_zero_eq, hd_wedge, hω'_split.2,
      show TorusSmoothForm.wedge L η₀.val (0 : TorusSmoothForm L ((r - q) + s + 1)) = 0 by
        simpa using
          TorusSmoothForm.wedge_smul_right L (0 : ℂ) η₀.val
            (0 : TorusSmoothForm L ((r - q) + s + 1)),
      map_zero, smul_zero, add_zero,
      torusPolyvectorDifferential_tmul]
    dsimp only [torusPolyvectorSmoothCap, smoothCapOuter, smoothCapCurried, smoothCapApply]
    change TorusSmoothForm.castForm L _
        (TorusSmoothForm.castForm L _
          (TorusSmoothForm.wedge L (TorusDolbeault.dTypeMinus 0 η₀.val) ω')) =
      TorusSmoothForm.castForm L _
        (TorusSmoothForm.wedge L (TorusDolbeault.differential 0 p₀ η₀).val ω')
    rw [TorusDolbeault.differential_val]
    apply TorusSmoothForm.ext_of_lift; funext x; apply ContinuousAlternatingMap.ext; intro u
    simp only [TorusSmoothForm.lift_castForm_apply]
    rfl

private abbrev polyvectorClosedCapInner (p q r s : ℕ) (hq : q ≤ r)
    (z : torusPolyvectorClosed L p q) :
    torusDolbeaultClosed L r s →ₗ[ℂ] torusDolbeaultClosed L (r - q) (s + p) where
  toFun b :=
    ⟨torusPolyvectorSmoothCap L p q r s hq z.val b.val,
      polyvectorSmoothCap_closed L p q r s hq z b⟩
  map_add' b₁ b₂ := Subtype.ext (by
    change torusPolyvectorSmoothCap L p q r s hq z.val (b₁ + b₂).val = _ + _
    rw [Submodule.coe_add, LinearMap.map_add])
  map_smul' c b := Subtype.ext (by
    change torusPolyvectorSmoothCap L p q r s hq z.val (c • b).val = c • _
    rw [Submodule.coe_smul, LinearMap.map_smul])

private def polyvectorClosedCapDescendFn (p q r s : ℕ) (hq : q ≤ r)
    (z : torusPolyvectorClosed L p q) :
    TorusDolbeaultCohomology L r s →ₗ[ℂ] TorusDolbeaultCohomology L (r - q) (s + p) :=
  Submodule.liftQ (torusDolbeaultExact L r s)
    ((torusDolbeaultExact L (r - q) (s + p)).mkQ.comp (polyvectorClosedCapInner L p q r s hq z))
    (fun _ hb => (LinearMap.mem_ker).2
      ((Submodule.Quotient.mk_eq_zero _).2
        (polyvectorSmoothCap_exact_right L p q r s hq z hb)))

private theorem polyvectorClosedCapDescendFn_mkQ (p q r s : ℕ) (hq : q ≤ r)
    (z : torusPolyvectorClosed L p q) (b : torusDolbeaultClosed L r s) :
    polyvectorClosedCapDescendFn L p q r s hq z ((torusDolbeaultExact L r s).mkQ b) =
      (torusDolbeaultExact L (r - q) (s + p)).mkQ
        ⟨torusPolyvectorSmoothCap L p q r s hq z.val b.val,
          polyvectorSmoothCap_closed L p q r s hq z b⟩ := by
  unfold polyvectorClosedCapDescendFn
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply]
  rfl

private def polyvectorClosedCapDescend (p q r s : ℕ) (hq : q ≤ r) :
    torusPolyvectorClosed L p q →ₗ[ℂ]
      TorusDolbeaultCohomology L r s →ₗ[ℂ] TorusDolbeaultCohomology L (r - q) (s + p) where
  toFun := polyvectorClosedCapDescendFn L p q r s hq
  map_add' z₁ z₂ := by
    apply LinearMap.ext; intro α
    obtain ⟨b, rfl⟩ := (torusDolbeaultExact L r s).mkQ_surjective α
    rw [LinearMap.add_apply, polyvectorClosedCapDescendFn_mkQ, polyvectorClosedCapDescendFn_mkQ,
      polyvectorClosedCapDescendFn_mkQ, ← LinearMap.map_add]
    congr 1; apply Subtype.ext
    change torusPolyvectorSmoothCap L p q r s hq (z₁ + z₂).val b.val = _ + _
    rw [Submodule.coe_add, LinearMap.map_add, LinearMap.add_apply]
  map_smul' c z := by
    apply LinearMap.ext; intro α
    obtain ⟨b, rfl⟩ := (torusDolbeaultExact L r s).mkQ_surjective α
    rw [RingHom.id_apply, LinearMap.smul_apply, polyvectorClosedCapDescendFn_mkQ,
      polyvectorClosedCapDescendFn_mkQ, ← LinearMap.map_smul]
    congr 1; apply Subtype.ext
    change torusPolyvectorSmoothCap L p q r s hq (c • z).val b.val = c • _
    rw [Submodule.coe_smul, LinearMap.map_smul, LinearMap.smul_apply]

/-- **Smooth-form polyvector Dolbeault contraction**
`HT^{p, q}_{\bar\partial}(E ⧸ L) → H^{r, s}_{\bar\partial}(E ⧸ L) → H^{r - q, s + p}_{\bar\partial}(E ⧸ L)`
for `q ≤ r`, descended directly from `torusPolyvectorSmoothCap` on the smooth polyvector complex. -/
public def torusPolyvectorCap (p q r s : ℕ) (hq : q ≤ r) :
    TorusPolyvectorDolbeaultCohomology L p q →ₗ[ℂ]
      TorusDolbeaultCohomology L r s →ₗ[ℂ] TorusDolbeaultCohomology L (r - q) (s + p) :=
  Submodule.liftQ (torusPolyvectorExact L p q)
    (polyvectorClosedCapDescend L p q r s hq)
    (fun z hz => (LinearMap.mem_ker).2 (by
      apply LinearMap.ext; intro α
      obtain ⟨b, rfl⟩ := (torusDolbeaultExact L r s).mkQ_surjective α
      change polyvectorClosedCapDescendFn L p q r s hq z ((torusDolbeaultExact L r s).mkQ b) = 0
      rw [polyvectorClosedCapDescendFn_mkQ]
      exact (Submodule.Quotient.mk_eq_zero _).2
        (polyvectorSmoothCap_exact_left L p q r s hq hz b)))

@[simp]
public theorem torusPolyvectorCap_mkQ (p q r s : ℕ) (hq : q ≤ r)
    (z : torusPolyvectorClosed L p q) (b : torusDolbeaultClosed L r s) :
    torusPolyvectorCap L p q r s hq
        ((torusPolyvectorExact L p q).mkQ z) ((torusDolbeaultExact L r s).mkQ b) =
      (torusDolbeaultExact L (r - q) (s + p)).mkQ
        ⟨torusPolyvectorSmoothCap L p q r s hq z.val b.val,
          polyvectorSmoothCap_closed L p q r s hq z b⟩ := by
  unfold torusPolyvectorCap
  rw [Submodule.mkQ_apply (torusPolyvectorExact L p q), Submodule.liftQ_apply]
  exact polyvectorClosedCapDescendFn_mkQ L p q r s hq z b

public theorem torusPolyvectorCap_tensorEquiv_tmul (p q r s : ℕ) (hq : q ≤ r)
    (β : TorusDolbeaultCohomology L 0 p) (v : ↥(⋀[ℂ]^q E))
    (α : TorusDolbeaultCohomology L r s) :
    torusPolyvectorCap L p q r s hq
        (torusPolyvectorDolbeaultTensorEquiv L p q (β ⊗ₜ[ℂ] v)) α =
      torusDolbeaultCastEquiv L (Nat.zero_add (r - q)) (Nat.add_comm p s)
        (torusDolbeaultWedge L 0 p (r - q) s β
          (DirectSum.component ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology L pq.1 pq.2)
            (r - q, s)
            (torusHochschildAction L
              (ExteriorAlgebra.map (LinearPair.inl E ↥(torusPureCovectors (E := E) 0 1)) v.val)
              (torusTotalDolbeaultLof L r s α)))) := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L 0 p).mkQ_surjective β
  obtain ⟨b, rfl⟩ := (torusDolbeaultExact L r s).mkQ_surjective α
  rw [torusPolyvectorDolbeaultTensorEquiv_mkQ_tmul, torusPolyvectorCap_mkQ]
  have hm : (r - q) + q = r := Nat.sub_add_cancel hq
  let b' : torusDolbeaultClosed L ((r - q) + q) s := castDolbeaultClosed L hm.symm b
  obtain ⟨hc, _, hh⟩ := smoothTangentAction_on_closed L q (r - q) s v b'
  rw [lof_mkQ_castDolbeaultClosed L hm.symm b] at hh
  rw [hh]
  have hcomp :
      DirectSum.component ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology L pq.1 pq.2)
        (r - q, s)
        (torusTotalDolbeaultLof L (r - q) s ((torusDolbeaultExact L (r - q) s).mkQ ⟨_, hc⟩)) =
      (torusDolbeaultExact L (r - q) s).mkQ ⟨_, hc⟩ := by
    simp [torusTotalDolbeaultLof]
  rw [hcomp, torusDolbeaultWedge_mkQ, torusDolbeaultCastEquiv_mkQ]
  congr 1; apply Subtype.ext
  dsimp only [torusPolyvectorSmoothCap, smoothCapOuter, smoothCapCurried, smoothCapApply]
  rw [torusDolbeaultClosedWedge_val]
  change TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L a.val _) = _
  have hω'_eq :
      smoothPolyvectorInterior L q ((r - q) + s) v
        (TorusSmoothForm.castForm L (by omega : r + s = ((r - q) + s) + q) b.val) =
      smoothPolyvectorInterior L q ((r - q) + s) v
        (TorusSmoothForm.castForm L (by omega : ((r - q) + q) + s = ((r - q) + s) + q) b'.val) := by
    dsimp only [b', castDolbeaultClosed]
    congr 1
    apply TorusSmoothForm.ext_of_lift; funext x; apply ContinuousAlternatingMap.ext; intro u
    simp only [TorusSmoothForm.lift_castForm_apply]; rfl
  rw [hω'_eq]
  apply TorusSmoothForm.ext_of_lift; funext x; apply ContinuousAlternatingMap.ext; intro u
  simp only [TorusSmoothForm.lift_castForm_apply]
  rfl

/-- Total smooth Dolbeault action of `HT^{p, q}_{\bar\partial}(E ⧸ L)` on `TorusTotalDolbeault L`,
acting by `torusPolyvectorCap` when `q ≤ r` and `0` when `r < q`. -/
public def torusPolyvectorTotalAction (p q : ℕ) :
    TorusPolyvectorDolbeaultCohomology L p q →ₗ[ℂ] Module.End ℂ (TorusTotalDolbeault L) where
  toFun κ :=
    DirectSum.toModule ℂ (ℕ × ℕ) (TorusTotalDolbeault L) fun rs =>
      if hq : q ≤ rs.1 then
        (torusTotalDolbeaultLof L (rs.1 - q) (rs.2 + p)).comp
          (torusPolyvectorCap L p q rs.1 rs.2 hq κ)
      else 0
  map_add' κ₁ κ₂ := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨r, s⟩; apply LinearMap.ext; intro α
    simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof]
    by_cases hq : q ≤ r
    · simp only [hq, ↓reduceDIte, LinearMap.comp_apply, LinearMap.map_add, LinearMap.add_apply]
    · simp only [hq, ↓reduceDIte, LinearMap.zero_apply, add_zero]
  map_smul' c κ := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨r, s⟩; apply LinearMap.ext; intro α
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.toModule_lof,
      RingHom.id_apply]
    by_cases hq : q ≤ r
    · simp only [hq, ↓reduceDIte, LinearMap.comp_apply, LinearMap.map_smul, LinearMap.smul_apply]
    · simp only [hq, ↓reduceDIte, LinearMap.zero_apply, smul_zero]

@[simp]
public theorem torusPolyvectorTotalAction_lof_of_le (p q r s : ℕ) (hq : q ≤ r)
    (κ : TorusPolyvectorDolbeaultCohomology L p q) (α : TorusDolbeaultCohomology L r s) :
    torusPolyvectorTotalAction L p q κ (torusTotalDolbeaultLof L r s α) =
      torusTotalDolbeaultLof L (r - q) (s + p) (torusPolyvectorCap L p q r s hq κ α) := by
  change DirectSum.toModule ℂ (ℕ × ℕ) (TorusTotalDolbeault L) _
      (DirectSum.lof ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology L pq.1 pq.2) (r, s) α) = _
  rw [DirectSum.toModule_lof]
  simp only [hq, ↓reduceDIte, LinearMap.comp_apply]

@[simp]
public theorem torusPolyvectorTotalAction_lof_of_lt (p q r s : ℕ) (hq : r < q)
    (κ : TorusPolyvectorDolbeaultCohomology L p q) (α : TorusDolbeaultCohomology L r s) :
    torusPolyvectorTotalAction L p q κ (torusTotalDolbeaultLof L r s α) = 0 := by
  have hnot : ¬ q ≤ r := Nat.not_le.2 hq
  change DirectSum.toModule ℂ (ℕ × ℕ) (TorusTotalDolbeault L) _
      (DirectSum.lof ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology L pq.1 pq.2) (r, s) α) = 0
  rw [DirectSum.toModule_lof]
  simp only [hnot, ↓reduceDIte, LinearMap.zero_apply]

end CohomologyPolyvectorCap
end SmoothPolyvectorContraction

end PolyvectorDolbeaultComplex

section KoszulAndCoordinateHKRComparison

section ModelAndCoordinateSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- Space of translation-invariant `(1, 0) ⊕ (0, 1)`-covectors on `E`, realized via the shared
`LinearPair` wrapper. -/
public abbrev TorusInvOneForms (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] : Type _ :=
  LinearPair ↥(torusPureCovectors (E := E) 1 0) ↥(torusPureCovectors (E := E) 0 1)

private theorem oneCovectorToCLM_smul_holo (ζ : torusPureCovectors (E := E) 1 0)
    (c : ℂ) (u : E) :
    oneCovectorToCLM ζ.val (c • u) = c * oneCovectorToCLM ζ.val u := by
  have hr (r : ℝ) (w : E) : (r : ℂ) • w = r • w := by
    conv_rhs => rw [← one_smul ℂ w]
    rw [← smul_assoc, Complex.real_smul, mul_one]
  have hcs : c • u = (c.re : ℝ) • u + (c.im : ℝ) • (Complex.I • u) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, ← smul_eq_mul, smul_assoc, hr, hr]
  rw [hcs, (oneCovectorToCLM ζ.val).map_add, (oneCovectorToCLM ζ.val).map_smul,
    (oneCovectorToCLM ζ.val).map_smul, oneCovectorToCLM_holo_of_pure ζ u,
    Complex.real_smul, Complex.real_smul]
  calc
    (c.re : ℂ) * oneCovectorToCLM ζ.val u +
        (c.im : ℂ) * (Complex.I * oneCovectorToCLM ζ.val u)
      = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * oneCovectorToCLM ζ.val u := by ring
    _ = c * oneCovectorToCLM ζ.val u := by rw [Complex.re_add_im]

private theorem oneCovectorToCLM_smul_anti (ξ : torusPureCovectors (E := E) 0 1)
    (c : ℂ) (u : E) :
    oneCovectorToCLM ξ.val (c • u) = (starRingEnd ℂ c) * oneCovectorToCLM ξ.val u := by
  have hr (r : ℝ) (w : E) : (r : ℂ) • w = r • w := by
    conv_rhs => rw [← one_smul ℂ w]
    rw [← smul_assoc, Complex.real_smul, mul_one]
  have hcs : c • u = (c.re : ℝ) • u + (c.im : ℝ) • (Complex.I • u) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, ← smul_eq_mul, smul_assoc, hr, hr]
  have hconj : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hcs, (oneCovectorToCLM ξ.val).map_add, (oneCovectorToCLM ξ.val).map_smul,
    (oneCovectorToCLM ξ.val).map_smul, oneCovectorToCLM_anti_of_pure ξ u,
    Complex.real_smul, Complex.real_smul, hconj]
  ring

/-- `ℂ`-linear pairing of tangent vectors `z : E` against `(1, 0)`-covectors. -/
public def torusHoloDual : E →ₗ[ℂ] Module.Dual ℂ ↥(torusPureCovectors (E := E) 1 0) where
  toFun z :=
    { toFun := fun ζ => oneCovectorToCLM ζ.val z
      map_add' := fun ζ₁ ζ₂ => by
        simp only [Submodule.coe_add, oneCovectorToCLM_apply, ContinuousAlternatingMap.add_apply]
      map_smul' := fun c ζ => by
        simp only [Submodule.coe_smul, oneCovectorToCLM_apply, ContinuousAlternatingMap.smul_apply,
          RingHom.id_apply, smul_eq_mul] }
  map_add' z₁ z₂ := by
    apply LinearMap.ext; intro ζ
    exact (oneCovectorToCLM ζ.val).map_add z₁ z₂
  map_smul' c z := by
    apply LinearMap.ext; intro ζ
    exact oneCovectorToCLM_smul_holo ζ c z

/-- Evaluation of the `(1, 0)`-component of `TorusInvOneForms E` on a tangent vector `z : E`. -/
public def torusHolEvalDual (z : E) : Module.Dual ℂ (TorusInvOneForms E) :=
  (torusHoloDual z).comp
    (LinearPair.fstLM ↥(torusPureCovectors (E := E) 1 0) ↥(torusPureCovectors (E := E) 0 1))

@[simp]
public theorem torusHolEvalDual_apply (z : E) (m : TorusInvOneForms E) :
    torusHolEvalDual z m = oneCovectorToCLM m.1.val z := by
  rfl

/-- Degree-1 HKR generator operator `(z, ξ) ↦ ι_z + ((0, ξ) ∧ ·)` on
`ExteriorAlgebra ℂ (TorusInvOneForms E)`, instantiated from `pairHochschildGenOp`. -/
public def torusModelHochschildGenOp :
    TorusHochschildGen E →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ (TorusInvOneForms E)) :=
  pairHochschildGenOp (Ω₂ := ↥(torusPureCovectors (E := E) 0 1)) torusHoloDual

public theorem torusModelHochschildGenOp_sq_zero (v : TorusHochschildGen E) :
    torusModelHochschildGenOp v * torusModelHochschildGenOp v = 0 :=
  pairHochschildGenOp_sq_zero torusHoloDual v

/-- Intrinsic `ExteriorAlgebra` HKR polyvector action via `pairHochschildAction`. -/
public def torusModelHochschildAction :
    TorusHochschildPolyvectors E →ₐ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ (TorusInvOneForms E)) :=
  pairHochschildAction (Ω₂ := ↥(torusPureCovectors (E := E) 0 1)) torusHoloDual

@[simp]
public theorem torusModelHochschildAction_ι (v : TorusHochschildGen E) :
    torusModelHochschildAction (ExteriorAlgebra.ι ℂ v) = torusModelHochschildGenOp v :=
  pairHochschildAction_ι torusHoloDual v

/-- Degree-`k` algebraic model HKR contraction operator on `ExteriorAlgebra ℂ (TorusInvOneForms E)`. -/
public def torusModelHochschildContraction (k : ℕ)
    (x : ExteriorAlgebra ℂ (TorusInvOneForms E)) :
    ↥(⋀[ℂ]^k (TorusHochschildGen E)) →ₗ[ℂ] ExteriorAlgebra ℂ (TorusInvOneForms E) where
  toFun w := torusModelHochschildAction w.val x
  map_add' w₁ w₂ := by simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' c w := by
    rw [RingHom.id_apply, Submodule.coe_smul, Algebra.smul_def, map_mul, AlgHom.commutes,
      Module.End.mul_apply, Module.algebraMap_end_apply]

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
private theorem alt1_ext {a b : Alt 1 E} (h : oneCovectorToCLM a = oneCovectorToCLM b) :
    a = b := by
  ext v
  have hv : v = fun _ : Fin 1 => v 0 :=
    funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [hv, ← oneCovectorToCLM_apply, ← oneCovectorToCLM_apply, h]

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

/-- Coordinate `ℂ`-linear equivalence `(Fin d → ℂ) ≃ₗ[ℂ] ↥(torusPureCovectors 1 0)`. -/
public def coordHoloCovectorEquiv {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    (Fin d → ℂ) ≃ₗ[ℂ] ↥(torusPureCovectors (E := E) 1 0) where
  toLinearMap := coordHoloCovector B
  invFun ζ i := oneCovectorToCLM ζ.val (B i)
  left_inv f := by
    funext j
    change oneCovectorToCLM (clmToAlt1 (∑ i : Fin d, f i • basisHoloCLM B i)) (B j) = f j
    rw [oneCovectorToCLM_clmToAlt1]
    simp only [_root_.sum_apply, _root_.smul_apply, basisHoloCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  right_inv ζ := by
    apply Subtype.ext; apply alt1_ext; ext w
    change oneCovectorToCLM (clmToAlt1 (∑ i : Fin d, oneCovectorToCLM ζ.val (B i) • basisHoloCLM B i)) w =
      oneCovectorToCLM ζ.val w
    rw [oneCovectorToCLM_clmToAlt1]
    conv_rhs => rw [← B.sum_repr w]
    have hlin : oneCovectorToCLM ζ.val (∑ i : Fin d, (B.repr w i) • B i) =
        ∑ i : Fin d, (B.repr w i) * oneCovectorToCLM ζ.val (B i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact oneCovectorToCLM_smul_holo ζ (B.repr w i) (B i)
    rw [hlin]
    simp only [_root_.sum_apply, _root_.smul_apply, basisHoloCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
      Module.Basis.coord_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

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

/-- Coordinate `ℂ`-linear equivalence `(Fin d → ℂ) ≃ₗ[ℂ] ↥(torusPureCovectors 0 1)`. -/
public def coordAntiCovectorEquiv {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    (Fin d → ℂ) ≃ₗ[ℂ] ↥(torusPureCovectors (E := E) 0 1) where
  toLinearMap := coordAntiCovector B
  invFun ξ i := oneCovectorToCLM ξ.val (B i)
  left_inv h := by
    funext j
    change oneCovectorToCLM (clmToAlt1 (∑ i : Fin d, h i • basisAntiCLM B i)) (B j) = h j
    rw [oneCovectorToCLM_clmToAlt1]
    simp only [_root_.sum_apply, _root_.smul_apply, basisAntiCLM, basisHoloCLM,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, apply_ite (starRingEnd ℂ), map_one, map_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  right_inv ξ := by
    apply Subtype.ext; apply alt1_ext; ext w
    change oneCovectorToCLM (clmToAlt1 (∑ i : Fin d, oneCovectorToCLM ξ.val (B i) • basisAntiCLM B i)) w =
      oneCovectorToCLM ξ.val w
    rw [oneCovectorToCLM_clmToAlt1]
    conv_rhs => rw [← B.sum_repr w]
    have hlin : oneCovectorToCLM ξ.val (∑ i : Fin d, (B.repr w i) • B i) =
        ∑ i : Fin d, (starRingEnd ℂ (B.repr w i)) * oneCovectorToCLM ξ.val (B i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact oneCovectorToCLM_smul_anti ξ (B.repr w i) (B i)
    rw [hlin]
    simp only [_root_.sum_apply, _root_.smul_apply, basisAntiCLM, basisHoloCLM,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
      Module.Basis.coord_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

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

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
/-- Coordinate `ℂ`-linear equivalence `Module.Dual ℂ (Fin d → ℂ) ≃ₗ[ℂ] E`. -/
public def coordTangentVecEquiv {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    Module.Dual ℂ (Fin d → ℂ) ≃ₗ[ℂ] E where
  toLinearMap := coordTangentVec B
  invFun z := ∑ i : Fin d, B.coord i z • LinearMap.proj i
  left_inv g := by
    apply LinearMap.ext; intro f
    change (∑ i : Fin d, B.coord i (∑ j : Fin d, g (Pi.single j 1) • B j) • LinearMap.proj i) f = g f
    simp only [map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply]
    calc
      ∑ i : Fin d, g (Pi.single i 1) * f i
        = ∑ i : Fin d, g (f i • Pi.single i 1) := by
            apply Finset.sum_congr rfl; intro i _; rw [map_smul, smul_eq_mul]; ring
      _ = g (∑ i : Fin d, f i • Pi.single i 1) := (map_sum g _ _).symm
      _ = g f := by congr 1; funext k; simp [Pi.single_apply]
  right_inv z := by
    change ∑ j : Fin d,
        ((∑ i : Fin d, B.coord i z • LinearMap.proj i) (Pi.single j 1)) • B j = z
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Module.Basis.coord_apply]
    exact B.sum_repr z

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
          apply Finset.sum_congr rfl; intro i _; rw [map_smul, smul_eq_mul]
    _ = g (∑ i : Fin d, f i • Pi.single i 1) := (map_sum g _ _).symm
    _ = g f := by congr 1; funext k; simp [Pi.single_apply]

/-- Coordinate `(1, 0) ⊕ (0, 1)`-covector `ℂ`-linear equivalence onto `TorusInvOneForms E`. -/
public def coordPairToInvOneFormsEquiv {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    ((Fin d → ℂ) × (Fin d → ℂ)) ≃ₗ[ℂ] TorusInvOneForms E :=
  (LinearPair.prodEquiv (Fin d → ℂ) (Fin d → ℂ)).trans
    (LinearPair.congrEquiv (coordHoloCovectorEquiv B) (coordAntiCovectorEquiv B))

/-- Coordinate `(1, 0) ⊕ (0, 1)`-covector linear map into `TorusInvOneForms E`. -/
public def coordPairToInvOneForms {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    ((Fin d → ℂ) × (Fin d → ℂ)) →ₗ[ℂ] TorusInvOneForms E :=
  (coordPairToInvOneFormsEquiv B).toLinearMap

/-- Coordinate `ExteriorAlgebra` isomorphism onto `ExteriorAlgebra ℂ (TorusInvOneForms E)`. -/
public def coordToInvExteriorEquiv {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ)) ≃ₐ[ℂ] ExteriorAlgebra ℂ (TorusInvOneForms E) :=
  exteriorAlgebraMapEquiv (coordPairToInvOneFormsEquiv B)

/-- Coordinate `ExteriorAlgebra` embedding into `ExteriorAlgebra ℂ (TorusInvOneForms E)`. -/
public def coordToInvExterior {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ)) →ₐ[ℂ] ExteriorAlgebra ℂ (TorusInvOneForms E) :=
  (coordToInvExteriorEquiv B).toAlgHom

/-- Coordinate degree-1 Hochschild generator `ℂ`-linear equivalence onto `TorusHochschildGen E`. -/
public def coordPairToTorusHochschildEquiv {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) ≃ₗ[ℂ] TorusHochschildGen E :=
  (LinearPair.prodEquiv (Module.Dual ℂ (Fin d → ℂ)) (Fin d → ℂ)).trans
    (LinearPair.congrEquiv (coordTangentVecEquiv B) (coordAntiCovectorEquiv B))

/-- Coordinate degree-1 Hochschild generator linear map into `TorusHochschildGen E`. -/
public def coordPairToTorusHochschild {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) →ₗ[ℂ] TorusHochschildGen E :=
  (coordPairToTorusHochschildEquiv B).toLinearMap

/-- Coordinate polyvector `ExteriorAlgebra` isomorphism onto `TorusHochschildPolyvectors E`. -/
public def coordToTorusHochschildEquiv {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) ≃ₐ[ℂ]
      TorusHochschildPolyvectors E :=
  exteriorAlgebraMapEquiv (coordPairToTorusHochschildEquiv B)

/-- Coordinate polyvector `ExteriorAlgebra` embedding into `TorusHochschildPolyvectors E`. -/
public def coordToTorusHochschild {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) →ₐ[ℂ]
      TorusHochschildPolyvectors E :=
  (coordToTorusHochschildEquiv B).toAlgHom

end CoordinateMaps
end ModelAndCoordinateSetup

private def endConjAlgEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] (e : M₁ ≃ₗ[ℂ] M₂) :
    Module.End ℂ M₁ ≃ₐ[ℂ] Module.End ℂ M₂ where
  toFun f := e.toLinearMap.comp (f.comp e.symm.toLinearMap)
  invFun g := e.symm.toLinearMap.comp (g.comp e.toLinearMap)
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp
  map_mul' f₁ f₂ := by ext y; simp
  map_add' f₁ f₂ := by ext y; simp
  commutes' r := by ext y; simp

/-- Coordinate `ExteriorAlgebra` HKR polyvector action in dimension `d`, derived directly from the
shared generic `pairHochschildAction`. -/
public def coordHochschildAction (d : ℕ) :
    ExteriorAlgebra ℂ (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) →ₐ[ℂ]
      Module.End ℂ (ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) :=
  let eForm := exteriorAlgebraMapEquiv (LinearPair.prodEquiv (Fin d → ℂ) (Fin d → ℂ))
  let eGen := exteriorAlgebraMapEquiv
    (LinearPair.prodEquiv (Module.Dual ℂ (Fin d → ℂ)) (Fin d → ℂ))
  (endConjAlgEquiv eForm.toLinearEquiv).symm.toAlgHom.comp
    ((pairHochschildAction (Ω₂ := Fin d → ℂ)
        (LinearMap.id : Module.Dual ℂ (Fin d → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin d → ℂ))).comp
      eGen.toAlgHom)

private theorem coordHochschildAction_apply (d : ℕ)
    (u : ExteriorAlgebra ℂ (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)))
    (x : ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) :
    coordHochschildAction d u x =
      (exteriorAlgebraMapEquiv (LinearPair.prodEquiv (Fin d → ℂ) (Fin d → ℂ))).symm
        (pairHochschildAction (Ω₂ := Fin d → ℂ)
          (LinearMap.id : Module.Dual ℂ (Fin d → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin d → ℂ))
          (exteriorAlgebraMapEquiv
            (LinearPair.prodEquiv (Module.Dual ℂ (Fin d → ℂ)) (Fin d → ℂ)) u)
          (exteriorAlgebraMapEquiv (LinearPair.prodEquiv (Fin d → ℂ) (Fin d → ℂ)) x)) := by
  unfold coordHochschildAction
  simp [endConjAlgEquiv]
  rfl

/-- Coordinate degree-1 HKR generator operator on `ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))`. -/
public def coordHochschildGenOp (d : ℕ) :
    (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) →ₗ[ℂ]
      Module.End ℂ (ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) :=
  (coordHochschildAction d).toLinearMap.comp (ExteriorAlgebra.ι ℂ)

@[simp]
public theorem coordHochschildAction_ι (d : ℕ)
    (p : Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) :
    coordHochschildAction d (ExteriorAlgebra.ι ℂ p) = coordHochschildGenOp d p := by
  rfl

public theorem coordHochschildGenOp_apply (d : ℕ)
    (p : Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ))
    (x : ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) :
    coordHochschildGenOp d p x =
      CliffordAlgebra.contractLeft (p.1.comp (LinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ))) x +
        ExteriorAlgebra.ι ℂ ((0 : Fin d → ℂ), p.2) * x := by
  let eP := LinearPair.prodEquiv (Fin d → ℂ) (Fin d → ℂ)
  have hstep :
      coordHochschildGenOp d p x =
        (exteriorAlgebraMapEquiv eP).symm
          (pairHochschildGenOp (Ω₂ := Fin d → ℂ) LinearMap.id ⟨p.1, p.2⟩
            (exteriorAlgebraMapEquiv eP x)) := by
    unfold coordHochschildGenOp coordHochschildAction endConjAlgEquiv
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      exteriorAlgebraMapEquiv_toAlgHom, ExteriorAlgebra.map_apply_ι, LinearPair.prodEquiv,
      LinearMap.coe_mk, AddHom.coe_mk, pairHochschildAction_ι, AlgEquiv.symm_mk,
      AlgEquiv.toLinearEquiv_toLinearMap]
    rfl
  rw [hstep]
  simp only [pairHochschildGenOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.mulLeft_apply, map_add, exteriorAlgebraMapEquiv_symm]
  congr 1
  · have hc := exteriorMap_contractLeft eP.symm.toLinearMap
      (p.1.comp (LinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ)))
      (ExteriorAlgebra.map eP.toLinearMap x)
    have hcomp :
        (p.1.comp (LinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ))).comp eP.symm.toLinearMap =
          p.1.comp (LinearPair.fstLM (Fin d → ℂ) (Fin d → ℂ)) := by
      apply LinearMap.ext; rintro ⟨f, f'⟩; rfl
    rw [hcomp] at hc
    have hinv : ExteriorAlgebra.map eP.symm.toLinearMap (ExteriorAlgebra.map eP.toLinearMap x) = x :=
      (exteriorAlgebraMapEquiv eP).left_inv x
    exact hc.trans (congrArg _ hinv)
  · change ExteriorAlgebra.map eP.symm.toLinearMap
        (ExteriorAlgebra.ι ℂ (LinearPair.inr (Fin d → ℂ) (Fin d → ℂ) p.2) *
          ExteriorAlgebra.map eP.toLinearMap x) = _
    rw [map_mul, ExteriorAlgebra.map_apply_ι,
      show ExteriorAlgebra.map eP.symm.toLinearMap (ExteriorAlgebra.map eP.toLinearMap x) = x from
        (exteriorAlgebraMapEquiv eP).left_inv x]
    rfl

public theorem coordHochschildGenOp_sq_zero (d : ℕ)
    (p : Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ)) :
    coordHochschildGenOp d p * coordHochschildGenOp d p = 0 :=
  ExteriorAlgebra.comp_ι_sq_zero (coordHochschildAction d) p

/-- Degree-`k` coordinate HKR contraction operator in dimension `d`. -/
public def coordHochschildContraction (d k : ℕ)
    (x : ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) :
    ↥(⋀[ℂ]^k (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ))) →ₗ[ℂ]
      ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ)) where
  toFun w := coordHochschildAction d w.val x
  map_add' w₁ w₂ := by simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' c w := by
    rw [RingHom.id_apply, Submodule.coe_smul, Algebra.smul_def, map_mul, AlgHom.commutes,
      Module.End.mul_apply, Module.algebraMap_end_apply]

section TorusRealizationAndIntertwining

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private def coordLinearPairFormMap [FiniteDimensional ℝ E]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    LinearPair (Fin d → ℂ) (Fin d → ℂ) →ₗ[ℂ] TorusInvOneForms E where
  toFun p := ⟨coordHoloCovector B p.1, coordAntiCovector B p.2⟩
  map_add' _ _ := by apply LinearPair.ext <;> simp
  map_smul' _ _ := by apply LinearPair.ext <;> simp

private def coordLinearPairGenMap [FiniteDimensional ℝ E]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    LinearPair (Module.Dual ℂ (Fin d → ℂ)) (Fin d → ℂ) →ₗ[ℂ] TorusHochschildGen E where
  toFun p := ⟨coordTangentVec B p.1, coordAntiCovector B p.2⟩
  map_add' _ _ := by apply LinearPair.ext <;> simp
  map_smul' _ _ := by apply LinearPair.ext <;> simp

private theorem coordLinearPairFormMap_comp [FiniteDimensional ℝ E]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    (ExteriorAlgebra.map (coordLinearPairFormMap B)).comp
        (exteriorAlgebraMapEquiv (LinearPair.prodEquiv (Fin d → ℂ) (Fin d → ℂ))).toAlgHom =
      coordToInvExterior B := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext; rintro ⟨f, f'⟩
  change ExteriorAlgebra.map (coordLinearPairFormMap B)
      ((exteriorAlgebraMapEquiv (LinearPair.prodEquiv (Fin d → ℂ) (Fin d → ℂ))).toAlgHom
        (ExteriorAlgebra.ι ℂ (f, f'))) =
    (coordToInvExteriorEquiv B).toAlgHom (ExteriorAlgebra.ι ℂ (f, f'))
  dsimp only [coordToInvExteriorEquiv]
  rw [exteriorAlgebraMapEquiv_toAlgHom, exteriorAlgebraMapEquiv_toAlgHom,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
  congr 1

private theorem coordLinearPairGenMap_comp [FiniteDimensional ℝ E]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    (ExteriorAlgebra.map (coordLinearPairGenMap B)).comp
        (exteriorAlgebraMapEquiv
          (LinearPair.prodEquiv (Module.Dual ℂ (Fin d → ℂ)) (Fin d → ℂ))).toAlgHom =
      coordToTorusHochschild B := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext; rintro ⟨g, f'⟩
  change ExteriorAlgebra.map (coordLinearPairGenMap B)
      ((exteriorAlgebraMapEquiv
          (LinearPair.prodEquiv (Module.Dual ℂ (Fin d → ℂ)) (Fin d → ℂ))).toAlgHom
        (ExteriorAlgebra.ι ℂ (g, f'))) =
    (coordToTorusHochschildEquiv B).toAlgHom (ExteriorAlgebra.ι ℂ (g, f'))
  dsimp only [coordToTorusHochschildEquiv]
  rw [exteriorAlgebraMapEquiv_toAlgHom, exteriorAlgebraMapEquiv_toAlgHom,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
  congr 1

public theorem coordToInvExterior_intertwines [FiniteDimensional ℝ E]
    {d : ℕ} (B : Module.Basis (Fin d) ℂ E)
    (u : ExteriorAlgebra ℂ (Module.Dual ℂ (Fin d → ℂ) × (Fin d → ℂ))) :
    (coordToInvExterior B).toLinearMap.comp (coordHochschildAction d u) =
      (torusModelHochschildAction (coordToTorusHochschild B u)).comp
        (coordToInvExterior B).toLinearMap := by
  let eForm := exteriorAlgebraMapEquiv (LinearPair.prodEquiv (Fin d → ℂ) (Fin d → ℂ))
  let eGen := exteriorAlgebraMapEquiv
    (LinearPair.prodEquiv (Module.Dual ℂ (Fin d → ℂ)) (Fin d → ℂ))
  have hint := pairHochschildAction_intertwines
    (LinearMap.id : Module.Dual ℂ (Fin d → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin d → ℂ))
    (torusHoloDual (E := E))
    (coordTangentVec B) (coordHoloCovector B) (coordAntiCovector B)
    (fun g f => oneCovectorToCLM_coordHolo_coordTangent B f g)
    (eGen u)
  apply LinearMap.ext; intro x
  have hx := LinearMap.congr_fun hint (eForm x)
  have hΩ_x : ExteriorAlgebra.map (coordLinearPairFormMap B) (eForm x) = coordToInvExterior B x :=
    AlgHom.congr_fun (coordLinearPairFormMap_comp B) x
  have hT_u : ExteriorAlgebra.map (coordLinearPairGenMap B) (eGen u) = coordToTorusHochschild B u :=
    AlgHom.congr_fun (coordLinearPairGenMap_comp B) u
  dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hx ⊢
  change ExteriorAlgebra.map (coordLinearPairFormMap B)
      (pairHochschildAction LinearMap.id (eGen u) (eForm x)) =
    pairHochschildAction torusHoloDual
      (ExteriorAlgebra.map (coordLinearPairGenMap B) (eGen u))
      (ExteriorAlgebra.map (coordLinearPairFormMap B) (eForm x)) at hx
  rw [hΩ_x, hT_u] at hx
  unfold torusModelHochschildAction
  rw [coordHochschildAction_apply, ← hx]
  let y := pairHochschildAction (Ω₂ := Fin d → ℂ) LinearMap.id (eGen u) (eForm x)
  calc
    coordToInvExterior B (eForm.symm y)
      = ((ExteriorAlgebra.map (coordLinearPairFormMap B)).comp eForm.toAlgHom) (eForm.symm y) := by
          rw [coordLinearPairFormMap_comp B]
    _ = ExteriorAlgebra.map (coordLinearPairFormMap B) (eForm (eForm.symm y)) := rfl
    _ = ExteriorAlgebra.map (coordLinearPairFormMap B) y := by rw [eForm.apply_symm_apply y]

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
    simp only [LinearPair.fst_add, LinearPair.snd_add, map_add]
    abel
  map_smul' c m := by
    simp only [LinearPair.fst_smul, LinearPair.snd_smul, map_smul,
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
      rw [CliffordAlgebra.contractLeft_algebraMap, LinearMap.map_zero]
      change 0 = torusTotalInterior L z
        (torusInvExteriorAction L (algebraMap ℂ (ExteriorAlgebra ℂ (TorusInvOneForms E)) r)
          (torusTotalUnit L))
      rw [AlgHom.commutes, Module.algebraMap_end_apply, LinearMap.map_smul, torusTotalUnit,
        torusTotalInterior_lof_zero, smul_zero])
    (fun a b iha ihb => by
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, iha, ihb])
    (fun a m iha => ?_) x
  have hmul : ∀ b : ExteriorAlgebra ℂ (TorusInvOneForms E),
      torusExteriorToDolbeault L (ExteriorAlgebra.ι ℂ m * b) =
        torusTotalOneWedge L m (torusExteriorToDolbeault L b) := by
    intro b
    change torusInvExteriorAction L (ExteriorAlgebra.ι ℂ m * b) (torusTotalUnit L) = _
    rw [_root_.map_mul, Module.End.mul_apply, torusInvExteriorAction_ι]
    rfl
  have hcl :
      CliffordAlgebra.contractLeft (torusHolEvalDual z) (ExteriorAlgebra.ι ℂ m * a) +
        ExteriorAlgebra.ι ℂ m * CliffordAlgebra.contractLeft (torusHolEvalDual z) a =
      (torusHolEvalDual z m) • a := by
    have hc :
        CliffordAlgebra.contractLeft (torusHolEvalDual z) (ExteriorAlgebra.ι ℂ m * a) =
          (torusHolEvalDual z m) • a -
            ExteriorAlgebra.ι ℂ m * CliffordAlgebra.contractLeft (torusHolEvalDual z) a :=
      CliffordAlgebra.contractLeft_ι_mul (torusHolEvalDual z) m a
    rw [hc, sub_add_cancel]
  have hmap := congrArg (torusExteriorToDolbeault L) hcl
  rw [LinearMap.map_add, LinearMap.map_smul, hmul, iha] at hmap
  let y := torusExteriorToDolbeault L a
  let lhs := torusExteriorToDolbeault L
    (CliffordAlgebra.contractLeft (torusHolEvalDual z) (ExteriorAlgebra.ι ℂ m * a))
  let w₁ := torusTotalHoloWedge L m.1 (torusTotalInterior L z y)
  let w₂ := torusTotalAntiWedge L m.2 (torusTotalInterior L z y)
  have hmap' : lhs + (w₁ + w₂) = (oneCovectorToCLM m.1.val z) • y := hmap
  have hcar :
      torusTotalInterior L z (torusTotalHoloWedge L m.1 y) + w₁ =
      (oneCovectorToCLM m.1.val z) • y :=
    LinearMap.congr_fun (torusTotalKoszulCAR L z m.1) y
  have hanti :
      torusTotalInterior L z (torusTotalAntiWedge L m.2 y) + w₂ = 0 :=
    LinearMap.congr_fun (torusTotalInterior_antiWedge_anticomm L z m.2) y
  have hrhs :
      torusTotalInterior L z (torusExteriorToDolbeault L (ExteriorAlgebra.ι ℂ m * a)) +
        (w₁ + w₂) =
      (oneCovectorToCLM m.1.val z) • y := by
    rw [hmul]
    change torusTotalInterior L z (torusTotalHoloWedge L m.1 y + torusTotalAntiWedge L m.2 y) +
        (w₁ + w₂) = _
    rw [LinearMap.map_add]
    calc
      (torusTotalInterior L z (torusTotalHoloWedge L m.1 y) +
          torusTotalInterior L z (torusTotalAntiWedge L m.2 y)) + (w₁ + w₂)
        = (torusTotalInterior L z (torusTotalHoloWedge L m.1 y) + w₁) +
            (torusTotalInterior L z (torusTotalAntiWedge L m.2 y) + w₂) := by
          rw [add_assoc, ← add_assoc (torusTotalInterior L z (torusTotalAntiWedge L m.2 y)),
            add_comm (torusTotalInterior L z (torusTotalAntiWedge L m.2 y)) w₁,
            add_assoc w₁, ← add_assoc]
      _ = (oneCovectorToCLM m.1.val z) • y + 0 := by rw [hcar, hanti]
      _ = (oneCovectorToCLM m.1.val z) • y := add_zero _
  exact add_right_cancel (hmap'.trans hrhs.symm)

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
      torusModelHochschildGenOp, pairHochschildGenOp,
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

section CompactTorusEquivalencesAndRank

variable [IsZLattice ℝ L]

private def torusTotalDolbeaultToTotalAltFwd :
    TorusTotalDolbeault L →ₗ[ℂ] (⨁ k : ℕ, Alt k E) :=
  DirectSum.toModule ℂ (ℕ × ℕ) (⨁ k : ℕ, Alt k E) fun pq =>
    (DirectSum.lof ℂ ℕ (fun k => Alt k E) (pq.1 + pq.2)).comp
      ((torusDeRhamEquiv L (pq.1 + pq.2)).symm.toLinearMap.comp
        ((torusPureClasses (k := pq.1 + pq.2) L pq.1).subtype.comp
          (torusDolbeaultDeRhamEquiv L pq.1 pq.2).toLinearMap))

private def torusTotalDolbeaultToTotalAltBwd :
    (⨁ k : ℕ, Alt k E) →ₗ[ℂ] TorusTotalDolbeault L :=
  DirectSum.toModule ℂ ℕ (TorusTotalDolbeault L) fun k =>
    (DirectSum.toModule ℂ (Fin (k + 1)) (TorusTotalDolbeault L) fun j =>
        torusTotalDolbeaultLof L j.val (k - j.val)).comp
      ((torusDolbeaultHodgeDecomposition L k).symm.toLinearMap.comp
        (torusDeRhamEquiv L k).toLinearMap)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem lof_deRham_cast {k₁ k₂ : ℕ} (hk : k₁ = k₂) (c : TorusDeRhamCohomology L k₁) :
    DirectSum.lof ℂ ℕ (fun m => Alt m E) k₁ ((torusDeRhamEquiv L k₁).symm c) =
      DirectSum.lof ℂ ℕ (fun m => Alt m E) k₂
        ((torusDeRhamEquiv L k₂).symm (cast (congrArg (TorusDeRhamCohomology L) hk) c)) := by
  subst hk
  rfl

/-- Canonical `ℂ`-linear equivalence between total smooth Dolbeault cohomology
`TorusTotalDolbeault L` and the total translation-invariant alternating covector space
`⨁ k : ℕ, Alt k E`. -/
public def torusTotalDolbeaultToTotalAlt :
    TorusTotalDolbeault L ≃ₗ[ℂ] (⨁ k : ℕ, Alt k E) := by
  let fwd := torusTotalDolbeaultToTotalAltFwd L
  let bwd := torusTotalDolbeaultToTotalAltBwd L
  have hleft : bwd.comp fwd = LinearMap.id := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨p, q⟩; apply LinearMap.ext; intro α
    simp only [fwd, bwd, torusTotalDolbeaultToTotalAltFwd, torusTotalDolbeaultToTotalAltBwd,
      LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof,
      Submodule.coe_subtype, LinearEquiv.coe_coe]
    rw [LinearEquiv.apply_symm_apply]
    have hsub : ∀ (q' : ℕ) (hq' : (p + q') - p = q')
        (α' : TorusDolbeaultCohomology L p q'),
        (torusDolbeaultHodgeDecomposition L (p + q')).symm
            ((torusDolbeaultDeRhamEquiv L p q' α').val) =
          DirectSum.lof ℂ (Fin (p + q' + 1))
            (fun j => TorusDolbeaultCohomology L j.val ((p + q') - j.val))
            ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q')⟩ (hq'.symm ▸ α') ∧
        torusTotalDolbeaultLof L p ((p + q') - p) (hq'.symm ▸ α') =
          torusTotalDolbeaultLof L p q' α' := by
      intro q' hq' α'
      let k₀ := p + q'
      have hgen : ∀ (m : ℕ) (hm : k₀ - p = m) (hk : p + m = k₀)
          (β : TorusDolbeaultCohomology L p m),
          (torusDolbeaultHodgeDecomposition L k₀).symm
              (cast (congrArg (TorusDeRhamCohomology L) hk)
                (torusDolbeaultDeRhamEquiv L p m β).val) =
            DirectSum.lof ℂ (Fin (k₀ + 1))
              (fun j => TorusDolbeaultCohomology L j.val (k₀ - j.val))
              ⟨p, Nat.lt_succ_of_le (hk ▸ Nat.le_add_right p m)⟩ (hm.symm ▸ β) ∧
          torusTotalDolbeaultLof L p (k₀ - p) (hm.symm ▸ β) =
            torusTotalDolbeaultLof L p m β := by
        intro m hm hk β
        subst hm
        refine ⟨?_, rfl⟩
        apply (torusDolbeaultHodgeDecomposition L k₀).injective
        rw [LinearEquiv.apply_symm_apply, torusDolbeaultHodgeDecomposition_lof,
          pureClassesCastEquiv_val]
      exact hgen q' hq' rfl α'
    obtain ⟨h₁, h₂⟩ := hsub q (Nat.add_sub_cancel_left p q) α
    rw [h₁, DirectSum.toModule_lof, h₂]
    rfl
  have hright : fwd.comp bwd = LinearMap.id := by
    apply DirectSum.linearMap_ext ℂ
    intro k; apply LinearMap.ext; intro a
    simp only [bwd, torusTotalDolbeaultToTotalAltBwd, LinearMap.comp_apply, LinearMap.id_apply,
      DirectSum.toModule_lof, LinearEquiv.coe_coe]
    suffices h : ∀ u : ⨁ j : Fin (k + 1), TorusDolbeaultCohomology L j.val (k - j.val),
        fwd (DirectSum.toModule ℂ (Fin (k + 1)) (TorusTotalDolbeault L)
            (fun j => torusTotalDolbeaultLof L j.val (k - j.val)) u) =
          DirectSum.lof ℂ ℕ (fun m => Alt m E) k
            ((torusDeRhamEquiv L k).symm (torusDolbeaultHodgeDecomposition L k u)) by
      rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    intro u
    induction u using DirectSum.induction_on with
    | zero =>
      rw [LinearMap.map_zero, LinearMap.map_zero, LinearEquiv.map_zero,
        LinearEquiv.map_zero, LinearMap.map_zero]
    | add u₁ u₂ ih₁ ih₂ =>
      rw [LinearMap.map_add, LinearMap.map_add, LinearEquiv.map_add,
        LinearEquiv.map_add, LinearMap.map_add, ih₁, ih₂]
    | of j α =>
      rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof, torusDolbeaultHodgeDecomposition_lof,
        pureClassesCastEquiv_val]
      simp only [fwd, torusTotalDolbeaultToTotalAltFwd, torusTotalDolbeaultLof,
        DirectSum.toModule_lof, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
      exact lof_deRham_cast L (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))
        (torusDolbeaultDeRhamEquiv L j.val (k - j.val) α).val
  exact LinearEquiv.ofLinearMap fwd bwd hright hleft

private def totalAltToFinsetEquiv :
    (⨁ k : ℕ, Alt k E) ≃ₗ[ℂ] (Finset (Fin (Module.finrank ℝ E)) → ℂ) := by
  let n := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let fwd : (⨁ k : ℕ, Alt k E) →ₗ[ℂ] (Finset (Fin n) → ℂ) :=
    DirectSum.toModule ℂ ℕ (Finset (Fin n) → ℂ) fun k =>
      { toFun := fun a s =>
          if hs : s.card = k then
            TorusLefschetzCoefficients.coeffEquiv b a ⟨s, hs⟩
          else 0
        map_add' := fun a₁ a₂ => by
          funext s; by_cases hs : s.card = k <;> simp [hs, map_add]
        map_smul' := fun c a => by
          funext s; by_cases hs : s.card = k <;> simp [hs, map_smul] }
  let bwd : (Finset (Fin n) → ℂ) →ₗ[ℂ] (⨁ k : ℕ, Alt k E) :=
    { toFun := fun f =>
        ∑ j : Fin (n + 1),
          DirectSum.lof ℂ ℕ (fun k => Alt k E) j.val
            ((TorusLefschetzCoefficients.coeffEquiv b).symm
              (fun s : Set.powersetCard (Fin n) j.val => f s.val))
      map_add' := fun f₁ f₂ => by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [← map_add, ← (TorusLefschetzCoefficients.coeffEquiv b).symm.map_add]; rfl
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [← map_smul, ← (TorusLefschetzCoefficients.coeffEquiv b).symm.map_smul]; rfl }
  have hright : fwd.comp bwd = LinearMap.id := by
    apply LinearMap.ext; intro f; funext s
    have hs_lt : s.card < n + 1 :=
      Nat.lt_succ_of_le ((s.card_le_univ).trans_eq (Fintype.card_fin n))
    let j₀ : Fin (n + 1) := ⟨s.card, hs_lt⟩
    change fwd (∑ j : Fin (n + 1),
        DirectSum.lof ℂ ℕ (fun k => Alt k E) j.val
          ((TorusLefschetzCoefficients.coeffEquiv b).symm
            (fun t : Set.powersetCard (Fin n) j.val => f t.val))) s = f s
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j₀]
    · dsimp only [fwd, j₀]
      rw [DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [↓reduceDIte, LinearEquiv.apply_symm_apply]
    · intro j _ hj
      dsimp only [fwd]
      rw [DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
      have hne : ¬ s.card = j.val := fun h => hj (Fin.ext h.symm)
      simp only [hne, ↓reduceDIte]
    · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
  have hleft : bwd.comp fwd = LinearMap.id := by
    apply DirectSum.linearMap_ext ℂ
    intro k; apply LinearMap.ext; intro a
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply]
    by_cases hk : k < n + 1
    · let j₀ : Fin (n + 1) := ⟨k, hk⟩
      change ∑ j : Fin (n + 1),
          DirectSum.lof ℂ ℕ (fun m => Alt m E) j.val
            ((TorusLefschetzCoefficients.coeffEquiv b).symm
              (fun t : Set.powersetCard (Fin n) j.val => fwd (DirectSum.lof ℂ ℕ _ k a) t.val)) =
        DirectSum.lof ℂ ℕ _ k a
      rw [Finset.sum_eq_single j₀]
      · have hfun :
            (fun t : Set.powersetCard (Fin n) k => fwd (DirectSum.lof ℂ ℕ _ k a) t.val) =
              TorusLefschetzCoefficients.coeffEquiv b a := by
          funext t
          dsimp only [fwd]
          rw [DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
          have ht : t.val.card = k := t.property
          simp only [ht, ↓reduceDIte]
          rfl
        dsimp only [j₀]
        rw [hfun, LinearEquiv.symm_apply_apply]
      · intro j _ hj
        have hzero :
            (fun t : Set.powersetCard (Fin n) j.val =>
              fwd (DirectSum.lof ℂ ℕ _ k a) t.val) = 0 := by
          funext t
          dsimp only [fwd]
          rw [DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
          have htj : t.val.card = j.val := t.property
          have hne : ¬ t.val.card = k := fun h => hj (Fin.ext (htj.symm.trans h))
          simp only [hne, ↓reduceDIte]
          rfl
        rw [hzero, LinearEquiv.map_zero, LinearMap.map_zero]
      · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
    · have hzero_sum :
          ∑ j : Fin (n + 1),
            DirectSum.lof ℂ ℕ (fun m => Alt m E) j.val
              ((TorusLefschetzCoefficients.coeffEquiv b).symm
                (fun t : Set.powersetCard (Fin n) j.val =>
                  fwd (DirectSum.lof ℂ ℕ _ k a) t.val)) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        have hzero :
            (fun t : Set.powersetCard (Fin n) j.val =>
              fwd (DirectSum.lof ℂ ℕ _ k a) t.val) = 0 := by
          funext t
          dsimp only [fwd]
          rw [DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
          have htk : t.val.card = j.val := t.property
          have hne : ¬ t.val.card = k := fun h => hk (by omega)
          simp only [hne, ↓reduceDIte]
          rfl
        rw [hzero, map_zero, map_zero]
      have ha0 : a = 0 := by
        apply (TorusLefschetzCoefficients.coeffEquiv b).injective
        funext t
        have hcard : t.val.card ≤ n := (t.val.card_le_univ).trans_eq (Fintype.card_fin n)
        have htk : t.val.card = k := t.property
        have : k ≤ n := htk ▸ hcard
        omega
      change ∑ j : Fin (n + 1), _ = _
      rw [hzero_sum, ha0, map_zero]
  exact LinearEquiv.ofLinearMap fwd bwd hright hleft

/-- **Total smooth Dolbeault cohomology of a compact complex torus is finite-dimensional over `ℂ`.** -/
public instance torusTotalDolbeaultFinite : Module.Finite ℂ (TorusTotalDolbeault L) :=
  Module.Finite.equiv ((torusTotalDolbeaultToTotalAlt L).trans (totalAltToFinsetEquiv (E := E))).symm

/-- Exact `ℂ`-dimension of `TorusTotalDolbeault L`:
`dim_ℂ H^{*,*}_{\bar\partial}(E ⧸ L) = 2 ^ (dim_ℝ E) = 2 ^ (2 * dim_ℂ E)`. -/
public theorem finrank_torusTotalDolbeault :
    Module.finrank ℂ (TorusTotalDolbeault L) = 2 ^ (Module.finrank ℝ E) ∧
      Module.finrank ℂ (TorusTotalDolbeault L) = 2 ^ (2 * Module.finrank ℂ E) := by
  have h1 : Module.finrank ℂ (TorusTotalDolbeault L) = 2 ^ (Module.finrank ℝ E) := by
    rw [((torusTotalDolbeaultToTotalAlt L).trans (totalAltToFinsetEquiv (E := E))).finrank_eq,
      Module.finrank_pi, Fintype.card_finset, Fintype.card_fin]
  have hreal : Module.finrank ℝ E = 2 * Module.finrank ℂ E := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
  exact ⟨h1, h1.trans (congrArg (2 ^ ·) hreal)⟩

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsZLattice ℝ L] in
private def wedgeFinTuple {I : Type*} [LinearOrder I] [Fintype I]
    (b : Module.Basis I ℝ E) : {m : ℕ} → (Fin m → I) → Alt m E
  | 0, _ => unitAlt0
  | _ + 1, g => leftWedge (coordinate b (g 0)) (wedgeFinTuple b (g ∘ Fin.succ))

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsZLattice ℝ L] in
private theorem wedgeFinTuple_eval_strictMono {I : Type*} [LinearOrder I] [Fintype I]
    (b : Module.Basis I ℝ E) :
    ∀ {m : ℕ} (g f : Fin m → I), StrictMono g → StrictMono f →
      wedgeFinTuple b g (b ∘ f) = if g = f then 1 else 0
  | 0, g, f, _, _ => by
    have hgf : g = f := funext fun i => Fin.elim0 i
    simp only [hgf, ↓reduceIte]
    rfl
  | m + 1, g, f, hg, hf => by
    by_cases hgf : g = f
    · subst hgf
      simp only [↓reduceIte]
      change leftWedge (coordinate b (g 0)) (wedgeFinTuple b (g ∘ Fin.succ)) (b ∘ g) = 1
      rw [TorusLefschetzPairSign.leftWedge_basis_at b (g 0) _ g hg.injective 0 rfl,
        Fin.val_zero, pow_zero, one_smul]
      have hrem : Fin.removeNth 0 g = g ∘ Fin.succ := rfl
      rw [hrem, wedgeFinTuple_eval_strictMono b (g ∘ Fin.succ) (g ∘ Fin.succ)
        (hg.comp (Fin.strictMono_succ)) (hg.comp (Fin.strictMono_succ))]
      simp only [↓reduceIte]
    · simp only [hgf, ↓reduceIte]
      change leftWedge (coordinate b (g 0)) (wedgeFinTuple b (g ∘ Fin.succ)) (b ∘ f) = 0
      by_cases hmem : g 0 ∈ Set.range f
      · obtain ⟨t, ht⟩ := hmem
        rw [TorusLefschetzPairSign.leftWedge_basis_at b (g 0) _ f hf.injective t ht]
        have hrem : t.removeNth f = f ∘ t.succAbove := rfl
        rw [hrem, wedgeFinTuple_eval_strictMono b (g ∘ Fin.succ) (f ∘ t.succAbove)
          (hg.comp Fin.strictMono_succ) (hf.comp (Fin.succAboveOrderEmb t).strictMono)]
        have hne : g ∘ Fin.succ ≠ f ∘ t.succAbove := by
          intro heq
          by_cases ht0 : t = 0
          · subst ht0
            apply hgf
            funext i
            refine Fin.cases ht.symm (fun j => congrFun heq j) i
          · cases m with
            | zero => exact ht0 (Fin.eq_zero t)
            | succ m' =>
              have h0_lt_t : (0 : Fin (m' + 2)) < t :=
                Fin.pos_iff_ne_zero.2 ht0
              have hsa : t.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt t 0 h0_lt_t
              have hval := congrFun heq 0
              dsimp only [Function.comp_apply] at hval
              rw [hsa] at hval
              have hlt₁ : f 0 < g 0 := ht ▸ hf h0_lt_t
              have hlt₂ : g 0 < g 1 := hg Fin.zero_lt_one
              exact lt_irrefl (f 0) ((hlt₁.trans hlt₂).trans_eq hval)
        simp only [hne, ↓reduceIte, smul_zero]
      · exact TorusLefschetzPairSign.leftWedge_basis_missing b (g 0) _ f hmem

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsZLattice ℝ L] in
private theorem wedgeFinTuple_eq_complexBasisCovector {I : Type*} [LinearOrder I] [Fintype I]
    (b : Module.Basis I ℝ E) {k : ℕ} (s : Set.powersetCard I k) :
    wedgeFinTuple b (s.val.orderEmbOfFin s.property) =
      TorusLefschetzCoefficients.complexBasisCovector b s := by
  let hs_c : s.val.card = k := s.property
  apply TorusLefschetzCoefficients.coeffLinear_injective b
  funext t
  let ht_c : t.val.card = k := t.property
  rw [TorusLefschetzCoefficients.coeffLinear_apply, TorusLefschetzCoefficients.tuple,
    TorusLefschetzCoefficients.coeff_complexBasisCovector,
    wedgeFinTuple_eval_strictMono b _ _
      (s.val.orderEmbOfFin hs_c).strictMono (t.val.orderEmbOfFin ht_c).strictMono]
  by_cases hst : s = t
  · subst hst; simp
  · have hne : ⇑(s.val.orderEmbOfFin hs_c) ≠ ⇑(t.val.orderEmbOfFin ht_c) := by
      intro h
      apply hst; apply Subtype.ext
      ext x
      constructor
      · intro hx
        have hmem : x ∈ Set.range (s.val.orderEmbOfFin hs_c) := by
          rw [Finset.range_orderEmbOfFin s.val hs_c]
          exact hx
        rw [h, Finset.range_orderEmbOfFin t.val ht_c] at hmem
        exact hmem
      · intro hx
        have hmem : x ∈ Set.range (t.val.orderEmbOfFin ht_c) := by
          rw [Finset.range_orderEmbOfFin t.val ht_c]
          exact hx
        rw [← h, Finset.range_orderEmbOfFin s.val hs_c] at hmem
        exact hmem
    simp [hst, hne]

private def totalAltLeftWedge (l : E →L[ℝ] ℂ) : Module.End ℂ (⨁ k : ℕ, Alt k E) :=
  DirectSum.toModule ℂ ℕ (⨁ k : ℕ, Alt k E) fun k =>
    (DirectSum.lof ℂ ℕ (fun m => Alt m E) (k + 1)).comp
      ({ toFun := leftWedge l
         map_add' := fun a₁ a₂ => by
           ext v
           simp only [ContinuousAlternatingMap.add_apply, leftWedge_apply, mul_add, zsmul_add,
             Finset.sum_add_distrib]
         map_smul' := fun c a => by
           ext v
           simp only [ContinuousAlternatingMap.smul_apply, leftWedge_apply, RingHom.id_apply,
             smul_eq_mul, zsmul_eq_mul, Finset.mul_sum]
           apply Finset.sum_congr rfl
           intro i _
           ring } : Alt k E →ₗ[ℂ] Alt (k + 1) E)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private theorem wedgeOneForm_constant {k : ℕ} (l : E →L[ℝ] ℂ) (a : Alt k E) :
    wedgeOneForm L l (TorusSmoothForm.constant L k a) =
      TorusSmoothForm.constant L (k + 1) (leftWedge l a) := by
  apply TorusSmoothForm.ext_of_lift; funext x
  rw [congrFun (lift_wedgeOneForm L l (TorusSmoothForm.constant L k a)) x,
    TorusSmoothForm.lift_constant, TorusSmoothForm.lift_constant]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private theorem castForm_constant {k₁ k₂ : ℕ} (h : k₁ = k₂) (b : Alt k₁ E) :
    TorusSmoothForm.castForm L h (TorusSmoothForm.constant L k₁ b) =
      TorusSmoothForm.constant L k₂ (h ▸ b) := by
  subst h
  exact castForm_rfl L _

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private theorem lof_alt_cast {k₁ k₂ : ℕ} (h : k₁ = k₂) (b : Alt k₁ E) :
    DirectSum.lof ℂ ℕ (fun k => Alt k E) k₂ (h ▸ b) =
      DirectSum.lof ℂ ℕ (fun k => Alt k E) k₁ b := by
  subst h
  rfl

private theorem totalDolbeaultToTotalAlt_oneWedge (m : TorusInvOneForms E)
    (y : TorusTotalDolbeault L) :
    torusTotalDolbeaultToTotalAlt L (torusTotalOneWedge L m y) =
      totalAltLeftWedge (oneCovectorToCLM m.1.val + oneCovectorToCLM m.2.val)
        (torusTotalDolbeaultToTotalAlt L y) := by
  induction y using DirectSum.induction_on with
  | zero => rw [LinearMap.map_zero, LinearEquiv.map_zero, LinearMap.map_zero]
  | add y₁ y₂ ih₁ ih₂ =>
    rw [LinearMap.map_add, LinearEquiv.map_add, LinearEquiv.map_add, LinearMap.map_add, ih₁, ih₂]
  | of pq α =>
    rcases pq with ⟨p, q⟩
    obtain ⟨a, rfl⟩ : ∃ a : torusPureCovectors (E := E) p q, torusDolbeaultClass L p q a = α :=
      ⟨(torusDolbeaultEquiv L p q).symm α, by
        rw [← torusDolbeaultEquiv_apply]
        exact (torusDolbeaultEquiv L p q).apply_symm_apply α⟩
    change torusTotalDolbeaultToTotalAlt L
        (torusTotalHoloWedge L m.1 (torusTotalDolbeaultLof L p q (torusDolbeaultClass L p q a)) +
          torusTotalAntiWedge L m.2 (torusTotalDolbeaultLof L p q (torusDolbeaultClass L p q a))) =
      totalAltLeftWedge (oneCovectorToCLM m.1.val + oneCovectorToCLM m.2.val)
        (torusTotalDolbeaultToTotalAlt L
          (torusTotalDolbeaultLof L p q (torusDolbeaultClass L p q a)))
    rw [LinearEquiv.map_add, torusTotalHoloWedge_lof, torusTotalAntiWedge_lof]
    have hy_alt :
        torusTotalDolbeaultToTotalAlt L
          (torusTotalDolbeaultLof L p q (torusDolbeaultClass L p q a)) =
        DirectSum.lof ℂ ℕ (fun k => Alt k E) (p + q) a.val := by
      change torusTotalDolbeaultToTotalAltFwd L
        (torusTotalDolbeaultLof L p q (torusDolbeaultClass L p q a)) = _
      unfold torusTotalDolbeaultToTotalAltFwd torusTotalDolbeaultLof
      simp only [DirectSum.toModule_lof, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearEquiv.coe_coe]
      rw [torusDolbeaultDeRhamEquiv_class]
      exact congrArg _ ((torusDeRhamEquiv L (p + q)).symm_apply_apply a.val)
    have hanti_alt :
        torusTotalDolbeaultToTotalAlt L
          (torusTotalDolbeaultLof L p (q + 1)
            (torusDolbeaultAntiWedge L p q m.2 (torusDolbeaultClass L p q a))) =
        DirectSum.lof ℂ ℕ (fun k => Alt k E) ((p + q) + 1)
          (leftWedge (oneCovectorToCLM m.2.val) a.val) := by
      have hbAnti_mem :
          leftWedge (oneCovectorToCLM m.2.val) a.val ∈ torusPureCovectors p (q + 1) := by
        have hmem := (torusDolbeaultClosedAntiWedge L p q m.2
          ⟨TorusSmoothForm.constant L (p + q) a.val,
            constant_pureCovector_mem_dolbeaultClosed L p q a⟩).2
        rw [torusDolbeaultClosedAntiWedge_val, wedgeOneForm_constant] at hmem
        have hp := (mem_torusPureForms_iff L p _).1
          (((mem_torusDolbeaultClosed_iff L p (q + 1) _).1 hmem).1) 0
        have hl :
            (TorusSmoothForm.constant L (p + (q + 1))
              (leftWedge (oneCovectorToCLM m.2.val) a.val)).lift 0 =
              leftWedge (oneCovectorToCLM m.2.val) a.val :=
          congrFun (TorusSmoothForm.lift_constant (k := p + (q + 1)) L
            (leftWedge (oneCovectorToCLM m.2.val) a.val)) 0
        change K ((TorusSmoothForm.constant L (p + (q + 1))
              (leftWedge (oneCovectorToCLM m.2.val) a.val)).lift 0) =
            weight (p + (q + 1)) p •
              (TorusSmoothForm.constant L (p + (q + 1))
                (leftWedge (oneCovectorToCLM m.2.val) a.val)).lift 0 at hp
        rw [hl] at hp
        exact (mem_torusPureCovectors_iff p (q + 1) _).2 hp
      have hclass :
          torusDolbeaultAntiWedge L p q m.2 (torusDolbeaultClass L p q a) =
            torusDolbeaultClass L p (q + 1)
              ⟨leftWedge (oneCovectorToCLM m.2.val) a.val, hbAnti_mem⟩ := by
        rw [torusDolbeaultClass_eq_mkQ_constant L p q a
            (constant_pureCovector_mem_dolbeaultClosed L p q a),
          torusDolbeaultAntiWedge_mkQ,
          torusDolbeaultClass_eq_mkQ_constant L p (q + 1)
            ⟨leftWedge (oneCovectorToCLM m.2.val) a.val, hbAnti_mem⟩
            (constant_pureCovector_mem_dolbeaultClosed L p (q + 1)
              ⟨leftWedge (oneCovectorToCLM m.2.val) a.val, hbAnti_mem⟩)]
        congr 1; apply Subtype.ext
        change (torusDolbeaultClosedAntiWedge L p q m.2
            ⟨TorusSmoothForm.constant L (p + q) a.val,
              constant_pureCovector_mem_dolbeaultClosed L p q a⟩).val =
          TorusSmoothForm.constant L (p + (q + 1)) (leftWedge (oneCovectorToCLM m.2.val) a.val)
        rw [torusDolbeaultClosedAntiWedge_val, wedgeOneForm_constant]
        rfl
      rw [hclass]
      change torusTotalDolbeaultToTotalAltFwd L
        (torusTotalDolbeaultLof L p (q + 1) (torusDolbeaultClass L p (q + 1) _)) = _
      unfold torusTotalDolbeaultToTotalAltFwd torusTotalDolbeaultLof
      simp only [DirectSum.toModule_lof, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearEquiv.coe_coe]
      rw [torusDolbeaultDeRhamEquiv_class, (torusDeRhamEquiv L (p + (q + 1))).symm_apply_apply]
      rfl
    have hholo_alt :
        torusTotalDolbeaultToTotalAlt L
          (torusTotalDolbeaultLof L (p + 1) q
            (torusDolbeaultHoloWedge L p q m.1 (torusDolbeaultClass L p q a))) =
        DirectSum.lof ℂ ℕ (fun k => Alt k E) ((p + q) + 1)
          (leftWedge (oneCovectorToCLM m.1.val) a.val) := by
      let bCov : Alt ((p + q) + 1) E := leftWedge (oneCovectorToCLM m.1.val) a.val
      let e_deg : (p + 1) + q = (p + q) + 1 := Nat.add_right_comm p 1 q
      let bCast : Alt ((p + 1) + q) E := e_deg.symm ▸ bCov
      have hcast_const :
          TorusSmoothForm.castForm L e_deg.symm (TorusSmoothForm.constant L ((p + q) + 1) bCov) =
            TorusSmoothForm.constant L ((p + 1) + q) bCast :=
        castForm_constant L e_deg.symm bCov
      have hbCast_mem : bCast ∈ torusPureCovectors (p + 1) q := by
        have hmem := (torusDolbeaultClosedHoloWedge L p q m.1
          ⟨TorusSmoothForm.constant L (p + q) a.val,
            constant_pureCovector_mem_dolbeaultClosed L p q a⟩).2
        rw [torusDolbeaultClosedHoloWedge_val, wedgeOneForm_constant, hcast_const] at hmem
        have hp := (mem_torusPureForms_iff L (p + 1) _).1
          (((mem_torusDolbeaultClosed_iff L (p + 1) q _).1 hmem).1) 0
        rw [TorusSmoothForm.lift_constant] at hp
        exact (mem_torusPureCovectors_iff (p + 1) q _).2 hp
      have hclass :
          torusDolbeaultHoloWedge L p q m.1 (torusDolbeaultClass L p q a) =
            torusDolbeaultClass L (p + 1) q ⟨bCast, hbCast_mem⟩ := by
        rw [torusDolbeaultClass_eq_mkQ_constant L p q a
            (constant_pureCovector_mem_dolbeaultClosed L p q a),
          torusDolbeaultHoloWedge_mkQ,
          torusDolbeaultClass_eq_mkQ_constant L (p + 1) q ⟨bCast, hbCast_mem⟩
            (constant_pureCovector_mem_dolbeaultClosed L (p + 1) q ⟨bCast, hbCast_mem⟩)]
        congr 1; apply Subtype.ext
        change (torusDolbeaultClosedHoloWedge L p q m.1
            ⟨TorusSmoothForm.constant L (p + q) a.val,
              constant_pureCovector_mem_dolbeaultClosed L p q a⟩).val =
          TorusSmoothForm.constant L ((p + 1) + q) bCast
        rw [torusDolbeaultClosedHoloWedge_val, wedgeOneForm_constant, hcast_const]
      rw [hclass]
      change torusTotalDolbeaultToTotalAltFwd L
        (torusTotalDolbeaultLof L (p + 1) q (torusDolbeaultClass L (p + 1) q _)) = _
      unfold torusTotalDolbeaultToTotalAltFwd torusTotalDolbeaultLof
      simp only [DirectSum.toModule_lof, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearEquiv.coe_coe]
      rw [torusDolbeaultDeRhamEquiv_class, (torusDeRhamEquiv L ((p + 1) + q)).symm_apply_apply]
      exact lof_alt_cast e_deg.symm bCov
    rw [hy_alt, hholo_alt, hanti_alt, ← map_add]
    unfold totalAltLeftWedge
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    congr 1
    ext v
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp only [ContinuousAlternatingMap.add_apply, leftWedge_apply, _root_.add_apply,
      add_mul, zsmul_add, Finset.sum_add_distrib]

private def clmToInvOneForms (l : E →L[ℝ] ℂ) : TorusInvOneForms E :=
  ⟨⟨clmToAlt1 (DerivativeTypes.plusPart l), clmToAlt1_mem_holo _ fun w => by
      have h := DerivativeTypes.plusPart_complex_smul l Complex.I w
      simpa [smul_eq_mul] using h⟩,
   ⟨clmToAlt1 (DerivativeTypes.minusPart l), clmToAlt1_mem_anti _ fun w => by
      have h := DerivativeTypes.minusPart_complex_smul l Complex.I w
      simpa [Complex.conj_I, smul_eq_mul] using h⟩⟩

private theorem torusExteriorToDolbeault_surjective :
    Function.Surjective (torusExteriorToDolbeault L) := by
  suffices hsurj :
      Function.Surjective
        ((torusTotalDolbeaultToTotalAlt L).toLinearMap.comp (torusExteriorToDolbeault L)) by
    intro y
    obtain ⟨x, hx⟩ := hsurj (torusTotalDolbeaultToTotalAlt L y)
    exact ⟨x, (torusTotalDolbeaultToTotalAlt L).injective hx⟩
  let R := LinearMap.range
    ((torusTotalDolbeaultToTotalAlt L).toLinearMap.comp (torusExteriorToDolbeault L))
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro z hz
  clear hz
  change z ∈ R
  induction z using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem R
  | add z₁ z₂ h₁ h₂ => exact add_mem h₁ h₂
  | of k a =>
    let b := Module.finBasis ℝ E
    have htuple : ∀ {m : ℕ} (g : Fin m → Fin (Module.finrank ℝ E)),
        DirectSum.lof ℂ ℕ (fun r => Alt r E) m (wedgeFinTuple b g) ∈ R := by
      intro m
      induction m with
      | zero =>
        intro g
        refine ⟨1, ?_⟩
        change torusTotalDolbeaultToTotalAlt L (torusExteriorToDolbeault L 1) = _
        have h1 : torusExteriorToDolbeault L 1 = torusTotalUnit L := by
          change torusInvExteriorAction L 1 (torusTotalUnit L) = torusTotalUnit L
          simp
        rw [h1]
        change torusTotalDolbeaultToTotalAltFwd L (torusTotalUnit L) = _
        unfold torusTotalUnit torusTotalDolbeaultToTotalAltFwd torusTotalDolbeaultLof
        simp only [DirectSum.toModule_lof, LinearMap.comp_apply,
          Submodule.coe_subtype, LinearEquiv.coe_coe]
        rw [torusDolbeaultDeRhamEquiv_class, (torusDeRhamEquiv L 0).symm_apply_apply]
        rfl
      | succ m ih =>
        intro g
        obtain ⟨x, hx⟩ := ih (g ∘ Fin.succ)
        let l := coordinate b (g 0)
        refine ⟨ExteriorAlgebra.ι ℂ (clmToInvOneForms l) * x, ?_⟩
        have hmul :
            torusExteriorToDolbeault L (ExteriorAlgebra.ι ℂ (clmToInvOneForms l) * x) =
              torusTotalOneWedge L (clmToInvOneForms l) (torusExteriorToDolbeault L x) := by
          change torusInvExteriorAction L (ExteriorAlgebra.ι ℂ (clmToInvOneForms l) * x)
            (torusTotalUnit L) = _
          rw [map_mul, Module.End.mul_apply, torusInvExteriorAction_ι]
          rfl
        change torusTotalDolbeaultToTotalAlt L
          (torusExteriorToDolbeault L (ExteriorAlgebra.ι ℂ (clmToInvOneForms l) * x)) = _
        rw [hmul, totalDolbeaultToTotalAlt_oneWedge]
        change totalAltLeftWedge _
          (((torusTotalDolbeaultToTotalAlt L).toLinearMap.comp (torusExteriorToDolbeault L)) x) = _
        rw [hx]
        have hclm :
            oneCovectorToCLM (clmToInvOneForms l).1.val +
              oneCovectorToCLM (clmToInvOneForms l).2.val = l := by
          ext w
          simp only [_root_.add_apply, clmToInvOneForms, oneCovectorToCLM_clmToAlt1]
          exact ContinuousLinearMap.ext_iff.1 (DerivativeTypes.sum_parts l) w
        rw [hclm]
        unfold totalAltLeftWedge
        rw [DirectSum.toModule_lof]
        rfl
    have ha_exp :
        a = ∑ s : Set.powersetCard (Fin (Module.finrank ℝ E)) k,
          (TorusLefschetzCoefficients.coeffLinear b a s) •
            TorusLefschetzCoefficients.complexBasisCovector b s := by
      apply TorusLefschetzCoefficients.coeffLinear_injective b
      funext t
      let proj : Alt k E →ₗ[ℂ] ℂ :=
        (LinearMap.proj t).comp (TorusLefschetzCoefficients.coeffLinear b)
      change TorusLefschetzCoefficients.coeffLinear b a t = proj (∑ s, _)
      rw [map_sum]
      simp only [proj, map_smul, LinearMap.comp_apply, LinearMap.proj_apply,
        TorusLefschetzCoefficients.coeff_complexBasisCovector, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← DirectSum.lof_eq_of ℂ, ha_exp, map_sum]
    refine Submodule.sum_mem R fun s _ => ?_
    rw [LinearMap.map_smul]
    refine Submodule.smul_mem R _ ?_
    rw [← wedgeFinTuple_eq_complexBasisCovector b s]
    exact htuple (s.val.orderEmbOfFin s.property)

public theorem torusExteriorToDolbeault_bijective :
    Function.Bijective (torusExteriorToDolbeault L) := by
  have : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let d := Module.finrank ℂ E
  let B : Module.Basis (Fin d) ℂ E := Module.finBasis ℂ E
  let b_coord : Module.Basis (Fin (d + d)) ℂ ((Fin d → ℂ) × (Fin d → ℂ)) :=
    ((Pi.basisFun ℂ (Fin d)).prod (Pi.basisFun ℂ (Fin d))).reindex finSumFinEquiv
  let b_ext := b_coord.ExteriorAlgebra
  have : FiniteDimensional ℂ (ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) :=
    b_ext.finiteDimensional_of_finite
  have hdim_ext :
      Module.finrank ℂ (ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) = 2 ^ (2 * d) := by
    rw [Module.finrank_eq_card_basis b_ext, Fintype.card_finset, Fintype.card_fin, two_mul]
  have hdim_dol : Module.finrank ℂ (TorusTotalDolbeault L) = 2 ^ (2 * d) :=
    (finrank_torusTotalDolbeault L).2
  have hsurj_coord : Function.Surjective (coordDolbeaultMap L B) :=
    (torusExteriorToDolbeault_surjective L).comp (coordToInvExteriorEquiv B).surjective
  have hinj_iff :
      Function.Injective (coordDolbeaultMap L B) ↔ Function.Surjective (coordDolbeaultMap L B) :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdim_ext.trans hdim_dol.symm)
  have hinj_coord : Function.Injective (coordDolbeaultMap L B) := hinj_iff.2 hsurj_coord
  refine ⟨?_, torusExteriorToDolbeault_surjective L⟩
  intro x₁ x₂ h
  have h' : coordDolbeaultMap L B ((coordToInvExteriorEquiv B).symm x₁) =
      coordDolbeaultMap L B ((coordToInvExteriorEquiv B).symm x₂) := by
    change torusExteriorToDolbeault L
        ((coordToInvExteriorEquiv B) ((coordToInvExteriorEquiv B).symm x₁)) =
      torusExteriorToDolbeault L
        ((coordToInvExteriorEquiv B) ((coordToInvExteriorEquiv B).symm x₂))
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, h]
  exact (coordToInvExteriorEquiv B).symm.injective (hinj_coord h')

/-- **Basis-free harmonic HKR model equivalence**:
under `[IsZLattice ℝ L]`, `torusExteriorToDolbeault L` is a `ℂ`-linear isomorphism between
`ExteriorAlgebra ℂ (TorusInvOneForms E)` and total smooth Dolbeault cohomology
`TorusTotalDolbeault L`. -/
public def torusExteriorToDolbeaultEquiv :
    ExteriorAlgebra ℂ (TorusInvOneForms E) ≃ₗ[ℂ] TorusTotalDolbeault L :=
  LinearEquiv.ofBijective (torusExteriorToDolbeault L) (torusExteriorToDolbeault_bijective L)

@[simp]
public theorem torusExteriorToDolbeaultEquiv_apply
    (x : ExteriorAlgebra ℂ (TorusInvOneForms E)) :
    torusExteriorToDolbeaultEquiv L x = torusExteriorToDolbeault L x := by
  rfl

/-- **Coordinate `ExteriorAlgebra` Dolbeault equivalence**:
for any complex basis `B : Module.Basis (Fin d) ℂ E`, `coordDolbeaultMap L B` is a `ℂ`-linear
isomorphism `ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ)) ≃ₗ[ℂ] TorusTotalDolbeault L`. -/
public def coordDolbeaultEquiv {d : ℕ} (B : Module.Basis (Fin d) ℂ E) :
    ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ)) ≃ₗ[ℂ] TorusTotalDolbeault L :=
  (coordToInvExteriorEquiv B).toLinearEquiv.trans (torusExteriorToDolbeaultEquiv L)

@[simp]
public theorem coordDolbeaultEquiv_apply {d : ℕ} (B : Module.Basis (Fin d) ℂ E)
    (x : ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) :
    coordDolbeaultEquiv L B x = coordDolbeaultMap L B x := by
  rfl

/-- Finite-dimensionality of the image of degree-`k` polyvector contraction into `γ`. -/
public instance torusHochschildContractionRangeFinite (k : ℕ) (γ : TorusTotalDolbeault L) :
    Module.Finite ℂ ↥(LinearMap.range (torusHochschildContraction L k γ)) :=
  FiniteDimensional.finiteDimensional_submodule
    (LinearMap.range (torusHochschildContraction L k γ))

/-- **Basis-free contraction-rank comparison**:
`torusHochschildContractionRank L k` equals the rank of `torusModelHochschildContraction k` on
`ExteriorAlgebra ℂ (TorusInvOneForms E)`. -/
public theorem torusHochschildContractionRank_eq_model (k : ℕ)
    (x : ExteriorAlgebra ℂ (TorusInvOneForms E)) :
    torusHochschildContractionRank L k (torusExteriorToDolbeaultEquiv L x) =
      Module.finrank ℂ ↥(LinearMap.range (torusModelHochschildContraction k x)) := by
  have hcomp :
      torusHochschildContraction L k (torusExteriorToDolbeaultEquiv L x) =
        (torusExteriorToDolbeaultEquiv L).toLinearMap.comp
          (torusModelHochschildContraction k x) := by
    apply LinearMap.ext; intro w
    exact (torusExteriorToDolbeault_intertwines_hochschildAction L w.val x).symm
  unfold torusHochschildContractionRank
  rw [hcomp, LinearMap.range_comp]
  exact ((LinearMap.range (torusModelHochschildContraction k x)).equivMapOfInjective
    (torusExteriorToDolbeaultEquiv L).toLinearMap
    (torusExteriorToDolbeaultEquiv L).injective).symm.finrank_eq

/-- **Coordinate contraction-rank comparison**:
for any complex basis `B : Module.Basis (Fin d) ℂ E` and any coordinate form
`x : ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))`, `torusHochschildContractionRank L k` on
`coordDolbeaultEquiv L B x` equals the `ℂ`-rank of `coordHochschildContraction d k x`. -/
public theorem torusHochschildContractionRank_eq_coord {d : ℕ}
    (B : Module.Basis (Fin d) ℂ E) (k : ℕ)
    (x : ExteriorAlgebra ℂ ((Fin d → ℂ) × (Fin d → ℂ))) :
    torusHochschildContractionRank L k (coordDolbeaultEquiv L B x) =
      Module.finrank ℂ ↥(LinearMap.range (coordHochschildContraction d k x)) := by
  let eGrade := exteriorPowerMapEquiv (coordPairToTorusHochschildEquiv B) k
  have hcomp :
      (torusHochschildContraction L k (coordDolbeaultEquiv L B x)).comp eGrade.toLinearMap =
        (coordDolbeaultEquiv L B).toLinearMap.comp (coordHochschildContraction d k x) := by
    apply LinearMap.ext; intro w
    exact (torusCoordHKR_intertwines L B w.val x).symm
  have hrange :
      LinearMap.range (torusHochschildContraction L k (coordDolbeaultEquiv L B x)) =
        Submodule.map (coordDolbeaultEquiv L B).toLinearMap
          (LinearMap.range (coordHochschildContraction d k x)) := by
    calc
      LinearMap.range (torusHochschildContraction L k (coordDolbeaultEquiv L B x))
        = LinearMap.range
            ((torusHochschildContraction L k (coordDolbeaultEquiv L B x)).comp
              eGrade.toLinearMap) := by
          ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply]
          exact ⟨fun ⟨w, hw⟩ => ⟨eGrade.symm w, by simpa [eGrade] using hw⟩,
            fun ⟨w, hw⟩ => ⟨eGrade w, hw⟩⟩
      _ = Submodule.map (coordDolbeaultEquiv L B).toLinearMap
            (LinearMap.range (coordHochschildContraction d k x)) := by
          rw [hcomp, LinearMap.range_comp]
  unfold torusHochschildContractionRank
  rw [hrange]
  exact ((LinearMap.range (coordHochschildContraction d k x)).equivMapOfInjective
    (coordDolbeaultEquiv L B).toLinearMap
    (coordDolbeaultEquiv L B).injective).symm.finrank_eq

section PolyvectorToHochschildBridge

private def inrInvOneForms :
    ↥(torusPureCovectors (E := E) 0 1) →ₗ[ℂ] TorusInvOneForms E :=
  LinearPair.inr ↥(torusPureCovectors (E := E) 1 0) ↥(torusPureCovectors (E := E) 0 1)

private def sndInvOneForms :
    TorusInvOneForms E →ₗ[ℂ] ↥(torusPureCovectors (E := E) 0 1) :=
  LinearPair.sndLM ↥(torusPureCovectors (E := E) 1 0) ↥(torusPureCovectors (E := E) 0 1)

omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private theorem torusTotalDolbeaultLof_injective (p q : ℕ) :
    Function.Injective (torusTotalDolbeaultLof L p q) := by
  intro x y h
  have hc := congrArg
    (DirectSum.component ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology L pq.1 pq.2) (p, q)) h
  simpa [torusTotalDolbeaultLof] using hc

omit [IsZLattice ℝ L] in
private theorem exteriorToDolbeault_inr_ιMulti :
    ∀ (p : ℕ) (g : Fin p → ↥(torusPureCovectors (E := E) 0 1)),
      ∃ α : TorusDolbeaultCohomology L 0 p,
        torusExteriorToDolbeault L
          (ExteriorAlgebra.map inrInvOneForms (ExteriorAlgebra.ιMulti ℂ p g)) =
          torusTotalDolbeaultLof L 0 p α
  | 0, g => by
    refine ⟨torusDolbeaultClass L 0 0 (unitZeroCovector (E := E)), ?_⟩
    change torusInvExteriorAction L _ (torusTotalUnit L) = _
    simp [ExteriorAlgebra.ιMulti_zero_apply, torusTotalUnit]
  | p + 1, g => by
    obtain ⟨α, hα⟩ := exteriorToDolbeault_inr_ιMulti p (Matrix.vecTail g)
    refine ⟨torusDolbeaultAntiWedge L 0 p (g 0) α, ?_⟩
    rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, ExteriorAlgebra.map_apply_ι]
    change torusInvExteriorAction L
      (ExteriorAlgebra.ι ℂ (inrInvOneForms (g 0)) *
        ExteriorAlgebra.map inrInvOneForms (ExteriorAlgebra.ιMulti ℂ p (Matrix.vecTail g)))
      (torusTotalUnit L) = _
    rw [map_mul, Module.End.mul_apply, torusInvExteriorAction_ι]
    change torusTotalOneWedge L (inrInvOneForms (g 0))
      (torusExteriorToDolbeault L
        (ExteriorAlgebra.map inrInvOneForms (ExteriorAlgebra.ιMulti ℂ p (Matrix.vecTail g)))) = _
    rw [hα]
    change (torusTotalHoloWedge L 0 + torusTotalAntiWedge L (g 0))
      (torusTotalDolbeaultLof L 0 p α) = _
    rw [(torusTotalHoloWedge L).map_zero, zero_add, torusTotalAntiWedge_lof]

omit [IsZLattice ℝ L] in
private theorem exteriorToDolbeault_inr_power (p : ℕ)
    (u : ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1))) :
    ∃ α : TorusDolbeaultCohomology L 0 p,
      torusExteriorToDolbeault L (ExteriorAlgebra.map inrInvOneForms u.val) =
        torusTotalDolbeaultLof L 0 p α := by
  have hspan : u.val ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ p)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree ℂ p]
    exact u.2
  refine Submodule.span_induction
    (p := fun w _ =>
      ∃ α : TorusDolbeaultCohomology L 0 p,
        torusExteriorToDolbeault L (ExteriorAlgebra.map inrInvOneForms w) =
          torusTotalDolbeaultLof L 0 p α)
    (by
      rintro _ ⟨g, rfl⟩
      exact exteriorToDolbeault_inr_ιMulti L p g)
    ⟨0, by rw [_root_.map_zero, LinearMap.map_zero, LinearMap.map_zero]⟩
    (fun w₁ w₂ _ _ ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ =>
      ⟨α₁ + α₂, by rw [_root_.map_add, LinearMap.map_add, h₁, h₂, ← LinearMap.map_add]⟩)
    (fun c w _ ⟨α, h⟩ =>
      ⟨c • α, by rw [_root_.map_smul, LinearMap.map_smul, h, ← LinearMap.map_smul]⟩)
    hspan

private def antiPowerToDolbeaultMap (p : ℕ) :
    ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1)) →ₗ[ℂ] TorusDolbeaultCohomology L 0 p :=
  (DirectSum.component ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology L pq.1 pq.2) (0, p)).comp
    ((torusExteriorToDolbeault L).comp
      ((ExteriorAlgebra.map (inrInvOneForms (E := E))).toLinearMap.comp
        (⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1)).subtype))

omit [IsZLattice ℝ L] in
private theorem lof_antiPowerToDolbeaultMap (p : ℕ)
    (u : ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1))) :
    torusTotalDolbeaultLof L 0 p (antiPowerToDolbeaultMap L p u) =
      torusExteriorToDolbeault L (ExteriorAlgebra.map inrInvOneForms u.val) := by
  obtain ⟨α, hα⟩ := exteriorToDolbeault_inr_power L p u
  dsimp only [antiPowerToDolbeaultMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Submodule.coe_subtype]
  rw [hα]
  simp [torusTotalDolbeaultLof]

private def projZeroSlice :
    TorusTotalDolbeault L →ₗ[ℂ] ⨁ q : ℕ, TorusDolbeaultCohomology L 0 q :=
  DirectSum.toModule ℂ (ℕ × ℕ) (⨁ q : ℕ, TorusDolbeaultCohomology L 0 q) fun pq =>
    match pq with
    | (0, q) => DirectSum.lof ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) q
    | (_ + 1, _) => 0

omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private theorem projZeroSlice_lof_zero (q : ℕ) (α : TorusDolbeaultCohomology L 0 q) :
    projZeroSlice L (torusTotalDolbeaultLof L 0 q α) =
      DirectSum.lof ℂ ℕ (fun r => TorusDolbeaultCohomology L 0 r) q α := by
  unfold projZeroSlice torusTotalDolbeaultLof
  rw [DirectSum.toModule_lof]

omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private theorem projZeroSlice_lof_succ (p q : ℕ) (α : TorusDolbeaultCohomology L (p + 1) q) :
    projZeroSlice L (torusTotalDolbeaultLof L (p + 1) q α) = 0 := by
  unfold projZeroSlice torusTotalDolbeaultLof
  rw [DirectSum.toModule_lof]
  rfl

omit [IsZLattice ℝ L] in
private theorem projZeroSlice_exteriorToDolbeault (x : ExteriorAlgebra ℂ (TorusInvOneForms E)) :
    projZeroSlice L (torusExteriorToDolbeault L x) =
      projZeroSlice L
        (torusExteriorToDolbeault L
          (ExteriorAlgebra.map inrInvOneForms (ExteriorAlgebra.map sndInvOneForms x))) := by
  have hanti_comm : ∀ (ξ : torusPureCovectors (E := E) 0 1) (y : TorusTotalDolbeault L),
      projZeroSlice L (torusTotalAntiWedge L ξ y) =
        DirectSum.toModule ℂ ℕ (⨁ q : ℕ, TorusDolbeaultCohomology L 0 q)
          (fun q => (DirectSum.lof ℂ ℕ (fun r => TorusDolbeaultCohomology L 0 r) (q + 1)).comp
            (torusDolbeaultAntiWedge L 0 q ξ)) (projZeroSlice L y) := by
    intro ξ y
    induction y using DirectSum.induction_on with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero]
    | add y₁ y₂ h₁ h₂ =>
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, h₁, h₂]
    | of pq α =>
      rcases pq with ⟨_ | p, q⟩
      · change projZeroSlice L (torusTotalAntiWedge L ξ (torusTotalDolbeaultLof L 0 q α)) =
          DirectSum.toModule ℂ ℕ _ _ (projZeroSlice L (torusTotalDolbeaultLof L 0 q α))
        rw [torusTotalAntiWedge_lof, projZeroSlice_lof_zero, projZeroSlice_lof_zero,
          DirectSum.toModule_lof, LinearMap.comp_apply]
      · change projZeroSlice L (torusTotalAntiWedge L ξ (torusTotalDolbeaultLof L (p + 1) q α)) =
          DirectSum.toModule ℂ ℕ _ _ (projZeroSlice L (torusTotalDolbeaultLof L (p + 1) q α))
        rw [torusTotalAntiWedge_lof, projZeroSlice_lof_succ, projZeroSlice_lof_succ,
          LinearMap.map_zero]
  have hholo_zero : ∀ (ζ : torusPureCovectors (E := E) 1 0) (y : TorusTotalDolbeault L),
      projZeroSlice L (torusTotalHoloWedge L ζ y) = 0 := by
    intro ζ y
    induction y using DirectSum.induction_on with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
    | add y₁ y₂ h₁ h₂ => rw [LinearMap.map_add, LinearMap.map_add, h₁, h₂, add_zero]
    | of pq α =>
      rcases pq with ⟨p, q⟩
      change projZeroSlice L (torusTotalHoloWedge L ζ (torusTotalDolbeaultLof L p q α)) = 0
      rw [torusTotalHoloWedge_lof, projZeroSlice_lof_succ]
  refine CliffordAlgebra.left_induction _
    (P := fun a =>
      projZeroSlice L (torusExteriorToDolbeault L a) =
        projZeroSlice L
          (torusExteriorToDolbeault L
            (ExteriorAlgebra.map inrInvOneForms (ExteriorAlgebra.map sndInvOneForms a))))
    (fun r => by rw [AlgHom.commutes, AlgHom.commutes])
    (fun a b ha hb => by
      rw [LinearMap.map_add, LinearMap.map_add, _root_.map_add, _root_.map_add,
        LinearMap.map_add, LinearMap.map_add, ha, hb])
    (fun a m iha => ?_) x
  have hmul : ∀ (m' : TorusInvOneForms E) (b : ExteriorAlgebra ℂ (TorusInvOneForms E)),
      torusExteriorToDolbeault L (ExteriorAlgebra.ι ℂ m' * b) =
        torusTotalHoloWedge L m'.1 (torusExteriorToDolbeault L b) +
          torusTotalAntiWedge L m'.2 (torusExteriorToDolbeault L b) := by
    intro m' b
    change torusInvExteriorAction L (ExteriorAlgebra.ι ℂ m' * b) (torusTotalUnit L) = _
    rw [map_mul, Module.End.mul_apply, torusInvExteriorAction_ι]
    rfl
  change projZeroSlice L (torusExteriorToDolbeault L (ExteriorAlgebra.ι ℂ m * a)) =
    projZeroSlice L
      (torusExteriorToDolbeault L
        (ExteriorAlgebra.map inrInvOneForms
          (ExteriorAlgebra.map sndInvOneForms (ExteriorAlgebra.ι ℂ m * a))))
  conv_rhs =>
    rw [_root_.map_mul, ExteriorAlgebra.map_apply_ι, _root_.map_mul, ExteriorAlgebra.map_apply_ι]
  rw [hmul, hmul, LinearMap.map_add, LinearMap.map_add, hholo_zero, hholo_zero,
    zero_add (projZeroSlice L _), zero_add (projZeroSlice L _),
    hanti_comm, hanti_comm, iha]
  rfl

private theorem antiPowerToDolbeaultMap_injective (p : ℕ) :
    Function.Injective (antiPowerToDolbeaultMap L p) := by
  intro u₁ u₂ h
  have hlof :
      torusTotalDolbeaultLof L 0 p (antiPowerToDolbeaultMap L p u₁) =
        torusTotalDolbeaultLof L 0 p (antiPowerToDolbeaultMap L p u₂) :=
    congrArg _ h
  rw [lof_antiPowerToDolbeaultMap, lof_antiPowerToDolbeaultMap] at hlof
  have hinj_ext := (torusExteriorToDolbeaultEquiv L).injective hlof
  have hcomp :
      (ExteriorAlgebra.map (sndInvOneForms (E := E))).comp
        (ExteriorAlgebra.map (inrInvOneForms (E := E))) = AlgHom.id ℂ _ := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext; intro ξ
    simp [sndInvOneForms, inrInvOneForms]
  apply Subtype.ext
  calc
    u₁.val = ((ExteriorAlgebra.map sndInvOneForms).comp
        (ExteriorAlgebra.map inrInvOneForms)) u₁.val :=
      (AlgHom.congr_fun hcomp u₁.val).symm
    _ = ExteriorAlgebra.map sndInvOneForms (ExteriorAlgebra.map inrInvOneForms u₁.val) := rfl
    _ = ExteriorAlgebra.map sndInvOneForms (ExteriorAlgebra.map inrInvOneForms u₂.val) := by
      rw [hinj_ext]
    _ = ((ExteriorAlgebra.map sndInvOneForms).comp
        (ExteriorAlgebra.map inrInvOneForms)) u₂.val := rfl
    _ = u₂.val := AlgHom.congr_fun hcomp u₂.val

omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private theorem one_mem_antiPowerZero :
    (1 : ExteriorAlgebra ℂ ↥(torusPureCovectors (E := E) 0 1)) ∈
      ⋀[ℂ]^0 ↥(torusPureCovectors (E := E) 0 1) := by
  have h := ExteriorAlgebra.ιMulti_range ℂ
    (M := ↥(torusPureCovectors (E := E) 0 1)) 0 (Set.mem_range_self Fin.elim0)
  rwa [ExteriorAlgebra.ιMulti_zero_apply] at h

omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private theorem ι_mul_mem_antiPowerSucc (p : ℕ)
    (ξ : ↥(torusPureCovectors (E := E) 0 1))
    (u : ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1))) :
    ExteriorAlgebra.ι ℂ ξ * u.val ∈ ⋀[ℂ]^(p + 1) ↥(torusPureCovectors (E := E) 0 1) := by
  change _ ∈ (LinearMap.range
    (ExteriorAlgebra.ι ℂ : ↥(torusPureCovectors (E := E) 0 1) →ₗ[ℂ] _)) ^ (p + 1)
  rw [pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ ξ) u.2

omit [IsZLattice ℝ L] in
private theorem antiPowerToDolbeaultMap_ι_mul (p : ℕ)
    (ξ : ↥(torusPureCovectors (E := E) 0 1))
    (u : ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1))) :
    antiPowerToDolbeaultMap L (p + 1)
        ⟨ExteriorAlgebra.ι ℂ ξ * u.val, ι_mul_mem_antiPowerSucc p ξ u⟩ =
      torusDolbeaultAntiWedge L 0 p ξ (antiPowerToDolbeaultMap L p u) := by
  apply torusTotalDolbeaultLof_injective L 0 (p + 1)
  rw [lof_antiPowerToDolbeaultMap]
  dsimp only
  rw [map_mul, ExteriorAlgebra.map_apply_ι]
  change torusInvExteriorAction L
    (ExteriorAlgebra.ι ℂ (inrInvOneForms ξ) * ExteriorAlgebra.map inrInvOneForms u.val)
    (torusTotalUnit L) = _
  rw [map_mul, Module.End.mul_apply, torusInvExteriorAction_ι]
  change (torusTotalHoloWedge L 0 + torusTotalAntiWedge L ξ)
    (torusExteriorToDolbeault L (ExteriorAlgebra.map inrInvOneForms u.val)) = _
  rw [(torusTotalHoloWedge L).map_zero, zero_add,
    ← lof_antiPowerToDolbeaultMap L p u, torusTotalAntiWedge_lof]

omit [IsZLattice ℝ L] in
private theorem projZeroSlice_antiWedge_component_zero
    (ξ : ↥(torusPureCovectors (E := E) 0 1)) (y : TorusTotalDolbeault L) :
    DirectSum.component ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) 0
        (projZeroSlice L (torusTotalAntiWedge L ξ y)) = 0 := by
  have hmap :
      (DirectSum.component ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) 0).comp
        ((projZeroSlice L).comp (torusTotalAntiWedge L ξ)) = 0 := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨_ | r, q⟩ <;> (apply LinearMap.ext; intro α)
    · change (projZeroSlice L
          (torusTotalAntiWedge L ξ (torusTotalDolbeaultLof L 0 q α))) 0 = 0
      rw [torusTotalAntiWedge_lof, projZeroSlice_lof_zero, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero q).symm]
    · change (projZeroSlice L
          (torusTotalAntiWedge L ξ (torusTotalDolbeaultLof L (r + 1) q α))) 0 = 0
      rw [torusTotalAntiWedge_lof, projZeroSlice_lof_succ, DFinsupp.zero_apply]
  exact LinearMap.congr_fun hmap y

omit [IsZLattice ℝ L] in
private theorem projZeroSlice_antiWedge_component_succ (p : ℕ)
    (ξ : ↥(torusPureCovectors (E := E) 0 1)) (y : TorusTotalDolbeault L) :
    DirectSum.component ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) (p + 1)
        (projZeroSlice L (torusTotalAntiWedge L ξ y)) =
      torusDolbeaultAntiWedge L 0 p ξ
        (DirectSum.component ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) p
          (projZeroSlice L y)) := by
  have hmap :
      (DirectSum.component ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) (p + 1)).comp
        ((projZeroSlice L).comp (torusTotalAntiWedge L ξ)) =
      (torusDolbeaultAntiWedge L 0 p ξ).comp
        ((DirectSum.component ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) p).comp
          (projZeroSlice L)) := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨_ | r, q⟩ <;> (apply LinearMap.ext; intro α)
    · change (projZeroSlice L
          (torusTotalAntiWedge L ξ (torusTotalDolbeaultLof L 0 q α))) (p + 1) =
        torusDolbeaultAntiWedge L 0 p ξ
          ((projZeroSlice L (torusTotalDolbeaultLof L 0 q α)) p)
      rw [torusTotalAntiWedge_lof, projZeroSlice_lof_zero, projZeroSlice_lof_zero,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      by_cases hqp : q = p
      · subst hqp
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · have hsucc : q + 1 ≠ p + 1 := fun h => hqp (Nat.succ.inj h)
        rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hsucc),
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hqp), LinearMap.map_zero]
    · change (projZeroSlice L
          (torusTotalAntiWedge L ξ (torusTotalDolbeaultLof L (r + 1) q α))) (p + 1) =
        torusDolbeaultAntiWedge L 0 p ξ
          ((projZeroSlice L (torusTotalDolbeaultLof L (r + 1) q α)) p)
      rw [torusTotalAntiWedge_lof, projZeroSlice_lof_succ, projZeroSlice_lof_succ,
        DFinsupp.zero_apply, DFinsupp.zero_apply, LinearMap.map_zero]
  exact LinearMap.congr_fun hmap y

omit [IsZLattice ℝ L] in
private def projZeroSliceInrComp (p : ℕ) :
    ExteriorAlgebra ℂ ↥(torusPureCovectors (E := E) 0 1) →ₗ[ℂ]
      TorusDolbeaultCohomology L 0 p :=
  (DirectSum.component ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) p).comp
    ((projZeroSlice L).comp
      ((torusExteriorToDolbeault L).comp
        (ExteriorAlgebra.map (inrInvOneForms (E := E))).toLinearMap))

omit [IsZLattice ℝ L] in
private theorem one_mem_comap_antiPowerToDolbeaultMap (p : ℕ) :
    (1 : ExteriorAlgebra ℂ ↥(torusPureCovectors (E := E) 0 1)) ∈
      (LinearMap.range (antiPowerToDolbeaultMap L p)).comap (projZeroSliceInrComp L p) := by
  have h1 :
      torusExteriorToDolbeault L (ExteriorAlgebra.map (inrInvOneForms (E := E)) 1) =
        torusTotalDolbeaultLof L 0 0
          (antiPowerToDolbeaultMap L 0 ⟨1, one_mem_antiPowerZero⟩) :=
    (lof_antiPowerToDolbeaultMap L 0 ⟨1, one_mem_antiPowerZero⟩).symm
  cases p with
  | zero =>
    refine ⟨⟨1, one_mem_antiPowerZero⟩, ?_⟩
    dsimp only [projZeroSliceInrComp, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [h1, projZeroSlice_lof_zero]
    change antiPowerToDolbeaultMap L 0 ⟨1, one_mem_antiPowerZero⟩ =
      ((DirectSum.lof ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) 0
        (antiPowerToDolbeaultMap L 0 ⟨1, one_mem_antiPowerZero⟩)) 0)
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  | succ p =>
    refine ⟨0, ?_⟩
    dsimp only [projZeroSliceInrComp, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [h1, projZeroSlice_lof_zero, LinearMap.map_zero]
    change (0 : TorusDolbeaultCohomology L 0 (p + 1)) =
      ((DirectSum.lof ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) 0
        (antiPowerToDolbeaultMap L 0 ⟨1, one_mem_antiPowerZero⟩)) (p + 1))
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero p)]

omit [IsZLattice ℝ L] in
private theorem ι_mul_mem_comap_antiPowerToDolbeaultMap
    (a : ExteriorAlgebra ℂ ↥(torusPureCovectors (E := E) 0 1))
    (ξ : ↥(torusPureCovectors (E := E) 0 1))
    (ha : ∀ q : ℕ,
      a ∈ (LinearMap.range (antiPowerToDolbeaultMap L q)).comap (projZeroSliceInrComp L q))
    (p : ℕ) :
    ExteriorAlgebra.ι ℂ ξ * a ∈
      (LinearMap.range (antiPowerToDolbeaultMap L p)).comap (projZeroSliceInrComp L p) := by
  have hmul :
      torusExteriorToDolbeault L
          (ExteriorAlgebra.map inrInvOneForms (ExteriorAlgebra.ι ℂ ξ * a)) =
        torusTotalAntiWedge L ξ
          (torusExteriorToDolbeault L (ExteriorAlgebra.map inrInvOneForms a)) := by
    rw [_root_.map_mul, ExteriorAlgebra.map_apply_ι]
    change torusInvExteriorAction L
      (ExteriorAlgebra.ι ℂ (inrInvOneForms ξ) * ExteriorAlgebra.map inrInvOneForms a)
      (torusTotalUnit L) = _
    rw [_root_.map_mul, Module.End.mul_apply, torusInvExteriorAction_ι]
    change (torusTotalHoloWedge L 0 + torusTotalAntiWedge L ξ)
      (torusExteriorToDolbeault L (ExteriorAlgebra.map inrInvOneForms a)) = _
    rw [(torusTotalHoloWedge L).map_zero, zero_add]
  cases p with
  | zero =>
    refine ⟨0, ?_⟩
    dsimp only [projZeroSliceInrComp, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [hmul, projZeroSlice_antiWedge_component_zero, LinearMap.map_zero]
  | succ q =>
    obtain ⟨ua, hua⟩ := ha q
    refine ⟨⟨ExteriorAlgebra.ι ℂ ξ * ua.val, ι_mul_mem_antiPowerSucc q ξ ua⟩, ?_⟩
    dsimp only [projZeroSliceInrComp, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hua ⊢
    rw [hmul, projZeroSlice_antiWedge_component_succ, ← hua, antiPowerToDolbeaultMap_ι_mul]

omit [IsZLattice ℝ L] in
private theorem projZeroSlice_inr_component_exists
    (w : ExteriorAlgebra ℂ ↥(torusPureCovectors (E := E) 0 1)) (p : ℕ) :
    ∃ u : ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1)),
      projZeroSliceInrComp L p w = antiPowerToDolbeaultMap L p u := by
  let S : ℕ → Submodule ℂ (ExteriorAlgebra ℂ ↥(torusPureCovectors (E := E) 0 1)) :=
    fun q => (LinearMap.range (antiPowerToDolbeaultMap L q)).comap (projZeroSliceInrComp L q)
  have hw : ∀ q : ℕ, w ∈ S q := by
    refine CliffordAlgebra.left_induction _
      (P := fun a => ∀ q : ℕ, a ∈ S q)
      (fun r q => by
        have hr :
            (algebraMap ℂ (ExteriorAlgebra ℂ ↥(torusPureCovectors (E := E) 0 1)) r) =
              r • (1 : ExteriorAlgebra ℂ ↥(torusPureCovectors (E := E) 0 1)) := by
          rw [Algebra.smul_def, mul_one]
        rw [hr]
        exact Submodule.smul_mem (S q) r (one_mem_comap_antiPowerToDolbeaultMap L q))
      (fun a b iha ihb q => Submodule.add_mem (S q) (iha q) (ihb q))
      (fun a ξ iha q => ι_mul_mem_comap_antiPowerToDolbeaultMap L a ξ iha q)
      w
  obtain ⟨u, hu⟩ := hw p
  exact ⟨u, hu.symm⟩

private theorem antiPowerToDolbeaultMap_surjective (p : ℕ) :
    Function.Surjective (antiPowerToDolbeaultMap L p) := by
  intro α
  obtain ⟨x, hx⟩ := (torusExteriorToDolbeaultEquiv L).surjective
    (torusTotalDolbeaultLof L 0 p α)
  let w := ExteriorAlgebra.map sndInvOneForms x
  obtain ⟨u, hu⟩ := projZeroSlice_inr_component_exists L w p
  refine ⟨u, ?_⟩
  have hproj := congrArg
    (DirectSum.component ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) p)
    (projZeroSlice_exteriorToDolbeault L x)
  change DirectSum.component ℂ ℕ _ p (projZeroSlice L (torusExteriorToDolbeaultEquiv L x)) =
    projZeroSliceInrComp L p w at hproj
  rw [hx] at hproj
  have hlhs :
      DirectSum.component ℂ ℕ (fun q => TorusDolbeaultCohomology L 0 q) p
        (projZeroSlice L (torusTotalDolbeaultLof L 0 p α)) = α := by
    rw [projZeroSlice_lof_zero]
    change (DirectSum.lof ℂ ℕ (fun r => TorusDolbeaultCohomology L 0 r) p α) p = α
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  rw [hlhs] at hproj
  exact hu.symm.trans hproj.symm

/-- Canonical `ℂ`-linear equivalence `⋀^p_ℂ A^{0, 1}_{\mathrm{inv}} ≃ₗ[ℂ] H^{0, p}_{\bar\partial}(E ⧸ L)`. -/
public def antiPowerToDolbeaultEquiv (p : ℕ) :
    ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1)) ≃ₗ[ℂ] TorusDolbeaultCohomology L 0 p :=
  LinearEquiv.ofBijective (antiPowerToDolbeaultMap L p)
    ⟨antiPowerToDolbeaultMap_injective L p, antiPowerToDolbeaultMap_surjective L p⟩

private theorem antiPowerToDolbeaultEquiv_apply (p : ℕ)
    (u : ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1))) :
    antiPowerToDolbeaultEquiv L p u = antiPowerToDolbeaultMap L p u :=
  rfl

omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private theorem dolbeaultCastEquiv_trans {p₁ p₂ p₃ q₁ q₂ q₃ : ℕ}
    (hp₁ : p₁ = p₂) (hp₂ : p₂ = p₃) (hq₁ : q₁ = q₂) (hq₂ : q₂ = q₃)
    (α : TorusDolbeaultCohomology L p₁ q₁) :
    torusDolbeaultCastEquiv L hp₂ hq₂ (torusDolbeaultCastEquiv L hp₁ hq₁ α) =
      torusDolbeaultCastEquiv L (hp₁.trans hp₂) (hq₁.trans hq₂) α := by
  subst hp₁; subst hp₂; subst hq₁; subst hq₂; rfl

omit [IsZLattice ℝ L] in
private theorem dolbeaultWedge_castEquiv_left {p₁ p₁' q₁ q₁' p₂ q₂ : ℕ}
    (hp : p₁ = p₁') (hq : q₁ = q₁')
    (α : TorusDolbeaultCohomology L p₁ q₁) (β : TorusDolbeaultCohomology L p₂ q₂) :
    torusDolbeaultWedge L p₁' q₁' p₂ q₂ (torusDolbeaultCastEquiv L hp hq α) β =
      torusDolbeaultCastEquiv L (congrArg (· + p₂) hp) (congrArg (· + q₂) hq)
        (torusDolbeaultWedge L p₁ q₁ p₂ q₂ α β) := by
  subst hp; subst hq; rfl

omit [IsZLattice ℝ L] in
private theorem dolbeaultWedge_castEquiv_right {p₁ q₁ p₂ p₂' q₂ q₂' : ℕ}
    (hp : p₂ = p₂') (hq : q₂ = q₂')
    (α : TorusDolbeaultCohomology L p₁ q₁) (β : TorusDolbeaultCohomology L p₂ q₂) :
    torusDolbeaultWedge L p₁ q₁ p₂' q₂' α (torusDolbeaultCastEquiv L hp hq β) =
      torusDolbeaultCastEquiv L (congrArg (p₁ + ·) hp) (congrArg (q₁ + ·) hq)
        (torusDolbeaultWedge L p₁ q₁ p₂ q₂ α β) := by
  subst hp; subst hq; rfl

omit [IsZLattice ℝ L] in
private theorem dolbeaultAntiWedge_cast_wedge_assoc (p m s : ℕ)
    (ξ : torusPureCovectors (E := E) 0 1)
    (γ : TorusDolbeaultCohomology L 0 p)
    (β : TorusDolbeaultCohomology L m s) :
    torusDolbeaultAntiWedge L m (s + p) ξ
        (torusDolbeaultCastEquiv L (Nat.zero_add m) (Nat.add_comm p s)
          (torusDolbeaultWedge L 0 p m s γ β)) =
      torusDolbeaultCastEquiv L (Nat.zero_add m) (Nat.add_comm (p + 1) s)
        (torusDolbeaultWedge L 0 (p + 1) m s
          (torusDolbeaultAntiWedge L 0 p ξ γ) β) := by
  rw [torusDolbeaultAntiWedge_eq_wedge, torusDolbeaultAntiWedge_eq_wedge,
    dolbeaultWedge_castEquiv_right, dolbeaultWedge_castEquiv_left,
    dolbeaultCastEquiv_trans, dolbeaultCastEquiv_trans,
    ← torusDolbeaultWedge_assoc L 0 1 0 p m s (torusDolbeaultClass L 0 1 ξ) γ β,
    dolbeaultCastEquiv_trans]

private theorem antiPowerToDolbeaultEquiv_ιMulti_succ (p : ℕ)
    (g : Fin (p + 1) → ↥(torusPureCovectors (E := E) 0 1))
    (hw : ExteriorAlgebra.ιMulti ℂ (p + 1) g ∈ ⋀[ℂ]^(p + 1) ↥(torusPureCovectors (E := E) 0 1)) :
    antiPowerToDolbeaultEquiv L (p + 1) ⟨ExteriorAlgebra.ιMulti ℂ (p + 1) g, hw⟩ =
      torusDolbeaultAntiWedge L 0 p (g 0)
        (antiPowerToDolbeaultEquiv L p
          ⟨ExteriorAlgebra.ιMulti ℂ p (Matrix.vecTail g),
            ExteriorAlgebra.ιMulti_range ℂ p (Set.mem_range_self _)⟩) := by
  let ξ := g 0
  let tail := ExteriorAlgebra.ιMulti ℂ p (Matrix.vecTail g)
  have htail_mem : tail ∈ ⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1) :=
    ExteriorAlgebra.ιMulti_range ℂ p (Set.mem_range_self _)
  apply torusTotalDolbeaultLof_injective L 0 (p + 1)
  rw [antiPowerToDolbeaultEquiv_apply, antiPowerToDolbeaultEquiv_apply,
    lof_antiPowerToDolbeaultMap]
  dsimp only
  rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul, ExteriorAlgebra.map_apply_ι]
  change torusInvExteriorAction L
    (ExteriorAlgebra.ι ℂ (inrInvOneForms ξ) * ExteriorAlgebra.map inrInvOneForms tail)
    (torusTotalUnit L) = _
  rw [map_mul, Module.End.mul_apply, torusInvExteriorAction_ι]
  change (torusTotalHoloWedge L 0 + torusTotalAntiWedge L ξ)
    (torusExteriorToDolbeault L (ExteriorAlgebra.map inrInvOneForms tail)) = _
  rw [(torusTotalHoloWedge L).map_zero, zero_add,
    ← lof_antiPowerToDolbeaultMap L p ⟨tail, htail_mem⟩, torusTotalAntiWedge_lof]

private theorem antiPowerToDolbeaultEquiv_ιMulti_zero
    (g : Fin 0 → ↥(torusPureCovectors (E := E) 0 1))
    (hw : ExteriorAlgebra.ιMulti ℂ 0 g ∈ ⋀[ℂ]^0 ↥(torusPureCovectors (E := E) 0 1)) :
    antiPowerToDolbeaultEquiv L 0 ⟨ExteriorAlgebra.ιMulti ℂ 0 g, hw⟩ =
      torusDolbeaultUnit L := by
  apply torusTotalDolbeaultLof_injective L 0 0
  rw [antiPowerToDolbeaultEquiv_apply, lof_antiPowerToDolbeaultMap]
  dsimp only
  rw [ExteriorAlgebra.ιMulti_zero_apply, _root_.map_one]
  change torusInvExteriorAction L 1 (torusTotalUnit L) = _
  rw [_root_.map_one, Module.End.one_apply]
  have hu_eq : unitZeroCovector (E := E) = torusPureUnitCovector (E := E) :=
    Subtype.ext rfl
  unfold torusTotalUnit torusDolbeaultUnit
  rw [hu_eq]

private def hochschildInrActionMap (p m s : ℕ) (β : TorusDolbeaultCohomology L m s) :
    ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1)) →ₗ[ℂ] TorusTotalDolbeault L :=
  ((LinearMap.flip (torusHochschildAction L).toLinearMap)
    (torusTotalDolbeaultLof L m s β)).comp
    ((ExteriorAlgebra.map (LinearPair.inr E ↥(torusPureCovectors (E := E) 0 1))).toLinearMap.comp
      (⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1)).subtype)

private def hochschildInrWedgeMap (p m s : ℕ) (β : TorusDolbeaultCohomology L m s) :
    ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1)) →ₗ[ℂ] TorusTotalDolbeault L :=
  (torusTotalDolbeaultLof L m (s + p)).comp
    ((torusDolbeaultCastEquiv L (Nat.zero_add m) (Nat.add_comm p s)).toLinearMap.comp
      (((torusDolbeaultWedge L 0 p m s).flip β).comp
        (antiPowerToDolbeaultEquiv L p).toLinearMap))

private theorem hochschildAction_inr_ιMulti_zero (m s : ℕ)
    (β : TorusDolbeaultCohomology L m s)
    (g : Fin 0 → ↥(torusPureCovectors (E := E) 0 1))
    (hw : ExteriorAlgebra.ιMulti ℂ 0 g ∈ ⋀[ℂ]^0 ↥(torusPureCovectors (E := E) 0 1)) :
    hochschildInrActionMap L 0 m s β ⟨ExteriorAlgebra.ιMulti ℂ 0 g, hw⟩ =
      hochschildInrWedgeMap L 0 m s β ⟨ExteriorAlgebra.ιMulti ℂ 0 g, hw⟩ := by
  dsimp only [hochschildInrActionMap, hochschildInrWedgeMap, LinearMap.comp_apply,
    LinearMap.flip_apply, AlgHom.toLinearMap_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
  rw [antiPowerToDolbeaultEquiv_ιMulti_zero L g hw,
    ExteriorAlgebra.ιMulti_zero_apply, _root_.map_one, _root_.map_one, Module.End.one_apply]
  congr 1
  exact (torusDolbeaultWedge_one_left L m s β).symm

omit [IsZLattice ℝ L] in
private theorem torusHochschildAction_ι_inr (ξ : ↥(torusPureCovectors (E := E) 0 1))
    (y : TorusTotalDolbeault L) :
    torusHochschildAction L
        (ExteriorAlgebra.ι ℂ (LinearPair.inr E ↥(torusPureCovectors (E := E) 0 1) ξ)) y =
      torusTotalAntiWedge L ξ y := by
  rw [torusHochschildAction_ι, LinearPair.inr_apply]
  change (torusTotalInterior L 0 + torusTotalAntiWedge L ξ) y = _
  rw [(torusTotalInterior L).map_zero, zero_add]

private theorem hochschildAction_inr_ιMulti_succ (m s p : ℕ)
    (β : TorusDolbeaultCohomology L m s)
    (g : Fin (p + 1) → ↥(torusPureCovectors (E := E) 0 1))
    (hw : ExteriorAlgebra.ιMulti ℂ (p + 1) g ∈ ⋀[ℂ]^(p + 1) ↥(torusPureCovectors (E := E) 0 1))
    (ih : hochschildInrActionMap L p m s β
        ⟨ExteriorAlgebra.ιMulti ℂ p (Matrix.vecTail g),
          ExteriorAlgebra.ιMulti_range ℂ p (Set.mem_range_self _)⟩ =
      hochschildInrWedgeMap L p m s β
        ⟨ExteriorAlgebra.ιMulti ℂ p (Matrix.vecTail g),
          ExteriorAlgebra.ιMulti_range ℂ p (Set.mem_range_self _)⟩) :
    hochschildInrActionMap L (p + 1) m s β ⟨ExteriorAlgebra.ιMulti ℂ (p + 1) g, hw⟩ =
      hochschildInrWedgeMap L (p + 1) m s β ⟨ExteriorAlgebra.ιMulti ℂ (p + 1) g, hw⟩ := by
  dsimp only [hochschildInrActionMap, hochschildInrWedgeMap, LinearMap.comp_apply,
    LinearMap.flip_apply, AlgHom.toLinearMap_apply, Submodule.coe_subtype,
    LinearEquiv.coe_coe] at ih ⊢
  rw [antiPowerToDolbeaultEquiv_ιMulti_succ L p g hw,
    ExteriorAlgebra.ιMulti_succ_apply, _root_.map_mul, ExteriorAlgebra.map_apply_ι,
    _root_.map_mul, Module.End.mul_apply, ih,
    torusHochschildAction_ι_inr, torusTotalAntiWedge_lof]
  exact congrArg (torusTotalDolbeaultLof L m (s + (p + 1)))
    (dolbeaultAntiWedge_cast_wedge_assoc L p m s (g 0) _ β)

private theorem hochschildAction_inr_ιMulti (m s : ℕ) (β : TorusDolbeaultCohomology L m s) :
    ∀ (p : ℕ) (g : Fin p → ↥(torusPureCovectors (E := E) 0 1))
      (hw : ExteriorAlgebra.ιMulti ℂ p g ∈ ⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1)),
      hochschildInrActionMap L p m s β ⟨ExteriorAlgebra.ιMulti ℂ p g, hw⟩ =
        hochschildInrWedgeMap L p m s β ⟨ExteriorAlgebra.ιMulti ℂ p g, hw⟩ := by
  intro p
  induction p with
  | zero =>
    intro g hw
    exact hochschildAction_inr_ιMulti_zero L m s β g hw
  | succ p ih =>
    intro g hw
    exact hochschildAction_inr_ιMulti_succ L m s p β g hw
      (ih (Matrix.vecTail g) (ExteriorAlgebra.ιMulti_range ℂ p (Set.mem_range_self _)))

private theorem hochschildAction_inr_power (p m s : ℕ)
    (u : ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1)))
    (β : TorusDolbeaultCohomology L m s) :
    torusHochschildAction L
        (ExteriorAlgebra.map (LinearPair.inr E ↥(torusPureCovectors (E := E) 0 1)) u.val)
        (torusTotalDolbeaultLof L m s β) =
      torusTotalDolbeaultLof L m (s + p)
        (torusDolbeaultCastEquiv L (Nat.zero_add m) (Nat.add_comm p s)
          (torusDolbeaultWedge L 0 p m s (antiPowerToDolbeaultEquiv L p u) β)) := by
  change hochschildInrActionMap L p m s β u = hochschildInrWedgeMap L p m s β u
  have hdeg :
      Submodule.span ℂ
          (Set.range (ExteriorAlgebra.ιMulti ℂ (M := ↥(torusPureCovectors (E := E) 0 1)) p)) =
        ⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1) :=
    ExteriorAlgebra.ιMulti_span_fixedDegree ℂ p
  have hspan : u.val ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ p)) :=
    hdeg.symm ▸ u.2
  refine Submodule.span_induction
    (p := fun w _ => ∀ hw : w ∈ ⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1),
      hochschildInrActionMap L p m s β ⟨w, hw⟩ = hochschildInrWedgeMap L p m s β ⟨w, hw⟩)
    (by
      rintro _ ⟨g, rfl⟩ hw
      exact hochschildAction_inr_ιMulti L m s β p g hw)
    (fun hw => by
      have h0 : (⟨0, hw⟩ : ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1))) = 0 := rfl
      rw [h0, LinearMap.map_zero, LinearMap.map_zero])
    (fun w₁ w₂ hw₁ hw₂ ih₁ ih₂ hw => by
      have h₁ : w₁ ∈ ⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1) := hdeg ▸ hw₁
      have h₂ : w₂ ∈ ⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1) := hdeg ▸ hw₂
      have hadd : (⟨w₁ + w₂, hw⟩ : ↥(⋀[ℂ]^p _)) = ⟨w₁, h₁⟩ + ⟨w₂, h₂⟩ := rfl
      rw [hadd, LinearMap.map_add, LinearMap.map_add, ih₁ h₁, ih₂ h₂])
    (fun c w₁ hw₁ ih₁ hw => by
      have h₁ : w₁ ∈ ⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1) := hdeg ▸ hw₁
      have hsm : (⟨c • w₁, hw⟩ : ↥(⋀[ℂ]^p _)) = c • ⟨w₁, h₁⟩ := rfl
      rw [hsm, LinearMap.map_smul, LinearMap.map_smul, ih₁ h₁])
    hspan u.2

omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private theorem mul_mem_hochschildPower (p q : ℕ)
    (u : ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1))) (v : ↥(⋀[ℂ]^q E)) :
    ExteriorAlgebra.map (LinearPair.inr E ↥(torusPureCovectors (E := E) 0 1)) u.val *
      ExteriorAlgebra.map (LinearPair.inl E ↥(torusPureCovectors (E := E) 0 1)) v.val ∈
      ⋀[ℂ]^(p + q) (TorusHochschildGen E) := by
  change _ ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : TorusHochschildGen E →ₗ[ℂ] _) ^ (p + q))
  rw [pow_add]
  exact Submodule.mul_mem_mul
    (exteriorMap_mem_power (LinearPair.inr E _) p u.2)
    (exteriorMap_mem_power (LinearPair.inl E _) q v.2)

private def hochschildPowerMulRight (p q : ℕ)
    (u : ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1))) :
    ↥(⋀[ℂ]^q E) →ₗ[ℂ] ↥(⋀[ℂ]^(p + q) (TorusHochschildGen E)) where
  toFun v :=
    ⟨ExteriorAlgebra.map (LinearPair.inr E ↥(torusPureCovectors (E := E) 0 1)) u.val *
      ExteriorAlgebra.map (LinearPair.inl E ↥(torusPureCovectors (E := E) 0 1)) v.val,
     mul_mem_hochschildPower p q u v⟩
  map_add' v₁ v₂ := Subtype.ext (by
    change _ * ExteriorAlgebra.map _ (v₁ + v₂).val = _ * _ + _ * _
    rw [Submodule.coe_add, _root_.map_add, mul_add])
  map_smul' c v := Subtype.ext (by
    change _ * ExteriorAlgebra.map _ (c • v).val = c • (_ * _)
    rw [Submodule.coe_smul, _root_.map_smul, mul_smul_comm])

private def hochschildPowerBilinear (p q : ℕ) :
    ↥(⋀[ℂ]^p ↥(torusPureCovectors (E := E) 0 1)) →ₗ[ℂ]
      ↥(⋀[ℂ]^q E) →ₗ[ℂ] ↥(⋀[ℂ]^(p + q) (TorusHochschildGen E)) where
  toFun u := hochschildPowerMulRight p q u
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro v; apply Subtype.ext
    change ExteriorAlgebra.map _ (u₁ + u₂).val * _ = _ * _ + _ * _
    rw [Submodule.coe_add, _root_.map_add, add_mul]
  map_smul' c u := by
    apply LinearMap.ext; intro v; apply Subtype.ext
    change ExteriorAlgebra.map _ (c • u).val * _ = c • (_ * _)
    rw [Submodule.coe_smul, _root_.map_smul, smul_mul_assoc]

/-- Canonical bidegree `(p, q)` comparison map
`HT^{p, q}_{\bar\partial}(E ⧸ L) →ₗ[ℂ] ⋀^{p + q}_ℂ (TorusHochschildGen E)`. -/
public def polyvectorBidegreeToHochschildPower (p q : ℕ) :
    TorusPolyvectorDolbeaultCohomology L p q →ₗ[ℂ]
      ↥(⋀[ℂ]^(p + q) (TorusHochschildGen E)) :=
  (TensorProduct.lift (hochschildPowerBilinear (E := E) p q)).comp
    (((LinearEquiv.rTensor ↥(⋀[ℂ]^q E) (antiPowerToDolbeaultEquiv L p).symm).toLinearMap).comp
      (torusPolyvectorDolbeaultTensorEquiv L p q).symm.toLinearMap)

private def totalDirectSumTensorFwd (A B : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] :
    (⨁ pq : ℕ × ℕ, ↥(⋀[ℂ]^pq.1 A) ⊗[ℂ] ↥(⋀[ℂ]^pq.2 B)) →ₗ[ℂ]
      (ExteriorAlgebra ℂ A ⊗[ℂ] ExteriorAlgebra ℂ B) :=
  DirectSum.toModule ℂ (ℕ × ℕ) _ fun pq =>
    TensorProduct.map (⋀[ℂ]^pq.1 A).subtype (⋀[ℂ]^pq.2 B).subtype

private def totalDirectSumTensorBwdInner (A B : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (p : ℕ) :
    ↥(⋀[ℂ]^p A) →ₗ[ℂ]
      (⨁ q : ℕ, ↥(⋀[ℂ]^q B)) →ₗ[ℂ]
        (⨁ pq : ℕ × ℕ, ↥(⋀[ℂ]^pq.1 A) ⊗[ℂ] ↥(⋀[ℂ]^pq.2 B)) where
  toFun u :=
    DirectSum.toModule ℂ ℕ _ fun q =>
      (DirectSum.lof ℂ (ℕ × ℕ) (fun pq => ↥(⋀[ℂ]^pq.1 A) ⊗[ℂ] ↥(⋀[ℂ]^pq.2 B)) (p, q)).comp
        (TensorProduct.mk ℂ _ _ u)
  map_add' u₁ u₂ := by
    apply DirectSum.linearMap_ext ℂ; intro q; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof,
      LinearMap.map_add]
  map_smul' c u := by
    apply DirectSum.linearMap_ext ℂ; intro q; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.toModule_lof,
      RingHom.id_apply, LinearMap.map_smul]

private def totalDirectSumTensorEquiv (A B : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] :
    (⨁ pq : ℕ × ℕ, ↥(⋀[ℂ]^pq.1 A) ⊗[ℂ] ↥(⋀[ℂ]^pq.2 B)) ≃ₗ[ℂ]
      (ExteriorAlgebra ℂ A ⊗[ℂ] ExteriorAlgebra ℂ B) := by
  let dA := DirectSum.decomposeLinearEquiv (fun p : ℕ => ⋀[ℂ]^p A)
  let dB := DirectSum.decomposeLinearEquiv (fun q : ℕ => ⋀[ℂ]^q B)
  let fwd := totalDirectSumTensorFwd A B
  let liftMap :
      ((⨁ p : ℕ, ↥(⋀[ℂ]^p A)) ⊗[ℂ] (⨁ q : ℕ, ↥(⋀[ℂ]^q B))) →ₗ[ℂ]
        (⨁ pq : ℕ × ℕ, ↥(⋀[ℂ]^pq.1 A) ⊗[ℂ] ↥(⋀[ℂ]^pq.2 B)) :=
    TensorProduct.lift (DirectSum.toModule ℂ ℕ _ (totalDirectSumTensorBwdInner A B))
  let bwd : (ExteriorAlgebra ℂ A ⊗[ℂ] ExteriorAlgebra ℂ B) →ₗ[ℂ]
      (⨁ pq : ℕ × ℕ, ↥(⋀[ℂ]^pq.1 A) ⊗[ℂ] ↥(⋀[ℂ]^pq.2 B)) :=
    liftMap.comp (TensorProduct.map dA.toLinearMap dB.toLinearMap)
  have hleft : bwd.comp fwd = LinearMap.id := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨p, q⟩; apply TensorProduct.ext'; intro u v
    simp only [fwd, totalDirectSumTensorFwd, bwd, liftMap, totalDirectSumTensorBwdInner,
      LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof,
      TensorProduct.map_tmul, Submodule.coe_subtype, LinearEquiv.coe_coe,
      TensorProduct.lift.tmul, dA, dB, DirectSum.decomposeLinearEquiv_apply_coe,
      LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.mk_apply]
  have hright : fwd.comp bwd = LinearMap.id := by
    apply TensorProduct.ext'; intro x y
    have hx : x = dA.symm (dA x) := (dA.symm_apply_apply x).symm
    have hy : y = dB.symm (dB y) := (dB.symm_apply_apply y).symm
    dsimp only [bwd, LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_coe]
    generalize dA x = da at hx ⊢
    generalize dB y = db at hy ⊢
    subst hx; subst hy
    induction da using DirectSum.induction_on with
    | zero =>
      rw [TensorProduct.zero_tmul, LinearMap.map_zero, LinearMap.map_zero,
        LinearEquiv.map_zero, TensorProduct.zero_tmul]
    | add a₁ a₂ ih₁ ih₂ =>
      rw [TensorProduct.add_tmul, LinearMap.map_add, LinearMap.map_add,
        LinearEquiv.map_add, TensorProduct.add_tmul, ih₁, ih₂]
    | of p u =>
      rw [← DirectSum.lof_eq_of ℂ]
      induction db using DirectSum.induction_on with
      | zero =>
        rw [TensorProduct.tmul_zero, LinearMap.map_zero, LinearMap.map_zero,
          LinearEquiv.map_zero, TensorProduct.tmul_zero]
      | add b₁ b₂ ih₁ ih₂ =>
        rw [TensorProduct.tmul_add, LinearMap.map_add, LinearMap.map_add,
          LinearEquiv.map_add, TensorProduct.tmul_add, ih₁, ih₂]
      | of q v =>
        rw [← DirectSum.lof_eq_of ℂ]
        simp [fwd, totalDirectSumTensorFwd, liftMap, totalDirectSumTensorBwdInner, dA, dB]
  exact LinearEquiv.ofLinearMap fwd bwd hright hleft

/-- **Total smooth Dolbeault polyvector equivalence**:
`⨁_{(p, q) ∈ ℕ × ℕ} HT^{p, q}_{\bar\partial}(E ⧸ L) ≃ₗ[ℂ] TorusHochschildPolyvectors E`. -/
public def torusPolyvectorToHochschildEquiv :
    (⨁ pq : ℕ × ℕ, TorusPolyvectorDolbeaultCohomology L pq.1 pq.2) ≃ₗ[ℂ]
      TorusHochschildPolyvectors E :=
  (DFinsupp.mapRange.linearEquiv fun pq : ℕ × ℕ =>
      (torusPolyvectorDolbeaultTensorEquiv L pq.1 pq.2).symm.trans
        (LinearEquiv.rTensor ↥(⋀[ℂ]^pq.2 E) (antiPowerToDolbeaultEquiv L pq.1).symm)).trans
    ((totalDirectSumTensorEquiv ↥(torusPureCovectors (E := E) 0 1) E).trans
      (linearPairExteriorEquiv E ↥(torusPureCovectors (E := E) 0 1)))

@[simp]
public theorem torusPolyvectorToHochschildEquiv_lof (p q : ℕ)
    (κ : TorusPolyvectorDolbeaultCohomology L p q) :
    torusPolyvectorToHochschildEquiv L
        (DirectSum.lof ℂ (ℕ × ℕ)
          (fun pq => TorusPolyvectorDolbeaultCohomology L pq.1 pq.2) (p, q) κ) =
      (polyvectorBidegreeToHochschildPower L p q κ).val := by
  obtain ⟨t, rfl⟩ := (torusPolyvectorDolbeaultTensorEquiv L p q).surjective κ
  refine TensorProduct.inductionOn t ?_
    (fun t₁ t₂ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂, map_add, Submodule.coe_add])
  intro β v
  let stepEquiv : (pq : ℕ × ℕ) →
      TorusPolyvectorDolbeaultCohomology L pq.1 pq.2 ≃ₗ[ℂ]
        (↥(⋀[ℂ]^pq.1 ↥(torusPureCovectors (E := E) 0 1)) ⊗[ℂ] ↥(⋀[ℂ]^pq.2 E)) :=
    fun pq =>
      (torusPolyvectorDolbeaultTensorEquiv L pq.1 pq.2).symm.trans
        (LinearEquiv.rTensor ↥(⋀[ℂ]^pq.2 E) (antiPowerToDolbeaultEquiv L pq.1).symm)
  have hmap_lof :
      (DFinsupp.mapRange.linearEquiv stepEquiv)
        (DirectSum.lof ℂ (ℕ × ℕ)
          (fun pq => TorusPolyvectorDolbeaultCohomology L pq.1 pq.2) (p, q)
          (torusPolyvectorDolbeaultTensorEquiv L p q (β ⊗ₜ[ℂ] v))) =
      DirectSum.lof ℂ (ℕ × ℕ)
        (fun pq => ↥(⋀[ℂ]^pq.1 ↥(torusPureCovectors (E := E) 0 1)) ⊗[ℂ] ↥(⋀[ℂ]^pq.2 E))
        (p, q) (stepEquiv (p, q) (torusPolyvectorDolbeaultTensorEquiv L p q (β ⊗ₜ[ℂ] v))) :=
    DFinsupp.mapRange_single (hf := fun ij => (stepEquiv ij).map_zero)
  unfold torusPolyvectorToHochschildEquiv
  change linearPairExteriorEquiv E ↥(torusPureCovectors (E := E) 0 1)
      (totalDirectSumTensorEquiv ↥(torusPureCovectors (E := E) 0 1) E
        ((DFinsupp.mapRange.linearEquiv stepEquiv)
          (DirectSum.lof ℂ (ℕ × ℕ)
            (fun pq => TorusPolyvectorDolbeaultCohomology L pq.1 pq.2) (p, q)
            (torusPolyvectorDolbeaultTensorEquiv L p q (β ⊗ₜ[ℂ] v))))) = _
  rw [hmap_lof]
  change linearPairExteriorEquiv E ↥(torusPureCovectors (E := E) 0 1)
      (totalDirectSumTensorFwd ↥(torusPureCovectors (E := E) 0 1) E
        (DirectSum.lof ℂ (ℕ × ℕ)
          (fun pq => ↥(⋀[ℂ]^pq.1 ↥(torusPureCovectors (E := E) 0 1)) ⊗[ℂ] ↥(⋀[ℂ]^pq.2 E))
          (p, q) (stepEquiv (p, q) (torusPolyvectorDolbeaultTensorEquiv L p q (β ⊗ₜ[ℂ] v))))) = _
  unfold totalDirectSumTensorFwd polyvectorBidegreeToHochschildPower
  rw [DirectSum.toModule_lof]
  dsimp only [stepEquiv, LinearEquiv.trans_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [(torusPolyvectorDolbeaultTensorEquiv L p q).symm_apply_apply]
  simp [hochschildPowerBilinear, hochschildPowerMulRight]

private def polyvectorDegreeFwd (k : ℕ) :
    (⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k},
        TorusPolyvectorDolbeaultCohomology L pq.val.1 pq.val.2) →ₗ[ℂ]
      ↥(⋀[ℂ]^k (TorusHochschildGen E)) :=
  DirectSum.toModule ℂ {pq : ℕ × ℕ // pq.1 + pq.2 = k} _ fun pq =>
    { toFun := fun κ => pq.2 ▸ polyvectorBidegreeToHochschildPower L pq.val.1 pq.val.2 κ
      map_add' := fun κ₁ κ₂ => by
        rcases pq with ⟨⟨p, q⟩, rfl⟩; exact LinearMap.map_add _ κ₁ κ₂
      map_smul' := fun c κ => by
        rcases pq with ⟨⟨p, q⟩, rfl⟩; exact LinearMap.map_smul _ c κ }

private def polyvectorDegreeEmbed (k : ℕ) :
    (⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k},
        TorusPolyvectorDolbeaultCohomology L pq.val.1 pq.val.2) →ₗ[ℂ]
      (⨁ pq : ℕ × ℕ, TorusPolyvectorDolbeaultCohomology L pq.1 pq.2) :=
  DirectSum.toModule ℂ {pq : ℕ × ℕ // pq.1 + pq.2 = k} _ fun pq =>
    DirectSum.lof ℂ (ℕ × ℕ)
      (fun rs => TorusPolyvectorDolbeaultCohomology L rs.1 rs.2) pq.val

private theorem polyvectorDegreeFwd_injective (k : ℕ) :
    Function.Injective (polyvectorDegreeFwd L k) := by
  have hcoe :
      (⋀[ℂ]^k (TorusHochschildGen E)).subtype.comp (polyvectorDegreeFwd L k) =
        (torusPolyvectorToHochschildEquiv L).toLinearMap.comp (polyvectorDegreeEmbed L k) := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨⟨p, q⟩, rfl⟩; apply LinearMap.ext; intro κ
    simp only [polyvectorDegreeFwd, polyvectorDegreeEmbed, LinearMap.comp_apply,
      DirectSum.toModule_lof, Submodule.coe_subtype, LinearEquiv.coe_coe]
    rw [torusPolyvectorToHochschildEquiv_lof]
    rfl
  intro u₁ u₂ h
  have h₁ := LinearMap.congr_fun hcoe u₁
  have h₂ := LinearMap.congr_fun hcoe u₂
  dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe] at h₁ h₂
  rw [h] at h₁
  have hemb : polyvectorDegreeEmbed L k u₁ = polyvectorDegreeEmbed L k u₂ :=
    (torusPolyvectorToHochschildEquiv L).injective (h₁.symm.trans h₂)
  ext ⟨⟨p, q⟩, hpq⟩
  have hc := congrArg
    (DirectSum.component ℂ (ℕ × ℕ)
      (fun rs => TorusPolyvectorDolbeaultCohomology L rs.1 rs.2) (p, q)) hemb
  suffices hcomp : ∀ u : ⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k},
      TorusPolyvectorDolbeaultCohomology L pq.val.1 pq.val.2,
      DirectSum.component ℂ (ℕ × ℕ)
        (fun rs => TorusPolyvectorDolbeaultCohomology L rs.1 rs.2) (p, q)
          (polyvectorDegreeEmbed L k u) =
      u ⟨(p, q), hpq⟩ by
    rwa [hcomp, hcomp] at hc
  intro u
  induction u using DirectSum.induction_on with
  | zero =>
    rw [LinearMap.map_zero, LinearMap.map_zero, DFinsupp.zero_apply]
  | add x y hx hy =>
    rw [LinearMap.map_add, LinearMap.map_add, hx, hy, DFinsupp.add_apply]
  | of pq' κ =>
    conv_lhs => rw [← DirectSum.lof_eq_of ℂ]
    dsimp only [polyvectorDegreeEmbed]
    rw [DirectSum.toModule_lof]
    change (DirectSum.lof ℂ (ℕ × ℕ)
        (fun rs => TorusPolyvectorDolbeaultCohomology L rs.1 rs.2) pq'.val κ) (p, q) =
      (DirectSum.of
        (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k} =>
          TorusPolyvectorDolbeaultCohomology L pq.val.1 pq.val.2)
        pq' κ) ⟨(p, q), hpq⟩
    rw [DirectSum.lof_eq_of]
    by_cases he : pq' = ⟨(p, q), hpq⟩
    · subst he
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · have hval : pq'.val ≠ (p, q) := fun hv => he (Subtype.ext hv)
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hval),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm he)]

private theorem polyvectorDegreeFwd_surjective (k : ℕ) :
    Function.Surjective (polyvectorDegreeFwd L k) := by
  intro w
  let z := (torusPolyvectorToHochschildEquiv L).symm w.val
  let projK : (⨁ pq : ℕ × ℕ, TorusPolyvectorDolbeaultCohomology L pq.1 pq.2) →ₗ[ℂ]
      (⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k},
        TorusPolyvectorDolbeaultCohomology L pq.val.1 pq.val.2) :=
    DirectSum.toModule ℂ (ℕ × ℕ) _ fun pq =>
      if hpq : pq.1 + pq.2 = k then
        DirectSum.lof ℂ {rs : ℕ × ℕ // rs.1 + rs.2 = k}
          (fun rs => TorusPolyvectorDolbeaultCohomology L rs.val.1 rs.val.2) ⟨pq, hpq⟩
      else 0
  refine ⟨projK z, ?_⟩
  let dGen := DirectSum.decomposeLinearEquiv (fun n : ℕ => ⋀[ℂ]^n (TorusHochschildGen E))
  have hw_decomp :
      DirectSum.component ℂ ℕ (fun n => ↥(⋀[ℂ]^n (TorusHochschildGen E))) k (dGen w.val) = w := by
    simp [dGen, DirectSum.decomposeLinearEquiv_apply_coe]
  rw [← hw_decomp]
  have hz_val : torusPolyvectorToHochschildEquiv L z = w.val :=
    (torusPolyvectorToHochschildEquiv L).apply_symm_apply w.val
  rw [← hz_val]
  have hdeg_map :
      (polyvectorDegreeFwd L k).comp projK =
        (DirectSum.component ℂ ℕ (fun n => ↥(⋀[ℂ]^n (TorusHochschildGen E))) k).comp
          (dGen.toLinearMap.comp (torusPolyvectorToHochschildEquiv L).toLinearMap) := by
    apply DirectSum.linearMap_ext ℂ
    rintro ⟨p, q⟩; apply LinearMap.ext; intro κ
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [torusPolyvectorToHochschildEquiv_lof]
    let u_pq := polyvectorBidegreeToHochschildPower L p q κ
    have hd : dGen u_pq.val = DirectSum.lof ℂ ℕ _ (p + q) u_pq :=
      DirectSum.decomposeLinearEquiv_apply_coe
        (fun n : ℕ => ⋀[ℂ]^n (TorusHochschildGen E)) (p + q) u_pq
    change polyvectorDegreeFwd L k (projK (DirectSum.lof ℂ (ℕ × ℕ) _ (p, q) κ)) =
      (dGen u_pq.val) k
    rw [hd]
    dsimp only [projK]
    rw [DirectSum.toModule_lof]
    by_cases hpq : p + q = k
    · subst hpq
      simp only [↓reduceDIte]
      dsimp only [polyvectorDegreeFwd]
      rw [DirectSum.toModule_lof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
      rfl
    · simp only [hpq, ↓reduceDIte, LinearMap.zero_apply, LinearMap.map_zero]
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hpq)]
  exact LinearMap.congr_fun hdeg_map z

/-- **Degree-`k` smooth Dolbeault polyvector equivalence**:
`⨁_{p + q = k} HT^{p, q}_{\bar\partial}(E ⧸ L) ≃ₗ[ℂ] ⋀^k_ℂ (T^{1,0} ⊕ A^{0,1}_{\mathrm{inv}})`. -/
public def torusPolyvectorDegreeEquiv (k : ℕ) :
    (⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k},
        TorusPolyvectorDolbeaultCohomology L pq.val.1 pq.val.2) ≃ₗ[ℂ]
      ↥(⋀[ℂ]^k (TorusHochschildGen E)) :=
  LinearEquiv.ofBijective (polyvectorDegreeFwd L k)
    ⟨polyvectorDegreeFwd_injective L k, polyvectorDegreeFwd_surjective L k⟩

omit [IsZLattice ℝ L] in
private theorem hochschildAction_inl_ιMulti_lt_zero (s : ℕ) :
    ∀ (q' : ℕ) (g : Fin q' → E) (r' : ℕ), r' < q' →
      ∀ (α' : TorusDolbeaultCohomology L r' s),
        torusHochschildAction L
          (ExteriorAlgebra.map (LinearPair.inl E ↥(torusPureCovectors (E := E) 0 1))
            (ExteriorAlgebra.ιMulti ℂ q' g))
          (torusTotalDolbeaultLof L r' s α') = 0
  | 0, _, _, hr', _ => by omega
  | q'' + 1, g, r', hr', α' => by
    rw [ExteriorAlgebra.ιMulti_succ_apply, _root_.map_mul, _root_.map_mul, Module.End.mul_apply]
    by_cases hlt' : r' < q''
    · rw [hochschildAction_inl_ιMulti_lt_zero s q'' (Matrix.vecTail g) r' hlt' α',
        LinearMap.map_zero]
    · have heq : r' = q'' := by omega
      subst heq
      obtain ⟨b₀, rfl⟩ := (torusDolbeaultExact L r' s).mkQ_surjective α'
      let b₀' : torusDolbeaultClosed L (0 + r') s :=
        castDolbeaultClosed L (Nat.zero_add r').symm b₀
      obtain ⟨_, _, hh₀⟩ := smoothTangentAction_on_closed L r' 0 s
        ⟨ExteriorAlgebra.ιMulti ℂ r' (Matrix.vecTail g),
          ExteriorAlgebra.ιMulti_range ℂ r' (Set.mem_range_self _)⟩ b₀'
      rw [lof_mkQ_castDolbeaultClosed L (Nat.zero_add r').symm b₀] at hh₀
      dsimp only at hh₀
      rw [hh₀, ExteriorAlgebra.map_apply_ι, torusHochschildAction_ι, LinearPair.inl_apply,
        LinearMap.add_apply, (torusTotalAntiWedge L).map_zero, LinearMap.zero_apply,
        add_zero, torusTotalInterior_lof_zero]

/-- **Agreement of smooth-form `torusPolyvectorCap` with `torusHochschildAction`**:
under `torusPolyvectorToHochschildEquiv L`, acting on `TorusTotalDolbeault L` via
`torusHochschildAction L` agrees identically with the smooth-form polyvector contraction
`torusPolyvectorTotalAction L p q` (and hence with `torusPolyvectorCap L p q r s` for `q ≤ r`). -/
public theorem torusPolyvectorToHochschildEquiv_action (p q : ℕ)
    (κ : TorusPolyvectorDolbeaultCohomology L p q) :
    torusHochschildAction L
        (torusPolyvectorToHochschildEquiv L
          (DirectSum.lof ℂ (ℕ × ℕ)
            (fun pq => TorusPolyvectorDolbeaultCohomology L pq.1 pq.2) (p, q) κ)) =
      torusPolyvectorTotalAction L p q κ := by
  obtain ⟨t, rfl⟩ := (torusPolyvectorDolbeaultTensorEquiv L p q).surjective κ
  refine TensorProduct.inductionOn t ?_
    (fun t₁ t₂ h₁ h₂ => by
      rw [LinearEquiv.map_add, LinearMap.map_add, LinearEquiv.map_add,
        _root_.map_add, LinearMap.map_add, h₁, h₂])
  intro β v
  apply DirectSum.linearMap_ext ℂ
  rintro ⟨r, s⟩; apply LinearMap.ext; intro α
  change torusHochschildAction L
      (torusPolyvectorToHochschildEquiv L
        (DirectSum.lof ℂ (ℕ × ℕ)
          (fun pq => TorusPolyvectorDolbeaultCohomology L pq.1 pq.2) (p, q)
          (torusPolyvectorDolbeaultTensorEquiv L p q (β ⊗ₜ[ℂ] v))))
      (torusTotalDolbeaultLof L r s α) =
    torusPolyvectorTotalAction L p q
      (torusPolyvectorDolbeaultTensorEquiv L p q (β ⊗ₜ[ℂ] v))
      (torusTotalDolbeaultLof L r s α)
  rw [torusPolyvectorToHochschildEquiv_lof]
  let u := (antiPowerToDolbeaultEquiv L p).symm β
  have hβ : antiPowerToDolbeaultEquiv L p u = β :=
    (antiPowerToDolbeaultEquiv L p).apply_symm_apply β
  have hval :
      (polyvectorBidegreeToHochschildPower L p q
          (torusPolyvectorDolbeaultTensorEquiv L p q (β ⊗ₜ[ℂ] v))).val =
        ExteriorAlgebra.map (LinearPair.inr E ↥(torusPureCovectors (E := E) 0 1)) u.val *
          ExteriorAlgebra.map (LinearPair.inl E ↥(torusPureCovectors (E := E) 0 1)) v.val := by
    unfold polyvectorBidegreeToHochschildPower
    simp [hochschildPowerBilinear, hochschildPowerMulRight, u]
  rw [hval, _root_.map_mul, Module.End.mul_apply]
  by_cases hq : q ≤ r
  · rw [torusPolyvectorTotalAction_lof_of_le L p q r s hq,
      torusPolyvectorCap_tensorEquiv_tmul L p q r s hq β v α]
    obtain ⟨b, rfl⟩ := (torusDolbeaultExact L r s).mkQ_surjective α
    have hm : (r - q) + q = r := Nat.sub_add_cancel hq
    let b' : torusDolbeaultClosed L ((r - q) + q) s := castDolbeaultClosed L hm.symm b
    obtain ⟨hc, _, hh⟩ := smoothTangentAction_on_closed L q (r - q) s v b'
    rw [lof_mkQ_castDolbeaultClosed L hm.symm b] at hh
    rw [hh]
    have hcomp :
        DirectSum.component ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology L pq.1 pq.2)
          (r - q, s)
          (torusTotalDolbeaultLof L (r - q) s ((torusDolbeaultExact L (r - q) s).mkQ ⟨_, hc⟩)) =
        (torusDolbeaultExact L (r - q) s).mkQ ⟨_, hc⟩ := by
      simp [torusTotalDolbeaultLof]
    rw [hcomp, hochschildAction_inr_power L p (r - q) s u, hβ]
  · have hlt : r < q := Nat.lt_of_not_le hq
    rw [torusPolyvectorTotalAction_lof_of_lt L p q r s hlt]
    have hvan :
        torusHochschildAction L
          (ExteriorAlgebra.map (LinearPair.inl E ↥(torusPureCovectors (E := E) 0 1)) v.val)
          (torusTotalDolbeaultLof L r s α) = 0 := by
      have hspan : v.val ∈ Submodule.span ℂ (Set.range (ExteriorAlgebra.ιMulti ℂ q)) := by
        rw [ExteriorAlgebra.ιMulti_span_fixedDegree ℂ q]
        exact v.2
      refine Submodule.span_induction
        (p := fun w _ =>
          torusHochschildAction L
            (ExteriorAlgebra.map (LinearPair.inl E ↥(torusPureCovectors (E := E) 0 1)) w)
            (torusTotalDolbeaultLof L r s α) = 0)
        (by
          rintro _ ⟨g, rfl⟩
          exact hochschildAction_inl_ιMulti_lt_zero L s q g r hlt α)
        (by rw [_root_.map_zero, _root_.map_zero, LinearMap.zero_apply])
        (fun w₁ w₂ _ _ h₁ h₂ => by
          rw [_root_.map_add, _root_.map_add, LinearMap.add_apply, h₁, h₂, add_zero])
        (fun c w _ hw => by
          have hcw : c • w = algebraMap ℂ (ExteriorAlgebra ℂ E) c * w :=
            (Algebra.smul_def c w).symm
          rw [hcw, _root_.map_mul, _root_.map_mul, AlgHom.commutes, AlgHom.commutes,
            Module.End.mul_apply, Module.algebraMap_end_apply, hw, smul_zero])
        hspan
    rw [hvan, LinearMap.map_zero]

end PolyvectorToHochschildBridge
end CompactTorusEquivalencesAndRank
end TorusRealizationAndIntertwining
end KoszulAndCoordinateHKRComparison

end
end TruthMines.Core.Geometry.Hodge
