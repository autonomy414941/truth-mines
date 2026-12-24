module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel

/-!
# Exterior-Algebra HKR Polyvector Action and Coordinate Models

This module provides the shared `Prod`-based algebraic Hochschild–Kostant–Rosenberg (HKR)
polyvector contraction action over any commutative ring `K` inside `TruthMines.Core.Geometry.Hodge`:

1. `pairHochschildAction`: for modules `T`, `Ω₁`, `Ω₂` over `K` and a `K`-linear pairing
   `ev : T →ₗ[K] Module.Dual K Ω₁`, the left `K`-algebra action of `ExteriorAlgebra K (T × Ω₂)`
   on `ExteriorAlgebra K (Ω₁ × Ω₂)` sending a generator `(t, ω₂)` to interior contraction
   `CliffordAlgebra.contractLeft` along `ev t` on `Ω₁` plus exterior left multiplication by
   `(0, ω₂)` along `Ω₂` (`pairHochschildAction_ι_apply`), together with its functorial
   intertwining law `pairHochschildAction_intertwines`.
2. `coordHochschildAction`, `coordHochschildContraction`, and `coordHochschildContractionRank2`:
   the canonical `d`-dimensional coordinate specialization on `(Fin d → K) × (Fin d → K)`,
   shared directly between smooth complex-torus Dolbeault contraction (`ComplexTori`) and
   finite-dimensional exterior Hochschild rank computations (`QuarticCMHochschildRank`).
3. `leftDualExteriorAction` and `pairHochschildAction_inl_inl`: restriction of
   `pairHochschildAction` along the pure tangent summand `LinearMap.inl` to
   `leftDualExteriorAction`.

Implementation note:
On abstract module variables `Ω₁` and `Ω₂`, `ExteriorAlgebra K (Ω₁ × Ω₂)` synthesizes
`Prod.instAddCommMonoid` while `CliffordAlgebra.contractLeft` synthesizes
`Prod.instAddCommGroup.toAddCommMonoid`, causing `whnf` timeouts if `CliffordAlgebra.contractLeft`
and `ExteriorAlgebra` multiplication are rewritten directly on `Ω₁ × Ω₂`. We isolate that
generator-square check inside a strictly `private` two-field wrapper `PairBox` whose sole
`AddCommMonoid` comes from `AddCommGroup.toAddCommMonoid`, and conjugate across
`LinearEquiv.conjAlgEquiv` so every public type, definition, and theorem uses Mathlib's `Prod`.
-/

namespace TruthMines.Core.Geometry.Hodge

open scoped BigOperators ExteriorAlgebra TensorProduct

noncomputable section

section ExteriorMaps

variable {K : Type*} [CommRing K]

/-- Lift a `K`-linear equivalence `e : M₁ ≃ₗ[K] M₂` to a `K`-algebra equivalence on
`ExteriorAlgebra K`. -/
@[expose]
public def exteriorAlgebraMapEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (e : M₁ ≃ₗ[K] M₂) :
    ExteriorAlgebra K M₁ ≃ₐ[K] ExteriorAlgebra K M₂ :=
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
public theorem exteriorAlgebraMapEquiv_toAlgHom {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (e : M₁ ≃ₗ[K] M₂) :
    (exteriorAlgebraMapEquiv e).toAlgHom = ExteriorAlgebra.map e.toLinearMap :=
  rfl

@[simp]
public theorem exteriorAlgebraMapEquiv_symm {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (e : M₁ ≃ₗ[K] M₂) :
    (exteriorAlgebraMapEquiv e).symm = exteriorAlgebraMapEquiv e.symm :=
  rfl

private theorem exteriorMap_ιMulti {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (f : M₁ →ₗ[K] M₂) (k : ℕ) (g : Fin k → M₁) :
    ExteriorAlgebra.map f (ExteriorAlgebra.ιMulti K k g) =
      ExteriorAlgebra.ιMulti K k (f ∘ g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      map_mul, ExteriorAlgebra.map_apply_ι]
    congr 1
    exact ih (Matrix.vecTail g)

public theorem exteriorMap_mem_power {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (f : M₁ →ₗ[K] M₂) (k : ℕ)
    {x : ExteriorAlgebra K M₁} (hx : x ∈ ⋀[K]^k M₁) :
    ExteriorAlgebra.map f x ∈ ⋀[K]^k M₂ := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree K k] at hx
  refine Submodule.span_induction (p := fun y _ => ExteriorAlgebra.map f y ∈ ⋀[K]^k M₂)
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by simpa [map_add] using add_mem h₁ h₂)
    (fun c _ _ h₁ => by simpa [map_smul] using Submodule.smul_mem _ c h₁) hx
  rintro _ ⟨g, rfl⟩
  rw [exteriorMap_ιMulti]
  exact ExteriorAlgebra.ιMulti_range K k (Set.mem_range_self _)

/-- Degree-`k` `K`-linear equivalence induced on `⋀[K]^k` by a `K`-linear equivalence. -/
@[expose]
public def exteriorPowerMapEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (e : M₁ ≃ₗ[K] M₂) (k : ℕ) :
    ↥(⋀[K]^k M₁) ≃ₗ[K] ↥(⋀[K]^k M₂) where
  toFun x := ⟨ExteriorAlgebra.map e.toLinearMap x.val, exteriorMap_mem_power e.toLinearMap k x.2⟩
  map_add' x y := Subtype.ext (map_add (ExteriorAlgebra.map e.toLinearMap) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (ExteriorAlgebra.map e.toLinearMap) c x.val)
  invFun y :=
    ⟨ExteriorAlgebra.map e.symm.toLinearMap y.val, exteriorMap_mem_power e.symm.toLinearMap k y.2⟩
  left_inv x := Subtype.ext ((exteriorAlgebraMapEquiv e).left_inv x.val)
  right_inv y := Subtype.ext ((exteriorAlgebraMapEquiv e).right_inv y.val)

/-- Left-multiplication induction on `ExteriorAlgebra K M` via `ExteriorAlgebra.induction`
(avoiding any `CliffordAlgebra.left_induction` coercion diamond on `Prod`). -/
public theorem exteriorAlgebra_left_induction {M : Type*} [AddCommGroup M] [Module K M]
    {P : ExteriorAlgebra K M → Prop}
    (halg : ∀ r : K, P (algebraMap K (ExteriorAlgebra K M) r))
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hι_mul : ∀ y m, P y → P (ExteriorAlgebra.ι K m * y))
    (x : ExteriorAlgebra K M) : P x := by
  let P' (y : ExteriorAlgebra K M) : Prop :=
    ∀ r : K, P (algebraMap K (ExteriorAlgebra K M) r * y)
  have hQ : ∀ u : ExteriorAlgebra K M, ∀ y, P' y → P' (u * y) := by
    intro u
    induction u using ExteriorAlgebra.induction with
    | algebraMap s =>
      intro y hy r
      rw [← mul_assoc, ← map_mul]
      exact hy (r * s)
    | ι m =>
      intro y hy r
      rw [← mul_assoc, ← Algebra.smul_def, ← LinearMap.map_smul]
      exact hι_mul y (r • m) (by simpa only [map_one, one_mul] using hy 1)
    | add u₁ u₂ ih₁ ih₂ =>
      intro y hy r
      rw [add_mul, mul_add]
      exact hadd _ _ (ih₁ y hy r) (ih₂ y hy r)
    | mul u₁ u₂ ih₁ ih₂ =>
      intro y hy
      rw [mul_assoc]
      exact ih₁ (u₂ * y) (ih₂ y hy)
  have h1 : P' 1 := fun r => by rw [mul_one]; exact halg r
  simpa only [map_one, one_mul, mul_one] using hQ x 1 h1 1

public theorem exteriorMap_contractLeft {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (φ : M₁ →ₗ[K] M₂) (δ₂ : Module.Dual K M₂)
    (x : ExteriorAlgebra K M₁) :
    ExteriorAlgebra.map φ
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K M₁)) (δ₂.comp φ) x) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K M₂)) δ₂
        (ExteriorAlgebra.map φ x) := by
  refine CliffordAlgebra.left_induction _
    (P := fun y : ExteriorAlgebra K M₁ =>
      ExteriorAlgebra.map φ
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K M₁)) (δ₂.comp φ) y) =
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K M₂)) δ₂
          (ExteriorAlgebra.map φ y))
    (fun r => by
      change ExteriorAlgebra.map φ
          (CliffordAlgebra.contractLeft (δ₂.comp φ) (algebraMap K (ExteriorAlgebra K M₁) r)) =
        CliffordAlgebra.contractLeft δ₂
          (ExteriorAlgebra.map φ (algebraMap K (ExteriorAlgebra K M₁) r))
      rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
        CliffordAlgebra.contractLeft_algebraMap, _root_.map_zero])
    (fun a b iha ihb => by simp only [map_add, iha, ihb])
    (fun y m ihy => ?_) x
  have hm : ExteriorAlgebra.map φ (ExteriorAlgebra.ι K m * y) =
      ExteriorAlgebra.ι K (φ m) * ExteriorAlgebra.map φ y := by
    rw [map_mul, ExteriorAlgebra.map_apply_ι]
  change ExteriorAlgebra.map φ (CliffordAlgebra.contractLeft (δ₂.comp φ) (CliffordAlgebra.ι _ m * y)) =
    CliffordAlgebra.contractLeft δ₂ (ExteriorAlgebra.map φ (ExteriorAlgebra.ι K m * y))
  rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, hm]
  change (δ₂.comp φ m) • ExteriorAlgebra.map φ y -
      ExteriorAlgebra.map φ
        (ExteriorAlgebra.ι K m * CliffordAlgebra.contractLeft (δ₂.comp φ) y) =
    CliffordAlgebra.contractLeft δ₂ (CliffordAlgebra.ι _ (φ m) * ExteriorAlgebra.map φ y)
  rw [CliffordAlgebra.contractLeft_ι_mul, LinearMap.comp_apply, ← ihy,
    map_mul, ExteriorAlgebra.map_apply_ι]

end ExteriorMaps

section PrivatePairBox

@[ext]
private structure PairBox (A B : Type*) where
  fst : A
  snd : B

private instance {A B : Type*} [AddCommGroup A] [AddCommGroup B] : AddCommGroup (PairBox A B) where
  zero := ⟨0, 0⟩
  add a b := ⟨a.1 + b.1, a.2 + b.2⟩
  neg a := ⟨-a.1, -a.2⟩
  sub a b := ⟨a.1 - b.1, a.2 - b.2⟩
  nsmul n a := ⟨n • a.1, n • a.2⟩
  zsmul n a := ⟨n • a.1, n • a.2⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _

private instance {K A B : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] : Module K (PairBox A B) where
  smul c a := ⟨c • a.1, c • a.2⟩
  one_smul _ := by ext <;> exact one_smul K _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul K _

private def PairBox.fstLM (K A B : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] : PairBox A B →ₗ[K] A where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def PairBox.inlLM (K A B : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] : A →ₗ[K] PairBox A B where
  toFun a := ⟨a, 0⟩
  map_add' _ _ := by
    ext
    · rfl
    · exact (zero_add (0 : B)).symm
  map_smul' c _ := by
    ext
    · rfl
    · exact (smul_zero c).symm

private def PairBox.inrLM (K A B : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] : B →ₗ[K] PairBox A B where
  toFun b := ⟨0, b⟩
  map_add' _ _ := by
    ext
    · exact (zero_add (0 : A)).symm
    · rfl
  map_smul' c _ := by
    ext
    · exact (smul_zero c).symm
    · rfl

private def PairBox.prodEquiv (K A B : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] : (A × B) ≃ₗ[K] PairBox A B where
  toFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := (p.1, p.2)
  left_inv p := Prod.ext rfl rfl
  right_inv p := by ext <;> rfl

private def exteriorParityInvolution (K A : Type*) [CommRing K] [AddCommGroup A] [Module K A] :
    ExteriorAlgebra K A →ₐ[K] ExteriorAlgebra K A :=
  ExteriorAlgebra.map (-LinearMap.id)

private def boxKunnethGenOp (K B A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] :
    PairBox B A →ₗ[K] Module.End K (ExteriorAlgebra K A ⊗[K] ExteriorAlgebra K B) where
  toFun p :=
    TensorProduct.map (LinearMap.mulLeft K (ExteriorAlgebra.ι K p.2)) LinearMap.id +
      TensorProduct.map (exteriorParityInvolution K A).toLinearMap
        (LinearMap.mulLeft K (ExteriorAlgebra.ι K p.1))
  map_add' p₁ p₂ := by
    apply TensorProduct.ext'
    intro u v
    have h1 : (p₁ + p₂).1 = p₁.1 + p₂.1 := rfl
    have h2 : (p₁ + p₂).2 = p₁.2 + p₂.2 := rfl
    simp only [h1, h2, map_add, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.mulLeft_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, add_mul,
      TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  map_smul' c p := by
    apply TensorProduct.ext'
    intro u v
    have h1 : (c • p).1 = c • p.1 := rfl
    have h2 : (c • p).2 = c • p.2 := rfl
    simp only [h1, h2, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, RingHom.id_apply, smul_mul_assoc, TensorProduct.smul_tmul',
      smul_add]
    rw [← TensorProduct.smul_tmul c (exteriorParityInvolution K A u)]

private theorem boxKunnethGenOp_sq_zero (K B A : Type*) [CommRing K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] (p : PairBox B A) :
    boxKunnethGenOp K B A p * boxKunnethGenOp K B A p = 0 := by
  apply TensorProduct.ext'
  intro u v
  simp only [Module.End.mul_apply, LinearMap.zero_apply, boxKunnethGenOp,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, TensorProduct.map_tmul,
    LinearMap.mulLeft_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply]
  have h1 : ExteriorAlgebra.ι K p.2 * (ExteriorAlgebra.ι K p.2 * u) = 0 := by
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  have h2 : ExteriorAlgebra.ι K p.1 * (ExteriorAlgebra.ι K p.1 * v) = 0 := by
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  have h3 : exteriorParityInvolution K A (ExteriorAlgebra.ι K p.2 * u) =
      -(ExteriorAlgebra.ι K p.2 * exteriorParityInvolution K A u) := by
    unfold exteriorParityInvolution
    rw [map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.neg_apply, LinearMap.id_apply,
      map_neg, neg_mul]
  rw [h1, h2, h3, TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul]
  abel

private def boxKunnethInvMap (K B A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] :
    ExteriorAlgebra K (PairBox B A) →ₗ[K] (ExteriorAlgebra K A ⊗[K] ExteriorAlgebra K B) where
  toFun w :=
    ExteriorAlgebra.lift K ⟨boxKunnethGenOp K B A, boxKunnethGenOp_sq_zero K B A⟩ w (1 ⊗ₜ[K] 1)
  map_add' w₁ w₂ := by simp only [map_add, LinearMap.add_apply]
  map_smul' c w := by
    rw [RingHom.id_apply, Algebra.smul_def, map_mul, AlgHom.commutes,
      Module.End.mul_apply, Module.algebraMap_end_apply]

private def boxExteriorEquiv (K B A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] :
    (ExteriorAlgebra K A ⊗[K] ExteriorAlgebra K B) ≃ₗ[K] ExteriorAlgebra K (PairBox B A) := by
  let ψ : (ExteriorAlgebra K A ⊗[K] ExteriorAlgebra K B) →ₗ[K]
      ExteriorAlgebra K (PairBox B A) :=
    TensorProduct.lift ((LinearMap.mul K (ExteriorAlgebra K (PairBox B A))).compl₁₂
      (ExteriorAlgebra.map (PairBox.inrLM K B A)).toLinearMap
      (ExteriorAlgebra.map (PairBox.inlLM K B A)).toLinearMap)
  let φ := boxKunnethInvMap K B A
  have hφ1 : φ 1 = 1 ⊗ₜ[K] 1 := by
    change ExteriorAlgebra.lift K ⟨boxKunnethGenOp K B A, boxKunnethGenOp_sq_zero K B A⟩
        1 (1 ⊗ₜ[K] 1) = _
    rw [map_one, Module.End.one_apply]
  have hψ1 : ψ (1 ⊗ₜ[K] 1) = 1 := by
    change ExteriorAlgebra.map (PairBox.inrLM K B A) 1 *
      ExteriorAlgebra.map (PairBox.inlLM K B A) 1 = 1
    simp
  have hφ_mul : ∀ (p : PairBox B A) (w : ExteriorAlgebra K (PairBox B A)),
      φ (ExteriorAlgebra.ι K p * w) = boxKunnethGenOp K B A p (φ w) := by
    intro p w
    change ExteriorAlgebra.lift K ⟨boxKunnethGenOp K B A, boxKunnethGenOp_sq_zero K B A⟩
        (ExteriorAlgebra.ι K p * w) (1 ⊗ₜ[K] 1) = _
    rw [map_mul, Module.End.mul_apply, ExteriorAlgebra.lift_ι_apply]
    rfl
  have hφ_inl : ∀ v : ExteriorAlgebra K B,
      φ (ExteriorAlgebra.map (PairBox.inlLM K B A) v) = 1 ⊗ₜ[K] v := by
    refine CliffordAlgebra.left_induction _
      (P := fun v => φ (ExteriorAlgebra.map (PairBox.inlLM K B A) v) = 1 ⊗ₜ[K] v)
      (fun r => by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, hφ1,
          ← TensorProduct.tmul_smul, ← Algebra.algebraMap_eq_smul_one])
      (fun x y hx hy => by rw [map_add, map_add, hx, hy, TensorProduct.tmul_add])
      (fun v b ih => ?_)
    change φ (ExteriorAlgebra.map (PairBox.inlLM K B A) (ExteriorAlgebra.ι K b * v)) = _
    rw [map_mul, ExteriorAlgebra.map_apply_ι, hφ_mul, ih]
    simp [boxKunnethGenOp, PairBox.inlLM, exteriorParityInvolution]
  have hleft : ∀ z : ExteriorAlgebra K A ⊗[K] ExteriorAlgebra K B, φ (ψ z) = z := by
    intro z
    refine TensorProduct.inductionOn z ?_ (fun x y hx hy => by simp only [map_add, hx, hy])
    intro u v
    refine CliffordAlgebra.left_induction _
      (P := fun u' => φ (ψ (u' ⊗ₜ[K] v)) = u' ⊗ₜ[K] v)
      (fun r => by
        change φ (ExteriorAlgebra.map (PairBox.inrLM K B A) (algebraMap K _ r) *
            ExteriorAlgebra.map (PairBox.inlLM K B A) v) = (algebraMap K _ r) ⊗ₜ[K] v
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          map_smul, hφ_inl, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one])
      (fun x y hx hy => by rw [TensorProduct.add_tmul, map_add, map_add, hx, hy])
      (fun u' a ih => ?_) u
    change φ (ExteriorAlgebra.map (PairBox.inrLM K B A) (ExteriorAlgebra.ι K a * u') *
        ExteriorAlgebra.map (PairBox.inlLM K B A) v) = (ExteriorAlgebra.ι K a * u') ⊗ₜ[K] v
    rw [_root_.map_mul (ExteriorAlgebra.map (PairBox.inrLM K B A)), ExteriorAlgebra.map_apply_ι,
      mul_assoc, hφ_mul]
    change boxKunnethGenOp K B A (PairBox.inrLM K B A a) (φ (ψ (u' ⊗ₜ[K] v))) = _
    rw [ih]
    simp [boxKunnethGenOp, PairBox.inrLM]
  have hswap_parity : ∀ (b : B) (u : ExteriorAlgebra K A),
      ExteriorAlgebra.map (PairBox.inrLM K B A) (exteriorParityInvolution K A u) *
          ExteriorAlgebra.ι K (PairBox.inlLM K B A b) =
        ExteriorAlgebra.ι K (PairBox.inlLM K B A b) *
          ExteriorAlgebra.map (PairBox.inrLM K B A) u := by
    intro b
    refine CliffordAlgebra.left_induction _
      (P := fun u =>
        ExteriorAlgebra.map (PairBox.inrLM K B A) (exteriorParityInvolution K A u) *
            ExteriorAlgebra.ι K (PairBox.inlLM K B A b) =
          ExteriorAlgebra.ι K (PairBox.inlLM K B A b) *
            ExteriorAlgebra.map (PairBox.inrLM K B A) u)
      (fun r => by
        rw [(exteriorParityInvolution K A).commutes,
          (ExteriorAlgebra.map (PairBox.inrLM K B A)).commutes,
          Algebra.commutes])
      (fun x y hx hy => by simp only [map_add, add_mul, mul_add, hx, hy])
      (fun u a ih => ?_)
    change ExteriorAlgebra.map (PairBox.inrLM K B A)
        (exteriorParityInvolution K A (ExteriorAlgebra.ι K a * u)) *
          ExteriorAlgebra.ι K (PairBox.inlLM K B A b) =
      ExteriorAlgebra.ι K (PairBox.inlLM K B A b) *
        ExteriorAlgebra.map (PairBox.inrLM K B A) (ExteriorAlgebra.ι K a * u)
    have hpar : exteriorParityInvolution K A (ExteriorAlgebra.ι K a * u) =
        -(ExteriorAlgebra.ι K a * exteriorParityInvolution K A u) := by
      unfold exteriorParityInvolution
      rw [map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.neg_apply, LinearMap.id_apply,
        map_neg, neg_mul]
    have hanti :
        ExteriorAlgebra.ι K (PairBox.inrLM K B A a) *
            ExteriorAlgebra.ι K (PairBox.inlLM K B A b) +
          ExteriorAlgebra.ι K (PairBox.inlLM K B A b) *
            ExteriorAlgebra.ι K (PairBox.inrLM K B A a) = 0 := by
      have hsq := ExteriorAlgebra.ι_sq_zero (R := K) (⟨b, a⟩ : PairBox B A)
      have hsplit : (⟨b, a⟩ : PairBox B A) =
          PairBox.inlLM K B A b + PairBox.inrLM K B A a := by
        ext
        · exact (add_zero b).symm
        · exact (zero_add a).symm
      rw [hsplit, map_add, mul_add, add_mul, add_mul,
        ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
      exact hsq
    have hneg :
        -(ExteriorAlgebra.ι K (PairBox.inrLM K B A a) *
            ExteriorAlgebra.ι K (PairBox.inlLM K B A b)) =
          ExteriorAlgebra.ι K (PairBox.inlLM K B A b) *
            ExteriorAlgebra.ι K (PairBox.inrLM K B A a) :=
      neg_eq_iff_add_eq_zero.2 hanti
    rw [hpar, map_neg, map_mul, ExteriorAlgebra.map_apply_ι, neg_mul, mul_assoc, ih,
      ← mul_assoc, ← neg_mul, hneg, mul_assoc, map_mul, ExteriorAlgebra.map_apply_ι]
  have hψ_gen : ∀ (p : PairBox B A) (t : ExteriorAlgebra K A ⊗[K] ExteriorAlgebra K B),
      ψ (boxKunnethGenOp K B A p t) = ExteriorAlgebra.ι K p * ψ t := by
    intro p t
    refine TensorProduct.inductionOn t ?_
      (fun x y hx hy => by simp only [map_add, mul_add, hx, hy])
    intro u v
    change ψ ((ExteriorAlgebra.ι K p.2 * u) ⊗ₜ[K] v +
        exteriorParityInvolution K A u ⊗ₜ[K] (ExteriorAlgebra.ι K p.1 * v)) = _
    rw [map_add]
    change ExteriorAlgebra.map (PairBox.inrLM K B A) (ExteriorAlgebra.ι K p.2 * u) *
          ExteriorAlgebra.map (PairBox.inlLM K B A) v +
        ExteriorAlgebra.map (PairBox.inrLM K B A) (exteriorParityInvolution K A u) *
          ExteriorAlgebra.map (PairBox.inlLM K B A) (ExteriorAlgebra.ι K p.1 * v) =
      ExteriorAlgebra.ι K p *
        (ExteriorAlgebra.map (PairBox.inrLM K B A) u *
          ExteriorAlgebra.map (PairBox.inlLM K B A) v)
    rw [map_mul, ExteriorAlgebra.map_apply_ι, map_mul, ExteriorAlgebra.map_apply_ι,
      ← mul_assoc (ExteriorAlgebra.map (PairBox.inrLM K B A) (exteriorParityInvolution K A u)),
      hswap_parity p.1 u]
    have hp : p = PairBox.inrLM K B A p.2 + PairBox.inlLM K B A p.1 := by
      ext
      · exact (zero_add p.1).symm
      · exact (add_zero p.2).symm
    conv_rhs => rw [hp, map_add, add_mul]
    simp only [mul_assoc]
  have hright : ∀ w : ExteriorAlgebra K (PairBox B A), ψ (φ w) = w := by
    refine CliffordAlgebra.left_induction _
      (P := fun w => ψ (φ w) = w)
      (fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hφ1, hψ1,
          ← Algebra.algebraMap_eq_smul_one])
      (fun x y hx hy => by simp only [map_add, hx, hy])
      (fun w p ih => by
        change ψ (φ (ExteriorAlgebra.ι K p * w)) = ExteriorAlgebra.ι K p * w
        rw [hφ_mul, hψ_gen, ih])
  exact LinearEquiv.ofLinearMap ψ φ (LinearMap.ext hright) (LinearMap.ext hleft)

private theorem boxExteriorEquiv_tmul (K B A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (u : ExteriorAlgebra K A) (v : ExteriorAlgebra K B) :
    boxExteriorEquiv K B A (u ⊗ₜ[K] v) =
      ExteriorAlgebra.map (PairBox.inrLM K B A) u *
        ExteriorAlgebra.map (PairBox.inlLM K B A) v :=
  rfl

private def boxHochschildGenOp {K T Ω₁ Ω₂ : Type*} [CommRing K]
    [AddCommGroup T] [Module K T] [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) :
    PairBox T Ω₂ →ₗ[K] Module.End K (ExteriorAlgebra K (PairBox Ω₁ Ω₂)) where
  toFun p :=
    CliffordAlgebra.contractLeft ((ev p.1).comp (PairBox.fstLM K Ω₁ Ω₂)) +
      LinearMap.mulLeft K (ExteriorAlgebra.ι K (PairBox.inrLM K Ω₁ Ω₂ p.2))
  map_add' p q := by
    apply LinearMap.ext; intro x
    have hp1 : (p + q).1 = p.1 + q.1 := rfl
    have hp2 : (p + q).2 = p.2 + q.2 := rfl
    simp only [hp1, hp2, map_add, LinearMap.add_comp, LinearMap.add_apply, LinearMap.mulLeft_apply,
      add_mul]
    abel
  map_smul' c p := by
    apply LinearMap.ext; intro x
    have hp1 : (c • p).1 = c • p.1 := rfl
    have hp2 : (c • p).2 = c • p.2 := rfl
    simp only [hp1, hp2, map_smul, LinearMap.smul_comp, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, RingHom.id_apply, smul_mul_assoc, smul_add]

private theorem boxHochschildGenOp_sq_zero {K T Ω₁ Ω₂ : Type*} [CommRing K]
    [AddCommGroup T] [Module K T] [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) (p : PairBox T Ω₂) :
    boxHochschildGenOp ev p * boxHochschildGenOp ev p = 0 := by
  apply LinearMap.ext; intro x
  let δ := (ev p.1).comp (PairBox.fstLM K Ω₁ Ω₂)
  let m₀ : PairBox Ω₁ Ω₂ := PairBox.inrLM K Ω₁ Ω₂ p.2
  simp only [Module.End.mul_apply, LinearMap.zero_apply, boxHochschildGenOp,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.mulLeft_apply]
  rw [map_add, mul_add]
  have h1 : CliffordAlgebra.contractLeft δ (CliffordAlgebra.contractLeft δ x) = 0 :=
    CliffordAlgebra.contractLeft_contractLeft δ x
  have h2 : ExteriorAlgebra.ι K m₀ * (ExteriorAlgebra.ι K m₀ * x) = 0 := by
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  have h3 : CliffordAlgebra.contractLeft δ (ExteriorAlgebra.ι K m₀ * x) =
      -(ExteriorAlgebra.ι K m₀ * CliffordAlgebra.contractLeft δ x) := by
    have hc := CliffordAlgebra.contractLeft_ι_mul δ m₀ x
    have hd0 : δ m₀ = 0 := by simp [δ, m₀, PairBox.fstLM, PairBox.inrLM]
    rw [hc, hd0, zero_smul, zero_sub]
  rw [h1, h2, h3]
  abel

private def boxHochschildAction {K T Ω₁ Ω₂ : Type*} [CommRing K]
    [AddCommGroup T] [Module K T] [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) :
    ExteriorAlgebra K (PairBox T Ω₂) →ₐ[K] Module.End K (ExteriorAlgebra K (PairBox Ω₁ Ω₂)) :=
  ExteriorAlgebra.lift K ⟨boxHochschildGenOp ev, boxHochschildGenOp_sq_zero ev⟩

end PrivatePairBox

section PairHochschildAction

variable {K : Type*} [CommRing K]

/-- Basis-free Künneth multiplication `(u, v) ↦ map inr u * map inl v` from
`ExteriorAlgebra K A ⊗[K] ExteriorAlgebra K B` onto `ExteriorAlgebra K (B × A)`. -/
public def prodExteriorEquiv (K B A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] :
    (ExteriorAlgebra K A ⊗[K] ExteriorAlgebra K B) ≃ₗ[K] ExteriorAlgebra K (B × A) :=
  (boxExteriorEquiv K B A).trans
    (exteriorAlgebraMapEquiv (PairBox.prodEquiv K B A).symm).toLinearEquiv

@[simp]
public theorem prodExteriorEquiv_tmul (K B A : Type*) [CommRing K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (u : ExteriorAlgebra K A) (v : ExteriorAlgebra K B) :
    prodExteriorEquiv K B A (u ⊗ₜ[K] v) =
      ExteriorAlgebra.map (LinearMap.inr K B A) u *
        ExteriorAlgebra.map (LinearMap.inl K B A) v := by
  change ExteriorAlgebra.map (PairBox.prodEquiv K B A).symm.toLinearMap
      (boxExteriorEquiv K B A (u ⊗ₜ[K] v)) = _
  rw [boxExteriorEquiv_tmul, map_mul]
  have h1 : (ExteriorAlgebra.map (PairBox.prodEquiv K B A).symm.toLinearMap).comp
      (ExteriorAlgebra.map (PairBox.inrLM K B A)) =
      ExteriorAlgebra.map (LinearMap.inr K B A) := by
    apply ExteriorAlgebra.hom_ext; ext b; simp [PairBox.prodEquiv, PairBox.inrLM]
  have h2 : (ExteriorAlgebra.map (PairBox.prodEquiv K B A).symm.toLinearMap).comp
      (ExteriorAlgebra.map (PairBox.inlLM K B A)) =
      ExteriorAlgebra.map (LinearMap.inl K B A) := by
    apply ExteriorAlgebra.hom_ext; ext a; simp [PairBox.prodEquiv, PairBox.inlLM]
  rw [← AlgHom.comp_apply, h1, ← AlgHom.comp_apply, h2]

/-- Linear extension of a functional `ξ ∈ Ω₁^*` to `(Ω₁ × Ω₂)^*` vanishing on `Ω₂`. -/
@[expose]
public def liftFstDual {Ω₁ Ω₂ : Type*} [AddCommGroup Ω₁] [Module K Ω₁]
    [AddCommGroup Ω₂] [Module K Ω₂] (ξ : Module.Dual K Ω₁) :
    Module.Dual K (Ω₁ × Ω₂) :=
  ξ ∘ₗ LinearMap.fst K Ω₁ Ω₂

@[simp]
public theorem liftFstDual_apply {Ω₁ Ω₂ : Type*} [AddCommGroup Ω₁] [Module K Ω₁]
    [AddCommGroup Ω₂] [Module K Ω₂] (ξ : Module.Dual K Ω₁) (v : Ω₁ × Ω₂) :
    liftFstDual ξ v = ξ v.1 :=
  rfl

/-- Generic algebraic HKR polyvector `K`-algebra action on `ExteriorAlgebra K (Ω₁ × Ω₂)` using
Mathlib's `Prod`. -/
public def pairHochschildAction {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module K T]
    [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) :
    ExteriorAlgebra K (T × Ω₂) →ₐ[K] Module.End K (ExteriorAlgebra K (Ω₁ × Ω₂)) :=
  let eΩ := exteriorAlgebraMapEquiv (PairBox.prodEquiv K Ω₁ Ω₂)
  let eT := exteriorAlgebraMapEquiv (PairBox.prodEquiv K T Ω₂)
  (LinearEquiv.conjAlgEquiv K eΩ.symm.toLinearEquiv).toAlgHom.comp
    ((boxHochschildAction ev).comp eT.toAlgHom)

/-- Generic degree-1 HKR generator operator `(t, ω₂) ↦ ι_{ev(t)} + ((0, ω₂) ∧ ·)` on
`ExteriorAlgebra K (Ω₁ × Ω₂)`. -/
public def pairHochschildGenOp {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module K T]
    [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) :
    (T × Ω₂) →ₗ[K] Module.End K (ExteriorAlgebra K (Ω₁ × Ω₂)) :=
  (pairHochschildAction ev).toLinearMap.comp (ExteriorAlgebra.ι K)

@[simp]
public theorem pairHochschildAction_ι {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module K T]
    [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) (p : T × Ω₂) :
    pairHochschildAction ev (ExteriorAlgebra.ι K p) = pairHochschildGenOp ev p := by
  unfold pairHochschildGenOp
  rfl

public theorem pairHochschildGenOp_sq_zero {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module K T]
    [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) (p : T × Ω₂) :
    pairHochschildGenOp ev p * pairHochschildGenOp ev p = 0 :=
  ExteriorAlgebra.comp_ι_sq_zero (pairHochschildAction ev) p

public theorem pairHochschildGenOp_apply {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module K T]
    [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) (p : T × Ω₂)
    (x : ExteriorAlgebra K (Ω₁ × Ω₂)) :
    pairHochschildGenOp ev p x =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (Ω₁ × Ω₂)))
          (liftFstDual (ev p.1)) x +
        ExteriorAlgebra.ι K ((0 : Ω₁), p.2) * x := by
  let eP := PairBox.prodEquiv K Ω₁ Ω₂
  have hstep :
      pairHochschildGenOp ev p x =
        ExteriorAlgebra.map eP.symm.toLinearMap
          (boxHochschildGenOp ev ⟨p.1, p.2⟩ (ExteriorAlgebra.map eP.toLinearMap x)) := by
    unfold pairHochschildGenOp pairHochschildAction
    change LinearEquiv.conjAlgEquiv K (exteriorAlgebraMapEquiv eP).symm.toLinearEquiv
        (boxHochschildAction ev
          (ExteriorAlgebra.map (PairBox.prodEquiv K T Ω₂).toLinearMap (ExteriorAlgebra.ι K p))) x = _
    rw [LinearEquiv.conjAlgEquiv_apply, ExteriorAlgebra.map_apply_ι]
    unfold boxHochschildAction
    rw [ExteriorAlgebra.lift_ι_apply]
    rfl
  rw [hstep]
  simp only [boxHochschildGenOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.mulLeft_apply, map_add]
  congr 1
  · have hc := exteriorMap_contractLeft eP.symm.toLinearMap
      (liftFstDual (ev p.1)) (ExteriorAlgebra.map eP.toLinearMap x)
    have hcomp : (liftFstDual (ev p.1)).comp eP.symm.toLinearMap =
        (ev p.1).comp (PairBox.fstLM K Ω₁ Ω₂) := by
      apply LinearMap.ext; rintro ⟨f, f'⟩; rfl
    rw [hcomp] at hc
    have hinv : ExteriorAlgebra.map eP.symm.toLinearMap (ExteriorAlgebra.map eP.toLinearMap x) = x :=
      (exteriorAlgebraMapEquiv eP).left_inv x
    exact hc.trans (congrArg _ hinv)
  · change ExteriorAlgebra.map eP.symm.toLinearMap
        (ExteriorAlgebra.ι K (PairBox.inrLM K Ω₁ Ω₂ p.2) *
          ExteriorAlgebra.map eP.toLinearMap x) = _
    rw [map_mul, ExteriorAlgebra.map_apply_ι,
      show ExteriorAlgebra.map eP.symm.toLinearMap (ExteriorAlgebra.map eP.toLinearMap x) = x from
        (exteriorAlgebraMapEquiv eP).left_inv x]
    rfl

private theorem pairHochschildGenOp_eq_box {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module K T]
    [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) (p : T × Ω₂)
    (x : ExteriorAlgebra K (Ω₁ × Ω₂)) :
    pairHochschildGenOp ev p x =
      ExteriorAlgebra.map (PairBox.prodEquiv K Ω₁ Ω₂).symm.toLinearMap
        (boxHochschildGenOp ev ⟨p.1, p.2⟩
          (ExteriorAlgebra.map (PairBox.prodEquiv K Ω₁ Ω₂).toLinearMap x)) := by
  let eP := PairBox.prodEquiv K Ω₁ Ω₂
  unfold pairHochschildGenOp pairHochschildAction
  change LinearEquiv.conjAlgEquiv K (exteriorAlgebraMapEquiv eP).symm.toLinearEquiv
      (boxHochschildAction ev
        (ExteriorAlgebra.map (PairBox.prodEquiv K T Ω₂).toLinearMap (ExteriorAlgebra.ι K p))) x = _
  rw [LinearEquiv.conjAlgEquiv_apply, ExteriorAlgebra.map_apply_ι]
  unfold boxHochschildAction
  rw [ExteriorAlgebra.lift_ι_apply]
  rfl

public theorem pairHochschildGenOp_decompose {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module K T]
    [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) (p : T × Ω₂)
    (x : ExteriorAlgebra K (Ω₁ × Ω₂)) :
    pairHochschildGenOp ev p x =
      pairHochschildGenOp ev (p.1, (0 : Ω₂)) x +
        ExteriorAlgebra.ι K ((0 : Ω₁), p.2) * x := by
  have hp : p = (p.1, (0 : Ω₂)) + ((0 : T), p.2) := by
    ext
    · exact (add_zero p.1).symm
    · exact (zero_add p.2).symm
  conv_lhs => rw [hp, map_add, LinearMap.add_apply]
  congr 1
  rw [pairHochschildGenOp_eq_box]
  let eP := PairBox.prodEquiv K Ω₁ Ω₂
  simp only [boxHochschildGenOp, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.mulLeft_apply, map_zero, LinearMap.zero_comp, zero_add]
  change ExteriorAlgebra.map eP.symm.toLinearMap
      (ExteriorAlgebra.ι K (PairBox.inrLM K Ω₁ Ω₂ p.2) *
        ExteriorAlgebra.map eP.toLinearMap x) = _
  rw [map_mul, ExteriorAlgebra.map_apply_ι,
    show ExteriorAlgebra.map eP.symm.toLinearMap (ExteriorAlgebra.map eP.toLinearMap x) = x from
      (exteriorAlgebraMapEquiv eP).left_inv x]
  rfl

public theorem pairHochschildGenOp_fst_algebraMap {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module K T]
    [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) (t : T) (r : K) :
    pairHochschildGenOp ev (t, (0 : Ω₂))
        (algebraMap K (ExteriorAlgebra K (Ω₁ × Ω₂)) r) = 0 := by
  rw [pairHochschildGenOp_eq_box]
  simp only [AlgHom.commutes, boxHochschildGenOp, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, LinearMap.mulLeft_apply, map_zero, zero_mul, add_zero,
    CliffordAlgebra.contractLeft_algebraMap]

public theorem pairHochschildGenOp_fst_ι_mul {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module K T]
    [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁) (t : T) (m : Ω₁ × Ω₂)
    (x : ExteriorAlgebra K (Ω₁ × Ω₂)) :
    pairHochschildGenOp ev (t, (0 : Ω₂)) (ExteriorAlgebra.ι K m * x) =
      (ev t m.1) • x -
        ExteriorAlgebra.ι K m * pairHochschildGenOp ev (t, (0 : Ω₂)) x := by
  let eP := PairBox.prodEquiv K Ω₁ Ω₂
  have hx_inv :
      ExteriorAlgebra.map eP.symm.toLinearMap (ExteriorAlgebra.map eP.toLinearMap x) = x :=
    (exteriorAlgebraMapEquiv eP).left_inv x
  rw [pairHochschildGenOp_eq_box, pairHochschildGenOp_eq_box]
  simp only [boxHochschildGenOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.mulLeft_apply, map_zero, zero_mul, add_zero]
  rw [map_mul, ExteriorAlgebra.map_apply_ι]
  change ExteriorAlgebra.map eP.symm.toLinearMap
      (CliffordAlgebra.contractLeft ((ev t).comp (PairBox.fstLM K Ω₁ Ω₂))
        (CliffordAlgebra.ι _ (eP m) * ExteriorAlgebra.map eP.toLinearMap x)) = _
  rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, hx_inv, map_mul,
    ExteriorAlgebra.map_apply_ι]
  have hm : eP.symm.toLinearMap (eP m) = m := eP.left_inv m
  have hd : ((ev t).comp (PairBox.fstLM K Ω₁ Ω₂)) (eP m) = ev t m.1 := rfl
  rw [hm, hd]

/-- Functorial intertwining of `pairHochschildAction` along compatible linear maps on `T`, `Ω₁`,
and `Ω₂`. -/
public theorem pairHochschildAction_intertwines
    {T₁ Ω₁ Ω₂ T' Ω₁' Ω₂' : Type*}
    [AddCommGroup T₁] [Module K T₁] [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    [AddCommGroup T'] [Module K T'] [AddCommGroup Ω₁'] [Module K Ω₁']
    [AddCommGroup Ω₂'] [Module K Ω₂']
    (ev : T₁ →ₗ[K] Module.Dual K Ω₁) (ev' : T' →ₗ[K] Module.Dual K Ω₁')
    (fT : T₁ →ₗ[K] T') (f₁ : Ω₁ →ₗ[K] Ω₁') (f₂ : Ω₂ →ₗ[K] Ω₂')
    (hev : ∀ t w, ev' (fT t) (f₁ w) = ev t w)
    (u : ExteriorAlgebra K (T₁ × Ω₂)) :
    (ExteriorAlgebra.map (LinearMap.prodMap f₁ f₂)).toLinearMap.comp (pairHochschildAction ev u) =
      (pairHochschildAction ev' (ExteriorAlgebra.map (LinearMap.prodMap fT f₂) u)).comp
        (ExteriorAlgebra.map (LinearMap.prodMap f₁ f₂)).toLinearMap := by
  let φΩ : (Ω₁ × Ω₂) →ₗ[K] (Ω₁' × Ω₂') := LinearMap.prodMap f₁ f₂
  let φT : (T₁ × Ω₂) →ₗ[K] (T' × Ω₂') := LinearMap.prodMap fT f₂
  change (ExteriorAlgebra.map φΩ).toLinearMap.comp (pairHochschildAction ev u) =
    (pairHochschildAction ev' (ExteriorAlgebra.map φT u)).comp (ExteriorAlgebra.map φΩ).toLinearMap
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
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ExteriorAlgebra.map_apply_ι,
      pairHochschildAction_ι, pairHochschildGenOp_apply, map_add]
    congr 1
    · have hdual : (liftFstDual (ev' (fT p.1))).comp φΩ = liftFstDual (ev p.1) := by
        apply LinearMap.ext; intro q
        exact hev p.1 q.1
      have hφT : (φT p).1 = fT p.1 := rfl
      rw [hφT, ← hdual]
      exact exteriorMap_contractLeft φΩ _ x
    · rw [map_mul, ExteriorAlgebra.map_apply_ι]
      have hinr : φΩ ((0 : Ω₁), p.2) = ((0 : Ω₁'), (φT p).2) := by
        ext <;> simp [φΩ, φT]
      rw [hinr]

end PairHochschildAction

section CoordinateHochschildModel

variable (K : Type*) [CommRing K] (d : ℕ)

/-- Coordinate holomorphic `(1, 0)`-cotangent space `K^d`. -/
public abbrev CoordHolCotangent : Type _ := Fin d → K

/-- Coordinate antiholomorphic `(0, 1)`-cotangent space `K^d`. -/
public abbrev CoordAntiCotangent : Type _ := Fin d → K

/-- Coordinate degree-1 cotangent space `K^d × K^d`. -/
public abbrev CoordCotangentSpace : Type _ := CoordHolCotangent K d × CoordAntiCotangent K d

/-- Coordinate Dolbeault / Hodge exterior algebra `⋀^*_K (K^d × K^d)`. -/
public abbrev CoordDolbeaultCohomology : Type _ := ExteriorAlgebra K (CoordCotangentSpace K d)

/-- Coordinate degree-1 Hochschild polyvector space `(K^d)^* × K^d`. -/
public abbrev CoordHochschildGen : Type _ :=
  Module.Dual K (CoordHolCotangent K d) × CoordAntiCotangent K d

/-- Coordinate Hochschild polyvector exterior algebra `⋀^*_K ((K^d)^* × K^d)`. -/
public abbrev CoordHochschildPolyvectors : Type _ := ExteriorAlgebra K (CoordHochschildGen K d)

variable {K d}

/-- Degree-1 coordinate HKR generator operator on `CoordDolbeaultCohomology K d`. -/
@[expose]
public def coordHochschildGenOp :
    CoordHochschildGen K d →ₗ[K] Module.End K (CoordDolbeaultCohomology K d) :=
  pairHochschildGenOp
    (K := K) (T := Module.Dual K (CoordHolCotangent K d))
    (Ω₁ := CoordHolCotangent K d) (Ω₂ := CoordAntiCotangent K d)
    (LinearMap.id : Module.Dual K (CoordHolCotangent K d) →ₗ[K]
      Module.Dual K (CoordHolCotangent K d))

/-- Every degree-1 coordinate HKR generator squares to `0`. -/
public theorem coordHochschildGenOp_sq_zero (p : CoordHochschildGen K d) :
    coordHochschildGenOp p * coordHochschildGenOp p = 0 :=
  pairHochschildGenOp_sq_zero
    (K := K) (T := Module.Dual K (CoordHolCotangent K d))
    (Ω₁ := CoordHolCotangent K d) (Ω₂ := CoordAntiCotangent K d)
    LinearMap.id p

/-- Canonical coordinate HKR `K`-algebra action `HH^*(A) →ₐ[K] End_K(H^*(A))`. -/
@[expose]
public def coordHochschildAction :
    CoordHochschildPolyvectors K d →ₐ[K] Module.End K (CoordDolbeaultCohomology K d) :=
  pairHochschildAction
    (K := K) (T := Module.Dual K (CoordHolCotangent K d))
    (Ω₁ := CoordHolCotangent K d) (Ω₂ := CoordAntiCotangent K d)
    (LinearMap.id : Module.Dual K (CoordHolCotangent K d) →ₗ[K]
      Module.Dual K (CoordHolCotangent K d))

@[simp]
public theorem coordHochschildAction_ι (p : CoordHochschildGen K d) :
    coordHochschildAction (ExteriorAlgebra.ι K p) = coordHochschildGenOp p := by
  unfold coordHochschildAction coordHochschildGenOp
  exact pairHochschildAction_ι _ p

public theorem coordHochschildGenOp_apply (p : CoordHochschildGen K d)
    (x : CoordDolbeaultCohomology K d) :
    coordHochschildGenOp p x =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K (CoordCotangentSpace K d)))
          (liftFstDual p.1) x +
        ExteriorAlgebra.ι K ((0 : CoordHolCotangent K d), p.2) * x :=
  pairHochschildGenOp_apply _ p x

/-- Degree-`k` coordinate Hochschild contraction map `⋀[K]^k ((K^d)^* × K^d) →ₗ[K] H^*(A)`. -/
@[expose]
public def coordHochschildContraction (k : ℕ) (γ : CoordDolbeaultCohomology K d) :
    (⋀[K]^k (CoordHochschildGen K d)) →ₗ[K] CoordDolbeaultCohomology K d where
  toFun Ξ := coordHochschildAction (Ξ : CoordHochschildPolyvectors K d) γ
  map_add' Ξ₁ Ξ₂ := by
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' c Ξ := by
    simp only [SetLike.val_smul, AlgHom.map_smul_of_tower, LinearMap.smul_apply, RingHom.id_apply]

/-- Rank of degree-`k` coordinate Hochschild contraction into `γ`. -/
@[expose]
public def coordHochschildContractionRank (k : ℕ) (γ : CoordDolbeaultCohomology K d) : ℕ :=
  Module.finrank K (LinearMap.range (coordHochschildContraction (K := K) (d := d) k γ))

/-- Rank of degree-2 coordinate Hochschild contraction into `γ`. -/
public abbrev coordHochschildContractionRank2 (γ : CoordDolbeaultCohomology K d) : ℕ :=
  coordHochschildContractionRank 2 γ

end CoordinateHochschildModel

private theorem add_zero_mul_zero_aux {R : Type*} [Ring R] {y z : R} (hz : z = 0) (w' : R) :
    y + z * w' = y := by
  rw [hz, zero_mul, add_zero]

section PureTangentRestriction

variable (K : Type*) [CommRing K]

/-- Left `K`-algebra contraction action of `ExteriorAlgebra K (Module.Dual K V)` on
`ExteriorAlgebra K V` via `CliffordAlgebra.contractLeft`, where `(f₁ * f₂) • w = f₁ • (f₂ • w)`. -/
public def leftDualExteriorAction (V : Type*) [AddCommGroup V] [Module K V] :
    ExteriorAlgebra K (Module.Dual K V) →ₐ[K] Module.End K (ExteriorAlgebra K V) :=
  ExteriorAlgebra.lift K
    ⟨{ toFun := fun f => CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K V)) f
       map_add' := fun f₁ f₂ => LinearMap.ext fun x => by simp
       map_smul' := fun c f => LinearMap.ext fun x => by simp },
     fun f => LinearMap.ext fun x => CliffordAlgebra.contractLeft_contractLeft f x⟩

@[simp]
public theorem leftDualExteriorAction_ι (V : Type*) [AddCommGroup V] [Module K V]
    (f : Module.Dual K V) (w : ExteriorAlgebra K V) :
    leftDualExteriorAction K V (ExteriorAlgebra.ι K f) w =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K V)) f w := by
  unfold leftDualExteriorAction
  rw [ExteriorAlgebra.lift_ι_apply]
  rfl

/-- **Pure-tangent restriction of `pairHochschildAction`**:
along the first-factor inclusions `LinearMap.inl` on both polyvectors `T ↪ T × Ω₂` and forms
`Ω₁ ↪ Ω₁ × Ω₂`, `pairHochschildAction ev` coincides with `leftDualExteriorAction K Ω₁` pushed
forward along `ExteriorAlgebra.map ev`. -/
public theorem pairHochschildAction_inl_inl
    {T Ω₁ Ω₂ : Type*} [AddCommGroup T] [Module K T]
    [AddCommGroup Ω₁] [Module K Ω₁] [AddCommGroup Ω₂] [Module K Ω₂]
    (ev : T →ₗ[K] Module.Dual K Ω₁)
    (u : ExteriorAlgebra K T) (w : ExteriorAlgebra K Ω₁) :
    pairHochschildAction ev
        (ExteriorAlgebra.map (LinearMap.inl K T Ω₂) u)
        (ExteriorAlgebra.map (LinearMap.inl K Ω₁ Ω₂) w) =
      ExteriorAlgebra.map (LinearMap.inl K Ω₁ Ω₂)
        (leftDualExteriorAction K Ω₁ (ExteriorAlgebra.map ev u) w) := by
  induction u using ExteriorAlgebra.induction generalizing w with
  | algebraMap r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, ih₁ w, ih₂ w]
  | mul u₁ u₂ ih₁ ih₂ =>
    simp only [map_mul, Module.End.mul_apply]
    rw [ih₂ w, ih₁ (leftDualExteriorAction K Ω₁ (ExteriorAlgebra.map ev u₂) w)]
  | ι t =>
    rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, pairHochschildAction_ι,
      pairHochschildGenOp_apply, leftDualExteriorAction_ι]
    simp only [LinearMap.inl_apply]
    have hzero : ExteriorAlgebra.ι K ((0 : Ω₁), (0 : Ω₂)) = 0 := by
      have hz : ((0 : Ω₁), (0 : Ω₂)) = 0 := rfl
      rw [hz, map_zero]
    have hcomp : (liftFstDual (ev t)).comp (LinearMap.inl K Ω₁ Ω₂) = ev t := by
      ext x; rfl
    rw [← exteriorMap_contractLeft (LinearMap.inl K Ω₁ Ω₂) (liftFstDual (ev t)) w, hcomp]
    exact add_zero_mul_zero_aux hzero _

end PureTangentRestriction

end
end TruthMines.Core.Geometry.Hodge
