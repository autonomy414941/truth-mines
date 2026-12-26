/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TensorialHodgeRiemannCharacterization.Constructions
public import TruthMines.Results.TensorialHodgeRiemannCharacterization.TensorProduct
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Order.Compact

/-!
# Elementary Proof of Cattani's Hyperplane-Section Kähler Descent Theorem

This module proves graded isomorphism invariance of `IsOpenConvexCone` and `SatisfiesKahlerPackage`
and establishes an elementary, differential-equation-free proof of Cattani's hyperplane-section
Kähler descent theorem (the descent step for Problem 5.1 in Macias Marques,
McDaniel, Seceleanu and Watanabe, arXiv:2208.05653v4): if `(X, KX)` satisfies the single-polarization Kähler
package (`HL` and `HR`) on an open convex cone `KX` and `L₀ ∈ KX`, then every hyperplane section
`(C, KC)` satisfying `IsHyperplaneCutGPDA X KX L₀ C KC` also satisfies `IsOpenConvexCone KC` and
`SatisfiesKahlerPackage C KC`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TensorialHodgeRiemannCharacterization

open scoped BigOperators TensorProduct

section GPDAIso

/-- A cone-preserving graded Poincaré duality algebra isomorphism between `(A, KA)` and `(B, KB)`. -/
def GPDAIso {m : ℕ}
    (A : GradedPoincareDualityAlgebra m) (KA : Set (A.piece 1))
    (B : GradedPoincareDualityAlgebra m) (KB : Set (B.piece 1)) : Prop :=
  ∃ e : A.Carrier ≃ₐ[ℝ] B.Carrier,
    (∀ k : ℕ, B.piece k = (A.piece k).map e.toLinearMap) ∧
    (∀ x : A.Carrier, B.deg (e x) = A.deg x) ∧
    KB = {z : B.piece 1 | ∃ x ∈ KA, (z : B.Carrier) = e (x : A.Carrier)}

theorem GPDAIso.isOpenConvexCone {m : ℕ}
    {A : GradedPoincareDualityAlgebra m} {KA : Set (A.piece 1)}
    {B : GradedPoincareDualityAlgebra m} {KB : Set (B.piece 1)}
    (hIso : GPDAIso A KA B KB) (hCone : IsOpenConvexCone KA) :
    IsOpenConvexCone KB := by
  rcases hIso with ⟨e, hpiece, _, hKB⟩
  let f : A.piece 1 →ₗ[ℝ] B.piece 1 :=
    { toFun := fun x => ⟨e x.1, by rw [hpiece 1]; exact ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => by ext; exact map_add e x.1 y.1
      map_smul' := fun c x => by ext; exact map_smul e c x.1 }
  have hfsurj : Function.Surjective f := by
    intro y
    have hy : (y : B.Carrier) ∈ (A.piece 1).map e.toLinearMap := by
      rw [← hpiece 1]; exact y.2
    rcases hy with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hEq : KB = f '' KA := by
    ext y
    rw [hKB]
    constructor
    · rintro ⟨x, hx, hyx⟩
      exact ⟨x, hx, Subtype.ext hyx.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [hEq]
  exact isOpenConvexCone_map_surjective f hfsurj hCone

theorem GPDAIso.satisfiesHardLefschetz {m : ℕ}
    {A : GradedPoincareDualityAlgebra m} {KA : Set (A.piece 1)}
    {B : GradedPoincareDualityAlgebra m} {KB : Set (B.piece 1)}
    (hIso : GPDAIso A KA B KB) (hHL : SatisfiesHardLefschetz A KA) :
    SatisfiesHardLefschetz B KB := by
  rcases hIso with ⟨e, hpiece, _, hKB⟩
  intro k hk L' hL'
  rw [hKB] at hL'
  rcases hL' with ⟨L, hL, hLL'⟩
  have hMult := hHL k hk L hL
  have hPmem : (L' : B.Carrier) ^ (m - 2 * k) ∈ B.piece (m - 2 * k) :=
    pow_mem_piece_one B L'.2 (m - 2 * k)
  rw [isLefschetzMultiplier_iff_inj B hk hPmem]
  intro y hy hpy
  have hy' : y ∈ (A.piece k).map e.toLinearMap := by rwa [← hpiece k]
  rcases hy' with ⟨x, hx, rfl⟩
  have hmap : e ((L : A.Carrier) ^ (m - 2 * k) * x) = 0 := by
    rw [map_mul, map_pow, ← hLL']
    exact hpy
  have hzero : (L : A.Carrier) ^ (m - 2 * k) * x = 0 :=
    e.injective (by simpa using hmap)
  have hx0 : x = 0 := hMult.2.1 x hx hzero
  simp [hx0]

theorem GPDAIso.satisfiesHodgeRiemann {m : ℕ}
    {A : GradedPoincareDualityAlgebra m} {KA : Set (A.piece 1)}
    {B : GradedPoincareDualityAlgebra m} {KB : Set (B.piece 1)}
    (hIso : GPDAIso A KA B KB) (hHR : SatisfiesHodgeRiemann A KA) :
    SatisfiesHodgeRiemann B KB := by
  rcases hIso with ⟨e, hpiece, hdeg, hKB⟩
  intro k hk L' hL' z' hz' hz'ne hprim'
  rw [hKB] at hL'
  rcases hL' with ⟨L, hL, hLL'⟩
  have hz'' : z' ∈ (A.piece k).map e.toLinearMap := by rwa [← hpiece k]
  rcases hz'' with ⟨z, hz, rfl⟩
  have hzne : z ≠ 0 := by
    intro h0
    apply hz'ne
    simp [h0]
  have hprim : (L : A.Carrier) ^ (m - 2 * k + 1) * z = 0 := by
    apply e.injective
    rw [map_zero, map_mul, map_pow, ← hLL']
    exact hprim'
  have hpos := hHR k hk L hL z hz hzne hprim
  have heq : B.deg ((L' : B.Carrier) ^ (m - 2 * k) * e.toLinearMap z * e.toLinearMap z) =
      A.deg ((L : A.Carrier) ^ (m - 2 * k) * z * z) := by
    change B.deg ((L' : B.Carrier) ^ (m - 2 * k) * e z * e z) = _
    rw [hLL', ← map_pow, ← map_mul, ← map_mul, hdeg]
  rwa [heq]

theorem GPDAIso.satisfiesKahlerPackage {m : ℕ}
    {A : GradedPoincareDualityAlgebra m} {KA : Set (A.piece 1)}
    {B : GradedPoincareDualityAlgebra m} {KB : Set (B.piece 1)}
    (hIso : GPDAIso A KA B KB) (hKP : SatisfiesKahlerPackage A KA) :
    SatisfiesKahlerPackage B KB :=
  ⟨hIso.satisfiesHardLefschetz hKP.1, hIso.satisfiesHodgeRiemann hKP.2⟩

/-- Any `(C, KC)` satisfying `IsTensorProductGPDA A KA B KB C KC` is `GPDAIso` to
`(tensorGPDA A B, tensorCone A B KA KB)`. -/
theorem gpdaIso_of_isTensorProduct {m n : ℕ}
    (A : GradedPoincareDualityAlgebra m) (KA : Set (A.piece 1))
    (B : GradedPoincareDualityAlgebra n) (KB : Set (B.piece 1))
    (C : GradedPoincareDualityAlgebra (m + n)) (KC : Set (C.piece 1))
    (hTen : IsTensorProductGPDA A KA B KB C KC) :
    GPDAIso (tensorGPDA A B) (tensorCone A B KA KB) C KC := by
  rcases hTen with ⟨e, hpiece, hdeg, hKC⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · intro k
    rw [hpiece k]
    change Submodule.span ℝ _ = (Submodule.span ℝ (tensorGenSet A B k)).map e.toLinearMap
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨i, j, x, y, hij, hx, hy, rfl⟩
      exact ⟨x ⊗ₜ[ℝ] y, ⟨i, j, x, y, hij, hx, hy, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨i, j, x, y, hij, hx, hy, rfl⟩, rfl⟩
      exact ⟨i, j, x, y, hij, hx, hy, rfl⟩
  · intro z
    refine TensorProduct.inductionOn (motive := fun w => C.deg (e w) = tensorDeg A B w)
      z ?_ ?_
    · intro x y
      rw [hdeg, tensorDeg_tmul]
    · intro u v hu hv
      rw [map_add e, map_add C.deg, map_add (tensorDeg A B), hu, hv]
  · ext z
    rw [hKC]
    constructor
    · rintro ⟨x, hx, y, hy, hzx⟩
      have hmem1 : (x : A.Carrier) ⊗ₜ[ℝ] (1 : B.Carrier) ∈ tensorPiece A B 1 := by
        simpa using tmul_mem_tensorPiece A B x.2 (one_mem_piece_zero B)
      have hmem2 : (1 : A.Carrier) ⊗ₜ[ℝ] (y : B.Carrier) ∈ tensorPiece A B 1 := by
        simpa using tmul_mem_tensorPiece A B (one_mem_piece_zero A) y.2
      have hsum : (x : A.Carrier) ⊗ₜ[ℝ] (1 : B.Carrier) + (1 : A.Carrier) ⊗ₜ[ℝ] (y : B.Carrier) ∈
          (tensorGPDA A B).piece 1 := Submodule.add_mem (tensorPiece A B 1) hmem1 hmem2
      exact ⟨⟨_, hsum⟩, ⟨x, hx, y, hy, rfl⟩, hzx⟩
    · rintro ⟨w, ⟨x, hx, y, hy, hwx⟩, hzw⟩
      exact ⟨x, hx, y, hy, hzw.trans (congrArg e hwx)⟩

end GPDAIso

section PosDefUpgrade

/-- A symmetric, positive-semidefinite, nondegenerate `ℝ`-bilinear form is strictly positive
definite on all nonzero vectors. -/
theorem pos_of_psd_nondeg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ u v : V, B u v = B v u)
    (hpsd : ∀ u : V, 0 ≤ B u u)
    (hnondeg : ∀ u : V, (∀ v : V, B u v = 0) → u = 0)
    (u : V) (hu : u ≠ 0) :
    0 < B u u := by
  by_contra hnot
  have hu0 : B u u = 0 := le_antisymm (not_lt.mp hnot) (hpsd u)
  apply hu
  refine hnondeg u fun v => ?_
  have hden : 0 < B v v + 1 := by linarith [hpsd v]
  let t : ℝ := -(B u v) / (B v v + 1)
  have hexp : B (u + t • v) (u + t • v) = B u u + 2 * t * B u v + t ^ 2 * B v v := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hsym v u]
    ring
  have hineq : 0 ≤ 2 * t * B u v + t ^ 2 * (B v v + 1) := by
    have h0 := hpsd (u + t • v)
    rw [hexp, hu0, zero_add] at h0
    have hle : t ^ 2 * B v v ≤ t ^ 2 * (B v v + 1) := by
      nlinarith [sq_nonneg t]
    linarith
  have hcalc : 2 * t * B u v + t ^ 2 * (B v v + 1) = -((B u v) ^ 2) / (B v v + 1) := by
    dsimp [t]
    field_simp [ne_of_gt hden]
    ring
  rw [hcalc] at hineq
  have hsq_le : (B u v) ^ 2 ≤ 0 := by
    have hmul := mul_nonneg hineq (le_of_lt hden)
    have hsimp : -((B u v) ^ 2) / (B v v + 1) * (B v v + 1) = -((B u v) ^ 2) :=
      div_mul_cancel₀ (-((B u v) ^ 2)) (ne_of_gt hden)
    rw [hsimp] at hmul
    linarith
  exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg (B u v)))

end PosDefUpgrade

section CattaniHyperplaneDescent

/-- Canonical `Fin`-indexed `ℝ`-basis on `C.piece k`. -/
noncomputable def finBasisPiece {m : ℕ} (C : GradedPoincareDualityAlgebra m) (k : ℕ) :
    Module.Basis (Fin (Module.finrank ℝ (C.piece k))) ℝ (C.piece k) := by
  classical
  let b := Module.Basis.ofVectorSpace ℝ (C.piece k)
  exact b.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm)

/-- Reindexed basis on `C.piece (m - k)` over `Fin (Module.finrank ℝ (C.piece k))` when `k ≤ m`. -/
noncomputable def finBasisTarget {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    (k : ℕ) (hk : k ≤ m) :
    Module.Basis (Fin (Module.finrank ℝ (C.piece k))) ℝ (C.piece (m - k)) :=
  (finBasisPiece C (m - k)).reindex (finCongr (finrank_piece_symm C hk).symm)

/-- Homogeneous degree-`r` projection `C.Carrier →ₗ[ℝ] C.piece r`. -/
noncomputable def projPiece {m : ℕ} (C : GradedPoincareDualityAlgebra m) (r : ℕ) :
    C.Carrier →ₗ[ℝ] C.piece r :=
  (DirectSum.component ℝ ℕ (fun i => C.piece i) r).comp
    (DirectSum.decomposeLinearEquiv C.piece).toLinearMap

theorem projPiece_of_mem {m : ℕ} (C : GradedPoincareDualityAlgebra m) (r : ℕ)
    {x : C.Carrier} (hx : x ∈ C.piece r) :
    projPiece C r x = ⟨x, hx⟩ := by
  change DirectSum.decompose C.piece x r = ⟨x, hx⟩
  exact Subtype.ext (DirectSum.decompose_of_mem_same C.piece hx)

/-- Linear map `C.piece k →ₗ[ℝ] C.piece (m - k)` given by multiplication by
`P ∈ C.piece (m - 2 * k)`. -/
def mulPieceMap {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk : 2 * k ≤ m) (P : C.Carrier) (hP : P ∈ C.piece (m - 2 * k)) :
    C.piece k →ₗ[ℝ] C.piece (m - k) where
  toFun x := ⟨P * x.1, by
    have hmul := SetLike.mul_mem_graded hP x.2
    have hdeg : m - 2 * k + k = m - k := by omega
    rwa [hdeg] at hmul⟩
  map_add' x y := by ext; exact mul_add P x.1 y.1
  map_smul' c x := by ext; exact mul_smul_comm c P x.1

/-- Square matrix representation of `mulPieceMap C hk P hP`. -/
noncomputable def mulPieceMatrix {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk : 2 * k ≤ m) (P : C.Carrier) (hP : P ∈ C.piece (m - 2 * k)) :
    Matrix (Fin (Module.finrank ℝ (C.piece k))) (Fin (Module.finrank ℝ (C.piece k))) ℝ :=
  LinearMap.toMatrix (finBasisPiece C k) (finBasisTarget C k (by omega))
    (mulPieceMap C hk P hP)

theorem isLefschetzMultiplier_iff_det_ne_zero {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk : 2 * k ≤ m) (P : C.Carrier) (hP : P ∈ C.piece (m - 2 * k)) :
    IsLefschetzMultiplier C k P ↔ (mulPieceMatrix C hk P hP).det ≠ 0 := by
  classical
  let b1 := finBasisPiece C k
  let b2 := finBasisTarget C k (by omega)
  let f := mulPieceMap C hk P hP
  let A := mulPieceMatrix C hk P hP
  constructor
  · intro hMult
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        have hsub : P * (x.1 - y.1) = 0 := by
          have hv : P * x.1 = P * y.1 := congrArg Subtype.val hxy
          rw [mul_sub, hv, sub_self]
        ext
        exact sub_eq_zero.mp (hMult.2.1 (x.1 - y.1) (Submodule.sub_mem _ x.2 y.2) hsub)
      · intro y
        rcases hMult.2.2 y.1 y.2 with ⟨x, hx, hxy⟩
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    let e : C.piece k ≃ₗ[ℝ] C.piece (m - k) := LinearEquiv.ofBijective f hbij
    let B := LinearMap.toMatrix b2 b1 e.symm.toLinearMap
    have hBA : B * A = 1 := by
      change LinearMap.toMatrix b2 b1 e.symm.toLinearMap * LinearMap.toMatrix b1 b2 f = 1
      rw [← LinearMap.toMatrix_comp]
      have hcomp : e.symm.toLinearMap.comp f = LinearMap.id := by
        ext x
        exact congrArg Subtype.val (e.symm_apply_apply x)
      rw [hcomp, LinearMap.toMatrix_id]
    have hdet : B.det * A.det = 1 := by
      rw [← Matrix.det_mul, hBA, Matrix.det_one]
    intro h0
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  · intro hdet
    rw [isLefschetzMultiplier_iff_inj C hk hP]
    intro x hx hPx
    have hfx : f ⟨x, hx⟩ = 0 := Subtype.ext hPx
    let v : Fin (Module.finrank ℝ (C.piece k)) → ℝ := b1.equivFun ⟨x, hx⟩
    have hAv : A.mulVec v = 0 := by
      have h1 := LinearMap.toMatrix_mulVec_repr b1 b2 f ⟨x, hx⟩
      change A.mulVec (b1.equivFun ⟨x, hx⟩) = b2.equivFun (f ⟨x, hx⟩) at h1
      change A.mulVec v = 0
      rw [h1, hfx, map_zero]
    have hadj : (A.adjugate * A).mulVec v = 0 := by
      rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    have hv0 : v = 0 := (smul_eq_zero.mp hadj).resolve_left hdet
    have hx_sub : (⟨x, hx⟩ : C.piece k) = 0 := by
      apply b1.equivFun.injective
      rw [map_zero]
      exact hv0
    exact congrArg Subtype.val hx_sub

/-- Continuity of `det` and `adjugate` for any matrix with continuous `ℝ`-valued entries. -/
theorem continuous_det_of_entries {X : Type*} [TopologicalSpace X] {d : ℕ}
    (M : X → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ i j : Fin d, Continuous fun x => M x i j) :
    Continuous fun x => (M x).det := by
  classical
  have hform : (fun x => (M x).det) = fun x =>
      ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hform]
  refine continuous_finsetSum _ fun σ _ => ?_
  exact continuous_const.mul (continuous_finsetProd _ fun i _ => hM (σ i) i)

theorem continuous_adjugate_entry_of_entries {X : Type*} [TopologicalSpace X] {d : ℕ}
    (M : X → Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ i j : Fin d, Continuous fun x => M x i j) (i j : Fin d) :
    Continuous fun x => (M x).adjugate i j := by
  classical
  have hform : (fun x => (M x).adjugate i j) = fun x =>
      (Matrix.updateRow (M x) j (Pi.single i 1)).det := by
    funext x
    rw [Matrix.adjugate_apply]
  rw [hform]
  refine continuous_det_of_entries _ fun r c => ?_
  by_cases hrj : r = j
  · subst hrj
    simp only [Matrix.updateRow_self]
    exact continuous_const
  · simp only [Matrix.updateRow_ne hrj]
    exact hM r c

theorem continuous_mulPieceMatrix_entry {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk : 2 * k ≤ m)
    (M₀ M₁ : C.piece 1) (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (i j : Fin (Module.finrank ℝ (C.piece k))) :
    Continuous fun t =>
      mulPieceMatrix C hk
        ((a t • (M₀ : C.Carrier) + b t • (M₁ : C.Carrier)) ^ (m - 2 * k))
        (pow_mem_piece_one C
          (Submodule.add_mem _ (Submodule.smul_mem _ _ M₀.2) (Submodule.smul_mem _ _ M₁.2))
          (m - 2 * k))
        i j := by
  let _ : TopologicalSpace C.Carrier := moduleTopology ℝ C.Carrier
  have _ : IsModuleTopology ℝ C.Carrier := ⟨rfl⟩
  have _ : ContinuousAdd C.Carrier := ModuleTopology.continuousAdd ℝ C.Carrier
  have _ : ContinuousSMul ℝ C.Carrier := ModuleTopology.continuousSMul ℝ C.Carrier
  have _ : IsTopologicalRing C.Carrier := IsModuleTopology.isTopologicalRing ℝ C.Carrier
  let φ : C.Carrier →ₗ[ℝ] ℝ :=
    ((finBasisTarget C k (by omega)).coord i).comp (projPiece C (m - k))
  have hφ : Continuous φ := IsModuleTopology.continuous_of_linearMap φ
  let γ : ℝ → C.Carrier := fun t => a t • (M₀ : C.Carrier) + b t • (M₁ : C.Carrier)
  have hγ : Continuous γ :=
    (ha.smul continuous_const).add (hb.smul continuous_const)
  let bj : C.Carrier := (finBasisPiece C k j : C.Carrier)
  have hEq : (fun t =>
      mulPieceMatrix C hk ((γ t) ^ (m - 2 * k))
        (pow_mem_piece_one C
          (Submodule.add_mem _ (Submodule.smul_mem _ _ M₀.2) (Submodule.smul_mem _ _ M₁.2))
          (m - 2 * k))
        i j) = fun t => φ (((γ t) ^ (m - 2 * k)) * bj) := by
    funext t
    have hmem : (γ t) ^ (m - 2 * k) * bj ∈ C.piece (m - k) :=
      (mulPieceMap C hk ((γ t) ^ (m - 2 * k))
        (pow_mem_piece_one C
          (Submodule.add_mem _ (Submodule.smul_mem _ _ M₀.2) (Submodule.smul_mem _ _ M₁.2))
          (m - 2 * k))
        (finBasisPiece C k j)).2
    change (LinearMap.toMatrix (finBasisPiece C k) (finBasisTarget C k (by omega))
      (mulPieceMap C hk ((γ t) ^ (m - 2 * k)) _)) i j =
      (finBasisTarget C k (by omega)).coord i (projPiece C (m - k) (((γ t) ^ (m - 2 * k)) * bj))
    rw [LinearMap.toMatrix_apply, projPiece_of_mem C (m - k) hmem, Module.Basis.coord_apply]
    rfl
  rw [hEq]
  exact hφ.comp ((hγ.pow (m - 2 * k)).mul continuous_const)

/-- Proof-independent degree-`k` Lefschetz determinant of `M : C.piece 1` (equal to `1` for
`2 * k > m`), eliminating dependent-proof congruence overhead during homotopy arguments. -/
noncomputable def lefschetzDet {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    (k : ℕ) (M : C.piece 1) : ℝ :=
  if hk : 2 * k ≤ m then
    (mulPieceMatrix C hk ((M : C.Carrier) ^ (m - 2 * k))
      (pow_mem_piece_one C M.2 (m - 2 * k))).det
  else 1

theorem isLefschetzMultiplier_iff_lefschetzDet_ne_zero {m : ℕ}
    (C : GradedPoincareDualityAlgebra m) {k : ℕ} (hk : 2 * k ≤ m) (M : C.piece 1) :
    IsLefschetzMultiplier C k ((M : C.Carrier) ^ (m - 2 * k)) ↔ lefschetzDet C k M ≠ 0 := by
  unfold lefschetzDet
  simp only [hk, ↓reduceDIte]
  exact isLefschetzMultiplier_iff_det_ne_zero C hk ((M : C.Carrier) ^ (m - 2 * k))
    (pow_mem_piece_one C M.2 (m - 2 * k))

theorem satisfiesHardLefschetz_singleton_iff_prod_lefschetzDet_ne_zero {m : ℕ}
    (C : GradedPoincareDualityAlgebra m) (M : C.piece 1) :
    SatisfiesHardLefschetz C {M} ↔
      (∏ k ∈ Finset.range (m + 1), lefschetzDet C k M) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro hHL k _
    by_cases hk : 2 * k ≤ m
    · exact (isLefschetzMultiplier_iff_lefschetzDet_ne_zero C hk M).mp
        (hHL k hk M (Set.mem_singleton M))
    · unfold lefschetzDet
      simp only [hk, ↓reduceDIte]
      exact one_ne_zero
  · intro hprod k hk M' hM'
    rw [Set.mem_singleton_iff] at hM'
    rw [hM']
    have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    exact (isLefschetzMultiplier_iff_lefschetzDet_ne_zero C hk M).mpr (hprod k hmem)

theorem continuous_lefschetzDet_line {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    (k : ℕ) (M₀ M₁ : C.piece 1) (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun t => lefschetzDet C k (a t • M₀ + b t • M₁) := by
  unfold lefschetzDet
  by_cases hk : 2 * k ≤ m
  · simp only [hk, ↓reduceDIte]
    exact continuous_det_of_entries _ fun i j =>
      continuous_mulPieceMatrix_entry C hk M₀ M₁ a b ha hb i j
  · simp only [hk, ↓reduceDIte]
    exact continuous_const

/-- Explicit adjugate inverse `C.piece (m - k) →ₗ[ℝ] C.piece k` of `mulPieceMap C hk P hP`. -/
noncomputable def invMulPieceMap {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk : 2 * k ≤ m) (P : C.Carrier) (hP : P ∈ C.piece (m - 2 * k)) :
    C.piece (m - k) →ₗ[ℝ] C.piece k := by
  classical
  let A := mulPieceMatrix C hk P hP
  exact Matrix.toLin (finBasisTarget C k (by omega)) (finBasisPiece C k)
    (A.det⁻¹ • A.adjugate)

theorem invMulPieceMap_val_eq {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk : 2 * k ≤ m) (P : C.Carrier) (hP : P ∈ C.piece (m - 2 * k))
    (y : C.piece (m - k)) :
    (invMulPieceMap C hk P hP y : C.Carrier) =
      (mulPieceMatrix C hk P hP).det⁻¹ •
        ∑ a, (∑ b, (mulPieceMatrix C hk P hP).adjugate a b *
          (finBasisTarget C k (by omega)).equivFun y b) •
          ((finBasisPiece C k a : C.piece k) : C.Carrier) := by
  classical
  let bk := finBasisPiece C k
  let bt := finBasisTarget C k (by omega)
  let M := mulPieceMatrix C hk P hP
  change ((Matrix.toLin bt bk (M.det⁻¹ • M.adjugate) y : C.piece k) : C.Carrier) =
    M.det⁻¹ • ∑ a, (∑ b, M.adjugate a b * bt.equivFun y b) • ((bk a : C.piece k) : C.Carrier)
  rw [Matrix.toLin_apply]
  have hsum : ((∑ j, (M.det⁻¹ • M.adjugate).mulVec (bt.repr y) j • bk j : C.piece k) : C.Carrier) =
      ∑ j, ((M.det⁻¹ • M.adjugate).mulVec (bt.repr y) j) • ((bk j : C.piece k) : C.Carrier) := by
    rw [Submodule.coe_sum]
    rfl
  rw [hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mulVec]
  change (M.det⁻¹ * M.adjugate.mulVec (bt.repr y) a) • ((bk a : C.piece k) : C.Carrier) = _
  rw [← smul_smul]
  rfl

theorem mul_invMulPieceMap {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk : 2 * k ≤ m) (P : C.Carrier) (hP : P ∈ C.piece (m - 2 * k))
    (hMult : IsLefschetzMultiplier C k P) (y : C.piece (m - k)) :
    P * (invMulPieceMap C hk P hP y : C.Carrier) = (y : C.Carrier) := by
  classical
  have hdet : (mulPieceMatrix C hk P hP).det ≠ 0 :=
    (isLefschetzMultiplier_iff_det_ne_zero C hk P hP).mp hMult
  let b1 := finBasisPiece C k
  let b2 := finBasisTarget C k (by omega)
  let A := mulPieceMatrix C hk P hP
  have hcomp : (mulPieceMap C hk P hP).comp (invMulPieceMap C hk P hP) = LinearMap.id := by
    apply (LinearMap.toMatrix b2 b2).injective
    rw [LinearMap.toMatrix_comp b2 b1 b2, LinearMap.toMatrix_id]
    change A * LinearMap.toMatrix b2 b1 (Matrix.toLin b2 b1 (A.det⁻¹ • A.adjugate)) = 1
    rw [LinearMap.toMatrix_toLin, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      inv_mul_cancel₀ hdet, one_smul]
  have hy : mulPieceMap C hk P hP (invMulPieceMap C hk P hP y) = y :=
    LinearMap.congr_fun hcomp y
  exact congrArg Subtype.val hy

/-- Compactness of the `ℓ¹`-unit sphere `{w : Fin d → ℝ | ∑ i, |w i| = 1}`. -/
theorem isCompact_l1Sphere (d : ℕ) :
    IsCompact {w : Fin d → ℝ | ∑ i : Fin d, |w i| = 1} := by
  let cube : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hcube : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : {w : Fin d → ℝ | ∑ i : Fin d, |w i| = 1} ⊆ cube := by
    intro w hw i _
    have hle : |w i| ≤ ∑ j : Fin d, |w j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
    rw [hw] at hle
    exact abs_le.mp hle
  have hclosed : IsClosed {w : Fin d → ℝ | ∑ i : Fin d, |w i| = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).abs) continuous_const
  exact hcube.of_isClosed_subset hclosed hsub

/-- Positive scalar multiplication preserves `SatisfiesHardLefschetz` and `SatisfiesHodgeRiemann`
at a single polarization. -/
theorem kahler_smul_pos {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    (M : C.piece 1) {c : ℝ} (hc : 0 < c)
    (hHL : SatisfiesHardLefschetz C {M})
    (hHR : SatisfiesHodgeRiemann C {M}) :
    SatisfiesHardLefschetz C {c • M} ∧ SatisfiesHodgeRiemann C {c • M} := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro k hk M' hM'
    rw [Set.mem_singleton_iff] at hM'
    subst hM'
    have hPmem : ((c • M : C.piece 1) : C.Carrier) ^ (m - 2 * k) ∈ C.piece (m - 2 * k) :=
      pow_mem_piece_one C (c • M).2 (m - 2 * k)
    rw [isLefschetzMultiplier_iff_inj C hk hPmem]
    intro x hx hmul
    have hrw : ((c • M : C.piece 1) : C.Carrier) ^ (m - 2 * k) * x =
        (c ^ (m - 2 * k)) • ((M : C.Carrier) ^ (m - 2 * k) * x) := by
      change (c • (M : C.Carrier)) ^ (m - 2 * k) * x = _
      rw [smul_pow, smul_mul_assoc]
    rw [hrw] at hmul
    have h0 : (M : C.Carrier) ^ (m - 2 * k) * x = 0 :=
      (smul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hc_ne)
    exact (hHL k hk M (Set.mem_singleton M)).2.1 x hx h0
  · intro k hk M' hM' z hz hzne hprim
    rw [Set.mem_singleton_iff] at hM'
    subst hM'
    have hprim_M : (M : C.Carrier) ^ (m - 2 * k + 1) * z = 0 := by
      have hrw : ((c • M : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) * z =
          (c ^ (m - 2 * k + 1)) • ((M : C.Carrier) ^ (m - 2 * k + 1) * z) := by
        change (c • (M : C.Carrier)) ^ (m - 2 * k + 1) * z = _
        rw [smul_pow, smul_mul_assoc]
      rw [hrw] at hprim
      exact (smul_eq_zero.mp hprim).resolve_left (pow_ne_zero _ hc_ne)
    have hpos := hHR k hk M (Set.mem_singleton M) z hz hzne hprim_M
    have hdeg_rw : (-1 : ℝ) ^ k *
        C.deg (((c • M : C.piece 1) : C.Carrier) ^ (m - 2 * k) * z * z) =
        c ^ (m - 2 * k) * ((-1 : ℝ) ^ k * C.deg ((M : C.Carrier) ^ (m - 2 * k) * z * z)) := by
      change (-1 : ℝ) ^ k * C.deg ((c • (M : C.Carrier)) ^ (m - 2 * k) * z * z) = _
      rw [smul_pow, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]
      ring
    rw [hdeg_rw]
    exact mul_pos (pow_pos hc _) hpos

/-- Homogeneous first-order Taylor remainder for `(a + η • b) ^ r * u` (`r ≥ 1`) in a graded
Poincaré duality `ℝ`-algebra, with continuous remainder `tail : ℝ → C.piece (r + k)`. -/
theorem exists_add_smul_pow_tail {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {a b : C.Carrier} (ha : a ∈ C.piece 1) (hb : b ∈ C.piece 1)
    {k : ℕ} {u : C.Carrier} (hu : u ∈ C.piece k) :
    ∀ (r : ℕ), 1 ≤ r →
      ∃ tail : ℝ → C.piece (r + k),
        (@Continuous ℝ C.Carrier _ (moduleTopology ℝ C.Carrier) fun η => (tail η : C.Carrier)) ∧
        ∀ η : ℝ,
          (a + η • b) ^ r * u =
            a ^ r * u + (η * (r : ℝ)) • (b * a ^ (r - 1) * u) + (η ^ 2) • (tail η : C.Carrier) := by
  let _ : TopologicalSpace C.Carrier := moduleTopology ℝ C.Carrier
  have _ : IsModuleTopology ℝ C.Carrier := ⟨rfl⟩
  have _ : ContinuousAdd C.Carrier := ModuleTopology.continuousAdd ℝ C.Carrier
  have _ : ContinuousSMul ℝ C.Carrier := ModuleTopology.continuousSMul ℝ C.Carrier
  have _ : IsTopologicalRing C.Carrier := IsModuleTopology.isTopologicalRing ℝ C.Carrier
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨fun _ => 0, continuous_const, fun η => ?_⟩
      simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, mul_one, Nat.cast_one,
        Submodule.coe_zero, smul_zero, add_zero, add_mul, smul_mul_assoc]
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      rcases ih hr1 with ⟨tail0, hcont0, hform0⟩
      have hba_mem : b * b * a ^ (r - 1) * u ∈ C.piece (r + 1 + k) := by
        have hm1 := SetLike.mul_mem_graded hb hb
        have hm2 := SetLike.mul_mem_graded hm1 (pow_mem_piece_one C ha (r - 1))
        have hm3 := SetLike.mul_mem_graded hm2 hu
        have hd : 1 + 1 + (r - 1) + k = r + 1 + k := by omega
        rwa [hd] at hm3
      let tail1 : ℝ → C.piece (r + 1 + k) := fun η =>
        ⟨((r : ℝ) • (b * b * a ^ (r - 1) * u)) + a * (tail0 η).1 + η • (b * (tail0 η).1), by
          refine Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.smul_mem _ _ hba_mem) ?_)
            (Submodule.smul_mem _ _ ?_)
          · have hm := SetLike.mul_mem_graded ha (tail0 η).2
            have hd : 1 + (r + k) = r + 1 + k := by omega
            rwa [hd] at hm
          · have hm := SetLike.mul_mem_graded hb (tail0 η).2
            have hd : 1 + (r + k) = r + 1 + k := by omega
            rwa [hd] at hm⟩
      have hcont1 : Continuous fun η : ℝ => (tail1 η : C.Carrier) :=
        (continuous_const.add (continuous_const.mul hcont0)).add
          (continuous_id.smul (continuous_const.mul hcont0))
      refine ⟨tail1, hcont1, fun η => ?_⟩
      have hpow_r : a * a ^ (r - 1) = a ^ r := by
        rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨r', rfl⟩
        simp [pow_succ']
      have h1 : (a + η • b) ^ (r + 1) * u = (a + η • b) * ((a + η • b) ^ r * u) := by
        rw [pow_succ', mul_assoc]
      rw [h1, hform0 η]
      have hsub : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      rw [hsub]
      change (a + η • b) * (a ^ r * u + (η * (r : ℝ)) • (b * a ^ (r - 1) * u) +
        (η ^ 2) • (tail0 η).1) =
        a ^ (r + 1) * u + (η * ((r + 1 : ℕ) : ℝ)) • (b * a ^ r * u) +
          (η ^ 2) • (((r : ℝ) • (b * b * a ^ (r - 1) * u)) + a * (tail0 η).1 +
            η • (b * (tail0 η).1))
      have ha1 : a * (a ^ r * u) = a ^ (r + 1) * u := by rw [pow_succ']; ring
      have ha2 : a * (b * a ^ (r - 1) * u) = b * a ^ r * u := by
        calc
          a * (b * a ^ (r - 1) * u) = b * (a * a ^ (r - 1)) * u := by ring
          _ = b * a ^ r * u := by rw [hpow_r]
      have hb1 : b * (a ^ r * u) = b * a ^ r * u := by ring
      have hb2 : b * (b * a ^ (r - 1) * u) = b * b * a ^ (r - 1) * u := by ring
      have hcast : η * ((r + 1 : ℕ) : ℝ) = η * (r : ℝ) + η := by push_cast; ring
      have hsq2 : η * (r : ℝ) * η = η ^ 2 * (r : ℝ) := by ring
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        ha1, ha2, hb1, hb2, hcast, add_smul, hsq2]
      abel

/-- Degree-`k` primitivity test map `v ↦ M^(m - 2*k + 1) * v : C.piece k →ₗ[ℝ] C.piece (m - (k - 1))`
for `1 ≤ k` and `2 * k ≤ m`. -/
def primStepMap {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk0 : 1 ≤ k) (hk : 2 * k ≤ m) (M : C.piece 1) :
    C.piece k →ₗ[ℝ] C.piece (m - (k - 1)) where
  toFun v := ⟨(M : C.Carrier) ^ (m - 2 * k + 1) * v.1, by
    have hm := SetLike.mul_mem_graded (pow_mem_piece_one C M.2 (m - 2 * k + 1)) v.2
    have hd : m - 2 * k + 1 + k = m - (k - 1) := by omega
    rwa [hd] at hm⟩
  map_add' u v := by ext; exact mul_add _ u.1 v.1
  map_smul' c u := by ext; exact mul_smul_comm c _ u.1

/-- Degree-`(k - 1)` raising map `w ↦ M * w : C.piece (k - 1) →ₗ[ℝ] C.piece k` for `1 ≤ k`. -/
def raiseOneMap {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk0 : 1 ≤ k) (M : C.piece 1) :
    C.piece (k - 1) →ₗ[ℝ] C.piece k where
  toFun w := ⟨(M : C.Carrier) * w.1, by
    have hm := SetLike.mul_mem_graded M.2 w.2
    have hd : 1 + (k - 1) = k := by omega
    rwa [hd] at hm⟩
  map_add' u v := by ext; exact mul_add _ u.1 v.1
  map_smul' c u := by ext; exact mul_smul_comm c _ u.1

/-- Degree-`k` primitive projection `v ↦ v - M * (M^(m - 2(k - 1)))⁻¹ (M^(m - 2k + 1) * v)`. -/
noncomputable def primProjMap {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk0 : 1 ≤ k) (hk : 2 * k ≤ m) (M : C.piece 1) :
    C.piece k →ₗ[ℝ] C.piece k :=
  LinearMap.id - (raiseOneMap C hk0 M).comp
    ((invMulPieceMap C (by omega : 2 * (k - 1) ≤ m)
      ((M : C.Carrier) ^ (m - 2 * (k - 1)))
      (pow_mem_piece_one C M.2 (m - 2 * (k - 1)))).comp (primStepMap C hk0 hk M))

theorem primProjMap_is_prim {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk0 : 1 ≤ k) (hk : 2 * k ≤ m) (M : C.piece 1)
    (hMult : IsLefschetzMultiplier C (k - 1) ((M : C.Carrier) ^ (m - 2 * (k - 1))))
    (v : C.piece k) :
    (M : C.Carrier) ^ (m - 2 * k + 1) * (primProjMap C hk0 hk M v : C.Carrier) = 0 := by
  have hk1 : 2 * (k - 1) ≤ m := by omega
  have hexp_prev : m - 2 * (k - 1) = m - 2 * k + 2 := by omega
  have hinv := mul_invMulPieceMap C hk1 ((M : C.Carrier) ^ (m - 2 * (k - 1)))
    (pow_mem_piece_one C M.2 _) hMult (primStepMap C hk0 hk M v)
  change (M : C.Carrier) ^ (m - 2 * k + 1) *
    (v.1 - (M : C.Carrier) *
      (invMulPieceMap C hk1 ((M : C.Carrier) ^ (m - 2 * (k - 1)))
        (pow_mem_piece_one C M.2 _) (primStepMap C hk0 hk M v)).1) = 0
  rw [mul_sub, ← mul_assoc, ← pow_succ, ← hexp_prev, hinv]
  exact sub_self ((M : C.Carrier) ^ (m - 2 * k + 1) * v.1)

theorem primProjMap_eq_self_of_prim {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk0 : 1 ≤ k) (hk : 2 * k ≤ m) (M : C.piece 1) (z : C.piece k)
    (hz : (M : C.Carrier) ^ (m - 2 * k + 1) * z.1 = 0) :
    primProjMap C hk0 hk M z = z := by
  have hps : primStepMap C hk0 hk M z = 0 := Subtype.ext hz
  simp [primProjMap, hps]

/-- Signed Lefschetz bilinear form `(-1)^k * C.deg (M^(m - 2k) * u * v)` on `C.piece k`. -/
def lefschetzForm {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    (k : ℕ) (M : C.piece 1) : C.piece k →ₗ[ℝ] C.piece k →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => (-1 : ℝ) ^ k * C.deg ((M : C.Carrier) ^ (m - 2 * k) * u.1 * v.1)
      map_add' := fun v₁ v₂ => by
        change (-1 : ℝ) ^ k * C.deg (_ * (v₁.1 + v₂.1)) = _
        rw [mul_add, map_add, mul_add]
      map_smul' := fun c v => by
        change (-1 : ℝ) ^ k * C.deg (_ * (c • v.1)) = _
        rw [mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' u₁ u₂ := by
    ext v
    change (-1 : ℝ) ^ k * C.deg ((M : C.Carrier) ^ (m - 2 * k) * (u₁.1 + u₂.1) * v.1) =
      (-1 : ℝ) ^ k * C.deg ((M : C.Carrier) ^ (m - 2 * k) * u₁.1 * v.1) +
        (-1 : ℝ) ^ k * C.deg ((M : C.Carrier) ^ (m - 2 * k) * u₂.1 * v.1)
    rw [mul_add, add_mul, map_add, mul_add]
  map_smul' c u := by
    ext v
    change (-1 : ℝ) ^ k * C.deg ((M : C.Carrier) ^ (m - 2 * k) * (c • u.1) * v.1) =
      c * ((-1 : ℝ) ^ k * C.deg ((M : C.Carrier) ^ (m - 2 * k) * u.1 * v.1))
    rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
    ring

theorem continuousOn_primProjMap_coord {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk0 : 1 ≤ k) (hk : 2 * k ≤ m)
    (M₀ M₁ : C.piece 1) {T : ℝ}
    (hHL_prev : ∀ s ∈ Set.Ico (0 : ℝ) T,
      IsLefschetzMultiplier C (k - 1)
        ((((1 - s) • M₀ + s • M₁ : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1))))
    (i : Fin (Module.finrank ℝ (C.piece k))) :
    ContinuousOn
      (fun p : ℝ × (Fin (Module.finrank ℝ (C.piece k)) → ℝ) =>
        (finBasisPiece C k).equivFun
          (primProjMap C hk0 hk ((1 - p.1) • M₀ + p.1 • M₁)
            ((finBasisPiece C k).equivFun.symm p.2)) i)
      (Set.Ico (0 : ℝ) T ×ˢ Set.univ) := by
  let _ : TopologicalSpace C.Carrier := moduleTopology ℝ C.Carrier
  have _ : IsModuleTopology ℝ C.Carrier := ⟨rfl⟩
  have _ : ContinuousAdd C.Carrier := ModuleTopology.continuousAdd ℝ C.Carrier
  have _ : ContinuousSMul ℝ C.Carrier := ModuleTopology.continuousSMul ℝ C.Carrier
  have _ : IsTopologicalRing C.Carrier := IsModuleTopology.isTopologicalRing ℝ C.Carrier
  have hk1 : 2 * (k - 1) ≤ m := by omega
  let dk := Module.finrank ℝ (C.piece k)
  let bk := finBasisPiece C k
  let bk1 := finBasisPiece C (k - 1)
  let bt1 := finBasisTarget C (k - 1) (by omega)
  let γ : ℝ → C.piece 1 := fun s => (1 - s) • M₀ + s • M₁
  have hdet_ne : ∀ s ∈ Set.Ico (0 : ℝ) T,
      (mulPieceMatrix C hk1 (((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1)))
        (pow_mem_piece_one C (γ s).2 _)).det ≠ 0 := fun s hs =>
    (isLefschetzMultiplier_iff_det_ne_zero C hk1 _ _).mp (hHL_prev s hs)
  have hA_entry : ∀ a b,
      Continuous fun s : ℝ =>
        mulPieceMatrix C hk1 (((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1)))
          (pow_mem_piece_one C (γ s).2 _) a b := fun a b =>
    continuous_mulPieceMatrix_entry C hk1 M₀ M₁ (fun s => 1 - s) id
      (continuous_const.sub continuous_id) continuous_id a b
  have hA_det : Continuous fun s : ℝ =>
      (mulPieceMatrix C hk1 (((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1)))
        (pow_mem_piece_one C (γ s).2 _)).det :=
    continuous_det_of_entries _ hA_entry
  have hγc : Continuous fun p : ℝ × (Fin dk → ℝ) => ((γ p.1 : C.piece 1) : C.Carrier) :=
    (((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul continuous_const))
  have huc : Continuous fun p : ℝ × (Fin dk → ℝ) =>
      ((bk.equivFun.symm p.2 : C.piece k) : C.Carrier) := by
    have hEq : (fun p : ℝ × (Fin dk → ℝ) => ((bk.equivFun.symm p.2 : C.piece k) : C.Carrier)) =
        fun p => ∑ j : Fin dk, p.2 j • ((bk j : C.piece k) : C.Carrier) := by
      funext p
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      rfl
    rw [hEq]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_snd).smul continuous_const
  have hprim_coord : ∀ r, Continuous fun p : ℝ × (Fin dk → ℝ) =>
      bt1.equivFun (primStepMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2)) r := by
    intro r
    let φr : C.Carrier →ₗ[ℝ] ℝ := (bt1.coord r).comp (projPiece C (m - (k - 1)))
    have hφr : Continuous φr := IsModuleTopology.continuous_of_linearMap φr
    have hEq : (fun p : ℝ × (Fin dk → ℝ) =>
        bt1.equivFun (primStepMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2)) r) =
        fun p => φr (((γ p.1 : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) *
          ((bk.equivFun.symm p.2 : C.piece k) : C.Carrier)) := by
      funext p
      let w_sub := primStepMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2)
      change bt1.equivFun w_sub r = bt1.coord r (projPiece C (m - (k - 1)) w_sub.1)
      rw [projPiece_of_mem C (m - (k - 1)) w_sub.2, Module.Basis.coord_apply]
      rfl
    rw [hEq]
    exact hφr.comp ((hγc.pow (m - 2 * k + 1)).mul huc)
  let φi : C.Carrier →ₗ[ℝ] ℝ := (bk.coord i).comp (projPiece C k)
  have hφi : Continuous φi := IsModuleTopology.continuous_of_linearMap φi
  have hinv_c : ContinuousOn (fun p : ℝ × (Fin dk → ℝ) =>
      ((invMulPieceMap C hk1 (((γ p.1 : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1)))
        (pow_mem_piece_one C (γ p.1).2 _)
        (primStepMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2)) : C.piece (k - 1)) : C.Carrier))
      (Set.Ico (0 : ℝ) T ×ˢ Set.univ) := by
    have hEq : (fun p : ℝ × (Fin dk → ℝ) =>
        ((invMulPieceMap C hk1 (((γ p.1 : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1)))
          (pow_mem_piece_one C (γ p.1).2 _)
          (primStepMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2)) : C.piece (k - 1)) : C.Carrier)) =
        fun p =>
          ((mulPieceMatrix C hk1 (((γ p.1 : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1)))
            (pow_mem_piece_one C (γ p.1).2 _)).det)⁻¹ •
          ∑ a, (∑ b, (mulPieceMatrix C hk1 (((γ p.1 : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1)))
            (pow_mem_piece_one C (γ p.1).2 _)).adjugate a b *
            bt1.equivFun (primStepMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2)) b) •
            ((bk1 a : C.piece (k - 1)) : C.Carrier) := by
      funext p
      exact invMulPieceMap_val_eq C hk1 _ _ _
    rw [hEq]
    refine ContinuousOn.smul ?_ (Continuous.continuousOn ?_)
    · refine ContinuousOn.inv₀ (hA_det.comp continuous_fst).continuousOn ?_
      intro p hp
      exact hdet_ne p.1 hp.1
    · refine continuous_finsetSum _ fun a _ =>
        (continuous_finsetSum _ fun b _ => ?_).smul continuous_const
      exact ((continuous_adjugate_entry_of_entries _ hA_entry a b).comp
        continuous_fst).mul (hprim_coord b)
  have hEq_all : (fun p : ℝ × (Fin dk → ℝ) =>
      bk.equivFun (primProjMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2)) i) =
      fun p => φi (((bk.equivFun.symm p.2 : C.piece k) : C.Carrier) -
        ((γ p.1 : C.piece 1) : C.Carrier) *
          ((invMulPieceMap C hk1 (((γ p.1 : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1)))
            (pow_mem_piece_one C (γ p.1).2 _)
            (primStepMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2)) : C.piece (k - 1)) : C.Carrier)) := by
    funext p
    let u_out := primProjMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2)
    change bk.equivFun u_out i = bk.coord i (projPiece C k u_out.1)
    rw [projPiece_of_mem C k u_out.2, Module.Basis.coord_apply]
    rfl
  rw [hEq_all]
  exact hφi.comp_continuousOn (huc.continuousOn.sub (hγc.continuousOn.mul hinv_c))

theorem continuousOn_lefschetzForm_primProjMap {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    {k : ℕ} (hk0 : 1 ≤ k) (hk : 2 * k ≤ m)
    (M₀ M₁ : C.piece 1) {T : ℝ}
    (hHL_prev : ∀ s ∈ Set.Ico (0 : ℝ) T,
      IsLefschetzMultiplier C (k - 1)
        ((((1 - s) • M₀ + s • M₁ : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1)))) :
    ContinuousOn
      (fun p : ℝ × (Fin (Module.finrank ℝ (C.piece k)) → ℝ) =>
        let u := primProjMap C hk0 hk ((1 - p.1) • M₀ + p.1 • M₁)
          ((finBasisPiece C k).equivFun.symm p.2)
        lefschetzForm C k ((1 - p.1) • M₀ + p.1 • M₁) u u)
      (Set.Ico (0 : ℝ) T ×ˢ Set.univ) := by
  let _ : TopologicalSpace C.Carrier := moduleTopology ℝ C.Carrier
  have _ : IsModuleTopology ℝ C.Carrier := ⟨rfl⟩
  have _ : ContinuousAdd C.Carrier := ModuleTopology.continuousAdd ℝ C.Carrier
  have _ : ContinuousSMul ℝ C.Carrier := ModuleTopology.continuousSMul ℝ C.Carrier
  have _ : IsTopologicalRing C.Carrier := IsModuleTopology.isTopologicalRing ℝ C.Carrier
  let dk := Module.finrank ℝ (C.piece k)
  let bk := finBasisPiece C k
  let γ : ℝ → C.piece 1 := fun s => (1 - s) • M₀ + s • M₁
  have hπc : ContinuousOn (fun p : ℝ × (Fin dk → ℝ) =>
      ((primProjMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2) : C.piece k) : C.Carrier))
      (Set.Ico (0 : ℝ) T ×ˢ Set.univ) := by
    have hEq : (fun p : ℝ × (Fin dk → ℝ) =>
        ((primProjMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2) : C.piece k) : C.Carrier)) =
        fun p => ∑ i : Fin dk,
          (bk.equivFun (primProjMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2)) i) •
            ((bk i : C.piece k) : C.Carrier) := by
      funext p
      let v := primProjMap C hk0 hk (γ p.1) (bk.equivFun.symm p.2)
      calc
        (v : C.Carrier) = ((∑ i : Fin dk, bk.equivFun v i • bk i : C.piece k) : C.Carrier) :=
          (congrArg Subtype.val (bk.sum_equivFun v)).symm
        _ = ∑ i : Fin dk, bk.equivFun v i • ((bk i : C.piece k) : C.Carrier) := by
          rw [Submodule.coe_sum]
          rfl
    rw [hEq]
    exact continuousOn_finsetSum _ fun i _ =>
      (continuousOn_primProjMap_coord C hk0 hk M₀ M₁ hHL_prev i).smul continuousOn_const
  have hγc : Continuous fun p : ℝ × (Fin dk → ℝ) => ((γ p.1 : C.piece 1) : C.Carrier) :=
    (((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul continuous_const))
  have hdegc : Continuous C.deg := IsModuleTopology.continuous_of_linearMap C.deg
  exact continuousOn_const.mul
    (hdegc.comp_continuousOn
      ((((hγc.pow (m - 2 * k)).continuousOn).mul hπc).mul hπc))

/-- Connectedness propagation of `Hodge–Riemann` along an affine segment `[0, T)` on which
`Hard Lefschetz` holds everywhere and `Hodge–Riemann` holds at `t = 0`. -/
theorem hr_along_hl_segment {m : ℕ} (C : GradedPoincareDualityAlgebra m)
    (M₀ M₁ : C.piece 1) {T : ℝ} (hT : 0 < T)
    (hHL_seg : ∀ s ∈ Set.Ico (0 : ℝ) T,
      SatisfiesHardLefschetz C {(1 - s) • M₀ + s • M₁})
    (hHR_zero : SatisfiesHodgeRiemann C {M₀}) :
    ∀ s ∈ Set.Ico (0 : ℝ) T,
      SatisfiesHodgeRiemann C {(1 - s) • M₀ + s • M₁} := by
  classical
  let γ : ℝ → C.piece 1 := fun s => (1 - s) • M₀ + s • M₁
  have hγ0 : γ 0 = M₀ := by simp [γ]
  intro s₀ hs₀ k hk M hM
  rw [Set.mem_singleton_iff] at hM
  subst hM
  by_cases hk0 : k = 0
  · subst hk0
    intro z hz hzne _
    rcases eq_smul_one_of_mem_piece_zero C hz with ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      intro h0; apply hzne; simp [h0]
    have hpos_0 : 0 < C.deg ((M₀ : C.Carrier) ^ m) :=
      deg_pow_pos_of_hodgeRiemann C hHR_zero (Set.mem_singleton M₀)
    have hpos_s : 0 < C.deg (((γ s₀ : C.piece 1) : C.Carrier) ^ m) := by
      let _ : TopologicalSpace C.Carrier := moduleTopology ℝ C.Carrier
      have _ : IsModuleTopology ℝ C.Carrier := ⟨rfl⟩
      have _ : ContinuousAdd C.Carrier := ModuleTopology.continuousAdd ℝ C.Carrier
      have _ : ContinuousSMul ℝ C.Carrier := ModuleTopology.continuousSMul ℝ C.Carrier
      have _ : IsTopologicalRing C.Carrier := IsModuleTopology.isTopologicalRing ℝ C.Carrier
      let g : ℝ → ℝ := fun s => C.deg (((γ s : C.piece 1) : C.Carrier) ^ m)
      have hγc : Continuous fun s : ℝ => ((γ s : C.piece 1) : C.Carrier) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hg_cont : Continuous g :=
        (IsModuleTopology.continuous_of_linearMap C.deg).comp (hγc.pow m)
      have hg_ne : ∀ s ∈ Set.Icc (0 : ℝ) s₀, g s ≠ 0 := fun s hs =>
        deg_pow_ne_zero_of_hardLefschetz C
          (hHL_seg s ⟨hs.1, lt_of_le_of_lt hs.2 hs₀.2⟩) (Set.mem_singleton (γ s))
      by_contra hnot
      push Not at hnot
      have hlt : g s₀ < 0 := lt_of_le_of_ne hnot (hg_ne s₀ ⟨hs₀.1, le_rfl⟩)
      have hg0 : 0 < g 0 := by simpa [g, hγ0] using hpos_0
      rcases intermediate_value_Icc' hs₀.1 hg_cont.continuousOn ⟨le_of_lt hlt, le_of_lt hg0⟩
        with ⟨s, hs, hgs⟩
      exact hg_ne s hs hgs
    have hcalc : (-1 : ℝ) ^ 0 *
        C.deg (((γ s₀ : C.piece 1) : C.Carrier) ^ (m - 2 * 0) *
          (c • (1 : C.Carrier)) * (c • (1 : C.Carrier))) =
        c ^ 2 * C.deg (((γ s₀ : C.piece 1) : C.Carrier) ^ m) := by
      have hm0 : m - 2 * 0 = m := Nat.sub_zero m
      simp only [hm0, pow_zero, one_mul, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
      ring
    rw [hcalc]
    exact mul_pos (sq_pos_of_ne_zero hc) hpos_s
  · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hk1 : 2 * (k - 1) ≤ m := by omega
    have hHL_prev : ∀ s ∈ Set.Ico (0 : ℝ) T,
        IsLefschetzMultiplier C (k - 1) (((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1))) :=
      fun s hs => hHL_seg s hs (k - 1) hk1 (γ s) (Set.mem_singleton (γ s))
    let dk := Module.finrank ℝ (C.piece k)
    let bk := finBasisPiece C k
    have hπ_coord := continuousOn_primProjMap_coord C hk_pos hk M₀ M₁ hHL_prev
    have hQπ_cont := continuousOn_lefschetzForm_primProjMap C hk_pos hk M₀ M₁ hHL_prev
    let S : Set ℝ := {s ∈ Set.Ico (0 : ℝ) T |
      ∀ z : C.piece k, z ≠ 0 →
        ((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) * z.1 = 0 →
        0 < lefschetzForm C k (γ s) z z}
    have h0_mem : (0 : ℝ) ∈ S := by
      refine ⟨⟨le_rfl, hT⟩, fun z hzne hprim => ?_⟩
      have hval_ne : (z : C.Carrier) ≠ 0 := fun h0 => hzne (Subtype.ext h0)
      rw [hγ0] at hprim ⊢
      exact hHR_zero k hk M₀ (Set.mem_singleton M₀) z.1 z.2 hval_ne hprim
    have hQ_nondeg : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ z : C.piece k,
        ((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) * z.1 = 0 →
        (∀ u : C.piece k,
          ((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) * u.1 = 0 →
          lefschetzForm C k (γ s) z u = 0) →
        z = 0 := by
      intro s hs z hzprim horth
      have hMult_k : IsLefschetzMultiplier C k (((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k)) :=
        hHL_seg s hs k hk (γ s) (Set.mem_singleton (γ s))
      ext
      refine C.poincare_duality.1 k (by omega) z.1 z.2 fun y hy => ?_
      rcases hMult_k.2.2 y hy with ⟨v, hv, rfl⟩
      let vsub : C.piece k := ⟨v, hv⟩
      let w := invMulPieceMap C hk1 (((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1)))
        (pow_mem_piece_one C (γ s).2 _) (primStepMap C hk_pos hk (γ s) vsub)
      have hv_split : v = (primProjMap C hk_pos hk (γ s) vsub).1 +
          ((γ s : C.piece 1) : C.Carrier) * w.1 := by
        change v = (v - ((γ s : C.piece 1) : C.Carrier) * w.1) + _
        ring
      have h0_u : lefschetzForm C k (γ s) z (primProjMap C hk_pos hk (γ s) vsub) = 0 :=
        horth _ (primProjMap_is_prim C hk_pos hk (γ s) (hHL_prev s hs) vsub)
      have hdeg_u : C.deg (((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k) * z.1 *
          (primProjMap C hk_pos hk (γ s) vsub).1) = 0 := by
        have hsign : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        exact (mul_eq_zero.mp h0_u).resolve_left hsign
      have hdeg_w : C.deg (((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k) * z.1 *
          (((γ s : C.piece 1) : C.Carrier) * w.1)) = 0 := by
        have hrw : ((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k) * z.1 *
            (((γ s : C.piece 1) : C.Carrier) * w.1) =
            (((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) * z.1) * w.1 := by
          rw [pow_succ]
          ring
        rw [hrw, hzprim, zero_mul, map_zero]
      have hprod : z.1 * (((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k) * v) =
          ((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k) * z.1 *
            (primProjMap C hk_pos hk (γ s) vsub).1 +
          ((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k) * z.1 *
            (((γ s : C.piece 1) : C.Carrier) * w.1) := by
        rw [hv_split]
        ring
      rw [hprod, map_add, hdeg_u, hdeg_w, add_zero]
    let I := Set.Ico (0 : ℝ) T
    let S_sub : Set I := {x : I | x.1 ∈ S}
    have hS_open : IsOpen S_sub := by
      rw [isOpen_iff_mem_nhds]
      intro ⟨s_star, hs_star_I⟩ hs_star_S
      let Sph : Set (Fin dk → ℝ) := {w | ∑ i : Fin dk, |w i| = 1}
      let Ψ : ℝ × (Fin dk → ℝ) → ℝ := fun p =>
        let u := primProjMap C hk_pos hk (γ p.1) (bk.equivFun.symm p.2)
        lefschetzForm C k (γ p.1) u u + ∑ i : Fin dk, |p.2 i - bk.equivFun u i|
      have hΨ_cont : ContinuousOn Ψ (I ×ˢ Set.univ) :=
        hQπ_cont.add (continuousOn_finsetSum _ fun i _ =>
          (((continuous_apply i).comp continuous_snd).continuousOn.sub (hπ_coord i)).abs)
      have hΨ_pos : ∀ w ∈ Sph, 0 < Ψ (s_star, w) := by
        intro w hw
        let u := primProjMap C hk_pos hk (γ s_star) (bk.equivFun.symm w)
        change 0 < lefschetzForm C k (γ s_star) u u + ∑ i : Fin dk, |w i - bk.equivFun u i|
        by_cases hπ0 : u = 0
        · have hQ0 : lefschetzForm C k (γ s_star) u u = 0 := by rw [hπ0, map_zero]
          have hsum1 : ∑ i : Fin dk, |w i - bk.equivFun u i| = 1 := by
            rw [hπ0, map_zero]
            simpa [Sph] using hw
          rw [hQ0, hsum1]
          norm_num
        · have h1 : 0 < lefschetzForm C k (γ s_star) u u :=
            hs_star_S.2 u hπ0 (primProjMap_is_prim C hk_pos hk (γ s_star)
              (hHL_prev s_star hs_star_I) _)
          have h2 : 0 ≤ ∑ i : Fin dk, |w i - bk.equivFun u i| :=
            Finset.sum_nonneg fun i _ => abs_nonneg _
          linarith
      let b_hi : ℝ := (s_star + T) / 2
      have hb_lt : b_hi < T := by dsimp [b_hi]; linarith [hs_star_I.2]
      have hs_lt_b : s_star < b_hi := by dsimp [b_hi]; linarith [hs_star_I.2]
      let J : Set ℝ := Set.Icc 0 b_hi
      have hJ_sub : J ⊆ I := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hb_lt⟩
      have hJSph_compact : IsCompact (J ×ˢ Sph) := isCompact_Icc.prod (isCompact_l1Sphere dk)
      have : CompactSpace ↥(J ×ˢ Sph) := isCompact_iff_compactSpace.mp hJSph_compact
      have hΨJ : ContinuousOn Ψ (J ×ˢ Sph) :=
        hΨ_cont.mono (Set.prod_mono hJ_sub (Set.subset_univ _))
      have hΨ_sub : Continuous (fun q : ↥(J ×ˢ Sph) => Ψ q.1) :=
        continuousOn_iff_continuous_domRestrict.mp hΨJ
      let BadSub : Set ↥(J ×ˢ Sph) := {q | Ψ q.1 ≤ 0}
      have hBadSub_compact : IsCompact BadSub :=
        (isClosed_le hΨ_sub continuous_const).isCompact
      let BadS : Set ℝ := (fun q : ↥(J ×ˢ Sph) => q.1.1) '' BadSub
      have hBadS_closed : IsClosed BadS :=
        (hBadSub_compact.image (continuous_fst.comp continuous_subtype_val)).isClosed
      have hs_not_BadS : s_star ∉ BadS := by
        rintro ⟨⟨⟨s', w⟩, ⟨_, hw⟩⟩, hle, hss'⟩
        dsimp at hle hss'
        subst hss'
        exact not_lt_of_ge hle (hΨ_pos w hw)
      let U_R : Set ℝ := Set.Iio b_hi ∩ BadSᶜ
      have hU_open : IsOpen (Subtype.val ⁻¹' U_R : Set I) :=
        (isOpen_Iio.inter hBadS_closed.isOpen_compl).preimage continuous_subtype_val
      have hs_mem_U : (⟨s_star, hs_star_I⟩ : I) ∈ (Subtype.val ⁻¹' U_R : Set I) :=
        ⟨hs_lt_b, hs_not_BadS⟩
      refine Filter.mem_of_superset (hU_open.mem_nhds hs_mem_U) ?_
      intro ⟨s, hs_I⟩ ⟨hs_lt_b', hs_not_bad⟩
      have hs_J : s ∈ J := ⟨hs_I.1, le_of_lt hs_lt_b'⟩
      refine ⟨hs_I, fun z hzne hprim => ?_⟩
      let w0 : Fin dk → ℝ := bk.equivFun z
      have hw0_ne : w0 ≠ 0 := by
        intro h0; apply hzne; apply bk.equivFun.injective; rw [map_zero]; exact h0
      have hnorm_pos : 0 < ∑ i : Fin dk, |w0 i| := by
        by_contra hle
        push Not at hle
        apply hw0_ne
        ext i
        have hi : |w0 i| ≤ ∑ j : Fin dk, |w0 j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (w0 j)) (Finset.mem_univ i)
        exact abs_eq_zero.mp (le_antisymm (le_trans hi hle) (abs_nonneg (w0 i)))
      let c : ℝ := (∑ i : Fin dk, |w0 i|)⁻¹
      have hc_pos : 0 < c := inv_pos.mpr hnorm_pos
      let w : Fin dk → ℝ := c • w0
      have hw_Sph : w ∈ Sph := by
        change ∑ i : Fin dk, |c * w0 i| = 1
        simp_rw [abs_mul, abs_of_pos hc_pos, ← Finset.mul_sum]
        exact inv_mul_cancel₀ (ne_of_gt hnorm_pos)
      have hu_eq : bk.equivFun.symm w = c • z := by
        apply bk.equivFun.injective
        rw [LinearEquiv.apply_symm_apply, map_smul]
      have hcz_prim : ((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) * (c • z).1 = 0 := by
        change _ * (c • z.1) = 0
        rw [mul_smul_comm, hprim, smul_zero]
      have hπ_eq : primProjMap C hk_pos hk (γ s) (bk.equivFun.symm w) = c • z := by
        rw [hu_eq]
        exact primProjMap_eq_self_of_prim C hk_pos hk (γ s) (c • z) hcz_prim
      have hΨ_gt : 0 < Ψ (s, w) := by
        by_contra hle
        push Not at hle
        exact hs_not_bad ⟨⟨(s, w), ⟨hs_J, hw_Sph⟩⟩, hle, rfl⟩
      have hΨ_val : Ψ (s, w) = lefschetzForm C k (γ s) (c • z) (c • z) := by
        change lefschetzForm C k (γ s) (primProjMap C hk_pos hk (γ s) (bk.equivFun.symm w))
            (primProjMap C hk_pos hk (γ s) (bk.equivFun.symm w)) +
          ∑ i : Fin dk,
            |w i - bk.equivFun (primProjMap C hk_pos hk (γ s) (bk.equivFun.symm w)) i| = _
        rw [hπ_eq]
        have hrepr_eq : bk.equivFun (c • z) = w := map_smul bk.equivFun c z
        rw [hrepr_eq]
        simp
      rw [hΨ_val] at hΨ_gt
      have hQ_scale : lefschetzForm C k (γ s) (c • z) (c • z) =
          c ^ 2 * lefschetzForm C k (γ s) z z := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hQ_scale] at hΨ_gt
      exact pos_of_mul_pos_right hΨ_gt (le_of_lt (sq_pos_of_pos hc_pos))
    have hS_closed : IsClosed S_sub := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro ⟨s_star, hs_star_I⟩ hs_not_S
      let Pk : Submodule ℝ (C.piece k) := LinearMap.ker (primStepMap C hk_pos hk (γ s_star))
      let Qk : ↥Pk →ₗ[ℝ] ↥Pk →ₗ[ℝ] ℝ :=
        (lefschetzForm C k (γ s_star)).compl₁₂ Pk.subtype Pk.subtype
      have hQk_sym : ∀ u v : ↥Pk, Qk u v = Qk v u := by
        intro u v
        change (-1 : ℝ) ^ k * C.deg (_ * u.1.1 * v.1.1) =
          (-1 : ℝ) ^ k * C.deg (_ * v.1.1 * u.1.1)
        congr 2
        ring
      have hQk_nondeg : ∀ u : ↥Pk, (∀ v : ↥Pk, Qk u v = 0) → u = 0 := by
        intro u hu
        have hu_prim : ((γ s_star : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) * u.1.1 = 0 :=
          congrArg Subtype.val u.2
        have hz0 : u.1 = 0 := hQ_nondeg s_star hs_star_I u.1 hu_prim fun v hv =>
          hu ⟨v, Subtype.ext hv⟩
        exact Subtype.ext hz0
      have hnot_psd : ¬ ∀ u : ↥Pk, 0 ≤ Qk u u := by
        intro hpsd
        apply hs_not_S
        refine ⟨hs_star_I, fun z hzne hprim => ?_⟩
        let uz : ↥Pk := ⟨z, Subtype.ext hprim⟩
        have hu_ne : uz ≠ (0 : ↥Pk) := fun h0 => hzne (congrArg Subtype.val h0)
        exact pos_of_psd_nondeg (V := ↥Pk) Qk hQk_sym hpsd hQk_nondeg uz hu_ne
      push Not at hnot_psd
      rcases hnot_psd with ⟨u₁, hz₁_neg⟩
      let z₁ : C.piece k := u₁.1
      have hz₁_prim : ((γ s_star : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) * z₁.1 = 0 :=
        congrArg Subtype.val u₁.2
      have hz₁_ne : z₁ ≠ 0 := by
        intro h0
        have hu0 : u₁ = 0 := Subtype.ext h0
        have hQ0 : Qk u₁ u₁ = 0 := by rw [hu0, map_zero]
        linarith
      let w₁ : Fin dk → ℝ := bk.equivFun z₁
      have hw₁_eq : bk.equivFun.symm w₁ = z₁ := bk.equivFun.symm_apply_apply z₁
      have hπ_z₁ : primProjMap C hk_pos hk (γ s_star) z₁ = z₁ :=
        primProjMap_eq_self_of_prim C hk_pos hk (γ s_star) z₁ hz₁_prim
      have hnorm₁_pos : 0 < ∑ i : Fin dk,
          |(bk.equivFun (primProjMap C hk_pos hk (γ s_star) (bk.equivFun.symm w₁))) i| := by
        rw [hw₁_eq, hπ_z₁]
        by_contra hle
        push Not at hle
        apply hz₁_ne
        apply bk.equivFun.injective
        rw [map_zero]
        ext i
        have hi : |w₁ i| ≤ ∑ j : Fin dk, |w₁ j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (w₁ j)) (Finset.mem_univ i)
        exact abs_eq_zero.mp (le_antisymm (le_trans hi hle) (abs_nonneg (w₁ i)))
      let pairMap : I → ℝ × (Fin dk → ℝ) := fun x => (x.1, w₁)
      have hpair_cont : Continuous pairMap := continuous_subtype_val.prodMk continuous_const
      have hpair_mem : ∀ x : I, pairMap x ∈ I ×ˢ (Set.univ : Set (Fin dk → ℝ)) :=
        fun x => ⟨x.2, trivial⟩
      let F_two : ℝ × (Fin dk → ℝ) → ℝ := fun p =>
        let u := primProjMap C hk_pos hk ((1 - p.1) • M₀ + p.1 • M₁)
          ((finBasisPiece C k).equivFun.symm p.2)
        lefschetzForm C k ((1 - p.1) • M₀ + p.1 • M₁) u u
      let G_coord : Fin dk → ℝ × (Fin dk → ℝ) → ℝ := fun i p =>
        (finBasisPiece C k).equivFun
          (primProjMap C hk_pos hk ((1 - p.1) • M₀ + p.1 • M₁)
            ((finBasisPiece C k).equivFun.symm p.2)) i
      let f_neg : I → ℝ := F_two ∘ pairMap
      let g_pos : I → ℝ := fun x => ∑ i : Fin dk, |(G_coord i (pairMap x))|
      have hf_cont : Continuous f_neg :=
        (hQπ_cont : ContinuousOn F_two (I ×ˢ Set.univ)).comp_continuous hpair_cont hpair_mem
      have hg_cont : Continuous g_pos :=
        continuous_finsetSum _ fun i _ =>
          (((hπ_coord i : ContinuousOn (G_coord i) (I ×ˢ Set.univ)).comp_continuous
            hpair_cont hpair_mem).abs)
      let V_sub : Set I := {x : I | f_neg x < 0 ∧ 0 < g_pos x}
      have hV_open : IsOpen V_sub :=
        (isOpen_lt hf_cont continuous_const).inter (isOpen_lt continuous_const hg_cont)
      have hs_mem_V : (⟨s_star, hs_star_I⟩ : I) ∈ V_sub := by
        refine ⟨?_, hnorm₁_pos⟩
        change lefschetzForm C k (γ s_star)
          (primProjMap C hk_pos hk (γ s_star) (bk.equivFun.symm w₁))
          (primProjMap C hk_pos hk (γ s_star) (bk.equivFun.symm w₁)) < 0
        rw [hw₁_eq, hπ_z₁]
        exact hz₁_neg
      refine Filter.mem_of_superset (hV_open.mem_nhds hs_mem_V) ?_
      intro ⟨s, hs_I⟩ ⟨hfn, hgp⟩ hs_in_S
      let zs : C.piece k := primProjMap C hk_pos hk (γ s) (bk.equivFun.symm w₁)
      have hzs_ne : zs ≠ 0 := by
        intro h0
        have hg0 : g_pos ⟨s, hs_I⟩ = 0 := by
          change ∑ i : Fin dk, |(bk.equivFun zs) i| = 0
          rw [h0, map_zero]; simp
        linarith
      have hzs_prim : ((γ s : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) * zs.1 = 0 :=
        primProjMap_is_prim C hk_pos hk (γ s) (hHL_prev s hs_I) _
      have hpos_zs : 0 < lefschetzForm C k (γ s) zs zs := hs_in_S.2 zs hzs_ne hzs_prim
      exact not_lt_of_ge (le_of_lt hpos_zs) hfn
    have : PreconnectedSpace I :=
      Subtype.preconnectedSpace (isPreconnected_Ico : IsPreconnected I)
    have hclopen : IsClopen S_sub := ⟨hS_closed, hS_open⟩
    have hS_univ : S_sub = Set.univ :=
      (isClopen_iff.mp hclopen).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨⟨0, ⟨le_rfl, hT⟩⟩, h0_mem⟩)
    have hs₀_S : s₀ ∈ S := by
      have hm : (⟨s₀, hs₀⟩ : I) ∈ S_sub := by rw [hS_univ]; trivial
      exact hm
    intro z hz hzne hprim
    have hsub_ne : (⟨z, hz⟩ : C.piece k) ≠ 0 := fun h0 => hzne (congrArg Subtype.val h0)
    exact hs₀_S.2 ⟨z, hz⟩ hsub_ne hprim

/-- The hyperplane descent uses only convexity. At a boundary point of the parameter set,
one may extend the segment a little in the open Hard Lefschetz locus on the quotient. -/
theorem kahlerPackage_of_convex_hyperplaneCut {m : ℕ}
    {X : GradedPoincareDualityAlgebra (m + 1)} {KX : Set (X.piece 1)}
    {L₀ : X.piece 1} {C : GradedPoincareDualityAlgebra m} {KC : Set (C.piece 1)}
    (hCone : Convex ℝ KX) (hKP : SatisfiesKahlerPackage X KX)
    (hL₀ : L₀ ∈ KX)
    (hCut : IsHyperplaneCutGPDA X KX L₀ C KC) :
    SatisfiesKahlerPackage C KC := by
  classical
  rcases hCut with ⟨q, _, hker, hpiece, hdeg, hKC⟩
  let q1 : X.piece 1 →ₗ[ℝ] C.piece 1 :=
    { toFun := fun x => ⟨q x.1, by rw [hpiece 1]; exact ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => by ext; exact map_add q x.1 y.1
      map_smul' := fun c x => by ext; exact map_smul q c x.1 }
  have hKC_img : KC = q1 '' KX := by
    ext y
    rw [hKC]
    constructor
    · rintro ⟨x, hx, hyx⟩
      exact ⟨x, hx, Subtype.ext hyx.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  let M₀ : C.piece 1 := q1 L₀
  have hBase_HL : SatisfiesHardLefschetz C {M₀} := by
    intro k hk M hM
    rw [Set.mem_singleton_iff] at hM
    subst hM
    have hPmem : (M₀ : C.Carrier) ^ (m - 2 * k) ∈ C.piece (m - 2 * k) :=
      pow_mem_piece_one C M₀.2 (m - 2 * k)
    rw [isLefschetzMultiplier_iff_inj C hk hPmem]
    intro xbar hxbar hmul0
    rw [hpiece k] at hxbar
    rcases hxbar with ⟨x, hx, rfl⟩
    have hq0 : q ((L₀ : X.Carrier) ^ (m - 2 * k) * x) = 0 := by
      rw [map_mul, map_pow]
      exact hmul0
    have hX0 : (L₀ : X.Carrier) * ((L₀ : X.Carrier) ^ (m - 2 * k) * x) = 0 :=
      (hker _).mp hq0
    have hexp : (m + 1) - 2 * k = (m - 2 * k) + 1 := by omega
    have hXpow : (L₀ : X.Carrier) ^ ((m + 1) - 2 * k) * x = 0 := by
      rw [hexp, pow_succ', mul_assoc]
      exact hX0
    have hx0 : x = 0 := (hKP.1 k (by omega) L₀ hL₀).2.1 x hx hXpow
    rw [hx0, map_zero]
  have hBase_HR : SatisfiesHodgeRiemann C {M₀} := by
    intro k hk M hM zbar hzbar hzne hprim
    rw [Set.mem_singleton_iff] at hM
    subst hM
    rw [hpiece k] at hzbar
    rcases hzbar with ⟨z, hz, rfl⟩
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hzne
      rw [h0, map_zero]
    have hq0 : q ((L₀ : X.Carrier) ^ (m - 2 * k + 1) * z) = 0 := by
      rw [map_mul, map_pow]
      exact hprim
    have hXprim0 : (L₀ : X.Carrier) * ((L₀ : X.Carrier) ^ (m - 2 * k + 1) * z) = 0 :=
      (hker _).mp hq0
    have hexp1 : (m + 1) - 2 * k + 1 = (m - 2 * k + 1) + 1 := by omega
    have hXprim : (L₀ : X.Carrier) ^ ((m + 1) - 2 * k + 1) * z = 0 := by
      rw [hexp1, pow_succ', mul_assoc]
      exact hXprim0
    have hHR := hKP.2 k (by omega) L₀ hL₀ z hz hz_ne hXprim
    have hdeg_eq : C.deg ((M₀ : C.Carrier) ^ (m - 2 * k) * q.toLinearMap z * q.toLinearMap z) =
        X.deg ((L₀ : X.Carrier) ^ ((m + 1) - 2 * k) * z * z) := by
      change C.deg ((q (L₀ : X.Carrier)) ^ (m - 2 * k) * q z * q z) = _
      rw [← map_pow, ← map_mul, ← map_mul, hdeg]
      have hexp2 : (m + 1) - 2 * k = (m - 2 * k) + 1 := by omega
      rw [hexp2, pow_succ']
      ring_nf
    rwa [hdeg_eq]
  -- Step 1: Hard Lefschetz on all of KC via proof-independent lefschetzDet
  have hHL_KC : SatisfiesHardLefschetz C KC := by
    intro k_goal hk_goal M₁ hM₁
    rw [hKC_img] at hM₁
    rcases hM₁ with ⟨L₁, hL₁, rfl⟩
    let γ : ℝ → C.piece 1 := fun t => (1 - t) • M₀ + t • q1 L₁
    let prodDet : ℝ → ℝ := fun t => ∏ k ∈ Finset.range (m + 1), lefschetzDet C k (γ t)
    have hprod_cont : Continuous prodDet :=
      continuous_finsetProd _ fun k _ =>
        continuous_lefschetzDet_line C k M₀ (q1 L₁)
          (fun t => 1 - t) id (continuous_const.sub continuous_id) continuous_id
    have hγ0 : γ 0 = M₀ := by
      ext
      change (1 - (0 : ℝ)) • (M₀ : C.Carrier) + (0 : ℝ) • (q1 L₁ : C.Carrier) = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    have hγ1 : γ 1 = q1 L₁ := by
      ext
      change (1 - (1 : ℝ)) • (M₀ : C.Carrier) + (1 : ℝ) • (q1 L₁ : C.Carrier) = _
      rw [sub_self, zero_smul, one_smul, zero_add]
    have hprod_zero : prodDet 0 ≠ 0 := by
      change (∏ k ∈ Finset.range (m + 1), lefschetzDet C k (γ 0)) ≠ 0
      rw [hγ0]
      exact (satisfiesHardLefschetz_singleton_iff_prod_lefschetzDet_ne_zero C M₀).mp hBase_HL
    by_contra hfail1
    have hprod_one : prodDet 1 = 0 := by
      change (∏ k ∈ Finset.range (m + 1), lefschetzDet C k (γ 1)) = 0
      rw [hγ1]
      by_contra hne
      have hHL1 :=
        (satisfiesHardLefschetz_singleton_iff_prod_lefschetzDet_ne_zero C (q1 L₁)).mpr hne
      exact hfail1 (hHL1 k_goal hk_goal (q1 L₁) (Set.mem_singleton _))
    let BadT : Set ℝ := Set.Icc 0 1 ∩ {t : ℝ | prodDet t = 0}
    have hBadT_compact : IsCompact BadT :=
      isCompact_Icc.inter_right (isClosed_eq hprod_cont continuous_const)
    have hBadT_ne : BadT.Nonempty := ⟨1, ⟨⟨zero_le_one, le_rfl⟩, hprod_one⟩⟩
    let t₀ : ℝ := sInf BadT
    have ht₀_mem : t₀ ∈ BadT := hBadT_compact.sInf_mem hBadT_ne
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_mem.1.1 ?_
      intro h0
      rw [← h0] at ht₀_mem
      exact hprod_zero ht₀_mem.2
    have hHL_before : ∀ s ∈ Set.Ico (0 : ℝ) t₀,
        SatisfiesHardLefschetz C {(1 - s) • M₀ + s • q1 L₁} := by
      intro s hs
      have hs_not_bad : s ∉ BadT := by
        intro hsB
        exact not_le_of_gt hs.2 (csInf_le ⟨0, fun u hu => hu.1.1⟩ hsB)
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans (le_of_lt hs.2) ht₀_mem.1.2⟩
      have hprod_s : prodDet s ≠ 0 := fun hp0 => hs_not_bad ⟨hs_Icc, hp0⟩
      exact (satisfiesHardLefschetz_singleton_iff_prod_lefschetzDet_ne_zero C (γ s)).mpr hprod_s
    have hHR_before : ∀ s ∈ Set.Ico (0 : ℝ) t₀,
        SatisfiesHodgeRiemann C {(1 - s) • M₀ + s • q1 L₁} :=
      hr_along_hl_segment C M₀ (q1 L₁) ht₀_pos hHL_before hBase_HR
    let L_crit : X.piece 1 := (1 - t₀) • L₀ + t₀ • L₁
    have hL_crit_mem : L_crit ∈ KX :=
      hCone hL₀ hL₁ (sub_nonneg.mpr ht₀_mem.1.2) ht₀_mem.1.1 (sub_add_cancel 1 t₀)
    let M_crit : C.piece 1 := γ t₀
    have hM_crit_eq : (M_crit : C.Carrier) = q (L_crit : X.Carrier) := by
      change (1 - t₀) • q (L₀ : X.Carrier) + t₀ • q (L₁ : X.Carrier) =
        q ((1 - t₀) • (L₀ : X.Carrier) + t₀ • (L₁ : X.Carrier))
      rw [map_add, map_smul, map_smul]
    have hex_fail : ∃ k : ℕ, 2 * k ≤ m ∧
        ¬ IsLefschetzMultiplier C k ((M_crit : C.Carrier) ^ (m - 2 * k)) := by
      by_contra hall
      push Not at hall
      have hHL_crit : SatisfiesHardLefschetz C {M_crit} := by
        intro k hk M' hM'
        rw [Set.mem_singleton_iff] at hM'
        subst hM'
        exact hall k hk
      exact ((satisfiesHardLefschetz_singleton_iff_prod_lefschetzDet_ne_zero C M_crit).mp hHL_crit)
        ht₀_mem.2
    let k : ℕ := Nat.find hex_fail
    have hk_spec := Nat.find_spec hex_fail
    have hk_le : 2 * k ≤ m := hk_spec.1
    have hk_not_inj : ¬ ∀ xbar ∈ C.piece k,
        (M_crit : C.Carrier) ^ (m - 2 * k) * xbar = 0 → xbar = 0 := by
      intro hinj
      exact hk_spec.2 ((isLefschetzMultiplier_iff_inj C hk_le
        (pow_mem_piece_one C M_crit.2 _)).mpr hinj)
    push Not at hk_not_inj
    rcases hk_not_inj with ⟨xbar, hxbar, hMcrit_xbar, hxbar_ne⟩
    let r : ℕ := m - 2 * k
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have h1 : (M_crit : C.Carrier) ^ r * xbar = xbar := by rw [hr0, pow_zero, one_mul]
      exact hxbar_ne (h1.symm.trans hMcrit_xbar)
    have hxbar_map : xbar ∈ (X.piece k).map q.toLinearMap := by rwa [← hpiece k]
    rcases hxbar_map with ⟨x, hx, hxxbar_lin⟩
    have hxxbar : q x = xbar := hxxbar_lin
    let y : X.Carrier := (L₀ : X.Carrier) * x
    have hy_mem : y ∈ X.piece (k + 1) := by
      have hm := SetLike.mul_mem_graded L₀.2 hx
      rwa [Nat.add_comm 1 k] at hm
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hxbar_ne
      rw [← hxxbar]
      exact (hker x).mpr hy0
    have hy_prim : (L_crit : X.Carrier) ^ ((m + 1) - 2 * (k + 1) + 1) * y = 0 := by
      have hexp : (m + 1) - 2 * (k + 1) + 1 = r := by omega
      rw [hexp]
      have h1 : (L_crit : X.Carrier) ^ r * ((L₀ : X.Carrier) * x) =
          (L₀ : X.Carrier) * ((L_crit : X.Carrier) ^ r * x) := by ring
      rw [h1]
      apply (hker _).mp
      rw [map_mul, map_pow, ← hM_crit_eq, hxxbar]
      exact hMcrit_xbar
    have hHR_y := hKP.2 (k + 1) (by omega) L_crit hL_crit_mem y hy_mem hy_ne hy_prim
    let α : ℝ := (-1 : ℝ) ^ k *
      C.deg ((M₀ : C.Carrier) * (M_crit : C.Carrier) ^ (r - 1) * xbar * xbar)
    have hα_neg : α < 0 := by
      have hdeg_eq : C.deg ((M₀ : C.Carrier) * (M_crit : C.Carrier) ^ (r - 1) * xbar * xbar) =
          X.deg ((L_crit : X.Carrier) ^ ((m + 1) - 2 * (k + 1)) * y * y) := by
        have hexp : (m + 1) - 2 * (k + 1) = r - 1 := by omega
        rw [hexp, ← hxxbar, hM_crit_eq]
        change C.deg (q (L₀ : X.Carrier) * (q (L_crit : X.Carrier)) ^ (r - 1) * q x * q x) = _
        rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, hdeg]
        dsimp [y]
        ring_nf
      have hsign : (-1 : ℝ) ^ (k + 1) *
          X.deg ((L_crit : X.Carrier) ^ ((m + 1) - 2 * (k + 1)) * y * y) = -α := by
        dsimp [α]
        rw [hdeg_eq, pow_succ]
        ring
      linarith
    have hrα_neg : (r : ℝ) * α < 0 :=
      mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (by omega)) hα_neg
    let Mη : ℝ → C.piece 1 := fun η => M_crit + η • M₀
    have hMη_kahler : ∀ η : ℝ, 0 < η →
        SatisfiesHardLefschetz C {Mη η} ∧ SatisfiesHodgeRiemann C {Mη η} := by
      intro η hη
      let sη : ℝ := t₀ / (1 + η)
      have h1η : 0 < 1 + η := by linarith
      have hsη_mem : sη ∈ Set.Ico (0 : ℝ) t₀ := by
        refine ⟨div_nonneg (le_of_lt ht₀_pos) (le_of_lt h1η), ?_⟩
        rw [div_lt_iff₀ h1η]
        nlinarith
      have hscale : (1 + η) • ((1 - sη) • M₀ + sη • q1 L₁) = Mη η := by
        ext
        change (1 + η) • ((1 - sη) • (M₀ : C.Carrier) + sη • (q1 L₁ : C.Carrier)) =
          ((1 - t₀) • (M₀ : C.Carrier) + t₀ • (q1 L₁ : C.Carrier)) + η • (M₀ : C.Carrier)
        rw [smul_add, smul_smul, smul_smul]
        have hc1 : (1 + η) * (1 - sη) = (1 - t₀) + η := by
          dsimp [sη]; field_simp [ne_of_gt h1η]; ring
        have hc2 : (1 + η) * sη = t₀ := by
          dsimp [sη]; field_simp [ne_of_gt h1η]
        rw [hc1, hc2, add_smul]
        abel
      have hpair := kahler_smul_pos C ((1 - sη) • M₀ + sη • q1 L₁) h1η
        (hHL_before sη hsη_mem) (hHR_before sη hsη_mem)
      rwa [hscale] at hpair
    let _ : TopologicalSpace C.Carrier := moduleTopology ℝ C.Carrier
    have _ : IsModuleTopology ℝ C.Carrier := ⟨rfl⟩
    have _ : ContinuousAdd C.Carrier := ModuleTopology.continuousAdd ℝ C.Carrier
    have _ : ContinuousSMul ℝ C.Carrier := ModuleTopology.continuousSMul ℝ C.Carrier
    have _ : IsTopologicalRing C.Carrier := IsModuleTopology.isTopologicalRing ℝ C.Carrier
    have hdeg_cont : Continuous C.deg := IsModuleTopology.continuous_of_linearMap C.deg
    rcases exists_add_smul_pow_tail C M_crit.2 M₀.2 hxbar r hr_pos with
      ⟨tail_r, htail_r_cont, htail_r_eq⟩
    let qTail : ℝ → ℝ := fun η => (-1 : ℝ) ^ k * C.deg ((tail_r η).1 * xbar)
    have hqTail_cont : Continuous qTail :=
      continuous_const.mul (hdeg_cont.comp (htail_r_cont.mul continuous_const))
    have henergy_xbar : ∀ η : ℝ,
        (-1 : ℝ) ^ k * C.deg (((Mη η : C.piece 1) : C.Carrier) ^ r * xbar * xbar) =
          η * ((r : ℝ) * α + η * qTail η) := by
      intro η
      change (-1 : ℝ) ^ k *
        C.deg ((((M_crit : C.Carrier) + η • (M₀ : C.Carrier)) ^ r * xbar) * xbar) = _
      rw [htail_r_eq η, hMcrit_xbar, zero_add, add_mul, smul_mul_assoc, smul_mul_assoc,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp [α, qTail]
      ring
    by_cases hk0 : k = 0
    · have hxbar0 : xbar ∈ C.piece 0 := by rwa [hk0] at hxbar
      have hr_eq0 : m - 2 * 0 = r := by dsimp [r]; omega
      have hH_pos : ∀ η : ℝ, 0 < η → 0 < (r : ℝ) * α + η * qTail η := by
        intro η hη
        have hprim0 : ((Mη η : C.piece 1) : C.Carrier) ^ (m - 2 * 0 + 1) * xbar = 0 := by
          have hm : ((Mη η : C.piece 1) : C.Carrier) ^ (m + 1) * xbar ∈ C.piece (m + 1) := by
            have h1 := SetLike.mul_mem_graded (pow_mem_piece_one C (Mη η).2 (m + 1)) hxbar0
            simpa using h1
          rw [C.vanish_gt (m + 1) (Nat.lt_succ_self m)] at hm
          simpa using hm
        have hpos_η := (hMη_kahler η hη).2 0 (Nat.zero_le m) (Mη η) (Set.mem_singleton _)
          xbar hxbar0 hxbar_ne hprim0
        have he0 : (-1 : ℝ) ^ 0 *
            C.deg (((Mη η : C.piece 1) : C.Carrier) ^ (m - 2 * 0) * xbar * xbar) =
            (-1 : ℝ) ^ k * C.deg (((Mη η : C.piece 1) : C.Carrier) ^ r * xbar * xbar) := by
          rw [hr_eq0, hk0]
        rw [he0, henergy_xbar η] at hpos_η
        exact pos_of_mul_pos_right hpos_η (le_of_lt hη)
      let H0 : ℝ → ℝ := fun η => (r : ℝ) * α + η * qTail η
      have hH0_cont : Continuous H0 := continuous_const.add (continuous_id.mul hqTail_cont)
      have hH0_at0 : H0 0 < 0 := by simpa [H0] using hrα_neg
      have hopen : IsOpen {η : ℝ | H0 η < 0} := isOpen_lt hH0_cont continuous_const
      rcases Metric.mem_nhds_iff.mp (hopen.mem_nhds hH0_at0) with ⟨ε, hε, hball⟩
      have hhalf_pos : 0 < ε / 2 := half_pos hε
      have hhalf_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
        linarith
      exact not_lt_of_ge (le_of_lt (hH_pos (ε / 2) hhalf_pos)) (hball hhalf_mem)
    · have hk1 : 2 * (k - 1) ≤ m := by omega
      have hk_prev_lt : k - 1 < k := by omega
      have hMult_crit_prev :
          IsLefschetzMultiplier C (k - 1) ((M_crit : C.Carrier) ^ (m - 2 * (k - 1))) := by
        by_contra hnot
        exact Nat.find_min hex_fail hk_prev_lt ⟨hk1, hnot⟩
      have hexp_r2 : m - 2 * (k - 1) = r + 2 := by omega
      have hMcrit_r1 : (M_crit : C.Carrier) ^ (r + 1) * xbar = 0 := by
        rw [pow_succ', mul_assoc, hMcrit_xbar, mul_zero]
      rcases exists_add_smul_pow_tail C M_crit.2 M₀.2 hxbar (r + 1) (by omega) with
        ⟨tail_r1, htail_r1_cont, htail_r1_eq⟩
      let pRaw : ℝ → C.Carrier := fun η =>
        ((r + 1 : ℕ) : ℝ) • ((M₀ : C.Carrier) * (M_crit : C.Carrier) ^ r * xbar) +
          η • (tail_r1 η).1
      have hpRaw_mem : ∀ η : ℝ, pRaw η ∈ C.piece (m - (k - 1)) := by
        intro η
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
        · have hm := SetLike.mul_mem_graded
            (SetLike.mul_mem_graded M₀.2 (pow_mem_piece_one C M_crit.2 r)) hxbar
          have hd : 1 + r + k = m - (k - 1) := by omega
          rwa [hd] at hm
        · let v_tail : C.Carrier := (tail_r1 η).1
          have hm : v_tail ∈ C.piece (r + 1 + k) := (tail_r1 η).2
          have hd : r + 1 + k = m - (k - 1) := by omega
          rwa [hd] at hm
      have hMη_r1 : ∀ η : ℝ,
          ((Mη η : C.piece 1) : C.Carrier) ^ (r + 1) * xbar = η • pRaw η := by
        intro η
        change ((M_crit : C.Carrier) + η • (M₀ : C.Carrier)) ^ (r + 1) * xbar = _
        rw [htail_r1_eq η, hMcrit_r1, zero_add]
        simp only [Nat.add_sub_cancel, sq, mul_smul]
        rw [← smul_add]
      let Pprevη : ℝ → C.Carrier := fun η =>
        ((Mη η : C.piece 1) : C.Carrier) ^ (m - 2 * (k - 1))
      have hPprevη_mem : ∀ η, Pprevη η ∈ C.piece (m - 2 * (k - 1)) := fun η =>
        pow_mem_piece_one C (Mη η).2 _
      let uVec : ℝ → C.piece (k - 1) := fun η =>
        invMulPieceMap C hk1 (Pprevη η) (hPprevη_mem η) ⟨pRaw η, hpRaw_mem η⟩
      let corrTerm : ℝ → ℝ := fun η =>
        (-1 : ℝ) ^ k * C.deg ((Pprevη η) * (uVec η).1 * (uVec η).1)
      have hH1_nonneg : ∀ η : ℝ, 0 < η → 0 ≤ (r : ℝ) * α + η * (qTail η - corrTerm η) := by
        intro η hη
        have hMult_prev_η : IsLefschetzMultiplier C (k - 1) (Pprevη η) :=
          (hMη_kahler η hη).1 (k - 1) hk1 (Mη η) (Set.mem_singleton _)
        have hinv_u : Pprevη η * (uVec η).1 = pRaw η :=
          mul_invMulPieceMap C hk1 (Pprevη η) (hPprevη_mem η) hMult_prev_η ⟨pRaw η, hpRaw_mem η⟩
        let zη : C.Carrier := xbar - η • (((Mη η : C.piece 1) : C.Carrier) * (uVec η).1)
        have hzη_mem : zη ∈ C.piece k := by
          refine Submodule.sub_mem _ hxbar (Submodule.smul_mem _ _ ?_)
          have hm := SetLike.mul_mem_graded (Mη η).2 (uVec η).2
          have hd : 1 + (k - 1) = k := by omega
          rwa [hd] at hm
        have hzη_prim : ((Mη η : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) * zη = 0 := by
          have hr1 : m - 2 * k + 1 = r + 1 := rfl
          rw [hr1]
          dsimp [zη]
          rw [mul_sub, mul_smul_comm, ← mul_assoc, ← pow_succ, ← hexp_r2]
          change ((Mη η : C.piece 1) : C.Carrier) ^ (r + 1) * xbar -
            η • (Pprevη η * (uVec η).1) = 0
          rw [hMη_r1 η, hinv_u, sub_self]
        have hzη_nonneg : 0 ≤ (-1 : ℝ) ^ k *
            C.deg (((Mη η : C.piece 1) : C.Carrier) ^ r * zη * zη) := by
          by_cases hz0 : zη = 0
          · rw [hz0, mul_zero, map_zero, mul_zero]
          · exact le_of_lt ((hMη_kahler η hη).2 k hk_le (Mη η) (Set.mem_singleton _)
              zη hzη_mem hz0 hzη_prim)
        have horth : C.deg (((Mη η : C.piece 1) : C.Carrier) ^ r * zη *
            (((Mη η : C.piece 1) : C.Carrier) * (uVec η).1)) = 0 := by
          have hrw : ((Mη η : C.piece 1) : C.Carrier) ^ r * zη *
              (((Mη η : C.piece 1) : C.Carrier) * (uVec η).1) =
              (((Mη η : C.piece 1) : C.Carrier) ^ (m - 2 * k + 1) * zη) * (uVec η).1 := by
            have hr1 : m - 2 * k + 1 = r + 1 := rfl
            rw [hr1, pow_succ]
            ring
          rw [hrw, hzη_prim, zero_mul, map_zero]
        have hsplit_deg : (-1 : ℝ) ^ k *
            C.deg (((Mη η : C.piece 1) : C.Carrier) ^ r * xbar * xbar) =
            (-1 : ℝ) ^ k * C.deg (((Mη η : C.piece 1) : C.Carrier) ^ r * zη * zη) +
              η ^ 2 * corrTerm η := by
          have hxbar_split : xbar = zη + η • (((Mη η : C.piece 1) : C.Carrier) * (uVec η).1) := by
            dsimp [zη]; abel
          let w_u : C.Carrier := ((Mη η : C.piece 1) : C.Carrier) * (uVec η).1
          let Pr : C.Carrier := ((Mη η : C.piece 1) : C.Carrier) ^ r
          have hwu_sq : Pr * w_u * w_u = Pprevη η * (uVec η).1 * (uVec η).1 := by
            dsimp [Pr, w_u, Pprevη]
            rw [hexp_r2, pow_succ, pow_succ]
            ring
          have hcomm_zw : Pr * w_u * zη = Pr * zη * w_u := by ring
          have hexpand_x :
              ((Mη η : C.piece 1) : C.Carrier) ^ r * xbar * xbar =
                Pr * zη * zη + η • (Pr * zη * w_u) + η • (Pr * zη * w_u) +
                (η ^ 2) • (Pprevη η * (uVec η).1 * (uVec η).1) := by
            change Pr * xbar * xbar = _
            conv_lhs => rw [hxbar_split]
            change Pr * (zη + η • w_u) * (zη + η • w_u) = _
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul,
              hcomm_zw, hwu_sq, ← sq]
            abel
          simp only [hexpand_x, map_add, map_smul, smul_eq_mul]
          dsimp [Pr, w_u, corrTerm]
          rw [horth]
          ring
        rw [henergy_xbar η] at hsplit_deg
        have hmul_nonneg : 0 ≤ η * ((r : ℝ) * α + η * (qTail η - corrTerm η)) := by
          have hrw : η * ((r : ℝ) * α + η * (qTail η - corrTerm η)) =
              (-1 : ℝ) ^ k * C.deg (((Mη η : C.piece 1) : C.Carrier) ^ r * zη * zη) := by
            linarith [hsplit_deg]
          rw [hrw]
          exact hzη_nonneg
        exact nonneg_of_mul_nonneg_right hmul_nonneg hη
      have hcorr_contAt0 : ContinuousAt corrTerm 0 := by
        let bk1 := finBasisPiece C (k - 1)
        let bt1 := finBasisTarget C (k - 1) (by omega)
        have hdet0_ne : (mulPieceMatrix C hk1 (Pprevη 0) (hPprevη_mem 0)).det ≠ 0 := by
          have hMη0 : Mη 0 = M_crit := by
            ext
            change (M_crit : C.Carrier) + (0 : ℝ) • (M₀ : C.Carrier) = _
            rw [zero_smul, add_zero]
          have hdet_eq : (mulPieceMatrix C hk1 (Pprevη 0) (hPprevη_mem 0)).det =
              lefschetzDet C (k - 1) (Mη 0) := by
            unfold lefschetzDet
            simp only [hk1, ↓reduceDIte]
            rfl
          rw [hdet_eq, hMη0]
          exact (isLefschetzMultiplier_iff_lefschetzDet_ne_zero C hk1 M_crit).mp hMult_crit_prev
        have hA_entry : ∀ i j,
            Continuous fun η : ℝ => mulPieceMatrix C hk1 (Pprevη η) (hPprevη_mem η) i j := by
          intro i j
          have h1 := continuous_mulPieceMatrix_entry C hk1 M_crit M₀ (fun _ => 1) id
            continuous_const continuous_id i j
          have hEq : (fun η : ℝ => mulPieceMatrix C hk1 (Pprevη η) (hPprevη_mem η) i j) =
              fun η => mulPieceMatrix C hk1
                (((1 : ℝ) • (M_crit : C.Carrier) + η • (M₀ : C.Carrier)) ^ (m - 2 * (k - 1)))
                (pow_mem_piece_one C
                  (Submodule.add_mem _ (Submodule.smul_mem _ _ M_crit.2)
                    (Submodule.smul_mem _ _ M₀.2))
                  (m - 2 * (k - 1))) i j := by
            funext η
            have hval : Pprevη η =
                ((1 : ℝ) • (M_crit : C.Carrier) + η • (M₀ : C.Carrier)) ^ (m - 2 * (k - 1)) := by
              change ((M_crit : C.Carrier) + η • (M₀ : C.Carrier)) ^ _ = _
              rw [one_smul]
            simp_rw [hval]
          rw [hEq]
          exact h1
        have hA_det : Continuous fun η : ℝ =>
            (mulPieceMatrix C hk1 (Pprevη η) (hPprevη_mem η)).det :=
          continuous_det_of_entries _ hA_entry
        have hpRaw_cont : Continuous pRaw :=
          continuous_const.add (continuous_id.smul htail_r1_cont)
        have hp_coord : ∀ b, Continuous fun η : ℝ => bt1.equivFun ⟨pRaw η, hpRaw_mem η⟩ b := by
          intro b
          let φb : C.Carrier →ₗ[ℝ] ℝ := (bt1.coord b).comp (projPiece C (m - (k - 1)))
          have hφb : Continuous φb := IsModuleTopology.continuous_of_linearMap φb
          have hEq : (fun η : ℝ => bt1.equivFun ⟨pRaw η, hpRaw_mem η⟩ b) =
              fun η => φb (pRaw η) := by
            funext η
            change bt1.equivFun ⟨pRaw η, hpRaw_mem η⟩ b =
              bt1.coord b (projPiece C (m - (k - 1)) (pRaw η))
            rw [projPiece_of_mem C (m - (k - 1)) (hpRaw_mem η), Module.Basis.coord_apply]
            rfl
          rw [hEq]
          exact hφb.comp hpRaw_cont
        have hu_contAt0 : ContinuousAt (fun η : ℝ => (uVec η : C.Carrier)) 0 := by
          have hEq : (fun η : ℝ => (uVec η : C.Carrier)) = fun η =>
              ((mulPieceMatrix C hk1 (Pprevη η) (hPprevη_mem η)).det)⁻¹ •
                ∑ a, (∑ b, (mulPieceMatrix C hk1 (Pprevη η) (hPprevη_mem η)).adjugate a b *
                  bt1.equivFun ⟨pRaw η, hpRaw_mem η⟩ b) •
                  ((bk1 a : C.piece (k - 1)) : C.Carrier) := by
            funext η
            exact invMulPieceMap_val_eq C hk1 _ _ _
          rw [hEq]
          refine ContinuousAt.smul (hA_det.continuousAt.inv₀ hdet0_ne) ?_
          refine Continuous.continuousAt (continuous_finsetSum _ fun a _ =>
            (continuous_finsetSum _ fun b _ => ?_).smul continuous_const)
          exact (continuous_adjugate_entry_of_entries _ hA_entry a b).mul (hp_coord b)
        have hP_cont : Continuous Pprevη :=
          (continuous_const.add (continuous_id.smul continuous_const)).pow (m - 2 * (k - 1))
        exact continuousAt_const.mul
          (hdeg_cont.continuousAt.comp
            (((hP_cont.continuousAt.mul hu_contAt0).mul hu_contAt0)))
      let H1 : ℝ → ℝ := fun η => (r : ℝ) * α + η * (qTail η - corrTerm η)
      have hH1_contAt0 : ContinuousAt H1 0 :=
        continuousAt_const.add
          (continuous_id.continuousAt.mul (hqTail_cont.continuousAt.sub hcorr_contAt0))
      have hH1_at0 : H1 0 < 0 := by simpa [H1] using hrα_neg
      have hnhds : {η : ℝ | H1 η < 0} ∈ nhds (0 : ℝ) :=
        hH1_contAt0.preimage_mem_nhds (isOpen_Iio.mem_nhds hH1_at0)
      rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
      have hhalf_pos : 0 < ε / 2 := half_pos hε
      have hhalf_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
        linarith
      exact not_lt_of_ge (hH1_nonneg (ε / 2) hhalf_pos) (hball hhalf_mem)
  -- Step 2: Propagate Hodge–Riemann to the closed endpoint using openness of the determinant locus
  refine ⟨hHL_KC, ?_⟩
  intro k hk M₁ hM₁
  rw [hKC_img] at hM₁
  rcases hM₁ with ⟨L₁, hL₁, rfl⟩
  let γ : ℝ → C.piece 1 := fun s => (1 - s) • M₀ + s • q1 L₁
  let f : ℝ → ℝ := fun s => ∏ j ∈ Finset.range (m + 1), lefschetzDet C j (γ s)
  have hfc : Continuous f :=
    continuous_finsetProd _ fun j _ =>
      continuous_lefschetzDet_line C j M₀ (q1 L₁)
        (fun t => 1 - t) id (continuous_const.sub continuous_id) continuous_id
  have hline : ∀ s ∈ Set.Icc (0 : ℝ) 1, SatisfiesHardLefschetz C {γ s} := by
    intro s hs j hj M hM
    rw [Set.mem_singleton_iff] at hM
    subst M
    apply hHL_KC j hj
    rw [hKC_img]
    refine ⟨(1 - s) • L₀ + s • L₁, hCone hL₀ hL₁
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s), ?_⟩
    simp only [map_add, map_smul, γ, M₀]
  have h1 : f 1 ≠ 0 :=
    (satisfiesHardLefschetz_singleton_iff_prod_lefschetzDet_ne_zero C (γ 1)).mp
      (hline 1 ⟨zero_le_one, le_rfl⟩)
  have hpre_open : IsOpen {s | f s ≠ 0} := isOpen_ne_fun hfc continuous_const
  rcases Metric.mem_nhds_iff.mp (hpre_open.mem_nhds h1) with ⟨δ, hδ, hball⟩
  let T : ℝ := 1 + δ / 2
  have hT_pos : 0 < T := by dsimp [T]; linarith
  have hHL_seg : ∀ s ∈ Set.Ico (0 : ℝ) T,
      SatisfiesHardLefschetz C {(1 - s) • M₀ + s • q1 L₁} := by
    intro s hs
    by_cases hs1 : s ≤ 1
    · exact hline s ⟨hs.1, hs1⟩
    · push Not at hs1
      apply (satisfiesHardLefschetz_singleton_iff_prod_lefschetzDet_ne_zero C (γ s)).mpr
      have hmem : s ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : 0 < s - 1)]
        dsimp [T] at hs
        linarith [hs.2]
      exact hball hmem
  have hHR_1 := hr_along_hl_segment C M₀ (q1 L₁) hT_pos hHL_seg hBase_HR
    1 ⟨zero_le_one, by dsimp [T]; linarith⟩
  have h1_eq : (1 - (1 : ℝ)) • M₀ + (1 : ℝ) • q1 L₁ = q1 L₁ := by simp
  rw [h1_eq] at hHR_1
  exact hHR_1 k hk (q1 L₁) (Set.mem_singleton _)

/-- **Elementary Proof of Cattani's Hyperplane-Section Kähler Descent Theorem**:
For every graded Poincaré duality `ℝ`-algebra `X` of formal dimension `m + 1`, every open convex
cone `KX ⊆ X.piece 1` on which `X` satisfies the single-polarization Kähler package (`HL` and `HR`),
every `L₀ ∈ KX`, and every `(C, KC)` satisfying `IsHyperplaneCutGPDA X KX L₀ C KC`, `KC` is an open
convex cone and `(C, KC)` satisfies the full Kähler package (`HL` and `HR`). -/
theorem kahlerPackage_of_isHyperplaneCut {m : ℕ}
    {X : GradedPoincareDualityAlgebra (m + 1)} {KX : Set (X.piece 1)}
    {L₀ : X.piece 1} {C : GradedPoincareDualityAlgebra m} {KC : Set (C.piece 1)}
    (hCone : IsOpenConvexCone KX) (hKP : SatisfiesKahlerPackage X KX)
    (hL₀ : L₀ ∈ KX)
    (hCut : IsHyperplaneCutGPDA X KX L₀ C KC) :
    IsOpenConvexCone KC ∧ SatisfiesKahlerPackage C KC := by
  classical
  have hgen := kahlerPackage_of_convex_hyperplaneCut hCone.2.1 hKP hL₀ hCut
  rcases hCut with ⟨q, _, _, hpiece, _, hKC⟩
  let q1 : X.piece 1 →ₗ[ℝ] C.piece 1 :=
    { toFun := fun x => ⟨q x.1, by rw [hpiece 1]; exact ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => by ext; exact map_add q x.1 y.1
      map_smul' := fun c x => by ext; exact map_smul q c x.1 }
  have hq1_surj : Function.Surjective q1 := by
    intro y
    have hy : (y : C.Carrier) ∈ (X.piece 1).map q.toLinearMap := by
      rw [← hpiece 1]; exact y.2
    rcases hy with ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hKC_img : KC = q1 '' KX := by
    ext y
    rw [hKC]
    constructor
    · rintro ⟨x, hx, hyx⟩
      exact ⟨x, hx, Subtype.ext hyx.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hCone_KC : IsOpenConvexCone KC := by
    rw [hKC_img]
    exact isOpenConvexCone_map_surjective q1 hq1_surj hCone
  exact ⟨hCone_KC, hgen⟩

end CattaniHyperplaneDescent

end TruthMines.Results.TensorialHodgeRiemannCharacterization
