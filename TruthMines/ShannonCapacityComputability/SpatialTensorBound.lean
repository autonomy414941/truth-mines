import TruthMines.ShannonCapacityComputability.FockSpaceCounterexample
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Unrestricted Spatial Tensor-Product Value and Universal `√|V|` Bound on Complete Graphs

Formalizes unrestricted (arbitrary-dimension, including infinite-dimensional) bipartite spatial
tensor-product operators `A_g ⊗ I` (`kronLeftL2`) and `I ⊗ B_h` (`kronRightL2`) on the completed
tensor-product Hilbert space `ℓ²(α × β) ≅ ℓ²(α) ⊗̂ ℓ²(β)` (`L2Seq (α × β)`) for arbitrary index
types `α, β`, together with the unrestricted spatial tensor-product value
`meiburgForwardSpatialTensorValue G` of Meiburg's Section 6.2 / Appendix B noncommutative
polynomial optimization (NPO) formulation for graph capacity
(Alexander Meiburg, *"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970`, `arXiv:2403.10985v1`).

Main results of this module:
1. **Tier inclusion chain**:
   `forwardFiniteTensorScoreSet G ⊆ forwardSpatialTensorScoreSet G ⊆ forwardCommutingScoreSet G`,
   establishing
   `meiburgForwardFiniteTensorValue G ≤ meiburgForwardSpatialTensorValue G ≤ meiburgForwardCommutingValue G`
   for every finite simple graph `G` (by Riesz–Fischer / `exists_hilbertBasis`, every complex
   Hilbert space `E : Type` in universe `0` is unitarily isomorphic to `L2Seq α` for an orthonormal
   basis index type `α : Type`).
2. **Universal `√|V|` upper bound on complete graphs across all spatial tensor products
   (`contractionForward_spatialTensor_eigenvalue_le_sqrt_card`)**:
   For arbitrary (possibly infinite or uncountable) index types `α, β : Type*`, every contraction-valid
   forward-closed bipartite spatial tensor-product model `U_L g = kronLeftL2 (A g)`,
   `U_R h = kronRightL2 (B h)` on `L2Seq (α × β)` over `⊤ : SimpleGraph V` (`K_{|V|}`) has every
   achievable real right eigenvalue bounded above by `√|V|`. The proof replaces `A_g` and `B_h` by
   their co-kernel orthogonal support projections `E_g = 1 - (ker A_g).starProjection` and
   `Q_h = 1 - (ker B_h).starProjection`, shows slice-by-slice that `(A_g ⊗ B_h) ψ = 0` (`g ≠ h`)
   propagates to `(E_g ⊗ Q_h) ψ = 0`, establishes the Pythagorean energy bound
   `∑ g, ‖(E_g ⊗ Q_g) ψ‖² ≤ ‖ψ‖²` by orthogonal decomposition along `I ⊗ Q_{g₀}`, and applies
   Cauchy–Schwarz across `V`.
3. **Exact unrestricted spatial tensor-product value on complete graphs
   (`meiburgForwardSpatialTensorValue_top_eq_sqrt_card`)**:
   Matching the `√|V|` upper bound against `attainedFockNPO` (which factors explicitly via
   `kronLeftL2` and `kronRightL2` on `L2Seq (List V × List V)`), we prove that for every nonempty
   finite vertex type `V`,
   `meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) = Real.sqrt (Fintype.card V)`.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate ENNReal

noncomputable section

/-! ## Bipartite spatial tensor-product operators `A ⊗ I` and `I ⊗ B` on `ℓ²(α × β)` -/

private lemma two_toReal_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma two_toReal_gt_zero : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma memℓp_sliceLeftL2 {α β : Type*} (b : β) (f : L2Seq (α × β)) :
    Memℓp (fun a : α => f (a, b)) 2 := by
  refine memℓp_gen' (C := ‖f‖ ^ (2 : ℝ≥0∞).toReal) fun s => ?_
  let emb : α ↪ α × β := ⟨fun a => (a, b), fun _ _ h => (Prod.mk.inj h).1⟩
  have hmap : ∑ p ∈ s.map emb, ‖f p‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ a ∈ s, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal :=
    Finset.sum_map s emb (fun p => ‖f p‖ ^ (2 : ℝ≥0∞).toReal)
  rw [← hmap]
  exact lp.sum_rpow_le_norm_rpow two_toReal_gt_zero f (s.map emb)

private lemma memℓp_sliceRightL2 {α β : Type*} (a : α) (f : L2Seq (α × β)) :
    Memℓp (fun b : β => f (a, b)) 2 := by
  refine memℓp_gen' (C := ‖f‖ ^ (2 : ℝ≥0∞).toReal) fun s => ?_
  let emb : β ↪ α × β := ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩
  have hmap : ∑ p ∈ s.map emb, ‖f p‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ b ∈ s, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal :=
    Finset.sum_map s emb (fun p => ‖f p‖ ^ (2 : ℝ≥0∞).toReal)
  rw [← hmap]
  exact lp.sum_rpow_le_norm_rpow two_toReal_gt_zero f (s.map emb)

/-- Column slice `a ↦ f (a, b)` in `ℓ²(α)` of a bipartite vector `f ∈ ℓ²(α × β)`. -/
def sliceLeftL2 {α β : Type*} (b : β) (f : L2Seq (α × β)) : L2Seq α :=
  ⟨fun a => f (a, b), memℓp_sliceLeftL2 b f⟩

/-- Row slice `b ↦ f (a, b)` in `ℓ²(β)` of a bipartite vector `f ∈ ℓ²(α × β)`. -/
def sliceRightL2 {α β : Type*} (a : α) (f : L2Seq (α × β)) : L2Seq β :=
  ⟨fun b => f (a, b), memℓp_sliceRightL2 a f⟩

@[simp]
theorem sliceLeftL2_apply {α β : Type*} (b : β) (f : L2Seq (α × β)) (a : α) :
    (sliceLeftL2 b f) a = f (a, b) := rfl

@[simp]
theorem sliceRightL2_apply {α β : Type*} (a : α) (f : L2Seq (α × β)) (b : β) :
    (sliceRightL2 a f) b = f (a, b) := rfl

private lemma sum_norm_sq_sliceLeftL2_le {α β : Type*} (f : L2Seq (α × β)) (sB : Finset β) :
    ∑ b ∈ sB, ‖sliceLeftL2 b f‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  have hsum : Summable (fun p : α × β => ‖f p‖ ^ (2 : ℝ≥0∞).toReal) :=
    f.2.summable two_toReal_gt_zero
  have hcol : ∀ b : β, Summable (fun a : α => ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal) :=
    fun b => hsum.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hnorm : ∀ b : β,
      ‖sliceLeftL2 b f‖ ^ (2 : ℝ≥0∞).toReal = ∑' a : α, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal :=
    fun b => lp.norm_rpow_eq_tsum two_toReal_gt_zero (sliceLeftL2 b f)
  simp_rw [hnorm]
  rw [← Summable.tsum_finsetSum (fun b _ => hcol b)]
  refine Real.tsum_le_of_sum_le
    (fun a => Finset.sum_nonneg fun b _ => Real.rpow_nonneg (norm_nonneg _) _) fun sA => ?_
  rw [← Finset.sum_product']
  exact lp.sum_rpow_le_norm_rpow two_toReal_gt_zero f (sA ×ˢ sB)

private lemma sum_norm_sq_sliceRightL2_le {α β : Type*} (f : L2Seq (α × β)) (sA : Finset α) :
    ∑ a ∈ sA, ‖sliceRightL2 a f‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  have hsum : Summable (fun p : α × β => ‖f p‖ ^ (2 : ℝ≥0∞).toReal) :=
    f.2.summable two_toReal_gt_zero
  have hrow : ∀ a : α, Summable (fun b : β => ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal) :=
    fun a => hsum.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  have hnorm : ∀ a : α,
      ‖sliceRightL2 a f‖ ^ (2 : ℝ≥0∞).toReal = ∑' b : β, ‖f (a, b)‖ ^ (2 : ℝ≥0∞).toReal :=
    fun a => lp.norm_rpow_eq_tsum two_toReal_gt_zero (sliceRightL2 a f)
  simp_rw [hnorm]
  rw [← Summable.tsum_finsetSum (fun a _ => hrow a)]
  refine Real.tsum_le_of_sum_le
    (fun b => Finset.sum_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _) fun sB => ?_
  rw [Finset.sum_comm, ← Finset.sum_product']
  exact lp.sum_rpow_le_norm_rpow two_toReal_gt_zero f (sA ×ˢ sB)

private lemma kronLeftL2_sum_rpow_le {α β : Type*}
    (A : L2Seq α →L[ℂ] L2Seq α) (f : L2Seq (α × β)) (s : Finset (α × β)) :
    ∑ p ∈ s, ‖(A (sliceLeftL2 p.2 f)) p.1‖ ^ (2 : ℝ≥0∞).toReal ≤
      (‖A‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
  classical
  let sA : Finset α := s.image Prod.fst
  let sB : Finset β := s.image Prod.snd
  have hsub : s ⊆ sA ×ˢ sB := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    ∑ p ∈ s, ‖(A (sliceLeftL2 p.2 f)) p.1‖ ^ (2 : ℝ≥0∞).toReal
        ≤ ∑ p ∈ sA ×ˢ sB, ‖(A (sliceLeftL2 p.2 f)) p.1‖ ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Real.rpow_nonneg (norm_nonneg _) _
    _ = ∑ b ∈ sB, ∑ a ∈ sA, ‖(A (sliceLeftL2 b f)) a‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [Finset.sum_product_right]
    _ ≤ ∑ b ∈ sB, ‖A (sliceLeftL2 b f)‖ ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum fun b _ =>
            lp.sum_rpow_le_norm_rpow two_toReal_gt_zero (A (sliceLeftL2 b f)) sA
    _ ≤ ∑ b ∈ sB, (‖A‖ * ‖sliceLeftL2 b f‖) ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum fun b _ =>
            Real.rpow_le_rpow (norm_nonneg _) (le_opNorm A (sliceLeftL2 b f))
              two_toReal_gt_zero.le
    _ = ‖A‖ ^ (2 : ℝ≥0∞).toReal *
          ∑ b ∈ sB, ‖sliceLeftL2 b f‖ ^ (2 : ℝ≥0∞).toReal := by
          simp_rw [Real.mul_rpow (norm_nonneg A) (norm_nonneg _)]
          rw [← Finset.mul_sum]
    _ ≤ ‖A‖ ^ (2 : ℝ≥0∞).toReal * ‖f‖ ^ (2 : ℝ≥0∞).toReal :=
          mul_le_mul_of_nonneg_left (sum_norm_sq_sliceLeftL2_le f sB)
            (Real.rpow_nonneg (norm_nonneg A) _)
    _ = (‖A‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal :=
          (Real.mul_rpow (norm_nonneg A) (norm_nonneg f)).symm

private lemma kronRightL2_sum_rpow_le {α β : Type*}
    (B : L2Seq β →L[ℂ] L2Seq β) (f : L2Seq (α × β)) (s : Finset (α × β)) :
    ∑ p ∈ s, ‖(B (sliceRightL2 p.1 f)) p.2‖ ^ (2 : ℝ≥0∞).toReal ≤
      (‖B‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
  classical
  let sA : Finset α := s.image Prod.fst
  let sB : Finset β := s.image Prod.snd
  have hsub : s ⊆ sA ×ˢ sB := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    ∑ p ∈ s, ‖(B (sliceRightL2 p.1 f)) p.2‖ ^ (2 : ℝ≥0∞).toReal
        ≤ ∑ p ∈ sA ×ˢ sB, ‖(B (sliceRightL2 p.1 f)) p.2‖ ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Real.rpow_nonneg (norm_nonneg _) _
    _ = ∑ a ∈ sA, ∑ b ∈ sB, ‖(B (sliceRightL2 a f)) b‖ ^ (2 : ℝ≥0∞).toReal := by
          rw [Finset.sum_product]
    _ ≤ ∑ a ∈ sA, ‖B (sliceRightL2 a f)‖ ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum fun a _ =>
            lp.sum_rpow_le_norm_rpow two_toReal_gt_zero (B (sliceRightL2 a f)) sB
    _ ≤ ∑ a ∈ sA, (‖B‖ * ‖sliceRightL2 a f‖) ^ (2 : ℝ≥0∞).toReal :=
          Finset.sum_le_sum fun a _ =>
            Real.rpow_le_rpow (norm_nonneg _) (le_opNorm B (sliceRightL2 a f))
              two_toReal_gt_zero.le
    _ = ‖B‖ ^ (2 : ℝ≥0∞).toReal *
          ∑ a ∈ sA, ‖sliceRightL2 a f‖ ^ (2 : ℝ≥0∞).toReal := by
          simp_rw [Real.mul_rpow (norm_nonneg B) (norm_nonneg _)]
          rw [← Finset.mul_sum]
    _ ≤ ‖B‖ ^ (2 : ℝ≥0∞).toReal * ‖f‖ ^ (2 : ℝ≥0∞).toReal :=
          mul_le_mul_of_nonneg_left (sum_norm_sq_sliceRightL2_le f sA)
            (Real.rpow_nonneg (norm_nonneg B) _)
    _ = (‖B‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal :=
          (Real.mul_rpow (norm_nonneg B) (norm_nonneg f)).symm

/-- Left spatial tensor factor `A ⊗ I` on `ℓ²(α × β)`. -/
def kronLeftL2 {α β : Type*} (A : L2Seq α →L[ℂ] L2Seq α) :
    L2Seq (α × β) →L[ℂ] L2Seq (α × β) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun p => (A (sliceLeftL2 p.2 f)) p.1,
          memℓp_gen' (C := (‖A‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal) (kronLeftL2_sum_rpow_le A f)⟩
      map_add' := fun f₁ f₂ => by
        apply lp.ext; funext ⟨a, b⟩
        have hs : sliceLeftL2 b (f₁ + f₂) = sliceLeftL2 b f₁ + sliceLeftL2 b f₂ := by
          apply lp.ext; funext a'; rfl
        change (A (sliceLeftL2 b (f₁ + f₂))) a =
          (A (sliceLeftL2 b f₁)) a + (A (sliceLeftL2 b f₂)) a
        rw [hs, map_add]; rfl
      map_smul' := fun c f => by
        apply lp.ext; funext ⟨a, b⟩
        have hs : sliceLeftL2 b (c • f) = c • sliceLeftL2 b f := by
          apply lp.ext; funext a'; rfl
        change (A (sliceLeftL2 b (c • f))) a = c * (A (sliceLeftL2 b f)) a
        rw [hs, map_smul]; rfl }
    ‖A‖
    (fun f => lp.norm_le_of_forall_sum_le two_toReal_gt_zero
      (mul_nonneg (norm_nonneg A) (norm_nonneg f)) (kronLeftL2_sum_rpow_le A f))

/-- Right spatial tensor factor `I ⊗ B` on `ℓ²(α × β)`. -/
def kronRightL2 {α β : Type*} (B : L2Seq β →L[ℂ] L2Seq β) :
    L2Seq (α × β) →L[ℂ] L2Seq (α × β) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun p => (B (sliceRightL2 p.1 f)) p.2,
          memℓp_gen' (C := (‖B‖ * ‖f‖) ^ (2 : ℝ≥0∞).toReal) (kronRightL2_sum_rpow_le B f)⟩
      map_add' := fun f₁ f₂ => by
        apply lp.ext; funext ⟨a, b⟩
        have hs : sliceRightL2 a (f₁ + f₂) = sliceRightL2 a f₁ + sliceRightL2 a f₂ := by
          apply lp.ext; funext b'; rfl
        change (B (sliceRightL2 a (f₁ + f₂))) b =
          (B (sliceRightL2 a f₁)) b + (B (sliceRightL2 a f₂)) b
        rw [hs, map_add]; rfl
      map_smul' := fun c f => by
        apply lp.ext; funext ⟨a, b⟩
        have hs : sliceRightL2 a (c • f) = c • sliceRightL2 a f := by
          apply lp.ext; funext b'; rfl
        change (B (sliceRightL2 a (c • f))) b = c * (B (sliceRightL2 a f)) b
        rw [hs, map_smul]; rfl }
    ‖B‖
    (fun f => lp.norm_le_of_forall_sum_le two_toReal_gt_zero
      (mul_nonneg (norm_nonneg B) (norm_nonneg f)) (kronRightL2_sum_rpow_le B f))

@[simp]
theorem kronLeftL2_apply {α β : Type*} (A : L2Seq α →L[ℂ] L2Seq α)
    (f : L2Seq (α × β)) (a : α) (b : β) :
    (kronLeftL2 A f) (a, b) = (A (sliceLeftL2 b f)) a := rfl

@[simp]
theorem kronRightL2_apply {α β : Type*} (B : L2Seq β →L[ℂ] L2Seq β)
    (f : L2Seq (α × β)) (a : α) (b : β) :
    (kronRightL2 B f) (a, b) = (B (sliceRightL2 a f)) b := rfl

theorem opNorm_kronLeftL2_le {α β : Type*} (A : L2Seq α →L[ℂ] L2Seq α) :
    ‖kronLeftL2 (β := β) A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

theorem opNorm_kronRightL2_le {α β : Type*} (B : L2Seq β →L[ℂ] L2Seq β) :
    ‖kronRightL2 (α := α) B‖ ≤ ‖B‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg B) _

@[simp]
theorem sliceLeftL2_kronLeftL2 {α β : Type*} (A : L2Seq α →L[ℂ] L2Seq α)
    (f : L2Seq (α × β)) (b : β) :
    sliceLeftL2 b (kronLeftL2 A f) = A (sliceLeftL2 b f) := by
  apply lp.ext; funext a; rfl

@[simp]
theorem sliceRightL2_kronRightL2 {α β : Type*} (B : L2Seq β →L[ℂ] L2Seq β)
    (f : L2Seq (α × β)) (a : α) :
    sliceRightL2 a (kronRightL2 B f) = B (sliceRightL2 a f) := by
  apply lp.ext; funext b; rfl

theorem kronLeftL2_mul {α β : Type*} (A₁ A₂ : L2Seq α →L[ℂ] L2Seq α) :
    kronLeftL2 (β := β) (A₁ * A₂) = kronLeftL2 A₁ * kronLeftL2 A₂ := by
  ext f : 1; apply lp.ext; funext ⟨a, b⟩
  simp [mul_apply_eq_comp]

theorem kronRightL2_mul {α β : Type*} (B₁ B₂ : L2Seq β →L[ℂ] L2Seq β) :
    kronRightL2 (α := α) (B₁ * B₂) = kronRightL2 B₁ * kronRightL2 B₂ := by
  ext f : 1; apply lp.ext; funext ⟨a, b⟩
  simp [mul_apply_eq_comp]

theorem kronRightL2_sub {α β : Type*} (B₁ B₂ : L2Seq β →L[ℂ] L2Seq β) :
    kronRightL2 (α := α) (B₁ - B₂) = kronRightL2 B₁ - kronRightL2 B₂ := by
  ext f : 1; apply lp.ext; funext ⟨a, b⟩; rfl

@[simp]
theorem kronRightL2_one (α β : Type*) :
    kronRightL2 (α := α) (1 : L2Seq β →L[ℂ] L2Seq β) = 1 := by
  ext f : 1; apply lp.ext; funext ⟨a, b⟩; rfl

theorem kronRightL2_mul_kronLeftL2 {α β : Type*}
    (A : L2Seq α →L[ℂ] L2Seq α) (B : L2Seq β →L[ℂ] L2Seq β) :
    kronRightL2 B * kronLeftL2 A = kronLeftL2 A * kronRightL2 B := by
  classical
  ext f : 1
  apply lp.ext; funext ⟨a, b⟩
  let ea : L2Seq α := lp.single (E := fun _ : α => ℂ) 2 a (1 : ℂ)
  let eb : L2Seq β := lp.single (E := fun _ : β => ℂ) 2 b (1 : ℂ)
  let u : L2Seq α := (star A) ea
  let v : L2Seq β := (star B) eb
  have hcoordA : ∀ x : L2Seq α, (A x) a = ⟪u, x⟫_ℂ := by
    intro x
    have h1 : ⟪ea, A x⟫_ℂ = (A x) a := by
      rw [lp.inner_single_left]
      simp
    rw [← h1]
    dsimp only [u]
    rw [star_eq_adjoint, adjoint_inner_left]
  have hcoordB : ∀ y : L2Seq β, (B y) b = ⟪v, y⟫_ℂ := by
    intro y
    have h1 : ⟪eb, B y⟫_ℂ = (B y) b := by
      rw [lp.inner_single_left]
      simp
    rw [← h1]
    dsimp only [v]
    rw [star_eq_adjoint, adjoint_inner_left]
  change (B (sliceRightL2 a (kronLeftL2 A f))) b = (A (sliceLeftL2 b (kronRightL2 B f))) a
  rw [hcoordB, hcoordA]
  change (∑' b' : β, ⟪v b', (sliceRightL2 a (kronLeftL2 A f)) b'⟫_ℂ) =
    ∑' a' : α, ⟪u a', (sliceLeftL2 b (kronRightL2 B f)) a'⟫_ℂ
  have hL : ∀ b' : β,
      ⟪v b', (sliceRightL2 a (kronLeftL2 A f)) b'⟫_ℂ =
        ∑' a' : α, ⟪v b', ⟪u a', f (a', b')⟫_ℂ⟫_ℂ := by
    intro b'
    change ⟪v b', (A (sliceLeftL2 b' f)) a⟫_ℂ = _
    rw [hcoordA (sliceLeftL2 b' f)]
    have hts : ⟪u, sliceLeftL2 b' f⟫_ℂ = ∑' a' : α, ⟪u a', f (a', b')⟫_ℂ := rfl
    rw [hts]
    simp only [RCLike.inner_apply]
    rw [← tsum_mul_right]
  have hR : ∀ a' : α,
      ⟪u a', (sliceLeftL2 b (kronRightL2 B f)) a'⟫_ℂ =
        ∑' b' : β, ⟪u a', ⟪v b', f (a', b')⟫_ℂ⟫_ℂ := by
    intro a'
    change ⟪u a', (B (sliceRightL2 a' f)) b⟫_ℂ = _
    rw [hcoordB (sliceRightL2 a' f)]
    have hts : ⟪v, sliceRightL2 a' f⟫_ℂ = ∑' b' : β, ⟪v b', f (a', b')⟫_ℂ := rfl
    rw [hts]
    simp only [RCLike.inner_apply]
    rw [← tsum_mul_right]
  simp_rw [hL, hR]
  let G : α × β → ℂ := fun p => ⟪u p.1, ⟪v p.2, f p⟫_ℂ⟫_ℂ
  have hG_eq : ∀ a' b', ⟪v b', ⟪u a', f (a', b')⟫_ℂ⟫_ℂ = G (a', b') := by
    intro a' b'
    dsimp only [G]
    simp only [RCLike.inner_apply]
    ring
  simp_rw [hG_eq]
  have hprod_uv : Summable (fun p : α × β => ‖u p.1‖ ^ 2 * ‖v p.2‖ ^ 2) := by
    have hu : Summable (fun a' : α => ‖u a'‖ ^ 2) := by
      simpa [two_toReal_eq] using u.2.summable two_toReal_gt_zero
    have hv : Summable (fun b' : β => ‖v b'‖ ^ 2) := by
      simpa [two_toReal_eq] using v.2.summable two_toReal_gt_zero
    exact Summable.mul_of_nonneg hu hv (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hf_sum : Summable (fun p : α × β => ‖f p‖ ^ 2) := by
    simpa [two_toReal_eq] using f.2.summable two_toReal_gt_zero
  have hG_sum : Summable G := by
    refine Summable.of_norm_bounded ((hprod_uv.add hf_sum).mul_left ((1 : ℝ) / 2)) fun p => ?_
    dsimp only [G]
    have hnorm : ‖⟪u p.1, ⟪v p.2, f p⟫_ℂ⟫_ℂ‖ = (‖u p.1‖ * ‖v p.2‖) * ‖f p‖ := by
      simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj]
      ring
    rw [hnorm]
    have hsq : 0 ≤ (‖u p.1‖ * ‖v p.2‖ - ‖f p‖) ^ 2 := sq_nonneg _
    nlinarith
  have hG_row : ∀ a' : α, Summable (fun b' : β => G (a', b')) :=
    fun a' => hG_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  have hG_swap : Summable (G ∘ Prod.swap) :=
    (Equiv.prodComm β α).summable_iff.mpr hG_sum
  have hG_col : ∀ b' : β, Summable (fun a' : α => G (a', b')) :=
    fun b' => hG_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  calc
    (∑' b' : β, ∑' a' : α, G (a', b'))
        = ∑' p : β × α, (G ∘ Prod.swap) p := (hG_swap.tsum_prod' hG_col).symm
    _ = ∑' p : α × β, G p := Equiv.tsum_eq (Equiv.prodComm β α) G
    _ = ∑' a' : α, ∑' b' : β, G (a', b') := hG_sum.tsum_prod' hG_row

theorem kronRightL2_star {α β : Type*} (B : L2Seq β →L[ℂ] L2Seq β) :
    star (kronRightL2 (α := α) B) = kronRightL2 (star B) := by
  symm
  change kronRightL2 (star B) = adjoint (kronRightL2 B)
  rw [eq_adjoint_iff]
  intro x y
  let fL : α × β → ℂ := fun p => ⟪(kronRightL2 (star B) x) p, y p⟫_ℂ
  let fR : α × β → ℂ := fun p => ⟪x p, (kronRightL2 B y) p⟫_ℂ
  change (∑' p : α × β, fL p) = ∑' p : α × β, fR p
  have hsumL : Summable fL := lp.summable_inner (kronRightL2 (star B) x) y
  have hsumR : Summable fR := lp.summable_inner x (kronRightL2 B y)
  have hrowL : ∀ a : α, Summable (fun b : β => fL (a, b)) :=
    fun a => hsumL.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  have hrowR : ∀ a : α, Summable (fun b : β => fR (a, b)) :=
    fun a => hsumR.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  rw [hsumL.tsum_prod' hrowL, hsumR.tsum_prod' hrowR]
  refine tsum_congr fun a => ?_
  change ⟪(star B) (sliceRightL2 a x), sliceRightL2 a y⟫_ℂ =
    ⟪sliceRightL2 a x, B (sliceRightL2 a y)⟫_ℂ
  rw [star_eq_adjoint, adjoint_inner_left]

/-! ## Co-kernel orthogonal support projections and Pythagorean spatial-tensor bound -/

section SupportProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma starProjection_selfAdjoint (U : Submodule ℂ E) [U.HasOrthogonalProjection] :
    star U.starProjection = U.starProjection := by
  symm
  change U.starProjection = adjoint U.starProjection
  rw [eq_adjoint_iff]
  intro x y
  have hx_mem : U.starProjection x ∈ U := by
    rw [Submodule.starProjection_apply]
    exact (U.orthogonalProjectionOnto x).2
  have hy_mem : U.starProjection y ∈ U := by
    rw [Submodule.starProjection_apply]
    exact (U.orthogonalProjectionOnto y).2
  have hx_orth : x - U.starProjection x ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hy_orth : y - U.starProjection y ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal y
  have h1 : ⟪U.starProjection x, y - U.starProjection y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal U (y - U.starProjection y)).mp hy_orth _ hx_mem
  have h2 : ⟪x - U.starProjection x, U.starProjection y⟫_ℂ = 0 := by
    have h := (Submodule.mem_orthogonal U (x - U.starProjection x)).mp hx_orth _ hy_mem
    rw [← inner_conj_symm, h, map_zero]
  calc
    ⟪U.starProjection x, y⟫_ℂ
        = ⟪U.starProjection x, U.starProjection y + (y - U.starProjection y)⟫_ℂ := by
            rw [add_sub_cancel]
    _ = ⟪U.starProjection x, U.starProjection y⟫_ℂ +
          ⟪U.starProjection x, y - U.starProjection y⟫_ℂ := inner_add_right _ _ _
    _ = ⟪U.starProjection x, U.starProjection y⟫_ℂ := by rw [h1, add_zero]
    _ = ⟪U.starProjection x, U.starProjection y⟫_ℂ +
          ⟪x - U.starProjection x, U.starProjection y⟫_ℂ := by rw [h2, add_zero]
    _ = ⟪U.starProjection x + (x - U.starProjection x), U.starProjection y⟫_ℂ :=
          (inner_add_left _ _ _).symm
    _ = ⟪x, U.starProjection y⟫_ℂ := by rw [add_sub_cancel]

private instance ker_hasOrthogonalProjection (T : E →L[ℂ] E) :
    (LinearMap.ker T.toLinearMap).HasOrthogonalProjection := by
  have hclosed : IsClosed ((LinearMap.ker T.toLinearMap : Submodule ℂ E) : Set E) := by
    change IsClosed (T ⁻¹' ({0} : Set E))
    exact isClosed_singleton.preimage T.continuous
  have : CompleteSpace (LinearMap.ker T.toLinearMap) := hclosed.completeSpace_coe
  infer_instance

/-- Orthogonal projection `1 - (ker T).starProjection` onto `(ker T)ᗮ`. -/
def supportProj (T : E →L[ℂ] E) : E →L[ℂ] E :=
  1 - (LinearMap.ker T.toLinearMap).starProjection

theorem supportProj_star (T : E →L[ℂ] E) :
    star (supportProj T) = supportProj T := by
  unfold supportProj
  rw [star_sub, isPositive_one.isSelfAdjoint, starProjection_selfAdjoint]

theorem supportProj_idem (T : E →L[ℂ] E) :
    supportProj T * supportProj T = supportProj T := by
  unfold supportProj
  have hid : (LinearMap.ker T.toLinearMap).starProjection *
      (LinearMap.ker T.toLinearMap).starProjection =
      (LinearMap.ker T.toLinearMap).starProjection :=
    (LinearMap.ker T.toLinearMap).isIdempotentElem_starProjection
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hid]
  abel

theorem norm_supportProj_le_one (T : E →L[ℂ] E) :
    ‖supportProj T‖ ≤ 1 :=
  norm_proj_le_one (supportProj_star T) (supportProj_idem T)

theorem mul_supportProj (T : E →L[ℂ] E) :
    T * supportProj T = T := by
  ext x
  unfold supportProj
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub]
  have hmem : (LinearMap.ker T.toLinearMap).starProjection x ∈ LinearMap.ker T.toLinearMap := by
    rw [Submodule.starProjection_apply]
    exact ((LinearMap.ker T.toLinearMap).orthogonalProjectionOnto x).2
  change T x - T ((LinearMap.ker T.toLinearMap).starProjection x) = T x
  have h0 : T ((LinearMap.ker T.toLinearMap).starProjection x) = 0 := hmem
  rw [h0, sub_zero]

theorem supportProj_eq_zero_of_apply_eq_zero (T : E →L[ℂ] E) {x : E} (hx : T x = 0) :
    supportProj T x = 0 := by
  unfold supportProj
  have hmem : x ∈ LinearMap.ker T.toLinearMap := hx
  have hproj : (LinearMap.ker T.toLinearMap).starProjection x = x :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  simp [hproj]

end SupportProjection

/-- Kernel propagation on `ℓ²(α × β)`: if `(A ⊗ B) η = 0`, then replacing `A` and `B` by their
co-kernel orthogonal support projections preserves `(supportProj A ⊗ supportProj B) η = 0`. -/
theorem kron_supportProj_eq_zero_of_eq_zero {α β : Type*}
    (A : L2Seq α →L[ℂ] L2Seq α) (B : L2Seq β →L[ℂ] L2Seq β)
    {η : L2Seq (α × β)} (h0 : (kronLeftL2 (β := β) A * kronRightL2 (α := α) B) η = 0) :
    (kronLeftL2 (β := β) (supportProj A) * kronRightL2 (α := α) (supportProj B)) η = 0 := by
  have h1 : kronRightL2 B (kronLeftL2 A η) = 0 := by
    calc
      kronRightL2 B (kronLeftL2 A η) = (kronRightL2 (α := α) B * kronLeftL2 (β := β) A) η := rfl
      _ = (kronLeftL2 (β := β) A * kronRightL2 (α := α) B) η := by
            rw [kronRightL2_mul_kronLeftL2]
      _ = 0 := h0
  have hrow0 : ∀ a : α, B (sliceRightL2 a (kronLeftL2 A η)) = 0 := by
    intro a
    apply lp.ext; funext b
    exact congrArg (fun f : L2Seq (α × β) => f (a, b)) h1
  have h2 : kronRightL2 (supportProj B) (kronLeftL2 A η) = 0 := by
    apply lp.ext; funext ⟨a, b⟩
    change (supportProj B (sliceRightL2 a (kronLeftL2 A η))) b = 0
    rw [supportProj_eq_zero_of_apply_eq_zero B (hrow0 a)]
    rfl
  have h3 : kronLeftL2 A (kronRightL2 (supportProj B) η) = 0 := by
    calc
      kronLeftL2 A (kronRightL2 (supportProj B) η)
          = (kronLeftL2 (β := β) A * kronRightL2 (α := α) (supportProj B)) η := rfl
      _ = (kronRightL2 (α := α) (supportProj B) * kronLeftL2 (β := β) A) η := by
            rw [← kronRightL2_mul_kronLeftL2]
      _ = 0 := h2
  have hcol0 : ∀ b : β, A (sliceLeftL2 b (kronRightL2 (supportProj B) η)) = 0 := by
    intro b
    apply lp.ext; funext a
    exact congrArg (fun f : L2Seq (α × β) => f (a, b)) h3
  apply lp.ext; funext ⟨a, b⟩
  change (supportProj A (sliceLeftL2 b (kronRightL2 (supportProj B) η))) a = 0
  rw [supportProj_eq_zero_of_apply_eq_zero A (hcol0 b)]
  rfl

/-- **Pythagorean Orthogonal-Projection Energy Bound on `ℓ²(α × β)`**:
If `{E_g}` and `{Q_g}` are families of orthogonal projections on `ℓ²(α)` and `ℓ²(β)` such that
`(E_g ⊗ Q_h) η = 0` for all distinct `g ≠ h` in a finite set `s`, then
`∑ g ∈ s, ‖(E_g ⊗ Q_g) η‖² ≤ ‖η‖²`. -/
theorem sum_norm_sq_kron_proj_le {V α β : Type*}
    (E : V → (L2Seq α →L[ℂ] L2Seq α))
    (Q : V → (L2Seq β →L[ℂ] L2Seq β))
    (hE_sa : ∀ g : V, star (E g) = E g)
    (hE_id : ∀ g : V, E g * E g = E g)
    (hQ_sa : ∀ g : V, star (Q g) = Q g)
    (hQ_id : ∀ g : V, Q g * Q g = Q g) :
    ∀ (s : Finset V) (η : L2Seq (α × β)),
      (∀ g ∈ s, ∀ h ∈ s, g ≠ h →
        (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q h)) η = 0) →
      ∑ g ∈ s, ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) η‖ ^ 2 ≤ ‖η‖ ^ 2 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro η _
      simp
  | @insert g₀ s' hg₀ ih =>
      intro η horth
      let P₀ : L2Seq (α × β) →L[ℂ] L2Seq (α × β) := kronRightL2 (Q g₀)
      have hP₀_sa : star P₀ = P₀ := by
        dsimp only [P₀]
        rw [kronRightL2_star, hQ_sa g₀]
      have hP₀_id : P₀ * P₀ = P₀ := by
        dsimp only [P₀]
        rw [← kronRightL2_mul, hQ_id g₀]
      let v₀ : L2Seq (α × β) := P₀ η
      let η' : L2Seq (α × β) := η - v₀
      have hpyth : ‖η‖ ^ 2 = ‖v₀‖ ^ 2 + ‖η'‖ ^ 2 := by
        have hinner0 : ⟪v₀, η'⟫_ℂ = 0 := by
          calc
            ⟪v₀, η'⟫_ℂ = ⟪P₀ η, (1 - P₀) η⟫_ℂ := rfl
            _ = ⟪η, (star P₀ * (1 - P₀)) η⟫_ℂ := by
                  simp only [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
            _ = 0 := by
                  rw [hP₀_sa, mul_sub, mul_one, hP₀_id, sub_self, zero_apply, inner_zero_right]
        have hsum_eq : v₀ + η' = η := add_sub_cancel v₀ η
        rw [← hsum_eq]
        have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v₀ η' hinner0
        nlinarith
      have hhead :
          ‖(kronLeftL2 (β := β) (E g₀) * kronRightL2 (α := α) (Q g₀)) η‖ ^ 2 ≤ ‖v₀‖ ^ 2 := by
        have hnormE : ‖kronLeftL2 (β := β) (E g₀)‖ ≤ 1 :=
          (opNorm_kronLeftL2_le (E g₀)).trans (norm_proj_le_one (hE_sa g₀) (hE_id g₀))
        have hle : ‖(kronLeftL2 (β := β) (E g₀) * kronRightL2 (α := α) (Q g₀)) η‖ ≤ ‖v₀‖ := by
          change ‖kronLeftL2 (E g₀) v₀‖ ≤ ‖v₀‖
          calc
            ‖kronLeftL2 (E g₀) v₀‖ ≤ ‖kronLeftL2 (β := β) (E g₀)‖ * ‖v₀‖ := le_opNorm _ _
            _ ≤ 1 * ‖v₀‖ := mul_le_mul_of_nonneg_right hnormE (norm_nonneg _)
            _ = ‖v₀‖ := one_mul _
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hv₀_kill : ∀ g ∈ s', ∀ h : V,
          (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q h)) v₀ = 0 := by
        intro g hg h
        have hne : g ≠ g₀ := fun hEq => hg₀ (hEq ▸ hg)
        have hEgv₀ : kronLeftL2 (E g) v₀ = 0 :=
          horth g (Finset.mem_insert_of_mem hg) g₀ (Finset.mem_insert_self g₀ s') hne
        calc
          (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q h)) v₀
              = (kronRightL2 (α := α) (Q h) * kronLeftL2 (β := β) (E g)) v₀ := by
                  rw [kronRightL2_mul_kronLeftL2]
          _ = kronRightL2 (Q h) (kronLeftL2 (E g) v₀) := rfl
          _ = 0 := by rw [hEgv₀, map_zero]
      have horth' : ∀ g ∈ s', ∀ h ∈ s', g ≠ h →
          (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q h)) η' = 0 := by
        intro g hg h hh hne
        dsimp only [η']
        rw [map_sub,
            horth g (Finset.mem_insert_of_mem hg) h (Finset.mem_insert_of_mem hh) hne,
            hv₀_kill g hg h, sub_zero]
      have hdiag_eq : ∀ g ∈ s',
          (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) η =
            (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) η' := by
        intro g hg
        have hsum_eq : η = v₀ + η' := (add_sub_cancel v₀ η).symm
        conv_lhs => rw [hsum_eq]
        rw [map_add, hv₀_kill g hg g, zero_add]
      rw [Finset.sum_insert hg₀, hpyth]
      refine add_le_add hhead ?_
      have hcongr :
          ∑ g ∈ s', ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) η‖ ^ 2 =
            ∑ g ∈ s', ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) η'‖ ^ 2 :=
        Finset.sum_congr rfl fun g hg => by rw [hdiag_eq g hg]
      rw [hcongr]
      exact ih η' horth'

/-- **Universal `√|V|` Upper Bound for Unrestricted Spatial Tensor-Product Models on `K_V`**:
For **any** (possibly infinite or uncountable) index types `α, β : Type*`, any finite vertex type
`V`, and any contraction-valid forward-closed bipartite spatial tensor-product model
`U_L g = kronLeftL2 (A g)`, `U_R h = kronRightL2 (B h)` on `ℓ²(α × β)` over `(⊤ : SimpleGraph V)`,
every achievable real right eigenvalue `lam` satisfies `lam ≤ √|V|`. -/
theorem contractionForward_spatialTensor_eigenvalue_le_sqrt_card {V α β : Type*} [Fintype V]
    {A : V → (L2Seq α →L[ℂ] L2Seq α)}
    {B : V → (L2Seq β →L[ℂ] L2Seq β)}
    {op : MeiburgNPOOperatorData V (L2Seq (α × β))}
    (hvalid : IsContractionForwardNPO (⊤ : SimpleGraph V) op)
    (hUL : ∀ g : V, op.U_L g = kronLeftL2 (A g))
    (hUR : ∀ h : V, op.U_R h = kronRightL2 (B h))
    {lam : ℝ} (hlam : HasHermitianSqEigenvalue (objectiveOp op) lam) :
    lam ≤ Real.sqrt (Fintype.card V : ℝ) := by
  rcases (hasRightEigenvalue_iff_hasHermitianSqEigenvalue hlam.1).mpr hlam with
      rfl | ⟨hpos, ψ₀, hψ₀, hMψ₀⟩
  · exact Real.sqrt_nonneg _
  · have hnorm_ne : ‖ψ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hψ₀
    let ψ : L2Seq (α × β) := ((‖ψ₀‖ : ℂ)⁻¹) • ψ₀
    have hnorm : ‖ψ‖ = 1 := by simp [ψ, norm_smul, hnorm_ne]
    have hMψ : objectiveOp op ψ = (lam : ℂ) • ψ := by
      dsimp only [ψ]; rw [map_smul, hMψ₀, smul_comm]
    have hDψ : op.D ψ = ψ := by
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have h1 : op.D ((lam : ℂ) • ψ) = (lam : ℂ) • ψ := by
        rw [← hMψ]
        unfold objectiveOp
        change (op.D * (op.D * (∑ g : V, op.U g g) * op.D)) ψ = _
        rw [← mul_assoc, ← mul_assoc, hvalid.1.diag_idem]
      rw [map_smul] at h1
      exact smul_right_injective _ hlamC h1
    let E : V → (L2Seq α →L[ℂ] L2Seq α) := fun g => supportProj (A g)
    let Q : V → (L2Seq β →L[ℂ] L2Seq β) := fun h => supportProj (B h)
    have horth : ∀ g ∈ (Finset.univ : Finset V), ∀ h ∈ (Finset.univ : Finset V), g ≠ h →
        (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q h)) ψ = 0 := by
      intro g _ h _ hne
      have hadj : (⊤ : SimpleGraph V).Adj g h := hne
      have hAB0 : (kronLeftL2 (β := β) (A g) * kronRightL2 (α := α) (B h)) ψ = 0 := by
        rw [← hUL g, ← hUR h, ← hvalid.1.prod_eq g h, ← hDψ]
        change (op.U g h * op.D) ψ = 0
        rw [hvalid.edge_mul_diag_eq_zero hadj, zero_apply]
      exact kron_supportProj_eq_zero_of_eq_zero (A g) (B h) hAB0
    have hpyth := sum_norm_sq_kron_proj_le E Q
      (fun g => supportProj_star (A g)) (fun g => supportProj_idem (A g))
      (fun h => supportProj_star (B h)) (fun h => supportProj_idem (B h))
      Finset.univ ψ horth
    rw [hnorm, one_pow] at hpyth
    have hterm_le : ∀ g : V,
        ‖op.U g g ψ‖ ≤ ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) ψ‖ := by
      intro g
      have hfactor :
          op.U g g = op.U g g * (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) := by
        rw [hvalid.1.prod_eq g g, hUL g, hUR g]
        calc
          kronLeftL2 (β := β) (A g) * kronRightL2 (α := α) (B g)
              = kronLeftL2 (β := β) (A g * E g) * kronRightL2 (α := α) (B g * Q g) := by
                  dsimp only [E, Q]
                  rw [mul_supportProj (A g), mul_supportProj (B g)]
          _ = (kronLeftL2 (β := β) (A g) * kronLeftL2 (β := β) (E g)) *
                (kronRightL2 (α := α) (B g) * kronRightL2 (α := α) (Q g)) := by
                  rw [kronLeftL2_mul, kronRightL2_mul]
          _ = kronLeftL2 (β := β) (A g) *
                (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (B g)) *
                kronRightL2 (α := α) (Q g) := by simp only [mul_assoc]
          _ = kronLeftL2 (β := β) (A g) *
                (kronRightL2 (α := α) (B g) * kronLeftL2 (β := β) (E g)) *
                kronRightL2 (α := α) (Q g) := by rw [kronRightL2_mul_kronLeftL2]
          _ = (kronLeftL2 (β := β) (A g) * kronRightL2 (α := α) (B g)) *
                (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) := by
                  simp only [mul_assoc]
      calc
        ‖op.U g g ψ‖
            = ‖(op.U g g) ((kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) ψ)‖ := by
                change ‖op.U g g ψ‖ =
                  ‖(op.U g g * (kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g))) ψ‖
                rw [← hfactor]
        _ ≤ ‖op.U g g‖ * ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) ψ‖ :=
              le_opNorm (op.U g g) ((kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) ψ)
        _ ≤ 1 * ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) ψ‖ :=
              mul_le_mul_of_nonneg_right (hvalid.1.norm_u_le_one g g) (norm_nonneg _)
        _ = ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) ψ‖ := one_mul _
    have hlam_le_sum :
        lam ≤ ∑ g : V, ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) ψ‖ := by
      calc
        lam = ‖(lam : ℂ) • ψ‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le, hnorm, mul_one]
        _ = ‖objectiveOp op ψ‖ := by rw [← hMψ]
        _ = ‖op.D ((∑ g : V, op.U g g) ψ)‖ := by
              unfold objectiveOp
              change ‖op.D ((∑ g : V, op.U g g) (op.D ψ))‖ = _
              rw [hDψ]
        _ ≤ ‖op.D‖ * ‖(∑ g : V, op.U g g) ψ‖ := le_opNorm _ _
        _ ≤ 1 * ‖∑ g : V, op.U g g ψ‖ := by
              rw [sum_apply]
              exact mul_le_mul_of_nonneg_right hvalid.1.norm_diag_le_one (norm_nonneg _)
        _ = ‖∑ g : V, op.U g g ψ‖ := one_mul _
        _ ≤ ∑ g : V, ‖op.U g g ψ‖ := norm_sum_le _ _
        _ ≤ ∑ g : V, ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) ψ‖ :=
              Finset.sum_le_sum fun g _ => hterm_le g
    have hsq : lam ^ 2 ≤ (Fintype.card V : ℝ) := by
      let f : V → ℝ := fun g =>
        ‖(kronLeftL2 (β := β) (E g) * kronRightL2 (α := α) (Q g)) ψ‖
      have hcs : (∑ g : V, f g) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ g : V, (f g) ^ 2 := by
        have hdiff : 0 ≤ ∑ g : V, ∑ h : V, (f g - f h) ^ 2 :=
          Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun h _ => sq_nonneg _
        have hexp : (∑ g : V, ∑ h : V, (f g - f h) ^ 2) =
            2 * ((Fintype.card V : ℝ) * ∑ g : V, (f g) ^ 2 - (∑ g : V, f g) ^ 2) := by
          have h1 : ∀ g : V, ∑ h : V, (f g - f h) ^ 2 =
              (Fintype.card V : ℝ) * (f g) ^ 2 - 2 * f g * (∑ h : V, f h) +
                ∑ h : V, (f h) ^ 2 := by
            intro g
            simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        linarith
      calc
        lam ^ 2 ≤ (∑ g : V, f g) ^ 2 := pow_le_pow_left₀ hpos.le hlam_le_sum 2
        _ ≤ (Fintype.card V : ℝ) * ∑ g : V, (f g) ^ 2 := hcs
        _ ≤ (Fintype.card V : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hpyth (Nat.cast_nonneg _)
        _ = (Fintype.card V : ℝ) := mul_one _
    calc
      lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hpos.le).symm
      _ ≤ Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_le_sqrt hsq

/-! ## Unrestricted spatial tensor-product score set, tier inclusions, and exact `√|V|` value -/

/-- Set of attained maximum real objective eigenvalues (`HasMaxHermitianSqEigenvalue`, equivalent
to `HasMaxRightEigenvalue`) across all unrestricted bipartite spatial tensor-product Hilbert spaces
`ℓ²(α × β) ≅ ℓ²(α) ⊗̂ ℓ²(β)` (`α, β : Type` in universe `0`) under Meiburg's §6.2 forward-closed
unmixed §6.4.1 / Appendix B partial-isometry NPO constraints (`IsMeiburgForwardNPO`). By Mathlib's
`exists_hilbertBasis`, every complex Hilbert space `E : Type` admits an orthonormal `HilbertBasis`
indexed by a subset type `α : Type` giving an isometric equivalence `E ≃ₗᵢ[ℂ] L2Seq α`, so
`L2Seq (α × β)` models all completed spatial tensor products `H_A ⊗̂ H_B` in universe `0`. -/
def forwardSpatialTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (α β : Type)
      (A : V → (L2Seq α →L[ℂ] L2Seq α))
      (B : V → (L2Seq β →L[ℂ] L2Seq β))
      (op : MeiburgNPOOperatorData V (L2Seq (α × β))),
      IsMeiburgForwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeftL2 (A g)) ∧
      (∀ h : V, op.U_R h = kronRightL2 (B h)) ∧
      HasMaxHermitianSqEigenvalue (objectiveOp op) lam }

/-- Unrestricted spatial tensor-product value of Meiburg's §6.2 forward-closed NPO
(`arXiv:2403.10985v1`, §6.2–6.3 & Conjecture 1), quantifying over all bipartite spatial
tensor-product Hilbert spaces `ℓ²(α) ⊗̂ ℓ²(β)` (`α, β : Type` in universe `0`). -/
def meiburgForwardSpatialTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (forwardSpatialTensorScoreSet G)

theorem zero_mem_forwardSpatialTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (0 : ℝ) ∈ forwardSpatialTensorScoreSet G :=
  Or.inl rfl

theorem forwardSpatialTensorScoreSet_subset_commuting {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    forwardSpatialTensorScoreSet G ⊆ forwardCommutingScoreSet G := by
  rintro lam (rfl | ⟨α, β, _, _, op, hvalid, _, _, hlam⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨L2Seq (α × β), inferInstance, inferInstance, inferInstance, op, hvalid, hlam⟩

theorem bddAbove_forwardSpatialTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove (forwardSpatialTensorScoreSet G) :=
  (bddAbove_forwardCommutingScoreSet G).mono (forwardSpatialTensorScoreSet_subset_commuting G)

theorem meiburgForwardSpatialTensorValue_le_commuting {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    meiburgForwardSpatialTensorValue G ≤ meiburgForwardCommutingValue G :=
  csSup_le_csSup (bddAbove_forwardCommutingScoreSet G)
    ⟨0, zero_mem_forwardSpatialTensorScoreSet G⟩
    (forwardSpatialTensorScoreSet_subset_commuting G)

/-! ### Finite-dimensional embedding into `forwardSpatialTensorScoreSet` -/

private lemma memℓp_fin {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    Memℓp (fun i : ι => v.ofLp i) 2 := by
  refine memℓp_gen' (C := ∑ i : ι, ‖v.ofLp i‖ ^ (2 : ℝ≥0∞).toReal) fun s => ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ =>
    Real.rpow_nonneg (norm_nonneg _) _

/-- Canonical continuous linear map `EuclideanSpace ℂ ι →L[ℂ] L2Seq ι` on finite index types. -/
def euclidToL2 {ι : Type*} [Fintype ι] : EuclideanSpace ℂ ι →L[ℂ] L2Seq ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨fun i => v.ofLp i, memℓp_fin v⟩
      map_add' := fun _ _ => by apply lp.ext; funext i; rfl
      map_smul' := fun _ _ => by apply lp.ext; funext i; rfl }

/-- Canonical inverse continuous linear map `L2Seq ι →L[ℂ] EuclideanSpace ℂ ι` on finite types. -/
def l2ToEuclid {ι : Type*} [Fintype ι] : L2Seq ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.mkContinuous
    { toFun := fun f => WithLp.toLp 2 (fun i => f i)
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }
    1
    (fun f => by
      rw [one_mul, EuclideanSpace.norm_eq]
      have h1 : ∑ i : ι, ‖f i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        simpa [two_toReal_eq] using
          lp.sum_rpow_le_norm_rpow two_toReal_gt_zero f (Finset.univ : Finset ι)
      calc
        Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) ≤ Real.sqrt (‖f‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = ‖f‖ := Real.sqrt_sq (norm_nonneg f))

private lemma euclidToL2_comp_l2ToEuclid {ι : Type*} [Fintype ι] :
    (euclidToL2 (ι := ι)).comp (l2ToEuclid (ι := ι)) = ContinuousLinearMap.id ℂ (L2Seq ι) := by
  ext f : 1; apply lp.ext; funext i; rfl

private lemma l2ToEuclid_comp_euclidToL2 {ι : Type*} [Fintype ι] :
    (l2ToEuclid (ι := ι)).comp (euclidToL2 (ι := ι)) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
  ext v i; rfl

private lemma adjoint_euclidToL2 {ι : Type*} [Fintype ι] :
    adjoint (euclidToL2 (ι := ι)) = l2ToEuclid (ι := ι) := by
  symm
  rw [eq_adjoint_iff]
  intro x y
  change ∑ i : ι, ⟪x i, y.ofLp i⟫_ℂ = ∑' i : ι, ⟪x i, (euclidToL2 y) i⟫_ℂ
  rw [tsum_fintype]
  rfl

private lemma adjoint_l2ToEuclid {ι : Type*} [Fintype ι] :
    adjoint (l2ToEuclid (ι := ι)) = euclidToL2 (ι := ι) := by
  rw [← adjoint_euclidToL2, adjoint_adjoint]

/-- Transport an operator on `EuclideanSpace ℂ ι` to `L2Seq ι`. -/
def conjEuclidL2 {ι : Type*} [Fintype ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : L2Seq ι →L[ℂ] L2Seq ι :=
  (euclidToL2 (ι := ι)).comp (T.comp (l2ToEuclid (ι := ι)))

private lemma conjEuclidL2_mul {ι : Type*} [Fintype ι]
    (T₁ T₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    conjEuclidL2 (T₁ * T₂) = conjEuclidL2 T₁ * conjEuclidL2 T₂ := by
  ext f : 1; apply lp.ext; funext i
  rfl

private lemma conjEuclidL2_star {ι : Type*} [Fintype ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    star (conjEuclidL2 T) = conjEuclidL2 (star T) := by
  dsimp only [conjEuclidL2]
  rw [star_eq_adjoint, star_eq_adjoint, adjoint_comp, adjoint_comp,
      adjoint_euclidToL2, adjoint_l2ToEuclid, comp_assoc]

private lemma conjEuclidL2_one {ι : Type*} [Fintype ι] :
    conjEuclidL2 (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) = 1 := by
  ext f : 1; apply lp.ext; funext i; rfl

private lemma conjEuclidL2_zero {ι : Type*} [Fintype ι] :
    conjEuclidL2 (0 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) = 0 := by
  ext f : 1; apply lp.ext; funext i; rfl

private lemma conjEuclidL2_sub {ι : Type*} [Fintype ι]
    (T₁ T₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    conjEuclidL2 (T₁ - T₂) = conjEuclidL2 T₁ - conjEuclidL2 T₂ := by
  ext f : 1; apply lp.ext; funext i; rfl

private lemma conjEuclidL2_sum {ι γ : Type*} [Fintype ι] (s : Finset γ)
    (T : γ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) :
    conjEuclidL2 (∑ c ∈ s, T c) = ∑ c ∈ s, conjEuclidL2 (T c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conjEuclidL2_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      ext f : 1; apply lp.ext; funext i
      change ((T a + ∑ c ∈ s, T c) (l2ToEuclid f)).ofLp i =
        (T a (l2ToEuclid f)).ofLp i + ((∑ c ∈ s, T c) (l2ToEuclid f)).ofLp i
      rfl

private lemma inner_conjEuclidL2 {ι : Type*} [Fintype ι]
    (P : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (x y : L2Seq ι) :
    ⟪conjEuclidL2 P x, y⟫_ℂ = ⟪P (l2ToEuclid x), l2ToEuclid y⟫_ℂ := by
  change (∑' i : ι, ⟪(P (l2ToEuclid x)).ofLp i, y i⟫_ℂ) =
    ∑ i : ι, ⟪(P (l2ToEuclid x)).ofLp i, (l2ToEuclid y).ofLp i⟫_ℂ
  rw [tsum_fintype]
  rfl

private lemma conjEuclidL2_mono {ι : Type*} [Fintype ι]
    {T₁ T₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (h : T₁ ≤ T₂) :
    conjEuclidL2 T₁ ≤ conjEuclidL2 T₂ := by
  rw [ContinuousLinearMap.le_def] at h ⊢
  rw [← conjEuclidL2_sub]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change ⟪conjEuclidL2 (T₂ - T₁) x, y⟫_ℂ = ⟪x, conjEuclidL2 (T₂ - T₁) y⟫_ℂ
    have hL := inner_conjEuclidL2 (T₂ - T₁) x y
    have hR : ⟪x, conjEuclidL2 (T₂ - T₁) y⟫_ℂ =
        ⟪l2ToEuclid x, (T₂ - T₁) (l2ToEuclid y)⟫_ℂ := by
      change (∑' i : ι, ⟪x i, ((T₂ - T₁) (l2ToEuclid y)).ofLp i⟫_ℂ) =
        ∑ i : ι, ⟪(l2ToEuclid x).ofLp i, ((T₂ - T₁) (l2ToEuclid y)).ofLp i⟫_ℂ
      rw [tsum_fintype]
      rfl
    rw [hL, hR]
    exact h.1 (l2ToEuclid x) (l2ToEuclid y)
  · simp only [ContinuousLinearMap.reApplyInnerSelf, inner_conjEuclidL2]
    exact h.2 (l2ToEuclid x)

private lemma conjEuclidL2_kronLeft {dA dB : ℕ}
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) :
    conjEuclidL2 (kronLeft (dB := dB) T) = kronLeftL2 (β := Fin dB) (conjEuclidL2 T) := by
  ext f : 1; apply lp.ext; funext ⟨a, b⟩
  change (T (sliceLeft b (l2ToEuclid f))).ofLp a =
    (T (l2ToEuclid (sliceLeftL2 b f))).ofLp a
  have hs : sliceLeft b (l2ToEuclid f) = l2ToEuclid (sliceLeftL2 b f) := by ext a'; rfl
  rw [hs]

private lemma conjEuclidL2_kronRight {dA dB : ℕ}
    (R : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    conjEuclidL2 (kronRight (dA := dA) R) = kronRightL2 (α := Fin dA) (conjEuclidL2 R) := by
  ext f : 1; apply lp.ext; funext ⟨a, b⟩
  change (R (sliceRight a (l2ToEuclid f))).ofLp b =
    (R (l2ToEuclid (sliceRightL2 a f))).ofLp b
  have hs : sliceRight a (l2ToEuclid f) = l2ToEuclid (sliceRightL2 a f) := by ext b'; rfl
  rw [hs]

private lemma hasRightEigenvalue_conjEuclidL2 {ι : Type*} [Fintype ι]
    (M : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (mu : ℝ) :
    HasRightEigenvalue (conjEuclidL2 M) mu ↔ HasRightEigenvalue M mu := by
  constructor
  · rintro (rfl | ⟨hpos, ψ, hψ, hMψ⟩)
    · exact Or.inl rfl
    · right
      refine ⟨hpos, l2ToEuclid ψ, ?_, ?_⟩
      · intro h0
        apply hψ
        have h1 : euclidToL2 (l2ToEuclid ψ) = ψ := by
          change ((euclidToL2 (ι := ι)).comp (l2ToEuclid (ι := ι))) ψ = ψ
          rw [euclidToL2_comp_l2ToEuclid]; rfl
        rw [← h1, h0, map_zero]
      · have h1 : l2ToEuclid (conjEuclidL2 M ψ) = M (l2ToEuclid ψ) := by
          ext i; rfl
        rw [← h1, hMψ, map_smul]
  · rintro (rfl | ⟨hpos, v, hv, hMv⟩)
    · exact Or.inl rfl
    · right
      refine ⟨hpos, euclidToL2 v, ?_, ?_⟩
      · intro h0
        apply hv
        have h1 : l2ToEuclid (euclidToL2 v) = v := by ext i; rfl
        rw [← h1, h0, map_zero]
      · have h1 : conjEuclidL2 M (euclidToL2 v) = euclidToL2 (M v) := by
          have hl : l2ToEuclid (euclidToL2 v) = v := by ext i; rfl
          change euclidToL2 (M (l2ToEuclid (euclidToL2 v))) = euclidToL2 (M v)
          rw [hl]
        rw [h1, hMv, map_smul]

theorem forwardFiniteTensorScoreSet_subset_spatialTensor {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    forwardFiniteTensorScoreSet G ⊆ forwardSpatialTensorScoreSet G := by
  rintro lam (rfl | ⟨dA, dB, A, B, op, hvalid, hUL, hUR, hlam⟩)
  · exact Or.inl rfl
  · right
    let opL2 : MeiburgNPOOperatorData V (L2Seq (Fin dA × Fin dB)) :=
      { U_L := fun g => conjEuclidL2 (op.U_L g)
        U_R := fun h => conjEuclidL2 (op.U_R h)
        U := fun g h => conjEuclidL2 (op.U g h)
        S := conjEuclidL2 op.S
        D := conjEuclidL2 op.D
        F := conjEuclidL2 op.F }
    have hcore : IsMeiburgCoreValid G opL2 :=
      { comm := fun g h => by
          dsimp only [opL2]; rw [← conjEuclidL2_mul, ← conjEuclidL2_mul, hvalid.1.comm g h]
        prod_eq := fun g h => by
          dsimp only [opL2]; rw [← conjEuclidL2_mul, hvalid.1.prod_eq g h]
        ul_dom_le := fun g => by
          dsimp only [opL2]
          rw [conjEuclidL2_star, ← conjEuclidL2_mul]
          exact ⟨by simpa [conjEuclidL2_zero] using conjEuclidL2_mono (hvalid.1.ul_dom_le g).1,
                 by simpa [conjEuclidL2_one] using conjEuclidL2_mono (hvalid.1.ul_dom_le g).2⟩
        ul_cod_le := fun g => by
          dsimp only [opL2]
          rw [conjEuclidL2_star, ← conjEuclidL2_mul]
          exact ⟨by simpa [conjEuclidL2_zero] using conjEuclidL2_mono (hvalid.1.ul_cod_le g).1,
                 by simpa [conjEuclidL2_one] using conjEuclidL2_mono (hvalid.1.ul_cod_le g).2⟩
        ul_partialIso := fun g => by
          dsimp only [opL2]
          rw [conjEuclidL2_star, ← conjEuclidL2_mul, ← conjEuclidL2_mul, hvalid.1.ul_partialIso g]
        ur_dom_le := fun h => by
          dsimp only [opL2]
          rw [conjEuclidL2_star, ← conjEuclidL2_mul]
          exact ⟨by simpa [conjEuclidL2_zero] using conjEuclidL2_mono (hvalid.1.ur_dom_le h).1,
                 by simpa [conjEuclidL2_one] using conjEuclidL2_mono (hvalid.1.ur_dom_le h).2⟩
        ur_cod_le := fun h => by
          dsimp only [opL2]
          rw [conjEuclidL2_star, ← conjEuclidL2_mul]
          exact ⟨by simpa [conjEuclidL2_zero] using conjEuclidL2_mono (hvalid.1.ur_cod_le h).1,
                 by simpa [conjEuclidL2_one] using conjEuclidL2_mono (hvalid.1.ur_cod_le h).2⟩
        ur_partialIso := fun h => by
          dsimp only [opL2]
          rw [conjEuclidL2_star, ← conjEuclidL2_mul, ← conjEuclidL2_mul, hvalid.1.ur_partialIso h]
        swap_selfAdjoint := by
          dsimp only [opL2]; rw [conjEuclidL2_star, hvalid.1.swap_selfAdjoint]
        swap_sq := by
          dsimp only [opL2]; rw [← conjEuclidL2_mul, hvalid.1.swap_sq, conjEuclidL2_one]
        swap_intertwine := fun g => by
          dsimp only [opL2]; rw [← conjEuclidL2_mul, ← conjEuclidL2_mul, hvalid.1.swap_intertwine g]
        diag_selfAdjoint := by
          dsimp only [opL2]; rw [conjEuclidL2_star, hvalid.1.diag_selfAdjoint]
        diag_idem := by
          dsimp only [opL2]; rw [← conjEuclidL2_mul, hvalid.1.diag_idem]
        final_selfAdjoint := by
          dsimp only [opL2]; rw [conjEuclidL2_star, hvalid.1.final_selfAdjoint]
        final_idem := by
          dsimp only [opL2]; rw [← conjEuclidL2_mul, hvalid.1.final_idem]
        swap_comm_diag := by
          dsimp only [opL2]; rw [← conjEuclidL2_mul, ← conjEuclidL2_mul, hvalid.1.swap_comm_diag]
        swap_comm_final := by
          dsimp only [opL2]; rw [← conjEuclidL2_mul, ← conjEuclidL2_mul, hvalid.1.swap_comm_final]
        diag_comm_final := by
          dsimp only [opL2]; rw [← conjEuclidL2_mul, ← conjEuclidL2_mul, hvalid.1.diag_comm_final]
        diag_le_final := conjEuclidL2_mono hvalid.1.diag_le_final
        diag_closed := fun g => by
          dsimp only [opL2]
          rw [conjEuclidL2_star]
          repeat rw [← conjEuclidL2_mul]
          rw [hvalid.1.diag_closed g]
        confusable_orth := fun g h hadj => by
          dsimp only [opL2]
          rw [conjEuclidL2_star]
          repeat rw [← conjEuclidL2_mul]
          rw [hvalid.1.confusable_orth g h hadj, conjEuclidL2_zero] }
    have hfwd : IsForwardFinalClosed G opL2 :=
      ⟨fun g => by
          dsimp only [opL2]; rw [conjEuclidL2_star]
          repeat rw [← conjEuclidL2_mul]
          rw [hvalid.2.1 g],
       fun g h hadj => by
          dsimp only [opL2]; rw [conjEuclidL2_star]
          repeat rw [← conjEuclidL2_mul]
          rw [hvalid.2.2 g h hadj]⟩
    have hobj : objectiveOp opL2 = conjEuclidL2 (objectiveOp op) := by
      unfold objectiveOp
      dsimp only [opL2]
      rw [← conjEuclidL2_sum, ← conjEuclidL2_mul, ← conjEuclidL2_mul]
    have hscore : HasMaxHermitianSqEigenvalue (objectiveOp opL2) lam := by
      rw [← hasMaxRightEigenvalue_iff_hasMaxHermitianSqEigenvalue, hobj]
      have hmax := (hasMaxRightEigenvalue_iff_hasMaxHermitianSqEigenvalue).mpr hlam
      exact ⟨(hasRightEigenvalue_conjEuclidL2 _ _).mpr hmax.1,
        fun mu hmu => hmax.2 mu ((hasRightEigenvalue_conjEuclidL2 _ _).mp hmu)⟩
    refine ⟨Fin dA, Fin dB, fun g => conjEuclidL2 (A g), fun h => conjEuclidL2 (B h),
      opL2, ⟨hcore, hfwd⟩, ?_, ?_, hscore⟩
    · intro g; dsimp only [opL2]; rw [hUL g, conjEuclidL2_kronLeft]
    · intro h; dsimp only [opL2]; rw [hUR h, conjEuclidL2_kronRight]

theorem meiburgForwardFiniteTensorValue_le_spatialTensor {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    meiburgForwardFiniteTensorValue G ≤ meiburgForwardSpatialTensorValue G :=
  csSup_le_csSup (bddAbove_forwardSpatialTensorScoreSet G)
    ⟨0, Or.inl rfl⟩
    (forwardFiniteTensorScoreSet_subset_spatialTensor G)

/-! ### Exact `√|V|` spatial tensor-product evaluation via `attainedFockNPO` -/

/-- Single-factor Fock prepend operator `(A_g φ)(w) = if allowStep g₀ P g |w| then φ(g :: w) else 0`
on `ℓ²(List V)`. -/
def fockFactorOp {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (g : V) :
    L2Seq (List V) →L[ℂ] L2Seq (List V) :=
  maskCLM (fun w : List V => allowStep g₀ P g w.length) *
    pullCLM (fun w : List V => g :: w) (fun _ _ h => by injection h)

theorem attainedFockNPO_UL_eq_kronLeftL2 {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (g : V) :
    (attainedFockNPO V g₀ P).U_L g = kronLeftL2 (fockFactorOp g₀ P g) := by
  ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
  rfl

theorem attainedFockNPO_UR_eq_kronRightL2 {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (h : V) :
    (attainedFockNPO V g₀ P).U_R h = kronRightL2 (fockFactorOp g₀ P h) := by
  ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
  rfl

private lemma sqrt_le_of_forall_fockPow_le {k : ℕ} (hk2 : 2 ≤ k) {B : ℝ}
    (hB : ∀ P : ℕ, fockMaxEigenvalue (Fin k) P ≤ B) :
    Real.sqrt (k : ℝ) ≤ B := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  by_contra hgt
  have hlt : B < Real.sqrt (k : ℝ) := lt_of_not_ge hgt
  have hB0 : 0 ≤ B := le_trans (fockMaxEigenvalue_pos (V := Fin k) 0).le (hB 0)
  have hsq_lt : B ^ 2 < (k : ℝ) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    calc
      B ^ 2 < (Real.sqrt (k : ℝ)) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (k : ℝ)]
      _ = (k : ℝ) := Real.sq_sqrt hk0
  have hB_pos : 0 < B := by
    have h0 := hB 0
    unfold fockMaxEigenvalue at h0
    simp at h0
    linarith
  have hratio_gt1 : 1 < (k : ℝ) / (B ^ 2) := (one_lt_div (pow_pos hB_pos 2)).mpr hsq_lt
  let δ : ℝ := (k : ℝ) / (B ^ 2) - 1
  have hδ : 0 < δ := sub_pos.mpr hratio_gt1
  have hbern_all : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        have hm : 0 ≤ (m : ℝ) * δ ^ 2 := by positivity
        calc
          1 + ((m + 1 : ℕ) : ℝ) * δ = (1 + (m : ℝ) * δ) * (1 + δ) - (m : ℝ) * δ ^ 2 := by
                push_cast; ring
          _ ≤ (1 + (m : ℝ) * δ) * (1 + δ) := by linarith
          _ ≤ (1 + δ) ^ m * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
          _ = (1 + δ) ^ (m + 1) := (pow_succ _ _).symm
  obtain ⟨P, hP⟩ := exists_nat_gt (((k : ℝ) - 1) / δ)
  have hbern : 1 + (P : ℝ) * δ ≤ (1 + δ) ^ P := hbern_all P
  have hk_lt : (k : ℝ) < (1 + δ) ^ P := by
    have h1 : (k : ℝ) - 1 < (P : ℝ) * δ := (div_lt_iff₀ hδ).mp hP
    linarith
  have h1δ : 1 + δ = (k : ℝ) / (B ^ 2) := by simp [δ]
  rw [h1δ, div_pow, ← pow_mul] at hk_lt
  have hB2P : B ^ (2 * P) * (k : ℝ) < (k : ℝ) ^ P := by
    have hpos_den : 0 < B ^ (2 * P) := pow_pos hB_pos _
    have := (lt_div_iff₀ hpos_den).mp hk_lt
    nlinarith
  have hBP1 : B ^ (2 * (P + 1)) < (k : ℝ) ^ P := by
    have hB2_lt_k : B ^ 2 < (k : ℝ) := hsq_lt
    calc
      B ^ (2 * (P + 1)) = B ^ (2 * P) * B ^ 2 := by
            have : 2 * (P + 1) = 2 * P + 2 := by ring
            rw [this, pow_add]
      _ ≤ B ^ (2 * P) * (k : ℝ) := mul_le_mul_of_nonneg_left hB2_lt_k.le (pow_nonneg hB0 _)
      _ < (k : ℝ) ^ P := hB2P
  have hΛ_le : fockMaxEigenvalue (Fin k) P ≤ B := hB P
  have hΛ_pow : (fockMaxEigenvalue (Fin k) P) ^ (2 * (P + 1)) ≤ B ^ (2 * (P + 1)) :=
    pow_le_pow_left₀ (fockMaxEigenvalue_pos (V := Fin k) P).le hΛ_le _
  rw [fockMaxEigenvalue_pow_two_mul_succ, Fintype.card_fin] at hΛ_pow
  linarith

/-- For every nonempty finite simple graph `G : SimpleGraph V`,
`√|V| ≤ meiburgForwardSpatialTensorValue G`. -/
theorem sqrt_card_le_meiburgForwardSpatialTensorValue {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    Real.sqrt (Fintype.card V : ℝ) ≤ meiburgForwardSpatialTensorValue G := by
  classical
  let k : ℕ := Fintype.card V
  have hk1 : 1 ≤ k := Fintype.card_pos
  rcases eq_or_lt_of_le hk1 with h1 | hk_gt1
  · have hcard1 : (Fintype.card V : ℝ) = 1 := by
      have : Fintype.card V = 1 := h1.symm
      exact_mod_cast this
    rw [hcard1, Real.sqrt_one]
    exact le_csSup (bddAbove_forwardSpatialTensorScoreSet G)
      (forwardFiniteTensorScoreSet_subset_spatialTensor G (one_mem_finiteTensorScoreSets G).1)
  · have hk2 : 2 ≤ k := hk_gt1
    let e : V ≃ Fin k := Fintype.equivFin V
    let g₀ : Fin k := ⟨0, by omega⟩
    have hcard_fin : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk2
    have hcard_eq : (Fintype.card V : ℝ) = (k : ℝ) := rfl
    rw [hcard_eq]
    refine sqrt_le_of_forall_fockPow_le hk2 fun P => ?_
    have hval' := (attainedFockNPO_valid (V := Fin k) g₀ P (⊤ : SimpleGraph (Fin k))).1
    let opV : MeiburgNPOOperatorData V (L2Seq (List (Fin k) × List (Fin k))) :=
      { U_L := fun g => (attainedFockNPO (Fin k) g₀ P).U_L (e g)
        U_R := fun h => (attainedFockNPO (Fin k) g₀ P).U_R (e h)
        U := fun g h => (attainedFockNPO (Fin k) g₀ P).U (e g) (e h)
        S := (attainedFockNPO (Fin k) g₀ P).S
        D := (attainedFockNPO (Fin k) g₀ P).D
        F := (attainedFockNPO (Fin k) g₀ P).F }
    have hvalidV : IsMeiburgForwardNPO G opV :=
      { left :=
          { comm := fun g h => hval'.1.comm (e g) (e h)
            prod_eq := fun g h => hval'.1.prod_eq (e g) (e h)
            ul_dom_le := fun g => hval'.1.ul_dom_le (e g)
            ul_cod_le := fun g => hval'.1.ul_cod_le (e g)
            ul_partialIso := fun g => hval'.1.ul_partialIso (e g)
            ur_dom_le := fun h => hval'.1.ur_dom_le (e h)
            ur_cod_le := fun h => hval'.1.ur_cod_le (e h)
            ur_partialIso := fun h => hval'.1.ur_partialIso (e h)
            swap_selfAdjoint := hval'.1.swap_selfAdjoint
            swap_sq := hval'.1.swap_sq
            swap_intertwine := fun g => hval'.1.swap_intertwine (e g)
            diag_selfAdjoint := hval'.1.diag_selfAdjoint
            diag_idem := hval'.1.diag_idem
            final_selfAdjoint := hval'.1.final_selfAdjoint
            final_idem := hval'.1.final_idem
            swap_comm_diag := hval'.1.swap_comm_diag
            swap_comm_final := hval'.1.swap_comm_final
            diag_comm_final := hval'.1.diag_comm_final
            diag_le_final := hval'.1.diag_le_final
            diag_closed := fun g => hval'.1.diag_closed (e g)
            confusable_orth := fun g h hadj =>
              hval'.1.confusable_orth (e g) (e h) (e.injective.ne (G.ne_of_adj hadj)) }
        right :=
          ⟨fun g => hval'.2.1 (e g),
           fun g h hadj => hval'.2.2 (e g) (e h) (e.injective.ne (G.ne_of_adj hadj))⟩ }
    have hobj_eq : objectiveOp opV = objectiveOp (attainedFockNPO (Fin k) g₀ P) := by
      unfold objectiveOp
      dsimp only [opV]
      congr 1; congr 1
      exact Equiv.sum_comp e (fun g => (attainedFockNPO (Fin k) g₀ P).U g g)
    have hscore : HasMaxHermitianSqEigenvalue (objectiveOp opV) (fockMaxEigenvalue (Fin k) P) := by
      rw [hobj_eq]
      exact attainedFockNPO_hasMaxHermitianSqEigenvalue hcard_fin g₀ P
    have hmem : fockMaxEigenvalue (Fin k) P ∈ forwardSpatialTensorScoreSet G :=
      Or.inr ⟨List (Fin k), List (Fin k),
        fun g => fockFactorOp g₀ P (e g),
        fun h => fockFactorOp g₀ P (e h),
        opV, hvalidV,
        fun g => attainedFockNPO_UL_eq_kronLeftL2 g₀ P (e g),
        fun h => attainedFockNPO_UR_eq_kronRightL2 g₀ P (e h),
        hscore⟩
    exact le_csSup (bddAbove_forwardSpatialTensorScoreSet G) hmem

theorem meiburgForwardSpatialTensorValue_top_le_sqrt_card {V : Type*} [Fintype V] :
    meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) ≤ Real.sqrt (Fintype.card V : ℝ) := by
  apply csSup_le ⟨0, zero_mem_forwardSpatialTensorScoreSet _⟩
  rintro lam (rfl | ⟨α, β, A, B, op, hvalid, hUL, hUR, hlam⟩)
  · exact Real.sqrt_nonneg _
  · exact contractionForward_spatialTensor_eigenvalue_le_sqrt_card
      hvalid.toContractionForwardNPO hUL hUR hlam.toHasHermitianSqEigenvalue

/-- **Exact Unrestricted Spatial Tensor-Product Value on Complete Graphs**:
For every nonempty finite vertex type `V`, the unrestricted (infinite-dimensional) spatial
tensor-product supremum of Meiburg's §6.2 forward-closed NPO on `(⊤ : SimpleGraph V)` equals
`√|V|`. -/
theorem meiburgForwardSpatialTensorValue_top_eq_sqrt_card {V : Type*} [Fintype V] [Nonempty V] :
    meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) = Real.sqrt (Fintype.card V : ℝ) :=
  le_antisymm meiburgForwardSpatialTensorValue_top_le_sqrt_card
    (sqrt_card_le_meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V))

end

end TruthMines.ShannonCapacityComputability
