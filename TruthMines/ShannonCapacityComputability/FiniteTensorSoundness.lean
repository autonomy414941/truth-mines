import TruthMines.ShannonCapacityComputability.OperatorProjections
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Finite-Dimensional Tensor-Product Soundness and Exact Value on Complete Graphs

Formalizes the finite-dimensional tensor-product values `meiburgForwardFiniteTensorValue G` and
`meiburgBackwardFiniteTensorValue G` over arbitrary finite bipartite Hilbert spaces
`ℂ^{d_A} ⊗ ℂ^{d_B}` (`EuclideanSpace ℂ (Fin dA × Fin dB)`), where `U_{g,0} = A_g ⊗ I_{d_B}` and
`U_{0,h} = I_{d_A} ⊗ B_h`.

Proves unconditionally that for **every** nonempty finite vertex type `V`, on the complete graph
`⊤ : SimpleGraph V` (`K_{|V|}`, where `shannonCapacity ⊤ = 1`), **both** finite-dimensional
tensor-product values equal `1`:
* `meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1`
* `meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph V) = 1`

The upper bound `lam ≤ 1` holds across all finite dimensions `dA, dB : ℕ`: for any word length `n`,
the `|V|^n × |V|^n` correlation matrix `K(w, u) = ⟪ψ, (A_w ⊗ B_u) ψ⟫` is diagonal (`K(w, u) = 0`
for `w ≠ u`) and decomposes into a sum of `(dA * dB)²` rank-one outer products, forcing at most
`(dA * dB)²` diagonal entries to be nonzero and hence `lam ^ n ≤ (dA * dB)²` for all `n : ℕ`.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph ContinuousLinearMap InnerProductSpace RCLike
open scoped ComplexConjugate

noncomputable section

/-! ## Finite-dimensional bipartite Kronecker operators `A ⊗ I` and `I ⊗ B` -/

/-- Left slice `a ↦ ψ (a, b)` of a bipartite vector `ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}`. -/
def sliceLeft {dA dB : ℕ} (b : Fin dB)
    (ψ : EuclideanSpace ℂ (Fin dA × Fin dB)) : EuclideanSpace ℂ (Fin dA) :=
  WithLp.toLp 2 (fun a => ψ.ofLp (a, b))

/-- Right slice `b ↦ ψ (a, b)` of a bipartite vector `ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}`. -/
def sliceRight {dA dB : ℕ} (a : Fin dA)
    (ψ : EuclideanSpace ℂ (Fin dA × Fin dB)) : EuclideanSpace ℂ (Fin dB) :=
  WithLp.toLp 2 (fun b => ψ.ofLp (a, b))

/-- Left tensor factor `T ⊗ I_{dB}` on `EuclideanSpace ℂ (Fin dA × Fin dB)`. -/
def kronLeft {dA dB : ℕ}
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) :
    EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA × Fin dB) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 (fun p => (T (sliceLeft p.2 ψ)).ofLp p.1)
      map_add' := fun ψ₁ ψ₂ => by
        ext p
        have hslice : sliceLeft p.2 (ψ₁ + ψ₂) = sliceLeft p.2 ψ₁ + sliceLeft p.2 ψ₂ := by
          ext a; rfl
        change (T (sliceLeft p.2 (ψ₁ + ψ₂))).ofLp p.1 =
          (T (sliceLeft p.2 ψ₁)).ofLp p.1 + (T (sliceLeft p.2 ψ₂)).ofLp p.1
        rw [hslice, map_add]
        rfl
      map_smul' := fun c ψ => by
        ext p
        have hslice : sliceLeft p.2 (c • ψ) = c • sliceLeft p.2 ψ := by
          ext a; rfl
        change (T (sliceLeft p.2 (c • ψ))).ofLp p.1 = c * (T (sliceLeft p.2 ψ)).ofLp p.1
        rw [hslice, map_smul]
        rfl }

/-- Right tensor factor `I_{dA} ⊗ R` on `EuclideanSpace ℂ (Fin dA × Fin dB)`. -/
def kronRight {dA dB : ℕ}
    (R : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dA × Fin dB) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 (fun p => (R (sliceRight p.1 ψ)).ofLp p.2)
      map_add' := fun ψ₁ ψ₂ => by
        ext p
        have hslice : sliceRight p.1 (ψ₁ + ψ₂) = sliceRight p.1 ψ₁ + sliceRight p.1 ψ₂ := by
          ext b; rfl
        change (R (sliceRight p.1 (ψ₁ + ψ₂))).ofLp p.2 =
          (R (sliceRight p.1 ψ₁)).ofLp p.2 + (R (sliceRight p.1 ψ₂)).ofLp p.2
        rw [hslice, map_add]
        rfl
      map_smul' := fun c ψ => by
        ext p
        have hslice : sliceRight p.1 (c • ψ) = c • sliceRight p.1 ψ := by
          ext b; rfl
        change (R (sliceRight p.1 (c • ψ))).ofLp p.2 = c * (R (sliceRight p.1 ψ)).ofLp p.2
        rw [hslice, map_smul]
        rfl }

/-- Swap operator `S (ψ)(a, b) = ψ(b, a)` on `EuclideanSpace ℂ (Fin d × Fin d)`. -/
def swapBipartite (d : ℕ) :
    EuclideanSpace ℂ (Fin d × Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => WithLp.toLp 2 (fun p => ψ.ofLp (p.2, p.1))
      map_add' := fun _ _ => by ext p; rfl
      map_smul' := fun _ _ => by ext p; rfl }

theorem kronLeft_apply_ofLp {dA dB : ℕ}
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (ψ : EuclideanSpace ℂ (Fin dA × Fin dB)) (a : Fin dA) (b : Fin dB) :
    (kronLeft T ψ).ofLp (a, b) = (T (sliceLeft b ψ)).ofLp a := rfl

theorem kronRight_apply_ofLp {dA dB : ℕ}
    (R : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Fin dB)) (a : Fin dA) (b : Fin dB) :
    (kronRight R ψ).ofLp (a, b) = (R (sliceRight a ψ)).ofLp b := rfl

@[simp]
theorem kronLeft_zero (dA dB : ℕ) :
    kronLeft (dB := dB) (0 : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) = 0 := by
  ext ψ ⟨a, b⟩
  rfl

@[simp]
theorem kronRight_zero (dA dB : ℕ) :
    kronRight (dA := dA) (0 : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) = 0 := by
  ext ψ ⟨a, b⟩
  rfl

@[simp]
theorem kronLeft_one (dA dB : ℕ) :
    kronLeft (dB := dB) (1 : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) = 1 := by
  ext ψ ⟨a, b⟩
  rfl

@[simp]
theorem kronRight_one (dA dB : ℕ) :
    kronRight (dA := dA) (1 : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) = 1 := by
  ext ψ ⟨a, b⟩
  rfl

theorem kronLeft_mul {dA dB : ℕ}
    (T₁ T₂ : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) :
    kronLeft (dB := dB) (T₁ * T₂) = kronLeft T₁ * kronLeft T₂ := by
  ext ψ ⟨a, b⟩
  have hs : sliceLeft b (kronLeft T₂ ψ) = T₂ (sliceLeft b ψ) := by ext a'; rfl
  change (kronLeft (T₁ * T₂) ψ).ofLp (a, b) = (kronLeft T₁ (kronLeft T₂ ψ)).ofLp (a, b)
  rw [kronLeft_apply_ofLp, kronLeft_apply_ofLp, hs, mul_apply_eq_comp]

theorem kronRight_mul {dA dB : ℕ}
    (R₁ R₂ : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    kronRight (dA := dA) (R₁ * R₂) = kronRight R₁ * kronRight R₂ := by
  ext ψ ⟨a, b⟩
  have hs : sliceRight a (kronRight R₂ ψ) = R₂ (sliceRight a ψ) := by ext b'; rfl
  change (kronRight (R₁ * R₂) ψ).ofLp (a, b) = (kronRight R₁ (kronRight R₂ ψ)).ofLp (a, b)
  rw [kronRight_apply_ofLp, kronRight_apply_ofLp, hs, mul_apply_eq_comp]

/-- Basis expansion `v = ∑ i, v_i • e_i` in `EuclideanSpace ℂ (Fin d)`. -/
theorem euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    v = ∑ i : Fin d, (v.ofLp i) • EuclideanSpace.single i (1 : ℂ) := by
  ext j
  change v.ofLp j = (∑ i : Fin d, (v.ofLp i) • EuclideanSpace.single i (1 : ℂ)).ofLp j
  simp [Pi.single_apply]

/-- Matrix-entry expansion of `(T v).ofLp a` on `EuclideanSpace ℂ (Fin d)`. -/
theorem clm_apply_ofLp_eq_sum {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (v : EuclideanSpace ℂ (Fin d)) (a : Fin d) :
    (T v).ofLp a = ∑ a' : Fin d, v.ofLp a' * (T (EuclideanSpace.single a' (1 : ℂ))).ofLp a := by
  conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]
  change (∑ a' : Fin d, T ((v.ofLp a') • EuclideanSpace.single a' (1 : ℂ))).ofLp a = _
  simp_rw [map_smul]
  simp

theorem kronRight_mul_kronLeft {dA dB : ℕ}
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (R : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    kronRight R * kronLeft T = kronLeft T * kronRight R := by
  ext ψ ⟨a, b⟩
  change (kronRight R (kronLeft T ψ)).ofLp (a, b) = (kronLeft T (kronRight R ψ)).ofLp (a, b)
  rw [kronRight_apply_ofLp, kronLeft_apply_ofLp,
      clm_apply_ofLp_eq_sum R (sliceRight a (kronLeft T ψ)) b,
      clm_apply_ofLp_eq_sum T (sliceLeft b (kronRight R ψ)) a]
  have hL : ∀ b' : Fin dB, (sliceRight a (kronLeft T ψ)).ofLp b' =
      ∑ a' : Fin dA, ψ.ofLp (a', b') * (T (EuclideanSpace.single a' (1 : ℂ))).ofLp a := by
    intro b'
    change (T (sliceLeft b' ψ)).ofLp a = _
    rw [clm_apply_ofLp_eq_sum T (sliceLeft b' ψ) a]
    rfl
  have hR : ∀ a' : Fin dA, (sliceLeft b (kronRight R ψ)).ofLp a' =
      ∑ b' : Fin dB, ψ.ofLp (a', b') * (R (EuclideanSpace.single b' (1 : ℂ))).ofLp b := by
    intro a'
    change (R (sliceRight a' ψ)).ofLp b = _
    rw [clm_apply_ofLp_eq_sum R (sliceRight a' ψ) b]
    rfl
  simp_rw [hL, hR, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

theorem kronLeft_star {dA dB : ℕ}
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) :
    star (kronLeft (dB := dB) T) = kronLeft (star T) := by
  symm
  change kronLeft (star T) = adjoint (kronLeft T)
  rw [eq_adjoint_iff]
  intro x y
  have hL : ⟪kronLeft (star T) x, y⟫_ℂ =
      ∑ b : Fin dB, ⟪(star T) (sliceLeft b x), sliceLeft b y⟫_ℂ := by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type_right]
    rfl
  have hR : ⟪x, kronLeft T y⟫_ℂ = ∑ b : Fin dB, ⟪sliceLeft b x, T (sliceLeft b y)⟫_ℂ := by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type_right]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_eq_adjoint, adjoint_inner_left]

theorem kronRight_star {dA dB : ℕ}
    (R : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    star (kronRight (dA := dA) R) = kronRight (star R) := by
  symm
  change kronRight (star R) = adjoint (kronRight R)
  rw [eq_adjoint_iff]
  intro x y
  have hL : ⟪kronRight (star R) x, y⟫_ℂ =
      ∑ a : Fin dA, ⟪(star R) (sliceRight a x), sliceRight a y⟫_ℂ := by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type]
    rfl
  have hR : ⟪x, kronRight R y⟫_ℂ = ∑ a : Fin dA, ⟪sliceRight a x, R (sliceRight a y)⟫_ℂ := by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_eq_adjoint, adjoint_inner_left]

theorem swapBipartite_star (d : ℕ) : star (swapBipartite d) = swapBipartite d := by
  symm
  change swapBipartite d = adjoint (swapBipartite d)
  rw [eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, swapBipartite]
  change ∑ p : Fin d × Fin d, ⟪x.ofLp (p.2, p.1), y.ofLp p⟫_ℂ =
    ∑ p : Fin d × Fin d, ⟪x.ofLp p, y.ofLp (p.2, p.1)⟫_ℂ
  exact Equiv.sum_comp (Equiv.prodComm (Fin d) (Fin d))
    (fun p => ⟪x.ofLp p, y.ofLp (p.2, p.1)⟫_ℂ)

theorem swapBipartite_sq (d : ℕ) : swapBipartite d * swapBipartite d = 1 := by
  ext ψ ⟨a, b⟩
  rfl

theorem swapBipartite_intertwine {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    swapBipartite d * kronLeft T = kronRight T * swapBipartite d := by
  ext ψ ⟨a, b⟩
  have hs : sliceLeft a ψ = sliceRight a (swapBipartite d ψ) := by ext c; rfl
  change (T (sliceLeft a ψ)).ofLp b = (T (sliceRight a (swapBipartite d ψ))).ofLp b
  rw [hs]

/-! ## Finite-dimensional tensor-product values -/

/-- Set of attained maximum real objective eigenvalues (`HasMaxHermitianSqEigenvalue`, equivalent
to `HasMaxRightEigenvalue`) across all finite-dimensional tensor-product Hilbert spaces
`ℂ^{dA} ⊗ ℂ^{dB}` under Meiburg's §6.2 forward-closed NPO constraints (with arbitrary swap
involution `S` and unmixed partial-isometry transitions). -/
def forwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (dA dB : ℕ)
      (A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)))
      (B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)))
      (op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))),
      IsMeiburgForwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeft (A g)) ∧
      (∀ h : V, op.U_R h = kronRight (B h)) ∧
      HasMaxHermitianSqEigenvalue (objectiveOp op) lam }

/-- Set of attained maximum real objective eigenvalues (`HasMaxHermitianSqEigenvalue`, equivalent
to `HasMaxRightEigenvalue`) across all finite-dimensional tensor-product Hilbert spaces
`ℂ^{dA} ⊗ ℂ^{dB}` under the Algorithm-1 backwards-closed NPO constraints. -/
def backwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  { lam : ℝ | lam = 0 ∨
    ∃ (dA dB : ℕ)
      (A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)))
      (B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)))
      (op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))),
      IsMeiburgBackwardNPO G op ∧
      (∀ g : V, op.U_L g = kronLeft (A g)) ∧
      (∀ h : V, op.U_R h = kronRight (B h)) ∧
      HasMaxHermitianSqEigenvalue (objectiveOp op) lam }

/-- Supremum of attained maximum real objective eigenvalues over all **finite-dimensional**
bipartite tensor-product Hilbert spaces `ℂ^{dA} ⊗ ℂ^{dB}` (`dA, dB : ℕ`) under Meiburg's §6.2
forward-closed NPO with the unmixed §6.4.1 / Appendix-B transition constraints
(`IsMeiburgForwardNPO`).

In `arXiv:2403.10985v1` Section 6.5, Meiburg asserts that *"searching through finite-dimensional
values converges to the tensor-product value from below"* (and pairs this finite-dimensional lower
search with SOS upper bounds). Naming this quantity `meiburgForwardFiniteTensorValue` distinguishes
the finite-dimensional bipartite supremum from unrestricted (infinite-dimensional) spatial
tensor-product models such as `attainedFockNPO V g₀ P` in `FockSpaceCounterexample.lean`. -/
def meiburgForwardFiniteTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (forwardFiniteTensorScoreSet G)

/-- Supremum of achievable objective scores over all **finite-dimensional** bipartite tensor-product
Hilbert spaces `ℂ^{dA} ⊗ ℂ^{dB}` (`dA, dB : ℕ`) under the §4.3 Algorithm-1 backwards-closed NPO
with the unmixed §6.4.1 / Appendix-B transition constraints (`IsMeiburgBackwardNPO`). -/
def meiburgBackwardFiniteTensorValue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (backwardFiniteTensorScoreSet G)

theorem forwardFiniteTensorScoreSet_subset_commuting {V : Type*} [Fintype V] (G : SimpleGraph V) :
    forwardFiniteTensorScoreSet G ⊆ forwardCommutingScoreSet G := by
  rintro lam (rfl | ⟨dA, dB, _, _, op, hvalid, _, _, hlam⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨EuclideanSpace ℂ (Fin dA × Fin dB), inferInstance, inferInstance,
      inferInstance, op, hvalid, hlam⟩

theorem backwardFiniteTensorScoreSet_subset_commuting {V : Type*} [Fintype V] (G : SimpleGraph V) :
    backwardFiniteTensorScoreSet G ⊆ backwardCommutingScoreSet G := by
  rintro lam (rfl | ⟨dA, dB, _, _, op, hvalid, _, _, hlam⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨EuclideanSpace ℂ (Fin dA × Fin dB), inferInstance, inferInstance,
      inferInstance, op, hvalid, hlam⟩

theorem bddAbove_forwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove (forwardFiniteTensorScoreSet G) :=
  (bddAbove_forwardCommutingScoreSet G).mono (forwardFiniteTensorScoreSet_subset_commuting G)

theorem bddAbove_backwardFiniteTensorScoreSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove (backwardFiniteTensorScoreSet G) :=
  (bddAbove_backwardCommutingScoreSet G).mono (backwardFiniteTensorScoreSet_subset_commuting G)

/-! ## Rank-bounded diagonal correlation bound on complete graphs -/

/-- If a matrix `K : W → W → ℂ` is diagonal (`w ≠ u → K w u = 0`) and admits a bilinear expansion
`K w u = ∑ p : ι, L p w * R p u` over a finite index type `ι`, then at most `|ι|` diagonal entries
`K w w` are nonzero. -/
theorem card_nonzero_diag_le_card_index {W ι : Type*} [Fintype W] [DecidableEq W] [Fintype ι]
    (K : W → W → ℂ) (L R : ι → W → ℂ)
    (hdiag : ∀ w u : W, w ≠ u → K w u = 0)
    (hdecomp : ∀ w u : W, K w u = ∑ p : ι, L p w * R p u) :
    (Finset.univ.filter (fun w : W => K w w ≠ 0)).card ≤ Fintype.card ι := by
  classical
  let S : Finset W := Finset.univ.filter (fun w : W => K w w ≠ 0)
  let Φ : (S → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun c p => ∑ u : S, c u * R p u.1
      map_add' := fun c₁ c₂ => by
        ext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext p; simp [mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective Φ := by
    intro c₁ c₂ hEq
    have h0 : Φ (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hsub : c₁ - c₂ = 0 := by
      ext w
      have hw0 : ∑ p : ι, L p w.1 * Φ (c₁ - c₂) p = 0 := by
        rw [h0]; simp
      have hw1 : ∑ p : ι, L p w.1 * Φ (c₁ - c₂) p = (c₁ - c₂) w * K w.1 w.1 := by
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
        simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (L _ w.1) ((c₁ - c₂) _), mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, ← hdecomp w.1 _]
        rw [Finset.sum_eq_single w]
        · intro u _ hu
          have hne : w.1 ≠ u.1 := fun h => hu (Subtype.ext h.symm)
          rw [hdiag w.1 u.1 hne, mul_zero]
        · intro hw; exact False.elim (hw (Finset.mem_univ w))
      rw [hw1] at hw0
      have hK : K w.1 w.1 ≠ 0 := (Finset.mem_filter.mp w.2).2
      exact (mul_eq_zero.mp hw0).resolve_right hK
    exact sub_eq_zero.mp hsub
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe] at hrank
  exact hrank

/-- Iterated word product `A(w₀) * A(w₁) * ⋯ * A(w_{n-1})` on a Hilbert space. -/
def wordProd {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : V → (E →L[ℂ] E)) : {n : ℕ} → (Fin n → V) → (E →L[ℂ] E)
  | 0, _ => 1
  | _ + 1, w => A (w 0) * wordProd A (fun i => w i.succ)

theorem wordProd_kron_eq {V : Type*} {dA dB : ℕ}
    (A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)))
    (B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)))
    (op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB)))
    (hcore : IsContractionCoreValid (⊤ : SimpleGraph V) op)
    (hUL : ∀ g : V, op.U_L g = kronLeft (A g))
    (hUR : ∀ h : V, op.U_R h = kronRight (B h)) :
    ∀ {n : ℕ} (w u : Fin (n + 1) → V),
      kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B u) =
        op.U (w 0) (u 0) *
          (kronLeft (dB := dB) (wordProd A (fun i => w i.succ)) *
            kronRight (dA := dA) (wordProd B (fun i => u i.succ))) := by
  intro n w u
  dsimp only [wordProd]
  rw [kronLeft_mul, kronRight_mul, hcore.prod_eq (w 0) (u 0), hUL (w 0), hUR (u 0)]
  calc
    (kronLeft (A (w 0)) * kronLeft (wordProd A fun i => w i.succ)) *
        (kronRight (B (u 0)) * kronRight (wordProd B fun i => u i.succ))
      = kronLeft (A (w 0)) *
          (kronLeft (wordProd A fun i => w i.succ) * kronRight (B (u 0))) *
          kronRight (wordProd B fun i => u i.succ) := by simp only [mul_assoc]
    _ = kronLeft (A (w 0)) *
          (kronRight (B (u 0)) * kronLeft (wordProd A fun i => w i.succ)) *
          kronRight (wordProd B fun i => u i.succ) := by rw [kronRight_mul_kronLeft]
    _ = (kronLeft (A (w 0)) * kronRight (B (u 0))) *
          (kronLeft (wordProd A fun i => w i.succ) *
            kronRight (wordProd B fun i => u i.succ)) := by simp only [mul_assoc]

/-- In finite dimensions, `kronLeft X * kronRight Y` correlates with `ψ` as a sum of
`(dA * dB)²` rank-one outer products in `X` and `Y`. -/
theorem inner_kronLeft_mul_kronRight_decomp {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA × Fin dB))
    (X : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (Y : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)) :
    ⟪ψ, (kronLeft (dB := dB) X * kronRight (dA := dA) Y) ψ⟫_ℂ =
      ∑ idx : (Fin dA × Fin dA) × (Fin dB × Fin dB),
        (starRingEnd ℂ (ψ.ofLp (idx.1.1, idx.2.1)) * ψ.ofLp (idx.1.2, idx.2.2) *
          (X (EuclideanSpace.single idx.1.2 (1 : ℂ))).ofLp idx.1.1) *
        (Y (EuclideanSpace.single idx.2.2 (1 : ℂ))).ofLp idx.2.1 := by
  rw [PiLp.inner_apply]
  have hexp : ∀ p : Fin dA × Fin dB,
      ⟪ψ.ofLp p, ((kronLeft (dB := dB) X * kronRight (dA := dA) Y) ψ).ofLp p⟫_ℂ =
        ∑ a' : Fin dA, ∑ b' : Fin dB,
          (starRingEnd ℂ (ψ.ofLp p) * ψ.ofLp (a', b') *
            (X (EuclideanSpace.single a' (1 : ℂ))).ofLp p.1) *
          (Y (EuclideanSpace.single b' (1 : ℂ))).ofLp p.2 := by
    intro ⟨a, b⟩
    rw [RCLike.inner_apply, mul_comm, mul_apply_eq_comp, kronLeft_apply_ofLp,
        clm_apply_ofLp_eq_sum X (sliceLeft b (kronRight Y ψ)) a]
    have hslice : ∀ a' : Fin dA,
        (sliceLeft b (kronRight Y ψ)).ofLp a' =
          ∑ b' : Fin dB, ψ.ofLp (a', b') * (Y (EuclideanSpace.single b' (1 : ℂ))).ofLp b := by
      intro a'
      change (Y (sliceRight a' ψ)).ofLp b = _
      rw [clm_apply_ofLp_eq_sum Y (sliceRight a' ψ) b]
      rfl
    simp_rw [hslice, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  simp_rw [hexp]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- Elementary exponential growth lemma: if `lam ^ n ≤ C` for all `n : ℕ`, then `lam ≤ 1`. -/
theorem le_one_of_pow_le {lam C : ℝ} (hpow : ∀ n : ℕ, lam ^ n ≤ C) :
    lam ≤ 1 := by
  by_contra hgt
  have hlt : 1 < lam := lt_of_not_ge hgt
  let δ : ℝ := lam - 1
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ lam ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
        have h1 : lam = 1 + δ := by simp [δ]
        rw [pow_succ, h1]
        have hm : 0 ≤ (m : ℝ) * δ ^ 2 := by positivity
        calc
          1 + ((m + 1 : ℕ) : ℝ) * δ = (1 + (m : ℝ) * δ) * (1 + δ) - (m : ℝ) * δ ^ 2 := by
            push_cast; ring
          _ ≤ (1 + (m : ℝ) * δ) * (1 + δ) := by linarith
          _ ≤ (1 + δ) ^ m * (1 + δ) := by
            rw [← h1]; exact mul_le_mul_of_nonneg_right ih (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((C - 1) / δ)
  have hN1 : C - 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hN2 : 1 + (N : ℝ) * δ ≤ C := le_trans (hbern N) (hpow N)
  linarith

/-! ## Exact finite-dimensional tensor-product value `= 1` on complete graphs -/

/-- Word-operator norm bound on `ℂ^{dA} ⊗ ℂ^{dB}` from contraction-valid `U_L g = kronLeft (A g)`
and `U_R h = kronRight (B h)`. -/
theorem norm_kron_wordProd_le_one {V : Type*} {dA dB : ℕ}
    {A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))}
    {B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))}
    {op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))}
    (hcore : IsContractionCoreValid (⊤ : SimpleGraph V) op)
    (hUL : ∀ g : V, op.U_L g = kronLeft (A g))
    (hUR : ∀ h : V, op.U_R h = kronRight (B h)) :
    ∀ {n : ℕ} (w : Fin n → V),
      ‖kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B w)‖ ≤ 1
  | 0, _ => by
      dsimp only [wordProd]
      rw [kronLeft_one, kronRight_one, one_mul]
      exact norm_id_le
  | _ + 1, w => by
      rw [wordProd_kron_eq A B op hcore hUL hUR w w]
      calc
        ‖op.U (w 0) (w 0) *
            (kronLeft (dB := dB) (wordProd A fun i => w i.succ) *
              kronRight (dA := dA) (wordProd B fun i => w i.succ))‖
          ≤ ‖op.U (w 0) (w 0)‖ *
              ‖kronLeft (dB := dB) (wordProd A fun i => w i.succ) *
                kronRight (dA := dA) (wordProd B fun i => w i.succ)‖ := opNorm_comp_le _ _
        _ ≤ 1 * 1 := mul_le_mul (hcore.norm_u_le_one _ _)
              (norm_kron_wordProd_le_one hcore hUL hUR _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

/-- Diagonal subspace invariance under diagonal word products `A_w ⊗ B_w`. -/
theorem diag_kron_wordProd_eq {V : Type*} {dA dB : ℕ}
    {A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))}
    {B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))}
    {op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))}
    (hcore : IsContractionCoreValid (⊤ : SimpleGraph V) op)
    (hUL : ∀ g : V, op.U_L g = kronLeft (A g))
    (hUR : ∀ h : V, op.U_R h = kronRight (B h))
    {ψ : EuclideanSpace ℂ (Fin dA × Fin dB)} (hDψ : op.D ψ = ψ) :
    ∀ {n : ℕ} (w : Fin n → V),
      op.D ((kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B w)) ψ) =
        (kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B w)) ψ
  | 0, _ => by
      dsimp only [wordProd]
      rw [kronLeft_one, kronRight_one, one_mul, one_apply_eq_self, hDψ]
  | _ + 1, w => by
      rw [wordProd_kron_eq A B op hcore hUL hUR w w]
      let η := (kronLeft (dB := dB) (wordProd A fun i => w i.succ) *
        kronRight (dA := dA) (wordProd B fun i => w i.succ)) ψ
      have hDη : op.D η = η := diag_kron_wordProd_eq hcore hUL hUR hDψ _
      change op.D (op.U (w 0) (w 0) η) = op.U (w 0) (w 0) η
      rw [← hDη]
      show (op.D * op.U (w 0) (w 0) * op.D) η = (op.U (w 0) (w 0) * op.D) η
      rw [hcore.diag_mul_u_diag (w 0)]

/-- Sum of diagonal word operators over all `w ∈ V^n` equals `((lam : ℂ) ^ n) • ψ` for any
right eigenvector `objectiveOp op ψ = (lam : ℂ) • ψ` with `op.D ψ = ψ`. -/
theorem sum_kron_wordProd_eq_pow {V : Type*} [Fintype V] {dA dB : ℕ}
    {A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))}
    {B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))}
    {op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))}
    (hcore : IsContractionCoreValid (⊤ : SimpleGraph V) op)
    (hUL : ∀ g : V, op.U_L g = kronLeft (A g))
    (hUR : ∀ h : V, op.U_R h = kronRight (B h))
    {ψ : EuclideanSpace ℂ (Fin dA × Fin dB)} {lam : ℝ}
    (hDψ : op.D ψ = ψ) (hMψ : objectiveOp op ψ = (lam : ℂ) • ψ) :
    ∀ n : ℕ,
      (∑ w : Fin n → V,
        (kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B w)) ψ) =
        ((lam : ℂ) ^ n) • ψ
  | 0 => by
      have hcard : (Finset.univ : Finset (Fin 0 → V)).card = 1 := by simp
      have hconst : ∀ w : Fin 0 → V,
          (kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B w)) ψ = ψ := by
        intro w
        dsimp only [wordProd]
        rw [kronLeft_one, kronRight_one, one_mul, one_apply_eq_self]
      simp_rw [hconst, Finset.sum_const, hcard, one_smul, pow_zero, one_smul]
  | n + 1 => by
      have hstep : (∑ g : V, op.U g g ψ) = (lam : ℂ) • ψ := by
        calc
          (∑ g : V, op.U g g ψ) = ∑ g : V, (op.U g g * op.D) ψ := by
            refine Finset.sum_congr rfl fun g _ => ?_
            change op.U g g ψ = op.U g g (op.D ψ)
            rw [hDψ]
          _ = ∑ g : V, (op.D * op.U g g * op.D) ψ := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [hcore.diag_mul_u_diag g]
          _ = objectiveOp op ψ := by
            unfold objectiveOp
            simp only [sum_apply, mul_apply_eq_comp, map_sum]
          _ = (lam : ℂ) • ψ := hMψ
      let e : V × (Fin n → V) ≃ (Fin (n + 1) → V) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => V)
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_prod_type]
      have hcons : ∀ (g : V) (w' : Fin n → V),
          (kronLeft (dB := dB) (wordProd A (e (g, w'))) *
            kronRight (dA := dA) (wordProd B (e (g, w')))) ψ =
            op.U g g
              ((kronLeft (dB := dB) (wordProd A w') * kronRight (dA := dA) (wordProd B w')) ψ) := by
        intro g w'
        rw [wordProd_kron_eq A B op hcore hUL hUR (e (g, w')) (e (g, w'))]
        have h0 : e (g, w') 0 = g := rfl
        have hs : (fun i : Fin n => e (g, w') i.succ) = w' := by
          ext i; exact Fin.cons_succ (α := fun _ => V) g w' i
        rw [h0, hs]
        rfl
      simp_rw [hcons, ← map_sum, sum_kron_wordProd_eq_pow hcore hUL hUR hDψ hMψ n,
        map_smul, ← Finset.smul_sum, hstep, smul_smul, pow_succ]

/-- Shared correlation-vanishing upper bound: if distinct words of length `n` have zero correlation
`⟪ψ, (A_w ⊗ B_u) ψ⟫ = 0` for a unit right eigenvector `ψ` of `objectiveOp op` (`0 < lam`), then
`lam ≤ 1`. -/
theorem eigenvalue_le_one_of_word_orth {V : Type*} [Fintype V] {dA dB : ℕ}
    {A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))}
    {B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))}
    {op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))}
    (hcore : IsContractionCoreValid (⊤ : SimpleGraph V) op)
    (hUL : ∀ g : V, op.U_L g = kronLeft (A g))
    (hUR : ∀ h : V, op.U_R h = kronRight (B h))
    {ψ : EuclideanSpace ℂ (Fin dA × Fin dB)} {lam : ℝ}
    (hpos : 0 < lam) (hnorm : ‖ψ‖ = 1) (hDψ : op.D ψ = ψ)
    (hMψ : objectiveOp op ψ = (lam : ℂ) • ψ)
    (horth : ∀ {n : ℕ} (w u : Fin n → V), w ≠ u →
      ⟪ψ, (kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B u)) ψ⟫_ℂ = 0) :
    lam ≤ 1 := by
  classical
  apply le_one_of_pow_le
  intro n
  let W := Fin n → V
  let ι := (Fin dA × Fin dA) × (Fin dB × Fin dB)
  let K : W → W → ℂ := fun w u =>
    ⟪ψ, (kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B u)) ψ⟫_ℂ
  let L : ι → W → ℂ := fun idx w =>
    starRingEnd ℂ (ψ.ofLp (idx.1.1, idx.2.1)) * ψ.ofLp (idx.1.2, idx.2.2) *
      (wordProd A w (EuclideanSpace.single idx.1.2 (1 : ℂ))).ofLp idx.1.1
  let R : ι → W → ℂ := fun idx u =>
    (wordProd B u (EuclideanSpace.single idx.2.2 (1 : ℂ))).ofLp idx.2.1
  have hcard_le : (Finset.univ.filter (fun w : W => K w w ≠ 0)).card ≤ Fintype.card ι :=
    card_nonzero_diag_le_card_index K L R (fun w u hne => horth w u hne)
      (fun w u => inner_kronLeft_mul_kronRight_decomp ψ (wordProd A w) (wordProd B u))
  have hsumK : ∑ w : W, K w w = ((lam : ℂ) ^ n) := by
    dsimp only [K]
    rw [← inner_sum, sum_kron_wordProd_eq_pow hcore hUL hUR hDψ hMψ n,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hK_le : ∀ w : W, ‖K w w‖ ≤ 1 := by
    intro w
    dsimp only [K]
    calc
      ‖⟪ψ, (kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B w)) ψ⟫_ℂ‖
          ≤ ‖ψ‖ * ‖(kronLeft (dB := dB) (wordProd A w) *
              kronRight (dA := dA) (wordProd B w)) ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (‖kronLeft (dB := dB) (wordProd A w) *
            kronRight (dA := dA) (wordProd B w)‖ * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
      _ = ‖kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B w)‖ := by
          rw [hnorm]; ring
      _ ≤ 1 := norm_kron_wordProd_le_one hcore hUL hUR w
  let S : Finset W := Finset.univ.filter (fun w : W => K w w ≠ 0)
  have hsumS : ∑ w : W, K w w = ∑ w ∈ S, K w w := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro w _ hw
    simpa [S] using hw
  calc
    lam ^ n = ‖((lam : ℂ) ^ n)‖ := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    _ = ‖∑ w ∈ S, K w w‖ := by rw [← hsumK, hsumS]
    _ ≤ ∑ w ∈ S, ‖K w w‖ := norm_sum_le S _
    _ ≤ ∑ _w ∈ S, (1 : ℝ) := Finset.sum_le_sum fun w _ => hK_le w
    _ = (S.card : ℝ) := by simp
    _ ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard_le

/-- Contraction-only finite-dimensional tensor upper bound on `⊤ : SimpleGraph V` (forward-closed
`F`, arbitrary swap involution `S`, no partial-isometry idempotence needed): every achievable
objective score is at most `1`. -/
theorem contractionForward_tensor_eigenvalue_le_one {V : Type*} [Fintype V] {dA dB : ℕ}
    {A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))}
    {B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))}
    {op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))}
    (hvalid : IsContractionForwardNPO (⊤ : SimpleGraph V) op)
    (hUL : ∀ g : V, op.U_L g = kronLeft (A g))
    (hUR : ∀ h : V, op.U_R h = kronRight (B h))
    {lam : ℝ} (hlam : HasHermitianSqEigenvalue (objectiveOp op) lam) :
    lam ≤ 1 := by
  rcases (hasRightEigenvalue_iff_hasHermitianSqEigenvalue hlam.1).mpr hlam with
      rfl | ⟨hpos, ψ₀, hψ₀, hMψ₀⟩
  · norm_num
  · have hnorm_ne : ‖ψ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hψ₀
    let ψ := ((‖ψ₀‖ : ℂ)⁻¹) • ψ₀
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
    have hzero : ∀ {n : ℕ} (w u : Fin n → V), w ≠ u →
        (kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B u)) ψ = 0 := by
      intro n
      induction n with
      | zero =>
          intro w u hne
          exact False.elim (hne (Subsingleton.elim w u))
      | succ m ih =>
          intro w u hne
          rw [wordProd_kron_eq A B op hvalid.1 hUL hUR w u]
          let w' : Fin m → V := fun i => w i.succ
          let u' : Fin m → V := fun i => u i.succ
          by_cases htail : w' = u'
          · have h0 : w 0 ≠ u 0 := by
              intro hEq0
              apply hne
              ext i
              refine Fin.cases hEq0 (fun j => congrFun htail j) i
            have hadj : (⊤ : SimpleGraph V).Adj (w 0) (u 0) := h0
            change op.U (w 0) (u 0)
              ((kronLeft (dB := dB) (wordProd A w') *
                kronRight (dA := dA) (wordProd B u')) ψ) = 0
            rw [← htail, ← diag_kron_wordProd_eq hvalid.1 hUL hUR hDψ w']
            change (op.U (w 0) (u 0) * op.D) _ = 0
            rw [hvalid.edge_mul_diag_eq_zero hadj, zero_apply]
          · change op.U (w 0) (u 0)
              ((kronLeft (dB := dB) (wordProd A w') *
                kronRight (dA := dA) (wordProd B u')) ψ) = 0
            rw [ih w' u' htail, map_zero]
    exact eigenvalue_le_one_of_word_orth hvalid.1 hUL hUR hpos hnorm hDψ hMψ
      (fun w u hne => by rw [hzero w u hne, inner_zero_right])

/-- Every feasible finite-dimensional tensor-product score on `⊤ : SimpleGraph V` under Meiburg's
§6.2 forward-closed NPO is at most `1`. -/
theorem meiburgForwardFiniteTensorValue_top_le_one {V : Type*} [Fintype V] :
    meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) ≤ 1 := by
  have h0 : (0 : ℝ) ∈ forwardFiniteTensorScoreSet (⊤ : SimpleGraph V) := Or.inl rfl
  apply csSup_le ⟨0, h0⟩
  rintro lam (rfl | ⟨dA, dB, A, B, op, hvalid, hUL, hUR, hlam⟩)
  · norm_num
  · exact contractionForward_tensor_eigenvalue_le_one hvalid.toContractionForwardNPO hUL hUR
      hlam.toHasHermitianSqEigenvalue

/-- Contraction-only finite-dimensional tensor upper bound on `⊤ : SimpleGraph V` (Algorithm-1
backwards-closed `F`, arbitrary swap involution `S`, no partial-isometry idempotence needed):
every achievable objective score is at most `1`. -/
theorem contractionBackward_tensor_eigenvalue_le_one {V : Type*} [Fintype V] {dA dB : ℕ}
    {A : V → (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))}
    {B : V → (EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))}
    {op : MeiburgNPOOperatorData V (EuclideanSpace ℂ (Fin dA × Fin dB))}
    (hvalid : IsContractionBackwardNPO (⊤ : SimpleGraph V) op)
    (hUL : ∀ g : V, op.U_L g = kronLeft (A g))
    (hUR : ∀ h : V, op.U_R h = kronRight (B h))
    {lam : ℝ} (hlam : HasHermitianSqEigenvalue (objectiveOp op) lam) :
    lam ≤ 1 := by
  rcases (hasRightEigenvalue_iff_hasHermitianSqEigenvalue hlam.1).mpr hlam with
      rfl | ⟨hpos, ψ₀, hψ₀, hMψ₀⟩
  · norm_num
  · have hnorm_ne : ‖ψ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hψ₀
    let ψ := ((‖ψ₀‖ : ℂ)⁻¹) • ψ₀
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
    have hFU : ∀ g h : V, op.F * op.U g h = op.F * op.U g h * op.F := by
      intro g h
      by_cases hgh : g = h
      · subst hgh
        have h1 : op.F * star (op.U g g) * op.F = star (op.U g g) * op.F := by
          have hc := hvalid.2.1 g
          rw [← star_star (op.U g g)] at hc
          have := (proj_conj_eq_iff hvalid.1.final_selfAdjoint hvalid.1.final_idem
            (star (op.U g g))).mp (by simpa [star_star] using hc)
          exact this
        have hs := congrArg star h1
        simpa [star_mul, hvalid.1.final_selfAdjoint, mul_assoc] using hs.symm
      · have hadj : (⊤ : SimpleGraph V).Adj g h := hgh
        have h1 : op.F * star (op.U g h) * op.F = star (op.U g h) * op.F :=
          (proj_conj_eq_iff hvalid.1.final_selfAdjoint hvalid.1.final_idem
            (star (op.U g h))).mp (by simpa [star_star] using hvalid.2.2 g h hadj)
        have hs := congrArg star h1
        simpa [star_mul, hvalid.1.final_selfAdjoint, mul_assoc] using hs.symm
    have hFzero : ∀ {n : ℕ} (w u : Fin n → V), w ≠ u →
        op.F ((kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B u)) ψ) =
          0 := by
      intro n
      induction n with
      | zero =>
          intro w u hne
          exact False.elim (hne (Subsingleton.elim w u))
      | succ m ih =>
          intro w u hne
          rw [wordProd_kron_eq A B op hvalid.1 hUL hUR w u]
          let w' : Fin m → V := fun i => w i.succ
          let u' : Fin m → V := fun i => u i.succ
          by_cases htail : w' = u'
          · have h0 : w 0 ≠ u 0 := by
              intro hEq0
              apply hne
              ext i
              refine Fin.cases hEq0 (fun j => congrFun htail j) i
            have hadj : (⊤ : SimpleGraph V).Adj (w 0) (u 0) := h0
            change op.F (op.U (w 0) (u 0)
              ((kronLeft (dB := dB) (wordProd A w') *
                kronRight (dA := dA) (wordProd B u')) ψ)) = 0
            rw [← htail, ← diag_kron_wordProd_eq hvalid.1 hUL hUR hDψ w']
            change (op.F * op.U (w 0) (u 0) * op.D) _ = 0
            rw [hvalid.1.final_mul_u_diag_eq_zero hadj, zero_apply]
          · change (op.F * op.U (w 0) (u 0))
              ((kronLeft (dB := dB) (wordProd A w') *
                kronRight (dA := dA) (wordProd B u')) ψ) = 0
            rw [hFU (w 0) (u 0)]
            change op.F (op.U (w 0) (u 0) (op.F
              ((kronLeft (dB := dB) (wordProd A w') *
                kronRight (dA := dA) (wordProd B u')) ψ))) = 0
            rw [ih w' u' htail, map_zero, map_zero]
    have hFψ : op.F ψ = ψ := by
      calc
        op.F ψ = op.F (op.D ψ) := by rw [hDψ]
        _ = (op.F * op.D) ψ := rfl
        _ = op.D ψ := by rw [hvalid.1.final_mul_diag]
        _ = ψ := hDψ
    refine eigenvalue_le_one_of_word_orth hvalid.1 hUL hUR hpos hnorm hDψ hMψ ?_
    intro n w u hne
    calc
      ⟪ψ, (kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B u)) ψ⟫_ℂ
          = ⟪op.F ψ,
              (kronLeft (dB := dB) (wordProd A w) * kronRight (dA := dA) (wordProd B u)) ψ⟫_ℂ := by
            rw [hFψ]
      _ = ⟪ψ, (star op.F)
            ((kronLeft (dB := dB) (wordProd A w) *
              kronRight (dA := dA) (wordProd B u)) ψ)⟫_ℂ := by
            rw [star_eq_adjoint, adjoint_inner_right]
      _ = ⟪ψ, op.F
            ((kronLeft (dB := dB) (wordProd A w) *
              kronRight (dA := dA) (wordProd B u)) ψ)⟫_ℂ := by
            rw [hvalid.1.final_selfAdjoint]
      _ = 0 := by rw [hFzero w u hne, inner_zero_right]

/-- Every feasible finite-dimensional tensor-product score on `⊤ : SimpleGraph V` under the
Algorithm-1 backwards-closed NPO is at most `1`. -/
theorem meiburgBackwardFiniteTensorValue_top_le_one {V : Type*} [Fintype V] :
    meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph V) ≤ 1 := by
  have h0 : (0 : ℝ) ∈ backwardFiniteTensorScoreSet (⊤ : SimpleGraph V) := Or.inl rfl
  apply csSup_le ⟨0, h0⟩
  rintro lam (rfl | ⟨dA, dB, A, B, op, hvalid, hUL, hUR, hlam⟩)
  · norm_num
  · exact contractionBackward_tensor_eigenvalue_le_one hvalid.toContractionBackwardNPO hUL hUR
      hlam.toHasHermitianSqEigenvalue

/-- `1`-dimensional tensor-product witness achieving score `1` on any nonempty graph `G`
under **both** forward-closed and backwards-closed NPO formulations simultaneously. -/
theorem one_mem_finiteTensorScoreSets {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (1 : ℝ) ∈ forwardFiniteTensorScoreSet G ∧ (1 : ℝ) ∈ backwardFiniteTensorScoreSet G := by
  classical
  inhabit V
  let g₀ : V := default
  let E₁ := EuclideanSpace ℂ (Fin 1)
  let H₁ := EuclideanSpace ℂ (Fin 1 × Fin 1)
  let A : V → (E₁ →L[ℂ] E₁) := fun g => if g = g₀ then 1 else 0
  let op : MeiburgNPOOperatorData V H₁ :=
    { U_L := fun g => kronLeft (A g)
      U_R := fun h => kronRight (A h)
      U := fun g h => kronLeft (A g) * kronRight (A h)
      S := swapBipartite 1
      D := 1
      F := 1 }
  have hUgh_zero : ∀ g h : V, G.Adj g h → op.U g h = 0 := by
    intro g h hadj
    have hne : g ≠ h := G.ne_of_adj hadj
    dsimp only [op, A]
    by_cases hg : g = g₀
    · have hh : h ≠ g₀ := fun hh => hne (hg.trans hh.symm)
      simp [hg, hh]
    · simp [hg]
  have h01 : (0 : H₁ →L[ℂ] H₁) ≤ 1 := by
    rw [ContinuousLinearMap.le_def, sub_zero]
    exact isPositive_one
  have hstar1 : star (1 : H₁ →L[ℂ] H₁) = 1 := isPositive_one.isSelfAdjoint
  have hcore : IsMeiburgCoreValid G op :=
    { comm := fun g h => kronRight_mul_kronLeft (A g) (A h)
      prod_eq := fun _ _ => rfl
      ul_dom_le := fun g => by
        dsimp only [op, A]; split_ifs <;> simp [hstar1, h01]
      ul_cod_le := fun g => by
        dsimp only [op, A]; split_ifs <;> simp [hstar1, h01]
      ul_partialIso := fun g => by
        dsimp only [op, A]; split_ifs <;> simp [hstar1]
      ur_dom_le := fun g => by
        dsimp only [op, A]; split_ifs <;> simp [hstar1, h01]
      ur_cod_le := fun g => by
        dsimp only [op, A]; split_ifs <;> simp [hstar1, h01]
      ur_partialIso := fun g => by
        dsimp only [op, A]; split_ifs <;> simp [hstar1]
      swap_selfAdjoint := swapBipartite_star 1
      swap_sq := swapBipartite_sq 1
      swap_intertwine := fun g => swapBipartite_intertwine (A g)
      diag_selfAdjoint := hstar1
      diag_idem := one_mul 1
      final_selfAdjoint := hstar1
      final_idem := one_mul 1
      swap_comm_diag := by simp [op]
      swap_comm_final := by simp [op]
      diag_comm_final := by simp [op]
      diag_le_final := le_refl _
      diag_closed := fun g => by simp [op]
      confusable_orth := fun g h hadj => by
        rw [hUgh_zero g h hadj]; simp }
  have hfwd : IsForwardFinalClosed G op := ⟨fun _ => by simp [op], fun _ _ _ => by simp [op]⟩
  have hbwd : IsBackwardFinalClosed G op := ⟨fun _ => by simp [op], fun _ _ _ => by simp [op]⟩
  have hobj : objectiveOp op = 1 := by
    unfold objectiveOp
    dsimp only [op]
    rw [one_mul, mul_one, Finset.sum_eq_single g₀]
    · simp [A]
    · intro g _ hg; simp [A, hg]
    · intro h; exact False.elim (h (Finset.mem_univ g₀))
  let ψ₁ : H₁ := WithLp.toLp 2 (fun _ => (1 : ℂ))
  have hψ₁ : ψ₁ ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) (0, 0)
    change (1 : ℂ) = 0 at h1
    exact one_ne_zero h1
  have hscore : HasMaxHermitianSqEigenvalue (objectiveOp op) 1 := by
    rw [← hasMaxRightEigenvalue_iff_hasMaxHermitianSqEigenvalue]
    refine ⟨Or.inr ⟨zero_lt_one, ψ₁, hψ₁, by rw [hobj]; simp⟩, ?_⟩
    rintro mu (rfl | ⟨hmupos, v, hv, hMv⟩)
    · exact zero_le_one
    · rw [hobj, one_apply_eq_self] at hMv
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : mu * ‖v‖ = 1 * ‖v‖ := by
        calc
          mu * ‖v‖ = ‖(mu : ℂ) • v‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hmupos.le]
          _ = ‖v‖ := by rw [← hMv]
          _ = 1 * ‖v‖ := (one_mul ‖v‖).symm
      exact le_of_eq (mul_right_cancel₀ hv_pos.ne' h1)
  exact ⟨Or.inr ⟨1, 1, A, A, op, ⟨hcore, hfwd⟩, fun _ => rfl, fun _ => rfl, hscore⟩,
    Or.inr ⟨1, 1, A, A, op, ⟨hcore, hbwd⟩, fun _ => rfl, fun _ => rfl, hscore⟩⟩

/-- **Exact Finite-Dimensional Tensor-Product Value on Complete Graphs (Forward-Closed NPO)**:
For every nonempty finite type `V`, `meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1`. -/
theorem meiburgForwardFiniteTensorValue_top_eq_one {V : Type*} [Fintype V] [Nonempty V] :
    meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 :=
  le_antisymm meiburgForwardFiniteTensorValue_top_le_one
    (le_csSup (bddAbove_forwardFiniteTensorScoreSet _) (one_mem_finiteTensorScoreSets _).1)

/-- **Exact Finite-Dimensional Tensor-Product Value on Complete Graphs (Backwards-Closed NPO)**:
For every nonempty finite type `V`, `meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph V) = 1`. -/
theorem meiburgBackwardFiniteTensorValue_top_eq_one {V : Type*} [Fintype V] [Nonempty V] :
    meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 :=
  le_antisymm meiburgBackwardFiniteTensorValue_top_le_one
    (le_csSup (bddAbove_backwardFiniteTensorScoreSet _) (one_mem_finiteTensorScoreSets _).2)

end

end TruthMines.ShannonCapacityComputability
