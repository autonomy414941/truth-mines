import TruthMines.ShannonCapacityComputability.FiniteTensorSoundness
import Mathlib.Data.Nat.Sqrt

/-!
# Infinite-Dimensional Spatial-Tensor Fock-Space Separation With Attained Maximum Right Eigenvalues

Constructs bounded coordinate-mask projections (`maskCLM`) and injective pullback/pushforward
operators (`pullCLM` / `pushCLM`) on the separable complex Hilbert space
`ℓ²(α) = lp (fun _ : α => ℂ) 2`, and instantiates an explicit family of infinite-dimensional
spatial tensor-product NPO models `attainedFockNPO V g₀ P` (`P : ℕ`) on
`α = List V × List V` (`ℓ²(List V × List V) ≅ ℓ²(V*) ⊗̂ ℓ²(V*)`) that **attain exact maximum real
right eigenvalues** approaching `√|V|`:

* `U_{g,0} = A_g ⊗ I` where `(A_g φ)(w₁) = if allowStep g₀ P g |w₁| then φ(g :: w₁) else 0`
* `U_{0,h} = I ⊗ A_h` where `(A_h φ)(w₂) = if allowStep g₀ P h |w₂| then φ(h :: w₂) else 0`
* `S f (w₁, w₂) = f (w₂, w₁)`
* `D` = orthogonal projection onto diagonal basis states `{ (w, w) }`
* `F` = orthogonal projection onto equal-length basis states `{ (w₁, w₂) | |w₁| = |w₂| }`

Here `allowStep g₀ P g n` permits all `|V|` symbols at branching depths (`isBranching P n`, which
occur at `P` out of every `P + 1` steps plus sparse square-indexed bonus blocks `q = m²`) and only
the designated symbol `g₀` at non-branching depths, so the number of allowed words of length `n` is
`|V|^{expCount P n}` with `expCount P n = P * (n / (P + 1)) + n % (P + 1) + Nat.sqrt (n / (P + 1))`.

Operator-theoretic mechanism and attained maximum eigenvalue objective:
* Meiburg (`arXiv:2403.10985v1`, §6.3 & Appendix C) defines the objective value of a fixed operator
  assignment to be the **maximum real right eigenvalue** `λ_max(M)` of `M = objectiveOp op`
  (equivalently, via Appendix-C Hermitianization `M P = P²`, `HasMaxHermitianSqEigenvalue M lam`).
  Whereas an unmasked Cuntz–Toeplitz backward shift achieves the open interval `(0, √|V|)` without
  attaining a maximum at `√|V|`, the masked partial-isometry spatial-tensor shift
  `attainedFockNPO V g₀ P` (`2 ≤ |V|`) introduces a sublinear `Nat.sqrt (n / (P + 1))` damping in
  the branching exponent that makes the boundary eigenvector at
  `Λ_P = fockMaxEigenvalue V P = |V|^{P / (2(P + 1))}` square-summable while forbidding every real
  right eigenvalue `μ > Λ_P` via Cauchy–Schwarz energy growth along `n = (P + 1) m²`.
* Consequently, for **every** finite simple graph `G : SimpleGraph V` (`[Fintype V]`):
  1. `attainedFockNPO V g₀ P` satisfies **both** `IsMeiburgForwardNPO G` (§6.2 forward closure) and
     `IsMeiburgBackwardNPO G` (§4.3 Algorithm-1 backwards closure) simultaneously under the unmixed
     §6.4.1 / Appendix-B partial-isometry transition constraints.
  2. For `2 ≤ |V|` and every `P : ℕ`, `objectiveOp (attainedFockNPO V g₀ P)` **attains exact
     maximum real right eigenvalue** `Λ_P = |V|^{P / (2(P + 1))}` (`HasMaxRightEigenvalue` and
     `HasMaxHermitianSqEigenvalue`). Taking `sSup` over `P : ℕ` (`Λ_P → √|V|` as `P → ∞`) yields
     `√|V| ≤ meiburgForwardCommutingValue G` and `√|V| ≤ meiburgBackwardCommutingValue G` for every
     nonempty finite graph `G`.

Scope notes:
* Because `attainedFockNPO V g₀ P` acts locally on the two factors of
  `ℓ²(List V × List V) ≅ ℓ²(V*) ⊗̂ ℓ²(V*)`, it is itself an **infinite-dimensional spatial
  tensor-product model**. Against `meiburgForwardFiniteTensorValue ⊤ = 1` and
  `meiburgBackwardFiniteTensorValue ⊤ = 1`, this refutes Meiburg's §6.5 assertion that *"searching
  through finite-dimensional values converges to the tensor-product value from below"*, shows that
  the §6.4.2 minimal-invariant-subspace soundness argument does not extend to infinite-dimensional
  spatial tensor-product models, and breaks the proposed §6.5 two-sided finite-dimensional + SOS
  algorithm under the unmixed constraints, while leaving Conjecture 1 (unrestricted spatial tensor
  vs. non-tensor commuting operators) open.
* `attainedFockNPO V g₀ P` does not satisfy the literal §6.2 mixed-positivity inequality
  `0 ≤ U_{g,0} U_{0,g}† ≤ 1` (`arXiv:2403.10985v1`, §6.2 line 346); equality under that literal
  mixed inequality also remains open.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate ENNReal

noncomputable section

/-! ## Bounded mask projections and masked pullback partial isometries on `ℓ²(α, ℂ)` -/

/-- Shorthand for the complex sequence Hilbert space `ℓ²(α, ℂ) = lp (fun _ : α => ℂ) 2`. -/
abbrev L2Seq (α : Type*) : Type _ :=
  lp (fun _ : α => ℂ) 2

private lemma two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma mask_sum_rpow_le {α : Type*} (P : α → Prop) [DecidablePred P]
    (f : L2Seq α) (s : Finset α) :
    ∑ i ∈ s, ‖(if P i then f i else 0)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  calc
    ∑ i ∈ s, ‖(if P i then f i else 0)‖ ^ (2 : ℝ≥0∞).toReal
        ≤ ∑ i ∈ s, ‖f i‖ ^ (2 : ℝ≥0∞).toReal := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact le_refl _
          · rw [norm_zero, Real.zero_rpow two_toReal_pos.ne']
            exact Real.rpow_nonneg (norm_nonneg _) _
    _ ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow two_toReal_pos f s

/-- Coordinate-mask orthogonal projection `(maskCLM P f) i = if P i then f i else 0` on `ℓ²(α)`. -/
def maskCLM {α : Type*} (P : α → Prop) [DecidablePred P] : L2Seq α →L[ℂ] L2Seq α :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun i => if P i then f i else 0,
          memℓp_gen' (C := ‖f‖ ^ (2 : ℝ≥0∞).toReal) (mask_sum_rpow_le P f)⟩
      map_add' := fun f g => by
        apply lp.ext; funext i
        change (if P i then f i + g i else 0) =
          (if P i then f i else 0) + (if P i then g i else 0)
        split_ifs <;> simp
      map_smul' := fun c f => by
        apply lp.ext; funext i
        change (if P i then c * f i else 0) = c * (if P i then f i else 0)
        split_ifs <;> simp }
    1
    (fun f => by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le two_toReal_pos (norm_nonneg f) (mask_sum_rpow_le P f))

@[simp]
theorem maskCLM_apply {α : Type*} (P : α → Prop) [DecidablePred P] (f : L2Seq α) (i : α) :
    (maskCLM P f) i = if P i then f i else 0 := rfl

theorem maskCLM_star {α : Type*} (P : α → Prop) [DecidablePred P] :
    star (maskCLM P) = maskCLM P := by
  symm
  change maskCLM P = adjoint (maskCLM P)
  rw [eq_adjoint_iff]
  intro x y
  change (∑' i : α, ⟪(maskCLM P x) i, y i⟫_ℂ) = ∑' i : α, ⟪x i, (maskCLM P y) i⟫_ℂ
  refine tsum_congr fun i => ?_
  simp only [maskCLM_apply]
  split_ifs <;> simp

theorem maskCLM_idem {α : Type*} (P : α → Prop) [DecidablePred P] :
    maskCLM P * maskCLM P = maskCLM P := by
  ext f : 1
  apply lp.ext; funext i
  simp only [mul_apply_eq_comp, maskCLM_apply]
  split_ifs <;> rfl

theorem maskCLM_nonneg {α : Type*} (P : α → Prop) [DecidablePred P] :
    (0 : L2Seq α →L[ℂ] L2Seq α) ≤ maskCLM P := by
  rw [ContinuousLinearMap.le_def, sub_zero]
  exact IsPositive.of_isStarProjection ⟨maskCLM_idem P, maskCLM_star P⟩

theorem maskCLM_le_one {α : Type*} (P : α → Prop) [DecidablePred P] :
    maskCLM P ≤ (1 : L2Seq α →L[ℂ] L2Seq α) := by
  rw [ContinuousLinearMap.le_def]
  have hstar1 : star (1 : L2Seq α →L[ℂ] L2Seq α) = 1 := isPositive_one.isSelfAdjoint
  refine IsPositive.of_isStarProjection ⟨?_, ?_⟩
  · simp only [IsIdempotentElem, sub_mul, mul_sub, one_mul, mul_one, maskCLM_idem, sub_self,
      sub_zero]
  · simp only [IsSelfAdjoint, star_sub, hstar1, maskCLM_star]

theorem maskCLM_mono {α : Type*} {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ i : α, P i → Q i) :
    maskCLM P ≤ maskCLM Q := by
  rw [proj_le_iff_mul_eq (maskCLM_star P) (maskCLM_idem P) (maskCLM_star Q) (maskCLM_idem Q)]
  ext f : 1
  apply lp.ext; funext i
  simp only [mul_apply_eq_comp, maskCLM_apply]
  by_cases hP : P i
  · simp [hP, hPQ i hP]
  · simp [hP]

private lemma pull_sum_rpow_le {α : Type*} {e : α → α} (he : Function.Injective e)
    (f : L2Seq α) (s : Finset α) :
    ∑ i ∈ s, ‖f (e i)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  classical
  let g : α → ℝ := fun j => ‖f j‖ ^ (2 : ℝ≥0∞).toReal
  have himg : ∑ i ∈ s, g (e i) = ∑ j ∈ s.image e, g j :=
    (Finset.sum_image (f := g) fun x _ y _ hxy => he hxy).symm
  dsimp only [g] at himg
  rw [himg]
  exact lp.sum_rpow_le_norm_rpow two_toReal_pos f (s.image e)

/-- Injective pullback operator `(pullCLM e he f) i = f (e i)` on `ℓ²(α)`. -/
def pullCLM {α : Type*} (e : α → α) (he : Function.Injective e) : L2Seq α →L[ℂ] L2Seq α :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun i => f (e i),
          memℓp_gen' (C := ‖f‖ ^ (2 : ℝ≥0∞).toReal) (pull_sum_rpow_le he f)⟩
      map_add' := fun _ _ => by apply lp.ext; funext i; rfl
      map_smul' := fun _ _ => by apply lp.ext; funext i; rfl }
    1
    (fun f => by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le two_toReal_pos (norm_nonneg f) (pull_sum_rpow_le he f))

@[simp]
theorem pullCLM_apply {α : Type*} (e : α → α) (he : Function.Injective e)
    (f : L2Seq α) (i : α) :
    (pullCLM e he f) i = f (e i) := rfl

private lemma push_sum_rpow_le {α : Type*} (e : α → α)
    (f : L2Seq α) (s : Finset α) :
    ∑ j ∈ s, ‖(open Classical in if h : ∃ i, e i = j then f h.choose else 0)‖ ^
      (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  classical
  let s₀ : Finset { j : α // ∃ i, e i = j } := s.subtype (fun j => ∃ i, e i = j)
  let φ : { j : α // ∃ i, e i = j } → α := fun j => j.2.choose
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ hEq
    apply Subtype.ext
    have h1 : e (φ j₁) = j₁.1 := j₁.2.choose_spec
    have h2 : e (φ j₂) = j₂.1 := j₂.2.choose_spec
    rw [← h1, ← h2, hEq]
  let g : α → ℝ := fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal
  have hsum_eq :
      ∑ j ∈ s, ‖(if h : ∃ i, e i = j then f h.choose else 0)‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ j ∈ s₀, g (φ j) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun j => ∃ i, e i = j)]
    have hzero :
        ∑ j ∈ s.filter (fun j => ¬∃ i, e i = j),
          ‖(if h : ∃ i, e i = j then f h.choose else 0)‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hnj : ¬∃ i, e i = j := (Finset.mem_filter.mp hj).2
      rw [dite_eq_right_iff.mpr fun h => False.elim (hnj h), norm_zero,
          Real.zero_rpow two_toReal_pos.ne']
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun j hj => Finset.mem_subtype.mpr (Finset.mem_filter.mp hj).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨j, hj⟩ hmem => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hmem, hj⟩, rfl⟩)
      (fun j hj => ?_)
    have h1 : ∃ i, e i = j := (Finset.mem_filter.mp hj).2
    dsimp only [g, φ]
    simp [h1]
  rw [hsum_eq, ← Finset.sum_image (f := g) fun x _ y _ hxy => hφ_inj hxy]
  exact lp.sum_rpow_le_norm_rpow two_toReal_pos f (s₀.image φ)

/-- Injective pushforward isometric operator `(pushCLM e he f) (e i) = f i` (and `0` outside
`Set.range e`) on `ℓ²(α)`. -/
def pushCLM {α : Type*} (e : α → α) (_he : Function.Injective e) : L2Seq α →L[ℂ] L2Seq α :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun j => open Classical in if h : ∃ i, e i = j then f h.choose else 0,
          memℓp_gen' (C := ‖f‖ ^ (2 : ℝ≥0∞).toReal) (push_sum_rpow_le e f)⟩
      map_add' := fun f g => by
        classical
        apply lp.ext; funext j
        change (if h : ∃ i, e i = j then f h.choose + g h.choose else 0) =
          (if h : ∃ i, e i = j then f h.choose else 0) +
          (if h : ∃ i, e i = j then g h.choose else 0)
        split_ifs <;> simp
      map_smul' := fun c f => by
        classical
        apply lp.ext; funext j
        change (if h : ∃ i, e i = j then c * f h.choose else 0) =
          c * (if h : ∃ i, e i = j then f h.choose else 0)
        split_ifs <;> simp }
    1
    (fun f => by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le two_toReal_pos (norm_nonneg f) (push_sum_rpow_le e f))

theorem pushCLM_apply_image {α : Type*} (e : α → α) (he : Function.Injective e)
    (f : L2Seq α) (i : α) :
    (pushCLM e he f) (e i) = f i := by
  classical
  have hex : ∃ i', e i' = e i := ⟨i, rfl⟩
  change (if h : ∃ i', e i' = e i then f h.choose else 0) = f i
  simp [hex, he hex.choose_spec]

theorem pushCLM_apply_not_mem {α : Type*} (e : α → α) (he : Function.Injective e)
    (f : L2Seq α) {j : α} (hj : ¬∃ i, e i = j) :
    (pushCLM e he f) j = 0 := by
  classical
  change (if h : ∃ i', e i' = j then f h.choose else 0) = 0
  simp [hj]

/-- The adjoint of `pullCLM e he` is `pushCLM e he`. -/
theorem pullCLM_star {α : Type*} (e : α → α) (he : Function.Injective e) :
    star (pullCLM e he) = pushCLM e he := by
  symm
  change pushCLM e he = adjoint (pullCLM e he)
  rw [eq_adjoint_iff]
  intro x y
  change (∑' j : α, ⟪(pushCLM e he x) j, y j⟫_ℂ) = ∑' i : α, ⟪x i, y (e i)⟫_ℂ
  symm
  have hsupp : Function.support (fun j : α => ⟪(pushCLM e he x) j, y j⟫_ℂ) ⊆ Set.range e := by
    intro j hj
    by_contra hnot
    have h0 : (pushCLM e he x) j = 0 := pushCLM_apply_not_mem e he x hnot
    apply hj
    simp [h0]
  rw [← he.tsum_eq hsupp]
  refine tsum_congr fun i => ?_
  rw [pushCLM_apply_image]

/-- Every `pullCLM e he` is a co-isometry: `pullCLM e he * star (pullCLM e he) = 1`. -/
theorem pullCLM_mul_star {α : Type*} (e : α → α) (he : Function.Injective e) :
    pullCLM e he * star (pullCLM e he) = 1 := by
  rw [pullCLM_star]
  ext f : 1
  apply lp.ext; funext i
  simp [mul_apply_eq_comp, pushCLM_apply_image]

theorem pullCLM_equiv_star {α : Type*} (e : α ≃ α) :
    star (pullCLM e e.injective) = pullCLM e.symm e.symm.injective := by
  rw [pullCLM_star]
  ext f : 1
  apply lp.ext; funext j
  conv_lhs => rw [← e.apply_symm_apply j]
  rw [pushCLM_apply_image]
  rfl

theorem maskedPull_mul_star {α : Type*} (Q : α → Prop) [DecidablePred Q]
    (e : α → α) (he : Function.Injective e) :
    (maskCLM Q * pullCLM e he) * star (maskCLM Q * pullCLM e he) = maskCLM Q := by
  rw [star_mul, maskCLM_star]
  calc
    (maskCLM Q * pullCLM e he) * (star (pullCLM e he) * maskCLM Q)
        = maskCLM Q * (pullCLM e he * star (pullCLM e he)) * maskCLM Q := by
            simp only [mul_assoc]
    _ = maskCLM Q * maskCLM Q := by rw [pullCLM_mul_star, mul_one]
    _ = maskCLM Q := maskCLM_idem Q

theorem maskedPull_partialIso {α : Type*} (Q : α → Prop) [DecidablePred Q]
    (e : α → α) (he : Function.Injective e) :
    (maskCLM Q * pullCLM e he) * star (maskCLM Q * pullCLM e he) * (maskCLM Q * pullCLM e he) =
      maskCLM Q * pullCLM e he := by
  rw [maskedPull_mul_star, ← mul_assoc, maskCLM_idem]

theorem maskedPull_cod_bounds {α : Type*} (Q : α → Prop) [DecidablePred Q]
    (e : α → α) (he : Function.Injective e) :
    (0 : L2Seq α →L[ℂ] L2Seq α) ≤
        (maskCLM Q * pullCLM e he) * star (maskCLM Q * pullCLM e he) ∧
      (maskCLM Q * pullCLM e he) * star (maskCLM Q * pullCLM e he) ≤ 1 := by
  rw [maskedPull_mul_star]
  exact ⟨maskCLM_nonneg Q, maskCLM_le_one Q⟩

theorem maskedPull_dom_bounds {α : Type*} (Q : α → Prop) [DecidablePred Q]
    (e : α → α) (he : Function.Injective e) :
    (0 : L2Seq α →L[ℂ] L2Seq α) ≤
        star (maskCLM Q * pullCLM e he) * (maskCLM Q * pullCLM e he) ∧
      star (maskCLM Q * pullCLM e he) * (maskCLM Q * pullCLM e he) ≤ 1 := by
  let W : L2Seq α →L[ℂ] L2Seq α := maskCLM Q * pullCLM e he
  let X : L2Seq α →L[ℂ] L2Seq α := star W * W
  have hX_sa : IsSelfAdjoint X := by simp [IsSelfAdjoint, X, star_mul]
  have hX_idem : X * X = X := by
    dsimp only [X, W]
    calc
      (star (maskCLM Q * pullCLM e he) * (maskCLM Q * pullCLM e he)) *
          (star (maskCLM Q * pullCLM e he) * (maskCLM Q * pullCLM e he))
          = star (maskCLM Q * pullCLM e he) *
              ((maskCLM Q * pullCLM e he) * star (maskCLM Q * pullCLM e he) *
                (maskCLM Q * pullCLM e he)) := by simp only [mul_assoc]
      _ = star (maskCLM Q * pullCLM e he) * (maskCLM Q * pullCLM e he) := by
            rw [maskedPull_partialIso]
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.le_def, sub_zero]
    exact IsPositive.of_isStarProjection ⟨hX_idem, hX_sa⟩
  · rw [ContinuousLinearMap.le_def]
    have h1X_idem : IsIdempotentElem ((1 : L2Seq α →L[ℂ] L2Seq α) - X) := by
      dsimp only [IsIdempotentElem]
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hX_idem]
      abel
    exact IsPositive.of_isStarProjection ⟨h1X_idem, isPositive_one.isSelfAdjoint.sub hX_sa⟩

/-! ## Branching schedule and masked spatial-tensor Fock model `attainedFockNPO V g₀ P` -/

/-- Left prepend map `(w₁, w₂) ↦ (g :: w₁, w₂)`. -/
def fockLeftPrepend {V : Type*} (g : V) : List V × List V → List V × List V :=
  fun p => (g :: p.1, p.2)

/-- Right prepend map `(w₁, w₂) ↦ (w₁, h :: w₂)`. -/
def fockRightPrepend {V : Type*} (h : V) : List V × List V → List V × List V :=
  fun p => (p.1, h :: p.2)

theorem fockLeftPrepend_injective {V : Type*} (g : V) :
    Function.Injective (fockLeftPrepend g) := by
  rintro ⟨w₁, w₂⟩ ⟨u₁, u₂⟩ h
  dsimp only [fockLeftPrepend] at h
  injection h with h1 h2
  injection h1 with _ hw
  subst hw h2
  rfl

theorem fockRightPrepend_injective {V : Type*} (h : V) :
    Function.Injective (fockRightPrepend h) := by
  rintro ⟨w₁, w₂⟩ ⟨u₁, u₂⟩ heq
  dsimp only [fockRightPrepend] at heq
  injection heq with h1 h2
  injection h2 with _ hu
  subst h1 hu
  rfl

private lemma div_mod_unique {n d q r : ℕ} (hr : r < d) (h : d * q + r = n) :
    n / d = q ∧ n % d = r := by
  have h1 : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have h2 : n % d < d := Nat.mod_lt n (Nat.lt_of_le_of_lt (Nat.zero_le r) hr)
  have hq : n / d = q := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : d * (n / d + 1) ≤ d * q := Nat.mul_le_mul_left d hlt
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    · have hle : d * (q + 1) ≤ d * (n / d) := Nat.mul_le_mul_left d hgt
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
  rw [hq] at h1
  exact ⟨hq, by omega⟩

/-- Cumulative branching exponent at word length `n` for period parameter `P : ℕ`:
in each block `q = n / (P + 1)` of length `P + 1`, the first `P` steps always branch while the
final step branches precisely when `Nat.sqrt (q + 1) = Nat.sqrt q + 1`. -/
def expCount (P n : ℕ) : ℕ :=
  P * (n / (P + 1)) + n % (P + 1) + Nat.sqrt (n / (P + 1))

@[simp]
theorem expCount_zero (P : ℕ) : expCount P 0 = 0 := by
  simp [expCount]

theorem expCount_succ_eq (P n : ℕ) :
    expCount P (n + 1) = expCount P n ∨ expCount P (n + 1) = expCount P n + 1 := by
  let q := n / (P + 1)
  let r := n % (P + 1)
  have hr : r < P + 1 := Nat.mod_lt n (Nat.succ_pos P)
  have hn : (P + 1) * q + r = n := Nat.div_add_mod n (P + 1)
  by_cases hrP : r < P
  · have hsum : (P + 1) * q + (r + 1) = n + 1 := by
      calc
        (P + 1) * q + (r + 1) = ((P + 1) * q + r) + 1 := by ring
        _ = n + 1 := by rw [hn]
    rcases div_mod_unique (d := P + 1) (q := q) (r := r + 1) (by omega) hsum with ⟨hdiv, hmod⟩
    right
    unfold expCount
    rw [hdiv, hmod]
    change P * q + (r + 1) + Nat.sqrt q = P * q + r + Nat.sqrt q + 1
    omega
  · have hr_eq : r = P := by omega
    have hsum : (P + 1) * (q + 1) + 0 = n + 1 := by
      calc
        (P + 1) * (q + 1) + 0 = ((P + 1) * q + P) + 1 := by ring
        _ = ((P + 1) * q + r) + 1 := by rw [hr_eq]
        _ = n + 1 := by rw [hn]
    rcases div_mod_unique (d := P + 1) (q := q + 1) (r := 0) (Nat.succ_pos P) hsum with
      ⟨hdiv, hmod⟩
    have hlo : Nat.sqrt q ≤ Nat.sqrt (q + 1) := Nat.sqrt_le_sqrt (Nat.le_succ q)
    have hhi : Nat.sqrt (q + 1) ≤ Nat.sqrt q + 1 := Nat.sqrt_succ_le_succ_sqrt q
    unfold expCount
    rw [hdiv, hmod]
    change P * (q + 1) + 0 + Nat.sqrt (q + 1) = P * q + r + Nat.sqrt q ∨
      P * (q + 1) + 0 + Nat.sqrt (q + 1) = P * q + r + Nat.sqrt q + 1
    rw [Nat.mul_succ, hr_eq]
    omega

theorem expCount_mul_sq (P m : ℕ) :
    expCount P ((P + 1) * m ^ 2) = P * m ^ 2 + m := by
  rcases div_mod_unique (d := P + 1) (q := m ^ 2) (r := 0) (Nat.succ_pos P)
      (Nat.add_zero ((P + 1) * m ^ 2)) with ⟨hdiv, hmod⟩
  unfold expCount
  rw [hdiv, hmod, Nat.sqrt_eq' m]
  omega

/-- Depth `n` is a full-alphabet branching depth when `expCount P (n + 1) = expCount P n + 1`. -/
def isBranching (P n : ℕ) : Prop :=
  expCount P (n + 1) = expCount P n + 1

instance (P n : ℕ) : Decidable (isBranching P n) := by
  unfold isBranching; infer_instance

/-- Symbol-transition mask at depth `n`: permits every `g : V` at branching depths and only `g₀`
at non-branching depths. -/
def allowStep {V : Type*} (g₀ : V) (P : ℕ) (g : V) (n : ℕ) : Prop :=
  isBranching P n ∨ g = g₀

instance {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (g : V) (n : ℕ) :
    Decidable (allowStep g₀ P g n) := by
  unfold allowStep; infer_instance

/-- Masked infinite-dimensional spatial tensor-product NPO assignment on `ℓ²(List V × List V)`
attaining exact maximum real right eigenvalue `|V|^{P / (2(P + 1))}` when `2 ≤ |V|`. -/
def attainedFockNPO (V : Type*) [DecidableEq V] (g₀ : V) (P : ℕ) :
    MeiburgNPOOperatorData V (L2Seq (List V × List V)) where
  U_L g := maskCLM (fun p : List V × List V => allowStep g₀ P g p.1.length) *
           pullCLM (fockLeftPrepend g) (fockLeftPrepend_injective g)
  U_R h := maskCLM (fun p : List V × List V => allowStep g₀ P h p.2.length) *
           pullCLM (fockRightPrepend h) (fockRightPrepend_injective h)
  U g h := (maskCLM (fun p : List V × List V => allowStep g₀ P g p.1.length) *
            pullCLM (fockLeftPrepend g) (fockLeftPrepend_injective g)) *
           (maskCLM (fun p : List V × List V => allowStep g₀ P h p.2.length) *
            pullCLM (fockRightPrepend h) (fockRightPrepend_injective h))
  S := pullCLM (Equiv.prodComm (List V) (List V)) (Equiv.prodComm (List V) (List V)).injective
  D := maskCLM (fun p : List V × List V => p.1 = p.2)
  F := maskCLM (fun p : List V × List V => p.1.length = p.2.length)

theorem attainedFockNPO_U_apply {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (g h : V)
    (f : L2Seq (List V × List V)) (w₁ w₂ : List V) :
    ((attainedFockNPO V g₀ P).U g h f) (w₁, w₂) =
      if allowStep g₀ P g w₁.length ∧ allowStep g₀ P h w₂.length then
        f (g :: w₁, h :: w₂)
      else 0 := by
  simp only [attainedFockNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply,
    fockLeftPrepend, fockRightPrepend]
  by_cases h1 : allowStep g₀ P g w₁.length <;>
    by_cases h2 : allowStep g₀ P h w₂.length <;> simp [h1, h2]

theorem attainedFockNPO_final_comm_U {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (g h : V) :
    (attainedFockNPO V g₀ P).F * (attainedFockNPO V g₀ P).U g h =
      (attainedFockNPO V g₀ P).U g h * (attainedFockNPO V g₀ P).F := by
  ext f : 1
  apply lp.ext; funext ⟨w₁, w₂⟩
  change (if w₁.length = w₂.length then ((attainedFockNPO V g₀ P).U g h f) (w₁, w₂) else 0) =
    ((attainedFockNPO V g₀ P).U g h ((attainedFockNPO V g₀ P).F f)) (w₁, w₂)
  rw [attainedFockNPO_U_apply, attainedFockNPO_U_apply]
  change (if w₁.length = w₂.length then
      if allowStep g₀ P g w₁.length ∧ allowStep g₀ P h w₂.length then f (g :: w₁, h :: w₂) else 0
    else 0) =
    if allowStep g₀ P g w₁.length ∧ allowStep g₀ P h w₂.length then
      (if (g :: w₁).length = (h :: w₂).length then f (g :: w₁, h :: w₂) else 0)
    else 0
  simp only [List.length_cons, Nat.add_right_cancel_iff]
  by_cases hlen : w₁.length = w₂.length <;>
    by_cases hstep : allowStep g₀ P g w₁.length ∧ allowStep g₀ P h w₂.length <;>
    simp [hlen, hstep]

/-- `attainedFockNPO V g₀ P` satisfies **both** `IsMeiburgForwardNPO G` and
`IsMeiburgBackwardNPO G` simultaneously for **every** simple graph `G : SimpleGraph V`. -/
theorem attainedFockNPO_valid {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (G : SimpleGraph V) :
    IsMeiburgForwardNPO G (attainedFockNPO V g₀ P) ∧
      IsMeiburgBackwardNPO G (attainedFockNPO V g₀ P) := by
  let op := attainedFockNPO V g₀ P
  have hS_sa : star op.S = op.S := by
    dsimp only [op, attainedFockNPO]
    rw [pullCLM_equiv_star]
    rfl
  have hD_sa : star op.D = op.D := maskCLM_star _
  have hD_id : op.D * op.D = op.D := maskCLM_idem _
  have hF_sa : star op.F = op.F := maskCLM_star _
  have hF_id : op.F * op.F = op.F := maskCLM_idem _
  have hD_le_F : op.D ≤ op.F := maskCLM_mono fun _ h => congrArg List.length h
  have hcore : IsMeiburgCoreValid G op :=
    { comm := fun g h => by
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
        simp only [op, attainedFockNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply,
          fockLeftPrepend, fockRightPrepend]
        by_cases h1 : allowStep g₀ P g w₁.length <;>
          by_cases h2 : allowStep g₀ P h w₂.length <;> simp [h1, h2]
      prod_eq := fun _ _ => rfl
      ul_dom_le := fun g => maskedPull_dom_bounds _ _ (fockLeftPrepend_injective g)
      ul_cod_le := fun g => maskedPull_cod_bounds _ _ (fockLeftPrepend_injective g)
      ul_partialIso := fun g => maskedPull_partialIso _ _ (fockLeftPrepend_injective g)
      ur_dom_le := fun h => maskedPull_dom_bounds _ _ (fockRightPrepend_injective h)
      ur_cod_le := fun h => maskedPull_cod_bounds _ _ (fockRightPrepend_injective h)
      ur_partialIso := fun h => maskedPull_partialIso _ _ (fockRightPrepend_injective h)
      swap_selfAdjoint := hS_sa
      swap_sq := by ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩; rfl
      swap_intertwine := fun g => by
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
        simp only [op, attainedFockNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply,
          Equiv.prodComm_apply, Prod.swap_prod_mk, fockLeftPrepend, fockRightPrepend]
      diag_selfAdjoint := hD_sa
      diag_idem := hD_id
      final_selfAdjoint := hF_sa
      final_idem := hF_id
      swap_comm_diag := by
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
        simp only [op, attainedFockNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply,
          Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, eq_comm]
      swap_comm_final := by
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
        simp only [op, attainedFockNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply,
          Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, eq_comm]
      diag_comm_final := by
        rw [(proj_le_iff_mul_eq hD_sa hD_id hF_sa hF_id).mp hD_le_F]
        have hs := congrArg star ((proj_le_iff_mul_eq hD_sa hD_id hF_sa hF_id).mp hD_le_F)
        simpa [star_mul, hD_sa, hF_sa] using hs
      diag_le_final := hD_le_F
      diag_closed := fun g => by
        rw [proj_conj_eq_iff hD_sa hD_id]
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
        change (if w₁ = w₂ then (op.U g g (op.D f)) (w₁, w₂) else 0) =
          (op.U g g (op.D f)) (w₁, w₂)
        by_cases hw : w₁ = w₂
        · simp [hw]
        · simp only [hw, ↓reduceIte]
          rw [attainedFockNPO_U_apply]
          change 0 = if allowStep g₀ P g w₁.length ∧ allowStep g₀ P g w₂.length then
            (if g :: w₁ = g :: w₂ then f (g :: w₁, g :: w₂) else 0) else 0
          simp [hw]
      confusable_orth := fun g h hadj => by
        rw [confusable_orth_iff hD_sa hD_id hF_sa]
        have hne : g ≠ h := G.ne_of_adj hadj
        ext f : 1; apply lp.ext; funext ⟨w₁, w₂⟩
        rw [zero_apply]
        change (if w₁.length = w₂.length then (op.U g h (op.D f)) (w₁, w₂) else 0) = 0
        rw [attainedFockNPO_U_apply]
        change (if w₁.length = w₂.length then
          if allowStep g₀ P g w₁.length ∧ allowStep g₀ P h w₂.length then
            (if g :: w₁ = h :: w₂ then f (g :: w₁, h :: w₂) else 0)
          else 0 else 0) = 0
        simp [hne] }
  have hFU : ∀ g h : V, op.F * op.U g h * op.F = op.U g h * op.F := by
    intro g h
    have hcomm : op.F * op.U g h = op.U g h * op.F := attainedFockNPO_final_comm_U g₀ P g h
    rw [hcomm, mul_assoc, hF_id]
  have hFstarU : ∀ g h : V, op.F * star (op.U g h) * op.F = star (op.U g h) * op.F := by
    intro g h
    have hcomm : op.F * star (op.U g h) = star (op.U g h) * op.F := by
      have hs := congrArg star (show op.F * op.U g h = op.U g h * op.F from
        attainedFockNPO_final_comm_U g₀ P g h)
      simpa [star_mul, hF_sa] using hs.symm
    rw [hcomm, mul_assoc, hF_id]
  have hfwd : IsForwardFinalClosed G op :=
    ⟨fun g => (proj_conj_eq_iff hF_sa hF_id _).mpr (hFU g g),
     fun g h _ => (proj_conj_eq_iff hF_sa hF_id _).mpr (hFU g h)⟩
  have hbwd : IsBackwardFinalClosed G op :=
    ⟨fun g => by
        have := (proj_conj_eq_iff hF_sa hF_id (star (op.U g g))).mpr (hFstarU g g)
        simpa [star_star] using this,
     fun g h _ => by
        have := (proj_conj_eq_iff hF_sa hF_id (star (op.U g h))).mpr (hFstarU g h)
        simpa [star_star] using this⟩
  exact ⟨⟨hcore, hfwd⟩, ⟨hcore, hbwd⟩⟩

/-! ## Exact attainment and maximality of `Λ_P = |V|^{P / (2(P + 1))}` -/

/-- Exact enumeration of all `List V` words of length `n`. -/
def wordsOfLength (V : Type*) [Fintype V] [DecidableEq V] : ℕ → Finset (List V)
  | 0 => {[]}
  | n + 1 => (Finset.univ ×ˢ wordsOfLength V n).map
      ⟨fun p => p.1 :: p.2, fun p₁ p₂ h => by
        injection h with h1 h2; exact Prod.ext h1 h2⟩

theorem mem_wordsOfLength_iff {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ {n : ℕ} {w : List V}, w ∈ wordsOfLength V n ↔ w.length = n
  | 0, [] => by simp [wordsOfLength]
  | 0, _ :: _ => by simp [wordsOfLength]
  | n + 1, [] => by simp [wordsOfLength]
  | n + 1, g :: u => by
      simp only [wordsOfLength, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.exists, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨a, v, hv, hEq⟩
        injection hEq with _ huv
        subst huv
        exact mem_wordsOfLength_iff.mp hv
      · intro hlen
        exact ⟨g, u, mem_wordsOfLength_iff.mpr hlen, rfl⟩

/-- Allowed symbols at depth `n` for `attainedFockNPO V g₀ P`. -/
def allowedSymbols {V : Type*} [Fintype V] [DecidableEq V] (g₀ : V) (P n : ℕ) : Finset V :=
  Finset.univ.filter (fun g => allowStep g₀ P g n)

theorem card_allowedSymbols_mul_pow {V : Type*} [Fintype V] [DecidableEq V]
    (g₀ : V) (P n : ℕ) :
    (allowedSymbols g₀ P n).card * (Fintype.card V) ^ (expCount P n) =
      (Fintype.card V) ^ (expCount P (n + 1)) := by
  by_cases hb : isBranching P n
  · have hall : allowedSymbols g₀ P n = Finset.univ := by
      ext g; simp [allowedSymbols, allowStep, hb]
    have hexp : expCount P (n + 1) = expCount P n + 1 := hb
    rw [hall, Finset.card_univ, hexp, pow_succ']
  · have hexp : expCount P (n + 1) = expCount P n := (expCount_succ_eq P n).resolve_right hb
    have hsing : allowedSymbols g₀ P n = {g₀} := by
      ext g; simp [allowedSymbols, allowStep, hb]
    rw [hsing, Finset.card_singleton, one_mul, hexp]

/-- Boolean tree-membership check for allowed words in `attainedFockNPO V g₀ P`. -/
def inTreeBool {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) : List V → Bool
  | [] => true
  | g :: w => decide (allowStep g₀ P g w.length) && inTreeBool g₀ P w

/-- Tree membership predicate for allowed words in `attainedFockNPO V g₀ P`. -/
def inTree {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (w : List V) : Prop :=
  inTreeBool g₀ P w = true

instance {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) : DecidablePred (inTree g₀ P) := by
  unfold inTree; infer_instance

@[simp]
theorem inTree_nil {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) :
    inTree g₀ P ([] : List V) := rfl

@[simp]
theorem inTree_cons {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (g : V) (w : List V) :
    inTree g₀ P (g :: w) ↔ allowStep g₀ P g w.length ∧ inTree g₀ P w := by
  simp [inTree, inTreeBool]

/-- Exact enumeration of allowed tree words of length `n`. -/
def treeWords (V : Type*) [Fintype V] [DecidableEq V] (g₀ : V) (P : ℕ) : ℕ → Finset (List V)
  | 0 => {[]}
  | n + 1 => (allowedSymbols g₀ P n ×ˢ treeWords V g₀ P n).map
      ⟨fun p => p.1 :: p.2, fun p₁ p₂ h => by
        injection h with h1 h2; exact Prod.ext h1 h2⟩

theorem card_treeWords (V : Type*) [Fintype V] [DecidableEq V] (g₀ : V) (P : ℕ) :
    ∀ n : ℕ, (treeWords V g₀ P n).card = (Fintype.card V) ^ (expCount P n)
  | 0 => by simp [treeWords]
  | n + 1 => by
      simp [treeWords, card_treeWords V g₀ P n, card_allowedSymbols_mul_pow]

theorem mem_treeWords_iff {V : Type*} [Fintype V] [DecidableEq V] {g₀ : V} {P : ℕ} :
    ∀ {n : ℕ} {w : List V}, w ∈ treeWords V g₀ P n ↔ w.length = n ∧ inTree g₀ P w
  | 0, [] => by simp [treeWords]
  | 0, _ :: _ => by simp [treeWords]
  | n + 1, [] => by simp [treeWords]
  | n + 1, g :: u => by
      simp only [treeWords, Finset.mem_map, Finset.mem_product, allowedSymbols,
        Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists, List.length_cons,
        Nat.add_right_cancel_iff, inTree_cons]
      constructor
      · rintro ⟨a, v, ⟨ha, hv⟩, hEq⟩
        injection hEq with hag huv
        subst hag huv
        rcases mem_treeWords_iff.mp hv with ⟨hlen, htr⟩
        rw [← hlen] at ha
        exact ⟨hlen, ha, htr⟩
      · rintro ⟨hlen, hstep, htr⟩
        rw [hlen] at hstep
        exact ⟨g, u, ⟨hstep, mem_treeWords_iff.mpr ⟨hlen, htr⟩⟩, rfl⟩

/-- Elementary geometric partial-sum bound `∑_{n < N} q^n ≤ 1 / (1 - q)` for `0 ≤ q < 1`. -/
theorem geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, q ^ n ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [le_div_iff₀ h1q]
  have hident : (∑ n ∈ Finset.range N, q ^ n) * (1 - q) = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
  rw [hident]
  have hpow : 0 ≤ q ^ N := pow_nonneg hq0 N
  linarith

/-- Exact maximum real right eigenvalue `Λ_P = |V|^{P / (2(P + 1))}` attained by
`objectiveOp (attainedFockNPO V g₀ P)` when `2 ≤ |V|`. -/
def fockMaxEigenvalue (V : Type*) [Fintype V] (P : ℕ) : ℝ :=
  (Fintype.card V : ℝ) ^ ((P : ℝ) / (2 * ((P : ℝ) + 1)))

theorem fockMaxEigenvalue_pos {V : Type*} [Fintype V] [Nonempty V] (P : ℕ) :
    0 < fockMaxEigenvalue V P :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _

theorem fockMaxEigenvalue_pow_two_mul_succ (V : Type*) [Fintype V] (P : ℕ) :
    (fockMaxEigenvalue V P) ^ (2 * (P + 1)) = (Fintype.card V : ℝ) ^ P := by
  unfold fockMaxEigenvalue
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  have hden : (2 : ℝ) * ((P : ℝ) + 1) ≠ 0 := by positivity
  have hexp : ((P : ℝ) / (2 * ((P : ℝ) + 1))) * ((2 * (P + 1) : ℕ) : ℝ) = (P : ℝ) := by
    push_cast
    exact div_mul_cancel₀ (P : ℝ) hden
  rw [hexp, Real.rpow_natCast]

private lemma two_t_add_one_mul_two_pow_le :
    ∀ t : ℕ, (2 * (t : ℝ) + 1) * (2 : ℝ) ^ t ≤ 3 * (3 : ℝ) ^ t
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | t + 3 => by
      have ih := two_t_add_one_mul_two_pow_le (t + 2)
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (t + 2) := by positivity
      calc
        (2 * ((t + 3 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (t + 3)
            = (4 * (t : ℝ) + 14) * (2 : ℝ) ^ (t + 2) := by push_cast; rw [pow_succ]; ring
        _ ≤ (6 * (t : ℝ) + 15) * (2 : ℝ) ^ (t + 2) := by nlinarith
        _ = 3 * ((2 * ((t + 2 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (t + 2)) := by push_cast; ring
        _ ≤ 3 * (3 * (3 : ℝ) ^ (t + 2)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 3 * (3 : ℝ) ^ (t + 3) := by rw [pow_succ]; ring

private lemma sum_range_sq_half_pow_sqrt :
    ∀ M : ℕ,
      (∑ q ∈ Finset.range (M ^ 2), ((1 : ℝ) / 2) ^ (Nat.sqrt q)) =
        ∑ t ∈ Finset.range M, (2 * (t : ℝ) + 1) * ((1 : ℝ) / 2) ^ t
  | 0 => by simp
  | M + 1 => by
      have hsq : (M + 1) ^ 2 = M ^ 2 + (2 * M + 1) := by ring
      rw [hsq, Finset.sum_range_add, sum_range_sq_half_pow_sqrt M]
      conv_rhs => rw [Finset.sum_range_succ]
      congr 1
      have hconst : ∀ i ∈ Finset.range (2 * M + 1),
          ((1 : ℝ) / 2) ^ (Nat.sqrt (M ^ 2 + i)) = ((1 : ℝ) / 2) ^ M := by
        intro i hi
        have hi_lt : i < 2 * M + 1 := Finset.mem_range.mp hi
        rw [Nat.sqrt_add_eq' M (by omega)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

private lemma sum_range_mul_half_pow_sqrt_div (P : ℕ) :
    ∀ K : ℕ,
      (∑ n ∈ Finset.range ((P + 1) * K), ((1 : ℝ) / 2) ^ (Nat.sqrt (n / (P + 1)))) =
        ((P : ℝ) + 1) * ∑ q ∈ Finset.range K, ((1 : ℝ) / 2) ^ (Nat.sqrt q)
  | 0 => by simp
  | K + 1 => by
      rw [Nat.mul_succ, Finset.sum_range_add, sum_range_mul_half_pow_sqrt_div P K]
      conv_rhs => rw [Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∀ r ∈ Finset.range (P + 1),
          ((1 : ℝ) / 2) ^ (Nat.sqrt (((P + 1) * K + r) / (P + 1))) =
            ((1 : ℝ) / 2) ^ (Nat.sqrt K) := by
        intro r hr
        have hdiv := (div_mod_unique (n := (P + 1) * K + r) (d := P + 1) (q := K) (r := r)
          (Finset.mem_range.mp hr) rfl).1
        rw [hdiv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

private lemma level_energy_le_half_pow_sqrt {V : Type*} [Fintype V]
    (hk2 : 2 ≤ Fintype.card V) (P n : ℕ) :
    (fockMaxEigenvalue V P) ^ (2 * n) / ((Fintype.card V : ℝ) ^ (expCount P n)) ≤
      ((1 : ℝ) / 2) ^ (Nat.sqrt (n / (P + 1))) := by
  let k : ℝ := (Fintype.card V : ℝ)
  have hk_ge2 : (2 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hk2
  have hk_ge1 : (1 : ℝ) ≤ k := by linarith
  have hk_pos : (0 : ℝ) < k := by linarith
  let q := n / (P + 1)
  let r := n % (P + 1)
  have hn : (P + 1) * q + r = n := Nat.div_add_mod n (P + 1)
  have hpow_le : (fockMaxEigenvalue V P) ^ (2 * n) ≤ k ^ (P * q + r) := by
    by_contra hgt
    have hlt : k ^ (P * q + r) < (fockMaxEigenvalue V P) ^ (2 * n) := lt_of_not_ge hgt
    have h1 : (k ^ (P * q + r)) ^ (P + 1) < ((fockMaxEigenvalue V P) ^ (2 * n)) ^ (P + 1) :=
      pow_lt_pow_left₀ hlt (by positivity) (Nat.succ_ne_zero P)
    have hR : ((fockMaxEigenvalue V P) ^ (2 * n)) ^ (P + 1) = k ^ (P * n) := by
      have hexp : (2 * n) * (P + 1) = (2 * (P + 1)) * n := by ring
      rw [← pow_mul, hexp, pow_mul, fockMaxEigenvalue_pow_two_mul_succ, ← pow_mul]
    have hL : k ^ (P * n) ≤ (k ^ (P * q + r)) ^ (P + 1) := by
      rw [← pow_mul]
      refine pow_le_pow_right₀ hk_ge1 ?_
      nlinarith [hn]
    linarith
  have h2_le_k : (2 : ℝ) ^ (Nat.sqrt q) ≤ k ^ (Nat.sqrt q) :=
    pow_le_pow_left₀ (by norm_num) hk_ge2 _
  have hexp_split : k ^ (expCount P n) = k ^ (P * q + r) * k ^ (Nat.sqrt q) := by
    unfold expCount
    change k ^ (P * q + r + Nat.sqrt q) = _
    rw [pow_add]
  have hmul : (fockMaxEigenvalue V P) ^ (2 * n) * (2 : ℝ) ^ (Nat.sqrt q) ≤ k ^ (expCount P n) := by
    rw [hexp_split]
    exact mul_le_mul hpow_le h2_le_k (by positivity) (by positivity)
  have hden1 : (0 : ℝ) < k ^ (expCount P n) := pow_pos hk_pos _
  have hhalf_mul : ((1 : ℝ) / 2) ^ (Nat.sqrt q) * (2 : ℝ) ^ (Nat.sqrt q) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [div_le_iff₀ hden1]
  change (fockMaxEigenvalue V P) ^ (2 * n) ≤ ((1 : ℝ) / 2) ^ (Nat.sqrt q) * k ^ (expCount P n)
  have hmul2 : ((1 : ℝ) / 2) ^ (Nat.sqrt q) *
      ((fockMaxEigenvalue V P) ^ (2 * n) * (2 : ℝ) ^ (Nat.sqrt q)) ≤
      ((1 : ℝ) / 2) ^ (Nat.sqrt q) * k ^ (expCount P n) :=
    mul_le_mul_of_nonneg_left hmul (by positivity)
  have hlhs : ((1 : ℝ) / 2) ^ (Nat.sqrt q) *
      ((fockMaxEigenvalue V P) ^ (2 * n) * (2 : ℝ) ^ (Nat.sqrt q)) =
      (fockMaxEigenvalue V P) ^ (2 * n) := by
    calc
      ((1 : ℝ) / 2) ^ (Nat.sqrt q) *
          ((fockMaxEigenvalue V P) ^ (2 * n) * (2 : ℝ) ^ (Nat.sqrt q))
          = (fockMaxEigenvalue V P) ^ (2 * n) *
              (((1 : ℝ) / 2) ^ (Nat.sqrt q) * (2 : ℝ) ^ (Nat.sqrt q)) := by ring
      _ = (fockMaxEigenvalue V P) ^ (2 * n) := by rw [hhalf_mul, mul_one]
  rwa [hlhs] at hmul2

/-- Diagonal tree pairs `(w, w)` with `w ∈ treeWords V g₀ P n` for `n < N`. -/
def diagTreeWordsBelow (V : Type*) [Fintype V] [DecidableEq V] (g₀ : V) (P N : ℕ) :
    Finset (List V × List V) :=
  (Finset.range N).biUnion fun n =>
    (treeWords V g₀ P n).map
      ⟨fun w => (w, w), fun _ _ h => (Prod.mk.inj h).1⟩

/-- Coordinate function of the attained boundary eigenvector of `attainedFockNPO V g₀ P` at
eigenvalue `fockMaxEigenvalue V P`. -/
def attainedEigFun (V : Type*) [Fintype V] [DecidableEq V] (g₀ : V) (P : ℕ)
    (p : List V × List V) : ℂ :=
  if p.1 = p.2 ∧ inTree g₀ P p.1 then
    (((fockMaxEigenvalue V P) ^ p.1.length /
      ((Fintype.card V : ℝ) ^ (expCount P p.1.length))) : ℝ)
  else
    0

theorem memℓp_attainedEigFun {V : Type*} [Fintype V] [DecidableEq V]
    (hk2 : 2 ≤ Fintype.card V) (g₀ : V) (P : ℕ) :
    Memℓp (attainedEigFun V g₀ P) 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let k : ℝ := (Fintype.card V : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  have hΛ_pos : 0 < fockMaxEigenvalue V P := fockMaxEigenvalue_pos P
  refine memℓp_gen' (C := 12 * ((P : ℝ) + 1)) fun s => ?_
  let N₀ : ℕ := s.sup (fun p => p.1.length)
  let M : ℕ := Nat.sqrt (N₀ / (P + 1)) + 1
  let B : ℕ := (P + 1) * M ^ 2
  have hB_gt : ∀ p ∈ s, p.1.length < B := by
    intro p hp
    have hlen_le : p.1.length ≤ N₀ := Finset.le_sup (f := fun q : List V × List V => q.1.length) hp
    have hdiv_le : p.1.length / (P + 1) ≤ N₀ / (P + 1) := Nat.div_le_div_right hlen_le
    have hdiv_lt : N₀ / (P + 1) < M ^ 2 := Nat.lt_succ_sqrt' (N₀ / (P + 1))
    have hq_lt : p.1.length / (P + 1) + 1 ≤ M ^ 2 := Nat.lt_of_le_of_lt hdiv_le hdiv_lt
    have hrem : p.1.length % (P + 1) < P + 1 := Nat.mod_lt _ (Nat.succ_pos P)
    have hdm : (P + 1) * (p.1.length / (P + 1)) + p.1.length % (P + 1) = p.1.length :=
      Nat.div_add_mod _ _
    calc
      p.1.length < (P + 1) * (p.1.length / (P + 1)) + (P + 1) := by omega
      _ = (P + 1) * (p.1.length / (P + 1) + 1) := by ring
      _ ≤ (P + 1) * M ^ 2 := Nat.mul_le_mul_left (P + 1) hq_lt
  have hterm : ∀ p : List V × List V,
      ‖attainedEigFun V g₀ P p‖ ^ (2 : ℝ≥0∞).toReal =
        if p.1 = p.2 ∧ inTree g₀ P p.1 then
          (fockMaxEigenvalue V P) ^ (2 * p.1.length) / (k ^ (2 * expCount P p.1.length))
        else 0 := by
    intro p
    unfold attainedEigFun
    split_ifs
    · have hnonneg : 0 ≤ (fockMaxEigenvalue V P) ^ p.1.length / (k ^ (expCount P p.1.length)) :=
        div_nonneg (pow_nonneg hΛ_pos.le _) (pow_nonneg hk_pos.le _)
      rw [two_toReal, Real.rpow_two, Complex.norm_real, Real.norm_of_nonneg hnonneg,
          div_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm (expCount P p.1.length) 2]
    · rw [norm_zero, Real.zero_rpow two_toReal_pos.ne']
  simp_rw [hterm]
  have hsub : s.filter (fun p => p.1 = p.2 ∧ inTree g₀ P p.1) ⊆ diagTreeWordsBelow V g₀ P B := by
    intro ⟨w₁, w₂⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hEq, htr⟩
    dsimp only at hEq htr
    subst hEq
    refine Finset.mem_biUnion.mpr ⟨w₁.length, Finset.mem_range.mpr (hB_gt (w₁, w₁) hmem), ?_⟩
    exact Finset.mem_map.mpr ⟨w₁, mem_treeWords_iff.mpr ⟨rfl, htr⟩, rfl⟩
  calc
    (∑ p ∈ s,
        if p.1 = p.2 ∧ inTree g₀ P p.1 then
          (fockMaxEigenvalue V P) ^ (2 * p.1.length) / (k ^ (2 * expCount P p.1.length))
        else 0)
        = ∑ p ∈ s.filter (fun p => p.1 = p.2 ∧ inTree g₀ P p.1),
            (fockMaxEigenvalue V P) ^ (2 * p.1.length) / (k ^ (2 * expCount P p.1.length)) := by
          rw [← Finset.sum_filter]
    _ ≤ ∑ p ∈ diagTreeWordsBelow V g₀ P B,
          (fockMaxEigenvalue V P) ^ (2 * p.1.length) / (k ^ (2 * expCount P p.1.length)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ n ∈ Finset.range B, (fockMaxEigenvalue V P) ^ (2 * n) / (k ^ (expCount P n)) := by
          unfold diagTreeWordsBelow
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_map]
            have hconst : ∀ w ∈ treeWords V g₀ P n,
                (fockMaxEigenvalue V P) ^
                    (2 * ((⟨fun w => (w, w), fun _ _ h => (Prod.mk.inj h).1⟩ :
                      List V ↪ List V × List V) w).1.length) /
                  (k ^ (2 * expCount P ((⟨fun w => (w, w), fun _ _ h => (Prod.mk.inj h).1⟩ :
                      List V ↪ List V × List V) w).1.length)) =
                (fockMaxEigenvalue V P) ^ (2 * n) / (k ^ (2 * expCount P n)) := by
              intro w hw
              change (fockMaxEigenvalue V P) ^ (2 * w.length) / (k ^ (2 * expCount P w.length)) = _
              rw [(mem_treeWords_iff.mp hw).1]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_treeWords, nsmul_eq_mul,
                Nat.cast_pow]
            have hpow_ne : k ^ (expCount P n) ≠ 0 := pow_ne_zero _ hk_pos.ne'
            have htwo : k ^ (2 * expCount P n) = k ^ (expCount P n) * k ^ (expCount P n) := by
              rw [two_mul, pow_add]
            dsimp only [k] at hpow_ne htwo ⊢
            rw [htwo]
            field_simp [hpow_ne]
          · intro n₁ _ n₂ _ hne t ht₁ ht₂ p hp
            rcases Finset.mem_map.mp (ht₁ hp) with ⟨w₁, hw₁, rfl⟩
            rcases Finset.mem_map.mp (ht₂ hp) with ⟨w₂, hw₂, hEq⟩
            have hw : w₂ = w₁ := (Prod.mk.inj hEq).1
            subst hw
            exact False.elim
              (hne ((mem_treeWords_iff.mp hw₁).1.symm.trans (mem_treeWords_iff.mp hw₂).1))
    _ ≤ ∑ n ∈ Finset.range B, ((1 : ℝ) / 2) ^ (Nat.sqrt (n / (P + 1))) :=
          Finset.sum_le_sum fun n _ => level_energy_le_half_pow_sqrt hk2 P n
    _ = ((P : ℝ) + 1) * ∑ t ∈ Finset.range M, (2 * (t : ℝ) + 1) * ((1 : ℝ) / 2) ^ t := by
          dsimp only [B]
          rw [sum_range_mul_half_pow_sqrt_div P (M ^ 2), sum_range_sq_half_pow_sqrt M]
    _ ≤ ((P : ℝ) + 1) * ∑ t ∈ Finset.range M, 3 * ((3 : ℝ) / 4) ^ t := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
          have h1 := two_t_add_one_mul_two_pow_le t
          have h4_pos : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
          have hL : (2 * (t : ℝ) + 1) * ((1 : ℝ) / 2) ^ t =
              ((2 * (t : ℝ) + 1) * (2 : ℝ) ^ t) / (4 : ℝ) ^ t := by
            rw [mul_div_assoc]
            congr 1
            rw [← div_pow]
            norm_num
          have hR : 3 * ((3 : ℝ) / 4) ^ t = (3 * (3 : ℝ) ^ t) / (4 : ℝ) ^ t := by
            rw [div_pow, mul_div_assoc]
          rw [hL, hR]
          exact div_le_div_of_nonneg_right h1 h4_pos.le
    _ = ((P : ℝ) + 1) * (3 * ∑ t ∈ Finset.range M, ((3 : ℝ) / 4) ^ t) := by
          rw [← Finset.mul_sum]
    _ ≤ ((P : ℝ) + 1) * (3 * (1 / (1 - (3 : ℝ) / 4))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (geom_sum_le_inv_one_sub (by norm_num) (by norm_num) M) (by norm_num))
            (by positivity)
    _ = 12 * ((P : ℝ) + 1) := by ring

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      by_cases hs : s.card = 0
      · have hse : s = ∅ := Finset.card_eq_zero.mp hs
        subst hse
        simp
      · have hk_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
        have hdiff : 0 ≤ (s.card : ℝ) * (((s.card : ℝ) + 1) * ((f a) ^ 2 + ∑ x ∈ s, (f x) ^ 2) -
            (f a + ∑ x ∈ s, f x) ^ 2) := by
          have hid : (s.card : ℝ) * (((s.card : ℝ) + 1) * ((f a) ^ 2 + ∑ x ∈ s, (f x) ^ 2) -
              (f a + ∑ x ∈ s, f x) ^ 2) =
              ((s.card : ℝ) * f a - ∑ x ∈ s, f x) ^ 2 +
                ((s.card : ℝ) + 1) * ((s.card : ℝ) * (∑ x ∈ s, (f x) ^ 2) -
                  (∑ x ∈ s, f x) ^ 2) := by ring
          rw [hid]
          exact add_nonneg (sq_nonneg _)
            (mul_nonneg (by positivity) (sub_nonneg.mpr ih))
        have hnonneg : 0 ≤ ((s.card : ℝ) + 1) * ((f a) ^ 2 + ∑ x ∈ s, (f x) ^ 2) -
            (f a + ∑ x ∈ s, f x) ^ 2 := by
          by_contra hneg
          have hlt : ((s.card : ℝ) + 1) * ((f a) ^ 2 + ∑ x ∈ s, (f x) ^ 2) -
              (f a + ∑ x ∈ s, f x) ^ 2 < 0 := lt_of_not_ge hneg
          linarith [mul_neg_of_pos_of_neg hk_pos hlt]
        linarith

private lemma one_add_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ m : ℕ, 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := one_add_mul_le_pow hδ m
      have hm : 0 ≤ (m : ℝ) * δ ^ 2 := by positivity
      calc
        1 + ((m + 1 : ℕ) : ℝ) * δ = (1 + (m : ℝ) * δ) * (1 + δ) - (m : ℝ) * δ ^ 2 := by
          push_cast; ring
        _ ≤ (1 + (m : ℝ) * δ) * (1 + δ) := by linarith
        _ ≤ (1 + δ) ^ m * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + δ) ^ (m + 1) := (pow_succ _ _).symm

/-- **Exact Attained Maximum Right Eigenvalue of `attainedFockNPO V g₀ P`**:
For every finite vertex type `V` with `2 ≤ |V|`, designated symbol `g₀ : V`, and period parameter
`P : ℕ`, `objectiveOp (attainedFockNPO V g₀ P)` attains exact maximum real right eigenvalue
`fockMaxEigenvalue V P = |V|^{P / (2(P + 1))}`. -/
theorem attainedFockNPO_hasMaxRightEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (hk2 : 2 ≤ Fintype.card V) (g₀ : V) (P : ℕ) :
    HasMaxRightEigenvalue (objectiveOp (attainedFockNPO V g₀ P)) (fockMaxEigenvalue V P) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let op := attainedFockNPO V g₀ P
  let k : ℝ := (Fintype.card V : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  let Λ : ℝ := fockMaxEigenvalue V P
  have hΛ_pos : 0 < Λ := fockMaxEigenvalue_pos P
  let ψ : L2Seq (List V × List V) := ⟨attainedEigFun V g₀ P, memℓp_attainedEigFun hk2 g₀ P⟩
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have h1 : ψ ([], []) = (0 : L2Seq (List V × List V)) ([], []) :=
      congrArg (fun f => f ([], [])) h0
    have hval : ψ ([], []) = 1 := by
      change attainedEigFun V g₀ P ([], []) = 1
      simp [attainedEigFun]
    rw [hval] at h1
    exact one_ne_zero h1
  have hDψ : op.D ψ = ψ := by
    apply lp.ext; funext ⟨w₁, w₂⟩
    change (if w₁ = w₂ then attainedEigFun V g₀ P (w₁, w₂) else 0) =
      attainedEigFun V g₀ P (w₁, w₂)
    by_cases hw : w₁ = w₂ <;> simp [attainedEigFun, hw]
  have hdiag_apply : ∀ (ϕ : L2Seq (List V × List V)), op.D ϕ = ϕ → ∀ w : List V,
      (objectiveOp op ϕ) (w, w) =
        ∑ g ∈ allowedSymbols g₀ P w.length, ϕ (g :: w, g :: w) := by
    intro ϕ hDϕ w
    unfold objectiveOp
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hDϕ]
    change (if w = w then (((∑ g : V, op.U g g) ϕ)) (w, w) else 0) = _
    simp only [↓reduceIte, sum_apply, lp.coeFn_sum, Finset.sum_apply]
    have hterm : ∀ g : V, (op.U g g ϕ) (w, w) =
        if allowStep g₀ P g w.length then ϕ (g :: w, g :: w) else 0 := by
      intro g
      rw [attainedFockNPO_U_apply]
      by_cases hg : allowStep g₀ P g w.length <;> simp [hg]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    rfl
  have hMψ : objectiveOp op ψ = (Λ : ℂ) • ψ := by
    apply lp.ext; funext ⟨w₁, w₂⟩
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hw : w₁ = w₂
    · subst hw
      rw [hdiag_apply ψ hDψ w₁]
      by_cases htr : inTree g₀ P w₁
      · have hconst : ∀ g ∈ allowedSymbols g₀ P w₁.length,
            ψ (g :: w₁, g :: w₁) =
              (((Λ ^ (w₁.length + 1) / (k ^ (expCount P (w₁.length + 1)))) : ℝ) : ℂ) := by
          intro g hg
          have hstep : allowStep g₀ P g w₁.length := (Finset.mem_filter.mp hg).2
          have htr' : inTree g₀ P (g :: w₁) := (inTree_cons g₀ P g w₁).mpr ⟨hstep, htr⟩
          change attainedEigFun V g₀ P (g :: w₁, g :: w₁) = _
          simp [attainedEigFun, htr', k, Λ]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hψw : ψ (w₁, w₁) = (((Λ ^ w₁.length / (k ^ (expCount P w₁.length))) : ℝ) : ℂ) := by
          change attainedEigFun V g₀ P (w₁, w₁) = _
          simp [attainedEigFun, htr, k, Λ]
        rw [hψw]
        have hcard_ident : ((allowedSymbols g₀ P w₁.length).card : ℝ) * k ^ (expCount P w₁.length) =
            k ^ (expCount P (w₁.length + 1)) := by
          dsimp only [k]
          exact_mod_cast card_allowedSymbols_mul_pow g₀ P w₁.length
        have hk_pow_ne : k ^ (expCount P w₁.length) ≠ 0 := pow_ne_zero _ hk_pos.ne'
        have hk_pow_ne1 : k ^ (expCount P (w₁.length + 1)) ≠ 0 := pow_ne_zero _ hk_pos.ne'
        have hreal : ((allowedSymbols g₀ P w₁.length).card : ℝ) *
            (Λ ^ (w₁.length + 1) / (k ^ (expCount P (w₁.length + 1)))) =
            Λ * (Λ ^ w₁.length / (k ^ (expCount P w₁.length))) := by
          rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hk_pow_ne1 hk_pow_ne, pow_succ']
          calc
            ((allowedSymbols g₀ P w₁.length).card : ℝ) * (Λ * Λ ^ w₁.length) *
                k ^ expCount P w₁.length
                = (Λ * Λ ^ w₁.length) *
                    (((allowedSymbols g₀ P w₁.length).card : ℝ) * k ^ expCount P w₁.length) := by
                    ring
            _ = Λ * Λ ^ w₁.length * k ^ expCount P (w₁.length + 1) := by rw [hcard_ident]
        exact_mod_cast hreal
      · have hzero : ∀ g ∈ allowedSymbols g₀ P w₁.length, ψ (g :: w₁, g :: w₁) = 0 := by
          intro g _
          have hntr : ¬ inTree g₀ P (g :: w₁) := fun h => htr ((inTree_cons g₀ P g w₁).mp h).2
          change attainedEigFun V g₀ P (g :: w₁, g :: w₁) = 0
          simp [attainedEigFun, hntr]
        rw [Finset.sum_eq_zero hzero]
        have hψ0 : ψ (w₁, w₁) = 0 := by
          change attainedEigFun V g₀ P (w₁, w₁) = 0
          simp [attainedEigFun, htr]
        rw [hψ0, mul_zero]
    · unfold objectiveOp
      rw [mul_apply_eq_comp, mul_apply_eq_comp]
      change (if w₁ = w₂ then (((∑ g : V, op.U g g) (op.D ψ))) (w₁, w₂) else 0) =
        (Λ : ℂ) * attainedEigFun V g₀ P (w₁, w₂)
      simp [attainedEigFun, hw]
  refine ⟨Or.inr ⟨hΛ_pos, ψ, hψ_ne, hMψ⟩, ?_⟩
  rintro mu (rfl | ⟨hmupos, ϕ, hϕ_ne, hMϕ⟩)
  · exact hΛ_pos.le
  · have hmuC : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmupos.ne'
    have hD_idem : op.D * op.D = op.D := maskCLM_idem _
    have hDϕ : op.D ϕ = ϕ := by
      have h1 : op.D ((mu : ℂ) • ϕ) = (mu : ℂ) • ϕ := by
        rw [← hMϕ]
        unfold objectiveOp
        change (op.D * (op.D * (∑ g : V, op.U g g) * op.D)) ϕ = (objectiveOp op) ϕ
        unfold objectiveOp
        rw [← mul_assoc, ← mul_assoc, hD_idem]
      rw [map_smul] at h1
      exact smul_right_injective _ hmuC h1
    have hex_diag : ∃ w₀ : List V, ϕ (w₀, w₀) ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hϕ_ne
      apply lp.ext; funext ⟨w₁, w₂⟩
      by_cases hw : w₁ = w₂
      · subst hw; exact hno w₁
      · have h1 : (op.D ϕ) (w₁, w₂) = ϕ (w₁, w₂) := congrArg (fun f => f (w₁, w₂)) hDϕ
        simpa [op, attainedFockNPO, maskCLM_apply, hw] using h1.symm
    rcases hex_diag with ⟨w₀, hw₀⟩
    let E : ℕ → ℝ := fun n => ∑ w ∈ wordsOfLength V n, ‖ϕ (w, w)‖ ^ 2
    let F : ℕ → ℝ := fun n => k ^ (expCount P n) * E n
    have hE_le_norm : ∀ n : ℕ, E n ≤ ‖ϕ‖ ^ 2 := by
      intro n
      let ι : List V ↪ List V × List V := ⟨fun w => (w, w), fun _ _ h => (Prod.mk.inj h).1⟩
      have h1 := lp.sum_rpow_le_norm_rpow two_toReal_pos ϕ ((wordsOfLength V n).map ι)
      rw [Finset.sum_map, two_toReal, Real.rpow_two] at h1
      have hterm : ∀ w ∈ wordsOfLength V n, ‖ϕ (ι w)‖ ^ (2 : ℝ) = ‖ϕ (w, w)‖ ^ 2 := by
        intro w _
        rw [Real.rpow_two]; rfl
      rw [Finset.sum_congr rfl hterm] at h1
      exact h1
    have hEn₀_pos : 0 < E w₀.length := by
      have hw₀_mem : w₀ ∈ wordsOfLength V w₀.length := mem_wordsOfLength_iff.mpr rfl
      have hpos_term : 0 < ‖ϕ (w₀, w₀)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₀)
      exact lt_of_lt_of_le hpos_term
        (Finset.single_le_sum (fun w _ => sq_nonneg ‖ϕ (w, w)‖) hw₀_mem)
    have hFn₀_pos : 0 < F w₀.length := mul_pos (pow_pos hk_pos _) hEn₀_pos
    have hstep_E : ∀ n : ℕ, mu ^ 2 * E n ≤ ((allowedSymbols g₀ P n).card : ℝ) * E (n + 1) := by
      intro n
      have hw_bound : ∀ w ∈ wordsOfLength V n,
          mu ^ 2 * ‖ϕ (w, w)‖ ^ 2 ≤
            ((allowedSymbols g₀ P n).card : ℝ) *
              ∑ g ∈ allowedSymbols g₀ P n, ‖ϕ (g :: w, g :: w)‖ ^ 2 := by
        intro w hw
        have hlen : w.length = n := mem_wordsOfLength_iff.mp hw
        have heig : (objectiveOp op ϕ) (w, w) = (mu : ℂ) * ϕ (w, w) := by
          have h1 : (objectiveOp op ϕ) (w, w) = (((mu : ℂ) • ϕ) : L2Seq (List V × List V)) (w, w) :=
            congrArg (fun f => f (w, w)) hMϕ
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
          exact h1
        rw [hdiag_apply ϕ hDϕ w, hlen] at heig
        have hnorm1 : mu * ‖ϕ (w, w)‖ ≤ ∑ g ∈ allowedSymbols g₀ P n, ‖ϕ (g :: w, g :: w)‖ := by
          calc
            mu * ‖ϕ (w, w)‖ = ‖(mu : ℂ) * ϕ (w, w)‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmupos.le]
            _ = ‖∑ g ∈ allowedSymbols g₀ P n, ϕ (g :: w, g :: w)‖ := by rw [← heig]
            _ ≤ ∑ g ∈ allowedSymbols g₀ P n, ‖ϕ (g :: w, g :: w)‖ := norm_sum_le _ _
        calc
          mu ^ 2 * ‖ϕ (w, w)‖ ^ 2 = (mu * ‖ϕ (w, w)‖) ^ 2 := by ring
          _ ≤ (∑ g ∈ allowedSymbols g₀ P n, ‖ϕ (g :: w, g :: w)‖) ^ 2 :=
                sq_le_sq₀ (by positivity)
                  (Finset.sum_nonneg fun _ _ => norm_nonneg _) |>.mpr hnorm1
          _ ≤ ((allowedSymbols g₀ P n).card : ℝ) *
                ∑ g ∈ allowedSymbols g₀ P n, ‖ϕ (g :: w, g :: w)‖ ^ 2 :=
                sq_sum_le_card_mul_sum_sq _ _
      calc
        mu ^ 2 * E n = ∑ w ∈ wordsOfLength V n, mu ^ 2 * ‖ϕ (w, w)‖ ^ 2 := by
          dsimp only [E]; rw [Finset.mul_sum]
        _ ≤ ∑ w ∈ wordsOfLength V n,
              ((allowedSymbols g₀ P n).card : ℝ) *
                ∑ g ∈ allowedSymbols g₀ P n, ‖ϕ (g :: w, g :: w)‖ ^ 2 :=
              Finset.sum_le_sum hw_bound
        _ = ((allowedSymbols g₀ P n).card : ℝ) *
              ∑ w ∈ wordsOfLength V n, ∑ g ∈ allowedSymbols g₀ P n, ‖ϕ (g :: w, g :: w)‖ ^ 2 := by
              rw [← Finset.mul_sum]
        _ ≤ ((allowedSymbols g₀ P n).card : ℝ) *
              ∑ w ∈ wordsOfLength V n, ∑ g ∈ Finset.univ, ‖ϕ (g :: w, g :: w)‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => sq_nonneg _
        _ = ((allowedSymbols g₀ P n).card : ℝ) * E (n + 1) := by
              congr 1
              dsimp only [E, wordsOfLength]
              rw [Finset.sum_map, Finset.sum_product_right]
              rfl
    have hstep_F : ∀ n : ℕ, mu ^ 2 * F n ≤ F (n + 1) := by
      intro n
      have hcard_ident : ((allowedSymbols g₀ P n).card : ℝ) * k ^ (expCount P n) =
          k ^ (expCount P (n + 1)) := by
        dsimp only [k]
        exact_mod_cast card_allowedSymbols_mul_pow g₀ P n
      calc
        mu ^ 2 * F n = k ^ (expCount P n) * (mu ^ 2 * E n) := by dsimp only [F]; ring
        _ ≤ k ^ (expCount P n) * (((allowedSymbols g₀ P n).card : ℝ) * E (n + 1)) :=
              mul_le_mul_of_nonneg_left (hstep_E n) (by positivity)
        _ = (((allowedSymbols g₀ P n).card : ℝ) * k ^ (expCount P n)) * E (n + 1) := by ring
        _ = F (n + 1) := by rw [hcard_ident]
    have hiter_F : ∀ d : ℕ, (mu ^ 2) ^ d * F w₀.length ≤ F (w₀.length + d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
          calc
            (mu ^ 2) ^ (d + 1) * F w₀.length
                = mu ^ 2 * ((mu ^ 2) ^ d * F w₀.length) := by rw [pow_succ']; ring
            _ ≤ mu ^ 2 * F (w₀.length + d) :=
                  mul_le_mul_of_nonneg_left ih (by positivity)
            _ ≤ F (w₀.length + d + 1) := hstep_F (w₀.length + d)
    by_contra hgt
    have hlt : Λ < mu := lt_of_not_ge hgt
    have hpow_lt : k ^ P < mu ^ (2 * (P + 1)) := by
      rw [← fockMaxEigenvalue_pow_two_mul_succ V P]
      exact pow_lt_pow_left₀ hlt hΛ_pos.le (by omega)
    let ρ : ℝ := mu ^ (2 * (P + 1)) / k ^ P
    have hρ_gt1 : 1 < ρ := (one_lt_div (pow_pos hk_pos P)).mpr hpow_lt
    let δ : ℝ := ρ - 1
    have hδ_pos : 0 < δ := sub_pos.mpr hρ_gt1
    let C₀ : ℝ := (mu ^ 2) ^ w₀.length * ‖ϕ‖ ^ 2
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((2 * k) / δ)
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt (C₀ / F w₀.length)
    let m : ℕ := max (w₀.length + 1) (max m₁ m₂)
    have hm_ge_n0 : w₀.length ≤ (P + 1) * m ^ 2 := by
      have hm1 : w₀.length + 1 ≤ m := le_max_left _ _
      have hm_pos : 1 ≤ m := by omega
      calc
        w₀.length ≤ m := by omega
        _ = 1 * (m * 1) := by ring
        _ ≤ (P + 1) * (m * m) := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le P))
              (Nat.mul_le_mul_left m hm_pos)
        _ = (P + 1) * m ^ 2 := by ring
    let n := (P + 1) * m ^ 2
    have hbound_n : (mu ^ 2) ^ n * F w₀.length ≤ C₀ * k ^ (expCount P n) := by
      have hsplit : w₀.length + (n - w₀.length) = n := Nat.add_sub_cancel' hm_ge_n0
      have h1 := hiter_F (n - w₀.length)
      rw [hsplit] at h1
      have h2 : F n ≤ k ^ (expCount P n) * ‖ϕ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hE_le_norm n) (by positivity)
      have h3 : (mu ^ 2) ^ w₀.length * ((mu ^ 2) ^ (n - w₀.length) * F w₀.length) ≤
          (mu ^ 2) ^ w₀.length * (k ^ (expCount P n) * ‖ϕ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      have hpow_split : (mu ^ 2) ^ w₀.length * (mu ^ 2) ^ (n - w₀.length) = (mu ^ 2) ^ n := by
        rw [← pow_add, hsplit]
      calc
        (mu ^ 2) ^ n * F w₀.length
            = (mu ^ 2) ^ w₀.length * ((mu ^ 2) ^ (n - w₀.length) * F w₀.length) := by
                rw [← hpow_split]; ring
        _ ≤ (mu ^ 2) ^ w₀.length * (k ^ (expCount P n) * ‖ϕ‖ ^ 2) := h3
        _ = C₀ * k ^ (expCount P n) := by dsimp only [C₀]; ring
    have hρ_m : 2 * k ≤ ρ ^ m := by
      have hm_ge1 : m₁ ≤ m := le_trans (le_max_left m₁ m₂) (le_max_right _ _)
      have hm_δ : 2 * k < (m : ℝ) * δ := by
        have h1 : 2 * k < (m₁ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hm₁
        have h2 : (m₁ : ℝ) * δ ≤ (m : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_ge1) hδ_pos.le
        linarith
      have hbern := one_add_mul_le_pow hδ_pos.le m
      have hρ_eq : 1 + δ = ρ := by simp [δ]
      rw [hρ_eq] at hbern
      linarith
    have hρ_msq : (2 : ℝ) ^ m * k ^ m ≤ ρ ^ (m ^ 2) := by
      calc
        (2 : ℝ) ^ m * k ^ m = (2 * k) ^ m := (mul_pow 2 k m).symm
        _ ≤ (ρ ^ m) ^ m := pow_le_pow_left₀ (by positivity) hρ_m m
        _ = ρ ^ (m ^ 2) := by rw [← pow_mul, sq]
    have hmu_n : (mu ^ 2) ^ n = ρ ^ (m ^ 2) * (k ^ P) ^ (m ^ 2) := by
      have h1 : (mu ^ 2) ^ n = (mu ^ (2 * (P + 1))) ^ (m ^ 2) := by
        dsimp only [n]
        rw [← pow_mul, ← pow_mul]
        congr 1; ring
      have h2 : ρ * k ^ P = mu ^ (2 * (P + 1)) := div_mul_cancel₀ _ (pow_ne_zero P hk_pos.ne')
      rw [h1, ← h2, mul_pow]
    have hexp_n : k ^ (expCount P n) = (k ^ P) ^ (m ^ 2) * k ^ m := by
      dsimp only [n]
      rw [expCount_mul_sq, pow_add, pow_mul]
    rw [hmu_n, hexp_n] at hbound_n
    have hcancel_pos : (0 : ℝ) < (k ^ P) ^ (m ^ 2) * k ^ m := by positivity
    have h2m_F : (2 : ℝ) ^ m * F w₀.length ≤ C₀ := by
      have hlow : ((2 : ℝ) ^ m * F w₀.length) * ((k ^ P) ^ (m ^ 2) * k ^ m) ≤
          C₀ * ((k ^ P) ^ (m ^ 2) * k ^ m) := by
        calc
          ((2 : ℝ) ^ m * F w₀.length) * ((k ^ P) ^ (m ^ 2) * k ^ m)
              = ((2 : ℝ) ^ m * k ^ m) * ((k ^ P) ^ (m ^ 2) * F w₀.length) := by ring
          _ ≤ ρ ^ (m ^ 2) * ((k ^ P) ^ (m ^ 2) * F w₀.length) :=
                mul_le_mul_of_nonneg_right hρ_msq (by positivity)
          _ = ρ ^ (m ^ 2) * (k ^ P) ^ (m ^ 2) * F w₀.length := by ring
          _ ≤ C₀ * ((k ^ P) ^ (m ^ 2) * k ^ m) := hbound_n
      exact le_of_mul_le_mul_right hlow hcancel_pos
    have h2m_gt : C₀ < (2 : ℝ) ^ m * F w₀.length := by
      have hm_ge2 : m₂ ≤ m := le_trans (le_max_right m₁ m₂) (le_max_right _ _)
      have hm2_gt : C₀ < (m₂ : ℝ) * F w₀.length := (div_lt_iff₀ hFn₀_pos).mp hm₂
      have hm_gt : C₀ < (m : ℝ) * F w₀.length :=
        lt_of_lt_of_le hm2_gt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_ge2) hFn₀_pos.le)
      have hbern2 : 1 + (m : ℝ) * 1 ≤ (1 + (1 : ℝ)) ^ m := one_add_mul_le_pow zero_le_one m
      have h2m_ge : (m : ℝ) ≤ (2 : ℝ) ^ m := by norm_num at hbern2; linarith
      exact lt_of_lt_of_le hm_gt (mul_le_mul_of_nonneg_right h2m_ge hFn₀_pos.le)
    linarith

/-- Appendix-C Hermitianized corollary of `attainedFockNPO_hasMaxRightEigenvalue`. -/
theorem attainedFockNPO_hasMaxHermitianSqEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (hk2 : 2 ≤ Fintype.card V) (g₀ : V) (P : ℕ) :
    HasMaxHermitianSqEigenvalue (objectiveOp (attainedFockNPO V g₀ P)) (fockMaxEigenvalue V P) :=
  hasMaxRightEigenvalue_iff_hasMaxHermitianSqEigenvalue.mp
    (attainedFockNPO_hasMaxRightEigenvalue hk2 g₀ P)

/-- Reindex a `MeiburgNPOOperatorData V' H` along an equivalence `e : V ≃ V'` (used to witness
Hilbert spaces in `Type` for arbitrary universe `V : Type*`). -/
def reindexNPO {V V' : Type*} (e : V ≃ V')
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V' H) : MeiburgNPOOperatorData V H where
  U_L g := op.U_L (e g)
  U_R h := op.U_R (e h)
  U g h := op.U (e g) (e h)
  S := op.S
  D := op.D
  F := op.F

theorem objectiveOp_reindexNPO {V V' : Type*} [Fintype V] [Fintype V'] (e : V ≃ V')
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (op : MeiburgNPOOperatorData V' H) :
    objectiveOp (reindexNPO e op) = objectiveOp op := by
  unfold objectiveOp reindexNPO
  dsimp only
  congr 2
  exact Equiv.sum_comp e (fun x => op.U x x)

private lemma sqrt_le_of_forall_fockMaxEigenvalue_le {k : ℕ} (hk2 : 2 ≤ k) {val : ℝ}
    (hall : ∀ P : ℕ, fockMaxEigenvalue (Fin k) P ≤ val) :
    Real.sqrt (k : ℝ) ≤ val := by
  by_contra hlt
  have hlt' : val < Real.sqrt (k : ℝ) := lt_of_not_ge hlt
  have h1_lt : (1 : ℝ) < Real.sqrt (k : ℝ) := by
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (k : ℝ) := Real.sqrt_lt_sqrt zero_le_one hk1
  let M : ℝ := max 1 val
  have hM_ge1 : 1 ≤ M := le_max_left 1 val
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM_lt : M < Real.sqrt (k : ℝ) := max_lt h1_lt hlt'
  have hMsq_lt : M ^ 2 < (k : ℝ) := by
    have h1 := sq_lt_sq₀ hM_pos.le (Real.sqrt_nonneg _) |>.mpr hM_lt
    rwa [Real.sq_sqrt (Nat.cast_nonneg k)] at h1
  have hMsq_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  have hpow_le : ∀ P : ℕ, ((k : ℝ) / M ^ 2) ^ P ≤ M ^ 2 := by
    intro P
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have hΛ_le : fockMaxEigenvalue (Fin k) P ≤ M := le_trans (hall P) (le_max_right 1 val)
    have hΛ_pos : 0 ≤ fockMaxEigenvalue (Fin k) P := (fockMaxEigenvalue_pos P).le
    have h1 : (fockMaxEigenvalue (Fin k) P) ^ (2 * (P + 1)) ≤ M ^ (2 * (P + 1)) :=
      pow_le_pow_left₀ hΛ_pos hΛ_le _
    rw [fockMaxEigenvalue_pow_two_mul_succ, Fintype.card_fin] at h1
    have hR : M ^ (2 * (P + 1)) = M ^ 2 * (M ^ 2) ^ P := by
      rw [pow_mul, pow_succ']
    rw [hR] at h1
    rw [div_pow, div_le_iff₀ (pow_pos hMsq_pos P)]
    exact h1
  have hdiv_le1 : (k : ℝ) / M ^ 2 ≤ 1 := le_one_of_pow_le hpow_le
  have hk_le : (k : ℝ) ≤ M ^ 2 := by
    have := (div_le_iff₀ hMsq_pos).mp hdiv_le1
    linarith
  linarith

/-- **Universal Fock-Space Lower Bound on Forward-Closed Commuting-Operator Value**:
For every nonempty finite graph `G : SimpleGraph V`,
`√|V| ≤ meiburgForwardCommutingValue G`. -/
theorem sqrt_card_le_meiburgForwardCommutingValue {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    Real.sqrt (Fintype.card V) ≤ meiburgForwardCommutingValue G := by
  classical
  let k : ℕ := Fintype.card V
  have hk1 : 1 ≤ k := Fintype.card_pos
  rcases eq_or_lt_of_le hk1 with h1 | hk_gt1
  · have hcard1 : (Fintype.card V : ℝ) = 1 := by
      have : Fintype.card V = 1 := h1.symm
      exact_mod_cast this
    rw [hcard1, Real.sqrt_one]
    exact le_csSup (bddAbove_forwardCommutingScoreSet G)
      (forwardFiniteTensorScoreSet_subset_commuting G (one_mem_finiteTensorScoreSets G).1)
  · have hk2 : 2 ≤ k := hk_gt1
    let e : V ≃ Fin k := Fintype.equivFin V
    let g₀ : Fin k := ⟨0, by omega⟩
    have hcard_fin : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk2
    refine sqrt_le_of_forall_fockMaxEigenvalue_le hk2 fun P => ?_
    have hval' := (attainedFockNPO_valid (V := Fin k) g₀ P (⊤ : SimpleGraph (Fin k))).1
    let opV : MeiburgNPOOperatorData V (L2Seq (List (Fin k) × List (Fin k))) :=
      reindexNPO e (attainedFockNPO (Fin k) g₀ P)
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
    have hscore : HasMaxHermitianSqEigenvalue (objectiveOp opV) (fockMaxEigenvalue (Fin k) P) := by
      rw [objectiveOp_reindexNPO e (attainedFockNPO (Fin k) g₀ P)]
      exact attainedFockNPO_hasMaxHermitianSqEigenvalue hcard_fin g₀ P
    have hmem : fockMaxEigenvalue (Fin k) P ∈ forwardCommutingScoreSet G :=
      Or.inr ⟨L2Seq (List (Fin k) × List (Fin k)), inferInstance, inferInstance, inferInstance,
        opV, hvalidV, hscore⟩
    exact le_csSup (bddAbove_forwardCommutingScoreSet G) hmem

/-- **Universal Fock-Space Lower Bound on Backwards-Closed Commuting-Operator Value**:
For every nonempty finite graph `G : SimpleGraph V`,
`√|V| ≤ meiburgBackwardCommutingValue G`. -/
theorem sqrt_card_le_meiburgBackwardCommutingValue {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    Real.sqrt (Fintype.card V) ≤ meiburgBackwardCommutingValue G := by
  classical
  let k : ℕ := Fintype.card V
  have hk1 : 1 ≤ k := Fintype.card_pos
  rcases eq_or_lt_of_le hk1 with h1 | hk_gt1
  · have hcard1 : (Fintype.card V : ℝ) = 1 := by
      have : Fintype.card V = 1 := h1.symm
      exact_mod_cast this
    rw [hcard1, Real.sqrt_one]
    exact le_csSup (bddAbove_backwardCommutingScoreSet G)
      (backwardFiniteTensorScoreSet_subset_commuting G (one_mem_finiteTensorScoreSets G).2)
  · have hk2 : 2 ≤ k := hk_gt1
    let e : V ≃ Fin k := Fintype.equivFin V
    let g₀ : Fin k := ⟨0, by omega⟩
    have hcard_fin : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk2
    refine sqrt_le_of_forall_fockMaxEigenvalue_le hk2 fun P => ?_
    have hval' := (attainedFockNPO_valid (V := Fin k) g₀ P (⊤ : SimpleGraph (Fin k))).2
    let opV : MeiburgNPOOperatorData V (L2Seq (List (Fin k) × List (Fin k))) :=
      reindexNPO e (attainedFockNPO (Fin k) g₀ P)
    have hvalidV : IsMeiburgBackwardNPO G opV :=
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
    have hscore : HasMaxHermitianSqEigenvalue (objectiveOp opV) (fockMaxEigenvalue (Fin k) P) := by
      rw [objectiveOp_reindexNPO e (attainedFockNPO (Fin k) g₀ P)]
      exact attainedFockNPO_hasMaxHermitianSqEigenvalue hcard_fin g₀ P
    have hmem : fockMaxEigenvalue (Fin k) P ∈ backwardCommutingScoreSet G :=
      Or.inr ⟨L2Seq (List (Fin k) × List (Fin k)), inferInstance, inferInstance, inferInstance,
        opV, hvalidV, hscore⟩
    exact le_csSup (bddAbove_backwardCommutingScoreSet G) hmem

end

end TruthMines.ShannonCapacityComputability
