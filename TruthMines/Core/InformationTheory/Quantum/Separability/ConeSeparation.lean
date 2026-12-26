module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.MetricSpace.ProperSpace
public import TruthMines.Core.InformationTheory.Quantum.Separability.Duality

/-!
# Closedness of Schmidt-Number and Decomposable Cones and Biconjugate Duality

Establishes finite-dimensional closedness of both the Schmidt-number cones `InSchmidtCone k` and the
decomposable Choi cone `{P + partialTransposeA Q | P.PosSemidef ∧ Q.PosSemidef}`, together with an
elementary Frobenius closest-point separation theorem on proper finite-dimensional spaces, yielding
the complete two-way Horodecki–Terhal–Størmer–Eom–Kye equivalences:

* `inSchmidtCone_iff_forall_isKPositive_trace_nonneg`: for any `k : ℕ` and Hermitian `ρ`,
  `InSchmidtCone k ρ ↔ ∀ Φ, IsKPositive k Φ → 0 ≤ (choiMatrix Φ * ρ).trace`.
* `isDecomposableMap_iff_forall_isPPT_trace_nonneg`: for `(choiMatrix Φ).IsHermitian` (and hence
  for every `k`-positive map with `1 ≤ k`),
  `IsDecomposableMap Φ ↔ ∀ ρ, IsPPT ρ → 0 ≤ (choiMatrix Φ * ρ).trace`.
* `forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone`: for `1 ≤ k`,
  `(∀ Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ), IsKPositive k Φ → IsDecomposableMap Φ) ↔
   (∀ ρ : M_{m×n}(ℂ), IsPPT ρ → InSchmidtCone k ρ)`.
* `forall_isPositiveMap_isDecomposableMap_iff_forall_isPPT_isSeparable`: specialization at `k = 1`
  bridged directly to `ChoiKraus.IsPositiveMap` and `IsSeparable`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ComplexOrder Matrix BigOperators Kronecker

namespace TruthMines.Core.InformationTheory.Quantum

/-! ### Flattened proper normed space representation and Frobenius geometry -/

/-- Flattens `Matrix α α ℂ` into `α × α → ℂ`, which carries Mathlib's standard sup-norm and
`ProperSpace` instances without global `Matrix` norm scope conflicts. -/
private def toFlat {α : Type*} (M : Matrix α α ℂ) : α × α → ℂ :=
  fun p => M p.1 p.2

/-- Inverse of `toFlat`. -/
private def ofFlat {α : Type*} (f : α × α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => f (i, j)

@[simp]
private theorem ofFlat_toFlat {α : Type*} (M : Matrix α α ℂ) : ofFlat (toFlat M) = M := rfl

@[simp]
private theorem toFlat_ofFlat {α : Type*} (f : α × α → ℂ) : toFlat (ofFlat f) = f := by
  ext ⟨i, j⟩; rfl

private theorem toFlat_injective {α : Type*} : Function.Injective (toFlat (α := α)) := fun M N h => by
  rw [← ofFlat_toFlat M, ← ofFlat_toFlat N, h]

@[simp]
private theorem toFlat_add {α : Type*} (A B : Matrix α α ℂ) :
    toFlat (A + B) = toFlat A + toFlat B := rfl

@[simp]
private theorem toFlat_smul {α : Type*} (c : ℂ) (A : Matrix α α ℂ) :
    toFlat (c • A) = c • toFlat A := rfl

/-- Real Frobenius norm squared `∑ p, ‖f p‖²` on `α × α → ℂ`. -/
private def frobSq {α : Type*} [Fintype α] (f : α × α → ℂ) : ℝ :=
  ∑ p : α × α, Complex.normSq (f p)

/-- Real Frobenius inner product `∑ p, Re(f p * conj(g p))` on `α × α → ℂ`. -/
private def frobInner {α : Type*} [Fintype α] (f g : α × α → ℂ) : ℝ :=
  ∑ p : α × α, (f p * star (g p)).re

private theorem frobSq_nonneg {α : Type*} [Fintype α] (f : α × α → ℂ) : 0 ≤ frobSq f :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem frobSq_eq_zero_iff {α : Type*} [Fintype α] (f : α × α → ℂ) :
    frobSq f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext p
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg (f q)).mp h p
      (Finset.mem_univ p)
    exact Complex.normSq_eq_zero.mp hp
  · rintro rfl
    simp [frobSq]

private theorem continuous_frobSq {α : Type*} [Fintype α] :
    Continuous (frobSq (α := α)) := by
  unfold frobSq
  exact continuous_finsetSum _ fun p _ => Complex.continuous_normSq.comp (continuous_apply p)

private theorem norm_le_sqrt_frobSq {α : Type*} [Fintype α] (f : α × α → ℂ) :
    ‖f‖ ≤ Real.sqrt (frobSq f) := by
  refine pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _) |>.mpr fun p => ?_
  have h1 : ‖f p‖ ^ 2 ≤ frobSq f := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Finset.single_le_sum (fun q _ => Complex.normSq_nonneg (f q)) (Finset.mem_univ p)
  calc
    ‖f p‖ = Real.sqrt (‖f p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (f p))).symm
    _ ≤ Real.sqrt (frobSq f) := Real.sqrt_le_sqrt h1

private theorem frobSq_add_real_smul {α : Type*} [Fintype α]
    (u z : α × α → ℂ) (t : ℝ) :
    frobSq (u + (t : ℂ) • z) = frobSq u + 2 * t * frobInner u z + t ^ 2 * frobSq z := by
  simp only [frobSq, frobInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem trace_mul_re_eq_frobInner_of_isHermitian {α : Type*} [Fintype α]
    {A B : Matrix α α ℂ} (hB : B.IsHermitian) :
    (A * B).trace.re = frobInner (toFlat A) (toFlat B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, frobInner, toFlat]
  rw [Complex.re_sum]
  have h1 : (∑ i : α, (∑ j : α, A i j * B j i).re) =
      ∑ p : α × α, (A p.1 p.2 * B p.2 p.1).re := by
    calc
      (∑ i : α, (∑ j : α, A i j * B j i).re)
          = ∑ i : α, ∑ j : α, (A i j * B j i).re :=
            Finset.sum_congr rfl fun i _ => Complex.re_sum _ _
      _ = ∑ p : α × α, (A p.1 p.2 * B p.2 p.1).re :=
            (Fintype.sum_prod_type fun p : α × α => (A p.1 p.2 * B p.2 p.1).re).symm
  rw [h1]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
  have hji : B j i = star (B i j) := by
    have := congr_fun (congr_fun hB.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hji]
theorem trace_mul_im_eq_zero_of_isHermitian {α : Type*} [Fintype α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    calc
      star (A * B).trace = (A * B)ᴴ.trace := (Matrix.trace_conjTranspose (A * B)).symm
      _ = (Bᴴ * Aᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (B * A).trace := by rw [hA.eq, hB.eq]
      _ = (A * B).trace := Matrix.trace_mul_comm B A
  have him : (star (A * B).trace).im = -(A * B).trace.im := Complex.conj_im _
  rw [hconj] at him
  linarith

theorem trace_mul_nonneg_iff_re_nonneg_of_isHermitian {α : Type*} [Fintype α]
    {A B : Matrix α α ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    0 ≤ (A * B).trace ↔ 0 ≤ (A * B).trace.re := by
  rw [Complex.nonneg_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, (trace_mul_im_eq_zero_of_isHermitian hA hB).symm⟩⟩

/-- In a metric space with `0`, a set `S` is closed as soon as `S ∩ Metric.closedBall 0 R` is
closed for every `R ≥ 0`. -/
theorem isClosed_of_isClosed_inter_closedBall {E : Type*} [SeminormedAddCommGroup E]
    {S : Set E} (h : ∀ R : ℝ, 0 ≤ R → IsClosed (S ∩ Metric.closedBall 0 R)) :
    IsClosed S := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  let R : ℝ := ‖x‖ + 1
  have hR0 : 0 ≤ R := by positivity
  have hx_ball : x ∈ Metric.ball (0 : E) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]; linarith
  have hx_cl : x ∈ closure (S ∩ Metric.closedBall 0 R) := by
    rw [mem_closure_iff] at hx ⊢
    intro U hU hxU
    obtain ⟨y, hyU, hyS⟩ := hx (U ∩ Metric.ball 0 R) (hU.inter Metric.isOpen_ball) ⟨hxU, hx_ball⟩
    exact ⟨y, hyU.1, hyS, Metric.ball_subset_closedBall hyU.2⟩
  rw [(h R hR0).closure_eq] at hx_cl
  exact hx_cl.1

/-! ### Finite-dimensional closed convex cone separation on Hermitian matrices -/

/-- **Frobenius Moreau Cone Separation**: if `C` is a closed convex cone of Hermitian matrices
containing `0`, and `X` is a Hermitian matrix with `X ∉ C`, there exists a Hermitian witness `W`
such that `0 ≤ (W * Z).trace.re` for all `Z ∈ C` while `(W * X).trace.re < 0`. -/
private theorem exists_hermitian_separating_of_not_mem_closed_cone {α : Type*} [Fintype α]
    {C : Set (Matrix α α ℂ)}
    (h0 : (0 : Matrix α α ℂ) ∈ C)
    (hadd : ∀ {A B}, A ∈ C → B ∈ C → A + B ∈ C)
    (hsmul : ∀ {t : ℝ} {A}, 0 ≤ t → A ∈ C → (t : ℂ) • A ∈ C)
    (hHerm : ∀ {A}, A ∈ C → A.IsHermitian)
    (hclosed : IsClosed (toFlat '' C))
    {X : Matrix α α ℂ} (hXHerm : X.IsHermitian) (hXnot : X ∉ C) :
    ∃ W : Matrix α α ℂ, W.IsHermitian ∧
      (∀ Z ∈ C, 0 ≤ (W * Z).trace.re) ∧ (W * X).trace.re < 0 := by
  let S : Set (α × α → ℂ) := toFlat '' C
  let rX : ℝ := Real.sqrt (frobSq (toFlat X))
  let R : ℝ := 2 * rX + 1
  have hRpos : 0 < R := by
    have : 0 ≤ rX := Real.sqrt_nonneg _
    dsimp [R]; linarith
  let B : Set (α × α → ℂ) := S ∩ Metric.closedBall 0 R
  have hBcomp : IsCompact B := (isCompact_closedBall (0 : α × α → ℂ) R).inter_left hclosed
  have h0B : (0 : α × α → ℂ) ∈ B :=
    ⟨⟨0, h0, rfl⟩, Metric.mem_closedBall_self (le_of_lt hRpos)⟩
  let obj : (α × α → ℂ) → ℝ := fun y => frobSq (y - toFlat X)
  have hobj_cont : Continuous obj :=
    continuous_frobSq.comp (continuous_id.sub continuous_const)
  obtain ⟨y₀, hy₀B, hy₀min⟩ := hBcomp.exists_isMinOn ⟨0, h0B⟩ hobj_cont.continuousOn
  obtain ⟨Y₀, hY₀C, rfl⟩ := hy₀B.1
  have hle0 : frobSq (toFlat Y₀ - toFlat X) ≤ frobSq (toFlat X) := by
    have h := hy₀min h0B
    dsimp [obj] at h
    have hneg : frobSq (0 - toFlat X) = frobSq (toFlat X) := by
      simp [frobSq]
    linarith
  have hY₀_norm : ‖toFlat Y₀‖ ≤ 2 * rX := by
    have h1 : ‖toFlat Y₀ - toFlat X‖ ≤ rX :=
      (norm_le_sqrt_frobSq _).trans (Real.sqrt_le_sqrt hle0)
    have h2 : ‖toFlat X‖ ≤ rX := norm_le_sqrt_frobSq _
    calc
      ‖toFlat Y₀‖ = ‖(toFlat Y₀ - toFlat X) + toFlat X‖ := by abel_nf
      _ ≤ ‖toFlat Y₀ - toFlat X‖ + ‖toFlat X‖ := norm_add_le _ _
      _ ≤ rX + rX := add_le_add h1 h2
      _ = 2 * rX := by ring
  let W : Matrix α α ℂ := Y₀ - X
  have hWHerm : W.IsHermitian := (hHerm hY₀C).sub hXHerm
  have hW_ne : toFlat W ≠ 0 := by
    intro hzero
    have hYX : Y₀ = X := sub_eq_zero.mp (toFlat_injective hzero)
    exact hXnot (hYX ▸ hY₀C)
  have hW_pos : 0 < frobSq (toFlat W) :=
    lt_of_le_of_ne (frobSq_nonneg _) fun h => hW_ne ((frobSq_eq_zero_iff _).mp h.symm)
  have hcone_nonneg : ∀ Z ∈ C, 0 ≤ frobInner (toFlat W) (toFlat Z) := by
    intro Z hZC
    by_contra hneg_ge
    have hneg : frobInner (toFlat W) (toFlat Z) < 0 := not_le.mp hneg_ge
    -- Choose small `t > 0` so both `Y₀ + t • Z ∈ B` and `2 * frobInner + t * frobSq < 0`.
    let t₁ : ℝ := 1 / (‖toFlat Z‖ + 1)
    let t₂ : ℝ := (-frobInner (toFlat W) (toFlat Z)) / (frobSq (toFlat Z) + 1)
    let t : ℝ := min t₁ t₂
    have ht₁_pos : 0 < t₁ := by
      dsimp [t₁]; exact div_pos one_pos (by positivity)
    have ht₂_pos : 0 < t₂ := by
      dsimp [t₂]
      have hden : 0 < frobSq (toFlat Z) + 1 := by
        have := frobSq_nonneg (toFlat Z); linarith
      exact div_pos (by linarith) hden
    have ht_pos : 0 < t := lt_min ht₁_pos ht₂_pos
    have htZ_norm : ‖(t : ℂ) • toFlat Z‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have ht_le : t ≤ t₁ := min_le_left _ _
      have hden : 0 < ‖toFlat Z‖ + 1 := by positivity
      calc
        t * ‖toFlat Z‖ ≤ t₁ * ‖toFlat Z‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        _ ≤ t₁ * (‖toFlat Z‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht₁_pos)
        _ = 1 := div_mul_cancel₀ 1 (ne_of_gt hden)
    have hYt_B : toFlat (Y₀ + (t : ℂ) • Z) ∈ B := by
      refine ⟨⟨Y₀ + (t : ℂ) • Z, hadd hY₀C (hsmul (le_of_lt ht_pos) hZC), rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, toFlat_add]
      calc
        ‖toFlat Y₀ + (t : ℂ) • toFlat Z‖ ≤ ‖toFlat Y₀‖ + ‖(t : ℂ) • toFlat Z‖ := norm_add_le _ _
        _ ≤ 2 * rX + 1 := add_le_add hY₀_norm htZ_norm
    have hmin_t : frobSq (toFlat W) ≤ frobSq (toFlat W + (t : ℂ) • toFlat Z) := by
      have h := hy₀min hYt_B
      change frobSq (toFlat Y₀ - toFlat X) ≤ frobSq (toFlat (Y₀ + (t : ℂ) • Z) - toFlat X) at h
      have harg : toFlat (Y₀ + (t : ℂ) • Z) - toFlat X = toFlat W + (t : ℂ) • toFlat Z := by
        ext p
        simp only [toFlat, W, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
        ring
      rwa [harg] at h
    rw [frobSq_add_real_smul] at hmin_t
    have hstep : 0 ≤ t * (2 * frobInner (toFlat W) (toFlat Z) + t * frobSq (toFlat Z)) := by
      linarith
    have hstep2 : 0 ≤ 2 * frobInner (toFlat W) (toFlat Z) + t * frobSq (toFlat Z) :=
      nonneg_of_mul_nonneg_right hstep ht_pos
    have ht_frob : t * frobSq (toFlat Z) ≤ -frobInner (toFlat W) (toFlat Z) := by
      have ht_le : t ≤ t₂ := min_le_right _ _
      have hden : 0 < frobSq (toFlat Z) + 1 := by
        have := frobSq_nonneg (toFlat Z); linarith
      calc
        t * frobSq (toFlat Z) ≤ t₂ * frobSq (toFlat Z) :=
          mul_le_mul_of_nonneg_right ht_le (frobSq_nonneg _)
        _ ≤ t₂ * (frobSq (toFlat Z) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht₂_pos)
        _ = -frobInner (toFlat W) (toFlat Z) := div_mul_cancel₀ _ (ne_of_gt hden)
    linarith
  have hY₀_orth : frobInner (toFlat W) (toFlat Y₀) ≤ 0 := by
    by_contra hpos_le
    have hpos : 0 < frobInner (toFlat W) (toFlat Y₀) := not_le.mp hpos_le
    let s : ℝ := min (1 / 2 : ℝ) (frobInner (toFlat W) (toFlat Y₀) / (frobSq (toFlat Y₀) + 1))
    have hs_pos : 0 < s := by
      refine lt_min (by norm_num) ?_
      have hden : 0 < frobSq (toFlat Y₀) + 1 := by
        have := frobSq_nonneg (toFlat Y₀); linarith
      exact div_pos hpos hden
    have hs_lt1 : s ≤ 1 / 2 := min_le_left _ _
    have h1ms_nn : 0 ≤ 1 - s := by linarith
    have hYs_B : toFlat (((1 - s : ℝ) : ℂ) • Y₀) ∈ B := by
      refine ⟨⟨((1 - s : ℝ) : ℂ) • Y₀, hsmul h1ms_nn hY₀C, rfl⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, toFlat_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg h1ms_nn]
      have hle1 : (1 - s) * ‖toFlat Y₀‖ ≤ 1 * ‖toFlat Y₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      dsimp [R]; linarith
    have hmin_s : frobSq (toFlat W) ≤ frobSq (toFlat W + ((-s : ℝ) : ℂ) • toFlat Y₀) := by
      have h := hy₀min hYs_B
      change frobSq (toFlat Y₀ - toFlat X) ≤
        frobSq (toFlat (((1 - s : ℝ) : ℂ) • Y₀) - toFlat X) at h
      have harg : toFlat (((1 - s : ℝ) : ℂ) • Y₀) - toFlat X =
          toFlat W + ((-s : ℝ) : ℂ) • toFlat Y₀ := by
        ext p
        simp only [toFlat, W, Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg]
        ring
      rwa [harg] at h
    rw [frobSq_add_real_smul] at hmin_s
    have hstep : 0 ≤ s * (-2 * frobInner (toFlat W) (toFlat Y₀) + s * frobSq (toFlat Y₀)) := by
      linarith
    have hstep2 : 0 ≤ -2 * frobInner (toFlat W) (toFlat Y₀) + s * frobSq (toFlat Y₀) :=
      nonneg_of_mul_nonneg_right hstep hs_pos
    have hs_frob : s * frobSq (toFlat Y₀) ≤ frobInner (toFlat W) (toFlat Y₀) := by
      have hs_le : s ≤ frobInner (toFlat W) (toFlat Y₀) / (frobSq (toFlat Y₀) + 1) :=
        min_le_right _ _
      have hden : 0 < frobSq (toFlat Y₀) + 1 := by
        have := frobSq_nonneg (toFlat Y₀); linarith
      calc
        s * frobSq (toFlat Y₀)
            ≤ (frobInner (toFlat W) (toFlat Y₀) / (frobSq (toFlat Y₀) + 1)) * frobSq (toFlat Y₀) :=
              mul_le_mul_of_nonneg_right hs_le (frobSq_nonneg _)
        _ ≤ (frobInner (toFlat W) (toFlat Y₀) / (frobSq (toFlat Y₀) + 1)) *
              (frobSq (toFlat Y₀) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (le_of_lt hpos) (le_of_lt hden))
        _ = frobInner (toFlat W) (toFlat Y₀) := div_mul_cancel₀ _ (ne_of_gt hden)
    linarith
  have hY₀_eq0 : frobInner (toFlat W) (toFlat Y₀) = 0 :=
    le_antisymm hY₀_orth (hcone_nonneg Y₀ hY₀C)
  refine ⟨W, hWHerm, ?_, ?_⟩
  · intro Z hZC
    rw [trace_mul_re_eq_frobInner_of_isHermitian (hHerm hZC)]
    exact hcone_nonneg Z hZC
  · rw [trace_mul_re_eq_frobInner_of_isHermitian hXHerm]
    have hsplit : frobInner (toFlat W) (toFlat X) =
        frobInner (toFlat W) (toFlat Y₀) - frobSq (toFlat W) := by
      simp only [frobInner, frobSq, toFlat, W, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hsplit, hY₀_eq0]
    linarith
/-! ### Closedness of the positive-semidefinite and decomposable Choi cones -/

private theorem isClosed_posSemidefFlat {α : Type*} [Fintype α] :
    IsClosed (toFlat '' {P : Matrix α α ℂ | P.PosSemidef}) := by
  have hEq : toFlat '' {P : Matrix α α ℂ | P.PosSemidef} =
      {f : α × α → ℂ |
        ∀ x : α → ℂ, 0 ≤ (star x ⬝ᵥ (ofFlat f).mulVec x).re ∧
          0 = (star x ⬝ᵥ (ofFlat f).mulVec x).im} := by
    ext f
    constructor
    · rintro ⟨P, hP, rfl⟩ x
      rw [ofFlat_toFlat]
      exact Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg x)
    · intro hf
      refine ⟨ofFlat f, posSemidef_of_dotProduct_mulVec_nonneg fun x => ?_, toFlat_ofFlat f⟩
      exact Complex.nonneg_iff.mpr (hf x)
  rw [hEq]
  have hrewrite :
      {f : α × α → ℂ |
        ∀ x : α → ℂ, 0 ≤ (star x ⬝ᵥ (ofFlat f).mulVec x).re ∧
          0 = (star x ⬝ᵥ (ofFlat f).mulVec x).im} =
      ⋂ x : α → ℂ,
        ({f : α × α → ℂ | 0 ≤ (star x ⬝ᵥ (ofFlat f).mulVec x).re} ∩
         {f : α × α → ℂ | 0 = (star x ⬝ᵥ (ofFlat f).mulVec x).im}) := by
    ext f; simp
  rw [hrewrite]
  refine isClosed_iInter fun x => ?_
  have hcont : Continuous (fun f : α × α → ℂ => star x ⬝ᵥ (ofFlat f).mulVec x) := by
    simp only [dotProduct, Matrix.mulVec, ofFlat, Matrix.of_apply]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_finsetSum _ fun j _ =>
        (continuous_apply (i, j)).mul continuous_const)
  exact (isClosed_Ici.preimage (Complex.continuous_re.comp hcont)).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp hcont))

private theorem norm_toFlat_le_trace_re_of_posSemidef {α : Type*} [Fintype α]
    {P : Matrix α α ℂ} (hP : P.PosSemidef) :
    ‖toFlat P‖ ≤ P.trace.re := by
  obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj P).mp hP
  have htr : (∑ a : Fin t, pureProj (ψ a)).trace.re =
      ∑ a : Fin t, ∑ r : α, Complex.normSq (ψ a r) := by
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pureProj_trace]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [htr]
  refine pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _) |>.mpr fun ⟨i, j⟩ => ?_
  change ‖(∑ a : Fin t, pureProj (ψ a)) i j‖ ≤ _
  rw [Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [pureProj_apply, norm_mul, norm_star]
  let Sa : ℝ := ∑ r : α, Complex.normSq (ψ a r)
  have hSa_nn : 0 ≤ Sa := Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
  have hi : ‖ψ a i‖ ≤ Real.sqrt Sa := by
    rw [← Real.sqrt_sq (norm_nonneg (ψ a i)), ← Complex.normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun r _ => Complex.normSq_nonneg _)
      (Finset.mem_univ i))
  have hj : ‖ψ a j‖ ≤ Real.sqrt Sa := by
    rw [← Real.sqrt_sq (norm_nonneg (ψ a j)), ← Complex.normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun r _ => Complex.normSq_nonneg _)
      (Finset.mem_univ j))
  calc
    ‖ψ a i‖ * ‖ψ a j‖ ≤ Real.sqrt Sa * Real.sqrt Sa :=
      mul_le_mul hi hj (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Sa := Real.mul_self_sqrt hSa_nn

/-- Closedness of the decomposable Choi cone `{P + partialTransposeA Q | P, Q ≥ 0}`. -/
private theorem isClosed_decomposableChoiFlat {m n : Type*} [Fintype m] [Fintype n] :
    IsClosed (toFlat '' {W : Matrix (m × n) (m × n) ℂ |
      ∃ P Q : Matrix (m × n) (m × n) ℂ,
        P.PosSemidef ∧ Q.PosSemidef ∧ W = P + partialTransposeA Q}) := by
  let E := (m × n) × (m × n) → ℂ
  let C := {W : Matrix (m × n) (m × n) ℂ |
      ∃ P Q : Matrix (m × n) (m × n) ℂ,
        P.PosSemidef ∧ Q.PosSemidef ∧ W = P + partialTransposeA Q}
  refine isClosed_of_isClosed_inter_closedBall fun R hR => ?_
  let T : ℝ := (Fintype.card (m × n) : ℝ) * R
  let K : Set E := (toFlat '' {P : Matrix (m × n) (m × n) ℂ | P.PosSemidef}) ∩
      Metric.closedBall (0 : E) T
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) T).inter_left isClosed_posSemidefFlat
  let addPT : E × E → E := fun pq => pq.1 + toFlat (partialTransposeA (ofFlat pq.2))
  have hcont : Continuous addPT := by
    refine continuous_fst.add ?_
    refine continuous_pi fun ⟨p, q⟩ => ?_
    change Continuous (fun pq : E × E => pq.2 ((q.1, p.2), (p.1, q.2)))
    exact (continuous_apply ((q.1, p.2), (p.1, q.2))).comp continuous_snd
  have himg_closed : IsClosed (addPT '' (K ×ˢ K)) :=
    ((hK_comp.prod hK_comp).image hcont).isClosed
  have hEq : (toFlat '' C) ∩ Metric.closedBall 0 R =
      (addPT '' (K ×ˢ K)) ∩ Metric.closedBall 0 R := by
    ext f
    constructor
    · rintro ⟨⟨W, ⟨P, Q, hP, hQ, rfl⟩, rfl⟩, hfB⟩
      refine ⟨⟨(toFlat P, toFlat Q), ⟨?_, ?_⟩, ?_⟩, hfB⟩
      · refine ⟨⟨P, hP, rfl⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hP_tr : P.trace.re ≤ (P + partialTransposeA Q).trace.re := by
          rw [Matrix.trace_add, Complex.add_re]
          have hQ_tr : 0 ≤ (partialTransposeA Q).trace.re := by
            have hQA : (partialTransposeA Q).trace = Q.trace := by
              simp [Matrix.trace, Matrix.diag, partialTransposeA]
            rw [hQA]
            exact (Complex.nonneg_iff.mp hQ.trace_nonneg).1
          linarith
        have hW_tr : (P + partialTransposeA Q).trace.re ≤ T := by
          rw [Metric.mem_closedBall, dist_zero_right] at hfB
          simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
          calc
            (∑ p : m × n, ((P + partialTransposeA Q) p p).re)
                ≤ ∑ p : m × n, ‖(P + partialTransposeA Q) p p‖ :=
                  Finset.sum_le_sum fun p _ => Complex.re_le_norm _
            _ ≤ ∑ _p : m × n, R :=
                  Finset.sum_le_sum fun p _ => (norm_le_pi_norm (toFlat (P + partialTransposeA Q))
                    (p, p)).trans hfB
            _ = T := by simp [T]
        exact (norm_toFlat_le_trace_re_of_posSemidef hP).trans (hP_tr.trans hW_tr)
      · refine ⟨⟨Q, hQ, rfl⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hQ_tr : Q.trace.re ≤ (P + partialTransposeA Q).trace.re := by
          rw [Matrix.trace_add, Complex.add_re]
          have hQA : (partialTransposeA Q).trace = Q.trace := by
            simp [Matrix.trace, Matrix.diag, partialTransposeA]
          rw [hQA]
          have hP0 := (Complex.nonneg_iff.mp hP.trace_nonneg).1
          linarith
        have hW_tr : (P + partialTransposeA Q).trace.re ≤ T := by
          rw [Metric.mem_closedBall, dist_zero_right] at hfB
          simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
          calc
            (∑ p : m × n, ((P + partialTransposeA Q) p p).re)
                ≤ ∑ p : m × n, ‖(P + partialTransposeA Q) p p‖ :=
                  Finset.sum_le_sum fun p _ => Complex.re_le_norm _
            _ ≤ ∑ _p : m × n, R :=
                  Finset.sum_le_sum fun p _ => (norm_le_pi_norm (toFlat (P + partialTransposeA Q))
                    (p, p)).trans hfB
            _ = T := by simp [T]
        exact (norm_toFlat_le_trace_re_of_posSemidef hQ).trans (hQ_tr.trans hW_tr)
      · simp [addPT]
    · rintro ⟨⟨⟨f₁, f₂⟩, ⟨⟨⟨P, hP, rfl⟩, _⟩, ⟨⟨Q, hQ, rfl⟩, _⟩⟩, rfl⟩, hfB⟩
      exact ⟨⟨P + partialTransposeA Q, ⟨P, Q, hP, hQ, rfl⟩, by simp [addPT]⟩, hfB⟩
  rw [hEq]
  exact himg_closed.inter Metric.isClosed_closedBall
/-! ### Orthonormal left-factor compactness, Conic Carathéodory, and closedness of `InSchmidtCone k` -/

private theorem exists_orthonormal_left_of_hasSchmidtRankAtMost {m n : Type*}
    [Fintype m] [Fintype n] :
    ∀ (k : ℕ) {ψ : m × n → ℂ}, HasSchmidtRankAtMost k ψ →
      ∃ (e : Fin k → m → ℂ) (w : Fin k → n → ℂ),
        (∀ r : Fin k, (e r = 0 ∧ w r = 0) ∨ star (e r) ⬝ᵥ e r = 1) ∧
        (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → star (e r₁) ⬝ᵥ e r₂ = 0) ∧
        ψ = ∑ r : Fin k, vecTensor (e r) (w r)
  | 0, ψ, ⟨_, _, hψ⟩ => by
      refine ⟨Fin.elim0, Fin.elim0, fun r => r.elim0, fun r => r.elim0, ?_⟩
      simpa using hψ
  | k + 1, ψ, ⟨u, v, hψ⟩ => by
      let ψ₀ : m × n → ℂ := ∑ r : Fin k, vecTensor (u r.castSucc) (v r.castSucc)
      obtain ⟨e₀, w₀, hunit₀, horth₀, hψ₀⟩ :=
        exists_orthonormal_left_of_hasSchmidtRankAtMost k ⟨_, _, rfl (a := ψ₀)⟩
      let uL : m → ℂ := u (Fin.last k)
      let vL : n → ℂ := v (Fin.last k)
      let c : Fin k → ℂ := fun r => star (e₀ r) ⬝ᵥ uL
      let uPerp : m → ℂ := uL - ∑ r : Fin k, c r • e₀ r
      let w₀' : Fin k → n → ℂ := fun r => w₀ r + c r • vL
      have hunit₀' : ∀ r : Fin k, (e₀ r = 0 ∧ w₀' r = 0) ∨ star (e₀ r) ⬝ᵥ e₀ r = 1 := by
        intro r
        rcases hunit₀ r with ⟨he0, hw0⟩ | h1
        · left
          refine ⟨he0, ?_⟩
          have hc0 : c r = 0 := by simp [c, he0]
          simp [w₀', hw0, hc0]
        · exact Or.inr h1
      have horth_perp : ∀ r : Fin k, star (e₀ r) ⬝ᵥ uPerp = 0 := by
        intro r
        rcases hunit₀ r with ⟨he0, _⟩ | h1
        · simp [he0]
        · simp only [uPerp, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul]
          rw [Finset.sum_eq_single r]
          · rw [h1, mul_one]; exact sub_self (c r)
          · intro s _ hsr
            rw [horth₀ r s hsr.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ r) h
      have hdecomp : ψ = (∑ r : Fin k, vecTensor (e₀ r) (w₀' r)) + vecTensor uPerp vL := by
        rw [hψ, Fin.sum_univ_castSucc]
        change ψ₀ + vecTensor uL vL = _
        rw [hψ₀]
        ext p
        simp only [Pi.add_apply, Finset.sum_apply, vecTensor_apply, w₀', uPerp, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        have hdist1 : (∑ r : Fin k, e₀ r p.1 * (w₀ r p.2 + c r * vL p.2)) =
            (∑ r : Fin k, e₀ r p.1 * w₀ r p.2) + ∑ r : Fin k, c r * e₀ r p.1 * vL p.2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hdist1, sub_mul, Finset.sum_mul]
        ring
      by_cases hzero : uPerp = 0
      · refine ⟨Fin.snoc e₀ 0, Fin.snoc w₀' 0, ?_, ?_, ?_⟩
        · intro r
          refine Fin.lastCases ?_ ?_ r
          · left; simp
          · intro i; simpa using hunit₀' i
        · intro r₁ r₂
          refine Fin.lastCases ?_ (fun i₁ => ?_) r₁
          · intro _; simp
          · refine Fin.lastCases ?_ (fun i₂ => ?_) r₂
            · intro _; simp
            · intro hne
              have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
              simpa using horth₀ i₁ i₂ hi
        · rw [Fin.sum_univ_castSucc]
          simp [hdecomp, hzero, vecTensor_zero_left]
      · let S : ℝ := ∑ i : m, Complex.normSq (uPerp i)
        have hS_pos : 0 < S := by
          by_contra hle
          have hS0 : S = 0 :=
            le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
          apply hzero
          ext i
          exact Complex.normSq_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hS0 i
              (Finset.mem_univ i))
        let nrm : ℝ := Real.sqrt S
        have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hS_pos
        let eNew : m → ℂ := ((nrm⁻¹ : ℝ) : ℂ) • uPerp
        let wNew : n → ℂ := ((nrm : ℝ) : ℂ) • vL
        have heNew_unit : star eNew ⬝ᵥ eNew = 1 := by
          have hdot : star uPerp ⬝ᵥ uPerp = (S : ℂ) := by
            simp only [dotProduct, Pi.star_apply, S, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          have hst : star eNew = ((nrm⁻¹ : ℝ) : ℂ) • star uPerp := by
            ext i; simp [eNew]
          rw [hst, smul_dotProduct, show eNew = ((nrm⁻¹ : ℝ) : ℂ) • uPerp from rfl,
            dotProduct_smul, hdot, smul_eq_mul, smul_eq_mul]
          have hsq : nrm * nrm = S := Real.mul_self_sqrt (le_of_lt hS_pos)
          have hreal : (nrm⁻¹ : ℝ) * ((nrm⁻¹ : ℝ) * S) = 1 := by
            rw [← hsq]
            field_simp [ne_of_gt hnrm_pos]
          exact_mod_cast hreal
        have horth_rev : ∀ r : Fin k, star eNew ⬝ᵥ e₀ r = 0 := by
          intro r
          have h1 : star (star (e₀ r) ⬝ᵥ eNew) = star eNew ⬝ᵥ e₀ r := by
            simp [dotProduct, mul_comm]
          have h2 : star (e₀ r) ⬝ᵥ eNew = 0 := by
            dsimp [eNew]
            rw [dotProduct_smul, horth_perp r, smul_zero]
          rw [← h1, h2, star_zero]
        refine ⟨Fin.snoc e₀ eNew, Fin.snoc w₀' wNew, ?_, ?_, ?_⟩
        · intro r
          refine Fin.lastCases ?_ ?_ r
          · right; simpa using heNew_unit
          · intro i; simpa using hunit₀' i
        · intro r₁ r₂
          refine Fin.lastCases ?_ (fun i₁ => ?_) r₁
          · refine Fin.lastCases ?_ (fun i₂ => ?_) r₂
            · intro hne; exact absurd rfl hne
            · intro _; simpa using horth_rev i₂
          · refine Fin.lastCases ?_ (fun i₂ => ?_) r₂
            · intro _
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              dsimp [eNew]
              rw [dotProduct_smul, horth_perp i₁, smul_zero]
            · intro hne
              have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
              simpa using horth₀ i₁ i₂ hi
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [hdecomp]
          congr 1
          symm
          change vecTensor (((nrm⁻¹ : ℝ) : ℂ) • uPerp) (((nrm : ℝ) : ℂ) • vL) = vecTensor uPerp vL
          rw [vecTensor_smul_left, vecTensor_smul_right, smul_smul]
          have hmul : ((nrm⁻¹ : ℝ) : ℂ) * ((nrm : ℝ) : ℂ) = 1 := by
            exact_mod_cast inv_mul_cancel₀ (ne_of_gt hnrm_pos)
          rw [hmul, one_smul]

theorem isClosed_hasSchmidtRankAtMost {m n : Type*} [Fintype m] [Fintype n] (k : ℕ) :
    IsClosed {ψ : m × n → ℂ | HasSchmidtRankAtMost k ψ} := by
  refine isClosed_of_isClosed_inter_closedBall fun R hR => ?_
  let B : ℝ := Real.sqrt (Fintype.card (m × n) : ℝ) * R
  let KE : Set (Fin k → m → ℂ) := Metric.closedBall 0 1
  let KW : Set (Fin k → n → ℂ) := Metric.closedBall 0 B
  have hcomp : IsCompact (KE ×ˢ KW) :=
    (isCompact_closedBall (0 : Fin k → m → ℂ) 1).prod
      (isCompact_closedBall (0 : Fin k → n → ℂ) B)
  let Φmap : (Fin k → m → ℂ) × (Fin k → n → ℂ) → (m × n → ℂ) :=
    fun ew => ∑ r : Fin k, vecTensor (ew.1 r) (ew.2 r)
  have hcont : Continuous Φmap := by
    refine continuous_pi fun ⟨i, j⟩ => ?_
    have hval : (fun ew : (Fin k → m → ℂ) × (Fin k → n → ℂ) => Φmap ew (i, j)) =
        fun ew => ∑ r : Fin k, ew.1 r i * ew.2 r j := by
      ext ew; simp [Φmap, vecTensor_apply]
    rw [hval]
    exact continuous_finsetSum _ fun r _ =>
      Continuous.mul ((continuous_apply i).comp ((continuous_apply r).comp continuous_fst))
        ((continuous_apply j).comp ((continuous_apply r).comp continuous_snd))
  have himg_closed : IsClosed (Φmap '' (KE ×ˢ KW)) := (hcomp.image hcont).isClosed
  have hEq : {ψ : m × n → ℂ | HasSchmidtRankAtMost k ψ} ∩ Metric.closedBall 0 R =
      (Φmap '' (KE ×ˢ KW)) ∩ Metric.closedBall 0 R := by
    ext ψ
    constructor
    · rintro ⟨hSR, hψB⟩
      obtain ⟨e, w, hunit, horth, hψeq⟩ := exists_orthonormal_left_of_hasSchmidtRankAtMost k hSR
      refine ⟨⟨(e, w), ⟨?_, ?_⟩, hψeq.symm⟩, hψB⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun r => ?_
        refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i => ?_
        rcases hunit r with ⟨he0, _⟩ | h1
        · simp [he0]
        · have hsum1 : ∑ a : m, Complex.normSq (e r a) = 1 := by
            have hre : (star (e r) ⬝ᵥ e r).re = 1 := by rw [h1]; simp
            rw [← hre]
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
          have hsq : ‖e r i‖ ^ 2 ≤ 1 := by
            rw [← Complex.normSq_eq_norm_sq, ← hsum1]
            exact Finset.single_le_sum (fun a _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
          calc
            ‖e r i‖ = Real.sqrt (‖e r i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
            _ = 1 := Real.sqrt_one
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hR
        have hψ_l2 : ∑ p : m × n, Complex.normSq (ψ p) ≤ B ^ 2 := by
          rw [Metric.mem_closedBall, dist_zero_right] at hψB
          calc
            ∑ p : m × n, Complex.normSq (ψ p)
                = ∑ p : m × n, ‖ψ p‖ ^ 2 := by
                  refine Finset.sum_congr rfl fun p _ => Complex.normSq_eq_norm_sq _
            _ ≤ ∑ _p : m × n, R ^ 2 := by
                  refine Finset.sum_le_sum fun p _ => ?_
                  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ψ p).trans hψB) 2
            _ = (Fintype.card (m × n) : ℝ) * R ^ 2 := by simp
            _ = B ^ 2 := by
                  dsimp [B]
                  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hparseval : ∑ r : Fin k, ∑ j : n, Complex.normSq (w r j) =
            ∑ p : m × n, Complex.normSq (ψ p) := by
          have h1 : (star ψ ⬝ᵥ ψ).re = ∑ p : m × n, Complex.normSq (ψ p) := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
          rw [← h1, hψeq]
          have h2 : star (∑ r : Fin k, vecTensor (e r) (w r)) ⬝ᵥ
              (∑ s : Fin k, vecTensor (e s) (w s)) =
              ∑ r : Fin k, star (w r) ⬝ᵥ w r := by
            rw [star_sum, sum_dotProduct]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [dotProduct_sum, Finset.sum_eq_single r]
            · rw [star_vecTensor_dotProduct_vecTensor]
              rcases hunit r with ⟨he0, hw0⟩ | hu1
              · simp [he0, hw0]
              · rw [hu1, one_mul]
            · intro s _ hsr
              rw [star_vecTensor_dotProduct_vecTensor, horth r s hsr.symm, zero_mul]
            · intro h; exact absurd (Finset.mem_univ r) h
          rw [h2, Complex.re_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        refine pi_norm_le_iff_of_nonneg hB0 |>.mpr fun r => ?_
        refine pi_norm_le_iff_of_nonneg hB0 |>.mpr fun j => ?_
        have hw_sq : ‖w r j‖ ^ 2 ≤ B ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq]
          have hstep1 : Complex.normSq (w r j) ≤ ∑ b : n, Complex.normSq (w r b) :=
            Finset.single_le_sum (fun b _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
          have hstep2 : ∑ b : n, Complex.normSq (w r b) ≤
              ∑ s : Fin k, ∑ b : n, Complex.normSq (w s b) :=
            Finset.single_le_sum (fun s _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)
              (Finset.mem_univ r)
          exact (hstep1.trans hstep2).trans (hparseval.le.trans hψ_l2)
        calc
          ‖w r j‖ = Real.sqrt (‖w r j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hw_sq
          _ = B := Real.sqrt_sq hB0
    · rintro ⟨⟨⟨e, w⟩, _, rfl⟩, hψB⟩
      exact ⟨⟨e, w, rfl⟩, hψB⟩
  rw [hEq]
  exact himg_closed.inter Metric.isClosed_closedBall

/-- Real-coordinate embedding of `Matrix α α ℂ` into `(α × α × Fin 2) → ℝ` for Conic Carathéodory. -/
private def toRealCoord {α : Type*} (M : Matrix α α ℂ) : α × α × Fin 2 → ℝ :=
  fun ⟨i, j, s⟩ => if s = 0 then (M i j).re else (M i j).im

private theorem toRealCoord_injective {α : Type*} :
    Function.Injective (toRealCoord (α := α)) := by
  intro A B h
  ext i j
  apply Complex.ext
  · exact congr_fun h (i, j, 0)
  · exact congr_fun h (i, j, 1)

/-- **Conic Carathéodory Bound for `InSchmidtCone k`**: every element of `InSchmidtCone k` can be
written with a fixed universal number `D = 2 |m × n|²` of rank-at-most-`k` pure summands. -/
private theorem inSchmidtCone_exists_fixed_card {m n : Type*} [Fintype m] [Fintype n]
    {k : ℕ} {ρ : Matrix (m × n) (m × n) ℂ} (hρ : InSchmidtCone k ρ) :
    ∃ ψ : Fin (Fintype.card ((m × n) × (m × n) × Fin 2)) → m × n → ℂ,
      (∀ a, HasSchmidtRankAtMost k (ψ a)) ∧ ρ = ∑ a, pureProj (ψ a) := by
  classical
  let D := Fintype.card ((m × n) × (m × n) × Fin 2)
  rcases hρ with ⟨t, φ, hφ, rfl⟩
  suffices ∀ (t : ℕ) (φ : Fin t → m × n → ℂ), (∀ i, HasSchmidtRankAtMost k (φ i)) →
      ∃ ψ : Fin D → m × n → ℂ, (∀ a, HasSchmidtRankAtMost k (ψ a)) ∧
        (∑ i : Fin t, pureProj (φ i)) = ∑ a : Fin D, pureProj (ψ a) by
    exact this t φ hφ
  intro t₀
  induction t₀ using Nat.strong_induction_on with
  | h t ih =>
      intro φ hφ
      by_cases hle : t ≤ D
      · let ψ : Fin D → m × n → ℂ := fun a => if h : a.1 < t then φ ⟨a.1, h⟩ else 0
        refine ⟨ψ, fun a => ?_, ?_⟩
        · dsimp [ψ]
          split_ifs with h
          · exact hφ ⟨a.1, h⟩
          · exact hasSchmidtRankAtMost_zero k
        · symm
          have hsplit : (∑ a : Fin D, pureProj (ψ a)) =
              ∑ a ∈ Finset.univ.filter (fun a : Fin D => a.1 < t), pureProj (ψ a) := by
            rw [← Finset.sum_subset (Finset.filter_subset (fun a : Fin D => a.1 < t) Finset.univ)]
            intro a _ ha
            rw [Finset.mem_filter] at ha
            have hnot : ¬ a.1 < t := fun hlt => ha ⟨Finset.mem_univ a, hlt⟩
            simp [ψ, hnot]
          rw [hsplit]
          refine Finset.sum_bij (fun (a : Fin D) ha => (⟨a.1, (Finset.mem_filter.mp ha).2⟩ : Fin t))
            (fun _ _ => Finset.mem_univ _)
            (fun a₁ ha₁ a₂ ha₂ h => Fin.ext (by simpa using congr_arg Fin.val h))
            (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 hle⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
            (fun a ha => by
              have hlt := (Finset.mem_filter.mp ha).2
              simp [ψ, hlt])
      · have hgt : D < t := not_le.mp hle
        obtain ⟨n', rfl⟩ : ∃ n', t = n' + 1 := ⟨t - 1, (Nat.sub_add_cancel (by omega)).symm⟩
        let VR := (m × n) × (m × n) × Fin 2 → ℝ
        let f : Fin (n' + 1) → VR := fun i => toRealCoord (pureProj (φ i))
        have hnot_li : ¬ LinearIndependent ℝ f := by
          intro hli
          have hcard := hli.fintype_card_le_finrank
          rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at hcard
          exact absurd hcard (by dsimp [D] at hgt; omega)
        obtain ⟨g₀, hg₀_sum, i_nz, hi_nz⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
        let g : Fin (n' + 1) → ℝ := if 0 < g₀ i_nz then g₀ else -g₀
        have hg_pos_inz : 0 < g i_nz := by
          dsimp [g]
          split_ifs with hpos
          · exact hpos
          · have hlt : g₀ i_nz < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi_nz
            simp; linarith
        have hg_sum : ∑ i : Fin (n' + 1), g i • f i = 0 := by
          dsimp [g]
          split_ifs
          · exact hg₀_sum
          · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hg₀_sum, neg_zero]
        let sPos := Finset.univ.filter (fun i : Fin (n' + 1) => 0 < g i)
        have hsPos_ne : sPos.Nonempty := ⟨i_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_pos_inz⟩⟩
        obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image sPos (fun i => 1 / g i) hsPos_ne
        have hgi₀_pos : 0 < g i₀ := (Finset.mem_filter.mp hi₀_mem).2
        let w : Fin (n' + 1) → ℝ := fun i => 1 - (1 / g i₀) * g i
        have hwi₀ : w i₀ = 0 := by
          dsimp [w]; rw [one_div_mul_cancel (ne_of_gt hgi₀_pos), sub_self]
        have hw_nn : ∀ i : Fin (n' + 1), 0 ≤ w i := by
          intro i
          dsimp [w]
          by_cases hi : 0 < g i
          · have hle_inv : 1 / g i₀ ≤ 1 / g i :=
              hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
            have hmul : (1 / g i₀) * g i ≤ (1 / g i) * g i :=
              mul_le_mul_of_nonneg_right hle_inv (le_of_lt hi)
            rw [one_div_mul_cancel (ne_of_gt hi)] at hmul
            linarith
          · have hmul_np : (1 / g i₀) * g i ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one (le_of_lt hgi₀_pos))
                (not_lt.mp hi)
            linarith
        have hsum_eq : (∑ i : Fin (n' + 1), pureProj (φ i)) =
            ∑ i : Fin (n' + 1), ((w i : ℝ) : ℂ) • pureProj (φ i) := by
          apply toRealCoord_injective
          ext idx
          have hlin : ∀ M : Fin (n' + 1) → Matrix (m × n) (m × n) ℂ,
              toRealCoord (∑ i, M i) idx = ∑ i, toRealCoord (M i) idx := by
            intro M
            rcases idx with ⟨p, q, s⟩
            by_cases hs0 : s = 0
            · simp [toRealCoord, hs0, Matrix.sum_apply, Complex.re_sum]
            · simp [toRealCoord, hs0, Matrix.sum_apply, Complex.im_sum]
          have hsm : ∀ (c : ℝ) (A : Matrix (m × n) (m × n) ℂ),
              toRealCoord ((c : ℂ) • A) idx = c * toRealCoord A idx := by
            intro c A
            rcases idx with ⟨p, q, s⟩
            by_cases hs0 : s = 0 <;> simp [toRealCoord, hs0]
          rw [hlin, hlin]
          have hg0_idx : ∑ i : Fin (n' + 1), g i * f i idx = 0 := by
            have := congr_fun hg_sum idx
            rw [Pi.zero_apply, Finset.sum_apply] at this
            exact this
          calc
            ∑ i : Fin (n' + 1), toRealCoord (pureProj (φ i)) idx
                = (∑ i : Fin (n' + 1), f i idx) -
                    (1 / g i₀) * (∑ i : Fin (n' + 1), g i * f i idx) := by
                  rw [hg0_idx, mul_zero, sub_zero]
            _ = ∑ i : Fin (n' + 1), w i * f i idx := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ => by dsimp [w]; ring
            _ = ∑ i : Fin (n' + 1), toRealCoord (((w i : ℝ) : ℂ) • pureProj (φ i)) idx := by
                  refine Finset.sum_congr rfl fun i _ => (hsm (w i) _).symm
        let φ' : Fin n' → m × n → ℂ := fun j =>
          ((Real.sqrt (w (i₀.succAbove j)) : ℝ) : ℂ) • φ (i₀.succAbove j)
        have hφ'_SR : ∀ j : Fin n', HasSchmidtRankAtMost k (φ' j) := fun j =>
          hasSchmidtRankAtMost_smul _ (hφ _)
        have hdrop : (∑ i : Fin (n' + 1), pureProj (φ i)) =
            ∑ j : Fin n', pureProj (φ' j) := by
          rw [hsum_eq, Fin.sum_univ_succAbove _ i₀, hwi₀]
          simp only [Complex.ofReal_zero, zero_smul, zero_add]
          refine Finset.sum_congr rfl fun j _ => ?_
          symm
          change pureProj (((Real.sqrt (w (i₀.succAbove j)) : ℝ) : ℂ) • φ (i₀.succAbove j)) =
            ((w (i₀.succAbove j) : ℝ) : ℂ) • pureProj (φ (i₀.succAbove j))
          rw [pureProj_smul, Complex.normSq_ofReal, Real.mul_self_sqrt (hw_nn _)]
        rw [hdrop]
        exact ih n' (Nat.lt_succ_self n') φ' hφ'_SR

/-- Closedness of the Schmidt-number cone `InSchmidtCone k`. -/
private theorem isClosed_inSchmidtConeFlat {m n : Type*} [Fintype m] [Fintype n] (k : ℕ) :
    IsClosed (toFlat '' {ρ : Matrix (m × n) (m × n) ℂ | InSchmidtCone k ρ}) := by
  let D := Fintype.card ((m × n) × (m × n) × Fin 2)
  refine isClosed_of_isClosed_inter_closedBall fun R hR => ?_
  let T : ℝ := (Fintype.card (m × n) : ℝ) * R
  let rVec : ℝ := Real.sqrt T
  let Svec : Set (m × n → ℂ) :=
    {ψ : m × n → ℂ | HasSchmidtRankAtMost k ψ} ∩ Metric.closedBall 0 rVec
  have hSvec_comp : IsCompact Svec :=
    (isCompact_closedBall (0 : m × n → ℂ) rVec).inter_left (isClosed_hasSchmidtRankAtMost k)
  let Ktuple : Set (Fin D → m × n → ℂ) := Set.univ.pi fun _ => Svec
  have hK_comp : IsCompact Ktuple := isCompact_univ_pi fun _ => hSvec_comp
  let sumMap : (Fin D → m × n → ℂ) → ((m × n) × (m × n) → ℂ) :=
    fun ψ => toFlat (∑ a : Fin D, pureProj (ψ a))
  have hcont : Continuous sumMap := by
    refine continuous_pi fun ⟨p, q⟩ => ?_
    have hval : (fun ψ : Fin D → m × n → ℂ => sumMap ψ (p, q)) =
        fun ψ => ∑ a : Fin D, ψ a p * star (ψ a q) := by
      ext ψ; simp [sumMap, toFlat, Matrix.sum_apply, pureProj_apply]
    rw [hval]
    exact continuous_finsetSum _ fun a _ =>
      Continuous.mul ((continuous_apply p).comp (continuous_apply a))
        (continuous_star.comp ((continuous_apply q).comp (continuous_apply a)))
  have himg_closed : IsClosed (sumMap '' Ktuple) := (hK_comp.image hcont).isClosed
  have hEq : (toFlat '' {ρ : Matrix (m × n) (m × n) ℂ | InSchmidtCone k ρ}) ∩
      Metric.closedBall 0 R = (sumMap '' Ktuple) ∩ Metric.closedBall 0 R := by
    ext f
    constructor
    · rintro ⟨⟨ρ, hρ, rfl⟩, hfB⟩
      obtain ⟨ψ, hSR, rfl⟩ := inSchmidtCone_exists_fixed_card hρ
      refine ⟨⟨ψ, fun a _ => ⟨hSR a, ?_⟩, rfl⟩, hfB⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hT0 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) hR
      have htr_le : (∑ a : Fin D, pureProj (ψ a)).trace.re ≤ T := by
        rw [Metric.mem_closedBall, dist_zero_right] at hfB
        simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
        calc
          (∑ p : m × n, ((∑ a : Fin D, pureProj (ψ a)) p p).re)
              ≤ ∑ p : m × n, ‖(∑ a : Fin D, pureProj (ψ a)) p p‖ :=
                Finset.sum_le_sum fun p _ => Complex.re_le_norm _
          _ ≤ ∑ _p : m × n, R :=
                Finset.sum_le_sum fun p _ =>
                  (norm_le_pi_norm (toFlat (∑ a : Fin D, pureProj (ψ a))) (p, p)).trans hfB
          _ = T := by simp [T]
      have ha_sq : ∑ p : m × n, Complex.normSq (ψ a p) ≤ T := by
        have hsum_tr : (∑ b : Fin D, pureProj (ψ b)).trace.re =
            ∑ b : Fin D, ∑ p : m × n, Complex.normSq (ψ b p) := by
          rw [Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [pureProj_trace]
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        refine (Finset.single_le_sum
          (fun b _ => Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _)
          (Finset.mem_univ a)).trans ?_
        rw [← hsum_tr]; exact htr_le
      refine pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _) |>.mpr fun p => ?_
      have hp_sq : ‖ψ a p‖ ^ 2 ≤ T := by
        rw [← Complex.normSq_eq_norm_sq]
        exact (Finset.single_le_sum (fun q _ => Complex.normSq_nonneg _)
          (Finset.mem_univ p)).trans ha_sq
      calc
        ‖ψ a p‖ = Real.sqrt (‖ψ a p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt T := Real.sqrt_le_sqrt hp_sq
    · rintro ⟨⟨ψ, hψ, rfl⟩, hfB⟩
      exact ⟨⟨∑ a : Fin D, pureProj (ψ a), ⟨D, ψ, fun a => (hψ a (Set.mem_univ a)).1, rfl⟩,
        rfl⟩, hfB⟩
  rw [hEq]
  exact himg_closed.inter Metric.isClosed_closedBall

/-! ### Complete two-way biconjugate duality theorems -/

/-- **Two-Way Biconjugate Characterization of `InSchmidtCone k`** (Terhal–Horodecki 2000):
for any Hermitian bipartite operator `ρ` (in particular any positive semidefinite state), `ρ` lies
in `InSchmidtCone k` if and only if `0 ≤ Tr(C_Φ ρ)` for every `k`-positive map `Φ`. -/
theorem inSchmidtCone_iff_forall_isKPositive_trace_nonneg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] (k : ℕ)
    {ρ : Matrix (m × n) (m × n) ℂ} (hρHerm : ρ.IsHermitian) :
    InSchmidtCone k ρ ↔
      ∀ Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ, IsKPositive k Φ →
        0 ≤ (choiMatrix Φ * ρ).trace := by
  constructor
  · exact fun hS Φ hΦ => trace_choiMatrix_mul_nonneg_of_isKPositive hΦ hS
  · intro hall
    by_contra hnot
    obtain ⟨W, hWHerm, hWcone, hWneg⟩ :=
      exists_hermitian_separating_of_not_mem_closed_cone
        (C := {σ : Matrix (m × n) (m × n) ℂ | InSchmidtCone k σ})
        (inSchmidtCone_zero k)
        (fun h₁ h₂ => inSchmidtCone_add h₁ h₂)
        (fun ht hσ => inSchmidtCone_smul_of_nonneg ht hσ)
        (fun hσ => (inSchmidtCone_posSemidef hσ).1)
        (isClosed_inSchmidtConeFlat k)
        hρHerm hnot
    let ΦW : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ := mapOfChoi W
    have hΦW : IsKPositive k ΦW := by
      rw [isKPositive_iff_trace_choiMatrix_mul_nonneg, choiMatrix_mapOfChoi]
      intro σ hσ
      rw [trace_mul_nonneg_iff_re_nonneg_of_isHermitian hWHerm (inSchmidtCone_posSemidef hσ).1]
      exact hWcone σ hσ
    have hnn := hall ΦW hΦW
    rw [choiMatrix_mapOfChoi] at hnn
    exact not_le_of_gt hWneg (Complex.nonneg_iff.mp hnn).1

/-- **Two-Way Størmer–Woronowicz–Horodecki Characterization of Decomposable Maps**:
a linear map `Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)` with Hermitian Choi matrix (in particular any `k`-positive
map with `1 ≤ k`) is decomposable if and only if `0 ≤ Tr(C_Φ ρ)` on every `IsPPT` operator `ρ`. -/
theorem isDecomposableMap_iff_forall_isPPT_trace_nonneg {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦHerm : (choiMatrix Φ).IsHermitian) :
    IsDecomposableMap Φ ↔
      ∀ ρ : Matrix (m × n) (m × n) ℂ, IsPPT ρ → 0 ≤ (choiMatrix Φ * ρ).trace := by
  constructor
  · exact fun hD ρ hρ => trace_choiMatrix_mul_nonneg_of_isDecomposableMap hD hρ
  · intro hall
    rw [isDecomposableMap_iff_exists_posSemidef]
    by_contra hnot
    let Dset : Set (Matrix (m × n) (m × n) ℂ) :=
      {W | ∃ P Q : Matrix (m × n) (m × n) ℂ,
        P.PosSemidef ∧ Q.PosSemidef ∧ W = P + partialTransposeA Q}
    have h0D : (0 : Matrix (m × n) (m × n) ℂ) ∈ Dset :=
      ⟨0, 0, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, by
        ext p q; simp [partialTransposeA]⟩
    have haddD : ∀ {A B}, A ∈ Dset → B ∈ Dset → A + B ∈ Dset := by
      rintro A B ⟨P₁, Q₁, hP₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hP₂, hQ₂, rfl⟩
      refine ⟨P₁ + P₂, Q₁ + Q₂, hP₁.add hP₂, hQ₁.add hQ₂, ?_⟩
      ext p q; simp [partialTransposeA]; ring
    have hsmulD : ∀ {t : ℝ} {A}, 0 ≤ t → A ∈ Dset → (t : ℂ) • A ∈ Dset := by
      rintro t A ht ⟨P, Q, hP, hQ, rfl⟩
      have hsm_psd : ∀ {M : Matrix (m × n) (m × n) ℂ}, M.PosSemidef → ((t : ℂ) • M).PosSemidef := by
        intro M hM
        obtain ⟨s, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj M).mp hM
        have hEq : (t : ℂ) • ∑ i : Fin s, pureProj (ψ i) =
            ∑ i : Fin s, pureProj (((Real.sqrt t : ℝ) : ℂ) • ψ i) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pureProj_smul, Complex.normSq_ofReal, Real.mul_self_sqrt ht]
        rw [hEq]
        exact posSemidef_sum_pureProj Finset.univ _
      refine ⟨(t : ℂ) • P, (t : ℂ) • Q, hsm_psd hP, hsm_psd hQ, ?_⟩
      ext p q; simp [partialTransposeA, mul_add]
    have hHermD : ∀ {A}, A ∈ Dset → A.IsHermitian := by
      rintro A ⟨P, Q, hP, hQ, rfl⟩
      have hQA : (partialTransposeA Q).IsHermitian := by
        rw [partialTransposeA_eq_transpose_partialTransposeB]
        exact (partialTransposeB_isHermitian hQ.1).transpose
      exact hP.1.add hQA
    obtain ⟨ρ, hρHerm, hρcone, hρneg⟩ :=
      exists_hermitian_separating_of_not_mem_closed_cone
        h0D haddD hsmulD hHermD isClosed_decomposableChoiFlat hΦHerm hnot
    -- Test `ρ` against `P = pureProj x, Q = 0` and `P = 0, Q = pureProj x` to deduce `IsPPT ρ`!
    have hρ_psd : ρ.PosSemidef := by
      refine posSemidef_of_dotProduct_mulVec_nonneg fun x => ?_
      have hxD : pureProj x ∈ Dset :=
        ⟨pureProj x, 0, pureProj_posSemidef x, Matrix.PosSemidef.zero, by
          ext p q; simp [partialTransposeA]⟩
      have hre : 0 ≤ (ρ * pureProj x).trace.re := hρcone (pureProj x) hxD
      have htr : (ρ * pureProj x).trace = star x ⬝ᵥ ρ.mulVec x := trace_mul_pureProj ρ x
      rw [← htr]
      exact (trace_mul_nonneg_iff_re_nonneg_of_isHermitian hρHerm (pureProj_isHermitian x)).mpr hre
    have hρA_psd : (partialTransposeA ρ).PosSemidef := by
      have hρA_Herm : (partialTransposeA ρ).IsHermitian := by
        rw [partialTransposeA_eq_transpose_partialTransposeB]
        exact (partialTransposeB_isHermitian hρHerm).transpose
      refine posSemidef_of_dotProduct_mulVec_nonneg fun x => ?_
      have hxD : partialTransposeA (pureProj x) ∈ Dset :=
        ⟨0, pureProj x, Matrix.PosSemidef.zero, pureProj_posSemidef x, by simp⟩
      have hre : 0 ≤ (ρ * partialTransposeA (pureProj x)).trace.re :=
        hρcone (partialTransposeA (pureProj x)) hxD
      have hcomm : (ρ * partialTransposeA (pureProj x)).trace =
          (partialTransposeA ρ * pureProj x).trace := by
        rw [Matrix.trace_mul_comm, trace_partialTransposeA_mul, Matrix.trace_mul_comm]
      have htr : (partialTransposeA ρ * pureProj x).trace =
          star x ⬝ᵥ (partialTransposeA ρ).mulVec x := trace_mul_pureProj _ x
      rw [← htr]
      refine (trace_mul_nonneg_iff_re_nonneg_of_isHermitian hρA_Herm
        (pureProj_isHermitian x)).mpr ?_
      rwa [← hcomm]
    have hρ_ppt : IsPPT ρ := (isPPT_iff_partialTransposeA ρ).mpr ⟨hρ_psd, hρA_psd⟩
    have hnn := hall ρ hρ_ppt
    rw [Matrix.trace_mul_comm] at hnn
    exact not_le_of_gt hρneg (Complex.nonneg_iff.mp hnn).1

/-- **Universal Cone-Inclusion Equivalence (`k`-Positive Maps vs. `PPT` Schmidt Number `≤ k`)**:
for any finite dimensions `m, n` and `1 ≤ k`, every `k`-positive linear map
`Φ : M_m(ℂ) →ₗ[ℂ] M_n(ℂ)` is decomposable if and only if every `IsPPT` operator on `ℂ^m ⊗ ℂ^n`
lies in `InSchmidtCone k`. -/
theorem forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] {k : ℕ} (hk : 1 ≤ k) :
    (∀ Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ, IsKPositive k Φ → IsDecomposableMap Φ) ↔
      (∀ ρ : Matrix (m × n) (m × n) ℂ, IsPPT ρ → InSchmidtCone k ρ) := by
  constructor
  · intro hallMap ρ hPPT
    rw [inSchmidtCone_iff_forall_isKPositive_trace_nonneg k hPPT.1.1]
    intro Φ hΦ
    exact trace_choiMatrix_mul_nonneg_of_isDecomposableMap (hallMap Φ hΦ) hPPT
  · intro hallState Φ hΦ
    rw [isDecomposableMap_iff_forall_isPPT_trace_nonneg (isHermitian_choiMatrix_of_isKPositive hk hΦ)]
    intro ρ hPPT
    exact trace_choiMatrix_mul_nonneg_of_isKPositive hΦ (hallState ρ hPPT)

/-- **Horodecki–Størmer Positive-Map / Separability Duality** (`k = 1` specialization bridged to
`ChoiKraus.IsPositiveMap`): every positive linear map `M_m(ℂ) →ₗ[ℂ] M_n(ℂ)` is decomposable if
and only if every `IsPPT` operator on `ℂ^m ⊗ ℂ^n` is separable. -/
theorem forall_isPositiveMap_isDecomposableMap_iff_forall_isPPT_isSeparable
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] :
    (∀ Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ, IsPositiveMap Φ → IsDecomposableMap Φ) ↔
      (∀ ρ : Matrix (m × n) (m × n) ℂ, IsPPT ρ → IsSeparable ρ) := by
  have h := forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone
    (m := m) (n := n) (k := 1) (le_refl 1)
  refine Iff.trans ?_ h
  constructor
  · intro hall Φ h1
    exact hall Φ ((isKPositive_one_iff_isPositiveMap Φ).mp h1)
  · intro hall Φ hpos
    exact hall Φ ((isKPositive_one_iff_isPositiveMap Φ).mpr hpos)

end TruthMines.Core.InformationTheory.Quantum
