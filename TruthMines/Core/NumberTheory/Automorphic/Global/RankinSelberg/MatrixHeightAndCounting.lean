/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.StandardTest

/-! # Adelic matrix height and the uniform rational lattice estimate -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct

namespace TruthMines.Core.NumberTheory.Automorphic.Global

/-- `Adele.height` is Borel-measurable on `Adele K` (realized as the countable supremum of
continuous finite-place-set products). -/
theorem measurable_adele_height {K : Type*} [Field K] [NumberField K] :
    Measurable (Adele.height : Adele K → ℝ) := by
  let fS (S : Finset (Place K)) (x : Adele K) : ℝ :=
    ∏ v ∈ S, max 1 (v.moduleCharacter (x v))
  have hfS_cont : ∀ S : Finset (Place K), Continuous (fS S) := by
    intro S
    refine continuous_finsetProd S fun v _ => ?_
    simp_rw [Place.moduleCharacter_def]
    exact continuous_const.max ((continuous_norm.comp (Adele.continuous_eval v)).pow v.deg)
  let G : Adele K → ℝ≥0∞ := fun x => ⨆ S : Finset (Place K), ENNReal.ofReal (fS S x)
  have hG_meas : Measurable G :=
    Measurable.iSup fun S => ENNReal.measurable_ofReal.comp (hfS_cont S).measurable
  have hG_eq : ∀ x : Adele K, (G x).toReal = x.height := by
    intro x
    let S₀ : Finset (Place K) := (Adele.finite_height x).toFinset
    have hx_sub : Function.mulSupport
        (fun v : Place K => max 1 (v.moduleCharacter (x v))) ⊆ (S₀ : Set (Place K)) :=
      fun v hv => Finset.mem_coe.mpr ((Adele.finite_height x).mem_toFinset.mpr hv)
    have hx_eq : x.height = fS S₀ x :=
      finprod_eq_prod_of_mulSupport_subset _ hx_sub
    have hfS_le : ∀ S : Finset (Place K), fS S x ≤ fS S₀ x := by
      intro S
      have h1 : fS S x ≤ fS (S ∪ S₀) x :=
        Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left
          (fun v _ => zero_le_one.trans (le_max_left 1 _)) (fun v _ _ => le_max_left 1 _)
      have h2 : fS S₀ x = fS (S ∪ S₀) x := by
        refine Finset.prod_subset Finset.subset_union_right fun v _ hv₀ => ?_
        have hnot : v ∉ Function.mulSupport
            (fun w : Place K => max 1 (w.moduleCharacter (x w))) :=
          fun h => hv₀ ((Adele.finite_height x).mem_toFinset.mpr h)
        exact Function.notMem_mulSupport.mp hnot
      exact h1.trans h2.symm.le
    have hG_val : G x = ENNReal.ofReal x.height := by
      rw [hx_eq]
      exact le_antisymm
        (iSup_le fun S => ENNReal.ofReal_le_ofReal (hfS_le S))
        (le_iSup (fun S : Finset (Place K) => ENNReal.ofReal (fS S x)) S₀)
    rw [hG_val, ENNReal.toReal_ofReal (Adele.height_pos x).le]
  have hfun : (Adele.height : Adele K → ℝ) = fun x => (G x).toReal :=
    funext fun x => (hG_eq x).symm
  rw [hfun]
  exact ENNReal.measurable_toReal.comp hG_meas

/-- Product of entrywise adelic heights `∏_{i, j} (M i j).height ≥ 1` of an adelic matrix. -/
def adelicMatrixEntryHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (M : Matrix (Fin n) (Fin n) (Adele K)) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, (M i j).height

theorem one_le_adelicMatrixEntryHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (M : Matrix (Fin n) (Fin n) (Adele K)) :
    1 ≤ adelicMatrixEntryHeight M :=
  Finset.one_le_prod₀ (s := Finset.univ) fun _ _ =>
    Finset.one_le_prod₀ (s := Finset.univ) fun _ _ => Adele.one_le_height _

@[simp] theorem adelicMatrixEntryHeight_transpose {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (M : Matrix (Fin n) (Fin n) (Adele K)) :
    adelicMatrixEntryHeight M.transpose = adelicMatrixEntryHeight M := by
  unfold adelicMatrixEntryHeight
  rw [Finset.prod_comm]
  rfl

/-- Inversion- and transpose-invariant adelic matrix height on `AdelicGL n K`:
`adelicGLHeight g = max (∏_{i,j} (g i j).height) (∏_{i,j} ((g⁻¹) i j).height) ≥ 1`. -/
def adelicGLHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) : ℝ :=
  max (adelicMatrixEntryHeight g.val) (adelicMatrixEntryHeight (g⁻¹ : AdelicGL n K).val)

theorem one_le_adelicGLHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    1 ≤ adelicGLHeight g :=
  le_trans (one_le_adelicMatrixEntryHeight g.val) (le_max_left _ _)

theorem adelicGLHeight_pos {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    0 < adelicGLHeight g :=
  lt_of_lt_of_le zero_lt_one (one_le_adelicGLHeight g)

@[simp] theorem adelicGLHeight_tinv {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) : adelicGLHeight (Gn.tinv g) = adelicGLHeight g := by
  change max (adelicMatrixEntryHeight ((g⁻¹).val.transpose))
    (adelicMatrixEntryHeight (g.val.transpose)) = _
  rw [adelicMatrixEntryHeight_transpose, adelicMatrixEntryHeight_transpose, max_comm]
  rfl

/-- Finite-sum adelic height inequality derived from `Adele.height_add_bound`. -/
theorem exists_adele_height_sum_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type*} (s : Finset ι) (f : ι → Adele K),
      (∑ i ∈ s, f i).height ≤ C ^ s.card * ∏ i ∈ s, (f i).height := by
  obtain ⟨C₀, _, hbd₀⟩ := Adele.height_add_bound K
  let C : ℝ := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right C₀ 1
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have h0_height : (0 : Adele K).height = 1 := by
    have hmc : (fun v : Place K => max 1 (v.moduleCharacter ((0 : Adele K) v))) = fun _ => 1 := by
      funext v
      change max 1 (v.moduleCharacter 0) = 1
      rw [map_zero]
      exact max_eq_left zero_le_one
    rw [Adele.height, hmc, finprod_one]
  refine ⟨C, hC1, fun {ι} s f => ?_⟩
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [h0_height]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.card_insert_of_notMem hat, pow_succ',
      Finset.prod_insert hat]
    have hadd : (f a + ∑ i ∈ t, f i).height ≤ C * (f a).height * (∑ i ∈ t, f i).height := by
      have h1 := hbd₀ (f a) (∑ i ∈ t, f i)
      have hleC : C₀ ≤ C := le_max_left C₀ 1
      have h2 : C₀ * ((f a).height * (∑ i ∈ t, f i).height) ≤
          C * (f a).height * (∑ i ∈ t, f i).height := by
        rw [mul_assoc C]
        exact mul_le_mul_of_nonneg_right hleC
          (mul_nonneg (Adele.height_pos _).le (Adele.height_pos _).le)
      exact h1.trans h2
    calc (f a + ∑ i ∈ t, f i).height
        ≤ (C * (f a).height) * (∑ i ∈ t, f i).height := by linarith [hadd]
      _ ≤ (C * (f a).height) * (C ^ t.card * ∏ i ∈ t, (f i).height) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg hC0 (Adele.height_pos _).le)
      _ = (C * C ^ t.card) * ((f a).height * ∏ i ∈ t, (f i).height) := by ring

/-- Uniform inverse-action height bound: for every `n : ℕ` and number field `K`, there exists
`A ≥ 1` such that `(y j).height ≤ A * adelicGLHeight g * ∏ i, (rowScaleRight 1 g y i).height`
for all `g : AdelicGL n K`, `y : Fin n → Adele K`, and `j : Fin n`. -/
theorem exists_adele_height_rowScaleRight_inv_bound (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (g : AdelicGL n K) (y : Fin n → Adele K) (j : Fin n),
      (y j).height ≤ A * adelicGLHeight g * ∏ i : Fin n, (rowScaleRight 1 g y i).height := by
  obtain ⟨C, hC1, hsum_bd⟩ := exists_adele_height_sum_bound K
  refine ⟨C ^ n, one_le_pow₀ hC1, fun g y j => ?_⟩
  let z : Fin n → Adele K := rowScaleRight 1 g y
  have hz_eq : y = z ᵥ* (g⁻¹ : AdelicGL n K).val := by
    have h1 : z = y ᵥ* g.val := by
      funext k
      simp [z, rowScaleRight, map_one, one_mul]
    rw [h1, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  have hyj : y j = ∑ i : Fin n, z i * (g⁻¹ : AdelicGL n K).val i j := by
    rw [hz_eq]
    rfl
  rw [hyj]
  have h1 := hsum_bd (Finset.univ : Finset (Fin n))
    (fun i : Fin n => z i * (g⁻¹ : AdelicGL n K).val i j)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have hprod_mul :
      (∏ i : Fin n, (z i * (g⁻¹ : AdelicGL n K).val i j).height) ≤
        (∏ i : Fin n, (z i).height) *
          (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (Adele.height_pos _).le)
      fun i _ => Adele.height_mul (z i) ((g⁻¹ : AdelicGL n K).val i j)
  have hcol_le :
      (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height) ≤ adelicGLHeight g := by
    have hmat :
        (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height) ≤
          adelicMatrixEntryHeight (g⁻¹ : AdelicGL n K).val := by
      unfold adelicMatrixEntryHeight
      rw [Finset.prod_comm]
      let f (k : Fin n) := ∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i k).height
      have hf (k : Fin n) : 1 ≤ f k :=
        Finset.one_le_prod₀ (fun i _ => Adele.one_le_height _)
      simpa only [max_eq_left (hf _), f] using Finset.le_prod_max_one (Finset.mem_univ j) f
    exact hmat.trans (le_max_right _ _)
  have hC_nn : 0 ≤ C ^ n := pow_nonneg (le_trans zero_le_one hC1) n
  have hz_nn : 0 ≤ ∏ i : Fin n, (z i).height :=
    Finset.prod_nonneg fun i _ => (Adele.height_pos _).le
  calc (∑ i : Fin n, z i * (g⁻¹ : AdelicGL n K).val i j).height
      ≤ C ^ n * ∏ i : Fin n, (z i * (g⁻¹ : AdelicGL n K).val i j).height := h1
    _ ≤ C ^ n * ((∏ i : Fin n, (z i).height) *
          (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height)) :=
        mul_le_mul_of_nonneg_left hprod_mul hC_nn
    _ ≤ C ^ n * ((∏ i : Fin n, (z i).height) * adelicGLHeight g) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcol_le hz_nn) hC_nn
    _ = C ^ n * adelicGLHeight g * ∏ i : Fin n, (z i).height := by ring

/-- Uniform Schwartz–Bruhat rapid-decay bound across all `g : AdelicGL n K`:
for every `Φ ∈ SchwartzBruhat (Fin n) K` and `k : ℕ`, there exists `C ≥ 0` such that
`(∏ j, (y j).height ^ k) * ‖Φ (rowScaleRight 1 g y)‖ ≤ C * (adelicGLHeight g) ^ (n * k)`
for all `g : AdelicGL n K` and `y : Fin n → Adele K`. -/
theorem schwartzBruhat_rowScaleRight_uniform_height_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (k : ℕ) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (y : Fin n → Adele K),
      (∏ j : Fin n, (y j).height ^ k) * ‖Φ (rowScaleRight 1 g y)‖ ≤
        C * (adelicGLHeight g) ^ (n * k) := by
  obtain ⟨A, hA1, hinv_bd⟩ := exists_adele_height_rowScaleRight_inv_bound n K
  obtain ⟨C₀, hC₀_nn, hΦ_bd⟩ := schwartzBruhat_heightBound (n * k) hΦ
  have hA_nn : 0 ≤ A := le_trans zero_le_one hA1
  refine ⟨C₀ * A ^ (n * k), mul_nonneg hC₀_nn (pow_nonneg hA_nn _), fun g y => ?_⟩
  let z : Fin n → Adele K := rowScaleRight 1 g y
  have hprod_y :
      (∏ j : Fin n, (y j).height) ≤
        (A * adelicGLHeight g) ^ n * (∏ i : Fin n, (z i).height) ^ n := by
    calc (∏ j : Fin n, (y j).height)
        ≤ ∏ _j : Fin n, (A * adelicGLHeight g * ∏ i : Fin n, (z i).height) :=
          Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => (Adele.height_pos (y j)).le)
            (fun j _ => hinv_bd g y j)
      _ = (A * adelicGLHeight g * ∏ i : Fin n, (z i).height) ^ n := by
          simp [Finset.prod_const]
      _ = (A * adelicGLHeight g) ^ n * (∏ i : Fin n, (z i).height) ^ n := mul_pow _ _ n
  have hpow_k :
      (∏ j : Fin n, (y j).height ^ k) ≤
        (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
          ∏ i : Fin n, (z i).height ^ (n * k) := by
    have h1 : (∏ j : Fin n, (y j).height ^ k) = (∏ j : Fin n, (y j).height) ^ k :=
      Finset.prod_pow Finset.univ k (fun j : Fin n => (y j).height)
    have h2 : (∏ i : Fin n, (z i).height) ^ (n * k) = ∏ i : Fin n, (z i).height ^ (n * k) :=
      (Finset.prod_pow Finset.univ (n * k) (fun i : Fin n => (z i).height)).symm
    rw [h1]
    calc (∏ j : Fin n, (y j).height) ^ k
        ≤ ((A * adelicGLHeight g) ^ n * (∏ i : Fin n, (z i).height) ^ n) ^ k :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => (Adele.height_pos _).le) hprod_y k
      _ = (A * adelicGLHeight g) ^ (n * k) * (∏ i : Fin n, (z i).height) ^ (n * k) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
            ∏ i : Fin n, (z i).height ^ (n * k) := by
          rw [mul_pow, h2]
  calc (∏ j : Fin n, (y j).height ^ k) * ‖Φ z‖
      ≤ ((A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
          ∏ i : Fin n, (z i).height ^ (n * k)) * ‖Φ z‖ :=
        mul_le_mul_of_nonneg_right hpow_k (norm_nonneg _)
    _ = (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
          ((∏ i : Fin n, (z i).height ^ (n * k)) * ‖Φ z‖) := by ring
    _ ≤ (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) * C₀ :=
        mul_le_mul_of_nonneg_left (hΦ_bd z)
          (mul_nonneg (pow_nonneg hA_nn _) (pow_nonneg (adelicGLHeight_pos g).le _))
    _ = (C₀ * A ^ (n * k)) * (adelicGLHeight g) ^ (n * k) := by ring

/-- Small-idele geometry-of-numbers lattice-sum bound for `Adele.decay`:
there exists `K₁ ≥ 0` such that for every idele `t ∈ 𝔸_K^×` with `|t|_{𝔸_K} ≤ 1`,
`∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤ K₁ · |t|_{𝔸_K}⁻¹`. -/

theorem tsum_adele_decay_idele_small_le (K : Type*) [Field K] [NumberField K] :
    ∃ K₁ ≥ 0, ∀ t : Idele K, Idele.moduleCharacter t ≤ 1 →
      (Summable fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) ∧
      (∑' β : K, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤
        K₁ * (Idele.moduleCharacter t)⁻¹ := by
  let v₀ : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  let U_open (v : Place K) : Set v.Completion :=
    if v.IsInf then Metric.ball (0 : v.Completion) (1 / 2) else (v.subring : Set v.Completion)
  let U_comp (v : Place K) : Set v.Completion :=
    if v.IsInf then Metric.closedBall (0 : v.Completion) (1 / 2) else (v.subring : Set v.Completion)
  let B₀ : Set (Adele K) := Adele.pi U_open
  let B_bar : Set (Adele K) := Adele.pi U_comp
  have hB_open : IsOpen B₀ := by
    refine Adele.isOpen_pi (fun v => ?_) ?_
    · dsimp only [U_open]
      split_ifs
      · exact Metric.isOpen_ball
      · exact Place.isOpen_subring v
    · filter_upwards [Place.eventually_not_isInf (K := K)] with v hv
      simp [U_open, hv]
  have hB_bar_comp : IsCompact B_bar := by
    refine Adele.isCompact_pi (fun v => ?_) ?_
    · dsimp only [U_comp]
      split_ifs with hv
      · exact isCompact_closedBall 0 (1 / 2)
      · exact Place.isCompact_subring v hv
    · filter_upwards [Place.eventually_not_isInf (K := K)] with v hv
      simp [U_comp, hv]
  have hB_sub : B₀ ⊆ B_bar := by
    intro y hy
    rw [Adele.mem_pi] at hy ⊢
    intro v
    specialize hy v
    dsimp only [U_open, U_comp] at hy ⊢
    split_ifs at hy ⊢
    · exact Metric.ball_subset_closedBall hy
    · exact hy
  have h0_mem : (0 : Adele K) ∈ B₀ := by
    rw [Adele.mem_pi]
    intro v
    dsimp only [U_open]
    split_ifs
    · exact Metric.mem_ball_self (by norm_num)
    · exact v.subring.zero_mem
  have hμ_pos : 0 < (Adele.dx K) B₀ :=
    hB_open.measure_pos (Adele.dx K) ⟨0, h0_mem⟩
  have hμ_lt_top : (Adele.dx K) B₀ < ⊤ :=
    lt_of_le_of_lt (measure_mono hB_sub) hB_bar_comp.measure_lt_top
  have hvol_pos : 0 < (Adele.dx K).real B₀ :=
    ENNReal.toReal_pos hμ_pos.ne' hμ_lt_top.ne
  have hy_height : ∀ y ∈ B₀, y.height = 1 := by
    intro y hy
    rw [Adele.mem_pi] at hy
    have hmc_one : ∀ v : Place K, max 1 (v.moduleCharacter (y v)) = 1 := by
      intro v
      apply max_eq_left
      apply Place.mc_le_one v
      have hyv := hy v
      dsimp only [U_open] at hyv
      by_cases hinf : v.IsInf
      · simp only [hinf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at hyv
        linarith
      · cases v with
        | inf w => exact absurd (Place.isInf_inf w) hinf
        | fin w =>
          simp only [Place.not_isInf_fin, ↓reduceIte] at hyv
          exact (Place.mem_subring_fin w _).mp hyv
    simp [Adele.height, hmc_one]
  obtain ⟨C_dec, hC_dec_nn, hdec_bd⟩ := Adele.decay_add_bound K
  let C₁ : ℝ := max C_dec 1
  have hdec_lower : ∀ (x : Adele K), ∀ y ∈ B₀, x.decay ≤ C₁ ^ 3 * (x + y).decay := by
    intro x y hy
    have h1 := hdec_bd (x + y) (-y)
    rw [add_neg_cancel_right, Adele.height_neg, hy_height y hy, mul_one] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hC_dec_nn (le_max_left _ _) 3) (Adele.decay_nonneg _))
  let I_dec : ℝ := ∫ z : Adele K, z.decay ∂Adele.dx K
  have hI_dec_nn : 0 ≤ I_dec :=
    integral_nonneg fun z => Adele.decay_nonneg z
  let K₁ : ℝ := (C₁ ^ 3 * I_dec) / (Adele.dx K).real B₀
  have hU_open_meas_and_lt_top : ∀ v : Place K,
      IsOpen (U_open v) ∧ v.dx (U_open v) < ⊤ := by
    intro v
    dsimp only [U_open]
    split_ifs with hinf
    · exact ⟨Metric.isOpen_ball,
        lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
          (isCompact_closedBall (0 : v.Completion) (1 / 2)).measure_lt_top⟩
    · exact ⟨Place.isOpen_subring v, (Place.isCompact_subring v hinf).measure_lt_top⟩
  have hB₀_prod_vol :
      Integrable (B₀.indicator fun _ : Adele K => (1 : ℝ)) (Adele.dx K) ∧
        (∫ x, B₀.indicator (fun _ => (1 : ℝ)) x ∂Adele.dx K) =
          ∏ᶠ v : Place K, ∫ y, (U_open v).indicator (fun _ => (1 : ℝ)) y ∂v.dx := by
    let f (v : Place K) : v.Completion → ℝ := (U_open v).indicator fun _ => 1
    have hf_int : ∀ v : Place K, Integrable (f v) v.dx := fun v =>
      (integrableOn_const (hU_open_meas_and_lt_top v).2.ne).integrable_indicator
        (hU_open_meas_and_lt_top v).1.measurableSet
    have he : ∀ᶠ v : Place K in cofinite,
        MeasurableSet (v.subring : Set v.Completion) ∧
          v.dx (v.subring : Set v.Completion) = 1 ∧
          f v = (v.subring : Set v.Completion).indicator fun _ => 1 := by
      filter_upwards [Place.eventually_not_isInf (K := K),
        Place.eventually_dx_subring (K := K)] with v hv hdx
      refine ⟨(Place.isOpen_subring v).measurableSet, hdx, ?_⟩
      dsimp only [f, U_open]
      simp [hv]
    obtain ⟨hF_int, hF_val, -⟩ := (Adele.projective K).integral_basic f hf_int he
    have hF_eq : (fun x : Adele K => ∏ᶠ v : Place K, f v (x v)) =
        B₀.indicator fun _ => (1 : ℝ) := by
      funext x
      have hx_fin : Function.HasFiniteMulSupport (fun v : Place K => f v (x v)) := by
        filter_upwards [he, Adele.eventually_mem x] with v ⟨_, _, hfv⟩ hxv
        change f v (x v) = 1
        rw [hfv]
        exact Set.indicator_of_mem hxv _
      by_cases hx : x ∈ B₀
      · rw [Set.indicator_of_mem hx]
        have hx' := hx
        rw [Adele.mem_pi] at hx'
        have hall : ∀ v : Place K, f v (x v) = 1 := fun v =>
          Set.indicator_of_mem (hx' v) _
        simp [hall]
      · rw [Set.indicator_of_notMem hx]
        have hex : ∃ v : Place K, x v ∉ U_open v := by
          contrapose! hx
          rw [Adele.mem_pi]
          exact hx
        obtain ⟨v₁, hv₁⟩ := hex
        exact finprod_eq_zero (f := fun v => f v (x v)) v₁
          (Set.indicator_of_notMem hv₁ _) hx_fin
    rw [hF_eq] at hF_int hF_val
    exact ⟨hF_int, hF_val⟩
  refine ⟨K₁, div_nonneg (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) 3)
    hI_dec_nn) hvol_pos.le, fun t ht_le1 => ?_⟩
  have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
  let deg₀ : ℕ := (Place.inf v₀).deg
  have hdeg₀_pos : 0 < deg₀ := Place.deg_pos (Place.inf v₀)
  have hdeg₀_real_pos : 0 < (deg₀ : ℝ) := Nat.cast_pos.mpr hdeg₀_pos
  let r : ℝ := (Idele.moduleCharacter t) ^ ((deg₀ : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht_pos _
  have hr_le1 : r ≤ 1 := Real.rpow_le_one ht_pos.le ht_le1 (inv_nonneg.mpr hdeg₀_real_pos.le)
  have hr_pow : r ^ deg₀ = Idele.moduleCharacter t := by
    rw [← Real.rpow_natCast r deg₀, ← Real.rpow_mul ht_pos.le,
      inv_mul_cancel₀ hdeg₀_real_pos.ne', Real.rpow_one]
  let a_unit : (Place.inf v₀).Completionˣ :=
    Units.map (algebraMap ℝ (Place.inf v₀).Completion).toMonoidHom (Units.mk0 r hr_pos.ne')
  have ha_val : (a_unit : (Place.inf v₀).Completion) =
      algebraMap ℝ (Place.inf v₀).Completion r := rfl
  have ha_norm : ‖(a_unit : (Place.inf v₀).Completion)‖ = r := by
    rw [ha_val, norm_algebraMap', Real.norm_of_nonneg hr_pos.le]
  have ha_mc : (Place.inf v₀).moduleCharacter (a_unit : (Place.inf v₀).Completion) =
      Idele.moduleCharacter t := by
    rw [Place.moduleCharacter_def, ha_norm, hr_pow]
  let U_t (v : Place K) : Set v.Completion :=
    if h : v = Place.inf v₀ then
      (h ▸ a_unit : v.Completionˣ) • U_open v
    else U_open v
  let B_t : Set (Adele K) := Adele.pi U_t
  have hUt_v₀ : U_t (Place.inf v₀) = a_unit • U_open (Place.inf v₀) := by
    simp [U_t]
  have hUt_img_v₀ : U_t (Place.inf v₀) =
      Homeomorph.mulLeft₀ _ a_unit.ne_zero '' U_open (Place.inf v₀) := by
    rw [hUt_v₀]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  have hUt_sub : ∀ v : Place K, U_t v ⊆ U_open v := by
    intro v
    by_cases hv : v = Place.inf v₀
    · subst hv
      rw [hUt_v₀]
      rintro _ ⟨y, hy, rfl⟩
      dsimp only [U_open] at hy ⊢
      simp only [Place.isInf_inf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at hy ⊢
      change ‖(a_unit : (Place.inf v₀).Completion) * y‖ < 1 / 2
      rw [norm_mul, ha_norm]
      calc r * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hr_le1 (norm_nonneg y)
        _ = ‖y‖ := one_mul _
        _ < 1 / 2 := hy
    · simp [U_t, hv]
  have hBt_sub : B_t ⊆ B₀ := by
    intro y hy
    rw [Adele.mem_pi] at hy ⊢
    exact fun v => hUt_sub v (hy v)
  have hBt_open : IsOpen B_t := by
    refine Adele.isOpen_pi (fun v => ?_) ?_
    · by_cases hv : v = Place.inf v₀
      · subst hv
        rw [hUt_img_v₀]
        exact (Homeomorph.mulLeft₀ _ a_unit.ne_zero).isOpenMap _ (hU_open_meas_and_lt_top _).1
      · simp only [U_t, hv, ↓reduceDIte]
        exact (hU_open_meas_and_lt_top v).1
    · filter_upwards [Place.eventually_not_isInf (K := K)] with v hv
      have hne : v ≠ Place.inf v₀ := fun h => hv (h ▸ Place.isInf_inf v₀)
      simp [U_t, U_open, hne, hv]
  have hBt_vol : (Adele.dx K).real B_t = Idele.moduleCharacter t * (Adele.dx K).real B₀ := by
    let g (v : Place K) : v.Completion → ℝ := (U_t v).indicator fun _ => 1
    have hUt_open_fin : ∀ v : Place K, IsOpen (U_t v) ∧ v.dx (U_t v) < ⊤ := by
      intro v
      refine ⟨?_, lt_of_le_of_lt (measure_mono (hUt_sub v)) (hU_open_meas_and_lt_top v).2⟩
      by_cases hv : v = Place.inf v₀
      · subst hv
        rw [hUt_img_v₀]
        exact (Homeomorph.mulLeft₀ _ a_unit.ne_zero).isOpenMap _ (hU_open_meas_and_lt_top _).1
      · simp only [U_t, hv, ↓reduceDIte]
        exact (hU_open_meas_and_lt_top v).1
    have hg_int : ∀ v : Place K, Integrable (g v) v.dx := fun v =>
      (integrableOn_const (hUt_open_fin v).2.ne).integrable_indicator
        (hUt_open_fin v).1.measurableSet
    have he : ∀ᶠ v : Place K in cofinite,
        MeasurableSet (v.subring : Set v.Completion) ∧
          v.dx (v.subring : Set v.Completion) = 1 ∧
          g v = (v.subring : Set v.Completion).indicator fun _ => 1 := by
      filter_upwards [Place.eventually_not_isInf (K := K),
        Place.eventually_dx_subring (K := K)] with v hv hdx
      have hne : v ≠ Place.inf v₀ := fun h => hv (h ▸ Place.isInf_inf v₀)
      refine ⟨(Place.isOpen_subring v).measurableSet, hdx, ?_⟩
      dsimp only [g, U_t, U_open]
      simp [hne, hv]
    obtain ⟨_, hG_val, -⟩ := (Adele.projective K).integral_basic g hg_int he
    have hG_eq : (fun x : Adele K => ∏ᶠ v : Place K, g v (x v)) =
        B_t.indicator fun _ => (1 : ℝ) := by
      funext x
      have hx_fin : Function.HasFiniteMulSupport (fun v : Place K => g v (x v)) := by
        filter_upwards [he, Adele.eventually_mem x] with v ⟨_, _, hgv⟩ hxv
        change g v (x v) = 1
        rw [hgv]
        exact Set.indicator_of_mem hxv _
      by_cases hx : x ∈ B_t
      · rw [Set.indicator_of_mem hx]
        have hx' := hx
        rw [Adele.mem_pi] at hx'
        have hall : ∀ v : Place K, g v (x v) = 1 := fun v =>
          Set.indicator_of_mem (hx' v) _
        simp [hall]
      · rw [Set.indicator_of_notMem hx]
        have hex : ∃ v : Place K, x v ∉ U_t v := by
          contrapose! hx
          rw [Adele.mem_pi]
          exact hx
        obtain ⟨v₁, hv₁⟩ := hex
        exact finprod_eq_zero (f := fun v => g v (x v)) v₁
          (Set.indicator_of_notMem hv₁ _) hx_fin
    rw [hG_eq] at hG_val
    have hBt_int_eq : (∫ x, B_t.indicator (fun _ => (1 : ℝ)) x ∂Adele.dx K) =
        (Adele.dx K).real B_t := by
      rw [integral_indicator hBt_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    have hB₀_int_eq : (∫ x, B₀.indicator (fun _ => (1 : ℝ)) x ∂Adele.dx K) =
        (Adele.dx K).real B₀ := by
      rw [integral_indicator hB_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    let f₀ (v : Place K) : ℝ := ∫ y, (U_open v).indicator (fun _ => (1 : ℝ)) y ∂v.dx
    let m (v : Place K) : ℝ := if v = Place.inf v₀ then Idele.moduleCharacter t else 1
    have hfactor : ∀ v : Place K, (∫ y, g v y ∂v.dx) = m v * f₀ v := by
      intro v
      by_cases hv : v = Place.inf v₀
      · subst hv
        have hm_eq : m (Place.inf v₀) = Idele.moduleCharacter t := by simp [m]
        have hg_int_v₀ :
            (∫ y, g (Place.inf v₀) y ∂(Place.inf v₀).dx) =
              ((Place.inf v₀).dx (a_unit • U_open (Place.inf v₀))).toReal := by
          dsimp only [g]
          rw [integral_indicator (hUt_open_fin (Place.inf v₀)).1.measurableSet,
            setIntegral_const, smul_eq_mul, mul_one, Measure.real, hUt_v₀]
        have hf₀_int_v₀ :
            f₀ (Place.inf v₀) = ((Place.inf v₀).dx (U_open (Place.inf v₀))).toReal := by
          dsimp only [f₀]
          rw [integral_indicator (hU_open_meas_and_lt_top (Place.inf v₀)).1.measurableSet,
            setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        rw [hg_int_v₀, hm_eq, hf₀_int_v₀, Place.dx_smul, ha_mc, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal ht_pos.le]
      · dsimp only [g, f₀, m]
        simp [U_t, hv]
    have hm_fin : Function.HasFiniteMulSupport m := by
      refine (Set.finite_singleton (Place.inf v₀)).subset ?_
      intro v hv
      rw [Function.mem_mulSupport] at hv
      exact Set.mem_singleton_iff.mpr (by
        by_contra hne
        exact hv (by simp [m, hne]))
    have hf₀_fin : Function.HasFiniteMulSupport f₀ := by
      filter_upwards [Place.eventually_not_isInf (K := K),
        Place.eventually_dx_subring (K := K)] with v hv hdx
      change f₀ v = 1
      dsimp only [f₀, U_open]
      simp [hv, integral_indicator (Place.isOpen_subring v).measurableSet, Measure.real, hdx]
    rw [← hBt_int_eq, hG_val]
    simp_rw [hfactor]
    rw [finprod_mul_distrib hm_fin hf₀_fin, ← hB₀_prod_vol.2, hB₀_int_eq]
    have hm_prod : (∏ᶠ v : Place K, m v) = Idele.moduleCharacter t := by
      rw [finprod_eq_single m (Place.inf v₀)]
      · simp [m]
      · intro v hv
        simp [m, hv]
    rw [hm_prod]
  have hBt_vol_pos : 0 < (Adele.dx K).real B_t := by
    rw [hBt_vol]
    exact mul_pos ht_pos hvol_pos
  let U_tr (β : K) : Set (Adele K) :=
    (fun y => Idele.toAdele t * algebraMap K (Adele K) β + y) '' B_t
  have hU_pre : ∀ β : K, U_tr β =
      (fun z => -(Idele.toAdele t * algebraMap K (Adele K) β) + z) ⁻¹' B_t := by
    intro β
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      refine ⟨-(Idele.toAdele t * algebraMap K (Adele K) β) + z, hz, ?_⟩
      abel_nf
  have hU_meas : ∀ β : K, MeasurableSet (U_tr β) := fun β => by
    rw [hU_pre β]
    exact hBt_open.measurableSet.preimage (continuous_const.add continuous_id).measurable
  have hU_vol : ∀ β : K, (Adele.dx K).real (U_tr β) = (Adele.dx K).real B_t := by
    intro β
    rw [hU_pre β, Measure.real, Measure.real,
      measure_preimage_add (Adele.dx K) (-(Idele.toAdele t * algebraMap K (Adele K) β)) B_t]
  have hU_disj : Pairwise (fun β₁ β₂ : K => Disjoint (U_tr β₁) (U_tr β₂)) := by
    intro β₁ β₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases hz₁ with ⟨y₁, hy₁, rfl⟩
    rcases hz₂ with ⟨y₂, hy₂, heq⟩
    let δ : K := β₁ - β₂
    have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne
    let δu : Kˣ := Units.mk0 δ hδ_ne
    let w : Idele K := t * Idele.diag δu
    have hw_mod : Idele.moduleCharacter w = Idele.moduleCharacter t := by
      rw [map_mul, Idele.moduleCharacter_diag, mul_one]
    have hw_adele : Idele.toAdele w = y₂ - y₁ := by
      have h1 : Idele.toAdele w = Idele.toAdele t * algebraMap K (Adele K) δ := by
        simp [w, map_mul, Idele.toAdele_diag, δu]
      rw [h1]
      dsimp only [δ]
      rw [map_sub, mul_sub]
      exact eq_sub_of_add_eq' (by linear_combination -heq)
    have hmc_v₀ : (Place.inf v₀).moduleCharacter ((w (Place.inf v₀) :
        (Place.inf v₀).Completionˣ) : (Place.inf v₀).Completion) <
        Idele.moduleCharacter t := by
      have hw_val : ((w (Place.inf v₀) : (Place.inf v₀).Completionˣ) :
          (Place.inf v₀).Completion) = y₂ (Place.inf v₀) - y₁ (Place.inf v₀) := by
        change (Idele.toAdele w) (Place.inf v₀) = _
        rw [hw_adele]
        rfl
      have hy_norm : ∀ y ∈ B_t, ‖y (Place.inf v₀)‖ < r / 2 := by
        intro y hy
        have hy' := hy
        rw [Adele.mem_pi] at hy'
        have hyv := hy' (Place.inf v₀)
        rw [hUt_v₀] at hyv
        rcases hyv with ⟨u, hu, hEq⟩
        dsimp only [U_open] at hu
        simp only [Place.isInf_inf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at hu
        rw [← hEq]
        change ‖(a_unit : (Place.inf v₀).Completion) * u‖ < r / 2
        rw [norm_mul, ha_norm]
        nlinarith [hr_pos]
      have hdiff_lt : ‖y₂ (Place.inf v₀) - y₁ (Place.inf v₀)‖ < r := by
        calc ‖y₂ (Place.inf v₀) - y₁ (Place.inf v₀)‖
            ≤ ‖y₂ (Place.inf v₀)‖ + ‖y₁ (Place.inf v₀)‖ := norm_sub_le _ _
          _ < r / 2 + r / 2 := add_lt_add (hy_norm y₂ hy₂) (hy_norm y₁ hy₁)
          _ = r := add_halves r
      rw [hw_val, Place.moduleCharacter_def, ← hr_pow]
      exact pow_lt_pow_left₀ hdiff_lt (norm_nonneg _) hdeg₀_pos.ne'
    have hmc_le1 : ∀ v : Place K, v ≠ Place.inf v₀ →
        v.moduleCharacter ((w v : v.Completionˣ) : v.Completion) ≤ 1 := by
      intro v _hv_ne
      have hw_val : ((w v : v.Completionˣ) : v.Completion) = y₂ v - y₁ v := by
        change (Idele.toAdele w) v = _
        rw [hw_adele]
        rfl
      rw [hw_val]
      apply Place.mc_le_one v
      have hy₁' := hBt_sub hy₁
      have hy₂' := hBt_sub hy₂
      rw [Adele.mem_pi] at hy₁' hy₂'
      have hy₁v := hy₁' v
      have hy₂v := hy₂' v
      dsimp only [U_open] at hy₁v hy₂v
      by_cases hinf : v.IsInf
      · simp only [hinf, ↓reduceIte, Metric.mem_ball, dist_zero_right] at hy₁v hy₂v
        calc ‖y₂ v - y₁ v‖ ≤ ‖y₂ v‖ + ‖y₁ v‖ := norm_sub_le _ _
          _ ≤ 1 := by linarith
      · cases v with
        | inf w' => exact absurd (Place.isInf_inf w') hinf
        | fin w' =>
          simp only [Place.not_isInf_fin, ↓reduceIte] at hy₁v hy₂v
          exact (Place.mem_subring_fin w' _).mp ((Place.fin w').subring.sub_mem hy₂v hy₁v)
    have hfin_w := Idele.finite_moduleCharacter w
    let S : Finset (Place K) := insert (Place.inf v₀) hfin_w.toFinset
    have hw_sub : Function.mulSupport
        (fun v : Place K => v.moduleCharacter ((w v : v.Completionˣ) : v.Completion)) ⊆
          (S : Set (Place K)) :=
      fun v hv => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin_w.mem_toFinset.mpr hv))
    have hprod_lt : Idele.moduleCharacter w < Idele.moduleCharacter t := by
      rw [Idele.moduleCharacter_def w, finprod_eq_prod_of_mulSupport_subset _ hw_sub,
        ← Finset.mul_prod_erase S _ (Finset.mem_insert_self (Place.inf v₀) _)]
      have hrest_le1 :
          (∏ v ∈ S.erase (Place.inf v₀),
            v.moduleCharacter ((w v : v.Completionˣ) : v.Completion)) ≤ 1 :=
        Finset.prod_le_one₀ (s := S.erase (Place.inf v₀))
          (fun v _ => Place.moduleCharacter_nonneg v _)
          fun v hv => hmc_le1 v (Finset.ne_of_mem_erase hv)
      calc (Place.inf v₀).moduleCharacter ((w (Place.inf v₀) :
              (Place.inf v₀).Completionˣ) : (Place.inf v₀).Completion) *
            (∏ v ∈ S.erase (Place.inf v₀),
              v.moduleCharacter ((w v : v.Completionˣ) : v.Completion))
          ≤ (Place.inf v₀).moduleCharacter ((w (Place.inf v₀) :
              (Place.inf v₀).Completionˣ) : (Place.inf v₀).Completion) * 1 :=
            mul_le_mul_of_nonneg_left hrest_le1 (Place.moduleCharacter_nonneg _ _)
        _ = (Place.inf v₀).moduleCharacter ((w (Place.inf v₀) :
              (Place.inf v₀).Completionˣ) : (Place.inf v₀).Completion) := mul_one _
        _ < Idele.moduleCharacter t := hmc_v₀
    exact (ne_of_lt hprod_lt) hw_mod
  have hfin_sum : ∀ F : Finset K,
      (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤
        K₁ * (Idele.moduleCharacter t)⁻¹ := by
    intro F
    have hstep : ∀ β ∈ F,
        (Adele.dx K).real B_t * (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤
          C₁ ^ 3 * ∫ z in U_tr β, z.decay ∂Adele.dx K := by
      intro β _
      have hpt : ∀ z ∈ U_tr β,
          (Idele.toAdele t * algebraMap K (Adele K) β).decay ≤ C₁ ^ 3 * z.decay := by
        rintro z ⟨y, hy, rfl⟩
        exact hdec_lower _ y (hBt_sub hy)
      have hint_U : IntegrableOn Adele.decay (U_tr β) (Adele.dx K) :=
        (Adele.integrable_decay (K := K)).integrableOn
      have hconst_int : IntegrableOn
          (fun _ : Adele K => (Idele.toAdele t * algebraMap K (Adele K) β).decay)
          (U_tr β) (Adele.dx K) := by
        refine integrableOn_const ?_
        have hlt : (Adele.dx K) (U_tr β) < ⊤ := by
          rw [hU_pre β, measure_preimage_add]
          exact lt_of_le_of_lt (measure_mono hBt_sub) hμ_lt_top
        exact hlt.ne
      have hint_le := setIntegral_mono_on hconst_int (hint_U.const_mul (C₁ ^ 3))
        (hU_meas β) hpt
      rw [setIntegral_const, smul_eq_mul, hU_vol β, integral_const_mul] at hint_le
      exact hint_le
    have hsum_U :
        (∑ β ∈ F, ∫ z in U_tr β, z.decay ∂Adele.dx K) ≤ I_dec := by
      rw [← integral_biUnion_finset F (fun β _ => hU_meas β)
        (fun β₁ _ β₂ _ hne => hU_disj hne)
        (fun β _ => (Adele.integrable_decay (K := K)).integrableOn)]
      exact setIntegral_le_integral (Adele.integrable_decay (K := K))
        (.of_forall fun z => Adele.decay_nonneg z)
    have hmul_sum :
        (Adele.dx K).real B_t *
          (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay) ≤
          C₁ ^ 3 * I_dec := by
      rw [Finset.mul_sum]
      calc (∑ β ∈ F, (Adele.dx K).real B_t *
              (Idele.toAdele t * algebraMap K (Adele K) β).decay)
          ≤ ∑ β ∈ F, C₁ ^ 3 * ∫ z in U_tr β, z.decay ∂Adele.dx K :=
            Finset.sum_le_sum hstep
        _ = C₁ ^ 3 * ∑ β ∈ F, ∫ z in U_tr β, z.decay ∂Adele.dx K :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C₁ ^ 3 * I_dec :=
            mul_le_mul_of_nonneg_left hsum_U
              (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) 3)
    have hdiv := (le_div_iff₀' hBt_vol_pos).mpr hmul_sum
    calc (∑ β ∈ F, (Idele.toAdele t * algebraMap K (Adele K) β).decay)
        ≤ (C₁ ^ 3 * I_dec) / (Adele.dx K).real B_t := hdiv
      _ = K₁ * (Idele.moduleCharacter t)⁻¹ := by
          rw [hBt_vol]
          dsimp only [K₁]
          ring
  have hsum : Summable (fun β : K => (Idele.toAdele t * algebraMap K (Adele K) β).decay) :=
    summable_of_sum_le (fun _ => Adele.decay_nonneg _) hfin_sum
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_sum⟩

theorem fin_pi_decay_finset_sum_le {K : Type*} [Field K] [NumberField K]
    {d : K → ℝ} (hd_nn : ∀ β : K, 0 ≤ d β) {B : ℝ} (hB_nn : 0 ≤ B)
    (hsum : Summable d) (htsum : (∑' β : K, d β) ≤ B) :
    ∀ (m : ℕ) (F : Finset (Fin m → K)),
      (∑ ξ ∈ F, ∏ i : Fin m, d (ξ i)) ≤ B ^ m := by
  intro m
  induction m with
  | zero =>
    intro F
    rw [pow_zero]
    have hcard : F.card ≤ 1 := le_trans (Finset.card_le_univ F) (by simp)
    calc ∑ ξ ∈ F, ∏ i : Fin 0, d (ξ i)
        = ∑ _ξ ∈ F, (1 : ℝ) := by simp
      _ = (F.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  | succ k ih =>
    intro F
    let S₀ : Finset K := F.image (fun ξ => ξ 0)
    let S_tail : Finset (Fin k → K) := F.image Fin.tail
    let emb : (K × (Fin k → K)) ↪ (Fin (k + 1) → K) :=
      ⟨fun p => Fin.cons p.1 p.2, fun p₁ p₂ h => Prod.ext
        (by simpa using congrFun h 0)
        (funext fun i => by simpa using congrFun h i.succ)⟩
    have hsub : F ⊆ (S₀ ×ˢ S_tail).map emb := by
      intro ξ hξ
      rw [Finset.mem_map]
      refine ⟨(ξ 0, Fin.tail ξ), Finset.mem_product.mpr ⟨?_, ?_⟩, Fin.cons_self_tail ξ⟩
      · exact Finset.mem_image_of_mem (fun η : Fin (k + 1) → K => η 0) hξ
      · exact Finset.mem_image_of_mem (Fin.tail : (Fin (k + 1) → K) → (Fin k → K)) hξ
    calc ∑ ξ ∈ F, ∏ i : Fin (k + 1), d (ξ i)
        ≤ ∑ ξ ∈ (S₀ ×ˢ S_tail).map emb, ∏ i : Fin (k + 1), d (ξ i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => hd_nn _
      _ = (∑ a ∈ S₀, d a) * (∑ η ∈ S_tail, ∏ i : Fin k, d (η i)) := by
          rw [Finset.sum_map, Finset.sum_product]
          have hcons : ∀ (a : K) (η : Fin k → K),
              (∏ i : Fin (k + 1), d (emb (a, η) i)) = d a * ∏ i : Fin k, d (η i) := by
            intro a η
            rw [Fin.prod_univ_succ]
            rfl
          simp_rw [hcons, ← Finset.mul_sum]
          rw [← Finset.sum_mul]
      _ ≤ B * B ^ k := by
          refine mul_le_mul ?_ (ih S_tail)
            (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hd_nn _) hB_nn
          exact le_trans (hsum.sum_le_tsum S₀ fun _ _ => hd_nn _) htsum
      _ = B ^ (k + 1) := (pow_succ' _ _).symm

end TruthMines.Core.NumberTheory.Automorphic.Global
