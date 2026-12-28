/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.MatrixHeightAndCounting

/-! # Matrix-uniform theta and Mellin estimates independent of the central character -/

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

/-- Uniform arithmetic polynomial height decay of a family of
genuine test functions. Membership in Schwartz--Bruhat is required
separately whenever Fourier inversion or holomorphy is used. -/
def UniformVectorHeightBound {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (P : Set ((Fin n → Adele K) → ℂ)) : Prop :=
  ∀ k : ℕ,∃ C≥0,∀ Φ∈P,∀ x,(∏ i,(x i).height^k)*‖Φ x‖≤C

theorem uniformVectorHeightBound_singleton {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n→Adele K)→ℂ} (hΦ : Φ∈SchwartzBruhat (Fin n) K) :
    UniformVectorHeightBound {Φ} := by
  intro k
  obtain ⟨C,hC,h⟩ := schwartzBruhat_heightBound k hΦ
  refine ⟨C,hC,?_⟩
  rintro Ψ hΨ x
  rcases Set.mem_singleton_iff.mp hΨ with rfl
  exact h x

theorem family_tsum_norm_rowScaleRight_ge_one_le {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (P : Set ((Fin n→Adele K)→ℂ)) (hP : UniformVectorHeightBound P) (M : ℕ) :
    ∃ C ≥ 0, ∀ Φ∈P,∀ (g : AdelicGL n K) (t : Idele K), 1 ≤ Idele.moduleCharacter t →
      (Summable fun ξ : {x : Fin n → K // x ≠ 0} =>
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ∧
      (∑' ξ : {x : Fin n → K // x ≠ 0},
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ≤
        C * (adelicGLHeight g) ^ (n * (M + 3)) * ((Idele.moduleCharacter t) ^ M)⁻¹ := by
  obtain ⟨C₀, hC₀_nn, hΦ_bd⟩ := family_rowScaleRight_uniform_height_bound P (M+3) (hP (n*(M+3)))
  obtain ⟨K₀, hK₀_nn, hdecay_bd⟩ := tsum_adele_decay_idele_le K
  refine ⟨C₀ * K₀ ^ n, mul_nonneg hC₀_nn (pow_nonneg hK₀_nn n), fun Φ hΦ g t ht => ?_⟩
  obtain ⟨hsum_d, htsum_d⟩ := hdecay_bd t ht
  let Ψ := fun y => Φ (rowScaleRight 1 g y)
  have hc : 0 ≤ C₀ * adelicGLHeight g ^ (n * (M + 3)) :=
    mul_nonneg hC₀_nn (pow_nonneg (adelicGLHeight_pos g).le _)
  obtain ⟨hs, hb⟩ := tsum_norm_diagonalRow_le_of_height Ψ M hc (hΦ_bd Φ hΦ g) t hsum_d htsum_d
  simp_rw [rowScaleRight_decomp t g]
  refine ⟨hs, hb.trans_eq ?_⟩
  ring

theorem tsum_norm_rowScaleRight_ge_one_le {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (M : ℕ) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (t : Idele K), 1 ≤ Idele.moduleCharacter t →
      (Summable fun ξ : {x : Fin n → K // x ≠ 0} =>
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ∧
      (∑' ξ : {x : Fin n → K // x ≠ 0},
        ‖Φ (rowScaleRight t g (diagVec (Fin n) K ξ.1))‖) ≤
        C * (adelicGLHeight g) ^ (n * (M + 3)) * ((Idele.moduleCharacter t) ^ M)⁻¹ := by
  obtain ⟨C,hC,h⟩ := family_tsum_norm_rowScaleRight_ge_one_le {Φ}
    (uniformVectorHeightBound_singleton hΦ) M
  exact ⟨C,hC,h Φ (mem_singleton _)⟩

/-- Uniform `mirabolicTheta` rapid decay for `1 ≤ |t|_{𝔸_K}` across all `g : AdelicGL n K`. The constant is uniform over every test in the set P. -/
theorem family_mirabolicTheta_uniform_rapid_decay_ge_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (P : Set ((Fin n→Adele K)→ℂ)) (hP : UniformVectorHeightBound P) (M : ℕ) :
    ∃ C ≥ 0, ∀ Φ∈P,∀ (g : AdelicGL n K) (t : Idele K), 1 ≤ Idele.moduleCharacter t →
      ‖mirabolicTheta Φ g t‖ ≤
        C * (adelicGLHeight g) ^ (n * (M + 3)) * ((Idele.moduleCharacter t) ^ M)⁻¹ := by
  obtain ⟨C, hC_nn, hbd⟩ := family_tsum_norm_rowScaleRight_ge_one_le P hP M
  refine ⟨C, hC_nn, fun Φ hΦ g t ht => ?_⟩
  obtain ⟨hsum, htsum⟩ := hbd Φ hΦ g t ht
  unfold mirabolicTheta
  exact (norm_tsum_le_tsum_norm hsum).trans htsum

/-- Uniform `mirabolicTheta` rapid decay for `1 ≤ |t|_{𝔸_K}` across all `g : AdelicGL n K`. -/
theorem mirabolicTheta_uniform_rapid_decay_ge_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (M : ℕ) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (t : Idele K), 1 ≤ Idele.moduleCharacter t →
      ‖mirabolicTheta Φ g t‖ ≤
        C * (adelicGLHeight g) ^ (n * (M + 3)) * ((Idele.moduleCharacter t) ^ M)⁻¹ := by
  obtain ⟨C,hC,h⟩ := family_mirabolicTheta_uniform_rapid_decay_ge_one {Φ}
    (uniformVectorHeightBound_singleton hΦ) M
  exact ⟨C,hC,h Φ (mem_singleton _)⟩

/-- Uniform rapid decay of `mirabolicCentered n (mirabolicTheta Ψ h) b u` on the entire half-space
`1 ≤ |u|_{𝔸_K}` across all `h : AdelicGL n K`. The constant is uniform over every test in the set P. -/
theorem family_mirabolicCentered_uniform_decay_ge_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (P : Set ((Fin n→Adele K)→ℂ)) (hP : UniformVectorHeightBound P)
    (b : Idele K) (M : ℕ) :
    ∃ C ≥ 0, ∀ Ψ∈P,∀ (h : AdelicGL n K) (u : Idele K), 1 ≤ Idele.moduleCharacter u →
      ‖mirabolicCentered n (mirabolicTheta Ψ h) b u‖ ≤
        C * (adelicGLHeight h) ^ (n * (M + 3)) * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
  let hb : ℝ := Idele.moduleCharacter b
  have hb_pos : 0 < hb := Idele.moduleCharacter_pos b
  let shift (k : ℕ) (Ψ : (Fin n→Adele K)→ℂ) :=
    fun x=>Ψ (rowScaleRight (b^k) 1 x)
  let T (k : ℕ) := shift k '' P
  have hT (k : ℕ) : UniformVectorHeightBound (T k) := by
    intro m
    obtain ⟨C,hC,h⟩ := family_rowScaleRight_uniform_height_bound P m (hP (n*m))
    let g := scalarAdelicGL n (b^k)
    refine ⟨C*(adelicGLHeight g)^(n*m),mul_nonneg hC (pow_nonneg (adelicGLHeight_pos g).le _),?_⟩
    rintro Ψ ⟨Φ,hΦ,rfl⟩ x
    have he : rowScaleRight 1 g x=rowScaleRight (b^k) 1 x := by
      simpa only [g,mul_one] using
        rowScaleRight_scalarAdelicGL_mul (1:Idele K) (b^k) (1:AdelicGL n K) x
    simpa only [shift,he] using h Φ hΦ g x
  choose C_shift hcs hbound using fun k => family_mirabolicTheta_uniform_rapid_decay_ge_one (T k) (hT k) M
  have hshift_bd (Ψ : (Fin n→Adele K)→ℂ) (hΨ : Ψ∈P)
      (k : ℕ) (g : AdelicGL n K) (u : Idele K) (hu : 1 ≤ Idele.moduleCharacter u) :
      ‖mirabolicTheta Ψ g (b^k*u)‖ ≤ C_shift k * (adelicGLHeight g) ^ (n*(M+3)) *
        ((Idele.moduleCharacter u)^M)⁻¹ := by
    have hθ : mirabolicTheta Ψ g (b^k*u) = mirabolicTheta (shift k Ψ) g u := by
      unfold mirabolicTheta
      apply tsum_congr
      intro ξ
      change Ψ _ = Ψ (rowScaleRight (b^k) 1 _)
      congr 1
      funext j
      simp [rowScaleRight, map_mul, mul_assoc]
    rw [hθ]
    exact hbound k (shift k Ψ) ⟨Ψ,hΨ,rfl⟩ g u hu
  let C_tot : ℝ := C_shift 0 + (1 + hb ^ n) * C_shift 1 + hb ^ n * C_shift 2
  refine ⟨C_tot, ?_, fun Ψ hΨ h u hu1 => ?_⟩
  · have := hcs 0; have := hcs 1; have := hcs 2
    dsimp only [C_tot]
    positivity
  · have hcent_eq : mirabolicCentered n (mirabolicTheta Ψ h) b u =
        mirabolicTheta Ψ h (b ^ 0 * u) -
          ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u) +
          ((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u) := by
      unfold mirabolicCentered Thesis.Tate.centeredWeight Thesis.Tate.diff
      dsimp only [hb]
      rw [pow_zero, one_mul u, pow_one, sq, mul_assoc]
      push_cast
      ring
    rw [hcent_eq]
    have h0 := hshift_bd Ψ hΨ 0 h u hu1
    have h1 := hshift_bd Ψ hΨ 1 h u hu1
    have h2 := hshift_bd Ψ hΨ 2 h u hu1
    calc ‖mirabolicTheta Ψ h (b ^ 0 * u) -
            ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u) +
            ((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u)‖
        ≤ ‖mirabolicTheta Ψ h (b ^ 0 * u) -
            ((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u)‖ +
            ‖((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u)‖ := norm_add_le _ _
      _ ≤ ‖mirabolicTheta Ψ h (b ^ 0 * u)‖ +
            ‖((1 + hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 1 * u)‖ +
            ‖((hb ^ n : ℝ) : ℂ) * mirabolicTheta Ψ h (b ^ 2 * u)‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ = ‖mirabolicTheta Ψ h (b ^ 0 * u)‖ +
            (1 + hb ^ n) * ‖mirabolicTheta Ψ h (b ^ 1 * u)‖ +
            hb ^ n * ‖mirabolicTheta Ψ h (b ^ 2 * u)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      _ ≤ C_shift 0 * (adelicGLHeight h) ^ (n * (M + 3)) * ((Idele.moduleCharacter u) ^ M)⁻¹ +
            (1 + hb ^ n) *
              (C_shift 1 * (adelicGLHeight h) ^ (n * (M + 3)) *
                ((Idele.moduleCharacter u) ^ M)⁻¹) +
            hb ^ n *
              (C_shift 2 * (adelicGLHeight h) ^ (n * (M + 3)) *
                ((Idele.moduleCharacter u) ^ M)⁻¹) := by
          refine add_le_add (add_le_add h0 ?_) ?_
          · exact mul_le_mul_of_nonneg_left h1 (by positivity)
          · exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C_tot * (adelicGLHeight h) ^ (n * (M + 3)) *
            ((Idele.moduleCharacter u) ^ M)⁻¹ := by dsimp only [C_tot]; ring

/-- Uniform rapid decay of `mirabolicCentered n (mirabolicTheta Ψ h) b u` on the entire half-space
`1 ≤ |u|_{𝔸_K}` across all `h : AdelicGL n K`. -/
theorem mirabolicCentered_uniform_decay_ge_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Ψ : (Fin n → Adele K) → ℂ} (hΨ : Ψ ∈ SchwartzBruhat (Fin n) K)
    (b : Idele K) (M : ℕ) :
    ∃ C ≥ 0, ∀ (h : AdelicGL n K) (u : Idele K), 1 ≤ Idele.moduleCharacter u →
      ‖mirabolicCentered n (mirabolicTheta Ψ h) b u‖ ≤
        C * (adelicGLHeight h) ^ (n * (M + 3)) * ((Idele.moduleCharacter u) ^ M)⁻¹ := by
  obtain ⟨C,hC,h⟩ := family_mirabolicCentered_uniform_decay_ge_one {Ψ}
    (uniformVectorHeightBound_singleton hΨ) b M
  exact ⟨C,hC,h Ψ (mem_singleton _)⟩

/-- Uniform closed-ball polynomial height bound for the entire numerator, simultaneously over finite-order characters. The constant is uniform over every test in the set P. -/

theorem family_mirabolicCompletedNum_uniform_closedBall_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (P : Set ((Fin n→Adele K)→ℂ))
    (hmem : ∀ Φ∈P,Φ∈SchwartzBruhat (Fin n) K)
    (hP : UniformVectorHeightBound P)
    (hdual : UniformVectorHeightBound ((vecFourier (Fin n) K) '' P))
    (a : Idele K) (s₀ : ℂ) (B : ℝ) (hB : 0 ≤ B)
    (M : ℕ) (hM₀ : (n:ℝ)*(‖s₀‖+B+1)+1<M) :
    ∃ C≥0,∀ Φ∈P,∀ (ω : CFT.Hecke K) (g : AdelicGL n K), determinantModulus n K g = 1 →
        ∀ s ∈ Metric.closedBall s₀ B,
          ‖mirabolicCompletedNum Φ ω g a s‖ ≤ C * (adelicGLHeight g) ^ (n*(M+3)) := by
  let S_max : ℝ := ‖s₀‖ + B
  have hS_nn : 0 ≤ S_max := add_nonneg (norm_nonneg s₀) hB
  have hM : (n:ℝ)*(S_max+1)+1<M := hM₀
  obtain ⟨C₁, hC₁_nn, hbd₁⟩ := family_mirabolicCentered_uniform_decay_ge_one P hP a M
  obtain ⟨C₂, hC₂_nn, hbd₂⟩ :=
    family_mirabolicCentered_uniform_decay_ge_one _ hdual a⁻¹ M
  let N : ℕ := n * (M + 3)
  let S_ge : Set (Idele K) := {t : Idele K | 1 ≤ Idele.moduleCharacter t}
  let S_le : Set (Idele K) := {t : Idele K | Idele.moduleCharacter t ≤ 1}
  have hint_ge : Integrable (S_ge.indicator fun t => (Idele.moduleCharacter t) ^ (-(1 : ℝ)))
      (Idele.classSlice K) :=
    integrableOn_idele_ge_neg_rpow zero_lt_one zero_lt_one
  have hint_le : Integrable (S_le.indicator fun t => (Idele.moduleCharacter t) ^ (1 : ℝ))
      (Idele.classSlice K) :=
    integrableOn_idele_le_rpow zero_lt_one zero_lt_one
  let dom : Idele K → ℝ := fun t =>
    C₁ * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-(1 : ℝ))) t +
      C₂ * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t
  have hdom_int : Integrable dom (Idele.classSlice K) :=
    (hint_ge.const_mul C₁).add (hint_le.const_mul C₂)
  have hdom_nn : ∀ t : Idele K, 0 ≤ dom t := by
    intro t
    dsimp only [dom]
    refine add_nonneg (mul_nonneg hC₁_nn ?_) (mul_nonneg hC₂_nn ?_)
    · by_cases ht : t ∈ S_ge
      · rw [Set.indicator_of_mem ht]; exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _
      · rw [Set.indicator_of_notMem ht]
    · by_cases ht : t ∈ S_le
      · rw [Set.indicator_of_mem ht]; exact Real.rpow_nonneg (Idele.moduleCharacter_pos t).le _
      · rw [Set.indicator_of_notMem ht]
  let I_dom : ℝ := ∫ t, dom t ∂Idele.classSlice K
  have hI_nn : 0 ≤ I_dom := integral_nonneg hdom_nn
  refine ⟨I_dom, hI_nn, fun Φ hΦ ω g hg_det s hs_ball => ?_⟩
  have hs_norm : ‖s‖ ≤ S_max := by
    have h1 : ‖s - s₀‖ ≤ B := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs_ball
    have h2 : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
      calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
    dsimp only [S_max]
    linarith
  have hs_re_le : s.re ≤ S_max := (Complex.re_le_norm s).trans hs_norm
  have hs_re_ge : -S_max ≤ s.re := by
    have h1 : (-s).re ≤ ‖-s‖ := Complex.re_le_norm (-s)
    rw [Complex.neg_re, norm_neg] at h1
    linarith [h1.trans hs_norm]
  have hpt_bd : ∀ t : Idele K,
      ‖Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
        ω ((n : ℂ) * s) t‖ ≤
        (adelicGLHeight g) ^ N * dom t := by
    intro t
    have ht_pos : 0 < Idele.moduleCharacter t := Idele.moduleCharacter_pos t
    have htw_norm :
        ‖Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
          ω ((n : ℂ) * s) t‖ =
          ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
            (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) := by
      unfold Thesis.Tate.twist
      rw [norm_mul, CFT.Hecke.norm_zetaTwist]
      simp [Complex.mul_re]
    rw [htw_norm]
    rcases le_or_gt 1 (Idele.moduleCharacter t) with ht_ge | ht_lt
    · have hc := hbd₁ Φ hΦ g t ht_ge
      have hexp_le : -(M : ℝ) + (n : ℝ) * s.re ≤ -(1 : ℝ) := by
        have hns : (n : ℝ) * s.re ≤ (n : ℝ) * S_max :=
          mul_le_mul_of_nonneg_left hs_re_le (Nat.cast_nonneg n)
        linarith
      have hrpow_cmp : ((Idele.moduleCharacter t) ^ M)⁻¹ *
          (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) ≤
          (Idele.moduleCharacter t) ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_natCast (Idele.moduleCharacter t) M, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_add ht_pos]
        exact Real.rpow_le_rpow_of_exponent_le ht_ge hexp_le
      have hge_mem : t ∈ S_ge := ht_ge
      have h2_nn : 0 ≤ C₂ * S_le.indicator (fun u => (Idele.moduleCharacter u) ^ (1 : ℝ)) t := by
        refine mul_nonneg hC₂_nn ?_
        by_cases hle : t ∈ S_le
        · rw [Set.indicator_of_mem hle]; exact Real.rpow_nonneg ht_pos.le 1
        · rw [Set.indicator_of_notMem hle]
      calc ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)
          ≤ (C₁ * (adelicGLHeight g) ^ N * ((Idele.moduleCharacter t) ^ M)⁻¹) *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) :=
            mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg ht_pos.le _)
        _ = (adelicGLHeight g) ^ N * (C₁ * (((Idele.moduleCharacter t) ^ M)⁻¹ *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re))) := by ring
        _ ≤ (adelicGLHeight g) ^ N * (C₁ * (Idele.moduleCharacter t) ^ (-(1 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_cmp hC₁_nn)
              (pow_nonneg (adelicGLHeight_pos g).le N)
        _ ≤ (adelicGLHeight g) ^ N * dom t := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (adelicGLHeight_pos g).le N)
            dsimp only [dom]
            rw [Set.indicator_of_mem hge_mem]
            linarith
    · have ht_inv_ge : 1 ≤ Idele.moduleCharacter t⁻¹ := by
        rw [map_inv]
        exact (one_le_inv₀ ht_pos).mpr ht_lt.le
      have hpoiss := mirabolicCentered_poisson (hmem Φ hΦ) g a t
      rw [hg_det, mul_one] at hpoiss
      have hc_dual := hbd₂ (vecFourier (Fin n) K Φ) ⟨Φ,hΦ,rfl⟩ (Gn.tinv g) t⁻¹ ht_inv_ge
      rw [adelicGLHeight_tinv, map_inv, inv_pow, inv_inv] at hc_dual
      have hcent_bd :
          ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ ≤
            C₂ * (adelicGLHeight g) ^ N *
              (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) := by
        rw [hpoiss, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (pow_pos ht_pos n).le]
        calc ((Idele.moduleCharacter t) ^ n)⁻¹ *
                ‖mirabolicCentered n
                  (mirabolicTheta (vecFourier (Fin n) K Φ) (Gn.tinv g)) a⁻¹ t⁻¹‖
            ≤ ((Idele.moduleCharacter t) ^ n)⁻¹ *
                (C₂ * (adelicGLHeight g) ^ N * (Idele.moduleCharacter t) ^ M) :=
              mul_le_mul_of_nonneg_left hc_dual (inv_nonneg.mpr (pow_pos ht_pos n).le)
          _ = C₂ * (adelicGLHeight g) ^ N *
                (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) := by ring
      have hexp_ge : 1 ≤ -(n : ℝ) + (M : ℝ) + (n : ℝ) * s.re := by
        have hns : -(n : ℝ) * S_max ≤ (n : ℝ) * s.re := by
          have h1 := mul_le_mul_of_nonneg_left hs_re_ge (Nat.cast_nonneg n)
          linarith
        linarith
      have hrpow_cmp :
          (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) *
            (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) ≤
          (Idele.moduleCharacter t) ^ (1 : ℝ) := by
        rw [← Real.rpow_natCast (Idele.moduleCharacter t) n, ← Real.rpow_neg ht_pos.le,
          ← Real.rpow_natCast (Idele.moduleCharacter t) M,
          ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
        exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt.le hexp_ge
      have hle_mem : t ∈ S_le := ht_lt.le
      have h1_nn : 0 ≤ C₁ * S_ge.indicator (fun u => (Idele.moduleCharacter u) ^ (-(1 : ℝ))) t := by
        refine mul_nonneg hC₁_nn ?_
        by_cases hge : t ∈ S_ge
        · rw [Set.indicator_of_mem hge]; exact Real.rpow_nonneg ht_pos.le _
        · rw [Set.indicator_of_notMem hge]
      calc ‖mirabolicCentered n (mirabolicTheta Φ g) a t‖ *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re)
          ≤ (C₂ * (adelicGLHeight g) ^ N *
              (((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M)) *
              (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re) :=
            mul_le_mul_of_nonneg_right hcent_bd (Real.rpow_nonneg ht_pos.le _)
        _ = (adelicGLHeight g) ^ N * (C₂ *
              ((((Idele.moduleCharacter t) ^ n)⁻¹ * (Idele.moduleCharacter t) ^ M) *
                (Idele.moduleCharacter t) ^ ((n : ℝ) * s.re))) := by ring
        _ ≤ (adelicGLHeight g) ^ N * (C₂ * (Idele.moduleCharacter t) ^ (1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_cmp hC₂_nn)
              (pow_nonneg (adelicGLHeight_pos g).le N)
        _ ≤ (adelicGLHeight g) ^ N * dom t := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (adelicGLHeight_pos g).le N)
            dsimp only [dom]
            rw [Set.indicator_of_mem hle_mem]
            linarith
  have hnum_eq : mirabolicCompletedNum Φ ω g a s =
      mirabolicZeta n (mirabolicCentered n (mirabolicTheta Φ g) a) ω s := by
    unfold mirabolicCompletedNum
    rw [hg_det, Complex.ofReal_one, Complex.one_cpow, one_mul]
  rw [hnum_eq]
  unfold mirabolicZeta Thesis.Tate.zeta
  calc ‖∫ t, Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
          ω ((n : ℂ) * s) t ∂Idele.classSlice K‖
      ≤ ∫ t, ‖Thesis.Tate.twist (mirabolicCentered n (mirabolicTheta Φ g) a)
          ω ((n : ℂ) * s) t‖ ∂Idele.classSlice K :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, (adelicGLHeight g) ^ N * dom t ∂Idele.classSlice K :=
        integral_mono (integrable_mirabolicCentered_twist (hmem Φ hΦ) ω g a s).norm
          (hdom_int.const_mul _) hpt_bd
    _ = I_dom * (adelicGLHeight g) ^ N := by
        rw [integral_const_mul, mul_comm]

/-- Uniform closed-ball polynomial height bound for the entire numerator, simultaneously over finite-order characters. -/

theorem mirabolicCompletedNum_uniform_closedBall_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (a : Idele K) (s₀ : ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (ω : CFT.Hecke K) (g : AdelicGL n K), determinantModulus n K g = 1 →
        ∀ s ∈ Metric.closedBall s₀ B,
          ‖mirabolicCompletedNum Φ ω g a s‖ ≤ C * (adelicGLHeight g) ^ N := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((n:ℝ)*(‖s₀‖+B+1)+1)
  have hmem : ∀ Ψ∈({Φ}:Set _),Ψ∈SchwartzBruhat (Fin n) K := by
    rintro Ψ hΨ
    rcases mem_singleton_iff.mp hΨ with rfl
    exact hΦ
  have hdual : UniformVectorHeightBound ((vecFourier (Fin n) K) '' ({Φ}:Set _)) := by
    simpa only [Set.image_singleton] using uniformVectorHeightBound_singleton (vecFourier_mem hΦ)
  obtain ⟨C,hC,h⟩ := family_mirabolicCompletedNum_uniform_closedBall_bound {Φ} hmem
    (uniformVectorHeightBound_singleton hΦ) hdual a s₀ B hB M hM
  exact ⟨C,n*(M+3),hC,h Φ (mem_singleton _)⟩

/-- Uniform ball polynomial height bound on **both** `mirabolicCompletedNum Φ ω g a s` and its
complex derivative `deriv (mirabolicCompletedNum Φ ω g a) s` across all `g ∈ AdelicGL n K` with
`determinantModulus n K g = 1` and all `s ∈ Metric.ball s₀ R`. The constant is uniform over every test in the set P. -/
theorem family_mirabolicCompletedNum_and_deriv_uniform_ball_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (P : Set ((Fin n→Adele K)→ℂ))
    (hmem : ∀ Φ∈P,Φ∈SchwartzBruhat (Fin n) K)
    (hP : UniformVectorHeightBound P)
    (hdual : UniformVectorHeightBound ((vecFourier (Fin n) K) '' P))
    (a : Idele K) (s₀ : ℂ) {R : ℝ} (hR : 0 < R) (M : ℕ)
    (hM : (n:ℝ)*(‖s₀‖+(R+1)+1)+1<M) :
    ∃ C≥0,∀ Φ∈P,∀ (ω : CFT.Hecke K) (g : AdelicGL n K), determinantModulus n K g = 1 →
        ∀ s ∈ Metric.ball s₀ R,
          ‖mirabolicCompletedNum Φ ω g a s‖ ≤ C * (adelicGLHeight g) ^ (n*(M+3)) ∧
            ‖deriv (mirabolicCompletedNum Φ ω g a) s‖ ≤ C * (adelicGLHeight g) ^ (n*(M+3)) := by
  have hR1 : 0 ≤ R + 1 := by linarith
  obtain ⟨C,hC_nn,hbd⟩ :=
    family_mirabolicCompletedNum_uniform_closedBall_bound P hmem hP hdual a s₀ (R+1) hR1 M hM
  refine ⟨C,hC_nn,fun Φ hΦ ω g hg_det s hs_ball => ?_⟩
  have hs_sub : s ∈ Metric.closedBall s₀ (R + 1) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hs_ball)
  refine ⟨hbd Φ hΦ ω g hg_det s hs_sub, ?_⟩
  have hdiff : Differentiable ℂ (mirabolicCompletedNum Φ ω g a) :=
    fun z => (analyticAt_mirabolicCompletedNum (hmem Φ hΦ) ω g a z).differentiableAt
  have hsphere_sub : Metric.sphere s 1 ⊆ Metric.closedBall s₀ (R + 1) := by
    intro z hz
    rw [Metric.mem_sphere] at hz
    rw [Metric.mem_closedBall]
    have hs_dist : dist s s₀ < R := Metric.mem_ball.mp hs_ball
    calc dist z s₀ ≤ dist z s + dist s s₀ := dist_triangle z s s₀
      _ ≤ 1 + R := by linarith
      _ = R + 1 := add_comm 1 R
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := s) (R := 1) (C := C * (adelicGLHeight g) ^ (n*(M+3)))
    zero_lt_one hdiff.diffContOnCl fun z hz => hbd Φ hΦ ω g hg_det z (hsphere_sub hz)
  simpa only [div_one] using hcauchy
/-- Uniform ball polynomial height bound on **both** `mirabolicCompletedNum Φ ω g a s` and its
complex derivative `deriv (mirabolicCompletedNum Φ ω g a) s` across all `g ∈ AdelicGL n K` with
`determinantModulus n K g = 1` and all `s ∈ Metric.ball s₀ R`. -/
theorem mirabolicCompletedNum_and_deriv_uniform_ball_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (a : Idele K) (s₀ : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ (ω : CFT.Hecke K) (g : AdelicGL n K), determinantModulus n K g = 1 →
        ∀ s ∈ Metric.ball s₀ R,
          ‖mirabolicCompletedNum Φ ω g a s‖ ≤ C * (adelicGLHeight g) ^ N ∧
            ‖deriv (mirabolicCompletedNum Φ ω g a) s‖ ≤ C * (adelicGLHeight g) ^ N := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((n:ℝ)*(‖s₀‖+(R+1)+1)+1)
  have hmem : ∀ Ψ∈({Φ}:Set _),Ψ∈SchwartzBruhat (Fin n) K := by
    rintro Ψ hΨ
    rcases mem_singleton_iff.mp hΨ with rfl
    exact hΦ
  have hdual : UniformVectorHeightBound ((vecFourier (Fin n) K) '' ({Φ}:Set _)) := by
    simpa only [Set.image_singleton] using uniformVectorHeightBound_singleton (vecFourier_mem hΦ)
  obtain ⟨C,hC,h⟩ := family_mirabolicCompletedNum_and_deriv_uniform_ball_bound {Φ} hmem
    (uniformVectorHeightBound_singleton hΦ) hdual a s₀ hR M hM
  exact ⟨C,n*(M+3),hC,h Φ (mem_singleton _)⟩


end TruthMines.Core.NumberTheory.Automorphic.Global
