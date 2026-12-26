module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereEmbedding

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! #### Smooth Multipliers, All-Order Sobolev Banach Algebra (`s ≥ 3`), and Nonlinear Analytic Calculus -/

lemma banach_hasSum_of_norm_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℕ → E} {g : ℕ → ℝ} (hg : Summable g) (h : ∀ n : ℕ, ‖f n‖ ≤ g n) :
    HasSum f (∑' n : ℕ, f n) :=
  (Summable.of_norm_bounded hg h).hasSum

lemma banach_norm_tsum_le {E : Type*}
    [NormedAddCommGroup E] {f : ℕ → E} {g : ℕ → ℝ}
    (hg : Summable g) (h : ∀ n : ℕ, ‖f n‖ ≤ g n) :
    ‖∑' n : ℕ, f n‖ ≤ ∑' n : ℕ, g n := by
  have hfn : Summable (fun n : ℕ => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) h hg
  exact (norm_tsum_le_tsum_norm hfn).trans (Summable.tsum_le_tsum h hfn hg)

lemma banach_map_tsum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → E} {g : ℕ → ℝ} (hg : Summable g) (h : ∀ n : ℕ, ‖f n‖ ≤ g n)
    (L : E →L[ℝ] F) :
    L (∑' n : ℕ, f n) = ∑' n : ℕ, L (f n) :=
  (((Summable.of_norm_bounded hg h).hasSum).mapL L).tsum_eq.symm

lemma banach_tsum_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f₁ f₂ : ℕ → E} {g₁ g₂ : ℕ → ℝ}
    (hg₁ : Summable g₁) (h₁ : ∀ n : ℕ, ‖f₁ n‖ ≤ g₁ n)
    (hg₂ : Summable g₂) (h₂ : ∀ n : ℕ, ‖f₂ n‖ ≤ g₂ n) :
    (∑' n : ℕ, f₁ n) - (∑' n : ℕ, f₂ n) = ∑' n : ℕ, (f₁ n - f₂ n) :=
  (((Summable.of_norm_bounded hg₁ h₁).hasSum).sub
    ((Summable.of_norm_bounded hg₂ h₂).hasSum)).tsum_eq.symm

noncomputable def extendBilinCompletion {P E : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ι : P →L[ℝ] E) (B₀ : P →ₗ[ℝ] (E →L[ℝ] E)) (C : ℝ)
    (hB₀ : ∀ p : P, ‖B₀ p‖ ≤ C * ‖p‖) :
    E →L[ℝ] E →L[ℝ] E :=
  (B₀.mkContinuous C hB₀).extend ι

lemma extendBilinCompletion_eq {P E : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ι : P →L[ℝ] E) (hd : DenseRange ι) (hui : IsUniformInducing ι)
    (B₀ : P →ₗ[ℝ] (E →L[ℝ] E)) (C : ℝ)
    (hB₀ : ∀ p : P, ‖B₀ p‖ ≤ C * ‖p‖) (p : P) :
    extendBilinCompletion ι B₀ C hB₀ (ι p) = B₀ p := by
  unfold extendBilinCompletion
  rw [ContinuousLinearMap.extend_eq _ hd hui]
  rfl

lemma norm_extendBilinCompletion_le {P E : Type*}
    [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ι : P →L[ℝ] E) (hd : DenseRange ι) (hui : IsUniformInducing ι)
    (hnorm_ι : ∀ p : P, ‖ι p‖ = ‖p‖)
    (B₀ : P →ₗ[ℝ] (E →L[ℝ] E)) (C : ℝ)
    (hB₀ : ∀ p : P, ‖B₀ p‖ ≤ C * ‖p‖) (u v : E) :
    ‖extendBilinCompletion ι B₀ C hB₀ u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  let B := extendBilinCompletion ι B₀ C hB₀
  have hop : ‖B u‖ ≤ C * ‖u‖ := by
    have hcl : IsClosed {w : E | ‖B w‖ ≤ C * ‖w‖} :=
      isClosed_le (continuous_norm.comp B.continuous) (continuous_const.mul continuous_norm)
    have hsub : Set.range ι ⊆ {w : E | ‖B w‖ ≤ C * ‖w‖} := by
      rintro _ ⟨p, rfl⟩
      change ‖B (ι p)‖ ≤ C * ‖ι p‖
      dsimp [B]
      rw [extendBilinCompletion_eq ι hd hui B₀ C hB₀ p, hnorm_ι p]
      exact hB₀ p
    have huniv : closure (Set.range ι) = Set.univ := hd.closure_eq
    have hu_mem : u ∈ closure (Set.range ι) := by rw [huniv]; trivial
    exact (closure_minimal hsub hcl) hu_mem
  calc ‖B u v‖ ≤ ‖B u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    _ ≤ (C * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg v)

lemma clm_eq_of_dense_range {X E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : X → E} (hd : DenseRange φ)
    {L₁ L₂ : E →L[ℝ] F} (h : ∀ x : X, L₁ (φ x) = L₂ (φ x)) :
    L₁ = L₂ := by
  ext u
  have hcl : IsClosed {w : E | L₁ w = L₂ w} := isClosed_eq L₁.continuous L₂.continuous
  have hsub : Set.range φ ⊆ {w : E | L₁ w = L₂ w} := by
    rintro _ ⟨x, rfl⟩; exact h x
  have huniv : closure (Set.range φ) = Set.univ := hd.closure_eq
  have hu : u ∈ closure (Set.range φ) := by rw [huniv]; trivial
  exact (closure_minimal hsub hcl) hu

lemma clm_bilin_eq_of_dense {X E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : X → E} (hdE : DenseRange φ)
    {ψ : X → F} (hdF : DenseRange ψ)
    {B₁ B₂ : E →L[ℝ] F →L[ℝ] G}
    (h : ∀ x y : X, B₁ (φ x) (ψ y) = B₂ (φ x) (ψ y)) :
    B₁ = B₂ :=
  clm_eq_of_dense_range hdE fun x => clm_eq_of_dense_range hdF (h x)

lemma banach_fixed_point_of_iter {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (T : E → E) {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h0 : ‖T 0‖ ≤ C)
    (hlip : ∀ x y : E, ‖x‖ ≤ C / (1 - r) → ‖y‖ ≤ C / (1 - r) →
      ‖T x - T y‖ ≤ r * ‖x - y‖) :
    ∃ z : E, ‖z‖ ≤ C / (1 - r) ∧ T z = z := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans h0
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  let x : ℕ → E := fun n => Nat.iterate T n 0
  have hx_succ : ∀ n : ℕ, x (n + 1) = T (x n) := fun n =>
    Function.iterate_succ_apply' T n 0
  have hgeom_le : ∀ n : ℕ, C * (∑ k ∈ Finset.range n, r ^ k) ≤ C / (1 - r) := by
    intro n
    rw [le_div_iff₀ h1mr, mul_assoc, geom_sum_mul_neg]
    refine mul_le_of_le_one_right hC0 ?_
    have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
    linarith
  have hiter : ∀ n : ℕ,
      ‖x n‖ ≤ C * (∑ k ∈ Finset.range n, r ^ k) ∧
      ‖x (n + 1) - x n‖ ≤ C * r ^ n := by
    intro n
    induction n with
    | zero =>
      dsimp [x]
      simp only [Function.iterate_zero, id_eq, norm_zero, Finset.range_zero,
        Finset.sum_empty, mul_zero, le_rfl, true_and, Function.iterate_one, sub_zero,
        pow_zero, mul_one]
      exact h0
    | succ n ih =>
      obtain ⟨hxn, hdiff_n⟩ := ih
      have hxn1_sum : ‖x (n + 1)‖ ≤ C * (∑ k ∈ Finset.range (n + 1), r ^ k) := by
        have htri : ‖x (n + 1)‖ ≤ ‖x n‖ + ‖x (n + 1) - x n‖ := by
          simpa using norm_add_le (x n) (x (n + 1) - x n)
        calc ‖x (n + 1)‖ ≤ ‖x n‖ + ‖x (n + 1) - x n‖ := htri
          _ ≤ C * (∑ k ∈ Finset.range n, r ^ k) + C * r ^ n := add_le_add hxn hdiff_n
          _ = C * (∑ k ∈ Finset.range (n + 1), r ^ k) := by
              rw [Finset.sum_range_succ]; ring
      refine ⟨hxn1_sum, ?_⟩
      have hlhs : x (n + 1 + 1) - x (n + 1) = T (x (n + 1)) - T (x n) :=
        congrArg₂ (· - ·) (hx_succ (n + 1)) (hx_succ n)
      rw [hlhs]
      calc ‖T (x (n + 1)) - T (x n)‖
          ≤ r * ‖x (n + 1) - x n‖ :=
            hlip (x (n + 1)) (x n) (hxn1_sum.trans (hgeom_le (n + 1)))
              (hxn.trans (hgeom_le n))
        _ ≤ r * (C * r ^ n) := mul_le_mul_of_nonneg_left hdiff_n hr0
        _ = C * r ^ (n + 1) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq x := by
    refine cauchySeq_of_le_geometric r C hr1 fun n => ?_
    rw [dist_comm, dist_eq_norm]
    exact (hiter n).2
  obtain ⟨z, hz_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_norm : ‖z‖ ≤ C / (1 - r) :=
    le_of_tendsto (continuous_norm.tendsto z |>.comp hz_tend)
      (Filter.Eventually.of_forall fun n => (hiter n).1.trans (hgeom_le n))
  refine ⟨z, hz_norm, ?_⟩
  suffices h0_dist : ‖T z - z‖ = 0 from sub_eq_zero.mp (norm_eq_zero.mp h0_dist)
  refine le_antisymm ?_ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hz_tend (ε / 2) (half_pos hε)
  have hd0 : ‖x N₀ - z‖ < ε / 2 := by rw [← dist_eq_norm]; exact hN₀ N₀ le_rfl
  have hd1 : ‖x (N₀ + 1) - z‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact hN₀ (N₀ + 1) (Nat.le_succ N₀)
  have hTz : ‖T z - x (N₀ + 1)‖ ≤ r * ‖z - x N₀‖ := by
    rw [hx_succ N₀]
    exact hlip z (x N₀) hz_norm ((hiter N₀).1.trans (hgeom_le N₀))
  rw [norm_sub_rev] at hd0
  calc ‖T z - z‖
      ≤ ‖T z - x (N₀ + 1)‖ + ‖x (N₀ + 1) - z‖ := by
        simpa using norm_add_le (T z - x (N₀ + 1)) (x (N₀ + 1) - z)
    _ ≤ r * ‖z - x N₀‖ + ‖x (N₀ + 1) - z‖ := add_le_add hTz le_rfl
    _ ≤ 1 * (ε / 2) + ε / 2 :=
        add_le_add (mul_le_mul (le_of_lt hr1) (le_of_lt hd0) (norm_nonneg _) zero_le_one)
          (le_of_lt hd1)
    _ = ε := by ring

/-- Pointwise reciprocal of a strictly positive `SmoothSphereFn`. -/
noncomputable def SmoothSphereFn.invOfPos (a : SmoothSphereFn)
    (ha : ∀ (b : Bool) (p : Pt2), 0 < a.chart b p) : SmoothSphereFn where
  chart b p := (a.chart b p)⁻¹
  smooth b := (a.smooth b).inv fun p => ne_of_gt (ha b p)
  transition p hp := by rw [a.transition p hp]

lemma SmoothSphereFn.mul_invOfPos (a : SmoothSphereFn)
    (ha : ∀ (b : Bool) (p : Pt2), 0 < a.chart b p) :
    a * a.invOfPos ha = 1 := by
  ext b p
  dsimp [SmoothSphereFn.invOfPos]
  exact mul_inv_cancel₀ (ne_of_gt (ha b p))

/-- Pointwise square root of a strictly positive `SmoothSphereFn`. -/
noncomputable def SmoothSphereFn.sqrtOfPos (a : SmoothSphereFn)
    (ha : ∀ (b : Bool) (p : Pt2), 0 < a.chart b p) : SmoothSphereFn where
  chart b p := Real.sqrt (a.chart b p)
  smooth b := contDiff_iff_contDiffAt.mpr fun p =>
    (a.smooth b).contDiffAt.sqrt (ne_of_gt (ha b p))
  transition p hp := by rw [a.transition p hp]

lemma SmoothSphereFn.sqrtOfPos_mul_self (a : SmoothSphereFn)
    (ha : ∀ (b : Bool) (p : Pt2), 0 < a.chart b p) :
    (a.sqrtOfPos ha) * (a.sqrtOfPos ha) = a := by
  ext b p
  dsimp [SmoothSphereFn.sqrtOfPos]
  exact Real.mul_self_sqrt (le_of_lt (ha b p))

lemma SmoothSphereFn.ofDiskSmooth_pos (f : Bool → Pt2 → ℝ)
    (hf_smooth : ∀ b : Bool, ContDiffOn ℝ smoothOrder (f b) (stereoDisk2 4))
    (hf_trans : ∀ p : Pt2, (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
      f false (stereoTransition2 p) = f true p)
    (hf_pos : ∀ (b : Bool), ∀ p ∈ stereoDisk2 4, 0 < f b p)
    (b : Bool) (p : Pt2) :
    0 < (SmoothSphereFn.ofDiskSmooth f hf_smooth hf_trans).chart b p := by
  by_cases hp : normSq2 p < 4
  · rw [SmoothSphereFn.ofDiskSmooth_eq_on_disk4 f hf_smooth hf_trans b hp]
    exact hf_pos b p hp
  · have hge : 4 ≤ normSq2 p := not_lt.mp hp
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    have hpsi0 : psiStereo2 p = 0 := psiStereo2_eq_zero_of_ge (by linarith)
    have hτ_mem : stereoTransition2 p ∈ stereoDisk2 4 := by
      change normSq2 (stereoTransition2 p) < 4
      rw [normSq2_stereoTransition2 hne, div_lt_iff₀ (by linarith : 0 < normSq2 p)]
      linarith
    dsimp [SmoothSphereFn.ofDiskSmooth]
    rw [hpsi0, zero_mul, zero_add, sub_zero, one_mul, ite_eq_right_iff.mpr fun h0 => absurd h0 hne]
    exact hf_pos (!b) (stereoTransition2 p) hτ_mem

lemma SmoothSphereFn.halfTurnLinear_mul (f g : SmoothSphereFn) :
    SmoothSphereFn.halfTurnLinear (f * g) =
      SmoothSphereFn.halfTurnLinear f * SmoothSphereFn.halfTurnLinear g := by
  ext b p; rfl

lemma sphereSobolevInner_add_self_le (s : ℕ) (f g : SmoothSphereFn) :
    sphereSobolevInner s (f + g) (f + g) ≤
      2 * sphereSobolevInner s f f + 2 * sphereSobolevInner s g g := by
  have hsub : 0 ≤ sphereSobolevInner s (f - g) (f - g) :=
    sphereSobolevInner_self_nonneg s (f - g)
  have hadd_exp : sphereSobolevInner s (f + g) (f + g) =
      sphereSobolevInner s f f + 2 * sphereSobolevInner s f g + sphereSobolevInner s g g := by
    rw [sphereSobolevInner_add_left, sphereSobolevInner_add_right,
        sphereSobolevInner_add_right, sphereSobolevInner_comm s g f]
    ring
  have hsub_exp : sphereSobolevInner s (f - g) (f - g) =
      sphereSobolevInner s f f - 2 * sphereSobolevInner s f g + sphereSobolevInner s g g := by
    rw [sphereSobolevInner_sub_left, sphereSobolevInner_sub_right,
        sphereSobolevInner_sub_right, sphereSobolevInner_comm s g f]
    ring
  linarith

lemma exists_sphereSobolevInner_mul_smooth_le (s : ℕ) :
    ∀ a : SmoothSphereFn, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : SmoothSphereFn,
        sphereSobolevInner s (a * u) (a * u) ≤ C * sphereSobolevInner s u u := by
  induction s with
  | zero =>
    intro a
    let B2 : Set Pt2 := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
    have hB2_cpt : IsCompact B2 := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Mt, hMt⟩ := hB2_cpt.exists_bound_of_continuousOn
      (((a.smooth true).continuous.pow 2).continuousOn)
    obtain ⟨Mf, hMf⟩ := hB2_cpt.exists_bound_of_continuousOn
      (((a.smooth false).continuous.pow 2).continuousOn)
    let M : ℝ := max 0 (max Mt Mf)
    have hM_nn : 0 ≤ M := le_max_left 0 _
    refine ⟨M, hM_nn, fun u => ?_⟩
    simp only [sphereSobolevInner]
    have hdiff_nn : 0 ≤ sphereIntegral (M • (u * u) - (a * u) * (a * u)) := by
      unfold sphereIntegral
      refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
      by_cases hp : normSq2 p < 2
      · have hp_box : p ∈ B2 := mem_box2_of_normSq2_le_four (by linarith)
        have ha_le : (a.chart b p) ^ 2 ≤ M := by
          cases b
          · have h1 := hMf p hp_box
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
            exact h1.trans ((le_max_right Mt Mf).trans (le_max_right 0 _))
          · have h1 := hMt p hp_box
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
            exact h1.trans ((le_max_left Mt Mf).trans (le_max_right 0 _))
        simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart,
          SmoothSphereFn.mul_chart]
        have hpt : 0 ≤ M * (u.chart b p * u.chart b p) -
            a.chart b p * u.chart b p * (a.chart b p * u.chart b p) := by
          have : a.chart b p * u.chart b p * (a.chart b p * u.chart b p) =
              (a.chart b p) ^ 2 * (u.chart b p) ^ 2 := by ring
          rw [this]
          have : u.chart b p * u.chart b p = (u.chart b p) ^ 2 := by ring
          rw [this]
          exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right ha_le (sq_nonneg _))
        exact mul_nonneg (mul_nonneg (psiStereo2_nonneg p) hpt)
          (le_of_lt (roundAreaWeight2_pos p))
      · rw [psiStereo2_eq_zero_of_ge (not_lt.mp hp)]; simp
    have hlin : sphereIntegral (M • (u * u) - (a * u) * (a * u)) =
        M * sphereIntegral (u * u) - sphereIntegral ((a * u) * (a * u)) := by
      change sphereIntegralLM _ = _
      rw [map_sub, map_smul, smul_eq_mul]; rfl
    linarith
  | succ s ih =>
    intro a
    obtain ⟨Ca, hCa_nn, hCa⟩ := ih a
    have hLj : ∀ j : Fin 3, ∃ Cj : ℝ, 0 ≤ Cj ∧
        ∀ u : SmoothSphereFn,
          sphereSobolevInner s ((killL j a) * u) ((killL j a) * u) ≤
            Cj * sphereSobolevInner s u u := fun j => ih (killL j a)
    choose Cj hCj_nn hCj using hLj
    let C_tot : ℝ := Ca + 2 * Ca + 2 * ∑ j : Fin 3, Cj j
    have hC_tot_nn : 0 ≤ C_tot := by
      dsimp [C_tot]
      have : 0 ≤ ∑ j : Fin 3, Cj j := Finset.sum_nonneg fun j _ => hCj_nn j
      linarith
    refine ⟨C_tot, hC_tot_nn, fun u => ?_⟩
    simp only [sphereSobolevInner]
    have hsum_u_nn : 0 ≤ ∑ j : Fin 3, sphereSobolevInner s (killL j u) (killL j u) :=
      Finset.sum_nonneg fun j _ => sphereSobolevInner_self_nonneg s _
    have hu_nn : 0 ≤ sphereSobolevInner s u u := sphereSobolevInner_self_nonneg s u
    have hsum_le :
        (∑ j : Fin 3, sphereSobolevInner s (killL j (a * u)) (killL j (a * u))) ≤
        (2 * ∑ j : Fin 3, Cj j) * sphereSobolevInner s u u +
        (2 * Ca) * ∑ j : Fin 3, sphereSobolevInner s (killL j u) (killL j u) := by
      calc (∑ j : Fin 3, sphereSobolevInner s (killL j (a * u)) (killL j (a * u)))
          ≤ ∑ j : Fin 3, (2 * (Cj j * sphereSobolevInner s u u) +
              2 * (Ca * sphereSobolevInner s (killL j u) (killL j u))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [killL_mul]
            exact (sphereSobolevInner_add_self_le s _ _).trans
              (add_le_add
                (mul_le_mul_of_nonneg_left (hCj j u) (by norm_num))
                (mul_le_mul_of_nonneg_left (hCa (killL j u)) (by norm_num)))
        _ = (2 * ∑ j : Fin 3, Cj j) * sphereSobolevInner s u u +
            (2 * Ca) * ∑ j : Fin 3, sphereSobolevInner s (killL j u) (killL j u) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
    have h0_le := hCa u
    have hCj_sum_nn : 0 ≤ ∑ j : Fin 3, Cj j := Finset.sum_nonneg fun j _ => hCj_nn j
    dsimp [C_tot]
    nlinarith

/-- Continuous linear multiplier `u ↦ a * u` on `SphereH s` for any smooth `a : SmoothSphereFn`. -/
noncomputable def mulSmoothCLM (a : SmoothSphereFn) (s : ℕ) :
    SphereH s →L[ℝ] SphereH s :=
  let C := (exists_sphereSobolevInner_mul_smooth_le s a).choose
  have hC := (exists_sphereSobolevInner_mul_smooth_le s a).choose_spec
  extendSmoothCLM s s (LinearMap.mulLeft ℝ a) (Real.sqrt C) (Real.sqrt_nonneg C) fun u => by
    rw [Real.sq_sqrt hC.1]
    exact hC.2 u

@[simp] lemma mulSmoothCLM_smooth (a : SmoothSphereFn) (s : ℕ) (u : SmoothSphereFn) :
    mulSmoothCLM a s (smoothToSphereH s u) = smoothToSphereH s (a * u) := by
  unfold mulSmoothCLM
  exact extendSmoothCLM_smooth s s (LinearMap.mulLeft ℝ a) _ _ _ u

lemma evalChartH_mulSmoothCLM {s : ℕ} (hs : 2 ≤ s) (a : SmoothSphereFn)
    (u : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH s hs (mulSmoothCLM a s u) b p =
      a.chart b p * evalChartH s hs u b p := by
  by_cases hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  · rw [evalChartH_eq_box s hs _ b hp, evalChartH_eq_box s hs u b hp]
    let L₁ : SphereH s →L[ℝ] ℝ := (evalIterPDerivCLM s [] hs b p hp).comp (mulSmoothCLM a s)
    let L₂ : SphereH s →L[ℝ] ℝ := (a.chart b p) • evalIterPDerivCLM s [] hs b p hp
    exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
      fun f => by dsimp [L₁, L₂]; simp [iterPDeriv])) u
  · have hp_gt4 : 4 < normSq2 p := by
      by_contra hle; exact hp (mem_box2_of_normSq2_le_four (not_lt.mp hle))
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    have htr_box : stereoTransition2 p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
      apply mem_box2_of_normSq2_le_four
      rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p)]
      linarith
    unfold evalChartH
    simp only [hp, ↓reduceDIte]
    let L₁ : SphereH s →L[ℝ] ℝ :=
      (evalIterPDerivCLM s [] hs (!b) (stereoTransition2 p) htr_box).comp (mulSmoothCLM a s)
    let L₂ : SphereH s →L[ℝ] ℝ :=
      (a.chart b p) • evalIterPDerivCLM s [] hs (!b) (stereoTransition2 p) htr_box
    exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
      fun f => by
        dsimp [L₁, L₂]
        simp only [_root_.smul_apply, mulSmoothCLM_smooth, evalIterPDerivCLM_smooth, iterPDeriv,
          SmoothSphereFn.mul_chart, a.transition_bool b hne, smul_eq_mul])) u

lemma killLH_mulSmoothCLM (j : Fin 3) (a : SmoothSphereFn) (s : ℕ) (u : SphereH (s + 1)) :
    killLH j s (mulSmoothCLM a (s + 1) u) =
      mulSmoothCLM (killL j a) s (sphereIncl (s + 1) s (Nat.le_succ s) u) +
      mulSmoothCLM a s (killLH j s u) := by
  let L₁ : SphereH (s + 1) →L[ℝ] SphereH s := (killLH j s).comp (mulSmoothCLM a (s + 1))
  let L₂ : SphereH (s + 1) →L[ℝ] SphereH s :=
    (mulSmoothCLM (killL j a) s).comp (sphereIncl (s + 1) s (Nat.le_succ s)) +
    (mulSmoothCLM a s).comp (killLH j s)
  exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
    fun f => by
      dsimp [L₁, L₂]
      simp [killL_mul, smoothToSphereH_add])) u

lemma halfTurnCLM_mulSmoothCLM (a : SmoothSphereFn) (s : ℕ) (u : SphereH s) :
    halfTurnCLM s (mulSmoothCLM a s u) =
      mulSmoothCLM (SmoothSphereFn.halfTurnLinear a) s (halfTurnCLM s u) := by
  let L₁ : SphereH s →L[ℝ] SphereH s := (halfTurnCLM s).comp (mulSmoothCLM a s)
  let L₂ : SphereH s →L[ℝ] SphereH s :=
    (mulSmoothCLM (SmoothSphereFn.halfTurnLinear a) s).comp (halfTurnCLM s)
  exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂)
    fun f => by dsimp [L₁, L₂]; simp [SmoothSphereFn.halfTurnLinear_mul])) u

/-! #### Sobolev Banach Algebra `sphereMulCLM` on `SphereH s` (`s ≥ 3`) -/

/-- Uniform global `L^∞(S²)` Sobolev embedding constant `sphereSupConst ≥ 0`
controlling `|evalChartH s hs u b p| ≤ sphereSupConst * ‖u‖` for all `s ≥ 2`. -/
noncomputable def sphereSupConst : ℝ :=
  max (sobolevBox2Const true []) (sobolevBox2Const false [])

lemma sphereSupConst_nonneg : 0 ≤ sphereSupConst :=
  (sobolevBox2Const_nonneg true []).trans (le_max_left _ _)

lemma sobolevBox2Const_nil_le_sphereSupConst (b : Bool) :
    sobolevBox2Const b [] ≤ sphereSupConst := by
  unfold sphereSupConst
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

lemma abs_evalChartH_le_sphereSupConst {s : ℕ} (hs : 2 ≤ s) (u : SphereH s)
    (b : Bool) (p : Pt2) :
    |evalChartH s hs u b p| ≤ sphereSupConst * ‖u‖ := by
  unfold evalChartH
  split_ifs with hp
  · exact (abs_evalIterPDerivCLM_le s [] hs b p hp u).trans
      (mul_le_mul_of_nonneg_right (sobolevBox2Const_nil_le_sphereSupConst b) (norm_nonneg u))
  · exact (abs_evalIterPDerivCLM_le s [] hs (!b) (stereoTransition2 p) _ u).trans
      (mul_le_mul_of_nonneg_right (sobolevBox2Const_nil_le_sphereSupConst (!b)) (norm_nonneg u))

lemma sphereSobolevInner_zero_mul_le (u v : SmoothSphereFn) :
    sphereSobolevInner 0 (u * v) (u * v) ≤
      sphereSupConst ^ 2 * sphereSobolevInner 2 u u * sphereSobolevInner 0 v v := by
  let M : ℝ := sphereSupConst ^ 2 * sphereSobolevInner 2 u u
  change sphereIntegral ((u * v) * (u * v)) ≤ M * sphereIntegral (v * v)
  suffices hnn : 0 ≤ sphereIntegral (M • (v * v) - (u * v) * (u * v)) by
    have hlin : sphereIntegral (M • (v * v) - (u * v) * (u * v)) =
        M * sphereIntegral (v * v) - sphereIntegral ((u * v) * (u * v)) := by
      change sphereIntegralLM _ = _
      rw [map_sub, map_smul, smul_eq_mul]; rfl
    linarith
  unfold sphereIntegral
  refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
  by_cases hp : normSq2 p < 2
  · have hu_abs : |u.chart b p| ≤ sphereSupConst * ‖smoothToSphereH 2 u‖ := by
      rw [← evalChartH_smooth 2 (by omega) u b p]
      exact abs_evalChartH_le_sphereSupConst (by omega) (smoothToSphereH 2 u) b p
    have hu_sq : (u.chart b p) ^ 2 ≤ M := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      rw [sq_abs, mul_pow, norm_sq_smoothToSphereH] at h1
      exact h1
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart]
    have hpt : 0 ≤ M * (v.chart b p * v.chart b p) -
        u.chart b p * v.chart b p * (u.chart b p * v.chart b p) := by
      have hrew1 : u.chart b p * v.chart b p * (u.chart b p * v.chart b p) =
          (u.chart b p) ^ 2 * (v.chart b p) ^ 2 := by ring
      have hrew2 : v.chart b p * v.chart b p = (v.chart b p) ^ 2 := by ring
      rw [hrew1, hrew2]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hu_sq (sq_nonneg _))
    exact mul_nonneg (mul_nonneg (psiStereo2_nonneg p) hpt)
      (le_of_lt (roundAreaWeight2_pos p))
  · rw [psiStereo2_eq_zero_of_ge (not_lt.mp hp)]; simp

lemma sphereSobolevInner_killWordL_add_le (r : ℕ) (α : List (Fin 3)) (f : SmoothSphereFn) :
    sphereSobolevInner r (killWordL α f) (killWordL α f) ≤
      sphereSobolevInner (r + α.length) f f := by
  induction α generalizing r with
  | nil => simp [killWordL]
  | cons j α ih =>
    simp only [killWordL, LinearMap.comp_apply, List.length_cons]
    have h1 := sphereSobolevInner_killL_le_succ r j (killWordL α f)
    have h2 := ih (r + 1)
    have hlen : r + 1 + α.length = r + (α.length + 1) := by omega
    rw [hlen] at h2
    exact h1.trans h2

lemma sphereSobolevInner_killWord_mul_le {s : ℕ} (hs : 3 ≤ s) :
    ∀ (r : ℕ) (β γ : List (Fin 3)) (u v : SmoothSphereFn),
      r + β.length + γ.length ≤ s →
      sphereSobolevInner r ((killWordL β u) * (killWordL γ v))
        ((killWordL β u) * (killWordL γ v)) ≤
        (13 : ℝ) ^ r * sphereSupConst ^ 2 *
          sphereSobolevInner s u u * sphereSobolevInner s v v := by
  intro r
  induction r with
  | zero =>
    intro β γ u v hlen
    simp only [pow_zero, one_mul]
    have hsplit : 2 + β.length ≤ s ∨ 2 + γ.length ≤ s := by omega
    rcases hsplit with hβ | hγ
    · calc sphereSobolevInner 0 ((killWordL β u) * (killWordL γ v))
            ((killWordL β u) * (killWordL γ v))
          ≤ sphereSupConst ^ 2 *
              sphereSobolevInner 2 (killWordL β u) (killWordL β u) *
              sphereSobolevInner 0 (killWordL γ v) (killWordL γ v) :=
            sphereSobolevInner_zero_mul_le _ _
        _ ≤ sphereSupConst ^ 2 *
              sphereSobolevInner (2 + β.length) u u *
              sphereSobolevInner (0 + γ.length) v v := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_killWordL_add_le 2 β u) (sq_nonneg _))
              (sphereSobolevInner_killWordL_add_le 0 γ v)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
        _ ≤ sphereSupConst ^ 2 * sphereSobolevInner s u u * sphereSobolevInner s v v := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono hβ u) (sq_nonneg _))
              (sphereSobolevInner_mono (by omega) v)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
    · rw [mul_comm (killWordL β u) (killWordL γ v)]
      calc sphereSobolevInner 0 ((killWordL γ v) * (killWordL β u))
            ((killWordL γ v) * (killWordL β u))
          ≤ sphereSupConst ^ 2 *
              sphereSobolevInner 2 (killWordL γ v) (killWordL γ v) *
              sphereSobolevInner 0 (killWordL β u) (killWordL β u) :=
            sphereSobolevInner_zero_mul_le _ _
        _ ≤ sphereSupConst ^ 2 *
              sphereSobolevInner (2 + γ.length) v v *
              sphereSobolevInner (0 + β.length) u u := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_killWordL_add_le 2 γ v) (sq_nonneg _))
              (sphereSobolevInner_killWordL_add_le 0 β u)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
        _ ≤ sphereSupConst ^ 2 * sphereSobolevInner s v v * sphereSobolevInner s u u := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (sphereSobolevInner_mono hγ v) (sq_nonneg _))
              (sphereSobolevInner_mono (by omega) u)
              (sphereSobolevInner_self_nonneg _ _)
              (mul_nonneg (sq_nonneg _) (sphereSobolevInner_self_nonneg _ _))
        _ = sphereSupConst ^ 2 * sphereSobolevInner s u u * sphereSobolevInner s v v := by ring
  | succ r ih =>
    intro β γ u v hlen
    let K : ℝ := (13 : ℝ) ^ r * sphereSupConst ^ 2 *
      sphereSobolevInner s u u * sphereSobolevInner s v v
    simp only [sphereSobolevInner]
    have h0 : sphereSobolevInner r ((killWordL β u) * (killWordL γ v))
        ((killWordL β u) * (killWordL γ v)) ≤ K :=
      ih β γ u v (by omega)
    have hsum :
        (∑ j : Fin 3, sphereSobolevInner r
          (killL j ((killWordL β u) * (killWordL γ v)))
          (killL j ((killWordL β u) * (killWordL γ v)))) ≤ 12 * K := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          sphereSobolevInner r
            (killL j ((killWordL β u) * (killWordL γ v)))
            (killL j ((killWordL β u) * (killWordL γ v))) ≤ 4 * K := by
        intro j _
        rw [killL_mul]
        have h1 : sphereSobolevInner r
            ((killL j (killWordL β u)) * (killWordL γ v))
            ((killL j (killWordL β u)) * (killWordL γ v)) ≤ K :=
          ih (j :: β) γ u v (by simp; omega)
        have h2 : sphereSobolevInner r
            ((killWordL β u) * (killL j (killWordL γ v)))
            ((killWordL β u) * (killL j (killWordL γ v))) ≤ K :=
          ih β (j :: γ) u v (by simp; omega)
        have hadd := sphereSobolevInner_add_self_le r
          ((killL j (killWordL β u)) * (killWordL γ v))
          ((killWordL β u) * (killL j (killWordL γ v)))
        linarith
      calc (∑ j : Fin 3, sphereSobolevInner r
              (killL j ((killWordL β u) * (killWordL γ v)))
              (killL j ((killWordL β u) * (killWordL γ v))))
          ≤ ∑ _j : Fin 3, (4 * K) := Finset.sum_le_sum hterm
        _ = 12 * K := by simp; ring
    calc sphereSobolevInner r ((killWordL β u) * (killWordL γ v))
            ((killWordL β u) * (killWordL γ v)) +
          ∑ j : Fin 3, sphereSobolevInner r
            (killL j ((killWordL β u) * (killWordL γ v)))
            (killL j ((killWordL β u) * (killWordL γ v)))
        ≤ K + 12 * K := add_le_add h0 hsum
      _ = (13 : ℝ) ^ (r + 1) * sphereSupConst ^ 2 *
            sphereSobolevInner s u u * sphereSobolevInner s v v := by
          dsimp [K]; rw [pow_succ]; ring

/-- Sobolev Banach-algebra constant `sphereAlgConst s ≥ 1` on `SphereH s` (`s ≥ 3`). -/
noncomputable def sphereAlgConst (s : ℕ) : ℝ :=
  max 1 (Real.sqrt ((13 : ℝ) ^ s) * sphereSupConst)

lemma one_le_sphereAlgConst (s : ℕ) : 1 ≤ sphereAlgConst s :=
  le_max_left 1 _

lemma sphereAlgConst_pos (s : ℕ) : 0 < sphereAlgConst s :=
  lt_of_lt_of_le zero_lt_one (one_le_sphereAlgConst s)

lemma norm_smoothToSphereH_mul_le {s : ℕ} (hs : 3 ≤ s) (u v : SmoothSphereFn) :
    ‖smoothToSphereH s (u * v)‖ ≤
      sphereAlgConst s * ‖smoothToSphereH s u‖ * ‖smoothToSphereH s v‖ := by
  have hsq : ‖smoothToSphereH s (u * v)‖ ^ 2 ≤
      (sphereAlgConst s * ‖smoothToSphereH s u‖ * ‖smoothToSphereH s v‖) ^ 2 := by
    rw [norm_sq_smoothToSphereH, mul_pow, mul_pow, norm_sq_smoothToSphereH,
        norm_sq_smoothToSphereH]
    have h0 := sphereSobolevInner_killWord_mul_le hs s [] [] u v (by simp)
    simp only [killWordL, LinearMap.id_apply] at h0
    have halg_sq : (13 : ℝ) ^ s * sphereSupConst ^ 2 ≤ (sphereAlgConst s) ^ 2 := by
      have h1 : Real.sqrt ((13 : ℝ) ^ s) * sphereSupConst ≤ sphereAlgConst s :=
        le_max_right 1 _
      have h2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) sphereSupConst_nonneg) h1 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h2
    refine h0.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right halg_sq (sphereSobolevInner_self_nonneg s u))
      (sphereSobolevInner_self_nonneg s v)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
       Real.sqrt_sq (mul_nonneg (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) (norm_nonneg _))
         (norm_nonneg _))] at h

lemma opNorm_mulSmoothCLM_le {s : ℕ} (hs : 3 ≤ s) (u : SmoothSphereFn) :
    ‖mulSmoothCLM u s‖ ≤ sphereAlgConst s * ‖smoothToSphereH s u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) (norm_nonneg _)) fun v => ?_
  refine le_of_smoothToSphereH_le
    (continuous_norm.comp (mulSmoothCLM u s).continuous)
    (continuous_const.mul continuous_norm) (fun g => ?_) v
  dsimp only [Function.comp_apply, Pi.mul_apply]
  rw [mulSmoothCLM_smooth]
  exact norm_smoothToSphereH_mul_le hs u g

/-- Continuous bilinear Banach-algebra multiplication on `SphereH s` for all `s ≥ 3`. -/
noncomputable def sphereMulPreLM (s : ℕ) :
    SpherePreH s →ₗ[ℝ] (SphereH s →L[ℝ] SphereH s) where
  toFun u := mulSmoothCLM u.val s
  map_add' u₁ u₂ := by
    apply clm_eq_of_smoothToSphereH_eq
    intro g
    simp [SpherePreH.add_val, add_mul, smoothToSphereH_add]
  map_smul' c u := by
    apply clm_eq_of_smoothToSphereH_eq
    intro g
    simp [SpherePreH.smul_val, smul_mul_assoc, smoothToSphereH_smul]

noncomputable def sphereMulCLM (s : ℕ) (hs : 3 ≤ s) :
    SphereH s →L[ℝ] SphereH s →L[ℝ] SphereH s :=
  extendBilinCompletion
    (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s)
    (sphereMulPreLM s) (sphereAlgConst s) fun u => by
      have h1 := opNorm_mulSmoothCLM_le hs u.val
      have hnorm : ‖smoothToSphereH s u.val‖ = ‖u‖ :=
        (preToSphereHLI s).norm_map u
      rwa [hnorm] at h1

lemma sphereMulCLM_smooth_left {s : ℕ} (hs : 3 ≤ s) (f : SmoothSphereFn) :
    sphereMulCLM s hs (smoothToSphereH s f) = mulSmoothCLM f s := by
  unfold sphereMulCLM
  exact extendBilinCompletion_eq
    (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s)
    UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _)
    (sphereMulPreLM s) (sphereAlgConst s) _ ⟨f⟩

@[simp] lemma sphereMulCLM_smooth {s : ℕ} (hs : 3 ≤ s) (f g : SmoothSphereFn) :
    sphereMulCLM s hs (smoothToSphereH s f) (smoothToSphereH s g) =
      smoothToSphereH s (f * g) := by
  rw [sphereMulCLM_smooth_left, mulSmoothCLM_smooth]

lemma sphereMulCLM_add_left {s : ℕ} (hs : 3 ≤ s) (u₁ u₂ v : SphereH s) :
    sphereMulCLM s hs (u₁ + u₂) v =
      sphereMulCLM s hs u₁ v + sphereMulCLM s hs u₂ v := by
  rw [map_add, _root_.add_apply]

lemma sphereMulCLM_sub_left {s : ℕ} (hs : 3 ≤ s) (u₁ u₂ v : SphereH s) :
    sphereMulCLM s hs (u₁ - u₂) v =
      sphereMulCLM s hs u₁ v - sphereMulCLM s hs u₂ v := by
  rw [map_sub, _root_.sub_apply]

lemma norm_sphereMulCLM_le {s : ℕ} (hs : 3 ≤ s) (u v : SphereH s) :
    ‖sphereMulCLM s hs u v‖ ≤ sphereAlgConst s * ‖u‖ * ‖v‖ := by
  unfold sphereMulCLM
  exact norm_extendBilinCompletion_le
    (UniformSpace.Completion.toComplL : SpherePreH s →L[ℝ] SphereH s)
    UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _)
    (fun p => (preToSphereHLI s).norm_map p)
    (sphereMulPreLM s) (sphereAlgConst s) _ u v

lemma sphereMulCLM_comm {s : ℕ} (hs : 3 ≤ s) (u v : SphereH s) :
    sphereMulCLM s hs u v = sphereMulCLM s hs v u := by
  have heq : sphereMulCLM s hs = (sphereMulCLM s hs).flip :=
    clm_bilin_eq_of_dense (denseRange_smoothToSphereH s) (denseRange_smoothToSphereH s)
      fun f g => by
        change sphereMulCLM s hs (smoothToSphereH s f) (smoothToSphereH s g) =
          sphereMulCLM s hs (smoothToSphereH s g) (smoothToSphereH s f)
        rw [sphereMulCLM_smooth, sphereMulCLM_smooth, mul_comm]
  exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe heq) u)) v

lemma sphereMulCLM_sq_sub_sq {s : ℕ} (hs : 3 ≤ s) (x y : SphereH s) :
    sphereMulCLM s hs x x - sphereMulCLM s hs y y =
      sphereMulCLM s hs (x + y) (x - y) := by
  rw [map_sub, sphereMulCLM_add_left, sphereMulCLM_add_left, sphereMulCLM_comm hs y x]
  abel

lemma sphereMulCLM_assoc {s : ℕ} (hs : 3 ≤ s) (u v w : SphereH s) :
    sphereMulCLM s hs (sphereMulCLM s hs u v) w =
      sphereMulCLM s hs u (sphereMulCLM s hs v w) := by
  have h1 : ∀ (f : SmoothSphereFn),
      ((sphereMulCLM s hs).flip w).comp (sphereMulCLM s hs (smoothToSphereH s f)) =
      (sphereMulCLM s hs (smoothToSphereH s f)).comp ((sphereMulCLM s hs).flip w) := by
    intro f
    have hfg : ∀ g : SmoothSphereFn,
        ((sphereMulCLM s hs).flip w) (sphereMulCLM s hs (smoothToSphereH s f) (smoothToSphereH s g)) =
        sphereMulCLM s hs (smoothToSphereH s f) (((sphereMulCLM s hs).flip w) (smoothToSphereH s g)) := by
      intro g
      let L₁ : SphereH s →L[ℝ] SphereH s :=
        sphereMulCLM s hs (smoothToSphereH s (f * g))
      let L₂ : SphereH s →L[ℝ] SphereH s :=
        (sphereMulCLM s hs (smoothToSphereH s f)).comp (sphereMulCLM s hs (smoothToSphereH s g))
      have heq_w := congrFun (congrArg DFunLike.coe
        (clm_eq_of_smoothToSphereH_eq (L₁ := L₁) (L₂ := L₂) fun h => by
          dsimp [L₁, L₂]; simp [mul_assoc])) w
      simpa [L₁, L₂] using heq_w
    exact clm_eq_of_smoothToSphereH_eq hfg
  let B₁ : SphereH s →L[ℝ] SphereH s :=
    ((sphereMulCLM s hs).flip w).comp ((sphereMulCLM s hs).flip v)
  let B₂ : SphereH s →L[ℝ] SphereH s :=
    (sphereMulCLM s hs).flip (sphereMulCLM s hs v w)
  exact congrFun (congrArg DFunLike.coe
    (clm_eq_of_smoothToSphereH_eq (L₁ := B₁) (L₂ := B₂) fun f => by
      dsimp [B₁, B₂]
      exact congrFun (congrArg DFunLike.coe (h1 f)) v)) u

/-- Multiplicative identity `1 ∈ SphereH s`. -/
noncomputable def sphereOneH (s : ℕ) : SphereH s :=
  smoothToSphereH s 1

@[simp] lemma sphereMulCLM_one_left {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) :
    sphereMulCLM s hs (sphereOneH s) u = u := by
  unfold sphereOneH
  rw [sphereMulCLM_smooth_left]
  exact congrFun (congrArg DFunLike.coe
    (clm_eq_of_smoothToSphereH_eq (L₁ := mulSmoothCLM 1 s)
      (L₂ := ContinuousLinearMap.id ℝ (SphereH s)) fun g => by simp)) u

@[simp] lemma sphereMulCLM_one_right {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) :
    sphereMulCLM s hs u (sphereOneH s) = u := by
  rw [sphereMulCLM_comm, sphereMulCLM_one_left]

lemma evalChartH_sphereOneH {s : ℕ} (hs : 2 ≤ s) (b : Bool) (p : Pt2) :
    evalChartH s hs (sphereOneH s) b p = 1 := by
  unfold sphereOneH
  rw [evalChartH_smooth]
  rfl

lemma evalChartH_sphereMulCLM {s : ℕ} (hs : 3 ≤ s) (u v : SphereH s)
    (b : Bool) (p : Pt2) :
    evalChartH s (by omega) (sphereMulCLM s hs u v) b p =
      evalChartH s (by omega) u b p * evalChartH s (by omega) v b p := by
  have hs_nil : ([] : List Bool).length + 2 ≤ s := by simp; omega
  have hbox_ev : ∀ (c : Bool) (q : Pt2) (hq : q ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2),
      evalIterPDerivCLM s [] hs_nil c q hq (sphereMulCLM s hs u v) =
        evalIterPDerivCLM s [] hs_nil c q hq u *
          evalIterPDerivCLM s [] hs_nil c q hq v := by
    intro c q hq
    let ev := evalIterPDerivCLM s [] hs_nil c q hq
    let B₁ : SphereH s →L[ℝ] SphereH s →L[ℝ] ℝ :=
      ((ContinuousLinearMap.compL ℝ (SphereH s) (SphereH s) ℝ) ev).comp (sphereMulCLM s hs)
    let B₂ : SphereH s →L[ℝ] SphereH s →L[ℝ] ℝ :=
      ev.smulRight ev
    have heq := clm_bilin_eq_of_dense (denseRange_smoothToSphereH s) (denseRange_smoothToSphereH s)
      (B₁ := B₁) (B₂ := B₂) fun f g => by
        dsimp [B₁, B₂, ev]
        simp [iterPDeriv]
    exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe heq) u)) v
  unfold evalChartH
  split_ifs with hp
  · exact hbox_ev b p hp
  · exact hbox_ev (!b) (stereoTransition2 p) _

lemma halfTurnCLM_sphereMulCLM {s : ℕ} (hs : 3 ≤ s) (u v : SphereH s) :
    halfTurnCLM s (sphereMulCLM s hs u v) =
      sphereMulCLM s hs (halfTurnCLM s u) (halfTurnCLM s v) := by
  let B₁ : SphereH s →L[ℝ] SphereH s →L[ℝ] SphereH s :=
    ((ContinuousLinearMap.compL ℝ (SphereH s) (SphereH s) (SphereH s))
      (halfTurnCLM s)).comp (sphereMulCLM s hs)
  let B₂ : SphereH s →L[ℝ] SphereH s →L[ℝ] SphereH s :=
    (((ContinuousLinearMap.compL ℝ (SphereH s) (SphereH s) (SphereH s)).flip
      (halfTurnCLM s)).comp (sphereMulCLM s hs)).comp (halfTurnCLM s)
  have heq := clm_bilin_eq_of_dense (denseRange_smoothToSphereH s) (denseRange_smoothToSphereH s)
    (B₁ := B₁) (B₂ := B₂) fun f g => by
      dsimp [B₁, B₂]
      simp [SmoothSphereFn.halfTurnLinear_mul]
  exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe heq) u)) v

lemma killLH_sphereMulCLM {s : ℕ} (hs : 3 ≤ s) (j : Fin 3) (u v : SphereH (s + 1)) :
    killLH j s (sphereMulCLM (s + 1) (by omega) u v) =
      sphereMulCLM s hs (killLH j s u) (sphereIncl (s + 1) s (Nat.le_succ s) v) +
      sphereMulCLM s hs (sphereIncl (s + 1) s (Nat.le_succ s) u) (killLH j s v) := by
  let B₁ : SphereH (s + 1) →L[ℝ] SphereH (s + 1) →L[ℝ] SphereH s :=
    ((ContinuousLinearMap.compL ℝ (SphereH (s + 1)) (SphereH (s + 1)) (SphereH s))
      (killLH j s)).comp (sphereMulCLM (s + 1) (by omega))
  let B₂ : SphereH (s + 1) →L[ℝ] SphereH (s + 1) →L[ℝ] SphereH s :=
    (((ContinuousLinearMap.compL ℝ (SphereH (s + 1)) (SphereH s) (SphereH s)).flip
      (sphereIncl (s + 1) s (Nat.le_succ s))).comp (sphereMulCLM s hs)).comp (killLH j s) +
    (((ContinuousLinearMap.compL ℝ (SphereH (s + 1)) (SphereH s) (SphereH s)).flip
      (killLH j s)).comp (sphereMulCLM s hs)).comp (sphereIncl (s + 1) s (Nat.le_succ s))
  have heq := clm_bilin_eq_of_dense
    (denseRange_smoothToSphereH (s + 1)) (denseRange_smoothToSphereH (s + 1))
    (B₁ := B₁) (B₂ := B₂) fun f g => by
      dsimp [B₁, B₂]
      simp [killL_mul, smoothToSphereH_add]
  exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe heq) u)) v

/-- Algebra power `u^n` in `SphereH s` (`s ≥ 3`). -/
noncomputable def spherePow (s : ℕ) (hs : 3 ≤ s) (u : SphereH s) : ℕ → SphereH s
  | 0 => sphereOneH s
  | n + 1 => sphereMulCLM s hs u (spherePow s hs u n)

lemma norm_spherePow_succ_le {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) (n : ℕ) :
    ‖spherePow s hs u (n + 1)‖ ≤ (sphereAlgConst s) ^ n * ‖u‖ ^ (n + 1) := by
  induction n with
  | zero =>
    simp [spherePow]
  | succ n ih =>
    simp only [spherePow]
    calc ‖sphereMulCLM s hs u (sphereMulCLM s hs u (spherePow s hs u n))‖
        ≤ sphereAlgConst s * ‖u‖ * ‖spherePow s hs u (n + 1)‖ :=
          norm_sphereMulCLM_le hs u (spherePow s hs u (n + 1))
      _ ≤ sphereAlgConst s * ‖u‖ * ((sphereAlgConst s) ^ n * ‖u‖ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left ih
            (mul_nonneg (le_of_lt (sphereAlgConst_pos s)) (norm_nonneg u))
      _ = (sphereAlgConst s) ^ (n + 1) * ‖u‖ ^ (n + 2) := by
          rw [pow_succ, pow_succ]; ring

lemma evalChartH_spherePow {s : ℕ} (hs : 3 ≤ s) (u : SphereH s) (n : ℕ)
    (b : Bool) (p : Pt2) :
    evalChartH s (by omega) (spherePow s hs u n) b p =
      (evalChartH s (by omega) u b p) ^ n := by
  induction n with
  | zero => simp [spherePow, evalChartH_sphereOneH]
  | succ n ih =>
    simp only [spherePow, evalChartH_sphereMulCLM, ih, pow_succ']

lemma spherePow_sub_eq {s : ℕ} (hs : 3 ≤ s) (u v : SphereH s) :
    ∀ n : ℕ,
      spherePow s hs u n - spherePow s hs v n =
        sphereMulCLM s hs (u - v)
          (∑ k ∈ Finset.range n,
            sphereMulCLM s hs (spherePow s hs u k) (spherePow s hs v (n - 1 - k))) := by
  intro n
  induction n with
  | zero =>
    simp [spherePow]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_one, Nat.sub_zero, map_add]
    have hsplit :
        spherePow s hs u (n + 1) - spherePow s hs v (n + 1) =
          sphereMulCLM s hs u (spherePow s hs u n - spherePow s hs v n) +
          sphereMulCLM s hs (u - v) (spherePow s hs v n) := by
      simp only [spherePow]
      rw [map_sub, sphereMulCLM_sub_left]
      abel
    rw [hsplit, ih]
    congr 1
    · rw [← sphereMulCLM_assoc hs u (u - v),
          sphereMulCLM_comm hs u (u - v),
          sphereMulCLM_assoc hs (u - v) u]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub : n - (k + 1) = n - 1 - k := by omega
      rw [hsub, ← sphereMulCLM_assoc hs u (spherePow s hs u k)]
      rfl
    · simp [spherePow]

lemma norm_spherePow_add_two_sub_le {s : ℕ} (hs : 3 ≤ s) {u v : SphereH s} {R : ℝ}
    (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (n : ℕ) :
    ‖spherePow s hs u (n + 2) - spherePow s hs v (n + 2)‖ ≤
      ((n : ℝ) + 2) * (sphereAlgConst s) ^ (n + 1) * R ^ n *
        (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let B := sphereAlgConst s
  have hB1 : 1 ≤ B := one_le_sphereAlgConst s
  have hB_pos : 0 < B := sphereAlgConst_pos s
  rw [spherePow_sub_eq hs u v (n + 2)]
  calc ‖sphereMulCLM s hs (u - v)
          (∑ k ∈ Finset.range (n + 2),
            sphereMulCLM s hs (spherePow s hs u k) (spherePow s hs v (n + 1 - k)))‖
      ≤ B * ‖u - v‖ *
          ‖∑ k ∈ Finset.range (n + 2),
            sphereMulCLM s hs (spherePow s hs u k) (spherePow s hs v (n + 1 - k))‖ :=
        norm_sphereMulCLM_le hs _ _
    _ ≤ B * ‖u - v‖ *
          ∑ k ∈ Finset.range (n + 2),
            ‖sphereMulCLM s hs (spherePow s hs u k) (spherePow s hs v (n + 1 - k))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _)
          (mul_nonneg (le_of_lt hB_pos) (norm_nonneg _))
    _ ≤ B * ‖u - v‖ *
          ∑ _k ∈ Finset.range (n + 2), (B ^ n * R ^ n * (‖u‖ + ‖v‖)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_)
          (mul_nonneg (le_of_lt hB_pos) (norm_nonneg _))
        have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp only [spherePow, sphereMulCLM_one_left, Nat.sub_zero]
          calc ‖spherePow s hs v (n + 1)‖
              ≤ B ^ n * ‖v‖ ^ (n + 1) := norm_spherePow_succ_le hs v n
            _ = B ^ n * ‖v‖ ^ n * ‖v‖ := by rw [pow_succ]; ring
            _ ≤ B ^ n * R ^ n * (‖u‖ + ‖v‖) := by
                refine mul_le_mul
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv n)
                    (pow_nonneg (le_of_lt hB_pos) n))
                  (by linarith [norm_nonneg u]) (norm_nonneg v)
                  (mul_nonneg (pow_nonneg (le_of_lt hB_pos) n) (pow_nonneg hR n))
        · by_cases htop : k = n + 1
          · subst htop
            simp only [Nat.sub_self, spherePow, sphereMulCLM_one_right]
            calc ‖sphereMulCLM s hs u (spherePow s hs u n)‖
                ≤ B ^ n * ‖u‖ ^ (n + 1) := norm_spherePow_succ_le hs u n
              _ = B ^ n * ‖u‖ ^ n * ‖u‖ := by rw [pow_succ]; ring
              _ ≤ B ^ n * R ^ n * (‖u‖ + ‖v‖) := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu n)
                      (pow_nonneg (le_of_lt hB_pos) n))
                    (by linarith [norm_nonneg v]) (norm_nonneg u)
                    (mul_nonneg (pow_nonneg (le_of_lt hB_pos) n) (pow_nonneg hR n))
          · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk_pos)
            have hm_pos : 0 < n + 1 - (k' + 1) := by omega
            obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm_pos)
            have hsum_idx : k' + (m' + 1) = n := by omega
            rw [hm']
            calc ‖sphereMulCLM s hs (spherePow s hs u (k' + 1)) (spherePow s hs v (m' + 1))‖
                ≤ B * ‖spherePow s hs u (k' + 1)‖ * ‖spherePow s hs v (m' + 1)‖ :=
                  norm_sphereMulCLM_le hs _ _
              _ ≤ B * (B ^ k' * ‖u‖ ^ (k' + 1)) * (B ^ m' * ‖v‖ ^ (m' + 1)) := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_left (norm_spherePow_succ_le hs u k') (le_of_lt hB_pos))
                    (norm_spherePow_succ_le hs v m')
                    (norm_nonneg _)
                    (mul_nonneg (le_of_lt hB_pos)
                      (mul_nonneg (pow_nonneg (le_of_lt hB_pos) k') (pow_nonneg (norm_nonneg u) _)))
              _ = B ^ (k' + (m' + 1)) * (‖u‖ ^ k' * ‖v‖ ^ (m' + 1)) * ‖u‖ := by
                  rw [pow_add, pow_add, pow_one, pow_succ]; ring
              _ ≤ B ^ n * R ^ n * (‖u‖ + ‖v‖) := by
                  rw [hsum_idx]
                  have hR_prod : ‖u‖ ^ k' * ‖v‖ ^ (m' + 1) ≤ R ^ n := by
                    calc ‖u‖ ^ k' * ‖v‖ ^ (m' + 1)
                        ≤ R ^ k' * R ^ (m' + 1) :=
                          mul_le_mul
                            (pow_le_pow_left₀ (norm_nonneg u) hu k')
                            (pow_le_pow_left₀ (norm_nonneg v) hv (m' + 1))
                            (pow_nonneg (norm_nonneg v) _)
                            (pow_nonneg hR k')
                      _ = R ^ n := by rw [← pow_add, hsum_idx]
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_left hR_prod (pow_nonneg (le_of_lt hB_pos) n))
                    (by linarith [norm_nonneg v]) (norm_nonneg u)
                    (mul_nonneg (pow_nonneg (le_of_lt hB_pos) n) (pow_nonneg hR n))
    _ = ((n : ℝ) + 2) * B ^ (n + 1) * R ^ n * (‖u‖ + ‖v‖) * ‖u - v‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
            pow_succ]
        ring

end TruthMines.SubextremalKerrHorizonGluing
