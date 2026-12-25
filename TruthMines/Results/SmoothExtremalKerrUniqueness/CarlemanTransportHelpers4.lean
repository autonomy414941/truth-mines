module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TruthMines.Results.SmoothExtremalKerrUniqueness.Defs

/-!
# Internal Transverse-Geodesic Flowbox and Wave–Transport Carleman Helpers

Internal helper lemmas supporting `TimelikeKillingCarleman4.lean` without modifying
`TruthMines.DegenerateErgoregionKillingExtension`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Metric Set Topology
open scoped ContDiff BigOperators NNReal

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

lemma exists_smooth_linear_ode_fundamental_fin
    {E_p : Type*} [NormedAddCommGroup E_p] [NormedSpace ℝ E_p] [FiniteDimensional ℝ E_p]
    {m : ℕ} {W_p : Set E_p} (hW_p : IsOpen W_p) {y₀ : E_p} (hy₀ : y₀ ∈ W_p)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {A : E_p × ℝ → Fin m → Fin m → ℝ}
    (hA : ∀ i j : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A p i j) (W_p ×ˢ Ioo (-δ₁) δ₁)) :
    ∃ (r_ode δ_ode : ℝ),
      0 < r_ode ∧ 0 < δ_ode ∧ δ_ode < δ₁ ∧ ball y₀ r_ode ⊆ W_p ∧
      ∀ (δ₂ s_m : ℝ), 0 < δ₂ → δ₂ ≤ δ_ode → s_m ∈ Ioo (-δ₂) δ₂ →
        ∃ Φ : Fin m → E_p × ℝ → (Fin m → ℝ),
          (∀ k i : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Φ k p i)
            (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂)) ∧
          (∀ k : Fin m, ∀ y ∈ ball y₀ r_ode, Φ k (y, s_m) = basisVecFin m k) ∧
          (∀ k : Fin m, ∀ y ∈ ball y₀ r_ode, ∀ s ∈ Ioo (-δ₂) δ₂, ∀ i : Fin m,
            HasDerivAt (fun τ => Φ k (y, τ) i)
              (∑ j : Fin m, A (y, s) i j * Φ k (y, s) j) s) := by
  let Ω_lin : Set (E_p × ℝ × (Fin m → ℝ)) :=
    W_p ×ˢ (Ioo (-δ₁) δ₁ ×ˢ (univ : Set (Fin m → ℝ)))
  have hΩ_lin_open : IsOpen Ω_lin := hW_p.prod (isOpen_Ioo.prod isOpen_univ)
  let F_lin : E_p × ℝ × (Fin m → ℝ) → E_p × ℝ × (Fin m → ℝ) :=
    fun q => ((0 : E_p), (1 : ℝ), fun i => ∑ j : Fin m, A (q.1, q.2.1) i j * q.2.2 j)
  have hF_lin_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_lin Ω_lin := by
    have hproj12 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : E_p × ℝ × (Fin m → ℝ) => (q.1, q.2.1)) Ω_lin :=
      contDiff_fst.contDiffOn.prodMk (contDiff_fst.comp contDiff_snd).contDiffOn
    have hmaps12 : MapsTo (fun q : E_p × ℝ × (Fin m → ℝ) => (q.1, q.2.1))
        Ω_lin (W_p ×ˢ Ioo (-δ₁) δ₁) := fun q hq => ⟨hq.1, hq.2.1⟩
    have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : E_p × ℝ × (Fin m → ℝ) => fun i : Fin m =>
          ∑ j : Fin m, A (q.1, q.2.1) i j * q.2.2 j) Ω_lin := by
      rw [contDiffOn_pi]
      intro i
      refine ContDiffOn.sum fun j _ => ?_
      have hAij : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : E_p × ℝ × (Fin m → ℝ) => A (q.1, q.2.1) i j) Ω_lin :=
        ((hA i j).comp hproj12 hmaps12).congr fun _ _ => rfl
      have hqj : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : E_p × ℝ × (Fin m → ℝ) => q.2.2 j) Ω_lin :=
        ((ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).contDiff.comp
          (contDiff_snd.comp contDiff_snd)).contDiffOn
      exact hAij.mul hqj
    exact contDiffOn_const.prodMk (contDiffOn_const.prodMk hw_cd)
  have h0_mem : (y₀, ((0 : ℝ), (0 : Fin m → ℝ))) ∈ Ω_lin :=
    ⟨hy₀, ⟨by linarith, by linarith⟩, trivial⟩
  obtain ⟨r₀, ε₀, ψ, hr₀, hε₀, hball_sub, hψ_cd, hψ0, hψ_ode⟩ :=
    exists_smooth_ode_flow hΩ_lin_open hF_lin_cd (y₀, (0, 0)) h0_mem
  let r_ode : ℝ := r₀ / 2
  let δ_ode : ℝ := min (δ₁ / 2) (min (r₀ / 4) (ε₀ / 4))
  have hr_ode_pos : 0 < r_ode := half_pos hr₀
  have hδ_ode_pos : 0 < δ_ode :=
    lt_min (half_pos hδ₁) (lt_min (by positivity) (by positivity))
  have hδ_ode_lt : δ_ode < δ₁ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hball_Wp : ball y₀ r_ode ⊆ W_p := by
    intro y hy
    have hmem : (y, ((0 : ℝ), (0 : Fin m → ℝ))) ∈ ball (y₀, (0, 0)) r₀ := by
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
      simp only [dist_self]
      exact max_lt (lt_trans (mem_ball.mp hy) (half_lt_self hr₀)) (max_lt hr₀ hr₀)
    exact (hball_sub hmem).1
  refine ⟨r_ode, δ_ode, hr_ode_pos, hδ_ode_pos, hδ_ode_lt, hball_Wp, ?_⟩
  intro δ₂ s_m hδ₂_pos hδ₂_le hs_m
  let c : ℝ := r₀ / 2
  have hc_pos : 0 < c := half_pos hr₀
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hinit_in_ball : ∀ (k : Fin m), ∀ y ∈ ball y₀ r_ode,
      (y, (s_m, c • basisVecFin m k)) ∈ ball (y₀, (0, 0)) r₀ := by
    intro k y hy
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    have hy_lt : dist y y₀ < r₀ := lt_trans (mem_ball.mp hy) (half_lt_self hr₀)
    have hs_lt : dist s_m 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have h1 : δ₂ ≤ r₀ / 4 :=
        hδ₂_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact ⟨by linarith [hs_m.1, hr₀], by linarith [hs_m.2, hr₀]⟩
    have hw_lt : dist (c • basisVecFin m k) 0 < r₀ := by
      rw [dist_zero_right, pi_norm_lt_iff hr₀]
      intro i
      simp only [Pi.smul_apply, basisVecFin, smul_eq_mul, Real.norm_eq_abs]
      split_ifs
      · rw [mul_one, abs_of_pos hc_pos]; exact half_lt_self hr₀
      · rw [mul_zero, abs_zero]; exact hr₀
    exact max_lt hy_lt (max_lt hs_lt hw_lt)
  have htime_in_Ioo : ∀ s ∈ Ioo (-δ₂) δ₂, s - s_m ∈ Ioo (-ε₀) ε₀ := by
    intro s hs
    have h1 : δ₂ ≤ ε₀ / 4 :=
      hδ₂_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith [hs.1, hs_m.2, hε₀], by linarith [hs.2, hs_m.1, hε₀]⟩
  -- Along `ψ (y, (s_m, w₀)) t`, the first component is constantly `y` and the second is `s_m + t`
  have hψ_fst_snd : ∀ (k : Fin m), ∀ y ∈ ball y₀ r_ode, ∀ t ∈ Ioo (-ε₀) ε₀,
      (ψ (y, (s_m, c • basisVecFin m k)) t).1 = y ∧
      (ψ (y, (s_m, c • basisVecFin m k)) t).2.1 = s_m + t := by
    intro k y hy t ht
    let q_init := (y, (s_m, c • basisVecFin m k))
    have hq_mem : q_init ∈ ball (y₀, (0, 0)) r₀ := hinit_in_ball k y hy
    have h0_in : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, by linarith⟩
    have hd_fst : ∀ τ ∈ Ioo (-ε₀) ε₀,
        HasDerivAt (fun u => (ψ q_init u).1) (0 : E_p) τ := fun τ hτ =>
      (ContinuousLinearMap.fst ℝ E_p (ℝ × (Fin m → ℝ))).hasFDerivAt.comp_hasDerivAt τ
        (hψ_ode q_init hq_mem τ hτ).2
    have hd_snd : ∀ τ ∈ Ioo (-ε₀) ε₀,
        HasDerivAt (fun u => (ψ q_init u).2.1 - (s_m + u)) (0 : ℝ) τ := by
      intro τ hτ
      have h1 : HasDerivAt (fun u => (ψ q_init u).2.1) (1 : ℝ) τ :=
        ((ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ)).comp
          (ContinuousLinearMap.snd ℝ E_p (ℝ × (Fin m → ℝ)))).hasFDerivAt.comp_hasDerivAt τ
          (hψ_ode q_init hq_mem τ hτ).2
      have h2 : HasDerivAt (fun u : ℝ => s_m + u) (1 : ℝ) τ := by
        simpa using (hasDerivAt_id' τ).const_add s_m
      convert h1.sub h2 using 1
      ring
    have hfst_eq : (ψ q_init t).1 = (ψ q_init 0).1 := by
      refine (convex_Ioo (-ε₀) ε₀).is_const_of_fderivWithin_eq_zero
        (fun τ hτ => (hd_fst τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_) ht h0_in
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ) (hd_fst τ hτ).differentiableAt]
      ext1
      simpa using (hd_fst τ hτ).deriv
    have hsnd_eq : (ψ q_init t).2.1 - (s_m + t) = (ψ q_init 0).2.1 - (s_m + 0) := by
      refine (convex_Ioo (-ε₀) ε₀).is_const_of_fderivWithin_eq_zero
        (fun τ hτ => (hd_snd τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ => ?_) ht h0_in
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ) (hd_snd τ hτ).differentiableAt]
      ext1
      simpa using (hd_snd τ hτ).deriv
    rw [hψ0 q_init hq_mem] at hfst_eq hsnd_eq
    simp only [q_init, add_zero, sub_self] at hfst_eq hsnd_eq
    exact ⟨hfst_eq, sub_eq_zero.mp hsnd_eq⟩
  let Φ : Fin m → E_p × ℝ → (Fin m → ℝ) :=
    fun k p => c⁻¹ • (ψ (p.1, (s_m, c • basisVecFin m k)) (p.2 - s_m)).2.2
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro k i
    let arg_k : E_p × ℝ → (E_p × ℝ × (Fin m → ℝ)) × ℝ :=
      fun p => ((p.1, (s_m, c • basisVecFin m k)), p.2 - s_m)
    have harg_cd : ContDiffOn ℝ (⊤ : ℕ∞) arg_k (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂) :=
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const)).prodMk
        (contDiff_snd.sub contDiff_const) |>.contDiffOn
    have harg_maps : MapsTo arg_k (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂)
        (ball (y₀, (0, 0)) r₀ ×ˢ Ioo (-ε₀) ε₀) :=
      fun p hp => ⟨hinit_in_ball k p.1 hp.1, htime_in_Ioo p.2 hp.2⟩
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry ψ ∘ arg_k) (ball y₀ r_ode ×ˢ Ioo (-δ₂) δ₂) :=
      hψ_cd.comp harg_cd harg_maps
    have hpi : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : E_p × ℝ × (Fin m → ℝ) => c⁻¹ * q.2.2 i) :=
      contDiff_const.mul
        (((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).contDiff).comp
          (contDiff_snd.comp contDiff_snd))
    exact (hpi.comp_contDiffOn hcomp).congr fun p _ => rfl
  · intro k y hy
    dsimp [Φ]
    rw [sub_self, hψ0 _ (hinit_in_ball k y hy), inv_smul_smul₀ hc_ne]
  · intro k y hy s hs i
    let q_init := (y, (s_m, c • basisVecFin m k))
    have hq_mem : q_init ∈ ball (y₀, (0, 0)) r₀ := hinit_in_ball k y hy
    have ht_mem : s - s_m ∈ Ioo (-ε₀) ε₀ := htime_in_Ioo s hs
    have hode_i : HasDerivAt (fun u : ℝ => (ψ q_init u).2.2 i)
        ((F_lin (ψ q_init (s - s_m))).2.2 i) (s - s_m) :=
      (((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ)).comp
          (ContinuousLinearMap.snd ℝ E_p (ℝ × (Fin m → ℝ))))).hasFDerivAt.comp_hasDerivAt
            (s - s_m) (hψ_ode q_init hq_mem (s - s_m) ht_mem).2)
    have hsh : HasDerivAt (fun τ : ℝ => τ - s_m) (1 : ℝ) s := by
      simpa using (hasDerivAt_id' s).sub_const s_m
    have hcoord_i : HasDerivAt (fun τ : ℝ => (ψ q_init (τ - s_m)).2.2 i)
        ((F_lin (ψ q_init (s - s_m))).2.2 i) s := by
      have hc0 : HasDerivAt ((fun u : ℝ => (ψ q_init u).2.2 i) ∘ fun τ : ℝ => τ - s_m)
          (((F_lin (ψ q_init (s - s_m))).2.2 i) * 1) s := HasDerivAt.comp s hode_i hsh
      rw [mul_one] at hc0
      exact hc0
    have hfs := hψ_fst_snd k y hy (s - s_m) ht_mem
    have hrhs : c⁻¹ * ((F_lin (ψ q_init (s - s_m))).2.2 i) =
        ∑ j : Fin m, A (y, s) i j * Φ k (y, s) j := by
      dsimp [F_lin, Φ]
      rw [hfs.1, hfs.2, add_sub_cancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change c⁻¹ * (A (y, s) i j * (ψ q_init (s - s_m)).2.2 j) =
        A (y, s) i j * (c⁻¹ * (ψ q_init (s - s_m)).2.2 j)
      ring
    have hcm := hcoord_i.const_mul c⁻¹
    rw [hrhs] at hcm
    exact hcm

lemma linear_ode_fin_unique_on_Ioo
    {m : ℕ} {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {A : ℝ → Fin m → Fin m → ℝ}
    (hA_cont : ∀ i j : Fin m, ContinuousOn (fun s => A s i j) (Ioo a b))
    {u₁ u₂ : ℝ → (Fin m → ℝ)}
    (hinit : u₁ s₀ = u₂ s₀)
    (hu₁ : ∀ s ∈ Ioo a b, ∀ i : Fin m,
      HasDerivAt (fun τ => u₁ τ i) (∑ j : Fin m, A s i j * u₁ s j) s)
    (hu₂ : ∀ s ∈ Ioo a b, ∀ i : Fin m,
      HasDerivAt (fun τ => u₂ τ i) (∑ j : Fin m, A s i j * u₂ s j) s) :
    ∀ s ∈ Ioo a b, u₁ s = u₂ s := by
  intro s₁ hs₁
  let lo : ℝ := min s₀ s₁
  let hi : ℝ := max s₀ s₁
  have hlo_gt : a < lo := lt_min hs₀.1 hs₁.1
  have hhi_lt : hi < b := max_lt hs₀.2 hs₁.2
  let a' : ℝ := (a + lo) / 2
  let b' : ℝ := (hi + b) / 2
  have ha'_gt : a < a' := by dsimp [a']; linarith
  have ha'_lt_lo : a' < lo := by dsimp [a']; linarith
  have hhi_lt_b' : hi < b' := by dsimp [b']; linarith
  have hb'_lt : b' < b := by dsimp [b']; linarith
  have hIcc_sub : Icc a' b' ⊆ Ioo a b :=
    fun s hs => ⟨lt_of_lt_of_le ha'_gt hs.1, lt_of_le_of_lt hs.2 hb'_lt⟩
  let B_fn : ℝ → ℝ := fun s => ∑ i : Fin m, ∑ j : Fin m, |A s i j|
  have hB_cont : ContinuousOn B_fn (Icc a' b') :=
    continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => ((hA_cont i j).mono hIcc_sub).abs
  have hIcc_ne : (Icc a' b').Nonempty := ⟨s₀, ⟨le_of_lt (lt_of_lt_of_le ha'_lt_lo (min_le_left _ _)),
    le_of_lt (lt_of_le_of_lt (le_max_left _ _) hhi_lt_b')⟩⟩
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hB_cont
  let K_real : ℝ := max (B_fn s_max) 0
  have hK_nn : 0 ≤ K_real := le_max_right _ _
  let K_lip : ℝ≥0 := ⟨K_real, hK_nn⟩
  let v_lin : ℝ → (Fin m → ℝ) → (Fin m → ℝ) :=
    fun s w i => ∑ j : Fin m, A s i j * w j
  have hlip : ∀ s ∈ Ioo a' b', LipschitzOnWith K_lip (v_lin s) univ := by
    intro s hs
    have hs_Icc : s ∈ Icc a' b' := Ioo_subset_Icc_self hs
    have hBs : B_fn s ≤ K_real := (hs_max hs_Icc).trans (le_max_left _ _)
    refine LipschitzWith.lipschitzOnWith ?_
    apply LipschitzWith.of_dist_le_mul
    intro w₁ w₂
    rw [dist_eq_norm, dist_eq_norm]
    change ‖v_lin s w₁ - v_lin s w₂‖ ≤ K_real * ‖w₁ - w₂‖
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))]
    intro i
    simp only [v_lin, Pi.sub_apply, Real.norm_eq_abs, ← Finset.sum_sub_distrib, ← mul_sub]
    calc
      |∑ j : Fin m, A s i j * (w₁ j - w₂ j)|
        ≤ ∑ j : Fin m, |A s i j * (w₁ j - w₂ j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |A s i j| * |w₁ j - w₂ j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : Fin m, |A s i j| * ‖w₁ - w₂‖ :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (w₁ - w₂) j) (abs_nonneg _)
      _ = (∑ j : Fin m, |A s i j|) * ‖w₁ - w₂‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ B_fn s * ‖w₁ - w₂‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact Finset.single_le_sum (f := fun k : Fin m => ∑ j : Fin m, |A s k j|)
            (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)
      _ ≤ (K_lip : ℝ) * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hBs (norm_nonneg _)
  have hs₀_in : s₀ ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le ha'_lt_lo (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hhi_lt_b'⟩
  have hs₁_in : s₁ ∈ Ioo a' b' :=
    ⟨lt_of_lt_of_le ha'_lt_lo (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hhi_lt_b'⟩
  have hpi_deriv : ∀ (u : ℝ → Fin m → ℝ) (s : ℝ),
      (∀ i : Fin m, HasDerivAt (fun τ => u τ i) (v_lin s (u s) i) s) →
      HasDerivAt u (v_lin s (u s)) s := by
    intro u s hu
    have hsum : u = fun τ => ∑ i : Fin m, (u τ i) • basisVecFin m i :=
      funext fun τ => vecFin_eq_sum_basisVecFin (u τ)
    have hsum_v : v_lin s (u s) = ∑ i : Fin m, (v_lin s (u s) i) • basisVecFin m i :=
      vecFin_eq_sum_basisVecFin (v_lin s (u s))
    conv => enter [1]; rw [hsum]
    rw [hsum_v]
    exact HasDerivAt.fun_sum fun i _ => (hu i).smul_const (basisVecFin m i)
  exact ODE_solution_unique_of_mem_Ioo hlip hs₀_in
    (fun s hs => ⟨hpi_deriv u₁ s (hu₁ s (hIcc_sub (Ioo_subset_Icc_self hs))), trivial⟩)
    (fun s hs => ⟨hpi_deriv u₂ s (hu₂ s (hIcc_sub (Ioo_subset_Icc_self hs))), trivial⟩)
    hinit hs₁_in

lemma contDiffOn_riemannLow4 {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) (a b c d : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemannLow4 g x a b c d) Ω := by
  unfold riemannLow4
  exact ContDiffOn.sum fun σ _ =>
    (hg a σ).mul (contDiffOn_riemann4 hΩ hg hdet σ b c d)

private lemma hasDerivAt_fiber_of_time_indep
    {W : Set Vec3} (hW : IsOpen W) {h : Vec4 → ℝ}
    (hh_eq : ∀ q ∈ W, ∀ τ : ℝ, h (spacetimePoint4 τ q) = h (spacetimePoint4 0 q))
    {γ : ℝ → Vec3} {s₀ : ℝ} (hγ_mem : γ s₀ ∈ W)
    {L_val : Vec4}
    (hγ_deriv : ∀ i : Fin 3, HasDerivAt (fun s => γ s i) (L_val i.succ) s₀)
    (t : ℝ) (hh_diff : DifferentiableAt ℝ h (spacetimePoint4 t (γ s₀))) :
    HasDerivAt (fun s => h (spacetimePoint4 0 (γ s)))
      (∑ μ : Fin 4, L_val μ * pderiv4 μ h (spacetimePoint4 t (γ s₀))) s₀ := by
  have hγ_cont : ContinuousAt γ s₀ :=
    continuousAt_pi.mpr fun i => (hγ_deriv i).continuousAt
  have hev : (fun s => h (spacetimePoint4 0 (γ s))) =ᶠ[nhds s₀]
      (fun s => h (spacetimePoint4 t (γ s))) := by
    filter_upwards [hγ_cont.preimage_mem_nhds (hW.mem_nhds hγ_mem)] with s hs
    exact (hh_eq (γ s) hs t).symm
  have hcurve : ∀ α : Fin 4,
      HasDerivAt (fun s => spacetimePoint4 t (γ s) α)
        (if h0 : α = 0 then 0 else L_val α) s₀ := by
    intro α
    refine Fin.cases ?_ ?_ α
    · simpa [spacetimePoint4] using hasDerivAt_const s₀ t
    · intro i
      simpa [spacetimePoint4] using hγ_deriv i
  have hcomp := hasDerivAt_comp_vec4_curve hh_diff hcurve
  have hp0 : pderiv4 0 h (spacetimePoint4 t (γ s₀)) = 0 :=
    pderiv4_zero_of_time_indep hh_eq (by simpa [stationaryCylinder4] using hγ_mem)
  have hsum_eq :
      (∑ α : Fin 4, (if h0 : α = 0 then (0 : ℝ) else L_val α) *
        pderiv4 α h (spacetimePoint4 t (γ s₀))) =
      ∑ μ : Fin 4, L_val μ * pderiv4 μ h (spacetimePoint4 t (γ s₀)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h0 : α = 0
    · subst h0; simp [hp0]
    · simp [h0]
  rw [hsum_eq] at hcomp
  exact hcomp.congr_of_eventuallyEq hev

private def complIdx1 (i : Fin 3) : Fin 3 :=
  match i with | 0 => 1 | 1 => 0 | 2 => 0

private def complIdx2 (i : Fin 3) : Fin 3 :=
  match i with | 0 => 2 | 1 => 2 | 2 => 1

private lemma complIdx_ne (i : Fin 3) :
    complIdx1 i ≠ complIdx2 i ∧ complIdx1 i ≠ i ∧ complIdx2 i ≠ i := by
  fin_cases i <;> decide

def mkFlowZ (y : Fin 2 → ℝ) (s : ℝ) : Vec3 :=
  fun k => match k with | 0 => y 0 | 1 => y 1 | 2 => s

def projFlowY (z : Vec3) : (Fin 2 → ℝ) :=
  fun j => match j with | 0 => z 0 | 1 => z 1

lemma mkFlowZ_eta (z : Vec3) : mkFlowZ (projFlowY z) (z 2) = z := by
  ext k; fin_cases k <;> rfl

lemma projFlowY_mkFlowZ (y : Fin 2 → ℝ) (s : ℝ) : projFlowY (mkFlowZ y s) = y := by
  ext j; fin_cases j <;> rfl

lemma contDiff_mkFlowZ :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => mkFlowZ p.1 p.2) := by
  rw [contDiff_pi]; intro k; fin_cases k
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  · exact contDiff_snd

lemma contDiff_projFlowY : ContDiff ℝ (⊤ : ℕ∞) projFlowY := by
  rw [contDiff_pi]; intro j; fin_cases j
  · exact (coordCLM3 0).contDiff
  · exact (coordCLM3 1).contDiff

lemma exists_stationary_transverse_geodesic_flowbox
    {W_amb V_f : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hV_f_sub : V_f ⊆ W_amb)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_grad : ∃ μ : Fin 4, pderiv4 μ f (spacetimePoint4 0 q₀) ≠ 0) :
    ∃ (V_q' : Set Vec3) (Ψ G : Vec3 → Vec3) (L_all : VecField4) (r_y1 δ₁ : ℝ),
      IsOpen V_q' ∧ q₀ ∈ V_q' ∧ V_q' ⊆ V_f ∧
      0 < r_y1 ∧ 0 < δ₁ ∧
      Ψ 0 = q₀ ∧ G q₀ = 0 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) G V_q' ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => Ψ (mkFlowZ p.1 p.2))
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
        Ψ (mkFlowZ y s) ∈ V_q' ∧ G (Ψ (mkFlowZ y s)) = mkFlowZ y s) ∧
      (∀ q ∈ V_q', Ψ (G q) = q) ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L_all x μ) (stationaryCylinder4 V_q')) ∧
      (∀ q : Vec3, ∀ t : ℝ, L_all (spacetimePoint4 t q) = L_all (spacetimePoint4 0 q)) ∧
      (∀ x ∈ stationaryCylinder4 V_q', covDerivVec4 g L_all L_all x = 0) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
        ∀ i : Fin 3, HasDerivAt (fun τ => Ψ (mkFlowZ y τ) i)
          (L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ) s) ∧
      (∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1,
        StrictMonoOn (fun s => f (spacetimePoint4 0 (Ψ (mkFlowZ y s)))) (Ioo (-δ₁) δ₁)) ∧
      0 < dirDeriv4 f (spacetimePoint4 0 q₀) (L_all (spacetimePoint4 0 q₀)) := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hp₀_Vf : p₀ ∈ stationaryCylinder4 V_f := by simpa [p₀, stationaryCylinder4] using hq₀
  have hUV_open : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4 hV_f
  have hUW_amb_open : IsOpen (stationaryCylinder4 W_amb) := isOpen_stationaryCylinder4 hW_amb
  have hdet_amb : ∀ x ∈ stationaryCylinder4 W_amb, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  obtain ⟨_, _, hchris_time, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  have hp0_f : pderiv4 0 f p₀ = 0 := pderiv4_zero_of_time_indep hf_time hp₀_Vf
  have hex_i0 : ∃ i₀ : Fin 3, pderiv4 i₀.succ f p₀ ≠ 0 := by
    rcases hf_grad with ⟨μ, hμ⟩
    refine Fin.cases (fun h0 => absurd hp0_f h0) (fun i hi => ⟨i, hi⟩) μ hμ
  obtain ⟨i₀, hi₀_ne⟩ := hex_i0
  let a₀ : ℝ := pderiv4 i₀.succ f p₀
  have ha₀_abs_pos : 0 < |a₀| := abs_pos.mpr hi₀_ne
  let sgn₀ : ℝ := if 0 < a₀ then 1 else -1
  have hsgn₀_mul : sgn₀ * pderiv4 i₀.succ f p₀ = |a₀| := by
    change sgn₀ * a₀ = |a₀|
    dsimp [sgn₀]
    split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hi₀_ne)]
  have hsgn₀_ne : sgn₀ ≠ 0 := by dsimp [sgn₀]; split_ifs <;> norm_num
  let v₀ : Vec4 := sgn₀ • basisVec4 i₀.succ
  let j₁ : Fin 3 := complIdx1 i₀
  let j₂ : Fin 3 := complIdx2 i₀
  have hj_ne : j₁ ≠ j₂ ∧ j₁ ≠ i₀ ∧ j₂ ≠ i₀ := complIdx_ne i₀
  let Ω_geo : Set (Vec3 × Vec4) := V_f ×ˢ (univ : Set Vec4)
  have hΩ_geo_open : IsOpen Ω_geo := hV_f.prod isOpen_univ
  let F_geo : Vec3 × Vec4 → Vec3 × Vec4 :=
    fun r =>
      (spatialProj4 r.2,
       fun σ => -∑ α : Fin 4, ∑ β : Fin 4,
         christoffel4 g (spacetimePoint4 0 r.1) σ α β * r.2 α * r.2 β)
  have hF_geo_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_geo Ω_geo := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : Vec3 × Vec4 => spatialProj4 r.2) Ω_geo :=
      (contDiff_spatialProj4.comp contDiff_snd).contDiffOn
    have hsp_maps : MapsTo (fun r : Vec3 × Vec4 => spacetimePoint4 0 r.1)
        Ω_geo (stationaryCylinder4 W_amb) :=
      fun r hr => by simpa [stationaryCylinder4] using hV_f_sub hr.1
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun r : Vec3 × Vec4 => fun σ : Fin 4 =>
          -∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (spacetimePoint4 0 r.1) σ α β * r.2 α * r.2 β) Ω_geo := by
      rw [contDiffOn_pi]; intro σ
      refine ContDiffOn.neg (ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_)
      have hc : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun r : Vec3 × Vec4 => christoffel4 g (spacetimePoint4 0 r.1) σ α β) Ω_geo :=
        (contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb σ α β).comp
          (contDiff_spacetimePoint4_zero.comp contDiff_fst).contDiffOn hsp_maps
      have hvα : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : Vec3 × Vec4 => r.2 α) Ω_geo :=
        ((coordCLM4 α).contDiff.comp contDiff_snd).contDiffOn
      have hvβ : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : Vec3 × Vec4 => r.2 β) Ω_geo :=
        ((coordCLM4 β).contDiff.comp contDiff_snd).contDiffOn
      exact (hc.mul hvα).mul hvβ
    exact h1.prodMk h2
  obtain ⟨r_geo, ε_geo, ψ_geo, hr_geo, hε_geo, _, hψ_geo_cd, hψ_geo0, hψ_geo_ode⟩ :=
    exists_smooth_ode_flow hΩ_geo_open hF_geo_cd (q₀, v₀) ⟨hq₀, trivial⟩
  let q_plane : Vec3 → Vec3 := fun z => q₀ + z 0 • basisVec3 j₁ + z 1 • basisVec3 j₂
  let r_z0 : ℝ := min (r_geo / 4) ε_geo
  have hr_z0_pos : 0 < r_z0 := lt_min (by positivity) hε_geo
  let U_z : Set Vec3 := ball (0 : Vec3) r_z0
  have hq_plane_ball : ∀ z ∈ U_z, (q_plane z, v₀) ∈ ball (q₀, v₀) r_geo := by
    intro z hz
    rw [mem_ball, Prod.dist_eq, dist_self]
    have hz_norm : ‖z‖ < r_geo / 4 :=
      lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_left _ _)
    have hq_dist : dist (q_plane z) q₀ < r_geo := by
      rw [dist_eq_norm]
      have hsub : q_plane z - q₀ = z 0 • basisVec3 j₁ + z 1 • basisVec3 j₂ := by
        dsimp [q_plane]; abel
      rw [hsub]
      have hb1 : ‖basisVec3 j₁‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; simp only [basisVec3, Real.norm_eq_abs]; split_ifs <;> norm_num
      have hb2 : ‖basisVec3 j₂‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; simp only [basisVec3, Real.norm_eq_abs]; split_ifs <;> norm_num
      have hz0 : |z 0| < r_geo / 4 := lt_of_le_of_lt (norm_le_pi_norm z 0) hz_norm
      have hz1 : |z 1| < r_geo / 4 := lt_of_le_of_lt (norm_le_pi_norm z 1) hz_norm
      calc
        ‖z 0 • basisVec3 j₁ + z 1 • basisVec3 j₂‖
          ≤ ‖z 0 • basisVec3 j₁‖ + ‖z 1 • basisVec3 j₂‖ := norm_add_le _ _
        _ = |z 0| * ‖basisVec3 j₁‖ + |z 1| * ‖basisVec3 j₂‖ := by simp [norm_smul]
        _ ≤ |z 0| * 1 + |z 1| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _))
        _ < r_geo := by linarith
    exact max_lt hq_dist hr_geo
  have hz2_Ioo : ∀ z ∈ U_z, z 2 ∈ Ioo (-ε_geo) ε_geo := by
    intro z hz
    have hz_norm : ‖z‖ < ε_geo :=
      lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_right _ _)
    exact abs_lt.mp (lt_of_le_of_lt (norm_le_pi_norm z 2) hz_norm)
  let arg_geo : Vec3 → (Vec3 × Vec4) × ℝ := fun z => ((q_plane z, v₀), z 2)
  have harg_geo_cd : ContDiff ℝ (⊤ : ℕ∞) arg_geo := by
    have hqp : ContDiff ℝ (⊤ : ℕ∞) q_plane :=
      ((contDiff_const.add ((coordCLM3 0).contDiff.smul contDiff_const)).add
        ((coordCLM3 1).contDiff.smul contDiff_const))
    exact (hqp.prodMk contDiff_const).prodMk (coordCLM3 2).contDiff
  have harg_geo_maps : MapsTo arg_geo U_z (ball (q₀, v₀) r_geo ×ˢ Ioo (-ε_geo) ε_geo) :=
    fun z hz => ⟨hq_plane_ball z hz, hz2_Ioo z hz⟩
  let Flow_z : Vec3 → Vec3 × Vec4 := fun z => (uncurry ψ_geo) (arg_geo z)
  have hFlow_z_cd : ContDiffOn ℝ (⊤ : ℕ∞) Flow_z U_z :=
    hψ_geo_cd.comp harg_geo_cd.contDiffOn harg_geo_maps
  let Ψ : Vec3 → Vec3 := fun z => (Flow_z z).1
  have hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U_z := contDiff_fst.comp_contDiffOn hFlow_z_cd
  have h0_Uz : (0 : Vec3) ∈ U_z := mem_ball_self hr_z0_pos
  have hΨ0 : Ψ 0 = q₀ := by
    have hqp0 : q_plane 0 = q₀ := by simp [q_plane]
    change (ψ_geo (q_plane 0, v₀) ((0 : Vec3) 2)).1 = q₀
    have hz20 : ((0 : Vec3) 2) = 0 := rfl
    rw [hqp0, hz20, hψ_geo0 (q₀, v₀) (mem_ball_self hr_geo)]
  have hΨ_maps_Vf : MapsTo Ψ U_z V_f :=
    fun z hz => (hψ_geo_ode (q_plane z, v₀) (hq_plane_ball z hz) (z 2) (hz2_Ioo z hz)).1.1
  have hΨ_diff0 : DifferentiableAt ℝ Ψ 0 :=
    ((hΨ_cd.contDiffAt (isOpen_ball.mem_nhds h0_Uz)).of_le (by simp)).differentiableAt one_ne_zero
  have hfd_b0 : fderiv ℝ Ψ 0 (basisVec3 0) = basisVec3 j₁ := by
    have hline : HasDerivAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 0) (basisVec3 0) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 0)
    have h0_pt : (0 : Vec3) + (0 : ℝ) • basisVec3 0 = 0 := by simp
    have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ 0) ((0 : Vec3) + (0 : ℝ) • basisVec3 0) := by
      rw [h0_pt]; exact hΨ_diff0.hasFDerivAt
    have hcomp := hΨ'.comp_hasDerivAt 0 hline
    have hev : (fun t : ℝ => q₀ + t • basisVec3 j₁) =ᶠ[nhds 0]
        (Ψ ∘ fun t : ℝ => (0 : Vec3) + t • basisVec3 0) := by
      have hcont : ContinuousAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 0) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have h0_nhds : U_z ∈ nhds ((0 : Vec3) + (0 : ℝ) • basisVec3 0) := by
        rw [h0_pt]; exact isOpen_ball.mem_nhds h0_Uz
      filter_upwards [hcont.preimage_mem_nhds h0_nhds] with t ht
      have ht2 : ((0 : Vec3) + t • basisVec3 0) 2 = 0 := by simp [basisVec3]
      have hqp_t : q_plane ((0 : Vec3) + t • basisVec3 0) = q₀ + t • basisVec3 j₁ := by
        simp [q_plane, basisVec3]
      change q₀ + t • basisVec3 j₁ =
        (ψ_geo (q_plane ((0 : Vec3) + t • basisVec3 0), v₀) (((0 : Vec3) + t • basisVec3 0) 2)).1
      rw [ht2, hψ_geo0 _ (hq_plane_ball _ ht), hqp_t]
    have hexact : HasDerivAt (fun t : ℝ => q₀ + t • basisVec3 j₁) (basisVec3 j₁) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 j₁)).const_add q₀
    exact (hcomp.congr_of_eventuallyEq hev).unique hexact
  have hfd_b1 : fderiv ℝ Ψ 0 (basisVec3 1) = basisVec3 j₂ := by
    have hline : HasDerivAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 1) (basisVec3 1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 1)
    have h0_pt : (0 : Vec3) + (0 : ℝ) • basisVec3 1 = 0 := by simp
    have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ 0) ((0 : Vec3) + (0 : ℝ) • basisVec3 1) := by
      rw [h0_pt]; exact hΨ_diff0.hasFDerivAt
    have hcomp := hΨ'.comp_hasDerivAt 0 hline
    have hev : (fun t : ℝ => q₀ + t • basisVec3 j₂) =ᶠ[nhds 0]
        (Ψ ∘ fun t : ℝ => (0 : Vec3) + t • basisVec3 1) := by
      have hcont : ContinuousAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 1) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have h0_nhds : U_z ∈ nhds ((0 : Vec3) + (0 : ℝ) • basisVec3 1) := by
        rw [h0_pt]; exact isOpen_ball.mem_nhds h0_Uz
      filter_upwards [hcont.preimage_mem_nhds h0_nhds] with t ht
      have ht2 : ((0 : Vec3) + t • basisVec3 1) 2 = 0 := by simp [basisVec3]
      have hqp_t : q_plane ((0 : Vec3) + t • basisVec3 1) = q₀ + t • basisVec3 j₂ := by
        simp [q_plane, basisVec3]
      change q₀ + t • basisVec3 j₂ =
        (ψ_geo (q_plane ((0 : Vec3) + t • basisVec3 1), v₀) (((0 : Vec3) + t • basisVec3 1) 2)).1
      rw [ht2, hψ_geo0 _ (hq_plane_ball _ ht), hqp_t]
    have hexact : HasDerivAt (fun t : ℝ => q₀ + t • basisVec3 j₂) (basisVec3 j₂) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 j₂)).const_add q₀
    exact (hcomp.congr_of_eventuallyEq hev).unique hexact
  have hfd_b2 : fderiv ℝ Ψ 0 (basisVec3 2) = sgn₀ • basisVec3 i₀ := by
    have hline : HasDerivAt (fun t : ℝ => (0 : Vec3) + t • basisVec3 2) (basisVec3 2) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec3 2)
    have h0_pt : (0 : Vec3) + (0 : ℝ) • basisVec3 2 = 0 := by simp
    have hΨ' : HasFDerivAt Ψ (fderiv ℝ Ψ 0) ((0 : Vec3) + (0 : ℝ) • basisVec3 2) := by
      rw [h0_pt]; exact hΨ_diff0.hasFDerivAt
    have hcomp := hΨ'.comp_hasDerivAt 0 hline
    have hev : ((ContinuousLinearMap.fst ℝ Vec3 Vec4) ∘ ψ_geo (q₀, v₀)) =ᶠ[nhds 0]
        (Ψ ∘ fun t : ℝ => (0 : Vec3) + t • basisVec3 2) := by
      refine Filter.Eventually.of_forall fun t => ?_
      have ht2 : ((0 : Vec3) + t • basisVec3 2) 2 = t := by simp [basisVec3]
      have hqp_t : q_plane ((0 : Vec3) + t • basisVec3 2) = q₀ := by simp [q_plane, basisVec3]
      change (ψ_geo (q₀, v₀) t).1 =
        (ψ_geo (q_plane ((0 : Vec3) + t • basisVec3 2), v₀) (((0 : Vec3) + t • basisVec3 2) 2)).1
      rw [ht2, hqp_t]
    have hode0 :=
      (ContinuousLinearMap.fst ℝ Vec3 Vec4).hasFDerivAt.comp_hasDerivAt 0
        (hψ_geo_ode (q₀, v₀) (mem_ball_self hr_geo) 0 ⟨by linarith, by linarith⟩).2
    have hF0 : (ContinuousLinearMap.fst ℝ Vec3 Vec4) (F_geo (ψ_geo (q₀, v₀) 0)) =
        sgn₀ • basisVec3 i₀ := by
      rw [hψ_geo0 (q₀, v₀) (mem_ball_self hr_geo)]
      ext k; simp [F_geo, v₀, spatialProj4, basisVec4, basisVec3]
    rw [hF0] at hode0
    exact (hcomp.congr_of_eventuallyEq hev).unique hode0
  have hdet_Ψ : ((fderiv ℝ Ψ 0 : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 := by
    refine det_clm3_ne_zero_of_ker_trivial (fderiv ℝ Ψ 0) ?_
    intro w hw
    have hw_sum : w = w 0 • basisVec3 0 + w 1 • basisVec3 1 + w 2 • basisVec3 2 := by
      have hs := vec3_eq_sum_basisVec3 w
      simpa [Fin.sum_univ_three, add_assoc] using hs
    have himg : fderiv ℝ Ψ 0 w =
        w 0 • basisVec3 j₁ + w 1 • basisVec3 j₂ + (w 2 * sgn₀) • basisVec3 i₀ := by
      conv_lhs => rw [hw_sum]
      simp only [map_add, map_smul, hfd_b0, hfd_b1, hfd_b2, smul_smul]
    rw [hw] at himg
    have hj1_val := congr_fun himg.symm j₁
    have hj2_val := congr_fun himg.symm j₂
    have hi0_val := congr_fun himg.symm i₀
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, basisVec3, smul_eq_mul,
      hj_ne.1, hj_ne.2.1, hj_ne.2.2, Ne.symm hj_ne.1, Ne.symm hj_ne.2.1, Ne.symm hj_ne.2.2,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at hj1_val hj2_val hi0_val
    have hw2 : w 2 = 0 := (mul_eq_zero.mp hi0_val).resolve_right hsgn₀_ne
    ext k; fin_cases k
    · exact hj1_val
    · exact hj2_val
    · exact hw2
  obtain ⟨U_z', V_q', G, hU_z'_open, h0_Uz', hU_z'_sub, hV_q'_open, _,
      hG_cd, hΨ_maps', hG_maps', hGΨ, hΨG⟩ :=
    exists_smooth_local_inverse3 isOpen_ball hΨ_cd h0_Uz hdet_Ψ
  have hVq'_sub_Vf : V_q' ⊆ V_f := by
    intro q hq; rw [← hΨG q hq]; exact hΨ_maps_Vf (hU_z'_sub (hG_maps' hq))
  have hq0_Vq' : q₀ ∈ V_q' := by rw [← hΨ0]; exact hΨ_maps' h0_Uz'
  have hGq0 : G q₀ = 0 := by rw [← hΨ0]; exact hGΨ 0 h0_Uz'
  let L_all : VecField4 := fun x => (Flow_z (G (spatialProj4 x))).2
  have hL_all_time : ∀ q : Vec3, ∀ t : ℝ,
      L_all (spacetimePoint4 t q) = L_all (spacetimePoint4 0 q) := fun _ _ => rfl
  have hG_sp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => G (spatialProj4 x))
      (stationaryCylinder4 V_q') :=
    hG_cd.comp contDiff_spatialProj4.contDiffOn (fun _ hx => hx)
  have hL_all_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L_all x μ) (stationaryCylinder4 V_q') := by
    intro μ
    have hFl : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => Flow_z (G (spatialProj4 x)))
        (stationaryCylinder4 V_q') :=
      hFlow_z_cd.comp hG_sp_cd (fun _ hx => hU_z'_sub (hG_maps' hx))
    exact (((coordCLM4 μ).contDiff.comp contDiff_snd).comp_contDiffOn hFl).congr fun _ _ => rfl
  have hΨ_s_deriv : ∀ (y : Fin 2 → ℝ) (s : ℝ), mkFlowZ y s ∈ U_z' →
      (∀ i : Fin 3, HasDerivAt (fun τ => Ψ (mkFlowZ y τ) i)
        (L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ) s) ∧
      (∀ σ : Fin 4, HasDerivAt (fun τ => L_all (spacetimePoint4 0 (Ψ (mkFlowZ y τ))) σ)
        (-∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g (spacetimePoint4 0 (Ψ (mkFlowZ y s))) σ α β *
            L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) α *
            L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) β) s) := by
    intro y s hzs
    have hzs_Uz : mkFlowZ y s ∈ U_z := hU_z'_sub hzs
    let q_init := (q_plane (mkFlowZ y 0), v₀)
    have hqp_indep : ∀ τ : ℝ, q_plane (mkFlowZ y τ) = q_plane (mkFlowZ y 0) := by
      intro τ; simp [q_plane, mkFlowZ]
    have hq_ball : q_init ∈ ball (q₀, v₀) r_geo := by
      have := hq_plane_ball (mkFlowZ y s) hzs_Uz; rwa [hqp_indep s] at this
    have hs_Ioo : s ∈ Ioo (-ε_geo) ε_geo := by
      simpa [mkFlowZ] using hz2_Ioo (mkFlowZ y s) hzs_Uz
    have hode := (hψ_geo_ode q_init hq_ball s hs_Ioo).2
    have hΨ_eq_all : ∀ τ : ℝ, Ψ (mkFlowZ y τ) = (ψ_geo q_init τ).1 := by
      intro τ
      change (ψ_geo (q_plane (mkFlowZ y τ), v₀) τ).1 = (ψ_geo q_init τ).1
      rw [hqp_indep τ]
    have hL_eq_ev : (fun τ => L_all (spacetimePoint4 0 (Ψ (mkFlowZ y τ)))) =ᶠ[nhds s]
        (fun τ => (ψ_geo q_init τ).2) := by
      have hmk_cont : Continuous (fun τ : ℝ => mkFlowZ y τ) :=
        contDiff_mkFlowZ.continuous.comp (continuous_const.prodMk continuous_id)
      filter_upwards [hmk_cont.continuousAt.preimage_mem_nhds (hU_z'_open.mem_nhds hzs)]
        with τ hτ
      have hsp : spatialProj4 (spacetimePoint4 0 (Ψ (mkFlowZ y τ))) = Ψ (mkFlowZ y τ) :=
        spatialProj4_spacetimePoint4 0 _
      dsimp only [L_all]
      rw [hsp, hGΨ (mkFlowZ y τ) hτ]
      change (ψ_geo (q_plane (mkFlowZ y τ), v₀) τ).2 = (ψ_geo q_init τ).2
      rw [hqp_indep τ]
    have hLs : L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) = (ψ_geo q_init s).2 :=
      hL_eq_ev.self_of_nhds
    constructor
    · intro i
      have hi : HasDerivAt (fun τ => (ψ_geo q_init τ).1 i) ((F_geo (ψ_geo q_init s)).1 i) s :=
        ((coordCLM3 i).comp (ContinuousLinearMap.fst ℝ Vec3 Vec4)).hasFDerivAt.comp_hasDerivAt
          s hode
      simp only [← hΨ_eq_all] at hi
      have hFi : (F_geo (ψ_geo q_init s)).1 i =
          L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) i.succ := by
        dsimp [F_geo, spatialProj4]; rw [hLs]
      rwa [hFi] at hi
    · intro σ
      have hσ : HasDerivAt (fun τ => (ψ_geo q_init τ).2 σ) ((F_geo (ψ_geo q_init s)).2 σ) s :=
        ((coordCLM4 σ).comp (ContinuousLinearMap.snd ℝ Vec3 Vec4)).hasFDerivAt.comp_hasDerivAt
          s hode
      have hσ' : HasDerivAt (fun τ => L_all (spacetimePoint4 0 (Ψ (mkFlowZ y τ))) σ)
          ((F_geo (ψ_geo q_init s)).2 σ) s :=
        hσ.congr_of_eventuallyEq (hL_eq_ev.fun_comp (fun v : Vec4 => v σ))
      have hFσ : (F_geo (ψ_geo q_init s)).2 σ =
          -∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g (spacetimePoint4 0 (Ψ (mkFlowZ y s))) σ α β *
              L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) α *
              L_all (spacetimePoint4 0 (Ψ (mkFlowZ y s))) β := by
        dsimp [F_geo]; rw [← hΨ_eq_all s, ← hLs]
      rwa [hFσ] at hσ'
  have hL_all_geod : ∀ x ∈ stationaryCylinder4 V_q', covDerivVec4 g L_all L_all x = 0 := by
    intro x hx
    let q := spatialProj4 x
    have hq_Vq' : q ∈ V_q' := hx
    let z := G q
    have hz_Uz' : z ∈ U_z' := hG_maps' hq_Vq'
    have hΨz : Ψ z = q := hΨG q hq_Vq'
    have hmk_z : mkFlowZ (projFlowY z) (z 2) ∈ U_z' := by rwa [mkFlowZ_eta z]
    obtain ⟨hγ_d, hL_d⟩ := hΨ_s_deriv (projFlowY z) (z 2) hmk_z
    ext σ
    have hU_Vq'_open : IsOpen (stationaryCylinder4 V_q') := isOpen_stationaryCylinder4 hV_q'_open
    have hx_eq : x = spacetimePoint4 (x 0) (Ψ (mkFlowZ (projFlowY z) (z 2))) := by
      rw [mkFlowZ_eta z, hΨz]; exact (spacetimePoint4_eta x).symm
    have hL_diff : DifferentiableAt ℝ (fun w => L_all w σ)
        (spacetimePoint4 (x 0) (Ψ (mkFlowZ (projFlowY z) (z 2)))) := by
      rw [← hx_eq]
      exact (((hL_all_cd σ).contDiffAt (hU_Vq'_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hchain := hasDerivAt_fiber_of_time_indep hV_q'_open
      (fun r _ τ => congr_fun (hL_all_time r τ) σ)
      (by rw [mkFlowZ_eta z, hΨz]; exact hq_Vq')
      hγ_d (x 0) hL_diff
    have heq_d := hchain.unique (hL_d σ)
    rw [mkFlowZ_eta z, hΨz] at heq_d
    have hxt : x = spacetimePoint4 (x 0) q := (spacetimePoint4_eta x).symm
    unfold covDerivVec4 covDerivAlongVec4
    simp only [Pi.zero_apply]
    rw [hxt, hL_all_time q (x 0), heq_d]
    have hq_amb : q ∈ W_amb := hV_f_sub (hVq'_sub_Vf hq_Vq')
    simp_rw [hchris_time q hq_amb (x 0)]
    simp only [Fin.sum_univ_four]
    ring
  have hLf0 : dirDeriv4 f p₀ (L_all p₀) = |a₀| := by
    have hLp0 : L_all p₀ = v₀ := by
      have hsp0 : spatialProj4 p₀ = q₀ := spatialProj4_spacetimePoint4 0 q₀
      have hqp0 : q_plane 0 = q₀ := by simp [q_plane]
      have hz20 : ((0 : Vec3) 2) = 0 := rfl
      dsimp [L_all]
      rw [hsp0, hGq0]
      change (ψ_geo (q_plane 0, v₀) ((0 : Vec3) 2)).2 = v₀
      rw [hqp0, hz20, hψ_geo0 (q₀, v₀) (mem_ball_self hr_geo)]
    rw [hLp0]
    unfold dirDeriv4
    simp only [v₀, Pi.smul_apply, basisVec4, smul_eq_mul]
    rw [Finset.sum_eq_single i₀.succ]
    · simp; exact hsgn₀_mul
    · intro μ _ hμ; simp [hμ]
    · intro h; exact absurd (Finset.mem_univ _) h
  let Lf_q : Vec3 → ℝ := fun q => dirDeriv4 f (spacetimePoint4 0 q) (L_all (spacetimePoint4 0 q))
  have hLf_q_cont : ContinuousOn Lf_q V_q' := by
    unfold Lf_q dirDeriv4
    refine continuousOn_finsetSum _ fun μ _ => ?_
    have hLm : ContinuousOn (fun q => L_all (spacetimePoint4 0 q) μ) V_q' :=
      (hL_all_cd μ).continuousOn.comp contDiff_spacetimePoint4_zero.continuous.continuousOn
        (fun _ hq => by simpa [stationaryCylinder4] using hq)
    have hfm : ContinuousOn (fun q => pderiv4 μ f (spacetimePoint4 0 q)) V_q' :=
      (contDiffOn_pderiv4_top μ hUV_open hf_cd).continuousOn.comp
        contDiff_spacetimePoint4_zero.continuous.continuousOn
        (fun _ hq => by simpa [stationaryCylinder4] using hVq'_sub_Vf hq)
    exact hLm.mul hfm
  let U_z'' : Set Vec3 := {z ∈ U_z' | |a₀| / 2 < Lf_q (Ψ z)}
  have hU_z''_open : IsOpen U_z'' := by
    have hcont : ContinuousOn (fun z => Lf_q (Ψ z)) U_z' :=
      hLf_q_cont.comp (hΨ_cd.continuousOn.mono hU_z'_sub) hΨ_maps'
    exact hcont.isOpen_inter_preimage hU_z'_open isOpen_Ioi
  have h0_Uz'' : (0 : Vec3) ∈ U_z'' := by
    refine ⟨h0_Uz', ?_⟩
    rw [hΨ0]; change |a₀| / 2 < dirDeriv4 f p₀ (L_all p₀); rw [hLf0]; linarith
  obtain ⟨r_box, hr_box_pos, hball_Uz''⟩ := Metric.isOpen_iff.mp hU_z''_open 0 h0_Uz''
  let r_y1 : ℝ := r_box / 2
  let δ₁ : ℝ := r_box / 2
  have hr_y1_pos : 0 < r_y1 := half_pos hr_box_pos
  have hδ₁_pos : 0 < δ₁ := half_pos hr_box_pos
  have hmkZ_in_Uz'' : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1, ∀ s ∈ Ioo (-δ₁) δ₁,
      mkFlowZ y s ∈ U_z'' := by
    intro y hy s hs
    apply hball_Uz''
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr_box_pos]
    intro k
    have hy_norm : ‖y‖ < r_box / 2 := mem_ball_zero_iff.mp hy
    fin_cases k
    · exact lt_trans (lt_of_le_of_lt (norm_le_pi_norm y 0) hy_norm) (half_lt_self hr_box_pos)
    · exact lt_trans (lt_of_le_of_lt (norm_le_pi_norm y 1) hy_norm) (half_lt_self hr_box_pos)
    · exact lt_trans (abs_lt.mpr hs) (half_lt_self hr_box_pos)
  have hf_strict_mono : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y1,
      StrictMonoOn (fun s => f (spacetimePoint4 0 (Ψ (mkFlowZ y s)))) (Ioo (-δ₁) δ₁) := by
    intro y hy
    have hf_s : ∀ s ∈ Ioo (-δ₁) δ₁,
        HasDerivAt (fun τ => f (spacetimePoint4 0 (Ψ (mkFlowZ y τ))))
          (Lf_q (Ψ (mkFlowZ y s))) s ∧
        |a₀| / 2 < Lf_q (Ψ (mkFlowZ y s)) := by
      intro s hs
      have hzs'' := hmkZ_in_Uz'' y hy s hs
      obtain ⟨hγ_d, _⟩ := hΨ_s_deriv y s hzs''.1
      have hq_Vf : Ψ (mkFlowZ y s) ∈ V_f := hVq'_sub_Vf (hΨ_maps' hzs''.1)
      have hf_diff : DifferentiableAt ℝ f (spacetimePoint4 0 (Ψ (mkFlowZ y s))) :=
        ((hf_cd.contDiffAt (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))).of_le
          (by simp)).differentiableAt one_ne_zero
      exact ⟨hasDerivAt_fiber_of_time_indep hV_f hf_time hq_Vf hγ_d 0 hf_diff, hzs''.2⟩
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ₁) δ₁) ?_ ?_
    · intro s hs
      exact (hf_s s hs).1.differentiableAt.continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      rw [(hf_s s hs).1.deriv]
      exact lt_trans (half_pos ha₀_abs_pos) (hf_s s hs).2
  have hq_box_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × ℝ => Ψ (mkFlowZ p.1 p.2))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) :=
    (hΨ_cd.mono hU_z'_sub).comp contDiff_mkFlowZ.contDiffOn
      (fun p hp => (hmkZ_in_Uz'' p.1 hp.1 p.2 hp.2).1)
  refine ⟨V_q', Ψ, G, L_all, r_y1, δ₁, hV_q'_open, hq0_Vq', hVq'_sub_Vf,
    hr_y1_pos, hδ₁_pos, hΨ0, hGq0, hG_cd, hq_box_cd,
    fun y hy s hs => ⟨hΨ_maps' (hmkZ_in_Uz'' y hy s hs).1, hGΨ _ (hmkZ_in_Uz'' y hy s hs).1⟩,
    hΨG, hL_all_cd, hL_all_time, hL_all_geod,
    fun y hy s hs => (hΨ_s_deriv y s (hmkZ_in_Uz'' y hy s hs).1).1,
    hf_strict_mono,
    by
      have h0p := h0_Uz''.2
      rw [hΨ0] at h0p
      exact lt_trans (half_pos ha₀_abs_pos) h0p⟩

lemma raise_covectorLower4_eq {g : Sym2Field4} {X : VecField4} {x : Vec4}
    (hdet : (g x).det ≠ 0) (ρ : Fin 4) :
    ∑ ν : Fin 4, (g x)⁻¹ ρ ν * covectorLower4 g X x ν = X x ρ := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hdet
  have hmul := Matrix.nonsing_inv_mul (g x) hu
  unfold covectorLower4
  calc
    ∑ ν : Fin 4, (g x)⁻¹ ρ ν * (∑ σ : Fin 4, g x ν σ * X x σ)
      = ∑ σ : Fin 4, (((g x)⁻¹ * g x) ρ σ) * X x σ := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => by ring
    _ = X x ρ := by rw [hmul]; simp [Matrix.one_apply]

lemma geod_second_covDeriv_comb4
    (L : Vec4) (dL : Fin 4 → Fin 4 → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (F : Fin 4 → Fin 4 → ℝ) (dF : Fin 4 → Fin 4 → ℝ) (μ : Fin 4)
    (hgeod : ∀ τ : Fin 4, (∑ α : Fin 4, L α * dL α τ) =
      -∑ α : Fin 4, ∑ β : Fin 4, Γ τ α β * L α * L β) :
    (∑ α : Fin 4, L α * ∑ β : Fin 4, (dL α β * F β μ + L β * dF α β)) -
      (∑ ν : Fin 4, (∑ α : Fin 4, L α * Γ ν α μ) * (∑ β : Fin 4, L β * F β ν)) =
    ∑ α : Fin 4, ∑ β : Fin 4, L α * L β *
      (dF α β - ∑ τ : Fin 4, (Γ τ α β * F τ μ + Γ τ α μ * F β τ)) := by
  have h1 : (∑ α : Fin 4, L α * ∑ β : Fin 4, (dL α β * F β μ + L β * dF α β)) =
      (∑ τ : Fin 4, (∑ α : Fin 4, L α * dL α τ) * F τ μ) +
      (∑ α : Fin 4, ∑ β : Fin 4, L α * L β * dF α β) := by
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ => by ring
    · exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [h1]
  simp_rw [hgeod]
  have h2 : (∑ τ : Fin 4, (-∑ α : Fin 4, ∑ β : Fin 4, Γ τ α β * L α * L β) * F τ μ) =
      -∑ α : Fin 4, ∑ β : Fin 4, ∑ τ : Fin 4, L α * L β * (Γ τ α β * F τ μ) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun τ _ => by ring
  have h3 : (∑ ν : Fin 4, (∑ α : Fin 4, L α * Γ ν α μ) * (∑ β : Fin 4, L β * F β ν)) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ τ : Fin 4, L α * L β * (Γ τ α μ * F β τ) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun τ _ => by ring
  rw [h2, h3]
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.zero {U : Set Vec4} {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) : IsSmoothLinCombOn U fs (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ => by simp⟩

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.basis {U : Set Vec4} {ι : Type*} [Fintype ι]
    (fs : ι → Vec4 → ℝ) (m₀ : ι) : IsSmoothLinCombOn U fs (fs m₀) := by
  classical
  refine ⟨fun m _ => if m = m₀ then 1 else 0, fun _ => contDiffOn_const, fun x _ => ?_⟩
  simp

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.congr {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (heq : ∀ x ∈ U, ψ x = φ x) :
    IsSmoothLinCombOn U fs ψ := by
  rcases hφ with ⟨c, hc, hval⟩
  exact ⟨c, hc, fun x hx => (heq x hx).trans (hval x hx)⟩

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.add {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (hψ : IsSmoothLinCombOn U fs ψ) :
    IsSmoothLinCombOn U fs (fun x => φ x + ψ x) := by
  rcases hφ with ⟨c₁, hc₁, hv₁⟩
  rcases hψ with ⟨c₂, hc₂, hv₂⟩
  refine ⟨fun m x => c₁ m x + c₂ m x, fun m => (hc₁ m).add (hc₂ m), fun x hx => ?_⟩
  dsimp only; rw [hv₁ x hx, hv₂ x hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.neg {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U fs (fun x => -φ x) := by
  rcases hφ with ⟨c, hc, hv⟩
  refine ⟨fun m x => -c m x, fun m => (hc m).neg, fun x hx => ?_⟩
  dsimp only; rw [hv x hx, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.sub {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ ψ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (hψ : IsSmoothLinCombOn U fs ψ) :
    IsSmoothLinCombOn U fs (fun x => φ x - ψ x) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.smul_smooth {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {a φ : Vec4 → ℝ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U fs (fun x => a x * φ x) := by
  rcases hφ with ⟨c, hc, hv⟩
  refine ⟨fun m x => a x * c m x, fun m => ha.mul (hc m), fun x hx => ?_⟩
  dsimp only; rw [hv x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.mul_smooth {U : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ a : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U fs φ) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) :
    IsSmoothLinCombOn U fs (fun x => φ x * a x) :=
  (hφ.smul_smooth ha).congr fun _ _ => mul_comm _ _

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.sum {U : Set Vec4} {ι κ : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} (S : Finset κ) {Φ : κ → Vec4 → ℝ}
    (hΦ : ∀ k ∈ S, IsSmoothLinCombOn U fs (Φ k)) :
    IsSmoothLinCombOn U fs (fun x => ∑ k ∈ S, Φ k x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsSmoothLinCombOn.zero fs
  | @insert k₀ S hk₀ ih =>
    have h1 := hΦ k₀ (Finset.mem_insert_self k₀ S)
    have h2 := ih (fun k hk => hΦ k (Finset.mem_insert_of_mem hk))
    refine (h1.add h2).congr fun x _ => ?_
    rw [Finset.sum_insert hk₀]

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.map_basis {U : Set Vec4} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂]
    {fs : ι₁ → Vec4 → ℝ} {gs : ι₂ → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hfg : ∀ m : ι₁, IsSmoothLinCombOn U gs (fs m))
    (hφ : IsSmoothLinCombOn U fs φ) :
    IsSmoothLinCombOn U gs φ := by
  rcases hφ with ⟨c, hc, hv⟩
  refine (IsSmoothLinCombOn.sum Finset.univ (Φ := fun m x => c m x * fs m x)
    fun m _ => (hfg m).smul_smooth (hc m)).congr fun x hx => hv x hx

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.pderiv4_jet {U : Set Vec4} (hU : IsOpen U)
    {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ}
    (hfs_diff : ∀ m : ι, DifferentiableOn ℝ (fs m) U)
    {φ : Vec4 → ℝ} (hφ : IsSmoothLinCombOn U fs φ) (γ : Fin 4) :
    IsSmoothLinCombOn U
      (fun p : ι × Option (Fin 4) =>
        match p.2 with
        | none => fs p.1
        | some μ => pderiv4 μ (fs p.1))
      (pderiv4 γ φ) := by
  let gs : ι × Option (Fin 4) → Vec4 → ℝ := fun p =>
    match p.2 with
    | none => fs p.1
    | some μ => pderiv4 μ (fs p.1)
  rcases hφ with ⟨c, hc, hv⟩
  have hterm : ∀ m : ι, IsSmoothLinCombOn U gs (fun x =>
      pderiv4 γ (c m) x * fs m x + c m x * pderiv4 γ (fs m) x) := by
    intro m
    have h1 : IsSmoothLinCombOn U gs (fun x => pderiv4 γ (c m) x * fs m x) :=
      (IsSmoothLinCombOn.basis gs (m, none)).smul_smooth
        (contDiffOn_pderiv4_top γ hU (hc m))
    have h2 : IsSmoothLinCombOn U gs (fun x => c m x * pderiv4 γ (fs m) x) :=
      (IsSmoothLinCombOn.basis gs (m, some γ)).smul_smooth (hc m)
    exact h1.add h2
  refine (IsSmoothLinCombOn.sum Finset.univ (fun m _ => hterm m)).congr fun x hx => ?_
  have hev : φ =ᶠ[nhds x] (fun y => ∑ m : ι, c m y * fs m y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hv y hy
  have hc_d : ∀ m : ι, DifferentiableAt ℝ (c m) x := fun m =>
    (((hc m).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hf_d : ∀ m : ι, DifferentiableAt ℝ (fs m) x := fun m =>
    (hfs_diff m).differentiableAt (hU.mem_nhds hx)
  rw [pderiv4_eq_of_eventuallyEq hev γ,
      pderiv4_sum Finset.univ (fun m _ => (hc_d m).fun_mul (hf_d m)) γ]
  exact Finset.sum_congr rfl fun m _ => pderiv4_mul (hc_d m) (hf_d m) γ

lemma dirDeriv4_pderiv4_comm_vecField
    {U : Set Vec4} (hU : IsOpen U) {L : VecField4} {φ : Vec4 → ℝ}
    (hL_cd : ∀ ρ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => L y ρ) U)
    (hφ_cd : ContDiffOn ℝ 2 φ U)
    {x : Vec4} (hx : x ∈ U) (γ : Fin 4) :
    dirDeriv4 (pderiv4 γ φ) x (L x) =
      pderiv4 γ (fun y => dirDeriv4 φ y (L y)) x -
        ∑ ρ : Fin 4, pderiv4 γ (fun y => L y ρ) x * pderiv4 ρ φ x := by
  unfold dirDeriv4
  have hL_d : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun y => L y ρ) x := fun ρ =>
    (((hL_cd ρ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hφ2 : ContDiffAt ℝ 2 φ x := hφ_cd.contDiffAt (hU.mem_nhds hx)
  have hdφ_d : ∀ ρ : Fin 4, DifferentiableAt ℝ (pderiv4 ρ φ) x := fun ρ =>
    (contDiffAt_pderiv4 ρ hφ2 (n := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [pderiv4_sum Finset.univ (fun ρ _ => (hL_d ρ).fun_mul (hdφ_d ρ)) γ]
  have hexp : (∑ ρ : Fin 4, pderiv4 γ (fun y => L y ρ * pderiv4 ρ φ y) x) =
      (∑ ρ : Fin 4, pderiv4 γ (fun y => L y ρ) x * pderiv4 ρ φ x) +
      (∑ ρ : Fin 4, L x ρ * pderiv4 ρ (pderiv4 γ φ) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (hL_d ρ) (hdφ_d ρ) γ, pderiv4_comm γ ρ hφ2]
  linarith

lemma _root_.TruthMines.DegenerateErgoregionKillingExtension.IsSmoothLinCombOn.abs_le_on_compact
    {U K : Set Vec4} {ι : Type*} [Fintype ι]
    {fs : ι → Vec4 → ℝ} {φ : Vec4 → ℝ}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hφ : IsSmoothLinCombOn U fs φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |φ x| ≤ C * ∑ m : ι, |fs m x| := by
  rcases hφ with ⟨c, hc, hv⟩
  by_cases hKne : K.Nonempty
  · let C_fn : Vec4 → ℝ := fun x => ∑ m : ι, |c m x|
    have hC_cont : ContinuousOn C_fn K :=
      continuousOn_finsetSum Finset.univ fun m _ =>
        ((hc m).continuousOn.mono hKU).abs
    obtain ⟨x_max, hx_max_K, hx_max⟩ := hK.exists_isMaxOn hKne hC_cont
    refine ⟨max 0 (C_fn x_max), le_max_left _ _, fun x hx => ?_⟩
    rw [hv x (hKU hx)]
    calc
      |∑ m : ι, c m x * fs m x|
          ≤ ∑ m : ι, |c m x * fs m x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : ι, |c m x| * |fs m x| :=
          Finset.sum_congr rfl fun m _ => abs_mul _ _
      _ ≤ ∑ m : ι, max 0 (C_fn x_max) * |fs m x| := by
          refine Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hm_le : |c m x| ≤ C_fn x :=
            Finset.single_le_sum (fun m' _ => abs_nonneg (c m' x)) (Finset.mem_univ m)
          exact le_trans (le_trans hm_le (hx_max hx)) (le_max_right _ _)
      _ = max 0 (C_fn x_max) * ∑ m : ι, |fs m x| := (Finset.mul_sum _ _ _).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, le_rfl, fun x hx => by rw [hKne] at hx; exact False.elim hx⟩

lemma dirDeriv4_contract_vec_tensor1
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {v : Tensor04 1}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hv : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ 1 (fun y => v y γ) U)
    {x : Vec4} (hx : x ∈ U) :
    dirDeriv4 (fun y => ∑ β : Fin 4, L y β * v y ![β]) x (L x) =
      (∑ β : Fin 4, covDerivVec4 g L L x β * v x ![β]) +
      (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 1 v x ![μ, β]) := by
  have hU := hg.open_domain
  have hL_d : ∀ β : Fin 4, DifferentiableAt ℝ (fun y => L y β) x := fun β =>
    ((hL β).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hv_d : ∀ β : Fin 4, DifferentiableAt ℝ (fun y => v y ![β]) x := fun β =>
    ((hv ![β]).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  unfold dirDeriv4 covDerivVec4 covDerivAlongVec4
  have hd_sum : ∀ μ : Fin 4,
      pderiv4 μ (fun y => ∑ β : Fin 4, L y β * v y ![β]) x =
        ∑ β : Fin 4, (pderiv4 μ (fun y => L y β) x * v x ![β] +
          L x β * pderiv4 μ (fun y => v y ![β]) x) := by
    intro μ
    rw [pderiv4_sum Finset.univ (fun β _ => (hL_d β).fun_mul (hv_d β)) μ]
    exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_d β) (hv_d β) μ
  have hcov : ∀ μ β : Fin 4,
      covDeriv04 g 1 v x ![μ, β] =
        pderiv4 μ (fun y => v y ![β]) x -
          ∑ τ : Fin 4, christoffel4 g x τ μ β * v x ![τ] := by
    intro μ β
    have hc : (![μ, β] : Fin 2 → Fin 4) = Fin.cons μ ![β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_one]
    have hu : ∀ τ : Fin 4, Function.update (![β] : Fin 1 → Fin 4) 0 τ = ![τ] := by
      intro τ; ext i; fin_cases i; simp
    simp_rw [Matrix.cons_val_zero, hu]
  simp_rw [hd_sum, hcov]
  simp only [Fin.sum_univ_four]; ring

lemma dirDeriv4_contract_vec_tensor2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {T : Tensor04 2}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hT : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => T y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin 4) :
    dirDeriv4 (fun y => ∑ β : Fin 4, L y β * T y ![α, β]) x (L x) -
      ∑ τ : Fin 4, (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) *
        (∑ β : Fin 4, L x β * T x ![τ, β]) =
      (∑ β : Fin 4, covDerivVec4 g L L x β * T x ![α, β]) +
      (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 T x ![μ, α, β]) := by
  have hU := hg.open_domain
  have hL_d : ∀ β : Fin 4, DifferentiableAt ℝ (fun y => L y β) x := fun β =>
    ((hL β).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hT_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => T y ![p, q]) x := fun p q =>
    ((hT ![p, q]).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  unfold dirDeriv4 covDerivVec4 covDerivAlongVec4
  have hd_sum : ∀ μ : Fin 4,
      pderiv4 μ (fun y => ∑ β : Fin 4, L y β * T y ![α, β]) x =
        ∑ β : Fin 4, (pderiv4 μ (fun y => L y β) x * T x ![α, β] +
          L x β * pderiv4 μ (fun y => T y ![α, β]) x) := by
    intro μ
    rw [pderiv4_sum Finset.univ (fun β _ => (hL_d β).fun_mul (hT_d α β)) μ]
    exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_d β) (hT_d α β) μ
  have hcov : ∀ μ β : Fin 4,
      covDeriv04 g 2 T x ![μ, α, β] =
        pderiv4 μ (fun y => T y ![α, β]) x -
          ∑ τ : Fin 4, (christoffel4 g x τ μ α * T x ![τ, β] +
            christoffel4 g x τ μ β * T x ![α, τ]) := by
    intro μ β
    have hc : (![μ, α, β] : Fin 3 → Fin 4) = Fin.cons μ ![α, β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 1 τ = ![α, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, ← Finset.sum_add_distrib]
  simp_rw [hd_sum, hcov]
  simp only [Fin.sum_univ_four]; ring

lemma pderiv4_double_contract_vec_tensor2
    {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U)
    {L : VecField4} {S : Tensor04 2}
    (hL : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => L y μ) U)
    (hS : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => S y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin 4) :
    pderiv4 α (fun y => ∑ μ : Fin 4, ∑ β : Fin 4, L y μ * L y β * S y ![μ, β]) x =
      ∑ μ : Fin 4, ∑ β : Fin 4,
        (covDerivVecSlot4 g L x μ α * L x β * S x ![μ, β] +
         L x μ * covDerivVecSlot4 g L x β α * S x ![μ, β] +
         L x μ * L x β * covDeriv04 g 2 S x ![α, μ, β]) := by
  have hU := hg.open_domain
  have hL_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => L y μ) x := fun μ =>
    ((hL μ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hS_d : ∀ μ β : Fin 4, DifferentiableAt ℝ (fun y => S y ![μ, β]) x := fun μ β =>
    ((hS ![μ, β]).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [pderiv4_sum Finset.univ (fun μ _ => DifferentiableAt.fun_sum fun β _ =>
      ((hL_d μ).fun_mul (hL_d β)).fun_mul (hS_d μ β)) α]
  have hinner : ∀ μ : Fin 4,
      pderiv4 α (fun y => ∑ β : Fin 4, L y μ * L y β * S y ![μ, β]) x =
        ∑ β : Fin 4,
          ((pderiv4 α (fun y => L y μ) x * L x β + L x μ * pderiv4 α (fun y => L y β) x) *
              S x ![μ, β] +
           L x μ * L x β * pderiv4 α (fun y => S y ![μ, β]) x) := by
    intro μ
    rw [pderiv4_sum Finset.univ (fun β _ => ((hL_d μ).fun_mul (hL_d β)).fun_mul (hS_d μ β)) α]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderiv4_mul ((hL_d μ).fun_mul (hL_d β)) (hS_d μ β) α,
        pderiv4_mul (hL_d μ) (hL_d β) α]
  have hcov : ∀ μ β : Fin 4,
      covDeriv04 g 2 S x ![α, μ, β] =
        pderiv4 α (fun y => S y ![μ, β]) x -
          ∑ τ : Fin 4, (christoffel4 g x τ α μ * S x ![τ, β] +
            christoffel4 g x τ α β * S x ![μ, τ]) := by
    intro μ β
    have hc : (![α, μ, β] : Fin 3 → Fin 4) = Fin.cons α ![μ, β] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![μ, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![μ, β] : Fin 2 → Fin 4) 1 τ = ![μ, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, ← Finset.sum_add_distrib]
  simp_rw [hinner, hcov]
  unfold covDerivVecSlot4
  simp only [Fin.sum_univ_four]; ring

lemma ikPi4_and_omega_from_ikB4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    {x : Vec4} (hx : x ∈ U) (α β : Fin 4) :
    lieDerivMetric4 Z g x α β = ikB4 g Z ω_skew x ![α, β] + ikB4 g Z ω_skew x ![β, α] ∧
    ω_skew x α β = ikB4 g Z ω_skew x ![α, β] - ikB4 g Z ω_skew x ![β, α] := by
  have hπ_sym : lieDerivMetric4 Z g x β α = lieDerivMetric4 Z g x α β := by
    unfold lieDerivMetric4
    have hgs : ∀ p q : Fin 4, g x p q = g x q p := fun p q => by
      have := congr_fun (congr_fun (hg.lorentzian x hx).symm q) p
      simpa [Matrix.transpose_apply] using this
    have hdg : pderiv4 0 (fun y => g y β α) x = pderiv4 0 (fun y => g y α β) x ∧
        pderiv4 1 (fun y => g y β α) x = pderiv4 1 (fun y => g y α β) x ∧
        pderiv4 2 (fun y => g y β α) x = pderiv4 2 (fun y => g y α β) x ∧
        pderiv4 3 (fun y => g y β α) x = pderiv4 3 (fun y => g y α β) x := by
      have hev : (fun y => g y β α) =ᶠ[nhds x] (fun y => g y α β) := by
        filter_upwards [hg.open_domain.mem_nhds hx] with y hy
        have := congr_fun (congr_fun (hg.lorentzian y hy).symm α) β
        simpa [Matrix.transpose_apply] using this
      exact ⟨pderiv4_eq_of_eventuallyEq hev 0, pderiv4_eq_of_eventuallyEq hev 1,
             pderiv4_eq_of_eventuallyEq hev 2, pderiv4_eq_of_eventuallyEq hev 3⟩
    simp only [Fin.sum_univ_four]
    rw [hdg.1, hdg.2.1, hdg.2.2.1, hdg.2.2.2]
    simp_rw [hgs 0, hgs 1, hgs 2, hgs 3]
    ring
  have hω := hω_skew x hx α β
  unfold ikB4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> linarith

private lemma deformConnLow4_sub_covDeriv_ikB4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_skew y α β) U)
    {x : Vec4} (hx : x ∈ U) (α β μ : Fin 4) :
    deformConnLow4 g Z x α β μ - covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] =
      (1 / 2 : ℝ) * ikP4 g Z ω_skew x ![α, μ, β] := by
  have hU := hg.open_domain
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    have h1 : ∀ u v : Fin 4, ContDiffOn ℝ 1 (fun y => g y u v) U :=
      fun u v => (hg.smooth u v).of_le (by simp)
    have hdZ1 : ∀ u ρ : Fin 4, ContDiffOn ℝ 1 (pderiv4 u (fun y => Z y ρ)) U :=
      fun u ρ => (contDiffOn_pderiv4_top u hU (hZ ρ)).of_le (by simp)
    have hdg1 : ∀ u : Fin 4, ContDiffOn ℝ 1 (pderiv4 u (fun y => g y p q)) U :=
      fun u => (contDiffOn_pderiv4_top u hU (hg.smooth p q)).of_le (by simp)
    exact ((ContDiffOn.sum fun ρ _ => ((hZ ρ).of_le (by simp)).mul (hdg1 ρ)).add
      (ContDiffOn.sum fun ρ _ => (h1 ρ q).mul (hdZ1 p ρ))).add
      (ContDiffOn.sum fun ρ _ => (h1 p ρ).mul (hdZ1 q ρ))
  -- Direct symmetry of `D_u π_{p, q} = D_u π_{q, p}`
  have hDπ_sym : ∀ u p q : Fin 4,
      covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![p, q]) =
        covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![q, p]) := by
    intro u p q
    rw [covDeriv04_cons, covDeriv04_cons]
    have hev : (fun y => ikPi4 g Z y ![p, q]) =ᶠ[nhds x] (fun y => ikPi4 g Z y ![q, p]) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      dsimp [ikPi4]
      have h1 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hy p q
      have h2 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hy q p
      linarith
    rw [pderiv4_eq_of_eventuallyEq hev u, Fin.sum_univ_two, Fin.sum_univ_two]
    have hu0 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 0 τ = ![τ, s] := by
      intro r s τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 1 τ = ![r, τ] := by
      intro r s τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1]
    have hpt : ∀ r s : Fin 4, ikPi4 g Z x ![r, s] = ikPi4 g Z x ![s, r] := by
      intro r s; dsimp [ikPi4]
      have h1 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hx r s
      have h2 := covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
        (fun ν => (hZ ν).of_le (by simp)) hx s r
      linarith
    have hs1 : ∑ τ : Fin 4, christoffel4 g x τ u p * ikPi4 g Z x ![τ, q] =
        ∑ τ : Fin 4, christoffel4 g x τ u p * ikPi4 g Z x ![q, τ] :=
      Finset.sum_congr rfl fun τ _ => by rw [hpt τ q]
    have hs2 : ∑ τ : Fin 4, christoffel4 g x τ u q * ikPi4 g Z x ![p, τ] =
        ∑ τ : Fin 4, christoffel4 g x τ u q * ikPi4 g Z x ![τ, p] :=
      Finset.sum_congr rfl fun τ _ => by rw [hpt p τ]
    linarith
  -- Linearity `covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] = ½ (D_β π_{αμ} + D_β ω_{αμ})`
  have hDB : covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] =
      (1 / 2 : ℝ) * (covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons β ![α, μ]) +
        covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons β ![α, μ])) := by
    have hc : (![β, α, μ] : Fin 3 → Fin 4) = Fin.cons β ![α, μ] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hd_π : DifferentiableAt ℝ (fun y => lieDerivMetric4 Z g y α μ) x :=
      ((hπ_cd α μ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hd_ω : DifferentiableAt ℝ (fun y => ω_skew y α μ) x :=
      (((hω α μ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd_B : pderiv4 β (fun y => ikB4 g Z ω_skew y ![α, μ]) x =
        (1 / 2 : ℝ) * (pderiv4 β (fun y => ikPi4 g Z y ![α, μ]) x +
          pderiv4 β (fun y => ω_skew y α μ) x) := by
      change pderiv4 β (fun y => (1 / 2 : ℝ) * (lieDerivMetric4 Z g y α μ + ω_skew y α μ)) x = _
      rw [pderiv4_mul (differentiableAt_const _) (hd_π.fun_add hd_ω) β,
          pderiv4_const, zero_mul, zero_add, pderiv4_add hd_π hd_ω β]
      rfl
    rw [hd_B, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    unfold ikB4 ikPi4
    simp only [Fin.sum_univ_four]; dsimp; ring
  unfold deformConnLow4 ikP4
  change (1 / 2 : ℝ) *
      (covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons α ![β, μ]) +
       covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons β ![α, μ]) -
       covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons μ ![α, β])) -
    covDeriv04 g 2 (ikB4 g Z ω_skew) x ![β, α, μ] = _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  dsimp
  rw [hDB, hDπ_sym α β μ, hDπ_sym μ α β]
  ring

private lemma lieDeriv04_eq_covDeriv04
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} {k : ℕ} {V : Tensor04 k}
    {x : Vec4} (hx : x ∈ U) (α : Fin k → Fin 4) :
    lieDeriv04 Z k V x α =
      (∑ σ : Fin 4, Z x σ * covDeriv04 g k V x (Fin.cons σ α)) +
      (∑ j : Fin k, ∑ ρ : Fin 4,
        covDerivVecSlot4 g Z x ρ (α j) * V x (Function.update α j ρ)) := by
  unfold lieDeriv04 covDerivVecSlot4
  simp_rw [covDeriv04_cons]
  have hcs : ∀ ρ σ u : Fin 4, christoffel4 g x ρ u σ = christoffel4 g x ρ σ u :=
    fun ρ σ u => christoffel4_symm_on hg.open_domain
      (fun z hz => (hg.lorentzian z hz).symm) hx ρ u σ
  have hcancel :
      (∑ σ : Fin 4, Z x σ *
        ∑ j : Fin k, ∑ ρ : Fin 4, christoffel4 g x ρ σ (α j) * V x (Function.update α j ρ)) =
      (∑ j : Fin k, ∑ ρ : Fin 4,
        (∑ σ : Fin 4, christoffel4 g x ρ (α j) σ * Z x σ) * V x (Function.update α j ρ)) := by
    trans (∑ j : Fin k, ∑ σ : Fin 4, ∑ ρ : Fin 4,
      Z x σ * (christoffel4 g x ρ σ (α j) * V x (Function.update α j ρ)))
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by rw [hcs ρ σ (α j)]; ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib]
  rw [hcancel]; ring

private lemma covDerivVecSlot4_eq_raise_covDerivCovec4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} (hZ : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U)
    {x : Vec4} (hx : x ∈ U) (ρ u : Fin 4) :
    covDerivVecSlot4 g Z x ρ u =
      ∑ σ : Fin 4, (g x)⁻¹ ρ σ * covDerivCovec4 g Z x u σ := by
  have hU := hg.open_domain
  have hu_det : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun y => g y p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hZ_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => Z y μ) x := fun μ =>
    ((hZ μ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hcov : ∀ σ : Fin 4,
      covDerivCovec4 g Z x u σ =
        ∑ μ : Fin 4, g x σ μ * covDerivVecSlot4 g Z x μ u := by
    intro σ
    unfold covDerivCovec4 covectorLower4 covDerivVecSlot4
    rw [pderiv4_sum Finset.univ (fun μ _ => (hg_d σ μ).fun_mul (hZ_d μ)) u]
    have hexp : (∑ μ : Fin 4, pderiv4 u (fun y => g y σ μ * Z y μ) x) =
        ∑ μ : Fin 4, (pderiv4 u (fun y => g y σ μ) x * Z x μ +
          g x σ μ * pderiv4 u (fun y => Z y μ) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv4_mul (hg_d σ μ) (hZ_d μ) u
    rw [hexp]
    simp_rw [pderiv4_metric_eq_christoffel_sum hg hx u σ]
    simp only [Fin.sum_univ_four]; ring
  have hinv : ∀ μ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * g x σ μ) = if ρ = μ then 1 else 0 := by
    intro μ
    have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu_det) ρ) μ
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  symm
  trans (∑ μ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * g x σ μ) * covDerivVecSlot4 g Z x μ u)
  · trans (∑ σ : Fin 4, ∑ μ : Fin 4, (g x)⁻¹ ρ σ * (g x σ μ * covDerivVecSlot4 g Z x μ u))
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hcov σ, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by ring
  · simp_rw [hinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private def trace014 (g : Sym2Field4) (k : ℕ) (T : Tensor04 (k + 2)) : Tensor04 k :=
  fun y α => ∑ p : Fin 4, ∑ q : Fin 4, (g y)⁻¹ p q * T y (Fin.cons p (Fin.cons q α))

private lemma covDeriv04_trace014
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {k : ℕ} {T : Tensor04 (k + 2)}
    (hT : ∀ γ : Fin (k + 2) → Fin 4, ContDiffOn ℝ 1 (fun y => T y γ) U)
    {x : Vec4} (hx : x ∈ U) (w : Fin 4) (α : Fin k → Fin 4) :
    covDeriv04 g k (trace014 g k T) x (Fin.cons w α) =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * covDeriv04 g (k + 2) T x (Fin.cons w (Fin.cons p (Fin.cons q α))) := by
  have hU := hg.open_domain
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hg_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) x := fun p q =>
    (((hg.smooth p q).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hgi_d : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ p q) x :=
    fun p q => differentiableAt_matrix_inv_entry4 hg_d hu p q
  have hT_d : ∀ γ : Fin (k + 2) → Fin 4, DifferentiableAt ℝ (fun z => T z γ) x :=
    fun γ => ((hT γ).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [covDeriv04_cons]
  unfold trace014
  rw [pderiv4_sum Finset.univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
      (hgi_d p q).fun_mul (hT_d _)) w]
  have hexp_p :
      (∑ p : Fin 4, pderiv4 w (fun y => ∑ q : Fin 4,
        (g y)⁻¹ p q * T y (Fin.cons p (Fin.cons q α))) x) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        pderiv4 w (fun y => (g y)⁻¹ p q) x * T x (Fin.cons p (Fin.cons q α))) +
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pderiv4_sum Finset.univ (fun q _ => (hgi_d p q).fun_mul (hT_d _)) w,
        ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => pderiv4_mul (hgi_d p q) (hT_d _) w
  rw [hexp_p]
  simp_rw [pderiv4_inv_metric_eq_christoffel_sum hg hx w]
  have hrhs_cov :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * covDeriv04 g (k + 2) T x (Fin.cons w (Fin.cons p (Fin.cons q α)))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          (pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x -
            ∑ j : Fin (k + 2), ∑ τ : Fin 4,
              christoffel4 g x τ w ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
                T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j τ))) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [covDeriv04_cons]
  rw [hrhs_cov]
  have hrhs_split : ∀ p q : Fin 4,
      (∑ j : Fin (k + 2), ∑ τ : Fin 4,
        christoffel4 g x τ w ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
          T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j τ)) =
      (∑ τ : Fin 4, christoffel4 g x τ w p * T x (Fin.cons τ (Fin.cons q α))) +
      (∑ τ : Fin 4, christoffel4 g x τ w q * T x (Fin.cons p (Fin.cons τ α))) +
      (∑ j : Fin k, ∑ τ : Fin 4,
        christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))) := by
    intro p q
    rw [Fin.sum_univ_succ (n := k + 1), Fin.sum_univ_succ (n := k)]
    have hu0 : ∀ τ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) 0 τ =
          (Fin.cons τ (Fin.cons q α) : Fin (k + 2) → Fin 4) := by
      intro τ; ext r; refine Fin.cases ?_ ?_ r <;> simp
    have hu1 : ∀ τ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) (0 : Fin (k + 1)).succ τ =
          (Fin.cons p (Fin.cons τ α) : Fin (k + 2) → Fin 4) := by
      intro τ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · simp
        · intro i
          have hne : i.succ.succ ≠ (0 : Fin (k + 1)).succ :=
            Fin.succ_inj.not.mpr (Fin.succ_ne_zero i)
          rw [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
    have hus : ∀ (j : Fin k) (τ : Fin 4),
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j.succ.succ τ =
          (Fin.cons p (Fin.cons q (Function.update α j τ)) : Fin (k + 2) → Fin 4) := by
      intro j τ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · rw [Function.update_of_ne (Fin.succ_inj.not.mpr (Fin.succ_ne_zero j).symm),
              Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
        · intro i; by_cases hij : i = j
          · subst hij; simp
          · have hs1 : i.succ ≠ j.succ := Fin.succ_inj.not.mpr hij
            have hs2 : i.succ.succ ≠ j.succ.succ := Fin.succ_inj.not.mpr hs1
            simp [hij, hs2]
    try simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hu0, hu1, hus]
    ring
  have hrhs_cov2 :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          (pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x -
            ∑ j : Fin (k + 2), ∑ τ : Fin 4,
              christoffel4 g x τ w ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
                T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j τ))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * pderiv4 w (fun y => T y (Fin.cons p (Fin.cons q α))) x) -
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ τ : Fin 4, christoffel4 g x τ w p * T x (Fin.cons τ (Fin.cons q α))) +
           (∑ τ : Fin 4, christoffel4 g x τ w q * T x (Fin.cons p (Fin.cons τ α))))) -
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          (∑ j : Fin k, ∑ τ : Fin 4,
            christoffel4 g x τ w (α j) *
              T x (Fin.cons p (Fin.cons q (Function.update α j τ))))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hrhs_split p q]; ring
  rw [hrhs_cov2]
  have h1 :
      (∑ p : Fin 4, ∑ q : Fin 4,
        -(∑ τ : Fin 4, (christoffel4 g x p w τ * (g x)⁻¹ τ q +
            christoffel4 g x q w τ * (g x)⁻¹ p τ)) *
          T x (Fin.cons p (Fin.cons q α))) =
      -(∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          ((∑ τ : Fin 4, christoffel4 g x τ w p * T x (Fin.cons τ (Fin.cons q α))) +
           (∑ τ : Fin 4, christoffel4 g x τ w q * T x (Fin.cons p (Fin.cons τ α))))) := by
    simp only [Fin.sum_univ_four]; ring
  have h2 :
      (∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ w (α j) *
        ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ j : Fin k, ∑ τ : Fin 4, christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))) := by
    trans (∑ p : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4, ∑ q : Fin 4,
      (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
        T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
    · trans (∑ j : Fin k, ∑ p : Fin 4, ∑ τ : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
      · refine Finset.sum_congr rfl fun j _ => ?_
        trans (∑ τ : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
        · refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ q : Fin 4, ∑ j : Fin k, ∑ τ : Fin 4,
        (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
      · trans (∑ j : Fin k, ∑ q : Fin 4, ∑ τ : Fin 4,
          (g x)⁻¹ p q * (christoffel4 g x τ w (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j τ)))))
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun q _ => by simp_rw [Finset.mul_sum]
  rw [h2]
  linarith

private lemma lieDeriv04_trace014
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} (hZ : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U)
    {k : ℕ} {T : Tensor04 (k + 2)}
    (hT : ∀ γ : Fin (k + 2) → Fin 4, ContDiffOn ℝ 1 (fun y => T y γ) U)
    {x : Vec4} (hx : x ∈ U) (α : Fin k → Fin 4) :
    lieDeriv04 Z k (trace014 g k T) x α =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * lieDeriv04 Z (k + 2) T x (Fin.cons p (Fin.cons q α))) -
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (g x)⁻¹ p q * (g x)⁻¹ ρ σ * lieDerivMetric4 Z g x p σ *
          T x (Fin.cons ρ (Fin.cons q α))) := by
  rw [lieDeriv04_eq_covDeriv04 hg hx α]
  simp_rw [covDeriv04_trace014 hg hT hx _ α]
  have hlie_pq :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * lieDeriv04 Z (k + 2) T x (Fin.cons p (Fin.cons q α))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           (∑ j : Fin (k + 2), ∑ ρ : Fin 4,
             covDerivVecSlot4 g Z x ρ ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
               T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j ρ)))) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [lieDeriv04_eq_covDeriv04 hg hx (Fin.cons p (Fin.cons q α))]
  rw [hlie_pq]
  unfold trace014
  have hexp_rhs : ∀ p q : Fin 4,
      (∑ j : Fin (k + 2), ∑ ρ : Fin 4,
        covDerivVecSlot4 g Z x ρ ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
          T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j ρ)) =
      (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
      (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))) +
      (∑ j : Fin k, ∑ ρ : Fin 4,
        covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) := by
    intro p q
    rw [Fin.sum_univ_succ (n := k + 1), Fin.sum_univ_succ (n := k)]
    have hu0 : ∀ ρ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) 0 ρ =
          (Fin.cons ρ (Fin.cons q α) : Fin (k + 2) → Fin 4) := by
      intro ρ; ext r; refine Fin.cases ?_ ?_ r <;> simp
    have hu1 : ∀ ρ : Fin 4,
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) (0 : Fin (k + 1)).succ ρ =
          (Fin.cons p (Fin.cons ρ α) : Fin (k + 2) → Fin 4) := by
      intro ρ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · simp
        · intro i
          have hne : i.succ.succ ≠ (0 : Fin (k + 1)).succ :=
            Fin.succ_inj.not.mpr (Fin.succ_ne_zero i)
          rw [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
    have hus : ∀ (j : Fin k) (ρ : Fin 4),
        Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j.succ.succ ρ =
          (Fin.cons p (Fin.cons q (Function.update α j ρ)) : Fin (k + 2) → Fin 4) := by
      intro j ρ; ext r; refine Fin.cases ?_ ?_ r
      · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
      · intro s; refine Fin.cases ?_ ?_ s
        · rw [Function.update_of_ne (Fin.succ_inj.not.mpr (Fin.succ_ne_zero j).symm),
              Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
        · intro i; by_cases hij : i = j
          · subst hij; simp
          · have hs1 : i.succ ≠ j.succ := Fin.succ_inj.not.mpr hij
            have hs2 : i.succ.succ ≠ j.succ.succ := Fin.succ_inj.not.mpr hs1
            simp [hij, hs2]
    try simp only [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hu0, hu1, hus]
    ring
  have hlie_pq2 :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           (∑ j : Fin (k + 2), ∑ ρ : Fin 4,
             covDerivVecSlot4 g Z x ρ ((Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j) *
               T x (Function.update (Fin.cons p (Fin.cons q α) : Fin (k + 2) → Fin 4) j ρ)))) =
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
            (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))) +
            (∑ j : Fin k, ∑ ρ : Fin 4,
              covDerivVecSlot4 g Z x ρ (α j) *
                T x (Fin.cons p (Fin.cons q (Function.update α j ρ))))))) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [hexp_rhs p q]
  rw [hlie_pq2]
  have hZ_pull :
      (∑ σ : Fin 4, Z x σ * ∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun σ _ => by ring
  have hj_pull :
      (∑ j : Fin k, ∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ (α j) *
        ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ j : Fin k, ∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) := by
    trans (∑ p : Fin 4, ∑ j : Fin k, ∑ ρ : Fin 4, ∑ q : Fin 4,
      (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
        T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
    · trans (∑ j : Fin k, ∑ p : Fin 4, ∑ ρ : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
      · refine Finset.sum_congr rfl fun j _ => ?_
        trans (∑ ρ : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
        · refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
        · exact Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ q : Fin 4, ∑ j : Fin k, ∑ ρ : Fin 4,
        (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
      · trans (∑ j : Fin k, ∑ q : Fin 4, ∑ ρ : Fin 4,
          (g x)⁻¹ p q * (covDerivVecSlot4 g Z x ρ (α j) *
            T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))))
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun q _ => by simp_rw [Finset.mul_sum]
  have his : ∀ u v : Fin 4, (g x)⁻¹ u v = (g x)⁻¹ v u := fun u v => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) v) u
    simpa [Matrix.transpose_apply] using this
  have hπ_comb :
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
         (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))))) =
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (g x)⁻¹ p q * (g x)⁻¹ ρ σ * lieDerivMetric4 Z g x p σ *
          T x (Fin.cons ρ (Fin.cons q α))) := by
    simp_rw [covDerivVecSlot4_eq_raise_covDerivCovec4 hg hZ hx,
             ← covDerivCovec4_add_swap_eq_lieDerivMetric4 hg hZ hx]
    have hsw2 :
        (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          ∑ ρ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * covDerivCovec4 g Z x q σ) *
            T x (Fin.cons p (Fin.cons ρ α))) =
        (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ p q * (g x)⁻¹ ρ σ * covDerivCovec4 g Z x σ p *
            T x (Fin.cons ρ (Fin.cons q α))) := by
      -- Rename `(p, q, ρ, σ) ↦ (ρ, σ, q, p)` using `g⁻¹` symmetry
      trans (∑ ρ : Fin 4, ∑ q : Fin 4, ∑ σ : Fin 4, ∑ p : Fin 4,
        (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
          T x (Fin.cons ρ (Fin.cons q α)))
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        trans (∑ σ : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4,
          (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
            T x (Fin.cons ρ (Fin.cons q α)))
        · refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        · rw [Finset.sum_comm]
      · trans (∑ q : Fin 4, ∑ p : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
            T x (Fin.cons ρ (Fin.cons q α)))
        · trans (∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ p : Fin 4,
            (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
              T x (Fin.cons ρ (Fin.cons q α)))
          · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun q _ => ?_
            trans (∑ ρ : Fin 4, ∑ p : Fin 4, ∑ σ : Fin 4,
              (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
                T x (Fin.cons ρ (Fin.cons q α)))
            · exact Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
            · exact Finset.sum_comm
        · trans (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            (g x)⁻¹ ρ σ * (g x)⁻¹ q p * covDerivCovec4 g Z x σ p *
              T x (Fin.cons ρ (Fin.cons q α)))
          · exact Finset.sum_comm
          · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
                rw [his q p]; ring
      -- Swap the outer summation indices `q` and `p` via `Finset.sum_comm`:
    have h1 :
        (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
          ∑ ρ : Fin 4, (∑ σ : Fin 4, (g x)⁻¹ ρ σ * covDerivCovec4 g Z x p σ) *
            T x (Fin.cons ρ (Fin.cons q α))) =
        (∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ p q * (g x)⁻¹ ρ σ * covDerivCovec4 g Z x p σ *
            T x (Fin.cons ρ (Fin.cons q α))) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h1, hsw2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hZ_pull, hj_pull]
  have hrhs_expand :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (g x)⁻¹ p q *
          ((∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
           ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
            (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))) +
            (∑ j : Fin k, ∑ ρ : Fin 4,
              covDerivVecSlot4 g Z x ρ (α j) *
                T x (Fin.cons p (Fin.cons q (Function.update α j ρ))))))) =
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ σ : Fin 4, Z x σ * covDeriv04 g (k + 2) T x (Fin.cons σ (Fin.cons p (Fin.cons q α)))) +
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ((∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ p * T x (Fin.cons ρ (Fin.cons q α))) +
         (∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ q * T x (Fin.cons p (Fin.cons ρ α))))) +
      (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p q *
        ∑ j : Fin k, ∑ ρ : Fin 4, covDerivVecSlot4 g Z x ρ (α j) *
          T x (Fin.cons p (Fin.cons q (Function.update α j ρ)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hrhs_expand, hπ_comb]; ring

/-! #### Unified scalar jet basis `(W, ∂W, B, ∂B, Ḃ, ∂Ḃ, P, ∂P)` and Ionescu–Klainerman Lemma 2.8 -/

private lemma mem_ikFullJet_W {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ikW4 g Z ω_skew x α) := by
  have hα : α = ![α 0, α 1, α 2, α 3] := by ext i; fin_cases i <;> rfl
  conv => arg 3; rw [hα]
  exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inl ((α 0, α 1, α 2, α 3), none))

private lemma mem_ikFullJet_pderiv_W {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (μ : Fin 4) (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (pderiv4 μ (fun x => ikW4 g Z ω_skew x α)) := by
  have hα : α = ![α 0, α 1, α 2, α 3] := by ext i; fin_cases i <;> rfl
  conv => arg 3; arg 2; ext x; rw [hα]
  exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inl ((α 0, α 1, α 2, α 3), some μ))

private lemma mem_ikFullJet_B {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ikB4 g Z ω_skew x ![a, b]) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inl (a, b), none))

private lemma mem_ikFullJet_pderiv_B {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (μ a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (pderiv4 μ (fun x => ikB4 g Z ω_skew x ![a, b])) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inl (a, b), some μ))

private lemma mem_ikFullJet_P {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b c : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ikP4 g Z ω_skew x ![a, b, c]) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inr (Sum.inr (a, b, c)), none))

private lemma mem_ikFullJet_trans {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (p : ikTransIdx4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (ikTransField4 g L Z ω_skew p) :=
  IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew) (Sum.inr p)

private lemma mem_ikFullJet_Pi {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => lieDerivMetric4 Z g x a b) :=
  ((mem_ikFullJet_B g L Z ω_skew a b).add (mem_ikFullJet_B g L Z ω_skew b a)).congr
    fun _ hx => (ikPi4_and_omega_from_ikB4 hg hω_skew hx a b).1

private lemma mem_ikFullJet_covDeriv_B {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) (ω_skew : Sym2Field4)
    (u a b : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => covDeriv04 g 2 (ikB4 g Z ω_skew) x (Fin.cons u ![a, b])) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have h1 := mem_ikFullJet_pderiv_B (U := U) g L Z ω_skew u a b
  have h2 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ∑ τ : Fin 4,
        (christoffel4 g x τ u a * ikB4 g Z ω_skew x ![τ, b] +
         christoffel4 g x τ u b * ikB4 g Z ω_skew x ![a, τ])) :=
    IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
      ((mem_ikFullJet_B g L Z ω_skew τ b).smul_smooth
        (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet τ u a)).add
      ((mem_ikFullJet_B g L Z ω_skew a τ).smul_smooth
        (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet τ u b))
  refine (h1.sub h2).congr fun x _ => ?_
  rw [covDeriv04_cons, Fin.sum_univ_two]
  have hu0 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 0 τ = ![τ, b] := by
    intro τ; ext i; fin_cases i <;> simp
  have hu1 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 1 τ = ![a, τ] := by
    intro τ; ext i; fin_cases i <;> simp
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [hu0, hu1, ← Finset.sum_add_distrib]

private lemma mem_ikFullJet_deformConnUp4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_skew y α β) U)
    (a b ρ : Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => deformConnUp4 g Z x a b ρ) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hlow : ∀ μ : Fin 4, IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => deformConnLow4 g Z x a b μ) := by
    intro μ
    have hc : (![b, a, μ] : Fin 3 → Fin 4) = Fin.cons b ![a, μ] := by ext i; fin_cases i <;> rfl
    have hB : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 2 (ikB4 g Z ω_skew) x ![b, a, μ]) := by
      rw [hc]; exact mem_ikFullJet_covDeriv_B hg L Z ω_skew b a μ
    have hP : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => (1 / 2 : ℝ) * ikP4 g Z ω_skew x ![a, μ, b]) :=
      (mem_ikFullJet_P g L Z ω_skew a μ b).smul_smooth contDiffOn_const
    refine (hB.add hP).congr fun x hx => ?_
    have hd := deformConnLow4_sub_covDeriv_ikB4 hg hZ hω hx a b μ
    linarith
  refine (IsSmoothLinCombOn.sum Finset.univ fun μ _ =>
    (hlow μ).smul_smooth
      (contDiffOn_matrix_inv_entry4 hg.open_domain hg.smooth hdet ρ μ)).congr fun x _ => ?_
  rfl

private lemma mem_ikFullJet_lieDerivR {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) (ω_skew : Sym2Field4)
    (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => lieDeriv04 Z 4 (riemannTensor04 g) x α) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hR := fun a b c d => contDiffOn_riemannLow4 hg.open_domain hg.smooth hdet a b c d
  have hgi := fun σ τ => contDiffOn_matrix_inv_entry4 hg.open_domain hg.smooth hdet σ τ
  have hbox : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => boxProdR4 g (ikB4 g Z ω_skew) x α) := by
    unfold boxProdR4
    refine IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
      IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
        (((((mem_ikFullJet_B g L Z ω_skew (α 0) σ).mul_smooth (hR τ (α 1) (α 2) (α 3))).add
           ((mem_ikFullJet_B g L Z ω_skew (α 1) σ).mul_smooth (hR (α 0) τ (α 2) (α 3)))).add
          ((mem_ikFullJet_B g L Z ω_skew (α 2) σ).mul_smooth (hR (α 0) (α 1) τ (α 3)))).add
         ((mem_ikFullJet_B g L Z ω_skew (α 3) σ).mul_smooth (hR (α 0) (α 1) (α 2) τ))).smul_smooth
            (hgi σ τ)
  refine ((mem_ikFullJet_W g L Z ω_skew α).add hbox).congr fun x _ => ?_
  dsimp only [ikW4]; ring

private lemma riemann4_eq_inv_mul_riemannLow4
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {x : Vec4} (hx : x ∈ U) (τ a f c : Fin 4) :
    riemann4 g x τ a f c = ∑ s : Fin 4, (g x)⁻¹ τ s * riemannLow4 g x s a f c := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  unfold riemannLow4
  have hinv : ∀ r : Fin 4, (∑ s : Fin 4, (g x)⁻¹ τ s * g x s r) = if τ = r then 1 else 0 := by
    intro r
    have hm := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g x) hu) τ) r
    simpa [Matrix.mul_apply, Matrix.one_apply] using hm
  symm
  trans (∑ r : Fin 4, (∑ s : Fin 4, (g x)⁻¹ τ s * g x s r) * riemann4 g x r a f c)
  · trans (∑ s : Fin 4, ∑ r : Fin 4, (g x)⁻¹ τ s * (g x s r * riemann4 g x r a f c))
    · exact Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
  · simp_rw [hinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma lieDeriv04_perm (Z : VecField4) {k : ℕ} (e : Equiv.Perm (Fin k))
    (T : Tensor04 k) (x : Vec4) (γ : Fin k → Fin 4) :
    lieDeriv04 Z k (fun y δ => T y (δ ∘ e)) x γ = lieDeriv04 Z k T x (γ ∘ e) := by
  unfold lieDeriv04
  congr 1
  conv_lhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hupd : (Function.update γ (e i) ρ) ∘ e = Function.update (γ ∘ e) i ρ := by
    ext m
    by_cases hm : m = i
    · subst hm; simp
    · have hne : e m ≠ e i := e.injective.ne hm
      simp [hm, hne]
  dsimp only; rw [Function.comp_apply, hupd]

private lemma lieDeriv04_riemann_tensorProd {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (Z : VecField4)
    {x : Vec4} (hx : x ∈ U) (γ : Fin 8 → Fin 4) :
    lieDeriv04 Z 8
      (fun y δ =>
        riemannLow4 g y (δ 0) (δ 1) (δ 2) (δ 3) *
          riemannLow4 g y (δ 4) (δ 5) (δ 6) (δ 7)) x γ =
      lieDeriv04 Z 4 (riemannTensor04 g) x ![γ 0, γ 1, γ 2, γ 3] *
        riemannLow4 g x (γ 4) (γ 5) (γ 6) (γ 7) +
      riemannLow4 g x (γ 0) (γ 1) (γ 2) (γ 3) *
        lieDeriv04 Z 4 (riemannTensor04 g) x ![γ 4, γ 5, γ 6, γ 7] := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_d : ∀ a b c d : Fin 4, DifferentiableAt ℝ (fun y => riemannLow4 g y a b c d) x :=
    fun a b c d => (((contDiffOn_riemannLow4 hU hg.smooth hdet a b c d).contDiffAt
      (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  unfold lieDeriv04 riemannTensor04
  have hp : ∀ σ : Fin 4,
      pderiv4 σ (fun y =>
        riemannLow4 g y (γ 0) (γ 1) (γ 2) (γ 3) *
          riemannLow4 g y (γ 4) (γ 5) (γ 6) (γ 7)) x =
      pderiv4 σ (fun y => riemannLow4 g y (γ 0) (γ 1) (γ 2) (γ 3)) x *
        riemannLow4 g x (γ 4) (γ 5) (γ 6) (γ 7) +
      riemannLow4 g x (γ 0) (γ 1) (γ 2) (γ 3) *
        pderiv4 σ (fun y => riemannLow4 g y (γ 4) (γ 5) (γ 6) (γ 7)) x :=
    fun σ => pderiv4_mul (hR_d _ _ _ _) (hR_d _ _ _ _) σ
  simp_rw [hp]
  conv_lhs => arg 2; rw [Fin.sum_univ_eight]
  conv_rhs => arg 1; arg 1; arg 2; rw [Fin.sum_univ_four]
  conv_rhs => arg 2; arg 2; arg 2; rw [Fin.sum_univ_four]
  have h40 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 0 ρ = ![ρ, q, r, t] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  have h41 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 1 ρ = ![p, ρ, r, t] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  have h42 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 2 ρ = ![p, q, ρ, t] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  have h43 : ∀ (p q r t ρ : Fin 4), Function.update ![p, q, r, t] 3 ρ = ![p, q, r, ρ] := by
    intro p q r t ρ; ext i; fin_cases i <;> simp
  simp_rw [h40, h41, h42, h43]
  have h8 : ∀ (j i : Fin 8) (ρ : Fin 4),
      Function.update γ j ρ i = if i = j then ρ else γ i := fun j i ρ => Function.update_apply γ j ρ i
  simp_rw [h8]
  dsimp
  simp only [Fin.sum_univ_four]; ring

private lemma mem_ikFullJet_lieDeriv_double_trace_perm
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    (L Z : VecField4) {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    (e : Equiv.Perm (Fin 8)) (α : Fin 4 → Fin 4) :
    let RR_e : Tensor04 8 := fun y δ =>
      riemannLow4 g y ((δ ∘ e) 0) ((δ ∘ e) 1) ((δ ∘ e) 2) ((δ ∘ e) 3) *
        riemannLow4 g y ((δ ∘ e) 4) ((δ ∘ e) 5) ((δ ∘ e) 6) ((δ ∘ e) 7)
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => lieDeriv04 Z 4 (trace014 g 4 (trace014 g 6 RR_e)) x α) := by
  intro RR_e
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_cd := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
  have hgi_cd := fun p q => contDiffOn_matrix_inv_entry4 hU hg.smooth hdet p q
  have hZ1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U :=
    fun μ => (hZ μ).of_le (by simp)
  have hRRe_cd : ∀ δ : Fin 8 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => RR_e y δ) U :=
    fun δ => (hR_cd _ _ _ _).mul (hR_cd _ _ _ _)
  have htr6_cd : ∀ β : Fin 6 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => trace014 g 6 RR_e y β) U :=
    fun β => ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
      (hgi_cd p q).mul (hRRe_cd _)
  have hLRRe_mem : ∀ δ : Fin 8 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => lieDeriv04 Z 8 RR_e x δ) := by
    intro δ
    have h1 := (mem_ikFullJet_lieDerivR hg L Z ω_skew
      ![(δ ∘ e) 0, (δ ∘ e) 1, (δ ∘ e) 2, (δ ∘ e) 3]).smul_smooth
      (hR_cd ((δ ∘ e) 4) ((δ ∘ e) 5) ((δ ∘ e) 6) ((δ ∘ e) 7))
    have h2 := (mem_ikFullJet_lieDerivR hg L Z ω_skew
      ![(δ ∘ e) 4, (δ ∘ e) 5, (δ ∘ e) 6, (δ ∘ e) 7]).smul_smooth
      (hR_cd ((δ ∘ e) 0) ((δ ∘ e) 1) ((δ ∘ e) 2) ((δ ∘ e) 3))
    refine (h1.add h2).congr fun x hx => ?_
    have hp := lieDeriv04_perm Z e
      (fun y γ => riemannLow4 g y (γ 0) (γ 1) (γ 2) (γ 3) *
        riemannLow4 g y (γ 4) (γ 5) (γ 6) (γ 7)) x δ
    change lieDeriv04 Z 8 RR_e x δ = _ at hp
    rw [hp, lieDeriv04_riemann_tensorProd hg Z hx (δ ∘ e)]; ring
  have hLtr6_mem : ∀ β : Fin 6 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => lieDeriv04 Z 6 (trace014 g 6 RR_e) x β) := by
    intro β
    have hA : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ p q * lieDeriv04 Z 8 RR_e x (Fin.cons p (Fin.cons q β))) :=
      IsSmoothLinCombOn.sum Finset.univ fun p _ =>
        IsSmoothLinCombOn.sum Finset.univ fun q _ =>
          (hLRRe_mem (Fin.cons p (Fin.cons q β))).smul_smooth (hgi_cd p q)
    have hB : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ p : Fin 4, ∑ q : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          ((g x)⁻¹ p q * (g x)⁻¹ ρ σ * RR_e x (Fin.cons ρ (Fin.cons q β))) *
            lieDerivMetric4 Z g x p σ) :=
      IsSmoothLinCombOn.sum Finset.univ fun p _ =>
        IsSmoothLinCombOn.sum Finset.univ fun q _ =>
          IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
            IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
              (mem_ikFullJet_Pi hg L Z hω_skew p σ).smul_smooth
                (((hgi_cd p q).mul (hgi_cd ρ σ)).mul (hRRe_cd _))
    refine (hA.sub hB).congr fun x hx => ?_
    rw [lieDeriv04_trace014 hg hZ1 (fun δ => (hRRe_cd δ).of_le (by simp)) hx β]
    congr 1
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hA4 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ∑ f : Fin 4, ∑ e' : Fin 4,
        (g x)⁻¹ f e' * lieDeriv04 Z 6 (trace014 g 6 RR_e) x (Fin.cons f (Fin.cons e' α))) :=
    IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e' _ =>
        (hLtr6_mem (Fin.cons f (Fin.cons e' α))).smul_smooth (hgi_cd f e')
  have hB4 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => ∑ f : Fin 4, ∑ e' : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        ((g x)⁻¹ f e' * (g x)⁻¹ ρ σ * trace014 g 6 RR_e x (Fin.cons ρ (Fin.cons e' α))) *
          lieDerivMetric4 Z g x f σ) :=
    IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e' _ =>
        IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
          IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
            (mem_ikFullJet_Pi hg L Z hω_skew f σ).smul_smooth
              (((hgi_cd f e').mul (hgi_cd ρ σ)).mul (htr6_cd _))
  refine (hA4.sub hB4).congr fun x hx => ?_
  rw [lieDeriv04_trace014 hg hZ1 (fun β => (htr6_cd β).of_le (by simp)) hx α]
  congr 1
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e' _ =>
    Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring

private def mkPerm8 (f g : Fin 8 → Fin 8)
    (hfg : ∀ i : Fin 8, g (f i) = i) (hgf : ∀ i : Fin 8, f (g i) = i) : Equiv.Perm (Fin 8) :=
  ⟨f, g, hfg, hgf⟩

private def ikPerm8_1 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 4, 2, 6, 0, 5, 7, 3] ![4, 0, 2, 7, 1, 5, 3, 6]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

private def ikPerm8_2 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 5, 2, 6, 4, 0, 7, 3] ![5, 0, 2, 7, 4, 1, 3, 6]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

private def ikPerm8_3 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 7, 2, 6, 4, 5, 0, 3] ![6, 0, 2, 7, 4, 5, 3, 1]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

private def ikPerm8_4 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 3, 2, 6, 4, 5, 7, 0] ![7, 0, 2, 1, 4, 5, 3, 6]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

private def ikPerm8_5 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 4, 2, 7, 0, 5, 3, 6] ![4, 0, 2, 6, 1, 5, 7, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

private def ikPerm8_6 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 5, 2, 7, 4, 0, 3, 6] ![5, 0, 2, 6, 4, 1, 7, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

private def ikPerm8_7 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 3, 2, 7, 4, 5, 0, 6] ![6, 0, 2, 1, 4, 5, 7, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

private def ikPerm8_8 : Equiv.Perm (Fin 8) :=
  mkPerm8 ![1, 6, 2, 7, 4, 5, 3, 0] ![7, 0, 2, 6, 4, 5, 1, 3]
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)

lemma ik_lemma_2_8_wave_W
    {g : Sym2Field4} {U : Set Vec4}
    (hg_vac : SatisfiesEinsteinVacuum4 g U)
    (L Z : VecField4) {ω_skew : Sym2Field4}
    (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (hω : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_skew y α β) U)
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β)
    (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (waveOp4 g (fun y => ikW4 g Z ω_skew y α)) := by
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  have hR_cd : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemannTensor04 g y γ) U :=
    fun γ => contDiffOn_riemannLow4 hU hg.smooth hdet (γ 0) (γ 1) (γ 2) (γ 3)
  have hDR_cd := contDiffOn_covDeriv04 hU hg.smooth hdet hR_cd
  have hDDR_cd := contDiffOn_covDeriv04 hU hg.smooth hdet hDR_cd
  have hgi_cd := fun p q => contDiffOn_matrix_inv_entry4 hU hg.smooth hdet p q
  have hΓ_cd := fun τ u v => contDiffOn_christoffel4 hU hg.smooth hdet τ u v
  have hZ1 : ∀ μ : Fin 4, ContDiffOn ℝ 1 (fun y => Z y μ) U :=
    fun μ => (hZ μ).of_le (by simp)
  have hZ2 : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun y => Z y μ) U :=
    fun μ => (hZ μ).of_le (by simp)
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ ρ).mul (contDiffOn_pderiv4_top ρ hU (hg.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth ρ q).mul (contDiffOn_pderiv4_top p hU (hZ ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth p ρ).mul (contDiffOn_pderiv4_top q hU (hZ ρ)))
  have hB_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g Z ω_skew y γ) U :=
    fun γ => contDiffOn_const.mul ((hπ_cd (γ 0) (γ 1)).add (hω (γ 0) (γ 1)))
  have hP_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g Z ω_skew y γ) U := by
    intro γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU hg.smooth hdet (k := 2) (fun δ => hπ_cd (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU hg.smooth hdet (k := 2) (fun δ => hω (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  have hW_cd : ∀ γ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikW4 g Z ω_skew y γ) U := by
    intro γ; unfold ikW4 boxProdR4
    have hLR : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 Z 4 (riemannTensor04 g) y γ) U := by
      unfold lieDeriv04
      exact (ContDiffOn.sum fun σ _ => (hZ σ).mul (contDiffOn_pderiv4_top σ hU (hR_cd γ))).add
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
          (contDiffOn_pderiv4_top (γ j) hU (hZ ρ)).mul (hR_cd _))
    refine hLR.sub (ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => (hgi_cd σ τ).mul ?_)
    have hRl := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
    exact ((((hB_cd _).mul (hRl _ _ _ _)).add ((hB_cd _).mul (hRl _ _ _ _))).add
           ((hB_cd _).mul (hRl _ _ _ _))).add ((hB_cd _).mul (hRl _ _ _ _))
  -- Step 1: `waveOp4 g (W · α) - trace014 g 4 (D² W) · α ∈ ℳ(fullJet)`
  have hDW_mem : ∀ β : Fin 5 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 4 (ikW4 g Z ω_skew) x β) := by
    intro β
    let tailβ : Fin 4 → Fin 4 := fun j => β j.succ
    have h1 := mem_ikFullJet_pderiv_W (U := U) g L Z ω_skew (β 0) tailβ
    have h2 : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ j : Fin 4, ∑ τ : Fin 4,
          christoffel4 g x τ (β 0) (tailβ j) *
            ikW4 g Z ω_skew x (Function.update tailβ j τ)) :=
      IsSmoothLinCombOn.sum Finset.univ fun j _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          (mem_ikFullJet_W g L Z ω_skew (Function.update tailβ j τ)).smul_smooth
            (hΓ_cd τ (β 0) (tailβ j))
    refine (h1.sub h2).congr fun x _ => ?_
    have hc : β = Fin.cons (β 0) tailβ := by ext m; refine Fin.cases ?_ ?_ m <;> simp [tailβ]
    conv_lhs => rw [hc, covDeriv04_cons]
  have hwave_diff : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
      (fun x => waveOp4 g (fun y => ikW4 g Z ω_skew y α) x -
        trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew))) x α) := by
    have hfe : ∀ f e : Fin 4, IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => (pderiv4 f (pderiv4 e (fun y => ikW4 g Z ω_skew y α)) x -
            ∑ σ : Fin 4, christoffel4 g x σ f e * pderiv4 σ (fun y => ikW4 g Z ω_skew y α) x) -
          covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew)) x
            (Fin.cons f (Fin.cons e α))) := by
      intro f e
      have hA : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (fun x => ∑ j : Fin 4, ∑ τ : Fin 4,
            (pderiv4 f (fun y => christoffel4 g y τ e (α j)) x *
              ikW4 g Z ω_skew x (Function.update α j τ) +
             christoffel4 g x τ e (α j) *
              pderiv4 f (fun y => ikW4 g Z ω_skew y (Function.update α j τ)) x)) :=
        IsSmoothLinCombOn.sum Finset.univ fun j _ =>
          IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            ((mem_ikFullJet_W g L Z ω_skew (Function.update α j τ)).smul_smooth
              (contDiffOn_pderiv4_top f hU (hΓ_cd τ e (α j)))).add
            ((mem_ikFullJet_pderiv_W g L Z ω_skew f (Function.update α j τ)).smul_smooth
              (hΓ_cd τ e (α j)))
      have hB : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (fun x => ∑ σ : Fin 4, ∑ j : Fin 4, ∑ τ : Fin 4,
            (christoffel4 g x σ f e * christoffel4 g x τ σ (α j)) *
              ikW4 g Z ω_skew x (Function.update α j τ)) :=
        IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
          IsSmoothLinCombOn.sum Finset.univ fun j _ =>
            IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
              (mem_ikFullJet_W g L Z ω_skew (Function.update α j τ)).smul_smooth
                ((hΓ_cd σ f e).mul (hΓ_cd τ σ (α j)))
      have hC : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (fun x => ∑ j : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ f (α j) *
              covDeriv04 g 4 (ikW4 g Z ω_skew) x (Fin.cons e (Function.update α j τ))) :=
        IsSmoothLinCombOn.sum Finset.univ fun j _ =>
          IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            (hDW_mem (Fin.cons e (Function.update α j τ))).smul_smooth (hΓ_cd τ f (α j))
      refine ((hA.sub hB).add hC).congr fun x hx => ?_
      rw [covDeriv04_cons, Fin.sum_univ_succ (n := 4)]
      have hu0 : ∀ σ : Fin 4,
          Function.update (Fin.cons e α : Fin 5 → Fin 4) 0 σ = (Fin.cons σ α : Fin 5 → Fin 4) := by
        intro σ; ext r; refine Fin.cases ?_ ?_ r <;> simp
      have hus : ∀ (j : Fin 4) (τ : Fin 4),
          Function.update (Fin.cons e α : Fin 5 → Fin 4) j.succ τ =
            (Fin.cons e (Function.update α j τ) : Fin 5 → Fin 4) := by
        intro j τ; ext r; refine Fin.cases ?_ ?_ r
        · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_zero]
        · intro i; by_cases hij : i = j
          · subst hij; simp
          · have hs : i.succ ≠ j.succ := Fin.succ_inj.not.mpr hij
            simp [hij, hs]
      try simp only [Fin.cons_zero, Fin.cons_succ]
      simp_rw [hu0, hus]
      have hd_DW :
          pderiv4 f (fun y => covDeriv04 g 4 (ikW4 g Z ω_skew) y (Fin.cons e α)) x =
            pderiv4 f (pderiv4 e (fun y => ikW4 g Z ω_skew y α)) x -
              ∑ j : Fin 4, ∑ τ : Fin 4,
                (pderiv4 f (fun y => christoffel4 g y τ e (α j)) x *
                  ikW4 g Z ω_skew x (Function.update α j τ) +
                 christoffel4 g x τ e (α j) *
                  pderiv4 f (fun y => ikW4 g Z ω_skew y (Function.update α j τ)) x) := by
        simp_rw [covDeriv04_cons]
        have hd1 : DifferentiableAt ℝ (pderiv4 e (fun y => ikW4 g Z ω_skew y α)) x :=
          (((contDiffOn_pderiv4_top e hU (hW_cd α)).contDiffAt
            (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hd_Γ : ∀ j τ : Fin 4, DifferentiableAt ℝ (fun y => christoffel4 g y τ e (α j)) x :=
          fun j τ => (((hΓ_cd τ e (α j)).contDiffAt (hU.mem_nhds hx)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hd_W' : ∀ γ : Fin 4 → Fin 4, DifferentiableAt ℝ (fun y => ikW4 g Z ω_skew y γ) x :=
          fun γ => (((hW_cd γ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
            one_ne_zero
        rw [pderiv4_sub hd1 (DifferentiableAt.fun_sum fun j _ =>
          DifferentiableAt.fun_sum fun τ _ => (hd_Γ j τ).fun_mul (hd_W' _)) f]
        congr 1
        rw [pderiv4_sum Finset.univ (fun j _ =>
          DifferentiableAt.fun_sum fun τ _ => (hd_Γ j τ).fun_mul (hd_W' _)) f]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv4_sum Finset.univ (fun τ _ => (hd_Γ j τ).fun_mul (hd_W' _)) f]
        exact Finset.sum_congr rfl fun τ _ => pderiv4_mul (hd_Γ j τ) (hd_W' _) f
      rw [hd_DW]
      have hσ : ∀ σ : Fin 4,
          covDeriv04 g 4 (ikW4 g Z ω_skew) x (Fin.cons σ α) =
            pderiv4 σ (fun y => ikW4 g Z ω_skew y α) x -
              ∑ j : Fin 4, ∑ τ : Fin 4,
                christoffel4 g x τ σ (α j) * ikW4 g Z ω_skew x (Function.update α j τ) :=
        fun σ => covDeriv04_cons g 4 (ikW4 g Z ω_skew) x σ α
      simp_rw [hσ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      ring
    refine (IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e _ =>
        (hfe f e).smul_smooth (hgi_cd f e)).congr fun x _ => ?_
    unfold waveOp4 trace014
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  -- Step 2: First-order decomposition `D_e W = ℒ_Z (D_e R) + S_rem` with `S_rem ∈ ℳ(B, P)`
  let S_rem : Tensor04 5 := fun x β =>
    let e := β 0
    let γ : Fin 4 → Fin 4 := fun j => β j.succ
    ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
      ((1 / 2 : ℝ) * ikP4 g Z ω_skew x ![γ j, μ, e] *
          riemannTensor04 g x (Function.update γ j ρ) -
       ikB4 g Z ω_skew x ![γ j, μ] *
          covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))
  have hDW_split : ∀ x ∈ U, ∀ β : Fin 5 → Fin 4,
      covDeriv04 g 4 (ikW4 g Z ω_skew) x β =
        lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) x β + S_rem x β := by
    intro x hx β
    let e := β 0
    let γ : Fin 4 → Fin 4 := fun j => β j.succ
    have hβ : β = Fin.cons e γ := by ext m; refine Fin.cases ?_ ?_ m <;> simp [e, γ]
    have hLR_cd : ∀ δ : Fin 4 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 Z 4 (riemannTensor04 g) y δ) U := by
      intro δ; unfold lieDeriv04
      exact (ContDiffOn.sum fun σ _ => (hZ σ).mul (contDiffOn_pderiv4_top σ hU (hR_cd δ))).add
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
          (contDiffOn_pderiv4_top (δ j) hU (hZ ρ)).mul (hR_cd _))
    have hRlow_cd := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
    have hbox_cd : ∀ δ : Fin 4 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => boxProdR4 g (ikB4 g Z ω_skew) y δ) U := by
      intro δ; unfold boxProdR4
      refine ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => (hgi_cd σ τ).mul ?_
      exact ((((hB_cd _).mul (hRlow_cd _ _ _ _)).add ((hB_cd _).mul (hRlow_cd _ _ _ _))).add
             ((hB_cd _).mul (hRlow_cd _ _ _ _))).add ((hB_cd _).mul (hRlow_cd _ _ _ _))
    have hD_sub : covDeriv04 g 4 (ikW4 g Z ω_skew) x (Fin.cons e γ) =
        covDeriv04 g 4 (lieDeriv04 Z 4 (riemannTensor04 g)) x (Fin.cons e γ) -
        covDeriv04 g 4 (boxProdR4 g (ikB4 g Z ω_skew)) x (Fin.cons e γ) := by
      rw [covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
      have hd1 : DifferentiableAt ℝ (fun y => lieDeriv04 Z 4 (riemannTensor04 g) y γ) x :=
        (((hLR_cd γ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => boxProdR4 g (ikB4 g Z ω_skew) y γ) x :=
        (((hbox_cd γ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      unfold ikW4
      rw [pderiv4_sub hd1 hd2 e]
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    have hD_LR : covDeriv04 g 4 (lieDeriv04 Z 4 (riemannTensor04 g)) x (Fin.cons e γ) =
        lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons e γ) +
        ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
            riemannTensor04 g x (Function.update γ j ρ) := by
      have hc := covDeriv04_lieDeriv04_comm hg hZ2 (fun δ => (hR_cd δ).of_le (by simp)) hx e γ
      have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
        have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
        simpa [Matrix.transpose_apply] using this
      have hup_sum :
          (∑ j : Fin 4, ∑ ρ : Fin 4,
            deformConnUp4 g Z x (γ j) e ρ * riemannTensor04 g x (Function.update γ j ρ)) =
          (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
            (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
              riemannTensor04 g x (Function.update γ j ρ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold deformConnUp4
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by
          rw [his ρ μ]
      rw [hup_sum] at hc; linarith
    let T_slot : Fin 4 → Tensor04 6 := fun j z δ =>
      let γ' : Fin 4 → Fin 4 := fun i => δ i.succ.succ
      ikB4 g Z ω_skew z ![γ' j, δ 0] * riemannTensor04 g z (Function.update γ' j (δ 1))
    have hbox_eq_slots : ∀ z : Vec4, ∀ δ : Fin 4 → Fin 4,
        boxProdR4 g (ikB4 g Z ω_skew) z δ =
          ∑ j : Fin 4, trace014 g 4 (T_slot j) z δ := by
      intro z δ
      unfold boxProdR4 trace014
      conv_rhs => rw [Fin.sum_univ_four]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hfac4 : ∀ a b0 b1 b2 b3 : ℝ,
          a * b0 + a * b1 + a * b2 + a * b3 = a * (b0 + b1 + b2 + b3) := by intros; ring
      rw [hfac4]; rfl
    have hT_slot_cd : ∀ (j : Fin 4) (δ : Fin 6 → Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T_slot j z δ) U :=
      fun j δ => (hB_cd _).mul (hR_cd _)
    have hD_Tslot : ∀ (j : Fin 4) (μ ρ : Fin 4),
        covDeriv04 g 6 (T_slot j) x (Fin.cons e (Fin.cons μ (Fin.cons ρ γ))) =
          covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
            riemannTensor04 g x (Function.update γ j ρ) +
          ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)) := by
      intro j μ ρ
      have hc2 : (![e, γ j, μ] : Fin 3 → Fin 4) = Fin.cons e ![γ j, μ] := by
        ext i; fin_cases i <;> rfl
      rw [covDeriv04_cons, hc2, covDeriv04_cons, covDeriv04_cons]
      have hdB : DifferentiableAt ℝ (fun y => ikB4 g Z ω_skew y ![γ j, μ]) x :=
        (((hB_cd ![γ j, μ]).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hdR : DifferentiableAt ℝ (fun y => riemannTensor04 g y (Function.update γ j ρ)) x :=
        (((hR_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hfn : (fun y => T_slot j y (Fin.cons μ (Fin.cons ρ γ))) =
          (fun y => ikB4 g Z ω_skew y ![γ j, μ] *
            riemannTensor04 g y (Function.update γ j ρ)) := by
        ext y; dsimp [T_slot]; simp only [Fin.cons_zero, Fin.cons_succ]; rfl
      rw [hfn, pderiv4_mul hdB hdR e, Fin.sum_univ_succ (n := 5), Fin.sum_univ_succ (n := 4), Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4,
          Function.update (Fin.cons μ (Fin.cons ρ γ) : Fin 6 → Fin 4) 0 τ =
            (Fin.cons τ (Fin.cons ρ γ) : Fin 6 → Fin 4) := by
        intro τ; ext r; refine Fin.cases ?_ ?_ r <;> simp
      have hu1 : ∀ τ : Fin 4,
          Function.update (Fin.cons μ (Fin.cons ρ γ) : Fin 6 → Fin 4) (0 : Fin 5).succ τ =
            (Fin.cons μ (Fin.cons τ γ) : Fin 6 → Fin 4) := by
        intro τ; ext r; refine Fin.cases ?_ ?_ r
        · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
        · intro s; refine Fin.cases ?_ ?_ s
          · simp
          · intro i
            have hne : i.succ.succ ≠ (0 : Fin 5).succ :=
              Fin.succ_inj.not.mpr (Fin.succ_ne_zero i)
            rw [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
      have hus : ∀ (i : Fin 4) (τ : Fin 4),
          Function.update (Fin.cons μ (Fin.cons ρ γ) : Fin 6 → Fin 4) i.succ.succ τ =
            (Fin.cons μ (Fin.cons ρ (Function.update γ i τ)) : Fin 6 → Fin 4) := by
        intro i τ; ext r; refine Fin.cases ?_ ?_ r
        · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, Fin.cons_zero, Fin.cons_zero]
        · intro s; refine Fin.cases ?_ ?_ s
          · rw [Function.update_of_ne (Fin.succ_inj.not.mpr (Fin.succ_ne_zero i).symm),
                Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
          · intro m; by_cases hm : m = i
            · subst hm; simp
            · have hs1 : m.succ ≠ i.succ := Fin.succ_inj.not.mpr hm
              have hs2 : m.succ.succ ≠ i.succ.succ := Fin.succ_inj.not.mpr hs1
              simp [hm, hs2]
      try simp only [Fin.cons_zero, Fin.cons_succ]
      simp_rw [hu0, hu1, hus]
      have h20 : ∀ τ : Fin 4, Function.update (![γ j, μ] : Fin 2 → Fin 4) 0 τ = ![τ, μ] := by
        intro τ; ext i; fin_cases i <;> simp
      have h21 : ∀ τ : Fin 4, Function.update (![γ j, μ] : Fin 2 → Fin 4) 1 τ = ![γ j, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp_rw [h20, h21]
      dsimp only [T_slot]
      have hc6 : ∀ (a b : Fin 4) (f : Fin 4 → Fin 4),
          (Fin.cons a (Fin.cons b f) : Fin 6 → Fin 4) 1 = b := fun _ _ _ => rfl
      have heta4 : ∀ (f : Fin 4 → Fin 4), (fun i : Fin 4 => f i) = f := fun _ => rfl
      simp only [Fin.cons_zero, Fin.cons_succ, hc6, heta4]
      have hij_split :
          (∑ i : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ e (γ i) *
              (ikB4 g Z ω_skew x ![Function.update γ i τ j, μ] *
               riemannTensor04 g x (Function.update (Function.update γ i τ) j ρ))) =
          (∑ τ : Fin 4, christoffel4 g x τ e (γ j) *
            (ikB4 g Z ω_skew x ![τ, μ] * riemannTensor04 g x (Function.update γ j ρ))) +
          (∑ i : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ e (Function.update γ j ρ i) *
              (ikB4 g Z ω_skew x ![γ j, μ] *
               riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) -
          (∑ τ : Fin 4, christoffel4 g x τ e ρ *
            (ikB4 g Z ω_skew x ![γ j, μ] * riemannTensor04 g x (Function.update γ j τ))) := by
        have hi_term : ∀ i : Fin 4,
            (∑ τ : Fin 4,
              christoffel4 g x τ e (γ i) *
                (ikB4 g Z ω_skew x ![Function.update γ i τ j, μ] *
                 riemannTensor04 g x (Function.update (Function.update γ i τ) j ρ))) -
            (∑ τ : Fin 4,
              christoffel4 g x τ e (Function.update γ j ρ i) *
                (ikB4 g Z ω_skew x ![γ j, μ] *
                 riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) =
            if i = j then
              (∑ τ : Fin 4, christoffel4 g x τ e (γ j) *
                (ikB4 g Z ω_skew x ![τ, μ] * riemannTensor04 g x (Function.update γ j ρ))) -
              (∑ τ : Fin 4, christoffel4 g x τ e ρ *
                (ikB4 g Z ω_skew x ![γ j, μ] * riemannTensor04 g x (Function.update γ j τ)))
            else 0 := by
          intro i
          by_cases h : i = j
          · subst h
            simp only [↓reduceIte, Function.update_self, Function.update_idem]
          · simp only [h, ↓reduceIte]
            have h1 : ∀ τ : Fin 4, Function.update γ i τ j = γ j :=
              fun τ => Function.update_of_ne (Ne.symm h) _ _
            have h2 : Function.update γ j ρ i = γ i :=
              Function.update_of_ne h _ _
            have h3 : ∀ τ : Fin 4,
                Function.update (Function.update γ i τ) j ρ =
                  Function.update (Function.update γ j ρ) i τ :=
              fun τ => Function.update_comm h _ _ _
            simp_rw [h1, h2, h3]; ring
        have hsum_diff := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hi_term i)
        rw [Finset.sum_sub_distrib] at hsum_diff
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_diff
        linarith
      rw [hij_split, sub_mul, add_mul, mul_sub]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      have hcomm :
          (∑ i : Fin 4, ∑ τ : Fin 4,
            christoffel4 g x τ e (Function.update γ j ρ i) *
              (ikB4 g Z ω_skew x ![γ j, μ] *
               riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) =
          (∑ i : Fin 4, ∑ τ : Fin 4,
            ikB4 g Z ω_skew x ![γ j, μ] *
              (christoffel4 g x τ e (Function.update γ j ρ i) *
               riemannTensor04 g x (Function.update (Function.update γ j ρ) i τ))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => by ring
      have hcomm0 :
          (∑ τ : Fin 4, christoffel4 g x τ e (γ j) *
            (ikB4 g Z ω_skew x ![τ, μ] * riemannTensor04 g x (Function.update γ j ρ))) =
          (∑ τ : Fin 4, (christoffel4 g x τ e (γ j) * ikB4 g Z ω_skew x ![τ, μ]) *
            riemannTensor04 g x (Function.update γ j ρ)) :=
        Finset.sum_congr rfl fun τ _ => by ring
      have hcomm1 :
          (∑ τ : Fin 4, christoffel4 g x τ e μ *
            (ikB4 g Z ω_skew x ![γ j, τ] * riemannTensor04 g x (Function.update γ j ρ))) =
          (∑ τ : Fin 4, (christoffel4 g x τ e μ * ikB4 g Z ω_skew x ![γ j, τ]) *
            riemannTensor04 g x (Function.update γ j ρ)) :=
        Finset.sum_congr rfl fun τ _ => by ring
      rw [hcomm, hcomm0, hcomm1]
      ring
    have hD_box : covDeriv04 g 4 (boxProdR4 g (ikB4 g Z ω_skew)) x (Fin.cons e γ) =
        ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
          (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
            riemannTensor04 g x (Function.update γ j ρ) +
           ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ))) := by
      have htr_cd : ∀ j : Fin 4, ∀ δ : Fin 4 → Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun z => trace014 g 4 (T_slot j) z δ) U :=
        fun j δ => ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
          (hgi_cd p q).mul (hT_slot_cd j _)
      have hlin_sum :
          covDeriv04 g 4 (boxProdR4 g (ikB4 g Z ω_skew)) x (Fin.cons e γ) =
            ∑ j : Fin 4, covDeriv04 g 4 (trace014 g 4 (T_slot j)) x (Fin.cons e γ) := by
        rw [covDeriv04_cons]
        simp_rw [hbox_eq_slots, covDeriv04_cons]
        have hd_j : ∀ j : Fin 4, DifferentiableAt ℝ (fun z => trace014 g 4 (T_slot j) z γ) x :=
          fun j => (((htr_cd j γ).contDiffAt (hU.mem_nhds hx)).of_le
            (by simp)).differentiableAt one_ne_zero
        rw [pderiv4_sum Finset.univ (fun j _ => hd_j j) e]
        simp_rw [Finset.mul_sum]
        simp only [Fin.sum_univ_four]; ring
      rw [hlin_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [covDeriv04_trace014 hg (fun δ => (hT_slot_cd j δ).of_le (by simp)) hx e γ]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => by
        rw [hD_Tslot j μ ρ]
    rw [hβ, hD_sub, hD_LR, hD_box]
    dsimp only [S_rem]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hdiff_j :
        (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
            riemannTensor04 g x (Function.update γ j ρ)) -
        (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
          (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
            riemannTensor04 g x (Function.update γ j ρ) +
           ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))) =
        (∑ j : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4, (g x)⁻¹ μ ρ *
          ((1 / 2 : ℝ) * ikP4 g Z ω_skew x ![γ j, μ, e] *
            riemannTensor04 g x (Function.update γ j ρ) -
           ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hd := deformConnLow4_sub_covDeriv_ikB4 hg hZ hω hx (γ j) e μ
      have hlin :
          deformConnLow4 g Z x (γ j) e μ * riemannTensor04 g x (Function.update γ j ρ) -
            (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
              riemannTensor04 g x (Function.update γ j ρ) +
             ikB4 g Z ω_skew x ![γ j, μ] *
              covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ))) =
          (deformConnLow4 g Z x (γ j) e μ -
              covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ]) *
            riemannTensor04 g x (Function.update γ j ρ) -
          ikB4 g Z ω_skew x ![γ j, μ] *
            covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)) := by
        ring
      have hpull_g :
          (g x)⁻¹ μ ρ * deformConnLow4 g Z x (γ j) e μ *
              riemannTensor04 g x (Function.update γ j ρ) -
            (g x)⁻¹ μ ρ *
              (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
                riemannTensor04 g x (Function.update γ j ρ) +
               ikB4 g Z ω_skew x ![γ j, μ] *
                covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ))) =
          (g x)⁻¹ μ ρ *
            (deformConnLow4 g Z x (γ j) e μ * riemannTensor04 g x (Function.update γ j ρ) -
              (covDeriv04 g 2 (ikB4 g Z ω_skew) x ![e, γ j, μ] *
                riemannTensor04 g x (Function.update γ j ρ) +
               ikB4 g Z ω_skew x ![γ j, μ] *
                covDeriv04 g 4 (riemannTensor04 g) x (Fin.cons e (Function.update γ j ρ)))) := by
        ring
      rw [hpull_g, hlin, hd]
    linarith
  -- Step 3: `S_rem` lies in the `(B, P)` sub-basis, so `covDeriv04 g 5 S_rem ∈ ℳ(fullJet)`
  let bpBasis : (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4) → Vec4 → ℝ
    | Sum.inl (a, b) => fun x => ikB4 g Z ω_skew x ![a, b]
    | Sum.inr (a, b, c) => fun x => ikP4 g Z ω_skew x ![a, b, c]
  have hbp_diff : ∀ m : (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4),
      DifferentiableOn ℝ (bpBasis m) U := by
    intro m; rcases m with ⟨a, b⟩ | ⟨a, b, c⟩
    · exact (hB_cd ![a, b]).differentiableOn (by simp)
    · exact (hP_cd ![a, b, c]).differentiableOn (by simp)
  have hbp_jet_in_full :
      ∀ p : ((Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4)) × Option (Fin 4),
        IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
          (match p.2 with
           | none => bpBasis p.1
           | some μ => pderiv4 μ (bpBasis p.1)) := by
    intro p; rcases p with ⟨⟨a, b⟩ | ⟨a, b, c⟩, none | μ⟩
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inl (a, b), none)
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inl (a, b), some μ)
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inr (Sum.inr (a, b, c)), none)
    · exact mem_ikFullJet_trans g L Z ω_skew (Sum.inr (Sum.inr (a, b, c)), some μ)
  have hS_rem_bp : ∀ β : Fin 5 → Fin 4,
      IsSmoothLinCombOn U bpBasis (fun x => S_rem x β) := by
    intro β
    refine (IsSmoothLinCombOn.sum Finset.univ fun j _ =>
      IsSmoothLinCombOn.sum Finset.univ fun μ _ =>
        IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
          ((((IsSmoothLinCombOn.basis bpBasis (Sum.inr (β j.succ, μ, β 0))).smul_smooth
              contDiffOn_const).mul_smooth (hR_cd (Function.update (fun i => β i.succ) j ρ))).sub
           ((IsSmoothLinCombOn.basis bpBasis (Sum.inl (β j.succ, μ))).mul_smooth
              (hDR_cd (Fin.cons (β 0) (Function.update (fun i => β i.succ) j ρ))))).smul_smooth
                (hgi_cd μ ρ)).congr fun x _ => rfl
  have hS_rem_full : ∀ β : Fin 5 → Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew) (fun x => S_rem x β) :=
    fun β => (hS_rem_bp β).map_basis fun m => hbp_jet_in_full (m, none)
  have hDS_rem_full : ∀ f e : Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 5 S_rem x (Fin.cons f (Fin.cons e α))) := by
    intro f e
    have hp_mem : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (pderiv4 f (fun y => S_rem y (Fin.cons e α))) :=
      ((hS_rem_bp (Fin.cons e α)).pderiv4_jet hU hbp_diff f).map_basis hbp_jet_in_full
    have hc_mem : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ j : Fin 5, ∑ τ : Fin 4,
          christoffel4 g x τ f ((Fin.cons e α : Fin 5 → Fin 4) j) *
            S_rem x (Function.update (Fin.cons e α : Fin 5 → Fin 4) j τ)) :=
      IsSmoothLinCombOn.sum Finset.univ fun j _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          (hS_rem_full _).smul_smooth (hΓ_cd _ _ _)
    exact (hp_mem.sub hc_mem).congr fun x _ => covDeriv04_cons g 5 S_rem x f (Fin.cons e α)
  -- Step 4: `trace014 g 4 (D (ℒ_Z (D R))) · α ∈ ℳ(fullJet)`
  have hD_LDR_mem : ∀ f e : Fin 4,
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
          (Fin.cons f (Fin.cons e α)) -
          lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
            (Fin.cons f (Fin.cons e α))) := by
    intro f e
    refine (IsSmoothLinCombOn.sum Finset.univ fun j _ =>
      IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
        (mem_ikFullJet_deformConnUp4 hg L Z hZ hω ((Fin.cons e α : Fin 5 → Fin 4) j) f ρ).mul_smooth
          (hDR_cd (Function.update (Fin.cons e α : Fin 5 → Fin 4) j ρ))).congr fun x hx => ?_
    exact covDeriv04_lieDeriv04_comm hg hZ2 (fun δ => (hDR_cd δ).of_le (by simp))
      hx f (Fin.cons e α)
  have hL_boxR_mem :
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => lieDeriv04 Z 4
          (trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)))) x α) := by
    let es : Fin 8 → Equiv.Perm (Fin 8) :=
      ![ikPerm8_1, ikPerm8_2, ikPerm8_3, ikPerm8_4, ikPerm8_5, ikPerm8_6, ikPerm8_7, ikPerm8_8]
    let Q_term : Fin 8 → Tensor04 4 := fun m =>
      trace014 g 4 (trace014 g 6 (fun z γ =>
        riemannLow4 g z ((γ ∘ es m) 0) ((γ ∘ es m) 1) ((γ ∘ es m) 2) ((γ ∘ es m) 3) *
          riemannLow4 g z ((γ ∘ es m) 4) ((γ ∘ es m) 5) ((γ ∘ es m) 6) ((γ ∘ es m) 7)))
    have hRlow_cd2 := fun a b c d => contDiffOn_riemannLow4 hU hg.smooth hdet a b c d
    have hQ_cd : ∀ (m : Fin 8) (δ : Fin 4 → Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Q_term m z δ) U := by
      intro m δ; dsimp only [Q_term, trace014]
      exact ContDiffOn.sum fun f _ => ContDiffOn.sum fun e _ =>
        (hgi_cd f e).mul (ContDiffOn.sum fun τ _ => ContDiffOn.sum fun s _ =>
          (hgi_cd τ s).mul ((hRlow_cd2 _ _ _ _).mul (hRlow_cd2 _ _ _ _)))
    have hQ_eq : ∀ y ∈ U, ∀ δ : Fin 4 → Fin 4,
        trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y δ =
          ∑ m : Fin 8, Q_term m y δ := by
      intro y hy δ
      have hw := vacuum_wave_riemannLow4 hg_vac hy (δ 0) (δ 1) (δ 2) (δ 3)
      have hcons6 : ∀ f e : Fin 4,
          Fin.cons f (Fin.cons e δ) = ![f, e, δ 0, δ 1, δ 2, δ 3] := by
        intro f e; ext i; fin_cases i <;> rfl
      have hlhs : trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y δ =
          ∑ f : Fin 4, ∑ e : Fin 4,
            (g y)⁻¹ f e *
              covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) y ![f, e, δ 0, δ 1, δ 2, δ 3] :=
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => by
          rw [hcons6 f e]
      rw [hlhs, hw]
      dsimp only [Q_term, trace014]
      trans (∑ f : Fin 4, ∑ e : Fin 4, ∑ m : Fin 8, (g y)⁻¹ f e *
        ∑ τ : Fin 4, ∑ s : Fin 4, (g y)⁻¹ τ s *
          (let γ : Fin 8 → Fin 4 := Fin.cons τ (Fin.cons s (Fin.cons f (Fin.cons e δ)))
           riemannLow4 g y ((γ ∘ es m) 0) ((γ ∘ es m) 1) ((γ ∘ es m) 2) ((γ ∘ es m) 3) *
             riemannLow4 g y ((γ ∘ es m) 4) ((γ ∘ es m) 5) ((γ ∘ es m) 6) ((γ ∘ es m) 7)))
      · refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Fin.sum_univ_eight]
        have hr4 : ∀ τ u v : Fin 4,
            riemann4 g y τ u f v = ∑ s : Fin 4, (g y)⁻¹ τ s * riemannLow4 g y s u f v :=
          fun τ u v => riemann4_eq_inv_mul_riemannLow4 hg hy τ u f v
        simp_rw [hr4]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hfac8_l : ∀ a a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 : ℝ,
            a * a0 * b0 + a * a1 * b1 + a * a2 * b2 + a * a3 * b3 +
            a * a4 * b4 + a * a5 * b5 + a * a6 * b6 + a * a7 * b7 =
              a * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 +
                   a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7) := by intros; ring
        have hfac8_r : ∀ a c0 c1 c2 c3 c4 c5 c6 c7 : ℝ,
            a * c0 + a * c1 + a * c2 + a * c3 + a * c4 + a * c5 + a * c6 + a * c7 =
              a * (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) := by intros; ring
        rw [hfac8_l, hfac8_r]
        exact congr_arg ((g y)⁻¹ τ s * ·) rfl
      · trans (∑ f : Fin 4, ∑ m : Fin 8, ∑ e : Fin 4, (g y)⁻¹ f e *
          ∑ τ : Fin 4, ∑ s : Fin 4, (g y)⁻¹ τ s *
            (let γ : Fin 8 → Fin 4 := Fin.cons τ (Fin.cons s (Fin.cons f (Fin.cons e δ)))
             riemannLow4 g y ((γ ∘ es m) 0) ((γ ∘ es m) 1) ((γ ∘ es m) 2) ((γ ∘ es m) 3) *
               riemannLow4 g y ((γ ∘ es m) 4) ((γ ∘ es m) 5) ((γ ∘ es m) 6) ((γ ∘ es m) 7)))
        · exact Finset.sum_congr rfl fun f _ => Finset.sum_comm
        · rw [Finset.sum_comm]
    refine (IsSmoothLinCombOn.sum Finset.univ fun m _ =>
      mem_ikFullJet_lieDeriv_double_trace_perm hg L Z hZ hω_skew (es m) α).congr fun x hx => ?_
    unfold lieDeriv04
    have hev : (fun y => trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y α) =ᶠ[nhds x]
        (fun y => ∑ m : Fin 8, Q_term m y α) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hQ_eq y hy α
    have hd_m : ∀ m : Fin 8, DifferentiableAt ℝ (fun y => Q_term m y α) x :=
      fun m => (((hQ_cd m α).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hp_sum : ∀ σ : Fin 4,
        pderiv4 σ (fun y => trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) y α) x =
          ∑ m : Fin 8, pderiv4 σ (fun y => Q_term m y α) x := by
      intro σ
      rw [pderiv4_eq_of_eventuallyEq hev σ,
          pderiv4_sum Finset.univ (fun m _ => hd_m m) σ]
    simp_rw [hp_sum, hQ_eq x hx, Finset.mul_sum]
    dsimp only [Q_term]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
    · trans (∑ j : Fin 4, ∑ m : Fin 8, ∑ ρ : Fin 4,
        pderiv4 (α j) (fun y => Z y ρ) x * Q_term m x (Function.update α j ρ))
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      · rw [Finset.sum_comm]
  have htr_LDR_mem :
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => trace014 g 4
          (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)))) x α) := by
    have hcomm_sum : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)) -
             lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)))) :=
      IsSmoothLinCombOn.sum Finset.univ fun f _ =>
        IsSmoothLinCombOn.sum Finset.univ fun e _ =>
          (hD_LDR_mem f e).smul_smooth (hgi_cd f e)
    have htr_pi : IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => ∑ f : Fin 4, ∑ e : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          ((g x)⁻¹ f e * (g x)⁻¹ ρ σ *
            covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons ρ (Fin.cons e α))) *
            lieDerivMetric4 Z g x f σ) :=
      IsSmoothLinCombOn.sum Finset.univ fun f _ =>
        IsSmoothLinCombOn.sum Finset.univ fun e _ =>
          IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
            IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
              (mem_ikFullJet_Pi hg L Z hω_skew f σ).smul_smooth
                (((hgi_cd f e).mul (hgi_cd ρ σ)).mul (hDDR_cd _))
    refine ((hcomm_sum.add hL_boxR_mem).add htr_pi).congr fun x hx => ?_
    have htr4 := lieDeriv04_trace014 hg hZ1 (fun δ => (hDDR_cd δ).of_le (by simp)) hx α
    dsimp only [trace014] at htr4 ⊢
    have h1 :
        (∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)) -
             lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α)))) =
        (∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α))) -
        (∑ f : Fin 4, ∑ e : Fin 4,
          (g x)⁻¹ f e *
            lieDeriv04 Z 6 (covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g))) x
              (Fin.cons f (Fin.cons e α))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    have h2 :
        (∑ f : Fin 4, ∑ e : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          ((g x)⁻¹ f e * (g x)⁻¹ ρ σ *
            covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons ρ (Fin.cons e α))) *
            lieDerivMetric4 Z g x f σ) =
        (∑ f : Fin 4, ∑ e : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (g x)⁻¹ f e * (g x)⁻¹ ρ σ * lieDerivMetric4 Z g x f σ *
            covDeriv04 g 5 (covDeriv04 g 4 (riemannTensor04 g)) x (Fin.cons ρ (Fin.cons e α))) :=
      Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [h1, h2]; linarith
  -- Step 5: Combine `waveOp4 g (W · α) = (waveOp4 - trace014 D² W) + trace014 D(ℒ_Z D R) + trace014 D S_rem`
  have htr_Srem_mem :
      IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew)
        (fun x => trace014 g 4 (covDeriv04 g 5 S_rem) x α) :=
    IsSmoothLinCombOn.sum Finset.univ fun f _ =>
      IsSmoothLinCombOn.sum Finset.univ fun e _ =>
        (hDS_rem_full f e).smul_smooth (hgi_cd f e)
  refine ((hwave_diff.add htr_LDR_mem).add htr_Srem_mem).congr fun x hx => ?_
  have hLDR_cd : ∀ β : Fin 5 → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) y β) U := by
    intro β; unfold lieDeriv04
    exact (ContDiffOn.sum fun σ _ => (hZ σ).mul (contDiffOn_pderiv4_top σ hU (hDR_cd β))).add
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
        (contDiffOn_pderiv4_top (β j) hU (hZ ρ)).mul (hDR_cd _))
  have hS_cd : ∀ β : Fin 5 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => S_rem y β) U := by
    intro β; dsimp only [S_rem]
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ρ _ =>
      (hgi_cd μ ρ).mul (((contDiffOn_const.mul (hP_cd _)).mul (hR_cd _)).sub
        ((hB_cd _).mul (hDR_cd _)))
  have hD_add : ∀ f e : Fin 4,
      covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew)) x (Fin.cons f (Fin.cons e α)) =
        covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g))) x
          (Fin.cons f (Fin.cons e α)) +
        covDeriv04 g 5 S_rem x (Fin.cons f (Fin.cons e α)) := by
    intro f e
    rw [covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hev : (fun y => covDeriv04 g 4 (ikW4 g Z ω_skew) y (Fin.cons e α)) =ᶠ[nhds x]
        (fun y => lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) y (Fin.cons e α) +
          S_rem y (Fin.cons e α)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hDW_split y hy (Fin.cons e α)
    have hd1 : DifferentiableAt ℝ
        (fun y => lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)) y (Fin.cons e α)) x :=
      (((hLDR_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun y => S_rem y (Fin.cons e α)) x :=
      (((hS_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev f, pderiv4_add hd1 hd2 f]
    simp_rw [hDW_split x hx, mul_add, Finset.sum_add_distrib]; ring
  have htr_add :
      trace014 g 4 (covDeriv04 g 5 (covDeriv04 g 4 (ikW4 g Z ω_skew))) x α =
        trace014 g 4 (covDeriv04 g 5 (lieDeriv04 Z 5 (covDeriv04 g 4 (riemannTensor04 g)))) x α +
        trace014 g 4 (covDeriv04 g 5 S_rem) x α := by
    unfold trace014
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hD_add f e]; ring
  linarith


/-! #### Palatini curvature-deformation identity, Ionescu–Klainerman Lemma 2.7, and Proposition 2.9 / `(2.25)` -/

private lemma mem_ikZeroJet_W {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikW4 g Z ω_skew x α) := by
  have hα : α = ![α 0, α 1, α 2, α 3] := by ext i; fin_cases i <;> rfl
  conv => arg 3; rw [hα]
  exact IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inl (α 0, α 1, α 2, α 3))

private lemma mem_ikZeroJet_B {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikB4 g Z ω_skew x ![a, b]) :=
  IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inl (a, b)))

private lemma mem_ikZeroJet_Bdot {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikBdot4 g L Z ω_skew x ![a, b]) :=
  IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inr (Sum.inl (a, b))))

private lemma mem_ikZeroJet_P {U : Set Vec4}
    (g : Sym2Field4) (L Z : VecField4) (ω_skew : Sym2Field4) (a b c : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ikP4 g Z ω_skew x ![a, b, c]) :=
  IsSmoothLinCombOn.basis (ikZeroJetField4 g L Z ω_skew)
    (Sum.inr (Sum.inr (Sum.inr (a, b, c))))

private lemma mem_ikZeroJet_Pi {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => lieDerivMetric4 Z g x a b) :=
  ((mem_ikZeroJet_B g L Z ω_skew a b).add (mem_ikZeroJet_B g L Z ω_skew b a)).congr
    fun _ hx => (ikPi4_and_omega_from_ikB4 hg hω_skew hx a b).1

private lemma mem_ikZeroJet_omega {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) {ω_skew : Sym2Field4}
    (hω_skew : ∀ y ∈ U, ∀ α β : Fin 4, ω_skew y β α = -ω_skew y α β) (a b : Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => ω_skew x a b) :=
  ((mem_ikZeroJet_B g L Z ω_skew a b).sub (mem_ikZeroJet_B g L Z ω_skew b a)).congr
    fun _ hx => (ikPi4_and_omega_from_ikB4 hg hω_skew hx a b).2

private lemma mem_ikZeroJet_lieDerivR {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) (L Z : VecField4) (ω_skew : Sym2Field4)
    (α : Fin 4 → Fin 4) :
    IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => lieDeriv04 Z 4 (riemannTensor04 g) x α) := by
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hR := fun a b c d => contDiffOn_riemannLow4 hg.open_domain hg.smooth hdet a b c d
  have hgi := fun σ τ => contDiffOn_matrix_inv_entry4 hg.open_domain hg.smooth hdet σ τ
  have hbox : IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew)
      (fun x => boxProdR4 g (ikB4 g Z ω_skew) x α) := by
    unfold boxProdR4
    refine IsSmoothLinCombOn.sum Finset.univ fun σ _ =>
      IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
        (((((mem_ikZeroJet_B g L Z ω_skew (α 0) σ).mul_smooth (hR τ (α 1) (α 2) (α 3))).add
           ((mem_ikZeroJet_B g L Z ω_skew (α 1) σ).mul_smooth (hR (α 0) τ (α 2) (α 3)))).add
          ((mem_ikZeroJet_B g L Z ω_skew (α 2) σ).mul_smooth (hR (α 0) (α 1) τ (α 3)))).add
         ((mem_ikZeroJet_B g L Z ω_skew (α 3) σ).mul_smooth (hR (α 0) (α 1) (α 2) τ))).smul_smooth
          (hgi σ τ)
  refine ((mem_ikZeroJet_W g L Z ω_skew α).add hbox).congr fun x _ => ?_
  dsimp only [ikW4]; ring

lemma mem_ikFullJet_of_mem_ikZeroJet {U : Set Vec4}
    {g : Sym2Field4} {L Z : VecField4} {ω_skew : Sym2Field4} {φ : Vec4 → ℝ}
    (hφ : IsSmoothLinCombOn U (ikZeroJetField4 g L Z ω_skew) φ) :
    IsSmoothLinCombOn U (ikFullJetField4 g L Z ω_skew) φ := by
  refine IsSmoothLinCombOn.map_basis (fun m => ?_) hφ
  cases m with
  | inl i => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew) (Sum.inl (i, none))
  | inr b => exact IsSmoothLinCombOn.basis (ikFullJetField4 g L Z ω_skew) (Sum.inr (b, none))

private lemma cons_eval1_1 (a b : Fin 4) : (![a, b] : Fin 2 → Fin 4) 1 = b := rfl

private lemma cons_eval2_1 (a b c : Fin 4) : (![a, b, c] : Fin 3 → Fin 4) 1 = b := rfl

private lemma cons_eval2_2 (a b c : Fin 4) : (![a, b, c] : Fin 3 → Fin 4) 2 = c := rfl

private lemma cons_eval3_1 (a b c d : Fin 4) : (![a, b, c, d] : Fin 4 → Fin 4) 1 = b := rfl

private lemma cons_eval3_2 (a b c d : Fin 4) : (![a, b, c, d] : Fin 4 → Fin 4) 2 = c := rfl

private lemma cons_eval3_3 (a b c d : Fin 4) : (![a, b, c, d] : Fin 4 → Fin 4) 3 = d := rfl

private lemma covDeriv_ikGamma4_comm
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {Z : VecField4} (hZ : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    {x : Vec4} (hx : x ∈ U) (u a b c : Fin 4) :
    covDeriv04 g 3 (ikGamma4 g Z) x ![u, a, b, c] -
      covDeriv04 g 3 (ikGamma4 g Z) x ![a, u, b, c] =
    lieDeriv04 Z 4 (riemannTensor04 g) x ![u, a, c, b] -
      ∑ τ : Fin 4, riemann4 g x τ b u a * lieDerivMetric4 Z g x τ c := by
  have hU := hg.open_domain
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => ne_of_lt (hg.lorentzian z hz).det_neg
  let Z_cov : Tensor04 1 := fun y i => covectorLower4 g Z y (i 0)
  have hZ_cov_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z_cov y γ) U := by
    intro γ; dsimp [Z_cov]; unfold covectorLower4
    exact ContDiffOn.sum fun μ _ => (hg.smooth (γ 0) μ).mul (hZ μ)
  let F : Tensor04 2 := covDeriv04 g 1 Z_cov
  have hF_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => F y γ) U :=
    contDiffOn_covDeriv04 hU hg.smooth hdet hZ_cov_cd
  have hF_eq : ∀ y : Vec4, ∀ p q : Fin 4, F y ![p, q] = covDerivCovec4 g Z y p q := by
    intro y p q
    have hc : (![p, q] : Fin 2 → Fin 4) = Fin.cons p ![q] := by ext i; fin_cases i <;> rfl
    dsimp [F]; rw [hc, covDeriv04_cons, Fin.sum_univ_one]
    have hu : ∀ τ : Fin 4, Function.update (![q] : Fin 1 → Fin 4) 0 τ = ![τ] := by
      intro τ; ext i; fin_cases i; simp
    simp_rw [Matrix.cons_val_zero, hu]; rfl
  have hDF_eq : ∀ y : Vec4, ∀ p q r : Fin 4,
      covDeriv04 g 2 F y ![p, q, r] = covDeriv2Covec4 g Z y p q r := by
    intro y p q r
    have hc : (![p, q, r] : Fin 3 → Fin 4) = Fin.cons p ![q, r] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![q, r] : Fin 2 → Fin 4) 0 τ = ![τ, r] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![q, r] : Fin 2 → Fin 4) 1 τ = ![q, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval1_1]
    simp_rw [hu0, hu1, hF_eq, ← Finset.sum_add_distrib]; rfl
  let RZ : Tensor04 3 := fun y idx =>
    ∑ d : Fin 4, riemannLow4 g y (idx 2) (idx 1) (idx 0) d * Z y d
  have hRlow_cd := fun p q r s => contDiffOn_riemannLow4 hU hg.smooth hdet p q r s
  have hRZ_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => RZ y γ) U :=
    fun γ => ContDiffOn.sum fun d _ => (hRlow_cd (γ 2) (γ 1) (γ 0) d).mul (hZ d)
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ ρ).mul (contDiffOn_pderiv4_top ρ hU (hg.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth ρ q).mul (contDiffOn_pderiv4_top p hU (hZ ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth p ρ).mul (contDiffOn_pderiv4_top q hU (hZ ρ)))
  have hkost : ∀ y ∈ U, ∀ γ : Fin 3 → Fin 4,
      covDeriv04 g 2 F y γ = RZ y γ + ikGamma4 g Z y γ := by
    intro y hy γ
    have hγ : γ = ![γ 0, γ 1, γ 2] := by ext i; fin_cases i <;> rfl
    rw [hγ, hDF_eq]
    exact general_kostant_second_covDeriv4 hg (fun μ => (hZ μ).of_le (by simp)) hy (γ 0) (γ 1) (γ 2)
  have hΓZ_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikGamma4 g Z y γ) U :=
    fun γ => ((contDiffOn_covDeriv04 hU hg.smooth hdet hF_cd γ).sub (hRZ_cd γ)).congr
      fun y hy => by linarith [hkost y hy γ]
  have hD_kost : ∀ w v : Fin 4,
      covDeriv04 g 3 (covDeriv04 g 2 F) x ![w, v, b, c] =
        covDeriv04 g 3 RZ x ![w, v, b, c] + covDeriv04 g 3 (ikGamma4 g Z) x ![w, v, b, c] := by
    intro w v
    have hc4 : (![w, v, b, c] : Fin 4 → Fin 4) = Fin.cons w ![v, b, c] := by
      ext i; fin_cases i <;> rfl
    rw [hc4, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons]
    have hev : (fun y => covDeriv04 g 2 F y ![v, b, c]) =ᶠ[nhds x]
        (fun y => RZ y ![v, b, c] + ikGamma4 g Z y ![v, b, c]) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hkost y hy ![v, b, c]
    have hd1 : DifferentiableAt ℝ (fun y => RZ y ![v, b, c]) x :=
      (((hRZ_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun y => ikGamma4 g Z y ![v, b, c]) x :=
      (((hΓZ_cd _).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_eq_of_eventuallyEq hev w, pderiv4_add hd1 hd2 w]
    simp_rw [hkost x hx, mul_add, Finset.sum_add_distrib]; ring
  -- Covariant Leibniz rule on `RZ y ![v, b, c] = ∑ d, riemannLow4 g y c b v d * Z y d`
  have hD_RZ : ∀ w v : Fin 4,
      covDeriv04 g 3 RZ x ![w, v, b, c] =
        ∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![w, c, b, v, d] * Z x d +
           riemannLow4 g x c b v d * covDerivVecSlot4 g Z x d w) := by
    intro w v
    have hc4 : (![w, v, b, c] : Fin 4 → Fin 4) = Fin.cons w ![v, b, c] := by
      ext i; fin_cases i <;> rfl
    rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
    have hu0 : ∀ τ : Fin 4, Function.update (![v, b, c] : Fin 3 → Fin 4) 0 τ = ![τ, b, c] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![v, b, c] : Fin 3 → Fin 4) 1 τ = ![v, τ, c] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu2 : ∀ τ : Fin 4, Function.update (![v, b, c] : Fin 3 → Fin 4) 2 τ = ![v, b, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
    simp_rw [hu0, hu1, hu2]
    have hdR : ∀ d : Fin 4, DifferentiableAt ℝ (fun y => riemannLow4 g y c b v d) x := fun d =>
      (((hRlow_cd c b v d).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hdZ : ∀ d : Fin 4, DifferentiableAt ℝ (fun y => Z y d) x := fun d =>
      (((hZ d).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hp_RZ : pderiv4 w (fun y => RZ y ![v, b, c]) x =
        ∑ d : Fin 4, (pderiv4 w (fun y => riemannLow4 g y c b v d) x * Z x d +
          riemannLow4 g x c b v d * pderiv4 w (fun y => Z y d) x) := by
      dsimp only [RZ]
      simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
      rw [pderiv4_sum Finset.univ (fun d _ => (hdR d).fun_mul (hdZ d)) w]
      exact Finset.sum_congr rfl fun d _ => pderiv4_mul (hdR d) (hdZ d) w
    rw [hp_RZ]
    have hDR_exp : ∀ d : Fin 4,
        covDeriv04 g 4 (riemannTensor04 g) x ![w, c, b, v, d] =
          pderiv4 w (fun y => riemannLow4 g y c b v d) x -
            ∑ τ : Fin 4,
              (christoffel4 g x τ w c * riemannLow4 g x τ b v d +
               christoffel4 g x τ w b * riemannLow4 g x c τ v d +
               christoffel4 g x τ w v * riemannLow4 g x c b τ d +
               christoffel4 g x τ w d * riemannLow4 g x c b v τ) := by
      intro d
      have hc5 : (![w, c, b, v, d] : Fin 5 → Fin 4) = Fin.cons w ![c, b, v, d] := by
        ext i; fin_cases i <;> rfl
      rw [hc5, covDeriv04_cons, Fin.sum_univ_four]
      have h0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 0 τ) =
          riemannLow4 g x τ b v d := fun _ => rfl
      have h1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 1 τ) =
          riemannLow4 g x c τ v d := fun _ => rfl
      have h2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 2 τ) =
          riemannLow4 g x c b τ d := fun _ => rfl
      have h3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, v, d] 3 τ) =
          riemannLow4 g x c b v τ := fun _ => rfl
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [h0, h1, h2, h3]
      unfold riemannTensor04
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [← Finset.sum_add_distrib]
    simp_rw [hDR_exp]
    unfold covDerivVecSlot4
    dsimp only [RZ]
    simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
    simp only [Fin.sum_univ_four]
    ring
  -- Commutator `(D_u D_a F)_{bc} - (D_a D_u F)_{bc}` from `covDeriv04_comm` (`k = 2`)
  have hcomm_F :
      covDeriv04 g 3 (covDeriv04 g 2 F) x ![u, a, b, c] -
        covDeriv04 g 3 (covDeriv04 g 2 F) x ![a, u, b, c] =
      -∑ τ : Fin 4, (riemann4 g x τ b u a * F x ![τ, c] + riemann4 g x τ c u a * F x ![b, τ]) := by
    have hr := covDeriv04_comm hg (fun γ => (hF_cd γ).of_le (by simp)) hx u a ![b, c]
    have hc1 : Fin.cons u (Fin.cons a ![b, c]) = ![u, a, b, c] := by ext i; fin_cases i <;> rfl
    have hc2 : Fin.cons a (Fin.cons u ![b, c]) = ![a, u, b, c] := by ext i; fin_cases i <;> rfl
    rw [hc1, hc2, Fin.sum_univ_two] at hr
    have hu0 : ∀ τ : Fin 4, Function.update (![b, c] : Fin 2 → Fin 4) 0 τ = ![τ, c] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![b, c] : Fin 2 → Fin 4) 1 τ = ![b, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval1_1] at hr
    simp_rw [hu0, hu1, ← Finset.sum_add_distrib] at hr
    exact hr
  -- Expand `lieDeriv04 Z 4 (riemannTensor04 g) x ![u, a, c, b]` via `lieDeriv04_eq_covDeriv04`
  have hLR_exp :
      lieDeriv04 Z 4 (riemannTensor04 g) x ![u, a, c, b] =
        (∑ d : Fin 4, Z x d * covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b]) +
        (∑ d : Fin 4,
          (covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b +
           covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b +
           covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b +
           covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d)) := by
    rw [lieDeriv04_eq_covDeriv04 hg hx ![u, a, c, b]]
    conv_lhs => arg 2; rw [Fin.sum_univ_four]
    have hc5 : ∀ d : Fin 4, Fin.cons d ![u, a, c, b] = ![d, u, a, c, b] := by
      intro d; ext i; fin_cases i <;> rfl
    have h0 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 0 d) =
        riemannLow4 g x d a c b := fun _ => rfl
    have h1 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 1 d) =
        riemannLow4 g x u d c b := fun _ => rfl
    have h2 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 2 d) =
        riemannLow4 g x u a d b := fun _ => rfl
    have h3 : ∀ d : Fin 4, riemannTensor04 g x (Function.update ![u, a, c, b] 3 d) =
        riemannLow4 g x u a c d := fun _ => rfl
    simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
    simp_rw [hc5, h0, h1, h2, h3, ← Finset.sum_add_distrib]
  -- Match `DR` terms via 2nd Bianchi (`riemannLow4_bianchi2`) + pair symmetry + skew34
  have hDR_match : ∀ d : Fin 4,
      -(covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
        covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) =
      covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b] := by
    intro d
    have hb2 := riemannLow4_bianchi2 hg hx u c b a d
    have hskew : covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, d, u] =
        -covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d] := by
      have hc1 : (![a, c, b, d, u] : Fin 5 → Fin 4) = Fin.cons a ![c, b, d, u] := by
        ext i; fin_cases i <;> rfl
      have hc2 : (![a, c, b, u, d] : Fin 5 → Fin 4) = Fin.cons a ![c, b, u, d] := by
        ext i; fin_cases i <;> rfl
      rw [hc1, hc2, covDeriv04_cons, covDeriv04_cons]
      conv_lhs => rw [Fin.sum_univ_four]
      conv_rhs => rw [Fin.sum_univ_four]
      have hev : (fun y => riemannTensor04 g y ![c, b, d, u]) =ᶠ[nhds x]
          (fun y => -riemannTensor04 g y ![c, b, u, d]) := by
        filter_upwards [hU.mem_nhds hx] with y _
        exact riemannLow4_skew34 g y c b u d
      rw [pderiv4_eq_of_eventuallyEq hev a, pderiv4_neg a]
      have h0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 0 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 0 τ) :=
        fun τ => riemannLow4_skew34 g x τ b u d
      have h1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 1 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 1 τ) :=
        fun τ => riemannLow4_skew34 g x c τ u d
      have h2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 2 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 3 τ) :=
        fun τ => riemannLow4_skew34 g x c b u τ
      have h3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, d, u] 3 τ) =
          -riemannTensor04 g x (Function.update ![c, b, u, d] 2 τ) :=
        fun τ => riemannLow4_skew34 g x c b τ d
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [h0, h1, h2, h3, mul_neg, Finset.sum_neg_distrib]; ring
    have hps : covDeriv04 g 4 (riemannTensor04 g) x ![d, c, b, u, a] =
        covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b] := by
      have hc1 : (![d, c, b, u, a] : Fin 5 → Fin 4) = Fin.cons d ![c, b, u, a] := by
        ext i; fin_cases i <;> rfl
      have hc2 : (![d, u, a, c, b] : Fin 5 → Fin 4) = Fin.cons d ![u, a, c, b] := by
        ext i; fin_cases i <;> rfl
      rw [hc1, hc2, covDeriv04_cons, covDeriv04_cons]
      conv_lhs => rw [Fin.sum_univ_four]
      conv_rhs => rw [Fin.sum_univ_four]
      have hev : (fun y => riemannTensor04 g y ![c, b, u, a]) =ᶠ[nhds x]
          (fun y => riemannTensor04 g y ![u, a, c, b]) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact riemannLow4_pair_symm hg hy u a c b
      rw [pderiv4_eq_of_eventuallyEq hev d]
      have h0 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 0 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 2 τ) :=
        fun τ => riemannLow4_pair_symm hg hx u a τ b
      have h1 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 1 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 3 τ) :=
        fun τ => riemannLow4_pair_symm hg hx u a c τ
      have h2 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 2 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 0 τ) :=
        fun τ => riemannLow4_pair_symm hg hx τ a c b
      have h3 : ∀ τ : Fin 4, riemannTensor04 g x (Function.update ![c, b, u, a] 3 τ) =
          riemannTensor04 g x (Function.update ![u, a, c, b] 1 τ) :=
        fun τ => riemannLow4_pair_symm hg hx u τ c b
      simp only [Matrix.cons_val_zero, cons_eval3_1, cons_eval3_2, cons_eval3_3]
      simp_rw [h0, h1, h2, h3]; ring
    linarith
  have hR_slot_u : ∀ d : Fin 4, -riemannLow4 g x c b a d = riemannLow4 g x d a c b := fun d => by
    rw [riemannLow4_pair_symm hg hx a d c b, riemannLow4_skew12 hg hx a d c b]
  have hR_slot_a : ∀ d : Fin 4, riemannLow4 g x c b u d = riemannLow4 g x u d c b :=
    fun d => riemannLow4_pair_symm hg hx u d c b
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  have hslot_c :
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b) =
        ∑ τ : Fin 4, riemann4 g x τ b u a * F x ![c, τ] := by
    have hraise := fun d => covDerivVecSlot4_eq_raise_covDerivCovec4 hg
      (fun μ => (hZ μ).of_le (by simp)) hx d c
    simp_rw [hraise, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [riemann4_eq_inv_mul_riemannLow4 hg hx τ b u a, hF_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [his d τ, riemannLow4_pair_symm hg hx u a d b]; ring
  have hslot_b :
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d) =
        -∑ τ : Fin 4, riemann4 g x τ c u a * F x ![b, τ] := by
    have hraise := fun d => covDerivVecSlot4_eq_raise_covDerivCovec4 hg
      (fun μ => (hZ μ).of_le (by simp)) hx d b
    simp_rw [hraise, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [riemann4_eq_inv_mul_riemannLow4 hg hx τ c u a, hF_eq, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hR : riemannLow4 g x u a c d = -riemannLow4 g x d c u a := by
      rw [riemannLow4_skew34 g x u a d c, riemannLow4_pair_symm hg hx d c u a]
    rw [his d τ, hR]; ring
  have hπ_F : ∀ τ : Fin 4, lieDerivMetric4 Z g x τ c = F x ![τ, c] + F x ![c, τ] := fun τ => by
    rw [hF_eq, hF_eq]
    exact (covDerivCovec4_add_swap_eq_lieDerivMetric4 hg
      (fun μ => (hZ μ).of_le (by simp)) hx τ c).symm
  have h1 := hD_kost u a
  have h2 := hD_kost a u
  rw [hD_RZ u a] at h1
  rw [hD_RZ a u] at h2
  have hdiff :
      covDeriv04 g 3 (ikGamma4 g Z) x ![u, a, b, c] -
        covDeriv04 g 3 (ikGamma4 g Z) x ![a, u, b, c] =
      (covDeriv04 g 3 (covDeriv04 g 2 F) x ![u, a, b, c] -
        covDeriv04 g 3 (covDeriv04 g 2 F) x ![a, u, b, c]) -
      (∑ d : Fin 4,
        (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
          covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) * Z x d) -
      (∑ d : Fin 4, riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u) +
      (∑ d : Fin 4, riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a) := by
    have hcomb :
        (∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] * Z x d +
            riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u)) -
        (∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d] * Z x d +
            riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a)) =
        (∑ d : Fin 4,
          (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
            covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) * Z x d) +
        (∑ d : Fin 4, riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u) -
        (∑ d : Fin 4, riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a) := by
      simp only [Fin.sum_univ_four]; ring
    linarith
  rw [hdiff, hcomm_F, hLR_exp]
  simp_rw [hπ_F]
  have hZ_sum :
      -(∑ d : Fin 4,
        (covDeriv04 g 4 (riemannTensor04 g) x ![u, c, b, a, d] -
          covDeriv04 g 4 (riemannTensor04 g) x ![a, c, b, u, d]) * Z x d) =
      ∑ d : Fin 4, Z x d * covDeriv04 g 4 (riemannTensor04 g) x ![d, u, a, c, b] := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hDR_match d]; ring
  have hu_sum :
      -(∑ d : Fin 4, riemannLow4 g x c b a d * covDerivVecSlot4 g Z x d u) =
      ∑ d : Fin 4, covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hR_slot_u d]; ring
  have ha_sum :
      (∑ d : Fin 4, riemannLow4 g x c b u d * covDerivVecSlot4 g Z x d a) =
      ∑ d : Fin 4, covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b :=
    Finset.sum_congr rfl fun d _ => by rw [hR_slot_a d]; ring
  have hsplit_rhs :
      (∑ d : Fin 4,
        (covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b +
         covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b +
         covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b +
         covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d)) =
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d u * riemannLow4 g x d a c b) +
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d a * riemannLow4 g x u d c b) +
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d c * riemannLow4 g x u a d b) +
      (∑ d : Fin 4, covDerivVecSlot4 g Z x d b * riemannLow4 g x u a c d) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit_rhs, hslot_c, hslot_b]
  have hsub_eq : ∀ A B C D : ℝ, A - B - C + D = A + (-B) + (-C) + D := by intros; ring
  rw [hsub_eq, hZ_sum, hu_sum, ha_sum]
  simp only [Fin.sum_univ_four]; ring

private lemma ik_lemma_2_6_P_orthogonality
    {g : Sym2Field4} {U : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U)
    {L Z : VecField4} {ω_skew : Sym2Field4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => L y μ) U)
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y μ) U)
    (h28 : ∀ y ∈ U, ∀ α : Fin 4, ∑ μ : Fin 4, L y μ * lieDerivMetric4 Z g y α μ = 0)
    (hω_transport : ∀ y ∈ U, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L y) ω_skew y α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z g y α ρ * covDerivVecSlot4 g L y ρ β -
           lieDerivMetric4 Z g y β ρ * covDerivVecSlot4 g L y ρ α))
    {x : Vec4} (hx : x ∈ U) (α β : Fin 4) :
    ∑ μ : Fin 4, L x μ * ikP4 g Z ω_skew x ![α, β, μ] = 0 := by
  have hU := hg.open_domain
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z g y p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd ρ).mul (contDiffOn_pderiv4_top ρ hU (hg.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth ρ q).mul (contDiffOn_pderiv4_top p hU (hZ_cd ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg.smooth p ρ).mul (contDiffOn_pderiv4_top q hU (hZ_cd ρ)))
  have hL_Dπ : ∀ u v : Fin 4,
      ∑ μ : Fin 4, L x μ * covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![v, μ]) =
        -∑ μ : Fin 4, lieDerivMetric4 Z g x v μ * covDerivVecSlot4 g L x μ u := by
    intro u v
    have hd0 : pderiv4 u (fun y => ∑ μ : Fin 4, L y μ * lieDerivMetric4 Z g y v μ) x = 0 := by
      have hev : (fun y => ∑ μ : Fin 4, L y μ * lieDerivMetric4 Z g y v μ) =ᶠ[nhds x]
          fun _ => 0 := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact h28 y hy v
      rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
    have hdL : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => L y μ) x := fun μ =>
      (((hL_cd μ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hdπ : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => lieDerivMetric4 Z g y v μ) x := fun μ =>
      (((hπ_cd v μ).contDiffAt (hU.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_sum Finset.univ (fun μ _ => (hdL μ).fun_mul (hdπ μ)) u] at hd0
    have hexp_p : (∑ μ : Fin 4, pderiv4 u (fun y => L y μ * lieDerivMetric4 Z g y v μ) x) =
        ∑ μ : Fin 4, (pderiv4 u (fun y => L y μ) x * lieDerivMetric4 Z g x v μ +
          L x μ * pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv4_mul (hdL μ) (hdπ μ) u
    rw [hexp_p] at hd0
    have hexp_Dπ : ∀ μ : Fin 4,
        covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons u ![v, μ]) =
          pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x -
            ∑ τ : Fin 4,
              (christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ +
               christoffel4 g x τ u μ * lieDerivMetric4 Z g x v τ) := by
      intro μ
      rw [covDeriv04_cons, Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4, Function.update (![v, μ] : Fin 2 → Fin 4) 0 τ = ![τ, μ] := by
        intro τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ τ : Fin 4, Function.update (![v, μ] : Fin 2 → Fin 4) 1 τ = ![v, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      simp_rw [hu0, hu1, ← Finset.sum_add_distrib]; rfl
    simp_rw [hexp_Dπ]
    have hcs : ∀ τ σ : Fin 4, christoffel4 g x τ u σ = christoffel4 g x τ σ u :=
      fun τ σ => christoffel4_symm_on hU (fun z hz => (hg.lorentzian z hz).symm) hx τ u σ
    have hτ_zero : ∀ τ : Fin 4, ∑ μ : Fin 4, L x μ * lieDerivMetric4 Z g x τ μ = 0 :=
      fun τ => h28 x hx τ
    have hkill_τ :
        (∑ μ : Fin 4, L x μ * ∑ τ : Fin 4, christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ) = 0 := by
      trans (∑ τ : Fin 4, christoffel4 g x τ u v *
        (∑ μ : Fin 4, L x μ * lieDerivMetric4 Z g x τ μ))
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun μ _ => by ring
      · simp_rw [hτ_zero, mul_zero, Finset.sum_const_zero]
    unfold covDerivVecSlot4
    have hsplit_lhs :
        (∑ μ : Fin 4, L x μ *
          (pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x -
            ∑ τ : Fin 4,
              (christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ +
               christoffel4 g x τ u μ * lieDerivMetric4 Z g x v τ))) =
        (∑ μ : Fin 4, L x μ * pderiv4 u (fun y => lieDerivMetric4 Z g y v μ) x) -
        (∑ μ : Fin 4, L x μ * ∑ τ : Fin 4, christoffel4 g x τ u v * lieDerivMetric4 Z g x τ μ) -
        (∑ μ : Fin 4, L x μ * ∑ τ : Fin 4, christoffel4 g x τ u μ * lieDerivMetric4 Z g x v τ) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit_lhs, hkill_τ, sub_zero]
    simp only [Fin.sum_univ_four] at hd0 ⊢
    linarith
  have hL_Dω :
      (∑ μ : Fin 4, L x μ *
        covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons μ ![α, β])) =
      covDerivSym2Along4 g (L x) ω_skew x α β := by
    unfold covDerivSym2Along4
    have hexp : ∀ μ : Fin 4,
        covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons μ ![α, β]) =
          pderiv4 μ (fun y => ω_skew y α β) x -
            ∑ τ : Fin 4, (christoffel4 g x τ μ α * ω_skew x τ β +
              christoffel4 g x τ μ β * ω_skew x α τ) := by
      intro μ
      rw [covDeriv04_cons, Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 0 τ = ![τ, β] := by
        intro τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ τ : Fin 4, Function.update (![α, β] : Fin 2 → Fin 4) 1 τ = ![α, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      simp_rw [hu0, hu1, ← Finset.sum_add_distrib]; rfl
    simp_rw [hexp]; simp only [Fin.sum_univ_four]; ring
  have hsplit_P :
      (∑ μ : Fin 4, L x μ * ikP4 g Z ω_skew x ![α, β, μ]) =
        (∑ μ : Fin 4, L x μ * covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons α ![β, μ])) -
        (∑ μ : Fin 4, L x μ * covDeriv04 g 2 (ikPi4 g Z) x (Fin.cons β ![α, μ])) -
        (∑ μ : Fin 4, L x μ *
          covDeriv04 g 2 (fun y i => ω_skew y (i 0) (i 1)) x (Fin.cons μ ![α, β])) := by
    unfold ikP4
    simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit_P, hL_Dπ α β, hL_Dπ β α, hL_Dω, hω_transport x hx α β]
  simp only [Fin.sum_univ_four]; ring

lemma ik_lemma_2_7_transport_of_orthogonality
    {W_amb V_f W_loc : Set Vec3}
    (_hW_amb : IsOpen W_amb) (hW_loc : IsOpen W_loc)
    (hV_f_sub : V_f ⊆ W_amb) (hW_loc_sub : W_loc ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    {L Z_ext : VecField4} {ω_skew : Sym2Field4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc))
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc))
    (hω_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew x α β) (stationaryCylinder4 W_loc))
    (hL_geod : ∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0)
    (hω_skew : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4, ω_skew x β α = -ω_skew x α β)
    (hZ_jacobi : ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g Z_ext x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext x ρ)
    (hω_transport : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L x) ω_skew x α β =
        ∑ ρ : Fin 4,
          (lieDerivMetric4 Z_ext g x α ρ * covDerivVecSlot4 g L x ρ β -
           lieDerivMetric4 Z_ext g x β ρ * covDerivVecSlot4 g L x ρ α))
    (h28 : ∀ x ∈ stationaryCylinder4 W_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x α β = 0)
    (b_idx : ikBaseTransIdx4) :
    IsSmoothLinCombOn (stationaryCylinder4 W_loc)
      (ikZeroJetField4 g L Z_ext ω_skew)
      (fun x => dirDeriv4 (ikBaseTransField4 g L Z_ext ω_skew b_idx) x (L x)) := by
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hW_loc_amb : W_loc ⊆ W_amb := hW_loc_sub.trans hV_f_sub
  have hU_sub_amb : U_loc ⊆ stationaryCylinder4 W_amb := stationaryCylinder4_mono hW_loc_amb
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc, fun μ ν => (hg.smooth μ ν).mono hU_sub_amb,
     fun x hx => hg.lorentzian x (hU_sub_amb hx)⟩
  have hdet_loc : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  have hΓ_cd := fun τ u v => contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ u v
  have hgi_cd := fun p q => contDiffOn_matrix_inv_entry4 hU_loc hg_loc.smooth hdet_loc p q
  have hRlow_cd := fun p q r s => contDiffOn_riemannLow4 hU_loc hg_loc.smooth hdet_loc p q r s
  have hR4_cd : ∀ τ p q r : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemann4 g x τ p q r) U_loc := by
    intro τ p q r
    refine (ContDiffOn.sum (s := Finset.univ) fun s _ =>
      (hgi_cd τ s).mul (hRlow_cd s p q r)).congr fun x hx =>
      riemann4_eq_inv_mul_riemannLow4 hg_loc hx τ p q r
  have hDL_cd : ∀ ρ u : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDerivVecSlot4 g L x ρ u) U_loc := by
    intro ρ u; unfold covDerivVecSlot4
    exact (contDiffOn_pderiv4_top u hU_loc (hL_cd ρ)).add
      (ContDiffOn.sum fun τ _ => (hΓ_cd ρ u τ).mul (hL_cd τ))
  have hπ_cd : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 Z_ext g y p q) U_loc := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd ρ).mul (contDiffOn_pderiv4_top ρ hU_loc (hg_loc.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth ρ q).mul (contDiffOn_pderiv4_top p hU_loc (hZ_cd ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth p ρ).mul (contDiffOn_pderiv4_top q hU_loc (hZ_cd ρ)))
  have hB_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g Z_ext ω_skew y γ) U_loc :=
    fun γ => contDiffOn_const.mul ((hπ_cd (γ 0) (γ 1)).add (hω_cd (γ 0) (γ 1)))
  have hP_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g Z_ext ω_skew y γ) U_loc := by
    intro γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (fun δ => hπ_cd (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (fun δ => hω_cd (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  have h210_P : ∀ x ∈ U_loc, ∀ α β : Fin 4,
      ∑ μ : Fin 4, L x μ * ikP4 g Z_ext ω_skew x ![α, β, μ] = 0 :=
    fun x hx α β => ik_lemma_2_6_P_orthogonality hg_loc hL_cd hZ_cd h28 hω_transport hx α β
  -- Branch 1 helper: `dirDeriv4 (B_{ab}) (L ·) ∈ ℳ(W, B, Ḃ, P)` (needed in both B and Ḃ branches)
  have hdir_B : ∀ a b : Fin 4,
      IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 (fun y => ikB4 g Z_ext ω_skew y ![a, b]) x (L x)) := by
    intro a b
    have hchr : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => ∑ ρ : Fin 4, ∑ τ : Fin 4,
          ((L x ρ * christoffel4 g x τ ρ a) * ikB4 g Z_ext ω_skew x ![τ, b] +
           (L x ρ * christoffel4 g x τ ρ b) * ikB4 g Z_ext ω_skew x ![a, τ])) :=
      IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          ((mem_ikZeroJet_B g L Z_ext ω_skew τ b).smul_smooth ((hL_cd ρ).mul (hΓ_cd τ ρ a))).add
          ((mem_ikZeroJet_B g L Z_ext ω_skew a τ).smul_smooth ((hL_cd ρ).mul (hΓ_cd τ ρ b)))
    refine ((mem_ikZeroJet_Bdot g L Z_ext ω_skew a b).add hchr).congr fun x _ => ?_
    unfold ikBdot4 dirDeriv4
    have hexp : ∀ ρ : Fin 4,
        covDeriv04 g 2 (ikB4 g Z_ext ω_skew) x (Fin.cons ρ ![a, b]) =
          pderiv4 ρ (fun y => ikB4 g Z_ext ω_skew y ![a, b]) x -
            ∑ τ : Fin 4, (christoffel4 g x τ ρ a * ikB4 g Z_ext ω_skew x ![τ, b] +
              christoffel4 g x τ ρ b * ikB4 g Z_ext ω_skew x ![a, τ]) := by
      intro ρ
      rw [covDeriv04_cons, Fin.sum_univ_two]
      have hu0 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 0 τ = ![τ, b] := by
        intro τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 1 τ = ![a, τ] := by
        intro τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      simp_rw [hu0, hu1, ← Finset.sum_add_distrib]
    simp_rw [hexp]
    simp only [Fin.sum_univ_four]; ring
  -- Symmetry of `D_u π_{p, q} = D_u π_{q, p}` on `U_loc`
  have hDπ_sym : ∀ y ∈ U_loc, ∀ u p q : Fin 4,
      covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons u ![p, q]) =
        covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons u ![q, p]) := by
    intro y hy u p q
    rw [covDeriv04_cons, covDeriv04_cons, Fin.sum_univ_two, Fin.sum_univ_two]
    have hπ_s : ∀ z ∈ U_loc, ∀ r s : Fin 4, lieDerivMetric4 Z_ext g z r s = lieDerivMetric4 Z_ext g z s r := by
      intro z hz r s
      have hr := (ikPi4_and_omega_from_ikB4 (Z := Z_ext) hg_loc hω_skew hz r s).1
      have hs := (ikPi4_and_omega_from_ikB4 (Z := Z_ext) hg_loc hω_skew hz s r).1
      linarith
    have hev : (fun z => ikPi4 g Z_ext z ![p, q]) =ᶠ[nhds y] (fun z => ikPi4 g Z_ext z ![q, p]) := by
      filter_upwards [hU_loc.mem_nhds hy] with z hz
      exact hπ_s z hz p q
    rw [pderiv4_eq_of_eventuallyEq hev u]
    have hu0 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 0 τ = ![τ, s] := by
      intro r s τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ (r s τ : Fin 4), Function.update (![r, s] : Fin 2 → Fin 4) 1 τ = ![r, τ] := by
      intro r s τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, cons_eval1_1]
    simp_rw [hu0, hu1]
    dsimp [ikPi4]
    have hs1 : ∀ τ : Fin 4, lieDerivMetric4 Z_ext g y τ p = lieDerivMetric4 Z_ext g y p τ :=
      fun τ => hπ_s y hy τ p
    have hs2 : ∀ τ : Fin 4, lieDerivMetric4 Z_ext g y q τ = lieDerivMetric4 Z_ext g y τ q :=
      fun τ => hπ_s y hy q τ
    simp_rw [hs1, hs2]; ring
  have hΓ_expand : ∀ y ∈ U_loc, ∀ u v w : Fin 4,
      ikGamma4 g Z_ext y ![u, v, w] =
        (1 / 2 : ℝ) *
          (covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons u ![v, w]) +
           covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons v ![u, w]) -
           covDeriv04 g 2 (ikPi4 g Z_ext) y (Fin.cons w ![u, v])) :=
    fun _ _ _ _ _ => rfl
  have hΓZ_cd : ∀ γ : Fin 3 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikGamma4 g Z_ext y γ) U_loc := by
    intro γ
    have hDπ := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2) (V := ikPi4 g Z_ext)
      (fun δ => hπ_cd (δ 0) (δ 1))
    refine ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      (((hDπ (Fin.cons (γ 0) ![γ 1, γ 2])).add (hDπ (Fin.cons (γ 1) ![γ 0, γ 2]))).sub
        (hDπ (Fin.cons (γ 2) ![γ 0, γ 1])))).congr fun y hy => ?_
    have hγ : γ = ![γ 0, γ 1, γ 2] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hγ]
    exact hΓ_expand y hy (γ 0) (γ 1) (γ 2)
  rcases b_idx with ⟨a, b⟩ | ⟨⟨a, b⟩ | ⟨a, b, m⟩⟩
  · -- Case 1: `B_{ab}`
    exact hdir_B a b
  · -- Case 2 (`(2.12)`): `Ḃ_{ab}`
    -- Decomposition `ikBdot4 y ![a, b] = ½ T_π(y) + ½ T_ω(y)` on `U_loc`
    let T_π : Tensor04 2 := fun y idx =>
      ∑ n : Fin 4, L y n * covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, idx 0, idx 1]
    let T_ω : Vec4 → ℝ := fun y =>
      ∑ r : Fin 4,
        (lieDerivMetric4 Z_ext g y a r * covDerivVecSlot4 g L y r b -
         lieDerivMetric4 Z_ext g y b r * covDerivVecSlot4 g L y r a)
    have hDπ_cd : ∀ γ : Fin 3 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y γ) U_loc :=
      contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (fun δ => hπ_cd (δ 0) (δ 1))
    have hT_π_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => T_π y γ) U_loc :=
      fun γ => ContDiffOn.sum fun n _ => (hL_cd n).mul (hDπ_cd ![n, γ 0, γ 1])
    have hT_ω_cd : ContDiffOn ℝ (⊤ : ℕ∞) T_ω U_loc :=
      ContDiffOn.sum fun r _ =>
        ((hπ_cd a r).mul (hDL_cd r b)).sub ((hπ_cd b r).mul (hDL_cd r a))
    have hBdot_split : ∀ y ∈ U_loc, ∀ u v : Fin 4,
        ikBdot4 g L Z_ext ω_skew y ![u, v] =
          (1 / 2 : ℝ) * T_π y ![u, v] +
          (1 / 2 : ℝ) *
            ∑ r : Fin 4,
              (lieDerivMetric4 Z_ext g y u r * covDerivVecSlot4 g L y r v -
               lieDerivMetric4 Z_ext g y v r * covDerivVecSlot4 g L y r u) := by
      intro y hy u v
      unfold ikBdot4
      have hDB : ∀ n : Fin 4,
          covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![u, v]) =
            (1 / 2 : ℝ) * covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, u, v] +
            (1 / 2 : ℝ) *
              (pderiv4 n (fun z => ω_skew z u v) y -
                ∑ τ : Fin 4, (christoffel4 g y τ n u * ω_skew y τ v +
                  christoffel4 g y τ n v * ω_skew y u τ)) := by
        intro n
        have hc3 : (![n, u, v] : Fin 3 → Fin 4) = Fin.cons n ![u, v] := by
          ext i; fin_cases i <;> rfl
        rw [hc3, covDeriv04_cons, covDeriv04_cons, Fin.sum_univ_two, Fin.sum_univ_two]
        have hu0 : ∀ τ : Fin 4, Function.update (![u, v] : Fin 2 → Fin 4) 0 τ = ![τ, v] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu1 : ∀ τ : Fin 4, Function.update (![u, v] : Fin 2 → Fin 4) 1 τ = ![u, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval1_1]
        simp_rw [hu0, hu1]
        have hd1 : DifferentiableAt ℝ (fun z => lieDerivMetric4 Z_ext g z u v) y :=
          (((hπ_cd u v).contDiffAt (hU_loc.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
        have hd2 : DifferentiableAt ℝ (fun z => ω_skew z u v) y :=
          (((hω_cd u v).contDiffAt (hU_loc.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
        have hfnB : (fun z => ikB4 g Z_ext ω_skew z ![u, v]) =
            (fun z => (1 / 2 : ℝ) * (lieDerivMetric4 Z_ext g z u v + ω_skew z u v)) := rfl
        have hfnπ : (fun z => ikPi4 g Z_ext z ![u, v]) =
            (fun z => lieDerivMetric4 Z_ext g z u v) := rfl
        rw [hfnB, hfnπ, pderiv4_const_mul (hd1.fun_add hd2) (1 / 2 : ℝ) n, pderiv4_add hd1 hd2 n]
        unfold ikB4 ikPi4
        have huv2 : ∀ (p q : Fin 4), (![p, q] : Fin 2 → Fin 4) 0 = p ∧ (![p, q] : Fin 2 → Fin 4) 1 = q :=
          fun _ _ => ⟨rfl, rfl⟩
        simp only [Fin.sum_univ_four]
        rw [(huv2 0 v).1, (huv2 0 v).2, (huv2 1 v).1, (huv2 1 v).2,
            (huv2 2 v).1, (huv2 2 v).2, (huv2 3 v).1, (huv2 3 v).2,
            (huv2 u 0).1, (huv2 u 0).2, (huv2 u 1).1, (huv2 u 1).2,
            (huv2 u 2).1, (huv2 u 2).2, (huv2 u 3).1, (huv2 u 3).2]
        ring
      simp_rw [hDB]
      have hω_tr := hω_transport y hy u v
      unfold covDerivSym2Along4 at hω_tr
      dsimp only [T_π]
      simp only [Matrix.cons_val_zero, cons_eval1_1]
      have hcomb :
          (∑ ρ : Fin 4, L y ρ *
            ((1 / 2 : ℝ) * covDeriv04 g 2 (ikPi4 g Z_ext) y ![ρ, u, v] +
             (1 / 2 : ℝ) *
              (pderiv4 ρ (fun z => ω_skew z u v) y -
                ∑ τ : Fin 4, (christoffel4 g y τ ρ u * ω_skew y τ v +
                  christoffel4 g y τ ρ v * ω_skew y u τ)))) =
          (1 / 2 : ℝ) * (∑ ρ : Fin 4, L y ρ * covDeriv04 g 2 (ikPi4 g Z_ext) y ![ρ, u, v]) +
          (1 / 2 : ℝ) *
            ((∑ ρ : Fin 4, L y ρ * pderiv4 ρ (fun z => ω_skew z u v) y) -
             (∑ ρ : Fin 4, L y ρ *
              ∑ τ : Fin 4, (christoffel4 g y τ ρ u * ω_skew y τ v +
                christoffel4 g y τ ρ v * ω_skew y u τ))) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hcomb, hω_tr]
    -- `T_π y ![u, v] ∈ ℳ(ikZeroJetField4)` (`2 Ḃ_{uv} - T_ω_{uv}`)
    have hT_π_mem : ∀ u v : Fin 4,
        IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew) (fun x => T_π x ![u, v]) := by
      intro u v
      have h1 := (mem_ikZeroJet_Bdot (U := U_loc) g L Z_ext ω_skew u v).smul_smooth
        (contDiffOn_const (c := (2 : ℝ)))
      have h2 : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => ∑ r : Fin 4,
            (covDerivVecSlot4 g L x r v * lieDerivMetric4 Z_ext g x u r -
             covDerivVecSlot4 g L x r u * lieDerivMetric4 Z_ext g x v r)) :=
        IsSmoothLinCombOn.sum Finset.univ fun r _ =>
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew u r).smul_smooth (hDL_cd r v)).sub
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew v r).smul_smooth (hDL_cd r u))
      refine (h1.sub h2).congr fun x hx => ?_
      have hs := hBdot_split x hx u v
      have hmul :
          (∑ r : Fin 4,
            (lieDerivMetric4 Z_ext g x u r * covDerivVecSlot4 g L x r v -
             lieDerivMetric4 Z_ext g x v r * covDerivVecSlot4 g L x r u)) =
          (∑ r : Fin 4,
            (covDerivVecSlot4 g L x r v * lieDerivMetric4 Z_ext g x u r -
             covDerivVecSlot4 g L x r u * lieDerivMetric4 Z_ext g x v r)) :=
        Finset.sum_congr rfl fun r _ => by ring
      rw [hmul] at hs; linarith
    -- `dirDeriv4 (lieDerivMetric4 Z_ext g · u r) · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hdir_π : ∀ u r : Fin 4,
        IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => dirDeriv4 (fun y => lieDerivMetric4 Z_ext g y u r) x (L x)) := by
      intro u r
      refine ((hdir_B u r).add (hdir_B r u)).congr fun x hx => ?_
      unfold dirDeriv4
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have hev : (fun y => lieDerivMetric4 Z_ext g y u r) =ᶠ[nhds x]
          (fun y => ikB4 g Z_ext ω_skew y ![u, r] + ikB4 g Z_ext ω_skew y ![r, u]) := by
        filter_upwards [hU_loc.mem_nhds hx] with y hy
        exact (ikPi4_and_omega_from_ikB4 hg_loc hω_skew hy u r).1
      have hd1 : DifferentiableAt ℝ (fun y => ikB4 g Z_ext ω_skew y ![u, r]) x :=
        (((hB_cd ![u, r]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => ikB4 g Z_ext ω_skew y ![r, u]) x :=
        (((hB_cd ![r, u]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_eq_of_eventuallyEq hev ρ, pderiv4_add hd1 hd2 ρ]; ring
    -- `dirDeriv4 T_ω · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hdir_Tω : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 T_ω x (L x)) := by
      have hDL_dir_cd : ∀ r u : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun x => dirDeriv4 (fun y => covDerivVecSlot4 g L y r u) x (L x)) U_loc :=
        fun r u => ContDiffOn.sum fun ρ _ => (hL_cd ρ).mul (contDiffOn_pderiv4_top ρ hU_loc (hDL_cd r u))
      refine (IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        ((((hdir_π a r).mul_smooth (hDL_cd r b)).add
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew a r).mul_smooth (hDL_dir_cd r b))).sub
         (((hdir_π b r).mul_smooth (hDL_cd r a)).add
          ((mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew b r).mul_smooth (hDL_dir_cd r a))))).congr
        fun x hx => ?_
      unfold dirDeriv4
      have hd_π : ∀ u r : Fin 4, DifferentiableAt ℝ (fun y => lieDerivMetric4 Z_ext g y u r) x :=
        fun u r => (((hπ_cd u r).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hd_DL : ∀ r u : Fin 4, DifferentiableAt ℝ (fun y => covDerivVecSlot4 g L y r u) x :=
        fun r u => (((hDL_cd r u).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hp_Tω : ∀ ρ : Fin 4,
          pderiv4 ρ T_ω x =
            ∑ r : Fin 4,
              ((pderiv4 ρ (fun y => lieDerivMetric4 Z_ext g y a r) x * covDerivVecSlot4 g L x r b +
                lieDerivMetric4 Z_ext g x a r * pderiv4 ρ (fun y => covDerivVecSlot4 g L y r b) x) -
               (pderiv4 ρ (fun y => lieDerivMetric4 Z_ext g y b r) x * covDerivVecSlot4 g L x r a +
                lieDerivMetric4 Z_ext g x b r * pderiv4 ρ (fun y => covDerivVecSlot4 g L y r a) x)) := by
        intro ρ; dsimp [T_ω]
        rw [pderiv4_sum Finset.univ (fun r _ =>
          ((hd_π a r).fun_mul (hd_DL r b)).fun_sub ((hd_π b r).fun_mul (hd_DL r a))) ρ]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pderiv4_sub ((hd_π a r).fun_mul (hd_DL r b)) ((hd_π b r).fun_mul (hd_DL r a)) ρ,
            pderiv4_mul (hd_π a r) (hd_DL r b) ρ, pderiv4_mul (hd_π b r) (hd_DL r a) ρ]
      simp_rw [hp_Tω]
      simp only [Fin.sum_univ_four]; ring
    -- First-order decomposition `(D_n π)_{ab} = Γ_{anb} + Γ_{bna}` on `U_loc`
    have hDπ_eq_Γ : ∀ y ∈ U_loc, ∀ n u v : Fin 4,
        covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, u, v] =
          ikGamma4 g Z_ext y ![u, n, v] + ikGamma4 g Z_ext y ![v, n, u] := by
      intro y hy n u v
      have hc : (![n, u, v] : Fin 3 → Fin 4) = Fin.cons n ![u, v] := by ext i; fin_cases i <;> rfl
      rw [hc, hΓ_expand y hy u n v, hΓ_expand y hy v n u]
      have hs1 := hDπ_sym y hy n v u
      have hs2 := hDπ_sym y hy v n u
      have hs3 := hDπ_sym y hy u v n
      linarith
    -- Vanishing `∑_{m, n} L^m L^n Γ^{(Z)}_{mnc} = 0` on `U_loc` from `hZ_jacobi` + `general_kostant`
    have hLL_Γ_zero : ∀ y ∈ U_loc, ∀ c : Fin 4,
        ∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * ikGamma4 g Z_ext y ![m, n, c] = 0 := by
      intro y hy c
      have hjac := hZ_jacobi y hy c
      have hkost_mn : ∀ m n : Fin 4,
          covDeriv2Covec4 g Z_ext y m n c =
            (∑ ρ : Fin 4, riemannLow4 g y c n m ρ * Z_ext y ρ) + ikGamma4 g Z_ext y ![m, n, c] :=
        fun m n => general_kostant_second_covDeriv4 hg_loc
          (fun μ => (hZ_cd μ).of_le (by simp)) hy m n c
      simp_rw [hkost_mn] at hjac
      have hsplit :
          (∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n *
            ((∑ ρ : Fin 4, riemannLow4 g y c n m ρ * Z_ext y ρ) + ikGamma4 g Z_ext y ![m, n, c])) =
          (∑ m : Fin 4, ∑ n : Fin 4, ∑ ρ : Fin 4,
            L y m * L y n * riemannLow4 g y c n m ρ * Z_ext y ρ) +
          (∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * ikGamma4 g Z_ext y ![m, n, c]) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun ρ _ => by ring
      rw [hsplit] at hjac; linarith
    -- Contraction `∑_n L^n Γ^{(Z)}_{mnc} = Ḃ_{mc}` on `U_loc` from `deformConnLow4_sub_covDeriv_ikB4` + `h210_P`
    have hL_Γ_eq_Bdot : ∀ y ∈ U_loc, ∀ m c : Fin 4,
        ∑ n : Fin 4, L y n * ikGamma4 g Z_ext y ![m, n, c] =
          ikBdot4 g L Z_ext ω_skew y ![m, c] := by
      intro y hy m c
      have hsub : ∀ n : Fin 4,
          ikGamma4 g Z_ext y ![m, n, c] =
            covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![m, c]) +
            (1 / 2 : ℝ) * ikP4 g Z_ext ω_skew y ![m, c, n] := by
        intro n
        have hd := deformConnLow4_sub_covDeriv_ikB4 hg_loc hZ_cd hω_cd hy m n c
        have hc3 : (![n, m, c] : Fin 3 → Fin 4) = Fin.cons n ![m, c] := by ext i; fin_cases i <;> rfl
        rw [hc3] at hd
        change ikGamma4 g Z_ext y ![m, n, c] - _ = _ at hd
        linarith
      simp_rw [hsub]
      have hP0 := h210_P y hy m c
      unfold ikBdot4
      have hcomb :
          (∑ n : Fin 4, L y n *
            (covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![m, c]) +
             (1 / 2 : ℝ) * ikP4 g Z_ext ω_skew y ![m, c, n])) =
          (∑ n : Fin 4, L y n * covDeriv04 g 2 (ikB4 g Z_ext ω_skew) y (Fin.cons n ![m, c])) +
          (1 / 2 : ℝ) * (∑ n : Fin 4, L y n * ikP4 g Z_ext ω_skew y ![m, c, n]) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hcomb, hP0]; ring
    -- Differentiating `∑_{m, n} L^m L^n Γ^{(Z)}_{mnc} = 0` in `u` gives `-2 ∑_m (D_u L)^m Ḃ_{mc}`
    have hLL_DΓ : ∀ x ∈ U_loc, ∀ u c : Fin 4,
        ∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
          covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c] =
        -2 * ∑ m : Fin 4, covDerivVecSlot4 g L x m u * ikBdot4 g L Z_ext ω_skew x ![m, c] := by
      intro x hx u c
      let S_c : Tensor04 2 := fun y idx => ikGamma4 g Z_ext y ![idx 0, idx 1, c]
      have hSc_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ 1 (fun y => S_c y γ) U_loc :=
        fun γ => (hΓZ_cd ![γ 0, γ 1, c]).of_le (by simp)
      have hd0 : pderiv4 u (fun y => ∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * S_c y ![m, n]) x = 0 := by
        have hev : (fun y => ∑ m : Fin 4, ∑ n : Fin 4, L y m * L y n * S_c y ![m, n]) =ᶠ[nhds x]
            fun _ => 0 := by
          filter_upwards [hU_loc.mem_nhds hx] with y hy
          exact hLL_Γ_zero y hy c
        rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
      rw [pderiv4_double_contract_vec_tensor2 hg_loc
        (fun μ => (hL_cd μ).of_le (by simp)) hSc_cd hx u] at hd0
      -- Relate `covDeriv04 g 2 S_c x ![u, m, n]` to `covDeriv04 g 3 (ikGamma4 ...) x ![u, m, n, c]`
      have hDSc : ∀ m n : Fin 4,
          covDeriv04 g 2 S_c x ![u, m, n] =
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c] +
              ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ] := by
        intro m n
        have hc3 : (![u, m, n] : Fin 3 → Fin 4) = Fin.cons u ![m, n] := by ext i; fin_cases i <;> rfl
        have hc4 : (![u, m, n, c] : Fin 4 → Fin 4) = Fin.cons u ![m, n, c] := by
          ext i; fin_cases i <;> rfl
        rw [hc3, hc4, covDeriv04_cons, covDeriv04_cons, Fin.sum_univ_two, Fin.sum_univ_three]
        have hu20 : ∀ τ : Fin 4, Function.update (![m, n] : Fin 2 → Fin 4) 0 τ = ![τ, n] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu21 : ∀ τ : Fin 4, Function.update (![m, n] : Fin 2 → Fin 4) 1 τ = ![m, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu30 : ∀ τ : Fin 4, Function.update (![m, n, c] : Fin 3 → Fin 4) 0 τ = ![τ, n, c] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu31 : ∀ τ : Fin 4, Function.update (![m, n, c] : Fin 3 → Fin 4) 1 τ = ![m, τ, c] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu32 : ∀ τ : Fin 4, Function.update (![m, n, c] : Fin 3 → Fin 4) 2 τ = ![m, n, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval1_1, cons_eval2_1, cons_eval2_2]
        simp_rw [hu20, hu21, hu30, hu31, hu32]
        dsimp [S_c]
        simp only [Fin.sum_univ_four]; ring
      simp_rw [hDSc] at hd0
      have hkill_c :
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ]) = 0 := by
        trans (∑ τ : Fin 4, christoffel4 g x τ u c *
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n * ikGamma4 g Z_ext x ![m, n, τ]))
        · simp only [Fin.sum_univ_four]; ring
        · simp_rw [hLL_Γ_zero x hx, mul_zero, Finset.sum_const_zero]
      have hΓ_sym12 : ∀ m n : Fin 4, S_c x ![m, n] = ikGamma4 g Z_ext x ![m, n, c] ∧
          ikGamma4 g Z_ext x ![n, m, c] = ikGamma4 g Z_ext x ![m, n, c] := by
        intro m n
        refine ⟨rfl, ?_⟩
        rw [hΓ_expand x hx n m c, hΓ_expand x hx m n c, hDπ_sym x hx c n m]; ring
      have hL_Bdot : ∀ m : Fin 4,
          (∑ n : Fin 4, L x n * S_c x ![m, n]) = ikBdot4 g L Z_ext ω_skew x ![m, c] ∧
          (∑ n : Fin 4, L x n * S_c x ![n, m]) = ikBdot4 g L Z_ext ω_skew x ![m, c] := by
        intro m
        refine ⟨hL_Γ_eq_Bdot x hx m c, ?_⟩
        rw [← hL_Γ_eq_Bdot x hx m c]
        exact Finset.sum_congr rfl fun n _ => by
          dsimp [S_c]
          rw [(hΓ_sym12 m n).2]
      have hcomb_hd0 :
          (∑ m : Fin 4, ∑ n : Fin 4,
            (covDerivVecSlot4 g L x m u * L x n * S_c x ![m, n] +
             L x m * covDerivVecSlot4 g L x n u * S_c x ![m, n] +
             L x m * L x n *
              (covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c] +
                ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ]))) =
          (∑ m : Fin 4, covDerivVecSlot4 g L x m u * (∑ n : Fin 4, L x n * S_c x ![m, n])) +
          (∑ n : Fin 4, covDerivVecSlot4 g L x n u * (∑ m : Fin 4, L x m * S_c x ![m, n])) +
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![u, m, n, c]) +
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            ∑ τ : Fin 4, christoffel4 g x τ u c * ikGamma4 g Z_ext x ![m, n, τ]) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hcomb_hd0, hkill_c, add_zero] at hd0
      have hs1 : (∑ m : Fin 4, covDerivVecSlot4 g L x m u * (∑ n : Fin 4, L x n * S_c x ![m, n])) =
          ∑ m : Fin 4, covDerivVecSlot4 g L x m u * ikBdot4 g L Z_ext ω_skew x ![m, c] :=
        Finset.sum_congr rfl fun m _ => by rw [(hL_Bdot m).1]
      have hs2 : (∑ n : Fin 4, covDerivVecSlot4 g L x n u * (∑ m : Fin 4, L x m * S_c x ![m, n])) =
          ∑ n : Fin 4, covDerivVecSlot4 g L x n u * ikBdot4 g L Z_ext ω_skew x ![n, c] :=
        Finset.sum_congr rfl fun n _ => by rw [(hL_Bdot n).2]
      rw [hs1, hs2] at hd0
      linarith
    -- Now assemble `dirDeriv4 (T_π · ![a, b]) · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hdir_Tπ : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => dirDeriv4 (fun y => T_π y ![a, b]) x (L x)) := by
      have hchr_Tπ : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => ∑ m : Fin 4, ∑ τ : Fin 4,
            ((L x m * christoffel4 g x τ m a) * T_π x ![τ, b] +
             (L x m * christoffel4 g x τ m b) * T_π x ![a, τ])) :=
        IsSmoothLinCombOn.sum Finset.univ fun m _ =>
          IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            ((hT_π_mem τ b).smul_smooth ((hL_cd m).mul (hΓ_cd τ m a))).add
            ((hT_π_mem a τ).smul_smooth ((hL_cd m).mul (hΓ_cd τ m b)))
      have hBdot_terms : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x =>
            (-2 * ∑ m : Fin 4, covDerivVecSlot4 g L x m a * ikBdot4 g L Z_ext ω_skew x ![m, b]) +
            (-2 * ∑ m : Fin 4, covDerivVecSlot4 g L x m b * ikBdot4 g L Z_ext ω_skew x ![m, a])) :=
        ((IsSmoothLinCombOn.sum Finset.univ fun m _ =>
            (mem_ikZeroJet_Bdot g L Z_ext ω_skew m b).smul_smooth (hDL_cd m a)).smul_smooth
          contDiffOn_const).add
        ((IsSmoothLinCombOn.sum Finset.univ fun m _ =>
            (mem_ikZeroJet_Bdot g L Z_ext ω_skew m a).smul_smooth (hDL_cd m b)).smul_smooth
          contDiffOn_const)
      have hpal_terms : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
          (fun x => ∑ m : Fin 4, ∑ n : Fin 4, (L x m * L x n) *
            ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
              lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
             (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
              ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a))) :=
        IsSmoothLinCombOn.sum Finset.univ fun m _ =>
          IsSmoothLinCombOn.sum Finset.univ fun n _ =>
            ((((mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![m, a, b, n]).add
               (mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![m, b, a, n])).sub
              ((IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
                  (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ b).smul_smooth (hR4_cd τ n m a)).add
               (IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
                  (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ a).smul_smooth (hR4_cd τ n m b))))).smul_smooth
              ((hL_cd m).mul (hL_cd n))
      refine ((hBdot_terms.add hpal_terms).add hchr_Tπ).congr fun x hx => ?_
      -- Step A: `dirDeriv4 T_π = ∑_{m,n} L^m L^n (D_m D_n π)_{ab} + hchr_Tπ` via `hL_geod`
      have hgeod_slot : ∀ n : Fin 4, ∑ m : Fin 4, L x m * covDerivVecSlot4 g L x n m = 0 := by
        intro n
        have hg0 := congr_fun (hL_geod x hx) n
        simp only [Pi.zero_apply] at hg0
        unfold covDerivVec4 covDerivAlongVec4 at hg0
        unfold covDerivVecSlot4
        rw [← hg0]; simp only [Fin.sum_univ_four]; ring
      have hdir_eq_DDπ :
          dirDeriv4 (fun y => T_π y ![a, b]) x (L x) =
            (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
              covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b]) +
            (∑ m : Fin 4, ∑ τ : Fin 4,
              ((L x m * christoffel4 g x τ m a) * T_π x ![τ, b] +
               (L x m * christoffel4 g x τ m b) * T_π x ![a, τ])) := by
        unfold dirDeriv4
        have hdL : ∀ n : Fin 4, DifferentiableAt ℝ (fun y => L y n) x := fun n =>
          (((hL_cd n).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hdDπ : ∀ n : Fin 4, DifferentiableAt ℝ
            (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) x := fun n =>
          (((hDπ_cd ![n, a, b]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt
            one_ne_zero
        have hp_Tπ : ∀ m : Fin 4,
            pderiv4 m (fun y => T_π y ![a, b]) x =
              ∑ n : Fin 4,
                (pderiv4 m (fun y => L y n) x * covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, a, b] +
                 L x n * pderiv4 m (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) x) := by
          intro m; dsimp [T_π]
          rw [pderiv4_sum Finset.univ (fun n _ => (hdL n).fun_mul (hdDπ n)) m]
          exact Finset.sum_congr rfl fun n _ => pderiv4_mul (hdL n) (hdDπ n) m
        have hexp_DDπ : ∀ m n : Fin 4,
            covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b] =
              pderiv4 m (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) x -
                ∑ τ : Fin 4,
                  (christoffel4 g x τ m n * covDeriv04 g 2 (ikPi4 g Z_ext) x ![τ, a, b] +
                   christoffel4 g x τ m a * covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, τ, b] +
                   christoffel4 g x τ m b * covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, a, τ]) := by
          intro m n
          have hc4 : (![m, n, a, b] : Fin 4 → Fin 4) = Fin.cons m ![n, a, b] := by
            ext i; fin_cases i <;> rfl
          rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
          have h0 : ∀ τ : Fin 4, Function.update (![n, a, b] : Fin 3 → Fin 4) 0 τ = ![τ, a, b] := by
            intro τ; ext i; fin_cases i <;> simp
          have h1 : ∀ τ : Fin 4, Function.update (![n, a, b] : Fin 3 → Fin 4) 1 τ = ![n, τ, b] := by
            intro τ; ext i; fin_cases i <;> simp
          have h2 : ∀ τ : Fin 4, Function.update (![n, a, b] : Fin 3 → Fin 4) 2 τ = ![n, a, τ] := by
            intro τ; ext i; fin_cases i <;> simp
          simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
          simp_rw [h0, h1, h2, ← Finset.sum_add_distrib]
        simp_rw [hp_Tπ, hexp_DDπ]
        have hg_mul : ∀ n : Fin 4,
            (∑ m : Fin 4, L x m * covDerivVecSlot4 g L x n m) *
              covDeriv04 g 2 (ikPi4 g Z_ext) x ![n, a, b] = 0 :=
          fun n => by rw [hgeod_slot n, zero_mul]
        have hm0 := hg_mul 0
        have hm1 := hg_mul 1
        have hm2 := hg_mul 2
        have hm3 := hg_mul 3
        unfold covDerivVecSlot4 at hm0 hm1 hm2 hm3
        dsimp [T_π]
        simp only [Fin.sum_univ_four] at hm0 hm1 hm2 hm3 ⊢
        linear_combination hm0 + hm1 + hm2 + hm3
      -- Step B: Expand `(D_m D_n π)_{ab}` via `hDπ_eq_Γ` + `covDeriv_ikGamma4_comm`
      have hDDπ_pal : ∀ m n : Fin 4,
          covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b] =
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![a, m, n, b] +
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![b, m, n, a] +
            ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
              lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
             (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
              ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a)) := by
        intro m n
        have hc4 : (![m, n, a, b] : Fin 4 → Fin 4) = Fin.cons m ![n, a, b] := by
          ext i; fin_cases i <;> rfl
        have hc_a : (![m, a, n, b] : Fin 4 → Fin 4) = Fin.cons m ![a, n, b] := by
          ext i; fin_cases i <;> rfl
        have hc_b : (![m, b, n, a] : Fin 4 → Fin 4) = Fin.cons m ![b, n, a] := by
          ext i; fin_cases i <;> rfl
        have hD_add :
            covDeriv04 g 3 (covDeriv04 g 2 (ikPi4 g Z_ext)) x ![m, n, a, b] =
              covDeriv04 g 3 (ikGamma4 g Z_ext) x ![m, a, n, b] +
              covDeriv04 g 3 (ikGamma4 g Z_ext) x ![m, b, n, a] := by
          rw [hc4, hc_a, hc_b, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons,
              Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
          have hev : (fun y => covDeriv04 g 2 (ikPi4 g Z_ext) y ![n, a, b]) =ᶠ[nhds x]
              (fun y => ikGamma4 g Z_ext y ![a, n, b] + ikGamma4 g Z_ext y ![b, n, a]) := by
            filter_upwards [hU_loc.mem_nhds hx] with y hy
            exact hDπ_eq_Γ y hy n a b
          have hd1 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![a, n, b]) x :=
            (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
          have hd2 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![b, n, a]) x :=
            (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
          rw [pderiv4_eq_of_eventuallyEq hev m, pderiv4_add hd1 hd2 m]
          have hu0 : ∀ (p q r τ : Fin 4), Function.update (![p, q, r] : Fin 3 → Fin 4) 0 τ = ![τ, q, r] := by
            intro p q r τ; ext i; fin_cases i <;> simp
          have hu1 : ∀ (p q r τ : Fin 4), Function.update (![p, q, r] : Fin 3 → Fin 4) 1 τ = ![p, τ, r] := by
            intro p q r τ; ext i; fin_cases i <;> simp
          have hu2 : ∀ (p q r τ : Fin 4), Function.update (![p, q, r] : Fin 3 → Fin 4) 2 τ = ![p, q, τ] := by
            intro p q r τ; ext i; fin_cases i <;> simp
          simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
          simp_rw [hu0, hu1, hu2, hDπ_eq_Γ x hx]
          simp only [Fin.sum_univ_four]; ring
        have hp1 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx m a n b
        have hp2 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx m b n a
        linarith
      rw [hdir_eq_DDπ]
      simp_rw [hDDπ_pal]
      have ha_ll := hLL_DΓ x hx a b
      have hb_ll := hLL_DΓ x hx b a
      have hsplit_ll :
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            (covDeriv04 g 3 (ikGamma4 g Z_ext) x ![a, m, n, b] +
             covDeriv04 g 3 (ikGamma4 g Z_ext) x ![b, m, n, a] +
             ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
               lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
              (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
               ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a)))) =
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![a, m, n, b]) +
          (∑ m : Fin 4, ∑ n : Fin 4, L x m * L x n *
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![b, m, n, a]) +
          (∑ m : Fin 4, ∑ n : Fin 4, (L x m * L x n) *
            ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, a, b, n] +
              lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![m, b, a, n]) -
             (∑ τ : Fin 4, riemann4 g x τ n m a * lieDerivMetric4 Z_ext g x τ b +
              ∑ τ : Fin 4, riemann4 g x τ n m b * lieDerivMetric4 Z_ext g x τ a))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [hsplit_ll, ha_ll, hb_ll]
    -- Combine `dirDeriv4 Ḃ_{ab} = ½ dirDeriv4 T_π + ½ dirDeriv4 T_ω`
    refine (((hdir_Tπ.smul_smooth (contDiffOn_const (c := (1 / 2 : ℝ)))).add
      (hdir_Tω.smul_smooth (contDiffOn_const (c := (1 / 2 : ℝ)))))).congr fun x hx => ?_
    dsimp only [ikBaseTransField4]
    unfold dirDeriv4
    have hd1 : DifferentiableAt ℝ (fun y => T_π y ![a, b]) x :=
      (((hT_π_cd ![a, b]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ T_ω x :=
      ((hT_ω_cd.contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hev : (fun y => ikBdot4 g L Z_ext ω_skew y ![a, b]) =ᶠ[nhds x]
        (fun y => (1 / 2 : ℝ) * T_π y ![a, b] + (1 / 2 : ℝ) * T_ω y) := by
      filter_upwards [hU_loc.mem_nhds hx] with y hy
      exact hBdot_split y hy a b
    have hp : ∀ ρ : Fin 4,
        pderiv4 ρ (fun y => ikBdot4 g L Z_ext ω_skew y ![a, b]) x =
          (1 / 2 : ℝ) * pderiv4 ρ (fun y => T_π y ![a, b]) x +
          (1 / 2 : ℝ) * pderiv4 ρ T_ω x := by
      intro ρ
      rw [pderiv4_eq_of_eventuallyEq hev ρ,
          pderiv4_add (hd1.const_mul (1 / 2 : ℝ)) (hd2.const_mul (1 / 2 : ℝ)) ρ,
          pderiv4_const_mul hd1 (1 / 2 : ℝ) ρ, pderiv4_const_mul hd2 (1 / 2 : ℝ) ρ]
    simp_rw [hp]; simp only [Fin.sum_univ_four]; ring
  · -- Case 3 (`(2.13)`): `P_{abm}`
    let ω_T : Tensor04 2 := fun y idx => ω_skew y (idx 0) (idx 1)
    have hω_T_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω_T y γ) U_loc :=
      fun γ => hω_cd (γ 0) (γ 1)
    have hDω_cd : ∀ γ : Fin 3 → Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 2 ω_T y γ) U_loc :=
      contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc hω_T_cd
    -- Identity `P_{uvk} = Γ^{(Z)}_{kuv} - Γ^{(Z)}_{kvu} - (D_k ω_T)_{uv}` on `U_loc`
    have hP_eq_Γ : ∀ y ∈ U_loc, ∀ u v k : Fin 4,
        ikP4 g Z_ext ω_skew y ![u, v, k] =
          ikGamma4 g Z_ext y ![k, u, v] - ikGamma4 g Z_ext y ![k, v, u] -
          covDeriv04 g 2 ω_T y ![k, u, v] := by
      intro y hy u v k
      rw [hΓ_expand y hy k u v, hΓ_expand y hy k v u]
      have hs1 := hDπ_sym y hy k v u
      have hs2 := hDπ_sym y hy u k v
      have hs3 := hDπ_sym y hy v k u
      have hc : (![k, u, v] : Fin 3 → Fin 4) = Fin.cons k ![u, v] := by ext i; fin_cases i <;> rfl
      unfold ikP4
      simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
      rw [hc]; dsimp [ω_T]; linarith
    -- Differentiating `∑_r L^r P_{abr} = 0` in `m` gives `∑_r L^r (D_m P)_{abr} = - ∑_r (D_m L)^r P_{abr}`
    have hL_DmP : ∀ x ∈ U_loc,
        ∑ r : Fin 4, L x r * covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] =
          -∑ r : Fin 4, covDerivVecSlot4 g L x r m * ikP4 g Z_ext ω_skew x ![a, b, r] := by
      intro x hx
      have hd0 : pderiv4 m (fun y => ∑ r : Fin 4, L y r * ikP4 g Z_ext ω_skew y ![a, b, r]) x = 0 := by
        have hev : (fun y => ∑ r : Fin 4, L y r * ikP4 g Z_ext ω_skew y ![a, b, r]) =ᶠ[nhds x]
            fun _ => 0 := by
          filter_upwards [hU_loc.mem_nhds hx] with y hy
          exact h210_P y hy a b
        rw [pderiv4_eq_of_eventuallyEq hev m, pderiv4_const]
      have hdL : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => L y r) x := fun r =>
        (((hL_cd r).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      have hdP : ∀ r : Fin 4, DifferentiableAt ℝ (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x := fun r =>
        (((hP_cd ![a, b, r]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_sum Finset.univ (fun r _ => (hdL r).fun_mul (hdP r)) m] at hd0
      have hexp_p : (∑ r : Fin 4, pderiv4 m (fun y => L y r * ikP4 g Z_ext ω_skew y ![a, b, r]) x) =
          ∑ r : Fin 4, (pderiv4 m (fun y => L y r) x * ikP4 g Z_ext ω_skew x ![a, b, r] +
            L x r * pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x) :=
        Finset.sum_congr rfl fun r _ => pderiv4_mul (hdL r) (hdP r) m
      rw [hexp_p] at hd0
      have hexp_DP : ∀ r : Fin 4,
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] =
            pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x -
              ∑ τ : Fin 4,
                (christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r] +
                 christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r] +
                 christoffel4 g x τ m r * ikP4 g Z_ext ω_skew x ![a, b, τ]) := by
        intro r
        have hc4 : (![m, a, b, r] : Fin 4 → Fin 4) = Fin.cons m ![a, b, r] := by
          ext i; fin_cases i <;> rfl
        rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
        have h0 : ∀ τ : Fin 4, Function.update (![a, b, r] : Fin 3 → Fin 4) 0 τ = ![τ, b, r] := by
          intro τ; ext i; fin_cases i <;> simp
        have h1 : ∀ τ : Fin 4, Function.update (![a, b, r] : Fin 3 → Fin 4) 1 τ = ![a, τ, r] := by
          intro τ; ext i; fin_cases i <;> simp
        have h2 : ∀ τ : Fin 4, Function.update (![a, b, r] : Fin 3 → Fin 4) 2 τ = ![a, b, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
        simp_rw [h0, h1, h2, ← Finset.sum_add_distrib]
      simp_rw [hexp_DP]
      have hkill_a :
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r]) = 0 := by
        trans (∑ τ : Fin 4, christoffel4 g x τ m a *
          (∑ r : Fin 4, L x r * ikP4 g Z_ext ω_skew x ![τ, b, r]))
        · simp only [Fin.sum_univ_four]; ring
        · simp_rw [h210_P x hx _ b, mul_zero, Finset.sum_const_zero]
      have hkill_b :
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r]) = 0 := by
        trans (∑ τ : Fin 4, christoffel4 g x τ m b *
          (∑ r : Fin 4, L x r * ikP4 g Z_ext ω_skew x ![a, τ, r]))
        · simp only [Fin.sum_univ_four]; ring
        · simp_rw [h210_P x hx a _, mul_zero, Finset.sum_const_zero]
      have hsplit_p :
          (∑ r : Fin 4, L x r *
            (pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x -
              ∑ τ : Fin 4,
                (christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r] +
                 christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r] +
                 christoffel4 g x τ m r * ikP4 g Z_ext ω_skew x ![a, b, τ]))) =
          (∑ r : Fin 4, L x r * pderiv4 m (fun y => ikP4 g Z_ext ω_skew y ![a, b, r]) x) -
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m a * ikP4 g Z_ext ω_skew x ![τ, b, r]) -
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m b * ikP4 g Z_ext ω_skew x ![a, τ, r]) -
          (∑ r : Fin 4, L x r * ∑ τ : Fin 4, christoffel4 g x τ m r * ikP4 g Z_ext ω_skew x ![a, b, τ]) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsplit_p, hkill_a, hkill_b, sub_zero, sub_zero]
      unfold covDerivVecSlot4
      simp only [Fin.sum_univ_four] at hd0 ⊢
      linarith
    -- Assemble all terms of `dirDeriv4 (P_{abm}) · (L ·) ∈ ℳ(ikZeroJetField4)`
    have hterm_P : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => -∑ r : Fin 4, covDerivVecSlot4 g L x r m * ikP4 g Z_ext ω_skew x ![a, b, r]) :=
      (IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        (mem_ikZeroJet_P g L Z_ext ω_skew a b r).smul_smooth (hDL_cd r m)).neg
    have hterm_ωcomm : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => -∑ r : Fin 4, ∑ τ : Fin 4,
          ((L x r * riemann4 g x τ a m r) * ω_skew x τ b +
           (L x r * riemann4 g x τ b m r) * ω_skew x a τ)) :=
      (IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          ((mem_ikZeroJet_omega hg_loc L Z_ext hω_skew τ b).smul_smooth
            ((hL_cd r).mul (hR4_cd τ a m r))).add
          ((mem_ikZeroJet_omega hg_loc L Z_ext hω_skew a τ).smul_smooth
            ((hL_cd r).mul (hR4_cd τ b m r)))).neg
    have hterm_palP : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => ∑ r : Fin 4, L x r *
          ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
            lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
           (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
            ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a))) :=
      IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        (((mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![r, m, b, a]).sub
          (mem_ikZeroJet_lieDerivR hg_loc L Z_ext ω_skew ![r, m, a, b])).sub
         ((IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ b).smul_smooth (hR4_cd τ a r m)).sub
          (IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
            (mem_ikZeroJet_Pi hg_loc L Z_ext hω_skew τ a).smul_smooth (hR4_cd τ b r m)))).smul_smooth
          (hL_cd r)
    have hchr_P : IsSmoothLinCombOn U_loc (ikZeroJetField4 g L Z_ext ω_skew)
        (fun x => ∑ r : Fin 4, ∑ τ : Fin 4,
          ((L x r * christoffel4 g x τ r a) * ikP4 g Z_ext ω_skew x ![τ, b, m] +
           (L x r * christoffel4 g x τ r b) * ikP4 g Z_ext ω_skew x ![a, τ, m] +
           (L x r * christoffel4 g x τ r m) * ikP4 g Z_ext ω_skew x ![a, b, τ])) :=
      IsSmoothLinCombOn.sum Finset.univ fun r _ =>
        IsSmoothLinCombOn.sum Finset.univ fun τ _ =>
          (((mem_ikZeroJet_P g L Z_ext ω_skew τ b m).smul_smooth ((hL_cd r).mul (hΓ_cd τ r a))).add
           ((mem_ikZeroJet_P g L Z_ext ω_skew a τ m).smul_smooth ((hL_cd r).mul (hΓ_cd τ r b)))).add
          ((mem_ikZeroJet_P g L Z_ext ω_skew a b τ).smul_smooth ((hL_cd r).mul (hΓ_cd τ r m)))
    refine (((hterm_P.add hterm_ωcomm).add hterm_palP).add hchr_P).congr fun x hx => ?_
    dsimp only [ikBaseTransField4]
    have hdir_eq_DP :
        dirDeriv4 (fun y => ikP4 g Z_ext ω_skew y ![a, b, m]) x (L x) =
          (∑ r : Fin 4, L x r * covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![r, a, b, m]) +
          (∑ r : Fin 4, ∑ τ : Fin 4,
            ((L x r * christoffel4 g x τ r a) * ikP4 g Z_ext ω_skew x ![τ, b, m] +
             (L x r * christoffel4 g x τ r b) * ikP4 g Z_ext ω_skew x ![a, τ, m] +
             (L x r * christoffel4 g x τ r m) * ikP4 g Z_ext ω_skew x ![a, b, τ])) := by
      unfold dirDeriv4
      have hexp : ∀ r : Fin 4,
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![r, a, b, m] =
            pderiv4 r (fun y => ikP4 g Z_ext ω_skew y ![a, b, m]) x -
              ∑ τ : Fin 4,
                (christoffel4 g x τ r a * ikP4 g Z_ext ω_skew x ![τ, b, m] +
                 christoffel4 g x τ r b * ikP4 g Z_ext ω_skew x ![a, τ, m] +
                 christoffel4 g x τ r m * ikP4 g Z_ext ω_skew x ![a, b, τ]) := by
        intro r
        have hc4 : (![r, a, b, m] : Fin 4 → Fin 4) = Fin.cons r ![a, b, m] := by
          ext i; fin_cases i <;> rfl
        rw [hc4, covDeriv04_cons, Fin.sum_univ_three]
        have h0 : ∀ τ : Fin 4, Function.update (![a, b, m] : Fin 3 → Fin 4) 0 τ = ![τ, b, m] := by
          intro τ; ext i; fin_cases i <;> simp
        have h1 : ∀ τ : Fin 4, Function.update (![a, b, m] : Fin 3 → Fin 4) 1 τ = ![a, τ, m] := by
          intro τ; ext i; fin_cases i <;> simp
        have h2 : ∀ τ : Fin 4, Function.update (![a, b, m] : Fin 3 → Fin 4) 2 τ = ![a, b, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
        simp_rw [h0, h1, h2, ← Finset.sum_add_distrib]
      simp_rw [hexp]; simp only [Fin.sum_univ_four]; ring
    have hDP_pal : ∀ r : Fin 4,
        covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![r, a, b, m] =
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] -
          (∑ τ : Fin 4, (riemann4 g x τ a m r * ω_skew x τ b + riemann4 g x τ b m r * ω_skew x a τ)) +
          ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
            lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
           (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
            ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a)) := by
      intro r
      have hD_decomp : ∀ w k : Fin 4,
          covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![w, a, b, k] =
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![w, k, a, b] -
            covDeriv04 g 3 (ikGamma4 g Z_ext) x ![w, k, b, a] -
            covDeriv04 g 3 (covDeriv04 g 2 ω_T) x ![w, k, a, b] := by
        intro w k
        have hc0 : (![w, a, b, k] : Fin 4 → Fin 4) = Fin.cons w ![a, b, k] := by
          ext i; fin_cases i <;> rfl
        have hc1 : (![w, k, a, b] : Fin 4 → Fin 4) = Fin.cons w ![k, a, b] := by
          ext i; fin_cases i <;> rfl
        have hc2 : (![w, k, b, a] : Fin 4 → Fin 4) = Fin.cons w ![k, b, a] := by
          ext i; fin_cases i <;> rfl
        rw [hc0, hc1, hc2, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons, covDeriv04_cons,
            Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        have hev : (fun y => ikP4 g Z_ext ω_skew y ![a, b, k]) =ᶠ[nhds x]
            (fun y => ikGamma4 g Z_ext y ![k, a, b] - ikGamma4 g Z_ext y ![k, b, a] -
              covDeriv04 g 2 ω_T y ![k, a, b]) := by
          filter_upwards [hU_loc.mem_nhds hx] with y hy
          exact hP_eq_Γ y hy a b k
        have hd1 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![k, a, b]) x :=
          (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hd2 : DifferentiableAt ℝ (fun y => ikGamma4 g Z_ext y ![k, b, a]) x :=
          (((hΓZ_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have hd3 : DifferentiableAt ℝ (fun y => covDeriv04 g 2 ω_T y ![k, a, b]) x :=
          (((hDω_cd _).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        rw [pderiv4_eq_of_eventuallyEq hev w, pderiv4_sub (hd1.fun_sub hd2) hd3 w, pderiv4_sub hd1 hd2 w]
        have hu0 : ∀ (p q s τ : Fin 4), Function.update (![p, q, s] : Fin 3 → Fin 4) 0 τ = ![τ, q, s] := by
          intro p q s τ; ext i; fin_cases i <;> simp
        have hu1 : ∀ (p q s τ : Fin 4), Function.update (![p, q, s] : Fin 3 → Fin 4) 1 τ = ![p, τ, s] := by
          intro p q s τ; ext i; fin_cases i <;> simp
        have hu2 : ∀ (p q s τ : Fin 4), Function.update (![p, q, s] : Fin 3 → Fin 4) 2 τ = ![p, q, τ] := by
          intro p q s τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval2_1, cons_eval2_2]
        simp_rw [hu0, hu1, hu2, hP_eq_Γ x hx]
        simp only [Fin.sum_univ_four]; ring
      have hω_comm :
          covDeriv04 g 3 (covDeriv04 g 2 ω_T) x ![m, r, a, b] -
            covDeriv04 g 3 (covDeriv04 g 2 ω_T) x ![r, m, a, b] =
          -∑ τ : Fin 4, (riemann4 g x τ a m r * ω_skew x τ b + riemann4 g x τ b m r * ω_skew x a τ) := by
        have hr := covDeriv04_comm hg_loc (fun γ => (hω_T_cd γ).of_le (by simp)) hx m r ![a, b]
        have hc1 : Fin.cons m (Fin.cons r ![a, b]) = ![m, r, a, b] := by ext i; fin_cases i <;> rfl
        have hc2 : Fin.cons r (Fin.cons m ![a, b]) = ![r, m, a, b] := by ext i; fin_cases i <;> rfl
        rw [hc1, hc2, Fin.sum_univ_two] at hr
        have hu0 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 0 τ = ![τ, b] := by
          intro τ; ext i; fin_cases i <;> simp
        have hu1 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 1 τ = ![a, τ] := by
          intro τ; ext i; fin_cases i <;> simp
        simp only [Matrix.cons_val_zero, cons_eval1_1] at hr
        simp_rw [hu0, hu1, ← Finset.sum_add_distrib] at hr
        exact hr
      have hd_rm := hD_decomp r m
      have hd_mr := hD_decomp m r
      have hp1 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx r m a b
      have hp2 := covDeriv_ikGamma4_comm hg_loc hZ_cd hx r m b a
      linarith
    rw [hdir_eq_DP]
    simp_rw [hDP_pal]
    have hm_sum := hL_DmP x hx
    have hsplit_r :
        (∑ r : Fin 4, L x r *
          (covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r] -
           (∑ τ : Fin 4, (riemann4 g x τ a m r * ω_skew x τ b + riemann4 g x τ b m r * ω_skew x a τ)) +
           ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
             lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
            (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
             ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a)))) =
        (∑ r : Fin 4, L x r * covDeriv04 g 3 (ikP4 g Z_ext ω_skew) x ![m, a, b, r]) +
        (-∑ r : Fin 4, ∑ τ : Fin 4,
          ((L x r * riemann4 g x τ a m r) * ω_skew x τ b +
           (L x r * riemann4 g x τ b m r) * ω_skew x a τ)) +
        (∑ r : Fin 4, L x r *
          ((lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, b, a] -
            lieDeriv04 Z_ext 4 (riemannTensor04 g) x ![r, m, a, b]) -
           (∑ τ : Fin 4, riemann4 g x τ a r m * lieDerivMetric4 Z_ext g x τ b -
            ∑ τ : Fin 4, riemann4 g x τ b r m * lieDerivMetric4 Z_ext g x τ a))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit_r, hm_sum]

private lemma contDiffOn_covHessEntry4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {φ : Vec4 → ℝ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) (α β : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covHessEntry4 g φ x α β) U := by
  unfold covHessEntry4
  have hdet : ∀ x ∈ U, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  exact (contDiffOn_pderiv4_top α hg.open_domain
    (contDiffOn_pderiv4_top β hg.open_domain hφ)).sub
    (ContDiffOn.sum fun σ _ =>
      (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet σ α β).mul
        (contDiffOn_pderiv4_top σ hg.open_domain hφ))

lemma contDiffOn_waveOp4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {φ : Vec4 → ℝ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (waveOp4 g φ) U := by
  have heq : waveOp4 g φ =
      fun x => ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ α β * covHessEntry4 g φ x α β := by
    ext x; rfl
  rw [heq]
  exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    (contDiffOn_inv_metric_entry4 hg α β).mul (contDiffOn_covHessEntry4 hg hφ α β)

lemma exists_uniform_lipschitz_family_on_closedCube4
    {ι : Type*} [Fintype ι] {U : Set Vec4} (hU : IsOpen U)
    {p₀ : Vec4} {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hK : closedCube4 p₀ R₀ ⊆ U)
    (F : ι → Vec4 → ℝ) (hF : ∀ i : ι, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ i : ι, ∀ x ∈ closedCube4 p₀ R₀, |F i x| ≤ B) ∧
      (∀ i : ι, ∀ x ∈ closedCube4 p₀ R₀, |F i x - F i p₀| ≤ B * ‖x - p₀‖) := by
  have heach : ∀ i : ι, ∃ M : ℝ, 1 ≤ M ∧
      (∀ x ∈ closedCube4 p₀ R₀, |F i x| ≤ M) ∧
      (∀ x ∈ closedCube4 p₀ R₀, |F i x - F i p₀| ≤ M * ‖x - p₀‖) :=
    fun i => lipschitz_sub_center_on_closedCube4 hU hR₀ hK (hF i)
  choose M hM1 hMb hMlip using heach
  refine ⟨1 + ∑ i : ι, M i, ?_, ?_, ?_⟩
  · have : 0 ≤ ∑ i : ι, M i := Finset.sum_nonneg fun i _ => le_trans zero_le_one (hM1 i)
    linarith
  · intro i x hx
    have hi : M i ≤ ∑ j : ι, M j :=
      Finset.single_le_sum (fun j _ => le_trans zero_le_one (hM1 j)) (Finset.mem_univ i)
    linarith [hMb i x hx]
  · intro i x hx
    have hi : M i ≤ 1 + ∑ j : ι, M j := by
      have := Finset.single_le_sum (fun j _ => le_trans zero_le_one (hM1 j)) (Finset.mem_univ i)
      linarith
    exact (hMlip i x hx).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

lemma dirDeriv4_mul4 {η H : Vec4 → ℝ} {x : Vec4}
    (hη : DifferentiableAt ℝ η x) (hH : DifferentiableAt ℝ H x) (V : Vec4) :
    dirDeriv4 (fun y => η y * H y) x V = η x * dirDeriv4 H x V + dirDeriv4 η x V * H x := by
  unfold dirDeriv4
  simp_rw [pderiv4_mul hη hH]
  simp only [Fin.sum_univ_four]; ring

lemma waveOp4_mul4 {g : Sym2Field4} {U : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g U) {η G : Vec4 → ℝ} {x : Vec4}
    (hx : x ∈ U) (hη : ContDiffAt ℝ 2 η x) (hG : ContDiffAt ℝ 2 G x) :
    waveOp4 g (fun y => η y * G y) x =
      η x * waveOp4 g G x + (2 * gradPair4 g η G x + waveOp4 g η x * G x) := by
  have hev1 : ∀ ν : Fin 4,
      pderiv4 ν (fun y => η y * G y) =ᶠ[𝓝 x]
        fun y => pderiv4 ν η y * G y + η y * pderiv4 ν G y := by
    intro ν
    filter_upwards [hη.eventually (by simp), hG.eventually (by simp)] with y hyη hyG
    exact pderiv4_mul ((hyη.of_le one_le_two).differentiableAt one_ne_zero)
      ((hyG.of_le one_le_two).differentiableAt one_ne_zero) ν
  have hp1 : ∀ ν : Fin 4,
      pderiv4 ν (fun y => η y * G y) x = pderiv4 ν η x * G x + η x * pderiv4 ν G x :=
    fun ν => (hev1 ν).self_of_nhds
  have hp2 : ∀ μ ν : Fin 4,
      pderiv4 μ (pderiv4 ν (fun y => η y * G y)) x =
        pderiv4 μ (pderiv4 ν η) x * G x + pderiv4 ν η x * pderiv4 μ G x +
        pderiv4 μ η x * pderiv4 ν G x + η x * pderiv4 μ (pderiv4 ν G) x := by
    intro μ ν
    rw [pderiv4_eq_of_eventuallyEq (hev1 ν) μ]
    have hdη : DifferentiableAt ℝ η x := (hη.of_le one_le_two).differentiableAt one_ne_zero
    have hdG : DifferentiableAt ℝ G x := (hG.of_le one_le_two).differentiableAt one_ne_zero
    have hdpη : DifferentiableAt ℝ (pderiv4 ν η) x :=
      (contDiffAt_pderiv4 (n := 1) ν hη (by norm_num)).differentiableAt one_ne_zero
    have hdpG : DifferentiableAt ℝ (pderiv4 ν G) x :=
      (contDiffAt_pderiv4 (n := 1) ν hG (by norm_num)).differentiableAt one_ne_zero
    rw [pderiv4_add (hdpη.fun_mul hdG) (hdη.fun_mul hdpG) μ,
        pderiv4_mul hdpη hdG μ, pderiv4_mul hdη hdpG μ]
    ring
  have his : ∀ p q : Fin 4, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q => by
    have := congr_fun (congr_fun (isSymm_inv_of_isSymm4 (hg.lorentzian x hx).symm) q) p
    simpa [Matrix.transpose_apply] using this
  have hpair_swap :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * (pderiv4 ν η x * pderiv4 μ G x)) =
        gradPair4 g η G x := by
    unfold gradPair4; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [his ν μ]; ring
  unfold waveOp4
  simp_rw [hp2, hp1]
  have hterm : ∀ μ ν : Fin 4,
      (g x)⁻¹ μ ν *
        (pderiv4 μ (pderiv4 ν η) x * G x + pderiv4 ν η x * pderiv4 μ G x +
         pderiv4 μ η x * pderiv4 ν G x + η x * pderiv4 μ (pderiv4 ν G) x -
         ∑ σ : Fin 4, christoffel4 g x σ μ ν * (pderiv4 σ η x * G x + η x * pderiv4 σ G x)) =
      (η x * ((g x)⁻¹ μ ν * (pderiv4 μ (pderiv4 ν G) x -
          ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ G x)) +
       (g x)⁻¹ μ ν * (pderiv4 ν η x * pderiv4 μ G x)) +
      ((g x)⁻¹ μ ν * pderiv4 μ η x * pderiv4 ν G x +
       ((g x)⁻¹ μ ν * (pderiv4 μ (pderiv4 ν η) x -
          ∑ σ : Fin 4, christoffel4 g x σ μ ν * pderiv4 σ η x)) * G x) := by
    intro μ ν
    simp_rw [show ∀ σ : Fin 4,
        christoffel4 g x σ μ ν * (pderiv4 σ η x * G x + η x * pderiv4 σ G x) =
        G x * (christoffel4 g x σ μ ν * pderiv4 σ η x) +
        η x * (christoffel4 g x σ μ ν * pderiv4 σ G x) from fun _ => by ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hpair_swap]; unfold gradPair4; ring

lemma exists_cube_radial_cutoff4 (p₀ : Vec4) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : Vec4 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      (∀ x : Vec4, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x : Vec4, euclidDistSq4 p₀ x ≤ (1 / 2 : ℝ) * ε ^ 20 → η x = 1) ∧
      (∀ x : Vec4, euclidDistSq4 p₀ x < (1 / 2 : ℝ) * ε ^ 20 →
        (∀ α : Fin 4, pderiv4 α η x = 0) ∧
        (∀ α β : Fin 4, pderiv4 α (pderiv4 β η) x = 0)) ∧
      (∀ (i : Fin 4) (y : Fin 3 → ℝ),
        (∀ᶠ z in 𝓝 (Fin.insertNth i (p₀ i + 2 * ε ^ 10) y), η z = 0) ∧
        (∀ᶠ z in 𝓝 (Fin.insertNth i (p₀ i - 2 * ε ^ 10) y), η z = 0)) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let η : Vec4 → ℝ := fun x => bump (euclidDistSq4 p₀ x / ε ^ 20)
  have hε20_pos : 0 < ε ^ 20 := by positivity
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
    (bump.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_euclidDistSq4 p₀).div_const (ε ^ 20))
  have hη_one : ∀ x : Vec4, euclidDistSq4 p₀ x ≤ (1 / 2 : ℝ) * ε ^ 20 → η x = 1 := by
    intro x hx
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (euclidDistSq4_nonneg p₀ x) (le_of_lt hε20_pos))]
    change euclidDistSq4 p₀ x / ε ^ 20 ≤ 1 / 2
    rwa [div_le_iff₀ hε20_pos]
  have hη_zero_ge : ∀ z : Vec4, (3 / 4 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ z → η z = 0 := by
    intro z hz
    apply bump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (euclidDistSq4_nonneg p₀ z) (le_of_lt hε20_pos))]
    change (3 / 4 : ℝ) ≤ euclidDistSq4 p₀ z / ε ^ 20
    rwa [le_div_iff₀ hε20_pos]
  refine ⟨η, hη_cd, fun x => ⟨bump.nonneg, bump.le_one⟩, hη_one, ?_, ?_⟩
  · intro x hx
    have hopen_in : IsOpen {z : Vec4 | euclidDistSq4 p₀ z < (1 / 2 : ℝ) * ε ^ 20} :=
      isOpen_lt (contDiff_euclidDistSq4 p₀).continuous continuous_const
    have hev1 : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hopen_in.mem_nhds hx] with z hz
      exact hη_one z (le_of_lt hz)
    have hp1_zero : ∀ β : Fin 4, ∀ᶠ z in 𝓝 x, pderiv4 β η z = 0 := by
      intro β
      filter_upwards [hopen_in.mem_nhds hx] with z hz
      have hev_z : η =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
        filter_upwards [hopen_in.mem_nhds hz] with w hw
        exact hη_one w (le_of_lt hw)
      rw [pderiv4_eq_of_eventuallyEq hev_z β, pderiv4_const]
    refine ⟨fun α => (hp1_zero α).self_of_nhds, fun α β => ?_⟩
    have hev_p : pderiv4 β η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := hp1_zero β
    rw [pderiv4_eq_of_eventuallyEq hev_p α, pderiv4_const]
  · intro i y
    have hface_ev : ∀ z₀ : Vec4, |z₀ i - p₀ i| = 2 * ε ^ 10 → ∀ᶠ z in 𝓝 z₀, η z = 0 := by
      intro z₀ hz₀
      have hopen_out : IsOpen {z : Vec4 | ε ^ 10 < |z i - p₀ i|} :=
        isOpen_lt continuous_const (((continuous_apply i).sub continuous_const).abs)
      have hz₀_mem : z₀ ∈ {z : Vec4 | ε ^ 10 < |z i - p₀ i|} := by
        change ε ^ 10 < |z₀ i - p₀ i|
        rw [hz₀]; have : 0 < ε ^ 10 := by positivity
        linarith
      filter_upwards [hopen_out.mem_nhds hz₀_mem] with z hz
      apply hη_zero_ge
      have hi_le : (z i - p₀ i) ^ 2 ≤ euclidDistSq4 p₀ z := by
        unfold euclidDistSq4
        exact Finset.single_le_sum (fun μ _ => sq_nonneg (z μ - p₀ μ)) (Finset.mem_univ i)
      have hsq_gt : ε ^ 20 ≤ (z i - p₀ i) ^ 2 := by
        have hlt : ε ^ 10 ≤ |z i - p₀ i| := le_of_lt hz
        have := pow_le_pow_left₀ (by positivity) hlt 2
        have h20 : (ε ^ 10) ^ 2 = ε ^ 20 := by ring
        rw [sq_abs, h20] at this; exact this
      linarith
    refine ⟨hface_ev _ ?_, hface_ev _ ?_⟩
    · simp [Fin.insertNth_apply_same, abs_of_pos (by positivity : 0 < 2 * ε ^ 10)]
    · have : (p₀ i - 2 * ε ^ 10) - p₀ i = -(2 * ε ^ 10) := by ring
      simp [Fin.insertNth_apply_same, this, abs_of_pos (by positivity : 0 < 2 * ε ^ 10)]

lemma sq_sum_abs_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ k : ι, |a k|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ k : ι, (a k) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun k => |a k|)
  simpa [sq_abs] using h

lemma covDivVec4_const_mul {g : Sym2Field4} (c : ℝ) {X : VecField4} {x : Vec4}
    (hX : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X y α) x) :
    covDivVec4 g (fun y α => c * X y α) x = c * covDivVec4 g X x := by
  have h := covDivVec4_smul (g := g) (φ := fun _ => c) (differentiableAt_const c) hX
  have hd0 : dirDeriv4 (fun _ : Vec4 => c) x (X x) = 0 := by
    unfold dirDeriv4; simp [pderiv4_const]
  rw [hd0, zero_add] at h
  exact h

lemma covDivVec4_finset_sum {ι : Type*} (s : Finset ι) {g : Sym2Field4}
    {X : ι → VecField4} {x : Vec4}
    (hX : ∀ k ∈ s, ∀ α : Fin 4, DifferentiableAt ℝ (fun y => X k y α) x) :
    covDivVec4 g (fun y α => ∑ k ∈ s, X k y α) x = ∑ k ∈ s, covDivVec4 g (X k) x := by
  unfold covDivVec4 covDerivVecSlot4
  have hp : ∀ α : Fin 4,
      pderiv4 α (fun y => ∑ k ∈ s, X k y α) x =
        ∑ k ∈ s, pderiv4 α (fun y => X k y α) x :=
    fun α => pderiv4_sum s (fun k hk => hX k hk α) α
  simp_rw [hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

lemma pderiv4_exp_neg_mul4 {f_ε u : Vec4 → ℝ} (lam : ℝ) {x : Vec4}
    (hf : DifferentiableAt ℝ f_ε x) (hu : DifferentiableAt ℝ u x) (μ : Fin 4) :
    pderiv4 μ (fun y => Real.exp (-lam * f_ε y) * u y) x =
      -lam * pderiv4 μ f_ε x * (Real.exp (-lam * f_ε x) * u x) +
      Real.exp (-lam * f_ε x) * pderiv4 μ u x := by
  have hde : DifferentiableAt ℝ (fun z => Real.exp (-lam * f_ε z)) x :=
    (hf.const_mul (-lam)).exp
  have hp_exp : pderiv4 μ (fun z => Real.exp (-lam * f_ε z)) x =
      Real.exp (-lam * f_ε x) * (-lam * pderiv4 μ f_ε x) := by
    unfold pderiv4
    have h1 : HasFDerivAt (fun z => Real.exp (-lam * f_ε z))
        (Real.exp (-lam * f_ε x) • ((-lam) • fderiv ℝ f_ε x)) x :=
      (hf.hasFDerivAt.const_smul (-lam)).exp
    rw [h1.fderiv]; simp [smul_eq_mul]
  rw [pderiv4_mul hde hu μ, hp_exp]; ring

lemma sq_add4_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have h1 : 0 ≤ (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 +
      (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by positivity
  linarith [show 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + b + c + d) ^ 2 =
    (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 +
    (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 by ring]

lemma sq_add2_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  linarith [show 2 * a ^ 2 + 2 * b ^ 2 - (a + b) ^ 2 = (a - b) ^ 2 by ring]

lemma sq_sub2_le (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  linarith [show 2 * a ^ 2 + 2 * b ^ 2 - (a - b) ^ 2 = (a + b) ^ 2 by ring]

lemma two_sub_two_sq_ge (a b : ℝ) :
    2 * a ^ 2 - 4 * b ^ 2 ≤ (2 * a - 2 * b) ^ 2 := by
  have h1 : 0 ≤ (a - 2 * b) ^ 2 := sq_nonneg _
  linarith [show (2 * a - 2 * b) ^ 2 - (2 * a ^ 2 - 4 * b ^ 2) = 2 * (a - 2 * b) ^ 2 by ring]

lemma snd_eq_zero_of_mul_sum_sq_eq_zero {ιW ιT : Type*} [Fintype ιW] [Fintype ιT]
    {v : ℝ} (hv : 0 < v) {a : ιW → ℝ} {b : ιT → ℝ}
    (h : v * ((∑ i : ιW, (a i) ^ 2) + (∑ m : ιT, (b m) ^ 2)) = 0) (j : ιT) :
    b j = 0 := by
  rcases mul_eq_zero.mp h with hv0 | hsum0
  · linarith
  · have h1 : 0 ≤ ∑ i : ιW, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : (b j) ^ 2 ≤ ∑ m : ιT, (b m) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h3 : (b j) ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm h3 (sq_nonneg _))

lemma pointwise_transport_carleman_step_at4
    {g : Sym2Field4} {c_L M₀ lam : ℝ} {f_ε η H_j : Vec4 → ℝ} {L : VecField4} {x : Vec4}
    (hc_L : 0 < c_L) (hlam_pos : 0 < lam)
    (hL_d1 : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => L y α) x)
    (hf_d1 : DifferentiableAt ℝ f_ε x)
    (hφ_d1 : DifferentiableAt ℝ (fun y => Real.exp (-lam * f_ε y) * (η y * H_j y)) x)
    (hdivL_b : |covDivVec4 g L x| ≤ M₀)
    (htransPos : c_L ≤ dirDeriv4 f_ε x (L x)) :
    let v_j : Vec4 → ℝ := fun y => η y * H_j y
    let φ_j : Vec4 → ℝ := fun y => Real.exp (-lam * f_ε y) * (η y * H_j y)
    (c_L * lam - M₀) * (φ_j x) ^ 2 ≤
      -covDivVec4 g (fun y α => (φ_j y) ^ 2 * L y α) x +
      (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) * (dirDeriv4 v_j x (L x)) ^ 2 := by
  intro v_j φ_j
  have hv_eq : (fun y => Real.exp (lam * f_ε y) * φ_j y) = v_j := by
    ext y; dsimp [φ_j, v_j]; rw [← mul_assoc, ← Real.exp_add]; simp
  have htc := transport_carleman_covDiv_identity (g := g) lam hL_d1 hf_d1 hφ_d1
  rw [hv_eq] at htc
  have hcs : 2 * φ_j x * (Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) ≤
      lam * c_L * (φ_j x) ^ 2 +
      (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) * (dirDeriv4 v_j x (L x)) ^ 2 := by
    have hpos_lc : 0 < lam * c_L := mul_pos hlam_pos hc_L
    have hsq : 0 ≤ ((lam * c_L) * φ_j x -
        Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) ^ 2 / (lam * c_L) :=
      div_nonneg (sq_nonneg _) (le_of_lt hpos_lc)
    have hexp2 : (Real.exp (-lam * f_ε x)) ^ 2 = Real.exp (-2 * lam * f_ε x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hid : ((lam * c_L) * φ_j x -
          Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) ^ 2 / (lam * c_L) =
        lam * c_L * (φ_j x) ^ 2 +
        (1 / (lam * c_L)) * (Real.exp (-lam * f_ε x)) ^ 2 * (dirDeriv4 v_j x (L x)) ^ 2 -
        2 * φ_j x * (Real.exp (-lam * f_ε x) * dirDeriv4 v_j x (L x)) := by
      have hne : lam * c_L ≠ 0 := ne_of_gt hpos_lc
      field_simp; ring
    rw [hid, hexp2] at hsq; linarith
  have hLf_lb : 2 * lam * c_L * (φ_j x) ^ 2 ≤
      2 * lam * dirDeriv4 f_ε x (L x) * (φ_j x) ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htransPos (by positivity)) (sq_nonneg _)
  have hdiv_ub : -M₀ * (φ_j x) ^ 2 ≤ -covDivVec4 g L x * (φ_j x) ^ 2 := by
    have : -M₀ ≤ -covDivVec4 g L x := by linarith [(le_abs_self _).trans hdivL_b]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  linarith

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
