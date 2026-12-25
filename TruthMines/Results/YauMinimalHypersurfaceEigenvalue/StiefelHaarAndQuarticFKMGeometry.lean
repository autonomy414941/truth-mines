module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.InductiveSphericalPoincare
public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement.QuarticFKM

/-!
# Stiefel Manifold `V_2(ℝ^{k+2})`, Recursive `O(m+1)` Haar Averaging, and the Quartic `(1, k)` FKM Minimal Hypersurface Family

Constructs in pure-kernel Lean 4 for all `k ≥ 1`:
1. Parametric `HasContPartialsOn` Leibniz differentiation and Fubini commutation for arbitrary
   `SurfaceIntegralFunctional`s with `sphereRiemannianIntegral n` and `anySphereIntegral d`.
2. Globally singularity-free two-chart Householder integration `stiefelV2Integral k` on the compact
   Stiefel manifold `StiefelV2 k = V_2(ℝ^{k+2})` and its left `O(k + 2)` invariance.
3. Recursive `O(m + 1)` Haar parameter averaging `haarParamIntegral m`, Givens frame transitivity
   and connectedness of `StiefelV2 k` (`k ≥ 1`), and full right `O(2)` invariance of `stiefelV2Integral k`.
4. The infinite quartic `(1, k)` Ferus–Karcher–Münzner minimal hypersurface family
   `quarticFKM1k k hk : EmbeddedMinimalSphereHypersurface (2 * k + 2)` (`M_{1,k}^{2k+2} ⊂ S^{2k+3}`),
   its double-cover parameterization `quarticFKMParam : ℝ × StiefelV2 k → M_{1,k}^{2k+2}`, and exact
   measure proportionality `quarticFKM1k_integral_eq_stiefel` with `minimalSurfaceRiemannianIntegral`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

lemma gcont_slice_left {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X × Y → ℝ} (hF : Continuous F) (x : X) :
    Continuous (fun y : Y => F (x, y)) :=
  hF.comp (continuous_const.prodMk continuous_id)

lemma gcont_slice_right {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X × Y → ℝ} (hF : Continuous F) (y : Y) :
    Continuous (fun x : X => F (x, y)) :=
  hF.comp (continuous_id.prodMk continuous_const)

lemma clampIcc_val_eq_of_mem {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    (clampIcc hab x).1 = x :=
  congrArg Subtype.val (clampIcc_eq_of_mem hab hx)

/-- **Parametric `HasContPartialsOn` Differentiation Under Any `SurfaceIntegralFunctional Sigma`**:
If `U ⊆ ℝ^d` is open, `G : (Fin d → ℝ) × Sigma → ℝ` and `dG · i` are continuous on `U ×ˢ Set.univ`,
`y ↦ G(y, q)` satisfies `HasContPartialsOn U` with gradient `dG(·, q)` for every `q : Sigma`, and
`f`, `df` agree on `U` with `I.eval (G(y, ·))` and `I.eval (dG(y, ·) i)`, then `HasContPartialsOn U f df`. -/
theorem SurfaceIntegralFunctional.hasContPartialsOn_param {d : ℕ} {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {G : (Fin d → ℝ) × Sigma → ℝ} {dG : (Fin d → ℝ) × Sigma → Fin d → ℝ}
    (hG_cont : ContinuousOn G (U ×ˢ Set.univ))
    (hdG_cont : ∀ i : Fin d, ContinuousOn (fun p => dG p i) (U ×ˢ Set.univ))
    (hG_part : ∀ q : Sigma, HasContPartialsOn U (fun y => G (y, q)) (fun y => dG (y, q)))
    {f : (Fin d → ℝ) → ℝ} {df : (Fin d → ℝ) → Fin d → ℝ}
    (hf_eq : ∀ (y : Fin d → ℝ) (hy : y ∈ U),
      f y = I.eval (fun q => G (y, q))
        (hG_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hy, trivial⟩)))
    (hdf_eq : ∀ (y : Fin d → ℝ) (hy : y ∈ U) (i : Fin d),
      df y i = I.eval (fun q => dG (y, q) i)
        ((hdG_cont i).comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hy, trivial⟩))) :
    HasContPartialsOn U f df where
  grad_contOn := fun i y₀ hy₀ => by
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨r₀, hr₀_pos, hball₀⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy₀)
    let r : ℝ := r₀ / 2
    have hr_pos : 0 < r := half_pos hr₀_pos
    have hrr : -r ≤ r := by linarith
    have : CompactSpace (Set.Icc (-r) r) := isCompact_iff_compactSpace.mp isCompact_Icc
    let boxType := ∀ _ : Fin d, Set.Icc (-r) r
    let embedBox : boxType → Fin d → ℝ := fun b j => y₀ j + (b j).1
    have hembed_c : Continuous embedBox :=
      continuous_pi (fun j => continuous_const.add (continuous_subtype_val.comp (continuous_apply j)))
    have hembed_in : ∀ b : boxType, embedBox b ∈ U := by
      intro b; refine hball₀ ?_; rw [Metric.mem_ball]
      have hle : dist (embedBox b) y₀ ≤ r :=
        (dist_pi_le_iff (le_of_lt hr_pos)).mpr (fun j => by
          dsimp [embedBox]; rw [Real.dist_eq, add_sub_cancel_left]
          exact abs_le.mpr ⟨(b j).2.1, (b j).2.2⟩)
      exact lt_of_le_of_lt hle (by dsimp [r]; linarith)
    let Hbox : boxType × Sigma → ℝ := fun p => dG (embedBox p.1, p.2) i
    have hHbox_c : Continuous Hbox :=
      (hdG_cont i).comp_continuous ((hembed_c.comp continuous_fst).prodMk continuous_snd)
        (fun p => ⟨hembed_in p.1, trivial⟩)
    have hIbox_c : Continuous (fun b : boxType =>
        I.eval (fun q => Hbox (b, q)) (gcont_slice_left hHbox_c b)) :=
      I.continuous_param hHbox_c
    let retractBox : (Fin d → ℝ) → boxType :=
      fun y j => clampIcc hrr (y j - y₀ j)
    have hret_c : Continuous retractBox :=
      continuous_pi (fun j => (continuous_clampIcc hrr).comp ((continuous_apply j).sub continuous_const))
    have hcomp_at : ContinuousAt (fun y =>
        I.eval (fun q => Hbox (retractBox y, q)) (gcont_slice_left hHbox_c (retractBox y))) y₀ :=
      (hIbox_c.comp hret_c).continuousAt
    refine hcomp_at.congr ?_
    filter_upwards [Metric.ball_mem_nhds y₀ hr_pos] with y hy_ball
    have hy_in : y ∈ U := hball₀ (Metric.ball_subset_ball (by dsimp [r]; linarith) hy_ball)
    have hret_eq : embedBox (retractBox y) = y := by
      funext j; dsimp [embedBox, retractBox]
      have hj : |y j - y₀ j| ≤ r := le_trans
        (by simpa [Real.dist_eq] using dist_le_pi_dist y y₀ j)
        (le_of_lt (Metric.mem_ball.mp hy_ball))
      rw [clampIcc_val_eq_of_mem hrr ⟨(abs_le.mp hj).1, (abs_le.mp hj).2⟩]; ring
    rw [hdf_eq y hy_in i]
    exact I.eval_congr _ _ (fun q => by dsimp [Hbox]; rw [hret_eq])
  hasDerivAt_line := fun y hy u => by
    obtain ⟨r₀, hr₀_pos, hball₀⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy)
    let M : ℝ := (∑ j : Fin d, |u j|) + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) zero_lt_one
    let r : ℝ := r₀ / (2 * M)
    have hr_pos : 0 < r := div_pos hr₀_pos (by positivity)
    have hrr : -r ≤ r := by linarith
    have hu_le : ∀ j : Fin d, |u j| ≤ M := fun j => by
      have h1 := Finset.single_le_sum (f := fun k : Fin d => |u k|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      dsimp [M]; linarith
    have hseg_in : ∀ s ∈ Set.Icc (-r) r, (fun j => y j + s * u j) ∈ U := by
      intro s hs; refine hball₀ ?_; rw [Metric.mem_ball]
      have hs_abs : |s| ≤ r := abs_le.mpr hs
      have hle : dist (fun j => y j + s * u j) y ≤ r * M :=
        (dist_pi_le_iff (by positivity)).mpr (fun j => by
          rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
          exact mul_le_mul hs_abs (hu_le j) (abs_nonneg _) (le_of_lt hr_pos))
      have hrM : r * M = r₀ / 2 := by dsimp [r]; field_simp [ne_of_gt hM_pos]
      exact lt_of_le_of_lt hle (by linarith)
    let cl := clampIcc hrr
    let dirD : (Fin d → ℝ) × Sigma → ℝ := fun p => ∑ k : Fin d, dG p k * u k
    have hdirD_cont : ContinuousOn dirD (U ×ˢ Set.univ) :=
      continuousOn_finsetSum Finset.univ (fun k _ => (hdG_cont k).mul continuousOn_const)
    let Fline : ℝ × Sigma → ℝ := fun p =>
      G ((fun j => y j + (cl p.1).1 * u j), p.2) +
        (p.1 - (cl p.1).1) * dirD ((fun j => y j + (cl p.1).1 * u j), p.2)
    let Fline' : ℝ × Sigma → ℝ := fun p =>
      dirD ((fun j => y j + (cl p.1).1 * u j), p.2)
    have hcl_c : Continuous (fun s : ℝ => (cl s).1) :=
      continuous_subtype_val.comp (continuous_clampIcc hrr)
    have hpt_c : Continuous (fun p : ℝ × Sigma =>
        ((fun j => y j + (cl p.1).1 * u j), p.2)) :=
      (continuous_pi (fun j => continuous_const.add
        ((hcl_c.comp continuous_fst).mul continuous_const))).prodMk continuous_snd
    have hFline'_c : Continuous Fline' :=
      hdirD_cont.comp_continuous hpt_c (fun p => ⟨hseg_in (cl p.1).1 (cl p.1).2, trivial⟩)
    have hFline_c : Continuous Fline :=
      pcont_add
        (hG_cont.comp_continuous hpt_c (fun p => ⟨hseg_in (cl p.1).1 (cl p.1).2, trivial⟩))
        (pcont_mul (continuous_fst.sub (hcl_c.comp continuous_fst)) hFline'_c)
    have hcl_left : ∀ s : ℝ, s ≤ -r → (cl s).1 = -r := fun s hs => by
      change max (-r) (min r s) = -r
      exact max_eq_left (le_trans (min_le_right r s) hs)
    have hcl_right : ∀ s : ℝ, r ≤ s → (cl s).1 = r := fun s hs => by
      change max (-r) (min r s) = r
      rw [min_eq_left hs, max_eq_right hrr]
    have hd_line : ∀ (t : ℝ) (q : Sigma),
        HasDerivAt (fun s => Fline (s, q)) (Fline' (t, q)) t := by
      intro t q
      rcases lt_or_ge t (-r) with hlt | hge
      · have hnhds : {s : ℝ | s < -r} ∈ nhds t :=
          (isOpen_lt continuous_id continuous_const).mem_nhds hlt
        have hcl_t : (cl t).1 = -r := hcl_left t (le_of_lt hlt)
        have hd0 : HasDerivAt
            (fun s : ℝ =>
              G ((fun j => y j + (-r) * u j), q) +
                (s - (-r)) * dirD ((fun j => y j + (-r) * u j), q))
            (Fline' (t, q)) t := by
          have h1 : HasDerivAt (fun s : ℝ => (s - (-r)) * dirD ((fun j => y j + (-r) * u j), q))
              (1 * dirD ((fun j => y j + (-r) * u j), q)) t :=
            ((hasDerivAt_id t).sub_const (-r)).mul_const _
          rw [one_mul] at h1
          have h2 := h1.const_add (G ((fun j => y j + (-r) * u j), q))
          simpa [Fline', hcl_t] using h2
        refine hd0.congr_of_eventuallyEq ?_
        filter_upwards [hnhds] with s hs
        dsimp [Fline]; rw [hcl_left s (le_of_lt hs)]
      · rcases lt_or_ge r t with hgt | hle
        · have hnhds : {s : ℝ | r < s} ∈ nhds t :=
            (isOpen_lt continuous_const continuous_id).mem_nhds hgt
          have hcl_t : (cl t).1 = r := hcl_right t (le_of_lt hgt)
          have hd0 : HasDerivAt
              (fun s : ℝ =>
                G ((fun j => y j + r * u j), q) +
                  (s - r) * dirD ((fun j => y j + r * u j), q))
              (Fline' (t, q)) t := by
            have h1 : HasDerivAt (fun s : ℝ => (s - r) * dirD ((fun j => y j + r * u j), q))
                (1 * dirD ((fun j => y j + r * u j), q)) t :=
              ((hasDerivAt_id t).sub_const r).mul_const _
            rw [one_mul] at h1
            have h2 := h1.const_add (G ((fun j => y j + r * u j), q))
            simpa [Fline', hcl_t] using h2
          refine hd0.congr_of_eventuallyEq ?_
          filter_upwards [hnhds] with s hs
          dsimp [Fline]; rw [hcl_right s (le_of_lt hs)]
        · have ht_in : (fun j => y j + t * u j) ∈ U := hseg_in t ⟨hge, hle⟩
          have hcl_t : (cl t).1 = t := clampIcc_val_eq_of_mem hrr ⟨hge, hle⟩
          have hd_raw : HasDerivAt (fun s : ℝ => G ((fun j => y j + s * u j), q))
              (dirD ((fun j => y j + t * u j), q)) t := by
            have h0 : HasDerivAt (fun w : ℝ => G ((fun j => (y j + t * u j) + w * u j), q))
                (dirD ((fun j => y j + t * u j), q)) (t - t) := by
              rw [sub_self]
              exact (hG_part q).hasDerivAt_line (fun j => y j + t * u j) ht_in u
            have hsub_d : HasDerivAt (fun s : ℝ => s - t) 1 t :=
              (phd_sub (hasDerivAt_id' t) (hasDerivAt_const t t)).congr_deriv (sub_zero 1)
            have htr := HasDerivAt.comp (h := fun s : ℝ => s - t) t h0 hsub_d
            have hfn : ((fun w : ℝ => G ((fun j => (y j + t * u j) + w * u j), q)) ∘
                (fun s : ℝ => s - t)) = (fun s : ℝ => G ((fun j => y j + s * u j), q)) := by
              funext s; dsimp [Function.comp]; congr 1; congr 1; funext j; ring
            rw [hfn, mul_one] at htr
            exact htr
          have heq_d : Fline' (t, q) = dirD ((fun j => y j + t * u j), q) := by
            dsimp [Fline']; rw [hcl_t]
          rw [heq_d]
          rcases lt_or_eq_of_le hge with hgt_l | heq_l
          · rcases lt_or_eq_of_le hle with hlt_r | heq_r
            · refine hd_raw.congr_of_eventuallyEq ?_
              filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt_l, hlt_r⟩] with s hs
              have hcl_s : (cl s).1 = s := clampIcc_val_eq_of_mem hrr ⟨le_of_lt hs.1, le_of_lt hs.2⟩
              dsimp [Fline]; rw [hcl_s]; ring
            · rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds] at hd_raw ⊢
              intro ε hε
              have hball_r : {h : ℝ | |h| < r} ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
                nhdsWithin_le_nhds (by simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) hr_pos)
              have hne_w : {h : ℝ | h ≠ 0} ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ := self_mem_nhdsWithin
              filter_upwards [hd_raw ε hε, hball_r, hne_w] with h hh1 hhr hh_ne
              rw [Real.dist_eq] at hh1 ⊢
              rcases le_or_gt (t + h) r with hr_ok | hr_out
              · have hl_ok : -r ≤ t + h := by have := (abs_lt.mp hhr).1; linarith
                have hcl_th : (cl (t + h)).1 = t + h := clampIcc_val_eq_of_mem hrr ⟨hl_ok, hr_ok⟩
                have heq_th : Fline (t + h, q) = G ((fun j => y j + (t + h) * u j), q) := by
                  dsimp [Fline]; rw [hcl_th]; ring
                have heq_t : Fline (t, q) = G ((fun j => y j + t * u j), q) := by
                  dsimp [Fline]; rw [hcl_t]; ring
                rw [heq_th, heq_t]; exact hh1
              · have hcl_th : (cl (t + h)).1 = t := by
                  rw [heq_r]; exact hcl_right (r + h) (le_of_lt (by simpa [heq_r] using hr_out))
                have hsl : h⁻¹ • (Fline (t + h, q) - Fline (t, q)) -
                    dirD ((fun j => y j + t * u j), q) = 0 := by
                  change h⁻¹ * (Fline (t + h, q) - Fline (t, q)) -
                    dirD ((fun j => y j + t * u j), q) = 0
                  dsimp [Fline]; rw [hcl_th, hcl_t]; field_simp [hh_ne]; ring
                rw [hsl, abs_zero]; exact hε
          · have heq_l' : t = -r := heq_l.symm
            rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds] at hd_raw ⊢
            intro ε hε
            have hball_r : {h : ℝ | |h| < r} ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
              nhdsWithin_le_nhds (by simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) hr_pos)
            have hne_w : {h : ℝ | h ≠ 0} ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ := self_mem_nhdsWithin
            filter_upwards [hd_raw ε hε, hball_r, hne_w] with h hh1 hhr hh_ne
            rw [Real.dist_eq] at hh1 ⊢
            rcases le_or_gt (-r) (t + h) with hl_ok | hl_out
            · have hr_ok : t + h ≤ r := by have := (abs_lt.mp hhr).2; linarith
              have hcl_th : (cl (t + h)).1 = t + h := clampIcc_val_eq_of_mem hrr ⟨hl_ok, hr_ok⟩
              have heq_th : Fline (t + h, q) = G ((fun j => y j + (t + h) * u j), q) := by
                dsimp [Fline]; rw [hcl_th]; ring
              have heq_t : Fline (t, q) = G ((fun j => y j + t * u j), q) := by
                dsimp [Fline]; rw [hcl_t]; ring
              rw [heq_th, heq_t]; exact hh1
            · have hcl_th : (cl (t + h)).1 = t := by
                rw [heq_l']; exact hcl_left (-r + h) (le_of_lt (by simpa [heq_l'] using hl_out))
              have hsl : h⁻¹ • (Fline (t + h, q) - Fline (t, q)) -
                  dirD ((fun j => y j + t * u j), q) = 0 := by
                change h⁻¹ * (Fline (t + h, q) - Fline (t, q)) -
                  dirD ((fun j => y j + t * u j), q) = 0
                dsimp [Fline]; rw [hcl_th, hcl_t]; field_simp [hh_ne]; ring
              rw [hsl, abs_zero]; exact hε
    have hd0 := I.hasDerivAt_param hFline_c hFline'_c hd_line 0
    have hcl0 : (cl 0).1 = 0 := clampIcc_val_eq_of_mem hrr ⟨by linarith, by linarith⟩
    have hderiv_val :
        I.eval (fun q => Fline' (0, q)) (gcont_slice_left hFline'_c 0) =
          ∑ k : Fin d, df y k * u k := by
      have hc_k : ∀ k : Fin d, Continuous (fun q : Sigma => dG (y, q) k * u k) :=
        fun k => pcont_mul
          ((hdG_cont k).comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hy, trivial⟩))
          (pcont_const (u k))
      have hpt : ∀ q : Sigma, Fline' (0, q) = ∑ k : Fin d, dG (y, q) k * u k := by
        intro q; dsimp [Fline', dirD]; rw [hcl0]
        have hy0 : (fun j => y j + (0 : ℝ) * u j) = y := by funext j; simp
        rw [hy0]
      rw [I.eval_congr _ (continuous_finsetSum Finset.univ (fun k _ => hc_k k)) hpt,
        I.eval_univ_sum hc_k]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hdk : Continuous (fun q : Sigma => dG (y, q) k) :=
        (hdG_cont k).comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hy, trivial⟩)
      have hcomm_pt : ∀ q : Sigma, dG (y, q) k * u k = u k * dG (y, q) k := fun _ => mul_comm _ _
      rw [I.eval_congr _ (pcont_const_mul (u k) hdk) hcomm_pt,
        I.map_const_mul (u k) _ hdk, hdf_eq y hy k, mul_comm]
    rw [hderiv_val] at hd0
    refine hd0.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hr_pos⟩ : (0 : ℝ) ∈ Set.Ioo (-r) r)] with s hs
    have hs_cc : s ∈ Set.Icc (-r) r := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hys_in : (fun j => y j + s * u j) ∈ U := hseg_in s hs_cc
    have hcls : (cl s).1 = s := clampIcc_val_eq_of_mem hrr hs_cc
    rw [hf_eq (fun j => y j + s * u j) hys_in]
    exact (I.eval_congr _ _ (fun q => by dsimp [Fline]; rw [hcls]; ring)).symm

/-- **Fubini Commutation Between Any `SurfaceIntegralFunctional Sigma` and `sphereRiemannianIntegral n`**. -/
theorem SurfaceIntegralFunctional.comm_sphere {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (n : ℕ)
    {F : Sigma × UnitSphere (n + 1) → ℝ} (hF : Continuous F) :
    I.eval
      (fun p => (sphereRiemannianIntegral n).eval (fun q => F (p, q)) (gcont_slice_left hF p))
      ((sphereRiemannianIntegral n).continuous_param hF) =
    (sphereRiemannianIntegral n).eval
      (fun q => I.eval (fun p => F (p, q)) (gcont_slice_right hF q))
      (I.continuous_param (F := fun r : UnitSphere (n + 1) × Sigma => F (r.2, r.1))
        (hF.comp (continuous_snd.prodMk continuous_fst))) := by
  induction n with
  | zero =>
      let G : ℝ × Sigma → ℝ := fun r => F (r.2, circleParam r.1)
      have hG : Continuous G :=
        hF.comp (continuous_snd.prodMk (continuous_circleParam.comp continuous_fst))
      exact I.cInt_comm (a := 0) (b := 2 * Real.pi) (by positivity) hG
  | succ n ih =>
      have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
      have hF_susp : Continuous (fun p : (ℝ × Sigma) × UnitSphere (n + 1) =>
          F (p.1.2, sphereSusp n p.1.1 p.2)) :=
        hF.comp ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_sphereSusp n).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
      let H : ℝ × Sigma → ℝ := fun r =>
        (Real.sin r.1) ^ (n + 1) *
          (sphereRiemannianIntegral n).eval
            (fun ω => F (r.2, sphereSusp n r.1 ω))
            (gcont_slice_left hF_susp r)
      have hH_c : Continuous H :=
        pcont_mul ((pcont_pow Real.continuous_sin (n + 1)).comp continuous_fst)
          ((sphereRiemannianIntegral n).continuous_param hF_susp)
      have hcomm := I.cInt_comm hpi hH_c
      have hlhs_pt : ∀ p : Sigma,
          (sphereRiemannianIntegral (n + 1)).eval (fun q => F (p, q)) (gcont_slice_left hF p) =
            cInt 0 Real.pi (fun t => H (t, p)) := by
        intro p
        have hp_def :
            (sphereRiemannianIntegral (n + 1)).eval (fun q => F (p, q)) (gcont_slice_left hF p) =
              cInt 0 Real.pi (fun φ =>
                (Real.sin φ) ^ (n + 1) *
                  (sphereRiemannianIntegral n).eval
                    (fun ω => F (p, sphereSusp n φ ω))
                    (continuous_sphereSusp_slice n (gcont_slice_left hF p) φ)) := rfl
        exact hp_def
      have hlhs_eq :
          I.eval
            (fun p => (sphereRiemannianIntegral (n + 1)).eval (fun q => F (p, q)) (gcont_slice_left hF p))
            ((sphereRiemannianIntegral (n + 1)).continuous_param hF) =
          I.eval (fun p => cInt 0 Real.pi (fun t => H (t, p))) (cInt_continuous_param hpi hH_c) :=
        I.eval_congr
          ((sphereRiemannianIntegral (n + 1)).continuous_param hF)
          (cInt_continuous_param hpi hH_c)
          hlhs_pt
      let gRHS : UnitSphere (n + 2) → ℝ := fun q =>
        I.eval (fun p => F (p, q)) (gcont_slice_right hF q)
      have hgRHS : Continuous gRHS :=
        I.continuous_param (F := fun r : UnitSphere (n + 2) × Sigma => F (r.2, r.1))
          (hF.comp (continuous_snd.prodMk continuous_fst))
      have hrhs_def :
          (sphereRiemannianIntegral (n + 1)).eval gRHS hgRHS =
            cInt 0 Real.pi (fun φ =>
              (Real.sin φ) ^ (n + 1) *
                (sphereRiemannianIntegral n).eval (fun ω => gRHS (sphereSusp n φ ω))
                  (continuous_sphereSusp_slice n hgRHS φ)) := rfl
      rw [hlhs_eq, hcomm]
      change _ = (sphereRiemannianIntegral (n + 1)).eval gRHS hgRHS
      rw [hrhs_def]
      refine cInt_congr hpi (fun φ _ => ?_)
      let Fφ : Sigma × UnitSphere (n + 1) → ℝ := fun r => F (r.1, sphereSusp n φ r.2)
      have hFφ : Continuous Fφ :=
        hF.comp (continuous_fst.prodMk
          ((continuous_sphereSusp n).comp (continuous_const.prodMk continuous_snd)))
      have hc_inner := (sphereRiemannianIntegral n).continuous_param hFφ
      have hpt : ∀ p : Sigma,
          H (φ, p) = (Real.sin φ) ^ (n + 1) *
            (sphereRiemannianIntegral n).eval (fun ω => Fφ (p, ω)) (gcont_slice_left hFφ p) :=
        fun p => by dsimp [H]
      rw [I.eval_congr _ (pcont_const_mul _ hc_inner) hpt,
        I.map_const_mul _ _ hc_inner, ih hFφ]

lemma isCompact_stiefelV2Set (k : ℕ) : IsCompact (stiefelV2Set k) := by
  let box : Set (Fin (k + 2) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hbox : IsCompact (box ×ˢ box) :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).prod (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hc1 : Continuous (fun p : (Fin (k + 2) → ℝ) × (Fin (k + 2) → ℝ) => vecNormSq p.1) :=
    continuous_finsetSum Finset.univ (fun i _ => ((continuous_apply i).comp continuous_fst).pow 2)
  have hc2 : Continuous (fun p : (Fin (k + 2) → ℝ) × (Fin (k + 2) → ℝ) => vecNormSq p.2) :=
    continuous_finsetSum Finset.univ (fun i _ => ((continuous_apply i).comp continuous_snd).pow 2)
  have hc3 : Continuous (fun p : (Fin (k + 2) → ℝ) × (Fin (k + 2) → ℝ) => vecDot p.1 p.2) :=
    continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))
  have hclosed : IsClosed (stiefelV2Set k) :=
    (isClosed_eq hc1 continuous_const).inter
      ((isClosed_eq hc2 continuous_const).inter (isClosed_eq hc3 continuous_const))
  refine hbox.of_isClosed_subset hclosed ?_
  intro p ⟨hp1, hp2, _⟩
  refine ⟨fun i _ => ?_, fun i _ => ?_⟩
  · have hsq : (p.1 i) ^ 2 ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun j : Fin (k + 2) => (p.1 j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      unfold vecNormSq at hp1; linarith
    have habs : |p.1 i| ≤ 1 := by
      have : |p.1 i| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [abs_nonneg (p.1 i)]
    exact ⟨(abs_le.mp habs).1, (abs_le.mp habs).2⟩
  · have hsq : (p.2 i) ^ 2 ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun j : Fin (k + 2) => (p.2 j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      unfold vecNormSq at hp2; linarith
    have habs : |p.2 i| ≤ 1 := by
      have : |p.2 i| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [abs_nonneg (p.2 i)]
    exact ⟨(abs_le.mp habs).1, (abs_le.mp habs).2⟩

instance (k : ℕ) : CompactSpace (StiefelV2 k) :=
  isCompact_iff_compactSpace.mp (isCompact_stiefelV2Set k)

/-- Clamped north-hemisphere reflection vector `w_+(e)`: `w_+(e)_0 = max(1/2, e_0 + 1)` and `w_+(e)_j = e_j` (`j ≥ 1`). -/
noncomputable def houseVecPlus {d : ℕ} (e : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  if i = 0 then max (1 / 2 : ℝ) (e 0 + 1) else e i

/-- Clamped south-hemisphere reflection vector `w_-(e)`: `w_-(e)_0 = min(-1/2, e_0 - 1)` and `w_-(e)_j = e_j` (`j ≥ 1`). -/
noncomputable def houseVecMinus {d : ℕ} (e : Fin (d + 1) → ℝ) (i : Fin (d + 1)) : ℝ :=
  if i = 0 then min (-1 / 2 : ℝ) (e 0 - 1) else e i

lemma vecNormSq_houseVecPlus_pos {d : ℕ} (e : Fin (d + 1) → ℝ) :
    (1 / 4 : ℝ) ≤ vecNormSq (houseVecPlus e) := by
  have h0 : (1 / 4 : ℝ) ≤ (houseVecPlus e 0) ^ 2 := by
    dsimp [houseVecPlus]
    have hle : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ) (e 0 + 1) := le_max_left _ _
    nlinarith
  have hsum := Finset.single_le_sum (f := fun i : Fin (d + 1) => (houseVecPlus e i) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin (d + 1)))
  unfold vecNormSq; linarith

lemma vecNormSq_houseVecMinus_pos {d : ℕ} (e : Fin (d + 1) → ℝ) :
    (1 / 4 : ℝ) ≤ vecNormSq (houseVecMinus e) := by
  have h0 : (1 / 4 : ℝ) ≤ (houseVecMinus e 0) ^ 2 := by
    dsimp [houseVecMinus]
    have hle : min (-1 / 2 : ℝ) (e 0 - 1) ≤ (-1 / 2 : ℝ) := min_le_left _ _
    nlinarith
  have hsum := Finset.single_le_sum (f := fun i : Fin (d + 1) => (houseVecMinus e i) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin (d + 1)))
  unfold vecNormSq; linarith

/-- General nonvanishing-vector Householder reflection `I - (2 / ‖w‖²) w w^T ∈ O(d)`. -/
noncomputable def householderRefl {d : ℕ} (w : Fin d → ℝ) (i j : Fin d) : ℝ :=
  (if i = j then (1 : ℝ) else 0) - (2 / vecNormSq w) * (w i * w j)

lemma matVecMul_householderRefl {d : ℕ} (w y : Fin d → ℝ) (i : Fin d) :
    matVecMul (householderRefl w) y i = y i - (2 / vecNormSq w) * vecDot w y * w i := by
  unfold matVecMul householderRefl vecDot
  have hp : ∀ j : Fin d,
      ((if i = j then (1 : ℝ) else 0) - (2 / vecNormSq w) * (w i * w j)) * y j =
        (if i = j then y j else 0) - ((2 / vecNormSq w) * w i) * (w j * y j) := by
    intro j; by_cases hij : i = j <;> simp [hij] <;> ring
  simp_rw [hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp; ring

lemma isOrthogonalMatrix_householderRefl {d : ℕ} {w : Fin d → ℝ} (hw : 0 < vecNormSq w) :
    IsOrthogonalMatrix (householderRefl w) := by
  intro y
  have hw_ne : vecNormSq w ≠ 0 := ne_of_gt hw
  have hp : ∀ i : Fin d,
      (matVecMul (householderRefl w) y i) ^ 2 =
        (y i) ^ 2 - (4 / vecNormSq w) * vecDot w y * (w i * y i) +
          ((2 / vecNormSq w) * vecDot w y) ^ 2 * (w i) ^ 2 := by
    intro i; rw [matVecMul_householderRefl]; ring
  unfold vecNormSq
  simp_rw [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ i : Fin d, (y i) ^ 2) - (4 / vecNormSq w) * vecDot w y * vecDot w y +
      ((2 / vecNormSq w) * vecDot w y) ^ 2 * vecNormSq w = ∑ i : Fin d, (y i) ^ 2
  field_simp [hw_ne]; ring

/-- Globally continuous orthogonal matrix `H_+(e) ∈ O(d + 1)` sending `stdBasisVec 0 ↦ e`
for every `e ∈ S^d` with `e 0 ≥ -1/2`. -/
noncomputable def householderPlus {d : ℕ} (e : Fin (d + 1) → ℝ) :
    Fin (d + 1) → Fin (d + 1) → ℝ :=
  matMul (householderRefl (houseVecPlus e)) (flip0Mat (d + 1))

/-- Globally continuous orthogonal matrix `H_-(e) ∈ O(d + 1)` sending `stdBasisVec 0 ↦ e`
for every `e ∈ S^d` with `e 0 ≤ 1/2`. -/
noncomputable def householderMinus {d : ℕ} (e : Fin (d + 1) → ℝ) :
    Fin (d + 1) → Fin (d + 1) → ℝ :=
  householderRefl (houseVecMinus e)

lemma isOrthogonalMatrix_householderPlus {d : ℕ} (e : Fin (d + 1) → ℝ) :
    IsOrthogonalMatrix (householderPlus e) :=
  isOrthogonalMatrix_matMul
    (isOrthogonalMatrix_householderRefl (lt_of_lt_of_le (by norm_num) (vecNormSq_houseVecPlus_pos e)))
    (isOrthogonalMatrix_flip0Mat (d + 1))

lemma isOrthogonalMatrix_householderMinus {d : ℕ} (e : Fin (d + 1) → ℝ) :
    IsOrthogonalMatrix (householderMinus e) :=
  isOrthogonalMatrix_householderRefl (lt_of_lt_of_le (by norm_num) (vecNormSq_houseVecMinus_pos e))

lemma continuous_householderPlus {d : ℕ} (i j : Fin (d + 1)) :
    Continuous (fun e : Fin (d + 1) → ℝ => householderPlus e i j) := by
  have hvec : ∀ k : Fin (d + 1), Continuous (fun e : Fin (d + 1) → ℝ => houseVecPlus e k) := by
    intro k; unfold houseVecPlus
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      exact continuous_const.max ((continuous_apply 0).add continuous_const)
    · simp only [hk0, ↓reduceIte]; exact continuous_apply k
  have hnorm : Continuous (fun e : Fin (d + 1) → ℝ => vecNormSq (houseVecPlus e)) :=
    continuous_finsetSum Finset.univ (fun k _ => (hvec k).pow 2)
  have hrefl : ∀ a b : Fin (d + 1),
      Continuous (fun e : Fin (d + 1) → ℝ => householderRefl (houseVecPlus e) a b) :=
    fun a b => continuous_const.sub
      ((continuous_const.div hnorm (fun e => ne_of_gt (lt_of_lt_of_le (by norm_num)
        (vecNormSq_houseVecPlus_pos e)))).mul ((hvec a).mul (hvec b)))
  unfold householderPlus matMul
  exact continuous_finsetSum Finset.univ (fun k _ => (hrefl i k).mul continuous_const)

lemma continuous_householderMinus {d : ℕ} (i j : Fin (d + 1)) :
    Continuous (fun e : Fin (d + 1) → ℝ => householderMinus e i j) := by
  have hvec : ∀ k : Fin (d + 1), Continuous (fun e : Fin (d + 1) → ℝ => houseVecMinus e k) := by
    intro k; unfold houseVecMinus
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      exact continuous_const.min ((continuous_apply 0).sub continuous_const)
    · simp only [hk0, ↓reduceIte]; exact continuous_apply k
  have hnorm : Continuous (fun e : Fin (d + 1) → ℝ => vecNormSq (houseVecMinus e)) :=
    continuous_finsetSum Finset.univ (fun k _ => (hvec k).pow 2)
  unfold householderMinus householderRefl
  exact continuous_const.sub
    ((continuous_const.div hnorm (fun e => ne_of_gt (lt_of_lt_of_le (by norm_num)
      (vecNormSq_houseVecMinus_pos e)))).mul ((hvec i).mul (hvec j)))

lemma householderPlus_col0 {d : ℕ} {e : Fin (d + 1) → ℝ}
    (he_norm : vecNormSq e = 1) (he0 : (-1 / 2 : ℝ) ≤ e 0) :
    matVecMul (householderPlus e) (stdBasisVec 0) = e := by
  have hw_eq : ∀ i : Fin (d + 1), houseVecPlus e i = e i + stdBasisVec 0 i := by
    intro i; unfold houseVecPlus stdBasisVec
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte]
      rw [max_eq_right (by linarith : (1 / 2 : ℝ) ≤ e 0 + 1)]
    · simp only [hi, ↓reduceIte, add_zero]
  have hflip0 : matVecMul (flip0Mat (d + 1)) (stdBasisVec 0) = fun i => -stdBasisVec 0 i := by
    funext i; rw [matVecMul_flip0Mat]; unfold stdBasisVec
    by_cases hi : i = 0 <;> simp [hi]
  have hwnorm : vecNormSq (houseVecPlus e) = 2 * (1 + e 0) := by
    have he1 : (e 0) ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (e i) ^ 2 = 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin (d + 1) => (e i) ^ 2)
        (Finset.mem_univ (0 : Fin (d + 1)))
      unfold vecNormSq at he_norm; linarith
    unfold vecNormSq
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (houseVecPlus e i) ^ 2 =
        ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (e i) ^ 2 :=
      Finset.sum_congr rfl (fun i hi => by
        rw [hw_eq i]; simp [stdBasisVec, Finset.ne_of_mem_erase hi])
    have hw0 : houseVecPlus e 0 = e 0 + 1 := by rw [hw_eq 0]; simp [stdBasisVec]
    rw [hrest, hw0]; nlinarith
  have hwdot : vecDot (houseVecPlus e) (fun i => -stdBasisVec 0 i) = -(1 + e 0) := by
    unfold vecDot
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)),
        houseVecPlus e i * (-stdBasisVec 0 i) = 0 :=
      Finset.sum_eq_zero (fun i hi => by simp [stdBasisVec, Finset.ne_of_mem_erase hi])
    rw [hrest, add_zero, hw_eq 0]; simp [stdBasisVec]; ring
  have hden_ne : 2 * (1 + e 0) ≠ 0 := by linarith
  have h1e : 1 + e 0 ≠ 0 := by linarith
  funext i
  unfold householderPlus
  rw [matVecMul_mul, hflip0, matVecMul_householderRefl, hwnorm, hwdot, hw_eq i]
  field_simp [hden_ne, h1e]; ring

lemma householderMinus_col0 {d : ℕ} {e : Fin (d + 1) → ℝ}
    (he_norm : vecNormSq e = 1) (he0 : e 0 ≤ (1 / 2 : ℝ)) :
    matVecMul (householderMinus e) (stdBasisVec 0) = e := by
  have hw_eq : ∀ i : Fin (d + 1), houseVecMinus e i = e i - stdBasisVec 0 i := by
    intro i; unfold houseVecMinus stdBasisVec
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte]
      rw [min_eq_right (by linarith : e 0 - 1 ≤ (-1 / 2 : ℝ))]
    · simp only [hi, ↓reduceIte, sub_zero]
  have hwnorm : vecNormSq (houseVecMinus e) = 2 * (1 - e 0) := by
    have he1 : (e 0) ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (e i) ^ 2 = 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin (d + 1) => (e i) ^ 2)
        (Finset.mem_univ (0 : Fin (d + 1)))
      unfold vecNormSq at he_norm; linarith
    unfold vecNormSq
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (houseVecMinus e i) ^ 2 =
        ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (e i) ^ 2 :=
      Finset.sum_congr rfl (fun i hi => by
        rw [hw_eq i]; simp [stdBasisVec, Finset.ne_of_mem_erase hi])
    have hw0 : houseVecMinus e 0 = e 0 - 1 := by rw [hw_eq 0]; simp [stdBasisVec]
    rw [hrest, hw0]; nlinarith
  have hwdot : vecDot (houseVecMinus e) (stdBasisVec 0) = e 0 - 1 := by
    unfold vecDot
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)),
        houseVecMinus e i * stdBasisVec 0 i = 0 :=
      Finset.sum_eq_zero (fun i hi => by simp [stdBasisVec, Finset.ne_of_mem_erase hi])
    rw [hrest, add_zero, hw_eq 0]; simp [stdBasisVec]
  have hden_ne : 2 * (1 - e 0) ≠ 0 := by linarith
  have h1e : 1 - e 0 ≠ 0 := by linarith
  funext i
  unfold householderMinus
  rw [matVecMul_householderRefl, hwnorm, hwdot, hw_eq i]
  field_simp [hden_ne, h1e]; ring

/-- Embedding `ω ∈ ℝ^{d}` into `{0} × ℝ^{d} ⊂ ℝ^{d+1}` (`Fin.cons 0 ω`). -/
def embedZeroHead {d : ℕ} (ω : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons 0 ω

lemma vecNormSq_embedZeroHead {d : ℕ} (ω : Fin d → ℝ) :
    vecNormSq (embedZeroHead ω) = vecNormSq ω := by
  unfold vecNormSq embedZeroHead
  rw [Fin.sum_univ_succ]; simp

lemma vecDot_stdBasisVec0_embedZeroHead {d : ℕ} (ω : Fin d → ℝ) :
    vecDot (stdBasisVec 0) (embedZeroHead ω) = 0 := by
  unfold vecDot stdBasisVec embedZeroHead
  rw [Fin.sum_univ_succ]; simp

lemma continuous_embedZeroHead (d : ℕ) :
    Continuous (embedZeroHead (d := d)) := by
  refine continuous_pi (fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [embedZeroHead]; exact continuous_const
  · simp [embedZeroHead]; exact continuous_apply j

/-- Zero-dimensional sphere points `±1 ∈ UnitSphere 0 ⊂ ℝ^1`. -/
def unitSphere0Point (s : Bool) : UnitSphere 0 :=
  ⟨fun _ => if s then (1 : ℝ) else -1, by
    unfold vecNormSq; rw [Fin.sum_univ_one]; cases s <;> norm_num⟩

/-- Uniform surface-integral functional `anySphereIntegral d` on `UnitSphere d ⊂ ℝ^{d+1}` for all `d : ℕ`. -/
noncomputable def anySphereIntegral : ∀ d : ℕ, SurfaceIntegralFunctional (UnitSphere d)
  | 0 =>
    { int := fun f => (1 / 2 : ℝ) * f.1 (unitSphere0Point true) + (1 / 2 : ℝ) * f.1 (unitSphere0Point false)
      map_add_sub := fun f g => by dsimp; ring
      map_const_mul_sub := fun c f => by dsimp; ring
      nonneg_of_pointwise_sub := fun f hf => by
        have h1 := hf (unitSphere0Point true)
        have h2 := hf (unitSphere0Point false)
        linarith }
  | n + 1 => sphereRiemannianIntegral n

lemma anySphereIntegral_vol_pos (d : ℕ) :
    0 < (anySphereIntegral d).eval (fun _ => (1 : ℝ)) (pcont_const 1) := by
  cases d with
  | zero => change (0 : ℝ) < (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1; norm_num
  | succ n => exact sphereRiemannianIntegral_vol_pos n

lemma anySphereIntegral_orthogonal_inv (d : ℕ)
    {Q : Fin (d + 1) → Fin (d + 1) → ℝ} (hQ : IsOrthogonalMatrix Q)
    (g : UnitSphere d → ℝ) (hg : Continuous g) :
    (anySphereIntegral d).eval
      (fun p => g ⟨matVecMul Q p.1, (hQ p.1).trans p.2⟩)
      (hg.comp (Continuous.subtype_mk
        ((continuous_matVecMul Q).comp (continuous_unitSphere_val d)) _)) =
    (anySphereIntegral d).eval g hg := by
  cases d with
  | zero =>
      have hQ00_sq : (Q 0 0) ^ 2 = 1 := by
        have h1 := hQ (fun _ => (1 : ℝ))
        unfold vecNormSq matVecMul at h1
        rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one] at h1
        nlinarith
      have hact : ∀ b : Bool,
          (⟨matVecMul Q (unitSphere0Point b).1,
            (hQ (unitSphere0Point b).1).trans (unitSphere0Point b).2⟩ : UnitSphere 0) =
          if Q 0 0 = 1 then unitSphere0Point b else unitSphere0Point (!b) := by
        intro b
        rcases sq_eq_one_iff.mp hQ00_sq with hpos | hneg
        · simp only [hpos, ↓reduceIte]
          apply Subtype.ext; funext i; dsimp only
          rw [Fin.fin_one_eq_zero i]
          unfold matVecMul; rw [Fin.sum_univ_one, hpos, one_mul]
        · have hne1 : Q 0 0 ≠ 1 := by linarith
          simp only [hne1, ↓reduceIte]
          apply Subtype.ext; funext i; dsimp only
          rw [Fin.fin_one_eq_zero i]
          unfold matVecMul unitSphere0Point; rw [Fin.sum_univ_one, hneg]
          cases b <;> simp
      change (1 / 2 : ℝ) * g ⟨matVecMul Q (unitSphere0Point true).1, _⟩ +
          (1 / 2 : ℝ) * g ⟨matVecMul Q (unitSphere0Point false).1, _⟩ =
        (1 / 2 : ℝ) * g (unitSphere0Point true) + (1 / 2 : ℝ) * g (unitSphere0Point false)
      rw [hact true, hact false]
      by_cases h1 : Q 0 0 = 1
      · simp [h1]
      · simp [h1]; ring
  | succ n =>
      exact sphereRiemannianIntegral_orthogonal_inv n hQ g hg

theorem SurfaceIntegralFunctional.comm_anySphere {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (d : ℕ)
    {F : Sigma × UnitSphere d → ℝ} (hF : Continuous F) :
    I.eval
      (fun p => (anySphereIntegral d).eval (fun q => F (p, q)) (gcont_slice_left hF p))
      ((anySphereIntegral d).continuous_param hF) =
    (anySphereIntegral d).eval
      (fun q => I.eval (fun p => F (p, q)) (gcont_slice_right hF q))
      (I.continuous_param (F := fun r : UnitSphere d × Sigma => F (r.2, r.1))
        (hF.comp (continuous_snd.prodMk continuous_fst))) := by
  cases d with
  | zero =>
      have hc_t := gcont_slice_right hF (unitSphere0Point true)
      have hc_f := gcont_slice_right hF (unitSphere0Point false)
      refine (I.eval_congr ((anySphereIntegral 0).continuous_param hF)
        (pcont_add (pcont_const_mul (1 / 2 : ℝ) hc_t)
          (pcont_const_mul (1 / 2 : ℝ) hc_f)) (fun _ => rfl)).trans ?_
      rw [I.map_add _ _ (pcont_const_mul _ hc_t) (pcont_const_mul _ hc_f),
        I.map_const_mul _ _ hc_t, I.map_const_mul _ _ hc_f]
      rfl
  | succ n =>
      exact I.comm_sphere n hF

/-- Any orthogonal matrix `R ∈ O(k + 2)` maps `(stdBasisVec 0, embedZeroHead ω)` (`ω ∈ S^k`)
into `StiefelV2 k`. -/
def orthFrameStiefel {k : ℕ} (R : Fin (k + 2) → Fin (k + 2) → ℝ)
    (hR : IsOrthogonalMatrix R) (ω : UnitSphere k) : StiefelV2 k :=
  ⟨(matVecMul R (stdBasisVec 0), matVecMul R (embedZeroHead ω.1)),
   by
    have h0 : vecNormSq (stdBasisVec (0 : Fin (k + 2))) = 1 := by
      unfold vecNormSq stdBasisVec
      rw [Fin.sum_univ_succ]; simp
    refine ⟨(hR _).trans h0, (hR _).trans ((vecNormSq_embedZeroHead ω.1).trans ω.2), ?_⟩
    rw [isOrthogonalMatrix_vecDot hR, vecDot_stdBasisVec0_embedZeroHead]⟩

/-- Continuous partition-of-unity functions `χ_+(t) + χ_-(t) = 1` supported on `[-1/2, ∞)` and `(-∞, 1/2]`. -/
noncomputable def stiefelChiPlus (t : ℝ) : ℝ := (1 / 2 : ℝ) + max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) t)

noncomputable def stiefelChiMinus (t : ℝ) : ℝ := 1 - stiefelChiPlus t

lemma continuous_stiefelChiPlus : Continuous stiefelChiPlus :=
  continuous_const.add (continuous_const.max (continuous_const.min continuous_id))

lemma continuous_stiefelChiMinus : Continuous stiefelChiMinus :=
  continuous_const.sub continuous_stiefelChiPlus

lemma stiefelChi_nonneg_and_sum (t : ℝ) :
    0 ≤ stiefelChiPlus t ∧ 0 ≤ stiefelChiMinus t ∧ stiefelChiPlus t + stiefelChiMinus t = 1 := by
  dsimp [stiefelChiPlus, stiefelChiMinus]
  have h1 : (-1 / 2 : ℝ) ≤ max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) t) := le_max_left _ _
  have h2 : max (-1 / 2 : ℝ) (min (1 / 2 : ℝ) t) ≤ (1 / 2 : ℝ) :=
    max_le (by norm_num) (min_le_left _ _)
  refine ⟨by linarith, by linarith, by ring⟩

lemma stiefelChiPlus_eq_zero_of_le {t : ℝ} (ht : t ≤ (-1 / 2 : ℝ)) : stiefelChiPlus t = 0 := by
  dsimp [stiefelChiPlus]
  have : min (1 / 2 : ℝ) t = t := min_eq_right (by linarith)
  rw [this, max_eq_left ht]; ring

lemma stiefelChiMinus_eq_zero_of_ge {t : ℝ} (ht : (1 / 2 : ℝ) ≤ t) : stiefelChiMinus t = 0 := by
  dsimp [stiefelChiMinus, stiefelChiPlus]
  have : min (1 / 2 : ℝ) t = (1 / 2 : ℝ) := min_eq_left ht
  rw [this, max_eq_right (by norm_num)]; ring

/-- Restriction of any `M ∈ O(d + 1)` fixing `stdBasisVec 0` (`M (stdBasisVec 0) = stdBasisVec 0`)
to an orthogonal matrix `M' ∈ O(d)` on `{0} × ℝ^d`. -/
def subOrthTail {d : ℕ} (M : Fin (d + 1) → Fin (d + 1) → ℝ) (i j : Fin d) : ℝ :=
  M i.succ j.succ

lemma matVecMul_embedZeroHead_of_fix_col0 {d : ℕ}
    {M : Fin (d + 1) → Fin (d + 1) → ℝ} (hM : IsOrthogonalMatrix M)
    (hfix : matVecMul M (stdBasisVec 0) = stdBasisVec 0) :
    IsOrthogonalMatrix (subOrthTail M) ∧
    (∀ y : Fin d → ℝ, matVecMul M (embedZeroHead y) = embedZeroHead (matVecMul (subOrthTail M) y)) := by
  have hrow0 : ∀ j : Fin d, M 0 j.succ = 0 := by
    intro j
    have hdot := isOrthogonalMatrix_vecDot hM (stdBasisVec 0) (stdBasisVec j.succ)
    rw [hfix] at hdot
    have h0ne : (0 : Fin (d + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hr : vecDot (stdBasisVec (0 : Fin (d + 1))) (stdBasisVec j.succ) = 0 := by
      unfold vecDot stdBasisVec; rw [Fin.sum_univ_succ]; simp [h0ne]
    have hl : vecDot (stdBasisVec (0 : Fin (d + 1))) (matVecMul M (stdBasisVec j.succ)) = M 0 j.succ := by
      unfold vecDot
      rw [Fin.sum_univ_succ]
      have htail : ∑ i : Fin d, stdBasisVec (0 : Fin (d + 1)) i.succ *
          matVecMul M (stdBasisVec j.succ) i.succ = 0 :=
        Finset.sum_eq_zero (fun i _ => by simp [stdBasisVec, (Fin.succ_ne_zero i)])
      rw [htail, add_zero]
      have h00 : stdBasisVec (0 : Fin (d + 1)) 0 = 1 := rfl
      rw [h00, one_mul, matVecMul_stdBasis]
    linarith
  have hmap : ∀ y : Fin d → ℝ,
      matVecMul M (embedZeroHead y) = embedZeroHead (matVecMul (subOrthTail M) y) := by
    intro y; funext i
    refine Fin.cases ?_ (fun a => ?_) i
    · unfold matVecMul embedZeroHead
      rw [Fin.sum_univ_succ]; simp [hrow0]
    · unfold matVecMul embedZeroHead subOrthTail
      rw [Fin.sum_univ_succ]; simp
  refine ⟨fun y => ?_, hmap⟩
  have h1 := hM (embedZeroHead y)
  rw [hmap y, vecNormSq_embedZeroHead, vecNormSq_embedZeroHead] at h1
  exact h1

lemma continuous_orthFrameStiefel_plus (k : ℕ) :
    Continuous (fun p : UnitSphere (k + 1) × UnitSphere k =>
      orthFrameStiefel (householderPlus p.1.1) (isOrthogonalMatrix_householderPlus p.1.1) p.2) :=
  Continuous.subtype_mk
    ((continuous_pi (fun i => continuous_finsetSum Finset.univ (fun j _ =>
      ((continuous_householderPlus i j).comp ((continuous_unitSphere_val (k + 1)).comp continuous_fst)).mul
        continuous_const))).prodMk
     (continuous_pi (fun i => continuous_finsetSum Finset.univ (fun j _ =>
      ((continuous_householderPlus i j).comp ((continuous_unitSphere_val (k + 1)).comp continuous_fst)).mul
        ((continuous_apply j).comp ((continuous_embedZeroHead (k + 1)).comp
          ((continuous_unitSphere_val k).comp continuous_snd))))))) _

lemma continuous_orthFrameStiefel_minus (k : ℕ) :
    Continuous (fun p : UnitSphere (k + 1) × UnitSphere k =>
      orthFrameStiefel (householderMinus p.1.1) (isOrthogonalMatrix_householderMinus p.1.1) p.2) :=
  Continuous.subtype_mk
    ((continuous_pi (fun i => continuous_finsetSum Finset.univ (fun j _ =>
      ((continuous_householderMinus i j).comp ((continuous_unitSphere_val (k + 1)).comp continuous_fst)).mul
        continuous_const))).prodMk
     (continuous_pi (fun i => continuous_finsetSum Finset.univ (fun j _ =>
      ((continuous_householderMinus i j).comp ((continuous_unitSphere_val (k + 1)).comp continuous_fst)).mul
        ((continuous_apply j).comp ((continuous_embedZeroHead (k + 1)).comp
          ((continuous_unitSphere_val k).comp continuous_snd))))))) _

/-- Two-chart Stiefel fiber integral over `e_2 ∈ S^k ∩ e_1^⊥` (`e_1 ∈ S^{k+1}`). -/
noncomputable def stiefelFiberEval (k : ℕ)
    (f : StiefelV2 k → ℝ) (hf : Continuous f) (e : UnitSphere (k + 1)) : ℝ :=
  stiefelChiPlus (e.1 0) *
    (anySphereIntegral k).eval
      (fun ω => f (orthFrameStiefel (householderPlus e.1) (isOrthogonalMatrix_householderPlus e.1) ω))
      (gcont_slice_left (hf.comp (continuous_orthFrameStiefel_plus k)) e) +
  stiefelChiMinus (e.1 0) *
    (anySphereIntegral k).eval
      (fun ω => f (orthFrameStiefel (householderMinus e.1) (isOrthogonalMatrix_householderMinus e.1) ω))
      (gcont_slice_left (hf.comp (continuous_orthFrameStiefel_minus k)) e)

lemma continuous_stiefelFiberEval (k : ℕ) (f : StiefelV2 k → ℝ) (hf : Continuous f) :
    Continuous (stiefelFiberEval k f hf) :=
  pcont_add
    (pcont_mul (continuous_stiefelChiPlus.comp (continuous_unitSphere_coord (k + 1) 0))
      ((anySphereIntegral k).continuous_param (hf.comp (continuous_orthFrameStiefel_plus k))))
    (pcont_mul (continuous_stiefelChiMinus.comp (continuous_unitSphere_coord (k + 1) 0))
      ((anySphereIntegral k).continuous_param (hf.comp (continuous_orthFrameStiefel_minus k))))

/-- **Chart-Independent Fiber Identity**: for EVERY `e ∈ S^{k+1}` and EVERY `R ∈ O(k + 2)` sending
`stdBasisVec 0 ↦ e`, `stiefelFiberEval k f hf e` equals `∫_{ω ∈ S^k} f(e, R(0, ω)) dσ_k(ω)`. -/
theorem stiefelFiberEval_eq_of_orth (k : ℕ)
    (f : StiefelV2 k → ℝ) (hf : Continuous f) (e : UnitSphere (k + 1))
    {R : Fin (k + 2) → Fin (k + 2) → ℝ} (hR : IsOrthogonalMatrix R)
    (hR0 : matVecMul R (stdBasisVec 0) = e.1) :
    stiefelFiberEval k f hf e =
      (anySphereIntegral k).eval
        (fun ω => f (orthFrameStiefel R hR ω))
        (hf.comp (Continuous.subtype_mk
          (continuous_const.prodMk ((continuous_matVecMul R).comp
            ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))) _)) := by
  have hsame : ∀ (H : Fin (k + 2) → Fin (k + 2) → ℝ) (hH : IsOrthogonalMatrix H),
      matVecMul H (stdBasisVec 0) = e.1 →
      ∀ hcH : Continuous (fun ω : UnitSphere k => f (orthFrameStiefel H hH ω)),
      (anySphereIntegral k).eval (fun ω => f (orthFrameStiefel H hH ω)) hcH =
      (anySphereIntegral k).eval (fun ω => f (orthFrameStiefel R hR ω))
        (hf.comp (Continuous.subtype_mk
          (continuous_const.prodMk ((continuous_matVecMul R).comp
            ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))) _)) := by
    intro H hH hH0 hcH
    let M := matMul (matTranspose R) H
    have hM : IsOrthogonalMatrix M :=
      isOrthogonalMatrix_matMul (isOrthogonalMatrix_transpose hR) hH
    have hM0 : matVecMul M (stdBasisVec 0) = stdBasisVec 0 := by
      dsimp [M]; rw [matVecMul_mul, hH0, ← hR0]
      exact isOrthogonalMatrix_transpose_left_inv hR _
    obtain ⟨hM_tail, hM_map⟩ := matVecMul_embedZeroHead_of_fix_col0 hM hM0
    have hHM : ∀ ω : UnitSphere k,
        orthFrameStiefel H hH ω =
          orthFrameStiefel R hR ⟨matVecMul (subOrthTail M) ω.1, (hM_tail ω.1).trans ω.2⟩ := by
      intro ω; apply Subtype.ext; ext i
      · change (matVecMul H (stdBasisVec 0)) i = (matVecMul R (stdBasisVec 0)) i
        rw [hH0, hR0]
      · change (matVecMul H (embedZeroHead ω.1)) i =
          (matVecMul R (embedZeroHead (matVecMul (subOrthTail M) ω.1))) i
        rw [← hM_map ω.1]; dsimp [M]
        rw [matVecMul_mul, isOrthogonalMatrix_transpose_right_inv hR]
    let gR : UnitSphere k → ℝ := fun ω => f (orthFrameStiefel R hR ω)
    have hgR : Continuous gR :=
      hf.comp (Continuous.subtype_mk
        (continuous_const.prodMk ((continuous_matVecMul R).comp
          ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))) _)
    rw [← anySphereIntegral_orthogonal_inv k hM_tail gR hgR]
    exact (anySphereIntegral k).eval_congr _ _ (fun ω => by dsimp [gR]; rw [hHM ω])
  let hcR : Continuous (fun ω : UnitSphere k => f (orthFrameStiefel R hR ω)) :=
    hf.comp (Continuous.subtype_mk
      (continuous_const.prodMk ((continuous_matVecMul R).comp
        ((continuous_embedZeroHead (k + 1)).comp (continuous_unitSphere_val k)))) _)
  unfold stiefelFiberEval
  obtain ⟨_, _, hchi_sum⟩ := stiefelChi_nonneg_and_sum (e.1 0)
  have h1 : stiefelChiPlus (e.1 0) *
      (anySphereIntegral k).eval
        (fun ω => f (orthFrameStiefel (householderPlus e.1) (isOrthogonalMatrix_householderPlus e.1) ω))
        (gcont_slice_left (hf.comp (continuous_orthFrameStiefel_plus k)) e) =
      stiefelChiPlus (e.1 0) *
      (anySphereIntegral k).eval (fun ω => f (orthFrameStiefel R hR ω)) hcR := by
    rcases lt_or_ge (e.1 0) (-1 / 2 : ℝ) with hlt | hge
    · rw [stiefelChiPlus_eq_zero_of_le (le_of_lt hlt), zero_mul, zero_mul]
    · rw [hsame (householderPlus e.1) (isOrthogonalMatrix_householderPlus e.1)
        (householderPlus_col0 e.2 hge)]
  have h2 : stiefelChiMinus (e.1 0) *
      (anySphereIntegral k).eval
        (fun ω => f (orthFrameStiefel (householderMinus e.1) (isOrthogonalMatrix_householderMinus e.1) ω))
        (gcont_slice_left (hf.comp (continuous_orthFrameStiefel_minus k)) e) =
      stiefelChiMinus (e.1 0) *
      (anySphereIntegral k).eval (fun ω => f (orthFrameStiefel R hR ω)) hcR := by
    rcases lt_or_ge (1 / 2 : ℝ) (e.1 0) with hgt | hle
    · rw [stiefelChiMinus_eq_zero_of_ge (le_of_lt hgt), zero_mul, zero_mul]
    · rw [hsame (householderMinus e.1) (isOrthogonalMatrix_householderMinus e.1)
        (householderMinus_col0 e.2 hle)]
  rw [h1, h2, ← add_mul, hchi_sum, one_mul]

/-- **Singularity-Free Riemannian Surface-Integral Functional on `StiefelV2 k = V_2(ℝ^{k+2})`**:
`∫_{e_1 ∈ S^{k+1}} (∫_{e_2 ∈ S^k ∩ e_1^⊥} f(e_1, e_2) dσ_k(e_2)) dσ_{k+1}(e_1)`. -/
noncomputable def stiefelV2Integral (k : ℕ) :
    SurfaceIntegralFunctional (StiefelV2 k) where
  int := fun f =>
    (sphereRiemannianIntegral k).eval (stiefelFiberEval k f.1 f.2)
      (continuous_stiefelFiberEval k f.1 f.2)
  map_add_sub := fun f g => by
    have hcf := continuous_stiefelFiberEval k f.1 f.2
    have hcg := continuous_stiefelFiberEval k g.1 g.2
    have hpt : ∀ e : UnitSphere (k + 1),
        stiefelFiberEval k (fun p => f.1 p + g.1 p) (f.2.add g.2) e =
          stiefelFiberEval k f.1 f.2 e + stiefelFiberEval k g.1 g.2 e := by
      intro e
      rcases le_or_gt (e.1 0) 0 with he0 | he0
      · have hR0 := householderMinus_col0 e.2 (by linarith)
        have hR := isOrthogonalMatrix_householderMinus e.1
        rw [stiefelFiberEval_eq_of_orth k _ _ e hR hR0,
          stiefelFiberEval_eq_of_orth k f.1 f.2 e hR hR0,
          stiefelFiberEval_eq_of_orth k g.1 g.2 e hR hR0]
        exact (anySphereIntegral k).map_add _ _ _ _
      · have hR0 := householderPlus_col0 e.2 (by linarith)
        have hR := isOrthogonalMatrix_householderPlus e.1
        rw [stiefelFiberEval_eq_of_orth k _ _ e hR hR0,
          stiefelFiberEval_eq_of_orth k f.1 f.2 e hR hR0,
          stiefelFiberEval_eq_of_orth k g.1 g.2 e hR hR0]
        exact (anySphereIntegral k).map_add _ _ _ _
    rw [(sphereRiemannianIntegral k).eval_congr _ (pcont_add hcf hcg) hpt,
      (sphereRiemannianIntegral k).map_add _ _ hcf hcg]
  map_const_mul_sub := fun c f => by
    have hcf := continuous_stiefelFiberEval k f.1 f.2
    have hpt : ∀ e : UnitSphere (k + 1),
        stiefelFiberEval k (fun p => c * f.1 p) (continuous_const.mul f.2) e =
          c * stiefelFiberEval k f.1 f.2 e := by
      intro e
      rcases le_or_gt (e.1 0) 0 with he0 | he0
      · have hR0 := householderMinus_col0 e.2 (by linarith)
        have hR := isOrthogonalMatrix_householderMinus e.1
        rw [stiefelFiberEval_eq_of_orth k _ _ e hR hR0,
          stiefelFiberEval_eq_of_orth k f.1 f.2 e hR hR0]
        exact (anySphereIntegral k).map_const_mul c _ _
      · have hR0 := householderPlus_col0 e.2 (by linarith)
        have hR := isOrthogonalMatrix_householderPlus e.1
        rw [stiefelFiberEval_eq_of_orth k _ _ e hR hR0,
          stiefelFiberEval_eq_of_orth k f.1 f.2 e hR hR0]
        exact (anySphereIntegral k).map_const_mul c _ _
    rw [(sphereRiemannianIntegral k).eval_congr _ (pcont_const_mul c hcf) hpt,
      (sphereRiemannianIntegral k).map_const_mul c _ hcf]
  nonneg_of_pointwise_sub := fun f hf => by
    refine (sphereRiemannianIntegral k).nonneg_of_pointwise _ _ (fun e => ?_)
    obtain ⟨hcp, hcm, _⟩ := stiefelChi_nonneg_and_sum (e.1 0)
    unfold stiefelFiberEval
    exact add_nonneg
      (mul_nonneg hcp ((anySphereIntegral k).nonneg_of_pointwise _ _ (fun _ => hf _)))
      (mul_nonneg hcm ((anySphereIntegral k).nonneg_of_pointwise _ _ (fun _ => hf _)))

lemma stiefelV2Integral_vol_eq (k : ℕ) :
    (stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) =
      (sphereRiemannianIntegral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) *
        (anySphereIntegral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) := by
  change (sphereRiemannianIntegral k).eval
    (stiefelFiberEval k (fun _ => (1 : ℝ)) (pcont_const 1)) _ = _
  have hpt : ∀ e : UnitSphere (k + 1),
      stiefelFiberEval k (fun _ => (1 : ℝ)) (pcont_const 1) e =
        (anySphereIntegral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) := by
    intro e
    rcases le_or_gt (e.1 0) 0 with he0 | he0
    · exact stiefelFiberEval_eq_of_orth k _ _ e
        (isOrthogonalMatrix_householderMinus e.1) (householderMinus_col0 e.2 (by linarith))
    · exact stiefelFiberEval_eq_of_orth k _ _ e
        (isOrthogonalMatrix_householderPlus e.1) (householderPlus_col0 e.2 (by linarith))
  rw [(sphereRiemannianIntegral k).eval_congr _
      (pcont_const ((anySphereIntegral k).eval (fun _ => (1 : ℝ)) (pcont_const 1))) hpt,
    (sphereRiemannianIntegral k).eval_const]
  ring

theorem stiefelV2Integral_vol_pos (k : ℕ) :
    0 < (stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) := by
  rw [stiefelV2Integral_vol_eq]
  exact mul_pos (sphereRiemannianIntegral_vol_pos k) (anySphereIntegral_vol_pos k)

lemma continuous_stiefelLeftAct {k : ℕ} (Q : Fin (k + 2) → Fin (k + 2) → ℝ)
    (hQ : IsOrthogonalMatrix Q) :
    Continuous (stiefelLeftAct Q hQ) :=
  Continuous.subtype_mk
    (((continuous_matVecMul Q).comp (continuous_fst.comp continuous_subtype_val)).prodMk
     ((continuous_matVecMul Q).comp (continuous_snd.comp continuous_subtype_val))) _

/-- **Left `O(k + 2)` Invariance of `stiefelV2Integral k`**. -/
theorem stiefelV2Integral_left_orth_inv (k : ℕ)
    {Q : Fin (k + 2) → Fin (k + 2) → ℝ} (hQ : IsOrthogonalMatrix Q)
    (f : StiefelV2 k → ℝ) (hf : Continuous f) :
    (stiefelV2Integral k).eval (fun p => f (stiefelLeftAct Q hQ p))
      (hf.comp (continuous_stiefelLeftAct Q hQ)) =
    (stiefelV2Integral k).eval f hf := by
  let fQ : StiefelV2 k → ℝ := fun p => f (stiefelLeftAct Q hQ p)
  have hfQ : Continuous fQ := hf.comp (continuous_stiefelLeftAct Q hQ)
  have hfib_eq : ∀ e : UnitSphere (k + 1),
      stiefelFiberEval k fQ hfQ e =
        stiefelFiberEval k f hf ⟨matVecMul Q e.1, (hQ e.1).trans e.2⟩ := by
    intro e
    have hstep : ∀ (R : Fin (k + 2) → Fin (k + 2) → ℝ) (hR : IsOrthogonalMatrix R),
        matVecMul R (stdBasisVec 0) = e.1 →
        stiefelFiberEval k fQ hfQ e =
          stiefelFiberEval k f hf ⟨matVecMul Q e.1, (hQ e.1).trans e.2⟩ := by
      intro R hR hR0
      have hQR : IsOrthogonalMatrix (matMul Q R) := isOrthogonalMatrix_matMul hQ hR
      have hQR0 : matVecMul (matMul Q R) (stdBasisVec 0) = matVecMul Q e.1 := by
        rw [matVecMul_mul, hR0]
      rw [stiefelFiberEval_eq_of_orth k fQ hfQ e hR hR0,
        stiefelFiberEval_eq_of_orth k f hf ⟨matVecMul Q e.1, (hQ e.1).trans e.2⟩ hQR hQR0]
      refine (anySphereIntegral k).eval_congr _ _ (fun ω => ?_)
      dsimp [fQ, stiefelLeftAct, orthFrameStiefel]
      congr 1; apply Subtype.ext; simp [matVecMul_mul]
    rcases le_or_gt (e.1 0) 0 with he0 | he0
    · exact hstep (householderMinus e.1) (isOrthogonalMatrix_householderMinus e.1)
        (householderMinus_col0 e.2 (by linarith))
    · exact hstep (householderPlus e.1) (isOrthogonalMatrix_householderPlus e.1)
        (householderPlus_col0 e.2 (by linarith))
  change (sphereRiemannianIntegral k).eval (stiefelFiberEval k fQ hfQ) _ =
    (sphereRiemannianIntegral k).eval (stiefelFiberEval k f hf) _
  rw [← sphereRiemannianIntegral_orthogonal_inv k hQ (stiefelFiberEval k f hf)
    (continuous_stiefelFiberEval k f hf)]
  exact (sphereRiemannianIntegral k).eval_congr _ _ hfib_eq

/-- **Fubini Commutation Between Any `SurfaceIntegralFunctional Sigma` and `stiefelV2Integral k`**. -/
theorem SurfaceIntegralFunctional.comm_stiefelV2 {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (k : ℕ)
    {F : Sigma × StiefelV2 k → ℝ} (hF : Continuous F) :
    I.eval
      (fun s => (stiefelV2Integral k).eval (fun p => F (s, p)) (gcont_slice_left hF s))
      ((stiefelV2Integral k).continuous_param hF) =
    (stiefelV2Integral k).eval
      (fun p => I.eval (fun s => F (s, p)) (gcont_slice_right hF p))
      (I.continuous_param (F := fun r : StiefelV2 k × Sigma => F (r.2, r.1))
        (hF.comp (continuous_snd.prodMk continuous_fst))) := by
  let Fib : Sigma × UnitSphere (k + 1) → ℝ := fun r =>
    stiefelFiberEval k (fun p => F (r.1, p)) (gcont_slice_left hF r.1) r.2
  have hcPlus : Continuous (fun q : (Sigma × UnitSphere (k + 1)) × UnitSphere k =>
      F (q.1.1, orthFrameStiefel (householderPlus q.1.2.1) (isOrthogonalMatrix_householderPlus q.1.2.1) q.2)) :=
    hF.comp ((continuous_fst.comp continuous_fst).prodMk (Continuous.subtype_mk
      ((continuous_pi (fun i => continuous_finsetSum Finset.univ (fun j _ =>
        ((continuous_householderPlus i j).comp ((continuous_unitSphere_val (k + 1)).comp
          (continuous_snd.comp continuous_fst))).mul continuous_const))).prodMk
       (continuous_pi (fun i => continuous_finsetSum Finset.univ (fun j _ =>
        ((continuous_householderPlus i j).comp ((continuous_unitSphere_val (k + 1)).comp
          (continuous_snd.comp continuous_fst))).mul
          ((continuous_apply j).comp ((continuous_embedZeroHead (k + 1)).comp
            ((continuous_unitSphere_val k).comp continuous_snd))))))) _))
  have hcMinus : Continuous (fun q : (Sigma × UnitSphere (k + 1)) × UnitSphere k =>
      F (q.1.1, orthFrameStiefel (householderMinus q.1.2.1) (isOrthogonalMatrix_householderMinus q.1.2.1) q.2)) :=
    hF.comp ((continuous_fst.comp continuous_fst).prodMk (Continuous.subtype_mk
      ((continuous_pi (fun i => continuous_finsetSum Finset.univ (fun j _ =>
        ((continuous_householderMinus i j).comp ((continuous_unitSphere_val (k + 1)).comp
          (continuous_snd.comp continuous_fst))).mul continuous_const))).prodMk
       (continuous_pi (fun i => continuous_finsetSum Finset.univ (fun j _ =>
        ((continuous_householderMinus i j).comp ((continuous_unitSphere_val (k + 1)).comp
          (continuous_snd.comp continuous_fst))).mul
          ((continuous_apply j).comp ((continuous_embedZeroHead (k + 1)).comp
            ((continuous_unitSphere_val k).comp continuous_snd))))))) _))
  have hFib_c : Continuous Fib :=
    pcont_add
      (pcont_mul (continuous_stiefelChiPlus.comp ((continuous_unitSphere_coord (k + 1) 0).comp continuous_snd))
        ((anySphereIntegral k).continuous_param hcPlus))
      (pcont_mul (continuous_stiefelChiMinus.comp ((continuous_unitSphere_coord (k + 1) 0).comp continuous_snd))
        ((anySphereIntegral k).continuous_param hcMinus))
  have h1 := I.comm_sphere k hFib_c
  refine (I.eval_congr _ _ (fun _ => rfl)).trans (h1.trans ?_)
  refine (sphereRiemannianIntegral k).eval_congr _ _ (fun e => ?_)
  let FP : Sigma × UnitSphere k → ℝ := fun r =>
    F (r.1, orthFrameStiefel (householderPlus e.1) (isOrthogonalMatrix_householderPlus e.1) r.2)
  let FM : Sigma × UnitSphere k → ℝ := fun r =>
    F (r.1, orthFrameStiefel (householderMinus e.1) (isOrthogonalMatrix_householderMinus e.1) r.2)
  have hFP : Continuous FP :=
    hF.comp (continuous_fst.prodMk (Continuous.subtype_mk
      (continuous_const.prodMk ((continuous_matVecMul (householderPlus e.1)).comp
        ((continuous_embedZeroHead (k + 1)).comp ((continuous_unitSphere_val k).comp continuous_snd)))) _))
  have hFM : Continuous FM :=
    hF.comp (continuous_fst.prodMk (Continuous.subtype_mk
      (continuous_const.prodMk ((continuous_matVecMul (householderMinus e.1)).comp
        ((continuous_embedZeroHead (k + 1)).comp ((continuous_unitSphere_val k).comp continuous_snd)))) _))
  have hIP_c := (anySphereIntegral k).continuous_param hFP
  have hIM_c := (anySphereIntegral k).continuous_param hFM
  have hpt_s : ∀ s : Sigma,
      Fib (s, e) =
        stiefelChiPlus (e.1 0) *
          (anySphereIntegral k).eval (fun ω => FP (s, ω)) (gcont_slice_left hFP s) +
        stiefelChiMinus (e.1 0) *
          (anySphereIntegral k).eval (fun ω => FM (s, ω)) (gcont_slice_left hFM s) :=
    fun _ => rfl
  rw [I.eval_congr _ (pcont_add (pcont_const_mul _ hIP_c) (pcont_const_mul _ hIM_c)) hpt_s,
    I.map_add _ _ (pcont_const_mul _ hIP_c) (pcont_const_mul _ hIM_c),
    I.map_const_mul _ _ hIP_c, I.map_const_mul _ _ hIM_c,
    I.comm_anySphere k hFP, I.comm_anySphere k hFM]
  rfl

/-- Block-diagonal extension `diag(1, M') ∈ ℝ^{(d+1)×(d+1)}` of `M' ∈ ℝ^{d×d}`. -/
def blockDiag1 {d : ℕ} (M' : Fin d → Fin d → ℝ) : Fin (d + 1) → Fin (d + 1) → ℝ :=
  Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0)) (fun i => Fin.cases 0 (fun j => M' i j))

lemma matVecMul_blockDiag1_col0 {d : ℕ} (M' : Fin d → Fin d → ℝ) :
    matVecMul (blockDiag1 M') (stdBasisVec 0) = stdBasisVec 0 := by
  funext i; unfold matVecMul blockDiag1 stdBasisVec
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) i <;> simp

lemma matVecMul_blockDiag1_embedZeroHead {d : ℕ} (M' : Fin d → Fin d → ℝ) (y : Fin d → ℝ) :
    matVecMul (blockDiag1 M') (embedZeroHead y) = embedZeroHead (matVecMul M' y) := by
  funext i; unfold matVecMul blockDiag1 embedZeroHead
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) i <;> simp

lemma isOrthogonalMatrix_blockDiag1 {d : ℕ} {M' : Fin d → Fin d → ℝ}
    (hM' : IsOrthogonalMatrix M') :
    IsOrthogonalMatrix (blockDiag1 M') := by
  intro y
  have hy_split : ∀ i : Fin (d + 1),
      matVecMul (blockDiag1 M') y i =
        Fin.cases (y 0) (fun a => matVecMul M' (fun b => y b.succ) a) i := by
    intro i; unfold matVecMul blockDiag1
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun a => ?_) i <;> simp
  unfold vecNormSq
  simp_rw [hy_split]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  have h1 := hM' (fun a => y a.succ)
  unfold vecNormSq at h1
  rw [h1]

lemma eq_blockDiag1_subOrthTail {d : ℕ} {M : Fin (d + 1) → Fin (d + 1) → ℝ}
    (hM : IsOrthogonalMatrix M) (hfix : matVecMul M (stdBasisVec 0) = stdBasisVec 0) :
    M = blockDiag1 (subOrthTail M) := by
  obtain ⟨_, hmap⟩ := matVecMul_embedZeroHead_of_fix_col0 hM hfix
  funext i j
  refine Fin.cases ?_ (fun b => ?_) j
  · have hi := congrFun hfix i
    rw [matVecMul_stdBasis] at hi
    rw [hi]
    refine Fin.cases ?_ (fun a => ?_) i <;> simp [blockDiag1, stdBasisVec]
  · have hb_eq : stdBasisVec b.succ = embedZeroHead (stdBasisVec b) := by
      funext r; refine Fin.cases ?_ (fun a => ?_) r
      · simp [stdBasisVec, embedZeroHead, (Fin.succ_ne_zero b).symm]
      · simp [stdBasisVec, embedZeroHead]
    have hi := congrFun (hmap (stdBasisVec b)) i
    rw [← hb_eq, matVecMul_stdBasis] at hi
    rw [hi]
    refine Fin.cases ?_ (fun a => ?_) i
    · simp [blockDiag1, embedZeroHead]
    · simp [blockDiag1, embedZeroHead, matVecMul_stdBasis, subOrthTail]

lemma blockDiag1_matMul {d : ℕ} (A B : Fin d → Fin d → ℝ) :
    matMul (blockDiag1 A) (blockDiag1 B) = blockDiag1 (matMul A B) := by
  funext i j
  unfold matMul blockDiag1
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp

/-- Compact recursive parameter space `HaarParam m` covering `O(m + 1)`. -/
abbrev HaarParam : ℕ → Type
  | 0 => UnitSphere 0
  | m + 1 => Bool × UnitSphere (m + 1) × HaarParam m

instance haarParamTopologicalSpace : ∀ m : ℕ, TopologicalSpace (HaarParam m)
  | 0 => inferInstanceAs (TopologicalSpace (UnitSphere 0))
  | m + 1 =>
      letI : TopologicalSpace (HaarParam m) := haarParamTopologicalSpace m
      inferInstanceAs (TopologicalSpace (Bool × UnitSphere (m + 1) × HaarParam m))

instance haarParamCompactSpace : ∀ m : ℕ, CompactSpace (HaarParam m)
  | 0 => inferInstanceAs (CompactSpace (UnitSphere 0))
  | m + 1 =>
      letI : TopologicalSpace (HaarParam m) := haarParamTopologicalSpace m
      letI : CompactSpace (HaarParam m) := haarParamCompactSpace m
      inferInstanceAs (CompactSpace (Bool × UnitSphere (m + 1) × HaarParam m))

/-- Continuous orthogonal-matrix family `haarMat m : HaarParam m → O(m + 1)`. -/
noncomputable def haarMat : ∀ m : ℕ, HaarParam m → Fin (m + 1) → Fin (m + 1) → ℝ
  | 0 => fun u _ _ => u.1 0
  | m + 1 => fun p =>
      matMul (if p.1 then householderPlus p.2.1.1 else householderMinus p.2.1.1)
        (blockDiag1 (haarMat m p.2.2))

lemma isOrthogonalMatrix_haarMat : ∀ (m : ℕ) (ξ : HaarParam m), IsOrthogonalMatrix (haarMat m ξ)
  | 0, u => fun y => by
      have hu : (u.1 0) ^ 2 = 1 := by
        have h := u.2; unfold vecNormSq at h; rwa [Fin.sum_univ_one] at h
      unfold vecNormSq matVecMul haarMat
      rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      nlinarith
  | m + 1, (b, e, ξ) => by
      dsimp [haarMat]
      refine isOrthogonalMatrix_matMul ?_ (isOrthogonalMatrix_blockDiag1 (isOrthogonalMatrix_haarMat m ξ))
      cases b
      · exact isOrthogonalMatrix_householderMinus e.1
      · exact isOrthogonalMatrix_householderPlus e.1

lemma continuous_haarMat : ∀ (m : ℕ) (i j : Fin (m + 1)),
    Continuous (fun ξ : HaarParam m => haarMat m ξ i j)
  | 0, _, _ => (continuous_apply 0).comp (continuous_unitSphere_val 0)
  | m + 1, i, j => by
      have hH : ∀ k : Fin (m + 2),
          Continuous (fun p : Bool × UnitSphere (m + 1) × HaarParam m =>
            (if p.1 then householderPlus p.2.1.1 else householderMinus p.2.1.1) i k) := by
        intro k
        rw [continuous_prod_of_discrete_left]
        intro b; cases b
        · exact (continuous_householderMinus i k).comp
            ((continuous_unitSphere_val (m + 1)).comp continuous_fst)
        · exact (continuous_householderPlus i k).comp
            ((continuous_unitSphere_val (m + 1)).comp continuous_fst)
      have hB : ∀ k : Fin (m + 2),
          Continuous (fun p : Bool × UnitSphere (m + 1) × HaarParam m =>
            blockDiag1 (haarMat m p.2.2) k j) := by
        intro k
        refine Fin.cases ?_ (fun a => ?_) k
        · refine Fin.cases ?_ (fun _ => ?_) j <;> exact continuous_const
        · refine Fin.cases ?_ (fun b => ?_) j
          · exact continuous_const
          · exact (continuous_haarMat m a b).comp (continuous_snd.comp continuous_snd)
      exact continuous_finsetSum Finset.univ (fun k _ => (hH k).mul (hB k))

lemma continuous_haarMat_pi (m : ℕ) :
    Continuous (haarMat m) :=
  continuous_pi (fun i => continuous_pi (fun j => continuous_haarMat m i j))

/-- Step construction of `haarParamIntegral (m + 1)` from `I : SurfaceIntegralFunctional (HaarParam m)`. -/
noncomputable def haarFiberStep (m : ℕ) (I : SurfaceIntegralFunctional (HaarParam m))
    (f : (Bool × UnitSphere (m + 1) × HaarParam m) → ℝ) (hf : Continuous f)
    (e : UnitSphere (m + 1)) : ℝ :=
  stiefelChiPlus (e.1 0) *
    I.eval (fun ξ => f (true, e, ξ))
      (gcont_slice_left (hf.comp (continuous_const.prodMk continuous_id)) e) +
  stiefelChiMinus (e.1 0) *
    I.eval (fun ξ => f (false, e, ξ))
      (gcont_slice_left (hf.comp (continuous_const.prodMk continuous_id)) e)

lemma continuous_haarFiberStep (m : ℕ) (I : SurfaceIntegralFunctional (HaarParam m))
    (f : (Bool × UnitSphere (m + 1) × HaarParam m) → ℝ) (hf : Continuous f) :
    Continuous (haarFiberStep m I f hf) :=
  pcont_add
    (pcont_mul (continuous_stiefelChiPlus.comp (continuous_unitSphere_coord (m + 1) 0))
      (I.continuous_param (hf.comp (continuous_const.prodMk continuous_id))))
    (pcont_mul (continuous_stiefelChiMinus.comp (continuous_unitSphere_coord (m + 1) 0))
      (I.continuous_param (hf.comp (continuous_const.prodMk continuous_id))))

/-- Recursive `O(m + 1)` Haar parameter integral `haarParamIntegral m : SurfaceIntegralFunctional (HaarParam m)`. -/
noncomputable def haarParamIntegral : ∀ m : ℕ, SurfaceIntegralFunctional (HaarParam m)
  | 0 => anySphereIntegral 0
  | m + 1 =>
    let I := haarParamIntegral m
    { int := fun f =>
        (sphereRiemannianIntegral m).eval (haarFiberStep m I f.1 f.2)
          (continuous_haarFiberStep m I f.1 f.2)
      map_add_sub := fun f g => by
        have hcf := continuous_haarFiberStep m I f.1 f.2
        have hcg := continuous_haarFiberStep m I g.1 g.2
        have hpt : ∀ e : UnitSphere (m + 1),
            haarFiberStep m I (fun p => f.1 p + g.1 p) (f.2.add g.2) e =
              haarFiberStep m I f.1 f.2 e + haarFiberStep m I g.1 g.2 e := by
          intro e; unfold haarFiberStep
          have hT :
              I.eval (fun ξ => (fun p => f.1 p + g.1 p) (true, e, ξ))
                (gcont_slice_left ((f.2.add g.2).comp (continuous_const.prodMk continuous_id)) e) =
              I.eval (fun ξ => f.1 (true, e, ξ))
                (gcont_slice_left (f.2.comp (continuous_const.prodMk continuous_id)) e) +
              I.eval (fun ξ => g.1 (true, e, ξ))
                (gcont_slice_left (g.2.comp (continuous_const.prodMk continuous_id)) e) := by
            refine (I.eval_congr _
              (pcont_add (gcont_slice_left (f.2.comp (continuous_const.prodMk continuous_id)) e)
                (gcont_slice_left (g.2.comp (continuous_const.prodMk continuous_id)) e))
              (fun _ => rfl)).trans ?_
            exact I.map_add _ _ _ _
          have hF :
              I.eval (fun ξ => (fun p => f.1 p + g.1 p) (false, e, ξ))
                (gcont_slice_left ((f.2.add g.2).comp (continuous_const.prodMk continuous_id)) e) =
              I.eval (fun ξ => f.1 (false, e, ξ))
                (gcont_slice_left (f.2.comp (continuous_const.prodMk continuous_id)) e) +
              I.eval (fun ξ => g.1 (false, e, ξ))
                (gcont_slice_left (g.2.comp (continuous_const.prodMk continuous_id)) e) := by
            refine (I.eval_congr _
              (pcont_add (gcont_slice_left (f.2.comp (continuous_const.prodMk continuous_id)) e)
                (gcont_slice_left (g.2.comp (continuous_const.prodMk continuous_id)) e))
              (fun _ => rfl)).trans ?_
            exact I.map_add _ _ _ _
          rw [hT, hF]; ring
        rw [(sphereRiemannianIntegral m).eval_congr _ (pcont_add hcf hcg) hpt,
          (sphereRiemannianIntegral m).map_add _ _ hcf hcg]
      map_const_mul_sub := fun c f => by
        have hcf := continuous_haarFiberStep m I f.1 f.2
        have hpt : ∀ e : UnitSphere (m + 1),
            haarFiberStep m I (fun p => c * f.1 p) (continuous_const.mul f.2) e =
              c * haarFiberStep m I f.1 f.2 e := by
          intro e; unfold haarFiberStep
          have hT :
              I.eval (fun ξ => (fun p => c * f.1 p) (true, e, ξ))
                (gcont_slice_left ((continuous_const.mul f.2).comp (continuous_const.prodMk continuous_id)) e) =
              c * I.eval (fun ξ => f.1 (true, e, ξ))
                (gcont_slice_left (f.2.comp (continuous_const.prodMk continuous_id)) e) := by
            refine (I.eval_congr _
              (pcont_const_mul c (gcont_slice_left (f.2.comp (continuous_const.prodMk continuous_id)) e))
              (fun _ => rfl)).trans ?_
            exact I.map_const_mul c _ _
          have hF :
              I.eval (fun ξ => (fun p => c * f.1 p) (false, e, ξ))
                (gcont_slice_left ((continuous_const.mul f.2).comp (continuous_const.prodMk continuous_id)) e) =
              c * I.eval (fun ξ => f.1 (false, e, ξ))
                (gcont_slice_left (f.2.comp (continuous_const.prodMk continuous_id)) e) := by
            refine (I.eval_congr _
              (pcont_const_mul c (gcont_slice_left (f.2.comp (continuous_const.prodMk continuous_id)) e))
              (fun _ => rfl)).trans ?_
            exact I.map_const_mul c _ _
          rw [hT, hF]; ring
        rw [(sphereRiemannianIntegral m).eval_congr _ (pcont_const_mul c hcf) hpt,
          (sphereRiemannianIntegral m).map_const_mul c _ hcf]
      nonneg_of_pointwise_sub := fun f hf => by
        refine (sphereRiemannianIntegral m).nonneg_of_pointwise _ _ (fun e => ?_)
        obtain ⟨hcp, hcm, _⟩ := stiefelChi_nonneg_and_sum (e.1 0)
        unfold haarFiberStep
        exact add_nonneg
          (mul_nonneg hcp (I.nonneg_of_pointwise _ _ (fun _ => hf _)))
          (mul_nonneg hcm (I.nonneg_of_pointwise _ _ (fun _ => hf _))) }

theorem haarParamIntegral_vol_pos : ∀ m : ℕ,
    0 < (haarParamIntegral m).eval (fun _ => (1 : ℝ)) (pcont_const 1)
  | 0 => anySphereIntegral_vol_pos 0
  | m + 1 => by
      let I := haarParamIntegral m
      let Vm := I.eval (fun _ => (1 : ℝ)) (pcont_const 1)
      have hVm : 0 < Vm := haarParamIntegral_vol_pos m
      have hpt : ∀ e : UnitSphere (m + 1),
          haarFiberStep m I (fun _ : Bool × UnitSphere (m + 1) × HaarParam m => (1 : ℝ))
            (pcont_const 1) e = Vm := by
        intro e; unfold haarFiberStep
        obtain ⟨_, _, hsum⟩ := stiefelChi_nonneg_and_sum (e.1 0)
        rw [I.eval_congr _ (pcont_const 1) (fun _ => rfl),
          I.eval_congr _ (pcont_const 1) (fun _ => rfl)]
        change stiefelChiPlus (e.1 0) * Vm + stiefelChiMinus (e.1 0) * Vm = Vm
        rw [← add_mul, hsum, one_mul]
      change 0 < (sphereRiemannianIntegral m).eval
        (haarFiberStep m I (fun _ : Bool × UnitSphere (m + 1) × HaarParam m => (1 : ℝ)) (pcont_const 1)) _
      rw [(sphereRiemannianIntegral m).eval_congr _ (pcont_const Vm) hpt,
        (sphereRiemannianIntegral m).eval_const]
      exact mul_pos hVm (sphereRiemannianIntegral_vol_pos m)

/-- **Fubini Commutation Between Any `SurfaceIntegralFunctional Sigma` and `haarParamIntegral m`**. -/
theorem SurfaceIntegralFunctional.comm_haarParam {Sigma : Type*}
    [TopologicalSpace Sigma] [CompactSpace Sigma]
    (J : SurfaceIntegralFunctional Sigma) :
    ∀ (m : ℕ) {F : Sigma × HaarParam m → ℝ} (hF : Continuous F),
      J.eval
        (fun s => (haarParamIntegral m).eval (fun ξ => F (s, ξ)) (gcont_slice_left hF s))
        ((haarParamIntegral m).continuous_param hF) =
      (haarParamIntegral m).eval
        (fun ξ => J.eval (fun s => F (s, ξ)) (gcont_slice_right hF ξ))
        (J.continuous_param (F := fun r : HaarParam m × Sigma => F (r.2, r.1))
          (hF.comp (continuous_snd.prodMk continuous_fst)))
  | 0, _, hF => J.comm_anySphere 0 hF
  | m + 1, F, hF => by
      let Im := haarParamIntegral m
      let Fib : Sigma × UnitSphere (m + 1) → ℝ := fun r =>
        haarFiberStep m Im (fun p => F (r.1, p)) (gcont_slice_left hF r.1) r.2
      have hcT : Continuous (fun q : (Sigma × UnitSphere (m + 1)) × HaarParam m =>
          F (q.1.1, (true, q.1.2, q.2))) :=
        hF.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_const.prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      have hcF : Continuous (fun q : (Sigma × UnitSphere (m + 1)) × HaarParam m =>
          F (q.1.1, (false, q.1.2, q.2))) :=
        hF.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_const.prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
      have hFib_c : Continuous Fib :=
        pcont_add
          (pcont_mul (continuous_stiefelChiPlus.comp ((continuous_unitSphere_coord (m + 1) 0).comp continuous_snd))
            (Im.continuous_param hcT))
          (pcont_mul (continuous_stiefelChiMinus.comp ((continuous_unitSphere_coord (m + 1) 0).comp continuous_snd))
            (Im.continuous_param hcF))
      have h1 := J.comm_sphere m hFib_c
      refine (J.eval_congr _ _ (fun _ => rfl)).trans (h1.trans ?_)
      refine (sphereRiemannianIntegral m).eval_congr _ _ (fun e => ?_)
      let FT : Sigma × HaarParam m → ℝ := fun r => F (r.1, (true, e, r.2))
      let FF : Sigma × HaarParam m → ℝ := fun r => F (r.1, (false, e, r.2))
      have hFT : Continuous FT :=
        hF.comp (continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))
      have hFF : Continuous FF :=
        hF.comp (continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))
      have hIT := Im.continuous_param hFT
      have hIF := Im.continuous_param hFF
      have hpt_s : ∀ s : Sigma,
          Fib (s, e) =
            stiefelChiPlus (e.1 0) * Im.eval (fun ξ => FT (s, ξ)) (gcont_slice_left hFT s) +
            stiefelChiMinus (e.1 0) * Im.eval (fun ξ => FF (s, ξ)) (gcont_slice_left hFF s) :=
        fun _ => rfl
      rw [J.eval_congr _ (pcont_add (pcont_const_mul _ hIT) (pcont_const_mul _ hIF)) hpt_s,
        J.map_add _ _ (pcont_const_mul _ hIT) (pcont_const_mul _ hIF),
        J.map_const_mul _ _ hIT, J.map_const_mul _ _ hIF,
        J.comm_haarParam m hFT, J.comm_haarParam m hFF]
      rfl

lemma matMul_assoc {d : ℕ} (A B C : Fin d → Fin d → ℝ) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i k; unfold matMul
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by ring))

lemma matTranspose_matMul {d : ℕ} (A B : Fin d → Fin d → ℝ) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j; unfold matTranspose matMul
  exact Finset.sum_congr rfl (fun r _ => mul_comm _ _)

lemma matTranspose_invol {d : ℕ} (A : Fin d → Fin d → ℝ) :
    matTranspose (matTranspose A) = A := rfl

lemma continuous_matEntry {d : ℕ} (i j : Fin d) :
    Continuous (fun M : Fin d → Fin d → ℝ => M i j) := by
  have h1 : Continuous (fun M : Fin d → Fin d → ℝ => M i) := continuous_apply i
  have h2 : Continuous (fun row : Fin d → ℝ => row j) := continuous_apply j
  exact h2.comp h1

lemma continuous_matMul_left {d : ℕ} (L : Fin d → Fin d → ℝ) :
    Continuous (fun M : Fin d → Fin d → ℝ => matMul L M) :=
  continuous_pi (fun _i => continuous_pi (fun j =>
    continuous_finsetSum Finset.univ (fun r _ =>
      continuous_const.mul (continuous_matEntry r j))))

lemma continuous_matMul_right {d : ℕ} (R : Fin d → Fin d → ℝ) :
    Continuous (fun M : Fin d → Fin d → ℝ => matMul M R) :=
  continuous_pi (fun i => continuous_pi (fun _j =>
    continuous_finsetSum Finset.univ (fun r _ =>
      (continuous_matEntry i r).mul continuous_const)))

lemma continuous_matTranspose (d : ℕ) :
    Continuous (fun M : Fin d → Fin d → ℝ => matTranspose M) :=
  continuous_pi (fun i => continuous_pi (fun j => continuous_matEntry j i))

/-- **Left `O(m + 1)` Invariance of `haarParamIntegral m` (`∀ m : ℕ`)**. -/
theorem haarParamIntegral_left_orth_inv :
    ∀ (m : ℕ) {L : Fin (m + 1) → Fin (m + 1) → ℝ} (_hL : IsOrthogonalMatrix L)
      (G : (Fin (m + 1) → Fin (m + 1) → ℝ) → ℝ) (hG : Continuous G),
      (haarParamIntegral m).eval
        (fun ξ => G (matMul L (haarMat m ξ)))
        (hG.comp ((continuous_matMul_left L).comp (continuous_haarMat_pi m))) =
      (haarParamIntegral m).eval
        (fun ξ => G (haarMat m ξ))
        (hG.comp (continuous_haarMat_pi m))
  | 0, L, hL, G, hG => by
      let g0 : UnitSphere 0 → ℝ := fun u => G (fun _ _ => u.1 0)
      have hg0 : Continuous g0 :=
        hG.comp (continuous_pi (fun _ => continuous_pi (fun _ =>
          (continuous_apply 0).comp (continuous_unitSphere_val 0))))
      have hmat : ∀ u : UnitSphere 0,
          matMul L (haarMat 0 u) = fun _ _ => matVecMul L u.1 0 := by
        intro u; funext i j
        rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
        unfold matMul matVecMul haarMat
        rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have h1 := anySphereIntegral_orthogonal_inv 0 hL g0 hg0
      exact ((anySphereIntegral 0).eval_congr _ _ (fun u => by
        dsimp [g0]; rw [hmat u])).trans h1
  | m + 1, L, hL, G, hG => by
      let Im := haarParamIntegral m
      let fG : HaarParam (m + 1) → ℝ := fun ξ => G (haarMat (m + 1) ξ)
      let fGL : HaarParam (m + 1) → ℝ := fun ξ => G (matMul L (haarMat (m + 1) ξ))
      have hfG : Continuous fG := hG.comp (continuous_haarMat_pi (m + 1))
      have hfGL : Continuous fGL :=
        hG.comp ((continuous_matMul_left L).comp (continuous_haarMat_pi (m + 1)))
      -- Chart-independent Haar fiber evaluation for ANY `G'`:
      have hchart : ∀ (G' : (Fin (m + 2) → Fin (m + 2) → ℝ) → ℝ) (hG' : Continuous G')
          (e : UnitSphere (m + 1))
          (R : Fin (m + 2) → Fin (m + 2) → ℝ) (hR : IsOrthogonalMatrix R),
          matVecMul R (stdBasisVec 0) = e.1 →
          haarFiberStep m Im (fun ξ => G' (haarMat (m + 1) ξ))
            (hG'.comp (continuous_haarMat_pi (m + 1))) e =
          Im.eval (fun ω => G' (matMul R (blockDiag1 (haarMat m ω))))
            (hG'.comp ((continuous_matMul_left R).comp
              (continuous_pi (fun i => continuous_pi (fun j => by
                refine Fin.cases ?_ (fun a => ?_) i
                · refine Fin.cases ?_ (fun _ => ?_) j <;> exact continuous_const
                · refine Fin.cases ?_ (fun b => ?_) j
                  · exact continuous_const
                  · exact continuous_haarMat m a b))))) := by
        intro G' hG' e R hR hR0
        have hcb : Continuous (fun M' : Fin (m + 1) → Fin (m + 1) → ℝ => blockDiag1 M') :=
          continuous_pi (fun i => continuous_pi (fun j => by
            refine Fin.cases ?_ (fun a => ?_) i
            · refine Fin.cases ?_ (fun _ => ?_) j <;> exact continuous_const
            · refine Fin.cases ?_ (fun b => ?_) j
              · exact continuous_const
              · exact continuous_matEntry a b))
        have hsame : ∀ (H : Fin (m + 2) → Fin (m + 2) → ℝ) (hH : IsOrthogonalMatrix H),
            matVecMul H (stdBasisVec 0) = e.1 →
            ∀ hcH : Continuous (fun ω : HaarParam m => G' (matMul H (blockDiag1 (haarMat m ω)))),
            Im.eval (fun ω => G' (matMul H (blockDiag1 (haarMat m ω)))) hcH =
            Im.eval (fun ω => G' (matMul R (blockDiag1 (haarMat m ω))))
              (hG'.comp ((continuous_matMul_left R).comp (hcb.comp (continuous_haarMat_pi m)))) := by
          intro H hH hH0 hcH
          let M := matMul (matTranspose R) H
          have hM : IsOrthogonalMatrix M :=
            isOrthogonalMatrix_matMul (isOrthogonalMatrix_transpose hR) hH
          have hM0 : matVecMul M (stdBasisVec 0) = stdBasisVec 0 := by
            dsimp [M]; rw [matVecMul_mul, hH0, ← hR0]
            exact isOrthogonalMatrix_transpose_left_inv hR _
          have hM_blk : M = blockDiag1 (subOrthTail M) := eq_blockDiag1_subOrthTail hM hM0
          have hM_tail : IsOrthogonalMatrix (subOrthTail M) :=
            (matVecMul_embedZeroHead_of_fix_col0 hM hM0).1
          have hHR : ∀ N : Fin (m + 1) → Fin (m + 1) → ℝ,
              matMul H (blockDiag1 N) = matMul R (blockDiag1 (matMul (subOrthTail M) N)) := by
            intro N
            have hRM : matMul R M = H := by
              funext i j
              change matVecMul R (matVecMul (matTranspose R) (fun r => H r j)) i = H i j
              exact congrFun (isOrthogonalMatrix_transpose_right_inv hR (fun r => H r j)) i
            conv_lhs => rw [← hRM, matMul_assoc, hM_blk, blockDiag1_matMul]
          let G'' : (Fin (m + 1) → Fin (m + 1) → ℝ) → ℝ :=
            fun N => G' (matMul R (blockDiag1 N))
          have hG'' : Continuous G'' := hG'.comp ((continuous_matMul_left R).comp hcb)
          have hih := haarParamIntegral_left_orth_inv m hM_tail G'' hG''
          exact (Im.eval_congr _ _ (fun ω => by dsimp [G'']; rw [hHR])).trans hih
        let hfG' : Continuous (fun ξ : HaarParam (m + 1) => G' (haarMat (m + 1) ξ)) :=
          hG'.comp (continuous_haarMat_pi (m + 1))
        let hcT_e := gcont_slice_left
          (hfG'.comp ((continuous_const : Continuous fun _ : UnitSphere (m + 1) × HaarParam m => true).prodMk continuous_id)) e
        let hcF_e := gcont_slice_left
          (hfG'.comp ((continuous_const : Continuous fun _ : UnitSphere (m + 1) × HaarParam m => false).prodMk continuous_id)) e
        unfold haarFiberStep
        obtain ⟨_, _, hchi_sum⟩ := stiefelChi_nonneg_and_sum (e.1 0)
        have h1 : stiefelChiPlus (e.1 0) *
            Im.eval (fun ω => G' (haarMat (m + 1) (true, e, ω))) hcT_e =
            stiefelChiPlus (e.1 0) *
            Im.eval (fun ω => G' (matMul R (blockDiag1 (haarMat m ω))))
              (hG'.comp ((continuous_matMul_left R).comp (hcb.comp (continuous_haarMat_pi m)))) := by
          rcases lt_or_ge (e.1 0) (-1 / 2 : ℝ) with hlt | hge
          · rw [stiefelChiPlus_eq_zero_of_le (le_of_lt hlt), zero_mul, zero_mul]
          · congr 1
            exact hsame (householderPlus e.1) (isOrthogonalMatrix_householderPlus e.1)
              (householderPlus_col0 e.2 hge) hcT_e
        have h2 : stiefelChiMinus (e.1 0) *
            Im.eval (fun ω => G' (haarMat (m + 1) (false, e, ω))) hcF_e =
            stiefelChiMinus (e.1 0) *
            Im.eval (fun ω => G' (matMul R (blockDiag1 (haarMat m ω))))
              (hG'.comp ((continuous_matMul_left R).comp (hcb.comp (continuous_haarMat_pi m)))) := by
          rcases lt_or_ge (1 / 2 : ℝ) (e.1 0) with hgt | hle
          · rw [stiefelChiMinus_eq_zero_of_ge (le_of_lt hgt), zero_mul, zero_mul]
          · congr 1
            exact hsame (householderMinus e.1) (isOrthogonalMatrix_householderMinus e.1)
              (householderMinus_col0 e.2 hle) hcF_e
        rw [h1, h2, ← add_mul, hchi_sum, one_mul]
      have hfib_eq : ∀ e : UnitSphere (m + 1),
          haarFiberStep m Im fGL hfGL e =
            haarFiberStep m Im fG hfG ⟨matVecMul L e.1, (hL e.1).trans e.2⟩ := by
        intro e
        let GL : (Fin (m + 2) → Fin (m + 2) → ℝ) → ℝ := fun M => G (matMul L M)
        have hGL : Continuous GL := hG.comp (continuous_matMul_left L)
        have hstep : ∀ (R : Fin (m + 2) → Fin (m + 2) → ℝ) (hR : IsOrthogonalMatrix R),
            matVecMul R (stdBasisVec 0) = e.1 →
            haarFiberStep m Im fGL hfGL e =
              haarFiberStep m Im fG hfG ⟨matVecMul L e.1, (hL e.1).trans e.2⟩ := by
          intro R hR hR0
          have hLR : IsOrthogonalMatrix (matMul L R) := isOrthogonalMatrix_matMul hL hR
          have hLR0 : matVecMul (matMul L R) (stdBasisVec 0) = matVecMul L e.1 := by
            rw [matVecMul_mul, hR0]
          have hc1 := hchart GL hGL e R hR hR0
          have hc2 := hchart G hG ⟨matVecMul L e.1, (hL e.1).trans e.2⟩ (matMul L R) hLR hLR0
          refine hc1.trans ( ?_ )
          refine (Im.eval_congr _ _ (fun ω => ?_)).trans hc2.symm
          dsimp [GL]; rw [matMul_assoc]
        rcases le_or_gt (e.1 0) 0 with he0 | he0
        · exact hstep (householderMinus e.1) (isOrthogonalMatrix_householderMinus e.1)
            (householderMinus_col0 e.2 (by linarith))
        · exact hstep (householderPlus e.1) (isOrthogonalMatrix_householderPlus e.1)
            (householderPlus_col0 e.2 (by linarith))
      change (sphereRiemannianIntegral m).eval (haarFiberStep m Im fGL hfGL) _ =
        (sphereRiemannianIntegral m).eval (haarFiberStep m Im fG hfG) _
      rw [← sphereRiemannianIntegral_orthogonal_inv m hL (haarFiberStep m Im fG hfG)
        (continuous_haarFiberStep m Im fG hfG)]
      exact (sphereRiemannianIntegral m).eval_congr _ _ hfib_eq

/-- **Right `O(m + 1)` Invariance of Transposed Haar Matrices `(haarMat m ξ)^T` (`∀ m : ℕ`)**. -/
theorem haarParamIntegral_transpose_right_orth_inv (m : ℕ)
    {R : Fin (m + 1) → Fin (m + 1) → ℝ} (hR : IsOrthogonalMatrix R)
    (G : (Fin (m + 1) → Fin (m + 1) → ℝ) → ℝ) (hG : Continuous G) :
    (haarParamIntegral m).eval
      (fun ξ => G (matMul (matTranspose (haarMat m ξ)) R))
      (hG.comp ((continuous_matMul_right R).comp
        ((continuous_matTranspose (m + 1)).comp (continuous_haarMat_pi m)))) =
    (haarParamIntegral m).eval
      (fun ξ => G (matTranspose (haarMat m ξ)))
      (hG.comp ((continuous_matTranspose (m + 1)).comp (continuous_haarMat_pi m))) := by
  let GT : (Fin (m + 1) → Fin (m + 1) → ℝ) → ℝ := fun M => G (matTranspose M)
  have hGT : Continuous GT := hG.comp (continuous_matTranspose (m + 1))
  have hRT : IsOrthogonalMatrix (matTranspose R) := isOrthogonalMatrix_transpose hR
  have hinv := haarParamIntegral_left_orth_inv m hRT GT hGT
  refine ((haarParamIntegral m).eval_congr _ _ (fun ξ => ?_)).trans hinv
  dsimp [GT]; rw [matTranspose_matMul, matTranspose_invol]

/-- Connectedness of `stiefelV2Set k` for all `k ≥ 1`. -/
theorem isConnected_stiefelV2Set {k : ℕ} (hk : 1 ≤ k) :
    IsConnected (stiefelV2Set k) := by
  refine isConnected_of_continuous_path_to_base (b := (stiefelBaseFrame k).1)
    (stiefelBaseFrame k).2 (fun x hx => ?_)
  obtain ⟨_, ⟨γ, hγ_c, hγ0, hγ1⟩⟩ := exists_orth_frame_and_path_stiefelV2 hk ⟨x, hx⟩
  exact ⟨fun t => (γ t).1, continuous_subtype_val.comp hγ_c, fun t => (γ t).2,
    congrArg Subtype.val hγ0, congrArg Subtype.val hγ1⟩

/-- Tietze extension of any continuous `f : StiefelV2 k → ℝ` to ambient `ℝ^{k+2} × ℝ^{k+2}`. -/
noncomputable def tietzeExtendStiefelV2 (k : ℕ) (f : StiefelV2 k → ℝ) (hf : Continuous f) :
    C((Fin (k + 2) → ℝ) × (Fin (k + 2) → ℝ), ℝ) :=
  Classical.choose
    (ContinuousMap.exists_restrict_eq (isCompact_stiefelV2Set k).isClosed ⟨f, hf⟩)

lemma tietzeExtendStiefelV2_eq (k : ℕ) (f : StiefelV2 k → ℝ) (hf : Continuous f)
    (p : StiefelV2 k) :
    tietzeExtendStiefelV2 k f hf p.1 = f p := by
  have hspec := Classical.choose_spec
    (ContinuousMap.exists_restrict_eq (isCompact_stiefelV2Set k).isClosed ⟨f, hf⟩)
  exact ContinuousMap.congr_fun hspec p

/-- Transposed Haar orbit map `ξ ↦ (haarMat (k + 1) ξ)^T · stiefelBaseFrame k` into `StiefelV2 k`. -/
noncomputable def haarOrbitBase (k : ℕ) (ξ : HaarParam (k + 1)) : StiefelV2 k :=
  stiefelLeftAct (matTranspose (haarMat (k + 1) ξ))
    (isOrthogonalMatrix_transpose (isOrthogonalMatrix_haarMat (k + 1) ξ))
    (stiefelBaseFrame k)

lemma continuous_haarOrbitBase (k : ℕ) :
    Continuous (haarOrbitBase k) :=
  Continuous.subtype_mk
    ((continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
        (continuous_haarMat (k + 1) b a).mul continuous_const))).prodMk
     (continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
        (continuous_haarMat (k + 1) b a).mul continuous_const)))) _

/-- **Haar–Stiefel Measure Proportionality (`k ≥ 1`)**:
`vol(HaarParam (k + 1)) * ∫_{StiefelV2 k} f = vol(StiefelV2 k) * ∫_{HaarParam (k + 1)} (f ∘ haarOrbitBase k)`. -/
theorem stiefelV2Integral_eq_haarParam {k : ℕ} (hk : 1 ≤ k)
    (f : StiefelV2 k → ℝ) (hf : Continuous f) :
    (haarParamIntegral (k + 1)).eval (fun _ => (1 : ℝ)) (pcont_const 1) *
      (stiefelV2Integral k).eval f hf =
    (stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1) *
      (haarParamIntegral (k + 1)).eval (fun ξ => f (haarOrbitBase k ξ))
        (hf.comp (continuous_haarOrbitBase k)) := by
  let IV := stiefelV2Integral k
  let IH := haarParamIntegral (k + 1)
  let Fext := tietzeExtendStiefelV2 k f hf
  let F : StiefelV2 k × HaarParam (k + 1) → ℝ := fun r =>
    f (stiefelLeftAct (matTranspose (haarMat (k + 1) r.2))
      (isOrthogonalMatrix_transpose (isOrthogonalMatrix_haarMat (k + 1) r.2)) r.1)
  have hF : Continuous F :=
    hf.comp (Continuous.subtype_mk
      ((continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
          ((continuous_haarMat (k + 1) b a).comp continuous_snd).mul
            ((continuous_apply b).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))))).prodMk
       (continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
          ((continuous_haarMat (k + 1) b a).comp continuous_snd).mul
            ((continuous_apply b).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))))))) _)
  have hcomm := IV.comm_haarParam (k + 1) hF
  have hrhs_pt : ∀ ξ : HaarParam (k + 1),
      IV.eval (fun p => F (p, ξ)) (gcont_slice_right hF ξ) = IV.eval f hf := by
    intro ξ
    exact (IV.eval_congr _ _ (fun _ => rfl)).trans
      (stiefelV2Integral_left_orth_inv k
        (isOrthogonalMatrix_transpose (isOrthogonalMatrix_haarMat (k + 1) ξ)) f hf)
  have hrhs :
      IH.eval (fun ξ => IV.eval (fun p => F (p, ξ)) (gcont_slice_right hF ξ))
        (IV.continuous_param (F := fun r : HaarParam (k + 1) × StiefelV2 k => F (r.2, r.1))
          (hF.comp (continuous_snd.prodMk continuous_fst))) =
      IH.eval (fun _ => (1 : ℝ)) (pcont_const 1) * IV.eval f hf := by
    rw [IH.eval_congr _ (pcont_const (IV.eval f hf)) hrhs_pt, IH.eval_const]
    ring
  let G : (Fin (k + 2) → Fin (k + 2) → ℝ) → ℝ := fun M =>
    Fext ((fun a => ∑ b : Fin (k + 2), M a b * stdBasisVec 0 b),
          (fun a => ∑ b : Fin (k + 2), M a b * stdBasisVec 1 b))
  have hG : Continuous G :=
    Fext.continuous.comp
      ((continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
          (continuous_matEntry a b).mul continuous_const))).prodMk
       (continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
          (continuous_matEntry a b).mul continuous_const))))
  have hlhs_pt : ∀ p : StiefelV2 k,
      IH.eval (fun ξ => F (p, ξ)) (gcont_slice_left hF p) =
        IH.eval (fun ξ => f (haarOrbitBase k ξ)) (hf.comp (continuous_haarOrbitBase k)) := by
    intro p
    obtain ⟨⟨Q, hQ, hQ_base⟩, _⟩ := exists_orth_frame_and_path_stiefelV2 hk p
    have h1 : IH.eval (fun ξ => F (p, ξ)) (gcont_slice_left hF p) =
        IH.eval (fun ξ => G (matMul (matTranspose (haarMat (k + 1) ξ)) Q))
          (hG.comp ((continuous_matMul_right Q).comp
            ((continuous_matTranspose (k + 2)).comp (continuous_haarMat_pi (k + 1))))) := by
      refine IH.eval_congr _ _ (fun ξ => ?_)
      dsimp [F, G]
      rw [← hQ_base]
      have hact : stiefelLeftAct (matTranspose (haarMat (k + 1) ξ))
          (isOrthogonalMatrix_transpose (isOrthogonalMatrix_haarMat (k + 1) ξ))
          (stiefelLeftAct Q hQ (stiefelBaseFrame k)) =
          stiefelLeftAct (matMul (matTranspose (haarMat (k + 1) ξ)) Q)
            (isOrthogonalMatrix_matMul
              (isOrthogonalMatrix_transpose (isOrthogonalMatrix_haarMat (k + 1) ξ)) hQ)
            (stiefelBaseFrame k) := by
        apply Subtype.ext; simp [stiefelLeftAct, matVecMul_mul]
      rw [hact, ← tietzeExtendStiefelV2_eq k f hf]
      rfl
    have h2 := haarParamIntegral_transpose_right_orth_inv (k + 1) hQ G hG
    have h3 : IH.eval (fun ξ => G (matTranspose (haarMat (k + 1) ξ)))
        (hG.comp ((continuous_matTranspose (k + 2)).comp (continuous_haarMat_pi (k + 1)))) =
        IH.eval (fun ξ => f (haarOrbitBase k ξ)) (hf.comp (continuous_haarOrbitBase k)) := by
      refine IH.eval_congr _ _ (fun ξ => ?_)
      dsimp [G]
      exact tietzeExtendStiefelV2_eq k f hf (haarOrbitBase k ξ)
    exact h1.trans (h2.trans h3)
  have hlhs :
      IV.eval (fun p => IH.eval (fun ξ => F (p, ξ)) (gcont_slice_left hF p))
        (IH.continuous_param hF) =
      IV.eval (fun _ => (1 : ℝ)) (pcont_const 1) *
        IH.eval (fun ξ => f (haarOrbitBase k ξ)) (hf.comp (continuous_haarOrbitBase k)) := by
    rw [IV.eval_congr _
      (pcont_const (IH.eval (fun ξ => f (haarOrbitBase k ξ)) (hf.comp (continuous_haarOrbitBase k))))
      hlhs_pt, IV.eval_const]
    ring
  linarith [hcomm, hlhs, hrhs]

/-- Right `O(2)` action on `StiefelV2 k`:
`(e_1, e_2) · U = (U 0 0 • e_1 + U 1 0 • e_2, U 0 1 • e_1 + U 1 1 • e_2)`. -/
def stiefelRightAct {k : ℕ} (U : Fin 2 → Fin 2 → ℝ) (hU : IsOrthogonalMatrix U)
    (p : StiefelV2 k) : StiefelV2 k :=
  ⟨((fun i => U 0 0 * p.1.1 i + U 1 0 * p.1.2 i),
    (fun i => U 0 1 * p.1.1 i + U 1 1 * p.1.2 i)),
   by
    obtain ⟨hn1, hn2, hd12⟩ := p.2
    have hcol0 : (U 0 0) ^ 2 + (U 1 0) ^ 2 = 1 := by
      have h := hU (stdBasisVec 0)
      unfold vecNormSq matVecMul stdBasisVec at h
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
      simp at h; exact h
    have hcol1 : (U 0 1) ^ 2 + (U 1 1) ^ 2 = 1 := by
      have h := hU (stdBasisVec 1)
      unfold vecNormSq matVecMul stdBasisVec at h
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
      simp at h; exact h
    have hcol_dot : U 0 0 * U 0 1 + U 1 0 * U 1 1 = 0 := by
      have h := isOrthogonalMatrix_vecDot hU (stdBasisVec 0) (stdBasisVec 1)
      unfold vecDot matVecMul stdBasisVec at h
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
      simp at h; exact h
    have hsq1 : vecNormSq (fun i => U 0 0 * p.1.1 i + U 1 0 * p.1.2 i) =
        (U 0 0) ^ 2 * vecNormSq p.1.1 + (U 1 0) ^ 2 * vecNormSq p.1.2 +
          2 * (U 0 0 * U 1 0) * vecDot p.1.1 p.1.2 := by
      unfold vecNormSq vecDot
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hsq2 : vecNormSq (fun i => U 0 1 * p.1.1 i + U 1 1 * p.1.2 i) =
        (U 0 1) ^ 2 * vecNormSq p.1.1 + (U 1 1) ^ 2 * vecNormSq p.1.2 +
          2 * (U 0 1 * U 1 1) * vecDot p.1.1 p.1.2 := by
      unfold vecNormSq vecDot
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hdot : vecDot (fun i => U 0 0 * p.1.1 i + U 1 0 * p.1.2 i)
          (fun i => U 0 1 * p.1.1 i + U 1 1 * p.1.2 i) =
        (U 0 0 * U 0 1) * vecNormSq p.1.1 + (U 1 0 * U 1 1) * vecNormSq p.1.2 +
          (U 0 0 * U 1 1 + U 1 0 * U 0 1) * vecDot p.1.1 p.1.2 := by
      unfold vecNormSq vecDot
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    refine ⟨by rw [hsq1, hn1, hn2, hd12]; linarith,
      by rw [hsq2, hn1, hn2, hd12]; linarith,
      by rw [hdot, hn1, hn2, hd12]; linarith⟩⟩

lemma continuous_stiefelRightAct {k : ℕ} (U : Fin 2 → Fin 2 → ℝ) (hU : IsOrthogonalMatrix U) :
    Continuous (stiefelRightAct (k := k) U hU) :=
  Continuous.subtype_mk
    ((continuous_pi (fun i =>
        (continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))).add
        (continuous_const.mul ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))))).prodMk
     (continuous_pi (fun i =>
        (continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))).add
        (continuous_const.mul ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)))))) _

/-- Block-diagonal extension `diag(U, I_k) ∈ ℝ^{(k+2)×(k+2)}` of `U ∈ ℝ^{2×2}`. -/
def blockDiagO2 (k : ℕ) (U : Fin 2 → Fin 2 → ℝ) (i j : Fin (k + 2)) : ℝ :=
  if hi : i.1 < 2 then
    if hj : j.1 < 2 then U ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
  else
    if i = j then 1 else 0

lemma isOrthogonalMatrix_blockDiagO2 (k : ℕ) {U : Fin 2 → Fin 2 → ℝ}
    (hU : IsOrthogonalMatrix U) :
    IsOrthogonalMatrix (blockDiagO2 k U) := by
  intro y
  have h0 : (0 : Fin (k + 2)).1 = 0 := rfl
  have h1 : (1 : Fin (k + 2)).1 = 1 := by
    change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hs0 : (Fin.succ (0 : Fin (k + 1)) : Fin (k + 2)) = 1 := Fin.ext h1.symm
  have h0_lt : (0 : Fin (k + 2)).1 < 2 := by rw [h0]; omega
  have h1_lt : (1 : Fin (k + 2)).1 < 2 := by rw [h1]; omega
  have hidx0 : (⟨(0 : Fin (k + 2)).1, h0_lt⟩ : Fin 2) = 0 := rfl
  have hidx1 : (⟨(1 : Fin (k + 2)).1, h1_lt⟩ : Fin 2) = 1 := Fin.ext h1
  have hrow : ∀ i : Fin (k + 2),
      matVecMul (blockDiagO2 k U) y i =
        if hi : i.1 < 2 then
          U ⟨i.1, hi⟩ 0 * y 0 + U ⟨i.1, hi⟩ 1 * y 1
        else y i := by
    intro i; unfold matVecMul blockDiagO2
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hs0]
    by_cases hi : i.1 < 2
    · simp only [hi, h0_lt, h1_lt, ↓reduceDIte]
      have htail : ∑ r : Fin k,
          (if hr : (r.succ.succ).1 < 2 then U ⟨i.1, hi⟩ ⟨(r.succ.succ).1, hr⟩ else 0) *
            y r.succ.succ = 0 :=
        Finset.sum_eq_zero (fun r _ => by
          have hr : ¬ (r.succ.succ).1 < 2 := by change ¬ (r.1 + 2 < 2); omega
          rw [dite_eq_right hr, zero_mul])
      rw [htail, add_zero, hidx0, hidx1]
    · simp only [hi, ↓reduceDIte]
      have hi0 : i ≠ 0 := by intro h; subst h; exact hi h0_lt
      have hi1 : i ≠ 1 := by intro h; subst h; exact hi h1_lt
      simp only [hi0, hi1, ↓reduceIte, zero_mul, zero_add]
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin k, i = r₀.succ.succ := by
        refine ⟨⟨i.1 - 2, by omega⟩, Fin.ext ?_⟩
        change i.1 = i.1 - 2 + 2; omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hoff : ∑ r ∈ Finset.univ.erase r₀,
          (if i = r.succ.succ then (1 : ℝ) else 0) * y r.succ.succ = 0 :=
        Finset.sum_eq_zero (fun r hr => by
          have hne : i ≠ r.succ.succ := by
            rw [hr₀]; intro h
            exact Finset.ne_of_mem_erase hr (Fin.succ_injective _ (Fin.succ_injective _ h.symm))
          simp [hne])
      rw [hoff, add_zero]; simp [hr₀]
  unfold vecNormSq
  simp_rw [hrow]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, hs0]
  simp only [h0_lt, h1_lt, ↓reduceDIte]
  have htail_eq :
      (∑ r : Fin k, (if hr : (r.succ.succ).1 < 2 then
          U ⟨(r.succ.succ).1, hr⟩ 0 * y 0 + U ⟨(r.succ.succ).1, hr⟩ 1 * y 1
        else y r.succ.succ) ^ 2) =
      ∑ r : Fin k, (y r.succ.succ) ^ 2 :=
    Finset.sum_congr rfl (fun r _ => by
      have hr : ¬ (r.succ.succ).1 < 2 := by change ¬ (r.1 + 2 < 2); omega
      rw [dite_eq_right hr])
  rw [htail_eq, hidx0, hidx1]
  have hU2 := hU ![y 0, y 1]
  unfold vecNormSq matVecMul at hU2
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hU2
  dsimp at hU2
  linarith

/-- **Full Right `O(2)` Invariance of `stiefelV2Integral k` (`k ≥ 1`)**. -/
theorem stiefelV2Integral_right_O2_inv {k : ℕ} (hk : 1 ≤ k)
    {U : Fin 2 → Fin 2 → ℝ} (hU : IsOrthogonalMatrix U)
    (f : StiefelV2 k → ℝ) (hf : Continuous f) :
    (stiefelV2Integral k).eval (fun p => f (stiefelRightAct U hU p))
      (hf.comp (continuous_stiefelRightAct U hU)) =
    (stiefelV2Integral k).eval f hf := by
  let VH := (haarParamIntegral (k + 1)).eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hVH_pos : 0 < VH := haarParamIntegral_vol_pos (k + 1)
  have hprop1 := stiefelV2Integral_eq_haarParam hk
    (fun p => f (stiefelRightAct U hU p)) (hf.comp (continuous_stiefelRightAct U hU))
  have hprop2 := stiefelV2Integral_eq_haarParam hk f hf
  let R := blockDiagO2 k U
  have hR : IsOrthogonalMatrix R := isOrthogonalMatrix_blockDiagO2 k hU
  let Fext := tietzeExtendStiefelV2 k f hf
  let G : (Fin (k + 2) → Fin (k + 2) → ℝ) → ℝ := fun M =>
    Fext ((fun a => ∑ b : Fin (k + 2), M a b * stdBasisVec 0 b),
          (fun a => ∑ b : Fin (k + 2), M a b * stdBasisVec 1 b))
  have hG : Continuous G :=
    Fext.continuous.comp
      ((continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
          (continuous_matEntry a b).mul continuous_const))).prodMk
       (continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
          (continuous_matEntry a b).mul continuous_const))))
  have hR_col0 : matVecMul R (stdBasisVec 0) =
      fun i => U 0 0 * stdBasisVec 0 i + U 1 0 * stdBasisVec 1 i := by
    funext i; rw [matVecMul_stdBasis]; unfold R blockDiagO2 stdBasisVec
    have h1_val : (1 : Fin (k + 2)).1 = 1 := by change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
    by_cases hi0 : i = 0
    · subst hi0; have h01 : (0 : Fin (k + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; change 0 = (1 : Fin (k + 2)).1 at this; rw [h1_val] at this; omega
      simp [h01]
    · by_cases hi1 : i = 1
      · subst hi1
        simp [hi0]
      · have hge2 : ¬ i.1 < 2 := by
          intro hlt
          rcases Nat.eq_zero_or_pos i.1 with hz | hpos
          · exact hi0 (Fin.ext hz)
          · exact hi1 (Fin.ext (by omega))
        simp [hi0, hi1, hge2]
  have hR_col1 : matVecMul R (stdBasisVec 1) =
      fun i => U 0 1 * stdBasisVec 0 i + U 1 1 * stdBasisVec 1 i := by
    funext i; rw [matVecMul_stdBasis]; unfold R blockDiagO2 stdBasisVec
    have h1_val : (1 : Fin (k + 2)).1 = 1 := by change 1 % (k + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
    have h1_lt : (1 : Fin (k + 2)).1 < 2 := by rw [h1_val]; omega
    have hidx1 : (⟨(1 : Fin (k + 2)).1, h1_lt⟩ : Fin 2) = 1 := Fin.ext h1_val
    by_cases hi0 : i = 0
    · subst hi0
      have h01 : (0 : Fin (k + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; change 0 = (1 : Fin (k + 2)).1 at this; rw [h1_val] at this; omega
      have h0_lt : (0 : Fin (k + 2)).1 < 2 := by change 0 < 2; omega
      simp only [h0_lt, h1_lt, ↓reduceDIte, ↓reduceIte, h01, mul_one, mul_zero, add_zero]
      rw [hidx1]; rfl
    · by_cases hi1 : i = 1
      · subst hi1
        simp only [h1_lt, ↓reduceDIte, hi0, ↓reduceIte, mul_zero, mul_one, zero_add]
        rw [hidx1]
      · have hge2 : ¬ i.1 < 2 := by
          intro hlt
          rcases Nat.eq_zero_or_pos i.1 with hz | hpos
          · exact hi0 (Fin.ext hz)
          · exact hi1 (Fin.ext (by omega))
        simp [hi0, hi1, hge2]
  have hhaar_eq :
      (haarParamIntegral (k + 1)).eval
        (fun ξ => f (stiefelRightAct U hU (haarOrbitBase k ξ)))
        ((hf.comp (continuous_stiefelRightAct U hU)).comp (continuous_haarOrbitBase k)) =
      (haarParamIntegral (k + 1)).eval
        (fun ξ => f (haarOrbitBase k ξ))
        (hf.comp (continuous_haarOrbitBase k)) := by
    have h1 :
        (haarParamIntegral (k + 1)).eval
          (fun ξ => f (stiefelRightAct U hU (haarOrbitBase k ξ)))
          ((hf.comp (continuous_stiefelRightAct U hU)).comp (continuous_haarOrbitBase k)) =
        (haarParamIntegral (k + 1)).eval
          (fun ξ => G (matMul (matTranspose (haarMat (k + 1) ξ)) R))
          (hG.comp ((continuous_matMul_right R).comp
            ((continuous_matTranspose (k + 2)).comp (continuous_haarMat_pi (k + 1))))) := by
      refine (haarParamIntegral (k + 1)).eval_congr _ _ (fun ξ => ?_)
      let M : Fin (k + 2) → Fin (k + 2) → ℝ := matTranspose (haarMat (k + 1) ξ)
      have hM : IsOrthogonalMatrix M :=
        isOrthogonalMatrix_transpose (isOrthogonalMatrix_haarMat (k + 1) ξ)
      have horb_eq : stiefelRightAct U hU (haarOrbitBase k ξ) =
          stiefelLeftAct (matMul M R) (isOrthogonalMatrix_matMul hM hR) (stiefelBaseFrame k) := by
        apply Subtype.ext; ext a
        · change U 0 0 * matVecMul M (stdBasisVec 0) a + U 1 0 * matVecMul M (stdBasisVec 1) a =
            matVecMul (matMul M R) (stdBasisVec 0) a
          rw [matVecMul_mul, hR_col0]
          exact (congrFun (matVecMul_linear M (U 0 0) (U 1 0) (stdBasisVec 0) (stdBasisVec 1)) a).symm
        · change U 0 1 * matVecMul M (stdBasisVec 0) a + U 1 1 * matVecMul M (stdBasisVec 1) a =
            matVecMul (matMul M R) (stdBasisVec 1) a
          rw [matVecMul_mul, hR_col1]
          exact (congrFun (matVecMul_linear M (U 0 1) (U 1 1) (stdBasisVec 0) (stdBasisVec 1)) a).symm
      rw [horb_eq, ← tietzeExtendStiefelV2_eq k f hf]
      rfl
    have h2 := haarParamIntegral_transpose_right_orth_inv (k + 1) hR G hG
    have h3 :
        (haarParamIntegral (k + 1)).eval
          (fun ξ => G (matTranspose (haarMat (k + 1) ξ)))
          (hG.comp ((continuous_matTranspose (k + 2)).comp (continuous_haarMat_pi (k + 1)))) =
        (haarParamIntegral (k + 1)).eval
          (fun ξ => f (haarOrbitBase k ξ))
          (hf.comp (continuous_haarOrbitBase k)) := by
      refine (haarParamIntegral (k + 1)).eval_congr _ _ (fun ξ => ?_)
      rw [← tietzeExtendStiefelV2_eq k f hf (haarOrbitBase k ξ)]
      rfl
    exact h1.trans (h2.trans h3)
  have hmul : VH * (stiefelV2Integral k).eval (fun p => f (stiefelRightAct U hU p))
        (hf.comp (continuous_stiefelRightAct U hU)) =
      VH * (stiefelV2Integral k).eval f hf := by
    dsimp [VH]
    rw [hprop1, hhaar_eq, ← hprop2]
  exact mul_left_cancel₀ (ne_of_gt hVH_pos) hmul

/-- `SO(2)` rotation matrix `![![cos s, -sin s], ![sin s, cos s]]` on `ℝ²`. -/
noncomputable def o2RotMat (s : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![Real.cos s, -Real.sin s], ![Real.sin s, Real.cos s]]

lemma isOrthogonalMatrix_o2RotMat (s : ℝ) : IsOrthogonalMatrix (o2RotMat s) := by
  intro y; unfold vecNormSq matVecMul o2RotMat
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp
  have h := Real.cos_sq_add_sin_sq s
  calc (Real.cos s * y 0 + -Real.sin s * y 1) ^ 2 + (Real.sin s * y 0 + Real.cos s * y 1) ^ 2
      = ((Real.cos s) ^ 2 + (Real.sin s) ^ 2) * ((y 0) ^ 2 + (y 1) ^ 2) := by ring
    _ = (y 0) ^ 2 + (y 1) ^ 2 := by rw [h, one_mul]

/-- Right geodesic rotation `R_s(e_1, e_2) = (cos s e_1 + sin s e_2, -sin s e_1 + cos s e_2)` on `StiefelV2 k`. -/
noncomputable def stiefelRot {k : ℕ} (s : ℝ) (p : StiefelV2 k) : StiefelV2 k :=
  stiefelRightAct (o2RotMat s) (isOrthogonalMatrix_o2RotMat s) p

lemma continuous_stiefelRot_pair (k : ℕ) :
    Continuous (fun q : ℝ × StiefelV2 k => stiefelRot q.1 q.2) :=
  Continuous.subtype_mk
    ((continuous_pi (fun i =>
        ((Real.continuous_cos.comp continuous_fst).mul
          ((continuous_apply i).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).add
        ((Real.continuous_sin.comp continuous_fst).mul
          ((continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))))).prodMk
     (continuous_pi (fun i =>
        (((Real.continuous_sin.comp continuous_fst).neg).mul
          ((continuous_apply i).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).add
        ((Real.continuous_cos.comp continuous_fst).mul
          ((continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))))) _

theorem stiefelV2Integral_rot_inv {k : ℕ} (hk : 1 ≤ k) (s : ℝ)
    (f : StiefelV2 k → ℝ) (hf : Continuous f) :
    (stiefelV2Integral k).eval (fun p => f (stiefelRot s p))
      (hf.comp (continuous_stiefelRightAct (o2RotMat s) (isOrthogonalMatrix_o2RotMat s))) =
    (stiefelV2Integral k).eval f hf :=
  stiefelV2Integral_right_O2_inv hk (isOrthogonalMatrix_o2RotMat s) f hf

/-- Frame swap matrix `![![0, 1], ![1, 0]] ∈ O(2)` and involution `stiefelSwap(e_1, e_2) = (e_2, e_1)`. -/
def o2SwapMat : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

lemma isOrthogonalMatrix_o2SwapMat : IsOrthogonalMatrix o2SwapMat := by
  intro y; unfold vecNormSq matVecMul o2SwapMat
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; dsimp; ring

def stiefelSwap {k : ℕ} (p : StiefelV2 k) : StiefelV2 k :=
  ⟨(p.1.2, p.1.1), ⟨p.2.2.1, p.2.1, by unfold vecDot; simp_rw [mul_comm (p.1.2 _)]; exact p.2.2.2⟩⟩

lemma continuous_stiefelSwap (k : ℕ) : Continuous (stiefelSwap (k := k)) :=
  Continuous.subtype_mk
    ((continuous_snd.comp continuous_subtype_val).prodMk (continuous_fst.comp continuous_subtype_val)) _

theorem stiefelV2Integral_swap_inv {k : ℕ} (hk : 1 ≤ k)
    (f : StiefelV2 k → ℝ) (hf : Continuous f) :
    (stiefelV2Integral k).eval (fun p => f (stiefelSwap p))
      (hf.comp (continuous_stiefelSwap k)) =
    (stiefelV2Integral k).eval f hf := by
  have heq : ∀ p : StiefelV2 k, stiefelSwap p = stiefelRightAct o2SwapMat isOrthogonalMatrix_o2SwapMat p := by
    intro p; apply Subtype.ext; ext i <;> simp [stiefelSwap, stiefelRightAct, o2SwapMat]
  exact ((stiefelV2Integral k).eval_congr _ _ (fun p => by rw [heq p])).trans
    (stiefelV2Integral_right_O2_inv hk isOrthogonalMatrix_o2SwapMat f hf)

/-- Sign-flip involutions `stiefelFlip1(e_1, e_2) = (-e_1, e_2)` and `stiefelFlip2(e_1, e_2) = (e_1, -e_2)`. -/
def o2Flip1Mat : Fin 2 → Fin 2 → ℝ := ![![-1, 0], ![0, 1]]

def o2Flip2Mat : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, -1]]

lemma isOrthogonalMatrix_o2Flip1Mat : IsOrthogonalMatrix o2Flip1Mat := by
  intro y; unfold vecNormSq matVecMul o2Flip1Mat
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; dsimp; ring

lemma isOrthogonalMatrix_o2Flip2Mat : IsOrthogonalMatrix o2Flip2Mat := by
  intro y; unfold vecNormSq matVecMul o2Flip2Mat
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; dsimp; ring

def stiefelFlip1 {k : ℕ} (p : StiefelV2 k) : StiefelV2 k :=
  ⟨(fun i => -p.1.1 i, p.1.2),
   ⟨by have h := p.2.1; unfold vecNormSq at h ⊢; simpa using h, p.2.2.1,
    by have h := p.2.2.2; unfold vecDot at h ⊢; simp_rw [neg_mul, Finset.sum_neg_distrib]; exact neg_eq_zero.mpr h⟩⟩

def stiefelFlip2 {k : ℕ} (p : StiefelV2 k) : StiefelV2 k :=
  ⟨(p.1.1, fun i => -p.1.2 i),
   ⟨p.2.1, by have h := p.2.2.1; unfold vecNormSq at h ⊢; simpa using h,
    by have h := p.2.2.2; unfold vecDot at h ⊢; simp_rw [mul_neg, Finset.sum_neg_distrib]; exact neg_eq_zero.mpr h⟩⟩

lemma continuous_stiefelFlip1 (k : ℕ) : Continuous (stiefelFlip1 (k := k)) :=
  Continuous.subtype_mk
    (((continuous_pi (fun i => ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)).neg))).prodMk
     (continuous_snd.comp continuous_subtype_val)) _

lemma continuous_stiefelFlip2 (k : ℕ) : Continuous (stiefelFlip2 (k := k)) :=
  Continuous.subtype_mk
    ((continuous_fst.comp continuous_subtype_val).prodMk
     (continuous_pi (fun i => ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).neg))) _

theorem stiefelV2Integral_flip1_inv {k : ℕ} (hk : 1 ≤ k)
    (f : StiefelV2 k → ℝ) (hf : Continuous f) :
    (stiefelV2Integral k).eval (fun p => f (stiefelFlip1 p))
      (hf.comp (continuous_stiefelFlip1 k)) =
    (stiefelV2Integral k).eval f hf := by
  have heq : ∀ p : StiefelV2 k, stiefelFlip1 p = stiefelRightAct o2Flip1Mat isOrthogonalMatrix_o2Flip1Mat p := by
    intro p; apply Subtype.ext; ext i <;> simp [stiefelFlip1, stiefelRightAct, o2Flip1Mat]
  exact ((stiefelV2Integral k).eval_congr _ _ (fun p => by rw [heq p])).trans
    (stiefelV2Integral_right_O2_inv hk isOrthogonalMatrix_o2Flip1Mat f hf)

theorem stiefelV2Integral_flip2_inv {k : ℕ} (hk : 1 ≤ k)
    (f : StiefelV2 k → ℝ) (hf : Continuous f) :
    (stiefelV2Integral k).eval (fun p => f (stiefelFlip2 p))
      (hf.comp (continuous_stiefelFlip2 k)) =
    (stiefelV2Integral k).eval f hf := by
  have heq : ∀ p : StiefelV2 k, stiefelFlip2 p = stiefelRightAct o2Flip2Mat isOrthogonalMatrix_o2Flip2Mat p := by
    intro p; apply Subtype.ext; ext i <;> simp [stiefelFlip2, stiefelRightAct, o2Flip2Mat]
  exact ((stiefelV2Integral k).eval_congr _ _ (fun p => by rw [heq p])).trans
    (stiefelV2Integral_right_O2_inv hk isOrthogonalMatrix_o2Flip2Mat f hf)

lemma quarticFKMParam_periodic (k : ℕ) (φ : ℝ) (p : StiefelV2 k) :
    quarticFKMParam k (φ + 2 * Real.pi, p) = quarticFKMParam k (φ, p) := by
  funext a; unfold quarticFKMParam fkmJoin
  by_cases ha : a.1 < k + 2 <;> simp [ha, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Double-cover parameterization into `(quarticFKM1k k hk).carrier`. -/
noncomputable def quarticFKMCarrierParam (k : ℕ) (hk : 1 ≤ k)
    (q : ℝ × StiefelV2 k) : (quarticFKM1k k hk).carrier :=
  ⟨quarticFKMParam k q, quarticFKMParam_mem hk q⟩

lemma continuous_quarticFKMCarrierParam (k : ℕ) (hk : 1 ≤ k) :
    Continuous (quarticFKMCarrierParam k hk) :=
  Continuous.subtype_mk (continuous_quarticFKMParam k) _

/-- `SO(2) × O(k + 2)` ambient orthogonal symmetry matrix on `ℝ^{2k+4}`:
`(z, w) ↦ (cos α Q z - sin α Q w, sin α Q z + cos α Q w)`. -/
noncomputable def fkmSymMat (k : ℕ) (α : ℝ) (Q : Fin (k + 2) → Fin (k + 2) → ℝ)
    (a b : Fin (2 * k + 4)) : ℝ :=
  if ha : a.1 < k + 2 then
    if hb : b.1 < k + 2 then
      Real.cos α * Q ⟨a.1, ha⟩ ⟨b.1, hb⟩
    else
      -Real.sin α * Q ⟨a.1, ha⟩ ⟨b.1 - (k + 2), by omega⟩
  else
    if hb : b.1 < k + 2 then
      Real.sin α * Q ⟨a.1 - (k + 2), by omega⟩ ⟨b.1, hb⟩
    else
      Real.cos α * Q ⟨a.1 - (k + 2), by omega⟩ ⟨b.1 - (k + 2), by omega⟩

lemma matVecMul_fkmSymMat (k : ℕ) (α : ℝ) (Q : Fin (k + 2) → Fin (k + 2) → ℝ)
    (x : Fin (2 * k + 4) → ℝ) :
    matVecMul (fkmSymMat k α Q) x =
      fkmJoin k
        (fun i => Real.cos α * matVecMul Q (fkmLeft k x) i -
          Real.sin α * matVecMul Q (fkmRight k x) i)
        (fun i => Real.sin α * matVecMul Q (fkmLeft k x) i +
          Real.cos α * matVecMul Q (fkmRight k x) i) := by
  funext a
  change (∑ b : Fin (2 * k + 4), fkmSymMat k α Q a b * x b) = _
  unfold fkmJoin
  rw [fkm_sum_split k]
  by_cases ha : a.1 < k + 2
  · simp only [ha, ↓reduceDIte]
    have hl : (∑ j : Fin (k + 2), fkmSymMat k α Q a (fkmLeftIdx k j) * x (fkmLeftIdx k j)) =
        Real.cos α * matVecMul Q (fkmLeft k x) ⟨a.1, ha⟩ := by
      unfold matVecMul fkmLeft fkmSymMat fkmLeftIdx
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [ha, j.2, mul_assoc]
    have hr : (∑ j : Fin (k + 2), fkmSymMat k α Q a (fkmRightIdx k j) * x (fkmRightIdx k j)) =
        -(Real.sin α * matVecMul Q (fkmRight k x) ⟨a.1, ha⟩) := by
      unfold matVecMul fkmRight fkmSymMat fkmRightIdx
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hnb : ¬ (k + 2 + j.1 < k + 2) := by omega
      simp only [ha, hnb, ↓reduceDIte]
      have hj : (⟨k + 2 + j.1 - (k + 2), by omega⟩ : Fin (k + 2)) = j := by ext; dsimp; omega
      rw [hj]; ring
    rw [hl, hr]; ring
  · simp only [ha, ↓reduceDIte]
    have hl : (∑ j : Fin (k + 2), fkmSymMat k α Q a (fkmLeftIdx k j) * x (fkmLeftIdx k j)) =
        Real.sin α * matVecMul Q (fkmLeft k x) ⟨a.1 - (k + 2), by omega⟩ := by
      unfold matVecMul fkmLeft fkmSymMat fkmLeftIdx
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [ha, j.2, mul_assoc]
    have hr : (∑ j : Fin (k + 2), fkmSymMat k α Q a (fkmRightIdx k j) * x (fkmRightIdx k j)) =
        Real.cos α * matVecMul Q (fkmRight k x) ⟨a.1 - (k + 2), by omega⟩ := by
      unfold matVecMul fkmRight fkmSymMat fkmRightIdx
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hnb : ¬ (k + 2 + j.1 < k + 2) := by omega
      simp only [ha, hnb, ↓reduceDIte]
      have hj : (⟨k + 2 + j.1 - (k + 2), by omega⟩ : Fin (k + 2)) = j := by ext; dsimp; omega
      rw [hj]; ring
    rw [hl, hr]

lemma isOrthogonalMatrix_fkmSymMat (k : ℕ) (α : ℝ)
    {Q : Fin (k + 2) → Fin (k + 2) → ℝ} (hQ : IsOrthogonalMatrix Q) :
    IsOrthogonalMatrix (fkmSymMat k α Q) := by
  intro x
  rw [matVecMul_fkmSymMat, vecNormSq_fkmJoin, vecNormSq_fkm_split k x]
  set u := matVecMul Q (fkmLeft k x)
  set v := matVecMul Q (fkmRight k x)
  have hu : vecNormSq u = vecNormSq (fkmLeft k x) := hQ _
  have hv : vecNormSq v = vecNormSq (fkmRight k x) := hQ _
  have h1 : vecNormSq (fun i => Real.cos α * u i - Real.sin α * v i) +
      vecNormSq (fun i => Real.sin α * u i + Real.cos α * v i) =
      ((Real.cos α) ^ 2 + (Real.sin α) ^ 2) * (vecNormSq u + vecNormSq v) := by
    unfold vecNormSq
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1, Real.cos_sq_add_sin_sq α, one_mul, hu, hv]

lemma quarticFKMPhi_fkmSymMat_inv (k : ℕ) (α : ℝ)
    {Q : Fin (k + 2) → Fin (k + 2) → ℝ} (hQ : IsOrthogonalMatrix Q)
    (x : Fin (2 * k + 4) → ℝ) :
    (quarticFKMPhi k).val (matVecMul (fkmSymMat k α Q) x) = (quarticFKMPhi k).val x := by
  have hnorm := isOrthogonalMatrix_fkmSymMat k α hQ x
  rw [quarticFKMPhi_val, quarticFKMPhi_val, hnorm, matVecMul_fkmSymMat,
    fkmLeft_join, fkmRight_join]
  set z := fkmLeft k x
  set w := fkmRight k x
  set u := matVecMul Q z
  set v := matVecMul Q w
  have hu : vecNormSq u = vecNormSq z := hQ z
  have hv : vecNormSq v = vecNormSq w := hQ w
  have huv : vecDot u v = vecDot z w := isOrthogonalMatrix_vecDot hQ z w
  have hdiff :
      vecNormSq (fun i => Real.cos α * u i - Real.sin α * v i) -
        vecNormSq (fun i => Real.sin α * u i + Real.cos α * v i) =
      ((Real.cos α) ^ 2 - (Real.sin α) ^ 2) * (vecNormSq u - vecNormSq v) -
        2 * Real.cos α * Real.sin α * (2 * vecDot u v) := by
    unfold vecNormSq vecDot
    simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hdot2 :
      2 * vecDot (fun i => Real.cos α * u i - Real.sin α * v i)
        (fun i => Real.sin α * u i + Real.cos α * v i) =
      2 * Real.cos α * Real.sin α * (vecNormSq u - vecNormSq v) +
        ((Real.cos α) ^ 2 - (Real.sin α) ^ 2) * (2 * vecDot u v) := by
    unfold vecNormSq vecDot
    simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hdiff, hdot2, hu, hv, huv]
  have htrig := Real.cos_sq_add_sin_sq α
  set A := vecNormSq z - vecNormSq w
  set B := 2 * vecDot z w
  have hsq : (((Real.cos α) ^ 2 - (Real.sin α) ^ 2) * A - 2 * Real.cos α * Real.sin α * B) ^ 2 +
      (2 * Real.cos α * Real.sin α * A + ((Real.cos α) ^ 2 - (Real.sin α) ^ 2) * B) ^ 2 =
      ((Real.cos α) ^ 2 + (Real.sin α) ^ 2) ^ 2 * (A ^ 2 + B ^ 2) := by ring
  rw [hsq, htrig]; ring

lemma fkmSymMat_quarticFKMParam (k : ℕ) (α θ : ℝ)
    {Q : Fin (k + 2) → Fin (k + 2) → ℝ} (hQ : IsOrthogonalMatrix Q)
    (p : StiefelV2 k) :
    matVecMul (fkmSymMat k α Q) (quarticFKMParam k (θ, p)) =
      quarticFKMParam k (θ + α, stiefelLeftAct Q hQ p) := by
  rw [matVecMul_fkmSymMat]
  unfold quarticFKMParam stiefelLeftAct
  dsimp
  rw [fkmLeft_join, fkmRight_join]
  have hlin1 := matVecMul_linear Q (Real.cos θ * fkmR1 k) (-(Real.sin θ * fkmR2 k)) p.1.1 p.1.2
  have hlin2 := matVecMul_linear Q (Real.sin θ * fkmR1 k) (Real.cos θ * fkmR2 k) p.1.1 p.1.2
  have hz_eq : matVecMul Q (fun i => Real.cos θ * fkmR1 k * p.1.1 i - Real.sin θ * fkmR2 k * p.1.2 i) =
      fun i => Real.cos θ * fkmR1 k * matVecMul Q p.1.1 i -
        Real.sin θ * fkmR2 k * matVecMul Q p.1.2 i := by
    funext i
    have hi := congrFun hlin1 i
    have : (fun j => Real.cos θ * fkmR1 k * p.1.1 j - Real.sin θ * fkmR2 k * p.1.2 j) =
        (fun j => (Real.cos θ * fkmR1 k) * p.1.1 j + (-(Real.sin θ * fkmR2 k)) * p.1.2 j) := by
      funext j; ring
    rw [this, hi]; ring
  have hw_eq : matVecMul Q (fun i => Real.sin θ * fkmR1 k * p.1.1 i + Real.cos θ * fkmR2 k * p.1.2 i) =
      fun i => Real.sin θ * fkmR1 k * matVecMul Q p.1.1 i +
        Real.cos θ * fkmR2 k * matVecMul Q p.1.2 i := by
    funext i; exact congrFun hlin2 i
  rw [hz_eq, hw_eq]
  congr 1 <;> funext i <;> rw [Real.cos_add, Real.sin_add] <;> ring

/-- **Exact Measure Proportionality Between `minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)`
and `stiefelV2Integral k × cInt 0 (2π)` (`∀ k ≥ 1`)**. -/
theorem quarticFKM1k_integral_eq_stiefel {k : ℕ} (hk : 1 ≤ k)
    (f : (quarticFKM1k k hk).carrier → ℝ) (hf : Continuous f) :
    (2 * Real.pi * (stiefelV2Integral k).eval (fun _ => (1 : ℝ)) (pcont_const 1)) *
      (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval f hf =
    (minimalSurfaceRiemannianIntegral (quarticFKM1k k hk)).eval (fun _ => (1 : ℝ)) (pcont_const 1) *
      (stiefelV2Integral k).eval
        (fun p => cInt 0 (2 * Real.pi) (fun φ => f (quarticFKMCarrierParam k hk (φ, p))))
        (cInt_continuous_param (le_of_lt Real.two_pi_pos)
          (F := fun q : ℝ × StiefelV2 k => f (quarticFKMCarrierParam k hk q))
          (hf.comp (continuous_quarticFKMCarrierParam k hk))) := by
  let S := quarticFKM1k k hk
  let IM := minimalSurfaceRiemannianIntegral S
  let IV := stiefelV2Integral k
  let IH := haarParamIntegral (k + 1)
  let VM := IM.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  let VV := IV.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  let VH := IH.eval (fun _ => (1 : ℝ)) (pcont_const 1)
  have hVH_pos : 0 < VH := haarParamIntegral_vol_pos (k + 1)
  have h2pi_le : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  -- Average over `ξ ∈ HaarParam (k + 1)` and `α ∈ [0, 2π]`:
  let H : ℝ × (HaarParam (k + 1) × S.carrier) → ℝ := fun r =>
    let α := r.1
    let ξ := r.2.1
    let x := r.2.2
    let QT := matTranspose (haarMat (k + 1) ξ)
    let hQT := isOrthogonalMatrix_transpose (isOrthogonalMatrix_haarMat (k + 1) ξ)
    f ⟨matVecMul (fkmSymMat k α QT) x.1,
      (isOrthogonalMatrix_fkmSymMat k α hQT x.1).trans x.2.1,
      (quarticFKMPhi_fkmSymMat_inv k α hQT x.1).trans x.2.2⟩
  have hH_c : Continuous H := by
    refine hf.comp (Continuous.subtype_mk (continuous_pi (fun a => ?_)) _)
    refine continuous_finsetSum Finset.univ (fun b _ => ?_)
    have hM_c : Continuous (fun r : ℝ × (HaarParam (k + 1) × S.carrier) =>
        fkmSymMat k r.1 (matTranspose (haarMat (k + 1) r.2.1)) a b) := by
      unfold fkmSymMat matTranspose
      by_cases ha : a.1 < k + 2 <;> by_cases hb : b.1 < k + 2 <;> simp only [ha, hb, ↓reduceDIte]
      · exact (Real.continuous_cos.comp continuous_fst).mul
          ((continuous_haarMat (k + 1) _ _).comp (continuous_fst.comp continuous_snd))
      · exact ((Real.continuous_sin.comp continuous_fst).neg).mul
          ((continuous_haarMat (k + 1) _ _).comp (continuous_fst.comp continuous_snd))
      · exact (Real.continuous_sin.comp continuous_fst).mul
          ((continuous_haarMat (k + 1) _ _).comp (continuous_fst.comp continuous_snd))
      · exact (Real.continuous_cos.comp continuous_fst).mul
          ((continuous_haarMat (k + 1) _ _).comp (continuous_fst.comp continuous_snd))
    exact hM_c.mul ((continuous_apply b).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  -- Step 1: Integrate over `α ∈ [0, 2π]` first on `HaarParam (k + 1) × S.carrier`:
  let Jpair : HaarParam (k + 1) × S.carrier → ℝ := fun q =>
    cInt 0 (2 * Real.pi) (fun α => H (α, q))
  have hJpair_c : Continuous Jpair := cInt_continuous_param h2pi_le hH_c
  -- Integrate `Jpair` in BOTH orders over `(HaarParam (k + 1), S.carrier)` via `IM.comm_haarParam`:
  let Jswap : S.carrier × HaarParam (k + 1) → ℝ := fun q => Jpair (q.2, q.1)
  have hJswap_c : Continuous Jswap := hJpair_c.comp (continuous_snd.prodMk continuous_fst)
  have hcomm_HM := IM.comm_haarParam (k + 1) hJswap_c
  -- Order A (`RHS` of `hcomm_HM`): fixed `ξ`, integrate `Jpair(ξ, x)` over `x ∈ S.carrier`:
  have hOrderA_pt : ∀ ξ : HaarParam (k + 1),
      IM.eval (fun x => Jswap (x, ξ)) (gcont_slice_right hJswap_c ξ) =
        (2 * Real.pi) * IM.eval f hf := by
    intro ξ
    let Hξ : ℝ × S.carrier → ℝ := fun r => H (r.1, (ξ, r.2))
    have hHξ_c : Continuous Hξ :=
      hH_c.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have h1 := IM.cInt_comm h2pi_le hHξ_c
    have hα_inv : ∀ α : ℝ,
        IM.eval (fun x => Hξ (α, x)) (hHξ_c.comp (continuous_const.prodMk continuous_id)) =
          IM.eval f hf := by
      intro α
      let QT := matTranspose (haarMat (k + 1) ξ)
      have hQT := isOrthogonalMatrix_transpose (isOrthogonalMatrix_haarMat (k + 1) ξ)
      exact (IM.eval_congr _ _ (fun _ => rfl)).trans
        (minimalSurfaceRiemannianIntegral_orthogonal_inv S
          (isOrthogonalMatrix_fkmSymMat k α hQT)
          (quarticFKMPhi_fkmSymMat_inv k α hQT) f hf)
    refine (IM.eval_congr (gcont_slice_right hJswap_c ξ)
      (cInt_continuous_param h2pi_le hHξ_c) (fun _ => rfl)).trans (h1.trans ?_)
    rw [cInt_congr h2pi_le (fun α _ => hα_inv α), cInt_const]
    ring
  have hOrderA :
      IH.eval (fun ξ => IM.eval (fun x => Jswap (x, ξ)) (gcont_slice_right hJswap_c ξ))
        (IM.continuous_param (F := fun r : HaarParam (k + 1) × S.carrier => Jswap (r.2, r.1))
          (hJswap_c.comp (continuous_snd.prodMk continuous_fst))) =
      VH * ((2 * Real.pi) * IM.eval f hf) := by
    rw [IH.eval_congr _ (pcont_const ((2 * Real.pi) * IM.eval f hf)) hOrderA_pt, IH.eval_const]
    dsimp [VH]; ring
  -- Order B (`LHS` of `hcomm_HM`): fixed `x ∈ S.carrier`, integrate `Jpair(ξ, x)` over `ξ`:
  let gV : StiefelV2 k → ℝ := fun p =>
    cInt 0 (2 * Real.pi) (fun φ => f (quarticFKMCarrierParam k hk (φ, p)))
  have hgV_c : Continuous gV :=
    cInt_continuous_param h2pi_le
      (F := fun q : ℝ × StiefelV2 k => f (quarticFKMCarrierParam k hk q))
      (hf.comp (continuous_quarticFKMCarrierParam k hk))
  let FextV := tietzeExtendStiefelV2 k gV hgV_c
  let GV : (Fin (k + 2) → Fin (k + 2) → ℝ) → ℝ := fun M =>
    FextV ((fun a => ∑ b : Fin (k + 2), M a b * stdBasisVec 0 b),
           (fun a => ∑ b : Fin (k + 2), M a b * stdBasisVec 1 b))
  have hGV_c : Continuous GV :=
    FextV.continuous.comp
      ((continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
          (continuous_matEntry a b).mul continuous_const))).prodMk
       (continuous_pi (fun a => continuous_finsetSum Finset.univ (fun b _ =>
          (continuous_matEntry a b).mul continuous_const))))
  have hOrderB_pt : ∀ x : S.carrier,
      IH.eval (fun ξ => Jswap (x, ξ)) (gcont_slice_left hJswap_c x) =
        IH.eval (fun ξ => gV (haarOrbitBase k ξ)) (hgV_c.comp (continuous_haarOrbitBase k)) := by
    intro x
    obtain ⟨⟨θ, p⟩, hxp⟩ := exists_quarticFKMParam_eq hk x.2.1 x.2.2
    obtain ⟨⟨Qp, hQp, hQp_base⟩, _⟩ := exists_orth_frame_and_path_stiefelV2 hk p
    have hpt_ξ : ∀ ξ : HaarParam (k + 1),
        Jswap (x, ξ) = GV (matMul (matTranspose (haarMat (k + 1) ξ)) Qp) := by
      intro ξ
      let QT := matTranspose (haarMat (k + 1) ξ)
      have hQT := isOrthogonalMatrix_transpose (isOrthogonalMatrix_haarMat (k + 1) ξ)
      let q_ξ : StiefelV2 k := stiefelLeftAct QT hQT p
      have hα_eq : ∀ α : ℝ,
          H (α, (ξ, x)) = f (quarticFKMCarrierParam k hk (α + θ, q_ξ)) := by
        intro α; dsimp [H]
        congr 1; apply Subtype.ext
        change matVecMul (fkmSymMat k α QT) x.1 = quarticFKMParam k (α + θ, q_ξ)
        rw [← hxp, fkmSymMat_quarticFKMParam k α θ hQT p, add_comm θ α]
      have hper : ∀ φ : ℝ,
          f (quarticFKMCarrierParam k hk (φ + 2 * Real.pi, q_ξ)) =
            f (quarticFKMCarrierParam k hk (φ, q_ξ)) := by
        intro φ; congr 1; apply Subtype.ext
        exact quarticFKMParam_periodic k φ q_ξ
      have hshift : Jswap (x, ξ) = gV q_ξ := by
        change cInt 0 (2 * Real.pi) (fun α => H (α, (ξ, x))) = _
        rw [cInt_congr h2pi_le (fun α _ => hα_eq α)]
        exact cInt_periodic_shift h2pi_le
          (hf.comp ((continuous_quarticFKMCarrierParam k hk).comp
            (continuous_id.prodMk continuous_const)))
          hper θ
      rw [hshift]
      have hq_eq : q_ξ =
          stiefelLeftAct (matMul QT Qp) (isOrthogonalMatrix_matMul hQT hQp) (stiefelBaseFrame k) := by
        dsimp [q_ξ]; rw [← hQp_base]
        apply Subtype.ext; simp [stiefelLeftAct, matVecMul_mul]
      rw [hq_eq, ← tietzeExtendStiefelV2_eq k gV hgV_c]
      rfl
    have h1 : IH.eval (fun ξ => Jswap (x, ξ)) (gcont_slice_left hJswap_c x) =
        IH.eval (fun ξ => GV (matMul (matTranspose (haarMat (k + 1) ξ)) Qp))
          (hGV_c.comp ((continuous_matMul_right Qp).comp
            ((continuous_matTranspose (k + 2)).comp (continuous_haarMat_pi (k + 1))))) :=
      IH.eval_congr _ _ hpt_ξ
    have h2 := haarParamIntegral_transpose_right_orth_inv (k + 1) hQp GV hGV_c
    have h3 : IH.eval (fun ξ => GV (matTranspose (haarMat (k + 1) ξ)))
          (hGV_c.comp ((continuous_matTranspose (k + 2)).comp (continuous_haarMat_pi (k + 1)))) =
        IH.eval (fun ξ => gV (haarOrbitBase k ξ)) (hgV_c.comp (continuous_haarOrbitBase k)) :=
      IH.eval_congr _ _ (fun ξ => by
        rw [← tietzeExtendStiefelV2_eq k gV hgV_c (haarOrbitBase k ξ)]; rfl)
    exact h1.trans (h2.trans h3)
  have hOrderB :
      IM.eval (fun x => IH.eval (fun ξ => Jswap (x, ξ)) (gcont_slice_left hJswap_c x))
        (IH.continuous_param hJswap_c) =
      VM * IH.eval (fun ξ => gV (haarOrbitBase k ξ)) (hgV_c.comp (continuous_haarOrbitBase k)) := by
    rw [IM.eval_congr _
      (pcont_const (IH.eval (fun ξ => gV (haarOrbitBase k ξ))
        (hgV_c.comp (continuous_haarOrbitBase k))))
      hOrderB_pt, IM.eval_const]
    dsimp [VM]; ring
  have hpropV := stiefelV2Integral_eq_haarParam hk gV hgV_c
  -- Combine `hcomm_HM`, `hOrderA`, `hOrderB`, and `hpropV`, then cancel `VH > 0`:
  have hmul : VH * ((2 * Real.pi * VV) * IM.eval f hf) =
      VH * (VM * IV.eval gV hgV_c) := by
    have hAB : VM * IH.eval (fun ξ => gV (haarOrbitBase k ξ))
          (hgV_c.comp (continuous_haarOrbitBase k)) =
        VH * ((2 * Real.pi) * IM.eval f hf) := by
      linarith [hcomm_HM, hOrderA, hOrderB]
    have hPV : VH * IV.eval gV hgV_c =
        VV * IH.eval (fun ξ => gV (haarOrbitBase k ξ))
          (hgV_c.comp (continuous_haarOrbitBase k)) := hpropV
    calc VH * ((2 * Real.pi * VV) * IM.eval f hf)
        = VV * (VH * ((2 * Real.pi) * IM.eval f hf)) := by ring
      _ = VV * (VM * IH.eval (fun ξ => gV (haarOrbitBase k ξ))
            (hgV_c.comp (continuous_haarOrbitBase k))) := by rw [← hAB]
      _ = VM * (VV * IH.eval (fun ξ => gV (haarOrbitBase k ξ))
            (hgV_c.comp (continuous_haarOrbitBase k))) := by ring
      _ = VM * (VH * IV.eval gV hgV_c) := by rw [← hPV]
      _ = VH * (VM * IV.eval gV hgV_c) := by ring
  exact mul_left_cancel₀ (ne_of_gt hVH_pos) hmul

/-- Pullback directional derivatives `∂_φ (u ∘ Ψ_k)`, `∂_s|_{s=0} u(Ψ_k(φ, R_s p))`, and horizontal
Stiefel gradients `D₁(u ∘ Ψ_k)`, `D₂(u ∘ Ψ_k)` on `ℝ × StiefelV2 k`. -/
noncomputable def fkmPhiTangent (k : ℕ) (φ : ℝ) (p : StiefelV2 k) : Fin (2 * k + 4) → ℝ :=
  fkmJoin k
    (fun i => -Real.sin φ * fkmR1 k * p.1.1 i - Real.cos φ * fkmR2 k * p.1.2 i)
    (fun i => Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i)

noncomputable def fkmRotTangent (k : ℕ) (φ : ℝ) (p : StiefelV2 k) : Fin (2 * k + 4) → ℝ :=
  fkmJoin k
    (fun i => Real.cos φ * fkmR1 k * p.1.2 i + Real.sin φ * fkmR2 k * p.1.1 i)
    (fun i => Real.sin φ * fkmR1 k * p.1.2 i - Real.cos φ * fkmR2 k * p.1.1 i)

noncomputable def fkmPhiDeriv (k : ℕ)
    (du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ)
    (φ : ℝ) (p : StiefelV2 k) : ℝ :=
  vecDot (du (quarticFKMParam k (φ, p))) (fkmPhiTangent k φ p)

noncomputable def fkmRotDeriv (k : ℕ)
    (du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ)
    (φ : ℝ) (p : StiefelV2 k) : ℝ :=
  vecDot (du (quarticFKMParam k (φ, p))) (fkmRotTangent k φ p)

/-- Orthogonal projection of any vector `v ∈ ℝ^{k+2}` onto `span{e₁, e₂}^⊥`. -/
def stiefelHorizProj {k : ℕ} (p : StiefelV2 k) (v : Fin (k + 2) → ℝ) (i : Fin (k + 2)) : ℝ :=
  v i - vecDot v p.1.1 * p.1.1 i - vecDot v p.1.2 * p.1.2 i

lemma vecNormSq_stiefelHorizProj {k : ℕ} (p : StiefelV2 k) (v : Fin (k + 2) → ℝ) :
    vecNormSq v = (vecDot v p.1.1) ^ 2 + (vecDot v p.1.2) ^ 2 + vecNormSq (stiefelHorizProj p v) := by
  obtain ⟨he1, he2, he12⟩ := p.2
  have hgen : ∀ (c₁ c₂ : ℝ),
      vecNormSq (fun i => v i - c₁ * p.1.1 i - c₂ * p.1.2 i) =
        vecNormSq v + c₁ ^ 2 * vecNormSq p.1.1 + c₂ ^ 2 * vecNormSq p.1.2 -
          2 * c₁ * vecDot v p.1.1 - 2 * c₂ * vecDot v p.1.2 +
          2 * c₁ * c₂ * vecDot p.1.1 p.1.2 := by
    intro c₁ c₂
    unfold vecNormSq vecDot
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h1 : vecNormSq (stiefelHorizProj p v) =
      vecNormSq v + (vecDot v p.1.1) ^ 2 * vecNormSq p.1.1 +
      (vecDot v p.1.2) ^ 2 * vecNormSq p.1.2 -
      2 * (vecDot v p.1.1) * (vecDot v p.1.1) -
      2 * (vecDot v p.1.2) * (vecDot v p.1.2) +
      2 * (vecDot v p.1.1) * (vecDot v p.1.2) * vecDot p.1.1 p.1.2 :=
    hgen (vecDot v p.1.1) (vecDot v p.1.2)
  rw [h1, he1, he2, he12]; ring

noncomputable def fkmHorizontalD1 (k : ℕ)
    (du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ)
    (φ : ℝ) (p : StiefelV2 k) : Fin (k + 2) → ℝ :=
  let gZ := fkmLeft k (du (quarticFKMParam k (φ, p)))
  let gW := fkmRight k (du (quarticFKMParam k (φ, p)))
  stiefelHorizProj p (fun i => fkmR1 k * (Real.cos φ * gZ i + Real.sin φ * gW i))

noncomputable def fkmHorizontalD2 (k : ℕ)
    (du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ)
    (φ : ℝ) (p : StiefelV2 k) : Fin (k + 2) → ℝ :=
  let gZ := fkmLeft k (du (quarticFKMParam k (φ, p)))
  let gW := fkmRight k (du (quarticFKMParam k (φ, p)))
  stiefelHorizProj p (fun i => fkmR2 k * (-Real.sin φ * gZ i + Real.cos φ * gW i))

lemma quarticFKM1k_unitNormal_param {k : ℕ} (hk : 1 ≤ k) (φ : ℝ) (p : StiefelV2 k) :
    sphereUnitNormalVec (quarticFKMPhi k) (quarticFKMParam k (φ, p)) =
      fkmJoin k
        (fun i => -Real.cos φ * fkmR2 k * p.1.1 i - Real.sin φ * fkmR1 k * p.1.2 i)
        (fun i => -Real.sin φ * fkmR2 k * p.1.1 i + Real.cos φ * fkmR1 k * p.1.2 i) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  obtain ⟨_, _, hg_sq, _, _, hr1_sq, hr2_sq, _, hr_diff, hprod, _, _⟩ := fkm_radii_identities hk
  obtain ⟨he1, he2, he12⟩ := p.2
  let x := quarticFKMParam k (φ, p)
  obtain ⟨hx1, hx0⟩ := quarticFKMParam_mem hk (φ, p)
  obtain ⟨hdot_x, hsGrad_norm, _, _⟩ := quarticFKMPhi_regular_and_minimal hk x hx1 hx0
  have hsGrad_eq : sphereGradientVec (quarticFKMPhi k) x = (quarticFKMPhi k).grad x := by
    funext a; unfold sphereGradientVec
    have hd : (∑ j : Fin (2 * k + 4), (quarticFKMPhi k).grad x j * x j) = 0 := hdot_x
    rw [hd, zero_mul, sub_zero]
  have hwn : Real.sqrt (vecNormSq (sphereGradientVec (quarticFKMPhi k) x)) =
      4 * Real.sqrt (k : ℝ) / ((k : ℝ) + 1) := by
    rw [hsGrad_norm]
    have h1 : 16 * (k : ℝ) / ((k : ℝ) + 1) ^ 2 = (4 * Real.sqrt (k : ℝ) / ((k : ℝ) + 1)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hk_pos)]; norm_num
    rw [h1, Real.sqrt_sq (by positivity)]
  have hwn_ne : 4 * Real.sqrt (k : ℝ) / ((k : ℝ) + 1) ≠ 0 := by positivity
  -- Evaluate `q₀` and `q₁` at `x = quarticFKMParam k (φ, p)`:
  set z := fkmLeft k x
  set w := fkmRight k x
  have hz_def : z = fun i => Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i :=
    fkmLeft_join k _ _
  have hw_def : w = fun i => Real.sin φ * fkmR1 k * p.1.1 i + Real.cos φ * fkmR2 k * p.1.2 i :=
    fkmRight_join k _ _
  have hq0 : (fkmQ0 k).val x = ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k := by
    rw [(fkmQ0_val_grad k x).1]
    have hz_sq : vecNormSq z = (Real.cos φ) ^ 2 * (fkmR1 k) ^ 2 + (Real.sin φ) ^ 2 * (fkmR2 k) ^ 2 := by
      rw [hz_def]
      have h1 : vecNormSq (fun i => Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i) =
          (Real.cos φ * fkmR1 k) ^ 2 * vecNormSq p.1.1 +
          (Real.sin φ * fkmR2 k) ^ 2 * vecNormSq p.1.2 -
          2 * (Real.cos φ * fkmR1 k) * (Real.sin φ * fkmR2 k) * vecDot p.1.1 p.1.2 := by
        unfold vecNormSq vecDot
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1, he1, he2, he12]; ring
    have hw_sq : vecNormSq w = (Real.sin φ) ^ 2 * (fkmR1 k) ^ 2 + (Real.cos φ) ^ 2 * (fkmR2 k) ^ 2 := by
      rw [hw_def]
      have h1 : vecNormSq (fun i => Real.sin φ * fkmR1 k * p.1.1 i + Real.cos φ * fkmR2 k * p.1.2 i) =
          (Real.sin φ * fkmR1 k) ^ 2 * vecNormSq p.1.1 +
          (Real.cos φ * fkmR2 k) ^ 2 * vecNormSq p.1.2 +
          2 * (Real.sin φ * fkmR1 k) * (Real.cos φ * fkmR2 k) * vecDot p.1.1 p.1.2 := by
        unfold vecNormSq vecDot
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h1, he1, he2, he12]; ring
    change vecNormSq z - vecNormSq w = _
    rw [hz_sq, hw_sq]; linear_combination ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * hr_diff
  have hq1 : (fkmQ1 k).val x = 2 * Real.cos φ * Real.sin φ * fkmGamma k := by
    rw [(fkmQ1_val_grad k x).1]
    change 2 * vecDot z w = _
    rw [hz_def, hw_def]
    have h1 : vecDot (fun i => Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i)
          (fun i => Real.sin φ * fkmR1 k * p.1.1 i + Real.cos φ * fkmR2 k * p.1.2 i) =
        (Real.cos φ * Real.sin φ * (fkmR1 k) ^ 2) * vecNormSq p.1.1 -
        (Real.sin φ * Real.cos φ * (fkmR2 k) ^ 2) * vecNormSq p.1.2 +
        ((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * (fkmR1 k * fkmR2 k) * vecDot p.1.1 p.1.2 := by
      unfold vecNormSq vecDot
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, he1, he2, he12]; linear_combination 2 * Real.cos φ * Real.sin φ * hr_diff
  have hscale : 8 * fkmGamma k * (fkmR1 k * fkmR2 k) = 4 * Real.sqrt (k : ℝ) / ((k : ℝ) + 1) := by
    have h1 : 8 * fkmGamma k * (fkmR1 k * fkmR2 k) =
        4 * fkmGamma k * (2 * fkmR1 k * fkmR2 k) := by ring
    rw [h1, hprod]; unfold fkmGamma
    have hsq_k1 : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
      Real.mul_self_sqrt (le_of_lt hk1_pos)
    calc 4 * (1 / Real.sqrt ((k : ℝ) + 1)) * (Real.sqrt (k : ℝ) / Real.sqrt ((k : ℝ) + 1))
        = (4 * Real.sqrt (k : ℝ)) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by ring
      _ = 4 * Real.sqrt (k : ℝ) / ((k : ℝ) + 1) := by rw [hsq_k1]
  have htrig := Real.cos_sq_add_sin_sq φ
  have hR_val : (fkmR k).val x = 1 := (fkmR_val_grad k x).1.trans hx1
  rw [← fkmJoin_left_right k (sphereUnitNormalVec (quarticFKMPhi k) x)]
  congr 1 <;> funext i
  · unfold fkmLeft sphereUnitNormalVec
    rw [hwn, hsGrad_eq, (div_eq_iff hwn_ne), ← hscale]
    change fkmAlpha k * (2 * (fkmR k).val x * (fkmR k).grad x (fkmLeftIdx k i)) -
        (2 * (fkmQ0 k).val x * (fkmQ0 k).grad x (fkmLeftIdx k i) +
         2 * (fkmQ1 k).val x * (fkmQ1 k).grad x (fkmLeftIdx k i)) = _
    rw [hR_val, (fkmR_val_grad k x).2, (fkmQ0_val_grad k x).2, (fkmQ1_val_grad k x).2,
      fkmJoin_leftIdx, fkmJoin_leftIdx, hq0, hq1, ← hg_sq]
    change (fkmGamma k) ^ 2 * (2 * 1 * (2 * z i)) -
        (2 * (((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k) * (2 * z i) +
         2 * (2 * Real.cos φ * Real.sin φ * fkmGamma k) * (2 * w i)) = _
    rw [hz_def, hw_def]; dsimp
    calc (fkmGamma k) ^ 2 * (2 * 1 * (2 * (Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i))) -
          (2 * (((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k) *
              (2 * (Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i)) +
           2 * (2 * Real.cos φ * Real.sin φ * fkmGamma k) *
              (2 * (Real.sin φ * fkmR1 k * p.1.1 i + Real.cos φ * fkmR2 k * p.1.2 i)))
        = -8 * fkmGamma k * Real.cos φ * fkmR1 k * p.1.1 i *
            (((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 - fkmGamma k) / 2) -
          8 * fkmGamma k * Real.sin φ * fkmR2 k * p.1.2 i *
            (((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 + fkmGamma k) / 2) := by ring
      _ = -8 * fkmGamma k * Real.cos φ * fkmR1 k * p.1.1 i * (fkmR2 k) ^ 2 -
          8 * fkmGamma k * Real.sin φ * fkmR2 k * p.1.2 i * (fkmR1 k) ^ 2 := by
            rw [htrig, hr1_sq, hr2_sq]
      _ = (-Real.cos φ * fkmR2 k * p.1.1 i - Real.sin φ * fkmR1 k * p.1.2 i) *
            (8 * fkmGamma k * (fkmR1 k * fkmR2 k)) := by ring
  · unfold fkmRight sphereUnitNormalVec
    rw [hwn, hsGrad_eq, (div_eq_iff hwn_ne), ← hscale]
    change fkmAlpha k * (2 * (fkmR k).val x * (fkmR k).grad x (fkmRightIdx k i)) -
        (2 * (fkmQ0 k).val x * (fkmQ0 k).grad x (fkmRightIdx k i) +
         2 * (fkmQ1 k).val x * (fkmQ1 k).grad x (fkmRightIdx k i)) = _
    rw [hR_val, (fkmR_val_grad k x).2, (fkmQ0_val_grad k x).2, (fkmQ1_val_grad k x).2,
      fkmJoin_rightIdx, fkmJoin_rightIdx, hq0, hq1, ← hg_sq]
    change (fkmGamma k) ^ 2 * (2 * 1 * (2 * w i)) -
        (2 * (((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k) * (-2 * w i) +
         2 * (2 * Real.cos φ * Real.sin φ * fkmGamma k) * (2 * z i)) = _
    rw [hz_def, hw_def]; dsimp
    calc (fkmGamma k) ^ 2 * (2 * 1 * (2 * (Real.sin φ * fkmR1 k * p.1.1 i + Real.cos φ * fkmR2 k * p.1.2 i))) -
          (2 * (((Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) * fkmGamma k) *
              (-2 * (Real.sin φ * fkmR1 k * p.1.1 i + Real.cos φ * fkmR2 k * p.1.2 i)) +
           2 * (2 * Real.cos φ * Real.sin φ * fkmGamma k) *
              (2 * (Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i)))
        = -8 * fkmGamma k * Real.sin φ * fkmR1 k * p.1.1 i *
            (((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 - fkmGamma k) / 2) +
          8 * fkmGamma k * Real.cos φ * fkmR2 k * p.1.2 i *
            (((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 + fkmGamma k) / 2) := by ring
      _ = -8 * fkmGamma k * Real.sin φ * fkmR1 k * p.1.1 i * (fkmR2 k) ^ 2 +
          8 * fkmGamma k * Real.cos φ * fkmR2 k * p.1.2 i * (fkmR1 k) ^ 2 := by
            rw [htrig, hr1_sq, hr2_sq]
      _ = (-Real.sin φ * fkmR2 k * p.1.1 i + Real.cos φ * fkmR1 k * p.1.2 i) *
            (8 * fkmGamma k * (fkmR1 k * fkmR2 k)) := by ring

/-- **Exact Pointwise Tangential Gradient Decomposition on `M_{1,k}^{2k+2}` (`∀ k ≥ 1`)**:
For every vector field `du : ℝ^{2k+4} → ℝ^{2k+4}` and every `(φ, p) ∈ ℝ × StiefelV2 k`,
`|P_{M_{1,k}} du(Ψ_k(φ, p))|² = (∂_φ U)² + (√(k+1) ∂_s U + √k ∂_φ U)² + c₁ |D₁ U|² + c₂ |D₂ U|²`. -/
theorem quarticFKM1k_tangentialGradNormSq_param {k : ℕ} (hk : 1 ≤ k)
    (du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ)
    (φ : ℝ) (p : StiefelV2 k) :
    vecNormSq (fun a => ∑ b : Fin (2 * k + 4),
      tangentialProjectorEntry (quarticFKMPhi k) (quarticFKMParam k (φ, p)) a b *
        du (quarticFKMParam k (φ, p)) b) =
    (fkmPhiDeriv k du φ p) ^ 2 +
    (Real.sqrt ((k : ℝ) + 1) * fkmRotDeriv k du φ p +
      Real.sqrt (k : ℝ) * fkmPhiDeriv k du φ p) ^ 2 +
    fkmC1 k * vecNormSq (fkmHorizontalD1 k du φ p) +
    fkmC2 k * vecNormSq (fkmHorizontalD2 k du φ p) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  obtain ⟨_, _, _, hr1_pos, hr2_pos, _, _, hr_sum, hr_diff, hprod, _, _⟩ := fkm_radii_identities hk
  let x := quarticFKMParam k (φ, p)
  let V := du x
  obtain ⟨hx1, hx0⟩ := quarticFKMParam_mem hk (φ, p)
  have hreg := (quarticFKMPhi_regular_and_minimal hk x hx1 hx0).2.2.1
  obtain ⟨hnu1, hnux⟩ := sphereUnitNormal_normSq_and_orth (quarticFKMPhi k) hx1 hreg
  set nu := sphereUnitNormalVec (quarticFKMPhi k) x
  -- Step 1: Universal orthogonal-projector norm identity `|P V|² = |V|² - ⟨x, V⟩² - ⟨nu, V⟩²`:
  have hPV_vec : ∀ a : Fin (2 * k + 4),
      (∑ b : Fin (2 * k + 4), tangentialProjectorEntry (quarticFKMPhi k) x a b * V b) =
        V a - vecDot x V * x a - vecDot nu V * nu a := by
    intro a
    have hdelta : (∑ b : Fin (2 * k + 4), (if a = b then (1 : ℝ) else 0) * V b) = V a := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ b ∈ Finset.univ.erase a, (if a = b then (1 : ℝ) else 0) * V b = 0 :=
        Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
      rw [hoff, add_zero]; simp
    have hpt : ∀ b : Fin (2 * k + 4),
        tangentialProjectorEntry (quarticFKMPhi k) x a b * V b =
          (if a = b then (1 : ℝ) else 0) * V b - x a * (x b * V b) - nu a * (nu b * V b) := by
      intro b; unfold tangentialProjectorEntry; dsimp [nu]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, hdelta, ← Finset.mul_sum]
    unfold vecDot; ring
  have hPV_norm :
      vecNormSq (fun a => ∑ b, tangentialProjectorEntry (quarticFKMPhi k) x a b * V b) =
        vecNormSq V - (vecDot x V) ^ 2 - (vecDot nu V) ^ 2 := by
    simp_rw [hPV_vec]
    have hgen : ∀ (dx dn : ℝ),
        vecNormSq (fun a => V a - dx * x a - dn * nu a) =
          vecNormSq V + dx ^ 2 * vecNormSq x + dn ^ 2 * vecNormSq nu -
            2 * dx * vecDot x V - 2 * dn * vecDot nu V + 2 * dx * dn * vecDot nu x := by
      intro dx dn
      unfold vecNormSq vecDot
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have h1 := hgen (vecDot x V) (vecDot nu V)
    rw [h1, hx1, hnu1, hnux]; ring
  -- Step 2: Split `V = (gZ, gW)` along `span{e₁, e₂}` and `span{e₁, e₂}^⊥`:
  set gZ := fkmLeft k V
  set gW := fkmRight k V
  set z₁ := vecDot gZ p.1.1
  set z₂ := vecDot gZ p.1.2
  set w₁ := vecDot gW p.1.1
  set w₂ := vecDot gW p.1.2
  have hV_norm : vecNormSq V =
      z₁ ^ 2 + z₂ ^ 2 + w₁ ^ 2 + w₂ ^ 2 +
        vecNormSq (stiefelHorizProj p gZ) + vecNormSq (stiefelHorizProj p gW) := by
    rw [vecNormSq_fkm_split k V, vecNormSq_stiefelHorizProj p gZ, vecNormSq_stiefelHorizProj p gW]
    dsimp [gZ, gW, z₁, z₂, w₁, w₂]; ring
  have hdot_lin : ∀ (a₁ a₂ b₁ b₂ : ℝ),
      vecDot V
        (fkmJoin k (fun i => a₁ * p.1.1 i + a₂ * p.1.2 i)
                   (fun i => b₁ * p.1.1 i + b₂ * p.1.2 i)) =
        a₁ * z₁ + a₂ * z₂ + b₁ * w₁ + b₂ * w₂ := by
    intro a₁ a₂ b₁ b₂
    rw [← fkmJoin_left_right k V, vecDot_fkmJoin]
    dsimp [gZ, gW, z₁, z₂, w₁, w₂]; unfold vecDot
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hxV : vecDot x V =
      Real.cos φ * fkmR1 k * z₁ - Real.sin φ * fkmR2 k * z₂ +
        Real.sin φ * fkmR1 k * w₁ + Real.cos φ * fkmR2 k * w₂ := by
    rw [show vecDot x V = vecDot V x by unfold vecDot; simp_rw [mul_comm (x _)]]
    have hx_eq : x = fkmJoin k
        (fun i => (Real.cos φ * fkmR1 k) * p.1.1 i + (-Real.sin φ * fkmR2 k) * p.1.2 i)
        (fun i => (Real.sin φ * fkmR1 k) * p.1.1 i + (Real.cos φ * fkmR2 k) * p.1.2 i) := by
      unfold x quarticFKMParam; congr 1; funext i; ring
    rw [hx_eq, hdot_lin]; ring
  have hnuV : vecDot nu V =
      -Real.cos φ * fkmR2 k * z₁ - Real.sin φ * fkmR1 k * z₂ -
        Real.sin φ * fkmR2 k * w₁ + Real.cos φ * fkmR1 k * w₂ := by
    rw [show vecDot nu V = vecDot V nu by unfold vecDot; simp_rw [mul_comm (nu _)]]
    have hnu_eq : nu = fkmJoin k
        (fun i => (-Real.cos φ * fkmR2 k) * p.1.1 i + (-Real.sin φ * fkmR1 k) * p.1.2 i)
        (fun i => (-Real.sin φ * fkmR2 k) * p.1.1 i + (Real.cos φ * fkmR1 k) * p.1.2 i) := by
      dsimp [nu, x]; rw [quarticFKM1k_unitNormal_param hk φ p]; congr 1; funext i; ring
    rw [hnu_eq, hdot_lin]; ring
  have hphiV : fkmPhiDeriv k du φ p =
      -Real.sin φ * fkmR1 k * z₁ - Real.cos φ * fkmR2 k * z₂ +
        Real.cos φ * fkmR1 k * w₁ - Real.sin φ * fkmR2 k * w₂ := by
    unfold fkmPhiDeriv fkmPhiTangent
    have h1 : fkmJoin k
        (fun i => -Real.sin φ * fkmR1 k * p.1.1 i - Real.cos φ * fkmR2 k * p.1.2 i)
        (fun i => Real.cos φ * fkmR1 k * p.1.1 i - Real.sin φ * fkmR2 k * p.1.2 i) =
      fkmJoin k
        (fun i => (-Real.sin φ * fkmR1 k) * p.1.1 i + (-Real.cos φ * fkmR2 k) * p.1.2 i)
        (fun i => (Real.cos φ * fkmR1 k) * p.1.1 i + (-Real.sin φ * fkmR2 k) * p.1.2 i) := by
      congr 1 <;> funext i <;> ring
    change vecDot V _ = _
    rw [h1, hdot_lin]; ring
  have hrotV : fkmRotDeriv k du φ p =
      Real.sin φ * fkmR2 k * z₁ + Real.cos φ * fkmR1 k * z₂ -
        Real.cos φ * fkmR2 k * w₁ + Real.sin φ * fkmR1 k * w₂ := by
    unfold fkmRotDeriv fkmRotTangent
    have h1 : fkmJoin k
        (fun i => Real.cos φ * fkmR1 k * p.1.2 i + Real.sin φ * fkmR2 k * p.1.1 i)
        (fun i => Real.sin φ * fkmR1 k * p.1.2 i - Real.cos φ * fkmR2 k * p.1.1 i) =
      fkmJoin k
        (fun i => (Real.sin φ * fkmR2 k) * p.1.1 i + (Real.cos φ * fkmR1 k) * p.1.2 i)
        (fun i => (-Real.cos φ * fkmR2 k) * p.1.1 i + (Real.sin φ * fkmR1 k) * p.1.2 i) := by
      congr 1 <;> funext i <;> ring
    change vecDot V _ = _
    rw [h1, hdot_lin]; ring
  -- Step 3: Exact linear relations `√(k+1) r₂ - √k r₁ = -r₂` and `√(k+1) r₁ - √k r₂ = r₁`:
  have hab_rel :
      Real.sqrt ((k : ℝ) + 1) * fkmR2 k - Real.sqrt (k : ℝ) * fkmR1 k = -fkmR2 k ∧
      Real.sqrt ((k : ℝ) + 1) * fkmR1 k - Real.sqrt (k : ℝ) * fkmR2 k = fkmR1 k := by
    have hne_s : Real.sqrt ((k : ℝ) + 1) ≠ 0 := by positivity
    have hγ_mul : Real.sqrt ((k : ℝ) + 1) * fkmGamma k = 1 := by
      unfold fkmGamma; exact mul_one_div_cancel hne_s
    have h1 : Real.sqrt ((k : ℝ) + 1) * (fkmR1 k) ^ 2 -
        Real.sqrt ((k : ℝ) + 1) * (fkmR2 k) ^ 2 = 1 := by
      calc Real.sqrt ((k : ℝ) + 1) * (fkmR1 k) ^ 2 - Real.sqrt ((k : ℝ) + 1) * (fkmR2 k) ^ 2
          = Real.sqrt ((k : ℝ) + 1) * ((fkmR1 k) ^ 2 - (fkmR2 k) ^ 2) := by ring
        _ = 1 := by rw [hr_diff, hγ_mul]
    have h2 : 2 * fkmR1 k * fkmR2 k * Real.sqrt ((k : ℝ) + 1) = Real.sqrt (k : ℝ) := by
      rw [hprod]; exact div_mul_cancel₀ _ hne_s
    constructor
    · linear_combination
        fkmR1 k * h2 -
        (Real.sqrt ((k : ℝ) + 1) * fkmR2 k) * hr_sum -
        fkmR2 k * h1
    · linear_combination
        fkmR2 k * h2 -
        (Real.sqrt ((k : ℝ) + 1) * fkmR1 k) * hr_sum +
        fkmR1 k * h1
  set T2_dot : ℝ :=
    -Real.sin φ * fkmR2 k * z₁ + Real.cos φ * fkmR1 k * z₂ +
      Real.cos φ * fkmR2 k * w₁ + Real.sin φ * fkmR1 k * w₂
  have hT2_eq :
      Real.sqrt ((k : ℝ) + 1) * fkmRotDeriv k du φ p +
        Real.sqrt (k : ℝ) * fkmPhiDeriv k du φ p = T2_dot := by
    rw [hrotV, hphiV]; dsimp [T2_dot]
    linear_combination
      (Real.sin φ * z₁ - Real.cos φ * w₁) * hab_rel.1 +
      (Real.cos φ * z₂ + Real.sin φ * w₂) * hab_rel.2
  have htrig := Real.cos_sq_add_sin_sq φ
  have h4sq :
      (vecDot x V) ^ 2 + (vecDot nu V) ^ 2 + (fkmPhiDeriv k du φ p) ^ 2 + T2_dot ^ 2 =
        z₁ ^ 2 + z₂ ^ 2 + w₁ ^ 2 + w₂ ^ 2 := by
    rw [hxV, hnuV, hphiV]; dsimp [T2_dot]
    calc (Real.cos φ * fkmR1 k * z₁ - Real.sin φ * fkmR2 k * z₂ +
            Real.sin φ * fkmR1 k * w₁ + Real.cos φ * fkmR2 k * w₂) ^ 2 +
          (-Real.cos φ * fkmR2 k * z₁ - Real.sin φ * fkmR1 k * z₂ -
            Real.sin φ * fkmR2 k * w₁ + Real.cos φ * fkmR1 k * w₂) ^ 2 +
          (-Real.sin φ * fkmR1 k * z₁ - Real.cos φ * fkmR2 k * z₂ +
            Real.cos φ * fkmR1 k * w₁ - Real.sin φ * fkmR2 k * w₂) ^ 2 +
          (-Real.sin φ * fkmR2 k * z₁ + Real.cos φ * fkmR1 k * z₂ +
            Real.cos φ * fkmR2 k * w₁ + Real.sin φ * fkmR1 k * w₂) ^ 2
        = ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) * ((fkmR1 k) ^ 2 + (fkmR2 k) ^ 2) *
            (z₁ ^ 2 + z₂ ^ 2 + w₁ ^ 2 + w₂ ^ 2) := by ring
      _ = z₁ ^ 2 + z₂ ^ 2 + w₁ ^ 2 + w₂ ^ 2 := by rw [htrig, hr_sum]; ring
  -- Step 4: Horizontal Stiefel terms `c₁ |D₁|² + c₂ |D₂|² = |gZ^⊥|² + |gW^⊥|²`:
  have hD1_eq : fkmHorizontalD1 k du φ p =
      fun i => fkmR1 k * (Real.cos φ * stiefelHorizProj p gZ i +
        Real.sin φ * stiefelHorizProj p gW i) := by
    funext i; unfold fkmHorizontalD1 stiefelHorizProj
    dsimp [gZ, gW, x, V]
    have hd1 : vecDot (fun j => fkmR1 k * (Real.cos φ * gZ j + Real.sin φ * gW j)) p.1.1 =
        fkmR1 k * (Real.cos φ * vecDot gZ p.1.1 + Real.sin φ * vecDot gW p.1.1) := by
      unfold vecDot; simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hd2 : vecDot (fun j => fkmR1 k * (Real.cos φ * gZ j + Real.sin φ * gW j)) p.1.2 =
        fkmR1 k * (Real.cos φ * vecDot gZ p.1.2 + Real.sin φ * vecDot gW p.1.2) := by
      unfold vecDot; simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hd1, hd2]; ring
  have hD2_eq : fkmHorizontalD2 k du φ p =
      fun i => fkmR2 k * (-Real.sin φ * stiefelHorizProj p gZ i +
        Real.cos φ * stiefelHorizProj p gW i) := by
    funext i; unfold fkmHorizontalD2 stiefelHorizProj
    dsimp [gZ, gW, x, V]
    have hd1 : vecDot (fun j => fkmR2 k * (-Real.sin φ * gZ j + Real.cos φ * gW j)) p.1.1 =
        fkmR2 k * (-Real.sin φ * vecDot gZ p.1.1 + Real.cos φ * vecDot gW p.1.1) := by
      unfold vecDot; simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have hd2 : vecDot (fun j => fkmR2 k * (-Real.sin φ * gZ j + Real.cos φ * gW j)) p.1.2 =
        fkmR2 k * (-Real.sin φ * vecDot gZ p.1.2 + Real.cos φ * vecDot gW p.1.2) := by
      unfold vecDot; simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hd1, hd2]; ring
  have hhoriz_sum :
      fkmC1 k * vecNormSq (fkmHorizontalD1 k du φ p) +
        fkmC2 k * vecNormSq (fkmHorizontalD2 k du φ p) =
      vecNormSq (stiefelHorizProj p gZ) + vecNormSq (stiefelHorizProj p gW) := by
    rw [hD1_eq, hD2_eq]
    unfold fkmC1 fkmC2 vecNormSq
    have hr1_sq_ne : (fkmR1 k) ^ 2 ≠ 0 := ne_of_gt (pow_pos hr1_pos 2)
    have hr2_sq_ne : (fkmR2 k) ^ 2 ≠ 0 := ne_of_gt (pow_pos hr2_pos 2)
    have hp1 : (1 / (fkmR1 k) ^ 2) *
        (∑ i, (fkmR1 k * (Real.cos φ * stiefelHorizProj p gZ i +
          Real.sin φ * stiefelHorizProj p gW i)) ^ 2) =
        ∑ i, (Real.cos φ * stiefelHorizProj p gZ i +
          Real.sin φ * stiefelHorizProj p gW i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      field_simp [hr1_sq_ne]
    have hp2 : (1 / (fkmR2 k) ^ 2) *
        (∑ i, (fkmR2 k * (-Real.sin φ * stiefelHorizProj p gZ i +
          Real.cos φ * stiefelHorizProj p gW i)) ^ 2) =
        ∑ i, (-Real.sin φ * stiefelHorizProj p gZ i +
          Real.cos φ * stiefelHorizProj p gW i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      field_simp [hr2_sq_ne]
    rw [hp1, hp2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    calc (Real.cos φ * stiefelHorizProj p gZ i + Real.sin φ * stiefelHorizProj p gW i) ^ 2 +
          (-Real.sin φ * stiefelHorizProj p gZ i + Real.cos φ * stiefelHorizProj p gW i) ^ 2
        = ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) *
            ((stiefelHorizProj p gZ i) ^ 2 + (stiefelHorizProj p gW i) ^ 2) := by ring
      _ = (stiefelHorizProj p gZ i) ^ 2 + (stiefelHorizProj p gW i) ^ 2 := by rw [htrig, one_mul]
  rw [hPV_norm, hV_norm, hT2_eq]
  linarith [h4sq, hhoriz_sum]

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
