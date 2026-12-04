import TruthMines.LuQiKengBergmanZeros.CauchyPolydisc
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Bergman Space, Bergman Kernel, and the Boas Problem 5 Domain Family `D_{a,e}`

This module gives the core definitions and foundational statements for the formalization of
Theorem 1.2(a) from `papers/lu-qi-keng-bergman-kernel-zeros/main.tex` (resolving Boas 2000
Problem 5):

* `bergmanSubspace Ω`: the Bergman space $A^2(\Omega)$ of square-integrable holomorphic functions
  on $\Omega \subseteq \mathbb{C}^2$, defined directly as a submodule of
  `MeasureTheory.Lp ℂ 2 (volume.restrict Ω)` via Mathlib's `DifferentiableOn ℂ`.
* `bergmanSubspace_isClosed`: $A^2(\Omega)$ is a closed subspace of $L^2(\Omega)$, hence a
  complex Hilbert space.
* `bergmanEvalCLM`: bounded point evaluation $\mathrm{ev}_p : A^2(\Omega) \to_L \mathbb{C}$
  for every $p \in \Omega$.
* `bergmanKernelFun` and `bergmanKernel`: the Bergman reproducing kernel $K_\Omega(\zeta, \eta)$
  constructed via the Riesz representation theorem (`InnerProductSpace.toDual ℂ`), together with
  the reproducing property `bergmanKernel_reproducing` and uniqueness
  `bergmanKernel_unique_reproducing`.
* `bergmanDomain a e` and `boasDomain e`: the family of bounded open connected convex domains
  $D_{a,e} = \{(z, w) \in \mathbb{C}^2 : |z| + |w| < 1 \land (1 - e)|\operatorname{Im} z| + |w| < 1 - ae\}$
  and $D_e = D_{3/4, e}$, together with their basic geometric properties.
* `BoasDomainZeroFamilyStatement` and `BoasProblem5Statement`: the exact target statements proved in
  `Main.lean`.
-/

open MeasureTheory Complex Filter Topology
open scoped Real

namespace TruthMines.LuQiKengBergmanZeros

/-! ### The Bergman space `A²(Ω)` -/

/-- The Bergman space $A^2(\Omega)$ as a `ℂ`-submodule of `Lp ℂ 2 (volume.restrict Ω)`:
equivalence classes in $L^2(\Omega)$ admitting a holomorphic representative on $\Omega$. -/
def bergmanSubspace (Ω : Set (ℂ × ℂ)) : Submodule ℂ (Lp ℂ 2 (volume.restrict Ω)) where
  carrier := {f | ∃ F : ℂ × ℂ → ℂ, DifferentiableOn ℂ F Ω ∧
    (f : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω] F}
  zero_mem' := ⟨0, differentiableOn_const 0, Lp.coeFn_zero ℂ 2 (volume.restrict Ω)⟩
  add_mem' := by
    rintro f g ⟨F, hF, hEqF⟩ ⟨G, hG, hEqG⟩
    refine ⟨F + G, hF.add hG, ?_⟩
    filter_upwards [Lp.coeFn_add f g, hEqF, hEqG] with p hp hFp hGp
    change ((f + g : Lp ℂ 2 (volume.restrict Ω)) : ℂ × ℂ → ℂ) p = F p + G p
    rw [hp, Pi.add_apply, hFp, hGp]
  smul_mem' := by
    rintro c f ⟨F, hF, hEqF⟩
    refine ⟨c • F, hF.const_smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, hEqF] with p hp hFp
    simp [hp, hFp]

/-- The canonical holomorphic representative of an element `f : bergmanSubspace Ω`. -/
noncomputable def bergmanRepFun {Ω : Set (ℂ × ℂ)} (f : bergmanSubspace Ω) : ℂ × ℂ → ℂ :=
  Classical.choose f.2

lemma bergmanRepFun_differentiableOn {Ω : Set (ℂ × ℂ)} (f : bergmanSubspace Ω) :
    DifferentiableOn ℂ (bergmanRepFun f) Ω :=
  (Classical.choose_spec f.2).1

lemma bergmanRepFun_ae_eq {Ω : Set (ℂ × ℂ)} (f : bergmanSubspace Ω) :
    (f.1 : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω] bergmanRepFun f :=
  (Classical.choose_spec f.2).2

/-- Uniqueness of the holomorphic representative on an open set `Ω`. -/
lemma bergmanRepFun_eq_of_differentiableOn {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (f : bergmanSubspace Ω) {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω)
    (hEq : (f.1 : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω] F) {p : ℂ × ℂ} (hp : p ∈ Ω) :
    bergmanRepFun f p = F p :=
  eqOn_of_ae_eq_of_continuousOn hΩ (bergmanRepFun_differentiableOn f).continuousOn hF.continuousOn
    ((bergmanRepFun_ae_eq f).symm.trans hEq) hp

lemma bergmanRepFun_zero {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) {p : ℂ × ℂ} (hp : p ∈ Ω) :
    bergmanRepFun (0 : bergmanSubspace Ω) p = 0 :=
  bergmanRepFun_eq_of_differentiableOn hΩ 0 (differentiableOn_const 0)
    (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)) hp

lemma bergmanRepFun_add {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (f g : bergmanSubspace Ω) {p : ℂ × ℂ} (hp : p ∈ Ω) :
    bergmanRepFun (f + g) p = bergmanRepFun f p + bergmanRepFun g p := by
  have hdiff : DifferentiableOn ℂ (bergmanRepFun f + bergmanRepFun g) Ω :=
    (bergmanRepFun_differentiableOn f).add (bergmanRepFun_differentiableOn g)
  have hEq : ((f + g : bergmanSubspace Ω).1 : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω]
      (bergmanRepFun f + bergmanRepFun g) := by
    filter_upwards [Lp.coeFn_add f.1 g.1, bergmanRepFun_ae_eq f, bergmanRepFun_ae_eq g] with q hq hf hg
    change ((f.1 + g.1 : Lp ℂ 2 (volume.restrict Ω)) : ℂ × ℂ → ℂ) q = bergmanRepFun f q + bergmanRepFun g q
    rw [hq, Pi.add_apply, hf, hg]
  exact bergmanRepFun_eq_of_differentiableOn hΩ (f + g) hdiff hEq hp

lemma bergmanRepFun_smul {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (c : ℂ) (f : bergmanSubspace Ω) {p : ℂ × ℂ} (hp : p ∈ Ω) :
    bergmanRepFun (c • f) p = c * bergmanRepFun f p := by
  have hdiff : DifferentiableOn ℂ (c • bergmanRepFun f) Ω :=
    (bergmanRepFun_differentiableOn f).const_smul c
  have hEq : ((c • f : bergmanSubspace Ω).1 : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω]
      (c • bergmanRepFun f) := by
    filter_upwards [Lp.coeFn_smul c f.1, bergmanRepFun_ae_eq f] with q hq hf
    simp [hq, hf]
  simpa [Pi.smul_apply, smul_eq_mul] using
    bergmanRepFun_eq_of_differentiableOn hΩ (c • f) hdiff hEq hp

/-- Construct an element of `bergmanSubspace Ω` from an explicit holomorphic $L^2$ function. -/
noncomputable def toBergmanSubspace {Ω : Set (ℂ × ℂ)} (F : ℂ × ℂ → ℂ)
    (hF : DifferentiableOn ℂ F Ω) (hMem : MemLp F 2 (volume.restrict Ω)) :
    bergmanSubspace Ω :=
  ⟨hMem.toLp F, F, hF, hMem.coeFn_toLp⟩

lemma bergmanRepFun_toBergmanSubspace {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω) (hMem : MemLp F 2 (volume.restrict Ω))
    {p : ℂ × ℂ} (hp : p ∈ Ω) :
    bergmanRepFun (toBergmanSubspace F hF hMem) p = F p :=
  bergmanRepFun_eq_of_differentiableOn hΩ (toBergmanSubspace F hF hMem) hF hMem.coeFn_toLp hp

/-! ### Closedness of `A²(Ω)` -/

/-- For any open set `Ω ⊆ ℂ × ℂ`, the Bergman space `A²(Ω)` is a closed subspace of `L²(Ω)`. -/
theorem bergmanSubspace_isClosed {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) :
    IsClosed (bergmanSubspace Ω : Set (Lp ℂ 2 (volume.restrict Ω))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  let F : ℕ → ℂ × ℂ → ℂ := fun n ↦ bergmanRepFun ⟨u n, hu n⟩
  have hF : ∀ n, DifferentiableOn ℂ (F n) Ω := fun n ↦ bergmanRepFun_differentiableOn ⟨u n, hu n⟩
  have hEq : ∀ n, (u n : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω] F n :=
    fun n ↦ bergmanRepFun_ae_eq ⟨u n, hu n⟩
  have hu_cauchy : CauchySeq u := hlim.cauchySeq
  -- Local uniform Cauchy bound on every closed ball with double radius inside Ω
  have hdiff_bound : ∀ {p : ℂ × ℂ} {r : ℝ}, 0 < r → Metric.ball p (2 * r) ⊆ Ω →
      ∀ m n, ∀ q ∈ Metric.closedBall p r,
        ‖F m q - F n q‖ ≤ (Real.pi * r ^ 2)⁻¹ * ‖u m - u n‖ := by
    intro p r hr hsub m n q hq
    have hq_ball : Metric.ball q r ⊆ Ω := by
      intro x hx
      apply hsub
      rw [Metric.mem_ball] at hx ⊢
      rw [Metric.mem_closedBall] at hq
      calc dist x p ≤ dist x q + dist q p := dist_triangle _ _ _
        _ < r + r := by linarith
        _ = 2 * r := by ring
    have hEq_sub : ((u m - u n : Lp ℂ 2 (volume.restrict Ω)) : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω]
        (fun x ↦ F m x - F n x) := by
      filter_upwards [Lp.coeFn_sub (u m) (u n), hEq m, hEq n] with x hx hm hn
      rw [hx, Pi.sub_apply, hm, hn]
    exact polydisc_L2_eval_bound ((hF m).sub (hF n)) hEq_sub hr hq_ball
  -- Pointwise convergence on Ω
  have hpt_exists : ∀ p ∈ Ω, ∃ c : ℂ, Tendsto (fun n ↦ F n p) atTop (𝓝 c) := by
    intro p hp
    rcases Metric.isOpen_iff.mp hΩ p hp with ⟨R, hR, hballR⟩
    have hr : 0 < R / 2 := by positivity
    have hball2r : Metric.ball p (2 * (R / 2)) ⊆ Ω := by
      simpa [show 2 * (R / 2) = R by ring] using hballR
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases Metric.cauchySeq_iff.mp hu_cauchy ((Real.pi * (R / 2) ^ 2) * ε) (by positivity) with
      ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hdiff_bound hr hball2r m n p (Metric.mem_closedBall_self hr.le)
    have h2 : ‖u m - u n‖ < Real.pi * (R / 2) ^ 2 * ε := by
      simpa [dist_eq_norm] using hN m hm n hn
    calc
      ‖F m p - F n p‖ ≤ (Real.pi * (R / 2) ^ 2)⁻¹ * ‖u m - u n‖ := h1
      _ < (Real.pi * (R / 2) ^ 2)⁻¹ * (Real.pi * (R / 2) ^ 2 * ε) := by
          exact mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε := by
          have hne : Real.pi * (R / 2) ^ 2 ≠ 0 := by positivity
          field_simp [hne]
  let G : ℂ × ℂ → ℂ := fun p ↦ limUnder atTop (fun n ↦ F n p)
  have hG_pt : ∀ p ∈ Ω, Tendsto (fun n ↦ F n p) atTop (𝓝 (G p)) := by
    intro p hp
    exact tendsto_nhds_limUnder (hpt_exists p hp)
  -- Uniform convergence on closed balls inside Ω
  have hunif : ∀ p ∈ Ω, ∃ r > 0, Metric.closedBall p r ⊆ Ω ∧
      TendstoUniformlyOn F G atTop (Metric.closedBall p r) := by
    intro p hp
    rcases Metric.isOpen_iff.mp hΩ p hp with ⟨R, hR, hballR⟩
    let r := R / 2
    have hr : 0 < r := by positivity
    have hball2r : Metric.ball p (2 * r) ⊆ Ω := by
      simpa [r, show 2 * (R / 2) = R by ring] using hballR
    have hsub : Metric.closedBall p r ⊆ Ω :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball2r
    refine ⟨r, hr, hsub, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases Metric.cauchySeq_iff.mp hu_cauchy ((Real.pi * r ^ 2) * (ε / 2)) (by positivity) with
      ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn q hq ↦ ?_⟩
    rw [dist_eq_norm]
    have hbound_m : ∀ m ≥ N, ‖F m q - F n q‖ ≤ ε / 2 := by
      intro m hm
      have h1 := hdiff_bound hr hball2r m n q hq
      have h2 : ‖u m - u n‖ < Real.pi * r ^ 2 * (ε / 2) := by
        simpa [dist_eq_norm] using hN m hm n hn
      have hne : Real.pi * r ^ 2 ≠ 0 := by positivity
      calc
        ‖F m q - F n q‖ ≤ (Real.pi * r ^ 2)⁻¹ * ‖u m - u n‖ := h1
        _ ≤ (Real.pi * r ^ 2)⁻¹ * (Real.pi * r ^ 2 * (ε / 2)) :=
            mul_le_mul_of_nonneg_left h2.le (by positivity)
        _ = ε / 2 := by field_simp [hne]
    have htend_q : Tendsto (fun m ↦ ‖F m q - F n q‖) atTop (𝓝 ‖G q - F n q‖) :=
      ((hG_pt q (hsub hq)).sub tendsto_const_nhds).norm
    have hle : ‖G q - F n q‖ ≤ ε / 2 :=
      le_of_tendsto htend_q (Filter.eventually_atTop.mpr ⟨N, hbound_m⟩)
    linarith
  have hG_diff : DifferentiableOn ℂ G Ω :=
    differentiableOn_of_uniformLimit_on_closedBall hF hunif
  -- Show f =ᵐ[volume.restrict Ω] G on each small ball, then glue via countable basis
  have hball_ae : ∀ p ∈ Ω, ∀ r > 0, Metric.closedBall p r ⊆ Ω →
      TendstoUniformlyOn F G atTop (Metric.closedBall p r) →
      (f : ℂ × ℂ → ℂ) =ᵐ[volume.restrict (Metric.ball p r)] G := by
    intro p _ r hr hsub htu
    let B := Metric.ball p r
    have hB_sub : B ⊆ Ω := Metric.ball_subset_closedBall.trans hsub
    have hvolB_lt : volume B < ⊤ := by
      have hprod : B = Metric.ball p.1 r ×ˢ Metric.ball p.2 r := ball_prod_eq
      rw [hprod, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
    have hG_meas : AEStronglyMeasurable G (volume.restrict B) :=
      (hG_diff.continuousOn.mono hB_sub).aestronglyMeasurable Metric.isOpen_ball.measurableSet
    have hzero : eLpNorm (fun q ↦ (f : ℂ × ℂ → ℂ) q - G q) 2 (volume.restrict B) = 0 := by
      refine le_antisymm ?_ bot_le
      refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ ↦ ?_)
      rw [zero_add]
      let δ : ℝ := (ε : ℝ)
      have hδ : 0 < δ := by exact_mod_cast hε
      let Mvol : ℝ := ((volume B).toReal) ^ (1 / 2 : ℝ) + 1
      have hMvol : 0 < Mvol := by positivity
      have hev1 : ∀ᶠ n in atTop, ‖f - u n‖ < δ / 2 := by
        have hdist : Tendsto (fun n ↦ dist (u n) f) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp hlim
        have hlt := hdist.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))
        filter_upwards [hlt] with n hn
        simpa [dist_eq_norm, norm_sub_rev] using hn
      have hev2 : ∀ᶠ n in atTop, ∀ q ∈ Metric.closedBall p r,
          ‖F n q - G q‖ < δ / (2 * Mvol) := by
        have h1 := Metric.tendstoUniformlyOn_iff.mp htu (δ / (2 * Mvol)) (by positivity)
        filter_upwards [h1] with n hn q hq
        simpa [dist_eq_norm, norm_sub_rev] using hn q hq
      rcases (hev1.and hev2).exists with ⟨n, hn1, hn2⟩
      have hFn_meas : AEStronglyMeasurable (F n) (volume.restrict B) :=
        ((hF n).continuousOn.mono hB_sub).aestronglyMeasurable Metric.isOpen_ball.measurableSet
      have htri :
          eLpNorm (fun q ↦ (f : ℂ × ℂ → ℂ) q - G q) 2 (volume.restrict B) ≤
          eLpNorm (fun q ↦ (f : ℂ × ℂ → ℂ) q - F n q) 2 (volume.restrict B) +
          eLpNorm (fun q ↦ F n q - G q) 2 (volume.restrict B) := by
        have hfun : (fun q ↦ (f : ℂ × ℂ → ℂ) q - G q) =
            (fun q ↦ (f : ℂ × ℂ → ℂ) q - F n q) + (fun q ↦ F n q - G q) := by
          ext q; simp
        rw [hfun]
        exact eLpNorm_add_le (by norm_num)
      have hpart1 :
          eLpNorm (fun q ↦ (f : ℂ × ℂ → ℂ) q - F n q) 2 (volume.restrict B) ≤
            ENNReal.ofReal (δ / 2) := by
        have hEq_sub : (fun q ↦ (f : ℂ × ℂ → ℂ) q - F n q) =ᵐ[volume.restrict Ω]
            ((f - u n : Lp ℂ 2 (volume.restrict Ω)) : ℂ × ℂ → ℂ) := by
          filter_upwards [Lp.coeFn_sub f (u n), hEq n] with q hq hFnq
          rw [hq, Pi.sub_apply, hFnq]
        calc
          eLpNorm (fun q ↦ (f : ℂ × ℂ → ℂ) q - F n q) 2 (volume.restrict B)
            ≤ eLpNorm (fun q ↦ (f : ℂ × ℂ → ℂ) q - F n q) 2 (volume.restrict Ω) :=
              eLpNorm_mono_measure _ (Measure.restrict_mono hB_sub le_rfl)
          _ = eLpNorm ((f - u n : Lp ℂ 2 (volume.restrict Ω)) : ℂ × ℂ → ℂ) 2 (volume.restrict Ω) :=
              eLpNorm_congr_ae hEq_sub
          _ = ENNReal.ofReal ‖f - u n‖ := by
              rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          _ ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal hn1.le
      have hpart2 :
          eLpNorm (fun q ↦ F n q - G q) 2 (volume.restrict B) ≤ ENNReal.ofReal (δ / 2) := by
        have hae_bd : ∀ᵐ q ∂volume.restrict B, ‖F n q - G q‖ ≤ δ / (2 * Mvol) := by
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with q hq
          exact (hn2 q (Metric.ball_subset_closedBall hq)).le
        have hbd := eLpNorm_le_of_ae_bound (p := 2) (hFn_meas.sub hG_meas) hae_bd
        have hμB : (volume.restrict B) Set.univ = volume B := by simp
        rw [hμB] at hbd
        have hreal : volume B ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal (δ / (2 * Mvol)) ≤
            ENNReal.ofReal (δ / 2) := by
          have hpow : volume B ^ (2 : ENNReal).toReal⁻¹ =
              ENNReal.ofReal ((volume B).toReal ^ (1 / 2 : ℝ)) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
              ENNReal.ofReal_toReal hvolB_lt.ne]
            norm_num
          rw [hpow, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle1 : ((volume B).toReal) ^ (1 / 2 : ℝ) ≤ Mvol := by simp [Mvol]
          calc
            (volume B).toReal ^ (1 / 2 : ℝ) * (δ / (2 * Mvol))
              ≤ Mvol * (δ / (2 * Mvol)) :=
                mul_le_mul_of_nonneg_right hle1 (by positivity)
            _ = δ / 2 := by field_simp [hMvol.ne']
        exact hbd.trans hreal
      calc
        eLpNorm (fun q ↦ (f : ℂ × ℂ → ℂ) q - G q) 2 (volume.restrict B)
          ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := htri.trans (add_le_add hpart1 hpart2)
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
        _ = (ε : ENNReal) := by simp [δ]
    have hsub_ae : (fun q ↦ (f : ℂ × ℂ → ℂ) q - G q) =ᵐ[volume.restrict B] 0 :=
      (eLpNorm_eq_zero_iff (by norm_num)).mp hzero
    filter_upwards [hsub_ae] with q hq
    exact sub_eq_zero.mp hq
  -- Glue the local a.e. equalities over Ω using a countable topological basis
  have hEqG : (f : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω] G := by
    obtain ⟨b, hb_cnt, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis (ℂ × ℂ)
    let b' : Set (Set (ℂ × ℂ)) := {V ∈ b | ∃ p ∈ Ω, ∃ r > 0,
      V ⊆ Metric.ball p r ∧ Metric.closedBall p r ⊆ Ω ∧
      TendstoUniformlyOn F G atTop (Metric.closedBall p r)}
    have hb'_cnt : b'.Countable := hb_cnt.mono (fun _ hV ↦ hV.1)
    have hcov : Ω ⊆ ⋃ V ∈ b', V := by
      intro p hp
      rcases hunif p hp with ⟨r, hr, hsub, htu⟩
      rcases hb_basis.isOpen_iff.mp Metric.isOpen_ball p (Metric.mem_ball_self hr) with
        ⟨V, hVb, hpV, hVsub⟩
      exact Set.mem_biUnion ⟨hVb, p, hp, r, hr, hVsub, hsub, htu⟩ hpV
    change ∀ᵐ q ∂volume.restrict Ω, (f : ℂ × ℂ → ℂ) q = G q
    rw [ae_restrict_iff' hΩ.measurableSet, ae_iff]
    have hset_sub : {q | ¬(q ∈ Ω → (f : ℂ × ℂ → ℂ) q = G q)} ⊆
        ⋃ V ∈ b', {q | q ∈ V ∧ (f : ℂ × ℂ → ℂ) q ≠ G q} := by
      intro q hq
      simp only [Set.mem_ofPred_eq, not_imp] at hq
      rcases Set.mem_iUnion₂.mp (hcov hq.1) with ⟨V, hVb', hqV⟩
      exact Set.mem_biUnion hVb' ⟨hqV, hq.2⟩
    refine measure_mono_null hset_sub ?_
    rw [measure_biUnion_null_iff hb'_cnt]
    intro V hVb'
    rcases hVb'.2 with ⟨p, hp, r, hr, hVsub, hsub, htu⟩
    have haeV : (f : ℂ × ℂ → ℂ) =ᵐ[volume.restrict (Metric.ball p r)] G :=
      hball_ae p hp r hr hsub htu
    have hnull_ball : volume {q | q ∈ Metric.ball p r ∧ (f : ℂ × ℂ → ℂ) q ≠ G q} = 0 := by
      have h1 := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp haeV
      simpa [ae_iff, not_imp] using h1
    exact measure_mono_null
      (show {q | q ∈ V ∧ (f : ℂ × ℂ → ℂ) q ≠ G q} ⊆
        {q | q ∈ Metric.ball p r ∧ (f : ℂ × ℂ → ℂ) q ≠ G q} from
        fun _ hq ↦ ⟨hVsub hq.1, hq.2⟩) hnull_ball
  exact ⟨G, hG_diff, hEqG⟩

/-! ### Bounded point evaluation and the Bergman kernel via Riesz representation -/

/-- Bounded point evaluation linear functional `f ↦ (bergmanRepFun f) p` on `A²(Ω)`. -/
noncomputable def bergmanEvalCLM (Ω : Set (ℂ × ℂ)) (hΩ : IsOpen Ω)
    (p : ℂ × ℂ) (hp : p ∈ Ω) : bergmanSubspace Ω →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ bergmanRepFun f p
      map_add' := fun f g ↦ bergmanRepFun_add hΩ f g hp
      map_smul' := fun c f ↦ by simp [bergmanRepFun_smul hΩ c f hp] }
    ((Real.pi * (Classical.choose (Metric.isOpen_iff.mp hΩ p hp)) ^ 2)⁻¹)
    (fun f ↦ by
      let R := Classical.choose (Metric.isOpen_iff.mp hΩ p hp)
      have hR : 0 < R := (Classical.choose_spec (Metric.isOpen_iff.mp hΩ p hp)).1
      have hsub : Metric.ball p R ⊆ Ω := (Classical.choose_spec (Metric.isOpen_iff.mp hΩ p hp)).2
      exact polydisc_L2_eval_bound (bergmanRepFun_differentiableOn f) (bergmanRepFun_ae_eq f) hR hsub)

@[simp]
lemma bergmanEvalCLM_apply {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {p : ℂ × ℂ} (hp : p ∈ Ω) (f : bergmanSubspace Ω) :
    bergmanEvalCLM Ω hΩ p hp f = bergmanRepFun f p := rfl

/-- The Riesz representer `K_η ∈ A²(Ω)` of point evaluation at `η ∈ Ω`, satisfying
`inner ℂ (bergmanKernelFun Ω hΩ η hη) f = bergmanRepFun f η` for all `f ∈ A²(Ω)`. -/
noncomputable def bergmanKernelFun (Ω : Set (ℂ × ℂ)) (hΩ : IsOpen Ω)
    (η : ℂ × ℂ) (hη : η ∈ Ω) : bergmanSubspace Ω :=
  letI : CompleteSpace (bergmanSubspace Ω) := (bergmanSubspace_isClosed hΩ).completeSpace_coe
  (InnerProductSpace.toDual ℂ (bergmanSubspace Ω)).symm (bergmanEvalCLM Ω hΩ η hη)

lemma inner_bergmanKernelFun {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {η : ℂ × ℂ} (hη : η ∈ Ω) (f : bergmanSubspace Ω) :
    inner ℂ (bergmanKernelFun Ω hΩ η hη) f = bergmanRepFun f η := by
  let _ : CompleteSpace (bergmanSubspace Ω) := (bergmanSubspace_isClosed hΩ).completeSpace_coe
  exact InnerProductSpace.toDual_symm_apply

/-- The Bergman kernel $K_\Omega(\zeta, \eta)$ of an open set $\Omega \subseteq \mathbb{C}^2$,
evaluated via the holomorphic representative of the Riesz representer $K_\eta \in A^2(\Omega)$
(and set to `0` outside `Ω × Ω` or when `Ω` is not open). -/
noncomputable def bergmanKernel (Ω : Set (ℂ × ℂ)) (ζ η : ℂ × ℂ) : ℂ :=
  open Classical in
  if h : IsOpen Ω ∧ ζ ∈ Ω ∧ η ∈ Ω then
    bergmanRepFun (bergmanKernelFun Ω h.1 η h.2.2) ζ
  else 0

lemma bergmanKernel_eq {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {ζ η : ℂ × ℂ} (hζ : ζ ∈ Ω) (hη : η ∈ Ω) :
    bergmanKernel Ω ζ η = bergmanRepFun (bergmanKernelFun Ω hΩ η hη) ζ := by
  classical
  simp [bergmanKernel, hΩ, hζ, hη]

lemma bergmanKernel_eq_inner {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {ζ η : ℂ × ℂ} (hζ : ζ ∈ Ω) (hη : η ∈ Ω) :
    bergmanKernel Ω ζ η = inner ℂ (bergmanKernelFun Ω hΩ ζ hζ) (bergmanKernelFun Ω hΩ η hη) := by
  rw [bergmanKernel_eq hΩ hζ hη, inner_bergmanKernelFun hΩ hζ]

lemma bergmanKernel_differentiableOn_left {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {η : ℂ × ℂ} (hη : η ∈ Ω) :
    DifferentiableOn ℂ (fun ζ ↦ bergmanKernel Ω ζ η) Ω := by
  refine (bergmanRepFun_differentiableOn (bergmanKernelFun Ω hΩ η hη)).congr ?_
  intro ζ hζ
  exact bergmanKernel_eq hΩ hζ hη

/-- Reproducing property of the Bergman kernel: for every `f ∈ A²(Ω)` and `η ∈ Ω`,
`F(η) = ∫_Ω conj(K_Ω(ζ, η)) * F(ζ) dV(ζ)`. -/
theorem bergmanKernel_reproducing {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {f : bergmanSubspace Ω} {η : ℂ × ℂ} (hη : η ∈ Ω) :
    bergmanRepFun f η =
      ∫ ζ in Ω, starRingEnd ℂ (bergmanKernel Ω ζ η) * bergmanRepFun f ζ := by
  rw [← inner_bergmanKernelFun hΩ hη f]
  change inner ℂ (bergmanKernelFun Ω hΩ η hη).1 f.1 = _
  rw [MeasureTheory.L2.inner_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet,
    bergmanRepFun_ae_eq (bergmanKernelFun Ω hΩ η hη), bergmanRepFun_ae_eq f] with ζ hζ hK hf
  rw [hK, hf, bergmanKernel_eq hΩ hζ hη, RCLike.inner_apply']

/-- Reproducing property stated directly for an explicit holomorphic $L^2$ function `F`. -/
theorem bergmanKernel_reproducing_memLp {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω) (hMem : MemLp F 2 (volume.restrict Ω))
    {η : ℂ × ℂ} (hη : η ∈ Ω) :
    F η = ∫ ζ in Ω, starRingEnd ℂ (bergmanKernel Ω ζ η) * F ζ := by
  let f : bergmanSubspace Ω := toBergmanSubspace F hF hMem
  have hrep := bergmanKernel_reproducing hΩ (f := f) hη
  rw [bergmanRepFun_toBergmanSubspace hΩ hF hMem hη] at hrep
  rw [hrep]
  refine MeasureTheory.setIntegral_congr_fun hΩ.measurableSet (fun ζ hζ ↦ ?_)
  rw [bergmanRepFun_toBergmanSubspace hΩ hF hMem hζ]

/-- Uniqueness of the Bergman reproducing kernel: any holomorphic $L^2$ function `K` reproducing
point evaluation at `η` on `A²(Ω)` agrees with `ζ ↦ bergmanKernel Ω ζ η` on `Ω`. -/
theorem bergmanKernel_unique_reproducing {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {η : ℂ × ℂ} (hη : η ∈ Ω) {K : ℂ × ℂ → ℂ}
    (hK_diff : DifferentiableOn ℂ K Ω) (hK_mem : MemLp K 2 (volume.restrict Ω))
    (hrep : ∀ f : bergmanSubspace Ω,
      bergmanRepFun f η = ∫ ζ in Ω, starRingEnd ℂ (K ζ) * bergmanRepFun f ζ)
    {ζ : ℂ × ℂ} (hζ : ζ ∈ Ω) :
    K ζ = bergmanKernel Ω ζ η := by
  let k : bergmanSubspace Ω := toBergmanSubspace K hK_diff hK_mem
  have hk_inner : ∀ f : bergmanSubspace Ω, inner ℂ k f = inner ℂ (bergmanKernelFun Ω hΩ η hη) f := by
    intro f
    rw [inner_bergmanKernelFun hΩ hη f, hrep f]
    change inner ℂ k.1 f.1 = _
    rw [MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet,
      bergmanRepFun_ae_eq k, bergmanRepFun_ae_eq f] with z hz hk hf
    rw [hk, hf, bergmanRepFun_toBergmanSubspace hΩ hK_diff hK_mem hz, RCLike.inner_apply']
  have hk_eq : k = bergmanKernelFun Ω hΩ η hη := by
    apply ext_inner_right ℂ
    exact hk_inner
  calc
    K ζ = bergmanRepFun k ζ := (bergmanRepFun_toBergmanSubspace hΩ hK_diff hK_mem hζ).symm
    _ = bergmanRepFun (bergmanKernelFun Ω hΩ η hη) ζ := by rw [hk_eq]
    _ = bergmanKernel Ω ζ η := (bergmanKernel_eq hΩ hζ hη).symm

/-! ### The Boas Problem 5 domain family `D_{a,e}` and `D_e` -/

/-- The family of bounded convex domains `D_{a,e} ⊂ ℂ²`:
`{(z, w) ∈ ℂ² : ‖z‖ + ‖w‖ < 1 ∧ (1 - e) * |Im z| + ‖w‖ < 1 - a * e}`. -/
def bergmanDomain (a e : ℝ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | ‖p.1‖ + ‖p.2‖ < 1 ∧ (1 - e) * |p.1.im| + ‖p.2‖ < 1 - a * e}

/-- The Boas (2000) Problem 5 counterexample family `D_e = D_{3/4, e}`. -/
def boasDomain (e : ℝ) : Set (ℂ × ℂ) :=
  bergmanDomain (3 / 4) e

lemma isOpen_bergmanDomain (a e : ℝ) : IsOpen (bergmanDomain a e) := by
  have h1 : IsOpen {p : ℂ × ℂ | ‖p.1‖ + ‖p.2‖ < 1} :=
    isOpen_lt ((continuous_norm.comp continuous_fst).add (continuous_norm.comp continuous_snd))
      continuous_const
  have h2 : IsOpen {p : ℂ × ℂ | (1 - e) * |p.1.im| + ‖p.2‖ < 1 - a * e} :=
    isOpen_lt ((continuous_const.mul (continuous_abs.comp (Complex.continuous_im.comp continuous_fst))).add
      (continuous_norm.comp continuous_snd)) continuous_const
  exact h1.inter h2

lemma isBounded_bergmanDomain (a e : ℝ) : Bornology.IsBounded (bergmanDomain a e) := by
  refine Metric.isBounded_ball (x := (0 : ℂ × ℂ)) (r := 1) |>.subset ?_
  intro ⟨z, w⟩ ⟨h1, _⟩
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
  have hz : ‖z‖ < 1 := by linarith [norm_nonneg w]
  have hw : ‖w‖ < 1 := by linarith [norm_nonneg z]
  exact max_lt hz hw

lemma convex_bergmanDomain {a e : ℝ} (he : e ≤ 1) : Convex ℝ (bergmanDomain a e) := by
  intro p hp q hq t s ht hs hts
  have h1e : 0 ≤ 1 - e := by linarith
  have hnorm1 : ‖(t • p + s • q).1‖ + ‖(t • p + s • q).2‖ < 1 := by
    have ha : ‖t • p.1 + s • q.1‖ ≤ t * ‖p.1‖ + s * ‖q.1‖ := by
      calc ‖t • p.1 + s • q.1‖ ≤ ‖t • p.1‖ + ‖s • q.1‖ := norm_add_le _ _
        _ = t * ‖p.1‖ + s * ‖q.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ht, abs_of_nonneg hs]
    have hb : ‖t • p.2 + s • q.2‖ ≤ t * ‖p.2‖ + s * ‖q.2‖ := by
      calc ‖t • p.2 + s • q.2‖ ≤ ‖t • p.2‖ + ‖s • q.2‖ := norm_add_le _ _
        _ = t * ‖p.2‖ + s * ‖q.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ht, abs_of_nonneg hs]
    have hstrict : t * (‖p.1‖ + ‖p.2‖) + s * (‖q.1‖ + ‖q.2‖) < t * 1 + s * 1 := by
      by_cases ht0 : t = 0
      · subst ht0; simp at hts; subst hts; linarith [hq.1]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have hlt1 : t * (‖p.1‖ + ‖p.2‖) < t * 1 := mul_lt_mul_of_pos_left hp.1 ht_pos
        have hle2 : s * (‖q.1‖ + ‖q.2‖) ≤ s * 1 := mul_le_mul_of_nonneg_left hq.1.le hs
        linarith
    have hsum : t * 1 + s * 1 = 1 := by linarith
    change ‖t • p.1 + s • q.1‖ + ‖t • p.2 + s • q.2‖ < 1
    linarith
  have hnorm2 : (1 - e) * |(t • p + s • q).1.im| + ‖(t • p + s • q).2‖ < 1 - a * e := by
    have him : |(t • p.1 + s • q.1).im| ≤ t * |p.1.im| + s * |q.1.im| := by
      have heq : (t • p.1 + s • q.1).im = t * p.1.im + s * q.1.im := by
        simp [Complex.real_smul]
      rw [heq]
      calc |t * p.1.im + s * q.1.im| ≤ |t * p.1.im| + |s * q.1.im| := abs_add_le _ _
        _ = t * |p.1.im| + s * |q.1.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hs]
    have hb : ‖t • p.2 + s • q.2‖ ≤ t * ‖p.2‖ + s * ‖q.2‖ := by
      calc ‖t • p.2 + s • q.2‖ ≤ ‖t • p.2‖ + ‖s • q.2‖ := norm_add_le _ _
        _ = t * ‖p.2‖ + s * ‖q.2‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ht, abs_of_nonneg hs]
    have hmul : (1 - e) * |(t • p.1 + s • q.1).im| ≤
        t * ((1 - e) * |p.1.im|) + s * ((1 - e) * |q.1.im|) := by
      have := mul_le_mul_of_nonneg_left him h1e
      linarith
    have hstrict :
        t * ((1 - e) * |p.1.im| + ‖p.2‖) + s * ((1 - e) * |q.1.im| + ‖q.2‖) <
        t * (1 - a * e) + s * (1 - a * e) := by
      by_cases ht0 : t = 0
      · subst ht0; simp at hts; subst hts; linarith [hq.2]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have hlt1 : t * ((1 - e) * |p.1.im| + ‖p.2‖) < t * (1 - a * e) :=
          mul_lt_mul_of_pos_left hp.2 ht_pos
        have hle2 : s * ((1 - e) * |q.1.im| + ‖q.2‖) ≤ s * (1 - a * e) :=
          mul_le_mul_of_nonneg_left hq.2.le hs
        linarith
    have hsum : t * (1 - a * e) + s * (1 - a * e) = 1 - a * e := by
      calc t * (1 - a * e) + s * (1 - a * e) = (t + s) * (1 - a * e) := by ring
        _ = 1 - a * e := by rw [hts, one_mul]
    change (1 - e) * |(t • p.1 + s • q.1).im| + ‖t • p.2 + s • q.2‖ < 1 - a * e
    linarith
  exact ⟨hnorm1, hnorm2⟩

lemma mem_bergmanDomain_real_axis {a e x : ℝ} (hae : a * e < 1) (hx : |x| < 1) :
    ((x : ℂ), (0 : ℂ)) ∈ bergmanDomain a e := by
  refine ⟨?_, ?_⟩
  · simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  · simp; linarith

lemma zero_mem_bergmanDomain {a e : ℝ} (hae : a * e < 1) :
    ((0 : ℂ), (0 : ℂ)) ∈ bergmanDomain a e := by
  simpa using mem_bergmanDomain_real_axis hae (by norm_num : |(0 : ℝ)| < 1)

lemma isConnected_bergmanDomain {a e : ℝ} (he : e ≤ 1) (hae : a * e < 1) :
    IsConnected (bergmanDomain a e) :=
  ⟨⟨(0, 0), zero_mem_bergmanDomain hae⟩, (convex_bergmanDomain he).isPreconnected⟩

lemma bergmanDomain_conj_inv {a e : ℝ} {z w : ℂ} (h : (z, w) ∈ bergmanDomain a e) :
    (starRingEnd ℂ z, starRingEnd ℂ w) ∈ bergmanDomain a e := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · simpa [Complex.norm_conj] using h1
  · simpa [Complex.norm_conj, Complex.conj_im, abs_neg] using h2

/-! ### Target Theorem Statements (proved in `Main.lean`) -/

/-- Statement of Theorem 1.2(a) from `papers/lu-qi-keng-bergman-kernel-zeros/main.tex`:
for every `0 < e ≤ 2⁻¹ ^ 256`, `D_e = boasDomain e` is a bounded open connected convex domain
in `ℂ²` containing `(-1, 1) × {0}`, its Bergman kernel is real and strictly negative at
`((1 - e^2, 0), (-(1 - e^2), 0))`, and there exists `x ∈ (0, 1 - e^2)` with
`bergmanKernel (boasDomain e) (x, 0) (-x, 0) = 0`. -/
def BoasDomainZeroFamilyStatement : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ (2 : ℝ)⁻¹ ^ (256 : ℕ) →
    IsOpen (boasDomain e) ∧
    Bornology.IsBounded (boasDomain e) ∧
    Convex ℝ (boasDomain e) ∧
    IsConnected (boasDomain e) ∧
    (∀ x : ℝ, |x| < 1 → ((x : ℂ), (0 : ℂ)) ∈ boasDomain e) ∧
    (bergmanKernel (boasDomain e) (((1 - e ^ 2 : ℝ) : ℂ), 0) ((-(1 - e ^ 2 : ℝ) : ℂ), 0)).im = 0 ∧
    (bergmanKernel (boasDomain e) (((1 - e ^ 2 : ℝ) : ℂ), 0) ((-(1 - e ^ 2 : ℝ) : ℂ), 0)).re < 0 ∧
    ∃ x : ℝ, 0 < x ∧ x < 1 - e ^ 2 ∧
      bergmanKernel (boasDomain e) ((x : ℂ), 0) ((-x : ℂ), 0) = 0

/-- Boas (2000) Problem 5: there exists a bounded open connected convex domain `Ω ⊂ ℂ²`
whose Bergman kernel vanishes at an interior pair `(ζ, η) ∈ Ω × Ω`. -/
def BoasProblem5Statement : Prop :=
  ∃ Ω : Set (ℂ × ℂ),
    IsOpen Ω ∧
    Bornology.IsBounded Ω ∧
    Convex ℝ Ω ∧
    IsConnected Ω ∧
    ∃ ζ ∈ Ω, ∃ η ∈ Ω, bergmanKernel Ω ζ η = 0

end TruthMines.LuQiKengBergmanZeros
