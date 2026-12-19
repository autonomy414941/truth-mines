module

public import TruthMines.VacuumTrappedSurfaces.VacuumSeed

/-!
# Globally asymptotically flat 3D Einstein vacuum trapped surfaces at critical `H^{3/2} × H^{1/2}` regularity

This module lifts the asymptotically flat 3D Einstein vacuum seed `afVacuumSeed` (`VacuumSeed.lean`)
through the dyadic logarithmic neck compression `(gNeck n, kNeck n)` (`NeckCompression.lean`,
`NeckDecay.lean`) and establishes global function-space smallness across all of `ℝ³`, proving
**`exists_af_compressed_vacuum_trapped_surface`** (and hence
`exists_asymptotically_flat_vacuum_trapped_surface_global_H32_H12` in `Main.lean`):

For every `ε > 0` and every Bartnik asymptotic decay weight `τ ∈ (1/2, 1)`, there exist globally
`C^∞` smooth 3D Einstein vacuum initial data `(g, k)` on `ℝ³`, a trapped round `2`-sphere
`roundSphere3 r hr` (`0 < r < 1`) strictly inside `B(0, 1)`, and a strictly positive Schwarzschild
monopole / ADM mass coefficient `0 < m_ADM < ε` such that:
1. `k ∈ H^{1/2}(ℝ³)` globally with `∑_{i,j} ‖k_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
2. `∂_d(g - I₃) ∈ H^{1/2}(ℝ³)` globally (so `g - I₃ ∈ Ḣ¹(ℝ³) ∩ Ḣ^{3/2}(ℝ³)`) with
   `∑_{d,i,j} ‖∂_d(g - I₃)_{ij}‖_{H^{1/2}(ℝ³)} < ε`;
3. `g - I₃ ∈ W^{1,2}_{-τ}(ℝ³)` globally in the first-order Bartnik-weighted Sobolev norm, with both
   `∑_{i,j} (∫_{ℝ³} (1 + ‖x‖²)^{τ - 3/2} ((g - I₃)(x)_{ij})² dx)^{1/2} < ε` and
   `∑_{d,i,j} (∫_{ℝ³} (1 + ‖x‖²)^{τ - 1/2} (∂_d(g - I₃)(x)_{ij})² dx)^{1/2} < ε`;
4. `‖g - I₃‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε` simultaneously in the Luk–Moschidis
   open-ball restriction norms; and
5. `|(g(x) - I₃)_{ij} - (2 m_ADM / ‖x‖)(x_i x_j / ‖x‖²)| ≤ ε ‖x‖^{-26/25}` and
   `|∂_d((g(x) - I₃)_{ij} - (2 m_ADM / ‖x‖)(x_i x_j / ‖x‖²))| ≤ ε ‖x‖^{-51/25}` on `{‖x‖ ≥ 1}`,
   together with global `(1 + ‖x‖)^{1+m} |∂^m(g - I₃)(x)|` (`m ≤ 2`) and
   `(1 + ‖x‖)^{38/25 + m} |∂^m k(x)|` (`m ≤ 1`) decay on all of `ℝ³`.
-/

public section

noncomputable section

open Finset Filter FourierTransform MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumTrappedSurfaces

/-! ### 1. Dyadic 3D radial power integrability `∫_{ℝ³} (1 + ‖x‖²)^q dx < ∞` (`q < -3/2`) -/

private lemma one_add_norm_sq_pos (x : Vec3) : 0 < 1 + ‖x‖ ^ 2 := by
  have h := sq_nonneg ‖x‖; linarith

private lemma contDiff_smul_vec3 {n : ℕ∞} (L : ℝ) : ContDiff ℝ n (fun z : Vec3 => L • z) :=
  (L • ContinuousLinearMap.id ℝ Vec3).contDiff

private lemma contDiff_pair_zero {n : ℕ∞} : ContDiff ℝ n (fun x : Vec3 => (x, (0 : ℝ))) :=
  contDiff_id.prodMk contDiff_const

private lemma contDiff_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) : ContDiff ℝ k f :=
  hf.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))

private lemma exists_nat_dyadic_shell {ρ : ℝ} (hρ : (1 : ℝ) ≤ ρ) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ ρ ∧ ρ < (2 : ℝ) ^ (k + 1) := by
  obtain ⟨K, hK⟩ := exists_nat_gt ρ
  have hltK : ρ < (2 : ℝ) ^ K := by
    have h2K : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast (Nat.lt_two_pow_self : K < 2 ^ K)
    linarith
  have hrec : ∀ N : ℕ, (1 : ℝ) ≤ ρ → ρ < (2 : ℝ) ^ N →
      ∃ k : ℕ, (2 : ℝ) ^ k ≤ ρ ∧ ρ < (2 : ℝ) ^ (k + 1) := by
    intro N
    induction N with
    | zero =>
      intro hlo hhi; simp at hhi; linarith
    | succ M ih =>
      intro hlo hhi
      by_cases hmid : ρ < (2 : ℝ) ^ M
      · exact ih hlo hmid
      · push Not at hmid
        exact ⟨M, hmid, hhi⟩
  exact hrec K hρ hltK

/-- Every radial weight `(1 + ‖x‖²)^q` with `q < -3/2` is Lebesgue integrable on `ℝ³`. -/
lemma integrable_one_add_norm_sq_rpow3 {q : ℝ} (hq : q < -(3 / 2 : ℝ)) :
    Integrable (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ q) (volume : Measure Vec3) := by
  let f : Vec3 → ℝ := fun x => (1 + ‖x‖ ^ 2) ^ q
  have hf_cont : Continuous f :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x => Or.inl (ne_of_gt (one_add_norm_sq_pos x))
  have hf_pos : ∀ x : Vec3, 0 < f x :=
    fun x => Real.rpow_pos_of_pos (one_add_norm_sq_pos x) q
  refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
  change (∫⁻ x : Vec3, ‖f x‖ₑ ∂volume) < ⊤
  let a : ℝ := (2 : ℝ) ^ (2 * q)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos zero_lt_two (2 * q)
  let g0 : Vec3 → ℝ≥0∞ := (Metric.ball (0 : Vec3) 1).indicator (fun _ => (1 : ℝ≥0∞))
  let gS : ℕ → Vec3 → ℝ≥0∞ := fun k =>
    (Metric.ball (0 : Vec3) ((2 : ℝ) ^ (k + 1))).indicator
      (fun _ => ENNReal.ofReal (a ^ k))
  have hpw : ∀ x : Vec3, ‖f x‖ₑ ≤ g0 x + ∑' k : ℕ, gS k x := by
    intro x
    have hnorm : ‖f x‖ₑ = ENNReal.ofReal (f x) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (le_of_lt (hf_pos x))]
    rw [hnorm]
    rcases lt_or_ge ‖x‖ 1 with hlt | hge
    · have hmem : x ∈ Metric.ball (0 : Vec3) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      have hg0 : g0 x = 1 := Set.indicator_of_mem hmem _
      have hfx : f x ≤ 1 := by
        dsimp only [f]
        calc (1 + ‖x‖ ^ 2) ^ q
            ≤ (1 + ‖x‖ ^ 2) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith)
          _ = 1 := Real.rpow_zero _
      calc ENNReal.ofReal (f x) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hfx
        _ = 1 := ENNReal.ofReal_one
        _ ≤ 1 + ∑' k : ℕ, gS k x := le_self_add
        _ = g0 x + ∑' k : ℕ, gS k x := by rw [hg0]
    · obtain ⟨k, hlo, hhi⟩ := exists_nat_dyadic_shell hge
      have hmem : x ∈ Metric.ball (0 : Vec3) ((2 : ℝ) ^ (k + 1)) := by
        simpa [Metric.mem_ball, dist_zero_right] using hhi
      have hgk : gS k x = ENNReal.ofReal (a ^ k) := Set.indicator_of_mem hmem _
      have hfx : f x ≤ a ^ k := by
        dsimp only [f, a]
        have hsq_le : ((2 : ℝ) ^ k) ^ 2 ≤ 1 + ‖x‖ ^ 2 := by
          have h1 : ((2 : ℝ) ^ k) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
          linarith
        have hrpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (pow_pos zero_lt_two k)) hsq_le (le_of_lt (by linarith : q < 0))
        have hpow_eq : (((2 : ℝ) ^ k) ^ 2) ^ q = ((2 : ℝ) ^ (2 * q)) ^ k := by
          rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ) (k * 2), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast ((2 : ℝ) ^ (2 * q)) k, ← Real.rpow_mul zero_le_two]
          congr 1; push_cast; ring
        rwa [hpow_eq] at hrpow
      calc ENNReal.ofReal (f x) ≤ ENNReal.ofReal (a ^ k) := ENNReal.ofReal_le_ofReal hfx
        _ = gS k x := hgk.symm
        _ ≤ ∑' m : ℕ, gS m x := by
            let h : ℕ → ℝ≥0∞ := fun m => gS m x
            exact (ENNReal.le_tsum k : h k ≤ ∑' m : ℕ, h m)
        _ ≤ g0 x + ∑' m : ℕ, gS m x := le_add_self
  have hg0_meas : Measurable g0 := measurable_const.indicator measurableSet_ball
  have hgS_meas : ∀ k : ℕ, Measurable (gS k) :=
    fun k => measurable_const.indicator measurableSet_ball
  let V1 : ℝ≥0∞ := volume (Metric.ball (0 : Vec3) 1)
  have hV1_lt : V1 < ⊤ := measure_ball_lt_top
  have hint0 : ∫⁻ x : Vec3, g0 x ∂volume = V1 := by
    dsimp only [g0, V1]
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const, one_mul]
  let ρ : ℝ := 8 * a
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_lt1 : ρ < 1 := by
    have heq : ρ = (2 : ℝ) ^ (3 + 2 * q) := by
      dsimp only [ρ, a]
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h8, ← Real.rpow_add zero_lt_two]
    rw [heq]
    calc (2 : ℝ) ^ (3 + 2 * q) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 1 := Real.rpow_zero 2
  let r_enn : ℝ≥0∞ := ENNReal.ofReal ρ
  have hr_lt1 : r_enn < 1 := ENNReal.ofReal_lt_one.mpr hρ_lt1
  have hfinrank3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  have hintS : ∀ k : ℕ, ∫⁻ x : Vec3, gS k x ∂volume =
      (ENNReal.ofReal 8 * V1) * r_enn ^ k := by
    intro k
    dsimp only [gS, V1]
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
        Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) (by positivity),
        hfinrank3]
    have hrad : ((2 : ℝ) ^ (k + 1)) ^ 3 = 8 * (8 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ j ih =>
        calc ((2 : ℝ) ^ (j + 1 + 1)) ^ 3
            = (((2 : ℝ) ^ (j + 1)) ^ 3) * 8 := by rw [pow_succ (2 : ℝ) (j + 1)]; ring
          _ = (8 * (8 : ℝ) ^ j) * 8 := by rw [ih]
          _ = 8 * (8 : ℝ) ^ (j + 1) := by rw [pow_succ (8 : ℝ) j]; ring
    rw [hrad, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hprod : a ^ k * (8 * (8 : ℝ) ^ k) = 8 * ρ ^ k := by
      dsimp only [ρ]; rw [mul_pow]; ring
    rw [hprod, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (le_of_lt hρ_pos)]
    dsimp only [r_enn]
    ring
  calc (∫⁻ x : Vec3, ‖f x‖ₑ ∂volume)
      ≤ ∫⁻ x : Vec3, (g0 x + ∑' k : ℕ, gS k x) ∂volume := lintegral_mono hpw
    _ = (∫⁻ x : Vec3, g0 x ∂volume) + ∫⁻ x : Vec3, (∑' k : ℕ, gS k x) ∂volume :=
          lintegral_add_left hg0_meas _
    _ = V1 + ∑' k : ℕ, ∫⁻ x : Vec3, gS k x ∂volume := by
          rw [hint0, lintegral_tsum fun k => (hgS_meas k).aemeasurable]
    _ = V1 + ∑' k : ℕ, (ENNReal.ofReal 8 * V1) * r_enn ^ k := by
          simp_rw [hintS]
    _ = V1 + (ENNReal.ofReal 8 * V1) * (1 - r_enn)⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ⊤ := by
          have hinv_lt : (1 - r_enn)⁻¹ < ⊤ :=
            ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr_lt1)
          exact ENNReal.add_lt_top.mpr
            ⟨hV1_lt, ENNReal.mul_lt_top
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV1_lt) hinv_lt⟩

/-! ### 2. Subadditivity and pure Fourier `H¹(ℝ³) ↪ H^{1/2}(ℝ³)` / `H^{3/2}(ℝ³)` embeddings -/

private lemma l2Fourier3_add_ae {f g : Vec3 → ℝ}
    (hf : MemLp f 2 (volume : Measure Vec3))
    (hg : MemLp g 2 (volume : Measure Vec3)) :
    ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 (fun x => f x + g x) ξ = l2Fourier3 f ξ + l2Fourier3 g ξ := by
  have hfg : MemLp (fun x => f x + g x) 2 (volume : Measure Vec3) := hf.add hg
  rw [l2Fourier3_eq_of_memLp hfg, l2Fourier3_eq_of_memLp hf, l2Fourier3_eq_of_memLp hg]
  let hfC : MemLp (fun x : Vec3 => (f x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hf
  let hgC : MemLp (fun x : Vec3 => (g x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hg
  let hfgC : MemLp (fun x : Vec3 => ((f x + g x : ℝ) : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hfg
  have htoLp : hfgC.toLp (fun x : Vec3 => ((f x + g x : ℝ) : ℂ)) =
      hfC.toLp (fun x : Vec3 => (f x : ℂ)) + hgC.toLp (fun x : Vec3 => (g x : ℂ)) := by
    rw [← MemLp.toLp_add hfC hgC]
    refine MemLp.toLp_congr hfgC (hfC.add hgC) (Eventually.of_forall fun x => ?_)
    push_cast; rfl
  rw [htoLp, FourierAdd.fourier_add]
  filter_upwards [Lp.coeFn_add (𝓕 (hfC.toLp (fun x : Vec3 => (f x : ℂ))) : L2Vec3C)
    (𝓕 (hgC.toLp (fun x : Vec3 => (g x : ℂ))) : L2Vec3C)] with ξ hξ
  exact hξ

lemma MemH12_3.add {f g : Vec3 → ℝ} (hf : MemH12_3 f) (hg : MemH12_3 g) :
    MemH12_3 (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hae := l2Fourier3_add_ae hf.1 hg.1
  have hmeas : AEStronglyMeasurable
      (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
        ‖l2Fourier3 (fun x => f x + g x) ξ‖ ^ 2) volume := by
    have hc : Continuous (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x => Or.inl (ne_of_gt (one_add_norm_sq_pos x))
    exact hc.aestronglyMeasurable.mul
      (((memLp_l2Fourier3 _).aestronglyMeasurable.norm).pow 2)
  have hdom : Integrable
      (fun ξ : Vec3 =>
        2 * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2) +
        2 * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 g ξ‖ ^ 2)) volume :=
    (hf.2.const_mul 2).add (hg.2.const_mul 2)
  refine hdom.mono' hmeas ?_
  filter_upwards [hae] with ξ hξ
  have hw_nn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)
  rw [Real.norm_of_nonneg (mul_nonneg hw_nn (sq_nonneg _)), hξ]
  have htri : ‖l2Fourier3 f ξ + l2Fourier3 g ξ‖ ^ 2 ≤
      2 * ‖l2Fourier3 f ξ‖ ^ 2 + 2 * ‖l2Fourier3 g ξ‖ ^ 2 := by
    have h1 := norm_add_le (l2Fourier3 f ξ) (l2Fourier3 g ξ)
    have h2 : ‖l2Fourier3 f ξ + l2Fourier3 g ξ‖ ^ 2 ≤
        (‖l2Fourier3 f ξ‖ + ‖l2Fourier3 g ξ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖l2Fourier3 f ξ‖ - ‖l2Fourier3 g ξ‖)]
  calc (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ + l2Fourier3 g ξ‖ ^ 2
      ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
          (2 * ‖l2Fourier3 f ξ‖ ^ 2 + 2 * ‖l2Fourier3 g ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htri hw_nn
    _ = 2 * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2) +
        2 * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 g ξ‖ ^ 2) := by ring

lemma weighted_l2_minkowski {w a b c : Vec3 → ℝ}
    (hw_pos : ∀ x : Vec3, 0 < w x)
    (hc_nn : ∀ x : Vec3, 0 ≤ c x)
    (hca : ∀ᵐ x : Vec3 ∂volume, c x ≤ a x + b x)
    (ha_int : Integrable (fun x : Vec3 => w x * (a x) ^ 2) volume)
    (hb_int : Integrable (fun x : Vec3 => w x * (b x) ^ 2) volume)
    (hc_int : Integrable (fun x : Vec3 => w x * (c x) ^ 2) volume) :
    Real.sqrt (∫ x : Vec3, w x * (c x) ^ 2) ≤
      Real.sqrt (∫ x : Vec3, w x * (a x) ^ 2) + Real.sqrt (∫ x : Vec3, w x * (b x) ^ 2) := by
  set IA : ℝ := ∫ x : Vec3, w x * (a x) ^ 2
  set IB : ℝ := ∫ x : Vec3, w x * (b x) ^ 2
  have hIA_nn : 0 ≤ IA := integral_nonneg fun x => mul_nonneg (le_of_lt (hw_pos x)) (sq_nonneg _)
  have hIB_nn : 0 ≤ IB := integral_nonneg fun x => mul_nonneg (le_of_lt (hw_pos x)) (sq_nonneg _)
  set A : ℝ := Real.sqrt IA
  set B : ℝ := Real.sqrt IB
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = IA := Real.sq_sqrt hIA_nn
  have hB_sq : B ^ 2 = IB := Real.sq_sqrt hIB_nn
  suffices hsq : (∫ x : Vec3, w x * (c x) ^ 2) ≤ (A + B) ^ 2 by
    calc Real.sqrt (∫ x : Vec3, w x * (c x) ^ 2)
        ≤ Real.sqrt ((A + B) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = A + B := Real.sqrt_sq (by linarith)
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hIA0 : IA = 0 := by rw [← hA_sq, ← hA0]; ring
    have ha0_ae : (fun x : Vec3 => w x * (a x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x => mul_nonneg (le_of_lt (hw_pos x)) (sq_nonneg _))
        ha_int).mp hIA0
    have hle_ae : ∀ᵐ x : Vec3 ∂volume, w x * (c x) ^ 2 ≤ w x * (b x) ^ 2 := by
      filter_upwards [hca, ha0_ae] with x hcx hax
      have hax0 : a x = 0 := by
        have hmul0 : w x * (a x) ^ 2 = 0 := hax
        rcases mul_eq_zero.mp hmul0 with hw0 | hsq0
        · exfalso; exact (ne_of_gt (hw_pos x)) hw0
        · exact sq_eq_zero_iff.mp hsq0
      rw [hax0, zero_add] at hcx
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc_nn x) hcx 2) (le_of_lt (hw_pos x))
    calc (∫ x : Vec3, w x * (c x) ^ 2)
        ≤ IB := integral_mono_ae hc_int hb_int hle_ae
      _ = (A + B) ^ 2 := by rw [← hA0, zero_add, hB_sq]
  · rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hIB0 : IB = 0 := by rw [← hB_sq, ← hB0]; ring
      have hb0_ae : (fun x : Vec3 => w x * (b x) ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun x => mul_nonneg (le_of_lt (hw_pos x)) (sq_nonneg _))
          hb_int).mp hIB0
      have hle_ae : ∀ᵐ x : Vec3 ∂volume, w x * (c x) ^ 2 ≤ w x * (a x) ^ 2 := by
        filter_upwards [hca, hb0_ae] with x hcx hbx
        have hbx0 : b x = 0 := by
          have hmul0 : w x * (b x) ^ 2 = 0 := hbx
          rcases mul_eq_zero.mp hmul0 with hw0 | hsq0
          · exfalso; exact (ne_of_gt (hw_pos x)) hw0
          · exact sq_eq_zero_iff.mp hsq0
        rw [hbx0, add_zero] at hcx
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc_nn x) hcx 2) (le_of_lt (hw_pos x))
      calc (∫ x : Vec3, w x * (c x) ^ 2)
          ≤ IA := integral_mono_ae hc_int ha_int hle_ae
        _ = (A + B) ^ 2 := by rw [← hB0, add_zero, hA_sq]
    · have hle_ae : ∀ᵐ x : Vec3 ∂volume,
          w x * (c x) ^ 2 ≤
            (1 + B / A) * (w x * (a x) ^ 2) + (1 + A / B) * (w x * (b x) ^ 2) := by
        filter_upwards [hca] with x hcx
        have hc2 : (c x) ^ 2 ≤ (a x + b x) ^ 2 := pow_le_pow_left₀ (hc_nn x) hcx 2
        have hyoung : (a x + b x) ^ 2 ≤ (1 + B / A) * (a x) ^ 2 + (1 + A / B) * (b x) ^ 2 := by
          have hAB : 0 < A * B := mul_pos hA_pos hB_pos
          rw [← sub_nonneg]
          have hid : (1 + B / A) * (a x) ^ 2 + (1 + A / B) * (b x) ^ 2 - (a x + b x) ^ 2 =
              (B * a x - A * b x) ^ 2 / (A * B) := by
            field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]; ring
          rw [hid]
          exact div_nonneg (sq_nonneg _) (le_of_lt hAB)
        have hcomb : (c x) ^ 2 ≤ (1 + B / A) * (a x) ^ 2 + (1 + A / B) * (b x) ^ 2 :=
          hc2.trans hyoung
        calc w x * (c x) ^ 2
            ≤ w x * ((1 + B / A) * (a x) ^ 2 + (1 + A / B) * (b x) ^ 2) :=
              mul_le_mul_of_nonneg_left hcomb (le_of_lt (hw_pos x))
          _ = (1 + B / A) * (w x * (a x) ^ 2) + (1 + A / B) * (w x * (b x) ^ 2) := by ring
      have hdom_int : Integrable
          (fun x : Vec3 =>
            (1 + B / A) * (w x * (a x) ^ 2) + (1 + A / B) * (w x * (b x) ^ 2)) volume :=
        (ha_int.const_mul (1 + B / A)).add (hb_int.const_mul (1 + A / B))
      calc (∫ x : Vec3, w x * (c x) ^ 2)
          ≤ ∫ x : Vec3,
              ((1 + B / A) * (w x * (a x) ^ 2) + (1 + A / B) * (w x * (b x) ^ 2)) :=
            integral_mono_ae hc_int hdom_int hle_ae
        _ = (1 + B / A) * IA + (1 + A / B) * IB := by
            rw [integral_add (ha_int.const_mul _) (hb_int.const_mul _),
                integral_const_mul, integral_const_mul]
        _ = (1 + B / A) * A ^ 2 + (1 + A / B) * B ^ 2 := by rw [hA_sq, hB_sq]
        _ = (A + B) ^ 2 := by field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]; ring

lemma h12Norm3_add_le {f g : Vec3 → ℝ} (hf : MemH12_3 f) (hg : MemH12_3 g) :
    h12Norm3 (fun x => f x + g x) ≤ h12Norm3 f + h12Norm3 g := by
  have hfg := hf.add hg
  unfold h12Norm3 h12NormSq3
  refine weighted_l2_minkowski
    (fun ξ => Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)
    (fun ξ => norm_nonneg _)
    ?_ hf.2 hg.2 hfg.2
  filter_upwards [l2Fourier3_add_ae hf.1 hg.1] with ξ hξ
  rw [hξ]
  exact norm_add_le _ _

/-- Pure Fourier `H¹(ℝ³) ↪ H^{1/2}(ℝ³)` embedding: every `C¹` function `f ∈ L²(ℝ³)` whose three
partial derivatives `∂_k f` lie in `L²(ℝ³)` belongs to `H^{1/2}(ℝ³)` with
`‖f‖_{H^{1/2}(ℝ³)}² ≤ ∫ f² + ∑_{k=0}^2 ∫ (∂_k f)²`. -/
lemma memH12_3_of_contDiff_memLp_pderiv3 {f : Vec3 → ℝ}
    (hf_cd : ContDiff ℝ 1 f)
    (hf2 : MemLp f 2 (volume : Measure Vec3))
    (hdf2 : ∀ k : Fin 3, MemLp (pderiv3 k f) 2 (volume : Measure Vec3)) :
    MemH12_3 f ∧
      h12NormSq3 f ≤
        (∫ x : Vec3, (f x) ^ 2) + ∑ k : Fin 3, ∫ x : Vec3, (pderiv3 k f x) ^ 2 := by
  have hae0 := l2Fourier3_pderiv3_ae 0 hf_cd hf2 (hdf2 0)
  have hae1 := l2Fourier3_pderiv3_ae 1 hf_cd hf2 (hdf2 1)
  have hae2 := l2Fourier3_pderiv3_ae 2 hf_cd hf2 (hdf2 2)
  have hdom_int : Integrable
      (fun ξ : Vec3 =>
        ‖l2Fourier3 f ξ‖ ^ 2 + ∑ k : Fin 3, ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2) volume :=
    (integrable_norm_sq_l2Fourier3 f).add
      (integrable_finsetSum _ fun k _ => integrable_norm_sq_l2Fourier3 (pderiv3 k f))
  have hpw_ae : ∀ᵐ ξ : Vec3 ∂volume,
      (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2 ≤
        ‖l2Fourier3 f ξ‖ ^ 2 + ∑ k : Fin 3, ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2 := by
    filter_upwards [hae0, hae1, hae2] with ξ h0 h1 h2
    have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
      have hp := Real.two_le_pi; nlinarith
    have hk_bound : ∀ k : Fin 3,
        l2Fourier3 (pderiv3 k f) ξ =
          (2 * Real.pi * Complex.I * (ξ k : ℂ)) * l2Fourier3 f ξ →
        (ξ k) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2 ≤ ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2 := by
      intro k hk
      rw [hk, norm_mul, mul_pow]
      have hmul_norm : ‖(2 * Real.pi * Complex.I * (ξ k : ℂ))‖ ^ 2 =
          (2 * Real.pi) ^ 2 * (ξ k) ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs]
        ring
      rw [hmul_norm]
      calc (ξ k) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2
          = 1 * ((ξ k) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2) := (one_mul _).symm
        _ ≤ (2 * Real.pi) ^ 2 * ((ξ k) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h2pi (by positivity)
        _ = (2 * Real.pi) ^ 2 * (ξ k) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2 := by ring
    have hb0 := hk_bound 0 h0
    have hb1 := hk_bound 1 h1
    have hb2 := hk_bound 2 h2
    have hw_le : (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 + (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
      calc (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)
          ≤ (1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by norm_num)
        _ = 1 + ‖ξ‖ ^ 2 := Real.rpow_one _
        _ = 1 + (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
            rw [norm_sq_eq_sum_fin3 ξ]; ring
    calc (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2
        ≤ (1 + (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2) * ‖l2Fourier3 f ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
      _ = ‖l2Fourier3 f ξ‖ ^ 2 + (ξ 0) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2 +
            (ξ 1) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2 + (ξ 2) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2 := by ring
      _ ≤ ‖l2Fourier3 f ξ‖ ^ 2 + ‖l2Fourier3 (pderiv3 0 f) ξ‖ ^ 2 +
            ‖l2Fourier3 (pderiv3 1 f) ξ‖ ^ 2 + ‖l2Fourier3 (pderiv3 2 f) ξ‖ ^ 2 := by linarith
      _ = ‖l2Fourier3 f ξ‖ ^ 2 + ∑ k : Fin 3, ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2 := by
            rw [Fin.sum_univ_three]; ring
  have hmeas : AEStronglyMeasurable
      (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2) volume := by
    have hc : Continuous (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x => Or.inl (ne_of_gt (one_add_norm_sq_pos x))
    exact hc.aestronglyMeasurable.mul
      (((memLp_l2Fourier3 f).aestronglyMeasurable.norm).pow 2)
  have hint : Integrable
      (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2) volume := by
    refine hdom_int.mono' hmeas ?_
    filter_upwards [hpw_ae] with ξ hξ
    have hnn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2 :=
      mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)) (sq_nonneg _)
    rwa [Real.norm_of_nonneg hnn]
  refine ⟨⟨hf2, hint⟩, ?_⟩
  unfold h12NormSq3
  calc (∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2)
      ≤ ∫ ξ : Vec3, (‖l2Fourier3 f ξ‖ ^ 2 + ∑ k : Fin 3, ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2) :=
        integral_mono_ae hint hdom_int hpw_ae
    _ = (∫ ξ : Vec3, ‖l2Fourier3 f ξ‖ ^ 2) +
          ∑ k : Fin 3, ∫ ξ : Vec3, ‖l2Fourier3 (pderiv3 k f) ξ‖ ^ 2 := by
        rw [integral_add (integrable_norm_sq_l2Fourier3 f)
            (integrable_finsetSum _ fun k _ => integrable_norm_sq_l2Fourier3 _),
          integral_finsetSum _ fun k _ => integrable_norm_sq_l2Fourier3 _]
    _ = (∫ x : Vec3, (f x) ^ 2) + ∑ k : Fin 3, ∫ x : Vec3, (pderiv3 k f x) ^ 2 := by
        rw [integral_norm_sq_l2Fourier3 hf2]
        congr 1
        refine Finset.sum_congr rfl fun k _ => integral_norm_sq_l2Fourier3 (hdf2 k)

/-- For any `C¹` function `u : ℝ³ → ℝ` vanishing outside `B(0, 2)` and satisfying `MemH32_3 u`,
each partial derivative `∂_d u` belongs to `H^{1/2}(ℝ³)` with
`‖∂_d u‖_{H^{1/2}(ℝ³)} ≤ 2π ‖u‖_{H^{3/2}(ℝ³)}`, and `u` belongs to `L²_{-τ}(ℝ³)` (`τ < 1`) with
`(∫ (1 + ‖x‖²)^{τ - 3/2} u(x)² dx)^{1/2} ≤ ‖u‖_{H^{3/2}(ℝ³)}`. -/
private lemma memH12_3_pderiv3_and_bartnik_of_memH32_3 {u : Vec3 → ℝ} {τ : ℝ}
    (hτ_hi : τ < 1)
    (hu_cd : ContDiff ℝ 1 u)
    (hu_supp : ∀ x : Vec3, (7 / 4 : ℝ) ≤ ‖x‖ → u x = 0)
    (hu32 : MemH32_3 u) :
    (∀ d : Fin 3,
      MemH12_3 (pderiv3 d u) ∧ h12Norm3 (pderiv3 d u) ≤ (2 * Real.pi) * h32Norm3 u) ∧
    Integrable (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * (u x) ^ 2) ∧
    Real.sqrt (∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * (u x) ^ 2) ≤ h32Norm3 u := by
  refine ⟨fun d => ?_, ?_, ?_⟩
  · have hdu_cont : Continuous (pderiv3 d u) :=
      (contDiff_pderiv3 (n := 0) d hu_cd (by norm_num)).continuous
    obtain ⟨M, hM⟩ := isCompact_closedBall (0 : Vec3) 2 |>.exists_bound_of_continuousOn
      hdu_cont.continuousOn
    have hdu_vanish : ∀ x : Vec3, (2 : ℝ) ≤ ‖x‖ → pderiv3 d u x = 0 := by
      intro x hx
      have hopen : IsOpen {z : Vec3 | (7 / 4 : ℝ) < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds (show (7 / 4 : ℝ) < ‖x‖ by linarith)) fun z hz =>
          hu_supp z (le_of_lt hz)
      rw [pderiv3_eq_of_eventuallyEq hev d, pderiv3_const]
    have hdu_L2 : MemLp (pderiv3 d u) 2 (volume : Measure Vec3) := by
      rw [memLp_two_iff_integrable_sq hdu_cont.aestronglyMeasurable]
      let dom : Vec3 → ℝ := (Metric.ball (0 : Vec3) 2).indicator (fun _ => M ^ 2 + 1)
      have hdom : Integrable dom volume :=
        (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
          measurableSet_ball
      refine hdom.mono' (hdu_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      rcases lt_or_ge ‖x‖ 2 with hlt | hge
      · have hmem_ball : x ∈ Metric.ball (0 : Vec3) 2 := by
          simpa [Metric.mem_ball, dist_zero_right] using hlt
        have hmem_cb : x ∈ Metric.closedBall (0 : Vec3) 2 := Metric.ball_subset_closedBall hmem_ball
        have hb : |pderiv3 d u x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hmem_cb
        have hsq : (pderiv3 d u x) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        dsimp only [dom]
        rw [Set.indicator_of_mem hmem_ball]
        linarith
      · rw [hdu_vanish x hge]
        dsimp only [dom]
        by_cases hm : x ∈ Metric.ball (0 : Vec3) 2
        · rw [Set.indicator_of_mem hm]; nlinarith
        · rw [Set.indicator_of_notMem hm]; norm_num
    have hae := l2Fourier3_pderiv3_ae d hu_cd hu32.1 hdu_L2
    have hpw : ∀ᵐ ξ : Vec3 ∂volume,
        (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (pderiv3 d u) ξ‖ ^ 2 ≤
          (2 * Real.pi) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 u ξ‖ ^ 2) := by
      filter_upwards [hae] with ξ hξ
      rw [hξ, norm_mul, mul_pow]
      have hmul_norm : ‖(2 * Real.pi * Complex.I * (ξ d : ℂ))‖ ^ 2 =
          (2 * Real.pi) ^ 2 * (ξ d) ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs]
        ring
      rw [hmul_norm]
      have hξd_le : (ξ d) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
        have h1 : |ξ d| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ d
        have h2 : (ξ d) ^ 2 ≤ ‖ξ‖ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        linarith
      have hrpow_mul : (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) =
          (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) := by
        have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
        have heq : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
        rw [heq, Real.rpow_add hpos, Real.rpow_one]
      have hw_nn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)
      calc (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
            (((2 * Real.pi) ^ 2 * (ξ d) ^ 2) * ‖l2Fourier3 u ξ‖ ^ 2)
          = (2 * Real.pi) ^ 2 *
              (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (ξ d) ^ 2) * ‖l2Fourier3 u ξ‖ ^ 2) := by ring
        _ ≤ (2 * Real.pi) ^ 2 *
              (((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2)) * ‖l2Fourier3 u ξ‖ ^ 2) := by
            gcongr
        _ = (2 * Real.pi) ^ 2 *
              ((1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 u ξ‖ ^ 2) := by rw [hrpow_mul]
    have hmeas : AEStronglyMeasurable
        (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
          ‖l2Fourier3 (pderiv3 d u) ξ‖ ^ 2) volume := by
      have hc : Continuous (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) :=
        (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x => Or.inl (ne_of_gt (one_add_norm_sq_pos x))
      exact hc.aestronglyMeasurable.mul
        (((memLp_l2Fourier3 _).aestronglyMeasurable.norm).pow 2)
    have hdom : Integrable
        (fun ξ : Vec3 => (2 * Real.pi) ^ 2 *
          ((1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 u ξ‖ ^ 2)) volume :=
      hu32.2.const_mul ((2 * Real.pi) ^ 2)
    have hint : Integrable
        (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
          ‖l2Fourier3 (pderiv3 d u) ξ‖ ^ 2) volume := by
      refine hdom.mono' hmeas ?_
      filter_upwards [hpw] with ξ hξ
      have hnn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (pderiv3 d u) ξ‖ ^ 2 :=
        mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)) (sq_nonneg _)
      rwa [Real.norm_of_nonneg hnn]
    refine ⟨⟨hdu_L2, hint⟩, ?_⟩
    have hsq_le : h12NormSq3 (pderiv3 d u) ≤ (2 * Real.pi) ^ 2 * h32NormSq3 u := by
      unfold h12NormSq3 h32NormSq3
      calc (∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 (pderiv3 d u) ξ‖ ^ 2)
          ≤ ∫ ξ : Vec3, (2 * Real.pi) ^ 2 *
              ((1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 u ξ‖ ^ 2) :=
            integral_mono_ae hint hdom hpw
        _ = (2 * Real.pi) ^ 2 *
              ∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 u ξ‖ ^ 2 :=
            integral_const_mul _ _
    unfold h12Norm3 h32Norm3
    calc Real.sqrt (h12NormSq3 (pderiv3 d u))
        ≤ Real.sqrt ((2 * Real.pi) ^ 2 * h32NormSq3 u) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((2 * Real.pi) ^ 2) * Real.sqrt (h32NormSq3 u) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (2 * Real.pi) * Real.sqrt (h32NormSq3 u) := by
          rw [Real.sqrt_sq (by have := Real.two_le_pi; linarith)]
  · have hu_sq_int : Integrable (fun x : Vec3 => (u x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hu_cd.continuous.aestronglyMeasurable).mp hu32.1
    have hmeas : AEStronglyMeasurable
        (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * (u x) ^ 2) volume := by
      have hc : Continuous (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ))) :=
        (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x => Or.inl (ne_of_gt (one_add_norm_sq_pos x))
      exact (hc.mul (hu_cd.continuous.pow 2)).aestronglyMeasurable
    refine hu_sq_int.mono' hmeas (Eventually.of_forall fun x => ?_)
    have hw_nn : 0 ≤ (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) := le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)
    rw [Real.norm_of_nonneg (mul_nonneg hw_nn (sq_nonneg _))]
    have hw_le1 : (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) ≤ 1 := by
      calc (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ))
          ≤ (1 + ‖x‖ ^ 2) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith)
        _ = 1 := Real.rpow_zero _
    calc (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * (u x) ^ 2
        ≤ 1 * (u x) ^ 2 := mul_le_mul_of_nonneg_right hw_le1 (sq_nonneg _)
      _ = (u x) ^ 2 := one_mul _
  · have hu_sq_int : Integrable (fun x : Vec3 => (u x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hu_cd.continuous.aestronglyMeasurable).mp hu32.1
    have hbw_int : Integrable
        (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * (u x) ^ 2) volume := by
      have hc : Continuous (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ))) :=
        (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x => Or.inl (ne_of_gt (one_add_norm_sq_pos x))
      refine hu_sq_int.mono' (hc.mul (hu_cd.continuous.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      have hw_nn : 0 ≤ (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) := le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)
      rw [Real.norm_of_nonneg (mul_nonneg hw_nn (sq_nonneg _))]
      have hw_le1 : (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) ≤ 1 := by
        calc (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ))
            ≤ (1 + ‖x‖ ^ 2) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith)
          _ = 1 := Real.rpow_zero _
      nlinarith [sq_nonneg (u x)]
    apply Real.sqrt_le_sqrt
    calc (∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * (u x) ^ 2)
        ≤ ∫ x : Vec3, (u x) ^ 2 := by
          refine integral_mono hbw_int hu_sq_int fun x => ?_
          have hw_le1 : (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) ≤ 1 := by
            calc (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ))
                ≤ (1 + ‖x‖ ^ 2) ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith)
              _ = 1 := Real.rpow_zero _
          nlinarith [sq_nonneg (u x)]
      _ = ∫ ξ : Vec3, ‖l2Fourier3 u ξ‖ ^ 2 := (integral_norm_sq_l2Fourier3 hu32.1).symm
      _ ≤ h32NormSq3 u := by
          unfold h32NormSq3
          refine integral_mono (integrable_norm_sq_l2Fourier3 u) hu32.2 fun ξ => ?_
          have hw_ge1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) := by
            calc (1 : ℝ) = (1 + ‖ξ‖ ^ 2) ^ (0 : ℝ) := (Real.rpow_zero _).symm
              _ ≤ (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by norm_num)
          nlinarith [sq_nonneg ‖l2Fourier3 u ξ‖]

private lemma bartnik_deriv_local_of_memH12_3 {v : Vec3 → ℝ} {τ : ℝ}
    (hτ_hi : τ < 1)
    (hv_cont : Continuous v)
    (hv_supp : ∀ x : Vec3, (2 : ℝ) ≤ ‖x‖ → v x = 0)
    (hv12 : MemH12_3 v) :
    Integrable (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) * (v x) ^ 2) ∧
    Real.sqrt (∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) * (v x) ^ 2) ≤
      3 * h12Norm3 v := by
  have hv_sq_int : Integrable (fun x : Vec3 => (v x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv_cont.aestronglyMeasurable).mp hv12.1
  have hdom_int : Integrable (fun x : Vec3 => 9 * (v x) ^ 2) volume := hv_sq_int.const_mul 9
  have hpw : ∀ x : Vec3,
      (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) * (v x) ^ 2 ≤ 9 * (v x) ^ 2 := by
    intro x
    rcases lt_or_ge ‖x‖ 2 with hlt | hge
    · have hw_le9 : (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) ≤ 9 := by
        calc (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ))
            ≤ (1 + ‖x‖ ^ 2) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith)
          _ = 1 + ‖x‖ ^ 2 := Real.rpow_one _
          _ ≤ 9 := by nlinarith [norm_nonneg x]
      exact mul_le_mul_of_nonneg_right hw_le9 (sq_nonneg _)
    · rw [hv_supp x hge]; simp
  have hmeas : AEStronglyMeasurable
      (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) * (v x) ^ 2) volume := by
    have hc : Continuous (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ))) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun x => Or.inl (ne_of_gt (one_add_norm_sq_pos x))
    exact (hc.mul (hv_cont.pow 2)).aestronglyMeasurable
  have hint : Integrable
      (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) * (v x) ^ 2) volume := by
    refine hdom_int.mono' hmeas (Eventually.of_forall fun x => ?_)
    have hw_nn : 0 ≤ (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) :=
      le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)
    rw [Real.norm_of_nonneg (mul_nonneg hw_nn (sq_nonneg _))]
    exact hpw x
  refine ⟨hint, ?_⟩
  have hsq_le : (∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) * (v x) ^ 2) ≤
      9 * h12NormSq3 v := by
    calc (∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) * (v x) ^ 2)
        ≤ ∫ x : Vec3, 9 * (v x) ^ 2 := integral_mono hint hdom_int hpw
      _ = 9 * ∫ x : Vec3, (v x) ^ 2 := integral_const_mul _ _
      _ = 9 * ∫ ξ : Vec3, ‖l2Fourier3 v ξ‖ ^ 2 := by
          rw [← integral_norm_sq_l2Fourier3 hv12.1]
      _ ≤ 9 * h12NormSq3 v := by
          gcongr
          unfold h12NormSq3
          refine integral_mono (integrable_norm_sq_l2Fourier3 v) hv12.2 fun ξ => ?_
          have hw_ge1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
            calc (1 : ℝ) = (1 + ‖ξ‖ ^ 2) ^ (0 : ℝ) := (Real.rpow_zero _).symm
              _ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by norm_num)
          nlinarith [sq_nonneg ‖l2Fourier3 v ξ‖]
  unfold h12Norm3
  calc Real.sqrt (∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) * (v x) ^ 2)
      ≤ Real.sqrt (9 * h12NormSq3 v) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt 9 * Real.sqrt (h12NormSq3 v) := Real.sqrt_mul (by norm_num) _
    _ = 3 * Real.sqrt (h12NormSq3 v) := by
        have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
        rw [h9, Real.sqrt_sq (by norm_num)]

/-! ### 3. Exact exterior linear-dilation identity for `(gNeck n, kNeck n)` on `ℝ³` (`n ≥ 1`) -/

private def cutoff3 (x : Vec3) : ℝ := cutoff4 (x, 0)
private def extCut3 (x : Vec3) : ℝ := 1 - cutoff3 x

private lemma contDiff_cutoff3 : ContDiff ℝ (⊤ : ℕ∞) cutoff3 :=
  (contDiff_cutoff4 (n := (⊤ : ℕ∞))).comp (contDiff_pair_zero (n := (⊤ : ℕ∞)))

private lemma contDiff_extCut3 : ContDiff ℝ (⊤ : ℕ∞) extCut3 :=
  contDiff_const.sub contDiff_cutoff3

private lemma extCut3_eq_zero_of_norm_sq_le {x : Vec3} (hx : ‖x‖ ^ 2 ≤ (5 / 4 : ℝ)) :
    extCut3 x = 0 := by
  unfold extCut3 cutoff3 cutoff4 cutoffProfile1D radSq4
  dsimp only
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private lemma cutoff3_eq_zero_of_ge {x : Vec3} (hx : (7 / 4 : ℝ) ≤ ‖x‖) :
    cutoff3 x = 0 :=
  cutoff4_eq_zero_outside (p := (x, 0)) (Or.inl hx)

private lemma extCut3_eq_one_of_ge {x : Vec3} (hx : (7 / 4 : ℝ) ≤ ‖x‖) :
    extCut3 x = 1 := by
  unfold extCut3
  rw [cutoff3_eq_zero_of_ge hx, sub_zero]

private lemma abs_extCut3_le_one (x : Vec3) : |extCut3 x| ≤ 1 := by
  unfold extCut3 cutoff3 cutoff4 cutoffProfile1D
  have h0 := Real.smoothTransition.nonneg (radSq4 (x, 0) - 5 / 4)
  have h1 := Real.smoothTransition.le_one (radSq4 (x, 0) - 5 / 4)
  rw [abs_le]; constructor <;> linarith

private lemma weighted_pderiv3_extCut3_bounds (x : Vec3) :
    (∀ d : Fin 3, (1 + ‖x‖) ^ 2 * |pderiv3 d extCut3 x| ≤ 36 * tauDerivBound) ∧
    (∀ d1 d2 : Fin 3,
      (1 + ‖x‖) ^ 3 * |pderiv3 d2 (pderiv3 d1 extCut3) x| ≤ 486 * tauDerivBound) := by
  have htb_nn : 0 ≤ tauDerivBound := le_of_lt tauDerivBound_pos
  have hp1_eq : ∀ d : Fin 3, ∀ z : Vec3,
      pderiv3 d extCut3 z = -pderiv4 (Sum.inl d) cutoff4 (z, 0) := by
    intro d z
    have hfn_ext : extCut3 = fun y => (1 : ℝ) + (-1 : ℝ) * cutoff3 y := by
      ext y; unfold extCut3; ring
    have hd_c : DifferentiableAt ℝ cutoff3 z :=
      (contDiff_of_infty contDiff_cutoff3 1).differentiable one_ne_zero z
    rw [hfn_ext, pderiv3_add (differentiableAt_const 1) (hd_c.const_mul (-1)) d,
        pderiv3_const, pderiv3_const_mul hd_c (-1) d]
    change 0 + (-1 : ℝ) * pderiv4 (Sum.inl d) cutoff4 (z, 0) = _
    ring
  have hp2_eq : ∀ d1 d2 : Fin 3, ∀ z : Vec3,
      pderiv3 d2 (pderiv3 d1 extCut3) z =
        -pderiv4 (Sum.inl d2) (pderiv4 (Sum.inl d1) cutoff4) (z, 0) := by
    intro d1 d2 z
    have hfn : pderiv3 d1 extCut3 = fun y => (-1 : ℝ) * pderiv4 (Sum.inl d1) cutoff4 (y, 0) := by
      ext y; rw [hp1_eq d1 y]; ring
    have hd_p : DifferentiableAt ℝ (fun y : Vec3 => pderiv4 (Sum.inl d1) cutoff4 (y, 0)) z := by
      have hcd : ContDiff ℝ (1 : ℕ∞) (pderiv4 (Sum.inl d1) cutoff4) :=
        contDiff_pderiv4 (n := 1) (Sum.inl d1) (contDiff_cutoff4 (n := 2)) (by norm_num)
      exact (hcd.comp (contDiff_pair_zero (n := 1))).differentiable one_ne_zero z
    rw [hfn, pderiv3_const_mul hd_p (-1) d2]
    change (-1 : ℝ) * pderiv4 (Sum.inl d2) (pderiv4 (Sum.inl d1) cutoff4) (z, 0) = _
    ring
  rcases le_or_gt ‖x‖ 2 with hle2 | hgt2
  · have h1x : 1 + ‖x‖ ≤ 3 := by linarith
    have h1x_sq : (1 + ‖x‖) ^ 2 ≤ 9 := by
      calc (1 + ‖x‖) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (by positivity) h1x 2
        _ = 9 := by norm_num
    have h1x_cu : (1 + ‖x‖) ^ 3 ≤ 27 := by
      calc (1 + ‖x‖) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (by positivity) h1x 3
        _ = 27 := by norm_num
    refine ⟨fun d => ?_, fun d1 d2 => ?_⟩
    · rw [hp1_eq d x, abs_neg]
      calc (1 + ‖x‖) ^ 2 * |pderiv4 (Sum.inl d) cutoff4 (x, 0)|
          ≤ 9 * (4 * tauDerivBound) :=
            mul_le_mul h1x_sq (abs_pderiv4_cutoff4_le (Sum.inl d) (x, 0))
              (abs_nonneg _) (by norm_num)
        _ = 36 * tauDerivBound := by ring
    · rw [hp2_eq d1 d2 x, abs_neg]
      calc (1 + ‖x‖) ^ 3 * |pderiv4 (Sum.inl d2) (pderiv4 (Sum.inl d1) cutoff4) (x, 0)|
          ≤ 27 * (18 * tauDerivBound) :=
            mul_le_mul h1x_cu (abs_pderiv4_two_cutoff4_le (Sum.inl d1) (Sum.inl d2) (x, 0))
              (abs_nonneg _) (by norm_num)
        _ = 486 * tauDerivBound := by ring
  · have hopen : IsOpen {z : Vec3 | (7 / 4 : ℝ) < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have hx_in : (7 / 4 : ℝ) < ‖x‖ := by linarith
    have hev0 : extCut3 =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx_in) fun z hz => extCut3_eq_one_of_ge (le_of_lt hz)
    refine ⟨fun d => ?_, fun d1 d2 => ?_⟩
    · rw [pderiv3_eq_of_eventuallyEq hev0 d, pderiv3_const, abs_zero, mul_zero]; positivity
    · have hev1 : pderiv3 d1 extCut3 =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hx_in) fun z hz => by
          have hevZ : extCut3 =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw =>
              extCut3_eq_one_of_ge (le_of_lt hw)
          rw [pderiv3_eq_of_eventuallyEq hevZ d1, pderiv3_const]
      rw [pderiv3_eq_of_eventuallyEq hev1 d2, pderiv3_const, abs_zero, mul_zero]; positivity

/-- On the open exterior `{x ∈ ℝ³ | 9/16 < ‖x‖²}`, for every `n ≥ 1`, the neck diffeomorphism
`neckDiffeo3 n` is pure linear dilation `x ↦ lamNeck n • x`, so `(gNeck n gSeed, kNeck n kSeed)`
reduces identically to `(gSeed (lamNeck n • x), lamNeck n • kSeed (lamNeck n • x))`. -/
lemma gNeck_kNeck_eq_linear_outside {n : ℕ} (hn : 1 ≤ n)
    (gSeed kSeed : Sym2Field3) {x : Vec3} (hx : (9 / 16 : ℝ) < ‖x‖ ^ 2) :
    gNeck n gSeed x = gSeed (lamNeck n • x) ∧
    kNeck n kSeed x = lamNeck n • kSeed (lamNeck n • x) := by
  have hr2_le : (r2Neck n) ^ 2 ≤ ‖x‖ ^ 2 := by
    have hr2_half : r2Neck n ≤ (1 / 2 : ℝ) := by
      unfold r2Neck
      have hp : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hn
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    have hsq : (r2Neck n) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (r2Neck_pos n)) hr2_half 2
    linarith
  have hu_gt1 : 1 < neckCoord n (‖x‖ ^ 2) := neckCoord_gt_one_of_r2_le hr2_le
  have hscale1 : neckScale n (‖x‖ ^ 2) = 1 := by
    unfold neckScale
    rw [Real.smoothTransition.one_of_one_le (le_of_lt hu_gt1)]
    ring
  have hdscale0 : deriv (neckScale n) (‖x‖ ^ 2) = 0 := by
    rw [(hasDerivAt_neckScale n (‖x‖ ^ 2)).deriv,
        (smoothTransition_derivs_zero_outside (Or.inr hu_gt1)).1]
    ring
  have hdiff_eq : neckDiffeo3 n x = lamNeck n • x := by
    unfold neckDiffeo3; rw [hscale1, mul_one]
  have hJ_eq : ∀ p q : Fin 3,
      jacobianMat3 (neckDiffeo3 n) x p q = if p = q then lamNeck n else 0 := by
    intro p q
    rw [jacobianMat3_neckDiffeo3, hscale1, hdscale0]
    split_ifs <;> ring
  have hpb : ∀ (T : Sym2Field3) (i j : Fin 3),
      pullbackSym2_3 (neckDiffeo3 n) T x i j =
        (lamNeck n) ^ 2 * T (lamNeck n • x) i j := by
    intro T i j
    rw [pullbackSym2_3_apply, hdiff_eq]
    simp only [hJ_eq, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hL_ne : lamNeck n ≠ 0 := ne_of_gt (lamNeck_pos n)
  constructor
  · ext i j
    unfold gNeck
    rw [Matrix.smul_apply, smul_eq_mul, hpb]
    field_simp [hL_ne]
  · ext i j
    unfold kNeck
    rw [Matrix.smul_apply, smul_eq_mul, hpb, Matrix.smul_apply, smul_eq_mul]
    field_simp [hL_ne]

/-- Exact global identity on all of `ℝ³` (`n ≥ 1`): multiplying by `extCut3 x = 1 - cutoff4 (x, 0)`
replaces `(gNeck n, kNeck n)` everywhere on `ℝ³` by linear rescaling of `(gSeed, kSeed)`. -/
private lemma extCut3_gNeck_kNeck_eq {n : ℕ} (hn : 1 ≤ n)
    (gSeed kSeed : Sym2Field3) (i j : Fin 3) (x : Vec3) :
    extCut3 x * ((gNeck n gSeed - euclidMetric3) x i j) =
      extCut3 x * ((gSeed (lamNeck n • x) - euclidMetric3 (lamNeck n • x)) i j) ∧
    extCut3 x * kNeck n kSeed x i j =
      extCut3 x * (lamNeck n * kSeed (lamNeck n • x) i j) := by
  rcases le_or_gt (‖x‖ ^ 2) (1 : ℝ) with hle | hgt
  · have hz : extCut3 x = 0 := extCut3_eq_zero_of_norm_sq_le (by linarith)
    simp [hz]
  · obtain ⟨hg, hk⟩ := gNeck_kNeck_eq_linear_outside hn gSeed kSeed (by linarith : (9 / 16 : ℝ) < ‖x‖ ^ 2)
    constructor
    · congr 1
      change gNeck n gSeed x i j - euclidMetric3 x i j =
        gSeed (lamNeck n • x) i j - euclidMetric3 (lamNeck n • x) i j
      rw [hg]; rfl
    · congr 1
      rw [hk, Matrix.smul_apply, smul_eq_mul]

/-! ### 4. Chain rule for linear dilation `x ↦ H (L • x)` and exterior norm estimates -/

private lemma pderiv3_comp_smul (d : Fin 3) {H : Vec3 → ℝ} (hH : ContDiff ℝ 1 H)
    (L : ℝ) (x : Vec3) :
    pderiv3 d (fun z : Vec3 => H (L • z)) x = L * pderiv3 d H (L • x) := by
  unfold pderiv3
  let S : Vec3 →L[ℝ] Vec3 := L • ContinuousLinearMap.id ℝ Vec3
  have hS : HasFDerivAt (fun z : Vec3 => L • z) S x := S.hasFDerivAt
  have hdH : HasFDerivAt H (fderiv ℝ H (L • x)) (L • x) :=
    (hH.differentiable one_ne_zero (L • x)).hasFDerivAt
  change fderiv ℝ (H ∘ fun z : Vec3 => L • z) x (basisVec3 d) = _
  rw [(hdH.comp x hS).fderiv, ContinuousLinearMap.comp_apply]
  dsimp only [S]
  rw [_root_.smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

private lemma pderiv3_comp_smul_at (d : Fin 3) {H : Vec3 → ℝ} (L : ℝ) {x : Vec3}
    (hH : DifferentiableAt ℝ H (L • x)) :
    pderiv3 d (fun z : Vec3 => H (L • z)) x = L * pderiv3 d H (L • x) := by
  unfold pderiv3
  let S : Vec3 →L[ℝ] Vec3 := L • ContinuousLinearMap.id ℝ Vec3
  have hS : HasFDerivAt (fun z : Vec3 => L • z) S x := S.hasFDerivAt
  change fderiv ℝ (H ∘ fun z : Vec3 => L • z) x (basisVec3 d) = _
  rw [(hH.hasFDerivAt.comp x hS).fderiv, ContinuousLinearMap.comp_apply]
  dsimp only [S]
  rw [_root_.smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

private lemma pderiv3_two_comp_smul (d1 d2 : Fin 3) {H : Vec3 → ℝ} (hH : ContDiff ℝ 2 H)
    (L : ℝ) (x : Vec3) :
    pderiv3 d2 (pderiv3 d1 (fun z : Vec3 => H (L • z))) x =
      L ^ 2 * pderiv3 d2 (pderiv3 d1 H) (L • x) := by
  have h1 : pderiv3 d1 (fun z : Vec3 => H (L • z)) = fun z : Vec3 => L * pderiv3 d1 H (L • z) :=
    funext fun z => pderiv3_comp_smul d1 (hH.of_le one_le_two) L z
  have hd1H_cd : ContDiff ℝ 1 (pderiv3 d1 H) :=
    contDiff_pderiv3 (n := 1) d1 hH (by norm_num)
  have hd_comp : DifferentiableAt ℝ (fun z : Vec3 => pderiv3 d1 H (L • z)) x :=
    (hd1H_cd.comp (contDiff_smul_vec3 (n := 1) L)).differentiable one_ne_zero x
  rw [h1, pderiv3_const_mul hd_comp L d2, pderiv3_comp_smul d2 hd1H_cd L x]
  ring

private lemma pderiv3_two_mul (d1 d2 : Fin 3) {u v : Vec3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : Vec3) :
    pderiv3 d2 (pderiv3 d1 (fun z => u z * v z)) x =
      u x * pderiv3 d2 (pderiv3 d1 v) x +
      pderiv3 d2 u x * pderiv3 d1 v x +
      pderiv3 d1 u x * pderiv3 d2 v x +
      pderiv3 d2 (pderiv3 d1 u) x * v x := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  have hdu1 : ContDiff ℝ 1 (pderiv3 d1 u) := contDiff_pderiv3 (n := 1) d1 hu (by norm_num)
  have hdv1 : ContDiff ℝ 1 (pderiv3 d1 v) := contDiff_pderiv3 (n := 1) d1 hv (by norm_num)
  have hfn : pderiv3 d1 (fun z => u z * v z) =
      fun z => pderiv3 d1 u z * v z + u z * pderiv3 d1 v z :=
    funext fun z =>
      pderiv3_mul (hu1.differentiable one_ne_zero z) (hv1.differentiable one_ne_zero z) d1
  have hd_u : DifferentiableAt ℝ u x := hu1.differentiable one_ne_zero x
  have hd_v : DifferentiableAt ℝ v x := hv1.differentiable one_ne_zero x
  have hd_du : DifferentiableAt ℝ (pderiv3 d1 u) x := hdu1.differentiable one_ne_zero x
  have hd_dv : DifferentiableAt ℝ (pderiv3 d1 v) x := hdv1.differentiable one_ne_zero x
  rw [hfn, pderiv3_add (hd_du.fun_mul hd_v) (hd_u.fun_mul hd_dv) d2,
      pderiv3_mul hd_du hd_v d2, pderiv3_mul hd_u hd_dv d2]
  ring

private lemma one_add_norm_sq_rpow_half_le (x : Vec3) :
    (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 + ‖x‖ := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg x]⟩

/-- Pointwise decay bounds on all of `ℝ³` (`n ≥ 1`) for the exterior cutoff pieces
`gExt(x) = extCut3 x * ((gNeck n S.gSeed - euclidMetric3) x i j)` and
`kExt(x) = extCut3 x * kNeck n S.kSeed x i j`. -/
private lemma af_exterior_pointwise_bounds (S : SeedDecay4) {C_seed : ℝ}
    (hC_seed : 1 ≤ C_seed)
    (hseed_decay : ∀ (y : Vec3) (i j : Fin 3),
      (1 + ‖y‖) * |(S.gSeed y - euclidMetric3 y) i j| ≤ C_seed ∧
      (∀ d : Fin 3,
        (1 + ‖y‖) ^ 2 *
          |pderiv3 d (fun z => (S.gSeed z - euclidMetric3 z) i j) y| ≤ C_seed) ∧
      (∀ d1 d2 : Fin 3,
        (1 + ‖y‖) ^ 3 *
          |pderiv3 d2 (pderiv3 d1
            (fun z => (S.gSeed z - euclidMetric3 z) i j)) y| ≤ C_seed) ∧
      (1 + ‖y‖) ^ (38 / 25 : ℝ) * |S.kSeed y i j| ≤ C_seed ∧
      (∀ d : Fin 3,
        (1 + ‖y‖) ^ (63 / 25 : ℝ) *
          |pderiv3 d (fun z => S.kSeed z i j) y| ≤ C_seed))
    {n : ℕ} (hn : 1 ≤ n) (i j : Fin 3) (x : Vec3) :
    let L := lamNeck n
    let C_ext := 2000 * tauDerivBound * C_seed
    let gExt : Vec3 → ℝ := fun z =>
      extCut3 z * ((gNeck n S.gSeed - euclidMetric3) z i j)
    let kExt : Vec3 → ℝ := fun z =>
      extCut3 z * kNeck n S.kSeed z i j
    |gExt x| ≤ C_ext * L⁻¹ * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) ∧
    (∀ d : Fin 3,
      |pderiv3 d gExt x| ≤ C_ext * L⁻¹ * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) ∧
    (∀ d1 d2 : Fin 3,
      |pderiv3 d2 (pderiv3 d1 gExt) x| ≤ C_ext * L⁻¹ * (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ))) ∧
    |kExt x| ≤ C_ext * L ^ (-(13 / 25 : ℝ)) * (1 + ‖x‖ ^ 2) ^ (-(19 / 25 : ℝ)) ∧
    (∀ d : Fin 3,
      |pderiv3 d kExt x| ≤
        C_ext * L ^ (-(13 / 25 : ℝ)) * (1 + ‖x‖ ^ 2) ^ (-(63 / 50 : ℝ))) := by
  intro L C_ext gExt kExt
  have hL_ge1 : (1 : ℝ) ≤ L := by
    dsimp only [L]; unfold lamNeck
    exact one_le_pow₀ (by norm_num)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have htb_ge1 : 1 ≤ tauDerivBound := one_le_tauDerivBound
  have hC_ext_nn : 0 ≤ C_ext := by dsimp only [C_ext]; positivity
  rcases le_or_gt ‖x‖ 1 with hle1 | hgt1
  · have hopen : IsOpen {z : Vec3 | ‖z‖ ^ 2 < (5 / 4 : ℝ)} :=
      isOpen_lt (continuous_norm.pow 2) continuous_const
    have hx_in : ‖x‖ ^ 2 < (5 / 4 : ℝ) := by
      have : ‖x‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hle1 2
      linarith
    have hevG : gExt =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx_in) fun z hz => by
        dsimp only [gExt]; rw [extCut3_eq_zero_of_norm_sq_le (le_of_lt hz), zero_mul]
    have hevK : kExt =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx_in) fun z hz => by
        dsimp only [kExt]; rw [extCut3_eq_zero_of_norm_sq_le (le_of_lt hz), zero_mul]
    refine ⟨?_, fun d => ?_, fun d1 d2 => ?_, ?_, fun d => ?_⟩
    · rw [hevG.self_of_nhds, abs_zero]; positivity
    · rw [pderiv3_eq_of_eventuallyEq hevG d, pderiv3_const, abs_zero]; positivity
    · have hevG1 : pderiv3 d1 gExt =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hx_in) fun z hz => by
          have hevZ : gExt =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => by
              dsimp only [gExt]; rw [extCut3_eq_zero_of_norm_sq_le (le_of_lt hw), zero_mul]
          rw [pderiv3_eq_of_eventuallyEq hevZ d1, pderiv3_const]
      rw [pderiv3_eq_of_eventuallyEq hevG1 d2, pderiv3_const, abs_zero]; positivity
    · rw [hevK.self_of_nhds, abs_zero]; positivity
    · rw [pderiv3_eq_of_eventuallyEq hevK d, pderiv3_const, abs_zero]; positivity
  · let H : Vec3 → ℝ := fun y => (S.gSeed y - euclidMetric3 y) i j
    let K : Vec3 → ℝ := fun y => S.kSeed y i j
    have hH_cd : ContDiff ℝ (⊤ : ℕ∞) H :=
      (S.g_smooth i j).sub contDiff_const
    have hK_cd : ContDiff ℝ (⊤ : ℕ∞) K := S.k_smooth i j
    have hgExt_eq : gExt = fun z => extCut3 z * H (L • z) :=
      funext fun z => (extCut3_gNeck_kNeck_eq hn S.gSeed S.kSeed i j z).1
    have hkExt_eq : kExt = fun z => extCut3 z * (L * K (L • z)) :=
      funext fun z => (extCut3_gNeck_kNeck_eq hn S.gSeed S.kSeed i j z).2
    let HL : Vec3 → ℝ := fun z => H (L • z)
    let KL : Vec3 → ℝ := fun z => L * K (L • z)
    have hHL_cd2 : ContDiff ℝ 2 HL :=
      (contDiff_of_infty hH_cd 2).comp (contDiff_smul_vec3 (n := 2) L)
    have hKL_cd1 : ContDiff ℝ 1 KL :=
      contDiff_const.mul ((contDiff_of_infty hK_cd 1).comp (contDiff_smul_vec3 (n := 1) L))
    have hcut_cd2 : ContDiff ℝ 2 extCut3 := contDiff_of_infty contDiff_extCut3 2
    have hnorm_Lx : ‖L • x‖ = L * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hL_pos)]
    have h1Lx_ge : (L / 2) * (1 + ‖x‖) ≤ 1 + ‖L • x‖ := by
      rw [hnorm_Lx]
      have h1 : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
      have h2 : L * (1 + ‖x‖) ≤ L * (2 * ‖x‖) := mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos)
      linarith
    have h1x_pos : 0 < 1 + ‖x‖ := by linarith
    have h1Lx_pos : 0 < 1 + ‖L • x‖ := by positivity
    obtain ⟨hH0, hH1, hH2, hK0, hK1⟩ := hseed_decay (L • x) i j
    obtain ⟨hcut1_wt, hcut2_wt⟩ := weighted_pderiv3_extCut3_bounds x
    have hcut0 : |extCut3 x| ≤ 1 := abs_extCut3_le_one x
    have hHL0 : |HL x| ≤ 2 * C_seed * L⁻¹ / (1 + ‖x‖) := by
      dsimp only [HL]
      have hb : |H (L • x)| ≤ C_seed / (1 + ‖L • x‖) :=
        (le_div_iff₀ h1Lx_pos).mpr (by rw [mul_comm]; exact hH0)
      calc |H (L • x)| ≤ C_seed / ((L / 2) * (1 + ‖x‖)) :=
             hb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h1Lx_ge)
        _ = 2 * C_seed * L⁻¹ / (1 + ‖x‖) := by field_simp [ne_of_gt hL_pos, ne_of_gt h1x_pos]
    have hHL1 : ∀ d : Fin 3, |pderiv3 d HL x| ≤ 4 * C_seed * L⁻¹ / (1 + ‖x‖) ^ 2 := by
      intro d
      dsimp only [HL]
      rw [pderiv3_comp_smul d (contDiff_of_infty hH_cd 1) L x, abs_mul, abs_of_pos hL_pos]
      have hb : |pderiv3 d H (L • x)| ≤ C_seed / (1 + ‖L • x‖) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos h1Lx_pos)).mpr (by rw [mul_comm]; exact hH1 d)
      have hsq_ge : ((L / 2) * (1 + ‖x‖)) ^ 2 ≤ (1 + ‖L • x‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1Lx_ge 2
      calc L * |pderiv3 d H (L • x)|
          ≤ L * (C_seed / ((L / 2) * (1 + ‖x‖)) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (hb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge))
              (le_of_lt hL_pos)
        _ = 4 * C_seed * L⁻¹ / (1 + ‖x‖) ^ 2 := by
            field_simp [ne_of_gt hL_pos, ne_of_gt h1x_pos]; norm_num
    have hHL2 : ∀ d1 d2 : Fin 3,
        |pderiv3 d2 (pderiv3 d1 HL) x| ≤ 8 * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 := by
      intro d1 d2
      dsimp only [HL]
      rw [pderiv3_two_comp_smul d1 d2 (contDiff_of_infty hH_cd 2) L x, abs_mul,
          abs_of_pos (sq_pos_of_pos hL_pos)]
      have hb : |pderiv3 d2 (pderiv3 d1 H) (L • x)| ≤ C_seed / (1 + ‖L • x‖) ^ 3 :=
        (le_div_iff₀ (pow_pos h1Lx_pos 3)).mpr (by rw [mul_comm]; exact hH2 d1 d2)
      have hcu_ge : ((L / 2) * (1 + ‖x‖)) ^ 3 ≤ (1 + ‖L • x‖) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1Lx_ge 3
      calc L ^ 2 * |pderiv3 d2 (pderiv3 d1 H) (L • x)|
          ≤ L ^ 2 * (C_seed / ((L / 2) * (1 + ‖x‖)) ^ 3) :=
            mul_le_mul_of_nonneg_left
              (hb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hcu_ge))
              (sq_nonneg L)
        _ = 8 * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 := by
            field_simp [ne_of_gt hL_pos, ne_of_gt h1x_pos]; norm_num
    have h2_38 : (2 : ℝ) ^ (38 / 25 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (38 / 25 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = 4 := by norm_num
    have h2_63 : (2 : ℝ) ^ (63 / 25 : ℝ) ≤ 8 := by
      calc (2 : ℝ) ^ (63 / 25 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = 8 := by norm_num
    have hKL0 : |KL x| ≤ 4 * C_seed * L ^ (-(13 / 25 : ℝ)) / (1 + ‖x‖) ^ (38 / 25 : ℝ) := by
      dsimp only [KL]
      rw [abs_mul, abs_of_pos hL_pos]
      have hp_pos : 0 < (1 + ‖L • x‖) ^ (38 / 25 : ℝ) := Real.rpow_pos_of_pos h1Lx_pos _
      have hb : |K (L • x)| ≤ C_seed / (1 + ‖L • x‖) ^ (38 / 25 : ℝ) :=
        (le_div_iff₀ hp_pos).mpr (by rw [mul_comm]; exact hK0)
      have hrpow_ge : ((L / 2) * (1 + ‖x‖)) ^ (38 / 25 : ℝ) ≤ (1 + ‖L • x‖) ^ (38 / 25 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1Lx_ge (by norm_num)
      have hsplit : ((L / 2) * (1 + ‖x‖)) ^ (38 / 25 : ℝ) =
          (L ^ (38 / 25 : ℝ) / (2 : ℝ) ^ (38 / 25 : ℝ)) * (1 + ‖x‖) ^ (38 / 25 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (le_of_lt h1x_pos),
            Real.div_rpow (le_of_lt hL_pos) zero_le_two]
      have hL_comb : L / L ^ (38 / 25 : ℝ) = L ^ (-(13 / 25 : ℝ)) := by
        calc L / L ^ (38 / 25 : ℝ)
            = L ^ (1 : ℝ) * L ^ (-(38 / 25 : ℝ)) := by
              rw [div_eq_mul_inv, Real.rpow_one, Real.rpow_neg (le_of_lt hL_pos)]
          _ = L ^ (-(13 / 25 : ℝ)) := by
              rw [← Real.rpow_add hL_pos]; congr 1; norm_num
      calc L * |K (L • x)|
          ≤ L * (C_seed / ((L / 2) * (1 + ‖x‖)) ^ (38 / 25 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (hb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hrpow_ge))
              (le_of_lt hL_pos)
        _ = (2 : ℝ) ^ (38 / 25 : ℝ) * C_seed * (L / L ^ (38 / 25 : ℝ)) /
              (1 + ‖x‖) ^ (38 / 25 : ℝ) := by
            rw [hsplit]
            have h1 : L ^ (38 / 25 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hL_pos _)
            have h2 : (2 : ℝ) ^ (38 / 25 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos zero_lt_two _)
            have h3 : (1 + ‖x‖) ^ (38 / 25 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1x_pos _)
            field_simp [h1, h2, h3]
        _ ≤ 4 * C_seed * L ^ (-(13 / 25 : ℝ)) / (1 + ‖x‖) ^ (38 / 25 : ℝ) := by
            rw [hL_comb]
            gcongr
    have hKL1 : ∀ d : Fin 3,
        |pderiv3 d KL x| ≤ 8 * C_seed * L ^ (-(13 / 25 : ℝ)) / (1 + ‖x‖) ^ (63 / 25 : ℝ) := by
      intro d
      dsimp only [KL]
      have hdK : DifferentiableAt ℝ (fun z : Vec3 => K (L • z)) x := by
        have hcd : ContDiff ℝ 1 (fun z : Vec3 => K (L • z)) :=
          (contDiff_of_infty hK_cd 1).comp (contDiff_smul_vec3 (n := 1) L)
        exact hcd.differentiable one_ne_zero x
      rw [pderiv3_const_mul hdK L d,
          pderiv3_comp_smul d (contDiff_of_infty hK_cd 1) L x, ← mul_assoc, abs_mul,
          abs_of_pos (mul_pos hL_pos hL_pos)]
      have hp_pos : 0 < (1 + ‖L • x‖) ^ (63 / 25 : ℝ) := Real.rpow_pos_of_pos h1Lx_pos _
      have hb : |pderiv3 d K (L • x)| ≤ C_seed / (1 + ‖L • x‖) ^ (63 / 25 : ℝ) :=
        (le_div_iff₀ hp_pos).mpr (by rw [mul_comm]; exact hK1 d)
      have hrpow_ge : ((L / 2) * (1 + ‖x‖)) ^ (63 / 25 : ℝ) ≤ (1 + ‖L • x‖) ^ (63 / 25 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1Lx_ge (by norm_num)
      have hsplit : ((L / 2) * (1 + ‖x‖)) ^ (63 / 25 : ℝ) =
          (L ^ (63 / 25 : ℝ) / (2 : ℝ) ^ (63 / 25 : ℝ)) * (1 + ‖x‖) ^ (63 / 25 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (le_of_lt h1x_pos),
            Real.div_rpow (le_of_lt hL_pos) zero_le_two]
      have hL_comb : (L * L) / L ^ (63 / 25 : ℝ) = L ^ (-(13 / 25 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hL_pos)]
        have hLL : L * L = L ^ (2 : ℝ) := by rw [← sq, Real.rpow_two]
        rw [hLL, ← Real.rpow_add hL_pos]; congr 1; norm_num
      calc (L * L) * |pderiv3 d K (L • x)|
          ≤ (L * L) * (C_seed / ((L / 2) * (1 + ‖x‖)) ^ (63 / 25 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (hb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hrpow_ge))
              (by positivity)
        _ = (2 : ℝ) ^ (63 / 25 : ℝ) * C_seed * ((L * L) / L ^ (63 / 25 : ℝ)) /
              (1 + ‖x‖) ^ (63 / 25 : ℝ) := by
            rw [hsplit]
            have h1 : L ^ (63 / 25 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hL_pos _)
            have h2 : (2 : ℝ) ^ (63 / 25 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos zero_lt_two _)
            have h3 : (1 + ‖x‖) ^ (63 / 25 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1x_pos _)
            field_simp [h1, h2, h3]
        _ ≤ 8 * C_seed * L ^ (-(13 / 25 : ℝ)) / (1 + ‖x‖) ^ (63 / 25 : ℝ) := by
            rw [hL_comb]
            gcongr
    have hinv_half : (1 + ‖x‖)⁻¹ ≤ (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt (one_add_norm_sq_pos _))]
      exact inv_anti₀ (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _) (one_add_norm_sq_rpow_half_le x)
    have hinv_pow : ∀ α : ℝ, 0 < α →
        ((1 + ‖x‖) ^ α)⁻¹ ≤ (1 + ‖x‖ ^ 2) ^ (-(α / 2)) := by
      intro α hα
      have hr : (1 + ‖x‖ ^ 2) ^ (α / 2) ≤ (1 + ‖x‖) ^ α := by
        have h1 : (1 + ‖x‖ ^ 2) ^ (α / 2) = ((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ α := by
          rw [← Real.rpow_mul (le_of_lt (one_add_norm_sq_pos _))]; congr 1; ring
        rw [h1]
        exact Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _))
          (one_add_norm_sq_rpow_half_le x) (le_of_lt hα)
      rw [Real.rpow_neg (le_of_lt (one_add_norm_sq_pos _))]
      exact inv_anti₀ (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _) hr
    have hcut1_div : ∀ d : Fin 3, |pderiv3 d extCut3 x| ≤ 36 * tauDerivBound / (1 + ‖x‖) ^ 2 :=
      fun d => (le_div_iff₀ (sq_pos_of_pos h1x_pos)).mpr (by rw [mul_comm]; exact hcut1_wt d)
    have hcut1_div1 : ∀ d : Fin 3, |pderiv3 d extCut3 x| ≤ 36 * tauDerivBound / (1 + ‖x‖) := by
      intro d
      have h1x_ge1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith only [hgt1]
      have h1 : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith only [h1x_ge1]
      rw [le_div_iff₀ h1x_pos]
      have h2 := hcut1_wt d
      have ha_nn : 0 ≤ |pderiv3 d extCut3 x| := abs_nonneg _
      nlinarith only [h1, h2, ha_nn]
    have hcut2_div2 : ∀ d1 d2 : Fin 3,
        |pderiv3 d2 (pderiv3 d1 extCut3) x| ≤ 486 * tauDerivBound / (1 + ‖x‖) ^ 2 := by
      intro d1 d2
      have h1x_ge1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith only [hgt1]
      have h1 : (1 + ‖x‖) ^ 2 ≤ (1 + ‖x‖) ^ 3 := by nlinarith only [h1x_ge1]
      rw [le_div_iff₀ (sq_pos_of_pos h1x_pos)]
      have h2 := hcut2_wt d1 d2
      have ha_nn : 0 ≤ |pderiv3 d2 (pderiv3 d1 extCut3) x| := abs_nonneg _
      nlinarith only [h1, h2, ha_nn]
    refine ⟨?_, fun d => ?_, fun d1 d2 => ?_, ?_, fun d => ?_⟩
    · rw [hgExt_eq]; dsimp only; rw [abs_mul]
      calc |extCut3 x| * |HL x|
          ≤ 1 * (2 * C_seed * L⁻¹ / (1 + ‖x‖)) :=
            mul_le_mul hcut0 hHL0 (abs_nonneg _) zero_le_one
        _ = (2 * C_seed * L⁻¹) * (1 + ‖x‖)⁻¹ := by ring
        _ ≤ (2 * C_seed * L⁻¹) * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_half (by positivity)
        _ ≤ C_ext * L⁻¹ * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _))
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [C_ext]; nlinarith only [htb_ge1, hC_seed]
    · rw [hgExt_eq]
      have hd1 : DifferentiableAt ℝ extCut3 x :=
        (hcut_cd2.of_le one_le_two).differentiable one_ne_zero x
      have hd2 : DifferentiableAt ℝ HL x :=
        (hHL_cd2.of_le one_le_two).differentiable one_ne_zero x
      rw [pderiv3_mul hd1 hd2 d, add_comm]
      have htri := abs_add_le (extCut3 x * pderiv3 d HL x) (pderiv3 d extCut3 x * HL x)
      rw [abs_mul, abs_mul] at htri
      have p1 : |extCut3 x| * |pderiv3 d HL x| ≤ 4 * C_seed * L⁻¹ / (1 + ‖x‖) ^ 2 := by
        calc |extCut3 x| * |pderiv3 d HL x|
            ≤ 1 * (4 * C_seed * L⁻¹ / (1 + ‖x‖) ^ 2) :=
              mul_le_mul hcut0 (hHL1 d) (abs_nonneg _) zero_le_one
          _ = 4 * C_seed * L⁻¹ / (1 + ‖x‖) ^ 2 := one_mul _
      have p2 : |pderiv3 d extCut3 x| * |HL x| ≤
          72 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 2 := by
        calc |pderiv3 d extCut3 x| * |HL x|
            ≤ (36 * tauDerivBound / (1 + ‖x‖)) * (2 * C_seed * L⁻¹ / (1 + ‖x‖)) :=
              mul_le_mul (hcut1_div1 d) hHL0 (abs_nonneg _) (by positivity)
          _ = 72 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 2 := by
              field_simp [ne_of_gt h1x_pos]; norm_num
      have hsum : |extCut3 x * pderiv3 d HL x + pderiv3 d extCut3 x * HL x| ≤
          (76 * tauDerivBound * C_seed * L⁻¹) * ((1 + ‖x‖) ^ (2 : ℝ))⁻¹ := by
        rw [Real.rpow_two]
        have h76 : 4 * C_seed * L⁻¹ / (1 + ‖x‖) ^ 2 +
            72 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 2 ≤
            (76 * tauDerivBound * C_seed * L⁻¹) * ((1 + ‖x‖) ^ 2)⁻¹ := by
          rw [div_eq_mul_inv (4 * C_seed * L⁻¹),
              div_eq_mul_inv (72 * tauDerivBound * C_seed * L⁻¹), ← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith only [htb_ge1, hC_seed]
        linarith only [htri, p1, p2, h76]
      calc |extCut3 x * pderiv3 d HL x + pderiv3 d extCut3 x * HL x|
          ≤ (76 * tauDerivBound * C_seed * L⁻¹) * (1 + ‖x‖ ^ 2) ^ (-((2 : ℝ) / 2)) :=
            hsum.trans (mul_le_mul_of_nonneg_left (hinv_pow 2 two_pos) (by positivity))
        _ = (76 * tauDerivBound * C_seed * L⁻¹) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by norm_num
        _ ≤ C_ext * L⁻¹ * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _))
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [C_ext]; nlinarith only [htb_ge1, hC_seed]
    · rw [hgExt_eq, pderiv3_two_mul d1 d2 hcut_cd2 hHL_cd2 x]
      have t1 := abs_add_le
        (extCut3 x * pderiv3 d2 (pderiv3 d1 HL) x + pderiv3 d2 extCut3 x * pderiv3 d1 HL x +
          pderiv3 d1 extCut3 x * pderiv3 d2 HL x)
        (pderiv3 d2 (pderiv3 d1 extCut3) x * HL x)
      have t2 := abs_add_le
        (extCut3 x * pderiv3 d2 (pderiv3 d1 HL) x + pderiv3 d2 extCut3 x * pderiv3 d1 HL x)
        (pderiv3 d1 extCut3 x * pderiv3 d2 HL x)
      have t3 := abs_add_le
        (extCut3 x * pderiv3 d2 (pderiv3 d1 HL) x)
        (pderiv3 d2 extCut3 x * pderiv3 d1 HL x)
      rw [abs_mul] at t1 t2
      rw [abs_mul, abs_mul] at t3
      have p1 : |extCut3 x| * |pderiv3 d2 (pderiv3 d1 HL) x| ≤
          8 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 := by
        calc |extCut3 x| * |pderiv3 d2 (pderiv3 d1 HL) x|
            ≤ 1 * (8 * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3) :=
              mul_le_mul hcut0 (hHL2 d1 d2) (abs_nonneg _) zero_le_one
          _ ≤ 8 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 := by
              rw [one_mul]
              refine div_le_div_of_nonneg_right ?_ (pow_nonneg (le_of_lt h1x_pos) 3)
              refine mul_le_mul_of_nonneg_right (by nlinarith only [htb_ge1, hC_seed]) (by positivity)
      have p2 : |pderiv3 d2 extCut3 x| * |pderiv3 d1 HL x| ≤
          144 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 := by
        calc |pderiv3 d2 extCut3 x| * |pderiv3 d1 HL x|
            ≤ (36 * tauDerivBound / (1 + ‖x‖)) * (4 * C_seed * L⁻¹ / (1 + ‖x‖) ^ 2) :=
              mul_le_mul (hcut1_div1 d2) (hHL1 d1) (abs_nonneg _) (by positivity)
          _ = 144 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 := by
              field_simp [ne_of_gt h1x_pos]; norm_num
      have p3 : |pderiv3 d1 extCut3 x| * |pderiv3 d2 HL x| ≤
          144 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 := by
        calc |pderiv3 d1 extCut3 x| * |pderiv3 d2 HL x|
            ≤ (36 * tauDerivBound / (1 + ‖x‖)) * (4 * C_seed * L⁻¹ / (1 + ‖x‖) ^ 2) :=
              mul_le_mul (hcut1_div1 d1) (hHL1 d2) (abs_nonneg _) (by positivity)
          _ = 144 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 := by
              field_simp [ne_of_gt h1x_pos]; norm_num
      have p4 : |pderiv3 d2 (pderiv3 d1 extCut3) x| * |HL x| ≤
          972 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 := by
        calc |pderiv3 d2 (pderiv3 d1 extCut3) x| * |HL x|
            ≤ (486 * tauDerivBound / (1 + ‖x‖) ^ 2) * (2 * C_seed * L⁻¹ / (1 + ‖x‖)) :=
              mul_le_mul (hcut2_div2 d1 d2) hHL0 (abs_nonneg _) (by positivity)
          _ = 972 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 := by
              field_simp [ne_of_gt h1x_pos]; norm_num
      have hsum : |extCut3 x * pderiv3 d2 (pderiv3 d1 HL) x +
          pderiv3 d2 extCut3 x * pderiv3 d1 HL x +
          pderiv3 d1 extCut3 x * pderiv3 d2 HL x +
          pderiv3 d2 (pderiv3 d1 extCut3) x * HL x| ≤
          (1268 * tauDerivBound * C_seed * L⁻¹) * ((1 + ‖x‖) ^ (3 : ℝ))⁻¹ := by
        have hr3 : (1 + ‖x‖) ^ (3 : ℝ) = (1 + ‖x‖) ^ 3 := Real.rpow_natCast _ 3
        rw [hr3]
        have hcomb : 8 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 +
            144 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 +
            144 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 +
            972 * tauDerivBound * C_seed * L⁻¹ / (1 + ‖x‖) ^ 3 =
            (1268 * tauDerivBound * C_seed * L⁻¹) * ((1 + ‖x‖) ^ 3)⁻¹ := by ring
        linarith only [t1, t2, t3, p1, p2, p3, p4, hcomb]
      calc _ ≤ (1268 * tauDerivBound * C_seed * L⁻¹) * (1 + ‖x‖ ^ 2) ^ (-((3 : ℝ) / 2)) :=
            hsum.trans (mul_le_mul_of_nonneg_left (hinv_pow 3 (by norm_num)) (by positivity))
        _ ≤ C_ext * L⁻¹ * (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
            have heq : -((3 : ℝ) / 2) = -(3 / 2 : ℝ) := by norm_num
            rw [heq]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _))
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [C_ext]; nlinarith only [htb_ge1, hC_seed]
    · rw [hkExt_eq]; dsimp only; rw [abs_mul]
      calc |extCut3 x| * |KL x|
          ≤ 1 * (4 * C_seed * L ^ (-(13 / 25 : ℝ)) / (1 + ‖x‖) ^ (38 / 25 : ℝ)) :=
            mul_le_mul hcut0 hKL0 (abs_nonneg _) zero_le_one
        _ = (4 * C_seed * L ^ (-(13 / 25 : ℝ))) * ((1 + ‖x‖) ^ (38 / 25 : ℝ))⁻¹ := by ring
        _ ≤ (4 * C_seed * L ^ (-(13 / 25 : ℝ))) * (1 + ‖x‖ ^ 2) ^ (-((38 / 25 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (hinv_pow (38 / 25) (by norm_num)) (by positivity)
        _ ≤ C_ext * L ^ (-(13 / 25 : ℝ)) * (1 + ‖x‖ ^ 2) ^ (-(19 / 25 : ℝ)) := by
            have heq : -((38 / 25 : ℝ) / 2) = -(19 / 25 : ℝ) := by norm_num
            rw [heq]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _))
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hL_pos) _)
            dsimp only [C_ext]; nlinarith only [htb_ge1, hC_seed]
    · rw [hkExt_eq]
      have hd1 : DifferentiableAt ℝ extCut3 x :=
        (hcut_cd2.of_le one_le_two).differentiable one_ne_zero x
      have hd2 : DifferentiableAt ℝ KL x := hKL_cd1.differentiable one_ne_zero x
      rw [pderiv3_mul hd1 hd2 d, add_comm]
      have htri := abs_add_le (extCut3 x * pderiv3 d KL x) (pderiv3 d extCut3 x * KL x)
      rw [abs_mul, abs_mul] at htri
      have p1 : |extCut3 x| * |pderiv3 d KL x| ≤
          8 * tauDerivBound * C_seed * L ^ (-(13 / 25 : ℝ)) / (1 + ‖x‖) ^ (63 / 25 : ℝ) := by
        calc |extCut3 x| * |pderiv3 d KL x|
            ≤ 1 * (8 * C_seed * L ^ (-(13 / 25 : ℝ)) / (1 + ‖x‖) ^ (63 / 25 : ℝ)) :=
              mul_le_mul hcut0 (hKL1 d) (abs_nonneg _) zero_le_one
          _ ≤ 8 * tauDerivBound * C_seed * L ^ (-(13 / 25 : ℝ)) / (1 + ‖x‖) ^ (63 / 25 : ℝ) := by
              rw [one_mul]
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt h1x_pos) _)
              exact mul_le_mul_of_nonneg_right (by nlinarith only [htb_ge1, hC_seed])
                (Real.rpow_nonneg (le_of_lt hL_pos) _)
      have p2 : |pderiv3 d extCut3 x| * |KL x| ≤
          144 * tauDerivBound * C_seed * L ^ (-(13 / 25 : ℝ)) / (1 + ‖x‖) ^ (63 / 25 : ℝ) := by
        have hpow_add : (1 + ‖x‖) * (1 + ‖x‖) ^ (38 / 25 : ℝ) = (1 + ‖x‖) ^ (63 / 25 : ℝ) := by
          have heq : (63 / 25 : ℝ) = 1 + (38 / 25 : ℝ) := by norm_num
          rw [heq, Real.rpow_add h1x_pos, Real.rpow_one]
        calc |pderiv3 d extCut3 x| * |KL x|
            ≤ (36 * tauDerivBound / (1 + ‖x‖)) *
                (4 * C_seed * L ^ (-(13 / 25 : ℝ)) / (1 + ‖x‖) ^ (38 / 25 : ℝ)) :=
              mul_le_mul (hcut1_div1 d) hKL0 (abs_nonneg _) (by positivity)
          _ = 144 * tauDerivBound * C_seed * L ^ (-(13 / 25 : ℝ)) /
                ((1 + ‖x‖) * (1 + ‖x‖) ^ (38 / 25 : ℝ)) := by
              have hne1 : 1 + ‖x‖ ≠ 0 := ne_of_gt h1x_pos
              have hne2 : (1 + ‖x‖) ^ (38 / 25 : ℝ) ≠ 0 :=
                ne_of_gt (Real.rpow_pos_of_pos h1x_pos _)
              field_simp [hne1, hne2]; norm_num
          _ = 144 * tauDerivBound * C_seed * L ^ (-(13 / 25 : ℝ)) /
                (1 + ‖x‖) ^ (63 / 25 : ℝ) := by rw [hpow_add]
      have hsum : |extCut3 x * pderiv3 d KL x + pderiv3 d extCut3 x * KL x| ≤
          (152 * tauDerivBound * C_seed * L ^ (-(13 / 25 : ℝ))) *
            ((1 + ‖x‖) ^ (63 / 25 : ℝ))⁻¹ := by
        have hcomb : 8 * tauDerivBound * C_seed * L ^ (-(13 / 25 : ℝ)) /
              (1 + ‖x‖) ^ (63 / 25 : ℝ) +
            144 * tauDerivBound * C_seed * L ^ (-(13 / 25 : ℝ)) /
              (1 + ‖x‖) ^ (63 / 25 : ℝ) =
            (152 * tauDerivBound * C_seed * L ^ (-(13 / 25 : ℝ))) *
              ((1 + ‖x‖) ^ (63 / 25 : ℝ))⁻¹ := by ring
        linarith only [htri, p1, p2, hcomb]
      calc _ ≤ (152 * tauDerivBound * C_seed * L ^ (-(13 / 25 : ℝ))) *
              (1 + ‖x‖ ^ 2) ^ (-((63 / 25 : ℝ) / 2)) :=
            hsum.trans (mul_le_mul_of_nonneg_left (hinv_pow (63 / 25) (by norm_num))
              (by positivity))
        _ ≤ C_ext * L ^ (-(13 / 25 : ℝ)) * (1 + ‖x‖ ^ 2) ^ (-(63 / 50 : ℝ)) := by
            have heq : -((63 / 25 : ℝ) / 2) = -(63 / 50 : ℝ) := by norm_num
            rw [heq]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _))
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hL_pos) _)
            dsimp only [C_ext]; nlinarith only [htb_ge1, hC_seed]

/-- Helper converting a pointwise radial power bound `|u x| ≤ A * (1 + ‖x‖²)^p` (`2p < -3/2`)
on a continuous function `u : ℝ³ → ℝ` into `MemLp u 2 volume` and `∫ u² ≤ A² ∫ (1 + ‖x‖²)^{2p}`. -/
private lemma memLp_and_sq_integral_of_rpow_bound {u : Vec3 → ℝ} {A p : ℝ}
    (hu_cont : Continuous u) (_hA : 0 ≤ A) (hp : 2 * p < -(3 / 2 : ℝ))
    (hub : ∀ x : Vec3, |u x| ≤ A * (1 + ‖x‖ ^ 2) ^ p) :
    MemLp u 2 (volume : Measure Vec3) ∧
      (∫ x : Vec3, (u x) ^ 2) ≤ A ^ 2 * ∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (2 * p) := by
  have hr_int := integrable_one_add_norm_sq_rpow3 hp
  have hdom : Integrable (fun x : Vec3 => A ^ 2 * (1 + ‖x‖ ^ 2) ^ (2 * p)) volume :=
    hr_int.const_mul (A ^ 2)
  have hpw : ∀ x : Vec3, (u x) ^ 2 ≤ A ^ 2 * (1 + ‖x‖ ^ 2) ^ (2 * p) := by
    intro x
    rw [← sq_abs]
    calc |u x| ^ 2 ≤ (A * (1 + ‖x‖ ^ 2) ^ p) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hub x) 2
      _ = A ^ 2 * ((1 + ‖x‖ ^ 2) ^ p) ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]
      _ = A ^ 2 * (1 + ‖x‖ ^ 2) ^ (2 * p) := by
          rw [← Real.rpow_mul (le_of_lt (one_add_norm_sq_pos _))]; congr 2; ring
  have hu_sq_int : Integrable (fun x : Vec3 => (u x) ^ 2) volume := by
    refine hdom.mono' (hu_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpw x
  refine ⟨(memLp_two_iff_integrable_sq hu_cont.aestronglyMeasurable).mpr hu_sq_int, ?_⟩
  calc (∫ x : Vec3, (u x) ^ 2)
      ≤ ∫ x : Vec3, A ^ 2 * (1 + ‖x‖ ^ 2) ^ (2 * p) := integral_mono hu_sq_int hdom hpw
    _ = A ^ 2 * ∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (2 * p) := integral_const_mul _ _

/-! ### 5. Main theorem: globally asymptotically flat vacuum trapped surfaces in `H^{3/2} × H^{1/2}` -/

private lemma exists_global_poly_decay (S : SeedDecay4) {C_seed : ℝ}
    (hC_seed1 : 1 ≤ C_seed)
    (hseed_decay : ∀ (x : Vec3) (i j : Fin 3),
      (1 + ‖x‖) * |(S.gSeed x - euclidMetric3 x) i j| ≤ C_seed ∧
      (∀ d : Fin 3,
        (1 + ‖x‖) ^ 2 *
          |pderiv3 d (fun y => (S.gSeed y - euclidMetric3 y) i j) x| ≤ C_seed) ∧
      (∀ d1 d2 : Fin 3,
        (1 + ‖x‖) ^ 3 *
          |pderiv3 d2 (pderiv3 d1
            (fun y => (S.gSeed y - euclidMetric3 y) i j)) x| ≤ C_seed) ∧
      (1 + ‖x‖) ^ (38 / 25 : ℝ) * |S.kSeed x i j| ≤ C_seed ∧
      (∀ d : Fin 3,
        (1 + ‖x‖) ^ (63 / 25 : ℝ) *
          |pderiv3 d (fun y => S.kSeed y i j) x| ≤ C_seed))
    {n : ℕ} (hn : 1 ≤ n) :
    let g : Sym2Field3 := gNeck n S.gSeed
    let k : Sym2Field3 := kNeck n S.kSeed
    ∃ C_decay : ℝ, 0 < C_decay ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 + ‖x‖) * |(g - euclidMetric3) x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ 2 *
            |pderiv3 d (fun y => (g - euclidMetric3) y i j) x| ≤ C_decay) ∧
        (∀ d1 d2 : Fin 3,
          (1 + ‖x‖) ^ 3 *
            |pderiv3 d2 (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x| ≤ C_decay) ∧
        (1 + ‖x‖) ^ (38 / 25 : ℝ) * |k x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d (fun y => k y i j) x| ≤ C_decay)) := by
  intro g k
  let L : ℝ := lamNeck n
  have hL_ge1 : (1 : ℝ) ≤ L := by dsimp only [L]; unfold lamNeck; exact one_le_pow₀ (by norm_num)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hg_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g x i j) :=
    contDiff_infty_gNeck_entry S n
  have hk_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k x i j) :=
    contDiff_infty_kNeck_entry S n
  let φ_ij : Fin 3 → Fin 3 → Vec3 → ℝ := fun i j x =>
    (1 + ‖x‖) * |(g - euclidMetric3) x i j| +
    (∑ d : Fin 3, (1 + ‖x‖) ^ 2 *
      |pderiv3 d (fun y => (g - euclidMetric3) y i j) x|) +
    (∑ d1 : Fin 3, ∑ d2 : Fin 3, (1 + ‖x‖) ^ 3 *
      |pderiv3 d2 (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x|) +
    (1 + ‖x‖) ^ (38 / 25 : ℝ) * |k x i j| +
    (∑ d : Fin 3, (1 + ‖x‖) ^ (63 / 25 : ℝ) * |pderiv3 d (fun y => k y i j) x|)
  let Φ_all : Vec3 → ℝ := fun x => ∑ i : Fin 3, ∑ j : Fin 3, φ_ij i j x
  have hΦ_cont : Continuous Φ_all := by
    dsimp only [Φ_all, φ_ij]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have h1x : Continuous (fun x : Vec3 => 1 + ‖x‖) := continuous_const.add continuous_norm
    have hG_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 => (g - euclidMetric3) y i j) :=
      (hg_smooth i j).sub contDiff_const
    have hK_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 => k y i j) := hk_smooth i j
    have c1 : Continuous (fun x : Vec3 => (1 + ‖x‖) * |(g - euclidMetric3) x i j|) :=
      h1x.mul hG_cd.continuous.abs
    have c2 : Continuous (fun x : Vec3 => ∑ d : Fin 3, (1 + ‖x‖) ^ 2 *
        |pderiv3 d (fun y => (g - euclidMetric3) y i j) x|) :=
      continuous_finsetSum _ fun d _ =>
        (h1x.pow 2).mul ((contDiff_pderiv3 (n := 0) d (contDiff_of_infty hG_cd 1)
          (by norm_num)).continuous.abs)
    have c3 : Continuous (fun x : Vec3 => ∑ d1 : Fin 3, ∑ d2 : Fin 3, (1 + ‖x‖) ^ 3 *
        |pderiv3 d2 (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x|) :=
      continuous_finsetSum _ fun d1 _ => continuous_finsetSum _ fun d2 _ =>
        (h1x.pow 3).mul ((contDiff_pderiv3 (n := 0) d2
          (contDiff_pderiv3 (n := 1) d1 (contDiff_of_infty hG_cd 2) (by norm_num))
          (by norm_num)).continuous.abs)
    have c4 : Continuous (fun x : Vec3 => (1 + ‖x‖) ^ (38 / 25 : ℝ) * |k x i j|) :=
      (h1x.rpow_const fun x => Or.inl (ne_of_gt (by linarith [norm_nonneg x]))).mul hK_cd.continuous.abs
    have c5 : Continuous (fun x : Vec3 => ∑ d : Fin 3, (1 + ‖x‖) ^ (63 / 25 : ℝ) *
        |pderiv3 d (fun y => k y i j) x|) :=
      continuous_finsetSum _ fun d _ =>
        (h1x.rpow_const fun x => Or.inl (ne_of_gt (by linarith [norm_nonneg x]))).mul
          ((contDiff_pderiv3 (n := 0) d (contDiff_of_infty hK_cd 1) (by norm_num)).continuous.abs)
    exact (((c1.add c2).add c3).add c4).add c5
  obtain ⟨M_ball, hM_ball⟩ := isCompact_closedBall (0 : Vec3) 2 |>.exists_bound_of_continuousOn
    hΦ_cont.continuousOn
  let C_decay : ℝ := max 1 M_ball + 8 * C_seed
  refine ⟨C_decay, by dsimp only [C_decay]; linarith [le_max_left (1 : ℝ) M_ball], ?_⟩
  intro x i j
  have h1x_nn : 0 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  rcases le_or_gt ‖x‖ 2 with hle2 | hgt2
  · have hmem : x ∈ Metric.closedBall (0 : Vec3) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hle2
    have hΦ_le : Φ_all x ≤ M_ball :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM_ball x hmem)
    have hφ_nn : ∀ a b : Fin 3, 0 ≤ φ_ij a b x := by
      intro a b
      dsimp only [φ_ij]
      have n1 : 0 ≤ (1 + ‖x‖) * |(g - euclidMetric3) x a b| := mul_nonneg h1x_nn (abs_nonneg _)
      have n2 : 0 ≤ ∑ d : Fin 3, (1 + ‖x‖) ^ 2 *
          |pderiv3 d (fun y => (g - euclidMetric3) y a b) x| :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
      have n3 : 0 ≤ ∑ d1 : Fin 3, ∑ d2 : Fin 3, (1 + ‖x‖) ^ 3 *
          |pderiv3 d2 (pderiv3 d1 (fun y => (g - euclidMetric3) y a b)) x| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (pow_nonneg h1x_nn 3) (abs_nonneg _)
      have n4 : 0 ≤ (1 + ‖x‖) ^ (38 / 25 : ℝ) * |k x a b| :=
        mul_nonneg (Real.rpow_nonneg h1x_nn _) (abs_nonneg _)
      have n5 : 0 ≤ ∑ d : Fin 3, (1 + ‖x‖) ^ (63 / 25 : ℝ) * |pderiv3 d (fun y => k y a b) x| :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg h1x_nn _) (abs_nonneg _)
      linarith only [n1, n2, n3, n4, n5]
    have hij_le : φ_ij i j x ≤ Φ_all x := by
      dsimp only [Φ_all]
      calc φ_ij i j x ≤ ∑ b : Fin 3, φ_ij i b x :=
            Finset.single_le_sum (fun b _ => hφ_nn i b) (Finset.mem_univ j)
        _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, φ_ij a b x :=
            Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hφ_nn a b)
              (Finset.mem_univ i)
    have hM_le_Cd : M_ball ≤ C_decay := by
      dsimp only [C_decay]; linarith [le_max_right (1 : ℝ) M_ball]
    have htot_le : φ_ij i j x ≤ C_decay := hij_le.trans (hΦ_le.trans hM_le_Cd)
    dsimp only [φ_ij] at htot_le
    have hs2_nn : 0 ≤ ∑ d : Fin 3, (1 + ‖x‖) ^ 2 *
        |pderiv3 d (fun y => (g - euclidMetric3) y i j) x| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
    have hs3_nn : 0 ≤ ∑ d1 : Fin 3, ∑ d2 : Fin 3, (1 + ‖x‖) ^ 3 *
        |pderiv3 d2 (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (pow_nonneg h1x_nn 3) (abs_nonneg _)
    have hs5_nn : 0 ≤ ∑ d : Fin 3, (1 + ‖x‖) ^ (63 / 25 : ℝ) *
        |pderiv3 d (fun y => k y i j) x| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg h1x_nn _) (abs_nonneg _)
    have hc1_nn : 0 ≤ (1 + ‖x‖) * |(g - euclidMetric3) x i j| := mul_nonneg h1x_nn (abs_nonneg _)
    have hc4_nn : 0 ≤ (1 + ‖x‖) ^ (38 / 25 : ℝ) * |k x i j| :=
      mul_nonneg (Real.rpow_nonneg h1x_nn _) (abs_nonneg _)
    refine ⟨by linarith only [htot_le, hs2_nn, hs3_nn, hs5_nn, hc4_nn],
            fun d => ?_, fun d1 d2 => ?_,
            by linarith only [htot_le, hc1_nn, hs2_nn, hs3_nn, hs5_nn],
            fun d => ?_⟩
    · have hsingle : (1 + ‖x‖) ^ 2 * |pderiv3 d (fun y => (g - euclidMetric3) y i j) x| ≤
          ∑ d' : Fin 3, (1 + ‖x‖) ^ 2 *
            |pderiv3 d' (fun y => (g - euclidMetric3) y i j) x| :=
        Finset.single_le_sum
          (f := fun d' : Fin 3 => (1 + ‖x‖) ^ 2 *
            |pderiv3 d' (fun y => (g - euclidMetric3) y i j) x|)
          (fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
          (Finset.mem_univ d)
      linarith only [hsingle, htot_le, hc1_nn, hs3_nn, hc4_nn, hs5_nn]
    · have hsingle1 : (1 + ‖x‖) ^ 3 *
          |pderiv3 d2 (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x| ≤
          ∑ d2' : Fin 3, (1 + ‖x‖) ^ 3 *
            |pderiv3 d2' (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x| :=
        Finset.single_le_sum
          (f := fun d2' : Fin 3 => (1 + ‖x‖) ^ 3 *
            |pderiv3 d2' (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x|)
          (fun _ _ => mul_nonneg (pow_nonneg h1x_nn 3) (abs_nonneg _))
          (Finset.mem_univ d2)
      have hsingle2 : (∑ d2' : Fin 3, (1 + ‖x‖) ^ 3 *
            |pderiv3 d2' (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x|) ≤
          ∑ d1' : Fin 3, ∑ d2' : Fin 3, (1 + ‖x‖) ^ 3 *
            |pderiv3 d2' (pderiv3 d1' (fun y => (g - euclidMetric3) y i j)) x| :=
        Finset.single_le_sum
          (f := fun d1' : Fin 3 => ∑ d2' : Fin 3, (1 + ‖x‖) ^ 3 *
            |pderiv3 d2' (pderiv3 d1' (fun y => (g - euclidMetric3) y i j)) x|)
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (pow_nonneg h1x_nn 3) (abs_nonneg _)) (Finset.mem_univ d1)
      linarith only [hsingle1, hsingle2, htot_le, hc1_nn, hs2_nn, hc4_nn, hs5_nn]
    · have hsingle : (1 + ‖x‖) ^ (63 / 25 : ℝ) * |pderiv3 d (fun y => k y i j) x| ≤
          ∑ d' : Fin 3, (1 + ‖x‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d' (fun y => k y i j) x| :=
        Finset.single_le_sum
          (f := fun d' : Fin 3 => (1 + ‖x‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d' (fun y => k y i j) x|)
          (fun _ _ => mul_nonneg (Real.rpow_nonneg h1x_nn _) (abs_nonneg _))
          (Finset.mem_univ d)
      linarith only [hsingle, htot_le, hc1_nn, hs2_nn, hs3_nn, hc4_nn]
  · have hopen : IsOpen {z : Vec3 | (7 / 4 : ℝ) < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have hx_in : (7 / 4 : ℝ) < ‖x‖ := by linarith
    let H : Vec3 → ℝ := fun y => (S.gSeed y - euclidMetric3 y) i j
    let K : Vec3 → ℝ := fun y => S.kSeed y i j
    have hH_cd : ContDiff ℝ (⊤ : ℕ∞) H := (S.g_smooth i j).sub contDiff_const
    have hK_cd : ContDiff ℝ (⊤ : ℕ∞) K := S.k_smooth i j
    have hevG : (fun y : Vec3 => (g - euclidMetric3) y i j) =ᶠ[𝓝 x] fun y => H (L • y) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx_in) fun z hz => by
        have h1 := (extCut3_gNeck_kNeck_eq hn S.gSeed S.kSeed i j z).1
        rw [extCut3_eq_one_of_ge (le_of_lt hz), one_mul, one_mul] at h1
        exact h1
    have hevK : (fun y : Vec3 => k y i j) =ᶠ[𝓝 x] fun y => L * K (L • y) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx_in) fun z hz => by
        have h2 := (extCut3_gNeck_kNeck_eq hn S.gSeed S.kSeed i j z).2
        rw [extCut3_eq_one_of_ge (le_of_lt hz), one_mul, one_mul] at h2
        exact h2
    have hnorm_Lx : ‖L • x‖ = L * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hL_pos)]
    have h1Lx_ge : (L / 2) * (1 + ‖x‖) ≤ 1 + ‖L • x‖ := by
      rw [hnorm_Lx]
      have h1 : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
      have h2 : L * (1 + ‖x‖) ≤ L * (2 * ‖x‖) := mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos)
      linarith
    have h1x_pos : 0 < 1 + ‖x‖ := by linarith
    obtain ⟨hH0, hH1, hH2, hK0, hK1⟩ := hseed_decay (L • x) i j
    have h8_le_Cd : 8 * C_seed ≤ C_decay := by
      dsimp only [C_decay]; linarith [le_max_left (1 : ℝ) M_ball]
    refine ⟨?_, fun d => ?_, fun d1 d2 => ?_, ?_, fun d => ?_⟩
    · have hGx : (g - euclidMetric3) x i j = H (L • x) := hevG.self_of_nhds
      rw [hGx]
      have hle : (L / 2) * (1 + ‖x‖) * |H (L • x)| ≤ C_seed :=
        (mul_le_mul_of_nonneg_right h1Lx_ge (abs_nonneg _)).trans hH0
      have h2 : (1 + ‖x‖) * |H (L • x)| ≤ 2 * C_seed / L := by
        rw [le_div_iff₀ hL_pos]
        have hid : (1 + ‖x‖) * |H (L • x)| * L =
            2 * ((L / 2) * (1 + ‖x‖) * |H (L • x)|) := by ring
        linarith only [hid, hle]
      have hdiv : 2 * C_seed / L ≤ 2 * C_seed := div_le_self (by positivity) hL_ge1
      linarith only [h2, hdiv, h8_le_Cd, hC_seed1]
    · rw [pderiv3_eq_of_eventuallyEq hevG d, pderiv3_comp_smul d (contDiff_of_infty hH_cd 1) L x,
          abs_mul, abs_of_pos hL_pos]
      have hsq : ((L / 2) * (1 + ‖x‖)) ^ 2 ≤ (1 + ‖L • x‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1Lx_ge 2
      have hle : ((L / 2) * (1 + ‖x‖)) ^ 2 * |pderiv3 d H (L • x)| ≤ C_seed :=
        (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)).trans (hH1 d)
      have h4 : (1 + ‖x‖) ^ 2 * (L * |pderiv3 d H (L • x)|) ≤ 4 * C_seed / L := by
        rw [le_div_iff₀ hL_pos]
        have hid : (1 + ‖x‖) ^ 2 * (L * |pderiv3 d H (L • x)|) * L =
            4 * (((L / 2) * (1 + ‖x‖)) ^ 2 * |pderiv3 d H (L • x)|) := by ring
        linarith only [hid, hle]
      have hdiv : 4 * C_seed / L ≤ 4 * C_seed := div_le_self (by positivity) hL_ge1
      linarith only [h4, hdiv, h8_le_Cd, hC_seed1]
    · have hevG1 : pderiv3 d1 (fun y : Vec3 => (g - euclidMetric3) y i j) =ᶠ[𝓝 x]
          pderiv3 d1 (fun y => H (L • y)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hx_in) fun z hz => by
          have hevZ : (fun y : Vec3 => (g - euclidMetric3) y i j) =ᶠ[𝓝 z]
              fun y => H (L • y) :=
            Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => by
              have h1 := (extCut3_gNeck_kNeck_eq hn S.gSeed S.kSeed i j w).1
              rw [extCut3_eq_one_of_ge (le_of_lt hw), one_mul, one_mul] at h1
              exact h1
          exact pderiv3_eq_of_eventuallyEq hevZ d1
      rw [pderiv3_eq_of_eventuallyEq hevG1 d2,
          pderiv3_two_comp_smul d1 d2 (contDiff_of_infty hH_cd 2) L x,
          abs_mul, abs_of_pos (sq_pos_of_pos hL_pos)]
      have hcu : ((L / 2) * (1 + ‖x‖)) ^ 3 ≤ (1 + ‖L • x‖) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1Lx_ge 3
      have hle : ((L / 2) * (1 + ‖x‖)) ^ 3 * |pderiv3 d2 (pderiv3 d1 H) (L • x)| ≤ C_seed :=
        (mul_le_mul_of_nonneg_right hcu (abs_nonneg _)).trans (hH2 d1 d2)
      have h8 : (1 + ‖x‖) ^ 3 * (L ^ 2 * |pderiv3 d2 (pderiv3 d1 H) (L • x)|) ≤
          8 * C_seed / L := by
        rw [le_div_iff₀ hL_pos]
        have hid : (1 + ‖x‖) ^ 3 * (L ^ 2 * |pderiv3 d2 (pderiv3 d1 H) (L • x)|) * L =
            8 * (((L / 2) * (1 + ‖x‖)) ^ 3 * |pderiv3 d2 (pderiv3 d1 H) (L • x)|) := by ring
        linarith only [hid, hle]
      have hdiv : 8 * C_seed / L ≤ 8 * C_seed := div_le_self (by positivity) hL_ge1
      linarith only [h8, hdiv, h8_le_Cd]
    · have hKx : k x i j = L * K (L • x) := hevK.self_of_nhds
      rw [hKx, abs_mul, abs_of_pos hL_pos]
      have hrpow : ((L / 2) * (1 + ‖x‖)) ^ (38 / 25 : ℝ) ≤ (1 + ‖L • x‖) ^ (38 / 25 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1Lx_ge (by norm_num)
      have hle : ((L / 2) * (1 + ‖x‖)) ^ (38 / 25 : ℝ) * |K (L • x)| ≤ C_seed :=
        (mul_le_mul_of_nonneg_right hrpow (abs_nonneg _)).trans hK0
      rw [Real.mul_rpow (by positivity) (le_of_lt h1x_pos),
          Real.div_rpow (le_of_lt hL_pos) zero_le_two] at hle
      have h2_38 : (2 : ℝ) ^ (38 / 25 : ℝ) ≤ 4 := by
        calc (2 : ℝ) ^ (38 / 25 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          _ = 4 := by norm_num
      have hL_le : L ≤ L ^ (38 / 25 : ℝ) := by
        calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
          _ ≤ L ^ (38 / 25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      have h4 : (1 + ‖x‖) ^ (38 / 25 : ℝ) * (L * |K (L • x)|) ≤ 4 * C_seed := by
        have hpos2 : 0 < (2 : ℝ) ^ (38 / 25 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
        have hmul2 := mul_le_mul_of_nonneg_left hle (le_of_lt hpos2)
        have hcancel : (2 : ℝ) ^ (38 / 25 : ℝ) *
            (L ^ (38 / 25 : ℝ) / (2 : ℝ) ^ (38 / 25 : ℝ) *
              (1 + ‖x‖) ^ (38 / 25 : ℝ) * |K (L • x)|) =
            L ^ (38 / 25 : ℝ) * ((1 + ‖x‖) ^ (38 / 25 : ℝ) * |K (L • x)|) := by
          field_simp [ne_of_gt hpos2]
        rw [hcancel] at hmul2
        have h1 : L * ((1 + ‖x‖) ^ (38 / 25 : ℝ) * |K (L • x)|) ≤
            L ^ (38 / 25 : ℝ) * ((1 + ‖x‖) ^ (38 / 25 : ℝ) * |K (L • x)|) :=
          mul_le_mul_of_nonneg_right hL_le (by positivity)
        have h2 : (2 : ℝ) ^ (38 / 25 : ℝ) * C_seed ≤ 4 * C_seed :=
          mul_le_mul_of_nonneg_right h2_38 (by linarith only [hC_seed1])
        linarith only [h1, hmul2, h2]
      linarith only [h4, h8_le_Cd, hC_seed1]
    · rw [pderiv3_eq_of_eventuallyEq hevK d]
      have hdK : DifferentiableAt ℝ (fun y : Vec3 => K (L • y)) x := by
        have hcd : ContDiff ℝ 1 (fun y : Vec3 => K (L • y)) :=
          (contDiff_of_infty hK_cd 1).comp (contDiff_smul_vec3 (n := 1) L)
        exact hcd.differentiable one_ne_zero x
      rw [pderiv3_const_mul hdK L d,
          pderiv3_comp_smul d (contDiff_of_infty hK_cd 1) L x, ← mul_assoc, abs_mul,
          abs_of_pos (mul_pos hL_pos hL_pos)]
      have hrpow : ((L / 2) * (1 + ‖x‖)) ^ (63 / 25 : ℝ) ≤ (1 + ‖L • x‖) ^ (63 / 25 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1Lx_ge (by norm_num)
      have hle : ((L / 2) * (1 + ‖x‖)) ^ (63 / 25 : ℝ) * |pderiv3 d K (L • x)| ≤ C_seed :=
        (mul_le_mul_of_nonneg_right hrpow (abs_nonneg _)).trans (hK1 d)
      rw [Real.mul_rpow (by positivity) (le_of_lt h1x_pos),
          Real.div_rpow (le_of_lt hL_pos) zero_le_two] at hle
      have h2_63 : (2 : ℝ) ^ (63 / 25 : ℝ) ≤ 8 := by
        calc (2 : ℝ) ^ (63 / 25 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          _ = 8 := by norm_num
      have hL2_le : L * L ≤ L ^ (63 / 25 : ℝ) := by
        calc L * L = L ^ (2 : ℝ) := by rw [← sq, Real.rpow_two]
          _ ≤ L ^ (63 / 25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      have h8 : (1 + ‖x‖) ^ (63 / 25 : ℝ) * ((L * L) * |pderiv3 d K (L • x)|) ≤
          8 * C_seed := by
        have hpos2 : 0 < (2 : ℝ) ^ (63 / 25 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
        have hmul2 := mul_le_mul_of_nonneg_left hle (le_of_lt hpos2)
        have hcancel : (2 : ℝ) ^ (63 / 25 : ℝ) *
            (L ^ (63 / 25 : ℝ) / (2 : ℝ) ^ (63 / 25 : ℝ) *
              (1 + ‖x‖) ^ (63 / 25 : ℝ) * |pderiv3 d K (L • x)|) =
            L ^ (63 / 25 : ℝ) * ((1 + ‖x‖) ^ (63 / 25 : ℝ) * |pderiv3 d K (L • x)|) := by
          field_simp [ne_of_gt hpos2]
        rw [hcancel] at hmul2
        have h1 : (L * L) * ((1 + ‖x‖) ^ (63 / 25 : ℝ) * |pderiv3 d K (L • x)|) ≤
            L ^ (63 / 25 : ℝ) * ((1 + ‖x‖) ^ (63 / 25 : ℝ) * |pderiv3 d K (L • x)|) :=
          mul_le_mul_of_nonneg_right hL2_le (by positivity)
        have h2 : (2 : ℝ) ^ (63 / 25 : ℝ) * C_seed ≤ 8 * C_seed :=
          mul_le_mul_of_nonneg_right h2_63 (by linarith only [hC_seed1])
        linarith only [h1, hmul2, h2]
      linarith only [h8, h8_le_Cd]

set_option maxHeartbeats 600000 in
/-- **Global asymptotically flat seed-to-counterexample compression engine on `ℝ³`**:
given any 4D-lifted vacuum seed `S : SeedLift4` whose 3D slice `(S.gSeed, S.kSeed)` is
asymptotically Schwarzschild of positive monopole / ADM mass coefficient `afMassSeed > 0` with
`O(‖x‖^{-26/25})` value error, `O(‖x‖^{-51/25})` first-derivative error, and global
`O((1 + ‖x‖)^{-1 - m})` (`m ≤ 2`) / `O((1 + ‖x‖)^{-38/25 - m})` (`m ≤ 1`) decay, for every `ε > 0`
and every Bartnik weight `τ ∈ (1/2, 1)` the neck-compressed vacuum data
`(gNeck n S.gSeed, kNeck n S.kSeed)` at sufficiently large even scale `n = 2m` is globally `C^∞`,
satisfies the exact 3D Einstein vacuum constraint equations on `ℝ³`, contains a trapped round
`2`-sphere inside `B(0, 1)`, has strictly positive monopole / ADM mass coefficient `0 < m_ADM < ε`
with uniform exterior Schwarzschild errors `≤ ε ‖x‖^{-26/25}` (values) and `≤ ε ‖x‖^{-51/25}`
(first derivatives), and achieves `< ε` simultaneously in the global `H^{1/2}(ℝ³)` norm of `k`,
the global `H^{1/2}(ℝ³)` norm of `∂(g - I₃)` (`Ḣ¹ ∩ Ḣ^{3/2}`), the full first-order Bartnik
`W^{1,2}_{-τ}(ℝ³)` norms of `g - I₃` (both `L²_{-τ}` and growing-weight `(1 + ‖x‖²)^{(τ - 1/2)/2} ∂(g - I₃) ∈ L²`),
and the local open-ball restriction norm on `B(0, 1)`. -/
theorem exists_af_compressed_global_norms (S : SeedDecay4)
    (hS : ∃ (afMassSeed C_seed : ℝ),
      0 < afMassSeed ∧ 1 ≤ C_seed ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |(S.gSeed x - euclidMetric3 x) i j -
              (2 * afMassSeed / ‖x‖) * (x i * x j / ‖x‖ ^ 2)| ≤
            C_seed * ‖x‖ ^ (-(26 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          DifferentiableAt ℝ
            (fun z : Vec3 =>
              (S.gSeed z - euclidMetric3 z) i j -
                (2 * afMassSeed / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) x ∧
          ∀ d : Fin 3,
            |pderiv3 d
              (fun z : Vec3 =>
                (S.gSeed z - euclidMetric3 z) i j -
                  (2 * afMassSeed / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) x| ≤
              C_seed * ‖x‖ ^ (-(51 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 + ‖x‖) * |(S.gSeed x - euclidMetric3 x) i j| ≤ C_seed ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ 2 *
            |pderiv3 d (fun y => (S.gSeed y - euclidMetric3 y) i j) x| ≤ C_seed) ∧
        (∀ d1 d2 : Fin 3,
          (1 + ‖x‖) ^ 3 *
            |pderiv3 d2 (pderiv3 d1
              (fun y => (S.gSeed y - euclidMetric3 y) i j)) x| ≤ C_seed) ∧
        (1 + ‖x‖) ^ (38 / 25 : ℝ) * |S.kSeed x i j| ≤ C_seed ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d (fun y => S.kSeed y i j) x| ≤ C_seed)))
    {ε τ : ℝ} (hε : 0 < ε) (hτ_lo : (1 / 2 : ℝ) < τ) (hτ_hi : τ < 1) :
    ∃ (n : ℕ) (m_ADM C_decay : ℝ),
      1 ≤ n ∧ lambdaCore n < ε ∧ 0 < m_ADM ∧ m_ADM < ε ∧ 0 < C_decay ∧
      let g := gNeck n S.gSeed
      let k := kNeck n S.kSeed
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k x i j)) ∧
      SatisfiesVacuumConstraints3 g k Set.univ ∧
      (∀ i j : Fin 3, MemH12_3 (fun x : Vec3 => k x i j)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, h12Norm3 (fun x : Vec3 => k x i j)) < ε ∧
      (∀ d i j : Fin 3,
        MemH12_3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j))) ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        h12Norm3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j))) < ε ∧
      (∀ i j : Fin 3,
        Integrable (fun x : Vec3 =>
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2)) < ε ∧
      (∀ d i j : Fin 3,
        Integrable (fun x : Vec3 =>
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2)) ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2)) < ε ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k < ε ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |(g - euclidMetric3) x i j - (2 * m_ADM / ‖x‖) * (x i * x j / ‖x‖ ^ 2)| ≤
            ε * ‖x‖ ^ (-(26 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (d i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |pderiv3 d (fun z : Vec3 =>
            (g - euclidMetric3) z i j - (2 * m_ADM / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) x| ≤
            ε * ‖x‖ ^ (-(51 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 + ‖x‖) * |(g - euclidMetric3) x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ 2 *
            |pderiv3 d (fun y => (g - euclidMetric3) y i j) x| ≤ C_decay) ∧
        (∀ d1 d2 : Fin 3,
          (1 + ‖x‖) ^ 3 *
            |pderiv3 d2 (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x| ≤ C_decay) ∧
        (1 + ‖x‖) ^ (38 / 25 : ℝ) * |k x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d (fun y => k y i j) x| ≤ C_decay)) := by
  have _ := hτ_lo
  obtain ⟨afMassSeed, C_seed, hm_seed_pos, hC_seed1, hseed_schw, hseed_dschw, hseed_decay⟩ := hS
  obtain ⟨C_loc, hC_loc_nn, hloc_all⟩ := exists_cutoff_neck_local_bounds S
  let C_ext : ℝ := 2000 * tauDerivBound * C_seed
  have hC_ext_nn : 0 ≤ C_ext := by
    dsimp only [C_ext]; have := tauDerivBound_pos; positivity
  let I_tau : ℝ := ∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ))
  let I_g1 : ℝ := ∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)
  let I_g2 : ℝ := ∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (-3 : ℝ)
  let I_k0 : ℝ := ∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (-(38 / 25 : ℝ))
  let I_k1 : ℝ := ∫ x : Vec3, (1 + ‖x‖ ^ 2) ^ (-(63 / 25 : ℝ))
  have hI_tau_nn : 0 ≤ I_tau :=
    integral_nonneg fun x => le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)
  have hI_g1_nn : 0 ≤ I_g1 :=
    integral_nonneg fun x => le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)
  have hI_g2_nn : 0 ≤ I_g2 :=
    integral_nonneg fun x => le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)
  have hI_k0_nn : 0 ≤ I_k0 :=
    integral_nonneg fun x => le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)
  have hI_k1_nn : 0 ≤ I_k1 :=
    integral_nonneg fun x => le_of_lt (Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _)
  let K_k : ℝ := 9 * (C_loc + C_ext * Real.sqrt (I_k0 + 3 * I_k1))
  let K_dg : ℝ := 27 * ((2 * Real.pi) * C_loc + C_ext * Real.sqrt (I_g1 + 3 * I_g2))
  let K_bw : ℝ := 9 * (C_loc + C_ext * Real.sqrt I_tau)
  let K_bw1 : ℝ := 27 * (6 * Real.pi * C_loc + C_ext * Real.sqrt I_tau)
  have hK_k_nn : 0 ≤ K_k := by dsimp only [K_k]; positivity
  have hK_dg_nn : 0 ≤ K_dg := by dsimp only [K_dg]; have := Real.two_le_pi; positivity
  have hK_bw_nn : 0 ≤ K_bw := by dsimp only [K_bw]; positivity
  have hK_bw1_nn : 0 ≤ K_bw1 := by dsimp only [K_bw1]; have := Real.two_le_pi; positivity
  let C_tot : ℝ := afMassSeed + C_seed + C_loc + K_k + K_dg + K_bw + K_bw1
  have hC_tot_nn : 0 ≤ C_tot := by dsimp only [C_tot]; positivity
  let m : ℕ := Nat.ceil ((C_tot + 1) / ε) + 1
  let n : ℕ := 2 * m
  have hm_ge1 : 1 ≤ m := by dsimp only [m]; omega
  have hn : 1 ≤ n := by dsimp only [n]; omega
  let δ : ℝ := ((2 : ℝ) ^ m)⁻¹
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hCtot_δ_lt : C_tot * δ < ε := by
    have hceil : (C_tot + 1) / ε ≤ (Nat.ceil ((C_tot + 1) / ε) : ℝ) := Nat.le_ceil _
    have hm_gt : (Nat.ceil ((C_tot + 1) / ε) : ℝ) < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self : m < 2 ^ m)
    have hpow_gt : (C_tot + 1) / ε < (2 : ℝ) ^ m := by linarith
    have h1 : C_tot + 1 < (2 : ℝ) ^ m * ε := (div_lt_iff₀ hε).mp hpow_gt
    have h2pos : 0 < (2 : ℝ) ^ m := by positivity
    dsimp only [δ]
    rw [← div_eq_mul_inv, div_lt_iff₀ h2pos]
    linarith
  have hsqrt_lam : Real.sqrt (lambdaCore n) = δ := by
    dsimp only [n, δ]
    unfold lambdaCore
    have hpow : ((2 : ℝ) ^ (2 * m))⁻¹ = (((2 : ℝ) ^ m)⁻¹) ^ 2 := by
      have h2m : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      rw [h2m, inv_pow]
    rw [hpow, Real.sqrt_sq (by positivity)]
  let L : ℝ := lamNeck n
  have hL_pos : 0 < L := lamNeck_pos n
  have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hL_ge_sq : ((2 : ℝ) ^ m) ^ 2 ≤ L := by
    dsimp only [L, n]
    unfold lamNeck
    calc ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (2 * m) := by rw [← pow_mul]; congr 1; omega
      _ ≤ (2 : ℝ) ^ (6 * (2 * m) + 2 ^ (2 * m)) :=
          pow_le_pow_right₀ one_le_two
            (Nat.le_trans (by omega : 2 * m ≤ 6 * (2 * m)) (Nat.le_add_right _ _))
  have hL_ge_2m : (2 : ℝ) ^ m ≤ L := by nlinarith only [h2m_ge1, hL_ge_sq]
  have hL_ge1 : (1 : ℝ) ≤ L := le_trans h2m_ge1 hL_ge_2m
  have hL_inv_le_δ : L⁻¹ ≤ δ := by
    dsimp only [δ]
    exact inv_anti₀ (by positivity) hL_ge_2m
  have hL_13_le_δ : L ^ (-(13 / 25 : ℝ)) ≤ δ := by
    have h1 : (((2 : ℝ) ^ m) ^ 2) ^ (-(13 / 25 : ℝ)) = ((2 : ℝ) ^ m) ^ (-(26 / 25 : ℝ)) := by
      rw [← Real.rpow_two ((2 : ℝ) ^ m), ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ) ^ m)]
      congr 1; norm_num
    calc L ^ (-(13 / 25 : ℝ))
        ≤ (((2 : ℝ) ^ m) ^ 2) ^ (-(13 / 25 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hL_ge_sq (by norm_num)
      _ = ((2 : ℝ) ^ m) ^ (-(26 / 25 : ℝ)) := h1
      _ ≤ ((2 : ℝ) ^ m) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2m_ge1 (by norm_num)
      _ = δ := Real.rpow_neg_one _
  have hL_26_le_δ : L ^ (-(26 / 25 : ℝ)) ≤ δ := by
    calc L ^ (-(26 / 25 : ℝ))
        ≤ L ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
      _ = L⁻¹ := Real.rpow_neg_one L
      _ ≤ δ := hL_inv_le_δ
  let g : Sym2Field3 := gNeck n S.gSeed
  let k : Sym2Field3 := kNeck n S.kSeed
  let m_ADM : ℝ := afMassSeed / L
  have hm_ADM_pos : 0 < m_ADM := div_pos hm_seed_pos hL_pos
  have hm_ADM_lt : m_ADM < ε := by
    have hle : m_ADM ≤ C_tot * δ := by
      calc afMassSeed / L = afMassSeed * L⁻¹ := div_eq_mul_inv _ _
        _ ≤ afMassSeed * δ := mul_le_mul_of_nonneg_left hL_inv_le_δ (le_of_lt hm_seed_pos)
        _ ≤ C_tot * δ := mul_le_mul_of_nonneg_right
            (by dsimp only [C_tot]; linarith)
            (le_of_lt hδ_pos)
    exact lt_of_le_of_lt hle hCtot_δ_lt
  have hlam_lt : lambdaCore n < ε := by
    have hδ_le1 : δ ≤ 1 := by
      dsimp only [δ]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hlam_eq : lambdaCore n = δ ^ 2 := by
      have hsq := congrArg (· ^ 2) hsqrt_lam
      rwa [Real.sq_sqrt (le_of_lt (lambdaCore_pos n))] at hsq
    have hlam_le_δ : lambdaCore n ≤ δ := by rw [hlam_eq]; nlinarith only [hδ_pos, hδ_le1]
    have h1_le_Ctot : 1 ≤ C_tot := by dsimp only [C_tot]; linarith
    have hδ_le_Ctot : δ ≤ C_tot * δ := by nlinarith only [h1_le_Ctot, hδ_pos]
    exact lt_of_le_of_lt (hlam_le_δ.trans hδ_le_Ctot) hCtot_δ_lt
  have hg_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g x i j) :=
    contDiff_infty_gNeck_entry S n
  have hk_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k x i j) :=
    contDiff_infty_kNeck_entry S n
  have hvac : SatisfiesVacuumConstraints3 g k Set.univ :=
    satisfiesVacuumConstraints3_gNeck_kNeck n
      (fun p q => contDiff_of_infty (S.g_smooth p q) 2)
      (fun p q => contDiff_of_infty (S.k_smooth p q) 1)
      S.vac
  obtain ⟨hloc_ij, hmemG_rest, hmemK_rest, hrest_norm⟩ := hloc_all hn
  rw [hsqrt_lam] at hrest_norm
  have hrest_lt : sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g - euclidMetric3) +
      sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k < ε := by
    have hle : C_loc * δ ≤ C_tot * δ :=
      mul_le_mul_of_nonneg_right
        (by dsimp only [C_tot]; linarith)
        (le_of_lt hδ_pos)
    exact lt_of_le_of_lt (hrest_norm.trans hle) hCtot_δ_lt
  -- Componentwise local + exterior synthesis for k, ∂(g - I₃), and Bartnik L²_{-τ}(g - I₃)
  have hk_comp : ∀ i j : Fin 3,
      MemH12_3 (fun x : Vec3 => k x i j) ∧
      h12Norm3 (fun x : Vec3 => k x i j) ≤
        (C_loc + C_ext * Real.sqrt (I_k0 + 3 * I_k1)) * δ := by
    intro i j
    let kLoc : Vec3 → ℝ := fun x => cutoff3 x * k x i j
    let kExt : Vec3 → ℝ := fun x => extCut3 x * k x i j
    have hk_eq : (fun x : Vec3 => k x i j) = fun x => kLoc x + kExt x := by
      ext x; dsimp only [kLoc, kExt, extCut3]; ring
    obtain ⟨_, _, hmLoc, hnormLoc⟩ := hloc_ij i j
    rw [hsqrt_lam] at hnormLoc
    have hkExt_cd : ContDiff ℝ (⊤ : ℕ∞) kExt := contDiff_extCut3.mul (hk_smooth i j)
    have hpb := fun x => af_exterior_pointwise_bounds S hC_seed1 hseed_decay hn i j x
    have hA_nn : 0 ≤ C_ext * L ^ (-(13 / 25 : ℝ)) :=
      mul_nonneg hC_ext_nn (Real.rpow_nonneg (le_of_lt hL_pos) _)
    obtain ⟨hkExt_L2, hkExt_sq0⟩ := memLp_and_sq_integral_of_rpow_bound
      hkExt_cd.continuous hA_nn (by norm_num : 2 * (-(19 / 25 : ℝ)) < -(3 / 2 : ℝ))
      (fun x => (hpb x).2.2.2.1)
    have hdkExt_all : ∀ d : Fin 3,
        MemLp (pderiv3 d kExt) 2 volume ∧
        (∫ x : Vec3, (pderiv3 d kExt x) ^ 2) ≤
          (C_ext * L ^ (-(13 / 25 : ℝ))) ^ 2 * I_k1 := by
      intro d
      have hcd : ContDiff ℝ 1 kExt := contDiff_of_infty hkExt_cd 1
      have hcont : Continuous (pderiv3 d kExt) :=
        (contDiff_pderiv3 (n := 0) d hcd (by norm_num)).continuous
      obtain ⟨hm, hsq⟩ := memLp_and_sq_integral_of_rpow_bound hcont hA_nn
        (by norm_num : 2 * (-(63 / 50 : ℝ)) < -(3 / 2 : ℝ))
        (fun x => (hpb x).2.2.2.2 d)
      refine ⟨hm, ?_⟩
      convert hsq using 3; norm_num
    obtain ⟨hmExt, hsqExt⟩ := memH12_3_of_contDiff_memLp_pderiv3
      (contDiff_of_infty hkExt_cd 1) hkExt_L2 (fun d => (hdkExt_all d).1)
    have hkExt_sq0' : (∫ x : Vec3, (kExt x) ^ 2) ≤
        (C_ext * L ^ (-(13 / 25 : ℝ))) ^ 2 * I_k0 := by
      convert hkExt_sq0 using 3; norm_num
    have hsum_dk : (∑ d : Fin 3, ∫ x : Vec3, (pderiv3 d kExt x) ^ 2) ≤
        3 * ((C_ext * L ^ (-(13 / 25 : ℝ))) ^ 2 * I_k1) := by
      rw [Fin.sum_univ_three]
      linarith [(hdkExt_all 0).2, (hdkExt_all 1).2, (hdkExt_all 2).2]
    have hnormExt : h12Norm3 kExt ≤ C_ext * Real.sqrt (I_k0 + 3 * I_k1) * δ := by
      have hsq_tot : h12NormSq3 kExt ≤
          (C_ext * L ^ (-(13 / 25 : ℝ))) ^ 2 * (I_k0 + 3 * I_k1) := by
        linarith
      unfold h12Norm3
      calc Real.sqrt (h12NormSq3 kExt)
          ≤ Real.sqrt ((C_ext * L ^ (-(13 / 25 : ℝ))) ^ 2 * (I_k0 + 3 * I_k1)) :=
            Real.sqrt_le_sqrt hsq_tot
        _ = (C_ext * L ^ (-(13 / 25 : ℝ))) * Real.sqrt (I_k0 + 3 * I_k1) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA_nn]
        _ = C_ext * Real.sqrt (I_k0 + 3 * I_k1) * L ^ (-(13 / 25 : ℝ)) := by ring
        _ ≤ C_ext * Real.sqrt (I_k0 + 3 * I_k1) * δ :=
            mul_le_mul_of_nonneg_left hL_13_le_δ (by positivity)
    rw [hk_eq]
    exact ⟨hmLoc.add hmExt,
      (h12Norm3_add_le hmLoc hmExt).trans (by linarith)⟩
  have hdg_comp : ∀ d i j : Fin 3,
      MemH12_3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j)) ∧
      h12Norm3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j)) ≤
        ((2 * Real.pi) * C_loc + C_ext * Real.sqrt (I_g1 + 3 * I_g2)) * δ := by
    intro d i j
    let gLoc : Vec3 → ℝ := fun x => cutoff3 x * ((g - euclidMetric3) x i j)
    let gExt : Vec3 → ℝ := fun x => extCut3 x * ((g - euclidMetric3) x i j)
    have hgLoc_cd : ContDiff ℝ (⊤ : ℕ∞) gLoc :=
      contDiff_cutoff3.mul ((hg_smooth i j).sub contDiff_const)
    have hgExt_cd : ContDiff ℝ (⊤ : ℕ∞) gExt :=
      contDiff_extCut3.mul ((hg_smooth i j).sub contDiff_const)
    have hdg_eq : pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j) =
        fun x => pderiv3 d gLoc x + pderiv3 d gExt x := by
      ext x
      have hsum : (fun z : Vec3 => (g - euclidMetric3) z i j) = fun z => gLoc z + gExt z := by
        ext z; dsimp only [gLoc, gExt, extCut3]; ring
      rw [hsum]
      exact pderiv3_add
        ((contDiff_of_infty hgLoc_cd 1).differentiable one_ne_zero x)
        ((contDiff_of_infty hgExt_cd 1).differentiable one_ne_zero x) d
    obtain ⟨hmG32, hnormG32, _, _⟩ := hloc_ij i j
    rw [hsqrt_lam] at hnormG32
    have hgLoc_supp : ∀ x : Vec3, (7 / 4 : ℝ) ≤ ‖x‖ → gLoc x = 0 := by
      intro x hx
      dsimp only [gLoc]
      rw [cutoff3_eq_zero_of_ge hx, zero_mul]
    obtain ⟨hdgLoc_all, _, _⟩ := memH12_3_pderiv3_and_bartnik_of_memH32_3 hτ_hi
      (contDiff_of_infty hgLoc_cd 1) hgLoc_supp hmG32
    obtain ⟨hm_dgLoc, hnorm_dgLoc⟩ := hdgLoc_all d
    have hpb := fun x => af_exterior_pointwise_bounds S hC_seed1 hseed_decay hn i j x
    have hA_nn : 0 ≤ C_ext * L⁻¹ := mul_nonneg hC_ext_nn (by positivity)
    have hdgExt_cd1 : ContDiff ℝ 1 (pderiv3 d gExt) :=
      contDiff_pderiv3 (n := 1) d (contDiff_of_infty hgExt_cd 2) (by norm_num)
    obtain ⟨hdgExt_L2, hdgExt_sq0⟩ := memLp_and_sq_integral_of_rpow_bound
      hdgExt_cd1.continuous hA_nn (by norm_num : 2 * (-1 : ℝ) < -(3 / 2 : ℝ))
      (fun x => (hpb x).2.1 d)
    have hddgExt_all : ∀ d2 : Fin 3,
        MemLp (pderiv3 d2 (pderiv3 d gExt)) 2 volume ∧
        (∫ x : Vec3, (pderiv3 d2 (pderiv3 d gExt) x) ^ 2) ≤
          (C_ext * L⁻¹) ^ 2 * I_g2 := by
      intro d2
      have hcont : Continuous (pderiv3 d2 (pderiv3 d gExt)) :=
        (contDiff_pderiv3 (n := 0) d2 hdgExt_cd1 (by norm_num)).continuous
      obtain ⟨hm, hsq⟩ := memLp_and_sq_integral_of_rpow_bound hcont hA_nn
        (by norm_num : 2 * (-(3 / 2 : ℝ)) < -(3 / 2 : ℝ))
        (fun x => (hpb x).2.2.1 d d2)
      refine ⟨hm, ?_⟩
      convert hsq using 3; norm_num
    obtain ⟨hm_dgExt, hsq_dgExt⟩ := memH12_3_of_contDiff_memLp_pderiv3
      hdgExt_cd1 hdgExt_L2 (fun d2 => (hddgExt_all d2).1)
    have hdgExt_sq0' : (∫ x : Vec3, (pderiv3 d gExt x) ^ 2) ≤ (C_ext * L⁻¹) ^ 2 * I_g1 := by
      convert hdgExt_sq0 using 3; norm_num
    have hsum_ddg : (∑ d2 : Fin 3, ∫ x : Vec3, (pderiv3 d2 (pderiv3 d gExt) x) ^ 2) ≤
        3 * ((C_ext * L⁻¹) ^ 2 * I_g2) := by
      rw [Fin.sum_univ_three]
      linarith [(hddgExt_all 0).2, (hddgExt_all 1).2, (hddgExt_all 2).2]
    have hnorm_dgExt : h12Norm3 (pderiv3 d gExt) ≤ C_ext * Real.sqrt (I_g1 + 3 * I_g2) * δ := by
      have hsq_tot : h12NormSq3 (pderiv3 d gExt) ≤ (C_ext * L⁻¹) ^ 2 * (I_g1 + 3 * I_g2) := by
        linarith
      unfold h12Norm3
      calc Real.sqrt (h12NormSq3 (pderiv3 d gExt))
          ≤ Real.sqrt ((C_ext * L⁻¹) ^ 2 * (I_g1 + 3 * I_g2)) := Real.sqrt_le_sqrt hsq_tot
        _ = (C_ext * L⁻¹) * Real.sqrt (I_g1 + 3 * I_g2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA_nn]
        _ = C_ext * Real.sqrt (I_g1 + 3 * I_g2) * L⁻¹ := by ring
        _ ≤ C_ext * Real.sqrt (I_g1 + 3 * I_g2) * δ :=
            mul_le_mul_of_nonneg_left hL_inv_le_δ (by positivity)
    have hnorm_dgLoc' : h12Norm3 (pderiv3 d gLoc) ≤ (2 * Real.pi) * C_loc * δ := by
      have := Real.two_le_pi
      calc h12Norm3 (pderiv3 d gLoc) ≤ (2 * Real.pi) * h32Norm3 gLoc := hnorm_dgLoc
        _ ≤ (2 * Real.pi) * (C_loc * δ) :=
            mul_le_mul_of_nonneg_left hnormG32 (by linarith)
        _ = (2 * Real.pi) * C_loc * δ := by ring
    rw [hdg_eq]
    exact ⟨hm_dgLoc.add hm_dgExt,
      (h12Norm3_add_le hm_dgLoc hm_dgExt).trans (by linarith)⟩
  have hbw_comp : ∀ i j : Fin 3,
      Integrable (fun x : Vec3 =>
        (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2) ∧
      Real.sqrt (∫ x : Vec3,
        (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2) ≤
        (C_loc + C_ext * Real.sqrt I_tau) * δ := by
    intro i j
    let gLoc : Vec3 → ℝ := fun x => cutoff3 x * ((g - euclidMetric3) x i j)
    let gExt : Vec3 → ℝ := fun x => extCut3 x * ((g - euclidMetric3) x i j)
    let wB : Vec3 → ℝ := fun x => (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ))
    have hwB_pos : ∀ x : Vec3, 0 < wB x :=
      fun x => Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _
    have hg_eq : ∀ x : Vec3, (g - euclidMetric3) x i j = gLoc x + gExt x := by
      intro x; dsimp only [gLoc, gExt, extCut3]; ring
    obtain ⟨hmG32, hnormG32, _, _⟩ := hloc_ij i j
    rw [hsqrt_lam] at hnormG32
    have hgLoc_cd : ContDiff ℝ (⊤ : ℕ∞) gLoc :=
      contDiff_cutoff3.mul ((hg_smooth i j).sub contDiff_const)
    have hgExt_cd : ContDiff ℝ (⊤ : ℕ∞) gExt :=
      contDiff_extCut3.mul ((hg_smooth i j).sub contDiff_const)
    have hgLoc_supp : ∀ x : Vec3, (7 / 4 : ℝ) ≤ ‖x‖ → gLoc x = 0 := by
      intro x hx; dsimp only [gLoc]
      rw [cutoff3_eq_zero_of_ge hx, zero_mul]
    obtain ⟨_, hbw_loc_int, hbw_loc_le⟩ := memH12_3_pderiv3_and_bartnik_of_memH32_3 hτ_hi
      (contDiff_of_infty hgLoc_cd 1) hgLoc_supp hmG32
    have hpb := fun x => af_exterior_pointwise_bounds S hC_seed1 hseed_decay hn i j x
    have hA_nn : 0 ≤ C_ext * L⁻¹ := mul_nonneg hC_ext_nn (by positivity)
    have htau_int : Integrable (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ))) volume :=
      integrable_one_add_norm_sq_rpow3 (by linarith)
    have hdom_ext : Integrable
        (fun x : Vec3 => (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ))) volume :=
      htau_int.const_mul ((C_ext * L⁻¹) ^ 2)
    have hpw_ext : ∀ x : Vec3,
        wB x * (gExt x) ^ 2 ≤ (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ)) := by
      intro x
      have hsq : (gExt x) ^ 2 ≤ (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by
        rw [← sq_abs]
        calc |gExt x| ^ 2
            ≤ ((C_ext * L⁻¹) * (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hpb x).1 2
          _ = (C_ext * L⁻¹) ^ 2 * ((1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) := by
              rw [mul_pow, Real.rpow_two]
          _ = (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by
              rw [← Real.rpow_mul (le_of_lt (one_add_norm_sq_pos _))]; congr 2; norm_num
      have hrpow_comb : wB x * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) =
          (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ)) := by
        dsimp only [wB]
        rw [← Real.rpow_add (one_add_norm_sq_pos _)]; congr 1; ring
      calc wB x * (gExt x) ^ 2
          ≤ wB x * ((C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq (le_of_lt (hwB_pos x))
        _ = (C_ext * L⁻¹) ^ 2 * (wB x * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) := by ring
        _ = (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ)) := by rw [hrpow_comb]
    have hbw_ext_cont : Continuous (fun x : Vec3 => wB x * (gExt x) ^ 2) :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun x => Or.inl (ne_of_gt (one_add_norm_sq_pos x))).mul (hgExt_cd.continuous.pow 2)
    have hbw_ext_int : Integrable (fun x : Vec3 => wB x * (gExt x) ^ 2) volume := by
      refine hdom_ext.mono' hbw_ext_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (hwB_pos x)) (sq_nonneg _))]
      exact hpw_ext x
    have hbw_ext_le : Real.sqrt (∫ x : Vec3, wB x * (gExt x) ^ 2) ≤
        C_ext * Real.sqrt I_tau * δ := by
      have hsq_le : (∫ x : Vec3, wB x * (gExt x) ^ 2) ≤ (C_ext * L⁻¹) ^ 2 * I_tau := by
        calc (∫ x : Vec3, wB x * (gExt x) ^ 2)
            ≤ ∫ x : Vec3, (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ)) :=
              integral_mono hbw_ext_int hdom_ext hpw_ext
          _ = (C_ext * L⁻¹) ^ 2 * I_tau := integral_const_mul _ _
      calc Real.sqrt (∫ x : Vec3, wB x * (gExt x) ^ 2)
          ≤ Real.sqrt ((C_ext * L⁻¹) ^ 2 * I_tau) := Real.sqrt_le_sqrt hsq_le
        _ = (C_ext * L⁻¹) * Real.sqrt I_tau := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA_nn]
        _ = C_ext * Real.sqrt I_tau * L⁻¹ := by ring
        _ ≤ C_ext * Real.sqrt I_tau * δ :=
            mul_le_mul_of_nonneg_left hL_inv_le_δ (by positivity)
    have hbw_tot_cont : Continuous
        (fun x : Vec3 => wB x * ((g - euclidMetric3) x i j) ^ 2) :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun x => Or.inl (ne_of_gt (one_add_norm_sq_pos x))).mul
        (((hg_smooth i j).sub contDiff_const).continuous.pow 2)
    have hbw_tot_int : Integrable
        (fun x : Vec3 => wB x * ((g - euclidMetric3) x i j) ^ 2) volume := by
      have hdom2 : Integrable
          (fun x : Vec3 => 2 * (wB x * (gLoc x) ^ 2) + 2 * (wB x * (gExt x) ^ 2)) volume :=
        (hbw_loc_int.const_mul 2).add (hbw_ext_int.const_mul 2)
      refine hdom2.mono' hbw_tot_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (hwB_pos x)) (sq_nonneg _)), hg_eq x]
      have h2sq : (gLoc x + gExt x) ^ 2 ≤ 2 * (gLoc x) ^ 2 + 2 * (gExt x) ^ 2 := by
        nlinarith [sq_nonneg (gLoc x - gExt x)]
      calc wB x * (gLoc x + gExt x) ^ 2
          ≤ wB x * (2 * (gLoc x) ^ 2 + 2 * (gExt x) ^ 2) :=
            mul_le_mul_of_nonneg_left h2sq (le_of_lt (hwB_pos x))
        _ = 2 * (wB x * (gLoc x) ^ 2) + 2 * (wB x * (gExt x) ^ 2) := by ring
    refine ⟨hbw_tot_int, ?_⟩
    have hmink := weighted_l2_minkowski hwB_pos
      (fun x => abs_nonneg ((g - euclidMetric3) x i j))
      (Eventually.of_forall fun x => by rw [hg_eq x]; exact abs_add_le _ _)
      (by simpa only [sq_abs] using hbw_loc_int)
      (by simpa only [sq_abs] using hbw_ext_int)
      (by simpa only [sq_abs] using hbw_tot_int)
    simp only [sq_abs] at hmink
    have hloc_le' : Real.sqrt (∫ x : Vec3, wB x * (gLoc x) ^ 2) ≤ C_loc * δ :=
      hbw_loc_le.trans hnormG32
    linarith
  have hbw1_comp : ∀ d i j : Fin 3,
      Integrable (fun x : Vec3 =>
        (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
          (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2) ∧
      Real.sqrt (∫ x : Vec3,
        (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
          (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2) ≤
        (6 * Real.pi * C_loc + C_ext * Real.sqrt I_tau) * δ := by
    intro d i j
    let gLoc : Vec3 → ℝ := fun x => cutoff3 x * ((g - euclidMetric3) x i j)
    let gExt : Vec3 → ℝ := fun x => extCut3 x * ((g - euclidMetric3) x i j)
    let wB1 : Vec3 → ℝ := fun x => (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ))
    have hwB1_pos : ∀ x : Vec3, 0 < wB1 x :=
      fun x => Real.rpow_pos_of_pos (one_add_norm_sq_pos _) _
    have hgLoc_cd : ContDiff ℝ (⊤ : ℕ∞) gLoc :=
      contDiff_cutoff3.mul ((hg_smooth i j).sub contDiff_const)
    have hgExt_cd : ContDiff ℝ (⊤ : ℕ∞) gExt :=
      contDiff_extCut3.mul ((hg_smooth i j).sub contDiff_const)
    have hdg_eq : ∀ x : Vec3,
        pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x =
          pderiv3 d gLoc x + pderiv3 d gExt x := by
      intro x
      have hsum : (fun z : Vec3 => (g - euclidMetric3) z i j) = fun z => gLoc z + gExt z := by
        ext z; dsimp only [gLoc, gExt, extCut3]; ring
      rw [hsum]
      exact pderiv3_add
        ((contDiff_of_infty hgLoc_cd 1).differentiable one_ne_zero x)
        ((contDiff_of_infty hgExt_cd 1).differentiable one_ne_zero x) d
    obtain ⟨hmG32, hnormG32, _, _⟩ := hloc_ij i j
    rw [hsqrt_lam] at hnormG32
    have hgLoc_supp : ∀ x : Vec3, (7 / 4 : ℝ) ≤ ‖x‖ → gLoc x = 0 := by
      intro x hx; dsimp only [gLoc]
      rw [cutoff3_eq_zero_of_ge hx, zero_mul]
    obtain ⟨hdgLoc_all, _, _⟩ := memH12_3_pderiv3_and_bartnik_of_memH32_3 hτ_hi
      (contDiff_of_infty hgLoc_cd 1) hgLoc_supp hmG32
    obtain ⟨hm_dgLoc, hnorm_dgLoc⟩ := hdgLoc_all d
    have hdgLoc_cont : Continuous (pderiv3 d gLoc) :=
      (contDiff_pderiv3 (n := 0) d (contDiff_of_infty hgLoc_cd 1) (by norm_num)).continuous
    have hdgLoc_supp : ∀ x : Vec3, (2 : ℝ) ≤ ‖x‖ → pderiv3 d gLoc x = 0 := by
      intro x hx
      have hev : gLoc =ᶠ[nhds x] (fun _ : Vec3 => (0 : ℝ)) := by
        filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hz_ge : (7 / 4 : ℝ) ≤ ‖z‖ := by
          have htri : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := norm_le_insert' x z
          rw [norm_sub_rev] at hz
          linarith
        exact hgLoc_supp z hz_ge
      unfold pderiv3
      rw [hev.fderiv_eq]; simp
    obtain ⟨hbw1_loc_int, hbw1_loc_le⟩ :=
      bartnik_deriv_local_of_memH12_3 hτ_hi hdgLoc_cont hdgLoc_supp hm_dgLoc
    have hpb := fun x => af_exterior_pointwise_bounds S hC_seed1 hseed_decay hn i j x
    have hA_nn : 0 ≤ C_ext * L⁻¹ := mul_nonneg hC_ext_nn (by positivity)
    have htau_int : Integrable (fun x : Vec3 => (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ))) volume :=
      integrable_one_add_norm_sq_rpow3 (by linarith)
    have hdom_ext : Integrable
        (fun x : Vec3 => (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ))) volume :=
      htau_int.const_mul ((C_ext * L⁻¹) ^ 2)
    have hpw_ext : ∀ x : Vec3,
        wB1 x * (pderiv3 d gExt x) ^ 2 ≤
          (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ)) := by
      intro x
      have hsq : (pderiv3 d gExt x) ^ 2 ≤ (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
        rw [← sq_abs]
        calc |pderiv3 d gExt x| ^ 2
            ≤ ((C_ext * L⁻¹) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) ((hpb x).2.1 d) 2
          _ = (C_ext * L⁻¹) ^ 2 * ((1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) ^ (2 : ℝ) := by
              rw [mul_pow, Real.rpow_two]
          _ = (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
              rw [← Real.rpow_mul (le_of_lt (one_add_norm_sq_pos _))]; congr 2; norm_num
      have hrpow_comb : wB1 x * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) =
          (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ)) := by
        dsimp only [wB1]
        rw [← Real.rpow_add (one_add_norm_sq_pos _)]; congr 1; ring
      calc wB1 x * (pderiv3 d gExt x) ^ 2
          ≤ wB1 x * ((C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq (le_of_lt (hwB1_pos x))
        _ = (C_ext * L⁻¹) ^ 2 * (wB1 x * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) := by ring
        _ = (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ)) := by rw [hrpow_comb]
    have hdgExt_cont : Continuous (pderiv3 d gExt) :=
      (contDiff_pderiv3 (n := 0) d (contDiff_of_infty hgExt_cd 1) (by norm_num)).continuous
    have hbw1_ext_cont : Continuous (fun x : Vec3 => wB1 x * (pderiv3 d gExt x) ^ 2) :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun x => Or.inl (ne_of_gt (one_add_norm_sq_pos x))).mul (hdgExt_cont.pow 2)
    have hbw1_ext_int : Integrable (fun x : Vec3 => wB1 x * (pderiv3 d gExt x) ^ 2) volume := by
      refine hdom_ext.mono' hbw1_ext_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (hwB1_pos x)) (sq_nonneg _))]
      exact hpw_ext x
    have hbw1_ext_le : Real.sqrt (∫ x : Vec3, wB1 x * (pderiv3 d gExt x) ^ 2) ≤
        C_ext * Real.sqrt I_tau * δ := by
      have hsq_le : (∫ x : Vec3, wB1 x * (pderiv3 d gExt x) ^ 2) ≤ (C_ext * L⁻¹) ^ 2 * I_tau := by
        calc (∫ x : Vec3, wB1 x * (pderiv3 d gExt x) ^ 2)
            ≤ ∫ x : Vec3, (C_ext * L⁻¹) ^ 2 * (1 + ‖x‖ ^ 2) ^ (τ - (5 / 2 : ℝ)) :=
              integral_mono hbw1_ext_int hdom_ext hpw_ext
          _ = (C_ext * L⁻¹) ^ 2 * I_tau := integral_const_mul _ _
      calc Real.sqrt (∫ x : Vec3, wB1 x * (pderiv3 d gExt x) ^ 2)
          ≤ Real.sqrt ((C_ext * L⁻¹) ^ 2 * I_tau) := Real.sqrt_le_sqrt hsq_le
        _ = (C_ext * L⁻¹) * Real.sqrt I_tau := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA_nn]
        _ = C_ext * Real.sqrt I_tau * L⁻¹ := by ring
        _ ≤ C_ext * Real.sqrt I_tau * δ :=
            mul_le_mul_of_nonneg_left hL_inv_le_δ (by positivity)
    have hdg_tot_cont : Continuous
        (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j)) :=
      (contDiff_pderiv3 (n := 0) d
        (contDiff_of_infty ((hg_smooth i j).sub contDiff_const) 1) (by norm_num)).continuous
    have hbw1_tot_cont : Continuous
        (fun x : Vec3 => wB1 x * (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2) :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        fun x => Or.inl (ne_of_gt (one_add_norm_sq_pos x))).mul (hdg_tot_cont.pow 2)
    have hbw1_tot_int : Integrable
        (fun x : Vec3 =>
          wB1 x * (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2) volume := by
      have hdom2 : Integrable
          (fun x : Vec3 =>
            2 * (wB1 x * (pderiv3 d gLoc x) ^ 2) + 2 * (wB1 x * (pderiv3 d gExt x) ^ 2)) volume :=
        (hbw1_loc_int.const_mul 2).add (hbw1_ext_int.const_mul 2)
      refine hdom2.mono' hbw1_tot_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (hwB1_pos x)) (sq_nonneg _)), hdg_eq x]
      have h2sq : (pderiv3 d gLoc x + pderiv3 d gExt x) ^ 2 ≤
          2 * (pderiv3 d gLoc x) ^ 2 + 2 * (pderiv3 d gExt x) ^ 2 := by
        have hsq_sub := sq_nonneg (pderiv3 d gLoc x - pderiv3 d gExt x)
        nlinarith only [hsq_sub]
      calc wB1 x * (pderiv3 d gLoc x + pderiv3 d gExt x) ^ 2
          ≤ wB1 x * (2 * (pderiv3 d gLoc x) ^ 2 + 2 * (pderiv3 d gExt x) ^ 2) :=
            mul_le_mul_of_nonneg_left h2sq (le_of_lt (hwB1_pos x))
        _ = 2 * (wB1 x * (pderiv3 d gLoc x) ^ 2) + 2 * (wB1 x * (pderiv3 d gExt x) ^ 2) := by ring
    refine ⟨hbw1_tot_int, ?_⟩
    have hmink := weighted_l2_minkowski hwB1_pos
      (fun x => abs_nonneg (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x))
      (Eventually.of_forall fun x => by rw [hdg_eq x]; exact abs_add_le _ _)
      (by simpa only [sq_abs] using hbw1_loc_int)
      (by simpa only [sq_abs] using hbw1_ext_int)
      (by simpa only [sq_abs] using hbw1_tot_int)
    simp only [sq_abs] at hmink
    have hloc_le' : Real.sqrt (∫ x : Vec3, wB1 x * (pderiv3 d gLoc x) ^ 2) ≤
        6 * Real.pi * C_loc * δ := by
      have hpi := Real.two_le_pi
      calc Real.sqrt (∫ x : Vec3, wB1 x * (pderiv3 d gLoc x) ^ 2)
          ≤ 3 * h12Norm3 (pderiv3 d gLoc) := hbw1_loc_le
        _ ≤ 3 * ((2 * Real.pi) * h32Norm3 gLoc) :=
            mul_le_mul_of_nonneg_left hnorm_dgLoc (by norm_num)
        _ ≤ 3 * ((2 * Real.pi) * (C_loc * δ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hnormG32 (by linarith only [hpi])) (by norm_num)
        _ = 6 * Real.pi * C_loc * δ := by ring
    linarith only [hmink, hloc_le', hbw1_ext_le]
  -- Summed global smallness bounds (< ε)
  have hk_sum_lt : (∑ i : Fin 3, ∑ j : Fin 3, h12Norm3 (fun x : Vec3 => k x i j)) < ε := by
    have hsum_le : (∑ i : Fin 3, ∑ j : Fin 3, h12Norm3 (fun x : Vec3 => k x i j)) ≤ K_k * δ := by
      calc (∑ i : Fin 3, ∑ j : Fin 3, h12Norm3 (fun x : Vec3 => k x i j))
          ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
              (C_loc + C_ext * Real.sqrt (I_k0 + 3 * I_k1)) * δ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hk_comp i j).2
        _ = K_k * δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_ofNat]
            dsimp only [K_k]; ring
    have hK_le : K_k * δ ≤ C_tot * δ :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (le_of_lt hδ_pos)
    exact lt_of_le_of_lt (hsum_le.trans hK_le) hCtot_δ_lt
  have hdg_sum_lt : (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      h12Norm3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j))) < ε := by
    have hsum_le : (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        h12Norm3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j))) ≤ K_dg * δ := by
      calc (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
            h12Norm3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j)))
          ≤ ∑ _d : Fin 3, ∑ _i : Fin 3, ∑ _j : Fin 3,
              ((2 * Real.pi) * C_loc + C_ext * Real.sqrt (I_g1 + 3 * I_g2)) * δ :=
            Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum fun j _ => (hdg_comp d i j).2
        _ = K_dg * δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_ofNat]
            dsimp only [K_dg]; ring
    have hK_le : K_dg * δ ≤ C_tot * δ :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (le_of_lt hδ_pos)
    exact lt_of_le_of_lt (hsum_le.trans hK_le) hCtot_δ_lt
  have hbw_sum_lt : (∑ i : Fin 3, ∑ j : Fin 3,
      Real.sqrt (∫ x : Vec3,
        (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2)) < ε := by
    have hsum_le : (∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2)) ≤ K_bw * δ := by
      calc (∑ i : Fin 3, ∑ j : Fin 3,
            Real.sqrt (∫ x : Vec3,
              (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2))
          ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (C_loc + C_ext * Real.sqrt I_tau) * δ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hbw_comp i j).2
        _ = K_bw * δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_ofNat]
            dsimp only [K_bw]; ring
    have hK_le : K_bw * δ ≤ C_tot * δ :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (le_of_lt hδ_pos)
    exact lt_of_le_of_lt (hsum_le.trans hK_le) hCtot_δ_lt
  have hbw1_sum_lt : (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      Real.sqrt (∫ x : Vec3,
        (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
          (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2)) < ε := by
    have hsum_le : (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2)) ≤ K_bw1 * δ := by
      calc (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
            Real.sqrt (∫ x : Vec3,
              (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
                (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2))
          ≤ ∑ _d : Fin 3, ∑ _i : Fin 3, ∑ _j : Fin 3,
              (6 * Real.pi * C_loc + C_ext * Real.sqrt I_tau) * δ :=
            Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum fun j _ => (hbw1_comp d i j).2
        _ = K_bw1 * δ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_ofNat]
            dsimp only [K_bw1]; ring
    have hK_le : K_bw1 * δ ≤ C_tot * δ :=
      mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (le_of_lt hδ_pos)
    exact lt_of_le_of_lt (hsum_le.trans hK_le) hCtot_δ_lt
  -- Exterior Schwarzschild monopole / ADM mass convergence on {‖x‖ ≥ 1} (values and derivatives)
  have hschw_ext : ∀ (x : Vec3) (i j : Fin 3), (1 : ℝ) ≤ ‖x‖ →
      |(g - euclidMetric3) x i j - (2 * m_ADM / ‖x‖) * (x i * x j / ‖x‖ ^ 2)| ≤
        ε * ‖x‖ ^ (-(26 / 25 : ℝ)) := by
    intro x i j hx1
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
    have hsq_gt : (9 / 16 : ℝ) < ‖x‖ ^ 2 := by
      have : (1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ zero_le_one hx1 2
      linarith
    obtain ⟨hg_lin, _⟩ := gNeck_kNeck_eq_linear_outside hn
      S.gSeed S.kSeed hsq_gt
    have hg_entry : (g - euclidMetric3) x i j =
        (S.gSeed (L • x) - euclidMetric3 (L • x)) i j := by
      dsimp only [g, L]
      change gNeck n S.gSeed x i j - euclidMetric3 x i j = _
      rw [hg_lin]; rfl
    have hnorm_Lx : ‖L • x‖ = L * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hL_pos)]
    have hLx_ge1 : (1 : ℝ) ≤ ‖L • x‖ := by
      rw [hnorm_Lx]; nlinarith only [hL_ge1, hx1]
    have hschw_Lx := hseed_schw (L • x) i j hLx_ge1
    have hschw_term : (2 * afMassSeed / ‖L • x‖) * ((L • x) i * (L • x) j / ‖L • x‖ ^ 2) =
        (2 * m_ADM / ‖x‖) * (x i * x j / ‖x‖ ^ 2) := by
      rw [hnorm_Lx]
      have hLi : (L • x) i = L * x i := by simp only [PiLp.smul_apply, smul_eq_mul]
      have hLj : (L • x) j = L * x j := by simp only [PiLp.smul_apply, smul_eq_mul]
      rw [hLi, hLj]
      dsimp only [m_ADM]
      field_simp [ne_of_gt hL_pos, ne_of_gt hx_pos]
    rw [hg_entry, ← hschw_term]
    have hrpow_Lx : ‖L • x‖ ^ (-(26 / 25 : ℝ)) =
        L ^ (-(26 / 25 : ℝ)) * ‖x‖ ^ (-(26 / 25 : ℝ)) := by
      rw [hnorm_Lx, Real.mul_rpow (le_of_lt hL_pos) (le_of_lt hx_pos)]
    calc |(S.gSeed (L • x) - euclidMetric3 (L • x)) i j -
            (2 * afMassSeed / ‖L • x‖) * ((L • x) i * (L • x) j / ‖L • x‖ ^ 2)|
        ≤ C_seed * ‖L • x‖ ^ (-(26 / 25 : ℝ)) := hschw_Lx
      _ = (C_seed * L ^ (-(26 / 25 : ℝ))) * ‖x‖ ^ (-(26 / 25 : ℝ)) := by
          rw [hrpow_Lx]; ring
      _ ≤ (C_seed * δ) * ‖x‖ ^ (-(26 / 25 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL_26_le_δ (by linarith))
            (Real.rpow_nonneg (le_of_lt hx_pos) _)
      _ ≤ ε * ‖x‖ ^ (-(26 / 25 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hx_pos) _)
          have hle : C_seed * δ ≤ C_tot * δ :=
            mul_le_mul_of_nonneg_right
              (by dsimp only [C_tot]; linarith)
              (le_of_lt hδ_pos)
          exact le_of_lt (lt_of_le_of_lt hle hCtot_δ_lt)
  have hdschw_ext : ∀ (x : Vec3) (d i j : Fin 3), (1 : ℝ) ≤ ‖x‖ →
      |pderiv3 d (fun z : Vec3 =>
        (g - euclidMetric3) z i j - (2 * m_ADM / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) x| ≤
        ε * ‖x‖ ^ (-(51 / 25 : ℝ)) := by
    intro x d i j hx1
    have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
    let R_seed : Vec3 → ℝ := fun y =>
      (S.gSeed y - euclidMetric3 y) i j -
        (2 * afMassSeed / ‖y‖) * (y i * y j / ‖y‖ ^ 2)
    let R_neck : Vec3 → ℝ := fun z =>
      (g - euclidMetric3) z i j - (2 * m_ADM / ‖z‖) * (z i * z j / ‖z‖ ^ 2)
    have hev : R_neck =ᶠ[nhds x] (fun z : Vec3 => R_seed (L • z)) := by
      filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 5)] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz_ge : (4 / 5 : ℝ) ≤ ‖z‖ := by
        have htri : ‖x‖ ≤ ‖z‖ + ‖x - z‖ := norm_le_insert' x z
        rw [norm_sub_rev] at hz
        linarith
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz_ge
      have hsq_gt : (9 / 16 : ℝ) < ‖z‖ ^ 2 := by
        have : (4 / 5 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hz_ge 2
        linarith
      obtain ⟨hg_lin, _⟩ := gNeck_kNeck_eq_linear_outside hn S.gSeed S.kSeed hsq_gt
      have hg_entry : (g - euclidMetric3) z i j =
          (S.gSeed (L • z) - euclidMetric3 (L • z)) i j := by
        dsimp only [g, L]
        change gNeck n S.gSeed z i j - euclidMetric3 z i j = _
        rw [hg_lin]; rfl
      have hnorm_Lz : ‖L • z‖ = L * ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hL_pos)]
      have hschw_term :
          (2 * afMassSeed / ‖L • z‖) * ((L • z) i * (L • z) j / ‖L • z‖ ^ 2) =
            (2 * m_ADM / ‖z‖) * (z i * z j / ‖z‖ ^ 2) := by
        rw [hnorm_Lz]
        have hLi : (L • z) i = L * z i := by simp only [PiLp.smul_apply, smul_eq_mul]
        have hLj : (L • z) j = L * z j := by simp only [PiLp.smul_apply, smul_eq_mul]
        rw [hLi, hLj]
        dsimp only [m_ADM]
        field_simp [ne_of_gt hL_pos, ne_of_gt hz_pos]
      dsimp only [R_neck, R_seed]
      rw [hg_entry, hschw_term]
    have hnorm_Lx : ‖L • x‖ = L * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hL_pos)]
    have hLx_ge1 : (1 : ℝ) ≤ ‖L • x‖ := by
      rw [hnorm_Lx]; nlinarith only [hL_ge1, hx1]
    obtain ⟨hdiff_Lx, hbound_Lx⟩ := hseed_dschw (L • x) i j hLx_ge1
    have hpderiv_eq : pderiv3 d R_neck x = L * pderiv3 d R_seed (L • x) := by
      have h1 : pderiv3 d R_neck x = pderiv3 d (fun z : Vec3 => R_seed (L • z)) x := by
        unfold pderiv3
        rw [hev.fderiv_eq]
      rw [h1]
      exact pderiv3_comp_smul_at d L hdiff_Lx
    change |pderiv3 d R_neck x| ≤ ε * ‖x‖ ^ (-(51 / 25 : ℝ))
    rw [hpderiv_eq, abs_mul, abs_of_pos hL_pos]
    have hrpow_Lx : ‖L • x‖ ^ (-(51 / 25 : ℝ)) =
        L ^ (-(51 / 25 : ℝ)) * ‖x‖ ^ (-(51 / 25 : ℝ)) := by
      rw [hnorm_Lx, Real.mul_rpow (le_of_lt hL_pos) (le_of_lt hx_pos)]
    have hL_prod : L * L ^ (-(51 / 25 : ℝ)) = L ^ (-(26 / 25 : ℝ)) := by
      calc L * L ^ (-(51 / 25 : ℝ))
          = L ^ (1 : ℝ) * L ^ (-(51 / 25 : ℝ)) := by rw [Real.rpow_one]
        _ = L ^ ((1 : ℝ) + -(51 / 25 : ℝ)) := (Real.rpow_add hL_pos _ _).symm
        _ = L ^ (-(26 / 25 : ℝ)) := by congr 1; norm_num
    calc L * |pderiv3 d R_seed (L • x)|
        ≤ L * (C_seed * ‖L • x‖ ^ (-(51 / 25 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hbound_Lx d) (le_of_lt hL_pos)
      _ = (C_seed * (L * L ^ (-(51 / 25 : ℝ)))) * ‖x‖ ^ (-(51 / 25 : ℝ)) := by
          rw [hrpow_Lx]; ring
      _ = (C_seed * L ^ (-(26 / 25 : ℝ))) * ‖x‖ ^ (-(51 / 25 : ℝ)) := by rw [hL_prod]
      _ ≤ (C_seed * δ) * ‖x‖ ^ (-(51 / 25 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL_26_le_δ (by linarith))
            (Real.rpow_nonneg (le_of_lt hx_pos) _)
      _ ≤ ε * ‖x‖ ^ (-(51 / 25 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hx_pos) _)
          have hle : C_seed * δ ≤ C_tot * δ :=
            mul_le_mul_of_nonneg_right
              (by dsimp only [C_tot]; linarith)
              (le_of_lt hδ_pos)
          exact le_of_lt (lt_of_le_of_lt hle hCtot_δ_lt)
  obtain ⟨C_decay, hC_decay_pos, hglob_decay⟩ :=
    exists_global_poly_decay S hC_seed1 hseed_decay hn
  exact ⟨n, m_ADM, C_decay, hn, hlam_lt, hm_ADM_pos, hm_ADM_lt, hC_decay_pos,
    hg_smooth, hk_smooth, hvac,
    fun i j => (hk_comp i j).1, hk_sum_lt,
    fun d i j => (hdg_comp d i j).1, hdg_sum_lt,
    fun i j => (hbw_comp i j).1, hbw_sum_lt,
    fun d i j => (hbw1_comp d i j).1, hbw1_sum_lt,
    hmemG_rest, hmemK_rest, hrest_lt,
    hschw_ext, hdschw_ext, hglob_decay⟩

/-- **Global asymptotically flat seed-to-counterexample compression engine on `ℝ³`**:
specialization of `exists_af_compressed_global_norms` to any `S : SeedLift4` with unit-scale
flat-Kasner core `(I₃, kasnerMat3)` on `{‖y‖ ≤ 21/10}`, yielding a trapped round `2`-sphere inside
`B(0, 1)` at `t = 0`. -/
theorem exists_af_compressed_vacuum_trapped_surface (S : SeedLift4)
    (hS : ∃ (afMassSeed C_seed : ℝ),
      0 < afMassSeed ∧ 1 ≤ C_seed ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |(S.gSeed x - euclidMetric3 x) i j -
              (2 * afMassSeed / ‖x‖) * (x i * x j / ‖x‖ ^ 2)| ≤
            C_seed * ‖x‖ ^ (-(26 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          DifferentiableAt ℝ
            (fun z : Vec3 =>
              (S.gSeed z - euclidMetric3 z) i j -
                (2 * afMassSeed / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) x ∧
          ∀ d : Fin 3,
            |pderiv3 d
              (fun z : Vec3 =>
                (S.gSeed z - euclidMetric3 z) i j -
                  (2 * afMassSeed / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) x| ≤
              C_seed * ‖x‖ ^ (-(51 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 + ‖x‖) * |(S.gSeed x - euclidMetric3 x) i j| ≤ C_seed ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ 2 *
            |pderiv3 d (fun y => (S.gSeed y - euclidMetric3 y) i j) x| ≤ C_seed) ∧
        (∀ d1 d2 : Fin 3,
          (1 + ‖x‖) ^ 3 *
            |pderiv3 d2 (pderiv3 d1
              (fun y => (S.gSeed y - euclidMetric3 y) i j)) x| ≤ C_seed) ∧
        (1 + ‖x‖) ^ (38 / 25 : ℝ) * |S.kSeed x i j| ≤ C_seed ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d (fun y => S.kSeed y i j) x| ≤ C_seed)))
    {ε τ : ℝ} (hε : 0 < ε) (hτ_lo : (1 / 2 : ℝ) < τ) (hτ_hi : τ < 1) :
    ∃ (g k : Sym2Field3) (r m_ADM C_decay : ℝ) (hr : 0 < r),
      r < 1 ∧ 0 < m_ADM ∧ m_ADM < ε ∧ 0 < C_decay ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k x i j)) ∧
      SatisfiesVacuumConstraints3 g k Set.univ ∧
      IsTrappedSurface3 g k (roundSphere3 r hr) (Metric.ball (0 : Vec3) 1) ∧
      (∀ i j : Fin 3, MemH12_3 (fun x : Vec3 => k x i j)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, h12Norm3 (fun x : Vec3 => k x i j)) < ε ∧
      (∀ d i j : Fin 3,
        MemH12_3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j))) ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        h12Norm3 (pderiv3 d (fun x : Vec3 => (g - euclidMetric3) x i j))) < ε ∧
      (∀ i j : Fin 3,
        Integrable (fun x : Vec3 =>
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2)) ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (3 / 2 : ℝ)) * ((g - euclidMetric3) x i j) ^ 2)) < ε ∧
      (∀ d i j : Fin 3,
        Integrable (fun x : Vec3 =>
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2)) ∧
      (∑ d : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        Real.sqrt (∫ x : Vec3,
          (1 + ‖x‖ ^ 2) ^ (τ - (1 / 2 : ℝ)) *
            (pderiv3 d (fun y : Vec3 => (g - euclidMetric3) y i j) x) ^ 2)) < ε ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k < ε ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |(g - euclidMetric3) x i j - (2 * m_ADM / ‖x‖) * (x i * x j / ‖x‖ ^ 2)| ≤
            ε * ‖x‖ ^ (-(26 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (d i j : Fin 3),
        (1 : ℝ) ≤ ‖x‖ →
          |pderiv3 d (fun z : Vec3 =>
            (g - euclidMetric3) z i j - (2 * m_ADM / ‖z‖) * (z i * z j / ‖z‖ ^ 2)) x| ≤
            ε * ‖x‖ ^ (-(51 / 25 : ℝ))) ∧
      (∀ (x : Vec3) (i j : Fin 3),
        (1 + ‖x‖) * |(g - euclidMetric3) x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ 2 *
            |pderiv3 d (fun y => (g - euclidMetric3) y i j) x| ≤ C_decay) ∧
        (∀ d1 d2 : Fin 3,
          (1 + ‖x‖) ^ 3 *
            |pderiv3 d2 (pderiv3 d1 (fun y => (g - euclidMetric3) y i j)) x| ≤ C_decay) ∧
        (1 + ‖x‖) ^ (38 / 25 : ℝ) * |k x i j| ≤ C_decay ∧
        (∀ d : Fin 3,
          (1 + ‖x‖) ^ (63 / 25 : ℝ) *
            |pderiv3 d (fun y => k y i j) x| ≤ C_decay)) := by
  obtain ⟨n, m_ADM, C_decay, hn, _, hm_pos, hm_lt, hC_pos,
    hg_sm, hk_sm, hvac, hk_m, hk_lt, hdg_m, hdg_lt,
    hbw_m, hbw_lt, hbw1_m, hbw1_lt,
    hmG_r, hmK_r, hrest_lt, hschw, hdschw, hglob⟩ :=
    exists_af_compressed_global_norms S.toSeedDecay4 hS hε hτ_lo hτ_hi
  obtain ⟨hr_lt_one, htrap⟩ := isTrappedSurface3_gNeck_kNeck hn S.core_g S.core_k
  exact ⟨gNeck n S.gSeed, kNeck n S.kSeed, trappedRadiusNeck n, m_ADM, C_decay,
    trappedRadiusNeck_pos n, hr_lt_one, hm_pos, hm_lt, hC_pos,
    hg_sm, hk_sm, hvac, htrap,
    hk_m, hk_lt, hdg_m, hdg_lt, hbw_m, hbw_lt, hbw1_m, hbw1_lt,
    hmG_r, hmK_r, hrest_lt, hschw, hdschw, hglob⟩

end TruthMines.VacuumTrappedSurfaces
