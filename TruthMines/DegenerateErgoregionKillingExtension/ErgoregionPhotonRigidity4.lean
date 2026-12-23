module

public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionPhotonBoundary4

/-!
# `2D`-Cone Quadratic Support and Line-Cone Pinch Non-Support

Formalizes the local boundary support dichotomy of Subsection 4.3 (Radu Lemmas 4.7 and 4.8,
`arXiv:2609.23872v3`, pages 42–44) for any maximal rotational extension triple
`(H, Z, Φ) ∈ ℱ` (`IsMaximalFamilyExt4 S P ε₀ H Z Φ`, `0 < ε₀`):

1. **Strict `T`-Null-Convex Supporting Hypersurfaces and `2D`-Cone Quadratic Support**
   (`HasStrictTNullConvexSupportAt4`, `isStrictlyTNullConvexAt4_comp_spatialProj4`,
   `neg_grad_mem_extNormalCone3_of_support4`,
   `exists_strict_T_null_convex_support_of_two_indep_normals4`, and
   `cone_pointed_or_isLineCone_of_no_support4`, Radu Lemma 4.8).
2. **`2D` Optical Super-Geodesic Barrier Contradiction and Line-Cone Pinch Non-Support**
   (`optical_geod_convex_supergeod_barrier_contradiction2` and
   `no_strict_T_null_convex_support_of_isLineCone4`, Radu Lemma 4.7).
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-! ### 1. Smooth strictly `T`-null-convex supporting hypersurfaces and `2D`-cone support (Lemma 4.8) -/

/-- `H` admits a smooth strictly `T`-null-convex supporting hypersurface at
`p ∈ frontier H ∩ S.openErgoregion3` (Radu `arXiv:2609.23872v3`, Subsection 4.3, pages 41–44):
there exist an open neighborhood `V_f ⊆ S.openErgoregion3` of `p` and a `C^∞` function
`f₃ : Vec3 → ℝ` on `V_f` such that `f₃ p = 0`, `0 ≤ f₃ q` for all `q ∈ V_f ∩ H`, `df₃(p) ≠ 0`,
and `covHessian3 (quotientMetric3 S) f₃ p u u < 0` on every nonzero `h(p)`-null vector
`u ∈ ker(df₃(p))`. -/
def HasStrictTNullConvexSupportAt4
    (S : RotatingDegenerateVacuumExterior4) (H : Set Vec3) (p : Vec3) : Prop :=
  ∃ (V_f : Set Vec3) (f₃ : Vec3 → ℝ),
    IsOpen V_f ∧ p ∈ V_f ∧ V_f ⊆ S.openErgoregion3 ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f₃ V_f ∧
    f₃ p = 0 ∧
    (∀ q ∈ V_f ∩ H, 0 ≤ f₃ q) ∧
    (∃ i : Fin 3, pderiv3 i f₃ p ≠ 0) ∧
    (∀ u : Vec3, u ≠ 0 → dirDeriv3 f₃ p u = 0 →
      quadForm3 (quotientMetric3 S p) u = 0 →
      covHessian3 (quotientMetric3 S) f₃ p u u < 0)

/-- Equivalence bridge from `3D` strict `quotientMetric3 S`-null convexity of `f₃` at
`q = spatialProj4 x ∈ S.openErgoregion3` to `4D` `IsStrictlyTNullConvexAt4` of any constant shift
`y ↦ f₃ (spatialProj4 y) - c₀` at `x`. -/
lemma isStrictlyTNullConvexAt4_comp_spatialProj4
    (S : RotatingDegenerateVacuumExterior4)
    {f₃ : Vec3 → ℝ} {x : Vec4} (c₀ : ℝ)
    (hq : spatialProj4 x ∈ S.openErgoregion3)
    (hf₃ : ContDiffAt ℝ 2 f₃ (spatialProj4 x))
    (hgrad : ∃ i : Fin 3, pderiv3 i f₃ (spatialProj4 x) ≠ 0)
    (hhess : ∀ u : Vec3, u ≠ 0 → dirDeriv3 f₃ (spatialProj4 x) u = 0 →
      quadForm3 (quotientMetric3 S (spatialProj4 x)) u = 0 →
      covHessian3 (quotientMetric3 S) f₃ (spatialProj4 x) u u < 0) :
    IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun y => f₃ (spatialProj4 y) - c₀) x := by
  let q : Vec3 := spatialProj4 x
  let f₃_c : Vec3 → ℝ := fun z => f₃ z - c₀
  have hf₃_c_cd : ContDiffAt ℝ 2 f₃_c q := hf₃.sub contDiffAt_const
  have hf₃_cd1 : ContDiffAt ℝ 1 f₃ q := hf₃.of_le one_le_two
  have hf₃_d_nhds : ∀ᶠ z : Vec3 in 𝓝 q, DifferentiableAt ℝ f₃ z := by
    filter_upwards [hf₃_cd1.eventually (by simp)] with z hz
    exact hz.differentiableAt one_ne_zero
  have hp_eq_nhds : ∀ j : Fin 3, pderiv3 j f₃_c =ᶠ[𝓝 q] pderiv3 j f₃ := by
    intro j
    filter_upwards [hf₃_d_nhds] with z hz
    unfold pderiv3
    have hd : HasFDerivAt f₃_c (fderiv ℝ f₃ z - (0 : Vec3 →L[ℝ] ℝ)) z :=
      hz.hasFDerivAt.sub (hasFDerivAt_const c₀ z)
    rw [sub_zero] at hd
    rw [hd.fderiv]
  have hp_eq : ∀ j : Fin 3, pderiv3 j f₃_c q = pderiv3 j f₃ q :=
    fun j => (hp_eq_nhds j).self_of_nhds
  have hpp_eq : ∀ i j : Fin 3, pderiv3 i (pderiv3 j f₃_c) q = pderiv3 i (pderiv3 j f₃) q :=
    fun i j => pderiv3_eq_of_eventuallyEq (hp_eq_nhds j) i
  have hf₃_c_d : DifferentiableAt ℝ f₃_c q :=
    (hf₃_c_cd.of_le one_le_two).differentiableAt one_ne_zero
  have hp4_c : ∀ ν : Fin 4,
      pderiv4 ν (fun y => f₃_c (spatialProj4 y)) x = Fin.cases 0 (fun j => pderiv3 j f₃_c q) ν :=
    pderiv4_comp_spatialProj4 hf₃_c_d
  change IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun y => f₃_c (spatialProj4 y)) x
  refine ⟨?_, ?_, ?_⟩
  · unfold dirDeriv4 stationaryVec4
    simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      one_mul, zero_mul, add_zero]
    exact hp4_c 0
  · obtain ⟨i, hi⟩ := hgrad
    refine ⟨i.succ, ?_⟩
    rw [hp4_c i.succ]
    change pderiv3 i f₃_c q ≠ 0
    rwa [hp_eq i]
  · intro X hX_ne htan hnull horth
    let u : Vec3 := spatialProj4 X
    have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq.1
    have hgx : S.g x = S.g (spacetimePoint4 0 q) := by
      have h1 := S.metric_spacetimePoint4_eq hqΩ (x 0)
      rwa [spacetimePoint4_eta x] at h1
    have hg00_pos : 0 < S.g (spacetimePoint4 0 q) 0 0 := by
      have hp := hq.2
      rwa [S.killingNorm_stationary_eq_g00] at hp
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hX_succ : ∀ i : Fin 3, X i.succ = 0 := fun i => congr_fun hu0 i
      have horth0 : S.g x 0 0 * X 0 = 0 := by
        have h0 := horth
        have hX1 : X 1 = 0 := hX_succ 0
        have hX2 : X 2 = 0 := hX_succ 1
        have hX3 : X 3 = 0 := hX_succ 2
        unfold bilinForm4 stationaryVec4 at h0
        simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          hX1, hX2, hX3] at h0
        linarith only [h0]
      rw [hgx] at horth0
      have hX0 : X 0 = 0 := (mul_eq_zero.mp horth0).resolve_left (ne_of_gt hg00_pos)
      apply hX_ne
      ext μ; refine Fin.cases hX0 hX_succ μ
    have htan3 : dirDeriv3 f₃ q u = 0 := by
      have h0 := htan
      unfold dirDeriv4 at h0
      simp_rw [hp4_c] at h0
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.cases_zero, mul_zero, zero_add,
        show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
        show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
        show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
        Fin.cases_succ, hp_eq] at h0
      unfold dirDeriv3
      dsimp [u, spatialProj4]
      simp only [Fin.sum_univ_three]
      exact h0
    have hnull3 : quadForm3 (quotientMetric3 S q) u = 0 := by
      unfold quadForm3
      rw [quotientMetric3_pullback_eq S hqΩ X X]
      have hn0 : bilinForm4 (S.g (spacetimePoint4 0 q)) X X = 0 := by
        rw [← hgx]; exact hnull
      have ho0 : bilinForm4 (S.g (spacetimePoint4 0 q))
          (stationaryVec4 (spacetimePoint4 0 q)) X = 0 := by
        change bilinForm4 (S.g (spacetimePoint4 0 q)) (stationaryVec4 x) X = 0
        rw [← hgx]; exact horth
      rw [hn0, ho0]; ring
    rw [covHessian4_stationary_eq_covHessian3_quotientMetric3 S hq hf₃_c_cd htan hnull horth]
    have hhess_eq :
        covHessian3 (quotientMetric3 S) f₃_c q u u =
          covHessian3 (quotientMetric3 S) f₃ q u u := by
      unfold covHessian3
      simp_rw [hpp_eq, hp_eq]
    rw [hhess_eq]
    exact hhess u hu_ne htan3 hnull3

/-- If `f₃` is `C^∞` on an open neighborhood `V_f` of `p` with `f₃ p = 0` and `0 ≤ f₃ q` on
`V_f ∩ H`, then `-∇f₃(p) ∈ extNormalCone3 H p`. -/
lemma neg_grad_mem_extNormalCone3_of_support4
    {V_f H : Set Vec3} {f₃ : Vec3 → ℝ} {p : Vec3}
    (hVf_open : IsOpen V_f) (hp_Vf : p ∈ V_f)
    (hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ V_f)
    (hf₃_p : f₃ p = 0)
    (hf₃_H : ∀ q ∈ V_f ∩ H, 0 ≤ f₃ q) :
    (fun i : Fin 3 => -pderiv3 i f₃ p) ∈ extNormalCone3 H p := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hVf_open p hp_Vf
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  let K₁ : Set Vec3 := euclidClosedBall3 p r₁
  have hK₁_cpt : IsCompact K₁ := isCompact_euclidClosedBall3 p r₁
  have hp_K₁ : p ∈ K₁ := (mem_euclidClosedBall3_iff_norm hr₁_pos.le).mpr (by
    rw [sub_self, (euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hr₁_pos.le)
  have hK₁_sub_Vf : K₁ ⊆ V_f := by
    intro y hy
    have hyn : euclidNorm3 (y - p) ≤ r₁ := (mem_euclidClosedBall3_iff_norm hr₁_pos.le).mp hy
    apply hr₀_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖y - p‖ ≤ euclidNorm3 (y - p) := norm_pi_le_euclidNorm3 (y - p)
    dsimp [r₁] at hyn
    linarith only [h1, hyn, hr₀_pos]
  have hpf_cd : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 j f₃) V_f :=
    fun j => contDiffOn_pderiv3_top j hVf_open hf₃_cd
  have hppf_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 i (pderiv3 j f₃)) V_f :=
    fun i j => contDiffOn_pderiv3_top i hVf_open (hpf_cd j)
  let g₂ : Vec3 → ℝ := fun y => ∑ i : Fin 3, ∑ j : Fin 3, |pderiv3 i (pderiv3 j f₃) y|
  have hg₂_cont : ContinuousOn g₂ K₁ :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
        continuous_abs.comp_continuousOn ((hppf_cd i j).continuousOn.mono hK₁_sub_Vf)
  obtain ⟨y_max, _, hy_max⟩ := hK₁_cpt.exists_isMaxOn ⟨p, hp_K₁⟩ hg₂_cont
  let M₂ : ℝ := g₂ y_max
  have hM₂_nn : 0 ≤ M₂ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨r₁, M₂, hr₁_pos, hM₂_nn, fun q ⟨hqH, hqB⟩ => ?_⟩
  let v : Vec3 := q - p
  have hv_lt : euclidNorm3 v < r₁ := (mem_euclidBall3_iff_norm hr₁_pos).mp hqB
  have hseg_K₁ : ∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ K₁ := by
    intro t ht
    rw [mem_euclidClosedBall3_iff_norm hr₁_pos.le]
    have hsub : (p + t • v) - p = t • v := by abel
    rw [hsub]
    have hsq : euclidSqFin 3 (t • v) ≤ r₁ ^ 2 := by
      rw [euclidSq3_smul]
      have ht2 : t ^ 2 ≤ 1 := by
        rw [sq]; simpa using mul_le_mul ht.2 ht.2 ht.1 zero_le_one
      have hv2 : euclidSqFin 3 v ≤ r₁ ^ 2 := le_of_lt hqB.2
      calc t ^ 2 * euclidSqFin 3 v ≤ 1 * r₁ ^ 2 :=
            mul_le_mul ht2 hv2 (euclidSqFin_nonneg 3 v) zero_le_one
        _ = r₁ ^ 2 := one_mul _
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hr₁_pos.le] at hrt
  let φ : ℝ → ℝ := fun t => f₃ (p + t • v)
  let dφ : ℝ → ℝ := fun t => dirDeriv3 f₃ (p + t • v) v
  let ddφ : ℝ → ℝ := fun t =>
    ∑ i : Fin 3, ∑ j : Fin 3, pderiv3 i (pderiv3 j f₃) (p + t • v) * v i * v j
  have hcurve_hd : ∀ t : ℝ, ∀ k : Fin 3, HasDerivAt (fun r => (p + r • v) k) (v k) t := by
    intro t k
    have hfn : (fun r : ℝ => (p + r • v) k) = fun r : ℝ => p k + r * v k := rfl
    rw [hfn]
    simpa using ((hasDerivAt_id' t).mul_const (v k)).const_add (p k)
  have hφ_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (dφ t) t := by
    intro t ht
    have hfd : DifferentiableAt ℝ f₃ (p + t • v) :=
      ((hf₃_cd.contDiffAt (hVf_open.mem_nhds (hK₁_sub_Vf (hseg_K₁ t ht)))).of_le
        (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec3 hfd (hcurve_hd t)
  have hdφ_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt dφ (ddφ t) t := by
    intro t ht
    dsimp [dφ, dirDeriv3]
    have hsum : HasDerivAt (fun r => ∑ j : Fin 3, v j * pderiv3 j f₃ (p + r • v))
        (∑ j : Fin 3, v j * dirDeriv3 (pderiv3 j f₃) (p + t • v) v) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hp_d : DifferentiableAt ℝ (pderiv3 j f₃) (p + t • v) :=
        (((hpf_cd j).contDiffAt (hVf_open.mem_nhds (hK₁_sub_Vf (hseg_K₁ t ht)))).of_le
          (by simp)).differentiableAt one_ne_zero
      exact (hasDerivAt_comp_vec3 hp_d (hcurve_hd t)).const_mul (v j)
    refine hsum.congr_deriv ?_
    dsimp [ddφ, dirDeriv3]
    simp only [Fin.sum_univ_three]; ring
  have hddφ_le : ∀ t ∈ Icc (0 : ℝ) 1, |ddφ t| ≤ M₂ * euclidSqFin 3 v := by
    intro t ht
    have hvi : ∀ k : Fin 3, |v k| ≤ euclidNorm3 v := fun k => by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm v k).trans (norm_pi_le_euclidNorm3 v)
    have hprod_le : ∀ i j : Fin 3, |v i * v j| ≤ euclidSqFin 3 v := fun i j => by
      rw [abs_mul, ← sq_euclidNorm3', sq]
      exact mul_le_mul (hvi i) (hvi j) (abs_nonneg _) (euclidNorm3_nonneg v)
    have hmax_t : g₂ (p + t • v) ≤ M₂ := hy_max (hseg_K₁ t ht)
    dsimp [ddφ]
    calc |∑ i : Fin 3, ∑ j : Fin 3, pderiv3 i (pderiv3 j f₃) (p + t • v) * v i * v j|
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, |pderiv3 i (pderiv3 j f₃) (p + t • v) * v i * v j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
            |pderiv3 i (pderiv3 j f₃) (p + t • v)| * |v i * v j| := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [mul_assoc, abs_mul]
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            |pderiv3 i (pderiv3 j f₃) (p + t • v)| * euclidSqFin 3 v :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hprod_le i j) (abs_nonneg _)
      _ = g₂ (p + t • v) * euclidSqFin 3 v := by
          dsimp [g₂]; simp only [Finset.sum_mul]
      _ ≤ M₂ * euclidSqFin 3 v :=
          mul_le_mul_of_nonneg_right hmax_t (euclidSqFin_nonneg 3 v)
  have hdφ_upper : ∀ t ∈ Icc (0 : ℝ) 1, dφ t ≤ dφ 0 + M₂ * euclidSqFin 3 v := by
    intro t ht
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := dφ) (f' := ddφ) (C := M₂ * euclidSqFin 3 v)
      (fun r hr => (hdφ_hd r ⟨hr.1, le_trans hr.2 ht.2⟩).hasDerivWithinAt)
      (fun r hr => by rw [Real.norm_eq_abs]; exact hddφ_le r ⟨hr.1, le_trans hr.2 ht.2⟩)
      (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt
    have h1 : dφ t - dφ 0 ≤ (M₂ * euclidSqFin 3 v) * t := (abs_le.mp hmvt).2
    have h2 : (M₂ * euclidSqFin 3 v) * t ≤ (M₂ * euclidSqFin 3 v) * 1 :=
      mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hM₂_nn (euclidSqFin_nonneg 3 v))
    linarith only [h1, h2]
  have hdφ_cont : ContinuousOn dφ (uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun t ht => (hdφ_hd t ht).continuousAt.continuousWithinAt
  have hftc : ∫ t in (0 : ℝ)..1, dφ t = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht => (hφ_hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hφ_hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      hdφ_cont.intervalIntegrable
  have hint_le : ∫ t in (0 : ℝ)..1, dφ t ≤ ∫ _ in (0 : ℝ)..1, (dφ 0 + M₂ * euclidSqFin 3 v) :=
    intervalIntegral.integral_mono_on zero_le_one hdφ_cont.intervalIntegrable
      intervalIntegrable_const hdφ_upper
  rw [hftc, intervalIntegral.integral_const, sub_zero, one_smul] at hint_le
  have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [zero_smul, add_zero, hf₃_p]
  have hφ1_nn : 0 ≤ φ 1 := by
    have hq_eq : p + (1 : ℝ) • v = q := by dsimp [v]; rw [one_smul]; abel
    dsimp [φ]; rw [hq_eq]
    exact hf₃_H q ⟨hK₁_sub_Vf (by rw [← hq_eq]; exact hseg_K₁ 1 ⟨zero_le_one, le_rfl⟩), hqH⟩
  have hdφ0_eq : dφ 0 = -euclidDot3 (fun i : Fin 3 => -pderiv3 i f₃ p) (q - p) := by
    dsimp [dφ, v]; rw [zero_smul, add_zero]
    unfold dirDeriv3 euclidDot3
    simp only [Fin.sum_univ_three]; ring
  linarith only [hint_le, hφ0, hφ1_nn, hdφ0_eq]

/-- **Radu Lemma 4.8** (`arXiv:2609.23872v3`, pages 43–44):
if `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`), `p ∈ frontier H ∩ S.openErgoregion3`, and `extNormalCone3 H p`
contains two distinct non-antipodal unit vectors `α, β` (`euclidSqFin 3 α = 1`,
`euclidSqFin 3 β = 1`, `α + β ≠ 0`, `α - β ≠ 0`), then `H` admits a smooth quadratic strictly
`T`-null-convex supporting hypersurface at `p` (`HasStrictTNullConvexSupportAt4 S H p`). -/
theorem exists_strict_T_null_convex_support_of_two_indep_normals4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    {α β : Vec3}
    (hα_cone : α ∈ extNormalCone3 H p) (hβ_cone : β ∈ extNormalCone3 H p)
    (hα_sq : euclidSqFin 3 α = 1) (hβ_sq : euclidSqFin 3 β = 1)
    (hsum_ne : α + β ≠ 0) (hdiff_ne : α - β ≠ 0) :
    HasStrictTNullConvexSupportAt4 S H p := by
  let h : Sym2Field3 := quotientMetric3 S
  let σ : Vec3 := α + β
  let δ : Vec3 := α - β
  have hσδ_orth : euclidDot3 σ δ = 0 := by
    dsimp [σ, δ]; unfold euclidSqFin at hα_sq hβ_sq; unfold euclidDot3
    simp only [Pi.add_apply, Pi.sub_apply, Fin.sum_univ_three] at hα_sq hβ_sq ⊢
    linarith only [hα_sq, hβ_sq]
  have hσ_sq_pos : 0 < euclidSqFin 3 σ := by
    by_contra hle; push Not at hle
    have h0 : euclidSqFin 3 σ = 0 := le_antisymm hle (euclidSqFin_nonneg 3 σ)
    have hn0 : euclidNorm3 σ = 0 := by unfold euclidNorm3 euclidNormSq3; change Real.sqrt (euclidSqFin 3 σ) = 0; rw [h0, Real.sqrt_zero]
    exact hsum_ne ((euclidNorm3_eq_zero_iff σ).mp hn0)
  have hδ_sq_pos : 0 < euclidSqFin 3 δ := by
    by_contra hle; push Not at hle
    have h0 : euclidSqFin 3 δ = 0 := le_antisymm hle (euclidSqFin_nonneg 3 δ)
    have hn0 : euclidNorm3 δ = 0 := by unfold euclidNorm3 euclidNormSq3; change Real.sqrt (euclidSqFin 3 δ) = 0; rw [h0, Real.sqrt_zero]
    exact hdiff_ne ((euclidNorm3_eq_zero_iff δ).mp hn0)
  -- `extNormalCone3 H p` cannot be a line because `α, β` are unit vectors with `β ≠ ±α`
  have hnot_line : ¬ IsLineCone3 (extNormalCone3 H p) := by
    rintro ⟨e, he_ne, hC_eq⟩
    have hα_line : ∃ t₁ : ℝ, α = t₁ • e := by rw [hC_eq] at hα_cone; exact hα_cone
    have hβ_line : ∃ t₂ : ℝ, β = t₂ • e := by rw [hC_eq] at hβ_cone; exact hβ_cone
    obtain ⟨t₁, rfl⟩ := hα_line
    obtain ⟨t₂, rfl⟩ := hβ_line
    have he_sq_pos : 0 < euclidSqFin 3 e := by
      by_contra hle; push Not at hle
      have h0 : euclidSqFin 3 e = 0 := le_antisymm hle (euclidSqFin_nonneg 3 e)
      have hn0 : euclidNorm3 e = 0 := by unfold euclidNorm3 euclidNormSq3; change Real.sqrt (euclidSqFin 3 e) = 0; rw [h0, Real.sqrt_zero]
      exact he_ne ((euclidNorm3_eq_zero_iff e).mp hn0)
    have ht_eq : t₁ ^ 2 = t₂ ^ 2 := by
      have h1 : t₁ ^ 2 * euclidSqFin 3 e = 1 := by rwa [← euclidSq3_smul]
      have h2 : t₂ ^ 2 * euclidSqFin 3 e = 1 := by rwa [← euclidSq3_smul]
      exact mul_right_cancel₀ (ne_of_gt he_sq_pos) (h1.trans h2.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht_eq with rfl | rfl
    · exact hdiff_ne (sub_self _)
    · apply hsum_ne; ext i; simp [Pi.add_apply, Pi.smul_apply]
  -- Extract the boundary `h(p)`-timelike vector `Z_p ⊥ extNormalCone3 H p` from Lemma 4.4
  obtain ⟨O_jet, _, c_jet, J_lim, _, hp_Ojet, _, _, _, hc_pos, _, _, _, _, hjet_p⟩ :=
    maximal_ext_boundary_jet_limit hε₀ hfam isCompact_singleton
      (Set.singleton_subset_iff.mpr hp)
  obtain ⟨_, _, hZp_quad, hZp_orth, _⟩ :=
    hjet_p p ⟨hp.1, hp_Ojet (Set.mem_singleton p)⟩ hnot_line
  let Z_p : Vec3 := spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 p) (J_lim p))
  have hZp_timelike : quadForm3 (h p) Z_p < 0 :=
    lt_of_le_of_lt hZp_quad (neg_neg_of_pos (sq_pos_of_pos hc_pos))
  have hZp_sq_pos : 0 < euclidSqFin 3 Z_p := by
    by_contra hle; push Not at hle
    have h0 : euclidSqFin 3 Z_p = 0 := le_antisymm hle (euclidSqFin_nonneg 3 Z_p)
    have hn0 : euclidNorm3 Z_p = 0 := by unfold euclidNorm3 euclidNormSq3; change Real.sqrt (euclidSqFin 3 Z_p) = 0; rw [h0, Real.sqrt_zero]
    have hZ0 : Z_p = 0 := (euclidNorm3_eq_zero_iff Z_p).mp hn0
    have hq0 : quadForm3 (h p) Z_p = 0 := by rw [hZ0]; unfold quadForm3 bilinForm3; simp
    linarith only [hZp_timelike, hq0]
  have hσZ_orth : euclidDot3 σ Z_p = 0 := by
    have h1 := hZp_orth α hα_cone
    have h2 := hZp_orth β hβ_cone
    dsimp [σ]; unfold euclidDot3 at h1 h2 ⊢
    simp only [Pi.add_apply, Fin.sum_univ_three] at h1 h2 ⊢
    linarith only [h1, h2]
  have hδZ_orth : euclidDot3 δ Z_p = 0 := by
    have h1 := hZp_orth α hα_cone
    have h2 := hZp_orth β hβ_cone
    dsimp [δ]; unfold euclidDot3 at h1 h2 ⊢
    simp only [Pi.sub_apply, Fin.sum_univ_three] at h1 h2 ⊢
    linarith only [h1, h2]
  -- Pairwise Euclidean-orthogonal basis `(σ, δ, Z_p)` forces `δ · u ≠ 0` on nonzero `h(p)`-null `u ⊥ σ`
  have hδu_ne_of_null : ∀ u : Vec3, u ≠ 0 → euclidDot3 σ u = 0 → quadForm3 (h p) u = 0 →
      euclidDot3 δ u ≠ 0 := by
    intro u hu_ne hσu hnull_u hδu
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
      match j with
      | 0 => σ i
      | 1 => δ i
      | 2 => Z_p i
    have hB_ker : ∀ c : Vec3, B.mulVec c = 0 → c = 0 := by
      intro c hc
      have hvec : c 0 • σ + c 1 • δ + c 2 • Z_p = 0 := by
        ext i; have hi := congr_fun hc i
        simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hi
      have hpair : ∀ w : Vec3, euclidDot3 w (c 0 • σ + c 1 • δ + c 2 • Z_p) = 0 := by
        intro w; rw [hvec]; unfold euclidDot3; simp
      have hlin : ∀ w : Vec3,
          euclidDot3 w (c 0 • σ + c 1 • δ + c 2 • Z_p) =
            c 0 * euclidDot3 w σ + c 1 * euclidDot3 w δ + c 2 * euclidDot3 w Z_p := by
        intro w; unfold euclidDot3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      have hsym_dot : ∀ x y : Vec3, euclidDot3 x y = euclidDot3 y x := by
        intro x y; unfold euclidDot3; simp only [Fin.sum_univ_three]; ring
      have hself_dot : ∀ x : Vec3, euclidDot3 x x = euclidSqFin 3 x := by
        intro x; unfold euclidDot3 euclidSqFin; simp only [Fin.sum_univ_three]; ring
      have hc0 : c 0 = 0 := by
        have h0 := hpair σ
        rw [hlin σ, hself_dot σ, hσδ_orth, hσZ_orth, mul_zero, mul_zero, add_zero, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hσ_sq_pos)
      have hc1 : c 1 = 0 := by
        have h1 := hpair δ
        rw [hlin δ, hsym_dot δ σ, hσδ_orth, hself_dot δ, hδZ_orth,
          mul_zero, zero_add, mul_zero, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt hδ_sq_pos)
      have hc2 : c 2 = 0 := by
        have h2 := hpair Z_p
        rw [hlin Z_p, hsym_dot Z_p σ, hσZ_orth, hsym_dot Z_p δ, hδZ_orth, hself_dot Z_p,
          mul_zero, mul_zero, zero_add, zero_add] at h2
        exact (mul_eq_zero.mp h2).resolve_right (ne_of_gt hZp_sq_pos)
      ext j; fin_cases j <;> assumption
    have hB_det : IsUnit B.det :=
      (Matrix.isUnit_iff_isUnit_det B).mp
        ((Matrix.mulVec_injective_iff_isUnit (A := B)).mp fun c₁ c₂ h12 => by
          have hsub : B.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
          exact sub_eq_zero.mp (hB_ker _ hsub))
    let c : Vec3 := B⁻¹.mulVec u
    have hu_eq : B.mulVec c = u := by
      dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_det, Matrix.one_mulVec]
    have hu_comb : u = c 0 • σ + c 1 • δ + c 2 • Z_p := by
      ext i; have hi := (congr_fun hu_eq i).symm
      simpa [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hi
    have hdot_σ : euclidDot3 σ u = c 0 * euclidSqFin 3 σ := by
      rw [hu_comb]; unfold euclidDot3 at hσδ_orth hσZ_orth ⊢; unfold euclidSqFin
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hσδ_orth hσZ_orth ⊢
      linear_combination c 1 * hσδ_orth + c 2 * hσZ_orth
    have hdot_δ : euclidDot3 δ u = c 1 * euclidSqFin 3 δ := by
      rw [hu_comb]; unfold euclidDot3 at hσδ_orth hδZ_orth ⊢; unfold euclidSqFin
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hσδ_orth hδZ_orth ⊢
      linear_combination c 0 * hσδ_orth + c 2 * hδZ_orth
    rw [hσu] at hdot_σ
    rw [hδu] at hdot_δ
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hdot_σ.symm).resolve_right (ne_of_gt hσ_sq_pos)
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hdot_δ.symm).resolve_right (ne_of_gt hδ_sq_pos)
    rw [hc0, hc1, zero_smul, zero_smul, add_zero, zero_add] at hu_comb
    have hqu : quadForm3 (h p) u = (c 2) ^ 2 * quadForm3 (h p) Z_p := by
      rw [hu_comb]; unfold quadForm3 bilinForm3
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hnull_u] at hqu
    have hc2_0 : c 2 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hqu.symm).resolve_right (ne_of_lt hZp_timelike))
    rw [hc2_0, zero_smul] at hu_comb
    exact hu_ne hu_comb
  -- Uniform lower bound `m_δ > 0` for `(δ · u)²` on compact `S_tan`
  let S_tan : Set Vec3 :=
    {u : Vec3 | euclidSqFin 3 (u - 0) = 1 ∧ euclidDot3 σ u = 0 ∧ quadForm3 (h p) u = 0}
  have hStan_closed : IsClosed S_tan := by
    have hc1 : Continuous (fun u : Vec3 => euclidSqFin 3 (u - 0)) :=
      (contDiff_euclidSqFin_sub 3 0).continuous
    have hc2 : Continuous (fun u : Vec3 => euclidDot3 σ u) := by
      unfold euclidDot3
      exact continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)
    have hc3 : Continuous (fun u : Vec3 => quadForm3 (h p) u) := by
      unfold quadForm3 bilinForm3
      exact continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ =>
          ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
    exact (isClosed_eq hc1 continuous_const).inter
      ((isClosed_eq hc2 continuous_const).inter (isClosed_eq hc3 continuous_const))
  have hStan_cpt : IsCompact S_tan :=
    (isCompact_euclidClosedBall3 0 1).of_isClosed_subset hStan_closed fun u hu => by
      rw [mem_euclidClosedBall3_iff_norm zero_le_one]
      unfold euclidNorm3 euclidNormSq3
      change Real.sqrt (euclidSqFin 3 (u - 0)) ≤ 1
      rw [hu.1, Real.sqrt_one]
  obtain ⟨m_δ, hm_δ_pos, hm_δ_le⟩ :
      ∃ m_δ : ℝ, 0 < m_δ ∧ ∀ u ∈ S_tan, m_δ ≤ (euclidDot3 δ u) ^ 2 := by
    by_cases hne : S_tan.Nonempty
    · have hcont : ContinuousOn (fun u : Vec3 => (euclidDot3 δ u) ^ 2) S_tan := by
        refine ((continuous_pow 2).comp ?_).continuousOn
        unfold euclidDot3
        exact continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)
      obtain ⟨u_min, hu_min_S, hu_min_le⟩ := hStan_cpt.exists_isMinOn hne hcont
      have hu_sq1 : euclidSqFin 3 u_min = 1 := by simpa only [sub_zero] using hu_min_S.1
      have hu_ne : u_min ≠ 0 := by
        intro h0; rw [h0] at hu_sq1; unfold euclidSqFin at hu_sq1; simp at hu_sq1
      have hpos : 0 < (euclidDot3 δ u_min) ^ 2 :=
        sq_pos_of_ne_zero (hδu_ne_of_null u_min hu_ne hu_min_S.2.1 hu_min_S.2.2)
      exact ⟨(euclidDot3 δ u_min) ^ 2, hpos, fun u hu => hu_min_le hu⟩
    · exact ⟨1, zero_lt_one, fun u hu => False.elim (hne ⟨u, hu⟩)⟩
  -- Cone bounds for `α` and `β`, quadratic weights `A, M`, and radius `r_f`
  obtain ⟨r₁, C₁, hr₁_pos, hC₁_nn, hbd₁⟩ := hα_cone
  obtain ⟨r₂, C₂, hr₂_pos, hC₂_nn, hbd₂⟩ := hβ_cone
  let C_Γ : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, |christoffel3 h p k i j| * |σ k|
  have hC_Γ_nn : 0 ≤ C_Γ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
  let A : ℝ := 2 * (C₁ + C₂) + 1
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let M : ℝ := (2 * A + C_Γ + 1) / (2 * m_δ)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let r_f : ℝ := min (min r₁ r₂) (1 / (2 * M * (euclidNorm3 δ + 1)))
  have hr_f_pos : 0 < r_f :=
    lt_min (lt_min hr₁_pos hr₂_pos)
      (div_pos zero_lt_one (mul_pos (by positivity) (by linarith only [euclidNorm3_nonneg δ])))
  let V_f : Set Vec3 := S.openErgoregion3 ∩ euclidBall3 p r_f
  have hVf_open : IsOpen V_f := S.isOpen_openErgoregion3.inter (isOpen_euclidBall3 p r_f)
  have hp_Vf : p ∈ V_f := ⟨hp.2, mem_euclidBall3_self p hr_f_pos⟩
  let f₃ : Vec3 → ℝ := fun q =>
    -euclidDot3 σ (q - p) + A * euclidSqFin 3 (q - p) - M * (euclidDot3 δ (q - p)) ^ 2
  have hf₃_cd_glob : ContDiff ℝ (⊤ : ℕ∞) f₃ := by
    have hdot_cd : ∀ w : Vec3, ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => euclidDot3 w (q - p)) := by
      intro w; unfold euclidDot3
      exact ContDiff.sum fun k _ =>
        contDiff_const.mul ((coordCLM3 k).contDiff.sub contDiff_const)
    exact ((hdot_cd σ).neg.add (contDiff_const.mul (contDiff_euclidSqFin_sub 3 p))).sub
      (contDiff_const.mul ((hdot_cd δ).pow 2))
  have hf₃_p : f₃ p = 0 := by
    dsimp [f₃]; rw [sub_self]
    unfold euclidDot3 euclidSqFin; simp
  -- Nonnegativity `0 ≤ f₃ q` on `V_f ∩ H`
  have hf₃_H : ∀ q ∈ V_f ∩ H, 0 ≤ f₃ q := by
    rintro q ⟨⟨_, hqB⟩, hqH⟩
    have hqn_lt : euclidNorm3 (q - p) < r_f := (mem_euclidBall3_iff_norm hr_f_pos).mp hqB
    have hr_le1 : r_f ≤ r₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_le2 : r_f ≤ r₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hqB1 : q ∈ euclidBall3 p r₁ :=
      (mem_euclidBall3_iff_norm hr₁_pos).mpr (lt_of_lt_of_le hqn_lt hr_le1)
    have hqB2 : q ∈ euclidBall3 p r₂ :=
      (mem_euclidBall3_iff_norm hr₂_pos).mpr (lt_of_lt_of_le hqn_lt hr_le2)
    have hα_le : euclidDot3 α (q - p) ≤ (C₁ + C₂) * euclidSqFin 3 (q - p) :=
      (hbd₁ q ⟨hqH, hqB1⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂_nn) (euclidSqFin_nonneg 3 _))
    have hβ_le : euclidDot3 β (q - p) ≤ (C₁ + C₂) * euclidSqFin 3 (q - p) :=
      (hbd₂ q ⟨hqH, hqB2⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁_nn) (euclidSqFin_nonneg 3 _))
    have hσ_eq : euclidDot3 σ (q - p) = euclidDot3 α (q - p) + euclidDot3 β (q - p) := by
      dsimp [σ]; unfold euclidDot3; simp only [Pi.add_apply, Fin.sum_univ_three]; ring
    have hδ_eq : euclidDot3 δ (q - p) = euclidDot3 α (q - p) - euclidDot3 β (q - p) := by
      dsimp [δ]; unfold euclidDot3; simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
    have hsum_abs_le :
        euclidDot3 σ (q - p) + |euclidDot3 δ (q - p)| ≤
          2 * (C₁ + C₂) * euclidSqFin 3 (q - p) := by
      rw [hσ_eq, hδ_eq]
      rcases le_total (euclidDot3 β (q - p)) (euclidDot3 α (q - p)) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith only [hα_le]
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith only [hβ_le]
    -- Cauchy-Schwarz in `ℝ³`: `|δ · (q - p)| ≤ |δ| * |q - p|`
    have hcs_δ : |euclidDot3 δ (q - p)| ≤ (euclidNorm3 δ + 1) * euclidNorm3 (q - p) := by
      have hsq_cs : (euclidDot3 δ (q - p)) ^ 2 ≤ euclidSqFin 3 δ * euclidSqFin 3 (q - p) := by
        unfold euclidDot3 euclidSqFin
        simp only [Fin.sum_univ_three]
        have hnn : 0 ≤ (δ 0 * (q - p) 1 - δ 1 * (q - p) 0) ^ 2 +
            (δ 0 * (q - p) 2 - δ 2 * (q - p) 0) ^ 2 +
            (δ 1 * (q - p) 2 - δ 2 * (q - p) 1) ^ 2 := by positivity
        have hid : euclidSqFin 3 δ * euclidSqFin 3 (q - p) - (euclidDot3 δ (q - p)) ^ 2 =
            (δ 0 * (q - p) 1 - δ 1 * (q - p) 0) ^ 2 +
            (δ 0 * (q - p) 2 - δ 2 * (q - p) 0) ^ 2 +
            (δ 1 * (q - p) 2 - δ 2 * (q - p) 1) ^ 2 := by
          unfold euclidDot3 euclidSqFin; simp only [Fin.sum_univ_three]; ring
        unfold euclidDot3 euclidSqFin at hid
        simp only [Fin.sum_univ_three] at hid
        linarith only [hnn, hid]
      have hrt := Real.sqrt_le_sqrt hsq_cs
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (euclidSqFin_nonneg 3 δ)] at hrt
      have h1 : Real.sqrt (euclidSqFin 3 δ) * Real.sqrt (euclidSqFin 3 (q - p)) =
          euclidNorm3 δ * euclidNorm3 (q - p) := rfl
      rw [h1] at hrt
      exact hrt.trans (mul_le_mul_of_nonneg_right (by linarith only) (euclidNorm3_nonneg _))
    have hr_le3 : r_f ≤ 1 / (2 * M * (euclidNorm3 δ + 1)) := min_le_right _ _
    have hM_prod_le : M * |euclidDot3 δ (q - p)| ≤ 1 / 2 := by
      have h1 : M * |euclidDot3 δ (q - p)| ≤
          M * ((euclidNorm3 δ + 1) * (1 / (2 * M * (euclidNorm3 δ + 1)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
        exact hcs_δ.trans (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le hqn_lt hr_le3))
          (by linarith only [euclidNorm3_nonneg δ]))
      have hden_ne : euclidNorm3 δ + 1 ≠ 0 := by linarith only [euclidNorm3_nonneg δ]
      have h2 : M * ((euclidNorm3 δ + 1) * (1 / (2 * M * (euclidNorm3 δ + 1)))) = 1 / 2 := by
        field_simp [ne_of_gt hM_pos, hden_ne]
      linarith only [h1, h2]
    have hM_sq_le : M * (euclidDot3 δ (q - p)) ^ 2 ≤ |euclidDot3 δ (q - p)| := by
      rw [← sq_abs (euclidDot3 δ (q - p)), sq, ← mul_assoc]
      calc (M * |euclidDot3 δ (q - p)|) * |euclidDot3 δ (q - p)|
          ≤ (1 / 2) * |euclidDot3 δ (q - p)| :=
            mul_le_mul_of_nonneg_right hM_prod_le (abs_nonneg _)
        _ ≤ 1 * |euclidDot3 δ (q - p)| :=
            mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
        _ = |euclidDot3 δ (q - p)| := one_mul _
    have hsq_nn : 0 ≤ euclidSqFin 3 (q - p) := euclidSqFin_nonneg 3 (q - p)
    dsimp [f₃, A]
    linarith only [hsum_abs_le, hM_sq_le, hsq_nn]
  -- Exact first and second partial derivatives of `f₃`
  have hpf₃_all : ∀ (j : Fin 3) (q : Vec3),
      pderiv3 j f₃ q = -σ j + 2 * A * (q j - p j) - 2 * M * euclidDot3 δ (q - p) * δ j := by
    intro j q
    have hd_coord : ∀ k : Fin 3, HasFDerivAt (fun y : Vec3 => y k - p k) (coordCLM3 k) q :=
      fun k => ((coordCLM3 k).hasFDerivAt.fun_sub (hasFDerivAt_const (p k) q)).congr_fderiv
        (sub_zero _)
    have hd_dot : ∀ w : Vec3,
        HasFDerivAt (fun y : Vec3 => euclidDot3 w (y - p))
          (∑ k : Fin 3, (w k) • coordCLM3 k) q := fun w => by
      unfold euclidDot3
      exact HasFDerivAt.fun_sum fun k _ => (hd_coord k).const_mul (w k)
    have hd_sq : HasFDerivAt (fun y : Vec3 => euclidSqFin 3 (y - p))
        (∑ k : Fin 3, (2 * (q k - p k)) • coordCLM3 k) q := by
      unfold euclidSqFin
      refine HasFDerivAt.fun_sum fun k _ => ?_
      exact ((hd_coord k).pow 2).congr_fderiv (by ext v; simp)
    have hd_δ2 : HasFDerivAt (fun y : Vec3 => (euclidDot3 δ (y - p)) ^ 2)
        ((2 * euclidDot3 δ (q - p)) • (∑ k : Fin 3, (δ k) • coordCLM3 k)) q :=
      ((hd_dot δ).pow 2).congr_fderiv (by ext v; simp)
    have hd_all : HasFDerivAt f₃
        (-(∑ k : Fin 3, (σ k) • coordCLM3 k) +
          A • (∑ k : Fin 3, (2 * (q k - p k)) • coordCLM3 k) -
          M • ((2 * euclidDot3 δ (q - p)) • (∑ k : Fin 3, (δ k) • coordCLM3 k))) q :=
      (((hd_dot σ).fun_neg).fun_add (hd_sq.const_mul A)).fun_sub (hd_δ2.const_mul M)
    change fderiv ℝ f₃ q (basisVec3 j) = _
    rw [hd_all.fderiv]
    fin_cases j <;> (simp [coordCLM3, basisVec3, Fin.sum_univ_three]; try ring)
  have hpf₃_p : ∀ j : Fin 3, pderiv3 j f₃ p = -σ j := by
    intro j; rw [hpf₃_all j p, sub_self, sub_self]
    have h0 : euclidDot3 δ 0 = 0 := by unfold euclidDot3; simp
    rw [h0]; ring
  have hppf₃_p : ∀ i j : Fin 3,
      pderiv3 i (pderiv3 j f₃) p = 2 * A * (if i = j then 1 else 0) - 2 * M * δ i * δ j := by
    intro i j
    have hfn : pderiv3 j f₃ =
        fun q => -σ j + 2 * A * (q j - p j) - 2 * M * euclidDot3 δ (q - p) * δ j :=
      funext (hpf₃_all j)
    rw [hfn]
    have hd_coord : ∀ k : Fin 3, HasFDerivAt (fun y : Vec3 => y k - p k) (coordCLM3 k) p :=
      fun k => ((coordCLM3 k).hasFDerivAt.fun_sub (hasFDerivAt_const (p k) p)).congr_fderiv
        (sub_zero _)
    have hd_dot : HasFDerivAt (fun y : Vec3 => euclidDot3 δ (y - p))
        (∑ k : Fin 3, (δ k) • coordCLM3 k) p := by
      unfold euclidDot3
      exact HasFDerivAt.fun_sum fun k _ => (hd_coord k).const_mul (δ k)
    have hd1 : HasFDerivAt (fun q : Vec3 => -σ j + 2 * A * (q j - p j))
        ((2 * A) • coordCLM3 j) p := by
      simpa using ((hd_coord j).const_mul (2 * A)).const_add (-σ j)
    have hd2 : HasFDerivAt (fun q : Vec3 => 2 * M * euclidDot3 δ (q - p) * δ j)
        ((2 * M * δ j) • (∑ k : Fin 3, (δ k) • coordCLM3 k)) p := by
      have hrew : (fun q : Vec3 => 2 * M * euclidDot3 δ (q - p) * δ j) =
          fun q : Vec3 => (2 * M * δ j) * euclidDot3 δ (q - p) := by ext q; ring
      rw [hrew]
      exact hd_dot.const_mul (2 * M * δ j)
    unfold pderiv3
    rw [(hd1.fun_sub hd2).fderiv]
    fin_cases i <;> fin_cases j <;> (simp [coordCLM3, basisVec3, Fin.sum_univ_three]; try ring)
  have hgrad_ne : ∃ i : Fin 3, pderiv3 i f₃ p ≠ 0 := by
    by_contra hall; push Not at hall
    apply hsum_ne
    ext i
    have hi := hall i
    rw [hpf₃_p i, neg_eq_zero] at hi
    exact hi
  -- Strict negativity of `covHessian3 h f₃ p u u` on nonzero `h(p)`-null tangent vectors `u`
  refine ⟨V_f, f₃, hVf_open, hp_Vf, inter_subset_left, hf₃_cd_glob.contDiffOn, hf₃_p,
    hf₃_H, hgrad_ne, ?_⟩
  intro u hu_ne htan_u hnull_u
  have hnorm_pos : 0 < euclidNorm3 u :=
    lt_of_le_of_ne (euclidNorm3_nonneg u) fun h0 =>
      hu_ne ((euclidNorm3_eq_zero_iff u).mp h0.symm)
  let u_hat : Vec3 := (euclidNorm3 u)⁻¹ • u
  have hu_hat_sq : euclidSqFin 3 u_hat = 1 := by
    dsimp [u_hat]; rw [euclidSq3_smul, ← sq_euclidNorm3']
    field_simp [ne_of_gt hnorm_pos]
  have hσu : euclidDot3 σ u = 0 := by
    have h0 := htan_u
    unfold dirDeriv3 at h0
    simp_rw [hpf₃_p] at h0
    unfold euclidDot3
    simp only [Fin.sum_univ_three] at h0 ⊢
    linarith only [h0]
  have hu_hat_S : u_hat ∈ S_tan := by
    refine ⟨by simpa only [sub_zero] using hu_hat_sq, ?_, ?_⟩
    · dsimp [u_hat]; unfold euclidDot3 at hσu ⊢
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hσu ⊢
      linear_combination (euclidNorm3 u)⁻¹ * hσu
    · dsimp [u_hat, h]; unfold quadForm3 bilinForm3 at hnull_u ⊢
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hnull_u ⊢
      linear_combination ((euclidNorm3 u)⁻¹) ^ 2 * hnull_u
  have hm_le_uhat : m_δ ≤ (euclidDot3 δ u_hat) ^ 2 := hm_δ_le u_hat hu_hat_S
  have hhess_uhat : covHessian3 h f₃ p u_hat u_hat < 0 := by
    have hexp : covHessian3 h f₃ p u_hat u_hat =
        2 * A * euclidSqFin 3 u_hat - 2 * M * (euclidDot3 δ u_hat) ^ 2 +
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          christoffel3 h p k i j * σ k * u_hat i * u_hat j := by
      unfold covHessian3 euclidSqFin euclidDot3
      simp_rw [hppf₃_p, hpf₃_p]
      simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte]; ring
    have hui_le : ∀ k : Fin 3, |u_hat k| ≤ 1 := fun k => by
      have h1 : |u_hat k| ≤ euclidNorm3 u_hat := by
        simpa [Real.norm_eq_abs] using
          (norm_le_pi_norm u_hat k).trans (norm_pi_le_euclidNorm3 u_hat)
      have h2 : euclidNorm3 u_hat = 1 := by
        unfold euclidNorm3 euclidNormSq3
        change Real.sqrt (euclidSqFin 3 u_hat) = 1
        rw [hu_hat_sq, Real.sqrt_one]
      rwa [h2] at h1
    have hΓ_bd :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          christoffel3 h p k i j * σ k * u_hat i * u_hat j) ≤ C_Γ := by
      refine (le_abs_self _).trans ?_
      refine ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _))).trans ?_
      dsimp [C_Γ]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_mul, abs_mul]
      have hp_ij : |u_hat i| * |u_hat j| ≤ 1 := by
        simpa using mul_le_mul (hui_le i) (hui_le j) (abs_nonneg _) zero_le_one
      calc |christoffel3 h p k i j| * |σ k| * |u_hat i| * |u_hat j|
          = (|christoffel3 h p k i j| * |σ k|) * (|u_hat i| * |u_hat j|) := by ring
        _ ≤ (|christoffel3 h p k i j| * |σ k|) * 1 :=
            mul_le_mul_of_nonneg_left hp_ij (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |christoffel3 h p k i j| * |σ k| := mul_one _
    have h2M_ge : 2 * A + C_Γ + 1 ≤ 2 * M * (euclidDot3 δ u_hat) ^ 2 := by
      have h1 : 2 * M * m_δ ≤ 2 * M * (euclidDot3 δ u_hat) ^ 2 :=
        mul_le_mul_of_nonneg_left hm_le_uhat (by positivity)
      have h2 : 2 * M * m_δ = 2 * A + C_Γ + 1 := by
        dsimp [M]; field_simp [ne_of_gt hm_δ_pos]
      linarith only [h1, h2]
    rw [hexp, hu_hat_sq, mul_one]
    linarith only [hΓ_bd, h2M_ge]
  have hu_scale : u = (euclidNorm3 u) • u_hat := by
    dsimp [u_hat]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_smul]
  have hhess_homog :
      covHessian3 h f₃ p u u = (euclidNorm3 u) ^ 2 * covHessian3 h f₃ p u_hat u_hat := by
    conv_lhs => rw [hu_scale]
    unfold covHessian3
    simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  rw [hhess_homog]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hnorm_pos) hhess_uhat

/-- Direct contrapositive dichotomy of Lemma 4.8: at any boundary point
`p ∈ frontier H ∩ S.openErgoregion3` without strict `T`-null-convex support, `extNormalCone3 H p`
is either pointed (in fact a single ray) or a `1`-dimensional line (`IsLineCone3`). -/
lemma cone_pointed_or_isLineCone_of_no_support4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    (hno_supp : ¬ HasStrictTNullConvexSupportAt4 S H p) :
    (∀ α ∈ extNormalCone3 H p, -α ∈ extNormalCone3 H p → α = 0) ∨
    IsLineCone3 (extNormalCone3 H p) := by
  by_cases hpt : ∀ α ∈ extNormalCone3 H p, -α ∈ extNormalCone3 H p → α = 0
  · exact Or.inl hpt
  · right
    push Not at hpt
    obtain ⟨α₀, hα₀, hnα₀, hα₀_ne⟩ := hpt
    by_contra hnot_line
    have hn_pos : 0 < euclidNorm3 α₀ :=
      lt_of_le_of_ne (euclidNorm3_nonneg α₀) fun h0 =>
        hα₀_ne ((euclidNorm3_eq_zero_iff α₀).mp h0.symm)
    let ν₁ : Vec3 := (euclidNorm3 α₀)⁻¹ • α₀
    have hν₁_C : ν₁ ∈ extNormalCone3 H p :=
      extNormalCone3_smul hα₀ (inv_nonneg.mpr hn_pos.le)
    have hnν₁_C : -ν₁ ∈ extNormalCone3 H p := by
      have h1 := extNormalCone3_smul hnα₀ (inv_nonneg.mpr hn_pos.le)
      rwa [smul_neg] at h1
    have hν₁_sq : euclidSqFin 3 ν₁ = 1 := by
      dsimp [ν₁]; rw [euclidSq3_smul, ← sq_euclidNorm3']
      field_simp [ne_of_gt hn_pos]
    obtain ⟨ν₃, hν₃_C, hν₃_sq, hsum_ne, hneg_sum_ne⟩ :=
      exists_third_unit_normal_of_not_isLineCone3
        (fun {γ} hγ {t} ht => extNormalCone3_smul hγ ht)
        hν₁_C hnν₁_C hν₁_sq hnot_line
    have hdiff_ne : ν₁ - ν₃ ≠ 0 := by
      intro h0
      apply hneg_sum_ne
      rw [sub_eq_zero.mp h0, neg_add_cancel]
    exact hno_supp
      (exists_strict_T_null_convex_support_of_two_indep_normals4 hε₀ hfam hp
        hν₁_C hν₃_C hν₁_sq hν₃_sq hsum_ne hdiff_ne)

/-! ### 1B. `2D` optical super-geodesic barrier contradiction and Radu Lemma 4.7 -/

/-- Pure `2D` optical barrier contradiction for Lemma 4.7: if `{s ≥ v_S(y)}` (`v_S 0 = 0`) is
short `q_opt`-geodesically convex around `0 ∈ U₂`, then no smooth upper barrier `w ≥ v_S` with
`w 0 = 0` can satisfy the strict differential inequality
`w''(0) < optGraphGeodRHS q_opt 0 0 (w'(0))`. -/
lemma optical_geod_convex_supergeod_barrier_contradiction2
    {U₂ : Set Vec2} (hU₂ : IsOpen U₂) (h0_U₂ : (0 : Vec2) ∈ U₂)
    {q_opt : Sym2Field2}
    (hq_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b) U₂)
    (hq_symm : ∀ p ∈ U₂, (q_opt p).IsSymm)
    (hq_det : ∀ p ∈ U₂, IsUnit (q_opt p).det)
    {r_conv : ℝ} (hr_conv_pos : 0 < r_conv)
    (hr_conv_sub : euclidClosedBall2 0 r_conv ⊆ U₂)
    {v_S : ℝ → ℝ} (hv_S_0 : v_S 0 = 0)
    (hconv_geod : ∀ (c vc ac : ℝ → Vec2),
      ContDiffOn ℝ (⊤ : ℕ∞) c (Ioo (-1 / 4 : ℝ) (5 / 4)) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ euclidBall2 0 r_conv) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
        HasDerivAt (fun r => c r a) (vc u a) u) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ a : Fin 2,
        HasDerivAt (fun r => vc r a) (ac u a) u) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), ∀ d : Fin 2,
        ac u d + ∑ a : Fin 2, ∑ b : Fin 2,
          christoffel2 q_opt (c u) d a b * vc u a * vc u b = 0) →
      (∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), euclidNorm2 (vc u) ≤ 4 * r_conv) →
      v_S (c 0 0) ≤ c 0 1 →
      v_S (c 1 0) ≤ c 1 1 →
      ∀ u ∈ Icc (0 : ℝ) 1, v_S (c u 0) ≤ c u 1)
    {w : ℝ → ℝ} {δ_w : ℝ} (hδ_w_pos : 0 < δ_w)
    (hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioo (-δ_w) δ_w))
    (hw0 : w 0 = 0)
    (hv_le_w : ∀ y ∈ Ioo (-δ_w) δ_w, v_S y ≤ w y)
    (hw_super : deriv (deriv w) 0 < optGraphGeodRHS q_opt 0 0 (deriv w 0)) :
    False := by
  let m₀ : ℝ := deriv w 0
  let gap : ℝ := optGraphGeodRHS q_opt 0 0 m₀ - deriv (deriv w) 0
  have hgap_pos : 0 < gap := sub_pos.mpr hw_super
  have h0_Ioo_w : (0 : ℝ) ∈ Ioo (-δ_w) δ_w := ⟨neg_lt_zero.mpr hδ_w_pos, hδ_w_pos⟩
  have hdw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv w) (Ioo (-δ_w) δ_w) :=
    hw_cd.deriv_of_isOpen isOpen_Ioo (by simp)
  have hddw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv w)) (Ioo (-δ_w) δ_w) :=
    hdw_cd.deriv_of_isOpen isOpen_Ioo (by simp)
  -- Rescaled acceleration functional `Φ_acc (p, V)` around `(0, ![1, m₀])`
  let Φ_acc : Vec2 × Vec2 → ℝ := fun x =>
    (-∑ a : Fin 2, ∑ b : Fin 2, christoffel2 q_opt x.1 1 a b * x.2 a * x.2 b) +
    deriv w (x.1 0) *
      (∑ a : Fin 2, ∑ b : Fin 2, christoffel2 q_opt x.1 0 a b * x.2 a * x.2 b) -
    deriv (deriv w) (x.1 0) * (x.2 0) ^ 2
  have hΓ01_sym0 : ∀ d : Fin 2,
      christoffel2 q_opt 0 d 1 0 = christoffel2 q_opt 0 d 0 1 := by
    intro d
    have hp2_qsym : ∀ c : Fin 2,
        pderiv2 c (fun p => q_opt p 1 0) 0 = pderiv2 c (fun p => q_opt p 0 1) 0 := by
      intro c
      have hev : (fun p => q_opt p 1 0) =ᶠ[𝓝 (0 : Vec2)] fun p => q_opt p 0 1 := by
        filter_upwards [hU₂.mem_nhds h0_U₂] with p hp
        have := congr_fun (congr_fun (hq_symm p hp) 0) 1
        simpa [Matrix.transpose_apply] using this
      unfold pderiv2; rw [hev.fderiv_eq]
    unfold christoffel2; simp only [hp2_qsym, Fin.sum_univ_two]; ring
  have hΦ_at0 : Φ_acc (0, ![1, m₀]) = gap := by
    have h0_vec : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
    dsimp [Φ_acc, gap, m₀]
    unfold optGraphGeodRHS
    simp only [h0_vec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hΓ01_sym0 0, hΓ01_sym0 1]
    ring
  have hΓ_contAt0 : ∀ d a b : Fin 2, ContinuousAt (fun p => christoffel2 q_opt p d a b) 0 := by
    intro d a b
    unfold christoffel2
    have hterm : ∀ e : Fin 2,
        ContinuousAt (fun p => (q_opt p)⁻¹ d e *
          (pderiv2 a (fun w => q_opt w b e) p +
           pderiv2 b (fun w => q_opt w a e) p -
           pderiv2 e (fun w => q_opt w a b) p)) 0 := by
      intro e
      have hinv_ca : ContinuousAt (fun p => (q_opt p)⁻¹ d e) 0 := by
        have hdet_ne0 : (q_opt 0).det ≠ 0 := isUnit_iff_ne_zero.mp (hq_det 0 h0_U₂)
        have hdet_ca : ContinuousAt (fun p => (q_opt p).det) 0 := by
          have hfn : (fun p => (q_opt p).det) =
              fun p => q_opt p 0 0 * q_opt p 1 1 - q_opt p 0 1 * q_opt p 1 0 := by
            ext p; exact Matrix.det_fin_two (q_opt p)
          rw [hfn]
          exact (((hq_cd 0 0).continuousOn.continuousAt (hU₂.mem_nhds h0_U₂)).mul
            ((hq_cd 1 1).continuousOn.continuousAt (hU₂.mem_nhds h0_U₂))).sub
            (((hq_cd 0 1).continuousOn.continuousAt (hU₂.mem_nhds h0_U₂)).mul
              ((hq_cd 1 0).continuousOn.continuousAt (hU₂.mem_nhds h0_U₂)))
        have hadj_ca : ContinuousAt (fun p => (q_opt p).adjugate d e) 0 := by
          fin_cases d <;> fin_cases e <;>
            simp only [Matrix.adjugate_fin_two, Fin.zero_eta, Fin.mk_one]
          · exact (hq_cd 1 1).continuousOn.continuousAt (hU₂.mem_nhds h0_U₂)
          · exact ((hq_cd 0 1).continuousOn.continuousAt (hU₂.mem_nhds h0_U₂)).neg
          · exact ((hq_cd 1 0).continuousOn.continuousAt (hU₂.mem_nhds h0_U₂)).neg
          · exact (hq_cd 0 0).continuousOn.continuousAt (hU₂.mem_nhds h0_U₂)
        have hev_inv : (fun p => (q_opt p)⁻¹ d e) =ᶠ[𝓝 (0 : Vec2)]
            fun p => ((q_opt p).det)⁻¹ * (q_opt p).adjugate d e := by
          filter_upwards [hU₂.mem_nhds h0_U₂] with p hp
          rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
        exact ((hdet_ca.inv₀ hdet_ne0).mul hadj_ca).congr hev_inv.symm
      have hp_ca : ∀ c f g : Fin 2, ContinuousAt (pderiv2 c (fun p => q_opt p f g)) 0 :=
        fun c f g => (contDiffOn_pderiv2_top c hU₂ (hq_cd f g)).continuousOn.continuousAt
          (hU₂.mem_nhds h0_U₂)
      exact hinv_ca.mul (((hp_ca a b e).add (hp_ca b a e)).sub (hp_ca e a b))
    simp only [Fin.sum_univ_two]
    exact continuousAt_const.mul ((hterm 0).add (hterm 1))
  have hΦ_contAt : ContinuousAt Φ_acc (0, ![1, m₀]) := by
    have hp0_ca : ContinuousAt (fun x : Vec2 × Vec2 => x.1 0) (0, ![1, m₀]) :=
      ((continuous_apply 0).comp continuous_fst).continuousAt
    have hdw_ca : ContinuousAt (fun x : Vec2 × Vec2 => deriv w (x.1 0)) (0, ![1, m₀]) :=
      ContinuousAt.comp (g := deriv w) (f := fun x : Vec2 × Vec2 => x.1 0)
        (hdw_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0_Ioo_w)) hp0_ca
    have hddw_ca : ContinuousAt (fun x : Vec2 × Vec2 => deriv (deriv w) (x.1 0)) (0, ![1, m₀]) :=
      ContinuousAt.comp (g := deriv (deriv w)) (f := fun x : Vec2 × Vec2 => x.1 0)
        (hddw_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0_Ioo_w)) hp0_ca
    have hsum_ca : ∀ d : Fin 2,
        ContinuousAt (fun x : Vec2 × Vec2 =>
          ∑ a : Fin 2, ∑ b : Fin 2, christoffel2 q_opt x.1 d a b * x.2 a * x.2 b)
          (0, ![1, m₀]) := by
      intro d
      have hfst_ca : ContinuousAt (fun x : Vec2 × Vec2 => x.1) (0, ![1, m₀]) :=
        continuous_fst.continuousAt
      have hsnd_ca : ∀ a : Fin 2, ContinuousAt (fun x : Vec2 × Vec2 => x.2 a) (0, ![1, m₀]) :=
        fun a => ((continuous_apply a).comp continuous_snd).continuousAt
      have hΓx_ca : ∀ a b : Fin 2,
          ContinuousAt (fun x : Vec2 × Vec2 => christoffel2 q_opt x.1 d a b) (0, ![1, m₀]) :=
        fun a b => ContinuousAt.comp
          (g := fun p => christoffel2 q_opt p d a b)
          (f := fun x : Vec2 × Vec2 => x.1) (hΓ_contAt0 d a b) hfst_ca
      have hterm : ∀ a b : Fin 2,
          ContinuousAt (fun x : Vec2 × Vec2 => christoffel2 q_opt x.1 d a b * x.2 a * x.2 b)
            (0, ![1, m₀]) := fun a b =>
        ((hΓx_ca a b).mul (hsnd_ca a)).mul (hsnd_ca b)
      simp only [Fin.sum_univ_two]
      exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
    exact ((hsum_ca 1).neg.add (hdw_ca.mul (hsum_ca 0))).sub
      (hddw_ca.mul ((((continuous_apply 0).comp continuous_snd).pow 2).continuousAt))
  obtain ⟨δ_acc, hδ_acc_pos, hΦ_ball⟩ :=
    Metric.continuousAt_iff.mp hΦ_contAt (gap / 2) (half_pos hgap_pos)
  -- Restricted open neighborhood `U_small` on which we solve the short `q_opt`-geodesic BVP
  let U_small : Set Vec2 :=
    (euclidBall2 0 r_conv ∩ {p : Vec2 | p 0 ∈ Ioo (-δ_w / 2) (δ_w / 2)}) ∩
      Metric.ball 0 δ_acc
  have hU_small_open : IsOpen U_small :=
    ((isOpen_euclidBall2 0 r_conv).inter
      (isOpen_Ioo.preimage (continuous_apply 0))).inter Metric.isOpen_ball
  have h0_U_small : (0 : Vec2) ∈ U_small :=
    ⟨⟨⟨hr_conv_pos, by rw [sub_zero, euclidSq2_zero]; exact sq_pos_of_pos hr_conv_pos⟩,
      show (0 : ℝ) ∈ Ioo (-δ_w / 2) (δ_w / 2) from
        ⟨by linarith only [hδ_w_pos], half_pos hδ_w_pos⟩⟩,
     Metric.mem_ball_self hδ_acc_pos⟩
  have hU_small_sub : U_small ⊆ U₂ := fun p hp =>
    hr_conv_sub (le_of_lt hp.1.1.2)
  obtain ⟨r_bvp, C_bvp, c_bvp, vc_bvp, ac_bvp, hr_bvp_pos, hC_bvp_ge1, hcl_sub_small, _, hBVP⟩ :=
    exists_short_metric2_geodesic_bvp hU_small_open h0_U_small
      (fun a b => (hq_cd a b).mono hU_small_sub)
      (fun p hp => hq_symm p (hU_small_sub hp))
      (fun p hp => hq_det p (hU_small_sub hp))
  -- Difference-quotient control of `w` at `0`
  have hw_hd0 : HasDerivAt w m₀ 0 :=
    (((hw_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_Ioo_w)).of_le
      (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have hsl : Tendsto (fun y : ℝ => y⁻¹ * (w y - w 0)) (𝓝[≠] 0) (𝓝 m₀) := by
    simpa [slope_def_field] using hw_hd0.tendsto_slope_zero
  obtain ⟨δ_sl, hδ_sl_pos, hsl_ball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hsl (min (δ_acc / 4) 1) (lt_min (by positivity) zero_lt_one)
  let M_sl : ℝ := |m₀| + 2
  have hM_sl_pos : 0 < M_sl := by dsimp [M_sl]; positivity
  let η : ℝ :=
    (1 / 2 : ℝ) *
      min 1
        (min (min (δ_w / 2) δ_sl)
          (min (r_bvp / M_sl)
            (min (r_conv / (2 * C_bvp * M_sl ^ 2 + M_sl))
              (δ_acc / (8 * C_bvp * M_sl ^ 2 + 1)))))
  have hη_pos : 0 < η := by
    dsimp [η]
    refine mul_pos (by norm_num)
      (lt_min zero_lt_one (lt_min (lt_min (half_pos hδ_w_pos) hδ_sl_pos)
        (lt_min (div_pos hr_bvp_pos hM_sl_pos)
          (lt_min (div_pos hr_conv_pos (by positivity))
            (div_pos hδ_acc_pos (by positivity))))))
  have h2η_le1 : 2 * η ≤ 1 := by
    have h1 : 2 * η ≤ min 1
        (min (min (δ_w / 2) δ_sl)
          (min (r_bvp / M_sl)
            (min (r_conv / (2 * C_bvp * M_sl ^ 2 + M_sl))
              (δ_acc / (8 * C_bvp * M_sl ^ 2 + 1))))) := by dsimp [η]; linarith
    exact h1.trans (min_le_left _ _)
  have hη_le1 : η ≤ 1 := by linarith only [hη_pos, h2η_le1]
  have h2η_lt :
      2 * η ≤ min (min (δ_w / 2) δ_sl)
        (min (r_bvp / M_sl)
          (min (r_conv / (2 * C_bvp * M_sl ^ 2 + M_sl))
            (δ_acc / (8 * C_bvp * M_sl ^ 2 + 1)))) := by
    have h1 : 2 * η ≤ min 1
        (min (min (δ_w / 2) δ_sl)
          (min (r_bvp / M_sl)
            (min (r_conv / (2 * C_bvp * M_sl ^ 2 + M_sl))
              (δ_acc / (8 * C_bvp * M_sl ^ 2 + 1))))) := by dsimp [η]; linarith
    exact h1.trans (min_le_right _ _)
  have hη_lt_δw2 : η < δ_w / 2 := by
    have h1 : 2 * η ≤ δ_w / 2 :=
      h2η_lt.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith only [hη_pos, h1]
  have hη_lt_δsl : η < δ_sl := by
    have h1 : 2 * η ≤ δ_sl :=
      h2η_lt.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith only [hη_pos, h1]
  have hη_lt_rbvp : M_sl * η < r_bvp := by
    have h1 : 2 * η ≤ r_bvp / M_sl :=
      h2η_lt.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : η < r_bvp / M_sl := by linarith only [hη_pos, h1]
    rwa [lt_div_iff₀' hM_sl_pos] at h2
  have hslope_pos : |w η / η - m₀| < min (δ_acc / 4) 1 := by
    have h := hsl_ball (ne_of_gt hη_pos) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; exact hη_lt_δsl)
    rw [hw0, sub_zero, inv_mul_eq_div, Real.dist_eq] at h
    exact h
  have hslope_neg : |w (-η) / (-η) - m₀| < min (δ_acc / 4) 1 := by
    have h := hsl_ball (neg_ne_zero.mpr (ne_of_gt hη_pos)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη_pos]; exact hη_lt_δsl)
    rw [hw0, sub_zero, inv_mul_eq_div, Real.dist_eq] at h
    exact h
  have hw_pos_abs : |w η| ≤ (|m₀| + 1) * η := by
    have h1 : |w η / η - m₀| < 1 := lt_of_lt_of_le hslope_pos (min_le_right _ _)
    have h2 : |w η / η| ≤ |w η / η - m₀| + |m₀| := by
      have := abs_add_le (w η / η - m₀) m₀; simpa using this
    have h3 : |w η| / η ≤ |m₀| + 1 := by
      have : |w η| / η = |w η / η| := by rw [abs_div, abs_of_pos hη_pos]
      linarith only [this, h1, h2]
    rwa [div_le_iff₀ hη_pos] at h3
  have hw_neg_abs : |w (-η)| ≤ (|m₀| + 1) * η := by
    have h1 : |w (-η) / (-η) - m₀| < 1 := lt_of_lt_of_le hslope_neg (min_le_right _ _)
    have h2 : |w (-η) / (-η)| ≤ |w (-η) / (-η) - m₀| + |m₀| := by
      have := abs_add_le (w (-η) / (-η) - m₀) m₀; simpa using this
    have h3 : |w (-η)| / η ≤ |m₀| + 1 := by
      have : |w (-η)| / η = |w (-η) / (-η)| := by rw [abs_div, abs_neg, abs_of_pos hη_pos]
      linarith only [this, h1, h2]
    rwa [div_le_iff₀ hη_pos] at h3
  let p₀ : Vec2 := ![-η, w (-η)]
  let p₁ : Vec2 := ![η, w η]
  have hp₀_ball : p₀ ∈ euclidBall2 0 r_bvp := by
    rw [mem_euclidBall2_iff_norm hr_bvp_pos, sub_zero]
    have hsq : euclidSqFin 2 p₀ ≤ (M_sl * η) ^ 2 := by
      dsimp [p₀, M_sl]; unfold euclidSqFin
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs : (w (-η)) ^ 2 ≤ ((|m₀| + 1) * η) ^ 2 := by
        rw [← sq_abs (w (-η))]
        exact sq_le_sq' (by linarith only [abs_nonneg (w (-η)), hw_neg_abs]) hw_neg_abs
      nlinarith only [hs, abs_nonneg m₀, hη_pos]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (mul_nonneg hM_sl_pos.le hη_pos.le)] at hrt
    exact lt_of_le_of_lt hrt hη_lt_rbvp
  have hp₁_ball : p₁ ∈ euclidBall2 0 r_bvp := by
    rw [mem_euclidBall2_iff_norm hr_bvp_pos, sub_zero]
    have hsq : euclidSqFin 2 p₁ ≤ (M_sl * η) ^ 2 := by
      dsimp [p₁, M_sl]; unfold euclidSqFin
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs : (w η) ^ 2 ≤ ((|m₀| + 1) * η) ^ 2 := by
        rw [← sq_abs (w η)]
        exact sq_le_sq' (by linarith only [abs_nonneg (w η), hw_pos_abs]) hw_pos_abs
      nlinarith only [hs, abs_nonneg m₀, hη_pos]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (mul_nonneg hM_sl_pos.le hη_pos.le)] at hrt
    exact lt_of_le_of_lt hrt hη_lt_rbvp
  have hdiff_sq_le : euclidSqFin 2 (p₁ - p₀) ≤ (2 * M_sl * η) ^ 2 := by
    dsimp [p₀, p₁, M_sl]; unfold euclidSqFin
    simp only [Pi.sub_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiff_w : |w η - w (-η)| ≤ 2 * (|m₀| + 1) * η := by
      have htri := abs_sub_le (w η) 0 (w (-η))
      rw [sub_zero, zero_sub, abs_neg] at htri
      linarith only [htri, hw_pos_abs, hw_neg_abs]
    have hs : (w η - w (-η)) ^ 2 ≤ (2 * (|m₀| + 1) * η) ^ 2 := by
      rw [← sq_abs (w η - w (-η))]
      exact sq_le_sq' (by linarith only [abs_nonneg (w η - w (-η)), hdiff_w]) hdiff_w
    nlinarith only [hs, abs_nonneg m₀, hη_pos]
  have hdiff_norm_le : euclidNorm2 (p₁ - p₀) ≤ 2 * M_sl * η := by
    have hrt := Real.sqrt_le_sqrt hdiff_sq_le
    rwa [Real.sqrt_sq (by positivity)] at hrt
  let c : ℝ → Vec2 := c_bvp p₀ p₁
  let vc : ℝ → Vec2 := vc_bvp p₀ p₁
  let ac : ℝ → Vec2 := ac_bvp p₀ p₁
  obtain ⟨hc_cd, hc_in9, hc0_raw, hc1_raw, hc_hd, hvc_hd, hc_geod, _, hvc_err, _, _⟩ :=
    hBVP p₀ hp₀_ball p₁ hp₁_ball
  have hc0 : c 0 = p₀ := hc0_raw
  have hc1 : c 1 = p₁ := hc1_raw
  have hc_Usmall : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u ∈ U_small :=
    fun u hu => hcl_sub_small (le_of_lt (hc_in9 u hu).2)
  have hvc_le_4r : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), euclidNorm2 (vc u) ≤ 4 * r_conv := by
    intro u hu
    have herr := hvc_err u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have hrew : vc u = (vc u - (p₁ - p₀)) + (p₁ - p₀) := by abel
    have htri := euclidNorm2_add_le (vc u - (p₁ - p₀)) (p₁ - p₀)
    rw [← hrew] at htri
    have h1 : C_bvp * euclidSqFin 2 (p₁ - p₀) ≤ 4 * C_bvp * M_sl ^ 2 * η := by
      have hm := mul_le_mul_of_nonneg_left hdiff_sq_le (by linarith only [hC_bvp_ge1] : 0 ≤ C_bvp)
      have hη2 : η ^ 2 ≤ η := by
        rw [sq]; simpa using mul_le_mul_of_nonneg_left hη_le1 hη_pos.le
      have hm2 := mul_le_mul_of_nonneg_left hη2 (by positivity : 0 ≤ 4 * C_bvp * M_sl ^ 2)
      linarith only [hm, hm2]
    have h2 : 2 * η ≤ r_conv / (2 * C_bvp * M_sl ^ 2 + M_sl) :=
      h2η_lt.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hden_pos : 0 < 2 * C_bvp * M_sl ^ 2 + M_sl := by positivity
    have h3 : (2 * η) * (2 * C_bvp * M_sl ^ 2 + M_sl) ≤ r_conv :=
      (le_div_iff₀ hden_pos).mp h2
    linarith only [htri, herr, h1, hdiff_norm_le, h3, hr_conv_pos]
  -- Rescaled velocity `V_η u = (2 * η)⁻¹ • vc u` stays inside `Metric.ball ![1, m₀] δ_acc`
  have hV_dist : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4),
      dist ((2 * η)⁻¹ • vc u) (![1, m₀] : Vec2) < δ_acc := by
    intro u hu
    have herr := hvc_err u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have h1 : (2 * η)⁻¹ * (C_bvp * euclidSqFin 2 (p₁ - p₀)) < δ_acc / 2 := by
      have hm := mul_le_mul_of_nonneg_left hdiff_sq_le (by linarith only [hC_bvp_ge1] : 0 ≤ C_bvp)
      have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2 * η)⁻¹)
      have halg : (2 * η)⁻¹ * (C_bvp * (2 * M_sl * η) ^ 2) = 2 * C_bvp * M_sl ^ 2 * η := by
        field_simp [ne_of_gt hη_pos]
      rw [halg] at hm'
      have h2 : 2 * η ≤ δ_acc / (8 * C_bvp * M_sl ^ 2 + 1) :=
        h2η_lt.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hden_pos : 0 < 8 * C_bvp * M_sl ^ 2 + 1 := by positivity
      have h3 : (2 * η) * (8 * C_bvp * M_sl ^ 2 + 1) ≤ δ_acc :=
        (le_div_iff₀ hden_pos).mp h2
      have h4 : 2 * C_bvp * M_sl ^ 2 * η < δ_acc / 2 := by
        nlinarith only [h3, hη_pos, hδ_acc_pos]
      exact lt_of_le_of_lt hm' h4
    have hsec_dist : ‖(2 * η)⁻¹ • (p₁ - p₀) - (![1, m₀] : Vec2)‖ < δ_acc / 4 := by
      rw [pi_norm_lt_iff (by positivity)]
      intro a
      fin_cases a <;>
        simp only [Fin.zero_eta, Fin.mk_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, p₀, p₁]
      · have h0 : (2 * η)⁻¹ * (η - -η) - 1 = 0 := by
          have h2 : η - -η = 2 * η := by ring
          rw [h2, inv_mul_cancel₀ (by positivity), sub_self]
        rw [h0, abs_zero]; positivity
      · have hid : (2 * η)⁻¹ * (w η - w (-η)) - m₀ =
            (1 / 2 : ℝ) * (w η / η - m₀) + (1 / 2 : ℝ) * (w (-η) / (-η) - m₀) := by
          field_simp [ne_of_gt hη_pos]; ring
        rw [hid]
        have htri := abs_add_le ((1 / 2 : ℝ) * (w η / η - m₀)) ((1 / 2 : ℝ) * (w (-η) / (-η) - m₀))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
        have hs1 : |w η / η - m₀| < δ_acc / 4 := lt_of_lt_of_le hslope_pos (min_le_left _ _)
        have hs2 : |w (-η) / (-η) - m₀| < δ_acc / 4 := lt_of_lt_of_le hslope_neg (min_le_left _ _)
        linarith only [htri, hs1, hs2]
    rw [dist_eq_norm]
    have hsplit : (2 * η)⁻¹ • vc u - (![1, m₀] : Vec2) =
        (2 * η)⁻¹ • (vc u - (p₁ - p₀)) + ((2 * η)⁻¹ • (p₁ - p₀) - (![1, m₀] : Vec2)) := by
      ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    have htri := norm_add_le ((2 * η)⁻¹ • (vc u - (p₁ - p₀)))
      ((2 * η)⁻¹ • (p₁ - p₀) - (![1, m₀] : Vec2))
    have hnorm1 : ‖(2 * η)⁻¹ • (vc u - (p₁ - p₀))‖ ≤ (2 * η)⁻¹ * (C_bvp * euclidSqFin 2 (p₁ - p₀)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_pi_le_euclidNorm2 _).trans herr) (by positivity)
    linarith only [htri, hnorm1, h1, hsec_dist, hδ_acc_pos]
  -- Evaluate `φ u = c u 1 - w (c u 0)` on `Icc 0 1`
  let φ : ℝ → ℝ := fun u => c u 1 - w (c u 0)
  let dφ : ℝ → ℝ := fun u => vc u 1 - deriv w (c u 0) * vc u 0
  let ddφ : ℝ → ℝ := fun u =>
    ac u 1 - deriv (deriv w) (c u 0) * (vc u 0) ^ 2 - deriv w (c u 0) * ac u 0
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 / 4 : ℝ) (5 / 4) :=
    fun u hu => ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  have hc0_in_w : ∀ u ∈ Ioo (-1 / 4 : ℝ) (5 / 4), c u 0 ∈ Ioo (-δ_w) δ_w := by
    intro u hu
    have hmem := (hc_Usmall u hu).1.2
    exact ⟨by linarith only [hmem.1, hδ_w_pos], by linarith only [hmem.2, hδ_w_pos]⟩
  have hφ_hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt φ (dφ u) u := by
    intro u hu
    have hu' := hIcc_sub hu
    have hw_d : HasDerivAt w (deriv w (c u 0)) (c u 0) :=
      (((hw_cd.contDiffAt (isOpen_Ioo.mem_nhds (hc0_in_w u hu'))).of_le
        (by simp)).differentiableAt one_ne_zero).hasDerivAt
    exact (hc_hd u hu' 1).sub (hw_d.comp u (hc_hd u hu' 0))
  have hdφ_hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt dφ (ddφ u) u := by
    intro u hu
    have hu' := hIcc_sub hu
    have hdw_d : HasDerivAt (deriv w) (deriv (deriv w) (c u 0)) (c u 0) :=
      (((hdw_cd.contDiffAt (isOpen_Ioo.mem_nhds (hc0_in_w u hu'))).of_le
        (by simp)).differentiableAt one_ne_zero).hasDerivAt
    have hprod := (hdw_d.comp u (hc_hd u hu' 0)).mul (hvc_hd u hu' 0)
    refine ((hvc_hd u hu' 1).sub hprod).congr_deriv ?_
    dsimp [ddφ]; ring
  have hddφ_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < ddφ u := by
    intro u hu
    have hu' := hIcc_sub hu
    let V : Vec2 := (2 * η)⁻¹ • vc u
    have hdist_prod : dist (c u, V) (0, (![1, m₀] : Vec2)) < δ_acc :=
      (Prod.dist_eq).trans_lt (max_lt (hc_Usmall u hu').2 (hV_dist u hu'))
    have hΦ_close := hΦ_ball hdist_prod
    rw [hΦ_at0, Real.dist_eq] at hΦ_close
    have hΦ_pos : 0 < Φ_acc (c u, V) := by
      have h1 := (abs_lt.mp hΦ_close).1
      linarith only [h1, hgap_pos]
    have hg0 := hc_geod u hu' 0
    have hg1 := hc_geod u hu' 1
    have hac0 : ac u 0 = -∑ a : Fin 2, ∑ b : Fin 2,
        christoffel2 q_opt (c u) 0 a b * vc u a * vc u b := by linarith only [hg0]
    have hac1 : ac u 1 = -∑ a : Fin 2, ∑ b : Fin 2,
        christoffel2 q_opt (c u) 1 a b * vc u a * vc u b := by linarith only [hg1]
    have hvc_eq : ∀ a : Fin 2, vc u a = (2 * η) * V a := by
      intro a; dsimp [V]; field_simp [ne_of_gt hη_pos]
    have hdd_eq : ddφ u = (2 * η) ^ 2 * Φ_acc (c u, V) := by
      dsimp [ddφ, Φ_acc]
      rw [hac0, hac1]
      simp only [Fin.sum_univ_two, hvc_eq 0, hvc_eq 1]
      ring
    rw [hdd_eq]
    exact mul_pos (sq_pos_of_pos (by positivity)) hΦ_pos
  have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [hc0]; dsimp [p₀]; exact sub_self _
  have hφ1 : φ 1 = 0 := by dsimp [φ]; rw [hc1]; dsimp [p₁]; exact sub_self _
  -- Strict negativity `φ u < 0` on `Ioo 0 1` by three applications of MVT
  have hφ_neg_Ioo : ∀ u ∈ Ioo (0 : ℝ) 1, φ u < 0 := by
    intro u hu
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ dφ hu.1
      (fun t ht => (hφ_hd t ⟨ht.1, le_trans ht.2 (le_of_lt hu.2)⟩).continuousAt.continuousWithinAt)
      (fun t ht => hφ_hd t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) (le_of_lt hu.2)⟩)
    obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ dφ hu.2
      (fun t ht => (hφ_hd t ⟨le_trans (le_of_lt hu.1) ht.1, ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => hφ_hd t ⟨le_trans (le_of_lt hu.1) (le_of_lt ht.1), le_of_lt ht.2⟩)
    have hξ₁_lt_ξ₂ : ξ₁ < ξ₂ := lt_trans hξ₁.2 hξ₂.1
    obtain ⟨ξ₃, hξ₃, hslope₃⟩ := exists_hasDerivAt_eq_slope dφ ddφ hξ₁_lt_ξ₂
      (fun t ht => (hdφ_hd t ⟨le_trans (le_of_lt hξ₁.1) ht.1,
        le_trans ht.2 (le_of_lt hξ₂.2)⟩).continuousAt.continuousWithinAt)
      (fun t ht => hdφ_hd t ⟨le_trans (le_of_lt hξ₁.1) (le_of_lt ht.1),
        le_trans (le_of_lt ht.2) (le_of_lt hξ₂.2)⟩)
    have hdd₃_pos : 0 < ddφ ξ₃ :=
      hddφ_pos ξ₃ ⟨le_trans (le_of_lt hξ₁.1) (le_of_lt hξ₃.1),
        le_trans (le_of_lt hξ₃.2) (le_of_lt hξ₂.2)⟩
    have hd_lt : dφ ξ₁ < dφ ξ₂ := by
      have hpos_prod : 0 < ddφ ξ₃ * (ξ₂ - ξ₁) := mul_pos hdd₃_pos (sub_pos.mpr hξ₁_lt_ξ₂)
      have heq_diff : dφ ξ₂ - dφ ξ₁ = ddφ ξ₃ * (ξ₂ - ξ₁) := by
        rw [hslope₃, div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hξ₁_lt_ξ₂))]
      linarith only [hpos_prod, heq_diff]
    rw [hφ0, sub_zero, sub_zero] at hslope₁
    rw [hφ1, zero_sub] at hslope₂
    rw [hslope₁, hslope₂] at hd_lt
    by_contra hnot_neg
    push Not at hnot_neg
    have hleft_nn : 0 ≤ φ u / u := div_nonneg hnot_neg (le_of_lt hu.1)
    have hright_np : -φ u / (1 - u) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnot_neg) (le_of_lt (sub_pos.mpr hu.2))
    linarith only [hd_lt, hleft_nn, hright_np]
  -- Intermediate value theorem on `u ↦ c u 0` from `c 0 0 = -η < 0` to `c 1 0 = η > 0`
  have hc0_cont : ContinuousOn (fun u => c u 0) (Icc (0 : ℝ) 1) :=
    fun u hu => (hc_hd u (hIcc_sub hu) 0).continuousAt.continuousWithinAt
  have h0_in_img : (0 : ℝ) ∈ (fun u => c u 0) '' Icc (0 : ℝ) 1 := by
    apply intermediate_value_Icc zero_le_one hc0_cont
    rw [hc0, hc1]; dsimp [p₀, p₁]
    exact ⟨by linarith only [hη_pos], le_of_lt hη_pos⟩
  obtain ⟨u_star, hu_star_Icc, hcu_star0⟩ := h0_in_img
  dsimp only at hcu_star0
  have hu_star_ne0 : u_star ≠ 0 := by
    rintro rfl; rw [hc0] at hcu_star0; dsimp [p₀] at hcu_star0; linarith only [hη_pos, hcu_star0]
  have hu_star_ne1 : u_star ≠ 1 := by
    rintro rfl; rw [hc1] at hcu_star0; dsimp [p₁] at hcu_star0; linarith only [hη_pos, hcu_star0]
  have hu_star_Ioo : u_star ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hu_star_Icc.1 hu_star_ne0.symm,
     lt_of_le_of_ne hu_star_Icc.2 hu_star_ne1⟩
  have hφ_ustar_neg : φ u_star < 0 := hφ_neg_Ioo u_star hu_star_Ioo
  dsimp [φ] at hφ_ustar_neg
  rw [hcu_star0, hw0, sub_zero] at hφ_ustar_neg
  -- Compare with short `q_opt`-geodesic convexity of `{s ≥ v_S(y)}`
  have hend0 : v_S (c 0 0) ≤ c 0 1 := by
    rw [hc0]; dsimp [p₀]
    exact hv_le_w (-η) ⟨by linarith only [hη_lt_δw2, hδ_w_pos], by linarith only [hη_pos, hδ_w_pos]⟩
  have hend1 : v_S (c 1 0) ≤ c 1 1 := by
    rw [hc1]; dsimp [p₁]
    exact hv_le_w η ⟨by linarith only [hη_pos, hδ_w_pos], by linarith only [hη_lt_δw2, hδ_w_pos]⟩
  have hgeod_ustar : v_S (c u_star 0) ≤ c u_star 1 :=
    hconv_geod c vc ac hc_cd (fun u hu => (hc_Usmall u hu).1.1)
      hc_hd hvc_hd hc_geod hvc_le_4r hend0 hend1 u_star hu_star_Icc
  rw [hcu_star0, hv_S_0] at hgeod_ustar
  linarith only [hφ_ustar_neg, hgeod_ustar]

private lemma hasDerivAt_comp_vec2 {f : Vec2 → ℝ} {γ : ℝ → Vec2} {v : Vec2} {t₀ : ℝ}
    (hf : DifferentiableAt ℝ f (γ t₀))
    (hγ : ∀ a : Fin 2, HasDerivAt (fun t => γ t a) (v a) t₀) :
    HasDerivAt (fun t => f (γ t)) (∑ a : Fin 2, v a * pderiv2 a f (γ t₀)) t₀ := by
  have hcurve : HasDerivAt γ v t₀ := by
    have hγ_eq : γ = fun t => (γ t 0) • basisVec2 0 + (γ t 1) • basisVec2 1 := by
      ext t a; fin_cases a <;> simp [basisVec2]
    have hv_eq : v = (v 0) • basisVec2 0 + (v 1) • basisVec2 1 := by
      ext a; fin_cases a <;> simp [basisVec2]
    rw [hγ_eq, hv_eq]
    exact ((hγ 0).smul_const (basisVec2 0)).add ((hγ 1).smul_const (basisVec2 1))
  exact (hf.hasFDerivAt.comp_hasDerivAt t₀ hcurve).congr_deriv
    (fderiv_apply_eq_sum_pderiv2 f (γ t₀) v)

/-- Orient the line-cone double-graph box `(L, a, b)` from `maximal_ext_local_semiconvex_graph_line`
against a supporting function `f₃` at `q₀`, producing a one-sided semiconvex boundary graph box
`(L₁, v₁)` with `dirDeriv3 f₃ q₀ (L₁ (e_j, 0)) = 0` (`j = 0, 1`) and
`dirDeriv3 f₃ q₀ (L₁ (0, 0, 1)) < 0`. -/
private lemma exists_oriented_oneSidedBox_of_isLineCone_and_support4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    (hline : IsLineCone3 (extNormalCone3 H q₀))
    {V_f : Set Vec3} {f₃ : Vec3 → ℝ}
    (hVf_open : IsOpen V_f) (hq₀_Vf : q₀ ∈ V_f)
    (hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ V_f)
    (hf₃_q₀ : f₃ q₀ = 0)
    (hf₃_H : ∀ q ∈ V_f ∩ H, 0 ≤ f₃ q)
    (hgrad_ne : ∃ i : Fin 3, pderiv3 i f₃ q₀ ≠ 0) :
    ∃ (L₁ : Matrix (Fin 3) (Fin 3) ℝ) (ρ_x δ_s C' : ℝ) (v₁ : Vec2 → ℝ),
      IsOneSidedSemiconvexGraphBox4 S P H q₀ L₁ ρ_x δ_s C' 4 v₁ ∧
      (∀ j : Fin 2, dirDeriv3 f₃ q₀ (L₁.mulVec (splitVec3 (basisVec2 j) 0)) = 0) ∧
      dirDeriv3 f₃ q₀ (L₁.mulVec ![0, 0, 1]) < 0 := by
  have hfr_sub_H : frontier H ⊆ H := hfam.H_compact.isClosed.frontier_subset
  obtain ⟨L, ρ_x, δ_s, C', a, b, hL_det, hρ_pos, hδ_pos, hC'_nn, hbox_erg, hnotH_iff,
    ha0, hb0, ha_fd0, _, hab_bds, _, hab_lip, ha_conv, hnb_conv, hH_iff, hab_fr⟩ :=
    maximal_ext_local_semiconvex_graph_line hε₀ hfam hq₀ hline
  have hf₃_d0 : DifferentiableAt ℝ f₃ q₀ :=
    ((hf₃_cd.contDiffAt (hVf_open.mem_nhds hq₀_Vf)).of_le (by simp)).differentiableAt one_ne_zero
  -- Tangency `df₃(q₀)(L (e_j, 0)) = 0` (`j = 0, 1`) along the lower pinched graph `s = a(x)`
  have hdir_xy : ∀ j : Fin 2, dirDeriv3 f₃ q₀ (L.mulVec (splitVec3 (basisVec2 j) 0)) = 0 := by
    intro j
    let γ : ℝ → Vec3 := fun t => q₀ + L.mulVec (splitVec3 (t • basisVec2 j) (a (t • basisVec2 j)))
    have hγ0 : γ 0 = q₀ := by
      dsimp [γ]; rw [zero_smul, ha0, splitVec3_zero, Matrix.mulVec_zero, add_zero]
    have ha_t_hd : HasDerivAt (fun t : ℝ => a (t • basisVec2 j)) 0 0 := by
      have hlin : HasDerivAt (fun t : ℝ => t • basisVec2 j) (basisVec2 j) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (basisVec2 j)
      have ha_at : HasFDerivAt a (0 : Vec2 →L[ℝ] ℝ) ((0 : ℝ) • basisVec2 j) := by
        rw [zero_smul]; exact ha_fd0
      simpa [Function.comp_def] using ha_at.comp_hasDerivAt 0 hlin
    have hsp_hd : ∀ k : Fin 3,
        HasDerivAt (fun t : ℝ => splitVec3 (t • basisVec2 j) (a (t • basisVec2 j)) k)
          (splitVec3 (basisVec2 j) 0 k) 0 := by
      intro k; fin_cases k
      · simpa [splitVec3, Pi.smul_apply, smul_eq_mul] using
          (hasDerivAt_id (0 : ℝ)).mul_const (basisVec2 j 0)
      · simpa [splitVec3, Pi.smul_apply, smul_eq_mul] using
          (hasDerivAt_id (0 : ℝ)).mul_const (basisVec2 j 1)
      · simpa [splitVec3] using ha_t_hd
    have hγ_hd : ∀ i : Fin 3,
        HasDerivAt (fun t : ℝ => γ t i) ((L.mulVec (splitVec3 (basisVec2 j) 0)) i) 0 := by
      intro i
      have hfn : (fun t : ℝ => γ t i) =
          fun t : ℝ => q₀ i + ∑ k : Fin 3, L i k *
            splitVec3 (t • basisVec2 j) (a (t • basisVec2 j)) k := by
        ext t; simp [γ, Matrix.mulVec, dotProduct]
      rw [hfn]
      have hsum : HasDerivAt
          (fun t : ℝ => ∑ k : Fin 3, L i k *
            splitVec3 (t • basisVec2 j) (a (t • basisVec2 j)) k)
          (∑ k : Fin 3, L i k * splitVec3 (basisVec2 j) 0 k) 0 :=
        HasDerivAt.fun_sum fun k _ => (hsp_hd k).const_mul (L i k)
      simpa [Matrix.mulVec, dotProduct] using hsum.const_add (q₀ i)
    have hcomp_hd : HasDerivAt (fun t : ℝ => f₃ (γ t))
        (dirDeriv3 f₃ q₀ (L.mulVec (splitVec3 (basisVec2 j) 0))) 0 := by
      have hf_γ0 : DifferentiableAt ℝ f₃ (γ 0) := by rwa [hγ0]
      have hc := hasDerivAt_comp_vec3 hf_γ0 hγ_hd
      rwa [hγ0] at hc
    have hγ_ca : ContinuousAt γ 0 :=
      continuousAt_pi.mpr fun i => (hγ_hd i).continuousAt
    have hev_Vf : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ V_f := by
      have hmem : V_f ∈ 𝓝 (γ 0) := by rw [hγ0]; exact hVf_open.mem_nhds hq₀_Vf
      exact hγ_ca.eventually hmem
    have hev_ball : ∀ᶠ t : ℝ in 𝓝 0, t • basisVec2 j ∈ euclidBall2 0 ρ_x := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      refine ⟨hρ_pos, ?_⟩
      have hsq : euclidSqFin 2 (t • basisVec2 j - 0) = t ^ 2 := by
        rw [sub_zero]; fin_cases j <;> (unfold euclidSqFin; simp [basisVec2])
      rw [hsq, ← sq_abs t]
      exact sq_lt_sq' (by linarith only [abs_nonneg t, hρ_pos]) ht
    have hloc_min : IsLocalMin (fun t : ℝ => f₃ (γ t)) 0 := by
      filter_upwards [hev_Vf, hev_ball] with t ht_Vf ht_B
      rw [hγ0, hf₃_q₀]
      exact hf₃_H (γ t) ⟨ht_Vf, hfr_sub_H (hab_fr _ ht_B).1⟩
    exact hloc_min.hasDerivAt_eq_zero hcomp_hd
  -- Hence `c_s = df₃(q₀)(L (0, 0, 1)) ≠ 0`
  let c_s : ℝ := dirDeriv3 f₃ q₀ (L.mulVec ![0, 0, 1])
  have hc_s_ne : c_s ≠ 0 := by
    intro hcs0
    obtain ⟨i, hi_ne⟩ := hgrad_ne
    apply hi_ne
    let w : Vec3 := L⁻¹.mulVec (basisVec3 i)
    have hbas_eq : basisVec3 i =
        w 0 • L.mulVec (splitVec3 (basisVec2 0) 0) +
        w 1 • L.mulVec (splitVec3 (basisVec2 1) 0) +
        w 2 • L.mulVec ![0, 0, 1] := by
      have hLw : L.mulVec w = basisVec3 i := by
        dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hL_det, Matrix.one_mulVec]
      have hw_split : w =
          w 0 • splitVec3 (basisVec2 0) 0 +
          w 1 • splitVec3 (basisVec2 1) 0 +
          w 2 • (![0, 0, 1] : Vec3) := by
        ext k; fin_cases k <;> simp [splitVec3, basisVec2]
      rw [← hLw]
      conv_lhs => rw [hw_split]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hp_eq : pderiv3 i f₃ q₀ = dirDeriv3 f₃ q₀ (basisVec3 i) := by
      unfold dirDeriv3 basisVec3; simp [ite_mul, one_mul, zero_mul]
    rw [hp_eq, hbas_eq]
    have hlin : dirDeriv3 f₃ q₀
        (w 0 • L.mulVec (splitVec3 (basisVec2 0) 0) +
         w 1 • L.mulVec (splitVec3 (basisVec2 1) 0) +
         w 2 • L.mulVec ![0, 0, 1]) =
        w 0 * dirDeriv3 f₃ q₀ (L.mulVec (splitVec3 (basisVec2 0) 0)) +
        w 1 * dirDeriv3 f₃ q₀ (L.mulVec (splitVec3 (basisVec2 1) 0)) +
        w 2 * c_s := by
      dsimp [c_s]; unfold dirDeriv3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, hdir_xy 0, hdir_xy 1, hcs0]; ring
  rcases lt_or_gt_of_ne hc_s_ne with hcs_neg | hcs_pos
  · -- Case `c_s < 0`: use `(L, a)` directly
    refine ⟨L, ρ_x, δ_s, C', a, ?_, hdir_xy, hcs_neg⟩
    refine ⟨hL_det, hρ_pos, hδ_pos, hC'_nn, by norm_num, hbox_erg, ha0, ?_, ?_, ha_conv, ?_, ?_⟩
    · intro x hx
      have hb := hab_bds x hx
      exact abs_le.mpr ⟨by linarith only [hb.1], le_trans hb.2.1 hb.2.2⟩
    · intro x hx y hy; exact (hab_lip x hx y hy).1
    · intro x hx s hs hlt
      exact (hnotH_iff x hx s hs).mp fun hmem =>
        not_le_of_gt hlt ((hH_iff x hx s hs).mp hmem).1
    · intro x hx; exact (hab_fr x hx).1
  · -- Case `c_s > 0`: flip `s ↦ -s` via `D₃ = diag(1, 1, -1)` and `v₁ = -b`
    let D₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
    let L₁ : Matrix (Fin 3) (Fin 3) ℝ := L * D₃
    have hD₃_det : D₃.det = -1 := by
      dsimp [D₃]; simp [Matrix.det_diagonal, Fin.prod_univ_three]
    have hL₁_det : IsUnit L₁.det := by
      dsimp [L₁]; rw [Matrix.det_mul, hD₃_det]
      exact hL_det.mul (isUnit_iff_ne_zero.mpr (by norm_num))
    have hD₃_split : ∀ (x : Vec2) (s : ℝ),
        D₃.mulVec (splitVec3 x s) = splitVec3 x (-s) := by
      intro x s; ext k; fin_cases k <;> simp [D₃, splitVec3, Matrix.mulVec_diagonal]
    have hL₁_split : ∀ (x : Vec2) (s : ℝ),
        L₁.mulVec (splitVec3 x s) = L.mulVec (splitVec3 x (-s)) := by
      intro x s; dsimp [L₁]; rw [← Matrix.mulVec_mulVec, hD₃_split]
    have hL₁_e3 : L₁.mulVec ![0, 0, 1] = -(L.mulVec ![0, 0, 1]) := by
      have h1 : (![0, 0, (1 : ℝ)] : Vec3) = splitVec3 0 1 := by
        ext k; fin_cases k <;> rfl
      have h2 : splitVec3 0 (-1 : ℝ) = -splitVec3 0 1 := by
        ext k; fin_cases k <;> simp [splitVec3]
      rw [h1, hL₁_split, h2, Matrix.mulVec_neg]
    refine ⟨L₁, ρ_x, δ_s, C', fun x => -b x, ?_, ?_, ?_⟩
    · refine ⟨hL₁_det, hρ_pos, hδ_pos, hC'_nn, by norm_num, ?_, ?_, ?_, ?_, hnb_conv, ?_, ?_⟩
      · intro x hx s hs
        rw [hL₁_split]
        exact hbox_erg x hx (-s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
      · simp [hb0]
      · intro x hx
        rw [abs_neg]
        have hb := hab_bds x hx
        exact abs_le.mpr ⟨by linarith only [hb.1, hb.2.1], hb.2.2⟩
      · intro x hx y hy
        have hsub : -b y - -b x = -(b y - b x) := by ring
        rw [hsub, abs_neg]
        exact (hab_lip x hx y hy).2
      · intro x hx s hs hlt
        rw [hL₁_split]
        have hns : -s ∈ Ioo (-δ_s) δ_s := ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
        exact (hnotH_iff x hx (-s) hns).mp fun hmem =>
          not_le_of_gt (lt_neg.mpr hlt) ((hH_iff x hx (-s) hns).mp hmem).2
      · intro x hx
        rw [hL₁_split, neg_neg]
        exact (hab_fr x hx).2
    · intro j
      rw [hL₁_split, neg_zero]
      exact hdir_xy j
    · rw [hL₁_e3]
      have hneg : dirDeriv3 f₃ q₀ (-(L.mulVec ![0, 0, 1])) = -c_s := by
        dsimp [c_s]; unfold dirDeriv3
        simp only [Pi.neg_apply, Fin.sum_univ_three]; ring
      rw [hneg]
      exact neg_neg_of_pos hcs_pos

/-- Smooth `2D` implicit-function graph `s = w(y)` for `F_S(y, s) = 0` around `(0, 0)` when
`F_S 0 = 0`, `∂_0 F_S(0) = 0`, `c_s₁ = ∂_1 F_S(0) < 0`, and `0 ≤ F_S(y, v_S(y))` near `0`,
establishing `w 0 = 0`, `deriv w 0 = 0`, `v_S y ≤ w y`, and
`∂_0 ∂_0 F_S(0) = -c_s₁ * deriv (deriv w) 0`. -/
private lemma exists_smooth_implicit_graph_from_FS
    {U₂_f : Set Vec2} (hU₂f_open : IsOpen U₂_f) (h0_U₂f : (0 : Vec2) ∈ U₂_f)
    {F_S : Vec2 → ℝ} (hFS_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_S U₂_f)
    (hFS0 : F_S 0 = 0)
    (hd0_FS : pderiv2 0 F_S 0 = 0)
    (hcs₁_neg : pderiv2 1 F_S 0 < 0)
    {v_S : ℝ → ℝ} (hv_S_0 : v_S 0 = 0) (hv_S_ca : ContinuousAt v_S 0)
    (hFS_vS : ∀ᶠ y : ℝ in 𝓝 0, 0 ≤ F_S ![y, v_S y]) :
    ∃ (δ_w : ℝ) (w : ℝ → ℝ),
      0 < δ_w ∧
      ContDiffOn ℝ (⊤ : ℕ∞) w (Ioo (-δ_w) δ_w) ∧
      w 0 = 0 ∧
      deriv w 0 = 0 ∧
      (∀ y ∈ Ioo (-δ_w) δ_w, v_S y ≤ w y) ∧
      pderiv2 0 (pderiv2 0 F_S) 0 = -(pderiv2 1 F_S 0) * deriv (deriv w) 0 := by
  let c_s₁ : ℝ := pderiv2 1 F_S 0
  let pr01 : Vec3 →L[ℝ] Vec2 := ContinuousLinearMap.pi fun a : Fin 2 => coordCLM3 a.castSucc
  have hpr01_0 : pr01 0 = 0 := map_zero pr01
  let U_imp : Set Vec3 := pr01 ⁻¹' U₂_f
  have hU_imp_open : IsOpen U_imp := hU₂f_open.preimage pr01.continuous
  have h0_Uimp : (0 : Vec3) ∈ U_imp := by show pr01 0 ∈ U₂_f; rwa [hpr01_0]
  let Ψ_imp : Vec3 → Vec3 := fun z => ![z 0, F_S (pr01 z), z 2]
  have hΨ_imp_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_imp z i) U_imp := by
    intro i; fin_cases i
    · exact (coordCLM3 0).contDiff.contDiffOn
    · exact hFS_cd.comp pr01.contDiff.contDiffOn (fun _ hz => hz)
    · exact (coordCLM3 2).contDiff.contDiffOn
  have hΨ_imp_0 : Ψ_imp 0 = 0 := by
    ext i; fin_cases i <;> simp [Ψ_imp, hpr01_0, hFS0]
  have hFS_d0 : DifferentiableAt ℝ F_S 0 :=
    ((hFS_cd.contDiffAt (hU₂f_open.mem_nhds h0_U₂f)).of_le (by simp)).differentiableAt one_ne_zero
  have hdet_imp : IsUnit (jacMatrix3 Ψ_imp 0).det := by
    have hp0 : ∀ a : Fin 3, pderiv3 a (fun z : Vec3 => z 0) 0 = if a = 0 then 1 else 0 := by
      intro a; unfold pderiv3; change fderiv ℝ (coordCLM3 0) 0 (basisVec3 a) = _
      rw [(coordCLM3 0).fderiv]; fin_cases a <;> simp [coordCLM3, basisVec3]
    have hp2 : ∀ a : Fin 3, pderiv3 a (fun z : Vec3 => z 2) 0 = if a = 2 then 1 else 0 := by
      intro a; unfold pderiv3; change fderiv ℝ (coordCLM3 2) 0 (basisVec3 a) = _
      rw [(coordCLM3 2).fderiv]; fin_cases a <;> simp [coordCLM3, basisVec3]
    have hp1 : ∀ a : Fin 3,
        pderiv3 a (fun z : Vec3 => F_S (pr01 z)) 0 = if a = 1 then c_s₁ else 0 := by
      intro a
      have hFS_d : DifferentiableAt ℝ F_S (pr01 0) := by rwa [hpr01_0]
      have hcomp : HasFDerivAt (F_S ∘ pr01) ((fderiv ℝ F_S (pr01 0)).comp pr01) 0 :=
        hFS_d.hasFDerivAt.comp 0 pr01.hasFDerivAt
      unfold pderiv3
      change fderiv ℝ (F_S ∘ pr01) 0 (basisVec3 a) = _
      rw [hcomp.fderiv, hpr01_0, ContinuousLinearMap.comp_apply]
      fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · have hb : pr01 (basisVec3 0) = basisVec2 0 := by ext b; fin_cases b <;> rfl
        rw [hb]; simpa [pderiv2] using hd0_FS
      · have hb : pr01 (basisVec3 1) = basisVec2 1 := by ext b; fin_cases b <;> rfl
        rw [hb]; rfl
      · have hb : pr01 (basisVec3 2) = 0 := by ext b; fin_cases b <;> rfl
        rw [hb, map_zero]; simp
    have hdet_eq : (jacMatrix3 Ψ_imp 0).det = c_s₁ := by
      rw [Matrix.det_fin_three]
      unfold jacMatrix3
      simp [Ψ_imp, hp0, hp1, hp2]
    rw [hdet_eq]
    exact isUnit_iff_ne_zero.mpr (ne_of_lt hcs₁_neg)
  obtain ⟨V_z, V_q, Ψ_inv, hVz_open, h0_Vz, hVz_sub, hVq_open, hΨ0_Vq,
    _, hmaps_inv, hleft, hright, _, hinv_cd⟩ :=
    exists_smooth_local_diffeo3 hU_imp_open hΨ_imp_cd h0_Uimp hdet_imp
  have h0_Vq : (0 : Vec3) ∈ V_q := by rwa [hΨ_imp_0] at hΨ0_Vq
  have hΨ_inv_0 : Ψ_inv 0 = 0 := by
    have h1 := hleft 0 h0_Vz
    rwa [hΨ_imp_0] at h1
  let embY : ℝ →L[ℝ] Vec3 := (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec3 0)
  have hembY_0 : embY 0 = 0 := map_zero embY
  let I_q : Set ℝ := embY ⁻¹' V_q
  have hIq_open : IsOpen I_q := hVq_open.preimage embY.continuous
  have h0_Iq : (0 : ℝ) ∈ I_q := by show embY 0 ∈ V_q; rwa [hembY_0]
  let w : ℝ → ℝ := fun y => Ψ_inv (embY y) 1
  have hw_cd_Iq : ContDiffOn ℝ (⊤ : ℕ∞) w I_q :=
    (hinv_cd 1).comp embY.contDiff.contDiffOn (fun _ hy => hy)
  have hw0 : w 0 = 0 := by dsimp [w]; rw [hembY_0, hΨ_inv_0]; rfl
  have hw_imp : ∀ y ∈ I_q, (![y, w y] : Vec2) ∈ U₂_f ∧ F_S ![y, w y] = 0 := by
    intro y hy
    have hr := hright (embY y) hy
    have hr0 : Ψ_inv (embY y) 0 = y := by
      have h0 := congr_fun hr 0
      simpa [Ψ_imp, embY, basisVec3] using h0
    have hpr_eq : pr01 (Ψ_inv (embY y)) = ![y, w y] := by
      ext b; fin_cases b
      · simpa [pr01, coordCLM3] using hr0
      · rfl
    have hz_Uimp : Ψ_inv (embY y) ∈ U_imp := hVz_sub (hmaps_inv hy)
    have hmem : (![y, w y] : Vec2) ∈ U₂_f := by
      rw [← hpr_eq]; exact hz_Uimp
    have hr1 : F_S ![y, w y] = 0 := by
      have h1 := congr_fun hr 1
      rw [← hpr_eq]
      simpa [Ψ_imp, embY, basisVec3] using h1
    exact ⟨hmem, hr1⟩
  -- Local monotonicity `∂_1 F_S < 0` on `(-r_m, r_m)² ⊆ U₂_f`
  have hp1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv2 1 F_S) U₂_f :=
    contDiffOn_pderiv2_top 1 hU₂f_open hFS_cd
  have hp0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv2 0 F_S) U₂_f :=
    contDiffOn_pderiv2_top 0 hU₂f_open hFS_cd
  let U_neg : Set Vec2 := {p ∈ U₂_f | pderiv2 1 F_S p < 0}
  have hU_neg_open : IsOpen U_neg :=
    hp1_cd.continuousOn.isOpen_inter_preimage hU₂f_open (isOpen_lt continuous_id continuous_const)
  have h0_Uneg : (0 : Vec2) ∈ U_neg := ⟨h0_U₂f, hcs₁_neg⟩
  obtain ⟨r_m, hr_m_pos, hball_Uneg⟩ := Metric.isOpen_iff.mp hU_neg_open 0 h0_Uneg
  have hbox_Uneg : ∀ y ∈ Ioo (-r_m) r_m, ∀ s ∈ Ioo (-r_m) r_m,
      (![y, s] : Vec2) ∈ U₂_f ∧ pderiv2 1 F_S ![y, s] < 0 := by
    intro y hy s hs
    apply hball_Uneg
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_m_pos]
    intro a; fin_cases a
    · simpa [Real.norm_eq_abs] using abs_lt.mpr hy
    · simpa [Real.norm_eq_abs] using abs_lt.mpr hs
  -- Shrink `δ_w > 0` so `Ioo (-δ_w) δ_w ⊆ I_q` and `y, w y, v_S y ∈ Ioo (-r_m) r_m`
  have hw_ca : ContinuousAt w 0 :=
    hw_cd_Iq.continuousOn.continuousAt (hIq_open.mem_nhds h0_Iq)
  have hev_all : ∀ᶠ y : ℝ in 𝓝 0,
      y ∈ I_q ∧ y ∈ Ioo (-r_m) r_m ∧ w y ∈ Ioo (-r_m) r_m ∧
      v_S y ∈ Ioo (-r_m) r_m ∧ 0 ≤ F_S ![y, v_S y] := by
    have h1 : I_q ∈ 𝓝 (0 : ℝ) := hIq_open.mem_nhds h0_Iq
    have h2 : Ioo (-r_m) r_m ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr_m_pos, hr_m_pos⟩
    have h3 : w ⁻¹' Ioo (-r_m) r_m ∈ 𝓝 (0 : ℝ) := by
      refine hw_ca.preimage_mem_nhds ?_
      rw [hw0]; exact h2
    have h4 : v_S ⁻¹' Ioo (-r_m) r_m ∈ 𝓝 (0 : ℝ) := by
      refine hv_S_ca.preimage_mem_nhds ?_
      rw [hv_S_0]; exact h2
    filter_upwards [h1, h2, h3, h4, hFS_vS] with y hy1 hy2 hy3 hy4 hy5
    exact ⟨hy1, hy2, hy3, hy4, hy5⟩
  obtain ⟨δ_w, hδ_w_pos, hδ_w_ball⟩ := Metric.eventually_nhds_iff.mp hev_all
  have hIoo_props : ∀ y ∈ Ioo (-δ_w) δ_w,
      y ∈ I_q ∧ y ∈ Ioo (-r_m) r_m ∧ w y ∈ Ioo (-r_m) r_m ∧
      v_S y ∈ Ioo (-r_m) r_m ∧ 0 ≤ F_S ![y, v_S y] := by
    intro y hy
    apply hδ_w_ball
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr hy
  have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioo (-δ_w) δ_w) :=
    hw_cd_Iq.mono fun y hy => (hIoo_props y hy).1
  have hv_le_w : ∀ y ∈ Ioo (-δ_w) δ_w, v_S y ≤ w y := by
    intro y hy
    obtain ⟨hy_Iq, hy_rm, hwy_rm, hvSy_rm, hFS_nn⟩ := hIoo_props y hy
    by_contra hnot
    push Not at hnot
    have hseg_hd : ∀ s ∈ Icc (w y) (v_S y),
        HasDerivAt (fun r => F_S ![y, r]) (pderiv2 1 F_S ![y, s]) s := by
      intro s hs
      have hs_rm : s ∈ Ioo (-r_m) r_m :=
        ⟨lt_of_lt_of_le hwy_rm.1 hs.1, lt_of_le_of_lt hs.2 hvSy_rm.2⟩
      have hd_FS : DifferentiableAt ℝ F_S ![y, s] :=
        ((hFS_cd.contDiffAt (hU₂f_open.mem_nhds (hbox_Uneg y hy_rm s hs_rm).1)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hcurve : ∀ a : Fin 2, HasDerivAt (fun r => (![y, r] : Vec2) a) (basisVec2 1 a) s := by
        intro a; fin_cases a
        · simpa [basisVec2] using hasDerivAt_const s y
        · simpa [basisVec2] using hasDerivAt_id' s
      refine (hasDerivAt_comp_vec2 hd_FS hcurve).congr_deriv ?_
      simp [basisVec2]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun r => F_S ![y, r]) (fun r => pderiv2 1 F_S ![y, r]) hnot
      (fun s hs => (hseg_hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => hseg_hd s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
    have hξ_rm : ξ ∈ Ioo (-r_m) r_m :=
      ⟨lt_trans hwy_rm.1 hξ.1, lt_trans hξ.2 hvSy_rm.2⟩
    have hp1_neg : pderiv2 1 F_S ![y, ξ] < 0 := (hbox_Uneg y hy_rm ξ hξ_rm).2
    rw [(hw_imp y hy_Iq).2, sub_zero] at hslope
    have hquot_nn : 0 ≤ F_S ![y, v_S y] / (v_S y - w y) :=
      div_nonneg hFS_nn (le_of_lt (sub_pos.mpr hnot))
    linarith only [hp1_neg, hslope, hquot_nn]
  -- First and second derivatives of `F_S ![y, w y] = 0` at `y = 0`
  have h0_Ioo_w : (0 : ℝ) ∈ Ioo (-δ_w) δ_w := ⟨neg_lt_zero.mpr hδ_w_pos, hδ_w_pos⟩
  have hdw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv w) (Ioo (-δ_w) δ_w) :=
    hw_cd.deriv_of_isOpen isOpen_Ioo (by simp)
  let γ_w : ℝ → Vec2 := fun y => ![y, w y]
  have hγ_w0 : γ_w 0 = 0 := by ext a; fin_cases a <;> simp [γ_w, hw0]
  have hγ_w_hd : ∀ y ∈ Ioo (-δ_w) δ_w, ∀ a : Fin 2,
      HasDerivAt (fun r => γ_w r a) ((![1, deriv w y] : Vec2) a) y := by
    intro y hy a; fin_cases a
    · simpa [γ_w] using hasDerivAt_id' y
    · simpa [γ_w] using
        (((hw_cd.contDiffAt (isOpen_Ioo.mem_nhds hy)).of_le
          (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have hfirst_zero : ∀ y ∈ Ioo (-δ_w) δ_w,
      pderiv2 0 F_S (γ_w y) + deriv w y * pderiv2 1 F_S (γ_w y) = 0 := by
    intro y hy
    have hy_Iq := (hIoo_props y hy).1
    have hd_FS : DifferentiableAt ℝ F_S (γ_w y) :=
      ((hFS_cd.contDiffAt (hU₂f_open.mem_nhds (hw_imp y hy_Iq).1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc : HasDerivAt (fun r => F_S (γ_w r))
        (pderiv2 0 F_S (γ_w y) + deriv w y * pderiv2 1 F_S (γ_w y)) y :=
      (hasDerivAt_comp_vec2 hd_FS (hγ_w_hd y hy)).congr_deriv (by simp [Fin.sum_univ_two])
    have hev_zero : (fun r => F_S (γ_w r)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with r hr
      exact (hw_imp r (hIoo_props r hr).1).2
    exact (hc.congr_of_eventuallyEq hev_zero.symm).unique (hasDerivAt_const y 0)
  have hdw0 : deriv w 0 = 0 := by
    have h0 := hfirst_zero 0 h0_Ioo_w
    rw [hγ_w0, hd0_FS, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right (ne_of_lt hcs₁_neg)
  have hsecond_zero : pderiv2 0 (pderiv2 0 F_S) 0 = -c_s₁ * deriv (deriv w) 0 := by
    have hp0_d : DifferentiableAt ℝ (pderiv2 0 F_S) (γ_w 0) := by
      rw [hγ_w0]
      exact ((hp0_cd.contDiffAt (hU₂f_open.mem_nhds h0_U₂f)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp1_d : DifferentiableAt ℝ (pderiv2 1 F_S) (γ_w 0) := by
      rw [hγ_w0]
      exact ((hp1_cd.contDiffAt (hU₂f_open.mem_nhds h0_U₂f)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_p0 : HasDerivAt (fun r => pderiv2 0 F_S (γ_w r))
        (pderiv2 0 (pderiv2 0 F_S) 0) 0 := by
      refine (hasDerivAt_comp_vec2 hp0_d (hγ_w_hd 0 h0_Ioo_w)).congr_deriv ?_
      rw [hγ_w0, hdw0]; simp [Fin.sum_univ_two]
    have hd_p1 : HasDerivAt (fun r => pderiv2 1 F_S (γ_w r))
        (pderiv2 0 (pderiv2 1 F_S) 0) 0 := by
      refine (hasDerivAt_comp_vec2 hp1_d (hγ_w_hd 0 h0_Ioo_w)).congr_deriv ?_
      rw [hγ_w0, hdw0]; simp [Fin.sum_univ_two]
    have hd_dw : HasDerivAt (deriv w) (deriv (deriv w) 0) 0 :=
      (((hdw_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_Ioo_w)).of_le
        (by simp)).differentiableAt one_ne_zero).hasDerivAt
    have hd_sum : HasDerivAt
        (fun r => pderiv2 0 F_S (γ_w r) + deriv w r * pderiv2 1 F_S (γ_w r))
        (pderiv2 0 (pderiv2 0 F_S) 0 + deriv (deriv w) 0 * c_s₁) 0 := by
      refine (hd_p0.add (hd_dw.mul hd_p1)).congr_deriv ?_
      rw [hγ_w0, hdw0]; dsimp [c_s₁]; ring
    have hev_zero :
        (fun r => pderiv2 0 F_S (γ_w r) + deriv w r * pderiv2 1 F_S (γ_w r)) =ᶠ[𝓝 0]
          fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo_w] with r hr
      exact hfirst_zero r hr
    have h0 := (hd_sum.congr_of_eventuallyEq hev_zero.symm).unique (hasDerivAt_const 0 0)
    linarith only [h0]
  exact ⟨δ_w, w, hδ_w_pos, hw_cd, hw0, hdw0, hv_le_w, hsecond_zero⟩

/-- **Radu Lemma 4.7** (`arXiv:2609.23872v3`, pages 42–43):
if `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`) and `extNormalCone3 H q₀` is a `1`-dimensional line
(`IsLineCone3 (extNormalCone3 H q₀)`) at `q₀ ∈ frontier H ∩ S.openErgoregion3`, then `H` admits no
smooth strictly `T`-null-convex supporting hypersurface at `q₀`
(`¬ HasStrictTNullConvexSupportAt4 S H q₀`). -/
theorem no_strict_T_null_convex_support_of_isLineCone4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    (hline : IsLineCone3 (extNormalCone3 H q₀)) :
    ¬ HasStrictTNullConvexSupportAt4 S H q₀ := by
  rintro ⟨V_f, f₃, hVf_open, hq₀_Vf, _, hf₃_cd, hf₃_q₀, hf₃_H, hgrad_ne, hf₃_null_neg⟩
  have hfr_sub_H : frontier H ⊆ H := hfam.H_compact.isClosed.frontier_subset
  let h : Sym2Field3 := quotientMetric3 S
  have hh_cd_Ω : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm_erg : ∀ q ∈ S.openErgoregion3, (h q).IsSymm :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S hq).symm
  have hh_det_erg : ∀ q ∈ S.openErgoregion3, IsUnit (h q).det :=
    fun q hq => isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq).det_neg)
  -- 1. Orient the pinched line-cone box so `c_s₁ = df₃(q₀)(L₁ (0, 0, 1)) < 0`
  obtain ⟨L₁, ρ_x, δ_s, C', v₁, hbox₁, hdir_xy, hcs₁_neg⟩ :=
    exists_oriented_oneSidedBox_of_isLineCone_and_support4 hε₀ hfam hq₀ hline
      hVf_open hq₀_Vf hf₃_cd hf₃_q₀ hf₃_H hgrad_ne
  let c_s₁ : ℝ := dirDeriv3 f₃ q₀ (L₁.mulVec ![0, 0, 1])
  -- 2. Apply Lemma 4.6 (`one_sided_graph_optical_flow_chart_and_convexity4`)
  obtain ⟨U_fl, Z₃_tilde, ρ_tilde, R₂, α_y, α_s, δ_ϕ, r_y, r_s, r_conv,
    Ψ_flow, Ψ_flow_inv, v_S, ρ_sq, β_fl, q_opt,
    hU_fl_open, hq0_Ufl, hU_fl_erg, hZ₃_cd_Ufl, hρ_tilde_cd_Ufl, hρ_tilde_props,
    _, hδ_ϕ_pos, hr_y_pos, hr_s_pos, hr_conv_pos, _, _, hr_conv_sub_U₂,
    _, hv_S_0, _, hv_S_lip, _,
    hΨ_cd_Bz, hΨ_inv_cd, hmaps_Bz_Ufl, hmaps_Ufl_Bz, hleft_fl, hright_fl, hdet_Bz,
    hΨ_flow_0, hΨ_inv_q0, hΨ_flow_p0,
    hjac_0_col1, hjac_0_col2, horth_col1, horth_col2,
    _, hBz_graph, _, hcov334_on_le,
    hρ_sq_cd, hρ_sq_pos, hβ_fl_cd, hβ_fl_00, hβ_fl_10,
    hq_opt_cd, hq_opt_symm, hq_opt_det, hq_opt_posDef,
    hmetric_chr_beta_on_le, hconv_geod⟩ :=
    one_sided_graph_optical_flow_chart_and_convexity4 hε₀ hfam hq₀ hbox₁
  let B_z : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
  let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
  have hBz_open : IsOpen B_z :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2)))
  have h0_Bz : (0 : Vec3) ∈ B_z :=
    ⟨⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩,
     ⟨neg_lt_zero.mpr hr_y_pos, hr_y_pos⟩,
     ⟨neg_lt_zero.mpr hr_s_pos, hr_s_pos⟩⟩
  have hU₂_open : IsOpen U₂ :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have h0_U₂ : (0 : Vec2) ∈ U₂ :=
    ⟨⟨neg_lt_zero.mpr hr_y_pos, hr_y_pos⟩, ⟨neg_lt_zero.mpr hr_s_pos, hr_s_pos⟩⟩
  -- 3. Evaluate `f₃` along the `Z₃_tilde`-trajectory `ψ_0 ϕ = Ψ_flow ![ϕ, 0, 0] ∈ frontier H ⊆ H`
  let embPhi : ℝ →L[ℝ] Vec3 := (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec3 0)
  have hembPhi_0 : embPhi 0 = 0 := map_zero embPhi
  have hembPhi_Bz : ∀ ϕ ∈ Ioo (-δ_ϕ) δ_ϕ, embPhi ϕ ∈ B_z := fun ϕ hϕ => by
    refine ⟨?_, ?_, ?_⟩
    · simpa [embPhi, basisVec3] using hϕ
    · simpa [embPhi, basisVec3] using (show (0 : ℝ) ∈ Ioo (-r_y) r_y from
        ⟨neg_lt_zero.mpr hr_y_pos, hr_y_pos⟩)
    · simpa [embPhi, basisVec3] using (show (0 : ℝ) ∈ Ioo (-r_s) r_s from
        ⟨neg_lt_zero.mpr hr_s_pos, hr_s_pos⟩)
  let ψ_0 : ℝ → Vec3 := fun ϕ => Ψ_flow (embPhi ϕ)
  let dψ_0 : ℝ → Vec3 := fun ϕ => Z₃_tilde (ψ_0 ϕ)
  have hψ_0_at0 : ψ_0 0 = q₀ := by dsimp [ψ_0]; rw [hembPhi_0, hΨ_flow_0]
  have hψ_0_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun ϕ => ψ_0 ϕ i) (Ioo (-δ_ϕ) δ_ϕ) :=
    fun i => (hΨ_cd_Bz i).comp embPhi.contDiff.contDiffOn hembPhi_Bz
  have hdψ_0_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun ϕ => dψ_0 ϕ i) (Ioo (-δ_ϕ) δ_ϕ) :=
    fun i => (hZ₃_cd_Ufl i).comp (contDiffOn_pi.mpr hψ_0_cd)
      (fun ϕ hϕ => hmaps_Bz_Ufl (hembPhi_Bz ϕ hϕ))
  have hψ_0_hd : ∀ ϕ ∈ Ioo (-δ_ϕ) δ_ϕ, ∀ i : Fin 3,
      HasDerivAt (fun r => ψ_0 r i) (dψ_0 ϕ i) ϕ := by
    intro ϕ hϕ i
    have hΨ_d : DifferentiableAt ℝ (fun z => Ψ_flow z i) (embPhi ϕ) :=
      (((hΨ_cd_Bz i).contDiffAt (hBz_open.mem_nhds (hembPhi_Bz ϕ hϕ))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hcurve : ∀ k : Fin 3, HasDerivAt (fun r => embPhi r k) (basisVec3 0 k) ϕ := by
      intro k; fin_cases k
      · simpa [embPhi, basisVec3] using hasDerivAt_id' ϕ
      · simpa [embPhi, basisVec3] using hasDerivAt_const ϕ (0 : ℝ)
      · simpa [embPhi, basisVec3] using hasDerivAt_const ϕ (0 : ℝ)
    refine (hasDerivAt_comp_vec3 hΨ_d hcurve).congr_deriv ?_
    have hdd : dirDeriv3 (fun z => Ψ_flow z i) (embPhi ϕ) (basisVec3 0) =
        pderiv3 0 (fun z => Ψ_flow z i) (embPhi ϕ) := by
      unfold dirDeriv3 basisVec3; simp [ite_mul]
    rw [hdd, hΨ_flow_p0 (embPhi ϕ) (hembPhi_Bz ϕ hϕ) i]
  let aψ_0 : Vec3 := fun i => deriv (fun r => dψ_0 r i) 0
  have hdψ_0_hd : ∀ i : Fin 3, HasDerivAt (fun r => dψ_0 r i) (aψ_0 i) 0 := fun i =>
    (((hdψ_0_cd i).contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩)).of_le
      (by simp)).differentiableAt one_ne_zero |>.hasDerivAt
  have hψ_0_H : ∀ ϕ ∈ Ioo (-δ_ϕ) δ_ϕ, ψ_0 ϕ ∈ H := fun ϕ hϕ =>
    hfr_sub_H (hBz_graph (embPhi ϕ) (hembPhi_Bz ϕ hϕ) (by
      simp [embPhi, basisVec3, hv_S_0]))
  let I_ϕ : Set ℝ := {ϕ ∈ Ioo (-δ_ϕ) δ_ϕ | ψ_0 ϕ ∈ V_f}
  have hI_ϕ_open : IsOpen I_ϕ :=
    (continuousOn_pi.mpr fun i => (hψ_0_cd i).continuousOn).isOpen_inter_preimage
      isOpen_Ioo hVf_open
  have h0_Iϕ : (0 : ℝ) ∈ I_ϕ :=
    ⟨⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩, by rw [hψ_0_at0]; exact hq₀_Vf⟩
  let g_ϕ : ℝ → ℝ := fun r => f₃ (ψ_0 r)
  have hg_ϕ_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_ϕ I_ϕ :=
    hf₃_cd.comp ((contDiffOn_pi.mpr hψ_0_cd).mono inter_subset_left) (fun _ hϕ => hϕ.2)
  have hdg_ϕ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv g_ϕ) I_ϕ :=
    hg_ϕ_cd.deriv_of_isOpen hI_ϕ_open (by simp)
  have hddg_ϕ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv g_ϕ)) I_ϕ :=
    hdg_ϕ_cd.deriv_of_isOpen hI_ϕ_open (by simp)
  obtain ⟨r_ϕ, hr_ϕ_pos, hball_Iϕ⟩ := Metric.isOpen_iff.mp hI_ϕ_open 0 h0_Iϕ
  let δ_ϕ1 : ℝ := r_ϕ / 2
  have hδ_ϕ1_pos : 0 < δ_ϕ1 := half_pos hr_ϕ_pos
  have hIcc_Iϕ : Icc (-δ_ϕ1) δ_ϕ1 ⊆ I_ϕ := fun ϕ hϕ => by
    apply hball_Iϕ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have habs : |ϕ| ≤ δ_ϕ1 := abs_le.mpr hϕ
    dsimp [δ_ϕ1] at habs
    linarith only [habs, hr_ϕ_pos]
  obtain ⟨hdg0, hZZf_nn⟩ := deriv2_nonneg_of_interior_min
    (a := -δ_ϕ1) (b := δ_ϕ1) (s₀ := 0)
    (f := g_ϕ) (df := deriv g_ϕ) (ddf := deriv (deriv g_ϕ))
    ⟨neg_lt_zero.mpr hδ_ϕ1_pos, hδ_ϕ1_pos⟩
    (fun ϕ hϕ => by
      have hϕ' := hIcc_Iϕ hϕ
      dsimp [g_ϕ]; rw [hψ_0_at0, hf₃_q₀]
      exact hf₃_H (ψ_0 ϕ) ⟨hϕ'.2, hψ_0_H ϕ hϕ'.1⟩)
    (fun ϕ hϕ =>
      (((hg_ϕ_cd.contDiffAt (hI_ϕ_open.mem_nhds (hIcc_Iϕ hϕ))).of_le
        (by simp)).differentiableAt one_ne_zero).hasDerivAt)
    (fun ϕ hϕ =>
      (((hdg_ϕ_cd.contDiffAt (hI_ϕ_open.mem_nhds (hIcc_Iϕ hϕ))).of_le
        (by simp)).differentiableAt one_ne_zero).hasDerivAt)
    (hddg_ϕ_cd.continuousOn.continuousAt (hI_ϕ_open.mem_nhds h0_Iϕ))
  have hf₃_d0 : DifferentiableAt ℝ f₃ q₀ :=
    ((hf₃_cd.contDiffAt (hVf_open.mem_nhds hq₀_Vf)).of_le (by simp)).differentiableAt one_ne_zero
  have hZf0 : dirDeriv3 f₃ q₀ (Z₃_tilde q₀) = 0 := by
    have hf_ψ0 : DifferentiableAt ℝ f₃ (ψ_0 0) := by rwa [hψ_0_at0]
    have hc := hasDerivAt_comp_vec3 hf_ψ0
      (hψ_0_hd 0 ⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩)
    dsimp [dψ_0] at hc
    rw [hψ_0_at0] at hc
    rw [← hc.deriv]
    exact hdg0
  -- 4. Directional derivatives of `f₃` along `V_y` and `V_s`
  let V_y : Vec3 := (jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0]
  let V_s : Vec3 := (jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1]
  have hdir_Vy : dirDeriv3 f₃ q₀ V_y = 0 := by
    dsimp [V_y]; rw [hjac_0_col1]
    let x_y : Vec2 := R₂.mulVec ![0, 1]
    have hx_split : splitVec3 x_y 0 =
        x_y 0 • splitVec3 (basisVec2 0) 0 + x_y 1 • splitVec3 (basisVec2 1) 0 := by
      ext k; fin_cases k <;> simp [splitVec3, basisVec2]
    have hmul_split : L₁.mulVec (splitVec3 x_y 0) =
        x_y 0 • L₁.mulVec (splitVec3 (basisVec2 0) 0) +
        x_y 1 • L₁.mulVec (splitVec3 (basisVec2 1) 0) := by
      change L₁.mulVec (splitVec3 (R₂.mulVec ![0, 1]) 0) = _
      change L₁.mulVec (splitVec3 x_y 0) = _
      rw [hx_split, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    change dirDeriv3 f₃ q₀ (L₁.mulVec (splitVec3 x_y 0) + α_y • Z₃_tilde q₀) = 0
    rw [hmul_split]
    have hlin : dirDeriv3 f₃ q₀
        (x_y 0 • L₁.mulVec (splitVec3 (basisVec2 0) 0) +
         x_y 1 • L₁.mulVec (splitVec3 (basisVec2 1) 0) +
         α_y • Z₃_tilde q₀) =
        x_y 0 * dirDeriv3 f₃ q₀ (L₁.mulVec (splitVec3 (basisVec2 0) 0)) +
        x_y 1 * dirDeriv3 f₃ q₀ (L₁.mulVec (splitVec3 (basisVec2 1) 0)) +
        α_y * dirDeriv3 f₃ q₀ (Z₃_tilde q₀) := by
      unfold dirDeriv3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, hdir_xy 0, hdir_xy 1, hZf0]; ring
  have hdir_Vs : dirDeriv3 f₃ q₀ V_s = c_s₁ := by
    dsimp [V_s]; rw [hjac_0_col2]
    have hlin : dirDeriv3 f₃ q₀ (L₁.mulVec ![0, 0, 1] + α_s • Z₃_tilde q₀) =
        c_s₁ + α_s * dirDeriv3 f₃ q₀ (Z₃_tilde q₀) := by
      dsimp [c_s₁]; unfold dirDeriv3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, hZf0]; ring
  -- 5. Slice restriction `F_S`, invariant modification `f_inv`, and `2 × 2` Gram-Schmidt `(E, σ)`
  let pr2 : Fin 2 → (Vec2 →L[ℝ] ℝ) := fun a => ContinuousLinearMap.proj a
  let embYS : Vec2 →L[ℝ] Vec3 :=
    (pr2 0).smulRight (basisVec3 1) + (pr2 1).smulRight (basisVec3 2)
  have hembYS_apply : ∀ p : Vec2, embYS p = ![0, p 0, p 1] := by
    intro p; ext i; fin_cases i <;> simp [embYS, pr2, basisVec3]
  have hembYS_0 : embYS 0 = 0 := map_zero embYS
  have hembYS_Bz : MapsTo embYS U₂ B_z := fun p hp => by
    rw [hembYS_apply]
    exact ⟨⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩, hp.1, hp.2⟩
  let U₂_f : Set Vec2 := {p ∈ U₂ | Ψ_flow (embYS p) ∈ V_f}
  have hU₂f_open : IsOpen U₂_f :=
    ((continuousOn_pi.mpr fun i => (hΨ_cd_Bz i).continuousOn).comp
      embYS.continuous.continuousOn hembYS_Bz).isOpen_inter_preimage hU₂_open hVf_open
  have h0_U₂f : (0 : Vec2) ∈ U₂_f :=
    ⟨h0_U₂, by rw [hembYS_0, hΨ_flow_0]; exact hq₀_Vf⟩
  let F_S : Vec2 → ℝ := fun p => f₃ (Ψ_flow (embYS p))
  have hFS_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_S U₂_f :=
    hf₃_cd.comp
      (((contDiffOn_pi.mpr hΨ_cd_Bz).comp embYS.contDiff.contDiffOn hembYS_Bz).mono
        inter_subset_left)
      (fun _ hp => hp.2)
  have hFS0 : F_S 0 = 0 := by dsimp [F_S]; rw [hembYS_0, hΨ_flow_0, hf₃_q₀]
  have hΨ_d0 : DifferentiableAt ℝ Ψ_flow 0 :=
    differentiableAt_pi.mpr fun i =>
      (((hΨ_cd_Bz i).contDiffAt (hBz_open.mem_nhds h0_Bz)).of_le
        (by simp)).differentiableAt one_ne_zero
  have hfd_Ψ0 : ∀ v : Vec3, fderiv ℝ Ψ_flow 0 v = (jacMatrix3 Ψ_flow 0).mulVec v := by
    intro v; ext i
    have hci : HasFDerivAt (fun w => Ψ_flow w i) ((coordCLM3 i).comp (fderiv ℝ Ψ_flow 0)) 0 :=
      (coordCLM3 i).hasFDerivAt.comp 0 hΨ_d0.hasFDerivAt
    have hp : ∀ k : Fin 3, jacMatrix3 Ψ_flow 0 i k = (fderiv ℝ Ψ_flow 0 (basisVec3 k)) i := by
      intro k; unfold jacMatrix3 pderiv3; simp only [Matrix.of_apply]; rw [hci.fderiv]; rfl
    conv_lhs => rw [vec3_eq_sum_basisVec3 v]
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ← hp, mul_comm]
  have hd_FS_at0 : ∀ a : Fin 2,
      pderiv2 a F_S 0 = dirDeriv3 f₃ q₀ ((jacMatrix3 Ψ_flow 0).mulVec (embYS (basisVec2 a))) := by
    intro a
    have hΨ_e0 : DifferentiableAt ℝ Ψ_flow (embYS 0) := by rwa [hembYS_0]
    have hf_Ψe0 : DifferentiableAt ℝ f₃ (Ψ_flow (embYS 0)) := by rwa [hembYS_0, hΨ_flow_0]
    have hc : HasFDerivAt F_S
        ((fderiv ℝ f₃ (Ψ_flow (embYS 0))).comp ((fderiv ℝ Ψ_flow (embYS 0)).comp embYS)) 0 :=
      hf_Ψe0.hasFDerivAt.comp 0 (hΨ_e0.hasFDerivAt.comp 0 embYS.hasFDerivAt)
    unfold pderiv2
    rw [hc.fderiv, hembYS_0, hΨ_flow_0, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hfd_Ψ0, fderiv_apply_eq_sum_pderiv3]
    rfl
  have hd0_FS : pderiv2 0 F_S 0 = 0 := by
    rw [hd_FS_at0 0, hembYS_apply]; simpa [basisVec2, V_y] using hdir_Vy
  have hd1_FS : pderiv2 1 F_S 0 = c_s₁ := by
    rw [hd_FS_at0 1, hembYS_apply]; simpa [basisVec2, V_s] using hdir_Vs
  let L_ys : Vec3 →L[ℝ] Vec2 := ContinuousLinearMap.pi fun a : Fin 2 => coordCLM3 a.succ
  have hys_eq : ∀ z : Vec3, projYS3 z = L_ys z := fun z => by ext a; fin_cases a <;> rfl
  let B_zf : Set Vec3 := {z ∈ B_z | L_ys z ∈ U₂_f}
  have hBzf_open : IsOpen B_zf :=
    L_ys.continuous.continuousOn.isOpen_inter_preimage hBz_open hU₂f_open
  have h0_Bzf : (0 : Vec3) ∈ B_zf := ⟨h0_Bz, by rw [map_zero]; exact h0_U₂f⟩
  let F_inv : Vec3 → ℝ := fun z => F_S (projYS3 z)
  have hFinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_inv B_zf := by
    have hfn : F_inv = F_S ∘ L_ys := by ext z; dsimp [F_inv]; rw [hys_eq]
    rw [hfn]
    exact hFS_cd.comp L_ys.contDiff.contDiffOn (fun _ hz => hz.2)
  let U_fl_f : Set Vec3 := {q ∈ U_fl | Ψ_flow_inv q ∈ B_zf}
  have hUflf_open : IsOpen U_fl_f :=
    (continuousOn_pi.mpr fun i => (hΨ_inv_cd i).continuousOn).isOpen_inter_preimage
      hU_fl_open hBzf_open
  have hq0_Uflf : q₀ ∈ U_fl_f := ⟨hq0_Ufl, by rw [hΨ_inv_q0]; exact h0_Bzf⟩
  let f_inv : Vec3 → ℝ := fun q => F_inv (Ψ_flow_inv q)
  have hfinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_inv U_fl_f :=
    hFinv_cd.comp ((contDiffOn_pi.mpr hΨ_inv_cd).mono inter_subset_left) (fun _ hq => hq.2)
  have hfinv_Z : ∀ᶠ q in 𝓝 q₀, dirDeriv3 f_inv q (Z₃_tilde q) = 0 := by
    filter_upwards [hUflf_open.mem_nhds hq0_Uflf] with q hq
    let z : Vec3 := Ψ_flow_inv q
    have hz_Bzf : z ∈ B_zf := hq.2
    have hΨz : Ψ_flow z = q := hright_fl q hq.1
    let γ_τ : ℝ → Vec3 := fun τ => Ψ_flow (z + τ • basisVec3 0)
    have hγ_τ0 : γ_τ 0 = q := by
      dsimp [γ_τ]; rw [zero_smul ℝ (basisVec3 0), add_zero, hΨz]
    have hγ_τ_hd : ∀ i : Fin 3, HasDerivAt (fun τ => γ_τ τ i) (Z₃_tilde q i) 0 := by
      intro i
      have hΨ_dz : DifferentiableAt ℝ (fun w => Ψ_flow w i) (z + (0 : ℝ) • basisVec3 0) := by
        rw [zero_smul, add_zero]
        exact (((hΨ_cd_Bz i).contDiffAt (hBz_open.mem_nhds hz_Bzf.1)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hlin : ∀ k : Fin 3,
          HasDerivAt (fun τ : ℝ => (z + τ • basisVec3 0) k) (basisVec3 0 k) 0 := by
        intro k
        have hfn : (fun τ : ℝ => (z + τ • basisVec3 0) k) =
            fun τ : ℝ => z k + τ * basisVec3 0 k := by
          ext τ; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hfn]
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (basisVec3 0 k)).const_add (z k)
      refine (hasDerivAt_comp_vec3 (γ := fun τ : ℝ => z + τ • basisVec3 0) hΨ_dz hlin).congr_deriv ?_
      rw [zero_smul, add_zero]
      have hdd : dirDeriv3 (fun w => Ψ_flow w i) z (basisVec3 0) =
          pderiv3 0 (fun w => Ψ_flow w i) z := by
        unfold dirDeriv3 basisVec3; simp [ite_mul]
      rw [hdd, hΨ_flow_p0 z hz_Bzf.1 i, hΨz]
    have hfinv_dq : DifferentiableAt ℝ f_inv (γ_τ 0) := by
      rw [hγ_τ0]
      exact ((hfinv_cd.contDiffAt (hUflf_open.mem_nhds hq)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc := hasDerivAt_comp_vec3 hfinv_dq hγ_τ_hd
    rw [hγ_τ0] at hc
    have hev_const : (fun τ => f_inv (γ_τ τ)) =ᶠ[𝓝 0] fun _ => F_S (projYS3 z) := by
      have hI : Ioo (-δ_ϕ - z 0) (δ_ϕ - z 0) ∈ 𝓝 (0 : ℝ) :=
        isOpen_Ioo.mem_nhds ⟨by linarith only [hz_Bzf.1.1.1], by linarith only [hz_Bzf.1.1.2]⟩
      filter_upwards [hI] with τ hτ
      have hzτ_Bz : z + τ • basisVec3 0 ∈ B_z := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec3, ↓reduceIte, mul_one]
          exact ⟨by linarith only [hτ.1], by linarith only [hτ.2]⟩
        · simpa [basisVec3] using hz_Bzf.1.2.1
        · simpa [basisVec3] using hz_Bzf.1.2.2
      dsimp [f_inv, F_inv, γ_τ]
      rw [hleft_fl _ hzτ_Bz]
      have hpr_eq : projYS3 (z + τ • basisVec3 0) = projYS3 z := by
        ext a; fin_cases a <;> simp [projYS3, basisVec3]
      rw [hpr_eq]
    exact (hc.congr_of_eventuallyEq hev_const.symm).unique
      (hasDerivAt_const 0 (F_S (projYS3 z)))
  -- Orthonormal frame `(E 0, E 1)` of `(Z₃_tilde q₀)^⊥_{h(q₀)}` from `(V_y, V_s)`
  have h0_le_vS : (0 : Vec3) 2 ≤ v_S ((0 : Vec3) 1) := by
    change (0 : ℝ) ≤ v_S 0; rw [hv_S_0]
  have hmet0 := (hmetric_chr_beta_on_le 0 h0_Bz h0_le_vS).1
  have hpull_bilin0 : ∀ u v : Vec3,
      bilinForm3 (h q₀) ((jacMatrix3 Ψ_flow 0).mulVec u) ((jacMatrix3 Ψ_flow 0).mulVec v) =
        bilinForm3 (opticalWarpedMetric3 ρ_sq β_fl q_opt 0) u v := by
    intro u v
    rw [← hmet0]
    unfold pullbackMetric3 bilinForm3
    rw [hΨ_flow_0]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    ring
  have hpr0 : projYS3 (0 : Vec3) = 0 := by ext a; fin_cases a <;> rfl
  have hGram_VyVy : bilinForm3 (h q₀) V_y V_y = ρ_sq 0 * q_opt 0 0 0 := by
    dsimp [V_y]; rw [hpull_bilin0]
    unfold bilinForm3 opticalWarpedMetric3
    simp [hpr0, hβ_fl_00, hβ_fl_10, Fin.sum_univ_three]
  have hGram_VyVs : bilinForm3 (h q₀) V_y V_s = ρ_sq 0 * q_opt 0 0 1 := by
    dsimp [V_y, V_s]; rw [hpull_bilin0]
    unfold bilinForm3 opticalWarpedMetric3
    simp [hpr0, hβ_fl_00, hβ_fl_10, Fin.sum_univ_three]
  have hGram_VsVy : bilinForm3 (h q₀) V_s V_y = ρ_sq 0 * q_opt 0 0 1 := by
    have hq10 : q_opt 0 1 0 = q_opt 0 0 1 := by
      have := congr_fun (congr_fun (hq_opt_symm 0 h0_U₂) 0) 1
      simpa [Matrix.transpose_apply] using this
    dsimp [V_y, V_s]; rw [hpull_bilin0]
    unfold bilinForm3 opticalWarpedMetric3
    simp [hpr0, hβ_fl_00, hβ_fl_10, hq10, Fin.sum_univ_three]
  have hGram_VsVs : bilinForm3 (h q₀) V_s V_s = ρ_sq 0 * q_opt 0 1 1 := by
    dsimp [V_s]; rw [hpull_bilin0]
    unfold bilinForm3 opticalWarpedMetric3
    simp [hpr0, hβ_fl_00, hβ_fl_10, Fin.sum_univ_three]
  have hρ0_pos : 0 < ρ_sq 0 := hρ_sq_pos 0 h0_U₂
  have hq00_pos : 0 < q_opt 0 0 0 := by
    have hp := hq_opt_posDef 0 h0_U₂ ![1, 0] (by
      intro h0; have := congr_fun h0 0; norm_num at this)
    unfold quadForm2 bilinForm2 at hp
    simpa [Fin.sum_univ_two] using hp
  let det_q0 : ℝ := q_opt 0 0 0 * q_opt 0 1 1 - (q_opt 0 0 1) ^ 2
  have hdet_q0_pos : 0 < det_q0 := by
    have hq10 : q_opt 0 1 0 = q_opt 0 0 1 := by
      have := congr_fun (congr_fun (hq_opt_symm 0 h0_U₂) 0) 1
      simpa [Matrix.transpose_apply] using this
    have hp := hq_opt_posDef 0 h0_U₂ ![-q_opt 0 0 1, q_opt 0 0 0] (by
      intro h0; have h1 := congr_fun h0 1
      simp only [Matrix.cons_val_one, Pi.zero_apply] at h1
      exact (ne_of_gt hq00_pos) h1)
    unfold quadForm2 bilinForm2 at hp
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hq10] at hp
    have hfac : (-q_opt 0 0 1 * q_opt 0 0 0 * -q_opt 0 0 1 +
        -q_opt 0 0 1 * q_opt 0 0 1 * q_opt 0 0 0) +
        (q_opt 0 0 0 * q_opt 0 0 1 * -q_opt 0 0 1 +
        q_opt 0 0 0 * q_opt 0 1 1 * q_opt 0 0 0) =
        q_opt 0 0 0 * det_q0 := by dsimp [det_q0]; ring
    rw [hfac] at hp
    exact (mul_pos_iff_of_pos_left hq00_pos).mp hp
  let s₀ : ℝ := (Real.sqrt (ρ_sq 0 * q_opt 0 0 0))⁻¹
  let s₁ : ℝ := (Real.sqrt (ρ_sq 0 * (det_q0 / q_opt 0 0 0)))⁻¹
  have hs₀_sq : s₀ ^ 2 * (ρ_sq 0 * q_opt 0 0 0) = 1 := by
    have hpos : 0 < ρ_sq 0 * q_opt 0 0 0 := mul_pos hρ0_pos hq00_pos
    dsimp [s₀]; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ (ne_of_gt hpos)]
  have hs₁_sq : s₁ ^ 2 * (ρ_sq 0 * (det_q0 / q_opt 0 0 0)) = 1 := by
    have hpos : 0 < ρ_sq 0 * (det_q0 / q_opt 0 0 0) :=
      mul_pos hρ0_pos (div_pos hdet_q0_pos hq00_pos)
    dsimp [s₁]; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ (ne_of_gt hpos)]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    ![![s₀, -(q_opt 0 0 1 / q_opt 0 0 0) * s₁],
      ![0, s₁]]
  let E : Fin 2 → Vec3 := fun a => A₂ 0 a • V_y + A₂ 1 a • V_s
  have hbilin_comb : ∀ (a0 a1 b0 b1 : ℝ),
      bilinForm3 (h q₀) (a0 • V_y + a1 • V_s) (b0 • V_y + b1 • V_s) =
        a0 * b0 * bilinForm3 (h q₀) V_y V_y +
        a0 * b1 * bilinForm3 (h q₀) V_y V_s +
        a1 * b0 * bilinForm3 (h q₀) V_s V_y +
        a1 * b1 * bilinForm3 (h q₀) V_s V_s := by
    intro a0 a1 b0 b1; unfold bilinForm3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hE_orthZ : ∀ a : Fin 2, bilinForm3 (h q₀) (Z₃_tilde q₀) (E a) = 0 := by
    intro a
    have hlin : bilinForm3 (h q₀) (Z₃_tilde q₀) (A₂ 0 a • V_y + A₂ 1 a • V_s) =
        A₂ 0 a * bilinForm3 (h q₀) (Z₃_tilde q₀) V_y +
        A₂ 1 a * bilinForm3 (h q₀) (Z₃_tilde q₀) V_s := by
      unfold bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    dsimp [E]; rw [hlin, horth_col1, horth_col2]; ring
  have hE_gram : ∀ a b : Fin 2, bilinForm3 (h q₀) (E a) (E b) = if a = b then 1 else 0 := by
    intro a b
    dsimp [E]
    rw [hbilin_comb, hGram_VyVy, hGram_VyVs, hGram_VsVy, hGram_VsVs]
    fin_cases a <;> fin_cases b <;>
      simp only [A₂, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.reduceEq, ↓reduceIte]
    · linear_combination hs₀_sq
    · field_simp [ne_of_gt hq00_pos]; ring
    · field_simp [ne_of_gt hq00_pos]; ring
    · have hid : (-(q_opt 0 0 1 / q_opt 0 0 0) * s₁) * (-(q_opt 0 0 1 / q_opt 0 0 0) * s₁) *
          (ρ_sq 0 * q_opt 0 0 0) +
          (-(q_opt 0 0 1 / q_opt 0 0 0) * s₁) * s₁ * (ρ_sq 0 * q_opt 0 0 1) +
          s₁ * (-(q_opt 0 0 1 / q_opt 0 0 0) * s₁) * (ρ_sq 0 * q_opt 0 0 1) +
          s₁ * s₁ * (ρ_sq 0 * q_opt 0 1 1) =
          s₁ ^ 2 * (ρ_sq 0 * (det_q0 / q_opt 0 0 0)) := by
        dsimp [det_q0]; field_simp [ne_of_gt hq00_pos]; ring
      rw [hid, hs₁_sq]
  let LA₂ : Vec2 →L[ℝ] Vec2 := (Matrix.toLin' A₂).toContinuousLinearMap
  let embσ : Vec2 →L[ℝ] Vec3 := embYS.comp LA₂
  let σ : Vec2 → Vec3 := fun u => Ψ_flow (embσ u)
  have hσ0 : σ 0 = q₀ := by dsimp [σ]; rw [map_zero, hΨ_flow_0]
  have hσ_cd : ContDiffAt ℝ 2 σ 0 := by
    have hΨ_cd_at0 : ContDiffAt ℝ (⊤ : ℕ∞) Ψ_flow (embσ 0) := by
      rw [map_zero]; exact (contDiffOn_pi.mpr hΨ_cd_Bz).contDiffAt (hBz_open.mem_nhds h0_Bz)
    exact (hΨ_cd_at0.comp 0 embσ.contDiff.contDiffAt).of_le (by simp)
  have hσ_pd : ∀ a : Fin 2, ∀ i : Fin 3, pderiv2 a (fun u => σ u i) 0 = E a i := by
    intro a i
    have hΨi_d0 : DifferentiableAt ℝ (fun w => Ψ_flow w i) (embσ 0) := by
      rw [map_zero]
      exact (((hΨ_cd_Bz i).contDiffAt (hBz_open.mem_nhds h0_Bz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc : HasFDerivAt (fun u => σ u i) ((fderiv ℝ (fun w => Ψ_flow w i) (embσ 0)).comp embσ) 0 :=
      hΨi_d0.hasFDerivAt.comp 0 embσ.hasFDerivAt
    unfold pderiv2
    rw [hc.fderiv, map_zero, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_pderiv3]
    have hemb_bas : embσ (basisVec2 a) = ![0, A₂ 0 a, A₂ 1 a] := by
      dsimp [embσ]; rw [hembYS_apply]
      have hLA : LA₂ (basisVec2 a) = ![A₂ 0 a, A₂ 1 a] := by
        ext b; fin_cases a <;> fin_cases b <;> simp [LA₂, basisVec2, Matrix.mulVec, dotProduct]
      rw [hLA]; ext k; fin_cases k <;> rfl
    rw [hemb_bas]
    dsimp [E, V_y, V_s]; unfold jacMatrix3
    simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have hfinv_slice : ∀ᶠ u : Vec2 in 𝓝 0, f_inv (σ u) = f₃ (σ u) := by
    have hB : embσ ⁻¹' B_z ∈ 𝓝 (0 : Vec2) := by
      refine embσ.continuous.continuousAt.preimage_mem_nhds ?_
      rw [map_zero]; exact hBz_open.mem_nhds h0_Bz
    filter_upwards [hB] with u hu
    dsimp [f_inv, F_inv, F_S, σ]
    rw [hleft_fl _ hu]
    have hpr_emb : embYS (projYS3 (embσ u)) = embσ u := by
      dsimp [embσ]; rw [hembYS_apply, hembYS_apply]
      ext k; fin_cases k <;> rfl
    rw [hpr_emb]
  -- Apply `null_hessian_invariant_modification3` at `p = q₀`
  have hh_symm_nhds : ∀ᶠ q in 𝓝 q₀, (h q).IsSymm := by
    filter_upwards [S.isOpen_openErgoregion3.mem_nhds hq₀.2] with q hq
    exact hh_symm_erg q hq
  obtain ⟨_, hfinv_null_neg⟩ := null_hessian_invariant_modification3
    hh_symm_nhds
    (hρ_tilde_props q₀ hq0_Ufl).1
    (hρ_tilde_props q₀ hq0_Ufl).2
    (fun i => (((hZ₃_cd_Ufl i).contDiffAt (hU_fl_open.mem_nhds hq0_Ufl)).of_le
      (by simp)).differentiableAt one_ne_zero)
    (by
      have hc := (hcov334_on_le 0 h0_Bz h0_le_vS).2
      rwa [hΨ_flow_0] at hc)
    hE_orthZ hE_gram
    hψ_0_at0
    (by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩] with t ht
      exact hψ_0_hd t ht)
    (Eventually.of_forall fun _ => rfl)
    hdψ_0_hd
    ((hf₃_cd.contDiffAt (hVf_open.mem_nhds hq₀_Vf)).of_le (by simp))
    ((hfinv_cd.contDiffAt (hUflf_open.mem_nhds hq0_Uflf)).of_le (by simp))
    hZf0 hZZf_nn hf₃_null_neg hfinv_Z
    hσ_cd hσ0 hσ_pd hfinv_slice
  -- 6. Pull `covHessian3 h f_inv q₀ < 0` back to `h_opt3` at `z = 0` along `u = ![√q₀₀, 1, 0]`
  let h_opt3 : Sym2Field3 := opticalWarpedMetric3 ρ_sq β_fl q_opt
  let u_null : Vec3 := ![Real.sqrt (q_opt 0 0 0), 1, 0]
  have hu_null_opt : quadForm3 (h_opt3 0) u_null = 0 := by
    dsimp [h_opt3, u_null]
    rw [opticalWarpedMetric3_quadForm, hpr0]
    unfold quadForm2 bilinForm2
    simp only [hβ_fl_00, hβ_fl_10, mul_one, mul_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Fin.sum_univ_two,
      Real.sq_sqrt hq00_pos.le]
    ring
  have hFS_d0 : DifferentiableAt ℝ F_S (projYS3 0) := by
    rw [hpr0]
    exact ((hFS_cd.contDiffAt (hU₂f_open.mem_nhds h0_U₂f)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hp_Finv0 :
      pderiv3 0 F_inv 0 = 0 ∧ pderiv3 1 F_inv 0 = 0 ∧ pderiv3 2 F_inv 0 = c_s₁ := by
    have hc := pderiv3_comp_projYS3 hFS_d0
    rw [hpr0, hd0_FS, hd1_FS] at hc
    exact hc
  have hFinv_hess_neg : covHessian3 h_opt3 F_inv 0 u_null u_null < 0 := by
    let U_vec : Vec3 := (jacMatrix3 Ψ_flow 0).mulVec u_null
    have hU_ne : U_vec ≠ 0 := by
      intro hU0
      have hu0 : u_null = 0 := by
        have := congr_arg (jacMatrix3 Ψ_flow 0)⁻¹.mulVec hU0
        dsimp [U_vec] at this
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet_Bz 0 h0_Bz),
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have h1 := congr_fun hu0 1
      simp [u_null] at h1
    have hU_null : quadForm3 (h q₀) U_vec = 0 := by
      unfold quadForm3; dsimp [U_vec]
      rw [hpull_bilin0]
      exact hu_null_opt
    have hFinv_ev : (fun w => f_inv (Ψ_flow w)) =ᶠ[𝓝 (0 : Vec3)] F_inv := by
      filter_upwards [hBzf_open.mem_nhds h0_Bzf] with w hw
      dsimp [f_inv]
      rw [hleft_fl w hw.1]
    have hU_tan : dirDeriv3 f_inv q₀ U_vec = 0 := by
      have hfinv_d0 : DifferentiableAt ℝ f_inv (Ψ_flow 0) := by
        rw [hΨ_flow_0]
        exact ((hfinv_cd.contDiffAt (hUflf_open.mem_nhds hq0_Uflf)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hcomp : HasFDerivAt (fun w => f_inv (Ψ_flow w))
          ((fderiv ℝ f_inv (Ψ_flow 0)).comp (fderiv ℝ Ψ_flow 0)) 0 :=
        hfinv_d0.hasFDerivAt.comp 0 hΨ_d0.hasFDerivAt
      have hfd_eq : fderiv ℝ F_inv 0 = (fderiv ℝ f_inv q₀).comp (fderiv ℝ Ψ_flow 0) := by
        rw [← hFinv_ev.fderiv_eq, hcomp.fderiv, hΨ_flow_0]
      have happ := congr_arg (fun L : Vec3 →L[ℝ] ℝ => L u_null) hfd_eq
      dsimp only [ContinuousLinearMap.comp_apply] at happ
      rw [hfd_Ψ0 u_null, fderiv_apply_eq_sum_pderiv3 F_inv 0 u_null,
          fderiv_apply_eq_sum_pderiv3 f_inv q₀ U_vec] at happ
      change dirDeriv3 F_inv 0 u_null = dirDeriv3 f_inv q₀ U_vec at happ
      rw [← happ]
      unfold dirDeriv3
      simp [u_null, hp_Finv0.1, hp_Finv0.2.1, hp_Finv0.2.2, Fin.sum_univ_three]
    have hneg_q0 : covHessian3 h f_inv q₀ U_vec U_vec < 0 :=
      hfinv_null_neg U_vec hU_ne hU_tan hU_null
    have hpull_hess := covHessian3_pullbackMetric3_eq
      hBz_open S.isOpen_openErgoregion3
      (fun z hz => (hU_fl_erg (hmaps_Bz_Ufl hz)).1)
      (fun i j => (hh_cd_Ω i j).mono fun q hq => S.Q_sub_Ω₃ hq.1)
      hh_symm_erg hh_det_erg hΨ_cd_Bz
      h0_Bz (hdet_Bz 0 h0_Bz)
      (by rw [hΨ_flow_0]; exact (hfinv_cd.contDiffAt (hUflf_open.mem_nhds hq0_Uflf)).of_le (by simp))
      u_null u_null
    rw [hΨ_flow_0] at hpull_hess
    have hp1_eq : ∀ j : Fin 3,
        pderiv3 j (fun w => f_inv (Ψ_flow w)) =ᶠ[𝓝 (0 : Vec3)] pderiv3 j F_inv := by
      intro j
      filter_upwards [eventually_eventually_nhds.mpr hFinv_ev] with w hw
      have hw' : (fun y => f_inv (Ψ_flow y)) =ᶠ[𝓝 w] F_inv := hw
      unfold pderiv3; rw [hw'.fderiv_eq]
    have hp2_eq : ∀ i j : Fin 3,
        pderiv3 i (pderiv3 j (fun w => f_inv (Ψ_flow w))) 0 = pderiv3 i (pderiv3 j F_inv) 0 :=
      fun i j => pderiv3_eq_of_eventuallyEq (hp1_eq j) i
    have hchr0 := (hmetric_chr_beta_on_le 0 h0_Bz h0_le_vS).2.1
    have hhess_eq :
        covHessian3 h_opt3 F_inv 0 u_null u_null =
          covHessian3 (pullbackMetric3 h Ψ_flow) (fun w => f_inv (Ψ_flow w)) 0 u_null u_null := by
      dsimp only [h_opt3]
      unfold covHessian3
      simp_rw [← hp2_eq, fun j => ((hp1_eq j).self_of_nhds).symm, ← hchr0]
      rfl
    rw [hhess_eq, hpull_hess]
    exact hneg_q0
  -- 7. Implicit-function graph `s = w(y)` for `F_S(y, s) = 0`, super-geodesic barrier contradiction
  have hv_S_ca0 : ContinuousAt v_S 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (r_y / 2) (ε / 5), lt_min (half_pos hr_y_pos) (by positivity), fun y hy => ?_⟩
    rw [Real.dist_eq, sub_zero] at hy
    have hy_ry : y ∈ Ioo (-r_y) r_y := by
      have h1 : |y| < r_y / 2 := lt_of_lt_of_le hy (min_le_left _ _)
      exact abs_lt.mp (lt_trans h1 (half_lt_self hr_y_pos))
    have h0_ry : (0 : ℝ) ∈ Ioo (-r_y) r_y := ⟨neg_lt_zero.mpr hr_y_pos, hr_y_pos⟩
    have hlip := hv_S_lip 0 h0_ry y hy_ry
    rw [hv_S_0, sub_zero, sub_zero] at hlip
    rw [Real.dist_eq, hv_S_0, sub_zero]
    have h2 : |y| < ε / 5 := lt_of_lt_of_le hy (min_le_right _ _)
    linarith only [hlip, h2, hε]
  have hFS_vS : ∀ᶠ y : ℝ in 𝓝 0, 0 ≤ F_S ![y, v_S y] := by
    have h1 : Ioo (-r_y) r_y ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr_y_pos, hr_y_pos⟩
    have h2 : v_S ⁻¹' Ioo (-r_s) r_s ∈ 𝓝 (0 : ℝ) := by
      refine hv_S_ca0.preimage_mem_nhds ?_
      rw [hv_S_0]; exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr_s_pos, hr_s_pos⟩
    have hcurve_ca : ContinuousAt (fun y : ℝ => Ψ_flow (embYS ![y, v_S y])) 0 := by
      have harg_ca : ContinuousAt (fun y : ℝ => embYS ![y, v_S y]) 0 := by
        refine embYS.continuous.continuousAt.comp ?_
        refine continuousAt_pi.mpr fun a => ?_
        fin_cases a
        · exact continuousAt_id
        · exact hv_S_ca0
      have harg0 : embYS ![(0 : ℝ), v_S 0] = 0 := by
        rw [hv_S_0]; have : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
        rw [this, hembYS_0]
      refine ContinuousAt.comp (g := Ψ_flow) (f := fun y : ℝ => embYS ![y, v_S y]) ?_ harg_ca
      rw [harg0]
      exact (continuousOn_pi.mpr fun i => (hΨ_cd_Bz i).continuousOn).continuousAt
        (hBz_open.mem_nhds h0_Bz)
    have h3 : (fun y : ℝ => Ψ_flow (embYS ![y, v_S y])) ⁻¹' V_f ∈ 𝓝 (0 : ℝ) := by
      refine hcurve_ca.preimage_mem_nhds ?_
      rw [hv_S_0]
      have h02 : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
      rw [h02, hembYS_0, hΨ_flow_0]
      exact hVf_open.mem_nhds hq₀_Vf
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    have hz_Bz : embYS ![y, v_S y] ∈ B_z := hembYS_Bz ⟨hy1, hy2⟩
    have hfr : Ψ_flow (embYS ![y, v_S y]) ∈ frontier H :=
      hBz_graph _ hz_Bz (by rw [hembYS_apply]; rfl)
    exact hf₃_H _ ⟨hy3, hfr_sub_H hfr⟩
  obtain ⟨δ_w, w, hδ_w_pos, hw_cd, hw0, hdw0, hv_le_w, hsecond_FS⟩ :=
    exists_smooth_implicit_graph_from_FS hU₂f_open h0_U₂f hFS_cd hFS0 hd0_FS
      (by rw [hd1_FS]; exact hcs₁_neg) hv_S_0 hv_S_ca0 hFS_vS
  rw [hd1_FS] at hsecond_FS
  -- Compare `covHessian3 h_opt3 F_inv 0 u_null u_null` with `c_s₁ * covHessian3 h_opt3 G_w 0 u_null u_null`
  let G_w : Vec3 → ℝ := fun z => z 2 - w (z 1)
  have h0_Ioo_w : (0 : ℝ) ∈ Ioo (-δ_w) δ_w := ⟨neg_lt_zero.mpr hδ_w_pos, hδ_w_pos⟩
  have hw_cd_at0 : ContDiffAt ℝ 2 w 0 :=
    (hw_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_Ioo_w)).of_le (by simp)
  have hdw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv w) (Ioo (-δ_w) δ_w) :=
    hw_cd.deriv_of_isOpen isOpen_Ioo (by simp)
  have hp_Gw_ev :
      (pderiv3 0 G_w =ᶠ[𝓝 (0 : Vec3)] fun _ => 0) ∧
      (pderiv3 1 G_w =ᶠ[𝓝 (0 : Vec3)] fun z => -deriv w (z 1)) ∧
      (pderiv3 2 G_w =ᶠ[𝓝 (0 : Vec3)] fun _ => 1) := by
    have hnhds : (coordCLM3 1) ⁻¹' Ioo (-δ_w) δ_w ∈ 𝓝 (0 : Vec3) :=
      (coordCLM3 1).continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h0_Ioo_w)
    have h1 : ∀ z : Vec3, z 1 ∈ Ioo (-δ_w) δ_w →
        HasFDerivAt G_w (coordCLM3 2 - (deriv w (z 1)) • coordCLM3 1) z := by
      intro z hz1
      have hzd : DifferentiableAt ℝ w (z 1) :=
        ((hw_cd.contDiffAt (isOpen_Ioo.mem_nhds hz1)).of_le (by simp)).differentiableAt one_ne_zero
      exact (coordCLM3 2).hasFDerivAt.sub
        (hzd.hasDerivAt.comp_hasFDerivAt z (coordCLM3 1).hasFDerivAt)
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hnhds] with z hz; unfold pderiv3; rw [(h1 z hz).fderiv]; simp [coordCLM3, basisVec3]
    · filter_upwards [hnhds] with z hz; unfold pderiv3; rw [(h1 z hz).fderiv]; simp [coordCLM3, basisVec3]
    · filter_upwards [hnhds] with z hz; unfold pderiv3; rw [(h1 z hz).fderiv]; simp [coordCLM3, basisVec3]
  have hp11_Finv : pderiv3 1 (pderiv3 1 F_inv) 0 = -c_s₁ * deriv (deriv w) 0 := by
    have hev1 : pderiv3 1 F_inv =ᶠ[𝓝 (0 : Vec3)] fun z => pderiv2 0 F_S (projYS3 z) := by
      filter_upwards [hBzf_open.mem_nhds h0_Bzf] with z hz
      have hzd : DifferentiableAt ℝ F_S (projYS3 z) := by
        have hp : projYS3 z ∈ U₂_f := by rw [hys_eq]; exact hz.2
        exact ((hFS_cd.contDiffAt (hU₂f_open.mem_nhds hp)).of_le
          (by simp)).differentiableAt one_ne_zero
      exact (pderiv3_comp_projYS3 hzd).2.1
    rw [pderiv3_eq_of_eventuallyEq hev1]
    have hp0FS_d0 : DifferentiableAt ℝ (pderiv2 0 F_S) (projYS3 0) := by
      rw [hpr0]
      exact (((contDiffOn_pderiv2_top 0 hU₂f_open hFS_cd).contDiffAt
        (hU₂f_open.mem_nhds h0_U₂f)).of_le (by simp)).differentiableAt one_ne_zero
    rw [(pderiv3_comp_projYS3 hp0FS_d0).2.1, hpr0, hsecond_FS]
  have hp0_Finv_zero : ∀ i : Fin 3, pderiv3 i (pderiv3 0 F_inv) 0 = 0 := by
    intro i
    have hev0 : pderiv3 0 F_inv =ᶠ[𝓝 (0 : Vec3)] fun _ => 0 := by
      filter_upwards [hBzf_open.mem_nhds h0_Bzf] with z hz
      have hzd : DifferentiableAt ℝ F_S (projYS3 z) := by
        have hp : projYS3 z ∈ U₂_f := by rw [hys_eq]; exact hz.2
        exact ((hFS_cd.contDiffAt (hU₂f_open.mem_nhds hp)).of_le
          (by simp)).differentiableAt one_ne_zero
      exact (pderiv3_comp_projYS3 hzd).1
    rw [pderiv3_eq_of_eventuallyEq hev0, pderiv3_const]
  have hp0j_Finv_zero : ∀ j : Fin 3, pderiv3 0 (pderiv3 j F_inv) 0 = 0 := by
    intro j
    rw [pderiv3_comm 0 j ((hFinv_cd.contDiffAt (hBzf_open.mem_nhds h0_Bzf)).of_le (by simp))]
    exact hp0_Finv_zero j
  have hp11_Gw : pderiv3 1 (pderiv3 1 G_w) 0 = -deriv (deriv w) 0 := by
    rw [pderiv3_eq_of_eventuallyEq hp_Gw_ev.2.1]
    have hdw_d0 : DifferentiableAt ℝ (deriv w) 0 :=
      ((hdw_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_Ioo_w)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc : HasFDerivAt ((-deriv w) ∘ coordCLM3 1)
        (-(deriv (deriv w) 0 • coordCLM3 1)) (0 : Vec3) :=
      (hdw_d0.neg.hasDerivAt.comp_hasFDerivAt 0 (coordCLM3 1).hasFDerivAt).congr_fderiv
        (by ext z; simp)
    change pderiv3 1 ((-deriv w) ∘ coordCLM3 1) 0 = _
    unfold pderiv3; rw [hc.fderiv]; simp [coordCLM3, basisVec3]
  have hp0_Gw_zero : ∀ i : Fin 3, pderiv3 i (pderiv3 0 G_w) 0 = 0 := fun i => by
    rw [pderiv3_eq_of_eventuallyEq hp_Gw_ev.1, pderiv3_const]
  have hp2_Gw_zero : ∀ i : Fin 3, pderiv3 i (pderiv3 2 G_w) 0 = 0 := fun i => by
    rw [pderiv3_eq_of_eventuallyEq hp_Gw_ev.2.2, pderiv3_const]
  have hp01_Gw_zero : pderiv3 0 (pderiv3 1 G_w) 0 = 0 := by
    rw [pderiv3_eq_of_eventuallyEq hp_Gw_ev.2.1]
    have hdw_d0 : DifferentiableAt ℝ (deriv w) 0 :=
      ((hdw_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_Ioo_w)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc : HasFDerivAt ((-deriv w) ∘ coordCLM3 1)
        (-(deriv (deriv w) 0 • coordCLM3 1)) (0 : Vec3) :=
      (hdw_d0.neg.hasDerivAt.comp_hasFDerivAt 0 (coordCLM3 1).hasFDerivAt).congr_fderiv
        (by ext z; simp)
    change pderiv3 0 ((-deriv w) ∘ coordCLM3 1) 0 = _
    unfold pderiv3; rw [hc.fderiv]; simp [coordCLM3, basisVec3]
  have hhess_prop :
      covHessian3 h_opt3 F_inv 0 u_null u_null =
        c_s₁ * covHessian3 h_opt3 G_w 0 u_null u_null := by
    have hpGw0 : pderiv3 0 G_w 0 = 0 := hp_Gw_ev.1.self_of_nhds
    have hpGw1 : pderiv3 1 G_w 0 = 0 := by
      have h1 := hp_Gw_ev.2.1.self_of_nhds
      change pderiv3 1 G_w 0 = -deriv w 0 at h1
      rw [h1, hdw0, neg_zero]
    have hpGw2 : pderiv3 2 G_w 0 = 1 := hp_Gw_ev.2.2.self_of_nhds
    unfold covHessian3
    simp only [Fin.sum_univ_three, u_null,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons,
      hp_Finv0.1, hp_Finv0.2.1, hp_Finv0.2.2,
      hpGw0, hpGw1, hpGw2,
      hp0_Finv_zero 0, hp0_Finv_zero 1, hp0j_Finv_zero 1, hp11_Finv,
      hp0_Gw_zero 0, hp0_Gw_zero 1, hp01_Gw_zero, hp11_Gw,
      mul_zero, zero_mul]
    ring
  have hGw_hess_pos : 0 < covHessian3 h_opt3 G_w 0 u_null u_null := by
    rw [hhess_prop] at hFinv_hess_neg
    exact pos_of_mul_neg_right hFinv_hess_neg hcs₁_neg.le
  have h0_pt3 : (![(0 : ℝ), 0, w 0] : Vec3) = 0 := by
    rw [hw0]; ext i; fin_cases i <;> rfl
  have h0_pt2 : (![(0 : ℝ), w 0] : Vec2) = 0 := by
    rw [hw0]; ext a; fin_cases a <;> rfl
  have hgraph_hess := covHessian3_opticalWarpedMetric3_graph_eq
    (ρ_sq := ρ_sq) (β := β_fl) (q := q_opt) (w := w) (ϕ₀ := 0) (y₀ := 0)
    hw_cd_at0
    (by rw [h0_pt2]; exact hρ0_pos)
    (by
      rw [h0_pt2]
      exact ((hρ_sq_cd.contDiffAt (hU₂_open.mem_nhds h0_U₂)).of_le
        (by simp)).differentiableAt one_ne_zero)
    (fun a => by
      rw [h0_pt2]
      exact (((hβ_fl_cd a).contDiffAt (hU₂_open.mem_nhds h0_U₂)).of_le
        (by simp)).differentiableAt one_ne_zero)
    (fun a b => by
      rw [h0_pt2]
      exact (((hq_opt_cd a b).contDiffAt (hU₂_open.mem_nhds h0_U₂)).of_le
        (by simp)).differentiableAt one_ne_zero)
    (by
      rw [h0_pt2]
      filter_upwards [hU₂_open.mem_nhds h0_U₂] with p hp
      exact hq_opt_symm p hp)
    (by rw [h0_pt2]; exact hq_opt_det 0 h0_U₂)
    (by
      rw [h0_pt2, ← hpr0]
      exact (hmetric_chr_beta_on_le 0 h0_Bz h0_le_vS).2.2)
    (u := u_null)
    (by simp [u_null, hdw0])
    (by rw [h0_pt3]; exact hu_null_opt)
  rw [h0_pt3, hw0] at hgraph_hess
  change covHessian3 h_opt3 G_w 0 u_null u_null =
    -(u_null 1) ^ 2 * (deriv (deriv w) 0 - optGraphGeodRHS q_opt 0 0 (deriv w 0)) at hgraph_hess
  have hu1 : u_null 1 = 1 := rfl
  rw [hgraph_hess, hu1] at hGw_hess_pos
  have hw_super : deriv (deriv w) 0 < optGraphGeodRHS q_opt 0 0 (deriv w 0) := by
    linarith only [hGw_hess_pos]
  exact optical_geod_convex_supergeod_barrier_contradiction2
    hU₂_open h0_U₂ hq_opt_cd hq_opt_symm hq_opt_det hr_conv_pos hr_conv_sub_U₂
    hv_S_0 hconv_geod hδ_w_pos hw_cd hw0 hv_le_w hw_super

end TruthMines.DegenerateErgoregionKillingExtension
