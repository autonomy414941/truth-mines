module

public import TruthMines.WeakCosmicCensorship.KasnerDomainOfDependence
public import TruthMines.VacuumTrappedSurfaces.DiffeoPullback
public import TruthMines.VacuumTrappedSurfaces.NeckCompression

/-!
# Geometric maximum principle for non-trapping barriers and dynamical trapped-surface emergence

This module establishes two core results connecting 3D non-trapping initial-data barriers to 4D
Lorentzian Einstein vacuum evolution:

1. **Universal 3D Riemannian Barrier Non-Trapping Theorem (`no_trapped_surface_of_barrier_max3`,
   `no_trapped_surface_of_radial_barrier3`, `no_trapped_surface_of_cylindrical_barrier3`)**:
   For *any* 3D Riemannian data `(g, k)` on `Ω ⊆ ℝ³` and *any* `C²` barrier function `Φ : ℝ³ → ℝ`,
   if a compact embedded `C²` closed `2`-surface `S : ClosedSurface3` (`S.carrier ⊆ Ω`) attains its
   maximum of `Φ` at `p_* ∈ S.carrier` where `∇Φ(p_*) ≠ 0` and
   `surfaceTrace3 g k Φ p_* + meanCurvature3 g Φ p_* ≥ 0`, then `S` is not a trapped surface in
   `(Ω, g, k)` (regardless of the genus, convexity, orientation sign of `S.definingFn`, or
   symmetry of `S`).
2. **Sub-threshold Non-Trapping at `t = 0` vs. Dynamical Compact Trapped-Surface & Curvature-Blowup
   Emergence at `t > 0` (`no_trapped_surface_kasnerCore_subcylinder3`,
   `dynamical_trapped_surface_emergence_kasner4`)**:
   On the sub-cylinder domain `{x ∈ ℝ³ | (x 0)² + (x 1)² ≤ r₀²}` (and in particular on every ball
   `Metric.ball 0 δ` with `0 < δ ≤ r₀`, contained inside the flat-Kasner core `{‖x‖ ≤ (21/10) r₀}`
   of the globally asymptotically flat 3D vacuum initial data), the synchronous initial data
   `(flatScaledMetric3 c, kasnerCoreSecondFund3 c r₀)` at `t = 0` contain *zero* compact embedded
   `C²` trapped `2`-surfaces of any topology or geometry. Yet under the exact 4D Lorentzian Einstein
   vacuum evolution `kasnerMetric4 c (r₀ / 3)` (`Ric^{(4)} = 0`, inside the causal future domain of
   dependence of `{‖x‖ ≤ (21/10) r₀}`), for every `δ ∈ (0, r₀]` there exists `t_δ ∈ (0, r₀ / 3)`
   such that for all `t ∈ [t_δ, r₀ / 3)`, the induced spatial slice `{t} × B(0, δ)` contains an
   explicit smooth compact embedded trapped `2`-ellipsoid `kasnerTrappedEllipsoid3 r₀ t` shrinking
   to `{0}` as `t → (r₀ / 3)⁻`, accompanied by extrinsic-curvature norm blowup
   `|k(t)|_{g(t)}² = 1 / (c² (r₀ / 3 - t)²) → +∞` and 4D Kretschmann curvature blowup
   `K^{(4)}(t) = 64 / (27 c⁴ (r₀ / 3 - t)⁴) → +∞`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff Real Topology

namespace TruthMines.WeakCosmicCensorship

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Explicit `3 × 3` Cholesky decomposition -/

private lemma posDef3_sum_three_squares {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) :
    ∃ c0 c1 c2 : Fin 3 → ℝ,
      ∀ i j : Fin 3, G i j = c0 i * c0 j + c1 i * c1 j + c2 i * c2 j := by
  have hsym : ∀ i j : Fin 3, G i j = G j i := by
    have hH := hG.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
    intro i j
    have := congrFun (congrFun hH j) i
    simpa [Matrix.transpose_apply] using this
  have hpos : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * G i j * v j := by
    intro v hv
    have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hG).2 hv
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hp ⊢
    nlinarith
  have hd0 : 0 < G 0 0 := by
    let v0 : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
    have hv0 : v0 ≠ 0 := by intro hc; have := congrFun hc 0; simp [v0] at this
    have h := hpos v0 hv0
    simp only [v0, Fin.sum_univ_three] at h
    norm_num at h
    linarith
  let l00 : ℝ := Real.sqrt (G 0 0)
  have hl00_pos : 0 < l00 := Real.sqrt_pos.mpr hd0
  have hl00_ne : l00 ≠ 0 := ne_of_gt hl00_pos
  have hl00_sq : l00 ^ 2 = G 0 0 := Real.sq_sqrt (le_of_lt hd0)
  let l10 : ℝ := G 1 0 / l00
  let l20 : ℝ := G 2 0 / l00
  have hd1 : 0 < G 1 1 - l10 ^ 2 := by
    let v1 : Fin 3 → ℝ := fun i => if i = 0 then -G 1 0 else if i = 1 then G 0 0 else 0
    have hv1 : v1 ≠ 0 := by
      intro hc; have := congrFun hc 1; simp [v1] at this; linarith
    have h := hpos v1 hv1
    simp only [v1, Fin.sum_univ_three] at h
    norm_num at h
    have h01 : G 0 1 = G 1 0 := hsym 0 1
    have hEq : G 0 0 * (G 1 1 - l10 ^ 2) = G 0 0 * G 1 1 - (G 1 0) ^ 2 := by
      dsimp [l10]
      rw [div_pow, hl00_sq]
      have hg0_ne : G 0 0 ≠ 0 := ne_of_gt hd0
      field_simp [hg0_ne]
    rw [h01] at h
    have h1 : 0 < G 0 0 * (G 0 0 * G 1 1 - (G 1 0) ^ 2) := by nlinarith
    have h2 : 0 < G 0 0 * G 1 1 - (G 1 0) ^ 2 := by nlinarith
    have h3 : 0 < G 0 0 * (G 1 1 - l10 ^ 2) := by linarith
    nlinarith
  let l11 : ℝ := Real.sqrt (G 1 1 - l10 ^ 2)
  have hl11_pos : 0 < l11 := Real.sqrt_pos.mpr hd1
  have hl11_ne : l11 ≠ 0 := ne_of_gt hl11_pos
  have hl11_sq : l11 ^ 2 = G 1 1 - l10 ^ 2 := Real.sq_sqrt (le_of_lt hd1)
  let l21 : ℝ := (G 2 1 - l20 * l10) / l11
  have hg10 : G 1 0 = l10 * l00 := by dsimp [l10]; exact (div_mul_cancel₀ _ hl00_ne).symm
  have hg20 : G 2 0 = l20 * l00 := by dsimp [l20]; exact (div_mul_cancel₀ _ hl00_ne).symm
  have hg11 : G 1 1 = l10 ^ 2 + l11 ^ 2 := by linarith
  have hg21 : G 2 1 = l20 * l10 + l21 * l11 := by
    have : l21 * l11 = G 2 1 - l20 * l10 := by dsimp [l21]; exact div_mul_cancel₀ _ hl11_ne
    linarith
  have hd2 : 0 ≤ G 2 2 - l20 ^ 2 - l21 ^ 2 := by
    let v2 : Fin 3 → ℝ := fun i =>
      if i = 0 then l10 * l21 - l11 * l20 else if i = 1 then -l00 * l21 else l00 * l11
    have hv2 : v2 ≠ 0 := by
      intro hc
      have h2 := congrFun hc 2
      simp [v2] at h2
      rcases h2 with h0 | h1
      · exact hl00_ne h0
      · exact hl11_ne h1
    have h := hpos v2 hv2
    simp only [v2, Fin.sum_univ_three] at h
    norm_num at h
    have h01 : G 0 1 = G 1 0 := hsym 0 1
    have h02 : G 0 2 = G 2 0 := hsym 0 2
    have h12 : G 1 2 = G 2 1 := hsym 1 2
    have hg00 : G 0 0 = l00 ^ 2 := hl00_sq.symm
    rw [h01, h02, h12, hg00, hg10, hg20, hg11, hg21] at h
    have hden_pos : 0 < (l00 * l11) ^ 2 := sq_pos_of_pos (mul_pos hl00_pos hl11_pos)
    nlinarith
  let l22 : ℝ := Real.sqrt (G 2 2 - l20 ^ 2 - l21 ^ 2)
  have hl22_sq : l22 ^ 2 = G 2 2 - l20 ^ 2 - l21 ^ 2 := Real.sq_sqrt hd2
  let c0 : Fin 3 → ℝ := fun i => if i = 0 then l00 else if i = 1 then l10 else l20
  let c1 : Fin 3 → ℝ := fun i => if i = 0 then 0 else if i = 1 then l11 else l21
  let c2 : Fin 3 → ℝ := fun i => if i = 2 then l22 else 0
  refine ⟨c0, c1, c2, ?_⟩
  have h01 : G 0 1 = G 1 0 := hsym 0 1
  have h02 : G 0 2 = G 2 0 := hsym 0 2
  have h12 : G 1 2 = G 2 1 := hsym 1 2
  intro i j
  fin_cases i <;> fin_cases j <;>
    dsimp [c0, c1, c2] <;>
    norm_num <;>
    linarith [hl00_sq, hl11_sq, hl22_sq, hg10, hg20, hg21, h01, h02, h12]

/-! ### 2. Second-order Peano Taylor theorem and constrained maximum principle -/

/-- Typed second Fréchet derivative `D²F(p) : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ)` avoiding codomain
metavariables during norm and bilinear evaluation. -/
def hessCLM3 (F : Vec3 → ℝ) (p : Vec3) : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ) :=
  fderiv ℝ (fun q : Vec3 => (fderiv ℝ F q : Vec3 →L[ℝ] ℝ)) p

private lemma exists_pos_lt_four {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ r > 0, r < a ∧ r < b ∧ r < c ∧ r < d := by
  let m := min (min a b) (min c d)
  have hm : 0 < m := lt_min (lt_min ha hb) (lt_min hc hd)
  refine ⟨m / 2, half_pos hm, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (half_lt_self hm) (le_trans (min_le_left _ _) (min_le_left _ _))
  · exact lt_of_lt_of_le (half_lt_self hm) (le_trans (min_le_left _ _) (min_le_right _ _))
  · exact lt_of_lt_of_le (half_lt_self hm) (le_trans (min_le_right _ _) (min_le_left _ _))
  · exact lt_of_lt_of_le (half_lt_self hm) (le_trans (min_le_right _ _) (min_le_right _ _))

private lemma vec3_eq_sum_basis (v : Vec3) : v = ∑ a : Fin 3, v a • basisVec3 a := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three, basisVec3]

private lemma fderiv_apply_eq_sum_pderiv3 (F : Vec3 → ℝ) (p v : Vec3) :
    fderiv ℝ F p v = ∑ a : Fin 3, v a * pderiv3 a F p := by
  conv_lhs => rw [vec3_eq_sum_basis v]
  simp [map_sum, map_smul, pderiv3]

private lemma clm2_apply_vec3 (L : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ)) (u w : Vec3) :
    L u w = ∑ a : Fin 3, ∑ b : Fin 3, u a * w b * L (basisVec3 a) (basisVec3 b) := by
  have h1 : L u = ∑ a : Fin 3, u a • L (basisVec3 a) := by
    conv_lhs => rw [vec3_eq_sum_basis u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => map_smul L (u a) (basisVec3 a)
  rw [h1, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [_root_.smul_apply, smul_eq_mul]
  have h2 : L (basisVec3 a) w = ∑ b : Fin 3, w b * L (basisVec3 a) (basisVec3 b) := by
    conv_lhs => rw [vec3_eq_sum_basis w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => by simp [map_smul]
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

private lemma second_fderiv_eq_pderiv3 (F : Vec3 → ℝ) (p v : Vec3)
    (h : ContDiffAt ℝ 2 F p) :
    hessCLM3 F p v v =
      ∑ a : Fin 3, ∑ b : Fin 3, v a * v b * pderiv3 a (pderiv3 b F) p := by
  have hdf : DifferentiableAt ℝ (fun q : Vec3 => (fderiv ℝ F q : Vec3 →L[ℝ] ℝ)) p :=
    (h.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)
  rw [clm2_apply_vec3 (hessCLM3 F p) v v]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  unfold pderiv3 hessCLM3
  have hcomp : fderiv ℝ (fun q : Vec3 => fderiv ℝ F q (basisVec3 b)) p =
      (ContinuousLinearMap.apply ℝ ℝ (basisVec3 b)).comp
        (fderiv ℝ (fun q : Vec3 => (fderiv ℝ F q : Vec3 →L[ℝ] ℝ)) p) :=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 b)).hasFDerivAt.comp p hdf.hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

private lemma contDiff2_peano_taylor3 {F : Vec3 → ℝ} {p : Vec3}
    (hF : ContDiffAt ℝ 2 F p) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ h : Vec3, ‖h‖ < δ →
      |F (p + h) - F p - fderiv ℝ F p h -
        (1 / 2 : ℝ) * hessCLM3 F p h h| ≤ η * ‖h‖ ^ 2 := by
  have hdf2 : HasFDerivAt (fun q : Vec3 => (fderiv ℝ F q : Vec3 →L[ℝ] ℝ)) (hessCLM3 F p) p :=
    ((hF.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hev_diff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q :=
    (hF.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp)
  have hlo : ∀ᶠ q in 𝓝 p,
      ‖(fderiv ℝ F q : Vec3 →L[ℝ] ℝ) - fderiv ℝ F p - hessCLM3 F p (q - p)‖ ≤ η * ‖q - p‖ :=
    hdf2.isLittleO.bound hη
  rcases Metric.eventually_nhds_iff.mp (hev_diff.and hlo) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun h hh => ?_⟩
  let φ : ℝ → ℝ := fun τ =>
    F (p + τ • h) - F p - τ * (fderiv ℝ F p h) -
      (1 / 2 : ℝ) * τ ^ 2 * (hessCLM3 F p h h)
  have hφ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ
        (((fderiv ℝ F (p + τ • h) : Vec3 →L[ℝ] ℝ) - fderiv ℝ F p -
            hessCLM3 F p (τ • h)) h) τ ∧
      ‖((fderiv ℝ F (p + τ • h) : Vec3 →L[ℝ] ℝ) - fderiv ℝ F p -
          hessCLM3 F p (τ • h)) h‖ ≤ η * ‖h‖ ^ 2 := by
    intro τ hτ
    have hdist : dist (p + τ • h) p < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      calc τ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg h)
        _ < δ := by simpa using hh
    obtain ⟨hd_q, hbd_q⟩ := hδ hdist
    have hlin : HasDerivAt (fun s : ℝ => p + s • h) h τ := by
      simpa using ((hasDerivAt_id τ).smul_const h).const_add p
    have hdF : HasDerivAt (fun s : ℝ => F (p + s • h)) (fderiv ℝ F (p + τ • h) h) τ := by
      simpa [Function.comp_def] using hd_q.hasFDerivAt.comp_hasDerivAt τ hlin
    have hd1 : HasDerivAt (fun s : ℝ => s * (fderiv ℝ F p h)) (fderiv ℝ F p h) τ := by
      simpa using (hasDerivAt_id τ).mul_const (fderiv ℝ F p h)
    have hd2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2 * (hessCLM3 F p h h))
        (τ * (hessCLM3 F p h h)) τ := by
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * τ) τ := by
        simpa using (hasDerivAt_id τ).fun_pow 2
      refine ((hp2.const_mul (1 / 2 : ℝ)).mul_const (hessCLM3 F p h h)).congr_deriv ?_
      ring
    have hdφ : HasDerivAt φ
        (((fderiv ℝ F (p + τ • h) : Vec3 →L[ℝ] ℝ) - fderiv ℝ F p -
            hessCLM3 F p (τ • h)) h) τ := by
      dsimp [φ]
      refine (((hdF.fun_sub (hasDerivAt_const τ (F p))).fun_sub hd1).fun_sub hd2).congr_deriv ?_
      simp [map_smul]
    have hnorm_bd :
        ‖((fderiv ℝ F (p + τ • h) : Vec3 →L[ℝ] ℝ) - fderiv ℝ F p -
            hessCLM3 F p (τ • h)) h‖ ≤ η * ‖h‖ ^ 2 := by
      have hsub : p + τ • h - p = τ • h := add_sub_cancel_left p (τ • h)
      rw [hsub] at hbd_q
      calc ‖((fderiv ℝ F (p + τ • h) : Vec3 →L[ℝ] ℝ) - fderiv ℝ F p -
              hessCLM3 F p (τ • h)) h‖
          ≤ ‖(fderiv ℝ F (p + τ • h) : Vec3 →L[ℝ] ℝ) - fderiv ℝ F p -
              hessCLM3 F p (τ • h)‖ * ‖h‖ :=
            ContinuousLinearMap.le_opNorm _ h
        _ ≤ (η * ‖τ • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hbd_q (norm_nonneg h)
        _ = η * (|τ| * ‖h‖ ^ 2) := by rw [norm_smul, Real.norm_eq_abs]; ring
        _ ≤ η * (1 * ‖h‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hη)
            rw [abs_of_nonneg hτ.1]
            exact mul_le_mul_of_nonneg_right hτ.2 (sq_nonneg _)
        _ = η * ‖h‖ ^ 2 := by ring
    exact ⟨hdφ, hnorm_bd⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (C := η * ‖h‖ ^ 2) (s := Icc (0 : ℝ) 1)
    (fun τ hτ => (hφ_deriv τ hτ).1.hasDerivWithinAt)
    (fun τ hτ => (hφ_deriv τ hτ).2)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = F (p + h) - F p - fderiv ℝ F p h -
      (1 / 2 : ℝ) * hessCLM3 F p h h := by simp [φ]
  rw [hφ1, hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  norm_num at hmv
  exact hmv

/-- Euclidean gradient vector `∇F(p) ∈ ℝ³`. -/
def gradVec3 (F : Vec3 → ℝ) (p : Vec3) : Vec3 :=
  ∑ a : Fin 3, pderiv3 a F p • basisVec3 a

@[simp] lemma gradVec3_apply (F : Vec3 → ℝ) (p : Vec3) (a : Fin 3) :
    gradVec3 F p a = pderiv3 a F p := by
  fin_cases a <;> simp [gradVec3, Fin.sum_univ_three, basisVec3]

private lemma norm_sq_gradVec3 (F : Vec3 → ℝ) (p : Vec3) :
    ‖gradVec3 F p‖ ^ 2 = ∑ a : Fin 3, (pderiv3 a F p) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [gradVec3_apply, Real.norm_eq_abs, sq_abs]

private lemma fderiv_eq_dot_gradVec3 (F : Vec3 → ℝ) (p v : Vec3) :
    fderiv ℝ F p v = ∑ a : Fin 3, gradVec3 F p a * v a := by
  rw [fderiv_apply_eq_sum_pderiv3]
  refine Finset.sum_congr rfl fun a _ => by rw [gradVec3_apply]; ring

/-- Quadratic tangent-probe lemma on `{F = 0}` via the 1D intermediate value theorem. -/
private lemma tangent_probe_level_set3
    {F : Vec3 → ℝ} {p : Vec3}
    (hFp0 : F p = 0)
    (hF_cd : ContDiffAt ℝ 2 F p)
    (hreg : ∑ a : Fin 3, (pderiv3 a F p) ^ 2 ≠ 0)
    (v : Vec3) (hvw : (∑ a : Fin 3, gradVec3 F p a * v a) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0, ∀ t : ℝ, t ≠ 0 → |t| < t₀ →
      ∃ s : ℝ,
        |s + (1 / 2 : ℝ) * hessCLM3 F p v v * t ^ 2| ≤ ε * t ^ 2 ∧
        F (p + t • v + (s / ‖gradVec3 F p‖ ^ 2) • gradVec3 F p) = 0 := by
  have hw_sq_pos : 0 < ‖gradVec3 F p‖ ^ 2 := by
    rw [norm_sq_gradVec3]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) (Ne.symm hreg)
  have hw_ne : ‖gradVec3 F p‖ ^ 2 ≠ 0 := ne_of_gt hw_sq_pos
  have hF_cont : ∀ᶠ q in 𝓝 p, ContinuousAt F q :=
    (hF_cd.eventually (by simp)).mono fun q hq => hq.continuousAt
  rcases Metric.eventually_nhds_iff.mp hF_cont with ⟨δc, hδc_pos, hδc⟩
  obtain ⟨qF, hqF⟩ : ∃ qF : ℝ, qF = hessCLM3 F p v v := ⟨_, rfl⟩
  obtain ⟨nvec, hnvec⟩ : ∃ nvec : Vec3, nvec = (‖gradVec3 F p‖ ^ 2)⁻¹ • gradVec3 F p := ⟨_, rfl⟩
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = ‖v‖ + (|qF| / 2 + ε) * ‖nvec‖ + 1 := ⟨_, rfl⟩
  have hK_pos : 0 < K := by rw [hK_def]; positivity
  obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, M2 = ‖hessCLM3 F p‖ := ⟨_, rfl⟩
  have hM2_nn : 0 ≤ M2 := by rw [hM2]; exact norm_nonneg (hessCLM3 F p)
  let η : ℝ := ε / (2 * K ^ 2)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δt, hδt_pos, hTayF⟩ := contDiff2_peano_taylor3 hF_cd hη_pos
  obtain ⟨B_lin, hB_def⟩ : ∃ B_lin : ℝ, B_lin = (|qF| / 2 + ε) * ‖nvec‖ := ⟨_, rfl⟩
  have hB_nn : 0 ≤ B_lin := by rw [hB_def]; positivity
  obtain ⟨C_cross, hCc_def⟩ :
      ∃ C_cross : ℝ, C_cross = (M2 + 1) * (2 * ‖v‖ * B_lin + B_lin ^ 2 + 1) := ⟨_, rfl⟩
  have hCc_pos : 0 < C_cross := by rw [hCc_def]; positivity
  obtain ⟨t₀, ht₀_pos, ht₀_1, ht₀_δt, ht₀_δc, ht₀_cc⟩ :=
    exists_pos_lt_four zero_lt_one (div_pos hδt_pos (by positivity : 0 < 2 * K))
      (div_pos hδc_pos (by positivity : 0 < 2 * K))
      (div_pos hε (by positivity : 0 < 2 * C_cross))
  refine ⟨t₀, ht₀_pos, fun t ht_ne ht_lt => ?_⟩
  have ht1 : |t| < 1 := lt_trans ht_lt ht₀_1
  have ht_δt : |t| < δt / (2 * K) := lt_trans ht_lt ht₀_δt
  have ht_δc : |t| < δc / (2 * K) := lt_trans ht_lt ht₀_δc
  have ht_cc : |t| < ε / (2 * C_cross) := lt_trans ht_lt ht₀_cc
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne
  let s_mid : ℝ := -(1 / 2 : ℝ) * qF * t ^ 2
  let s_lo : ℝ := s_mid - ε * t ^ 2
  let s_hi : ℝ := s_mid + ε * t ^ 2
  have hlo_le_hi : s_lo ≤ s_hi := by dsimp [s_lo, s_hi]; nlinarith
  have hs_abs_of_mem : ∀ s ∈ Icc s_lo s_hi, |s| ≤ (|qF| / 2 + ε) * t ^ 2 := by
    intro s hs
    rw [abs_le]
    dsimp [s_lo, s_hi, s_mid] at hs
    constructor <;> nlinarith [hs.1, hs.2, neg_abs_le qF, le_abs_self qF]
  have hnorm_h : ∀ s ∈ Icc s_lo s_hi, ‖t • v + s • nvec‖ ≤ K * |t| := by
    intro s hs
    have hs_abs := hs_abs_of_mem s hs
    calc ‖t • v + s • nvec‖
        ≤ ‖t • v‖ + ‖s • nvec‖ := norm_add_le _ _
      _ = |t| * ‖v‖ + |s| * ‖nvec‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |t| * ‖v‖ + ((|qF| / 2 + ε) * t ^ 2) * ‖nvec‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hs_abs (norm_nonneg _)) _
      _ = |t| * (‖v‖ + (|qF| / 2 + ε) * ‖nvec‖ * |t|) := by
          rw [← sq_abs t]; ring
      _ ≤ K * |t| := by
          rw [hK_def]
          have : (|qF| / 2 + ε) * ‖nvec‖ * |t| ≤ (|qF| / 2 + ε) * ‖nvec‖ * 1 :=
            mul_le_mul_of_nonneg_left (le_of_lt ht1) (by positivity)
          nlinarith [abs_nonneg t]
  have heval_F : ∀ s ∈ Icc s_lo s_hi,
      |F (p + (t • v + s • nvec)) - (s - s_mid)| < ε * t ^ 2 := by
    intro s hs
    let h : Vec3 := t • v + s • nvec
    have hh_lt : ‖h‖ < δt := by
      calc ‖h‖ ≤ K * |t| := hnorm_h s hs
        _ < K * (δt / (2 * K)) := mul_lt_mul_of_pos_left ht_δt hK_pos
        _ = δt / 2 := by have : K ≠ 0 := ne_of_gt hK_pos; field_simp
        _ < δt := by linarith
    have hT := hTayF h hh_lt
    have hlin_h : fderiv ℝ F p h = s := by
      rw [fderiv_eq_dot_gradVec3]
      have hsplit : (∑ a : Fin 3, gradVec3 F p a * h a) =
          t * (∑ a : Fin 3, gradVec3 F p a * v a) +
          (s * (‖gradVec3 F p‖ ^ 2)⁻¹) * (∑ a : Fin 3, (gradVec3 F p a) ^ 2) := by
        dsimp [h]
        rw [hnvec, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        change gradVec3 F p a * (t * v a + s * ((‖gradVec3 F p‖ ^ 2)⁻¹ * gradVec3 F p a)) = _
        ring
      have hnorm_w : ∑ a : Fin 3, (gradVec3 F p a) ^ 2 = ‖gradVec3 F p‖ ^ 2 := by
        rw [norm_sq_gradVec3]
        refine Finset.sum_congr rfl fun a _ => by rw [gradVec3_apply]
      rw [hsplit, hvw, mul_zero, zero_add, hnorm_w, mul_assoc, inv_mul_cancel₀ hw_ne, mul_one]
    have hquad_diff :
        |(1 / 2 : ℝ) * hessCLM3 F p h h - (1 / 2 : ℝ) * qF * t ^ 2| <
          (ε / 2) * t ^ 2 := by
      let L2 := hessCLM3 F p
      have hexp : L2 h h - qF * t ^ 2 =
          t * s * (L2 v nvec + L2 nvec v) + s ^ 2 * L2 nvec nvec := by
        dsimp [h, L2]; rw [hqF]
        simp only [map_add, map_smul, _root_.add_apply,
          _root_.smul_apply, smul_eq_mul]
        ring
      have hbound_op : ∀ x y : Vec3, |L2 x y| ≤ M2 * ‖x‖ * ‖y‖ := by
        intro x y
        calc |L2 x y| = ‖L2 x y‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖L2 x‖ * ‖y‖ := ContinuousLinearMap.le_opNorm (L2 x) y
          _ ≤ (‖L2‖ * ‖x‖) * ‖y‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm L2 x) (norm_nonneg y)
          _ = M2 * ‖x‖ * ‖y‖ := by rw [← hM2]
      have hs_B : |s| * ‖nvec‖ ≤ B_lin * t ^ 2 := by
        rw [hB_def]
        calc |s| * ‖nvec‖ ≤ ((|qF| / 2 + ε) * t ^ 2) * ‖nvec‖ :=
              mul_le_mul_of_nonneg_right (hs_abs_of_mem s hs) (norm_nonneg _)
          _ = (|qF| / 2 + ε) * ‖nvec‖ * t ^ 2 := by ring
      have hdiff_abs : |L2 h h - qF * t ^ 2| ≤ C_cross * |t| * t ^ 2 := by
        rw [hexp]
        have h12 : |L2 v nvec + L2 nvec v| ≤ 2 * M2 * ‖v‖ * ‖nvec‖ := by
          calc |L2 v nvec + L2 nvec v| ≤ |L2 v nvec| + |L2 nvec v| := abs_add_le _ _
            _ ≤ M2 * ‖v‖ * ‖nvec‖ + M2 * ‖nvec‖ * ‖v‖ :=
                add_le_add (hbound_op v nvec) (hbound_op nvec v)
            _ = 2 * M2 * ‖v‖ * ‖nvec‖ := by ring
        calc |t * s * (L2 v nvec + L2 nvec v) + s ^ 2 * L2 nvec nvec|
            ≤ |t * s * (L2 v nvec + L2 nvec v)| + |s ^ 2 * L2 nvec nvec| := abs_add_le _ _
          _ = |t| * |s| * |L2 v nvec + L2 nvec v| + |s| ^ 2 * |L2 nvec nvec| := by
              rw [abs_mul, abs_mul, abs_mul, abs_pow]
          _ ≤ |t| * |s| * (2 * M2 * ‖v‖ * ‖nvec‖) +
              |s| ^ 2 * (M2 * ‖nvec‖ * ‖nvec‖) :=
              add_le_add
                (mul_le_mul_of_nonneg_left h12 (by positivity))
                (mul_le_mul_of_nonneg_left (hbound_op nvec nvec) (sq_nonneg _))
          _ = M2 * (2 * ‖v‖ * (|s| * ‖nvec‖) * |t| + (|s| * ‖nvec‖) ^ 2) := by ring
          _ ≤ M2 * (2 * ‖v‖ * (B_lin * t ^ 2) * |t| + (B_lin * t ^ 2) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ hM2_nn
              exact add_le_add
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hs_B (by positivity)) (abs_nonneg t))
                (pow_le_pow_left₀ (by positivity) hs_B 2)
          _ = M2 * (2 * ‖v‖ * B_lin + B_lin ^ 2 * |t|) * |t| * t ^ 2 := by
              have h4 : t ^ 4 = |t| ^ 2 * t ^ 2 := by rw [sq_abs]; ring
              calc M2 * (2 * ‖v‖ * (B_lin * t ^ 2) * |t| + (B_lin * t ^ 2) ^ 2)
                  = M2 * (2 * ‖v‖ * B_lin * |t| * t ^ 2 + B_lin ^ 2 * t ^ 4) := by ring
                _ = M2 * (2 * ‖v‖ * B_lin * |t| * t ^ 2 + B_lin ^ 2 * (|t| ^ 2 * t ^ 2)) := by rw [h4]
                _ = M2 * (2 * ‖v‖ * B_lin + B_lin ^ 2 * |t|) * |t| * t ^ 2 := by ring
          _ ≤ C_cross * |t| * t ^ 2 := by
              have ht_le1 : B_lin ^ 2 * |t| ≤ B_lin ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left (le_of_lt ht1) (sq_nonneg _)
              have hsub1 : M2 * (2 * ‖v‖ * B_lin + B_lin ^ 2 * |t|) ≤ C_cross := by
                rw [hCc_def]
                calc M2 * (2 * ‖v‖ * B_lin + B_lin ^ 2 * |t|)
                    ≤ (M2 + 1) * (2 * ‖v‖ * B_lin + B_lin ^ 2 * |t|) :=
                      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                  _ ≤ (M2 + 1) * (2 * ‖v‖ * B_lin + B_lin ^ 2 + 1) :=
                      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsub1 (abs_nonneg t)) (sq_nonneg t)
      have hcc_lt : C_cross * |t| < ε / 2 := by
        have := mul_lt_mul_of_pos_left ht_cc hCc_pos
        have hCc_ne : C_cross ≠ 0 := ne_of_gt hCc_pos
        have heq : C_cross * (ε / (2 * C_cross)) = ε / 2 := by field_simp
        linarith
      calc |(1 / 2 : ℝ) * L2 h h - (1 / 2 : ℝ) * qF * t ^ 2|
          = (1 / 2 : ℝ) * |L2 h h - qF * t ^ 2| := by
              rw [mul_assoc (1 / 2 : ℝ) qF (t ^ 2), ← mul_sub, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ (1 / 2 : ℝ) * (C_cross * |t| * t ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff_abs (by norm_num)
        _ < (1 / 2 : ℝ) * ((ε / 2) * t ^ 2) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hcc_lt ht2_pos) (by norm_num)
        _ < (ε / 2) * t ^ 2 := by
            have hpos : 0 < (ε / 2) * t ^ 2 := mul_pos (half_pos hε) ht2_pos
            linarith
    have hpeano_bd : η * ‖h‖ ^ 2 ≤ (ε / 2) * t ^ 2 := by
      have hsq : ‖h‖ ^ 2 ≤ K ^ 2 * t ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg h) (hnorm_h s hs) 2
        rwa [mul_pow, sq_abs] at this
      calc η * ‖h‖ ^ 2 ≤ η * (K ^ 2 * t ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (le_of_lt hη_pos)
        _ = (ε / 2) * t ^ 2 := by
            dsimp [η]; have hK_ne : K ≠ 0 := ne_of_gt hK_pos; field_simp
    rw [hFp0, sub_zero, hlin_h] at hT
    have hsplit_err :
        F (p + h) - (s - s_mid) =
          (F (p + h) - s - (1 / 2 : ℝ) * hessCLM3 F p h h) +
          ((1 / 2 : ℝ) * hessCLM3 F p h h - (1 / 2 : ℝ) * qF * t ^ 2) := by
      dsimp [s_mid]; ring
    rw [hsplit_err]
    calc |(F (p + h) - s - (1 / 2 : ℝ) * hessCLM3 F p h h) +
            ((1 / 2 : ℝ) * hessCLM3 F p h h - (1 / 2 : ℝ) * qF * t ^ 2)|
        ≤ |F (p + h) - s - (1 / 2 : ℝ) * hessCLM3 F p h h| +
          |(1 / 2 : ℝ) * hessCLM3 F p h h - (1 / 2 : ℝ) * qF * t ^ 2| :=
          abs_add_le _ _
      _ < (ε / 2) * t ^ 2 + (ε / 2) * t ^ 2 :=
          add_lt_add_of_le_of_lt (le_trans hT hpeano_bd) hquad_diff
      _ = ε * t ^ 2 := by ring
  have hFlo : F (p + (t • v + s_lo • nvec)) < 0 := by
    have h := abs_lt.mp (heval_F s_lo ⟨le_rfl, hlo_le_hi⟩)
    dsimp [s_lo] at h; linarith
  have hFhi : 0 < F (p + (t • v + s_hi • nvec)) := by
    have h := abs_lt.mp (heval_F s_hi ⟨hlo_le_hi, le_rfl⟩)
    dsimp [s_hi] at h; linarith
  have hcont_s : ContinuousOn (fun s : ℝ => F (p + (t • v + s • nvec))) (Icc s_lo s_hi) := by
    intro s hs
    have hdist : dist (p + (t • v + s • nvec)) p < δc := by
      rw [dist_eq_norm, add_sub_cancel_left]
      calc ‖t • v + s • nvec‖ ≤ K * |t| := hnorm_h s hs
        _ < K * (δc / (2 * K)) := mul_lt_mul_of_pos_left ht_δc hK_pos
        _ = δc / 2 := by have : K ≠ 0 := ne_of_gt hK_pos; field_simp
        _ < δc := by linarith
    have hc_map : Continuous (fun r : ℝ => p + (t • v + r • nvec)) :=
      continuous_const.add (continuous_const.add (continuous_id.smul continuous_const))
    exact (ContinuousAt.comp (g := F) (f := fun r : ℝ => p + (t • v + r • nvec))
      (hδc hdist) hc_map.continuousAt).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (F (p + (t • v + s_lo • nvec))) (F (p + (t • v + s_hi • nvec))) :=
    ⟨le_of_lt hFlo, le_of_lt hFhi⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hlo_le_hi hcont_s h0_mem
  refine ⟨s, ?_, ?_⟩
  · rw [← hqF, abs_le]
    dsimp [s_lo, s_hi, s_mid] at hs_mem ⊢
    constructor <;> linarith [hs_mem.1, hs_mem.2]
  · have hadd : p + t • v + (s / ‖gradVec3 F p‖ ^ 2) • gradVec3 F p =
        p + (t • v + s • nvec) := by
      rw [hnvec, smul_smul, div_eq_mul_inv, add_assoc]
    rwa [hadd]

/-- First-order Lagrange multiplier alignment at a constrained maximum of `Φ` on `{F = 0}`. -/
private lemma first_order_constrained_max3
    {F Φ : Vec3 → ℝ} {p : Vec3}
    (hFp0 : F p = 0)
    (hF_cd : ContDiffAt ℝ 2 F p)
    (hΦ_diff : DifferentiableAt ℝ Φ p)
    (hreg : ∑ a : Fin 3, (pderiv3 a F p) ^ 2 ≠ 0)
    (hmax : ∀ x : Vec3, F x = 0 → Φ x ≤ Φ p) :
    gradVec3 Φ p =
      (((∑ a : Fin 3, gradVec3 Φ p a * gradVec3 F p a) / ‖gradVec3 F p‖ ^ 2) : ℝ) •
        gradVec3 F p := by
  let w := gradVec3 F p
  let u := gradVec3 Φ p
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := by
    dsimp [w]; rw [norm_sq_gradVec3]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) (Ne.symm hreg)
  have hw_ne : ‖w‖ ^ 2 ≠ 0 := ne_of_gt hw_sq_pos
  have huv_zero : ∀ v : Vec3, (∑ a : Fin 3, w a * v a) = 0 →
      (∑ a : Fin 3, u a * v a) = 0 := by
    intro v hvw
    by_contra hne
    obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = ∑ a : Fin 3, u a * v a := ⟨_, rfl⟩
    have hA_ne : A ≠ 0 := by rwa [hA_def]
    have hA_pos : 0 < |A| := abs_pos.mpr hA_ne
    obtain ⟨t₀, ht₀_pos, hpr⟩ := tangent_probe_level_set3 hFp0 hF_cd hreg v hvw zero_lt_one
    have hdΦ : HasFDerivAt Φ (fderiv ℝ Φ p) p := hΦ_diff.hasFDerivAt
    obtain ⟨nvec, hnvec⟩ : ∃ nvec : Vec3, nvec = (‖w‖ ^ 2)⁻¹ • w := ⟨_, rfl⟩
    obtain ⟨qF, hqF⟩ : ∃ qF : ℝ, qF = hessCLM3 F p v v := ⟨_, rfl⟩
    obtain ⟨K₁, hK₁_def⟩ : ∃ K₁ : ℝ, K₁ = ‖v‖ + (|qF| / 2 + 1) * ‖nvec‖ + 1 := ⟨_, rfl⟩
    have hK₁_pos : 0 < K₁ := by rw [hK₁_def]; positivity
    have hloΦ := hdΦ.isLittleO.bound (show 0 < |A| / (4 * K₁) by positivity)
    rcases Metric.eventually_nhds_iff.mp hloΦ with ⟨δΦ, hδΦ_pos, hδΦ⟩
    obtain ⟨B_u, hBu_def⟩ : ∃ B_u : ℝ, B_u = (|qF| / 2 + 1) * ‖u‖ * ‖nvec‖ + 1 := ⟨_, rfl⟩
    have hBu_pos : 0 < B_u := by rw [hBu_def]; positivity
    obtain ⟨r_mag, hr_pos, hr_t₀, hr_half, hr_δ, hr_Bu⟩ :=
      exists_pos_lt_four ht₀_pos (by norm_num : (0 : ℝ) < 1 / 2)
        (div_pos hδΦ_pos (by positivity : 0 < 2 * K₁))
        (div_pos hA_pos (by positivity : 0 < 4 * B_u))
    let t_star : ℝ := (if 0 < A then 1 else -1) * r_mag
    have ht_abs : |t_star| = r_mag := by
      dsimp [t_star]; split_ifs <;> simp [abs_of_pos hr_pos]
    have ht_ne : t_star ≠ 0 := fun h => by
      rw [h, abs_zero] at ht_abs; linarith
    have ht_lt_t₀ : |t_star| < t₀ := by rwa [ht_abs]
    obtain ⟨s, hs_bd, hFs0⟩ := hpr t_star ht_ne ht_lt_t₀
    rw [← hqF] at hs_bd
    have hΦ_le : Φ (p + (t_star • v + s • nvec)) ≤ Φ p := by
      have hadd : p + (t_star • v + s • nvec) = p + t_star • v + (s / ‖w‖ ^ 2) • w := by
        rw [hnvec, smul_smul, div_eq_mul_inv, add_assoc]
      rw [hadd]; exact hmax _ hFs0
    have hs_abs : |s| ≤ (|qF| / 2 + 1) * r_mag ^ 2 := by
      have h1 := abs_sub_abs_le_abs_sub s (-(1 / 2 : ℝ) * qF * t_star ^ 2)
      have h2 : t_star ^ 2 = r_mag ^ 2 := by rw [← sq_abs t_star, ht_abs]
      have hsub : s - (-(1 / 2 : ℝ) * qF * t_star ^ 2) = s + (1 / 2 : ℝ) * qF * t_star ^ 2 := by
        ring
      have habs_neg : |-(1 / 2 : ℝ) * qF * t_star ^ 2| = (1 / 2 : ℝ) * |qF| * r_mag ^ 2 := by
        rw [h2, show -(1 / 2 : ℝ) * qF * r_mag ^ 2 = -((1 / 2 : ℝ) * qF * r_mag ^ 2) by ring,
          abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (sq_nonneg r_mag)]
      rw [hsub, habs_neg, h2] at h1
      rw [h2] at hs_bd
      linarith
    have hh_norm : ‖t_star • v + s • nvec‖ ≤ K₁ * r_mag := by
      have hr2_le : r_mag ^ 2 ≤ r_mag := by nlinarith
      have hC_nn : 0 ≤ (|qF| / 2 + 1) * ‖nvec‖ := by positivity
      have hsub : ((|qF| / 2 + 1) * r_mag ^ 2) * ‖nvec‖ ≤
          ((|qF| / 2 + 1) * ‖nvec‖) * r_mag := by
        calc ((|qF| / 2 + 1) * r_mag ^ 2) * ‖nvec‖
            = ((|qF| / 2 + 1) * ‖nvec‖) * r_mag ^ 2 := by ring
          _ ≤ ((|qF| / 2 + 1) * ‖nvec‖) * r_mag := mul_le_mul_of_nonneg_left hr2_le hC_nn
      calc ‖t_star • v + s • nvec‖ ≤ ‖t_star • v‖ + ‖s • nvec‖ := norm_add_le _ _
        _ = r_mag * ‖v‖ + |s| * ‖nvec‖ := by
            simp [norm_smul, Real.norm_eq_abs, ht_abs]
        _ ≤ r_mag * ‖v‖ + ((|qF| / 2 + 1) * r_mag ^ 2) * ‖nvec‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_right hs_abs (norm_nonneg _)) _
        _ ≤ K₁ * r_mag := by rw [hK₁_def]; linarith
    have hdistΦ : dist (p + (t_star • v + s • nvec)) p < δΦ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      calc ‖t_star • v + s • nvec‖ ≤ K₁ * r_mag := hh_norm
        _ < K₁ * (δΦ / (2 * K₁)) := mul_lt_mul_of_pos_left hr_δ hK₁_pos
        _ = δΦ / 2 := by have : K₁ ≠ 0 := ne_of_gt hK₁_pos; field_simp
        _ < δΦ := by linarith
    have herr := hδΦ hdistΦ
    rw [add_sub_cancel_left, Real.norm_eq_abs] at herr
    have hlinΦ : fderiv ℝ Φ p (t_star • v + s • nvec) =
        |A| * r_mag + s * (fderiv ℝ Φ p nvec) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, fderiv_eq_dot_gradVec3 Φ p v]
      change t_star * (∑ a : Fin 3, u a * v a) + s * fderiv ℝ Φ p nvec =
        |A| * r_mag + s * fderiv ℝ Φ p nvec
      rw [← hA_def]
      have htA : t_star * A = |A| * r_mag := by
        dsimp [t_star]
        split_ifs with hAp
        · rw [abs_of_pos hAp]; ring
        · have hAn : A < 0 := lt_of_le_of_ne (not_lt.mp hAp) hA_ne
          rw [abs_of_neg hAn]; ring
      rw [htA]
    have hs_term : |s * fderiv ℝ Φ p nvec| ≤ (|A| / 4) * r_mag := by
      have hfn : |fderiv ℝ Φ p nvec| ≤ ‖u‖ * ‖nvec‖ := by
        rw [fderiv_eq_dot_gradVec3]
        calc |∑ a : Fin 3, u a * nvec a| = |inner ℝ u nvec| := by
              congr 1; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
          _ ≤ ‖u‖ * ‖nvec‖ := abs_real_inner_le_norm u nvec
      calc |s * fderiv ℝ Φ p nvec| = |s| * |fderiv ℝ Φ p nvec| := abs_mul _ _
        _ ≤ ((|qF| / 2 + 1) * r_mag ^ 2) * (‖u‖ * ‖nvec‖) :=
            mul_le_mul hs_abs hfn (abs_nonneg _) (by positivity)
        _ ≤ B_u * r_mag ^ 2 := by rw [hBu_def]; nlinarith
        _ = (B_u * r_mag) * r_mag := by ring
        _ ≤ (B_u * (|A| / (4 * B_u))) * r_mag :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_of_lt hr_Bu) (le_of_lt hBu_pos)) (le_of_lt hr_pos)
        _ = (|A| / 4) * r_mag := by have : B_u ≠ 0 := ne_of_gt hBu_pos; field_simp
    have herr_bd : |Φ (p + (t_star • v + s • nvec)) - Φ p -
        fderiv ℝ Φ p (t_star • v + s • nvec)| ≤ (|A| / 4) * r_mag := by
      calc |Φ (p + (t_star • v + s • nvec)) - Φ p - fderiv ℝ Φ p (t_star • v + s • nvec)|
          ≤ (|A| / (4 * K₁)) * ‖t_star • v + s • nvec‖ := herr
        _ ≤ (|A| / (4 * K₁)) * (K₁ * r_mag) :=
            mul_le_mul_of_nonneg_left hh_norm (by positivity)
        _ = (|A| / 4) * r_mag := by have : K₁ ≠ 0 := ne_of_gt hK₁_pos; field_simp
    rw [hlinΦ] at herr_bd
    have h1 := (abs_le.mp herr_bd).1
    have h2 := (abs_le.mp hs_term).1
    nlinarith [hΦ_le]
  let α : ℝ := (∑ a : Fin 3, u a * w a) / ‖w‖ ^ 2
  let z : Vec3 := u - α • w
  have hzw : ∑ a : Fin 3, w a * z a = 0 := by
    have : ∑ a : Fin 3, w a * (u a - α * w a) =
        (∑ a : Fin 3, u a * w a) - α * (∑ a : Fin 3, (w a) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hw2 : ∑ a : Fin 3, (w a) ^ 2 = ‖w‖ ^ 2 := by
      dsimp [w]; rw [norm_sq_gradVec3]
      refine Finset.sum_congr rfl fun a _ => by rw [gradVec3_apply]
    change ∑ a : Fin 3, w a * (u a - α * w a) = 0
    rw [this, hw2]
    dsimp [α]; rw [div_mul_cancel₀ _ hw_ne, sub_self]
  have hzu : ∑ a : Fin 3, u a * z a = 0 := huv_zero z hzw
  have hzz : ∑ a : Fin 3, (z a) ^ 2 = 0 := by
    have : ∑ a : Fin 3, (z a) ^ 2 =
        (∑ a : Fin 3, u a * z a) - α * (∑ a : Fin 3, w a * z a) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (u a - α * w a) ^ 2 = u a * (u a - α * w a) - α * (w a * (u a - α * w a))
      ring
    rw [this, hzu, hzw]; ring
  simp only [Fin.sum_univ_three] at hzz
  ext i
  have h0 : z i = 0 := by
    fin_cases i <;>
      (dsimp; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)])
  have hsub0 : u i - α * w i = 0 := h0
  change u i = α * w i
  linarith

/-- Second-order constrained maximum lemma on `{F = 0}`: if `Φ` is maximized on `{F = 0}` at `p`
where `F` and `Φ` are `C²` and `∇F(p) ≠ 0`, then `∇Φ(p) = α • ∇F(p)` for
`α = ⟨∇Φ(p), ∇F(p)⟩ / ‖∇F(p)‖²` and `D²Φ(p)(v, v) ≤ α D²F(p)(v, v)` for every `v ⊥ ∇F(p)`. -/
private lemma second_order_constrained_max3
    {F Φ : Vec3 → ℝ} {p : Vec3}
    (hFp0 : F p = 0)
    (hF_cd : ContDiffAt ℝ 2 F p)
    (hΦ_cd : ContDiffAt ℝ 2 Φ p)
    (hreg : ∑ a : Fin 3, (pderiv3 a F p) ^ 2 ≠ 0)
    (hmax : ∀ x : Vec3, F x = 0 → Φ x ≤ Φ p) :
    let w := gradVec3 F p
    let u := gradVec3 Φ p
    let α := (∑ a : Fin 3, u a * w a) / ‖w‖ ^ 2
    u = α • w ∧
    ∀ v : Vec3, (∑ a : Fin 3, w a * v a) = 0 →
      hessCLM3 Φ p v v ≤ α * hessCLM3 F p v v := by
  intro w u α
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := by
    dsimp [w]; rw [norm_sq_gradVec3]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) (Ne.symm hreg)
  have hw_ne : ‖w‖ ^ 2 ≠ 0 := ne_of_gt hw_sq_pos
  have hu_eq : u = α • w :=
    first_order_constrained_max3 hFp0 hF_cd (hΦ_cd.differentiableAt (by simp)) hreg hmax
  refine ⟨hu_eq, fun v hvw => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨Δ, hΔ_def⟩ :
      ∃ Δ : ℝ, Δ = hessCLM3 Φ p v v - α * hessCLM3 F p v v := ⟨_, rfl⟩
  have hΔ_pos : 0 < Δ := by rw [hΔ_def]; linarith
  let ε : ℝ := Δ / (4 * (|α| + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨t₀, ht₀_pos, hpr⟩ := tangent_probe_level_set3 hFp0 hF_cd hreg v hvw hε_pos
  obtain ⟨nvec, hnvec⟩ : ∃ nvec : Vec3, nvec = (‖w‖ ^ 2)⁻¹ • w := ⟨_, rfl⟩
  obtain ⟨qF, hqF⟩ : ∃ qF : ℝ, qF = hessCLM3 F p v v := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂_def⟩ : ∃ K₂ : ℝ, K₂ = ‖v‖ + (|qF| / 2 + ε) * ‖nvec‖ + 1 := ⟨_, rfl⟩
  have hK₂_pos : 0 < K₂ := by rw [hK₂_def]; positivity
  let η₂ : ℝ := Δ / (16 * K₂ ^ 2)
  have hη₂_pos : 0 < η₂ := by positivity
  obtain ⟨δΦ2, hδΦ2_pos, hTayΦ⟩ := contDiff2_peano_taylor3 hΦ_cd hη₂_pos
  obtain ⟨M2Φ, hM2Φ⟩ : ∃ M2Φ : ℝ, M2Φ = ‖hessCLM3 Φ p‖ := ⟨_, rfl⟩
  have hM2Φ_nn : 0 ≤ M2Φ := by rw [hM2Φ]; exact norm_nonneg (hessCLM3 Φ p)
  obtain ⟨B₂, hB₂_def⟩ : ∃ B₂ : ℝ, B₂ = (|qF| / 2 + ε) * ‖nvec‖ := ⟨_, rfl⟩
  have hB₂_nn : 0 ≤ B₂ := by rw [hB₂_def]; positivity
  obtain ⟨C₂, hC₂_def⟩ :
      ∃ C₂ : ℝ, C₂ = (M2Φ + 1) * (2 * ‖v‖ * B₂ + B₂ ^ 2 + 1) := ⟨_, rfl⟩
  have hC₂_pos : 0 < C₂ := by rw [hC₂_def]; positivity
  obtain ⟨t, ht_pos, ht_lt_t₀_raw, ht_lt_half, ht_δ, ht_C2_raw⟩ :=
    exists_pos_lt_four ht₀_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (div_pos hδΦ2_pos (by positivity : 0 < 2 * K₂))
      (div_pos hΔ_pos (by positivity : 0 < 8 * C₂))
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht_lt_t₀ : |t| < t₀ := by rwa [abs_of_pos ht_pos]
  obtain ⟨s, hs_bd, hFs0⟩ := hpr t ht_ne ht_lt_t₀
  rw [← hqF] at hs_bd
  let h : Vec3 := t • v + s • nvec
  have hΦ_le : Φ (p + h) ≤ Φ p := by
    have hadd : p + h = p + t • v + (s / ‖w‖ ^ 2) • w := by
      dsimp [h]; rw [hnvec, smul_smul, div_eq_mul_inv, add_assoc]
    rw [hadd]; exact hmax _ hFs0
  have hs_abs : |s| ≤ (|qF| / 2 + ε) * t ^ 2 := by
    have h1 := abs_sub_abs_le_abs_sub s (-(1 / 2 : ℝ) * qF * t ^ 2)
    have hsub : s - (-(1 / 2 : ℝ) * qF * t ^ 2) = s + (1 / 2 : ℝ) * qF * t ^ 2 := by ring
    have habs_neg : |-(1 / 2 : ℝ) * qF * t ^ 2| = (1 / 2 : ℝ) * |qF| * t ^ 2 := by
      rw [show -(1 / 2 : ℝ) * qF * t ^ 2 = -((1 / 2 : ℝ) * qF * t ^ 2) by ring,
        abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (sq_pos_of_pos ht_pos)]
    rw [hsub, habs_neg] at h1
    linarith
  have hh_norm : ‖h‖ ≤ K₂ * t := by
    have ht2_le : t ^ 2 ≤ t := by nlinarith
    have hC_nn : 0 ≤ (|qF| / 2 + ε) * ‖nvec‖ := by positivity
    have hsub : ((|qF| / 2 + ε) * t ^ 2) * ‖nvec‖ ≤ ((|qF| / 2 + ε) * ‖nvec‖) * t := by
      calc ((|qF| / 2 + ε) * t ^ 2) * ‖nvec‖
          = ((|qF| / 2 + ε) * ‖nvec‖) * t ^ 2 := by ring
        _ ≤ ((|qF| / 2 + ε) * ‖nvec‖) * t := mul_le_mul_of_nonneg_left ht2_le hC_nn
    calc ‖h‖ ≤ ‖t • v‖ + ‖s • nvec‖ := norm_add_le _ _
      _ = t * ‖v‖ + |s| * ‖nvec‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      _ ≤ t * ‖v‖ + ((|qF| / 2 + ε) * t ^ 2) * ‖nvec‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hs_abs (norm_nonneg _)) _
      _ ≤ K₂ * t := by rw [hK₂_def]; linarith
  have hh_lt_δ : ‖h‖ < δΦ2 := by
    calc ‖h‖ ≤ K₂ * t := hh_norm
      _ < K₂ * (δΦ2 / (2 * K₂)) := mul_lt_mul_of_pos_left ht_δ hK₂_pos
      _ = δΦ2 / 2 := by have : K₂ ≠ 0 := ne_of_gt hK₂_pos; field_simp
      _ < δΦ2 := by linarith
  have hTΦ := hTayΦ h hh_lt_δ
  have hlinΦ : fderiv ℝ Φ p h = α * s := by
    rw [fderiv_eq_dot_gradVec3]
    change ∑ a : Fin 3, u a * h a = α * s
    rw [hu_eq]
    have hsplit : (∑ a : Fin 3, (α • w) a * (t • v + s • nvec) a) =
        α * (t * (∑ a : Fin 3, w a * v a) +
          (s * (‖w‖ ^ 2)⁻¹) * (∑ a : Fin 3, (w a) ^ 2)) := by
      rw [hnvec, mul_add, ← mul_assoc α t, ← mul_assoc α (s * (‖w‖ ^ 2)⁻¹),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (α * w a) * (t * v a + s * ((‖w‖ ^ 2)⁻¹ * w a)) = _
      ring
    have hw2 : ∑ a : Fin 3, (w a) ^ 2 = ‖w‖ ^ 2 := by
      dsimp [w]; rw [norm_sq_gradVec3]
      refine Finset.sum_congr rfl fun a _ => by rw [gradVec3_apply]
    rw [hsplit, hvw, mul_zero, zero_add, hw2, mul_assoc s, inv_mul_cancel₀ hw_ne, mul_one]
  have hpeano_bd : η₂ * ‖h‖ ^ 2 ≤ (Δ / 16) * t ^ 2 := by
    have hsq : ‖h‖ ^ 2 ≤ K₂ ^ 2 * t ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg h) hh_norm 2
      rwa [mul_pow] at this
    calc η₂ * ‖h‖ ^ 2 ≤ η₂ * (K₂ ^ 2 * t ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (le_of_lt hη₂_pos)
      _ = (Δ / 16) * t ^ 2 := by
          dsimp [η₂]; have : K₂ ≠ 0 := ne_of_gt hK₂_pos; field_simp
  have hquadΦ : |(1 / 2 : ℝ) * hessCLM3 Φ p h h -
      (1 / 2 : ℝ) * hessCLM3 Φ p v v * t ^ 2| ≤ (Δ / 16) * t ^ 2 := by
    let L2 := hessCLM3 Φ p
    have hexp : L2 h h - L2 v v * t ^ 2 =
        t * s * (L2 v nvec + L2 nvec v) + s ^ 2 * L2 nvec nvec := by
      dsimp [h, L2]
      simp only [map_add, map_smul, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul]
      ring
    have hbound_op : ∀ x y : Vec3, |L2 x y| ≤ M2Φ * ‖x‖ * ‖y‖ := by
      intro x y
      calc |L2 x y| = ‖L2 x y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖L2 x‖ * ‖y‖ := ContinuousLinearMap.le_opNorm (L2 x) y
        _ ≤ (‖L2‖ * ‖x‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm L2 x) (norm_nonneg y)
        _ = M2Φ * ‖x‖ * ‖y‖ := by rw [← hM2Φ]
    have hs_B2 : |s| * ‖nvec‖ ≤ B₂ * t ^ 2 := by
      rw [hB₂_def]
      calc |s| * ‖nvec‖ ≤ ((|qF| / 2 + ε) * t ^ 2) * ‖nvec‖ :=
            mul_le_mul_of_nonneg_right hs_abs (norm_nonneg _)
        _ = (|qF| / 2 + ε) * ‖nvec‖ * t ^ 2 := by ring
    have hdiff_abs : |L2 h h - L2 v v * t ^ 2| ≤ C₂ * t * t ^ 2 := by
      rw [hexp]
      have h12 : |L2 v nvec + L2 nvec v| ≤ 2 * M2Φ * ‖v‖ * ‖nvec‖ := by
        calc |L2 v nvec + L2 nvec v| ≤ |L2 v nvec| + |L2 nvec v| := abs_add_le _ _
          _ ≤ M2Φ * ‖v‖ * ‖nvec‖ + M2Φ * ‖nvec‖ * ‖v‖ :=
              add_le_add (hbound_op v nvec) (hbound_op nvec v)
          _ = 2 * M2Φ * ‖v‖ * ‖nvec‖ := by ring
      calc |t * s * (L2 v nvec + L2 nvec v) + s ^ 2 * L2 nvec nvec|
          ≤ |t * s * (L2 v nvec + L2 nvec v)| + |s ^ 2 * L2 nvec nvec| := abs_add_le _ _
        _ = t * |s| * |L2 v nvec + L2 nvec v| + |s| ^ 2 * |L2 nvec nvec| := by
            rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos ht_pos]
        _ ≤ t * |s| * (2 * M2Φ * ‖v‖ * ‖nvec‖) +
            |s| ^ 2 * (M2Φ * ‖nvec‖ * ‖nvec‖) :=
            add_le_add
              (mul_le_mul_of_nonneg_left h12 (by positivity))
              (mul_le_mul_of_nonneg_left (hbound_op nvec nvec) (sq_nonneg _))
        _ = M2Φ * (2 * ‖v‖ * (|s| * ‖nvec‖) * t + (|s| * ‖nvec‖) ^ 2) := by ring
        _ ≤ M2Φ * (2 * ‖v‖ * (B₂ * t ^ 2) * t + (B₂ * t ^ 2) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hM2Φ_nn
            exact add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hs_B2 (by positivity)) (le_of_lt ht_pos))
              (pow_le_pow_left₀ (by positivity) hs_B2 2)
        _ ≤ C₂ * t * t ^ 2 := by
            have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
            have ht_le1 : B₂ ^ 2 * t ≤ B₂ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            have hsub1 : M2Φ * (2 * ‖v‖ * B₂ + B₂ ^ 2 * t) ≤ C₂ := by
              rw [hC₂_def]
              calc M2Φ * (2 * ‖v‖ * B₂ + B₂ ^ 2 * t)
                  ≤ (M2Φ + 1) * (2 * ‖v‖ * B₂ + B₂ ^ 2 * t) :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                _ ≤ (M2Φ + 1) * (2 * ‖v‖ * B₂ + B₂ ^ 2 + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            calc M2Φ * (2 * ‖v‖ * (B₂ * t ^ 2) * t + (B₂ * t ^ 2) ^ 2)
                = M2Φ * (2 * ‖v‖ * B₂ + B₂ ^ 2 * t) * t * t ^ 2 := by ring
              _ ≤ C₂ * t * t ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hsub1 (le_of_lt ht_pos)) (le_of_lt ht2_pos)
    have ht_C2 : C₂ * t ≤ Δ / 8 := by
      have := mul_lt_mul_of_pos_left ht_C2_raw hC₂_pos
      have hC₂_ne : C₂ ≠ 0 := ne_of_gt hC₂_pos
      have heq : C₂ * (Δ / (8 * C₂)) = Δ / 8 := by field_simp
      linarith
    calc |(1 / 2 : ℝ) * L2 h h - (1 / 2 : ℝ) * L2 v v * t ^ 2|
        = (1 / 2 : ℝ) * |L2 h h - L2 v v * t ^ 2| := by
            rw [mul_assoc (1 / 2 : ℝ) (L2 v v) (t ^ 2), ← mul_sub, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (C₂ * t * t ^ 2) := mul_le_mul_of_nonneg_left hdiff_abs (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((Δ / 8) * t ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ht_C2 (sq_nonneg t)) (by norm_num)
      _ = (Δ / 16) * t ^ 2 := by ring
  have hαs_bd : |α * s + (1 / 2 : ℝ) * α * qF * t ^ 2| ≤ (Δ / 4) * t ^ 2 := by
    have : α * s + (1 / 2 : ℝ) * α * qF * t ^ 2 = α * (s + (1 / 2 : ℝ) * qF * t ^ 2) := by ring
    rw [this, abs_mul]
    calc |α| * |s + (1 / 2 : ℝ) * qF * t ^ 2|
        ≤ |α| * (ε * t ^ 2) := mul_le_mul_of_nonneg_left hs_bd (abs_nonneg α)
      _ ≤ (|α| + 1) * (ε * t ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Δ / 4) * t ^ 2 := by
          have hden : |α| + 1 ≠ 0 := by positivity
          dsimp [ε]; field_simp [hden]
  rw [hlinΦ] at hTΦ
  have hT_lo := (abs_le.mp (le_trans hTΦ hpeano_bd)).1
  have hQ_lo := (abs_le.mp hquadΦ).1
  have hS_lo := (abs_le.mp hαs_bd).1
  have hpos_Δt : 0 < Δ * t ^ 2 := mul_pos hΔ_pos (sq_pos_of_pos ht_pos)
  have hmain : (1 / 2 : ℝ) * (Δ * t ^ 2) =
      (1 / 2 : ℝ) * hessCLM3 Φ p v v * t ^ 2 - (1 / 2 : ℝ) * α * qF * t ^ 2 := by
    rw [hΔ_def, hqF]; ring
  linarith

/-! ### 3. Universal 3D Riemannian barrier non-trapping theorem -/

/-- **Universal 3D Riemannian barrier maximum principle for closed 2-surfaces**:
If a compact embedded `C²` closed `2`-surface `S : ClosedSurface3` attains its maximum of a `C²`
barrier function `Φ : ℝ³ → ℝ` at `p ∈ S.carrier` where `(g p).PosDef`, `∇Φ(p) ≠ 0`, and
`0 ≤ surfaceTrace3 g k Φ p + meanCurvature3 g Φ p`, then `S` cannot be a trapped surface in
`(Ω, g, k)` (independent of the topology, convexity, or orientation sign of `S`). -/
theorem no_trapped_surface_of_barrier_max3
    {g k : Sym2Field3} {Ω : Set Vec3} {S : ClosedSurface3}
    {Φ : Vec3 → ℝ} {p : Vec3}
    (hpS : p ∈ S.carrier)
    (hg_pos : (g p).PosDef)
    (hΦ_cd : ContDiffAt ℝ 2 Φ p)
    (hΦ_reg : ∑ i : Fin 3, (pderiv3 i Φ p) ^ 2 ≠ 0)
    (hmax : ∀ x ∈ S.carrier, Φ x ≤ Φ p)
    (hbarrier : 0 ≤ surfaceTrace3 g k Φ p + meanCurvature3 g Φ p) :
    ¬ IsTrappedSurface3 g k S Ω := by
  intro htrap
  obtain ⟨htrap_plus, htrap_minus⟩ := htrap.2 p hpS
  let F : Vec3 → ℝ := S.definingFn
  have hFp0 : F p = 0 := hpS
  have hF_cd : ContDiffAt ℝ 2 F p := S.contDiff_definingFn.contDiffAt
  have hF_reg : ∑ a : Fin 3, (pderiv3 a F p) ^ 2 ≠ 0 := S.regular_carrier p hpS
  obtain ⟨hu_eq, hhess⟩ :=
    second_order_constrained_max3 hFp0 hF_cd hΦ_cd hF_reg (fun x hx => hmax x hx)
  let w : Vec3 := gradVec3 F p
  let u : Vec3 := gradVec3 Φ p
  let α : ℝ := (∑ a : Fin 3, u a * w a) / ‖w‖ ^ 2
  have hu_eq' : u = α • w := hu_eq
  have hα_ne : α ≠ 0 := by
    intro h0
    have hu0 : u = 0 := by rw [hu_eq', h0, zero_smul]
    have : ∑ i : Fin 3, (pderiv3 i Φ p) ^ 2 = 0 := by
      rw [← norm_sq_gradVec3]; change ‖u‖ ^ 2 = 0; simp [hu0]
    exact hΦ_reg this
  have hpd_Φ : ∀ a : Fin 3, pderiv3 a Φ p = α * pderiv3 a F p := by
    intro a
    have := congrArg (· a) hu_eq'
    simpa [u, w, Pi.smul_apply, smul_eq_mul] using this
  have hG_pos : (g p)⁻¹.PosDef := hg_pos.inv
  have hMsym : ∀ i j : Fin 3, g p i j = g p j i := by
    have hH := hg_pos.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
    intro i j
    have := congrFun (congrFun hH j) i
    simpa [Matrix.transpose_apply] using this
  have hGsym : ∀ i j : Fin 3, (g p)⁻¹ i j = (g p)⁻¹ j i := by
    have hH := hG_pos.1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
    intro i j
    have := congrFun (congrFun hH j) i
    simpa [Matrix.transpose_apply] using this
  have hdetM : IsUnit (g p).det := isUnit_iff_ne_zero.mpr (ne_of_gt hg_pos.det_pos)
  have hGM : ∀ i j : Fin 3, (∑ l : Fin 3, (g p)⁻¹ i l * g p l j) = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun (Matrix.nonsing_inv_mul (g p) hdetM) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hMG : ∀ i j : Fin 3, (∑ l : Fin 3, g p i l * (g p)⁻¹ l j) = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun (Matrix.mul_nonsing_inv (g p) hdetM) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  let qw : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, (g p)⁻¹ a b * pderiv3 a F p * pderiv3 b F p
  have hqw_pos : 0 < qw := by
    have hwf_ne : (fun a : Fin 3 => pderiv3 a F p) ≠ 0 := by
      intro hc; apply hF_reg; simp [congrFun hc]
    have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hG_pos).2 hwf_ne
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hp
    dsimp [qw]
    simp only [Fin.sum_univ_three]
    nlinarith
  have hgradF : gradNorm3 g F p = Real.sqrt qw := rfl
  have hgradF_pos : 0 < gradNorm3 g F p := by
    rw [hgradF]; exact Real.sqrt_pos.mpr hqw_pos
  have hgradF_ne : gradNorm3 g F p ≠ 0 := ne_of_gt hgradF_pos
  have hgradΦ : gradNorm3 g Φ p = |α| * gradNorm3 g F p := by
    have hsum : (∑ a : Fin 3, ∑ b : Fin 3, (g p)⁻¹ a b * pderiv3 a Φ p * pderiv3 b Φ p) =
        α ^ 2 * qw := by
      dsimp [qw]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hpd_Φ a, hpd_Φ b]; ring
    change Real.sqrt (∑ a : Fin 3, ∑ b : Fin 3, (g p)⁻¹ a b * pderiv3 a Φ p * pderiv3 b Φ p) =
      |α| * gradNorm3 g F p
    rw [hsum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs, hgradF]
  have hN_Φ : ∀ a : Fin 3, unitNormal3 g Φ p a = (α / |α|) * unitNormal3 g F p a := by
    intro a
    unfold unitNormal3
    rw [hgradΦ]
    have hnum : (∑ b : Fin 3, (g p)⁻¹ a b * pderiv3 b Φ p) =
        α * (∑ b : Fin 3, (g p)⁻¹ a b * pderiv3 b F p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [hpd_Φ b]; ring
    rw [hnum]
    have hα_abs_ne : |α| ≠ 0 := abs_ne_zero.mpr hα_ne
    field_simp [hα_abs_ne, hgradF_ne]
  have hsign_sq : (α / |α|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hα_ne)]
  have hP_eq : ∀ a b : Fin 3, tangentialProj3 g Φ p a b = tangentialProj3 g F p a b := by
    intro a b
    unfold tangentialProj3
    rw [hN_Φ a, hN_Φ b]
    have : ((α / |α|) * unitNormal3 g F p a) * ((α / |α|) * unitNormal3 g F p b) =
        (α / |α|) ^ 2 * (unitNormal3 g F p a * unitNormal3 g F p b) := by ring
    rw [this, hsign_sq, one_mul]
  have htr_eq : surfaceTrace3 g k Φ p = surfaceTrace3 g k F p := by
    unfold surfaceTrace3
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hP_eq a b]
  let P : Fin 3 → Fin 3 → ℝ := tangentialProj3 g F p
  have hPsym : ∀ a b : Fin 3, P a b = P b a := by
    intro a b
    change (g p)⁻¹ a b - unitNormal3 g F p a * unitNormal3 g F p b =
      (g p)⁻¹ b a - unitNormal3 g F p b * unitNormal3 g F p a
    rw [hGsym a b, mul_comm (unitNormal3 g F p a)]
  have hwP_orth : ∀ d : Fin 3, (∑ a : Fin 3, w a * P a d) = 0 := by
    intro d
    have h1 : (∑ a : Fin 3, w a * unitNormal3 g F p a) = gradNorm3 g F p := by
      have hnum : (∑ a : Fin 3, w a * unitNormal3 g F p a) = qw / gradNorm3 g F p := by
        unfold unitNormal3
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp [w]; rw [gradVec3_apply, ← mul_div_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hnum, hgradF, div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hqw_pos)),
        Real.mul_self_sqrt (le_of_lt hqw_pos)]
    have hsplit : (∑ a : Fin 3, w a * P a d) =
        (∑ a : Fin 3, w a * (g p)⁻¹ a d) -
        (∑ a : Fin 3, w a * unitNormal3 g F p a) * unitNormal3 g F p d := by
      dsimp [P, tangentialProj3]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsplit, h1]
    have h2 : gradNorm3 g F p * unitNormal3 g F p d = ∑ b : Fin 3, (g p)⁻¹ d b * pderiv3 b F p := by
      unfold unitNormal3
      exact mul_div_cancel₀ _ hgradF_ne
    rw [h2]
    have h3 : (∑ a : Fin 3, w a * (g p)⁻¹ a d) = ∑ b : Fin 3, (g p)⁻¹ d b * pderiv3 b F p := by
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [w]; rw [gradVec3_apply, hGsym a d]; ring
    linarith
  have hPMP : ∀ a b : Fin 3, P a b = ∑ i : Fin 3, ∑ j : Fin 3, P a i * g p i j * P j b := by
    intro a b
    have hNM : ∀ j : Fin 3, (∑ i : Fin 3, unitNormal3 g F p i * g p i j) =
        w j / gradNorm3 g F p := by
      intro j
      unfold unitNormal3
      have : (∑ i : Fin 3, ((∑ l : Fin 3, (g p)⁻¹ i l * pderiv3 l F p) / gradNorm3 g F p) * g p i j) =
          (∑ l : Fin 3, (∑ i : Fin 3, g p j i * (g p)⁻¹ i l) * pderiv3 l F p) / gradNorm3 g F p := by
        simp only [Fin.sum_univ_three]
        rw [hMsym 0 j, hMsym 1 j, hMsym 2 j]
        ring
      rw [this]
      simp_rw [hMG j]
      simp [w]
    have hPM : ∀ j : Fin 3, (∑ i : Fin 3, P a i * g p i j) =
        (if a = j then 1 else 0) - unitNormal3 g F p a * (w j / gradNorm3 g F p) := by
      intro j
      have : (∑ i : Fin 3, P a i * g p i j) =
          (∑ i : Fin 3, (g p)⁻¹ a i * g p i j) -
          unitNormal3 g F p a * (∑ i : Fin 3, unitNormal3 g F p i * g p i j) := by
        dsimp [P, tangentialProj3]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hGM a j, hNM j]
    have hswap : (∑ i : Fin 3, ∑ j : Fin 3, P a i * g p i j * P j b) =
        ∑ j : Fin 3, (∑ i : Fin 3, P a i * g p i j) * P j b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    rw [hswap]
    simp_rw [hPM]
    have hcollapse :
        (∑ j : Fin 3, ((if a = j then (1 : ℝ) else 0) -
          unitNormal3 g F p a * (w j / gradNorm3 g F p)) * P j b) =
        P a b - (unitNormal3 g F p a / gradNorm3 g F p) * (∑ j : Fin 3, w j * P j b) := by
      have h1 : (∑ j : Fin 3, (if a = j then (1 : ℝ) else 0) * P j b) = P a b := by simp
      have h2 : (∑ j : Fin 3, (unitNormal3 g F p a * (w j / gradNorm3 g F p)) * P j b) =
          (unitNormal3 g F p a / gradNorm3 g F p) * (∑ j : Fin 3, w j * P j b) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h3 : (∑ j : Fin 3, ((if a = j then (1 : ℝ) else 0) -
            unitNormal3 g F p a * (w j / gradNorm3 g F p)) * P j b) =
          (∑ j : Fin 3, (if a = j then (1 : ℝ) else 0) * P j b) -
          (∑ j : Fin 3, (unitNormal3 g F p a * (w j / gradNorm3 g F p)) * P j b) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h3, h1, h2]
    rw [hcollapse, hwP_orth b, mul_zero, sub_zero]
  obtain ⟨c0, c1, c2, hchol⟩ := posDef3_sum_three_squares hg_pos
  let mkV : (Fin 3 → ℝ) → Vec3 := fun c =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun a => ∑ i : Fin 3, P a i * c i)
  let v0 : Vec3 := mkV c0
  let v1 : Vec3 := mkV c1
  let v2 : Vec3 := mkV c2
  have hmkV_orth : ∀ c : Fin 3 → ℝ, (∑ a : Fin 3, w a * (mkV c) a) = 0 := by
    intro c
    have : (∑ a : Fin 3, w a * (∑ i : Fin 3, P a i * c i)) =
        ∑ i : Fin 3, (∑ a : Fin 3, w a * P a i) * c i := by
      simp only [Fin.sum_univ_three]; ring
    change (∑ a : Fin 3, w a * (∑ i : Fin 3, P a i * c i)) = 0
    rw [this]; simp [hwP_orth]
  have hP_decomp : ∀ a b : Fin 3, P a b = v0 a * v0 b + v1 a * v1 b + v2 a * v2 b := by
    intro a b
    rw [hPMP a b]
    simp_rw [hchol]
    change (∑ i : Fin 3, ∑ j : Fin 3,
        P a i * (c0 i * c0 j + c1 i * c1 j + c2 i * c2 j) * P j b) =
      (∑ i : Fin 3, P a i * c0 i) * (∑ j : Fin 3, P b j * c0 j) +
      (∑ i : Fin 3, P a i * c1 i) * (∑ j : Fin 3, P b j * c1 j) +
      (∑ i : Fin 3, P a i * c2 i) * (∑ j : Fin 3, P b j * c2 j)
    have hb0 : P 0 b = P b 0 := hPsym 0 b
    have hb1 : P 1 b = P b 1 := hPsym 1 b
    have hb2 : P 2 b = P b 2 := hPsym 2 b
    simp only [Fin.sum_univ_three, hb0, hb1, hb2]
    ring
  have htrace_hess : ∀ (ψ : Vec3 → ℝ), ContDiffAt ℝ 2 ψ p →
      (∑ a : Fin 3, ∑ b : Fin 3, P a b * pderiv3 a (pderiv3 b ψ) p) =
        hessCLM3 ψ p v0 v0 + hessCLM3 ψ p v1 v1 + hessCLM3 ψ p v2 v2 := by
    intro ψ hψ
    rw [second_fderiv_eq_pderiv3 ψ p v0 hψ,
        second_fderiv_eq_pderiv3 ψ p v1 hψ,
        second_fderiv_eq_pderiv3 ψ p v2 hψ]
    simp_rw [hP_decomp]
    simp only [Fin.sum_univ_three]
    ring
  have hhess_le :
      (∑ a : Fin 3, ∑ b : Fin 3, P a b * pderiv3 a (pderiv3 b Φ) p) ≤
        α * (∑ a : Fin 3, ∑ b : Fin 3, P a b * pderiv3 a (pderiv3 b F) p) := by
    rw [htrace_hess Φ hΦ_cd, htrace_hess F hF_cd]
    have h0 := hhess v0 (hmkV_orth c0)
    have h1 := hhess v1 (hmkV_orth c1)
    have h2 := hhess v2 (hmkV_orth c2)
    linarith
  let numF : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, P a b *
    (pderiv3 a (pderiv3 b F) p - ∑ c : Fin 3, christoffel3 g p c a b * pderiv3 c F p)
  let numΦ : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, P a b *
    (pderiv3 a (pderiv3 b Φ) p - ∑ c : Fin 3, christoffel3 g p c a b * pderiv3 c Φ p)
  have hnum_le : numΦ ≤ α * numF := by
    have hchris_eq :
        (∑ a : Fin 3, ∑ b : Fin 3, P a b *
          (∑ c : Fin 3, christoffel3 g p c a b * pderiv3 c Φ p)) =
        α * (∑ a : Fin 3, ∑ b : Fin 3, P a b *
          (∑ c : Fin 3, christoffel3 g p c a b * pderiv3 c F p)) := by
      simp_rw [hpd_Φ]
      simp only [Fin.sum_univ_three]
      ring
    have hsplitF : numF =
        (∑ a : Fin 3, ∑ b : Fin 3, P a b * pderiv3 a (pderiv3 b F) p) -
        (∑ a : Fin 3, ∑ b : Fin 3, P a b *
          (∑ c : Fin 3, christoffel3 g p c a b * pderiv3 c F p)) := by
      dsimp [numF]; simp only [Fin.sum_univ_three]; ring
    have hsplitΦ : numΦ =
        (∑ a : Fin 3, ∑ b : Fin 3, P a b * pderiv3 a (pderiv3 b Φ) p) -
        (∑ a : Fin 3, ∑ b : Fin 3, P a b *
          (∑ c : Fin 3, christoffel3 g p c a b * pderiv3 c Φ p)) := by
      dsimp [numΦ]; simp only [Fin.sum_univ_three]; ring
    rw [hsplitΦ, hsplitF, hchris_eq]
    linarith
  have hH_F : meanCurvature3 g F p = numF / gradNorm3 g F p := by
    unfold meanCurvature3
    rw [inv_mul_eq_div]
  have hH_Φ : meanCurvature3 g Φ p = numΦ / (|α| * gradNorm3 g F p) := by
    unfold meanCurvature3
    rw [hgradΦ, inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hP_eq a b]
  rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
  · have habs : |α| = -α := abs_of_neg hα_neg
    have hden_pos : 0 < (-α) * gradNorm3 g F p := mul_pos (by linarith) hgradF_pos
    have hH_le : meanCurvature3 g Φ p ≤ -meanCurvature3 g F p := by
      rw [hH_Φ, habs, hH_F]
      have hdiv : numΦ / ((-α) * gradNorm3 g F p) ≤ (α * numF) / ((-α) * gradNorm3 g F p) :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
      have hcancel : (α * numF) / ((-α) * gradNorm3 g F p) = -(numF / gradNorm3 g F p) := by
        have h1 : -α ≠ 0 := by linarith
        field_simp [h1, hgradF_ne]
      linarith
    linarith [htr_eq, hbarrier, htrap_minus]
  · have habs : |α| = α := abs_of_pos hα_pos
    have hden_pos : 0 < α * gradNorm3 g F p := mul_pos hα_pos hgradF_pos
    have hH_le : meanCurvature3 g Φ p ≤ meanCurvature3 g F p := by
      rw [hH_Φ, habs, hH_F]
      have hdiv : numΦ / (α * gradNorm3 g F p) ≤ (α * numF) / (α * gradNorm3 g F p) :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
      have hcancel : (α * numF) / (α * gradNorm3 g F p) = numF / gradNorm3 g F p :=
        mul_div_mul_left numF (gradNorm3 g F p) hα_ne
      linarith
    linarith [htr_eq, hbarrier, htrap_plus]

/-! ### Radial and cylindrical barrier corollaries for arbitrary compact `ClosedSurface3` -/

/-- Cylindrical squared radius `(x 0)² + (x 1)²` on `ℝ³`. -/
def cylRadiusSq3 (x : Vec3) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2

/-- Spherical squared radius `(x 0)² + (x 1)² + (x 2)² = ‖x‖²` on `ℝ³`. -/
def normSq3 (x : Vec3) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2

lemma normSq3_eq_norm_sq (x : Vec3) : normSq3 x = ‖x‖ ^ 2 :=
  (norm_sq_eq_sum_fin3 x).symm

lemma contDiff_cylRadiusSq3 : ContDiff ℝ ∞ cylRadiusSq3 := by
  unfold cylRadiusSq3
  exact ((coordCLM3 0).contDiff.pow 2).add ((coordCLM3 1).contDiff.pow 2)

lemma contDiff_normSq3 : ContDiff ℝ ∞ normSq3 := by
  unfold normSq3
  exact (((coordCLM3 0).contDiff.pow 2).add ((coordCLM3 1).contDiff.pow 2)).add
    ((coordCLM3 2).contDiff.pow 2)

lemma pderiv3_cylRadiusSq3 (i : Fin 3) (x : Vec3) :
    pderiv3 i cylRadiusSq3 x = if i = 2 then 0 else 2 * x i := by
  have hd0 : HasFDerivAt (fun y : Vec3 => (y 0) ^ 2) ((2 * x 0) • coordCLM3 0) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 0 x).pow 2
  have hd1 : HasFDerivAt (fun y : Vec3 => (y 1) ^ 2) ((2 * x 1) • coordCLM3 1) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 1 x).pow 2
  have hd : HasFDerivAt cylRadiusSq3 ((2 * x 0) • coordCLM3 0 + (2 * x 1) • coordCLM3 1) x :=
    hd0.fun_add hd1
  unfold pderiv3
  rw [hd.fderiv]
  change 2 * x 0 * basisVec3 i 0 + 2 * x 1 * basisVec3 i 1 = _
  fin_cases i <;> simp [basisVec3_apply]

lemma pderiv3_pderiv3_cylRadiusSq3 (a b : Fin 3) (x : Vec3) :
    pderiv3 a (pderiv3 b cylRadiusSq3) x = if a = b ∧ a ≠ 2 then 2 else 0 := by
  have h1 : pderiv3 b cylRadiusSq3 = fun y : Vec3 => if b = 2 then 0 else 2 * y b := by
    ext y; exact pderiv3_cylRadiusSq3 b y
  rw [h1]
  by_cases hb : b = 2
  · subst hb
    simp [pderiv3_const]
  · simp only [hb, ↓reduceIte]
    unfold pderiv3
    rw [((hasFDerivAt_coord3 b x).const_mul 2).fderiv]
    change 2 * basisVec3 a b = _
    rw [basisVec3_apply]
    fin_cases a <;> fin_cases b <;> simp at hb ⊢

lemma pderiv3_normSq3 (i : Fin 3) (x : Vec3) :
    pderiv3 i normSq3 x = 2 * x i := by
  have hfn : normSq3 = fun y : Vec3 => ‖y‖ ^ 2 - 0 := by
    ext y; rw [normSq3_eq_norm_sq, sub_zero]
  rw [hfn]
  exact pderiv3_norm_sq_sub i 0 x

lemma pderiv3_pderiv3_normSq3 (a b : Fin 3) (x : Vec3) :
    pderiv3 a (pderiv3 b normSq3) x = if b = a then 2 else 0 := by
  have hfn : normSq3 = fun y : Vec3 => ‖y‖ ^ 2 - 0 := by
    ext y; rw [normSq3_eq_norm_sq, sub_zero]
  rw [hfn]
  exact pderiv3_pderiv3_norm_sq_sub a b 0 x

/-- No compact embedded `C²` closed `2`-surface in `ℝ³` can be contained entirely inside the
1-dimensional vertical `z`-axis `{(x 0)² + (x 1)² = 0}`: `cylRadiusSq3` attains a strictly positive
maximum on `S.carrier`. -/
lemma exists_max_cylRadiusSq3_pos (S : ClosedSurface3) :
    ∃ p ∈ S.carrier, 0 < cylRadiusSq3 p ∧ ∀ x ∈ S.carrier, cylRadiusSq3 x ≤ cylRadiusSq3 p := by
  obtain ⟨p, hpS, hp_max⟩ :=
    S.compact_carrier.exists_isMaxOn S.nonempty_carrier contDiff_cylRadiusSq3.continuous.continuousOn
  refine ⟨p, hpS, ?_, fun x hx => hp_max hx⟩
  have hnn : 0 ≤ cylRadiusSq3 p := by unfold cylRadiusSq3; positivity
  by_contra hnot_pos
  have hp_zero : cylRadiusSq3 p = 0 := by linarith
  have hall_zero : ∀ x : Vec3, S.definingFn x = 0 → x 0 = 0 ∧ x 1 = 0 := by
    intro x hx
    have hle : (x 0) ^ 2 + (x 1) ^ 2 ≤ 0 := by
      have := hp_max hx
      rw [hp_zero] at this
      exact this
    exact ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
           by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  let w : Vec3 := gradVec3 S.definingFn p
  let v : Vec3 :=
    if (w 0) ^ 2 + (w 1) ^ 2 = 0 then basisVec3 0
    else (-w 1) • basisVec3 0 + (w 0) • basisVec3 1
  have hv2 : v 2 = 0 := by
    dsimp [v]; split_ifs <;> simp [basisVec3_apply]
  have hvw : ∑ a : Fin 3, w a * v a = 0 := by
    dsimp [v]
    split_ifs with hw01
    · have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      simp [basisVec3_apply, hw0]
    · simp [Fin.sum_univ_three, basisVec3_apply]
      ring
  have hv_pos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
    dsimp [v]
    split_ifs with hw01
    · simp [basisVec3_apply]
    · have hv0 : ((-w 1) • basisVec3 0 + (w 0) • basisVec3 1) 0 = -w 1 := by
        simp [basisVec3_apply]
      have hv1 : ((-w 1) • basisVec3 0 + (w 0) • basisVec3 1) 1 = w 0 := by
        simp [basisVec3_apply]
      rw [hv0, hv1]
      have : 0 < (w 0) ^ 2 + (w 1) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hw01)
      nlinarith
  let Φ_lin : Vec3 → ℝ := fun x => v 0 * x 0 + v 1 * x 1
  have hΦ_diff : DifferentiableAt ℝ Φ_lin p :=
    ((hasFDerivAt_coord3 0 p).const_mul (v 0) |>.fun_add
      ((hasFDerivAt_coord3 1 p).const_mul (v 1))).differentiableAt
  have hΦ_max : ∀ x : Vec3, S.definingFn x = 0 → Φ_lin x ≤ Φ_lin p := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := hall_zero x hx
    obtain ⟨hp0, hp1⟩ := hall_zero p hpS
    simp [Φ_lin, hx0, hx1, hp0, hp1]
  have hu_eq := first_order_constrained_max3 hpS S.contDiff_definingFn.contDiffAt
    hΦ_diff (S.regular_carrier p hpS) hΦ_max
  have hgrad_lin : gradVec3 Φ_lin p = v := by
    ext i
    rw [gradVec3_apply]
    have hd : HasFDerivAt Φ_lin (v 0 • coordCLM3 0 + v 1 • coordCLM3 1) p :=
      ((hasFDerivAt_coord3 0 p).const_mul (v 0)).fun_add
        ((hasFDerivAt_coord3 1 p).const_mul (v 1))
    unfold pderiv3
    rw [hd.fderiv]
    change v 0 * basisVec3 i 0 + v 1 * basisVec3 i 1 = v i
    fin_cases i <;> simp [basisVec3_apply, hv2]
  have hv_dot : ∑ a : Fin 3, v a * v a = 0 := by
    let α_lin : ℝ := (∑ a : Fin 3, gradVec3 Φ_lin p a * w a) / ‖w‖ ^ 2
    have hv_eq : ∀ a : Fin 3, v a = α_lin * w a := by
      intro a
      have := congrArg (· a) hu_eq
      simpa [hgrad_lin, α_lin, w, Pi.smul_apply, smul_eq_mul] using this
    calc ∑ a : Fin 3, v a * v a
        = ∑ a : Fin 3, (α_lin * w a) * v a :=
            Finset.sum_congr rfl fun a _ => by rw [← hv_eq a]
      _ = α_lin * (∑ a : Fin 3, w a * v a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [hvw, mul_zero]
  simp only [Fin.sum_univ_three, hv2] at hv_dot
  linarith

/-- Every compact embedded `C²` closed `2`-surface `S : ClosedSurface3` attains a strictly positive
maximum of `normSq3 x = ‖x‖²` on `S.carrier`. -/
lemma exists_max_normSq3_pos (S : ClosedSurface3) :
    ∃ p ∈ S.carrier, 0 < normSq3 p ∧ ∀ x ∈ S.carrier, normSq3 x ≤ normSq3 p := by
  obtain ⟨q, hqS, hq_pos, _⟩ := exists_max_cylRadiusSq3_pos S
  obtain ⟨p, hpS, hp_max⟩ :=
    S.compact_carrier.exists_isMaxOn S.nonempty_carrier contDiff_normSq3.continuous.continuousOn
  refine ⟨p, hpS, ?_, fun x hx => hp_max hx⟩
  have hle1 : cylRadiusSq3 q ≤ normSq3 q := by
    unfold cylRadiusSq3 normSq3; nlinarith [sq_nonneg (q 2)]
  have hle2 : normSq3 q ≤ normSq3 p := hp_max hqS
  linarith

/-- **Concentric spherical barrier theorem**: if `(g, k)` is Riemannian on `Ω ⊆ ℝ³` and the squared
radius `normSq3 x = ‖x‖²` satisfies `0 ≤ surfaceTrace3 g k normSq3 p + meanCurvature3 g normSq3 p`
for every `p ∈ Ω` with `p ≠ 0`, then `(Ω, g, k)` contains *no* compact embedded `C²` trapped
`2`-surface `S : ClosedSurface3` of any topology or geometry. -/
theorem no_trapped_surface_of_radial_barrier3
    {g k : Sym2Field3} {Ω : Set Vec3}
    (hRiem : IsRiemannianMetric3 g Ω)
    (hbarrier : ∀ p ∈ Ω, p ≠ 0 →
      0 ≤ surfaceTrace3 g k normSq3 p + meanCurvature3 g normSq3 p)
    (S : ClosedSurface3) :
    ¬ IsTrappedSurface3 g k S Ω := by
  intro htrap
  obtain ⟨p, hpS, hp_pos, hp_max⟩ := exists_max_normSq3_pos S
  have hpΩ : p ∈ Ω := htrap.1 hpS
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0] at hp_pos; unfold normSq3 at hp_pos; simp at hp_pos
  have hreg : ∑ i : Fin 3, (pderiv3 i normSq3 p) ^ 2 ≠ 0 := by
    simp only [pderiv3_normSq3, Fin.sum_univ_three]
    unfold normSq3 at hp_pos
    nlinarith
  exact no_trapped_surface_of_barrier_max3 hpS (hRiem p hpΩ)
    ((contDiff_normSq3.of_le (by decide)).contDiffAt) hreg hp_max
    (hbarrier p hpΩ hp_ne) htrap

/-- **Coaxial cylindrical barrier theorem**: if `(g, k)` is Riemannian on `Ω ⊆ ℝ³` and the
cylindrical squared radius `cylRadiusSq3 x = (x 0)² + (x 1)²` satisfies
`0 ≤ surfaceTrace3 g k cylRadiusSq3 p + meanCurvature3 g cylRadiusSq3 p` for every `p ∈ Ω` with
`0 < cylRadiusSq3 p`, then `(Ω, g, k)` contains *no* compact embedded `C²` trapped `2`-surface
`S : ClosedSurface3` of any topology or geometry. -/
theorem no_trapped_surface_of_cylindrical_barrier3
    {g k : Sym2Field3} {Ω : Set Vec3}
    (hRiem : IsRiemannianMetric3 g Ω)
    (hbarrier : ∀ p ∈ Ω, 0 < cylRadiusSq3 p →
      0 ≤ surfaceTrace3 g k cylRadiusSq3 p + meanCurvature3 g cylRadiusSq3 p)
    (S : ClosedSurface3) :
    ¬ IsTrappedSurface3 g k S Ω := by
  intro htrap
  obtain ⟨p, hpS, hp_pos, hp_max⟩ := exists_max_cylRadiusSq3_pos S
  have hpΩ : p ∈ Ω := htrap.1 hpS
  have hreg : ∑ i : Fin 3, (pderiv3 i cylRadiusSq3 p) ^ 2 ≠ 0 := by
    simp only [pderiv3_cylRadiusSq3, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    unfold cylRadiusSq3 at hp_pos
    nlinarith
  exact no_trapped_surface_of_barrier_max3 hpS (hRiem p hpΩ)
    ((contDiff_cylRadiusSq3.of_le (by decide)).contDiffAt) hreg hp_max
    (hbarrier p hpΩ hp_pos) htrap

/-! ### 4. Sub-threshold non-trapping at `t = 0` & dynamical compact trapped-surface formation at `t > 0` -/

/-- Closed vertical cylinder `{(x 0)² + (x 1)² ≤ r₀²}` in `ℝ³`. -/
def kasnerSubCylinder3 (r₀ : ℝ) : Set Vec3 :=
  { x : Vec3 | cylRadiusSq3 x ≤ r₀ ^ 2 }

lemma isRiemannianMetric3_flatScaledMetric3 {c : ℝ} (hc : 0 < c) (Ω : Set Vec3) :
    IsRiemannianMetric3 (flatScaledMetric3 c) Ω := by
  intro x _
  unfold flatScaledMetric3
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isSymm_diagonal _
  · simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    have ht0 : 0 ≤ v 0 * (c ^ 2 * v 0) := by
      have : v 0 * (c ^ 2 * v 0) = c ^ 2 * (v 0) ^ 2 := by ring
      rw [this]; positivity
    have ht1 : 0 ≤ v 1 * (c ^ 2 * v 1) := by
      have : v 1 * (c ^ 2 * v 1) = c ^ 2 * (v 1) ^ 2 := by ring
      rw [this]; positivity
    have ht2 : 0 ≤ v 2 * (c ^ 2 * v 2) := by
      have : v 2 * (c ^ 2 * v 2) = c ^ 2 * (v 2) ^ 2 := by ring
      rw [this]; positivity
    by_contra hle
    push Not at hle
    have h0 : v 0 = 0 := by
      have : (v 0) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (v 0)]
    have h1 : v 1 = 0 := by
      have : (v 1) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (v 1)]
    have h2 : v 2 = 0 := by
      have : (v 2) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (v 2)]
    apply hv; ext i; fin_cases i <;> assumption

private lemma inv_flatScaledMetric3 {c : ℝ} (hc : 0 < c) (x : Vec3) :
    (flatScaledMetric3 c x)⁻¹ = Matrix.diagonal (fun _ : Fin 3 => (c ^ 2)⁻¹) := by
  unfold flatScaledMetric3
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp [mul_inv_cancel₀ hc2]
  · simp [h]

/-- **Sharp non-trapping theorem at `t = 0`**:
For the synchronous initial data `(flatScaledMetric3 c, kasnerCoreSecondFund3 c r₀)` at `t = 0`,
no compact embedded `C²` closed `2`-surface `S : ClosedSurface3` of *any* topology or shape
contained in `Ω ⊆ kasnerSubCylinder3 r₀` (in particular, inside any ball `Metric.ball 0 δ` with
`0 < δ ≤ r₀`, which lies inside the flat-Kasner core `{‖x‖ ≤ (21 / 10) r₀}` of the globally
asymptotically flat 3D vacuum initial data) is trapped. -/
theorem no_trapped_surface_kasnerCore_subcylinder3
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    {Ω : Set Vec3} (hΩ : Ω ⊆ kasnerSubCylinder3 r₀)
    (S : ClosedSurface3) :
    ¬ IsTrappedSurface3 (flatScaledMetric3 c) (kasnerCoreSecondFund3 c r₀) S Ω := by
  refine no_trapped_surface_of_cylindrical_barrier3
    (isRiemannianMetric3_flatScaledMetric3 hc Ω) (fun p hpΩ hp_pos => ?_) S
  have hp_le : cylRadiusSq3 p ≤ r₀ ^ 2 := hΩ hpΩ
  let ρ : ℝ := Real.sqrt (cylRadiusSq3 p)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hp_pos
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hρ_sq : ρ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := Real.sq_sqrt (le_of_lt hp_pos)
  have hρ_le : ρ ≤ r₀ := by
    have : ρ ^ 2 ≤ r₀ ^ 2 := by rw [hρ_sq]; exact hp_le
    nlinarith
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀
  have hginv := inv_flatScaledMetric3 hc p
  have hchris : ∀ m a b : Fin 3, christoffel3 (flatScaledMetric3 c) p m a b = 0 := by
    intro m a b; unfold flatScaledMetric3; exact christoffel3_const _ p m a b
  have hgrad : gradNorm3 (flatScaledMetric3 c) cylRadiusSq3 p = 2 * ρ / c := by
    unfold gradNorm3
    rw [hginv]
    have hsum : (∑ a : Fin 3, ∑ b : Fin 3,
        (Matrix.diagonal (fun _ : Fin 3 => (c ^ 2)⁻¹)) a b *
          pderiv3 a cylRadiusSq3 p * pderiv3 b cylRadiusSq3 p) = (2 * ρ / c) ^ 2 := by
      simp only [Fin.sum_univ_three, Matrix.diagonal_apply, pderiv3_cylRadiusSq3]
      norm_num
      field_simp [hc_ne]
      linarith [hρ_sq]
    rw [hsum, Real.sqrt_sq (by positivity)]
  have hN : ∀ a : Fin 3,
      unitNormal3 (flatScaledMetric3 c) cylRadiusSq3 p a =
        if a = 2 then 0 else p a / (c * ρ) := by
    intro a
    unfold unitNormal3
    rw [hginv, hgrad]
    fin_cases a <;>
      simp only [Fin.sum_univ_three, Matrix.diagonal_apply, pderiv3_cylRadiusSq3] <;>
      norm_num <;>
      field_simp [hc_ne, hρ_ne]
  have hH : meanCurvature3 (flatScaledMetric3 c) cylRadiusSq3 p = 1 / (c * ρ) := by
    unfold meanCurvature3 tangentialProj3
    rw [hgrad, hginv]
    simp only [hN, hchris, pderiv3_pderiv3_cylRadiusSq3, zero_mul, sum_const_zero, sub_zero,
      Fin.sum_univ_three, Matrix.diagonal_apply]
    norm_num
    field_simp [hc_ne, hρ_ne]
    linarith [hρ_sq]
  have htr : surfaceTrace3 (flatScaledMetric3 c) (kasnerCoreSecondFund3 c r₀) cylRadiusSq3 p =
      -(1 / (c * r₀)) := by
    unfold surfaceTrace3 tangentialProj3 kasnerCoreSecondFund3
    rw [hginv]
    simp only [hN, Fin.sum_univ_three, Matrix.diagonal_apply]
    norm_num
    field_simp [hc_ne, hr₀_ne, hρ_ne]
    linarith [hρ_sq]
  rw [htr, hH]
  have hEq : -(1 / (c * r₀)) + 1 / (c * ρ) = (r₀ - ρ) / (c * r₀ * ρ) := by
    field_simp [hc_ne, hr₀_ne, hρ_ne]; ring
  rw [hEq]
  exact div_nonneg (by linarith) (by positivity)

/-- Spatial Riemannian metric `g_t` induced on the constant-time slice `{t} × ℝ³` (`t < T`) by the
4D Einstein vacuum spacetime `kasnerMetric4 c T`. -/
def kasnerSliceMetric3 (c T t : ℝ) : Sym2Field3 :=
  fun _ => Matrix.diagonal fun i : Fin 3 =>
    if i = 2 then c ^ 2 * ((kasnerScale T t) ^ 2)⁻¹ else c ^ 2 * (kasnerScale T t) ^ 4

/-- Spatial extrinsic curvature `k_t = (2 c)⁻¹ ∂_0 g_{ij}(t, ·)` induced on `{t} × ℝ³` (`t < T`)
by the 4D Einstein vacuum spacetime `kasnerMetric4 c T`. -/
def kasnerSliceSecondFund3 (c T t : ℝ) : Sym2Field3 :=
  fun _ => Matrix.diagonal fun i : Fin 3 =>
    if i = 2 then c / (3 * T * (kasnerScale T t) ^ 5)
    else -(2 * c * kasnerScale T t / (3 * T))

/-- Time-shifted `3 + 1` Cauchy slice induction at arbitrary `t < T`: translating time by `t` in
`kasnerMetric4 c T` induces `(kasnerSliceMetric3 c T t, kasnerSliceSecondFund3 c T t)`. -/
lemma inducesSliceData3_kasnerMetric4 {c T t : ℝ} (hc : 0 < c) (hT : 0 < T) (ht : t < T) :
    InducesSynchronousData3
      (fun p => kasnerMetric4 c T (mkSpacetimePt4 (t + p 0) (spatialPart4 p))) c
      (kasnerSliceMetric3 c T t) (kasnerSliceSecondFund3 c T t) Set.univ where
  c_pos := hc
  lapse_eq x _ := by simp [kasnerMetric4, kasnerDiagEntry]
  shift_eq x _ i := by fin_cases i <;> simp [kasnerMetric4]
  metric_eq x _ i j := by
    fin_cases i <;> fin_cases j <;>
      simp [kasnerMetric4, kasnerSliceMetric3, kasnerDiagEntry]
  secondFund_eq x _ i j := by
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hT_ne : T ≠ 0 := ne_of_gt hT
    have hs_ne : kasnerScale T t ≠ 0 := kasnerScale_ne_zero hT ht
    by_cases hij : i = j
    · subst hij
      let dVal : ℝ :=
        if i = 2 then 2 * c ^ 2 / (3 * T * (kasnerScale T t) ^ 5)
        else -(4 * c ^ 2 * kasnerScale T t / (3 * T))
      have hd_shift :
          HasDerivAt (fun τ : ℝ => kasnerDiagEntry c T ⟨i.val + 1, by omega⟩ (t + τ))
            dVal 0 := by
        have hlin : HasDerivAt (fun τ : ℝ => t + τ) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add t
        have hs := (hasDerivAt_kasnerScale hT (by simpa using ht)).comp (0 : ℝ) hlin
        simp only [add_zero] at hs
        fin_cases i
        · dsimp [dVal]
          change HasDerivAt (fun τ : ℝ => c ^ 2 * (kasnerScale T (t + τ)) ^ 4) _ 0
          refine ((hs.fun_pow 4).const_mul (c ^ 2)).congr_deriv ?_
          simp only [Function.comp_apply, add_zero]; field_simp; ring
        · dsimp [dVal]
          change HasDerivAt (fun τ : ℝ => c ^ 2 * (kasnerScale T (t + τ)) ^ 4) _ 0
          refine ((hs.fun_pow 4).const_mul (c ^ 2)).congr_deriv ?_
          simp only [Function.comp_apply, add_zero]; field_simp; ring
        · dsimp [dVal]
          change HasDerivAt (fun τ : ℝ => c ^ 2 * ((kasnerScale T (t + τ)) ^ 2)⁻¹) _ 0
          have hp2_ne : (kasnerScale T (t + 0)) ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hs_ne
          refine (((hs.fun_pow 2).fun_inv hp2_ne).const_mul (c ^ 2)).congr_deriv ?_
          simp only [Function.comp_apply, add_zero]; field_simp; ring
      have hcomp : HasFDerivAt
          (fun p : SpacetimePt4 =>
            kasnerMetric4 c T (mkSpacetimePt4 (t + p 0) (spatialPart4 p))
              ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩)
          (dVal • coordCLM4 0) (mkSpacetimePt4 0 x) := by
        have hfn : (fun p : SpacetimePt4 =>
            kasnerMetric4 c T (mkSpacetimePt4 (t + p 0) (spatialPart4 p))
              ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩) =
            fun p : SpacetimePt4 => kasnerDiagEntry c T ⟨i.val + 1, by omega⟩ (t + p 0) := by
          ext p; simp [kasnerMetric4]
        rw [hfn]
        exact hd_shift.comp_hasFDerivAt (mkSpacetimePt4 0 x) (coordCLM4 0).hasFDerivAt
      unfold pderivE4
      rw [hcomp.fderiv]
      change (1 / (2 * c)) * (dVal * basisE4 0 0) = kasnerSliceSecondFund3 c T t x i i
      simp only [basisE4_apply, ↓reduceIte, mul_one, dVal, kasnerSliceSecondFund3,
        Matrix.diagonal_apply]
      fin_cases i <;> norm_num <;> field_simp <;> ring
    · have hfn : (fun p : SpacetimePt4 =>
          kasnerMetric4 c T (mkSpacetimePt4 (t + p 0) (spatialPart4 p))
            ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) = fun _ => 0 := by
        ext p
        have hne : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ ⟨j.val + 1, by omega⟩ := by
          intro h; apply hij; ext; exact Nat.add_right_cancel (congrArg Fin.val h)
        simp [kasnerMetric4, hne]
      rw [hfn, pderivE4_const]
      simp [kasnerSliceSecondFund3, hij]

private lemma inv_kasnerSliceMetric3 {c T t : ℝ} (hc : 0 < c) (hT : 0 < T) (ht : t < T)
    (x : Vec3) :
    (kasnerSliceMetric3 c T t x)⁻¹ =
      Matrix.diagonal (fun i : Fin 3 =>
        if i = 2 then (c ^ 2 * ((kasnerScale T t) ^ 2)⁻¹)⁻¹
        else (c ^ 2 * (kasnerScale T t) ^ 4)⁻¹) := by
  unfold kasnerSliceMetric3
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hs_ne : kasnerScale T t ≠ 0 := kasnerScale_ne_zero hT ht
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    by_cases hi2 : i = 2 <;>
      (simp only [Matrix.diagonal_apply, Matrix.one_apply, hi2, ↓reduceIte];
       field_simp [hc_ne, hs_ne])
  · simp [h]

lemma isRiemannianMetric3_kasnerSliceMetric3 {c T t : ℝ} (hc : 0 < c) (hT : 0 < T) (ht : t < T)
    (Ω : Set Vec3) :
    IsRiemannianMetric3 (kasnerSliceMetric3 c T t) Ω := by
  intro x _
  unfold kasnerSliceMetric3
  have hs_pos : 0 < kasnerScale T t := kasnerScale_pos hT ht
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isSymm_diagonal _
  · simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    norm_num
    have hd1 : 0 < c ^ 2 * (kasnerScale T t) ^ 4 := by positivity
    have hd3 : 0 < c ^ 2 * ((kasnerScale T t) ^ 2)⁻¹ := by positivity
    have ht0 : 0 ≤ v 0 * (c ^ 2 * (kasnerScale T t) ^ 4 * v 0) := by
      have : v 0 * (c ^ 2 * (kasnerScale T t) ^ 4 * v 0) =
          (c ^ 2 * (kasnerScale T t) ^ 4) * (v 0) ^ 2 := by ring
      rw [this]; positivity
    have ht1 : 0 ≤ v 1 * (c ^ 2 * (kasnerScale T t) ^ 4 * v 1) := by
      have : v 1 * (c ^ 2 * (kasnerScale T t) ^ 4 * v 1) =
          (c ^ 2 * (kasnerScale T t) ^ 4) * (v 1) ^ 2 := by ring
      rw [this]; positivity
    have ht2 : 0 ≤ v 2 * (c ^ 2 * ((kasnerScale T t) ^ 2)⁻¹ * v 2) := by
      have : v 2 * (c ^ 2 * ((kasnerScale T t) ^ 2)⁻¹ * v 2) =
          (c ^ 2 * ((kasnerScale T t) ^ 2)⁻¹) * (v 2) ^ 2 := by ring
      rw [this]; positivity
    by_contra hle
    push Not at hle
    have hv0 : v 0 = 0 := by
      have : (v 0) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (v 0)]
    have hv1 : v 1 = 0 := by
      have : (v 1) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (v 1)]
    have hv2 : v 2 = 0 := by
      have : (v 2) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (v 2)]
    apply hv; ext i; fin_cases i <;> assumption

/-- Exact 3D vacuum constraint satisfaction and extrinsic-curvature blowup on every evolved spatial
slice `{t} × ℝ³` (`t < T`) of `kasnerMetric4 c T`. -/
theorem satisfiesVacuumConstraints3_kasnerSlice {c T t : ℝ}
    (hc : 0 < c) (hT : 0 < T) (ht : t < T) :
    SatisfiesVacuumConstraints3
      (kasnerSliceMetric3 c T t) (kasnerSliceSecondFund3 c T t) Set.univ ∧
    ∀ x : Vec3,
      covNormSq3 (kasnerSliceMetric3 c T t) (kasnerSliceSecondFund3 c T t) x =
        1 / (c ^ 2 * (T - t) ^ 2) := by
  have hs_pos : 0 < kasnerScale T t := kasnerScale_pos hT ht
  have hs_ne : kasnerScale T t ≠ 0 := ne_of_gt hs_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hTt_ne : T - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  have hcube : T * (kasnerScale T t) ^ 3 = T - t := mul_kasnerScale_pow_three hT ht
  have hchris : ∀ x : Vec3, ∀ m a b : Fin 3,
      christoffel3 (kasnerSliceMetric3 c T t) x m a b = 0 := by
    intro x m a b; unfold kasnerSliceMetric3; exact christoffel3_const _ x m a b
  have hric : ∀ x : Vec3, ∀ i j : Fin 3,
      ricci3 (kasnerSliceMetric3 c T t) x i j = 0 := by
    intro x i j; unfold ricci3; simp [hchris, pderiv3_const]
  have hR : ∀ x : Vec3, scalarCurvature3 (kasnerSliceMetric3 c T t) x = 0 := by
    intro x; unfold scalarCurvature3; simp [hric]
  have htr : ∀ x : Vec3,
      covTrace3 (kasnerSliceMetric3 c T t) (kasnerSliceSecondFund3 c T t) x =
        -(1 / (c * (T - t))) := by
    intro x
    unfold covTrace3
    rw [inv_kasnerSliceMetric3 hc hT ht x]
    unfold kasnerSliceSecondFund3
    simp only [Fin.sum_univ_three, Matrix.diagonal_apply]
    norm_num
    rw [← hcube]
    field_simp
    ring
  have hnorm : ∀ x : Vec3,
      covNormSq3 (kasnerSliceMetric3 c T t) (kasnerSliceSecondFund3 c T t) x =
        1 / (c ^ 2 * (T - t) ^ 2) := by
    intro x
    unfold covNormSq3
    rw [inv_kasnerSliceMetric3 hc hT ht x]
    unfold kasnerSliceSecondFund3
    simp only [Fin.sum_univ_three, Matrix.diagonal_apply]
    norm_num
    rw [← hcube]
    field_simp
    ring
  refine ⟨⟨isRiemannianMetric3_kasnerSliceMetric3 hc hT ht Set.univ, ?_, ?_, ?_⟩, hnorm⟩
  · intro x _; unfold kasnerSliceSecondFund3; exact Matrix.isSymm_diagonal _
  · intro x _
    rw [hR x, htr x, hnorm x]
    field_simp; ring
  · intro x _ i
    have htr_const : covTrace3 (kasnerSliceMetric3 c T t) (kasnerSliceSecondFund3 c T t) =
        fun _ => -(1 / (c * (T - t))) := funext htr
    rw [htr_const, pderiv3_const]
    unfold covDiv3 kasnerSliceSecondFund3
    simp [hchris, pderiv3_const]

/-- Smooth defining function of the dynamically emerging compact trapped `2`-ellipsoid in the
constant-`t` spatial slice (`t < r₀ / 3`) of `kasnerMetric4 c (r₀ / 3)`:
`F_{r₀, t}(x) = s(t)⁴ ((x 0)² + (x 1)²) + s(t)⁻² (x 2)² - (7 (r₀ / 3 - t))²`. -/
def kasnerEllipsoidDefiningFn3 (r₀ t : ℝ) (x : Vec3) : ℝ :=
  let s := kasnerScale (r₀ / 3) t
  let r := 7 * (r₀ / 3 - t)
  s ^ 4 * ((x 0) ^ 2 + (x 1) ^ 2) + (s ^ 2)⁻¹ * (x 2) ^ 2 - r ^ 2

lemma contDiff_kasnerEllipsoidDefiningFn3 (r₀ t : ℝ) :
    ContDiff ℝ ∞ (kasnerEllipsoidDefiningFn3 r₀ t) := by
  unfold kasnerEllipsoidDefiningFn3
  have hc0 : ContDiff ℝ ∞ (fun x : Vec3 => (x 0) ^ 2) := (coordCLM3 0).contDiff.pow 2
  have hc1 : ContDiff ℝ ∞ (fun x : Vec3 => (x 1) ^ 2) := (coordCLM3 1).contDiff.pow 2
  have hc2 : ContDiff ℝ ∞ (fun x : Vec3 => (x 2) ^ 2) := (coordCLM3 2).contDiff.pow 2
  exact ((contDiff_const.mul (hc0.add hc1)).add (contDiff_const.mul hc2)).sub contDiff_const

lemma pderiv3_kasnerEllipsoidDefiningFn3 (r₀ t : ℝ) (i : Fin 3) (x : Vec3) :
    pderiv3 i (kasnerEllipsoidDefiningFn3 r₀ t) x =
      if i = 2 then 2 * ((kasnerScale (r₀ / 3) t) ^ 2)⁻¹ * x 2
      else 2 * (kasnerScale (r₀ / 3) t) ^ 4 * x i := by
  let s := kasnerScale (r₀ / 3) t
  let r := 7 * (r₀ / 3 - t)
  have hd0 : HasFDerivAt (fun y : Vec3 => (y 0) ^ 2) ((2 * x 0) • coordCLM3 0) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 0 x).pow 2
  have hd1 : HasFDerivAt (fun y : Vec3 => (y 1) ^ 2) ((2 * x 1) • coordCLM3 1) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 1 x).pow 2
  have hd2 : HasFDerivAt (fun y : Vec3 => (y 2) ^ 2) ((2 * x 2) • coordCLM3 2) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 2 x).pow 2
  have hd : HasFDerivAt (kasnerEllipsoidDefiningFn3 r₀ t)
      ((s ^ 4 • ((2 * x 0) • coordCLM3 0 + (2 * x 1) • coordCLM3 1) +
        (s ^ 2)⁻¹ • ((2 * x 2) • coordCLM3 2)) - 0) x := by
    unfold kasnerEllipsoidDefiningFn3
    exact (((hd0.fun_add hd1).const_mul (s ^ 4)).fun_add
      (hd2.const_mul ((s ^ 2)⁻¹))).fun_sub (hasFDerivAt_const (r ^ 2) x)
  unfold pderiv3
  rw [hd.fderiv]
  change (s ^ 4 * (2 * x 0 * basisVec3 i 0 + 2 * x 1 * basisVec3 i 1) +
    (s ^ 2)⁻¹ * (2 * x 2 * basisVec3 i 2)) - 0 = _
  fin_cases i <;> simp [basisVec3_apply, s] <;> ring

lemma pderiv3_pderiv3_kasnerEllipsoidDefiningFn3 (r₀ t : ℝ) (a b : Fin 3) (x : Vec3) :
    pderiv3 a (pderiv3 b (kasnerEllipsoidDefiningFn3 r₀ t)) x =
      if a = b then
        (if a = 2 then 2 * ((kasnerScale (r₀ / 3) t) ^ 2)⁻¹
         else 2 * (kasnerScale (r₀ / 3) t) ^ 4)
      else 0 := by
  have h1 : pderiv3 b (kasnerEllipsoidDefiningFn3 r₀ t) = fun y : Vec3 =>
      if b = 2 then 2 * ((kasnerScale (r₀ / 3) t) ^ 2)⁻¹ * y 2
      else 2 * (kasnerScale (r₀ / 3) t) ^ 4 * y b :=
    funext (pderiv3_kasnerEllipsoidDefiningFn3 r₀ t b)
  rw [h1]
  by_cases hb : b = 2
  · subst hb
    simp only [↓reduceIte]
    unfold pderiv3
    rw [((hasFDerivAt_coord3 2 x).const_mul (2 * ((kasnerScale (r₀ / 3) t) ^ 2)⁻¹)).fderiv]
    change 2 * ((kasnerScale (r₀ / 3) t) ^ 2)⁻¹ * basisVec3 a 2 = _
    fin_cases a <;> simp [basisVec3_apply]
  · simp only [hb, ↓reduceIte]
    unfold pderiv3
    rw [((hasFDerivAt_coord3 b x).const_mul (2 * (kasnerScale (r₀ / 3) t) ^ 4)).fderiv]
    change 2 * (kasnerScale (r₀ / 3) t) ^ 4 * basisVec3 a b = _
    fin_cases a <;> fin_cases b <;> simp [basisVec3_apply] at hb ⊢

/-- Smooth compact embedded `2`-ellipsoid `kasnerTrappedEllipsoid3 r₀ t` on the constant-`t` slice
(`t < r₀ / 3`) of `kasnerMetric4 c (r₀ / 3)`. -/
def kasnerTrappedEllipsoid3 (r₀ t : ℝ) (hr₀ : 0 < r₀) (ht : t < r₀ / 3) : ClosedSurface3 where
  definingFn := kasnerEllipsoidDefiningFn3 r₀ t
  contDiff_definingFn := (contDiff_kasnerEllipsoidDefiningFn3 r₀ t).of_le (by decide)
  compact_carrier := by
    let T : ℝ := r₀ / 3
    have hT : 0 < T := by dsimp [T]; linarith
    let s : ℝ := kasnerScale T t
    have hs_pos : 0 < s := kasnerScale_pos hT ht
    let r : ℝ := 7 * (T - t)
    have hr_pos : 0 < r := by dsimp [r, T]; linarith
    let m : ℝ := min (s ^ 4) ((s ^ 2)⁻¹)
    have hm_pos : 0 < m := lt_min (by positivity) (by positivity)
    have hclosed : IsClosed {x : Vec3 | kasnerEllipsoidDefiningFn3 r₀ t x = 0} :=
      isClosed_singleton.preimage (contDiff_kasnerEllipsoidDefiningFn3 r₀ t).continuous
    refine (isCompact_closedBall (0 : Vec3) (r / Real.sqrt m)).of_isClosed_subset hclosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hF : s ^ 4 * ((x 0) ^ 2 + (x 1) ^ 2) + (s ^ 2)⁻¹ * (x 2) ^ 2 = r ^ 2 := by
      change kasnerEllipsoidDefiningFn3 r₀ t x = 0 at hx
      unfold kasnerEllipsoidDefiningFn3 at hx
      dsimp [s, r, T] at hx ⊢
      linarith
    have hm1 : m ≤ s ^ 4 := min_le_left _ _
    have hm2 : m ≤ (s ^ 2)⁻¹ := min_le_right _ _
    have hsq : m * ‖x‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_sq_eq_sum_fin3]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hle_div : ‖x‖ ^ 2 ≤ (r / Real.sqrt m) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hm_pos), le_div_iff₀ hm_pos]
      linarith
    have hrhs_pos : 0 ≤ r / Real.sqrt m := by positivity
    nlinarith [norm_nonneg x]
  nonempty_carrier := by
    let T : ℝ := r₀ / 3
    have hT : 0 < T := by dsimp [T]; linarith
    let s : ℝ := kasnerScale T t
    have hs_ne : s ≠ 0 := ne_of_gt (kasnerScale_pos hT ht)
    let r : ℝ := 7 * (T - t)
    let x0 : Vec3 := (r / s ^ 2) • basisVec3 0
    have hx0_0 : x0 0 = r / s ^ 2 := by simp [x0, basisVec3_apply]
    have hx0_1 : x0 1 = 0 := by simp [x0, basisVec3_apply]
    have hx0_2 : x0 2 = 0 := by simp [x0, basisVec3_apply]
    refine ⟨x0, ?_⟩
    change kasnerEllipsoidDefiningFn3 r₀ t x0 = 0
    unfold kasnerEllipsoidDefiningFn3
    rw [hx0_0, hx0_1, hx0_2]
    dsimp [s, r, T] at hs_ne ⊢
    field_simp [hs_ne]; ring
  regular_carrier := by
    intro x hx
    let T : ℝ := r₀ / 3
    have hT : 0 < T := by dsimp [T]; linarith
    let s : ℝ := kasnerScale T t
    have hs_pos : 0 < s := kasnerScale_pos hT ht
    let r : ℝ := 7 * (T - t)
    have hr_pos : 0 < r := by dsimp [r, T]; linarith
    intro hzero
    simp only [pderiv3_kasnerEllipsoidDefiningFn3, Fin.sum_univ_three, Fin.isValue,
      ↓reduceIte, Fin.reduceEq] at hzero
    have hs4_pos : 0 < (2 * s ^ 4) ^ 2 := by positivity
    have hsinv_pos : 0 < (2 * (s ^ 2)⁻¹) ^ 2 := by positivity
    have hx0 : x 0 = 0 := by
      have : (2 * s ^ 4 * x 0) ^ 2 ≤ 0 := by
        dsimp [s, T] at hs4_pos hsinv_pos ⊢
        nlinarith [sq_nonneg (2 * kasnerScale (r₀ / 3) t ^ 4 * x 1),
          sq_nonneg (2 * (kasnerScale (r₀ / 3) t ^ 2)⁻¹ * x 2)]
      have hsq0 : (x 0) ^ 2 ≤ 0 := by
        dsimp [s, T] at hs4_pos
        nlinarith
      nlinarith [sq_nonneg (x 0)]
    have hx1 : x 1 = 0 := by
      have : (2 * s ^ 4 * x 1) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (2 * kasnerScale (r₀ / 3) t ^ 4 * x 0),
          sq_nonneg (2 * (kasnerScale (r₀ / 3) t ^ 2)⁻¹ * x 2)]
      have hsq1 : (x 1) ^ 2 ≤ 0 := by
        dsimp [s, T] at hs4_pos
        nlinarith
      nlinarith [sq_nonneg (x 1)]
    have hx2 : x 2 = 0 := by
      have : (2 * (s ^ 2)⁻¹ * x 2) ^ 2 ≤ 0 := by
        dsimp [s, T]
        nlinarith [sq_nonneg (2 * kasnerScale (r₀ / 3) t ^ 4 * x 0),
          sq_nonneg (2 * kasnerScale (r₀ / 3) t ^ 4 * x 1)]
      have hsq2 : (x 2) ^ 2 ≤ 0 := by
        dsimp [s, T] at hsinv_pos
        nlinarith
      nlinarith [sq_nonneg (x 2)]
    unfold kasnerEllipsoidDefiningFn3 at hx
    rw [hx0, hx1, hx2] at hx
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
      zero_sub] at hx
    dsimp [r, T] at hr_pos
    nlinarith

/-- **Dynamical compact trapped-surface emergence & curvature blowup in 4D Einstein vacuum evolution**:
For any `c > 0`, `r₀ > 0`, and any target ball radius `δ ∈ (0, r₀]`:
1. **Non-trapping at `t = 0`**: `Metric.ball 0 δ` (and indeed the entire cylinder
   `{(x 0)² + (x 1)² ≤ r₀²}`) contains *no* compact embedded `C²` trapped `2`-surface of any
   topology or geometry at `t = 0`;
2. **Dynamical trapped-surface emergence at `t ∈ [t_δ, r₀ / 3)`**: there exists an explicit
   threshold time `t_δ ∈ (0, r₀ / 3)` such that for every `t ∈ [t_δ, r₀ / 3)` (prior to the 4D
   curvature singularity at `t = r₀ / 3`, and strictly inside the causal future domain of dependence
   of the flat-Kasner core `{‖x‖ ≤ (21 / 10) r₀}` of the globally asymptotically flat 3D vacuum
   initial data), the evolved constant-`t` slice `{t} × B(0, δ)` of the exact 4D Lorentzian Einstein
   vacuum spacetime `kasnerMetric4 c (r₀ / 3)` (`Ric^{(4)} = 0`) contains the smooth compact
   embedded trapped `2`-ellipsoid `kasnerTrappedEllipsoid3 r₀ t ⊂ B(0, δ)`;
3. **Simultaneous 3D & 4D curvature blowup**: along `[t_δ, r₀ / 3)`, the spatial slice extrinsic
   curvature blows up as `|k_t|_{g_t}² = 1 / (c² (r₀ / 3 - t)²) → +∞` and the 4D spacetime
   Kretschmann scalar blows up as `K^{(4)}(t, x) = 64 / (27 c⁴ (r₀ / 3 - t)⁴) → +∞`. -/
theorem dynamical_trapped_surface_emergence_kasner4
    {c r₀ δ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (hδ_pos : 0 < δ) (hδ_le : δ ≤ r₀) :
    (∀ S : ClosedSurface3,
      ¬ IsTrappedSurface3 (flatScaledMetric3 c) (kasnerCoreSecondFund3 c r₀)
          S (Metric.ball 0 δ)) ∧
    ∃ t_δ : ℝ, 0 < t_δ ∧ t_δ < r₀ / 3 ∧
      ∀ t : ℝ, ∀ (_ht_ge : t_δ ≤ t) (ht_lt : t < r₀ / 3),
        IsTrappedSurface3
          (kasnerSliceMetric3 c (r₀ / 3) t)
          (kasnerSliceSecondFund3 c (r₀ / 3) t)
          (kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt)
          (Metric.ball 0 δ) ∧
        (∀ x ∈ Metric.ball (0 : Vec3) δ,
          covNormSq3 (kasnerSliceMetric3 c (r₀ / 3) t)
            (kasnerSliceSecondFund3 c (r₀ / 3) t) x =
            1 / (c ^ 2 * (r₀ / 3 - t) ^ 2) ∧
          kretschmann4 (kasnerMetric4 c (r₀ / 3)) (mkSpacetimePt4 t x) =
            64 / (27 * c ^ 4 * (r₀ / 3 - t) ^ 4)) := by
  refine ⟨fun S => no_trapped_surface_kasnerCore_subcylinder3 hc hr₀ ?_ S, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    change (x 0) ^ 2 + (x 1) ^ 2 ≤ r₀ ^ 2
    have hnorm : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 < δ ^ 2 := by
      rw [← norm_sq_eq_sum_fin3]
      exact sq_lt_sq' (by linarith [norm_nonneg x]) hx
    have hδ2 : δ ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ (le_of_lt hδ_pos) hδ_le 2
    nlinarith [sq_nonneg (x 2)]
  · let T : ℝ := r₀ / 3
    have hT : 0 < T := by dsimp [T]; linarith
    let q : ℝ := δ / (4 * r₀)
    have hq_pos : 0 < q := div_pos hδ_pos (by positivity)
    have hq_le : q ≤ 1 / 4 := by
      dsimp [q]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hq3_pos : 0 < q ^ 3 := pow_pos hq_pos 3
    have hq3_lt1 : q ^ 3 < 1 := by
      have : q < 1 := lt_of_le_of_lt hq_le (by norm_num)
      exact pow_lt_one₀ (le_of_lt hq_pos) this (by norm_num)
    let t_δ : ℝ := T * (1 - q ^ 3)
    have htδ_pos : 0 < t_δ := mul_pos hT (by linarith)
    have htδ_lt : t_δ < r₀ / 3 := by
      change T * (1 - q ^ 3) < T
      nlinarith
    refine ⟨t_δ, htδ_pos, htδ_lt, fun t ht_ge ht_lt => ?_⟩
    let s : ℝ := kasnerScale T t
    have hs_pos : 0 < s := kasnerScale_pos hT ht_lt
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_le_q : s ≤ q := by
      have hrat_le : (T - t) / T ≤ q ^ 3 := by
        rw [div_le_iff₀ hT]
        dsimp [t_δ] at ht_ge
        nlinarith
      have hrat_pos : 0 ≤ (T - t) / T := le_of_lt (div_pos (by dsimp [T] at ht_lt ⊢; linarith) hT)
      calc s = ((T - t) / T) ^ ((1 : ℝ) / 3) := rfl
        _ ≤ (q ^ 3) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hrat_pos hrat_le (by norm_num)
        _ = q := by
            rw [← Real.rpow_natCast q 3, ← Real.rpow_mul (le_of_lt hq_pos)]
            norm_num
    have hs_le1 : s ≤ 1 := le_trans hs_le_q (le_trans hq_le (by norm_num))
    let r : ℝ := 7 * (T - t)
    have hr_pos : 0 < r := by dsimp [r, T] at ht_lt ⊢; linarith
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hcube : T * s ^ 3 = T - t := mul_kasnerScale_pow_three hT ht_lt
    have hr_eq_s : r = (7 / 3 : ℝ) * r₀ * s ^ 3 := by
      dsimp [r]; rw [← hcube]; dsimp [T]; ring
    have hsub_ball : (kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt).carrier ⊆ Metric.ball 0 δ := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      have hF : s ^ 4 * ((x 0) ^ 2 + (x 1) ^ 2) + (s ^ 2)⁻¹ * (x 2) ^ 2 = r ^ 2 := by
        change kasnerEllipsoidDefiningFn3 r₀ t x = 0 at hx
        unfold kasnerEllipsoidDefiningFn3 at hx
        dsimp [s, r, T] at hx ⊢
        linarith
      have h01 : (x 0) ^ 2 + (x 1) ^ 2 ≤ ((7 / 3 : ℝ) * r₀ * s) ^ 2 := by
        have h1 : s ^ 4 * ((x 0) ^ 2 + (x 1) ^ 2) ≤ r ^ 2 := by
          nlinarith [sq_nonneg (x 2), inv_pos.mpr (sq_pos_of_pos hs_pos)]
        rw [hr_eq_s] at h1
        have h2 : s ^ 4 * ((x 0) ^ 2 + (x 1) ^ 2) ≤ s ^ 4 * ((7 / 3 : ℝ) * r₀ * s) ^ 2 := by
          linarith [show ((7 / 3 : ℝ) * r₀ * s ^ 3) ^ 2 = s ^ 4 * ((7 / 3 : ℝ) * r₀ * s) ^ 2 by ring]
        have hs4_pos : 0 < s ^ 4 := pow_pos hs_pos 4
        nlinarith
      have h2_bd : (x 2) ^ 2 ≤ ((7 / 3 : ℝ) * r₀ * s) ^ 2 := by
        have h1 : (s ^ 2)⁻¹ * (x 2) ^ 2 ≤ r ^ 2 := by
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), pow_pos hs_pos 4]
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (sq_pos_of_pos hs_pos))
        have hcancel : s ^ 2 * ((s ^ 2)⁻¹ * (x 2) ^ 2) = (x 2) ^ 2 := by
          field_simp [hs_ne]
        rw [hcancel, hr_eq_s] at hmul
        have hs6_le1 : s ^ 6 ≤ 1 := pow_le_one₀ (le_of_lt hs_pos) hs_le1
        calc (x 2) ^ 2 ≤ s ^ 2 * ((7 / 3 : ℝ) * r₀ * s ^ 3) ^ 2 := hmul
          _ = ((7 / 3 : ℝ) * r₀ * s) ^ 2 * s ^ 6 := by ring
          _ ≤ ((7 / 3 : ℝ) * r₀ * s) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hs6_le1 (sq_nonneg _)
          _ = ((7 / 3 : ℝ) * r₀ * s) ^ 2 := mul_one _
      have hnorm_lt : ‖x‖ ^ 2 < (4 * r₀ * s) ^ 2 := by
        rw [norm_sq_eq_sum_fin3]
        have hrs_pos : 0 < r₀ * s := mul_pos hr₀ hs_pos
        nlinarith [sq_pos_of_pos hrs_pos]
      have h4rs_le_δ : 4 * r₀ * s ≤ δ := by
        calc 4 * r₀ * s ≤ 4 * r₀ * q :=
              mul_le_mul_of_nonneg_left hs_le_q (by positivity)
          _ = δ := by
              dsimp [q]
              exact mul_div_cancel₀ δ (ne_of_gt (by positivity : 0 < 4 * r₀))
      have hlt_4rs : ‖x‖ < 4 * r₀ * s := by
        nlinarith [norm_nonneg x, mul_pos hr₀ hs_pos]
      linarith
    have htrap : IsTrappedSurface3
        (kasnerSliceMetric3 c T t) (kasnerSliceSecondFund3 c T t)
        (kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt) (Metric.ball 0 δ) := by
      refine ⟨hsub_ball, fun x hx => ?_⟩
      let g_t := kasnerSliceMetric3 c T t
      let k_t := kasnerSliceSecondFund3 c T t
      let F := (kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt).definingFn
      have hF_def : F = kasnerEllipsoidDefiningFn3 r₀ t := rfl
      have hF0 : s ^ 4 * ((x 0) ^ 2 + (x 1) ^ 2) + (s ^ 2)⁻¹ * (x 2) ^ 2 = r ^ 2 := by
        change kasnerEllipsoidDefiningFn3 r₀ t x = 0 at hx
        unfold kasnerEllipsoidDefiningFn3 at hx
        dsimp [s, r, T] at hx ⊢
        linarith
      have hF0_mul : (kasnerScale (r₀ / 3) t) ^ 6 * ((x 0) ^ 2 + (x 1) ^ 2) + (x 2) ^ 2 =
          (kasnerScale (r₀ / 3) t) ^ 2 * r ^ 2 := by
        have hmul := congrArg ((kasnerScale (r₀ / 3) t) ^ 2 * ·) hF0
        dsimp [s, T] at hs_ne hmul
        field_simp [hs_ne] at hmul
        linarith
      have hc_ne : c ≠ 0 := ne_of_gt hc
      have hT_ne : T ≠ 0 := ne_of_gt hT
      have hginv := inv_kasnerSliceMetric3 hc hT ht_lt x
      have hchris : ∀ m a b : Fin 3, christoffel3 g_t x m a b = 0 := by
        intro m a b; dsimp [g_t]; unfold kasnerSliceMetric3; exact christoffel3_const _ x m a b
      have hgrad : gradNorm3 g_t F x = 2 * r / c := by
        unfold gradNorm3
        dsimp [g_t]
        rw [hginv, hF_def]
        have hsum : (∑ a : Fin 3, ∑ b : Fin 3,
            (Matrix.diagonal (fun i : Fin 3 =>
              if i = 2 then (c ^ 2 * ((kasnerScale T t) ^ 2)⁻¹)⁻¹
              else (c ^ 2 * (kasnerScale T t) ^ 4)⁻¹)) a b *
              pderiv3 a (kasnerEllipsoidDefiningFn3 r₀ t) x *
              pderiv3 b (kasnerEllipsoidDefiningFn3 r₀ t) x) = (2 * r / c) ^ 2 := by
          simp only [Fin.sum_univ_three, Matrix.diagonal_apply, pderiv3_kasnerEllipsoidDefiningFn3]
          norm_num
          dsimp [s, T] at hs_ne ⊢
          field_simp [hc_ne, hs_ne]
          linarith [hF0_mul]
        rw [hsum, Real.sqrt_sq (by positivity)]
      have hN : ∀ a : Fin 3, unitNormal3 g_t F x a = x a / (c * r) := by
        intro a
        unfold unitNormal3
        rw [hgrad]
        dsimp [g_t]
        rw [hginv, hF_def]
        fin_cases a <;>
          simp only [Fin.sum_univ_three, Matrix.diagonal_apply, pderiv3_kasnerEllipsoidDefiningFn3] <;>
          norm_num <;>
          (dsimp [s, T] at hs_ne ⊢; field_simp [hc_ne, hs_ne, hr_ne])
      have hH : meanCurvature3 g_t F x = 2 / (c * r) := by
        unfold meanCurvature3 tangentialProj3
        rw [hgrad]
        simp only [hN, hchris, zero_mul, sum_const_zero, sub_zero]
        dsimp [g_t]
        rw [hginv, hF_def]
        simp only [Fin.sum_univ_three, Matrix.diagonal_apply,
          pderiv3_pderiv3_kasnerEllipsoidDefiningFn3]
        norm_num
        dsimp [s, T] at hs_ne ⊢
        field_simp [hc_ne, hs_ne, hr_ne]
        linarith [hF0_mul]
      have htr : surfaceTrace3 g_t k_t F x =
          -(1 / (3 * c * (T - t))) * (1 + 3 * (s ^ 2)⁻¹ * (x 2) ^ 2 / r ^ 2) := by
        unfold surfaceTrace3 tangentialProj3
        simp only [hN]
        dsimp [g_t, k_t]
        rw [hginv]
        unfold kasnerSliceSecondFund3
        simp only [Fin.sum_univ_three, Matrix.diagonal_apply]
        norm_num
        have hTt_ne : T - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht_lt)
        dsimp [s, T] at hs_ne hT_ne hTt_ne hcube ⊢
        rw [← hcube]
        field_simp [hc_ne, hs_ne, hr_ne, hT_ne]
        linarith [hF0_mul]
      have hTt_pos : 0 < T - t := by dsimp [T] at ht_lt ⊢; linarith
      have htr_le : surfaceTrace3 g_t k_t F x ≤ -(1 / (3 * c * (T - t))) := by
        rw [htr]
        have hnn : 0 ≤ (1 / (3 * c * (T - t))) * (3 * (s ^ 2)⁻¹ * (x 2) ^ 2 / r ^ 2) := by
          positivity
        linarith
      have hH_eq : meanCurvature3 g_t F x = 2 / (7 * c * (T - t)) := by
        rw [hH]; dsimp [r]; ring
      rw [hH_eq]
      have h1 : -(1 / (3 * c * (T - t))) + 2 / (7 * c * (T - t)) =
          -(1 / (21 * c * (T - t))) := by
        have : T - t ≠ 0 := ne_of_gt hTt_pos
        field_simp [hc_ne]; ring
      have h2 : -(1 / (3 * c * (T - t))) - 2 / (7 * c * (T - t)) =
          -(13 / (21 * c * (T - t))) := by
        have : T - t ≠ 0 := ne_of_gt hTt_pos
        field_simp [hc_ne]; ring
      have hp1 : 0 < 1 / (21 * c * (T - t)) := by positivity
      have hp2 : 0 < 13 / (21 * c * (T - t)) := by positivity
      exact ⟨by linarith, by linarith⟩
    refine ⟨htrap, fun x _ => ⟨?_, ?_⟩⟩
    · exact (satisfiesVacuumConstraints3_kasnerSlice hc hT ht_lt).2 x
    · have hp : (mkSpacetimePt4 t x) 0 < r₀ / 3 := by simpa using ht_lt
      simpa using kretschmann4_kasnerMetric4 hc hT hp

/-! ### 6. Punctured-domain barriers and diffeomorphism / neck pullback covariance -/

/-- **Punctured-domain (`Ω \ {0}`) global barrier theorem**:
If `(g, k)` is Riemannian on `Ω ⊆ ℝ³` and `Φ : ℝ³ → ℝ` is continuous on `Ω`, vanishes at `0`
(`Φ 0 = 0`), is strictly positive on `Ω \ {0}`, and on `Ω \ {0}` is `C²`, regular
(`∑ i, (pderiv3 i Φ p)² ≠ 0`), and satisfies `0 ≤ surfaceTrace3 g k Φ p + meanCurvature3 g Φ p`,
then `(Ω, g, k)` contains *no* compact embedded `C²` trapped `2`-surface `S : ClosedSurface3`
of any topology or geometry (even if `0 ∈ S.carrier`). -/
theorem no_trapped_surface_of_punctured_barrier3
    {g k : Sym2Field3} {Ω : Set Vec3} {Φ : Vec3 → ℝ}
    (hRiem : IsRiemannianMetric3 g Ω)
    (hΦ_cont : ContinuousOn Φ Ω)
    (hΦ_zero : Φ 0 = 0)
    (hΦ_pos : ∀ p ∈ Ω, p ≠ 0 → 0 < Φ p)
    (hΦ_cd : ∀ p ∈ Ω, p ≠ 0 → ContDiffAt ℝ 2 Φ p)
    (hΦ_reg : ∀ p ∈ Ω, p ≠ 0 → ∑ i : Fin 3, (pderiv3 i Φ p) ^ 2 ≠ 0)
    (hbarrier : ∀ p ∈ Ω, p ≠ 0 →
      0 ≤ surfaceTrace3 g k Φ p + meanCurvature3 g Φ p)
    (S : ClosedSurface3) :
    ¬ IsTrappedSurface3 g k S Ω := by
  intro htrap
  obtain ⟨q, hqS, hq_pos, _⟩ := exists_max_normSq3_pos S
  have hqΩ : q ∈ Ω := htrap.1 hqS
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0] at hq_pos; unfold normSq3 at hq_pos; simp at hq_pos
  obtain ⟨p, hpS, hp_max⟩ :=
    S.compact_carrier.exists_isMaxOn S.nonempty_carrier (hΦ_cont.mono htrap.1)
  have hpΩ : p ∈ Ω := htrap.1 hpS
  have hΦp_pos : 0 < Φ p := lt_of_lt_of_le (hΦ_pos q hqΩ hq_ne) (hp_max hqS)
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, hΦ_zero] at hΦp_pos; exact lt_irrefl 0 hΦp_pos
  exact no_trapped_surface_of_barrier_max3 hpS (hRiem p hpΩ)
    (hΦ_cd p hpΩ hp_ne) (hΦ_reg p hpΩ hp_ne) (fun x hx => hp_max hx)
    (hbarrier p hpΩ hp_ne) htrap

lemma gradNorm3_constScale {g : Sym2Field3} {c : ℝ} (hc : 0 < c)
    (F : Vec3 → ℝ) (x : Vec3) :
    gradNorm3 (fun z => (c ^ 2) • g z) F x = c⁻¹ * gradNorm3 g F x := by
  have hc2_ne : c ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hc)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  unfold gradNorm3
  rw [inv_smul_mat_fin3 (g x) hc2_ne]
  have hfac :
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((c ^ 2)⁻¹ • (g x)⁻¹) a b * pderiv3 a F x * pderiv3 b F x) =
      (c⁻¹) ^ 2 * (∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 a F x * pderiv3 b F x) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    field_simp [hc_ne]
  rw [hfac, Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hc))]

lemma unitNormal3_constScale {g : Sym2Field3} {c : ℝ} (hc : 0 < c)
    (F : Vec3 → ℝ) (x : Vec3) (a : Fin 3) :
    unitNormal3 (fun z => (c ^ 2) • g z) F x a = c⁻¹ * unitNormal3 g F x a := by
  have hc2_ne : c ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hc)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  unfold unitNormal3
  rw [gradNorm3_constScale hc, inv_smul_mat_fin3 (g x) hc2_ne]
  have hnum : (∑ b : Fin 3, ((c ^ 2)⁻¹ • (g x)⁻¹) a b * pderiv3 b F x) =
      (c ^ 2)⁻¹ * (∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 b F x) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [hnum, div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
  have hc_rel : (c ^ 2)⁻¹ * c = c⁻¹ := by field_simp [hc_ne]
  calc ((c ^ 2)⁻¹ * ∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 b F x) * (c * (gradNorm3 g F x)⁻¹)
      = ((c ^ 2)⁻¹ * c) * ((∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 b F x) * (gradNorm3 g F x)⁻¹) := by
          ring
    _ = c⁻¹ * ((∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 b F x) * (gradNorm3 g F x)⁻¹) := by
          rw [hc_rel]

lemma tangentialProj3_constScale {g : Sym2Field3} {c : ℝ} (hc : 0 < c)
    (F : Vec3 → ℝ) (x : Vec3) (a b : Fin 3) :
    tangentialProj3 (fun z => (c ^ 2) • g z) F x a b =
      (c ^ 2)⁻¹ * tangentialProj3 g F x a b := by
  have hc2_ne : c ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hc)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  unfold tangentialProj3
  rw [inv_smul_mat_fin3 (g x) hc2_ne, unitNormal3_constScale hc, unitNormal3_constScale hc]
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp [hc_ne]

lemma surfaceTrace3_constScale {g k : Sym2Field3} {c : ℝ} (hc : 0 < c)
    (F : Vec3 → ℝ) (x : Vec3) :
    surfaceTrace3 (fun z => (c ^ 2) • g z) (fun z => c • k z) F x =
      c⁻¹ * surfaceTrace3 g k F x := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  unfold surfaceTrace3
  simp_rw [tangentialProj3_constScale hc, Matrix.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_three]
  field_simp [hc_ne]

lemma meanCurvature3_constScale {g : Sym2Field3} {c : ℝ} (hc : 0 < c)
    {x : Vec3} (hg_diff : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => g y a b) x)
    (F : Vec3 → ℝ) :
    meanCurvature3 (fun z => (c ^ 2) • g z) F x = c⁻¹ * meanCurvature3 g F x := by
  have hc2_ne : c ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hc)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hchris : ∀ m a b : Fin 3,
      christoffel3 (fun z => (c ^ 2) • g z) x m a b = christoffel3 g x m a b := by
    intro m a b
    unfold christoffel3
    rw [inv_smul_mat_fin3 (g x) hc2_ne]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [pderiv3_const_mul (hg_diff b d) (c ^ 2) a,
        pderiv3_const_mul (hg_diff a d) (c ^ 2) b,
        pderiv3_const_mul (hg_diff a b) (c ^ 2) d]
    field_simp [hc2_ne]
  unfold meanCurvature3
  rw [gradNorm3_constScale hc, mul_inv, inv_inv]
  simp_rw [tangentialProj3_constScale hc, hchris]
  have hc_rel : c * (c ^ 2)⁻¹ = c⁻¹ := by field_simp [hc_ne]
  calc (c * (gradNorm3 g F x)⁻¹) *
        (∑ a : Fin 3, ∑ b : Fin 3, ((c ^ 2)⁻¹ * tangentialProj3 g F x a b) *
          (pderiv3 a (pderiv3 b F) x - ∑ m : Fin 3, christoffel3 g x m a b * pderiv3 m F x))
      = (c * (c ^ 2)⁻¹) * ((gradNorm3 g F x)⁻¹ *
          (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
            (pderiv3 a (pderiv3 b F) x - ∑ m : Fin 3, christoffel3 g x m a b * pderiv3 m F x))) := by
          simp only [Fin.sum_univ_three]; ring
    _ = c⁻¹ * ((gradNorm3 g F x)⁻¹ *
          (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
            (pderiv3 a (pderiv3 b F) x - ∑ m : Fin 3, christoffel3 g x m a b * pderiv3 m F x))) := by
          rw [hc_rel]

private lemma sum_inv_jacobian_mul_pderiv3 {Ψ : Vec3 → Vec3} {F : Vec3 → ℝ} {x : Vec3}
    (hF : DifferentiableAt ℝ F (Ψ x)) (hΨ : DifferentiableAt ℝ Ψ x)
    (hJ : IsUnit (jacobianMat3 Ψ x).det) (p : Fin 3) :
    (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * pderiv3 a (fun y => F (Ψ y)) x) =
      pderiv3 p F (Ψ x) := by
  have hKJ : ∀ m : Fin 3,
      (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * jacobianMat3 Ψ x m a) =
        if m = p then 1 else 0 := fun m => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat3 Ψ x) hJ) m) p
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    calc (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * jacobianMat3 Ψ x m a)
        = ∑ a : Fin 3, jacobianMat3 Ψ x m a * (jacobianMat3 Ψ x)⁻¹ a p :=
            Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = if m = p then 1 else 0 := this
  simp_rw [pderiv3_comp_vec3 hF hΨ]
  have hswap :
      (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p *
        (∑ m : Fin 3, pderiv3 m F (Ψ x) * jacobianMat3 Ψ x m a)) =
      ∑ m : Fin 3, pderiv3 m F (Ψ x) *
        (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * jacobianMat3 Ψ x m a) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hswap]
  simp [hKJ]

lemma pderiv3_regular_pullback {Ψ : Vec3 → Vec3} {F : Vec3 → ℝ} {x : Vec3}
    (hF : DifferentiableAt ℝ F (Ψ x)) (hΨ : DifferentiableAt ℝ Ψ x)
    (hJ : IsUnit (jacobianMat3 Ψ x).det)
    (hreg : ∑ m : Fin 3, (pderiv3 m F (Ψ x)) ^ 2 ≠ 0) :
    ∑ a : Fin 3, (pderiv3 a (fun y => F (Ψ y)) x) ^ 2 ≠ 0 := by
  intro hzero
  have ha0 : ∀ a : Fin 3, pderiv3 a (fun y => F (Ψ y)) x = 0 := by
    simp only [Fin.sum_univ_three] at hzero
    intro a
    fin_cases a <;>
      (dsimp; nlinarith [sq_nonneg (pderiv3 0 (fun y => F (Ψ y)) x),
                 sq_nonneg (pderiv3 1 (fun y => F (Ψ y)) x),
                 sq_nonneg (pderiv3 2 (fun y => F (Ψ y)) x)])
  apply hreg
  have hm0 : ∀ m : Fin 3, pderiv3 m F (Ψ x) = 0 := by
    intro m
    rw [← sum_inv_jacobian_mul_pderiv3 hF hΨ hJ m]
    simp [ha0]
  simp [hm0]

lemma gradNorm3_pullback {Ψ : Vec3 → Vec3} {g : Sym2Field3} {F : Vec3 → ℝ} {x : Vec3}
    (hF : DifferentiableAt ℝ F (Ψ x)) (hΨ : DifferentiableAt ℝ Ψ x)
    (hJ : IsUnit (jacobianMat3 Ψ x).det) (hG : IsUnit (g (Ψ x)).det) :
    gradNorm3 (pullbackSym2_3 Ψ g) (fun y => F (Ψ y)) x = gradNorm3 g F (Ψ x) := by
  unfold gradNorm3
  congr 1
  simp_rw [inv_pullbackSym2_3_apply hJ hG]
  have hfac :
      (∑ a : Fin 3, ∑ b : Fin 3,
        (∑ p : Fin 3, ∑ q : Fin 3,
          (jacobianMat3 Ψ x)⁻¹ a p * (g (Ψ x))⁻¹ p q * (jacobianMat3 Ψ x)⁻¹ b q) *
        pderiv3 a (fun y => F (Ψ y)) x * pderiv3 b (fun y => F (Ψ y)) x) =
      ∑ p : Fin 3, ∑ q : Fin 3, (g (Ψ x))⁻¹ p q *
        (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * pderiv3 a (fun y => F (Ψ y)) x) *
        (∑ b : Fin 3, (jacobianMat3 Ψ x)⁻¹ b q * pderiv3 b (fun y => F (Ψ y)) x) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hfac]
  simp_rw [sum_inv_jacobian_mul_pderiv3 hF hΨ hJ]

lemma unitNormal3_pullback {Ψ : Vec3 → Vec3} {g : Sym2Field3} {F : Vec3 → ℝ} {x : Vec3}
    (hF : DifferentiableAt ℝ F (Ψ x)) (hΨ : DifferentiableAt ℝ Ψ x)
    (hJ : IsUnit (jacobianMat3 Ψ x).det) (hG : IsUnit (g (Ψ x)).det) (a : Fin 3) :
    unitNormal3 (pullbackSym2_3 Ψ g) (fun y => F (Ψ y)) x a =
      ∑ p : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * unitNormal3 g F (Ψ x) p := by
  unfold unitNormal3
  rw [gradNorm3_pullback hF hΨ hJ hG]
  simp_rw [inv_pullbackSym2_3_apply hJ hG]
  have hnum :
      (∑ b : Fin 3,
        (∑ p : Fin 3, ∑ q : Fin 3,
          (jacobianMat3 Ψ x)⁻¹ a p * (g (Ψ x))⁻¹ p q * (jacobianMat3 Ψ x)⁻¹ b q) *
        pderiv3 b (fun y => F (Ψ y)) x) =
      ∑ p : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p *
        (∑ q : Fin 3, (g (Ψ x))⁻¹ p q *
          (∑ b : Fin 3, (jacobianMat3 Ψ x)⁻¹ b q * pderiv3 b (fun y => F (Ψ y)) x)) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hnum]
  simp_rw [sum_inv_jacobian_mul_pderiv3 hF hΨ hJ]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => mul_div_assoc _ _ _

lemma tangentialProj3_pullback {Ψ : Vec3 → Vec3} {g : Sym2Field3} {F : Vec3 → ℝ} {x : Vec3}
    (hF : DifferentiableAt ℝ F (Ψ x)) (hΨ : DifferentiableAt ℝ Ψ x)
    (hJ : IsUnit (jacobianMat3 Ψ x).det) (hG : IsUnit (g (Ψ x)).det) (a b : Fin 3) :
    tangentialProj3 (pullbackSym2_3 Ψ g) (fun y => F (Ψ y)) x a b =
      ∑ p : Fin 3, ∑ q : Fin 3,
        (jacobianMat3 Ψ x)⁻¹ a p * tangentialProj3 g F (Ψ x) p q * (jacobianMat3 Ψ x)⁻¹ b q := by
  unfold tangentialProj3
  rw [inv_pullbackSym2_3_apply hJ hG,
      unitNormal3_pullback hF hΨ hJ hG a,
      unitNormal3_pullback hF hΨ hJ hG b]
  simp only [Fin.sum_univ_three]
  ring

lemma surfaceTrace3_pullback {Ψ : Vec3 → Vec3} {g k : Sym2Field3} {F : Vec3 → ℝ} {x : Vec3}
    (hF : DifferentiableAt ℝ F (Ψ x)) (hΨ : DifferentiableAt ℝ Ψ x)
    (hJ : IsUnit (jacobianMat3 Ψ x).det) (hG : IsUnit (g (Ψ x)).det) :
    surfaceTrace3 (pullbackSym2_3 Ψ g) (pullbackSym2_3 Ψ k) (fun y => F (Ψ y)) x =
      surfaceTrace3 g k F (Ψ x) := by
  have hKJ : ∀ p m : Fin 3,
      (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * jacobianMat3 Ψ x m a) =
        if p = m then 1 else 0 := fun p m => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat3 Ψ x) hJ) m) p
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    calc (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * jacobianMat3 Ψ x m a)
        = ∑ a : Fin 3, jacobianMat3 Ψ x m a * (jacobianMat3 Ψ x)⁻¹ a p :=
            Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = if m = p then 1 else 0 := this
      _ = if p = m then 1 else 0 := by simp [eq_comm]
  have hcontract_k : ∀ p q : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3,
        (jacobianMat3 Ψ x)⁻¹ a p * (jacobianMat3 Ψ x)⁻¹ b q *
          pullbackSym2_3 Ψ k x a b) = k (Ψ x) p q := by
    intro p q
    simp_rw [pullbackSym2_3_apply]
    have hswap :
        (∑ a : Fin 3, ∑ b : Fin 3,
          (jacobianMat3 Ψ x)⁻¹ a p * (jacobianMat3 Ψ x)⁻¹ b q *
            (∑ m : Fin 3, ∑ n : Fin 3,
              jacobianMat3 Ψ x m a * k (Ψ x) m n * jacobianMat3 Ψ x n b)) =
        ∑ m : Fin 3, ∑ n : Fin 3, k (Ψ x) m n *
          (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * jacobianMat3 Ψ x m a) *
          (∑ b : Fin 3, (jacobianMat3 Ψ x)⁻¹ b q * jacobianMat3 Ψ x n b) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hswap]
    simp [hKJ]
  unfold surfaceTrace3
  simp_rw [tangentialProj3_pullback hF hΨ hJ hG]
  have hfac :
      (∑ a : Fin 3, ∑ b : Fin 3,
        (∑ p : Fin 3, ∑ q : Fin 3,
          (jacobianMat3 Ψ x)⁻¹ a p * tangentialProj3 g F (Ψ x) p q * (jacobianMat3 Ψ x)⁻¹ b q) *
        pullbackSym2_3 Ψ k x a b) =
      ∑ p : Fin 3, ∑ q : Fin 3, tangentialProj3 g F (Ψ x) p q *
        (∑ a : Fin 3, ∑ b : Fin 3,
          (jacobianMat3 Ψ x)⁻¹ a p * (jacobianMat3 Ψ x)⁻¹ b q * pullbackSym2_3 Ψ k x a b) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hfac]
  simp_rw [hcontract_k]

lemma meanCurvature3_pullback {Ψ : Vec3 → Vec3} {g : Sym2Field3} {F : Vec3 → ℝ} {x : Vec3}
    (hΨ : ContDiff ℝ 2 Ψ)
    (hF_cd : ContDiffAt ℝ 2 F (Ψ x))
    (hg_diff : ∀ p q : Fin 3, Differentiable ℝ (fun z => g z p q))
    (hg_symm : ∀ z : Vec3, (g z).IsSymm)
    (hJ : IsUnit (jacobianMat3 Ψ x).det)
    (hG : IsUnit (g (Ψ x)).det) :
    meanCurvature3 (pullbackSym2_3 Ψ g) (fun y => F (Ψ y)) x = meanCurvature3 g F (Ψ x) := by
  have hΨ_diff : ∀ y : Vec3, DifferentiableAt ℝ Ψ y :=
    fun y => (hΨ.of_le one_le_two).differentiable one_ne_zero y
  have hF_diff : DifferentiableAt ℝ F (Ψ x) := hF_cd.differentiableAt (by simp)
  have hdf : DifferentiableAt ℝ (fun q : Vec3 => (fderiv ℝ F q : Vec3 →L[ℝ] ℝ)) (Ψ x) :=
    (hF_cd.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by simp)
  have hdF_diff : ∀ m : Fin 3, DifferentiableAt ℝ (pderiv3 m F) (Ψ x) := by
    intro m
    let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 m)
    exact ev.differentiableAt.comp (Ψ x) hdf
  have hJ_diff : ∀ m b : Fin 3, DifferentiableAt ℝ (fun y => jacobianMat3 Ψ y m b) x := by
    intro m b
    have hcm : ContDiff ℝ 2 (fun y => Ψ y m) := contDiff_coord_comp3 hΨ m
    exact (contDiff_pderiv3 (n := 1) b hcm (by norm_num)).differentiable one_ne_zero x
  have hev_F_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F (Ψ y) := by
    have hev_z : ∀ᶠ z in 𝓝 (Ψ x), DifferentiableAt ℝ F z :=
      (hF_cd.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
    exact hΨ.continuous.continuousAt.eventually hev_z
  have hdd : ∀ a b : Fin 3,
      pderiv3 a (pderiv3 b (fun y => F (Ψ y))) x =
        ∑ m : Fin 3,
          ((∑ r : Fin 3, pderiv3 r (pderiv3 m F) (Ψ x) * jacobianMat3 Ψ x r a) *
            jacobianMat3 Ψ x m b +
           pderiv3 m F (Ψ x) * pderiv3 a (pderiv3 b (fun y => Ψ y m)) x) := by
    intro a b
    have hev_b : pderiv3 b (fun y => F (Ψ y)) =ᶠ[nhds x]
        fun y => ∑ m : Fin 3, pderiv3 m F (Ψ y) * jacobianMat3 Ψ y m b := by
      filter_upwards [hev_F_diff] with y hy
      exact pderiv3_comp_vec3 hy (hΨ_diff y) b
    rw [pderiv3_eq_of_eventuallyEq hev_b a]
    have hcomp_m : ∀ m : Fin 3, DifferentiableAt ℝ (fun y => pderiv3 m F (Ψ y)) x :=
      fun m => (hdF_diff m).comp x (hΨ_diff x)
    rw [pderiv3_sum univ (fun m _ => (hcomp_m m).fun_mul (hJ_diff m b)) a]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pderiv3_mul (hcomp_m m) (hJ_diff m b) a,
        pderiv3_comp_vec3 (hdF_diff m) (hΨ_diff x) a]
    unfold jacobianMat3
    ring
  have hchris_contract : ∀ a b : Fin 3,
      (∑ c : Fin 3, christoffel3 (pullbackSym2_3 Ψ g) x c a b *
        pderiv3 c (fun y => F (Ψ y)) x) =
      ∑ l : Fin 3,
        ((∑ r : Fin 3, ∑ m : Fin 3,
            christoffel3 g (Ψ x) l r m * jacobianMat3 Ψ x r a * jacobianMat3 Ψ x m b) +
         pderiv3 a (pderiv3 b (fun y => Ψ y l)) x) * pderiv3 l F (Ψ x) := by
    intro a b
    simp_rw [christoffel3_pullback hΨ hg_diff hg_symm hJ hG]
    let A : Fin 3 → ℝ := fun l =>
      (∑ r : Fin 3, ∑ m : Fin 3,
          christoffel3 g (Ψ x) l r m * jacobianMat3 Ψ x r a * jacobianMat3 Ψ x m b) +
       pderiv3 a (pderiv3 b (fun y => Ψ y l)) x
    change (∑ c : Fin 3, (∑ l : Fin 3, (jacobianMat3 Ψ x)⁻¹ c l * A l) *
        pderiv3 c (fun y => F (Ψ y)) x) = ∑ l : Fin 3, A l * pderiv3 l F (Ψ x)
    have hswap :
        (∑ c : Fin 3, (∑ l : Fin 3, (jacobianMat3 Ψ x)⁻¹ c l * A l) *
          pderiv3 c (fun y => F (Ψ y)) x) =
        ∑ l : Fin 3, A l *
          (∑ c : Fin 3, (jacobianMat3 Ψ x)⁻¹ c l * pderiv3 c (fun y => F (Ψ y)) x) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hswap]
    simp_rw [sum_inv_jacobian_mul_pderiv3 hF_diff (hΨ_diff x) hJ]
  have hcovHess : ∀ a b : Fin 3,
      pderiv3 a (pderiv3 b (fun y => F (Ψ y))) x -
        (∑ c : Fin 3, christoffel3 (pullbackSym2_3 Ψ g) x c a b *
          pderiv3 c (fun y => F (Ψ y)) x) =
      ∑ r : Fin 3, ∑ m : Fin 3,
        (pderiv3 r (pderiv3 m F) (Ψ x) -
          ∑ l : Fin 3, christoffel3 g (Ψ x) l r m * pderiv3 l F (Ψ x)) *
        jacobianMat3 Ψ x r a * jacobianMat3 Ψ x m b := by
    intro a b
    rw [hdd a b, hchris_contract a b]
    simp only [Fin.sum_univ_three]
    ring
  have hKJ : ∀ p r : Fin 3,
      (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * jacobianMat3 Ψ x r a) =
        if p = r then 1 else 0 := fun p r => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat3 Ψ x) hJ) r) p
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    calc (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * jacobianMat3 Ψ x r a)
        = ∑ a : Fin 3, jacobianMat3 Ψ x r a * (jacobianMat3 Ψ x)⁻¹ a p :=
            Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = if r = p then 1 else 0 := this
      _ = if p = r then 1 else 0 := by simp [eq_comm]
  let Hmat : Fin 3 → Fin 3 → ℝ := fun r m =>
    pderiv3 r (pderiv3 m F) (Ψ x) -
      ∑ l : Fin 3, christoffel3 g (Ψ x) l r m * pderiv3 l F (Ψ x)
  have hcontract_H : ∀ p q : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3,
        (jacobianMat3 Ψ x)⁻¹ a p * (jacobianMat3 Ψ x)⁻¹ b q *
          (∑ r : Fin 3, ∑ m : Fin 3,
            Hmat r m * jacobianMat3 Ψ x r a * jacobianMat3 Ψ x m b)) = Hmat p q := by
    intro p q
    have hswap :
        (∑ a : Fin 3, ∑ b : Fin 3,
          (jacobianMat3 Ψ x)⁻¹ a p * (jacobianMat3 Ψ x)⁻¹ b q *
            (∑ r : Fin 3, ∑ m : Fin 3,
              Hmat r m * jacobianMat3 Ψ x r a * jacobianMat3 Ψ x m b)) =
        ∑ r : Fin 3, ∑ m : Fin 3, Hmat r m *
          (∑ a : Fin 3, (jacobianMat3 Ψ x)⁻¹ a p * jacobianMat3 Ψ x r a) *
          (∑ b : Fin 3, (jacobianMat3 Ψ x)⁻¹ b q * jacobianMat3 Ψ x m b) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hswap]
    simp [hKJ]
  unfold meanCurvature3
  rw [gradNorm3_pullback hF_diff (hΨ_diff x) hJ hG]
  congr 1
  simp_rw [tangentialProj3_pullback hF_diff (hΨ_diff x) hJ hG, hcovHess]
  change (∑ a : Fin 3, ∑ b : Fin 3,
      (∑ p : Fin 3, ∑ q : Fin 3,
        (jacobianMat3 Ψ x)⁻¹ a p * tangentialProj3 g F (Ψ x) p q * (jacobianMat3 Ψ x)⁻¹ b q) *
      (∑ r : Fin 3, ∑ m : Fin 3, Hmat r m * jacobianMat3 Ψ x r a * jacobianMat3 Ψ x m b)) =
    ∑ p : Fin 3, ∑ q : Fin 3, tangentialProj3 g F (Ψ x) p q * Hmat p q
  have hfac :
      (∑ a : Fin 3, ∑ b : Fin 3,
        (∑ p : Fin 3, ∑ q : Fin 3,
          (jacobianMat3 Ψ x)⁻¹ a p * tangentialProj3 g F (Ψ x) p q * (jacobianMat3 Ψ x)⁻¹ b q) *
        (∑ r : Fin 3, ∑ m : Fin 3, Hmat r m * jacobianMat3 Ψ x r a * jacobianMat3 Ψ x m b)) =
      ∑ p : Fin 3, ∑ q : Fin 3, tangentialProj3 g F (Ψ x) p q *
        (∑ a : Fin 3, ∑ b : Fin 3,
          (jacobianMat3 Ψ x)⁻¹ a p * (jacobianMat3 Ψ x)⁻¹ b q *
            (∑ r : Fin 3, ∑ m : Fin 3, Hmat r m * jacobianMat3 Ψ x r a * jacobianMat3 Ψ x m b)) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hfac]
  simp_rw [hcontract_H]

/-- **Neck-diffeomorphism pullback invariance of punctured-domain non-trapping barriers**:
If a `C¹` Riemannian metric `gSeed` and extrinsic curvature `kSeed` on `ℝ³` admit a global
punctured-domain (`ℝ³ \ {0}`) non-trapping barrier `Φ : ℝ³ → ℝ`, then for *every* neck compression
index `n : ℕ`, *every* domain `Ω ⊆ ℝ³`, and *every* compact embedded `C²` closed `2`-surface
`S : ClosedSurface3` of arbitrary topology and geometry, the rescaled neck pullback
`(gNeck n gSeed, kNeck n kSeed)` contains **no** trapped surface! -/
theorem no_trapped_surface_gNeck_kNeck_of_punctured_barrier3
    (n : ℕ) {gSeed kSeed : Sym2Field3} {Φ : Vec3 → ℝ}
    (hRiem : IsRiemannianMetric3 gSeed Set.univ)
    (hg_cd : ∀ p q : Fin 3, ContDiff ℝ 1 (fun z => gSeed z p q))
    (hΦ_cont : Continuous Φ)
    (hΦ_zero : Φ 0 = 0)
    (hΦ_pos : ∀ y : Vec3, y ≠ 0 → 0 < Φ y)
    (hΦ_cd : ∀ y : Vec3, y ≠ 0 → ContDiffAt ℝ 2 Φ y)
    (hΦ_reg : ∀ y : Vec3, y ≠ 0 → ∑ i : Fin 3, (pderiv3 i Φ y) ^ 2 ≠ 0)
    (hbarrier : ∀ y : Vec3, y ≠ 0 →
      0 ≤ surfaceTrace3 gSeed kSeed Φ y + meanCurvature3 gSeed Φ y)
    (Ω : Set Vec3) (S : ClosedSurface3) :
    ¬ IsTrappedSurface3 (gNeck n gSeed) (kNeck n kSeed) S Ω := by
  let Ψ : Vec3 → Vec3 := neckDiffeo3 n
  let Φn : Vec3 → ℝ := fun x => Φ (Ψ x)
  have hΨ_cd : ContDiff ℝ 2 Ψ := contDiff_neckDiffeo3 n (k := 2)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, neckDiffeo3]
  have hΨ_ne : ∀ x : Vec3, x ≠ 0 → Ψ x ≠ 0 := by
    intro x hx
    have hscale_pos : 0 < lamNeck n * neckScale n (‖x‖ ^ 2) :=
      mul_pos (lamNeck_pos n)
        (lt_of_lt_of_le (lambdaCore_pos n) (neckScale_bounds n (‖x‖ ^ 2)).1)
    dsimp [Ψ, neckDiffeo3]
    exact smul_ne_zero (ne_of_gt hscale_pos) hx
  have hg_symm : ∀ z : Vec3, (gSeed z).IsSymm := fun z => by
    ext p q
    have := congr_fun (congr_fun (hRiem z trivial).1 p) q
    simpa [Matrix.conjTranspose_apply] using this
  have hG : ∀ z : Vec3, IsUnit (gSeed z).det := fun z =>
    isUnit_iff_ne_zero.mpr (ne_of_gt (hRiem z trivial).det_pos)
  have hg_diff : ∀ p q : Fin 3, Differentiable ℝ (fun z => gSeed z p q) :=
    fun p q => (hg_cd p q).differentiable one_ne_zero
  have hpb_diff : ∀ a b : Fin 3,
      Differentiable ℝ (fun y : Vec3 => pullbackSym2_3 Ψ gSeed y a b) := by
    intro a b
    have heq : (fun y : Vec3 => pullbackSym2_3 Ψ gSeed y a b) =
        fun y : Vec3 => ∑ p : Fin 3, ∑ q : Fin 3,
          jacobianMat3 Ψ y p a * gSeed (Ψ y) p q * jacobianMat3 Ψ y q b :=
      funext fun y => pullbackSym2_3_apply Ψ gSeed y a b
    rw [heq]
    have hJ : ∀ m c : Fin 3, ContDiff ℝ 1 (fun y : Vec3 => jacobianMat3 Ψ y m c) :=
      fun m c => contDiff_pderiv3 (n := 1) c (contDiff_coord_comp3 hΨ_cd m) (by norm_num)
    have hcd : ContDiff ℝ 1 (fun y : Vec3 => ∑ p : Fin 3, ∑ q : Fin 3,
        jacobianMat3 Ψ y p a * gSeed (Ψ y) p q * jacobianMat3 Ψ y q b) :=
      ContDiff.sum fun p _ => ContDiff.sum fun q _ =>
        ((hJ p a).mul ((hg_cd p q).comp (hΨ_cd.of_le one_le_two))).mul (hJ q b)
    exact hcd.differentiable one_ne_zero
  have hc : 0 < (lamNeck n)⁻¹ := inv_pos.mpr (lamNeck_pos n)
  have hRiem_n : IsRiemannianMetric3 (gNeck n gSeed) Ω := by
    intro x _
    unfold gNeck
    exact posDef_smul
      (posDef_pullbackSym2_3 (hRiem (Ψ x) trivial) (isUnit_det_jacobianMat3_neckDiffeo3 n x))
      (sq_pos_of_pos hc)
  refine no_trapped_surface_of_punctured_barrier3
    (Φ := Φn) hRiem_n
    (hΦ_cont.comp hΨ_cd.continuous).continuousOn
    (by dsimp [Φn]; rw [hΨ0, hΦ_zero])
    (fun x _ hx => hΦ_pos (Ψ x) (hΨ_ne x hx))
    (fun x _ hx => (hΦ_cd (Ψ x) (hΨ_ne x hx)).comp x hΨ_cd.contDiffAt)
    (fun x _ hx =>
      pderiv3_regular_pullback
        ((hΦ_cd (Ψ x) (hΨ_ne x hx)).differentiableAt (by simp))
        ((hΨ_cd.of_le one_le_two).differentiable one_ne_zero x)
        (isUnit_det_jacobianMat3_neckDiffeo3 n x)
        (hΦ_reg (Ψ x) (hΨ_ne x hx)))
    (fun x _ hx => ?_) S
  have htr : surfaceTrace3 (gNeck n gSeed) (kNeck n kSeed) Φn x =
      lamNeck n * surfaceTrace3 gSeed kSeed Φ (Ψ x) := by
    unfold gNeck kNeck
    rw [surfaceTrace3_constScale hc, inv_inv,
        surfaceTrace3_pullback
          ((hΦ_cd (Ψ x) (hΨ_ne x hx)).differentiableAt (by simp))
          ((hΨ_cd.of_le one_le_two).differentiable one_ne_zero x)
          (isUnit_det_jacobianMat3_neckDiffeo3 n x)
          (hG (Ψ x))]
  have hH : meanCurvature3 (gNeck n gSeed) Φn x =
      lamNeck n * meanCurvature3 gSeed Φ (Ψ x) := by
    unfold gNeck
    rw [meanCurvature3_constScale hc (fun a b => hpb_diff a b x), inv_inv,
        meanCurvature3_pullback hΨ_cd (hΦ_cd (Ψ x) (hΨ_ne x hx)) hg_diff hg_symm
          (isUnit_det_jacobianMat3_neckDiffeo3 n x) (hG (Ψ x))]
  rw [htr, hH, ← mul_add]
  exact mul_nonneg (le_of_lt (lamNeck_pos n)) (hbarrier (Ψ x) (hΨ_ne x hx))

end TruthMines.WeakCosmicCensorship
