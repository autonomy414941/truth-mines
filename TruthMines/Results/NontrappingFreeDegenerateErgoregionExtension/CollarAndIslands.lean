/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarWaveClosure
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.HorizonCollarConstruction
public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.LegacyTransport4

/-!
# Hawking Collar Synthesis, Ernst Twist Potential, Island-Freeness, and Ergosurface Convexity

Establishes the complete horizon-collar and ergosurface foundation for
`S : NontrappingFreeRotatingDegenerateVacuumExterior4` without assuming orthogonal non-trapping
(`NT`), `"no islands of ergoregion"`, or a pre-existing collar rotational Killing vector field:

1. **Spatial Topology & Asymptotic Ergosurface Compactness**: Deduces asymptotic timelikeness
   `g(T, T) < -1/2` outside a compact ball in `S.Q` from `O₂(r⁻¹)` asymptotic flatness, showing
   that `{q ∈ S.Q \ W | -δ₀ ≤ g(T, T)(0, q)}` is compact in `S.Q` for every open neighborhood
   `W` of `∂Q = S.horizonSection3` and every `δ₀ ≤ 1/4`.
2. **Global Ernst Twist Potential & Ernst Gradient Identities (Alexakis Lemmas 3.1–3.2)**:
   Constructs a global smooth `T`-invariant twist potential `Y` (`dY = ω^T`) on `ℝ × S.Ω₃`, proves
   `0 < |dX|_g² = |dY|_g²` and `⟨dX, dY⟩_g = 0` on `{X = 0} ∩ E` (`X = g(T, T)`) from Condition
   `(E)`, proves absence of local extrema of `Y` on `{X = 0} ∩ S.Q`, and establishes strict
   `T`-null convexity of `-X` and `±Y - M X` (`M > 0`) on a uniform band `{|X| ≤ δ₁} \ W_col'`.
3. **Hawking Collar Synthesis, Circularity, and Connected Island-Free Ergoregion**:
   Applies `RotatingDegenerateHawkingRigidity` (`#999`) to `S.horizon_data`, calibrates exterior
   Gaussian null orientation `r_ext > 0` on `E`, proves `Z_col = 0` and `X < 0` along both exterior
   rotation axes, derives Papapetrou–Carter circularity (`SatisfiesPapapetrouCircularity4`) on
   every connected open extension of the collar, proves `W[T, Z_col] > 0` off the rotation axes in
   the collar, proves connectedness of `S.openErgoregion` and `S.closedErgoregion`
   (`S.closedErgoregion ⊆ closure S.openErgoregion`), and proves `W[T, Z] = g(T, Z)² > 0` on
   `{X = 0} ∩ E`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Finset Matrix Metric Set
open scoped ContDiff Real Topology
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension

/-! ### 1. Spatial Topology and Asymptotic Ergosurface Compactness -/

lemma contDiff_spatialProj4_e4 : ContDiff ℝ (⊤ : ℕ∞) spatialProj4 := by
  have hfn : spatialProj4 = fun x : Vec4 =>
      toLeg3.symm (fun i : Fin 3 => (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ) x) := by
    funext x; rfl
  rw [hfn]
  exact toLeg3.symm.contDiff.comp
    (contDiff_pi.mpr fun i => (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff)

lemma continuous_spatialProj4_e4 : Continuous spatialProj4 :=
  contDiff_spatialProj4_e4.continuous

lemma contDiff_spacetimePoint4_e4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) := by
  have hfn : (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) =
      fun p : ℝ × Vec3 =>
        toLeg4.symm (Fin.cases p.1 fun i : Fin 3 => (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) p.2) := by
    funext p; rfl
  rw [hfn]
  refine toLeg4.symm.contDiff.comp (contDiff_pi.mpr fun μ => ?_)
  cases μ using Fin.cases with
  | zero => exact contDiff_fst
  | succ i => exact (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd

lemma continuous_spacetimePoint4_e4 :
    Continuous (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) :=
  contDiff_spacetimePoint4_e4.continuous

@[simp]
lemma spatialProj4_spacetimePoint4_e4 (t : ℝ) (q : Vec3) :
    spatialProj4 (spacetimePoint4 t q) = q := by
  ext i; simp [spatialProj4, spacetimePoint4]

@[simp]
lemma spacetimePoint4_zero_coord_e4 (t : ℝ) (q : Vec3) :
    spacetimePoint4 t q 0 = t := rfl

@[simp]
lemma spacetimePoint4_succ_coord_e4 (t : ℝ) (q : Vec3) (i : Fin 3) :
    spacetimePoint4 t q i.succ = q i := rfl

lemma spacetimePoint4_spatialProj4_e4 (x : Vec4) :
    spacetimePoint4 (x 0) (spatialProj4 x) = x := by
  ext μ; cases μ using Fin.cases <;> rfl

lemma stationaryFlow4_spacetimePoint4_e4 (s t : ℝ) (q : Vec3) :
    stationaryFlow4 s (spacetimePoint4 t q) = spacetimePoint4 (t + s) q := by
  ext μ
  cases μ using Fin.cases with
  | zero =>
    change t + s * (basisVec4 0) 0 = t + s
    have : (basisVec4 0 : Vec4) 0 = 1 := by
      change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 1; simp
    rw [this, mul_one]
  | succ i =>
    change q i + s * (basisVec4 0) i.succ = q i
    have : (basisVec4 0 : Vec4) i.succ = 0 := by
      change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) i.succ = 0; simp
    rw [this, mul_zero, add_zero]

@[simp]
lemma spatialProj4_stationaryFlow4_e4 (s : ℝ) (x : Vec4) :
    spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
  conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x, stationaryFlow4_spacetimePoint4_e4,
    spatialProj4_spacetimePoint4_e4]

lemma isOpen_stationaryCylinder4_e4 {W : Set Vec3} (hW : IsOpen W) :
    IsOpen (stationaryCylinder4 W) :=
  hW.preimage continuous_spatialProj4_e4

lemma isOpen_of_isOpen_stationaryCylinder4_e4 {W : Set Vec3}
    (h : IsOpen (stationaryCylinder4 W)) : IsOpen W := by
  have hpre : W = (fun q : Vec3 => spacetimePoint4 0 q) ⁻¹' stationaryCylinder4 W := by
    ext q; simp [stationaryCylinder4]
  rw [hpre]
  exact h.preimage (continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id))

lemma isConnected_stationaryCylinder4_e4 {W : Set Vec3} (hW : IsConnected W) :
    IsConnected (stationaryCylinder4 W) := by
  have himg : stationaryCylinder4 W =
      (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) '' (Set.univ ×ˢ W) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x 0, spatialProj4 x), ⟨trivial, hx⟩, spacetimePoint4_spatialProj4_e4 x⟩
    · rintro ⟨⟨t, q⟩, ⟨_, hq⟩, rfl⟩
      simpa [stationaryCylinder4] using hq
  rw [himg]
  exact (isConnected_univ.prod hW).image _ continuous_spacetimePoint4_e4.continuousOn

lemma isOpen_exteriorBall3_e3 (R : ℝ) : IsOpen (exteriorBall3 R) :=
  isOpen_lt continuous_const continuous_norm

lemma isCompact_closedShell3_e3 (r₁ r₂ : ℝ) :
    IsCompact {u : Vec3 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ r₂} := by
  have hsub : {u : Vec3 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ r₂} =
      Metric.closedBall (0 : Vec3) r₂ ∩ {u : Vec3 | r₁ ≤ ‖u‖} := by
    ext u
    simp [Metric.mem_closedBall, dist_zero_right, and_comm]
  rw [hsub]
  exact (isCompact_closedBall (0 : Vec3) r₂).inter_right (isClosed_le continuous_const continuous_norm)

namespace NontrappingFreeRotatingDegenerateVacuumExterior4

variable (S : NontrappingFreeRotatingDegenerateVacuumExterior4)

lemma isOpen_Ω₃ : IsOpen S.Ω₃ :=
  isOpen_of_isOpen_stationaryCylinder4_e4 S.horizon_data.vacuum.isOpen_domain

lemma exteriorBall3_one_sub_r_in : exteriorBall3 1 ⊆ exteriorBall3 S.r_in :=
  fun _ hu => lt_trans S.r_in_lt_one hu

lemma unitSphere2_sub_exteriorBall3_r_in : unitSphere2 ⊆ exteriorBall3 S.r_in := by
  intro u hu
  change S.r_in < ‖u‖
  have hu1 : ‖u‖ = 1 := hu
  rw [hu1]
  exact S.r_in_lt_one

lemma Q_sub_Ω₃ : S.Q ⊆ S.Ω₃ := by
  rw [S.Q_eq_image]
  rintro _ ⟨u, hu, rfl⟩
  exact S.Ψ₃_maps_ambient (S.exteriorBall3_one_sub_r_in hu)

lemma horizonSection3_sub_Ω₃ : S.horizonSection3 ⊆ S.Ω₃ := by
  rintro _ ⟨u, hu, rfl⟩
  exact S.Ψ₃_maps_ambient (S.unitSphere2_sub_exteriorBall3_r_in hu)

lemma mem_Q_iff (q : Vec3) :
    q ∈ S.Q ↔ q ∈ S.Ω₃ ∧ (1 : ℝ) < ‖S.Ψ₃_inv q‖ := by
  constructor
  · intro hq
    have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq
    rw [S.Q_eq_image] at hq
    rcases hq with ⟨u, hu, rfl⟩
    rw [S.Ψ₃_left_inv u (S.exteriorBall3_one_sub_r_in hu)]
    exact ⟨hqΩ, hu⟩
  · rintro ⟨hqΩ, hnorm⟩
    rw [S.Q_eq_image]
    exact ⟨S.Ψ₃_inv q, hnorm, S.Ψ₃_right_inv q hqΩ⟩

lemma mem_horizonSection3_iff (q : Vec3) :
    q ∈ S.horizonSection3 ↔ q ∈ S.Ω₃ ∧ ‖S.Ψ₃_inv q‖ = 1 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu_in : u ∈ exteriorBall3 S.r_in := S.unitSphere2_sub_exteriorBall3_r_in hu
    exact ⟨S.Ψ₃_maps_ambient hu_in, by rw [S.Ψ₃_left_inv u hu_in]; exact hu⟩
  · rintro ⟨hqΩ, hnorm⟩
    exact ⟨S.Ψ₃_inv q, hnorm, S.Ψ₃_right_inv q hqΩ⟩

lemma isOpen_Q : IsOpen S.Q := by
  have heq : S.Q = {q ∈ S.Ω₃ | (1 : ℝ) < ‖S.Ψ₃_inv q‖} := by
    ext q; exact S.mem_Q_iff q
  rw [heq]
  exact S.Ψ₃_inv_smooth.continuousOn.isOpen_inter_preimage S.isOpen_Ω₃ (isOpen_exteriorBall3_e3 1)

lemma isOpen_exteriorDomain : IsOpen S.exteriorDomain :=
  isOpen_stationaryCylinder4_e4 S.isOpen_Q

lemma exteriorDomain_sub_ambient : S.exteriorDomain ⊆ stationaryCylinder4 S.Ω₃ :=
  fun _ hx => S.Q_sub_Ω₃ hx

/-- Outside a sufficiently large radius `R_ergo > 1` in `Ψ₃_inv`, `T = ∂₀` is uniformly strictly
timelike (`g(T, T) < -1/2 < 0`). -/
lemma asymptotically_timelike_killing :
    ∃ R_ergo > (1 : ℝ), ∀ x ∈ S.exteriorDomain,
      R_ergo < ‖S.Ψ₃_inv (spatialProj4 x)‖ →
      killingNorm4 stationaryVec4 S.g x < -(1 / 2 : ℝ) := by
  obtain ⟨R_cov, hR_cov_gt, hcov⟩ := S.end_covers_outer
  let B : ℝ := max S.R_end (3 * S.C_af + 1) + 1
  have hB_gt_Rend : S.R_end < B := by
    dsimp [B]; exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  obtain ⟨R_B, hR_B_gt, hprop⟩ := S.end_proper_at_infinity B hB_gt_Rend
  refine ⟨max R_cov R_B, lt_of_lt_of_le hR_cov_gt (le_max_left _ _), ?_⟩
  intro x hx hR
  let q : Vec3 := spatialProj4 x
  have hq_Q : q ∈ S.Q := hx
  have hq_end : q ∈ S.Q_end := hcov q hq_Q (lt_of_le_of_lt (le_max_left _ _) hR)
  have hy_gt_B : B < ‖S.Φ_end_inv q‖ := by
    by_contra hle
    push Not at hle
    have := hprop q hq_end hle
    linarith [le_max_right R_cov R_B]
  let y : Vec3 := S.Φ_end_inv q
  have hy_ball : y ∈ exteriorBall3 S.R_end := lt_trans hB_gt_Rend hy_gt_B
  let z : Vec4 := spacetimePoint4 (x 0 - S.τ_end y) y
  have hz_cyl : z ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    simpa [z, stationaryCylinder4] using hy_ball
  have hmap_z : stationaryEndMap4 S.τ_end S.Φ_end z = x := by
    unfold stationaryEndMap4
    simp only [z, spacetimePoint4_zero_coord_e4, spatialProj4_spacetimePoint4_e4,
      sub_add_cancel, y, S.Φ_end_right_inv q hq_end]
    exact spacetimePoint4_spatialProj4_e4 x
  -- Since `t ↦ stationaryEndMap4 τ_end Φ_end (z + t • e₀) = stationaryEndMap4 ... z + t • e₀`,
  -- column `0` of `jacobianMat4 (stationaryEndMap4 τ_end Φ_end) z` is `(1, 0, 0, 0)`.
  have hjac0 : ∀ m : Fin 4,
      jacobianMat4 (stationaryEndMap4 S.τ_end S.Φ_end) z m 0 = if m = 0 then 1 else 0 := by
    intro m
    unfold jacobianMat4 pderiv4
    have hline : HasDerivAt
        (fun s : ℝ => stationaryEndMap4 S.τ_end S.Φ_end (z + s • basisVec4 0) m)
        (if m = 0 then (1 : ℝ) else 0) 0 := by
      have hfn : (fun s : ℝ => stationaryEndMap4 S.τ_end S.Φ_end (z + s • basisVec4 0) m) =
          fun s : ℝ => x m + s * (if m = 0 then (1 : ℝ) else 0) := by
        funext s
        have hsp : spatialProj4 (z + s • basisVec4 0) = y := by
          ext i
          change z i.succ + s * (basisVec4 0) i.succ = y i
          have hb : (basisVec4 0 : Vec4) i.succ = 0 := by
            change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) i.succ = 0; simp
          simp [z, hb]
        have hz0 : (z + s • basisVec4 0) 0 = z 0 + s := by
          change z 0 + s * (basisVec4 0) 0 = z 0 + s
          have hb : (basisVec4 0 : Vec4) 0 = 1 := by
            change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 1; simp
          rw [hb, mul_one]
        rw [← hmap_z]
        unfold stationaryEndMap4
        rw [hsp, hz0, show spatialProj4 z = y from spatialProj4_spacetimePoint4_e4 _ _]
        cases m using Fin.cases with
        | zero => simp; ring
        | succ i => simp
      rw [hfn]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if m = 0 then (1 : ℝ) else 0)).const_add (x m)
    have hdiff_line : DifferentiableAt ℝ (fun u : Vec4 => u m)
        (stationaryEndMap4 S.τ_end S.Φ_end z) :=
      (EuclideanSpace.proj m : Vec4 →L[ℝ] ℝ).differentiableAt
    -- Directly evaluate `fderiv` along `basisVec4 0` via `lineDeriv` / `HasFDerivAt`
    have hOpen_end : IsOpen (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
      isOpen_stationaryCylinder4_e4 (isOpen_exteriorBall3_e3 S.R_end)
    have hmap_cd : ContDiffOn ℝ (⊤ : ℕ∞) (stationaryEndMap4 S.τ_end S.Φ_end)
        (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
      have ht_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w : Vec4 => w 0 + S.τ_end (spatialProj4 w))
          (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
        ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contDiffOn).add
          (S.τ_end_smooth.comp contDiff_spatialProj4_e4.contDiffOn fun _ hw => hw)
      have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w : Vec4 => S.Φ_end (spatialProj4 w))
          (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
        S.Φ_end_smooth.comp contDiff_spatialProj4_e4.contDiffOn fun _ hw => hw
      exact contDiff_spacetimePoint4_e4.comp_contDiffOn (ht_cd.prodMk hq_cd)
    have hdiff_z : DifferentiableAt ℝ
        (fun w : Vec4 => stationaryEndMap4 S.τ_end S.Φ_end w m) z :=
      (((EuclideanSpace.proj m : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hmap_cd).contDiffAt
        (hOpen_end.mem_nhds hz_cyl) |>.of_le (by simp)).differentiableAt one_ne_zero
    have hcurve0 : HasDerivAt (fun s : ℝ => z + s • basisVec4 0) (basisVec4 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add z
    have hdiff_z0 : HasFDerivAt (fun w : Vec4 => stationaryEndMap4 S.τ_end S.Φ_end w m)
        (fderiv ℝ (fun w : Vec4 => stationaryEndMap4 S.τ_end S.Φ_end w m) z)
        (z + (0 : ℝ) • basisVec4 0) := by
      simpa using hdiff_z.hasFDerivAt
    have hcomp := hdiff_z0.comp_hasDerivAt (0 : ℝ) hcurve0
    exact hcomp.unique hline
  have hpb00 : pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S.g z 0 0 = S.g x 0 0 := by
    unfold pullbackSym2_4
    rw [hmap_z]
    simp [Matrix.mul_apply, Matrix.transpose_apply, hjac0]
  have hnorm_g00 : killingNorm4 stationaryVec4 S.g x = S.g x 0 0 := by
    unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4
    have hb0 : ∀ μ : Fin 4, (basisVec4 0 : Vec4) μ = if μ = 0 then 1 else 0 := by
      intro μ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply]
    simp [hb0]
  have haf := (S.asymptotic_flatness_decay z hz_cyl).1 0 0
  have hsp_z : spatialProj4 z = y := spatialProj4_spacetimePoint4_e4 _ _
  have hmink00 : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
  rw [hpb00, hmink00, hsp_z] at haf
  have hy_gt : 3 * S.C_af + 1 < ‖y‖ :=
    lt_trans (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)) hy_gt_B
  have hy_pos : 0 < ‖y‖ := lt_trans (by linarith [S.C_af_pos]) hy_gt
  have hdiv : S.C_af / ‖y‖ < 1 / 2 := by
    rw [div_lt_iff₀ hy_pos]
    linarith [S.C_af_pos]
  rw [hnorm_g00]
  linarith [(abs_le.mp haf).2]

/-- For every open neighborhood `W` of `S.horizonSection3 = ∂Q` and every threshold `δ₀ ≤ 1/4`,
the superlevel slice `{q ∈ S.Q \ W | -δ₀ ≤ g(T, T)(0, q)}` is compact in `S.Q`. -/
lemma isCompact_ergoregionBand3_diff_open
    {W : Set Vec3} (hW_open : IsOpen W) (hH_sub : S.horizonSection3 ⊆ W)
    {δ₀ : ℝ} (_hδ₀ : δ₀ ≤ 1 / 4) :
    IsCompact {q ∈ S.Q \ W | -δ₀ ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} := by
  obtain ⟨R_ergo, _hR_gt, htime⟩ := S.asymptotically_timelike_killing
  let K_u : Set Vec3 := {u : Vec3 | (1 : ℝ) ≤ ‖u‖ ∧ ‖u‖ ≤ R_ergo}
  have hKu_cpt : IsCompact K_u := isCompact_closedShell3_e3 1 R_ergo
  have hKu_sub : K_u ⊆ exteriorBall3 S.r_in := fun u hu => lt_of_lt_of_le S.r_in_lt_one hu.1
  let K_img : Set Vec3 := S.Ψ₃ '' K_u
  have hKimg_cpt : IsCompact K_img := hKu_cpt.image_of_continuousOn (S.Ψ₃_smooth.continuousOn.mono hKu_sub)
  let B_set : Set Vec3 :=
    {q ∈ S.Q \ W | -δ₀ ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}
  have hB_eq : B_set =
      K_img ∩ (Wᶜ ∩ {q ∈ S.Ω₃ | -δ₀ ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}) := by
    ext q
    constructor
    · rintro ⟨⟨hqQ, hqW⟩, hge⟩
      have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hqQ
      have hgt1 : (1 : ℝ) < ‖S.Ψ₃_inv q‖ := (S.mem_Q_iff q).mp hqQ |>.2
      have hleR : ‖S.Ψ₃_inv q‖ ≤ R_ergo := by
        by_contra hgtR
        push Not at hgtR
        have hxE : spacetimePoint4 0 q ∈ S.exteriorDomain := by
          simpa [NontrappingFreeRotatingDegenerateVacuumExterior4.exteriorDomain,
            stationaryCylinder4] using hqQ
        have hlt := htime (spacetimePoint4 0 q) hxE (by simpa using hgtR)
        linarith
      refine ⟨⟨S.Ψ₃_inv q, ⟨le_of_lt hgt1, hleR⟩, S.Ψ₃_right_inv q hqΩ⟩, hqW, hqΩ, hge⟩
    · rintro ⟨⟨u, ⟨hu1, _⟩, rfl⟩, hqW, _hqΩ, hge⟩
      have hne1 : ‖u‖ ≠ 1 := by
        intro heq1
        exact hqW (hH_sub ⟨u, heq1, rfl⟩)
      have hgt1 : (1 : ℝ) < ‖u‖ := lt_of_le_of_ne hu1 hne1.symm
      refine ⟨⟨?_, hqW⟩, hge⟩
      rw [S.Q_eq_image]
      exact ⟨u, hgt1, rfl⟩
  change IsCompact B_set
  rw [hB_eq]
  have hf_cont : ContinuousOn
      (fun q : Vec3 => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) S.Ω₃ := by
    have hfn : (fun q : Vec3 => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) =
        fun q : Vec3 => S.g (spacetimePoint4 0 q) 0 0 := by
      funext q
      unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4
      have hb0 : ∀ μ : Fin 4, (basisVec4 0 : Vec4) μ = if μ = 0 then 1 else 0 := by
        intro μ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply]
      simp [hb0]
    rw [hfn]
    exact (S.horizon_data.vacuum.smooth 0 0).continuousOn.comp
      (continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun q hq => by simpa [stationaryCylinder4] using hq
  refine (hKimg_cpt.inter_right hW_open.isClosed_compl).of_isClosed_subset ?_
    (fun _ hq => ⟨hq.1, hq.2.1⟩)
  -- Show `K_img ∩ Wᶜ ∩ {q ∈ Ω₃ | -δ₀ ≤ f(q)}` is closed
  have hKimg_sub_Ω : K_img ⊆ S.Ω₃ := by
    rintro _ ⟨u, hu, rfl⟩
    exact S.Ψ₃_maps_ambient (hKu_sub hu)
  have hcont_K : ContinuousOn
      (fun q : Vec3 => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) (K_img ∩ Wᶜ) :=
    hf_cont.mono fun q hq => hKimg_sub_Ω hq.1
  obtain ⟨F_cl, hF_cl, hF_eq⟩ := continuousOn_iff_isClosed.mp hcont_K (Ici (-δ₀)) isClosed_Ici
  have hset_eq :
      (K_img ∩ Wᶜ) ∩ {q ∈ S.Ω₃ | -δ₀ ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} =
      F_cl ∩ (K_img ∩ Wᶜ) := by
    ext q
    constructor
    · rintro ⟨hqKW, _, hge⟩
      have hmem : q ∈ (fun z => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 z)) ⁻¹' Ici (-δ₀) ∩
          (K_img ∩ Wᶜ) := ⟨hge, hqKW⟩
      rwa [hF_eq] at hmem
    · intro hq
      have hmem := hq
      rw [← hF_eq] at hmem
      exact ⟨hmem.2, hKimg_sub_Ω hmem.2.1, hmem.1⟩
  rw [← Set.inter_assoc, hset_eq]
  exact hF_cl.inter ((hKimg_cpt.isClosed).inter hW_open.isClosed_compl)

end NontrappingFreeRotatingDegenerateVacuumExterior4

/-! ### 2. Global Ernst Twist Potential, Lemma 3.1–3.2 Identities, and Ergosurface Convexity -/

lemma forall_fin4_ci {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro i; fin_cases i <;> assumption

lemma skew_mul_skewDual4_ci {K : Matrix (Fin 4) (Fin 4) ℝ}
    (hKs : ∀ i j : Fin 4, K j i = -K i j) :
    K * skewDual4 K = (-pfaffian4 K) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hk0 : ∀ i : Fin 4, K i i = 0 := fun i => by linarith [hKs i i]
  ext i j
  revert i j
  refine forall_fin4_ci (forall_fin4_ci ?_ ?_ ?_ ?_) (forall_fin4_ci ?_ ?_ ?_ ?_)
    (forall_fin4_ci ?_ ?_ ?_ ?_) (forall_fin4_ci ?_ ?_ ?_ ?_) <;>
    (simp only [skewDual4, pfaffian4, Matrix.mul_apply, Fin.sum_univ_four,
       Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
       Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Matrix.empty_val',
       hk0, hKs 0 1, hKs 0 2, hKs 0 3, hKs 1 2, hKs 1 3, hKs 2 3]
     norm_num
     ring)

lemma skewDual4_conj_symm_ci
    {G W : Matrix (Fin 4) (Fin 4) ℝ}
    (hGs : ∀ i j : Fin 4, G j i = G i j)
    (hWs : ∀ i j : Fin 4, W j i = -W i j) :
    G * skewDual4 (G * W * G) * G = G.det • skewDual4 W := by
  have hw0 : ∀ i : Fin 4, W i i = 0 := fun i => by linarith [hWs i i]
  have hdet : G.det =
      G 0 0 * (G 1 1 * G 2 2 * G 3 3 + G 1 2 * G 2 3 * G 1 3 * 2 -
        G 1 1 * G 2 3 ^ 2 - G 2 2 * G 1 3 ^ 2 - G 3 3 * G 1 2 ^ 2) -
      G 0 1 ^ 2 * (G 2 2 * G 3 3 - G 2 3 ^ 2) -
      G 0 2 ^ 2 * (G 1 1 * G 3 3 - G 1 3 ^ 2) -
      G 0 3 ^ 2 * (G 1 1 * G 2 2 - G 1 2 ^ 2) +
      2 * G 0 1 * G 0 2 * (G 1 2 * G 3 3 - G 1 3 * G 2 3) +
      2 * G 0 1 * G 0 3 * (G 1 3 * G 2 2 - G 1 2 * G 2 3) +
      2 * G 0 2 * G 0 3 * (G 1 1 * G 2 3 - G 1 2 * G 1 3) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
      Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    norm_num
    simp_rw [hGs 0 1, hGs 0 2, hGs 0 3, hGs 1 2, hGs 1 3, hGs 2 3]
    ring
  ext i j
  revert i j
  refine forall_fin4_ci (forall_fin4_ci ?_ ?_ ?_ ?_) (forall_fin4_ci ?_ ?_ ?_ ?_)
    (forall_fin4_ci ?_ ?_ ?_ ?_) (forall_fin4_ci ?_ ?_ ?_ ?_) <;>
    (simp only [skewDual4, hdet, Matrix.mul_apply, Fin.sum_univ_four,
       Matrix.smul_apply, smul_eq_mul,
       Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Matrix.empty_val',
       hw0, hWs 0 1, hWs 0 2, hWs 0 3, hWs 1 2, hWs 1 3, hWs 2 3,
       hGs 0 1, hGs 0 2, hGs 0 3, hGs 1 2, hGs 1 3, hGs 2 3]
     norm_num
     ring)

lemma skewDual4_mul_skewDual4_add_sq_ci
    {Ginv F : Matrix (Fin 4) (Fin 4) ℝ}
    (hGs : ∀ i j : Fin 4, Ginv j i = Ginv i j)
    (hFs : ∀ i j : Fin 4, F j i = -F i j) :
    skewDual4 F * skewDual4 (Ginv * F * Ginv) + (Ginv * F) * (Ginv * F) =
      ((1 / 2 : ℝ) * Matrix.trace ((Ginv * F) * (Ginv * F))) •
        (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hf0 : ∀ i : Fin 4, F i i = 0 := fun i => by linarith [hFs i i]
  ext i j
  revert i j
  refine forall_fin4_ci (forall_fin4_ci ?_ ?_ ?_ ?_) (forall_fin4_ci ?_ ?_ ?_ ?_)
    (forall_fin4_ci ?_ ?_ ?_ ?_) (forall_fin4_ci ?_ ?_ ?_ ?_) <;>
    (simp only [skewDual4, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four,
       Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
       Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Matrix.empty_val',
       hf0, hFs 0 1, hFs 0 2, hFs 0 3, hFs 1 2, hFs 1 3, hFs 2 3,
       hGs 0 1, hGs 0 2, hGs 0 3, hGs 1 2, hGs 1 3, hGs 2 3]
     norm_num
     ring)

lemma twistDualVec4_eq_two_skewDual4_mul
    {g : Sym2Field4} {x : Vec4}
    (hFs : ∀ c d : Fin 4,
      covDerivCovec4 g stationaryVec4 x d c = -covDerivCovec4 g stationaryVec4 x c d) :
    ∀ α : Fin 4,
      twistDualVec4 g stationaryVec4 x α =
        2 * ∑ μ : Fin 4,
          skewDual4 (fun c d => covDerivCovec4 g stationaryVec4 x c d) α μ * g x μ 0 := by
  intro α
  unfold twistDualVec4
  unfold TruthMines.DegenerateErgoregionKillingExtension.twistDualVec4
  have hlow : ∀ μ : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.covectorLower4
        (toLegMetric4 g) (toLegVecField4 stationaryVec4) (toLeg4 x) μ = g x μ 0 := by
    intro μ
    rw [leg_covectorLower4_eq]
    unfold covectorLower4 stationaryVec4
    have hb0 : ∀ ν : Fin 4, (basisVec4 0 : Vec4) ν = if ν = 0 then 1 else 0 := by
      intro ν; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply]
    simp [hb0]
  simp_rw [hlow, leg_covDerivCovec4_eq]
  let F : Fin 4 → Fin 4 → ℝ := fun c d => covDerivCovec4 g stationaryVec4 x c d
  change (∑ μ : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.leviCivita4 α μ c d * g x μ 0 * F c d) =
    2 * ∑ μ : Fin 4, skewDual4 F α μ * g x μ 0
  fin_cases α <;>
    (simp only [skewDual4, TruthMines.DegenerateErgoregionKillingExtension.leviCivita4,
       Fin.sum_univ_four, Fin.isValue,
       Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one, Matrix.empty_val']
     norm_num
     dsimp only [F]
     try simp_rw [hFs 0 1]
     try simp_rw [hFs 0 2]
     try simp_rw [hFs 0 3]
     try simp_rw [hFs 1 2]
     try simp_rw [hFs 1 3]
     try simp_rw [hFs 2 3]
     ring)

/-- Inverse metric bilinear form `∑_{μ,ν} M⁻¹_{μν} u_μ v_ν` on `Vec4`. -/
def invBilinForm4 (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, M⁻¹ μ ν * u μ * v ν

lemma invBilinForm4_self_grad_eq (g : Sym2Field4) (f : Vec4 → ℝ) (x : Vec4) :
    invBilinForm4 (g x) (toLeg4.symm fun μ => pderiv4 μ f x)
      (toLeg4.symm fun ν => pderiv4 ν f x) = gradNormSq4 g f x := rfl

lemma invBilinForm4_symm {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) (u v : Vec4) :
    invBilinForm4 M v u = invBilinForm4 M u v := by
  have hinv : M⁻¹.IsSymm := by
    change M⁻¹ᵀ = M⁻¹
    rw [Matrix.transpose_nonsing_inv, hM]
  unfold invBilinForm4
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  have h1 : M⁻¹ ν μ = M⁻¹ μ ν := by
    have := congr_fun (congr_fun hinv μ) ν
    simpa [Matrix.transpose_apply] using this
  rw [h1]
  ring

namespace NontrappingFreeRotatingDegenerateVacuumExterior4

variable (S : NontrappingFreeRotatingDegenerateVacuumExterior4)

lemma pderiv4_zero_metric {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) (μ ν : Fin 4) :
    pderiv4 0 (fun z => S.g z μ ν) x = 0 := by
  have hk := S.horizon_data.killing_T x hx μ ν
  unfold lieDerivMetric4 at hk
  have hp : ∀ α σ : Fin 4, pderiv4 α (fun z : Vec4 => stationaryVec4 z σ) x = 0 :=
    fun _ _ => by unfold pderiv4 stationaryVec4; simp
  have hb0 : ∀ σ : Fin 4, stationaryVec4 x σ = if σ = 0 then 1 else 0 := by
    intro σ
    change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) σ = _
    simp [Pi.single_apply]
  simp only [hp, mul_zero, add_zero, hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, one_mul, zero_mul] at hk
  linarith

lemma g_spacetimePoint4_eq {q : Vec3} (hq : q ∈ S.Ω₃) (t : ℝ) :
    S.g (spacetimePoint4 t q) = S.g (spacetimePoint4 0 q) := by
  ext μ ν
  let φ : ℝ → ℝ := fun s => S.g (spacetimePoint4 s q) μ ν
  have hderiv : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    have hxs : spacetimePoint4 s q ∈ stationaryCylinder4 S.Ω₃ := by
      simpa [stationaryCylinder4] using hq
    have hg_diff : DifferentiableAt ℝ (fun z => S.g z μ ν) (spacetimePoint4 s q) :=
      (((S.horizon_data.vacuum.smooth μ ν).contDiffAt
        (S.horizon_data.vacuum.isOpen_domain.mem_nhds hxs)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hline : HasDerivAt (fun u : ℝ => spacetimePoint4 u q) (basisVec4 0) s := by
      have hfn : (fun u : ℝ => spacetimePoint4 u q) =
          fun u : ℝ => spacetimePoint4 0 q + u • basisVec4 0 := by
        funext u
        rw [← stationaryFlow4, stationaryFlow4_spacetimePoint4_e4, zero_add]
      rw [hfn]
      simpa using ((hasDerivAt_id s).smul_const (basisVec4 0)).const_add (spacetimePoint4 0 q)
    have hcomp := hg_diff.hasFDerivAt.comp_hasDerivAt s hline
    change HasDerivAt φ (pderiv4 0 (fun z => S.g z μ ν) (spacetimePoint4 s q)) s at hcomp
    rwa [S.pderiv4_zero_metric hxs μ ν] at hcomp
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0

lemma killingNorm_stationary_eq_g00 (x : Vec4) :
    killingNorm4 stationaryVec4 S.g x = S.g x 0 0 := by
  unfold killingNorm4 quadForm4 bilinForm4
  have hb0 : ∀ μ : Fin 4, stationaryVec4 x μ = if μ = 0 then 1 else 0 := by
    intro μ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply]
  simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

lemma killingNorm_stationary_spacetimePoint4_eq {q : Vec3} (hq : q ∈ S.Ω₃) (t : ℝ) :
    killingNorm4 stationaryVec4 S.g (spacetimePoint4 t q) =
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) := by
  rw [S.killingNorm_stationary_eq_g00, S.killingNorm_stationary_eq_g00,
      S.g_spacetimePoint4_eq hq t]

lemma pderiv4_zero_killingNorm_stationary {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) :
    pderiv4 0 (killingNorm4 stationaryVec4 S.g) x = 0 := by
  have hfn : killingNorm4 stationaryVec4 S.g = fun z => S.g z 0 0 :=
    funext S.killingNorm_stationary_eq_g00
  rw [hfn]
  exact S.pderiv4_zero_metric hx 0 0

lemma christoffel4_zero_zero {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) (σ : Fin 4) :
    christoffel4 S.g x σ 0 0 =
      -(1 / 2 : ℝ) * ∑ ρ : Fin 4, (S.g x)⁻¹ σ ρ *
        pderiv4 ρ (killingNorm4 stationaryVec4 S.g) x := by
  have hfn : killingNorm4 stationaryVec4 S.g = fun z => S.g z 0 0 :=
    funext S.killingNorm_stationary_eq_g00
  rw [hfn]
  unfold christoffel4
  simp_rw [S.pderiv4_zero_metric hx 0 _]
  simp only [Fin.sum_univ_four]
  ring

lemma covDerivCovec4_stationary_eq_half_curl
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) (c d : Fin 4) :
    covDerivCovec4 S.g stationaryVec4 x c d =
      (1 / 2 : ℝ) * (pderiv4 c (fun z => S.g z d 0) x - pderiv4 d (fun z => S.g z c 0) x) := by
  have hlor := S.horizon_data.vacuum.lorentzian x hx
  have hu : IsUnit (S.g x).det := isUnit_iff_ne_zero.mpr hlor.det_neg.ne
  have hmul : S.g x * (S.g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (S.g x) hu
  have hsymm : ∀ a b : Fin 4, S.g x b a = S.g x a b := fun a b => by
    have := congr_fun (congr_fun hlor.isSymm a) b
    simpa [Matrix.transpose_apply] using this
  have hlow_pt : ∀ (y : Vec4) (δ : Fin 4), covectorLower4 S.g stationaryVec4 y δ = S.g y δ 0 := by
    intro y δ
    unfold covectorLower4
    have hb0 : ∀ μ : Fin 4, stationaryVec4 y μ = if μ = 0 then 1 else 0 := by
      intro μ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply]
    simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  unfold covDerivCovec4
  rw [show (fun y => covectorLower4 S.g stationaryVec4 y d) = fun y => S.g y d 0 from
    funext fun y => hlow_pt y d]
  have hchr_rew :
      (∑ σ : Fin 4, christoffel4 S.g x σ c d * covectorLower4 S.g stationaryVec4 x σ) =
      (∑ σ : Fin 4, christoffel4 S.g x σ c d * S.g x σ 0) :=
    Finset.sum_congr rfl fun σ _ => by rw [hlow_pt x σ]
  rw [hchr_rew]
  have hchr :
      (∑ σ : Fin 4, christoffel4 S.g x σ c d * S.g x σ 0) =
        (1 / 2 : ℝ) * (pderiv4 c (fun z => S.g z d 0) x + pderiv4 d (fun z => S.g z c 0) x) := by
    unfold christoffel4
    have hsum_inv : ∀ ρ : Fin 4,
        (∑ σ : Fin 4, S.g x 0 σ * (S.g x)⁻¹ σ ρ) = if ρ = 0 then 1 else 0 := by
      intro ρ
      have := congr_fun (congr_fun hmul 0) ρ
      simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using this
    calc
      (∑ σ : Fin 4,
          ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (S.g x)⁻¹ σ ρ *
            (pderiv4 c (fun z => S.g z d ρ) x +
             pderiv4 d (fun z => S.g z c ρ) x -
             pderiv4 ρ (fun z => S.g z c d) x)) * S.g x σ 0)
        = (1 / 2 : ℝ) * ∑ ρ : Fin 4,
            (∑ σ : Fin 4, S.g x 0 σ * (S.g x)⁻¹ σ ρ) *
              (pderiv4 c (fun z => S.g z d ρ) x +
               pderiv4 d (fun z => S.g z c ρ) x -
               pderiv4 ρ (fun z => S.g z c d) x) := by
            simp_rw [hsymm 0]
            simp only [Fin.sum_univ_four]
            ring
      _ = (1 / 2 : ℝ) * (pderiv4 c (fun z => S.g z d 0) x + pderiv4 d (fun z => S.g z c 0) x) := by
            simp_rw [hsum_inv]
            simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
              S.pderiv4_zero_metric hx c d]
            ring
  rw [hchr]
  ring

lemma covDerivCovec4_stationary_skew
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) (c d : Fin 4) :
    covDerivCovec4 S.g stationaryVec4 x d c = -covDerivCovec4 S.g stationaryVec4 x c d := by
  rw [S.covDerivCovec4_stationary_eq_half_curl hx d c,
      S.covDerivCovec4_stationary_eq_half_curl hx c d]
  ring

lemma pderiv4_killingNorm_eq_two_covDeriv0
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) (c : Fin 4) :
    pderiv4 c (killingNorm4 stationaryVec4 S.g) x =
      2 * covDerivCovec4 S.g stationaryVec4 x c 0 := by
  rw [S.covDerivCovec4_stationary_eq_half_curl hx c 0, S.pderiv4_zero_metric hx c 0]
  have hfn : killingNorm4 stationaryVec4 S.g = fun z => S.g z 0 0 :=
    funext S.killingNorm_stationary_eq_g00
  rw [hfn]
  ring

/-- Pointwise Condition `(E)` combined with Lorentzian null-orthogonal Cauchy–Schwarz implies strict
spacelike positivity `0 < |dX|_g²` on the exterior ergosurface `{x ∈ E | X(x) = 0}`. -/
theorem ergosurface_gradNormSq_pos
    {x : Vec4} (hx : x ∈ S.exteriorDomain)
    (h0 : killingNorm4 stationaryVec4 S.g x = 0) :
    0 < gradNormSq4 S.g (killingNorm4 stationaryVec4 S.g) x := by
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hx
  have hlor := S.horizon_data.vacuum.lorentzian x hxΩ
  have hu : IsUnit (S.g x).det := isUnit_iff_ne_zero.mpr hlor.det_neg.ne
  have hmul : S.g x * (S.g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (S.g x) hu
  let X := killingNorm4 stationaryVec4 S.g
  let G_vec : Vec4 := lorentzGrad4 S.g X x
  have hmul_entry : ∀ a b : Fin 4,
      (∑ μ : Fin 4, S.g x a μ * (S.g x)⁻¹ μ b) = if a = b then 1 else 0 := by
    intro a b
    have := congr_fun (congr_fun hmul a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hG_apply : ∀ α : Fin 4, G_vec α = ∑ ρ : Fin 4, (S.g x)⁻¹ α ρ * pderiv4 ρ X x :=
    fun _ => rfl
  have hTG : bilinForm4 (S.g x) (stationaryVec4 x) G_vec = 0 := by
    unfold bilinForm4
    have hb0 : ∀ μ : Fin 4, stationaryVec4 x μ = if μ = 0 then 1 else 0 := by
      intro μ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply]
    simp_rw [hb0, hG_apply]
    have h1 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          S.g x μ ν * (if μ = 0 then (1 : ℝ) else 0) *
            (∑ ρ : Fin 4, (S.g x)⁻¹ ν ρ * pderiv4 ρ X x)) =
        ∑ ρ : Fin 4, (∑ ν : Fin 4, S.g x 0 ν * (S.g x)⁻¹ ν ρ) * pderiv4 ρ X x := by
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [h1]
    simp_rw [hmul_entry 0]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      one_mul, zero_mul, add_zero]
    exact S.pderiv4_zero_killingNorm_stationary hxΩ
  have hGG : quadForm4 (S.g x) G_vec = gradNormSq4 S.g X x := by
    unfold quadForm4 bilinForm4 gradNormSq4
    have hinv_symm : ∀ a b : Fin 4, (S.g x)⁻¹ b a = (S.g x)⁻¹ a b := fun a b => by
      have hIs : (S.g x)⁻¹.IsSymm := by
        change (S.g x)⁻¹ᵀ = (S.g x)⁻¹
        rw [Matrix.transpose_nonsing_inv, hlor.isSymm]
      have := congr_fun (congr_fun hIs a) b
      simpa [Matrix.transpose_apply] using this
    simp_rw [hG_apply]
    have h2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          S.g x μ ν *
            (∑ ρ : Fin 4, (S.g x)⁻¹ μ ρ * pderiv4 ρ X x) *
            (∑ τ : Fin 4, (S.g x)⁻¹ ν τ * pderiv4 τ X x)) =
        ∑ ρ : Fin 4, ∑ τ : Fin 4,
          (∑ μ : Fin 4, (S.g x)⁻¹ ρ μ * (∑ ν : Fin 4, S.g x μ ν * (S.g x)⁻¹ ν τ)) *
            pderiv4 ρ X x * pderiv4 τ X x := by
      simp only [Fin.sum_univ_four]
      simp_rw [hinv_symm 0 1, hinv_symm 0 2, hinv_symm 0 3,
               hinv_symm 1 2, hinv_symm 1 3, hinv_symm 2 3]
      ring
    rw [h2]
    simp_rw [hmul_entry]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hlor_leg : TruthMines.DegenerateErgoregionKillingExtension.IsLorentzianMatrix4
      (toLegMetric4 S.g (toLeg4 x)) := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]; exact toLeg_isLorentzianMatrix4 hlor
  have hT_leg_ne : toLeg4 (stationaryVec4 x) ≠ 0 := by
    intro hzero
    have h00 := congr_fun hzero 0
    change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 0 at h00
    simp at h00
  have hT_leg_null :
      TruthMines.DegenerateErgoregionKillingExtension.quadForm4
        (toLegMetric4 S.g (toLeg4 x)) (toLeg4 (stationaryVec4 x)) = 0 := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply, leg_quadForm4_eq]; exact h0
  have hTG_leg :
      TruthMines.DegenerateErgoregionKillingExtension.bilinForm4
        (toLegMetric4 S.g (toLeg4 x)) (toLeg4 (stationaryVec4 x)) (toLeg4 G_vec) = 0 := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply, leg_bilinForm4_eq]; exact hTG
  have hnn_leg :=
    (TruthMines.DegenerateErgoregionKillingExtension.lorentzian_null_orth_nonneg_iff_collinear
      hlor_leg hT_leg_ne hT_leg_null hTG_leg).1
  dsimp [toLegMetric4] at hnn_leg
  rw [toLeg4.symm_apply_apply, leg_quadForm4_eq, hGG] at hnn_leg
  exact lt_of_le_of_ne hnn_leg (Ne.symm (S.ergosurface_nondegenerate_gradient x hx h0))

/-- **Exact Ernst Gradient Identities (`⟨dX, ω^T⟩_g` and `|ω^T|_g²`, Alexakis Lemma 3.2)**:
throughout `ℝ × S.Ω₃` (`X = g(T, T)`),
* `⟨dX, ω^T⟩_{g⁻¹} = -4 (-det g)⁻¹/² Pf(∇T♭) X`, and
* `|ω^T|_{g⁻¹}² = |dX|_{g⁻¹}² + 2 tr((g⁻¹ ∇T♭)²) X`;
in particular, on `{X = 0}`, `⟨dX, ω^T⟩_{g⁻¹} = 0` and `|ω^T|_{g⁻¹}² = |dX|_{g⁻¹}²`. -/
theorem ernst_grad_orth_and_norm_eq
    {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) :
    let X := killingNorm4 stationaryVec4 S.g
    let F : Matrix (Fin 4) (Fin 4) ℝ := fun c d => covDerivCovec4 S.g stationaryVec4 x c d
    invBilinForm4 (S.g x)
      (toLeg4.symm fun μ => pderiv4 μ X x)
      (toLeg4.symm fun ν => twistOneForm4 S.g stationaryVec4 x ν) =
      -4 * (Real.sqrt (-(S.g x).det))⁻¹ * pfaffian4 F * X x ∧
    invBilinForm4 (S.g x)
      (toLeg4.symm fun μ => twistOneForm4 S.g stationaryVec4 x μ)
      (toLeg4.symm fun ν => twistOneForm4 S.g stationaryVec4 x ν) =
      gradNormSq4 S.g X x + 2 * Matrix.trace (((S.g x)⁻¹ * F) * ((S.g x)⁻¹ * F)) * X x := by
  intro X F
  have hlor := S.horizon_data.vacuum.lorentzian x hx
  have hdet_neg : (S.g x).det < 0 := hlor.det_neg
  have hdet_ne : (S.g x).det ≠ 0 := hdet_neg.ne
  have hu : IsUnit (S.g x).det := isUnit_iff_ne_zero.mpr hdet_ne
  let G : Matrix (Fin 4) (Fin 4) ℝ := S.g x
  let Ginv : Matrix (Fin 4) (Fin 4) ℝ := G⁻¹
  have hGGinv : G * Ginv = 1 := Matrix.mul_nonsing_inv G hu
  have hGinvG : Ginv * G = 1 := Matrix.nonsing_inv_mul G hu
  have hGs : ∀ i j : Fin 4, G j i = G i j := fun i j => by
    have := congr_fun (congr_fun hlor.isSymm i) j
    simpa [Matrix.transpose_apply] using this
  have hGinvs : ∀ i j : Fin 4, Ginv j i = Ginv i j := fun i j => by
    have hIs : Ginv.IsSymm := by
      change G⁻¹ᵀ = G⁻¹
      rw [Matrix.transpose_nonsing_inv, hlor.isSymm]
    have := congr_fun (congr_fun hIs i) j
    simpa [Matrix.transpose_apply] using this
  have hFs : ∀ i j : Fin 4, F j i = -F i j :=
    fun i j => S.covDerivCovec4_stationary_skew hx i j
  let sdet : ℝ := Real.sqrt (-G.det)
  have hsdet_pos : 0 < sdet := Real.sqrt_pos.mpr (neg_pos.mpr hdet_neg)
  have hsdet_ne : sdet ≠ 0 := ne_of_gt hsdet_pos
  have hsdet_sq : sdet ^ 2 = -G.det := Real.sq_sqrt (le_of_lt (neg_pos.mpr hdet_neg))
  have hX00 : X x = G 0 0 := S.killingNorm_stationary_eq_g00 x
  have hdf : ∀ μ : Fin 4, pderiv4 μ X x = 2 * F μ 0 :=
    fun μ => S.pderiv4_killingNorm_eq_two_covDeriv0 hx μ
  have hω : ∀ σ : Fin 4,
      twistOneForm4 S.g stationaryVec4 x σ =
        -2 * sdet⁻¹ * (G * skewDual4 F * G) σ 0 := by
    intro σ
    unfold twistOneForm4
    unfold TruthMines.DegenerateErgoregionKillingExtension.twistOneForm4
    have hgx : toLegMetric4 S.g (toLeg4 x) = G := by
      dsimp [toLegMetric4, G]; rw [toLeg4.symm_apply_apply]
    have hdual : ∀ α : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.twistDualVec4
          (toLegMetric4 S.g) (toLegVecField4 stationaryVec4) (toLeg4 x) α =
        2 * ∑ μ : Fin 4, skewDual4 F α μ * G μ 0 :=
      twistDualVec4_eq_two_skewDual4_mul hFs
    simp_rw [hdual, hgx]
    dsimp [sdet]
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    ring
  have hGinv_ω : ∀ μ : Fin 4,
      (∑ ν : Fin 4, Ginv μ ν * twistOneForm4 S.g stationaryVec4 x ν) =
        -2 * sdet⁻¹ * (skewDual4 F * G) μ 0 := by
    intro μ
    simp_rw [hω]
    have hmat : Ginv * (G * skewDual4 F * G) = skewDual4 F * G := by
      calc Ginv * (G * skewDual4 F * G)
          = (Ginv * G) * (skewDual4 F * G) := by simp only [Matrix.mul_assoc]
        _ = skewDual4 F * G := by rw [hGinvG, Matrix.one_mul]
    have hentry := congr_fun (congr_fun hmat μ) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_four] at hentry ⊢
    linear_combination (-2 * sdet⁻¹) * hentry
  refine ⟨?_, ?_⟩
  · unfold invBilinForm4
    have hrew :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          Ginv μ ν * (toLeg4.symm fun α => pderiv4 α X x) μ *
            (toLeg4.symm fun β => twistOneForm4 S.g stationaryVec4 x β) ν) =
        ∑ μ : Fin 4, pderiv4 μ X x * (∑ ν : Fin 4, Ginv μ ν * twistOneForm4 S.g stationaryVec4 x ν) := by
      simp only [toLeg4_symm_apply, Fin.sum_univ_four]; ring
    rw [hrew]
    simp_rw [hdf, hGinv_ω]
    have hmat_pf : (F * (skewDual4 F * G)) 0 0 = -pfaffian4 F * G 0 0 := by
      have h1 : F * (skewDual4 F * G) = (-pfaffian4 F) • G := by
        calc F * (skewDual4 F * G)
            = (F * skewDual4 F) * G := by rw [Matrix.mul_assoc]
          _ = ((-pfaffian4 F) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * G := by
              rw [skew_mul_skewDual4_ci hFs]
          _ = (-pfaffian4 F) • G := by rw [Matrix.smul_mul, Matrix.one_mul]
      simpa using congr_fun (congr_fun h1 0) 0
    have hsum_F :
        (∑ μ : Fin 4, (2 * F μ 0) * (-2 * sdet⁻¹ * (skewDual4 F * G) μ 0)) =
          4 * sdet⁻¹ * (F * (skewDual4 F * G)) 0 0 := by
      have h0μ : ∀ μ : Fin 4, F μ 0 = -F 0 μ := fun μ => hFs 0 μ
      simp_rw [h0μ]
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      ring
    rw [hsum_F, hmat_pf, hX00]
    dsimp [sdet, G]
    ring
  · unfold invBilinForm4
    have hrew2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          Ginv μ ν * (toLeg4.symm fun α => twistOneForm4 S.g stationaryVec4 x α) μ *
            (toLeg4.symm fun β => twistOneForm4 S.g stationaryVec4 x β) ν) =
        ∑ μ : Fin 4, twistOneForm4 S.g stationaryVec4 x μ *
          (∑ ν : Fin 4, Ginv μ ν * twistOneForm4 S.g stationaryVec4 x ν) := by
      simp only [toLeg4_symm_apply, Fin.sum_univ_four]; ring
    rw [hrew2]
    have hsum_ω_subst :
        (∑ μ : Fin 4, twistOneForm4 S.g stationaryVec4 x μ *
          (∑ ν : Fin 4, Ginv μ ν * twistOneForm4 S.g stationaryVec4 x ν)) =
        ∑ μ : Fin 4,
          (-2 * sdet⁻¹ * (G * skewDual4 F * G) μ 0) * (-2 * sdet⁻¹ * (skewDual4 F * G) μ 0) :=
      Finset.sum_congr rfl fun μ _ => by rw [hω μ, hGinv_ω μ]
    rw [hsum_ω_subst]
    let W : Matrix (Fin 4) (Fin 4) ℝ := Ginv * F * Ginv
    have hWs : ∀ i j : Fin 4, W j i = -W i j := by
      have hFt : Fᵀ = -F := by ext a b; exact hFs a b
      have hGt : Ginvᵀ = Ginv := by ext a b; exact hGinvs a b
      have hWt : Wᵀ = -W := by
        dsimp only [W]
        calc (Ginv * F * Ginv)ᵀ
            = Ginvᵀ * (Ginv * F)ᵀ := Matrix.transpose_mul _ _
          _ = Ginvᵀ * (Fᵀ * Ginvᵀ) := by rw [Matrix.transpose_mul]
          _ = Ginv * ((-F) * Ginv) := by rw [hGt, hFt]
          _ = -(Ginv * F * Ginv) := by simp [Matrix.mul_assoc]
      intro i j
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hWt i) j
    have hGWG : G * W * G = F := by
      dsimp only [W]
      calc G * (Ginv * F * Ginv) * G
          = (G * Ginv) * F * (Ginv * G) := by simp only [Matrix.mul_assoc]
        _ = F := by rw [hGGinv, hGinvG, Matrix.one_mul, Matrix.mul_one]
    have hconj : G * skewDual4 F * G = G.det • skewDual4 W := by
      have hc := skewDual4_conj_symm_ci hGs hWs
      rwa [hGWG] at hc
    have hskewDual_col0 : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4),
        skewDual4 M μ 0 = -skewDual4 M 0 μ := by
      intro M μ
      fin_cases μ <;> simp [skewDual4]
    have hGskew_col : ∀ μ : Fin 4, (G * skewDual4 F * G) μ 0 = -(G * skewDual4 F * G) 0 μ := by
      intro μ
      rw [hconj]
      change G.det * skewDual4 W μ 0 = -(G.det * skewDual4 W 0 μ)
      rw [hskewDual_col0 W μ]
      ring
    have hprod_mat :
        ((G * skewDual4 F * G) * (skewDual4 F * G)) 0 0 =
          G.det * ((1 / 2 : ℝ) * Matrix.trace ((Ginv * F) * (Ginv * F)) * G 0 0 -
            (F * Ginv * F) 0 0) := by
      have h1 :
          (G * skewDual4 F * G) * (skewDual4 F * G) =
            G.det • (((1 / 2 : ℝ) * Matrix.trace ((Ginv * F) * (Ginv * F))) • G - F * Ginv * F) := by
        have hadd := skewDual4_mul_skewDual4_add_sq_ci hGinvs hFs
        have hsub : skewDual4 F * skewDual4 W =
            ((1 / 2 : ℝ) * Matrix.trace ((Ginv * F) * (Ginv * F))) •
              (1 : Matrix (Fin 4) (Fin 4) ℝ) - (Ginv * F) * (Ginv * F) :=
          eq_sub_of_add_eq hadd
        calc (G * skewDual4 F * G) * (skewDual4 F * G)
            = G * (skewDual4 F * (G * skewDual4 F * G)) := by simp only [Matrix.mul_assoc]
          _ = G * (skewDual4 F * (G.det • skewDual4 W)) := by rw [hconj]
          _ = G.det • (G * (skewDual4 F * skewDual4 W)) := by
              rw [Matrix.mul_smul, Matrix.mul_smul]
          _ = G.det • (G * (((1 / 2 : ℝ) * Matrix.trace ((Ginv * F) * (Ginv * F))) •
                (1 : Matrix (Fin 4) (Fin 4) ℝ) - (Ginv * F) * (Ginv * F))) := by rw [hsub]
          _ = G.det • (((1 / 2 : ℝ) * Matrix.trace ((Ginv * F) * (Ginv * F))) • G -
                F * Ginv * F) := by
              congr 1
              rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
              congr 1
              calc G * ((Ginv * F) * (Ginv * F))
                  = (G * Ginv) * F * Ginv * F := by simp only [Matrix.mul_assoc]
                _ = F * Ginv * F := by rw [hGGinv, Matrix.one_mul]
      simpa [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using
        congr_fun (congr_fun h1 0) 0
    have hgrad_FGF : gradNormSq4 S.g X x = -4 * (F * Ginv * F) 0 0 := by
      have h1 : gradNormSq4 S.g X x =
          ∑ μ : Fin 4, ∑ ν : Fin 4, Ginv μ ν * (2 * F μ 0) * (2 * F ν 0) :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
          rw [hdf μ, hdf ν]
      rw [h1]
      have hF00 : F 0 0 = 0 := by linarith [hFs 0 0]
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      rw [hF00, hFs 1 0, hFs 2 0, hFs 3 0]
      ring
    have hsum_ω :
        (∑ μ : Fin 4,
          (-2 * sdet⁻¹ * (G * skewDual4 F * G) μ 0) * (-2 * sdet⁻¹ * (skewDual4 F * G) μ 0)) =
        -4 * (sdet ^ 2)⁻¹ * ((G * skewDual4 F * G) * (skewDual4 F * G)) 0 0 := by
      simp_rw [hGskew_col]
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      ring
    rw [hsum_ω, hprod_mat, hsdet_sq, hgrad_FGF, hX00]
    dsimp [G, Ginv]
    have hdet_G_ne : (S.g x).det ≠ 0 := hdet_ne
    field_simp [hdet_G_ne]
    ring
lemma twistOneForm4_stationary_zero_comp {x : Vec4} (hx : x ∈ stationaryCylinder4 S.Ω₃) :
    twistOneForm4 S.g stationaryVec4 x 0 = 0 := by
  have hself := twistOneForm4_self_contraction_eq_zero_e4 stationaryVec4
    (S.horizon_data.vacuum.lorentzian x hx).isSymm
  have hb0 : ∀ σ : Fin 4, stationaryVec4 x σ = if σ = 0 then 1 else 0 := by
    intro σ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) σ = _; simp [Pi.single_apply]
  simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    one_mul, zero_mul, add_zero] at hself
  exact hself

lemma twistOneForm4_stationary_spacetimePoint4_eq
    {q : Vec3} (hq : q ∈ S.Ω₃) (t : ℝ) (σ : Fin 4) :
    twistOneForm4 S.g stationaryVec4 (spacetimePoint4 t q) σ =
      twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) σ := by
  have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 S.Ω₃ := by
    simpa [stationaryCylinder4] using hq
  have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := by
    simpa [stationaryCylinder4] using hq
  have hF_eq : ∀ c d : Fin 4,
      covDerivCovec4 S.g stationaryVec4 (spacetimePoint4 t q) c d =
        covDerivCovec4 S.g stationaryVec4 (spacetimePoint4 0 q) c d := by
    intro c d
    rw [S.covDerivCovec4_stationary_eq_half_curl hxt c d,
        S.covDerivCovec4_stationary_eq_half_curl hx0 c d]
    have hp : ∀ a : Fin 4, ∀ δ : Fin 4,
        pderiv4 a (fun z => S.g z δ 0) (spacetimePoint4 t q) =
          pderiv4 a (fun z => S.g z δ 0) (spacetimePoint4 0 q) := by
      intro a δ
      let shift : Vec4 → Vec4 := fun z => z + (-t) • basisVec4 0
      have hev : (fun z => S.g z δ 0) =ᶠ[𝓝 (spacetimePoint4 t q)]
          (fun z => S.g (shift z) δ 0) := by
        filter_upwards [S.horizon_data.vacuum.isOpen_domain.mem_nhds hxt] with z hz
        have hsz : shift z = spacetimePoint4 (z 0 - t) (spatialProj4 z) := by
          ext β
          cases β using Fin.cases with
          | zero =>
            change z 0 + (-t) * (basisVec4 0 : Vec4) 0 = z 0 - t
            have : (basisVec4 0 : Vec4) 0 = 1 := by
              change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 1; simp
            rw [this]; ring
          | succ i =>
            change z i.succ + (-t) * (basisVec4 0 : Vec4) i.succ = z i.succ
            have : (basisVec4 0 : Vec4) i.succ = 0 := by
              change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) i.succ = 0; simp
            rw [this]; ring
        rw [hsz, S.g_spacetimePoint4_eq hz (z 0 - t),
            ← S.g_spacetimePoint4_eq hz (z 0), spacetimePoint4_spatialProj4_e4]
      unfold pderiv4
      rw [hev.fderiv_eq]
      have hpt : shift (spacetimePoint4 t q) = spacetimePoint4 0 q := by
        ext β
        cases β using Fin.cases with
        | zero =>
          change t + (-t) * (basisVec4 0 : Vec4) 0 = 0
          have : (basisVec4 0 : Vec4) 0 = 1 := by
            change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 1; simp
          rw [this]; ring
        | succ i =>
          change q i + (-t) * (basisVec4 0 : Vec4) i.succ = q i
          have : (basisVec4 0 : Vec4) i.succ = 0 := by
            change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) i.succ = 0; simp
          rw [this]; ring
      have hg0 : DifferentiableAt ℝ (fun z => S.g z δ 0) (spacetimePoint4 0 q) :=
        (((S.horizon_data.vacuum.smooth δ 0).contDiffAt
          (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx0)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hsh : HasFDerivAt shift (ContinuousLinearMap.id ℝ Vec4) (spacetimePoint4 t q) := by
        simpa [shift] using (hasFDerivAt_id (spacetimePoint4 t q)).add_const ((-t) • basisVec4 0)
      have hg0' : HasFDerivAt (fun z => S.g z δ 0)
          (fderiv ℝ (fun z => S.g z δ 0) (spacetimePoint4 0 q))
          (shift (spacetimePoint4 t q)) := by
        rw [hpt]; exact hg0.hasFDerivAt
      have hcomp : HasFDerivAt (fun z => S.g (shift z) δ 0)
          ((fderiv ℝ (fun z => S.g z δ 0) (spacetimePoint4 0 q)).comp
            (ContinuousLinearMap.id ℝ Vec4))
          (spacetimePoint4 t q) :=
        hg0'.comp (spacetimePoint4 t q) hsh
      rw [hcomp.fderiv, ContinuousLinearMap.comp_id]
    rw [hp c d, hp d c]
  have hFt := S.covDerivCovec4_stationary_skew hxt
  have hF0 := S.covDerivCovec4_stationary_skew hx0
  unfold twistOneForm4
  unfold TruthMines.DegenerateErgoregionKillingExtension.twistOneForm4
  have hgt : toLegMetric4 S.g (toLeg4 (spacetimePoint4 t q)) = S.g (spacetimePoint4 0 q) := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply, S.g_spacetimePoint4_eq hq t]
  have hg0 : toLegMetric4 S.g (toLeg4 (spacetimePoint4 0 q)) = S.g (spacetimePoint4 0 q) := by
    dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]
  have hdt := twistDualVec4_eq_two_skewDual4_mul hFt
  have hd0 := twistDualVec4_eq_two_skewDual4_mul hF0
  unfold twistDualVec4 at hdt hd0
  simp_rw [hdt, hd0, hgt, hg0, hF_eq, S.g_spacetimePoint4_eq hq t]

/-- **Global Smooth (`C^∞`) Ernst Twist Potential `Y₃` on `S.Ω₃`**:
there exists a global `C^∞` potential `Y₃ : Vec3 → ℝ` on `S.Ω₃` whose stationary spacetime lift
`Y(x) = Y₃(spatialProj4 x)` satisfies `∂_μ Y(x) = ω^T_μ(x)` throughout `ℝ × S.Ω₃`. -/
theorem exists_global_twist_potential :
    ∃ Y₃ : Vec3 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) Y₃ S.Ω₃ ∧
      (∀ q ∈ S.Ω₃,
        HasFDerivAt Y₃
          (∑ i : Fin 3,
            (twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) i.succ) •
              (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) q) ∧
      (∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
        pderiv4 μ (fun z => Y₃ (spatialProj4 z)) x =
          twistOneForm4 S.g stationaryVec4 x μ) := by
  let W_leg : Set LegVec3 := toLeg3 '' S.Ω₃
  have hW_leg_open : IsOpen W_leg := toLeg3.toHomeomorph.isOpenMap S.Ω₃ S.isOpen_Ω₃
  let η_leg : LegVec3 → LegVec3 := fun u i =>
    twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 (toLeg3.symm u)) i.succ
  have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : LegVec3 => spacetimePoint4 0 (toLeg3.symm u)) :=
    contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk toLeg3.symm.contDiff)
  have hη_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => η_leg u i) W_leg := by
    intro i
    have hω_cd := contDiffOn_twistOneForm4_e4
      S.horizon_data.vacuum.isOpen_domain S.horizon_data.vacuum.smooth
      S.horizon_data.vacuum.lorentzian S.horizon_data.smooth_T S.horizon_data.killing_T i.succ
    exact hω_cd.comp hpt0_cd.contDiffOn (by
      rintro u ⟨q, hq, rfl⟩
      simpa [stationaryCylinder4] using hq)
  have hp3_η : ∀ u ∈ W_leg, ∀ i j : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i (fun u' => η_leg u' j) u =
        pderiv4 i.succ (fun x => twistOneForm4 S.g stationaryVec4 x j.succ)
          (spacetimePoint4 0 (toLeg3.symm u)) := by
    rintro u ⟨q, hq, rfl⟩ i j
    simp only [toLeg3.symm_apply_apply]
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := by
      simpa [stationaryCylinder4] using hq
    have hω_diff : DifferentiableAt ℝ
        (fun x => twistOneForm4 S.g stationaryVec4 x j.succ) (spacetimePoint4 0 q) :=
      (((contDiffOn_twistOneForm4_e4 S.horizon_data.vacuum.isOpen_domain
        S.horizon_data.vacuum.smooth S.horizon_data.vacuum.lorentzian
        S.horizon_data.smooth_T S.horizon_data.killing_T j.succ).contDiffAt
        (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx0)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hline : HasDerivAt
        (fun s : ℝ =>
          spacetimePoint4 0 (toLeg3.symm (toLeg3 q + s •
            TruthMines.DegenerateErgoregionKillingExtension.basisVec3 i)))
        (basisVec4 i.succ) 0 := by
      have hfn :
          (fun s : ℝ =>
            spacetimePoint4 0 (toLeg3.symm (toLeg3 q + s •
              TruthMines.DegenerateErgoregionKillingExtension.basisVec3 i))) =
          fun s : ℝ => spacetimePoint4 0 q + s • basisVec4 i.succ := by
        funext s
        ext μ
        cases μ using Fin.cases with
        | zero =>
          change (0 : ℝ) = 0 + s * (basisVec4 i.succ : Vec4) 0
          have : (basisVec4 i.succ : Vec4) 0 = 0 := by
            change (Pi.single i.succ (1 : ℝ) : Fin 4 → ℝ) 0 = 0; simp
          rw [this]; ring
        | succ k =>
          change q k + s * (if k = i then (1 : ℝ) else 0) =
            q k + s * (basisVec4 i.succ : Vec4) k.succ
          have : (basisVec4 i.succ : Vec4) k.succ = if k = i then 1 else 0 := by
            change (Pi.single i.succ (1 : ℝ) : Fin 4 → ℝ) k.succ = _
            simp [Pi.single_apply, eq_comm]
          rw [this]
      rw [hfn]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 i.succ)).const_add
        (spacetimePoint4 0 q)
    have hω_at0 : HasFDerivAt (fun x => twistOneForm4 S.g stationaryVec4 x j.succ)
        (fderiv ℝ (fun x => twistOneForm4 S.g stationaryVec4 x j.succ) (spacetimePoint4 0 q))
        (spacetimePoint4 0 (toLeg3.symm (toLeg3 q + (0 : ℝ) •
          TruthMines.DegenerateErgoregionKillingExtension.basisVec3 i))) := by
      simpa using hω_diff.hasFDerivAt
    have hcomp1 := hω_at0.comp_hasDerivAt (0 : ℝ) hline
    change HasDerivAt
      (fun s : ℝ => twistOneForm4 S.g stationaryVec4
        (spacetimePoint4 0 (toLeg3.symm (toLeg3 q + s •
          TruthMines.DegenerateErgoregionKillingExtension.basisVec3 i))) j.succ)
      (pderiv4 i.succ (fun x => twistOneForm4 S.g stationaryVec4 x j.succ) (spacetimePoint4 0 q))
      0 at hcomp1
    have hη_diff : DifferentiableAt ℝ (fun u' => η_leg u' j) (toLeg3 q) :=
      (((hη_cd j).contDiffAt (hW_leg_open.mem_nhds ⟨q, hq, rfl⟩)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hline_u : HasDerivAt
        (fun s : ℝ => toLeg3 q + s • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 i)
        (TruthMines.DegenerateErgoregionKillingExtension.basisVec3 i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (TruthMines.DegenerateErgoregionKillingExtension.basisVec3 i)).const_add (toLeg3 q)
    have hη_at0 : HasFDerivAt (fun u' => η_leg u' j)
        (fderiv ℝ (fun u' => η_leg u' j) (toLeg3 q))
        (toLeg3 q + (0 : ℝ) • TruthMines.DegenerateErgoregionKillingExtension.basisVec3 i) := by
      simpa using hη_diff.hasFDerivAt
    have hcomp2 := hη_at0.comp_hasDerivAt (0 : ℝ) hline_u
    change HasDerivAt
      (fun s : ℝ => η_leg (toLeg3 q + s •
        TruthMines.DegenerateErgoregionKillingExtension.basisVec3 i) j)
      (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i (fun u' => η_leg u' j) (toLeg3 q))
      0 at hcomp2
    exact hcomp2.unique hcomp1
  have hclosed : ∀ u ∈ W_leg, ∀ i j : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i (fun u' => η_leg u' j) u =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j (fun u' => η_leg u' i) u := by
    intro u hu i j
    rw [hp3_η u hu i j, hp3_η u hu j i]
    rcases hu with ⟨q, hq, rfl⟩
    simp only [toLeg3.symm_apply_apply]
    exact pderiv4_twistOneForm4_comm_of_vacuum_e4 S.horizon_data.vacuum
      S.horizon_data.smooth_T S.horizon_data.killing_T
      (by simpa [stationaryCylinder4] using hq) i.succ j.succ
  let om3_leg := TruthMines.DegenerateErgoregionKillingExtension.vecOneFormCLM3 η_leg
  have hom3_cd : ContDiffOn ℝ (⊤ : ℕ∞) om3_leg W_leg :=
    TruthMines.DegenerateErgoregionKillingExtension.contDiffOn_vecOneFormCLM3 hη_cd
  have hom3_symm : ∀ u ∈ W_leg, ∀ v w : LegVec3,
      fderiv ℝ om3_leg u v w = fderiv ℝ om3_leg u w v :=
    fun u hu v w =>
      TruthMines.DegenerateErgoregionKillingExtension.fderiv_vecOneFormCLM3_symm
        hW_leg_open hη_cd hclosed hu v w
  let Ψ_leg : LegVec3 → LegVec3 := fun u => toLeg3 (S.Ψ₃ (toLeg3.symm u))
  let Ψ_inv_leg : LegVec3 → LegVec3 := fun u => toLeg3 (S.Ψ₃_inv (toLeg3.symm u))
  have hball_eq : toLeg3 '' exteriorBall3 S.r_in =
      TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 S.r_in :=
    exteriorBall3_image_toLeg3 (le_of_lt S.r_in_pos)
  have hV_leg_open : IsOpen (TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 S.r_in) := by
    rw [← hball_eq]
    exact toLeg3.toHomeomorph.isOpenMap _ (isOpen_exteriorBall3_e3 S.r_in)
  have hmap_ball_symm : MapsTo toLeg3.symm
      (TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 S.r_in)
      (exteriorBall3 S.r_in) := by
    rw [← hball_eq]; rintro _ ⟨u, hu, rfl⟩; simpa using hu
  have hΨ_leg_maps : MapsTo Ψ_leg
      (TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 S.r_in) W_leg :=
    fun u hu => ⟨S.Ψ₃ (toLeg3.symm u), S.Ψ₃_maps_ambient (hmap_ball_symm hu), rfl⟩
  have hΨ_inv_leg_maps : MapsTo Ψ_inv_leg W_leg
      (TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 S.r_in) := by
    rw [← hball_eq]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨S.Ψ₃_inv q, S.Ψ₃_inv_maps_ambient (by simpa using hq), by simp [Ψ_inv_leg]⟩
  have hΨ_leg_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_leg
      (TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 S.r_in) :=
    toLeg3.contDiff.comp_contDiffOn
      (S.Ψ₃_smooth.comp toLeg3.symm.contDiff.contDiffOn hmap_ball_symm)
  have hΨ_inv_leg_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inv_leg W_leg :=
    toLeg3.contDiff.comp_contDiffOn
      (S.Ψ₃_inv_smooth.comp toLeg3.symm.contDiff.contDiffOn
        (by rintro _ ⟨q, hq, rfl⟩; simpa using hq))
  have hΨ_leg_right : ∀ w ∈ W_leg, Ψ_leg (Ψ_inv_leg w) = w := by
    rintro _ ⟨q, hq, rfl⟩
    dsimp [Ψ_leg, Ψ_inv_leg]
    simp [S.Ψ₃_right_inv q hq]
  let β_ball := TruthMines.DegenerateErgoregionKillingExtension.pullbackOneForm3 Ψ_leg om3_leg
  have hβ_cd : ContDiffOn ℝ (⊤ : ℕ∞) β_ball
      (TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 S.r_in) :=
    TruthMines.DegenerateErgoregionKillingExtension.contDiffOn_pullbackOneForm3
      hV_leg_open hW_leg_open hΨ_leg_maps hΨ_leg_cd hom3_cd
  have hβ_symm : ∀ u ∈ TruthMines.DegenerateErgoregionKillingExtension.exteriorBall3 S.r_in,
      ∀ v w : LegVec3, fderiv ℝ β_ball u v w = fderiv ℝ β_ball u w v :=
    fun u hu v w =>
      TruthMines.DegenerateErgoregionKillingExtension.fderiv_pullbackOneForm3_symm
        hV_leg_open hW_leg_open hΨ_leg_maps hΨ_leg_cd hom3_cd hom3_symm hu v w
  obtain ⟨Φ_leg, -, hΦ_hd⟩ :=
    TruthMines.DegenerateErgoregionKillingExtension.exists_smooth_potential_on_exteriorBall3
      S.r_in_pos hβ_cd hβ_symm
  obtain ⟨hψ_leg_cd, hψ_leg_hd⟩ :=
    TruthMines.DegenerateErgoregionKillingExtension.pushforward_primitive_of_pullbackOneForm3
      hV_leg_open hW_leg_open hΨ_leg_cd hΨ_inv_leg_cd hΨ_inv_leg_maps hΨ_leg_right hom3_cd hΦ_hd
  let Y₃ : Vec3 → ℝ := fun q => Φ_leg (Ψ_inv_leg (toLeg3 q))
  have hY₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y₃ S.Ω₃ :=
    hψ_leg_cd.comp toLeg3.contDiff.contDiffOn (Set.mapsTo_image toLeg3 S.Ω₃)
  have hY₃_hd : ∀ q ∈ S.Ω₃,
      HasFDerivAt Y₃
        (∑ i : Fin 3,
          (twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) i.succ) •
            (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) q := by
    intro q hq
    have h1 := (hψ_leg_hd (toLeg3 q) ⟨q, hq, rfl⟩).comp q toLeg3.hasFDerivAt
    have hclm :
        (om3_leg (toLeg3 q)).comp toLeg3.toContinuousLinearMap =
          ∑ i : Fin 3,
            (twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) i.succ) •
              (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) := by
      ext v
      dsimp [om3_leg, η_leg]
      simp [mul_comm]
    rwa [hclm] at h1
  refine ⟨Y₃, hY₃_cd, hY₃_hd, ?_⟩
  intro x hx μ
  have hq : spatialProj4 x ∈ S.Ω₃ := hx
  have hproj_hd : HasFDerivAt spatialProj4
      (∑ i : Fin 3, (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).smulRight (basisVec3 i)) x := by
    have hsum_hd : HasFDerivAt
        (fun z : Vec4 =>
          ∑ i : Fin 3, ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ) z) • basisVec3 i)
        (∑ i : Fin 3, (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).smulRight (basisVec3 i)) x :=
      HasFDerivAt.fun_sum fun i _ =>
        (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).hasFDerivAt.smul_const (basisVec3 i)
    refine hsum_hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    ext j
    simp only [spatialProj4, Fin.sum_univ_three]
    have hb3 : ∀ i k : Fin 3, (basisVec3 i).ofLp k = if k = i then 1 else 0 := by
      intro i k
      change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) k = _
      simp [Pi.single_apply]
    fin_cases j <;>
      simp [hb3, Fin.isValue, Fin.reduceEq]
  have hcomp4 := (hY₃_hd (spatialProj4 x) hq).comp x hproj_hd
  change HasFDerivAt (fun z => Y₃ (spatialProj4 z))
    ((∑ i : Fin 3,
        (twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 (spatialProj4 x)) i.succ) •
          (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)).comp
      (∑ i : Fin 3, (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).smulRight (basisVec3 i))) x at hcomp4
  unfold pderiv4
  rw [hcomp4.fderiv, ContinuousLinearMap.comp_apply]
  have hb4 : ∀ μ ν : Fin 4, (basisVec4 μ).ofLp ν = if ν = μ then 1 else 0 := by
    intro μ ν
    change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = _
    simp [Pi.single_apply]
  have hproj4 : ∀ (ν : Fin 4) (v : Vec4),
      (EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ) v = v.ofLp ν := fun _ _ => rfl
  have hproj3 : ∀ (i : Fin 3) (v : Vec3),
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) v = v.ofLp i := fun _ _ => rfl
  cases μ using Fin.cases with
  | zero =>
    have h0 :
        (∑ i : Fin 3, (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).smulRight (basisVec3 i))
          (basisVec4 0) = 0 := by
      have hb0s : ∀ i : Fin 3, (basisVec4 0).ofLp i.succ = 0 := by
        intro i; rw [hb4]; simp [Fin.succ_ne_zero]
      rw [FunLike.coe_sum, Finset.sum_apply]
      simp only [ContinuousLinearMap.smulRight_apply, hproj4, hb0s, zero_smul,
        Finset.sum_const_zero]
    rw [h0, map_zero, S.twistOneForm4_stationary_zero_comp hx]
  | succ k =>
    have hk :
        (∑ i : Fin 3, (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).smulRight (basisVec3 i))
          (basisVec4 k.succ) = basisVec3 k := by
      have hbs : ∀ i : Fin 3, (basisVec4 k.succ).ofLp i.succ = if i = k then 1 else 0 := by
        intro i; rw [hb4]; simp [Fin.succ_inj]
      rw [FunLike.coe_sum, Finset.sum_apply]
      simp only [ContinuousLinearMap.smulRight_apply, hproj4, hbs,
        ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hk]
    have hbk : ∀ i : Fin 3, (basisVec3 k).ofLp i = if i = k then 1 else 0 := by
      intro i
      change (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i = _
      simp [Pi.single_apply]
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [_root_.smul_apply, smul_eq_mul, hproj3, hbk,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← S.twistOneForm4_stationary_spacetimePoint4_eq hq (x 0) k.succ,
        spacetimePoint4_spatialProj4_e4]
/-- **Absence of Local Maxima and Local Minima of `Y₃` on `{X = 0} ∩ S.Q`**:
for any smooth twist potential `Y₃` (`dY = ω^T`) on `S.Ω₃`, any point `q₀ ∈ S.Q` with
`X(0, q₀) = 0`, and any open neighborhood `W` of `q₀`, `W` contains points on `{X = 0}` with
strictly larger and strictly smaller values of `Y₃`. -/
theorem twist_potential_no_local_extrema_on_ergosurface3
    {Y₃ : Vec3 → ℝ}
    (hY₃_hd : ∀ q ∈ S.Ω₃,
      HasFDerivAt Y₃
        (∑ i : Fin 3,
          (twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) i.succ) •
            (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)) q)
    {q₀ : Vec3} (hq₀ : q₀ ∈ S.Q)
    (hX0 : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀) = 0)
    {W : Set Vec3} (hW_open : IsOpen W) (hq₀W : q₀ ∈ W) :
    (∃ q₁ ∈ W ∩ S.Q,
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₁) = 0 ∧ Y₃ q₀ < Y₃ q₁) ∧
    (∃ q₂ ∈ W ∩ S.Q,
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₂) = 0 ∧ Y₃ q₂ < Y₃ q₀) := by
  have hq₀Ω : q₀ ∈ S.Ω₃ := S.Q_sub_Ω₃ hq₀
  let x₀ : Vec4 := spacetimePoint4 0 q₀
  have hx₀E : x₀ ∈ S.exteriorDomain := by
    simpa [NontrappingFreeRotatingDegenerateVacuumExterior4.exteriorDomain,
      stationaryCylinder4, x₀] using hq₀
  have hx₀Ω : x₀ ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hx₀E
  let X := killingNorm4 stationaryVec4 S.g
  let X₃ : Vec3 → ℝ := fun q => X (spacetimePoint4 0 q)
  have hX₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) X₃ S.Ω₃ := by
    have hfn : X₃ = fun q => S.g (spacetimePoint4 0 q) 0 0 := by
      funext q; exact S.killingNorm_stationary_eq_g00 _
    rw [hfn]
    exact (S.horizon_data.vacuum.smooth 0 0).comp
      (contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun q hq => by simpa [stationaryCylinder4] using hq
  let LX : Vec3 →L[ℝ] ℝ :=
    ∑ i : Fin 3, (pderiv4 i.succ X x₀) • (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)
  let LY : Vec3 →L[ℝ] ℝ :=
    ∑ i : Fin 3, (twistOneForm4 S.g stationaryVec4 x₀ i.succ) •
      (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)
  have hX_diff : DifferentiableAt ℝ X x₀ := by
    have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
    rw [hfn]
    exact (((S.horizon_data.vacuum.smooth 0 0).contDiffAt
      (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx₀Ω)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hpt_hd : HasFDerivAt (fun q : Vec3 => spacetimePoint4 0 q)
      (∑ i : Fin 3, (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).smulRight (basisVec4 i.succ)) q₀ := by
    have hsum_hd : HasFDerivAt
        (fun q : Vec3 =>
          ∑ i : Fin 3, ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) q) • basisVec4 i.succ)
        (∑ i : Fin 3, (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).smulRight (basisVec4 i.succ)) q₀ :=
      HasFDerivAt.fun_sum fun i _ =>
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.smul_const (basisVec4 i.succ)
    refine hsum_hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    have hb4 : ∀ μ ν : Fin 4, (basisVec4 μ).ofLp ν = if ν = μ then 1 else 0 := by
      intro μ ν
      change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = _
      simp [Pi.single_apply]
    ext μ
    cases μ using Fin.cases with
    | zero =>
      change (0 : ℝ) =
        (∑ i : Fin 3, ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) q) • basisVec4 i.succ).ofLp 0
      have hb0s : ∀ i : Fin 3, (basisVec4 i.succ).ofLp 0 = 0 := by
        intro i; rw [hb4]; simp [(Fin.succ_ne_zero i).symm]
      simp only [Fin.sum_univ_three, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hb0s, mul_zero, add_zero]
    | succ k =>
      change q.ofLp k =
        (∑ i : Fin 3, ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) q) • basisVec4 i.succ).ofLp k.succ
      have hbs : ∀ i : Fin 3, (basisVec4 i.succ).ofLp k.succ = if k = i then 1 else 0 := by
        intro i; rw [hb4]; simp [Fin.succ_inj]
      have hproj3 : ∀ i : Fin 3, (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) q = q.ofLp i :=
        fun _ => rfl
      have hsum_apply :
          (∑ i : Fin 3, ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) q) • basisVec4 i.succ).ofLp k.succ =
          ∑ i : Fin 3, q.ofLp i * (basisVec4 i.succ).ofLp k.succ := by
        simp only [Fin.sum_univ_three, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hproj3]
      rw [hsum_apply]
      simp only [hbs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hX₃_hd : HasFDerivAt X₃ LX q₀ := by
    have h1 := hX_diff.hasFDerivAt.comp q₀ hpt_hd
    change HasFDerivAt X₃
      ((fderiv ℝ X x₀).comp
        (∑ i : Fin 3, (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).smulRight (basisVec4 i.succ)))
      q₀ at h1
    have hclm : (fderiv ℝ X x₀).comp
        (∑ i : Fin 3, (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).smulRight (basisVec4 i.succ)) = LX := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, Fin.sum_univ_three, _root_.add_apply,
        ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul,
        map_add, map_smul, LX, pderiv4]
      ring
    rwa [hclm] at h1
  have hY₃_hd0 : HasFDerivAt Y₃ LY q₀ := hY₃_hd q₀ hq₀Ω
  obtain ⟨horth, hnorm⟩ := S.ernst_grad_orth_and_norm_eq hx₀Ω
  rw [hX0, mul_zero] at horth
  rw [hX0, mul_zero, add_zero] at hnorm
  have hpos := S.ergosurface_gradNormSq_pos hx₀E hX0
  have hindep : ∀ c₁ c₂ : ℝ, c₁ • LX + c₂ • LY = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hlin
    have hsp : ∀ i : Fin 3,
        c₁ * pderiv4 i.succ X x₀ + c₂ * twistOneForm4 S.g stationaryVec4 x₀ i.succ = 0 := by
      intro i
      have hbi : ∀ j : Fin 3,
          (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) (basisVec3 i) = if j = i then 1 else 0 := by
        intro j
        change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j = _
        simp [Pi.single_apply]
      have hv := congrArg (fun L : Vec3 →L[ℝ] ℝ => L (basisVec3 i)) hlin
      simp only [_root_.add_apply, _root_.smul_apply, _root_.zero_apply,
        FunLike.coe_sum, Finset.sum_apply,
        smul_eq_mul, LX, LY, hbi, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hv
      exact hv
    have h4 : ∀ μ : Fin 4,
        c₁ * pderiv4 μ X x₀ + c₂ * twistOneForm4 S.g stationaryVec4 x₀ μ = 0 := by
      intro μ
      cases μ using Fin.cases with
      | zero =>
        rw [S.pderiv4_zero_killingNorm_stationary hx₀Ω,
            S.twistOneForm4_stationary_zero_comp hx₀Ω]
        ring
      | succ i => exact hsp i
    have hpairX :
        invBilinForm4 (S.g x₀)
          (toLeg4.symm fun μ => pderiv4 μ X x₀)
          (toLeg4.symm fun ν => c₁ * pderiv4 ν X x₀ + c₂ * twistOneForm4 S.g stationaryVec4 x₀ ν) =
        c₁ * gradNormSq4 S.g X x₀ +
          c₂ * invBilinForm4 (S.g x₀)
            (toLeg4.symm fun μ => pderiv4 μ X x₀)
            (toLeg4.symm fun ν => twistOneForm4 S.g stationaryVec4 x₀ ν) := by
      unfold invBilinForm4 gradNormSq4
      simp only [toLeg4_symm_apply, Fin.sum_univ_four]; ring
    have hpairX0 :
        invBilinForm4 (S.g x₀)
          (toLeg4.symm fun μ => pderiv4 μ X x₀)
          (toLeg4.symm fun ν => c₁ * pderiv4 ν X x₀ + c₂ * twistOneForm4 S.g stationaryVec4 x₀ ν) = 0 := by
      unfold invBilinForm4
      simp only [toLeg4_symm_apply, h4, mul_zero, Finset.sum_const_zero]
    rw [hpairX0, horth, mul_zero, add_zero] at hpairX
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp hpairX.symm).resolve_right (ne_of_gt hpos)
    have hpairY :
        invBilinForm4 (S.g x₀)
          (toLeg4.symm fun μ => twistOneForm4 S.g stationaryVec4 x₀ μ)
          (toLeg4.symm fun ν => c₁ * pderiv4 ν X x₀ + c₂ * twistOneForm4 S.g stationaryVec4 x₀ ν) =
        c₁ * invBilinForm4 (S.g x₀)
            (toLeg4.symm fun μ => twistOneForm4 S.g stationaryVec4 x₀ μ)
            (toLeg4.symm fun ν => pderiv4 ν X x₀) +
          c₂ * invBilinForm4 (S.g x₀)
            (toLeg4.symm fun μ => twistOneForm4 S.g stationaryVec4 x₀ μ)
            (toLeg4.symm fun ν => twistOneForm4 S.g stationaryVec4 x₀ ν) := by
      unfold invBilinForm4
      simp only [toLeg4_symm_apply, Fin.sum_univ_four]; ring
    have hpairY0 :
        invBilinForm4 (S.g x₀)
          (toLeg4.symm fun μ => twistOneForm4 S.g stationaryVec4 x₀ μ)
          (toLeg4.symm fun ν => c₁ * pderiv4 ν X x₀ + c₂ * twistOneForm4 S.g stationaryVec4 x₀ ν) = 0 := by
      unfold invBilinForm4
      simp only [toLeg4_symm_apply, h4, mul_zero, Finset.sum_const_zero]
    rw [hpairY0, hc₁, zero_mul, zero_add, hnorm] at hpairY
    have hc₂ : c₂ = 0 := (mul_eq_zero.mp hpairY.symm).resolve_right (ne_of_gt hpos)
    exact ⟨hc₁, hc₂⟩
  have hWQ_open : IsOpen (W ∩ S.Q) := hW_open.inter S.isOpen_Q
  have hq₀WQ : q₀ ∈ W ∩ S.Q := ⟨hq₀W, hq₀⟩
  have hX₃_cont : ContinuousOn X₃ (W ∩ S.Q) :=
    hX₃_cd.continuousOn.mono fun q hq => S.Q_sub_Ω₃ hq.2
  refine ⟨exists_level_zero_gt_of_linIndep_fderiv3_e3 hWQ_open hq₀WQ hX0 hX₃_cont hX₃_hd hY₃_hd0 hindep, ?_⟩
  have hindep_neg : ∀ c₁ c₂ : ℝ, c₁ • LX + c₂ • (-LY) = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    have h0' : c₁ • LX + (-c₂) • LY = 0 := by
      ext v; simpa using congrArg (fun L : Vec3 →L[ℝ] ℝ => L v) h0
    obtain ⟨hc₁, hnc₂⟩ := hindep c₁ (-c₂) h0'
    exact ⟨hc₁, neg_eq_zero.mp hnc₂⟩
  obtain ⟨q₂, hq₂, hX₂, hlt₂⟩ :=
    exists_level_zero_gt_of_linIndep_fderiv3_e3 (ψ := fun q => -Y₃ q)
      hWQ_open hq₀WQ hX0 hX₃_cont hX₃_hd hY₃_hd0.neg hindep_neg
  exact ⟨q₂, hq₂, hX₂, neg_lt_neg_iff.mp hlt₂⟩

/-- **Strict `T`-Null Convexity on `{X = 0} ∩ E` for Linear Ernst Combinations `-a X + b Y` (`a > 0`)**:
covers both `-X` (`a = 1, b = 0`) and smooth algebraic end-rails `-2 X ± Y` (`a = 2, b = ±1`). -/
theorem strictlyTNullConvex_on_ergosurface_linear_ernst
    {Y₃ : Vec3 → ℝ} (hY₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y₃ S.Ω₃)
    (hY_pd : ∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
      pderiv4 μ (fun z => Y₃ (spatialProj4 z)) x = twistOneForm4 S.g stationaryVec4 x μ)
    {a : ℝ} (ha : 0 < a) (b : ℝ)
    {x : Vec4} (hx : x ∈ S.exteriorDomain)
    (hX0 : killingNorm4 stationaryVec4 S.g x = 0) :
    IsStrictlyTNullConvexAt4 S.g stationaryVec4
      (fun z => -a * killingNorm4 stationaryVec4 S.g z + b * Y₃ (spatialProj4 z)) x := by
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hx
  have hlor := S.horizon_data.vacuum.lorentzian x hxΩ
  let X := killingNorm4 stationaryVec4 S.g
  let Y : Vec4 → ℝ := fun z => Y₃ (spatialProj4 z)
  let φ : Vec4 → ℝ := fun z => -a * X z + b * Y z
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X (stationaryCylinder4 S.Ω₃) := by
    have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
    rw [hfn]; exact S.horizon_data.vacuum.smooth 0 0
  have hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y (stationaryCylinder4 S.Ω₃) :=
    hY₃_cd.comp contDiff_spatialProj4_e4.contDiffOn fun _ hz => hz
  have hp_φ : ∀ z ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
      pderiv4 μ φ z = -a * pderiv4 μ X z + b * twistOneForm4 S.g stationaryVec4 z μ := by
    intro z hz μ
    have hXd : DifferentiableAt ℝ X z :=
      ((hX_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hYd : DifferentiableAt ℝ Y z :=
      ((hY_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hφ_hd : HasFDerivAt φ ((-a) • fderiv ℝ X z + b • fderiv ℝ Y z) z :=
      (hXd.hasFDerivAt.const_mul (-a)).add (hYd.hasFDerivAt.const_mul b)
    unfold pderiv4
    rw [hφ_hd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [← hY_pd z hz μ]
    rfl
  obtain ⟨horth, hnorm⟩ := S.ernst_grad_orth_and_norm_eq hxΩ
  rw [hX0, mul_zero] at horth
  rw [hX0, mul_zero, add_zero] at hnorm
  have hpos := S.ergosurface_gradNormSq_pos hx hX0
  refine ⟨?_, ?_, ?_⟩
  · unfold dirDeriv4
    have hb0 : ∀ μ : Fin 4, stationaryVec4 x μ = if μ = 0 then 1 else 0 := by
      intro μ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply]
    simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      one_mul, zero_mul, add_zero]
    change pderiv4 0 φ x = 0
    rw [hp_φ x hxΩ 0, S.pderiv4_zero_killingNorm_stationary hxΩ,
        S.twistOneForm4_stationary_zero_comp hxΩ]
    ring
  · by_contra hall
    push Not at hall
    have hgn0 : gradNormSq4 S.g φ x = 0 := by
      unfold gradNormSq4
      have hterm0 : ∀ μ ν : Fin 4, (S.g x)⁻¹ μ ν * pderiv4 μ φ x * pderiv4 ν φ x = 0 := by
        intro μ ν
        have hμ : pderiv4 μ φ x = 0 := hall μ
        rw [hμ]
        ring
      simp_rw [hterm0]
      simp
    have hgn_eq : gradNormSq4 S.g φ x = (a ^ 2 + b ^ 2) * gradNormSq4 S.g X x := by
      have hsymm_inv : ∀ μ ν : Fin 4, (S.g x)⁻¹ ν μ = (S.g x)⁻¹ μ ν := fun μ ν => by
        have hIs : (S.g x)⁻¹.IsSymm := by
          change (S.g x)⁻¹ᵀ = (S.g x)⁻¹; rw [Matrix.transpose_nonsing_inv, hlor.isSymm]
        have := congr_fun (congr_fun hIs μ) ν; simpa [Matrix.transpose_apply] using this
      calc gradNormSq4 S.g φ x
          = a ^ 2 * gradNormSq4 S.g X x -
              2 * a * b * invBilinForm4 (S.g x)
                (toLeg4.symm fun μ => pderiv4 μ X x)
                (toLeg4.symm fun ν => twistOneForm4 S.g stationaryVec4 x ν) +
              b ^ 2 * invBilinForm4 (S.g x)
                (toLeg4.symm fun μ => twistOneForm4 S.g stationaryVec4 x μ)
                (toLeg4.symm fun ν => twistOneForm4 S.g stationaryVec4 x ν) := by
              unfold gradNormSq4 invBilinForm4
              simp_rw [hp_φ x hxΩ]
              simp only [toLeg4_symm_apply, Fin.sum_univ_four]
              simp_rw [hsymm_inv 0 1, hsymm_inv 0 2, hsymm_inv 0 3,
                       hsymm_inv 1 2, hsymm_inv 1 3, hsymm_inv 2 3]
              ring
        _ = (a ^ 2 + b ^ 2) * gradNormSq4 S.g X x := by
              rw [horth, hnorm]; ring
    rw [hgn0] at hgn_eq
    have hab_pos : 0 < a ^ 2 + b ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg b)
    nlinarith
  · intro u hu_ne _ hu_null hu_orth
    have hlor_leg : TruthMines.DegenerateErgoregionKillingExtension.IsLorentzianMatrix4
        (toLegMetric4 S.g (toLeg4 x)) := by
      dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply]; exact toLeg_isLorentzianMatrix4 hlor
    have hT_leg_ne : toLeg4 (stationaryVec4 x) ≠ 0 := by
      intro hzero
      have h00 := congr_fun hzero 0
      change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 0 at h00; simp at h00
    have hT_leg_null :
        TruthMines.DegenerateErgoregionKillingExtension.quadForm4
          (toLegMetric4 S.g (toLeg4 x)) (toLeg4 (stationaryVec4 x)) = 0 := by
      dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply, leg_quadForm4_eq]; exact hX0
    have hTu_leg :
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm4
          (toLegMetric4 S.g (toLeg4 x)) (toLeg4 (stationaryVec4 x)) (toLeg4 u) = 0 := by
      dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply, leg_bilinForm4_eq]; exact hu_orth
    have hu_leg_null :
        TruthMines.DegenerateErgoregionKillingExtension.quadForm4
          (toLegMetric4 S.g (toLeg4 x)) (toLeg4 u) = 0 := by
      dsimp [toLegMetric4]; rw [toLeg4.symm_apply_apply, leg_quadForm4_eq]; exact hu_null
    obtain ⟨c, hc_leg⟩ :=
      (TruthMines.DegenerateErgoregionKillingExtension.lorentzian_null_orth_nonneg_iff_collinear
        hlor_leg hT_leg_ne hT_leg_null hTu_leg).2.mp hu_leg_null
    have hu_eq : u = c • stationaryVec4 x :=
      toLeg4.injective (by simpa [map_smul] using hc_leg)
    subst hu_eq
    have hc_ne : c ≠ 0 := fun hc0 => hu_ne (by simp [hc0])
    have hb0 : ∀ μ : Fin 4, stationaryVec4 x μ = if μ = 0 then 1 else 0 := by
      intro μ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply]
    have hhess_T :
        covHessian4 S.g φ x (c • stationaryVec4 x) (c • stationaryVec4 x) =
          c ^ 2 * (pderiv4 0 (pderiv4 0 φ) x -
            ∑ σ : Fin 4, christoffel4 S.g x σ 0 0 * pderiv4 σ φ x) := by
      unfold covHessian4
      have hsmul : ∀ μ : Fin 4, (c • stationaryVec4 x) μ = if μ = 0 then c else 0 := by
        intro μ
        change c * stationaryVec4 x μ = _
        rw [hb0 μ]; split_ifs <;> ring
      simp only [hsmul, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    change covHessian4 S.g φ x (c • stationaryVec4 x) (c • stationaryVec4 x) < 0
    rw [hhess_T]
    have hdd0 : pderiv4 0 (pderiv4 0 φ) x = 0 := by
      have hev : pderiv4 0 φ =ᶠ[𝓝 x] fun _ : Vec4 => (0 : ℝ) := by
        filter_upwards [S.horizon_data.vacuum.isOpen_domain.mem_nhds hxΩ] with z hz
        rw [hp_φ z hz 0, S.pderiv4_zero_killingNorm_stationary hz,
            S.twistOneForm4_stationary_zero_comp hz]
        ring
      change fderiv ℝ (pderiv4 0 φ) x (basisVec4 0) = 0
      rw [hev.fderiv_eq, fderiv_const_apply]
      rfl
    rw [hdd0, zero_sub]
    have hsum_chr :
        (∑ σ : Fin 4, christoffel4 S.g x σ 0 0 * pderiv4 σ φ x) =
          (1 / 2 : ℝ) * a * gradNormSq4 S.g X x -
          (1 / 2 : ℝ) * b * invBilinForm4 (S.g x)
            (toLeg4.symm fun μ => pderiv4 μ X x)
            (toLeg4.symm fun ν => twistOneForm4 S.g stationaryVec4 x ν) := by
      simp_rw [S.christoffel4_zero_zero hxΩ, hp_φ x hxΩ]
      have hsymm_inv : ∀ μ ν : Fin 4, (S.g x)⁻¹ ν μ = (S.g x)⁻¹ μ ν := fun μ ν => by
        have hIs : (S.g x)⁻¹.IsSymm := by
          change (S.g x)⁻¹ᵀ = (S.g x)⁻¹; rw [Matrix.transpose_nonsing_inv, hlor.isSymm]
        have := congr_fun (congr_fun hIs μ) ν; simpa [Matrix.transpose_apply] using this
      unfold gradNormSq4 invBilinForm4
      simp only [toLeg4_symm_apply, Fin.sum_univ_four]
      simp_rw [hsymm_inv 0 1, hsymm_inv 0 2, hsymm_inv 0 3,
               hsymm_inv 1 2, hsymm_inv 1 3, hsymm_inv 2 3]
      ring
    rw [hsum_chr, horth, mul_zero, sub_zero]
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc_ne
    have hprod_pos : 0 < c ^ 2 * ((1 / 2 : ℝ) * a * gradNormSq4 S.g X x) := by positivity
    linarith

/-- Spatial openness of `IsStrictlyTNullConvexAt4 S.g stationaryVec4 f (spacetimePoint4 0 q)` for any
smooth `T`-invariant scalar function `f` on `ℝ × S.Ω₃`. -/
lemma isOpen_strictlyTNullConvex3
    {f : Vec4 → ℝ} (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 S.Ω₃))
    (hf_stat : ∀ q ∈ S.Ω₃, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q)) :
    IsOpen {q ∈ S.Ω₃ | IsStrictlyTNullConvexAt4 S.g stationaryVec4 f (spacetimePoint4 0 q)} := by
  rw [Metric.isOpen_iff]
  intro q₀ ⟨hq₀Ω, hconv₀⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp S.isOpen_Ω₃ q₀ hq₀Ω
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hcb_sub : Metric.closedBall q₀ r₀ ⊆ S.Ω₃ :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁_pos)).trans hr₁_sub
  -- Continuity of `pderiv4 μ f (0, q)`, `pderiv4 μ (pderiv4 ν f) (0, q)`, and `christoffel4` on `S.Ω₃`
  have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) :=
    contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk contDiff_id)
  have hpd_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ f) (stationaryCylinder4 S.Ω₃) := by
    intro μ x hx
    have hfat : ContDiffAt ℝ (⊤ : ℕ∞) f x :=
      hf_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx)
    have hdf_at : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) x := hfat.fderiv_right (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp x
      hdf_at).contDiffWithinAt
  have hpdd_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ (pderiv4 ν f)) (stationaryCylinder4 S.Ω₃) := by
    intro μ ν x hx
    have hfat : ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 ν f) x :=
      (hpd_cd ν).contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx)
    have hdf_at : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (pderiv4 ν f)) x := hfat.fderiv_right (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp x
      hdf_at).contDiffWithinAt
  have hpd0_cont : ∀ μ : Fin 4,
      ContinuousOn (fun q : Vec3 => pderiv4 μ f (spacetimePoint4 0 q)) S.Ω₃ :=
    fun μ => (hpd_cd μ).continuousOn.comp hpt0_cd.continuous.continuousOn
      fun q hq => by simpa [stationaryCylinder4] using hq
  have hpdd0_cont : ∀ μ ν : Fin 4,
      ContinuousOn (fun q : Vec3 => pderiv4 μ (pderiv4 ν f) (spacetimePoint4 0 q)) S.Ω₃ :=
    fun μ ν => (hpdd_cd μ ν).continuousOn.comp hpt0_cd.continuous.continuousOn
      fun q hq => by simpa [stationaryCylinder4] using hq
  have hg0_cont : ∀ μ ν : Fin 4,
      ContinuousOn (fun q : Vec3 => S.g (spacetimePoint4 0 q) μ ν) S.Ω₃ :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).continuousOn.comp hpt0_cd.continuous.continuousOn
      fun q hq => by simpa [stationaryCylinder4] using hq
  have hchr0_cont : ∀ σ μ ν : Fin 4,
      ContinuousOn (fun q : Vec3 => christoffel4 S.g (spacetimePoint4 0 q) σ μ ν) S.Ω₃ := by
    intro σ μ ν
    have hOpen_leg : IsOpen (toLeg4 '' stationaryCylinder4 S.Ω₃) := by
      rw [stationaryCylinder4_image_toLeg4]
      exact TruthMines.DegenerateErgoregionKillingExtension.isOpen_stationaryCylinder4
        (toLeg3.toHomeomorph.isOpenMap _ S.isOpen_Ω₃)
    have hleg :=
      TruthMines.DegenerateErgoregionKillingExtension.contDiffOn_christoffel4
        hOpen_leg
        (toLeg_isSmoothLorentzianMetric4 S.horizon_data.vacuum.isOpen_domain
          S.horizon_data.vacuum.smooth S.horizon_data.vacuum.lorentzian).smooth
        (fun y hy => ((toLeg_isSmoothLorentzianMetric4 S.horizon_data.vacuum.isOpen_domain
          S.horizon_data.vacuum.smooth S.horizon_data.vacuum.lorentzian).lorentzian y hy).det_neg.ne)
        σ μ ν
    have hfn : (fun q : Vec3 => christoffel4 S.g (spacetimePoint4 0 q) σ μ ν) =
        fun q : Vec3 =>
          TruthMines.DegenerateErgoregionKillingExtension.christoffel4
            (toLegMetric4 S.g) (toLeg4 (spacetimePoint4 0 q)) σ μ ν := by
      funext q; exact (leg_christoffel4_eq S.g (spacetimePoint4 0 q) σ μ ν).symm
    rw [hfn]
    exact hleg.continuousOn.comp (toLeg4.continuous.comp hpt0_cd.continuous).continuousOn
      fun q hq => ⟨spacetimePoint4 0 q, by simpa [stationaryCylinder4] using hq, rfl⟩
  let K_prod : Set (Vec3 × Vec4) :=
    Metric.closedBall q₀ r₀ ×ˢ Metric.sphere (0 : Vec4) 1
  have hK_cpt : IsCompact K_prod :=
    (isCompact_closedBall q₀ r₀).prod (isCompact_sphere (0 : Vec4) 1)
  have hp_sub : ∀ p ∈ K_prod, p.1 ∈ S.Ω₃ := fun p hp => hcb_sub hp.1
  have hdir_cont : ContinuousOn
      (fun p : Vec3 × Vec4 => dirDeriv4 f (spacetimePoint4 0 p.1) p.2) K_prod := by
    unfold dirDeriv4
    refine continuousOn_finsetSum _ fun μ _ => ?_
    exact (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn).mul
      ((hpd0_cont μ).comp continuous_fst.continuousOn hp_sub)
  have hquad_cont : ContinuousOn
      (fun p : Vec3 × Vec4 => quadForm4 (S.g (spacetimePoint4 0 p.1)) p.2) K_prod := by
    unfold quadForm4 bilinForm4
    refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => ?_
    exact ((((hg0_cont μ ν).comp continuous_fst.continuousOn hp_sub).mul
      (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn)).mul
      (((EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn))
  have hbilin_cont : ContinuousOn
      (fun p : Vec3 × Vec4 =>
        bilinForm4 (S.g (spacetimePoint4 0 p.1)) (stationaryVec4 (spacetimePoint4 0 p.1)) p.2)
      K_prod := by
    unfold bilinForm4 stationaryVec4
    refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => ?_
    exact ((((hg0_cont μ ν).comp continuous_fst.continuousOn hp_sub).mul
      continuousOn_const).mul
      (((EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn))
  have hhess_cont : ContinuousOn
      (fun p : Vec3 × Vec4 => covHessian4 S.g f (spacetimePoint4 0 p.1) p.2 p.2) K_prod := by
    unfold covHessian4
    refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => ?_
    have h1 := (hpdd0_cont μ ν).comp continuous_fst.continuousOn hp_sub
    have h2 : ContinuousOn (fun p : Vec3 × Vec4 =>
        ∑ σ : Fin 4, christoffel4 S.g (spacetimePoint4 0 p.1) σ μ ν *
          pderiv4 σ f (spacetimePoint4 0 p.1)) K_prod :=
      continuousOn_finsetSum _ fun σ _ =>
        ((hchr0_cont σ μ ν).comp continuous_fst.continuousOn hp_sub).mul
          ((hpd0_cont σ).comp continuous_fst.continuousOn hp_sub)
    exact (((h1.sub h2).mul
      (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn)).mul
      (((EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn))
  let F_bad : Set (Vec3 × Vec4) :=
    {p ∈ K_prod |
      dirDeriv4 f (spacetimePoint4 0 p.1) p.2 = 0 ∧
      quadForm4 (S.g (spacetimePoint4 0 p.1)) p.2 = 0 ∧
      bilinForm4 (S.g (spacetimePoint4 0 p.1)) (stationaryVec4 (spacetimePoint4 0 p.1)) p.2 = 0 ∧
      0 ≤ covHessian4 S.g f (spacetimePoint4 0 p.1) p.2 p.2}
  have hF_cpt : IsCompact F_bad := by
    obtain ⟨C1, hC1, hEq1⟩ := continuousOn_iff_isClosed.mp hdir_cont {0} isClosed_singleton
    obtain ⟨C2, hC2, hEq2⟩ := continuousOn_iff_isClosed.mp hquad_cont {0} isClosed_singleton
    obtain ⟨C3, hC3, hEq3⟩ := continuousOn_iff_isClosed.mp hbilin_cont {0} isClosed_singleton
    obtain ⟨C4, hC4, hEq4⟩ := continuousOn_iff_isClosed.mp hhess_cont (Ici 0) isClosed_Ici
    have hF_eq : F_bad = K_prod ∩ (C1 ∩ (C2 ∩ (C3 ∩ C4))) := by
      ext p
      have m1 : (p ∈ K_prod → (dirDeriv4 f (spacetimePoint4 0 p.1) p.2 = 0 ↔ p ∈ C1)) := by
        intro hpK
        have := Set.ext_iff.mp hEq1 p
        simpa [hpK] using this
      have m2 : (p ∈ K_prod → (quadForm4 (S.g (spacetimePoint4 0 p.1)) p.2 = 0 ↔ p ∈ C2)) := by
        intro hpK
        have := Set.ext_iff.mp hEq2 p
        simpa [hpK] using this
      have m3 : (p ∈ K_prod →
          (bilinForm4 (S.g (spacetimePoint4 0 p.1)) (stationaryVec4 (spacetimePoint4 0 p.1)) p.2 = 0 ↔
            p ∈ C3)) := by
        intro hpK
        have := Set.ext_iff.mp hEq3 p
        simpa [hpK] using this
      have m4 : (p ∈ K_prod →
          (0 ≤ covHessian4 S.g f (spacetimePoint4 0 p.1) p.2 p.2 ↔ p ∈ C4)) := by
        intro hpK
        have := Set.ext_iff.mp hEq4 p
        simpa [hpK] using this
      constructor
      · rintro ⟨hpK, h1, h2, h3, h4⟩
        exact ⟨hpK, (m1 hpK).mp h1, (m2 hpK).mp h2, (m3 hpK).mp h3, (m4 hpK).mp h4⟩
      · rintro ⟨hpK, h1, h2, h3, h4⟩
        exact ⟨hpK, (m1 hpK).mpr h1, (m2 hpK).mpr h2, (m3 hpK).mpr h3, (m4 hpK).mpr h4⟩
    rw [hF_eq]
    exact hK_cpt.inter_right (hC1.inter (hC2.inter (hC3.inter hC4)))
  have hπF_cl : IsClosed (Prod.fst '' F_bad) := (hF_cpt.image continuous_fst).isClosed
  have hq₀_not_πF : q₀ ∉ Prod.fst '' F_bad := by
    rintro ⟨⟨q', u⟩, ⟨⟨_, hu_sph⟩, hd, hq, hb, hh⟩, hfst⟩
    dsimp at hfst; subst hfst
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0] at hu_sph; simp at hu_sph
    exact not_lt_of_ge hh (hconv₀.2.2 u hu_ne hd hq hb)
  obtain ⟨μ₀, hμ₀⟩ := hconv₀.2.1
  have hev_pd : ∀ᶠ q in 𝓝 q₀, pderiv4 μ₀ f (spacetimePoint4 0 q) ≠ 0 :=
    ((hpd0_cont μ₀).continuousAt (S.isOpen_Ω₃.mem_nhds hq₀Ω)).eventually_ne hμ₀
  have hev_notF : ∀ᶠ q in 𝓝 q₀, q ∉ Prod.fst '' F_bad :=
    hπF_cl.isOpen_compl.mem_nhds hq₀_not_πF
  have hev_ball : ∀ᶠ q in 𝓝 q₀, q ∈ Metric.ball q₀ r₀ :=
    Metric.ball_mem_nhds q₀ hr₀_pos
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp (hev_ball.and (hev_pd.and hev_notF))
  refine ⟨δ, hδ_pos, fun q hq_dist => ?_⟩
  obtain ⟨hq_ball, hq_pd, hq_notF⟩ := hδ_sub hq_dist
  have hq_cb : q ∈ Metric.closedBall q₀ r₀ := Metric.ball_subset_closedBall hq_ball
  have hqΩ : q ∈ S.Ω₃ := hcb_sub hq_cb
  refine ⟨hqΩ, ?_, ⟨μ₀, hq_pd⟩, ?_⟩
  · -- `dirDeriv4 f (0, q) (T (0, q)) = pderiv4 0 f (0, q) = 0` from `hf_stat`
    unfold dirDeriv4
    have hb0 : ∀ μ : Fin 4, stationaryVec4 (spacetimePoint4 0 q) μ = if μ = 0 then 1 else 0 := by
      intro μ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply]
    simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      one_mul, zero_mul, add_zero]
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := by
      simpa [stationaryCylinder4] using hqΩ
    have hfd : DifferentiableAt ℝ f (spacetimePoint4 0 q) :=
      ((hf_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx0)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hline : HasDerivAt (fun t : ℝ => spacetimePoint4 t q) (basisVec4 0) 0 := by
      have hfn : (fun t : ℝ => spacetimePoint4 t q) =
          fun t : ℝ => spacetimePoint4 0 q + t • basisVec4 0 := by
        funext t; rw [← stationaryFlow4, stationaryFlow4_spacetimePoint4_e4, zero_add]
      rw [hfn]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add (spacetimePoint4 0 q)
    have hcomp := hfd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    change HasDerivAt (fun t : ℝ => f (spacetimePoint4 t q))
      (pderiv4 0 f (spacetimePoint4 0 q)) 0 at hcomp
    have hconst : HasDerivAt (fun t : ℝ => f (spacetimePoint4 t q)) 0 0 := by
      have hfn : (fun t : ℝ => f (spacetimePoint4 t q)) = fun _ => f (spacetimePoint4 0 q) :=
        funext fun t => hf_stat q hqΩ t
      rw [hfn]; exact hasDerivAt_const 0 _
    exact hcomp.unique hconst
  · intro u hu_ne hd hqu hb
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hnorm_ne : ‖u‖ ≠ 0 := ne_of_gt hnorm_pos
    let w : Vec4 := ‖u‖⁻¹ • u
    have hw_apply : ∀ μ : Fin 4, w μ = ‖u‖⁻¹ * u μ := fun _ => rfl
    have hw_sph : w ∈ Metric.sphere (0 : Vec4) 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hnorm_ne]
    have hdw : dirDeriv4 f (spacetimePoint4 0 q) w = 0 := by
      unfold dirDeriv4 at hd ⊢
      have : (∑ μ : Fin 4, w μ * pderiv4 μ f (spacetimePoint4 0 q)) =
          ‖u‖⁻¹ * ∑ μ : Fin 4, u μ * pderiv4 μ f (spacetimePoint4 0 q) := by
        simp_rw [hw_apply]; simp only [Fin.sum_univ_four]; ring
      rw [this, hd, mul_zero]
    have hqw : quadForm4 (S.g (spacetimePoint4 0 q)) w = 0 := by
      unfold quadForm4 bilinForm4 at hqu ⊢
      have : (∑ μ : Fin 4, ∑ ν : Fin 4, S.g (spacetimePoint4 0 q) μ ν * w μ * w ν) =
          (‖u‖⁻¹) ^ 2 * ∑ μ : Fin 4, ∑ ν : Fin 4, S.g (spacetimePoint4 0 q) μ ν * u μ * u ν := by
        simp_rw [hw_apply]; simp only [Fin.sum_univ_four]; ring
      rw [this, hqu, mul_zero]
    have hbw : bilinForm4 (S.g (spacetimePoint4 0 q))
        (stationaryVec4 (spacetimePoint4 0 q)) w = 0 := by
      unfold bilinForm4 at hb ⊢
      have : (∑ μ : Fin 4, ∑ ν : Fin 4,
          S.g (spacetimePoint4 0 q) μ ν * stationaryVec4 (spacetimePoint4 0 q) μ * w ν) =
          ‖u‖⁻¹ * ∑ μ : Fin 4, ∑ ν : Fin 4,
            S.g (spacetimePoint4 0 q) μ ν * stationaryVec4 (spacetimePoint4 0 q) μ * u ν := by
        simp_rw [hw_apply]; simp only [Fin.sum_univ_four]; ring
      rw [this, hb, mul_zero]
    have hhw_lt : covHessian4 S.g f (spacetimePoint4 0 q) w w < 0 := by
      by_contra hge
      push Not at hge
      exact hq_notF ⟨(q, w), ⟨⟨hq_cb, hw_sph⟩, hdw, hqw, hbw, hge⟩, rfl⟩
    have hscale :
        covHessian4 S.g f (spacetimePoint4 0 q) u u =
          ‖u‖ ^ 2 * covHessian4 S.g f (spacetimePoint4 0 q) w w := by
      have huw : ∀ μ : Fin 4, u μ = ‖u‖ * w μ := by
        intro μ; dsimp [w]; change u μ = ‖u‖ * (‖u‖⁻¹ * u μ); field_simp [hnorm_ne]
      unfold covHessian4
      simp_rw [huw]
      simp only [Fin.sum_univ_four]
      ring
    rw [hscale]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hnorm_pos) hhw_lt

/-- **Uniform Ergosurface Band `T`-Null Convexity (`exists_uniform_strict_T_null_convex_band`)**:
for every open neighborhood `W_col` of `S.horizonSection3 = ∂Q` and any smooth twist potential `Y₃`,
there exists `δ₁ ∈ (0, 1/4]` such that on `{q ∈ S.Q \ W_col | |X(0, q)| ≤ δ₁}`, `-X` and
`-2 X ± Y` are all simultaneously strictly `T`-null convex. -/
theorem exists_uniform_strict_T_null_convex_band
    {W_col : Set Vec3} (hW_open : IsOpen W_col) (hH_sub : S.horizonSection3 ⊆ W_col)
    {Y₃ : Vec3 → ℝ} (hY₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y₃ S.Ω₃)
    (hY_pd : ∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
      pderiv4 μ (fun z => Y₃ (spatialProj4 z)) x = twistOneForm4 S.g stationaryVec4 x μ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 4 ∧
      ∀ q ∈ S.Q \ W_col,
        |killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)| ≤ δ₁ →
        IsStrictlyTNullConvexAt4 S.g stationaryVec4
          (fun z => -killingNorm4 stationaryVec4 S.g z) (spacetimePoint4 0 q) ∧
        IsStrictlyTNullConvexAt4 S.g stationaryVec4
          (fun z => -2 * killingNorm4 stationaryVec4 S.g z + Y₃ (spatialProj4 z))
          (spacetimePoint4 0 q) ∧
        IsStrictlyTNullConvexAt4 S.g stationaryVec4
          (fun z => -2 * killingNorm4 stationaryVec4 S.g z - Y₃ (spatialProj4 z))
          (spacetimePoint4 0 q) := by
  let X := killingNorm4 stationaryVec4 S.g
  let f₀ : Vec4 → ℝ := fun z => -X z
  let f₁ : Vec4 → ℝ := fun z => -2 * X z + Y₃ (spatialProj4 z)
  let f₂ : Vec4 → ℝ := fun z => -2 * X z - Y₃ (spatialProj4 z)
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X (stationaryCylinder4 S.Ω₃) := by
    have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
    rw [hfn]; exact S.horizon_data.vacuum.smooth 0 0
  have hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Y₃ (spatialProj4 z)) (stationaryCylinder4 S.Ω₃) :=
    hY₃_cd.comp contDiff_spatialProj4_e4.contDiffOn fun _ hz => hz
  have hf₀_open : IsOpen {q ∈ S.Ω₃ | IsStrictlyTNullConvexAt4 S.g stationaryVec4 f₀ (spacetimePoint4 0 q)} :=
    S.isOpen_strictlyTNullConvex3 hX_cd.neg
      (fun q hq t => by dsimp [f₀, X]; rw [S.killingNorm_stationary_spacetimePoint4_eq hq t])
  have hf₁_open : IsOpen {q ∈ S.Ω₃ | IsStrictlyTNullConvexAt4 S.g stationaryVec4 f₁ (spacetimePoint4 0 q)} :=
    S.isOpen_strictlyTNullConvex3 ((contDiffOn_const.mul hX_cd).add hY_cd)
      (fun q hq t => by
        dsimp [f₁, X]
        rw [S.killingNorm_stationary_spacetimePoint4_eq hq t,
            spatialProj4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4])
  have hf₂_open : IsOpen {q ∈ S.Ω₃ | IsStrictlyTNullConvexAt4 S.g stationaryVec4 f₂ (spacetimePoint4 0 q)} :=
    S.isOpen_strictlyTNullConvex3 ((contDiffOn_const.mul hX_cd).sub hY_cd)
      (fun q hq t => by
        dsimp [f₂, X]
        rw [S.killingNorm_stationary_spacetimePoint4_eq hq t,
            spatialProj4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4])
  let U_good : Set Vec3 :=
    {q ∈ S.Ω₃ | IsStrictlyTNullConvexAt4 S.g stationaryVec4 f₀ (spacetimePoint4 0 q)} ∩
    ({q ∈ S.Ω₃ | IsStrictlyTNullConvexAt4 S.g stationaryVec4 f₁ (spacetimePoint4 0 q)} ∩
     {q ∈ S.Ω₃ | IsStrictlyTNullConvexAt4 S.g stationaryVec4 f₂ (spacetimePoint4 0 q)})
  have hU_open : IsOpen U_good := hf₀_open.inter (hf₁_open.inter hf₂_open)
  have hergo_sub : ∀ q ∈ S.Q, X (spacetimePoint4 0 q) = 0 → q ∈ U_good := by
    intro q hq h0
    have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq
    have hxE : spacetimePoint4 0 q ∈ S.exteriorDomain := by
      simpa [NontrappingFreeRotatingDegenerateVacuumExterior4.exteriorDomain,
        stationaryCylinder4] using hq
    have h0_c := S.strictlyTNullConvex_on_ergosurface_linear_ernst hY₃_cd hY_pd
      (a := 1) one_pos 0 hxE h0
    have h1_c := S.strictlyTNullConvex_on_ergosurface_linear_ernst hY₃_cd hY_pd
      (a := 2) two_pos 1 hxE h0
    have h2_c := S.strictlyTNullConvex_on_ergosurface_linear_ernst hY₃_cd hY_pd
      (a := 2) two_pos (-1) hxE h0
    refine ⟨⟨hqΩ, ?_⟩, ⟨hqΩ, ?_⟩, ⟨hqΩ, ?_⟩⟩
    · convert h0_c using 1; funext z; dsimp [f₀, X]; ring
    · convert h1_c using 1; funext z; dsimp [f₁, X]; ring
    · convert h2_c using 1; funext z; dsimp [f₂, X]; ring
  have hband_cpt : IsCompact {q ∈ S.Q \ W_col | -(1 / 4 : ℝ) ≤ X (spacetimePoint4 0 q)} :=
    S.isCompact_ergoregionBand3_diff_open hW_open hH_sub le_rfl
  let K_bad : Set Vec3 :=
    {q ∈ S.Q \ W_col | -(1 / 4 : ℝ) ≤ X (spacetimePoint4 0 q)} ∩ U_goodᶜ
  have hK_bad_cpt : IsCompact K_bad := hband_cpt.inter_right hU_open.isClosed_compl
  have hX0_cont : ContinuousOn (fun q : Vec3 => |X (spacetimePoint4 0 q)|) S.Ω₃ := by
    refine continuous_abs.comp_continuousOn ?_
    have hfn : (fun q : Vec3 => X (spacetimePoint4 0 q)) =
        fun q : Vec3 => S.g (spacetimePoint4 0 q) 0 0 :=
      funext fun q => S.killingNorm_stationary_eq_g00 _
    rw [hfn]
    exact (S.horizon_data.vacuum.smooth 0 0).continuousOn.comp
      (continuous_spacetimePoint4_e4.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun q hq => by simpa [stationaryCylinder4] using hq
  by_cases hne : K_bad.Nonempty
  · obtain ⟨q_min, hq_min, hmin⟩ := hK_bad_cpt.exists_isMinOn hne
      (hX0_cont.mono fun q hq => S.Q_sub_Ω₃ hq.1.1.1)
    have hpos_min : 0 < |X (spacetimePoint4 0 q_min)| := by
      refine abs_pos.mpr fun h0 => ?_
      exact hq_min.2 (hergo_sub q_min hq_min.1.1.1 h0)
    let δ₁ : ℝ := min (1 / 4) (|X (spacetimePoint4 0 q_min)| / 2)
    have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (half_pos hpos_min)
    have hδ₁_le : δ₁ ≤ 1 / 4 := min_le_left _ _
    refine ⟨δ₁, hδ₁_pos, hδ₁_le, fun q hq hle => ?_⟩
    have hq_good : q ∈ U_good := by
      by_contra hnot
      have hge_q : -(1 / 4 : ℝ) ≤ X (spacetimePoint4 0 q) := by
        have := (abs_le.mp hle).1; linarith
      have hmin_le : |X (spacetimePoint4 0 q_min)| ≤ |X (spacetimePoint4 0 q)| :=
        hmin ⟨⟨hq, hge_q⟩, hnot⟩
      have hle_half : |X (spacetimePoint4 0 q)| ≤ |X (spacetimePoint4 0 q_min)| / 2 :=
        le_trans hle (min_le_right _ _)
      linarith
    exact ⟨hq_good.1.2, hq_good.2.1.2, hq_good.2.2.2⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 4, by norm_num, le_rfl, fun q hq hle => ?_⟩
    have hq_good : q ∈ U_good := by
      by_contra hnot
      have hge_q : -(1 / 4 : ℝ) ≤ X (spacetimePoint4 0 q) := (abs_le.mp hle).1
      have hmem : q ∈ K_bad := ⟨⟨hq, hge_q⟩, hnot⟩
      rw [hne] at hmem; exact hmem
    exact ⟨hq_good.1.2, hq_good.2.1.2, hq_good.2.2.2⟩

end NontrappingFreeRotatingDegenerateVacuumExterior4


/-! ### 3. Hawking Collar Synthesis, Circularity, and Connected Island-Free Ergoregion -/

lemma spacelike_of_lorentzian_orth_timelike_ci
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hlor : IsLorentzianMatrix4 M)
    {N v : Vec4} (hN : quadForm4 M N < 0)
    (horth : bilinForm4 M N v = 0) (hv : v ≠ 0) :
    0 < quadForm4 M v := by
  rcases hlor.spacelike3_exists with ⟨e₁, e₂, e₃, hsp3⟩
  let E : Matrix (Fin 4) (Fin 4) ℝ := fun μ a =>
    match a with
    | ⟨0, _⟩ => e₁ μ
    | ⟨1, _⟩ => e₂ μ
    | ⟨2, _⟩ => e₃ μ
    | ⟨3, _⟩ => N μ
  have hE_inj : Function.Injective E.mulVec := by
    intro c₁ c₂ hEq
    have h0 : E.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
    let c : Fin 4 → ℝ := c₁ - c₂
    let u_s : Vec4 := c 0 • e₁ + c 1 • e₂ + c 2 • e₃
    have hu_eq : u_s = (-c 3) • N := by
      ext μ
      have hμ := congr_fun h0 μ
      simp only [E, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hμ
      change c 0 * e₁ μ + c 1 * e₂ μ + c 2 * e₃ μ = (-c 3) * N μ
      dsimp [c] at hμ ⊢
      linarith
    have hqu : quadForm4 M u_s = (c 3) ^ 2 * quadForm4 M N := by
      rw [hu_eq]
      unfold quadForm4 bilinForm4
      simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    have hu_nn : 0 ≤ quadForm4 M u_s := by
      by_cases hcz : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0
      · have hus0 : u_s = 0 := by simp [u_s, hcz.1, hcz.2.1, hcz.2.2]
        rw [hus0]; unfold quadForm4 bilinForm4; simp
      · push Not at hcz
        have hor : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
          by_cases h0' : c 0 = 0
          · by_cases h1' : c 1 = 0
            · exact Or.inr (Or.inr (hcz h0' h1'))
            · exact Or.inr (Or.inl h1')
          · exact Or.inl h0'
        exact le_of_lt (hsp3 (c 0) (c 1) (c 2) hor)
    have hc3 : c 3 = 0 := by
      by_contra hc3_ne
      have hneg : (c 3) ^ 2 * quadForm4 M N < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc3_ne) hN
      linarith
    have hus_q0 : quadForm4 M u_s = 0 := by rw [hqu, hc3]; ring
    have hcz : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
      by_contra hnot
      push Not at hnot
      have hor : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
        by_cases h0' : c 0 = 0
        · by_cases h1' : c 1 = 0
          · exact Or.inr (Or.inr (hnot h0' h1'))
          · exact Or.inr (Or.inl h1')
        · exact Or.inl h0'
      linarith [hsp3 (c 0) (c 1) (c 2) hor]
    ext a
    have hca : c a = 0 := by
      fin_cases a
      · exact hcz.1
      · exact hcz.2.1
      · exact hcz.2.2
      · exact hc3
    dsimp [c] at hca
    linarith
  have hE_unit : IsUnit E.det :=
    (Matrix.isUnit_iff_isUnit_det E).mp (Matrix.mulVec_injective_iff_isUnit.mp hE_inj)
  let c : Fin 4 → ℝ := E⁻¹.mulVec (fun μ => v μ)
  have hEc : E.mulVec c = fun μ => v μ := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv E hE_unit, Matrix.one_mulVec]
  let u : Vec4 := c 0 • e₁ + c 1 • e₂ + c 2 • e₃
  have hu_v : u = v - c 3 • N := by
    ext μ
    have hμ := congr_fun hEc μ
    simp only [E, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hμ
    change c 0 * e₁ μ + c 1 * e₂ μ + c 2 * e₃ μ = v μ - c 3 * N μ
    linarith
  have hor : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have hu0 : u = 0 := by simp [u, hnot.1, hnot.2.1, hnot.2.2]
    have hv_eq : v = c 3 • N := by
      ext μ
      have := congr_arg (fun w : Vec4 => w μ) (hu0.symm.trans hu_v)
      change 0 = v μ - c 3 * N μ at this
      change v μ = c 3 * N μ
      linarith
    have hpair : bilinForm4 M N v = c 3 * quadForm4 M N := by
      rw [hv_eq]
      unfold quadForm4 bilinForm4
      simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    rw [horth] at hpair
    have hc3 : c 3 = 0 := by nlinarith [hN, hpair]
    rw [hc3, zero_smul] at hv_eq
    exact hv hv_eq
  have hu_pos : 0 < quadForm4 M u := hsp3 (c 0) (c 1) (c 2) hor
  have hMs : ∀ a b : Fin 4, M b a = M a b := fun a b => by
    have := congr_fun (congr_fun hlor.isSymm a) b
    simpa [Matrix.transpose_apply] using this
  have hexp : quadForm4 M (v - c 3 • N) =
      quadForm4 M v - 2 * c 3 * bilinForm4 M N v + (c 3) ^ 2 * quadForm4 M N := by
    unfold quadForm4 bilinForm4
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    simp_rw [hMs 0 1, hMs 0 2, hMs 0 3, hMs 1 2, hMs 1 3, hMs 2 3]
    ring
  rw [hu_v, hexp, horth, mul_zero, sub_zero] at hu_pos
  have hle : (c 3) ^ 2 * quadForm4 M N ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hN.le
  linarith

lemma skew_eq_zero_of_three_ker_and_indep_ci
    {F V : Matrix (Fin 4) (Fin 4) ℝ}
    (hFs : ∀ a b : Fin 4, F b a = -F a b)
    (hV_inj : Function.Injective V.mulVec)
    (hker0 : ∀ a : Fin 4, ∑ b : Fin 4, F a b * V b 0 = 0)
    (hker1 : ∀ a : Fin 4, ∑ b : Fin 4, F a b * V b 1 = 0)
    (hker2 : ∀ a : Fin 4, ∑ b : Fin 4, F a b * V b 2 = 0) :
    F = 0 := by
  have hV_unit : IsUnit V.det :=
    (Matrix.isUnit_iff_isUnit_det V).mp (Matrix.mulVec_injective_iff_isUnit.mp hV_inj)
  have hVT_unit : IsUnit V.transpose.det := by rwa [Matrix.det_transpose]
  let A : Matrix (Fin 4) (Fin 4) ℝ := V.transpose * F * V
  have hAs : ∀ i j : Fin 4, A j i = -A i j := by
    intro i j
    dsimp [A]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    have hf0 : ∀ a : Fin 4, F a a = 0 := fun a => by linarith [hFs a a]
    simp only [hf0, hFs 0 1, hFs 0 2, hFs 0 3, hFs 1 2, hFs 1 3, hFs 2 3]
    ring
  have hcol : ∀ i : Fin 4, A i 0 = 0 ∧ A i 1 = 0 ∧ A i 2 = 0 := by
    intro i
    have hmul : ∀ j : Fin 4, A i j = ∑ a : Fin 4, V a i * (∑ b : Fin 4, F a b * V b j) := by
      intro j
      dsimp [A]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul 0]; simp [hker0]
    · rw [hmul 1]; simp [hker1]
    · rw [hmul 2]; simp [hker2]
  have hA0 : A = 0 := by
    ext i j
    change A i j = 0
    have h33 : A 3 3 = 0 := by linarith [hAs 3 3]
    fin_cases i <;> fin_cases j
    · exact (hcol 0).1
    · exact (hcol 0).2.1
    · exact (hcol 0).2.2
    · change A 0 3 = 0; rw [hAs 3 0, (hcol 3).1, neg_zero]
    · exact (hcol 1).1
    · exact (hcol 1).2.1
    · exact (hcol 1).2.2
    · change A 1 3 = 0; rw [hAs 3 1, (hcol 3).2.1, neg_zero]
    · exact (hcol 2).1
    · exact (hcol 2).2.1
    · exact (hcol 2).2.2
    · change A 2 3 = 0; rw [hAs 3 2, (hcol 3).2.2, neg_zero]
    · exact (hcol 3).1
    · exact (hcol 3).2.1
    · exact (hcol 3).2.2
    · exact h33
  calc F
      = ((V.transpose)⁻¹ * V.transpose) * F * (V * V⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hVT_unit, Matrix.mul_nonsing_inv _ hV_unit,
              Matrix.one_mul, Matrix.mul_one]
    _ = (V.transpose)⁻¹ * A * V⁻¹ := by dsimp [A]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hA0, Matrix.mul_zero, Matrix.zero_mul]

lemma periodic_exists_deriv_zero_ci
    {φ φ' : ℝ → ℝ}
    (hderiv : ∀ θ : ℝ, HasDerivAt φ (φ' θ) θ)
    (hper : ∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ) :
    ∃ θ_star : ℝ, φ' θ_star = 0 := by
  have hdiff : Differentiable ℝ φ := fun θ => (hderiv θ).differentiableAt
  have hcont : Continuous φ := hdiff.continuous
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hper_int : ∀ (m : ℤ) (r : ℝ), φ (r + (m : ℝ) * (2 * Real.pi)) = φ r := by
    intro m
    induction m using Int.induction_on with
    | zero => intro r; simp
    | succ n ih =>
      intro r
      have hih : φ (r + (n : ℝ) * (2 * Real.pi)) = φ r := by simpa using ih r
      push_cast
      rw [show r + ((n : ℝ) + 1) * (2 * Real.pi) =
          (r + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
        hper, hih]
    | pred n ih =>
      intro r
      have hih : φ (r + -(n : ℝ) * (2 * Real.pi)) = φ r := by simpa using ih r
      push_cast
      have h1 := hper (r + (-(n : ℝ) - 1) * (2 * Real.pi))
      rw [show (r + (-(n : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
          r + -(n : ℝ) * (2 * Real.pi) by ring] at h1
      rw [← h1, hih]
  obtain ⟨θ_max, _hθ_mem, hmax_icc⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, h2pi_pos.le⟩ hcont.continuousOn
  have hglobal : ∀ θ : ℝ, φ θ ≤ φ θ_max := by
    intro θ
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let r : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hr_mem : r ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
        dsimp [r]; linarith
      · have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        dsimp [r]; linarith
    have hθ_eq : θ = r + (k : ℝ) * (2 * Real.pi) := by dsimp [r]; ring
    rw [hθ_eq, hper_int k r]
    exact hmax_icc hr_mem
  have hloc : IsLocalMax φ θ_max := Filter.Eventually.of_forall hglobal
  exact ⟨θ_max, hloc.hasDerivAt_eq_zero (hderiv θ_max)⟩

lemma isConnected_unitSphere2_ci : IsConnected unitSphere2 := by
  have himg : unitSphere2 =
      (fun p : ℝ × ℝ => sphereChart2 p.1 p.2) ''
        (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    ext q
    constructor
    · intro hq
      rcases sphereChart2_surj_on_unitSphere2 hq with ⟨y, hy, φ, hφ, hEq⟩
      exact ⟨(y, φ), ⟨hy, hφ⟩, hEq⟩
    · rintro ⟨⟨y, φ⟩, ⟨hy, _⟩, rfl⟩
      exact sphereChart2_mem_unitSphere2 hy φ
  have hcont : Continuous (fun p : ℝ × ℝ => sphereChart2 p.1 p.2) :=
    continuous_mkVec3_of_coords
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
        (Real.continuous_cos.comp continuous_snd))
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
        (Real.continuous_sin.comp continuous_snd))
      continuous_fst
  rw [himg]
  exact ((isConnected_Icc (by norm_num)).prod (isConnected_Icc Real.two_pi_pos.le)).image _
    hcont.continuousOn

lemma boostedGncInv11_orbitArea_identity_ci
    {r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂ : ℝ}
    (hΓ : Γ ≠ 0) (hΔ : g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0) :
    g₂₂ * Γ ^ 2 * (g₁₁ * g₂₂ - g₁₂ ^ 2) *
        (boostedGncInvMat4 r Γ F h₁ h₂ g₁₁ g₁₂ g₂₂) 1 1 =
      (g₂₂ * (r * h₁) - g₁₂ * (r * h₂)) ^ 2 +
        (g₁₁ * g₂₂ - g₁₂ ^ 2) * ((r * h₂) ^ 2 - (r ^ 2 * F) * g₂₂) := by
  have hΔ' : g₂₂ * g₁₁ - g₁₂ ^ 2 ≠ 0 := by intro h; apply hΔ; linarith
  unfold boostedGncInvMat4
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp [hΓ, hΔ, hΔ']
  ring

lemma hasDerivAt_flow_of_effectivePeriodic_ci
    {g : Sym2Field4} {T Z : VecField4} {ΦT ΦZ : ℝ → Vec4 → Vec4}
    {U H : Set Vec4}
    (hFlow : IsEffectivePeriodicKillingFlow4 g T ΦT Z ΦZ U H)
    {x : Vec4} (hx : x ∈ U) (θ : ℝ) (σ : Fin 4) :
    HasDerivAt (fun τ : ℝ => ΦZ τ x σ) (Z (ΦZ θ x) σ) θ := by
  have hxθ : ΦZ θ x ∈ U := hFlow.flow_mapsTo θ hx
  have hsub : HasDerivAt (fun τ : ℝ => τ - θ) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const θ
  have hcomp :=
    HasDerivAt.scomp_of_eq θ (hFlow.flow_generator (ΦZ θ x) hxθ σ) hsub (sub_self θ).symm
  have hfn : ((fun s : ℝ => ΦZ s (ΦZ θ x) σ) ∘ fun τ : ℝ => τ - θ) =
      fun τ : ℝ => ΦZ τ x σ := by
    funext τ
    change ΦZ (τ - θ) (ΦZ θ x) σ = ΦZ τ x σ
    rw [← hFlow.flow_add (τ - θ) θ x hx, sub_add_cancel]
  rw [hfn, one_smul] at hcomp
  exact hcomp

namespace NontrappingFreeRotatingDegenerateVacuumExterior4

variable (S : NontrappingFreeRotatingDegenerateVacuumExterior4)

/-- Any effective `2π`-periodic Killing flow `(Z, ΦZ)` on `stationaryCylinder4 W` (`W ⊆ S.Ω₃`)
preserving `S.horizonCylinder` automatically preserves `stationaryCylinder4 W ∩ S.exteriorDomain`. -/
lemma periodic_flow_preserves_exterior
    {W : Set Vec3} (hW_sub : W ⊆ S.Ω₃)
    {Z : VecField4} {ΦZ : ℝ → Vec4 → Vec4}
    (hFlow : IsEffectivePeriodicKillingFlow4
      S.g stationaryVec4 stationaryFlow4 Z ΦZ
      (stationaryCylinder4 W) S.horizonCylinder)
    {x₀ : Vec4} (hx₀ : x₀ ∈ stationaryCylinder4 W ∩ S.exteriorDomain) (θ : ℝ) :
    ΦZ θ x₀ ∈ stationaryCylinder4 W ∩ S.exteriorDomain := by
  have hx₀W : x₀ ∈ stationaryCylinder4 W := hx₀.1
  have hx₀E : x₀ ∈ S.exteriorDomain := hx₀.2
  refine ⟨hFlow.flow_mapsTo θ hx₀W, ?_⟩
  have horbit_cont : Continuous (fun τ : ℝ => ΦZ τ x₀) := by
    have hfn : (fun τ : ℝ => ΦZ τ x₀) =
        fun τ : ℝ => toLeg4.symm (fun σ : Fin 4 => ΦZ τ x₀ σ) := by
      funext τ; ext σ; rfl
    rw [hfn]
    exact toLeg4.symm.continuous.comp
      (continuous_pi fun σ =>
        Differentiable.continuous
          (fun τ => (hasDerivAt_flow_of_effectivePeriodic_ci hFlow hx₀W τ σ).differentiableAt))
  have hsp_Ω : ∀ τ : ℝ, spatialProj4 (ΦZ τ x₀) ∈ S.Ω₃ :=
    fun τ => hW_sub (hFlow.flow_mapsTo τ hx₀W)
  let ρ : ℝ → ℝ := fun τ => ‖S.Ψ₃_inv (spatialProj4 (ΦZ τ x₀))‖
  have hρ_cont : Continuous ρ :=
    continuous_norm.comp
      (S.Ψ₃_inv_smooth.continuousOn.comp_continuous
        (continuous_spatialProj4_e4.comp horbit_cont) hsp_Ω)
  have hρ0 : (1 : ℝ) < ρ 0 := by
    dsimp [ρ]
    rw [hFlow.flow_zero x₀ hx₀W]
    exact ((S.mem_Q_iff (spatialProj4 x₀)).mp hx₀E).2
  have hρ_ne1 : ∀ τ : ℝ, ρ τ ≠ 1 := by
    intro τ h1
    have hmemH_sp : spatialProj4 (ΦZ τ x₀) ∈ S.horizonSection3 :=
      (S.mem_horizonSection3_iff _).mpr ⟨hsp_Ω τ, h1⟩
    have hmemH : ΦZ τ x₀ ∈ S.horizonCylinder := hmemH_sp
    have hback : ΦZ (-τ) (ΦZ τ x₀) ∈ S.horizonCylinder := hFlow.horizon_mapsTo (-τ) hmemH
    rw [← hFlow.flow_add (-τ) τ x₀ hx₀W, neg_add_cancel, hFlow.flow_zero x₀ hx₀W] at hback
    have h0_eq1 : ‖S.Ψ₃_inv (spatialProj4 x₀)‖ = 1 :=
      ((S.mem_horizonSection3_iff (spatialProj4 x₀)).mp hback).2
    have h0_gt1 : (1 : ℝ) < ‖S.Ψ₃_inv (spatialProj4 x₀)‖ :=
      ((S.mem_Q_iff (spatialProj4 x₀)).mp hx₀E).2
    linarith
  have hgt1 : (1 : ℝ) < ρ θ := by
    by_contra hle
    push Not at hle
    have hlt1 : ρ θ < 1 := lt_of_le_of_ne hle (hρ_ne1 θ)
    have hconn : IsPreconnected (ρ '' Set.uIcc 0 θ) :=
      isPreconnected_uIcc.image ρ hρ_cont.continuousOn
    have h0_mem : ρ 0 ∈ ρ '' Set.uIcc 0 θ := ⟨0, Set.left_mem_uIcc, rfl⟩
    have hθ_mem : ρ θ ∈ ρ '' Set.uIcc 0 θ := ⟨θ, Set.right_mem_uIcc, rfl⟩
    have h1_mem : (1 : ℝ) ∈ ρ '' Set.uIcc 0 θ :=
      hconn.Icc_subset hθ_mem h0_mem ⟨le_of_lt hlt1, le_of_lt hρ0⟩
    rcases h1_mem with ⟨τ_star, _, hEq1⟩
    exact hρ_ne1 τ_star hEq1
  exact (S.mem_Q_iff (spatialProj4 (ΦZ θ x₀))).mpr ⟨hsp_Ω θ, hgt1⟩

/-- **Temporal-Function Rolle Off-Axis Spacelikeness**:
for any effective `2π`-periodic Killing flow `(Z, ΦZ)` on `stationaryCylinder4 W` (`W ⊆ S.Ω₃`)
preserving `S.horizonCylinder`, `Z` is strictly spacelike (`0 < g(Z, Z)`) at every exterior point
where `Z ≠ 0`. -/
theorem periodic_killing_spacelike_on_exterior_of_ne_zero
    {W : Set Vec3} (hW_sub : W ⊆ S.Ω₃)
    {Z : VecField4} {ΦZ : ℝ → Vec4 → Vec4}
    (hFlow : IsEffectivePeriodicKillingFlow4
      S.g stationaryVec4 stationaryFlow4 Z ΦZ
      (stationaryCylinder4 W) S.horizonCylinder)
    {x₀ : Vec4} (hx₀ : x₀ ∈ stationaryCylinder4 W ∩ S.exteriorDomain)
    (hZ_ne : Z x₀ ≠ 0) :
    0 < killingNorm4 Z S.g x₀ := by
  have hx₀W : x₀ ∈ stationaryCylinder4 W := hx₀.1
  have horb : ∀ θ : ℝ, ΦZ θ x₀ ∈ stationaryCylinder4 W ∩ S.exteriorDomain :=
    S.periodic_flow_preserves_exterior hW_sub hFlow hx₀
  let φ : ℝ → ℝ := fun θ => S.ϑ (ΦZ θ x₀)
  let φ' : ℝ → ℝ := fun θ => dirDeriv4 S.ϑ (ΦZ θ x₀) (Z (ΦZ θ x₀))
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ (φ' θ) θ := by
    intro θ
    have hxθE : ΦZ θ x₀ ∈ S.exteriorDomain := (horb θ).2
    have hϑ_diff : DifferentiableAt ℝ S.ϑ (ΦZ θ x₀) :=
      ((S.ϑ_smooth.contDiffAt (S.isOpen_exteriorDomain.mem_nhds hxθE)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hγ : HasDerivAt (fun τ : ℝ => ΦZ τ x₀) (Z (ΦZ θ x₀)) θ := by
      have hsum : HasDerivAt
          (fun τ : ℝ => ∑ σ : Fin 4, (ΦZ τ x₀ σ) • basisVec4 σ)
          (∑ σ : Fin 4, (Z (ΦZ θ x₀) σ) • basisVec4 σ) θ :=
        HasDerivAt.fun_sum fun σ _ =>
          (hasDerivAt_flow_of_effectivePeriodic_ci hFlow hx₀W θ σ).smul_const (basisVec4 σ)
      have hb : ∀ v : Vec4, (∑ σ : Fin 4, (v σ) • basisVec4 σ) = v := by
        intro v; ext μ
        have hbm : ∀ σ : Fin 4, (basisVec4 σ : Vec4) μ = if σ = μ then 1 else 0 := by
          intro σ; change (Pi.single σ (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply, eq_comm]
        simp [hbm]
      simpa [hb] using hsum
    have hcomp := hϑ_diff.hasFDerivAt.comp_hasDerivAt θ hγ
    have hfderiv_eq : fderiv ℝ S.ϑ (ΦZ θ x₀) (Z (ΦZ θ x₀)) = φ' θ := by
      have hv : Z (ΦZ θ x₀) = ∑ σ : Fin 4, (Z (ΦZ θ x₀) σ) • basisVec4 σ := by
        ext μ
        have hbm : ∀ σ : Fin 4, (basisVec4 σ : Vec4) μ = if σ = μ then 1 else 0 := by
          intro σ; change (Pi.single σ (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply, eq_comm]
        simp [hbm]
      conv_lhs => rw [hv]
      rw [map_sum]
      unfold φ' dirDeriv4 pderiv4
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_smul, smul_eq_mul]
    rwa [hfderiv_eq] at hcomp
  have hφ_per : ∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ := by
    intro θ
    dsimp [φ]
    rw [hFlow.flow_add θ (2 * Real.pi) x₀ hx₀W, hFlow.flow_period_two_pi x₀ hx₀W]
  obtain ⟨θ_star, hφ'_zero⟩ := periodic_exists_deriv_zero_ci hφ_deriv hφ_per
  let x_star : Vec4 := ΦZ θ_star x₀
  have hx_starW : x_star ∈ stationaryCylinder4 W := (horb θ_star).1
  have hx_starE : x_star ∈ S.exteriorDomain := (horb θ_star).2
  have hx_starΩ : x_star ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hx_starE
  -- Differentiate `τ ↦ ΦZ θ_star (ΦZ τ x₀) = ΦZ (θ_star + τ) x₀` at `τ = 0` to relate `Z x₀` and `Z x_star`
  have hOpenP : IsOpen ((Set.univ : Set ℝ) ×ˢ stationaryCylinder4 W) :=
    isOpen_univ.prod hFlow.isOpen_domain
  have hΦ_diff : ∀ (α : ℝ) {z : Vec4}, z ∈ stationaryCylinder4 W → DifferentiableAt ℝ (ΦZ α) z :=
    fun α {z} hz =>
      (((hFlow.smooth_flow_Z.contDiffAt (hOpenP.mem_nhds ⟨trivial, hz⟩)).of_le
        (by simp)).differentiableAt one_ne_zero).comp z
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) α z).differentiableAt
  have hfderiv_Z : fderiv ℝ (ΦZ θ_star) x₀ (Z x₀) = Z x_star := by
    have h0_eq : ΦZ 0 x₀ = x₀ := hFlow.flow_zero x₀ hx₀W
    have hγ0 : HasDerivAt (fun τ : ℝ => ΦZ τ x₀) (Z x₀) 0 := by
      simpa [h0_eq] using
        (by
          have hsum : HasDerivAt
              (fun τ : ℝ => ∑ σ : Fin 4, (ΦZ τ x₀ σ) • basisVec4 σ)
              (∑ σ : Fin 4, (Z (ΦZ 0 x₀) σ) • basisVec4 σ) 0 :=
            HasDerivAt.fun_sum fun σ _ =>
              (hasDerivAt_flow_of_effectivePeriodic_ci hFlow hx₀W 0 σ).smul_const (basisVec4 σ)
          have hb : ∀ v : Vec4, (∑ σ : Fin 4, (v σ) • basisVec4 σ) = v := by
            intro v; ext μ
            have hbm : ∀ σ : Fin 4, (basisVec4 σ : Vec4) μ = if σ = μ then 1 else 0 := by
              intro σ; change (Pi.single σ (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply, eq_comm]
            simp [hbm]
          simpa [hb] using hsum : HasDerivAt (fun τ : ℝ => ΦZ τ x₀) (Z (ΦZ 0 x₀)) 0)
    have hAt : HasFDerivAt (ΦZ θ_star) (fderiv ℝ (ΦZ θ_star) x₀) (ΦZ 0 x₀) := by
      rw [h0_eq]; exact (hΦ_diff θ_star hx₀W).hasFDerivAt
    have hcomp1 := hAt.comp_hasDerivAt (0 : ℝ) hγ0
    have hfn : ((ΦZ θ_star) ∘ fun τ : ℝ => ΦZ τ x₀) = fun τ : ℝ => ΦZ (θ_star + τ) x₀ := by
      funext τ
      change ΦZ θ_star (ΦZ τ x₀) = ΦZ (θ_star + τ) x₀
      exact (hFlow.flow_add θ_star τ x₀ hx₀W).symm
    rw [hfn] at hcomp1
    have hγ_star : HasDerivAt (fun τ : ℝ => ΦZ (θ_star + τ) x₀) (Z x_star) 0 := by
      have hsum : HasDerivAt
          (fun τ : ℝ => ∑ σ : Fin 4, (ΦZ (θ_star + τ) x₀ σ) • basisVec4 σ)
          (∑ σ : Fin 4, (Z x_star σ) • basisVec4 σ) 0 := by
        refine HasDerivAt.fun_sum fun σ _ => ?_
        have hd1 : HasDerivAt (fun u : ℝ => ΦZ u x₀ σ) (Z x_star σ) (θ_star + 0) := by
          rw [add_zero]
          exact hasDerivAt_flow_of_effectivePeriodic_ci hFlow hx₀W θ_star σ
        have hadd0 : HasDerivAt (fun τ : ℝ => θ_star + τ) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add θ_star
        have hc := hd1.comp (0 : ℝ) hadd0
        rw [mul_one] at hc
        exact hc.smul_const (basisVec4 σ)
      have hb : ∀ v : Vec4, (∑ σ : Fin 4, (v σ) • basisVec4 σ) = v := by
        intro v; ext μ
        have hbm : ∀ σ : Fin 4, (basisVec4 σ : Vec4) μ = if σ = μ then 1 else 0 := by
          intro σ; change (Pi.single σ (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply, eq_comm]
        simp [hbm]
      simpa [hb] using hsum
    exact hcomp1.unique hγ_star
  -- `fderiv (ΦZ θ_star) x₀` is a linear metric isometry between `g x₀` and `g x_star`
  have hjac_mul : ∀ σ : Fin 4,
      (fderiv ℝ (ΦZ θ_star) x₀ (Z x₀)) σ =
        ∑ μ : Fin 4, jacobianMat4 (ΦZ θ_star) x₀ σ μ * Z x₀ μ := by
    intro σ
    have hv : Z x₀ = ∑ μ : Fin 4, (Z x₀ μ) • basisVec4 μ := by
      ext ν
      have hbm : ∀ μ : Fin 4, (basisVec4 μ : Vec4) ν = if μ = ν then 1 else 0 := by
        intro μ; change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply, eq_comm]
      simp [hbm]
    have hproj : ContinuousLinearMap.comp (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ)
        (fderiv ℝ (ΦZ θ_star) x₀) =
        fderiv ℝ (fun z => ΦZ θ_star z σ) x₀ := by
      have hd := (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp x₀
        (hΦ_diff θ_star hx₀W).hasFDerivAt
      exact hd.fderiv.symm
    change (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ) (fderiv ℝ (ΦZ θ_star) x₀ (Z x₀)) = _
    rw [← ContinuousLinearMap.comp_apply, hproj]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have hnorm_eq : killingNorm4 Z S.g x₀ = killingNorm4 Z S.g x_star := by
    have hiso := hFlow.flow_isometry θ_star x₀ hx₀W
    unfold killingNorm4 quadForm4 bilinForm4
    rw [← hiso]
    unfold pullbackSym2_4
    have hZ_star_coord : ∀ α : Fin 4,
        Z x_star α = ∑ μ : Fin 4, jacobianMat4 (ΦZ θ_star) x₀ α μ * Z x₀ μ := by
      intro α; rw [← hfderiv_Z, hjac_mul α]
    simp_rw [hZ_star_coord]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  have hZ_star_ne : Z x_star ≠ 0 := by
    intro h0
    have hiso := hFlow.flow_isometry θ_star x₀ hx₀W
    have hdet_ne : (S.g x₀).det ≠ 0 :=
      (S.horizon_data.vacuum.lorentzian x₀ (hW_sub hx₀W)).det_neg.ne
    have hJ_det_ne : (jacobianMat4 (ΦZ θ_star) x₀).det ≠ 0 := by
      intro hJ0
      have hd := congr_arg Matrix.det hiso
      rw [ pullbackSym2_4, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
           hJ0, zero_mul, zero_mul ] at hd
      exact hdet_ne hd.symm
    have hJ_inj : Function.Injective (jacobianMat4 (ΦZ θ_star) x₀).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hJ_det_ne))
    have hmul0 : (jacobianMat4 (ΦZ θ_star) x₀).mulVec (fun μ => Z x₀ μ) = 0 := by
      ext σ
      change (∑ μ : Fin 4, jacobianMat4 (ΦZ θ_star) x₀ σ μ * Z x₀ μ) = 0
      rw [← hjac_mul σ, hfderiv_Z, h0]
      rfl
    have hfun0 : (fun μ => Z x₀ μ) = 0 := hJ_inj (by rw [hmul0, Matrix.mulVec_zero])
    apply hZ_ne
    ext μ
    exact congr_fun hfun0 μ
  -- Apply Lorentzian timelike-orthogonal spacelikeness at `x_star` with `N = lorentzGrad4 S.g S.ϑ x_star`
  have hlor := S.horizon_data.vacuum.lorentzian x_star hx_starΩ
  have hu : IsUnit (S.g x_star).det := isUnit_iff_ne_zero.mpr hlor.det_neg.ne
  have hmul : S.g x_star * (S.g x_star)⁻¹ = 1 := Matrix.mul_nonsing_inv (S.g x_star) hu
  have hmul_entry : ∀ a b : Fin 4,
      (∑ μ : Fin 4, S.g x_star a μ * (S.g x_star)⁻¹ μ b) = if a = b then 1 else 0 := by
    intro a b
    have := congr_fun (congr_fun hmul a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  let N : Vec4 := lorentzGrad4 S.g S.ϑ x_star
  have hN_apply : ∀ α : Fin 4, N α = ∑ ρ : Fin 4, (S.g x_star)⁻¹ α ρ * pderiv4 ρ S.ϑ x_star :=
    fun _ => rfl
  have hNN : quadForm4 (S.g x_star) N = gradNormSq4 S.g S.ϑ x_star := by
    unfold quadForm4 bilinForm4 gradNormSq4
    have hinv_symm : ∀ a b : Fin 4, (S.g x_star)⁻¹ b a = (S.g x_star)⁻¹ a b := fun a b => by
      have hIs : (S.g x_star)⁻¹.IsSymm := by
        change (S.g x_star)⁻¹ᵀ = (S.g x_star)⁻¹
        rw [Matrix.transpose_nonsing_inv, hlor.isSymm]
      have := congr_fun (congr_fun hIs a) b
      simpa [Matrix.transpose_apply] using this
    simp_rw [hN_apply]
    have h2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          S.g x_star μ ν *
            (∑ ρ : Fin 4, (S.g x_star)⁻¹ μ ρ * pderiv4 ρ S.ϑ x_star) *
            (∑ τ : Fin 4, (S.g x_star)⁻¹ ν τ * pderiv4 τ S.ϑ x_star)) =
        ∑ ρ : Fin 4, ∑ τ : Fin 4,
          (∑ μ : Fin 4, (S.g x_star)⁻¹ ρ μ * (∑ ν : Fin 4, S.g x_star μ ν * (S.g x_star)⁻¹ ν τ)) *
            pderiv4 ρ S.ϑ x_star * pderiv4 τ S.ϑ x_star := by
      simp only [Fin.sum_univ_four]
      simp_rw [hinv_symm 0 1, hinv_symm 0 2, hinv_symm 0 3,
               hinv_symm 1 2, hinv_symm 1 3, hinv_symm 2 3]
      ring
    rw [h2]
    simp_rw [hmul_entry]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hNZ : bilinForm4 (S.g x_star) N (Z x_star) = dirDeriv4 S.ϑ x_star (Z x_star) := by
    unfold bilinForm4 dirDeriv4
    have hgs : ∀ a b : Fin 4, S.g x_star b a = S.g x_star a b := fun a b => by
      have := congr_fun (congr_fun hlor.isSymm a) b
      simpa [Matrix.transpose_apply] using this
    simp_rw [hN_apply]
    have h1 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          S.g x_star μ ν *
            (∑ ρ : Fin 4, (S.g x_star)⁻¹ μ ρ * pderiv4 ρ S.ϑ x_star) * Z x_star ν) =
        ∑ ρ : Fin 4, ∑ ν : Fin 4,
          (∑ μ : Fin 4, S.g x_star ν μ * (S.g x_star)⁻¹ μ ρ) *
            pderiv4 ρ S.ϑ x_star * Z x_star ν := by
      simp only [Fin.sum_univ_four]
      simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
      ring
    rw [h1]
    simp_rw [hmul_entry]
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hN_neg : quadForm4 (S.g x_star) N < 0 := by
    rw [hNN]; exact S.ϑ_timelike_gradient x_star hx_starE
  have hNZ_zero : bilinForm4 (S.g x_star) N (Z x_star) = 0 := by
    rw [hNZ]; exact hφ'_zero
  rw [hnorm_eq]
  exact spacelike_of_lorentzian_orth_timelike_ci hlor hN_neg hNZ_zero hZ_star_ne

/-- **Papapetrou–Carter Circularity Propagation from an Axis Zero**:
on any connected open cylinder `stationaryCylinder4 W` (`W ⊆ S.Ω₃`) carrying a smooth Killing
field `Z` commuting with `T` that vanishes at at least one point `x_ax`, both Papapetrou 4-forms
`T♭ ∧ Z♭ ∧ dT♭` and `T♭ ∧ Z♭ ∧ dZ♭` and the twist contraction `∑_σ Z^σ ω^T_σ` vanish identically. -/
theorem circularity_of_connected_axis_zero
    {W : Set Vec3} (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_sub : W ⊆ S.Ω₃)
    {Z : VecField4}
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z (stationaryCylinder4 W))
    (hZ_kill : IsKillingField4 Z S.g (stationaryCylinder4 W))
    (hcomm : ∀ x ∈ stationaryCylinder4 W, lieBracket4 stationaryVec4 Z x = 0)
    {x_ax : Vec4} (hx_ax : x_ax ∈ stationaryCylinder4 W) (hZ_ax : Z x_ax = 0) :
    SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g (stationaryCylinder4 W) ∧
    (∀ x ∈ stationaryCylinder4 W,
      ∑ σ : Fin 4, Z x σ * twistOneForm4 S.g stationaryVec4 x σ = 0) := by
  let U : Set Vec4 := stationaryCylinder4 W
  have hU_open : IsOpen U := isOpen_stationaryCylinder4_e4 hW_open
  have hU_conn : IsConnected U := isConnected_stationaryCylinder4_e4 hW_conn
  have hU_sub : U ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => hW_sub hx
  have hvac_U : SatisfiesEinsteinVacuum4 S.g U :=
    { isOpen_domain := hU_open
      smooth := fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hU_sub
      lorentzian := fun x hx => S.horizon_data.vacuum.lorentzian x (hU_sub hx)
      ricci_zero := fun x hx => S.horizon_data.vacuum.ricci_zero x (hU_sub hx) }
  have hT_sm_U : ContDiffOn ℝ (⊤ : ℕ∞) stationaryVec4 U := contDiffOn_const
  have hT_kill_U : IsKillingField4 stationaryVec4 S.g U :=
    fun x hx => S.horizon_data.killing_T x (hU_sub hx)
  have hcomm_ZT : ∀ x ∈ U, lieBracket4 Z stationaryVec4 x = 0 := by
    intro x hx
    ext σ
    have h0 := congr_arg (fun v : Vec4 => v σ) (hcomm x hx)
    unfold lieBracket4 at h0 ⊢
    change (∑ μ : Fin 4, (Z x μ * pderiv4 μ (fun z => stationaryVec4 z σ) x -
      stationaryVec4 x μ * pderiv4 μ (fun z => Z z σ) x)) = 0
    change (∑ μ : Fin 4, (stationaryVec4 x μ * pderiv4 μ (fun z => Z z σ) x -
      Z x μ * pderiv4 μ (fun z => stationaryVec4 z σ) x)) = 0 at h0
    simp only [Fin.sum_univ_four] at h0 ⊢
    linarith
  have hZωT : ∀ x ∈ U,
      (∑ σ : Fin 4, Z x σ * twistOneForm4 S.g stationaryVec4 x σ) = 0 := by
    intro x hx
    rw [twist_contraction_const_of_commuting_killing_vacuum_e4
      hvac_U hU_conn.isPreconnected hT_sm_U hT_kill_U hZ_sm hZ_kill hcomm_ZT hx_ax hx]
    simp [hZ_ax]
  have hTωZ_ax : (∑ σ : Fin 4, stationaryVec4 x_ax σ * twistOneForm4 S.g Z x_ax σ) = 0 := by
    have hlor_ax := hvac_U.lorentzian x_ax hx_ax
    have hp_ax := (papapetrouFourForm4_eq_twist_contractions_e4
      (T := stationaryVec4) (Z := Z) hlor_ax).2
    have hp0 : papapetrouFourForm4 stationaryVec4 Z Z S.g x_ax = 0 := by
      unfold papapetrouFourForm4 covectorLower4
      simp [hZ_ax]
    rw [hp0] at hp_ax
    have hsdet_pos : 0 < Real.sqrt (-(S.g x_ax).det) :=
      Real.sqrt_pos.mpr (neg_pos.mpr hlor_ax.det_neg)
    nlinarith
  have hTωZ : ∀ x ∈ U,
      (∑ σ : Fin 4, stationaryVec4 x σ * twistOneForm4 S.g Z x σ) = 0 := by
    intro x hx
    rw [twist_contraction_const_of_commuting_killing_vacuum_e4
      hvac_U hU_conn.isPreconnected hZ_sm hZ_kill hT_sm_U hT_kill_U hcomm hx_ax hx]
    exact hTωZ_ax
  refine ⟨fun x hx => ?_, hZωT⟩
  have hlor := hvac_U.lorentzian x hx
  obtain ⟨h1, h2⟩ := papapetrouFourForm4_eq_twist_contractions_e4
    (T := stationaryVec4) (Z := Z) hlor
  rw [h1, h2, hZωT x hx, hTωZ x hx, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- **Alexakis Lemma 3.11 — Nonvanishing `Z` and Strict Orbit-Area Positivity on `{X = 0} ∩ E`**:
for any connected open cylinder `stationaryCylinder4 W` (`W ⊆ S.Ω₃`) carrying an effective
`2π`-periodic Killing flow `(Z, ΦZ)` preserving `S.horizonCylinder` and vanishing at at least one
axis point `x_ax ∈ stationaryCylinder4 W`, at every exterior ergosurface point
`x ∈ stationaryCylinder4 W ∩ S.exteriorDomain` with `g_x(T, T) = 0`:
`Z(x) ≠ 0`, `0 < g_x(Z, Z)`, and `0 < W[T, Z](x) = g_x(T, Z)²`. -/
theorem ergosurface_orbit_area_pos_of_periodic_flow
    {W : Set Vec3} (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_sub : W ⊆ S.Ω₃)
    {Z : VecField4} {ΦZ : ℝ → Vec4 → Vec4}
    (hFlow : IsEffectivePeriodicKillingFlow4
      S.g stationaryVec4 stationaryFlow4 Z ΦZ
      (stationaryCylinder4 W) S.horizonCylinder)
    {x_ax : Vec4} (hx_ax : x_ax ∈ stationaryCylinder4 W) (hZ_ax : Z x_ax = 0)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 W ∩ S.exteriorDomain)
    (hX0 : killingNorm4 stationaryVec4 S.g x = 0) :
    Z x ≠ 0 ∧
    0 < killingNorm4 Z S.g x ∧
    orbitAreaInvariant4 stationaryVec4 Z S.g x =
      (bilinForm4 (S.g x) (stationaryVec4 x) (Z x)) ^ 2 ∧
    0 < orbitAreaInvariant4 stationaryVec4 Z S.g x := by
  let U : Set Vec4 := stationaryCylinder4 W
  let X : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  have hU_open : IsOpen U := isOpen_stationaryCylinder4_e4 hW_open
  have hU_conn : IsConnected U := isConnected_stationaryCylinder4_e4 hW_conn
  have hU_sub : U ⊆ stationaryCylinder4 S.Ω₃ := fun _ hz => hW_sub hz
  have hxW : x ∈ U := hx.1
  have hxE : x ∈ S.exteriorDomain := hx.2
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hxE
  have hlor := S.horizon_data.vacuum.lorentzian x hxΩ
  have hu_det : IsUnit (S.g x).det := isUnit_iff_ne_zero.mpr hlor.det_neg.ne
  have hmul : S.g x * (S.g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (S.g x) hu_det
  have hmul_entry : ∀ a b : Fin 4,
      (∑ μ : Fin 4, S.g x a μ * (S.g x)⁻¹ μ b) = if a = b then 1 else 0 := by
    intro a b
    have := congr_fun (congr_fun hmul a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hgs : ∀ a b : Fin 4, S.g x b a = S.g x a b := fun a b => by
    have := congr_fun (congr_fun hlor.isSymm a) b
    simpa [Matrix.transpose_apply] using this
  have hginvs : ∀ a b : Fin 4, (S.g x)⁻¹ b a = (S.g x)⁻¹ a b := fun a b => by
    have hIs : (S.g x)⁻¹.IsSymm := by
      change (S.g x)⁻¹ᵀ = (S.g x)⁻¹; rw [Matrix.transpose_nonsing_inv, hlor.isSymm]
    have := congr_fun (congr_fun hIs a) b
    simpa [Matrix.transpose_apply] using this
  have hgn_pos : 0 < gradNormSq4 S.g X x := S.ergosurface_gradNormSq_pos hxE hX0
  obtain ⟨horth_raw, hnorm_raw⟩ := S.ernst_grad_orth_and_norm_eq hxΩ
  simp only [hX0, mul_zero, add_zero] at horth_raw hnorm_raw
  -- Metric-raised covector pairing helpers at `x`
  let raiseAt : (Fin 4 → ℝ) → Vec4 := fun α =>
    toLeg4.symm fun μ => ∑ ρ : Fin 4, (S.g x)⁻¹ μ ρ * α ρ
  have hraise_lower : ∀ (α : Fin 4 → ℝ) (b : Fin 4),
      (∑ μ : Fin 4, S.g x b μ * raiseAt α μ) = α b := by
    intro α b
    dsimp [raiseAt]
    have h1 :
        (∑ μ : Fin 4, S.g x b μ * (∑ ρ : Fin 4, (S.g x)⁻¹ μ ρ * α ρ)) =
        ∑ ρ : Fin 4, (∑ μ : Fin 4, S.g x b μ * (S.g x)⁻¹ μ ρ) * α ρ := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    simp_rw [hmul_entry b]
    fin_cases b <;> simp
  have hbilin_raise_right : ∀ (u : Vec4) (α : Fin 4 → ℝ),
      bilinForm4 (S.g x) u (raiseAt α) = ∑ b : Fin 4, u b * α b := by
    intro u α
    unfold bilinForm4
    have h1 :
        (∑ b : Fin 4, ∑ μ : Fin 4, S.g x b μ * u b * raiseAt α μ) =
        ∑ b : Fin 4, u b * (∑ μ : Fin 4, S.g x b μ * raiseAt α μ) := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    simp_rw [hraise_lower α]
  have hbilin_raise_both : ∀ (α β : Fin 4 → ℝ),
      bilinForm4 (S.g x) (raiseAt α) (raiseAt β) =
        invBilinForm4 (S.g x) (toLeg4.symm α) (toLeg4.symm β) := by
    intro α β
    rw [hbilin_raise_right]
    unfold invBilinForm4
    dsimp [raiseAt]
    simp only [Fin.sum_univ_four]
    simp_rw [hginvs 0 1, hginvs 0 2, hginvs 0 3, hginvs 1 2, hginvs 1 3, hginvs 2 3]
    ring
  let αX : Fin 4 → ℝ := fun μ => pderiv4 μ X x
  let αY : Fin 4 → ℝ := fun μ => twistOneForm4 S.g stationaryVec4 x μ
  let v₀ : Vec4 := stationaryVec4 x
  let v₁ : Vec4 := raiseAt αX
  let v₂ : Vec4 := raiseAt αY
  have hb0 : ∀ μ : Fin 4, v₀ μ = if μ = 0 then 1 else 0 := by
    intro μ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply]
  have hv₀_v₀ : bilinForm4 (S.g x) v₀ v₀ = 0 := hX0
  have hv₀_v₁ : bilinForm4 (S.g x) v₀ v₁ = 0 := by
    rw [hbilin_raise_right]
    simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      one_mul, zero_mul, add_zero]
    exact S.pderiv4_zero_killingNorm_stationary hxΩ
  have hv₀_v₂ : bilinForm4 (S.g x) v₀ v₂ = 0 := by
    rw [hbilin_raise_right]
    simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      one_mul, zero_mul, add_zero]
    exact S.twistOneForm4_stationary_zero_comp hxΩ
  have hv₁_v₁ : bilinForm4 (S.g x) v₁ v₁ = gradNormSq4 S.g X x := by
    rw [hbilin_raise_both]; rfl
  have hv₁_v₂ : bilinForm4 (S.g x) v₁ v₂ = 0 := by
    rw [hbilin_raise_both]; exact horth_raw
  have hv₂_v₂ : bilinForm4 (S.g x) v₂ v₂ = gradNormSq4 S.g X x := by
    rw [hbilin_raise_both]; exact hnorm_raw
  have hbilin_symm : ∀ u w : Vec4, bilinForm4 (S.g x) w u = bilinForm4 (S.g x) u w := by
    intro u w
    unfold bilinForm4
    simp only [Fin.sum_univ_four]
    simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
    ring
  -- Vanishing contractions `Z(X) ≡ 0` and `∑ Z^μ ω^T_μ ≡ 0` on `U`
  have hZω_U : ∀ y ∈ U,
      (∑ μ : Fin 4, Z y μ * twistOneForm4 S.g stationaryVec4 y μ) = 0 :=
    (S.circularity_of_connected_axis_zero hW_open hW_conn hW_sub
      hFlow.smooth_Z hFlow.killing_Z hFlow.commutes_with_T hx_ax hZ_ax).2
  have hp0_Z : ∀ y ∈ U, ∀ σ : Fin 4, pderiv4 0 (fun z => Z z σ) y = 0 := by
    intro y hy σ
    have hbr := congr_arg (fun v : Vec4 => v σ) (hFlow.commutes_with_T y hy)
    unfold lieBracket4 at hbr
    have hpT : ∀ μ : Fin 4, pderiv4 μ (fun z => stationaryVec4 z σ) y = 0 := by
      intro μ; unfold pderiv4 stationaryVec4; rw [fderiv_const_apply]; rfl
    have hb0_y : ∀ μ : Fin 4, stationaryVec4 y μ = if μ = 0 then 1 else 0 := by
      intro μ; change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply]
    change (∑ μ : Fin 4, (stationaryVec4 y μ * pderiv4 μ (fun z => Z z σ) y -
      Z y μ * pderiv4 μ (fun z => stationaryVec4 z σ) y)) = 0 at hbr
    simp only [hb0_y, hpT, mul_zero, sub_zero, Fin.sum_univ_four,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, add_zero] at hbr
    exact hbr
  have hZX_U : ∀ y ∈ U, (∑ μ : Fin 4, Z y μ * pderiv4 μ X y) = 0 := by
    intro y hy
    have hkill00 := hFlow.killing_Z y hy 0 0
    unfold lieDerivMetric4 at hkill00
    simp_rw [hp0_Z y hy, mul_zero, Finset.sum_const_zero, add_zero] at hkill00
    have hX_g00 : killingNorm4 stationaryVec4 S.g = fun z => S.g z 0 0 :=
      funext S.killingNorm_stationary_eq_g00
    change (∑ μ : Fin 4, Z y μ * pderiv4 μ (killingNorm4 stationaryVec4 S.g) y) = 0
    rwa [hX_g00]
  -- Smoothness of `Z^μ`, `∂_μ X`, and `ω^T_μ` at `x`
  have hZ_diffAt : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => Z z μ) x := fun μ =>
    ((((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hFlow.smooth_Z).contDiffAt
      (hU_open.mem_nhds hxW)).of_le (by simp)).differentiableAt one_ne_zero
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X (stationaryCylinder4 S.Ω₃) := by
    have hX_g00 : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
    rw [hX_g00]; exact S.horizon_data.vacuum.smooth 0 0
  have hpX_diffAt : ∀ μ : Fin 4, DifferentiableAt ℝ (pderiv4 μ X) x := by
    intro μ
    have hfat : ContDiffAt ℝ (⊤ : ℕ∞) X x :=
      hX_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hxΩ)
    have hdf_at : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ X) x := hfat.fderiv_right (by simp)
    exact (((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp x
      hdf_at).of_le (by simp)).differentiableAt one_ne_zero
  have hω_diffAt : ∀ μ : Fin 4,
      DifferentiableAt ℝ (fun z => twistOneForm4 S.g stationaryVec4 z μ) x := fun μ =>
    (((contDiffOn_twistOneForm4_e4 S.horizon_data.vacuum.isOpen_domain
      S.horizon_data.vacuum.smooth S.horizon_data.vacuum.lorentzian
      S.horizon_data.smooth_T S.horizon_data.killing_T μ).contDiffAt
      (S.horizon_data.vacuum.isOpen_domain.mem_nhds hxΩ)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hg_diffAt : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => S.g z a b) x := fun a b =>
    (((S.horizon_data.vacuum.smooth a b).contDiffAt
      (S.horizon_data.vacuum.isOpen_domain.mem_nhds hxΩ)).of_le (by simp)).differentiableAt
      one_ne_zero
  -- Step 1: Prove `Z x ≠ 0` by skew-symmetric `4 × 4` covariant-derivative elimination + Gronwall
  have hZx_ne : Z x ≠ 0 := by
    intro hZx0
    let F_Z : Matrix (Fin 4) (Fin 4) ℝ := fun a b => covDerivCovec4 S.g Z x a b
    have hFZ_eq : ∀ a b : Fin 4,
        F_Z a b = ∑ μ : Fin 4, S.g x b μ * pderiv4 a (fun z => Z z μ) x := by
      intro a b
      dsimp [F_Z]
      unfold covDerivCovec4
      have hlow0 : ∀ σ : Fin 4, covectorLower4 S.g Z x σ = 0 := by
        intro σ; unfold covectorLower4; simp [hZx0]
      simp_rw [hlow0, mul_zero, Finset.sum_const_zero, sub_zero]
      unfold pderiv4 covectorLower4
      have hs := HasFDerivAt.fun_sum fun μ (_ : μ ∈ Finset.univ) =>
        (hg_diffAt b μ).hasFDerivAt.mul (hZ_diffAt μ).hasFDerivAt
      have hfn_eq : (fun y : Vec4 => ∑ μ : Fin 4, S.g y b μ * Z y μ) =
          (fun a : Vec4 => ∑ c : Fin 4, ((fun z => S.g z b c) * fun z => Z z c) a) := rfl
      rw [hfn_eq, hs.fderiv, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [hZx0]
    have hFZ_skew : ∀ a b : Fin 4, F_Z b a = -F_Z a b := by
      intro a b
      have hk := hFlow.killing_Z x hxW a b
      unfold lieDerivMetric4 at hk
      simp only [hZx0, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hk
      rw [hFZ_eq b a, hFZ_eq a b]
      have h1 : (∑ σ : Fin 4, S.g x σ b * pderiv4 a (fun z => Z z σ) x) =
          ∑ μ : Fin 4, S.g x b μ * pderiv4 a (fun z => Z z μ) x :=
        Finset.sum_congr rfl fun μ _ => by rw [hgs b μ]
      rw [h1] at hk
      linarith
    have hker0 : ∀ a : Fin 4, ∑ b : Fin 4, F_Z a b * v₀ b = 0 := by
      intro a
      simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, add_zero]
      rw [hFZ_skew 0 a, hFZ_eq 0 a]
      simp [hp0_Z x hxW]
    have hderiv_zero_prod :
        ∀ (ψ : Vec4 → Fin 4 → ℝ),
          (∀ μ : Fin 4, DifferentiableAt ℝ (fun z => ψ z μ) x) →
          (∀ y ∈ U, ∑ μ : Fin 4, Z y μ * ψ y μ = 0) →
          ∀ a : Fin 4, ∑ μ : Fin 4, pderiv4 a (fun z => Z z μ) x * ψ x μ = 0 := by
      intro ψ hψ_d hψ_U a
      have hev : (fun y : Vec4 => ∑ μ : Fin 4, Z y μ * ψ y μ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hU_open.mem_nhds hxW] with y hy
        exact hψ_U y hy
      have hfd0 : fderiv ℝ (fun y : Vec4 => ∑ μ : Fin 4, Z y μ * ψ y μ) x (basisVec4 a) = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]; rfl
      have hs := HasFDerivAt.fun_sum fun μ (_ : μ ∈ Finset.univ) =>
        (hZ_diffAt μ).hasFDerivAt.mul (hψ_d μ).hasFDerivAt
      have hfn_eq : (fun y : Vec4 => ∑ μ : Fin 4, Z y μ * ψ y μ) =
          (fun w : Vec4 => ∑ c : Fin 4, ((fun z => Z z c) * fun z => ψ z c) w) := rfl
      rw [← hfd0, hfn_eq, hs.fderiv, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [hZx0, pderiv4, mul_comm]
    have hker1 : ∀ a : Fin 4, ∑ b : Fin 4, F_Z a b * v₁ b = 0 := by
      intro a
      simp_rw [hFZ_eq a]
      have h1 :
          (∑ b : Fin 4, (∑ μ : Fin 4, S.g x b μ * pderiv4 a (fun z => Z z μ) x) * v₁ b) =
          ∑ μ : Fin 4, pderiv4 a (fun z => Z z μ) x * (∑ b : Fin 4, S.g x μ b * v₁ b) := by
        calc (∑ b : Fin 4, (∑ μ : Fin 4, S.g x b μ * pderiv4 a (fun z => Z z μ) x) * v₁ b)
            = ∑ b : Fin 4, ∑ μ : Fin 4, pderiv4 a (fun z => Z z μ) x * (S.g x μ b * v₁ b) :=
              Finset.sum_congr rfl fun b _ => by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun μ _ => by rw [hgs μ b]; ring
          _ = ∑ μ : Fin 4, ∑ b : Fin 4, pderiv4 a (fun z => Z z μ) x * (S.g x μ b * v₁ b) :=
              Finset.sum_comm
          _ = ∑ μ : Fin 4, pderiv4 a (fun z => Z z μ) x * (∑ b : Fin 4, S.g x μ b * v₁ b) :=
              Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      have h2 :
          (∑ μ : Fin 4, pderiv4 a (fun z => Z z μ) x * (∑ b : Fin 4, S.g x μ b * v₁ b)) =
          ∑ μ : Fin 4, pderiv4 a (fun z => Z z μ) x * αX μ :=
        Finset.sum_congr rfl fun μ _ => by rw [hraise_lower αX μ]
      rw [h2]
      exact hderiv_zero_prod (fun y μ => pderiv4 μ X y) hpX_diffAt hZX_U a
    have hker2 : ∀ a : Fin 4, ∑ b : Fin 4, F_Z a b * v₂ b = 0 := by
      intro a
      simp_rw [hFZ_eq a]
      have h1 :
          (∑ b : Fin 4, (∑ μ : Fin 4, S.g x b μ * pderiv4 a (fun z => Z z μ) x) * v₂ b) =
          ∑ μ : Fin 4, pderiv4 a (fun z => Z z μ) x * (∑ b : Fin 4, S.g x μ b * v₂ b) := by
        calc (∑ b : Fin 4, (∑ μ : Fin 4, S.g x b μ * pderiv4 a (fun z => Z z μ) x) * v₂ b)
            = ∑ b : Fin 4, ∑ μ : Fin 4, pderiv4 a (fun z => Z z μ) x * (S.g x μ b * v₂ b) :=
              Finset.sum_congr rfl fun b _ => by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun μ _ => by rw [hgs μ b]; ring
          _ = ∑ μ : Fin 4, ∑ b : Fin 4, pderiv4 a (fun z => Z z μ) x * (S.g x μ b * v₂ b) :=
              Finset.sum_comm
          _ = ∑ μ : Fin 4, pderiv4 a (fun z => Z z μ) x * (∑ b : Fin 4, S.g x μ b * v₂ b) :=
              Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm
      rw [h1]
      have h2 :
          (∑ μ : Fin 4, pderiv4 a (fun z => Z z μ) x * (∑ b : Fin 4, S.g x μ b * v₂ b)) =
          ∑ μ : Fin 4, pderiv4 a (fun z => Z z μ) x * αY μ :=
        Finset.sum_congr rfl fun μ _ => by rw [hraise_lower αY μ]
      rw [h2]
      exact hderiv_zero_prod (fun y μ => twistOneForm4 S.g stationaryVec4 y μ) hω_diffAt hZω_U a
    -- Pick `μ₀` with `S.g x 0 μ₀ ≠ 0` so `[v₀, v₁, v₂, basisVec4 μ₀]` is `4 × 4` invertible
    have hex_μ₀ : ∃ μ₀ : Fin 4, S.g x 0 μ₀ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      let e₀ : Fin 4 → ℝ := fun b => if b = 0 then 1 else 0
      have hrow0 : (S.g x).mulVec e₀ = 0 := by
        ext a
        change ∑ b : Fin 4, S.g x a b * e₀ b = 0
        simp only [e₀, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hgs 0 a]
        exact hall0 a
      have hinj : Function.Injective (S.g x).mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (S.g x)).mpr hu_det)
      have hne0 : e₀ ≠ 0 := fun h =>
        (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e₀] using congr_fun h 0)
      exact hne0 (hinj (by rw [hrow0, Matrix.mulVec_zero]))
    obtain ⟨μ₀, hμ₀_ne⟩ := hex_μ₀
    let w : Vec4 := basisVec4 μ₀
    have hv₀_w : bilinForm4 (S.g x) v₀ w = S.g x 0 μ₀ := by
      unfold bilinForm4
      have hbw : ∀ ν : Fin 4, w ν = if ν = μ₀ then 1 else 0 := by
        intro ν; change (Pi.single μ₀ (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply]
      simp only [hb0, hbw, Fin.sum_univ_four, Fin.isValue]
      fin_cases μ₀ <;> simp
    let V : Matrix (Fin 4) (Fin 4) ℝ := fun b k =>
      match k with
      | ⟨0, _⟩ => v₀ b
      | ⟨1, _⟩ => v₁ b
      | ⟨2, _⟩ => v₂ b
      | ⟨3, _⟩ => w b
    have hV_inj : Function.Injective V.mulVec := by
      intro c₁ c₂ hEq
      have h0 : V.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
      let c : Fin 4 → ℝ := c₁ - c₂
      have hcomb : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • w = 0 := by
        ext b
        have hb := congr_fun h0 b
        simp only [V, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply] at hb
        change c 0 * v₀ b + c 1 * v₁ b + c 2 * v₂ b + c 3 * w b = 0
        dsimp only [c]
        linarith
      have hbilin_lin : ∀ u : Vec4,
          bilinForm4 (S.g x) u (c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • w) =
            c 0 * bilinForm4 (S.g x) u v₀ + c 1 * bilinForm4 (S.g x) u v₁ +
            c 2 * bilinForm4 (S.g x) u v₂ + c 3 * bilinForm4 (S.g x) u w := by
        intro u
        unfold bilinForm4
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
        ring
      have hp0 := hbilin_lin v₀
      rw [hcomb, show bilinForm4 (S.g x) v₀ 0 = 0 by unfold bilinForm4; simp,
          hv₀_v₀, hv₀_v₁, hv₀_v₂, hv₀_w] at hp0
      have hc3 : c 3 = 0 :=
        (mul_eq_zero.mp (by linarith [hp0] : c 3 * S.g x 0 μ₀ = 0)).resolve_right hμ₀_ne
      have hp1 := hbilin_lin v₁
      rw [hcomb, show bilinForm4 (S.g x) v₁ 0 = 0 by unfold bilinForm4; simp,
          hbilin_symm v₀ v₁, hv₀_v₁, hv₁_v₁, hv₁_v₂, hc3, zero_mul] at hp1
      have hc1 : c 1 = 0 := by nlinarith [hp1, hgn_pos]
      have hp2 := hbilin_lin v₂
      rw [hcomb, show bilinForm4 (S.g x) v₂ 0 = 0 by unfold bilinForm4; simp,
          hbilin_symm v₀ v₂, hv₀_v₂, hbilin_symm v₁ v₂, hv₁_v₂, hv₂_v₂, hc3, zero_mul] at hp2
      have hc2 : c 2 = 0 := by nlinarith [hp2, hgn_pos]
      have hc0_vec := congr_arg (fun u : Vec4 => u 0) hcomb
      simp [hc1, hc2, hc3, hb0 0] at hc0_vec
      ext k
      have hck : c k = 0 := by
        fin_cases k
        · exact hc0_vec
        · exact hc1
        · exact hc2
        · exact hc3
      dsimp [c] at hck
      linarith
    have hFZ_zero : F_Z = 0 :=
      skew_eq_zero_of_three_ker_and_indep_ci hFZ_skew hV_inj hker0 hker1 hker2
    have hZ0_all : ∀ y ∈ U, Z y = (0 : VecField4) y := by
      refine killing_eq_on_connected_of_jet_eq_e4 hU_open
        (fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hU_sub)
        (fun y hy => S.horizon_data.vacuum.lorentzian y (hU_sub hy))
        hU_conn.isPreconnected
        hFlow.smooth_Z hFlow.killing_Z
        contDiffOn_const
        (fun y _ μ ν => by
          have hp0 : ∀ a : Fin 4, pderiv4 a (fun _ : Vec4 => (0 : ℝ)) y = 0 := by
            intro a; unfold pderiv4; rw [fderiv_const_apply]; rfl
          unfold lieDerivMetric4
          simp [PiLp.zero_apply, hp0])
        hxW hZx0 ?_
      intro a b
      have h1 : covDerivCovec4 S.g Z x a b = 0 := congr_fun (congr_fun hFZ_zero a) b
      have h2 : covDerivCovec4 S.g (0 : VecField4) x a b = 0 := by
        unfold covDerivCovec4
        have hcz : (fun y : Vec4 => covectorLower4 S.g (0 : VecField4) y b) = fun _ => 0 := by
          funext y; unfold covectorLower4; simp [PiLp.zero_apply]
        have hcz_pt : ∀ σ : Fin 4, covectorLower4 S.g (0 : VecField4) x σ = 0 := by
          intro σ; unfold covectorLower4; simp [PiLp.zero_apply]
        rw [hcz]
        simp_rw [hcz_pt]
        unfold pderiv4
        rw [fderiv_const_apply]
        simp
      rw [h1, h2]
    obtain ⟨x_H, hx_H, hne_pi⟩ :=
      hFlow.flow_effective_on_horizon Real.pi ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    have hx_HW : x_H ∈ U := hFlow.horizon_subset hx_H
    have heq_pi : ΦZ Real.pi x_H = x_H := by
      ext σ
      have hd0 : ∀ θ : ℝ, HasDerivAt (fun τ : ℝ => ΦZ τ x_H σ) 0 θ := by
        intro θ
        have hd := hasDerivAt_flow_of_effectivePeriodic_ci hFlow hx_HW θ σ
        have hZθ0 : Z (ΦZ θ x_H) σ = 0 := by
          rw [hZ0_all (ΦZ θ x_H) (hFlow.flow_mapsTo θ hx_HW)]; rfl
        rwa [hZθ0] at hd
      have hc := is_const_of_deriv_eq_zero
        (fun θ => (hd0 θ).differentiableAt) (fun θ => (hd0 θ).deriv) Real.pi 0
      rwa [hFlow.flow_zero x_H hx_HW] at hc
    exact hne_pi heq_pi
  -- Step 2: `0 < killingNorm4 Z S.g x` and `W[T, Z](x) = g_x(T, Z)² > 0`
  have hZ_sp : 0 < killingNorm4 Z S.g x :=
    S.periodic_killing_spacelike_on_exterior_of_ne_zero hW_sub hFlow hx hZx_ne
  have hW_eq :
      orbitAreaInvariant4 stationaryVec4 Z S.g x =
        (bilinForm4 (S.g x) (stationaryVec4 x) (Z x)) ^ 2 := by
    unfold orbitAreaInvariant4
    rw [hX0, zero_mul, sub_zero]
  have hTZ_ne : bilinForm4 (S.g x) (stationaryVec4 x) (Z x) ≠ 0 := by
    intro hTZ0
    have hv₁_Z : bilinForm4 (S.g x) v₁ (Z x) = 0 := by
      rw [hbilin_symm, hbilin_raise_right]; exact hZX_U x hxW
    have hv₂_Z : bilinForm4 (S.g x) v₂ (Z x) = 0 := by
      rw [hbilin_symm, hbilin_raise_right]; exact hZω_U x hxW
    let V' : Matrix (Fin 4) (Fin 4) ℝ := fun b k =>
      match k with
      | ⟨0, _⟩ => v₀ b
      | ⟨1, _⟩ => v₁ b
      | ⟨2, _⟩ => v₂ b
      | ⟨3, _⟩ => Z x b
    have hV'_inj : Function.Injective V'.mulVec := by
      intro c₁ c₂ hEq
      have h0 : V'.mulVec (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
      let c : Fin 4 → ℝ := c₁ - c₂
      have hcomb : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • Z x = 0 := by
        ext b
        have hb := congr_fun h0 b
        simp only [V', Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply] at hb
        change c 0 * v₀ b + c 1 * v₁ b + c 2 * v₂ b + c 3 * Z x b = 0
        dsimp only [c]
        linarith
      have hbilin_lin : ∀ u : Vec4,
          bilinForm4 (S.g x) u (c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • Z x) =
            c 0 * bilinForm4 (S.g x) u v₀ + c 1 * bilinForm4 (S.g x) u v₁ +
            c 2 * bilinForm4 (S.g x) u v₂ + c 3 * bilinForm4 (S.g x) u (Z x) := by
        intro u
        unfold bilinForm4
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
        ring
      have hp1 := hbilin_lin v₁
      rw [hcomb, show bilinForm4 (S.g x) v₁ 0 = 0 by unfold bilinForm4; simp,
          hbilin_symm v₀ v₁, hv₀_v₁, hv₁_v₁, hv₁_v₂, hv₁_Z] at hp1
      have hc1 : c 1 = 0 := by nlinarith [hp1, hgn_pos]
      have hp2 := hbilin_lin v₂
      rw [hcomb, show bilinForm4 (S.g x) v₂ 0 = 0 by unfold bilinForm4; simp,
          hbilin_symm v₀ v₂, hv₀_v₂, hbilin_symm v₁ v₂, hv₁_v₂, hv₂_v₂, hv₂_Z] at hp2
      have hc2 : c 2 = 0 := by nlinarith [hp2, hgn_pos]
      have hp3 := hbilin_lin (Z x)
      rw [hcomb, show bilinForm4 (S.g x) (Z x) 0 = 0 by unfold bilinForm4; simp,
          hbilin_symm v₀ (Z x), hTZ0, hbilin_symm v₁ (Z x), hv₁_Z,
          hbilin_symm v₂ (Z x), hv₂_Z] at hp3
      have hZZ : bilinForm4 (S.g x) (Z x) (Z x) = killingNorm4 Z S.g x := rfl
      rw [hZZ] at hp3
      have hc3 : c 3 = 0 := by nlinarith [hp3, hZ_sp]
      have hc0_vec := congr_arg (fun u : Vec4 => u 0) hcomb
      simp [hc1, hc2, hc3, hb0 0] at hc0_vec
      ext k
      have hck : c k = 0 := by
        fin_cases k
        · exact hc0_vec
        · exact hc1
        · exact hc2
        · exact hc3
      dsimp [c] at hck
      linarith
    have hVT_unit : IsUnit V'.transpose.det := by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det V').mp (Matrix.mulVec_injective_iff_isUnit.mp hV'_inj)
    have hprod_inj : Function.Injective (V'.transpose * S.g x).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_mul]; exact hVT_unit.mul hu_det))
    have hvec0 : (V'.transpose * S.g x).mulVec (fun b => v₀ b) = 0 := by
      ext k
      have hentry : ((V'.transpose * S.g x).mulVec (fun b => v₀ b)) k =
          ∑ a : Fin 4, ∑ b : Fin 4, S.g x a b * V' a k * v₀ b := by
        simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          dotProduct, Fin.sum_univ_four]
        ring
      rw [hentry]
      fin_cases k
      · change bilinForm4 (S.g x) v₀ v₀ = 0; exact hv₀_v₀
      · change bilinForm4 (S.g x) v₁ v₀ = 0; rw [hbilin_symm]; exact hv₀_v₁
      · change bilinForm4 (S.g x) v₂ v₀ = 0; rw [hbilin_symm]; exact hv₀_v₂
      · change bilinForm4 (S.g x) (Z x) v₀ = 0; rw [hbilin_symm]; exact hTZ0
    have hv₀_fun0 : (fun b => v₀ b) = 0 := hprod_inj (by rw [hvec0, Matrix.mulVec_zero])
    have h10 : (1 : ℝ) = 0 := by
      have := congr_fun hv₀_fun0 0
      rw [hb0 0] at this
      simp only [↓reduceIte] at this
      exact this
    exact one_ne_zero h10
  exact ⟨hZx_ne, hZ_sp, hW_eq, by rw [hW_eq]; exact sq_pos_of_ne_zero hTZ_ne⟩

/-- Calibrated two-sided Hawking collar synthesized around `S.horizonCylinder = ℝ × ∂Q` by
`RotatingDegenerateHawkingRigidity` (`#999`), equipped with exterior radial orientation `r_ext`,
compactly-contained subcollar exhaustions, axis zeros with `g(T, T) < 0`, off-axis `W[T, Z_col] > 0`,
and connected collar open ergoregion. -/
structure CalibratedHawkingCollar4
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4) where
  W_col : Set Vec3
  W_col_open : IsOpen W_col
  W_col_connected : IsConnected W_col
  W_col_sub : W_col ⊆ S.Ω₃
  horizon_sub_W_col : S.horizonSection3 ⊆ W_col
  Z_col : VecField4
  ΦZ_col : ℝ → Vec4 → Vec4
  Ω_rot : ℝ
  Ω_rot_ne_zero : Ω_rot ≠ 0
  r_ext : Vec4 → ℝ
  r_c : ℝ
  r_c_pos : 0 < r_c
  r_ext_smooth : ContDiffOn ℝ (⊤ : ℕ∞) r_ext (stationaryCylinder4 W_col)
  r_ext_stationary :
    ∀ s : ℝ, ∀ x ∈ stationaryCylinder4 W_col, r_ext (stationaryFlow4 s x) = r_ext x
  r_ext_axial :
    ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_col, r_ext (ΦZ_col θ x) = r_ext x
  r_ext_abs_lt :
    ∀ x ∈ stationaryCylinder4 W_col, |r_ext x| < r_c
  horizon_eq_zero :
    S.horizonCylinder = {x ∈ stationaryCylinder4 W_col | r_ext x = 0}
  exterior_eq_pos :
    stationaryCylinder4 W_col ∩ S.exteriorDomain =
      {x ∈ stationaryCylinder4 W_col | 0 < r_ext x}
  subcollar_exists :
    ∀ r_sub ∈ Ioo (0 : ℝ) r_c,
      ∃ W_sub : Set Vec3,
        IsOpen W_sub ∧
        IsConnected W_sub ∧
        W_sub ⊆ W_col ∧
        S.horizonSection3 ⊆ W_sub ∧
        IsCompact (closure W_sub) ∧
        closure W_sub ⊆ W_col ∧
        stationaryCylinder4 W_sub =
          {x ∈ stationaryCylinder4 W_col | |r_ext x| < r_sub}
  stationary_periodic_flow :
    IsStationaryEffectivePeriodicFlow4 Z_col ΦZ_col S.g (stationaryCylinder4 W_col)
  effective_periodic_flow :
    IsEffectivePeriodicKillingFlow4
      S.g stationaryVec4 stationaryFlow4 Z_col ΦZ_col
      (stationaryCylinder4 W_col) S.horizonCylinder
  degenerate_killing_horizon :
    IsDegenerateKillingHorizon4
      S.g (fun x => stationaryVec4 x - Ω_rot • Z_col x)
      (stationaryCylinder4 W_col) S.horizonCylinder
  axis_point_exists :
    ∃ q_ax ∈ W_col ∩ S.Q,
      Z_col (spacetimePoint4 0 q_ax) = 0 ∧
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q_ax) < 0
  collar_off_axis_orbit_area_pos :
    ∀ x ∈ stationaryCylinder4 W_col ∩ S.exteriorDomain,
      Z_col x ≠ 0 →
      0 < killingNorm4 Z_col S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z_col S.g x
  collar_open_ergoregion_orbit_area_pos :
    ∀ x ∈ stationaryCylinder4 W_col ∩ S.openErgoregion,
      0 < killingNorm4 Z_col S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z_col S.g x
  collar_open_ergoregion_connected :
    IsConnected (stationaryCylinder4 W_col ∩ S.openErgoregion)

private lemma psi0_fderiv_azimuth_eq_Z_ci
    {U : Set Vec4} {Z : VecField4} {ΦZ : ℝ → Vec4 → Vec4}
    {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3} {r₀ : ℝ}
    (hOpen_O : IsOpen O_S2)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ θ x σ) (Z x σ) 0)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    {r : ℝ} (hr : r ∈ Ioo (-r₀) r₀) {q : Vec3} (hq : q ∈ O_S2) :
    fderiv ℝ (Ψ₀ r) q (mkVec3 (-q 1) (q 0) 0) = Z (Ψ₀ r q) := by
  have hOpenP : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_O
  have hΨr_d : DifferentiableAt ℝ (Ψ₀ r) q :=
    (((hΨ₀_sm.contDiffAt (hOpenP.mem_nhds ⟨hr, hq⟩)).of_le (by simp)).differentiableAt
      one_ne_zero).comp q (hasFDerivAt_prodMk_right (𝕜 := ℝ) r q).differentiableAt
  have hrot_d : HasDerivAt (fun θ : ℝ => rotZ3 θ q) (mkVec3 (-q 1) (q 0) 0) 0 := by
    apply hasDerivAt_vec3_of_coords
    intro i; fin_cases i
    · simp only [rotZ3]
      have h1 := ((Real.hasDerivAt_cos 0).mul_const (q 0)).fun_sub
        ((Real.hasDerivAt_sin 0).mul_const (q 1))
      have hval : -Real.sin 0 * q 0 - Real.cos 0 * q 1 = -q 1 := by simp
      rwa [hval] at h1
    · simp only [rotZ3]
      have h1 := ((Real.hasDerivAt_sin 0).mul_const (q 0)).fun_add
        ((Real.hasDerivAt_cos 0).mul_const (q 1))
      have hval : Real.cos 0 * q 0 + -Real.sin 0 * q 1 = q 0 := by simp
      rwa [hval] at h1
    · simp only [rotZ3]
      exact hasDerivAt_const 0 (q 2)
  have hΨr_at0 : HasFDerivAt (Ψ₀ r) (fderiv ℝ (Ψ₀ r) q) (rotZ3 0 q) := by
    rw [rotZ3_zero]; exact hΨr_d.hasFDerivAt
  have hcomp1 := hΨr_at0.comp_hasDerivAt (0 : ℝ) hrot_d
  have hfn : ((Ψ₀ r) ∘ fun θ : ℝ => rotZ3 θ q) = fun θ : ℝ => ΦZ θ (Ψ₀ r q) := by
    funext θ; exact (hΨ₀_eq θ r hr q hq).symm
  rw [hfn] at hcomp1
  have hxU : Ψ₀ r q ∈ U := hΨ₀_U r hr q hq
  have hZ_d : HasDerivAt (fun θ : ℝ => ΦZ θ (Ψ₀ r q)) (Z (Ψ₀ r q)) 0 := by
    have hsum : HasDerivAt
        (fun θ : ℝ => ∑ σ : Fin 4, (ΦZ θ (Ψ₀ r q) σ) • basisVec4 σ)
        (∑ σ : Fin 4, (Z (Ψ₀ r q) σ) • basisVec4 σ) 0 :=
      HasDerivAt.fun_sum fun σ _ => (hΦZ_gen (Ψ₀ r q) hxU σ).smul_const (basisVec4 σ)
    have hb : ∀ v : Vec4, (∑ σ : Fin 4, (v σ) • basisVec4 σ) = v := by
      intro v; ext μ
      have hbm : ∀ σ : Fin 4, (basisVec4 σ : Vec4) μ = if σ = μ then 1 else 0 := by
        intro σ; change (Pi.single σ (1 : ℝ) : Fin 4 → ℝ) μ = _; simp [Pi.single_apply, eq_comm]
      simp [hbm]
    simpa [hb] using hsum
  exact hcomp1.unique hZ_d

private lemma isometry_preserving_flow_invariants_ci
    {g : Sym2Field4} {T Z : VecField4} {Φ : Vec4 → Vec4} {x : Vec4}
    (hΦ_d : DifferentiableAt ℝ Φ x)
    (hiso : pullbackSym2_4 Φ g x = g x)
    (hT : fderiv ℝ Φ x (T x) = T (Φ x))
    (hZ : fderiv ℝ Φ x (Z x) = Z (Φ x)) :
    killingNorm4 T g (Φ x) = killingNorm4 T g x ∧
    killingNorm4 Z g (Φ x) = killingNorm4 Z g x ∧
    bilinForm4 (g (Φ x)) (T (Φ x)) (Z (Φ x)) = bilinForm4 (g x) (T x) (Z x) ∧
    orbitAreaInvariant4 T Z g (Φ x) = orbitAreaInvariant4 T Z g x := by
  have hjac : ∀ (v : Vec4) (σ : Fin 4),
      (fderiv ℝ Φ x v) σ = ∑ μ : Fin 4, jacobianMat4 Φ x σ μ * v μ := by
    intro v σ
    have hv : v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
      ext ν
      have hbm : ∀ μ : Fin 4, (basisVec4 μ : Vec4) ν = if μ = ν then 1 else 0 := by
        intro μ; change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply, eq_comm]
      simp [hbm]
    have hproj : ContinuousLinearMap.comp (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ)
        (fderiv ℝ Φ x) = fderiv ℝ (fun z => Φ z σ) x :=
      ((EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp x hΦ_d.hasFDerivAt).fderiv.symm
    change (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ) (fderiv ℝ Φ x v) = _
    rw [← ContinuousLinearMap.comp_apply, hproj]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hbilin : ∀ u w : Vec4,
      bilinForm4 (g (Φ x)) (fderiv ℝ Φ x u) (fderiv ℝ Φ x w) = bilinForm4 (g x) u w := by
    intro u w
    unfold bilinForm4
    rw [← hiso]
    unfold pullbackSym2_4
    simp_rw [hjac u, hjac w]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  have h1 : killingNorm4 T g (Φ x) = killingNorm4 T g x := by
    unfold killingNorm4 quadForm4; rw [← hT, hbilin]
  have h2 : killingNorm4 Z g (Φ x) = killingNorm4 Z g x := by
    unfold killingNorm4 quadForm4; rw [← hZ, hbilin]
  have h3 : bilinForm4 (g (Φ x)) (T (Φ x)) (Z (Φ x)) = bilinForm4 (g x) (T x) (Z x) := by
    rw [← hT, ← hZ, hbilin]
  refine ⟨h1, h2, h3, ?_⟩
  unfold orbitAreaInvariant4
  rw [h1, h2, h3]

private lemma orbitArea_K_eq_T_ci
    {g : Sym2Field4} {T Z : VecField4} {Ω_rot : ℝ} {x : Vec4}
    (hsymm : (g x).IsSymm) :
    orbitAreaInvariant4 (collarHorizonGen4 T Z Ω_rot) Z g x =
      orbitAreaInvariant4 T Z g x := by
  have hgs : ∀ a b : Fin 4, g x b a = g x a b := fun a b => by
    have := congr_fun (congr_fun hsymm a) b
    simpa [Matrix.transpose_apply] using this
  unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 collarHorizonGen4
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
  ring

set_option maxHeartbeats 800000 in
private lemma collar_meridian_orbit_and_axis_bounds
    {U : Set Vec4} (hOpenU : IsOpen U) (hU_sub : U ⊆ stationaryCylinder4 S.Ω₃)
    {Z_col L₀ : VecField4} {ΦZ_col : ℝ → Vec4 → Vec4}
    {r_fn Γ_DL : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {Ω_rot a₀ r₀ C_collar r₁ : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hCc : 0 < C_collar)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ r₀)
    (hZ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Z_col U)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΓ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Γ_DL U)
    (hΓ_bds : ∀ x ∈ U, a₀ ^ 2 ≤ Γ_DL x ∧ Γ_DL x ≤ 2 * a₀ ^ 2)
    (_hΓ_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, Γ_DL (ΦZ_col θ x) = Γ_DL x)
    (hL₀_Γ : ∀ x ∈ U, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ Γ_DL x = 0)
    (hboost_norm : ∀ x ∈ U,
      |Γ_DL x * gradNormSq4 S.g r_fn x - (r_fn x) ^ 2| ≤ C_collar * |r_fn x| ^ 3)
    (hrf_null : ∀ x ∈ S.horizonCylinder, gradNormSq4 S.g r_fn x = 0)
    (hΦZ_zero : ∀ x ∈ U, ΦZ_col 0 x = x)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ_col θ x σ) (Z_col x σ) 0)
    (hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (stationaryFlow4 s x) = r_fn x)
    (hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ_col θ x) = r_fn x)
    (hL₀_null : ∀ x ∈ U, quadForm4 (S.g x) (L₀ x) = 0)
    (hK_null : ∀ x ∈ S.horizonCylinder,
      quadForm4 (S.g x) (stationaryVec4 x - Ω_rot • Z_col x) = 0)
    (hK_norm : ∀ x ∈ S.horizonCylinder, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4,
        (∑ μ : Fin 4, S.g x μ ν * (stationaryVec4 x - Ω_rot • Z_col x) μ) =
          α * pderiv4 ν r_fn x)
    (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (_hrot_O : ∀ θ : ℝ, MapsTo (rotZ3 θ) O_S2 O_S2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ S.horizonCylinder)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_deriv : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      HasDerivAt (fun s => Ψ₀ s q) (Γ_DL (Ψ₀ 0 q) • L₀ (Ψ₀ r q)) r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ_col θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hKL₀ : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2,
      bilinForm4 (S.g (Ψ₀ r q))
        (collarHorizonGen4 stationaryVec4 Z_col Ω_rot (Ψ₀ r q)) (L₀ (Ψ₀ r q)) = 1)
    (hL₀_orth : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ∀ u : Vec3, @inner ℝ Vec3 _ q u = 0 →
      bilinForm4 (S.g (Ψ₀ r q)) (L₀ (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u) = 0)
    (hΓ_nhek : ∀ q ∈ unitSphere2, Γ_DL (Ψ₀ 0 q) = a₀ ^ 2 * (1 + (q 2) ^ 2))
    (hNHEK : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (S.g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0))
    (hMerid_deriv : ∀ q ∈ unitSphere2, ∀ u : Vec3,
      @inner ℝ Vec3 _ q u = 0 → q 0 * u 1 - q 1 * u 0 = 0 →
      HasDerivAt
        (fun r => bilinForm4 (S.g (Ψ₀ r q))
          (collarHorizonGen4 stationaryVec4 Z_col Ω_rot (Ψ₀ r q)) (fderiv ℝ (Ψ₀ r) q u))
        0 0)
    (hFlow₁ : IsEffectivePeriodicKillingFlow4
      S.g stationaryVec4 stationaryFlow4 Z_col ΦZ_col
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder) :
    ∃ r_orb : ℝ, 0 < r_orb ∧ r_orb ≤ r₁ ∧
      (∀ r ∈ Ioo (-r_orb) r_orb, ∀ s_pole : ℝ, (s_pole = 1 ∨ s_pole = -1) →
        Z_col (Ψ₀ r (mkVec3 0 0 s_pole)) = 0 ∧
        (r ≠ 0 → killingNorm4 stationaryVec4 S.g (Ψ₀ r (mkVec3 0 0 s_pole)) < 0)) ∧
      (∀ r ∈ Ioo (-r_orb) r_orb, r ≠ 0 → ∀ y ∈ Ioo (-1 : ℝ) 1,
        let q₀ := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
        0 < killingNorm4 Z_col S.g (Ψ₀ r q₀) ∧
        0 < orbitAreaInvariant4 stationaryVec4 Z_col S.g (Ψ₀ r q₀)) := by
  let r_m : ℝ := min (r₁ / 2) (1 / (2 * C_collar))
  have hr_m_pos : 0 < r_m := lt_min (half_pos hr₁_pos) (by positivity)
  have hr_m_lt_r1 : r_m < r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
  have hr_m_lt_r0 : r_m < r₀ := lt_of_lt_of_le hr_m_lt_r1 hr₁_le
  let q₀_fn : ℝ → Vec3 := fun y => mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
  let u₁_fn : ℝ → Vec3 := fun y => mkVec3 (-y) 0 (Real.sqrt (1 - y ^ 2))
  let u₂_vec : Vec3 := mkVec3 0 1 0
  have hq₀_S2 : ∀ y ∈ Icc (-1 : ℝ) 1, q₀_fn y ∈ unitSphere2 :=
    fun y hy => mkVec3_sqrt_mem_unitSphere2 hy
  have hq₀_O : ∀ y ∈ Icc (-1 : ℝ) 1, q₀_fn y ∈ O_S2 :=
    fun y hy => hS2_O (hq₀_S2 y hy)
  have hq₀_cont : Continuous q₀_fn :=
    continuous_mkVec3_of_coords
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))
      continuous_const continuous_id
  have hOpenP0 : IsOpen (Ioo (-r₀) r₀ ×ˢ O_S2) := isOpen_Ioo.prod hOpen_O
  -- Basis directional derivatives `D_i(r, q) := fderiv ℝ (Ψ₀ r) q (basisVec3 i)` are `C^∞` on `(-r₀, r₀) × O_S2`
  let D_vec : Fin 3 → ℝ × Vec3 → Vec4 :=
    fun i p => fderiv ℝ (Function.uncurry Ψ₀) p ((0 : ℝ), basisVec3 i)
  have hD_eq : ∀ (i : Fin 3) {r : ℝ}, r ∈ Ioo (-r₀) r₀ → ∀ {q : Vec3}, q ∈ O_S2 →
      fderiv ℝ (Ψ₀ r) q (basisVec3 i) = D_vec i (r, q) := by
    intro i r hr q hq
    have hd : DifferentiableAt ℝ (Function.uncurry Ψ₀) (r, q) :=
      ((hΨ₀_sm.contDiffAt (hOpenP0.mem_nhds ⟨hr, hq⟩)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hpair : HasFDerivAt (fun z : Vec3 => (r, z))
        ((0 : Vec3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec3)) q :=
      (hasFDerivAt_const r q).prodMk (hasFDerivAt_id q)
    change fderiv ℝ ((Function.uncurry Ψ₀) ∘ fun z : Vec3 => (r, z)) q (basisVec3 i) = _
    rw [(hd.hasFDerivAt.comp q hpair).fderiv]
    rfl
  have hD_sm : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (D_vec i) (Ioo (-r₀) r₀ ×ˢ O_S2) :=
    fun i =>
      ((ContinuousLinearMap.apply ℝ Vec4 ((0 : ℝ), basisVec3 i)).contDiff.comp_contDiffOn
        (hΨ₀_sm.fderiv_of_isOpen hOpenP0 (by simp)))
  let U₁_vec : ℝ → ℝ → Vec4 := fun r y =>
    (-y) • D_vec 0 (r, q₀_fn y) + Real.sqrt (1 - y ^ 2) • D_vec 2 (r, q₀_fn y)
  let U₂_vec : ℝ → ℝ → Vec4 := fun r y => D_vec 1 (r, q₀_fn y)
  have hU₁_eq : ∀ {r : ℝ}, r ∈ Ioo (-r₀) r₀ → ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 →
      fderiv ℝ (Ψ₀ r) (q₀_fn y) (u₁_fn y) = U₁_vec r y := by
    intro r hr y hy
    have hu1_decomp : u₁_fn y = (-y) • basisVec3 0 + Real.sqrt (1 - y ^ 2) • basisVec3 2 := by
      ext i; fin_cases i <;> simp [u₁_fn, mkVec3, basisVec3, EuclideanSpace.single]
    rw [hu1_decomp, map_add, map_smul, map_smul,
        hD_eq 0 hr (hq₀_O y hy), hD_eq 2 hr (hq₀_O y hy)]
  have hU₂_eq : ∀ {r : ℝ}, r ∈ Ioo (-r₀) r₀ → ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 →
      fderiv ℝ (Ψ₀ r) (q₀_fn y) u₂_vec = U₂_vec r y := by
    intro r hr y hy
    have hu2_eq : u₂_vec = basisVec3 1 := by
      ext i; fin_cases i <;> simp [u₂_vec, mkVec3, basisVec3, EuclideanSpace.single]
    rw [hu2_eq, hD_eq 1 hr (hq₀_O y hy)]
  let K_gen : VecField4 := collarHorizonGen4 stationaryVec4 Z_col Ω_rot
  have hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S.g x μ ν) U :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).mono hU_sub
  have hK_sm : ContDiffOn ℝ (⊤ : ℕ∞) K_gen U :=
    contDiffOn_const.sub ((contDiffOn_const (c := Ω_rot)).smul hZ_sm)
  -- Smooth bilinear pairings on `(-r₀, r₀) × O_S2`
  let Ψ_ij : Fin 3 → Fin 3 → ℝ × Vec3 → ℝ := fun i j p =>
    bilinForm4 (S.g (Ψ₀ p.1 p.2)) (D_vec i p) (D_vec j p)
  let Φ_i : Fin 3 → ℝ × Vec3 → ℝ := fun i p =>
    bilinForm4 (S.g (Ψ₀ p.1 p.2)) (K_gen (Ψ₀ p.1 p.2)) (D_vec i p)
  have hΨ_ij_sm : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (Ψ_ij i j) (Ioo (-r₀) r₀ ×ˢ O_S2) := by
    intro i j
    unfold Ψ_ij bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hg_sm μ ν).comp hΨ₀_sm fun p hp => hΨ₀_U p.1 hp.1 p.2 hp.2).mul
        ((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hD_sm i))).mul
        ((EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hD_sm j))
  have hΦ_i_sm : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (Φ_i i) (Ioo (-r₀) r₀ ×ˢ O_S2) := by
    intro i
    unfold Φ_i bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((hg_sm μ ν).comp hΨ₀_sm fun p hp => hΨ₀_U p.1 hp.1 p.2 hp.2).mul
        (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hK_sm).comp hΨ₀_sm
          fun p hp => hΨ₀_U p.1 hp.1 p.2 hp.2)).mul
        ((EuclideanSpace.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hD_sm i))
  let gtilde11 : ℝ × ℝ → ℝ := fun p =>
    bilinForm4 (S.g (Ψ₀ p.1 (q₀_fn p.2))) (U₁_vec p.1 p.2) (U₁_vec p.1 p.2)
  let gtilde12 : ℝ × ℝ → ℝ := fun p =>
    bilinForm4 (S.g (Ψ₀ p.1 (q₀_fn p.2))) (U₁_vec p.1 p.2) (U₂_vec p.1 p.2)
  let gtilde22 : ℝ × ℝ → ℝ := fun p =>
    bilinForm4 (S.g (Ψ₀ p.1 (q₀_fn p.2))) (U₂_vec p.1 p.2) (U₂_vec p.1 p.2)
  let Δtilde : ℝ × ℝ → ℝ := fun p => gtilde11 p * gtilde22 p - (gtilde12 p) ^ 2
  have hBox_m_sub : Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1 → Set (ℝ × Vec3) := fun _ => Ioo (-r₀) r₀ ×ˢ O_S2
  have hpt_q0_maps : MapsTo (fun p : ℝ × ℝ => (p.1, q₀_fn p.2))
      (Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1) (Ioo (-r₀) r₀ ×ˢ O_S2) :=
    fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hq₀_O p.2 hp.2⟩
  have hpt_q0_cont : Continuous (fun p : ℝ × ℝ => (p.1, q₀_fn p.2)) :=
    continuous_fst.prodMk (hq₀_cont.comp continuous_snd)
  have hU₁_cont : ∀ μ : Fin 4,
      ContinuousOn (fun p : ℝ × ℝ => U₁_vec p.1 p.2 μ) (Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1) := by
    intro μ
    have hc0 : ContinuousOn (fun p : ℝ × ℝ => D_vec 0 (p.1, q₀_fn p.2) μ)
        (Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1) :=
      (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hD_sm 0)).continuousOn).comp
        hpt_q0_cont.continuousOn hpt_q0_maps
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => D_vec 2 (p.1, q₀_fn p.2) μ)
        (Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1) :=
      (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hD_sm 2)).continuousOn).comp
        hpt_q0_cont.continuousOn hpt_q0_maps
    exact ((continuous_snd.neg.continuousOn).mul hc0).add
      (((Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2))).continuousOn).mul hc2)
  have hU₂_cont : ∀ μ : Fin 4,
      ContinuousOn (fun p : ℝ × ℝ => U₂_vec p.1 p.2 μ) (Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1) :=
    fun μ =>
      (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn (hD_sm 1)).continuousOn).comp
        hpt_q0_cont.continuousOn hpt_q0_maps
  have hg_q0_cont : ∀ μ ν : Fin 4,
      ContinuousOn (fun p : ℝ × ℝ => S.g (Ψ₀ p.1 (q₀_fn p.2)) μ ν)
        (Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1) :=
    fun μ ν =>
      (((hg_sm μ ν).comp hΨ₀_sm fun p hp => hΨ₀_U p.1 hp.1 p.2 hp.2).continuousOn).comp
        hpt_q0_cont.continuousOn hpt_q0_maps
  have hgt11_cont : ContinuousOn gtilde11 (Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((hg_q0_cont μ ν).mul (hU₁_cont μ)).mul (hU₁_cont ν)
  have hgt12_cont : ContinuousOn gtilde12 (Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((hg_q0_cont μ ν).mul (hU₁_cont μ)).mul (hU₂_cont ν)
  have hgt22_cont : ContinuousOn gtilde22 (Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((hg_q0_cont μ ν).mul (hU₂_cont μ)).mul (hU₂_cont ν)
  have hΔtilde_cont : ContinuousOn Δtilde (Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1) :=
    (hgt11_cont.mul hgt22_cont).sub (hgt12_cont.pow 2)
  -- Evaluate `gtilde11, gtilde12, gtilde22, Δtilde` at `r = 0` across `y ∈ [-1, 1]` via `hNHEK`
  have hu1_orth : ∀ y ∈ Icc (-1 : ℝ) 1, @inner ℝ Vec3 _ (q₀_fn y) (u₁_fn y) = 0 := by
    intro y _; rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    simp [q₀_fn, u₁_fn, mkVec3]; ring
  have hu2_orth : ∀ y ∈ Icc (-1 : ℝ) 1, @inner ℝ Vec3 _ (q₀_fn y) u₂_vec = 0 := by
    intro y _; rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    simp [q₀_fn, u₂_vec, mkVec3]
  have h0_r0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
  have hNHEK_at0 : ∀ y ∈ Icc (-1 : ℝ) 1,
      gtilde11 (0, y) = a₀ ^ 2 * (1 + y ^ 2) ∧
      gtilde12 (0, y) = 0 ∧
      gtilde22 (0, y) = 4 * a₀ ^ 2 / (1 + y ^ 2) ∧
      Δtilde (0, y) = 4 * a₀ ^ 4 := by
    intro y hy
    have hsq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 :=
      Real.sq_sqrt (by nlinarith [hy.1, hy.2])
    have hmul_sq : Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) = 1 - y ^ 2 :=
      Real.mul_self_sqrt (by nlinarith [hy.1, hy.2])
    have hy1_pos : 0 < 1 + y ^ 2 := by positivity
    have h11 : gtilde11 (0, y) = a₀ ^ 2 * (1 + y ^ 2) := by
      dsimp [gtilde11]
      rw [← hU₁_eq h0_r0 hy, hNHEK (q₀_fn y) (hq₀_S2 y hy) (u₁_fn y) (u₁_fn y)
        (hu1_orth y hy) (hu1_orth y hy)]
      rw [vec3_inner_eq_sum, Fin.sum_univ_three]
      simp only [q₀_fn, u₁_fn, mkVec3_zero, mkVec3_one, mkVec3_two]
      rw [hmul_sq]; ring
    have h12 : gtilde12 (0, y) = 0 := by
      dsimp [gtilde12]
      rw [← hU₁_eq h0_r0 hy, ← hU₂_eq h0_r0 hy,
          hNHEK (q₀_fn y) (hq₀_S2 y hy) (u₁_fn y) u₂_vec (hu1_orth y hy) (hu2_orth y hy)]
      rw [vec3_inner_eq_sum, Fin.sum_univ_three]
      simp only [q₀_fn, u₁_fn, u₂_vec, mkVec3_zero, mkVec3_one, mkVec3_two]
      ring
    have h22 : gtilde22 (0, y) = 4 * a₀ ^ 2 / (1 + y ^ 2) := by
      dsimp [gtilde22]
      rw [← hU₂_eq h0_r0 hy,
          hNHEK (q₀_fn y) (hq₀_S2 y hy) u₂_vec u₂_vec (hu2_orth y hy) (hu2_orth y hy)]
      rw [vec3_inner_eq_sum, Fin.sum_univ_three]
      simp only [q₀_fn, u₂_vec, mkVec3_zero, mkVec3_one, mkVec3_two]
      field_simp [hy1_pos.ne']
      nlinarith [hsq]
    refine ⟨h11, h12, h22, ?_⟩
    dsimp [Δtilde]
    rw [h11, h12, h22]
    field_simp [hy1_pos.ne']
    ring
  -- Compactness of `{0} × [-1, 1]` yields `r_m1 ∈ (0, r_m]` with uniform bounds on `gtilde22` and `Δtilde`
  have hGood_at0 : ∀ y ∈ Icc (-1 : ℝ) 1,
      a₀ ^ 2 < gtilde22 (0, y) ∧ gtilde22 (0, y) < 5 * a₀ ^ 2 ∧ 2 * a₀ ^ 4 < Δtilde (0, y) := by
    intro y hy
    rcases hNHEK_at0 y hy with ⟨_, _, h22, hΔ⟩
    rw [h22, hΔ]
    have hy2_le : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hy1_pos : 0 < 1 + y ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hy1_pos]; nlinarith [sq_pos_of_pos ha₀, hy2_le]
    · rw [div_lt_iff₀ hy1_pos]; nlinarith [sq_pos_of_pos ha₀, sq_nonneg y]
    · nlinarith [pow_pos ha₀ 4]
  have hex_rm1 : ∃ r_m1 : ℝ, 0 < r_m1 ∧ r_m1 ≤ r_m ∧
      ∀ r ∈ Icc (-r_m1) r_m1, ∀ y ∈ Icc (-1 : ℝ) 1,
        a₀ ^ 2 ≤ gtilde22 (r, y) ∧ gtilde22 (r, y) ≤ 5 * a₀ ^ 2 ∧ 2 * a₀ ^ 4 ≤ Δtilde (r, y) := by
    let Box := Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1
    let Bad : Set (ℝ × ℝ) :=
      {p ∈ Box | gtilde22 p ≤ a₀ ^ 2} ∪
      ({p ∈ Box | 5 * a₀ ^ 2 ≤ gtilde22 p} ∪ {p ∈ Box | Δtilde p ≤ 2 * a₀ ^ 4})
    have hBox_cpt : IsCompact Box := isCompact_Icc.prod isCompact_Icc
    have hcl1 : IsCompact {p ∈ Box | gtilde22 p ≤ a₀ ^ 2} := by
      obtain ⟨F, hF_cl, hF_eq⟩ := continuousOn_iff_isClosed.mp hgt22_cont (Iic (a₀ ^ 2)) isClosed_Iic
      have heq : {p ∈ Box | gtilde22 p ≤ a₀ ^ 2} = F ∩ Box := by
        ext p; constructor
        · intro hp; have hm : p ∈ gtilde22 ⁻¹' Iic (a₀ ^ 2) ∩ Box := ⟨hp.2, hp.1⟩; rwa [hF_eq] at hm
        · intro hp; rw [← hF_eq] at hp; exact ⟨hp.2, hp.1⟩
      rw [heq]; exact hBox_cpt.inter_left hF_cl
    have hcl2 : IsCompact {p ∈ Box | 5 * a₀ ^ 2 ≤ gtilde22 p} := by
      obtain ⟨F, hF_cl, hF_eq⟩ := continuousOn_iff_isClosed.mp hgt22_cont (Ici (5 * a₀ ^ 2)) isClosed_Ici
      have heq : {p ∈ Box | 5 * a₀ ^ 2 ≤ gtilde22 p} = F ∩ Box := by
        ext p; constructor
        · intro hp; have hm : p ∈ gtilde22 ⁻¹' Ici (5 * a₀ ^ 2) ∩ Box := ⟨hp.2, hp.1⟩; rwa [hF_eq] at hm
        · intro hp; rw [← hF_eq] at hp; exact ⟨hp.2, hp.1⟩
      rw [heq]; exact hBox_cpt.inter_left hF_cl
    have hcl3 : IsCompact {p ∈ Box | Δtilde p ≤ 2 * a₀ ^ 4} := by
      obtain ⟨F, hF_cl, hF_eq⟩ := continuousOn_iff_isClosed.mp hΔtilde_cont (Iic (2 * a₀ ^ 4)) isClosed_Iic
      have heq : {p ∈ Box | Δtilde p ≤ 2 * a₀ ^ 4} = F ∩ Box := by
        ext p; constructor
        · intro hp; have hm : p ∈ Δtilde ⁻¹' Iic (2 * a₀ ^ 4) ∩ Box := ⟨hp.2, hp.1⟩; rwa [hF_eq] at hm
        · intro hp; rw [← hF_eq] at hp; exact ⟨hp.2, hp.1⟩
      rw [heq]; exact hBox_cpt.inter_left hF_cl
    have hBad_cpt : IsCompact Bad := hcl1.union (hcl2.union hcl3)
    by_cases hne : Bad.Nonempty
    · obtain ⟨⟨r_min, y_min⟩, hp_min, hmin⟩ := hBad_cpt.exists_isMinOn hne
        (continuous_abs.comp continuous_fst).continuousOn
      have hr_pos : 0 < |r_min| := by
        refine abs_pos.mpr fun h0 => ?_
        subst h0
        have hy_mem : y_min ∈ Icc (-1 : ℝ) 1 := by
          rcases hp_min with h | h | h <;> exact h.1.2
        have hg0 := hGood_at0 y_min hy_mem
        rcases hp_min with h | h | h
        · linarith [h.2, hg0.1]
        · linarith [h.2, hg0.2.1]
        · linarith [h.2, hg0.2.2]
      let r_m1 : ℝ := min r_m (|r_min| / 2)
      refine ⟨r_m1, lt_min hr_m_pos (half_pos hr_pos), min_le_left _ _, fun r hr y hy => ?_⟩
      have hnot_bad : (r, y) ∉ Bad := by
        intro hbad
        have hle1 : |r_min| ≤ |r| := hmin hbad
        have hle2 : |r| ≤ |r_min| / 2 :=
          le_trans (abs_le.mpr hr) (min_le_right _ _)
        linarith
      have hbox_mem : (r, y) ∈ Box :=
        ⟨⟨le_trans (neg_le_neg (min_le_left _ _)) hr.1, le_trans hr.2 (min_le_left _ _)⟩, hy⟩
      refine ⟨?_, ?_, ?_⟩
      · by_contra hlt; push Not at hlt; exact hnot_bad (Or.inl ⟨hbox_mem, hlt.le⟩)
      · by_contra hlt; push Not at hlt; exact hnot_bad (Or.inr (Or.inl ⟨hbox_mem, hlt.le⟩))
      · by_contra hlt; push Not at hlt; exact hnot_bad (Or.inr (Or.inr ⟨hbox_mem, hlt.le⟩))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨r_m, hr_m_pos, le_rfl, fun r hr y hy => ?_⟩
      have hnot_bad : (r, y) ∉ Bad := by rw [hne]; exact Set.notMem_empty _
      have hbox_mem : (r, y) ∈ Box := ⟨hr, hy⟩
      refine ⟨?_, ?_, ?_⟩
      · by_contra hlt; push Not at hlt; exact hnot_bad (Or.inl ⟨hbox_mem, hlt.le⟩)
      · by_contra hlt; push Not at hlt; exact hnot_bad (Or.inr (Or.inl ⟨hbox_mem, hlt.le⟩))
      · by_contra hlt; push Not at hlt; exact hnot_bad (Or.inr (Or.inr ⟨hbox_mem, hlt.le⟩))
  obtain ⟨r_m1, hr_m1_pos, hr_m1_le, hgt_bds⟩ := hex_rm1
  have hr_m1_lt_r0 : r_m1 < r₀ := lt_of_le_of_lt hr_m1_le hr_m_lt_r0
  -- Uniform `r`-first and `r`-second derivative bounds on compact `[-r_m1, r_m1] × unitSphere2`
  let dR : (ℝ × Vec3 → ℝ) → ℝ × Vec3 → ℝ :=
    fun F p => fderiv ℝ F p ((1 : ℝ), (0 : Vec3))
  have hdR_sm : ∀ {F : ℝ × Vec3 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r₀) r₀ ×ˢ O_S2) →
      ContDiffOn ℝ (⊤ : ℕ∞) (dR F) (Ioo (-r₀) r₀ ×ˢ O_S2) :=
    fun hF =>
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Vec3))).contDiff.comp_contDiffOn
        (hF.fderiv_of_isOpen hOpenP0 (by simp)))
  have hdR_hasDerivAt : ∀ {F : ℝ × Vec3 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r₀) r₀ ×ˢ O_S2) →
      ∀ {r : ℝ}, r ∈ Ioo (-r₀) r₀ → ∀ {q : Vec3}, q ∈ O_S2 →
      HasDerivAt (fun s : ℝ => F (s, q)) (dR F (r, q)) r := by
    intro F hF r hr q hq
    have hd : DifferentiableAt ℝ F (r, q) :=
      ((hF.contDiffAt (hOpenP0.mem_nhds ⟨hr, hq⟩)).of_le (by simp)).differentiableAt one_ne_zero
    have hγ : HasDerivAt (fun s : ℝ => (s, q)) ((1 : ℝ), (0 : Vec3)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r q)
    exact hd.hasFDerivAt.comp_hasDerivAt r hγ
  have hS2_cpt : IsCompact unitSphere2 := by
    have heq : unitSphere2 = Metric.sphere (0 : Vec3) 1 := by ext z; simp [unitSphere2]
    rw [heq]; exact isCompact_sphere (0 : Vec3) 1
  let K_cyl : Set (ℝ × Vec3) := Icc (-r_m1) r_m1 ×ˢ unitSphere2
  have hK_cyl_cpt : IsCompact K_cyl := isCompact_Icc.prod hS2_cpt
  have hK_cyl_sub : K_cyl ⊆ Ioo (-r₀) r₀ ×ˢ O_S2 :=
    Set.prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩) hS2_O
  have hex_ub : ∀ {F : ℝ × Vec3 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r₀) r₀ ×ˢ O_S2) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (-r_m1) r_m1, ∀ q ∈ unitSphere2, |F (r, q)| ≤ M := by
    intro F hF
    have hne : K_cyl.Nonempty :=
      ⟨(0, mkVec3 1 0 0), ⟨by linarith, by linarith⟩, by
        change ‖mkVec3 1 0 0‖ = 1
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three, mkVec3]⟩
    obtain ⟨p_max, _, hmax⟩ := hK_cyl_cpt.exists_isMaxOn hne
      (continuous_abs.comp_continuousOn (hF.continuousOn.mono hK_cyl_sub))
    exact ⟨|F p_max|, abs_nonneg _, fun r hr q hq => hmax ⟨hr, hq⟩⟩
  -- Extract single bound `M_tot ≥ 1` bounding all `|dR (Φ_i i)|`, `|dR (dR (Φ_i i))|`, and `|dR (Ψ_ij i j)|`
  have hex_Mtot : ∃ M_tot : ℝ, 1 ≤ M_tot ∧
      (∀ i : Fin 3, ∀ r ∈ Icc (-r_m1) r_m1, ∀ q ∈ unitSphere2,
        |dR (Φ_i i) (r, q)| ≤ M_tot ∧ |dR (dR (Φ_i i)) (r, q)| ≤ M_tot) ∧
      (∀ i j : Fin 3, ∀ r ∈ Icc (-r_m1) r_m1, ∀ q ∈ unitSphere2,
        |dR (Ψ_ij i j) (r, q)| ≤ M_tot) := by
    choose M1 _ hM1 using fun i : Fin 3 => hex_ub (hdR_sm (hΦ_i_sm i))
    choose M2 _ hM2 using fun i : Fin 3 => hex_ub (hdR_sm (hdR_sm (hΦ_i_sm i)))
    choose M3 _ hM3 using fun p : Fin 3 × Fin 3 => hex_ub (hdR_sm (hΨ_ij_sm p.1 p.2))
    let M_tot : ℝ := 1 + (∑ i : Fin 3, (M1 i + M2 i)) + (∑ p : Fin 3 × Fin 3, M3 p)
    have hM1_nn : ∀ i : Fin 3, 0 ≤ M1 i := fun i =>
      le_trans (abs_nonneg _) (hM1 i 0 ⟨by linarith, by linarith⟩ (mkVec3 0 0 1)
        (by change ‖mkVec3 0 0 1‖ = 1; rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, mkVec3]))
    have hM2_nn : ∀ i : Fin 3, 0 ≤ M2 i := fun i =>
      le_trans (abs_nonneg _) (hM2 i 0 ⟨by linarith, by linarith⟩ (mkVec3 0 0 1)
        (by change ‖mkVec3 0 0 1‖ = 1; rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, mkVec3]))
    have hM3_nn : ∀ p : Fin 3 × Fin 3, 0 ≤ M3 p := fun p =>
      le_trans (abs_nonneg _) (hM3 p 0 ⟨by linarith, by linarith⟩ (mkVec3 0 0 1)
        (by change ‖mkVec3 0 0 1‖ = 1; rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, mkVec3]))
    refine ⟨M_tot, ?_, fun i r hr q hq => ⟨?_, ?_⟩, fun i j r hr q hq => ?_⟩
    · have hs1 : 0 ≤ ∑ i : Fin 3, (M1 i + M2 i) :=
        Finset.sum_nonneg fun i _ => add_nonneg (hM1_nn i) (hM2_nn i)
      have hs2 : 0 ≤ ∑ p : Fin 3 × Fin 3, M3 p :=
        Finset.sum_nonneg fun p _ => hM3_nn p
      dsimp [M_tot]; linarith
    · have hle_sum : M1 i ≤ ∑ k : Fin 3, (M1 k + M2 k) :=
        le_trans (le_add_of_nonneg_right (hM2_nn i))
          (Finset.single_le_sum (fun k _ => add_nonneg (hM1_nn k) (hM2_nn k)) (Finset.mem_univ i))
      have hs2 : 0 ≤ ∑ p : Fin 3 × Fin 3, M3 p := Finset.sum_nonneg fun p _ => hM3_nn p
      dsimp [M_tot]; linarith [hM1 i r hr q hq]
    · have hle_sum : M2 i ≤ ∑ k : Fin 3, (M1 k + M2 k) :=
        le_trans (le_add_of_nonneg_left (hM1_nn i))
          (Finset.single_le_sum (fun k _ => add_nonneg (hM1_nn k) (hM2_nn k)) (Finset.mem_univ i))
      have hs2 : 0 ≤ ∑ p : Fin 3 × Fin 3, M3 p := Finset.sum_nonneg fun p _ => hM3_nn p
      dsimp [M_tot]; linarith [hM2 i r hr q hq]
    · have hle_sum : M3 (i, j) ≤ ∑ p : Fin 3 × Fin 3, M3 p :=
        Finset.single_le_sum (fun p _ => hM3_nn p) (Finset.mem_univ (i, j))
      have hs1 : 0 ≤ ∑ k : Fin 3, (M1 k + M2 k) :=
        Finset.sum_nonneg fun k _ => add_nonneg (hM1_nn k) (hM2_nn k)
      dsimp [M_tot]; linarith [hM3 (i, j) r hr q hq]
  obtain ⟨M_tot, hM_ge1, hM_Φ, hM_Ψ⟩ := hex_Mtot
  -- Choose `r_orb` small enough to dominate the `O(r⁴)` cross-term by `a₀⁸ r²`
  let C_rem : ℝ := 5 * a₀ ^ 2 * M_tot + 2 * M_tot ^ 2
  have hC_rem_pos : 0 < C_rem := by dsimp [C_rem]; positivity
  let r_orb : ℝ := min r_m1 (a₀ ^ 4 / (2 * C_rem))
  have hr_orb_pos : 0 < r_orb := lt_min hr_m1_pos (by positivity)
  have hr_orb_le_rm1 : r_orb ≤ r_m1 := min_le_left _ _
  have hr_orb_le_r1 : r_orb ≤ r₁ := le_trans hr_orb_le_rm1 (le_trans hr_m1_le hr_m_lt_r1.le)
  -- Helper: MVT bounds for `g(K, U₁_vec)`, `g(K, U₂_vec)`, and `gtilde12` on `[-r_m1, r_m1] × [-1, 1]`
  have h_mvt_bounds : ∀ r ∈ Icc (-r_m1) r_m1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |bilinForm4 (S.g (Ψ₀ r (q₀_fn y))) (K_gen (Ψ₀ r (q₀_fn y))) (U₁_vec r y)| ≤ M_tot * r ^ 2 ∧
      |bilinForm4 (S.g (Ψ₀ r (q₀_fn y))) (K_gen (Ψ₀ r (q₀_fn y))) (U₂_vec r y)| ≤ M_tot * |r| ∧
      |gtilde12 (r, y)| ≤ 2 * M_tot * |r| := by
    intro r hr y hy
    have hq_S2 : q₀_fn y ∈ unitSphere2 := hq₀_S2 y hy
    have hq_O : q₀_fn y ∈ O_S2 := hq₀_O y hy
    have hy_abs : |y| ≤ 1 := abs_le.mpr hy
    have hsy_le : Real.sqrt (1 - y ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [sq_nonneg y]
    have hsum_coeff : |-y| + |Real.sqrt (1 - y ^ 2)| ≤ 2 := by
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]; linarith
    -- 1. `|g(K, U₁_vec)| ≤ M_tot * r ^ 2`
    let fK1 : ℝ → ℝ := fun s => (-y) * Φ_i 0 (s, q₀_fn y) + Real.sqrt (1 - y ^ 2) * Φ_i 2 (s, q₀_fn y)
    let fK1' : ℝ → ℝ := fun s =>
      (-y) * dR (Φ_i 0) (s, q₀_fn y) + Real.sqrt (1 - y ^ 2) * dR (Φ_i 2) (s, q₀_fn y)
    let fK1'' : ℝ → ℝ := fun s =>
      (-y) * dR (dR (Φ_i 0)) (s, q₀_fn y) + Real.sqrt (1 - y ^ 2) * dR (dR (Φ_i 2)) (s, q₀_fn y)
    have hfK1_eq : ∀ s ∈ Ioo (-r₀) r₀,
        bilinForm4 (S.g (Ψ₀ s (q₀_fn y))) (K_gen (Ψ₀ s (q₀_fn y))) (U₁_vec s y) = fK1 s := by
      intro s _
      dsimp [U₁_vec, fK1, Φ_i]
      unfold bilinForm4
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    have hfK1_d1 : ∀ s ∈ Icc (-r_m1) r_m1, HasDerivAt fK1 (fK1' s) s := by
      intro s hs
      have hs0 : s ∈ Ioo (-r₀) r₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ((hdR_hasDerivAt (hΦ_i_sm 0) hs0 hq_O).const_mul (-y)).add
        ((hdR_hasDerivAt (hΦ_i_sm 2) hs0 hq_O).const_mul (Real.sqrt (1 - y ^ 2)))
    have hfK1_d2 : ∀ s ∈ Icc (-r_m1) r_m1, HasDerivAt fK1' (fK1'' s) s := by
      intro s hs
      have hs0 : s ∈ Ioo (-r₀) r₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ((hdR_hasDerivAt (hdR_sm (hΦ_i_sm 0)) hs0 hq_O).const_mul (-y)).add
        ((hdR_hasDerivAt (hdR_sm (hΦ_i_sm 2)) hs0 hq_O).const_mul (Real.sqrt (1 - y ^ 2)))
    have hfK1_0 : fK1 0 = 0 := by
      rw [← hfK1_eq 0 h0_r0, ← hU₁_eq h0_r0 hy]
      exact horizon_gen_orth_psi0 hOpenU hOpen_O hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hK_norm hq_O _
    have hfK1'_0 : fK1' 0 = 0 := by
      have hcross : (q₀_fn y) 0 * (u₁_fn y) 1 - (q₀_fn y) 1 * (u₁_fn y) 0 = 0 := by
        simp [q₀_fn, u₁_fn, mkVec3]
      have hmer := hMerid_deriv (q₀_fn y) hq_S2 (u₁_fn y) (hu1_orth y hy) hcross
      have hev : (fun s => bilinForm4 (S.g (Ψ₀ s (q₀_fn y))) (K_gen (Ψ₀ s (q₀_fn y)))
          (fderiv ℝ (Ψ₀ s) (q₀_fn y) (u₁_fn y))) =ᶠ[𝓝 0] fK1 := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_r0] with s hs
        rw [hU₁_eq hs hy, hfK1_eq s hs]
      have hd0 : HasDerivAt fK1 0 0 := hmer.congr_of_eventuallyEq hev.symm
      exact (hfK1_d1 0 ⟨by linarith, by linarith⟩).unique hd0
    have hfK1''_bd : ∀ s ∈ Icc (-r_m1) r_m1, |fK1'' s| ≤ 2 * M_tot := by
      intro s hs
      dsimp [fK1'']
      calc |(-y) * dR (dR (Φ_i 0)) (s, q₀_fn y) +
              Real.sqrt (1 - y ^ 2) * dR (dR (Φ_i 2)) (s, q₀_fn y)|
          ≤ |-y| * |dR (dR (Φ_i 0)) (s, q₀_fn y)| +
              |Real.sqrt (1 - y ^ 2)| * |dR (dR (Φ_i 2)) (s, q₀_fn y)| := by
              simpa [abs_mul] using abs_add_le
                ((-y) * dR (dR (Φ_i 0)) (s, q₀_fn y))
                (Real.sqrt (1 - y ^ 2) * dR (dR (Φ_i 2)) (s, q₀_fn y))
        _ ≤ |-y| * M_tot + |Real.sqrt (1 - y ^ 2)| * M_tot :=
              add_le_add
                (mul_le_mul_of_nonneg_left (hM_Φ 0 s hs _ hq_S2).2 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (hM_Φ 2 s hs _ hq_S2).2 (abs_nonneg _))
        _ = (|-y| + |Real.sqrt (1 - y ^ 2)|) * M_tot := by ring
        _ ≤ 2 * M_tot := mul_le_mul_of_nonneg_right hsum_coeff (by linarith)
    have hfK1'_bd := (mvt_abs_le_mul_abs hr_m1_pos.le (by linarith) hfK1_d2 hfK1'_0 hfK1''_bd).1
    have hfK1_bd := mvt_abs_le_pow_succ fK1 fK1' 1 hr_m1_pos.le (by linarith : 0 ≤ M_tot)
      hfK1_d1 hfK1_0
      (fun s hs => by simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using hfK1'_bd s hs) r hr
    -- 2. `|g(K, U₂_vec)| ≤ M_tot * |r|`
    let fK2 : ℝ → ℝ := fun s => Φ_i 1 (s, q₀_fn y)
    have hfK2_d1 : ∀ s ∈ Icc (-r_m1) r_m1, HasDerivAt fK2 (dR (Φ_i 1) (s, q₀_fn y)) s := by
      intro s hs
      exact hdR_hasDerivAt (hΦ_i_sm 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩ hq_O
    have hfK2_0 : fK2 0 = 0 := by
      dsimp [fK2, Φ_i]
      rw [← hD_eq 1 h0_r0 hq_O]
      exact horizon_gen_orth_psi0 hOpenU hOpen_O hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hK_norm hq_O _
    have hfK2_bd := (mvt_abs_le_mul_abs hr_m1_pos.le (by linarith : 0 ≤ M_tot) hfK2_d1 hfK2_0
      (fun s hs => (hM_Φ 1 s hs _ hq_S2).1)).1 r hr
    -- 3. `|gtilde12 (r, y)| ≤ 2 * M_tot * |r|`
    let fg12 : ℝ → ℝ := fun s =>
      (-y) * Ψ_ij 0 1 (s, q₀_fn y) + Real.sqrt (1 - y ^ 2) * Ψ_ij 2 1 (s, q₀_fn y)
    let fg12' : ℝ → ℝ := fun s =>
      (-y) * dR (Ψ_ij 0 1) (s, q₀_fn y) + Real.sqrt (1 - y ^ 2) * dR (Ψ_ij 2 1) (s, q₀_fn y)
    have hfg12_eq : ∀ s : ℝ, gtilde12 (s, y) = fg12 s := by
      intro s
      dsimp [gtilde12, U₁_vec, U₂_vec, fg12, Ψ_ij]
      unfold bilinForm4
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    have hfg12_d1 : ∀ s ∈ Icc (-r_m1) r_m1, HasDerivAt fg12 (fg12' s) s := by
      intro s hs
      have hs0 : s ∈ Ioo (-r₀) r₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ((hdR_hasDerivAt (hΨ_ij_sm 0 1) hs0 hq_O).const_mul (-y)).add
        ((hdR_hasDerivAt (hΨ_ij_sm 2 1) hs0 hq_O).const_mul (Real.sqrt (1 - y ^ 2)))
    have hfg12_0 : fg12 0 = 0 := by rw [← hfg12_eq 0]; exact (hNHEK_at0 y hy).2.1
    have hfg12'_bd : ∀ s ∈ Icc (-r_m1) r_m1, |fg12' s| ≤ 2 * M_tot := by
      intro s hs
      dsimp [fg12']
      calc |(-y) * dR (Ψ_ij 0 1) (s, q₀_fn y) +
              Real.sqrt (1 - y ^ 2) * dR (Ψ_ij 2 1) (s, q₀_fn y)|
          ≤ |-y| * |dR (Ψ_ij 0 1) (s, q₀_fn y)| +
              |Real.sqrt (1 - y ^ 2)| * |dR (Ψ_ij 2 1) (s, q₀_fn y)| := by
              simpa [abs_mul] using abs_add_le
                ((-y) * dR (Ψ_ij 0 1) (s, q₀_fn y))
                (Real.sqrt (1 - y ^ 2) * dR (Ψ_ij 2 1) (s, q₀_fn y))
        _ ≤ |-y| * M_tot + |Real.sqrt (1 - y ^ 2)| * M_tot :=
              add_le_add
                (mul_le_mul_of_nonneg_left (hM_Ψ 0 1 s hs _ hq_S2) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (hM_Ψ 2 1 s hs _ hq_S2) (abs_nonneg _))
        _ = (|-y| + |Real.sqrt (1 - y ^ 2)|) * M_tot := by ring
        _ ≤ 2 * M_tot := mul_le_mul_of_nonneg_right hsum_coeff (by linarith)
    have hfg12_bd := (mvt_abs_le_mul_abs hr_m1_pos.le (by linarith) hfg12_d1 hfg12_0 hfg12'_bd).1 r hr
    have hr0_mem : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [show (1 + 1 : ℕ) = 2 from rfl, sq_abs] at hfK1_bd
    rw [hfK1_eq r hr0_mem, hfg12_eq r]
    exact ⟨hfK1_bd, hfK2_bd, hfg12_bd⟩
  -- Core meridian contravariant identity for `r ∈ (-r_m1, r_m1)` and `y ∈ (-1, 1)`
  have h_corot_meridian : ∀ {r : ℝ}, r ∈ Ioo (-r_m1) r_m1 → ∀ {y : ℝ}, y ∈ Ioo (-1 : ℝ) 1 →
      let q₀ := q₀_fn y
      let x := Ψ₀ r q₀
      let Γ₀ := Γ_DL (Ψ₀ 0 q₀)
      let g_KU1 := bilinForm4 (S.g x) (K_gen x) (U₁_vec r y)
      let g_KU2 := bilinForm4 (S.g x) (K_gen x) (U₂_vec r y)
      Γ₀ ^ 2 * gradNormSq4 S.g r_fn x =
        (gtilde22 (r, y) * g_KU1 ^ 2 - 2 * gtilde12 (r, y) * g_KU1 * g_KU2 +
          gtilde11 (r, y) * g_KU2 ^ 2) / Δtilde (r, y) -
          quadForm4 (S.g x) (K_gen x) ∧
      (r ≠ 0 →
        Δtilde (r, y) * orbitAreaInvariant4 stationaryVec4 Z_col S.g x =
          (1 - y ^ 2) *
            (gtilde22 (r, y) * Γ₀ ^ 2 * Δtilde (r, y) * gradNormSq4 S.g r_fn x -
              (gtilde22 (r, y) * g_KU1 - gtilde12 (r, y) * g_KU2) ^ 2)) := by
    intro r hr y hy
    have hr_cc : r ∈ Icc (-r_m1) r_m1 := ⟨hr.1.le, hr.2.le⟩
    have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hr0 : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hq_S2 : q₀_fn y ∈ unitSphere2 := hq₀_S2 y hy_cc
    have hq_O : q₀_fn y ∈ O_S2 := hq₀_O y hy_cc
    have hchart0 : sphereChart2 y 0 = q₀_fn y := by
      ext i; fin_cases i <;> simp [sphereChart2, q₀_fn, mkVec3]
    have hdy0 : sphereChartDy3 y 0 = (1 / Real.sqrt (1 - y ^ 2)) • u₁_fn y := by
      ext i; fin_cases i <;> simp [sphereChartDy3, u₁_fn, mkVec3]
    have hdp0 : sphereChartDphi3 y 0 = Real.sqrt (1 - y ^ 2) • u₂_vec := by
      ext i; fin_cases i <;> simp [sphereChartDphi3, sphereAzimuthVec3, u₂_vec, mkVec3]
    have hdp0_az : sphereChartDphi3 y 0 = mkVec3 (-(q₀_fn y) 1) ((q₀_fn y) 0) 0 := by
      ext i; fin_cases i <;> simp [sphereChartDphi3, sphereAzimuthVec3, q₀_fn, mkVec3]
    let s_y : ℝ := Real.sqrt (1 - y ^ 2)
    have hsy_pos : 0 < s_y := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
    have hsy_ne : s_y ≠ 0 := hsy_pos.ne'
    have hsy_sq : s_y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
    let x : Vec4 := Ψ₀ r (q₀_fn y)
    have hxU : x ∈ U := hΨ₀_U r hr0 (q₀_fn y) hq_O
    have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := hU_sub hxU
    have hlor := S.horizon_data.vacuum.lorentzian x hxΩ
    let Vy : Vec4 := fderiv ℝ (Ψ₀ r) (sphereChart2 y 0) (sphereChartDy3 y 0)
    let Vp : Vec4 := fderiv ℝ (Ψ₀ r) (sphereChart2 y 0) (sphereChartDphi3 y 0)
    have hVy_eq : Vy = (1 / s_y) • U₁_vec r y := by
      dsimp [Vy, s_y]
      rw [hchart0, hdy0, map_smul, hU₁_eq hr0 hy_cc]
    have hVp_eq : Vp = s_y • U₂_vec r y := by
      dsimp [Vp, s_y]
      rw [hchart0, hdp0, map_smul, hU₂_eq hr0 hy_cc]
    have hVp_Z : Vp = Z_col x := by
      dsimp [Vp, x]
      rw [hchart0, hdp0_az]
      exact psi0_fderiv_azimuth_eq_Z_ci hOpen_O hΦZ_gen hΨ₀_sm hΨ₀_U hΨ₀_eq hr0 hq_O
    let Γ₀ : ℝ := Γ_DL (Ψ₀ 0 (q₀_fn y))
    have hΓ₀_val : Γ₀ = a₀ ^ 2 * (1 + y ^ 2) := by
      dsimp [Γ₀]; simpa [q₀_fn] using hΓ_nhek (q₀_fn y) hq_S2
    have hΓ₀_pos : 0 < Γ₀ := by rw [hΓ₀_val]; positivity
    have hΓ₀_ne : Γ₀ ≠ 0 := hΓ₀_pos.ne'
    let g₁₁ : ℝ := quadForm4 (S.g x) Vy
    let g₁₂ : ℝ := bilinForm4 (S.g x) Vy Vp
    let g₂₂ : ℝ := quadForm4 (S.g x) Vp
    have hg11_eq : g₁₁ = (1 / s_y ^ 2) * gtilde11 (r, y) := by
      dsimp [g₁₁, gtilde11, x]; rw [hVy_eq]
      unfold quadForm4 bilinForm4
      simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    have hg12_eq : g₁₂ = gtilde12 (r, y) := by
      dsimp [g₁₂, gtilde12, x]; rw [hVy_eq, hVp_eq]
      unfold bilinForm4
      simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      field_simp [hsy_ne]
    have hg22_eq : g₂₂ = s_y ^ 2 * gtilde22 (r, y) := by
      dsimp [g₂₂, gtilde22, x]; rw [hVp_eq]
      unfold quadForm4 bilinForm4
      simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    have hΔ_eq : g₁₁ * g₂₂ - g₁₂ ^ 2 = Δtilde (r, y) := by
      rw [hg11_eq, hg12_eq, hg22_eq]; dsimp [Δtilde]; field_simp [hsy_ne]
    have hΔ_ge : 2 * a₀ ^ 4 ≤ Δtilde (r, y) := (hgt_bds r hr_cc y hy_cc).2.2
    have hΔ_pos : 0 < Δtilde (r, y) := lt_of_lt_of_le (by positivity) hΔ_ge
    have hΔ_ne : g₁₁ * g₂₂ - g₁₂ ^ 2 ≠ 0 := by rw [hΔ_eq]; exact hΔ_pos.ne'
    let g_KU1 : ℝ := bilinForm4 (S.g x) (K_gen x) (U₁_vec r y)
    let g_KU2 : ℝ := bilinForm4 (S.g x) (K_gen x) (U₂_vec r y)
    have hgKy_eq : bilinForm4 (S.g x) (K_gen x) Vy = (1 / s_y) * g_KU1 := by
      dsimp [g_KU1]; rw [hVy_eq]
      unfold bilinForm4; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    have hgKp_eq : bilinForm4 (S.g x) (K_gen x) Vp = s_y * g_KU2 := by
      dsimp [g_KU2]; rw [hVp_eq]
      unfold bilinForm4; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    let F_v : ℝ := if r = 0 then 0 else quadForm4 (S.g x) (K_gen x) / r ^ 2
    let h₁_v : ℝ := if r = 0 then 0 else bilinForm4 (S.g x) (K_gen x) Vy / r
    let h₂_v : ℝ := if r = 0 then 0 else bilinForm4 (S.g x) (K_gen x) Vp / r
    have hx_chart : Ψ₀ r (sphereChart2 y 0) = x := by rw [hchart0]
    have hΓ_chart : Γ_DL (Ψ₀ 0 (sphereChart2 y 0)) = Γ₀ := by rw [hchart0]
    have hKK_v : quadForm4 (S.g (Ψ₀ r (sphereChart2 y 0)))
        (collarHorizonGen4 stationaryVec4 Z_col Ω_rot (Ψ₀ r (sphereChart2 y 0))) =
        r ^ 2 * F_v := by
      rw [hx_chart]; dsimp [F_v, K_gen]
      by_cases hrz : r = 0
      · subst hrz; simp [collarHorizonGen4, x, hK_null _ (hΨ₀_H _ hq_O)]
      · simp [hrz, mul_div_cancel₀ _ (pow_ne_zero 2 hrz)]
    have hKy_v : bilinForm4 (S.g (Ψ₀ r (sphereChart2 y 0)))
        (collarHorizonGen4 stationaryVec4 Z_col Ω_rot (Ψ₀ r (sphereChart2 y 0))) Vy =
        r * h₁_v := by
      rw [hx_chart]; dsimp [h₁_v, K_gen]
      by_cases hrz : r = 0
      · subst hrz
        have hq_ch : sphereChart2 y 0 ∈ O_S2 := by rw [hchart0]; exact hq_O
        have h0 := horizon_gen_orth_psi0 hOpenU hOpen_O hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H
          hΨ₀_rf hK_norm hq_ch (sphereChartDy3 y 0)
        simpa [Vy, x, hchart0] using h0
      · simp [hrz, mul_div_cancel₀ _ hrz]
    have hKp_v : bilinForm4 (S.g (Ψ₀ r (sphereChart2 y 0)))
        (collarHorizonGen4 stationaryVec4 Z_col Ω_rot (Ψ₀ r (sphereChart2 y 0))) Vp =
        r * h₂_v := by
      rw [hx_chart]; dsimp [h₂_v, K_gen]
      by_cases hrz : r = 0
      · subst hrz
        have hq_ch : sphereChart2 y 0 ∈ O_S2 := by rw [hchart0]; exact hq_O
        have h0 := horizon_gen_orth_psi0 hOpenU hOpen_O hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H
          hΨ₀_rf hK_norm hq_ch (sphereChartDphi3 y 0)
        simpa [Vp, x, hchart0] using h0
      · simp [hrz, mul_div_cancel₀ _ hrz]
    obtain ⟨_, hginv_imp⟩ := corotGncJacMat4_gram_and_inv_metric_eq
      (g := S.g) (T := stationaryVec4) (Z := Z_col) (L₀ := L₀) (Γ_DL := Γ_DL)
      (Ω_rot := Ω_rot) (Ψ₀ := Ψ₀) (r := r) (y := y) (θ := 0)
      (F := F_v) (h₁ := h₁_v) (h₂ := h₂_v)
      hy (by rw [hx_chart]; exact hlor.isSymm)
      (by rw [hx_chart]; exact hlor.det_neg.ne)
      (by rw [hΓ_chart]; exact hΓ₀_ne)
      (by rw [hx_chart]; exact hL₀_null x hxU)
      (by rw [hchart0]; exact hKL₀ r hr0 (q₀_fn y) hq_O)
      (by rw [hchart0]; exact hL₀_orth r hr0 (q₀_fn y) hq_O)
      hKK_v hKy_v hKp_v
    have hginv : (S.g x)⁻¹ =
        corotGncJacMat4 stationaryVec4 Z_col L₀ Γ_DL Ω_rot Ψ₀ r y 0 *
          boostedGncInvMat4 r Γ₀ F_v h₁_v h₂_v g₁₁ g₁₂ g₂₂ *
          (corotGncJacMat4 stationaryVec4 Z_col L₀ Γ_DL Ω_rot Ψ₀ r y 0).transpose := by
      have hΔ_chart :
          quadForm4 (S.g (Ψ₀ r (sphereChart2 y 0))) Vy *
            quadForm4 (S.g (Ψ₀ r (sphereChart2 y 0))) Vp -
          bilinForm4 (S.g (Ψ₀ r (sphereChart2 y 0))) Vy Vp ^ 2 ≠ 0 := by
        rw [hx_chart]; exact hΔ_ne
      have hg0 := hginv_imp hΔ_chart
      rwa [hx_chart, hΓ_chart] at hg0
    -- Contract `(dr_fn x)` with `J = corotGncJacMat4 ... r y 0` to get `gradNormSq4 = Ginv 1 1`
    let J := corotGncJacMat4 stationaryVec4 Z_col L₀ Γ_DL Ω_rot Ψ₀ r y 0
    have hrf_diff : DifferentiableAt ℝ r_fn x :=
      ((hrf_sm.contDiffAt (hOpenU.mem_nhds hxU)).of_le (by simp)).differentiableAt one_ne_zero
    have hJ_dr : ∀ A : Fin 4,
        ∑ μ : Fin 4, J μ A * pderiv4 μ r_fn x = if A = 1 then 1 else 0 := by
      intro A
      have hvec_pderiv : ∀ v : Vec4, fderiv ℝ r_fn x v = ∑ μ : Fin 4, v μ * pderiv4 μ r_fn x := by
        intro v
        have hv : v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
          ext ν
          have hbm : ∀ μ : Fin 4, (basisVec4 μ : Vec4) ν = if μ = ν then 1 else 0 := by
            intro μ; change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply, eq_comm]
          simp [hbm]
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul]; rfl
      fin_cases A
      · have hT_dr : ∑ μ : Fin 4, stationaryVec4 x μ * pderiv4 μ r_fn x = 0 := by
          have hγ : HasDerivAt (fun s : ℝ => stationaryFlow4 s x) (stationaryVec4 x) 0 := by
            simpa [stationaryFlow4, stationaryVec4] using
              ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add x
          have hAt : HasFDerivAt r_fn (fderiv ℝ r_fn x) (stationaryFlow4 0 x) := by
            have h0s : stationaryFlow4 0 x = x := by simp [stationaryFlow4]
            rw [h0s]; exact hrf_diff.hasFDerivAt
          have hc := hAt.comp_hasDerivAt (0 : ℝ) hγ
          have hconst : HasDerivAt (fun s : ℝ => r_fn (stationaryFlow4 s x)) 0 0 := by
            have hfn : (fun s : ℝ => r_fn (stationaryFlow4 s x)) = fun _ => r_fn x :=
              funext fun s => hrf_ΦT s x hxU
            rw [hfn]; exact hasDerivAt_const 0 (r_fn x)
          rw [← hvec_pderiv]
          exact hc.unique hconst
        have hZ_dr : ∑ μ : Fin 4, Z_col x μ * pderiv4 μ r_fn x = 0 := by
          have hγ : HasDerivAt (fun α : ℝ => ΦZ_col α x) (Z_col x) 0 := by
            have hs : HasDerivAt (fun α : ℝ => ∑ σ : Fin 4, (ΦZ_col α x σ) • basisVec4 σ)
                (∑ σ : Fin 4, (Z_col x σ) • basisVec4 σ) 0 :=
              HasDerivAt.fun_sum fun σ _ => (hΦZ_gen x hxU σ).smul_const (basisVec4 σ)
            have hb : ∀ v : Vec4, (∑ σ : Fin 4, (v σ) • basisVec4 σ) = v := by
              intro v; ext ν
              have hbm : ∀ σ : Fin 4, (basisVec4 σ : Vec4) ν = if σ = ν then 1 else 0 := by
                intro σ; change (Pi.single σ (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply, eq_comm]
              simp [hbm]
            simpa [hb] using hs
          have hAt : HasFDerivAt r_fn (fderiv ℝ r_fn x) (ΦZ_col 0 x) := by
            rw [hΦZ_zero x hxU]; exact hrf_diff.hasFDerivAt
          have hc := hAt.comp_hasDerivAt (0 : ℝ) hγ
          have hconst : HasDerivAt (fun α : ℝ => r_fn (ΦZ_col α x)) 0 0 := by
            have hfn : (fun α : ℝ => r_fn (ΦZ_col α x)) = fun _ => r_fn x :=
              funext fun α => hrf_ΦZ α x hxU
            rw [hfn]; exact hasDerivAt_const 0 (r_fn x)
          rw [← hvec_pderiv]
          exact hc.unique hconst
        simp only [Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
          J, corotGncJacMat4, hx_chart, collarHorizonGen4,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        calc ∑ μ : Fin 4, (stationaryVec4 x μ - Ω_rot * Z_col x μ) * pderiv4 μ r_fn x
            = (∑ μ : Fin 4, stationaryVec4 x μ * pderiv4 μ r_fn x) -
              Ω_rot * (∑ μ : Fin 4, Z_col x μ * pderiv4 μ r_fn x) := by
                simp only [Fin.sum_univ_four]; ring
          _ = 0 := by rw [hT_dr, hZ_dr]; ring
      · have hc := hrf_diff.hasFDerivAt.comp_hasDerivAt r (hΨ₀_deriv r hr0 (q₀_fn y) hq_O)
        have hlin : HasDerivAt (fun s : ℝ => r_fn (Ψ₀ s (q₀_fn y))) 1 r := by
          have hev : (fun s : ℝ => r_fn (Ψ₀ s (q₀_fn y))) =ᶠ[𝓝 r] id := by
            filter_upwards [isOpen_Ioo.mem_nhds hr0] with s hs
            exact hΨ₀_rf s hs (q₀_fn y) hq_O
          exact (hasDerivAt_id r).congr_of_eventuallyEq hev
        have heq := hc.unique hlin
        rw [hvec_pderiv] at heq
        simpa [J, corotGncJacMat4, hx_chart, hΓ_chart, Γ₀, PiLp.smul_apply, smul_eq_mul] using heq
      · have hΨr_d : DifferentiableAt ℝ (Ψ₀ r) (q₀_fn y) :=
          (((hΨ₀_sm.contDiffAt (hOpenP0.mem_nhds ⟨hr0, hq_O⟩)).of_le (by simp)).differentiableAt
            one_ne_zero).comp (q₀_fn y) (hasFDerivAt_prodMk_right (𝕜 := ℝ) r (q₀_fn y)).differentiableAt
        have hev : (r_fn ∘ Ψ₀ r) =ᶠ[𝓝 (q₀_fn y)] fun _ => r := by
          filter_upwards [hOpen_O.mem_nhds hq_O] with z hz
          exact hΨ₀_rf r hr0 z hz
        have hdf : fderiv ℝ (r_fn ∘ Ψ₀ r) (q₀_fn y) (sphereChartDy3 y 0) = 0 := by
          rw [hev.fderiv_eq]; simp
        rw [fderiv_comp (q₀_fn y) hrf_diff hΨr_d, ContinuousLinearMap.comp_apply,
            hvec_pderiv] at hdf
        simpa [J, corotGncJacMat4, hchart0] using hdf
      · have hΨr_d : DifferentiableAt ℝ (Ψ₀ r) (q₀_fn y) :=
          (((hΨ₀_sm.contDiffAt (hOpenP0.mem_nhds ⟨hr0, hq_O⟩)).of_le (by simp)).differentiableAt
            one_ne_zero).comp (q₀_fn y) (hasFDerivAt_prodMk_right (𝕜 := ℝ) r (q₀_fn y)).differentiableAt
        have hev : (r_fn ∘ Ψ₀ r) =ᶠ[𝓝 (q₀_fn y)] fun _ => r := by
          filter_upwards [hOpen_O.mem_nhds hq_O] with z hz
          exact hΨ₀_rf r hr0 z hz
        have hdf : fderiv ℝ (r_fn ∘ Ψ₀ r) (q₀_fn y) (sphereChartDphi3 y 0) = 0 := by
          rw [hev.fderiv_eq]; simp
        rw [fderiv_comp (q₀_fn y) hrf_diff hΨr_d, ContinuousLinearMap.comp_apply,
            hvec_pderiv] at hdf
        simpa [J, corotGncJacMat4, hchart0] using hdf
    have hgrad_Ginv11 : gradNormSq4 S.g r_fn x =
        (boostedGncInvMat4 r Γ₀ F_v h₁_v h₂_v g₁₁ g₁₂ g₂₂) 1 1 := by
      unfold gradNormSq4
      rw [hginv]
      let Ginv := boostedGncInvMat4 r Γ₀ F_v h₁_v h₂_v g₁₁ g₁₂ g₂₂
      change (∑ μ : Fin 4, ∑ ν : Fin 4,
        (J * Ginv * J.transpose) μ ν * pderiv4 μ r_fn x * pderiv4 ν r_fn x) = Ginv 1 1
      have hexp :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (J * Ginv * J.transpose) μ ν * pderiv4 μ r_fn x * pderiv4 ν r_fn x) =
          ∑ A : Fin 4, ∑ B : Fin 4,
            Ginv A B * (∑ μ : Fin 4, J μ A * pderiv4 μ r_fn x) *
              (∑ ν : Fin 4, J ν B * pderiv4 ν r_fn x) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; ring
      rw [hexp]
      simp [hJ_dr, Fin.isValue]
    refine ⟨?_, fun hrz => ?_⟩
    · by_cases hrz : r = 0
      · subst hrz
        have hg0_null : gradNormSq4 S.g r_fn x = 0 := hrf_null x (hΨ₀_H _ hq_O)
        have hKU1_0 : g_KU1 = 0 := by
          dsimp [g_KU1, x]; rw [← hU₁_eq h0_r0 hy_cc]
          exact horizon_gen_orth_psi0 hOpenU hOpen_O hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H
            hΨ₀_rf hK_norm hq_O _
        have hKU2_0 : g_KU2 = 0 := by
          dsimp [g_KU2, x]; rw [← hU₂_eq h0_r0 hy_cc]
          exact horizon_gen_orth_psi0 hOpenU hOpen_O hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H
            hΨ₀_rf hK_norm hq_O _
        have hKK_0 : quadForm4 (S.g x) (K_gen x) = 0 := hK_null x (hΨ₀_H _ hq_O)
        dsimp only [g_KU1, g_KU2, x] at hg0_null hKU1_0 hKU2_0 hKK_0
        rw [hg0_null, hKU1_0, hKU2_0, hKK_0]
        ring
      · rw [hgrad_Ginv11]
        unfold boostedGncInvMat4
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        dsimp [F_v, h₁_v, h₂_v]
        simp only [hrz, ↓reduceIte]
        rw [hΔ_eq, hg11_eq, hg12_eq, hg22_eq, hgKy_eq, hgKp_eq]
        field_simp [hΓ₀_ne, hΔ_pos.ne', hsy_ne, hrz]
        ring
    · have hid := boostedGncInv11_orbitArea_identity_ci
        (r := r) (F := F_v) (h₁ := h₁_v) (h₂ := h₂_v) hΓ₀_ne hΔ_ne
      rw [← hgrad_Ginv11] at hid
      have hrF : r ^ 2 * F_v = quadForm4 (S.g x) (K_gen x) := by
        dsimp [F_v]; simp [hrz, mul_div_cancel₀ _ (pow_ne_zero 2 hrz)]
      have hrh1 : r * h₁_v = (1 / s_y) * g_KU1 := by
        rw [← hgKy_eq]; dsimp [h₁_v]; simp [hrz, mul_div_cancel₀ _ hrz]
      have hrh2 : r * h₂_v = s_y * g_KU2 := by
        rw [← hgKp_eq]; dsimp [h₂_v]; simp [hrz, mul_div_cancel₀ _ hrz]
      have hW_KT : (r * h₂_v) ^ 2 - (r ^ 2 * F_v) * g₂₂ =
          orbitAreaInvariant4 stationaryVec4 Z_col S.g x := by
        rw [← orbitArea_K_eq_T_ci (Ω_rot := Ω_rot) hlor.isSymm]
        unfold orbitAreaInvariant4 killingNorm4
        have hg22_Z : g₂₂ = quadForm4 (S.g x) (Z_col x) := by dsimp [g₂₂]; rw [hVp_Z]
        have hrh2_Z : r * h₂_v = bilinForm4 (S.g x) (K_gen x) (Z_col x) := by
          rw [hrh2, ← hgKp_eq, hVp_Z]
        rw [hrh2_Z, hrF, hg22_Z]
      rw [hW_KT, hΔ_eq, hg22_eq, hg12_eq, hrh1, hrh2] at hid
      have h_cross :
          (s_y ^ 2 * gtilde22 (r, y) * (1 / s_y * g_KU1) -
            gtilde12 (r, y) * (s_y * g_KU2)) ^ 2 =
          s_y ^ 2 * (gtilde22 (r, y) * g_KU1 - gtilde12 (r, y) * g_KU2) ^ 2 := by
        field_simp [hsy_ne]
      rw [h_cross, hsy_sq] at hid
      dsimp only [g_KU1, g_KU2, x, Γ₀] at hid
      linear_combination -hid
  -- Assemble the two conclusions on `(-r_orb, r_orb)`
  refine ⟨r_orb, hr_orb_pos, hr_orb_le_r1, ?_, ?_⟩
  · -- Axis zeros and `X < 0` at `s_pole ∈ {1, -1}`
    intro r hr s_pole hsp
    have hr_m1_mem : r ∈ Ioo (-r_m1) r_m1 :=
      ⟨lt_of_le_of_lt (neg_le_neg hr_orb_le_rm1) hr.1, lt_of_lt_of_le hr.2 hr_orb_le_rm1⟩
    have hr0 : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr_m1_mem.1], by linarith [hr_m1_mem.2]⟩
    have hsp_sq : s_pole ^ 2 = 1 := by rcases hsp with rfl | rfl <;> norm_num
    have hsp_cc : s_pole ∈ Icc (-1 : ℝ) 1 := by rcases hsp with rfl | rfl <;> norm_num
    have hqp_eq : mkVec3 0 0 s_pole = q₀_fn s_pole := by
      dsimp [q₀_fn]; rw [hsp_sq, sub_self, Real.sqrt_zero]
    let q_p : Vec3 := mkVec3 0 0 s_pole
    have hqp_O : q_p ∈ O_S2 := by dsimp only [q_p]; rw [hqp_eq]; exact hq₀_O s_pole hsp_cc
    have hZ_pole : Z_col (Ψ₀ r q_p) = 0 := by
      have hz := psi0_fderiv_azimuth_eq_Z_ci hOpen_O hΦZ_gen hΨ₀_sm hΨ₀_U hΨ₀_eq hr0 hqp_O
      have hv0 : mkVec3 (-q_p 1) (q_p 0) 0 = 0 := by
        ext i; fin_cases i <;> simp [q_p, mkVec3]
      rw [hv0, map_zero] at hz
      exact hz.symm
    refine ⟨hZ_pole, fun hrz => ?_⟩
    -- Reflection `ΦZ_col π` kills `g(K, D_vec 0)` and `g(K, D_vec 1)` at `q_p`
    let x_p : Vec4 := Ψ₀ r q_p
    have hxp_U1 : x_p ∈ boostedSubcollar4 U r_fn r₁ := by
      refine ⟨hΨ₀_U r hr0 q_p hqp_O, ?_⟩
      rw [hΨ₀_rf r hr0 q_p hqp_O]
      exact lt_of_lt_of_le (abs_lt.mpr hr) hr_orb_le_r1
    have hOpenP1 : IsOpen ((Set.univ : Set ℝ) ×ˢ boostedSubcollar4 U r_fn r₁) :=
      isOpen_univ.prod hFlow₁.isOpen_domain
    have hΦpi_d : DifferentiableAt ℝ (ΦZ_col Real.pi) x_p :=
      (((hFlow₁.smooth_flow_Z.contDiffAt (hOpenP1.mem_nhds ⟨trivial, hxp_U1⟩)).of_le
        (by simp)).differentiableAt one_ne_zero).comp x_p
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) Real.pi x_p).differentiableAt
    have hrot_pi_qp : rotZ3 Real.pi q_p = q_p := by
      ext i; fin_cases i <;> simp [q_p, rotZ3, mkVec3]
    have hΦpi_fix : ΦZ_col Real.pi x_p = x_p := by
      dsimp [x_p]; rw [hΨ₀_eq Real.pi r hr0 q_p hqp_O, hrot_pi_qp]
    have hDpi_T : fderiv ℝ (ΦZ_col Real.pi) x_p (stationaryVec4 x_p) = stationaryVec4 x_p := by
      have hT_d : HasDerivAt (fun s : ℝ => stationaryFlow4 s x_p) (stationaryVec4 x_p) 0 := by
        simpa [stationaryFlow4, stationaryVec4] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add x_p
      have h0s : stationaryFlow4 0 x_p = x_p := by simp [stationaryFlow4]
      have hAt : HasFDerivAt (ΦZ_col Real.pi) (fderiv ℝ (ΦZ_col Real.pi) x_p)
          (stationaryFlow4 0 x_p) := by
        rw [h0s]; exact hΦpi_d.hasFDerivAt
      have hc := hAt.comp_hasDerivAt (0 : ℝ) hT_d
      have hfn : ((ΦZ_col Real.pi) ∘ fun s : ℝ => stationaryFlow4 s x_p) =
          fun s : ℝ => stationaryFlow4 s x_p := by
        funext s
        change ΦZ_col Real.pi (stationaryFlow4 s x_p) = stationaryFlow4 s x_p
        rw [← hFlow₁.flows_commute s Real.pi x_p hxp_U1, hΦpi_fix]
      rw [hfn] at hc
      exact hc.unique hT_d
    have hDpi_neg_basis : ∀ (a : Fin 3), (a = 0 ∨ a = 1) →
        fderiv ℝ (ΦZ_col Real.pi) x_p (D_vec a (r, q_p)) = -D_vec a (r, q_p) := by
      intro a ha
      rw [← hD_eq a hr0 hqp_O]
      have hΨr_d_qp : DifferentiableAt ℝ (Ψ₀ r) q_p :=
        (((hΨ₀_sm.contDiffAt (hOpenP0.mem_nhds ⟨hr0, hqp_O⟩)).of_le (by simp)).differentiableAt
          one_ne_zero).comp q_p (hasFDerivAt_prodMk_right (𝕜 := ℝ) r q_p).differentiableAt
      have hcomp_lhs : HasFDerivAt ((ΦZ_col Real.pi) ∘ (Ψ₀ r))
          ((fderiv ℝ (ΦZ_col Real.pi) x_p).comp (fderiv ℝ (Ψ₀ r) q_p)) q_p :=
        hΦpi_d.hasFDerivAt.comp q_p hΨr_d_qp.hasFDerivAt
      have hrot_pi_clm : rotZ3 Real.pi =
          fun z : Vec3 => (-z 0) • basisVec3 0 + (-z 1) • basisVec3 1 + (z 2) • basisVec3 2 := by
        funext z; ext i
        fin_cases i <;> simp [rotZ3, mkVec3, basisVec3, EuclideanSpace.single, Real.cos_pi, Real.sin_pi]
      let L_rot : Vec3 →L[ℝ] Vec3 :=
        (-(EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ)).smulRight (basisVec3 0) +
        (-(EuclideanSpace.proj 1 : Vec3 →L[ℝ] ℝ)).smulRight (basisVec3 1) +
        (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).smulRight (basisVec3 2)
      have hrot_hd : HasFDerivAt (rotZ3 Real.pi) L_rot q_p := by
        have hfn : rotZ3 Real.pi = fun z : Vec3 => L_rot z := by
          rw [hrot_pi_clm]; funext z; dsimp [L_rot]; simp
        rw [hfn]; exact L_rot.hasFDerivAt
      have hΨr_at_rot : HasFDerivAt (Ψ₀ r) (fderiv ℝ (Ψ₀ r) q_p) (rotZ3 Real.pi q_p) := by
        rw [hrot_pi_qp]; exact hΨr_d_qp.hasFDerivAt
      have hcomp_rhs : HasFDerivAt ((Ψ₀ r) ∘ (rotZ3 Real.pi))
          ((fderiv ℝ (Ψ₀ r) q_p).comp L_rot) q_p :=
        hΨr_at_rot.comp q_p hrot_hd
      have hev_eq : ((ΦZ_col Real.pi) ∘ (Ψ₀ r)) =ᶠ[𝓝 q_p] ((Ψ₀ r) ∘ (rotZ3 Real.pi)) := by
        filter_upwards [hOpen_O.mem_nhds hqp_O] with z hz
        exact hΨ₀_eq Real.pi r hr0 z hz
      have hclm_eq : (fderiv ℝ (ΦZ_col Real.pi) x_p).comp (fderiv ℝ (Ψ₀ r) q_p) =
          (fderiv ℝ (Ψ₀ r) q_p).comp L_rot :=
        hcomp_lhs.unique (hcomp_rhs.congr_of_eventuallyEq hev_eq)
      have happ := congr_arg (fun L : Vec3 →L[ℝ] Vec4 => L (basisVec3 a)) hclm_eq
      change fderiv ℝ (ΦZ_col Real.pi) x_p (fderiv ℝ (Ψ₀ r) q_p (basisVec3 a)) =
        fderiv ℝ (Ψ₀ r) q_p (L_rot (basisVec3 a)) at happ
      have hLa : L_rot (basisVec3 a) = -basisVec3 a := by
        rcases ha with rfl | rfl <;>
          (ext i; fin_cases i <;>
            simp [L_rot, basisVec3, EuclideanSpace.single])
      rw [happ, hLa, map_neg]
    have hiso_pi := hFlow₁.flow_isometry Real.pi x_p hxp_U1
    have hbilin_pi : ∀ u w : Vec4,
        bilinForm4 (S.g x_p) (fderiv ℝ (ΦZ_col Real.pi) x_p u)
          (fderiv ℝ (ΦZ_col Real.pi) x_p w) = bilinForm4 (S.g x_p) u w := by
      intro u w
      have hjac : ∀ (v : Vec4) (σ : Fin 4),
          (fderiv ℝ (ΦZ_col Real.pi) x_p v) σ =
            ∑ μ : Fin 4, jacobianMat4 (ΦZ_col Real.pi) x_p σ μ * v μ := by
        intro v σ
        have hv : v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
          ext ν
          have hbm : ∀ μ : Fin 4, (basisVec4 μ : Vec4) ν = if μ = ν then 1 else 0 := by
            intro μ; change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply, eq_comm]
          simp [hbm]
        have hproj : ContinuousLinearMap.comp (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ)
            (fderiv ℝ (ΦZ_col Real.pi) x_p) = fderiv ℝ (fun z => ΦZ_col Real.pi z σ) x_p :=
          ((EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp x_p hΦpi_d.hasFDerivAt).fderiv.symm
        change (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ) (fderiv ℝ (ΦZ_col Real.pi) x_p v) = _
        rw [← ContinuousLinearMap.comp_apply, hproj]
        conv_lhs => rw [hv]; rw [map_sum]
        refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
      unfold bilinForm4
      conv_rhs => rw [← hiso_pi]
      unfold pullbackSym2_4
      rw [hΦpi_fix]
      simp_rw [hjac u, hjac w]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    have hK_eq_T : K_gen x_p = stationaryVec4 x_p := by
      dsimp [K_gen, collarHorizonGen4, x_p]; rw [hZ_pole, smul_zero, sub_zero]
    have hTD0 : bilinForm4 (S.g x_p) (stationaryVec4 x_p) (D_vec 0 (r, q_p)) = 0 := by
      have h1 := hbilin_pi (stationaryVec4 x_p) (D_vec 0 (r, q_p))
      rw [hDpi_T, hDpi_neg_basis 0 (Or.inl rfl)] at h1
      have hneg : bilinForm4 (S.g x_p) (stationaryVec4 x_p) (-D_vec 0 (r, q_p)) =
          -bilinForm4 (S.g x_p) (stationaryVec4 x_p) (D_vec 0 (r, q_p)) := by
        unfold bilinForm4; simp only [PiLp.neg_apply, Fin.sum_univ_four]; ring
      rw [hneg] at h1; linarith
    have hTD1 : bilinForm4 (S.g x_p) (stationaryVec4 x_p) (D_vec 1 (r, q_p)) = 0 := by
      have h1 := hbilin_pi (stationaryVec4 x_p) (D_vec 1 (r, q_p))
      rw [hDpi_T, hDpi_neg_basis 1 (Or.inr rfl)] at h1
      have hneg : bilinForm4 (S.g x_p) (stationaryVec4 x_p) (-D_vec 1 (r, q_p)) =
          -bilinForm4 (S.g x_p) (stationaryVec4 x_p) (D_vec 1 (r, q_p)) := by
        unfold bilinForm4; simp only [PiLp.neg_apply, Fin.sum_univ_four]; ring
      rw [hneg] at h1; linarith
    have hKU1_pole : bilinForm4 (S.g (Ψ₀ r (q₀_fn s_pole)))
        (K_gen (Ψ₀ r (q₀_fn s_pole))) (U₁_vec r s_pole) = 0 := by
      have hU1_p : U₁_vec r s_pole = (-s_pole) • D_vec 0 (r, q_p) := by
        dsimp [U₁_vec]; rw [hsp_sq, sub_self, Real.sqrt_zero, zero_smul, add_zero, ← hqp_eq]
      rw [← hqp_eq]
      change bilinForm4 (S.g x_p) (K_gen x_p) (U₁_vec r s_pole) = 0
      rw [hK_eq_T, hU1_p]
      have hsm : bilinForm4 (S.g x_p) (stationaryVec4 x_p) ((-s_pole) • D_vec 0 (r, q_p)) =
          (-s_pole) * bilinForm4 (S.g x_p) (stationaryVec4 x_p) (D_vec 0 (r, q_p)) := by
        unfold bilinForm4; simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
      rw [hsm, hTD0, mul_zero]
    have hKU2_pole : bilinForm4 (S.g (Ψ₀ r (q₀_fn s_pole)))
        (K_gen (Ψ₀ r (q₀_fn s_pole))) (U₂_vec r s_pole) = 0 := by
      dsimp [U₂_vec]; rw [← hqp_eq]
      change bilinForm4 (S.g x_p) (K_gen x_p) (D_vec 1 (r, q_p)) = 0
      rw [hK_eq_T]; exact hTD1
    -- Pass `(h_corot_meridian hr_m1_mem hy).1` by continuity in `y ∈ Icc (-1) 1` to `y = s_pole`
    let lhs_y : ℝ → ℝ := fun y =>
      (Γ_DL (Ψ₀ 0 (q₀_fn y))) ^ 2 * gradNormSq4 S.g r_fn (Ψ₀ r (q₀_fn y))
    let rhs_y : ℝ → ℝ := fun y =>
      (gtilde22 (r, y) * (bilinForm4 (S.g (Ψ₀ r (q₀_fn y))) (K_gen (Ψ₀ r (q₀_fn y))) (U₁_vec r y)) ^ 2 -
        2 * gtilde12 (r, y) *
          bilinForm4 (S.g (Ψ₀ r (q₀_fn y))) (K_gen (Ψ₀ r (q₀_fn y))) (U₁_vec r y) *
          bilinForm4 (S.g (Ψ₀ r (q₀_fn y))) (K_gen (Ψ₀ r (q₀_fn y))) (U₂_vec r y) +
        gtilde11 (r, y) * (bilinForm4 (S.g (Ψ₀ r (q₀_fn y))) (K_gen (Ψ₀ r (q₀_fn y))) (U₂_vec r y)) ^ 2) /
        Δtilde (r, y) -
      quadForm4 (S.g (Ψ₀ r (q₀_fn y))) (K_gen (Ψ₀ r (q₀_fn y)))
    have hψr_cont : ContinuousOn (fun y : ℝ => Ψ₀ r (q₀_fn y)) (Icc (-1 : ℝ) 1) :=
      hΨ₀_sm.continuousOn.comp (continuousOn_const.prodMk hq₀_cont.continuousOn)
        fun y hy => ⟨hr0, hq₀_O y hy⟩
    have hψ0_cont : ContinuousOn (fun y : ℝ => Ψ₀ 0 (q₀_fn y)) (Icc (-1 : ℝ) 1) :=
      hΨ₀_sm.continuousOn.comp (continuousOn_const.prodMk hq₀_cont.continuousOn)
        fun y hy => ⟨h0_r0, hq₀_O y hy⟩
    have hgn_cont_U : ContinuousOn (gradNormSq4 S.g r_fn) U := by
      unfold gradNormSq4
      have hginv_c : ∀ μ ν : Fin 4, ContinuousOn (fun z => (S.g z)⁻¹ μ ν) U :=
        fun μ ν => (contDiffOn_matrix4_inv hg_sm
          (fun z hz => (S.horizon_data.vacuum.lorentzian z (hU_sub hz)).det_neg.ne) μ ν).continuousOn
      have hpd_c : ∀ μ : Fin 4, ContinuousOn (pderiv4 μ r_fn) U := by
        intro μ
        have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ r_fn) U :=
          hrf_sm.fderiv_of_isOpen hOpenU (by simp)
        exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.comp_contDiffOn hdf).continuousOn
      exact continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
        ((hginv_c μ ν).mul (hpd_c μ)).mul (hpd_c ν)
    have hlhs_cont : ContinuousOn lhs_y (Icc (-1 : ℝ) 1) :=
      ((hΓ_sm.continuousOn.comp hψ0_cont fun y hy => hΨ₀_U 0 h0_r0 _ (hq₀_O y hy)).pow 2).mul
        (hgn_cont_U.comp hψr_cont fun y hy => hΨ₀_U r hr0 _ (hq₀_O y hy))
    have hinj_r : ContinuousOn (fun y : ℝ => (r, y)) (Icc (-1 : ℝ) 1) :=
      continuousOn_const.prodMk continuousOn_id
    have hinj_maps : MapsTo (fun y : ℝ => (r, y)) (Icc (-1 : ℝ) 1)
        (Icc (-r_m) r_m ×ˢ Icc (-1 : ℝ) 1) :=
      fun y hy => ⟨⟨le_trans (neg_le_neg hr_m1_le) hr_m1_mem.1.le,
        le_trans hr_m1_mem.2.le hr_m1_le⟩, hy⟩
    have hKU1_cont : ContinuousOn
        (fun y : ℝ => bilinForm4 (S.g (Ψ₀ r (q₀_fn y))) (K_gen (Ψ₀ r (q₀_fn y))) (U₁_vec r y))
        (Icc (-1 : ℝ) 1) := by
      unfold bilinForm4
      refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => ?_
      have hKμ : ContinuousOn (fun y : ℝ => K_gen (Ψ₀ r (q₀_fn y)) μ) (Icc (-1 : ℝ) 1) :=
        (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hK_sm).continuousOn).comp
          hψr_cont fun y hy => hΨ₀_U r hr0 _ (hq₀_O y hy)
      exact (((hg_q0_cont μ ν).comp hinj_r hinj_maps).mul hKμ).mul
        ((hU₁_cont ν).comp hinj_r hinj_maps)
    have hKU2_cont : ContinuousOn
        (fun y : ℝ => bilinForm4 (S.g (Ψ₀ r (q₀_fn y))) (K_gen (Ψ₀ r (q₀_fn y))) (U₂_vec r y))
        (Icc (-1 : ℝ) 1) := by
      unfold bilinForm4
      refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => ?_
      have hKμ : ContinuousOn (fun y : ℝ => K_gen (Ψ₀ r (q₀_fn y)) μ) (Icc (-1 : ℝ) 1) :=
        (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hK_sm).continuousOn).comp
          hψr_cont fun y hy => hΨ₀_U r hr0 _ (hq₀_O y hy)
      exact (((hg_q0_cont μ ν).comp hinj_r hinj_maps).mul hKμ).mul
        ((hU₂_cont ν).comp hinj_r hinj_maps)
    have hKK_cont : ContinuousOn
        (fun y : ℝ => quadForm4 (S.g (Ψ₀ r (q₀_fn y))) (K_gen (Ψ₀ r (q₀_fn y))))
        (Icc (-1 : ℝ) 1) := by
      unfold quadForm4 bilinForm4
      refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => ?_
      have hK_c : ∀ α : Fin 4, ContinuousOn (fun y : ℝ => K_gen (Ψ₀ r (q₀_fn y)) α) (Icc (-1 : ℝ) 1) :=
        fun α =>
          (((EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hK_sm).continuousOn).comp
            hψr_cont fun y hy => hΨ₀_U r hr0 _ (hq₀_O y hy)
      exact (((hg_q0_cont μ ν).comp hinj_r hinj_maps).mul (hK_c μ)).mul (hK_c ν)
    have hrhs_cont : ContinuousOn rhs_y (Icc (-1 : ℝ) 1) := by
      dsimp [rhs_y]
      refine (ContinuousOn.div ?_ (hΔtilde_cont.comp hinj_r hinj_maps) ?_).sub hKK_cont
      · exact ((((hgt22_cont.comp hinj_r hinj_maps).mul (hKU1_cont.pow 2)).sub
          (((continuousOn_const.mul (hgt12_cont.comp hinj_r hinj_maps)).mul hKU1_cont).mul
            hKU2_cont)).add
          ((hgt11_cont.comp hinj_r hinj_maps).mul (hKU2_cont.pow 2)))
      · intro y hy
        exact (lt_of_lt_of_le (by positivity)
          (hgt_bds r ⟨hr_m1_mem.1.le, hr_m1_mem.2.le⟩ y hy).2.2).ne'
    have heq_on_icc : Set.EqOn lhs_y rhs_y (Icc (-1 : ℝ) 1) := by
      intro y hy
      have hy_cl : y ∈ closure (Ioo (-1 : ℝ) 1) := by
        rwa [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
      have _hnhds : Filter.NeBot (𝓝[Ioo (-1 : ℝ) 1] y) :=
        mem_closure_iff_nhdsWithin_neBot.mp hy_cl
      have ht1 : Filter.Tendsto lhs_y (𝓝[Ioo (-1 : ℝ) 1] y) (𝓝 (lhs_y y)) :=
        (hlhs_cont y hy).mono Ioo_subset_Icc_self
      have ht2 : Filter.Tendsto rhs_y (𝓝[Ioo (-1 : ℝ) 1] y) (𝓝 (rhs_y y)) :=
        (hrhs_cont y hy).mono Ioo_subset_Icc_self
      have ht1' : Filter.Tendsto rhs_y (𝓝[Ioo (-1 : ℝ) 1] y) (𝓝 (lhs_y y)) :=
        ht1.congr' (eventually_nhdsWithin_of_forall fun z hz => (h_corot_meridian hr_m1_mem hz).1)
      exact tendsto_nhds_unique ht1' ht2
    have hpole_eq := heq_on_icc hsp_cc
    dsimp [lhs_y, rhs_y] at hpole_eq
    rw [hKU1_pole, hKU2_pole, ← hqp_eq] at hpole_eq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, add_zero, zero_div, zero_sub] at hpole_eq
    change (Γ_DL (Ψ₀ 0 q_p)) ^ 2 * gradNormSq4 S.g r_fn x_p =
      -quadForm4 (S.g x_p) (K_gen x_p) at hpole_eq
    rw [hK_eq_T] at hpole_eq
    have hΓ_xp : Γ_DL x_p = Γ_DL (Ψ₀ 0 q_p) :=
      gammaDL_psi0_eq_at_zero hOpenU hΓ_sm hL₀_Γ hΨ₀_U hΨ₀_deriv hr0 hqp_O
    have hΓ0_pos : 0 < Γ_DL (Ψ₀ 0 q_p) :=
      lt_of_lt_of_le (sq_pos_of_pos ha₀) (hΓ_bds (Ψ₀ 0 q_p) (hΨ₀_U 0 h0_r0 q_p hqp_O)).1
    have hbn := hboost_norm x_p (hΨ₀_U r hr0 q_p hqp_O)
    rw [hΓ_xp, hΨ₀_rf r hr0 q_p hqp_O] at hbn
    have hr_abs_pos : 0 < |r| := abs_pos.mpr hrz
    have hCc_r : C_collar * |r| ≤ 1 / 2 := by
      have hr_le_rm : |r| ≤ r_m :=
        le_trans (le_of_lt (abs_lt.mpr hr)) (le_trans hr_orb_le_rm1 hr_m1_le)
      have hrm_le : r_m ≤ 1 / (2 * C_collar) := min_le_right _ _
      calc C_collar * |r| ≤ C_collar * (1 / (2 * C_collar)) :=
            mul_le_mul_of_nonneg_left (le_trans hr_le_rm hrm_le) hCc.le
        _ = 1 / 2 := by field_simp [hCc.ne']
    have hCc_r3 : C_collar * |r| ^ 3 ≤ (1 / 2) * r ^ 2 := by
      have h3 : C_collar * |r| ^ 3 = (C_collar * |r|) * r ^ 2 := by
        rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, sq_abs]; ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right hCc_r (sq_nonneg r)
    have hΓgn_pos : 0 < Γ_DL (Ψ₀ 0 q_p) * gradNormSq4 S.g r_fn x_p := by
      have hlo := (abs_le.mp hbn).1
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hrz
      linarith
    have hprod_pos : 0 < (Γ_DL (Ψ₀ 0 q_p)) ^ 2 * gradNormSq4 S.g r_fn x_p := by
      have hrew : (Γ_DL (Ψ₀ 0 q_p)) ^ 2 * gradNormSq4 S.g r_fn x_p =
          Γ_DL (Ψ₀ 0 q_p) * (Γ_DL (Ψ₀ 0 q_p) * gradNormSq4 S.g r_fn x_p) := by ring
      rw [hrew]
      exact mul_pos hΓ0_pos hΓgn_pos
    change killingNorm4 stationaryVec4 S.g x_p < 0
    unfold killingNorm4
    linarith [hpole_eq, hprod_pos]
  · -- Off-axis `0 < killingNorm4 Z_col` and `0 < W[T, Z_col]` along `q₀_fn y` (`y ∈ (-1, 1)`)
    intro r hr hrz y hy
    have hr_m1_mem : r ∈ Ioo (-r_m1) r_m1 :=
      ⟨lt_of_le_of_lt (neg_le_neg hr_orb_le_rm1) hr.1, lt_of_lt_of_le hr.2 hr_orb_le_rm1⟩
    have hr_cc : r ∈ Icc (-r_m1) r_m1 := ⟨hr_m1_mem.1.le, hr_m1_mem.2.le⟩
    have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hr0 : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr_m1_mem.1], by linarith [hr_m1_mem.2]⟩
    have hq_S2 : q₀_fn y ∈ unitSphere2 := hq₀_S2 y hy_cc
    have hq_O : q₀_fn y ∈ O_S2 := hq₀_O y hy_cc
    have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hZ_eq : Z_col (Ψ₀ r (q₀_fn y)) = Real.sqrt (1 - y ^ 2) • U₂_vec r y := by
      have hz := (psi0_fderiv_azimuth_eq_Z_ci hOpen_O hΦZ_gen hΨ₀_sm hΨ₀_U hΨ₀_eq hr0 hq_O).symm
      have hv : mkVec3 (-(q₀_fn y) 1) ((q₀_fn y) 0) 0 = Real.sqrt (1 - y ^ 2) • u₂_vec := by
        ext i; fin_cases i <;> simp [q₀_fn, u₂_vec, mkVec3]
      rw [hz, hv, map_smul, hU₂_eq hr0 hy_cc]
    have hZZ_eq : killingNorm4 Z_col S.g (Ψ₀ r (q₀_fn y)) = (1 - y ^ 2) * gtilde22 (r, y) := by
      unfold killingNorm4 quadForm4
      rw [hZ_eq]
      dsimp [gtilde22]
      unfold bilinForm4
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hsq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
      calc (∑ μ : Fin 4, ∑ ν : Fin 4,
              S.g (Ψ₀ r (q₀_fn y)) μ ν *
                (Real.sqrt (1 - y ^ 2) * U₂_vec r y μ) *
                (Real.sqrt (1 - y ^ 2) * U₂_vec r y ν))
          = (Real.sqrt (1 - y ^ 2)) ^ 2 *
              (∑ μ : Fin 4, ∑ ν : Fin 4,
                S.g (Ψ₀ r (q₀_fn y)) μ ν * U₂_vec r y μ * U₂_vec r y ν) := by
              simp only [Fin.sum_univ_four]; ring
        _ = (1 - y ^ 2) *
              (∑ μ : Fin 4, ∑ ν : Fin 4,
                S.g (Ψ₀ r (q₀_fn y)) μ ν * U₂_vec r y μ * U₂_vec r y ν) := by rw [hsq]
    have hbds := hgt_bds r hr_cc y hy_cc
    have hZZ_pos : 0 < killingNorm4 Z_col S.g (Ψ₀ r (q₀_fn y)) := by
      rw [hZZ_eq]
      exact mul_pos hy2_pos (lt_of_lt_of_le (sq_pos_of_pos ha₀) hbds.1)
    -- Positivity of `W[T, Z_col]` from `(h_corot_meridian hr_m1_mem hy).2 hrz`
    have horb_id := (h_corot_meridian hr_m1_mem hy).2 hrz
    let x : Vec4 := Ψ₀ r (q₀_fn y)
    let Γ₀ : ℝ := Γ_DL (Ψ₀ 0 (q₀_fn y))
    have hΓ₀_ge : a₀ ^ 2 ≤ Γ₀ := (hΓ_bds (Ψ₀ 0 (q₀_fn y)) (hΨ₀_U 0 h0_r0 _ hq_O)).1
    have hΓ_x : Γ_DL x = Γ₀ :=
      gammaDL_psi0_eq_at_zero hOpenU hΓ_sm hL₀_Γ hΨ₀_U hΨ₀_deriv hr0 hq_O
    have hbn := hboost_norm x (hΨ₀_U r hr0 _ hq_O)
    rw [hΓ_x, hΨ₀_rf r hr0 _ hq_O] at hbn
    have hCc_r : C_collar * |r| ≤ 1 / 2 := by
      have hr_le_rm : |r| ≤ r_m :=
        le_trans (le_of_lt (abs_lt.mpr hr)) (le_trans hr_orb_le_rm1 hr_m1_le)
      calc C_collar * |r| ≤ C_collar * (1 / (2 * C_collar)) :=
            mul_le_mul_of_nonneg_left (le_trans hr_le_rm (min_le_right _ _)) hCc.le
        _ = 1 / 2 := by field_simp [hCc.ne']
    have hCc_r3 : C_collar * |r| ^ 3 ≤ (1 / 2) * r ^ 2 := by
      have h3 : C_collar * |r| ^ 3 = (C_collar * |r|) * r ^ 2 := by
        rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, sq_abs]; ring
      rw [h3]; exact mul_le_mul_of_nonneg_right hCc_r (sq_nonneg r)
    have hΓgn_ge : (1 / 2) * r ^ 2 ≤ Γ₀ * gradNormSq4 S.g r_fn x := by
      linarith [(abs_le.mp hbn).1, hCc_r3]
    have hgn_nn : 0 ≤ gradNormSq4 S.g r_fn x := by
      have hΓ₀_pos : 0 < Γ₀ := lt_of_lt_of_le (sq_pos_of_pos ha₀) hΓ₀_ge
      nlinarith [hΓgn_ge, sq_nonneg r, hΓ₀_pos]
    have hmain_ge :
        a₀ ^ 8 * r ^ 2 ≤
          gtilde22 (r, y) * Γ₀ ^ 2 * Δtilde (r, y) * gradNormSq4 S.g r_fn x := by
      have h1 : a₀ ^ 2 * (a₀ ^ 2 * (2 * a₀ ^ 4) * ((1 / 2) * r ^ 2)) ≤
          gtilde22 (r, y) * (Γ₀ * Δtilde (r, y) * (Γ₀ * gradNormSq4 S.g r_fn x)) := by
        refine mul_le_mul hbds.1 ?_ (by positivity) (le_trans (by positivity) hbds.1)
        refine mul_le_mul (mul_le_mul hΓ₀_ge hbds.2.2 (by positivity)
          (le_trans (by positivity) hΓ₀_ge)) hΓgn_ge (by positivity) ?_
        exact mul_nonneg (le_trans (by positivity) hΓ₀_ge) (le_trans (by positivity) hbds.2.2)
      linarith [show a₀ ^ 2 * (a₀ ^ 2 * (2 * a₀ ^ 4) * ((1 / 2) * r ^ 2)) = a₀ ^ 8 * r ^ 2 by ring,
        show gtilde22 (r, y) * (Γ₀ * Δtilde (r, y) * (Γ₀ * gradNormSq4 S.g r_fn x)) =
          gtilde22 (r, y) * Γ₀ ^ 2 * Δtilde (r, y) * gradNormSq4 S.g r_fn x by ring]
    rcases h_mvt_bounds r hr_cc y hy_cc with ⟨hb_KU1, hb_KU2, hb_g12⟩
    have hcross_abs :
        |gtilde22 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₁_vec r y) -
          gtilde12 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₂_vec r y)| ≤ C_rem * r ^ 2 := by
      have hgt22_abs : |gtilde22 (r, y)| ≤ 5 * a₀ ^ 2 :=
        abs_le.mpr ⟨by linarith [hbds.1, sq_pos_of_pos ha₀], hbds.2.1⟩
      calc |gtilde22 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₁_vec r y) -
              gtilde12 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₂_vec r y)|
          ≤ |gtilde22 (r, y)| * |bilinForm4 (S.g x) (K_gen x) (U₁_vec r y)| +
              |gtilde12 (r, y)| * |bilinForm4 (S.g x) (K_gen x) (U₂_vec r y)| := by
              simpa [abs_mul] using abs_sub
                (gtilde22 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₁_vec r y))
                (gtilde12 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₂_vec r y))
        _ ≤ (5 * a₀ ^ 2) * (M_tot * r ^ 2) + (2 * M_tot * |r|) * (M_tot * |r|) :=
              add_le_add
                (mul_le_mul hgt22_abs hb_KU1 (abs_nonneg _) (by positivity))
                (mul_le_mul hb_g12 hb_KU2 (abs_nonneg _) (by positivity))
        _ = C_rem * r ^ 2 := by
              have habs2 : (2 * M_tot * |r|) * (M_tot * |r|) = 2 * M_tot ^ 2 * |r| ^ 2 := by ring
              rw [habs2, sq_abs]; dsimp [C_rem]; ring
    have hr_le_cap : |r| < a₀ ^ 4 / (2 * C_rem) :=
      lt_of_lt_of_le (abs_lt.mpr hr) (min_le_right _ _)
    have hCrem_r : C_rem * |r| < a₀ ^ 4 / 2 := by
      have hm := mul_lt_mul_of_pos_left hr_le_cap hC_rem_pos
      field_simp [hC_rem_pos.ne'] at hm
      linarith
    have hcross_lt :
        (gtilde22 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₁_vec r y) -
          gtilde12 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₂_vec r y)) ^ 2 <
        a₀ ^ 8 * r ^ 2 := by
      rw [← sq_abs (gtilde22 (r, y) * _ - _)]
      have h1 : |gtilde22 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₁_vec r y) -
          gtilde12 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₂_vec r y)| ≤
          (C_rem * |r|) * |r| := by
        calc _ ≤ C_rem * r ^ 2 := hcross_abs
          _ = (C_rem * |r|) * |r| := by rw [← sq_abs r]; ring
      have h2 : (C_rem * |r|) * |r| < (a₀ ^ 4 / 2) * |r| :=
        mul_lt_mul_of_pos_right hCrem_r (abs_pos.mpr hrz)
      have hlt_abs : |gtilde22 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₁_vec r y) -
          gtilde12 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₂_vec r y)| <
          (a₀ ^ 4 / 2) * |r| := lt_of_le_of_lt h1 h2
      have hsq_lt : |gtilde22 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₁_vec r y) -
          gtilde12 (r, y) * bilinForm4 (S.g x) (K_gen x) (U₂_vec r y)| ^ 2 <
          ((a₀ ^ 4 / 2) * |r|) ^ 2 :=
        pow_lt_pow_left₀ hlt_abs (abs_nonneg _) two_ne_zero
      have hrhs_eq : ((a₀ ^ 4 / 2) * |r|) ^ 2 = (a₀ ^ 8 / 4) * r ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      have ha8_pos : 0 < a₀ ^ 8 * r ^ 2 := mul_pos (pow_pos ha₀ 8) (sq_pos_of_ne_zero hrz)
      linarith
    have hΔW_pos : 0 < Δtilde (r, y) * orbitAreaInvariant4 stationaryVec4 Z_col S.g x := by
      rw [horb_id]
      exact mul_pos hy2_pos (by linarith [hmain_ge, hcross_lt])
    have hΔ_pos : 0 < Δtilde (r, y) := lt_of_lt_of_le (by positivity) hbds.2.2
    exact ⟨hZZ_pos, pos_of_mul_pos_right hΔW_pos hΔ_pos.le⟩

private lemma collar_ergoregion_meridian_profile
    {U : Set Vec4} (hU_sub : U ⊆ stationaryCylinder4 S.Ω₃)
    {Z_col : VecField4} {ΦZ_col : ℝ → Vec4 → Vec4}
    {r_fn : Vec4 → ℝ} {Ψ₀ : ℝ → Vec3 → Vec4} {O_S2 : Set Vec3}
    {Ω_rot a₀ r₀ r₁ r_orb : ℝ}
    (hΩ_ne : Ω_rot ≠ 0) (ha₀ : 0 < a₀) (hr₀ : 0 < r₀)
    (hr₁_le : r₁ ≤ r₀) (hr_orb_pos : 0 < r_orb) (hr_orb_le : r_orb ≤ r₁)
    (hrf_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_fn U)
    (hΦZ_gen : ∀ x ∈ U, ∀ σ : Fin 4, HasDerivAt (fun θ => ΦZ_col θ x σ) (Z_col x σ) 0)
    (hK_null : ∀ x ∈ S.horizonCylinder,
      quadForm4 (S.g x) (stationaryVec4 x - Ω_rot • Z_col x) = 0)
    (hK_norm : ∀ x ∈ S.horizonCylinder, ∃ α : ℝ, α ≠ 0 ∧
      ∀ ν : Fin 4,
        (∑ μ : Fin 4, S.g x μ ν * (stationaryVec4 x - Ω_rot • Z_col x) μ) =
          α * pderiv4 ν r_fn x)
    (hOpenU : IsOpen U) (hOpen_O : IsOpen O_S2) (hS2_O : unitSphere2 ⊆ O_S2)
    (hΨ₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Ψ₀) (Ioo (-r₀) r₀ ×ˢ O_S2))
    (hΨ₀_U : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, Ψ₀ r q ∈ U)
    (hΨ₀_H : ∀ q ∈ O_S2, Ψ₀ 0 q ∈ S.horizonCylinder)
    (hΨ₀_rf : ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, r_fn (Ψ₀ r q) = r)
    (hΨ₀_eq : ∀ θ : ℝ, ∀ r ∈ Ioo (-r₀) r₀, ∀ q ∈ O_S2, ΦZ_col θ (Ψ₀ r q) = Ψ₀ r (rotZ3 θ q))
    (hNHEK : ∀ q ∈ unitSphere2, ∀ u w : Vec3,
      @inner ℝ Vec3 _ q u = 0 → @inner ℝ Vec3 _ q w = 0 →
      bilinForm4 (S.g (Ψ₀ 0 q)) (fderiv ℝ (Ψ₀ 0) q u) (fderiv ℝ (Ψ₀ 0) q w) =
        a₀ ^ 2 * (1 + (q 2) ^ 2) * @inner ℝ Vec3 _ u w +
        a₀ ^ 2 * ((3 + (q 2) ^ 2) / (1 + (q 2) ^ 2)) *
          (q 0 * u 1 - q 1 * u 0) * (q 0 * w 1 - q 1 * w 0))
    (hFlow₁ : IsEffectivePeriodicKillingFlow4
      S.g stationaryVec4 stationaryFlow4 Z_col ΦZ_col
      (boostedSubcollar4 U r_fn r₁) S.horizonCylinder) :
    ∃ r_c : ℝ, 0 < r_c ∧ r_c ≤ r_orb ∧
      (∀ r ∈ Ioo (-r_c) r_c, ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
        0 < killingNorm4 stationaryVec4 S.g (Ψ₀ r (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y))) ∧
      (∀ r ∈ Ioo (-r_c) r_c,
        AntitoneOn
          (fun y => killingNorm4 stationaryVec4 S.g (Ψ₀ r (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)))
          (Icc (1 / 2 : ℝ) 1)) ∧
      (∀ r ∈ Ioo (-r_c) r_c,
        MonotoneOn
          (fun y => killingNorm4 stationaryVec4 S.g (Ψ₀ r (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)))
          (Icc (-1 : ℝ) (-(1 / 2)))) := by
  let F_X : ℝ × Vec3 → ℝ := fun p => killingNorm4 stationaryVec4 S.g (Ψ₀ p.1 p.2)
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr_orb_pos hr_orb_le
  have hSub1 : Ioo (-r₁) r₁ ×ˢ O_S2 ⊆ Ioo (-r₀) r₀ ×ˢ O_S2 :=
    Set.prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩) Subset.rfl
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F_X (Ioo (-r₁) r₁ ×ˢ O_S2) := by
    have hfn : F_X = fun p => S.g (Ψ₀ p.1 p.2) 0 0 :=
      funext fun p => S.killingNorm_stationary_eq_g00 _
    rw [hfn]
    exact ((S.horizon_data.vacuum.smooth 0 0).mono hU_sub).comp (hΨ₀_sm.mono hSub1)
      fun p hp => hΨ₀_U p.1 (hSub1 hp).1 p.2 hp.2
  have hF_C2 : ContDiffOn ℝ 2 F_X (Ioo (-r₁) r₁ ×ˢ O_S2) := hF_sm.of_le (by simp)
  have hArc_O : meridianArc2 ⊆ O_S2 := meridianArc2_subset_unitSphere2.trans hS2_O
  have hOpenP1 : IsOpen ((Set.univ : Set ℝ) ×ˢ boostedSubcollar4 U r_fn r₁) :=
    isOpen_univ.prod hFlow₁.isOpen_domain
  have hF_even : ∀ r ∈ Ioo (-r₁) r₁, ∀ u y : ℝ,
      mkVec3 u 0 y ∈ O_S2 → mkVec3 (-u) 0 y ∈ O_S2 →
      F_X (r, mkVec3 (-u) 0 y) = F_X (r, mkVec3 u 0 y) := by
    intro r hr u y hu_O _hnu_O
    have hr0 : r ∈ Ioo (-r₀) r₀ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    let q := mkVec3 u 0 y
    let x := Ψ₀ r q
    have hx_U1 : x ∈ boostedSubcollar4 U r_fn r₁ := by
      refine ⟨hΨ₀_U r hr0 q hu_O, ?_⟩
      rw [hΨ₀_rf r hr0 q hu_O]; exact abs_lt.mpr hr
    have hrot_pi : rotZ3 Real.pi q = mkVec3 (-u) 0 y := by
      ext i; fin_cases i <;> simp [q, rotZ3, mkVec3, Real.cos_pi, Real.sin_pi]
    have hΦ_eq : ΦZ_col Real.pi x = Ψ₀ r (mkVec3 (-u) 0 y) := by
      dsimp [x]; rw [hΨ₀_eq Real.pi r hr0 q hu_O, hrot_pi]
    have hΦ_d : DifferentiableAt ℝ (ΦZ_col Real.pi) x :=
      (((hFlow₁.smooth_flow_Z.contDiffAt (hOpenP1.mem_nhds ⟨trivial, hx_U1⟩)).of_le
        (by simp)).differentiableAt one_ne_zero).comp x
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) Real.pi x).differentiableAt
    have hD_T : fderiv ℝ (ΦZ_col Real.pi) x (stationaryVec4 x) =
        stationaryVec4 (ΦZ_col Real.pi x) := by
      have hT_d : HasDerivAt (fun s : ℝ => stationaryFlow4 s x) (stationaryVec4 x) 0 := by
        simpa [stationaryFlow4, stationaryVec4] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add x
      have hT_d' : HasDerivAt (fun s : ℝ => stationaryFlow4 s (ΦZ_col Real.pi x))
          (stationaryVec4 (ΦZ_col Real.pi x)) 0 := by
        simpa [stationaryFlow4, stationaryVec4] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add (ΦZ_col Real.pi x)
      have h0s : stationaryFlow4 0 x = x := by simp [stationaryFlow4]
      have hAt : HasFDerivAt (ΦZ_col Real.pi) (fderiv ℝ (ΦZ_col Real.pi) x)
          (stationaryFlow4 0 x) := by
        rw [h0s]; exact hΦ_d.hasFDerivAt
      have hc := hAt.comp_hasDerivAt (0 : ℝ) hT_d
      have hfn : ((ΦZ_col Real.pi) ∘ fun s : ℝ => stationaryFlow4 s x) =
          fun s : ℝ => stationaryFlow4 s (ΦZ_col Real.pi x) :=
        funext fun s => (hFlow₁.flows_commute s Real.pi x hx_U1).symm
      rw [hfn] at hc
      exact hc.unique hT_d'
    have hjac : ∀ σ : Fin 4,
        (fderiv ℝ (ΦZ_col Real.pi) x (stationaryVec4 x)) σ =
          ∑ μ : Fin 4, jacobianMat4 (ΦZ_col Real.pi) x σ μ * stationaryVec4 x μ := by
      intro σ
      have hv : stationaryVec4 x = ∑ μ : Fin 4, (stationaryVec4 x μ) • basisVec4 μ := by
        ext ν
        have hbm : ∀ μ : Fin 4, (basisVec4 μ : Vec4) ν = if μ = ν then 1 else 0 := by
          intro μ; change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply, eq_comm]
        simp [hbm]
      have hproj : ContinuousLinearMap.comp (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ)
          (fderiv ℝ (ΦZ_col Real.pi) x) = fderiv ℝ (fun z => ΦZ_col Real.pi z σ) x :=
        ((EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp x hΦ_d.hasFDerivAt).fderiv.symm
      change (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ) (fderiv ℝ (ΦZ_col Real.pi) x (stationaryVec4 x)) = _
      rw [← ContinuousLinearMap.comp_apply, hproj]
      conv_lhs => rw [hv]; rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
    dsimp [F_X]
    rw [← hΦ_eq]
    have hiso := hFlow₁.flow_isometry Real.pi x hx_U1
    unfold killingNorm4 quadForm4 bilinForm4
    conv_rhs => rw [← hiso]
    unfold pullbackSym2_4
    have hT_coord : ∀ α : Fin 4,
        stationaryVec4 (ΦZ_col Real.pi x) α =
          ∑ μ : Fin 4, jacobianMat4 (ΦZ_col Real.pi) x α μ * stationaryVec4 x μ := by
      intro α; rw [← hD_T, hjac α]
    simp_rw [hT_coord]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  -- Exact horizon value `F_X (0, q₀ y) = 4 * Ω_rot ^ 2 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)` on `[-1, 1]`
  have hFX_at0 : ∀ y ∈ Icc (-1 : ℝ) 1,
      F_X (0, mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y) =
        4 * Ω_rot ^ 2 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
    intro y hy
    let q₀ := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
    have hq_S2 : q₀ ∈ unitSphere2 := mkVec3_sqrt_mem_unitSphere2 hy
    have hq_O : q₀ ∈ O_S2 := hS2_O hq_S2
    have h0_r0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
    let x₀ := Ψ₀ 0 q₀
    have hx₀H : x₀ ∈ S.horizonCylinder := hΨ₀_H q₀ hq_O
    have hx₀Ω : x₀ ∈ stationaryCylinder4 S.Ω₃ := hU_sub (hΨ₀_U 0 h0_r0 q₀ hq_O)
    have hlor := S.horizon_data.vacuum.lorentzian x₀ hx₀Ω
    have hgs : ∀ a b : Fin 4, S.g x₀ b a = S.g x₀ a b := fun a b => by
      have := congr_fun (congr_fun hlor.isSymm a) b
      simpa [Matrix.transpose_apply] using this
    let u_az : Vec3 := mkVec3 (-q₀ 1) (q₀ 0) 0
    have hu_orth : @inner ℝ Vec3 _ q₀ u_az = 0 := by
      rw [vec3_inner_eq_sum, Fin.sum_univ_three]; simp [q₀, u_az, mkVec3]
    have hZ_eq : Z_col x₀ = fderiv ℝ (Ψ₀ 0) q₀ u_az :=
      (psi0_fderiv_azimuth_eq_Z_ci hOpen_O hΦZ_gen hΨ₀_sm hΨ₀_U hΨ₀_eq h0_r0 hq_O).symm
    have hKK : quadForm4 (S.g x₀) (stationaryVec4 x₀ - Ω_rot • Z_col x₀) = 0 := hK_null x₀ hx₀H
    have hKZ : bilinForm4 (S.g x₀) (stationaryVec4 x₀ - Ω_rot • Z_col x₀) (Z_col x₀) = 0 := by
      have h0 := horizon_gen_orth_psi0 hOpenU hOpen_O hr₀ hrf_sm hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hK_norm hq_O u_az
      simpa only [collarHorizonGen4, x₀, ← hZ_eq] using h0
    have hTT_eq : killingNorm4 stationaryVec4 S.g x₀ =
        Ω_rot ^ 2 * bilinForm4 (S.g x₀) (Z_col x₀) (Z_col x₀) := by
      dsimp only [killingNorm4, quadForm4, bilinForm4] at hKK hKZ ⊢
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four] at hKK hKZ ⊢
      simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3] at hKK hKZ ⊢
      linear_combination hKK + 2 * Ω_rot * hKZ
    dsimp [F_X]
    change killingNorm4 stationaryVec4 S.g x₀ = _
    rw [hTT_eq, hZ_eq, hNHEK q₀ hq_S2 u_az u_az hu_orth hu_orth]
    rw [vec3_inner_eq_sum, Fin.sum_univ_three]
    have hsq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 :=
      Real.sq_sqrt (by nlinarith [hy.1, hy.2])
    have hy1_pos : 0 < 1 + y ^ 2 := by positivity
    simp only [q₀, u_az, mkVec3_zero, mkVec3_one, mkVec3_two]
    field_simp [hy1_pos.ne']
    rw [hsq]
    ring
  -- Evaluate `evenSphereDerivY F_X 0 y = -16 * Ω_rot ^ 2 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2` on `[-1, 1]`
  have hdy_cont := continuousOn_evenSphereDerivY hOpen_O hArc_O hF_C2 hF_even
  have h0_r1 : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith, hr₁_pos⟩
  have hdy_at0 : ∀ y ∈ Icc (-1 : ℝ) 1,
      evenSphereDerivY F_X 0 y = -16 * Ω_rot ^ 2 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by
    have hioo : ∀ y ∈ Ioo (-1 : ℝ) 1,
        evenSphereDerivY F_X 0 y = -16 * Ω_rot ^ 2 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by
      intro y hy
      have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
      have hd1 := hasDerivAt_evenSphereExtY_y hOpen_O hArc_O hF_C2 hF_even h0_r1 y
      have hcl : evenSphereDerivYClamped F_X 0 y = evenSphereDerivY F_X 0 y := by
        unfold evenSphereDerivYClamped; rw [clampLat1_eq_of_mem hy_cc]
      rw [hcl] at hd1
      let g_rat : ℝ → ℝ := fun z => 4 * Ω_rot ^ 2 * a₀ ^ 2 * (1 - z ^ 2) / (1 + z ^ 2)
      have hev : evenSphereExtY F_X 0 =ᶠ[𝓝 y] g_rat := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        unfold evenSphereExtY
        have h1 : ¬ z < -1 := not_lt.mpr hz.1.le
        have h2 : ¬ 1 < z := not_lt.mpr hz.2.le
        simp only [h1, h2, ↓reduceIte]
        exact hFX_at0 z ⟨hz.1.le, hz.2.le⟩
      have hy1_ne : 1 + y ^ 2 ≠ 0 := by positivity
      have hd_num : HasDerivAt (fun z : ℝ => 4 * Ω_rot ^ 2 * a₀ ^ 2 * (1 - z ^ 2))
          (4 * Ω_rot ^ 2 * a₀ ^ 2 * (-(2 * y))) y := by
        have h1 : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (0 - 2 * y ^ (2 - 1)) y :=
          (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y)
        have h2 := h1.const_mul (4 * Ω_rot ^ 2 * a₀ ^ 2)
        convert h2 using 1; ring
      have hd_den : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * y) y := by
        have h1 := (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_pow 2 y)
        convert h1 using 1; ring
      have hd_rat : HasDerivAt g_rat (-16 * Ω_rot ^ 2 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2) y := by
        have hq := hd_num.div hd_den hy1_ne
        convert hq using 1
        field_simp [hy1_ne]; ring
      exact (hd1.congr_of_eventuallyEq hev.symm).unique hd_rat
    have hlhs_c : ContinuousOn (evenSphereDerivY F_X 0) (Icc (-1 : ℝ) 1) :=
      hdy_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨h0_r1, hy⟩
    have hrhs_c : ContinuousOn (fun y : ℝ => -16 * Ω_rot ^ 2 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2)
        (Icc (-1 : ℝ) 1) :=
      ContinuousOn.div
        (continuousOn_const.mul continuousOn_id)
        ((continuousOn_const.add (continuousOn_id.pow 2)).pow 2)
        fun y _ => by positivity
    intro y hy
    have hy_cl : y ∈ closure (Ioo (-1 : ℝ) 1) := by
      rwa [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    have _hnhds : Filter.NeBot (𝓝[Ioo (-1 : ℝ) 1] y) :=
      mem_closure_iff_nhdsWithin_neBot.mp hy_cl
    have ht1 : Filter.Tendsto (evenSphereDerivY F_X 0) (𝓝[Ioo (-1 : ℝ) 1] y)
        (𝓝 (evenSphereDerivY F_X 0 y)) :=
      (hlhs_c y hy).mono Ioo_subset_Icc_self
    have ht2 : Filter.Tendsto (fun z : ℝ => -16 * Ω_rot ^ 2 * a₀ ^ 2 * z / (1 + z ^ 2) ^ 2)
        (𝓝[Ioo (-1 : ℝ) 1] y)
        (𝓝 (-16 * Ω_rot ^ 2 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2)) :=
      (hrhs_c y hy).mono Ioo_subset_Icc_self
    have ht1' : Filter.Tendsto (fun z : ℝ => -16 * Ω_rot ^ 2 * a₀ ^ 2 * z / (1 + z ^ 2) ^ 2)
        (𝓝[Ioo (-1 : ℝ) 1] y) (𝓝 (evenSphereDerivY F_X 0 y)) :=
      ht1.congr' (eventually_nhdsWithin_of_forall fun z hz => hioo z hz)
    exact tendsto_nhds_unique ht1' ht2
  -- Uniform compactness threshold `r_c ∈ (0, r_orb]`
  let r_h : ℝ := r_orb / 2
  have hr_h_pos : 0 < r_h := half_pos hr_orb_pos
  have hr_h_lt_r1 : r_h < r₁ :=
    lt_of_lt_of_le (half_lt_self hr_orb_pos) hr_orb_le
  let f_mer : ℝ × ℝ → ℝ := fun p => F_X (p.1, mkVec3 (Real.sqrt (1 - p.2 ^ 2)) 0 p.2)
  have hf_mer_cont : ContinuousOn f_mer (Icc (-r_h) r_h ×ˢ Icc (-1 : ℝ) 1) :=
    hF_sm.continuousOn.comp
      (continuous_fst.prodMk
        (continuous_mkVec3_of_coords
          (Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2)))
          continuous_const continuous_snd)).continuousOn
      fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        hArc_O (mkVec3_sqrt_mem_meridianArc2 hp.2)⟩
  have hdy_box_cont : ContinuousOn (Function.uncurry (evenSphereDerivY F_X))
      (Icc (-r_h) r_h ×ˢ Icc (-1 : ℝ) 1) :=
    hdy_cont.mono (Set.prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩) Subset.rfl)
  let c₀ : ℝ := Ω_rot ^ 2 * a₀ ^ 2
  have hc₀_pos : 0 < c₀ := mul_pos (sq_pos_of_ne_zero hΩ_ne) (sq_pos_of_pos ha₀)
  let B_eq : Set (ℝ × ℝ) := Icc (-r_h) r_h ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)
  let B_up : Set (ℝ × ℝ) := Icc (-r_h) r_h ×ˢ Icc (1 / 2 : ℝ) 1
  let B_dn : Set (ℝ × ℝ) := Icc (-r_h) r_h ×ˢ Icc (-1 : ℝ) (-(1 / 2))
  let Bad_e : Set (ℝ × ℝ) :=
    {p ∈ B_eq | f_mer p ≤ c₀} ∪
    ({p ∈ B_up | -c₀ ≤ evenSphereDerivY F_X p.1 p.2} ∪
     {p ∈ B_dn | evenSphereDerivY F_X p.1 p.2 ≤ c₀})
  have hBad1_cpt : IsCompact {p ∈ B_eq | f_mer p ≤ c₀} := by
    have hsub : B_eq ⊆ Icc (-r_h) r_h ×ˢ Icc (-1 : ℝ) 1 :=
      Set.prod_mono Subset.rfl (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    obtain ⟨F, hF_cl, hF_eq⟩ := continuousOn_iff_isClosed.mp (hf_mer_cont.mono hsub) (Iic c₀) isClosed_Iic
    have heq : {p ∈ B_eq | f_mer p ≤ c₀} = F ∩ B_eq := by
      ext p; constructor
      · intro hp; have hm : p ∈ f_mer ⁻¹' Iic c₀ ∩ B_eq := ⟨hp.2, hp.1⟩; rwa [hF_eq] at hm
      · intro hp; rw [← hF_eq] at hp; exact ⟨hp.2, hp.1⟩
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).inter_left hF_cl
  have hBad2_cpt : IsCompact {p ∈ B_up | -c₀ ≤ evenSphereDerivY F_X p.1 p.2} := by
    have hsub : B_up ⊆ Icc (-r_h) r_h ×ˢ Icc (-1 : ℝ) 1 :=
      Set.prod_mono Subset.rfl (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    obtain ⟨F, hF_cl, hF_eq⟩ :=
      continuousOn_iff_isClosed.mp (hdy_box_cont.mono hsub) (Ici (-c₀)) isClosed_Ici
    have heq : {p ∈ B_up | -c₀ ≤ evenSphereDerivY F_X p.1 p.2} = F ∩ B_up := by
      ext p; constructor
      · intro hp; have hm : p ∈ Function.uncurry (evenSphereDerivY F_X) ⁻¹' Ici (-c₀) ∩ B_up := ⟨hp.2, hp.1⟩
        rwa [hF_eq] at hm
      · intro hp; rw [← hF_eq] at hp; exact ⟨hp.2, hp.1⟩
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).inter_left hF_cl
  have hBad3_cpt : IsCompact {p ∈ B_dn | evenSphereDerivY F_X p.1 p.2 ≤ c₀} := by
    have hsub : B_dn ⊆ Icc (-r_h) r_h ×ˢ Icc (-1 : ℝ) 1 :=
      Set.prod_mono Subset.rfl (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    obtain ⟨F, hF_cl, hF_eq⟩ :=
      continuousOn_iff_isClosed.mp (hdy_box_cont.mono hsub) (Iic c₀) isClosed_Iic
    have heq : {p ∈ B_dn | evenSphereDerivY F_X p.1 p.2 ≤ c₀} = F ∩ B_dn := by
      ext p; constructor
      · intro hp; have hm : p ∈ Function.uncurry (evenSphereDerivY F_X) ⁻¹' Iic c₀ ∩ B_dn := ⟨hp.2, hp.1⟩
        rwa [hF_eq] at hm
      · intro hp; rw [← hF_eq] at hp; exact ⟨hp.2, hp.1⟩
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).inter_left hF_cl
  have hBade_cpt : IsCompact Bad_e := hBad1_cpt.union (hBad2_cpt.union hBad3_cpt)
  have h0_not_bade : ∀ y : ℝ, ((0 : ℝ), y) ∉ Bad_e := by
    intro y hbad
    rcases hbad with ⟨⟨_, hy⟩, hle⟩ | ⟨⟨_, hy⟩, hge⟩ | ⟨⟨_, hy⟩, hle⟩
    · have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp [f_mer] at hle
      rw [hFX_at0 y hy_cc] at hle
      have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
      have hy1_pos : 0 < 1 + y ^ 2 := by positivity
      have hgt : c₀ < 4 * Ω_rot ^ 2 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
        rw [lt_div_iff₀ hy1_pos]; dsimp [c₀]; nlinarith [hc₀_pos, hy2]
      linarith
    · have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [hdy_at0 y hy_cc] at hge
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      have hden_pos : 0 < (1 + y ^ 2) ^ 2 := by positivity
      have hlt : -16 * Ω_rot ^ 2 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 < -c₀ := by
        rw [div_lt_iff₀ hden_pos]; dsimp [c₀]
        have hden_le : (1 + y ^ 2) ^ 2 ≤ 4 := by nlinarith [hy2, sq_nonneg y]
        nlinarith [hc₀_pos, hy.1, hden_le]
      linarith
    · have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [hdy_at0 y hy_cc] at hle
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      have hden_pos : 0 < (1 + y ^ 2) ^ 2 := by positivity
      have hgt : c₀ < -16 * Ω_rot ^ 2 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2 := by
        rw [lt_div_iff₀ hden_pos]; dsimp [c₀]
        have hden_le : (1 + y ^ 2) ^ 2 ≤ 4 := by nlinarith [hy2, sq_nonneg y]
        nlinarith [hc₀_pos, hy.2, hden_le]
      linarith
  have hex_rc : ∃ r_c : ℝ, 0 < r_c ∧ r_c ≤ r_h ∧
      ∀ r ∈ Ioo (-r_c) r_c,
        (∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), c₀ < f_mer (r, y)) ∧
        (∀ y ∈ Icc (1 / 2 : ℝ) 1, evenSphereDerivY F_X r y < -c₀) ∧
        (∀ y ∈ Icc (-1 : ℝ) (-(1 / 2)), c₀ < evenSphereDerivY F_X r y) := by
    by_cases hne : Bad_e.Nonempty
    · obtain ⟨p_min, hp_min, hmin⟩ := hBade_cpt.exists_isMinOn hne
        (continuous_abs.comp continuous_fst).continuousOn
      have hrp_pos : 0 < |p_min.1| :=
        abs_pos.mpr fun h0 => h0_not_bade p_min.2 (by rwa [← h0, Prod.mk.eta])
      let r_c := min r_h (|p_min.1| / 2)
      refine ⟨r_c, lt_min hr_h_pos (half_pos hrp_pos), min_le_left _ _, fun r hr => ?_⟩
      have hr_rh : r ∈ Icc (-r_h) r_h :=
        ⟨le_trans (neg_le_neg (min_le_left _ _)) hr.1.le, le_trans hr.2.le (min_le_left _ _)⟩
      have hnot_in : ∀ y : ℝ, (r, y) ∉ Bad_e := by
        intro y hb
        have h1 : |p_min.1| ≤ |r| := hmin hb
        have h2 : |r| < |p_min.1| / 2 := lt_of_lt_of_le (abs_lt.mpr hr) (min_le_right _ _)
        linarith
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
      · by_contra hle; push Not at hle; exact hnot_in y (Or.inl ⟨⟨hr_rh, hy⟩, hle⟩)
      · by_contra hge; push Not at hge; exact hnot_in y (Or.inr (Or.inl ⟨⟨hr_rh, hy⟩, hge⟩))
      · by_contra hle; push Not at hle; exact hnot_in y (Or.inr (Or.inr ⟨⟨hr_rh, hy⟩, hle⟩))
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨r_h, hr_h_pos, le_rfl, fun r hr => ?_⟩
      have hr_rh : r ∈ Icc (-r_h) r_h := ⟨hr.1.le, hr.2.le⟩
      have hnot_in : ∀ y : ℝ, (r, y) ∉ Bad_e := fun y => by rw [hne]; exact Set.notMem_empty _
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
      · by_contra hle; push Not at hle; exact hnot_in y (Or.inl ⟨⟨hr_rh, hy⟩, hle⟩)
      · by_contra hge; push Not at hge; exact hnot_in y (Or.inr (Or.inl ⟨⟨hr_rh, hy⟩, hge⟩))
      · by_contra hle; push Not at hle; exact hnot_in y (Or.inr (Or.inr ⟨⟨hr_rh, hy⟩, hle⟩))
  obtain ⟨r_c, hr_c_pos, hr_c_le_rh, hrc_props⟩ := hex_rc
  refine ⟨r_c, hr_c_pos, le_trans hr_c_le_rh (half_le_self hr_orb_pos.le),
    fun r hr y hy => lt_trans hc₀_pos ((hrc_props r hr).1 y hy),
    fun r hr => ?_, fun r hr => ?_⟩
  · have hr1 : r ∈ Ioo (-r₁) r₁ :=
      ⟨lt_of_lt_of_le (neg_lt_neg (lt_of_le_of_lt hr_c_le_rh hr_h_lt_r1)) hr.1.le,
       lt_of_le_of_lt hr.2.le (lt_of_le_of_lt hr_c_le_rh hr_h_lt_r1)⟩
    have hd_all : ∀ y : ℝ, HasDerivAt (evenSphereExtY F_X r) (evenSphereDerivYClamped F_X r y) y :=
      hasDerivAt_evenSphereExtY_y hOpen_O hArc_O hF_C2 hF_even hr1
    have hanti : AntitoneOn (evenSphereExtY F_X r) (Icc (1 / 2 : ℝ) 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun y _ => (hd_all y).continuousAt.continuousWithinAt
      · exact fun y _ => (hd_all y).differentiableAt.differentiableWithinAt
      · intro y hy_int
        have hy := interior_subset hy_int
        have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
        rw [(hd_all y).deriv]
        unfold evenSphereDerivYClamped
        rw [clampLat1_eq_of_mem hy_cc]
        linarith [(hrc_props r hr).2.1 y hy, hc₀_pos]
    refine hanti.congr fun y hy => ?_
    unfold evenSphereExtY
    have h1 : ¬ y < -1 := by linarith [hy.1]
    have h2 : ¬ 1 < y := by linarith [hy.2]
    simp only [h1, h2, ↓reduceIte, F_X]
  · have hr1 : r ∈ Ioo (-r₁) r₁ :=
      ⟨lt_of_lt_of_le (neg_lt_neg (lt_of_le_of_lt hr_c_le_rh hr_h_lt_r1)) hr.1.le,
       lt_of_le_of_lt hr.2.le (lt_of_le_of_lt hr_c_le_rh hr_h_lt_r1)⟩
    have hd_all : ∀ y : ℝ, HasDerivAt (evenSphereExtY F_X r) (evenSphereDerivYClamped F_X r y) y :=
      hasDerivAt_evenSphereExtY_y hOpen_O hArc_O hF_C2 hF_even hr1
    have hmono : MonotoneOn (evenSphereExtY F_X r) (Icc (-1 : ℝ) (-(1 / 2))) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun y _ => (hd_all y).continuousAt.continuousWithinAt
      · exact fun y _ => (hd_all y).differentiableAt.differentiableWithinAt
      · intro y hy_int
        have hy := interior_subset hy_int
        have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
        rw [(hd_all y).deriv]
        unfold evenSphereDerivYClamped
        rw [clampLat1_eq_of_mem hy_cc]
        linarith [(hrc_props r hr).2.2 y hy, hc₀_pos]
    refine hmono.congr fun y hy => ?_
    unfold evenSphereExtY
    have h1 : ¬ y < -1 := by linarith [hy.1]
    have h2 : ¬ 1 < y := by linarith [hy.2]
    simp only [h1, h2, ↓reduceIte, F_X]

set_option maxHeartbeats 800000 in
/-- **Hawking Collar Synthesis Theorem (`exists_calibrated_hawking_collar`)**:
synthesizes a complete `CalibratedHawkingCollar4 S` around `S.horizonCylinder = ℝ × ∂Q` directly
from `S.horizon_data` via `RotatingDegenerateHawkingRigidity` (`#999`). -/
theorem exists_calibrated_hawking_collar : Nonempty (CalibratedHawkingCollar4 S) := by
  have hGnc := exists_stationary_gnc_collar S.horizon_data
  rcases hGnc.exists_gnc_collar with
    ⟨U, Z_col, L₀, ΦZ_col, r_aff, r_fn, Γ_DL, A_aux, Ψ₀, O_S2, Ω_rot, a₀, r₀, C_collar, hW⟩
  rcases subcollar_killing_of_stationary_gnc_collar_witness S.horizon_data ⟨hW⟩ with
    ⟨r₁, hr₁_pos, hr₁_le, hKill₁, hFlow₁, _hDegH₁⟩
  rcases hW with
    ⟨hOpenU, hU_Ω, _hH_U, hΩ_ne, ha₀, hr₀, hCcol, hΦT_U,
     hZ_sm, _hL₀_sm, _hra_sm, hrf_sm, hΓ_sm,
     hH_rf, _hH_ra, _hrf_lt, hrf_reg, hrf_null,
     hΓ_bds, hrf_def, hra_ΦT, hra_ΦZ, hΓ_ΦT, hΓ_ΦZ, _hT_Γ, _hZ_Γ, hL₀_Γ, hboost_norm,
     hΦZ_sm, hΦZ_U, hΦZ_H, hΦZ_zero, hΦZ_add, hΦZ_per, hΦZ_eff, hΦZ_gen, hTZ, hFlows,
     _hL₀_calU, _hKL₀_H, hL₀_null, _hL₀_geod, _hL₀_Z, _hL₀_T, _hL₀_gauge,
     hK_ne, hK_null, hK_norm, hK_geod, _hjets,
     hOpen_O, hS2_O, hrot_O, hΨ₀_sm, hΨ₀_U, hΨ₀_H, hΨ₀_rf, hΨ₀_deriv, hΨ₀_eq, hΨ₀_cov,
     hKL₀, hL₀_orth, hΓ_nhek, hNHEK, hMerid_deriv, _hA_rest⟩
  have hrf_ΦT : ∀ s : ℝ, ∀ x ∈ U, r_fn (stationaryFlow4 s x) = r_fn x := fun s x hx => by
    rw [hrf_def (stationaryFlow4 s x) (hΦT_U s hx), hra_ΦT s x hx, hΓ_ΦT s x hx, ← hrf_def x hx]
  have hrf_ΦZ : ∀ θ : ℝ, ∀ x ∈ U, r_fn (ΦZ_col θ x) = r_fn x := fun θ x hx => by
    rw [hrf_def (ΦZ_col θ x) (hΦZ_U θ hx), hra_ΦZ θ x hx, hΓ_ΦZ θ x hx, ← hrf_def x hx]
  obtain ⟨r_orb, hr_orb_pos, hr_orb_le, h_axis, h_mer_orb⟩ :=
    S.collar_meridian_orbit_and_axis_bounds hOpenU hU_Ω ha₀ hr₀ hCcol hr₁_pos hr₁_le
      hZ_sm hrf_sm hΓ_sm hΓ_bds hΓ_ΦZ hL₀_Γ hboost_norm hrf_null hΦZ_zero hΦZ_gen
      hrf_ΦT hrf_ΦZ hL₀_null hK_null hK_norm hOpen_O hS2_O hrot_O
      hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_deriv hΨ₀_eq hKL₀ hL₀_orth hΓ_nhek hNHEK hMerid_deriv hFlow₁
  obtain ⟨r_c, hr_c_pos, hr_c_le_orb, h_eq_pos, h_anti_up, h_mono_dn⟩ :=
    S.collar_ergoregion_meridian_profile hU_Ω hΩ_ne ha₀ hr₀ hr₁_le hr_orb_pos hr_orb_le
      hrf_sm hΦZ_gen hK_null hK_norm hOpenU hOpen_O hS2_O
      hΨ₀_sm hΨ₀_U hΨ₀_H hΨ₀_rf hΨ₀_eq hNHEK hFlow₁
  have hr_c_le_r1 : r_c ≤ r₁ := le_trans hr_c_le_orb hr_orb_le
  have hr_c_le_r0 : r_c ≤ r₀ := le_trans hr_c_le_r1 hr₁_le
  -- Subcollar family `U_sub r_s = boostedSubcollar4 U r_fn r_s` and spatial projection `W_sub r_s`
  let U_sub : ℝ → Set Vec4 := fun r_s => boostedSubcollar4 U r_fn r_s
  let W_sub : ℝ → Set Vec3 := fun r_s => {q ∈ S.Ω₃ | spacetimePoint4 0 q ∈ U_sub r_s}
  have hSub_props : ∀ {r_s : ℝ}, 0 < r_s → r_s ≤ r₁ →
      IsOpen (U_sub r_s) ∧
      U_sub r_s = stationaryCylinder4 (W_sub r_s) ∧
      IsOpen (W_sub r_s) ∧
      W_sub r_s ⊆ S.Ω₃ ∧
      S.horizonSection3 ⊆ W_sub r_s ∧
      U_sub r_s =
        (fun p : ℝ × ℝ × Vec3 => stationaryFlow4 p.1 (Ψ₀ p.2.1 p.2.2)) ''
          (Set.univ ×ˢ (Ioo (-r_s) r_s ×ˢ unitSphere2)) ∧
      IsConnected (U_sub r_s) ∧
      IsConnected (W_sub r_s) := by
    intro r_s hrs_pos hrs_le
    have hrs_r0 : r_s ≤ r₀ := le_trans hrs_le hr₁_le
    have hsub4 := subcollar_open_and_equivariant_of_boosted_collar
      hOpenU hrs_pos hrf_sm.continuousOn hH_rf hΦT_U hΦZ_U hrf_ΦT hrf_ΦZ
    have hcyl_eq : U_sub r_s = stationaryCylinder4 (W_sub r_s) := by
      ext x
      constructor
      · intro hx
        change spatialProj4 x ∈ W_sub r_s
        refine ⟨hU_Ω hx.1, ?_⟩
        have hfl : stationaryFlow4 (-x 0) x = spacetimePoint4 0 (spatialProj4 x) := by
          conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 x, stationaryFlow4_spacetimePoint4_e4]
          simp
        rw [← hfl]
        exact hsub4.2.2.2.1 (-x 0) hx
      · intro hx
        rcases hx with ⟨_hqΩ, hx0⟩
        have hfl : stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) = x := by
          rw [stationaryFlow4_spacetimePoint4_e4, zero_add, spacetimePoint4_spatialProj4_e4]
        rw [← hfl]
        exact hsub4.2.2.2.1 (x 0) hx0
    have hW_open : IsOpen (W_sub r_s) := by
      apply isOpen_of_isOpen_stationaryCylinder4_e4
      rw [← hcyl_eq]; exact hsub4.1
    have hH_W : S.horizonSection3 ⊆ W_sub r_s := by
      intro q hq
      refine ⟨S.horizonSection3_sub_Ω₃ hq, ?_⟩
      exact hsub4.2.2.1 (by simpa [NontrappingFreeRotatingDegenerateVacuumExterior4.horizonSection3,
        stationaryCylinder4, spatialProj4_spacetimePoint4_e4] using hq)
    have himg : U_sub r_s =
        (fun p : ℝ × ℝ × Vec3 => stationaryFlow4 p.1 (Ψ₀ p.2.1 p.2.2)) ''
          (Set.univ ×ˢ (Ioo (-r_s) r_s ×ˢ unitSphere2)) := by
      ext x
      constructor
      · rintro ⟨hxU, hr_lt⟩
        obtain ⟨v, q, hq_S2, hvq⟩ := hΨ₀_cov x hxU
        exact ⟨(v, r_fn x, q), ⟨trivial, abs_lt.mp hr_lt, hq_S2⟩, hvq⟩
      · rintro ⟨⟨v, r, q⟩, ⟨_, hr_ioo, hq_S2⟩, rfl⟩
        have hr0_mem : r ∈ Ioo (-r₀) r₀ :=
          ⟨lt_of_le_of_lt (neg_le_neg hrs_r0) hr_ioo.1, lt_of_lt_of_le hr_ioo.2 hrs_r0⟩
        have hx0_U : Ψ₀ r q ∈ U := hΨ₀_U r hr0_mem q (hS2_O hq_S2)
        refine ⟨hΦT_U v hx0_U, ?_⟩
        rw [hrf_ΦT v (Ψ₀ r q) hx0_U, hΨ₀_rf r hr0_mem q (hS2_O hq_S2)]
        exact abs_lt.mpr hr_ioo
    have hmap_cont : ContinuousOn
        (fun p : ℝ × ℝ × Vec3 => stationaryFlow4 p.1 (Ψ₀ p.2.1 p.2.2))
        (Set.univ ×ˢ (Ioo (-r_s) r_s ×ˢ unitSphere2)) := by
      have hψ_c : ContinuousOn (fun p : ℝ × ℝ × Vec3 => Ψ₀ p.2.1 p.2.2)
          (Set.univ ×ˢ (Ioo (-r_s) r_s ×ˢ unitSphere2)) :=
        hΨ₀_sm.continuousOn.comp continuous_snd.continuousOn
          fun p hp => ⟨⟨lt_of_le_of_lt (neg_le_neg hrs_r0) hp.2.1.1,
            lt_of_lt_of_le hp.2.1.2 hrs_r0⟩, hS2_O hp.2.2⟩
      unfold stationaryFlow4
      exact hψ_c.add (continuous_fst.continuousOn.smul continuousOn_const)
    have hU_conn : IsConnected (U_sub r_s) := by
      rw [himg]
      exact (isConnected_univ.prod
        ((isConnected_Ioo (by linarith : -r_s < r_s)).prod isConnected_unitSphere2_ci)).image _
        hmap_cont
    have hW_img : W_sub r_s = spatialProj4 '' U_sub r_s := by
      ext q
      constructor
      · intro hq
        exact ⟨spacetimePoint4 0 q, hq.2, spatialProj4_spacetimePoint4_e4 0 q⟩
      · rintro ⟨x, hx, rfl⟩
        rw [hcyl_eq] at hx
        exact hx
    have hW_conn : IsConnected (W_sub r_s) := by
      rw [hW_img]
      exact hU_conn.image _ continuous_spatialProj4_e4.continuousOn
    exact ⟨hsub4.1, hcyl_eq, hW_open, fun _ hq => hq.1, hH_W, himg, hU_conn, hW_conn⟩
  let W_col : Set Vec3 := W_sub r_c
  let U_col : Set Vec4 := stationaryCylinder4 W_col
  obtain ⟨hUc_open, hUc_eq_raw, hWc_open, hWc_sub, hH_Wc, hUc_img, _hUc_conn, hWc_conn⟩ :=
    hSub_props hr_c_pos hr_c_le_r1
  -- Periodic Killing flow and degenerate Killing horizon on `U_col = U_sub r_c`
  have hSub_c := subcollar_open_and_equivariant_of_boosted_collar
    hOpenU hr_c_pos hrf_sm.continuousOn hH_rf hΦT_U hΦZ_U hrf_ΦT hrf_ΦZ
  have hUc_sub_U1 : U_sub r_c ⊆ U_sub r₁ :=
    fun _ hx => ⟨hx.1, lt_of_lt_of_le hx.2 hr_c_le_r1⟩
  obtain ⟨hEff_c, hDeg_c⟩ := periodicFlow_and_degenerateHorizon_of_subcollar_killing S.horizon_data
    hSub_c.1 hSub_c.2.1 hU_Ω hSub_c.2.2.1 hSub_c.2.2.2.1 hSub_c.2.2.2.2
    hZ_sm hrf_sm hH_rf hrf_reg hrf_null
    hΦZ_sm hΦZ_H hΦZ_zero hΦZ_add hΦZ_per hΦZ_eff hΦZ_gen hTZ hFlows
    hK_ne hK_null hK_norm hK_geod (fun x hx => hKill₁ x (hUc_sub_U1 hx))
  have hUc_raw : boostedSubcollar4 U r_fn r_c = U_col := hUc_eq_raw
  have hUc_eq : U_sub r_c = U_col := hUc_eq_raw
  have hUc_cyl : U_sub r_c = stationaryCylinder4 W_col := hUc_eq_raw
  rw [hUc_raw] at hEff_c hDeg_c
  have hStat_c : IsStationaryEffectivePeriodicFlow4 Z_col ΦZ_col S.g U_col :=
    { smooth_Z := hEff_c.smooth_Z
      killing_Z := hEff_c.killing_Z
      commutes_stationary := hEff_c.commutes_with_T
      smooth_flow := hEff_c.smooth_flow_Z
      flow_maps := hEff_c.flow_mapsTo
      flow_zero := hEff_c.flow_zero
      flow_add := hEff_c.flow_add
      flow_stationary := fun θ s x hx => (hEff_c.flows_commute s θ x hx).symm
      flow_generator := hEff_c.flow_generator
      flow_period := hEff_c.flow_period_two_pi
      effective_period := fun θ hθ => by
        obtain ⟨x, hxH, hne⟩ := hEff_c.flow_effective_on_horizon θ hθ
        exact ⟨x, hEff_c.horizon_subset hxH, hne⟩ }
  -- Exterior sign calibration `ε_ext ∈ {1, -1}` across the two connected halves of `U_col \ H`
  let map_gnc : ℝ × ℝ × Vec3 → Vec4 := fun p => stationaryFlow4 p.1 (Ψ₀ p.2.1 p.2.2)
  have hmap_gnc_cont : ContinuousOn map_gnc (Set.univ ×ˢ (Ioo (-r_c) r_c ×ˢ unitSphere2)) := by
    have hψ_c : ContinuousOn (fun p : ℝ × ℝ × Vec3 => Ψ₀ p.2.1 p.2.2)
        (Set.univ ×ˢ (Ioo (-r_c) r_c ×ˢ unitSphere2)) :=
      hΨ₀_sm.continuousOn.comp continuous_snd.continuousOn
        fun p hp => ⟨⟨lt_of_le_of_lt (neg_le_neg hr_c_le_r0) hp.2.1.1,
          lt_of_lt_of_le hp.2.1.2 hr_c_le_r0⟩, hS2_O hp.2.2⟩
    unfold map_gnc stationaryFlow4
    exact hψ_c.add (continuous_fst.continuousOn.smul continuousOn_const)
  let U_pos : Set Vec4 := {x ∈ U_col | 0 < r_fn x}
  let U_neg : Set Vec4 := {x ∈ U_col | r_fn x < 0}
  have hU_pos_img : U_pos = map_gnc '' (Set.univ ×ˢ (Ioo (0 : ℝ) r_c ×ˢ unitSphere2)) := by
    ext x
    constructor
    · rintro ⟨hx_col, hpos⟩
      rw [← hUc_eq] at hx_col
      obtain ⟨v, q, hq_S2, hvq⟩ := hΨ₀_cov x hx_col.1
      exact ⟨(v, r_fn x, q), ⟨trivial, ⟨hpos, (abs_lt.mp hx_col.2).2⟩, hq_S2⟩, hvq⟩
    · rintro ⟨⟨v, r, q⟩, ⟨_, hr_ioo, hq_S2⟩, rfl⟩
      have hr0_mem : r ∈ Ioo (-r₀) r₀ :=
        ⟨by linarith [hr_ioo.1, hr₀], lt_of_lt_of_le hr_ioo.2 hr_c_le_r0⟩
      have hx0_U : Ψ₀ r q ∈ U := hΨ₀_U r hr0_mem q (hS2_O hq_S2)
      have hmem_sub : map_gnc (v, r, q) ∈ U_sub r_c := by
        refine ⟨hΦT_U v hx0_U, ?_⟩
        dsimp [map_gnc]
        rw [hrf_ΦT v (Ψ₀ r q) hx0_U, hΨ₀_rf r hr0_mem q (hS2_O hq_S2), abs_of_pos hr_ioo.1]
        exact hr_ioo.2
      rw [hUc_eq] at hmem_sub
      refine ⟨hmem_sub, ?_⟩
      dsimp [map_gnc]
      rw [hrf_ΦT v (Ψ₀ r q) hx0_U, hΨ₀_rf r hr0_mem q (hS2_O hq_S2)]
      exact hr_ioo.1
  have hU_neg_img : U_neg = map_gnc '' (Set.univ ×ˢ (Ioo (-r_c) (0 : ℝ) ×ˢ unitSphere2)) := by
    ext x
    constructor
    · rintro ⟨hx_col, hneg⟩
      rw [← hUc_eq] at hx_col
      obtain ⟨v, q, hq_S2, hvq⟩ := hΨ₀_cov x hx_col.1
      exact ⟨(v, r_fn x, q), ⟨trivial, ⟨(abs_lt.mp hx_col.2).1, hneg⟩, hq_S2⟩, hvq⟩
    · rintro ⟨⟨v, r, q⟩, ⟨_, hr_ioo, hq_S2⟩, rfl⟩
      have hr0_mem : r ∈ Ioo (-r₀) r₀ :=
        ⟨lt_of_le_of_lt (neg_le_neg hr_c_le_r0) hr_ioo.1, by linarith [hr_ioo.2, hr₀]⟩
      have hx0_U : Ψ₀ r q ∈ U := hΨ₀_U r hr0_mem q (hS2_O hq_S2)
      have hmem_sub : map_gnc (v, r, q) ∈ U_sub r_c := by
        refine ⟨hΦT_U v hx0_U, ?_⟩
        dsimp [map_gnc]
        rw [hrf_ΦT v (Ψ₀ r q) hx0_U, hΨ₀_rf r hr0_mem q (hS2_O hq_S2), abs_of_neg hr_ioo.2]
        linarith [hr_ioo.1]
      rw [hUc_eq] at hmem_sub
      refine ⟨hmem_sub, ?_⟩
      dsimp [map_gnc]
      rw [hrf_ΦT v (Ψ₀ r q) hx0_U, hΨ₀_rf r hr0_mem q (hS2_O hq_S2)]
      exact hr_ioo.2
  have hU_pos_conn : IsConnected U_pos := by
    rw [hU_pos_img]
    exact (isConnected_univ.prod ((isConnected_Ioo hr_c_pos).prod isConnected_unitSphere2_ci)).image _
      (hmap_gnc_cont.mono (Set.prod_mono Subset.rfl
        (Set.prod_mono (fun r hr => ⟨by linarith [hr.1], hr.2⟩) Subset.rfl)))
  have hU_neg_conn : IsConnected U_neg := by
    rw [hU_neg_img]
    exact (isConnected_univ.prod
      ((isConnected_Ioo (by linarith : -r_c < 0)).prod isConnected_unitSphere2_ci)).image _
      (hmap_gnc_cont.mono (Set.prod_mono Subset.rfl
        (Set.prod_mono (fun r hr => ⟨hr.1, by linarith [hr.2]⟩) Subset.rfl)))
  have hrf_zero_iff_H : ∀ x ∈ U_col, r_fn x = 0 ↔ x ∈ S.horizonCylinder := by
    intro x hx
    rw [← hUc_eq] at hx
    unfold NontrappingFreeRotatingDegenerateVacuumExterior4.horizonCylinder
      NontrappingFreeRotatingDegenerateVacuumExterior4.horizonSection3
    rw [hH_rf]
    exact ⟨fun h0 => ⟨hx.1, h0⟩, fun h => h.2⟩
  have hnorm_ne1_of_rf_ne0 : ∀ x ∈ U_col, r_fn x ≠ 0 →
      ‖S.Ψ₃_inv (spatialProj4 x)‖ ≠ 1 := by
    intro x hx hne h1
    have hqΩ : spatialProj4 x ∈ S.Ω₃ := hWc_sub hx
    have hxH : x ∈ S.horizonCylinder := (S.mem_horizonSection3_iff _).mpr ⟨hqΩ, h1⟩
    exact hne ((hrf_zero_iff_H x hx).mpr hxH)
  have hside_dichotomy : ∀ {V : Set Vec4}, IsConnected V → V ⊆ U_col →
      (∀ x ∈ V, r_fn x ≠ 0) →
      (∀ x ∈ V, x ∈ S.exteriorDomain) ∨ (∀ x ∈ V, x ∉ S.exteriorDomain) := by
    intro V hV_conn hV_sub hV_nz
    let fn_n : Vec4 → ℝ := fun x => ‖S.Ψ₃_inv (spatialProj4 x)‖
    have hfn_c : ContinuousOn fn_n U_col :=
      continuous_norm.comp_continuousOn
        (S.Ψ₃_inv_smooth.continuousOn.comp continuous_spatialProj4_e4.continuousOn
          fun x hx => hWc_sub hx)
    have himg_conn : IsPreconnected (fn_n '' V) :=
      hV_conn.isPreconnected.image fn_n (hfn_c.mono hV_sub)
    by_cases hex : ∃ x₀ ∈ V, x₀ ∈ S.exteriorDomain
    · left
      rcases hex with ⟨x₀, hx₀V, hx₀E⟩
      intro x hxV
      have h0_gt : (1 : ℝ) < fn_n x₀ := ((S.mem_Q_iff (spatialProj4 x₀)).mp hx₀E).2
      have hx_gt : (1 : ℝ) < fn_n x := by
        by_contra hle
        push Not at hle
        have hlt : fn_n x < 1 :=
          lt_of_le_of_ne hle (hnorm_ne1_of_rf_ne0 x (hV_sub hxV) (hV_nz x hxV))
        have h1_mem : (1 : ℝ) ∈ fn_n '' V :=
          himg_conn.Icc_subset ⟨x, hxV, rfl⟩ ⟨x₀, hx₀V, rfl⟩ ⟨hlt.le, h0_gt.le⟩
        rcases h1_mem with ⟨z, hzV, hz1⟩
        exact hnorm_ne1_of_rf_ne0 z (hV_sub hzV) (hV_nz z hzV) hz1
      exact (S.mem_Q_iff (spatialProj4 x)).mpr ⟨hWc_sub (hV_sub hxV), hx_gt⟩
    · right
      push Not at hex
      exact hex
  -- Probe `(1 ± δ) • mkVec3 1 0 0` across `∂Q` to distinguish exterior vs interior halves
  let e1_3 : Vec3 := mkVec3 1 0 0
  have he1_norm : ‖e1_3‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, e1_3, mkVec3]
  have he1_S2 : e1_3 ∈ unitSphere2 := he1_norm
  have hΨe1_Wc : S.Ψ₃ e1_3 ∈ W_col := hH_Wc ⟨e1_3, he1_S2, rfl⟩
  let ray3 : ℝ → Vec3 := fun s => S.Ψ₃ (s • e1_3)
  have hray_contAt : ContinuousAt ray3 1 := by
    have he1_in : (1 : ℝ) • e1_3 ∈ exteriorBall3 S.r_in := by
      change S.r_in < ‖(1 : ℝ) • e1_3‖; rw [one_smul, he1_norm]; exact S.r_in_lt_one
    have hΨ_at : ContinuousAt S.Ψ₃ ((1 : ℝ) • e1_3) :=
      S.Ψ₃_smooth.continuousOn.continuousAt ((isOpen_exteriorBall3_e3 S.r_in).mem_nhds he1_in)
    have hlin_at : ContinuousAt (fun s : ℝ => s • e1_3) 1 :=
      continuousAt_id.smul continuousAt_const
    exact ContinuousAt.comp (g := S.Ψ₃) (f := fun s : ℝ => s • e1_3) hΨ_at hlin_at
  have hpre_Wc : ray3 ⁻¹' W_col ∈ 𝓝 (1 : ℝ) :=
    hray_contAt.preimage_mem_nhds (hWc_open.mem_nhds (by simpa [ray3] using hΨe1_Wc))
  rcases Metric.mem_nhds_iff.mp hpre_Wc with ⟨δ₀, hδ₀_pos, hδ₀_sub⟩
  let δ : ℝ := min (δ₀ / 2) ((1 - S.r_in) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by linarith [S.r_in_lt_one])
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  let p_plus : Vec4 := spacetimePoint4 0 (ray3 (1 + δ))
  let p_minus : Vec4 := spacetimePoint4 0 (ray3 (1 - δ))
  have hp_plus_col : p_plus ∈ U_col := by
    change ray3 (1 + δ) ∈ W_col
    apply hδ₀_sub
    rw [Metric.mem_ball, Real.dist_eq, show (1 + δ) - 1 = δ by ring, abs_of_pos hδ_pos]
    exact hδ_lt_δ₀
  have hp_minus_col : p_minus ∈ U_col := by
    change ray3 (1 - δ) ∈ W_col
    apply hδ₀_sub
    rw [Metric.mem_ball, Real.dist_eq, show (1 - δ) - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact hδ_lt_δ₀
  have hp_plus_in_ball : (1 + δ) • e1_3 ∈ exteriorBall3 S.r_in := by
    change S.r_in < ‖(1 + δ) • e1_3‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he1_norm, mul_one]
    linarith [S.r_in_lt_one]
  have hp_minus_in_ball : (1 - δ) • e1_3 ∈ exteriorBall3 S.r_in := by
    change S.r_in < ‖(1 - δ) • e1_3‖
    have h1m_pos : 0 < 1 - δ := by
      have : δ ≤ (1 - S.r_in) / 2 := min_le_right _ _
      linarith [S.r_in_pos, S.r_in_lt_one]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1m_pos, he1_norm, mul_one]
    have : δ ≤ (1 - S.r_in) / 2 := min_le_right _ _
    linarith [S.r_in_lt_one]
  have hp_plus_E : p_plus ∈ S.exteriorDomain := by
    change ray3 (1 + δ) ∈ S.Q
    rw [S.mem_Q_iff]
    refine ⟨hWc_sub hp_plus_col, ?_⟩
    dsimp [ray3]
    rw [S.Ψ₃_left_inv _ hp_plus_in_ball, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), he1_norm, mul_one]
    linarith
  have hp_minus_notE : p_minus ∉ S.exteriorDomain := by
    intro hE
    have hgt := ((S.mem_Q_iff (ray3 (1 - δ))).mp hE).2
    dsimp [ray3] at hgt
    have h1m_pos : 0 < 1 - δ := by
      have : δ ≤ (1 - S.r_in) / 2 := min_le_right _ _
      linarith [S.r_in_pos, S.r_in_lt_one]
    rw [S.Ψ₃_left_inv _ hp_minus_in_ball, norm_smul, Real.norm_eq_abs,
        abs_of_pos h1m_pos, he1_norm, mul_one] at hgt
    linarith
  have hp_plus_rf_ne0 : r_fn p_plus ≠ 0 := by
    intro h0
    have hH := (hrf_zero_iff_H p_plus hp_plus_col).mp h0
    have h1 := ((S.mem_horizonSection3_iff (ray3 (1 + δ))).mp hH).2
    have hgt := ((S.mem_Q_iff (ray3 (1 + δ))).mp hp_plus_E).2
    linarith
  have hp_minus_rf_ne0 : r_fn p_minus ≠ 0 := by
    intro h0
    have hH := (hrf_zero_iff_H p_minus hp_minus_col).mp h0
    have h1 := ((S.mem_horizonSection3_iff (ray3 (1 - δ))).mp hH).2
    dsimp [ray3] at h1
    have h1m_pos : 0 < 1 - δ := by
      have : δ ≤ (1 - S.r_in) / 2 := min_le_right _ _
      linarith [S.r_in_pos, S.r_in_lt_one]
    rw [S.Ψ₃_left_inv _ hp_minus_in_ball, norm_smul, Real.norm_eq_abs,
        abs_of_pos h1m_pos, he1_norm, mul_one] at h1
    linarith
  let ε_ext : ℝ := if 0 < r_fn p_plus then 1 else -1
  have hε_cases : ε_ext = 1 ∨ ε_ext = -1 := by
    dsimp [ε_ext]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hε_abs : |ε_ext| = 1 := by rcases hε_cases with h | h <;> simp [h]
  have hε_ne : ε_ext ≠ 0 := by rcases hε_cases with h | h <;> linarith
  let r_ext : Vec4 → ℝ := fun x => ε_ext * r_fn x
  have hdich_pos := hside_dichotomy hU_pos_conn (fun _ hx => hx.1) (fun _ hx => hx.2.ne')
  have hdich_neg := hside_dichotomy hU_neg_conn (fun _ hx => hx.1) (fun _ hx => hx.2.ne)
  have hext_iff_pos : ∀ x ∈ U_col, x ∈ S.exteriorDomain ↔ 0 < r_ext x := by
    by_cases hp_pos : 0 < r_fn p_plus
    · have hε1 : ε_ext = 1 := by dsimp [ε_ext]; simp [hp_pos]
      have hpos_all_E : ∀ z ∈ U_pos, z ∈ S.exteriorDomain := by
        rcases hdich_pos with h | h
        · exact h
        · exact False.elim (h p_plus ⟨hp_plus_col, hp_pos⟩ hp_plus_E)
      have hpm_neg : r_fn p_minus < 0 := by
        rcases lt_trichotomy (r_fn p_minus) 0 with hlt | h0 | hgt
        · exact hlt
        · exact False.elim (hp_minus_rf_ne0 h0)
        · exact False.elim (hp_minus_notE (hpos_all_E p_minus ⟨hp_minus_col, hgt⟩))
      have hneg_none_E : ∀ z ∈ U_neg, z ∉ S.exteriorDomain := by
        rcases hdich_neg with h | h
        · exact False.elim (hp_minus_notE (h p_minus ⟨hp_minus_col, hpm_neg⟩))
        · exact h
      intro x hx
      dsimp [r_ext]; rw [hε1, one_mul]
      rcases lt_trichotomy (r_fn x) 0 with hlt | h0 | hgt
      · exact ⟨fun hE => False.elim (hneg_none_E x ⟨hx, hlt⟩ hE), fun h => by linarith⟩
      · refine ⟨fun hE => ?_, fun h => by linarith⟩
        have hH := (hrf_zero_iff_H x hx).mp h0
        have h1 := ((S.mem_horizonSection3_iff (spatialProj4 x)).mp hH).2
        have hgt1 := ((S.mem_Q_iff (spatialProj4 x)).mp hE).2
        linarith
      · exact ⟨fun _ => hgt, fun _ => hpos_all_E x ⟨hx, hgt⟩⟩
    · have hεm1 : ε_ext = -1 := by dsimp [ε_ext]; simp [hp_pos]
      have hp_neg : r_fn p_plus < 0 := lt_of_le_of_ne (not_lt.mp hp_pos) hp_plus_rf_ne0
      have hneg_all_E : ∀ z ∈ U_neg, z ∈ S.exteriorDomain := by
        rcases hdich_neg with h | h
        · exact h
        · exact False.elim (h p_plus ⟨hp_plus_col, hp_neg⟩ hp_plus_E)
      have hpm_pos : 0 < r_fn p_minus := by
        rcases lt_trichotomy (r_fn p_minus) 0 with hlt | h0 | hgt
        · exact False.elim (hp_minus_notE (hneg_all_E p_minus ⟨hp_minus_col, hlt⟩))
        · exact False.elim (hp_minus_rf_ne0 h0)
        · exact hgt
      have hpos_none_E : ∀ z ∈ U_pos, z ∉ S.exteriorDomain := by
        rcases hdich_pos with h | h
        · exact False.elim (hp_minus_notE (h p_minus ⟨hp_minus_col, hpm_pos⟩))
        · exact h
      intro x hx
      dsimp [r_ext]; rw [hεm1]
      rcases lt_trichotomy (r_fn x) 0 with hlt | h0 | hgt
      · exact ⟨fun _ => by linarith, fun _ => hneg_all_E x ⟨hx, hlt⟩⟩
      · refine ⟨fun hE => ?_, fun h => by linarith⟩
        have hH := (hrf_zero_iff_H x hx).mp h0
        have h1 := ((S.mem_horizonSection3_iff (spatialProj4 x)).mp hH).2
        have hgt1 := ((S.mem_Q_iff (spatialProj4 x)).mp hE).2
        linarith
      · exact ⟨fun hE => False.elim (hpos_none_E x ⟨hx, hgt⟩ hE), fun h => by linarith⟩
  -- Off-axis `0 < killingNorm4 Z_col` and `0 < W[T, Z_col]` on `U_col ∩ S.exteriorDomain`
  have hOpenP_c : IsOpen ((Set.univ : Set ℝ) ×ˢ U_col) := isOpen_univ.prod hEff_c.isOpen_domain
  have h_inv_ΦZ : ∀ (θ : ℝ) {z : Vec4}, z ∈ U_col →
      killingNorm4 stationaryVec4 S.g (ΦZ_col θ z) = killingNorm4 stationaryVec4 S.g z ∧
      killingNorm4 Z_col S.g (ΦZ_col θ z) = killingNorm4 Z_col S.g z ∧
      orbitAreaInvariant4 stationaryVec4 Z_col S.g (ΦZ_col θ z) =
        orbitAreaInvariant4 stationaryVec4 Z_col S.g z ∧
      (Z_col (ΦZ_col θ z) = 0 ↔ Z_col z = 0) := by
    intro θ z hz
    have hΦ_d : DifferentiableAt ℝ (ΦZ_col θ) z :=
      (((hEff_c.smooth_flow_Z.contDiffAt (hOpenP_c.mem_nhds ⟨trivial, hz⟩)).of_le
        (by simp)).differentiableAt one_ne_zero).comp z
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ z).differentiableAt
    have hT_d : fderiv ℝ (ΦZ_col θ) z (stationaryVec4 z) = stationaryVec4 (ΦZ_col θ z) := by
      have hd1 : HasDerivAt (fun s : ℝ => stationaryFlow4 s z) (stationaryVec4 z) 0 := by
        simpa [stationaryFlow4, stationaryVec4] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add z
      have hd2 : HasDerivAt (fun s : ℝ => stationaryFlow4 s (ΦZ_col θ z))
          (stationaryVec4 (ΦZ_col θ z)) 0 := by
        simpa [stationaryFlow4, stationaryVec4] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).const_add (ΦZ_col θ z)
      have h0s : stationaryFlow4 0 z = z := by simp [stationaryFlow4]
      have hAt : HasFDerivAt (ΦZ_col θ) (fderiv ℝ (ΦZ_col θ) z) (stationaryFlow4 0 z) := by
        rw [h0s]; exact hΦ_d.hasFDerivAt
      have hc := hAt.comp_hasDerivAt (0 : ℝ) hd1
      have hfn : ((ΦZ_col θ) ∘ fun s : ℝ => stationaryFlow4 s z) =
          fun s : ℝ => stationaryFlow4 s (ΦZ_col θ z) :=
        funext fun s => (hEff_c.flows_commute s θ z hz).symm
      rw [hfn] at hc
      exact hc.unique hd2
    have hZ_d : fderiv ℝ (ΦZ_col θ) z (Z_col z) = Z_col (ΦZ_col θ z) := by
      have h0_eq : ΦZ_col 0 z = z := hEff_c.flow_zero z hz
      have hγ0 : HasDerivAt (fun τ : ℝ => ΦZ_col τ z) (Z_col z) 0 := by
        have hs : HasDerivAt (fun τ : ℝ => ∑ σ : Fin 4, (ΦZ_col τ z σ) • basisVec4 σ)
            (∑ σ : Fin 4, (Z_col z σ) • basisVec4 σ) 0 :=
          HasDerivAt.fun_sum fun σ _ => (hEff_c.flow_generator z hz σ).smul_const (basisVec4 σ)
        have hb : ∀ v : Vec4, (∑ σ : Fin 4, (v σ) • basisVec4 σ) = v := by
          intro v; ext ν
          have hbm : ∀ σ : Fin 4, (basisVec4 σ : Vec4) ν = if σ = ν then 1 else 0 := by
            intro σ; change (Pi.single σ (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply, eq_comm]
          simp [hbm]
        simpa [hb] using hs
      have hAt : HasFDerivAt (ΦZ_col θ) (fderiv ℝ (ΦZ_col θ) z) (ΦZ_col 0 z) := by
        rw [h0_eq]; exact hΦ_d.hasFDerivAt
      have hc := hAt.comp_hasDerivAt (0 : ℝ) hγ0
      have hfn : ((ΦZ_col θ) ∘ fun τ : ℝ => ΦZ_col τ z) = fun τ : ℝ => ΦZ_col (θ + τ) z :=
        funext fun τ => (hEff_c.flow_add θ τ z hz).symm
      rw [hfn] at hc
      have hγ_θ : HasDerivAt (fun τ : ℝ => ΦZ_col (θ + τ) z) (Z_col (ΦZ_col θ z)) 0 := by
        have hs : HasDerivAt
            (fun τ : ℝ => ∑ σ : Fin 4, (ΦZ_col (θ + τ) z σ) • basisVec4 σ)
            (∑ σ : Fin 4, (Z_col (ΦZ_col θ z) σ) • basisVec4 σ) 0 := by
          refine HasDerivAt.fun_sum fun σ _ => ?_
          have hd1 : HasDerivAt (fun u : ℝ => ΦZ_col u z σ) (Z_col (ΦZ_col θ z) σ) (θ + 0) := by
            rw [add_zero]; exact hasDerivAt_flow_of_effectivePeriodic_ci hEff_c hz θ σ
          have hc1 := hd1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add θ)
          rw [mul_one] at hc1
          exact hc1.smul_const (basisVec4 σ)
        have hb : ∀ v : Vec4, (∑ σ : Fin 4, (v σ) • basisVec4 σ) = v := by
          intro v; ext ν
          have hbm : ∀ σ : Fin 4, (basisVec4 σ : Vec4) ν = if σ = ν then 1 else 0 := by
            intro σ; change (Pi.single σ (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply, eq_comm]
          simp [hbm]
        simpa [hb] using hs
      exact hc.unique hγ_θ
    obtain ⟨hi1, hi2, _, hi4⟩ := isometry_preserving_flow_invariants_ci
      hΦ_d (hEff_c.flow_isometry θ z hz) hT_d hZ_d
    refine ⟨hi1, hi2, hi4, ?_⟩
    constructor
    · intro h0
      have hΦm_d : DifferentiableAt ℝ (ΦZ_col (-θ)) (ΦZ_col θ z) :=
        (((hEff_c.smooth_flow_Z.contDiffAt
          (hOpenP_c.mem_nhds ⟨trivial, hEff_c.flow_mapsTo θ hz⟩)).of_le
          (by simp)).differentiableAt one_ne_zero).comp (ΦZ_col θ z)
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) (-θ) (ΦZ_col θ z)).differentiableAt
      have hev_id : ((ΦZ_col (-θ)) ∘ (ΦZ_col θ)) =ᶠ[𝓝 z] id := by
        filter_upwards [hEff_c.isOpen_domain.mem_nhds hz] with w hw
        change ΦZ_col (-θ) (ΦZ_col θ w) = w
        rw [← hEff_c.flow_add (-θ) θ w hw, neg_add_cancel, hEff_c.flow_zero w hw]
      have hcomp := (hΦm_d.hasFDerivAt.comp z hΦ_d.hasFDerivAt).unique
        ((hasFDerivAt_id z).congr_of_eventuallyEq hev_id)
      have happ := congr_arg (fun L : Vec4 →L[ℝ] Vec4 => L (Z_col z)) hcomp
      change fderiv ℝ (ΦZ_col (-θ)) (ΦZ_col θ z) (fderiv ℝ (ΦZ_col θ) z (Z_col z)) = Z_col z at happ
      rw [hZ_d, h0, map_zero] at happ
      exact happ.symm
    · intro h0
      rw [← hZ_d, h0, map_zero]
  have hZ_time_c := stationaryEffectivePeriodicFlow4_time_indep hWc_open hStat_c
  have h_inv_ΦT : ∀ (v : ℝ) {z : Vec4}, z ∈ U_col →
      killingNorm4 stationaryVec4 S.g (stationaryFlow4 v z) = killingNorm4 stationaryVec4 S.g z ∧
      killingNorm4 Z_col S.g (stationaryFlow4 v z) = killingNorm4 Z_col S.g z ∧
      orbitAreaInvariant4 stationaryVec4 Z_col S.g (stationaryFlow4 v z) =
        orbitAreaInvariant4 stationaryVec4 Z_col S.g z ∧
      Z_col (stationaryFlow4 v z) = Z_col z := by
    intro v z hz
    have hq_Wc : spatialProj4 z ∈ W_col := hz
    have hq_Ω : spatialProj4 z ∈ S.Ω₃ := hWc_sub hq_Wc
    have hfl_eq : stationaryFlow4 v z = spacetimePoint4 (z 0 + v) (spatialProj4 z) := by
      conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 z, stationaryFlow4_spacetimePoint4_e4]
    have hz_eq : z = spacetimePoint4 (z 0) (spatialProj4 z) :=
      (spacetimePoint4_spatialProj4_e4 z).symm
    have hg_eq : S.g (stationaryFlow4 v z) = S.g z := by
      calc S.g (stationaryFlow4 v z) = S.g (spacetimePoint4 (z 0 + v) (spatialProj4 z)) := by
            rw [hfl_eq]
        _ = S.g (spacetimePoint4 0 (spatialProj4 z)) := S.g_spacetimePoint4_eq hq_Ω (z 0 + v)
        _ = S.g (spacetimePoint4 (z 0) (spatialProj4 z)) := (S.g_spacetimePoint4_eq hq_Ω (z 0)).symm
        _ = S.g z := by rw [← hz_eq]
    have hZ_eq : Z_col (stationaryFlow4 v z) = Z_col z := by
      calc Z_col (stationaryFlow4 v z) = Z_col (spacetimePoint4 (z 0 + v) (spatialProj4 z)) := by
            rw [hfl_eq]
        _ = Z_col (spacetimePoint4 0 (spatialProj4 z)) := hZ_time_c (spatialProj4 z) hq_Wc (z 0 + v)
        _ = Z_col (spacetimePoint4 (z 0) (spatialProj4 z)) :=
            (hZ_time_c (spatialProj4 z) hq_Wc (z 0)).symm
        _ = Z_col z := by rw [← hz_eq]
    have hT_eq : stationaryVec4 (stationaryFlow4 v z) = stationaryVec4 z := rfl
    refine ⟨?_, ?_, ?_, hZ_eq⟩
    · unfold killingNorm4 quadForm4 bilinForm4; rw [hg_eq, hT_eq]
    · unfold killingNorm4 quadForm4 bilinForm4; rw [hg_eq, hZ_eq]
    · unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4; rw [hg_eq, hT_eq, hZ_eq]
  have h_off_axis : ∀ x ∈ U_col ∩ S.exteriorDomain, Z_col x ≠ 0 →
      0 < killingNorm4 Z_col S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z_col S.g x := by
    rintro x ⟨hx_col, hx_E⟩ hZ_ne
    have hx_sub : x ∈ U_sub r_c := by rwa [hUc_eq]
    obtain ⟨v, q, hq_S2, hvq⟩ := hΨ₀_cov x hx_sub.1
    obtain ⟨y, hy_cc, θ, _hθ, hq_chart⟩ := sphereChart2_surj_on_unitSphere2 hq_S2
    let r : ℝ := r_fn x
    have hr_rc : r ∈ Ioo (-r_c) r_c := abs_lt.mp hx_sub.2
    have hr_orb_mem : r ∈ Ioo (-r_orb) r_orb :=
      ⟨lt_of_le_of_lt (neg_le_neg hr_c_le_orb) hr_rc.1, lt_of_lt_of_le hr_rc.2 hr_c_le_orb⟩
    have hr0_mem : r ∈ Ioo (-r₀) r₀ :=
      ⟨lt_of_le_of_lt (neg_le_neg hr_c_le_r0) hr_rc.1, lt_of_lt_of_le hr_rc.2 hr_c_le_r0⟩
    have hrext_pos : 0 < r_ext x := (hext_iff_pos x hx_col).mp hx_E
    have hrz : r ≠ 0 := by
      intro h0; dsimp [r_ext, r] at hrext_pos h0; rw [h0, mul_zero] at hrext_pos; linarith
    let q₀ : Vec3 := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
    have hq₀_S2 : q₀ ∈ unitSphere2 := mkVec3_sqrt_mem_unitSphere2 hy_cc
    have hrot_q₀ : rotZ3 θ q₀ = q := by
      rw [← hq_chart]
      ext i; fin_cases i <;> simp [rotZ3, sphereChart2, q₀, mkVec3] <;> ring
    let z₀ : Vec4 := Ψ₀ r q₀
    have hz₀_col : z₀ ∈ U_col := by
      rw [← hUc_eq]
      refine ⟨hΨ₀_U r hr0_mem q₀ (hS2_O hq₀_S2), ?_⟩
      rw [hΨ₀_rf r hr0_mem q₀ (hS2_O hq₀_S2)]
      exact abs_lt.mpr hr_rc
    have hx_decomp : stationaryFlow4 v (ΦZ_col θ z₀) = x := by
      dsimp [z₀]
      rw [hΨ₀_eq θ r hr0_mem q₀ (hS2_O hq₀_S2), hrot_q₀]
      exact hvq
    have hzθ_col : ΦZ_col θ z₀ ∈ U_col := hEff_c.flow_mapsTo θ hz₀_col
    have hZ_z₀_ne : Z_col z₀ ≠ 0 := by
      intro h0
      apply hZ_ne
      rw [← hx_decomp, (h_inv_ΦT v hzθ_col).2.2.2]
      exact (h_inv_ΦZ θ hz₀_col).2.2.2.mpr h0
    have hy_ioo : y ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hy_cc.1 ?_, lt_of_le_of_ne hy_cc.2 ?_⟩
      · intro hy_m1
        have hq0_p : q₀ = mkVec3 0 0 (-1) := by
          dsimp [q₀]; rw [← hy_m1]; norm_num
        exact hZ_z₀_ne (by dsimp [z₀]; rw [hq0_p]; exact (h_axis r hr_orb_mem (-1) (Or.inr rfl)).1)
      · intro hy_p1
        have hq0_p : q₀ = mkVec3 0 0 1 := by
          dsimp [q₀]; rw [hy_p1]; norm_num
        exact hZ_z₀_ne (by dsimp [z₀]; rw [hq0_p]; exact (h_axis r hr_orb_mem 1 (Or.inl rfl)).1)
    obtain ⟨hZZ_z0, hW_z0⟩ := h_mer_orb r hr_orb_mem hrz y hy_ioo
    rw [← hx_decomp,
        (h_inv_ΦT v hzθ_col).2.1, (h_inv_ΦZ θ hz₀_col).2.1,
        (h_inv_ΦT v hzθ_col).2.2.1, (h_inv_ΦZ θ hz₀_col).2.2.1]
    exact ⟨hZZ_z0, hW_z0⟩
  have h_ergo_orb : ∀ x ∈ U_col ∩ S.openErgoregion,
      0 < killingNorm4 Z_col S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z_col S.g x := by
    rintro x ⟨hx_col, hx_E, hX_pos⟩
    refine h_off_axis x ⟨hx_col, hx_E⟩ ?_
    intro hZ0
    have hx_sub : x ∈ U_sub r_c := by rwa [hUc_eq]
    obtain ⟨v, q, hq_S2, hvq⟩ := hΨ₀_cov x hx_sub.1
    obtain ⟨y, hy_cc, θ, _hθ, hq_chart⟩ := sphereChart2_surj_on_unitSphere2 hq_S2
    let r : ℝ := r_fn x
    have hr_rc : r ∈ Ioo (-r_c) r_c := abs_lt.mp hx_sub.2
    have hr_orb_mem : r ∈ Ioo (-r_orb) r_orb :=
      ⟨lt_of_le_of_lt (neg_le_neg hr_c_le_orb) hr_rc.1, lt_of_lt_of_le hr_rc.2 hr_c_le_orb⟩
    have hr0_mem : r ∈ Ioo (-r₀) r₀ :=
      ⟨lt_of_le_of_lt (neg_le_neg hr_c_le_r0) hr_rc.1, lt_of_lt_of_le hr_rc.2 hr_c_le_r0⟩
    have hrext_pos : 0 < r_ext x := (hext_iff_pos x hx_col).mp hx_E
    have hrz : r ≠ 0 := by
      intro h0; dsimp [r_ext, r] at hrext_pos h0; rw [h0, mul_zero] at hrext_pos; linarith
    let q₀ : Vec3 := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
    have hq₀_S2 : q₀ ∈ unitSphere2 := mkVec3_sqrt_mem_unitSphere2 hy_cc
    have hrot_q₀ : rotZ3 θ q₀ = q := by
      rw [← hq_chart]
      ext i; fin_cases i <;> simp [rotZ3, sphereChart2, q₀, mkVec3] <;> ring
    let z₀ : Vec4 := Ψ₀ r q₀
    have hz₀_col : z₀ ∈ U_col := by
      rw [← hUc_eq]
      refine ⟨hΨ₀_U r hr0_mem q₀ (hS2_O hq₀_S2), ?_⟩
      rw [hΨ₀_rf r hr0_mem q₀ (hS2_O hq₀_S2)]; exact abs_lt.mpr hr_rc
    have hx_decomp : stationaryFlow4 v (ΦZ_col θ z₀) = x := by
      dsimp [z₀]
      rw [hΨ₀_eq θ r hr0_mem q₀ (hS2_O hq₀_S2), hrot_q₀]; exact hvq
    have hzθ_col : ΦZ_col θ z₀ ∈ U_col := hEff_c.flow_mapsTo θ hz₀_col
    have hX_z0 : killingNorm4 stationaryVec4 S.g z₀ = killingNorm4 stationaryVec4 S.g x := by
      rw [← hx_decomp, (h_inv_ΦT v hzθ_col).1, (h_inv_ΦZ θ hz₀_col).1]
    have hZ_z0 : Z_col z₀ = 0 := by
      have : Z_col (ΦZ_col θ z₀) = 0 := by
        rw [← (h_inv_ΦT v hzθ_col).2.2.2, hx_decomp]; exact hZ0
      exact (h_inv_ΦZ θ hz₀_col).2.2.2.mp this
    by_cases hy_pole : y = 1 ∨ y = -1
    · rcases hy_pole with rfl | rfl
      · have hq0_1 : q₀ = mkVec3 0 0 1 := by dsimp [q₀]; norm_num
        have hlt := (h_axis r hr_orb_mem 1 (Or.inl rfl)).2 hrz
        dsimp [z₀] at hX_z0; rw [hq0_1] at hX_z0; linarith
      · have hq0_m1 : q₀ = mkVec3 0 0 (-1) := by dsimp [q₀]; norm_num
        have hlt := (h_axis r hr_orb_mem (-1) (Or.inr rfl)).2 hrz
        dsimp [z₀] at hX_z0; rw [hq0_m1] at hX_z0; linarith
    · push Not at hy_pole
      have hy_ioo : y ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hy_cc.1 hy_pole.2.symm, lt_of_le_of_ne hy_cc.2 hy_pole.1⟩
      have hZZ_pos := (h_mer_orb r hr_orb_mem hrz y hy_ioo).1
      have hZZ_0 : killingNorm4 Z_col S.g z₀ = 0 := by
        unfold killingNorm4 quadForm4 bilinForm4; simp [hZ_z0]
      linarith
  -- Axis exterior point witness `q_ax ∈ W_col ∩ S.Q` with `Z_col (0, q_ax) = 0` and `X(0, q_ax) < 0`
  have h_axis_witness :
      ∃ q_ax ∈ W_col ∩ S.Q,
        Z_col (spacetimePoint4 0 q_ax) = 0 ∧
        killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q_ax) < 0 := by
    let r_ax : ℝ := ε_ext * (r_c / 2)
    have hrax_abs : |r_ax| = r_c / 2 := by
      dsimp [r_ax]; rw [abs_mul, hε_abs, one_mul, abs_of_pos (half_pos hr_c_pos)]
    have hrax_rc : r_ax ∈ Ioo (-r_c) r_c :=
      abs_lt.mp (by rw [hrax_abs]; exact half_lt_self hr_c_pos)
    have hrax_orb : r_ax ∈ Ioo (-r_orb) r_orb :=
      ⟨lt_of_le_of_lt (neg_le_neg hr_c_le_orb) hrax_rc.1, lt_of_lt_of_le hrax_rc.2 hr_c_le_orb⟩
    have hrax_r0 : r_ax ∈ Ioo (-r₀) r₀ :=
      ⟨lt_of_le_of_lt (neg_le_neg hr_c_le_r0) hrax_rc.1, lt_of_lt_of_le hrax_rc.2 hr_c_le_r0⟩
    have hrax_ne : r_ax ≠ 0 := by
      intro h0; have := congr_arg abs h0; rw [hrax_abs, abs_zero] at this; linarith [hr_c_pos]
    have hpole_S2 : mkVec3 0 0 1 ∈ unitSphere2 := by
      change ‖mkVec3 0 0 1‖ = 1; rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, mkVec3]
    let x_ax : Vec4 := Ψ₀ r_ax (mkVec3 0 0 1)
    have hxax_col : x_ax ∈ U_col := by
      rw [← hUc_eq]
      refine ⟨hΨ₀_U r_ax hrax_r0 _ (hS2_O hpole_S2), ?_⟩
      rw [hΨ₀_rf r_ax hrax_r0 _ (hS2_O hpole_S2)]; exact abs_lt.mpr hrax_rc
    have hxax_rext : 0 < r_ext x_ax := by
      dsimp [r_ext, x_ax]
      rw [hΨ₀_rf r_ax hrax_r0 _ (hS2_O hpole_S2)]
      dsimp [r_ax]
      have hε2 : ε_ext * ε_ext = 1 := by rcases hε_cases with h | h <;> simp [h]
      calc (0 : ℝ) < r_c / 2 := half_pos hr_c_pos
        _ = (ε_ext * ε_ext) * (r_c / 2) := by rw [hε2, one_mul]
        _ = ε_ext * (ε_ext * (r_c / 2)) := by ring
    have hxax_E : x_ax ∈ S.exteriorDomain := (hext_iff_pos x_ax hxax_col).mpr hxax_rext
    let q_ax : Vec3 := spatialProj4 x_ax
    have hx0_eq : spacetimePoint4 0 q_ax = stationaryFlow4 (-x_ax 0) x_ax := by
      dsimp [q_ax]
      conv_rhs => rw [← spacetimePoint4_spatialProj4_e4 x_ax, stationaryFlow4_spacetimePoint4_e4]
      simp
    obtain ⟨hZ_ax0, hX_ax0⟩ := h_axis r_ax hrax_orb 1 (Or.inl rfl)
    refine ⟨q_ax, ⟨hxax_col, hxax_E⟩, ?_, ?_⟩
    · rw [hx0_eq, (h_inv_ΦT (-x_ax 0) hxax_col).2.2.2]; exact hZ_ax0
    · rw [hx0_eq, (h_inv_ΦT (-x_ax 0) hxax_col).1]; exact hX_ax0 hrax_ne
  -- Connectedness of `U_col ∩ S.openErgoregion`
  have h_collar_ergo_conn : IsConnected (U_col ∩ S.openErgoregion) := by
    let map4 : ℝ × ℝ × ℝ × ℝ → Vec4 :=
      fun p => stationaryFlow4 p.1 (Ψ₀ (ε_ext * p.2.1) (sphereChart2 p.2.2.1 p.2.2.2))
    let Dom_belt : Set (ℝ × ℝ × ℝ × ℝ) :=
      Set.univ ×ˢ (Ioo (0 : ℝ) r_c ×ˢ (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.univ))
    have hmap4_cont : ContinuousOn map4
        (Set.univ ×ˢ (Ioo (0 : ℝ) r_c ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Set.univ))) := by
      have hsc_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => sphereChart2 p.2.2.1 p.2.2.2) :=
        continuous_mkVec3_of_coords
          ((Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).pow 2))).mul
            (Real.continuous_cos.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
          ((Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).pow 2))).mul
            (Real.continuous_sin.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
          (continuous_fst.comp (continuous_snd.comp continuous_snd))
      have hψ_c : ContinuousOn
          (fun p : ℝ × ℝ × ℝ × ℝ => Ψ₀ (ε_ext * p.2.1) (sphereChart2 p.2.2.1 p.2.2.2))
          (Set.univ ×ˢ (Ioo (0 : ℝ) r_c ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Set.univ))) :=
        hΨ₀_sm.continuousOn.comp
          ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk hsc_c).continuousOn
          fun p hp => by
            have habs : |ε_ext * p.2.1| < r₀ := by
              rw [abs_mul, hε_abs, one_mul, abs_of_pos hp.2.1.1]
              exact lt_of_lt_of_le hp.2.1.2 hr_c_le_r0
            exact ⟨abs_lt.mp habs, hS2_O (sphereChart2_mem_unitSphere2 hp.2.2.1 p.2.2.2)⟩
      unfold map4 stationaryFlow4
      exact hψ_c.add (continuous_fst.continuousOn.smul continuousOn_const)
    have hmap4_in_col_E : ∀ (v : ℝ) {ρ : ℝ}, ρ ∈ Ioo (0 : ℝ) r_c →
        ∀ {y : ℝ}, y ∈ Icc (-1 : ℝ) 1 → ∀ (θ : ℝ),
        map4 (v, ρ, y, θ) ∈ U_col ∩ S.exteriorDomain ∧
        killingNorm4 stationaryVec4 S.g (map4 (v, ρ, y, θ)) =
          killingNorm4 stationaryVec4 S.g
            (Ψ₀ (ε_ext * ρ) (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)) := by
      intro v ρ hρ y hy θ
      let r := ε_ext * ρ
      have hr_abs : |r| = ρ := by dsimp [r]; rw [abs_mul, hε_abs, one_mul, abs_of_pos hρ.1]
      have hr_rc : r ∈ Ioo (-r_c) r_c := abs_lt.mp (by rw [hr_abs]; exact hρ.2)
      have hr0 : r ∈ Ioo (-r₀) r₀ :=
        ⟨lt_of_le_of_lt (neg_le_neg hr_c_le_r0) hr_rc.1, lt_of_lt_of_le hr_rc.2 hr_c_le_r0⟩
      let q₀ := mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y
      have hq₀_S2 : q₀ ∈ unitSphere2 := mkVec3_sqrt_mem_unitSphere2 hy
      have hrot_q₀ : rotZ3 θ q₀ = sphereChart2 y θ := by
        ext i; fin_cases i <;> simp [rotZ3, sphereChart2, q₀, mkVec3] <;> ring
      let z₀ := Ψ₀ r q₀
      have hz₀_col : z₀ ∈ U_col := by
        rw [← hUc_eq]
        refine ⟨hΨ₀_U r hr0 q₀ (hS2_O hq₀_S2), ?_⟩
        rw [hΨ₀_rf r hr0 q₀ (hS2_O hq₀_S2)]; exact abs_lt.mpr hr_rc
      have hm_eq : map4 (v, ρ, y, θ) = stationaryFlow4 v (ΦZ_col θ z₀) := by
        dsimp [map4, r, z₀]
        rw [hΨ₀_eq θ r hr0 q₀ (hS2_O hq₀_S2), hrot_q₀]
      have hzθ_col : ΦZ_col θ z₀ ∈ U_col := hEff_c.flow_mapsTo θ hz₀_col
      have hm_col : map4 (v, ρ, y, θ) ∈ U_col := by
        rw [hm_eq]; exact hEff_c.stationary_invariant v hzθ_col
      have hm_rext : 0 < r_ext (map4 (v, ρ, y, θ)) := by
        dsimp [map4, r_ext]
        have hq_S2 : sphereChart2 y θ ∈ unitSphere2 := sphereChart2_mem_unitSphere2 hy θ
        rw [hrf_ΦT v _ (hΨ₀_U r hr0 _ (hS2_O hq_S2)),
            hΨ₀_rf r hr0 _ (hS2_O hq_S2)]
        dsimp [r]
        have hε2 : ε_ext * ε_ext = 1 := by rcases hε_cases with h | h <;> simp [h]
        calc (0 : ℝ) < ρ := hρ.1
          _ = (ε_ext * ε_ext) * ρ := by rw [hε2, one_mul]
          _ = ε_ext * (ε_ext * ρ) := by ring
      refine ⟨⟨hm_col, (hext_iff_pos _ hm_col).mpr hm_rext⟩, ?_⟩
      rw [hm_eq, (h_inv_ΦT v hzθ_col).1, (h_inv_ΦZ θ hz₀_col).1]
    let Belt : Set Vec4 := map4 '' Dom_belt
    have hBelt_sub : Belt ⊆ U_col ∩ S.openErgoregion := by
      rintro _ ⟨⟨v, ρ, y, θ⟩, ⟨_, hρ, hy, _⟩, rfl⟩
      have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      obtain ⟨⟨hcol, hE⟩, hX_eq⟩ := hmap4_in_col_E v hρ hy_cc θ
      refine ⟨hcol, hE, ?_⟩
      rw [hX_eq]
      have hr_rc : ε_ext * ρ ∈ Ioo (-r_c) r_c :=
        abs_lt.mp (by rw [abs_mul, hε_abs, one_mul, abs_of_pos hρ.1]; exact hρ.2)
      exact h_eq_pos (ε_ext * ρ) hr_rc y hy
    have hBelt_conn : IsConnected Belt :=
      (isConnected_univ.prod ((isConnected_Ioo hr_c_pos).prod
        ((isConnected_Icc (by norm_num)).prod isConnected_univ))).image _
        (hmap4_cont.mono (Set.prod_mono Subset.rfl
          (Set.prod_mono Subset.rfl
            (Set.prod_mono (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) Subset.rfl))))
    let x_base : Vec4 := map4 (0, r_c / 2, 0, 0)
    have hx_base_Belt : x_base ∈ Belt :=
      ⟨(0, r_c / 2, 0, 0),
       ⟨trivial, ⟨half_pos hr_c_pos, half_lt_self hr_c_pos⟩, ⟨by norm_num, by norm_num⟩, trivial⟩,
       rfl⟩
    refine ⟨⟨x_base, hBelt_sub hx_base_Belt⟩, ?_⟩
    -- Express `U_col ∩ S.openErgoregion` as a union of connected sets `Belt ∪ seg_x` containing `x_base`
    have h_join : ∀ x ∈ U_col ∩ S.openErgoregion,
        ∃ S_x : Set Vec4, IsPreconnected S_x ∧ x_base ∈ S_x ∧ x ∈ S_x ∧
          S_x ⊆ U_col ∩ S.openErgoregion := by
      rintro x ⟨hx_col, hx_E, hX_x⟩
      have hx_sub : x ∈ U_sub r_c := by rwa [hUc_eq]
      obtain ⟨v, q, hq_S2, hvq⟩ := hΨ₀_cov x hx_sub.1
      obtain ⟨y, hy_cc, θ, _hθ, hq_chart⟩ := sphereChart2_surj_on_unitSphere2 hq_S2
      let ρ : ℝ := r_ext x
      have hρ_pos : 0 < ρ := (hext_iff_pos x hx_col).mp hx_E
      have hρ_lt : ρ < r_c := by
        dsimp [ρ, r_ext]
        calc ε_ext * r_fn x ≤ |ε_ext * r_fn x| := le_abs_self _
          _ = |r_fn x| := by rw [abs_mul, hε_abs, one_mul]
          _ < r_c := hx_sub.2
      have hρ_ioo : ρ ∈ Ioo (0 : ℝ) r_c := ⟨hρ_pos, hρ_lt⟩
      have hε_ρ : ε_ext * ρ = r_fn x := by
        dsimp [ρ, r_ext]
        have hε2 : ε_ext * ε_ext = 1 := by rcases hε_cases with h | h <;> simp [h]
        calc ε_ext * (ε_ext * r_fn x) = (ε_ext * ε_ext) * r_fn x := by ring
          _ = r_fn x := by rw [hε2, one_mul]
      have hx_map : map4 (v, ρ, y, θ) = x := by
        dsimp [map4]; rw [hε_ρ, hq_chart]; exact hvq
      let y_cl : ℝ := max (-(1 / 2 : ℝ)) (min (1 / 2) y)
      have hy_cl_belt : y_cl ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
        dsimp [y_cl]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      let γ : ℝ → Vec4 := fun t => map4 (v, ρ, (1 - t) * y + t * y_cl, θ)
      have hseg_y : ∀ t ∈ Icc (0 : ℝ) 1,
          (1 - t) * y + t * y_cl ∈ Icc (-1 : ℝ) 1 ∧
          0 < killingNorm4 stationaryVec4 S.g
            (Ψ₀ (ε_ext * ρ) (mkVec3 (Real.sqrt (1 - ((1 - t) * y + t * y_cl) ^ 2)) 0
              ((1 - t) * y + t * y_cl))) := by
        intro t ht
        have hr_rc : ε_ext * ρ ∈ Ioo (-r_c) r_c := by rw [hε_ρ]; exact abs_lt.mp hx_sub.2
        have hX_y : 0 < killingNorm4 stationaryVec4 S.g
            (Ψ₀ (ε_ext * ρ) (mkVec3 (Real.sqrt (1 - y ^ 2)) 0 y)) := by
          rw [← (hmap4_in_col_E v hρ_ioo hy_cc θ).2, hx_map]; exact hX_x
        by_cases hup : (1 / 2 : ℝ) < y
        · have hycl_eq : y_cl = 1 / 2 := by
            dsimp [y_cl]; rw [min_eq_left hup.le, max_eq_right (by norm_num)]
          rw [hycl_eq]
          have hz_up : (1 - t) * y + t * (1 / 2) ∈ Icc (1 / 2 : ℝ) 1 :=
            ⟨by nlinarith [ht.1, ht.2, hup], by nlinarith [ht.1, ht.2, hy_cc.2]⟩
          have hz_le_y : (1 - t) * y + t * (1 / 2) ≤ y := by nlinarith [ht.1, hup]
          refine ⟨⟨by linarith [hz_up.1], hz_up.2⟩, ?_⟩
          exact lt_of_lt_of_le hX_y
            (h_anti_up (ε_ext * ρ) hr_rc hz_up ⟨hup.le, hy_cc.2⟩ hz_le_y)
        · by_cases hdn : y < -(1 / 2 : ℝ)
          · have hycl_eq : y_cl = -(1 / 2) := by
              dsimp [y_cl]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
            rw [hycl_eq]
            have hz_dn : (1 - t) * y + t * (-(1 / 2)) ∈ Icc (-1 : ℝ) (-(1 / 2)) :=
              ⟨by nlinarith [ht.1, ht.2, hy_cc.1], by nlinarith [ht.1, ht.2, hdn]⟩
            have hy_le_z : y ≤ (1 - t) * y + t * (-(1 / 2)) := by nlinarith [ht.1, hdn]
            refine ⟨⟨hz_dn.1, by linarith [hz_dn.2]⟩, ?_⟩
            exact lt_of_lt_of_le hX_y
              (h_mono_dn (ε_ext * ρ) hr_rc ⟨hy_cc.1, hdn.le⟩ hz_dn hy_le_z)
          · have hy_mid : y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
              ⟨not_lt.mp hdn, not_lt.mp hup⟩
            have hycl_eq : y_cl = y := by
              dsimp [y_cl]; rw [min_eq_right hy_mid.2, max_eq_right hy_mid.1]
            rw [hycl_eq]
            have hz_eq : (1 - t) * y + t * y = y := by ring
            rw [hz_eq]
            exact ⟨hy_cc, hX_y⟩
      have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
        hmap4_cont.comp
          (continuous_const.prodMk (continuous_const.prodMk
            ((((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)).prodMk continuous_const))).continuousOn
          fun t ht => ⟨trivial, hρ_ioo, (hseg_y t ht).1, trivial⟩
      let Seg : Set Vec4 := γ '' Icc (0 : ℝ) 1
      have hSeg_pre : IsPreconnected Seg := (isPreconnected_Icc).image γ hγ_cont
      have hSeg_sub : Seg ⊆ U_col ∩ S.openErgoregion := by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨⟨hcol, hE⟩, hX_eq⟩ := hmap4_in_col_E v hρ_ioo (hseg_y t ht).1 θ
        refine ⟨hcol, hE, ?_⟩
        rw [hX_eq]; exact (hseg_y t ht).2
      have hγ1_mem : γ 1 ∈ Belt ∩ Seg := by
        refine ⟨⟨(v, ρ, y_cl, θ), ⟨trivial, hρ_ioo, hy_cl_belt, trivial⟩, ?_⟩,
          ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
        dsimp [γ]; ring_nf
      have hγ0_eq : γ 0 = x := by dsimp [γ]; simp [hx_map]
      refine ⟨Belt ∪ Seg, hBelt_conn.isPreconnected.union' ⟨γ 1, hγ1_mem⟩ hSeg_pre,
        Or.inl hx_base_Belt, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0_eq⟩,
        Set.union_subset hBelt_sub hSeg_sub⟩
    let C_sets : Set (Set Vec4) :=
      {S_x | S_x ⊆ U_col ∩ S.openErgoregion ∧ x_base ∈ S_x ∧ IsPreconnected S_x}
    have hunion : U_col ∩ S.openErgoregion = ⋃₀ C_sets := by
      ext z
      constructor
      · intro hz
        obtain ⟨S_z, hpre, hbase, hmem, hsub⟩ := h_join z hz
        exact Set.mem_sUnion.mpr ⟨S_z, ⟨hsub, hbase, hpre⟩, hmem⟩
      · intro hz
        rcases Set.mem_sUnion.mp hz with ⟨S_z, ⟨hsub, _, _⟩, hmem⟩
        exact hsub hmem
    rw [hunion]
    exact isPreconnected_sUnion x_base C_sets (fun _ hs => hs.2.1) (fun _ hs => hs.2.2)
  -- Assemble `CalibratedHawkingCollar4 S`
  refine ⟨{
    W_col := W_col
    W_col_open := hWc_open
    W_col_connected := hWc_conn
    W_col_sub := hWc_sub
    horizon_sub_W_col := hH_Wc
    Z_col := Z_col
    ΦZ_col := ΦZ_col
    Ω_rot := Ω_rot
    Ω_rot_ne_zero := hΩ_ne
    r_ext := r_ext
    r_c := r_c
    r_c_pos := hr_c_pos
    r_ext_smooth := contDiffOn_const.mul (hrf_sm.mono (by rw [← hUc_cyl]; exact fun _ hx => hx.1))
    r_ext_stationary := fun s x hx => by
      dsimp [r_ext]
      have hxU : x ∈ U := by rw [← hUc_cyl] at hx; exact hx.1
      rw [hrf_ΦT s x hxU]
    r_ext_axial := fun θ x hx => by
      dsimp [r_ext]
      have hxU : x ∈ U := by rw [← hUc_cyl] at hx; exact hx.1
      rw [hrf_ΦZ θ x hxU]
    r_ext_abs_lt := fun x hx => by
      dsimp [r_ext]; rw [abs_mul, hε_abs, one_mul]
      rw [← hUc_cyl] at hx; exact hx.2
    horizon_eq_zero := by
      ext x
      constructor
      · intro hxH
        have hx_col : x ∈ U_col := hEff_c.horizon_subset hxH
        exact ⟨hx_col, by dsimp [r_ext]; rw [(hrf_zero_iff_H x hx_col).mpr hxH, mul_zero]⟩
      · rintro ⟨hx_col, h0⟩
        dsimp [r_ext] at h0
        exact (hrf_zero_iff_H x hx_col).mp ((mul_eq_zero.mp h0).resolve_left hε_ne)
    exterior_eq_pos := by
      ext x
      exact ⟨fun ⟨hx_col, hx_E⟩ => ⟨hx_col, (hext_iff_pos x hx_col).mp hx_E⟩,
             fun ⟨hx_col, hpos⟩ => ⟨hx_col, (hext_iff_pos x hx_col).mpr hpos⟩⟩
    subcollar_exists := fun r_sub hr_sub => by
      obtain ⟨_, hUs_eq, hWs_open, _, hH_Ws, hUs_img, _, hWs_conn⟩ :=
        hSub_props hr_sub.1 (le_trans hr_sub.2.le hr_c_le_r1)
      have hWs_sub : W_sub r_sub ⊆ W_col :=
        fun q hq => ⟨hq.1, hq.2.1, lt_trans hq.2.2 hr_sub.2⟩
      -- Compactness and closure containment via `spatialProj4 ∘ Ψ₀` on `[-r_sub, r_sub] × unitSphere2`
      let K_s : Set Vec3 :=
        (fun p : ℝ × Vec3 => spatialProj4 (Ψ₀ p.1 p.2)) '' (Icc (-r_sub) r_sub ×ˢ unitSphere2)
      have hS2_cpt : IsCompact unitSphere2 := by
        have heq : unitSphere2 = Metric.sphere (0 : Vec3) 1 := by ext z; simp [unitSphere2]
        rw [heq]; exact isCompact_sphere (0 : Vec3) 1
      have hKs_cpt : IsCompact K_s :=
        (isCompact_Icc.prod hS2_cpt).image_of_continuousOn
          (continuous_spatialProj4_e4.comp_continuousOn
            (hΨ₀_sm.continuousOn.mono
              (Set.prod_mono (fun r hr =>
                ⟨lt_of_lt_of_le (neg_lt_neg (lt_of_lt_of_le hr_sub.2 hr_c_le_r0)) hr.1,
                 lt_of_le_of_lt hr.2 (lt_of_lt_of_le hr_sub.2 hr_c_le_r0)⟩) hS2_O)))
      have hWs_Ks : W_sub r_sub ⊆ K_s := by
        intro q hq
        have hx0_mem : spacetimePoint4 0 q ∈ U_sub r_sub := hq.2
        rw [hUs_img] at hx0_mem
        rcases hx0_mem with ⟨⟨v, r, z⟩, ⟨_, hr_ioo, hz_S2⟩, hvz⟩
        dsimp only at hvz
        refine ⟨(r, z), ⟨⟨hr_ioo.1.le, hr_ioo.2.le⟩, hz_S2⟩, ?_⟩
        calc spatialProj4 (Ψ₀ r z) = spatialProj4 (stationaryFlow4 v (Ψ₀ r z)) :=
              (spatialProj4_stationaryFlow4_e4 v (Ψ₀ r z)).symm
          _ = spatialProj4 (spacetimePoint4 0 q) := by rw [hvz]
          _ = q := spatialProj4_spacetimePoint4_e4 0 q
      have hKs_Wcol : K_s ⊆ W_col := by
        rintro _ ⟨⟨r, z⟩, ⟨hr_cc, hz_S2⟩, rfl⟩
        have hr_rc : r ∈ Ioo (-r_c) r_c :=
          ⟨lt_of_lt_of_le (neg_lt_neg hr_sub.2) hr_cc.1, lt_of_le_of_lt hr_cc.2 hr_sub.2⟩
        have hr0 : r ∈ Ioo (-r₀) r₀ :=
          ⟨lt_of_le_of_lt (neg_le_neg hr_c_le_r0) hr_rc.1, lt_of_lt_of_le hr_rc.2 hr_c_le_r0⟩
        have hx_mem : Ψ₀ r z ∈ U_col := by
          rw [← hUc_eq]
          refine ⟨hΨ₀_U r hr0 z (hS2_O hz_S2), ?_⟩
          rw [hΨ₀_rf r hr0 z (hS2_O hz_S2)]; exact abs_lt.mpr hr_rc
        exact hx_mem
      have hcl_sub_Ks : closure (W_sub r_sub) ⊆ K_s := closure_minimal hWs_Ks hKs_cpt.isClosed
      refine ⟨W_sub r_sub, hWs_open, hWs_conn, hWs_sub, hH_Ws,
        hKs_cpt.of_isClosed_subset isClosed_closure hcl_sub_Ks,
        hcl_sub_Ks.trans hKs_Wcol, ?_⟩
      ext x
      rw [← hUs_eq]
      constructor
      · intro hx
        have hx_col : x ∈ U_col := by
          rw [← hUc_eq]; exact ⟨hx.1, lt_trans hx.2 hr_sub.2⟩
        refine ⟨hx_col, ?_⟩
        dsimp [r_ext]; rw [abs_mul, hε_abs, one_mul]; exact hx.2
      · rintro ⟨hx_col, hlt⟩
        rw [← hUc_cyl] at hx_col
        dsimp [r_ext] at hlt; rw [abs_mul, hε_abs, one_mul] at hlt
        exact ⟨hx_col.1, hlt⟩
    stationary_periodic_flow := hStat_c
    effective_periodic_flow := hEff_c
    degenerate_killing_horizon := hDeg_c
    axis_point_exists := h_axis_witness
    collar_off_axis_orbit_area_pos := h_off_axis
    collar_open_ergoregion_orbit_area_pos := h_ergo_orb
    collar_open_ergoregion_connected := h_collar_ergo_conn }⟩

/-- Every point of the closed exterior ergoregion `{x ∈ E | g_x(T, T) ≥ 0}` lies in the closure of
the open exterior ergoregion `{x ∈ E | g_x(T, T) > 0}`. -/
theorem closedErgoregion_sub_closure_openErgoregion :
    S.closedErgoregion ⊆ closure S.openErgoregion := by
  intro x ⟨hxE, hX_nn⟩
  rcases lt_or_eq_of_le hX_nn with hX_pos | hX0_rev
  · exact subset_closure ⟨hxE, hX_pos⟩
  · have hX0 : killingNorm4 stationaryVec4 S.g x = 0 := hX0_rev.symm
    have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hxE
    let X := killingNorm4 stationaryVec4 S.g
    have hgn_ne : gradNormSq4 S.g X x ≠ 0 := S.ergosurface_nondegenerate_gradient x hxE hX0
    have hex_μ : ∃ μ : Fin 4, pderiv4 μ X x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hgn_ne
      unfold gradNormSq4
      simp [hall]
    obtain ⟨μ, hμ_ne⟩ := hex_μ
    have hX_diff : DifferentiableAt ℝ X x := by
      have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
      rw [hfn]
      exact (((S.horizon_data.vacuum.smooth 0 0).contDiffAt
        (S.horizon_data.vacuum.isOpen_domain.mem_nhds hxΩ)).of_le (by simp)).differentiableAt
        one_ne_zero
    let d : ℝ := pderiv4 μ X x
    let sgn : ℝ := if 0 < d then 1 else -1
    have hsgn_d : 0 < sgn * d := by
      dsimp [sgn]
      split_ifs with hd
      · linarith
      · have hd_lt : d < 0 := lt_of_le_of_ne (not_lt.mp hd) hμ_ne
        linarith
    have hline_d : HasDerivAt (fun t : ℝ => X (x + (t * sgn) • basisVec4 μ)) (sgn * d) 0 := by
      have hcurve : HasDerivAt (fun t : ℝ => x + (t * sgn) • basisVec4 μ) (sgn • basisVec4 μ) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => t * sgn) sgn 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const sgn
        simpa using (h1.smul_const (basisVec4 μ)).const_add x
      have hAt : HasFDerivAt X (fderiv ℝ X x) (x + ((0 : ℝ) * sgn) • basisVec4 μ) := by
        simp [hX_diff.hasFDerivAt]
      have hc := hAt.comp_hasDerivAt (0 : ℝ) hcurve
      rw [map_smul, smul_eq_mul] at hc
      exact hc
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ_E, hδE_pos, hball_E⟩ := Metric.isOpen_iff.mp S.isOpen_exteriorDomain x hxE
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds] at hline_d
    obtain ⟨δ_d, hδd_pos, hball_d⟩ := hline_d (sgn * d / 2) (half_pos hsgn_d)
    let t₀ : ℝ := min (min (ε / 2) (δ_E / 2)) (δ_d / 2)
    have ht₀_pos : 0 < t₀ :=
      lt_min (lt_min (half_pos hε) (half_pos hδE_pos)) (half_pos hδd_pos)
    let y : Vec4 := x + (t₀ * sgn) • basisVec4 μ
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hbm_norm : ‖basisVec4 μ‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hb : ∀ ν : Fin 4, (basisVec4 μ : Vec4) ν = if ν = μ then 1 else 0 := by
        intro ν; change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = _; simp [Pi.single_apply]
      simp [hb]
    have hdist_yx : dist y x = t₀ := by
      dsimp [y]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_mul, abs_of_pos ht₀_pos, hsgn_abs, mul_one, hbm_norm, mul_one]
    have hy_E : y ∈ S.exteriorDomain := by
      apply hball_E
      rw [Metric.mem_ball, hdist_yx]
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδE_pos)
    have ht₀_lt_δd : dist t₀ 0 < δ_d := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδd_pos)
    have hd_est := hball_d ht₀_lt_δd
    have hXx0 : X x = 0 := hX0
    simp only [Real.dist_eq, sub_zero, zero_mul, zero_smul, add_zero, hXx0,
      smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht₀_pos] at hd_est
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht₀_pos.le) (abs_nonneg _))] at hd_est
    have hXy_pos : 0 < X y := by
      have h1 : |t₀⁻¹ * X y - sgn * d| < sgn * d / 2 := by
        have hrew : t₀⁻¹ * |X y - t₀ * (sgn * d)| = |t₀⁻¹ * X y - sgn * d| := by
          have : t₀⁻¹ * X y - sgn * d = t₀⁻¹ * (X y - t₀ * (sgn * d)) := by
            field_simp [ht₀_pos.ne']
          rw [this, abs_mul, abs_inv, abs_of_pos ht₀_pos]
        rwa [← hrew]
      have h2 : sgn * d / 2 < t₀⁻¹ * X y := by linarith [(abs_lt.mp h1).1]
      have h3 : 0 < t₀⁻¹ * X y := lt_trans (half_pos hsgn_d) h2
      exact pos_of_mul_pos_right h3 (inv_nonneg.mpr ht₀_pos.le)
    refine ⟨y, ⟨hy_E, hXy_pos⟩, ?_⟩
    rw [dist_comm, hdist_yx]
    exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hε)

/-- **Derived Connectedness & Island-Freeness of `S.openErgoregion`**:
combining Hawking collar synthesis (`#999`), asymptotic ergoregion compactness, global Ernst twist
potential existence on simply connected `S.Ω₃`, and Condition `(E)` rules out any detached
ergoregion component (`"island"`) in `S.exteriorDomain`. -/
theorem isConnected_openErgoregion : IsConnected S.openErgoregion := by
  obtain ⟨C⟩ := S.exists_calibrated_hawking_collar
  obtain ⟨Y₃, hY₃_cd, hY₃_hd, _⟩ := S.exists_global_twist_potential
  let X := killingNorm4 stationaryVec4 S.g
  let X₃ : Vec3 → ℝ := fun q => X (spacetimePoint4 0 q)
  have hX₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) X₃ S.Ω₃ := by
    have hfn : X₃ = fun q => S.g (spacetimePoint4 0 q) 0 0 :=
      funext fun q => S.killingNorm_stationary_eq_g00 _
    rw [hfn]
    exact (S.horizon_data.vacuum.smooth 0 0).comp
      (contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun q hq => by simpa [stationaryCylinder4] using hq
  let E₃ : Set Vec3 := {q ∈ S.Q | 0 < X₃ q}
  have hE₃_open : IsOpen E₃ :=
    (hX₃_cd.continuousOn.mono S.Q_sub_Ω₃).isOpen_inter_preimage S.isOpen_Q isOpen_Ioi
  have hopen_cyl : S.openErgoregion = stationaryCylinder4 E₃ := by
    ext x
    constructor
    · rintro ⟨hxQ, hpos⟩
      have hqΩ : spatialProj4 x ∈ S.Ω₃ := S.Q_sub_Ω₃ hxQ
      refine ⟨hxQ, ?_⟩
      dsimp [X₃, X]
      rw [← S.killingNorm_stationary_spacetimePoint4_eq hqΩ (x 0),
          spacetimePoint4_spatialProj4_e4]
      exact hpos
    · rintro ⟨hxQ, hpos⟩
      have hqΩ : spatialProj4 x ∈ S.Ω₃ := S.Q_sub_Ω₃ hxQ
      refine ⟨hxQ, ?_⟩
      dsimp [X₃, X] at hpos
      rw [← spacetimePoint4_spatialProj4_e4 x,
          S.killingNorm_stationary_spacetimePoint4_eq hqΩ (x 0)]
      exact hpos
  suffices hE₃_conn : IsConnected E₃ by
    rw [hopen_cyl]; exact isConnected_stationaryCylinder4_e4 hE₃_conn
  -- Spatial collar ergoregion `C.W_col ∩ E₃` is nonempty and connected
  have hW_E3_img : C.W_col ∩ E₃ =
      spatialProj4 '' (stationaryCylinder4 C.W_col ∩ S.openErgoregion) := by
    ext q
    constructor
    · rintro ⟨hqW, hqE3⟩
      refine ⟨spacetimePoint4 0 q, ⟨by simpa [stationaryCylinder4] using hqW, ?_⟩,
        spatialProj4_spacetimePoint4_e4 0 q⟩
      rw [hopen_cyl]; simpa [stationaryCylinder4] using hqE3
    · rintro ⟨x, ⟨hxW, hxErgo⟩, rfl⟩
      rw [hopen_cyl] at hxErgo
      exact ⟨hxW, hxErgo⟩
  have hW_E3_conn : IsConnected (C.W_col ∩ E₃) := by
    rw [hW_E3_img]
    exact C.collar_open_ergoregion_connected.image _ continuous_spatialProj4_e4.continuousOn
  rcases hW_E3_conn.nonempty with ⟨q₀, hq₀_WE⟩
  let C₀ : Set Vec3 := connectedComponentIn E₃ q₀
  have hWE_sub_C0 : C.W_col ∩ E₃ ⊆ C₀ :=
    hW_E3_conn.isPreconnected.subset_connectedComponentIn hq₀_WE inter_subset_right
  -- Openness of connected components of the open set `E₃ ⊆ Vec3`
  have hcomp_open : ∀ {z : Vec3}, z ∈ E₃ → IsOpen (connectedComponentIn E₃ z) := by
    intro z _hz
    rw [Metric.isOpen_iff]
    intro w hw
    have hw_E3 : w ∈ E₃ := connectedComponentIn_subset E₃ z hw
    obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hE₃_open w hw_E3
    refine ⟨ε, hε_pos, fun u hu => ?_⟩
    have hball_conn : IsPreconnected (Metric.ball w ε) :=
      (convex_ball w ε).isPreconnected
    have hsub_w : Metric.ball w ε ⊆ connectedComponentIn E₃ w :=
      hball_conn.subset_connectedComponentIn (Metric.mem_ball_self hε_pos) hball_sub
    rw [← connectedComponentIn_eq hw] at hsub_w
    exact hsub_w hu
  -- Rule out any second connected component `C₁` outside `C₀`
  have hall_C0 : E₃ ⊆ C₀ := by
    intro q₁ hq₁_E3
    by_contra hq₁_not
    let C₁ : Set Vec3 := connectedComponentIn E₃ q₁
    have hq₁_C1 : q₁ ∈ C₁ := mem_connectedComponentIn hq₁_E3
    have hC₁_sub_E3 : C₁ ⊆ E₃ := connectedComponentIn_subset E₃ q₁
    have hC₁_open : IsOpen C₁ := hcomp_open hq₁_E3
    have hC₁_disj_W : C₁ ∩ C.W_col = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz_C1 hz_W
      have hz_E3 : z ∈ E₃ := hC₁_sub_E3 hz_C1
      have hz_C0 : z ∈ C₀ := hWE_sub_C0 ⟨hz_W, hz_E3⟩
      have hEq : C₁ = C₀ :=
        (connectedComponentIn_eq hz_C1).trans (connectedComponentIn_eq hz_C0).symm
      exact hq₁_not (hEq ▸ hq₁_C1)
    let K_band : Set Vec3 :=
      {q ∈ S.Q \ C.W_col | -(1 / 4 : ℝ) ≤ X₃ q}
    have hK_band_cpt : IsCompact K_band :=
      S.isCompact_ergoregionBand3_diff_open C.W_col_open C.horizon_sub_W_col le_rfl
    have hC₁_sub_K : C₁ ⊆ K_band := by
      intro z hz_C1
      have hz_E3 : z ∈ E₃ := hC₁_sub_E3 hz_C1
      have hz_notW : z ∉ C.W_col := fun hzW => by
        have : z ∈ C₁ ∩ C.W_col := ⟨hz_C1, hzW⟩
        rw [hC₁_disj_W] at this; exact this
      exact ⟨⟨hz_E3.1, hz_notW⟩, by linarith [hz_E3.2]⟩
    have hcl_sub_K : closure C₁ ⊆ K_band :=
      closure_minimal hC₁_sub_K hK_band_cpt.isClosed
    have hcl_cpt : IsCompact (closure C₁) :=
      hK_band_cpt.of_isClosed_subset isClosed_closure hcl_sub_K
    let F₁ : Set Vec3 := closure C₁ \ C₁
    have hF₁_cpt : IsCompact F₁ := hcl_cpt.inter_right hC₁_open.isClosed_compl
    have hF₁_ne : F₁.Nonempty := by
      by_contra hF_emp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hF_emp
      have hC₁_cl : IsClosed C₁ := isClosed_of_closure_subset hF_emp
      have hC₁_univ : C₁ = Set.univ :=
        IsClopen.eq_univ ⟨hC₁_cl, hC₁_open⟩ ⟨q₁, hq₁_C1⟩
      have hq₀_in : q₀ ∈ C₁ ∩ C.W_col := ⟨by rw [hC₁_univ]; trivial, hq₀_WE.1⟩
      rw [hC₁_disj_W] at hq₀_in
      exact hq₀_in
    have hF₁_X0 : ∀ z ∈ F₁, z ∈ S.Q ∧ X₃ z = 0 := by
      rintro z ⟨hz_cl, hz_notC1⟩
      have hz_Q : z ∈ S.Q := (hcl_sub_K hz_cl).1.1
      have hX_nn : 0 ≤ X₃ z := by
        obtain ⟨Fc, hFc_cl, hFc_eq⟩ :=
          continuousOn_iff_isClosed.mp hX₃_cd.continuousOn (Ici (0 : ℝ)) isClosed_Ici
        have hC1_Fc : C₁ ⊆ Fc := by
          intro w hw
          have hm : w ∈ X₃ ⁻¹' Ici 0 ∩ S.Ω₃ :=
            ⟨(hC₁_sub_E3 hw).2.le, S.Q_sub_Ω₃ (hC₁_sub_E3 hw).1⟩
          rw [hFc_eq] at hm
          exact hm.1
        have hz_Fc : z ∈ Fc ∩ S.Ω₃ := ⟨closure_minimal hC1_Fc hFc_cl hz_cl, S.Q_sub_Ω₃ hz_Q⟩
        rw [← hFc_eq] at hz_Fc
        exact hz_Fc.1
      have hX_le0 : X₃ z ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hz_E3 : z ∈ E₃ := ⟨hz_Q, hpos⟩
        have hCz_open : IsOpen (connectedComponentIn E₃ z) := hcomp_open hz_E3
        have hz_Cz : z ∈ connectedComponentIn E₃ z := mem_connectedComponentIn hz_E3
        obtain ⟨w, hw_Cz, hw_C1⟩ :=
          mem_closure_iff.mp hz_cl (connectedComponentIn E₃ z) hCz_open hz_Cz
        have hEq : connectedComponentIn E₃ z = C₁ :=
          (connectedComponentIn_eq hw_Cz).trans (connectedComponentIn_eq hw_C1).symm
        exact hz_notC1 (hEq ▸ hz_Cz)
      exact ⟨hz_Q, le_antisymm hX_le0 hX_nn⟩
    -- Maximize `Y₃` directly on the compact nonempty boundary `F₁ ⊆ {X₃ = 0} ∩ S.Q`
    obtain ⟨q_max, hq_max_F1, hY_max⟩ := hF₁_cpt.exists_isMaxOn hF₁_ne
      (hY₃_cd.continuousOn.mono fun z hz => S.Q_sub_Ω₃ (hF₁_X0 z hz).1)
    obtain ⟨hq_max_Q, hX0_max⟩ := hF₁_X0 q_max hq_max_F1
    have hq_max_Ω : q_max ∈ S.Ω₃ := S.Q_sub_Ω₃ hq_max_Q
    -- Straighten `X₃` at `q_max` via `ContDiffAt.toOpenPartialHomeomorph`
    have hx_max_E : spacetimePoint4 0 q_max ∈ S.exteriorDomain := by
      simpa [NontrappingFreeRotatingDegenerateVacuumExterior4.exteriorDomain,
        stationaryCylinder4] using hq_max_Q
    have hx_max_Ω : spacetimePoint4 0 q_max ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hx_max_E
    have hex_i0 : ∃ i₀ : Fin 3, pderiv4 i₀.succ X (spacetimePoint4 0 q_max) ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hp0 : pderiv4 0 X (spacetimePoint4 0 q_max) = 0 :=
        S.pderiv4_zero_killingNorm_stationary hx_max_Ω
      apply S.ergosurface_nondegenerate_gradient (spacetimePoint4 0 q_max) hx_max_E hX0_max
      unfold gradNormSq4
      have hall4 : ∀ μ : Fin 4, pderiv4 μ X (spacetimePoint4 0 q_max) = 0 := by
        intro μ; cases μ using Fin.cases with
        | zero => exact hp0
        | succ i => exact hall0 i
      dsimp only [X] at hall4
      simp only [hall4, mul_zero, Finset.sum_const_zero]
    obtain ⟨i₀, hi₀_ne⟩ := hex_i0
    let Φ_str : Vec3 → Vec3 :=
      fun q => (q - q_max) + (X₃ q - (q - q_max) i₀) • basisVec3 i₀
    have hΦ_str_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_str S.Ω₃ :=
      (contDiffOn_id.sub contDiffOn_const).add
        ((hX₃_cd.sub
          ((EuclideanSpace.proj i₀ : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
            (contDiffOn_id.sub contDiffOn_const))).smul contDiffOn_const)
    have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ_str q_max :=
      hΦ_str_cd.contDiffAt (S.isOpen_Ω₃.mem_nhds hq_max_Ω)
    have hX₃_at : ContDiffAt ℝ (⊤ : ℕ∞) X₃ q_max :=
      hX₃_cd.contDiffAt (S.isOpen_Ω₃.mem_nhds hq_max_Ω)
    have hX₃_diff : DifferentiableAt ℝ X₃ q_max :=
      (hX₃_at.of_le (by simp)).differentiableAt one_ne_zero
    let dX₃ : Vec3 →L[ℝ] ℝ := fderiv ℝ X₃ q_max
    have hdX₃_i0 : dX₃ (basisVec3 i₀) = pderiv4 i₀.succ X (spacetimePoint4 0 q_max) := by
      have hX_d : DifferentiableAt ℝ X (spacetimePoint4 0 q_max) := by
        have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
        rw [hfn]
        exact (((S.horizon_data.vacuum.smooth 0 0).contDiffAt
          (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx_max_Ω)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hline : HasDerivAt (fun t : ℝ => q_max + t • basisVec3 i₀) (basisVec3 i₀) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 i₀)).const_add q_max
      have hAt3 : HasFDerivAt X₃ dX₃ (q_max + (0 : ℝ) • basisVec3 i₀) := by
        simpa [dX₃] using hX₃_diff.hasFDerivAt
      have hc1 := hAt3.comp_hasDerivAt (0 : ℝ) hline
      have hline4 : HasDerivAt (fun t : ℝ => spacetimePoint4 0 q_max + t • basisVec4 i₀.succ)
          (basisVec4 i₀.succ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 i₀.succ)).const_add
          (spacetimePoint4 0 q_max)
      have hAt4 : HasFDerivAt X (fderiv ℝ X (spacetimePoint4 0 q_max))
          (spacetimePoint4 0 q_max + (0 : ℝ) • basisVec4 i₀.succ) := by
        simpa using hX_d.hasFDerivAt
      have hc2 := hAt4.comp_hasDerivAt (0 : ℝ) hline4
      have hfn_eq :
          ((X₃) ∘ fun t : ℝ => q_max + t • basisVec3 i₀) =
          (X ∘ fun t : ℝ => spacetimePoint4 0 q_max + t • basisVec4 i₀.succ) := by
        funext t
        dsimp [X₃]
        congr 1
        ext μ
        cases μ using Fin.cases with
        | zero =>
          change (0 : ℝ) = 0 + t * (basisVec4 i₀.succ : Vec4) 0
          have : (basisVec4 i₀.succ : Vec4) 0 = 0 := by
            change (Pi.single i₀.succ (1 : ℝ) : Fin 4 → ℝ) 0 = 0; simp
          rw [this]; ring
        | succ j =>
          change (q_max + t • basisVec3 i₀) j =
            q_max j + t * (basisVec4 i₀.succ : Vec4) j.succ
          have hb3 : (basisVec3 i₀ : Vec3) j = if j = i₀ then 1 else 0 := by
            change (Pi.single i₀ (1 : ℝ) : Fin 3 → ℝ) j = _; simp [Pi.single_apply]
          have hb4 : (basisVec4 i₀.succ : Vec4) j.succ = if j = i₀ then 1 else 0 := by
            change (Pi.single i₀.succ (1 : ℝ) : Fin 4 → ℝ) j.succ = _
            simp [Pi.single_apply, Fin.succ_inj]
          simp [hb3, hb4]
      rw [hfn_eq] at hc1
      exact hc1.unique hc2
    have hdX₃_ne : dX₃ (basisVec3 i₀) ≠ 0 := by rwa [hdX₃_i0]
    let L_str : Vec3 →L[ℝ] Vec3 :=
      ContinuousLinearMap.id ℝ Vec3 +
        (dX₃ - (EuclideanSpace.proj i₀ : Vec3 →L[ℝ] ℝ)).smulRight (basisVec3 i₀)
    let L_inv : Vec3 →L[ℝ] Vec3 :=
      ContinuousLinearMap.id ℝ Vec3 +
        ((1 / dX₃ (basisVec3 i₀)) •
          ((EuclideanSpace.proj i₀ : Vec3 →L[ℝ] ℝ) - dX₃)).smulRight (basisVec3 i₀)
    have hbi3 : ∀ j : Fin 3, (basisVec3 i₀ : Vec3) j = if j = i₀ then 1 else 0 := by
      intro j; change (Pi.single i₀ (1 : ℝ) : Fin 3 → ℝ) j = _; simp [Pi.single_apply]
    have hL_right : L_str.comp L_inv = ContinuousLinearMap.id ℝ Vec3 := by
      ext v j
      dsimp [L_str, L_inv]
      simp only [_root_.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, _root_.sub_apply,
        _root_.smul_apply, smul_eq_mul, map_add, map_smul,
        PiLp.add_apply, PiLp.smul_apply]
      have hpr : ∀ u : Vec3, (EuclideanSpace.proj i₀ : Vec3 →L[ℝ] ℝ) u = u i₀ := fun _ => rfl
      simp only [hpr, hbi3, ↓reduceIte]
      by_cases hj : j = i₀
      · subst hj; simp only [↓reduceIte]; field_simp [hdX₃_ne]; ring
      · simp [hj]
    have hL_left : L_inv.comp L_str = ContinuousLinearMap.id ℝ Vec3 := by
      ext v j
      dsimp [L_str, L_inv]
      simp only [_root_.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, _root_.sub_apply,
        _root_.smul_apply, smul_eq_mul, map_add, map_smul,
        PiLp.add_apply, PiLp.smul_apply]
      have hpr : ∀ u : Vec3, (EuclideanSpace.proj i₀ : Vec3 →L[ℝ] ℝ) u = u i₀ := fun _ => rfl
      simp only [hpr, hbi3, ↓reduceIte]
      by_cases hj : j = i₀
      · subst hj; simp only [↓reduceIte]; field_simp [hdX₃_ne]; ring
      · simp [hj]
    let L_cle : Vec3 ≃L[ℝ] Vec3 :=
      ContinuousLinearEquiv.equivOfInverse L_str L_inv
        (fun v => congr_arg (fun T : Vec3 →L[ℝ] Vec3 => T v) hL_left)
        (fun v => congr_arg (fun T : Vec3 →L[ℝ] Vec3 => T v) hL_right)
    have hΦ_fderiv : HasFDerivAt Φ_str (L_cle : Vec3 →L[ℝ] Vec3) q_max := by
      change HasFDerivAt Φ_str L_str q_max
      have hsub_hd : HasFDerivAt (fun q : Vec3 => q - q_max)
          (ContinuousLinearMap.id ℝ Vec3) q_max :=
        (hasFDerivAt_id q_max).sub_const q_max
      have hproj_hd : HasFDerivAt (fun q : Vec3 => (q - q_max) i₀)
          (EuclideanSpace.proj i₀ : Vec3 →L[ℝ] ℝ) q_max := by
        have h1 := (EuclideanSpace.proj i₀ : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp q_max hsub_hd
        rw [ContinuousLinearMap.comp_id] at h1
        exact h1
      have hsc_hd : HasFDerivAt (fun q : Vec3 => X₃ q - (q - q_max) i₀)
          (dX₃ - (EuclideanSpace.proj i₀ : Vec3 →L[ℝ] ℝ)) q_max :=
        hX₃_diff.hasFDerivAt.sub hproj_hd
      exact hsub_hd.add (hsc_hd.smul_const (basisVec3 i₀))
    let e₀ := hΦ_at.toOpenPartialHomeomorph Φ_str hΦ_fderiv (by simp)
    let e := e₀.restrOpen S.Q S.isOpen_Q
    have hq_max_src : q_max ∈ e.source :=
      ⟨hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_fderiv (by simp), hq_max_Q⟩
    have hΦ_qmax : e q_max = 0 := by
      change Φ_str q_max = 0
      dsimp [Φ_str]; simp [hX0_max]
    have h0_tgt : (0 : Vec3) ∈ e.target := by
      rw [← hΦ_qmax]; exact e.map_source hq_max_src
    obtain ⟨δ_b, hδb_pos, hball_tgt⟩ := Metric.isOpen_iff.mp e.open_target 0 h0_tgt
    let B : Set Vec3 := e.source ∩ e ⁻¹' Metric.ball (0 : Vec3) δ_b
    have hB_open : IsOpen B :=
      e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hq_max_B : q_max ∈ B :=
      ⟨hq_max_src, by change dist (e q_max) 0 < δ_b; rw [hΦ_qmax, dist_self]; exact hδb_pos⟩
    have hB_sub_Q : B ⊆ S.Q := fun _ hq => hq.1.2
    have he_i0 : ∀ q : Vec3, (e q) i₀ = X₃ q := by
      intro q
      change (Φ_str q) i₀ = X₃ q
      dsimp [Φ_str]
      simp [hbi3 i₀]
    let H_plus : Set Vec3 := {w ∈ Metric.ball (0 : Vec3) δ_b | 0 < w i₀}
    have hH_plus_conv : Convex ℝ H_plus :=
      (convex_ball (0 : Vec3) δ_b).inter
        (convex_halfSpace_gt (EuclideanSpace.proj i₀ : Vec3 →L[ℝ] ℝ).isLinear 0)
    let B_plus : Set Vec3 := e.symm '' H_plus
    have hH_plus_tgt : H_plus ⊆ e.target := fun _ hw => hball_tgt hw.1
    have hB_plus_eq : B_plus = {q ∈ B | 0 < X₃ q} := by
      ext q
      constructor
      · rintro ⟨w, ⟨hw_ball, hw_pos⟩, rfl⟩
        have hw_tgt : w ∈ e.target := hball_tgt hw_ball
        have hsrc : e.symm w ∈ e.source := e.map_target hw_tgt
        have hrinv : e (e.symm w) = w := e.right_inv hw_tgt
        refine ⟨⟨hsrc, by rw [Set.mem_preimage, hrinv]; exact hw_ball⟩, ?_⟩
        rw [← he_i0 (e.symm w), hrinv]; exact hw_pos
      · rintro ⟨⟨hq_src, hq_ball⟩, hpos⟩
        refine ⟨e q, ⟨hq_ball, by rw [he_i0 q]; exact hpos⟩, e.left_inv hq_src⟩
    have hB_plus_sub_E3 : B_plus ⊆ E₃ := by
      rw [hB_plus_eq]
      exact fun q hq => ⟨hB_sub_Q hq.1, hq.2⟩
    have hB_plus_pre : IsPreconnected B_plus :=
      hH_plus_conv.isPreconnected.image e.symm (e.continuousOn_symm.mono hH_plus_tgt)
    -- `q_max ∈ closure C₁` and `B` is open around `q_max`, so `B` meets `C₁` inside `B_plus`
    obtain ⟨q_hit, hq_hit_B, hq_hit_C1⟩ :=
      mem_closure_iff.mp hq_max_F1.1 B hB_open hq_max_B
    have hq_hit_Bp : q_hit ∈ B_plus := by
      rw [hB_plus_eq]
      exact ⟨hq_hit_B, (hC₁_sub_E3 hq_hit_C1).2⟩
    have hBp_sub_C1 : B_plus ⊆ C₁ := by
      have hsub := hB_plus_pre.subset_connectedComponentIn hq_hit_Bp hB_plus_sub_E3
      rwa [← connectedComponentIn_eq hq_hit_C1] at hsub
    -- Every zero `X₃ q = 0` in `B` lies in `closure B_plus \ C₁ ⊆ F₁`
    have hB_zero_in_F1 : ∀ q ∈ B, X₃ q = 0 → q ∈ F₁ := by
      intro q hq_B hX0_q
      refine ⟨?_, fun hq_C1 => by linarith [(hC₁_sub_E3 hq_C1).2, hX0_q]⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      let w : Vec3 := e q
      have hw_ball : w ∈ Metric.ball (0 : Vec3) δ_b := hq_B.2
      have hw_tgt : w ∈ e.target := hball_tgt hw_ball
      have hsymm_w : e.symm w = q := e.left_inv hq_B.1
      have hw_i0 : w i₀ = 0 := by dsimp [w]; rw [he_i0 q, hX0_q]
      have hsymm_contAt : ContinuousAt e.symm w :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hw_tgt)
      obtain ⟨η, hη_pos, hη_dist⟩ := Metric.continuousAt_iff.mp hsymm_contAt ε hε
      have hw_norm_lt : ‖w‖ < δ_b := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
      let t : ℝ := min (η / 2) ((δ_b - ‖w‖) / 2)
      have ht_pos : 0 < t := lt_min (half_pos hη_pos) (by linarith)
      let w_t : Vec3 := w + t • basisVec3 i₀
      have hbi0_norm : ‖basisVec3 i₀‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [hbi3]
      have hdist_wt : dist w_t w = t := by
        dsimp [w_t]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht_pos, hbi0_norm, mul_one]
      have hwt_ball : w_t ∈ Metric.ball (0 : Vec3) δ_b := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖w_t‖ ≤ ‖w‖ + ‖t • basisVec3 i₀‖ := norm_add_le _ _
          _ = ‖w‖ + t := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hbi0_norm, mul_one]
          _ ≤ ‖w‖ + (δ_b - ‖w‖) / 2 := add_le_add_right (min_le_right _ _) ‖w‖
          _ < δ_b := by linarith
      have hwt_pos : 0 < w_t i₀ := by
        dsimp [w_t]; simp [hw_i0, hbi3 i₀, ht_pos]
      have hwt_Hp : w_t ∈ H_plus := ⟨hwt_ball, hwt_pos⟩
      have hq_t_C1 : e.symm w_t ∈ C₁ := hBp_sub_C1 ⟨w_t, hwt_Hp, rfl⟩
      refine ⟨e.symm w_t, hq_t_C1, ?_⟩
      rw [dist_comm, ← hsymm_w]
      apply hη_dist
      rw [hdist_wt]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
    -- Contradict `twist_potential_no_local_extrema_on_ergosurface3` at `q_max ∈ B`
    obtain ⟨⟨q₁, ⟨hq₁_B, _⟩, hX0_q1, hY_gt⟩, _⟩ :=
      S.twist_potential_no_local_extrema_on_ergosurface3 hY₃_hd hq_max_Q hX0_max hB_open hq_max_B
    have hq₁_F1 : q₁ ∈ F₁ := hB_zero_in_F1 q₁ hq₁_B hX0_q1
    have hle : Y₃ q₁ ≤ Y₃ q_max := hY_max hq₁_F1
    linarith
  have hE₃_eq_C0 : E₃ = C₀ :=
    Set.Subset.antisymm hall_C0 (connectedComponentIn_subset E₃ q₀)
  rw [hE₃_eq_C0]
  exact ⟨⟨q₀, mem_connectedComponentIn hq₀_WE.2⟩, isPreconnected_connectedComponentIn⟩

/-- **Derived Connectedness & Island-Freeness of `S.closedErgoregion`**:
follows immediately from `S.openErgoregion ⊆ S.closedErgoregion ⊆ closure S.openErgoregion` and
`S.isConnected_openErgoregion`. -/
theorem isConnected_closedErgoregion : IsConnected S.closedErgoregion := by
  have hopen := S.isConnected_openErgoregion
  have hsub1 : S.openErgoregion ⊆ S.closedErgoregion :=
    fun _ hx => ⟨hx.1, hx.2.le⟩
  have hsub2 : S.closedErgoregion ⊆ closure S.openErgoregion :=
    S.closedErgoregion_sub_closure_openErgoregion
  exact ⟨hopen.nonempty.mono hsub1, hopen.isPreconnected.subset_closure hsub1 hsub2⟩

end NontrappingFreeRotatingDegenerateVacuumExterior4

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
end

