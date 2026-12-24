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


end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
end
