module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylHorizontalFlow4

/-! # The global cylindrical Weyl chart away from the axis -/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Set
open scoped BigOperators ContDiff Interval Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4

/-!
### 4. Global Weyl Time Potential `τ_glob` & Branch-Cut-Free Off-Axis Cylindrical-Weyl Bijection
-/

/-- `offAxisQ4 S A` meets every open neighborhood of every point `q₀ ∈ S.toExterior.Q`. -/
lemma offAxisQ4_meets_nhds_of_mem_Q4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {q₀ : Vec3} (hq₀ : q₀ ∈ S.toExterior.Q)
    {U : Set Vec3} (hU : IsOpen U) (hq₀_U : q₀ ∈ U) :
    (U ∩ offAxisQ4 S A).Nonempty := by
  let S₀ := S.toExterior
  by_cases hZ0 : A.Z (spacetimePoint4 0 q₀) = 0
  · have hq₀_ext : q₀ ∈ E_col.W_ext := by rw [E_col.W_ext_eq]; exact Or.inr hq₀
    have hZext0 : E_col.Z_ext (spacetimePoint4 0 q₀) = 0 := by
      rw [E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr hq₀), hZ0]
    obtain ⟨_, C, hVq_sub_Q⟩ :=
      exists_stationary_rot23_bochner_chart4 S A E_col hq₀_ext hZext0
        S₀.isOpen_Q (fun q hq => by rw [E_col.W_ext_eq]; exact Or.inr hq) hq₀
    let ray : ℝ → Vec4 := fun s => ![0, 0, s, 0]
    have hray_cont : Continuous ray := by
      apply continuous_pi; intro μ; fin_cases μ <;>
        simp only [ray, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      · exact continuous_const
      · exact continuous_const
      · exact continuous_id
      · exact continuous_const
    have hray0 : ray 0 = 0 := by ext μ; fin_cases μ <;> rfl
    have hΦ_ca : ContinuousAt C.Φ_chart 0 :=
      C.Φ_chart_smooth.continuousOn.continuousAt
        ((isOpen_rot23Box4 C.δ).mem_nhds (zero_mem_rot23Box4 C.δ_pos))
    have hcurve_ca : ContinuousAt (fun s : ℝ => spatialProj4 (C.Φ_chart (ray s))) 0 :=
      contDiff_spatialProj4.continuous.continuousAt.comp
        (ContinuousAt.comp (g := C.Φ_chart) (f := ray) (hray0.symm ▸ hΦ_ca) hray_cont.continuousAt)
    have hcurve0 : spatialProj4 (C.Φ_chart (ray 0)) = q₀ := by
      rw [hray0, C.Φ_chart_zero, spatialProj4_spacetimePoint4]
    have hopen_target : IsOpen (U ∩ C.V_q) := hU.inter C.V_q_open
    have h0_target : spatialProj4 (C.Φ_chart (ray 0)) ∈ U ∩ C.V_q := by
      rw [hcurve0]; exact ⟨hq₀_U, C.q₀_mem_V_q⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁_in⟩ :=
      Metric.eventually_nhds_iff.mp (hcurve_ca.preimage_mem_nhds (hopen_target.mem_nhds h0_target))
    let s : ℝ := min (C.δ / 2) (δ₁ / 2)
    have hs_pos : 0 < s := lt_min (half_pos C.δ_pos) (half_pos hδ₁_pos)
    have hs_lt_C : s < C.δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self C.δ_pos)
    have hs_dist : dist s 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
    obtain ⟨hqs_U, hqs_Vq⟩ := hδ₁_in hs_dist
    let q_s : Vec3 := spatialProj4 (C.Φ_chart (ray s))
    have hqs_Q : q_s ∈ S₀.Q := hVq_sub_Q hqs_Vq
    have hrays_B : ray s ∈ rot23Box4 C.δ := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [ray, Matrix.cons_val_zero, abs_zero]; exact C.δ_pos
      · simp only [ray, Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact C.δ_pos
      · simp only [ray, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons]
        have : s ^ 2 + (0 : ℝ) ^ 2 = s ^ 2 := by ring
        rw [this]; exact pow_lt_pow_left₀ hs_lt_C (le_of_lt hs_pos) two_ne_zero
    refine ⟨q_s, hqs_U, hqs_Q, fun hAZ0 => ?_⟩
    have hZext_q0 : E_col.Z_ext (spacetimePoint4 0 q_s) = 0 := by
      rw [E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hqs_Q), hAZ0]
    have hx_ext : C.Φ_chart (ray s) ∈ stationaryCylinder4 E_col.W_ext := C.Φ_chart_maps hrays_B
    have hx0_ext : spacetimePoint4 0 q_s ∈ stationaryCylinder4 E_col.W_ext := hx_ext
    have hst : C.Φ_chart (ray s) =
        stationaryFlow4 ((C.Φ_chart (ray s)) 0) (spacetimePoint4 0 q_s) := by
      ext μ; cases μ using Fin.cases with
      | zero => change (C.Φ_chart (ray s)) 0 = 0 + (C.Φ_chart (ray s)) 0; ring
      | succ i => rfl
    have heq_Z : E_col.Z_ext (C.Φ_chart (ray s)) = E_col.Z_ext (spacetimePoint4 0 q_s) := by
      ext μ
      rw [← E_col.periodic_flow.flow_generator _ hx_ext μ,
          ← E_col.periodic_flow.flow_generator _ hx0_ext μ]
      have hfl : (fun τ : ℝ => E_col.Φ_ext τ (C.Φ_chart (ray s)) μ) =
          fun τ : ℝ => E_col.Φ_ext τ (spacetimePoint4 0 q_s) μ +
            (((C.Φ_chart (ray s)) 0) • basisVec4 0 : Vec4) μ := by
        ext τ; conv_lhs => rw [hst]
        rw [E_col.periodic_flow.flow_stationary τ ((C.Φ_chart (ray s)) 0) _ hx0_ext,
            stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    have hZ_ray0 : E_col.Z_ext (C.Φ_chart (ray s)) = 0 := heq_Z.trans hZext_q0
    have hs0 : (ray s) 2 = 0 := ((C.axis_iff (ray s) hrays_B).mp hZ_ray0).1
    have hs_eq : (ray s) 2 = s := rfl
    linarith [hs_pos, hs0, hs_eq]
  · exact ⟨q₀, hq₀_U, hq₀, hZ0⟩

lemma eq_on_Q_of_continuousOn_and_eq_offAxis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {f₁ f₂ : Vec3 → ℝ}
    (hf₁ : ContinuousOn f₁ S.toExterior.Q)
    (hf₂ : ContinuousOn f₂ S.toExterior.Q)
    (heq : ∀ q ∈ offAxisQ4 S A, f₁ q = f₂ q) :
    ∀ q ∈ S.toExterior.Q, f₁ q = f₂ q := by
  intro q₀ hq₀
  by_contra hne
  let U : Set Vec3 := {q ∈ S.toExterior.Q | f₁ q ≠ f₂ q}
  have hU_open : IsOpen U := by
    have hc : ContinuousOn (fun q => f₁ q - f₂ q) S.toExterior.Q := hf₁.sub hf₂
    have ho := hc.isOpen_inter_preimage S.toExterior.isOpen_Q
      (isOpen_compl_singleton (x := (0 : ℝ)))
    convert ho using 1
    ext q; simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, sub_ne_zero]; rfl
  obtain ⟨q, hq_U, hq_off⟩ := offAxisQ4_meets_nhds_of_mem_Q4 S A E_col hq₀ hU_open ⟨hq₀, hne⟩
  exact hq_U.2 (heq q hq_off)

lemma eq_on_exteriorDomain_of_continuousOn_and_eq_offAxis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {F₁ F₂ : Vec4 → ℝ}
    (hF₁ : ContinuousOn F₁ S.toExterior.exteriorDomain)
    (hF₂ : ContinuousOn F₂ S.toExterior.exteriorDomain)
    (heq : ∀ x ∈ offAxisExterior4 S A, F₁ x = F₂ x) :
    ∀ x ∈ S.toExterior.exteriorDomain, F₁ x = F₂ x := by
  intro x hx
  let t := x 0
  have hsp_t : Continuous (spacetimePoint4 t) :=
    contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)
  have hf₁ : ContinuousOn (fun q => F₁ (spacetimePoint4 t q)) S.toExterior.Q :=
    hF₁.comp hsp_t.continuousOn fun q hq =>
      (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q t q).mpr hq
  have hf₂ : ContinuousOn (fun q => F₂ (spacetimePoint4 t q)) S.toExterior.Q :=
    hF₂.comp hsp_t.continuousOn fun q hq =>
      (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q t q).mpr hq
  have hq := eq_on_Q_of_continuousOn_and_eq_offAxis4 S A E_col hf₁ hf₂
    (fun q hq_off => heq (spacetimePoint4 t q) (by
      change spatialProj4 (spacetimePoint4 t q) ∈ offAxisQ4 S A
      rwa [spatialProj4_spacetimePoint4]))
    (spatialProj4 x) hx
  simpa only [t, spacetimePoint4_eta] using hq

/-- `(W, z)`-variables denominator `((M + r_W)² + M²)² - M² W` for `ekOmegaW`. -/
def ekOmegaDenomW (M W z : ℝ) : ℝ :=
  ((M + ekWeylRW W z) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * W

lemma ekOmegaDenomW_pos {M W z : ℝ} (hM : 0 < M) (h : 0 < W + z ^ 2) :
    0 < ekOmegaDenomW M W z := by
  let r := ekWeylRW W z
  have hr : 0 < r := ekWeylRW_pos h
  have hr2 : r ^ 2 = W + z ^ 2 := Real.sq_sqrt (le_of_lt h)
  have hW : W = r ^ 2 - z ^ 2 := by linarith
  unfold ekOmegaDenomW
  change 0 < ((M + r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * W
  rw [hW]
  have hpoly : ((M + r) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * (r ^ 2 - z ^ 2) =
      r ^ 4 + 4 * M * r ^ 3 + 7 * M ^ 2 * r ^ 2 + 8 * M ^ 3 * r + 4 * M ^ 4 + M ^ 2 * z ^ 2 := by
    ring
  rw [hpoly]
  positivity

/-- Smooth off-origin frame-dragging profile `ω_W(M, a; W, z)` agreeing with `ekOmega M a √W z`
for `0 ≤ W`. -/
def ekOmegaW (M a W z : ℝ) : ℝ :=
  2 * M * a * (M + ekWeylRW W z) / ekOmegaDenomW M W z

lemma ekOmega_sqrt_eq_ekOmegaW (M a : ℝ) {W : ℝ} (hW : 0 ≤ W) (z : ℝ) :
    ekOmega M a (Real.sqrt W) z = ekOmegaW M a W z := by
  unfold ekOmega ekOmegaW ekOmegaDenomW
  rw [ekWeylR0_sqrt_eq_ekWeylRW hW z, Real.sq_sqrt hW]

lemma contDiffOn_ekOmegaW {M : ℝ} (hM : 0 < M) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekOmegaW M a p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2} := by
  let U := {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2}
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekWeylRW p.1 p.2) U := fun p hp =>
    ((Real.contDiffAt_sqrt (ne_of_gt hp)).comp p
      (contDiff_fst.add (contDiff_snd.pow 2)).contDiffAt).contDiffWithinAt
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 2 * M * a * (M + ekWeylRW p.1 p.2)) U :=
    contDiffOn_const.mul (contDiffOn_const.add hr)
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekOmegaDenomW M p.1 p.2) U :=
    ((((contDiffOn_const.add hr).pow 2).add contDiffOn_const).pow 2).sub
      (contDiffOn_const.mul contDiff_fst.contDiffOn)
  exact hnum.div hden fun p hp => ne_of_gt (ekOmegaDenomW_pos hM hp)

lemma orbitArea_add_z_Weyl_sq_pos_on_Q4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q : Vec3} (hq : q ∈ S.toExterior.Q) :
    0 < orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q) +
      (W_pot.z_Weyl q) ^ 2 := by
  have hx0_E : spacetimePoint4 0 q ∈ S.toExterior.exteriorDomain :=
    (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q).mpr hq
  by_cases hZ0 : A.Z (spacetimePoint4 0 q) = 0
  · have hW0 : orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q) = 0 :=
      ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.1).mp hZ0
    have hzne : W_pot.z_Weyl q ≠ 0 := W_pot.axis_z_Weyl_ne_zero q hq hZ0
    rw [hW0, zero_add]
    exact sq_pos_of_ne_zero hzne
  · have hW_pos :
        0 < orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q) :=
      ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hZ0).2
    linarith [sq_nonneg (W_pot.z_Weyl q)]

/-- Global `C^∞` Weyl–Papapetrou time 1-form `α_t` on `S.toExterior.exteriorDomain`
(`α_t = -F_X(W, z) (T^♭ - ω_W(W, z) Z^♭)`), extending `dt_W` smoothly across both axis rays. -/
def weylTimeCovec4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    (x : Vec4) (μ : Fin 4) : ℝ :=
  -ekXFactorW G_tw.M
      (orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 (spatialProj4 x)))
      (W_pot.z_Weyl (spatialProj4 x)) *
    (S.toExterior.g x 0 μ -
      ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W)
        (orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 (spatialProj4 x)))
        (W_pot.z_Weyl (spatialProj4 x)) *
      covectorLower4 S.toExterior.g A.Z x μ)

lemma contDiffOn_weylTimeCovec4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => weylTimeCovec4 S A E_col G_tw D_out W_pot x μ)
      S.toExterior.exteriorDomain := by
  let S₀ := S.toExterior
  let E := S₀.exteriorDomain
  have hE_sub_Ω : E ⊆ stationaryCylinder4 S₀.Ω₃ := stationaryCylinder4_mono S₀.Q_sub_Ω₃
  have hsp0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x)) :=
    contDiff_spacetimePoint4_zero.comp contDiff_spatialProj4
  have hsp0_maps : MapsTo (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x)) E E :=
    fun _ hx => (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx
  have hg0_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => S₀.g (spacetimePoint4 0 (spatialProj4 x)) a b) E :=
    fun a b => ((S₀.vacuum.smooth a b).mono hE_sub_Ω).comp hsp0_cd.contDiffOn hsp0_maps
  have hZ0_cd : ∀ a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A.Z (spacetimePoint4 0 (spatialProj4 x)) a) E :=
    fun a => (A.periodic_flow.killing.smooth a).comp hsp0_cd.contDiffOn hsp0_maps
  have hW_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
        (spacetimePoint4 0 (spatialProj4 x))) E := by
    have hTZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => bilinForm4 (S₀.g (spacetimePoint4 0 (spatialProj4 x)))
          (stationaryVec4 (spacetimePoint4 0 (spatialProj4 x)))
          (A.Z (spacetimePoint4 0 (spatialProj4 x)))) E := by
      unfold bilinForm4
      exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (contDiffOn_const.mul (hg0_cd a b)).mul (hZ0_cd b)
    have hTT : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 stationaryVec4 S₀.g
          (spacetimePoint4 0 (spatialProj4 x))) E := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (contDiffOn_const.mul (hg0_cd a b)).mul contDiffOn_const
    have hZZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 A.Z S₀.g
          (spacetimePoint4 0 (spatialProj4 x))) E := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        ((hZ0_cd a).mul (hg0_cd a b)).mul (hZ0_cd b)
    exact (hTZ.pow 2).sub (hTT.mul hZZ)
  have hz_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => W_pot.z_Weyl (spatialProj4 x)) E :=
    contDiffOn_weylZ4 S A E_col G_tw D_out W_pot
  have hpair_maps : MapsTo
      (fun x : Vec4 =>
        (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)),
         W_pot.z_Weyl (spatialProj4 x)))
      E {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2} :=
    fun _ hx => orbitArea_add_z_Weyl_sq_pos_on_Q4 S A E_col G_tw D_out W_pot hx
  have hFX_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ekXFactorW G_tw.M
        (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        (W_pot.z_Weyl (spatialProj4 x))) E := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × ℝ => ekXFactorW G_tw.M p.1 p.2) ∘
        fun x : Vec4 =>
          (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)),
           W_pot.z_Weyl (spatialProj4 x))) E
    exact (contDiffOn_ekXFactorW G_tw.M_pos).comp (hW_cd.prodMk hz_cd) hpair_maps
  have hOm_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W)
        (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        (W_pot.z_Weyl (spatialProj4 x))) E := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × ℝ => ekOmegaW G_tw.M (D_out.ε_z * W_pot.a_W) p.1 p.2) ∘
        fun x : Vec4 =>
          (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)),
           W_pot.z_Weyl (spatialProj4 x))) E
    exact (contDiffOn_ekOmegaW G_tw.M_pos (D_out.ε_z * W_pot.a_W)).comp
      (hW_cd.prodMk hz_cd) hpair_maps
  have hZlow_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covectorLower4 S₀.g A.Z x μ) E :=
    ContDiffOn.sum fun ν _ =>
      ((S₀.vacuum.smooth μ ν).mono hE_sub_Ω).mul (A.periodic_flow.killing.smooth ν)
  exact hFX_cd.neg.mul (((S₀.vacuum.smooth 0 μ).mono hE_sub_Ω).sub (hOm_cd.mul hZlow_cd))

lemma weylTimeCovec4_stationaryFlow4_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    (s : ℝ) {x : Vec4} (hx : x ∈ S.toExterior.exteriorDomain) (μ : Fin 4) :
    weylTimeCovec4 S A E_col G_tw D_out W_pot (stationaryFlow4 s x) μ =
      weylTimeCovec4 S A E_col G_tw D_out W_pot x μ := by
  let S₀ := S.toExterior
  have hsp : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
    ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
  have hsx_E : stationaryFlow4 s x ∈ S₀.exteriorDomain := by
    change spatialProj4 (stationaryFlow4 s x) ∈ S₀.Q; rwa [hsp]
  have hg_st : S₀.g (stationaryFlow4 s x) = S₀.g x :=
    S₀.g_stationaryFlow4_eq s (S₀.Q_sub_Ω₃ hx)
  have hZ_st : A.Z (stationaryFlow4 s x) = A.Z x := by
    ext ν
    rw [← A.periodic_flow.flow_generator _ hsx_E ν,
        ← A.periodic_flow.flow_generator _ hx ν]
    have hfl : (fun τ : ℝ => A.Φ τ (stationaryFlow4 s x) ν) =
        fun τ : ℝ => A.Φ τ x ν + (s • basisVec4 0 : Vec4) ν := by
      ext τ
      rw [A.periodic_flow.flow_stationary τ s x hx, stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  unfold weylTimeCovec4 covectorLower4
  rw [hsp, hg_st, hZ_st]

lemma weylTimeCovec4_frame_pairings_offAxis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {x : Vec4} (hx : x ∈ offAxisExterior4 S A) :
    let α := weylTimeCovec4 S A E_col G_tw D_out W_pot x
    (∑ μ : Fin 4, α μ * stationaryVec4 x μ) = 1 ∧
    (∑ μ : Fin 4, α μ * weylVecRho4 S A E_col G_tw D_out W_pot x μ) = 0 ∧
    (∑ μ : Fin 4, α μ * weylVecZ4 S A E_col G_tw D_out W_pot x μ) = 0 ∧
    (∑ μ : Fin 4, α μ * A.Z x μ) = 0 := by
  intro α
  let S₀ := S.toExterior
  let q := spatialProj4 x
  let W := orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q)
  let ρ := Real.sqrt W
  let z := W_pot.z_Weyl q
  let a_KS := D_out.ε_z * W_pot.a_W
  obtain ⟨hx_E, hZx_ne⟩ := (mem_offAxisExterior4_iff S A x).mp hx
  have hW_pos : 0 < W := by
    have hx0_E : spacetimePoint4 0 q ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q).mpr hx.1
    exact ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hx.2).2
  have hW_ne : W ≠ 0 := ne_of_gt hW_pos
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hW_pos
  have hX_pos : 0 < ekErnstX G_tw.M ρ z := ekErnstX_pos G_tw.M_pos hρ_pos z
  have hX_ne : ekErnstX G_tw.M ρ z ≠ 0 := ne_of_gt hX_pos
  have hFX_eq : ekXFactorW G_tw.M W z = ekErnstX G_tw.M ρ z / W := by
    have h := ekErnstX_sqrt_eq_mul_ekXFactorW G_tw.M (le_of_lt hW_pos) z
    change ekErnstX G_tw.M ρ z = W * ekXFactorW G_tw.M W z at h
    field_simp [hW_ne]; linarith
  have hOm_eq : ekOmegaW G_tw.M a_KS W z = ekOmega G_tw.M a_KS ρ z :=
    (ekOmega_sqrt_eq_ekOmegaW G_tw.M a_KS (le_of_lt hW_pos) z).symm
  have hsym := (S₀.vacuum.lorentzian x (S₀.Q_sub_Ω₃ hx_E)).symm
  have hpair : ∀ v : Vec4,
      (∑ μ : Fin 4, α μ * v μ) =
        -ekXFactorW G_tw.M W z *
          (bilinForm4 (S₀.g x) (stationaryVec4 x) v -
            ekOmegaW G_tw.M a_KS W z * bilinForm4 (S₀.g x) (A.Z x) v) := by
    intro v
    have hT_v : (∑ μ : Fin 4, S₀.g x 0 μ * v μ) = bilinForm4 (S₀.g x) (stationaryVec4 x) v := by
      unfold bilinForm4 stationaryVec4
      simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_mul, zero_mul, add_zero]
    have hZ_v : (∑ μ : Fin 4, covectorLower4 S₀.g A.Z x μ * v μ) =
        bilinForm4 (S₀.g x) (A.Z x) v := by
      have hsym_apply : ∀ a b : Fin 4, S₀.g x a b = S₀.g x b a :=
        fun a b => hsym.apply b a
      unfold covectorLower4 bilinForm4
      simp only [Fin.sum_univ_four, hsym_apply]
      ring
    dsimp only [α, weylTimeCovec4]
    change (∑ μ : Fin 4,
        -ekXFactorW G_tw.M W z *
          (S₀.g x 0 μ - ekOmegaW G_tw.M a_KS W z * covectorLower4 S₀.g A.Z x μ) * v μ) = _
    calc ∑ μ : Fin 4,
          -ekXFactorW G_tw.M W z *
            (S₀.g x 0 μ - ekOmegaW G_tw.M a_KS W z * covectorLower4 S₀.g A.Z x μ) * v μ
        = -ekXFactorW G_tw.M W z *
            ((∑ μ : Fin 4, S₀.g x 0 μ * v μ) -
              ekOmegaW G_tw.M a_KS W z * (∑ μ : Fin 4, covectorLower4 S₀.g A.Z x μ * v μ)) := by
          simp only [Fin.sum_univ_four]; ring
      _ = _ := by rw [hT_v, hZ_v]
  obtain ⟨hZZ, hTZ, hTT⟩ := offAxis_killing_block_eq_ekErnst4 S A E_col G_tw D_out W_pot x hx_E hZx_ne
  change killingNorm4 A.Z S₀.g x = ekErnstX G_tw.M ρ z at hZZ
  change bilinForm4 (S₀.g x) (stationaryVec4 x) (A.Z x) =
    ekErnstX G_tw.M ρ z * ekOmega G_tw.M a_KS ρ z at hTZ
  change killingNorm4 stationaryVec4 S₀.g x =
    -W / ekErnstX G_tw.M ρ z + ekErnstX G_tw.M ρ z * (ekOmega G_tw.M a_KS ρ z) ^ 2 at hTT
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hVρT, hVzT, hVρZ, hVzZ, _, _, _⟩ :=
    weylVec_dirDeriv_and_gram_props4 S A E_col G_tw D_out W_pot hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpair (stationaryVec4 x), hFX_eq, hOm_eq,
        bilinForm4_symm hsym (A.Z x) (stationaryVec4 x)]
    change -(ekErnstX G_tw.M ρ z / W) *
        (killingNorm4 stationaryVec4 S₀.g x -
          ekOmega G_tw.M a_KS ρ z * bilinForm4 (S₀.g x) (stationaryVec4 x) (A.Z x)) = 1
    rw [hTT, hTZ]
    field_simp [hW_ne, hX_ne]; ring
  · rw [hpair, bilinForm4_symm hsym (stationaryVec4 x), bilinForm4_symm hsym (A.Z x),
        hVρT, hVρZ, mul_zero, sub_zero, mul_zero]
  · rw [hpair, bilinForm4_symm hsym (stationaryVec4 x), bilinForm4_symm hsym (A.Z x),
        hVzT, hVzZ, mul_zero, sub_zero, mul_zero]
  · rw [hpair (A.Z x), hOm_eq]
    change -ekXFactorW G_tw.M W z *
        (bilinForm4 (S₀.g x) (stationaryVec4 x) (A.Z x) -
          ekOmega G_tw.M a_KS ρ z * killingNorm4 A.Z S₀.g x) = 0
    rw [hTZ, hZZ]; ring
/-- Any covector field `α` on `offAxisExterior4 S A` whose pairings with the 4 Weyl frame vectors
`(stationaryVec4, weylVecRho4, weylVecZ4, A.Z)` match the `k`-th dual basis covector `δ_{k, ·}`
agrees locally around every `x₀ ∈ offAxisExterior4 S A` with `d((Ψ_loc_inv ·) k)` and is therefore
closed (`∂_a α_b = ∂_b α_a`) throughout `offAxisExterior4 S A`. -/
lemma covec_closed_of_weyl_frame_pairings4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    (k : Fin 4) {α : Vec4 → Vec4}
    (h0 : ∀ x ∈ offAxisExterior4 S A,
      (∑ μ : Fin 4, α x μ * stationaryVec4 x μ) = if k = 0 then 1 else 0)
    (h1 : ∀ x ∈ offAxisExterior4 S A,
      (∑ μ : Fin 4, α x μ * weylVecRho4 S A E_col G_tw D_out W_pot x μ) = if k = 1 then 1 else 0)
    (h2 : ∀ x ∈ offAxisExterior4 S A,
      (∑ μ : Fin 4, α x μ * weylVecZ4 S A E_col G_tw D_out W_pot x μ) = if k = 2 then 1 else 0)
    (h3 : ∀ x ∈ offAxisExterior4 S A,
      (∑ μ : Fin 4, α x μ * A.Z x μ) = if k = 3 then 1 else 0)
    {x₀ : Vec4} (hx₀ : x₀ ∈ offAxisExterior4 S A) (a b : Fin 4) :
    pderiv4 a (fun x => α x b) x₀ = pderiv4 b (fun x => α x a) x₀ := by
  let ρ₀ := weylRho4 S A x₀
  let z₀ := weylZ4 S A E_col G_tw D_out W_pot x₀
  let y₀ := mkVec4 0 ρ₀ z₀ 0
  obtain ⟨δ₂, ε₂, V_x, Ψ_loc, Ψ_loc_inv, _, _, _,
    _, hVx_open, hx₀_Vx, hVx_sub, hΨ_cd, hΨinv_cd, _, hΨinv_maps, hΨ_left, hΨ_right,
    _, _, hΨ_props⟩ :=
    exists_local_exact_weyl_chart4 S A E_col G_tw D_out W_pot hx₀
  let U_W := openCoordBox4 y₀ δ₂ ε₂ ε₂ δ₂
  have hUW_open : IsOpen U_W := isOpen_openCoordBox4 y₀ δ₂ ε₂ ε₂ δ₂
  let f_loc : Vec4 → ℝ := fun x => (Ψ_loc_inv x) k
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_loc V_x :=
    (coordCLM4 k).contDiff.comp_contDiffOn hΨinv_cd
  have h1_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h2_le_top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hα_eq_df : ∀ x ∈ V_x, ∀ μ : Fin 4, α x μ = pderiv4 μ f_loc x := by
    intro x hx_V
    have hx_off : x ∈ offAxisExterior4 S A := hVx_sub hx_V
    let y := Ψ_loc_inv x
    have hy_UW : y ∈ U_W := hΨinv_maps hx_V
    have hΨy : Ψ_loc y = x := hΨ_right x hx_V
    let E_mat := weylFrameMat4 S A E_col G_tw D_out W_pot x
    have hE_unit : IsUnit E_mat.det :=
      (weylFrameMat4_gram_and_isUnit4 S A E_col G_tw D_out W_pot hx_off).2
    have hEt_unit : IsUnit E_mat.transpose.det := by rwa [Matrix.det_transpose]
    have hJ_eq_E : jacobianMat4 Ψ_loc y = E_mat := by
      obtain ⟨_, _, hc0, hc1, hc2, hc3⟩ := hΨ_props y hy_UW
      rw [hΨy] at hc0 hc1 hc2 hc3
      ext μ j
      have hcol : (jacobianMat4 Ψ_loc y).mulVec (basisVec4 j) μ = jacobianMat4 Ψ_loc y μ j := by
        simp only [Matrix.mulVec, dotProduct, basisVec4_apply, Fin.sum_univ_four]
        fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      rw [← hcol]
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, E_mat, weylFrameMat4,
          Matrix.of_apply]
      · exact congr_fun hc0 μ
      · exact congr_fun hc1 μ
      · exact congr_fun hc2 μ
      · exact congr_fun hc3 μ
    have hf_d : DifferentiableAt ℝ f_loc x :=
      ((hf_cd.contDiffAt (hVx_open.mem_nhds hx_V)).of_le h1_le_top).differentiableAt one_ne_zero
    have hΨ_d : DifferentiableAt ℝ Ψ_loc y :=
      ((hΨ_cd.contDiffAt (hUW_open.mem_nhds hy_UW)).of_le h1_le_top).differentiableAt one_ne_zero
    have hev_id : (f_loc ∘ Ψ_loc) =ᶠ[nhds y] coordCLM4 k := by
      filter_upwards [hUW_open.mem_nhds hy_UW] with w hw
      change (Ψ_loc_inv (Ψ_loc w)) k = w k
      rw [hΨ_left w hw]
    have hEt_eq : E_mat.transpose.mulVec (α x) =
        E_mat.transpose.mulVec (fun ν => pderiv4 ν f_loc x) := by
      ext j
      have hlhs : (E_mat.transpose.mulVec (α x)) j = if k = j then 1 else 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, E_mat, weylFrameMat4,
            Matrix.of_apply]
        · exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans (h0 x hx_off)
        · exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans (h1 x hx_off)
        · exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans (h2 x hx_off)
        · exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans (h3 x hx_off)
      have hrhs : (E_mat.transpose.mulVec (fun ν => pderiv4 ν f_loc x)) j =
          if k = j then 1 else 0 := by
        have hch := pderiv4_comp_vec4 (hΨy.symm ▸ hf_d) hΨ_d j
        rw [hΨy, hJ_eq_E] at hch
        change pderiv4 j (f_loc ∘ Ψ_loc) y = _ at hch
        have hp_id : pderiv4 j (f_loc ∘ Ψ_loc) y = if k = j then 1 else 0 := by
          rw [pderiv4_eq_of_eventuallyEq hev_id j]
          unfold pderiv4; rw [(coordCLM4 k).fderiv]
          simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply]
        rw [hp_id] at hch
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans hch.symm
      exact hlhs.trans hrhs.symm
    have hvec_eq : α x = (fun ν => pderiv4 ν f_loc x) := by
      have h := congr_arg (E_mat.transpose⁻¹).mulVec hEt_eq
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hEt_unit, Matrix.one_mulVec, Matrix.one_mulVec] at h
    exact congr_fun hvec_eq
  have hev_b : (fun x => α x b) =ᶠ[nhds x₀] pderiv4 b f_loc := by
    filter_upwards [hVx_open.mem_nhds hx₀_Vx] with x hx using hα_eq_df x hx b
  have hev_a : (fun x => α x a) =ᶠ[nhds x₀] pderiv4 a f_loc := by
    filter_upwards [hVx_open.mem_nhds hx₀_Vx] with x hx using hα_eq_df x hx a
  rw [pderiv4_eq_of_eventuallyEq hev_b a, pderiv4_eq_of_eventuallyEq hev_a b]
  exact pderiv4_comm a b ((hf_cd.contDiffAt (hVx_open.mem_nhds hx₀_Vx)).of_le h2_le_top)

/-- Global `C^∞` Weyl time calibration `τ_glob : S.toExterior.Q → ℝ` (`τ_glob q_* = 0` at
`q_* = D_out.Φ_align ![2 * D_out.R_out, 0, 0]`) whose 4D lift `t_W_glob(x) = x 0 + τ_glob(π(x))`
has gradient `weylTimeCovec4` everywhere on `S.toExterior.exteriorDomain`, is `stationaryFlow4`-
equivariant and `A.Φ`-invariant on `S.toExterior.exteriorDomain`, and is constant along both
horizontal Weyl flows `(flow_Uρ, flow_z)` on `offAxisExterior4 S A`. -/
theorem exists_global_weyl_time_potential4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {flow_Uρ flow_z : ℝ → Vec4 → Vec4}
    (hUρ_maps : ∀ s : ℝ, ∀ x ∈ offAxisExterior4 S A, flow_Uρ s x ∈ offAxisExterior4 S A)
    (hz_maps : ∀ t : ℝ, ∀ x ∈ offAxisExterior4 S A, flow_z t x ∈ offAxisExterior4 S A)
    (hUρ_zero : ∀ x ∈ offAxisExterior4 S A, flow_Uρ 0 x = x)
    (hz_zero : ∀ x ∈ offAxisExterior4 S A, flow_z 0 x = x)
    (hUρ_ode : ∀ s : ℝ, ∀ x ∈ offAxisExterior4 S A, ∀ μ : Fin 4,
      HasDerivAt (fun τ => flow_Uρ τ x μ)
        (weylLogVecRho4 S A E_col G_tw D_out W_pot (flow_Uρ s x) μ) s)
    (hz_ode : ∀ t : ℝ, ∀ x ∈ offAxisExterior4 S A, ∀ μ : Fin 4,
      HasDerivAt (fun τ => flow_z τ x μ)
        (weylVecZ4 S A E_col G_tw D_out W_pot (flow_z t x) μ) t) :
    let q_star : Vec3 := D_out.Φ_align ![2 * D_out.R_out, 0, 0]
    ∃ τ_glob : Vec3 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) τ_glob S.toExterior.Q ∧
      τ_glob q_star = 0 ∧
      let t_W_glob : Vec4 → ℝ := fun x => x 0 + τ_glob (spatialProj4 x)
      ContDiffOn ℝ (⊤ : ℕ∞) t_W_glob S.toExterior.exteriorDomain ∧
      (∀ x ∈ S.toExterior.exteriorDomain, ∀ μ : Fin 4,
        pderiv4 μ t_W_glob x = weylTimeCovec4 S A E_col G_tw D_out W_pot x μ) ∧
      (∀ (s : ℝ), ∀ x ∈ S.toExterior.exteriorDomain,
        t_W_glob (stationaryFlow4 s x) = t_W_glob x + s) ∧
      (∀ (θ : ℝ), ∀ x ∈ S.toExterior.exteriorDomain,
        t_W_glob (A.Φ θ x) = t_W_glob x) ∧
      (∀ (s : ℝ), ∀ x ∈ offAxisExterior4 S A,
        t_W_glob (flow_Uρ s x) = t_W_glob x) ∧
      (∀ (t : ℝ), ∀ x ∈ offAxisExterior4 S A,
        t_W_glob (flow_z t x) = t_W_glob x) := by
  intro q_star
  let S₀ := S.toExterior
  let E := S₀.exteriorDomain
  let α_t := weylTimeCovec4 S A E_col G_tw D_out W_pot
  have hE_open : IsOpen E := isOpen_stationaryCylinder4 S₀.isOpen_Q
  have h1_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  -- 1. `α_t x 0 = 1` and `∂_a (α_t · b) = ∂_b (α_t · a)` on all of `E` by off-axis density:
  have hα0_off : ∀ x ∈ offAxisExterior4 S A, α_t x 0 = 1 := by
    intro x hx
    obtain ⟨h0, _, _, _⟩ := weylTimeCovec4_frame_pairings_offAxis4 S A E_col G_tw D_out W_pot hx
    unfold stationaryVec4 at h0
    simpa only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero] using h0
  have hα0_E : ∀ x ∈ E, α_t x 0 = 1 :=
    eq_on_exteriorDomain_of_continuousOn_and_eq_offAxis4 S A E_col
      (contDiffOn_weylTimeCovec4 S A E_col G_tw D_out W_pot 0).continuousOn
      continuousOn_const hα0_off
  have hα_closed_off : ∀ x ∈ offAxisExterior4 S A, ∀ a b : Fin 4,
      pderiv4 a (fun y => α_t y b) x = pderiv4 b (fun y => α_t y a) x := fun x hx a b =>
    covec_closed_of_weyl_frame_pairings4 S A E_col G_tw D_out W_pot 0
      (fun y hy => by
        simp only [↓reduceIte]
        exact (weylTimeCovec4_frame_pairings_offAxis4 S A E_col G_tw D_out W_pot hy).1)
      (fun y hy => by
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
        exact (weylTimeCovec4_frame_pairings_offAxis4 S A E_col G_tw D_out W_pot hy).2.1)
      (fun y hy => by
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
        exact (weylTimeCovec4_frame_pairings_offAxis4 S A E_col G_tw D_out W_pot hy).2.2.1)
      (fun y hy => by
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
        exact (weylTimeCovec4_frame_pairings_offAxis4 S A E_col G_tw D_out W_pot hy).2.2.2)
      hx a b
  have hα_closed_E : ∀ x ∈ E, ∀ a b : Fin 4,
      pderiv4 a (fun y => α_t y b) x = pderiv4 b (fun y => α_t y a) x := fun x hx a b =>
    eq_on_exteriorDomain_of_continuousOn_and_eq_offAxis4 S A E_col
      (contDiffOn_pderiv4_top a hE_open
        (contDiffOn_weylTimeCovec4 S A E_col G_tw D_out W_pot b)).continuousOn
      (contDiffOn_pderiv4_top b hE_open
        (contDiffOn_weylTimeCovec4 S A E_col G_tw D_out W_pot a)).continuousOn
      (fun y hy => hα_closed_off y hy a b) x hx
  -- 2. Integrate the spatial closed 1-form `η_t q i := α_t (0, q) i.succ` on `S₀.Q = Ψ₃ '' exteriorBall3 1`:
  let η_t : Vec3 → Vec3 := fun q i => α_t (spacetimePoint4 0 q) i.succ
  have hη_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => η_t q i) S₀.Q := fun i =>
    (contDiffOn_weylTimeCovec4 S A E_col G_tw D_out W_pot i.succ).comp
      contDiff_spacetimePoint4_zero.contDiffOn
      fun _ hq => (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hq
  have hη_closed : ∀ q ∈ S₀.Q, ∀ i j : Fin 3,
      pderiv3 i (fun q' => η_t q' j) q = pderiv3 j (fun q' => η_t q' i) q := by
    intro q hq i j
    have hx0 : spacetimePoint4 0 q ∈ E :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q).mpr hq
    have hdiff : ∀ c : Fin 3,
        DifferentiableAt ℝ (fun x => α_t x c.succ) (spacetimePoint4 0 q) := fun c =>
      (((contDiffOn_weylTimeCovec4 S A E_col G_tw D_out W_pot c.succ).contDiffAt
        (hE_open.mem_nhds hx0)).of_le h1_le_top).differentiableAt one_ne_zero
    dsimp only [η_t]
    rw [pderiv3_comp_spacetimePoint4_zero (hdiff j) i,
        pderiv3_comp_spacetimePoint4_zero (hdiff i) j]
    exact hα_closed_E (spacetimePoint4 0 q) hx0 i.succ j.succ
  let om3 : Vec3 → Vec3 →L[ℝ] ℝ := vecOneFormCLM3 η_t
  have hω₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) om3 S₀.Q := contDiffOn_vecOneFormCLM3 hη_cd
  have hω₃_symm : ∀ q ∈ S₀.Q, ∀ u v : Vec3, fderiv ℝ om3 q u v = fderiv ℝ om3 q v u :=
    fun _ hq u v => fderiv_vecOneFormCLM3_symm S₀.isOpen_Q hη_cd hη_closed hq u v
  have h1_sub_rin : exteriorBall3 1 ⊆ exteriorBall3 S₀.r_in := S₀.exteriorBall3_one_sub_r_in
  have hΨ_cd_Q : ContDiffOn ℝ (⊤ : ℕ∞) S₀.Ψ₃ (exteriorBall3 1) :=
    S₀.contDiffOn_Ψ₃.mono h1_sub_rin
  have hΨ_maps_Q : MapsTo S₀.Ψ₃ (exteriorBall3 1) S₀.Q := by
    rw [S₀.Q_eq_image]; exact Set.mapsTo_image _ _
  have hΨ_inv_cd_Q : ContDiffOn ℝ (⊤ : ℕ∞) S₀.Ψ₃_inv S₀.Q :=
    S₀.contDiffOn_Ψ₃_inv.mono S₀.Q_sub_Ω₃
  have hΨ_inv_maps_Q : MapsTo S₀.Ψ₃_inv S₀.Q (exteriorBall3 1) := by
    intro q hq
    rw [S₀.Q_eq_image] at hq
    rcases hq with ⟨u, hu, rfl⟩
    rwa [S₀.Ψ₃_left_inv u (h1_sub_rin hu)]
  have hΨ_right_Q : ∀ q ∈ S₀.Q, S₀.Ψ₃ (S₀.Ψ₃_inv q) = q :=
    fun q hq => S₀.Ψ₃_right_inv q (S₀.Q_sub_Ω₃ hq)
  let β_1 : Vec3 → Vec3 →L[ℝ] ℝ := pullbackOneForm3 S₀.Ψ₃ om3
  have hβ_cd : ContDiffOn ℝ (⊤ : ℕ∞) β_1 (exteriorBall3 1) :=
    contDiffOn_pullbackOneForm3 (isOpen_exteriorBall3 1) S₀.isOpen_Q
      hΨ_maps_Q hΨ_cd_Q hω₃_cd
  have hβ_symm : ∀ u ∈ exteriorBall3 1, ∀ x y : Vec3,
      fderiv ℝ β_1 u x y = fderiv ℝ β_1 u y x :=
    fun _ hu x y =>
      fderiv_pullbackOneForm3_symm (isOpen_exteriorBall3 1) S₀.isOpen_Q
        hΨ_maps_Q hΨ_cd_Q hω₃_cd hω₃_symm hu x y
  obtain ⟨Φ_pot, -, hΦ_pot_hd⟩ :=
    exists_smooth_potential_on_exteriorBall3 zero_lt_one hβ_cd hβ_symm
  obtain ⟨hτ_raw_cd, hτ_raw_hd⟩ :=
    pushforward_primitive_of_pullbackOneForm3 (isOpen_exteriorBall3 1) S₀.isOpen_Q
      hΨ_cd_Q hΨ_inv_cd_Q hΨ_inv_maps_Q hΨ_right_Q hω₃_cd hΦ_pot_hd
  let τ_raw : Vec3 → ℝ := fun q => Φ_pot (S₀.Ψ₃_inv q)
  let τ_glob : Vec3 → ℝ := fun q => τ_raw q - τ_raw q_star
  have hτ_cd : ContDiffOn ℝ (⊤ : ℕ∞) τ_glob S₀.Q := hτ_raw_cd.sub contDiffOn_const
  have hτ_qstar : τ_glob q_star = 0 := sub_self _
  let t_W_glob : Vec4 → ℝ := fun x => x 0 + τ_glob (spatialProj4 x)
  have ht_cd : ContDiffOn ℝ (⊤ : ℕ∞) t_W_glob E :=
    (coordCLM4 0).contDiff.contDiffOn.add
      (hτ_cd.comp contDiff_spatialProj4.contDiffOn fun _ hx => hx)
  have ht_p4 : ∀ x ∈ E, ∀ μ : Fin 4, pderiv4 μ t_W_glob x = α_t x μ := by
    intro x hx μ
    have hq : spatialProj4 x ∈ S₀.Q := hx
    have hproj_clm : HasFDerivAt spatialProj4
        (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) x := by
      rw [hasFDerivAt_pi]; intro j; exact (coordCLM4 j.succ).hasFDerivAt
    have hτ_hd_q : HasFDerivAt τ_glob (om3 (spatialProj4 x)) (spatialProj4 x) :=
      (hτ_raw_hd (spatialProj4 x) hq).sub_const (τ_raw q_star)
    have hcomp4 : HasFDerivAt t_W_glob
        ((coordCLM4 0) + (om3 (spatialProj4 x)).comp
          (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ)) x := by
      have h1 := (coordCLM4 0).hasFDerivAt (x := x)
      have h2 := hτ_hd_q.comp x hproj_clm
      exact h1.fun_add h2
    unfold pderiv4
    rw [hcomp4.fderiv, _root_.add_apply, ContinuousLinearMap.comp_apply]
    refine Fin.cases ?_ ?_ μ
    · have h0 : (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (basisVec4 0) = 0 := by
        ext j
        fin_cases j <;> rfl
      rw [h0, map_zero, add_zero, hα0_E x hx]
      simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply, ↓reduceIte]
    · intro i
      have hi0 : (coordCLM4 0) (basisVec4 i.succ) = 0 := by
        fin_cases i <;> rfl
      have hi : (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (basisVec4 i.succ) =
          basisVec3 i := by
        ext j; simp only [ContinuousLinearMap.pi_apply, coordCLM4,
          ContinuousLinearMap.proj_apply, basisVec4_apply, basisVec3_apply, Fin.succ_inj]
      rw [hi0, zero_add, hi, vecOneFormCLM3_basisVec3]
      dsimp only [η_t]
      have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
        ext ν; cases ν using Fin.cases <;>
          simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
            Fin.cases_zero, Fin.cases_succ, zero_add]
      have hx0 : spacetimePoint4 0 (spatialProj4 x) ∈ E :=
        (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hq
      conv_rhs => rw [hst]
      exact (weylTimeCovec4_stationaryFlow4_eq S A E_col G_tw D_out W_pot (x 0) hx0 i.succ).symm
  have ht_st : ∀ (s : ℝ), ∀ x ∈ E, t_W_glob (stationaryFlow4 s x) = t_W_glob x + s := by
    intro s x _
    have hsp : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
      ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
    dsimp only [t_W_glob]
    have h0 : (stationaryFlow4 s x) 0 = x 0 + s := rfl
    rw [h0, hsp]; ring
  -- Helper: constancy of `t_W_glob` along any integral curve in `offAxisExterior4 S A` of a vector
  -- field `V` orthogonal to `α_t`:
  have ht_const_along : ∀ {V : VecField4} {Φ : ℝ → Vec4 → Vec4},
      (∀ r : ℝ, ∀ x ∈ offAxisExterior4 S A, Φ r x ∈ offAxisExterior4 S A) →
      (∀ x ∈ offAxisExterior4 S A, Φ 0 x = x) →
      (∀ r : ℝ, ∀ x ∈ offAxisExterior4 S A, ∀ μ : Fin 4,
        HasDerivAt (fun τ => Φ τ x μ) (V (Φ r x) μ) r) →
      (∀ y ∈ offAxisExterior4 S A, (∑ μ : Fin 4, α_t y μ * V y μ) = 0) →
      ∀ (r : ℝ), ∀ x ∈ offAxisExterior4 S A, t_W_glob (Φ r x) = t_W_glob x := by
    intro V Φ hmaps hzero hode horth r x hx
    have hd0 : ∀ s ∈ Icc (min 0 r) (max 0 r), HasDerivAt (fun τ => t_W_glob (Φ τ x)) 0 s := by
      intro s _
      have hy_off : Φ s x ∈ offAxisExterior4 S A := hmaps s x hx
      have ht_d : DifferentiableAt ℝ t_W_glob (Φ s x) :=
        ((ht_cd.contDiffAt (hE_open.mem_nhds hy_off.1)).of_le h1_le_top).differentiableAt
          one_ne_zero
      have hc := ht_d.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_vec4_of_coords (hode s x hx))
      rw [← dirDeriv4_eq_fderiv_apply4] at hc
      have hval : dirDeriv4 t_W_glob (Φ s x) (V (Φ s x)) = 0 := by
        unfold dirDeriv4
        have hsum : (∑ μ : Fin 4, V (Φ s x) μ * pderiv4 μ t_W_glob (Φ s x)) =
            ∑ μ : Fin 4, α_t (Φ s x) μ * V (Φ s x) μ := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [ht_p4 (Φ s x) hy_off.1 μ, mul_comm]
        rw [hsum, horth (Φ s x) hy_off]
      rwa [hval] at hc
    have heq := eq_of_hasDerivAt_zero_on_Icc (min_le_left 0 r) (le_max_left 0 r) hd0
      r ⟨min_le_right 0 r, le_max_right 0 r⟩
    rwa [hzero x hx] at heq
  have ht_Uρ : ∀ (s : ℝ), ∀ x ∈ offAxisExterior4 S A, t_W_glob (flow_Uρ s x) = t_W_glob x :=
    ht_const_along hUρ_maps hUρ_zero hUρ_ode fun y hy => by
      unfold weylLogVecRho4
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ μ : Fin 4, α_t y μ * (weylRho4 S A y * weylVecRho4 S A E_col G_tw D_out W_pot y μ)
          = weylRho4 S A y *
              ∑ μ : Fin 4, α_t y μ * weylVecRho4 S A E_col G_tw D_out W_pot y μ := by
            simp only [Fin.sum_univ_four]; ring
        _ = 0 := by
            rw [(weylTimeCovec4_frame_pairings_offAxis4 S A E_col G_tw D_out W_pot hy).2.1,
                mul_zero]
  have ht_z : ∀ (t : ℝ), ∀ x ∈ offAxisExterior4 S A, t_W_glob (flow_z t x) = t_W_glob x :=
    ht_const_along hz_maps hz_zero hz_ode fun y hy =>
      (weylTimeCovec4_frame_pairings_offAxis4 S A E_col G_tw D_out W_pot hy).2.2.1
  have ht_φ_off : ∀ (θ : ℝ), ∀ x ∈ offAxisExterior4 S A, t_W_glob (A.Φ θ x) = t_W_glob x :=
    fun θ x hx =>
      ht_const_along
        (fun r y hy => offAxisExterior4_axialFlow_maps S A r hy)
        (fun y hy => A.periodic_flow.flow_zero y hy.1)
        (fun r y hy μ => A.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow hE_open hy.1 r μ)
        (fun y hy =>
          (weylTimeCovec4_frame_pairings_offAxis4 S A E_col G_tw D_out W_pot hy).2.2.2)
        θ x hx
  have ht_φ : ∀ (θ : ℝ), ∀ x ∈ E, t_W_glob (A.Φ θ x) = t_W_glob x := by
    intro θ
    have hΦθ_cont : ContinuousOn (A.Φ θ) E :=
      continuousOn_pi.mpr fun μ =>
        (A.periodic_flow.flow_smooth μ).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun y hy => ⟨trivial, hy⟩
    exact eq_on_exteriorDomain_of_continuousOn_and_eq_offAxis4 S A E_col
      (ht_cd.continuousOn.comp hΦθ_cont fun y hy => A.periodic_flow.flow_maps θ y hy)
      ht_cd.continuousOn (ht_φ_off θ)
  exact ⟨τ_glob, hτ_cd, hτ_qstar, ht_cd, ht_p4, ht_st, ht_φ, ht_Uρ, ht_z⟩


lemma surjOn_weylToCyl4_offAxis :
    SurjOn weylToCyl4 weylHalfSpace4 {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2} := by
  intro u hu
  have hpos : 0 < (u 1) ^ 2 + (u 2) ^ 2 := hu
  let r := Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  let c : ℂ := ⟨u 1, u 2⟩
  have hnorm_c : ‖c‖ = r := by
    rw [Complex.norm_def, Complex.normSq_mk]
    dsimp only [r]; ring_nf
  let θ := Complex.arg c
  have hcos : r * Real.cos θ = u 1 := by
    rw [← hnorm_c]; exact Complex.norm_mul_cos_arg c
  have hsin : r * Real.sin θ = u 2 := by
    rw [← hnorm_c]; exact Complex.norm_mul_sin_arg c
  refine ⟨mkVec4 (u 0) r (u 3) θ, hr_pos, ?_⟩
  ext μ; fin_cases μ <;>
    simp only [weylToCyl4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hcos, hsin]

private lemma jacobianMat4_weylToCyl4_isUnit
    {y : Vec4} (hy : y ∈ weylHalfSpace4) :
    IsUnit (jacobianMat4 weylToCyl4 y).det := by
  have hρ : 0 < y 1 := hy
  have hc0 : DifferentiableAt ℝ (fun w : Vec4 => w 0) y := (coordCLM4 0).differentiableAt
  have hc1 : DifferentiableAt ℝ (fun w : Vec4 => w 1) y := (coordCLM4 1).differentiableAt
  have hc2 : DifferentiableAt ℝ (fun w : Vec4 => w 2) y := (coordCLM4 2).differentiableAt
  have hc3 : DifferentiableAt ℝ (fun w : Vec4 => w 3) y := (coordCLM4 3).differentiableAt
  have hcos_d : DifferentiableAt ℝ (fun w : Vec4 => Real.cos (w 3)) y :=
    (Real.differentiable_cos.differentiableAt).comp y hc3
  have hsin_d : DifferentiableAt ℝ (fun w : Vec4 => Real.sin (w 3)) y :=
    (Real.differentiable_sin.differentiableAt).comp y hc3
  have hp_cos : ∀ ν : Fin 4,
      pderiv4 ν (fun w : Vec4 => Real.cos (w 3)) y =
        if ν = 3 then -Real.sin (y 3) else 0 := by
    intro ν
    unfold pderiv4
    change (fderiv ℝ (Real.cos ∘ coordCLM4 3) y) (basisVec4 ν) =
      if ν = 3 then -Real.sin (y 3) else 0
    rw [((Real.hasDerivAt_cos (y 3)).hasFDerivAt.comp y (coordCLM4 3).hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
    simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, one_smul, zero_smul]
  have hp_sin : ∀ ν : Fin 4,
      pderiv4 ν (fun w : Vec4 => Real.sin (w 3)) y =
        if ν = 3 then Real.cos (y 3) else 0 := by
    intro ν
    unfold pderiv4
    change (fderiv ℝ (Real.sin ∘ coordCLM4 3) y) (basisVec4 ν) =
      if ν = 3 then Real.cos (y 3) else 0
    rw [((Real.hasDerivAt_sin (y 3)).hasFDerivAt.comp y (coordCLM4 3).hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
    simp only [coordCLM4, ContinuousLinearMap.proj_apply, basisVec4_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, one_smul, zero_smul]
  have hJ : jacobianMat4 weylToCyl4 y =
      Matrix.of (tab4
        (tab4 1 0 0 0)
        (tab4 0 (Real.cos (y 3)) 0 (-y 1 * Real.sin (y 3)))
        (tab4 0 (Real.sin (y 3)) 0 (y 1 * Real.cos (y 3)))
        (tab4 0 0 1 0)) := by
    ext μ ν
    unfold jacobianMat4
    dsimp only [Matrix.of_apply]
    fin_cases μ
    · simp only [Fin.zero_eta, weylToCyl4, mkVec4_zero, tab4_zero, pderiv4_coord]
      fin_cases ν <;> rfl
    · simp only [Fin.mk_one, weylToCyl4, mkVec4_one, tab4_one]
      rw [pderiv4_mul hc1 hcos_d ν, hp_cos ν]
      fin_cases ν <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pderiv4_coord, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, tab4_zero, tab4_one, tab4_two, tab4_three] <;>
        ring
    · simp only [Fin.reduceFinMk, weylToCyl4, mkVec4_two, tab4_two]
      rw [pderiv4_mul hc1 hsin_d ν, hp_sin ν]
      fin_cases ν <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pderiv4_coord, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, tab4_zero, tab4_one, tab4_two, tab4_three] <;>
        ring
    · simp only [Fin.reduceFinMk, weylToCyl4, mkVec4_three, tab4_three, pderiv4_coord]
      fin_cases ν <;> rfl
  have hdet : (jacobianMat4 weylToCyl4 y).det = -(y 1) := by
    rw [hJ, det_fin4_expand]
    simp only [Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three]
    linear_combination -(y 1) * Real.cos_sq_add_sin_sq (y 3)
  rw [isUnit_iff_ne_zero, hdet]
  linarith

/-- Branch-cut-free global `C^∞` off-axis cylindrical-Weyl diffeomorphism
`Ψ_cyl_inv_off : offAxisExterior4 S A ≃ {u ∈ ℝ⁴ | 0 < u₁² + u₂²}` with `C^∞` inverse `Ψ_cyl_off`,
`(stationaryFlow4, axialFlow4)`-equivariance, `(t_W_glob, weylZ4)` components `(0, 3)`, radial norm
`(u₁² + u₂²) = W₃`, and metric pullback `ekWeylMetric4` / `kerrSchildKerrMetric4`. -/
theorem exists_offAxis_weylCyl_diffeomorphism4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    let S₀ := S.toExterior
    let E_off := offAxisExterior4 S A
    let U_cyl_off : Set Vec4 := {u : Vec4 | 0 < (u 1) ^ 2 + (u 2) ^ 2}
    let a_KS : ℝ := D_out.ε_z * W_pot.a_W
    ∃ (τ_glob : Vec3 → ℝ) (Ψ_cyl_inv_off Ψ_cyl_off : Vec4 → Vec4),
      ContDiffOn ℝ (⊤ : ℕ∞) τ_glob S₀.Q ∧
      (∀ x ∈ S₀.exteriorDomain, ∀ μ : Fin 4,
        pderiv4 μ (fun w => w 0 + τ_glob (spatialProj4 w)) x =
          weylTimeCovec4 S A E_col G_tw D_out W_pot x μ) ∧
      (∀ θ : ℝ, ∀ x ∈ S₀.exteriorDomain,
        (A.Φ θ x) 0 + τ_glob (spatialProj4 (A.Φ θ x)) = x 0 + τ_glob (spatialProj4 x)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl_inv_off E_off ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl_off U_cyl_off ∧
      MapsTo Ψ_cyl_inv_off E_off U_cyl_off ∧
      MapsTo Ψ_cyl_off U_cyl_off E_off ∧
      (∀ x ∈ E_off, Ψ_cyl_off (Ψ_cyl_inv_off x) = x) ∧
      (∀ u ∈ U_cyl_off, Ψ_cyl_inv_off (Ψ_cyl_off u) = u) ∧
      (∀ x ∈ E_off,
        (Ψ_cyl_inv_off x) 0 = x 0 + τ_glob (spatialProj4 x) ∧
        (Ψ_cyl_inv_off x) 3 = W_pot.z_Weyl (spatialProj4 x) ∧
        ((Ψ_cyl_inv_off x) 1) ^ 2 + ((Ψ_cyl_inv_off x) 2) ^ 2 = (weylRho4 S A x) ^ 2) ∧
      (∀ s : ℝ, ∀ x ∈ E_off,
        Ψ_cyl_inv_off (stationaryFlow4 s x) = stationaryFlow4 s (Ψ_cyl_inv_off x)) ∧
      (∀ θ : ℝ, ∀ x ∈ E_off,
        Ψ_cyl_inv_off (A.Φ θ x) = axialFlow4 θ (Ψ_cyl_inv_off x)) ∧
      (∀ y ∈ weylHalfSpace4,
        Ψ_cyl_inv_off (Ψ_cyl_off (weylToCyl4 y)) = weylToCyl4 y ∧
        jacobianMat4 (Ψ_cyl_off ∘ weylToCyl4) y =
          weylFrameMat4 S A E_col G_tw D_out W_pot (Ψ_cyl_off (weylToCyl4 y))) ∧
      (∀ x ∈ E_off,
        pullbackSym2_4 (weylCylToKerrSchild4 G_tw.M a_KS ∘ Ψ_cyl_inv_off)
          (kerrSchildKerrMetric4 G_tw.M a_KS) x = S₀.g x) := by
  intro S₀ E_off U_cyl_off a_KS
  have hE_open : IsOpen E_off := isOpen_offAxisExterior4 S A
  have hUcyl_open : IsOpen U_cyl_off :=
    isOpen_Ioi.preimage (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2))
  have h1_le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  obtain ⟨flow_Uρ, flow_z, hUρ_cd, hz_cd, hUρ_maps, hz_maps, hUρ_zero, hz_zero,
    hUρ_add, hz_add, hUρ_ode, hz_ode, hUρ_coords, hz_coords,
    hUρ_st, hz_st, hcomm_Uρ_z, hcomm_Uρ_φ, hcomm_z_φ⟩ :=
    exists_weyl_complete_commuting_flows4 S A E_col G_tw D_out W_pot
  obtain ⟨τ_glob, hτ_cd, hτ_qstar, ht_cd, ht_p4, ht_st, ht_φ, ht_Uρ, ht_z⟩ :=
    exists_global_weyl_time_potential4 S A E_col G_tw D_out W_pot
      hUρ_maps hz_maps hUρ_zero hz_zero hUρ_ode hz_ode
  let t_W_glob : Vec4 → ℝ := fun x => x 0 + τ_glob (spatialProj4 x)
  -- 1. Basepoint `x_star = (0, q_star) ∈ E_off` at `R_star = 2 * D_out.R_out`:
  let R_star : ℝ := 2 * D_out.R_out
  have hRout_pos : 0 < D_out.R_out := lt_of_lt_of_le zero_lt_one D_out.R_out_ge_one
  have hRstar_pos : 0 < R_star := by dsimp only [R_star]; positivity
  have hRstar_ne : R_star ≠ 0 := ne_of_gt hRstar_pos
  let w_star : Vec3 := ![R_star, 0, 0]
  have hw_star_ext : w_star ∈ exteriorBall3 D_out.R_out := by
    change D_out.R_out ^ 2 < euclidNormSq3 w_star
    unfold euclidNormSq3
    simp only [w_star, R_star, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_pos_of_pos hRout_pos]
  let q_star : Vec3 := D_out.Φ_align w_star
  have hq_star_Qout : q_star ∈ D_out.Q_out := D_out.Φ_align_maps hw_star_ext
  have hq_star_Q : q_star ∈ S₀.Q := S.Q_end_sub_Q (D_out.Q_out_sub_Q_end hq_star_Qout)
  have hq_star_off : q_star ∈ offAxisQ4 S A := by
    refine ⟨hq_star_Q, fun hZ0 => ?_⟩
    have hax := (D_out.axis_iff w_star hw_star_ext).mp hZ0
    have hw0 : w_star 0 = R_star := rfl
    linarith [hax.1, hw0, hRstar_pos]
  let x_star : Vec4 := spacetimePoint4 0 q_star
  have hx_star_off : x_star ∈ E_off := hq_star_off
  let ρ_star : ℝ := weylRho4 S A x_star
  have hρ_star_pos : 0 < ρ_star := weylRho4_pos_offAxis S A hx_star_off
  have hρ_star_ne : ρ_star ≠ 0 := ne_of_gt hρ_star_pos
  let z_star : ℝ := weylZ4 S A E_col G_tw D_out W_pot x_star
  have ht_xstar : t_W_glob x_star = 0 := by
    dsimp only [t_W_glob, x_star]
    simp only [spacetimePoint4, Fin.cases_zero, spatialProj4_spacetimePoint4, zero_add]
    exact hτ_qstar
  -- 2. Polar 4-flow action `Ψ_orb x₀ y` on `weylHalfSpace4`, Jacobian `weylFrameMat4`, & transitivity:
  let Ψ_orb : Vec4 → Vec4 → Vec4 := fun x₀ y =>
    flow_z (y 2 - weylZ4 S A E_col G_tw D_out W_pot x₀)
      (flow_Uρ (Real.log (y 1 / weylRho4 S A x₀))
        (stationaryFlow4 (y 0) (A.Φ (y 3) x₀)))
  have hΨorb_maps : ∀ {x₀ : Vec4}, x₀ ∈ E_off →
      MapsTo (Ψ_orb x₀) weylHalfSpace4 E_off := by
    intro x₀ hx₀ y _
    refine hz_maps _ _ (hUρ_maps _ _ ?_)
    change spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x₀)) ∈ offAxisQ4 S A
    have hsp : spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x₀)) =
        spatialProj4 (A.Φ (y 3) x₀) := by
      ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
    rw [hsp]
    exact offAxisExterior4_axialFlow_maps S A (y 3) hx₀
  have hΨorb_cd : ∀ {x₀ : Vec4}, x₀ ∈ E_off →
      ContDiffOn ℝ (⊤ : ℕ∞) (Ψ_orb x₀) weylHalfSpace4 := by
    intro x₀ hx₀
    have hρ0_pos : 0 < weylRho4 S A x₀ := weylRho4_pos_offAxis S A hx₀
    have hc0 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 0 weylHalfSpace4
    have hc1 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 weylHalfSpace4
    have hc2 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 weylHalfSpace4
    have hc3 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 3 weylHalfSpace4
    have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => A.Φ (y 3) x₀) weylHalfSpace4 :=
      contDiffOn_pi.mpr fun μ =>
        (A.periodic_flow.flow_smooth μ).comp (hc3.prodMk contDiffOn_const)
          fun _ _ => ⟨trivial, hx₀.1⟩
    have hst_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y : Vec4 => stationaryFlow4 (y 0) (A.Φ (y 3) x₀)) weylHalfSpace4 := by
      refine contDiffOn_pi.mpr fun μ => ?_
      cases μ using Fin.cases with
      | zero => exact ((coordCLM4 0).contDiff.comp_contDiffOn hφ_cd).add hc0
      | succ i => exact (coordCLM4 i.succ).contDiff.comp_contDiffOn hφ_cd
    have hst_maps : MapsTo (fun y : Vec4 => stationaryFlow4 (y 0) (A.Φ (y 3) x₀))
        weylHalfSpace4 E_off := by
      intro y _
      change spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x₀)) ∈ offAxisQ4 S A
      have hsp : spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x₀)) =
          spatialProj4 (A.Φ (y 3) x₀) := by
        ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
      rw [hsp]; exact offAxisExterior4_axialFlow_maps S A (y 3) hx₀
    have hlog_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y : Vec4 => Real.log (y 1 / weylRho4 S A x₀)) weylHalfSpace4 := fun y hy =>
      (((hc1.div_const (weylRho4 S A x₀)).contDiffAt
        (isOpen_weylHalfSpace4.mem_nhds hy)).log
        (ne_of_gt (div_pos hy hρ0_pos))).contDiffWithinAt
    have hUρ_comp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y : Vec4 => flow_Uρ (Real.log (y 1 / weylRho4 S A x₀))
          (stationaryFlow4 (y 0) (A.Φ (y 3) x₀))) weylHalfSpace4 :=
      contDiffOn_pi.mpr fun μ =>
        (hUρ_cd μ).comp (hlog_cd.prodMk hst_cd) fun y hy => ⟨trivial, hst_maps hy⟩
    exact contDiffOn_pi.mpr fun μ =>
      (hz_cd μ).comp ((hc2.sub contDiffOn_const).prodMk hUρ_comp)
        fun y hy => ⟨trivial, hUρ_maps _ _ (hst_maps hy)⟩
  have hΨorb_jac : ∀ {x₀ : Vec4} (hx₀ : x₀ ∈ E_off), ∀ y ∈ weylHalfSpace4,
      weylRho4 S A (Ψ_orb x₀ y) = y 1 ∧
      weylZ4 S A E_col G_tw D_out W_pot (Ψ_orb x₀ y) = y 2 ∧
      jacobianMat4 (Ψ_orb x₀) y =
        weylFrameMat4 S A E_col G_tw D_out W_pot (Ψ_orb x₀ y) := by
    intro x₀ hx₀ y hy
    have hy1_pos : 0 < y 1 := hy
    have hρ0_pos : 0 < weylRho4 S A x₀ := weylRho4_pos_offAxis S A hx₀
    have hst_off : ∀ (t₀ φ₀ : ℝ), stationaryFlow4 t₀ (A.Φ φ₀ x₀) ∈ E_off := by
      intro t₀ φ₀
      change spatialProj4 (stationaryFlow4 t₀ (A.Φ φ₀ x₀)) ∈ offAxisQ4 S A
      have hsp : spatialProj4 (stationaryFlow4 t₀ (A.Φ φ₀ x₀)) =
          spatialProj4 (A.Φ φ₀ x₀) := by
        ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
      rw [hsp]; exact offAxisExterior4_axialFlow_maps S A φ₀ hx₀
    have hρ_base : ∀ (t₀ φ₀ : ℝ),
        weylRho4 S A (stationaryFlow4 t₀ (A.Φ φ₀ x₀)) = weylRho4 S A x₀ := by
      intro t₀ φ₀
      have hsp1 : spatialProj4 (stationaryFlow4 t₀ (A.Φ φ₀ x₀)) =
          spatialProj4 (A.Φ φ₀ x₀) := by
        ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
      have hsp2 : spatialProj4 (A.Φ φ₀ x₀) =
          exteriorSpatialFlow3 S A φ₀ (spatialProj4 x₀) :=
        spatialProj4_flow_eq_exteriorSpatialFlow3 S A φ₀ hx₀.1
      dsimp only [weylRho4]
      rw [hsp1, hsp2]
      obtain ⟨hX_i, hTZ_i, hTT_i⟩ := killing_gram_T_Z_invariant_Q4 S A φ₀ hx₀.1
      congr 1; unfold orbitAreaInvariant4; rw [hTZ_i, hTT_i, hX_i]
    have hz_base : ∀ (t₀ φ₀ : ℝ),
        weylZ4 S A E_col G_tw D_out W_pot (stationaryFlow4 t₀ (A.Φ φ₀ x₀)) =
          weylZ4 S A E_col G_tw D_out W_pot x₀ := by
      intro t₀ φ₀
      have hsp1 : spatialProj4 (stationaryFlow4 t₀ (A.Φ φ₀ x₀)) =
          spatialProj4 (A.Φ φ₀ x₀) := by
        ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
      have hsp2 : spatialProj4 (A.Φ φ₀ x₀) =
          exteriorSpatialFlow3 S A φ₀ (spatialProj4 x₀) :=
        spatialProj4_flow_eq_exteriorSpatialFlow3 S A φ₀ hx₀.1
      dsimp only [weylZ4]
      rw [hsp1, hsp2, W_pot.z_Weyl_invariant_Q φ₀ _ hx₀.1]
    have hρ_val : weylRho4 S A (Ψ_orb x₀ y) = y 1 := by
      dsimp only [Ψ_orb]
      rw [(hz_coords _ _ (hUρ_maps _ _ (hst_off (y 0) (y 3)))).1,
          (hUρ_coords _ _ (hst_off (y 0) (y 3))).1,
          hρ_base (y 0) (y 3),
          Real.exp_log (div_pos hy1_pos hρ0_pos),
          div_mul_cancel₀ _ (ne_of_gt hρ0_pos)]
    have hz_val : weylZ4 S A E_col G_tw D_out W_pot (Ψ_orb x₀ y) = y 2 := by
      dsimp only [Ψ_orb]
      rw [(hz_coords _ _ (hUρ_maps _ _ (hst_off (y 0) (y 3)))).2,
          (hUρ_coords _ _ (hst_off (y 0) (y 3))).2,
          hz_base (y 0) (y 3)]
      ring
    have hΨ_d : DifferentiableAt ℝ (Ψ_orb x₀) y :=
      (((hΨorb_cd hx₀).contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy)).of_le
        h1_le_top).differentiableAt one_ne_zero
    have hxy_off : Ψ_orb x₀ y ∈ E_off := hΨorb_maps hx₀ hy
    have hp_col : ∀ (j : Fin 4) (μ : Fin 4),
        pderiv4 j (fun w => Ψ_orb x₀ w μ) y =
          weylFrameMat4 S A E_col G_tw D_out W_pot (Ψ_orb x₀ y) μ j := by
      intro j μ
      have hd_μ : DifferentiableAt ℝ (fun w => Ψ_orb x₀ w μ) y :=
        (coordCLM4 μ).differentiableAt.comp y hΨ_d
      apply pderiv4_eq_of_hasDerivAt hd_μ
      fin_cases j
      · -- `j = 0`: `Ψ_orb x₀ (y + t • e_0) = stationaryFlow4 t (Ψ_orb x₀ y)`
        change HasDerivAt (fun t : ℝ => Ψ_orb x₀ (y + t • basisVec4 0) μ)
          (weylFrameMat4 S A E_col G_tw D_out W_pot (Ψ_orb x₀ y) μ 0) 0
        have hfn : (fun t : ℝ => Ψ_orb x₀ (y + t • basisVec4 0) μ) =
            fun t : ℝ => stationaryFlow4 t (Ψ_orb x₀ y) μ := by
          ext t
          have hc0 : (y + t • basisVec4 0) 0 = t + y 0 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, ↓reduceIte, smul_eq_mul,
              mul_one]; ring
          have hc1 : (y + t • basisVec4 0) 1 = y 1 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hc2 : (y + t • basisVec4 0) 2 = y 2 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hc3 : (y + t • basisVec4 0) 3 = y 3 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hst_add : ∀ (a b : ℝ) (w : Vec4),
              stationaryFlow4 (a + b) w = stationaryFlow4 a (stationaryFlow4 b w) := by
            intro a b w; ext ν; cases ν using Fin.cases <;>
              simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
                Fin.cases_zero, Fin.cases_succ]; ring
          dsimp only [Ψ_orb]
          rw [hc0, hc1, hc2, hc3, hst_add t (y 0),
              hUρ_st _ t _ (hst_off (y 0) (y 3)),
              hz_st _ t _ (hUρ_maps _ _ (hst_off (y 0) (y 3)))]
        rw [hfn]
        simp only [weylFrameMat4, Matrix.of_apply, stationaryVec4,
          stationaryFlow4_eq_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (basisVec4 0 μ)).const_add
          (Ψ_orb x₀ y μ)
        simpa only [zero_mul, add_zero, one_mul] using h1
      · -- `j = 1`: `Ψ_orb x₀ (y + t • e_1) = flow_Uρ (log ((y 1 + t) / y 1)) (Ψ_orb x₀ y)` near `0`
        have hev : (fun t : ℝ => Ψ_orb x₀ (y + t • basisVec4 1) μ) =ᶠ[nhds (0 : ℝ)]
            fun t : ℝ => flow_Uρ (Real.log ((y 1 + t) / y 1)) (Ψ_orb x₀ y) μ := by
          filter_upwards [Ioo_mem_nhds (by linarith : -(y 1) < (0 : ℝ))
            (by linarith : (0 : ℝ) < y 1)] with t ht
          have hyt_pos : 0 < y 1 + t := by linarith [ht.1]
          have hc0 : (y + t • basisVec4 1) 0 = y 0 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hc1 : (y + t • basisVec4 1) 1 = y 1 + t := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, ↓reduceIte, smul_eq_mul,
              mul_one]
          have hc2 : (y + t • basisVec4 1) 2 = y 2 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hc3 : (y + t • basisVec4 1) 3 = y 3 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hlog_split : Real.log ((y 1 + t) / weylRho4 S A x₀) =
              Real.log ((y 1 + t) / y 1) + Real.log (y 1 / weylRho4 S A x₀) := by
            rw [← Real.log_mul (ne_of_gt (div_pos hyt_pos hy1_pos))
              (ne_of_gt (div_pos hy1_pos hρ0_pos))]
            congr 1; field_simp [ne_of_gt hy1_pos]
          dsimp only [Ψ_orb]
          rw [hc0, hc1, hc2, hc3, hlog_split,
              hUρ_add _ _ _ (hst_off (y 0) (y 3)),
              ← hcomm_Uρ_z _ _ _ (hUρ_maps _ _ (hst_off (y 0) (y 3)))]
        have hlog_hd : HasDerivAt (fun t : ℝ => Real.log ((y 1 + t) / y 1)) ((y 1)⁻¹) 0 := by
          have hlin : HasDerivAt (fun t : ℝ => (y 1 + t) / y 1) (1 / y 1) 0 :=
            ((hasDerivAt_id' (0 : ℝ)).const_add (y 1)).div_const (y 1)
          have hl := hlin.log (by rw [add_zero]; exact ne_of_gt (div_self (ne_of_gt hy1_pos) ▸ zero_lt_one))
          have h0 : (y 1 + 0) / y 1 = 1 := by rw [add_zero]; exact div_self (ne_of_gt hy1_pos)
          rw [h0] at hl
          simpa only [one_div, div_one] using hl
        have hlog0 : Real.log ((y 1 + 0) / y 1) = 0 := by
          rw [add_zero, div_self (ne_of_gt hy1_pos), Real.log_one]
        have hfl_hd : HasDerivAt (fun s : ℝ => flow_Uρ s (Ψ_orb x₀ y) μ)
            (weylLogVecRho4 S A E_col G_tw D_out W_pot (Ψ_orb x₀ y) μ)
            (Real.log ((y 1 + 0) / y 1)) := by
          rw [hlog0]
          have hd := hUρ_ode 0 (Ψ_orb x₀ y) hxy_off μ
          rwa [hUρ_zero _ hxy_off] at hd
        have hcomp := (hfl_hd.comp (0 : ℝ) hlog_hd).congr_of_eventuallyEq hev
        simp only [Fin.mk_one, weylFrameMat4, Matrix.of_apply]
        unfold weylLogVecRho4 at hcomp
        simp only [Pi.smul_apply, smul_eq_mul, hρ_val] at hcomp
        have hcancel : y 1 * weylVecRho4 S A E_col G_tw D_out W_pot (Ψ_orb x₀ y) μ * (y 1)⁻¹ =
            weylVecRho4 S A E_col G_tw D_out W_pot (Ψ_orb x₀ y) μ := by
          field_simp [ne_of_gt hy1_pos]
        rwa [hcancel] at hcomp
      · -- `j = 2`: `Ψ_orb x₀ (y + t • e_2) = flow_z t (Ψ_orb x₀ y)`
        change HasDerivAt (fun t : ℝ => Ψ_orb x₀ (y + t • basisVec4 2) μ)
          (weylFrameMat4 S A E_col G_tw D_out W_pot (Ψ_orb x₀ y) μ 2) 0
        have hfn : (fun t : ℝ => Ψ_orb x₀ (y + t • basisVec4 2) μ) =
            fun t : ℝ => flow_z t (Ψ_orb x₀ y) μ := by
          ext t
          have hc0 : (y + t • basisVec4 2) 0 = y 0 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hc1 : (y + t • basisVec4 2) 1 = y 1 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hc2 : (y + t • basisVec4 2) 2 = t + y 2 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, ↓reduceIte, smul_eq_mul,
              mul_one]; ring
          have hc3 : (y + t • basisVec4 2) 3 = y 3 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hsub : (t + y 2) - weylZ4 S A E_col G_tw D_out W_pot x₀ =
              t + (y 2 - weylZ4 S A E_col G_tw D_out W_pot x₀) := by ring
          dsimp only [Ψ_orb]
          rw [hc0, hc1, hc2, hc3, hsub,
              hz_add t _ _ (hUρ_maps _ _ (hst_off (y 0) (y 3)))]
        rw [hfn]
        simp only [weylFrameMat4, Matrix.of_apply]
        have hd := hz_ode 0 (Ψ_orb x₀ y) hxy_off μ
        rwa [hz_zero _ hxy_off] at hd
      · -- `j = 3`: `Ψ_orb x₀ (y + t • e_3) = A.Φ t (Ψ_orb x₀ y)`
        change HasDerivAt (fun t : ℝ => Ψ_orb x₀ (y + t • basisVec4 3) μ)
          (weylFrameMat4 S A E_col G_tw D_out W_pot (Ψ_orb x₀ y) μ 3) 0
        have hfn : (fun t : ℝ => Ψ_orb x₀ (y + t • basisVec4 3) μ) =
            fun t : ℝ => A.Φ t (Ψ_orb x₀ y) μ := by
          ext t
          have hc0 : (y + t • basisVec4 3) 0 = y 0 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hc1 : (y + t • basisVec4 3) 1 = y 1 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hc2 : (y + t • basisVec4 3) 2 = y 2 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, Fin.isValue, Fin.reduceEq,
              ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
          have hc3 : (y + t • basisVec4 3) 3 = t + y 3 := by
            simp only [Pi.add_apply, Pi.smul_apply, basisVec4_apply, ↓reduceIte, smul_eq_mul,
              mul_one]; ring
          dsimp only [Ψ_orb]
          rw [hc0, hc1, hc2, hc3,
              A.periodic_flow.flow_add t (y 3) x₀ hx₀.1,
              ← A.periodic_flow.flow_stationary t (y 0) _
                (A.periodic_flow.flow_maps (y 3) x₀ hx₀.1),
              hcomm_Uρ_φ _ t _ (hst_off (y 0) (y 3)),
              hcomm_z_φ _ t _ (hUρ_maps _ _ (hst_off (y 0) (y 3)))]
        rw [hfn]
        simp only [weylFrameMat4, Matrix.of_apply]
        have hd := A.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow
          (isOpen_stationaryCylinder4 S₀.isOpen_Q) hxy_off.1 0 μ
        rwa [A.periodic_flow.flow_zero _ hxy_off.1] at hd
    refine ⟨hρ_val, hz_val, ?_⟩
    ext μ j; exact hp_col j μ
  have hΨorb_open_img : ∀ {x₀ : Vec4} (hx₀ : x₀ ∈ E_off),
      IsOpen (Ψ_orb x₀ '' weylHalfSpace4) := by
    intro x₀ hx₀
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨y, hy, rfl⟩
    have hunit : IsUnit (jacobianMat4 (Ψ_orb x₀) y).det := by
      rw [(hΨorb_jac hx₀ y hy).2.2]
      exact (weylFrameMat4_gram_and_isUnit4 S A E_col G_tw D_out W_pot
        (hΨorb_maps hx₀ hy)).2
    obtain ⟨U₂, V₂, Ψ_inv_loc, _, _, hU₂_sub, hV₂_open, hΨy_V₂, _,
      _, hinv_maps, _, hright_inv⟩ :=
      exists_smooth_local_inverse4 isOpen_weylHalfSpace4 (hΨorb_cd hx₀)
        (fun w hw => by
          rw [(hΨorb_jac hx₀ w hw).2.2]
          exact (weylFrameMat4_gram_and_isUnit4 S A E_col G_tw D_out W_pot
            (hΨorb_maps hx₀ hw)).2)
        hy
    refine ⟨V₂, fun x hx_V₂ => ⟨Ψ_inv_loc x, hU₂_sub (hinv_maps hx_V₂), hright_inv x hx_V₂⟩,
      hV₂_open, hΨy_V₂⟩
  have hΨorb_self_mem : ∀ {x₀ : Vec4} (hx₀ : x₀ ∈ E_off),
      x₀ ∈ Ψ_orb x₀ '' weylHalfSpace4 := by
    intro x₀ hx₀
    let y₀ := mkVec4 0 (weylRho4 S A x₀) (weylZ4 S A E_col G_tw D_out W_pot x₀) 0
    have hy₀ : y₀ ∈ weylHalfSpace4 := weylRho4_pos_offAxis S A hx₀
    refine ⟨y₀, hy₀, ?_⟩
    dsimp only [Ψ_orb, y₀]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, sub_self,
      div_self (ne_of_gt (weylRho4_pos_offAxis S A hx₀)), Real.log_one]
    have hst0 : stationaryFlow4 0 x₀ = x₀ := by
      ext μ; cases μ using Fin.cases <;>
        simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, add_zero]
    rw [A.periodic_flow.flow_zero x₀ hx₀.1, hst0, hUρ_zero x₀ hx₀, hz_zero x₀ hx₀]
  have hΨorb_trans : ∀ {x₀ : Vec4} (hx₀ : x₀ ∈ E_off) {y₁ y₂ : Vec4},
      y₁ ∈ weylHalfSpace4 → y₂ ∈ weylHalfSpace4 →
      Ψ_orb (Ψ_orb x₀ y₁) y₂ ∈ Ψ_orb x₀ '' weylHalfSpace4 := by
    intro x₀ hx₀ y₁ y₂ hy₁ hy₂
    obtain ⟨hρ₁, hz₁, _⟩ := hΨorb_jac hx₀ y₁ hy₁
    have hρ₀_pos : 0 < weylRho4 S A x₀ := weylRho4_pos_offAxis S A hx₀
    have hy₁_pos : 0 < y₁ 1 := hy₁
    have hy₂_pos : 0 < y₂ 1 := hy₂
    let y₃ := mkVec4 (y₂ 0 + y₁ 0) (y₂ 1) (y₂ 2) (y₂ 3 + y₁ 3)
    have hy₃ : y₃ ∈ weylHalfSpace4 := hy₂_pos
    refine ⟨y₃, hy₃, ?_⟩
    have hst_off1 : stationaryFlow4 (y₁ 0) (A.Φ (y₁ 3) x₀) ∈ E_off := by
      change spatialProj4 (stationaryFlow4 (y₁ 0) (A.Φ (y₁ 3) x₀)) ∈ offAxisQ4 S A
      have hsp : spatialProj4 (stationaryFlow4 (y₁ 0) (A.Φ (y₁ 3) x₀)) =
          spatialProj4 (A.Φ (y₁ 3) x₀) := by
        ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
      rw [hsp]; exact offAxisExterior4_axialFlow_maps S A (y₁ 3) hx₀
    have hlog_add : Real.log (y₂ 1 / y₁ 1) + Real.log (y₁ 1 / weylRho4 S A x₀) =
        Real.log (y₂ 1 / weylRho4 S A x₀) := by
      rw [← Real.log_mul (ne_of_gt (div_pos hy₂_pos hy₁_pos))
        (ne_of_gt (div_pos hy₁_pos hρ₀_pos))]
      congr 1; field_simp [ne_of_gt hy₁_pos]
    have hz_sum : (y₂ 2 - y₁ 2) + (y₁ 2 - weylZ4 S A E_col G_tw D_out W_pot x₀) =
        y₂ 2 - weylZ4 S A E_col G_tw D_out W_pot x₀ := by ring
    have hst_add : ∀ (a b : ℝ) (w : Vec4),
        stationaryFlow4 a (stationaryFlow4 b w) = stationaryFlow4 (a + b) w := by
      intro a b w; ext ν; cases ν using Fin.cases <;>
        simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ]; ring
    symm
    change flow_z (y₂ 2 - weylZ4 S A E_col G_tw D_out W_pot (Ψ_orb x₀ y₁))
      (flow_Uρ (Real.log (y₂ 1 / weylRho4 S A (Ψ_orb x₀ y₁)))
        (stationaryFlow4 (y₂ 0) (A.Φ (y₂ 3) (Ψ_orb x₀ y₁)))) = Ψ_orb x₀ y₃
    rw [hρ₁, hz₁]
    dsimp only [Ψ_orb, y₃]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    rw [← hcomm_z_φ _ (y₂ 3) _ (hUρ_maps _ _ hst_off1),
        ← hcomm_Uρ_φ _ (y₂ 3) _ hst_off1,
        A.periodic_flow.flow_stationary (y₂ 3) (y₁ 0) _
          (A.periodic_flow.flow_maps (y₁ 3) x₀ hx₀.1),
        ← A.periodic_flow.flow_add (y₂ 3) (y₁ 3) x₀ hx₀.1]
    have hst_off12 : stationaryFlow4 (y₁ 0) (A.Φ (y₂ 3 + y₁ 3) x₀) ∈ E_off := by
      change spatialProj4 (stationaryFlow4 (y₁ 0) (A.Φ (y₂ 3 + y₁ 3) x₀)) ∈ offAxisQ4 S A
      have hsp : spatialProj4 (stationaryFlow4 (y₁ 0) (A.Φ (y₂ 3 + y₁ 3) x₀)) =
          spatialProj4 (A.Φ (y₂ 3 + y₁ 3) x₀) := by
        ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
      rw [hsp]; exact offAxisExterior4_axialFlow_maps S A (y₂ 3 + y₁ 3) hx₀
    rw [← hz_st _ (y₂ 0) _ (hUρ_maps _ _ hst_off12),
        ← hUρ_st _ (y₂ 0) _ hst_off12,
        hst_add (y₂ 0) (y₁ 0)]
    have hst_off3 : stationaryFlow4 (y₂ 0 + y₁ 0) (A.Φ (y₂ 3 + y₁ 3) x₀) ∈ E_off := by
      change spatialProj4 (stationaryFlow4 (y₂ 0 + y₁ 0) (A.Φ (y₂ 3 + y₁ 3) x₀)) ∈ offAxisQ4 S A
      have hsp : spatialProj4 (stationaryFlow4 (y₂ 0 + y₁ 0) (A.Φ (y₂ 3 + y₁ 3) x₀)) =
          spatialProj4 (A.Φ (y₂ 3 + y₁ 3) x₀) := by
        ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
      rw [hsp]; exact offAxisExterior4_axialFlow_maps S A (y₂ 3 + y₁ 3) hx₀
    rw [hcomm_Uρ_z _ _ _ (hUρ_maps _ _ hst_off3),
        ← hUρ_add _ _ _ hst_off3, hlog_add,
        ← hz_add _ _ _ (hUρ_maps _ _ hst_off3), hz_sum]
  -- Connectedness of `E_off` forces `Ψ_orb x_star '' weylHalfSpace4 = E_off`:
  let Orb_star : Set Vec4 := Ψ_orb x_star '' weylHalfSpace4
  have hOrb_eq_E : ∀ x ∈ E_off, x ∈ Orb_star := by
    have hE_conn : IsConnected E_off :=
      isConnected_stationaryCylinder4 (isConnected_offAxisQ4 S A E_col D_out)
    have hOrb_open : IsOpen Orb_star := hΨorb_open_img hx_star_off
    let U_comp : Set Vec4 := {x ∈ E_off | x ∉ Orb_star}
    have hUcomp_open : IsOpen U_comp := by
      rw [isOpen_iff_forall_mem_open]
      intro x₁ ⟨hx₁_off, hx₁_not⟩
      refine ⟨Ψ_orb x₁ '' weylHalfSpace4, ?_, hΨorb_open_img hx₁_off, hΨorb_self_mem hx₁_off⟩
      rintro _ ⟨y₁, hy₁, rfl⟩
      refine ⟨hΨorb_maps hx₁_off hy₁, fun hmem => hx₁_not ?_⟩
      rcases hmem with ⟨y_s, hy_s, heq_s⟩
      -- Invert `(Ψ_orb x₁ y₁)` back to `x₁` via `y_inv`:
      have hρ₁ : weylRho4 S A (Ψ_orb x₁ y₁) = y₁ 1 := (hΨorb_jac hx₁_off y₁ hy₁).1
      let y_inv := mkVec4 (-y₁ 0) (weylRho4 S A x₁)
        (weylZ4 S A E_col G_tw D_out W_pot x₁) (-y₁ 3)
      have hy_inv : y_inv ∈ weylHalfSpace4 := weylRho4_pos_offAxis S A hx₁_off
      have hback : Ψ_orb (Ψ_orb x₁ y₁) y_inv = x₁ := by
        obtain ⟨_, hz₁, _⟩ := hΨorb_jac hx₁_off y₁ hy₁
        have hst_off1 : stationaryFlow4 (y₁ 0) (A.Φ (y₁ 3) x₁) ∈ E_off := by
          change spatialProj4 (stationaryFlow4 (y₁ 0) (A.Φ (y₁ 3) x₁)) ∈ offAxisQ4 S A
          have hsp : spatialProj4 (stationaryFlow4 (y₁ 0) (A.Φ (y₁ 3) x₁)) =
              spatialProj4 (A.Φ (y₁ 3) x₁) := by
            ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
          rw [hsp]; exact offAxisExterior4_axialFlow_maps S A (y₁ 3) hx₁_off
        change flow_z (y_inv 2 - weylZ4 S A E_col G_tw D_out W_pot (Ψ_orb x₁ y₁))
          (flow_Uρ (Real.log (y_inv 1 / weylRho4 S A (Ψ_orb x₁ y₁)))
            (stationaryFlow4 (y_inv 0) (A.Φ (y_inv 3) (Ψ_orb x₁ y₁)))) = x₁
        rw [hρ₁, hz₁]
        dsimp only [Ψ_orb, y_inv]
        simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
        rw [← hcomm_z_φ _ (-y₁ 3) _ (hUρ_maps _ _ hst_off1),
            ← hcomm_Uρ_φ _ (-y₁ 3) _ hst_off1,
            A.periodic_flow.flow_stationary (-y₁ 3) (y₁ 0) _
              (A.periodic_flow.flow_maps (y₁ 3) x₁ hx₁_off.1),
            ← A.periodic_flow.flow_add (-y₁ 3) (y₁ 3) x₁ hx₁_off.1,
            neg_add_cancel, A.periodic_flow.flow_zero x₁ hx₁_off.1]
        have hst_x1 : stationaryFlow4 (y₁ 0) x₁ ∈ E_off := hx₁_off
        have hst_cancel : stationaryFlow4 (-y₁ 0) (stationaryFlow4 (y₁ 0) x₁) = x₁ := by
          ext ν; cases ν using Fin.cases <;>
            simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
              Fin.cases_zero, Fin.cases_succ]; ring
        rw [← hz_st _ (-y₁ 0) _ (hUρ_maps _ _ hst_x1),
            ← hUρ_st _ (-y₁ 0) _ hst_x1,
            hst_cancel,
            hcomm_Uρ_z _ _ _ (hUρ_maps _ _ hx₁_off),
            ← hUρ_add _ _ _ hx₁_off]
        have hlog0 : Real.log (weylRho4 S A x₁ / y₁ 1) +
            Real.log (y₁ 1 / weylRho4 S A x₁) = 0 := by
          have hy₁_pos : 0 < y₁ 1 := hy₁
          have hρx1_pos : 0 < weylRho4 S A x₁ := weylRho4_pos_offAxis S A hx₁_off
          rw [← Real.log_mul (ne_of_gt (div_pos hρx1_pos hy₁_pos))
            (ne_of_gt (div_pos hy₁_pos hρx1_pos))]
          have h1 : (weylRho4 S A x₁ / y₁ 1) * (y₁ 1 / weylRho4 S A x₁) = 1 := by
            field_simp [ne_of_gt hy₁_pos, ne_of_gt hρx1_pos]
          rw [h1, Real.log_one]
        have hz0 : (weylZ4 S A E_col G_tw D_out W_pot x₁ - y₁ 2) +
            (y₁ 2 - weylZ4 S A E_col G_tw D_out W_pot x₁) = 0 := by ring
        rw [hlog0, hUρ_zero x₁ hx₁_off, ← hz_add _ _ _ hx₁_off, hz0, hz_zero x₁ hx₁_off]
      rw [← hback, ← heq_s]
      exact hΨorb_trans hx_star_off hy_s hy_inv
    intro x hx
    by_contra hnot
    have hne1 : (E_off ∩ Orb_star).Nonempty :=
      ⟨x_star, hx_star_off, hΨorb_self_mem hx_star_off⟩
    have hne2 : (E_off ∩ U_comp).Nonempty := ⟨x, hx, hx, hnot⟩
    have hcov : E_off ⊆ Orb_star ∪ U_comp := fun w hw => by
      by_cases h : w ∈ Orb_star
      · exact Or.inl h
      · exact Or.inr ⟨hw, h⟩
    obtain ⟨w, _, hw1, hw2⟩ := hE_conn.2 Orb_star U_comp hOrb_open hUcomp_open hcov hne1 hne2
    exact hw2.2 hw1
  -- 3. Explicit branch-cut-free Cartesian diffeomorphisms `Ψ_cyl_off` and `Ψ_cyl_inv_off`:
  let r_cyl : Vec4 → ℝ := fun u => Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2)
  have hr_cyl_pos : ∀ {u : Vec4}, u ∈ U_cyl_off → 0 < r_cyl u :=
    fun hu => Real.sqrt_pos.mpr hu
  have hr_cyl_cd : ContDiffOn ℝ (⊤ : ℕ∞) r_cyl U_cyl_off := fun u hu =>
    (((((contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 U_cyl_off).pow 2).add
      ((contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 U_cyl_off).pow 2)).contDiffAt
      (hUcyl_open.mem_nhds hu)).sqrt (ne_of_gt hu)).contDiffWithinAt
  have hr_cyl_weyl : ∀ {y : Vec4}, y ∈ weylHalfSpace4 → r_cyl (weylToCyl4 y) = y 1 := by
    intro y hy
    dsimp only [r_cyl, weylToCyl4]
    simp only [mkVec4_one, mkVec4_two]
    have hsq : (y 1 * Real.cos (y 3)) ^ 2 + (y 1 * Real.sin (y 3)) ^ 2 = (y 1) ^ 2 := by
      linear_combination (y 1) ^ 2 * Real.cos_sq_add_sin_sq (y 3)
    rw [hsq, Real.sqrt_sq (le_of_lt hy)]
  let w_base : Vec4 → Vec3 := fun u =>
    ![R_star * (u 1 / r_cyl u), R_star * (u 2 / r_cyl u), 0]
  have hw_base_cd : ContDiffOn ℝ (⊤ : ℕ∞) w_base U_cyl_off := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiffOn_const.mul
        ((contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 U_cyl_off).div hr_cyl_cd
          fun _ hu => ne_of_gt (hr_cyl_pos hu))
    · exact contDiffOn_const.mul
        ((contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 U_cyl_off).div hr_cyl_cd
          fun _ hu => ne_of_gt (hr_cyl_pos hu))
    · exact contDiffOn_const
  have hw_base_ext : MapsTo w_base U_cyl_off (exteriorBall3 D_out.R_out) := by
    intro u hu
    change D_out.R_out ^ 2 < euclidNormSq3 (w_base u)
    have hpos : 0 < (u 1) ^ 2 + (u 2) ^ 2 := hu
    have hr_ne : r_cyl u ≠ 0 := ne_of_gt (hr_cyl_pos hu)
    have hr_sq : r_cyl u ^ 2 = (u 1) ^ 2 + (u 2) ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hnorm : euclidNormSq3 (w_base u) = R_star ^ 2 := by
      unfold euclidNormSq3
      simp only [w_base, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      calc (R_star * (u 1 / r_cyl u)) ^ 2 + (R_star * (u 2 / r_cyl u)) ^ 2 + 0 ^ 2
          = R_star ^ 2 * (((u 1) ^ 2 + (u 2) ^ 2) / (r_cyl u ^ 2)) := by
            field_simp [hr_ne]; ring
        _ = R_star ^ 2 := by rw [hr_sq, div_self (ne_of_gt hpos), mul_one]
    rw [hnorm]; dsimp only [R_star]; nlinarith [sq_pos_of_pos hRout_pos]
  have hw_base_weyl : ∀ {y : Vec4}, y ∈ weylHalfSpace4 →
      w_base (weylToCyl4 y) = (rotMat3 (y 3)).mulVec w_star := by
    intro y hy
    have hy1_ne : y 1 ≠ 0 := ne_of_gt hy
    dsimp only [w_base]
    rw [hr_cyl_weyl hy]
    ext i; fin_cases i <;>
      simp only [weylToCyl4, mkVec4_one, mkVec4_two,
        rotMat3, w_star, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      field_simp [hy1_ne] <;> ring
  let q_base : Vec4 → Vec3 := fun u => D_out.Φ_align (w_base u)
  have hq_base_cd : ContDiffOn ℝ (⊤ : ℕ∞) q_base U_cyl_off :=
    D_out.Φ_align_smooth.comp hw_base_cd hw_base_ext
  have hq_base_Q : MapsTo q_base U_cyl_off S₀.Q := fun _ hu =>
    S.Q_end_sub_Q (D_out.Q_out_sub_Q_end (D_out.Φ_align_maps (hw_base_ext hu)))
  have hq_base_weyl : ∀ {y : Vec4}, y ∈ weylHalfSpace4 →
      q_base (weylToCyl4 y) = spatialProj4 (A.Φ (y 3) x_star) := by
    intro y hy
    dsimp only [q_base]
    rw [hw_base_weyl hy, ← D_out.equivariant (y 3) w_star hw_star_ext]
    exact (spatialProj4_flow_eq_exteriorSpatialFlow3 S A (y 3) hx_star_off.1).symm
  let x_base : Vec4 → Vec4 := fun u =>
    spacetimePoint4 (u 0 - τ_glob (q_base u)) (q_base u)
  have hx_base_cd : ContDiffOn ℝ (⊤ : ℕ∞) x_base U_cyl_off := by
    refine contDiffOn_pi.mpr fun μ => ?_
    cases μ using Fin.cases with
    | zero =>
        exact (contDiffOn_coord4 (n := (⊤ : ℕ∞)) 0 U_cyl_off).sub
          (hτ_cd.comp hq_base_cd hq_base_Q)
    | succ i =>
        exact ((ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).contDiff).comp_contDiffOn hq_base_cd
  have hx_base_weyl : ∀ {y : Vec4}, y ∈ weylHalfSpace4 →
      x_base (weylToCyl4 y) = stationaryFlow4 (y 0) (A.Φ (y 3) x_star) := by
    intro y hy
    ext μ; cases μ using Fin.cases with
    | zero =>
        have ht_inv : (A.Φ (y 3) x_star) 0 + τ_glob (spatialProj4 (A.Φ (y 3) x_star)) = 0 := by
          have h1 := ht_φ (y 3) x_star hx_star_off.1
          have h2 : x_star 0 + τ_glob (spatialProj4 x_star) = 0 := ht_xstar
          linarith
        dsimp only [x_base]
        rw [hq_base_weyl hy]
        simp only [weylToCyl4, mkVec4_zero, stationaryFlow4, spacetimePoint4, Fin.cases_zero]
        linarith
    | succ i =>
        have hq := congr_fun (hq_base_weyl hy) i
        simpa only [x_base, stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_succ] using hq
  have hx_base_maps : MapsTo x_base U_cyl_off E_off := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := surjOn_weylToCyl4_offAxis hu
    rw [hx_base_weyl hy]
    change spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) ∈ offAxisQ4 S A
    have hsp : spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) =
        spatialProj4 (A.Φ (y 3) x_star) := by
      ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
    rw [hsp]; exact offAxisExterior4_axialFlow_maps S A (y 3) hx_star_off
  let Ψ_cyl_off : Vec4 → Vec4 := fun u =>
    flow_z (u 3 - z_star) (flow_Uρ (Real.log (r_cyl u / ρ_star)) (x_base u))
  have hΨ_cyl_off_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl_off U_cyl_off := by
    have hlog_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec4 => Real.log (r_cyl u / ρ_star)) U_cyl_off := fun u hu =>
      (((hr_cyl_cd.div_const ρ_star).contDiffAt (hUcyl_open.mem_nhds hu)).log
        (ne_of_gt (div_pos (hr_cyl_pos hu) hρ_star_pos))).contDiffWithinAt
    have hUρ_comp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun u : Vec4 => flow_Uρ (Real.log (r_cyl u / ρ_star)) (x_base u)) U_cyl_off :=
      contDiffOn_pi.mpr fun μ =>
        (hUρ_cd μ).comp (hlog_cd.prodMk hx_base_cd) fun _ hu => ⟨trivial, hx_base_maps hu⟩
    exact contDiffOn_pi.mpr fun μ =>
      (hz_cd μ).comp
        (((contDiffOn_coord4 (n := (⊤ : ℕ∞)) 3 U_cyl_off).sub contDiffOn_const).prodMk hUρ_comp)
        fun _ hu => ⟨trivial, hUρ_maps _ _ (hx_base_maps hu)⟩
  have hΨ_cyl_off_weyl : ∀ {y : Vec4}, y ∈ weylHalfSpace4 →
      Ψ_cyl_off (weylToCyl4 y) = Ψ_orb x_star y := by
    intro y hy
    dsimp only [Ψ_cyl_off, Ψ_orb, z_star, ρ_star]
    rw [hr_cyl_weyl hy, hx_base_weyl hy]
    simp only [weylToCyl4, mkVec4_three]
  have hΨ_cyl_off_maps : MapsTo Ψ_cyl_off U_cyl_off E_off := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := surjOn_weylToCyl4_offAxis hu
    rw [hΨ_cyl_off_weyl hy]
    exact hΨorb_maps hx_star_off hy
  let π_orb : Vec4 → Vec4 := fun x =>
    flow_Uρ (-Real.log (weylRho4 S A x / ρ_star))
      (flow_z (-(weylZ4 S A E_col G_tw D_out W_pot x - z_star)) x)
  have hπ_orb_cd : ContDiffOn ℝ (⊤ : ℕ∞) π_orb E_off := by
    have hz4_off : ContDiffOn ℝ (⊤ : ℕ∞) (weylZ4 S A E_col G_tw D_out W_pot) E_off :=
      (contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).mono fun _ hw => hw.1
    have hρ4_off : ContDiffOn ℝ (⊤ : ℕ∞) (weylRho4 S A) E_off := contDiffOn_weylRho4 S A
    have hlog_pos : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => Real.log (weylRho4 S A x / ρ_star)) E_off := fun x hx =>
      (((hρ4_off.div_const ρ_star).contDiffAt (hE_open.mem_nhds hx)).log
        (ne_of_gt (div_pos (weylRho4_pos_offAxis S A hx) hρ_star_pos))).contDiffWithinAt
    have hlog_neg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => -Real.log (weylRho4 S A x / ρ_star)) E_off := hlog_pos.neg
    have hz_comp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => flow_z (-(weylZ4 S A E_col G_tw D_out W_pot x - z_star)) x) E_off :=
      contDiffOn_pi.mpr fun μ =>
        (hz_cd μ).comp (((hz4_off.sub contDiffOn_const).neg).prodMk contDiffOn_id)
          fun _ hx => ⟨trivial, hx⟩
    exact contDiffOn_pi.mpr fun μ =>
      (hUρ_cd μ).comp (hlog_neg.prodMk hz_comp) fun _ hx => ⟨trivial, hz_maps _ _ hx⟩
  have hπ_orb_orb : ∀ {y : Vec4}, y ∈ weylHalfSpace4 →
      π_orb (Ψ_orb x_star y) = stationaryFlow4 (y 0) (A.Φ (y 3) x_star) := by
    intro y hy
    obtain ⟨hρ_y, hz_y, _⟩ := hΨorb_jac hx_star_off y hy
    have hst_off : stationaryFlow4 (y 0) (A.Φ (y 3) x_star) ∈ E_off := by
      change spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) ∈ offAxisQ4 S A
      have hsp : spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) =
          spatialProj4 (A.Φ (y 3) x_star) := by
        ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
      rw [hsp]; exact offAxisExterior4_axialFlow_maps S A (y 3) hx_star_off
    dsimp only [π_orb]
    rw [hρ_y, hz_y]
    dsimp only [Ψ_orb, ρ_star, z_star]
    rw [← hz_add _ _ _ (hUρ_maps _ _ hst_off), neg_add_cancel,
        hz_zero _ (hUρ_maps _ _ hst_off),
        ← hUρ_add _ _ _ hst_off, neg_add_cancel, hUρ_zero _ hst_off]
  have hπ_orb_Qout : MapsTo (fun x => spatialProj4 (π_orb x)) E_off D_out.Q_out := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hOrb_eq_E x hx
    dsimp only []
    rw [hπ_orb_orb hy]
    have hsp : spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) =
        q_base (weylToCyl4 y) := by
      rw [hq_base_weyl hy]
      ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
    rw [hsp]
    exact D_out.Φ_align_maps (hw_base_ext (by
      change 0 < ((weylToCyl4 y) 1) ^ 2 + ((weylToCyl4 y) 2) ^ 2
      have : ((weylToCyl4 y) 1) ^ 2 + ((weylToCyl4 y) 2) ^ 2 = (y 1) ^ 2 := by
        simp only [weylToCyl4, mkVec4_one, mkVec4_two]
        linear_combination (y 1) ^ 2 * Real.cos_sq_add_sin_sq (y 3)
      rw [this]; exact sq_pos_of_pos hy))
  let Ψ_cyl_inv_off : Vec4 → Vec4 := fun x =>
    mkVec4 (t_W_glob x)
      (weylRho4 S A x * ((D_out.Φ_align_inv (spatialProj4 (π_orb x))) 0 / R_star))
      (weylRho4 S A x * ((D_out.Φ_align_inv (spatialProj4 (π_orb x))) 1 / R_star))
      (weylZ4 S A E_col G_tw D_out W_pot x)
  have hΨ_cyl_inv_off_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_cyl_inv_off E_off := by
    have hinv_comp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => D_out.Φ_align_inv (spatialProj4 (π_orb x))) E_off :=
      D_out.Φ_align_inv_smooth.comp (contDiff_spatialProj4.comp_contDiffOn hπ_orb_cd) hπ_orb_Qout
    have hinv0 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => (D_out.Φ_align_inv (spatialProj4 (π_orb x))) 0 / R_star) E_off :=
      (((ContinuousLinearMap.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff).comp_contDiffOn
        hinv_comp).div_const R_star
    have hinv1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => (D_out.Φ_align_inv (spatialProj4 (π_orb x))) 1 / R_star) E_off :=
      (((ContinuousLinearMap.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff).comp_contDiffOn
        hinv_comp).div_const R_star
    refine contDiffOn_pi.mpr fun μ => ?_
    fin_cases μ
    · simpa only [Ψ_cyl_inv_off, Fin.zero_eta, mkVec4_zero] using
        ht_cd.mono (fun _ hw => hw.1)
    · simpa only [Ψ_cyl_inv_off, Fin.mk_one, mkVec4_one] using
        (contDiffOn_weylRho4 S A).mul hinv0
    · simpa only [Ψ_cyl_inv_off, Fin.reduceFinMk, mkVec4_two] using
        (contDiffOn_weylRho4 S A).mul hinv1
    · simpa only [Ψ_cyl_inv_off, Fin.reduceFinMk, mkVec4_three] using
        (contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).mono (fun _ hw => hw.1)
  have ht_orb : ∀ {y : Vec4}, y ∈ weylHalfSpace4 → t_W_glob (Ψ_orb x_star y) = y 0 := by
    intro y _
    have hst_off : stationaryFlow4 (y 0) (A.Φ (y 3) x_star) ∈ E_off := by
      change spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) ∈ offAxisQ4 S A
      have hsp : spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) =
          spatialProj4 (A.Φ (y 3) x_star) := by
        ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
      rw [hsp]; exact offAxisExterior4_axialFlow_maps S A (y 3) hx_star_off
    let x_st := stationaryFlow4 (y 0) (A.Φ (y 3) x_star)
    let x_u := flow_Uρ (Real.log (y 1 / weylRho4 S A x_star)) x_st
    have h1 := ht_z (y 2 - weylZ4 S A E_col G_tw D_out W_pot x_star) x_u (hUρ_maps _ x_st hst_off)
    have h2 := ht_Uρ (Real.log (y 1 / weylRho4 S A x_star)) x_st hst_off
    have h3 := ht_st (y 0) (A.Φ (y 3) x_star) (A.periodic_flow.flow_maps (y 3) x_star hx_star_off.1)
    have h4 := ht_φ (y 3) x_star hx_star_off.1
    have h5 : x_star 0 + τ_glob (spatialProj4 x_star) = 0 := ht_xstar
    dsimp only [t_W_glob, Ψ_orb, x_u, x_st] at h1 h2 h3 ⊢
    linarith
  have hΨ_cyl_inv_off_orb : ∀ {y : Vec4}, y ∈ weylHalfSpace4 →
      Ψ_cyl_inv_off (Ψ_orb x_star y) = weylToCyl4 y := by
    intro y hy
    obtain ⟨hρ_y, hz_y, _⟩ := hΨorb_jac hx_star_off y hy
    have hsp_eq : spatialProj4 (π_orb (Ψ_orb x_star y)) = q_base (weylToCyl4 y) := by
      rw [hπ_orb_orb hy, hq_base_weyl hy]
      ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
    have hwcyl_off : weylToCyl4 y ∈ U_cyl_off := by
      change 0 < ((weylToCyl4 y) 1) ^ 2 + ((weylToCyl4 y) 2) ^ 2
      have : ((weylToCyl4 y) 1) ^ 2 + ((weylToCyl4 y) 2) ^ 2 = (y 1) ^ 2 := by
        simp only [weylToCyl4, mkVec4_one, mkVec4_two]
        linear_combination (y 1) ^ 2 * Real.cos_sq_add_sin_sq (y 3)
      rw [this]; exact sq_pos_of_pos hy
    have hinv_eq : D_out.Φ_align_inv (spatialProj4 (π_orb (Ψ_orb x_star y))) =
        (rotMat3 (y 3)).mulVec w_star := by
      rw [hsp_eq]; dsimp only [q_base]
      rw [D_out.Φ_align_left_inv _ (hw_base_ext hwcyl_off), hw_base_weyl hy]
    ext μ; fin_cases μ
    · simp only [Ψ_cyl_inv_off, weylToCyl4, Fin.zero_eta, mkVec4_zero, ht_orb hy]
    · simp only [Ψ_cyl_inv_off, weylToCyl4, Fin.mk_one, mkVec4_one, hρ_y, hinv_eq,
        rotMat3, w_star, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp [hRstar_ne]; ring
    · simp only [Ψ_cyl_inv_off, weylToCyl4, Fin.reduceFinMk, mkVec4_two, hρ_y, hinv_eq,
        rotMat3, w_star, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp [hRstar_ne]; ring
    · simp only [Ψ_cyl_inv_off, weylToCyl4, Fin.reduceFinMk, mkVec4_three, hz_y]
  have hΨ_cyl_inv_off_maps : MapsTo Ψ_cyl_inv_off E_off U_cyl_off := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hOrb_eq_E x hx
    rw [hΨ_cyl_inv_off_orb hy]
    change 0 < ((weylToCyl4 y) 1) ^ 2 + ((weylToCyl4 y) 2) ^ 2
    have : ((weylToCyl4 y) 1) ^ 2 + ((weylToCyl4 y) 2) ^ 2 = (y 1) ^ 2 := by
      simp only [weylToCyl4, mkVec4_one, mkVec4_two]
      linear_combination (y 1) ^ 2 * Real.cos_sq_add_sin_sq (y 3)
    rw [this]; exact sq_pos_of_pos hy
  have hleft_inv_off : ∀ x ∈ E_off, Ψ_cyl_off (Ψ_cyl_inv_off x) = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hOrb_eq_E x hx
    rw [hΨ_cyl_inv_off_orb hy, hΨ_cyl_off_weyl hy]
  have hright_inv_off : ∀ u ∈ U_cyl_off, Ψ_cyl_inv_off (Ψ_cyl_off u) = u := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := surjOn_weylToCyl4_offAxis hu
    rw [hΨ_cyl_off_weyl hy, hΨ_cyl_inv_off_orb hy]
  have hcoords_off : ∀ x ∈ E_off,
      (Ψ_cyl_inv_off x) 0 = x 0 + τ_glob (spatialProj4 x) ∧
      (Ψ_cyl_inv_off x) 3 = W_pot.z_Weyl (spatialProj4 x) ∧
      ((Ψ_cyl_inv_off x) 1) ^ 2 + ((Ψ_cyl_inv_off x) 2) ^ 2 = (weylRho4 S A x) ^ 2 := by
    intro x hx
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hOrb_eq_E x hx
    rw [hΨ_cyl_inv_off_orb hy, (hΨorb_jac hx_star_off y hy).1]
    simp only [weylToCyl4, mkVec4_one, mkVec4_two]
    linear_combination (y 1) ^ 2 * Real.cos_sq_add_sin_sq (y 3)
  have hst_equiv_off : ∀ s : ℝ, ∀ x ∈ E_off,
      Ψ_cyl_inv_off (stationaryFlow4 s x) = stationaryFlow4 s (Ψ_cyl_inv_off x) := by
    intro s x hx
    obtain ⟨y, hy, rfl⟩ := hOrb_eq_E x hx
    let y_s := mkVec4 (y 0 + s) (y 1) (y 2) (y 3)
    have hy_s : y_s ∈ weylHalfSpace4 := hy
    have horb_st : stationaryFlow4 s (Ψ_orb x_star y) = Ψ_orb x_star y_s := by
      have hst_off : stationaryFlow4 (y 0) (A.Φ (y 3) x_star) ∈ E_off := by
        change spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) ∈ offAxisQ4 S A
        have hsp : spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) =
            spatialProj4 (A.Φ (y 3) x_star) := by
          ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
        rw [hsp]; exact offAxisExterior4_axialFlow_maps S A (y 3) hx_star_off
      have hst_add : stationaryFlow4 s (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) =
          stationaryFlow4 (y 0 + s) (A.Φ (y 3) x_star) := by
        ext ν; cases ν using Fin.cases <;>
          simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
            Fin.cases_zero, Fin.cases_succ]; ring
      dsimp only [Ψ_orb, y_s]
      simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      rw [← hz_st _ s _ (hUρ_maps _ _ hst_off), ← hUρ_st _ s _ hst_off, hst_add]
    rw [horb_st, hΨ_cyl_inv_off_orb hy_s, hΨ_cyl_inv_off_orb hy]
    ext ν; cases ν using Fin.cases with
    | zero =>
        simp only [y_s, weylToCyl4, stationaryFlow4, spacetimePoint4, Fin.cases_zero, mkVec4_zero]
    | succ i =>
        fin_cases i <;> rfl
  have hax_equiv_off : ∀ θ : ℝ, ∀ x ∈ E_off,
      Ψ_cyl_inv_off (A.Φ θ x) = axialFlow4 θ (Ψ_cyl_inv_off x) := by
    intro θ x hx
    obtain ⟨y, hy, rfl⟩ := hOrb_eq_E x hx
    let y_θ := mkVec4 (y 0) (y 1) (y 2) (y 3 + θ)
    have hy_θ : y_θ ∈ weylHalfSpace4 := hy
    have horb_ax : A.Φ θ (Ψ_orb x_star y) = Ψ_orb x_star y_θ := by
      have hst_off : stationaryFlow4 (y 0) (A.Φ (y 3) x_star) ∈ E_off := by
        change spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) ∈ offAxisQ4 S A
        have hsp : spatialProj4 (stationaryFlow4 (y 0) (A.Φ (y 3) x_star)) =
            spatialProj4 (A.Φ (y 3) x_star) := by
          ext i; simp only [stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_succ]
        rw [hsp]; exact offAxisExterior4_axialFlow_maps S A (y 3) hx_star_off
      dsimp only [Ψ_orb, y_θ]
      simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      rw [← hcomm_z_φ _ θ _ (hUρ_maps _ _ hst_off),
          ← hcomm_Uρ_φ _ θ _ hst_off,
          A.periodic_flow.flow_stationary θ (y 0) _
            (A.periodic_flow.flow_maps (y 3) x_star hx_star_off.1),
          ← A.periodic_flow.flow_add θ (y 3) x_star hx_star_off.1,
          add_comm θ (y 3)]
    rw [horb_ax, hΨ_cyl_inv_off_orb hy_θ, hΨ_cyl_inv_off_orb hy]
    ext ν; fin_cases ν <;>
      simp only [y_θ, weylToCyl4, axialFlow4,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
        Real.cos_add, Real.sin_add] <;> ring
  have hweyl_jac_rel : ∀ y ∈ weylHalfSpace4,
      Ψ_cyl_inv_off (Ψ_cyl_off (weylToCyl4 y)) = weylToCyl4 y ∧
      jacobianMat4 (Ψ_cyl_off ∘ weylToCyl4) y =
        weylFrameMat4 S A E_col G_tw D_out W_pot (Ψ_cyl_off (weylToCyl4 y)) := by
    intro y hy
    refine ⟨by rw [hΨ_cyl_off_weyl hy, hΨ_cyl_inv_off_orb hy], ?_⟩
    have hev : (Ψ_cyl_off ∘ weylToCyl4) =ᶠ[nhds y] Ψ_orb x_star := by
      filter_upwards [isOpen_weylHalfSpace4.mem_nhds hy] with w hw
      exact hΨ_cyl_off_weyl hw
    have hJ_eq : jacobianMat4 (Ψ_cyl_off ∘ weylToCyl4) y = jacobianMat4 (Ψ_orb x_star) y := by
      ext μ ν
      unfold jacobianMat4
      dsimp only [Matrix.of_apply]
      exact pderiv4_eq_of_eventuallyEq (hev.fun_comp (fun v => v μ)) ν
    rw [hJ_eq, (hΨorb_jac hx_star_off y hy).2.2, hΨ_cyl_off_weyl hy]
  have ha_KS : |a_KS| = G_tw.M := by
    dsimp only [a_KS]
    rw [abs_mul, W_pot.abs_a_W_eq_M]
    rcases D_out.ε_z_cases with hε | hε <;> rw [hε] <;> simp
  have hpb_off : ∀ x ∈ E_off,
      pullbackSym2_4 (weylCylToKerrSchild4 G_tw.M a_KS ∘ Ψ_cyl_inv_off)
        (kerrSchildKerrMetric4 G_tw.M a_KS) x = S₀.g x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hOrb_eq_E x hx
    let F_KS : Vec4 → Vec4 := weylCylToKerrSchild4 G_tw.M a_KS ∘ Ψ_cyl_inv_off
    have hx_off : Ψ_orb x_star y ∈ E_off := hx
    have hwcyl_dom : weylToCyl4 y ∈ weylCylDomain4 := mapsTo_weylToCyl4 hy
    have hd_inv : DifferentiableAt ℝ Ψ_cyl_inv_off (Ψ_orb x_star y) :=
      (((hΨ_cyl_inv_off_cd.contDiffAt (hE_open.mem_nhds hx_off)).of_le
        h1_le_top).differentiableAt one_ne_zero)
    have hd_ks : DifferentiableAt ℝ (weylCylToKerrSchild4 G_tw.M a_KS)
        (Ψ_cyl_inv_off (Ψ_orb x_star y)) := by
      rw [hΨ_cyl_inv_off_orb hy]
      exact (((contDiffOn_weylCylToKerrSchild4 G_tw.M a_KS).contDiffAt
        (isOpen_weylCylDomain4.mem_nhds hwcyl_dom)).of_le h1_le_top).differentiableAt one_ne_zero
    have hd_F : DifferentiableAt ℝ F_KS (Ψ_orb x_star y) := hd_ks.comp _ hd_inv
    have hd_orb : DifferentiableAt ℝ (Ψ_orb x_star) y :=
      (((hΨorb_cd hx_star_off).contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy)).of_le
        h1_le_top).differentiableAt one_ne_zero
    have hev_comp : (F_KS ∘ Ψ_orb x_star) =ᶠ[nhds y]
        (weylCylToKerrSchild4 G_tw.M a_KS ∘ weylToCyl4) := by
      filter_upwards [isOpen_weylHalfSpace4.mem_nhds hy] with w hw
      dsimp only [F_KS, Function.comp_apply]
      rw [hΨ_cyl_inv_off_orb hw]
    have hpb_comp_eq :
        pullbackSym2_4 (F_KS ∘ Ψ_orb x_star) (kerrSchildKerrMetric4 G_tw.M a_KS) y =
          pullbackSym2_4 (weylCylToKerrSchild4 G_tw.M a_KS ∘ weylToCyl4)
            (kerrSchildKerrMetric4 G_tw.M a_KS) y := by
      unfold pullbackSym2_4
      have hJ : jacobianMat4 (F_KS ∘ Ψ_orb x_star) y =
          jacobianMat4 (weylCylToKerrSchild4 G_tw.M a_KS ∘ weylToCyl4) y := by
        ext μ ν; unfold jacobianMat4; dsimp only [Matrix.of_apply]
        exact pderiv4_eq_of_eventuallyEq (hev_comp.fun_comp (fun v => v μ)) ν
      rw [hJ, hev_comp.eq_of_nhds]
    rw [pullbackSym2_4_comp (kerrSchildKerrMetric4 G_tw.M a_KS) hd_F hd_orb,
        pullback_weylCylToKerrSchild4_comp_weylToCyl4_eq_ekWeylMetric4 G_tw.M_pos ha_KS hy]
      at hpb_comp_eq
    obtain ⟨hρ_y, hz_y, hJ_orb⟩ := hΨorb_jac hx_star_off y hy
    obtain ⟨hgram, hE_unit⟩ :=
      weylFrameMat4_gram_and_isUnit4 S A E_col G_tw D_out W_pot hx_off
    have hek_eq : ekWeylMetric4 G_tw.M a_KS y =
        ekWeylMetric4 G_tw.M a_KS
          (mkVec4 0 (weylRho4 S A (Ψ_orb x_star y))
            (weylZ4 S A E_col G_tw D_out W_pot (Ψ_orb x_star y)) 0) := by
      rw [hρ_y, hz_y]; rfl
    let E_mat := weylFrameMat4 S A E_col G_tw D_out W_pot (Ψ_orb x_star y)
    have hmat_eq :
        E_mat.transpose * pullbackSym2_4 F_KS (kerrSchildKerrMetric4 G_tw.M a_KS)
          (Ψ_orb x_star y) * E_mat =
        E_mat.transpose * S₀.g (Ψ_orb x_star y) * E_mat := by
      have h1 : pullbackSym2_4 (Ψ_orb x_star)
          (pullbackSym2_4 F_KS (kerrSchildKerrMetric4 G_tw.M a_KS)) y =
          E_mat.transpose * pullbackSym2_4 F_KS (kerrSchildKerrMetric4 G_tw.M a_KS)
            (Ψ_orb x_star y) * E_mat := by
        unfold pullbackSym2_4
        dsimp only [E_mat]
        rw [hJ_orb]
      rw [← h1, hpb_comp_eq, hek_eq, ← hgram]
    have hEt_unit : IsUnit E_mat.transpose.det := by
      rw [Matrix.det_transpose]; exact hE_unit
    calc pullbackSym2_4 F_KS (kerrSchildKerrMetric4 G_tw.M a_KS) (Ψ_orb x_star y)
        = (E_mat.transpose⁻¹ * E_mat.transpose) *
            pullbackSym2_4 F_KS (kerrSchildKerrMetric4 G_tw.M a_KS) (Ψ_orb x_star y) *
            (E_mat * E_mat⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hEt_unit, Matrix.mul_nonsing_inv _ hE_unit,
              Matrix.one_mul, Matrix.mul_one]
      _ = E_mat.transpose⁻¹ *
            (E_mat.transpose *
              pullbackSym2_4 F_KS (kerrSchildKerrMetric4 G_tw.M a_KS) (Ψ_orb x_star y) *
              E_mat) * E_mat⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = E_mat.transpose⁻¹ * (E_mat.transpose * S₀.g (Ψ_orb x_star y) * E_mat) * E_mat⁻¹ := by
          rw [hmat_eq]
      _ = (E_mat.transpose⁻¹ * E_mat.transpose) * S₀.g (Ψ_orb x_star y) *
            (E_mat * E_mat⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = S₀.g (Ψ_orb x_star y) := by
          rw [Matrix.nonsing_inv_mul _ hEt_unit, Matrix.mul_nonsing_inv _ hE_unit,
              Matrix.one_mul, Matrix.mul_one]
  exact ⟨τ_glob, Ψ_cyl_inv_off, Ψ_cyl_off, hτ_cd, ht_p4, ht_φ,
    hΨ_cyl_inv_off_cd, hΨ_cyl_off_cd, hΨ_cyl_inv_off_maps, hΨ_cyl_off_maps,
    hleft_inv_off, hright_inv_off, hcoords_off, hst_equiv_off, hax_equiv_off,
    hweyl_jac_rel, hpb_off⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
