module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylMazurGlobalUniqueness4

/-!
# Off-Axis Connectedness, Frame-Dragging Identity, Conformal Factor Determination (`Φ_conf ≡ 1`), & Kerr–Schild Weyl Pullback

Establishes the metric-determination half (Milestone 5a) of Stage IIc for
`SmoothExtremalKerrUniqueness`:

1. **Connectedness of the Off-Axis Spatial Exterior `offAxisQ4 S A = {q ∈ Q | Z(0, q) ≠ 0}`**:
   Removing the codimension-2 symmetry axis from connected `S.toExterior.Q` preserves connectedness
   via local punctured `StationaryRot23BochnerChart4` neighborhoods around interior axis points.
2. **Off-Axis Frame-Dragging & Horizon Angular Velocity (`Ω_rot = a_KS / (2 M²)`)**:
   Combines `ernst_potentials_eq_ekErnst_off_axis4` with `localCircular_slice_ernst_and_cauchy_riemann4`
   and `ekErnst_cauchy_riemann` to prove `g(T, Z) / g(Z, Z) = D_out.ε_z * ekOmega M a_W ρ z_Weyl`
   everywhere off-axis, fixing the full `{0, 3}` Killing Gram block `(g_{TT}, g_{TZ}, g_{ZZ})` and
   establishing `S.toExterior.Ω_rot = a_KS / (2 * M ^ 2)` for `a_KS := D_out.ε_z * W_pot.a_W`
   (`|a_KS| = M > 0`).
3. **Global Closed-Form Cylindrical-Weyl ↔ Kerr–Schild Diffeomorphism & `Ric(g_EK_Weyl) = 0`**:
   Defines `weylCylToKerrSchild4 M a` and `kerrSchildToWeylCyl4 M a` globally across
   `ℝ × (ℝ³ \ {0}) ↔ stationaryCylinder4 (extremalKerrExterior3 M)` (smooth across both symmetry
   axis rays `u₁ = u₂ = 0, z ≠ 0`), verifies exact `(T, axialFlow4)`-equivariance and the
   Weyl–Papapetrou pullback metric `ekWeylMetric4 M a`, and transports `Ric = 0` from
   `kerrSchildKerrMetric4 M a` via `ricci4_pullback_on`.
4. **Conformal Ratio Determination (`Φ_conf ≡ 1` on `offAxisQ4 S A`)**:
   Subtracts the transverse `R_{11} - R_{22}` and `R_{12}` Einstein vacuum equations against
   `ekWeylMetric4 M a_KS` on `{Φ_conf > 0}` and calibrates `Φ_conf → 1` at an interior symmetry
   axis point `q_ax ∈ Γ_plus`, proving `g⁻¹(dρ_4, dρ_4) = g⁻¹(dz_4, dz_4) = 1 / ekConformalF M ρ z_Weyl > 0`
   and `g⁻¹(dρ_4, dz_4) = 0` everywhere on `offAxisQ4 S A`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Set
open scoped BigOperators ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4
open TruthMines.Core.Geometry.Lorentzian.Ernst

/-! ### 1. Connectedness of the off-axis spatial exterior `offAxisQ4 S A` -/

/-- Off-axis spatial exterior domain `{q ∈ S.toExterior.Q | A.Z (0, q) ≠ 0}`. -/
def offAxisQ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) : Set Vec3 :=
  {q ∈ S.toExterior.Q | A.Z (spacetimePoint4 0 q) ≠ 0}

lemma isOpen_offAxisQ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    IsOpen (offAxisQ4 S A) := by
  have hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) A.Z S.toExterior.exteriorDomain :=
    contDiffOn_pi.mpr A.periodic_flow.killing.smooth
  have hZ0_cont : ContinuousOn (fun q : Vec3 => A.Z (spacetimePoint4 0 q)) S.toExterior.Q :=
    hZ_cd.continuousOn.comp contDiff_spacetimePoint4_zero.continuous.continuousOn
      fun _ hq => (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 _).mpr hq
  exact hZ0_cont.isOpen_inter_preimage S.toExterior.isOpen_Q isOpen_compl_singleton

lemma nonempty_offAxisQ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (D_out : OuterAlignedBochnerData4 S A) :
    (offAxisQ4 S A).Nonempty := by
  let w₀ : Vec3 := ![2 * D_out.R_out, 0, 0]
  have hR_pos : 0 < D_out.R_out := lt_of_lt_of_le zero_lt_one D_out.R_out_ge_one
  have hw₀_ext : w₀ ∈ exteriorBall3 D_out.R_out := by
    change D_out.R_out ^ 2 < euclidNormSq3 w₀
    unfold euclidNormSq3
    simp only [w₀, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_pos_of_pos hR_pos]
  refine ⟨D_out.Φ_align w₀, S.Q_end_sub_Q (D_out.Q_out_sub_Q_end (D_out.Φ_align_maps hw₀_ext)), ?_⟩
  intro hZ0
  have hax := (D_out.axis_iff w₀ hw₀_ext).mp hZ0
  have hw0 : w₀ 0 = 2 * D_out.R_out := rfl
  linarith [hax.1, hw0, hR_pos]

/-- The punctured transverse 4-box `{z ∈ rot23Box4 δ | 0 < (z 2)² + (z 3)²}` (`δ > 0`) is
connected. -/
private lemma isConnected_punctured_rot23Box4 {δ : ℝ} (hδ : 0 < δ) :
    IsConnected {z ∈ rot23Box4 δ | 0 < (z 2) ^ 2 + (z 3) ^ 2} := by
  let P := {z ∈ rot23Box4 δ | 0 < (z 2) ^ 2 + (z 3) ^ 2}
  let p_Polar : ℝ × ℝ × ℝ × ℝ → Vec4 := fun u =>
    ![u.1, u.2.1, u.2.2.1 * Real.cos u.2.2.2, u.2.2.1 * Real.sin u.2.2.2]
  let D_dom : Set (ℝ × ℝ × ℝ × ℝ) :=
    Ioo (-δ) δ ×ˢ (Ioo (-δ) δ ×ˢ (Ioo 0 δ ×ˢ (Set.univ : Set ℝ)))
  have hD_conn : IsConnected D_dom :=
    (isConnected_Ioo (by linarith)).prod
      ((isConnected_Ioo (by linarith)).prod
        ((isConnected_Ioo hδ).prod isConnected_univ))
  have hp_cont : Continuous p_Polar := by
    apply continuous_pi; intro μ; fin_cases μ
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).mul
        (Real.continuous_cos.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    · exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).mul
        (Real.continuous_sin.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hP_eq : P = p_Polar '' D_dom := by
    ext z; constructor
    · rintro ⟨⟨hz0, hz1, hz23⟩, hpos⟩
      let r := Real.sqrt ((z 2) ^ 2 + (z 3) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_lt : r < δ := by
        rw [← Real.sqrt_sq (le_of_lt hδ)]
        exact Real.sqrt_lt_sqrt (le_of_lt hpos) hz23
      -- Polar angle via `Complex.arg (z 2 + z 3 * I)`:
      let c : ℂ := ⟨z 2, z 3⟩
      have hc_ne : c ≠ 0 := by
        intro hc0
        have h2 : z 2 = 0 := congr_arg Complex.re hc0
        have h3 : z 3 = 0 := congr_arg Complex.im hc0
        nlinarith [hpos, h2, h3]
      have hnorm_c : ‖c‖ = r := by
        rw [Complex.norm_def, Complex.normSq_mk]
        dsimp only [r]; ring_nf
      let θ := Complex.arg c
      refine ⟨(z 0, z 1, r, θ),
        ⟨abs_lt.mp hz0, abs_lt.mp hz1, ⟨hr_pos, hr_lt⟩, trivial⟩, ?_⟩
      have hcos : r * Real.cos θ = z 2 := by
        rw [← hnorm_c]; exact Complex.norm_mul_cos_arg c
      have hsin : r * Real.sin θ = z 3 := by
        rw [← hnorm_c]; exact Complex.norm_mul_sin_arg c
      ext μ; fin_cases μ <;>
        simp only [p_Polar, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, hcos, hsin]
    · rintro ⟨⟨u0, u1, r, θ⟩, ⟨hu0, hu1, ⟨hr_pos, hr_lt⟩, _⟩, rfl⟩
      have hr2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
      refine ⟨⟨abs_lt.mpr hu0, abs_lt.mpr hu1, ?_⟩, ?_⟩
      · simp only [p_Polar, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        rw [hr2]; exact pow_lt_pow_left₀ hr_lt (le_of_lt hr_pos) two_ne_zero
      · simp only [p_Polar, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        rw [hr2]; exact sq_pos_of_pos hr_pos
  change IsConnected P
  rw [hP_eq]
  exact hD_conn.image p_Polar hp_cont.continuousOn

/-- Around every interior axis point `q₀ ∈ S.toExterior.Q` (`A.Z (0, q₀) = 0`), there exist an open
neighborhood `W_q ⊆ S.toExterior.Q` of `q₀` and a connected subset `Im_q ⊆ offAxisQ4 S A` such that
`W_q ∩ offAxisQ4 S A ⊆ Im_q`, and every open neighborhood of `q₀` intersects `W_q ∩ offAxisQ4 S A`. -/
private lemma exists_punctured_axis_nhds4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {q₀ : Vec3} (hq₀_Q : q₀ ∈ S.toExterior.Q)
    (hZ0 : A.Z (spacetimePoint4 0 q₀) = 0) :
    ∃ (W_q Im_q : Set Vec3),
      IsOpen W_q ∧ q₀ ∈ W_q ∧ W_q ⊆ S.toExterior.Q ∧
      IsConnected Im_q ∧ Im_q ⊆ offAxisQ4 S A ∧
      W_q ∩ offAxisQ4 S A ⊆ Im_q ∧
      ∀ U : Set Vec3, IsOpen U → q₀ ∈ U → (U ∩ (W_q ∩ offAxisQ4 S A)).Nonempty := by
  let S₀ := S.toExterior
  have hq₀_ext : q₀ ∈ E_col.W_ext := by rw [E_col.W_ext_eq]; exact Or.inr hq₀_Q
  have hZext0 : E_col.Z_ext (spacetimePoint4 0 q₀) = 0 := by
    rw [E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr hq₀_Q), hZ0]
  obtain ⟨_, C, hVq_sub_Q⟩ :=
    exists_stationary_rot23_bochner_chart4 S A E_col hq₀_ext hZext0
      S₀.isOpen_Q (fun q hq => by rw [E_col.W_ext_eq]; exact Or.inr hq) hq₀_Q
  have hpre : IsOpen {z ∈ rot23Box4 C.δ | C.Φ_chart z ∈ stationaryCylinder4 C.V_q} :=
    C.Φ_chart_smooth.continuousOn.isOpen_inter_preimage (isOpen_rot23Box4 C.δ)
      (isOpen_stationaryCylinder4 C.V_q_open)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre 0
    ⟨zero_mem_rot23Box4 C.δ_pos, by
      rw [C.Φ_chart_zero]
      exact (mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr C.q₀_mem_V_q⟩
  let δ₀ : ℝ := min C.δ (r₀ / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min C.δ_pos (half_pos hr₀_pos)
  have hδ₀_le : δ₀ ≤ C.δ := min_le_left _ _
  have hB₀_sub_C : rot23Box4 δ₀ ⊆ rot23Box4 C.δ := fun z hz =>
    ⟨lt_of_lt_of_le hz.1 hδ₀_le, lt_of_lt_of_le hz.2.1 hδ₀_le,
     lt_of_lt_of_le hz.2.2 (pow_le_pow_left₀ (le_of_lt hδ₀_pos) hδ₀_le 2)⟩
  have hΦ_maps_Vq : MapsTo C.Φ_chart (rot23Box4 δ₀) (stationaryCylinder4 C.V_q) := by
    intro z hz
    have hlt_r₀ : dist z 0 < r₀ := by
      have hδ_lt : δ₀ < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀_pos)
      rw [dist_pi_lt_iff hr₀_pos]
      intro μ; fin_cases μ
      · simp only [Fin.zero_eta, Pi.zero_apply, Real.dist_eq, sub_zero]
        exact lt_trans hz.1 hδ_lt
      · simp only [Fin.mk_one, Pi.zero_apply, Real.dist_eq, sub_zero]
        exact lt_trans hz.2.1 hδ_lt
      · simp only [Fin.reduceFinMk, Pi.zero_apply, Real.dist_eq, sub_zero]
        have hsq : |z 2| ^ 2 < δ₀ ^ 2 := by rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 3)]
        exact lt_trans (lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ₀_pos) hsq) hδ_lt
      · simp only [Fin.reduceFinMk, Pi.zero_apply, Real.dist_eq, sub_zero]
        have hsq : |z 3| ^ 2 < δ₀ ^ 2 := by rw [sq_abs]; linarith [hz.2.2, sq_nonneg (z 2)]
        exact lt_trans (lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ₀_pos) hsq) hδ_lt
    exact (hr₀_sub hlt_r₀).2
  let q_ch : Vec4 → Vec3 := fun z => spatialProj4 (C.Φ_chart z)
  have hq_ch_cont : ContinuousOn q_ch (rot23Box4 δ₀) :=
    contDiff_spatialProj4.continuous.comp_continuousOn
      (C.Φ_chart_smooth.continuousOn.mono hB₀_sub_C)
  let P_box : Set Vec4 := {z ∈ rot23Box4 δ₀ | 0 < (z 2) ^ 2 + (z 3) ^ 2}
  let Im_q : Set Vec3 := q_ch '' P_box
  have hIm_conn : IsConnected Im_q :=
    (isConnected_punctured_rot23Box4 hδ₀_pos).image q_ch (hq_ch_cont.mono fun _ hz => hz.1)
  have hIm_sub_off : Im_q ⊆ offAxisQ4 S A := by
    rintro _ ⟨z, ⟨hz_B₀, hpos⟩, rfl⟩
    have hq_Q : q_ch z ∈ S₀.Q := hVq_sub_Q (hΦ_maps_Vq hz_B₀)
    refine ⟨hq_Q, fun hAZ0 => ?_⟩
    have hZext_q0 : E_col.Z_ext (spacetimePoint4 0 (q_ch z)) = 0 := by
      rw [E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hq_Q), hAZ0]
    have hZext_z : E_col.Z_ext (C.Φ_chart z) = 0 := by
      have hx_ext : C.Φ_chart z ∈ stationaryCylinder4 E_col.W_ext :=
        C.Φ_chart_maps (hB₀_sub_C hz_B₀)
      have hx0_ext : spacetimePoint4 0 (q_ch z) ∈ stationaryCylinder4 E_col.W_ext := hx_ext
      have hst : C.Φ_chart z =
          stationaryFlow4 ((C.Φ_chart z) 0) (spacetimePoint4 0 (q_ch z)) := by
        ext μ; cases μ using Fin.cases with
        | zero => change (C.Φ_chart z) 0 = 0 + (C.Φ_chart z) 0; ring
        | succ i => rfl
      have heq_Z : E_col.Z_ext (C.Φ_chart z) = E_col.Z_ext (spacetimePoint4 0 (q_ch z)) := by
        ext μ
        rw [← E_col.periodic_flow.flow_generator _ hx_ext μ,
            ← E_col.periodic_flow.flow_generator _ hx0_ext μ]
        have hfl : (fun τ : ℝ => E_col.Φ_ext τ (C.Φ_chart z) μ) =
            fun τ : ℝ => E_col.Φ_ext τ (spacetimePoint4 0 (q_ch z)) μ +
              (((C.Φ_chart z) 0) • basisVec4 0 : Vec4) μ := by
          ext τ; conv_lhs => rw [hst]
          rw [E_col.periodic_flow.flow_stationary τ ((C.Φ_chart z) 0) _ hx0_ext,
              stationaryFlow4_eq_add_smul]; rfl
        rw [hfl, deriv_add_const]
      rw [heq_Z]; exact hZext_q0
    obtain ⟨hz2, hz3⟩ := (C.axis_iff z (hB₀_sub_C hz_B₀)).mp hZext_z
    nlinarith [hpos, hz2, hz3]
  have hinv0_cont : ContinuousOn (fun q : Vec3 => C.Φ_chart_inv (spacetimePoint4 0 q)) C.V_q :=
    C.Φ_chart_inv_smooth.continuousOn.comp
      contDiff_spacetimePoint4_zero.continuous.continuousOn
      fun _ hq => (mem_stationaryCylinder4_spacetimePoint4 C.V_q 0 _).mpr hq
  let W_q : Set Vec3 := {q ∈ C.V_q | C.Φ_chart_inv (spacetimePoint4 0 q) ∈ rot23Box4 δ₀}
  have hWq_open : IsOpen W_q :=
    hinv0_cont.isOpen_inter_preimage C.V_q_open (isOpen_rot23Box4 δ₀)
  have hq₀_Wq : q₀ ∈ W_q :=
    ⟨C.q₀_mem_V_q, by rw [C.Φ_chart_inv_zero]; exact zero_mem_rot23Box4 hδ₀_pos⟩
  have hWq_sub_Q : W_q ⊆ S₀.Q := fun q hq => hVq_sub_Q hq.1
  have hWq_inter_sub : W_q ∩ offAxisQ4 S A ⊆ Im_q := by
    rintro q ⟨⟨hq_Vq, hz_B₀⟩, ⟨hq_Q, hAZ_ne⟩⟩
    let z := C.Φ_chart_inv (spacetimePoint4 0 q)
    have hΦz : C.Φ_chart z = spacetimePoint4 0 q :=
      C.Φ_chart_right_inv _ ((mem_stationaryCylinder4_spacetimePoint4 C.V_q 0 q).mpr hq_Vq)
    have hpos : 0 < (z 2) ^ 2 + (z 3) ^ 2 := by
      by_contra hnot
      push Not at hnot
      have hz2 : z 2 = 0 := by nlinarith [hnot, sq_nonneg (z 2), sq_nonneg (z 3)]
      have hz3 : z 3 = 0 := by nlinarith [hnot, sq_nonneg (z 2), sq_nonneg (z 3)]
      have hZext_z : E_col.Z_ext (C.Φ_chart z) = 0 :=
        (C.axis_iff z (hB₀_sub_C hz_B₀)).mpr ⟨hz2, hz3⟩
      rw [hΦz, E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_Q)]
        at hZext_z
      exact hAZ_ne hZext_z
    refine ⟨z, ⟨hz_B₀, hpos⟩, ?_⟩
    dsimp only [q_ch]; rw [hΦz, spatialProj4_spacetimePoint4]
  refine ⟨W_q, Im_q, hWq_open, hq₀_Wq, hWq_sub_Q, hIm_conn, hIm_sub_off, hWq_inter_sub,
    fun U hU_open hq₀_U => ?_⟩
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
  have hq_ray0 : q_ch (ray 0) = q₀ := by
    dsimp only [q_ch]; rw [hray0, C.Φ_chart_zero, spatialProj4_spacetimePoint4]
  have hray_B₀ : ∀ s : ℝ, |s| < δ₀ → ray s ∈ rot23Box4 δ₀ := by
    intro s hs
    refine ⟨?_, ?_, ?_⟩
    · change |(0 : ℝ)| < δ₀; rw [abs_zero]; exact hδ₀_pos
    · change |(0 : ℝ)| < δ₀; rw [abs_zero]; exact hδ₀_pos
    · simp only [ray, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      rw [← sq_abs]; exact pow_lt_pow_left₀ hs (abs_nonneg s) two_ne_zero
  have hca : ContinuousAt (q_ch ∘ ray) 0 := by
    have h1 : ContinuousAt q_ch (ray 0) :=
      hq_ch_cont.continuousAt ((isOpen_rot23Box4 δ₀).mem_nhds
        (by rw [hray0]; exact zero_mem_rot23Box4 hδ₀_pos))
    exact h1.comp hray_cont.continuousAt
  have hev : ∀ᶠ s in nhds (0 : ℝ), |s| < δ₀ ∧ q_ch (ray s) ∈ U ∩ W_q := by
    have h1 : ∀ᶠ s in nhds (0 : ℝ), |s| < δ₀ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos] with s hs
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have h2 : ∀ᶠ s in nhds (0 : ℝ), (q_ch ∘ ray) s ∈ U ∩ W_q :=
      hca.eventually ((hU_open.inter hWq_open).mem_nhds (by
        change q_ch (ray 0) ∈ U ∩ W_q; rw [hq_ray0]; exact ⟨hq₀_U, hq₀_Wq⟩))
    exact h1.and h2
  obtain ⟨r_s, hr_s_pos, hr_s⟩ := Metric.eventually_nhds_iff.mp hev
  let s₁ : ℝ := r_s / 2
  have hs₁_pos : 0 < s₁ := half_pos hr_s_pos
  have hs₁_dist : dist s₁ 0 < r_s := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]; exact half_lt_self hr_s_pos
  obtain ⟨hs₁_δ₀, hq_UW⟩ := hr_s hs₁_dist
  have hray_P : ray s₁ ∈ P_box := by
    refine ⟨hray_B₀ s₁ hs₁_δ₀, ?_⟩
    simp only [ray, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    positivity
  exact ⟨q_ch (ray s₁), hq_UW.1, hq_UW.2, hIm_sub_off ⟨ray s₁, hray_P, rfl⟩⟩

/-- **Connectedness of `offAxisQ4 S A = {q ∈ S.toExterior.Q | A.Z (0, q) ≠ 0}`**:
removing the symmetry axis from `S.toExterior.Q` leaves a nonempty connected open 3D domain. -/
theorem isConnected_offAxisQ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (D_out : OuterAlignedBochnerData4 S A) :
    IsConnected (offAxisQ4 S A) := by
  refine ⟨nonempty_offAxisQ4 S A D_out, ?_⟩
  intro U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
  by_contra hdisj_emp
  rw [Set.not_nonempty_iff_eq_empty] at hdisj_emp
  let S₀ := S.toExterior
  let Q_off := offAxisQ4 S A
  have hQ_off_open : IsOpen Q_off := isOpen_offAxisQ4 S A
  let Axis₃ : Set Vec3 := {q ∈ S₀.Q | A.Z (spacetimePoint4 0 q) = 0}
  have hax_choice : ∀ q₀ : Axis₃,
      ∃ (W_q Im_q : Set Vec3),
        IsOpen W_q ∧ q₀.1 ∈ W_q ∧ W_q ⊆ S₀.Q ∧
        IsConnected Im_q ∧ Im_q ⊆ Q_off ∧ W_q ∩ Q_off ⊆ Im_q ∧
        ∀ U : Set Vec3, IsOpen U → q₀.1 ∈ U → (U ∩ (W_q ∩ Q_off)).Nonempty :=
    fun q₀ => exists_punctured_axis_nhds4 S A E_col q₀.2.1 q₀.2.2
  choose W_ax Im_ax hW_open hq_mem_W hW_sub_Q hIm_conn hIm_sub hW_inter_Im hW_dense using hax_choice
  have hIm_split : ∀ a : Axis₃, Im_ax a ⊆ U₁ ∨ Im_ax a ⊆ U₂ := by
    intro a
    by_contra hboth
    push Not at hboth
    obtain ⟨p₁, hp₁_Im, hp₁_not1⟩ := Set.not_subset.mp hboth.1
    obtain ⟨p₂, hp₂_Im, hp₂_not2⟩ := Set.not_subset.mp hboth.2
    have hp₁_U₂ : p₁ ∈ U₂ := (hcov (hIm_sub a hp₁_Im)).resolve_left hp₁_not1
    have hp₂_U₁ : p₂ ∈ U₁ := (hcov (hIm_sub a hp₂_Im)).resolve_right hp₂_not2
    obtain ⟨p₃, hp₃_Im, hp₃_12⟩ := (hIm_conn a).2 U₁ U₂ hU₁ hU₂
      ((hIm_sub a).trans hcov) ⟨p₂, hp₂_Im, hp₂_U₁⟩ ⟨p₁, hp₁_Im, hp₁_U₂⟩
    have hmem : p₃ ∈ Q_off ∩ (U₁ ∩ U₂) := ⟨hIm_sub a hp₃_Im, hp₃_12⟩
    rw [hdisj_emp] at hmem; exact hmem
  let V₁ : Set Vec3 := (Q_off ∩ U₁) ∪ ⋃ (a : Axis₃) (_ : Im_ax a ⊆ U₁), W_ax a
  let V₂ : Set Vec3 := (Q_off ∩ U₂) ∪ ⋃ (a : Axis₃) (_ : Im_ax a ⊆ U₂), W_ax a
  have hV₁_open : IsOpen V₁ :=
    (hQ_off_open.inter hU₁).union (isOpen_iUnion fun a => isOpen_iUnion fun _ => hW_open a)
  have hV₂_open : IsOpen V₂ :=
    (hQ_off_open.inter hU₂).union (isOpen_iUnion fun a => isOpen_iUnion fun _ => hW_open a)
  have hQ_cov : S₀.Q ⊆ V₁ ∪ V₂ := by
    intro q hq
    by_cases hZq : A.Z (spacetimePoint4 0 q) = 0
    · let a : Axis₃ := ⟨q, hq, hZq⟩
      rcases hIm_split a with h1 | h2
      · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨a, h1, hq_mem_W a⟩))
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨a, h2, hq_mem_W a⟩))
    · have hq_off : q ∈ Q_off := ⟨hq, hZq⟩
      rcases hcov hq_off with h1 | h2
      · exact Or.inl (Or.inl ⟨hq_off, h1⟩)
      · exact Or.inr (Or.inl ⟨hq_off, h2⟩)
  have hQV₁_ne : (S₀.Q ∩ V₁).Nonempty := by
    rcases hne₁ with ⟨q, hq_off, hq_U₁⟩
    exact ⟨q, hq_off.1, Or.inl ⟨hq_off, hq_U₁⟩⟩
  have hQV₂_ne : (S₀.Q ∩ V₂).Nonempty := by
    rcases hne₂ with ⟨q, hq_off, hq_U₂⟩
    exact ⟨q, hq_off.1, Or.inl ⟨hq_off, hq_U₂⟩⟩
  obtain ⟨q_c, hq_c_Q, hq_c_V₁, hq_c_V₂⟩ :=
    (isConnected_Q4 S₀).2 V₁ V₂ hV₁_open hV₂_open hQ_cov hQV₁_ne hQV₂_ne
  by_cases hZc : A.Z (spacetimePoint4 0 q_c) = 0
  · have hq_not_off : q_c ∉ Q_off := fun h => h.2 hZc
    have hex1 : ∃ a₁ : Axis₃, Im_ax a₁ ⊆ U₁ ∧ q_c ∈ W_ax a₁ := by
      rcases hq_c_V₁ with ⟨h, _⟩ | h
      · exact absurd h hq_not_off
      · rcases Set.mem_iUnion₂.mp h with ⟨a₁, ha₁, hmem₁⟩
        exact ⟨a₁, ha₁, hmem₁⟩
    have hex2 : ∃ a₂ : Axis₃, Im_ax a₂ ⊆ U₂ ∧ q_c ∈ W_ax a₂ := by
      rcases hq_c_V₂ with ⟨h, _⟩ | h
      · exact absurd h hq_not_off
      · rcases Set.mem_iUnion₂.mp h with ⟨a₂, ha₂, hmem₂⟩
        exact ⟨a₂, ha₂, hmem₂⟩
    obtain ⟨a₁, ha₁_U₁, hqc_W₁⟩ := hex1
    obtain ⟨a₂, ha₂_U₂, hqc_W₂⟩ := hex2
    let a_c : Axis₃ := ⟨q_c, hq_c_Q, hZc⟩
    obtain ⟨p, hp_W12, hp_Wc_off⟩ :=
      hW_dense a_c (W_ax a₁ ∩ W_ax a₂) ((hW_open a₁).inter (hW_open a₂)) ⟨hqc_W₁, hqc_W₂⟩
    have hp_off : p ∈ Q_off := hp_Wc_off.2
    have hp_U₁ : p ∈ U₁ := ha₁_U₁ (hW_inter_Im a₁ ⟨hp_W12.1, hp_off⟩)
    have hp_U₂ : p ∈ U₂ := ha₂_U₂ (hW_inter_Im a₂ ⟨hp_W12.2, hp_off⟩)
    have hmem : p ∈ Q_off ∩ (U₁ ∩ U₂) := ⟨hp_off, hp_U₁, hp_U₂⟩
    rw [hdisj_emp] at hmem; exact hmem
  · have hqc_off : q_c ∈ Q_off := ⟨hq_c_Q, hZc⟩
    have hqc_U₁ : q_c ∈ U₁ := by
      rcases hq_c_V₁ with ⟨_, h1⟩ | h
      · exact h1
      · rcases Set.mem_iUnion₂.mp h with ⟨a₁, ha₁, hmem₁⟩
        exact ha₁ (hW_inter_Im a₁ ⟨hmem₁, hqc_off⟩)
    have hqc_U₂ : q_c ∈ U₂ := by
      rcases hq_c_V₂ with ⟨_, h2⟩ | h
      · exact h2
      · rcases Set.mem_iUnion₂.mp h with ⟨a₂, ha₂, hmem₂⟩
        exact ha₂ (hW_inter_Im a₂ ⟨hmem₂, hqc_off⟩)
    have hmem : q_c ∈ Q_off ∩ (U₁ ∩ U₂) := ⟨hqc_off, hqc_U₁, hqc_U₂⟩
    rw [hdisj_emp] at hmem; exact hmem

/-! ### 2. Off-axis frame-dragging identity & horizon angular velocity `Ω_rot = a_KS / (2 M²)` -/

/-- Any locally constant real-valued function on a connected set `U ⊆ Vec3` is globally constant
on `U`. -/
lemma eq_on_connected_of_locally_const3
    {U : Set Vec3} (hU_conn : IsConnected U) {F : Vec3 → ℝ}
    (hloc : ∀ q₀ ∈ U, ∃ V₀ : Set Vec3, IsOpen V₀ ∧ q₀ ∈ V₀ ∧ ∀ q ∈ V₀ ∩ U, F q = F q₀) :
    ∀ q₁ ∈ U, ∀ q₂ ∈ U, F q₁ = F q₂ := by
  intro q₁ hq₁ q₂ hq₂
  by_contra hne
  choose V_of hV_open h_in_V h_eq_V using fun p : U => hloc p.1 p.2
  let O₁ : Set Vec3 := ⋃ (p : U) (_ : F p.1 = F q₁), V_of p
  let O₂ : Set Vec3 := ⋃ (p : U) (_ : F p.1 ≠ F q₁), V_of p
  have hO₁ : IsOpen O₁ := isOpen_iUnion fun p => isOpen_iUnion fun _ => hV_open p
  have hO₂ : IsOpen O₂ := isOpen_iUnion fun p => isOpen_iUnion fun _ => hV_open p
  have hcov : U ⊆ O₁ ∪ O₂ := by
    intro q hq
    let p : U := ⟨q, hq⟩
    by_cases hFq : F q = F q₁
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨p, hFq, h_in_V p⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨p, hFq, h_in_V p⟩)
  have hne₁ : (U ∩ O₁).Nonempty :=
    ⟨q₁, hq₁, Set.mem_iUnion₂.mpr ⟨⟨q₁, hq₁⟩, rfl, h_in_V ⟨q₁, hq₁⟩⟩⟩
  have hne₂ : (U ∩ O₂).Nonempty :=
    ⟨q₂, hq₂, Set.mem_iUnion₂.mpr ⟨⟨q₂, hq₂⟩, Ne.symm hne, h_in_V ⟨q₂, hq₂⟩⟩⟩
  obtain ⟨q_c, hqc_U, hqc_O₁, hqc_O₂⟩ := hU_conn.2 O₁ O₂ hO₁ hO₂ hcov hne₁ hne₂
  rcases Set.mem_iUnion₂.mp hqc_O₁ with ⟨p₁, hp₁_eq, hqc_V₁⟩
  rcases Set.mem_iUnion₂.mp hqc_O₂ with ⟨p₂, hp₂_ne, hqc_V₂⟩
  have he1 : F q_c = F q₁ := (h_eq_V p₁ q_c ⟨hqc_V₁, hqc_U⟩).trans hp₁_eq
  have he2 : F q_c = F p₂.1 := h_eq_V p₂ q_c ⟨hqc_V₂, hqc_U⟩
  exact hp₂_ne (he2.symm.trans he1)

/-- Invariance of `g(T, Z)` and `g(Z, Z)` at `t = 0` along `exteriorSpatialFlow3 S A θ` on `S.toExterior.Q`. -/
lemma killing_gram_T_Z_invariant_Q4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (θ : ℝ) {q : Vec3} (hq : q ∈ S.toExterior.Q) :
    let S₀ := S.toExterior
    let y' := exteriorSpatialFlow3 S A θ q
    killingNorm4 A.Z S₀.g (spacetimePoint4 0 y') =
      killingNorm4 A.Z S₀.g (spacetimePoint4 0 q) ∧
    bilinForm4 (S₀.g (spacetimePoint4 0 y'))
        (stationaryVec4 (spacetimePoint4 0 y')) (A.Z (spacetimePoint4 0 y')) =
      bilinForm4 (S₀.g (spacetimePoint4 0 q))
        (stationaryVec4 (spacetimePoint4 0 q)) (A.Z (spacetimePoint4 0 q)) ∧
    killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 y') =
      killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 q) := by
  intro S₀ y'
  have hx_E : spacetimePoint4 0 q ∈ S₀.exteriorDomain :=
    (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q).mpr hq
  have hsp_fl : y' = spatialProj4 (A.Φ θ (spacetimePoint4 0 q)) := by
    have h1 := spatialProj4_flow_eq_exteriorSpatialFlow3 S A θ hx_E
    rw [spatialProj4_spacetimePoint4] at h1
    exact h1.symm
  let w := A.Φ θ (spacetimePoint4 0 q)
  have hw_E : w ∈ S₀.exteriorDomain := A.periodic_flow.flow_maps θ _ hx_E
  have hfl_eq : spacetimePoint4 0 y' = stationaryFlow4 (-(w 0)) w := by
    rw [hsp_fl]
    ext μ; cases μ using Fin.cases with
    | zero => change (0 : ℝ) = w 0 + -(w 0); ring
    | succ i => rfl
  have hy'_E : spacetimePoint4 0 y' ∈ S₀.exteriorDomain := by
    rw [hfl_eq]; exact hw_E
  have hZ_st : A.Z (spacetimePoint4 0 y') = A.Z w := by
    ext μ
    rw [← A.periodic_flow.flow_generator _ hy'_E μ,
        ← A.periodic_flow.flow_generator _ hw_E μ]
    have hfl : (fun τ : ℝ => A.Φ τ (spacetimePoint4 0 y') μ) =
        fun τ : ℝ => A.Φ τ w μ + ((-(w 0)) • basisVec4 0 : Vec4) μ := by
      ext τ; rw [hfl_eq, A.periodic_flow.flow_stationary τ (-(w 0)) w hw_E,
        stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have hg_st : S₀.g (spacetimePoint4 0 y') = S₀.g w := by
    rw [hfl_eq]; exact S₀.g_stationaryFlow4_eq _ (S₀.Q_sub_Ω₃ hw_E)
  have hpflow := A.periodic_flow.toIsPeriodicKillingFlow4
  have hgΩ := S₀.vacuum.toIsSmoothLorentzianMetric4
  have hEQ_open := isOpen_stationaryCylinder4 S₀.isOpen_Q
  have hEQ_sub := stationaryCylinder4_mono S₀.Q_sub_Ω₃
  have hpush := hpflow.pushforward_and_norm_const hgΩ hEQ_open hEQ_sub
  have hpush_Z := hpush.1 θ (spacetimePoint4 0 q) hx_E
  have hpush_T := hpush.2.1 θ (spacetimePoint4 0 q) hx_E
  have hnorm_Z := hpush.2.2.2 θ (spacetimePoint4 0 q) hx_E
  refine ⟨?_, ?_, ?_⟩
  · unfold killingNorm4 quadForm4
    rw [hZ_st, hg_st]
    exact hnorm_Z
  · rw [hZ_st, hg_st]
    have hT_y' : stationaryVec4 (spacetimePoint4 0 y') = stationaryVec4 w := rfl
    have hisom := hpflow.isometry hgΩ hEQ_open hEQ_sub θ hx_E
      (stationaryVec4 (spacetimePoint4 0 q)) (A.Z (spacetimePoint4 0 q))
    rw [hpush_T, hpush_Z] at hisom
    rw [hT_y']; exact hisom
  · unfold killingNorm4 quadForm4
    rw [hg_st]
    have hT_y' : stationaryVec4 (spacetimePoint4 0 y') = stationaryVec4 w := rfl
    have hisom := hpflow.isometry hgΩ hEQ_open hEQ_sub θ hx_E
      (stationaryVec4 (spacetimePoint4 0 q)) (stationaryVec4 (spacetimePoint4 0 q))
    rw [hpush_T] at hisom
    rw [hT_y']; exact hisom

/-- Planar chain rule for `F ∘ (ρ_c, z_c)` on an open subset `U₂ ⊆ ℝ × ℝ`. -/
private lemma pderiv2_comp_pair2
    {U₂ V₂ : Set (ℝ × ℝ)} (hU₂ : IsOpen U₂) (hV₂ : IsOpen V₂)
    {ρ_c z_c F : ℝ × ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ_c U₂) (hz : ContDiffOn ℝ 1 z_c U₂)
    (hF : ContDiffOn ℝ 1 F V₂)
    (hmaps : MapsTo (fun p => (ρ_c p, z_c p)) U₂ V₂)
    {p : ℝ × ℝ} (hp : p ∈ U₂) :
    let q := (ρ_c p, z_c p)
    pderiv2_0 (fun y => F (ρ_c y, z_c y)) p =
      pderiv2_0 F q * pderiv2_0 ρ_c p + pderiv2_1 F q * pderiv2_0 z_c p ∧
    pderiv2_1 (fun y => F (ρ_c y, z_c y)) p =
      pderiv2_0 F q * pderiv2_1 ρ_c p + pderiv2_1 F q * pderiv2_1 z_c p := by
  intro q
  have hρ_d : DifferentiableAt ℝ ρ_c p :=
    (hρ.contDiffAt (hU₂.mem_nhds hp)).differentiableAt one_ne_zero
  have hz_d : DifferentiableAt ℝ z_c p :=
    (hz.contDiffAt (hU₂.mem_nhds hp)).differentiableAt one_ne_zero
  have hF_d : DifferentiableAt ℝ F q :=
    (hF.contDiffAt (hV₂.mem_nhds (hmaps hp))).differentiableAt one_ne_zero
  have hpair_f : HasFDerivAt (fun y : ℝ × ℝ => (ρ_c y, z_c y))
      ((fderiv ℝ ρ_c p).prod (fderiv ℝ z_c p)) p :=
    hρ_d.hasFDerivAt.prodMk hz_d.hasFDerivAt
  have hcomp_f := hF_d.hasFDerivAt.comp p hpair_f
  constructor
  · change fderiv ℝ (F ∘ fun y => (ρ_c y, z_c y)) p ((1 : ℝ), (0 : ℝ)) = _
    rw [hcomp_f.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderiv_apply_prod2]
    change pderiv2_0 ρ_c p * pderiv2_0 F q + pderiv2_0 z_c p * pderiv2_1 F q = _
    ring
  · change fderiv ℝ (F ∘ fun y => (ρ_c y, z_c y)) p ((0 : ℝ), (1 : ℝ)) = _
    rw [hcomp_f.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderiv_apply_prod2]
    change pderiv2_1 ρ_c p * pderiv2_0 F q + pderiv2_1 z_c p * pderiv2_1 F q = _
    ring

/-- **Off-Axis Frame-Dragging Identity (`offAxis_frame_dragging_eq_ekOmega4`)**:
for every `q ∈ offAxisQ4 S A`,
`g(T, Z)(0, q) / g(Z, Z)(0, q) = D_out.ε_z * ekOmega G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)`. -/
theorem offAxis_frame_dragging_eq_ekOmega4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    let S₀ := S.toExterior
    let X : Vec3 → ℝ := fun q => killingNorm4 A.Z S₀.g (spacetimePoint4 0 q)
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    ∀ q ∈ offAxisQ4 S A,
      bilinForm4 (S₀.g (spacetimePoint4 0 q))
          (stationaryVec4 (spacetimePoint4 0 q)) (A.Z (spacetimePoint4 0 q)) / X q =
        D_out.ε_z * ekOmega G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q) := by
  intro S₀ X W₃ ρ
  have hernst := ernst_potentials_eq_ekErnst_off_axis4 S A E_col G_tw D_out W_pot
  let ω_src : Vec3 → ℝ := fun q =>
    bilinForm4 (S₀.g (spacetimePoint4 0 q))
      (stationaryVec4 (spacetimePoint4 0 q)) (A.Z (spacetimePoint4 0 q)) / X q
  let Δω : Vec3 → ℝ := fun q =>
    ω_src q - D_out.ε_z * ekOmega G_tw.M W_pot.a_W (ρ q) (W_pot.z_Weyl q)
  have hΔω_inv : ∀ θ : ℝ, ∀ y ∈ S₀.Q, Δω (exteriorSpatialFlow3 S A θ y) = Δω y := by
    intro θ y hy
    obtain ⟨hX_i, hTZ_i, hTT_i⟩ := killing_gram_T_Z_invariant_Q4 S A θ hy
    have hX_i' : X (exteriorSpatialFlow3 S A θ y) = X y := hX_i
    have hTZ_i' : bilinForm4 (S₀.g (spacetimePoint4 0 (exteriorSpatialFlow3 S A θ y)))
        (stationaryVec4 (spacetimePoint4 0 (exteriorSpatialFlow3 S A θ y)))
        (A.Z (spacetimePoint4 0 (exteriorSpatialFlow3 S A θ y))) =
      bilinForm4 (S₀.g (spacetimePoint4 0 y))
        (stationaryVec4 (spacetimePoint4 0 y)) (A.Z (spacetimePoint4 0 y)) := hTZ_i
    have hW_i : W₃ (exteriorSpatialFlow3 S A θ y) = W₃ y := by
      dsimp only [W₃]; unfold orbitAreaInvariant4
      change (bilinForm4 (S.toExterior.g _) _ _) ^ 2 -
        killingNorm4 stationaryVec4 S.toExterior.g _ * killingNorm4 A.Z S.toExterior.g _ = _
      rw [hTZ_i, hTT_i, hX_i]
    dsimp only [Δω, ω_src, ρ]
    rw [hTZ_i', hX_i', hW_i, W_pot.z_Weyl_invariant_Q θ y hy]
  -- 1. `Δω` is locally constant on `offAxisQ4 S A`:
  have hΔω_loc : ∀ q₀ ∈ offAxisQ4 S A,
      ∃ V₀ : Set Vec3, IsOpen V₀ ∧ q₀ ∈ V₀ ∧ ∀ q ∈ V₀ ∩ offAxisQ4 S A, Δω q = Δω q₀ := by
    intro q₀ ⟨hq₀_Q, hZ0_ne⟩
    obtain ⟨C⟩ := exists_local_circular_block_chart4 S A hq₀_Q hZ0_ne
    let h : Sym2Field4 := pullbackSym2_4 C.Ψ S₀.g
    let U₂ : Set (ℝ × ℝ) := Metric.ball (0 : ℝ × ℝ) C.δ
    have hU₂_open : IsOpen U₂ := Metric.isOpen_ball
    let W_c : ℝ × ℝ → ℝ := fun p =>
      orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h (slice12 p)
    let ρ_c : ℝ × ℝ → ℝ := fun p => Real.sqrt (W_c p)
    let z_c : ℝ × ℝ → ℝ := fun p => W_pot.z_Weyl (spatialProj4 (C.Ψ (slice12 p)))
    let X_c : ℝ × ℝ → ℝ := fun p => h (slice12 p) 3 3
    let u_c : ℝ × ℝ → ℝ := fun p => G_tw.u₃ (spatialProj4 (C.Ψ (slice12 p)))
    let ω_c : ℝ × ℝ → ℝ := fun p => h (slice12 p) 0 3 / h (slice12 p) 3 3
    let q_det : ℝ × ℝ → ℝ := fun p =>
      h (slice12 p) 1 1 * h (slice12 p) 2 2 - (h (slice12 p) 1 2) ^ 2
    let G_11 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 2 2 / Real.sqrt (q_det p)
    let G_12 : ℝ × ℝ → ℝ := fun p => -h (slice12 p) 1 2 / Real.sqrt (q_det p)
    let G_22 : ℝ × ℝ → ℝ := fun p => h (slice12 p) 1 1 / Real.sqrt (q_det p)
    obtain ⟨hρc_cd, hzc_cd, _, huc_cd, hωc_cd, _, _, _, hpos_props, hzc_pde, hu_cr, _⟩ :=
      localCircular_slice_ernst_and_cauchy_riemann4 S A E_col G_tw D_out W_pot C 1
    let φ : ℝ × ℝ → Vec3 := fun p => spatialProj4 (C.Ψ (slice12 p))
    have hφ_off : ∀ p ∈ U₂, φ p ∈ offAxisQ4 S A := by
      intro p hp
      have hz_B : slice12 p ∈ openBox4 C.δ := slice12_mem_openBox4 C.δ_pos hp
      have hx_E : C.Ψ (slice12 p) ∈ S₀.exteriorDomain := C.Ψ_maps hz_B
      have hq_Q : φ p ∈ S₀.Q := hx_E
      refine ⟨hq_Q, fun hAZ0 => ?_⟩
      have hX_pos : 0 < X_c p := (hpos_props p hp).2.1
      have hst : C.Ψ (slice12 p) =
          stationaryFlow4 ((C.Ψ (slice12 p)) 0) (spacetimePoint4 0 (φ p)) := by
        ext μ; cases μ using Fin.cases <;>
          simp only [φ, stationaryFlow4, spacetimePoint4, spatialProj4, Fin.cases_zero,
            Fin.cases_succ, zero_add]
      have hZ_eq : A.Z (C.Ψ (slice12 p)) = A.Z (spacetimePoint4 0 (φ p)) := by
        let w0 := spacetimePoint4 0 (φ p)
        let s := (C.Ψ (slice12 p)) 0
        have hw0_E : w0 ∈ S₀.exteriorDomain :=
          (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 (φ p)).mpr hq_Q
        ext μ
        rw [← A.periodic_flow.flow_generator _ hx_E μ,
            ← A.periodic_flow.flow_generator _ hw0_E μ]
        have hfl : (fun τ : ℝ => A.Φ τ (C.Ψ (slice12 p)) μ) =
            fun τ : ℝ => A.Φ τ w0 μ + (s • basisVec4 0 : Vec4) μ := by
          ext τ; conv_lhs => rw [hst]
          rw [A.periodic_flow.flow_stationary τ s w0 hw0_E, stationaryFlow4_eq_add_smul]; rfl
        rw [hfl, deriv_add_const]
      have h33 : X_c p = killingNorm4 A.Z S₀.g (C.Ψ (slice12 p)) := by
        dsimp only [X_c, h]
        have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g (slice12 p) (basisVec4 3) (basisVec4 3)
        have hlhs : bilinForm4 (pullbackSym2_4 C.Ψ S₀.g (slice12 p)) (basisVec4 3) (basisVec4 3) =
            pullbackSym2_4 C.Ψ S₀.g (slice12 p) 3 3 := by
          unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
            Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
        rw [← hlhs, h1, C.push_axial _ hz_B]; rfl
      rw [h33] at hX_pos
      unfold killingNorm4 quadForm4 at hX_pos
      rw [hZ_eq, hAZ0] at hX_pos
      unfold bilinForm4 at hX_pos
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hX_pos
    have hslice_rel : ∀ p ∈ U₂,
        X_c p = X (φ p) ∧ ρ_c p = ρ (φ p) ∧ ω_c p = ω_src (φ p) := by
      intro p hp
      have hz_B : slice12 p ∈ openBox4 C.δ := slice12_mem_openBox4 C.δ_pos hp
      have hx_E : C.Ψ (slice12 p) ∈ S₀.exteriorDomain := C.Ψ_maps hz_B
      have hq_Q : φ p ∈ S₀.Q := hx_E
      let w0 := spacetimePoint4 0 (φ p)
      let s := (C.Ψ (slice12 p)) 0
      have hw0_E : w0 ∈ S₀.exteriorDomain :=
        (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 (φ p)).mpr hq_Q
      have hst : C.Ψ (slice12 p) = stationaryFlow4 s w0 := by
        ext μ; cases μ using Fin.cases <;>
          simp only [w0, s, φ, stationaryFlow4, spacetimePoint4, spatialProj4,
            Fin.cases_zero, Fin.cases_succ, zero_add]
      have hZ_eq : A.Z (C.Ψ (slice12 p)) = A.Z w0 := by
        ext μ
        rw [← A.periodic_flow.flow_generator _ hx_E μ,
            ← A.periodic_flow.flow_generator _ hw0_E μ]
        have hfl : (fun τ : ℝ => A.Φ τ (C.Ψ (slice12 p)) μ) =
            fun τ : ℝ => A.Φ τ w0 μ + (s • basisVec4 0 : Vec4) μ := by
          ext τ; conv_lhs => rw [hst]
          rw [A.periodic_flow.flow_stationary τ s w0 hw0_E, stationaryFlow4_eq_add_smul]; rfl
        rw [hfl, deriv_add_const]
      have hg_eq : S₀.g (C.Ψ (slice12 p)) = S₀.g w0 := by
        rw [hst]; exact S₀.g_stationaryFlow4_eq s (S₀.Q_sub_Ω₃ hw0_E)
      have hh00 : h (slice12 p) 0 0 = killingNorm4 stationaryVec4 S₀.g w0 := by
        have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g (slice12 p) (basisVec4 0) (basisVec4 0)
        have hl : bilinForm4 (h (slice12 p)) (basisVec4 0) (basisVec4 0) = h (slice12 p) 0 0 := by
          unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
            Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero]
        rw [← hl, h1, C.push_stationary _ hz_B]; unfold killingNorm4 quadForm4
        rw [hg_eq]; rfl
      have hh03 : h (slice12 p) 0 3 = bilinForm4 (S₀.g w0) (stationaryVec4 w0) (A.Z w0) := by
        have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g (slice12 p) (basisVec4 0) (basisVec4 3)
        have hl : bilinForm4 (h (slice12 p)) (basisVec4 0) (basisVec4 3) = h (slice12 p) 0 3 := by
          unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
            Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
        rw [← hl, h1, C.push_stationary _ hz_B, C.push_axial _ hz_B, hg_eq, hZ_eq]; rfl
      have hh33 : h (slice12 p) 3 3 = X (φ p) := by
        have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g (slice12 p) (basisVec4 3) (basisVec4 3)
        have hl : bilinForm4 (h (slice12 p)) (basisVec4 3) (basisVec4 3) = h (slice12 p) 3 3 := by
          unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
            Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
        rw [← hl, h1, C.push_axial _ hz_B]; dsimp only [X]; unfold killingNorm4 quadForm4
        rw [hg_eq, hZ_eq]
      have hWc_eq : W_c p = W₃ (φ p) := by
        have h1 : W_c p = (h (slice12 p) 0 3) ^ 2 - h (slice12 p) 0 0 * h (slice12 p) 3 3 := by
          dsimp only [W_c]; unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
          simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
        rw [h1, hh03, hh00, hh33]; rfl
      refine ⟨hh33, by dsimp only [ρ_c, ρ]; rw [hWc_eq], ?_⟩
      dsimp only [ω_c, ω_src]; rw [hh03, hh33]
    have hmaps_W : MapsTo (fun p => (ρ_c p, z_c p)) U₂ weylHalfPlane :=
      fun p hp => (hpos_props p hp).1
    have hu_eq_ek : ∀ p ∈ U₂, u_c p = ekErnstU G_tw.M W_pot.a_W (ρ_c p) (z_c p) := by
      intro p hp
      obtain ⟨_, hρ_e, _⟩ := hslice_rel p hp
      obtain ⟨hq_Q, hZq_ne⟩ := hφ_off p hp
      rw [hρ_e]; exact (hernst (φ p) hq_Q hZq_ne).2
    have hX_eq_ek : ∀ p ∈ U₂, X_c p = ekErnstX G_tw.M (ρ_c p) (z_c p) := by
      intro p hp
      obtain ⟨hX_e, hρ_e, _⟩ := hslice_rel p hp
      obtain ⟨hq_Q, hZq_ne⟩ := hφ_off p hp
      rw [hX_e, hρ_e]; exact (hernst (φ p) hq_Q hZq_ne).1
    let ω_ek_c : ℝ × ℝ → ℝ := fun p => ekOmega G_tw.M W_pot.a_W (ρ_c p) (z_c p)
    let Δω_c : ℝ × ℝ → ℝ := fun p => ω_c p - D_out.ε_z * ω_ek_c p
    have hωek_cd1 : ContDiffOn ℝ 1 ω_ek_c U₂ :=
      ((contDiffOn_ekOmega G_tw.M_pos W_pot.a_W).of_le (by simp)).comp
        ((hρc_cd.of_le (by simp)).prodMk (hzc_cd.of_le (by simp))) hmaps_W
    have hΔωc_diff : DifferentiableOn ℝ Δω_c U₂ :=
      (((hωc_cd.of_le (by simp)).sub (contDiffOn_const.mul hωek_cd1)).differentiableOn one_ne_zero)
    have hΔωc_fderiv0 : ∀ p ∈ U₂, fderivWithin ℝ Δω_c U₂ p = 0 := by
      intro p hp
      rw [fderivWithin_eq_fderiv (hU₂_open.uniqueDiffWithinAt hp)
          (hΔωc_diff.differentiableAt (hU₂_open.mem_nhds hp))]
      apply ContinuousLinearMap.ext; intro v
      change fderiv ℝ Δω_c p v = 0
      rw [fderiv_apply_prod2]
      -- Compute `pderiv2_0 u_c p` and `pderiv2_1 u_c p` from `u_c = ekErnstU ∘ (ρ_c, z_c)`:
      have hev_u : u_c =ᶠ[nhds p] fun y => ekErnstU G_tw.M W_pot.a_W (ρ_c y) (z_c y) := by
        filter_upwards [hU₂_open.mem_nhds hp] with y hy using hu_eq_ek y hy
      have hu_p0 : pderiv2_0 u_c p =
          pderiv2_0 (fun y => ekErnstU G_tw.M W_pot.a_W (ρ_c y) (z_c y)) p :=
        directional_congr ((1 : ℝ), (0 : ℝ)) hev_u
      have hu_p1 : pderiv2_1 u_c p =
          pderiv2_1 (fun y => ekErnstU G_tw.M W_pot.a_W (ρ_c y) (z_c y)) p :=
        directional_congr ((0 : ℝ), (1 : ℝ)) hev_u
      obtain ⟨hchain_u0, hchain_u1⟩ := pderiv2_comp_pair2 hU₂_open isOpen_weylHalfPlane
        (hρc_cd.of_le (by simp)) (hzc_cd.of_le (by simp))
        ((contDiffOn_ekErnstU G_tw.M_pos W_pot.a_W).of_le (by simp)) hmaps_W hp
      obtain ⟨hchain_ω0, hchain_ω1⟩ := pderiv2_comp_pair2 hU₂_open isOpen_weylHalfPlane
        (hρc_cd.of_le (by simp)) (hzc_cd.of_le (by simp))
        ((contDiffOn_ekOmega G_tw.M_pos W_pot.a_W).of_le (by simp)) hmaps_W hp
      let q2 := (ρ_c p, z_c p)
      have hq2_W : q2 ∈ weylHalfPlane := hmaps_W hp
      obtain ⟨hcr_ek0, hcr_ek1⟩ := ekErnst_cauchy_riemann G_tw.M_pos W_pot.a_W hq2_W
      have hX_ne : X_c p ≠ 0 := ne_of_gt (hpos_props p hp).2.1
      have hX_sq_ne : (X_c p) ^ 2 ≠ 0 := pow_ne_zero 2 hX_ne
      have hXek_eq : ekErnstX G_tw.M q2.1 q2.2 = X_c p := (hX_eq_ek p hp).symm
      rw [hXek_eq] at hcr_ek0 hcr_ek1
      have hρ_u0 : ρ_c p * pderiv2_0 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 =
          (X_c p) ^ 2 * pderiv2_1 (fun w => ekOmega G_tw.M W_pot.a_W w.1 w.2) q2 := by
        have h1 := (div_eq_iff hX_sq_ne).mp hcr_ek0
        linarith
      have hρ_u1 : ρ_c p * pderiv2_1 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 =
          -(X_c p) ^ 2 * pderiv2_0 (fun w => ekOmega G_tw.M W_pot.a_W w.1 w.2) q2 := by
        have h1 := (div_eq_iff hX_sq_ne).mp hcr_ek1
        linarith
      obtain ⟨hz_p0, hz_p1⟩ := hzc_pde p hp
      have hdetG : G_11 p * G_22 p - (G_12 p) ^ 2 = 1 := (hpos_props p hp).2.2.2
      have hε_z_sq : D_out.ε_z ^ 2 = 1 := by
        rcases D_out.ε_z_cases with h1 | h1 <;> rw [h1] <;> norm_num
      have hε_j_sq : C.ε_jac ^ 2 = 1 := by
        rcases C.ε_jac_cases with h1 | h1 <;> rw [h1] <;> norm_num
      have hε_jac_ne : C.ε_jac ≠ 0 := by
        rcases C.ε_jac_cases with h1 | h1 <;> rw [h1] <;> norm_num
      obtain ⟨hcr_c0, hcr_c1⟩ := hu_cr p hp
      dsimp only [] at hcr_c0 hcr_c1
      rw [hu_p0, hu_p1, hchain_u0, hchain_u1] at hcr_c0 hcr_c1
      -- Relate `(G_11 ∂_0 ρ + G_12 ∂_1 ρ)` and `(G_12 ∂_0 ρ + G_22 ∂_1 ρ)` to `∂_1 z, ∂_0 z`:
      have hG_ρ1 : G_11 p * pderiv2_0 ρ_c p + G_12 p * pderiv2_1 ρ_c p =
          -(D_out.ε_z * C.ε_jac) * pderiv2_1 z_c p := by
        rw [hz_p1]
        have hs : (D_out.ε_z * C.ε_jac) * (D_out.ε_z * C.ε_jac) = 1 := by
          calc (D_out.ε_z * C.ε_jac) * (D_out.ε_z * C.ε_jac)
              = D_out.ε_z ^ 2 * C.ε_jac ^ 2 := by ring
            _ = 1 := by rw [hε_z_sq, hε_j_sq, one_mul]
        linear_combination -(G_11 p * pderiv2_0 ρ_c p + G_12 p * pderiv2_1 ρ_c p) * hs
      have hG_ρ0 : G_12 p * pderiv2_0 ρ_c p + G_22 p * pderiv2_1 ρ_c p =
          (D_out.ε_z * C.ε_jac) * pderiv2_0 z_c p := by
        rw [hz_p0]
        have hs : (D_out.ε_z * C.ε_jac) * (D_out.ε_z * C.ε_jac) = 1 := by
          calc (D_out.ε_z * C.ε_jac) * (D_out.ε_z * C.ε_jac)
              = D_out.ε_z ^ 2 * C.ε_jac ^ 2 := by ring
            _ = 1 := by rw [hε_z_sq, hε_j_sq, one_mul]
        linear_combination -(G_12 p * pderiv2_0 ρ_c p + G_22 p * pderiv2_1 ρ_c p) * hs
      have hG_z1 : G_11 p * pderiv2_0 z_c p + G_12 p * pderiv2_1 z_c p =
          (D_out.ε_z * C.ε_jac) * pderiv2_1 ρ_c p := by
        rw [hz_p0, hz_p1]
        linear_combination (D_out.ε_z * C.ε_jac) * pderiv2_1 ρ_c p * hdetG
      have hG_z0 : G_12 p * pderiv2_0 z_c p + G_22 p * pderiv2_1 z_c p =
          -(D_out.ε_z * C.ε_jac) * pderiv2_0 ρ_c p := by
        rw [hz_p0, hz_p1]
        linear_combination -(D_out.ε_z * C.ε_jac) * pderiv2_0 ρ_c p * hdetG
      have hlhs0 :
          ρ_c p * G_11 p *
            (pderiv2_0 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_0 ρ_c p +
             pderiv2_1 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_0 z_c p) +
          ρ_c p * G_12 p *
            (pderiv2_0 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_1 ρ_c p +
             pderiv2_1 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_1 z_c p) =
          -C.ε_jac * (X_c p) ^ 2 * (D_out.ε_z * pderiv2_1 ω_ek_c p) := by
        have h1 :
            ρ_c p * G_11 p *
              (pderiv2_0 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_0 ρ_c p +
               pderiv2_1 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_0 z_c p) +
            ρ_c p * G_12 p *
              (pderiv2_0 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_1 ρ_c p +
               pderiv2_1 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_1 z_c p) =
            (ρ_c p * pderiv2_0 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2) *
              (G_11 p * pderiv2_0 ρ_c p + G_12 p * pderiv2_1 ρ_c p) +
            (ρ_c p * pderiv2_1 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2) *
              (G_11 p * pderiv2_0 z_c p + G_12 p * pderiv2_1 z_c p) := by ring
        rw [h1, hρ_u0, hρ_u1, hG_ρ1, hG_z1]
        dsimp only [ω_ek_c]; rw [hchain_ω1]; ring
      have hlhs1 :
          ρ_c p * G_12 p *
            (pderiv2_0 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_0 ρ_c p +
             pderiv2_1 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_0 z_c p) +
          ρ_c p * G_22 p *
            (pderiv2_0 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_1 ρ_c p +
             pderiv2_1 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_1 z_c p) =
          C.ε_jac * (X_c p) ^ 2 * (D_out.ε_z * pderiv2_0 ω_ek_c p) := by
        have h1 :
            ρ_c p * G_12 p *
              (pderiv2_0 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_0 ρ_c p +
               pderiv2_1 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_0 z_c p) +
            ρ_c p * G_22 p *
              (pderiv2_0 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_1 ρ_c p +
               pderiv2_1 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2 * pderiv2_1 z_c p) =
            (ρ_c p * pderiv2_0 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2) *
              (G_12 p * pderiv2_0 ρ_c p + G_22 p * pderiv2_1 ρ_c p) +
            (ρ_c p * pderiv2_1 (fun w => ekErnstU G_tw.M W_pot.a_W w.1 w.2) q2) *
              (G_12 p * pderiv2_0 z_c p + G_22 p * pderiv2_1 z_c p) := by ring
        rw [h1, hρ_u0, hρ_u1, hG_ρ0, hG_z0]
        dsimp only [ω_ek_c]; rw [hchain_ω0]; ring
      rw [hlhs0] at hcr_c0
      rw [hlhs1] at hcr_c1
      have hp1_eq : pderiv2_1 ω_c p = D_out.ε_z * pderiv2_1 ω_ek_c p :=
        mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hε_jac_ne) hX_sq_ne) hcr_c0.symm
      have hp0_eq : pderiv2_0 ω_c p = D_out.ε_z * pderiv2_0 ω_ek_c p :=
        mul_left_cancel₀ (mul_ne_zero hε_jac_ne hX_sq_ne) hcr_c1.symm
      have hωc_d : DifferentiableAt ℝ ω_c p :=
        ((hωc_cd.of_le (by simp)).contDiffAt (hU₂_open.mem_nhds hp)).differentiableAt one_ne_zero
      have hωek_d : DifferentiableAt ℝ ω_ek_c p :=
        (hωek_cd1.contDiffAt (hU₂_open.mem_nhds hp)).differentiableAt one_ne_zero
      have hd0 : pderiv2_0 Δω_c p = 0 := by
        unfold pderiv2_0 directional
        change fderiv ℝ (fun y => ω_c y - D_out.ε_z * ω_ek_c y) p ((1 : ℝ), (0 : ℝ)) = 0
        rw [fderiv_fun_sub hωc_d (hωek_d.const_mul D_out.ε_z),
            fderiv_const_mul hωek_d, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
        change pderiv2_0 ω_c p - D_out.ε_z * pderiv2_0 ω_ek_c p = 0
        linarith [hp0_eq]
      have hd1 : pderiv2_1 Δω_c p = 0 := by
        unfold pderiv2_1 directional
        change fderiv ℝ (fun y => ω_c y - D_out.ε_z * ω_ek_c y) p ((0 : ℝ), (1 : ℝ)) = 0
        rw [fderiv_fun_sub hωc_d (hωek_d.const_mul D_out.ε_z),
            fderiv_const_mul hωek_d, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
        change pderiv2_1 ω_c p - D_out.ε_z * pderiv2_1 ω_ek_c p = 0
        linarith [hp1_eq]
      rw [hd0, hd1]; ring
    have hΔωc_const : ∀ p ∈ U₂, Δω_c p = Δω_c 0 := fun p hp =>
      (convex_ball (0 : ℝ × ℝ) C.δ).is_const_of_fderivWithin_eq_zero hΔωc_diff
        hΔωc_fderiv0 hp (Metric.mem_ball_self C.δ_pos)
    have hΔωc_eq_Δω : ∀ p ∈ U₂, Δω_c p = Δω (φ p) := by
      intro p hp
      obtain ⟨_, hρ_e, hω_e⟩ := hslice_rel p hp
      dsimp only [Δω_c, Δω, ω_ek_c, z_c, φ]
      rw [hω_e, hρ_e]
    have hφ0 : φ 0 = q₀ := by
      dsimp only [φ]; rw [slice12_zero, C.Ψ_zero, spatialProj4_spacetimePoint4]
    obtain ⟨V_q, hVq_open, hq₀_Vq, _, hVq_slice⟩ :=
      C.exists_spatial_nhds_in_slice12 C.δ_pos le_rfl
    refine ⟨V_q, hVq_open, hq₀_Vq, fun q ⟨hq_Vq, _⟩ => ?_⟩
    obtain ⟨p, hp_U₂, heq_p⟩ := hVq_slice q hq_Vq
    rw [heq_p hΔω_inv]
    change Δω (φ p) = Δω q₀
    rw [← hΔωc_eq_Δω p hp_U₂, hΔωc_const p hp_U₂,
        hΔωc_eq_Δω 0 (Metric.mem_ball_self C.δ_pos), hφ0]
  -- 2. Global constancy on connected `offAxisQ4 S A` + `R → ∞` asymptotic calibration:
  have hΔω_glob := eq_on_connected_of_locally_const3
    (isConnected_offAxisQ4 S A E_col D_out) hΔω_loc
  intro q hq
  suffices h0 : Δω q = 0 by
    dsimp only [Δω, ω_src] at h0; linarith
  by_contra hne0
  let η : ℝ := |Δω q| / 3
  have hη_pos : 0 < η := div_pos (abs_pos.mpr hne0) (by norm_num)
  let R : ℝ := max (max (D_out.R_out + 1) (2 * D_out.C_out + 1))
    (max (2 * D_out.C_out / η + 1) (8 * G_tw.M ^ 2 / η + 2 * G_tw.M + 2))
  have hR_gt_out : D_out.R_out < R :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_left _ _))
  have hR_pos : 0 < R := lt_trans (lt_of_lt_of_le zero_lt_one D_out.R_out_ge_one) hR_gt_out
  have h2C_lt_R : 2 * D_out.C_out < R :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_left _ _))
  have h2Cη_lt_R : 2 * D_out.C_out / η < R :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
  have h8M2η_lt_R : 8 * G_tw.M ^ 2 / η + 2 * G_tw.M + 1 < R :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
  let w_R : Vec3 := ![R, 0, 0]
  have hwR_sq : euclidNormSq3 w_R = R ^ 2 := by
    unfold euclidNormSq3
    simp only [w_R, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  have hwR_norm : euclidNorm3 w_R = R := by
    unfold euclidNorm3; rw [hwR_sq, Real.sqrt_sq (le_of_lt hR_pos)]
  have hwR_cyl : cylRadius3 w_R = R := by
    unfold cylRadius3
    simp only [w_R, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : R ^ 2 + (0 : ℝ) ^ 2 = R ^ 2 := by ring
    rw [this, Real.sqrt_sq (le_of_lt hR_pos)]
  have hwR_ext : w_R ∈ exteriorBall3 D_out.R_out := by
    change D_out.R_out ^ 2 < euclidNormSq3 w_R
    rw [hwR_sq]
    exact pow_lt_pow_left₀ hR_gt_out
      (le_of_lt (lt_of_lt_of_le zero_lt_one D_out.R_out_ge_one)) two_ne_zero
  let q_R : Vec3 := D_out.Φ_align w_R
  have hqR_Q : q_R ∈ S₀.Q :=
    S.Q_end_sub_Q (D_out.Q_out_sub_Q_end (D_out.Φ_align_maps hwR_ext))
  have hqR_off : q_R ∈ offAxisQ4 S A := by
    refine ⟨hqR_Q, fun hZ0 => ?_⟩
    have hax := (D_out.axis_iff w_R hwR_ext).mp hZ0
    have : w_R 0 = R := rfl
    linarith
  have hC_div_le : D_out.C_out / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hR_pos]; linarith
  have hX_lo : (1 / 2 : ℝ) * R ^ 2 ≤ X q_R := by
    have hb := (abs_le.mp (D_out.axial_norm_bound w_R hwR_ext)).1
    rw [hwR_norm, hwR_cyl] at hb
    have hm : (D_out.C_out / R) * R ^ 2 ≤ (1 / 2 : ℝ) * R ^ 2 :=
      mul_le_mul_of_nonneg_right hC_div_le (sq_nonneg R)
    linarith
  have hW_lo : (1 / 2 : ℝ) * R ^ 2 ≤ W₃ q_R := by
    have hb := (abs_le.mp (D_out.orbit_area_bound w_R hwR_ext)).1
    rw [hwR_norm, hwR_cyl] at hb
    have hm : (D_out.C_out / R) * R ^ 2 ≤ (1 / 2 : ℝ) * R ^ 2 :=
      mul_le_mul_of_nonneg_right hC_div_le (sq_nonneg R)
    linarith
  have hR_ge1 : 1 ≤ R := le_trans D_out.R_out_ge_one (le_of_lt hR_gt_out)
  have hhalf_R2_pos : 0 < (1 / 2 : ℝ) * R ^ 2 := by
    have : 0 < R ^ 2 := sq_pos_of_pos hR_pos
    linarith
  have hω_src_le : |ω_src q_R| ≤ η := by
    have hTZ := D_out.mixed_gram_bound w_R hwR_ext
    rw [hwR_norm, hwR_cyl] at hTZ
    have hX_pos : 0 < X q_R := lt_of_lt_of_le hhalf_R2_pos hX_lo
    dsimp only [ω_src]
    rw [abs_div, abs_of_pos hX_pos]
    have hTZ' : |bilinForm4 (S₀.g (spacetimePoint4 0 q_R))
        (stationaryVec4 (spacetimePoint4 0 q_R)) (A.Z (spacetimePoint4 0 q_R))| ≤
        D_out.C_out / R := by
      have : (D_out.C_out / R ^ 2) * R = D_out.C_out / R := by field_simp [ne_of_gt hR_pos]
      rwa [this] at hTZ
    have hR3_ge : R ≤ R ^ 3 := by nlinarith [hR_ge1, sq_nonneg (R - 1)]
    have hCout_div_nn : 0 ≤ D_out.C_out / R := div_nonneg (le_of_lt D_out.C_out_pos) (le_of_lt hR_pos)
    calc |bilinForm4 (S₀.g (spacetimePoint4 0 q_R))
            (stationaryVec4 (spacetimePoint4 0 q_R)) (A.Z (spacetimePoint4 0 q_R))| / X q_R
        ≤ (D_out.C_out / R) / ((1 / 2 : ℝ) * R ^ 2) :=
          div_le_div₀ hCout_div_nn hTZ' hhalf_R2_pos hX_lo
      _ = 2 * D_out.C_out / R ^ 3 := by field_simp [ne_of_gt hR_pos]
      _ ≤ 2 * D_out.C_out / R :=
          div_le_div_of_nonneg_left (by linarith [D_out.C_out_pos]) hR_pos hR3_ge
      _ ≤ η := by
          rw [div_le_iff₀ hR_pos]
          have := (div_lt_iff₀ hη_pos).mp h2Cη_lt_R
          linarith
  have hω_ek_le : |D_out.ε_z * ekOmega G_tw.M W_pot.a_W (ρ q_R) (W_pot.z_Weyl q_R)| ≤ η := by
    have hε_abs : |D_out.ε_z| = 1 := by
      rcases D_out.ε_z_cases with h1 | h1 <;> rw [h1] <;> simp only [abs_one, abs_neg]
    rw [abs_mul, hε_abs, one_mul]
    let r0 := ekWeylR0 (ρ q_R) (W_pot.z_Weyl q_R)
    have hr0_sq_ge : (1 / 2 : ℝ) * R ^ 2 ≤ r0 ^ 2 := by
      have h1 : r0 ^ 2 = (ρ q_R) ^ 2 + (W_pot.z_Weyl q_R) ^ 2 := ekWeylR0_sq
      have h2 : (ρ q_R) ^ 2 = W₃ q_R := Real.sq_sqrt (le_trans (le_of_lt hhalf_R2_pos) hW_lo)
      linarith [sq_nonneg (W_pot.z_Weyl q_R)]
    have hr0_pos : 0 < r0 := by
      have hsq_pos : 0 < (ρ q_R) ^ 2 + (W_pot.z_Weyl q_R) ^ 2 := by
        rw [← ekWeylR0_sq]; exact lt_of_lt_of_le hhalf_R2_pos hr0_sq_ge
      exact Real.sqrt_pos.mpr hsq_pos
    have hr0_ge_half : R / 2 ≤ r0 := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ R / 2), ← Real.sqrt_sq (le_of_lt hr0_pos)]
      exact Real.sqrt_le_sqrt (by linarith [hr0_sq_ge, sq_nonneg R])
    have h8_nn : 0 ≤ 8 * G_tw.M ^ 2 / η := by
      have hM : 0 < G_tw.M := G_tw.M_pos
      positivity
    have hr0_gt_M : G_tw.M < r0 := by
      linarith [hr0_ge_half, h8M2η_lt_R, G_tw.M_pos, h8_nn]
    have hden_ge : r0 ^ 4 ≤ ((G_tw.M + r0) ^ 2 + G_tw.M ^ 2) ^ 2 - G_tw.M ^ 2 * (ρ q_R) ^ 2 := by
      have hρ2_le : (ρ q_R) ^ 2 ≤ r0 ^ 2 := by
        have h1 : r0 ^ 2 = (ρ q_R) ^ 2 + (W_pot.z_Weyl q_R) ^ 2 := ekWeylR0_sq
        linarith [sq_nonneg (W_pot.z_Weyl q_R)]
      have hsub : G_tw.M ^ 2 * (ρ q_R) ^ 2 ≤ G_tw.M ^ 2 * r0 ^ 2 :=
        mul_le_mul_of_nonneg_left hρ2_le (sq_nonneg _)
      have hfac : ((G_tw.M + r0) ^ 2 + G_tw.M ^ 2) ^ 2 - G_tw.M ^ 2 * r0 ^ 2 - r0 ^ 4 =
          G_tw.M * (4 * r0 ^ 3 + 7 * G_tw.M * r0 ^ 2 + 8 * G_tw.M ^ 2 * r0 + 4 * G_tw.M ^ 3) := by
        ring
      have hM_pos : 0 < G_tw.M := G_tw.M_pos
      have hpos_f : 0 ≤ G_tw.M *
          (4 * r0 ^ 3 + 7 * G_tw.M * r0 ^ 2 + 8 * G_tw.M ^ 2 * r0 + 4 * G_tw.M ^ 3) := by
        positivity
      linarith
    have hr0_4_pos : 0 < r0 ^ 4 := pow_pos hr0_pos 4
    have hden_pos : 0 < ((G_tw.M + r0) ^ 2 + G_tw.M ^ 2) ^ 2 - G_tw.M ^ 2 * (ρ q_R) ^ 2 :=
      lt_of_lt_of_le hr0_4_pos hden_ge
    have hM_pos : 0 < G_tw.M := G_tw.M_pos
    unfold ekOmega
    dsimp only []
    change |2 * G_tw.M * W_pot.a_W * (G_tw.M + r0) /
        (((G_tw.M + r0) ^ 2 + G_tw.M ^ 2) ^ 2 - G_tw.M ^ 2 * (ρ q_R) ^ 2)| ≤ η
    rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * G_tw.M), W_pot.abs_a_W_eq_M,
        abs_of_pos (by positivity : 0 < G_tw.M + r0)]
    have hMr_le : G_tw.M + r0 ≤ 2 * r0 := by linarith
    have hR_ge2 : 2 ≤ R := by
      have : 2 * G_tw.M + 2 ≤ R :=
        le_trans (by linarith [h8_nn]) ((le_max_right _ _).trans (le_max_right _ _))
      linarith [hM_pos]
    have hr0_ge1 : 1 ≤ r0 := by linarith [hr0_ge_half, hR_ge2]
    have hr3_ge_r0 : r0 ≤ r0 ^ 3 := by nlinarith [hr0_ge1, sq_nonneg (r0 - 1)]
    calc 2 * G_tw.M * G_tw.M * (G_tw.M + r0) /
          (((G_tw.M + r0) ^ 2 + G_tw.M ^ 2) ^ 2 - G_tw.M ^ 2 * (ρ q_R) ^ 2)
        ≤ (2 * G_tw.M ^ 2 * (2 * r0)) / r0 ^ 4 :=
          div_le_div₀ (by positivity) (by nlinarith [hM_pos, hMr_le]) hr0_4_pos hden_ge
      _ = 4 * G_tw.M ^ 2 / r0 ^ 3 := by field_simp [ne_of_gt hr0_pos]; ring
      _ ≤ 4 * G_tw.M ^ 2 / r0 :=
          div_le_div_of_nonneg_left (by positivity) hr0_pos hr3_ge_r0
      _ ≤ 4 * G_tw.M ^ 2 / (R / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hr0_ge_half
      _ = 8 * G_tw.M ^ 2 / R := by field_simp [ne_of_gt hR_pos]; ring
      _ ≤ η := by
          rw [div_le_iff₀ hR_pos]
          have := (div_lt_iff₀ hη_pos).mp (lt_of_le_of_lt (by linarith [hM_pos]) h8M2η_lt_R)
          linarith
  have hEq : Δω q = Δω q_R := hΔω_glob q hq q_R hqR_off
  have habs_qR : |Δω q_R| ≤ 2 * η := by
    calc |Δω q_R| ≤ |ω_src q_R| +
          |D_out.ε_z * ekOmega G_tw.M W_pot.a_W (ρ q_R) (W_pot.z_Weyl q_R)| := abs_sub _ _
      _ ≤ η + η := add_le_add hω_src_le hω_ek_le
      _ = 2 * η := by ring
  rw [← hEq] at habs_qR
  dsimp only [η] at habs_qR
  linarith [abs_pos.mpr hne0]

/-- **Horizon Angular Velocity Identity (`horizon_angular_velocity_eq_extremal4`)**:
setting `a_KS := D_out.ε_z * W_pot.a_W`, we have `|a_KS| = G_tw.M` and
`S.toExterior.Ω_rot = a_KS / (2 * G_tw.M ^ 2)`. -/
theorem horizon_angular_velocity_eq_extremal4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    let a_KS : ℝ := D_out.ε_z * W_pot.a_W
    |a_KS| = G_tw.M ∧ a_KS ^ 2 = G_tw.M ^ 2 ∧
    (∀ ρ z : ℝ, D_out.ε_z * ekOmega G_tw.M W_pot.a_W ρ z = ekOmega G_tw.M a_KS ρ z) ∧
    S.toExterior.Ω_rot = a_KS / (2 * G_tw.M ^ 2) := by
  intro a_KS
  have hε_abs : |D_out.ε_z| = 1 := by
    rcases D_out.ε_z_cases with h1 | h1 <;> rw [h1] <;> simp only [abs_one, abs_neg]
  have habs_a : |a_KS| = G_tw.M := by
    dsimp only [a_KS]; rw [abs_mul, hε_abs, one_mul, W_pot.abs_a_W_eq_M]
  have hsq_a : a_KS ^ 2 = G_tw.M ^ 2 := by rw [← sq_abs, habs_a]
  have hom_a : ∀ ρ z : ℝ, D_out.ε_z * ekOmega G_tw.M W_pot.a_W ρ z = ekOmega G_tw.M a_KS ρ z := by
    intro ρ z; unfold ekOmega; dsimp only [a_KS]; ring
  refine ⟨habs_a, hsq_a, hom_a, ?_⟩
  let S₀ := S.toExterior
  obtain ⟨w₀, hw₀_reg⟩ := (S₀.isPathConnected_regSphere3).nonempty
  have hw₀_sph : w₀ ∈ unitSphere3 := hw₀_reg.1
  let γ : ℝ → Vec3 := fun s => S₀.Ψ₃ ((1 + s) • w₀)
  have hγ0 : γ 0 = S₀.Ψ₃ w₀ := by dsimp only [γ]; rw [add_zero, one_smul]
  have hγ0_hor : γ 0 ∈ S₀.horizonSection3 := by
    rw [hγ0]; exact ⟨w₀, hw₀_sph, rfl⟩
  have hγ0_Wext : γ 0 ∈ E_col.W_ext := by
    rw [E_col.W_ext_eq]; exact Or.inl (E_col.horizon_sub_W_inv hγ0_hor)
  have hγ0_Wball' : γ 0 ∈ W_pot.W_ball' := W_pot.horizon_sub_W_ball' hγ0_hor
  have hray_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (1 + s) • w₀) :=
    (contDiff_const.add contDiff_id).smul contDiff_const
  have h0_ext_in : (1 + (0 : ℝ)) • w₀ ∈ exteriorBall3 S₀.r_in := by
    rw [add_zero, one_smul]
    change S₀.r_in ^ 2 < euclidNormSq3 w₀
    have hw1 : euclidNormSq3 w₀ = 1 := hw₀_sph
    rw [hw1]; nlinarith [S₀.r_in_pos, S₀.r_in_lt_one]
  have hγ_ca : ContinuousAt γ 0 := by
    have hΨ_ca : ContinuousAt S₀.Ψ₃ ((1 + (0 : ℝ)) • w₀) :=
      (contDiffOn_pi.mpr S₀.Ψ₃_smooth).continuousOn.continuousAt
        ((isOpen_exteriorBall3 S₀.r_in).mem_nhds h0_ext_in)
    have hr_ca : ContinuousAt (fun s : ℝ => (1 + s) • w₀) 0 := hray_cd.continuous.continuousAt
    exact ContinuousAt.comp (g := S₀.Ψ₃) (f := fun s : ℝ => (1 + s) • w₀) hΨ_ca hr_ca
  -- Continuity of `X_ext`, `W₃_ext`, `TZ_ext`, and `z_Weyl` along `γ` at `s = 0`:
  let X_ext : Vec3 → ℝ := fun q => killingNorm4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  let W₃_ext : Vec3 → ℝ := fun q =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 q)
  let TZ_ext : Vec3 → ℝ := fun q =>
    bilinForm4 (S₀.g (spacetimePoint4 0 q))
      (stationaryVec4 (spacetimePoint4 0 q)) (E_col.Z_ext (spacetimePoint4 0 q))
  let TT_ext : Vec3 → ℝ := fun q =>
    killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 q)
  have hU_sub_Ω : stationaryCylinder4 E_col.W_ext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hZ0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => E_col.Z_ext (spacetimePoint4 0 q)) E_col.W_ext :=
    (contDiffOn_pi.mpr E_col.periodic_flow.killing.smooth).comp
      contDiff_spacetimePoint4_zero.contDiffOn
      fun _ hq => (mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 _).mpr hq
  have hg0_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => S₀.g (spacetimePoint4 0 q) a b) E_col.W_ext :=
    fun a b => ((S₀.vacuum.smooth a b).mono hU_sub_Ω).comp
      contDiff_spacetimePoint4_zero.contDiffOn
      fun _ hq => (mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 _).mpr hq
  have hX_ext_cd : ContDiffOn ℝ (⊤ : ℕ∞) X_ext E_col.W_ext := by
    unfold X_ext killingNorm4 quadForm4 bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((ContinuousLinearMap.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0_cd).mul
        (hg0_cd μ ν)).mul
        ((ContinuousLinearMap.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0_cd)
  have hTT_ext_cd : ContDiffOn ℝ (⊤ : ℕ∞) TT_ext E_col.W_ext := by
    unfold TT_ext killingNorm4 quadForm4 bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (contDiffOn_const.mul (hg0_cd μ ν)).mul contDiffOn_const
  have hTZ_ext_cd : ContDiffOn ℝ (⊤ : ℕ∞) TZ_ext E_col.W_ext := by
    unfold TZ_ext bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (contDiffOn_const.mul (hg0_cd μ ν)).mul
        ((ContinuousLinearMap.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0_cd)
  have hTZ_ext_cont : ContinuousOn TZ_ext E_col.W_ext := hTZ_ext_cd.continuousOn
  have hW_ext_cd : ContDiffOn ℝ (⊤ : ℕ∞) W₃_ext E_col.W_ext := by
    have hfn : W₃_ext = fun q => (TZ_ext q) ^ 2 - TT_ext q * X_ext q := by ext q; rfl
    rw [hfn]; exact (hTZ_ext_cd.pow 2).sub (hTT_ext_cd.mul hX_ext_cd)
  have hXW_eq_Q : ∀ q ∈ S₀.Q,
      killingNorm4 A.Z S₀.g (spacetimePoint4 0 q) = X_ext q ∧
      orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q) = W₃_ext q := by
    intro q hq
    have hag := E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q).mpr hq)
    dsimp only [X_ext, W₃_ext]
    unfold orbitAreaInvariant4 killingNorm4 quadForm4
    rw [hag]; exact ⟨rfl, rfl⟩
  -- Values at `s = 0` (`γ 0 = S₀.Ψ₃ w₀`):
  have hw₀_ssh : w₀ ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw₀_sph
  let p_w : Vec4 := S₀.horizonEmbed4 w₀
  have hp_w_H : p_w ∈ stationaryCylinder4 S₀.horizonSection3 :=
    S₀.horizonEmbed4_maps_horizon hw₀_sph
  have hp_w_col : p_w ∈ stationaryCylinder4 S₀.W_col :=
    S₀.horizonEmbed4_maps_collar hw₀_ssh
  have hsp_pw : spatialProj4 p_w = S₀.Ψ₃ w₀ := S₀.spatialProj4_horizonEmbed4 w₀
  let x0_w : Vec4 := spacetimePoint4 0 (S₀.Ψ₃ w₀)
  have hx0_Winv : x0_w ∈ stationaryCylinder4 E_col.W_inv :=
    (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hγ0 ▸ E_col.horizon_sub_W_inv hγ0_hor)
  have hpw_Winv : p_w ∈ stationaryCylinder4 E_col.W_inv := by
    change spatialProj4 p_w ∈ E_col.W_inv
    rw [hsp_pw, ← hγ0]; exact E_col.horizon_sub_W_inv hγ0_hor
  have hx0_Wext : x0_w ∈ stationaryCylinder4 E_col.W_ext :=
    (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hγ0 ▸ hγ0_Wext)
  have hpw_Wext : p_w ∈ stationaryCylinder4 E_col.W_ext := by
    change spatialProj4 p_w ∈ E_col.W_ext
    rw [hsp_pw, ← hγ0]; exact hγ0_Wext
  have hpw_flow : p_w = stationaryFlow4 (p_w 0) x0_w := by
    ext μ; cases μ using Fin.cases <;>
      simp only [x0_w, ← hsp_pw, stationaryFlow4, spacetimePoint4, spatialProj4,
        Fin.cases_zero, Fin.cases_succ, zero_add]
  have hg_pw : S₀.g p_w = S₀.g x0_w := by
    conv_lhs => rw [hpw_flow]
    exact S₀.g_stationaryFlow4_eq (p_w 0) (E_col.W_ext_sub_Ω₃ hx0_Wext)
  have hZext_pw_eq : E_col.Z_ext p_w = E_col.Z_ext x0_w := by
    ext μ
    rw [← E_col.periodic_flow.flow_generator _ hpw_Wext μ,
        ← E_col.periodic_flow.flow_generator _ hx0_Wext μ]
    have hfl : (fun τ : ℝ => E_col.Φ_ext τ p_w μ) =
        fun τ : ℝ => E_col.Φ_ext τ x0_w μ + ((p_w 0) • basisVec4 0 : Vec4) μ := by
      ext τ; conv_lhs => rw [hpw_flow]
      rw [E_col.periodic_flow.flow_stationary τ (p_w 0) x0_w hx0_Wext,
          stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have hZext_γ0 : E_col.Z_ext (spacetimePoint4 0 (γ 0)) = S₀.Z_col p_w := by
    rw [hγ0]
    change E_col.Z_ext x0_w = S₀.Z_col p_w
    rw [← hZext_pw_eq, E_col.agrees_Z_on_W_inv p_w hpw_Winv]
  have hg_γ0 : S₀.g (spacetimePoint4 0 (γ 0)) = S₀.g p_w := by
    rw [hγ0]; exact hg_pw.symm
  have hZ_tang_w0 : S₀.Z_col p_w = S₀.tangEmbedVec4 w₀ (S₀.sphereGen3 w₀) := by
    dsimp only [p_w]
    rw [S₀.Z_col_horizonEmbed4 hw₀_ssh]
    have horth : (∑ i : Fin 3, w₀ i * S₀.sphereGen3 w₀ i) = 0 :=
      S₀.sphereGen3_tangent_unitSphere3 hw₀_sph
    unfold tangEmbedVec4
    rw [tangProj3_eq_self_of_orth horth]
  have hX_γ0_pos : 0 < X_ext (γ 0) := by
    dsimp only [X_ext]; unfold killingNorm4 quadForm4
    rw [hZext_γ0, hg_γ0, hZ_tang_w0]
    have horth : (∑ i : Fin 3, w₀ i * S₀.sphereGen3 w₀ i) = 0 :=
      S₀.sphereGen3_tangent_unitSphere3 hw₀_sph
    have hb := S₀.bilinForm3_sphereMetric3 w₀ (S₀.sphereGen3 w₀) (S₀.sphereGen3 w₀)
    rw [horth, zero_mul, zero_add] at hb
    dsimp only [p_w]
    rw [← hb]
    exact S₀.horizonOrbitNormSq3_pos_on_regSphere3 hw₀_reg
  have hK_orth_Z :
      bilinForm4 (S₀.g p_w) (S₀.orientedGen4 p_w) (S₀.Z_col p_w) = 0 := by
    rw [hZ_tang_w0]
    exact S₀.orientedGen4_orth_tangEmbedVec4 hw₀_sph (S₀.sphereGen3 w₀)
  have hK_orth_K :
      bilinForm4 (S₀.g p_w) (S₀.orientedGen4 p_w) (S₀.orientedGen4 p_w) = 0 :=
    S₀.orientedGen4_null_on_horizon hp_w_H
  have hεK_ne : S₀.ε_K ≠ 0 := S₀.ε_K_ne_zero
  have hTZ_γ0 : TZ_ext (γ 0) = S₀.Ω_rot * X_ext (γ 0) := by
    dsimp only [TZ_ext, X_ext]
    unfold killingNorm4 quadForm4
    rw [hZext_γ0, hg_γ0]
    have hst_eq : stationaryVec4 (spacetimePoint4 0 (γ 0)) = stationaryVec4 p_w := rfl
    rw [hst_eq]
    have hK_def : S₀.orientedGen4 p_w =
        S₀.ε_K • (stationaryVec4 p_w - S₀.Ω_rot • S₀.Z_col p_w) := rfl
    rw [hK_def, bilinForm4_smul_left, bilinForm4_sub_left, bilinForm4_smul_left] at hK_orth_Z
    have hsub0 : bilinForm4 (S₀.g p_w) (stationaryVec4 p_w) (S₀.Z_col p_w) -
        S₀.Ω_rot * bilinForm4 (S₀.g p_w) (S₀.Z_col p_w) (S₀.Z_col p_w) = 0 :=
      (mul_eq_zero.mp hK_orth_Z).resolve_left hεK_ne
    linarith
  have hW_γ0 : W₃_ext (γ 0) = 0 := by
    dsimp only [W₃_ext]
    unfold orbitAreaInvariant4 killingNorm4 quadForm4
    rw [hZext_γ0, hg_γ0]
    have hst_eq : stationaryVec4 (spacetimePoint4 0 (γ 0)) = stationaryVec4 p_w := rfl
    rw [hst_eq]
    have hK_def : S₀.orientedGen4 p_w =
        S₀.ε_K • (stationaryVec4 p_w - S₀.Ω_rot • S₀.Z_col p_w) := rfl
    have hKT0 : bilinForm4 (S₀.g p_w) (S₀.orientedGen4 p_w) (stationaryVec4 p_w) = 0 := by
      have hT_eq : stationaryVec4 p_w = S₀.ε_K • S₀.orientedGen4 p_w + S₀.Ω_rot • S₀.Z_col p_w := by
        have hε2 : S₀.ε_K ^ 2 = 1 := S₀.ε_K_sq
        ext μ; rw [hK_def]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -(stationaryVec4 p_w μ - S₀.Ω_rot * S₀.Z_col p_w μ) * hε2
      rw [hT_eq, bilinForm4_add_right, bilinForm4_smul_right, bilinForm4_smul_right,
          hK_orth_K, hK_orth_Z, mul_zero, mul_zero, add_zero]
    rw [hK_def, bilinForm4_smul_left, bilinForm4_sub_left, bilinForm4_smul_left] at hKT0
    have hTT_eq : bilinForm4 (S₀.g p_w) (stationaryVec4 p_w) (stationaryVec4 p_w) =
        S₀.Ω_rot * bilinForm4 (S₀.g p_w) (S₀.Z_col p_w) (stationaryVec4 p_w) := by
      have h1 := (mul_eq_zero.mp hKT0).resolve_left hεK_ne
      linarith
    have hsym_p := (S₀.vacuum.lorentzian p_w (S₀.W_col_sub hp_w_col)).symm
    have hTZ_eq : bilinForm4 (S₀.g p_w) (stationaryVec4 p_w) (S₀.Z_col p_w) =
        S₀.Ω_rot * bilinForm4 (S₀.g p_w) (S₀.Z_col p_w) (S₀.Z_col p_w) := by
      rw [hK_def, bilinForm4_smul_left, bilinForm4_sub_left, bilinForm4_smul_left] at hK_orth_Z
      have h1 := (mul_eq_zero.mp hK_orth_Z).resolve_left hεK_ne
      linarith
    rw [bilinForm4_symm hsym_p (S₀.Z_col p_w) (stationaryVec4 p_w)] at hTT_eq
    rw [hTT_eq, hTZ_eq]; ring
  -- Limit along `nhdsWithin 0 (Set.Ioi 0)`:
  have hlhs_lim :
      Tendsto (fun s : ℝ => TZ_ext (γ s) / X_ext (γ s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds S₀.Ω_rot) := by
    have hTZ_ca : ContinuousAt (TZ_ext ∘ γ) 0 :=
      (hTZ_ext_cont.continuousAt (E_col.W_ext_open.mem_nhds hγ0_Wext)).comp hγ_ca
    have hX_ca : ContinuousAt (X_ext ∘ γ) 0 :=
      (hX_ext_cd.continuousOn.continuousAt (E_col.W_ext_open.mem_nhds hγ0_Wext)).comp hγ_ca
    have hdiv_ca : ContinuousAt (fun s : ℝ => TZ_ext (γ s) / X_ext (γ s)) 0 :=
      hTZ_ca.div hX_ca (ne_of_gt hX_γ0_pos)
    have hval0 : TZ_ext (γ 0) / X_ext (γ 0) = S₀.Ω_rot := by
      rw [hTZ_γ0, mul_div_cancel_right₀ _ (ne_of_gt hX_γ0_pos)]
    rw [← hval0]
    exact hdiv_ca.tendsto.mono_left nhdsWithin_le_nhds
  have hrhs_lim :
      Tendsto (fun s : ℝ =>
          ekOmega G_tw.M a_KS (Real.sqrt (W₃_ext (γ s))) (W_pot.z_Weyl (γ s)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (a_KS / (2 * G_tw.M ^ 2))) := by
    have hW_ca : ContinuousAt (fun s : ℝ => Real.sqrt (W₃_ext (γ s))) 0 :=
      Real.continuous_sqrt.continuousAt.comp
        ((hW_ext_cd.continuousOn.continuousAt (E_col.W_ext_open.mem_nhds hγ0_Wext)).comp hγ_ca)
    have hz_ca : ContinuousAt (fun s : ℝ => W_pot.z_Weyl (γ s)) 0 :=
      (W_pot.z_Weyl_smooth.continuousOn.continuousAt
        (W_pot.W_ball'_open.mem_nhds hγ0_Wball')).comp hγ_ca
    have hr0_ca : ContinuousAt
        (fun s : ℝ => ekWeylR0 (Real.sqrt (W₃_ext (γ s))) (W_pot.z_Weyl (γ s))) 0 := by
      unfold ekWeylR0
      exact Real.continuous_sqrt.continuousAt.comp ((hW_ca.pow 2).add (hz_ca.pow 2))
    have hW0_sq : Real.sqrt (W₃_ext (γ 0)) = 0 := by rw [hW_γ0, Real.sqrt_zero]
    have hz0 : W_pot.z_Weyl (γ 0) = 0 := by rw [hγ0]; exact W_pot.z_Weyl_on_horizon w₀ hw₀_sph
    have hr0_0 : ekWeylR0 (Real.sqrt (W₃_ext (γ 0))) (W_pot.z_Weyl (γ 0)) = 0 := by
      unfold ekWeylR0; rw [hW0_sq, hz0]; norm_num
    have hden0_ne :
        ((G_tw.M + ekWeylR0 (Real.sqrt (W₃_ext (γ 0))) (W_pot.z_Weyl (γ 0))) ^ 2 + G_tw.M ^ 2) ^ 2 -
          G_tw.M ^ 2 * (Real.sqrt (W₃_ext (γ 0))) ^ 2 ≠ 0 := by
      rw [hr0_0, hW0_sq]
      have hM_ne : G_tw.M ≠ 0 := ne_of_gt G_tw.M_pos
      have : ((G_tw.M + 0) ^ 2 + G_tw.M ^ 2) ^ 2 - G_tw.M ^ 2 * 0 ^ 2 = 4 * G_tw.M ^ 4 := by ring
      rw [this]; positivity
    have hom_ca : ContinuousAt
        (fun s : ℝ => ekOmega G_tw.M a_KS (Real.sqrt (W₃_ext (γ s))) (W_pot.z_Weyl (γ s))) 0 := by
      unfold ekOmega
      exact ((continuousAt_const.mul (continuousAt_const.add hr0_ca)).div
        ((((continuousAt_const.add hr0_ca).pow 2).add continuousAt_const).pow 2 |>.sub
          (continuousAt_const.mul (hW_ca.pow 2))) hden0_ne)
    have hval0 :
        ekOmega G_tw.M a_KS (Real.sqrt (W₃_ext (γ 0))) (W_pot.z_Weyl (γ 0)) =
          a_KS / (2 * G_tw.M ^ 2) := by
      unfold ekOmega; dsimp only []
      rw [hr0_0, hW0_sq]
      have hM_ne : G_tw.M ≠ 0 := ne_of_gt G_tw.M_pos
      field_simp [hM_ne]; ring
    rw [← hval0]
    exact hom_ca.tendsto.mono_left nhdsWithin_le_nhds
  -- Eventual equality of LHS and RHS on `nhdsWithin 0 (Set.Ioi 0)`:
  have hev_eq :
      (fun s : ℝ => TZ_ext (γ s) / X_ext (γ s)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun s : ℝ => ekOmega G_tw.M a_KS (Real.sqrt (W₃_ext (γ s))) (W_pot.z_Weyl (γ s)) := by
    have hX_ca : ContinuousAt (X_ext ∘ γ) 0 :=
      (hX_ext_cd.continuousOn.continuousAt (E_col.W_ext_open.mem_nhds hγ0_Wext)).comp hγ_ca
    have hev_Xpos : ∀ᶠ s in nhds (0 : ℝ), 0 < X_ext (γ s) :=
      hX_ca.eventually (lt_mem_nhds hX_γ0_pos)
    have hev_in : ∀ᶠ s in nhds (0 : ℝ), (1 + s) • w₀ ∈ exteriorBall3 S₀.r_in :=
      hray_cd.continuous.continuousAt.eventually
        ((isOpen_exteriorBall3 S₀.r_in).mem_nhds h0_ext_in)
    filter_upwards [nhdsWithin_le_nhds (hev_Xpos.and hev_in), self_mem_nhdsWithin]
      with s ⟨hXs_pos, h_rin⟩ hs_pos
    have hs_pos' : 0 < s := hs_pos
    have hu_ext1 : (1 + s) • w₀ ∈ exteriorBall3 1 := by
      change (1 : ℝ) ^ 2 < euclidNormSq3 ((1 + s) • w₀)
      have h1 : euclidNormSq3 ((1 + s) • w₀) = (1 + s) ^ 2 * euclidNormSq3 w₀ := by
        unfold euclidNormSq3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      have hw1 : euclidNormSq3 w₀ = 1 := hw₀_sph
      rw [h1, hw1]; nlinarith
    have hγs_Q : γ s ∈ S₀.Q := by
      rw [S₀.Q_eq_image]; exact ⟨(1 + s) • w₀, hu_ext1, rfl⟩
    have hZ_ag : E_col.Z_ext (spacetimePoint4 0 (γ s)) = A.Z (spacetimePoint4 0 (γ s)) :=
      E_col.agrees_Z_on_Q _ ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hγs_Q)
    have hγs_off : γ s ∈ offAxisQ4 S A := by
      refine ⟨hγs_Q, fun hAZ0 => ?_⟩
      dsimp only [X_ext] at hXs_pos
      unfold killingNorm4 quadForm4 at hXs_pos
      rw [hZ_ag, hAZ0] at hXs_pos
      unfold bilinForm4 at hXs_pos
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hXs_pos
    have hfd := offAxis_frame_dragging_eq_ekOmega4 S A E_col G_tw D_out W_pot (γ s) hγs_off
    rw [hom_a] at hfd
    have hTZ_ag : TZ_ext (γ s) =
        bilinForm4 (S₀.g (spacetimePoint4 0 (γ s)))
          (stationaryVec4 (spacetimePoint4 0 (γ s))) (A.Z (spacetimePoint4 0 (γ s))) := by
      dsimp only [TZ_ext]; rw [hZ_ag]
    rw [hTZ_ag, ← (hXW_eq_Q (γ s) hγs_Q).1, ← (hXW_eq_Q (γ s) hγs_Q).2]
    exact hfd
  exact tendsto_nhds_unique (hlhs_lim.congr' hev_eq) hrhs_lim

/-- Complete `{0, 3}` Killing Gram block determination on `S.toExterior.exteriorDomain` off-axis:
`g(Z, Z) = ekErnstX M ρ z_Weyl`, `g(T, Z) = ekErnstX M ρ z_Weyl * ekOmega M a_KS ρ z_Weyl`, and
`g(T, T) = -W₃ / ekErnstX M ρ z_Weyl + ekErnstX M ρ z_Weyl * (ekOmega M a_KS ρ z_Weyl)²`. -/
theorem offAxis_killing_block_eq_ekErnst4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    let S₀ := S.toExterior
    let a_KS : ℝ := D_out.ε_z * W_pot.a_W
    let W₃ : Vec3 → ℝ := fun q =>
      orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q)
    let ρ : Vec3 → ℝ := fun q => Real.sqrt (W₃ q)
    ∀ x ∈ S₀.exteriorDomain,
      A.Z x ≠ 0 →
        let q := spatialProj4 x
        let X_ek := ekErnstX G_tw.M (ρ q) (W_pot.z_Weyl q)
        let ω_ek := ekOmega G_tw.M a_KS (ρ q) (W_pot.z_Weyl q)
        killingNorm4 A.Z S₀.g x = X_ek ∧
        bilinForm4 (S₀.g x) (stationaryVec4 x) (A.Z x) = X_ek * ω_ek ∧
        killingNorm4 stationaryVec4 S₀.g x = -W₃ q / X_ek + X_ek * ω_ek ^ 2 := by
  intro S₀ a_KS W₃ ρ x hx_E hZx_ne q X_ek ω_ek
  have hq_Q : q ∈ S₀.Q := hx_E
  have hx0_E : spacetimePoint4 0 q ∈ S₀.exteriorDomain :=
    (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q).mpr hq_Q
  have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 q) := by
    ext μ; cases μ using Fin.cases <;>
      simp only [q, stationaryFlow4, spacetimePoint4, spatialProj4,
        Fin.cases_zero, Fin.cases_succ, zero_add]
  have hZ_st : A.Z x = A.Z (spacetimePoint4 0 q) := by
    ext μ
    rw [← A.periodic_flow.flow_generator _ hx_E μ,
        ← A.periodic_flow.flow_generator _ hx0_E μ]
    have hfl : (fun τ : ℝ => A.Φ τ x μ) =
        fun τ : ℝ => A.Φ τ (spacetimePoint4 0 q) μ + ((x 0) • basisVec4 0 : Vec4) μ := by
      ext τ; conv_lhs => rw [hst]
      rw [A.periodic_flow.flow_stationary τ (x 0) _ hx0_E, stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have hg_st : S₀.g x = S₀.g (spacetimePoint4 0 q) := by
    conv_lhs => rw [hst]
    exact S₀.g_stationaryFlow4_eq (x 0) (S₀.Q_sub_Ω₃ hx0_E)
  have hZq_ne : A.Z (spacetimePoint4 0 q) ≠ 0 := by rwa [← hZ_st]
  have hq_off : q ∈ offAxisQ4 S A := ⟨hq_Q, hZq_ne⟩
  have hX_eq : killingNorm4 A.Z S₀.g (spacetimePoint4 0 q) = X_ek :=
    (ernst_potentials_eq_ekErnst_off_axis4 S A E_col G_tw D_out W_pot q hq_Q hZq_ne).1
  obtain ⟨_, _, hom_a, _⟩ := horizon_angular_velocity_eq_extremal4 S A E_col G_tw D_out W_pot
  have hfd := offAxis_frame_dragging_eq_ekOmega4 S A E_col G_tw D_out W_pot q hq_off
  dsimp only [] at hfd
  rw [hom_a] at hfd
  have hX_pos : 0 < killingNorm4 A.Z S₀.g (spacetimePoint4 0 q) :=
    ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hZq_ne).1
  have hXek_ne : X_ek ≠ 0 := ne_of_gt (hX_eq ▸ hX_pos)
  have hTZ0 : bilinForm4 (S₀.g (spacetimePoint4 0 q))
      (stationaryVec4 (spacetimePoint4 0 q)) (A.Z (spacetimePoint4 0 q)) = X_ek * ω_ek := by
    change bilinForm4 (S₀.g (spacetimePoint4 0 q))
        (stationaryVec4 (spacetimePoint4 0 q)) (A.Z (spacetimePoint4 0 q)) /
      killingNorm4 A.Z S₀.g (spacetimePoint4 0 q) = ω_ek at hfd
    rw [hX_eq] at hfd
    have := (div_eq_iff hXek_ne).mp hfd
    linarith
  have hW_def : W₃ q = (X_ek * ω_ek) ^ 2 -
      killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 q) * X_ek := by
    dsimp only [W₃]; unfold orbitAreaInvariant4
    rw [hTZ0, hX_eq]
  have hTT0 : killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 q) =
      -W₃ q / X_ek + X_ek * ω_ek ^ 2 := by
    field_simp [hXek_ne]
    linarith [hW_def]
  have hX_x : killingNorm4 A.Z S₀.g x = killingNorm4 A.Z S₀.g (spacetimePoint4 0 q) := by
    unfold killingNorm4 quadForm4; rw [hg_st, hZ_st]
  have hTZ_x : bilinForm4 (S₀.g x) (stationaryVec4 x) (A.Z x) =
      bilinForm4 (S₀.g (spacetimePoint4 0 q))
        (stationaryVec4 (spacetimePoint4 0 q)) (A.Z (spacetimePoint4 0 q)) := by
    rw [hg_st, hZ_st]; rfl
  have hTT_x : killingNorm4 stationaryVec4 S₀.g x =
      killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 q) := by
    unfold killingNorm4 quadForm4; rw [hg_st]; rfl
  exact ⟨hX_x.trans hX_eq, hTZ_x.trans hTZ0, hTT_x.trans hTT0⟩

/-! ### 3. Global cylindrical-Weyl ↔ Kerr–Schild diffeomorphism & `Ric(ekWeylMetric4 M a) = 0` -/

/-- Open half-space `{y ∈ ℝ⁴ | 0 < y 1}` for 4D Weyl–Papapetrou coordinates `y = (t_W, ρ, z, φ_W)`. -/
def weylHalfSpace4 : Set Vec4 :=
  {y : Vec4 | 0 < y 1}

lemma isOpen_weylHalfSpace4 : IsOpen weylHalfSpace4 :=
  isOpen_Ioi.preimage (continuous_apply 1)

/-- Open punctured spatial cylinder `{u ∈ ℝ⁴ | u₁² + u₂² + u₃² ≠ 0} = ℝ × (ℝ³ \ {0})` for global
cylindrical-Weyl Cartesian coordinates `u = (t_W, u₁, u₂, z)` (regular across both symmetry axis rays
`u₁ = u₂ = 0, z ≠ 0`). -/
def weylCylDomain4 : Set Vec4 :=
  {u : Vec4 | (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 ≠ 0}

lemma isOpen_weylCylDomain4 : IsOpen weylCylDomain4 :=
  isOpen_ne.preimage
    ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
      ((continuous_apply 3).pow 2))

/-- Closed-form `c = 0` Extremal Kerr transverse Weyl conformal factor
`F_EK(M; ρ, z) = ekPolarSig2 M (ekWeylR0 ρ z) z / (ekWeylR0 ρ z) ^ 4`. -/
def ekConformalF (M ρ z : ℝ) : ℝ :=
  let r0 := ekWeylR0 ρ z
  ekPolarSig2 M r0 z / r0 ^ 4

lemma ekConformalF_pos {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (z : ℝ) :
    0 < ekConformalF M ρ z := by
  unfold ekConformalF
  have hr : 0 < ekWeylR0 ρ z := ekWeylR0_pos hρ z
  exact div_pos (ekPolarSig2_pos hM hr z) (pow_pos hr 4)

lemma contDiffOn_ekConformalF {M : ℝ} (_hM : 0 < M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ekConformalF M p.1 p.2) weylHalfPlane := by
  unfold ekConformalF
  have hr := contDiffOn_ekWeylR0
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ekPolarSig2 M (ekWeylR0 p.1 p.2) p.2) weylHalfPlane := by
    unfold ekPolarSig2
    exact ((hr.pow 2).mul (((contDiffOn_const (c := M)).add hr).pow 2)).add
      ((contDiffOn_const (c := M ^ 2)).mul (contDiff_snd.pow 2).contDiffOn)
  exact hnum.div (hr.pow 4) fun p hp => pow_ne_zero 4 (ne_of_gt (ekWeylR0_pos hp p.2))

private lemma det_fin4_eq4 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 *
        (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
         A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
         A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 *
        (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
         A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
         A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 *
        (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
         A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
         A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 *
        (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
         A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
         A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply]
  change (-1 : ℝ) ^ (0 : ℕ) * A 0 0 *
      ((-1 : ℝ) ^ (0 : ℕ) * A 1 1 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 2 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 2) +
       (-1 : ℝ) ^ (1 : ℕ) * A 1 2 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 1 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 1) +
       (-1 : ℝ) ^ (2 : ℕ) * A 1 3 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 1 * A 3 2 + (-1 : ℝ) ^ (1 : ℕ) * A 2 2 * A 3 1)) +
    (-1 : ℝ) ^ (1 : ℕ) * A 0 1 *
      ((-1 : ℝ) ^ (0 : ℕ) * A 1 0 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 2 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 2) +
       (-1 : ℝ) ^ (1 : ℕ) * A 1 2 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 0) +
       (-1 : ℝ) ^ (2 : ℕ) * A 1 3 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 2 + (-1 : ℝ) ^ (1 : ℕ) * A 2 2 * A 3 0)) +
    (-1 : ℝ) ^ (2 : ℕ) * A 0 2 *
      ((-1 : ℝ) ^ (0 : ℕ) * A 1 0 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 1 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 1) +
       (-1 : ℝ) ^ (1 : ℕ) * A 1 1 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 3 + (-1 : ℝ) ^ (1 : ℕ) * A 2 3 * A 3 0) +
       (-1 : ℝ) ^ (2 : ℕ) * A 1 3 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 1 + (-1 : ℝ) ^ (1 : ℕ) * A 2 1 * A 3 0)) +
    (-1 : ℝ) ^ (3 : ℕ) * A 0 3 *
      ((-1 : ℝ) ^ (0 : ℕ) * A 1 0 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 1 * A 3 2 + (-1 : ℝ) ^ (1 : ℕ) * A 2 2 * A 3 1) +
       (-1 : ℝ) ^ (1 : ℕ) * A 1 1 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 2 + (-1 : ℝ) ^ (1 : ℕ) * A 2 2 * A 3 0) +
       (-1 : ℝ) ^ (2 : ℕ) * A 1 2 * ((-1 : ℝ) ^ (0 : ℕ) * A 2 0 * A 3 1 + (-1 : ℝ) ^ (1 : ℕ) * A 2 1 * A 3 0)) = _
  norm_num
  ring

private lemma ricci4_congr_open4 {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ w ∈ U, g₁ w = g₂ w) {z : Vec4} (hz : z ∈ U) (i j : Fin 4) :
    ricci4 g₁ z i j = ricci4 g₂ z i j := by
  have hchris : ∀ w ∈ U, ∀ σ μ ν : Fin 4, christoffel4 g₁ w σ μ ν = christoffel4 g₂ w σ μ ν := by
    intro w hw σ μ ν
    unfold christoffel4
    rw [heq w hw]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun ρ _ => ?_)
    have hev : ∀ a b : Fin 4, (fun y => g₁ y a b) =ᶠ[nhds w] (fun y => g₂ y a b) := by
      intro a b
      filter_upwards [hU.mem_nhds hw] with y hy
      exact congr_fun (congr_fun (heq y hy) a) b
    rw [pderiv4_eq_of_eventuallyEq (hev ν ρ) μ,
        pderiv4_eq_of_eventuallyEq (hev μ ρ) ν,
        pderiv4_eq_of_eventuallyEq (hev μ ν) ρ]
  unfold ricci4 riemann4
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hevc : ∀ a b c : Fin 4,
      (fun y => christoffel4 g₁ y a b c) =ᶠ[nhds z] (fun y => christoffel4 g₂ y a b c) := by
    intro a b c
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hchris w hw a b c
  rw [pderiv4_eq_of_eventuallyEq (hevc σ j i) σ,
      pderiv4_eq_of_eventuallyEq (hevc σ σ i) j]
  simp_rw [hchris z hz]

/-- Exact `{0, 3} ⊕ {1, 2}` block-diagonal 4D Weyl–Papapetrou metric `ekWeylMetric4 M a` of
extremal Kerr (`|a| = M > 0`) on `weylHalfSpace4` (`y = (t_W, ρ, z, φ_W)`). -/
def ekWeylMetric4 (M a : ℝ) : Sym2Field4 :=
  fun y =>
    let ρ := y 1
    let z := y 2
    let X := ekErnstX M ρ z
    let om_ek := ekOmega M a ρ z
    let F := ekConformalF M ρ z
    let g00 := -ρ ^ 2 / X + X * om_ek ^ 2
    let g03 := X * om_ek
    Matrix.of (tab4
      (tab4 g00 0 0 g03)
      (tab4 0 F 0 0)
      (tab4 0 0 F 0)
      (tab4 g03 0 0 X))

lemma isSymm_ekWeylMetric4 (M a : ℝ) (y : Vec4) :
    (ekWeylMetric4 M a y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ekWeylMetric4]
  fin_cases i <;> fin_cases j <;> rfl


/-- Direct transition map `weylToEF4 M a : weylHalfSpace4 → ingoingEFDomain4` from Weyl–Papapetrou
coordinates `y = (t_W, ρ, z, φ_W)` (`0 < ρ`) to ingoing Eddington–Finkelstein coordinates
`(v, r, y_EF, φ_EF)`. -/
def weylToEF4 (M a : ℝ) (y : Vec4) : Vec4 :=
  let r0 := ekWeylR0 (y 1) (y 2)
  let r := M + r0
  mkVec4 (y 0 + r + 2 * M * Real.log r0 - 2 * M ^ 2 / r0)
    r
    (y 2 / r0)
    (y 3 + a / r0)

lemma mapsTo_weylToEF4 {M : ℝ} (hM : 0 < M) (a : ℝ) :
    MapsTo (weylToEF4 M a) weylHalfSpace4 ingoingEFDomain4 := by
  intro y hy
  have hρ : 0 < y 1 := hy
  have hr0 : 0 < ekWeylR0 (y 1) (y 2) := ekWeylR0_pos hρ (y 2)
  refine ⟨?_, ?_⟩
  · simp only [weylToEF4, mkVec4_one]
    linarith
  · simp only [weylToEF4, mkVec4_two]
    rw [abs_div, abs_of_pos hr0, div_lt_one hr0]
    have hsq : |y 2| ^ 2 < (ekWeylR0 (y 1) (y 2)) ^ 2 := by
      rw [sq_abs, ekWeylR0_sq]
      linarith [sq_pos_of_pos hρ]
    exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hr0) hsq

lemma contDiffOn_ekWeylR0_4 :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => ekWeylR0 (y 1) (y 2)) weylHalfSpace4 :=
  contDiffOn_ekWeylR0.comp
    ((contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 weylHalfSpace4).prodMk
      (contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 weylHalfSpace4))
    fun _ hy => hy

lemma contDiffOn_weylToEF4 (M a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (weylToEF4 M a) weylHalfSpace4 := by
  rw [contDiffOn_pi]
  intro μ
  have hc0 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 0 weylHalfSpace4
  have hc2 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 weylHalfSpace4
  have hc3 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 3 weylHalfSpace4
  have hr0 := contDiffOn_ekWeylR0_4
  have hr0_ne : ∀ y ∈ weylHalfSpace4, ekWeylR0 (y 1) (y 2) ≠ 0 :=
    fun y hy => ne_of_gt (ekWeylR0_pos hy (y 2))
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : Vec4 => Real.log (ekWeylR0 (y 1) (y 2))) weylHalfSpace4 :=
    fun y hy =>
      ((hr0.contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy)).log (hr0_ne y hy)).contDiffWithinAt
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, weylToEF4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact ((hc0.add ((contDiffOn_const (c := M)).add hr0)).add
      ((contDiffOn_const (c := 2 * M)).mul hlog)).sub
      ((contDiffOn_const (c := 2 * M ^ 2)).div hr0 hr0_ne)
  · exact (contDiffOn_const (c := M)).add hr0
  · exact hc2.div hr0 hr0_ne
  · exact hc3.add ((contDiffOn_const (c := a)).div hr0 hr0_ne)

private lemma pderiv4_ekWeylR0_4 {y : Vec4} (hy : y ∈ weylHalfSpace4) :
    pderiv4 0 (fun w : Vec4 => ekWeylR0 (w 1) (w 2)) y = 0 ∧
    pderiv4 1 (fun w : Vec4 => ekWeylR0 (w 1) (w 2)) y = y 1 / ekWeylR0 (y 1) (y 2) ∧
    pderiv4 2 (fun w : Vec4 => ekWeylR0 (w 1) (w 2)) y = y 2 / ekWeylR0 (y 1) (y 2) ∧
    pderiv4 3 (fun w : Vec4 => ekWeylR0 (w 1) (w 2)) y = 0 := by
  have hr0_pos : 0 < ekWeylR0 (y 1) (y 2) := ekWeylR0_pos hy (y 2)
  have hr0_ne : ekWeylR0 (y 1) (y 2) ≠ 0 := ne_of_gt hr0_pos
  have hdiff : DifferentiableAt ℝ (fun w : Vec4 => ekWeylR0 (w 1) (w 2)) y :=
    ((contDiffOn_ekWeylR0_4.contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hd0 : pderiv4 0 (fun w : Vec4 => ekWeylR0 (w 1) (w 2)) y = 0 := by
    apply pderiv4_eq_zero_of_indep hdiff
    intro t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
  have hd3 : pderiv4 3 (fun w : Vec4 => ekWeylR0 (w 1) (w 2)) y = 0 := by
    apply pderiv4_eq_zero_of_indep hdiff
    intro t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
  have hsq_pos : 0 < (y 1) ^ 2 + (y 2) ^ 2 := by rw [← ekWeylR0_sq]; exact sq_pos_of_pos hr0_pos
  have hd1 : pderiv4 1 (fun w : Vec4 => ekWeylR0 (w 1) (w 2)) y = y 1 / ekWeylR0 (y 1) (y 2) := by
    apply pderiv4_eq_of_hasDerivAt hdiff
    have hfn : (fun t : ℝ => ekWeylR0 ((y + t • basisVec4 1) 1) ((y + t • basisVec4 1) 2)) =
        fun t : ℝ => Real.sqrt ((y 1 + t) ^ 2 + (y 2) ^ 2) := by
      ext t; unfold ekWeylR0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
    rw [hfn]
    have hq : HasDerivAt (fun t : ℝ => (y 1 + t) ^ 2 + (y 2) ^ 2) (2 * y 1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => y 1 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (y 1)
      have h2 := (h1.pow 2).add_const ((y 2) ^ 2)
      have heq : ((2 : ℕ) : ℝ) * (y 1 + 0) ^ (2 - 1) * 1 = 2 * y 1 := by norm_num
      rwa [heq] at h2
    have hs := hq.sqrt (by rw [add_zero]; exact ne_of_gt hsq_pos)
    have hval : (2 * y 1) / (2 * Real.sqrt ((y 1 + 0) ^ 2 + (y 2) ^ 2)) =
        y 1 / ekWeylR0 (y 1) (y 2) := by
      rw [add_zero]; unfold ekWeylR0; field_simp [hr0_ne]
    rwa [hval] at hs
  have hd2 : pderiv4 2 (fun w : Vec4 => ekWeylR0 (w 1) (w 2)) y = y 2 / ekWeylR0 (y 1) (y 2) := by
    apply pderiv4_eq_of_hasDerivAt hdiff
    have hfn : (fun t : ℝ => ekWeylR0 ((y + t • basisVec4 2) 1) ((y + t • basisVec4 2) 2)) =
        fun t : ℝ => Real.sqrt ((y 1) ^ 2 + (y 2 + t) ^ 2) := by
      ext t; unfold ekWeylR0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
    rw [hfn]
    have hq : HasDerivAt (fun t : ℝ => (y 1) ^ 2 + (y 2 + t) ^ 2) (2 * y 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => y 2 + t) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (y 2)
      have h2 := (h1.pow 2).const_add ((y 1) ^ 2)
      have heq : ((2 : ℕ) : ℝ) * (y 2 + 0) ^ (2 - 1) * 1 = 2 * y 2 := by norm_num
      rwa [heq] at h2
    have hs := hq.sqrt (by rw [add_zero]; exact ne_of_gt hsq_pos)
    have hval : (2 * y 2) / (2 * Real.sqrt ((y 1) ^ 2 + (y 2 + 0) ^ 2)) =
        y 2 / ekWeylR0 (y 1) (y 2) := by
      rw [add_zero]; unfold ekWeylR0; field_simp [hr0_ne]
    rwa [hval] at hs
  exact ⟨hd0, hd1, hd2, hd3⟩

lemma jacobianMat4_weylToEF4 (M a : ℝ) {y : Vec4} (hy : y ∈ weylHalfSpace4) :
    let ρ := y 1
    let z := y 2
    let r0 := ekWeylR0 ρ z
    let f' := ((M + r0) ^ 2 + M ^ 2) / r0 ^ 2
    let h' := -a / r0 ^ 2
    jacobianMat4 (weylToEF4 M a) y =
      Matrix.of (tab4
        (tab4 1 (f' * (ρ / r0)) (f' * (z / r0)) 0)
        (tab4 0 (ρ / r0) (z / r0) 0)
        (tab4 0 (-ρ * z / r0 ^ 3) (ρ ^ 2 / r0 ^ 3) 0)
        (tab4 0 (h' * (ρ / r0)) (h' * (z / r0)) 1)) := by
  intro ρ z r0 f' h'
  have hr0_pos : 0 < r0 := ekWeylR0_pos hy z
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
  have hr0_d : DifferentiableAt ℝ (fun w : Vec4 => ekWeylR0 (w 1) (w 2)) y :=
    ((contDiffOn_ekWeylR0_4.contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy)).of_le
      (by simp)).differentiableAt one_ne_zero
  obtain ⟨hdr0_0, hdr0_1, hdr0_2, hdr0_3⟩ := pderiv4_ekWeylR0_4 hy
  have hlog_d : DifferentiableAt ℝ (fun w : Vec4 => Real.log (ekWeylR0 (w 1) (w 2))) y :=
    hr0_d.log hr0_ne
  have hp_log : ∀ ν : Fin 4,
      pderiv4 ν (fun w : Vec4 => Real.log (ekWeylR0 (w 1) (w 2))) y =
        pderiv4 ν (fun w : Vec4 => ekWeylR0 (w 1) (w 2)) y / r0 := by
    intro ν
    unfold pderiv4
    rw [(hr0_d.hasFDerivAt.log hr0_ne).fderiv,
        _root_.smul_apply, smul_eq_mul, inv_mul_eq_div]
  have hc0 : DifferentiableAt ℝ (fun w : Vec4 => w 0) y := (coordCLM4 0).differentiableAt
  have hc2 : DifferentiableAt ℝ (fun w : Vec4 => w 2) y := (coordCLM4 2).differentiableAt
  have hc3 : DifferentiableAt ℝ (fun w : Vec4 => w 3) y := (coordCLM4 3).differentiableAt
  have hcd : DifferentiableAt ℝ (fun _ : Vec4 => M) y := differentiableAt_const M
  have hc2M : DifferentiableAt ℝ (fun _ : Vec4 => 2 * M) y := differentiableAt_const (2 * M)
  have hc2M2 : DifferentiableAt ℝ (fun _ : Vec4 => 2 * M ^ 2) y := differentiableAt_const (2 * M ^ 2)
  have hca : DifferentiableAt ℝ (fun _ : Vec4 => a) y := differentiableAt_const a
  have hdiv_2M2 : DifferentiableAt ℝ (fun w : Vec4 => (2 * M ^ 2) / ekWeylR0 (w 1) (w 2)) y := by
    have heq : (fun w : Vec4 => (2 * M ^ 2) / ekWeylR0 (w 1) (w 2)) =
        fun w : Vec4 => (2 * M ^ 2) * (ekWeylR0 (w 1) (w 2))⁻¹ := by
      ext w; exact div_eq_mul_inv _ _
    rw [heq]; exact hc2M2.mul (hr0_d.fun_inv hr0_ne)
  have hdiv_a : DifferentiableAt ℝ (fun w : Vec4 => a / ekWeylR0 (w 1) (w 2)) y := by
    have heq : (fun w : Vec4 => a / ekWeylR0 (w 1) (w 2)) =
        fun w : Vec4 => a * (ekWeylR0 (w 1) (w 2))⁻¹ := by
      ext w; exact div_eq_mul_inv _ _
    rw [heq]; exact hca.mul (hr0_d.fun_inv hr0_ne)
  have hρ2_z2 : ρ ^ 2 + z ^ 2 = r0 ^ 2 := ekWeylR0_sq.symm
  ext μ ν
  unfold jacobianMat4
  dsimp only [Matrix.of_apply]
  fin_cases μ
  · simp only [Fin.zero_eta, weylToEF4, mkVec4_zero, tab4_zero]
    rw [pderiv4_sub (f₁ := fun w => w 0 + (M + ekWeylR0 (w 1) (w 2)) +
            (2 * M) * Real.log (ekWeylR0 (w 1) (w 2)))
          (f₂ := fun w => (2 * M ^ 2) / ekWeylR0 (w 1) (w 2))
          (((hc0.add (hcd.add hr0_d)).add (hc2M.mul hlog_d))) hdiv_2M2,
        pderiv4_add (f₁ := fun w => w 0 + (M + ekWeylR0 (w 1) (w 2)))
          (f₂ := fun w => (2 * M) * Real.log (ekWeylR0 (w 1) (w 2)))
          (hc0.add (hcd.add hr0_d)) (hc2M.mul hlog_d),
        pderiv4_add (f₁ := fun w => w 0) (f₂ := fun w => M + ekWeylR0 (w 1) (w 2))
          hc0 (hcd.add hr0_d),
        pderiv4_add (f₁ := fun _ => M) (f₂ := fun w => ekWeylR0 (w 1) (w 2)) hcd hr0_d,
        pderiv4_const_mul hlog_d,
        pderiv4_div (f₁ := fun _ => 2 * M ^ 2) (f₂ := fun w => ekWeylR0 (w 1) (w 2))
          hc2M2 hr0_d hr0_ne,
        pderiv4_const, pderiv4_const, hp_log]
    fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pderiv4_coord, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, tab4_zero, tab4_one, tab4_two, tab4_three,
        hdr0_0, hdr0_1, hdr0_2, hdr0_3] <;>
      (dsimp only [f', r0, ρ, z] at *; field_simp [hr0_ne]; ring)
  · simp only [Fin.mk_one, weylToEF4, mkVec4_one, tab4_one]
    rw [pderiv4_add (f₁ := fun _ => M) (f₂ := fun w => ekWeylR0 (w 1) (w 2)) hcd hr0_d,
        pderiv4_const]
    fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        tab4_zero, tab4_one, tab4_two, tab4_three,
        hdr0_0, hdr0_1, hdr0_2, hdr0_3, zero_add] <;> rfl
  · simp only [Fin.reduceFinMk, weylToEF4, mkVec4_two, tab4_two]
    rw [pderiv4_div (f₁ := fun w => w 2) (f₂ := fun w => ekWeylR0 (w 1) (w 2)) hc2 hr0_d hr0_ne]
    fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pderiv4_coord, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, tab4_zero, tab4_one, tab4_two, tab4_three,
        hdr0_0, hdr0_1, hdr0_2, hdr0_3]
    · dsimp only [r0] at hr0_ne; field_simp [hr0_ne]; ring
    · dsimp only [r0, ρ, z] at *; field_simp [hr0_ne]; ring
    · dsimp only [r0, ρ, z] at *; field_simp [hr0_ne]; linarith [hρ2_z2]
    · dsimp only [r0] at hr0_ne; field_simp [hr0_ne]; ring
  · simp only [Fin.reduceFinMk, weylToEF4, mkVec4_three, tab4_three]
    rw [pderiv4_add (f₁ := fun w => w 3) (f₂ := fun w => a / ekWeylR0 (w 1) (w 2)) hc3 hdiv_a,
        pderiv4_div (f₁ := fun _ => a) (f₂ := fun w => ekWeylR0 (w 1) (w 2)) hca hr0_d hr0_ne,
        pderiv4_const]
    fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pderiv4_coord, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, tab4_zero, tab4_one, tab4_two, tab4_three,
        hdr0_0, hdr0_1, hdr0_2, hdr0_3] <;>
      (dsimp only [h', r0, ρ, z] at *; field_simp [hr0_ne]; ring)

lemma det_jacobianMat4_weylToEF4 (M a : ℝ) {y : Vec4} (hy : y ∈ weylHalfSpace4) :
    (jacobianMat4 (weylToEF4 M a) y).det = y 1 / (ekWeylR0 (y 1) (y 2)) ^ 2 := by
  have hr0_ne : ekWeylR0 (y 1) (y 2) ≠ 0 := ne_of_gt (ekWeylR0_pos hy (y 2))
  have hsq : (y 1) ^ 2 + (y 2) ^ 2 = (ekWeylR0 (y 1) (y 2)) ^ 2 := ekWeylR0_sq.symm
  have hz2 : (y 2) ^ 2 = (ekWeylR0 (y 1) (y 2)) ^ 2 - (y 1) ^ 2 := by linarith
  rw [jacobianMat4_weylToEF4 M a hy, det_fin4_eq4]
  simp only [Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three]
  field_simp [hr0_ne]
  ring_nf
  rw [hz2]
  ring

lemma pullback_weylToEF4_ingoingEF_eq_ekWeylMetric4
    {M a : ℝ} (hM : 0 < M) (ha : |a| = M) {y : Vec4} (hy : y ∈ weylHalfSpace4) :
    pullbackSym2_4 (weylToEF4 M a) (ingoingEFKerrMetric4 M a) y =
      ekWeylMetric4 M a y := by
  have hρ_pos : 0 < y 1 := hy
  have hρ_ne : y 1 ≠ 0 := ne_of_gt hρ_pos
  have hr0_pos : 0 < ekWeylR0 (y 1) (y 2) := ekWeylR0_pos hρ_pos (y 2)
  have hr0_ne : ekWeylR0 (y 1) (y 2) ≠ 0 := ne_of_gt hr0_pos
  have ha2 : a ^ 2 = M ^ 2 := by rw [← sq_abs, ha]
  have ha3 : a ^ 3 = a * M ^ 2 := by calc a ^ 3 = a * a ^ 2 := by ring
    _ = a * M ^ 2 := by rw [ha2]
  have ha4 : a ^ 4 = M ^ 4 := by calc a ^ 4 = (a ^ 2) ^ 2 := by ring
    _ = M ^ 4 := by rw [ha2]; ring
  have ha5 : a ^ 5 = a * M ^ 4 := by calc a ^ 5 = a * a ^ 4 := by ring
    _ = a * M ^ 4 := by rw [ha4]
  have ha6 : a ^ 6 = M ^ 6 := by calc a ^ 6 = (a ^ 2) ^ 3 := by ring
    _ = M ^ 6 := by rw [ha2]; ring
  have hr0_sq : (ekWeylR0 (y 1) (y 2)) ^ 2 = (y 1) ^ 2 + (y 2) ^ 2 := ekWeylR0_sq
  have hz_sq_eq : (y 2) ^ 2 = (ekWeylR0 (y 1) (y 2)) ^ 2 - (y 1) ^ 2 := by linarith
  have hz3 : (y 2) ^ 3 = y 2 * ((ekWeylR0 (y 1) (y 2)) ^ 2 - (y 1) ^ 2) := by
    calc (y 2) ^ 3 = y 2 * (y 2) ^ 2 := by ring
      _ = y 2 * ((ekWeylR0 (y 1) (y 2)) ^ 2 - (y 1) ^ 2) := by rw [hz_sq_eq]
  have hz4 : (y 2) ^ 4 = ((ekWeylR0 (y 1) (y 2)) ^ 2 - (y 1) ^ 2) ^ 2 := by
    calc (y 2) ^ 4 = ((y 2) ^ 2) ^ 2 := by ring
      _ = ((ekWeylR0 (y 1) (y 2)) ^ 2 - (y 1) ^ 2) ^ 2 := by rw [hz_sq_eq]
  have hz5 : (y 2) ^ 5 = y 2 * ((ekWeylR0 (y 1) (y 2)) ^ 2 - (y 1) ^ 2) ^ 2 := by
    calc (y 2) ^ 5 = y 2 * (y 2) ^ 4 := by ring
      _ = y 2 * ((ekWeylR0 (y 1) (y 2)) ^ 2 - (y 1) ^ 2) ^ 2 := by rw [hz4]
  have hz6 : (y 2) ^ 6 = ((ekWeylR0 (y 1) (y 2)) ^ 2 - (y 1) ^ 2) ^ 3 := by
    calc (y 2) ^ 6 = ((y 2) ^ 2) ^ 3 := by ring
      _ = ((ekWeylR0 (y 1) (y 2)) ^ 2 - (y 1) ^ 2) ^ 3 := by rw [hz_sq_eq]
  have hS2_ne : ekPolarSig2 M (ekWeylR0 (y 1) (y 2)) (y 2) ≠ 0 :=
    ne_of_gt (ekPolarSig2_pos hM hr0_pos (y 2))
  have hNum_ne :
      (((M + ekWeylR0 (y 1) (y 2)) ^ 2 + M ^ 2) ^ 2 - M ^ 2 * (y 1) ^ 2) ≠ 0 := by
    have h1 : (y 1) ^ 2 = (ekWeylR0 (y 1) (y 2)) ^ 2 - (y 2) ^ 2 := by linarith
    rw [h1]
    exact ne_of_gt (ekPolarNum_pos hM (abs_z_le_ekWeylR0 (y 1) (y 2)))
  have hsig_ne :
      (M + ekWeylR0 (y 1) (y 2)) ^ 2 + a ^ 2 * (y 2 / ekWeylR0 (y 1) (y 2)) ^ 2 ≠ 0 := by
    have : 0 < (M + ekWeylR0 (y 1) (y 2)) ^ 2 := by positivity
    have : 0 ≤ a ^ 2 * (y 2 / ekWeylR0 (y 1) (y 2)) ^ 2 := by positivity
    linarith
  have hom_eq :
      1 - (y 2 / ekWeylR0 (y 1) (y 2)) ^ 2 = (y 1) ^ 2 / (ekWeylR0 (y 1) (y 2)) ^ 2 := by
    field_simp [hr0_ne]; linarith
  ext i j
  rw [pullbackSym2_4_apply, jacobianMat4_weylToEF4 M a hy]
  unfold ingoingEFKerrMetric4 weylToEF4 ekWeylMetric4 ekErnstX ekOmega ekConformalF ekPolarSig2
  dsimp only [Matrix.of_apply, mkVec4_one, mkVec4_two]
  simp only [Fin.sum_univ_four, hom_eq]
  unfold ekPolarSig2 at hS2_ne
  fin_cases i <;> fin_cases j <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      tab4_zero, tab4_one, tab4_two, tab4_three]
    field_simp [hρ_ne, hr0_ne, hS2_ne, hNum_ne, hsig_ne]
    ring_nf
    simp only [ha2, ha3, ha4, ha5, ha6, hz_sq_eq, hz3, hz4, hz5, hz6]
    ring

/-- **`SatisfiesEinsteinVacuum4` for `ekWeylMetric4 M a` (`|a| = M > 0`) on `weylHalfSpace4`**:
follows directly from `satisfiesEinsteinVacuum4_kerrSchildKerrMetric4` by composition pullback along
`efToKerrSchild4 a ∘ weylToEF4 M a`. -/
theorem satisfiesEinsteinVacuum4_ekWeylMetric4
    {M a : ℝ} (hM : 0 < M) (ha : |a| = M) :
    SatisfiesEinsteinVacuum4 (ekWeylMetric4 M a) weylHalfSpace4 := by
  have hEF_vac :
      SatisfiesEinsteinVacuum4
        (pullbackSym2_4 (efToKerrSchild4 a) (kerrSchildKerrMetric4 M a)) ingoingEFDomain4 :=
    satisfiesEinsteinVacuum4_pullback_immersion4
      isOpen_ingoingEFDomain4 (isOpen_kerrSchildRegDomain4 a)
      (mapsTo_efToKerrSchild4 a) (contDiffOn_efToKerrSchild4 a)
      (fun z hz => isUnit_iff_ne_zero.mpr (by
        rw [det_jacobianMat4_efToKerrSchild4 a hz]
        exact neg_ne_zero.mpr (ne_of_gt (sigma_pos_of_ingoingEF a hz))))
      (satisfiesEinsteinVacuum4_kerrSchildKerrMetric4 M a)
  have hW_vac :
      SatisfiesEinsteinVacuum4
        (pullbackSym2_4 (weylToEF4 M a)
          (pullbackSym2_4 (efToKerrSchild4 a) (kerrSchildKerrMetric4 M a)))
        weylHalfSpace4 :=
    satisfiesEinsteinVacuum4_pullback_immersion4
      isOpen_weylHalfSpace4 isOpen_ingoingEFDomain4
      (mapsTo_weylToEF4 hM a) (contDiffOn_weylToEF4 M a)
      (fun y hy => isUnit_iff_ne_zero.mpr (by
        rw [det_jacobianMat4_weylToEF4 M a hy]
        exact div_ne_zero (ne_of_gt hy)
          (pow_ne_zero 2 (ne_of_gt (ekWeylR0_pos hy (y 2))))))
      hEF_vac
  have heq_on : ∀ y ∈ weylHalfSpace4,
      pullbackSym2_4 (weylToEF4 M a)
        (pullbackSym2_4 (efToKerrSchild4 a) (kerrSchildKerrMetric4 M a)) y =
      ekWeylMetric4 M a y := by
    intro y hy
    have hz : weylToEF4 M a y ∈ ingoingEFDomain4 := mapsTo_weylToEF4 hM a hy
    have hpb_eq :
        pullbackSym2_4 (weylToEF4 M a)
          (pullbackSym2_4 (efToKerrSchild4 a) (kerrSchildKerrMetric4 M a)) y =
        pullbackSym2_4 (weylToEF4 M a) (ingoingEFKerrMetric4 M a) y :=
      congr_arg (fun M_ef =>
        (jacobianMat4 (weylToEF4 M a) y).transpose * M_ef * jacobianMat4 (weylToEF4 M a) y)
        (pullback_efToKerrSchild4_eq M a hz)
    rw [hpb_eq, pullback_weylToEF4_ingoingEF_eq_ekWeylMetric4 hM ha hy]
  refine ⟨⟨isOpen_weylHalfSpace4, fun μ ν => ?_, fun y hy => ?_⟩, fun y hy μ ν => ?_⟩
  · exact (hW_vac.smooth μ ν).congr fun y hy => by rw [← heq_on y hy]
  · rw [← heq_on y hy]; exact hW_vac.lorentzian y hy
  · rw [← ricci4_congr_open4 isOpen_weylHalfSpace4 heq_on hy μ ν]
    exact hW_vac.ricci_zero y hy μ ν

/-- Global closed-form cylindrical-Weyl → Cartesian Kerr–Schild diffeomorphism
`weylCylToKerrSchild4 M a : weylCylDomain4 → stationaryCylinder4 (extremalKerrExterior3 M)`,
smooth across both symmetry axis rays `u₁ = u₂ = 0, u₃ ≠ 0`. -/
def weylCylToKerrSchild4 (M a : ℝ) (u : Vec4) : Vec4 :=
  let r0 := Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2)
  let r := M + r0
  let α := a / r0
  let v₁ := u 1 * Real.cos α - u 2 * Real.sin α
  let v₂ := u 1 * Real.sin α + u 2 * Real.cos α
  mkVec4 (u 0 + 2 * M * Real.log r0 - 2 * M ^ 2 / r0)
    ((r * v₁ + a * v₂) / r0)
    ((r * v₂ - a * v₁) / r0)
    (r * u 3 / r0)

/-- Global closed-form Cartesian Kerr–Schild → cylindrical-Weyl inverse diffeomorphism
`kerrSchildToWeylCyl4 M a : stationaryCylinder4 (extremalKerrExterior3 M) → weylCylDomain4`. -/
def kerrSchildToWeylCyl4 (M a : ℝ) (x : Vec4) : Vec4 :=
  let r := kerrSchildRadius4 a x
  let r0 := r - M
  let α := a / r0
  let v₁ := r0 * (r * x 1 - a * x 2) / (r ^ 2 + a ^ 2)
  let v₂ := r0 * (r * x 2 + a * x 1) / (r ^ 2 + a ^ 2)
  mkVec4 (x 0 - (2 * M * Real.log r0 - 2 * M ^ 2 / r0))
    (v₁ * Real.cos α + v₂ * Real.sin α)
    (-v₁ * Real.sin α + v₂ * Real.cos α)
    (r0 * x 3 / r)

lemma weylCylR0_pos {u : Vec4} (hu : u ∈ weylCylDomain4) :
    0 < Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
  have hnn : 0 ≤ (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by positivity
  exact Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm hu))

lemma contDiffOn_weylCylToKerrSchild4 (M a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (weylCylToKerrSchild4 M a) weylCylDomain4 := by
  rw [contDiffOn_pi]
  intro μ
  have hc0 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 0 weylCylDomain4
  have hc1 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 weylCylDomain4
  have hc2 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 weylCylDomain4
  have hc3 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 3 weylCylDomain4
  have hsq : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec4 => (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) weylCylDomain4 :=
    ((hc1.pow 2).add (hc2.pow 2)).add (hc3.pow 2)
  have hr0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec4 => Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2)) weylCylDomain4 :=
    fun u hu =>
      ((Real.contDiffAt_sqrt hu).comp u
        (hsq.contDiffAt (isOpen_weylCylDomain4.mem_nhds hu))).contDiffWithinAt
  have hr0_ne : ∀ u ∈ weylCylDomain4,
      Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) ≠ 0 :=
    fun u hu => ne_of_gt (weylCylR0_pos hu)
  have hα : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec4 => a / Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2)) weylCylDomain4 :=
    (contDiffOn_const (c := a)).div hr0 hr0_ne
  have hcos : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec4 => Real.cos (a / Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2)))
      weylCylDomain4 := Real.contDiff_cos.comp_contDiffOn hα
  have hsin : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec4 => Real.sin (a / Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2)))
      weylCylDomain4 := Real.contDiff_sin.comp_contDiffOn hα
  have hv1 := (hc1.mul hcos).sub (hc2.mul hsin)
  have hv2 := (hc1.mul hsin).add (hc2.mul hcos)
  have hr := (contDiffOn_const (c := M)).add hr0
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec4 => Real.log (Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2)))
      weylCylDomain4 :=
    fun u hu =>
      ((hr0.contDiffAt (isOpen_weylCylDomain4.mem_nhds hu)).log (hr0_ne u hu)).contDiffWithinAt
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, weylCylToKerrSchild4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact (hc0.add ((contDiffOn_const (c := 2 * M)).mul hlog)).sub
      ((contDiffOn_const (c := 2 * M ^ 2)).div hr0 hr0_ne)
  · exact ((hr.mul hv1).add ((contDiffOn_const (c := a)).mul hv2)).div hr0 hr0_ne
  · exact ((hr.mul hv2).sub ((contDiffOn_const (c := a)).mul hv1)).div hr0 hr0_ne
  · exact (hr.mul hc3).div hr0 hr0_ne

lemma extremalKerrExterior_reg_and_radius_gt
    {M a : ℝ} (hM : 0 < M) (ha : |a| = M) {x : Vec4}
    (hx : x ∈ stationaryCylinder4 (extremalKerrExterior3 M)) :
    x ∈ kerrSchildRegDomain4 a ∧ M < kerrSchildRadius4 a x := by
  have hExt : (1 : ℝ) < ((x 1) ^ 2 + (x 2) ^ 2) / (2 * M ^ 2) + (x 3) ^ 2 / M ^ 2 := hx
  have hAmb : x ∈ stationaryCylinder4 (extremalKerrAmbient3 M) := by
    change (3 / 4 : ℝ) < ((x 1) ^ 2 + (x 2) ^ 2) / (2 * M ^ 2) + (x 3) ^ 2 / M ^ 2
    linarith
  have hreg : x ∈ kerrSchildRegDomain4 a :=
    (extremalKerrAmbient_sub_kerrSchildRegDomain4 hM ha hAmb).1
  refine ⟨hreg, ?_⟩
  have ha2 : a ^ 2 = M ^ 2 := by rw [← sq_abs, ha]
  have hcmp := (kerrSchildRadius4_cmp_ellipsoid hM hreg).2
  have h2M2 : M ^ 2 + a ^ 2 = 2 * M ^ 2 := by linarith
  change 1 < ((x 1) ^ 2 + (x 2) ^ 2) / (M ^ 2 + a ^ 2) + (x 3) ^ 2 / M ^ 2 ↔
    M < kerrSchildRadius4 a x at hcmp
  rw [h2M2] at hcmp
  exact hcmp.mp hExt

lemma contDiffOn_kerrSchildToWeylCyl4
    {M a : ℝ} (hM : 0 < M) (ha : |a| = M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildToWeylCyl4 M a)
      (stationaryCylinder4 (extremalKerrExterior3 M)) := by
  let U := stationaryCylinder4 (extremalKerrExterior3 M)
  have hU_open : IsOpen U :=
    isOpen_stationaryCylinder4
      (isOpen_lt continuous_const
        ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).div_const _ |>.add
          (((continuous_apply 2).pow 2).div_const _)))
  have hU_sub_reg : U ⊆ kerrSchildRegDomain4 a :=
    fun _ hx => (extremalKerrExterior_reg_and_radius_gt hM ha hx).1
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildRadius4 a) U :=
    (contDiffOn_kerrSchildRadius4 a).mono hU_sub_reg
  have hr0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => kerrSchildRadius4 a x - M) U :=
    hr.sub (contDiffOn_const (c := M))
  have hr0_ne : ∀ x ∈ U, kerrSchildRadius4 a x - M ≠ 0 := by
    intro x hx
    have hgt := (extremalKerrExterior_reg_and_radius_gt hM ha hx).2
    linarith
  have hr_ne : ∀ x ∈ U, kerrSchildRadius4 a x ≠ 0 := by
    intro x hx
    have hgt := (extremalKerrExterior_reg_and_radius_gt hM ha hx).2
    linarith
  have hra_ne : ∀ x ∈ U, (kerrSchildRadius4 a x) ^ 2 + a ^ 2 ≠ 0 := by
    intro x hx
    have hgt := (extremalKerrExterior_reg_and_radius_gt hM ha hx).2
    have hr_pos : 0 < kerrSchildRadius4 a x := lt_trans hM hgt
    positivity
  have hc0 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 0 U
  have hc1 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 U
  have hc2 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 U
  have hc3 := contDiffOn_coord4 (n := (⊤ : ℕ∞)) 3 U
  have hα := (contDiffOn_const (c := a)).div hr0 hr0_ne
  have hcos := Real.contDiff_cos.comp_contDiffOn hα
  have hsin := Real.contDiff_sin.comp_contDiffOn hα
  have hden := (hr.pow 2).add (contDiffOn_const (c := a ^ 2))
  have hv1 := (hr0.mul ((hr.mul hc1).sub ((contDiffOn_const (c := a)).mul hc2))).div hden hra_ne
  have hv2 := (hr0.mul ((hr.mul hc2).add ((contDiffOn_const (c := a)).mul hc1))).div hden hra_ne
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => Real.log (kerrSchildRadius4 a x - M)) U :=
    fun x hx =>
      ((hr0.contDiffAt (hU_open.mem_nhds hx)).log (hr0_ne x hx)).contDiffWithinAt
  rw [contDiffOn_pi]
  intro μ
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, kerrSchildToWeylCyl4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact hc0.sub (((contDiffOn_const (c := 2 * M)).mul hlog).sub
      ((contDiffOn_const (c := 2 * M ^ 2)).div hr0 hr0_ne))
  · exact (hv1.mul hcos).add (hv2.mul hsin)
  · exact (hv1.neg.mul hsin).add (hv2.mul hcos)
  · exact (hr0.mul hc3).div hr hr_ne

lemma mapsTo_weylCylToKerrSchild4_and_radius
    {M a : ℝ} (hM : 0 < M) (ha : |a| = M) {u : Vec4} (hu : u ∈ weylCylDomain4) :
    weylCylToKerrSchild4 M a u ∈ stationaryCylinder4 (extremalKerrExterior3 M) ∧
    kerrSchildRadius4 a (weylCylToKerrSchild4 M a u) =
      M + Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
  let r0 := Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2)
  have hr0_pos : 0 < r0 := weylCylR0_pos hu
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
  have hr0_sq : r0 ^ 2 = (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 :=
    Real.sq_sqrt (by positivity)
  let r := M + r0
  have hr_gt_M : M < r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_trans hM hr_gt_M
  have ha2 : a ^ 2 = M ^ 2 := by rw [← sq_abs, ha]
  let α := a / r0
  have hcs : (Real.cos α) ^ 2 + (Real.sin α) ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  let x := weylCylToKerrSchild4 M a u
  have hx12 : (x 1) ^ 2 + (x 2) ^ 2 = (r ^ 2 + a ^ 2) * ((u 1) ^ 2 + (u 2) ^ 2) / r0 ^ 2 := by
    let v₁ := u 1 * Real.cos α - u 2 * Real.sin α
    let v₂ := u 1 * Real.sin α + u 2 * Real.cos α
    have hx1 : x 1 = (r * v₁ + a * v₂) / r0 := rfl
    have hx2 : x 2 = (r * v₂ - a * v₁) / r0 := rfl
    have hv_sq : v₁ ^ 2 + v₂ ^ 2 = (u 1) ^ 2 + (u 2) ^ 2 := by
      calc v₁ ^ 2 + v₂ ^ 2
          = ((u 1) ^ 2 + (u 2) ^ 2) * ((Real.cos α) ^ 2 + (Real.sin α) ^ 2) := by
            dsimp only [v₁, v₂]; ring
        _ = (u 1) ^ 2 + (u 2) ^ 2 := by rw [hcs, mul_one]
    calc (x 1) ^ 2 + (x 2) ^ 2
        = (r ^ 2 + a ^ 2) * (v₁ ^ 2 + v₂ ^ 2) / r0 ^ 2 := by rw [hx1, hx2]; ring
      _ = (r ^ 2 + a ^ 2) * ((u 1) ^ 2 + (u 2) ^ 2) / r0 ^ 2 := by rw [hv_sq]
  have hx3 : (x 3) ^ 2 = r ^ 2 * (u 3) ^ 2 / r0 ^ 2 := by
    dsimp only [x, weylCylToKerrSchild4, r, r0]
    simp only [mkVec4_three]; ring
  have hExt : x ∈ stationaryCylinder4 (extremalKerrExterior3 M) := by
    change (1 : ℝ) < ((x 1) ^ 2 + (x 2) ^ 2) / (2 * M ^ 2) + (x 3) ^ 2 / M ^ 2
    rw [hx12, hx3, ha2]
    have hM_ne : M ≠ 0 := ne_of_gt hM
    have hdiff :
        (((r ^ 2 + M ^ 2) * ((u 1) ^ 2 + (u 2) ^ 2) / r0 ^ 2) / (2 * M ^ 2) +
          (r ^ 2 * (u 3) ^ 2 / r0 ^ 2) / M ^ 2) - 1 =
        ((r ^ 2 - M ^ 2) * ((u 1) ^ 2 + (u 2) ^ 2) + 2 * (r ^ 2 - M ^ 2) * (u 3) ^ 2) /
          (2 * M ^ 2 * r0 ^ 2) := by
      field_simp [hM_ne, hr0_ne]
      nlinarith [hr0_sq]
    have hr2_gt : 0 < r ^ 2 - M ^ 2 := by nlinarith [hM, hr_gt_M]
    have hnum_pos :
        0 < (r ^ 2 - M ^ 2) * ((u 1) ^ 2 + (u 2) ^ 2) + 2 * (r ^ 2 - M ^ 2) * (u 3) ^ 2 := by
      have hsum_pos : 0 < (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
        rw [← hr0_sq]; exact sq_pos_of_pos hr0_pos
      nlinarith [sq_nonneg (u 3)]
    have hden_pos : 0 < 2 * M ^ 2 * r0 ^ 2 := by positivity
    have hq_pos : 0 <
        ((r ^ 2 - M ^ 2) * ((u 1) ^ 2 + (u 2) ^ 2) + 2 * (r ^ 2 - M ^ 2) * (u 3) ^ 2) /
          (2 * M ^ 2 * r0 ^ 2) := div_pos hnum_pos hden_pos
    linarith
  refine ⟨hExt, ?_⟩
  have hx_reg : x ∈ kerrSchildRegDomain4 a :=
    (extremalKerrExterior_reg_and_radius_gt hM ha hExt).1
  apply (kerrSchildRadius4_cmp_ellipsoid hr_pos hx_reg).1.mp
  rw [hx12, hx3]
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  field_simp [hr0_ne, hr_ne, hra_ne]
  linarith [hr0_sq]

lemma kerrSchildToWeylCyl4_left_inv
    {M a : ℝ} (hM : 0 < M) (ha : |a| = M) {u : Vec4} (hu : u ∈ weylCylDomain4) :
    kerrSchildToWeylCyl4 M a (weylCylToKerrSchild4 M a u) = u := by
  obtain ⟨_, hrad⟩ := mapsTo_weylCylToKerrSchild4_and_radius hM ha hu
  let r0 := Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2)
  have hr0_pos : 0 < r0 := weylCylR0_pos hu
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
  let r := M + r0
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hr_sub : (M + r0) - M = r0 := by ring
  have hcs : (Real.cos (a / r0)) ^ 2 + (Real.sin (a / r0)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (a / r0)
  ext μ
  unfold kerrSchildToWeylCyl4
  rw [hrad]
  change (let r' := M + r0
    let r0' := r' - M
    let α := a / r0'
    let x := weylCylToKerrSchild4 M a u
    let v₁ := r0' * (r' * x 1 - a * x 2) / (r' ^ 2 + a ^ 2)
    let v₂ := r0' * (r' * x 2 + a * x 1) / (r' ^ 2 + a ^ 2)
    mkVec4 (x 0 - (2 * M * Real.log r0' - 2 * M ^ 2 / r0'))
      (v₁ * Real.cos α + v₂ * Real.sin α)
      (-v₁ * Real.sin α + v₂ * Real.cos α)
      (r0' * x 3 / r')) μ = u μ
  dsimp only []
  rw [hr_sub]
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, weylCylToKerrSchild4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · dsimp only [r0]; ring
  · change (r0 * (r * ((r * (u 1 * Real.cos (a / r0) - u 2 * Real.sin (a / r0)) +
          a * (u 1 * Real.sin (a / r0) + u 2 * Real.cos (a / r0))) / r0) -
        a * ((r * (u 1 * Real.sin (a / r0) + u 2 * Real.cos (a / r0)) -
          a * (u 1 * Real.cos (a / r0) - u 2 * Real.sin (a / r0))) / r0)) / (r ^ 2 + a ^ 2)) *
        Real.cos (a / r0) +
      (r0 * (r * ((r * (u 1 * Real.sin (a / r0) + u 2 * Real.cos (a / r0)) -
          a * (u 1 * Real.cos (a / r0) - u 2 * Real.sin (a / r0))) / r0) +
        a * ((r * (u 1 * Real.cos (a / r0) - u 2 * Real.sin (a / r0)) +
          a * (u 1 * Real.sin (a / r0) + u 2 * Real.cos (a / r0))) / r0)) / (r ^ 2 + a ^ 2)) *
        Real.sin (a / r0) = u 1
    field_simp [hr0_ne, hra_ne]
    linear_combination u 1 * (r ^ 2 + a ^ 2) * hcs
  · change -(r0 * (r * ((r * (u 1 * Real.cos (a / r0) - u 2 * Real.sin (a / r0)) +
          a * (u 1 * Real.sin (a / r0) + u 2 * Real.cos (a / r0))) / r0) -
        a * ((r * (u 1 * Real.sin (a / r0) + u 2 * Real.cos (a / r0)) -
          a * (u 1 * Real.cos (a / r0) - u 2 * Real.sin (a / r0))) / r0)) / (r ^ 2 + a ^ 2)) *
        Real.sin (a / r0) +
      (r0 * (r * ((r * (u 1 * Real.sin (a / r0) + u 2 * Real.cos (a / r0)) -
          a * (u 1 * Real.cos (a / r0) - u 2 * Real.sin (a / r0))) / r0) +
        a * ((r * (u 1 * Real.cos (a / r0) - u 2 * Real.sin (a / r0)) +
          a * (u 1 * Real.sin (a / r0) + u 2 * Real.cos (a / r0))) / r0)) / (r ^ 2 + a ^ 2)) *
        Real.cos (a / r0) = u 2
    field_simp [hr0_ne, hra_ne]
    linear_combination u 2 * (r ^ 2 + a ^ 2) * hcs
  · change r0 * (r * u 3 / r0) / r = u 3
    field_simp [hr0_ne, hr_ne]

lemma mapsTo_kerrSchildToWeylCyl4_and_norm
    {M a : ℝ} (hM : 0 < M) (ha : |a| = M) {x : Vec4}
    (hx : x ∈ stationaryCylinder4 (extremalKerrExterior3 M)) :
    let u := kerrSchildToWeylCyl4 M a x
    u ∈ weylCylDomain4 ∧
    Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) = kerrSchildRadius4 a x - M := by
  intro u
  obtain ⟨hx_reg, hr_gt_M⟩ := extremalKerrExterior_reg_and_radius_gt hM ha hx
  let r := kerrSchildRadius4 a x
  let r0 := r - M
  have hr0_pos : 0 < r0 := sub_pos.mpr hr_gt_M
  have hr_pos : 0 < r := lt_trans hM hr_gt_M
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hF : r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (r ^ 2 + a ^ 2) * (x 3) ^ 2 =
      r ^ 2 * (r ^ 2 + a ^ 2) :=
    kerrSchildRadius4_ellipsoid_eq a x (le_of_lt hx_reg.2)
  have hcs : (Real.cos (a / r0)) ^ 2 + (Real.sin (a / r0)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (a / r0)
  have hsum : (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 = r0 ^ 2 := by
    dsimp only [u, kerrSchildToWeylCyl4]
    simp only [mkVec4_one, mkVec4_two, mkVec4_three]
    let v₁ := r0 * (r * x 1 - a * x 2) / (r ^ 2 + a ^ 2)
    let v₂ := r0 * (r * x 2 + a * x 1) / (r ^ 2 + a ^ 2)
    change (v₁ * Real.cos (a / r0) + v₂ * Real.sin (a / r0)) ^ 2 +
        (-v₁ * Real.sin (a / r0) + v₂ * Real.cos (a / r0)) ^ 2 +
        (r0 * x 3 / r) ^ 2 = r0 ^ 2
    have hrot :
        (v₁ * Real.cos (a / r0) + v₂ * Real.sin (a / r0)) ^ 2 +
          (-v₁ * Real.sin (a / r0) + v₂ * Real.cos (a / r0)) ^ 2 =
        v₁ ^ 2 + v₂ ^ 2 := by
      calc (v₁ * Real.cos (a / r0) + v₂ * Real.sin (a / r0)) ^ 2 +
            (-v₁ * Real.sin (a / r0) + v₂ * Real.cos (a / r0)) ^ 2
          = (v₁ ^ 2 + v₂ ^ 2) * ((Real.cos (a / r0)) ^ 2 + (Real.sin (a / r0)) ^ 2) := by ring
        _ = v₁ ^ 2 + v₂ ^ 2 := by rw [hcs, mul_one]
    have hv_sq : v₁ ^ 2 + v₂ ^ 2 = r0 ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) / (r ^ 2 + a ^ 2) := by
      dsimp only [v₁, v₂]
      field_simp [hra_ne]; ring
    rw [hrot, hv_sq]
    have h1 :
        r0 ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) / (r ^ 2 + a ^ 2) + (r0 * x 3 / r) ^ 2 =
          r0 ^ 2 * (r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (r ^ 2 + a ^ 2) * (x 3) ^ 2) /
            (r ^ 2 * (r ^ 2 + a ^ 2)) := by
      field_simp [hr_ne, hra_ne]
    rw [h1, hF, mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero 2 hr_ne) hra_ne)]
  refine ⟨?_, ?_⟩
  · change (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 ≠ 0
    rw [hsum]; exact pow_ne_zero 2 (ne_of_gt hr0_pos)
  · rw [hsum, Real.sqrt_sq (le_of_lt hr0_pos)]

lemma weylCylToKerrSchild4_right_inv
    {M a : ℝ} (hM : 0 < M) (ha : |a| = M) {x : Vec4}
    (hx : x ∈ stationaryCylinder4 (extremalKerrExterior3 M)) :
    weylCylToKerrSchild4 M a (kerrSchildToWeylCyl4 M a x) = x := by
  obtain ⟨_, hnorm⟩ := mapsTo_kerrSchildToWeylCyl4_and_norm hM ha hx
  obtain ⟨_, hr_gt_M⟩ := extremalKerrExterior_reg_and_radius_gt hM ha hx
  let r := kerrSchildRadius4 a x
  let r0 := r - M
  have hr0_pos : 0 < r0 := sub_pos.mpr hr_gt_M
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
  have hr_pos : 0 < r := lt_trans hM hr_gt_M
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hMr0 : M + r0 = r := by dsimp only [r0]; ring
  have hcs : (Real.cos (a / r0)) ^ 2 + (Real.sin (a / r0)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (a / r0)
  let u := kerrSchildToWeylCyl4 M a x
  ext μ
  unfold weylCylToKerrSchild4
  rw [show Real.sqrt ((kerrSchildToWeylCyl4 M a x 1) ^ 2 +
        (kerrSchildToWeylCyl4 M a x 2) ^ 2 + (kerrSchildToWeylCyl4 M a x 3) ^ 2) = r0 from hnorm]
  rw [hMr0]
  let v₁ := r0 * (r * x 1 - a * x 2) / (r ^ 2 + a ^ 2)
  let v₂ := r0 * (r * x 2 + a * x 1) / (r ^ 2 + a ^ 2)
  have hv1_back :
      (kerrSchildToWeylCyl4 M a x 1) * Real.cos (a / r0) -
        (kerrSchildToWeylCyl4 M a x 2) * Real.sin (a / r0) = v₁ := by
    simp only [kerrSchildToWeylCyl4, mkVec4_one, mkVec4_two]
    dsimp only [v₁, v₂, r0, r]
    linear_combination (r0 * (r * x 1 - a * x 2) / (r ^ 2 + a ^ 2)) * hcs
  have hv2_back :
      (kerrSchildToWeylCyl4 M a x 1) * Real.sin (a / r0) +
        (kerrSchildToWeylCyl4 M a x 2) * Real.cos (a / r0) = v₂ := by
    simp only [kerrSchildToWeylCyl4, mkVec4_one, mkVec4_two]
    dsimp only [v₁, v₂, r0, r]
    linear_combination (r0 * (r * x 2 + a * x 1) / (r ^ 2 + a ^ 2)) * hcs
  rw [hv1_back, hv2_back]
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, kerrSchildToWeylCyl4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · dsimp only [r0, r]; ring
  · dsimp only [v₁, v₂]; field_simp [hr0_ne, hra_ne]; ring
  · dsimp only [v₁, v₂]; field_simp [hr0_ne, hra_ne]; ring
  · dsimp only [r0, r] at hr0_ne hr_ne ⊢; field_simp [hr0_ne, hr_ne]

lemma weylCylToKerrSchild4_stationaryFlow4 (M a s : ℝ) (u : Vec4) :
    weylCylToKerrSchild4 M a (stationaryFlow4 s u) =
      stationaryFlow4 s (weylCylToKerrSchild4 M a u) := by
  have hs0 : (stationaryFlow4 s u) 0 = u 0 + s := rfl
  have hs1 : (stationaryFlow4 s u) 1 = u 1 := rfl
  have hs2 : (stationaryFlow4 s u) 2 = u 2 := rfl
  have hs3 : (stationaryFlow4 s u) 3 = u 3 := rfl
  ext μ
  cases μ using Fin.cases with
  | zero =>
    change (weylCylToKerrSchild4 M a (stationaryFlow4 s u)) 0 =
      (weylCylToKerrSchild4 M a u) 0 + s
    unfold weylCylToKerrSchild4
    rw [hs0, hs1, hs2, hs3]
    simp only [mkVec4_zero]; ring
  | succ i =>
    change (weylCylToKerrSchild4 M a (stationaryFlow4 s u)) i.succ =
      (weylCylToKerrSchild4 M a u) i.succ
    unfold weylCylToKerrSchild4
    rw [hs1, hs2, hs3]
    fin_cases i <;> rfl

lemma weylCylToKerrSchild4_axialFlow4 (M a θ : ℝ) (u : Vec4) :
    weylCylToKerrSchild4 M a (axialFlow4 θ u) =
      axialFlow4 θ (weylCylToKerrSchild4 M a u) := by
  have hr0_eq :
      Real.sqrt (((axialFlow4 θ u) 1) ^ 2 + ((axialFlow4 θ u) 2) ^ 2 + ((axialFlow4 θ u) 3) ^ 2) =
        Real.sqrt ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) := by
    congr 1
    simp only [axialFlow4, mkVec4_one, mkVec4_two, mkVec4_three]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc (Real.cos θ * u 1 - Real.sin θ * u 2) ^ 2 +
          (Real.sin θ * u 1 + Real.cos θ * u 2) ^ 2 + (u 3) ^ 2
        = ((u 1) ^ 2 + (u 2) ^ 2) * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) + (u 3) ^ 2 := by ring
      _ = (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by rw [hcs, mul_one]
  ext μ
  unfold weylCylToKerrSchild4
  rw [hr0_eq]
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axialFlow4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three] <;>
    ring

/-- Polar-to-cylindrical Weyl map `weylToCyl4 (t_W, ρ, z, φ_W) = (t_W, ρ cos φ_W, ρ sin φ_W, z)`. -/
def weylToCyl4 (y : Vec4) : Vec4 :=
  mkVec4 (y 0) (y 1 * Real.cos (y 3)) (y 1 * Real.sin (y 3)) (y 2)

lemma mapsTo_weylToCyl4 : MapsTo weylToCyl4 weylHalfSpace4 weylCylDomain4 := by
  intro y hy
  change (y 1 * Real.cos (y 3)) ^ 2 + (y 1 * Real.sin (y 3)) ^ 2 + (y 2) ^ 2 ≠ 0
  have hcs := Real.cos_sq_add_sin_sq (y 3)
  have heq :
      (y 1 * Real.cos (y 3)) ^ 2 + (y 1 * Real.sin (y 3)) ^ 2 + (y 2) ^ 2 =
        (y 1) ^ 2 + (y 2) ^ 2 := by
    calc (y 1 * Real.cos (y 3)) ^ 2 + (y 1 * Real.sin (y 3)) ^ 2 + (y 2) ^ 2
        = (y 1) ^ 2 * ((Real.cos (y 3)) ^ 2 + (Real.sin (y 3)) ^ 2) + (y 2) ^ 2 := by ring
      _ = (y 1) ^ 2 + (y 2) ^ 2 := by rw [hcs, mul_one]
  rw [heq]
  have hρ : 0 < (y 1) ^ 2 := sq_pos_of_pos hy
  have hz : 0 ≤ (y 2) ^ 2 := sq_nonneg (y 2)
  linarith

lemma weylCylToKerrSchild4_comp_weylToCyl4_eq
    (M a : ℝ) {y : Vec4} (hy : y ∈ weylHalfSpace4) :
    weylCylToKerrSchild4 M a (weylToCyl4 y) = efToKerrSchild4 a (weylToEF4 M a y) := by
  have hρ : 0 < y 1 := hy
  let r0 := ekWeylR0 (y 1) (y 2)
  have hr0_pos : 0 < r0 := ekWeylR0_pos hρ (y 2)
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
  have hcs := Real.cos_sq_add_sin_sq (y 3)
  have hr0_cyl :
      Real.sqrt (((weylToCyl4 y) 1) ^ 2 + ((weylToCyl4 y) 2) ^ 2 + ((weylToCyl4 y) 3) ^ 2) =
        r0 := by
    dsimp only [weylToCyl4, r0, ekWeylR0]
    simp only [mkVec4_one, mkVec4_two, mkVec4_three]
    congr 1
    calc (y 1 * Real.cos (y 3)) ^ 2 + (y 1 * Real.sin (y 3)) ^ 2 + (y 2) ^ 2
        = (y 1) ^ 2 * ((Real.cos (y 3)) ^ 2 + (Real.sin (y 3)) ^ 2) + (y 2) ^ 2 := by ring
      _ = (y 1) ^ 2 + (y 2) ^ 2 := by rw [hcs, mul_one]
  have hs_ef : Real.sqrt (1 - (y 2 / r0) ^ 2) = y 1 / r0 := by
    have h1 : 1 - (y 2 / r0) ^ 2 = (y 1 / r0) ^ 2 := by
      have hsq : r0 ^ 2 = (y 1) ^ 2 + (y 2) ^ 2 := ekWeylR0_sq
      field_simp [hr0_ne]
      linarith
    rw [h1, Real.sqrt_sq (le_of_lt (div_pos hρ hr0_pos))]
  ext μ
  unfold weylCylToKerrSchild4 efToKerrSchild4 weylToEF4
  rw [hr0_cyl]
  simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  change (mkVec4 (weylToCyl4 y 0 + 2 * M * Real.log r0 - 2 * M ^ 2 / r0)
    (((M + r0) * (weylToCyl4 y 1 * Real.cos (a / r0) - weylToCyl4 y 2 * Real.sin (a / r0)) +
      a * (weylToCyl4 y 1 * Real.sin (a / r0) + weylToCyl4 y 2 * Real.cos (a / r0))) / r0)
    (((M + r0) * (weylToCyl4 y 1 * Real.sin (a / r0) + weylToCyl4 y 2 * Real.cos (a / r0)) -
      a * (weylToCyl4 y 1 * Real.cos (a / r0) - weylToCyl4 y 2 * Real.sin (a / r0))) / r0)
    ((M + r0) * weylToCyl4 y 3 / r0)) μ =
    (mkVec4 ((y 0 + (M + r0) + 2 * M * Real.log r0 - 2 * M ^ 2 / r0) - (M + r0))
      (Real.sqrt (1 - (y 2 / r0) ^ 2) *
        ((M + r0) * Real.cos (y 3 + a / r0) + a * Real.sin (y 3 + a / r0)))
      (Real.sqrt (1 - (y 2 / r0) ^ 2) *
        ((M + r0) * Real.sin (y 3 + a / r0) - a * Real.cos (y 3 + a / r0)))
      ((M + r0) * (y 2 / r0))) μ
  rw [hs_ef, Real.cos_add, Real.sin_add]
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, weylToCyl4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three] <;>
    ring

lemma pullback_weylCylToKerrSchild4_comp_weylToCyl4_eq_ekWeylMetric4
    {M a : ℝ} (hM : 0 < M) (ha : |a| = M) {y : Vec4} (hy : y ∈ weylHalfSpace4) :
    pullbackSym2_4 (weylCylToKerrSchild4 M a ∘ weylToCyl4) (kerrSchildKerrMetric4 M a) y =
      ekWeylMetric4 M a y := by
  have hev : (weylCylToKerrSchild4 M a ∘ weylToCyl4) =ᶠ[nhds y]
      (efToKerrSchild4 a ∘ weylToEF4 M a) := by
    filter_upwards [isOpen_weylHalfSpace4.mem_nhds hy] with w hw
    exact weylCylToKerrSchild4_comp_weylToCyl4_eq M a hw
  have hJ_eq :
      jacobianMat4 (weylCylToKerrSchild4 M a ∘ weylToCyl4) y =
        jacobianMat4 (efToKerrSchild4 a ∘ weylToEF4 M a) y := by
    ext μ ν
    unfold jacobianMat4
    dsimp only [Matrix.of_apply]
    exact pderiv4_eq_of_eventuallyEq (hev.fun_comp (fun v => v μ)) ν
  have hpt : (weylCylToKerrSchild4 M a ∘ weylToCyl4) y =
      (efToKerrSchild4 a ∘ weylToEF4 M a) y := hev.eq_of_nhds
  have hpb1 :
      pullbackSym2_4 (weylCylToKerrSchild4 M a ∘ weylToCyl4) (kerrSchildKerrMetric4 M a) y =
        pullbackSym2_4 (efToKerrSchild4 a ∘ weylToEF4 M a) (kerrSchildKerrMetric4 M a) y := by
    unfold pullbackSym2_4
    rw [hJ_eq, hpt]
  have hz : weylToEF4 M a y ∈ ingoingEFDomain4 := mapsTo_weylToEF4 hM a hy
  have hd_ef : DifferentiableAt ℝ (efToKerrSchild4 a) (weylToEF4 M a y) :=
    (((contDiffOn_efToKerrSchild4 a).contDiffAt (isOpen_ingoingEFDomain4.mem_nhds hz)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hd_w : DifferentiableAt ℝ (weylToEF4 M a) y :=
    (((contDiffOn_weylToEF4 M a).contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy)).of_le
      (by simp)).differentiableAt one_ne_zero
  rw [hpb1, pullbackSym2_4_comp (kerrSchildKerrMetric4 M a) hd_ef hd_w]
  have hpb2 :
      pullbackSym2_4 (weylToEF4 M a)
        (pullbackSym2_4 (efToKerrSchild4 a) (kerrSchildKerrMetric4 M a)) y =
      pullbackSym2_4 (weylToEF4 M a) (ingoingEFKerrMetric4 M a) y :=
    congr_arg (fun M_ef =>
      (jacobianMat4 (weylToEF4 M a) y).transpose * M_ef * jacobianMat4 (weylToEF4 M a) y)
      (pullback_efToKerrSchild4_eq M a hz)
  rw [hpb2, pullback_weylToEF4_ingoingEF_eq_ekWeylMetric4 hM ha hy]

/-! ### 4. Conformal factor determination (`Φ_conf ≡ 1` on `offAxisQ4 S A`) -/

/-- Contravariant metric inner product `(g(x))⁻¹(df₁, df₂) = ∑_{μ,ν} (g(x)⁻¹)^{μν} ∂_μ f₁(x) ∂_ν f₂(x)`. -/
def invGradInner4 (g : Sym2Field4) (f₁ f₂ : Vec4 → ℝ) (x : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (g x)⁻¹ μ ν * pderiv4 μ f₁ x * pderiv4 ν f₂ x

/-- Diffeomorphism invariance of `invGradInner4`: under any differentiable map `Ψ` with invertible
Jacobian at `z` and invertible metric `g (Ψ z)`,
`invGradInner4 (pullbackSym2_4 Ψ g) (f₁ ∘ Ψ) (f₂ ∘ Ψ) z = invGradInner4 g f₁ f₂ (Ψ z)`. -/
lemma invGradInner4_pullback_eq
    {Ψ : Vec4 → Vec4} {g : Sym2Field4} {f₁ f₂ : Vec4 → ℝ} {z : Vec4}
    (hΨ : DifferentiableAt ℝ Ψ z)
    (hf₁ : DifferentiableAt ℝ f₁ (Ψ z))
    (hf₂ : DifferentiableAt ℝ f₂ (Ψ z))
    (hJ : IsUnit (jacobianMat4 Ψ z).det)
    (hG : IsUnit (g (Ψ z)).det) :
    invGradInner4 (pullbackSym2_4 Ψ g) (f₁ ∘ Ψ) (f₂ ∘ Ψ) z =
      invGradInner4 g f₁ f₂ (Ψ z) := by
  let J := jacobianMat4 Ψ z
  let G := g (Ψ z)
  have hJt : IsUnit J.transpose.det := by rwa [Matrix.det_transpose]
  have hpb_inv : (pullbackSym2_4 Ψ g z)⁻¹ = J⁻¹ * G⁻¹ * (J.transpose)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    change (J.transpose * G * J) * (J⁻¹ * G⁻¹ * (J.transpose)⁻¹) = 1
    calc (J.transpose * G * J) * (J⁻¹ * G⁻¹ * (J.transpose)⁻¹)
        = J.transpose * G * (J * J⁻¹) * G⁻¹ * (J.transpose)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = J.transpose * (G * G⁻¹) * (J.transpose)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hG, Matrix.mul_one, Matrix.mul_nonsing_inv _ hJt]
  have hp1 : ∀ a : Fin 4,
      pderiv4 a (f₁ ∘ Ψ) z = ∑ α : Fin 4, pderiv4 α f₁ (Ψ z) * J α a :=
    fun a => pderiv4_comp_vec4 hf₁ hΨ a
  have hp2 : ∀ b : Fin 4,
      pderiv4 b (f₂ ∘ Ψ) z = ∑ β : Fin 4, pderiv4 β f₂ (Ψ z) * J β b :=
    fun b => pderiv4_comp_vec4 hf₂ hΨ b
  let v₁ : Vec4 := fun α => pderiv4 α f₁ (Ψ z)
  let v₂ : Vec4 := fun β => pderiv4 β f₂ (Ψ z)
  have h1 : ∀ a : Fin 4, (J.transpose.mulVec v₁) a = pderiv4 a (f₁ ∘ Ψ) z := by
    intro a; rw [hp1 a]; unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun α _ => by dsimp only [v₁]; rw [Matrix.transpose_apply, mul_comm]
  have h2 : ∀ b : Fin 4, (J.transpose.mulVec v₂) b = pderiv4 b (f₂ ∘ Ψ) z := by
    intro b; rw [hp2 b]; unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun β _ => by dsimp only [v₂]; rw [Matrix.transpose_apply, mul_comm]
  have hlhs_vec :
      invGradInner4 (pullbackSym2_4 Ψ g) (f₁ ∘ Ψ) (f₂ ∘ Ψ) z =
        dotProduct (J.transpose.mulVec v₁)
          (((pullbackSym2_4 Ψ g z)⁻¹).mulVec (J.transpose.mulVec v₂)) := by
    unfold invGradInner4
    change _ = ∑ a : Fin 4,
      (J.transpose.mulVec v₁) a *
        (∑ b : Fin 4, (pullbackSym2_4 Ψ g z)⁻¹ a b * (J.transpose.mulVec v₂) b)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h1 a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h2 b]; ring
  have hrhs_vec :
      invGradInner4 g f₁ f₂ (Ψ z) = dotProduct v₁ (G⁻¹.mulVec v₂) := by
    unfold invGradInner4
    change _ = ∑ α : Fin 4, v₁ α * (∑ β : Fin 4, G⁻¹ α β * v₂ β)
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by dsimp only [v₁, v₂, G]; ring
  rw [hlhs_vec, hrhs_vec, hpb_inv]
  have hm1 : (J⁻¹ * G⁻¹ * (J.transpose)⁻¹).mulVec (J.transpose.mulVec v₂) =
      (J⁻¹).mulVec (G⁻¹.mulVec v₂) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hJt, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [hm1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hJ,
      Matrix.transpose_one, Matrix.one_mulVec]


/-- 4D lifted Weyl radial coordinate `ρ_4(x) = √(W[T, Z](0, π(x)))`. -/
def weylRho4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) (x : Vec4) : ℝ :=
  Real.sqrt (orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g
    (spacetimePoint4 0 (spatialProj4 x)))

/-- 4D lifted Weyl axial conjugate coordinate `z_4(x) = z_Weyl(π(x))`. -/
def weylZ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) (x : Vec4) : ℝ :=
  W_pot.z_Weyl (spatialProj4 x)

/-- Off-axis 4D exterior domain `{x ∈ S.toExterior.exteriorDomain | A.Z x ≠ 0}`. -/
def offAxisExterior4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) : Set Vec4 :=
  stationaryCylinder4 (offAxisQ4 S A)

lemma isOpen_offAxisExterior4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    IsOpen (offAxisExterior4 S A) :=
  isOpen_stationaryCylinder4 (isOpen_offAxisQ4 S A)

lemma mem_offAxisExterior4_iff
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) (x : Vec4) :
    x ∈ offAxisExterior4 S A ↔ x ∈ S.toExterior.exteriorDomain ∧ A.Z x ≠ 0 := by
  let S₀ := S.toExterior
  constructor
  · rintro ⟨hq_Q, hZ0_ne⟩
    have hx_E : x ∈ S₀.exteriorDomain := hq_Q
    have hx0_E : spacetimePoint4 0 (spatialProj4 x) ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hq_Q
    have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
      ext μ; cases μ using Fin.cases <;>
        simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    have hZ_eq : A.Z x = A.Z (spacetimePoint4 0 (spatialProj4 x)) := by
      ext μ
      rw [← A.periodic_flow.flow_generator _ hx_E μ,
          ← A.periodic_flow.flow_generator _ hx0_E μ]
      have hfl : (fun τ : ℝ => A.Φ τ x μ) =
          fun τ : ℝ => A.Φ τ (spacetimePoint4 0 (spatialProj4 x)) μ +
            ((x 0) • basisVec4 0 : Vec4) μ := by
        ext τ; conv_lhs => rw [hst]
        rw [A.periodic_flow.flow_stationary τ (x 0) _ hx0_E, stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    exact ⟨hx_E, by rwa [hZ_eq]⟩
  · rintro ⟨hx_E, hZx_ne⟩
    have hq_Q : spatialProj4 x ∈ S₀.Q := hx_E
    have hx0_E : spacetimePoint4 0 (spatialProj4 x) ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hq_Q
    have hst : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
      ext μ; cases μ using Fin.cases <;>
        simp only [stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    have hZ_eq : A.Z x = A.Z (spacetimePoint4 0 (spatialProj4 x)) := by
      ext μ
      rw [← A.periodic_flow.flow_generator _ hx_E μ,
          ← A.periodic_flow.flow_generator _ hx0_E μ]
      have hfl : (fun τ : ℝ => A.Φ τ x μ) =
          fun τ : ℝ => A.Φ τ (spacetimePoint4 0 (spatialProj4 x)) μ +
            ((x 0) • basisVec4 0 : Vec4) μ := by
        ext τ; conv_lhs => rw [hst]
        rw [A.periodic_flow.flow_stationary τ (x 0) _ hx0_E, stationaryFlow4_eq_add_smul]; rfl
      rw [hfl, deriv_add_const]
    exact ⟨hq_Q, by rwa [← hZ_eq]⟩

lemma contDiffOn_weylRho4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    ContDiffOn ℝ (⊤ : ℕ∞) (weylRho4 S A) (offAxisExterior4 S A) := by
  let S₀ := S.toExterior
  have hU_sub_Ω : offAxisExterior4 S A ⊆ stationaryCylinder4 S₀.Ω₃ :=
    fun _ hx => S₀.Q_sub_Ω₃ hx.1
  have hsp0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x)) :=
    contDiff_spacetimePoint4_zero.comp contDiff_spatialProj4
  have hmaps0 : MapsTo (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x))
      (offAxisExterior4 S A) S₀.exteriorDomain :=
    fun _ hx => (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx.1
  have hmapsΩ : MapsTo (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x))
      (offAxisExterior4 S A) (stationaryCylinder4 S₀.Ω₃) :=
    fun _ hx => S₀.Q_sub_Ω₃ (hmaps0 hx)
  have hZ0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => A.Z (spacetimePoint4 0 (spatialProj4 x))) (offAxisExterior4 S A) :=
    (contDiffOn_pi.mpr A.periodic_flow.killing.smooth).comp hsp0.contDiffOn hmaps0
  have hg0 : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => S₀.g (spacetimePoint4 0 (spatialProj4 x)) a b) (offAxisExterior4 S A) :=
    fun a b => (S₀.vacuum.smooth a b).comp hsp0.contDiffOn hmapsΩ
  let W_fn : Vec4 → ℝ := fun x =>
    orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x))
  have hW_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_fn (offAxisExterior4 S A) := by
    have hTZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => bilinForm4 (S₀.g (spacetimePoint4 0 (spatialProj4 x)))
          (stationaryVec4 (spacetimePoint4 0 (spatialProj4 x)))
          (A.Z (spacetimePoint4 0 (spatialProj4 x)))) (offAxisExterior4 S A) := by
      unfold bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_const (c := stationaryVec4 0 μ)).mul (hg0 μ ν)).mul
          ((ContinuousLinearMap.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0)
    have hTT : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        (offAxisExterior4 S A) := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_const (c := stationaryVec4 0 μ)).mul (hg0 μ ν)).mul
          (contDiffOn_const (c := stationaryVec4 0 ν))
    have hZZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        (offAxisExterior4 S A) := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (((ContinuousLinearMap.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0).mul
          (hg0 μ ν)).mul
          ((ContinuousLinearMap.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0)
    exact (hTZ.pow 2).sub (hTT.mul hZZ)
  intro x hx
  have hW_pos : 0 < W_fn x :=
    ((A.spacelike_and_orbit_area_pos_off_axis _ (hmaps0 hx)).2.2 hx.2).2
  exact ((Real.contDiffAt_sqrt (ne_of_gt hW_pos)).comp x
    (hW_cd.contDiffAt ((isOpen_offAxisExterior4 S A).mem_nhds hx))).contDiffWithinAt

lemma contDiffOn_weylZ4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ContDiffOn ℝ (⊤ : ℕ∞) (weylZ4 S A E_col G_tw D_out W_pot) S.toExterior.exteriorDomain :=
  W_pot.z_Weyl_smooth.comp contDiff_spatialProj4.contDiffOn
    fun _ hx => W_pot.Q_sub_W_ball' hx

/-- Explicit inverse of any `{0, 3} ⊕ {1, 2}` block-diagonal metric `h` with
`q_det := h 1 1 * h 2 2 - (h 1 2) ^ 2 ≠ 0` and `W := (h 0 3) ^ 2 - h 0 0 * h 3 3 ≠ 0`. -/
private lemma block03_12_inv_entries4
    {M_mat : Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : M_mat.IsSymm)
    (horth : M_mat 0 1 = 0 ∧ M_mat 0 2 = 0 ∧ M_mat 3 1 = 0 ∧ M_mat 3 2 = 0)
    (hW : (M_mat 0 3) ^ 2 - M_mat 0 0 * M_mat 3 3 ≠ 0)
    (hq : M_mat 1 1 * M_mat 2 2 - (M_mat 1 2) ^ 2 ≠ 0) :
    let W := (M_mat 0 3) ^ 2 - M_mat 0 0 * M_mat 3 3
    let q := M_mat 1 1 * M_mat 2 2 - (M_mat 1 2) ^ 2
    M_mat⁻¹ =
      Matrix.of (tab4
        (tab4 (-M_mat 3 3 / W) 0 0 (M_mat 0 3 / W))
        (tab4 0 (M_mat 2 2 / q) (-M_mat 1 2 / q) 0)
        (tab4 0 (-M_mat 1 2 / q) (M_mat 1 1 / q) 0)
        (tab4 (M_mat 0 3 / W) 0 0 (-M_mat 0 0 / W))) := by
  intro W q
  have h10 : M_mat 1 0 = 0 := (show M_mat 1 0 = M_mat 0 1 from hsym.apply 0 1).trans horth.1
  have h20 : M_mat 2 0 = 0 := (show M_mat 2 0 = M_mat 0 2 from hsym.apply 0 2).trans horth.2.1
  have h13 : M_mat 1 3 = 0 := (show M_mat 1 3 = M_mat 3 1 from hsym.apply 3 1).trans horth.2.2.1
  have h23 : M_mat 2 3 = 0 := (show M_mat 2 3 = M_mat 3 2 from hsym.apply 3 2).trans horth.2.2.2
  have h30 : M_mat 3 0 = M_mat 0 3 := hsym.apply 0 3
  have h21 : M_mat 2 1 = M_mat 1 2 := hsym.apply 1 2
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Fin.sum_univ_four, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      tab4_zero, tab4_one, tab4_two, tab4_three,
      horth.1, horth.2.1, horth.2.2.1, horth.2.2.2, h10, h20, h13, h23, h30, h21] <;>
    (dsimp only [W, q] at hW hq ⊢; field_simp [hW, hq]; ring)

/-- In any `C : LocalCircularBlockChart4 S A q₀` (`q₀ ∈ offAxisQ4 S A`), `g⁻¹(dρ_4, dz_4) = 0`,
`g⁻¹(dz_4, dz_4) = g⁻¹(dρ_4, dρ_4)`, `g⁻¹(dρ_4, dρ_4)(C.Ψ z)` depends only on `(z 1, z 2)`, and the
2D Jacobian determinant of `(ρ_c, z_c)` at `p ∈ Metric.ball 0 C.δ` equals
`-(D_out.ε_z * C.ε_jac) * √(q_det p) * g⁻¹(dρ_4, dρ_4)(C.Ψ (slice12 p))`. -/
lemma localCircular_invGradInner_props4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ : Vec3} (C : LocalCircularBlockChart4 S A q₀) :
    let S₀ := S.toExterior
    let h := pullbackSym2_4 C.Ψ S₀.g
    let ρ_4 := weylRho4 S A
    let z_4 := weylZ4 S A E_col G_tw D_out W_pot
    let ρ_c : ℝ × ℝ → ℝ := fun p =>
      Real.sqrt (orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h (slice12 p))
    let z_c : ℝ × ℝ → ℝ := fun p => W_pot.z_Weyl (spatialProj4 (C.Ψ (slice12 p)))
    let q_det : ℝ × ℝ → ℝ := fun p =>
      h (slice12 p) 1 1 * h (slice12 p) 2 2 - (h (slice12 p) 1 2) ^ 2
    (∀ z ∈ openBox4 C.δ,
      (ρ_4 ∘ C.Ψ) z = ρ_c (z 1, z 2) ∧ (z_4 ∘ C.Ψ) z = z_c (z 1, z 2)) ∧
    (∀ z ∈ openBox4 C.δ,
      invGradInner4 S₀.g ρ_4 z_4 (C.Ψ z) = 0 ∧
      invGradInner4 S₀.g z_4 z_4 (C.Ψ z) = invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) ∧
      invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) =
        invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 (z 1, z 2)))) ∧
    (∀ p ∈ Metric.ball (0 : ℝ × ℝ) C.δ,
      pderiv2_0 ρ_c p * pderiv2_1 z_c p - pderiv2_1 ρ_c p * pderiv2_0 z_c p =
        -(D_out.ε_z * C.ε_jac) * Real.sqrt (q_det p) *
          invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 p))) := by
  intro S₀ h ρ_4 z_4 ρ_c z_c q_det
  obtain ⟨hρc_cd, hzc_cd, _, _, _, _, _, _, hpos_props, hzc_pde, _, _⟩ :=
    localCircular_slice_ernst_and_cauchy_riemann4 S A E_col G_tw D_out W_pot C 1
  have hmem_ball12 : ∀ {z : Vec4}, z ∈ openBox4 C.δ →
      (z 1, z 2) ∈ Metric.ball (0 : ℝ × ℝ) C.δ := by
    intro z hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simp only [Real.dist_eq, Prod.fst_zero, sub_zero]; exact hz 1
    · simp only [Real.dist_eq, Prod.snd_zero, sub_zero]; exact hz 2
  have hcomp_eq : ∀ z ∈ openBox4 C.δ,
      (ρ_4 ∘ C.Ψ) z = ρ_c (z 1, z 2) ∧ (z_4 ∘ C.Ψ) z = z_c (z 1, z 2) := by
    intro z hz
    have hp_U₂ : (z 1, z 2) ∈ Metric.ball (0 : ℝ × ℝ) C.δ := hmem_ball12 hz
    have hz_sl : slice12 (z 1, z 2) ∈ openBox4 C.δ := slice12_mem_openBox4 C.δ_pos hp_U₂
    have hq_sl_Q : spatialProj4 (C.Ψ (slice12 (z 1, z 2))) ∈ S₀.Q := C.Ψ_maps hz_sl
    have hρ_inv_Q : ∀ θ : ℝ, ∀ q ∈ S₀.Q,
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0
          (exteriorSpatialFlow3 S A θ q))) =
        Real.sqrt (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 q)) := by
      intro θ q hq
      obtain ⟨hX_i, hTZ_i, hTT_i⟩ := killing_gram_T_Z_invariant_Q4 S A θ hq
      congr 1
      unfold orbitAreaInvariant4
      rw [hTZ_i, hTT_i, hX_i]
    have hρ_z_sl : (ρ_4 ∘ C.Ψ) z = (ρ_4 ∘ C.Ψ) (slice12 (z 1, z 2)) := by
      simp only [Function.comp_apply, ρ_4, weylRho4]
      exact C.spatial_invariant
        (f := fun q => Real.sqrt (orbitAreaInvariant4 stationaryVec4 A.Z S.toExterior.g (spacetimePoint4 0 q)))
        hρ_inv_Q z hz (slice12 (z 1, z 2)) hz_sl rfl rfl
    have hz_z_sl : (z_4 ∘ C.Ψ) z = (z_4 ∘ C.Ψ) (slice12 (z 1, z 2)) := by
      simp only [Function.comp_apply, z_4, weylZ4]
      exact C.spatial_invariant (fun θ q hq => W_pot.z_Weyl_invariant_Q θ q hq)
        z hz (slice12 (z 1, z 2)) hz_sl rfl rfl
    constructor
    · rw [hρ_z_sl]
      simp only [Function.comp_apply, ρ_4, weylRho4]
      let w := C.Ψ (slice12 (z 1, z 2))
      have hw_E : w ∈ S₀.exteriorDomain := C.Ψ_maps hz_sl
      let w0 := spacetimePoint4 0 (spatialProj4 w)
      have hw0_E : w0 ∈ S₀.exteriorDomain :=
        (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hq_sl_Q
      have hst : w = stationaryFlow4 (w 0) w0 := by
        ext μ; cases μ using Fin.cases <;>
          simp only [w0, stationaryFlow4, spacetimePoint4, spatialProj4,
            Fin.cases_zero, Fin.cases_succ, zero_add]
      have hZ_eq : A.Z w = A.Z w0 := by
        ext μ
        rw [← A.periodic_flow.flow_generator _ hw_E μ,
            ← A.periodic_flow.flow_generator _ hw0_E μ]
        have hfl : (fun τ : ℝ => A.Φ τ w μ) =
            fun τ : ℝ => A.Φ τ w0 μ + ((w 0) • basisVec4 0 : Vec4) μ := by
          ext τ; conv_lhs => rw [hst]
          rw [A.periodic_flow.flow_stationary τ (w 0) w0 hw0_E, stationaryFlow4_eq_add_smul]; rfl
        rw [hfl, deriv_add_const]
      have hg_eq : S₀.g w = S₀.g w0 := by
        conv_lhs => rw [hst]
        exact S₀.g_stationaryFlow4_eq (w 0) (S₀.Q_sub_Ω₃ hw0_E)
      have hh00 : h (slice12 (z 1, z 2)) 0 0 = killingNorm4 stationaryVec4 S₀.g w0 := by
        have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g (slice12 (z 1, z 2))
          (basisVec4 0) (basisVec4 0)
        have hl : bilinForm4 (h (slice12 (z 1, z 2))) (basisVec4 0) (basisVec4 0) =
            h (slice12 (z 1, z 2)) 0 0 := by
          unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
            Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero]
        rw [← hl, h1, C.push_stationary _ hz_sl]; unfold killingNorm4 quadForm4
        rw [hg_eq]; rfl
      have hh03 : h (slice12 (z 1, z 2)) 0 3 =
          bilinForm4 (S₀.g w0) (stationaryVec4 w0) (A.Z w0) := by
        have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g (slice12 (z 1, z 2))
          (basisVec4 0) (basisVec4 3)
        have hl : bilinForm4 (h (slice12 (z 1, z 2))) (basisVec4 0) (basisVec4 3) =
            h (slice12 (z 1, z 2)) 0 3 := by
          unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
            Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
        rw [← hl, h1, C.push_stationary _ hz_sl, C.push_axial _ hz_sl, hg_eq, hZ_eq]; rfl
      have hh33 : h (slice12 (z 1, z 2)) 3 3 = killingNorm4 A.Z S₀.g w0 := by
        have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g (slice12 (z 1, z 2))
          (basisVec4 3) (basisVec4 3)
        have hl : bilinForm4 (h (slice12 (z 1, z 2))) (basisVec4 3) (basisVec4 3) =
            h (slice12 (z 1, z 2)) 3 3 := by
          unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
            Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
        rw [← hl, h1, C.push_axial _ hz_sl]; unfold killingNorm4 quadForm4
        rw [hg_eq, hZ_eq]
      dsimp only [ρ_c]
      congr 1
      have h1 : orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3)
          h (slice12 (z 1, z 2)) =
          (h (slice12 (z 1, z 2)) 0 3) ^ 2 -
            h (slice12 (z 1, z 2)) 0 0 * h (slice12 (z 1, z 2)) 3 3 := by
        unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
        simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
      rw [h1, hh03, hh00, hh33]; rfl
    · exact hz_z_sl
  -- Helper: relate `pderiv4` of `f₂ ∘ (z ↦ (z 1, z 2))` on `openBox4 C.δ` to `pderiv2_0`, `pderiv2_1`:
  have hp_lift2 : ∀ {f₂ : ℝ × ℝ → ℝ} (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ (Metric.ball 0 C.δ))
      {z : Vec4} (hz : z ∈ openBox4 C.δ),
      let F₄ : Vec4 → ℝ := fun w => f₂ (w 1, w 2)
      pderiv4 0 F₄ z = 0 ∧
      pderiv4 1 F₄ z = pderiv2_0 f₂ (z 1, z 2) ∧
      pderiv4 2 F₄ z = pderiv2_1 f₂ (z 1, z 2) ∧
      pderiv4 3 F₄ z = 0 := by
    intro f₂ hf₂ z hz F₄
    have hp : (z 1, z 2) ∈ Metric.ball (0 : ℝ × ℝ) C.δ := hmem_ball12 hz
    have hf₂_d : DifferentiableAt ℝ f₂ (z 1, z 2) :=
      ((hf₂.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).of_le (by simp)).differentiableAt
        one_ne_zero
    let π₁₂ : Vec4 →L[ℝ] ℝ × ℝ := (coordCLM4 1).prod (coordCLM4 2)
    have hfd : fderiv ℝ F₄ z = (fderiv ℝ f₂ (z 1, z 2)).comp π₁₂ :=
      (hf₂_d.hasFDerivAt.comp z π₁₂.hasFDerivAt).fderiv
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · unfold pderiv4
      rw [hfd, ContinuousLinearMap.comp_apply]
      dsimp only [π₁₂]
      simp only [ContinuousLinearMap.prod_apply, coordCLM4_apply, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      first
      | rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero]
      | rfl
  have hΨ_maps_off : ∀ z ∈ openBox4 C.δ, C.Ψ z ∈ offAxisExterior4 S A := by
    intro z hz
    rw [mem_offAxisExterior4_iff]
    refine ⟨C.Ψ_maps hz, fun hZz => ?_⟩
    have hX_pos : 0 < h z 3 3 := C.axial_norm_pos z hz
    have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 3) (basisVec4 3)
    have hl : bilinForm4 (h z) (basisVec4 3) (basisVec4 3) = h z 3 3 := by
      unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    rw [← hl, h1, C.push_axial z hz, hZz] at hX_pos
    unfold bilinForm4 at hX_pos
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hX_pos
  have hinv_props : ∀ z ∈ openBox4 C.δ,
      let p := (z 1, z 2)
      let G_11 := h (slice12 p) 2 2 / Real.sqrt (q_det p)
      let G_12 := -h (slice12 p) 1 2 / Real.sqrt (q_det p)
      let G_22 := h (slice12 p) 1 1 / Real.sqrt (q_det p)
      invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) =
        (G_11 * (pderiv2_0 ρ_c p) ^ 2 + 2 * G_12 * pderiv2_0 ρ_c p * pderiv2_1 ρ_c p +
          G_22 * (pderiv2_1 ρ_c p) ^ 2) / Real.sqrt (q_det p) ∧
      invGradInner4 S₀.g ρ_4 z_4 (C.Ψ z) = 0 ∧
      invGradInner4 S₀.g z_4 z_4 (C.Ψ z) = invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) := by
    intro z hz p G_11 G_12 G_22
    have hp : p ∈ Metric.ball (0 : ℝ × ℝ) C.δ := hmem_ball12 hz
    have hΨz_off : C.Ψ z ∈ offAxisExterior4 S A := hΨ_maps_off z hz
    have hΨz_E : C.Ψ z ∈ S₀.exteriorDomain := C.Ψ_maps hz
    have hΨz_Ω : C.Ψ z ∈ stationaryCylinder4 S₀.Ω₃ := S₀.Q_sub_Ω₃ hΨz_E
    have hΨ_d : DifferentiableAt ℝ C.Ψ z :=
      ((C.Ψ_smooth.contDiffAt ((isOpen_openBox4_chart C.δ).mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hρ4_d : DifferentiableAt ℝ ρ_4 (C.Ψ z) :=
      (((contDiffOn_weylRho4 S A).contDiffAt
        ((isOpen_offAxisExterior4 S A).mem_nhds hΨz_off)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hz4_d : DifferentiableAt ℝ z_4 (C.Ψ z) :=
      (((contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).contDiffAt
        ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds hΨz_E)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hJz : IsUnit (jacobianMat4 C.Ψ z).det := C.jac_unit z hz
    have hGz : IsUnit (S₀.g (C.Ψ z)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (S₀.vacuum.lorentzian _ hΨz_Ω).det_neg)
    have hev_ρ : (ρ_4 ∘ C.Ψ) =ᶠ[nhds z] fun w => ρ_c (w 1, w 2) := by
      filter_upwards [(isOpen_openBox4_chart C.δ).mem_nhds hz] with w hw using (hcomp_eq w hw).1
    have hev_z : (z_4 ∘ C.Ψ) =ᶠ[nhds z] fun w => z_c (w 1, w 2) := by
      filter_upwards [(isOpen_openBox4_chart C.δ).mem_nhds hz] with w hw using (hcomp_eq w hw).2
    have hρc_cd' : ContDiffOn ℝ (⊤ : ℕ∞) ρ_c (Metric.ball 0 C.δ) := hρc_cd
    have hzc_cd' : ContDiffOn ℝ (⊤ : ℕ∞) z_c (Metric.ball 0 C.δ) := hzc_cd
    obtain ⟨hρ0, hρ1, hρ2, hρ3⟩ := hp_lift2 hρc_cd' hz
    obtain ⟨hz0, hz1, hz2, hz3⟩ := hp_lift2 hzc_cd' hz
    have hp_ρ : ∀ μ : Fin 4,
        pderiv4 μ (ρ_4 ∘ C.Ψ) z = pderiv4 μ (fun w => ρ_c (w 1, w 2)) z :=
      fun μ => pderiv4_eq_of_eventuallyEq hev_ρ μ
    have hp_z : ∀ μ : Fin 4,
        pderiv4 μ (z_4 ∘ C.Ψ) z = pderiv4 μ (fun w => z_c (w 1, w 2)) z :=
      fun μ => pderiv4_eq_of_eventuallyEq hev_z μ
    have hz_sl : slice12 p ∈ openBox4 C.δ := slice12_mem_openBox4 C.δ_pos hp
    have hhz : h z = h (slice12 p) := C.metric_indep12 z hz (slice12 p) hz_sl rfl rfl
    have hsym_sl : (h (slice12 p)).IsSymm :=
      (C.metric_lor.lorentzian (slice12 p) hz_sl).symm
    have horth_sl := C.metric_block (slice12 p) hz_sl
    have hW_pos : 0 < (h (slice12 p) 0 3) ^ 2 - h (slice12 p) 0 0 * h (slice12 p) 3 3 := by
      have h1 := C.orbit_area_pos (slice12 p) hz_sl
      have hW_eq : orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3)
          h (slice12 p) =
          (h (slice12 p) 0 3) ^ 2 - h (slice12 p) 0 0 * h (slice12 p) 3 3 := by
        unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
        simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
      rwa [hW_eq] at h1
    have hq_pos : 0 < q_det p := (hpos_props p hp).2.2.1
    have hsq_q_pos : 0 < Real.sqrt (q_det p) := Real.sqrt_pos.mpr hq_pos
    have hsq_q_ne : Real.sqrt (q_det p) ≠ 0 := ne_of_gt hsq_q_pos
    have hsq_q_sq : (Real.sqrt (q_det p)) ^ 2 = q_det p := Real.sq_sqrt (le_of_lt hq_pos)
    have hinv_mat := block03_12_inv_entries4 hsym_sl horth_sl
      (ne_of_gt hW_pos) (ne_of_gt hq_pos)
    have hcalc_ρρ :
        invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) =
          (G_11 * (pderiv2_0 ρ_c p) ^ 2 + 2 * G_12 * pderiv2_0 ρ_c p * pderiv2_1 ρ_c p +
            G_22 * (pderiv2_1 ρ_c p) ^ 2) / Real.sqrt (q_det p) := by
      rw [← invGradInner4_pullback_eq hΨ_d hρ4_d hρ4_d hJz hGz]
      unfold invGradInner4
      change ∑ μ : Fin 4, ∑ ν : Fin 4,
          (h z)⁻¹ μ ν * pderiv4 μ (ρ_4 ∘ C.Ψ) z * pderiv4 ν (ρ_4 ∘ C.Ψ) z = _
      rw [hhz, hinv_mat]
      simp only [hp_ρ, Fin.sum_univ_four, hρ0, hρ1, hρ2, hρ3,
        Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three]
      dsimp only [G_11, G_12, G_22, p]
      have hq_ne : q_det (z 1, z 2) ≠ 0 := ne_of_gt hq_pos
      field_simp [hq_ne, hsq_q_ne]
      dsimp only [p] at hsq_q_sq
      rw [hsq_q_sq]
      dsimp only [q_det]
      ring
    obtain ⟨hz_pde0, hz_pde1⟩ := hzc_pde p hp
    have hdetG : G_11 * G_22 - G_12 ^ 2 = 1 := (hpos_props p hp).2.2.2
    have hε_z_sq : D_out.ε_z ^ 2 = 1 := by
      rcases D_out.ε_z_cases with h1 | h1 <;> rw [h1] <;> norm_num
    have hε_j_sq : C.ε_jac ^ 2 = 1 := by
      rcases C.ε_jac_cases with h1 | h1 <;> rw [h1] <;> norm_num
    have hcalc_ρz : invGradInner4 S₀.g ρ_4 z_4 (C.Ψ z) = 0 := by
      rw [← invGradInner4_pullback_eq hΨ_d hρ4_d hz4_d hJz hGz]
      unfold invGradInner4
      change ∑ μ : Fin 4, ∑ ν : Fin 4,
          (h z)⁻¹ μ ν * pderiv4 μ (ρ_4 ∘ C.Ψ) z * pderiv4 ν (z_4 ∘ C.Ψ) z = 0
      rw [hhz, hinv_mat]
      simp only [hp_ρ, hp_z, Fin.sum_univ_four, hρ0, hρ1, hρ2, hρ3, hz0, hz1, hz2, hz3,
        Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three]
      have hq_ne : q_det (z 1, z 2) ≠ 0 := ne_of_gt hq_pos
      have hz_pde0' : pderiv2_0 z_c (z 1, z 2) =
          D_out.ε_z * C.ε_jac *
            (G_12 * pderiv2_0 ρ_c (z 1, z 2) + G_22 * pderiv2_1 ρ_c (z 1, z 2)) := hz_pde0
      have hz_pde1' : pderiv2_1 z_c (z 1, z 2) =
          -(D_out.ε_z * C.ε_jac) *
            (G_11 * pderiv2_0 ρ_c (z 1, z 2) + G_12 * pderiv2_1 ρ_c (z 1, z 2)) := hz_pde1
      dsimp only [G_11, G_12, G_22, p] at hz_pde0' hz_pde1' ⊢
      dsimp only [p] at hsq_q_ne hsq_q_sq
      rw [hz_pde0', hz_pde1']
      field_simp [hq_ne, hsq_q_ne]
      ring
    have hcalc_zz :
        invGradInner4 S₀.g z_4 z_4 (C.Ψ z) = invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) := by
      have hlhs_zz :
          invGradInner4 S₀.g z_4 z_4 (C.Ψ z) =
            (G_11 * (pderiv2_0 z_c p) ^ 2 + 2 * G_12 * pderiv2_0 z_c p * pderiv2_1 z_c p +
              G_22 * (pderiv2_1 z_c p) ^ 2) / Real.sqrt (q_det p) := by
        rw [← invGradInner4_pullback_eq hΨ_d hz4_d hz4_d hJz hGz]
        unfold invGradInner4
        change ∑ μ : Fin 4, ∑ ν : Fin 4,
            (h z)⁻¹ μ ν * pderiv4 μ (z_4 ∘ C.Ψ) z * pderiv4 ν (z_4 ∘ C.Ψ) z = _
        rw [hhz, hinv_mat]
        simp only [hp_z, Fin.sum_univ_four, hz0, hz1, hz2, hz3,
          Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three]
        dsimp only [G_11, G_12, G_22, p]
        have hq_ne : q_det (z 1, z 2) ≠ 0 := ne_of_gt hq_pos
        field_simp [hq_ne, hsq_q_ne]
        dsimp only [p] at hsq_q_sq
        rw [hsq_q_sq]
        dsimp only [q_det]
        ring
      have hnum_eq :
          G_11 * (pderiv2_0 z_c p) ^ 2 + 2 * G_12 * pderiv2_0 z_c p * pderiv2_1 z_c p +
            G_22 * (pderiv2_1 z_c p) ^ 2 =
          G_11 * (pderiv2_0 ρ_c p) ^ 2 + 2 * G_12 * pderiv2_0 ρ_c p * pderiv2_1 ρ_c p +
            G_22 * (pderiv2_1 ρ_c p) ^ 2 := by
        have hz_pde0' : pderiv2_0 z_c p =
            D_out.ε_z * C.ε_jac * (G_12 * pderiv2_0 ρ_c p + G_22 * pderiv2_1 ρ_c p) := hz_pde0
        have hz_pde1' : pderiv2_1 z_c p =
            -(D_out.ε_z * C.ε_jac) * (G_11 * pderiv2_0 ρ_c p + G_12 * pderiv2_1 ρ_c p) := hz_pde1
        have hs : D_out.ε_z ^ 2 * C.ε_jac ^ 2 = 1 := by rw [hε_z_sq, hε_j_sq, one_mul]
        calc G_11 * (pderiv2_0 z_c p) ^ 2 + 2 * G_12 * pderiv2_0 z_c p * pderiv2_1 z_c p +
              G_22 * (pderiv2_1 z_c p) ^ 2
            = (D_out.ε_z ^ 2 * C.ε_jac ^ 2) * (G_11 * G_22 - G_12 ^ 2) *
                (G_11 * (pderiv2_0 ρ_c p) ^ 2 + 2 * G_12 * pderiv2_0 ρ_c p * pderiv2_1 ρ_c p +
                  G_22 * (pderiv2_1 ρ_c p) ^ 2) := by
              rw [hz_pde0', hz_pde1']; ring
          _ = G_11 * (pderiv2_0 ρ_c p) ^ 2 + 2 * G_12 * pderiv2_0 ρ_c p * pderiv2_1 ρ_c p +
                G_22 * (pderiv2_1 ρ_c p) ^ 2 := by
              rw [hs, hdetG, one_mul, one_mul]
      rw [hlhs_zz, hcalc_ρρ, hnum_eq]
    exact ⟨hcalc_ρρ, hcalc_ρz, hcalc_zz⟩
  refine ⟨hcomp_eq, fun z hz => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hinv_props z hz
    have hz_sl : slice12 (z 1, z 2) ∈ openBox4 C.δ :=
      slice12_mem_openBox4 C.δ_pos (hmem_ball12 hz)
    obtain ⟨h1_sl, _, _⟩ := hinv_props (slice12 (z 1, z 2)) hz_sl
    have hsl_12 : ((slice12 (z 1, z 2)) 1, (slice12 (z 1, z 2)) 2) = (z 1, z 2) := rfl
    rw [hsl_12] at h1_sl
    exact ⟨h2, h3, h1.trans h1_sl.symm⟩
  · have hz_sl : slice12 p ∈ openBox4 C.δ := slice12_mem_openBox4 C.δ_pos hp
    obtain ⟨h1_sl, _, _⟩ := hinv_props (slice12 p) hz_sl
    have hsl_p : ((slice12 p) 1, (slice12 p) 2) = p := by
      rcases p with ⟨p1, p2⟩; rfl
    rw [hsl_p] at h1_sl
    have hsq_q_ne : Real.sqrt (q_det p) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hpos_props p hp).2.2.1)
    obtain ⟨hz_pde0, hz_pde1⟩ := hzc_pde p hp
    have hz_pde0' : pderiv2_0 z_c p =
        D_out.ε_z * C.ε_jac *
          ((-h (slice12 p) 1 2 / Real.sqrt (q_det p)) * pderiv2_0 ρ_c p +
            (h (slice12 p) 1 1 / Real.sqrt (q_det p)) * pderiv2_1 ρ_c p) := hz_pde0
    have hz_pde1' : pderiv2_1 z_c p =
        -(D_out.ε_z * C.ε_jac) *
          ((h (slice12 p) 2 2 / Real.sqrt (q_det p)) * pderiv2_0 ρ_c p +
            (-h (slice12 p) 1 2 / Real.sqrt (q_det p)) * pderiv2_1 ρ_c p) := hz_pde1
    change pderiv2_0 ρ_c p * pderiv2_1 z_c p - pderiv2_1 ρ_c p * pderiv2_0 z_c p =
      -(D_out.ε_z * C.ε_jac) * Real.sqrt (q_det p) * invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 p))
    rw [h1_sl, hz_pde0', hz_pde1']
    field_simp [hsq_q_ne]
    ring

/-! ### 4b. Transverse Weyl Ricci difference formula (`weylCustomF_ricci_diff4`) -/

/-- Smoothness of `invGradInner4 g f₁ f₂` on any open Lorentzian domain `Ω`. -/
lemma contDiffOn_invGradInner4
    {Ω : Set Vec4} {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g Ω)
    {f₁ f₂ : Vec4 → ℝ}
    (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ Ω) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (invGradInner4 g f₁ f₂) Ω := by
  unfold invGradInner4
  refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ μ ν) Ω := fun x hx =>
    (contDiffAt_matrix_inv_entry4
      (fun a b => (hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hx))
      (ne_of_lt (hg.lorentzian x hx).det_neg) μ ν).contDiffWithinAt
  exact (hinv.mul (contDiffOn_pderiv4_top μ hg.open_domain hf₁)).mul
    (contDiffOn_pderiv4_top ν hg.open_domain hf₂)

/-- Stationary invariance of `invGradInner4 S.toExterior.g f₁ f₂` for time-independent `f₁, f₂`. -/
lemma invGradInner4_stationary_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    {Ω : Set Vec4} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Ω ⊆ stationaryCylinder4 S.toExterior.Ω₃)
    (hΩ_st : ∀ (s : ℝ) {w : Vec4}, w ∈ Ω → stationaryFlow4 s w ∈ Ω)
    {f₁ f₂ : Vec4 → ℝ}
    (hf₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ Ω) (hf₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ Ω)
    (hf₁_st : ∀ s : ℝ, ∀ w : Vec4, f₁ (stationaryFlow4 s w) = f₁ w)
    (hf₂_st : ∀ s : ℝ, ∀ w : Vec4, f₂ (stationaryFlow4 s w) = f₂ w)
    (s : ℝ) {x : Vec4} (hx : x ∈ Ω) :
    invGradInner4 S.toExterior.g f₁ f₂ (stationaryFlow4 s x) =
      invGradInner4 S.toExterior.g f₁ f₂ x := by
  let S₀ := S.toExterior
  have hsx : stationaryFlow4 s x ∈ Ω := hΩ_st s hx
  have hst_d : DifferentiableAt ℝ (stationaryFlow4 s) x := by
    have heq : stationaryFlow4 s = fun w : Vec4 => w + s • basisVec4 0 :=
      funext fun w => stationaryFlow4_eq_add_smul s w
    rw [heq]
    exact differentiableAt_id.add (differentiableAt_const _)
  have hf₁_d : DifferentiableAt ℝ f₁ (stationaryFlow4 s x) :=
    ((hf₁.contDiffAt (hΩ_open.mem_nhds hsx)).of_le (by simp)).differentiableAt one_ne_zero
  have hf₂_d : DifferentiableAt ℝ f₂ (stationaryFlow4 s x) :=
    ((hf₂.contDiffAt (hΩ_open.mem_nhds hsx)).of_le (by simp)).differentiableAt one_ne_zero
  have hJ_id : jacobianMat4 (stationaryFlow4 s) x = 1 := jacobianMat4_stationaryFlow4 s x
  have hJ_u : IsUnit (jacobianMat4 (stationaryFlow4 s) x).det := by
    rw [hJ_id, Matrix.det_one]; exact isUnit_one
  have hG_u : IsUnit (S₀.g (stationaryFlow4 s x)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (S₀.vacuum.lorentzian _ (hΩ_sub hsx)).det_neg)
  rw [← invGradInner4_pullback_eq hst_d hf₁_d hf₂_d hJ_u hG_u]
  have hpb_eq : ∀ w ∈ Ω, pullbackSym2_4 (stationaryFlow4 s) S₀.g w = S₀.g w := by
    intro w hw
    change (jacobianMat4 (stationaryFlow4 s) w).transpose * S₀.g (stationaryFlow4 s w) *
        jacobianMat4 (stationaryFlow4 s) w = S₀.g w
    rw [jacobianMat4_stationaryFlow4 s w, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact S₀.g_stationaryFlow4_eq s (hΩ_sub hw)
  have hf1_c : f₁ ∘ stationaryFlow4 s = f₁ := funext (hf₁_st s)
  have hf2_c : f₂ ∘ stationaryFlow4 s = f₂ := funext (hf₂_st s)
  rw [hf1_c, hf2_c]
  unfold invGradInner4
  simp only [hpb_eq x hx]
  rfl

/-- `{0, 3} ⊕ {1, 2}` block-diagonal Weyl–Papapetrou metric with Extremal Kerr `{0, 3}` Killing
block and arbitrary transverse conformal factor `F(y 1, y 2)`. -/
def weylCustomFMetric4 (M a : ℝ) (F : ℝ × ℝ → ℝ) : Sym2Field4 :=
  fun y =>
    let ρ := y 1
    let z := y 2
    let X := ekErnstX M ρ z
    let om_ek := ekOmega M a ρ z
    let f := F (ρ, z)
    let g00 := -ρ ^ 2 / X + X * om_ek ^ 2
    let g03 := X * om_ek
    Matrix.of (tab4
      (tab4 g00 0 0 g03)
      (tab4 0 f 0 0)
      (tab4 0 0 f 0)
      (tab4 g03 0 0 X))

lemma ekWeylMetric4_eq_weylCustomFMetric4 (M a : ℝ) :
    ekWeylMetric4 M a = weylCustomFMetric4 M a (fun p => ekConformalF M p.1 p.2) :=
  rfl

lemma isSymm_weylCustomFMetric4 (M a : ℝ) (F : ℝ × ℝ → ℝ) (y : Vec4) :
    (weylCustomFMetric4 M a F y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, weylCustomFMetric4]
  fin_cases i <;> fin_cases j <;> rfl

lemma weylCustomFMetric4_inv
    {M : ℝ} (hM : 0 < M) (a : ℝ) (F : ℝ × ℝ → ℝ) {y : Vec4}
    (hy : y ∈ weylHalfSpace4) (hF_pos : 0 < F (y 1, y 2)) :
    let ρ := y 1
    let z := y 2
    let X := ekErnstX M ρ z
    let om_ek := ekOmega M a ρ z
    let f := F (ρ, z)
    let g00 := -ρ ^ 2 / X + X * om_ek ^ 2
    let g03 := X * om_ek
    (weylCustomFMetric4 M a F y)⁻¹ =
      Matrix.of (tab4
        (tab4 (-X / ρ ^ 2) 0 0 (g03 / ρ ^ 2))
        (tab4 0 (1 / f) 0 0)
        (tab4 0 0 (1 / f) 0)
        (tab4 (g03 / ρ ^ 2) 0 0 (-g00 / ρ ^ 2))) := by
  intro ρ z X om_ek f g00 g03
  have hρ_pos : 0 < ρ := hy
  have hX_pos : 0 < X := ekErnstX_pos hM hρ_pos z
  have hX_ne : X ≠ 0 := ne_of_gt hX_pos
  have hW_eq : (weylCustomFMetric4 M a F y 0 3) ^ 2 -
      weylCustomFMetric4 M a F y 0 0 * weylCustomFMetric4 M a F y 3 3 = ρ ^ 2 := by
    simp only [weylCustomFMetric4, Matrix.of_apply, tab4_zero, tab4_three]
    dsimp only [ρ, z, X, om_ek] at hX_ne ⊢
    field_simp [hX_ne]; ring
  have hq_eq : weylCustomFMetric4 M a F y 1 1 * weylCustomFMetric4 M a F y 2 2 -
      (weylCustomFMetric4 M a F y 1 2) ^ 2 = f ^ 2 := by
    simp only [weylCustomFMetric4, Matrix.of_apply, tab4_one, tab4_two]
    dsimp only [f, ρ, z]; ring
  have hW_ne : (weylCustomFMetric4 M a F y 0 3) ^ 2 -
      weylCustomFMetric4 M a F y 0 0 * weylCustomFMetric4 M a F y 3 3 ≠ 0 := by
    rw [hW_eq]; exact pow_ne_zero 2 (ne_of_gt hρ_pos)
  have hq_ne : weylCustomFMetric4 M a F y 1 1 * weylCustomFMetric4 M a F y 2 2 -
      (weylCustomFMetric4 M a F y 1 2) ^ 2 ≠ 0 := by
    rw [hq_eq]; exact pow_ne_zero 2 (ne_of_gt hF_pos)
  have horth : weylCustomFMetric4 M a F y 0 1 = 0 ∧ weylCustomFMetric4 M a F y 0 2 = 0 ∧
      weylCustomFMetric4 M a F y 3 1 = 0 ∧ weylCustomFMetric4 M a F y 3 2 = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hinv := block03_12_inv_entries4 (isSymm_weylCustomFMetric4 M a F y) horth hW_ne hq_ne
  dsimp only [] at hinv
  rw [hinv, hW_eq, hq_eq]
  have hf_ne : f ≠ 0 := ne_of_gt hF_pos
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [weylCustomFMetric4, Matrix.of_apply,
      tab4_zero, tab4_one, tab4_two, tab4_three] <;>
    (dsimp only [ρ, z, X, om_ek, f, g00, g03] at hf_ne ⊢; try field_simp [hf_ne]; try ring_nf)

private lemma pderiv4_zero_of_shift_eq {H : Vec4 → ℝ} {x : Vec4} {μ : Fin 4}
    (hind : ∀ t : ℝ, H (x + t • basisVec4 μ) = H x) :
    pderiv4 μ H x = 0 := by
  by_cases hd : DifferentiableAt ℝ H x
  · exact pderiv4_eq_zero_of_indep hd hind
  · unfold pderiv4; rw [fderiv_zero_of_not_differentiableAt hd]; rfl

private lemma pderiv4_lift12 {G₂ : ℝ × ℝ → ℝ} {y : Vec4}
    (hG₂ : DifferentiableAt ℝ G₂ (y 1, y 2)) :
    pderiv4 0 (fun w : Vec4 => G₂ (w 1, w 2)) y = 0 ∧
    pderiv4 1 (fun w : Vec4 => G₂ (w 1, w 2)) y = pderiv2_0 G₂ (y 1, y 2) ∧
    pderiv4 2 (fun w : Vec4 => G₂ (w 1, w 2)) y = pderiv2_1 G₂ (y 1, y 2) ∧
    pderiv4 3 (fun w : Vec4 => G₂ (w 1, w 2)) y = 0 := by
  let π₁₂ : Vec4 →L[ℝ] ℝ × ℝ := (coordCLM4 1).prod (coordCLM4 2)
  have hfd : fderiv ℝ (fun w : Vec4 => G₂ (w 1, w 2)) y = (fderiv ℝ G₂ (y 1, y 2)).comp π₁₂ :=
    (hG₂.hasFDerivAt.comp y π₁₂.hasFDerivAt).fderiv
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold pderiv4
    rw [hfd, ContinuousLinearMap.comp_apply]
    dsimp only [π₁₂]
    simp only [ContinuousLinearMap.prod_apply, coordCLM4_apply, basisVec4_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    first
    | rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero]
    | rfl

private lemma weylCustomFMetric4_christoffel
    {M : ℝ} (hM : 0 < M) (a : ℝ) {U₂ : Set (ℝ × ℝ)} (hU₂_open : IsOpen U₂)
    (hU₂_sub : U₂ ⊆ weylHalfPlane)
    {F : ℝ × ℝ → ℝ} (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F U₂)
    (hF_pos : ∀ p ∈ U₂, 0 < F p)
    {y : Vec4} (hy : (y 1, y 2) ∈ U₂) :
    let h_F := weylCustomFMetric4 M a F
    let h_EK := ekWeylMetric4 M a
    let u₁ := pderiv2_0 F (y 1, y 2) / (2 * F (y 1, y 2))
    let u₂ := pderiv2_1 F (y 1, y 2) / (2 * F (y 1, y 2))
    (∀ σ : Fin 4, σ = 0 ∨ σ = 3 → ∀ i : Fin 4, i = 1 ∨ i = 2 → ∀ j : Fin 4, j = 1 ∨ j = 2 →
      christoffel4 h_F y σ i j = 0) ∧
    (∀ σ : Fin 4, σ = 0 ∨ σ = 3 → ∀ b : Fin 4, b = 0 ∨ b = 3 → ∀ i : Fin 4, i = 1 ∨ i = 2 →
      christoffel4 h_F y σ b i = christoffel4 h_EK y σ b i ∧
      christoffel4 h_F y σ i b = christoffel4 h_EK y σ i b) ∧
    (christoffel4 h_F y 0 0 1 + christoffel4 h_F y 3 3 1 = 1 / y 1 ∧
     christoffel4 h_F y 0 0 2 + christoffel4 h_F y 3 3 2 = 0) ∧
    (∀ k : Fin 4, k = 1 ∨ k = 2 → ∀ b : Fin 4, b = 0 ∨ b = 3 → ∀ i : Fin 4, i = 1 ∨ i = 2 →
      christoffel4 h_F y k b i = 0 ∧ christoffel4 h_F y k i b = 0) ∧
    (christoffel4 h_F y 1 1 1 = u₁ ∧ christoffel4 h_F y 1 1 2 = u₂ ∧
     christoffel4 h_F y 1 2 1 = u₂ ∧ christoffel4 h_F y 1 2 2 = -u₁ ∧
     christoffel4 h_F y 2 1 1 = -u₂ ∧ christoffel4 h_F y 2 1 2 = u₁ ∧
     christoffel4 h_F y 2 2 1 = u₁ ∧ christoffel4 h_F y 2 2 2 = u₂) := by
  intro h_F h_EK u₁ u₂
  have hy_half : y ∈ weylHalfSpace4 := hU₂_sub hy
  have hρ_pos : 0 < y 1 := hy_half
  have hρ_ne : y 1 ≠ 0 := ne_of_gt hρ_pos
  have hFy_pos : 0 < F (y 1, y 2) := hF_pos _ hy
  have hFy_ne : F (y 1, y 2) ≠ 0 := ne_of_gt hFy_pos
  have hFEK_pos : 0 < ekConformalF M (y 1) (y 2) := ekConformalF_pos hM hρ_pos (y 2)
  have hinv_F := weylCustomFMetric4_inv hM a F hy_half hFy_pos
  have hinv_EK := weylCustomFMetric4_inv hM a (fun p => ekConformalF M p.1 p.2) hy_half hFEK_pos
  rw [← ekWeylMetric4_eq_weylCustomFMetric4] at hinv_EK
  have hp0_F : ∀ μ ν : Fin 4, pderiv4 0 (fun w => h_F w μ ν) y = 0 := by
    intro μ ν; apply pderiv4_zero_of_shift_eq; intro t
    have h1 : (y + t • basisVec4 0) 1 = y 1 := by simp [basisVec4]
    have h2 : (y + t • basisVec4 0) 2 = y 2 := by simp [basisVec4]
    dsimp only [h_F, weylCustomFMetric4]; rw [h1, h2]
  have hp3_F : ∀ μ ν : Fin 4, pderiv4 3 (fun w => h_F w μ ν) y = 0 := by
    intro μ ν; apply pderiv4_zero_of_shift_eq; intro t
    have h1 : (y + t • basisVec4 3) 1 = y 1 := by simp [basisVec4]
    have h2 : (y + t • basisVec4 3) 2 = y 2 := by simp [basisVec4]
    dsimp only [h_F, weylCustomFMetric4]; rw [h1, h2]
  have hp0_EK : ∀ μ ν : Fin 4, pderiv4 0 (fun w => h_EK w μ ν) y = 0 := by
    intro μ ν; apply pderiv4_zero_of_shift_eq; intro t
    have h1 : (y + t • basisVec4 0) 1 = y 1 := by simp [basisVec4]
    have h2 : (y + t • basisVec4 0) 2 = y 2 := by simp [basisVec4]
    dsimp only [h_EK, ekWeylMetric4]; rw [h1, h2]
  have hp3_EK : ∀ μ ν : Fin 4, pderiv4 3 (fun w => h_EK w μ ν) y = 0 := by
    intro μ ν; apply pderiv4_zero_of_shift_eq; intro t
    have h1 : (y + t • basisVec4 3) 1 = y 1 := by simp [basisVec4]
    have h2 : (y + t • basisVec4 3) 2 = y 2 := by simp [basisVec4]
    dsimp only [h_EK, ekWeylMetric4]; rw [h1, h2]
  have hp_zero_const : ∀ μ : Fin 4, pderiv4 μ (fun _ : Vec4 => (0 : ℝ)) y = 0 := by
    intro μ; exact pderiv4_zero_of_shift_eq fun _ => rfl
  have hF_d : DifferentiableAt ℝ F (y 1, y 2) :=
    ((hF_cd.contDiffAt (hU₂_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
  obtain ⟨_, hp1_f, hp2_f, _⟩ := pderiv4_lift12 hF_d
  -- 1. `Γ^a_{i j} = 0`:
  have h1_part : ∀ σ : Fin 4, σ = 0 ∨ σ = 3 → ∀ i : Fin 4, i = 1 ∨ i = 2 →
      ∀ j : Fin 4, j = 1 ∨ j = 2 → christoffel4 h_F y σ i j = 0 := by
    intro σ hσ i hi j hj
    unfold christoffel4
    dsimp only [] at hinv_F
    rw [show (h_F y)⁻¹ = _ from hinv_F]
    rcases hσ with rfl | rfl <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    · simp only [Fin.sum_univ_four, Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three,
        hp0_F, hp3_F, zero_mul, add_zero, sub_zero]
      change (1 / 2 : ℝ) *
        (_ * (pderiv4 _ (fun _ => (0 : ℝ)) y + pderiv4 _ (fun _ => (0 : ℝ)) y) +
         _ * (pderiv4 _ (fun _ => (0 : ℝ)) y + pderiv4 _ (fun _ => (0 : ℝ)) y)) = 0
      simp only [hp_zero_const, add_zero, mul_zero]
  -- 2. `Γ^a_{b i}(h_F) = Γ^a_{b i}(h_EK)`:
  have h2_part : ∀ σ : Fin 4, σ = 0 ∨ σ = 3 → ∀ b : Fin 4, b = 0 ∨ b = 3 →
      ∀ i : Fin 4, i = 1 ∨ i = 2 →
        christoffel4 h_F y σ b i = christoffel4 h_EK y σ b i ∧
        christoffel4 h_F y σ i b = christoffel4 h_EK y σ i b := by
    intro σ hσ b hb i hi
    have h03_eq : ∀ c : Fin 4, c = 0 ∨ c = 3 → (fun w => h_F w b c) = (fun w => h_EK w b c) := by
      intro c hc; ext w
      rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rfl
    have hic_0 : ∀ c : Fin 4, c = 0 ∨ c = 3 →
        (fun w => h_F w i c) = (fun _ => (0 : ℝ)) ∧
        (fun w => h_EK w i c) = (fun _ => (0 : ℝ)) := by
      intro c hc
      rcases hi with rfl | rfl <;> rcases hc with rfl | rfl <;> exact ⟨rfl, rfl⟩
    constructor <;>
    · unfold christoffel4
      dsimp only [] at hinv_F hinv_EK
      rw [show (h_F y)⁻¹ = _ from hinv_F, show (h_EK y)⁻¹ = _ from hinv_EK]
      rcases hσ with rfl | rfl <;>
      · simp only [Fin.sum_univ_four, Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three,
          hp0_F, hp3_F, hp0_EK, hp3_EK, zero_mul, add_zero, sub_zero]
        rw [h03_eq 0 (Or.inl rfl), h03_eq 3 (Or.inr rfl),
            (hic_0 0 (Or.inl rfl)).1, (hic_0 0 (Or.inl rfl)).2,
            (hic_0 3 (Or.inr rfl)).1, (hic_0 3 (Or.inr rfl)).2]
  -- 3. Jacobi trace `Γ^0_{0 1} + Γ^3_{3 1} = 1 / y 1`, `Γ^0_{0 2} + Γ^3_{3 2} = 0`:
  have h3_part : christoffel4 h_F y 0 0 1 + christoffel4 h_F y 3 3 1 = 1 / y 1 ∧
      christoffel4 h_F y 0 0 2 + christoffel4 h_F y 3 3 2 = 0 := by
    let X₄ : Vec4 → ℝ := fun w => ekErnstX M (w 1) (w 2)
    let om₄ : Vec4 → ℝ := fun w => ekOmega M a (w 1) (w 2)
    let g00₄ : Vec4 → ℝ := fun w => -(w 1) ^ 2 / X₄ w + X₄ w * (om₄ w) ^ 2
    let g03₄ : Vec4 → ℝ := fun w => X₄ w * om₄ w
    have hpair_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => (w 1, w 2)) weylHalfSpace4 :=
      (contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 weylHalfSpace4).prodMk
        (contDiffOn_coord4 (n := (⊤ : ℕ∞)) 2 weylHalfSpace4)
    have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X₄ weylHalfSpace4 :=
      (contDiffOn_ekErnstX hM).comp hpair_cd fun _ hw => hw
    have hom_cd : ContDiffOn ℝ (⊤ : ℕ∞) om₄ weylHalfSpace4 :=
      (contDiffOn_ekOmega hM a).comp hpair_cd fun _ hw => hw
    have hX_d : DifferentiableAt ℝ X₄ y :=
      ((hX_cd.contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy_half)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hom_d : DifferentiableAt ℝ om₄ y :=
      ((hom_cd.contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy_half)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc1_d : DifferentiableAt ℝ (fun w : Vec4 => w 1) y := (coordCLM4 1).differentiableAt
    have hg00_cd : ContDiffOn ℝ (⊤ : ℕ∞) g00₄ weylHalfSpace4 :=
      ((((contDiffOn_coord4 (n := (⊤ : ℕ∞)) 1 weylHalfSpace4).pow 2).neg).div hX_cd
        fun w hw => ne_of_gt (ekErnstX_pos hM hw (w 2))).add (hX_cd.mul (hom_cd.pow 2))
    have hg00_d : DifferentiableAt ℝ g00₄ y :=
      ((hg00_cd.contDiffAt (isOpen_weylHalfSpace4.mem_nhds hy_half)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hg03_d : DifferentiableAt ℝ g03₄ y := hX_d.mul hom_d
    have hev_det : (fun w : Vec4 => (g03₄ w) ^ 2 - g00₄ w * X₄ w) =ᶠ[nhds y]
        fun w : Vec4 => (w 1) ^ 2 := by
      filter_upwards [isOpen_weylHalfSpace4.mem_nhds hy_half] with w hw
      have hXw : X₄ w ≠ 0 := ne_of_gt (ekErnstX_pos hM hw (w 2))
      dsimp only [g03₄, g00₄]; field_simp [hXw]; ring
    have htr_i : ∀ i : Fin 4, i = 1 ∨ i = 2 →
        christoffel4 h_F y 0 0 i + christoffel4 h_F y 3 3 i =
          pderiv4 i (fun w : Vec4 => (w 1) ^ 2) y / (2 * (y 1) ^ 2) := by
      intro i hi
      have hpi : pderiv4 i (fun z => (g03₄ ^ 2) z - (g00₄ * X₄) z) y =
          pderiv4 i (fun w : Vec4 => (w 1) ^ 2) y :=
        pderiv4_eq_of_eventuallyEq hev_det i
      rw [pderiv4_sub (hg03_d.pow 2) (hg00_d.mul hX_d) i] at hpi
      have hp_g03 : pderiv4 i (g03₄ ^ 2) y = pderiv4 i (fun z => (g03₄ z) ^ 2) y := rfl
      have hp_g00 : pderiv4 i (g00₄ * X₄) y = pderiv4 i (fun z => g00₄ z * X₄ z) y := rfl
      rw [hp_g03, hp_g00, pderiv4_pow hg03_d 2 i, pderiv4_mul hg00_d hX_d i] at hpi
      unfold christoffel4
      dsimp only [] at hinv_F
      rw [show (h_F y)⁻¹ = _ from hinv_F]
      simp only [Fin.sum_univ_four, Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three,
        hp0_F, hp3_F, zero_mul, add_zero, zero_add, sub_zero]
      change (1 / 2 : ℝ) * ((-X₄ y / (y 1) ^ 2) * pderiv4 i g00₄ y +
          (g03₄ y / (y 1) ^ 2) * pderiv4 i g03₄ y) +
        (1 / 2 : ℝ) * ((g03₄ y / (y 1) ^ 2) * pderiv4 i g03₄ y +
          (-g00₄ y / (y 1) ^ 2) * pderiv4 i X₄ y) = _
      rw [← hpi]
      field_simp [hρ_ne]; ring
    constructor
    · rw [htr_i 1 (Or.inl rfl), pderiv4_pow hc1_d 2 1]
      have hp11 : pderiv4 1 (coordCLM4 1) y = 1 := by
        unfold pderiv4; rw [(coordCLM4 1).fderiv]; simp [coordCLM4, basisVec4]
      change (2 : ℝ) * (y 1) ^ (2 - 1) * pderiv4 1 (coordCLM4 1) y / (2 * (y 1) ^ 2) = 1 / y 1
      rw [hp11]; field_simp [hρ_ne]; ring
    · rw [htr_i 2 (Or.inr rfl), pderiv4_pow hc1_d 2 2]
      have hp21 : pderiv4 2 (coordCLM4 1) y = 0 := by
        unfold pderiv4; rw [(coordCLM4 1).fderiv]; simp [coordCLM4, basisVec4]
      change (2 : ℝ) * (y 1) ^ (2 - 1) * pderiv4 2 (coordCLM4 1) y / (2 * (y 1) ^ 2) = 0
      rw [hp21]; ring
  -- 4. `Γ^k_{b i} = Γ^k_{i b} = 0` (`k, i ∈ {1, 2}, b ∈ {0, 3}`):
  have h4_part : ∀ k : Fin 4, k = 1 ∨ k = 2 → ∀ b : Fin 4, b = 0 ∨ b = 3 →
      ∀ i : Fin 4, i = 1 ∨ i = 2 →
        christoffel4 h_F y k b i = 0 ∧ christoffel4 h_F y k i b = 0 := by
    intro k hk b hb i hi
    have hbk : (fun w => h_F w b k) = (fun _ => (0 : ℝ)) := by
      rcases hb with rfl | rfl <;> rcases hk with rfl | rfl <;> rfl
    have hbi : (fun w => h_F w b i) = (fun _ => (0 : ℝ)) := by
      rcases hb with rfl | rfl <;> rcases hi with rfl | rfl <;> rfl
    have hib : (fun w => h_F w i b) = (fun _ => (0 : ℝ)) := by
      rcases hi with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl
    have hpb_ik : pderiv4 b (fun w => h_F w i k) y = 0 := by
      rcases hb with rfl | rfl
      · exact hp0_F i k
      · exact hp3_F i k
    constructor <;>
    · unfold christoffel4
      dsimp only [] at hinv_F
      rw [show (h_F y)⁻¹ = _ from hinv_F]
      rcases hk with rfl | rfl <;>
      · simp only [Fin.sum_univ_four, Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three,
          zero_mul, add_zero, zero_add]
        try rw [hbk]
        try rw [hbi]
        try rw [hib]
        simp only [hpb_ik, hp_zero_const, add_zero, sub_zero, mul_zero]
  -- 5. `{1, 2}³` Christoffels:
  have h11_eq : (fun w => h_F w 1 1) = (fun w : Vec4 => F (w 1, w 2)) := rfl
  have h22_eq : (fun w => h_F w 2 2) = (fun w : Vec4 => F (w 1, w 2)) := rfl
  have h12_eq : (fun w => h_F w 1 2) = (fun _ : Vec4 => (0 : ℝ)) := rfl
  have h21_eq : (fun w => h_F w 2 1) = (fun _ : Vec4 => (0 : ℝ)) := rfl
  have h5_part :
      christoffel4 h_F y 1 1 1 = u₁ ∧ christoffel4 h_F y 1 1 2 = u₂ ∧
      christoffel4 h_F y 1 2 1 = u₂ ∧ christoffel4 h_F y 1 2 2 = -u₁ ∧
      christoffel4 h_F y 2 1 1 = -u₂ ∧ christoffel4 h_F y 2 1 2 = u₁ ∧
      christoffel4 h_F y 2 2 1 = u₁ ∧ christoffel4 h_F y 2 2 2 = u₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · unfold christoffel4
      dsimp only [] at hinv_F
      rw [show (h_F y)⁻¹ = _ from hinv_F]
      simp only [Fin.sum_univ_four, Matrix.of_apply, tab4_zero, tab4_one, tab4_two, tab4_three,
        zero_mul, add_zero, zero_add, h11_eq, h22_eq, h12_eq, h21_eq,
        hp1_f, hp2_f, hp_zero_const]
      dsimp only [u₁, u₂]
      field_simp [hFy_ne]; ring
  exact ⟨h1_part, h2_part, h3_part, h4_part, h5_part⟩
private lemma weylCustomFMetric4_riemann12_sum
    {M : ℝ} (hM : 0 < M) (a : ℝ) {U₂ : Set (ℝ × ℝ)} (hU₂_open : IsOpen U₂)
    (hU₂_sub : U₂ ⊆ weylHalfPlane)
    {F : ℝ × ℝ → ℝ} (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F U₂)
    (hF_pos : ∀ p ∈ U₂, 0 < F p)
    {y : Vec4} (hy : (y 1, y 2) ∈ U₂) :
    let h_F := weylCustomFMetric4 M a F
    (riemann4 h_F y 1 1 1 1 + riemann4 h_F y 2 1 2 1) -
      (riemann4 h_F y 1 2 1 2 + riemann4 h_F y 2 2 2 2) = 0 ∧
    riemann4 h_F y 1 1 1 2 + riemann4 h_F y 2 1 2 2 = 0 := by
  intro h_F
  let U_W : Set Vec4 := {w : Vec4 | (w 1, w 2) ∈ U₂}
  have hUW_open : IsOpen U_W :=
    hU₂_open.preimage ((continuous_apply 1).prodMk (continuous_apply 2))
  let G₂ : ℝ × ℝ → ℝ := fun p => (1 / 2 : ℝ) * Real.log (F p)
  have hG₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) G₂ U₂ := fun p hp =>
    (contDiffAt_const.mul
      ((hF_cd.contDiffAt (hU₂_open.mem_nhds hp)).log (ne_of_gt (hF_pos p hp)))).contDiffWithinAt
  let γ₄ : Vec4 → ℝ := fun w => G₂ (w 1, w 2)
  have hγ₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ₄ U_W :=
    hG₂_cd.comp ((contDiff_coord4 1).prodMk (contDiff_coord4 2)).contDiffOn fun _ hw => hw
  have hγ_pderiv : ∀ w ∈ U_W,
      pderiv4 1 γ₄ w = pderiv2_0 F (w 1, w 2) / (2 * F (w 1, w 2)) ∧
      pderiv4 2 γ₄ w = pderiv2_1 F (w 1, w 2) / (2 * F (w 1, w 2)) := by
    intro w hw
    have hF_d : DifferentiableAt ℝ F (w 1, w 2) :=
      ((hF_cd.contDiffAt (hU₂_open.mem_nhds hw)).of_le (by simp)).differentiableAt one_ne_zero
    have hG₂_hd : HasFDerivAt G₂ (((1 / 2 : ℝ) * (F (w 1, w 2))⁻¹) • fderiv ℝ F (w 1, w 2))
        (w 1, w 2) := by
      have h1 := (hF_d.hasFDerivAt.log (ne_of_gt (hF_pos _ hw))).const_mul (1 / 2 : ℝ)
      rw [smul_smul] at h1
      exact h1
    obtain ⟨_, hp1, hp2, _⟩ := pderiv4_lift12 hG₂_hd.differentiableAt
    have hFp_ne : F (w 1, w 2) ≠ 0 := ne_of_gt (hF_pos _ hw)
    refine ⟨?_, ?_⟩
    · change pderiv4 1 (fun z : Vec4 => G₂ (z 1, z 2)) w = _
      rw [hp1]; unfold pderiv2_0 directional; rw [hG₂_hd.fderiv]
      simp only [_root_.smul_apply, smul_eq_mul]
      field_simp [hFp_ne]
    · change pderiv4 2 (fun z : Vec4 => G₂ (z 1, z 2)) w = _
      rw [hp2]; unfold pderiv2_1 directional; rw [hG₂_hd.fderiv]
      simp only [_root_.smul_apply, smul_eq_mul]
      field_simp [hFp_ne]
  have hev111 : (fun w => christoffel4 h_F w 1 1 1) =ᶠ[nhds y] pderiv4 1 γ₄ := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw
    exact (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).2.2.2.2.1.trans
      (hγ_pderiv w hw).1.symm
  have hev112 : (fun w => christoffel4 h_F w 1 1 2) =ᶠ[nhds y] pderiv4 2 γ₄ := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw
    exact (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).2.2.2.2.2.1.trans
      (hγ_pderiv w hw).2.symm
  have hev121 : (fun w => christoffel4 h_F w 1 2 1) =ᶠ[nhds y] pderiv4 2 γ₄ := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw
    exact (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).2.2.2.2.2.2.1.trans
      (hγ_pderiv w hw).2.symm
  have hev122 : (fun w => christoffel4 h_F w 1 2 2) =ᶠ[nhds y] fun w => -pderiv4 1 γ₄ w := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw
    rw [(weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).2.2.2.2.2.2.2.1,
        (hγ_pderiv w hw).1]
  have hev211 : (fun w => christoffel4 h_F w 2 1 1) =ᶠ[nhds y] fun w => -pderiv4 2 γ₄ w := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw
    rw [(weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).2.2.2.2.2.2.2.2.1,
        (hγ_pderiv w hw).2]
  have hev212 : (fun w => christoffel4 h_F w 2 1 2) =ᶠ[nhds y] pderiv4 1 γ₄ := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw
    exact (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos
      hw).2.2.2.2.2.2.2.2.2.1.trans (hγ_pderiv w hw).1.symm
  have hev221 : (fun w => christoffel4 h_F w 2 2 1) =ᶠ[nhds y] pderiv4 1 γ₄ := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw
    exact (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos
      hw).2.2.2.2.2.2.2.2.2.2.1.trans (hγ_pderiv w hw).1.symm
  have hev222 : (fun w => christoffel4 h_F w 2 2 2) =ᶠ[nhds y] pderiv4 2 γ₄ := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw
    exact (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos
      hw).2.2.2.2.2.2.2.2.2.2.2.trans (hγ_pderiv w hw).2.symm
  obtain ⟨hc1, _, _, hc4, hc5⟩ :=
    weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hy
  obtain ⟨hc111, hc112, hc121, hc122, hc211, hc212, hc221, hc222⟩ := hc5
  have hcomm12 : pderiv4 1 (pderiv4 2 γ₄) y = pderiv4 2 (pderiv4 1 γ₄) y :=
    pderiv4_comm 1 2 ((hγ₄_cd.contDiffAt (hUW_open.mem_nhds hy)).of_le (by simp))
  have hz_c :
      christoffel4 h_F y 0 1 1 = 0 ∧ christoffel4 h_F y 3 1 1 = 0 ∧
      christoffel4 h_F y 0 2 2 = 0 ∧ christoffel4 h_F y 3 2 2 = 0 ∧
      christoffel4 h_F y 0 1 2 = 0 ∧ christoffel4 h_F y 3 1 2 = 0 ∧
      christoffel4 h_F y 0 2 1 = 0 ∧ christoffel4 h_F y 3 2 1 = 0 ∧
      christoffel4 h_F y 1 1 0 = 0 ∧ christoffel4 h_F y 1 1 3 = 0 ∧
      christoffel4 h_F y 1 2 0 = 0 ∧ christoffel4 h_F y 1 2 3 = 0 ∧
      christoffel4 h_F y 2 1 0 = 0 ∧ christoffel4 h_F y 2 1 3 = 0 ∧
      christoffel4 h_F y 2 2 0 = 0 ∧ christoffel4 h_F y 2 2 3 = 0 :=
    ⟨hc1 0 (Or.inl rfl) 1 (Or.inl rfl) 1 (Or.inl rfl),
     hc1 3 (Or.inr rfl) 1 (Or.inl rfl) 1 (Or.inl rfl),
     hc1 0 (Or.inl rfl) 2 (Or.inr rfl) 2 (Or.inr rfl),
     hc1 3 (Or.inr rfl) 2 (Or.inr rfl) 2 (Or.inr rfl),
     hc1 0 (Or.inl rfl) 1 (Or.inl rfl) 2 (Or.inr rfl),
     hc1 3 (Or.inr rfl) 1 (Or.inl rfl) 2 (Or.inr rfl),
     hc1 0 (Or.inl rfl) 2 (Or.inr rfl) 1 (Or.inl rfl),
     hc1 3 (Or.inr rfl) 2 (Or.inr rfl) 1 (Or.inl rfl),
     (hc4 1 (Or.inl rfl) 0 (Or.inl rfl) 1 (Or.inl rfl)).2,
     (hc4 1 (Or.inl rfl) 3 (Or.inr rfl) 1 (Or.inl rfl)).2,
     (hc4 1 (Or.inl rfl) 0 (Or.inl rfl) 2 (Or.inr rfl)).2,
     (hc4 1 (Or.inl rfl) 3 (Or.inr rfl) 2 (Or.inr rfl)).2,
     (hc4 2 (Or.inr rfl) 0 (Or.inl rfl) 1 (Or.inl rfl)).2,
     (hc4 2 (Or.inr rfl) 3 (Or.inr rfl) 1 (Or.inl rfl)).2,
     (hc4 2 (Or.inr rfl) 0 (Or.inl rfl) 2 (Or.inr rfl)).2,
     (hc4 2 (Or.inr rfl) 3 (Or.inr rfl) 2 (Or.inr rfl)).2⟩
  rcases hz_c with ⟨h011, h311, h022, h322, h012, h312, h021, h321,
    h110, h113, h120, h123, h210, h213, h220, h223⟩
  have hc111' : christoffel4 h_F y 1 1 1 = _ := hc111
  have hc112' : christoffel4 h_F y 1 1 2 = _ := hc112
  have hc121' : christoffel4 h_F y 1 2 1 = _ := hc121
  have hc122' : christoffel4 h_F y 1 2 2 = _ := hc122
  have hc211' : christoffel4 h_F y 2 1 1 = _ := hc211
  have hc212' : christoffel4 h_F y 2 1 2 = _ := hc212
  have hc221' : christoffel4 h_F y 2 2 1 = _ := hc221
  have hc222' : christoffel4 h_F y 2 2 2 = _ := hc222
  constructor
  · unfold riemann4
    rw [pderiv4_eq_of_eventuallyEq hev111 1, pderiv4_eq_of_eventuallyEq hev211 2,
        pderiv4_eq_of_eventuallyEq hev221 1, pderiv4_eq_of_eventuallyEq hev122 1,
        pderiv4_eq_of_eventuallyEq hev222 2, pderiv4_eq_of_eventuallyEq hev112 2,
        pderiv4_neg, pderiv4_neg]
    simp only [Fin.sum_univ_four]
    rw [h011, h311, h022, h322, h110, h113, h220, h223, h210, h021, h213, h321, h120, h012, h123, h312,
        hc111', hc112', hc121', hc122', hc211', hc212', hc221', hc222']
    ring
  · unfold riemann4
    rw [pderiv4_eq_of_eventuallyEq hev121 1, pderiv4_eq_of_eventuallyEq hev111 2,
        pderiv4_eq_of_eventuallyEq hev221 2]
    simp only [Fin.sum_univ_four]
    rw [h021, h321, h011, h311, h110, h113, h120, h123, h220, h223,
        hc111', hc112', hc121', hc122', hc211', hc221', hc222', hcomm12]
    ring

/-- Transverse Ricci difference formula between `weylCustomFMetric4 M a F` and `ekWeylMetric4 M a`:
all `{0, 3}` second derivatives cancel identically, reducing `(R_{11} - R_{22}) - (R^EK_{11} - R^EK_{22})`
and `R_{12} - R^EK_{12}` to first logarithmic derivatives of `F / F_EK`. -/
lemma weylCustomF_ricci_diff4
    {M : ℝ} (hM : 0 < M) (a : ℝ) {U₂ : Set (ℝ × ℝ)} (hU₂_open : IsOpen U₂)
    (hU₂_sub : U₂ ⊆ weylHalfPlane)
    {F : ℝ × ℝ → ℝ} (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F U₂)
    (hF_pos : ∀ p ∈ U₂, 0 < F p)
    {y : Vec4} (hy : (y 1, y 2) ∈ U₂) :
    let h_F := weylCustomFMetric4 M a F
    let h_EK := ekWeylMetric4 M a
    let F_EK : ℝ × ℝ → ℝ := fun p => ekConformalF M p.1 p.2
    let p := (y 1, y 2)
    (ricci4 h_F y 1 1 - ricci4 h_F y 2 2) - (ricci4 h_EK y 1 1 - ricci4 h_EK y 2 2) =
      (1 / y 1) * (pderiv2_0 F p / F p - pderiv2_0 F_EK p / F_EK p) ∧
    ricci4 h_F y 1 2 - ricci4 h_EK y 1 2 =
      (1 / (2 * y 1)) * (pderiv2_1 F p / F p - pderiv2_1 F_EK p / F_EK p) := by
  intro h_F h_EK F_EK p
  have hFEK_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_EK U₂ := (contDiffOn_ekConformalF hM).mono hU₂_sub
  have hFEK_pos : ∀ q ∈ U₂, 0 < F_EK q := fun q hq => ekConformalF_pos hM (hU₂_sub hq) q.2
  let U_W : Set Vec4 := {w : Vec4 | (w 1, w 2) ∈ U₂}
  have hUW_open : IsOpen U_W :=
    hU₂_open.preimage ((continuous_apply 1).prodMk (continuous_apply 2))
  -- `{0, 3}` Riemann difference for `i, j ∈ {1, 2}`:
  have hriem03_diff : ∀ (i j : Fin 4), (i = 1 ∨ i = 2) → (j = 1 ∨ j = 2) →
      (riemann4 h_F y 0 i 0 j + riemann4 h_F y 3 i 3 j) -
        (riemann4 h_EK y 0 i 0 j + riemann4 h_EK y 3 i 3 j) =
      (1 / y 1) * (christoffel4 h_F y 1 j i - christoffel4 h_EK y 1 j i) := by
    intro i j hi hj
    obtain ⟨hc1_F, hc2_F, htr_F, hc4_F, _⟩ :=
      weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hy
    obtain ⟨hc1_E, _, htr_E, hc4_E, _⟩ :=
      weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hFEK_cd hFEK_pos hy
    rw [← ekWeylMetric4_eq_weylCustomFMetric4] at hc1_E htr_E hc4_E
    have hev_0ji_F : (fun w => christoffel4 h_F w 0 j i) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [hUW_open.mem_nhds hy] with w hw
      exact (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).1
        0 (Or.inl rfl) j hj i hi
    have hev_3ji_F : (fun w => christoffel4 h_F w 3 j i) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [hUW_open.mem_nhds hy] with w hw
      exact (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).1
        3 (Or.inr rfl) j hj i hi
    have hev_0ji_E : (fun w => christoffel4 h_EK w 0 j i) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [hUW_open.mem_nhds hy] with w hw
      exact (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hFEK_cd hFEK_pos hw).1
        0 (Or.inl rfl) j hj i hi
    have hev_3ji_E : (fun w => christoffel4 h_EK w 3 j i) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [hUW_open.mem_nhds hy] with w hw
      exact (weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hFEK_cd hFEK_pos hw).1
        3 (Or.inr rfl) j hj i hi
    have hev_00i : (fun w => christoffel4 h_F w 0 0 i) =ᶠ[nhds y]
        fun w => christoffel4 h_EK w 0 0 i := by
      filter_upwards [hUW_open.mem_nhds hy] with w hw
      exact ((weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).2.1
        0 (Or.inl rfl) 0 (Or.inl rfl) i hi).1
    have hev_33i : (fun w => christoffel4 h_F w 3 3 i) =ᶠ[nhds y]
        fun w => christoffel4 h_EK w 3 3 i := by
      filter_upwards [hUW_open.mem_nhds hy] with w hw
      exact ((weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hw).2.1
        3 (Or.inr rfl) 3 (Or.inr rfl) i hi).1
    have hp0_zero : ∀ μ : Fin 4, pderiv4 μ (fun _ : Vec4 => (0 : ℝ)) y = 0 :=
      fun _ => pderiv4_zero_of_shift_eq fun _ => rfl
    unfold riemann4
    rw [pderiv4_eq_of_eventuallyEq hev_0ji_F 0, pderiv4_eq_of_eventuallyEq hev_3ji_F 3,
        pderiv4_eq_of_eventuallyEq hev_0ji_E 0, pderiv4_eq_of_eventuallyEq hev_3ji_E 3,
        pderiv4_eq_of_eventuallyEq hev_00i j, pderiv4_eq_of_eventuallyEq hev_33i j]
    simp only [hp0_zero, Fin.sum_univ_four]
    dsimp only [h_F, h_EK] at htr_F htr_E ⊢
    rw [hc1_F 0 (Or.inl rfl) j hj i hi, hc1_F 3 (Or.inr rfl) j hj i hi,
        hc1_F 0 (Or.inl rfl) j hj 1 (Or.inl rfl), hc1_F 0 (Or.inl rfl) j hj 2 (Or.inr rfl),
        hc1_F 3 (Or.inr rfl) j hj 1 (Or.inl rfl), hc1_F 3 (Or.inr rfl) j hj 2 (Or.inr rfl),
        hc1_E 0 (Or.inl rfl) j hj i hi, hc1_E 3 (Or.inr rfl) j hj i hi,
        hc1_E 0 (Or.inl rfl) j hj 1 (Or.inl rfl), hc1_E 0 (Or.inl rfl) j hj 2 (Or.inr rfl),
        hc1_E 3 (Or.inr rfl) j hj 1 (Or.inl rfl), hc1_E 3 (Or.inr rfl) j hj 2 (Or.inr rfl),
        (hc2_F 0 (Or.inl rfl) 0 (Or.inl rfl) i hi).1, (hc2_F 0 (Or.inl rfl) 3 (Or.inr rfl) i hi).1,
        (hc2_F 3 (Or.inr rfl) 0 (Or.inl rfl) i hi).1, (hc2_F 3 (Or.inr rfl) 3 (Or.inr rfl) i hi).1,
        (hc2_F 0 (Or.inl rfl) 0 (Or.inl rfl) j hj).2, (hc2_F 0 (Or.inl rfl) 3 (Or.inr rfl) j hj).2,
        (hc2_F 3 (Or.inr rfl) 0 (Or.inl rfl) j hj).2, (hc2_F 3 (Or.inr rfl) 3 (Or.inr rfl) j hj).2]
    linear_combination
      christoffel4 (weylCustomFMetric4 M a F) y 1 j i * htr_F.1 +
      christoffel4 (weylCustomFMetric4 M a F) y 2 j i * htr_F.2 -
      christoffel4 (ekWeylMetric4 M a) y 1 j i * htr_E.1 -
      christoffel4 (ekWeylMetric4 M a) y 2 j i * htr_E.2
  obtain ⟨hr12_diff_F, hr12_mix_F⟩ :=
    weylCustomFMetric4_riemann12_sum hM a hU₂_open hU₂_sub hF_cd hF_pos hy
  obtain ⟨hr12_diff_E, hr12_mix_E⟩ :=
    weylCustomFMetric4_riemann12_sum hM a hU₂_open hU₂_sub hFEK_cd hFEK_pos hy
  rw [← ekWeylMetric4_eq_weylCustomFMetric4] at hr12_diff_E hr12_mix_E
  obtain ⟨_, _, _, _, hc5_F⟩ :=
    weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hF_cd hF_pos hy
  obtain ⟨_, _, _, _, hc5_E⟩ :=
    weylCustomFMetric4_christoffel hM a hU₂_open hU₂_sub hFEK_cd hFEK_pos hy
  rw [← ekWeylMetric4_eq_weylCustomFMetric4] at hc5_E
  have hFp_ne : F p ≠ 0 := ne_of_gt (hF_pos p hy)
  have hFEKp_ne : F_EK p ≠ 0 := ne_of_gt (hFEK_pos p hy)
  have hρ_ne : y 1 ≠ 0 := ne_of_gt (hU₂_sub hy)
  constructor
  · unfold ricci4
    simp only [Fin.sum_univ_four]
    have hd11 := hriem03_diff 1 1 (Or.inl rfl) (Or.inl rfl)
    have hd22 := hriem03_diff 2 2 (Or.inr rfl) (Or.inr rfl)
    have hlin :
        ((riemann4 h_F y 0 1 0 1 + riemann4 h_F y 1 1 1 1 +
            riemann4 h_F y 2 1 2 1 + riemann4 h_F y 3 1 3 1) -
          (riemann4 h_F y 0 2 0 2 + riemann4 h_F y 1 2 1 2 +
            riemann4 h_F y 2 2 2 2 + riemann4 h_F y 3 2 3 2)) -
        ((riemann4 h_EK y 0 1 0 1 + riemann4 h_EK y 1 1 1 1 +
            riemann4 h_EK y 2 1 2 1 + riemann4 h_EK y 3 1 3 1) -
          (riemann4 h_EK y 0 2 0 2 + riemann4 h_EK y 1 2 1 2 +
            riemann4 h_EK y 2 2 2 2 + riemann4 h_EK y 3 2 3 2)) =
        (1 / y 1) * ((christoffel4 h_F y 1 1 1 - christoffel4 h_F y 1 2 2) -
          (christoffel4 h_EK y 1 1 1 - christoffel4 h_EK y 1 2 2)) := by
      linear_combination hd11 - hd22 + hr12_diff_F - hr12_diff_E
    rw [hlin]
    dsimp only [h_F, h_EK]
    rw [hc5_F.1, hc5_F.2.2.2.1, hc5_E.1, hc5_E.2.2.2.1]
    dsimp only [p] at hFp_ne hFEKp_ne ⊢
    field_simp [hρ_ne, hFp_ne, hFEKp_ne]; ring
  · unfold ricci4
    simp only [Fin.sum_univ_four]
    have hd12 := hriem03_diff 1 2 (Or.inl rfl) (Or.inr rfl)
    have hlin :
        (riemann4 h_F y 0 1 0 2 + riemann4 h_F y 1 1 1 2 +
          riemann4 h_F y 2 1 2 2 + riemann4 h_F y 3 1 3 2) -
        (riemann4 h_EK y 0 1 0 2 + riemann4 h_EK y 1 1 1 2 +
          riemann4 h_EK y 2 1 2 2 + riemann4 h_EK y 3 1 3 2) =
        (1 / y 1) * (christoffel4 h_F y 1 2 1 - christoffel4 h_EK y 1 2 1) := by
      linear_combination hd12 + hr12_mix_F - hr12_mix_E
    rw [hlin]
    dsimp only [h_F, h_EK]
    rw [hc5_F.2.2.1, hc5_E.2.2.1]
    dsimp only [p] at hFp_ne hFEKp_ne ⊢
    field_simp [hρ_ne, hFp_ne, hFEKp_ne]
/-! ### 4c. Local constancy of `conformalRatio3` on `{Φ_conf > 0}` -/

/-- Off-axis transverse conformal ratio
`Φ_conf(q) := ekConformalF M (ρ_4 (0, q)) (z_Weyl q) * g⁻¹(dρ_4, dρ_4)(0, q)`. -/
def conformalRatio3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) (q : Vec3) : ℝ :=
  let S₀ := S.toExterior
  let ρ_4 := weylRho4 S A
  ekConformalF G_tw.M (ρ_4 (spacetimePoint4 0 q)) (W_pot.z_Weyl q) *
    invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 q)

lemma contDiffOn_conformalRatio3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ContDiffOn ℝ (⊤ : ℕ∞) (conformalRatio3 S A E_col G_tw D_out W_pot) (offAxisQ4 S A) := by
  have hg_off : IsSmoothLorentzianMetric4 S.toExterior.g (offAxisExterior4 S A) :=
    ⟨isOpen_offAxisExterior4 S A,
     fun a b => (S.toExterior.vacuum.smooth a b).mono fun _ hx => S.toExterior.Q_sub_Ω₃ hx.1,
     fun x hx => S.toExterior.vacuum.lorentzian x (S.toExterior.Q_sub_Ω₃ hx.1)⟩
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (invGradInner4 S.toExterior.g (weylRho4 S A) (weylRho4 S A)) (offAxisExterior4 S A) :=
    contDiffOn_invGradInner4 hg_off (contDiffOn_weylRho4 S A) (contDiffOn_weylRho4 S A)
  intro q hq
  have hx0_off : spacetimePoint4 0 q ∈ offAxisExterior4 S A := ⟨hq.1, hq.2⟩
  have hx0_nhds : offAxisExterior4 S A ∈ nhds (spacetimePoint4 0 q) :=
    (isOpen_offAxisExterior4 S A).mem_nhds hx0_off
  have hsp0_at : ContDiffAt ℝ (⊤ : ℕ∞) (spacetimePoint4 0) q :=
    contDiff_spacetimePoint4_zero.contDiffAt
  have hρ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => weylRho4 S A (spacetimePoint4 0 w)) q :=
    ((contDiffOn_weylRho4 S A).contDiffAt hx0_nhds).comp q hsp0_at
  have hz_at : ContDiffAt ℝ (⊤ : ℕ∞) W_pot.z_Weyl q :=
    W_pot.z_Weyl_smooth.contDiffAt (W_pot.W_ball'_open.mem_nhds (W_pot.Q_sub_W_ball' hq.1))
  have hinv_at : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w => invGradInner4 S.toExterior.g (weylRho4 S A) (weylRho4 S A) (spacetimePoint4 0 w)) q :=
    (hinv_cd.contDiffAt hx0_nhds).comp q hsp0_at
  have hpair_in : (weylRho4 S A (spacetimePoint4 0 q), W_pot.z_Weyl q) ∈ weylHalfPlane := by
    have hx0_E : spacetimePoint4 0 q ∈ S.toExterior.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q).mpr hq.1
    exact Real.sqrt_pos.mpr ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hq.2).2
  have hFEK_p : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => ekConformalF G_tw.M p.1 p.2)
      (weylRho4 S A (spacetimePoint4 0 q), W_pot.z_Weyl q) :=
    (contDiffOn_ekConformalF G_tw.M_pos).contDiffAt (isOpen_weylHalfPlane.mem_nhds hpair_in)
  have hFEK_at : ContDiffAt ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × ℝ => ekConformalF G_tw.M p.1 p.2) ∘
        fun w => (weylRho4 S A (spacetimePoint4 0 w), W_pot.z_Weyl w)) q :=
    ContDiffAt.comp q hFEK_p (hρ_at.prodMk hz_at)
  exact (hFEK_at.mul hinv_at).contDiffWithinAt

private lemma block12_entries_of_inv_diag4
    {M_mat : Matrix (Fin 4) (Fin 4) ℝ}
    (hsym : M_mat.IsSymm)
    (horth : M_mat 0 1 = 0 ∧ M_mat 0 2 = 0 ∧ M_mat 3 1 = 0 ∧ M_mat 3 2 = 0)
    (hdet : IsUnit M_mat.det)
    {c : ℝ} (hc : c ≠ 0)
    (hi11 : M_mat⁻¹ 1 1 = c) (hi12 : M_mat⁻¹ 1 2 = 0) (hi22 : M_mat⁻¹ 2 2 = c) :
    M_mat 1 1 = 1 / c ∧ M_mat 1 2 = 0 ∧ M_mat 2 1 = 0 ∧ M_mat 2 2 = 1 / c := by
  have h10 : M_mat 1 0 = 0 := (show M_mat 1 0 = M_mat 0 1 from hsym.apply 0 1).trans horth.1
  have h20 : M_mat 2 0 = 0 := (show M_mat 2 0 = M_mat 0 2 from hsym.apply 0 2).trans horth.2.1
  have h13 : M_mat 1 3 = 0 := (show M_mat 1 3 = M_mat 3 1 from hsym.apply 3 1).trans horth.2.2.1
  have h23 : M_mat 2 3 = 0 := (show M_mat 2 3 = M_mat 3 2 from hsym.apply 3 2).trans horth.2.2.2
  have hi21 : M_mat⁻¹ 2 1 = 0 := by
    have hinv_t : (M_mat⁻¹).transpose = M_mat⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hsym.eq]
    have h1 := congr_fun (congr_fun hinv_t 1) 2
    simpa only [Matrix.transpose_apply, hi12] using h1
  have hmul : M_mat * M_mat⁻¹ = 1 := Matrix.mul_nonsing_inv M_mat hdet
  have he11 : M_mat 1 1 * c = 1 := by
    have h1 := congr_fun (congr_fun hmul 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, ↓reduceIte,
      h10, h13, hi11, hi21, zero_mul, mul_zero, add_zero, zero_add] at h1
    exact h1
  have he12 : M_mat 1 2 * c = 0 := by
    have h1 := congr_fun (congr_fun hmul 1) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, h10, h13, hi12, hi22, zero_mul, mul_zero, add_zero, zero_add] at h1
    exact h1
  have he22 : M_mat 2 2 * c = 1 := by
    have h1 := congr_fun (congr_fun hmul 2) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, ↓reduceIte,
      h20, h23, hi12, hi22, zero_mul, mul_zero, add_zero, zero_add] at h1
    exact h1
  have hm12 : M_mat 1 2 = 0 := (mul_eq_zero.mp he12).resolve_right hc
  have hm21 : M_mat 2 1 = 0 := (show M_mat 2 1 = M_mat 1 2 from hsym.apply 1 2).trans hm12
  exact ⟨by field_simp [hc]; linarith [he11], hm12, hm21, by field_simp [hc]; linarith [he22]⟩

private lemma pullback_localWeylChart_eq_weylCustomFMetric4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ : Vec3} (C : LocalCircularBlockChart4 S A q₀)
    {U_W : Set Vec4} (hUW_open : IsOpen U_W) (_hUW_sub : U_W ⊆ weylHalfSpace4)
    {θ₂ : ℝ × ℝ → ℝ × ℝ}
    (hθ₂_diff : ∀ y ∈ U_W, DifferentiableAt ℝ θ₂ (y 1, y 2))
    (hΘ_maps : ∀ y ∈ U_W, mkVec4 (y 0) (θ₂ (y 1, y 2)).1 (θ₂ (y 1, y 2)).2 (y 3) ∈ openBox4 C.δ)
    (hΘ_unit : ∀ y ∈ U_W,
      IsUnit (jacobianMat4 (fun w : Vec4 =>
        mkVec4 (w 0) (θ₂ (w 1, w 2)).1 (θ₂ (w 1, w 2)).2 (w 3)) y).det)
    (hρz_inv : ∀ y ∈ U_W,
      weylRho4 S A (C.Ψ (mkVec4 (y 0) (θ₂ (y 1, y 2)).1 (θ₂ (y 1, y 2)).2 (y 3))) = y 1 ∧
      weylZ4 S A E_col G_tw D_out W_pot
        (C.Ψ (mkVec4 (y 0) (θ₂ (y 1, y 2)).1 (θ₂ (y 1, y 2)).2 (y 3))) = y 2)
    (hinv_pos : ∀ y ∈ U_W,
      0 < invGradInner4 S.toExterior.g (weylRho4 S A) (weylRho4 S A)
        (C.Ψ (slice12 (θ₂ (y 1, y 2))))) :
    let S₀ := S.toExterior
    let a_KS := D_out.ε_z * W_pot.a_W
    let ρ_4 := weylRho4 S A
    let Θ₀ : Vec4 → Vec4 := fun w => mkVec4 (w 0) (θ₂ (w 1, w 2)).1 (θ₂ (w 1, w 2)).2 (w 3)
    let F_W : ℝ × ℝ → ℝ := fun p => 1 / invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 (θ₂ p)))
    ∀ y ∈ U_W, pullbackSym2_4 (C.Ψ ∘ Θ₀) S₀.g y = weylCustomFMetric4 G_tw.M a_KS F_W y := by
  intro S₀ a_KS ρ_4 Θ₀ F_W y hy
  let z_4 := weylZ4 S A E_col G_tw D_out W_pot
  let z := Θ₀ y
  have hz_B : z ∈ openBox4 C.δ := hΘ_maps y hy
  have hx_E : C.Ψ z ∈ S₀.exteriorDomain := C.Ψ_maps hz_B
  have hx_off : C.Ψ z ∈ offAxisExterior4 S A := by
    rw [mem_offAxisExterior4_iff]
    refine ⟨hx_E, fun hZ0 => ?_⟩
    have hX_pos : 0 < pullbackSym2_4 C.Ψ S₀.g z 3 3 := C.axial_norm_pos z hz_B
    have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 3) (basisVec4 3)
    have hl : bilinForm4 (pullbackSym2_4 C.Ψ S₀.g z) (basisVec4 3) (basisVec4 3) =
        pullbackSym2_4 C.Ψ S₀.g z 3 3 := by
      unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    rw [← hl, h1, C.push_axial z hz_B, hZ0] at hX_pos
    unfold bilinForm4 at hX_pos
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hX_pos
  have hΘ_c0 : (fun w : Vec4 => Θ₀ w 0) = coordCLM4 0 := rfl
  have hΘ_c1 : (fun w : Vec4 => Θ₀ w 1) = (Prod.fst ∘ θ₂) ∘ fun w : Vec4 => (w 1, w 2) := rfl
  have hΘ_c2 : (fun w : Vec4 => Θ₀ w 2) = (Prod.snd ∘ θ₂) ∘ fun w : Vec4 => (w 1, w 2) := rfl
  have hΘ_c3 : (fun w : Vec4 => Θ₀ w 3) = coordCLM4 3 := rfl
  have hΘ_d : DifferentiableAt ℝ Θ₀ y := by
    rw [differentiableAt_pi]; intro μ
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hΘ_c0]; exact (coordCLM4 0).differentiableAt
    · rw [hΘ_c1]; exact (differentiable_fst.differentiableAt.comp (y 1, y 2) (hθ₂_diff y hy)).comp y
        ((coordCLM4 1).differentiableAt.prodMk (coordCLM4 2).differentiableAt)
    · rw [hΘ_c2]; exact (differentiable_snd.differentiableAt.comp (y 1, y 2) (hθ₂_diff y hy)).comp y
        ((coordCLM4 1).differentiableAt.prodMk (coordCLM4 2).differentiableAt)
    · rw [hΘ_c3]; exact (coordCLM4 3).differentiableAt
  have hΨ_d : DifferentiableAt ℝ C.Ψ z :=
    ((C.Ψ_smooth.contDiffAt ((isOpen_openBox4_chart C.δ).mem_nhds hz_B)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hcomp_d : DifferentiableAt ℝ (C.Ψ ∘ Θ₀) y := hΨ_d.comp y hΘ_d
  have hJ_comp : jacobianMat4 (C.Ψ ∘ Θ₀) y = jacobianMat4 C.Ψ z * jacobianMat4 Θ₀ y :=
    jacobianMat4_comp hΨ_d hΘ_d
  have hJu_comp : IsUnit (jacobianMat4 (C.Ψ ∘ Θ₀) y).det := by
    rw [hJ_comp, Matrix.det_mul]; exact (C.jac_unit z hz_B).mul (hΘ_unit y hy)
  -- Columns 0 and 3 of `jacobianMat4 Θ₀ y` are `basisVec4 0` and `basisVec4 3`, and rows 0, 3 of cols 1, 2 vanish:
  have hJΘ_0 : (jacobianMat4 Θ₀ y).mulVec (basisVec4 0) = basisVec4 0 := by
    ext μ; simp only [jacobianMat4, Matrix.mulVec, dotProduct, Matrix.of_apply, basisVec4_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.isValue,
      Fin.reduceEq]
    · rw [hΘ_c0]; unfold pderiv4; rw [(coordCLM4 0).fderiv]; simp [coordCLM4, basisVec4]
    · exact pderiv4_zero_of_shift_eq fun t => by dsimp only [Θ₀]; simp [basisVec4]
    · exact pderiv4_zero_of_shift_eq fun t => by dsimp only [Θ₀]; simp [basisVec4]
    · rw [hΘ_c3]; unfold pderiv4; rw [(coordCLM4 3).fderiv]; simp [coordCLM4, basisVec4]
  have hJΘ_3 : (jacobianMat4 Θ₀ y).mulVec (basisVec4 3) = basisVec4 3 := by
    ext μ; simp only [jacobianMat4, Matrix.mulVec, dotProduct, Matrix.of_apply, basisVec4_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
      zero_add]
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.isValue,
      Fin.reduceEq]
    · rw [hΘ_c0]; unfold pderiv4; rw [(coordCLM4 0).fderiv]; simp [coordCLM4, basisVec4]
    · exact pderiv4_zero_of_shift_eq fun t => by dsimp only [Θ₀]; simp [basisVec4]
    · exact pderiv4_zero_of_shift_eq fun t => by dsimp only [Θ₀]; simp [basisVec4]
    · rw [hΘ_c3]; unfold pderiv4; rw [(coordCLM4 3).fderiv]; simp [coordCLM4, basisVec4]
  have hJΘ_row03 : ∀ j : Fin 4, (j = 1 ∨ j = 2) →
      jacobianMat4 Θ₀ y 0 j = 0 ∧ jacobianMat4 Θ₀ y 3 j = 0 := by
    intro j hj
    rcases hj with rfl | rfl <;>
    · constructor
      · simp only [jacobianMat4, Matrix.of_apply, hΘ_c0]; unfold pderiv4
        rw [(coordCLM4 0).fderiv]; simp [coordCLM4, basisVec4]
      · simp only [jacobianMat4, Matrix.of_apply, hΘ_c3]; unfold pderiv4
        rw [(coordCLM4 3).fderiv]; simp [coordCLM4, basisVec4]
  let h_W := pullbackSym2_4 (C.Ψ ∘ Θ₀) S₀.g y
  have h_W_lor : IsLorentzianMatrix4 h_W :=
    isLorentzianMatrix4_congr (S₀.vacuum.lorentzian _ (S₀.Q_sub_Ω₃ hx_E)) hJu_comp
  have h_W_sym : h_W.IsSymm := h_W_lor.symm
  have h_W_det : IsUnit h_W.det := isUnit_iff_ne_zero.mpr (ne_of_lt h_W_lor.det_neg)
  -- `{0, 3} ⊕ {1, 2}` block orthogonality of `h_W`:
  have h_W_pb : h_W = pullbackSym2_4 Θ₀ (pullbackSym2_4 C.Ψ S₀.g) y := by
    dsimp only [h_W, pullbackSym2_4]; rw [hJ_comp, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]; rfl
  have h_W_orth : h_W 0 1 = 0 ∧ h_W 0 2 = 0 ∧ h_W 3 1 = 0 ∧ h_W 3 2 = 0 := by
    have hblk := C.metric_block z hz_B
    have hsym_z := (C.metric_lor.lorentzian z hz_B).symm
    have h10 : pullbackSym2_4 C.Ψ S₀.g z 1 0 = 0 :=
      (show pullbackSym2_4 C.Ψ S₀.g z 1 0 = pullbackSym2_4 C.Ψ S₀.g z 0 1 from hsym_z.apply 0 1).trans hblk.1
    have h20 : pullbackSym2_4 C.Ψ S₀.g z 2 0 = 0 :=
      (show pullbackSym2_4 C.Ψ S₀.g z 2 0 = pullbackSym2_4 C.Ψ S₀.g z 0 2 from hsym_z.apply 0 2).trans hblk.2.1
    have h13 : pullbackSym2_4 C.Ψ S₀.g z 1 3 = 0 :=
      (show pullbackSym2_4 C.Ψ S₀.g z 1 3 = pullbackSym2_4 C.Ψ S₀.g z 3 1 from hsym_z.apply 3 1).trans hblk.2.2.1
    have h23 : pullbackSym2_4 C.Ψ S₀.g z 2 3 = 0 :=
      (show pullbackSym2_4 C.Ψ S₀.g z 2 3 = pullbackSym2_4 C.Ψ S₀.g z 3 2 from hsym_z.apply 3 2).trans hblk.2.2.2
    have hcol0 : ∀ a : Fin 4, jacobianMat4 Θ₀ y a 0 = (if a = 0 then 1 else 0) := by
      intro a; have h := congr_fun hJΘ_0 a
      simp only [Matrix.mulVec, dotProduct, basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero] at h
      exact h
    have hcol3 : ∀ a : Fin 4, jacobianMat4 Θ₀ y a 3 = (if a = 3 then 1 else 0) := by
      intro a; have h := congr_fun hJΘ_3 a
      simp only [Matrix.mulVec, dotProduct, basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h
      exact h
    obtain ⟨hr01, hr31⟩ := hJΘ_row03 1 (Or.inl rfl)
    obtain ⟨hr02, hr32⟩ := hJΘ_row03 2 (Or.inr rfl)
    let H : Matrix (Fin 4) (Fin 4) ℝ := pullbackSym2_4 C.Ψ S₀.g z
    have hH01 : H 0 1 = 0 := hblk.1
    have hH02 : H 0 2 = 0 := hblk.2.1
    have hH31 : H 3 1 = 0 := hblk.2.2.1
    have hH32 : H 3 2 = 0 := hblk.2.2.2
    have hH10 : H 1 0 = 0 := h10
    have hH20 : H 2 0 = 0 := h20
    have hH13 : H 1 3 = 0 := h13
    have hH23 : H 2 3 = 0 := h23
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [h_W_pb]
      change ((jacobianMat4 Θ₀ y).transpose * H * jacobianMat4 Θ₀ y) _ _ = 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, hcol0, hcol3, hr01, hr31, hr02, hr32]
      try rw [hH01]
      try rw [hH02]
      try rw [hH31]
      try rw [hH32]
      try rw [hH10]
      try rw [hH20]
      try rw [hH13]
      try rw [hH23]
      ring
  -- `{0, 3}` entries of `h_W`:
  have hpush0 : (jacobianMat4 (C.Ψ ∘ Θ₀) y).mulVec (basisVec4 0) = stationaryVec4 (C.Ψ z) := by
    rw [hJ_comp, ← Matrix.mulVec_mulVec, hJΘ_0, C.push_stationary z hz_B]
  have hpush3 : (jacobianMat4 (C.Ψ ∘ Θ₀) y).mulVec (basisVec4 3) = A.Z (C.Ψ z) := by
    rw [hJ_comp, ← Matrix.mulVec_mulVec, hJΘ_3, C.push_axial z hz_B]
  obtain ⟨hX_eq, hTZ_eq, hTT_eq⟩ :=
    offAxis_killing_block_eq_ekErnst4 S A E_col G_tw D_out W_pot (C.Ψ z) hx_E
      ((mem_offAxisExterior4_iff S A _).mp hx_off).2
  have hρ_val : Real.sqrt (orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
      (spacetimePoint4 0 (spatialProj4 (C.Ψ z)))) = y 1 := (hρz_inv y hy).1
  have hz_val : W_pot.z_Weyl (spatialProj4 (C.Ψ z)) = y 2 := (hρz_inv y hy).2
  have hW_val : orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
      (spacetimePoint4 0 (spatialProj4 (C.Ψ z))) = (y 1) ^ 2 := by
    have hW_nn : 0 ≤ orbitAreaInvariant4 stationaryVec4 A.Z S₀.g
        (spacetimePoint4 0 (spatialProj4 (C.Ψ z))) :=
      le_of_lt (((A.spacelike_and_orbit_area_pos_off_axis _
        ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx_E)).2.2 hx_off.2).2)
    rw [← Real.sq_sqrt hW_nn, hρ_val]
  dsimp only [S₀] at hρ_val hW_val
  dsimp only [] at hX_eq hTZ_eq hTT_eq
  rw [hρ_val, hz_val] at hX_eq hTZ_eq hTT_eq
  rw [hW_val] at hTT_eq
  have hh00 : h_W 0 0 = -(y 1) ^ 2 / ekErnstX G_tw.M (y 1) (y 2) +
      ekErnstX G_tw.M (y 1) (y 2) * (ekOmega G_tw.M a_KS (y 1) (y 2)) ^ 2 := by
    have h1 := bilinForm4_pullback_mulVec_eq (C.Ψ ∘ Θ₀) S₀.g y (basisVec4 0) (basisVec4 0)
    have hl : bilinForm4 h_W (basisVec4 0) (basisVec4 0) = h_W 0 0 := by
      unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero]
    rw [← hl, h1, hpush0]; exact hTT_eq
  have hh03 : h_W 0 3 = ekErnstX G_tw.M (y 1) (y 2) * ekOmega G_tw.M a_KS (y 1) (y 2) := by
    have h1 := bilinForm4_pullback_mulVec_eq (C.Ψ ∘ Θ₀) S₀.g y (basisVec4 0) (basisVec4 3)
    have hl : bilinForm4 h_W (basisVec4 0) (basisVec4 3) = h_W 0 3 := by
      unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    rw [← hl, h1, hpush0, hpush3]; exact hTZ_eq
  have hh30 : h_W 3 0 = ekErnstX G_tw.M (y 1) (y 2) * ekOmega G_tw.M a_KS (y 1) (y 2) :=
    (show h_W 3 0 = h_W 0 3 from h_W_sym.apply 0 3).trans hh03
  have hh33 : h_W 3 3 = ekErnstX G_tw.M (y 1) (y 2) := by
    have h1 := bilinForm4_pullback_mulVec_eq (C.Ψ ∘ Θ₀) S₀.g y (basisVec4 3) (basisVec4 3)
    have hl : bilinForm4 h_W (basisVec4 3) (basisVec4 3) = h_W 3 3 := by
      unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    rw [← hl, h1, hpush3]; exact hX_eq
  -- `{1, 2}` entries of `h_W` from `invGradInner4_pullback_eq`:
  have hρ4_d : DifferentiableAt ℝ ρ_4 (C.Ψ z) :=
    (((contDiffOn_weylRho4 S A).contDiffAt
      ((isOpen_offAxisExterior4 S A).mem_nhds hx_off)).of_le (by simp)).differentiableAt one_ne_zero
  have hz4_d : DifferentiableAt ℝ z_4 (C.Ψ z) :=
    (((contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).contDiffAt
      ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds hx_E)).of_le
        (by simp)).differentiableAt one_ne_zero
  have hGz_u : IsUnit (S₀.g (C.Ψ z)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (S₀.vacuum.lorentzian _ (S₀.Q_sub_Ω₃ hx_E)).det_neg)
  have hev_c1 : (ρ_4 ∘ (C.Ψ ∘ Θ₀)) =ᶠ[nhds y] coordCLM4 1 := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw using (hρz_inv w hw).1
  have hev_c2 : (z_4 ∘ (C.Ψ ∘ Θ₀)) =ᶠ[nhds y] coordCLM4 2 := by
    filter_upwards [hUW_open.mem_nhds hy] with w hw using (hρz_inv w hw).2
  have hp_c1 : ∀ μ : Fin 4, pderiv4 μ (ρ_4 ∘ (C.Ψ ∘ Θ₀)) y = (if μ = 1 then 1 else 0) := by
    intro μ; rw [pderiv4_eq_of_eventuallyEq hev_c1 μ]
    unfold pderiv4; rw [(coordCLM4 1).fderiv]; fin_cases μ <;> simp [coordCLM4, basisVec4]
  have hp_c2 : ∀ μ : Fin 4, pderiv4 μ (z_4 ∘ (C.Ψ ∘ Θ₀)) y = (if μ = 2 then 1 else 0) := by
    intro μ; rw [pderiv4_eq_of_eventuallyEq hev_c2 μ]
    unfold pderiv4; rw [(coordCLM4 2).fderiv]; fin_cases μ <;> simp [coordCLM4, basisVec4]
  obtain ⟨_, hinv_z, _⟩ := localCircular_invGradInner_props4 S A E_col G_tw D_out W_pot C
  obtain ⟨h_orth_z, h_zz_eq, h_sl_eq⟩ := hinv_z z hz_B
  have hz12 : (z 1, z 2) = θ₂ (y 1, y 2) := by
    dsimp only [z, Θ₀]; simp only [mkVec4_one, mkVec4_two]
  rw [hz12] at h_sl_eq
  let c_inv := invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 (θ₂ (y 1, y 2))))
  have hc_pos : 0 < c_inv := hinv_pos y hy
  have hi11 : h_W⁻¹ 1 1 = c_inv := by
    have h1 := invGradInner4_pullback_eq hcomp_d hρ4_d hρ4_d hJu_comp hGz_u
    unfold invGradInner4 at h1
    change ∑ μ : Fin 4, ∑ ν : Fin 4,
        h_W⁻¹ μ ν * pderiv4 μ (ρ_4 ∘ (C.Ψ ∘ Θ₀)) y * pderiv4 ν (ρ_4 ∘ (C.Ψ ∘ Θ₀)) y =
      invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) at h1
    simp only [hp_c1, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h1
    exact h1.trans h_sl_eq
  have hi12 : h_W⁻¹ 1 2 = 0 := by
    have h1 := invGradInner4_pullback_eq hcomp_d hρ4_d hz4_d hJu_comp hGz_u
    unfold invGradInner4 at h1
    change ∑ μ : Fin 4, ∑ ν : Fin 4,
        h_W⁻¹ μ ν * pderiv4 μ (ρ_4 ∘ (C.Ψ ∘ Θ₀)) y * pderiv4 ν (z_4 ∘ (C.Ψ ∘ Θ₀)) y =
      invGradInner4 S₀.g ρ_4 z_4 (C.Ψ z) at h1
    simp only [hp_c1, hp_c2, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h1
    exact h1.trans h_orth_z
  have hi22 : h_W⁻¹ 2 2 = c_inv := by
    have h1 := invGradInner4_pullback_eq hcomp_d hz4_d hz4_d hJu_comp hGz_u
    unfold invGradInner4 at h1
    change ∑ μ : Fin 4, ∑ ν : Fin 4,
        h_W⁻¹ μ ν * pderiv4 μ (z_4 ∘ (C.Ψ ∘ Θ₀)) y * pderiv4 ν (z_4 ∘ (C.Ψ ∘ Θ₀)) y =
      invGradInner4 S₀.g z_4 z_4 (C.Ψ z) at h1
    simp only [hp_c2, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h1
    exact h1.trans (h_zz_eq.trans h_sl_eq)
  obtain ⟨hh11, hh12, hh21, hh22⟩ :=
    block12_entries_of_inv_diag4 h_W_sym h_W_orth h_W_det (ne_of_gt hc_pos) hi11 hi12 hi22
  have h10 : h_W 1 0 = 0 := (show h_W 1 0 = h_W 0 1 from h_W_sym.apply 0 1).trans h_W_orth.1
  have h20 : h_W 2 0 = 0 := (show h_W 2 0 = h_W 0 2 from h_W_sym.apply 0 2).trans h_W_orth.2.1
  have h13 : h_W 1 3 = 0 := (show h_W 1 3 = h_W 3 1 from h_W_sym.apply 3 1).trans h_W_orth.2.2.1
  have h23 : h_W 2 3 = 0 := (show h_W 2 3 = h_W 3 2 from h_W_sym.apply 3 2).trans h_W_orth.2.2.2
  ext i j
  change h_W i j = weylCustomFMetric4 G_tw.M a_KS F_W y i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, weylCustomFMetric4, Matrix.of_apply,
      tab4_zero, tab4_one, tab4_two, tab4_three,
      hh00, hh03, hh30, hh33, hh11, hh12, hh21, hh22,
      h_W_orth.1, h_W_orth.2.1, h_W_orth.2.2.1, h_W_orth.2.2.2, h10, h20, h13, h23] <;>
    rfl
/-- Local constancy of `conformalRatio3` around every off-axis point `q₀ ∈ offAxisQ4 S A` where
`0 < conformalRatio3 S A E_col G_tw D_out W_pot q₀`. -/
lemma conformalRatio_locally_const_on_pos4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out)
    {q₀ : Vec3} (hq₀ : q₀ ∈ offAxisQ4 S A)
    (hpos₀ : 0 < conformalRatio3 S A E_col G_tw D_out W_pot q₀) :
    ∃ V_q : Set Vec3,
      IsOpen V_q ∧ q₀ ∈ V_q ∧
      ∀ q ∈ V_q ∩ offAxisQ4 S A,
        conformalRatio3 S A E_col G_tw D_out W_pot q =
          conformalRatio3 S A E_col G_tw D_out W_pot q₀ := by
  let S₀ := S.toExterior
  let a_KS : ℝ := D_out.ε_z * W_pot.a_W
  have ha_KS : |a_KS| = G_tw.M :=
    (horizon_angular_velocity_eq_extremal4 S A E_col G_tw D_out W_pot).1
  let ρ_4 := weylRho4 S A
  let z_4 := weylZ4 S A E_col G_tw D_out W_pot
  obtain ⟨C⟩ := exists_local_circular_block_chart4 S A hq₀.1 hq₀.2
  let h := pullbackSym2_4 C.Ψ S₀.g
  let ρ_c : ℝ × ℝ → ℝ := fun p =>
    Real.sqrt (orbitAreaInvariant4 (fun _ => basisVec4 0) (fun _ => basisVec4 3) h (slice12 p))
  let z_c : ℝ × ℝ → ℝ := fun p => W_pot.z_Weyl (spatialProj4 (C.Ψ (slice12 p)))
  let q_det : ℝ × ℝ → ℝ := fun p =>
    h (slice12 p) 1 1 * h (slice12 p) 2 2 - (h (slice12 p) 1 2) ^ 2
  obtain ⟨hρc_cd, hzc_cd, _, _, _, _, _, _, hpos_props, _, _, _⟩ :=
    localCircular_slice_ernst_and_cauchy_riemann4 S A E_col G_tw D_out W_pot C 1
  obtain ⟨hcomp_eq, hinv_props, hjac2_eq⟩ :=
    localCircular_invGradInner_props4 S A E_col G_tw D_out W_pot C
  have hmem_ball12 : ∀ {δ : ℝ} {z : Vec4}, z ∈ openBox4 δ →
      (z 1, z 2) ∈ Metric.ball (0 : ℝ × ℝ) δ := by
    intro δ z hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · simp only [Real.dist_eq, Prod.fst_zero, sub_zero]; exact hz 1
    · simp only [Real.dist_eq, Prod.snd_zero, sub_zero]; exact hz 2
  have hΨ_maps_off : ∀ z ∈ openBox4 C.δ, C.Ψ z ∈ offAxisExterior4 S A := by
    intro z hz
    rw [mem_offAxisExterior4_iff]
    refine ⟨C.Ψ_maps hz, fun hZz => ?_⟩
    have hX_pos : 0 < h z 3 3 := C.axial_norm_pos z hz
    have h1 := bilinForm4_pullback_mulVec_eq C.Ψ S₀.g z (basisVec4 3) (basisVec4 3)
    have hl : bilinForm4 (h z) (basisVec4 3) (basisVec4 3) = h z 3 3 := by
      unfold bilinForm4; simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    rw [← hl, h1, C.push_axial z hz, hZz] at hX_pos
    unfold bilinForm4 at hX_pos
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, lt_self_iff_false] at hX_pos
  have hg_off : IsSmoothLorentzianMetric4 S₀.g (offAxisExterior4 S A) :=
    ⟨isOpen_offAxisExterior4 S A,
     fun a b => (S₀.vacuum.smooth a b).mono fun _ hx => S₀.Q_sub_Ω₃ hx.1,
     fun x hx => S₀.vacuum.lorentzian x (S₀.Q_sub_Ω₃ hx.1)⟩
  have hinv_cd_off : ContDiffOn ℝ (⊤ : ℕ∞) (invGradInner4 S₀.g ρ_4 ρ_4) (offAxisExterior4 S A) :=
    contDiffOn_invGradInner4 hg_off (contDiffOn_weylRho4 S A) (contDiffOn_weylRho4 S A)
  have hinv_Ψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z))
      (openBox4 C.δ) := hinv_cd_off.comp C.Ψ_smooth hΨ_maps_off
  -- Positivity at `0`:
  have h0_B : (0 : Vec4) ∈ openBox4 C.δ := zero_mem_openBox4_chart C.δ_pos
  have hinv0_pos : 0 < invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ 0) := by
    rw [C.Ψ_zero]
    unfold conformalRatio3 at hpos₀
    have hρ0_pos : 0 < ρ_4 (spacetimePoint4 0 q₀) := by
      have h1 := (hcomp_eq 0 h0_B).1
      simp only [Function.comp_apply, C.Ψ_zero] at h1
      dsimp only [ρ_4]
      rw [h1]
      exact (hpos_props (0, 0) (Metric.mem_ball_self C.δ_pos)).1
    have hFEK0 : 0 < ekConformalF G_tw.M (ρ_4 (spacetimePoint4 0 q₀)) (W_pot.z_Weyl q₀) :=
      ekConformalF_pos G_tw.M_pos hρ0_pos (W_pot.z_Weyl q₀)
    exact (mul_pos_iff_of_pos_left hFEK0).mp hpos₀
  -- Shrink `openBox4 C.δ` to `openBox4 δ₁` on which `invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) > 0`:
  have hpos_open : IsOpen {z ∈ openBox4 C.δ | 0 < invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z)} :=
    hinv_Ψ_cd.continuousOn.isOpen_inter_preimage (isOpen_openBox4_chart C.δ) isOpen_Ioi
  obtain ⟨r_pos0, hr_pos0, hr_ball_sub⟩ :=
    Metric.isOpen_iff.mp hpos_open 0 ⟨h0_B, hinv0_pos⟩
  let δ₁ : ℝ := min (C.δ / 2) (r_pos0 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith [C.δ_pos]) (by linarith [hr_pos0])
  have hδ₁_le : δ₁ ≤ C.δ := le_trans (min_le_left _ _) (by linarith [C.δ_pos])
  have hB₁_sub : openBox4 δ₁ ⊆ openBox4 C.δ := fun z hz μ => lt_of_lt_of_le (hz μ) hδ₁_le
  have hB₁_inv_pos : ∀ z ∈ openBox4 δ₁, 0 < invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ z) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball (0 : Vec4) r_pos0 := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr_pos0]
      intro μ
      simp only [Real.dist_eq, Pi.zero_apply, sub_zero]
      exact lt_of_lt_of_le (hz μ) (le_trans (min_le_right _ _) (by linarith [hr_pos0]))
    exact (hr_ball_sub hz_ball).2
  -- Local Weyl coordinate map `F_Weyl z := (z 0, ρ_c (z 1, z 2), z_c (z 1, z 2), z 3)` on `openBox4 δ₁`:
  let F_Weyl : Vec4 → Vec4 := fun z => mkVec4 (z 0) (ρ_c (z 1, z 2)) (z_c (z 1, z 2)) (z 3)
  have hρc_cd' : ContDiffOn ℝ (⊤ : ℕ∞) ρ_c (Metric.ball 0 C.δ) := hρc_cd
  have hzc_cd' : ContDiffOn ℝ (⊤ : ℕ∞) z_c (Metric.ball 0 C.δ) := hzc_cd
  have hFW_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_Weyl (openBox4 δ₁) := by
    rw [contDiffOn_pi]; intro μ
    have hp12 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1, z 2)) (openBox4 δ₁) :=
      ((contDiff_coord4 1).prodMk (contDiff_coord4 2)).contDiffOn
    have hm12 : MapsTo (fun z : Vec4 => (z 1, z 2)) (openBox4 δ₁) (Metric.ball 0 C.δ) :=
      fun z hz => hmem_ball12 (hB₁_sub hz)
    fin_cases μ
    · exact contDiffOn_coord4 0 _
    · exact hρc_cd'.comp hp12 hm12
    · exact hzc_cd'.comp hp12 hm12
    · exact contDiffOn_coord4 3 _
  have hFW_unit : ∀ z ∈ openBox4 δ₁, IsUnit (jacobianMat4 F_Weyl z).det := by
    intro z hz
    let p := (z 1, z 2)
    have hp : p ∈ Metric.ball (0 : ℝ × ℝ) C.δ := hmem_ball12 (hB₁_sub hz)
    have hρ_d : DifferentiableAt ℝ ρ_c p :=
      ((hρc_cd'.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hz_d : DifferentiableAt ℝ z_c p :=
      ((hzc_cd'.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).of_le (by simp)).differentiableAt
        one_ne_zero
    obtain ⟨hρ0, hρ1, hρ2, hρ3⟩ := pderiv4_lift12 hρ_d
    obtain ⟨hz0, hz1, hz2, hz3⟩ := pderiv4_lift12 hz_d
    have hFW_c0 : (fun w : Vec4 => F_Weyl w 0) = coordCLM4 0 := rfl
    have hFW_c3 : (fun w : Vec4 => F_Weyl w 3) = coordCLM4 3 := rfl
    have h0_row : ∀ j : Fin 4, jacobianMat4 F_Weyl z 0 j = (if j = 0 then 1 else 0) := by
      intro j; simp only [jacobianMat4, Matrix.of_apply, hFW_c0]; unfold pderiv4
      rw [(coordCLM4 0).fderiv]; fin_cases j <;> simp [coordCLM4, basisVec4]
    have h3_row : ∀ j : Fin 4, jacobianMat4 F_Weyl z 3 j = (if j = 3 then 1 else 0) := by
      intro j; simp only [jacobianMat4, Matrix.of_apply, hFW_c3]; unfold pderiv4
      rw [(coordCLM4 3).fderiv]; fin_cases j <;> simp [coordCLM4, basisVec4]
    have h1_row : jacobianMat4 F_Weyl z 1 0 = 0 ∧
        jacobianMat4 F_Weyl z 1 1 = pderiv2_0 ρ_c p ∧
        jacobianMat4 F_Weyl z 1 2 = pderiv2_1 ρ_c p ∧
        jacobianMat4 F_Weyl z 1 3 = 0 := by
      simp only [jacobianMat4, Matrix.of_apply]; exact ⟨hρ0, hρ1, hρ2, hρ3⟩
    have h2_row : jacobianMat4 F_Weyl z 2 0 = 0 ∧
        jacobianMat4 F_Weyl z 2 1 = pderiv2_0 z_c p ∧
        jacobianMat4 F_Weyl z 2 2 = pderiv2_1 z_c p ∧
        jacobianMat4 F_Weyl z 2 3 = 0 := by
      simp only [jacobianMat4, Matrix.of_apply]; exact ⟨hz0, hz1, hz2, hz3⟩
    have hdet_eq : (jacobianMat4 F_Weyl z).det =
        pderiv2_0 ρ_c p * pderiv2_1 z_c p - pderiv2_1 ρ_c p * pderiv2_0 z_c p := by
      rw [det_fin4_eq4]
      simp only [h0_row, h3_row, h1_row.1, h1_row.2.1, h1_row.2.2.1, h1_row.2.2.2,
        h2_row.1, h2_row.2.1, h2_row.2.2.1, h2_row.2.2.2,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
    rw [isUnit_iff_ne_zero, hdet_eq, hjac2_eq p hp]
    have hε_ne : -(D_out.ε_z * C.ε_jac) ≠ 0 := by
      rcases D_out.ε_z_cases with h1 | h1 <;> rcases C.ε_jac_cases with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    have hsq_ne : Real.sqrt (q_det p) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hpos_props p hp).2.2.1)
    have hinv_sl_pos : 0 < invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 p)) :=
      hB₁_inv_pos _ (slice12_mem_openBox4 hδ₁_pos (hmem_ball12 hz))
    exact mul_ne_zero (mul_ne_zero hε_ne hsq_ne) (ne_of_gt hinv_sl_pos)
  obtain ⟨U', V', G, hU'_open, h0_U', hU'_sub, hV'_open, hFW0_V', hG_cd, _, hG_maps, hGF, hFG⟩ :=
    exists_smooth_local_inverse4 (isOpen_openBox4_chart δ₁) hFW_cd hFW_unit
      (zero_mem_openBox4_chart hδ₁_pos)
  let ρ₀ : ℝ := ρ_c 0
  let z₀ : ℝ := z_c 0
  have hρ₀_pos : 0 < ρ₀ := (hpos_props 0 (Metric.mem_ball_self C.δ_pos)).1
  have hFW0_eq : F_Weyl 0 = mkVec4 0 ρ₀ z₀ 0 := by
    ext μ; fin_cases μ <;> rfl
  rw [hFW0_eq] at hFW0_V'
  let emb₂ : ℝ × ℝ → Vec4 := fun p => mkVec4 0 p.1 p.2 0
  have hemb₂_cd : ContDiff ℝ (⊤ : ℕ∞) emb₂ := by
    rw [contDiff_pi]; intro μ; fin_cases μ
    · exact contDiff_const
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
  obtain ⟨r_V, hr_V_pos, hr_V_sub⟩ :=
    Metric.isOpen_iff.mp (hV'_open.preimage hemb₂_cd.continuous) (ρ₀, z₀) hFW0_V'
  let ε_W : ℝ := min (ρ₀ / 2) (r_V / 2)
  have hε_W_pos : 0 < ε_W := lt_min (by linarith) (by linarith)
  let B₂ : Set (ℝ × ℝ) := Metric.ball (ρ₀, z₀) ε_W
  have hB₂_open : IsOpen B₂ := Metric.isOpen_ball
  have hB₂_half : B₂ ⊆ weylHalfPlane := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    have h1 : |p.1 - ρ₀| < ρ₀ / 2 :=
      lt_of_lt_of_le (by simpa only [Real.dist_eq] using hp.1) (min_le_left _ _)
    change 0 < p.1
    linarith [(abs_lt.mp h1).1]
  have hemb₂_maps : MapsTo emb₂ B₂ V' := by
    intro p hp
    apply hr_V_sub
    rw [Metric.mem_ball] at hp ⊢
    exact lt_of_lt_of_le hp (le_trans (min_le_right _ _) (by linarith))
  let θ₂ : ℝ × ℝ → ℝ × ℝ := fun p => ((G (emb₂ p)) 1, (G (emb₂ p)) 2)
  have hθ₂_cd : ContDiffOn ℝ (⊤ : ℕ∞) θ₂ B₂ := by
    have hG_emb : ContDiffOn ℝ (⊤ : ℕ∞) (G ∘ emb₂) B₂ :=
      hG_cd.comp hemb₂_cd.contDiffOn hemb₂_maps
    exact ((contDiff_coord4 1).comp_contDiffOn hG_emb).prodMk
      ((contDiff_coord4 2).comp_contDiffOn hG_emb)
  have hθ₂_box : ∀ p ∈ B₂, |(θ₂ p).1| < δ₁ ∧ |(θ₂ p).2| < δ₁ := by
    intro p hp
    have hG_B₁ : G (emb₂ p) ∈ openBox4 δ₁ := hU'_sub (hG_maps (hemb₂_maps hp))
    exact ⟨hG_B₁ 1, hG_B₁ 2⟩
  have hθ₂_sl_B₁ : ∀ p ∈ B₂, slice12 (θ₂ p) ∈ openBox4 δ₁ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hθ₂_box p hp
    apply slice12_mem_openBox4 hδ₁_pos
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [Real.dist_eq, Prod.fst_zero, sub_zero] using h1,
           by simpa only [Real.dist_eq, Prod.snd_zero, sub_zero] using h2⟩
  have hθ₂_inv_ρz : ∀ p ∈ B₂, ρ_c (θ₂ p) = p.1 ∧ z_c (θ₂ p) = p.2 := by
    intro p hp
    have h1 := hFG (emb₂ p) (hemb₂_maps hp)
    exact ⟨by simpa only [F_Weyl, emb₂, mkVec4_one] using congr_fun h1 1,
           by simpa only [F_Weyl, emb₂, mkVec4_two] using congr_fun h1 2⟩
  let U_W : Set Vec4 :=
    {y : Vec4 | |y 0| < δ₁} ∩ ({y : Vec4 | (y 1, y 2) ∈ B₂} ∩ {y : Vec4 | |y 3| < δ₁})
  have hUW_open : IsOpen U_W :=
    (isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 0))).inter
      ((hB₂_open.preimage ((continuous_apply 1).prodMk (continuous_apply 2))).inter
        (isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 3))))
  have hUW_half : U_W ⊆ weylHalfSpace4 := fun y hy => hB₂_half hy.2.1
  let Θ₀ : Vec4 → Vec4 := fun y => mkVec4 (y 0) (θ₂ (y 1, y 2)).1 (θ₂ (y 1, y 2)).2 (y 3)
  have hΘ₀_cd : ContDiffOn ℝ (⊤ : ℕ∞) Θ₀ U_W := by
    rw [contDiffOn_pi]; intro μ
    have hp12 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => (y 1, y 2)) U_W :=
      ((contDiff_coord4 1).prodMk (contDiff_coord4 2)).contDiffOn
    have hθ_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => θ₂ (y 1, y 2)) U_W :=
      hθ₂_cd.comp hp12 fun _ hy => hy.2.1
    fin_cases μ
    · exact contDiffOn_coord4 0 _
    · exact contDiff_fst.comp_contDiffOn hθ_comp
    · exact contDiff_snd.comp_contDiffOn hθ_comp
    · exact contDiffOn_coord4 3 _
  have hΘ₀_maps_B₁ : MapsTo Θ₀ U_W (openBox4 δ₁) := by
    intro y hy μ
    obtain ⟨h1, h2⟩ := hθ₂_box (y 1, y 2) hy.2.1
    fin_cases μ <;> dsimp only [Θ₀] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [mkVec4_zero]; exact hy.1
    · rw [mkVec4_one]; exact h1
    · rw [mkVec4_two]; exact h2
    · rw [mkVec4_three]; exact hy.2.2
  have hFW_Θ₀ : ∀ y ∈ U_W, F_Weyl (Θ₀ y) = y := by
    intro y hy
    obtain ⟨hρ_p, hz_p⟩ := hθ₂_inv_ρz (y 1, y 2) hy.2.1
    ext μ; fin_cases μ
    · rfl
    · simp only [F_Weyl, Θ₀, mkVec4_one, mkVec4_two]; exact hρ_p
    · simp only [F_Weyl, Θ₀, mkVec4_one, mkVec4_two]; exact hz_p
    · rfl
  have hΘ₀_unit : ∀ y ∈ U_W, IsUnit (jacobianMat4 Θ₀ y).det := by
    intro y hy
    have hΘ_d : DifferentiableAt ℝ Θ₀ y :=
      ((hΘ₀_cd.contDiffAt (hUW_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    have hFW_d : DifferentiableAt ℝ F_Weyl (Θ₀ y) :=
      ((hFW_cd.contDiffAt ((isOpen_openBox4_chart δ₁).mem_nhds (hΘ₀_maps_B₁ hy))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hev : (F_Weyl ∘ Θ₀) =ᶠ[nhds y] id := by
      filter_upwards [hUW_open.mem_nhds hy] with w hw using hFW_Θ₀ w hw
    have hJ_id : jacobianMat4 (F_Weyl ∘ Θ₀) y = 1 := by
      ext i j; simp only [jacobianMat4, Matrix.of_apply, Matrix.one_apply]
      have hev_i : (fun z => (F_Weyl ∘ Θ₀) z i) =ᶠ[nhds y] coordCLM4 i :=
        hev.fun_comp (coordCLM4 i)
      rw [pderiv4_eq_of_eventuallyEq hev_i j]
      unfold pderiv4; rw [(coordCLM4 i).fderiv]; fin_cases i <;> fin_cases j <;>
        simp [coordCLM4, basisVec4]
    have hdet1 : (jacobianMat4 F_Weyl (Θ₀ y)).det * (jacobianMat4 Θ₀ y).det = 1 := by
      rw [← Matrix.det_mul, ← jacobianMat4_comp hFW_d hΘ_d, hJ_id, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [hdet1]; exact one_ne_zero))
  have hρz_Θ₀ : ∀ y ∈ U_W,
      ρ_4 (C.Ψ (Θ₀ y)) = y 1 ∧ z_4 (C.Ψ (Θ₀ y)) = y 2 := by
    intro y hy
    obtain ⟨hc1, hc2⟩ := hcomp_eq (Θ₀ y) (hB₁_sub (hΘ₀_maps_B₁ hy))
    obtain ⟨hρ_p, hz_p⟩ := hθ₂_inv_ρz (y 1, y 2) hy.2.1
    simp only [Function.comp_apply, Θ₀, mkVec4_one, mkVec4_two] at hc1 hc2
    exact ⟨hc1.trans hρ_p, hc2.trans hz_p⟩
  let F_W : ℝ × ℝ → ℝ := fun p => 1 / invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 (θ₂ p)))
  have hFW_pos : ∀ p ∈ B₂, 0 < F_W p := fun p hp =>
    div_pos zero_lt_one (hB₁_inv_pos _ (hθ₂_sl_B₁ p hp))
  have hFW_2_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_W B₂ := by
    have hsl_θ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => slice12 (θ₂ p)) B₂ :=
      contDiff_slice12.comp_contDiffOn hθ₂_cd
    have hden_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p => invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 (θ₂ p)))) B₂ :=
      hinv_Ψ_cd.comp hsl_θ fun p hp => hB₁_sub (hθ₂_sl_B₁ p hp)
    exact (contDiffOn_const (c := (1 : ℝ))).div hden_cd fun p hp =>
      ne_of_gt (hB₁_inv_pos _ (hθ₂_sl_B₁ p hp))
  have hpb_eq := pullback_localWeylChart_eq_weylCustomFMetric4 S A E_col G_tw D_out W_pot C
    hUW_open hUW_half
    (fun y hy => ((hθ₂_cd.contDiffAt (hB₂_open.mem_nhds hy.2.1)).of_le (by simp)).differentiableAt
      one_ne_zero)
    (fun y hy => hB₁_sub (hΘ₀_maps_B₁ hy))
    hΘ₀_unit hρz_Θ₀ (fun y hy => hB₁_inv_pos _ (hθ₂_sl_B₁ _ hy.2.1))
  -- Vacuum pullback on `U_W`:
  have hΨΘ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (C.Ψ ∘ Θ₀) U_W :=
    C.Ψ_smooth.comp hΘ₀_cd fun y hy => hB₁_sub (hΘ₀_maps_B₁ hy)
  have hΨΘ_maps : MapsTo (C.Ψ ∘ Θ₀) U_W (stationaryCylinder4 S₀.Ω₃) :=
    fun y hy => S₀.Q_sub_Ω₃ (C.Ψ_maps (hB₁_sub (hΘ₀_maps_B₁ hy)))
  have hΨΘ_unit : ∀ y ∈ U_W, IsUnit (jacobianMat4 (C.Ψ ∘ Θ₀) y).det := by
    intro y hy
    have hΘ_d : DifferentiableAt ℝ Θ₀ y :=
      ((hΘ₀_cd.contDiffAt (hUW_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    have hΨ_d : DifferentiableAt ℝ C.Ψ (Θ₀ y) :=
      ((C.Ψ_smooth.contDiffAt ((isOpen_openBox4_chart C.δ).mem_nhds
        (hB₁_sub (hΘ₀_maps_B₁ hy)))).of_le (by simp)).differentiableAt one_ne_zero
    rw [jacobianMat4_comp hΨ_d hΘ_d, Matrix.det_mul]
    exact (C.jac_unit _ (hB₁_sub (hΘ₀_maps_B₁ hy))).mul (hΘ₀_unit y hy)
  have hvac_pb : SatisfiesEinsteinVacuum4 (pullbackSym2_4 (C.Ψ ∘ Θ₀) S₀.g) U_W :=
    satisfiesEinsteinVacuum4_pullback_immersion4 hUW_open
      (isOpen_stationaryCylinder4 S₀.isOpen_Ω₃) hΨΘ_maps hΨΘ_cd hΨΘ_unit S₀.vacuum
  have hric_FW : ∀ y ∈ U_W, ∀ μ ν : Fin 4,
      ricci4 (weylCustomFMetric4 G_tw.M a_KS F_W) y μ ν = 0 := by
    intro y hy μ ν
    rw [← ricci4_congr_open4 hUW_open hpb_eq hy μ ν]
    exact hvac_pb.ricci_zero y hy μ ν
  have hvac_EK := satisfiesEinsteinVacuum4_ekWeylMetric4 G_tw.M_pos ha_KS
  -- Deduce `F_EK / F_W` is constant on `B₂`:
  let F_EK : ℝ × ℝ → ℝ := fun p => ekConformalF G_tw.M p.1 p.2
  have hFEK_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_EK B₂ := (contDiffOn_ekConformalF G_tw.M_pos).mono hB₂_half
  let Ratio₂ : ℝ × ℝ → ℝ := fun p => F_EK p / F_W p
  have hRatio_diff : DifferentiableOn ℝ Ratio₂ B₂ :=
    ((hFEK_cd.div hFW_2_cd fun p hp => ne_of_gt (hFW_pos p hp)).of_le
      (by simp)).differentiableOn one_ne_zero
  have hRatio_fderiv0 : ∀ p ∈ B₂, fderivWithin ℝ Ratio₂ B₂ p = 0 := by
    intro p hp
    rw [fderivWithin_eq_fderiv (hB₂_open.uniqueDiffWithinAt hp)
      (hRatio_diff.differentiableAt (hB₂_open.mem_nhds hp))]
    let y : Vec4 := mkVec4 0 p.1 p.2 0
    have hy_UW : y ∈ U_W := ⟨by simp [y, hδ₁_pos], hp, by simp [y, hδ₁_pos]⟩
    have hy_half : y ∈ weylHalfSpace4 := hUW_half hy_UW
    have hρp_ne : y 1 ≠ 0 := ne_of_gt hy_half
    have htwo_ρ_ne : 2 * y 1 ≠ 0 := mul_ne_zero two_ne_zero hρp_ne
    obtain ⟨hdiff_11_22, hdiff_12⟩ :=
      weylCustomF_ricci_diff4 G_tw.M_pos a_KS hB₂_open hB₂_half hFW_2_cd hFW_pos (y := y) hp
    dsimp only [] at hdiff_11_22 hdiff_12
    rw [hric_FW y hy_UW 1 1, hric_FW y hy_UW 2 2,
        hvac_EK.ricci_zero y hy_half 1 1, hvac_EK.ricci_zero y hy_half 2 2] at hdiff_11_22
    rw [hric_FW y hy_UW 1 2, hvac_EK.ricci_zero y hy_half 1 2] at hdiff_12
    simp only [sub_zero] at hdiff_11_22 hdiff_12
    have hy12 : (y 1, y 2) = p := by rcases p with ⟨p1, p2⟩; rfl
    rw [hy12] at hdiff_11_22 hdiff_12
    have hlog0 : pderiv2_0 F_W p / F_W p - pderiv2_0 F_EK p / F_EK p = 0 :=
      (mul_eq_zero.mp hdiff_11_22.symm).resolve_left (one_div_ne_zero hρp_ne)
    have hlog1 : pderiv2_1 F_W p / F_W p - pderiv2_1 F_EK p / F_EK p = 0 :=
      (mul_eq_zero.mp hdiff_12.symm).resolve_left (one_div_ne_zero htwo_ρ_ne)
    have hFEK_d : DifferentiableAt ℝ F_EK p :=
      ((hFEK_cd.contDiffAt (hB₂_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hFW_d : DifferentiableAt ℝ F_W p :=
      ((hFW_2_cd.contDiffAt (hB₂_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hFW_ne : F_W p ≠ 0 := ne_of_gt (hFW_pos p hp)
    have hFEK_ne : F_EK p ≠ 0 := ne_of_gt (ekConformalF_pos G_tw.M_pos (hB₂_half hp) p.2)
    have hRatio_dir : ∀ w : ℝ × ℝ,
        fderiv ℝ Ratio₂ p w =
          (fderiv ℝ F_EK p w * F_W p - F_EK p * fderiv ℝ F_W p w) / (F_W p) ^ 2 := by
      intro w
      let γ : ℝ → ℝ × ℝ := fun t => p + t • w
      have hγ0 : γ 0 = p := by simp [γ]
      have hd_γ : HasDerivAt γ w 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
        simp only [one_smul] at h1
        exact h1
      have hR_d : DifferentiableAt ℝ Ratio₂ p :=
        hRatio_diff.differentiableAt (hB₂_open.mem_nhds hp)
      have hd_R : HasDerivAt (fun t => Ratio₂ (γ t)) (fderiv ℝ Ratio₂ p w) 0 := by
        have h1 : HasFDerivAt Ratio₂ (fderiv ℝ Ratio₂ p) (γ 0) := hγ0 ▸ hR_d.hasFDerivAt
        exact h1.comp_hasDerivAt 0 hd_γ
      have hd_EK : HasDerivAt (fun t => F_EK (γ t)) (fderiv ℝ F_EK p w) 0 := by
        have h1 : HasFDerivAt F_EK (fderiv ℝ F_EK p) (γ 0) := hγ0 ▸ hFEK_d.hasFDerivAt
        exact h1.comp_hasDerivAt 0 hd_γ
      have hd_FW : HasDerivAt (fun t => F_W (γ t)) (fderiv ℝ F_W p w) 0 := by
        have h1 : HasFDerivAt F_W (fderiv ℝ F_W p) (γ 0) := hγ0 ▸ hFW_d.hasFDerivAt
        exact h1.comp_hasDerivAt 0 hd_γ
      have hd_div := hd_EK.div hd_FW (by rw [hγ0]; exact hFW_ne)
      rw [hγ0] at hd_div
      exact hd_R.unique hd_div
    have hp0_R : fderiv ℝ Ratio₂ p (1, 0) = 0 := by
      rw [hRatio_dir (1, 0)]
      change (pderiv2_0 F_EK p * F_W p - F_EK p * pderiv2_0 F_W p) / (F_W p) ^ 2 = 0
      field_simp [hFW_ne, hFEK_ne] at hlog0 ⊢
      linarith [hlog0]
    have hp1_R : fderiv ℝ Ratio₂ p (0, 1) = 0 := by
      rw [hRatio_dir (0, 1)]
      change (pderiv2_1 F_EK p * F_W p - F_EK p * pderiv2_1 F_W p) / (F_W p) ^ 2 = 0
      field_simp [hFW_ne, hFEK_ne] at hlog1 ⊢
      linarith [hlog1]
    apply ContinuousLinearMap.ext
    intro w
    have huv : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
      rcases w with ⟨u, v⟩; ext <;> simp
    rw [huv, map_add, map_smul, map_smul, hp0_R, hp1_R]
    simp
  have hRatio_const : ∀ p ∈ B₂, Ratio₂ p = Ratio₂ (ρ₀, z₀) := fun p hp =>
    (convex_ball (ρ₀, z₀) ε_W).is_const_of_fderivWithin_eq_zero hRatio_diff hRatio_fderiv0
      hp (Metric.mem_ball_self hε_W_pos)
  -- Pull back constancy to an open 3D neighborhood `V_q` of `q₀`:
  have hsl0_in : (0 : ℝ × ℝ) ∈ {q2 ∈ Metric.ball (0 : ℝ × ℝ) C.δ |
      slice12 q2 ∈ U' ∧ (ρ_c q2, z_c q2) ∈ B₂} :=
    ⟨Metric.mem_ball_self C.δ_pos, by rw [slice12_zero]; exact h0_U',
     Metric.mem_ball_self hε_W_pos⟩
  have hsl_open : IsOpen {q2 ∈ Metric.ball (0 : ℝ × ℝ) C.δ |
      slice12 q2 ∈ U' ∧ (ρ_c q2, z_c q2) ∈ B₂} := by
    have h1 : IsOpen (slice12 ⁻¹' U') := hU'_open.preimage contDiff_slice12.continuous
    have h2 : IsOpen {q2 ∈ Metric.ball (0 : ℝ × ℝ) C.δ | (ρ_c q2, z_c q2) ∈ B₂} :=
      (hρc_cd'.continuousOn.prodMk hzc_cd'.continuousOn).isOpen_inter_preimage
        Metric.isOpen_ball hB₂_open
    have heq : {q2 ∈ Metric.ball (0 : ℝ × ℝ) C.δ | slice12 q2 ∈ U' ∧ (ρ_c q2, z_c q2) ∈ B₂} =
        {q2 ∈ Metric.ball (0 : ℝ × ℝ) C.δ | (ρ_c q2, z_c q2) ∈ B₂} ∩ slice12 ⁻¹' U' := by
      ext q2
      exact ⟨fun ⟨ha, hb, hc⟩ => ⟨⟨ha, hc⟩, hb⟩, fun ⟨⟨ha, hc⟩, hb⟩ => ⟨ha, hb, hc⟩⟩
    rw [heq]; exact h2.inter h1
  obtain ⟨r_sl, hr_sl_pos, hr_sl_sub⟩ := Metric.isOpen_iff.mp hsl_open 0 hsl0_in
  let r_b : ℝ := min δ₁ (r_sl / 2)
  have hr_b_pos : 0 < r_b := lt_min hδ₁_pos (by linarith)
  have hr_b_le_C : r_b ≤ C.δ := le_trans (min_le_left _ _) hδ₁_le
  have hrb_sub_C : openBox4 r_b ⊆ openBox4 C.δ := fun z hz μ => lt_of_lt_of_le (hz μ) hr_b_le_C
  obtain ⟨U'_Ψ, V'_Ψ, G_Ψ, _, _, hU'Ψ_sub, hV'Ψ_open, hx₀_V'Ψ, _, _, hGΨ_maps, _, hFG_Ψ⟩ :=
    exists_smooth_local_inverse4 (isOpen_openBox4_chart r_b) (C.Ψ_smooth.mono hrb_sub_C)
      (fun z hz => C.jac_unit z (hrb_sub_C hz)) (zero_mem_openBox4_chart hr_b_pos)
  rw [C.Ψ_zero] at hx₀_V'Ψ
  let V_q : Set Vec3 := (spacetimePoint4 0) ⁻¹' V'_Ψ
  have hVq_open : IsOpen V_q := hV'Ψ_open.preimage contDiff_spacetimePoint4_zero.continuous
  have hq₀_Vq : q₀ ∈ V_q := hx₀_V'Ψ
  have hRatio_slice : ∀ q2 ∈ Metric.ball (0 : ℝ × ℝ) r_b,
      Ratio₂ (ρ_c q2, z_c q2) =
        ekConformalF G_tw.M (ρ_c q2) (z_c q2) *
          invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 q2)) := by
    intro q2 hq2
    have hq2_rsl : q2 ∈ Metric.ball (0 : ℝ × ℝ) r_sl :=
      Metric.ball_subset_ball (le_trans (min_le_right _ _) (by linarith)) hq2
    obtain ⟨_, hsl_U', _⟩ := hr_sl_sub hq2_rsl
    have hθ_id : θ₂ (ρ_c q2, z_c q2) = q2 := by
      have hFW_sl : F_Weyl (slice12 q2) = emb₂ (ρ_c q2, z_c q2) := by
        ext μ; fin_cases μ <;> rfl
      have hG_sl : G (emb₂ (ρ_c q2, z_c q2)) = slice12 q2 := by
        rw [← hFW_sl]; exact hGF (slice12 q2) hsl_U'
      dsimp only [θ₂]; rw [hG_sl]; rcases q2 with ⟨a, b⟩; rfl
    dsimp only [Ratio₂, F_EK, F_W]
    rw [hθ_id, div_div_eq_mul_div, div_one]
  have hRatio_0 : Ratio₂ (ρ₀, z₀) = conformalRatio3 S A E_col G_tw D_out W_pot q₀ := by
    have h0_rb : (0 : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) r_b := Metric.mem_ball_self hr_b_pos
    change Ratio₂ (ρ_c 0, z_c 0) = _
    rw [hRatio_slice 0 h0_rb]
    have h0_eq : C.Ψ (slice12 0) = spacetimePoint4 0 q₀ := by rw [slice12_zero, C.Ψ_zero]
    obtain ⟨hc1_0, hc2_0⟩ := hcomp_eq 0 h0_B
    simp only [Function.comp_apply, C.Ψ_zero] at hc1_0 hc2_0
    have hc1_0' : ρ_4 (spacetimePoint4 0 q₀) = ρ_c 0 := hc1_0
    unfold conformalRatio3
    dsimp only [z_c]
    rw [h0_eq, spatialProj4_spacetimePoint4]
    dsimp only [ρ_4, S₀] at hc1_0' ⊢
    rw [hc1_0']
  refine ⟨V_q, hVq_open, hq₀_Vq, fun q ⟨hq_Vq, _⟩ => ?_⟩
  let z := G_Ψ (spacetimePoint4 0 q)
  have hz_rb : z ∈ openBox4 r_b := hU'Ψ_sub (hGΨ_maps hq_Vq)
  have hz_C : z ∈ openBox4 C.δ := hrb_sub_C hz_rb
  have hΨz : C.Ψ z = spacetimePoint4 0 q := hFG_Ψ _ hq_Vq
  let q2 := (z 1, z 2)
  have hq2_rb : q2 ∈ Metric.ball (0 : ℝ × ℝ) r_b := hmem_ball12 hz_rb
  have hq2_rsl : q2 ∈ Metric.ball (0 : ℝ × ℝ) r_sl :=
    Metric.ball_subset_ball (le_trans (min_le_right _ _) (by linarith)) hq2_rb
  have hp_B₂ : (ρ_c q2, z_c q2) ∈ B₂ := (hr_sl_sub hq2_rsl).2.2
  obtain ⟨hc1_z, hc2_z⟩ := hcomp_eq z hz_C
  have hinv_z := (hinv_props z hz_C).2.2
  simp only [Function.comp_apply, hΨz] at hc1_z hc2_z
  rw [hΨz] at hinv_z
  have hc1_z' : ρ_4 (spacetimePoint4 0 q) = ρ_c q2 := hc1_z
  have hinv_z' : invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 q) =
      invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 q2)) := hinv_z
  have hzb_eq : W_pot.z_Weyl q = z_c q2 := by
    have h1 : z_4 (spacetimePoint4 0 q) = W_pot.z_Weyl q := by
      unfold z_4 weylZ4; rw [spatialProj4_spacetimePoint4]
    exact h1.symm.trans hc2_z
  calc conformalRatio3 S A E_col G_tw D_out W_pot q
      = ekConformalF G_tw.M (ρ_4 (spacetimePoint4 0 q)) (W_pot.z_Weyl q) *
          invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 q) := rfl
    _ = ekConformalF G_tw.M (ρ_c q2) (z_c q2) *
          invGradInner4 S₀.g ρ_4 ρ_4 (C.Ψ (slice12 q2)) := by
          rw [hc1_z', hzb_eq, hinv_z']
    _ = Ratio₂ (ρ_c q2, z_c q2) := (hRatio_slice q2 hq2_rb).symm
    _ = Ratio₂ (ρ₀, z₀) := hRatio_const _ hp_B₂
    _ = conformalRatio3 S A E_col G_tw D_out W_pot q₀ := hRatio_0
/-! ### 4d. Symmetry-axis calibration (`Φ_conf → 1`) & global conformal determination (`Φ_conf ≡ 1`) -/

private lemma ekXFactorW_zero_one_eq_ekConformalF {M : ℝ} (hM : 0 < M) :
    ekXFactorW M 0 1 = ekConformalF M 0 1 := by
  unfold ekXFactorW ekConformalF ekSig2W ekPolarSig2 ekWeylRW ekWeylR0
  have hr1 : Real.sqrt (0 + (1 : ℝ) ^ 2) = 1 := by norm_num
  have hr1' : Real.sqrt ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = 1 := by norm_num
  dsimp only []
  rw [hr1, hr1']
  have hden_pos : 0 < (1 : ℝ) ^ 2 * (M + 1) ^ 2 + M ^ 2 * 1 ^ 2 := by positivity
  have hden_ne : (1 : ℝ) ^ 2 * (M + 1) ^ 2 + M ^ 2 * 1 ^ 2 ≠ 0 := ne_of_gt hden_pos
  field_simp [hden_ne]
  ring

private lemma invGradInner4_sqrt_eq
    {Ω : Set Vec4} (hΩ : IsOpen Ω) (g : Sym2Field4) {W_fn : Vec4 → ℝ}
    (hW_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_fn Ω)
    {x : Vec4} (hx : x ∈ Ω) (hW_pos : 0 < W_fn x) :
    invGradInner4 g (fun y => Real.sqrt (W_fn y)) (fun y => Real.sqrt (W_fn y)) x =
      invGradInner4 g W_fn W_fn x / (4 * W_fn x) := by
  have hWx_d : DifferentiableAt ℝ W_fn x :=
    ((hW_cd.contDiffAt (hΩ.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hsq_ne : Real.sqrt (W_fn x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hW_pos)
  have hW_ne : W_fn x ≠ 0 := ne_of_gt hW_pos
  have hsq_sq : (Real.sqrt (W_fn x)) ^ 2 = W_fn x := Real.sq_sqrt (le_of_lt hW_pos)
  have hp_sq : ∀ μ : Fin 4,
      pderiv4 μ (fun y => Real.sqrt (W_fn y)) x =
        pderiv4 μ W_fn x / (2 * Real.sqrt (W_fn x)) := by
    intro μ
    have hhd : HasFDerivAt (fun y => Real.sqrt (W_fn y))
        (((1 / (2 * Real.sqrt (W_fn x))) : ℝ) • fderiv ℝ W_fn x) x :=
      (Real.hasDerivAt_sqrt hW_ne).comp_hasFDerivAt x hWx_d.hasFDerivAt
    unfold pderiv4
    rw [hhd.fderiv, _root_.smul_apply, smul_eq_mul]
    ring
  unfold invGradInner4
  simp only [hp_sq]
  have hdiv_sum :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (g x)⁻¹ μ ν * (pderiv4 μ W_fn x / (2 * Real.sqrt (W_fn x))) *
          (pderiv4 ν W_fn x / (2 * Real.sqrt (W_fn x)))) =
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (g x)⁻¹ μ ν * pderiv4 μ W_fn x * pderiv4 ν W_fn x) /
        (4 * (Real.sqrt (W_fn x)) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ν _ => ?_
    field_simp [hsq_ne]; ring
  rw [hdiv_sum, hsq_sq]

/-- Along a transverse Bochner ray `s ↦ q_ray s` (`s → 0⁺`) from the positive symmetry-axis point
`q_ax ∈ W_pot.Γ_plus` where `W_pot.z_Weyl q_ax = 1`, `q_ray s ∈ offAxisQ4 S A` for small `s > 0`
and `conformalRatio3 S A E_col G_tw D_out W_pot (q_ray s) → 1`. -/
lemma conformalRatio_tendsto_one_at_axis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ∃ (δ₀ : ℝ) (q_ray : ℝ → Vec3),
      0 < δ₀ ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) δ₀, q_ray s ∈ offAxisQ4 S A) ∧
      Tendsto (fun s : ℝ => conformalRatio3 S A E_col G_tw D_out W_pot (q_ray s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let S₀ := S.toExterior
  let ρ_4 := weylRho4 S A
  obtain ⟨q_ax, hq_ax_Γ, hz_ax_1⟩ :=
    W_pot.bijOn_Γ_plus.surjOn (by simp : (1 : ℝ) ∈ Set.Ioi (0 : ℝ))
  have hq_ax_props : q_ax ∈ S₀.Q ∧ A.Z (spacetimePoint4 0 q_ax) = 0 ∧ 0 < W_pot.z_Weyl q_ax := by
    rwa [W_pot.Γ_plus_def] at hq_ax_Γ
  obtain ⟨hq_ax_Q, hZ_ax, _⟩ := hq_ax_props
  have hQ_sub_Wext : S₀.Q ⊆ E_col.W_ext := fun q hq => E_col.W_ext_eq ▸ Or.inr hq
  have hq_ax_Wext : q_ax ∈ E_col.W_ext := hQ_sub_Wext hq_ax_Q
  have hZext_ax : E_col.Z_ext (spacetimePoint4 0 q_ax) = 0 :=
    (E_col.agrees_Z_on_Q _
      ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q_ax).mpr hq_ax_Q)).trans hZ_ax
  obtain ⟨C_ax, _⟩ := (exists_stationary_rot23_bochner_chart4 S A E_col
    hq_ax_Wext hZext_ax S₀.isOpen_Q hQ_sub_Wext hq_ax_Q).2
  -- Shrink `rot23Box4 C_ax.δ` to `rot23Box4 δ₀` mapped into `S₀.exteriorDomain`:
  have h0_preQ : (0 : Vec4) ∈ {z ∈ rot23Box4 C_ax.δ | C_ax.Φ_chart z ∈ S₀.exteriorDomain} := by
    refine ⟨zero_mem_rot23Box4 C_ax.δ_pos, ?_⟩
    rw [C_ax.Φ_chart_zero]
    exact (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q_ax).mpr hq_ax_Q
  have hpreQ_open : IsOpen {z ∈ rot23Box4 C_ax.δ | C_ax.Φ_chart z ∈ S₀.exteriorDomain} :=
    C_ax.Φ_chart_smooth.continuousOn.isOpen_inter_preimage (isOpen_rot23Box4 C_ax.δ)
      (isOpen_stationaryCylinder4 S₀.isOpen_Q)
  obtain ⟨r_Q, hr_Q_pos, hr_Q_sub⟩ := Metric.isOpen_iff.mp hpreQ_open 0 h0_preQ
  let δ₀ : ℝ := min (C_ax.δ / 2) (r_Q / 3)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith [C_ax.δ_pos]) (by linarith [hr_Q_pos])
  have hδ₀_le : δ₀ ≤ C_ax.δ := le_trans (min_le_left _ _) (by linarith [C_ax.δ_pos])
  have hB₀_sub : rot23Box4 δ₀ ⊆ rot23Box4 C_ax.δ := by
    intro z ⟨h0, h1, h23⟩
    exact ⟨lt_of_lt_of_le h0 hδ₀_le, lt_of_lt_of_le h1 hδ₀_le,
      lt_of_lt_of_le h23 (pow_le_pow_left₀ (le_of_lt hδ₀_pos) hδ₀_le 2)⟩
  have hΦ_maps_E : MapsTo C_ax.Φ_chart (rot23Box4 δ₀) S₀.exteriorDomain := by
    intro z ⟨h0, h1, h23⟩
    have hδ₀_lt : δ₀ < r_Q := lt_of_le_of_lt (min_le_right _ _) (by linarith [hr_Q_pos])
    have hz_ball : z ∈ Metric.ball (0 : Vec4) r_Q := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr_Q_pos]
      intro μ; simp only [Real.dist_eq, Pi.zero_apply, sub_zero]
      fin_cases μ
      · exact lt_trans h0 hδ₀_lt
      · exact lt_trans h1 hδ₀_lt
      · have h2 : |z 2| ^ 2 ≤ (z 2) ^ 2 + (z 3) ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (z 3)]
        exact lt_trans (lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ₀_pos) (lt_of_le_of_lt h2 h23)) hδ₀_lt
      · have h3 : |z 3| ^ 2 ≤ (z 2) ^ 2 + (z 3) ^ 2 := by rw [sq_abs]; linarith [sq_nonneg (z 2)]
        exact lt_trans (lt_of_pow_lt_pow_left₀ 2 (le_of_lt hδ₀_pos) (lt_of_le_of_lt h3 h23)) hδ₀_lt
    exact (hr_Q_sub hz_ball).2
  -- Pullback metric `h` on `rot23Box4 C_ax.δ` and `(h 0)⁻¹` row/col 2 at `0`:
  let Uext := stationaryCylinder4 E_col.W_ext
  have hUext_open : IsOpen Uext := isOpen_stationaryCylinder4 E_col.W_ext_open
  have hUext_sub_Ω : Uext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hg_ext : IsSmoothLorentzianMetric4 S₀.g Uext :=
    ⟨hUext_open, fun a b => (S₀.vacuum.smooth a b).mono hUext_sub_Ω,
     fun x hx => S₀.vacuum.lorentzian x (hUext_sub_Ω hx)⟩
  let h : Sym2Field4 := pullbackSym2_4 C_ax.Φ_chart S₀.g
  have hh_lor : IsSmoothLorentzianMetric4 h (rot23Box4 C_ax.δ) :=
    isSmoothLorentzianMetric4_pullback_on (isOpen_rot23Box4 C_ax.δ) hg_ext
      C_ax.Φ_chart_smooth C_ax.Φ_chart_maps C_ax.jac_unit
  have hh_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 C_ax.δ, pullbackSym2_4 (rot23Map4 θ) h z = h z := by
    intro θ z hz
    have hrot_C : rot23Map4 θ z ∈ rot23Box4 C_ax.δ := rot23Map4_mem_rot23Box4 θ hz
    have hpb_Φext : ∀ x ∈ Uext, pullbackSym2_4 (E_col.Φ_ext θ) S₀.g x = S₀.g x :=
      (spatial_flow_pullbackMetric3_and_jac_bound S₀ E_col.W_ext_open E_col.W_ext_sub_Ω₃
        E_col.periodic_flow.toIsPeriodicKillingFlow4).2.2.2.2.1 θ
    have hd_rot : DifferentiableAt ℝ (rot23Map4 θ) z :=
      ((contDiff_rot23Map4 θ).contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
    have hd_Φ_rot : DifferentiableAt ℝ C_ax.Φ_chart (rot23Map4 θ z) :=
      ((C_ax.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C_ax.δ).mem_nhds hrot_C)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_Φ_z : DifferentiableAt ℝ C_ax.Φ_chart z :=
      ((C_ax.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C_ax.δ).mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ext : DifferentiableAt ℝ (E_col.Φ_ext θ) (C_ax.Φ_chart z) := by
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (E_col.Φ_ext θ) Uext :=
        (contDiffOn_pi.mpr fun μ => E_col.periodic_flow.flow_smooth μ).comp
          (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨trivial, hx⟩
      exact ((hcd.contDiffAt (hUext_open.mem_nhds (C_ax.Φ_chart_maps hz))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hev_eq : (C_ax.Φ_chart ∘ rot23Map4 θ) =ᶠ[nhds z] (E_col.Φ_ext θ ∘ C_ax.Φ_chart) := by
      filter_upwards [(isOpen_rot23Box4 C_ax.δ).mem_nhds hz] with w hw
      exact C_ax.equivariant_rot23 θ w hw
    have hJ_chain : jacobianMat4 C_ax.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z =
        jacobianMat4 (E_col.Φ_ext θ) (C_ax.Φ_chart z) * jacobianMat4 C_ax.Φ_chart z :=
      (jacobianMat4_comp hd_Φ_rot hd_rot).symm.trans
        ((Matrix.ext fun μ b => pderiv4_eq_of_eventuallyEq (hev_eq.fun_comp (fun x => x μ)) b).trans
          (jacobianMat4_comp hd_ext hd_Φ_z))
    change (jacobianMat4 (rot23Map4 θ) z).transpose *
        ((jacobianMat4 C_ax.Φ_chart (rot23Map4 θ z)).transpose *
          S₀.g (C_ax.Φ_chart (rot23Map4 θ z)) *
          jacobianMat4 C_ax.Φ_chart (rot23Map4 θ z)) *
        jacobianMat4 (rot23Map4 θ) z =
      (jacobianMat4 C_ax.Φ_chart z).transpose * S₀.g (C_ax.Φ_chart z) * jacobianMat4 C_ax.Φ_chart z
    calc (jacobianMat4 (rot23Map4 θ) z).transpose *
          ((jacobianMat4 C_ax.Φ_chart (rot23Map4 θ z)).transpose *
            S₀.g (C_ax.Φ_chart (rot23Map4 θ z)) *
            jacobianMat4 C_ax.Φ_chart (rot23Map4 θ z)) *
          jacobianMat4 (rot23Map4 θ) z
        = (jacobianMat4 C_ax.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z).transpose *
            S₀.g (E_col.Φ_ext θ (C_ax.Φ_chart z)) *
            (jacobianMat4 C_ax.Φ_chart (rot23Map4 θ z) * jacobianMat4 (rot23Map4 θ) z) := by
          rw [C_ax.equivariant_rot23 θ z hz, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (jacobianMat4 C_ax.Φ_chart z).transpose *
            ((jacobianMat4 (E_col.Φ_ext θ) (C_ax.Φ_chart z)).transpose *
              S₀.g (E_col.Φ_ext θ (C_ax.Φ_chart z)) *
              jacobianMat4 (E_col.Φ_ext θ) (C_ax.Φ_chart z)) *
            jacobianMat4 C_ax.Φ_chart z := by
          rw [hJ_chain, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (jacobianMat4 C_ax.Φ_chart z).transpose * S₀.g (C_ax.Φ_chart z) *
            jacobianMat4 C_ax.Φ_chart z := by
          rw [show (jacobianMat4 (E_col.Φ_ext θ) (C_ax.Φ_chart z)).transpose *
                S₀.g (E_col.Φ_ext θ (C_ax.Φ_chart z)) *
                jacobianMat4 (E_col.Φ_ext θ) (C_ax.Φ_chart z) =
              pullbackSym2_4 (E_col.Φ_ext θ) S₀.g (C_ax.Φ_chart z) from rfl,
              hpb_Φext _ (C_ax.Φ_chart_maps hz)]
  obtain ⟨_, _, _, _, h20_0, _, h21_0, _, h23_0, _, h33_eq_22, h22_pos⟩ :=
    rot23_metric_at_zero_props4 C_ax.δ_pos hh_lor hh_rot
  have hh0_33_pos : 0 < h 0 3 3 := h33_eq_22.symm ▸ h22_pos
  have hh0_22_ne : h 0 2 2 ≠ 0 := ne_of_gt h22_pos
  have hh0_inv_row2 : ∀ ν : Fin 4, (h 0)⁻¹ 2 ν = (if ν = 2 then 1 / h 0 3 3 else 0) := by
    intro ν
    have h0_C : (0 : Vec4) ∈ rot23Box4 C_ax.δ := zero_mem_rot23Box4 C_ax.δ_pos
    have hdet0 : IsUnit (h 0).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (hh_lor.lorentzian 0 h0_C).det_neg)
    have hmul0 : h 0 * (h 0)⁻¹ = 1 := Matrix.mul_nonsing_inv (h 0) hdet0
    have he := congr_fun (congr_fun hmul0 2) ν
    simp only [Matrix.mul_apply, Fin.sum_univ_four, h20_0, h21_0, h23_0,
      zero_mul, zero_add, add_zero, Matrix.one_apply] at he
    fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] at he ⊢
    · exact (mul_eq_zero.mp he).resolve_left hh0_22_ne
    · exact (mul_eq_zero.mp he).resolve_left hh0_22_ne
    · rw [h33_eq_22]; field_simp [hh0_22_ne]; linarith [he]
    · exact (mul_eq_zero.mp he).resolve_left hh0_22_ne
  -- Smooth `W_4` on `S₀.exteriorDomain` and Hadamard factorization of `W_ch := W_4 ∘ C_ax.Φ_chart`:
  let W_4 : Vec4 → ℝ := fun x =>
    orbitAreaInvariant4 stationaryVec4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x))
  let W_4_ext : Vec4 → ℝ := fun x =>
    orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g (spacetimePoint4 0 (spatialProj4 x))
  have hW4_eq_ext : ∀ x ∈ S₀.exteriorDomain, W_4 x = W_4_ext x := by
    intro x hx
    have hx0 : spacetimePoint4 0 (spatialProj4 x) ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx
    dsimp only [W_4, W_4_ext]; unfold orbitAreaInvariant4 killingNorm4 quadForm4
    rw [E_col.agrees_Z_on_Q _ hx0]
  have hW4_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_4 S₀.exteriorDomain := by
    have hsp0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x)) :=
      contDiff_spacetimePoint4_zero.comp contDiff_spatialProj4
    have hmaps0 : MapsTo (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x))
        S₀.exteriorDomain S₀.exteriorDomain :=
      fun _ hx => (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx
    have hmapsΩ : MapsTo (fun x : Vec4 => spacetimePoint4 0 (spatialProj4 x))
        S₀.exteriorDomain (stationaryCylinder4 S₀.Ω₃) :=
      fun _ hx => S₀.Q_sub_Ω₃ (hmaps0 hx)
    have hZ0 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => A.Z (spacetimePoint4 0 (spatialProj4 x))) S₀.exteriorDomain :=
      (contDiffOn_pi.mpr A.periodic_flow.killing.smooth).comp hsp0.contDiffOn hmaps0
    have hg0 : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => S₀.g (spacetimePoint4 0 (spatialProj4 x)) a b) S₀.exteriorDomain :=
      fun a b => (S₀.vacuum.smooth a b).comp hsp0.contDiffOn hmapsΩ
    have hTZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => bilinForm4 (S₀.g (spacetimePoint4 0 (spatialProj4 x)))
          (stationaryVec4 (spacetimePoint4 0 (spatialProj4 x)))
          (A.Z (spacetimePoint4 0 (spatialProj4 x)))) S₀.exteriorDomain := by
      unfold bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_const (c := stationaryVec4 0 μ)).mul (hg0 μ ν)).mul
          ((ContinuousLinearMap.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0)
    have hTT : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 stationaryVec4 S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        S₀.exteriorDomain := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((contDiffOn_const (c := stationaryVec4 0 μ)).mul (hg0 μ ν)).mul
          (contDiffOn_const (c := stationaryVec4 0 ν))
    have hZZ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => killingNorm4 A.Z S₀.g (spacetimePoint4 0 (spatialProj4 x)))
        S₀.exteriorDomain := by
      unfold killingNorm4 quadForm4 bilinForm4
      exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        (((ContinuousLinearMap.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0).mul
          (hg0 μ ν)).mul
          ((ContinuousLinearMap.proj ν : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn hZ0)
    exact (hTZ.pow 2).sub (hTT.mul hZZ)
  let W_ch : Vec4 → ℝ := W_4 ∘ C_ax.Φ_chart
  have hWch_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_ch (rot23Box4 δ₀) :=
    hW4_cd.comp (C_ax.Φ_chart_smooth.mono hB₀_sub) hΦ_maps_E
  have hZext_st_eq : ∀ x ∈ Uext,
      E_col.Z_ext (spacetimePoint4 0 (spatialProj4 x)) = E_col.Z_ext x := by
    intro x hx
    let x0 := spacetimePoint4 0 (spatialProj4 x)
    have hx0 : x0 ∈ Uext := (mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 _).mpr hx
    have hst : x = stationaryFlow4 (x 0) x0 := by
      ext μ; cases μ using Fin.cases <;>
        simp only [x0, stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    ext μ
    rw [← E_col.periodic_flow.flow_generator _ hx0 μ,
        ← E_col.periodic_flow.flow_generator _ hx μ]
    have hfl : (fun τ : ℝ => E_col.Φ_ext τ x μ) =
        fun τ : ℝ => E_col.Φ_ext τ x0 μ + ((x 0) • basisVec4 0 : Vec4) μ := by
      ext τ; conv_lhs => rw [hst]
      rw [E_col.periodic_flow.flow_stationary τ (x 0) x0 hx0, stationaryFlow4_eq_add_smul]; rfl
    rw [hfl, deriv_add_const]
  have hW4ext_st_eq : ∀ x ∈ Uext,
      W_4_ext x = orbitAreaInvariant4 stationaryVec4 E_col.Z_ext S₀.g x := by
    intro x hx
    let x0 := spacetimePoint4 0 (spatialProj4 x)
    have hx0 : x0 ∈ Uext := (mem_stationaryCylinder4_spacetimePoint4 E_col.W_ext 0 _).mpr hx
    have hst : x = stationaryFlow4 (x 0) x0 := by
      ext μ; cases μ using Fin.cases <;>
        simp only [x0, stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    have hg_eq : S₀.g x = S₀.g x0 := by
      conv_lhs => rw [hst]
      exact S₀.g_stationaryFlow4_eq (x 0) (E_col.W_ext_sub_Ω₃ hx0)
    dsimp only [W_4_ext]; unfold orbitAreaInvariant4 killingNorm4 quadForm4
    change _ = (bilinForm4 (S₀.g x) (stationaryVec4 x) (E_col.Z_ext x)) ^ 2 -
        bilinForm4 (S₀.g x) (stationaryVec4 x) (stationaryVec4 x) *
          bilinForm4 (S₀.g x) (E_col.Z_ext x) (E_col.Z_ext x)
    rw [hZext_st_eq x hx, hg_eq]; rfl
  have hWch_rot : ∀ θ : ℝ, ∀ z ∈ rot23Box4 δ₀, W_ch (rot23Map4 θ z) = W_ch z := by
    intro θ z hz
    have hrz : rot23Map4 θ z ∈ rot23Box4 δ₀ := rot23Map4_mem_rot23Box4 θ hz
    have hx_Uext : C_ax.Φ_chart z ∈ Uext := C_ax.Φ_chart_maps (hB₀_sub hz)
    change W_4 (C_ax.Φ_chart (rot23Map4 θ z)) = W_4 (C_ax.Φ_chart z)
    rw [hW4_eq_ext _ (hΦ_maps_E hrz), hW4_eq_ext _ (hΦ_maps_E hz),
        C_ax.equivariant_rot23 θ z (hB₀_sub hz),
        hW4ext_st_eq _ (E_col.periodic_flow.flow_maps θ _ hx_Uext),
        hW4ext_st_eq _ hx_Uext]
    exact orbitAreaInvariant4_E_col_flow_eq S A E_col θ hx_Uext
  have hWch_zero : ∀ z ∈ rot23Box4 δ₀, z 2 = 0 → z 3 = 0 → W_ch z = 0 := by
    intro z hz hz2 hz3
    have hZz : E_col.Z_ext (C_ax.Φ_chart z) = 0 :=
      (C_ax.axis_iff z (hB₀_sub hz)).mpr ⟨hz2, hz3⟩
    change W_4 (C_ax.Φ_chart z) = 0
    rw [hW4_eq_ext _ (hΦ_maps_E hz),
        hW4ext_st_eq _ (C_ax.Φ_chart_maps (hB₀_sub hz))]
    unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    rw [hZz]
    simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_pow two_ne_zero,
      sub_zero]
  obtain ⟨Ψ_W, Ω_W, hΨW_cd, hΩW_cd, hW_fac, hW_at0⟩ :=
    rot23_hadamard_factorization4 hWch_cd hWch_rot hWch_zero
  have hΨW0_eq : Ψ_W 0 = Ω_W 0 := by
    obtain ⟨h1, h2⟩ := hW_at0 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl
    exact h1.trans h2.symm
  have hΩW0_pos : 0 < Ω_W 0 := by
    rw [(hW_at0 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl).2]
    have hev_Wext : W_ch =ᶠ[nhds (0 : Vec4)]
        fun z => W_4_ext (C_ax.Φ_chart z) := by
      filter_upwards [(isOpen_rot23Box4 δ₀).mem_nhds (zero_mem_rot23Box4 hδ₀_pos)] with z hz
      exact hW4_eq_ext _ (hΦ_maps_E hz)
    have hp2_ev : pderiv4 2 W_ch =ᶠ[nhds (0 : Vec4)]
        pderiv4 2 (fun z => W_4_ext (C_ax.Φ_chart z)) :=
      hev_Wext.eventually_nhds.mono fun _ hw => pderiv4_eq_of_eventuallyEq hw 2
    have hp3_ev : pderiv4 3 W_ch =ᶠ[nhds (0 : Vec4)]
        pderiv4 3 (fun z => W_4_ext (C_ax.Φ_chart z)) :=
      hev_Wext.eventually_nhds.mono fun _ hw => pderiv4_eq_of_eventuallyEq hw 3
    rw [pderiv4_eq_of_eventuallyEq hp2_ev 2, pderiv4_eq_of_eventuallyEq hp3_ev 3]
    have hlap := laplacian_orbitArea_pos_at_interior_axis4 S A E_col hq_ax_Q hZext_ax C_ax
    dsimp only [] at hlap
    exact mul_pos (by norm_num) hlap
  -- Transverse Bochner ray `ray s := ![0, 0, s, 0]`:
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
  have hray_B₀ : ∀ s : ℝ, |s| < δ₀ → ray s ∈ rot23Box4 δ₀ := by
    intro s hs
    refine ⟨by simp [ray, hδ₀_pos], by simp [ray, hδ₀_pos], ?_⟩
    simp only [ray, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have : s ^ 2 + (0 : ℝ) ^ 2 = |s| ^ 2 := by rw [sq_abs]; ring
    rw [this]; exact pow_lt_pow_left₀ hs (abs_nonneg s) two_ne_zero
  let q_ray : ℝ → Vec3 := fun s => spatialProj4 (C_ax.Φ_chart (ray s))
  have hq_ray0 : q_ray 0 = q_ax := by
    dsimp only [q_ray]; rw [hray0, C_ax.Φ_chart_zero, spatialProj4_spacetimePoint4]
  have hray_off : ∀ s ∈ Set.Ioo (0 : ℝ) δ₀,
      C_ax.Φ_chart (ray s) ∈ offAxisExterior4 S A ∧ q_ray s ∈ offAxisQ4 S A := by
    intro s ⟨hs_pos, hs_lt⟩
    have hz_B₀ : ray s ∈ rot23Box4 δ₀ := hray_B₀ s (by rwa [abs_of_pos hs_pos])
    have hx_E : C_ax.Φ_chart (ray s) ∈ S₀.exteriorDomain := hΦ_maps_E hz_B₀
    have hx0_E : spacetimePoint4 0 (q_ray s) ∈ S₀.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx_E
    have hZ_ne : A.Z (C_ax.Φ_chart (ray s)) ≠ 0 := by
      intro hZ0
      have hst : C_ax.Φ_chart (ray s) =
          stationaryFlow4 ((C_ax.Φ_chart (ray s)) 0) (spacetimePoint4 0 (q_ray s)) := by
        ext μ; cases μ using Fin.cases <;>
          simp only [q_ray, stationaryFlow4, spacetimePoint4, spatialProj4,
            Fin.cases_zero, Fin.cases_succ, zero_add]
      have hZ0_pt : A.Z (spacetimePoint4 0 (q_ray s)) = 0 := by
        have heq : A.Z (C_ax.Φ_chart (ray s)) = A.Z (spacetimePoint4 0 (q_ray s)) := by
          ext μ
          rw [← A.periodic_flow.flow_generator _ hx_E μ,
              ← A.periodic_flow.flow_generator _ hx0_E μ]
          have hfl : (fun τ : ℝ => A.Φ τ (C_ax.Φ_chart (ray s)) μ) =
              fun τ : ℝ => A.Φ τ (spacetimePoint4 0 (q_ray s)) μ +
                (((C_ax.Φ_chart (ray s)) 0) • basisVec4 0 : Vec4) μ := by
            ext τ; conv_lhs => rw [hst]
            rw [A.periodic_flow.flow_stationary τ _ _ hx0_E, stationaryFlow4_eq_add_smul]; rfl
          rw [hfl, deriv_add_const]
        rwa [← heq]
      have hZext_pt : E_col.Z_ext (C_ax.Φ_chart (ray s)) = 0 := by
        rw [← hZext_st_eq _ (C_ax.Φ_chart_maps (hB₀_sub hz_B₀)),
            E_col.agrees_Z_on_Q _ hx0_E]
        exact hZ0_pt
      have h2_0 := ((C_ax.axis_iff (ray s) (hB₀_sub hz_B₀)).mp hZext_pt).1
      have : (ray s) 2 = s := rfl
      linarith
    have hx_off : C_ax.Φ_chart (ray s) ∈ offAxisExterior4 S A :=
      (mem_offAxisExterior4_iff S A _).mpr ⟨hx_E, hZ_ne⟩
    exact ⟨hx_off, hx_off⟩
  -- `h 0 3 3 = Ω_W 0 * ekConformalF G_tw.M 0 1`:
  have hh0_33_eq : h 0 3 3 = Ω_W 0 * ekConformalF G_tw.M 0 1 := by
    have hev_h33 : ∀ s ∈ Set.Ioo (0 : ℝ) δ₀,
        h (ray s) 3 3 = Ω_W (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s)) := by
      intro s hs
      have hz_B₀ : ray s ∈ rot23Box4 δ₀ := hray_B₀ s (by rw [abs_of_pos hs.1]; exact hs.2)
      have hz_C : ray s ∈ rot23Box4 C_ax.δ := hB₀_sub hz_B₀
      obtain ⟨hx_off, hq_off⟩ := hray_off s hs
      have hx_E : C_ax.Φ_chart (ray s) ∈ S₀.exteriorDomain := hΦ_maps_E hz_B₀
      have hx0_E : spacetimePoint4 0 (q_ray s) ∈ S₀.exteriorDomain :=
        (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hx_E
      have hrot_vec : rot23Vec4 (ray s) = s • basisVec4 3 := by
        ext μ; fin_cases μ <;> simp [rot23Vec4, ray, basisVec4]
      have hpush_Z : (jacobianMat4 C_ax.Φ_chart (ray s)).mulVec (s • basisVec4 3) =
          A.Z (C_ax.Φ_chart (ray s)) := by
        rw [← hrot_vec, C_ax.push_rot23 (ray s) hz_C]
        have hst : C_ax.Φ_chart (ray s) =
            stationaryFlow4 ((C_ax.Φ_chart (ray s)) 0) (spacetimePoint4 0 (q_ray s)) := by
          ext μ; cases μ using Fin.cases <;>
            simp only [q_ray, stationaryFlow4, spacetimePoint4, spatialProj4,
              Fin.cases_zero, Fin.cases_succ, zero_add]
        have hZA : A.Z (C_ax.Φ_chart (ray s)) = A.Z (spacetimePoint4 0 (q_ray s)) := by
          ext μ
          rw [← A.periodic_flow.flow_generator _ hx_E μ,
              ← A.periodic_flow.flow_generator _ hx0_E μ]
          have hfl : (fun τ : ℝ => A.Φ τ (C_ax.Φ_chart (ray s)) μ) =
              fun τ : ℝ => A.Φ τ (spacetimePoint4 0 (q_ray s)) μ +
                (((C_ax.Φ_chart (ray s)) 0) • basisVec4 0 : Vec4) μ := by
            ext τ; conv_lhs => rw [hst]
            rw [A.periodic_flow.flow_stationary τ _ _ hx0_E, stationaryFlow4_eq_add_smul]; rfl
          rw [hfl, deriv_add_const]
        rw [← hZext_st_eq _ (C_ax.Φ_chart_maps hz_C), E_col.agrees_Z_on_Q _ hx0_E, ← hZA]
      have hlhs : s ^ 2 * h (ray s) 3 3 = killingNorm4 A.Z S₀.g (C_ax.Φ_chart (ray s)) := by
        have h1 := bilinForm4_pullback_mulVec_eq C_ax.Φ_chart S₀.g (ray s)
          (s • basisVec4 3) (s • basisVec4 3)
        have hl : bilinForm4 (h (ray s)) (s • basisVec4 3) (s • basisVec4 3) =
            s ^ 2 * h (ray s) 3 3 := by
          unfold bilinForm4; simp only [Pi.smul_apply, smul_eq_mul, basisVec4_apply,
            Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
        rw [← hl, h1, hpush_Z]; rfl
      have hX_ek := (offAxis_killing_block_eq_ekErnst4 S A E_col G_tw D_out W_pot
        (C_ax.Φ_chart (ray s)) hx_E ((mem_offAxisExterior4_iff S A _).mp hx_off).2).1
      dsimp only [] at hX_ek
      have hW_pos_s : 0 < W_ch (ray s) :=
        ((A.spacelike_and_orbit_area_pos_off_axis _ hx0_E).2.2 hq_off.2).2
      have hW_fac_s : W_ch (ray s) = s ^ 2 * Ω_W (ray s) := by
        have h1 := (hW_fac (ray s) hz_B₀).2.2
        simp only [ray, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons] at h1
        linarith [h1]
      have hX_ek' : killingNorm4 A.Z S₀.g (C_ax.Φ_chart (ray s)) =
          W_ch (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s)) := by
        have h1 : killingNorm4 A.Z S₀.g (C_ax.Φ_chart (ray s)) =
            ekErnstX G_tw.M (Real.sqrt (W_ch (ray s))) (W_pot.z_Weyl (q_ray s)) := hX_ek
        rw [h1, ekErnstX_sqrt_eq_mul_ekXFactorW G_tw.M (le_of_lt hW_pos_s)]
      have hcomb : s ^ 2 * h (ray s) 3 3 =
          s ^ 2 * (Ω_W (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s))) := by
        calc s ^ 2 * h (ray s) 3 3
            = W_ch (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s)) :=
              hlhs.trans hX_ek'
          _ = s ^ 2 * (Ω_W (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s))) := by
              rw [hW_fac_s]; ring
      exact mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hs.1)) hcomb
    have h0_B₀ : ray 0 ∈ rot23Box4 δ₀ := by rw [hray0]; exact zero_mem_rot23Box4 hδ₀_pos
    have h0_C : ray 0 ∈ rot23Box4 C_ax.δ := hB₀_sub h0_B₀
    have hca_lhs : ContinuousAt (fun s => h (ray s) 3 3) 0 :=
      ((hh_lor.smooth 3 3).continuousOn.continuousAt
        ((isOpen_rot23Box4 C_ax.δ).mem_nhds h0_C)).comp hray_cont.continuousAt
    have hW0 : W_ch (ray 0) = 0 := by
      rw [hray0]; exact hWch_zero 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl
    have hz_ray_ca : ContinuousAt (fun s => W_pot.z_Weyl (q_ray s)) 0 := by
      have hq_ca : ContinuousAt q_ray 0 :=
        (contDiff_spatialProj4.continuous.comp_continuousOn
          (C_ax.Φ_chart_smooth.mono hB₀_sub).continuousOn |>.continuousAt
            ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp hray_cont.continuousAt
      exact (W_pot.z_Weyl_smooth.continuousOn.continuousAt
        (W_pot.W_ball'_open.mem_nhds (hq_ray0 ▸ W_pot.Q_sub_W_ball' hq_ax_Q))).comp hq_ca
    have hW_ray_ca : ContinuousAt (fun s => W_ch (ray s)) 0 :=
      (hWch_cd.continuousOn.continuousAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp
        hray_cont.continuousAt
    have hFX_ca : ContinuousAt
        (fun s => ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s))) 0 := by
      have hp0_in : (W_ch (ray 0), W_pot.z_Weyl (q_ray 0)) ∈
          {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2} := by
        change 0 < W_ch (ray 0) + (W_pot.z_Weyl (q_ray 0)) ^ 2
        rw [hW0, hq_ray0, hz_ax_1]; norm_num
      have hopen_p : IsOpen {p : ℝ × ℝ | 0 < p.1 + p.2 ^ 2} :=
        isOpen_Ioi.preimage (continuous_fst.add (continuous_snd.pow 2))
      have hFX_at : ContinuousAt
          (fun p : ℝ × ℝ => ekXFactorW G_tw.M p.1 p.2)
          (W_ch (ray 0), W_pot.z_Weyl (q_ray 0)) :=
        (contDiffOn_ekXFactorW G_tw.M_pos).continuousOn.continuousAt (hopen_p.mem_nhds hp0_in)
      exact show ContinuousAt
          ((fun p : ℝ × ℝ => ekXFactorW G_tw.M p.1 p.2) ∘
            fun s => (W_ch (ray s), W_pot.z_Weyl (q_ray s))) 0 from
        ContinuousAt.comp hFX_at (hW_ray_ca.prodMk hz_ray_ca)
    have hΩ_ray_ca : ContinuousAt (fun s => Ω_W (ray s)) 0 :=
      (hΩW_cd.continuousOn.continuousAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp
        hray_cont.continuousAt
    have hca_rhs : ContinuousAt
        (fun s => Ω_W (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s))) 0 :=
      hΩ_ray_ca.mul hFX_ca
    have hev_nhds : (fun s => h (ray s) 3 3) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun s => Ω_W (ray s) * ekXFactorW G_tw.M (W_ch (ray s)) (W_pot.z_Weyl (q_ray s)) := by
      filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with s hs using hev_h33 s hs
    have heq0 : h (ray 0) 3 3 =
        Ω_W (ray 0) * ekXFactorW G_tw.M (W_ch (ray 0)) (W_pot.z_Weyl (q_ray 0)) :=
      tendsto_nhds_unique
        ((hca_lhs.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_nhds)
        (hca_rhs.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hW0, hray0, hq_ray0, hz_ax_1, ekXFactorW_zero_one_eq_ekConformalF G_tw.M_pos] at heq0
    exact heq0
  -- Evaluate `invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 (q_ray s))` for `s ∈ Ioo 0 δ₀`:
  let v_ray : ℝ → Vec4 := fun s =>
    ![s * pderiv4 0 Ω_W (ray s), s * pderiv4 1 Ω_W (ray s), 2 * Ψ_W (ray s), 0]
  have hinv_ray_eq : ∀ s ∈ Set.Ioo (0 : ℝ) δ₀,
      invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 (q_ray s)) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, (h (ray s))⁻¹ μ ν * v_ray s μ * v_ray s ν) /
          (4 * Ω_W (ray s)) := by
    intro s hs
    have hz_B₀ : ray s ∈ rot23Box4 δ₀ := hray_B₀ s (by rw [abs_of_pos hs.1]; exact hs.2)
    have hz_C : ray s ∈ rot23Box4 C_ax.δ := hB₀_sub hz_B₀
    obtain ⟨hx_off, hq_off⟩ := hray_off s hs
    have hx0_off : spacetimePoint4 0 (q_ray s) ∈ offAxisExterior4 S A := hq_off
    have hst_ray : C_ax.Φ_chart (ray s) =
        stationaryFlow4 ((C_ax.Φ_chart (ray s)) 0) (spacetimePoint4 0 (q_ray s)) := by
      ext μ; cases μ using Fin.cases <;>
        simp only [q_ray, stationaryFlow4, spacetimePoint4, spatialProj4,
          Fin.cases_zero, Fin.cases_succ, zero_add]
    have hst_inv : invGradInner4 S₀.g ρ_4 ρ_4 (spacetimePoint4 0 (q_ray s)) =
        invGradInner4 S₀.g ρ_4 ρ_4 (C_ax.Φ_chart (ray s)) := by
      have h1 := invGradInner4_stationary_eq S (isOpen_offAxisExterior4 S A)
        (fun _ hx => S₀.Q_sub_Ω₃ hx.1) (fun _ _ hx => hx)
        (contDiffOn_weylRho4 S A) (contDiffOn_weylRho4 S A)
        (fun _ _ => rfl) (fun _ _ => rfl)
        ((C_ax.Φ_chart (ray s)) 0) hx0_off
      rw [← hst_ray] at h1
      exact h1.symm
    have hW_pos_s : 0 < W_4 (C_ax.Φ_chart (ray s)) :=
      ((A.spacelike_and_orbit_area_pos_off_axis _
        ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 _).mpr hq_off.1)).2.2 hq_off.2).2
    have hsqrt_eq := invGradInner4_sqrt_eq (isOpen_stationaryCylinder4 S₀.isOpen_Q) S₀.g
      hW4_cd (hΦ_maps_E hz_B₀) hW_pos_s
    have hΦ_d : DifferentiableAt ℝ C_ax.Φ_chart (ray s) :=
      ((C_ax.Φ_chart_smooth.contDiffAt ((isOpen_rot23Box4 C_ax.δ).mem_nhds hz_C)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hW4_d : DifferentiableAt ℝ W_4 (C_ax.Φ_chart (ray s)) :=
      ((hW4_cd.contDiffAt ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds
        (hΦ_maps_E hz_B₀))).of_le (by simp)).differentiableAt one_ne_zero
    have hpb_W := invGradInner4_pullback_eq hΦ_d hW4_d hW4_d (C_ax.jac_unit _ hz_C)
      (isUnit_iff_ne_zero.mpr (ne_of_lt
        (S₀.vacuum.lorentzian _ (S₀.Q_sub_Ω₃ (hΦ_maps_E hz_B₀))).det_neg))
    -- Partial derivatives of `W_ch` at `ray s`:
    have hp_Wch : ∀ μ : Fin 4, pderiv4 μ W_ch (ray s) = s * v_ray s μ := by
      intro μ; fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · have hΩ_d : DifferentiableAt ℝ Ω_W (ray s) :=
          ((hΩW_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds hz_B₀)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hev0 : (fun t : ℝ => W_ch (ray s + t • basisVec4 0)) =ᶠ[nhds 0]
            fun t : ℝ => s ^ 2 * Ω_W (ray s + t • basisVec4 0) := by
          have hc : Continuous (fun t : ℝ => ray s + t • basisVec4 0) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hmem0 : ray s + (0 : ℝ) • basisVec4 0 ∈ rot23Box4 δ₀ := by simp [hz_B₀]
          filter_upwards [hc.continuousAt.eventually ((isOpen_rot23Box4 δ₀).mem_nhds hmem0)]
            with t ht
          rw [(hW_fac _ ht).2.2]
          simp [ray, basisVec4]
        have hW_d0 : DifferentiableAt ℝ W_ch (ray s) :=
          ((hWch_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds hz_B₀)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hd_rhs : HasDerivAt (fun t : ℝ => s ^ 2 * Ω_W (ray s + t • basisVec4 0))
            (s ^ 2 * pderiv4 0 Ω_W (ray s)) 0 := by
          have h0 : ray s + (0 : ℝ) • basisVec4 0 = ray s := by simp
          have hΩ' : HasFDerivAt Ω_W (fderiv ℝ Ω_W (ray s)) (ray s + (0 : ℝ) • basisVec4 0) := by
            rw [h0]; exact hΩ_d.hasFDerivAt
          exact (hΩ'.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (ray s) 0 0)).const_mul (s ^ 2)
        rw [pderiv4_eq_of_hasDerivAt hW_d0 (hd_rhs.congr_of_eventuallyEq hev0)]
        dsimp only [v_ray]; simp only [Matrix.cons_val_zero]; ring
      · have hΩ_d : DifferentiableAt ℝ Ω_W (ray s) :=
          ((hΩW_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds hz_B₀)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hev1 : (fun t : ℝ => W_ch (ray s + t • basisVec4 1)) =ᶠ[nhds 0]
            fun t : ℝ => s ^ 2 * Ω_W (ray s + t • basisVec4 1) := by
          have hc : Continuous (fun t : ℝ => ray s + t • basisVec4 1) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hmem0 : ray s + (0 : ℝ) • basisVec4 1 ∈ rot23Box4 δ₀ := by simp [hz_B₀]
          filter_upwards [hc.continuousAt.eventually ((isOpen_rot23Box4 δ₀).mem_nhds hmem0)]
            with t ht
          rw [(hW_fac _ ht).2.2]
          simp [ray, basisVec4]
        have hW_d1 : DifferentiableAt ℝ W_ch (ray s) :=
          ((hWch_cd.contDiffAt ((isOpen_rot23Box4 δ₀).mem_nhds hz_B₀)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hd_rhs : HasDerivAt (fun t : ℝ => s ^ 2 * Ω_W (ray s + t • basisVec4 1))
            (s ^ 2 * pderiv4 1 Ω_W (ray s)) 0 := by
          have h0 : ray s + (0 : ℝ) • basisVec4 1 = ray s := by simp
          have hΩ' : HasFDerivAt Ω_W (fderiv ℝ Ω_W (ray s)) (ray s + (0 : ℝ) • basisVec4 1) := by
            rw [h0]; exact hΩ_d.hasFDerivAt
          exact (hΩ'.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (ray s) 1 0)).const_mul (s ^ 2)
        rw [pderiv4_eq_of_hasDerivAt hW_d1 (hd_rhs.congr_of_eventuallyEq hev1)]
        change s ^ 2 * pderiv4 1 Ω_W (ray s) = s * (s * pderiv4 1 Ω_W (ray s))
        ring
      · rw [(hW_fac (ray s) hz_B₀).1]
        change 2 * s * Ψ_W (ray s) = s * (2 * Ψ_W (ray s))
        ring
      · rw [(hW_fac (ray s) hz_B₀).2.1]
        change 2 * (0 : ℝ) * Ψ_W (ray s) = s * 0
        ring
    have hW_fac_s : W_4 (C_ax.Φ_chart (ray s)) = s ^ 2 * Ω_W (ray s) := by
      have h1 := (hW_fac (ray s) hz_B₀).2.2
      simp only [ray, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] at h1
      change W_ch (ray s) = _
      linarith [h1]
    have hΩ_s_ne : Ω_W (ray s) ≠ 0 := by
      intro h0; rw [hW_fac_s, h0, mul_zero] at hW_pos_s; exact lt_irrefl 0 hW_pos_s
    have hs_ne : s ≠ 0 := ne_of_gt hs.1
    rw [hst_inv]
    change invGradInner4 S₀.g (fun y => Real.sqrt (W_4 y)) (fun y => Real.sqrt (W_4 y))
        (C_ax.Φ_chart (ray s)) = _
    rw [hsqrt_eq, ← hpb_W, hW_fac_s]
    unfold invGradInner4
    change (∑ μ : Fin 4, ∑ ν : Fin 4,
        (h (ray s))⁻¹ μ ν * pderiv4 μ W_ch (ray s) * pderiv4 ν W_ch (ray s)) /
        (4 * (s ^ 2 * Ω_W (ray s))) = _
    simp only [hp_Wch]
    have hfac_s2 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (h (ray s))⁻¹ μ ν * (s * v_ray s μ) * (s * v_ray s ν)) =
        s ^ 2 * (∑ μ : Fin 4, ∑ ν : Fin 4,
          (h (ray s))⁻¹ μ ν * v_ray s μ * v_ray s ν) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hfac_s2]
    field_simp [hs_ne, hΩ_s_ne]
  -- Continuity at `s = 0` and limit `conformalRatio3 (q_ray s) → 1`:
  have h0_B₀ : ray 0 ∈ rot23Box4 δ₀ := by rw [hray0]; exact zero_mem_rot23Box4 hδ₀_pos
  have h0_C : ray 0 ∈ rot23Box4 C_ax.δ := hB₀_sub h0_B₀
  have hv_ca : ∀ μ : Fin 4, ContinuousAt (fun s => v_ray s μ) 0 := by
    intro μ; fin_cases μ
    · change ContinuousAt (fun s => s * pderiv4 0 Ω_W (ray s)) 0
      have hp0_ca : ContinuousAt (fun s => pderiv4 0 Ω_W (ray s)) 0 :=
        ((contDiffOn_pderiv4_top 0 (isOpen_rot23Box4 δ₀) hΩW_cd).continuousOn.continuousAt
          ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp hray_cont.continuousAt
      exact continuousAt_id.mul hp0_ca
    · change ContinuousAt (fun s => s * pderiv4 1 Ω_W (ray s)) 0
      have hp1_ca : ContinuousAt (fun s => pderiv4 1 Ω_W (ray s)) 0 :=
        ((contDiffOn_pderiv4_top 1 (isOpen_rot23Box4 δ₀) hΩW_cd).continuousOn.continuousAt
          ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp hray_cont.continuousAt
      exact continuousAt_id.mul hp1_ca
    · change ContinuousAt (fun s => 2 * Ψ_W (ray s)) 0
      exact continuousAt_const.mul
        ((hΨW_cd.continuousOn.continuousAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp
          hray_cont.continuousAt)
    · exact continuousAt_const
  have hh_inv_ca : ∀ μ ν : Fin 4, ContinuousAt (fun s => (h (ray s))⁻¹ μ ν) 0 := by
    intro μ ν
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (h z)⁻¹ μ ν) (ray 0) :=
      contDiffAt_matrix_inv_entry4
        (fun a b => (hh_lor.smooth a b).contDiffAt ((isOpen_rot23Box4 C_ax.δ).mem_nhds h0_C))
        (ne_of_lt (hh_lor.lorentzian (ray 0) h0_C).det_neg) μ ν
    exact hcd.continuousAt.comp hray_cont.continuousAt
  have hΩ_ca : ContinuousAt (fun s => Ω_W (ray s)) 0 :=
    (hΩW_cd.continuousOn.continuousAt ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp
      hray_cont.continuousAt
  have hΩ_ray0 : Ω_W (ray 0) = Ω_W 0 := by rw [hray0]
  have hinv_rhs_ca : ContinuousAt
      (fun s =>
        (∑ μ : Fin 4, ∑ ν : Fin 4, (h (ray s))⁻¹ μ ν * v_ray s μ * v_ray s ν) /
          (4 * Ω_W (ray s))) 0 := by
    have hsum4 : ∀ {F : Fin 4 → ℝ → ℝ}, (∀ i : Fin 4, ContinuousAt (F i) 0) →
        ContinuousAt (fun s => ∑ i : Fin 4, F i s) 0 := by
      intro F hF
      simp only [Fin.sum_univ_four]
      exact (((hF 0).add (hF 1)).add (hF 2)).add (hF 3)
    have hsum_ca : ContinuousAt
        (fun s => ∑ μ : Fin 4, ∑ ν : Fin 4, (h (ray s))⁻¹ μ ν * v_ray s μ * v_ray s ν) 0 :=
      hsum4 fun μ => hsum4 fun ν => ((hh_inv_ca μ ν).mul (hv_ca μ)).mul (hv_ca ν)
    exact hsum_ca.div (continuousAt_const.mul hΩ_ca)
      (by rw [hΩ_ray0]; exact mul_ne_zero (by norm_num) (ne_of_gt hΩW0_pos))
  have hFEK_ray_ca : ContinuousAt
      (fun s => ekConformalF G_tw.M (ρ_4 (spacetimePoint4 0 (q_ray s))) (W_pot.z_Weyl (q_ray s)))
      0 := by
    have hq_ca : ContinuousAt q_ray 0 :=
      (contDiff_spatialProj4.continuous.comp_continuousOn
        (C_ax.Φ_chart_smooth.mono hB₀_sub).continuousOn |>.continuousAt
          ((isOpen_rot23Box4 δ₀).mem_nhds h0_B₀)).comp hray_cont.continuousAt
    have hz_ca : ContinuousAt (fun s => W_pot.z_Weyl (q_ray s)) 0 :=
      (W_pot.z_Weyl_smooth.continuousOn.continuousAt
        (W_pot.W_ball'_open.mem_nhds (hq_ray0 ▸ W_pot.Q_sub_W_ball' hq_ax_Q))).comp hq_ca
    have hW_q_ca : ContinuousAt
        (fun s => W_4 (spacetimePoint4 0 (q_ray s))) 0 :=
      (hW4_cd.continuousOn.continuousAt
        ((isOpen_stationaryCylinder4 S₀.isOpen_Q).mem_nhds
          (hq_ray0 ▸ (mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q_ax).mpr hq_ax_Q))).comp
        (contDiff_spacetimePoint4_zero.continuous.continuousAt.comp hq_ca)
    have hρ_ca : ContinuousAt (fun s => ρ_4 (spacetimePoint4 0 (q_ray s))) 0 :=
      Real.continuous_sqrt.continuousAt.comp hW_q_ca
    have hr0_ca : ContinuousAt
        (fun s => ekWeylR0 (ρ_4 (spacetimePoint4 0 (q_ray s))) (W_pot.z_Weyl (q_ray s))) 0 :=
      Real.continuous_sqrt.continuousAt.comp ((hρ_ca.pow 2).add (hz_ca.pow 2))
    have hρ0_val : ρ_4 (spacetimePoint4 0 (q_ray 0)) = 0 := by
      have h1 : W_4 (spacetimePoint4 0 (q_ray 0)) = W_ch (ray 0) := by rfl
      rw [hq_ray0] at h1 ⊢
      change Real.sqrt (W_4 (spacetimePoint4 0 q_ax)) = 0
      rw [h1, hray0, hWch_zero 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl, Real.sqrt_zero]
    have hr0_0_pos : 0 < ekWeylR0 (ρ_4 (spacetimePoint4 0 (q_ray 0)))
        (W_pot.z_Weyl (q_ray 0)) := by
      rw [hρ0_val, hq_ray0, hz_ax_1]; unfold ekWeylR0; norm_num
    unfold ekConformalF ekPolarSig2
    exact (((hr0_ca.pow 2).mul ((continuousAt_const.add hr0_ca).pow 2)).add
      (continuousAt_const.mul (hz_ca.pow 2))).div (hr0_ca.pow 4)
      (pow_ne_zero 4 (ne_of_gt hr0_0_pos))
  let F_lim : ℝ → ℝ := fun s =>
    ekConformalF G_tw.M (ρ_4 (spacetimePoint4 0 (q_ray s))) (W_pot.z_Weyl (q_ray s)) *
      ((∑ μ : Fin 4, ∑ ν : Fin 4, (h (ray s))⁻¹ μ ν * v_ray s μ * v_ray s ν) /
        (4 * Ω_W (ray s)))
  have hF_lim_ca : ContinuousAt F_lim 0 := hFEK_ray_ca.mul hinv_rhs_ca
  have hF_lim_0 : F_lim 0 = 1 := by
    have hρ0_val : ρ_4 (spacetimePoint4 0 (q_ray 0)) = 0 := by
      have h1 : W_4 (spacetimePoint4 0 (q_ray 0)) = W_ch (ray 0) := rfl
      change Real.sqrt (W_4 (spacetimePoint4 0 (q_ray 0))) = 0
      rw [h1, hray0, hWch_zero 0 (zero_mem_rot23Box4 hδ₀_pos) rfl rfl, Real.sqrt_zero]
    have hv0 : v_ray 0 0 = 0 ∧ v_ray 0 1 = 0 ∧ v_ray 0 2 = 2 * Ω_W 0 ∧ v_ray 0 3 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [v_ray, hray0, hΨW0_eq]
    dsimp only [F_lim]
    rw [hρ0_val, hq_ray0, hz_ax_1, hray0]
    simp only [Fin.sum_univ_four, hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2,
      mul_zero, zero_mul, add_zero, zero_add]
    rw [hh0_inv_row2 2]
    simp only [↓reduceIte]
    have hFEK01_ne : ekConformalF G_tw.M 0 1 ≠ 0 :=
      ne_of_gt (by
        unfold ekConformalF ekPolarSig2 ekWeylR0
        have hr1 : Real.sqrt ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = 1 := by norm_num
        dsimp only []; rw [hr1]
        have hM : 0 < G_tw.M := G_tw.M_pos
        positivity)
    have hΩ0_ne : Ω_W 0 ≠ 0 := ne_of_gt hΩW0_pos
    have hh33_ne : h 0 3 3 ≠ 0 := ne_of_gt hh0_33_pos
    rw [hh0_33_eq] at hh33_ne ⊢
    field_simp [hFEK01_ne, hΩ0_ne, hh33_ne]
    ring
  have hev_conf : (fun s => conformalRatio3 S A E_col G_tw D_out W_pot (q_ray s)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      F_lim := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with s hs
    unfold conformalRatio3
    dsimp only [F_lim]
    rw [hinv_ray_eq s hs]
  refine ⟨δ₀, q_ray, hδ₀_pos, fun s hs => (hray_off s hs).2, ?_⟩
  rw [← hF_lim_0]
  exact (hF_lim_ca.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_conf.symm

/-- **Global Conformal Ratio Determination (`Φ_conf ≡ 1` on `offAxisQ4 S A`)**:
Combining local constancy on `{Φ_conf > 0}` (`conformalRatio_locally_const_on_pos4`), continuity on
connected `offAxisQ4 S A` (`isConnected_offAxisQ4`), and symmetry-axis calibration `Φ_conf → 1`
(`conformalRatio_tendsto_one_at_axis4`) proves `conformalRatio3 ≡ 1` everywhere off-axis. -/
theorem conformal_ratio_eq_one_off_axis4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    ∀ q ∈ offAxisQ4 S A, conformalRatio3 S A E_col G_tw D_out W_pot q = 1 := by
  let Φ_conf := conformalRatio3 S A E_col G_tw D_out W_pot
  have hΦ_cont : ContinuousOn Φ_conf (offAxisQ4 S A) :=
    (contDiffOn_conformalRatio3 S A E_col G_tw D_out W_pot).continuousOn
  obtain ⟨δ₀, q_ray, hδ₀_pos, hray_off, hray_lim⟩ :=
    conformalRatio_tendsto_one_at_axis4 S A E_col G_tw D_out W_pot
  -- Pick one `s_* ∈ (0, δ₀)` where `0 < Φ_conf (q_ray s_*)`:
  have hev_pos : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      s ∈ Set.Ioo (0 : ℝ) δ₀ ∧ 0 < Φ_conf (q_ray s) :=
    Filter.eventually_and.mpr
      ⟨Ioo_mem_nhdsGT hδ₀_pos, hray_lim.eventually (lt_mem_nhds zero_lt_one)⟩
  obtain ⟨s_star, hs_Ioo, hΦ_pos_star⟩ := hev_pos.exists
  let q_star : Vec3 := q_ray s_star
  have hq_star_off : q_star ∈ offAxisQ4 S A := hray_off s_star hs_Ioo
  let c_star : ℝ := Φ_conf q_star
  have hc_star_pos : 0 < c_star := hΦ_pos_star
  -- Clopen decomposition of connected `offAxisQ4 S A`:
  let U₁ : Set Vec3 := {q ∈ offAxisQ4 S A | Φ_conf q = c_star}
  let U₂ : Set Vec3 := {q ∈ offAxisQ4 S A | Φ_conf q ≠ c_star}
  have hU₂_open : IsOpen U₂ :=
    hΦ_cont.isOpen_inter_preimage (isOpen_offAxisQ4 S A) isOpen_compl_singleton
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_forall_mem_open]
    intro q ⟨hq_off, hΦ_q⟩
    have hq_pos : 0 < Φ_conf q := by rw [hΦ_q]; exact hc_star_pos
    obtain ⟨V_q, hVq_open, hq_Vq, hVq_eq⟩ :=
      conformalRatio_locally_const_on_pos4 S A E_col G_tw D_out W_pot hq_off hq_pos
    refine ⟨V_q ∩ offAxisQ4 S A, ?_, hVq_open.inter (isOpen_offAxisQ4 S A), ⟨hq_Vq, hq_off⟩⟩
    intro q' ⟨hq'_Vq, hq'_off⟩
    exact ⟨hq'_off, (hVq_eq q' ⟨hq'_Vq, hq'_off⟩).trans hΦ_q⟩
  have hall_eq_c : ∀ q ∈ offAxisQ4 S A, Φ_conf q = c_star := by
    intro q hq
    by_contra hne
    have hne₁ : (offAxisQ4 S A ∩ U₁).Nonempty := ⟨q_star, hq_star_off, hq_star_off, rfl⟩
    have hne₂ : (offAxisQ4 S A ∩ U₂).Nonempty := ⟨q, hq, hq, hne⟩
    have hcov : offAxisQ4 S A ⊆ U₁ ∪ U₂ := fun y hy => by
      by_cases h : Φ_conf y = c_star
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    obtain ⟨y_c, _, hy₁, hy₂⟩ :=
      (isConnected_offAxisQ4 S A E_col D_out).2 U₁ U₂ hU₁_open hU₂_open hcov hne₁ hne₂
    exact hy₂.2 hy₁.2
  -- Identify `c_star = 1` via `hray_lim`:
  have hev_const : (fun s => Φ_conf (q_ray s)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => c_star := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with s hs using hall_eq_c (q_ray s) (hray_off s hs)
  have hc_eq_1 : c_star = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev_const.symm) hray_lim
  intro q hq
  exact (hall_eq_c q hq).trans hc_eq_1

/-- **Complete 4D Off-Axis Contravariant Weyl Metric Inner Products**:
Everywhere on `offAxisExterior4 S A`, `g⁻¹(dρ_4, dρ_4) = g⁻¹(dz_4, dz_4) = 1 / ekConformalF M ρ_4 z_4 > 0`
and `g⁻¹(dρ_4, dz_4) = 0`. -/
theorem offAxis_invGradInner_eq_inv_ekConformalF4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    (G_tw : GlobalAxialTwistData4 S A E_col)
    (D_out : OuterAlignedBochnerData4 S A)
    (W_pot : WeylConjugatePotentialData4 S A E_col G_tw D_out) :
    let S₀ := S.toExterior
    let ρ_4 := weylRho4 S A
    let z_4 := weylZ4 S A E_col G_tw D_out W_pot
    ∀ x ∈ offAxisExterior4 S A,
      invGradInner4 S₀.g ρ_4 ρ_4 x = 1 / ekConformalF G_tw.M (ρ_4 x) (z_4 x) ∧
      invGradInner4 S₀.g z_4 z_4 x = 1 / ekConformalF G_tw.M (ρ_4 x) (z_4 x) ∧
      invGradInner4 S₀.g ρ_4 z_4 x = 0 := by
  intro S₀ ρ_4 z_4 x hx
  let q := spatialProj4 x
  have hq_off : q ∈ offAxisQ4 S A := hx
  let x0 := spacetimePoint4 0 q
  have hx0_off : x0 ∈ offAxisExterior4 S A := hq_off
  have hst : x = stationaryFlow4 (x 0) x0 := by
    ext μ; cases μ using Fin.cases <;>
      simp only [x0, q, stationaryFlow4, spacetimePoint4, spatialProj4,
        Fin.cases_zero, Fin.cases_succ, zero_add]
  have hz4_off : ContDiffOn ℝ (⊤ : ℕ∞) z_4 (offAxisExterior4 S A) :=
    (contDiffOn_weylZ4 S A E_col G_tw D_out W_pot).mono fun _ hw => hw.1
  have hst_ρρ : invGradInner4 S₀.g ρ_4 ρ_4 x = invGradInner4 S₀.g ρ_4 ρ_4 x0 := by
    conv_lhs => rw [hst]
    exact invGradInner4_stationary_eq S (isOpen_offAxisExterior4 S A)
      (fun _ hw => S₀.Q_sub_Ω₃ hw.1) (fun _ _ hw => hw)
      (contDiffOn_weylRho4 S A) (contDiffOn_weylRho4 S A)
      (fun _ _ => rfl) (fun _ _ => rfl) (x 0) hx0_off
  have hst_zz : invGradInner4 S₀.g z_4 z_4 x = invGradInner4 S₀.g z_4 z_4 x0 := by
    conv_lhs => rw [hst]
    exact invGradInner4_stationary_eq S (isOpen_offAxisExterior4 S A)
      (fun _ hw => S₀.Q_sub_Ω₃ hw.1) (fun _ _ hw => hw)
      hz4_off hz4_off (fun _ _ => rfl) (fun _ _ => rfl) (x 0) hx0_off
  have hst_ρz : invGradInner4 S₀.g ρ_4 z_4 x = invGradInner4 S₀.g ρ_4 z_4 x0 := by
    conv_lhs => rw [hst]
    exact invGradInner4_stationary_eq S (isOpen_offAxisExterior4 S A)
      (fun _ hw => S₀.Q_sub_Ω₃ hw.1) (fun _ _ hw => hw)
      (contDiffOn_weylRho4 S A) hz4_off (fun _ _ => rfl) (fun _ _ => rfl) (x 0) hx0_off
  obtain ⟨C⟩ := exists_local_circular_block_chart4 S A hq_off.1 hq_off.2
  obtain ⟨_, hinv_C, _⟩ := localCircular_invGradInner_props4 S A E_col G_tw D_out W_pot C
  obtain ⟨h_ρz0, h_zz0, _⟩ := hinv_C 0 (zero_mem_openBox4_chart C.δ_pos)
  rw [C.Ψ_zero] at h_ρz0 h_zz0
  have hconf1 := conformal_ratio_eq_one_off_axis4 S A E_col G_tw D_out W_pot q hq_off
  unfold conformalRatio3 at hconf1
  have hρ_x : ρ_4 x = ρ_4 x0 := rfl
  have hz_x : z_4 x = W_pot.z_Weyl q := rfl
  have hρ_pos : 0 < ρ_4 x0 :=
    Real.sqrt_pos.mpr
      (((A.spacelike_and_orbit_area_pos_off_axis _
        ((mem_stationaryCylinder4_spacetimePoint4 S₀.Q 0 q).mpr hq_off.1)).2.2 hq_off.2).2)
  have hFEK_ne : ekConformalF G_tw.M (ρ_4 x0) (W_pot.z_Weyl q) ≠ 0 :=
    ne_of_gt (ekConformalF_pos G_tw.M_pos hρ_pos (W_pot.z_Weyl q))
  have hval_ρρ : invGradInner4 S₀.g ρ_4 ρ_4 x0 =
      1 / ekConformalF G_tw.M (ρ_4 x0) (W_pot.z_Weyl q) := by
    field_simp [hFEK_ne]; linarith [hconf1]
  rw [hst_ρρ, hst_zz, hst_ρz, h_zz0, h_ρz0, hval_ρρ, ← hρ_x, ← hz_x]
  exact ⟨rfl, rfl, rfl⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
