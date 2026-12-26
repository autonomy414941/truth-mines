module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.WeylMazurGlobalUniqueness4

/-! # Off-axis connectedness, frame dragging and the Kerr–Schild pullback -/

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
lemma isConnected_punctured_rot23Box4 {δ : ℝ} (hδ : 0 < δ) :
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
  obtain ⟨δ₀, hδ₀_pos, _, hB₀_sub_C, hΦ_maps_Vq⟩ :=
    C.exists_box_mapsTo (isOpen_stationaryCylinder4 C.V_q_open)
      ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr C.q₀_mem_V_q)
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
      have hρd := (hρc_cd.differentiableOn (by simp)).differentiableAt (hU₂_open.mem_nhds hp)
      have hzd := (hzc_cd.differentiableOn (by simp)).differentiableAt (hU₂_open.mem_nhds hp)
      have hqW := isOpen_weylHalfPlane.mem_nhds (hmaps_W hp)
      obtain ⟨hchain_u0, hchain_u1⟩ := pderiv2_comp_pair2
        (((contDiffOn_ekErnstU G_tw.M_pos W_pot.a_W).differentiableOn (by simp)).differentiableAt hqW)
        hρd hzd
      obtain ⟨hchain_ω0, hchain_ω1⟩ := pderiv2_comp_pair2
        (((contDiffOn_ekOmega G_tw.M_pos W_pot.a_W).differentiableOn (by simp)).differentiableAt hqW)
        hρd hzd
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

lemma det_fin4_eq4 (A : Matrix (Fin 4) (Fin 4) ℝ) :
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

lemma ricci4_congr_open4 {g₁ g₂ : Sym2Field4} {U : Set Vec4}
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

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
