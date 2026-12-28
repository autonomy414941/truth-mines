module

public import TruthMines.Results.VacuumShrinkingEndContinuation.ThickenedSyncPatch

@[expose] public section

noncomputable section

open Filter Matrix Set Topology MeasureTheory
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-- If `g4` is Lorentzian at `x ∈ U`, `u` is unit timelike (`g(u, u) = -1`), `v` is nonzero
causal in the `u`-future cone (`g(v, v) ≤ 0`, `g(v, u) ≤ 0`, `v ≠ 0`), and `w` is strictly
timelike in the `u`-future cone (`g(w, w) < 0`, `g(w, u) ≤ 0`), then `g(v, w) < 0`. -/
lemma lorentzian_same_cone_timelike_neg {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {x : SpacetimePt4} (hx : x ∈ U)
    {u v w : Fin 4 → ℝ}
    (hu : dotProduct u ((g4 x).mulVec u) = -1)
    (hv_ne : v ≠ 0)
    (hv_c : dotProduct v ((g4 x).mulVec v) ≤ 0)
    (hv_u : dotProduct v ((g4 x).mulVec u) ≤ 0)
    (hw_t : dotProduct w ((g4 x).mulVec w) < 0)
    (hw_u : dotProduct w ((g4 x).mulVec u) ≤ 0) :
    dotProduct v ((g4 x).mulVec w) < 0 := by
  obtain ⟨E, hE_unit, hE0, _, _, hEtgE, _⟩ := exists_adaptedLorentzianFrame4 hlor hx hu
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  let a : Fin 4 → ℝ := E⁻¹.mulVec v
  let b : Fin 4 → ℝ := E⁻¹.mulVec w
  have hva : v = E.mulVec a := by
    dsimp only [a]; rw [Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
  have hwb : w = E.mulVec b := by
    dsimp only [b]; rw [Matrix.mulVec_mulVec, hEEinv, Matrix.one_mulVec]
  have hu_frame : u = E.mulVec (fun k => if k = 0 then 1 else 0) := by
    ext α; simpa [Matrix.mulVec, dotProduct] using (hE0 α).symm
  have hbilin : ∀ p q : Fin 4 → ℝ,
      dotProduct (E.mulVec p) ((g4 x).mulVec (E.mulVec q)) =
        -(p 0 * q 0) + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 := by
    intro p q
    have h1 : dotProduct (E.mulVec p) ((g4 x).mulVec (E.mulVec q)) =
        dotProduct p ((Eᵀ * g4 x * E).mulVec q) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]; ring
    rw [h1, hEtgE]
    simp only [minkowskiMetric4, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Fin.sum_univ_four]
    norm_num
  have ha_c : -(a 0 * a 0) + a 1 * a 1 + a 2 * a 2 + a 3 * a 3 ≤ 0 := by
    have h := hv_c; rwa [hva, hbilin] at h
  have ha_0 : 0 ≤ a 0 := by
    have h := hv_u; rw [hva, hu_frame, hbilin] at h; norm_num at h; linarith
  have hb_t : -(b 0 * b 0) + b 1 * b 1 + b 2 * b 2 + b 3 * b 3 < 0 := by
    have h := hw_t; rwa [hwb, hbilin] at h
  have hb_0 : 0 ≤ b 0 := by
    have h := hw_u; rw [hwb, hu_frame, hbilin] at h; norm_num at h; linarith
  have ha0_pos : 0 < a 0 := by
    rcases lt_or_eq_of_le ha_0 with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at ha_c
      have h1 : a 1 = 0 := by nlinarith [mul_self_nonneg (a 2), mul_self_nonneg (a 3)]
      have h2 : a 2 = 0 := by nlinarith [mul_self_nonneg (a 1), mul_self_nonneg (a 3)]
      have h3 : a 3 = 0 := by nlinarith [mul_self_nonneg (a 1), mul_self_nonneg (a 2)]
      apply hv_ne; rw [hva]
      have ha_zero : a = 0 := by ext i; fin_cases i <;> simp [heq.symm, h1, h2, h3]
      rw [ha_zero, Matrix.mulVec_zero]
  have hb0_pos : 0 < b 0 := by
    nlinarith [mul_self_nonneg (b 1), mul_self_nonneg (b 2), mul_self_nonneg (b 3)]
  rw [hva, hwb, hbilin]
  have hcs : (a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 ≤
      (a 1 * a 1 + a 2 * a 2 + a 3 * a 3) * (b 1 * b 1 + b 2 * b 2 + b 3 * b 3) := by
    nlinarith [sq_nonneg (a 1 * b 2 - a 2 * b 1),
      sq_nonneg (a 1 * b 3 - a 3 * b 1),
      sq_nonneg (a 2 * b 3 - a 3 * b 2)]
  have hprod_lt : (a 1 * a 1 + a 2 * a 2 + a 3 * a 3) * (b 1 * b 1 + b 2 * b 2 + b 3 * b 3) <
      (a 0 * b 0) ^ 2 := by
    by_cases ha_sp0 : a 1 * a 1 + a 2 * a 2 + a 3 * a 3 = 0
    · rw [ha_sp0, zero_mul]; exact sq_pos_of_pos (mul_pos ha0_pos hb0_pos)
    · have ha_sp_nn : 0 ≤ a 1 * a 1 + a 2 * a 2 + a 3 * a 3 :=
        add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
      have ha_sp_pos : 0 < a 1 * a 1 + a 2 * a 2 + a 3 * a 3 :=
        lt_of_le_of_ne ha_sp_nn (Ne.symm ha_sp0)
      have h1 : (a 1 * a 1 + a 2 * a 2 + a 3 * a 3) * (b 1 * b 1 + b 2 * b 2 + b 3 * b 3) <
          (a 1 * a 1 + a 2 * a 2 + a 3 * a 3) * (b 0 * b 0) :=
        mul_lt_mul_of_pos_left (by linarith) ha_sp_pos
      have h2 : (a 1 * a 1 + a 2 * a 2 + a 3 * a 3) * (b 0 * b 0) ≤
          (a 0 * a 0) * (b 0 * b 0) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_self_nonneg _)
      calc (a 1 * a 1 + a 2 * a 2 + a 3 * a 3) * (b 1 * b 1 + b 2 * b 2 + b 3 * b 3)
          < (a 0 * a 0) * (b 0 * b 0) := lt_of_lt_of_le h1 h2
        _ = (a 0 * b 0) ^ 2 := by ring
  have hlt_sq : (a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 < (a 0 * b 0) ^ 2 :=
    lt_of_le_of_lt hcs hprod_lt
  have habs : |a 1 * b 1 + a 2 * b 2 + a 3 * b 3| < a 0 * b 0 := by
    rw [← sq_abs] at hlt_sq
    exact (sq_lt_sq₀ (abs_nonneg _) (mul_pos ha0_pos hb0_pos).le).mp hlt_sq
  linarith [(abs_lt.mp habs).2]

/-- **Past-Closed Time-Oriented Local Isometry `(U, ψ)` on `S.P` (`SyncPastLocalIsometry4`)**. -/
structure SyncPastLocalIsometry4 {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    (U : Set SpacetimePt4) (ψ : SpacetimePt4 → M) : Prop where
  hU_open : IsOpen U
  hU_sub_P : U ⊆ S.P
  hP_old_sub : S.P_old ⊆ U
  heq_old : ∀ z ∈ S.P_old, ψ z = Φ (D.tipToConeMap z)
  hpast_closed :
    ∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      S.u_base < u₁ → u₁ ≤ u₂ →
      IsSyncTimeCausalCurve4 T.g_sync S.P u₁ u₂ γ →
      mkSpacetimePt4 u₂ (γ u₂) ∈ U →
      ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u (γ u) ∈ U
  hchart_iso :
    ∀ z ∈ U, ∃ (e : OpenPartialHomeomorph M SpacetimePt4) (V : Set SpacetimePt4),
      e ∈ dev.atlas.charts ∧
      IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      MapsTo ψ V e.source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (e ∘ ψ) V ∧
      (∀ w ∈ V, T.g_sync w = pullbackSym2Field4 (dev.gChart e) (e ∘ ψ) w) ∧
      (∀ w ∈ V,
        dotProduct (fun μ => pderivE4 0 (fun q => e (ψ q) μ) w)
          ((dev.gChart e (e (ψ w))).mulVec (dev.timeVec e (e (ψ w)))) < 0)

/-- Vertical downward closure of any `SyncPastLocalIsometry4` down to `S.u_base`, and truncated
causal past containment `S.truncSyncPast4 z ⊆ U` whenever `z ∈ U`. -/
lemma SyncPastLocalIsometry4.vert_down_and_truncPast_sub
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ) :
    (∀ z ∈ U, ∀ u ∈ Ioc S.u_base (z 0), mkSpacetimePt4 u (spatialPart4 z) ∈ U) ∧
    (∀ z ∈ U, S.truncSyncPast4 z ⊆ U) := by
  refine ⟨?_, ?_⟩
  · intro z hz u hu
    let γ : ℝ → Vec3 := fun _ => spatialPart4 z
    have hγ : IsSyncTimeCausalCurve4 T.g_sync S.P u (z 0) γ := by
      refine ⟨hu.2, fun r hr => S.hvert_down_P z (hUψ.hU_sub_P hz) r ⟨lt_of_lt_of_le hu.1 hr.1, hr.2⟩,
        (LipschitzWith.const' (spatialPart4 z)).lipschitzOnWith, ?_⟩
      refine Eventually.of_forall fun r _ => ?_
      dsimp only [γ]
      have hd0 : (fun i : Fin 3 => deriv (fun _ : ℝ => (spatialPart4 z) i) r) = 0 := by
        ext i; simp
      rw [hd0, Matrix.mulVec_zero, dotProduct_zero]
      norm_num
    have hz_end : mkSpacetimePt4 (z 0) (γ (z 0)) ∈ U := by
      dsimp only [γ]; rw [mkSpacetimePt4_eta]; exact hz
    exact hUψ.hpast_closed hu.1 hu.2 hγ hz_end u ⟨le_rfl, hu.2⟩
  · intro z hz w hw
    rw [S.htruncPast_def z] at hw
    obtain ⟨_hw_P, hu_ge, hu_le, γ, hγ, hγ_lo, hγ_hi⟩ := hw
    have hu_gt_base : S.u_base < w 0 := lt_of_lt_of_le S.hu_base_lt_slice hu_ge
    have hz_end : mkSpacetimePt4 (z 0) (γ (z 0)) ∈ U := by
      rw [hγ_hi, mkSpacetimePt4_eta]; exact hz
    have hmem := hUψ.hpast_closed hu_gt_base hu_le hγ hz_end (w 0) ⟨le_rfl, hu_le⟩
    rwa [hγ_lo, mkSpacetimePt4_eta] at hmem

/-- Continuity of `ψ` on `U` and non-vanishing Jacobian determinant in any covering atlas chart. -/
lemma SyncPastLocalIsometry4.continuousAt_and_any_chart
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ) {z : SpacetimePt4} (hz : z ∈ U) :
    ContinuousAt ψ z ∧
    ∀ e ∈ dev.atlas.charts, ψ z ∈ e.source →
      ∃ V : Set SpacetimePt4,
        IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
        MapsTo ψ V e.source ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (e ∘ ψ) V ∧
        (∀ w ∈ V, T.g_sync w = pullbackSym2Field4 (dev.gChart e) (e ∘ ψ) w) ∧
        (∀ w ∈ V, IsUnit (jacMatrix4 (e ∘ ψ) w).det) ∧
        (∀ w ∈ V,
          dotProduct (fun μ => pderivE4 0 (fun q => e (ψ q) μ) w)
            ((dev.gChart e (e (ψ w))).mulVec (dev.timeVec e (e (ψ w)))) < 0) := by
  obtain ⟨e₁, V₁, he₁, hV₁_open, hz_V₁, hV₁_sub, hmaps₁, hcd₁, hiso₁, htime₁⟩ :=
    hUψ.hchart_iso z hz
  have hcont_z : ContinuousAt ψ z := by
    have hce : ContinuousAt (e₁ ∘ ψ) z :=
      (hcd₁.continuousOn).continuousAt (hV₁_open.mem_nhds hz_V₁)
    have hcs : ContinuousAt e₁.symm ((e₁ ∘ ψ) z) :=
      e₁.continuousOn_symm.continuousAt (e₁.open_target.mem_nhds (e₁.map_source (hmaps₁ hz_V₁)))
    have hev : (fun w => e₁.symm ((e₁ ∘ ψ) w)) =ᶠ[nhds z] ψ := by
      filter_upwards [hV₁_open.mem_nhds hz_V₁] with w hw
      exact e₁.left_inv (hmaps₁ hw)
    have ht : Tendsto (fun w => e₁.symm ((e₁ ∘ ψ) w)) (nhds z) (nhds (e₁.symm ((e₁ ∘ ψ) z))) :=
      hcs.tendsto.comp hce.tendsto
    rw [show e₁.symm ((e₁ ∘ ψ) z) = ψ z from e₁.left_inv (hmaps₁ hz_V₁)] at ht
    exact ht.congr' hev
  refine ⟨hcont_z, fun e₂ he₂ hψz₂ => ?_⟩
  let Ω₁₂ : Set SpacetimePt4 := e₁.symm ⁻¹' e₂.source ∩ e₁.target
  have hΩ₁₂_open : IsOpen Ω₁₂ := by
    dsimp only [Ω₁₂]; rw [Set.inter_comm]
    exact e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
  let V : Set SpacetimePt4 := V₁ ∩ (e₁ ∘ ψ) ⁻¹' Ω₁₂
  have hV_open : IsOpen V :=
    hcd₁.continuousOn.isOpen_inter_preimage hV₁_open hΩ₁₂_open
  have hz_V : z ∈ V := by
    refine ⟨hz_V₁, ⟨?_, e₁.map_source (hmaps₁ hz_V₁)⟩⟩
    change e₁.symm (e₁ (ψ z)) ∈ e₂.source
    rw [e₁.left_inv (hmaps₁ hz_V₁)]; exact hψz₂
  have hV_sub : V ⊆ U := Subset.trans Set.inter_subset_left hV₁_sub
  have hmaps₂ : MapsTo ψ V e₂.source := by
    intro w hw
    have h1 : e₁.symm (e₁ (ψ w)) ∈ e₂.source := hw.2.1
    rwa [e₁.left_inv (hmaps₁ hw.1)] at h1
  have hcomp_eq : ∀ w ∈ V, (e₂ ∘ ψ) w = (e₂ ∘ e₁.symm) ((e₁ ∘ ψ) w) := fun w hw => by
    dsimp only [Function.comp_apply]; rw [e₁.left_inv (hmaps₁ hw.1)]
  have hcd₂ : ContDiffOn ℝ (⊤ : ℕ∞) (e₂ ∘ ψ) V :=
    ((dev.atlas.contDiff_transition e₁ he₁ e₂ he₂).comp (hcd₁.mono Set.inter_subset_left)
      (fun _ hw => hw.2)).congr hcomp_eq
  have hiso₂ : ∀ w ∈ V, T.g_sync w = pullbackSym2Field4 (dev.gChart e₂) (e₂ ∘ ψ) w := by
    intro w hw
    have hev : (e₂ ∘ ψ) =ᶠ[nhds w] ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ ψ)) := by
      filter_upwards [hV_open.mem_nhds hw] with y hy using hcomp_eq y hy
    have hd_f₁ : DifferentiableAt ℝ (e₁ ∘ ψ) w :=
      (hcd₁.contDiffAt (hV₁_open.mem_nhds hw.1)).differentiableAt (by simp)
    have hd_tr : DifferentiableAt ℝ (e₂ ∘ e₁.symm) ((e₁ ∘ ψ) w) :=
      ((dev.atlas.contDiff_transition e₁ he₁ e₂ he₂).contDiffAt
        (hΩ₁₂_open.mem_nhds hw.2)).differentiableAt (by simp)
    have hJ_eq : jacMatrix4 (e₂ ∘ ψ) w = jacMatrix4 ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ ψ)) w := by
      ext μ α
      exact pderivE4_eq_of_eventuallyEq α
        (hev.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)
    have hpb_congr : pullbackSym2Field4 (dev.gChart e₂) (e₂ ∘ ψ) w =
        pullbackSym2Field4 (dev.gChart e₂) ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ ψ)) w := by
      rw [pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul,
        hJ_eq, show (e₂ ∘ ψ) w = ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ ψ)) w from hcomp_eq w hw]
    rw [hpb_congr, ← pullbackSym2Field4_comp (dev.gChart e₂) hd_tr hd_f₁, hiso₁ w hw.1]
    have hg_tr : dev.gChart e₁ ((e₁ ∘ ψ) w) =
        pullbackSym2Field4 (dev.gChart e₂) (e₂ ∘ e₁.symm) ((e₁ ∘ ψ) w) := by
      ext α β
      rw [dev.transform_g e₁ he₁ e₂ he₂ ((e₁ ∘ ψ) w) hw.2 α β]
      rfl
    rw [pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul, hg_tr]
  have hunit₂ : ∀ w ∈ V, IsUnit (jacMatrix4 (e₂ ∘ ψ) w).det := by
    intro w hw
    rw [isUnit_iff_ne_zero]
    intro hdet0
    have hg_det := congrArg Matrix.det (hiso₂ w hw)
    rw [pullbackSym2Field4_eq_matrix_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hdet0, zero_mul, zero_mul] at hg_det
    have hw_sync : w ∈ T.U_sync := S.hP_sub_sync (hUψ.hU_sub_P (hV_sub hw))
    exact (T.hg_sync_vac.lorentzian.det_neg w hw_sync).ne hg_det
  have htime₂ : ∀ w ∈ V,
      dotProduct (fun μ => pderivE4 0 (fun q => e₂ (ψ q) μ) w)
        ((dev.gChart e₂ (e₂ (ψ w))).mulVec (dev.timeVec e₂ (e₂ (ψ w)))) < 0 := by
    intro w hw
    have hev : (e₂ ∘ ψ) =ᶠ[nhds w] ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ ψ)) := by
      filter_upwards [hV_open.mem_nhds hw] with y hy using hcomp_eq y hy
    have hd_f₁ : DifferentiableAt ℝ (e₁ ∘ ψ) w :=
      (hcd₁.contDiffAt (hV₁_open.mem_nhds hw.1)).differentiableAt (by simp)
    have hd_tr : DifferentiableAt ℝ (e₂ ∘ e₁.symm) ((e₁ ∘ ψ) w) :=
      ((dev.atlas.contDiff_transition e₁ he₁ e₂ he₂).contDiffAt
        (hΩ₁₂_open.mem_nhds hw.2)).differentiableAt (by simp)
    have hv₂_eq : ∀ μ : Fin 4,
        pderivE4 0 (fun q => e₂ (ψ q) μ) w =
          ∑ α : Fin 4, pderivE4 α (fun y => e₂ (e₁.symm y) μ) ((e₁ ∘ ψ) w) *
            pderivE4 0 (fun q => e₁ (ψ q) α) w := by
      intro μ
      rw [show pderivE4 0 (fun q => e₂ (ψ q) μ) w =
          pderivE4 0 (fun q => ((e₂ ∘ e₁.symm) ((e₁ ∘ ψ) q)) μ) w from
        pderivE4_eq_of_eventuallyEq 0
          (hev.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)]
      have hchain := jacMatrix4_comp hd_tr hd_f₁
      have hentry := congrFun (congrFun hchain μ) 0
      simpa [jacMatrix4, Matrix.mul_apply] using hentry
    have heq_pair :
        dotProduct (fun μ => pderivE4 0 (fun q => e₂ (ψ q) μ) w)
          ((dev.gChart e₂ (e₂ (ψ w))).mulVec (dev.timeVec e₂ (e₂ (ψ w)))) =
        dotProduct (fun α => pderivE4 0 (fun q => e₁ (ψ q) α) w)
          ((dev.gChart e₁ (e₁ (ψ w))).mulVec (dev.timeVec e₁ (e₁ (ψ w)))) := by
      have hx₁ : e₂ (ψ w) = e₂ (e₁.symm (e₁ (ψ w))) := hcomp_eq w hw
      have hx₁_mem : e₁ (ψ w) ∈ Ω₁₂ := hw.2
      unfold Matrix.mulVec
      unfold dotProduct
      simp only [Fin.sum_univ_four]
      rw [hv₂_eq 0, hv₂_eq 1, hv₂_eq 2, hv₂_eq 3, hx₁,
        dev.transform_timeVec e₁ he₁ e₂ he₂ (e₁ (ψ w)) hx₁_mem 0,
        dev.transform_timeVec e₁ he₁ e₂ he₂ (e₁ (ψ w)) hx₁_mem 1,
        dev.transform_timeVec e₁ he₁ e₂ he₂ (e₁ (ψ w)) hx₁_mem 2,
        dev.transform_timeVec e₁ he₁ e₂ he₂ (e₁ (ψ w)) hx₁_mem 3]
      have hg := fun α β => dev.transform_g e₁ he₁ e₂ he₂ (e₁ (ψ w)) hx₁_mem α β
      simp only [Fin.sum_univ_four] at hg ⊢
      dsimp only [Function.comp_apply] at hg ⊢
      rw [hg 0 0, hg 0 1, hg 0 2, hg 0 3, hg 1 0, hg 1 1, hg 1 2, hg 1 3,
        hg 2 0, hg 2 1, hg 2 2, hg 2 3, hg 3 0, hg 3 1, hg 3 2, hg 3 3]
      ring1
    rw [heq_pair]
    exact htime₁ w hw.1
  exact ⟨V, hV_open, hz_V, hV_sub, hmaps₂, hcd₂, hiso₂, hunit₂, htime₂⟩

/-- **1D Unit Timelike Geodesic Equation for Vertical Lines under `SyncPastLocalIsometry4`**. -/
lemma SyncPastLocalIsometry4.vertical_geodesic_at
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ)
    {u : ℝ} {x : Vec3} (hz : mkSpacetimePt4 u x ∈ U)
    {e : OpenPartialHomeomorph M SpacetimePt4} (he : e ∈ dev.atlas.charts)
    (hψz : ψ (mkSpacetimePt4 u x) ∈ e.source) :
    ∃ δ > 0,
      (∀ r ∈ Ioo (u - δ) (u + δ),
        mkSpacetimePt4 r x ∈ U ∧ ψ (mkSpacetimePt4 r x) ∈ e.source) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun r => e (ψ (mkSpacetimePt4 r x))) (Ioo (u - δ) (u + δ)) ∧
      ∀ r ∈ Ioo (u - δ) (u + δ),
        let q := fun τ => e (ψ (mkSpacetimePt4 τ x))
        let v : Fin 4 → ℝ := fun α => deriv (fun τ => q τ α) r
        dotProduct v ((dev.gChart e (q r)).mulVec v) = -1 ∧
        dotProduct v ((dev.gChart e (q r)).mulVec (dev.timeVec e (q r))) < 0 ∧
        ∀ ρ : Fin 4,
          deriv (deriv (fun τ => q τ ρ)) r +
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 (dev.gChart e) (q r) ρ α β * v α * v β = 0 := by
  obtain ⟨_, hchart⟩ := hUψ.continuousAt_and_any_chart hz
  obtain ⟨V, hV_open, hz_V, hV_sub, hmaps, hcd, hiso, hunit, htime⟩ := hchart e he hψz
  obtain ⟨δ, hδ_pos, hball_V⟩ := Metric.isOpen_iff.mp hV_open (mkSpacetimePt4 u x) hz_V
  have hline_V : ∀ r ∈ Ioo (u - δ) (u + δ), mkSpacetimePt4 r x ∈ V := by
    intro r hr
    apply hball_V
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖mkSpacetimePt4 r x - mkSpacetimePt4 u x‖ = |r - u| := by
      have hsq : ‖mkSpacetimePt4 r x - mkSpacetimePt4 u x‖ ^ 2 = (r - u) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have h0 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 0 = r - u := rfl
        have h1 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 1 = 0 := by
          change x 0 - x 0 = 0; ring
        have h2 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 2 = 0 := by
          change x 1 - x 1 = 0; ring
        have h3 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 3 = 0 := by
          change x 2 - x 2 = 0; ring
        rw [h0, h1, h2, h3]; simp [Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (hsq.trans (sq_abs _).symm)
    rw [hnorm, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hline_cd : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => mkSpacetimePt4 r x) := by
    have heq : (fun r : ℝ => mkSpacetimePt4 r x) =
        fun r => mkSpacetimePt4 0 x + r • basisE4 0 := by
      funext r; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
    rw [heq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_deriv : ∀ (y : Vec3) (r : ℝ),
      HasDerivAt (fun τ : ℝ => mkSpacetimePt4 τ y) (basisE4 0) r := by
    intro y r
    have heq : (fun τ : ℝ => mkSpacetimePt4 τ y) =
        fun τ => mkSpacetimePt4 0 y + τ • basisE4 0 := by
      funext τ; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
    rw [heq]
    simpa using ((hasDerivAt_id r).smul_const (basisE4 0)).const_add (mkSpacetimePt4 0 y)
  refine ⟨δ, hδ_pos, fun r hr => ⟨hV_sub (hline_V r hr), hmaps (hline_V r hr)⟩,
    hcd.comp hline_cd.contDiffOn (fun r hr => hline_V r hr), fun r hr => ?_⟩
  let z_r := mkSpacetimePt4 r x
  have hzr_V : z_r ∈ V := hline_V r hr
  have hzr_sync : z_r ∈ T.U_sync := S.hP_sub_sync (hUψ.hU_sub_P (hV_sub hzr_V))
  let F : SpacetimePt4 → SpacetimePt4 := e ∘ ψ
  have hF_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F w μ) V :=
    fun μ => (coordCLM4 μ).contDiff.comp_contDiffOn hcd
  have hv_eq : ∀ w ∈ V, ∀ α : Fin 4,
      HasDerivAt (fun τ : ℝ => F (mkSpacetimePt4 τ (spatialPart4 w)) α)
        (pderivE4 0 (fun q => F q α) w) (w 0) := by
    intro w hw α
    have hw_eta : mkSpacetimePt4 (w 0) (spatialPart4 w) = w := mkSpacetimePt4_eta w
    have hd : DifferentiableAt ℝ (fun q => F q α) (mkSpacetimePt4 (w 0) (spatialPart4 w)) := by
      rw [hw_eta]
      exact ((hF_cd α).contDiffAt (hV_open.mem_nhds hw)).differentiableAt (by simp)
    have hc := hd.hasFDerivAt.comp_hasDerivAt (w 0) (hline_deriv (spatialPart4 w) (w 0))
    rwa [hw_eta] at hc
  intro q v
  have hv_val : ∀ α : Fin 4, v α = pderivE4 0 (fun p => F p α) z_r := by
    intro α
    have hsp : spatialPart4 z_r = x := spatialPart4_mkSpacetimePt4 r x
    have h0 : z_r 0 = r := mkSpacetimePt4_zero r x
    have hd := hv_eq z_r hzr_V α
    rw [hsp, h0] at hd
    exact hd.deriv
  have hunit_v : dotProduct v ((dev.gChart e (q r)).mulVec v) = -1 := by
    have hg00 : T.g_sync z_r 0 0 = -1 := (T.hg_sync_sync z_r hzr_sync).1
    rw [hiso z_r hzr_V, pullbackSym2Field4_eq_matrix_mul] at hg00
    have heq : dotProduct v ((dev.gChart e (q r)).mulVec v) =
        ((jacMatrix4 (e ∘ ψ) z_r)ᵀ * dev.gChart e ((e ∘ ψ) z_r) * jacMatrix4 (e ∘ ψ) z_r) 0 0 := by
      unfold Matrix.mulVec jacMatrix4
      unfold dotProduct
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        hv_val, Fin.sum_univ_four]
      dsimp only [q, F, z_r, Function.comp_apply]
      ring1
    rw [heq]; exact hg00
  have htime_v : dotProduct v ((dev.gChart e (q r)).mulVec (dev.timeVec e (q r))) < 0 := by
    have ht := htime z_r hzr_V
    have hveq : v = fun μ => pderivE4 0 (fun p => e (ψ p) μ) z_r := funext hv_val
    rw [hveq]; exact ht
  refine ⟨hunit_v, htime_v, fun ρ => ?_⟩
  have hd2 : deriv (deriv (fun τ => q τ ρ)) r =
      pderivE4 0 (fun w => pderivE4 0 (fun p => F p ρ) w) z_r := by
    have hev_d1 : deriv (fun τ => q τ ρ) =ᶠ[nhds r]
        fun τ => pderivE4 0 (fun p => F p ρ) (mkSpacetimePt4 τ x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with τ hτ
      have hw := hline_V τ hτ
      have hd := hv_eq (mkSpacetimePt4 τ x) hw ρ
      rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero] at hd
      exact hd.deriv
    rw [hev_d1.deriv_eq]
    have hd_outer : DifferentiableAt ℝ (fun w => pderivE4 0 (fun p => F p ρ) w) z_r := by
      have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pderivE4 0 (fun p => F p ρ) w) V :=
        ((ContinuousLinearMap.apply ℝ ℝ (basisE4 0)).contDiff.comp_contDiffOn
          ((hF_cd ρ).fderivWithin hV_open.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp))).congr
          fun w hw => by
            dsimp only [pderivE4, Function.comp_apply]
            rw [fderivWithin_of_isOpen hV_open hw]
            rfl
      exact (hcd1.contDiffAt (hV_open.mem_nhds hzr_V)).differentiableAt (by simp)
    exact (hd_outer.hasFDerivAt.comp_hasDerivAt r (hline_deriv x r)).deriv
  rw [hd2]
  have hmaps_t : MapsTo F V e.target := fun w hw => e.map_source (hmaps hw)
  have hchr_pb := christoffel4_pullback_eq e.open_target hV_open
    (fun α β => (dev.smooth_g e he α β).of_le (by simp))
    (dev.vacuum_g e he).lorentzian
    (fun μ => (hF_cd μ).of_le (by simp)) hmaps_t hunit hzr_V
  have hchr_sync0 : ∀ c : Fin 4,
      christoffel4 (pullbackSym2Field4 (dev.gChart e) F) z_r c 0 0 = 0 := by
    intro c
    have hev_entry : ∀ α β : Fin 4,
        (fun w => pullbackSym2Field4 (dev.gChart e) F w α β) =ᶠ[nhds z_r]
          fun w => T.g_sync w α β := by
      intro α β
      filter_upwards [hV_open.mem_nhds hzr_V] with w hw
      exact congrFun (congrFun (hiso w hw).symm α) β
    have hchr_eq : christoffel4 (pullbackSym2Field4 (dev.gChart e) F) z_r c 0 0 =
        christoffel4 T.g_sync z_r c 0 0 := by
      unfold christoffel4
      rw [(hiso z_r hzr_V).symm]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderivE4_eq_of_eventuallyEq 0 (hev_entry 0 σ),
        pderivE4_eq_of_eventuallyEq σ (hev_entry 0 0)]
    rw [hchr_eq]
    unfold christoffel4
    have h00_ev : (fun w => T.g_sync w 0 0) =ᶠ[nhds z_r] fun _ => (-1 : ℝ) := by
      filter_upwards [T.hU_sync_open.mem_nhds hzr_sync] with w hw
      exact (T.hg_sync_sync w hw).1
    have h0σ_ev : ∀ σ : Fin 4, pderivE4 0 (fun w => T.g_sync w 0 σ) z_r = 0 := by
      intro σ
      by_cases hσ0 : σ = 0
      · subst hσ0; rw [pderivE4_eq_of_eventuallyEq 0 h00_ev]; simp [pderivE4]
      · have hpos : 0 < σ.val := Nat.pos_of_ne_zero fun h => hσ0 (Fin.ext h)
        let i : Fin 3 := ⟨σ.val - 1, by omega⟩
        have hσi : σ = spatialIdx4 i := by ext; dsimp [i, spatialIdx4]; omega
        rw [hσi]
        have hev_i : (fun w => T.g_sync w 0 (spatialIdx4 i)) =ᶠ[nhds z_r] fun _ => (0 : ℝ) := by
          filter_upwards [T.hU_sync_open.mem_nhds hzr_sync] with w hw
          exact ((T.hg_sync_sync w hw).2 i).1
        rw [pderivE4_eq_of_eventuallyEq 0 hev_i]; simp [pderivE4]
    have hpd00 : ∀ σ : Fin 4, pderivE4 σ (fun w => T.g_sync w 0 0) z_r = 0 := by
      intro σ; rw [pderivE4_eq_of_eventuallyEq σ h00_ev]; simp [pderivE4]
    simp_rw [h0σ_ev, hpd00]; simp
  let A_vec : Fin 4 → ℝ := fun ρ' =>
    pderivE4 0 (fun y => jacMatrix4 F y ρ' 0) z_r +
      ∑ lam : Fin 4, ∑ μ : Fin 4,
        christoffel4 (dev.gChart e) (F z_r) ρ' lam μ *
          jacMatrix4 F z_r lam 0 * jacMatrix4 F z_r μ 0
  have hJinv_A : (jacMatrix4 F z_r)⁻¹.mulVec A_vec = 0 := by
    ext c
    have hc := hchr_pb c 0 0
    rw [hchr_sync0 c] at hc
    simpa [Matrix.mulVec, dotProduct, A_vec] using hc.symm
  have hA_zero : A_vec = 0 := by
    have hJJinv : jacMatrix4 F z_r * (jacMatrix4 F z_r)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (hunit z_r hzr_V)
    calc A_vec = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec A_vec := (Matrix.one_mulVec A_vec).symm
      _ = (jacMatrix4 F z_r * (jacMatrix4 F z_r)⁻¹).mulVec A_vec := by rw [hJJinv]
      _ = (jacMatrix4 F z_r).mulVec ((jacMatrix4 F z_r)⁻¹.mulVec A_vec) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hJinv_A, Matrix.mulVec_zero]
  have hρ := congrFun hA_zero ρ
  dsimp only [A_vec, jacMatrix4] at hρ
  simp_rw [Matrix.of_apply] at hρ
  simp_rw [hv_val]
  exact hρ

/-- **1D Local Chart Geodesic ODE Grönwall Uniqueness (`chart_geodesic_ode_unique_on_Icc`)**:
If `q₁, q₂ : ℝ → SpacetimePt4` are `C²` solutions of `q'' + Γ(g)(q)(q', q') = 0` on an open
interval `Ioo A B` containing `[c, d]` (`c ≤ d`), mapping `[c, d]` into a convex closed ball
`Metric.closedBall q₀ R_ball ⊆ Ω` inside an open domain `Ω` where `g` is `C^∞` Lorentzian, and
`q₁ w = q₂ w` and `deriv (q₁ · ρ) w = deriv (q₂ · ρ) w` at some `w ∈ [c, d]`, then
`q₁ r = q₂ r` for all `r ∈ [c, d]`. -/
private lemma chart_geodesic_ode_unique_on_Icc
    {g : Sym2Field4} {Ω : Set SpacetimePt4} (hΩ : IsOpen Ω)
    (hg_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g p α β) Ω)
    (hg_lor : IsLorentzianMetric4 g Ω)
    {q₀ : SpacetimePt4} {R_ball : ℝ}
    (hball_sub : Metric.closedBall q₀ R_ball ⊆ Ω)
    {A B c d : ℝ} (_hcd : c ≤ d) (hAc : A < c) (hdB : d < B)
    {q₁ q₂ : ℝ → SpacetimePt4}
    (hcd₁ : ContDiffOn ℝ 2 q₁ (Ioo A B))
    (hcd₂ : ContDiffOn ℝ 2 q₂ (Ioo A B))
    (hmaps₁ : ∀ r ∈ Icc c d, q₁ r ∈ Metric.closedBall q₀ R_ball)
    (hmaps₂ : ∀ r ∈ Icc c d, q₂ r ∈ Metric.closedBall q₀ R_ball)
    (hode₁ : ∀ r ∈ Ioo A B, ∀ ρ : Fin 4,
      deriv (deriv (fun τ => q₁ τ ρ)) r +
        ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g (q₁ r) ρ α β *
            deriv (fun τ => q₁ τ α) r * deriv (fun τ => q₁ τ β) r = 0)
    (hode₂ : ∀ r ∈ Ioo A B, ∀ ρ : Fin 4,
      deriv (deriv (fun τ => q₂ τ ρ)) r +
        ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g (q₂ r) ρ α β *
            deriv (fun τ => q₂ τ α) r * deriv (fun τ => q₂ τ β) r = 0)
    {w : ℝ} (hw : w ∈ Icc c d)
    (hq_w : q₁ w = q₂ w)
    (hv_w : ∀ ρ : Fin 4, deriv (fun τ => q₁ τ ρ) w = deriv (fun τ => q₂ τ ρ) w) :
    ∀ r ∈ Icc c d, q₁ r = q₂ r := by
  have hIcc_Ioo : Icc c d ⊆ Ioo A B := fun r hr =>
    ⟨lt_of_lt_of_le hAc hr.1, lt_of_le_of_lt hr.2 hdB⟩
  -- `christoffel4 g` is `C²` on `Ω`, hence bounded and Lipschitz on `closedBall q₀ R_ball`.
  have hchr_cd : ∀ ρ α β : Fin 4, ContDiffOn ℝ 2 (fun p => christoffel4 g p ρ α β) Ω :=
    (contDiffOn_christoffel4_and_riemann4 hΩ
      (fun α β => (hg_cd α β).of_le (by simp)) hg_lor).1
  let B_cb := Metric.closedBall q₀ R_ball
  have hB_comp : IsCompact B_cb := isCompact_closedBall q₀ R_ball
  have hB_conv : Convex ℝ B_cb := convex_closedBall q₀ R_ball
  have hB_ne : B_cb.Nonempty := ⟨q₁ w, hmaps₁ w hw⟩
  have hchr_sum_cont : ContinuousOn
      (fun p => ∑ ρ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (|christoffel4 g p ρ α β| + ‖fderiv ℝ (fun y => christoffel4 g y ρ α β) p‖)) B_cb := by
    refine continuousOn_finsetSum _ fun ρ _ => continuousOn_finsetSum _ fun α _ =>
      continuousOn_finsetSum _ fun β _ => ?_
    have hc1 : ContinuousOn (fun p => |christoffel4 g p ρ α β|) B_cb :=
      ((hchr_cd ρ α β).continuousOn.mono hball_sub).abs
    have hc2 : ContinuousOn (fun p => ‖fderiv ℝ (fun y => christoffel4 g y ρ α β) p‖) B_cb := by
      have hfd := (hchr_cd ρ α β).continuousOn_fderivWithin hΩ.uniqueDiffOn (by norm_num)
      refine (ContinuousOn.mono (fun p hp => ?_) hball_sub).norm
      have hev : ∀ᶠ y in nhds p,
          fderivWithin ℝ (fun z => christoffel4 g z ρ α β) Ω y =
            fderiv ℝ (fun z => christoffel4 g z ρ α β) y := by
        filter_upwards [hΩ.mem_nhds hp] with y hy using fderivWithin_of_isOpen hΩ hy
      exact ((hfd p hp).continuousAt (hΩ.mem_nhds hp)).congr hev |>.continuousWithinAt
    exact hc1.add hc2
  obtain ⟨M_Γ_raw, hM_Γ_raw⟩ := hB_comp.exists_bound_of_continuousOn hchr_sum_cont
  let M_Γ : ℝ := max M_Γ_raw 1
  have hM_Γ_pos : 0 < M_Γ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hchr_bd_and_lip : ∀ p₁ ∈ B_cb, ∀ p₂ ∈ B_cb, ∀ ρ α β : Fin 4,
      |christoffel4 g p₁ ρ α β| ≤ M_Γ ∧
      |christoffel4 g p₁ ρ α β - christoffel4 g p₂ ρ α β| ≤ M_Γ * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂ ρ α β
    have hpt_le : ∀ p ∈ B_cb,
        |christoffel4 g p ρ α β| + ‖fderiv ℝ (fun y => christoffel4 g y ρ α β) p‖ ≤ M_Γ := by
      intro p hp
      have h1 := Finset.single_le_sum
        (f := fun β' => |christoffel4 g p ρ α β'| + ‖fderiv ℝ (fun y => christoffel4 g y ρ α β') p‖)
        (fun _ _ => by positivity) (Finset.mem_univ β)
      have h2 := Finset.single_le_sum
        (f := fun α' => ∑ β' : Fin 4, (|christoffel4 g p ρ α' β'| + ‖fderiv ℝ (fun y => christoffel4 g y ρ α' β') p‖))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ α)
      have h3 := Finset.single_le_sum
        (f := fun ρ' => ∑ α' : Fin 4, ∑ β' : Fin 4, (|christoffel4 g p ρ' α' β'| + ‖fderiv ℝ (fun y => christoffel4 g y ρ' α' β') p‖))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ ρ)
      have htot := hM_Γ_raw p hp
      rw [Real.norm_eq_abs] at htot
      exact le_trans h1 (le_trans h2 (le_trans h3 (le_trans (le_abs_self _) (le_trans htot (le_max_left _ _)))))
    refine ⟨le_trans (by linarith [norm_nonneg (fderiv ℝ (fun y => christoffel4 g y ρ α β) p₁)]) (hpt_le p₁ hp₁), ?_⟩
    have hlip := hB_conv.norm_image_sub_le_of_norm_fderiv_le
      (f := fun y => christoffel4 g y ρ α β)
      (fun p hp => ((hchr_cd ρ α β).contDiffAt (hΩ.mem_nhds (hball_sub hp))).differentiableAt (by norm_num))
      (fun p hp => le_trans (by linarith [abs_nonneg (christoffel4 g p ρ α β)]) (hpt_le p hp))
      hp₂ hp₁
    rwa [Real.norm_eq_abs] at hlip
  -- Bound velocities `v₁, v₂` on compact `[c, d]`.
  let v₁ : ℝ → Fin 4 → ℝ := fun r α => deriv (fun τ => q₁ τ α) r
  let v₂ : ℝ → Fin 4 → ℝ := fun r α => deriv (fun τ => q₂ τ α) r
  have hq₁_c2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun τ => q₁ τ α) (Ioo A B) :=
    fun α => (coordCLM4 α).contDiff.comp_contDiffOn hcd₁
  have hq₂_c2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun τ => q₂ τ α) (Ioo A B) :=
    fun α => (coordCLM4 α).contDiff.comp_contDiffOn hcd₂
  have hv₁_c1 : ∀ α : Fin 4, ContDiffOn ℝ 1 (fun r => v₁ r α) (Ioo A B) := by
    intro α
    have h := (hq₁_c2 α).derivWithin isOpen_Ioo.uniqueDiffOn (m := 1) (by norm_num)
    exact h.congr fun r hr => (derivWithin_of_isOpen isOpen_Ioo hr).symm
  have hv₂_c1 : ∀ α : Fin 4, ContDiffOn ℝ 1 (fun r => v₂ r α) (Ioo A B) := by
    intro α
    have h := (hq₂_c2 α).derivWithin isOpen_Ioo.uniqueDiffOn (m := 1) (by norm_num)
    exact h.congr fun r hr => (derivWithin_of_isOpen isOpen_Ioo hr).symm
  have hv_sum_cont : ContinuousOn
      (fun r => ∑ α : Fin 4, (|v₁ r α| + |v₂ r α|)) (Icc c d) :=
    continuousOn_finsetSum _ fun α _ =>
      (((hv₁_c1 α).continuousOn.mono hIcc_Ioo).abs).add (((hv₂_c1 α).continuousOn.mono hIcc_Ioo).abs)
  obtain ⟨M_v_raw, hM_v_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_sum_cont
  let M_v : ℝ := max M_v_raw 1
  have hM_v_pos : 0 < M_v := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hv_bd : ∀ r ∈ Icc c d, ∀ α : Fin 4, |v₁ r α| ≤ M_v ∧ |v₂ r α| ≤ M_v := by
    intro r hr α
    have h1 := Finset.single_le_sum (f := fun α' => |v₁ r α'| + |v₂ r α'|)
      (fun _ _ => by positivity) (Finset.mem_univ α)
    have h2 := hM_v_raw r hr
    rw [Real.norm_eq_abs] at h2
    have htot : |v₁ r α| + |v₂ r α| ≤ M_v :=
      le_trans h1 (le_trans (le_abs_self _) (le_trans h2 (le_max_left _ _)))
    exact ⟨by linarith [abs_nonneg (v₂ r α)], by linarith [abs_nonneg (v₁ r α)]⟩
  -- Quadratic difference energy `E(r) = ∑ ρ, ((q₁ r ρ - q₂ r ρ)² + (v₁ r ρ - v₂ r ρ)²)`.
  let E : ℝ → ℝ := fun r =>
    ∑ ρ : Fin 4, ((q₁ r ρ - q₂ r ρ) ^ 2 + (v₁ r ρ - v₂ r ρ) ^ 2)
  have hE_nn : ∀ r : ℝ, 0 ≤ E r := fun r =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE_w : E w = 0 := by
    dsimp only [E, v₁, v₂]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [hq_w, hv_w ρ]
    ring1
  let K_gr : ℝ := 1 + 400 * M_Γ * M_v ^ 2
  have hK_gr_pos : 0 < K_gr := by dsimp only [K_gr]; positivity
  have hE_cont : ContinuousOn E (Icc c d) :=
    continuousOn_finsetSum _ fun ρ _ =>
      ((((hq₁_c2 ρ).continuousOn.mono hIcc_Ioo).sub ((hq₂_c2 ρ).continuousOn.mono hIcc_Ioo)).pow 2).add
        ((((hv₁_c1 ρ).continuousOn.mono hIcc_Ioo).sub ((hv₂_c1 ρ).continuousOn.mono hIcc_Ioo)).pow 2)
  have hE_deriv : ∀ r ∈ Icc c d,
      ∃ E' : ℝ, HasDerivAt E E' r ∧ |E'| ≤ K_gr * E r := by
    intro r hr
    have hr_ioo : r ∈ Ioo A B := hIcc_Ioo hr
    have hd_q : ∀ ρ : Fin 4, HasDerivAt (fun τ => q₁ τ ρ - q₂ τ ρ) (v₁ r ρ - v₂ r ρ) r := by
      intro ρ
      have h1 := (((hq₁_c2 ρ).contDiffAt (isOpen_Ioo.mem_nhds hr_ioo)).differentiableAt
        (by norm_num)).hasDerivAt
      have h2 := (((hq₂_c2 ρ).contDiffAt (isOpen_Ioo.mem_nhds hr_ioo)).differentiableAt
        (by norm_num)).hasDerivAt
      exact h1.sub h2
    have hd_v : ∀ ρ : Fin 4, HasDerivAt (fun τ => v₁ τ ρ - v₂ τ ρ)
        (deriv (fun τ => v₁ τ ρ) r - deriv (fun τ => v₂ τ ρ) r) r := by
      intro ρ
      have h1 := (((hv₁_c1 ρ).contDiffAt (isOpen_Ioo.mem_nhds hr_ioo)).differentiableAt
        (by norm_num)).hasDerivAt
      have h2 := (((hv₂_c1 ρ).contDiffAt (isOpen_Ioo.mem_nhds hr_ioo)).differentiableAt
        (by norm_num)).hasDerivAt
      exact h1.sub h2
    have hd_E : HasDerivAt E
        (∑ ρ : Fin 4, (2 * (q₁ r ρ - q₂ r ρ) * (v₁ r ρ - v₂ r ρ) +
          2 * (v₁ r ρ - v₂ r ρ) * (deriv (fun τ => v₁ τ ρ) r - deriv (fun τ => v₂ τ ρ) r))) r := by
      have hE_eq : E = ∑ ρ ∈ (Finset.univ : Finset (Fin 4)),
          fun τ : ℝ => (q₁ τ ρ - q₂ τ ρ) ^ 2 + (v₁ τ ρ - v₂ τ ρ) ^ 2 := by
        funext τ; simp [E]
      rw [hE_eq]
      refine HasDerivAt.sum fun ρ _ => ?_
      convert ((hd_q ρ).pow 2).add ((hd_v ρ).pow 2) using 1
      ring1
    refine ⟨_, hd_E, ?_⟩
    have hnorm_dq_sq : ‖q₁ r - q₂ r‖ ^ 2 ≤ E r := by
      rw [EuclideanSpace.norm_sq_eq]
      dsimp only [E]
      refine Finset.sum_le_sum fun ρ _ => ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (v₁ r ρ - v₂ r ρ)]
    have hdv_coord_sq : ∀ κ : Fin 4, (v₁ r κ - v₂ r κ) ^ 2 ≤ E r := by
      intro κ
      have h1 := Finset.single_le_sum
        (f := fun ρ' => (q₁ r ρ' - q₂ r ρ') ^ 2 + (v₁ r ρ' - v₂ r ρ') ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ κ)
      linarith [sq_nonneg (q₁ r κ - q₂ r κ)]
    have hdv_diff_bd : ∀ ρ : Fin 4,
        |2 * (v₁ r ρ - v₂ r ρ) *
          (deriv (fun τ => v₁ τ ρ) r - deriv (fun τ => v₂ τ ρ) r)| ≤
        96 * M_Γ * M_v ^ 2 * E r := by
      intro ρ
      have ho1 := hode₁ r hr_ioo ρ
      have ho2 := hode₂ r hr_ioo ρ
      have hdd : deriv (fun τ => v₁ τ ρ) r - deriv (fun τ => v₂ τ ρ) r =
          ∑ α : Fin 4, ∑ β : Fin 4,
            ((christoffel4 g (q₂ r) ρ α β - christoffel4 g (q₁ r) ρ α β) * v₁ r α * v₁ r β +
             christoffel4 g (q₂ r) ρ α β * (v₂ r α - v₁ r α) * v₁ r β +
             christoffel4 g (q₂ r) ρ α β * v₂ r α * (v₂ r β - v₁ r β)) := by
        dsimp only [v₁, v₂] at ho1 ho2 ⊢
        have hsub : (deriv (deriv fun τ => q₁ τ ρ) r - deriv (deriv fun τ => q₂ τ ρ) r) =
            (∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g (q₂ r) ρ α β * deriv (fun τ => q₂ τ α) r * deriv (fun τ => q₂ τ β) r) -
            (∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g (q₁ r) ρ α β * deriv (fun τ => q₁ τ α) r * deriv (fun τ => q₁ τ β) r) := by
          linarith [ho1, ho2]
        rw [hsub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => by ring
      have hterm_ab : ∀ α β : Fin 4,
          |2 * (v₁ r ρ - v₂ r ρ) *
            ((christoffel4 g (q₂ r) ρ α β - christoffel4 g (q₁ r) ρ α β) * v₁ r α * v₁ r β +
             christoffel4 g (q₂ r) ρ α β * (v₂ r α - v₁ r α) * v₁ r β +
             christoffel4 g (q₂ r) ρ α β * v₂ r α * (v₂ r β - v₁ r β))| ≤
          6 * M_Γ * M_v ^ 2 * E r := by
        intro α β
        obtain ⟨hΓ_bd, hΓ_lip⟩ := hchr_bd_and_lip (q₂ r) (hmaps₂ r hr) (q₁ r) (hmaps₁ r hr) ρ α β
        rw [norm_sub_rev] at hΓ_lip
        have hv1a := (hv_bd r hr α).1
        have hv1b := (hv_bd r hr β).1
        have hv2a := (hv_bd r hr α).2
        have hMv_ge1 : 1 ≤ M_v := le_max_right _ _
        have hA : |(christoffel4 g (q₂ r) ρ α β - christoffel4 g (q₁ r) ρ α β) * v₁ r α * v₁ r β| ≤
            M_Γ * M_v ^ 2 * ‖q₁ r - q₂ r‖ := by
          rw [abs_mul, abs_mul]
          have h1 : |christoffel4 g (q₂ r) ρ α β - christoffel4 g (q₁ r) ρ α β| * |v₁ r α| ≤
              (M_Γ * ‖q₁ r - q₂ r‖) * M_v :=
            mul_le_mul hΓ_lip hv1a (abs_nonneg _) (by positivity)
          calc |christoffel4 g (q₂ r) ρ α β - christoffel4 g (q₁ r) ρ α β| * |v₁ r α| * |v₁ r β|
              ≤ ((M_Γ * ‖q₁ r - q₂ r‖) * M_v) * M_v :=
                mul_le_mul h1 hv1b (abs_nonneg _) (by positivity)
            _ = M_Γ * M_v ^ 2 * ‖q₁ r - q₂ r‖ := by ring
        have hB : |christoffel4 g (q₂ r) ρ α β * (v₂ r α - v₁ r α) * v₁ r β| ≤
            M_Γ * M_v ^ 2 * |v₁ r α - v₂ r α| := by
          rw [abs_mul, abs_mul, abs_sub_comm]
          have h1 : |christoffel4 g (q₂ r) ρ α β| * |v₁ r α - v₂ r α| ≤
              M_Γ * |v₁ r α - v₂ r α| :=
            mul_le_mul_of_nonneg_right hΓ_bd (abs_nonneg _)
          calc |christoffel4 g (q₂ r) ρ α β| * |v₁ r α - v₂ r α| * |v₁ r β|
              ≤ (M_Γ * |v₁ r α - v₂ r α|) * M_v :=
                mul_le_mul h1 hv1b (abs_nonneg _) (by positivity)
            _ ≤ (M_Γ * |v₁ r α - v₂ r α|) * M_v * M_v :=
                le_mul_of_one_le_right (by positivity) hMv_ge1
            _ = M_Γ * M_v ^ 2 * |v₁ r α - v₂ r α| := by ring1
        have hC : |christoffel4 g (q₂ r) ρ α β * v₂ r α * (v₂ r β - v₁ r β)| ≤
            M_Γ * M_v ^ 2 * |v₁ r β - v₂ r β| := by
          rw [abs_mul, abs_mul, abs_sub_comm]
          have h1 : |christoffel4 g (q₂ r) ρ α β| * |v₂ r α| ≤ M_Γ * M_v :=
            mul_le_mul hΓ_bd hv2a (abs_nonneg _) hM_Γ_pos.le
          calc |christoffel4 g (q₂ r) ρ α β| * |v₂ r α| * |v₁ r β - v₂ r β|
              ≤ (M_Γ * M_v) * |v₁ r β - v₂ r β| :=
                mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ ≤ ((M_Γ * M_v) * M_v) * |v₁ r β - v₂ r β| :=
                mul_le_mul_of_nonneg_right
                  (le_mul_of_one_le_right (by positivity) hMv_ge1) (abs_nonneg _)
            _ = M_Γ * M_v ^ 2 * |v₁ r β - v₂ r β| := by ring1
        have hsum_abc := le_trans
          (le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl))
          (add_le_add (add_le_add hA hB) hC)
        rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        have hmul := mul_le_mul_of_nonneg_left hsum_abc (by positivity : 0 ≤ 2 * |v₁ r ρ - v₂ r ρ|)
        have h2xy : ∀ x y : ℝ, 2 * x * y ≤ x ^ 2 + y ^ 2 := fun x y => by
          have h0 := sq_nonneg (x - y)
          have h1 : (x - y) ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y := by ring1
          linarith
        have cy1 : 2 * |v₁ r ρ - v₂ r ρ| * ‖q₁ r - q₂ r‖ ≤ 2 * E r := by
          have h1 := h2xy |v₁ r ρ - v₂ r ρ| ‖q₁ r - q₂ r‖
          rw [sq_abs] at h1
          linarith [hdv_coord_sq ρ, hnorm_dq_sq]
        have cy2 : 2 * |v₁ r ρ - v₂ r ρ| * |v₁ r α - v₂ r α| ≤ 2 * E r := by
          have h1 := h2xy |v₁ r ρ - v₂ r ρ| |v₁ r α - v₂ r α|
          rw [sq_abs, sq_abs] at h1
          linarith [hdv_coord_sq ρ, hdv_coord_sq α]
        have cy3 : 2 * |v₁ r ρ - v₂ r ρ| * |v₁ r β - v₂ r β| ≤ 2 * E r := by
          have h1 := h2xy |v₁ r ρ - v₂ r ρ| |v₁ r β - v₂ r β|
          rw [sq_abs, sq_abs] at h1
          linarith [hdv_coord_sq ρ, hdv_coord_sq β]
        have hcy_tot : 2 * |v₁ r ρ - v₂ r ρ| *
            (M_Γ * M_v ^ 2 * ‖q₁ r - q₂ r‖ + M_Γ * M_v ^ 2 * |v₁ r α - v₂ r α| +
             M_Γ * M_v ^ 2 * |v₁ r β - v₂ r β|) ≤ 6 * M_Γ * M_v ^ 2 * E r := by
          have hfactor : 2 * |v₁ r ρ - v₂ r ρ| *
              (M_Γ * M_v ^ 2 * ‖q₁ r - q₂ r‖ + M_Γ * M_v ^ 2 * |v₁ r α - v₂ r α| +
               M_Γ * M_v ^ 2 * |v₁ r β - v₂ r β|) =
              (M_Γ * M_v ^ 2) * (2 * |v₁ r ρ - v₂ r ρ| * ‖q₁ r - q₂ r‖ +
                2 * |v₁ r ρ - v₂ r ρ| * |v₁ r α - v₂ r α| +
                2 * |v₁ r ρ - v₂ r ρ| * |v₁ r β - v₂ r β|) := by ring1
          have hfactor2 : 6 * M_Γ * M_v ^ 2 * E r =
              (M_Γ * M_v ^ 2) * (2 * E r + 2 * E r + 2 * E r) := by ring1
          rw [hfactor, hfactor2]
          exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add cy1 cy2) cy3) (by positivity)
        exact le_trans hmul hcy_tot
      rw [hdd, Finset.mul_sum]
      calc |∑ α : Fin 4, 2 * (v₁ r ρ - v₂ r ρ) * ∑ β : Fin 4,
              ((christoffel4 g (q₂ r) ρ α β - christoffel4 g (q₁ r) ρ α β) * v₁ r α * v₁ r β +
               christoffel4 g (q₂ r) ρ α β * (v₂ r α - v₁ r α) * v₁ r β +
               christoffel4 g (q₂ r) ρ α β * v₂ r α * (v₂ r β - v₁ r β))|
          ≤ ∑ α : Fin 4, ∑ β : Fin 4,
              |2 * (v₁ r ρ - v₂ r ρ) *
                ((christoffel4 g (q₂ r) ρ α β - christoffel4 g (q₁ r) ρ α β) * v₁ r α * v₁ r β +
                 christoffel4 g (q₂ r) ρ α β * (v₂ r α - v₁ r α) * v₁ r β +
                 christoffel4 g (q₂ r) ρ α β * v₂ r α * (v₂ r β - v₁ r β))| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _α : Fin 4, ∑ _β : Fin 4, (6 * M_Γ * M_v ^ 2 * E r) :=
            Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hterm_ab α β
        _ = 96 * M_Γ * M_v ^ 2 * E r := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring1
    have hqv_bd : ∀ ρ : Fin 4,
        |2 * (q₁ r ρ - q₂ r ρ) * (v₁ r ρ - v₂ r ρ)| ≤
          (q₁ r ρ - q₂ r ρ) ^ 2 + (v₁ r ρ - v₂ r ρ) ^ 2 := by
      intro ρ
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have h0 := sq_nonneg (|q₁ r ρ - q₂ r ρ| - |v₁ r ρ - v₂ r ρ|)
      have h1 : (|q₁ r ρ - q₂ r ρ| - |v₁ r ρ - v₂ r ρ|) ^ 2 =
          |q₁ r ρ - q₂ r ρ| ^ 2 + |v₁ r ρ - v₂ r ρ| ^ 2 -
            2 * |q₁ r ρ - q₂ r ρ| * |v₁ r ρ - v₂ r ρ| := by ring1
      rw [sq_abs, sq_abs] at h1
      linarith
    calc |∑ ρ : Fin 4, (2 * (q₁ r ρ - q₂ r ρ) * (v₁ r ρ - v₂ r ρ) +
            2 * (v₁ r ρ - v₂ r ρ) * (deriv (fun τ => v₁ τ ρ) r - deriv (fun τ => v₂ τ ρ) r))|
        ≤ ∑ ρ : Fin 4, (|2 * (q₁ r ρ - q₂ r ρ) * (v₁ r ρ - v₂ r ρ)| +
            |2 * (v₁ r ρ - v₂ r ρ) * (deriv (fun τ => v₁ τ ρ) r - deriv (fun τ => v₂ τ ρ) r)|) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => abs_add_le _ _)
      _ ≤ ∑ ρ : Fin 4, (((q₁ r ρ - q₂ r ρ) ^ 2 + (v₁ r ρ - v₂ r ρ) ^ 2) +
            96 * M_Γ * M_v ^ 2 * E r) :=
          Finset.sum_le_sum fun ρ _ => add_le_add (hqv_bd ρ) (hdv_diff_bd ρ)
      _ = E r + 384 * M_Γ * M_v ^ 2 * E r := by
          rw [Finset.sum_add_distrib]
          have hs : (∑ _ρ : Fin 4, (96 * M_Γ * M_v ^ 2 * E r)) = 384 * M_Γ * M_v ^ 2 * E r := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring1
          rw [hs]
      _ ≤ K_gr * E r := by
          have hsub : K_gr * E r - (E r + 384 * M_Γ * M_v ^ 2 * E r) =
              16 * M_Γ * M_v ^ 2 * E r := by dsimp only [K_gr]; ring1
          have hnn : 0 ≤ 16 * M_Γ * M_v ^ 2 * E r :=
            mul_nonneg (by positivity) (hE_nn r)
          linarith
  -- Exponential Grönwall both right (`r ∈ [w, d]`) and left (`r ∈ [c, w]`) from `E w = 0`.
  have hE_zero : ∀ r ∈ Icc c d, E r = 0 := by
    intro r hr
    rcases le_total w r with hwr | hrw
    · let φ : ℝ → ℝ := fun τ => Real.exp (- K_gr * (τ - w)) * E τ
      have hφ_cont : ContinuousOn φ (Icc w r) :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul
          (hE_cont.mono fun τ hτ => ⟨le_trans hw.1 hτ.1, le_trans hτ.2 hr.2⟩)
      have hφ_anti : AntitoneOn φ (Icc w r) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc w r) hφ_cont
          (fun τ hτ => ?_) (fun τ hτ => ?_)
        · rw [interior_Icc] at hτ
          obtain ⟨E', hdE, _⟩ := hE_deriv τ ⟨le_trans hw.1 hτ.1.le, le_trans hτ.2.le hr.2⟩
          have hd_exp : HasDerivAt (fun s => Real.exp (- K_gr * (s - w)))
              (- K_gr * Real.exp (- K_gr * (τ - w))) τ := by
            have h1 := ((hasDerivAt_id τ).sub_const w).const_mul (- K_gr)
            simpa [mul_comm] using h1.exp
          exact (hd_exp.mul hdE).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hτ
          obtain ⟨E', hdE, hbd⟩ := hE_deriv τ ⟨le_trans hw.1 hτ.1.le, le_trans hτ.2.le hr.2⟩
          have hd_exp : HasDerivAt (fun s => Real.exp (- K_gr * (s - w)))
              (- K_gr * Real.exp (- K_gr * (τ - w))) τ := by
            have h1 := ((hasDerivAt_id τ).sub_const w).const_mul (- K_gr)
            simpa [mul_comm] using h1.exp
          have hd_φ : HasDerivAt φ
              (- K_gr * Real.exp (- K_gr * (τ - w)) * E τ +
                Real.exp (- K_gr * (τ - w)) * E') τ := hd_exp.mul hdE
          rw [hd_φ.deriv]
          have hfac : - K_gr * Real.exp (- K_gr * (τ - w)) * E τ +
              Real.exp (- K_gr * (τ - w)) * E' =
              Real.exp (- K_gr * (τ - w)) * (E' - K_gr * E τ) := by ring1
          rw [hfac]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (by linarith [(abs_le.mp hbd).2])
      have hle := hφ_anti ⟨le_rfl, hwr⟩ ⟨hwr, le_rfl⟩ hwr
      dsimp only [φ] at hle
      rw [hE_w, mul_zero] at hle
      have hpos : 0 < Real.exp (- K_gr * (r - w)) := Real.exp_pos _
      exact le_antisymm (by by_contra hlt; exact not_lt.mpr hle (mul_pos hpos (not_le.mp hlt))) (hE_nn r)
    · let φ : ℝ → ℝ := fun τ => Real.exp (K_gr * (τ - w)) * E τ
      have hφ_cont : ContinuousOn φ (Icc r w) :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul
          (hE_cont.mono fun τ hτ => ⟨le_trans hr.1 hτ.1, le_trans hτ.2 hw.2⟩)
      have hφ_mono : MonotoneOn φ (Icc r w) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc r w) hφ_cont
          (fun τ hτ => ?_) (fun τ hτ => ?_)
        · rw [interior_Icc] at hτ
          obtain ⟨E', hdE, _⟩ := hE_deriv τ ⟨le_trans hr.1 hτ.1.le, le_trans hτ.2.le hw.2⟩
          have hd_exp : HasDerivAt (fun s => Real.exp (K_gr * (s - w)))
              (K_gr * Real.exp (K_gr * (τ - w))) τ := by
            have h1 := ((hasDerivAt_id τ).sub_const w).const_mul K_gr
            simpa [mul_comm] using h1.exp
          exact (hd_exp.mul hdE).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hτ
          obtain ⟨E', hdE, hbd⟩ := hE_deriv τ ⟨le_trans hr.1 hτ.1.le, le_trans hτ.2.le hw.2⟩
          have hd_exp : HasDerivAt (fun s => Real.exp (K_gr * (s - w)))
              (K_gr * Real.exp (K_gr * (τ - w))) τ := by
            have h1 := ((hasDerivAt_id τ).sub_const w).const_mul K_gr
            simpa [mul_comm] using h1.exp
          have hd_φ : HasDerivAt φ
              (K_gr * Real.exp (K_gr * (τ - w)) * E τ +
                Real.exp (K_gr * (τ - w)) * E') τ := hd_exp.mul hdE
          rw [hd_φ.deriv]
          have hfac : K_gr * Real.exp (K_gr * (τ - w)) * E τ +
              Real.exp (K_gr * (τ - w)) * E' =
              Real.exp (K_gr * (τ - w)) * (E' + K_gr * E τ) := by ring1
          rw [hfac]
          exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp hbd).1])
      have hle := hφ_mono ⟨le_rfl, hrw⟩ ⟨hrw, le_rfl⟩ hrw
      dsimp only [φ] at hle
      rw [hE_w, mul_zero] at hle
      have hpos : 0 < Real.exp (K_gr * (r - w)) := Real.exp_pos _
      exact le_antisymm (by by_contra hlt; exact not_lt.mpr hle (mul_pos hpos (not_le.mp hlt))) (hE_nn r)
  intro r hr
  have h0 := hE_zero r hr
  ext ρ
  have h1 := Finset.single_le_sum
    (f := fun ρ' => (q₁ r ρ' - q₂ r ρ') ^ 2 + (v₁ r ρ' - v₂ r ρ') ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ ρ)
  have hsq0 : (q₁ r ρ - q₂ r ρ) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (v₁ r ρ - v₂ r ρ)]) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- **1D Geodesic Uniqueness in `(M, dev)` from Initial Open-Neighborhood Agreement
(`geodesic_unique_on_Icc_in_M`)**. -/
lemma geodesic_unique_on_Icc_in_M
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (dev : VacuumDevelopment4 M) {a b : ℝ} (hab : a < b)
    {σ₁ σ₂ : ℝ → M}
    (hcont₁ : ContinuousOn σ₁ (Icc a b))
    (hcont₂ : ContinuousOn σ₂ (Icc a b))
    (hgeo₁ : ∀ u ∈ Icc a b, ∀ e ∈ dev.atlas.charts, σ₁ u ∈ e.source →
      ∃ δ > 0, (∀ r ∈ Ioo (u - δ) (u + δ), σ₁ r ∈ e.source) ∧
        ContDiffOn ℝ 2 (e ∘ σ₁) (Ioo (u - δ) (u + δ)) ∧
        ∀ r ∈ Ioo (u - δ) (u + δ), ∀ ρ : Fin 4,
          deriv (deriv (fun τ => e (σ₁ τ) ρ)) r +
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 (dev.gChart e) (e (σ₁ r)) ρ α β *
                deriv (fun τ => e (σ₁ τ) α) r *
                deriv (fun τ => e (σ₁ τ) β) r = 0)
    (hgeo₂ : ∀ u ∈ Icc a b, ∀ e ∈ dev.atlas.charts, σ₂ u ∈ e.source →
      ∃ δ > 0, (∀ r ∈ Ioo (u - δ) (u + δ), σ₂ r ∈ e.source) ∧
        ContDiffOn ℝ 2 (e ∘ σ₂) (Ioo (u - δ) (u + δ)) ∧
        ∀ r ∈ Ioo (u - δ) (u + δ), ∀ ρ : Fin 4,
          deriv (deriv (fun τ => e (σ₂ τ) ρ)) r +
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 (dev.gChart e) (e (σ₂ r)) ρ α β *
                deriv (fun τ => e (σ₂ τ) α) r *
                deriv (fun τ => e (σ₂ τ) β) r = 0)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hinit : ∀ r ∈ Icc a (min b (a + ε₀)), σ₁ r = σ₂ r) :
    ∀ u ∈ Icc a b, σ₁ u = σ₂ u := by
  let S_loc : Set (Icc a b) :=
    {u : Icc a b | ∃ δ > 0, ∀ r ∈ Icc a b, |r - u.1| < δ → σ₁ r = σ₂ r}
  have hS_open : IsOpen S_loc := by
    rw [Metric.isOpen_iff]
    rintro ⟨u, hu⟩ ⟨δ, hδ_pos, hδ⟩
    refine ⟨δ / 2, half_pos hδ_pos, fun ⟨w, hw⟩ hdist => ?_⟩
    have hwu : |w - u| < δ / 2 := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    refine ⟨δ / 2, half_pos hδ_pos, fun r hr hrw => hδ r hr ?_⟩
    have htri := abs_add_le (r - w) (w - u)
    have hadd : (r - w) + (w - u) = r - u := by ring
    rw [hadd] at htri
    linarith
  have ha_mem : (⟨a, ⟨le_rfl, hab.le⟩⟩ : Icc a b) ∈ S_loc := by
    refine ⟨min (b - a) ε₀, lt_min (sub_pos.mpr hab) hε₀, fun r hr hdist => ?_⟩
    have hra : r - a < min (b - a) ε₀ := (abs_lt.mp hdist).2
    exact hinit r ⟨hr.1, le_min hr.2 (by linarith [min_le_right (b - a) ε₀])⟩
  have hS_closed : IsClosed S_loc := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    rintro ⟨u, hu⟩ hu_not
    by_cases hne : σ₁ u ≠ σ₂ u
    · obtain ⟨U₁, U₂, hU₁, hU₂, h1, h2, hdisj⟩ := t2_separation hne
      have hc1 : ContinuousAt (fun x : Icc a b => σ₁ x.1) ⟨u, hu⟩ :=
        (continuousOn_iff_continuous_domRestrict.mp hcont₁).continuousAt
      have hc2 : ContinuousAt (fun x : Icc a b => σ₂ x.1) ⟨u, hu⟩ :=
        (continuousOn_iff_continuous_domRestrict.mp hcont₂).continuousAt
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (hc1.eventually (hU₁.mem_nhds h1))
          (hc2.eventually (hU₂.mem_nhds h2)))
      refine ⟨δ, hδ_pos, fun ⟨w, hw⟩ hdist hw_S => ?_⟩
      have hmem := hball hdist
      have hm1 : σ₁ w ∈ U₁ := hmem.1
      have hm2 : σ₂ w ∈ U₂ := hmem.2
      obtain ⟨δ_w, hδ_w_pos, hloc⟩ := hw_S
      have heq : σ₁ w = σ₂ w := hloc w hw (by simpa using hδ_w_pos)
      rw [heq] at hm1
      exact Set.disjoint_left.mp hdisj hm1 hm2
    · push Not at hne
      obtain ⟨e, he, hσ1_e⟩ := dev.atlas.covers (σ₁ u)
      have hσ2_e : σ₂ u ∈ e.source := hne ▸ hσ1_e
      obtain ⟨δ₁, hδ₁_pos, hsrc₁, hcd₁, hode₁⟩ := hgeo₁ u hu e he hσ1_e
      obtain ⟨δ₂, hδ₂_pos, hsrc₂, hcd₂, hode₂⟩ := hgeo₂ u hu e he hσ2_e
      let q₀ := e (σ₁ u)
      have hq₀_t : q₀ ∈ e.target := e.map_source hσ1_e
      obtain ⟨R_t, hRt_pos, hball_t⟩ := Metric.isOpen_iff.mp e.open_target q₀ hq₀_t
      let R_ball := R_t / 2
      have hR_ball_pos : 0 < R_ball := half_pos hRt_pos
      have hcb_sub : Metric.closedBall q₀ R_ball ⊆ e.target :=
        Subset.trans (Metric.closedBall_subset_ball (half_lt_self hRt_pos)) hball_t
      have hq₁_cont_u : ContinuousAt (e ∘ σ₁) u :=
        (hcd₁.continuousOn).continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      have hq₂_cont_u : ContinuousAt (e ∘ σ₂) u :=
        (hcd₂.continuousOn).continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
      have hq₂_u_eq : (e ∘ σ₂) u = q₀ := by dsimp only [Function.comp_apply, q₀]; rw [hne]
      obtain ⟨δ₃, hδ₃_pos, hball₃⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem
          (hq₁_cont_u.eventually (Metric.ball_mem_nhds q₀ hR_ball_pos))
          (hq₂_cont_u.eventually (hq₂_u_eq ▸ Metric.ball_mem_nhds q₀ hR_ball_pos)))
      let A_open := u - min δ₁ (min δ₂ δ₃)
      let B_open := u + min δ₁ (min δ₂ δ₃)
      let δ : ℝ := min δ₁ (min δ₂ δ₃) / 2
      have hmin_pos : 0 < min δ₁ (min δ₂ δ₃) := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
      have hδ_pos : 0 < δ := half_pos hmin_pos
      by_cases hex : ∃ w_pt ∈ S_loc, dist w_pt ⟨u, hu⟩ < δ
      · exfalso; apply hu_not
        obtain ⟨⟨w, hw⟩, ⟨δ_w, hδ_w_pos, hw_loc⟩, hw_dist⟩ := hex
        have hwu : |w - u| < δ := by
          simpa [Subtype.dist_eq, Real.dist_eq] using hw_dist
        let c := max a (u - δ)
        let d := min b (u + δ)
        have hcd_le : c ≤ d := by
          dsimp only [c, d]
          exact max_le (le_min hab.le (by linarith [hu.1]))
            (le_min (by linarith [hu.2]) (by linarith))
        have hcd_lt : c < d := by
          dsimp only [c, d]
          exact max_lt (lt_min hab (by linarith [hu.1]))
            (lt_min (by linarith [hu.2]) (by linarith))
        have hw_cd : w ∈ Icc c d :=
          ⟨max_le hw.1 (by linarith [(abs_lt.mp hwu).1]),
           le_min hw.2 (by linarith [(abs_lt.mp hwu).2])⟩
        have hAc : A_open < c := by
          dsimp only [A_open, c, δ]
          exact lt_of_lt_of_le (by linarith) (le_max_right a _)
        have hdB : d < B_open := by
          dsimp only [B_open, d, δ]
          exact lt_of_le_of_lt (min_le_right b _) (by linarith)
        have hAB_1 : Ioo A_open B_open ⊆ Ioo (u - δ₁) (u + δ₁) := fun r hr =>
          ⟨lt_of_le_of_lt (by dsimp only [A_open]; linarith [min_le_left δ₁ (min δ₂ δ₃)]) hr.1,
           lt_of_lt_of_le hr.2 (by dsimp only [B_open]; linarith [min_le_left δ₁ (min δ₂ δ₃)])⟩
        have hAB_2 : Ioo A_open B_open ⊆ Ioo (u - δ₂) (u + δ₂) := fun r hr =>
          ⟨lt_of_le_of_lt (by
            dsimp only [A_open]
            linarith [le_trans (min_le_right δ₁ (min δ₂ δ₃)) (min_le_left δ₂ δ₃)]) hr.1,
           lt_of_lt_of_le hr.2 (by
            dsimp only [B_open]
            linarith [le_trans (min_le_right δ₁ (min δ₂ δ₃)) (min_le_left δ₂ δ₃)])⟩
        have hmaps_cb : ∀ r ∈ Icc c d,
            (e ∘ σ₁) r ∈ Metric.closedBall q₀ R_ball ∧
            (e ∘ σ₂) r ∈ Metric.closedBall q₀ R_ball := by
          intro r hr
          have hr_δ3 : dist r u < δ₃ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : u - δ ≤ r := le_trans (le_max_right a _) hr.1
            have h2 : r ≤ u + δ := le_trans hr.2 (min_le_right b _)
            have hle3 : δ < δ₃ := by
              dsimp only [δ]
              linarith [le_trans (min_le_right δ₁ (min δ₂ δ₃)) (min_le_right δ₂ δ₃), hmin_pos]
            exact ⟨by linarith, by linarith⟩
          obtain ⟨hb1, hb2⟩ := hball₃ hr_δ3
          have hb1' : (e ∘ σ₁) r ∈ Metric.ball q₀ R_ball := hb1
          have hb2' : (e ∘ σ₂) r ∈ Metric.ball q₀ R_ball := by
            change dist ((e ∘ σ₂) r) q₀ < R_ball
            rw [← hq₂_u_eq]
            exact hb2
          exact ⟨Metric.ball_subset_closedBall hb1', Metric.ball_subset_closedBall hb2'⟩
        have hq_w : (e ∘ σ₁) w = (e ∘ σ₂) w := by
          dsimp only [Function.comp_apply]
          rw [hw_loc w hw (by simpa using hδ_w_pos)]
        have hv_w : ∀ ρ : Fin 4,
            deriv (fun τ => (e ∘ σ₁) τ ρ) w = deriv (fun τ => (e ∘ σ₂) τ ρ) w := by
          intro ρ
          have hw_ab : Ioo A_open B_open ∈ nhds w :=
            isOpen_Ioo.mem_nhds ⟨lt_of_lt_of_le hAc hw_cd.1, lt_of_le_of_lt hw_cd.2 hdB⟩
          have hd1 := ((((coordCLM4 ρ).contDiff.comp_contDiffOn
            (hcd₁.mono hAB_1)).contDiffAt hw_ab).differentiableAt (by norm_num)).hasDerivAt
          have hd2 := ((((coordCLM4 ρ).contDiff.comp_contDiffOn
            (hcd₂.mono hAB_2)).contDiffAt hw_ab).differentiableAt (by norm_num)).hasDerivAt
          -- Pick a short subinterval inside `Icc c d` starting or ending at `w` of positive length!
          by_cases hwd : w < d
          · let ε' := min (d - w) (δ_w / 2)
            have hε'_pos : 0 < ε' := lt_min (sub_pos.mpr hwd) (half_pos hδ_w_pos)
            have hε'_le1 : ε' ≤ d - w := min_le_left _ _
            have hε'_le2 : ε' ≤ δ_w / 2 := min_le_right _ _
            have hd_le_b : d ≤ b := min_le_left b (u + δ)
            have heq_on : Set.EqOn (⇑(coordCLM4 ρ) ∘ e ∘ σ₂) (⇑(coordCLM4 ρ) ∘ e ∘ σ₁)
                (Icc w (w + ε')) := by
              intro r hr
              have hr_ab : r ∈ Icc a b :=
                ⟨le_trans hw.1 hr.1, by linarith [hr.2]⟩
              have hr_w : |r - w| < δ_w := by
                rw [abs_of_nonneg (by linarith [hr.1])]
                linarith [hr.2, hδ_w_pos]
              dsimp only [Function.comp_apply]
              rw [hw_loc r hr_ab hr_w]
            have hdw1 : HasDerivWithinAt (⇑(coordCLM4 ρ) ∘ e ∘ σ₂)
                (deriv (⇑(coordCLM4 ρ) ∘ e ∘ σ₁) w) (Icc w (w + ε')) w :=
              (hd1.hasDerivWithinAt (s := Icc w (w + ε'))).congr heq_on
                (heq_on ⟨le_rfl, by linarith⟩)
            have hud : UniqueDiffWithinAt ℝ (Icc w (w + ε')) w :=
              uniqueDiffOn_Icc (lt_add_of_pos_right w hε'_pos) w ⟨le_rfl, by linarith⟩
            exact (hdw1.derivWithin hud).symm.trans
              ((hd2.hasDerivWithinAt (s := Icc w (w + ε'))).derivWithin hud)
          · have hcw : c < w := lt_of_lt_of_le hcd_lt (not_lt.mp hwd)
            let ε' := min (w - c) (δ_w / 2)
            have hε'_pos : 0 < ε' := lt_min (sub_pos.mpr hcw) (half_pos hδ_w_pos)
            have hε'_le1 : ε' ≤ w - c := min_le_left _ _
            have hε'_le2 : ε' ≤ δ_w / 2 := min_le_right _ _
            have ha_le_c : a ≤ c := le_max_left a (u - δ)
            have heq_on : Set.EqOn (⇑(coordCLM4 ρ) ∘ e ∘ σ₂) (⇑(coordCLM4 ρ) ∘ e ∘ σ₁)
                (Icc (w - ε') w) := by
              intro r hr
              have hr_ab : r ∈ Icc a b :=
                ⟨by linarith [hr.1], le_trans hr.2 hw.2⟩
              have hr_w : |r - w| < δ_w := by
                rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
                linarith [hr.1, hδ_w_pos]
              dsimp only [Function.comp_apply]
              rw [hw_loc r hr_ab hr_w]
            have hdw1 : HasDerivWithinAt (⇑(coordCLM4 ρ) ∘ e ∘ σ₂)
                (deriv (⇑(coordCLM4 ρ) ∘ e ∘ σ₁) w) (Icc (w - ε') w) w :=
              (hd1.hasDerivWithinAt (s := Icc (w - ε') w)).congr heq_on
                (heq_on ⟨by linarith, le_rfl⟩)
            have hud : UniqueDiffWithinAt ℝ (Icc (w - ε') w) w :=
              uniqueDiffOn_Icc (sub_lt_self w hε'_pos) w ⟨by linarith, le_rfl⟩
            exact (hdw1.derivWithin hud).symm.trans
              ((hd2.hasDerivWithinAt (s := Icc (w - ε') w)).derivWithin hud)
        have hq_eq_all := chart_geodesic_ode_unique_on_Icc e.open_target
          (dev.smooth_g e he) (dev.vacuum_g e he).lorentzian hcb_sub
          hcd_le hAc hdB (hcd₁.mono hAB_1) (hcd₂.mono hAB_2)
          (fun r hr => (hmaps_cb r hr).1) (fun r hr => (hmaps_cb r hr).2)
          (fun r hr => hode₁ r (hAB_1 hr)) (fun r hr => hode₂ r (hAB_2 hr))
          hw_cd hq_w hv_w
        refine ⟨δ, hδ_pos, fun r hr hru => ?_⟩
        have hr_cd : r ∈ Icc c d :=
          ⟨max_le hr.1 (by linarith [(abs_lt.mp hru).1]),
           le_min hr.2 (by linarith [(abs_lt.mp hru).2])⟩
        have hr_ioo1 : r ∈ Ioo (u - δ₁) (u + δ₁) :=
          hAB_1 ⟨lt_of_lt_of_le hAc hr_cd.1, lt_of_le_of_lt hr_cd.2 hdB⟩
        have hr_ioo2 : r ∈ Ioo (u - δ₂) (u + δ₂) :=
          hAB_2 ⟨lt_of_lt_of_le hAc hr_cd.1, lt_of_le_of_lt hr_cd.2 hdB⟩
        have heq_e : e (σ₁ r) = e (σ₂ r) := hq_eq_all r hr_cd
        calc σ₁ r = e.symm (e (σ₁ r)) := (e.left_inv (hsrc₁ r hr_ioo1)).symm
          _ = e.symm (e (σ₂ r)) := by rw [heq_e]
          _ = σ₂ r := e.left_inv (hsrc₂ r hr_ioo2)
      · refine ⟨δ, hδ_pos, fun w_pt hw_dist hw_S => hex ⟨w_pt, hw_S, hw_dist⟩⟩
  have hconn : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace (isPreconnected_Icc)
  have hS_univ : S_loc = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨a, ⟨le_rfl, hab.le⟩⟩, ha_mem⟩
  intro u hu
  have hmem : (⟨u, hu⟩ : Icc a b) ∈ S_loc := by rw [hS_univ]; trivial
  obtain ⟨δ, hδ_pos, hloc⟩ := hmem
  exact hloc u hu (by simpa using hδ_pos)

/-- **Base Instance: `(S.P_old, Φ ∘ D.tipToConeMap)` is a `SyncPastLocalIsometry4`
(`syncPastLocalIsometry4_P_old`)**. -/
theorem syncPastLocalIsometry4_P_old
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (_hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T) :
    SyncPastLocalIsometry4 S S.P_old (Φ ∘ D.tipToConeMap) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  refine {
    hU_open := S.hP_old_open
    hU_sub_P := S.hP_old_sub_P
    hP_old_sub := Subset.rfl
    heq_old := fun _ _ => rfl
    hpast_closed := fun hu1 hu12 hγ hz2 u hu => S.hpast_P_old hu1 hu12 hγ hz2 u hu
    hchart_iso := fun z hz => ?_
  }
  have hz_sub_tip : z ∈ D.U_sub_tip := S.hP_old_sub_tip hz
  have hz_P : z ∈ S.P := S.hP_old_sub_P hz
  have hz_sync : z ∈ T.U_sync := S.hP_sub_sync hz_P
  have hz_lt_L : z 0 < D.L_trans (spatialPart4 z) := by
    rw [S.hP_old_def] at hz; exact hz.2
  let q_z := D.tipToConeMap z
  have hqz_coneA : q_z ∈ fullOpenCone4 A.a := D.htipToCone_maps hz_sub_tip
  have hqz_coneR : q_z ∈ fullOpenCone4 R :=
    ⟨lt_of_le_of_lt (neg_le_neg A.ha_le_R) hqz_coneA.1, hqz_coneA.2.1, hqz_coneA.2.2⟩
  obtain ⟨e, he, hψz_e⟩ := dev.atlas.covers (Φ q_z)
  -- Open neighborhood `U_cone := fullOpenCone4 R ⊆ shrinkingCone4 R ⊆ W.chart.target`:
  have hcone_open : IsOpen (fullOpenCone4 R) := by
    have h1 : IsOpen {q : SpacetimePt4 | -R < q 0 ∧ q 0 < 0} :=
      isOpen_Ioo.preimage (coordCLM4 0).continuous
    have h2 : IsOpen {q : SpacetimePt4 | ‖spatialPart4 q‖ + q 0 < 0} :=
      (continuous_spatialPart4.norm.add (coordCLM4 0).continuous).isOpen_preimage _ isOpen_Iio
    convert h1.inter h2 using 1
    ext q
    change (-R < q 0 ∧ q 0 < 0 ∧ ‖spatialPart4 q‖ < -q 0) ↔
      (-R < q 0 ∧ q 0 < 0) ∧ ‖spatialPart4 q‖ + q 0 < 0
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, by linarith⟩,
           fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, by linarith⟩⟩
  have hcone_sub_shrink : fullOpenCone4 R ⊆ shrinkingCone4 R := fun q hq =>
    ⟨hq.1.le, hq.2.1, hq.2.2.le⟩
  have hcone_sub_target : fullOpenCone4 R ⊆ W.chart.target :=
    Subset.trans hcone_sub_shrink W.cone_subset_target
  -- Preimage of `W.chart.symm ⁻¹' e.source ∩ fullOpenCone4 R` under `D.tipToConeMap` in `S.P_old`:
  let Ω_q : Set SpacetimePt4 := W.chart.symm ⁻¹' e.source ∩ fullOpenCone4 R
  have hΩ_q_open : IsOpen Ω_q := by
    have h1 : IsOpen (W.chart.target ∩ W.chart.symm ⁻¹' e.source) :=
      W.chart.continuousOn_symm.isOpen_inter_preimage W.chart.open_target e.open_source
    have heq : Ω_q = (W.chart.target ∩ W.chart.symm ⁻¹' e.source) ∩ fullOpenCone4 R := by
      ext q; simp only [Ω_q, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hcone_sub_target h2, h1⟩, h2⟩,
             fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
    rw [heq]; exact h1.inter hcone_open
  let V : Set SpacetimePt4 := S.P_old ∩ D.tipToConeMap ⁻¹' Ω_q
  have hV_open : IsOpen V :=
    (D.htipToCone_cd.continuousOn.mono S.hP_old_sub_tip).isOpen_inter_preimage
      S.hP_old_open hΩ_q_open
  have hz_V : z ∈ V := by
    refine ⟨hz, ⟨?_, hqz_coneR⟩⟩
    change W.chart.symm q_z ∈ e.source
    rw [← W.eq_symm_on_target q_z (hcone_sub_target hqz_coneR)]
    exact hψz_e
  have hmaps_V : MapsTo (Φ ∘ D.tipToConeMap) V e.source := by
    intro w hw
    have hqw_t : D.tipToConeMap w ∈ W.chart.target := hcone_sub_target hw.2.2
    dsimp only [Function.comp_apply]
    rw [W.eq_symm_on_target _ hqw_t]
    exact hw.2.1
  have hcomp_eq : ∀ w ∈ V, (e ∘ (Φ ∘ D.tipToConeMap)) w =
      (e ∘ W.chart.symm) (D.tipToConeMap w) := by
    intro w hw
    dsimp only [Function.comp_apply]
    rw [W.eq_symm_on_target _ (hcone_sub_target hw.2.2)]
  have hcd_V : ContDiffOn ℝ (⊤ : ℕ∞) (e ∘ (Φ ∘ D.tipToConeMap)) V := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (e ∘ W.chart.symm)
        (W.chart.symm ⁻¹' e.source ∩ W.chart.target) :=
      W.compatible_chart.contDiff_to_atlas e he
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) D.tipToConeMap V :=
      D.htipToCone_cd.mono (Subset.trans Set.inter_subset_left S.hP_old_sub_tip)
    exact (h1.comp h2 (fun w hw => ⟨hw.2.1, hcone_sub_target hw.2.2⟩)).congr hcomp_eq
  have hiso_V : ∀ w ∈ V,
      T.g_sync w = pullbackSym2Field4 (dev.gChart e) (e ∘ (Φ ∘ D.tipToConeMap)) w := by
    intro w hw
    have hw_P : w ∈ S.P := S.hP_old_sub_P hw.1
    have hw_sync : w ∈ T.U_sync := S.hP_sub_sync hw_P
    have hw_lt_L : w 0 < D.L_trans (spatialPart4 w) := by
      have h := hw.1; rw [S.hP_old_def] at h; exact h.2
    have h1 := (T.hg_sync_sub_tip w hw_sync hw_lt_L).2
    have hdiff_tip : DifferentiableAt ℝ D.tipToConeMap w :=
      (D.htipToCone_cd.contDiffAt
        (D.hU_sub_open.mem_nhds (S.hP_old_sub_tip hw.1))).differentiableAt (by simp)
    have hpb_chart := pullbackMetric_eq_chart_pullback dev W.compatible_chart
      hcone_open hcone_sub_target
      (fun y hy => W.eq_symm_on_target y (hcone_sub_target hy))
      hw.2.2 he (hmaps_V hw)
    have hdiff_eW : DifferentiableAt ℝ (e ∘ W.chart.symm) (D.tipToConeMap w) :=
      ((W.compatible_chart.contDiff_to_atlas e he).contDiffAt
        (Filter.inter_mem
          ((W.chart.continuousOn_symm.continuousAt
            (W.chart.open_target.mem_nhds (hcone_sub_target hw.2.2))).eventually
            (e.open_source.mem_nhds hw.2.1))
          (W.chart.open_target.mem_nhds (hcone_sub_target hw.2.2)))).differentiableAt (by simp)
    rw [h1, pullbackSym2Field4_eq_matrix_mul, hpb_chart,
      ← pullbackSym2Field4_eq_matrix_mul (pullbackSym2Field4 (dev.gChart e) (e ∘ W.chart.symm))
          D.tipToConeMap w,
      pullbackSym2Field4_comp (dev.gChart e) hdiff_eW hdiff_tip]
    have hev : (e ∘ (Φ ∘ D.tipToConeMap)) =ᶠ[nhds w] ((e ∘ W.chart.symm) ∘ D.tipToConeMap) := by
      filter_upwards [hV_open.mem_nhds hw] with y hy using hcomp_eq y hy
    have hJ_eq : jacMatrix4 ((e ∘ W.chart.symm) ∘ D.tipToConeMap) w =
        jacMatrix4 (e ∘ (Φ ∘ D.tipToConeMap)) w := by
      ext μ α
      exact pderivE4_eq_of_eventuallyEq α
        (hev.symm.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)
    rw [pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul,
      hJ_eq, show ((e ∘ W.chart.symm) ∘ D.tipToConeMap) w =
        (e ∘ (Φ ∘ D.tipToConeMap)) w from (hcomp_eq w hw).symm]
  have htime_V : ∀ w ∈ V,
      dotProduct (fun μ => pderivE4 0 (fun q => e ((Φ ∘ D.tipToConeMap) q) μ) w)
        ((dev.gChart e (e ((Φ ∘ D.tipToConeMap) w))).mulVec
          (dev.timeVec e (e ((Φ ∘ D.tipToConeMap) w)))) < 0 := by
    intro w hw
    have hw_sub : w ∈ D.U_sub_tip := S.hP_old_sub_tip hw.1
    have hw_def := hw_sub
    rw [D.hU_sub_def] at hw_def
    let q_w := D.tipToConeMap w
    have hqw_coneR : q_w ∈ fullOpenCone4 R := hw.2.2
    have hqw_shrink : q_w ∈ shrinkingCone4 R := hcone_sub_shrink hqw_coneR
    have hqw_t : q_w ∈ W.chart.target := hcone_sub_target hqw_coneR
    -- Compute `jacMatrix4 D.tipToConeMap w * e₀ = patchFrame4 A.Z p_sy 0`!
    let s_w : ℝ := D.s_tip + w 0
    let y_w : Vec3 := D.y_tip + tipTriadCLM3 D.H_tip (spatialPart4 w)
    obtain ⟨hL_props, _, hball_props, _, _⟩ :=
      patchStopTime_props_and_open_domain dev hΛ W A
    have hyw_ball : y_w ∈ Metric.ball (0 : Vec3) A.a := by
      dsimp only [y_w]
      apply D.hy_in_ball_a
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx : ‖spatialPart4 w‖ < D.r_x := by
        simpa [Metric.mem_ball, dist_zero_right] using hw_def.2.2
      linarith [D.hrx_pos]
    have hsw_pos : 0 < s_w := by
      dsimp only [s_w]; linarith [hw_def.1, D.hru_le_stip4, D.hs_tip_pos]
    have hsw_lt_L : s_w < patchStopTime R A.𝒟_open A.Z y_w := by
      dsimp only [s_w, y_w]
      have hL_eq := D.hL_trans_def (spatialPart4 w)
      linarith [hw_def.2.1, hL_eq]
    have hray_adm : ∀ τ ∈ Icc 0 s_w,
        (τ, y_w) ∈ A.𝒟_open ∧ patchPos4 A.Z (τ, y_w) ∈ shrinkingCone4 R :=
      ((hball_props y_w hyw_ball).2.1 s_w ⟨hsw_pos.le, hsw_lt_L⟩).2
    have hpsy_open : (s_w, y_w) ∈ A.𝒟_open := (hray_adm s_w ⟨hsw_pos.le, le_rfl⟩).1
    have hU_deriv : ∀ μ : Fin 4,
        pderivE4 0 (fun q => D.tipToConeMap q μ) w = patchFrame4 A.Z (s_w, y_w) 0 μ := by
      intro μ
      have hline : HasDerivAt (fun τ : ℝ => mkSpacetimePt4 τ (spatialPart4 w)) (basisE4 0) (w 0) := by
        have heq : (fun τ : ℝ => mkSpacetimePt4 τ (spatialPart4 w)) =
            fun τ => mkSpacetimePt4 0 (spatialPart4 w) + τ • basisE4 0 := by
          funext τ; ext κ; fin_cases κ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
        rw [heq]
        simpa using ((hasDerivAt_id (w 0)).smul_const (basisE4 0)).const_add
          (mkSpacetimePt4 0 (spatialPart4 w))
      have hdiff_tip_μ : DifferentiableAt ℝ (fun q => D.tipToConeMap q μ) w :=
        (((coordCLM4 μ).contDiff.comp_contDiffOn D.htipToCone_cd).contDiffAt
          (D.hU_sub_open.mem_nhds hw_sub)).differentiableAt (by simp)
      have hw_eta : mkSpacetimePt4 (w 0) (spatialPart4 w) = w := mkSpacetimePt4_eta w
      have hd1 : HasDerivAt (fun τ : ℝ => D.tipToConeMap (mkSpacetimePt4 τ (spatialPart4 w)) μ)
          (pderivE4 0 (fun q => D.tipToConeMap q μ) w) (w 0) := by
        rw [← hw_eta] at hdiff_tip_μ
        have hc := hdiff_tip_μ.hasFDerivAt.comp_hasDerivAt (w 0) hline
        rwa [hw_eta] at hc
      have hd2 : HasDerivAt (fun τ : ℝ => D.tipToConeMap (mkSpacetimePt4 τ (spatialPart4 w)) μ)
          (patchFrame4 A.Z (s_w, y_w) 0 μ) (w 0) := by
        have hfn : (fun τ : ℝ => D.tipToConeMap (mkSpacetimePt4 τ (spatialPart4 w)) μ) =
            fun τ => ((coordCLM4 μ).comp state20Pos) (A.Z (D.s_tip + τ, y_w)) := by
          funext τ
          rw [D.htipToCone_def, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
          rfl
        rw [hfn]
        have hadd : HasDerivAt (fun τ : ℝ => D.s_tip + τ) 1 (w 0) := by
          simpa using (hasDerivAt_id (w 0)).const_add D.s_tip
        have hZ_d := (A.hZ_ode (s_w, y_w) hpsy_open).scomp (w 0) hadd
        rw [one_smul] at hZ_d
        have hc := ((coordCLM4 μ).comp state20Pos).hasFDerivAt.comp_hasDerivAt (w 0) hZ_d
        have hval : ((coordCLM4 μ).comp state20Pos)
            (geodesicFrameSpray20 (dev.pullbackMetric Φ) (A.Z (s_w, y_w))) =
            patchFrame4 A.Z (s_w, y_w) 0 μ := by
          change (state20Pos (geodesicFrameSpray20 (dev.pullbackMetric Φ) (A.Z (s_w, y_w)))) μ = _
          dsimp only [geodesicFrameSpray20, patchFrame4]
          rw [state20Pos_mkState20, piLp_sum_apply, Finset.sum_eq_single μ]
          · have hbμ : (basisE4 μ) μ = 1 := by
              fin_cases μ <;> simp [basisE4, EuclideanSpace.single]
            rw [PiLp.smul_apply, smul_eq_mul, hbμ, mul_one]
          · intro ν _ hne
            have hb0 : (basisE4 ν) μ = 0 := by
              fin_cases ν <;> fin_cases μ <;> simp [basisE4, EuclideanSpace.single] at hne ⊢
            rw [PiLp.smul_apply, smul_eq_mul, hb0, mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ μ))
        rwa [hval] at hc
      exact hd1.unique hd2
    -- Use `lorentzian_same_cone_timelike_neg` in chart `e` at `x_e := e (Φ q_w)`!
    let x_e := e (Φ q_w)
    have hxe_t : x_e ∈ e.target := e.map_source (hmaps_V hw)
    let g4 := dev.pullbackMetric Φ
    have hq_eq_pos : patchPos4 A.Z (s_w, y_w) = q_w := (D.htipToCone_def w).symm
    let U_vec : Fin 4 → ℝ := patchFrame4 A.Z (s_w, y_w) 0
    let T_vec : Fin 4 → ℝ := admObserverVec4 g4 q_w
    have hb_ray := A.hray_bounds (Metric.ball_subset_closedBall hyw_ball) hsw_pos.le hray_adm
    have hbU_ge1 : 1 ≤ - dotProduct U_vec ((g4 q_w).mulVec T_vec) := by
      have h1 := hb_ray.2.2.2.1
      rwa [hq_eq_pos] at h1
    have hU_unit : dotProduct U_vec ((g4 q_w).mulVec U_vec) = -1 := by
      have h1 := A.hZ_orth (s_w, y_w) hpsy_open 0 0
      change dotProduct U_vec ((g4 (patchPos4 A.Z (s_w, y_w))).mulVec U_vec) =
        minkowskiMetric4 _ 0 0 at h1
      rw [hq_eq_pos] at h1
      simpa [minkowskiMetric4] using h1
    have hpb_g4 : g4 q_w = pullbackSym2Field4 (dev.gChart e) (e ∘ W.chart.symm) q_w :=
      pullbackMetric_eq_chart_pullback dev W.compatible_chart
        hcone_open hcone_sub_target
        (fun y hy => W.eq_symm_on_target y (hcone_sub_target hy))
        hqw_coneR he (hmaps_V hw)
    have hT_unit : dotProduct T_vec ((g4 q_w).mulVec T_vec) = -1 := by
      have hsym_g4 : (g4 q_w).IsSymm := by
        rw [hpb_g4, pullbackSym2Field4_eq_matrix_mul, Matrix.IsSymm,
          Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          ((dev.vacuum_g e he).lorentzian.symm _
            (by dsimp only [Function.comp_apply]; rw [← W.eq_symm_on_target q_w hqw_t]; exact hxe_t)).eq,
          Matrix.mul_assoc]
      have hpos_n : 0 < admLapse4 g4 q_w :=
        lt_of_lt_of_le (inv_pos.mpr hΛ_pos) (W.lapse_bounds q_w hqw_shrink).2.1
      exact (admObserverCovec4_eq_and_unit g4 q_w hsym_g4
        (W.spatial_posDef q_w hqw_shrink) hpos_n).2
    let J_e := jacMatrix4 (e ∘ W.chart.symm) q_w
    let u_e : Fin 4 → ℝ := J_e.mulVec T_vec
    let v_e : Fin 4 → ℝ := J_e.mulVec U_vec
    let w_e : Fin 4 → ℝ := devUnitTimeVec4 dev e x_e
    have hxe_eq : e (W.chart.symm q_w) = x_e := by
      dsimp only [x_e]; rw [W.eq_symm_on_target q_w hqw_t]
    have hbilin_J : ∀ X Y : Fin 4 → ℝ,
        dotProduct (J_e.mulVec X) ((dev.gChart e x_e).mulVec (J_e.mulVec Y)) =
          dotProduct X ((g4 q_w).mulVec Y) := by
      intro X Y
      rw [hpb_g4, pullbackSym2Field4_eq_matrix_mul]
      dsimp only [Function.comp_apply, J_e]
      rw [hxe_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
      ring
    have hu_e_unit : dotProduct u_e ((dev.gChart e x_e).mulVec u_e) = -1 := by
      rw [hbilin_J, hT_unit]
    have hv_e_unit : dotProduct v_e ((dev.gChart e x_e).mulVec v_e) = -1 := by
      rw [hbilin_J, hU_unit]
    have hv_e_ne : v_e ≠ 0 := by
      intro h0; rw [h0, zero_dotProduct] at hv_e_unit; norm_num at hv_e_unit
    have hv_u_le : dotProduct v_e ((dev.gChart e x_e).mulVec u_e) ≤ 0 := by
      rw [hbilin_J]; linarith [hbU_ge1]
    obtain ⟨_, hw_unit_all, _, hw_iff_all⟩ := devUnitTimeVec4_props dev
    have hw_e_unit : dotProduct w_e ((dev.gChart e x_e).mulVec w_e) = -1 :=
      hw_unit_all e he x_e hxe_t
    have hw_u_lt : dotProduct w_e ((dev.gChart e x_e).mulVec u_e) < 0 := by
      have hsym_ge := ((dev.vacuum_g e he).lorentzian.symm x_e hxe_t).eq
      have hcomm : dotProduct w_e ((dev.gChart e x_e).mulVec u_e) =
          dotProduct u_e ((dev.gChart e x_e).mulVec w_e) := by
        have h1 : ∀ a b, dev.gChart e x_e a b = dev.gChart e x_e b a := fun a b =>
          (congrFun (congrFun hsym_ge a) b).symm
        unfold Matrix.mulVec
        unfold dotProduct
        simp only [Fin.sum_univ_four]
        rw [h1 0 1, h1 0 2, h1 0 3, h1 1 2, h1 1 3, h1 2 3]
        ring1
      rw [hcomm, hw_iff_all e he x_e hxe_t u_e]
      have htp := pullbackTimePairing_eq_chart_pullback dev W.compatible_chart
        hcone_open hcone_sub_target
        (fun y hy => W.eq_symm_on_target y (hcone_sub_target hy))
        hqw_coneR he (hmaps_V hw) T_vec
      dsimp only [u_e, J_e]
      rw [← hxe_eq, ← htp]
      exact W.t_future_increasing q_w hqw_shrink
    have hvw_neg := lorentzian_same_cone_timelike_neg
      (dev.vacuum_g e he).lorentzian hxe_t hu_e_unit hv_e_ne
      (by linarith [hv_e_unit]) hv_u_le
      (by linarith [hw_e_unit]) hw_u_lt.le
    -- Finally identify `fun μ => pderivE4 0 (e ((Φ ∘ D.tipToConeMap) ·) μ) w` with `v_e`!
    have hve_eq : (fun μ => pderivE4 0 (fun q => e ((Φ ∘ D.tipToConeMap) q) μ) w) = v_e := by
      have hev : (e ∘ (Φ ∘ D.tipToConeMap)) =ᶠ[nhds w] ((e ∘ W.chart.symm) ∘ D.tipToConeMap) := by
        filter_upwards [hV_open.mem_nhds hw] with y hy using hcomp_eq y hy
      have hdiff_tip : DifferentiableAt ℝ D.tipToConeMap w :=
        (D.htipToCone_cd.contDiffAt (D.hU_sub_open.mem_nhds hw_sub)).differentiableAt (by simp)
      have hdiff_eW : DifferentiableAt ℝ (e ∘ W.chart.symm) q_w :=
        ((W.compatible_chart.contDiff_to_atlas e he).contDiffAt
          (Filter.inter_mem
            ((W.chart.continuousOn_symm.continuousAt
              (W.chart.open_target.mem_nhds hqw_t)).eventually (e.open_source.mem_nhds hw.2.1))
            (W.chart.open_target.mem_nhds hqw_t))).differentiableAt (by simp)
      ext μ
      rw [show pderivE4 0 (fun q => e ((Φ ∘ D.tipToConeMap) q) μ) w =
          pderivE4 0 (fun q => ((e ∘ W.chart.symm) (D.tipToConeMap q)) μ) w from
        pderivE4_eq_of_eventuallyEq 0
          (hev.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)]
      have hchain := jacMatrix4_comp hdiff_eW hdiff_tip
      have hentry := congrFun (congrFun hchain μ) 0
      dsimp only [v_e, J_e, Matrix.mulVec, dotProduct]
      rw [show pderivE4 0 (fun q => ((e ∘ W.chart.symm) (D.tipToConeMap q)) μ) w =
          jacMatrix4 ((e ∘ W.chart.symm) ∘ D.tipToConeMap) w μ 0 from rfl, hentry]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      change jacMatrix4 (e ∘ W.chart.symm) q_w μ α * pderivE4 0 (fun q => D.tipToConeMap q α) w = _
      rw [hU_deriv α]
    rw [hve_eq]
    exact (hw_iff_all e he x_e hxe_t v_e).mp hvw_neg
  exact ⟨e, V, he, hV_open, hz_V, Set.inter_subset_left, hmaps_V, hcd_V, hiso_V, htime_V⟩

/-- **Unique Continuation on Overlaps (`SyncPastLocalIsometry4.eq_on_inter`)**:
Any two past-closed local isometries `(U₁, ψ₁)` and `(U₂, ψ₂)` on `S.P` agree identically on
`U₁ ∩ U₂` by 1D vertical geodesic uniqueness from `S.P_old`. -/
theorem SyncPastLocalIsometry4.eq_on_inter
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U₁ U₂ : Set SpacetimePt4} {ψ₁ ψ₂ : SpacetimePt4 → M}
    (h₁ : SyncPastLocalIsometry4 S U₁ ψ₁)
    (h₂ : SyncPastLocalIsometry4 S U₂ ψ₂) :
    ∀ z ∈ U₁ ∩ U₂, ψ₁ z = ψ₂ z := by
  intro z ⟨hz₁, hz₂⟩
  by_cases hz_old : z ∈ S.P_old
  · rw [h₁.heq_old z hz_old, h₂.heq_old z hz_old]
  · have hz_P : z ∈ S.P := h₁.hU_sub_P hz₁
    have huz_gt : S.u_slice / 2 < z 0 := by
      by_contra hle
      exact hz_old (S.hlow_in_P_old z hz_P (not_lt.mp hle))
    let a_lo : ℝ := S.u_slice
    let b_hi : ℝ := z 0
    have hab : a_lo < b_hi := by
      dsimp only [a_lo, b_hi]
      linarith [S.hu_slice_neg, huz_gt]
    let x := spatialPart4 z
    let σ₁ : ℝ → M := fun r => ψ₁ (mkSpacetimePt4 r x)
    let σ₂ : ℝ → M := fun r => ψ₂ (mkSpacetimePt4 r x)
    have hseg_U : ∀ r ∈ Icc a_lo b_hi,
        mkSpacetimePt4 r x ∈ U₁ ∧ mkSpacetimePt4 r x ∈ U₂ := by
      intro r hr
      have hgt_base : S.u_base < r := lt_of_lt_of_le S.hu_base_lt_slice hr.1
      exact ⟨h₁.vert_down_and_truncPast_sub.1 z hz₁ r ⟨hgt_base, hr.2⟩,
             h₂.vert_down_and_truncPast_sub.1 z hz₂ r ⟨hgt_base, hr.2⟩⟩
    have hline_cont : Continuous (fun r : ℝ => mkSpacetimePt4 r x) := by
      have heq : (fun r : ℝ => mkSpacetimePt4 r x) =
          fun r => mkSpacetimePt4 0 x + r • basisE4 0 := by
        funext r; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
    have hcont₁ : ContinuousOn σ₁ (Icc a_lo b_hi) := fun r hr =>
      ContinuousAt.continuousWithinAt
        ((h₁.continuousAt_and_any_chart (hseg_U r hr).1).1.tendsto.comp
          (hline_cont.continuousAt (x := r)).tendsto)
    have hcont₂ : ContinuousOn σ₂ (Icc a_lo b_hi) := fun r hr =>
      ContinuousAt.continuousWithinAt
        ((h₂.continuousAt_and_any_chart (hseg_U r hr).2).1.tendsto.comp
          (hline_cont.continuousAt (x := r)).tendsto)
    let ε₀ : ℝ := -(S.u_slice / 2)
    have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; linarith [S.hu_slice_neg]
    have hinit : ∀ r ∈ Icc a_lo (min b_hi (a_lo + ε₀)), σ₁ r = σ₂ r := by
      intro r hr
      have hr_P : mkSpacetimePt4 r x ∈ S.P :=
        h₁.hU_sub_P (hseg_U r ⟨hr.1, le_trans hr.2 (min_le_left _ _)⟩).1
      have hr_le : (mkSpacetimePt4 r x) 0 ≤ S.u_slice / 2 := by
        rw [mkSpacetimePt4_zero]
        have hle2 : r ≤ a_lo + ε₀ := le_trans hr.2 (min_le_right _ _)
        dsimp only [a_lo, ε₀] at hle2; linarith
      have hr_old : mkSpacetimePt4 r x ∈ S.P_old := S.hlow_in_P_old _ hr_P hr_le
      dsimp only [σ₁, σ₂]
      rw [h₁.heq_old _ hr_old, h₂.heq_old _ hr_old]
    have hall := geodesic_unique_on_Icc_in_M dev hab hcont₁ hcont₂
      (fun u hu e he hσu => by
        obtain ⟨δ, hδ, hsrc, hcd, hode⟩ := h₁.vertical_geodesic_at (hseg_U u hu).1 he hσu
        exact ⟨δ, hδ, fun r hr => (hsrc r hr).2, hcd.of_le (by simp),
          fun r hr ρ => (hode r hr).2.2 ρ⟩)
      (fun u hu e he hσu => by
        obtain ⟨δ, hδ, hsrc, hcd, hode⟩ := h₂.vertical_geodesic_at (hseg_U u hu).2 he hσu
        exact ⟨δ, hδ, fun r hr => (hsrc r hr).2, hcd.of_le (by simp),
          fun r hr ρ => (hode r hr).2.2 ρ⟩)
      hε₀_pos hinit
    have hend := hall b_hi ⟨hab.le, le_rfl⟩
    dsimp only [σ₁, σ₂, b_hi, x] at hend
    rwa [mkSpacetimePt4_eta z] at hend

/-- Canonical maximal open past-closed domain `U_max ⊆ S.P` admitting a `SyncPastLocalIsometry4`. -/
def maxSyncDomain4
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T) : Set SpacetimePt4 :=
  {z : SpacetimePt4 | ∃ (U : Set SpacetimePt4) (ψ : SpacetimePt4 → M),
    SyncPastLocalIsometry4 S U ψ ∧ z ∈ U}

/-- Canonical maximal local isometry map `ψ_max : SpacetimePt4 → M` on `maxSyncDomain4 S`. -/
def maxSyncMap4
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T) : SpacetimePt4 → M :=
  fun z =>
    open Classical in
    if h : z ∈ maxSyncDomain4 S then
      Classical.choose (Classical.choose_spec h) z
    else
      Φ (D.tipToConeMap z)

/-- `(maxSyncDomain4 S, maxSyncMap4 S)` is a `SyncPastLocalIsometry4` containing and extending
every `SyncPastLocalIsometry4 S U ψ`. -/
theorem syncPastLocalIsometry4_max
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T) :
    SyncPastLocalIsometry4 S (maxSyncDomain4 S) (maxSyncMap4 S) ∧
    ∀ {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M},
      SyncPastLocalIsometry4 S U ψ →
      U ⊆ maxSyncDomain4 S ∧ ∀ z ∈ U, maxSyncMap4 S z = ψ z := by
  have hext : ∀ {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M},
      SyncPastLocalIsometry4 S U ψ →
      U ⊆ maxSyncDomain4 S ∧ ∀ z ∈ U, maxSyncMap4 S z = ψ z := by
    intro U ψ hUψ
    have hsub : U ⊆ maxSyncDomain4 S := fun z hz => ⟨U, ψ, hUψ, hz⟩
    refine ⟨hsub, fun z hz => ?_⟩
    have hz_max : z ∈ maxSyncDomain4 S := hsub hz
    classical
    unfold maxSyncMap4
    simp only [hz_max, ↓reduceDIte]
    let U' := Classical.choose hz_max
    let ψ' := Classical.choose (Classical.choose_spec hz_max)
    obtain ⟨hU'ψ', hz_U'⟩ := Classical.choose_spec (Classical.choose_spec hz_max)
    exact hU'ψ'.eq_on_inter hUψ z ⟨hz_U', hz⟩
  have hbase := syncPastLocalIsometry4_P_old hR hΛ S
  refine ⟨?_, fun h => hext h⟩
  refine {
    hU_open := isOpen_iff_forall_mem_open.mpr fun z hz => by
      obtain ⟨U, ψ, hUψ, hzU⟩ := hz
      exact ⟨U, (hext hUψ).1, hUψ.hU_open, hzU⟩
    hU_sub_P := fun z ⟨U, ψ, hUψ, hzU⟩ => hUψ.hU_sub_P hzU
    hP_old_sub := (hext hbase).1
    heq_old := fun z hz => (hext hbase).2 z hz
    hpast_closed := fun hu1 hu12 hγ ⟨U, ψ, hUψ, hz2⟩ u hu =>
      ⟨U, ψ, hUψ, hUψ.hpast_closed hu1 hu12 hγ hz2 u hu⟩
    hchart_iso := fun z ⟨U, ψ, hUψ, hzU⟩ => by
      obtain ⟨e, V, he, hV_open, hzV, hV_sub, hmaps, hcd, hiso, htime⟩ :=
        hUψ.hchart_iso z hzU
      have heq_V : ∀ w ∈ V, maxSyncMap4 S w = ψ w := fun w hw =>
        (hext hUψ).2 w (hV_sub hw)
      have hev_V : ∀ w ∈ V, (e ∘ maxSyncMap4 S) =ᶠ[nhds w] (e ∘ ψ) := fun w hw => by
        filter_upwards [hV_open.mem_nhds hw] with y hy
        dsimp only [Function.comp_apply]; rw [heq_V y hy]
      refine ⟨e, V, he, hV_open, hzV, Subset.trans hV_sub (hext hUψ).1,
        fun w hw => by rw [heq_V w hw]; exact hmaps hw,
        hcd.congr (fun w hw => by dsimp only [Function.comp_apply]; rw [heq_V w hw]),
        fun w hw => ?_, fun w hw => ?_⟩
      · rw [hiso w hw, pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul]
        have hJ : jacMatrix4 (e ∘ ψ) w = jacMatrix4 (e ∘ maxSyncMap4 S) w := by
          ext μ α
          exact pderivE4_eq_of_eventuallyEq α
            ((hev_V w hw).symm.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)
        rw [hJ]; dsimp only [Function.comp_apply]; rw [heq_V w hw]
      · have hv_eq : (fun μ => pderivE4 0 (fun q => e (maxSyncMap4 S q) μ) w) =
            (fun μ => pderivE4 0 (fun q => e (ψ q) μ) w) := by
          ext μ
          exact pderivE4_eq_of_eventuallyEq 0
            ((hev_V w hw).mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)
        rw [hv_eq, heq_V w hw]
        exact htime w hw
  }




/-- Promotes `fderiv ℝ F z₀ : SpacetimePt4 →L[ℝ] SpacetimePt4` to a `ContinuousLinearEquiv`
whenever `F` is differentiable at `z₀` and `(jacMatrix4 F z₀).det` is a unit. -/
lemma fderiv_equiv_of_isUnit_jacMatrix4
    {F : SpacetimePt4 → SpacetimePt4} {z₀ : SpacetimePt4}
    (hd : DifferentiableAt ℝ F z₀) (hunit : IsUnit (jacMatrix4 F z₀).det) :
    ∃ e_lin : SpacetimePt4 ≃L[ℝ] SpacetimePt4,
      (e_lin : SpacetimePt4 →L[ℝ] SpacetimePt4) = fderiv ℝ F z₀ := by
  let J := jacMatrix4 F z₀
  let J_inv := J⁻¹
  have hJJ : J * J_inv = 1 := Matrix.mul_nonsing_inv J hunit
  have hinvJ : J_inv * J = 1 := Matrix.nonsing_inv_mul J hunit
  let L : SpacetimePt4 →L[ℝ] SpacetimePt4 := fderiv ℝ F z₀
  let L_inv : SpacetimePt4 →L[ℝ] SpacetimePt4 :=
    ∑ μ : Fin 4, ∑ ν : Fin 4, J_inv μ ν • ((coordCLM4 ν).smulRight (basisE4 μ))
  have hL_coord : ∀ (v : SpacetimePt4) (μ : Fin 4),
      (L v) μ = ∑ ν : Fin 4, J μ ν * v ν := by
    intro v μ
    dsimp only [L]
    rw [fderiv_spacetimePt4_apply hd v, spacetimePt4_sum_apply]
    change (∑ x : Fin 4, ((∑ a : Fin 4, J x a * v a) • basisE4 x) μ) = _
    have h1 : ∀ x : Fin 4,
        ((∑ a : Fin 4, J x a * v a) • basisE4 x) μ =
          if μ = x then ∑ a : Fin 4, J x a * v a else 0 := by
      intro x
      change (∑ a : Fin 4, J x a * v a) * basisE4 x μ = _
      rw [basisE4_apply]
      split_ifs <;> ring1
    simp_rw [h1]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hLinv_coord : ∀ (w : SpacetimePt4) (μ : Fin 4),
      (L_inv w) μ = ∑ ν : Fin 4, J_inv μ ν * w ν := by
    intro w μ
    dsimp only [L_inv]
    simp only [_root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, spacetimePt4_sum_apply]
    have h1 : ∀ x : Fin 4,
        (∑ ν : Fin 4, (J_inv x ν • (coordCLM4 ν w) • basisE4 x) μ) =
          if μ = x then ∑ ν : Fin 4, J_inv x ν * w ν else 0 := by
      intro x
      have h2 : ∀ ν : Fin 4,
          (J_inv x ν • (coordCLM4 ν w) • basisE4 x) μ = J_inv x ν * w ν * basisE4 x μ := by
        intro ν
        change J_inv x ν * (w ν * basisE4 x μ) = J_inv x ν * w ν * basisE4 x μ
        ring1
      simp_rw [h2, ← Finset.sum_mul, basisE4_apply]
      split_ifs <;> ring1
    simp_rw [h1]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hleft : Function.LeftInverse L_inv L := by
    intro v; ext α
    rw [hLinv_coord (L v) α]
    simp_rw [hL_coord v]
    have hmul : ∑ ν : Fin 4, J_inv α ν * (∑ β : Fin 4, J ν β * v β) =
        ∑ β : Fin 4, (J_inv * J) α β * v β := by
      simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => by ring1
    rw [hmul, hinvJ]
    simp [Matrix.one_apply]
  have hright : Function.RightInverse L_inv L := by
    intro w; ext α
    rw [hL_coord (L_inv w) α]
    simp_rw [hLinv_coord w]
    have hmul : ∑ ν : Fin 4, J α ν * (∑ β : Fin 4, J_inv ν β * w β) =
        ∑ β : Fin 4, (J * J_inv) α β * w β := by
      simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => by ring1
    rw [hmul, hJJ]
    simp [Matrix.one_apply]
  exact ⟨ContinuousLinearEquiv.equivOfInverse L L_inv hleft hright, rfl⟩

/-- Global chart-preimage regularity and smooth local inverse homeomorphisms for any
`SyncPastLocalIsometry4 S U ψ` and any atlas chart `e ∈ dev.atlas.charts`. -/
lemma SyncPastLocalIsometry4.chart_preimage_props
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ)
    {e : OpenPartialHomeomorph M SpacetimePt4} (he : e ∈ dev.atlas.charts) :
    let W_e := U ∩ ψ ⁻¹' e.source
    IsOpen W_e ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (e ∘ ψ) W_e ∧
    (∀ z ∈ W_e, T.g_sync z = pullbackSym2Field4 (dev.gChart e) (e ∘ ψ) z) ∧
    (∀ z ∈ W_e, IsUnit (jacMatrix4 (e ∘ ψ) z).det) ∧
    (∀ z ∈ W_e,
      dotProduct (fun μ => pderivE4 0 (fun q => e (ψ q) μ) z)
        ((dev.gChart e (e (ψ z))).mulVec (dev.timeVec e (e (ψ z)))) < 0) ∧
    (∀ z₀ ∈ W_e,
      ∃ e_loc : OpenPartialHomeomorph SpacetimePt4 SpacetimePt4,
        z₀ ∈ e_loc.source ∧
        (e ∘ ψ) z₀ ∈ e_loc.target ∧
        (e_loc : SpacetimePt4 → SpacetimePt4) = e ∘ ψ ∧
        ContDiffOn ℝ (⊤ : ℕ∞) e_loc.symm (e_loc.target ∩ e_loc.symm ⁻¹' W_e)) := by
  intro W_e
  have hW_open : IsOpen W_e := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hψz⟩
    exact Filter.inter_mem (hUψ.hU_open.mem_nhds hzU)
      ((hUψ.continuousAt_and_any_chart hzU).1.eventually (e.open_source.mem_nhds hψz))
  have hpt : ∀ z ∈ W_e,
      ContDiffAt ℝ (⊤ : ℕ∞) (e ∘ ψ) z ∧
      T.g_sync z = pullbackSym2Field4 (dev.gChart e) (e ∘ ψ) z ∧
      IsUnit (jacMatrix4 (e ∘ ψ) z).det ∧
      dotProduct (fun μ => pderivE4 0 (fun q => e (ψ q) μ) z)
        ((dev.gChart e (e (ψ z))).mulVec (dev.timeVec e (e (ψ z)))) < 0 := by
    rintro z ⟨hzU, hψz⟩
    obtain ⟨V, hV_open, hzV, _, _, hcd, hiso, hunit, htime⟩ :=
      (hUψ.continuousAt_and_any_chart hzU).2 e he hψz
    exact ⟨hcd.contDiffAt (hV_open.mem_nhds hzV), hiso z hzV, hunit z hzV, htime z hzV⟩
  have hcd_We : ContDiffOn ℝ (⊤ : ℕ∞) (e ∘ ψ) W_e := fun z hz =>
    (hpt z hz).1.contDiffWithinAt
  refine ⟨hW_open, hcd_We, fun z hz => (hpt z hz).2.1, fun z hz => (hpt z hz).2.2.1,
    fun z hz => (hpt z hz).2.2.2, fun z₀ hz₀ => ?_⟩
  let F : SpacetimePt4 → SpacetimePt4 := e ∘ ψ
  have hcd₀ : ContDiffAt ℝ (⊤ : ℕ∞) F z₀ := (hpt z₀ hz₀).1
  obtain ⟨e_lin₀, he_lin₀⟩ :=
    fderiv_equiv_of_isUnit_jacMatrix4 (hcd₀.differentiableAt (by simp)) (hpt z₀ hz₀).2.2.1
  have hfderiv₀ : HasFDerivAt F (e_lin₀ : SpacetimePt4 →L[ℝ] SpacetimePt4) z₀ := by
    rw [he_lin₀]; exact (hcd₀.differentiableAt (by simp)).hasFDerivAt
  let e_loc := hcd₀.toOpenPartialHomeomorph F hfderiv₀ (by simp)
  have hcoe : (e_loc : SpacetimePt4 → SpacetimePt4) = F :=
    hcd₀.toOpenPartialHomeomorph_coe hfderiv₀ (by simp)
  refine ⟨e_loc, hcd₀.mem_toOpenPartialHomeomorph_source hfderiv₀ (by simp),
    hcd₀.image_mem_toOpenPartialHomeomorph_target hfderiv₀ (by simp), hcoe, ?_⟩
  intro y hy
  let z := e_loc.symm y
  have hz_src : z ∈ e_loc.source := e_loc.map_target hy.1
  have hz_We : z ∈ W_e := hy.2
  have hFz : F z = y := by
    rw [← hcoe]; exact e_loc.right_inv hy.1
  have hcd_z : ContDiffAt ℝ (⊤ : ℕ∞) F z := (hpt z hz_We).1
  obtain ⟨e_lin_z, he_lin_z⟩ :=
    fderiv_equiv_of_isUnit_jacMatrix4 (hcd_z.differentiableAt (by simp)) (hpt z hz_We).2.2.1
  have hfderiv_z : HasFDerivAt F (e_lin_z : SpacetimePt4 →L[ℝ] SpacetimePt4) z := by
    rw [he_lin_z]; exact (hcd_z.differentiableAt (by simp)).hasFDerivAt
  have hcd_inv_z : ContDiffAt ℝ (⊤ : ℕ∞) (hcd_z.localInverse hfderiv_z (by simp)) y := by
    rw [← hFz]; exact hcd_z.to_localInverse hfderiv_z (by simp)
  have hstrict_z : HasStrictFDerivAt F (e_lin_z : SpacetimePt4 →L[ℝ] SpacetimePt4) z :=
    hcd_z.hasStrictFDerivAt' hfderiv_z (by simp)
  have hleft_ev : ∀ᶠ z' in nhds z,
      hcd_z.localInverse hfderiv_z (by simp) (F z') = z' :=
    hstrict_z.eventually_left_inverse
  have hev_y : e_loc.symm =ᶠ[nhds y] hcd_z.localInverse hfderiv_z (by simp) := by
    have hcont_symm : ContinuousAt e_loc.symm y := e_loc.continuousAt_symm hy.1
    filter_upwards [e_loc.open_target.mem_nhds hy.1, hcont_symm.eventually hleft_ev] with y' hy'_t hy'_eq
    have hFy' : F (e_loc.symm y') = y' := by
      rw [← hcoe]; exact e_loc.right_inv hy'_t
    rw [hFy'] at hy'_eq
    exact hy'_eq.symm
  exact (hcd_inv_z.congr_of_eventuallyEq hev_y).contDiffWithinAt

/-- `ψ` maps every open subset `O_sub ⊆ U` to an open subset `ψ '' O_sub ⊆ M`. -/
lemma SyncPastLocalIsometry4.isOpenMap_on
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ)
    {O_sub : Set SpacetimePt4} (hO_sub : O_sub ⊆ U) (hO_open : IsOpen O_sub) :
    IsOpen (ψ '' O_sub) := by
  rw [isOpen_iff_forall_mem_open]
  rintro m ⟨z₀, hz₀_O, rfl⟩
  have hz₀_U : z₀ ∈ U := hO_sub hz₀_O
  obtain ⟨e, he, hψz₀_e⟩ := dev.atlas.covers (ψ z₀)
  obtain ⟨hWe_open, _, _, _, _, hloc⟩ := hUψ.chart_preimage_props he
  obtain ⟨e_loc, hz₀_src, _, hcoe, _⟩ := hloc z₀ ⟨hz₀_U, hψz₀_e⟩
  let B_src : Set SpacetimePt4 := (O_sub ∩ (U ∩ ψ ⁻¹' e.source)) ∩ e_loc.source
  have hB_open : IsOpen B_src := (hO_open.inter hWe_open).inter e_loc.open_source
  have hz₀_B : z₀ ∈ B_src := ⟨⟨hz₀_O, ⟨hz₀_U, hψz₀_e⟩⟩, hz₀_src⟩
  have himg_open : IsOpen (e_loc '' B_src) :=
    e_loc.isOpen_image_of_subset_source hB_open Set.inter_subset_right
  let U_M : Set M := e.source ∩ e ⁻¹' (e_loc '' B_src)
  have hUM_open : IsOpen U_M :=
    e.continuousOn.isOpen_inter_preimage e.open_source himg_open
  refine ⟨U_M, ?_, hUM_open, ⟨hψz₀_e, ⟨z₀, hz₀_B, by rw [hcoe]; rfl⟩⟩⟩
  rintro m' ⟨hm'_e, z, hz_B, h_eq⟩
  rw [hcoe] at h_eq
  have hm'_eq : m' = ψ z := by
    calc m' = e.symm (e m') := (e.left_inv hm'_e).symm
      _ = e.symm ((e ∘ ψ) z) := by rw [← h_eq]
      _ = ψ z := e.left_inv hz_B.1.2.2
  rw [hm'_eq]
  exact Set.mem_image_of_mem ψ hz_B.1.1

/-- Connected-interval uniqueness of continuous lifts into `(U, ψ)`. -/
lemma SyncPastLocalIsometry4.lift_unique_on_Icc
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ)
    {a b : ℝ} (_hab : a ≤ b)
    {ζ₁ ζ₂ : ℝ → SpacetimePt4}
    (hc₁ : ContinuousOn ζ₁ (Icc a b)) (hc₂ : ContinuousOn ζ₂ (Icc a b))
    (hm₁ : MapsTo ζ₁ (Icc a b) U) (_hm₂ : MapsTo ζ₂ (Icc a b) U)
    (hψ_eq : ∀ s ∈ Icc a b, ψ (ζ₁ s) = ψ (ζ₂ s))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc a b) (hinit : ζ₁ s₀ = ζ₂ s₀) :
    ∀ s ∈ Icc a b, ζ₁ s = ζ₂ s := by
  let S_eq : Set (Icc a b) := {s : Icc a b | ζ₁ s.1 = ζ₂ s.1}
  have hS_closed : IsClosed S_eq :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hc₁)
      (continuousOn_iff_continuous_domRestrict.mp hc₂)
  have hS_open : IsOpen S_eq := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨s, hs⟩ (heq_s : ζ₁ s = ζ₂ s)
    have hz_U : ζ₁ s ∈ U := hm₁ hs
    obtain ⟨e, he, hψ_e⟩ := dev.atlas.covers (ψ (ζ₁ s))
    obtain ⟨hWe_open, _, _, _, _, hloc⟩ := hUψ.chart_preimage_props he
    obtain ⟨e_loc, hz_src, _, hcoe, _⟩ := hloc (ζ₁ s) ⟨hz_U, hψ_e⟩
    let O_src : Set SpacetimePt4 := (U ∩ ψ ⁻¹' e.source) ∩ e_loc.source
    have hO_open : IsOpen O_src := hWe_open.inter e_loc.open_source
    have hz1_O : ζ₁ s ∈ O_src := ⟨⟨hz_U, hψ_e⟩, hz_src⟩
    have hz2_O : ζ₂ s ∈ O_src := heq_s ▸ hz1_O
    have hc1_sub : ContinuousAt (fun x : Icc a b => ζ₁ x.1) ⟨s, hs⟩ :=
      (continuousOn_iff_continuous_domRestrict.mp hc₁).continuousAt
    have hc2_sub : ContinuousAt (fun x : Icc a b => ζ₂ x.1) ⟨s, hs⟩ :=
      (continuousOn_iff_continuous_domRestrict.mp hc₂).continuousAt
    filter_upwards [hc1_sub.eventually (hO_open.mem_nhds hz1_O),
      hc2_sub.eventually (hO_open.mem_nhds hz2_O)] with ⟨r, hr⟩ hr1 hr2
    refine e_loc.injOn hr1.2 hr2.2 ?_
    rw [hcoe]
    dsimp only [Function.comp_apply]
    rw [hψ_eq r hr]
  have hconn : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have hS_univ : S_eq = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨s₀, hs₀⟩, hinit⟩
  intro s hs
  have hmem : (⟨s, hs⟩ : Icc a b) ∈ S_eq := by rw [hS_univ]; trivial
  exact hmem

/-- Pushing forward any `IsSyncFutureCausalSeg4 T.g_sync U a b σ` along `ψ` yields an
`IsFutureCausalSegmentAtlas4` in `(M, dev)`. -/
lemma SyncPastLocalIsometry4.map_syncFutureCausalSeg
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ)
    {a b : ℝ} {σ : ℝ → SpacetimePt4}
    (hσ : IsSyncFutureCausalSeg4 T.g_sync U a b σ) :
    IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b (ψ ∘ σ) := by
  obtain ⟨K_σ, hlip_σ⟩ := hσ.lipschitz
  have hcont_ψσ : ContinuousOn (ψ ∘ σ) (Icc a b) := fun s hs =>
    show Tendsto (ψ ∘ σ) (𝓝[Icc a b] s) (nhds ((ψ ∘ σ) s)) from
      (hUψ.continuousAt_and_any_chart (hσ.maps_to s hs)).1.tendsto.comp
        (hlip_σ.continuousOn s hs).tendsto
  refine {
    le_ab := hσ.le_ab
    continuousOn := hcont_ψσ
    locally_lipschitz := fun e he s₁ s₂ has₁ hs₁₂ hs₂b hmaps_e => ?_
    ae_future_causal := fun e he => ?_
  }
  · obtain ⟨hWe_open, hcd_We, _, _, _, _⟩ := hUψ.chart_preimage_props he
    have hsub : Icc s₁ s₂ ⊆ Icc a b := Icc_subset_Icc has₁ hs₂b
    have hmaps_We : MapsTo σ (Icc s₁ s₂) (U ∩ ψ ⁻¹' e.source) := fun s hs =>
      ⟨hσ.maps_to s (hsub hs), hmaps_e hs⟩
    exact (lipschitzOnWith_comp_contDiffOn4 hs₁₂ (hlip_σ.mono hsub) hWe_open
      (hcd_We.of_le (by simp)) hmaps_We).1
  · obtain ⟨hWe_open, hcd_We, hiso_We, hunit_We, htime_We, _⟩ := hUψ.chart_preimage_props he
    let W_e := U ∩ ψ ⁻¹' e.source
    let Q_pairs : Set (ℚ × ℚ) :=
      {p : ℚ × ℚ | a < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) < b ∧
        MapsTo σ (Icc (p.1 : ℝ) (p.2 : ℝ)) W_e}
    have hQ_count : Q_pairs.Countable := Set.to_countable Q_pairs
    have hQ_ae : ∀ p : Q_pairs, ∀ᵐ s : ℝ ∂volume, s ∈ Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) →
        ∀ μ : Fin 4,
          deriv (fun r => (e ∘ ψ) (σ r) μ) s =
            ((jacMatrix4 (e ∘ ψ) (σ s)).mulVec
              (fun α => deriv (fun r => σ r α) s)) μ := by
      intro p
      have hsub : Icc (p.1.1 : ℝ) (p.1.2 : ℝ) ⊆ Icc a b :=
        Icc_subset_Icc p.2.1.le p.2.2.2.1.le
      exact (lipschitzOnWith_comp_contDiffOn4 p.2.2.1 (hlip_σ.mono hsub) hWe_open
        (hcd_We.of_le (by simp)) p.2.2.2.2).2
    have : Countable Q_pairs := hQ_count.to_subtype
    obtain ⟨_, hw_unit_all, _, hw_iff_all⟩ := devUnitTimeVec4_props dev
    filter_upwards [hσ.ae_causal, ae_all_iff.mpr hQ_ae] with s hcas_σ hchain hs_ioo hs_src
    obtain ⟨hq_σ, hv0_pos⟩ := hcas_σ hs_ioo
    have hs_We : σ s ∈ W_e := ⟨hσ.maps_to s (Ioo_subset_Icc_self hs_ioo), hs_src⟩
    have hnhds : Icc a b ∩ σ ⁻¹' W_e ∈ nhdsWithin s (Icc a b) :=
      inter_mem self_mem_nhdsWithin
        ((hlip_σ.continuousOn s (Ioo_subset_Icc_self hs_ioo)).eventually
          (hWe_open.mem_nhds hs_We))
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
    obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ :=
      exists_rat_btwn (max_lt hs_ioo.1 (by linarith) : max a (s - δ / 2) < s)
    obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ :=
      exists_rat_btwn (lt_min hs_ioo.2 (by linarith) : s < min b (s + δ / 2))
    have hqp : (q₁, q₂) ∈ Q_pairs := by
      refine ⟨lt_of_le_of_lt (le_max_left _ _) hq₁_gt, (lt_trans hq₁_lt hq₂_gt).le,
        lt_of_lt_of_le hq₂_lt (min_le_left _ _), fun r hr => ?_⟩
      have hr_ab : r ∈ Icc a b :=
        ⟨le_trans (le_max_left _ _) (le_trans hq₁_gt.le hr.1),
          le_trans hr.2 (le_trans hq₂_lt.le (min_le_left _ _))⟩
      have hr_ball : r ∈ Metric.ball s δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : s - δ / 2 < (q₁ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq₁_gt
        have h2 : (q₂ : ℝ) < s + δ / 2 := lt_of_lt_of_le hq₂_lt (min_le_right _ _)
        exact ⟨by linarith [hr.1, h1, hδ_pos], by linarith [hr.2, h2, hδ_pos]⟩
      exact (hδ_sub ⟨hr_ball, hr_ab⟩).2
    let v_σ : Fin 4 → ℝ := fun α => deriv (fun r => σ r α) s
    let J := jacMatrix4 (e ∘ ψ) (σ s)
    let v_e : Fin 4 → ℝ := fun μ => deriv (fun r => e ((ψ ∘ σ) r) μ) s
    have hve_eq : v_e = J.mulVec v_σ :=
      funext fun μ => hchain ⟨(q₁, q₂), hqp⟩ ⟨hq₁_lt, hq₂_gt⟩ μ
    let x_e := e ((ψ ∘ σ) s)
    have hxe_t : x_e ∈ e.target := e.map_source hs_src
    have hiso_s := hiso_We (σ s) hs_We
    have hbilin : ∀ X Y : Fin 4 → ℝ,
        dotProduct (J.mulVec X) ((dev.gChart e x_e).mulVec (J.mulVec Y)) =
          dotProduct X ((T.g_sync (σ s)).mulVec Y) := by
      intro X Y
      rw [hiso_s, pullbackSym2Field4_eq_matrix_mul]
      dsimp only [J, x_e, Function.comp_apply]
      unfold Matrix.mulVec
      unfold dotProduct
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring1
    have hve_causal : dotProduct v_e ((dev.gChart e x_e).mulVec v_e) ≤ 0 := by
      rw [hve_eq, hbilin]; exact hq_σ
    have hve_ne : v_e ≠ 0 := by
      intro h0
      have hJJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J (hunit_We (σ s) hs_We)
      have hvσ0 : v_σ = 0 := by
        calc v_σ = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec v_σ := (Matrix.one_mulVec _).symm
          _ = (J⁻¹ * J).mulVec v_σ := by rw [hJJ]
          _ = J⁻¹.mulVec (J.mulVec v_σ) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [← hve_eq, h0, Matrix.mulVec_zero]
      have h00 := congrFun hvσ0 0
      dsimp only [Pi.zero_apply] at h00
      linarith [hv0_pos]
    let e0_vec : Fin 4 → ℝ := fun α => if α = 0 then 1 else 0
    let u_0 : Fin 4 → ℝ := J.mulVec e0_vec
    have hz_sync : σ s ∈ T.U_sync := S.hP_sub_sync (hUψ.hU_sub_P hs_We.1)
    have hsync_s := T.hg_sync_sync (σ s) hz_sync
    have hu0_unit : dotProduct u_0 ((dev.gChart e x_e).mulVec u_0) = -1 := by
      rw [hbilin]
      unfold Matrix.mulVec; unfold dotProduct
      simp only [e0_vec, Fin.sum_univ_four]
      norm_num [hsync_s.1]
    have hve_u0 : dotProduct v_e ((dev.gChart e x_e).mulVec u_0) ≤ 0 := by
      rw [hve_eq, hbilin]
      have hs0 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have hs1 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have hs2 : (3 : Fin 4) = spatialIdx4 2 := rfl
      unfold Matrix.mulVec; unfold dotProduct
      simp only [e0_vec, Fin.sum_univ_four, hs0, hs1, hs2,
        hsync_s.1, (hsync_s.2 0).2, (hsync_s.2 1).2, (hsync_s.2 2).2]
      norm_num [spatialIdx4]
      linarith [hv0_pos]
    let w_e : Fin 4 → ℝ := devUnitTimeVec4 dev e x_e
    have hwe_unit : dotProduct w_e ((dev.gChart e x_e).mulVec w_e) = -1 :=
      hw_unit_all e he x_e hxe_t
    have hu0_eq_pd : u_0 = fun μ => pderivE4 0 (fun q => e (ψ q) μ) (σ s) := by
      ext μ
      dsimp only [u_0, J, e0_vec, jacMatrix4, Matrix.mulVec, dotProduct]
      simp
    have hwe_u0 : dotProduct w_e ((dev.gChart e x_e).mulVec u_0) ≤ 0 := by
      have hsym_ge := ((dev.vacuum_g e he).lorentzian.symm x_e hxe_t).eq
      have hcomm : dotProduct w_e ((dev.gChart e x_e).mulVec u_0) =
          dotProduct u_0 ((dev.gChart e x_e).mulVec w_e) := by
        have h1 : ∀ c d, dev.gChart e x_e c d = dev.gChart e x_e d c := fun c d =>
          (congrFun (congrFun hsym_ge c) d).symm
        unfold Matrix.mulVec; unfold dotProduct
        simp only [Fin.sum_univ_four]
        rw [h1 0 1, h1 0 2, h1 0 3, h1 1 2, h1 1 3, h1 2 3]
        ring1
      rw [hcomm]
      have ht := (hw_iff_all e he x_e hxe_t u_0).mpr (by
        rw [hu0_eq_pd]; exact htime_We (σ s) hs_We)
      exact ht.le
    have hve_we := lorentzian_same_cone_timelike_neg
      (dev.vacuum_g e he).lorentzian hxe_t hu0_unit hve_ne hve_causal hve_u0
      (by linarith [hwe_unit]) hwe_u0
    exact ⟨hve_causal, (hw_iff_all e he x_e hxe_t v_e).mp hve_we⟩

/-- **No Spurious Cone Re-Entry (`SyncPastLocalIsometry4.preimage_cone_sub_P_old`)**:
For any `SyncPastLocalIsometry4 S U ψ`, if `z ∈ U` satisfies `ψ z ∈ Φ '' fullOpenCone4 R`, then
`z ∈ S.P_old`. -/
theorem SyncPastLocalIsometry4.preimage_cone_sub_P_old
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ)
    {z : SpacetimePt4} (hz : z ∈ U) (hψz_cone : ψ z ∈ Φ '' fullOpenCone4 R) :
    z ∈ S.P_old := by
  by_contra hz_not_old
  have hz_P : z ∈ S.P := hUψ.hU_sub_P hz
  have hu_gt : S.u_slice / 2 < z 0 := by
    by_contra hle
    exact hz_not_old (S.hlow_in_P_old z hz_P (not_lt.mp hle))
  let x := spatialPart4 z
  let u₁ : ℝ := S.u_slice / 2
  let u₂ : ℝ := z 0
  have hu1_gt_base : S.u_base < u₁ := by
    dsimp only [u₁]; linarith [S.hu_base_lt_slice, S.hu_slice_neg]
  have hu12_lt : u₁ < u₂ := hu_gt
  have hseg_U : ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u x ∈ U := fun u hu =>
    hUψ.vert_down_and_truncPast_sub.1 z hz u ⟨lt_of_lt_of_le hu1_gt_base hu.1, hu.2⟩
  -- Vertical `IsSyncTimeCausalCurve4` on `[u₁, u₂]`:
  have hγ_vert : IsSyncTimeCausalCurve4 T.g_sync S.P u₁ u₂ (fun _ => x) := {
    le_u := hu12_lt.le
    maps_to := fun u hu => hUψ.hU_sub_P (hseg_U u hu)
    lipschitz := LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp
    ae_spatial_speed := Filter.Eventually.of_forall fun u _ => by
      have hd0 : (fun i : Fin 3 => deriv (fun _ : ℝ => x i) u) = 0 := by
        ext i; exact deriv_const u (x i)
      dsimp only; rw [hd0, zero_dotProduct]; exact zero_le_one
  }
  have hz1_old : mkSpacetimePt4 u₁ x ∈ S.P_old :=
    S.hlow_in_P_old _ (hUψ.hU_sub_P (hseg_U u₁ ⟨le_rfl, hu12_lt.le⟩))
      (by rw [mkSpacetimePt4_zero])
  have hz2_eq : mkSpacetimePt4 u₂ x = z := mkSpacetimePt4_eta z
  have hz2_not_old : mkSpacetimePt4 u₂ x ∉ S.P_old := by rwa [hz2_eq]
  obtain ⟨u_star, ⟨hu1_lt_star, hstar_le_u2⟩, hu_star_eq, hbelow_old⟩ :=
    S.hgraph_exit_on_causal hγ_vert hz1_old hz2_not_old
  -- Vertical `IsSyncFutureCausalSeg4` in `U` on `[u₁, u₂]`:
  let σ_v : ℝ → SpacetimePt4 := fun u => mkSpacetimePt4 u x
  have hσ_lip : LipschitzOnWith 1 σ_v (Icc u₁ u₂) := by
    refine LipschitzOnWith.of_dist_le_mul fun r₁ _ r₂ _ => ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
    have hsq : ‖mkSpacetimePt4 r₁ x - mkSpacetimePt4 r₂ x‖ ^ 2 = (r₁ - r₂) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h0 : (mkSpacetimePt4 r₁ x - mkSpacetimePt4 r₂ x) 0 = r₁ - r₂ := rfl
      have h1 : (mkSpacetimePt4 r₁ x - mkSpacetimePt4 r₂ x) 1 = 0 := by change x 0 - x 0 = 0; ring1
      have h2 : (mkSpacetimePt4 r₁ x - mkSpacetimePt4 r₂ x) 2 = 0 := by change x 1 - x 1 = 0; ring1
      have h3 : (mkSpacetimePt4 r₁ x - mkSpacetimePt4 r₂ x) 3 = 0 := by change x 2 - x 2 = 0; ring1
      rw [h0, h1, h2, h3]; simp [Real.norm_eq_abs, sq_abs]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (hsq.trans (sq_abs _).symm))
  have hσ_seg : IsSyncFutureCausalSeg4 T.g_sync U u₁ u₂ σ_v := {
    le_ab := hu12_lt.le
    maps_to := hseg_U
    lipschitz := ⟨1, hσ_lip⟩
    ae_causal := Filter.Eventually.of_forall fun u hu => by
      have hu_sync : σ_v u ∈ T.U_sync :=
        S.hP_sub_sync (hUψ.hU_sub_P (hseg_U u (Ioo_subset_Icc_self hu)))
      have hd0 : deriv (fun r : ℝ => (σ_v r) 0) u = 1 := by
        simp [σ_v, mkSpacetimePt4_zero]
      have hd1 : deriv (fun r : ℝ => (σ_v r) 1) u = 0 := deriv_const u (x 0)
      have hd2 : deriv (fun r : ℝ => (σ_v r) 2) u = 0 := deriv_const u (x 1)
      have hd3 : deriv (fun r : ℝ => (σ_v r) 3) u = 0 := deriv_const u (x 2)
      dsimp only
      unfold Matrix.mulVec; unfold dotProduct
      simp only [Fin.sum_univ_four, hd0, hd1, hd2, hd3, (T.hg_sync_sync (σ_v u) hu_sync).1]
      exact ⟨by norm_num, zero_lt_one⟩
  }
  have hM_seg := hUψ.map_syncFutureCausalSeg hσ_seg
  have hstart_cone : (ψ ∘ σ_v) u₁ ∈ Φ '' fullOpenCone4 R := by
    dsimp only [Function.comp_apply, σ_v]
    rw [hUψ.heq_old _ hz1_old]
    have hqA : D.tipToConeMap (mkSpacetimePt4 u₁ x) ∈ fullOpenCone4 A.a :=
      D.htipToCone_maps (S.hP_old_sub_tip hz1_old)
    exact Set.mem_image_of_mem Φ
      ⟨lt_of_le_of_lt (neg_le_neg A.ha_le_R) hqA.1, hqA.2.1, hqA.2.2⟩
  have hend_cone : (ψ ∘ σ_v) u₂ ∈ Φ '' fullOpenCone4 R := by
    dsimp only [Function.comp_apply, σ_v]; rwa [hz2_eq]
  have hstar_cone := fullOpenCone_causally_convex_in_M dev hR W hM_seg hstart_cone hend_cone
    u_star ⟨hu1_lt_star.le, hstar_le_u2⟩
  obtain ⟨q_star, hq_star_full, hψ_star_eq⟩ := hstar_cone
  -- Pass to `u_n → u_star` from below (`u_n ∈ Ico u₁ u_star`) and apply `W.chart`!
  let u_seq : ℕ → ℝ := fun n => u_star - (u_star - u₁) / ((n : ℝ) + 2)
  have hu_seq_mem : ∀ n : ℕ, u_seq n ∈ Ico u₁ u_star := by
    intro n
    have hpos : 0 < u_star - u₁ := sub_pos.mpr hu1_lt_star
    have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < (u_star - u₁) / ((n : ℝ) + 2) := div_pos hpos (by positivity)
    have hdiv_le : (u_star - u₁) / ((n : ℝ) + 2) ≤ (u_star - u₁) / 2 :=
      div_le_div_of_nonneg_left hpos.le (by norm_num) hden
    dsimp only [u_seq]
    exact ⟨by linarith, by linarith⟩
  have hu_seq_tend : Tendsto u_seq atTop (nhds u_star) := by
    have h0 : Tendsto (fun n : ℕ => (u_star - u₁) / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa only [sub_zero] using (tendsto_const_nhds (x := u_star)).sub h0
  have hψ_seq_tend : Tendsto (fun n => (ψ ∘ σ_v) (u_seq n)) atTop (nhds (Φ q_star)) := by
    rw [hψ_star_eq]
    have hc_within := hM_seg.continuousOn u_star ⟨hu1_lt_star.le, hstar_le_u2⟩
    refine hc_within.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      u_seq hu_seq_tend (Filter.Eventually.of_forall fun n =>
        show u_seq n ∈ Icc u₁ u₂ from
          ⟨(hu_seq_mem n).1, le_trans (hu_seq_mem n).2.le hstar_le_u2⟩))
  have hfull_sub_t : fullOpenCone4 R ⊆ W.chart.target :=
    fun _ hq => W.cone_subset_target ⟨hq.1.le, hq.2.1, hq.2.2.le⟩
  have hΦq_star_src : Φ q_star ∈ W.chart.source := by
    rw [W.eq_symm_on_target q_star (hfull_sub_t hq_star_full)]
    exact W.chart.map_target (hfull_sub_t hq_star_full)
  have hW_cont : ContinuousAt W.chart (Φ q_star) :=
    W.chart.continuousOn.continuousAt (W.chart.open_source.mem_nhds hΦq_star_src)
  have hW_q_star : W.chart (Φ q_star) = q_star := by
    rw [W.eq_symm_on_target q_star (hfull_sub_t hq_star_full)]
    exact W.chart.right_inv (hfull_sub_t hq_star_full)
  let q_seq : ℕ → SpacetimePt4 := fun n => D.tipToConeMap (σ_v (u_seq n))
  have hW_seq_eq : ∀ n : ℕ, W.chart ((ψ ∘ σ_v) (u_seq n)) = q_seq n := by
    intro n
    have hz_old : σ_v (u_seq n) ∈ S.P_old := hbelow_old (u_seq n) (hu_seq_mem n)
    have hqA : q_seq n ∈ fullOpenCone4 A.a := D.htipToCone_maps (S.hP_old_sub_tip hz_old)
    have hqR : q_seq n ∈ fullOpenCone4 R :=
      ⟨lt_of_le_of_lt (neg_le_neg A.ha_le_R) hqA.1, hqA.2.1, hqA.2.2⟩
    dsimp only [Function.comp_apply]
    rw [hUψ.heq_old _ hz_old]
    change W.chart (Φ (q_seq n)) = q_seq n
    rw [W.eq_symm_on_target (q_seq n) (hfull_sub_t hqR)]
    exact W.chart.right_inv (hfull_sub_t hqR)
  have hq_tend_star : Tendsto q_seq atTop (nhds q_star) := by
    have ht := hW_cont.tendsto.comp hψ_seq_tend
    rw [hW_q_star] at ht
    exact ht.congr fun n => hW_seq_eq n
  -- Compare with `patchStopTime_props_and_open_domain` Part 5 at `y_x := D.y_tip + tipTriadCLM3 D.H_tip x`:
  let y_x : Vec3 := D.y_tip + tipTriadCLM3 D.H_tip x
  have hyx_ball : y_x ∈ Metric.ball (0 : Vec3) A.a := by
    apply D.hy_in_ball_a
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz_sync : z ∈ T.U_sync := S.hP_sub_sync hz_P
    rw [T.hU_sync_def, Metric.mem_ball, dist_zero_right] at hz_sync
    have hx_le : ‖x‖ ≤ ‖z‖ := by
      have hsq : ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_four]
        have h0 : 0 ≤ ‖z 0‖ ^ 2 := sq_nonneg _
        have h1 : x 0 = z 1 := rfl
        have h2 : x 1 = z 2 := rfl
        have h3 : x 2 = z 3 := rfl
        rw [h1, h2, h3]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    linarith [T.hr_sync_le_rx, D.hrx_pos]
  have hLy_eq : patchStopTime R A.𝒟_open A.Z y_x = D.s_tip + u_star := by
    have hL_def := D.hL_trans_def x
    dsimp only [y_x]
    linarith [hu_star_eq, hL_def]
  let s_seq : ℕ → ℝ := fun n => D.s_tip + u_seq n
  have hq_seq_pos : ∀ n : ℕ, q_seq n = patchPos4 A.Z (s_seq n, y_x) := by
    intro n
    dsimp only [q_seq, σ_v, s_seq, y_x]
    rw [D.htipToCone_def, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
  have hs_tend_lt : Tendsto s_seq atTop (𝓝[<] (patchStopTime R A.𝒟_open A.Z y_x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun n => ?_)
    · rw [hLy_eq]; exact tendsto_const_nhds.add hu_seq_tend
    · change s_seq n < patchStopTime R A.𝒟_open A.Z y_x
      rw [hLy_eq]; dsimp only [s_seq]; linarith [(hu_seq_mem n).2]
  obtain ⟨_, _, _, _, _, hdichot⟩ := patchStopTime_props_and_open_domain dev hΛ W A
  rcases hdichot y_x hyx_ball with ⟨hLy_open, _, hlat_eq⟩ | htip_tend
  · have hpos_cont : ContinuousAt (patchPos4 A.Z) (patchStopTime R A.𝒟_open A.Z y_x, y_x) :=
      ((state20Pos.contDiff.comp_contDiffOn A.hZ_cd).continuousOn).continuousAt
        (A.h𝒟_open.mem_nhds hLy_open)
    have hpair_tend : Tendsto (fun n => (s_seq n, y_x)) atTop
        (nhds (patchStopTime R A.𝒟_open A.Z y_x, y_x)) :=
      (hs_tend_lt.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    have hq_tend_lat : Tendsto q_seq atTop
        (nhds (patchPos4 A.Z (patchStopTime R A.𝒟_open A.Z y_x, y_x))) :=
      (hpos_cont.tendsto.comp hpair_tend).congr fun n => (hq_seq_pos n).symm
    have hq_eq := tendsto_nhds_unique hq_tend_star hq_tend_lat
    rw [← hq_eq] at hlat_eq
    linarith [hq_star_full.2.2, hlat_eq]
  · have hq_tend_0 : Tendsto q_seq atTop (nhds 0) :=
      (htip_tend.comp hs_tend_lt).congr fun n => (hq_seq_pos n).symm
    have hq_eq := tendsto_nhds_unique hq_tend_star hq_tend_0
    have h0_eq : q_star 0 = 0 := by rw [hq_eq]; rfl
    linarith [hq_star_full.2.1, h0_eq]

/-- Restriction of `IsSyncFutureCausalSeg4 g Ω a b σ` to `[c, d] ⊆ [a, b]` (`c ≤ d`). -/
lemma IsSyncFutureCausalSeg4.restrict
    {g : Sym2Field4} {Ω : Set SpacetimePt4} {a b c d : ℝ} {σ : ℝ → SpacetimePt4}
    (hσ : IsSyncFutureCausalSeg4 g Ω a b σ)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IsSyncFutureCausalSeg4 g Ω c d σ where
  le_ab := hcd
  maps_to := fun s hs => hσ.maps_to s ⟨le_trans hac hs.1, le_trans hs.2 hdb⟩
  lipschitz := by
    obtain ⟨K, hK⟩ := hσ.lipschitz
    exact ⟨K, hK.mono (Icc_subset_Icc hac hdb)⟩
  ae_causal := by
    filter_upwards [hσ.ae_causal] with s hs hs_ioo
    exact hs ⟨lt_of_le_of_lt hac hs_ioo.1, lt_of_lt_of_le hs_ioo.2 hdb⟩

/-- Concatenation of two `IsSyncFutureCausalSeg4` segments `σ₁ : [a, b] → Ω` and `σ₂ : [b, c] → Ω`
with `σ₁ b = σ₂ b`. -/
lemma IsSyncFutureCausalSeg4.concat
    {g : Sym2Field4} {Ω : Set SpacetimePt4} {a b c : ℝ} {σ₁ σ₂ : ℝ → SpacetimePt4}
    (h₁ : IsSyncFutureCausalSeg4 g Ω a b σ₁)
    (h₂ : IsSyncFutureCausalSeg4 g Ω b c σ₂)
    (hjoin : σ₁ b = σ₂ b) :
    IsSyncFutureCausalSeg4 g Ω a c (fun s => if s ≤ b then σ₁ s else σ₂ s) := by
  let σ : ℝ → SpacetimePt4 := fun s => if s ≤ b then σ₁ s else σ₂ s
  have h_eq₁ : EqOn σ σ₁ (Icc a b) := fun s hs => by
    dsimp only [σ]; simp only [hs.2, ↓reduceIte]
  have h_eq₂ : EqOn σ σ₂ (Icc b c) := fun s hs => by
    dsimp only [σ]; split_ifs with hsb
    · rw [le_antisymm hsb hs.1]; exact hjoin
    · rfl
  obtain ⟨K₁, hK₁⟩ := h₁.lipschitz
  obtain ⟨K₂, hK₂⟩ := h₂.lipschitz
  refine {
    le_ab := le_trans h₁.le_ab h₂.le_ab
    maps_to := fun s hs => by
      change σ s ∈ Ω
      by_cases hsb : s ≤ b
      · rw [h_eq₁ ⟨hs.1, hsb⟩]; exact h₁.maps_to s ⟨hs.1, hsb⟩
      · rw [h_eq₂ ⟨(not_le.mp hsb).le, hs.2⟩]; exact h₂.maps_to s ⟨(not_le.mp hsb).le, hs.2⟩
    lipschitz := ⟨max K₁ K₂, LipschitzOnWith.of_dist_le_mul fun r₁ hr₁ r₂ hr₂ => by
      have hpair : ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x ≤ y →
          dist (σ x) (σ y) ≤ ((max K₁ K₂ : ℝ≥0) : ℝ) * dist x y := by
        intro x hx y hy hxy
        by_cases hyb : y ≤ b
        · rw [h_eq₁ ⟨hx.1, le_trans hxy hyb⟩, h_eq₁ ⟨hy.1, hyb⟩]
          exact le_trans (hK₁.dist_le_mul x ⟨hx.1, le_trans hxy hyb⟩ y ⟨hy.1, hyb⟩)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K₁ K₂) dist_nonneg)
        · have hby : b < y := not_le.mp hyb
          by_cases hbx : b ≤ x
          · rw [h_eq₂ ⟨hbx, hx.2⟩, h_eq₂ ⟨hby.le, hy.2⟩]
            exact le_trans (hK₂.dist_le_mul x ⟨hbx, hx.2⟩ y ⟨hby.le, hy.2⟩)
              (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right K₁ K₂) dist_nonneg)
          · have hxb : x < b := not_le.mp hbx
            have hb_ac : b ∈ Icc a c := ⟨le_trans hx.1 hxb.le, le_trans hby.le hy.2⟩
            have hd1 : dist (σ x) (σ b) ≤ ((max K₁ K₂ : ℝ≥0) : ℝ) * (b - x) := by
              rw [h_eq₁ ⟨hx.1, hxb.le⟩, h_eq₁ ⟨hb_ac.1, le_rfl⟩]
              have h := hK₁.dist_le_mul x ⟨hx.1, hxb.le⟩ b ⟨hb_ac.1, le_rfl⟩
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at h
              exact le_trans h (mul_le_mul_of_nonneg_right
                (by exact_mod_cast le_max_left K₁ K₂) (by linarith))
            have hd2 : dist (σ b) (σ y) ≤ ((max K₁ K₂ : ℝ≥0) : ℝ) * (y - b) := by
              rw [h_eq₂ ⟨le_rfl, hb_ac.2⟩, h_eq₂ ⟨hby.le, hy.2⟩]
              have h := hK₂.dist_le_mul b ⟨le_rfl, hb_ac.2⟩ y ⟨hby.le, hy.2⟩
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at h
              exact le_trans h (mul_le_mul_of_nonneg_right
                (by exact_mod_cast le_max_right K₁ K₂) (by linarith))
            have hxy_d : dist x y = (b - x) + (y - b) := by
              rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; ring1
            calc dist (σ x) (σ y)
                ≤ dist (σ x) (σ b) + dist (σ b) (σ y) := dist_triangle _ _ _
              _ ≤ ((max K₁ K₂ : ℝ≥0) : ℝ) * (b - x) + ((max K₁ K₂ : ℝ≥0) : ℝ) * (y - b) :=
                  add_le_add hd1 hd2
              _ = ((max K₁ K₂ : ℝ≥0) : ℝ) * dist x y := by rw [hxy_d]; ring1
      rcases le_total r₁ r₂ with hle | hle
      · exact hpair r₁ hr₁ r₂ hr₂ hle
      · rw [dist_comm (σ r₁), dist_comm r₁]
        exact hpair r₂ hr₂ r₁ hr₁ hle⟩
    ae_causal := by
      have hneb : ∀ᵐ s : ℝ ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [h₁.ae_causal, h₂.ae_causal, hneb] with s hc₁ hc₂ hne hs_ioo
      change (let v : Fin 4 → ℝ := fun μ => deriv (fun r => σ r μ) s
        dotProduct v ((g (σ s)).mulVec v) ≤ 0 ∧ 0 < v 0)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ r in nhds s, σ r = σ₁ r := by
          filter_upwards [Iio_mem_nhds hlt] with r (hr : r < b)
          dsimp only [σ]; simp only [hr.le, ↓reduceIte]
        have hveq : (fun μ => deriv (fun r => σ r μ) s) =
            (fun μ => deriv (fun r => σ₁ r μ) s) := by
          ext μ
          have hev_μ : (fun r => σ r μ) =ᶠ[nhds s] (fun r => σ₁ r μ) :=
            hev.mono fun r hr => congrArg (fun p => p μ) hr
          exact hev_μ.deriv_eq
        dsimp only
        rw [hveq, hev.self_of_nhds, congrFun hveq 0]
        exact hc₁ ⟨hs_ioo.1, hlt⟩
      · have hev : ∀ᶠ r in nhds s, σ r = σ₂ r := by
          filter_upwards [Ioi_mem_nhds hgt] with r (hr : b < r)
          dsimp only [σ]; simp only [not_le.mpr hr, ↓reduceIte]
        have hveq : (fun μ => deriv (fun r => σ r μ) s) =
            (fun μ => deriv (fun r => σ₂ r μ) s) := by
          ext μ
          have hev_μ : (fun r => σ r μ) =ᶠ[nhds s] (fun r => σ₂ r μ) :=
            hev.mono fun r hr => congrArg (fun p => p μ) hr
          exact hev_μ.deriv_eq
        dsimp only
        rw [hveq, hev.self_of_nhds, congrFun hveq 0]
        exact hc₂ ⟨hgt, hs_ioo.2⟩
  }

/-- Local two-sided lift of an `IsInextendibleCausalCurveAtlas4` `Γ : ℝ → M` around any `(z_c, s_c)`
with `z_c ∈ U` and `Γ s_c = ψ z_c`, together with an open neighborhood `O_src ⊆ U` of `z_c` on which
`ψ` is injective. -/
lemma SyncPastLocalIsometry4.local_lift_at
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ)
    {Γ : ℝ → M}
    (hΓ : IsInextendibleCausalCurveAtlas4 dev.atlas dev.gChart dev.timeVec Γ)
    {z_c : SpacetimePt4} (hzc : z_c ∈ U)
    {s_c : ℝ} (hΓ_sc : Γ s_c = ψ z_c) :
    ∃ (δ : ℝ) (O_src : Set SpacetimePt4) (ζ_loc : ℝ → SpacetimePt4),
      0 < δ ∧
      IsOpen O_src ∧
      z_c ∈ O_src ∧
      O_src ⊆ U ∧
      Set.InjOn ψ O_src ∧
      IsSyncFutureCausalSeg4 T.g_sync U (s_c - δ) (s_c + δ) ζ_loc ∧
      ζ_loc s_c = z_c ∧
      (∀ s ∈ Icc (s_c - δ) (s_c + δ), ζ_loc s ∈ O_src ∧ ψ (ζ_loc s) = Γ s) := by
  obtain ⟨e, he, hψzc_e⟩ := dev.atlas.covers (ψ z_c)
  obtain ⟨hWe_open, hcd_We, hiso_We, hunit_We, htime_We, hloc⟩ := hUψ.chart_preimage_props he
  let W_e := U ∩ ψ ⁻¹' e.source
  have hzc_We : z_c ∈ W_e := ⟨hzc, hψzc_e⟩
  obtain ⟨e_loc, hzc_src, hyc_tgt, hcoe, hcd_symm⟩ := hloc z_c hzc_We
  let O_src : Set SpacetimePt4 := W_e ∩ e_loc.source
  have hO_src_open : IsOpen O_src := hWe_open.inter e_loc.open_source
  have hzc_Osrc : z_c ∈ O_src := ⟨hzc_We, hzc_src⟩
  have hO_src_inj : Set.InjOn ψ O_src := by
    intro x₁ hx₁ x₂ hx₂ hψeq
    refine e_loc.injOn hx₁.2 hx₂.2 ?_
    rw [hcoe]; dsimp only [Function.comp_apply]; rw [hψeq]
  let O_tgt : Set SpacetimePt4 := e_loc.target ∩ e_loc.symm ⁻¹' W_e
  have hO_tgt_open : IsOpen O_tgt :=
    e_loc.continuousOn_symm.isOpen_inter_preimage e_loc.open_target hWe_open
  have hyc_Otgt : (e ∘ ψ) z_c ∈ O_tgt := by
    refine ⟨hyc_tgt, ?_⟩
    change e_loc.symm ((e ∘ ψ) z_c) ∈ W_e
    rw [← hcoe, e_loc.left_inv hzc_src]
    exact hzc_We
  let U_M : Set M := e.source ∩ e ⁻¹' O_tgt
  have hUM_open : IsOpen U_M :=
    e.continuousOn.isOpen_inter_preimage e.open_source hO_tgt_open
  have hΓsc_UM : Γ s_c ∈ U_M := by
    rw [hΓ_sc]; exact ⟨hψzc_e, hyc_Otgt⟩
  obtain ⟨δ_raw, hδ_raw_pos, hball_Γ⟩ := Metric.mem_nhds_iff.mp
    (hΓ.continuous_γ.continuousAt.eventually (hUM_open.mem_nhds hΓsc_UM))
  let δ : ℝ := δ_raw / 2
  have hδ_pos : 0 < δ := half_pos hδ_raw_pos
  have hmaps_UM : ∀ s ∈ Icc (s_c - δ) (s_c + δ), Γ s ∈ U_M := by
    intro s hs
    apply hball_Γ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [δ] at hs
    exact ⟨by linarith [hs.1, hδ_raw_pos], by linarith [hs.2, hδ_raw_pos]⟩
  let ζ_loc : ℝ → SpacetimePt4 := fun s => e_loc.symm (e (Γ s))
  have hζ_sc : ζ_loc s_c = z_c := by
    dsimp only [ζ_loc]
    rw [hΓ_sc, show e (ψ z_c) = e_loc z_c by rw [hcoe]; rfl, e_loc.left_inv hzc_src]
  have hζ_props : ∀ s ∈ Icc (s_c - δ) (s_c + δ), ζ_loc s ∈ O_src ∧ ψ (ζ_loc s) = Γ s := by
    intro s hs
    obtain ⟨hΓs_e, heΓs_Otgt⟩ := hmaps_UM s hs
    have hζ_We : ζ_loc s ∈ W_e := heΓs_Otgt.2
    have hζ_src : ζ_loc s ∈ e_loc.source := e_loc.map_target heΓs_Otgt.1
    refine ⟨⟨hζ_We, hζ_src⟩, ?_⟩
    have he_eq : e (ψ (ζ_loc s)) = e (Γ s) := by
      change (e ∘ ψ) (e_loc.symm (e (Γ s))) = e (Γ s)
      rw [← hcoe]
      exact e_loc.right_inv heΓs_Otgt.1
    calc ψ (ζ_loc s) = e.symm (e (ψ (ζ_loc s))) := (e.left_inv hζ_We.2).symm
      _ = e.symm (e (Γ s)) := by rw [he_eq]
      _ = Γ s := e.left_inv hΓs_e
  have hab_le : s_c - δ ≤ s_c + δ := by linarith [hδ_pos]
  obtain ⟨K_Γ, hK_Γ⟩ := hΓ.locally_lipschitz e he (s_c - δ) (s_c + δ) hab_le
    (fun s hs => (hmaps_UM s hs).1)
  have hmaps_Otgt : MapsTo (e ∘ Γ) (Icc (s_c - δ) (s_c + δ)) O_tgt :=
    fun s hs => (hmaps_UM s hs).2
  obtain ⟨⟨K_ζ, hK_ζ⟩, _⟩ := lipschitzOnWith_comp_contDiffOn4 hab_le hK_Γ
    hO_tgt_open (hcd_symm.of_le (by simp)) hmaps_Otgt
  have hmaps_We_ζ : MapsTo ζ_loc (Icc (s_c - δ) (s_c + δ)) W_e :=
    fun s hs => (hζ_props s hs).1.1
  obtain ⟨_, hchain_F⟩ := lipschitzOnWith_comp_contDiffOn4 hab_le hK_ζ
    hWe_open (hcd_We.of_le (by simp)) hmaps_We_ζ
  obtain ⟨_, hw_unit_all, _, hw_iff_all⟩ := devUnitTimeVec4_props dev
  have hae_cas : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo (s_c - δ) (s_c + δ) →
      let v : Fin 4 → ℝ := fun μ => deriv (fun r => ζ_loc r μ) s
      dotProduct v ((T.g_sync (ζ_loc s)).mulVec v) ≤ 0 ∧ 0 < v 0 := by
    filter_upwards [hΓ.ae_future_causal e he, hchain_F] with s hΓ_cas hch hs_ioo
    have hs_icc : s ∈ Icc (s_c - δ) (s_c + δ) := Ioo_subset_Icc_self hs_ioo
    have hΓs_e : Γ s ∈ e.source := (hmaps_UM s hs_icc).1
    obtain ⟨hq_Γ, ht_Γ⟩ := hΓ_cas hΓs_e
    let v_ζ : Fin 4 → ℝ := fun α => deriv (fun r => ζ_loc r α) s
    let v_Γ : Fin 4 → ℝ := fun μ => deriv (fun r => e (Γ r) μ) s
    let J := jacMatrix4 (e ∘ ψ) (ζ_loc s)
    have hvΓ_eq : v_Γ = J.mulVec v_ζ := by
      ext μ
      have hev : (fun r => e (Γ r) μ) =ᶠ[nhds s] (fun r => (e ∘ ψ) (ζ_loc r) μ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs_ioo] with r hr
        dsimp only [Function.comp_apply]
        rw [(hζ_props r (Ioo_subset_Icc_self hr)).2]
      change deriv (fun r => e (Γ r) μ) s = (J.mulVec v_ζ) μ
      rw [hev.deriv_eq]
      exact hch hs_ioo μ
    let x_e := e (Γ s)
    have hxe_t : x_e ∈ e.target := e.map_source hΓs_e
    have hx_eq : e (ψ (ζ_loc s)) = x_e := by rw [(hζ_props s hs_icc).2]
    have hζ_We : ζ_loc s ∈ W_e := (hζ_props s hs_icc).1.1
    have hiso_s := hiso_We (ζ_loc s) hζ_We
    have hbilin : ∀ X Y : Fin 4 → ℝ,
        dotProduct (J.mulVec X) ((dev.gChart e x_e).mulVec (J.mulVec Y)) =
          dotProduct X ((T.g_sync (ζ_loc s)).mulVec Y) := by
      intro X Y
      rw [hiso_s, pullbackSym2Field4_eq_matrix_mul]
      dsimp only [J, Function.comp_apply]
      rw [hx_eq]
      unfold Matrix.mulVec; unfold dotProduct
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring1
    have hvζ_causal : dotProduct v_ζ ((T.g_sync (ζ_loc s)).mulVec v_ζ) ≤ 0 := by
      rw [← hbilin, ← hvΓ_eq]; exact hq_Γ
    have hvΓ_ne : v_Γ ≠ 0 := by
      intro h0
      have ht' : dotProduct v_Γ ((dev.gChart e x_e).mulVec (dev.timeVec e x_e)) < 0 := ht_Γ
      rw [h0, zero_dotProduct] at ht'
      exact lt_irrefl 0 ht'
    let e0_vec : Fin 4 → ℝ := fun α => if α = 0 then 1 else 0
    let u_0 : Fin 4 → ℝ := J.mulVec e0_vec
    let w_e : Fin 4 → ℝ := devUnitTimeVec4 dev e x_e
    have hwe_unit : dotProduct w_e ((dev.gChart e x_e).mulVec w_e) = -1 :=
      hw_unit_all e he x_e hxe_t
    have hζ_sync : ζ_loc s ∈ T.U_sync := S.hP_sub_sync (hUψ.hU_sub_P hζ_We.1)
    have hsync_s := T.hg_sync_sync (ζ_loc s) hζ_sync
    have hu0_unit : dotProduct u_0 ((dev.gChart e x_e).mulVec u_0) = -1 := by
      rw [hbilin]
      unfold Matrix.mulVec; unfold dotProduct
      simp only [e0_vec, Fin.sum_univ_four]
      norm_num [hsync_s.1]
    have hu0_ne : u_0 ≠ 0 := by
      intro h0; rw [h0, zero_dotProduct] at hu0_unit; norm_num at hu0_unit
    have hu0_eq_pd : u_0 = fun μ => pderivE4 0 (fun q => e (ψ q) μ) (ζ_loc s) := by
      ext μ
      dsimp only [u_0, J, e0_vec, jacMatrix4, Matrix.mulVec, dotProduct]
      simp
    have hu0_we : dotProduct u_0 ((dev.gChart e x_e).mulVec w_e) < 0 :=
      (hw_iff_all e he x_e hxe_t u_0).mpr (by
        rw [hu0_eq_pd, ← hx_eq]; exact htime_We (ζ_loc s) hζ_We)
    have hvΓ_we : dotProduct v_Γ ((dev.gChart e x_e).mulVec w_e) < 0 :=
      (hw_iff_all e he x_e hxe_t v_Γ).mpr ht_Γ
    have hvΓ_u0 := lorentzian_same_cone_timelike_neg
      (dev.vacuum_g e he).lorentzian hxe_t hwe_unit hvΓ_ne hq_Γ hvΓ_we.le
      (by linarith [hu0_unit]) hu0_we.le
    have hv0_pos : 0 < v_ζ 0 := by
      rw [hvΓ_eq, hbilin] at hvΓ_u0
      have hs0 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have hs1 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have hs2 : (3 : Fin 4) = spatialIdx4 2 := rfl
      unfold Matrix.mulVec at hvΓ_u0
      unfold dotProduct at hvΓ_u0
      simp only [e0_vec, Fin.sum_univ_four, hs0, hs1, hs2,
        hsync_s.1, (hsync_s.2 0).2, (hsync_s.2 1).2, (hsync_s.2 2).2] at hvΓ_u0
      norm_num [spatialIdx4] at hvΓ_u0
      linarith
    exact ⟨hvζ_causal, hv0_pos⟩
  refine ⟨δ, O_src, ζ_loc, hδ_pos, hO_src_open, hzc_Osrc,
    Subset.trans Set.inter_subset_left Set.inter_subset_left, hO_src_inj,
    { le_ab := hab_le
      maps_to := fun s hs => (hζ_props s hs).1.1.1
      lipschitz := ⟨K_ζ, hK_ζ⟩
      ae_causal := hae_cas },
    hζ_sc, hζ_props⟩

/-- Coordinate-time monotonicity, `(21 / 10)`-norm increment bound, and `S.truncSyncPast4`
membership for any `IsSyncFutureCausalSeg4 T.g_sync U a 0 ζ` whose start satisfies `ζ a ∉ S.P_old`. -/
private lemma syncFutureCausalSeg_lift_bounds
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ)
    {a : ℝ} {ζ : ℝ → SpacetimePt4}
    (hζ : IsSyncFutureCausalSeg4 T.g_sync U a 0 ζ)
    (hnot_old : ζ a ∉ S.P_old) :
    (∀ s ∈ Icc a 0, S.u_slice / 2 < (ζ s) 0 ∧ ζ s ∈ S.truncSyncPast4 (ζ 0)) ∧
    (∀ s₁ ∈ Icc a 0, ∀ s₂ ∈ Icc a 0, s₁ ≤ s₂ →
      (ζ s₁) 0 ≤ (ζ s₂) 0 ∧ ‖ζ s₂ - ζ s₁‖ ≤ (21 / 10 : ℝ) * ((ζ s₂) 0 - (ζ s₁) 0)) := by
  have hU_sub_P : U ⊆ S.P := hUψ.hU_sub_P
  have hU_sub_sync : U ⊆ T.U_sync := Subset.trans hU_sub_P S.hP_sub_sync
  have hsync_P : ∀ z ∈ S.P, T.g_sync z 0 0 = -1 ∧
      ∀ i : Fin 3, T.g_sync z 0 (spatialIdx4 i) = 0 ∧ T.g_sync z (spatialIdx4 i) 0 = 0 :=
    fun z hz => T.hg_sync_sync z (S.hP_sub_sync hz)
  have hsym_P : ∀ z ∈ S.P, (T.g_sync z).IsSymm :=
    fun z hz => T.hg_sync_vac.lorentzian.symm z (S.hP_sub_sync hz)
  have hnear_P : ∀ z ∈ S.P, matL1Norm4 (T.g_sync z - etaMat4) ≤ 1 / 100 :=
    fun z hz => T.hg_sync_near_mink z (S.hP_sub_sync hz)
  have hcont_P : ∀ i j : Fin 3, ContinuousOn (fun z => admSpatialBlock4 T.g_sync z i j) S.P :=
    fun i j => (T.hg_sync_cd (spatialIdx4 i) (spatialIdx4 j)).continuousOn.mono S.hP_sub_sync
  have hinc : ∀ s₁ ∈ Icc a 0, ∀ s₂ ∈ Icc a 0, s₁ ≤ s₂ →
      (ζ s₁) 0 ≤ (ζ s₂) 0 ∧
      ‖ζ s₂ - ζ s₁‖ ≤ (21 / 10 : ℝ) * ((ζ s₂) 0 - (ζ s₁) 0) ∧
      ∃ γ : ℝ → Vec3,
        IsSyncTimeCausalCurve4 T.g_sync S.P ((ζ s₁) 0) ((ζ s₂) 0) γ ∧
        γ ((ζ s₁) 0) = spatialPart4 (ζ s₁) ∧
        γ ((ζ s₂) 0) = spatialPart4 (ζ s₂) := by
    intro s₁ hs₁ s₂ hs₂ hs₁₂
    have hζ_sub : IsSyncFutureCausalSeg4 T.g_sync S.P s₁ s₂ ζ := {
      le_ab := hs₁₂
      maps_to := fun s hs => hU_sub_P (hζ.maps_to s ⟨le_trans hs₁.1 hs.1, le_trans hs.2 hs₂.2⟩)
      lipschitz := (hζ.restrict hs₁.1 hs₁₂ hs₂.2).lipschitz
      ae_causal := (hζ.restrict hs₁.1 hs₁₂ hs₂.2).ae_causal
    }
    obtain ⟨γ, hγ, hγ1, hγ2, _, _⟩ :=
      exists_syncTimeCausalCurve4_of_futureCausalSeg hsync_P hsym_P hnear_P hcont_P hζ_sub
    have hu_le : (ζ s₁) 0 ≤ (ζ s₂) 0 := hγ.le_u
    have hsp_le := syncTimeCausalCurve4_norm_sub_le_eleven_tenths hsync_P hnear_P hγ
      le_rfl hu_le le_rfl
    rw [hγ1, hγ2] at hsp_le
    have hnorm_le : ‖ζ s₂ - ζ s₁‖ ≤ (21 / 10 : ℝ) * ((ζ s₂) 0 - (ζ s₁) 0) := by
      have hsq : ‖ζ s₂ - ζ s₁‖ ^ 2 = ((ζ s₂) 0 - (ζ s₁) 0) ^ 2 +
          ‖spatialPart4 (ζ s₂) - spatialPart4 (ζ s₁)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_three]
        have h0 : (ζ s₂ - ζ s₁) 0 = (ζ s₂) 0 - (ζ s₁) 0 := rfl
        have h1 : (ζ s₂ - ζ s₁) 1 = (spatialPart4 (ζ s₂) - spatialPart4 (ζ s₁)) 0 := rfl
        have h2 : (ζ s₂ - ζ s₁) 2 = (spatialPart4 (ζ s₂) - spatialPart4 (ζ s₁)) 1 := rfl
        have h3 : (ζ s₂ - ζ s₁) 3 = (spatialPart4 (ζ s₂) - spatialPart4 (ζ s₁)) 2 := rfl
        rw [h0, h1, h2, h3]; simp only [Real.norm_eq_abs, sq_abs]; ring1
      have htri : ‖ζ s₂ - ζ s₁‖ ≤ ((ζ s₂) 0 - (ζ s₁) 0) +
          ‖spatialPart4 (ζ s₂) - spatialPart4 (ζ s₁)‖ := by
        have hnn : 0 ≤ ((ζ s₂) 0 - (ζ s₁) 0) + ‖spatialPart4 (ζ s₂) - spatialPart4 (ζ s₁)‖ :=
          add_nonneg (by linarith) (norm_nonneg _)
        rw [← sq_le_sq₀ (norm_nonneg _) hnn, hsq]
        have hexp : (((ζ s₂) 0 - (ζ s₁) 0) + ‖spatialPart4 (ζ s₂) - spatialPart4 (ζ s₁)‖) ^ 2 -
            (((ζ s₂) 0 - (ζ s₁) 0) ^ 2 + ‖spatialPart4 (ζ s₂) - spatialPart4 (ζ s₁)‖ ^ 2) =
            2 * ((ζ s₂) 0 - (ζ s₁) 0) * ‖spatialPart4 (ζ s₂) - spatialPart4 (ζ s₁)‖ := by ring1
        have hprod : 0 ≤ 2 * ((ζ s₂) 0 - (ζ s₁) 0) *
            ‖spatialPart4 (ζ s₂) - spatialPart4 (ζ s₁)‖ :=
          mul_nonneg (by linarith) (norm_nonneg _)
        linarith
      linarith
    exact ⟨hu_le, hnorm_le, γ, hγ, hγ1, hγ2⟩
  have hua_gt : S.u_slice / 2 < (ζ a) 0 := by
    by_contra hle
    exact hnot_old (S.hlow_in_P_old _ (hU_sub_P (hζ.maps_to a ⟨le_rfl, hζ.le_ab⟩)) (not_lt.mp hle))
  refine ⟨fun s hs => ?_, fun s₁ hs₁ s₂ hs₂ hs₁₂ =>
    ⟨(hinc s₁ hs₁ s₂ hs₂ hs₁₂).1, (hinc s₁ hs₁ s₂ hs₂ hs₁₂).2.1⟩⟩
  obtain ⟨hu_as, _, _⟩ := hinc a ⟨le_rfl, hζ.le_ab⟩ s hs hs.1
  obtain ⟨hu_s0, _, γ, hγ, hγ1, hγ2⟩ := hinc s hs 0 ⟨hζ.le_ab, le_rfl⟩ hs.2
  have hus_gt : S.u_slice / 2 < (ζ s) 0 := lt_of_lt_of_le hua_gt hu_as
  refine ⟨hus_gt, ?_⟩
  rw [S.htruncPast_def]
  exact ⟨hU_sub_P (hζ.maps_to s hs), by linarith [S.hu_slice_neg, hus_gt], hu_s0, γ, hγ, hγ1, hγ2⟩

/-- **Maximal Backward Lift Reaches `S.P_old` (`SyncPastLocalIsometry4.exists_backward_lift_to_P_old`)**:
For any `SyncPastLocalIsometry4 S U ψ`, `z₀ ∈ U`, and inextendible causal curve `Γ : ℝ → M` with
`Γ 0 = ψ z₀`, there exist `a ≤ 0` and `ζ : ℝ → SpacetimePt4` such that
`IsSyncFutureCausalSeg4 T.g_sync U a 0 ζ`, `ζ 0 = z₀`, `∀ s ∈ Icc a 0, ψ (ζ s) = Γ s`, and
`ζ a ∈ S.P_old`. -/
theorem SyncPastLocalIsometry4.exists_backward_lift_to_P_old
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ)
    {z₀ : SpacetimePt4} (hz₀ : z₀ ∈ U)
    {Γ : ℝ → M}
    (hΓ : IsInextendibleCausalCurveAtlas4 dev.atlas dev.gChart dev.timeVec Γ)
    (hΓ0 : Γ 0 = ψ z₀) :
    ∃ (a : ℝ) (ζ : ℝ → SpacetimePt4),
      a ≤ 0 ∧
      IsSyncFutureCausalSeg4 T.g_sync U a 0 ζ ∧
      ζ 0 = z₀ ∧
      (∀ s ∈ Icc a 0, ψ (ζ s) = Γ s) ∧
      ζ a ∈ S.P_old := by
  by_contra hno_old
  push Not at hno_old
  let A_lift : Set ℝ :=
    {a : ℝ | a ≤ 0 ∧ ∃ ζ : ℝ → SpacetimePt4,
      IsSyncFutureCausalSeg4 T.g_sync U a 0 ζ ∧
      ζ 0 = z₀ ∧
      ∀ s ∈ Icc a 0, ψ (ζ s) = Γ s}
  have h0_mem : (0 : ℝ) ∈ A_lift := by
    refine ⟨le_rfl, fun _ => z₀,
      { le_ab := le_rfl
        maps_to := fun _ _ => hz₀
        lipschitz := ⟨0, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp⟩
        ae_causal := Filter.Eventually.of_forall fun s (hs : 0 < s ∧ s < 0) =>
          False.elim (lt_irrefl (0 : ℝ) (lt_trans hs.1 hs.2)) },
      rfl, fun s hs => by rw [le_antisymm hs.2 hs.1, hΓ0]⟩
  have hupward : ∀ {a s : ℝ}, a ∈ A_lift → s ∈ Icc a 0 → s ∈ A_lift := by
    rintro a s ⟨_, ζ, hζ, hζ0, hψζ⟩ hs
    exact ⟨hs.2, ζ, hζ.restrict hs.1 hs.2 le_rfl, hζ0,
      fun r hr => hψζ r ⟨le_trans hs.1 hr.1, hr.2⟩⟩
  have hnot_old_all : ∀ {a : ℝ} {ζ : ℝ → SpacetimePt4},
      a ≤ 0 → IsSyncFutureCausalSeg4 T.g_sync U a 0 ζ →
      ζ 0 = z₀ → (∀ s ∈ Icc a 0, ψ (ζ s) = Γ s) → ζ a ∉ S.P_old :=
    fun ha hζ hζ0 hψζ => hno_old _ _ ha hζ hζ0 hψζ
  -- Glue all witnesses `(a, ζ)` into a single curve `ζ_all : ℝ → SpacetimePt4` on `A_lift`:
  classical
  let ζ_all : ℝ → SpacetimePt4 := fun s =>
    if hs : s ∈ A_lift then
      Classical.choose hs.2 s
    else
      z₀
  have hζ_all_eq : ∀ {a : ℝ} {ζ : ℝ → SpacetimePt4},
      a ≤ 0 → IsSyncFutureCausalSeg4 T.g_sync U a 0 ζ →
      ζ 0 = z₀ → (∀ r ∈ Icc a 0, ψ (ζ r) = Γ r) →
      ∀ s ∈ Icc a 0, ζ_all s = ζ s := by
    intro a ζ ha hζ hζ0 hψζ s hs
    have hs_mem : s ∈ A_lift := hupward ⟨ha, ζ, hζ, hζ0, hψζ⟩ hs
    dsimp only [ζ_all]
    simp only [hs_mem, ↓reduceDIte]
    let ζ_s := Classical.choose hs_mem.2
    obtain ⟨hζ_s, hζ_s0, hψζ_s⟩ := Classical.choose_spec hs_mem.2
    obtain ⟨_, hlip_ζ⟩ := hζ.lipschitz
    obtain ⟨_, hlip_s⟩ := hζ_s.lipschitz
    exact hUψ.lift_unique_on_Icc hs.2
      hlip_s.continuousOn (hlip_ζ.continuousOn.mono (Icc_subset_Icc hs.1 le_rfl))
      hζ_s.maps_to (fun r hr => hζ.maps_to r ⟨le_trans hs.1 hr.1, hr.2⟩)
      (fun r hr => by rw [hψζ_s r hr, hψζ r ⟨le_trans hs.1 hr.1, hr.2⟩])
      ⟨hs.2, le_rfl⟩ (by rw [hζ_s0, hζ0]) s ⟨le_rfl, hs.2⟩
  have hζ_all_props : ∀ s ∈ A_lift,
      S.u_slice / 2 < (ζ_all s) 0 ∧
      ζ_all s ∈ S.truncSyncPast4 z₀ ∧
      ψ (ζ_all s) = Γ s := by
    rintro s ⟨hs0, ζ, hζ, hζ0, hψζ⟩
    have heq := hζ_all_eq hs0 hζ hζ0 hψζ s ⟨le_rfl, hs0⟩
    obtain ⟨hb1, _⟩ := syncFutureCausalSeg_lift_bounds hUψ hζ (hnot_old_all hs0 hζ hζ0 hψζ)
    obtain ⟨hu_gt, htrunc⟩ := hb1 s ⟨le_rfl, hs0⟩
    rw [hζ0] at htrunc
    rw [heq]
    exact ⟨hu_gt, htrunc, hψζ s ⟨le_rfl, hs0⟩⟩
  have hζ_all_inc : ∀ s₁ ∈ A_lift, ∀ s₂ ∈ A_lift, s₁ ≤ s₂ →
      (ζ_all s₁) 0 ≤ (ζ_all s₂) 0 ∧
      ‖ζ_all s₂ - ζ_all s₁‖ ≤ (21 / 10 : ℝ) * ((ζ_all s₂) 0 - (ζ_all s₁) 0) := by
    rintro s₁ ⟨hs₁0, ζ, hζ, hζ0, hψζ⟩ s₂ ⟨hs₂0, _⟩ hs₁₂
    have heq₁ := hζ_all_eq hs₁0 hζ hζ0 hψζ s₁ ⟨le_rfl, hs₁0⟩
    have heq₂ := hζ_all_eq hs₁0 hζ hζ0 hψζ s₂ ⟨hs₁₂, hs₂0⟩
    obtain ⟨_, hb2⟩ := syncFutureCausalSeg_lift_bounds hUψ hζ (hnot_old_all hs₁0 hζ hζ0 hψζ)
    rw [heq₁, heq₂]
    exact hb2 s₁ ⟨le_rfl, hs₁0⟩ s₂ ⟨hs₁₂, hs₂0⟩ hs₁₂
  have hK_closed : IsClosed (S.truncSyncPast4 z₀) :=
    (S.htruncPast_compact z₀ (hUψ.hU_sub_P hz₀)).isClosed
  have hK_sub_U : S.truncSyncPast4 z₀ ⊆ U :=
    hUψ.vert_down_and_truncPast_sub.2 z₀ hz₀
  by_cases hbdd : BddBelow A_lift
  · let a_inf : ℝ := sInf A_lift
    have ha_inf_le0 : a_inf ≤ 0 := csInf_le hbdd h0_mem
    rcases eq_or_lt_of_le ha_inf_le0 with ha_eq0 | ha_lt0
    · -- `a_inf = 0`: `local_lift_at` at `(z₀, 0)` gives `-δ ∈ A_lift`, contradicting `0 ≤ -δ`.
      obtain ⟨δ, _, ζ_loc, hδ_pos, _, _, _, _, hseg_loc, hζ_loc0, hprops_loc⟩ :=
        hUψ.local_lift_at hΓ hz₀ hΓ0
      simp only [zero_sub, zero_add] at hseg_loc hprops_loc
      have hneg_mem : -δ ∈ A_lift :=
        ⟨by linarith, ζ_loc, hseg_loc.restrict le_rfl (by linarith) (by linarith), hζ_loc0,
          fun s hs => (hprops_loc s ⟨hs.1, le_trans hs.2 hδ_pos.le⟩).2⟩
      have hle : a_inf ≤ -δ := csInf_le hbdd hneg_mem
      linarith [ha_eq0, hδ_pos, hle]
    · -- `a_inf < 0`: `Ioc a_inf 0 ⊆ A_lift`; Cauchy limit `z_lim ∈ S.truncSyncPast4 z₀ ⊆ U` at `𝓝[>] a_inf`!
      have hIoc_sub : Ioc a_inf 0 ⊆ A_lift := by
        intro s hs
        obtain ⟨a, ha_mem, ha_lt_s⟩ := exists_lt_of_csInf_lt ⟨0, h0_mem⟩ hs.1
        exact hupward ha_mem ⟨ha_lt_s.le, hs.2⟩
      let u_set : Set ℝ := (fun s => (ζ_all s) 0) '' Ioc a_inf 0
      have hu_ne : u_set.Nonempty := ⟨(ζ_all 0) 0, 0, ⟨ha_lt0, le_rfl⟩, rfl⟩
      have hu_bdd : BddBelow u_set :=
        ⟨S.u_slice / 2, by rintro _ ⟨s, hs, rfl⟩; exact (hζ_all_props s (hIoc_sub hs)).1.le⟩
      let u_lim : ℝ := sInf u_set
      have hcauchy : Cauchy (Filter.map ζ_all (𝓝[>] a_inf)) := by
        rw [Metric.cauchy_iff]
        refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
        obtain ⟨u_val, ⟨s_η, hs_η, rfl⟩, hu_lt⟩ :=
          exists_lt_of_csInf_lt hu_ne (lt_add_of_pos_right u_lim (by positivity : 0 < ε / 3))
        refine ⟨ζ_all '' Ioc a_inf s_η, Filter.image_mem_map (Ioc_mem_nhdsGT hs_η.1), ?_⟩
        rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
        have hs₁_ioc : s₁ ∈ Ioc a_inf 0 := ⟨hs₁.1, le_trans hs₁.2 hs_η.2⟩
        have hs₂_ioc : s₂ ∈ Ioc a_inf 0 := ⟨hs₂.1, le_trans hs₂.2 hs_η.2⟩
        have hu1_ge : u_lim ≤ (ζ_all s₁) 0 := csInf_le hu_bdd ⟨s₁, hs₁_ioc, rfl⟩
        have hu2_ge : u_lim ≤ (ζ_all s₂) 0 := csInf_le hu_bdd ⟨s₂, hs₂_ioc, rfl⟩
        have hu1_le : (ζ_all s₁) 0 ≤ (ζ_all s_η) 0 :=
          (hζ_all_inc s₁ (hIoc_sub hs₁_ioc) s_η (hIoc_sub hs_η) hs₁.2).1
        have hu2_le : (ζ_all s₂) 0 ≤ (ζ_all s_η) 0 :=
          (hζ_all_inc s₂ (hIoc_sub hs₂_ioc) s_η (hIoc_sub hs_η) hs₂.2).1
        rcases le_total s₁ s₂ with h12 | h21
        · have hbd := (hζ_all_inc s₁ (hIoc_sub hs₁_ioc) s₂ (hIoc_sub hs₂_ioc) h12).2
          rw [dist_comm, dist_eq_norm]
          linarith
        · have hbd := (hζ_all_inc s₂ (hIoc_sub hs₂_ioc) s₁ (hIoc_sub hs₁_ioc) h21).2
          rw [dist_eq_norm]
          linarith
      obtain ⟨z_lim, hz_lim_raw⟩ := CompleteSpace.complete hcauchy
      have hz_lim_tend : Tendsto ζ_all (𝓝[>] a_inf) (nhds z_lim) := hz_lim_raw
      have hz_lim_K : z_lim ∈ S.truncSyncPast4 z₀ := by
        refine hK_closed.mem_of_tendsto hz_lim_tend ?_
        filter_upwards [Ioc_mem_nhdsGT ha_lt0] with s hs
        exact (hζ_all_props s (hIoc_sub hs)).2.1
      have hz_lim_U : z_lim ∈ U := hK_sub_U hz_lim_K
      have hΓ_ainf : Γ a_inf = ψ z_lim := by
        have h1 : Tendsto (ψ ∘ ζ_all) (𝓝[>] a_inf) (nhds (ψ z_lim)) :=
          (hUψ.continuousAt_and_any_chart hz_lim_U).1.tendsto.comp hz_lim_tend
        have h2 : Tendsto Γ (𝓝[>] a_inf) (nhds (Γ a_inf)) :=
          hΓ.continuous_γ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : (ψ ∘ ζ_all) =ᶠ[𝓝[>] a_inf] Γ := by
          filter_upwards [Ioc_mem_nhdsGT ha_lt0] with s hs
          exact (hζ_all_props s (hIoc_sub hs)).2.2
        exact tendsto_nhds_unique h2 (h1.congr' hev)
      obtain ⟨δ, O_src, ζ_loc, hδ_pos, hO_open, hzlim_O, _, hO_inj, hseg_loc, _, hprops_loc⟩ :=
        hUψ.local_lift_at hΓ hz_lim_U hΓ_ainf
      have hev_join : ∀ᶠ s in 𝓝[>] a_inf,
          s ∈ Ioc a_inf (min 0 (a_inf + δ)) ∧ ζ_all s ∈ O_src :=
        Filter.inter_mem (Ioc_mem_nhdsGT (lt_min ha_lt0 (lt_add_of_pos_right a_inf hδ_pos)))
          (hz_lim_tend.eventually (hO_open.mem_nhds hzlim_O))
      obtain ⟨s_join, ⟨hsj_gt, hsj_le⟩, hζall_O⟩ := hev_join.exists
      have hsj_le0 : s_join ≤ 0 := le_trans hsj_le (min_le_left _ _)
      have hsj_le_δ : s_join ≤ a_inf + δ := le_trans hsj_le (min_le_right _ _)
      have hsj_loc_icc : s_join ∈ Icc (a_inf - δ) (a_inf + δ) :=
        ⟨by linarith [hsj_gt, hδ_pos], hsj_le_δ⟩
      have hsj_mem : s_join ∈ A_lift := hIoc_sub ⟨hsj_gt, hsj_le0⟩
      obtain ⟨_, ζ_up, hζ_up, hζ_up0, hψζ_up⟩ := hsj_mem
      have hsj_mem' : s_join ∈ A_lift := hIoc_sub ⟨hsj_gt, hsj_le0⟩
      have hup_eq_all : ζ_up s_join = ζ_all s_join :=
        (hζ_all_eq hsj_le0 hζ_up hζ_up0 hψζ_up s_join ⟨le_rfl, hsj_le0⟩).symm
      have hloc_eq_up : ζ_loc s_join = ζ_up s_join := by
        rw [hup_eq_all]
        refine hO_inj (hprops_loc s_join hsj_loc_icc).1 hζall_O ?_
        rw [(hprops_loc s_join hsj_loc_icc).2, (hζ_all_props s_join hsj_mem').2.2]
      have hseg_cat :=
        (hseg_loc.restrict le_rfl (by linarith [hsj_gt, hδ_pos]) hsj_le_δ).concat hζ_up hloc_eq_up
      have hcat_0 : (if (0 : ℝ) ≤ s_join then ζ_loc 0 else ζ_up 0) = z₀ := by
        split_ifs with h0le
        · have h0_eq : s_join = 0 := le_antisymm hsj_le0 h0le
          rw [← h0_eq, hloc_eq_up, h0_eq, hζ_up0]
        · exact hζ_up0
      have hcat_mem : a_inf - δ ∈ A_lift := by
        refine ⟨by linarith [ha_lt0, hδ_pos], _, hseg_cat, hcat_0, fun s hs => ?_⟩
        split_ifs with hle
        · exact (hprops_loc s ⟨hs.1, le_trans hle hsj_le_δ⟩).2
        · exact hψζ_up s ⟨(not_le.mp hle).le, hs.2⟩
      have hle_inf : a_inf ≤ a_inf - δ := csInf_le hbdd hcat_mem
      linarith
  · -- `¬ BddBelow A_lift`: `Iic 0 ⊆ A_lift`; Cauchy limit `z_bot ∈ S.truncSyncPast4 z₀ ⊆ U` at `atBot`!
    have hIic_sub : Iic (0 : ℝ) ⊆ A_lift := by
      intro s hs
      rw [not_bddBelow_iff] at hbdd
      obtain ⟨a, ha_mem, ha_lt⟩ := hbdd s
      exact hupward ha_mem ⟨ha_lt.le, hs⟩
    let u_set : Set ℝ := (fun s => (ζ_all s) 0) '' Iic 0
    have hu_ne : u_set.Nonempty := ⟨(ζ_all 0) 0, 0, Set.mem_Iic.mpr (le_refl (0 : ℝ)), rfl⟩
    have hu_bdd : BddBelow u_set :=
      ⟨S.u_slice / 2, by rintro _ ⟨s, hs, rfl⟩; exact (hζ_all_props s (hIic_sub hs)).1.le⟩
    let u_lim : ℝ := sInf u_set
    have hcauchy : Cauchy (Filter.map ζ_all atBot) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      obtain ⟨u_val, ⟨s_η, hs_η, rfl⟩, hu_lt⟩ :=
        exists_lt_of_csInf_lt hu_ne (lt_add_of_pos_right u_lim (by positivity : 0 < ε / 3))
      refine ⟨ζ_all '' Iic s_η, Filter.image_mem_map (Iic_mem_atBot s_η), ?_⟩
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      have hs₁_0 : s₁ ≤ 0 := le_trans hs₁ hs_η
      have hs₂_0 : s₂ ≤ 0 := le_trans hs₂ hs_η
      have hu1_ge : u_lim ≤ (ζ_all s₁) 0 := csInf_le hu_bdd ⟨s₁, hs₁_0, rfl⟩
      have hu2_ge : u_lim ≤ (ζ_all s₂) 0 := csInf_le hu_bdd ⟨s₂, hs₂_0, rfl⟩
      have hu1_le : (ζ_all s₁) 0 ≤ (ζ_all s_η) 0 :=
        (hζ_all_inc s₁ (hIic_sub hs₁_0) s_η (hIic_sub hs_η) hs₁).1
      have hu2_le : (ζ_all s₂) 0 ≤ (ζ_all s_η) 0 :=
        (hζ_all_inc s₂ (hIic_sub hs₂_0) s_η (hIic_sub hs_η) hs₂).1
      rcases le_total s₁ s₂ with h12 | h21
      · have hbd := (hζ_all_inc s₁ (hIic_sub hs₁_0) s₂ (hIic_sub hs₂_0) h12).2
        rw [dist_comm, dist_eq_norm]
        linarith
      · have hbd := (hζ_all_inc s₂ (hIic_sub hs₂_0) s₁ (hIic_sub hs₁_0) h21).2
        rw [dist_eq_norm]
        linarith
    obtain ⟨z_bot, hz_bot_tend⟩ := CompleteSpace.complete hcauchy
    have hz_bot_K : z_bot ∈ S.truncSyncPast4 z₀ := by
      refine hK_closed.mem_of_tendsto hz_bot_tend ?_
      filter_upwards [Iic_mem_atBot (0 : ℝ)] with s hs
      exact (hζ_all_props s (hIic_sub hs)).2.1
    have hz_bot_U : z_bot ∈ U := hK_sub_U hz_bot_K
    have hΓ_tend : Tendsto Γ atBot (nhds (ψ z_bot)) := by
      have h1 : Tendsto (ψ ∘ ζ_all) atBot (nhds (ψ z_bot)) :=
        (hUψ.continuousAt_and_any_chart hz_bot_U).1.tendsto.comp hz_bot_tend
      have hev : (ψ ∘ ζ_all) =ᶠ[atBot] Γ := by
        filter_upwards [Iic_mem_atBot (0 : ℝ)] with s hs
        exact (hζ_all_props s (hIic_sub hs)).2.2
      exact h1.congr' hev
    exact hΓ.past_inextendible ⟨ψ z_bot, hΓ_tend⟩

/-- **Global Injectivity of Any `SyncPastLocalIsometry4` (`SyncPastLocalIsometry4.injOn`)**:
On a second-countable Hausdorff 4D vacuum development `(M, dev)`, every `SyncPastLocalIsometry4 S U ψ`
is globally injective on `U`. -/
theorem SyncPastLocalIsometry4.injOn
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {U : Set SpacetimePt4} {ψ : SpacetimePt4 → M}
    (hUψ : SyncPastLocalIsometry4 S U ψ) :
    Set.InjOn ψ U := by
  have hfull_sub_t : fullOpenCone4 R ⊆ W.chart.target :=
    fun _ hq => W.cone_subset_target ⟨hq.1.le, hq.2.1, hq.2.2.le⟩
  have hinj_old : Set.InjOn ψ S.P_old := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [hUψ.heq_old w₁ hw₁, hUψ.heq_old w₂ hw₂] at heq
    have hq₁A : D.tipToConeMap w₁ ∈ fullOpenCone4 A.a := D.htipToCone_maps (S.hP_old_sub_tip hw₁)
    have hq₂A : D.tipToConeMap w₂ ∈ fullOpenCone4 A.a := D.htipToCone_maps (S.hP_old_sub_tip hw₂)
    have hq₁R : D.tipToConeMap w₁ ∈ fullOpenCone4 R :=
      ⟨lt_of_le_of_lt (neg_le_neg A.ha_le_R) hq₁A.1, hq₁A.2.1, hq₁A.2.2⟩
    have hq₂R : D.tipToConeMap w₂ ∈ fullOpenCone4 R :=
      ⟨lt_of_le_of_lt (neg_le_neg A.ha_le_R) hq₂A.1, hq₂A.2.1, hq₂A.2.2⟩
    have hq₁t : D.tipToConeMap w₁ ∈ W.chart.target := hfull_sub_t hq₁R
    have hq₂t : D.tipToConeMap w₂ ∈ W.chart.target := hfull_sub_t hq₂R
    change Φ (D.tipToConeMap w₁) = Φ (D.tipToConeMap w₂) at heq
    rw [W.eq_symm_on_target _ hq₁t, W.eq_symm_on_target _ hq₂t] at heq
    have hq_eq : D.tipToConeMap w₁ = D.tipToConeMap w₂ := by
      calc D.tipToConeMap w₁ = W.chart (W.chart.symm (D.tipToConeMap w₁)) := (W.chart.right_inv hq₁t).symm
        _ = W.chart (W.chart.symm (D.tipToConeMap w₂)) := by rw [heq]
        _ = D.tipToConeMap w₂ := W.chart.right_inv hq₂t
    exact D.htipToCone_inj (S.hP_old_sub_tip hw₁) (S.hP_old_sub_tip hw₂) hq_eq
  have hstep : ∀ {z₁ z₂ : SpacetimePt4} {a₁ a₂ : ℝ} {ζ₁ ζ₂ : ℝ → SpacetimePt4},
      a₂ ≤ a₁ → a₁ ≤ 0 →
      IsSyncFutureCausalSeg4 T.g_sync U a₁ 0 ζ₁ →
      IsSyncFutureCausalSeg4 T.g_sync U a₂ 0 ζ₂ →
      ζ₁ 0 = z₁ → ζ₂ 0 = z₂ →
      (∀ s ∈ Icc a₁ 0, ψ (ζ₁ s) = ψ (ζ₂ s)) →
      ζ₁ a₁ ∈ S.P_old →
      z₁ = z₂ := by
    intro z₁ z₂ a₁ a₂ ζ₁ ζ₂ ha₂₁ ha₁0 hζ₁ hζ₂ h0₁ h0₂ hψ_eq ha₁_old
    have ha₁_cone : ψ (ζ₁ a₁) ∈ Φ '' fullOpenCone4 R := by
      rw [hUψ.heq_old _ ha₁_old]
      have hqA : D.tipToConeMap (ζ₁ a₁) ∈ fullOpenCone4 A.a :=
        D.htipToCone_maps (S.hP_old_sub_tip ha₁_old)
      exact Set.mem_image_of_mem Φ
        ⟨lt_of_le_of_lt (neg_le_neg A.ha_le_R) hqA.1, hqA.2.1, hqA.2.2⟩
    have hψ2_cone : ψ (ζ₂ a₁) ∈ Φ '' fullOpenCone4 R := by
      rw [← hψ_eq a₁ ⟨le_rfl, ha₁0⟩]; exact ha₁_cone
    have ha₁_old2 : ζ₂ a₁ ∈ S.P_old :=
      hUψ.preimage_cone_sub_P_old hR hΛ (hζ₂.maps_to a₁ ⟨ha₂₁, ha₁0⟩) hψ2_cone
    have hinit : ζ₁ a₁ = ζ₂ a₁ :=
      hinj_old ha₁_old ha₁_old2 (hψ_eq a₁ ⟨le_rfl, ha₁0⟩)
    obtain ⟨_, hlip₁⟩ := hζ₁.lipschitz
    obtain ⟨_, hlip₂⟩ := hζ₂.lipschitz
    have heq_0 := hUψ.lift_unique_on_Icc ha₁0 hlip₁.continuousOn
      (hlip₂.continuousOn.mono (Icc_subset_Icc ha₂₁ le_rfl))
      hζ₁.maps_to (fun s hs => hζ₂.maps_to s ⟨le_trans ha₂₁ hs.1, hs.2⟩)
      hψ_eq ⟨le_rfl, ha₁0⟩ hinit 0 ⟨ha₁0, le_rfl⟩
    rwa [h0₁, h0₂] at heq_0
  intro z₁ hz₁ z₂ hz₂ hψ12
  obtain ⟨Γ, _, _, hΓ, hΓ0, _, _, _, _⟩ := exists_inextendible_timelike_curve_through dev (ψ z₁)
  obtain ⟨a₁, ζ₁, ha₁0, hζ₁, h0₁, hψ₁, hold₁⟩ :=
    hUψ.exists_backward_lift_to_P_old hz₁ hΓ hΓ0
  obtain ⟨a₂, ζ₂, ha₂0, hζ₂, h0₂, hψ₂, hold₂⟩ :=
    hUψ.exists_backward_lift_to_P_old hz₂ hΓ (hΓ0.trans hψ12)
  rcases le_total a₂ a₁ with ha₂₁ | ha₁₂
  · exact hstep ha₂₁ ha₁0 hζ₁ hζ₂ h0₁ h0₂
      (fun s hs => by rw [hψ₁ s hs, hψ₂ s ⟨le_trans ha₂₁ hs.1, hs.2⟩]) hold₁
  · exact (hstep ha₁₂ ha₂0 hζ₂ hζ₁ h0₂ h0₁
      (fun s hs => by rw [hψ₂ s hs, hψ₁ s ⟨le_trans ha₁₂ hs.1, hs.2⟩]) hold₂).symm




/-- Congruence of `AuxExhaustionData4.auxLength` for two curves agreeing on `Icc a b` (`a ≤ b`). -/
lemma AuxExhaustionData4.auxLength_congr_eqOn
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} (aux : AuxExhaustionData4 dev)
    {a b : ℝ} (hab : a ≤ b) {γ₁ γ₂ : ℝ → M}
    (heq : Set.EqOn γ₁ γ₂ (Icc a b)) :
    aux.auxLength a b γ₁ = aux.auxLength a b γ₂ := by
  unfold AuxExhaustionData4.auxLength
  have hneb : ∀ᵐ s : ℝ ∂volume, s ≠ b := by simp [ae_iff, measure_singleton]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hneb] with s hne hs_uIoc
  rw [uIoc_of_le hab] at hs_uIoc
  have hs_ioo : s ∈ Ioo a b := ⟨hs_uIoc.1, lt_of_le_of_ne hs_uIoc.2 hne⟩
  have hev_γ : γ₁ =ᶠ[nhds s] γ₂ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs_ioo] with r hr
    exact heq (Ioo_subset_Icc_self hr)
  have hγs : γ₁ s = γ₂ s := heq (Ioo_subset_Icc_self hs_ioo)
  unfold AuxExhaustionData4.auxSpeed
  have hJ : Classical.choose (aux.hK_cover (γ₁ s)) =
      Classical.choose (aux.hK_cover (γ₂ s)) := by
    simp_rw [hγs]
  dsimp only
  rw [hJ]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hev_F : (aux.F_aux j i ∘ γ₁) =ᶠ[nhds s] (aux.F_aux j i ∘ γ₂) :=
    hev_γ.fun_comp (aux.F_aux j i)
  rw [hev_F.deriv_eq]

/-- Affine parameter translation of `IsFutureCausalSegmentAtlas4` onto `[t₀, t₀ + (b - a)]`. -/
lemma IsFutureCausalSegmentAtlas4.shift_start
    {M : Type*} [TopologicalSpace M]
    {atlas : SmoothOrientedAtlas4 M}
    {gChart : OpenPartialHomeomorph M SpacetimePt4 → Sym2Field4}
    {timeVec : OpenPartialHomeomorph M SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ}
    {a b : ℝ} {γ : ℝ → M}
    (hγ : IsFutureCausalSegmentAtlas4 atlas gChart timeVec a b γ)
    (t₀ : ℝ) :
    IsFutureCausalSegmentAtlas4 atlas gChart timeVec t₀ (t₀ + (b - a))
      (fun t => γ (a + (t - t₀))) := by
  let φ : ℝ → ℝ := fun t => a + (t - t₀)
  have hcd : ContDiff ℝ 1 φ :=
    contDiff_const.add (contDiff_id.sub contDiff_const)
  have hpos : ∀ t : ℝ, 0 < deriv φ t := fun t => by
    have hd : HasDerivAt φ 1 t := by
      dsimp only [φ]
      simpa using ((hasDerivAt_id t).sub_const t₀).const_add a
    rw [hd.deriv]; exact zero_lt_one
  exact hγ.comp_contDiff_strictMono (by linarith [hγ.le_ab]) hcd hpos
    (by ring) (by ring)

/-- Transitivity of `S.truncSyncPast4`: if `z₂ ∈ S.P`, `z₁ ∈ S.truncSyncPast4 z₂`, and
`w ∈ S.truncSyncPast4 z₁`, then `w ∈ S.truncSyncPast4 z₂`. -/
lemma truncSyncPast4_trans
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    {z₂ z₁ w : SpacetimePt4}
    (_hz₂ : z₂ ∈ S.P) (hz₁ : z₁ ∈ S.truncSyncPast4 z₂) (hw : w ∈ S.truncSyncPast4 z₁) :
    w ∈ S.truncSyncPast4 z₂ := by
  rw [S.htruncPast_def z₂] at hz₁ ⊢
  rw [S.htruncPast_def z₁] at hw
  obtain ⟨_, _, hu_12, γ₂, hγ₂, hγ₂_lo, hγ₂_hi⟩ := hz₁
  obtain ⟨hw_P, hu_sl_w, hu_w1, γ₁, hγ₁, hγ₁_lo, hγ₁_hi⟩ := hw
  have hsync_P : ∀ z ∈ S.P, T.g_sync z 0 0 = -1 ∧
      ∀ i : Fin 3, T.g_sync z 0 (spatialIdx4 i) = 0 ∧ T.g_sync z (spatialIdx4 i) 0 = 0 :=
    fun z hz => T.hg_sync_sync z (S.hP_sub_sync hz)
  have hsym_P : ∀ z ∈ S.P, (T.g_sync z).IsSymm :=
    fun z hz => T.hg_sync_vac.lorentzian.symm z (S.hP_sub_sync hz)
  have hnear_P : ∀ z ∈ S.P, matL1Norm4 (T.g_sync z - etaMat4) ≤ 1 / 100 :=
    fun z hz => T.hg_sync_near_mink z (S.hP_sub_sync hz)
  have hcont_P : ∀ i j : Fin 3, ContinuousOn (fun z => admSpatialBlock4 T.g_sync z i j) S.P :=
    fun i j => (T.hg_sync_cd (spatialIdx4 i) (spatialIdx4 j)).continuousOn.mono S.hP_sub_sync
  have hseg₁ := isSyncFutureCausalSeg4_of_timeCausal hsync_P hγ₁
  have hseg₂ := isSyncFutureCausalSeg4_of_timeCausal hsync_P hγ₂
  have hjoin : mkSpacetimePt4 (z₁ 0) (γ₁ (z₁ 0)) = mkSpacetimePt4 (z₁ 0) (γ₂ (z₁ 0)) := by
    rw [hγ₁_hi, hγ₂_lo]
  have hseg_cat := hseg₁.concat hseg₂ hjoin
  obtain ⟨γ_cat, hγ_cat, hstart, hend, _, _⟩ :=
    exists_syncTimeCausalCurve4_of_futureCausalSeg hsync_P hsym_P hnear_P hcont_P hseg_cat
  have hc_start : (if w 0 ≤ z₁ 0 then mkSpacetimePt4 (w 0) (γ₁ (w 0))
      else mkSpacetimePt4 (w 0) (γ₂ (w 0))) = w := by
    simp only [hu_w1, ↓reduceIte, hγ₁_lo, mkSpacetimePt4_eta]
  have hc_end : (if z₂ 0 ≤ z₁ 0 then mkSpacetimePt4 (z₂ 0) (γ₁ (z₂ 0))
      else mkSpacetimePt4 (z₂ 0) (γ₂ (z₂ 0))) = z₂ := by
    split_ifs with hle
    · have heq12 : z₂ 0 = z₁ 0 := le_antisymm hle hu_12
      rw [heq12, hγ₁_hi, ← hγ₂_lo, ← heq12, hγ₂_hi, mkSpacetimePt4_eta]
    · rw [hγ₂_hi, mkSpacetimePt4_eta]
  rw [hc_start] at hγ_cat hstart
  rw [hc_end] at hγ_cat hend
  exact ⟨hw_P, hu_sl_w, le_trans hu_w1 hu_12, γ_cat, hγ_cat, hstart, hend⟩

/-- Open vertical spacetime cylinder `Ioo u_lo u_hi ×₃ Metric.ball x₀ r_x`. -/
def syncCyl4 (u_lo u_hi : ℝ) (x₀ : Vec3) (r_x : ℝ) : Set SpacetimePt4 :=
  {w : SpacetimePt4 | u_lo < w 0 ∧ w 0 < u_hi ∧ spatialPart4 w ∈ Metric.ball x₀ r_x}

lemma isOpen_syncCyl4 (u_lo u_hi : ℝ) (x₀ : Vec3) (r_x : ℝ) :
    IsOpen (syncCyl4 u_lo u_hi x₀ r_x) := by
  have hsp_cont : Continuous spatialPart4 := by
    have heq : spatialPart4 = fun w : SpacetimePt4 =>
        ∑ i : Fin 3, (w (spatialIdx4 i)) • basisVec3 i := by
      funext w; apply PiLp.ext; intro i
      rw [piLp_sum_apply, Finset.sum_eq_single i]
      · simp [basisVec3, EuclideanSpace.single, spatialPart4, spatialIdx4]
      · intro j _ hne; simp [basisVec3, EuclideanSpace.single, Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [heq]
    exact continuous_finsetSum _ fun i _ =>
      ((coordCLM4 (spatialIdx4 i)).continuous).smul continuous_const
  have hset : syncCyl4 u_lo u_hi x₀ r_x =
      (coordCLM4 0) ⁻¹' Ioo u_lo u_hi ∩ spatialPart4 ⁻¹' Metric.ball x₀ r_x := by
    ext w; simp [syncCyl4, coordCLM4, and_assoc]
  rw [hset]
  exact (isOpen_Ioo.preimage (coordCLM4 0).continuous).inter
    (Metric.isOpen_ball.preimage hsp_cont)

/-- **Standalone Gauss's Lemma & 1D Geodesic Equation for `geodesicFrameSpray20` Shooting**:
If `Z_shoot : SpacetimePt4 → State20` is `C^∞` on `U_tall = syncCyl4 u_lo u_hi x₀ r_x`
(`u_lo < u_init < u_hi`), maps `F_shoot := state20Pos ∘ Z_shoot` into an open `C^∞` Lorentzian
domain `(Ω_t, g_e)`, satisfies `(d/dτ) Z_shoot (τ, x) = geodesicFrameSpray20 g_e (Z_shoot (τ, x))`
along every vertical line, and `pullbackSym2Field4 g_e F_shoot` is synchronous at `u = u_init`,
then `pullbackSym2Field4 g_e F_shoot` is synchronous throughout `U_tall`, and every vertical line
`τ ↦ F_shoot (mkSpacetimePt4 τ x)` satisfies the 1D geodesic ODE in `(Ω_t, g_e)`. -/
lemma synchronous_pullback_of_geodesicFrameSpray20
    {Ω_t : Set SpacetimePt4} (hΩ_t : IsOpen Ω_t)
    {g_e : Sym2Field4}
    (hg_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g_e p α β) Ω_t)
    (hlor : IsLorentzianMetric4 g_e Ω_t)
    {u_lo u_init u_hi : ℝ} (hu_lo : u_lo < u_init) (hu_hi : u_init < u_hi)
    {x₀ : Vec3} {r_x : ℝ}
    {Z_shoot : SpacetimePt4 → State20}
    (hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z_shoot (syncCyl4 u_lo u_hi x₀ r_x))
    (hF_maps : ∀ w ∈ syncCyl4 u_lo u_hi x₀ r_x, state20Pos (Z_shoot w) ∈ Ω_t)
    (hZ_vert : ∀ x ∈ Metric.ball x₀ r_x, ∀ u ∈ Ioo u_lo u_hi,
      HasDerivAt (fun τ => Z_shoot (mkSpacetimePt4 τ x))
        (geodesicFrameSpray20 g_e (Z_shoot (mkSpacetimePt4 u x))) u)
    (hsync_init : ∀ x ∈ Metric.ball x₀ r_x,
      let w₀ := mkSpacetimePt4 u_init x
      (pullbackSym2Field4 g_e (fun w => state20Pos (Z_shoot w))) w₀ 0 0 = -1 ∧
      ∀ i : Fin 3,
        (pullbackSym2Field4 g_e (fun w => state20Pos (Z_shoot w))) w₀ 0 (spatialIdx4 i) = 0) :
    let U_tall := syncCyl4 u_lo u_hi x₀ r_x
    let F_shoot : SpacetimePt4 → SpacetimePt4 := fun w => state20Pos (Z_shoot w)
    let g_shoot : Sym2Field4 := pullbackSym2Field4 g_e F_shoot
    (∀ w ∈ U_tall,
      g_shoot w 0 0 = -1 ∧
      ∀ i : Fin 3, g_shoot w 0 (spatialIdx4 i) = 0 ∧ g_shoot w (spatialIdx4 i) 0 = 0) ∧
    (∀ x ∈ Metric.ball x₀ r_x, ∀ u ∈ Ioo u_lo u_hi, ∀ ρ : Fin 4,
      let q := fun τ => F_shoot (mkSpacetimePt4 τ x)
      deriv (deriv (fun τ => q τ ρ)) u +
        ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g_e (q u) ρ α β *
            deriv (fun τ => q τ α) u * deriv (fun τ => q τ β) u = 0) := by
  intro U_tall F_shoot g_shoot
  have hU_open : IsOpen U_tall := isOpen_syncCyl4 u_lo u_hi x₀ r_x
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_shoot U_tall :=
    state20Pos.contDiff.comp_contDiffOn hZ_cd
  have hF_μ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F_shoot w μ) U_tall :=
    fun μ => (coordCLM4 μ).contDiff.comp_contDiffOn hF_cd
  have hU_μ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => state20Frame (Z_shoot w) 0 μ) U_tall :=
    fun μ => (state20FrameComp 0 μ).contDiff.comp_contDiffOn hZ_cd
  have hline_eq : ∀ (u : ℝ) (x : Vec3) (t : ℝ),
      mkSpacetimePt4 (u + t) x = mkSpacetimePt4 u x + t • basisE4 0 := by
    intro u x t; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
  have hpb_apply : ∀ (y : SpacetimePt4) (a b : Fin 4),
      g_shoot y a b =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          g_e (F_shoot y) μ ν *
            pderivE4 a (fun z => F_shoot z μ) y *
            pderivE4 b (fun z => F_shoot z ν) y := fun _ _ _ => rfl
  -- Relate `∂_0 F_shoot^μ` and vertical `deriv` to `state20Frame (Z_shoot w) 0 μ`, and `∂_0 U^ρ` to geodesic spray.
  have hpderiv0_F : ∀ w ∈ U_tall, ∀ μ : Fin 4,
      pderivE4 0 (fun y => F_shoot y μ) w = state20Frame (Z_shoot w) 0 μ := by
    intro w hw μ
    let u : ℝ := w 0
    let x : Vec3 := spatialPart4 w
    have hw_eta : mkSpacetimePt4 u x = w := mkSpacetimePt4_eta w
    have hd_fderiv : DifferentiableAt ℝ (fun y => F_shoot y μ) w :=
      ((hF_μ_cd μ).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by simp)
    have hd1 : HasDerivAt (fun t : ℝ => F_shoot (w + t • basisE4 0) μ)
        (pderivE4 0 (fun y => F_shoot y μ) w) (0 : ℝ) := by
      have hline_d : HasDerivAt (fun t : ℝ => w + t • basisE4 0) (basisE4 0) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisE4 0)).const_add w
      have hfd0 : HasFDerivAt (fun y => F_shoot y μ)
          (fderiv ℝ (fun y => F_shoot y μ) w) (w + (0 : ℝ) • basisE4 0) := by
        simpa using hd_fderiv.hasFDerivAt
      exact hfd0.comp_hasDerivAt (0 : ℝ) hline_d
    have hd_pos : HasDerivAt (fun τ : ℝ => F_shoot (mkSpacetimePt4 τ x) μ)
        (state20Frame (Z_shoot (mkSpacetimePt4 u x)) 0 μ) u := by
      have h1 := ((coordCLM4 μ).comp state20Pos).hasFDerivAt.comp_hasDerivAt u
        (hZ_vert x hw.2.2 u ⟨hw.1, hw.2.1⟩)
      have hval : ((coordCLM4 μ).comp state20Pos)
            (geodesicFrameSpray20 g_e (Z_shoot (mkSpacetimePt4 u x))) =
          state20Frame (Z_shoot (mkSpacetimePt4 u x)) 0 μ := by
        change (state20Pos (geodesicFrameSpray20 g_e (Z_shoot (mkSpacetimePt4 u x)))) μ = _
        dsimp [geodesicFrameSpray20]
        rw [state20Pos_mkState20, piLp_sum_apply, Finset.sum_eq_single μ]
        · simp [PiLp.smul_apply, basisE4]
        · intro ν _ hne; simp [PiLp.smul_apply, basisE4, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ μ)).elim
      rwa [hval] at h1
    have hd2 : HasDerivAt (fun t : ℝ => F_shoot (w + t • basisE4 0) μ)
        (state20Frame (Z_shoot w) 0 μ) (0 : ℝ) := by
      have hadd_d : HasDerivAt (fun t : ℝ => u + t) (1 : ℝ) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add u
      have hd_pos0 : HasDerivAt (fun τ : ℝ => F_shoot (mkSpacetimePt4 τ x) μ)
          (state20Frame (Z_shoot (mkSpacetimePt4 u x)) 0 μ) (u + (0 : ℝ)) := by
        simpa using hd_pos
      have hcomp := HasDerivAt.comp (0 : ℝ) hd_pos0 hadd_d
      have hfn : ((fun τ : ℝ => F_shoot (mkSpacetimePt4 τ x) μ) ∘ fun t : ℝ => u + t) =
          fun t : ℝ => F_shoot (w + t • basisE4 0) μ := by
        funext t; dsimp only [Function.comp_apply]; rw [hline_eq, hw_eta]
      rw [hfn, hw_eta, mul_one] at hcomp
      exact hcomp
    exact hd1.unique hd2
  have hpderiv0_U : ∀ w ∈ U_tall, ∀ ρ : Fin 4,
      pderivE4 0 (fun y => state20Frame (Z_shoot y) 0 ρ) w =
        - ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_e (F_shoot w) ρ α β *
              state20Frame (Z_shoot w) 0 α * state20Frame (Z_shoot w) 0 β := by
    intro w hw ρ
    let u : ℝ := w 0
    let x : Vec3 := spatialPart4 w
    have hw_eta : mkSpacetimePt4 u x = w := mkSpacetimePt4_eta w
    have hd_fderiv : DifferentiableAt ℝ (fun y => state20Frame (Z_shoot y) 0 ρ) w :=
      ((hU_μ_cd ρ).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by simp)
    have hd1 : HasDerivAt (fun t : ℝ => state20Frame (Z_shoot (w + t • basisE4 0)) 0 ρ)
        (pderivE4 0 (fun y => state20Frame (Z_shoot y) 0 ρ) w) (0 : ℝ) := by
      have hline_d : HasDerivAt (fun t : ℝ => w + t • basisE4 0) (basisE4 0) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisE4 0)).const_add w
      have hfd0 : HasFDerivAt (fun y => state20Frame (Z_shoot y) 0 ρ)
          (fderiv ℝ (fun y => state20Frame (Z_shoot y) 0 ρ) w) (w + (0 : ℝ) • basisE4 0) := by
        simpa using hd_fderiv.hasFDerivAt
      exact hfd0.comp_hasDerivAt (0 : ℝ) hline_d
    have hd_fr : HasDerivAt (fun τ : ℝ => state20Frame (Z_shoot (mkSpacetimePt4 τ x)) 0 ρ)
        (- ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_e (F_shoot (mkSpacetimePt4 u x)) ρ α β *
              state20Frame (Z_shoot (mkSpacetimePt4 u x)) 0 α *
              state20Frame (Z_shoot (mkSpacetimePt4 u x)) 0 β) u := by
      have h1 := (state20FrameComp 0 ρ).hasFDerivAt.comp_hasDerivAt u
        (hZ_vert x hw.2.2 u ⟨hw.1, hw.2.1⟩)
      have hval : (state20FrameComp 0 ρ)
            (geodesicFrameSpray20 g_e (Z_shoot (mkSpacetimePt4 u x))) =
          - ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g_e (F_shoot (mkSpacetimePt4 u x)) ρ α β *
                state20Frame (Z_shoot (mkSpacetimePt4 u x)) 0 α *
                state20Frame (Z_shoot (mkSpacetimePt4 u x)) 0 β :=
        state20Frame_mkState20 _ _ 0 ρ
      rwa [hval] at h1
    have hd2 : HasDerivAt (fun t : ℝ => state20Frame (Z_shoot (w + t • basisE4 0)) 0 ρ)
        (- ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_e (F_shoot w) ρ α β *
              state20Frame (Z_shoot w) 0 α * state20Frame (Z_shoot w) 0 β) (0 : ℝ) := by
      have hadd_d : HasDerivAt (fun t : ℝ => u + t) (1 : ℝ) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add u
      have hd_fr0 : HasDerivAt (fun τ : ℝ => state20Frame (Z_shoot (mkSpacetimePt4 τ x)) 0 ρ)
          (- ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 g_e (F_shoot (mkSpacetimePt4 u x)) ρ α β *
                state20Frame (Z_shoot (mkSpacetimePt4 u x)) 0 α *
                state20Frame (Z_shoot (mkSpacetimePt4 u x)) 0 β) (u + (0 : ℝ)) := by
        simpa using hd_fr
      have hcomp := HasDerivAt.comp (0 : ℝ) hd_fr0 hadd_d
      have hfn : ((fun τ : ℝ => state20Frame (Z_shoot (mkSpacetimePt4 τ x)) 0 ρ) ∘
            fun t : ℝ => u + t) =
          fun t : ℝ => state20Frame (Z_shoot (w + t • basisE4 0)) 0 ρ := by
        funext t; dsimp only [Function.comp_apply]; rw [hline_eq, hw_eta]
      rw [hfn, hw_eta, mul_one] at hcomp
      exact hcomp
    exact hd1.unique hd2
  -- 1D geodesic ODE along every vertical line in `U_tall`:
  have hgeo_vert : ∀ x ∈ Metric.ball x₀ r_x, ∀ u ∈ Ioo u_lo u_hi, ∀ ρ : Fin 4,
      let q := fun τ => F_shoot (mkSpacetimePt4 τ x)
      deriv (deriv (fun τ => q τ ρ)) u +
        ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g_e (q u) ρ α β *
            deriv (fun τ => q τ α) u * deriv (fun τ => q τ β) u = 0 := by
    intro x hx u hu ρ
    have hv_eq : ∀ τ ∈ Ioo u_lo u_hi, ∀ α : Fin 4,
        deriv (fun r => F_shoot (mkSpacetimePt4 r x) α) τ =
          state20Frame (Z_shoot (mkSpacetimePt4 τ x)) 0 α := by
      intro τ hτ α
      have hd_pos : HasDerivAt (fun r => F_shoot (mkSpacetimePt4 r x) α)
          (state20Frame (Z_shoot (mkSpacetimePt4 τ x)) 0 α) τ := by
        have h1 := ((coordCLM4 α).comp state20Pos).hasFDerivAt.comp_hasDerivAt τ
          (hZ_vert x hx τ hτ)
        have hval : ((coordCLM4 α).comp state20Pos)
              (geodesicFrameSpray20 g_e (Z_shoot (mkSpacetimePt4 τ x))) =
            state20Frame (Z_shoot (mkSpacetimePt4 τ x)) 0 α := by
          change (state20Pos (geodesicFrameSpray20 g_e (Z_shoot (mkSpacetimePt4 τ x)))) α = _
          dsimp [geodesicFrameSpray20]
          rw [state20Pos_mkState20, piLp_sum_apply, Finset.sum_eq_single α]
          · simp [PiLp.smul_apply, basisE4]
          · intro ν _ hne; simp [PiLp.smul_apply, basisE4, Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ α)).elim
        rwa [hval] at h1
      exact hd_pos.deriv
    have hev_v : (fun τ => deriv (fun r => F_shoot (mkSpacetimePt4 r x) ρ) τ) =ᶠ[nhds u]
        (fun τ => state20Frame (Z_shoot (mkSpacetimePt4 τ x)) 0 ρ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with τ hτ using hv_eq τ hτ ρ
    have hd_fr : HasDerivAt (fun τ => state20Frame (Z_shoot (mkSpacetimePt4 τ x)) 0 ρ)
        (- ∑ α : Fin 4, ∑ β : Fin 4,
            christoffel4 g_e (F_shoot (mkSpacetimePt4 u x)) ρ α β *
              state20Frame (Z_shoot (mkSpacetimePt4 u x)) 0 α *
              state20Frame (Z_shoot (mkSpacetimePt4 u x)) 0 β) u := by
      have h1 := (state20FrameComp 0 ρ).hasFDerivAt.comp_hasDerivAt u (hZ_vert x hx u hu)
      have hval : (state20FrameComp 0 ρ)
            (geodesicFrameSpray20 g_e (Z_shoot (mkSpacetimePt4 u x))) = _ :=
        state20Frame_mkState20 _ _ 0 ρ
      rwa [hval] at h1
    dsimp only
    rw [hev_v.deriv_eq, hd_fr.deriv]
    simp_rw [hv_eq u hu]
    ring1
  -- `g_shoot w 0 0 = -1` throughout `U_tall` via `geodesicFrameSpray20_inner_const`:
  have hg00 : ∀ w ∈ U_tall, g_shoot w 0 0 = -1 := by
    intro w hw
    let u : ℝ := w 0
    let x : Vec3 := spatialPart4 w
    have hw_eta : mkSpacetimePt4 u x = w := mkSpacetimePt4_eta w
    let w₀ := mkSpacetimePt4 u_init x
    have hw₀_U : w₀ ∈ U_tall := by
      refine ⟨?_, ?_, ?_⟩
      · rw [mkSpacetimePt4_zero]; exact hu_lo
      · rw [mkSpacetimePt4_zero]; exact hu_hi
      · rw [spatialPart4_mkSpacetimePt4]; exact hw.2.2
    have hpb_00 : ∀ y ∈ U_tall,
        g_shoot y 0 0 =
          dotProduct (state20Frame (Z_shoot y) 0)
            ((g_e (state20Pos (Z_shoot y))).mulVec (state20Frame (Z_shoot y) 0)) := by
      intro y hy
      rw [hpb_apply y 0 0]
      simp_rw [hpderiv0_F y hy]
      unfold Matrix.mulVec
      unfold dotProduct
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring1
    let s₁ := min u_init u
    let s₂ := max u_init u
    have hs₁₂ : s₁ ≤ s₂ := le_trans (min_le_left _ _) (le_max_left _ _)
    have hsub : Icc s₁ s₂ ⊆ Ioo u_lo u_hi := fun r hr =>
      ⟨lt_of_lt_of_le (lt_min hu_lo hw.1) hr.1, lt_of_le_of_lt hr.2 (max_lt hu_hi hw.2.1)⟩
    have hz_in : ∀ r ∈ Icc s₁ s₂, state20Pos (Z_shoot (mkSpacetimePt4 r x)) ∈ Ω_t := by
      intro r hr
      apply hF_maps
      refine ⟨(hsub hr).1, (hsub hr).2, ?_⟩
      rw [spatialPart4_mkSpacetimePt4]; exact hw.2.2
    have hz_ode : ∀ r ∈ Icc s₁ s₂,
        HasDerivWithinAt (fun τ => Z_shoot (mkSpacetimePt4 τ x))
          (geodesicFrameSpray20 g_e (Z_shoot (mkSpacetimePt4 r x))) (Icc s₁ s₂) r :=
      fun r hr => (hZ_vert x hw.2.2 r (hsub hr)).hasDerivWithinAt
    have hconst_u := geodesicFrameSpray20_inner_const hΩ_t
      (fun α β => (hg_cd α β).of_le (by simp)) hlor hs₁₂ hz_in hz_ode 0 0
      (s := u) ⟨min_le_right _ _, le_max_right _ _⟩
    have hconst_0 := geodesicFrameSpray20_inner_const hΩ_t
      (fun α β => (hg_cd α β).of_le (by simp)) hlor hs₁₂ hz_in hz_ode 0 0
      (s := u_init) ⟨min_le_left _ _, le_max_left _ _⟩
    rw [hpb_00 w hw, ← hw_eta, hconst_u, ← hconst_0, ← hpb_00 w₀ hw₀_U]
    exact (hsync_init x hw.2.2).1
  -- `g_shoot w 0 j = 0` throughout `U_tall` by differentiating in `w 0` (`∂_0 (g_shoot w 0 j) = 0`)!
  have hg0j : ∀ w ∈ U_tall, ∀ i : Fin 3,
      g_shoot w 0 (spatialIdx4 i) = 0 ∧ g_shoot w (spatialIdx4 i) 0 = 0 := by
    intro w hw i
    let j := spatialIdx4 i
    have hsym_shoot : ∀ y ∈ U_tall, g_shoot y j 0 = g_shoot y 0 j := by
      intro y hy
      rw [hpb_apply y j 0, hpb_apply y 0 j]
      have hsym_y : ∀ μ ν : Fin 4, g_e (F_shoot y) μ ν = g_e (F_shoot y) ν μ := fun μ ν =>
        congrFun (congrFun (hlor.symm (F_shoot y) (hF_maps y hy)).eq ν) μ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [hsym_y μ ν]; ring1
    suffices h0 : g_shoot w 0 j = 0 by exact ⟨h0, (hsym_shoot w hw).trans h0⟩
    have hpderiv_g0j_zero : ∀ y ∈ U_tall, pderivE4 0 (fun z => g_shoot z 0 j) y = 0 := by
      intro y hy
      let q := F_shoot y
      have hq_Ω : q ∈ Ω_t := hF_maps y hy
      have hsym_q : ∀ μ ν : Fin 4, g_e q μ ν = g_e q ν μ := fun μ ν =>
        congrFun (congrFun (hlor.symm q hq_Ω).eq ν) μ
      have hcompat : ∀ α μ ν : Fin 4,
          pderivE4 α (fun p => g_e p μ ν) q =
            (∑ ρ : Fin 4, g_e q ν ρ * christoffel4 g_e q ρ α μ) +
            (∑ ρ : Fin 4, g_e q μ ρ * christoffel4 g_e q ρ α ν) :=
        fun α μ ν => pderivE4_g4_eq_christoffel4 hΩ_t hlor hq_Ω α μ ν
      have hΓ_sym : ∀ ρ α β : Fin 4, christoffel4 g_e q ρ α β = christoffel4 g_e q ρ β α :=
        fun ρ α β => christoffel4_symm hΩ_t hlor hq_Ω ρ α β
      have hd_F_all : DifferentiableAt ℝ F_shoot y :=
        (hF_cd.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by simp)
      have hd_pF : ∀ α μ : Fin 4, DifferentiableAt ℝ (pderivE4 α (fun z => F_shoot z μ)) y :=
        fun α μ => (((contDiffOn_pderivE4 hU_open (n := 1)
          ((hF_μ_cd μ).of_le (by simp)) α).contDiffAt (hU_open.mem_nhds hy)).differentiableAt
          one_ne_zero)
      have hd_gF : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun z => g_e (F_shoot z) μ ν) y :=
        fun μ ν => show DifferentiableAt ℝ ((fun p => g_e p μ ν) ∘ F_shoot) y from
          DifferentiableAt.comp y
            (((hg_cd μ ν).contDiffAt (hΩ_t.mem_nhds hq_Ω)).differentiableAt (by simp)) hd_F_all
      have hpderiv_gF : ∀ γ μ ν : Fin 4,
          pderivE4 γ (fun z => g_e (F_shoot z) μ ν) y =
            ∑ α : Fin 4, pderivE4 α (fun p => g_e p μ ν) q * pderivE4 γ (fun z => F_shoot z α) y := by
        intro γ μ ν
        have hdg : DifferentiableAt ℝ (fun p => g_e p μ ν) q :=
          ((hg_cd μ ν).contDiffAt (hΩ_t.mem_nhds hq_Ω)).differentiableAt (by simp)
        unfold pderivE4
        change fderiv ℝ ((fun p => g_e p μ ν) ∘ F_shoot) y (basisE4 γ) = _
        rw [(hdg.hasFDerivAt.comp y hd_F_all.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
        have hFy : fderiv ℝ F_shoot y (basisE4 γ) =
            ∑ α : Fin 4, (fderiv ℝ (fun z => F_shoot z α) y (basisE4 γ)) • basisE4 α := by
          apply PiLp.ext; intro α
          rw [piLp_sum_apply, Finset.sum_eq_single α]
          · have hb1 : (basisE4 α) α = 1 := by simp [basisE4, EuclideanSpace.single]
            simp only [PiLp.smul_apply, hb1, smul_eq_mul, mul_one]
            have hc := DFunLike.congr_fun
              (((coordCLM4 α).hasFDerivAt.comp y hd_F_all.hasFDerivAt).fderiv) (basisE4 γ)
            exact hc.symm
          · intro β _ hne
            have hb0 : (basisE4 β) α = 0 := by simp [basisE4, EuclideanSpace.single, Ne.symm hne]
            rw [PiLp.smul_apply, hb0, smul_zero]
          · intro h; exact (h (Finset.mem_univ α)).elim
        rw [hFy, map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hg00_ev : (fun z => g_shoot z 0 0) =ᶠ[nhds y] fun _ => (-1 : ℝ) := by
        filter_upwards [hU_open.mem_nhds hy] with z hz using hg00 z hz
      have h0_spatial : pderivE4 j (fun z => g_shoot z 0 0) y = 0 := by
        rw [pderivE4_eq_of_eventuallyEq j hg00_ev, pderivE4_const]
      have hfn_00 : (fun z => g_shoot z 0 0) =
          fun z => ∑ μ : Fin 4, ∑ ν : Fin 4,
            g_e (F_shoot z) μ ν * pderivE4 0 (fun r => F_shoot r μ) z *
              pderivE4 0 (fun r => F_shoot r ν) z := by
        funext z; exact hpb_apply z 0 0
      have hfn_0j : (fun z => g_shoot z 0 j) =
          fun z => ∑ μ : Fin 4, ∑ ν : Fin 4,
            g_e (F_shoot z) μ ν * pderivE4 0 (fun r => F_shoot r μ) z *
              pderivE4 j (fun r => F_shoot r ν) z := by
        funext z; exact hpb_apply z 0 j
      have hexp_00 : pderivE4 j (fun z => g_shoot z 0 0) y =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            ((∑ α : Fin 4, pderivE4 α (fun p => g_e p μ ν) q * pderivE4 j (fun z => F_shoot z α) y) *
                pderivE4 0 (fun z => F_shoot z μ) y * pderivE4 0 (fun z => F_shoot z ν) y +
              g_e q μ ν * pderivE4 j (pderivE4 0 (fun z => F_shoot z μ)) y *
                pderivE4 0 (fun z => F_shoot z ν) y +
              g_e q μ ν * pderivE4 0 (fun z => F_shoot z μ) y *
                pderivE4 j (pderivE4 0 (fun z => F_shoot z ν)) y) := by
        rw [hfn_00, pderivE4_finset_sum Finset.univ
          (f := fun μ z => ∑ ν : Fin 4,
            g_e (F_shoot z) μ ν * pderivE4 0 (fun r => F_shoot r μ) z *
              pderivE4 0 (fun r => F_shoot r ν) z)
          (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
            show DifferentiableAt ℝ (fun z =>
              g_e (F_shoot z) μ ν * pderivE4 0 (fun r => F_shoot r μ) z *
                pderivE4 0 (fun r => F_shoot r ν) z) y from
              ((hd_gF μ ν).mul (hd_pF 0 μ)).mul (hd_pF 0 ν))]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderivE4_finset_sum Finset.univ
          (f := fun ν z =>
            g_e (F_shoot z) μ ν * pderivE4 0 (fun r => F_shoot r μ) z *
              pderivE4 0 (fun r => F_shoot r ν) z)
          (fun ν _ => show DifferentiableAt ℝ (fun z =>
              g_e (F_shoot z) μ ν * pderivE4 0 (fun r => F_shoot r μ) z *
                pderivE4 0 (fun r => F_shoot r ν) z) y from
            ((hd_gF μ ν).mul (hd_pF 0 μ)).mul (hd_pF 0 ν))]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [pderivE4_mul ((hd_gF μ ν).fun_mul (hd_pF 0 μ)) (hd_pF 0 ν),
          pderivE4_mul (hd_gF μ ν) (hd_pF 0 μ), hpderiv_gF j μ ν]
        ring1
      have hexp_0j : pderivE4 0 (fun z => g_shoot z 0 j) y =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            ((∑ α : Fin 4, pderivE4 α (fun p => g_e p μ ν) q * pderivE4 0 (fun z => F_shoot z α) y) *
                pderivE4 0 (fun z => F_shoot z μ) y * pderivE4 j (fun z => F_shoot z ν) y +
              g_e q μ ν * pderivE4 0 (pderivE4 0 (fun z => F_shoot z μ)) y *
                pderivE4 j (fun z => F_shoot z ν) y +
              g_e q μ ν * pderivE4 0 (fun z => F_shoot z μ) y *
                pderivE4 0 (pderivE4 j (fun z => F_shoot z ν)) y) := by
        rw [hfn_0j, pderivE4_finset_sum Finset.univ
          (f := fun μ z => ∑ ν : Fin 4,
            g_e (F_shoot z) μ ν * pderivE4 0 (fun r => F_shoot r μ) z *
              pderivE4 j (fun r => F_shoot r ν) z)
          (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
            show DifferentiableAt ℝ (fun z =>
              g_e (F_shoot z) μ ν * pderivE4 0 (fun r => F_shoot r μ) z *
                pderivE4 j (fun r => F_shoot r ν) z) y from
              ((hd_gF μ ν).mul (hd_pF 0 μ)).mul (hd_pF j ν))]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderivE4_finset_sum Finset.univ
          (f := fun ν z =>
            g_e (F_shoot z) μ ν * pderivE4 0 (fun r => F_shoot r μ) z *
              pderivE4 j (fun r => F_shoot r ν) z)
          (fun ν _ => show DifferentiableAt ℝ (fun z =>
              g_e (F_shoot z) μ ν * pderivE4 0 (fun r => F_shoot r μ) z *
                pderivE4 j (fun r => F_shoot r ν) z) y from
            ((hd_gF μ ν).mul (hd_pF 0 μ)).mul (hd_pF j ν))]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [pderivE4_mul ((hd_gF μ ν).fun_mul (hd_pF 0 μ)) (hd_pF j ν),
          pderivE4_mul (hd_gF μ ν) (hd_pF 0 μ), hpderiv_gF 0 μ ν]
        ring1
      have hcomm_j : ∀ ν : Fin 4,
          pderivE4 0 (pderivE4 j (fun z => F_shoot z ν)) y =
            pderivE4 j (pderivE4 0 (fun z => F_shoot z ν)) y :=
        fun ν => pderivE4_comm (((hF_μ_cd ν).contDiffAt (hU_open.mem_nhds hy)).of_le (by simp)) 0 j
      have hdd0_F : ∀ μ : Fin 4,
          pderivE4 0 (pderivE4 0 (fun z => F_shoot z μ)) y =
            - ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 g_e q μ α β *
                  state20Frame (Z_shoot y) 0 α * state20Frame (Z_shoot y) 0 β := by
        intro μ
        have hev : pderivE4 0 (fun z => F_shoot z μ) =ᶠ[nhds y]
            fun z => state20Frame (Z_shoot z) 0 μ := by
          filter_upwards [hU_open.mem_nhds hy] with z hz using hpderiv0_F z hz μ
        rw [pderivE4_eq_of_eventuallyEq 0 hev]
        exact hpderiv0_U y hy μ
      have hsub_half : pderivE4 0 (fun z => g_shoot z 0 j) y =
          pderivE4 0 (fun z => g_shoot z 0 j) y - (1 / 2 : ℝ) * pderivE4 j (fun z => g_shoot z 0 0) y := by
        rw [h0_spatial, mul_zero, sub_zero]
      rw [hsub_half, hexp_0j, hexp_00]
      simp_rw [hcomm_j, hdd0_F, hpderiv0_F y hy, hcompat]
      simp only [Fin.sum_univ_four]
      rw [hsym_q 1 0, hsym_q 2 0, hsym_q 3 0, hsym_q 2 1, hsym_q 3 1, hsym_q 3 2]
      rw [hΓ_sym 0 1 0, hΓ_sym 0 2 0, hΓ_sym 0 3 0, hΓ_sym 0 2 1, hΓ_sym 0 3 1, hΓ_sym 0 3 2,
          hΓ_sym 1 1 0, hΓ_sym 1 2 0, hΓ_sym 1 3 0, hΓ_sym 1 2 1, hΓ_sym 1 3 1, hΓ_sym 1 3 2,
          hΓ_sym 2 1 0, hΓ_sym 2 2 0, hΓ_sym 2 3 0, hΓ_sym 2 2 1, hΓ_sym 2 3 1, hΓ_sym 2 3 2,
          hΓ_sym 3 1 0, hΓ_sym 3 2 0, hΓ_sym 3 3 0, hΓ_sym 3 2 1, hΓ_sym 3 3 1, hΓ_sym 3 3 2]
      ring1
    -- Integrate along the vertical line from `u_init` to `w 0`!
    let x := spatialPart4 w
    let φ_vert : ℝ → ℝ := fun τ => g_shoot (mkSpacetimePt4 τ x) 0 j
    have hφ_deriv0 : ∀ τ ∈ Ioo u_lo u_hi, HasDerivAt φ_vert 0 τ := by
      intro τ hτ
      let w_τ := mkSpacetimePt4 τ x
      have hw_τ : w_τ ∈ U_tall := by
        refine ⟨?_, ?_, ?_⟩
        · rw [mkSpacetimePt4_zero]; exact hτ.1
        · rw [mkSpacetimePt4_zero]; exact hτ.2
        · rw [spatialPart4_mkSpacetimePt4]; exact hw.2.2
      have hcd_g0j : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_shoot z 0 j) U_tall := by
        have hfn_0j : (fun z => g_shoot z 0 j) =
            fun z => ∑ μ : Fin 4, ∑ ν : Fin 4,
              g_e (F_shoot z) μ ν * pderivE4 0 (fun r => F_shoot r μ) z *
                pderivE4 j (fun r => F_shoot r ν) z := by
          funext z; exact hpb_apply z 0 j
        rw [hfn_0j]
        refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
        exact (((hg_cd μ ν).comp hF_cd fun z hz => hF_maps z hz).mul
          (contDiffOn_infty.mpr fun m =>
            contDiffOn_pderivE4 hU_open (n := m) ((hF_μ_cd μ).of_le (by simp)) 0)).mul
          (contDiffOn_infty.mpr fun m =>
            contDiffOn_pderivE4 hU_open (n := m) ((hF_μ_cd ν).of_le (by simp)) j)
      have hdf : DifferentiableAt ℝ (fun z => g_shoot z 0 j) w_τ :=
        (hcd_g0j.contDiffAt (hU_open.mem_nhds hw_τ)).differentiableAt (by simp)
      have hline_d : HasDerivAt (fun r : ℝ => mkSpacetimePt4 r x) (basisE4 0) τ := by
        have hfn : (fun r : ℝ => mkSpacetimePt4 r x) =
            fun r : ℝ => mkSpacetimePt4 0 x + r • basisE4 0 := by
          funext r; simpa [zero_add] using hline_eq 0 x r
        rw [hfn]
        simpa using ((hasDerivAt_id τ).smul_const (basisE4 0)).const_add (mkSpacetimePt4 0 x)
      have hc := hdf.hasFDerivAt.comp_hasDerivAt τ hline_d
      have hval : (fderiv ℝ (fun z => g_shoot z 0 j) w_τ) (basisE4 0) = 0 :=
        hpderiv_g0j_zero w_τ hw_τ
      rwa [hval] at hc
    let s₁ := min u_init (w 0)
    let s₂ := max u_init (w 0)
    have hsub : Icc s₁ s₂ ⊆ Ioo u_lo u_hi := fun r hr =>
      ⟨lt_of_lt_of_le (lt_min hu_lo hw.1) hr.1, lt_of_le_of_lt hr.2 (max_lt hu_hi hw.2.1)⟩
    have hφ_cont : ContinuousOn φ_vert (Icc s₁ s₂) := fun r hr =>
      (hφ_deriv0 r (hsub hr)).continuousAt.continuousWithinAt
    have hφ_diff : DifferentiableOn ℝ φ_vert (interior (Icc s₁ s₂)) := fun r hr =>
      (hφ_deriv0 r (hsub (interior_subset hr))).differentiableAt.differentiableWithinAt
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂) hφ_cont hφ_diff
      (fun r hr => le_of_eq (hφ_deriv0 r (hsub (interior_subset hr))).deriv.symm)
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂) hφ_cont hφ_diff
      (fun r hr => le_of_eq (hφ_deriv0 r (hsub (interior_subset hr))).deriv)
    have hw_mem : w 0 ∈ Icc s₁ s₂ := ⟨min_le_right _ _, le_max_right _ _⟩
    have hu_mem : u_init ∈ Icc s₁ s₂ := ⟨min_le_left _ _, le_max_left _ _⟩
    have heq : φ_vert (w 0) = φ_vert u_init := by
      rcases le_total u_init (w 0) with hle | hle
      · exact le_antisymm (hanti hu_mem hw_mem hle) (hmono hu_mem hw_mem hle)
      · exact le_antisymm (hmono hw_mem hu_mem hle) (hanti hw_mem hu_mem hle)
    dsimp only [φ_vert, x] at heq
    rw [mkSpacetimePt4_eta] at heq
    rw [heq]
    exact (hsync_init (spatialPart4 w) hw.2.2).2 i
  exact ⟨fun w hw => ⟨hg00 w hw, hg0j w hw⟩, hgeo_vert⟩

/-- **Vertical Segment Tube Lemma (`tube_syncCyl4_around_segment`)**:
If an open set `Ω ⊆ SpacetimePt4` contains the compact vertical segment
`{mkSpacetimePt4 u x₀ | u ∈ Icc u₁ u₂}` (`u₁ ≤ u₂`), then `syncCyl4 (u₁ - δ) (u₂ + δ) x₀ r ⊆ Ω`
for some `δ > 0` and `r > 0`. -/
lemma tube_syncCyl4_around_segment
    {Ω : Set SpacetimePt4} (hΩ : IsOpen Ω) {u₁ u₂ : ℝ} (hu₁₂ : u₁ ≤ u₂) {x₀ : Vec3}
    (hseg : ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u x₀ ∈ Ω) :
    ∃ (δ r : ℝ), 0 < δ ∧ 0 < r ∧ syncCyl4 (u₁ - δ) (u₂ + δ) x₀ r ⊆ Ω := by
  have hball : ∀ u : Icc u₁ u₂,
      ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (mkSpacetimePt4 u.1 x₀) (2 * ρ) ⊆ Ω := by
    intro u
    obtain ⟨R_u, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ _ (hseg u.1 u.2)
    refine ⟨R_u / 2, half_pos hR_pos, ?_⟩
    simpa [mul_div_cancel₀ R_u (two_ne_zero' ℝ)] using hR_sub
  choose ρ hρ_pos hρ_sub using hball
  have hcov : Icc u₁ u₂ ⊆ ⋃ u : Icc u₁ u₂, Ioo (u.1 - ρ u) (u.1 + ρ u) := by
    intro t ht
    refine mem_iUnion.mpr ⟨⟨t, ht⟩, ?_⟩
    exact ⟨sub_lt_self t (hρ_pos ⟨t, ht⟩), lt_add_of_pos_right t (hρ_pos ⟨t, ht⟩)⟩
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun u : Icc u₁ u₂ => Ioo (u.1 - ρ u) (u.1 + ρ u)) (fun _ => isOpen_Ioo) hcov
  have hu₁_mem : u₁ ∈ Icc u₁ u₂ := ⟨le_rfl, hu₁₂⟩
  have hu₂_mem : u₂ ∈ Icc u₁ u₂ := ⟨hu₁₂, le_rfl⟩
  obtain ⟨i₁, hi₁_F, _⟩ := mem_iUnion₂.mp (hF_cov hu₁_mem)
  have hF_ne : F.Nonempty := ⟨i₁, hi₁_F⟩
  let O_u : Set ℝ := ⋃ u ∈ F, Ioo (u.1 - ρ u) (u.1 + ρ u)
  have hO_open : IsOpen O_u := isOpen_biUnion fun _ _ => isOpen_Ioo
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hO_open u₁ (hF_cov hu₁_mem)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp hO_open u₂ (hF_cov hu₂_mem)
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let r : ℝ := F.inf' hF_ne ρ
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hF_ne).mpr fun i _ => hρ_pos i
  refine ⟨δ, r, hδ_pos, hr_pos, fun w hw => ?_⟩
  have hw0_O : w 0 ∈ O_u := by
    by_cases hlt1 : w 0 < u₁
    · apply hδ₁_sub
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : δ ≤ δ₁ := min_le_left _ _
      exact ⟨by linarith [hw.1, h1], by linarith [hlt1, hδ₁_pos]⟩
    · by_cases hgt2 : u₂ < w 0
      · apply hδ₂_sub
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h2 : δ ≤ δ₂ := min_le_right _ _
        exact ⟨by linarith [hgt2, hδ₂_pos], by linarith [hw.2.1, h2]⟩
      · exact hF_cov ⟨not_lt.mp hlt1, not_lt.mp hgt2⟩
  obtain ⟨i, hi_F, hw0_i⟩ := mem_iUnion₂.mp hw0_O
  apply hρ_sub i
  rw [Metric.mem_ball, dist_eq_norm]
  have hr_le : r ≤ ρ i := Finset.inf'_le ρ hi_F
  have hu_lt : |w 0 - i.1| < ρ i := abs_lt.mpr ⟨by linarith [hw0_i.1], by linarith [hw0_i.2]⟩
  have hsp_lt : ‖spatialPart4 w - x₀‖ < ρ i := by
    have h1 : dist (spatialPart4 w) x₀ < r := hw.2.2
    rw [dist_eq_norm] at h1
    exact lt_of_lt_of_le h1 hr_le
  have hdecomp : w - mkSpacetimePt4 i.1 x₀ =
      (w 0 - i.1) • basisE4 0 + mkSpacetimePt4 0 (spatialPart4 w - x₀) := by
    ext μ; fin_cases μ <;> simp [mkSpacetimePt4, spatialPart4, basisE4, EuclideanSpace.single]
  have hsp0_norm : ‖mkSpacetimePt4 0 (spatialPart4 w - x₀)‖ = ‖spatialPart4 w - x₀‖ :=
    norm_mkSpacetimePt4_zero (spatialPart4 w - x₀)
  have hbasis_norm : ‖basisE4 0‖ ≤ 1 := by
    have hsq : ‖basisE4 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [basisE4, EuclideanSpace.single]
    nlinarith [norm_nonneg (basisE4 0)]
  calc ‖w - mkSpacetimePt4 i.1 x₀‖
      = ‖(w 0 - i.1) • basisE4 0 + mkSpacetimePt4 0 (spatialPart4 w - x₀)‖ := by rw [hdecomp]
    _ ≤ ‖(w 0 - i.1) • basisE4 0‖ + ‖mkSpacetimePt4 0 (spatialPart4 w - x₀)‖ := norm_add_le _ _
    _ = |w 0 - i.1| * ‖basisE4 0‖ + ‖spatialPart4 w - x₀‖ := by
        rw [norm_smul, Real.norm_eq_abs, hsp0_norm]
    _ ≤ |w 0 - i.1| * 1 + ‖spatialPart4 w - x₀‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hbasis_norm (abs_nonneg _)) le_rfl
    _ < ρ i + ρ i := by linarith
    _ = 2 * ρ i := by ring

/-- Local vertical-cylinder synchronous vacuum extension around `z₀ ∈ S.truncSyncPast4 p`,
reaching down to `(S.u_base + S.u_slice) / 2` where it agrees with `(maxSyncMap4 S, T.g_sync)`
below `S.u_slice / 2`. -/
structure LocalBoundaryCylExt4
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    (z₀ : SpacetimePt4) where
  u_top : ℝ
  r_x : ℝ
  hu_top_gt : z₀ 0 < u_top
  hr_x_pos : 0 < r_x
  Cyl : Set SpacetimePt4
  hCyl_def : Cyl = syncCyl4 ((S.u_base + S.u_slice) / 2) u_top (spatialPart4 z₀) r_x
  hCyl_sub_P : Cyl ⊆ S.P
  Ψ : SpacetimePt4 → M
  g_loc : Sym2Field4
  hg_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g_loc w μ ν) Cyl
  hg_vac : SatisfiesEinsteinVacuum4 g_loc Cyl
  hg_sync : ∀ w ∈ Cyl, g_loc w 0 0 = -1 ∧
    ∀ i : Fin 3, g_loc w 0 (spatialIdx4 i) = 0 ∧ g_loc w (spatialIdx4 i) 0 = 0
  heq_low : ∀ w ∈ Cyl, w 0 ≤ S.u_slice / 2 →
    Ψ w = maxSyncMap4 S w ∧ g_loc w = T.g_sync w
  hchart_iso :
    ∀ w ∈ Cyl, ∃ (e : OpenPartialHomeomorph M SpacetimePt4) (V : Set SpacetimePt4),
      e ∈ dev.atlas.charts ∧
      IsOpen V ∧ w ∈ V ∧ V ⊆ Cyl ∧
      MapsTo Ψ V e.source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (e ∘ Ψ) V ∧
      (∀ y ∈ V, g_loc y = pullbackSym2Field4 (dev.gChart e) (e ∘ Ψ) y) ∧
      (∀ y ∈ V,
        dotProduct (fun μ => pderivE4 0 (fun q => e (Ψ q) μ) y)
          ((dev.gChart e (e (Ψ y))).mulVec (dev.timeVec e (e (Ψ y)))) < 0)

lemma LocalBoundaryCylExt4.isOpen_Cyl
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {z₀ : SpacetimePt4} (E : LocalBoundaryCylExt4 S z₀) :
    IsOpen E.Cyl := by
  rw [E.hCyl_def]
  exact isOpen_syncCyl4 _ _ _ _

lemma LocalBoundaryCylExt4.mem_center
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {z₀ : SpacetimePt4} (hu : S.u_slice ≤ z₀ 0) (E : LocalBoundaryCylExt4 S z₀) :
    z₀ ∈ E.Cyl := by
  rw [E.hCyl_def]
  refine ⟨by linarith [S.hu_base_lt_slice, hu], E.hu_top_gt, Metric.mem_ball_self E.hr_x_pos⟩

/-- Continuity, arbitrary-chart pullback representation, and 1D vertical geodesic ODE in every
atlas chart for any `LocalBoundaryCylExt4`. -/
lemma LocalBoundaryCylExt4.continuousAt_and_vertical_geodesic
    {M : Type*} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {z₀ : SpacetimePt4} (E : LocalBoundaryCylExt4 S z₀) :
    ContinuousOn E.Ψ E.Cyl ∧
    (∀ {z : SpacetimePt4}, z ∈ E.Cyl →
      ∀ e ∈ dev.atlas.charts, E.Ψ z ∈ e.source →
        ∃ V : Set SpacetimePt4,
          IsOpen V ∧ z ∈ V ∧ V ⊆ E.Cyl ∧
          MapsTo E.Ψ V e.source ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (e ∘ E.Ψ) V ∧
          (∀ w ∈ V, E.g_loc w = pullbackSym2Field4 (dev.gChart e) (e ∘ E.Ψ) w) ∧
          (∀ w ∈ V, IsUnit (jacMatrix4 (e ∘ E.Ψ) w).det)) ∧
    (∀ {u : ℝ} {x : Vec3}, mkSpacetimePt4 u x ∈ E.Cyl →
      ∀ e ∈ dev.atlas.charts, E.Ψ (mkSpacetimePt4 u x) ∈ e.source →
        ∃ δ > 0,
          (∀ r ∈ Ioo (u - δ) (u + δ), E.Ψ (mkSpacetimePt4 r x) ∈ e.source) ∧
          ContDiffOn ℝ 2 (fun r => e (E.Ψ (mkSpacetimePt4 r x))) (Ioo (u - δ) (u + δ)) ∧
          ∀ r ∈ Ioo (u - δ) (u + δ), ∀ ρ : Fin 4,
            deriv (deriv (fun τ => e (E.Ψ (mkSpacetimePt4 τ x)) ρ)) r +
              ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 (dev.gChart e) (e (E.Ψ (mkSpacetimePt4 r x))) ρ α β *
                  deriv (fun τ => e (E.Ψ (mkSpacetimePt4 τ x)) α) r *
                  deriv (fun τ => e (E.Ψ (mkSpacetimePt4 τ x)) β) r = 0) := by
  have hCyl_open : IsOpen E.Cyl := E.isOpen_Cyl
  have hpt : ∀ {z : SpacetimePt4}, z ∈ E.Cyl →
      ContinuousAt E.Ψ z ∧
      ∀ e ∈ dev.atlas.charts, E.Ψ z ∈ e.source →
        ∃ V : Set SpacetimePt4,
          IsOpen V ∧ z ∈ V ∧ V ⊆ E.Cyl ∧
          MapsTo E.Ψ V e.source ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (e ∘ E.Ψ) V ∧
          (∀ w ∈ V, E.g_loc w = pullbackSym2Field4 (dev.gChart e) (e ∘ E.Ψ) w) ∧
          (∀ w ∈ V, IsUnit (jacMatrix4 (e ∘ E.Ψ) w).det) := by
    intro z hz
    obtain ⟨e₁, V₁, he₁, hV₁_open, hz_V₁, hV₁_sub, hmaps₁, hcd₁, hiso₁, _⟩ :=
      E.hchart_iso z hz
    have hcont_z : ContinuousAt E.Ψ z := by
      have hce : ContinuousAt (e₁ ∘ E.Ψ) z :=
        (hcd₁.continuousOn).continuousAt (hV₁_open.mem_nhds hz_V₁)
      have hcs : ContinuousAt e₁.symm ((e₁ ∘ E.Ψ) z) :=
        e₁.continuousOn_symm.continuousAt (e₁.open_target.mem_nhds (e₁.map_source (hmaps₁ hz_V₁)))
      have hev : (fun w => e₁.symm ((e₁ ∘ E.Ψ) w)) =ᶠ[nhds z] E.Ψ := by
        filter_upwards [hV₁_open.mem_nhds hz_V₁] with w hw using e₁.left_inv (hmaps₁ hw)
      have ht : Tendsto (fun w => e₁.symm ((e₁ ∘ E.Ψ) w)) (nhds z) (nhds (e₁.symm ((e₁ ∘ E.Ψ) z))) :=
        hcs.tendsto.comp hce.tendsto
      rw [show e₁.symm ((e₁ ∘ E.Ψ) z) = E.Ψ z from e₁.left_inv (hmaps₁ hz_V₁)] at ht
      exact ht.congr' hev
    refine ⟨hcont_z, fun e₂ he₂ hψz₂ => ?_⟩
    let Ω₁₂ : Set SpacetimePt4 := e₁.symm ⁻¹' e₂.source ∩ e₁.target
    have hΩ₁₂_open : IsOpen Ω₁₂ := by
      dsimp only [Ω₁₂]; rw [Set.inter_comm]
      exact e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
    let V : Set SpacetimePt4 := V₁ ∩ (e₁ ∘ E.Ψ) ⁻¹' Ω₁₂
    have hV_open : IsOpen V :=
      hcd₁.continuousOn.isOpen_inter_preimage hV₁_open hΩ₁₂_open
    have hz_V : z ∈ V := by
      refine ⟨hz_V₁, ⟨?_, e₁.map_source (hmaps₁ hz_V₁)⟩⟩
      change e₁.symm (e₁ (E.Ψ z)) ∈ e₂.source
      rw [e₁.left_inv (hmaps₁ hz_V₁)]; exact hψz₂
    have hV_sub : V ⊆ E.Cyl := Subset.trans Set.inter_subset_left hV₁_sub
    have hmaps₂ : MapsTo E.Ψ V e₂.source := by
      intro w hw
      have h1 : e₁.symm (e₁ (E.Ψ w)) ∈ e₂.source := hw.2.1
      rwa [e₁.left_inv (hmaps₁ hw.1)] at h1
    have hcomp_eq : ∀ w ∈ V, (e₂ ∘ E.Ψ) w = (e₂ ∘ e₁.symm) ((e₁ ∘ E.Ψ) w) := fun w hw => by
      dsimp only [Function.comp_apply]; rw [e₁.left_inv (hmaps₁ hw.1)]
    have hcd₂ : ContDiffOn ℝ (⊤ : ℕ∞) (e₂ ∘ E.Ψ) V :=
      ((dev.atlas.contDiff_transition e₁ he₁ e₂ he₂).comp (hcd₁.mono Set.inter_subset_left)
        (fun _ hw => hw.2)).congr hcomp_eq
    have hiso₂ : ∀ w ∈ V, E.g_loc w = pullbackSym2Field4 (dev.gChart e₂) (e₂ ∘ E.Ψ) w := by
      intro w hw
      have hev : (e₂ ∘ E.Ψ) =ᶠ[nhds w] ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ E.Ψ)) := by
        filter_upwards [hV_open.mem_nhds hw] with y hy using hcomp_eq y hy
      have hd_f₁ : DifferentiableAt ℝ (e₁ ∘ E.Ψ) w :=
        (hcd₁.contDiffAt (hV₁_open.mem_nhds hw.1)).differentiableAt (by simp)
      have hd_tr : DifferentiableAt ℝ (e₂ ∘ e₁.symm) ((e₁ ∘ E.Ψ) w) :=
        ((dev.atlas.contDiff_transition e₁ he₁ e₂ he₂).contDiffAt
          (hΩ₁₂_open.mem_nhds hw.2)).differentiableAt (by simp)
      have hJ_eq : jacMatrix4 (e₂ ∘ E.Ψ) w = jacMatrix4 ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ E.Ψ)) w := by
        ext μ α
        exact pderivE4_eq_of_eventuallyEq α
          (hev.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)
      have hpb_congr : pullbackSym2Field4 (dev.gChart e₂) (e₂ ∘ E.Ψ) w =
          pullbackSym2Field4 (dev.gChart e₂) ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ E.Ψ)) w := by
        rw [pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul,
          hJ_eq, show (e₂ ∘ E.Ψ) w = ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ E.Ψ)) w from hcomp_eq w hw]
      rw [hpb_congr, ← pullbackSym2Field4_comp (dev.gChart e₂) hd_tr hd_f₁, hiso₁ w hw.1]
      have hg_tr : dev.gChart e₁ ((e₁ ∘ E.Ψ) w) =
          pullbackSym2Field4 (dev.gChart e₂) (e₂ ∘ e₁.symm) ((e₁ ∘ E.Ψ) w) := by
        ext α β
        rw [dev.transform_g e₁ he₁ e₂ he₂ ((e₁ ∘ E.Ψ) w) hw.2 α β]
        rfl
      rw [pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul, hg_tr]
    have hunit₂ : ∀ w ∈ V, IsUnit (jacMatrix4 (e₂ ∘ E.Ψ) w).det := by
      intro w hw
      rw [isUnit_iff_ne_zero]
      intro hdet0
      have hg_det := congrArg Matrix.det (hiso₂ w hw)
      rw [pullbackSym2Field4_eq_matrix_mul, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, hdet0, zero_mul, zero_mul] at hg_det
      exact (E.hg_vac.lorentzian.det_neg w (hV_sub hw)).ne hg_det
    exact ⟨V, hV_open, hz_V, hV_sub, hmaps₂, hcd₂, hiso₂, hunit₂⟩
  refine ⟨fun z hz => (hpt hz).1.continuousWithinAt, fun hz => (hpt hz).2, ?_⟩
  intro u x hz e he hψz
  obtain ⟨V, hV_open, hz_V, hV_sub, hmaps, hcd, hiso, hunit⟩ := (hpt hz).2 e he hψz
  obtain ⟨δ, hδ_pos, hball_V⟩ := Metric.isOpen_iff.mp hV_open (mkSpacetimePt4 u x) hz_V
  have hline_V : ∀ r ∈ Ioo (u - δ) (u + δ), mkSpacetimePt4 r x ∈ V := by
    intro r hr
    apply hball_V
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖mkSpacetimePt4 r x - mkSpacetimePt4 u x‖ = |r - u| := by
      have hsq : ‖mkSpacetimePt4 r x - mkSpacetimePt4 u x‖ ^ 2 = (r - u) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have h0 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 0 = r - u := rfl
        have h1 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 1 = 0 := by change x 0 - x 0 = 0; ring
        have h2 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 2 = 0 := by change x 1 - x 1 = 0; ring
        have h3 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 3 = 0 := by change x 2 - x 2 = 0; ring
        rw [h0, h1, h2, h3]; simp [Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (hsq.trans (sq_abs _).symm)
    rw [hnorm, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hline_cd : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => mkSpacetimePt4 r x) := by
    have heq : (fun r : ℝ => mkSpacetimePt4 r x) =
        fun r => mkSpacetimePt4 0 x + r • basisE4 0 := by
      funext r; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
    rw [heq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_deriv : ∀ (y : Vec3) (r : ℝ),
      HasDerivAt (fun τ : ℝ => mkSpacetimePt4 τ y) (basisE4 0) r := by
    intro y r
    have heq : (fun τ : ℝ => mkSpacetimePt4 τ y) =
        fun τ => mkSpacetimePt4 0 y + τ • basisE4 0 := by
      funext τ; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
    rw [heq]
    simpa using ((hasDerivAt_id r).smul_const (basisE4 0)).const_add (mkSpacetimePt4 0 y)
  refine ⟨δ, hδ_pos, fun r hr => hmaps (hline_V r hr),
    (hcd.comp hline_cd.contDiffOn fun r hr => hline_V r hr).of_le (by simp), fun r hr ρ => ?_⟩
  let z_r := mkSpacetimePt4 r x
  have hzr_V : z_r ∈ V := hline_V r hr
  have hzr_Cyl : z_r ∈ E.Cyl := hV_sub hzr_V
  let F : SpacetimePt4 → SpacetimePt4 := e ∘ E.Ψ
  have hF_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F w μ) V :=
    fun μ => (coordCLM4 μ).contDiff.comp_contDiffOn hcd
  have hv_eq : ∀ w ∈ V, ∀ α : Fin 4,
      HasDerivAt (fun τ : ℝ => F (mkSpacetimePt4 τ (spatialPart4 w)) α)
        (pderivE4 0 (fun q => F q α) w) (w 0) := by
    intro w hw α
    have hw_eta : mkSpacetimePt4 (w 0) (spatialPart4 w) = w := mkSpacetimePt4_eta w
    have hd : DifferentiableAt ℝ (fun q => F q α) (mkSpacetimePt4 (w 0) (spatialPart4 w)) := by
      rw [hw_eta]
      exact ((hF_cd α).contDiffAt (hV_open.mem_nhds hw)).differentiableAt (by simp)
    have hc := hd.hasFDerivAt.comp_hasDerivAt (w 0) (hline_deriv (spatialPart4 w) (w 0))
    rwa [hw_eta] at hc
  have hv_val : ∀ α : Fin 4,
      deriv (fun τ => e (E.Ψ (mkSpacetimePt4 τ x)) α) r = pderivE4 0 (fun p => F p α) z_r := by
    intro α
    have hd := hv_eq z_r hzr_V α
    rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero] at hd
    exact hd.deriv
  have hd2 : deriv (deriv (fun τ => e (E.Ψ (mkSpacetimePt4 τ x)) ρ)) r =
      pderivE4 0 (fun w => pderivE4 0 (fun p => F p ρ) w) z_r := by
    have hev_d1 : deriv (fun τ => e (E.Ψ (mkSpacetimePt4 τ x)) ρ) =ᶠ[nhds r]
        fun τ => pderivE4 0 (fun p => F p ρ) (mkSpacetimePt4 τ x) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with τ hτ
      have hw := hline_V τ hτ
      have hd := hv_eq (mkSpacetimePt4 τ x) hw ρ
      rw [spatialPart4_mkSpacetimePt4, mkSpacetimePt4_zero] at hd
      exact hd.deriv
    rw [hev_d1.deriv_eq]
    have hd_outer : DifferentiableAt ℝ (fun w => pderivE4 0 (fun p => F p ρ) w) z_r := by
      have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pderivE4 0 (fun p => F p ρ) w) V :=
        ((ContinuousLinearMap.apply ℝ ℝ (basisE4 0)).contDiff.comp_contDiffOn
          ((hF_cd ρ).fderivWithin hV_open.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp))).congr
          fun w hw => by
            dsimp only [pderivE4, Function.comp_apply]
            rw [fderivWithin_of_isOpen hV_open hw]
            rfl
      exact (hcd1.contDiffAt (hV_open.mem_nhds hzr_V)).differentiableAt (by simp)
    exact (hd_outer.hasFDerivAt.comp_hasDerivAt r (hline_deriv x r)).deriv
  rw [hd2]
  have hmaps_t : MapsTo F V e.target := fun w hw => e.map_source (hmaps hw)
  have hchr_pb := christoffel4_pullback_eq e.open_target hV_open
    (fun α β => (dev.smooth_g e he α β).of_le (by simp))
    (dev.vacuum_g e he).lorentzian
    (fun μ => (hF_cd μ).of_le (by simp)) hmaps_t hunit hzr_V
  have hchr_sync0 : ∀ c : Fin 4,
      christoffel4 (pullbackSym2Field4 (dev.gChart e) F) z_r c 0 0 = 0 := by
    intro c
    have hev_entry : ∀ α β : Fin 4,
        (fun w => pullbackSym2Field4 (dev.gChart e) F w α β) =ᶠ[nhds z_r]
          fun w => E.g_loc w α β := by
      intro α β
      filter_upwards [hV_open.mem_nhds hzr_V] with w hw
      exact congrFun (congrFun (hiso w hw).symm α) β
    have hchr_eq : christoffel4 (pullbackSym2Field4 (dev.gChart e) F) z_r c 0 0 =
        christoffel4 E.g_loc z_r c 0 0 := by
      unfold christoffel4
      rw [(hiso z_r hzr_V).symm]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderivE4_eq_of_eventuallyEq 0 (hev_entry 0 σ),
        pderivE4_eq_of_eventuallyEq σ (hev_entry 0 0)]
    rw [hchr_eq]
    unfold christoffel4
    have h00_ev : (fun w => E.g_loc w 0 0) =ᶠ[nhds z_r] fun _ => (-1 : ℝ) := by
      filter_upwards [hCyl_open.mem_nhds hzr_Cyl] with w hw
      exact (E.hg_sync w hw).1
    have h0σ_ev : ∀ σ : Fin 4, pderivE4 0 (fun w => E.g_loc w 0 σ) z_r = 0 := by
      intro σ
      by_cases hσ0 : σ = 0
      · subst hσ0; rw [pderivE4_eq_of_eventuallyEq 0 h00_ev]; simp [pderivE4]
      · have hpos : 0 < σ.val := Nat.pos_of_ne_zero fun h => hσ0 (Fin.ext h)
        let i : Fin 3 := ⟨σ.val - 1, by omega⟩
        have hσi : σ = spatialIdx4 i := by ext; dsimp [i, spatialIdx4]; omega
        rw [hσi]
        have hev_i : (fun w => E.g_loc w 0 (spatialIdx4 i)) =ᶠ[nhds z_r] fun _ => (0 : ℝ) := by
          filter_upwards [hCyl_open.mem_nhds hzr_Cyl] with w hw
          exact ((E.hg_sync w hw).2 i).1
        rw [pderivE4_eq_of_eventuallyEq 0 hev_i]; simp [pderivE4]
    have hpd00 : ∀ σ : Fin 4, pderivE4 σ (fun w => E.g_loc w 0 0) z_r = 0 := by
      intro σ; rw [pderivE4_eq_of_eventuallyEq σ h00_ev]; simp [pderivE4]
    simp_rw [h0σ_ev, hpd00]; simp
  let A_vec : Fin 4 → ℝ := fun ρ' =>
    pderivE4 0 (fun y => jacMatrix4 F y ρ' 0) z_r +
      ∑ lam : Fin 4, ∑ μ : Fin 4,
        christoffel4 (dev.gChart e) (F z_r) ρ' lam μ *
          jacMatrix4 F z_r lam 0 * jacMatrix4 F z_r μ 0
  have hJinv_A : (jacMatrix4 F z_r)⁻¹.mulVec A_vec = 0 := by
    ext c
    have hc := hchr_pb c 0 0
    rw [hchr_sync0 c] at hc
    simpa [Matrix.mulVec, dotProduct, A_vec] using hc.symm
  have hA_zero : A_vec = 0 := by
    have hJJinv : jacMatrix4 F z_r * (jacMatrix4 F z_r)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (hunit z_r hzr_V)
    calc A_vec = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec A_vec := (Matrix.one_mulVec A_vec).symm
      _ = (jacMatrix4 F z_r * (jacMatrix4 F z_r)⁻¹).mulVec A_vec := by rw [hJJinv]
      _ = (jacMatrix4 F z_r).mulVec ((jacMatrix4 F z_r)⁻¹.mulVec A_vec) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hJinv_A, Matrix.mulVec_zero]
  have hρ := congrFun hA_zero ρ
  dsimp only [A_vec, jacMatrix4] at hρ
  simp_rw [Matrix.of_apply] at hρ
  simp_rw [hv_val]
  exact hρ

/-- **Overlap Uniqueness of `LocalBoundaryCylExt4` (`LocalBoundaryCylExt4.eq_on_inter`)**:
Any two `LocalBoundaryCylExt4` cylinders `(E₁.Cyl, E₁.Ψ, E₁.g_loc)` and `(E₂.Cyl, E₂.Ψ, E₂.g_loc)`
agree identically in both map and metric on `E₁.Cyl ∩ E₂.Cyl`. -/
lemma LocalBoundaryCylExt4.eq_on_inter
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    {S : ThickenedSyncPatchData4 dev R Λ Φ W A D T}
    {z₁ z₂ : SpacetimePt4}
    (E₁ : LocalBoundaryCylExt4 S z₁) (E₂ : LocalBoundaryCylExt4 S z₂) :
    ∀ w ∈ E₁.Cyl ∩ E₂.Cyl, E₁.Ψ w = E₂.Ψ w ∧ E₁.g_loc w = E₂.g_loc w := by
  obtain ⟨hcont₁, hchart₁, hgeo₁⟩ := E₁.continuousAt_and_vertical_geodesic
  obtain ⟨hcont₂, hchart₂, hgeo₂⟩ := E₂.continuousAt_and_vertical_geodesic
  have hΨ_eq : ∀ w ∈ E₁.Cyl ∩ E₂.Cyl, E₁.Ψ w = E₂.Ψ w := by
    intro w ⟨hw₁, hw₂⟩
    by_cases hlow : w 0 ≤ S.u_slice / 2
    · rw [(E₁.heq_low w hw₁ hlow).1, (E₂.heq_low w hw₂ hlow).1]
    · push Not at hlow
      let a_lo : ℝ := S.u_slice
      let b_hi : ℝ := w 0
      have hab : a_lo < b_hi := by dsimp only [a_lo, b_hi]; linarith [S.hu_slice_neg, hlow]
      let x := spatialPart4 w
      have hseg_in : ∀ r ∈ Icc a_lo b_hi,
          mkSpacetimePt4 r x ∈ E₁.Cyl ∧ mkSpacetimePt4 r x ∈ E₂.Cyl := by
        intro r hr
        have hw₁' := hw₁; rw [E₁.hCyl_def] at hw₁'
        have hw₂' := hw₂; rw [E₂.hCyl_def] at hw₂'
        refine ⟨?_, ?_⟩
        · rw [E₁.hCyl_def]
          refine ⟨?_, ?_, ?_⟩
          · rw [mkSpacetimePt4_zero]; linarith [S.hu_base_lt_slice, hr.1]
          · rw [mkSpacetimePt4_zero]; exact lt_of_le_of_lt hr.2 hw₁'.2.1
          · rw [spatialPart4_mkSpacetimePt4]; exact hw₁'.2.2
        · rw [E₂.hCyl_def]
          refine ⟨?_, ?_, ?_⟩
          · rw [mkSpacetimePt4_zero]; linarith [S.hu_base_lt_slice, hr.1]
          · rw [mkSpacetimePt4_zero]; exact lt_of_le_of_lt hr.2 hw₂'.2.1
          · rw [spatialPart4_mkSpacetimePt4]; exact hw₂'.2.2
      have hline_cont : Continuous (fun r : ℝ => mkSpacetimePt4 r x) := by
        have heq : (fun r : ℝ => mkSpacetimePt4 r x) =
            fun r => mkSpacetimePt4 0 x + r • basisE4 0 := by
          funext r; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
        rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
      have hc1 : ContinuousOn (fun r => E₁.Ψ (mkSpacetimePt4 r x)) (Icc a_lo b_hi) :=
        hcont₁.comp hline_cont.continuousOn fun r hr => (hseg_in r hr).1
      have hc2 : ContinuousOn (fun r => E₂.Ψ (mkSpacetimePt4 r x)) (Icc a_lo b_hi) :=
        hcont₂.comp hline_cont.continuousOn fun r hr => (hseg_in r hr).2
      let ε₀ : ℝ := -(S.u_slice / 2)
      have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; linarith [S.hu_slice_neg]
      have hinit : ∀ r ∈ Icc a_lo (min b_hi (a_lo + ε₀)),
          E₁.Ψ (mkSpacetimePt4 r x) = E₂.Ψ (mkSpacetimePt4 r x) := by
        intro r hr
        have hr_ab : r ∈ Icc a_lo b_hi := ⟨hr.1, le_trans hr.2 (min_le_left _ _)⟩
        have hr_le : (mkSpacetimePt4 r x) 0 ≤ S.u_slice / 2 := by
          rw [mkSpacetimePt4_zero]
          have h2 : r ≤ a_lo + ε₀ := le_trans hr.2 (min_le_right _ _)
          dsimp only [a_lo, ε₀] at h2; linarith
        rw [(E₁.heq_low _ (hseg_in r hr_ab).1 hr_le).1,
          (E₂.heq_low _ (hseg_in r hr_ab).2 hr_le).1]
      have hall := geodesic_unique_on_Icc_in_M dev hab hc1 hc2
        (fun u hu e he hsrc => hgeo₁ (hseg_in u hu).1 e he hsrc)
        (fun u hu e he hsrc => hgeo₂ (hseg_in u hu).2 e he hsrc)
        hε₀_pos hinit
      have hend := hall b_hi ⟨hab.le, le_rfl⟩
      dsimp only [b_hi, x] at hend
      rwa [mkSpacetimePt4_eta w] at hend
  intro w hw
  have hw_eq : E₁.Ψ w = E₂.Ψ w := hΨ_eq w hw
  refine ⟨hw_eq, ?_⟩
  obtain ⟨e, he, hψw_e⟩ := dev.atlas.covers (E₁.Ψ w)
  obtain ⟨V₁, hV₁_open, hw_V₁, hV₁_sub, _, _, hiso₁, _⟩ := hchart₁ hw.1 e he hψw_e
  obtain ⟨V₂, hV₂_open, hw_V₂, hV₂_sub, _, _, hiso₂, _⟩ := hchart₂ hw.2 e he (hw_eq ▸ hψw_e)
  rw [hiso₁ w hw_V₁, hiso₂ w hw_V₂, pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul]
  have hev : (e ∘ E₁.Ψ) =ᶠ[nhds w] (e ∘ E₂.Ψ) := by
    filter_upwards [(hV₁_open.inter hV₂_open).mem_nhds ⟨hw_V₁, hw_V₂⟩] with y hy
    dsimp only [Function.comp_apply]
    rw [hΨ_eq y ⟨hV₁_sub hy.1, hV₂_sub hy.2⟩]
  have hJ : jacMatrix4 (e ∘ E₁.Ψ) w = jacMatrix4 (e ∘ E₂.Ψ) w := by
    ext μ α
    exact pderivE4_eq_of_eventuallyEq α (hev.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)
  rw [hJ]
  dsimp only [Function.comp_apply]
  rw [hw_eq]

/-- **Vertical Geodesic Ray Limit at a Boundary Point of `maxSyncDomain4 S`
(`boundary_vertical_ray_limit`)**:
If `p ∈ S.P \ maxSyncDomain4 S` is a paired boundary limit (`z_seq n ∈ maxSyncDomain4 S`,
`z_seq n → p`, `maxSyncMap4 S (z_seq n) → p'`) and `z₀ ∈ S.truncSyncPast4 p \ maxSyncDomain4 S`,
then `S.u_slice / 2 < z₀ 0`, every `(u, spatialPart4 z₀)` with `u ∈ Ioo S.u_base (z₀ 0)` lies in
`maxSyncDomain4 S`, and as `u ↑ z₀ 0` the vertical geodesic `u ↦ maxSyncMap4 S (u, spatialPart4 z₀)`
converges to a point `m₀ ∈ M` with future-timelike chart velocity `v_lim`. -/
lemma boundary_vertical_ray_limit
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    {p : SpacetimePt4} (hp_P : p ∈ S.P) (hp_not_max : p ∉ maxSyncDomain4 S)
    {p' : M} {z_seq : ℕ → SpacetimePt4}
    (hz_max : ∀ n, z_seq n ∈ maxSyncDomain4 S)
    (hz_tend : Tendsto z_seq atTop (nhds p))
    (hψ_tend : Tendsto (fun n => maxSyncMap4 S (z_seq n)) atTop (nhds p'))
    {z₀ : SpacetimePt4} (hz₀ : z₀ ∈ S.truncSyncPast4 p)
    (hz₀_not_max : z₀ ∉ maxSyncDomain4 S) :
    S.u_slice / 2 < z₀ 0 ∧
    (∀ u ∈ Ioo S.u_base (z₀ 0), mkSpacetimePt4 u (spatialPart4 z₀) ∈ maxSyncDomain4 S) ∧
    ∃ (m₀ : M) (e₀ : OpenPartialHomeomorph M SpacetimePt4) (v_lim : Fin 4 → ℝ),
      e₀ ∈ dev.atlas.charts ∧
      m₀ ∈ e₀.source ∧
      Tendsto (fun u => maxSyncMap4 S (mkSpacetimePt4 u (spatialPart4 z₀)))
        (nhdsWithin (z₀ 0) (Iio (z₀ 0))) (nhds m₀) ∧
      Tendsto (fun u => e₀ (maxSyncMap4 S (mkSpacetimePt4 u (spatialPart4 z₀))))
        (nhdsWithin (z₀ 0) (Iio (z₀ 0))) (nhds (e₀ m₀)) ∧
      Tendsto
        (fun u => fun μ : Fin 4 =>
          deriv (fun τ => e₀ (maxSyncMap4 S (mkSpacetimePt4 τ (spatialPart4 z₀))) μ) u)
        (nhdsWithin (z₀ 0) (Iio (z₀ 0))) (nhds v_lim) ∧
      dotProduct v_lim ((dev.gChart e₀ (e₀ m₀)).mulVec (dev.timeVec e₀ (e₀ m₀))) < 0 := by
  have hmax : SyncPastLocalIsometry4 S (maxSyncDomain4 S) (maxSyncMap4 S) :=
    (syncPastLocalIsometry4_max hR hΛ S).1
  have hz₀_P : z₀ ∈ S.P := S.htruncPast_sub_P p hp_P hz₀
  have huz₀_gt : S.u_slice / 2 < z₀ 0 := by
    by_contra hle
    exact hz₀_not_max (hmax.hP_old_sub (S.hlow_in_P_old z₀ hz₀_P (not_lt.mp hle)))
  have hp_u_gt : S.u_slice / 2 < p 0 := by
    by_contra hle
    exact hp_not_max (hmax.hP_old_sub (S.hlow_in_P_old p hp_P (not_lt.mp hle)))
  have hp_u_ge : S.u_slice ≤ p 0 := by linarith [S.hu_slice_neg, hp_u_gt]
  let x₀ := spatialPart4 z₀
  have hsync_P : ∀ z ∈ S.P, T.g_sync z 0 0 = -1 ∧
      ∀ i : Fin 3, T.g_sync z 0 (spatialIdx4 i) = 0 ∧ T.g_sync z (spatialIdx4 i) 0 = 0 :=
    fun z hz => T.hg_sync_sync z (S.hP_sub_sync hz)
  have hsym_P : ∀ z ∈ S.P, (T.g_sync z).IsSymm :=
    fun z hz => T.hg_sync_vac.lorentzian.symm z (S.hP_sub_sync hz)
  have hnear_P : ∀ z ∈ S.P, matL1Norm4 (T.g_sync z - etaMat4) ≤ 1 / 100 :=
    fun z hz => T.hg_sync_near_mink z (S.hP_sub_sync hz)
  have hcont_P : ∀ i j : Fin 3, ContinuousOn (fun z => admSpatialBlock4 T.g_sync z i j) S.P :=
    fun i j => (T.hg_sync_cd (spatialIdx4 i) (spatialIdx4 j)).continuousOn.mono S.hP_sub_sync
  -- Helper lifting any `IsSyncFutureCausalSeg4 T.g_sync S.P a b σ` ending in `maxSyncDomain4 S`
  -- into `maxSyncDomain4 S`:
  have hseg_in_max : ∀ {a b : ℝ} {σ : ℝ → SpacetimePt4},
      IsSyncFutureCausalSeg4 T.g_sync S.P a b σ →
      σ b ∈ maxSyncDomain4 S →
      ∀ s ∈ Icc a b, σ s ∈ maxSyncDomain4 S := by
    intro a b σ hσ hσb s hs
    have hσ_sub := hσ.restrict hs.1 hs.2 le_rfl
    obtain ⟨γ, hγ, hγ_lo, hγ_hi, _, _⟩ :=
      exists_syncTimeCausalCurve4_of_futureCausalSeg hsync_P hsym_P hnear_P hcont_P hσ_sub
    have hu_gt_base : S.u_base < (σ s) 0 := by
      have hs_P : σ s ∈ S.P := hσ.maps_to s hs
      rw [S.hP_def] at hs_P
      exact hs_P.1
    have hb_end : mkSpacetimePt4 ((σ b) 0) (γ ((σ b) 0)) ∈ maxSyncDomain4 S := by
      rw [hγ_hi, mkSpacetimePt4_eta]; exact hσb
    have hmem := hmax.hpast_closed hu_gt_base hγ.le_u hγ hb_end ((σ s) 0) ⟨le_rfl, hγ.le_u⟩
    rwa [hγ_lo, mkSpacetimePt4_eta] at hmem
  -- Every `(u, x₀)` with `u ∈ Ioo S.u_base (z₀ 0)` lies in `maxSyncDomain4 S`:
  have hvert_in_max : ∀ u ∈ Ioo S.u_base (z₀ 0), mkSpacetimePt4 u x₀ ∈ maxSyncDomain4 S := by
    intro u hu
    obtain ⟨_, δ_near, hδ_pos, _, hpush⟩ :=
      S.hsync_pushup p hp_P hp_u_ge z₀ hz₀ (z₀ 0 - u) (sub_pos.mpr hu.2)
        (by rw [sub_sub_cancel]; exact hu.1)
    obtain ⟨N, hN⟩ := (hz_tend.eventually (Metric.ball_mem_nhds p hδ_pos)).exists
    obtain ⟨a_seg, b_seg, σ, hab_seg, hσ_P, hσ_a, hσ_b⟩ := hpush (z_seq N) hN
    have ha_mem := hseg_in_max hσ_P (hσ_b.symm ▸ hz_max N) a_seg ⟨le_rfl, hab_seg.le⟩
    rw [hσ_a, sub_sub_cancel] at ha_mem
    exact ha_mem
  -- Uniform `auxLength` bound and compact ambient hull along `σ₀ u = maxSyncMap4 S (u, x₀)`:
  obtain ⟨q', V_p', hVp'_open, hp'_V, hcone_q'⟩ := exists_local_future_cone_point dev p'
  obtain ⟨aux⟩ := exists_auxExhaustionData4 dev
  obtain ⟨B_len, K_amb, _, hK_amb, _, hunif⟩ :=
    aux.exists_uniform_auxLength_and_compact_hull_from_slice q'
  let σ₀ : ℝ → M := fun u => maxSyncMap4 S (mkSpacetimePt4 u x₀)
  have hu_sl_lt : S.u_slice < z₀ 0 := by linarith [S.hu_slice_neg, huz₀_gt]
  -- `σ₀ S.u_slice ∈ inCausalFutureOfSet4 dev dev.cauchySlice`:
  have hstart_J : inCausalFutureOfSet4 dev dev.cauchySlice (σ₀ S.u_slice) := by
    let w_sl := mkSpacetimePt4 S.u_slice x₀
    have hw_sl_P : w_sl ∈ S.P :=
      S.hvert_down_P z₀ hz₀_P S.u_slice ⟨S.hu_base_lt_slice, hu_sl_lt.le⟩
    have hw_sl_old : w_sl ∈ S.P_old :=
      S.hlow_in_P_old w_sl hw_sl_P (by rw [mkSpacetimePt4_zero]; linarith [S.hu_slice_neg])
    have hψ_eq : σ₀ S.u_slice = Φ (D.tipToConeMap w_sl) := hmax.heq_old w_sl hw_sl_old
    rw [hψ_eq]
    have hq_A : D.tipToConeMap w_sl ∈ fullOpenCone4 A.a :=
      D.htipToCone_maps (S.hP_old_sub_tip hw_sl_old)
    have hq_sh : D.tipToConeMap w_sl ∈ shrinkingCone4 R :=
      ⟨le_trans (neg_le_neg A.ha_le_R) hq_A.1.le, hq_A.2.1, hq_A.2.2.le⟩
    exact (forall_shrinkingCone_inCausalFuture_and_reaches_from_base dev hR W).2 _ hq_sh
  -- Vertical segments of `σ₀` on `[S.u_slice, u]` are `IsFutureCausalSegmentAtlas4`:
  have hσ₀_seg : ∀ u ∈ Ico S.u_slice (z₀ 0),
      IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec S.u_slice u σ₀ := by
    intro u hu
    have hγ_const : IsSyncTimeCausalCurve4 T.g_sync S.P S.u_slice u (fun _ => x₀) := by
      refine ⟨hu.1, fun r hr => S.hvert_down_P z₀ hz₀_P r
          ⟨lt_of_lt_of_le S.hu_base_lt_slice hr.1, le_trans hr.2 hu.2.le⟩,
        (LipschitzWith.const' x₀).lipschitzOnWith, ?_⟩
      refine Eventually.of_forall fun r _ => ?_
      have hd0 : (fun i : Fin 3 => deriv (fun _ : ℝ => x₀ i) r) = 0 := by ext i; simp
      dsimp only
      rw [hd0, Matrix.mulVec_zero, dotProduct_zero]; norm_num
    have hseg_P := isSyncFutureCausalSeg4_of_timeCausal hsync_P hγ_const
    have hseg_max : IsSyncFutureCausalSeg4 T.g_sync (maxSyncDomain4 S) S.u_slice u
        (fun r => mkSpacetimePt4 r x₀) :=
      { le_ab := hseg_P.le_ab
        maps_to := fun r hr => hvert_in_max r
          ⟨lt_of_lt_of_le S.hu_base_lt_slice hr.1, lt_of_le_of_lt hr.2 hu.2⟩
        lipschitz := hseg_P.lipschitz
        ae_causal := hseg_P.ae_causal }
    exact hmax.map_syncFutureCausalSeg hseg_max
  -- Bound `aux.auxLength S.u_slice u σ₀ ≤ B_len` and `σ₀ u ∈ K_amb` via `S.hsync_pushup`:
  have hσ₀_K_and_len : ∀ u ∈ Ico S.u_slice (z₀ 0),
      σ₀ u ∈ K_amb ∧ aux.auxLength S.u_slice u σ₀ ≤ B_len := by
    intro u hu
    obtain ⟨_, δ_near, hδ_pos, _, hpush⟩ :=
      S.hsync_pushup p hp_P hp_u_ge z₀ hz₀ (z₀ 0 - u) (sub_pos.mpr hu.2)
        (by rw [sub_sub_cancel]; linarith [S.hu_base_lt_slice, hu.1])
    have hev_N : ∀ᶠ n in atTop,
        z_seq n ∈ Metric.ball p δ_near ∧ maxSyncMap4 S (z_seq n) ∈ V_p' :=
      (hz_tend.eventually (Metric.ball_mem_nhds p hδ_pos)).and
        (hψ_tend.eventually (hVp'_open.mem_nhds hp'_V))
    obtain ⟨N, hN_ball, hN_V⟩ := hev_N.exists
    obtain ⟨a_seg, b_seg, σ_p, hab_seg, hσp_P, hσp_a, hσp_b⟩ := hpush (z_seq N) hN_ball
    rw [sub_sub_cancel] at hσp_a
    have hσp_max : IsSyncFutureCausalSeg4 T.g_sync (maxSyncDomain4 S) a_seg b_seg σ_p :=
      { le_ab := hσp_P.le_ab
        maps_to := fun s hs => hseg_in_max hσp_P (hσp_b.symm ▸ hz_max N) s hs
        lipschitz := hσp_P.lipschitz
        ae_causal := hσp_P.ae_causal }
    have hseg_mid_raw := hmax.map_syncFutureCausalSeg hσp_max
    let t₁ : ℝ := u + (b_seg - a_seg)
    have hseg_mid := hseg_mid_raw.shift_start u
    obtain ⟨a_q, b_q, γ_q, hab_q, hγq_seg, hγq_a, hγq_b⟩ := hcone_q' _ hN_V
    let t₂ : ℝ := t₁ + (b_q - a_q)
    have hseg_top := hγq_seg.shift_start t₁
    have hjoin₁ : σ₀ u = (maxSyncMap4 S ∘ σ_p) (a_seg + (u - u)) := by
      simp only [Function.comp_apply, sub_self, add_zero, σ₀, hσp_a]; rfl
    have hcat₁ := (hσ₀_seg u hu).concat hseg_mid hjoin₁
    have hjoin₂ : (if t₁ ≤ u then σ₀ t₁ else (maxSyncMap4 S ∘ σ_p) (a_seg + (t₁ - u))) =
        γ_q (a_q + (t₁ - t₁)) := by
      have hnot : ¬ t₁ ≤ u := by dsimp only [t₁]; linarith [hab_seg]
      simp only [hnot, ↓reduceIte, Function.comp_apply, sub_self, add_zero]
      have hend1 : a_seg + (t₁ - u) = b_seg := by dsimp only [t₁]; ring
      rw [hend1, hσp_b, hγq_a]
    have hcat₂ := hcat₁.concat hseg_top hjoin₂
    have hut₁ : u < t₁ := by dsimp only [t₁]; linarith [hab_seg]
    have ht₁₂ : t₁ < t₂ := by dsimp only [t₂]; linarith [hab_q]
    have hstart_tot : inCausalFutureOfSet4 dev dev.cauchySlice
        ((fun s => if s ≤ t₁ then
            (if s ≤ u then σ₀ s else (maxSyncMap4 S ∘ σ_p) (a_seg + (s - u)))
          else γ_q (a_q + (s - t₁))) S.u_slice) := by
      have h1 : S.u_slice ≤ t₁ := le_trans hu.1 hut₁.le
      simp only [h1, hu.1, ↓reduceIte]
      exact hstart_J
    have hend_tot : (fun s => if s ≤ t₁ then
          (if s ≤ u then σ₀ s else (maxSyncMap4 S ∘ σ_p) (a_seg + (s - u)))
        else γ_q (a_q + (s - t₁))) t₂ = q' := by
      have hnot : ¬ t₂ ≤ t₁ := not_le.mpr ht₁₂
      simp only [hnot, ↓reduceIte]
      have hend2 : a_q + (t₂ - t₁) = b_q := by dsimp only [t₂]; ring
      rw [hend2, hγq_b]
    obtain ⟨hlen_tot, hK_tot⟩ := hunif hcat₂ hstart_tot hend_tot
    have hu_in_tot : σ₀ u ∈ K_amb := by
      have hm := hK_tot u ⟨hu.1, le_trans hut₁.le ht₁₂.le⟩
      have hut₁_le : u ≤ t₁ := hut₁.le
      change (if u ≤ t₁ then (if u ≤ u then σ₀ u else _) else _) ∈ K_amb at hm
      simp only [hut₁_le, le_rfl, ↓reduceIte] at hm
      exact hm
    have hsplit := aux.auxLength_add_adjacent hu.1 (le_trans hut₁.le ht₁₂.le) hcat₂
    have hcongr : aux.auxLength S.u_slice u
        (fun s => if s ≤ t₁ then
            (if s ≤ u then σ₀ s else (maxSyncMap4 S ∘ σ_p) (a_seg + (s - u)))
          else γ_q (a_q + (s - t₁))) = aux.auxLength S.u_slice u σ₀ := by
      refine aux.auxLength_congr_eqOn hu.1 fun s hs => ?_
      have hst₁ : s ≤ t₁ := le_trans hs.2 hut₁.le
      simp only [hst₁, hs.2, ↓reduceIte]
    have hrem_nn : 0 ≤ aux.auxLength u t₂
        (fun s => if s ≤ t₁ then
            (if s ≤ u then σ₀ s else (maxSyncMap4 S ∘ σ_p) (a_seg + (s - u)))
          else γ_q (a_q + (s - t₁))) :=
      (aux.causalSegment_aux_props
        (hcat₂.restrict hu.1 (le_trans hut₁.le ht₁₂.le) le_rfl)).2.2.2.1
    exact ⟨hu_in_tot, by linarith [hlen_tot, hsplit, hcongr, hrem_nn]⟩
  -- Apply `unit_timelike_geodesic_tendsto_of_bounded_auxLength`:
  have hσ₀_geo : ∀ u ∈ Ioo S.u_slice (z₀ 0), ∀ e ∈ dev.atlas.charts, σ₀ u ∈ e.source →
      ∃ δ > 0, Ioo (u - δ) (u + δ) ⊆ Ioo S.u_slice (z₀ 0) ∧
        (∀ r ∈ Ioo (u - δ) (u + δ), σ₀ r ∈ e.source) ∧
        ContDiffOn ℝ 2 (e ∘ σ₀) (Ioo (u - δ) (u + δ)) ∧
        ∀ r ∈ Ioo (u - δ) (u + δ),
          let q := fun τ => e (σ₀ τ)
          let v : Fin 4 → ℝ := fun α => deriv (fun τ => q τ α) r
          dotProduct v ((dev.gChart e (q r)).mulVec v) = -1 ∧
          dotProduct v ((dev.gChart e (q r)).mulVec (dev.timeVec e (q r))) < 0 ∧
          ∀ ρ : Fin 4,
            deriv (deriv (fun τ => q τ ρ)) r +
              ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 (dev.gChart e) (q r) ρ α β * v α * v β = 0 := by
    intro u hu e he hsrc
    have hu_max : mkSpacetimePt4 u x₀ ∈ maxSyncDomain4 S :=
      hvert_in_max u ⟨lt_trans S.hu_base_lt_slice hu.1, hu.2⟩
    obtain ⟨δ₀, hδ₀_pos, hsrc₀, hcd₀, hode₀⟩ := hmax.vertical_geodesic_at hu_max he hsrc
    let δ : ℝ := min δ₀ (min (u - S.u_slice) (z₀ 0 - u))
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2))
    have hsub₀ : Ioo (u - δ) (u + δ) ⊆ Ioo (u - δ₀) (u + δ₀) := fun r hr =>
      ⟨lt_of_le_of_lt (by dsimp only [δ]; linarith [min_le_left δ₀ (min (u - S.u_slice) (z₀ 0 - u))]) hr.1,
       lt_of_lt_of_le hr.2 (by dsimp only [δ]; linarith [min_le_left δ₀ (min (u - S.u_slice) (z₀ 0 - u))])⟩
    have hsub_sl : Ioo (u - δ) (u + δ) ⊆ Ioo S.u_slice (z₀ 0) := fun r hr => by
      have h1 : δ ≤ u - S.u_slice := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : δ ≤ z₀ 0 - u := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [hr.1, h1], by linarith [hr.2, h2]⟩
    exact ⟨δ, hδ_pos, hsub_sl, fun r hr => (hsrc₀ r (hsub₀ hr)).2,
      (hcd₀.mono hsub₀).of_le (by simp), fun r hr => hode₀ r (hsub₀ hr)⟩
  obtain ⟨m₀, _, hm₀_tend, hm₀_charts⟩ :=
    aux.unit_timelike_geodesic_tendsto_of_bounded_auxLength hK_amb hu_sl_lt
      (fun u hu => (hσ₀_K_and_len u hu).1) hσ₀_seg (fun u hu => (hσ₀_K_and_len u hu).2) hσ₀_geo
  obtain ⟨e₀, he₀, hm₀_src⟩ := dev.atlas.covers m₀
  obtain ⟨v_lim, he₀_tend, hv_tend, _, htp_neg⟩ :=
    hm₀_charts e₀ (isCompatibleOrientedChart4_of_mem_atlas dev.atlas he₀) hm₀_src
  -- Convert `dev.pullbackTimePairing e₀.symm (e₀ m₀) v_lim < 0` to `gChart e₀` dotProduct:
  have hq₀_tgt : e₀ m₀ ∈ e₀.target := e₀.map_source hm₀_src
  have hpt_eq := pullbackTimePairing_eq_chart_pullback dev
    (isCompatibleOrientedChart4_of_mem_atlas dev.atlas he₀) e₀.open_target Subset.rfl
    (fun _ _ => rfl) hq₀_tgt he₀ (by rw [e₀.left_inv hm₀_src]; exact hm₀_src) v_lim
  have hid_ev : (e₀ ∘ e₀.symm) =ᶠ[nhds (e₀ m₀)] id := by
    filter_upwards [e₀.open_target.mem_nhds hq₀_tgt] with y hy using e₀.right_inv hy
  have hjac_one : jacMatrix4 (e₀ ∘ e₀.symm) (e₀ m₀) = 1 := by
    ext μ α
    dsimp only [jacMatrix4, Matrix.of_apply, pderivE4]
    have hid_μ : (fun y : SpacetimePt4 => (e₀ ∘ e₀.symm) y μ) =ᶠ[nhds (e₀ m₀)]
        fun y : SpacetimePt4 => y μ := hid_ev.fun_comp fun q => q μ
    rw [hid_μ.fderiv_eq]
    let pμ : SpacetimePt4 →L[ℝ] ℝ := EuclideanSpace.proj μ
    change fderiv ℝ pμ (e₀ m₀) (basisE4 α) = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ α
    rw [pμ.fderiv]
    simp [pμ, basisE4, Matrix.one_apply]
  rw [hpt_eq, hjac_one, Matrix.one_mulVec, e₀.right_inv hq₀_tgt] at htp_neg
  exact ⟨huz₀_gt, hvert_in_max, m₀, e₀, v_lim, he₀, hm₀_src, hm₀_tend, he₀_tend, hv_tend, htp_neg⟩

/-- Helper restricting `SatisfiesEinsteinVacuum4` to an open or arbitrary subset `V ⊆ U`. -/
lemma SatisfiesEinsteinVacuum4.mono_set {g4 : Sym2Field4} {U V : Set SpacetimePt4}
    (hvac : SatisfiesEinsteinVacuum4 g4 U) (hsub : V ⊆ U) :
    SatisfiesEinsteinVacuum4 g4 V where
  lorentzian :=
    { symm := fun p hp => hvac.lorentzian.symm p (hsub hp)
      det_neg := fun p hp => hvac.lorentzian.det_neg p (hsub hp)
      exists_timelike := fun p hp => hvac.lorentzian.exists_timelike p (hsub hp)
      spatial_posDef := fun p hp => hvac.lorentzian.spatial_posDef p (hsub hp) }
  ricci_eq_zero := fun p hp => hvac.ricci_eq_zero p (hsub hp)

/-- `State20` state carrying position `q`, `0`-th frame slot `v`, and zero spatial frame slots. -/
def e0State20 (q : SpacetimePt4) (v : Fin 4 → ℝ) : State20 :=
  mkState20 q (fun a μ => if a = 0 then v μ else 0)

@[simp]
lemma state20Pos_e0State20 (q : SpacetimePt4) (v : Fin 4 → ℝ) :
    state20Pos (e0State20 q v) = q :=
  state20Pos_mkState20 _ _

@[simp]
lemma state20Frame_e0State20_zero (q : SpacetimePt4) (v : Fin 4 → ℝ) (μ : Fin 4) :
    state20Frame (e0State20 q v) 0 μ = v μ := by
  dsimp [e0State20]; rw [state20Frame_mkState20]; simp

lemma state20Frame_e0State20_ne_zero (q : SpacetimePt4) (v : Fin 4 → ℝ)
    {a : Fin 4} (ha : a ≠ 0) (μ : Fin 4) :
    state20Frame (e0State20 q v) a μ = 0 := by
  dsimp [e0State20]; rw [state20Frame_mkState20]; simp [ha]

/-- Any 1D geodesic `(q τ, v τ)` in `(Ω_t, g_e)` lifts via `e0State20` to an integral curve of
`geodesicFrameSpray20 g_e`. -/
lemma hasDerivAt_e0State20_geodesic {g_e : Sym2Field4}
    {q : ℝ → SpacetimePt4} {v : ℝ → Fin 4 → ℝ} {τ : ℝ}
    (hdq : ∀ μ : Fin 4, HasDerivAt (fun r => q r μ) (v τ μ) τ)
    (hdv : ∀ μ : Fin 4, HasDerivAt (fun r => v r μ)
      (- ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel4 g_e (q τ) μ α β * v τ α * v τ β) τ) :
    HasDerivAt (fun r => e0State20 (q r) (v r))
      (geodesicFrameSpray20 g_e (e0State20 (q τ) (v τ))) τ := by
  have hrhs : geodesicFrameSpray20 g_e (e0State20 (q τ) (v τ)) =
      (∑ μ : Fin 4, v τ μ • basisState20 ⟨μ.val, by omega⟩) +
        ∑ a : Fin 4, ∑ μ : Fin 4,
          (if a = 0 then
            - ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 g_e (q τ) μ α β * v τ α * v τ β
          else 0) • basisState20 (frameIdx20 a μ) := by
    unfold geodesicFrameSpray20
    rw [state20Pos_e0State20]
    dsimp only [mkState20]
    congr 1
    · refine Finset.sum_congr rfl fun μ _ => ?_
      congr 1
      rw [piLp_sum_apply, Finset.sum_eq_single μ]
      · have hb1 : (basisE4 μ) μ = 1 := by simp [basisE4, EuclideanSpace.single]
        rw [PiLp.smul_apply, hb1, smul_eq_mul, mul_one, state20Frame_e0State20_zero]
      · intro ν _ hne
        have hb0 : (basisE4 ν) μ = 0 := by simp [basisE4, EuclideanSpace.single, Ne.symm hne]
        rw [PiLp.smul_apply, hb0, smul_zero]
      · intro h; exact (h (Finset.mem_univ μ)).elim
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun μ _ => ?_
      congr 1
      by_cases ha : a = 0
      · subst ha; simp only [↓reduceIte, state20Frame_e0State20_zero]
      · simp only [ha, ↓reduceIte, state20Frame_e0State20_ne_zero _ _ ha,
          mul_zero, Finset.sum_const_zero, neg_zero]
  rw [hrhs]
  have hlhs : (fun r => e0State20 (q r) (v r)) =
      fun r => (∑ μ : Fin 4, q r μ • basisState20 ⟨μ.val, by omega⟩) +
        ∑ a : Fin 4, ∑ μ : Fin 4,
          (if a = 0 then v r μ else 0) • basisState20 (frameIdx20 a μ) := rfl
  rw [hlhs]
  refine HasDerivAt.add
    (HasDerivAt.fun_sum fun μ _ => (hdq μ).smul_const _)
    (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun μ _ => ?_)
  by_cases ha : a = 0
  · subst ha; simp only [↓reduceIte]; exact (hdv μ).smul_const _
  · simp only [ha, ↓reduceIte, zero_smul]; exact hasDerivAt_const τ (0 : State20)

/-- Germ invariance of `ricci4`: if `g₁ =ᶠ[nhds w] g₂`, then `ricci4 g₁ w = ricci4 g₂ w`. -/
lemma ricci4_eq_of_eventuallyEq {g₁ g₂ : Sym2Field4} {w : SpacetimePt4}
    (hev : g₁ =ᶠ[nhds w] g₂) (c b : Fin 4) :
    ricci4 g₁ w c b = ricci4 g₂ w c b := by
  obtain ⟨U, hU_sub, hU_open, hw_U⟩ := eventually_nhds_iff.mp hev
  have hchr : ∀ y ∈ U, ∀ ρ α β : Fin 4,
      christoffel4 g₁ y ρ α β = christoffel4 g₂ y ρ α β := by
    intro y hy ρ α β
    unfold christoffel4
    rw [hU_sub y hy]
    have hev_y : ∀ κ σ : Fin 4,
        (fun z => g₁ z κ σ) =ᶠ[nhds y] fun z => g₂ z κ σ := fun κ σ => by
      filter_upwards [hU_open.mem_nhds hy] with z hz
      exact congrFun (congrFun (hU_sub z hz) κ) σ
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pderivE4_eq_of_eventuallyEq α (hev_y β σ),
      pderivE4_eq_of_eventuallyEq β (hev_y α σ),
      pderivE4_eq_of_eventuallyEq σ (hev_y α β)]
  have hev_chr : ∀ ρ α β : Fin 4,
      (fun y => christoffel4 g₁ y ρ α β) =ᶠ[nhds w]
        fun y => christoffel4 g₂ y ρ α β := fun ρ α β => by
    filter_upwards [hU_open.mem_nhds hw_U] with y hy using hchr y hy ρ α β
  unfold ricci4 riemann4
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [pderivE4_eq_of_eventuallyEq μ (hev_chr μ b c),
    pderivE4_eq_of_eventuallyEq b (hev_chr μ μ c)]
  simp_rw [hchr w hw_U]

/-- **Forward `State20` Shooting Cap Across `z₀` (`exists_forward_shot_sync_cap`)**:
Given the vertical geodesic ray limit `(m₀, e₀, v_lim)` at `z₀ ∈ S.truncSyncPast4 p \ maxSyncDomain4 S`,
there exist `u_init ∈ Ioo (S.u_slice / 2) (z₀ 0)`, `δ_cyl > 0`, `r_cyl > 0`, and a `C^∞` shooting
map `F_shoot : SpacetimePt4 → SpacetimePt4` on `U_up = syncCyl4 (u_init - δ_cyl) (z₀ 0 + δ_cyl) x₀ r_cyl`
such that `U_low = syncCyl4 u_bot₀ (u_init + δ_cyl) x₀ r_cyl ⊆ maxSyncDomain4 S`, `U_up ⊆ S.P`,
`U_low ∪ U_up = syncCyl4 u_bot₀ (z₀ 0 + δ_cyl) x₀ r_cyl`, `F_shoot` maps `U_up` into `e₀.target`
with nonsingular Jacobian, future-timelike `∂_0 F_shoot`, synchronous Einstein vacuum pullback
metric, and `F_shoot = e₀ ∘ maxSyncMap4 S` on `U_low ∩ U_up`. -/
lemma exists_forward_shot_sync_cap
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    {z₀ : SpacetimePt4} (hz₀_P : z₀ ∈ S.P) (huz₀_gt : S.u_slice / 2 < z₀ 0)
    (hvert_in_max : ∀ u ∈ Ioo S.u_base (z₀ 0),
      mkSpacetimePt4 u (spatialPart4 z₀) ∈ maxSyncDomain4 S)
    {m₀ : M} {e₀ : OpenPartialHomeomorph M SpacetimePt4} {v_lim : Fin 4 → ℝ}
    (he₀ : e₀ ∈ dev.atlas.charts) (hm₀_src : m₀ ∈ e₀.source)
    (hm₀_tend : Tendsto (fun u => maxSyncMap4 S (mkSpacetimePt4 u (spatialPart4 z₀)))
      (nhdsWithin (z₀ 0) (Iio (z₀ 0))) (nhds m₀))
    (he₀_tend : Tendsto (fun u => e₀ (maxSyncMap4 S (mkSpacetimePt4 u (spatialPart4 z₀))))
      (nhdsWithin (z₀ 0) (Iio (z₀ 0))) (nhds (e₀ m₀)))
    (hv_tend : Tendsto
      (fun u => fun μ : Fin 4 =>
        deriv (fun τ => e₀ (maxSyncMap4 S (mkSpacetimePt4 τ (spatialPart4 z₀))) μ) u)
      (nhdsWithin (z₀ 0) (Iio (z₀ 0))) (nhds v_lim))
    (htp_neg : dotProduct v_lim ((dev.gChart e₀ (e₀ m₀)).mulVec (dev.timeVec e₀ (e₀ m₀))) < 0) :
    let u_bot₀ : ℝ := (S.u_base + S.u_slice) / 2
    let x₀ : Vec3 := spatialPart4 z₀
    ∃ (u_init δ_cyl r_cyl : ℝ) (F_shoot : SpacetimePt4 → SpacetimePt4),
      S.u_slice / 2 < u_init ∧ u_init < z₀ 0 ∧
      0 < δ_cyl ∧ 0 < r_cyl ∧
      u_bot₀ < u_init - δ_cyl ∧
      syncCyl4 u_bot₀ (u_init + δ_cyl) x₀ r_cyl ⊆ maxSyncDomain4 S ∧
      syncCyl4 (u_init - δ_cyl) (z₀ 0 + δ_cyl) x₀ r_cyl ⊆ S.P ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F_shoot (syncCyl4 (u_init - δ_cyl) (z₀ 0 + δ_cyl) x₀ r_cyl) ∧
      (∀ w ∈ syncCyl4 (u_init - δ_cyl) (z₀ 0 + δ_cyl) x₀ r_cyl, F_shoot w ∈ e₀.target) ∧
      (∀ w ∈ syncCyl4 (u_init - δ_cyl) (z₀ 0 + δ_cyl) x₀ r_cyl,
        IsUnit (jacMatrix4 F_shoot w).det) ∧
      (∀ w ∈ syncCyl4 (u_init - δ_cyl) (z₀ 0 + δ_cyl) x₀ r_cyl,
        dotProduct (fun μ => pderivE4 0 (fun q => F_shoot q μ) w)
          ((dev.gChart e₀ (F_shoot w)).mulVec (dev.timeVec e₀ (F_shoot w))) < 0) ∧
      (∀ w ∈ syncCyl4 (u_init - δ_cyl) (z₀ 0 + δ_cyl) x₀ r_cyl,
        pullbackSym2Field4 (dev.gChart e₀) F_shoot w 0 0 = -1 ∧
        ∀ i : Fin 3,
          pullbackSym2Field4 (dev.gChart e₀) F_shoot w 0 (spatialIdx4 i) = 0 ∧
          pullbackSym2Field4 (dev.gChart e₀) F_shoot w (spatialIdx4 i) 0 = 0) ∧
      (∀ w ∈ syncCyl4 u_bot₀ (u_init + δ_cyl) x₀ r_cyl ∩
          syncCyl4 (u_init - δ_cyl) (z₀ 0 + δ_cyl) x₀ r_cyl,
        w ∈ maxSyncDomain4 S ∩ maxSyncMap4 S ⁻¹' e₀.source ∧
        F_shoot w = e₀ (maxSyncMap4 S w)) := by
  intro u_bot₀ x₀
  have hmax : SyncPastLocalIsometry4 S (maxSyncDomain4 S) (maxSyncMap4 S) :=
    (syncPastLocalIsometry4_max hR hΛ S).1
  have hu_bot_gt_base : S.u_base < u_bot₀ := by
    dsimp only [u_bot₀]; linarith [S.hu_base_lt_slice]
  have hu_bot_lt_slice : u_bot₀ < S.u_slice := by
    dsimp only [u_bot₀]; linarith [S.hu_base_lt_slice]
  let uz₀ : ℝ := z₀ 0
  let Z_lim : State20 := e0State20 (e₀ m₀) v_lim
  let Ω_Z : Set State20 := state20Pos ⁻¹' e₀.target
  have hΩ_Z_open : IsOpen Ω_Z := e₀.open_target.preimage state20Pos.continuous
  have hZ_lim_Ω : Z_lim ∈ Ω_Z := by
    change state20Pos Z_lim ∈ e₀.target
    rw [state20Pos_e0State20]; exact e₀.map_source hm₀_src
  obtain ⟨R_Z2, hRZ2_pos, hRZ2_sub⟩ := Metric.isOpen_iff.mp hΩ_Z_open Z_lim hZ_lim_Ω
  let R_Z : ℝ := R_Z2 / 2
  have hRZ_pos : 0 < R_Z := half_pos hRZ2_pos
  have hcb_Z_sub : Metric.closedBall Z_lim R_Z ⊆ Ω_Z :=
    Subset.trans (Metric.closedBall_subset_ball (half_lt_self hRZ2_pos)) hRZ2_sub
  obtain ⟨U_eq, V_ext, K_lip, hUeq_open, hcb_Ueq, _, hVext_cd, hVext_eq, hKlip_nn, hKlip⟩ :=
    exists_global_smooth_extension_on_compact (isCompact_closedBall Z_lim R_Z) hΩ_Z_open hcb_Z_sub
      (contDiffOn_geodesicFrameSpray20 e₀.open_target (dev.smooth_g e₀ he₀)
        (dev.vacuum_g e₀ he₀).lorentzian)
  let K_nn : ℝ≥0 := ⟨K_lip, hKlip_nn⟩
  have hVext_diff : Differentiable ℝ V_ext := hVext_cd.differentiable (by simp)
  have hV_lip : LipschitzWith K_nn V_ext :=
    lipschitzWith_iff_norm_sub_le.mpr fun z₁ z₂ =>
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hVext_diff.differentiableAt)
        (fun z _ => hKlip z) convex_univ (mem_univ z₂) (mem_univ z₁)
  obtain ⟨flow, hflow_cd, hflow_zero, hflow_deriv, _⟩ :=
    exists_global_smooth_ode_flow hVext_cd hKlip_nn hKlip
  let W_e₀ : Set SpacetimePt4 := maxSyncDomain4 S ∩ maxSyncMap4 S ⁻¹' e₀.source
  obtain ⟨hWe₀_open, hcd_We₀, hiso_We₀, hunit_We₀, htime_We₀, _⟩ :=
    hmax.chart_preimage_props he₀
  let F_max : SpacetimePt4 → SpacetimePt4 := e₀ ∘ maxSyncMap4 S
  have hFmax_μ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F_max w μ) W_e₀ :=
    fun μ => (coordCLM4 μ).contDiff.comp_contDiffOn hcd_We₀
  have hpFmax_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderivE4 0 (fun y => F_max y μ)) W_e₀ :=
    fun μ => contDiffOn_infty.mpr fun m =>
      contDiffOn_pderivE4 hWe₀_open (n := m) ((hFmax_μ_cd μ).of_le (by simp)) 0
  let Z_max : SpacetimePt4 → State20 := fun w =>
    e0State20 (F_max w) (fun μ => pderivE4 0 (fun y => F_max y μ) w)
  have hZmax_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z_max W_e₀ := by
    have hrewrite : Z_max = fun w =>
        (∑ μ : Fin 4, F_max w μ • basisState20 ⟨μ.val, by omega⟩) +
          ∑ μ : Fin 4, pderivE4 0 (fun y => F_max y μ) w • basisState20 (frameIdx20 0 μ) := by
      funext w
      dsimp only [Z_max, e0State20, mkState20]
      congr 1
      rw [Finset.sum_eq_single 0]
      · rfl
      · intro a _ ha; refine Finset.sum_eq_zero fun μ _ => ?_; simp only [ha, ↓reduceIte, zero_smul]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rw [hrewrite]
    exact (ContDiffOn.sum fun μ _ => (hFmax_μ_cd μ).smul contDiffOn_const).add
      (ContDiffOn.sum fun μ _ => (hpFmax_cd μ).smul contDiffOn_const)
  let σ₀ : ℝ → M := fun u => maxSyncMap4 S (mkSpacetimePt4 u x₀)
  let Z_ray : ℝ → State20 := fun u =>
    e0State20 (e₀ (σ₀ u)) (fun μ => deriv (fun τ => e₀ (σ₀ τ) μ) u)
  have hZray_tend : Tendsto Z_ray (nhdsWithin uz₀ (Iio uz₀)) (nhds Z_lim) := by
    have h1 : ∀ u : ℝ, Z_ray u =
        (∑ μ : Fin 4, (e₀ (σ₀ u)) μ • basisState20 ⟨μ.val, by omega⟩) +
          ∑ μ : Fin 4, deriv (fun τ => e₀ (σ₀ τ) μ) u • basisState20 (frameIdx20 0 μ) := by
      intro u; dsimp only [Z_ray, e0State20, mkState20]; congr 1
      rw [Finset.sum_eq_single 0]
      · rfl
      · intro a _ ha; refine Finset.sum_eq_zero fun μ _ => ?_; simp only [ha, ↓reduceIte, zero_smul]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    have h2 : Z_lim =
        (∑ μ : Fin 4, (e₀ m₀) μ • basisState20 ⟨μ.val, by omega⟩) +
          ∑ μ : Fin 4, v_lim μ • basisState20 (frameIdx20 0 μ) := by
      dsimp only [Z_lim, e0State20, mkState20]; congr 1
      rw [Finset.sum_eq_single 0]
      · rfl
      · intro a _ ha; refine Finset.sum_eq_zero fun μ _ => ?_; simp only [ha, ↓reduceIte, zero_smul]
      · intro h; exact (h (Finset.mem_univ 0)).elim
    rw [show Z_ray = _ from funext h1, h2]
    exact Tendsto.add
      (tendsto_finsetSum _ fun μ _ =>
        (((coordCLM4 μ).continuous.tendsto (e₀ m₀)).comp he₀_tend).smul_const _)
      (tendsto_finsetSum _ fun μ _ => (tendsto_pi_nhds.mp hv_tend μ).smul_const _)
  -- Pick `u_init ∈ Ioo (S.u_slice / 2) uz₀`:
  have hev_ray : (Iio uz₀ ∩ {u : ℝ | σ₀ u ∈ e₀.source ∧
        Z_ray u ∈ Metric.ball Z_lim (R_Z / 2)}) ∈ nhdsWithin uz₀ (Iio uz₀) :=
    inter_mem self_mem_nhdsWithin
      ((hm₀_tend.eventually (e₀.open_source.mem_nhds hm₀_src)).and
        (hZray_tend.eventually (Metric.ball_mem_nhds Z_lim (half_pos hRZ_pos))))
  rw [Metric.mem_nhdsWithin_iff] at hev_ray
  obtain ⟨η_init, hη_init_pos, hη_init_sub⟩ := hev_ray
  let u_init : ℝ := max ((S.u_slice / 2 + uz₀) / 2) (uz₀ - η_init / 2)
  have hu_init_gt : S.u_slice / 2 < u_init :=
    lt_of_lt_of_le (by linarith [huz₀_gt]) (le_max_left _ _)
  have hu_init_lt : u_init < uz₀ :=
    max_lt (by linarith [huz₀_gt]) (by linarith [hη_init_pos])
  have hray_ico : ∀ u ∈ Ico u_init uz₀,
      mkSpacetimePt4 u x₀ ∈ W_e₀ ∧ Z_ray u ∈ Metric.ball Z_lim (R_Z / 2) := by
    intro u hu
    have hu_ball : u ∈ Metric.ball uz₀ η_init ∩ Iio uz₀ := by
      refine ⟨?_, hu.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hge : uz₀ - η_init / 2 ≤ u := le_trans (le_max_right _ _) hu.1
      exact ⟨by linarith [hge, hη_init_pos], by linarith [hu.2, hη_init_pos]⟩
    obtain ⟨_, hsrc, hballZ⟩ := hη_init_sub hu_ball
    have hu_max : mkSpacetimePt4 u x₀ ∈ maxSyncDomain4 S :=
      hvert_in_max u ⟨by linarith [S.hu_base_lt_slice, S.hu_slice_neg, hu_init_gt, hu.1], hu.2⟩
    exact ⟨⟨hu_max, hsrc⟩, hballZ⟩
  -- Vertical ODE for `Z_max` and 1D ODE matching with `flow`:
  have hZmax_vert_ode : ∀ (x : Vec3) {a_l b_r : ℝ},
      (∀ τ ∈ Ioo a_l b_r, mkSpacetimePt4 τ x ∈ W_e₀) →
      ∀ τ ∈ Ioo a_l b_r,
        (∀ μ : Fin 4, deriv (fun r => F_max (mkSpacetimePt4 r x) μ) τ =
          pderivE4 0 (fun y => F_max y μ) (mkSpacetimePt4 τ x)) ∧
        HasDerivAt (fun r => Z_max (mkSpacetimePt4 r x))
          (geodesicFrameSpray20 (dev.gChart e₀) (Z_max (mkSpacetimePt4 τ x))) τ := by
    intro x a_l b_r hseg_W τ hτ
    have hw_τ : mkSpacetimePt4 τ x ∈ W_e₀ := hseg_W τ hτ
    have hline_d : ∀ r : ℝ, HasDerivAt (fun s : ℝ => mkSpacetimePt4 s x) (basisE4 0) r := by
      intro r
      have hfn : (fun s : ℝ => mkSpacetimePt4 s x) =
          fun s : ℝ => mkSpacetimePt4 0 x + s • basisE4 0 := by
        funext s; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      rw [hfn]
      simpa using ((hasDerivAt_id r).smul_const (basisE4 0)).const_add (mkSpacetimePt4 0 x)
    have hd_F : ∀ (r : ℝ), r ∈ Ioo a_l b_r → ∀ μ : Fin 4,
        HasDerivAt (fun s => F_max (mkSpacetimePt4 s x) μ)
          (pderivE4 0 (fun y => F_max y μ) (mkSpacetimePt4 r x)) r := by
      intro r hr μ
      have hdf : DifferentiableAt ℝ (fun y => F_max y μ) (mkSpacetimePt4 r x) :=
        ((hFmax_μ_cd μ).contDiffAt (hWe₀_open.mem_nhds (hseg_W r hr))).differentiableAt (by simp)
      exact hdf.hasFDerivAt.comp_hasDerivAt r (hline_d r)
    have hv_eq : ∀ μ : Fin 4, deriv (fun s => F_max (mkSpacetimePt4 s x) μ) τ =
        pderivE4 0 (fun y => F_max y μ) (mkSpacetimePt4 τ x) :=
      fun μ => (hd_F τ hτ μ).deriv
    refine ⟨hv_eq, ?_⟩
    obtain ⟨δ_g, hδg_pos, _, _, hode_g⟩ := hmax.vertical_geodesic_at hw_τ.1 he₀ hw_τ.2
    have hgeo_τ := (hode_g τ ⟨sub_lt_self τ hδg_pos, lt_add_of_pos_right τ hδg_pos⟩).2.2
    have hd_pF : ∀ μ : Fin 4,
        HasDerivAt (fun s => pderivE4 0 (fun y => F_max y μ) (mkSpacetimePt4 s x))
          (- ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 (dev.gChart e₀) (F_max (mkSpacetimePt4 τ x)) μ α β *
                pderivE4 0 (fun y => F_max y α) (mkSpacetimePt4 τ x) *
                pderivE4 0 (fun y => F_max y β) (mkSpacetimePt4 τ x)) τ := by
      intro μ
      have hdp : DifferentiableAt ℝ (pderivE4 0 (fun y => F_max y μ)) (mkSpacetimePt4 τ x) :=
        ((hpFmax_cd μ).contDiffAt (hWe₀_open.mem_nhds hw_τ)).differentiableAt (by simp)
      have hc := hdp.hasFDerivAt.comp_hasDerivAt τ (hline_d τ)
      have hev_v : (fun s => deriv (fun r => F_max (mkSpacetimePt4 r x) μ) s) =ᶠ[nhds τ]
          (fun s => pderivE4 0 (fun y => F_max y μ) (mkSpacetimePt4 s x)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs using (hd_F s hs μ).deriv
      have hdd_eq : deriv (deriv (fun r => F_max (mkSpacetimePt4 r x) μ)) τ =
          (fderiv ℝ (pderivE4 0 (fun y => F_max y μ)) (mkSpacetimePt4 τ x)) (basisE4 0) := by
        rw [hev_v.deriv_eq]; exact hc.deriv
      have hgμ := hgeo_τ μ
      dsimp only [F_max, Function.comp_apply] at hdd_eq hv_eq hc ⊢
      have hval : (fderiv ℝ (pderivE4 0 (fun y => e₀ (maxSyncMap4 S y) μ)) (mkSpacetimePt4 τ x))
            (basisE4 0) =
          - ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel4 (dev.gChart e₀) (e₀ (maxSyncMap4 S (mkSpacetimePt4 τ x))) μ α β *
                pderivE4 0 (fun y => e₀ (maxSyncMap4 S y) α) (mkSpacetimePt4 τ x) *
                pderivE4 0 (fun y => e₀ (maxSyncMap4 S y) β) (mkSpacetimePt4 τ x) := by
        rw [← hdd_eq]; simp_rw [← hv_eq]; linarith [hgμ]
      rwa [hval] at hc
    exact hasDerivAt_e0State20_geodesic (hd_F τ hτ) hd_pF
  have hmatch_flow_Zmax : ∀ (x : Vec3) {a_l b_r : ℝ},
      u_init ∈ Ioo a_l b_r →
      (∀ τ ∈ Ioo a_l b_r, mkSpacetimePt4 τ x ∈ W_e₀ ∧ Z_max (mkSpacetimePt4 τ x) ∈ U_eq) →
      ∀ τ ∈ Ioo a_l b_r,
        flow (τ - u_init) (Z_max (mkSpacetimePt4 u_init x)) = Z_max (mkSpacetimePt4 τ x) := by
    intro x a_l b_r hu_mem hseg τ hτ
    have heq := ODE_solution_unique_of_mem_Ioo
      (v := fun _ : ℝ => V_ext) (s := fun _ : ℝ => (univ : Set State20)) (K := K_nn)
      (f := fun t => flow (t - u_init) (Z_max (mkSpacetimePt4 u_init x)))
      (g := fun t => Z_max (mkSpacetimePt4 t x))
      (fun _ _ => hV_lip.lipschitzOnWith)
      hu_mem
      (fun t _ =>
        ⟨(hflow_deriv (t - u_init) (Z_max (mkSpacetimePt4 u_init x))).comp_sub_const t u_init,
         trivial⟩)
      (fun t ht => by
        have hd := (hZmax_vert_ode x (fun s hs => (hseg s hs).1) t ht).2
        rw [← hVext_eq _ (hseg t ht).2] at hd
        exact ⟨hd, trivial⟩)
      (by simp [hflow_zero])
    exact heq hτ
  have hw_init_x₀ : mkSpacetimePt4 u_init x₀ ∈ W_e₀ ∧
      Z_ray u_init ∈ Metric.ball Z_lim (R_Z / 2) :=
    hray_ico u_init ⟨le_rfl, hu_init_lt⟩
  have hb0_norm : ‖basisE4 0‖ = 1 := by
    have hsq : ‖basisE4 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [basisE4, EuclideanSpace.single]
    nlinarith [norm_nonneg (basisE4 0)]
  have hZmax_eq_Zray : ∀ u ∈ Ico u_init uz₀, Z_max (mkSpacetimePt4 u x₀) = Z_ray u := by
    intro u hu
    obtain ⟨δ_w, hδw_pos, hball_w⟩ :=
      Metric.isOpen_iff.mp hWe₀_open (mkSpacetimePt4 u x₀) (hray_ico u hu).1
    have hseg_w : ∀ τ ∈ Ioo (u - δ_w) (u + δ_w), mkSpacetimePt4 τ x₀ ∈ W_e₀ := by
      intro τ hτ
      apply hball_w
      rw [Metric.mem_ball, dist_eq_norm]
      have hdecomp : mkSpacetimePt4 τ x₀ - mkSpacetimePt4 u x₀ = (τ - u) • basisE4 0 := by
        ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      rw [hdecomp, norm_smul, Real.norm_eq_abs, hb0_norm, mul_one, abs_lt]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hv_u := (hZmax_vert_ode x₀ hseg_w u
      ⟨sub_lt_self u hδw_pos, lt_add_of_pos_right u hδw_pos⟩).1
    dsimp only [Z_max, Z_ray, F_max, σ₀, Function.comp_apply] at hv_u ⊢
    congr 1; ext μ; exact (hv_u μ).symm
  have hZmax_init_ball : Z_max (mkSpacetimePt4 u_init x₀) ∈ Metric.ball Z_lim (R_Z / 2) := by
    rw [hZmax_eq_Zray u_init ⟨le_rfl, hu_init_lt⟩]; exact hw_init_x₀.2
  have hZmax_open_pre : IsOpen (W_e₀ ∩ Z_max ⁻¹' Metric.ball Z_lim (R_Z / 2)) :=
    hZmax_cd.continuousOn.isOpen_inter_preimage hWe₀_open Metric.isOpen_ball
  obtain ⟨r_init, hr_init_pos, hr_init_sub⟩ :=
    Metric.isOpen_iff.mp hZmax_open_pre (mkSpacetimePt4 u_init x₀) ⟨hw_init_x₀.1, hZmax_init_ball⟩
  have hflow_eq_Zray : ∀ u ∈ Ico u_init uz₀,
      flow (u - u_init) (Z_max (mkSpacetimePt4 u_init x₀)) = Z_ray u := by
    intro u hu
    rw [← hZmax_eq_Zray u hu]
    refine hmatch_flow_Zmax x₀ (a_l := u_init - r_init) (b_r := uz₀)
      ⟨sub_lt_self u_init hr_init_pos, hu_init_lt⟩ (fun τ hτ => ?_) u
      ⟨lt_of_lt_of_le (sub_lt_self u_init hr_init_pos) hu.1, hu.2⟩
    by_cases hlt : τ < u_init
    · have hmem : mkSpacetimePt4 τ x₀ ∈ Metric.ball (mkSpacetimePt4 u_init x₀) r_init := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdecomp : mkSpacetimePt4 τ x₀ - mkSpacetimePt4 u_init x₀ = (τ - u_init) • basisE4 0 := by
          ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
        rw [hdecomp, norm_smul, Real.norm_eq_abs, hb0_norm, mul_one, abs_lt]
        exact ⟨by linarith [hτ.1], by linarith [hlt, hr_init_pos]⟩
      obtain ⟨hmW, hmB⟩ := hr_init_sub hmem
      exact ⟨hmW, hcb_Ueq (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (half_le_self hRZ_pos.le) hmB))⟩
    · have h_ico : τ ∈ Ico u_init uz₀ := ⟨not_lt.mp hlt, hτ.2⟩
      obtain ⟨hmW, hmB⟩ := hray_ico τ h_ico
      rw [← hZmax_eq_Zray τ h_ico] at hmB
      exact ⟨hmW, hcb_Ueq (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (half_le_self hRZ_pos.le) hmB))⟩
  have hflow_at_z₀ : flow (uz₀ - u_init) (Z_max (mkSpacetimePt4 u_init x₀)) = Z_lim := by
    have : NeBot (nhdsWithin uz₀ (Iio uz₀)) := nhdsWithin_Iio_neBot le_rfl
    have hfl_cont : Continuous (fun u : ℝ =>
        flow (u - u_init) (Z_max (mkSpacetimePt4 u_init x₀))) :=
      hflow_cd.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    have ht1 : Tendsto (fun u : ℝ => flow (u - u_init) (Z_max (mkSpacetimePt4 u_init x₀)))
        (nhdsWithin uz₀ (Iio uz₀))
        (nhds (flow (uz₀ - u_init) (Z_max (mkSpacetimePt4 u_init x₀)))) :=
      (hfl_cont.tendsto uz₀).mono_left nhdsWithin_le_nhds
    have hev_eq : (fun u : ℝ => flow (u - u_init) (Z_max (mkSpacetimePt4 u_init x₀))) =ᶠ[
        nhdsWithin uz₀ (Iio uz₀)] Z_ray := by
      filter_upwards [Ioo_mem_nhdsLT hu_init_lt] with u hu
      exact hflow_eq_Zray u ⟨hu.1.le, hu.2⟩
    exact tendsto_nhds_unique ht1 (hZray_tend.congr' hev_eq.symm)
  -- Define `Z_shoot` on `Slab_init` and choose cylinder `U_tall₀`:
  have hsl_We₀ : ∀ x ∈ Metric.ball x₀ r_init, mkSpacetimePt4 u_init x ∈ W_e₀ := by
    intro x hx
    refine (hr_init_sub ?_).1
    rw [Metric.mem_ball, dist_eq_norm]
    have hdecomp : mkSpacetimePt4 u_init x - mkSpacetimePt4 u_init x₀ = mkSpacetimePt4 0 (x - x₀) := by
      ext μ; fin_cases μ <;> simp [mkSpacetimePt4]
    rw [hdecomp, norm_mkSpacetimePt4_zero]
    rwa [Metric.mem_ball, dist_eq_norm] at hx
  let Z_shoot : SpacetimePt4 → State20 := fun w =>
    flow (w 0 - u_init) (Z_max (mkSpacetimePt4 u_init (spatialPart4 w)))
  let Slab_init : Set SpacetimePt4 := {w : SpacetimePt4 | spatialPart4 w ∈ Metric.ball x₀ r_init}
  have hsp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : SpacetimePt4 =>
      mkSpacetimePt4 u_init (spatialPart4 w)) := by
    have heq : (fun w : SpacetimePt4 => mkSpacetimePt4 u_init (spatialPart4 w)) =
        fun w => u_init • basisE4 0 +
          ∑ i : Fin 3, (coordCLM4 (spatialIdx4 i) w) • basisE4 (spatialIdx4 i) := by
      funext w; exact mkSpacetimePt4_eq_basis_sum u_init (spatialPart4 w)
    rw [heq]
    exact contDiff_const.add (ContDiff.sum fun i _ =>
      (coordCLM4 (spatialIdx4 i)).contDiff.smul contDiff_const)
  have hSlab_open : IsOpen Slab_init := by
    have hsp_cont : Continuous spatialPart4 := by
      have heq : spatialPart4 = fun w : SpacetimePt4 =>
          ∑ i : Fin 3, (w (spatialIdx4 i)) • basisVec3 i := by
        funext w; apply PiLp.ext; intro i
        rw [piLp_sum_apply, Finset.sum_eq_single i]
        · simp [basisVec3, EuclideanSpace.single, spatialPart4, spatialIdx4]
        · intro j _ hne; simp [basisVec3, EuclideanSpace.single, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [heq]
      exact continuous_finsetSum _ fun i _ =>
        ((coordCLM4 (spatialIdx4 i)).continuous).smul continuous_const
    exact Metric.isOpen_ball.preimage hsp_cont
  have hZshoot_cd_slab : ContDiffOn ℝ (⊤ : ℕ∞) Z_shoot Slab_init := by
    have harg_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w : SpacetimePt4 =>
          (w 0 - u_init, Z_max (mkSpacetimePt4 u_init (spatialPart4 w)))) Slab_init :=
      ((coordCLM4 0).contDiff.contDiffOn.sub contDiffOn_const).prodMk
        (hZmax_cd.comp hsp_cd.contDiffOn fun w hw => hsl_We₀ (spatialPart4 w) hw)
    exact hflow_cd.comp_contDiffOn harg_cd
  let Ω_shoot : Set SpacetimePt4 :=
    {w ∈ Slab_init | Z_shoot w ∈ Metric.ball Z_lim R_Z}
  have hΩshoot_open : IsOpen Ω_shoot :=
    hZshoot_cd_slab.continuousOn.isOpen_inter_preimage hSlab_open Metric.isOpen_ball
  have hseg_Ωshoot : ∀ u ∈ Icc u_init uz₀, mkSpacetimePt4 u x₀ ∈ Ω_shoot := by
    intro u hu
    refine ⟨?_, ?_⟩
    · change spatialPart4 (mkSpacetimePt4 u x₀) ∈ Metric.ball x₀ r_init
      rw [spatialPart4_mkSpacetimePt4]; exact Metric.mem_ball_self hr_init_pos
    · change flow ((mkSpacetimePt4 u x₀) 0 - u_init)
        (Z_max (mkSpacetimePt4 u_init (spatialPart4 (mkSpacetimePt4 u x₀)))) ∈ _
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · rw [hflow_at_z₀]; exact Metric.mem_ball_self hRZ_pos
      · rw [hflow_eq_Zray u ⟨hu.1, hlt⟩]
        exact Metric.ball_subset_ball (half_le_self hRZ_pos.le) (hray_ico u ⟨hu.1, hlt⟩).2
  obtain ⟨δ₀_raw, r₀_raw, hδ₀_raw_pos, hr₀_raw_pos, hsub_Ωshoot⟩ :=
    tube_syncCyl4_around_segment hΩshoot_open hu_init_lt.le hseg_Ωshoot
  let δ₀ : ℝ := min δ₀_raw (min (r_init / 2) ((u_init - S.u_slice / 2) / 2))
  let r₀ : ℝ := min r₀_raw (r_init / 2)
  have hδ₀_pos : 0 < δ₀ :=
    lt_min hδ₀_raw_pos (lt_min (half_pos hr_init_pos) (half_pos (sub_pos.mpr hu_init_gt)))
  have hr₀_pos : 0 < r₀ := lt_min hr₀_raw_pos (half_pos hr_init_pos)
  let U_tall₀ := syncCyl4 (u_init - δ₀) (uz₀ + δ₀) x₀ r₀
  have hUtall₀_open : IsOpen U_tall₀ := isOpen_syncCyl4 _ _ _ _
  have hUtall₀_sub_Ω : U_tall₀ ⊆ Ω_shoot := fun w hw =>
    hsub_Ωshoot
      ⟨lt_of_le_of_lt (by dsimp only [δ₀]; linarith [min_le_left δ₀_raw (min (r_init / 2) ((u_init - S.u_slice / 2) / 2))]) hw.1,
       lt_of_lt_of_le hw.2.1 (by dsimp only [δ₀]; linarith [min_le_left δ₀_raw (min (r_init / 2) ((u_init - S.u_slice / 2) / 2))]),
       Metric.ball_subset_ball (min_le_left _ _) hw.2.2⟩
  have hZshoot_in_Ueq : ∀ w ∈ U_tall₀, Z_shoot w ∈ U_eq := fun w hw =>
    hcb_Ueq (Metric.ball_subset_closedBall (hUtall₀_sub_Ω hw).2)
  have hFshoot_in_tgt : ∀ w ∈ U_tall₀, state20Pos (Z_shoot w) ∈ e₀.target := fun w hw =>
    hRZ2_sub (Metric.ball_subset_ball (by dsimp only [R_Z]; linarith) (hUtall₀_sub_Ω hw).2)
  have hmatch_ov₀ : ∀ w ∈ syncCyl4 (u_init - δ₀) (u_init + δ₀) x₀ r₀,
      w ∈ W_e₀ ∧ Z_shoot w = Z_max w ∧ state20Pos (Z_shoot w) = F_max w := by
    intro w hw
    have hw_ball : ∀ τ ∈ Ioo (u_init - δ₀) (u_init + δ₀),
        mkSpacetimePt4 τ (spatialPart4 w) ∈ W_e₀ ∧
        Z_max (mkSpacetimePt4 τ (spatialPart4 w)) ∈ U_eq := by
      intro τ hτ
      have hmem : mkSpacetimePt4 τ (spatialPart4 w) ∈
          Metric.ball (mkSpacetimePt4 u_init x₀) r_init := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdecomp : mkSpacetimePt4 τ (spatialPart4 w) - mkSpacetimePt4 u_init x₀ =
            (τ - u_init) • basisE4 0 + mkSpacetimePt4 0 (spatialPart4 w - x₀) := by
          ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
        have h1 : |τ - u_init| < r_init / 2 := by
          have hdle : δ₀ ≤ r_init / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          exact abs_lt.mpr ⟨by linarith [hτ.1, hdle], by linarith [hτ.2, hdle]⟩
        have h2 : ‖spatialPart4 w - x₀‖ < r_init / 2 := by
          have hrle : r₀ ≤ r_init / 2 := min_le_right _ _
          have hd := hw.2.2; rw [Metric.mem_ball, dist_eq_norm] at hd
          exact lt_of_lt_of_le hd hrle
        calc ‖mkSpacetimePt4 τ (spatialPart4 w) - mkSpacetimePt4 u_init x₀‖
            ≤ ‖(τ - u_init) • basisE4 0‖ + ‖mkSpacetimePt4 0 (spatialPart4 w - x₀)‖ := by
              rw [hdecomp]; exact norm_add_le _ _
          _ = |τ - u_init| + ‖spatialPart4 w - x₀‖ := by
              rw [norm_smul, Real.norm_eq_abs, hb0_norm, mul_one, norm_mkSpacetimePt4_zero]
          _ < r_init / 2 + r_init / 2 := add_lt_add h1 h2
          _ = r_init := by ring
      obtain ⟨hmW, hmB⟩ := hr_init_sub hmem
      exact ⟨hmW, hcb_Ueq (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (half_le_self hRZ_pos.le) hmB))⟩
    have hZ_eq : Z_shoot w = Z_max (mkSpacetimePt4 (w 0) (spatialPart4 w)) :=
      hmatch_flow_Zmax (spatialPart4 w)
        ⟨sub_lt_self u_init hδ₀_pos, lt_add_of_pos_right u_init hδ₀_pos⟩ hw_ball (w 0)
        ⟨hw.1, hw.2.1⟩
    rw [mkSpacetimePt4_eta] at hZ_eq
    have hw_W := (hw_ball (w 0) ⟨hw.1, hw.2.1⟩).1
    rw [mkSpacetimePt4_eta] at hw_W
    exact ⟨hw_W, hZ_eq, by rw [hZ_eq, state20Pos_e0State20]⟩
  have hZshoot_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z_shoot U_tall₀ :=
    hZshoot_cd_slab.mono fun w hw => (hUtall₀_sub_Ω hw).1
  have hZshoot_vert : ∀ x ∈ Metric.ball x₀ r₀, ∀ u ∈ Ioo (u_init - δ₀) (uz₀ + δ₀),
      HasDerivAt (fun τ => Z_shoot (mkSpacetimePt4 τ x))
        (geodesicFrameSpray20 (dev.gChart e₀) (Z_shoot (mkSpacetimePt4 u x))) u := by
    intro x hx u hu
    have hw_u : mkSpacetimePt4 u x ∈ U_tall₀ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [mkSpacetimePt4_zero]; exact hu.1
      · rw [mkSpacetimePt4_zero]; exact hu.2
      · rw [spatialPart4_mkSpacetimePt4]; exact hx
    have hd : HasDerivAt (fun τ : ℝ =>
          flow (τ - u_init) (Z_max (mkSpacetimePt4 u_init x)))
        (V_ext (flow (u - u_init) (Z_max (mkSpacetimePt4 u_init x)))) u :=
      (hflow_deriv (u - u_init) (Z_max (mkSpacetimePt4 u_init x))).comp_sub_const u u_init
    have hfn : (fun τ : ℝ => Z_shoot (mkSpacetimePt4 τ x)) =
        fun τ : ℝ => flow (τ - u_init) (Z_max (mkSpacetimePt4 u_init x)) := by
      funext τ; dsimp only [Z_shoot]; rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
    rw [hfn]
    have heq_V : V_ext (Z_shoot (mkSpacetimePt4 u x)) =
        geodesicFrameSpray20 (dev.gChart e₀) (Z_shoot (mkSpacetimePt4 u x)) :=
      hVext_eq _ (hZshoot_in_Ueq _ hw_u)
    change V_ext (flow ((mkSpacetimePt4 u x) 0 - u_init)
      (Z_max (mkSpacetimePt4 u_init (spatialPart4 (mkSpacetimePt4 u x))))) = _ at heq_V
    rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4] at heq_V
    rwa [heq_V] at hd
  -- Abstract `F_shoot` via `obtain ⟨F_shoot, hF_def⟩` so Lean never unfolds `F_shoot` into `State20`!
  obtain ⟨F_shoot, hF_def⟩ : ∃ F_shoot : SpacetimePt4 → SpacetimePt4,
      F_shoot = fun w => state20Pos (Z_shoot w) := ⟨_, rfl⟩
  have hFshoot_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_shoot U_tall₀ := by
    rw [hF_def]; exact state20Pos.contDiff.comp_contDiffOn hZshoot_cd
  have hFshoot_tgt : ∀ w ∈ U_tall₀, F_shoot w ∈ e₀.target := by
    rw [hF_def]; exact hFshoot_in_tgt
  have hsync_at_init : ∀ x ∈ Metric.ball x₀ r₀,
      let w₀ := mkSpacetimePt4 u_init x
      (pullbackSym2Field4 (dev.gChart e₀) (fun w => state20Pos (Z_shoot w))) w₀ 0 0 = -1 ∧
      ∀ i : Fin 3,
        (pullbackSym2Field4 (dev.gChart e₀) (fun w => state20Pos (Z_shoot w))) w₀ 0 (spatialIdx4 i) = 0 := by
    intro x hx
    let w₀ := mkSpacetimePt4 u_init x
    have hw₀_ov : w₀ ∈ syncCyl4 (u_init - δ₀) (u_init + δ₀) x₀ r₀ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [mkSpacetimePt4_zero]; exact sub_lt_self u_init hδ₀_pos
      · rw [mkSpacetimePt4_zero]; exact lt_add_of_pos_right u_init hδ₀_pos
      · rw [spatialPart4_mkSpacetimePt4]; exact hx
    have hev_F : (fun w => state20Pos (Z_shoot w)) =ᶠ[nhds w₀] F_max := by
      filter_upwards [(isOpen_syncCyl4 _ _ _ _).mem_nhds hw₀_ov] with y hy
      exact (hmatch_ov₀ y hy).2.2
    have hJ_eq : jacMatrix4 (fun w => state20Pos (Z_shoot w)) w₀ = jacMatrix4 F_max w₀ := by
      ext μ α
      exact pderivE4_eq_of_eventuallyEq α
        (hev_F.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)
    have hg_eq : pullbackSym2Field4 (dev.gChart e₀) (fun w => state20Pos (Z_shoot w)) w₀ =
        T.g_sync w₀ := by
      rw [hiso_We₀ w₀ (hmatch_ov₀ w₀ hw₀_ov).1, pullbackSym2Field4_eq_matrix_mul,
        pullbackSym2Field4_eq_matrix_mul, hJ_eq, (hmatch_ov₀ w₀ hw₀_ov).2.2]
    have hw₀_sync : w₀ ∈ T.U_sync :=
      S.hP_sub_sync (hmax.hU_sub_P (hmatch_ov₀ w₀ hw₀_ov).1.1)
    obtain ⟨h00, h0i⟩ := T.hg_sync_sync w₀ hw₀_sync
    exact ⟨by rw [hg_eq]; exact h00, fun i => by rw [hg_eq]; exact (h0i i).1⟩
  obtain ⟨hgshoot_sync_raw, _⟩ := synchronous_pullback_of_geodesicFrameSpray20
    e₀.open_target (dev.smooth_g e₀ he₀) (dev.vacuum_g e₀ he₀).lorentzian
    (sub_lt_self u_init hδ₀_pos) (lt_trans hu_init_lt (lt_add_of_pos_right _ hδ₀_pos))
    hZshoot_cd hFshoot_in_tgt hZshoot_vert hsync_at_init
  have hgshoot_sync : ∀ w ∈ U_tall₀,
      pullbackSym2Field4 (dev.gChart e₀) F_shoot w 0 0 = -1 ∧
      ∀ i : Fin 3,
        pullbackSym2Field4 (dev.gChart e₀) F_shoot w 0 (spatialIdx4 i) = 0 ∧
        pullbackSym2Field4 (dev.gChart e₀) F_shoot w (spatialIdx4 i) 0 = 0 := by
    rw [hF_def]; exact hgshoot_sync_raw
  -- Match `F_shoot =ᶠ[nhds (u, x₀)] F_max` for all `u ∈ Ico u_init uz₀`:
  have hF_nhds_on_ray : ∀ u ∈ Ico u_init uz₀,
      F_shoot =ᶠ[nhds (mkSpacetimePt4 u x₀)] F_max := by
    intro u hu
    have hseg_u : ∀ τ ∈ Icc u_init u, mkSpacetimePt4 τ x₀ ∈ W_e₀ ∩ Z_max ⁻¹' U_eq := by
      intro τ hτ
      obtain ⟨hmW, hmB⟩ := hray_ico τ ⟨hτ.1, lt_of_le_of_lt hτ.2 hu.2⟩
      rw [← hZmax_eq_Zray τ ⟨hτ.1, lt_of_le_of_lt hτ.2 hu.2⟩] at hmB
      exact ⟨hmW, hcb_Ueq (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (half_le_self hRZ_pos.le) hmB))⟩
    obtain ⟨δ_u, r_u, hδu_pos, hru_pos, hsub_u⟩ :=
      tube_syncCyl4_around_segment
        (hZmax_cd.continuousOn.isOpen_inter_preimage hWe₀_open hUeq_open) hu.1 hseg_u
    have hw_in_cyl : mkSpacetimePt4 u x₀ ∈ syncCyl4 (u_init - δ_u) (u + δ_u) x₀ r_u := by
      refine ⟨?_, ?_, ?_⟩
      · rw [mkSpacetimePt4_zero]; linarith [hu.1, hδu_pos]
      · rw [mkSpacetimePt4_zero]; linarith [hδu_pos]
      · rw [spatialPart4_mkSpacetimePt4]; exact Metric.mem_ball_self hru_pos
    filter_upwards [(isOpen_syncCyl4 _ _ _ _).mem_nhds hw_in_cyl] with y hy
    have hZ_eq : Z_shoot y = Z_max (mkSpacetimePt4 (y 0) (spatialPart4 y)) :=
      hmatch_flow_Zmax (spatialPart4 y)
        (a_l := u_init - δ_u) (b_r := u + δ_u)
        ⟨sub_lt_self u_init hδu_pos, by linarith [hu.1, hδu_pos]⟩
        (fun τ hτ => hsub_u ⟨hτ.1, hτ.2, hy.2.2⟩)
        (y 0) ⟨hy.1, hy.2.1⟩
    rw [mkSpacetimePt4_eta] at hZ_eq
    rw [hF_def]; dsimp only; rw [hZ_eq, state20Pos_e0State20]
  have hF_μ_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F_shoot w α) U_tall₀ :=
    fun α => (coordCLM4 α).contDiff.comp_contDiffOn hFshoot_cd
  have hgshoot_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pullbackSym2Field4 (dev.gChart e₀) F_shoot w μ ν) U_tall₀ := by
    intro μ ν
    have hfn : (fun w => pullbackSym2Field4 (dev.gChart e₀) F_shoot w μ ν) =
        fun w => ∑ α : Fin 4, ∑ β : Fin 4,
          dev.gChart e₀ (F_shoot w) α β *
            pderivE4 μ (fun y => F_shoot y α) w *
            pderivE4 ν (fun y => F_shoot y β) w := funext fun _ => rfl
    rw [hfn]
    refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
    exact (((dev.smooth_g e₀ he₀ α β).comp hFshoot_cd hFshoot_tgt).mul
      (contDiffOn_infty.mpr fun m =>
        contDiffOn_pderivE4 hUtall₀_open (n := m) ((hF_μ_cd α).of_le (by simp)) μ)).mul
      (contDiffOn_infty.mpr fun m =>
        contDiffOn_pderivE4 hUtall₀_open (n := m) ((hF_μ_cd β).of_le (by simp)) ν)
  have hdet_J_cont : ContinuousOn (fun w => (jacMatrix4 F_shoot w).det) U_tall₀ :=
    (contDiffOn_det4 (n := (⊤ : ℕ∞)) fun μ α =>
      contDiffOn_infty.mpr fun m =>
        contDiffOn_pderivE4 hUtall₀_open (n := m) ((hF_μ_cd μ).of_le (by simp)) α).continuousOn
  have htimePair_cont : ContinuousOn
      (fun w => dotProduct (fun μ => pderivE4 0 (fun q => F_shoot q μ) w)
        ((dev.gChart e₀ (F_shoot w)).mulVec (dev.timeVec e₀ (F_shoot w)))) U_tall₀ := by
    unfold Matrix.mulVec
    unfold dotProduct
    refine continuousOn_finsetSum _ fun μ _ =>
      ((contDiffOn_infty.mpr fun m =>
        contDiffOn_pderivE4 hUtall₀_open (n := m)
          ((hF_μ_cd μ).of_le (by simp)) 0).continuousOn).mul
        (continuousOn_finsetSum _ fun ν _ =>
          (((dev.smooth_g e₀ he₀ μ ν).continuousOn.comp hFshoot_cd.continuousOn hFshoot_tgt)).mul
            ((dev.smooth_timeVec e₀ he₀ ν).continuousOn.comp hFshoot_cd.continuousOn hFshoot_tgt))
  have hgshoot_eq_ray : ∀ u ∈ Ico u_init uz₀,
      pullbackSym2Field4 (dev.gChart e₀) F_shoot (mkSpacetimePt4 u x₀) =
        T.g_sync (mkSpacetimePt4 u x₀) ∧
      (jacMatrix4 F_shoot (mkSpacetimePt4 u x₀)).det ≠ 0 ∧
      dotProduct (fun μ => pderivE4 0 (fun q => F_shoot q μ) (mkSpacetimePt4 u x₀))
        ((dev.gChart e₀ (F_shoot (mkSpacetimePt4 u x₀))).mulVec
          (dev.timeVec e₀ (F_shoot (mkSpacetimePt4 u x₀)))) < 0 := by
    intro u hu
    let w_u := mkSpacetimePt4 u x₀
    have hw_u_W : w_u ∈ W_e₀ := (hray_ico u hu).1
    have hev_u := hF_nhds_on_ray u hu
    have hJ_u : jacMatrix4 F_shoot w_u = jacMatrix4 F_max w_u := by
      ext μ α
      exact pderivE4_eq_of_eventuallyEq α
        (hev_u.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)
    have hF_u : F_shoot w_u = F_max w_u := hev_u.eq_of_nhds
    have hg_u : pullbackSym2Field4 (dev.gChart e₀) F_shoot w_u = T.g_sync w_u := by
      rw [hiso_We₀ w_u hw_u_W, pullbackSym2Field4_eq_matrix_mul,
        pullbackSym2Field4_eq_matrix_mul, hJ_u, hF_u]
    have hdet_u : (jacMatrix4 F_shoot w_u).det ≠ 0 := by
      rw [hJ_u]; exact isUnit_iff_ne_zero.mp (hunit_We₀ w_u hw_u_W)
    have htp_u : dotProduct (fun μ => pderivE4 0 (fun q => F_shoot q μ) w_u)
        ((dev.gChart e₀ (F_shoot w_u)).mulVec (dev.timeVec e₀ (F_shoot w_u))) < 0 := by
      have hv_u : (fun μ => pderivE4 0 (fun q => F_shoot q μ) w_u) =
          (fun μ => pderivE4 0 (fun q => F_max q μ) w_u) := by
        ext μ; exact congrFun (congrFun hJ_u μ) 0
      rw [hv_u, hF_u]
      exact htime_We₀ w_u hw_u_W
    exact ⟨hg_u, hdet_u, htp_u⟩
  have hz₀_Utall₀ : z₀ ∈ U_tall₀ :=
    ⟨by change u_init - δ₀ < uz₀; linarith [hu_init_lt, hδ₀_pos],
     lt_add_of_pos_right uz₀ hδ₀_pos, Metric.mem_ball_self hr₀_pos⟩
  have hline_tend : Tendsto (fun u : ℝ => mkSpacetimePt4 u x₀)
      (nhdsWithin uz₀ (Iio uz₀)) (nhds z₀) := by
    have hcont : Continuous (fun u : ℝ => mkSpacetimePt4 u x₀) := by
      have heq : (fun u : ℝ => mkSpacetimePt4 u x₀) =
          fun u => mkSpacetimePt4 0 x₀ + u • basisE4 0 := by
        funext u; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
    have ht : Tendsto (fun u : ℝ => mkSpacetimePt4 u x₀)
        (nhdsWithin uz₀ (Iio uz₀)) (nhds (mkSpacetimePt4 uz₀ x₀)) :=
      (hcont.tendsto uz₀).mono_left nhdsWithin_le_nhds
    rwa [show mkSpacetimePt4 uz₀ x₀ = z₀ from mkSpacetimePt4_eta z₀] at ht
  have hgshoot_z₀ : pullbackSym2Field4 (dev.gChart e₀) F_shoot z₀ = T.g_sync z₀ := by
    have : NeBot (nhdsWithin uz₀ (Iio uz₀)) := nhdsWithin_Iio_neBot le_rfl
    ext μ ν
    have ht1 : Tendsto (fun u : ℝ =>
        pullbackSym2Field4 (dev.gChart e₀) F_shoot (mkSpacetimePt4 u x₀) μ ν)
        (nhdsWithin uz₀ (Iio uz₀))
        (nhds (pullbackSym2Field4 (dev.gChart e₀) F_shoot z₀ μ ν)) :=
      (((hgshoot_cd μ ν).continuousOn.continuousAt
        (hUtall₀_open.mem_nhds hz₀_Utall₀)).tendsto).comp hline_tend
    have ht2 : Tendsto (fun u : ℝ => T.g_sync (mkSpacetimePt4 u x₀) μ ν)
        (nhdsWithin uz₀ (Iio uz₀)) (nhds (T.g_sync z₀ μ ν)) :=
      (((T.hg_sync_cd μ ν).continuousOn.continuousAt
        (T.hU_sync_open.mem_nhds (S.hP_sub_sync hz₀_P))).tendsto).comp hline_tend
    have hev_eq : (fun u : ℝ =>
        pullbackSym2Field4 (dev.gChart e₀) F_shoot (mkSpacetimePt4 u x₀) μ ν) =ᶠ[
        nhdsWithin uz₀ (Iio uz₀)] fun u : ℝ => T.g_sync (mkSpacetimePt4 u x₀) μ ν := by
      filter_upwards [Ioo_mem_nhdsLT hu_init_lt] with u hu
      rw [(hgshoot_eq_ray u ⟨hu.1.le, hu.2⟩).1]
    exact tendsto_nhds_unique ht1 (ht2.congr' hev_eq.symm)
  have hdet_z₀ : (jacMatrix4 F_shoot z₀).det ≠ 0 := by
    intro h0
    have hg_det := congrArg Matrix.det hgshoot_z₀
    rw [pullbackSym2Field4_eq_matrix_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, h0, zero_mul, zero_mul] at hg_det
    exact (T.hg_sync_vac.lorentzian.det_neg z₀ (S.hP_sub_sync hz₀_P)).ne hg_det.symm
  -- At `z₀`, `pderivE4 0 (F_shoot · μ) z₀ = v_lim μ` by continuity of `pderivE4 0 (F_shoot · μ)` along `u ↑ uz₀`!
  have htp_z₀ : dotProduct (fun μ => pderivE4 0 (fun q => F_shoot q μ) z₀)
      ((dev.gChart e₀ (F_shoot z₀)).mulVec (dev.timeVec e₀ (F_shoot z₀))) < 0 := by
    have : NeBot (nhdsWithin uz₀ (Iio uz₀)) := nhdsWithin_Iio_neBot le_rfl
    have hF_z₀ : F_shoot z₀ = e₀ m₀ := by
      rw [hF_def]; change state20Pos (flow (uz₀ - u_init) (Z_max (mkSpacetimePt4 u_init x₀))) = e₀ m₀
      rw [hflow_at_z₀, state20Pos_e0State20]
    have hv_z₀ : ∀ μ : Fin 4, pderivE4 0 (fun q => F_shoot q μ) z₀ = v_lim μ := by
      intro μ
      have hp_cont : ContinuousAt (pderivE4 0 (fun q => F_shoot q μ)) z₀ :=
        ((contDiffOn_infty.mpr fun m =>
          contDiffOn_pderivE4 hUtall₀_open (n := m) ((hF_μ_cd μ).of_le (by simp)) 0).continuousOn).continuousAt
          (hUtall₀_open.mem_nhds hz₀_Utall₀)
      have ht1 : Tendsto (fun u : ℝ => pderivE4 0 (fun q => F_shoot q μ) (mkSpacetimePt4 u x₀))
          (nhdsWithin uz₀ (Iio uz₀)) (nhds (pderivE4 0 (fun q => F_shoot q μ) z₀)) :=
        hp_cont.tendsto.comp hline_tend
      have hev_v : (fun u : ℝ => pderivE4 0 (fun q => F_shoot q μ) (mkSpacetimePt4 u x₀)) =ᶠ[
          nhdsWithin uz₀ (Iio uz₀)]
          fun u : ℝ => deriv (fun τ => e₀ (σ₀ τ) μ) u := by
        filter_upwards [Ioo_mem_nhdsLT hu_init_lt] with u hu
        have hev_u := hF_nhds_on_ray u ⟨hu.1.le, hu.2⟩
        have h1 : pderivE4 0 (fun q => F_shoot q μ) (mkSpacetimePt4 u x₀) =
            pderivE4 0 (fun q => F_max q μ) (mkSpacetimePt4 u x₀) :=
          pderivE4_eq_of_eventuallyEq 0
            (hev_u.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)
        have h2 := hZmax_eq_Zray u ⟨hu.1.le, hu.2⟩
        have h3 := congrArg (fun Z => state20Frame Z 0 μ) h2
        simp only [Z_max, Z_ray, state20Frame_e0State20_zero] at h3
        exact h1.trans h3
      exact tendsto_nhds_unique ht1 ((tendsto_pi_nhds.mp hv_tend μ).congr' hev_v.symm)
    rw [show (fun μ => pderivE4 0 (fun q => F_shoot q μ) z₀) = v_lim from funext hv_z₀, hF_z₀]
    exact htp_neg
  -- Shrink open tubes `U_up` around `[u_init, uz₀] × {x₀}` and `U_low` around `[u_bot₀, u_init] × {x₀}`:
  let Ω_up : Set SpacetimePt4 :=
    {w ∈ U_tall₀ ∩ S.P |
      (jacMatrix4 F_shoot w).det ≠ 0 ∧
      dotProduct (fun μ => pderivE4 0 (fun q => F_shoot q μ) w)
        ((dev.gChart e₀ (F_shoot w)).mulVec (dev.timeVec e₀ (F_shoot w))) < 0}
  have hΩ_up_open : IsOpen Ω_up := by
    have h1 : IsOpen {w ∈ U_tall₀ | (jacMatrix4 F_shoot w).det ≠ 0} :=
      hdet_J_cont.isOpen_inter_preimage hUtall₀_open isOpen_ne
    have h2 : IsOpen {w ∈ U_tall₀ |
        dotProduct (fun μ => pderivE4 0 (fun q => F_shoot q μ) w)
          ((dev.gChart e₀ (F_shoot w)).mulVec (dev.timeVec e₀ (F_shoot w))) < 0} :=
      htimePair_cont.isOpen_inter_preimage hUtall₀_open (isOpen_Iio' (0 : ℝ))
    have heq_set : Ω_up =
        ({w ∈ U_tall₀ | (jacMatrix4 F_shoot w).det ≠ 0} ∩
         {w ∈ U_tall₀ |
           dotProduct (fun μ => pderivE4 0 (fun q => F_shoot q μ) w)
             ((dev.gChart e₀ (F_shoot w)).mulVec (dev.timeVec e₀ (F_shoot w))) < 0}) ∩ S.P := by
      ext w
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨hU, hP⟩, hd, ht⟩; exact ⟨⟨⟨hU, hd⟩, ⟨hU, ht⟩⟩, hP⟩
      · rintro ⟨⟨⟨hU, hd⟩, ⟨_, ht⟩⟩, hP⟩; exact ⟨⟨hU, hP⟩, hd, ht⟩
    rw [heq_set]
    exact (h1.inter h2).inter S.hP_open
  have hseg_Ωup : ∀ u ∈ Icc u_init uz₀, mkSpacetimePt4 u x₀ ∈ Ω_up := by
    intro u hu
    have hw_Utall : mkSpacetimePt4 u x₀ ∈ U_tall₀ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [mkSpacetimePt4_zero]; linarith [hu.1, hδ₀_pos]
      · rw [mkSpacetimePt4_zero]; linarith [hu.2, hδ₀_pos]
      · rw [spatialPart4_mkSpacetimePt4]; exact Metric.mem_ball_self hr₀_pos
    have hw_P : mkSpacetimePt4 u x₀ ∈ S.P :=
      S.hvert_down_P z₀ hz₀_P u
        ⟨by linarith [S.hu_base_lt_slice, S.hu_slice_neg, hu_init_gt, hu.1], hu.2⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · rw [show mkSpacetimePt4 uz₀ x₀ = z₀ from mkSpacetimePt4_eta z₀]
      exact ⟨⟨hz₀_Utall₀, hz₀_P⟩, hdet_z₀, htp_z₀⟩
    · obtain ⟨_, hdet_u, htp_u⟩ := hgshoot_eq_ray u ⟨hu.1, hlt⟩
      exact ⟨⟨hw_Utall, hw_P⟩, hdet_u, htp_u⟩
  obtain ⟨δ_up, r_up, hδ_up_pos, hr_up_pos, hsub_Ωup⟩ :=
    tube_syncCyl4_around_segment hΩ_up_open hu_init_lt.le hseg_Ωup
  have hubot_lt_init : u_bot₀ < u_init := by
    linarith [hu_bot_lt_slice, S.hu_slice_neg, hu_init_gt]
  obtain ⟨δ_low, r_low, hδ_low_pos, hr_low_pos, hsub_low⟩ :=
    tube_syncCyl4_around_segment hmax.hU_open hubot_lt_init.le
      (fun u hu => hvert_in_max u ⟨lt_of_lt_of_le hu_bot_gt_base hu.1, lt_of_le_of_lt hu.2 hu_init_lt⟩)
  let δ_cyl : ℝ := min δ₀ (min δ_up δ_low)
  let r_cyl : ℝ := min r₀ (min r_up r_low)
  have hδ_cyl_pos : 0 < δ_cyl := lt_min hδ₀_pos (lt_min hδ_up_pos hδ_low_pos)
  have hr_cyl_pos : 0 < r_cyl := lt_min hr₀_pos (lt_min hr_up_pos hr_low_pos)
  have hUup_sub_Ωup : syncCyl4 (u_init - δ_cyl) (uz₀ + δ_cyl) x₀ r_cyl ⊆ Ω_up := fun w hw => by
    apply hsub_Ωup
    have hd : δ_cyl ≤ δ_up := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr : r_cyl ≤ r_up := le_trans (min_le_right _ _) (min_le_left _ _)
    exact ⟨lt_of_le_of_lt (by linarith) hw.1,
      lt_of_lt_of_le hw.2.1 (by linarith), Metric.ball_subset_ball hr hw.2.2⟩
  have hUlow_sub_max : syncCyl4 u_bot₀ (u_init + δ_cyl) x₀ r_cyl ⊆ maxSyncDomain4 S := fun w hw => by
    apply hsub_low
    have hd : δ_cyl ≤ δ_low := le_trans (min_le_right _ _) (min_le_right _ _)
    have hr : r_cyl ≤ r_low := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨lt_trans (sub_lt_self u_bot₀ hδ_low_pos) hw.1,
      lt_of_lt_of_le hw.2.1 (by linarith), Metric.ball_subset_ball hr hw.2.2⟩
  have hd0_le : δ_cyl ≤ (u_init - S.u_slice / 2) / 2 :=
    le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨u_init, δ_cyl, r_cyl, F_shoot, hu_init_gt, hu_init_lt, hδ_cyl_pos, hr_cyl_pos,
    by linarith [hu_bot_lt_slice, S.hu_slice_neg, hu_init_gt, hd0_le],
    hUlow_sub_max, fun w hw => (hUup_sub_Ωup hw).1.2,
    hFshoot_cd.mono fun w hw => (hUup_sub_Ωup hw).1.1,
    fun w hw => hFshoot_tgt w (hUup_sub_Ωup hw).1.1,
    fun w hw => isUnit_iff_ne_zero.mpr (hUup_sub_Ωup hw).2.1,
    fun w hw => (hUup_sub_Ωup hw).2.2,
    fun w hw => hgshoot_sync w (hUup_sub_Ωup hw).1.1,
    fun w ⟨hw_l, hw_u⟩ => ?_⟩
  have hd : δ_cyl ≤ δ₀ := min_le_left _ _
  have hr : r_cyl ≤ r₀ := min_le_left _ _
  have hm := hmatch_ov₀ w
    ⟨lt_of_le_of_lt (by linarith) hw_u.1,
     lt_of_lt_of_le hw_l.2.1 (by linarith),
     Metric.ball_subset_ball hr hw_l.2.2⟩
  refine ⟨hm.1, ?_⟩
  rw [hF_def]; exact hm.2.2

/-- **Existence of a `LocalBoundaryCylExt4` Around Every Point of `S.truncSyncPast4 p`
(`exists_localBoundaryCylExt4`)**. -/
lemma exists_localBoundaryCylExt4
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    {p : SpacetimePt4} (hp_P : p ∈ S.P) (hp_not_max : p ∉ maxSyncDomain4 S)
    {p' : M} {z_seq : ℕ → SpacetimePt4}
    (hz_max : ∀ n, z_seq n ∈ maxSyncDomain4 S)
    (hz_tend : Tendsto z_seq atTop (nhds p))
    (hψ_tend : Tendsto (fun n => maxSyncMap4 S (z_seq n)) atTop (nhds p'))
    {z₀ : SpacetimePt4} (hz₀ : z₀ ∈ S.truncSyncPast4 p) :
    Nonempty (LocalBoundaryCylExt4 S z₀) := by
  have hmax : SyncPastLocalIsometry4 S (maxSyncDomain4 S) (maxSyncMap4 S) :=
    (syncPastLocalIsometry4_max hR hΛ S).1
  have hz₀_P : z₀ ∈ S.P := S.htruncPast_sub_P p hp_P hz₀
  have huz₀_ge : S.u_slice ≤ z₀ 0 := by
    have hz₀' := hz₀; rw [S.htruncPast_def p] at hz₀'; exact hz₀'.2.1
  let u_bot₀ : ℝ := (S.u_base + S.u_slice) / 2
  have hu_bot_gt_base : S.u_base < u_bot₀ := by dsimp only [u_bot₀]; linarith [S.hu_base_lt_slice]
  have hu_bot_lt_slice : u_bot₀ < S.u_slice := by dsimp only [u_bot₀]; linarith [S.hu_base_lt_slice]
  let x₀ := spatialPart4 z₀
  by_cases hz₀_max : z₀ ∈ maxSyncDomain4 S
  · -- Case A: `z₀ ∈ maxSyncDomain4 S`.
    have hseg_max : ∀ u ∈ Icc u_bot₀ (z₀ 0), mkSpacetimePt4 u x₀ ∈ maxSyncDomain4 S := fun u hu =>
      hmax.vert_down_and_truncPast_sub.1 z₀ hz₀_max u ⟨lt_of_lt_of_le hu_bot_gt_base hu.1, hu.2⟩
    obtain ⟨δ, r, hδ_pos, hr_pos, hsub_max⟩ :=
      tube_syncCyl4_around_segment hmax.hU_open (le_trans hu_bot_lt_slice.le huz₀_ge) hseg_max
    let Cyl := syncCyl4 u_bot₀ (z₀ 0 + δ) x₀ r
    have hCyl_sub_max : Cyl ⊆ maxSyncDomain4 S := fun w hw =>
      hsub_max ⟨lt_trans (sub_lt_self u_bot₀ hδ_pos) hw.1, hw.2.1, hw.2.2⟩
    have hCyl_sub_P : Cyl ⊆ S.P := Subset.trans hCyl_sub_max hmax.hU_sub_P
    have hCyl_sub_sync : Cyl ⊆ T.U_sync := Subset.trans hCyl_sub_P S.hP_sub_sync
    have hCyl_open : IsOpen Cyl := isOpen_syncCyl4 _ _ _ _
    refine ⟨{
      u_top := z₀ 0 + δ
      r_x := r
      hu_top_gt := lt_add_of_pos_right _ hδ_pos
      hr_x_pos := hr_pos
      Cyl := Cyl
      hCyl_def := rfl
      hCyl_sub_P := hCyl_sub_P
      Ψ := maxSyncMap4 S
      g_loc := T.g_sync
      hg_cd := fun μ ν => (T.hg_sync_cd μ ν).mono hCyl_sub_sync
      hg_vac := T.hg_sync_vac.mono_set hCyl_sub_sync
      hg_sync := fun w hw => T.hg_sync_sync w (hCyl_sub_sync hw)
      heq_low := fun _ _ _ => ⟨rfl, rfl⟩
      hchart_iso := fun w hw => by
        obtain ⟨e, V₁, he, hV₁_open, hw_V₁, _, hmaps₁, hcd₁, hiso₁, htime₁⟩ :=
          hmax.hchart_iso w (hCyl_sub_max hw)
        refine ⟨e, V₁ ∩ Cyl, he, hV₁_open.inter hCyl_open, ⟨hw_V₁, hw⟩, Set.inter_subset_right,
          fun y hy => hmaps₁ hy.1, hcd₁.mono Set.inter_subset_left,
          fun y hy => hiso₁ y hy.1, fun y hy => htime₁ y hy.1⟩
    }⟩
  · -- Case B: `z₀ ∉ maxSyncDomain4 S` — glue `U_low` with the forward-shot cap `U_up`!
    obtain ⟨huz₀_gt, hvert_in_max, m₀, e₀, v_lim, he₀, hm₀_src, hm₀_tend, he₀_tend, hv_tend, htp_neg⟩ :=
      boundary_vertical_ray_limit hR hΛ S hp_P hp_not_max hz_max hz_tend hψ_tend hz₀ hz₀_max
    obtain ⟨u_init, δ_cyl, r_cyl, F_shoot, hu_init_gt, hu_init_lt, hδ_pos, hr_pos,
      hubot_lt_up, hUlow_sub_max, hUup_sub_P, hF_cd, hF_tgt, hF_unit, hF_tp, hF_sync, hov_match⟩ :=
      exists_forward_shot_sync_cap hR hΛ S hz₀_P huz₀_gt hvert_in_max he₀ hm₀_src
        hm₀_tend he₀_tend hv_tend htp_neg
    let U_low := syncCyl4 u_bot₀ (u_init + δ_cyl) x₀ r_cyl
    let U_up := syncCyl4 (u_init - δ_cyl) (z₀ 0 + δ_cyl) x₀ r_cyl
    let Cyl := syncCyl4 u_bot₀ (z₀ 0 + δ_cyl) x₀ r_cyl
    have hUlow_open : IsOpen U_low := isOpen_syncCyl4 _ _ _ _
    have hUup_open : IsOpen U_up := isOpen_syncCyl4 _ _ _ _
    have hCyl_union : Cyl = U_low ∪ U_up := by
      ext w
      refine ⟨fun hw => ?_, fun hw => ?_⟩
      · by_cases hlt : w 0 < u_init + δ_cyl
        · exact Or.inl ⟨hw.1, hlt, hw.2.2⟩
        · exact Or.inr ⟨by linarith [not_lt.mp hlt, hδ_pos], hw.2.1, hw.2.2⟩
      · rcases hw with hw | hw
        · exact ⟨hw.1, lt_trans hw.2.1 (by linarith [hu_init_lt]), hw.2.2⟩
        · exact ⟨lt_trans hubot_lt_up hw.1, hw.2.1, hw.2.2⟩
    have hCyl_sub_P : Cyl ⊆ S.P := by
      rw [hCyl_union]
      exact Set.union_subset (Subset.trans hUlow_sub_max hmax.hU_sub_P) hUup_sub_P
    obtain ⟨ _, hcd_We₀, hiso_We₀, _, _, _⟩ := hmax.chart_preimage_props he₀
    let g_shoot : Sym2Field4 := pullbackSym2Field4 (dev.gChart e₀) F_shoot
    have hov_eq : ∀ w ∈ U_low ∩ U_up,
        e₀.symm (F_shoot w) = maxSyncMap4 S w ∧ g_shoot w = T.g_sync w := by
      intro w hw
      obtain ⟨hw_W, hF_eq⟩ := hov_match w hw
      have hψ_eq : e₀.symm (F_shoot w) = maxSyncMap4 S w := by
        rw [hF_eq]; exact e₀.left_inv hw_W.2
      have hev_F : F_shoot =ᶠ[nhds w] (e₀ ∘ maxSyncMap4 S) := by
        filter_upwards [(hUlow_open.inter hUup_open).mem_nhds hw] with y hy
        exact (hov_match y hy).2
      have hJ : jacMatrix4 F_shoot w = jacMatrix4 (e₀ ∘ maxSyncMap4 S) w := by
        ext μ α
        exact pderivE4_eq_of_eventuallyEq α
          (hev_F.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)
      have hg_eq : g_shoot w = T.g_sync w := by
        dsimp only [g_shoot]
        rw [hiso_We₀ w hw_W, pullbackSym2Field4_eq_matrix_mul,
          pullbackSym2Field4_eq_matrix_mul, hJ]
        dsimp only [Function.comp_apply]; rw [hF_eq]
      exact ⟨hψ_eq, hg_eq⟩
    let Ψ : SpacetimePt4 → M := fun w =>
      if w 0 < u_init + δ_cyl / 2 then maxSyncMap4 S w else e₀.symm (F_shoot w)
    let g_loc : Sym2Field4 := fun w =>
      if w 0 < u_init + δ_cyl / 2 then T.g_sync w else g_shoot w
    have hlow_eq : ∀ w ∈ U_low, Ψ w = maxSyncMap4 S w ∧ g_loc w = T.g_sync w := by
      intro w hw
      dsimp only [Ψ, g_loc]
      split_ifs with hlt
      · exact ⟨rfl, rfl⟩
      · have hw_up : w ∈ U_up :=
          ⟨by linarith [not_lt.mp hlt, hδ_pos],
           lt_trans hw.2.1 (by linarith [hu_init_lt]), hw.2.2⟩
        exact hov_eq w ⟨hw, hw_up⟩
    have hup_eq : ∀ w ∈ U_up, Ψ w = e₀.symm (F_shoot w) ∧ g_loc w = g_shoot w := by
      intro w hw
      dsimp only [Ψ, g_loc]
      split_ifs with hlt
      · have hw_low : w ∈ U_low :=
          ⟨lt_trans hubot_lt_up hw.1, lt_trans hlt (by linarith [hδ_pos]), hw.2.2⟩
        exact ⟨(hov_eq w ⟨hw_low, hw⟩).1.symm, (hov_eq w ⟨hw_low, hw⟩).2.symm⟩
      · exact ⟨rfl, rfl⟩
    have hF_μ_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => F_shoot w α) U_up :=
      fun α => (coordCLM4 α).contDiff.comp_contDiffOn hF_cd
    have hgshoot_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g_shoot w μ ν) U_up := by
      intro μ ν
      have hfn : (fun w => g_shoot w μ ν) =
          fun w => ∑ α : Fin 4, ∑ β : Fin 4,
            dev.gChart e₀ (F_shoot w) α β *
              pderivE4 μ (fun y => F_shoot y α) w *
              pderivE4 ν (fun y => F_shoot y β) w := funext fun _ => rfl
      rw [hfn]
      refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
      exact (((dev.smooth_g e₀ he₀ α β).comp hF_cd hF_tgt).mul
        (contDiffOn_infty.mpr fun m =>
          contDiffOn_pderivE4 hUup_open (n := m) ((hF_μ_cd α).of_le (by simp)) μ)).mul
        (contDiffOn_infty.mpr fun m =>
          contDiffOn_pderivE4 hUup_open (n := m) ((hF_μ_cd β).of_le (by simp)) ν)
    have hgshoot_vac : SatisfiesEinsteinVacuum4 g_shoot U_up :=
      satisfiesEinsteinVacuum4_pullback e₀.open_target hUup_open
        (fun α β => (dev.smooth_g e₀ he₀ α β).of_le (by simp))
        (dev.vacuum_g e₀ he₀)
        (fun μ => (hF_μ_cd μ).of_le (by simp)) hF_tgt hF_unit
    refine ⟨{
      u_top := z₀ 0 + δ_cyl
      r_x := r_cyl
      hu_top_gt := lt_add_of_pos_right _ hδ_pos
      hr_x_pos := hr_pos
      Cyl := Cyl
      hCyl_def := rfl
      hCyl_sub_P := hCyl_sub_P
      Ψ := Ψ
      g_loc := g_loc
      hg_cd := fun μ ν w hw => by
        rw [hCyl_union] at hw
        rcases hw with hw | hw
        · have hev : (fun y => g_loc y μ ν) =ᶠ[nhds w] fun y => T.g_sync y μ ν := by
            filter_upwards [hUlow_open.mem_nhds hw] with y hy; rw [(hlow_eq y hy).2]
          exact (((T.hg_sync_cd μ ν).contDiffAt
            (T.hU_sync_open.mem_nhds (S.hP_sub_sync (hmax.hU_sub_P (hUlow_sub_max hw))))).congr_of_eventuallyEq hev).contDiffWithinAt
        · have hev : (fun y => g_loc y μ ν) =ᶠ[nhds w] fun y => g_shoot y μ ν := by
            filter_upwards [hUup_open.mem_nhds hw] with y hy; rw [(hup_eq y hy).2]
          exact (((hgshoot_cd μ ν).contDiffAt (hUup_open.mem_nhds hw)).congr_of_eventuallyEq hev).contDiffWithinAt
      hg_vac := {
        lorentzian := {
          symm := fun w hw => by
            rw [hCyl_union] at hw
            rcases hw with hw | hw
            · rw [(hlow_eq w hw).2]
              exact T.hg_sync_vac.lorentzian.symm w (S.hP_sub_sync (hmax.hU_sub_P (hUlow_sub_max hw)))
            · rw [(hup_eq w hw).2]; exact hgshoot_vac.lorentzian.symm w hw
          det_neg := fun w hw => by
            rw [hCyl_union] at hw
            rcases hw with hw | hw
            · rw [(hlow_eq w hw).2]
              exact T.hg_sync_vac.lorentzian.det_neg w (S.hP_sub_sync (hmax.hU_sub_P (hUlow_sub_max hw)))
            · rw [(hup_eq w hw).2]; exact hgshoot_vac.lorentzian.det_neg w hw
          exists_timelike := fun w hw => by
            rw [hCyl_union] at hw
            rcases hw with hw | hw
            · rw [(hlow_eq w hw).2]
              exact T.hg_sync_vac.lorentzian.exists_timelike w (S.hP_sub_sync (hmax.hU_sub_P (hUlow_sub_max hw)))
            · rw [(hup_eq w hw).2]; exact hgshoot_vac.lorentzian.exists_timelike w hw
          spatial_posDef := fun w hw => by
            rw [hCyl_union] at hw
            rcases hw with hw | hw
            · rw [(hlow_eq w hw).2]
              exact T.hg_sync_vac.lorentzian.spatial_posDef w (S.hP_sub_sync (hmax.hU_sub_P (hUlow_sub_max hw)))
            · rw [(hup_eq w hw).2]; exact hgshoot_vac.lorentzian.spatial_posDef w hw
        }
        ricci_eq_zero := fun w hw c b => by
          rw [hCyl_union] at hw
          rcases hw with hw | hw
          · have hev : g_loc =ᶠ[nhds w] T.g_sync := by
              filter_upwards [hUlow_open.mem_nhds hw] with y hy using (hlow_eq y hy).2
            rw [ricci4_eq_of_eventuallyEq hev c b]
            exact T.hg_sync_vac.ricci_eq_zero w (S.hP_sub_sync (hmax.hU_sub_P (hUlow_sub_max hw))) c b
          · have hev : g_loc =ᶠ[nhds w] g_shoot := by
              filter_upwards [hUup_open.mem_nhds hw] with y hy using (hup_eq y hy).2
            rw [ricci4_eq_of_eventuallyEq hev c b]
            exact hgshoot_vac.ricci_eq_zero w hw c b
      }
      hg_sync := fun w hw => by
        rw [hCyl_union] at hw
        rcases hw with hw | hw
        · rw [(hlow_eq w hw).2]
          exact T.hg_sync_sync w (S.hP_sub_sync (hmax.hU_sub_P (hUlow_sub_max hw)))
        · rw [(hup_eq w hw).2]; exact hF_sync w hw
      heq_low := fun w hw hle =>
        hlow_eq w ⟨hw.1, by linarith [hle, hu_init_gt, hδ_pos], hw.2.2⟩
      hchart_iso := fun w hw => by
        rw [hCyl_union] at hw
        rcases hw with hw | hw
        · obtain ⟨e, V₁, he, hV₁_open, hw_V₁, _, hmaps₁, hcd₁, hiso₁, htime₁⟩ :=
            hmax.hchart_iso w (hUlow_sub_max hw)
          let V := V₁ ∩ U_low
          have hV_open : IsOpen V := hV₁_open.inter hUlow_open
          have hev_V : ∀ y ∈ V, (e ∘ Ψ) =ᶠ[nhds y] (e ∘ maxSyncMap4 S) := fun y hy => by
            filter_upwards [hV_open.mem_nhds hy] with z hz
            dsimp only [Function.comp_apply]; rw [(hlow_eq z hz.2).1]
          refine ⟨e, V, he, hV_open, ⟨hw_V₁, hw⟩,
            Subset.trans Set.inter_subset_right (by rw [hCyl_union]; exact Set.subset_union_left),
            fun y hy => by rw [(hlow_eq y hy.2).1]; exact hmaps₁ hy.1,
            (hcd₁.mono Set.inter_subset_left).congr
              (fun y hy => by dsimp only [Function.comp_apply]; rw [(hlow_eq y hy.2).1]),
            fun y hy => ?_, fun y hy => ?_⟩
          · rw [(hlow_eq y hy.2).2, hiso₁ y hy.1,
              pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul]
            have hJ : jacMatrix4 (e ∘ maxSyncMap4 S) y = jacMatrix4 (e ∘ Ψ) y := by
              ext μ α
              exact pderivE4_eq_of_eventuallyEq α
                ((hev_V y hy).symm.mono fun z hz => congrFun (congrArg WithLp.ofLp hz) μ)
            rw [hJ]; dsimp only [Function.comp_apply]; rw [(hlow_eq y hy.2).1]
          · have hv : (fun μ => pderivE4 0 (fun q => e (Ψ q) μ) y) =
                (fun μ => pderivE4 0 (fun q => e (maxSyncMap4 S q) μ) y) := by
              ext μ
              exact pderivE4_eq_of_eventuallyEq 0
                ((hev_V y hy).mono fun z hz => congrFun (congrArg WithLp.ofLp hz) μ)
            rw [hv, (hlow_eq y hy.2).1]; exact htime₁ y hy.1
        · have he₀_Ψ : ∀ y ∈ U_up, (e₀ ∘ Ψ) y = F_shoot y := fun y hy => by
            dsimp only [Function.comp_apply]; rw [(hup_eq y hy).1]; exact e₀.right_inv (hF_tgt y hy)
          have hev_U : ∀ y ∈ U_up, (e₀ ∘ Ψ) =ᶠ[nhds y] F_shoot := fun y hy => by
            filter_upwards [hUup_open.mem_nhds hy] with z hz using he₀_Ψ z hz
          refine ⟨e₀, U_up, he₀, hUup_open, hw,
            by rw [hCyl_union]; exact Set.subset_union_right,
            fun y hy => by rw [(hup_eq y hy).1]; exact e₀.map_target (hF_tgt y hy),
            hF_cd.congr he₀_Ψ,
            fun y hy => ?_, fun y hy => ?_⟩
          · rw [(hup_eq y hy).2]
            dsimp only [g_shoot]
            rw [pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul]
            have hJ : jacMatrix4 F_shoot y = jacMatrix4 (e₀ ∘ Ψ) y := by
              ext μ α
              exact pderivE4_eq_of_eventuallyEq α
                ((hev_U y hy).symm.mono fun z hz => congrFun (congrArg WithLp.ofLp hz) μ)
            rw [hJ, he₀_Ψ y hy]
          · have hv : (fun μ => pderivE4 0 (fun q => e₀ (Ψ q) μ) y) =
                (fun μ => pderivE4 0 (fun q => F_shoot q μ) y) := by
              ext μ
              exact pderivE4_eq_of_eventuallyEq 0
                ((hev_U y hy).mono fun z hz => congrFun (congrArg WithLp.ofLp hz) μ)
            rw [hv, show e₀ (Ψ y) = F_shoot y from he₀_Ψ y hy]
            exact hF_tp y hy
    }⟩

/-- **Exclusion of Paired Boundary Limits on `maxSyncDomain4 S`
(`no_paired_boundary_limit_on_U_max`)**:
There is no boundary point `p ∈ S.P \ maxSyncDomain4 S` and sequence `z_seq n ∈ maxSyncDomain4 S`
such that `z_seq n → p` in `S.P` while `maxSyncMap4 S (z_seq n) → p'` in `M`. -/
theorem no_paired_boundary_limit_on_U_max
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    {p : SpacetimePt4} (hp_P : p ∈ S.P) (hp_not_max : p ∉ maxSyncDomain4 S)
    {p' : M} {z_seq : ℕ → SpacetimePt4}
    (hz_max : ∀ n, z_seq n ∈ maxSyncDomain4 S)
    (hz_tend : Tendsto z_seq atTop (nhds p))
    (hψ_tend : Tendsto (fun n => maxSyncMap4 S (z_seq n)) atTop (nhds p')) :
    False := by
  have hmax : SyncPastLocalIsometry4 S (maxSyncDomain4 S) (maxSyncMap4 S) :=
    (syncPastLocalIsometry4_max hR hΛ S).1
  have hp_u_gt : S.u_slice / 2 < p 0 := by
    by_contra hle
    exact hp_not_max (hmax.hP_old_sub (S.hlow_in_P_old p hp_P (not_lt.mp hle)))
  have hp_gt_slice : S.u_slice < p 0 := by linarith [S.hu_slice_neg, hp_u_gt]
  have hp_self_trunc : ∀ z ∈ S.P, S.u_slice ≤ z 0 → z ∈ S.truncSyncPast4 z := by
    intro z hz huz
    rw [S.htruncPast_def z]
    refine ⟨hz, huz, le_rfl, fun _ => spatialPart4 z, ?_, rfl, rfl⟩
    refine ⟨le_rfl, fun u hu => ?_, (LipschitzWith.const' _).lipschitzOnWith, ?_⟩
    · have hu_eq : u = z 0 := le_antisymm hu.2 hu.1
      rw [hu_eq, mkSpacetimePt4_eta]; exact hz
    · refine Eventually.of_forall fun r hr => (lt_irrefl (z 0) (lt_trans hr.1 hr.2)).elim
  -- Step 1: Cover compact `S.truncSyncPast4 p` by finitely many `LocalBoundaryCylExt4` cylinders.
  let E : ∀ z : S.truncSyncPast4 p, LocalBoundaryCylExt4 S z.1 :=
    fun z => Classical.choice
      (exists_localBoundaryCylExt4 hR hΛ S hp_P hp_not_max hz_max hz_tend hψ_tend z.2)
  have hcov : S.truncSyncPast4 p ⊆ ⋃ z : S.truncSyncPast4 p, (E z).Cyl := by
    intro z hz
    have huz : S.u_slice ≤ z 0 := by
      have hz' := hz; rw [S.htruncPast_def p] at hz'; exact hz'.2.1
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, (E ⟨z, hz⟩).mem_center huz⟩
  obtain ⟨F_cov, hF_cov⟩ := (S.htruncPast_compact p hp_P).elim_finite_subcover
    (fun z : S.truncSyncPast4 p => (E z).Cyl) (fun z => (E z).isOpen_Cyl) hcov
  let W_open : Set SpacetimePt4 := ⋃ z ∈ F_cov, (E z).Cyl
  have hW_open : IsOpen W_open := isOpen_biUnion fun z _ => (E z).isOpen_Cyl
  have hW_sub_P : W_open ⊆ S.P := iUnion₂_subset fun z _ => (E z).hCyl_sub_P
  -- Glue `(Ψ_geo, g₂)` on `W_open`:
  classical
  let Ψ_geo : SpacetimePt4 → M := fun w =>
    if hw : ∃ z ∈ F_cov, w ∈ (E z).Cyl then
      (E (Classical.choose hw)).Ψ w
    else
      maxSyncMap4 S w
  let g₂ : Sym2Field4 := fun w =>
    if hw : ∃ z ∈ F_cov, w ∈ (E z).Cyl then
      (E (Classical.choose hw)).g_loc w
    else
      T.g_sync w
  have hglue_eq : ∀ z ∈ F_cov, ∀ w ∈ (E z).Cyl,
      Ψ_geo w = (E z).Ψ w ∧ g₂ w = (E z).g_loc w := by
    intro z hzF w hw
    have hex : ∃ z' ∈ F_cov, w ∈ (E z').Cyl := ⟨z, hzF, hw⟩
    dsimp only [Ψ_geo, g₂]
    simp only [hex, ↓reduceDIte]
    obtain ⟨_, hmem'⟩ := Classical.choose_spec hex
    exact (E (Classical.choose hex)).eq_on_inter (E z) w ⟨hmem', hw⟩
  have hg₂_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => g₂ w μ ν) W_open := by
    intro μ ν w hw
    rcases mem_iUnion₂.mp hw with ⟨z, hzF, hw_z⟩
    have hev : (fun y => g₂ y μ ν) =ᶠ[nhds w] fun y => (E z).g_loc y μ ν := by
      filter_upwards [(E z).isOpen_Cyl.mem_nhds hw_z] with y hy using
        congrFun (congrFun (hglue_eq z hzF y hy).2 μ) ν
    exact ((((E z).hg_cd μ ν).contDiffAt ((E z).isOpen_Cyl.mem_nhds hw_z)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hg₂_vac : SatisfiesEinsteinVacuum4 g₂ W_open := {
    lorentzian := {
      symm := fun w hw => by
        rcases mem_iUnion₂.mp hw with ⟨z, hzF, hw_z⟩
        rw [(hglue_eq z hzF w hw_z).2]; exact (E z).hg_vac.lorentzian.symm w hw_z
      det_neg := fun w hw => by
        rcases mem_iUnion₂.mp hw with ⟨z, hzF, hw_z⟩
        rw [(hglue_eq z hzF w hw_z).2]; exact (E z).hg_vac.lorentzian.det_neg w hw_z
      exists_timelike := fun w hw => by
        rcases mem_iUnion₂.mp hw with ⟨z, hzF, hw_z⟩
        rw [(hglue_eq z hzF w hw_z).2]; exact (E z).hg_vac.lorentzian.exists_timelike w hw_z
      spatial_posDef := fun w hw => by
        rcases mem_iUnion₂.mp hw with ⟨z, hzF, hw_z⟩
        rw [(hglue_eq z hzF w hw_z).2]; exact (E z).hg_vac.lorentzian.spatial_posDef w hw_z
    }
    ricci_eq_zero := fun w hw c b => by
      rcases mem_iUnion₂.mp hw with ⟨z, hzF, hw_z⟩
      have hev : g₂ =ᶠ[nhds w] (E z).g_loc := by
        filter_upwards [(E z).isOpen_Cyl.mem_nhds hw_z] with y hy using (hglue_eq z hzF y hy).2
      rw [ricci4_eq_of_eventuallyEq hev c b]
      exact (E z).hg_vac.ricci_eq_zero w hw_z c b
  }
  have hg₂_sync : ∀ w ∈ W_open, g₂ w 0 0 = -1 ∧
      ∀ i : Fin 3, g₂ w 0 (spatialIdx4 i) = 0 ∧ g₂ w (spatialIdx4 i) 0 = 0 := by
    intro w hw
    rcases mem_iUnion₂.mp hw with ⟨z, hzF, hw_z⟩
    rw [(hglue_eq z hzF w hw_z).2]; exact (E z).hg_sync w hw_z
  have hlow_W : ∀ w ∈ W_open, w 0 ≤ S.u_slice / 2 →
      Ψ_geo w = maxSyncMap4 S w ∧ g₂ w = T.g_sync w := by
    intro w hw hle
    rcases mem_iUnion₂.mp hw with ⟨z, hzF, hw_z⟩
    rw [(hglue_eq z hzF w hw_z).1, (hglue_eq z hzF w hw_z).2]
    exact (E z).heq_low w hw_z hle
  -- Step 2: Parallel-tetrad Bianchi hyperbolic uniqueness on `S.truncSyncPast4 z` for every
  -- `z ∈ S.truncSyncPast4 p` shows `S.truncSyncPast4 p ⊆ W_iso := interior {w ∈ W_open | g₂ w = T.g_sync w}`!
  let W_iso : Set SpacetimePt4 := interior {w ∈ W_open | g₂ w = T.g_sync w}
  have hW_iso_open : IsOpen W_iso := isOpen_interior
  have hW_iso_sub : W_iso ⊆ W_open := fun _ hw => (interior_subset hw).1
  have hW_iso_eq : ∀ w ∈ W_iso, g₂ w = T.g_sync w := fun _ hw => (interior_subset hw).2
  have hKp_sub_Wiso : S.truncSyncPast4 p ⊆ W_iso := by
    intro z hz
    have hz_P : z ∈ S.P := S.htruncPast_sub_P p hp_P hz
    have huz : S.u_slice ≤ z 0 := by
      have hz' := hz; rw [S.htruncPast_def p] at hz'; exact hz'.2.1
    have hKz_sub : S.truncSyncPast4 z ⊆ W_open :=
      fun w hw => hF_cov (truncSyncPast4_trans S hp_P hz hw)
    obtain ⟨_, δ_nhd, hδ_pos, hball_sub, hball_eq⟩ :=
      synchronous_einstein_vacuum_uniqueness_on_truncPast S hz_P huz hW_open hKz_sub
        hg₂_cd hg₂_vac hg₂_sync (u_eq := S.u_slice / 2) (by linarith [S.hu_slice_neg])
        (fun w hw hlt => (hlow_W w hw.1 hlt.le).2)
    rw [mem_interior]
    exact ⟨Metric.ball z δ_nhd,
      fun w hw => ⟨(hball_sub hw).1, hball_eq w hw⟩,
      Metric.isOpen_ball, Metric.mem_ball_self hδ_pos⟩
  -- Step 3: Build open past-closed `V_add ⊆ W_iso` containing `p` and extend `maxSyncDomain4 S`!
  let V_add : Set SpacetimePt4 :=
    {z₁ ∈ W_iso | S.u_slice < z₁ 0 ∧ S.truncSyncPast4 z₁ ⊆ W_iso}
  have hp_Vadd : p ∈ V_add :=
    ⟨hKp_sub_Wiso (hp_self_trunc p hp_P hp_gt_slice.le), hp_gt_slice, hKp_sub_Wiso⟩
  have hVadd_open : IsOpen V_add := by
    rw [isOpen_iff_forall_mem_open]
    rintro z₁ ⟨hz₁_W, hz₁_u, hz₁_K⟩
    have hz₁_P : z₁ ∈ S.P := hW_sub_P (hW_iso_sub hz₁_W)
    obtain ⟨δ_usc, hδ_usc_pos, _, hball_usc⟩ :=
      S.htruncPast_usc z₁ hz₁_P W_iso hW_iso_open hz₁_K
    let O_z₁ := W_iso ∩ ((coordCLM4 0) ⁻¹' Ioi S.u_slice) ∩ Metric.ball z₁ δ_usc
    refine ⟨O_z₁, fun w ⟨⟨hw_W, hw_u⟩, hw_b⟩ => ⟨hw_W, hw_u, hball_usc w hw_b⟩,
      (hW_iso_open.inter (isOpen_Ioi.preimage (coordCLM4 0).continuous)).inter Metric.isOpen_ball,
      ⟨⟨hz₁_W, hz₁_u⟩, Metric.mem_ball_self hδ_usc_pos⟩⟩
  -- `Ψ_geo` agrees with `maxSyncMap4 S` on `maxSyncDomain4 S ∩ V_add`:
  have hΨ_cont_W : ContinuousOn Ψ_geo W_open := by
    intro w hw
    rcases mem_iUnion₂.mp hw with ⟨z, hzF, hw_z⟩
    have hc_z := (E z).continuousAt_and_vertical_geodesic.1.continuousAt
      ((E z).isOpen_Cyl.mem_nhds hw_z)
    have hev : Ψ_geo =ᶠ[nhds w] (E z).Ψ := by
      filter_upwards [(E z).isOpen_Cyl.mem_nhds hw_z] with y hy using (hglue_eq z hzF y hy).1
    exact (hc_z.congr hev.symm).continuousWithinAt
  have hΨ_geo_vert : ∀ {u : ℝ} {x : Vec3}, mkSpacetimePt4 u x ∈ W_open →
      ∀ e ∈ dev.atlas.charts, Ψ_geo (mkSpacetimePt4 u x) ∈ e.source →
        ∃ δ > 0,
          (∀ r ∈ Ioo (u - δ) (u + δ), Ψ_geo (mkSpacetimePt4 r x) ∈ e.source) ∧
          ContDiffOn ℝ 2 (fun r => e (Ψ_geo (mkSpacetimePt4 r x))) (Ioo (u - δ) (u + δ)) ∧
          ∀ r ∈ Ioo (u - δ) (u + δ), ∀ ρ : Fin 4,
            deriv (deriv (fun τ => e (Ψ_geo (mkSpacetimePt4 τ x)) ρ)) r +
              ∑ α : Fin 4, ∑ β : Fin 4,
                christoffel4 (dev.gChart e) (e (Ψ_geo (mkSpacetimePt4 r x))) ρ α β *
                  deriv (fun τ => e (Ψ_geo (mkSpacetimePt4 τ x)) α) r *
                  deriv (fun τ => e (Ψ_geo (mkSpacetimePt4 τ x)) β) r = 0 := by
    intro u x hw e he hsrc
    rcases mem_iUnion₂.mp hw with ⟨z, hzF, hw_z⟩
    have hsrc_z : (E z).Ψ (mkSpacetimePt4 u x) ∈ e.source := by
      rwa [← (hglue_eq z hzF _ hw_z).1]
    obtain ⟨δ₁, hδ₁_pos, hsrc₁, hcd₁, hode₁⟩ :=
      (E z).continuousAt_and_vertical_geodesic.2.2 hw_z e he hsrc_z
    obtain ⟨δ₂, hδ₂_pos, hball₂⟩ :=
      Metric.isOpen_iff.mp (E z).isOpen_Cyl (mkSpacetimePt4 u x) hw_z
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    have hline_Ez : ∀ r ∈ Ioo (u - δ) (u + δ), mkSpacetimePt4 r x ∈ (E z).Cyl := by
      intro r hr
      apply hball₂
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖mkSpacetimePt4 r x - mkSpacetimePt4 u x‖ ^ 2 = (r - u) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have h0 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 0 = r - u := rfl
        have h1 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 1 = 0 := by change x 0 - x 0 = 0; ring
        have h2 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 2 = 0 := by change x 1 - x 1 = 0; ring
        have h3 : (mkSpacetimePt4 r x - mkSpacetimePt4 u x) 3 = 0 := by change x 2 - x 2 = 0; ring
        rw [h0, h1, h2, h3]; simp [Real.norm_eq_abs, sq_abs]
      have hnorm : ‖mkSpacetimePt4 r x - mkSpacetimePt4 u x‖ = |r - u| :=
        (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (hsq.trans (sq_abs _).symm)
      have hd2 : δ ≤ δ₂ := min_le_right _ _
      rw [hnorm, abs_lt]; exact ⟨by linarith [hr.1, hd2], by linarith [hr.2, hd2]⟩
    have hsub₁ : Ioo (u - δ) (u + δ) ⊆ Ioo (u - δ₁) (u + δ₁) := fun r hr => by
      have hd1 : δ ≤ δ₁ := min_le_left _ _
      exact ⟨by linarith [hr.1, hd1], by linarith [hr.2, hd1]⟩
    have heq_on : ∀ r ∈ Ioo (u - δ) (u + δ),
        Ψ_geo (mkSpacetimePt4 r x) = (E z).Ψ (mkSpacetimePt4 r x) :=
      fun r hr => (hglue_eq z hzF _ (hline_Ez r hr)).1
    refine ⟨δ, hδ_pos, fun r hr => by rw [heq_on r hr]; exact hsrc₁ r (hsub₁ hr),
      (hcd₁.mono hsub₁).congr (fun r hr => by rw [heq_on r hr]), fun r hr ρ => ?_⟩
    have hev_r : ∀ α : Fin 4,
        (fun τ => e (Ψ_geo (mkSpacetimePt4 τ x)) α) =ᶠ[nhds r]
          fun τ => e ((E z).Ψ (mkSpacetimePt4 τ x)) α := fun α => by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with τ hτ
      rw [heq_on τ hτ]
    have hd1_eq : ∀ α : Fin 4,
        deriv (fun τ => e (Ψ_geo (mkSpacetimePt4 τ x)) α) r =
          deriv (fun τ => e ((E z).Ψ (mkSpacetimePt4 τ x)) α) r :=
      fun α => (hev_r α).deriv_eq
    have hd2_eq : deriv (deriv (fun τ => e (Ψ_geo (mkSpacetimePt4 τ x)) ρ)) r =
        deriv (deriv (fun τ => e ((E z).Ψ (mkSpacetimePt4 τ x)) ρ)) r := by
      have hev_d1 : deriv (fun τ => e (Ψ_geo (mkSpacetimePt4 τ x)) ρ) =ᶠ[nhds r]
          deriv (fun τ => e ((E z).Ψ (mkSpacetimePt4 τ x)) ρ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with τ hτ
        have hev_τ : (fun s => e (Ψ_geo (mkSpacetimePt4 s x)) ρ) =ᶠ[nhds τ]
            fun s => e ((E z).Ψ (mkSpacetimePt4 s x)) ρ := by
          filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs; rw [heq_on s hs]
        exact hev_τ.deriv_eq
      exact hev_d1.deriv_eq
    rw [hd2_eq, heq_on r hr]
    simp_rw [hd1_eq]
    exact hode₁ r (hsub₁ hr) ρ
  have hov_max_Vadd : ∀ w ∈ maxSyncDomain4 S ∩ V_add, Ψ_geo w = maxSyncMap4 S w := by
    intro w ⟨hw_max, hw_V⟩
    by_cases hle : w 0 ≤ S.u_slice / 2
    · exact (hlow_W w (hW_iso_sub hw_V.1) hle).1
    · push Not at hle
      let a_lo : ℝ := S.u_slice
      let b_hi : ℝ := w 0
      have hab : a_lo < b_hi := by dsimp only [a_lo, b_hi]; linarith [S.hu_slice_neg, hle]
      let x := spatialPart4 w
      have hw_P : w ∈ S.P := hmax.hU_sub_P hw_max
      have hseg_in : ∀ r ∈ Icc a_lo b_hi,
          mkSpacetimePt4 r x ∈ W_open ∧ mkSpacetimePt4 r x ∈ maxSyncDomain4 S := by
        intro r hr
        have hr_K : mkSpacetimePt4 r x ∈ S.truncSyncPast4 w :=
          S.htruncPast_vert w hw_P w (hp_self_trunc w hw_P hw_V.2.1.le) r hr
        exact ⟨hW_iso_sub (hw_V.2.2 hr_K),
          hmax.vert_down_and_truncPast_sub.1 w hw_max r
            ⟨lt_of_lt_of_le S.hu_base_lt_slice hr.1, hr.2⟩⟩
      have hline_cont : Continuous (fun r : ℝ => mkSpacetimePt4 r x) := by
        have heq : (fun r : ℝ => mkSpacetimePt4 r x) =
            fun r => mkSpacetimePt4 0 x + r • basisE4 0 := by
          funext r; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
        rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
      have hc1 : ContinuousOn (fun r => Ψ_geo (mkSpacetimePt4 r x)) (Icc a_lo b_hi) :=
        hΨ_cont_W.comp hline_cont.continuousOn fun r hr => (hseg_in r hr).1
      have hc2 : ContinuousOn (fun r => maxSyncMap4 S (mkSpacetimePt4 r x)) (Icc a_lo b_hi) :=
        fun r hr => ContinuousAt.continuousWithinAt
          ((hmax.continuousAt_and_any_chart (hseg_in r hr).2).1.tendsto.comp
            (hline_cont.continuousAt (x := r)).tendsto)
      let ε₀ : ℝ := -(S.u_slice / 2)
      have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; linarith [S.hu_slice_neg]
      have hinit : ∀ r ∈ Icc a_lo (min b_hi (a_lo + ε₀)),
          Ψ_geo (mkSpacetimePt4 r x) = maxSyncMap4 S (mkSpacetimePt4 r x) := by
        intro r hr
        have hr_ab : r ∈ Icc a_lo b_hi := ⟨hr.1, le_trans hr.2 (min_le_left _ _)⟩
        have hr_le : (mkSpacetimePt4 r x) 0 ≤ S.u_slice / 2 := by
          rw [mkSpacetimePt4_zero]
          have h2 : r ≤ a_lo + ε₀ := le_trans hr.2 (min_le_right _ _)
          dsimp only [a_lo, ε₀] at h2; linarith
        exact (hlow_W _ (hseg_in r hr_ab).1 hr_le).1
      have hall := geodesic_unique_on_Icc_in_M dev hab hc1 hc2
        (fun u hu e he hsrc => hΨ_geo_vert (hseg_in u hu).1 e he hsrc)
        (fun u hu e he hsrc => by
          obtain ⟨δ, hδ, hsrc', hcd', hode'⟩ :=
            hmax.vertical_geodesic_at (hseg_in u hu).2 he hsrc
          exact ⟨δ, hδ, fun r hr => (hsrc' r hr).2, hcd'.of_le (by simp),
            fun r hr ρ => (hode' r hr).2.2 ρ⟩)
        hε₀_pos hinit
      have hend := hall b_hi ⟨hab.le, le_rfl⟩
      dsimp only [b_hi, x] at hend
      rwa [mkSpacetimePt4_eta w] at hend
  -- Construct `SyncPastLocalIsometry4 S (maxSyncDomain4 S ∪ V_add) ψ_new`:
  let U_new : Set SpacetimePt4 := maxSyncDomain4 S ∪ V_add
  let ψ_new : SpacetimePt4 → M := fun w =>
    if w ∈ maxSyncDomain4 S then maxSyncMap4 S w else Ψ_geo w
  have hψ_new_max : ∀ w ∈ maxSyncDomain4 S, ψ_new w = maxSyncMap4 S w := fun w hw => by
    dsimp only [ψ_new]; simp [hw]
  have hψ_new_Vadd : ∀ w ∈ V_add, ψ_new w = Ψ_geo w := fun w hw => by
    dsimp only [ψ_new]
    split_ifs with hm
    · exact (hov_max_Vadd w ⟨hm, hw⟩).symm
    · rfl
  have hU_new_iso : SyncPastLocalIsometry4 S U_new ψ_new := {
    hU_open := hmax.hU_open.union hVadd_open
    hU_sub_P := Set.union_subset hmax.hU_sub_P (fun _ hw => hW_sub_P (hW_iso_sub hw.1))
    hP_old_sub := Subset.trans hmax.hP_old_sub Set.subset_union_left
    heq_old := fun z hz => by
      rw [hψ_new_max z (hmax.hP_old_sub hz)]
      exact hmax.heq_old z hz
    hpast_closed := fun {u₁ u₂ γ} hu₁ hu₁₂ hγ hend u hu => by
      rcases hend with hend_m | hend_v
      · exact Or.inl (hmax.hpast_closed hu₁ hu₁₂ hγ hend_m u hu)
      · by_cases hlow : u ≤ S.u_slice / 2
        · have hz_P : mkSpacetimePt4 u (γ u) ∈ S.P := hγ.maps_to u hu
          have hz_old : mkSpacetimePt4 u (γ u) ∈ S.P_old :=
            S.hlow_in_P_old _ hz_P (by rw [mkSpacetimePt4_zero]; exact hlow)
          exact Or.inl (hmax.hP_old_sub hz_old)
        · push Not at hlow
          have hu_gt_sl : S.u_slice < u := by linarith [S.hu_slice_neg, hlow]
          have hsync_P : ∀ z ∈ S.P, T.g_sync z 0 0 = -1 ∧
              ∀ i : Fin 3, T.g_sync z 0 (spatialIdx4 i) = 0 ∧ T.g_sync z (spatialIdx4 i) 0 = 0 :=
            fun z hz => T.hg_sync_sync z (S.hP_sub_sync hz)
          have hsym_P : ∀ z ∈ S.P, (T.g_sync z).IsSymm :=
            fun z hz => T.hg_sync_vac.lorentzian.symm z (S.hP_sub_sync hz)
          have hnear_P : ∀ z ∈ S.P, matL1Norm4 (T.g_sync z - etaMat4) ≤ 1 / 100 :=
            fun z hz => T.hg_sync_near_mink z (S.hP_sub_sync hz)
          have hcont_P : ∀ i j : Fin 3, ContinuousOn (fun z => admSpatialBlock4 T.g_sync z i j) S.P :=
            fun i j => (T.hg_sync_cd (spatialIdx4 i) (spatialIdx4 j)).continuousOn.mono S.hP_sub_sync
          have hseg_sub := (isSyncFutureCausalSeg4_of_timeCausal hsync_P hγ).restrict
            hu.1 hu.2 le_rfl
          obtain ⟨γ_sub, hγ_sub, hlo, hhi, _, _⟩ :=
            exists_syncTimeCausalCurve4_of_futureCausalSeg hsync_P hsym_P hnear_P hcont_P hseg_sub
          have hz_trunc : mkSpacetimePt4 u (γ u) ∈ S.truncSyncPast4 (mkSpacetimePt4 u₂ (γ u₂)) := by
            rw [S.htruncPast_def]
            refine ⟨hγ.maps_to u hu, ?_, ?_, ⟨γ_sub, hγ_sub, hlo, hhi⟩⟩
            · rw [mkSpacetimePt4_zero]; exact hu_gt_sl.le
            · rw [mkSpacetimePt4_zero, mkSpacetimePt4_zero]; exact hu.2
          have hz₂_P : mkSpacetimePt4 u₂ (γ u₂) ∈ S.P := hγ.maps_to u₂ ⟨hu₁₂, le_rfl⟩
          exact Or.inr ⟨hend_v.2.2 hz_trunc,
            by rw [mkSpacetimePt4_zero]; exact hu_gt_sl,
            fun w hw => hend_v.2.2 (truncSyncPast4_trans S hz₂_P hz_trunc hw)⟩
    hchart_iso := fun w hw => by
      rcases hw with hw_m | hw_v
      · obtain ⟨e, V, he, hV_open, hw_V, hV_sub, hmaps, hcd, hiso, htime⟩ :=
          hmax.hchart_iso w hw_m
        have hev : ∀ y ∈ V, (e ∘ ψ_new) =ᶠ[nhds y] (e ∘ maxSyncMap4 S) := fun y hy => by
          filter_upwards [hV_open.mem_nhds hy] with z hz
          dsimp only [Function.comp_apply]; rw [hψ_new_max z (hV_sub hz)]
        refine ⟨e, V, he, hV_open, hw_V, Subset.trans hV_sub Set.subset_union_left,
          fun y hy => by rw [hψ_new_max y (hV_sub hy)]; exact hmaps hy,
          hcd.congr (fun y hy => by dsimp only [Function.comp_apply]; rw [hψ_new_max y (hV_sub hy)]),
          fun y hy => ?_, fun y hy => ?_⟩
        · rw [hiso y hy, pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul]
          have hJ : jacMatrix4 (e ∘ maxSyncMap4 S) y = jacMatrix4 (e ∘ ψ_new) y := by
            ext μ α
            exact pderivE4_eq_of_eventuallyEq α
              ((hev y hy).symm.mono fun z hz => congrFun (congrArg WithLp.ofLp hz) μ)
          rw [hJ]; dsimp only [Function.comp_apply]; rw [hψ_new_max y (hV_sub hy)]
        · have hv : (fun μ => pderivE4 0 (fun q => e (ψ_new q) μ) y) =
              (fun μ => pderivE4 0 (fun q => e (maxSyncMap4 S q) μ) y) := by
            ext μ
            exact pderivE4_eq_of_eventuallyEq 0
              ((hev y hy).mono fun z hz => congrFun (congrArg WithLp.ofLp hz) μ)
          rw [hv, hψ_new_max y (hV_sub hy)]; exact htime y hy
      · rcases mem_iUnion₂.mp (hW_iso_sub hw_v.1) with ⟨z, hzF, hw_z⟩
        obtain ⟨e, V₁, he, hV₁_open, hw_V₁, hV₁_sub, hmaps₁, hcd₁, hiso₁, htime₁⟩ :=
          (E z).hchart_iso w hw_z
        let V := V₁ ∩ V_add
        have hV_open : IsOpen V := hV₁_open.inter hVadd_open
        have heq_V : ∀ y ∈ V, ψ_new y = (E z).Ψ y := fun y hy => by
          rw [hψ_new_Vadd y hy.2, (hglue_eq z hzF y (hV₁_sub hy.1)).1]
        have hev : ∀ y ∈ V, (e ∘ ψ_new) =ᶠ[nhds y] (e ∘ (E z).Ψ) := fun y hy => by
          filter_upwards [hV_open.mem_nhds hy] with r hr
          dsimp only [Function.comp_apply]; rw [heq_V r hr]
        refine ⟨e, V, he, hV_open, ⟨hw_V₁, hw_v⟩,
          Subset.trans Set.inter_subset_right Set.subset_union_right,
          fun y hy => by rw [heq_V y hy]; exact hmaps₁ hy.1,
          (hcd₁.mono Set.inter_subset_left).congr
            (fun y hy => by dsimp only [Function.comp_apply]; rw [heq_V y hy]),
          fun y hy => ?_, fun y hy => ?_⟩
        · have hg_eq : T.g_sync y = (E z).g_loc y := by
            rw [← hW_iso_eq y hy.2.1, (hglue_eq z hzF y (hV₁_sub hy.1)).2]
          rw [hg_eq, hiso₁ y hy.1, pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul]
          have hJ : jacMatrix4 (e ∘ (E z).Ψ) y = jacMatrix4 (e ∘ ψ_new) y := by
            ext μ α
            exact pderivE4_eq_of_eventuallyEq α
              ((hev y hy).symm.mono fun r hr => congrFun (congrArg WithLp.ofLp hr) μ)
          rw [hJ]; dsimp only [Function.comp_apply]; rw [heq_V y hy]
        · have hv : (fun μ => pderivE4 0 (fun q => e (ψ_new q) μ) y) =
              (fun μ => pderivE4 0 (fun q => e ((E z).Ψ q) μ) y) := by
            ext μ
            exact pderivE4_eq_of_eventuallyEq 0
              ((hev y hy).mono fun r hr => congrFun (congrArg WithLp.ofLp hr) μ)
          rw [hv, heq_V y hy]; exact htime₁ y hy.1
  }
  have hsub_max := ((syncPastLocalIsometry4_max hR hΛ S).2 hU_new_iso).1
  exact hp_not_max (hsub_max (Or.inr hp_Vadd))


/-! ## Part 3: Two-Chart Quotient Gluing and Tip Convergence (`tip_mem_maxSyncDomain4`) -/

/-- In a Lorentzian inner product space `(g4 x)` (`x ∈ U`), any two timelike vectors `T₁, T₂`
in the same time-cone (`g(T₁, T₁) < 0`, `g(T₂, T₂) < 0`, `g(T₁, T₂) < 0`) determine the exact same
future causal cone `{v | g(v, v) ≤ 0 ∧ g(v, T) < 0}`. -/
lemma lorentzian_same_future_causal_cone
    {g4 : Sym2Field4} {U : Set SpacetimePt4}
    (hlor : IsLorentzianMetric4 g4 U) {x : SpacetimePt4} (hx : x ∈ U)
    {T₁ T₂ v : Fin 4 → ℝ}
    (hT₁ : dotProduct T₁ ((g4 x).mulVec T₁) < 0)
    (hT₂ : dotProduct T₂ ((g4 x).mulVec T₂) < 0)
    (hT₁₂ : dotProduct T₁ ((g4 x).mulVec T₂) < 0)
    (hv : dotProduct v ((g4 x).mulVec v) ≤ 0) :
    dotProduct v ((g4 x).mulVec T₁) < 0 ↔ dotProduct v ((g4 x).mulVec T₂) < 0 := by
  have hsym : (g4 x).IsSymm := hlor.symm x hx
  have hbilin : ∀ a b : Fin 4 → ℝ,
      dotProduct a ((g4 x).mulVec b) = dotProduct b ((g4 x).mulVec a) := fun a b => by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsym.eq]
  have hdir : ∀ {A B : Fin 4 → ℝ},
      dotProduct A ((g4 x).mulVec A) < 0 →
      dotProduct B ((g4 x).mulVec B) < 0 →
      dotProduct A ((g4 x).mulVec B) < 0 →
      dotProduct v ((g4 x).mulVec A) < 0 →
      dotProduct v ((g4 x).mulVec B) < 0 := by
    intro A B hA hB hAB hvA
    let sA : ℝ := Real.sqrt (- dotProduct A ((g4 x).mulVec A))
    have hsA_pos : 0 < sA := Real.sqrt_pos.mpr (neg_pos.mpr hA)
    let u₀ : Fin 4 → ℝ := fun μ => sA⁻¹ * A μ
    have hu₀_unit : dotProduct u₀ ((g4 x).mulVec u₀) = -1 := by
      have hq : dotProduct u₀ ((g4 x).mulVec u₀) = (sA⁻¹) ^ 2 * dotProduct A ((g4 x).mulVec A) := by
        dsimp only [u₀, dotProduct, Matrix.mulVec]
        simp only [Fin.sum_univ_four]; ring
      rw [hq, inv_pow, Real.sq_sqrt (neg_pos.mpr hA).le]
      have hne : dotProduct A ((g4 x).mulVec A) ≠ 0 := hA.ne
      field_simp [hne]
    obtain ⟨_, L_orth, _, _, _, hL_sq⟩ := lorentzian_observer_cone_and_orthProj hlor hx hu₀_unit
    let v_pt : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm v
    let B_pt : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm B
    have hv_u : dotProduct v ((g4 x).mulVec u₀) < 0 := by
      have h1 : dotProduct v ((g4 x).mulVec u₀) = sA⁻¹ * dotProduct v ((g4 x).mulVec A) := by
        dsimp only [u₀, dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
      rw [h1]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hsA_pos) hvA
    have hB_u : dotProduct B ((g4 x).mulVec u₀) < 0 := by
      have h1 : dotProduct B ((g4 x).mulVec u₀) = sA⁻¹ * dotProduct A ((g4 x).mulVec B) := by
        rw [hbilin B u₀]
        dsimp only [u₀, dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
      rw [h1]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hsA_pos) hAB
    have hpolar : inner ℝ (L_orth v_pt) (L_orth B_pt) =
        dotProduct v ((g4 x).mulVec B) +
          dotProduct v ((g4 x).mulVec u₀) * dotProduct B ((g4 x).mulVec u₀) := by
      have hsum := hL_sq (v_pt + B_pt)
      have hv_sq := hL_sq v_pt
      have hB_sq := hL_sq B_pt
      rw [map_add, norm_add_sq_real] at hsum
      have hexp1 : dotProduct (fun μ => (v_pt + B_pt) μ)
          ((g4 x).mulVec (fun μ => (v_pt + B_pt) μ)) =
          dotProduct v ((g4 x).mulVec v) + 2 * dotProduct v ((g4 x).mulVec B) +
            dotProduct B ((g4 x).mulVec B) := by
        have hba := hbilin B v
        change dotProduct (fun μ => v μ + B μ) ((g4 x).mulVec (fun μ => v μ + B μ)) = _
        dsimp only [dotProduct, Matrix.mulVec] at hba ⊢
        simp only [Fin.sum_univ_four] at hba ⊢
        linarith
      have hexp2 : dotProduct (fun μ => (v_pt + B_pt) μ) ((g4 x).mulVec u₀) =
          dotProduct v ((g4 x).mulVec u₀) + dotProduct B ((g4 x).mulVec u₀) := by
        change dotProduct (fun μ => v μ + B μ) ((g4 x).mulVec u₀) = _
        dsimp only [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
      change ‖L_orth v_pt‖ ^ 2 = dotProduct v ((g4 x).mulVec v) +
        (dotProduct v ((g4 x).mulVec u₀)) ^ 2 at hv_sq
      change ‖L_orth B_pt‖ ^ 2 = dotProduct B ((g4 x).mulVec B) +
        (dotProduct B ((g4 x).mulVec u₀)) ^ 2 at hB_sq
      rw [hexp1, hexp2] at hsum
      linarith
    have hcs : inner ℝ (L_orth v_pt) (L_orth B_pt) ≤ ‖L_orth v_pt‖ * ‖L_orth B_pt‖ :=
      le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
    have hLv_le : ‖L_orth v_pt‖ ≤ - dotProduct v ((g4 x).mulVec u₀) := by
      have hsq : ‖L_orth v_pt‖ ^ 2 ≤ (- dotProduct v ((g4 x).mulVec u₀)) ^ 2 := by
        have h1 := hL_sq v_pt
        change ‖L_orth v_pt‖ ^ 2 = dotProduct v ((g4 x).mulVec v) +
          (dotProduct v ((g4 x).mulVec u₀)) ^ 2 at h1
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (neg_pos.mpr hv_u).le).mp hsq
    have hLB_lt : ‖L_orth B_pt‖ < - dotProduct B ((g4 x).mulVec u₀) := by
      have hsq : ‖L_orth B_pt‖ ^ 2 < (- dotProduct B ((g4 x).mulVec u₀)) ^ 2 := by
        have h1 := hL_sq B_pt
        change ‖L_orth B_pt‖ ^ 2 = dotProduct B ((g4 x).mulVec B) +
          (dotProduct B ((g4 x).mulVec u₀)) ^ 2 at h1
        linarith
      exact (sq_lt_sq₀ (norm_nonneg _) (neg_pos.mpr hB_u).le).mp hsq
    have hprod_lt : ‖L_orth v_pt‖ * ‖L_orth B_pt‖ <
        (- dotProduct v ((g4 x).mulVec u₀)) * (- dotProduct B ((g4 x).mulVec u₀)) := by
      have h1 : ‖L_orth v_pt‖ * ‖L_orth B_pt‖ ≤
          (- dotProduct v ((g4 x).mulVec u₀)) * ‖L_orth B_pt‖ :=
        mul_le_mul_of_nonneg_right hLv_le (norm_nonneg _)
      have h2 : (- dotProduct v ((g4 x).mulVec u₀)) * ‖L_orth B_pt‖ <
          (- dotProduct v ((g4 x).mulVec u₀)) * (- dotProduct B ((g4 x).mulVec u₀)) :=
        mul_lt_mul_of_pos_left hLB_lt (neg_pos.mpr hv_u)
      exact lt_of_le_of_lt h1 h2
    linarith
  exact ⟨hdir hT₁ hT₂ hT₁₂, hdir hT₂ hT₁ (by rwa [hbilin T₂ T₁])⟩

/-- Spatial-coordinate reflection `(z 0, -z 1, z 2, z 3)` on `SpacetimePt4` as an isometric
involution with determinant `-1` preserving coordinate `0` and the origin `0`. -/
def flipSpatial1Equiv4 : SpacetimePt4 ≃ₗᵢ[ℝ] SpacetimePt4 where
  toFun z := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => if μ = 1 then - z μ else z μ
  invFun z := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => if μ = 1 then - z μ else z μ
  map_add' x y := by
    ext μ; change (if μ = 1 then -(x μ + y μ) else x μ + y μ) =
      (if μ = 1 then -x μ else x μ) + (if μ = 1 then -y μ else y μ)
    split_ifs <;> ring
  map_smul' c x := by
    ext μ; change (if μ = 1 then -(c * x μ) else c * x μ) =
      c * (if μ = 1 then -x μ else x μ)
    split_ifs <;> ring
  left_inv z := by
    ext μ; change (if μ = 1 then - (if μ = 1 then - z μ else z μ) else (if μ = 1 then - z μ else z μ)) = z μ
    split_ifs <;> ring
  right_inv z := by
    ext μ; change (if μ = 1 then - (if μ = 1 then - z μ else z μ) else (if μ = 1 then - z μ else z μ)) = z μ
    split_ifs <;> ring
  norm_map' z := by
    have hsq : ‖((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => if μ = 1 then - z μ else z μ :
        SpacetimePt4)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma jacMatrix4_flipSpatial1Equiv4_det (z : SpacetimePt4) :
    (jacMatrix4 (flipSpatial1Equiv4 : SpacetimePt4 → SpacetimePt4) z).det = -1 := by
  have hentry : ∀ μ α : Fin 4,
      jacMatrix4 (flipSpatial1Equiv4 : SpacetimePt4 → SpacetimePt4) z μ α =
        if μ = α then (if μ = 1 then -1 else 1) else 0 := by
    intro μ α
    by_cases hμ1 : μ = 1
    · subst hμ1
      have hfn : (fun q : SpacetimePt4 => (flipSpatial1Equiv4 q) 1) = fun q => - q 1 := by
        funext q; rfl
      change pderivE4 α (fun q : SpacetimePt4 => (flipSpatial1Equiv4 q) 1) z = _
      rw [hfn]
      have hd : HasFDerivAt (fun q : SpacetimePt4 => - q 1) (- coordCLM4 1) z :=
        (coordCLM4 1).hasFDerivAt.neg
      unfold pderivE4; rw [hd.fderiv]
      change - (basisE4 α 1) = _
      rw [basisE4_apply]
      by_cases hα : (1 : Fin 4) = α
      · subst hα; simp
      · simp [hα]
    · have hfn : (fun q : SpacetimePt4 => (flipSpatial1Equiv4 q) μ) = fun q => q μ := by
        funext q; change (if μ = 1 then - q μ else q μ) = q μ; simp [hμ1]
      change pderivE4 α (fun q : SpacetimePt4 => (flipSpatial1Equiv4 q) μ) z = _
      rw [hfn, pderivE4_coord_self]; simp [hμ1]
  have hdiag : jacMatrix4 (flipSpatial1Equiv4 : SpacetimePt4 → SpacetimePt4) z =
      Matrix.diagonal (fun μ : Fin 4 => if μ = 1 then (-1 : ℝ) else 1) := by
    ext μ α; rw [hentry, Matrix.diagonal_apply]
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- Continuity of `w ↦ (M w).det` on a set `Ω` for any `4 × 4` real matrix family with continuous
entries on `Ω`. -/
lemma continuousOn_det_matrix4 {M_fam : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    {Ω : Set SpacetimePt4}
    (h_entry : ∀ μ α : Fin 4, ContinuousOn (fun w => M_fam w μ α) Ω) :
    ContinuousOn (fun w => (M_fam w).det) Ω := by
  have hdet_eq : (fun w => (M_fam w).det) =
      fun w => ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, M_fam w (σ i) i := by
    funext w
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 4, M_fam w (σ i) i : ℝ) = _
    rw [zsmul_eq_mul]
  rw [hdet_eq]
  refine continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul ?_
  exact continuousOn_finsetProd _ fun i _ => h_entry (σ i) i

/-- Uniform orientation-normalizing linear isometry `orientEquiv4 : SpacetimePt4 ≃ₗᵢ[ℝ] SpacetimePt4`
(`refl` or `flipSpatial1Equiv4`, hence self-inverse, fixing coordinate `0` and `0 : SpacetimePt4`)
such that `(e ∘ maxSyncMap4 S) ∘ orientEquiv4.symm` has strictly positive Jacobian determinant on
`orientEquiv4 '' (maxSyncDomain4 S ∩ maxSyncMap4 S ⁻¹' e.source)` for **every** chart
`e ∈ dev.atlas.charts`. -/
lemma exists_orientEquiv4_on_U_max
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T) :
    ∃ L_or : SpacetimePt4 ≃ₗᵢ[ℝ] SpacetimePt4,
      L_or.symm = L_or ∧
      (∀ z : SpacetimePt4, (L_or z) 0 = z 0) ∧
      (∀ z : SpacetimePt4, IsUnit (jacMatrix4 (L_or : SpacetimePt4 → SpacetimePt4) z).det) ∧
      (∀ z : SpacetimePt4,
        ((jacMatrix4 (L_or : SpacetimePt4 → SpacetimePt4) z).mulVec (fun μ => (basisE4 0) μ)) =
          fun μ => (basisE4 0) μ) ∧
      (∀ e ∈ dev.atlas.charts, ∀ z ∈ maxSyncDomain4 S, maxSyncMap4 S z ∈ e.source →
        0 < (jacMatrix4 ((e ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4))
          (L_or z)).det) := by
  have hmax := (syncPastLocalIsometry4_max hR hΛ S).1
  let w_ref : SpacetimePt4 := mkSpacetimePt4 (- D.r_u / 2) 0
  have hw_ref_sub : w_ref ∈ D.U_sub_tip := by
    rw [D.hU_sub_def]
    refine ⟨by change - D.r_u < - D.r_u / 2; linarith [D.hru_pos], ?_, ?_⟩
    · change - D.r_u / 2 < D.L_trans (spatialPart4 (mkSpacetimePt4 (- D.r_u / 2) 0))
      rw [spatialPart4_mkSpacetimePt4, D.hL_trans_zero]; linarith [D.hru_pos]
    · rw [spatialPart4_mkSpacetimePt4, Metric.mem_ball, dist_self]; exact D.hrx_pos
  have hdet_tip_cont : ContinuousOn (fun w => (jacMatrix4 D.tipToConeMap w).det) D.U_sub_tip := by
    refine continuousOn_det_matrix4 fun μ α => ?_
    have hμ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => D.tipToConeMap w μ) D.U_sub_tip :=
      (coordCLM4 μ).contDiff.comp_contDiffOn D.htipToCone_cd
    exact (contDiffOn_pderivE4 D.hU_sub_open (n := 0) (hμ_cd.of_le (by simp)) α).continuousOn
  have hU_sub_preconn : IsPreconnected D.U_sub_tip := by
    refine isPreconnected_of_forall_pair fun w₁ hw₁ w₂ hw₂ => ?_
    have hconn_to_ref : ∀ w ∈ D.U_sub_tip,
        ∃ S_w : Set SpacetimePt4, S_w ⊆ D.U_sub_tip ∧ w ∈ S_w ∧ w_ref ∈ S_w ∧ IsPreconnected S_w := by
      intro w hw
      have hw_def := hw; rw [D.hU_sub_def] at hw_def
      obtain ⟨hw_gt_ru, hw_lt_L, hw_ball⟩ := hw_def
      let S₁ : Set SpacetimePt4 :=
        (fun t : ℝ => mkSpacetimePt4 t (spatialPart4 w)) '' uIcc (- D.r_u / 2) (w 0)
      let S₂ : Set SpacetimePt4 :=
        (fun s : ℝ => mkSpacetimePt4 (- D.r_u / 2) (s • spatialPart4 w)) '' Icc (0 : ℝ) 1
      have hwx_lt : ‖spatialPart4 w‖ < D.r_x := by
        simpa [Metric.mem_ball, dist_zero_right] using hw_ball
      have hL_ge : - (D.r_u / 4) ≤ D.L_trans (spatialPart4 w) := by
        have hx_cl : spatialPart4 w ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith [hwx_lt, D.hrx_pos]
        exact (abs_le.mp (D.hL_trans_bd _ hx_cl)).1
      have hS₁_sub : S₁ ⊆ D.U_sub_tip := by
        rintro _ ⟨t, ht, rfl⟩
        rw [D.hU_sub_def]
        change - D.r_u < (mkSpacetimePt4 t (spatialPart4 w)) 0 ∧
          (mkSpacetimePt4 t (spatialPart4 w)) 0 < D.L_trans (spatialPart4 (mkSpacetimePt4 t (spatialPart4 w))) ∧
          spatialPart4 (mkSpacetimePt4 t (spatialPart4 w)) ∈ Metric.ball 0 D.r_x
        rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
        have ht1 : min (- D.r_u / 2) (w 0) ≤ t := ht.1
        have ht2 : t ≤ max (- D.r_u / 2) (w 0) := ht.2
        refine ⟨?_, ?_, hw_ball⟩
        · cases le_total (- D.r_u / 2) (w 0) with
          | inl h => rw [min_eq_left h] at ht1; linarith [D.hru_pos]
          | inr h => rw [min_eq_right h] at ht1; linarith [hw_gt_ru]
        · cases le_total (- D.r_u / 2) (w 0) with
          | inl h => rw [max_eq_right h] at ht2; linarith [hw_lt_L]
          | inr h => rw [max_eq_left h] at ht2; linarith [D.hru_pos, hL_ge]
      have hS₂_sub : S₂ ⊆ D.U_sub_tip := by
        rintro _ ⟨s, hs, rfl⟩
        rw [D.hU_sub_def]
        change - D.r_u < (mkSpacetimePt4 (- D.r_u / 2) (s • spatialPart4 w)) 0 ∧
          (mkSpacetimePt4 (- D.r_u / 2) (s • spatialPart4 w)) 0 < D.L_trans (spatialPart4 (mkSpacetimePt4 (- D.r_u / 2) (s • spatialPart4 w))) ∧
          spatialPart4 (mkSpacetimePt4 (- D.r_u / 2) (s • spatialPart4 w)) ∈ Metric.ball 0 D.r_x
        rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
        have hsx_lt : ‖s • spatialPart4 w‖ < D.r_x := by
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          nlinarith [norm_nonneg (spatialPart4 w), hs.2]
        have hsx_cl : s • spatialPart4 w ∈ Metric.closedBall (0 : Vec3) (2 * D.r_x) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith [D.hrx_pos]
        have hLs_ge : - (D.r_u / 4) ≤ D.L_trans (s • spatialPart4 w) :=
          (abs_le.mp (D.hL_trans_bd _ hsx_cl)).1
        refine ⟨by linarith [D.hru_pos], by linarith [D.hru_pos], ?_⟩
        rwa [Metric.mem_ball, dist_zero_right]
      have hc₁ : Continuous (fun t : ℝ => mkSpacetimePt4 t (spatialPart4 w)) := by
        have heq : (fun t : ℝ => mkSpacetimePt4 t (spatialPart4 w)) =
            fun t => mkSpacetimePt4 0 (spatialPart4 w) + t • basisE4 0 := by
          funext t; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
        rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
      have hc₂ : Continuous (fun s : ℝ => mkSpacetimePt4 (- D.r_u / 2) (s • spatialPart4 w)) := by
        have heq : (fun s : ℝ => mkSpacetimePt4 (- D.r_u / 2) (s • spatialPart4 w)) =
            fun s => (- D.r_u / 2) • basisE4 0 +
              ∑ i : Fin 3, (s * (spatialPart4 w) i) • basisE4 (spatialIdx4 i) := by
          funext s; ext μ; rw [mkSpacetimePt4_eq_basis_sum]; rfl
        rw [heq]
        exact continuous_const.add (continuous_finsetSum _ fun i _ =>
          (continuous_id.mul continuous_const).smul continuous_const)
      have hmid_mem : mkSpacetimePt4 (- D.r_u / 2) (spatialPart4 w) ∈ S₁ ∩ S₂ :=
        ⟨⟨- D.r_u / 2, left_mem_uIcc, rfl⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩
      refine ⟨S₁ ∪ S₂, Set.union_subset hS₁_sub hS₂_sub,
        Or.inl ⟨w 0, right_mem_uIcc, mkSpacetimePt4_eta w⟩,
        Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [w_ref]⟩,
        (isPreconnected_uIcc.image _ hc₁.continuousOn).union' ⟨_, hmid_mem⟩
          (isPreconnected_Icc.image _ hc₂.continuousOn)⟩
    obtain ⟨Sw₁, hSw₁_sub, hw₁_in, href₁, hSw₁_pre⟩ := hconn_to_ref w₁ hw₁
    obtain ⟨Sw₂, hSw₂_sub, hw₂_in, href₂, hSw₂_pre⟩ := hconn_to_ref w₂ hw₂
    exact ⟨Sw₁ ∪ Sw₂, Set.union_subset hSw₁_sub hSw₂_sub, Or.inl hw₁_in, Or.inr hw₂_in,
      hSw₁_pre.union' ⟨w_ref, href₁, href₂⟩ hSw₂_pre⟩
  let s_ref : ℝ := (jacMatrix4 D.tipToConeMap w_ref).det
  have hs_ref_ne : s_ref ≠ 0 := isUnit_iff_ne_zero.mp (D.htipToCone_jac_unit w_ref hw_ref_sub)
  have htip_same_sign : ∀ w ∈ D.U_sub_tip,
      0 < (jacMatrix4 D.tipToConeMap w).det * s_ref := by
    let P_set : Set SpacetimePt4 := {q : SpacetimePt4 | 0 < (jacMatrix4 D.tipToConeMap q).det * s_ref}
    let N_set : Set SpacetimePt4 := {q : SpacetimePt4 | (jacMatrix4 D.tipToConeMap q).det * s_ref < 0}
    -- Use `IsPreconnected.subset_left_of_subset_union` with open preimages on `D.U_sub_tip`:
    let P_open : Set SpacetimePt4 :=
      {q ∈ D.U_sub_tip | 0 < (jacMatrix4 D.tipToConeMap q).det * s_ref}
    let N_open : Set SpacetimePt4 :=
      {q ∈ D.U_sub_tip | (jacMatrix4 D.tipToConeMap q).det * s_ref < 0}
    have hPo : IsOpen P_open :=
      (hdet_tip_cont.mul continuousOn_const).isOpen_inter_preimage D.hU_sub_open isOpen_Ioi
    have hNo : IsOpen N_open :=
      (hdet_tip_cont.mul continuousOn_const).isOpen_inter_preimage D.hU_sub_open isOpen_Iio
    have hdisj : Disjoint P_open N_open := Set.disjoint_left.mpr fun q h1 h2 => (lt_asymm h1.2 h2.2).elim
    have hcov : D.U_sub_tip ⊆ P_open ∪ N_open := fun q hq => by
      have hne : (jacMatrix4 D.tipToConeMap q).det * s_ref ≠ 0 :=
        mul_ne_zero (isUnit_iff_ne_zero.mp (D.htipToCone_jac_unit q hq)) hs_ref_ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hq, hlt⟩
      · exact Or.inl ⟨hq, hgt⟩
    have href_P : w_ref ∈ D.U_sub_tip ∩ P_open :=
      ⟨hw_ref_sub, hw_ref_sub, mul_self_pos.mpr hs_ref_ne⟩
    have hsub := hU_sub_preconn.subset_left_of_subset_union hPo hNo hdisj hcov ⟨w_ref, href_P⟩
    exact fun w hw => (hsub hw).2
  have hchart_sign_indep : ∀ z ∈ maxSyncDomain4 S,
      ∀ e₁ ∈ dev.atlas.charts, ∀ e₂ ∈ dev.atlas.charts,
      maxSyncMap4 S z ∈ e₁.source → maxSyncMap4 S z ∈ e₂.source →
      (0 < (jacMatrix4 (e₁ ∘ maxSyncMap4 S) z).det * s_ref ↔
       0 < (jacMatrix4 (e₂ ∘ maxSyncMap4 S) z).det * s_ref) := by
    have hdir : ∀ z ∈ maxSyncDomain4 S,
        ∀ e₁ ∈ dev.atlas.charts, ∀ e₂ ∈ dev.atlas.charts,
        maxSyncMap4 S z ∈ e₁.source → maxSyncMap4 S z ∈ e₂.source →
        0 < (jacMatrix4 (e₁ ∘ maxSyncMap4 S) z).det * s_ref →
        0 < (jacMatrix4 (e₂ ∘ maxSyncMap4 S) z).det * s_ref := by
      intro z hz e₁ he₁ e₂ he₂ hm₁ hm₂ hpos₁
      obtain ⟨hWe₁_open, hcd₁, _, _, _, _⟩ := hmax.chart_preimage_props he₁
      have hev : (e₂ ∘ maxSyncMap4 S) =ᶠ[nhds z] ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ maxSyncMap4 S)) := by
        filter_upwards [hWe₁_open.mem_nhds ⟨hz, hm₁⟩] with w hw
        dsimp only [Function.comp_apply]; rw [e₁.left_inv hw.2]
      have hJ_eq : jacMatrix4 (e₂ ∘ maxSyncMap4 S) z =
          jacMatrix4 ((e₂ ∘ e₁.symm) ∘ (e₁ ∘ maxSyncMap4 S)) z := by
        ext μ α
        exact pderivE4_eq_of_eventuallyEq α
          (hev.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) μ)
      have hdiff₁ : DifferentiableAt ℝ (e₁ ∘ maxSyncMap4 S) z :=
        (hcd₁.contDiffAt (hWe₁_open.mem_nhds ⟨hz, hm₁⟩)).differentiableAt (by simp)
      have hx₁_mem : (e₁ ∘ maxSyncMap4 S) z ∈ e₁.symm ⁻¹' e₂.source ∩ e₁.target :=
        ⟨by dsimp only [Function.comp_apply]; rw [mem_preimage, e₁.left_inv hm₁]; exact hm₂,
         e₁.map_source hm₁⟩
      have hdom_open : IsOpen (e₁.symm ⁻¹' e₂.source ∩ e₁.target) := by
        rw [Set.inter_comm]
        exact e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
      have hdiff₁₂ : DifferentiableAt ℝ (e₂ ∘ e₁.symm) ((e₁ ∘ maxSyncMap4 S) z) :=
        ((dev.atlas.contDiff_transition e₁ he₁ e₂ he₂).contDiffAt
          (hdom_open.mem_nhds hx₁_mem)).differentiableAt (by simp)
      rw [hJ_eq, jacMatrix4_comp hdiff₁₂ hdiff₁, Matrix.det_mul,
        jacMatrix4_det_eq_linearMap_det hdiff₁₂]
      have htr_pos := dev.atlas.orient_transition e₁ he₁ e₂ he₂ _ hx₁_mem
      have hrew : LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) ((e₁ ∘ maxSyncMap4 S) z)).toLinearMap *
          (jacMatrix4 (e₁ ∘ maxSyncMap4 S) z).det * s_ref =
          LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) ((e₁ ∘ maxSyncMap4 S) z)).toLinearMap *
            ((jacMatrix4 (e₁ ∘ maxSyncMap4 S) z).det * s_ref) := by ring
      rw [hrew]; exact mul_pos htr_pos hpos₁
    intro z hz e₁ he₁ e₂ he₂ hm₁ hm₂
    exact ⟨hdir z hz e₁ he₁ e₂ he₂ hm₁ hm₂, hdir z hz e₂ he₂ e₁ he₁ hm₂ hm₁⟩
  have hold_sign : ∀ z ∈ S.P_old, ∀ e ∈ dev.atlas.charts, maxSyncMap4 S z ∈ e.source →
      0 < (jacMatrix4 (e ∘ maxSyncMap4 S) z).det * s_ref := by
    intro z hz_old e he hm_e
    have hz_sub : z ∈ D.U_sub_tip := S.hP_old_sub_tip hz_old
    have hq_A : D.tipToConeMap z ∈ fullOpenCone4 A.a := D.htipToCone_maps hz_sub
    have hfull_open : IsOpen (fullOpenCone4 R) := by
      have h1 : IsOpen {q : SpacetimePt4 | -R < q 0 ∧ q 0 < 0} :=
        isOpen_Ioo.preimage (coordCLM4 0).continuous
      have h2 : IsOpen {q : SpacetimePt4 | ‖spatialPart4 q‖ + q 0 < 0} :=
        (continuous_spatialPart4.norm.add (coordCLM4 0).continuous).isOpen_preimage _ isOpen_Iio
      convert h1.inter h2 using 1
      ext q
      change (-R < q 0 ∧ q 0 < 0 ∧ ‖spatialPart4 q‖ < -q 0) ↔
        (-R < q 0 ∧ q 0 < 0) ∧ ‖spatialPart4 q‖ + q 0 < 0
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, by linarith⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, by linarith⟩⟩
    have hq_R : D.tipToConeMap z ∈ fullOpenCone4 R :=
      ⟨lt_of_le_of_lt (neg_le_neg A.ha_le_R) hq_A.1, hq_A.2.1, hq_A.2.2⟩
    have hfull_sub_t : fullOpenCone4 R ⊆ W.chart.target :=
      fun _ hq => W.cone_subset_target ⟨hq.1.le, hq.2.1, hq.2.2.le⟩
    have hdtip_cont : ContinuousAt D.tipToConeMap z :=
      (D.htipToCone_cd.continuousOn).continuousAt (D.hU_sub_open.mem_nhds hz_sub)
    have hev : (e ∘ maxSyncMap4 S) =ᶠ[nhds z] ((e ∘ W.chart.symm) ∘ D.tipToConeMap) := by
      filter_upwards [S.hP_old_open.mem_nhds hz_old,
        hdtip_cont.eventually (hfull_open.mem_nhds hq_R)] with w hw_old hw_cone
      dsimp only [Function.comp_apply]
      rw [hmax.heq_old w hw_old, W.eq_symm_on_target _ (hfull_sub_t hw_cone)]
    have hJ_eq : jacMatrix4 (e ∘ maxSyncMap4 S) z =
        jacMatrix4 ((e ∘ W.chart.symm) ∘ D.tipToConeMap) z := by
      ext μ α
      exact pderivE4_eq_of_eventuallyEq α
        (hev.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) μ)
    have hdiff_tip : DifferentiableAt ℝ D.tipToConeMap z :=
      (D.htipToCone_cd.contDiffAt (D.hU_sub_open.mem_nhds hz_sub)).differentiableAt (by simp)
    have hq_dom : D.tipToConeMap z ∈ W.chart.symm ⁻¹' e.source ∩ W.chart.target := by
      refine ⟨?_, hfull_sub_t hq_R⟩
      rw [mem_preimage, ← W.eq_symm_on_target _ (hfull_sub_t hq_R), ← hmax.heq_old z hz_old]
      exact hm_e
    have hdom_open : IsOpen (W.chart.symm ⁻¹' e.source ∩ W.chart.target) := by
      rw [Set.inter_comm]
      exact W.chart.continuousOn_symm.isOpen_inter_preimage W.chart.open_target e.open_source
    have hdiff_eW : DifferentiableAt ℝ (e ∘ W.chart.symm) (D.tipToConeMap z) :=
      ((W.compatible_chart.contDiff_to_atlas e he).contDiffAt
        (hdom_open.mem_nhds hq_dom)).differentiableAt (by simp)
    rw [hJ_eq, jacMatrix4_comp hdiff_eW hdiff_tip, Matrix.det_mul,
      jacMatrix4_det_eq_linearMap_det hdiff_eW]
    have hor_pos := W.compatible_chart.orient_to_atlas e he _ hq_dom
    have hrew : LinearMap.det (fderiv ℝ (e ∘ W.chart.symm) (D.tipToConeMap z)).toLinearMap *
        (jacMatrix4 D.tipToConeMap z).det * s_ref =
        LinearMap.det (fderiv ℝ (e ∘ W.chart.symm) (D.tipToConeMap z)).toLinearMap *
          ((jacMatrix4 D.tipToConeMap z).det * s_ref) := by ring
    rw [hrew]; exact mul_pos hor_pos (htip_same_sign z hz_sub)
  have hmax_sign : ∀ z ∈ maxSyncDomain4 S, ∀ e ∈ dev.atlas.charts, maxSyncMap4 S z ∈ e.source →
      0 < (jacMatrix4 (e ∘ maxSyncMap4 S) z).det * s_ref := by
    let U_pos : Set SpacetimePt4 :=
      {w ∈ maxSyncDomain4 S | ∃ e ∈ dev.atlas.charts,
        maxSyncMap4 S w ∈ e.source ∧ 0 < (jacMatrix4 (e ∘ maxSyncMap4 S) w).det * s_ref}
    let U_neg : Set SpacetimePt4 :=
      {w ∈ maxSyncDomain4 S | ∃ e ∈ dev.atlas.charts,
        maxSyncMap4 S w ∈ e.source ∧ (jacMatrix4 (e ∘ maxSyncMap4 S) w).det * s_ref < 0}
    have hdet_we_cont : ∀ e ∈ dev.atlas.charts,
        ContinuousOn (fun w => (jacMatrix4 (e ∘ maxSyncMap4 S) w).det)
          (maxSyncDomain4 S ∩ maxSyncMap4 S ⁻¹' e.source) := by
      intro e he
      obtain ⟨hWe_open, hcd_We, _, _, _, _⟩ := hmax.chart_preimage_props he
      refine continuousOn_det_matrix4 fun μ α => ?_
      have hμ_cd := (coordCLM4 μ).contDiff.comp_contDiffOn hcd_We
      exact (contDiffOn_pderivE4 hWe_open (n := 0) (hμ_cd.of_le (by simp)) α).continuousOn
    have hUpos_open : IsOpen U_pos := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨hw_max, e, he, hw_e, hpos⟩
      obtain ⟨hWe_open, _, _, _, _, _⟩ := hmax.chart_preimage_props he
      have hc := ((hdet_we_cont e he).mul (continuousOn_const (c := s_ref))).continuousAt
        (hWe_open.mem_nhds ⟨hw_max, hw_e⟩)
      filter_upwards [hWe_open.mem_nhds ⟨hw_max, hw_e⟩, hc.eventually (isOpen_Ioi.mem_nhds hpos)]
        with y hy hy_pos
      exact ⟨hy.1, e, he, hy.2, hy_pos⟩
    have hUneg_open : IsOpen U_neg := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨hw_max, e, he, hw_e, hneg⟩
      obtain ⟨hWe_open, _, _, _, _, _⟩ := hmax.chart_preimage_props he
      have hc := ((hdet_we_cont e he).mul (continuousOn_const (c := s_ref))).continuousAt
        (hWe_open.mem_nhds ⟨hw_max, hw_e⟩)
      filter_upwards [hWe_open.mem_nhds ⟨hw_max, hw_e⟩, hc.eventually (isOpen_Iio.mem_nhds hneg)]
        with y hy hy_neg
      exact ⟨hy.1, e, he, hy.2, hy_neg⟩
    have hdisj : Disjoint U_pos U_neg := Set.disjoint_left.mpr fun w hw1 hw2 => by
      rcases hw1 with ⟨hw_max, e₁, he₁, hw₁, hp₁⟩
      rcases hw2 with ⟨_, e₂, he₂, hw₂, hn₂⟩
      have hp₂ := (hchart_sign_indep w hw_max e₁ he₁ e₂ he₂ hw₁ hw₂).mp hp₁
      exact (lt_asymm hp₂ hn₂).elim
    have hcov : maxSyncDomain4 S ⊆ U_pos ∪ U_neg := by
      intro w hw_max
      obtain ⟨e, he, hw_e⟩ := dev.atlas.covers (maxSyncMap4 S w)
      obtain ⟨_, _, _, hunit, _, _⟩ := hmax.chart_preimage_props he
      have hne : (jacMatrix4 (e ∘ maxSyncMap4 S) w).det * s_ref ≠ 0 :=
        mul_ne_zero (isUnit_iff_ne_zero.mp (hunit w ⟨hw_max, hw_e⟩)) hs_ref_ne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hw_max, e, he, hw_e, hlt⟩
      · exact Or.inl ⟨hw_max, e, he, hw_e, hgt⟩
    intro z hz_max e he hm_e
    let u_lo : ℝ := min (z 0) (S.u_slice / 2)
    have hulo_le : u_lo ≤ z 0 := min_le_left _ _
    have hline_cont : Continuous (fun u : ℝ => mkSpacetimePt4 u (spatialPart4 z)) := by
      have heq : (fun u : ℝ => mkSpacetimePt4 u (spatialPart4 z)) =
          fun u => mkSpacetimePt4 0 (spatialPart4 z) + u • basisE4 0 := by
        funext u; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4, EuclideanSpace.single]
      rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)
    let seg : Set SpacetimePt4 :=
      (fun u : ℝ => mkSpacetimePt4 u (spatialPart4 z)) '' Icc u_lo (z 0)
    have hseg_pre : IsPreconnected seg := isPreconnected_Icc.image _ hline_cont.continuousOn
    have hseg_max : seg ⊆ maxSyncDomain4 S := by
      rintro _ ⟨u, hu, rfl⟩
      have hu_gt_base : S.u_base < u := by
        have hz_P := hmax.hU_sub_P hz_max
        rw [S.hP_def] at hz_P
        have h1 : S.u_base < S.u_slice / 2 := by linarith [S.hu_base_lt_slice, S.hu_slice_neg]
        cases le_total (z 0) (S.u_slice / 2) with
        | inl h => dsimp only [u_lo] at hu; rw [min_eq_left h] at hu; linarith [hz_P.1, hu.1]
        | inr h => dsimp only [u_lo] at hu; rw [min_eq_right h] at hu; linarith [h1, hu.1]
      exact hmax.vert_down_and_truncPast_sub.1 z hz_max u ⟨hu_gt_base, hu.2⟩
    have hzlo_max : mkSpacetimePt4 u_lo (spatialPart4 z) ∈ maxSyncDomain4 S :=
      hseg_max ⟨u_lo, ⟨le_rfl, hulo_le⟩, rfl⟩
    have hzlo_old : mkSpacetimePt4 u_lo (spatialPart4 z) ∈ S.P_old :=
      S.hlow_in_P_old _ (hmax.hU_sub_P hzlo_max) (by rw [mkSpacetimePt4_zero]; exact min_le_right _ _)
    obtain ⟨e₀, he₀, hm₀⟩ := dev.atlas.covers (maxSyncMap4 S (mkSpacetimePt4 u_lo (spatialPart4 z)))
    have hzlo_pos : mkSpacetimePt4 u_lo (spatialPart4 z) ∈ U_pos :=
      ⟨hzlo_max, e₀, he₀, hm₀, hold_sign _ hzlo_old e₀ he₀ hm₀⟩
    have hseg_pos : seg ⊆ U_pos :=
      hseg_pre.subset_left_of_subset_union hUpos_open hUneg_open hdisj
        (hseg_max.trans hcov) ⟨_, ⟨u_lo, ⟨le_rfl, hulo_le⟩, rfl⟩, hzlo_pos⟩
    have hz_pos : z ∈ U_pos :=
      hseg_pos ⟨z 0, ⟨hulo_le, le_rfl⟩, mkSpacetimePt4_eta z⟩
    rcases hz_pos with ⟨_, e₁, he₁, hm₁, hpos₁⟩
    exact (hchart_sign_indep z hz_max e₁ he₁ e he hm₁ hm_e).mp hpos₁
  by_cases hs_pos : 0 < s_ref
  · refine ⟨LinearIsometryEquiv.refl ℝ SpacetimePt4, rfl, fun _ => rfl,
      fun z => ?_, fun z => ?_, fun e he z hz hm => ?_⟩
    · have hJ : jacMatrix4 (id : SpacetimePt4 → SpacetimePt4) z = 1 := by
        ext μ α
        change pderivE4 α (fun q : SpacetimePt4 => q μ) z = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ α
        rw [pderivE4_coord_self, Matrix.one_apply]
      change IsUnit (jacMatrix4 (id : SpacetimePt4 → SpacetimePt4) z).det
      rw [hJ, Matrix.det_one]; exact isUnit_one
    · have hJ : jacMatrix4 (id : SpacetimePt4 → SpacetimePt4) z = 1 := by
        ext μ α
        change pderivE4 α (fun q : SpacetimePt4 => q μ) z = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ α
        rw [pderivE4_coord_self, Matrix.one_apply]
      change (jacMatrix4 (id : SpacetimePt4 → SpacetimePt4) z).mulVec _ = _
      rw [hJ, Matrix.one_mulVec]
    · have hp := hmax_sign z hz e he hm
      change 0 < (jacMatrix4 (e ∘ maxSyncMap4 S) z).det
      nlinarith
  · have hs_neg : s_ref < 0 := lt_of_le_of_ne (not_lt.mp hs_pos) hs_ref_ne
    refine ⟨flipSpatial1Equiv4, ?_, fun _ => rfl, fun z => ?_,
      fun z => ?_, fun e he z hz hm => ?_⟩
    · ext z μ; rfl
    · rw [jacMatrix4_flipSpatial1Equiv4_det]; exact IsUnit.neg isUnit_one
    · ext μ
      have hentry : ∀ α : Fin 4,
          jacMatrix4 (flipSpatial1Equiv4 : SpacetimePt4 → SpacetimePt4) z μ α =
            if μ = α then (if μ = 1 then -1 else 1) else 0 := by
        intro α
        by_cases hμ1 : μ = 1
        · subst hμ1
          have hfn : (fun q : SpacetimePt4 => (flipSpatial1Equiv4 q) 1) = fun q => - q 1 := by
            funext q; rfl
          change pderivE4 α (fun q : SpacetimePt4 => (flipSpatial1Equiv4 q) 1) z = _
          rw [hfn]
          have hd : HasFDerivAt (fun q : SpacetimePt4 => - q 1) (- coordCLM4 1) z :=
            (coordCLM4 1).hasFDerivAt.neg
          unfold pderivE4; rw [hd.fderiv]
          change - (basisE4 α 1) = _; rw [basisE4_apply]
          by_cases hα : (1 : Fin 4) = α
          · subst hα; simp
          · simp [hα]
        · have hfn : (fun q : SpacetimePt4 => (flipSpatial1Equiv4 q) μ) = fun q => q μ := by
            funext q; change (if μ = 1 then - q μ else q μ) = q μ; simp [hμ1]
          change pderivE4 α (fun q : SpacetimePt4 => (flipSpatial1Equiv4 q) μ) z = _
          rw [hfn, pderivE4_coord_self]; simp [hμ1]
      dsimp only [Matrix.mulVec, dotProduct]
      simp_rw [hentry, basisE4_apply]
      rw [Fin.sum_univ_four]
      fin_cases μ <;> norm_num
    · obtain ⟨hWe_open, hcd_We, _, _, _, _⟩ := hmax.chart_preimage_props he
      have hsymm_eq : (flipSpatial1Equiv4.symm : SpacetimePt4 → SpacetimePt4) =
          (flipSpatial1Equiv4 : SpacetimePt4 → SpacetimePt4) := rfl
      have hinv : flipSpatial1Equiv4.symm (flipSpatial1Equiv4 z) = z :=
        flipSpatial1Equiv4.symm_apply_apply z
      have hdiff_F : DifferentiableAt ℝ (e ∘ maxSyncMap4 S) (flipSpatial1Equiv4.symm (flipSpatial1Equiv4 z)) := by
        rw [hinv]
        exact (hcd_We.contDiffAt (hWe_open.mem_nhds ⟨hz, hm⟩)).differentiableAt (by simp)
      have hdiff_L : DifferentiableAt ℝ (flipSpatial1Equiv4.symm : SpacetimePt4 → SpacetimePt4)
          (flipSpatial1Equiv4 z) :=
        flipSpatial1Equiv4.symm.toContinuousLinearEquiv.differentiableAt
      rw [jacMatrix4_comp hdiff_F hdiff_L, Matrix.det_mul, hinv, hsymm_eq,
        jacMatrix4_flipSpatial1Equiv4_det]
      have hp := hmax_sign z hz e he hm
      nlinarith

/-- Smooth (`C^∞`) separation cutoff on any open subset `Ω ⊆ SpacetimePt4` separating two
disjoint relatively closed subsets `F₁ ∩ Ω` and `F₂ ∩ Ω` (`IsClosed F₁`, `IsClosed F₂`). -/
lemma exists_smooth_separation_on_open_euclidean
    {Ω F₁ F₂ : Set SpacetimePt4} (hΩ : IsOpen Ω)
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂)
    (hdisj : (F₁ ∩ Ω) ∩ (F₂ ∩ Ω) = ∅) :
    ∃ (W₁ W₂ : Set SpacetimePt4) (χ : SpacetimePt4 → ℝ),
      IsOpen W₁ ∧ W₁ ⊆ Ω ∧ F₁ ∩ Ω ⊆ W₁ ∧
      IsOpen W₂ ∧ W₂ ⊆ Ω ∧ F₂ ∩ Ω ⊆ W₂ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) χ Ω ∧
      (∀ z : SpacetimePt4, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ W₁, χ z = 1) ∧
      (∀ z ∈ W₂, χ z = 0) := by
  classical
  by_cases hne : Ω.Nonempty
  · let U₁_g : Set SpacetimePt4 := Ω \ F₂
    let U₂_g : Set SpacetimePt4 := Ω \ F₁
    have hU₁_open : IsOpen U₁_g := hΩ.sdiff hF₂
    have hU₂_open : IsOpen U₂_g := hΩ.sdiff hF₁
    have hU_cov : U₁_g ∪ U₂_g = Ω := by
      ext z; constructor
      · rintro (hz | hz) <;> exact hz.1
      · intro hz
        by_cases hz2 : z ∈ F₂
        · right; refine ⟨hz, fun hz1 => ?_⟩
          have hm : z ∈ (F₁ ∩ Ω) ∩ (F₂ ∩ Ω) := ⟨⟨hz1, hz⟩, ⟨hz2, hz⟩⟩
          rw [hdisj] at hm; exact hm
        · exact Or.inl ⟨hz, hz2⟩
    -- Precompact open ball cover of `Ω`:
    have hrad : ∀ z ∈ Ω, ∃ r > 0, Metric.closedBall z r ⊆ Ω := fun z hz => by
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp hΩ z hz
      exact ⟨r / 2, half_pos hr,
        (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrb⟩
    let r_pt : Ω → ℝ := fun p => Classical.choose (hrad p.1 p.2)
    have hr_pos : ∀ p : Ω, 0 < r_pt p := fun p => (Classical.choose_spec (hrad p.1 p.2)).1
    have hr_sub : ∀ p : Ω, Metric.closedBall p.1 (r_pt p) ⊆ Ω :=
      fun p => (Classical.choose_spec (hrad p.1 p.2)).2
    let U_pt : Ω → Set SpacetimePt4 := fun p => Metric.ball p.1 (r_pt p)
    let W_pt : Ω → Set SpacetimePt4 := fun p => Metric.closedBall p.1 (r_pt p)
    obtain ⟨S_cnt, hS_cnt, hS_eq⟩ :=
      TopologicalSpace.isOpen_iUnion_countable U_pt (fun _ => Metric.isOpen_ball)
    have hS_Ω : (⋃ p ∈ S_cnt, U_pt p) = Ω := by
      rw [hS_eq]
      ext z; constructor
      · intro hz; rcases mem_iUnion.mp hz with ⟨p, hp⟩; exact hr_sub p (Metric.ball_subset_closedBall hp)
      · intro hz; exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩
    have hS_ne : S_cnt.Nonempty := by
      rcases hne with ⟨z₀, hz₀⟩
      have hm : z₀ ∈ ⋃ p ∈ S_cnt, U_pt p := by rw [hS_Ω]; exact hz₀
      rcases mem_iUnion₂.mp hm with ⟨p, hpS, _⟩
      exact ⟨p, hpS⟩
    obtain ⟨p_seq, hp_seq_range⟩ := hS_cnt.exists_eq_range hS_ne
    let V_seq : ℕ → Set SpacetimePt4 := fun n => U_pt (p_seq n)
    let W_seq : ℕ → Set SpacetimePt4 := fun n => W_pt (p_seq n)
    have hV_open : ∀ n, IsOpen (V_seq n) := fun _ => Metric.isOpen_ball
    have hW_cpt : ∀ n, IsCompact (W_seq n) := fun _ => isCompact_closedBall _ _
    have hW_sub_Ω : ∀ n, W_seq n ⊆ Ω := fun n => hr_sub (p_seq n)
    have hV_sub_W : ∀ n, V_seq n ⊆ W_seq n := fun _ => Metric.ball_subset_closedBall
    have hV_cover : ∀ z ∈ Ω, ∃ n : ℕ, z ∈ V_seq n := fun z hz => by
      have hm : z ∈ ⋃ p ∈ S_cnt, U_pt p := by rw [hS_Ω]; exact hz
      rcases mem_iUnion₂.mp hm with ⟨p, hpS, hzp⟩
      rw [hp_seq_range] at hpS
      rcases hpS with ⟨n, rfl⟩
      exact ⟨n, hzp⟩
    have hex_fin_cov : ∀ K : Set SpacetimePt4, IsCompact K → K ⊆ Ω →
        ∃ N : ℕ, K ⊆ ⋃ n ∈ Finset.range (N + 1), V_seq n := by
      intro K hK hKΩ
      have hcov : K ⊆ ⋃ n : ℕ, V_seq n := fun z hz => mem_iUnion.mpr (hV_cover z (hKΩ hz))
      obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover V_seq hV_open hcov
      refine ⟨F.sup id, hF_cov.trans fun z hz => ?_⟩
      rcases mem_iUnion₂.mp hz with ⟨n, hnF, hzn⟩
      exact mem_iUnion₂.mpr ⟨n,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hnF)), hzn⟩
    let step_K : {K : Set SpacetimePt4 // IsCompact K ∧ K ⊆ Ω} → ℕ →
        {K : Set SpacetimePt4 // IsCompact K ∧ K ⊆ Ω} := fun ⟨K, hK, hKΩ⟩ j =>
      let N := max (j + 1) (Classical.choose (hex_fin_cov K hK hKΩ))
      ⟨⋃ n ∈ Finset.range (N + 1), W_seq n,
        ⟨(Finset.range (N + 1)).finite_toSet.isCompact_biUnion fun n _ => hW_cpt n,
         Set.iUnion₂_subset fun n _ => hW_sub_Ω n⟩⟩
    let K_raw : ℕ → {K : Set SpacetimePt4 // IsCompact K ∧ K ⊆ Ω} :=
      Nat.rec ⟨W_seq 0, hW_cpt 0, hW_sub_Ω 0⟩ (fun j Kj => step_K Kj j)
    let K_exh : ℕ → Set SpacetimePt4 := fun j =>
      match j with
      | 0 => ∅
      | 1 => ∅
      | j' + 2 => (K_raw j').1
    have hK_cpt : ∀ j, IsCompact (K_exh j) := fun j => by
      match j with
      | 0 => exact isCompact_empty
      | 1 => exact isCompact_empty
      | j' + 2 => exact (K_raw j').2.1
    have hK_sub_Ω : ∀ j, K_exh j ⊆ Ω := fun j => by
      match j with
      | 0 => exact Set.empty_subset _
      | 1 => exact Set.empty_subset _
      | j' + 2 => exact (K_raw j').2.2
    have hK_sub_int : ∀ j, K_exh j ⊆ interior (K_exh (j + 1)) := fun j => by
      match j with
      | 0 => simp [K_exh]
      | 1 => simp [K_exh]
      | j' + 2 =>
          change (K_raw j').1 ⊆ interior (step_K (K_raw j') j').1
          let N₀ := Classical.choose (hex_fin_cov (K_raw j').1 (K_raw j').2.1 (K_raw j').2.2)
          have hN₀ : (K_raw j').1 ⊆ ⋃ n ∈ Finset.range (N₀ + 1), V_seq n :=
            Classical.choose_spec (hex_fin_cov (K_raw j').1 (K_raw j').2.1 (K_raw j').2.2)
          let N := max (j' + 1) N₀
          have hopen_V : IsOpen (⋃ n ∈ Finset.range (N + 1), V_seq n) :=
            isOpen_biUnion fun n _ => hV_open n
          have hV_sub_step : (⋃ n ∈ Finset.range (N + 1), V_seq n) ⊆
              (step_K (K_raw j') j').1 := by
            intro q hq
            rcases mem_iUnion₂.mp hq with ⟨n, hn, hqn⟩
            exact mem_iUnion₂.mpr ⟨n, hn, hV_sub_W n hqn⟩
          refine hN₀.trans (Subset.trans ?_ (interior_maximal hV_sub_step hopen_V))
          intro q hq
          rcases mem_iUnion₂.mp hq with ⟨n, hn, hqn⟩
          have hn' : n ∈ Finset.range (N + 1) :=
            Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn)
              (Nat.add_le_add_right (le_max_right _ _) 1))
          exact mem_iUnion₂.mpr ⟨n, hn', hqn⟩
    have hK_mono : ∀ {m n : ℕ}, m ≤ n → K_exh m ⊆ K_exh n := by
      intro m n hmn
      induction hmn with
      | refl => exact Subset.rfl
      | @step k _ ih => exact ih.trans ((hK_sub_int k).trans interior_subset)
    have hK_cover : ∀ z ∈ Ω, ∃ j : ℕ, z ∈ interior (K_exh (j + 2)) := fun z hz => by
      obtain ⟨n, hn⟩ := hV_cover z hz
      have hz_W : z ∈ W_seq n := hV_sub_W n hn
      have hW_in : W_seq n ⊆ K_exh (n + 3) := by
        change W_seq n ⊆ (step_K (K_raw n) n).1
        let N := max (n + 1) (Classical.choose (hex_fin_cov (K_raw n).1 (K_raw n).2.1 (K_raw n).2.2))
        have hn_mem : n ∈ Finset.range (N + 1) :=
          Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self n)
            (le_trans (le_max_left _ _) (Nat.le_succ _)))
        exact fun q hq => mem_iUnion₂.mpr ⟨n, hn_mem, hq⟩
      exact ⟨n + 2, hK_sub_int (n + 3) (hW_in hz_W)⟩
    -- Shell decomposition `A_j := K_exh (j + 2) \ interior (K_exh (j + 1))` inside `O_j := interior (K_exh (j + 3)) \ K_exh j`:
    let A_sh : ℕ → Set SpacetimePt4 := fun j => K_exh (j + 2) \ interior (K_exh (j + 1))
    let O_sh : ℕ → Set SpacetimePt4 := fun j => interior (K_exh (j + 3)) \ K_exh j
    have hA_cpt : ∀ j, IsCompact (A_sh j) :=
      fun j => (hK_cpt (j + 2)).diff isOpen_interior
    have hO_open : ∀ j, IsOpen (O_sh j) :=
      fun j => isOpen_interior.sdiff (hK_cpt j).isClosed
    have hA_sub_O : ∀ j, A_sh j ⊆ O_sh j := fun j z ⟨hz1, hz2⟩ =>
      ⟨hK_sub_int (j + 2) hz1, fun hzj => hz2 (hK_sub_int j hzj)⟩
    have hO_sub_Ω : ∀ j, O_sh j ⊆ Ω := fun j =>
      Set.sdiff_subset.trans (interior_subset.trans (hK_sub_Ω (j + 3)))
    have hshell1 : ∀ j : ℕ,
        ∃ (V₁ K₁ : Set SpacetimePt4) (φ₁ : SpacetimePt4 → ℝ),
          IsOpen V₁ ∧ A_sh j ∩ F₁ ⊆ V₁ ∧ V₁ ⊆ U₁_g ∩ O_sh j ∧
          IsCompact K₁ ∧ K₁ ⊆ U₁_g ∩ O_sh j ∧
          ContDiff ℝ (⊤ : ℕ∞) φ₁ ∧
          (∀ z, 0 ≤ φ₁ z ∧ φ₁ z ≤ 1) ∧
          (∀ z ∈ V₁, φ₁ z = 1) ∧
          (∀ z, z ∉ K₁ → φ₁ z = 0) := by
      intro j
      refine exists_smooth_compact_cutoff_euclidean ((hA_cpt j).inter_right hF₁)
        (hU₁_open.inter (hO_open j)) fun z ⟨hzA, hzF₁⟩ => ?_
      have hzΩ : z ∈ Ω := hO_sub_Ω j (hA_sub_O j hzA)
      refine ⟨⟨hzΩ, fun hzF₂ => ?_⟩, hA_sub_O j hzA⟩
      have hm : z ∈ (F₁ ∩ Ω) ∩ (F₂ ∩ Ω) := ⟨⟨hzF₁, hzΩ⟩, ⟨hzF₂, hzΩ⟩⟩
      rw [hdisj] at hm; exact hm
    choose V₁_sh K₁_sh φ₁_sh hV₁_open hA_sub_V₁ hV₁_sub hK₁_cpt hK₁_sub
      hφ₁_cd hφ₁_01 hφ₁_one hφ₁_zero using hshell1
    have hshell2 : ∀ j : ℕ,
        ∃ (V₂ K₂ : Set SpacetimePt4) (φ₂ : SpacetimePt4 → ℝ),
          IsOpen V₂ ∧ A_sh j \ V₁_sh j ⊆ V₂ ∧ V₂ ⊆ U₂_g ∩ O_sh j ∧
          IsCompact K₂ ∧ K₂ ⊆ U₂_g ∩ O_sh j ∧
          ContDiff ℝ (⊤ : ℕ∞) φ₂ ∧
          (∀ z, 0 ≤ φ₂ z ∧ φ₂ z ≤ 1) ∧
          (∀ z ∈ V₂, φ₂ z = 1) ∧
          (∀ z, z ∉ K₂ → φ₂ z = 0) := by
      intro j
      refine exists_smooth_compact_cutoff_euclidean ((hA_cpt j).diff (hV₁_open j))
        (hU₂_open.inter (hO_open j)) fun z ⟨hzA, hz_notV₁⟩ => ?_
      have hzΩ : z ∈ Ω := hO_sub_Ω j (hA_sub_O j hzA)
      refine ⟨⟨hzΩ, fun hzF₁ => hz_notV₁ (hA_sub_V₁ j ⟨hzA, hzF₁⟩)⟩, hA_sub_O j hzA⟩
    choose V₂_sh K₂_sh φ₂_sh _ hA_sub_V₂ _ hK₂_cpt hK₂_sub
      hφ₂_cd hφ₂_01 hφ₂_one hφ₂_zero using hshell2
    -- Local finiteness: for `z ∈ K_exh m` and `j ≥ m`, `z ∉ O_sh j`, so `z ∉ K₁_sh j` and `z ∉ K₂_sh j`!
    have hvanish_ge : ∀ {m j : ℕ} {z : SpacetimePt4},
        z ∈ K_exh m → m ≤ j → z ∉ K₁_sh j ∧ z ∉ K₂_sh j := by
      intro m j z hzm hmj
      have hzKj : z ∈ K_exh j := hK_mono hmj hzm
      exact ⟨fun h1 => (hK₁_sub j h1).2.2 hzKj, fun h2 => (hK₂_sub j h2).2.2 hzKj⟩
    let Φ₁ : SpacetimePt4 → ℝ := fun z => ∑' j : ℕ, φ₁_sh j z
    let Φ₂ : SpacetimePt4 → ℝ := fun z => ∑' j : ℕ, φ₂_sh j z
    have hΦ_eq_fin : ∀ (m : ℕ) {z : SpacetimePt4}, z ∈ interior (K_exh m) →
        Φ₁ z = (∑ j ∈ Finset.range m, φ₁_sh j z) ∧
        Φ₂ z = (∑ j ∈ Finset.range m, φ₂_sh j z) := by
      intro m z hz
      have hzKm : z ∈ K_exh m := interior_subset hz
      refine ⟨tsum_eq_sum fun j hj => hφ₁_zero j z (hvanish_ge hzKm (not_lt.mp (Finset.mem_range.not.mp hj))).1,
              tsum_eq_sum fun j hj => hφ₂_zero j z (hvanish_ge hzKm (not_lt.mp (Finset.mem_range.not.mp hj))).2⟩
    have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ₁ Ω ∧ ContDiffOn ℝ (⊤ : ℕ∞) Φ₂ Ω := by
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · obtain ⟨j₀, hj₀⟩ := hK_cover z hz
        have hev : Φ₁ =ᶠ[nhds z] fun w => ∑ j ∈ Finset.range (j₀ + 2), φ₁_sh j w := by
          filter_upwards [isOpen_interior.mem_nhds hj₀] with w hw
          exact (hΦ_eq_fin (j₀ + 2) hw).1
        have hcd_fin : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun w => ∑ j ∈ Finset.range (j₀ + 2), φ₁_sh j w) z :=
          (ContDiff.sum fun j _ => hφ₁_cd j).contDiffAt
        exact (hcd_fin.congr_of_eventuallyEq hev).contDiffWithinAt
      · obtain ⟨j₀, hj₀⟩ := hK_cover z hz
        have hev : Φ₂ =ᶠ[nhds z] fun w => ∑ j ∈ Finset.range (j₀ + 2), φ₂_sh j w := by
          filter_upwards [isOpen_interior.mem_nhds hj₀] with w hw
          exact (hΦ_eq_fin (j₀ + 2) hw).2
        have hcd_fin : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun w => ∑ j ∈ Finset.range (j₀ + 2), φ₂_sh j w) z :=
          (ContDiff.sum fun j _ => hφ₂_cd j).contDiffAt
        exact (hcd_fin.congr_of_eventuallyEq hev).contDiffWithinAt
    have hΦ_ge_one : ∀ z ∈ Ω, 1 ≤ Φ₁ z + Φ₂ z ∧ 0 ≤ Φ₁ z ∧ 0 ≤ Φ₂ z := by
      intro z hz
      obtain ⟨j_cov, hj_cov⟩ := hK_cover z hz
      have hex_min : ∃ m : ℕ, z ∈ K_exh (m + 2) := ⟨j_cov, interior_subset hj_cov⟩
      let m₀ : ℕ := Nat.find hex_min
      have hm₀_mem : z ∈ K_exh (m₀ + 2) := Nat.find_spec hex_min
      have hm₀_not : z ∉ interior (K_exh (m₀ + 1)) := by
        rcases Nat.eq_zero_or_pos m₀ with hm0 | hm_pos
        · rw [hm0]; simp [K_exh]
        · obtain ⟨k, hmk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
          rw [hmk]
          intro hk
          have hlt : k < m₀ := by omega
          exact Nat.find_min hex_min hlt (interior_subset hk)
      have hz_A : z ∈ A_sh m₀ := ⟨hm₀_mem, hm₀_not⟩
      have hz_int : z ∈ interior (K_exh (m₀ + 3)) := hK_sub_int (m₀ + 2) hm₀_mem
      obtain ⟨heq1, heq2⟩ := hΦ_eq_fin (m₀ + 3) hz_int
      have hnn1 : 0 ≤ Φ₁ z := by
        rw [heq1]; exact Finset.sum_nonneg fun j _ => (hφ₁_01 j z).1
      have hnn2 : 0 ≤ Φ₂ z := by
        rw [heq2]; exact Finset.sum_nonneg fun j _ => (hφ₂_01 j z).1
      have hm₀_range : m₀ ∈ Finset.range (m₀ + 3) := Finset.mem_range.mpr (by omega)
      by_cases hV1 : z ∈ V₁_sh m₀
      · have h1 : 1 ≤ Φ₁ z := by
          rw [heq1]
          calc (1 : ℝ) = φ₁_sh m₀ z := (hφ₁_one m₀ z hV1).symm
            _ ≤ ∑ j ∈ Finset.range (m₀ + 3), φ₁_sh j z :=
                Finset.single_le_sum (fun j _ => (hφ₁_01 j z).1) hm₀_range
        exact ⟨by linarith, hnn1, hnn2⟩
      · have h2 : 1 ≤ Φ₂ z := by
          rw [heq2]
          calc (1 : ℝ) = φ₂_sh m₀ z := (hφ₂_one m₀ z (hA_sub_V₂ m₀ ⟨hz_A, hV1⟩)).symm
            _ ≤ ∑ j ∈ Finset.range (m₀ + 3), φ₂_sh j z :=
                Finset.single_le_sum (fun j _ => (hφ₂_01 j z).1) hm₀_range
        exact ⟨by linarith, hnn1, hnn2⟩
    let W₁ : Set SpacetimePt4 := Ω \ ⋃ j : ℕ, K₂_sh j
    let W₂ : Set SpacetimePt4 := Ω \ ⋃ j : ℕ, K₁_sh j
    have hW₁_open : IsOpen W₁ := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hzΩ, hz_not⟩
      obtain ⟨j₀, hj₀⟩ := hK_cover z hzΩ
      let C_fin : Set SpacetimePt4 := ⋃ j ∈ Finset.range (j₀ + 2), K₂_sh j
      have hC_closed : IsClosed C_fin :=
        ((Finset.range (j₀ + 2)).finite_toSet.isCompact_biUnion fun j _ => hK₂_cpt j).isClosed
      have hz_not_C : z ∉ C_fin := fun h => hz_not (by
        rcases mem_iUnion₂.mp h with ⟨j, _, hzj⟩; exact mem_iUnion.mpr ⟨j, hzj⟩)
      filter_upwards [isOpen_interior.mem_nhds hj₀, hC_closed.isOpen_compl.mem_nhds hz_not_C]
        with w hw_int hw_notC
      refine ⟨hK_sub_Ω (j₀ + 2) (interior_subset hw_int), fun hw_all => ?_⟩
      rcases mem_iUnion.mp hw_all with ⟨j, hwj⟩
      by_cases hj_lt : j < j₀ + 2
      · exact hw_notC (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hwj⟩)
      · exact (hvanish_ge (interior_subset hw_int) (not_lt.mp hj_lt)).2 hwj
    have hW₂_open : IsOpen W₂ := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hzΩ, hz_not⟩
      obtain ⟨j₀, hj₀⟩ := hK_cover z hzΩ
      let C_fin : Set SpacetimePt4 := ⋃ j ∈ Finset.range (j₀ + 2), K₁_sh j
      have hC_closed : IsClosed C_fin :=
        ((Finset.range (j₀ + 2)).finite_toSet.isCompact_biUnion fun j _ => hK₁_cpt j).isClosed
      have hz_not_C : z ∉ C_fin := fun h => hz_not (by
        rcases mem_iUnion₂.mp h with ⟨j, _, hzj⟩; exact mem_iUnion.mpr ⟨j, hzj⟩)
      filter_upwards [isOpen_interior.mem_nhds hj₀, hC_closed.isOpen_compl.mem_nhds hz_not_C]
        with w hw_int hw_notC
      refine ⟨hK_sub_Ω (j₀ + 2) (interior_subset hw_int), fun hw_all => ?_⟩
      rcases mem_iUnion.mp hw_all with ⟨j, hwj⟩
      by_cases hj_lt : j < j₀ + 2
      · exact hw_notC (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hwj⟩)
      · exact (hvanish_ge (interior_subset hw_int) (not_lt.mp hj_lt)).1 hwj
    let χ : SpacetimePt4 → ℝ := fun z => if z ∈ Ω then Φ₁ z / (Φ₁ z + Φ₂ z) else 0
    have hχ_eq : Set.EqOn χ (fun z => Φ₁ z / (Φ₁ z + Φ₂ z)) Ω := fun z hz => by dsimp only [χ]; simp [hz]
    have hχ_cd : ContDiffOn ℝ (⊤ : ℕ∞) χ Ω := by
      refine (hΦ_cd.1.div (hΦ_cd.1.add hΦ_cd.2) ?_).congr hχ_eq
      intro z hz
      exact (lt_of_lt_of_le zero_lt_one (hΦ_ge_one z hz).1).ne'
    refine ⟨W₁, W₂, χ, hW₁_open, Set.sdiff_subset, ?_, hW₂_open, Set.sdiff_subset, ?_,
      hχ_cd, ?_, ?_, ?_⟩
    · rintro z ⟨hzF₁, hzΩ⟩
      refine ⟨hzΩ, fun h => ?_⟩
      rcases mem_iUnion.mp h with ⟨j, hzj⟩
      exact (hK₂_sub j hzj).1.2 hzF₁
    · rintro z ⟨hzF₂, hzΩ⟩
      refine ⟨hzΩ, fun h => ?_⟩
      rcases mem_iUnion.mp h with ⟨j, hzj⟩
      exact (hK₁_sub j hzj).1.2 hzF₂
    · intro z
      by_cases hz : z ∈ Ω
      · obtain ⟨hsum, h1, h2⟩ := hΦ_ge_one z hz
        have hden : 0 < Φ₁ z + Φ₂ z := lt_of_lt_of_le zero_lt_one hsum
        dsimp only [χ]; simp only [hz, ↓reduceIte]
        exact ⟨div_nonneg h1 hden.le, (div_le_one hden).mpr (by linarith)⟩
      · dsimp only [χ]; simp only [hz, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
    · rintro z ⟨hzΩ, hz_not⟩
      obtain ⟨j₀, hj₀⟩ := hK_cover z hzΩ
      have hΦ₂_0 : Φ₂ z = 0 := by
        rw [(hΦ_eq_fin (j₀ + 2) hj₀).2]
        exact Finset.sum_eq_zero fun j _ =>
          hφ₂_zero j z fun hzj => hz_not (mem_iUnion.mpr ⟨j, hzj⟩)
      obtain ⟨hsum, _, _⟩ := hΦ_ge_one z hzΩ
      have hΦ₁_pos : 0 < Φ₁ z := by linarith
      dsimp only [χ]; simp only [hzΩ, ↓reduceIte, hΦ₂_0, add_zero, div_self hΦ₁_pos.ne']
    · rintro z ⟨hzΩ, hz_not⟩
      obtain ⟨j₀, hj₀⟩ := hK_cover z hzΩ
      have hΦ₁_0 : Φ₁ z = 0 := by
        rw [(hΦ_eq_fin (j₀ + 2) hj₀).1]
        exact Finset.sum_eq_zero fun j _ =>
          hφ₁_zero j z fun hzj => hz_not (mem_iUnion.mpr ⟨j, hzj⟩)
      dsimp only [χ]; simp only [hzΩ, ↓reduceIte, hΦ₁_0, zero_div]
  · have hΩ_empty : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hΩ_empty
    exact ⟨∅, ∅, fun _ => 0, isOpen_empty, Subset.rfl, by simp, isOpen_empty, Subset.rfl,
      by simp, contDiffOn_empty, fun _ => ⟨le_rfl, zero_le_one⟩, by simp, by simp⟩



/-- Shrunk precompact connected open synchronous patch `Q ⊆ S.P` around `(0 : SpacetimePt4)` with
`closure Q ⊆ S.P`, `mkSpacetimePt4 S.u_slice 0 ∈ Q ∩ S.P_old`, and past convergence inside `Q`
of any `IsSyncFutureCausalSeg4` ray trapped in `Q \ maxSyncDomain4 S`. -/
lemma exists_shrunk_gluing_patch_Q
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T) :
    ∃ (ε_Q : ℝ) (Q : Set SpacetimePt4),
      0 < ε_Q ∧
      S.u_base + ε_Q < S.u_slice ∧
      IsOpen Q ∧
      IsPreconnected Q ∧
      (0 : SpacetimePt4) ∈ Q ∧
      Q ⊆ S.P ∧
      closure Q ⊆ S.P ∧
      IsCompact (closure Q) ∧
      mkSpacetimePt4 S.u_slice 0 ∈ Q ∩ S.P_old ∧
      (∀ {s₀ : ℝ} {σ : ℝ → SpacetimePt4},
        (∀ s ≤ s₀, σ s ∈ Q ∧ σ s ∉ maxSyncDomain4 S) →
        (∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → s₂ ≤ s₀ → IsSyncFutureCausalSeg4 T.g_sync Q s₁ s₂ σ) →
        ∃ q_lim ∈ Q, Tendsto σ atBot (nhds q_lim)) := by
  have hmax := (syncPastLocalIsometry4_max hR hΛ S).1
  have h0_P : (0 : SpacetimePt4) ∈ S.P := S.htip_mem_P
  have h0_def := h0_P; rw [S.hP_def] at h0_def
  obtain ⟨_, h0_frust, hF0_neg⟩ := h0_def
  have h00 : (0 : SpacetimePt4) 0 = 0 := rfl
  have hsp0 : spatialPart4 0 = 0 := by ext i; rfl
  rw [h00, hsp0, norm_zero] at h0_frust
  let ε_Q : ℝ :=
    min ((S.u_slice - S.u_base) / 2)
      (min ((S.r_base - (5 / 4 : ℝ) * (0 - S.u_base)) / 2) ((- S.F_top 0) / 2))
  have hε_pos : 0 < ε_Q :=
    lt_min (div_pos (sub_pos.mpr S.hu_base_lt_slice) zero_lt_two)
      (lt_min (half_pos h0_frust) (div_pos (neg_pos.mpr hF0_neg) zero_lt_two))
  have hub_eps_lt_sl : S.u_base + ε_Q < S.u_slice := by
    have h1 : ε_Q ≤ (S.u_slice - S.u_base) / 2 := min_le_left _ _
    linarith [S.hu_base_lt_slice]
  have hε_frust0 : ε_Q < S.r_base - (5 / 4 : ℝ) * (0 - S.u_base) :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self h0_frust)
  have hF0_lt_eps : S.F_top 0 < - ε_Q := by
    have h1 : ε_Q ≤ (- S.F_top 0) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  let Q_raw : Set SpacetimePt4 :=
    {z ∈ S.P |
      S.u_base + ε_Q < z 0 ∧
      ‖spatialPart4 z‖ < (S.r_base - ε_Q) - (5 / 4 : ℝ) * (z 0 - S.u_base) ∧
      S.F_top z < - ε_Q * Real.exp (S.C_H * (z 0))}
  have hQraw_open : IsOpen Q_raw := by
    let O_geom : Set SpacetimePt4 :=
      {z : SpacetimePt4 |
        S.u_base + ε_Q < z 0 ∧
        ‖spatialPart4 z‖ < (S.r_base - ε_Q) - (5 / 4 : ℝ) * (z 0 - S.u_base)}
    have hO_geom : IsOpen O_geom :=
      (isOpen_lt continuous_const (coordCLM4 0).continuous).inter
        (isOpen_lt (continuous_norm.comp continuous_spatialPart4)
          (continuous_const.sub (continuous_const.mul ((coordCLM4 0).continuous.sub continuous_const))))
    have hF_diff_cont : ContinuousOn
        (fun z : SpacetimePt4 => S.F_top z + ε_Q * Real.exp (S.C_H * (z 0))) S.P :=
      (S.hF_top_cont.mono S.hP_sub_sync).add
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (coordCLM4 0).continuous))).continuousOn
    have hO_F : IsOpen {z ∈ S.P | S.F_top z + ε_Q * Real.exp (S.C_H * (z 0)) < 0} :=
      hF_diff_cont.isOpen_inter_preimage S.hP_open isOpen_Iio
    have heq : Q_raw = O_geom ∩ {z ∈ S.P | S.F_top z + ε_Q * Real.exp (S.C_H * (z 0)) < 0} := by
      ext z; constructor
      · rintro ⟨hzP, h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, hzP, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, hzP, h3⟩; exact ⟨hzP, h1, h2, by linarith⟩
    rw [heq]; exact hO_geom.inter hO_F
  have h0_Qraw : (0 : SpacetimePt4) ∈ Q_raw := by
    refine ⟨h0_P, by rw [h00]; linarith [S.hu_slice_neg], ?_, ?_⟩
    · rw [h00, hsp0, norm_zero]; linarith
    · rw [h00, mul_zero, Real.exp_zero, mul_one]; exact hF0_lt_eps
  let Q : Set SpacetimePt4 := connectedComponentIn Q_raw (0 : SpacetimePt4)
  have hQ_open : IsOpen Q := hQraw_open.connectedComponentIn
  have hQ_pre : IsPreconnected Q := isPreconnected_connectedComponentIn
  have h0_Q : (0 : SpacetimePt4) ∈ Q := mem_connectedComponentIn h0_Qraw
  have hQ_sub_raw : Q ⊆ Q_raw := connectedComponentIn_subset Q_raw 0
  have hQ_sub_P : Q ⊆ S.P := hQ_sub_raw.trans fun _ hz => hz.1
  have hP_sub_cb : S.P ⊆ Metric.closedBall (0 : SpacetimePt4) (T.r_sync / 2) := by
    intro z hz
    have hu_lt := S.hP_u_lt z hz
    have hz_def := hz; rw [S.hP_def] at hz_def
    have hu_ge : - (T.r_sync / 16) < z 0 := lt_of_le_of_lt S.hu_base_ge hz_def.1
    have hu_abs : |z 0| ≤ T.r_sync / 8 := abs_le.mpr ⟨by linarith [T.hr_sync_pos], hu_lt.le⟩
    have hx_le : ‖spatialPart4 z‖ ≤ T.r_sync / 8 := by
      linarith [hz_def.2.1, S.hr_base_le, hz_def.1]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + ‖spatialPart4 z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_three]
      have h1 : (spatialPart4 z) 0 = z 1 := rfl
      have h2 : (spatialPart4 z) 1 = z 2 := rfl
      have h3 : (spatialPart4 z) 2 = z 3 := rfl
      rw [h1, h2, h3]; simp only [Real.norm_eq_abs, sq_abs]; ring
    have hnorm_le : ‖z‖ ≤ T.r_sync / 2 := by
      have hnn : 0 ≤ T.r_sync / 2 := by linarith [T.hr_sync_pos]
      rw [← sq_le_sq₀ (norm_nonneg z) hnn, hsq]
      have h0_sq : (z 0) ^ 2 ≤ (T.r_sync / 8) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      have hx_sq : ‖spatialPart4 z‖ ^ 2 ≤ (T.r_sync / 8) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx_le 2
      nlinarith [T.hr_sync_pos]
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hclQ_sub_cb : closure Q ⊆ Metric.closedBall (0 : SpacetimePt4) (T.r_sync / 2) :=
    closure_minimal (hQ_sub_P.trans hP_sub_cb) Metric.isClosed_closedBall
  have hclQ_cpt : IsCompact (closure Q) :=
    (isCompact_closedBall (0 : SpacetimePt4) (T.r_sync / 2)).of_isClosed_subset
      isClosed_closure hclQ_sub_cb
  have hcb_sub_sync : Metric.closedBall (0 : SpacetimePt4) (T.r_sync / 2) ⊆ T.U_sync := by
    rw [T.hU_sync_def]; exact Metric.closedBall_subset_ball (half_lt_self T.hr_sync_pos)
  have hclQ_sub_P : closure Q ⊆ S.P := by
    intro q hq
    have hq_raw : q ∈ closure Q_raw := closure_mono hQ_sub_raw hq
    have hq_sync : q ∈ T.U_sync := hcb_sub_sync (hclQ_sub_cb hq)
    have h1_cl : IsClosed {z : SpacetimePt4 | S.u_base + ε_Q ≤ z 0} :=
      isClosed_le continuous_const (coordCLM4 0).continuous
    have h2_cl : IsClosed {z : SpacetimePt4 |
        ‖spatialPart4 z‖ ≤ (S.r_base - ε_Q) - (5 / 4 : ℝ) * (z 0 - S.u_base)} :=
      isClosed_le (continuous_norm.comp continuous_spatialPart4)
        (continuous_const.sub (continuous_const.mul ((coordCLM4 0).continuous.sub continuous_const)))
    have h1 : S.u_base + ε_Q ≤ q 0 :=
      closure_minimal (fun z (hz : z ∈ Q_raw) => hz.2.1.le) h1_cl hq_raw
    have h2 : ‖spatialPart4 q‖ ≤ (S.r_base - ε_Q) - (5 / 4 : ℝ) * (q 0 - S.u_base) :=
      closure_minimal (fun z (hz : z ∈ Q_raw) => hz.2.2.1.le) h2_cl hq_raw
    obtain ⟨z_seq, hz_seq_mem, hz_tend⟩ := mem_closure_iff_seq_limit.mp hq_raw
    have hF_cont_q : ContinuousAt S.F_top q :=
      S.hF_top_cont.continuousAt (T.hU_sync_open.mem_nhds hq_sync)
    have hrhs_cont : Continuous (fun z : SpacetimePt4 => - ε_Q * Real.exp (S.C_H * (z 0))) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (coordCLM4 0).continuous))
    have hF_le : S.F_top q ≤ - ε_Q * Real.exp (S.C_H * (q 0)) :=
      le_of_tendsto_of_tendsto (hF_cont_q.tendsto.comp hz_tend)
        ((hrhs_cont.tendsto q).comp hz_tend)
        (Eventually.of_forall fun n => (hz_seq_mem n).2.2.2.le)
    have hexp_pos : 0 < ε_Q * Real.exp (S.C_H * (q 0)) := mul_pos hε_pos (Real.exp_pos _)
    rw [S.hP_def]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hpast_Qraw : ∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      S.u_base + ε_Q < u₁ → u₁ ≤ u₂ →
      IsSyncTimeCausalCurve4 T.g_sync S.P u₁ u₂ γ →
      mkSpacetimePt4 u₂ (γ u₂) ∈ Q_raw →
      ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u (γ u) ∈ Q_raw := by
    intro u₁ u₂ γ hu₁ hu₁₂ hγ hz₂ u hu
    have hu_gt_ub : S.u_base < u₁ := by linarith
    have hγ_sync : IsSyncTimeCausalCurve4 T.g_sync T.U_sync u₁ u₂ γ :=
      ⟨hγ.le_u, fun r hr => S.hP_sub_sync (hγ.maps_to r hr), hγ.lipschitz, hγ.ae_spatial_speed⟩
    obtain ⟨hz_P, hnorm_bd, hF_bd⟩ := S.hpast_P_quant hu_gt_ub hu₁₂ hγ_sync hz₂.1 u hu
    refine ⟨hz_P, by rw [mkSpacetimePt4_zero]; linarith [hu.1], ?_, ?_⟩
    · rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      have hz₂_fr := hz₂.2.2.1
      rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4] at hz₂_fr
      linarith
    · rw [mkSpacetimePt4_zero]
      have hz₂_F := hz₂.2.2.2
      rw [mkSpacetimePt4_zero] at hz₂_F
      have hexp_pos : 0 < Real.exp (- S.C_H * (u₂ - u)) := Real.exp_pos _
      calc S.F_top (mkSpacetimePt4 u (γ u))
          ≤ Real.exp (- S.C_H * (u₂ - u)) * S.F_top (mkSpacetimePt4 u₂ (γ u₂)) := hF_bd
        _ < Real.exp (- S.C_H * (u₂ - u)) * (- ε_Q * Real.exp (S.C_H * u₂)) :=
            mul_lt_mul_of_pos_left hz₂_F hexp_pos
        _ = - ε_Q * (Real.exp (- S.C_H * (u₂ - u)) * Real.exp (S.C_H * u₂)) := by ring
        _ = - ε_Q * Real.exp (S.C_H * u) := by
            rw [← Real.exp_add]; congr 2; ring
  have hpast_Q : ∀ {u₁ u₂ : ℝ} {γ : ℝ → Vec3},
      S.u_base + ε_Q < u₁ → u₁ ≤ u₂ →
      IsSyncTimeCausalCurve4 T.g_sync S.P u₁ u₂ γ →
      mkSpacetimePt4 u₂ (γ u₂) ∈ Q →
      ∀ u ∈ Icc u₁ u₂, mkSpacetimePt4 u (γ u) ∈ Q := by
    intro u₁ u₂ γ hu₁ hu₁₂ hγ hz₂_Q u hu
    let φ_c : ℝ → SpacetimePt4 := fun r => mkSpacetimePt4 r (γ r)
    have hφ_cont : ContinuousOn φ_c (Icc u₁ u₂) := by
      have heq : φ_c = fun r => r • basisE4 0 +
          ∑ i : Fin 3, (γ r i) • basisE4 (spatialIdx4 i) := by
        funext r; dsimp only [φ_c]; rw [mkSpacetimePt4_eq_basis_sum]
      rw [heq]
      refine (continuousOn_id.smul continuousOn_const).add (continuousOn_finsetSum _ fun i _ => ?_)
      exact (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp_continuousOn
        hγ.lipschitz.continuousOn).smul continuousOn_const)
    have himg_pre : IsPreconnected (φ_c '' Icc u₁ u₂) := isPreconnected_Icc.image _ hφ_cont
    have himg_raw : φ_c '' Icc u₁ u₂ ⊆ Q_raw := by
      rintro _ ⟨r, hr, rfl⟩
      exact hpast_Qraw hu₁ hu₁₂ hγ (hQ_sub_raw hz₂_Q) r hr
    have hunion_pre : IsPreconnected (Q ∪ φ_c '' Icc u₁ u₂) :=
      hQ_pre.union' ⟨φ_c u₂, hz₂_Q, Set.mem_image_of_mem φ_c ⟨hu₁₂, le_rfl⟩⟩ himg_pre
    have hunion_sub : Q ∪ φ_c '' Icc u₁ u₂ ⊆ Q :=
      hunion_pre.subset_connectedComponentIn (Or.inl h0_Q) (Set.union_subset hQ_sub_raw himg_raw)
    exact hunion_sub (Or.inr (Set.mem_image_of_mem φ_c hu))
  have hsl_Q_old : mkSpacetimePt4 S.u_slice 0 ∈ Q ∩ S.P_old := by
    have hγ0 : IsSyncTimeCausalCurve4 T.g_sync S.P S.u_slice 0 (fun _ => 0) := by
      refine ⟨S.hu_slice_neg.le, fun r hr => ?_, (LipschitzWith.const' 0).lipschitzOnWith, ?_⟩
      · have h0_eq : (0 : Vec3) = spatialPart4 (0 : SpacetimePt4) := hsp0.symm
        rw [h0_eq]
        exact S.hvert_down_P 0 h0_P r ⟨lt_of_lt_of_le S.hu_base_lt_slice hr.1, hr.2⟩
      · refine Eventually.of_forall fun r _ => ?_
        have hd0 : (fun i : Fin 3 => deriv (fun _ : ℝ => (0 : Vec3) i) r) = 0 := by ext i; simp
        dsimp only; rw [hd0, Matrix.mulVec_zero, dotProduct_zero]; norm_num
    have h0_mk : mkSpacetimePt4 0 (0 : Vec3) = 0 := by
      ext μ; fin_cases μ <;> simp [mkSpacetimePt4]
    have hsl_Q : mkSpacetimePt4 S.u_slice 0 ∈ Q :=
      hpast_Q hub_eps_lt_sl S.hu_slice_neg.le hγ0 (by rwa [h0_mk]) S.u_slice ⟨le_rfl, S.hu_slice_neg.le⟩
    have hsl_old : mkSpacetimePt4 S.u_slice 0 ∈ S.P_old :=
      S.hlow_in_P_old _ (hQ_sub_P hsl_Q)
        (by rw [mkSpacetimePt4_zero]; linarith [S.hu_slice_neg])
    exact ⟨hsl_Q, hsl_old⟩
  refine ⟨ε_Q, Q, hε_pos, hub_eps_lt_sl, hQ_open, hQ_pre, h0_Q, hQ_sub_P, hclQ_sub_P, hclQ_cpt,
    hsl_Q_old, ?_⟩
  intro s₀ σ hσ_trap hσ_seg
  have hgt_sl2 : ∀ s ≤ s₀, S.u_slice / 2 < σ s 0 := by
    intro s hs
    by_contra hle
    have h_old : σ s ∈ S.P_old :=
      S.hlow_in_P_old _ (hQ_sub_P (hσ_trap s hs).1) (not_lt.mp hle)
    exact (hσ_trap s hs).2 (hmax.hP_old_sub h_old)
  -- Convert any segment `[s₁, s₂]` (`s₁ ≤ s₂ ≤ s₀`) into an `IsSyncTimeCausalCurve4` on `S.P`:
  have hseg_time : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → s₂ ≤ s₀ →
      ∃ γ : ℝ → Vec3,
        IsSyncTimeCausalCurve4 T.g_sync S.P (σ s₁ 0) (σ s₂ 0) γ ∧
        γ (σ s₁ 0) = spatialPart4 (σ s₁) ∧
        γ (σ s₂ 0) = spatialPart4 (σ s₂) := by
    intro s₁ s₂ hs₁₂ hs₂₀
    have hσ_P : IsSyncFutureCausalSeg4 T.g_sync S.P s₁ s₂ σ :=
      ⟨hs₁₂, fun r hr => hQ_sub_P ((hσ_seg s₁ s₂ hs₁₂ hs₂₀).maps_to r hr),
       (hσ_seg s₁ s₂ hs₁₂ hs₂₀).lipschitz, (hσ_seg s₁ s₂ hs₁₂ hs₂₀).ae_causal⟩
    obtain ⟨γ, hγ, ha, hb, _, _⟩ := exists_syncTimeCausalCurve4_of_futureCausalSeg
      (fun z hz => T.hg_sync_sync z (S.hP_sub_sync hz))
      (fun z hz => T.hg_sync_vac.lorentzian.symm z (S.hP_sub_sync hz))
      (fun z hz => T.hg_sync_near_mink z (S.hP_sub_sync hz))
      (fun i j => (T.hg_sync_cd (spatialIdx4 i) (spatialIdx4 j)).continuousOn.mono S.hP_sub_sync)
      hσ_P
    exact ⟨γ, hγ, ha, hb⟩
  have hu_mono_lip : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → s₂ ≤ s₀ →
      σ s₁ 0 ≤ σ s₂ 0 ∧
      ‖spatialPart4 (σ s₂) - spatialPart4 (σ s₁)‖ ≤ 2 * (σ s₂ 0 - σ s₁ 0) := by
    intro s₁ s₂ hs₁₂ hs₂₀
    obtain ⟨γ, hγ, ha, hb⟩ := hseg_time hs₁₂ hs₂₀
    refine ⟨hγ.le_u, ?_⟩
    have hd := hγ.lipschitz.dist_le_mul (σ s₂ 0) ⟨hγ.le_u, le_rfl⟩ (σ s₁ 0) ⟨le_rfl, hγ.le_u⟩
    rw [hb, ha, dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hγ.le_u)] at hd
    simpa using hd
  -- `s ↦ σ s 0` on `Iic s₀` is bounded below and nondecreasing, so converges to `u_lim := sInf ...` as `s → -∞`:
  let U_vals : Set ℝ := (fun s => σ s 0) '' Iic s₀
  have hU_ne : U_vals.Nonempty := ⟨σ s₀ 0, s₀, le_rfl, rfl⟩
  have hU_bdd : BddBelow U_vals := ⟨S.u_slice / 2, by
    rintro _ ⟨s, hs, rfl⟩; exact (hgt_sl2 s hs).le⟩
  let u_lim : ℝ := sInf U_vals
  have hu_lim_ge : S.u_slice / 2 ≤ u_lim := le_csInf hU_ne (by
    rintro _ ⟨s, hs, rfl⟩; exact (hgt_sl2 s hs).le)
  have hu_lim_le : ∀ s ≤ s₀, u_lim ≤ σ s 0 := fun s hs =>
    csInf_le hU_bdd ⟨s, hs, rfl⟩
  have hu_tend : Tendsto (fun s => σ s 0) atBot (nhds u_lim) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨u_e, ⟨s_e, hs_e, rfl⟩, hu_e_lt⟩ := Real.lt_sInf_add_pos hU_ne hε
    refine Filter.eventually_atBot.mpr ⟨min s_e s₀, fun s hs => ?_⟩
    have hs_le_se : s ≤ s_e := le_trans hs (min_le_left _ _)
    have hs_le_s0 : s ≤ s₀ := le_trans hs (min_le_right _ _)
    have hle1 : u_lim ≤ σ s 0 := hu_lim_le s hs_le_s0
    have hle2 : σ s 0 ≤ σ s_e 0 := (hu_mono_lip hs_le_se hs_e).1
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  -- Cauchy sequence `x_seq n := spatialPart4 (σ (s₀ - n))` in complete `Vec3`:
  let s_seq : ℕ → ℝ := fun n => s₀ - (n : ℝ)
  have hs_seq_le : ∀ n : ℕ, s_seq n ≤ s₀ := fun n => by
    change s₀ - (n : ℝ) ≤ s₀; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx_cauchy : CauchySeq (fun n : ℕ => spatialPart4 (σ (s_seq n))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε4 : 0 < ε / 4 := by positivity
    obtain ⟨u_e, ⟨s_e, hs_e, rfl⟩, hu_e_lt⟩ := Real.lt_sInf_add_pos hU_ne hε4
    obtain ⟨N, hN⟩ := exists_nat_gt (s₀ - s_e)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm_se : s_seq m ≤ s_e := by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      change s₀ - (m : ℝ) ≤ s_e; linarith
    have hn_se : s_seq n ≤ s_e := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      change s₀ - (n : ℝ) ≤ s_e; linarith
    rcases le_total (s_seq m) (s_seq n) with hmn | hnm
    · rw [dist_eq_norm, norm_sub_rev]
      have h1 := (hu_mono_lip hmn (hs_seq_le n)).2
      have h2 : σ (s_seq n) 0 ≤ σ s_e 0 := (hu_mono_lip hn_se hs_e).1
      have h3 : u_lim ≤ σ (s_seq m) 0 := hu_lim_le _ (hs_seq_le m)
      linarith
    · rw [dist_eq_norm]
      have h1 := (hu_mono_lip hnm (hs_seq_le m)).2
      have h2 : σ (s_seq m) 0 ≤ σ s_e 0 := (hu_mono_lip hm_se hs_e).1
      have h3 : u_lim ≤ σ (s_seq n) 0 := hu_lim_le _ (hs_seq_le n)
      linarith
  obtain ⟨x_lim, hx_seq_tend⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hx_tend : Tendsto (fun s => spatialPart4 (σ s)) atBot (nhds x_lim) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨u_e, ⟨s_e, hs_e, rfl⟩, hu_e_lt⟩ := Real.lt_sInf_add_pos hU_ne (show 0 < ε / 6 by positivity)
    rw [Metric.tendsto_atTop] at hx_seq_tend
    obtain ⟨N₁, hN₁⟩ := hx_seq_tend (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (s₀ - s_e)
    let N := max N₁ N₂
    have hN_se : s_seq N ≤ s_e := by
      have : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      change s₀ - (N : ℝ) ≤ s_e; linarith
    refine Filter.eventually_atBot.mpr ⟨s_seq N, fun s hs => ?_⟩
    have hs_s0 : s ≤ s₀ := le_trans hs (hs_seq_le N)
    have h1 : dist (spatialPart4 (σ s)) (spatialPart4 (σ (s_seq N))) ≤
        2 * (σ (s_seq N) 0 - σ s 0) := by
      rw [dist_comm, dist_eq_norm]; exact (hu_mono_lip hs (hs_seq_le N)).2
    have h2 : σ (s_seq N) 0 ≤ σ s_e 0 := (hu_mono_lip hN_se hs_e).1
    have h3 : u_lim ≤ σ s 0 := hu_lim_le s hs_s0
    have h4 : dist (spatialPart4 (σ (s_seq N))) x_lim < ε / 3 := hN₁ N (le_max_left _ _)
    linarith [dist_triangle (spatialPart4 (σ s)) (spatialPart4 (σ (s_seq N))) x_lim]
  let q_lim : SpacetimePt4 := mkSpacetimePt4 u_lim x_lim
  have hσ_tend : Tendsto σ atBot (nhds q_lim) := by
    have hrew : σ = fun s =>
        (σ s 0) • basisE4 0 + ∑ i : Fin 3, (spatialPart4 (σ s) i) • basisE4 (spatialIdx4 i) := by
      funext s
      conv_lhs => rw [← mkSpacetimePt4_eta (σ s)]
      exact mkSpacetimePt4_eq_basis_sum (σ s 0) (spatialPart4 (σ s))
    have hqlim_eq : q_lim =
        u_lim • basisE4 0 + ∑ i : Fin 3, (x_lim i) • basisE4 (spatialIdx4 i) :=
      mkSpacetimePt4_eq_basis_sum u_lim x_lim
    rw [hrew, hqlim_eq]
    refine (hu_tend.smul_const (basisE4 0)).add (tendsto_finsetSum _ fun i _ => ?_)
    exact (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.tendsto x_lim).comp hx_tend).smul_const _
  -- Show `q_lim ∈ closure Q` and `q_lim ∈ Q_raw`, hence `q_lim ∈ Q`!
  have hs_seq_atBot : Tendsto s_seq atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (s₀ - b)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    change s₀ - (n : ℝ) ≤ b; linarith
  have hσ_seq_tend : Tendsto (σ ∘ s_seq) atTop (nhds q_lim) := hσ_tend.comp hs_seq_atBot
  have hqlim_clQ : q_lim ∈ closure Q :=
    mem_closure_of_tendsto hσ_seq_tend
      (Eventually.of_forall fun n => (hσ_trap (s_seq n) (hs_seq_le n)).1)
  have hqlim_P : q_lim ∈ S.P := hclQ_sub_P hqlim_clQ
  have hqlim_sync : q_lim ∈ T.U_sync := S.hP_sub_sync hqlim_P
  -- Quantitative past barrier from `s₀` down to `s_seq n`:
  have hz₀_raw : σ s₀ ∈ Q_raw := hQ_sub_raw (hσ_trap s₀ le_rfl).1
  have hseq_bar : ∀ n : ℕ,
      ‖spatialPart4 (σ (s_seq n))‖ ≤
        (S.r_base - (5 / 4 : ℝ) * (σ (s_seq n) 0 - S.u_base)) -
          ((S.r_base - (5 / 4 : ℝ) * (σ s₀ 0 - S.u_base)) - ‖spatialPart4 (σ s₀)‖) ∧
      S.F_top (σ (s_seq n)) ≤
        Real.exp (- S.C_H * (σ s₀ 0 - σ (s_seq n) 0)) * S.F_top (σ s₀) := by
    intro n
    obtain ⟨γ, hγ, ha, hb⟩ := hseg_time (hs_seq_le n) le_rfl
    have hγ_sync : IsSyncTimeCausalCurve4 T.g_sync T.U_sync (σ (s_seq n) 0) (σ s₀ 0) γ :=
      ⟨hγ.le_u, fun r hr => S.hP_sub_sync (hγ.maps_to r hr), hγ.lipschitz, hγ.ae_spatial_speed⟩
    have hu_gt : S.u_base < σ (s_seq n) 0 := by
      linarith [hgt_sl2 (s_seq n) (hs_seq_le n), S.hu_base_lt_slice, S.hu_slice_neg]
    have hmk_s0 : mkSpacetimePt4 (σ s₀ 0) (γ (σ s₀ 0)) ∈ S.P := by
      rw [hb, mkSpacetimePt4_eta]; exact hz₀_raw.1
    obtain ⟨_, hnb, hFb⟩ :=
      S.hpast_P_quant hu_gt hγ.le_u hγ_sync hmk_s0 (σ (s_seq n) 0) ⟨le_rfl, hγ.le_u⟩
    rw [ha, hb, mkSpacetimePt4_eta, mkSpacetimePt4_eta] at hFb
    rw [ha, hb] at hnb
    exact ⟨hnb, hFb⟩
  have hqlim_raw : q_lim ∈ Q_raw := by
    have hql0 : q_lim 0 = u_lim := rfl
    have hqlx : spatialPart4 q_lim = x_lim := spatialPart4_mkSpacetimePt4 u_lim x_lim
    refine ⟨hqlim_P, ?_, ?_, ?_⟩
    · rw [hql0]; linarith [hu_lim_ge, hub_eps_lt_sl, S.hu_slice_neg]
    · rw [hql0, hqlx]
      have hlhs_t' : Tendsto (fun n : ℕ => ‖spatialPart4 (σ (s_seq n))‖) atTop (nhds ‖x_lim‖) :=
        (continuous_norm.tendsto x_lim).comp hx_seq_tend
      let δ_gap : ℝ := (S.r_base - (5 / 4 : ℝ) * (σ s₀ 0 - S.u_base)) - ‖spatialPart4 (σ s₀)‖
      have hδ_gt : ε_Q < δ_gap := by
        dsimp only [δ_gap]; linarith [hz₀_raw.2.2.1]
      have hrhs_t : Tendsto
          (fun n : ℕ => (S.r_base - (5 / 4 : ℝ) * (σ (s_seq n) 0 - S.u_base)) - δ_gap) atTop
          (nhds ((S.r_base - (5 / 4 : ℝ) * (u_lim - S.u_base)) - δ_gap)) := by
        have hu_seq_t : Tendsto (fun n : ℕ => σ (s_seq n) 0) atTop (nhds u_lim) :=
          hu_tend.comp hs_seq_atBot
        exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hu_seq_t.sub tendsto_const_nhds))).sub
          tendsto_const_nhds
      have hle_lim := le_of_tendsto_of_tendsto hlhs_t' hrhs_t
        (Eventually.of_forall fun n => (hseq_bar n).1)
      linarith
    · rw [hql0]
      have hF_t : Tendsto (fun n : ℕ => S.F_top (σ (s_seq n))) atTop (nhds (S.F_top q_lim)) :=
        (S.hF_top_cont.continuousAt (T.hU_sync_open.mem_nhds hqlim_sync)).tendsto.comp hσ_seq_tend
      have hu_seq_t : Tendsto (fun n : ℕ => σ (s_seq n) 0) atTop (nhds u_lim) :=
        hu_tend.comp hs_seq_atBot
      have hrhs_t : Tendsto
          (fun n : ℕ => Real.exp (- S.C_H * (σ s₀ 0 - σ (s_seq n) 0)) * S.F_top (σ s₀)) atTop
          (nhds (Real.exp (- S.C_H * (σ s₀ 0 - u_lim)) * S.F_top (σ s₀))) :=
        ((Real.continuous_exp.tendsto _).comp
          (tendsto_const_nhds.mul (tendsto_const_nhds.sub hu_seq_t))).mul tendsto_const_nhds
      have hle_lim := le_of_tendsto_of_tendsto hF_t hrhs_t
        (Eventually.of_forall fun n => (hseq_bar n).2)
      have hexp_pos : 0 < Real.exp (- S.C_H * (σ s₀ 0 - u_lim)) := Real.exp_pos _
      calc S.F_top q_lim
          ≤ Real.exp (- S.C_H * (σ s₀ 0 - u_lim)) * S.F_top (σ s₀) := hle_lim
        _ < Real.exp (- S.C_H * (σ s₀ 0 - u_lim)) * (- ε_Q * Real.exp (S.C_H * (σ s₀ 0))) :=
            mul_lt_mul_of_pos_left hz₀_raw.2.2.2 hexp_pos
        _ = - ε_Q * (Real.exp (- S.C_H * (σ s₀ 0 - u_lim)) * Real.exp (S.C_H * (σ s₀ 0))) := by ring
        _ = - ε_Q * Real.exp (S.C_H * u_lim) := by rw [← Real.exp_add]; congr 2; ring
  -- Since `q_lim ∈ closure Q` and `C_q := connectedComponentIn Q_raw q_lim` is open (`hQraw_open.connectedComponentIn`) with `q_lim ∈ C_q`, `C_q ∩ Q` is nonempty, hence `q_lim ∈ C_q ⊆ Q`!
  let C_q : Set SpacetimePt4 := connectedComponentIn Q_raw q_lim
  have hCq_open : IsOpen C_q := hQraw_open.connectedComponentIn
  have hqlim_Cq : q_lim ∈ C_q := mem_connectedComponentIn hqlim_raw
  obtain ⟨w, hw_Cq, hw_Q⟩ := mem_closure_iff.mp hqlim_clQ C_q hCq_open hqlim_Cq
  have hunion_pre : IsPreconnected (Q ∪ C_q) :=
    hQ_pre.union' ⟨w, hw_Q, hw_Cq⟩ isPreconnected_connectedComponentIn
  have hunion_sub : Q ∪ C_q ⊆ Q :=
    hunion_pre.subset_connectedComponentIn (Or.inl h0_Q)
      (Set.union_subset hQ_sub_raw (connectedComponentIn_subset Q_raw q_lim))
  exact ⟨q_lim, hunion_sub (Or.inr hqlim_Cq), hσ_tend⟩


/-! ### Two-Chart Glued Quotient `GluedManifold4.{u}` (`(M ⊕ ULift.{u} ↥Q) / ~`) -/

/-- Universe-`u` disjoint union `M ⊕ ULift.{u} ↥Q` prior to overlap identification. -/
abbrev GluingRaw4.{u} (M : Type u) (Q : Set SpacetimePt4) : Type u :=
  M ⊕ ULift.{u} ↥Q

/-- Identification relation on `M ⊕ ULift.{u} ↥Q` identifying `z : ↥Q` (`z.1 ∈ maxSyncDomain4 S`)
with `maxSyncMap4 S z.1 ∈ M`. -/
def gluingRel4.{u}
    {M : Type u} [TopologicalSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    (Q : Set SpacetimePt4)
    (x y : GluingRaw4.{u} M Q) : Prop :=
  x = y ∨
  (∃ (m : M) (z : ULift.{u} ↥Q),
    x = Sum.inl m ∧ y = Sum.inr z ∧ z.down.1 ∈ maxSyncDomain4 S ∧ maxSyncMap4 S z.down.1 = m) ∨
  (∃ (m : M) (z : ULift.{u} ↥Q),
    x = Sum.inr z ∧ y = Sum.inl m ∧ z.down.1 ∈ maxSyncDomain4 S ∧ maxSyncMap4 S z.down.1 = m)

/-- `gluingRel4 S Q` is an equivalence relation on `GluingRaw4.{u} M Q` (transitivity uses global
injectivity `SyncPastLocalIsometry4.injOn` of `maxSyncMap4 S` on `maxSyncDomain4 S`). -/
def gluingSetoid4.{u}
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    (Q : Set SpacetimePt4) : Setoid (GluingRaw4.{u} M Q) where
  r := gluingRel4 S Q
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      rintro _ _ (rfl | ⟨m, z, rfl, rfl, hz, hm⟩ | ⟨m, z, rfl, rfl, hz, hm⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨m, z, rfl, rfl, hz, hm⟩)
      · exact Or.inr (Or.inl ⟨m, z, rfl, rfl, hz, hm⟩)
    trans := by
      have hinj := (syncPastLocalIsometry4_max hR hΛ S).1.injOn hR hΛ
      rintro x y w (rfl | ⟨m₁, z₁, hx₁, hy₁, hz₁, hm₁⟩ | ⟨m₁, z₁, hx₁, hy₁, hz₁, hm₁⟩)
        (rfl | ⟨m₂, z₂, hy₂, hw₂, hz₂, hm₂⟩ | ⟨m₂, z₂, hy₂, hw₂, hz₂, hm₂⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨m₂, z₂, hy₂, hw₂, hz₂, hm₂⟩)
      · exact Or.inr (Or.inr ⟨m₂, z₂, hy₂, hw₂, hz₂, hm₂⟩)
      · exact Or.inr (Or.inl ⟨m₁, z₁, hx₁, hy₁, hz₁, hm₁⟩)
      · rw [hy₁] at hy₂; cases hy₂
      · rw [hy₁] at hy₂; injection hy₂ with hzeq; subst hzeq
        subst hx₁ hw₂ hm₁ hm₂; exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨m₁, z₁, hx₁, hy₁, hz₁, hm₁⟩)
      · rw [hy₁] at hy₂; injection hy₂ with hmeq; subst hmeq
        have hval : z₁.down.1 = z₂.down.1 := hinj hz₁ hz₂ (hm₁.trans hm₂.symm)
        have hsub : z₁.down = z₂.down := Subtype.ext hval
        have hul : z₁ = z₂ := ULift.ext hsub
        subst hx₁ hw₂ hul; exact Or.inl rfl
      · rw [hy₁] at hy₂; cases hy₂
  }

/-- Quotient manifold `M' : Type u` obtained by gluing `M` and `Q` along `Q ∩ maxSyncDomain4 S`. -/
abbrev GluedManifold4.{u}
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    (Q : Set SpacetimePt4) : Type u :=
  Quotient (gluingSetoid4 hR hΛ S Q)

/-- Canonical inclusion `ι_M : M → GluedManifold4 hR hΛ S Q`. -/
def gluingInl4.{u}
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    (Q : Set SpacetimePt4) : M → GluedManifold4.{u} hR hΛ S Q :=
  fun m => @Quotient.mk' _ (gluingSetoid4 hR hΛ S Q) (Sum.inl m)

/-- Canonical inclusion `ι_Q : ↥Q → GluedManifold4 hR hΛ S Q`. -/
def gluingInr4.{u}
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    (Q : Set SpacetimePt4) : ↥Q → GluedManifold4.{u} hR hΛ S Q :=
  fun z => @Quotient.mk' _ (gluingSetoid4 hR hΛ S Q) (Sum.inr (ULift.up z))

/-- Basic algebraic and topological properties of `(GluedManifold4 hR hΛ S Q, ι_M, ι_Q)`. -/
lemma gluedManifold4_topology_props.{u}
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    {Q : Set SpacetimePt4} (hQ_open : IsOpen Q) (hQ_pre : IsPreconnected Q)
    (h0_Q : (0 : SpacetimePt4) ∈ Q) (hQ_sub_P : Q ⊆ S.P)
    (hsl_Q_old : mkSpacetimePt4 S.u_slice 0 ∈ Q ∩ S.P_old) :
    let M' := GluedManifold4.{u} hR hΛ S Q
    let ι_M := gluingInl4.{u} hR hΛ S Q
    let ι_Q := gluingInr4.{u} hR hΛ S Q
    (∀ z : ↥Q, z.1 ∈ maxSyncDomain4 S → ι_Q z = ι_M (maxSyncMap4 S z.1)) ∧
    (∀ (m : M) (z : ↥Q), ι_M m = ι_Q z ↔ z.1 ∈ maxSyncDomain4 S ∧ maxSyncMap4 S z.1 = m) ∧
    Topology.IsOpenEmbedding ι_M ∧
    Topology.IsOpenEmbedding ι_Q ∧
    T2Space M' ∧
    SecondCountableTopology M' ∧
    ConnectedSpace M' := by
  have hmax := (syncPastLocalIsometry4_max hR hΛ S).1
  let M' := GluedManifold4.{u} hR hΛ S Q
  let ι_M := gluingInl4.{u} hR hΛ S Q
  let ι_Q := gluingInr4.{u} hR hΛ S Q
  have hglue_eq : ∀ z : ↥Q, z.1 ∈ maxSyncDomain4 S → ι_Q z = ι_M (maxSyncMap4 S z.1) := by
    intro z hz
    exact Quotient.sound' (Or.inr (Or.inr ⟨maxSyncMap4 S z.1, ULift.up z, rfl, rfl, hz, rfl⟩))
  have hcross_iff : ∀ (m : M) (z : ↥Q),
      ι_M m = ι_Q z ↔ z.1 ∈ maxSyncDomain4 S ∧ maxSyncMap4 S z.1 = m := by
    intro m z; constructor
    · intro heq
      have hrel : gluingRel4 S Q (Sum.inl m) (Sum.inr (ULift.up z)) := Quotient.exact' heq
      rcases hrel with h1 | ⟨m', z', hm', hz', hmax_z, hmap⟩ | ⟨_, _, hbad, _, _, _⟩
      · cases h1
      · injection hm' with hmeq; injection hz' with hzeq
        subst hmeq; rw [← hzeq] at hmax_z hmap; exact ⟨hmax_z, hmap⟩
      · cases hbad
    · rintro ⟨hz, rfl⟩; exact (hglue_eq z hz).symm
  have hInl_inj : Function.Injective ι_M := by
    intro m₁ m₂ heq
    have hrel : gluingRel4 S Q (Sum.inl m₁) (Sum.inl m₂) := Quotient.exact' heq
    rcases hrel with h1 | ⟨_, _, _, hbad, _, _⟩ | ⟨_, _, hbad, _, _, _⟩
    · injection h1
    · cases hbad
    · cases hbad
  have hInr_inj : Function.Injective ι_Q := by
    intro z₁ z₂ heq
    have hrel : gluingRel4 S Q (Sum.inr (ULift.up z₁)) (Sum.inr (ULift.up z₂)) := Quotient.exact' heq
    rcases hrel with h1 | ⟨_, _, hbad, _, _, _⟩ | ⟨_, _, _, hbad, _, _⟩
    · injection h1 with h2; exact congrArg ULift.down h2
    · cases hbad
    · cases hbad
  have hInl_cont : Continuous ι_M := continuous_quot_mk.comp continuous_inl
  have hInr_cont : Continuous ι_Q :=
    continuous_quot_mk.comp (continuous_inr.comp Homeomorph.ulift.symm.continuous)
  -- Characterization of open sets in `M'`: `W` is open iff `ι_M ⁻¹' W` and `ι_Q ⁻¹' W` are open!
  have hisOpen_M' : ∀ W : Set M', IsOpen W ↔ IsOpen (ι_M ⁻¹' W) ∧ IsOpen (ι_Q ⁻¹' W) := by
    intro W
    rw [isOpen_coinduced, isOpen_sum_iff]
    refine and_congr Iff.rfl ?_
    constructor
    · intro h
      have heq : ι_Q ⁻¹' W = Homeomorph.ulift.symm ⁻¹' (Sum.inr ⁻¹' (@Quotient.mk' _ (gluingSetoid4 hR hΛ S Q) ⁻¹' W)) := rfl
      rw [heq]; exact Homeomorph.ulift.symm.continuous.isOpen_preimage _ h
    · intro h
      have heq : Sum.inr ⁻¹' (@Quotient.mk' _ (gluingSetoid4 hR hΛ S Q) ⁻¹' W) =
          Homeomorph.ulift ⁻¹' (ι_Q ⁻¹' W) := by ext z; rfl
      rw [heq]; exact Homeomorph.ulift.continuous.isOpen_preimage _ h
  have hInl_openMap : IsOpenMap ι_M := by
    intro V hV_open
    rw [hisOpen_M']
    refine ⟨?_, ?_⟩
    · rw [Set.preimage_image_eq V hInl_inj]; exact hV_open
    · have hpre : ι_Q ⁻¹' (ι_M '' V) =
          Subtype.val ⁻¹' (maxSyncDomain4 S ∩ maxSyncMap4 S ⁻¹' V) := by
        ext z; simp only [mem_preimage, mem_image, mem_inter_iff]
        constructor
        · rintro ⟨m, hmV, hmz⟩
          obtain ⟨hz_max, rfl⟩ := (hcross_iff m z).mp hmz
          exact ⟨hz_max, hmV⟩
        · rintro ⟨hz_max, hmV⟩
          exact ⟨maxSyncMap4 S z.1, hmV, (hglue_eq z hz_max).symm⟩
      rw [hpre]
      have hdom_open : IsOpen (maxSyncDomain4 S ∩ maxSyncMap4 S ⁻¹' V) := by
        rw [isOpen_iff_mem_nhds]
        rintro w ⟨hw_max, hw_V⟩
        exact Filter.inter_mem (hmax.hU_open.mem_nhds hw_max)
          ((hmax.continuousAt_and_any_chart hw_max).1.eventually (hV_open.mem_nhds hw_V))
      exact continuous_subtype_val.isOpen_preimage _ hdom_open
  have hInr_openMap : IsOpenMap ι_Q := by
    intro V_sub hV_sub_open
    rw [hisOpen_M']
    refine ⟨?_, ?_⟩
    · have hV_open : IsOpen (Subtype.val '' V_sub) := hQ_open.isOpenMap_subtype_val V_sub hV_sub_open
      have hpre : ι_M ⁻¹' (ι_Q '' V_sub) =
          maxSyncMap4 S '' ((Subtype.val '' V_sub) ∩ maxSyncDomain4 S) := by
        ext m; simp only [mem_preimage, mem_image, mem_inter_iff]
        constructor
        · rintro ⟨z, hzV, hzm⟩
          obtain ⟨hz_max, rfl⟩ := (hcross_iff m z).mp hzm.symm
          exact ⟨z.1, ⟨⟨z, hzV, rfl⟩, hz_max⟩, rfl⟩
        · rintro ⟨w, ⟨⟨z, hzV, rfl⟩, hz_max⟩, rfl⟩
          exact ⟨z, hzV, hglue_eq z hz_max⟩
      rw [hpre]
      exact hmax.isOpenMap_on Set.inter_subset_right (hV_open.inter hmax.hU_open)
    · rw [Set.preimage_image_eq V_sub hInr_inj]; exact hV_sub_open
  have hInl_emb : Topology.IsOpenEmbedding ι_M :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hInl_cont hInl_inj hInl_openMap
  have hInr_emb : Topology.IsOpenEmbedding ι_Q :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hInr_cont hInr_inj hInr_openMap
  -- Surjective decomposition: every `x : M'` is `ι_M m` or `ι_Q z`:
  have hcov_pts : ∀ x : M', (∃ m : M, x = ι_M m) ∨ (∃ z : ↥Q, x = ι_Q z) := fun x =>
    Quotient.inductionOn' x fun r =>
      match r with
      | Sum.inl m => Or.inl ⟨m, rfl⟩
      | Sum.inr u => Or.inr ⟨u.down, rfl⟩
  -- `T2Space M'` via `no_paired_boundary_limit_on_U_max`:
  have hsep_MM : ∀ (m₁ m₂ : M), ι_M m₁ ≠ ι_M m₂ →
      ∃ U V : Set M', IsOpen U ∧ IsOpen V ∧ ι_M m₁ ∈ U ∧ ι_M m₂ ∈ V ∧ Disjoint U V := by
    intro m₁ m₂ hne
    have hm_ne : m₁ ≠ m₂ := fun h => hne (congrArg ι_M h)
    obtain ⟨U₀, V₀, hU₀, hV₀, hm₁U, hm₂V, hdisj₀⟩ := t2_separation hm_ne
    refine ⟨ι_M '' U₀, ι_M '' V₀, hInl_openMap U₀ hU₀, hInl_openMap V₀ hV₀,
      Set.mem_image_of_mem _ hm₁U, Set.mem_image_of_mem _ hm₂V, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rcases hInl_inj hab with rfl
    exact Set.disjoint_left.mp hdisj₀ ha hb
  have hsep_QQ : ∀ (z₁ z₂ : ↥Q), ι_Q z₁ ≠ ι_Q z₂ →
      ∃ U V : Set M', IsOpen U ∧ IsOpen V ∧ ι_Q z₁ ∈ U ∧ ι_Q z₂ ∈ V ∧ Disjoint U V := by
    intro z₁ z₂ hne
    have hz_ne : z₁ ≠ z₂ := fun h => hne (congrArg ι_Q h)
    obtain ⟨U₀, V₀, hU₀, hV₀, hz₁U, hz₂V, hdisj₀⟩ := t2_separation hz_ne
    refine ⟨ι_Q '' U₀, ι_Q '' V₀, hInr_openMap U₀ hU₀, hInr_openMap V₀ hV₀,
      Set.mem_image_of_mem _ hz₁U, Set.mem_image_of_mem _ hz₂V, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rcases hInr_inj hab with rfl
    exact Set.disjoint_left.mp hdisj₀ ha hb
  have hsep_MQ : ∀ (p' : M) (z : ↥Q), ι_M p' ≠ ι_Q z →
      ∃ U V : Set M', IsOpen U ∧ IsOpen V ∧ ι_M p' ∈ U ∧ ι_Q z ∈ V ∧ Disjoint U V := by
    intro p' z hne
    by_cases hz_max : z.1 ∈ maxSyncDomain4 S
    · rw [hglue_eq z hz_max] at hne ⊢
      exact hsep_MM p' (maxSyncMap4 S z.1) hne
    · by_contra hno_sep
      obtain ⟨B_idx, hB_prop, hB_anti⟩ := (nhds_basis_opens p').exists_antitone_subbasis
      have hhit : ∀ n : ℕ, ∃ w : SpacetimePt4,
          w ∈ maxSyncDomain4 S ∧
          dist w z.1 < 1 / ((n : ℝ) + 1) ∧
          maxSyncMap4 S w ∈ B_idx n := by
        intro n
        let V_M : Set M := B_idx n
        have hp'_VM : p' ∈ V_M := (hB_prop n).1
        have hVM_open : IsOpen V_M := (hB_prop n).2
        let V_Q : Set ↥Q := Subtype.val ⁻¹' Metric.ball z.1 (1 / ((n : ℝ) + 1))
        have hVQ_open : IsOpen V_Q := continuous_subtype_val.isOpen_preimage _ Metric.isOpen_ball
        have hz_VQ : z ∈ V_Q := Metric.mem_ball_self (by positivity)
        have hnot_disj : ¬ Disjoint (ι_M '' V_M) (ι_Q '' V_Q) := fun hdisj =>
          hno_sep ⟨ι_M '' V_M, ι_Q '' V_Q, hInl_openMap V_M hVM_open, hInr_openMap V_Q hVQ_open,
            Set.mem_image_of_mem _ hp'_VM, Set.mem_image_of_mem _ hz_VQ, hdisj⟩
        rw [Set.not_disjoint_iff] at hnot_disj
        rcases hnot_disj with ⟨_, ⟨m_n, hm_n, rfl⟩, ⟨w_n, hw_n, hmw⟩⟩
        obtain ⟨hw_max, rfl⟩ := (hcross_iff m_n w_n).mp hmw.symm
        exact ⟨w_n.1, hw_max, hw_n, hm_n⟩
      choose z_seq hz_seq_max hz_seq_dist hψ_seq_B using hhit
      have hz_tend : Tendsto z_seq atTop (nhds z.1) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => lt_trans (hz_seq_dist n) ?_⟩
        have h1 : 1 / ε < (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
          (by have := (div_lt_iff₀ hε).mp h1; linarith)
      have hψ_tend : Tendsto (fun n => maxSyncMap4 S (z_seq n)) atTop (nhds p') :=
        hB_anti.toHasBasis.tendsto_right_iff.mpr fun i _ =>
          Filter.eventually_atTop.mpr ⟨i, fun n hn => hB_anti.antitone hn (hψ_seq_B n)⟩
      exact no_paired_boundary_limit_on_U_max hR hΛ S (hQ_sub_P z.2) hz_max
        hz_seq_max hz_tend hψ_tend
  have hT2 : T2Space M' := ⟨by
    intro x y hxy
    rcases hcov_pts x with ⟨m₁, rfl⟩ | ⟨z₁, rfl⟩ <;>
      rcases hcov_pts y with ⟨m₂, rfl⟩ | ⟨z₂, rfl⟩
    · exact hsep_MM m₁ m₂ hxy
    · exact hsep_MQ m₁ z₂ hxy
    · obtain ⟨U, V, hU, hV, hm, hz, hd⟩ := hsep_MQ m₂ z₁ hxy.symm
      exact ⟨V, U, hV, hU, hz, hm, hd.symm⟩
    · exact hsep_QQ z₁ z₂ hxy⟩
  -- `SecondCountableTopology M'` via pushforward of the countable bases of `M` and `↥Q`:
  have hSecond : SecondCountableTopology M' := by
    let ℬ₁ : Set (Set M') := (Set.image ι_M) '' TopologicalSpace.countableBasis M
    let ℬ₂ : Set (Set M') := (Set.image ι_Q) '' TopologicalSpace.countableBasis ↥Q
    have hcnt : (ℬ₁ ∪ ℬ₂).Countable :=
      ((TopologicalSpace.countable_countableBasis M).image _).union
        ((TopologicalSpace.countable_countableBasis ↥Q).image _)
    have hbasis : TopologicalSpace.IsTopologicalBasis (ℬ₁ ∪ ℬ₂) := by
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro B (⟨B₀, hB₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩)
        · exact hInl_openMap B₀ ((TopologicalSpace.isBasis_countableBasis M).isOpen hB₀)
        · exact hInr_openMap B₀ ((TopologicalSpace.isBasis_countableBasis ↥Q).isOpen hB₀)
      · intro x W hxW hW_open
        rcases hcov_pts x with ⟨m, rfl⟩ | ⟨z, rfl⟩
        · have hm_pre : m ∈ ι_M ⁻¹' W := hxW
          have hpre_open : IsOpen (ι_M ⁻¹' W) := ((hisOpen_M' W).mp hW_open).1
          obtain ⟨B₀, hB₀_mem, hm_B₀, hB₀_sub⟩ :=
            (TopologicalSpace.isBasis_countableBasis M).exists_subset_of_mem_open hm_pre hpre_open
          exact ⟨ι_M '' B₀, Or.inl ⟨B₀, hB₀_mem, rfl⟩, Set.mem_image_of_mem _ hm_B₀,
            Set.image_subset_iff.mpr hB₀_sub⟩
        · have hz_pre : z ∈ ι_Q ⁻¹' W := hxW
          have hpre_open : IsOpen (ι_Q ⁻¹' W) := ((hisOpen_M' W).mp hW_open).2
          obtain ⟨B₀, hB₀_mem, hz_B₀, hB₀_sub⟩ :=
            (TopologicalSpace.isBasis_countableBasis ↥Q).exists_subset_of_mem_open hz_pre hpre_open
          exact ⟨ι_Q '' B₀, Or.inr ⟨B₀, hB₀_mem, rfl⟩, Set.mem_image_of_mem _ hz_B₀,
            Set.image_subset_iff.mpr hB₀_sub⟩
    exact hbasis.secondCountableTopology hcnt
  -- `ConnectedSpace M'`: `range ι_M` and `range ι_Q` are preconnected, meet at `ι_Q ⟨(S.u_slice, 0), _⟩`, and cover `M'`!
  have hConn : ConnectedSpace M' := by
    have hQ_conn_sp : ConnectedSpace ↥Q := Subtype.connectedSpace ⟨⟨0, h0_Q⟩, hQ_pre⟩
    have hR₁_pre : IsPreconnected (Set.range ι_M) := isPreconnected_range hInl_cont
    have hR₂_pre : IsPreconnected (Set.range ι_Q) := @isPreconnected_range _ _ _ _ hQ_conn_sp.toPreconnectedSpace _ hInr_cont
    let z_sl : ↥Q := ⟨mkSpacetimePt4 S.u_slice 0, hsl_Q_old.1⟩
    have hz_sl_max : z_sl.1 ∈ maxSyncDomain4 S := hmax.hP_old_sub hsl_Q_old.2
    have hmeet : (Set.range ι_M ∩ Set.range ι_Q).Nonempty :=
      ⟨ι_Q z_sl, ⟨maxSyncMap4 S z_sl.1, (hglue_eq z_sl hz_sl_max).symm⟩, ⟨z_sl, rfl⟩⟩
    have huniv_eq : Set.range ι_M ∪ Set.range ι_Q = (Set.univ : Set M') := by
      ext x; simp only [mem_union, mem_range, mem_univ, iff_true]
      rcases hcov_pts x with ⟨m, rfl⟩ | ⟨z, rfl⟩
      · exact Or.inl ⟨m, rfl⟩
      · exact Or.inr ⟨z, rfl⟩
    have huniv_pre : IsPreconnected (Set.univ : Set M') := by
      rw [← huniv_eq]; exact hR₁_pre.union' hmeet hR₂_pre
    exact @ConnectedSpace.mk M' _ ⟨huniv_pre⟩ ⟨ι_Q ⟨0, h0_Q⟩⟩
  exact ⟨hglue_eq, hcross_iff, hInl_emb, hInr_emb, hT2, hSecond, hConn⟩


/-- Pushforward of any `OpenPartialHomeomorph M SpacetimePt4` along an open embedding `ι_M : M → M'`
given a witness `m_def : M`. -/
def pushChartOpenEmb4 {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {ι_M : M → M'} (hEmb : Topology.IsOpenEmbedding ι_M) (m_def : M)
    (e : OpenPartialHomeomorph M SpacetimePt4) : OpenPartialHomeomorph M' SpacetimePt4 :=
  letI : Nonempty M := ⟨m_def⟩
  (hEmb.toOpenPartialHomeomorph ι_M).symm.trans e

lemma pushChartOpenEmb4_props {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {ι_M : M → M'} (hEmb : Topology.IsOpenEmbedding ι_M) (m_def : M)
    (e : OpenPartialHomeomorph M SpacetimePt4) :
    (pushChartOpenEmb4 hEmb m_def e).source = ι_M '' e.source ∧
    (pushChartOpenEmb4 hEmb m_def e).target = e.target ∧
    (∀ m : M, pushChartOpenEmb4 hEmb m_def e (ι_M m) = e m) ∧
    (∀ y : SpacetimePt4, (pushChartOpenEmb4 hEmb m_def e).symm y = ι_M (e.symm y)) := by
  let e_ι := @Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ ι_M hEmb ⟨m_def⟩
  have hcoe_ι : ∀ m : M, e_ι m = ι_M m := fun m =>
    congrFun (@Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _ _ _ ι_M hEmb ⟨m_def⟩) m
  have hsrc_ι : e_ι.source = Set.univ := @Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _ _ _ ι_M hEmb ⟨m_def⟩
  have htgt_ι : e_ι.target = Set.range ι_M := @Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _ _ _ ι_M hEmb ⟨m_def⟩
  have hsymm_ι : ∀ m : M, e_ι.symm (ι_M m) = m := fun m => by
    have hm_s : m ∈ e_ι.source := by rw [hsrc_ι]; trivial
    have hl := e_ι.left_inv hm_s
    rwa [hcoe_ι m] at hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change e_ι.symm.source ∩ e_ι.symm ⁻¹' e.source = ι_M '' e.source
    change e_ι.target ∩ e_ι.symm ⁻¹' e.source = ι_M '' e.source
    rw [htgt_ι]
    ext x; constructor
    · rintro ⟨⟨m, rfl⟩, hx_pre⟩
      rw [mem_preimage, hsymm_ι m] at hx_pre
      exact ⟨m, hx_pre, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, rfl⟩, by rw [mem_preimage, hsymm_ι m]; exact hm⟩
  · change e.target ∩ e.symm ⁻¹' e_ι.symm.target = e.target
    change e.target ∩ e.symm ⁻¹' e_ι.source = e.target
    rw [hsrc_ι]; simp
  · intro m
    change e (e_ι.symm (ι_M m)) = e m
    rw [hsymm_ι m]
  · intro y
    change e_ι (e.symm y) = ι_M (e.symm y)
    exact hcoe_ι (e.symm y)

/-- Single orientation-normalized synchronous chart `e_Q : OpenPartialHomeomorph M' SpacetimePt4`
covering `Set.range ι_Q` and mapping `ι_Q z ↦ L_or z.1 ∈ L_or '' Q`. -/
def syncPatchChart4 {M' : Type*} [TopologicalSpace M']
    {Q : Set SpacetimePt4} (hQ_open : IsOpen Q) (h0_Q : (0 : SpacetimePt4) ∈ Q)
    {ι_Q : ↥Q → M'} (hEmb : Topology.IsOpenEmbedding ι_Q)
    (L_or : SpacetimePt4 ≃ₗᵢ[ℝ] SpacetimePt4) : OpenPartialHomeomorph M' SpacetimePt4 :=
  letI : Nonempty ↥Q := ⟨⟨0, h0_Q⟩⟩
  let e_val := (hQ_open.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph (Subtype.val : ↥Q → SpacetimePt4)
  ((hEmb.toOpenPartialHomeomorph ι_Q).symm.trans e_val).trans L_or.toHomeomorph.toOpenPartialHomeomorph

lemma syncPatchChart4_props {M' : Type*} [TopologicalSpace M']
    {Q : Set SpacetimePt4} (hQ_open : IsOpen Q) (h0_Q : (0 : SpacetimePt4) ∈ Q)
    {ι_Q : ↥Q → M'} (hEmb : Topology.IsOpenEmbedding ι_Q)
    (L_or : SpacetimePt4 ≃ₗᵢ[ℝ] SpacetimePt4) :
    (syncPatchChart4 hQ_open h0_Q hEmb L_or).source = Set.range ι_Q ∧
    (syncPatchChart4 hQ_open h0_Q hEmb L_or).target = L_or '' Q ∧
    (∀ z : ↥Q, syncPatchChart4 hQ_open h0_Q hEmb L_or (ι_Q z) = L_or z.1) ∧
    (∀ y : SpacetimePt4, ∀ hy : L_or.symm y ∈ Q,
      (syncPatchChart4 hQ_open h0_Q hEmb L_or).symm y = ι_Q ⟨L_or.symm y, hy⟩) := by
  let e_ι := @Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ ι_Q hEmb ⟨⟨0, h0_Q⟩⟩
  let hEmb_v := hQ_open.isOpenEmbedding_subtypeVal
  let e_val := @Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ (Subtype.val : ↥Q → SpacetimePt4) hEmb_v ⟨⟨0, h0_Q⟩⟩
  let e_L := L_or.toHomeomorph.toOpenPartialHomeomorph
  have hcoe_ι : ∀ z : ↥Q, e_ι z = ι_Q z := fun z =>
    congrFun (@Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _ _ _ ι_Q hEmb ⟨⟨0, h0_Q⟩⟩) z
  have hsrc_ι : e_ι.source = Set.univ := @Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _ _ _ ι_Q hEmb ⟨⟨0, h0_Q⟩⟩
  have htgt_ι : e_ι.target = Set.range ι_Q := @Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _ _ _ ι_Q hEmb ⟨⟨0, h0_Q⟩⟩
  have hsymm_ι : ∀ z : ↥Q, e_ι.symm (ι_Q z) = z := fun z => by
    have hz_s : z ∈ e_ι.source := by rw [hsrc_ι]; trivial
    have hl := e_ι.left_inv hz_s
    rwa [hcoe_ι z] at hl
  have hcoe_v : ∀ z : ↥Q, e_val z = z.1 := fun z =>
    congrFun (@Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _ _ _ (Subtype.val : ↥Q → SpacetimePt4) hEmb_v ⟨⟨0, h0_Q⟩⟩) z
  have hsrc_v : e_val.source = Set.univ := @Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _ _ _ (Subtype.val : ↥Q → SpacetimePt4) hEmb_v ⟨⟨0, h0_Q⟩⟩
  have htgt_v : e_val.target = Q := by
    rw [@Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _ _ _ (Subtype.val : ↥Q → SpacetimePt4) hEmb_v ⟨⟨0, h0_Q⟩⟩]; exact Subtype.range_coe
  have hsymm_v : ∀ (w : SpacetimePt4) (hw : w ∈ Q), e_val.symm w = ⟨w, hw⟩ := fun w hw => by
    have hz_s : (⟨w, hw⟩ : ↥Q) ∈ e_val.source := by rw [hsrc_v]; trivial
    have hl := e_val.left_inv hz_s
    rwa [hcoe_v ⟨w, hw⟩] at hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (e_ι.target ∩ e_ι.symm ⁻¹' e_val.source) ∩ (fun x => e_val (e_ι.symm x)) ⁻¹' e_L.source = Set.range ι_Q
    have hLs : e_L.source = Set.univ := rfl
    rw [htgt_ι, hsrc_v, hLs]; simp
  · change e_L.target ∩ e_L.symm ⁻¹' (e_val.target ∩ e_val.symm ⁻¹' e_ι.source) = L_or '' Q
    have hLt : e_L.target = Set.univ := rfl
    rw [hLt, htgt_v, hsrc_ι]
    ext y; simp only [mem_inter_iff, mem_univ, true_and, and_true, mem_preimage, mem_image]
    exact ⟨fun hy => ⟨L_or.symm y, hy, L_or.apply_symm_apply y⟩,
      fun ⟨w, hw, hwy⟩ => by rw [← hwy]; change L_or.symm (L_or w) ∈ Q; rwa [L_or.symm_apply_apply]⟩
  · intro z
    change L_or (e_val (e_ι.symm (ι_Q z))) = L_or z.1
    rw [hsymm_ι z, hcoe_v z]
  · intro y hy
    change e_ι (e_val.symm (L_or.symm y)) = ι_Q ⟨L_or.symm y, hy⟩
    rw [hsymm_v (L_or.symm y) hy, hcoe_ι]


/-- Smooth oriented atlas, Ricci-flat metric, and spacelike embedded Cauchy-slice compatibility on
`M' = GluedManifold4 hR hΛ S Q` when `(0 : SpacetimePt4) ∉ maxSyncDomain4 S`. -/
lemma gluedManifold4_atlas_metric_slice.{u}
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    (h0_not : (0 : SpacetimePt4) ∉ maxSyncDomain4 S)
    {Q : Set SpacetimePt4} (hQ_open : IsOpen Q) (hQ_pre : IsPreconnected Q)
    (h0_Q : (0 : SpacetimePt4) ∈ Q) (hQ_sub_P : Q ⊆ S.P)
    (hsl_Q_old : mkSpacetimePt4 S.u_slice 0 ∈ Q ∩ S.P_old)
    {L_or : SpacetimePt4 ≃ₗᵢ[ℝ] SpacetimePt4}
    (hLor_symm : L_or.symm = L_or)
    (hLor_unit : ∀ z : SpacetimePt4, IsUnit (jacMatrix4 (L_or : SpacetimePt4 → SpacetimePt4) z).det)
    (hLor_orient : ∀ e ∈ dev.atlas.charts, ∀ z ∈ maxSyncDomain4 S, maxSyncMap4 S z ∈ e.source →
      0 < (jacMatrix4 ((e ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4))
        (L_or z)).det) :
    let M' := GluedManifold4.{u} hR hΛ S Q
    let ι_M := gluingInl4.{u} hR hΛ S Q
    let _ι_Q := gluingInr4.{u} hR hΛ S Q
    let htopo := gluedManifold4_topology_props hR hΛ S hQ_open hQ_pre h0_Q hQ_sub_P hsl_Q_old
    let pushM := pushChartOpenEmb4 htopo.2.2.1 (Φ 0)
    let e_Q := syncPatchChart4 hQ_open h0_Q htopo.2.2.2.1 L_or
    ∃ (atlas' : SmoothOrientedAtlas4 M')
      (gChart' : OpenPartialHomeomorph M' SpacetimePt4 → Sym2Field4),
      atlas'.charts = (pushM '' dev.atlas.charts) ∪ {e_Q} ∧
      e_Q ∉ pushM '' dev.atlas.charts ∧
      gChart' e_Q = pullbackSym2Field4 T.g_sync (L_or.symm : SpacetimePt4 → SpacetimePt4) ∧
      (∀ e ∈ dev.atlas.charts, ∀ y ∈ e.target, gChart' (pushM e) y = dev.gChart e y) ∧
      (∀ e' ∈ atlas'.charts, ∀ α β : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => gChart' e' x α β) e'.target) ∧
      (∀ e' ∈ atlas'.charts, SatisfiesEinsteinVacuum4 (gChart' e') e'.target) ∧
      (∀ e₁' ∈ atlas'.charts, ∀ e₂' ∈ atlas'.charts,
        ∀ x ∈ e₁'.symm ⁻¹' e₂'.source ∩ e₁'.target, ∀ α β : Fin 4,
          gChart' e₁' x α β =
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              gChart' e₂' (e₂' (e₁'.symm x)) μ ν *
                pderivE4 α (fun y => e₂' (e₁'.symm y) μ) x *
                pderivE4 β (fun y => e₂' (e₁'.symm y) ν) x) ∧
      IsSmoothEmbeddedSpacelikeHypersurfaceAtlas4 atlas' gChart' (ι_M '' dev.cauchySlice) := by
  have hmax := (syncPastLocalIsometry4_max hR hΛ S).1
  let M' := GluedManifold4.{u} hR hΛ S Q
  let ι_M := gluingInl4.{u} hR hΛ S Q
  let ι_Q := gluingInr4.{u} hR hΛ S Q
  let htopo := gluedManifold4_topology_props hR hΛ S hQ_open hQ_pre h0_Q hQ_sub_P hsl_Q_old
  have hglue_eq := htopo.1
  have hcross_iff := htopo.2.1
  have hInl_emb := htopo.2.2.1
  have hInr_emb := htopo.2.2.2.1
  let pushM := pushChartOpenEmb4 hInl_emb (Φ 0)
  let e_Q := syncPatchChart4 hQ_open h0_Q hInr_emb L_or
  obtain ⟨heQ_src, heQ_tgt, heQ_apply, heQ_symm⟩ :=
    syncPatchChart4_props hQ_open h0_Q hInr_emb L_or
  have hpush_props : ∀ e : OpenPartialHomeomorph M SpacetimePt4,
      (pushM e).source = ι_M '' e.source ∧
      (pushM e).target = e.target ∧
      (∀ m : M, pushM e (ι_M m) = e m) ∧
      (∀ y : SpacetimePt4, (pushM e).symm y = ι_M (e.symm y)) :=
    fun e => pushChartOpenEmb4_props hInl_emb (Φ 0) e
  -- `e_Q ≠ pushM e` for every `e` because `ι_Q ⟨0, h0_Q⟩ ∈ e_Q.source \ (pushM e).source`!
  have heQ_ne_push : ∀ e : OpenPartialHomeomorph M SpacetimePt4, e_Q ≠ pushM e := by
    intro e heq
    have hmem : ι_Q ⟨0, h0_Q⟩ ∈ e_Q.source := by rw [heQ_src]; exact ⟨⟨0, h0_Q⟩, rfl⟩
    rw [heq, (hpush_props e).1] at hmem
    rcases hmem with ⟨m, _, hmz⟩
    exact h0_not ((hcross_iff m ⟨0, h0_Q⟩).mp hmz).1
  have heQ_not_img : e_Q ∉ pushM '' dev.atlas.charts := by
    rintro ⟨e, _, heq⟩; exact heQ_ne_push e heq.symm
  -- Transition helpers between `e_Q` and `pushM e` for ANY compatible chart `e` on `M`!
  have htrans_QM : ∀ {e : OpenPartialHomeomorph M SpacetimePt4},
      IsCompatibleOrientedChart4 dev.atlas e →
      ContDiffOn ℝ (⊤ : ℕ∞) ((pushM e) ∘ e_Q.symm) (e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target) ∧
      (∀ y ∈ e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target,
        0 < LinearMap.det (fderiv ℝ ((pushM e) ∘ e_Q.symm) y).toLinearMap) := by
    intro e he_comp
    let D_QM : Set SpacetimePt4 := e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target
    have hD_open : IsOpen D_QM := by
      dsimp only [D_QM]; rw [Set.inter_comm]
      exact e_Q.continuousOn_symm.isOpen_inter_preimage e_Q.open_target (pushM e).open_source
    have hD_char : ∀ y ∈ D_QM,
        L_or.symm y ∈ Q ∧ L_or.symm y ∈ maxSyncDomain4 S ∧
        maxSyncMap4 S (L_or.symm y) ∈ e.source ∧
        ((pushM e) ∘ e_Q.symm) y = ((e ∘ maxSyncMap4 S) ∘ L_or.symm) y := by
      intro y ⟨hy_pre, hy_tgt⟩
      rw [heQ_tgt] at hy_tgt
      rcases hy_tgt with ⟨z_val, hz_Q, rfl⟩
      have hsymm_L : L_or.symm (L_or z_val) = z_val := L_or.symm_apply_apply z_val
      have hz_Q' : L_or.symm (L_or z_val) ∈ Q := by rwa [hsymm_L]
      rw [mem_preimage, heQ_symm (L_or z_val) hz_Q', (hpush_props e).1] at hy_pre
      rcases hy_pre with ⟨m, hm_e, hmz⟩
      obtain ⟨hz_max, rfl⟩ := (hcross_iff m ⟨L_or.symm (L_or z_val), hz_Q'⟩).mp hmz
      refine ⟨hz_Q', hz_max, hm_e, ?_⟩
      dsimp only [Function.comp_apply]
      rw [heQ_symm (L_or z_val) hz_Q', hglue_eq _ hz_max, (hpush_props e).2.2.1]
    have hpt : ∀ y₀ ∈ D_QM,
        ContDiffAt ℝ (⊤ : ℕ∞) ((pushM e) ∘ e_Q.symm) y₀ ∧
        0 < LinearMap.det (fderiv ℝ ((pushM e) ∘ e_Q.symm) y₀).toLinearMap := by
      intro y₀ hy₀
      obtain ⟨hz₀_Q, hz₀_max, hm₀_e, _⟩ := hD_char y₀ hy₀
      let z₀ := L_or.symm y₀
      obtain ⟨e₀, he₀, hm₀_e₀⟩ := dev.atlas.covers (maxSyncMap4 S z₀)
      obtain ⟨hWe₀_open, hcd_We₀, _, _, _, _⟩ := hmax.chart_preimage_props he₀
      -- Open neighborhood of `z₀` inside `W_e₀ ∩ maxSyncMap4 S ⁻¹' e.source`:
      let W_both : Set SpacetimePt4 :=
        (maxSyncDomain4 S ∩ maxSyncMap4 S ⁻¹' e₀.source) ∩ maxSyncMap4 S ⁻¹' e.source
      have hWboth_open : IsOpen W_both := by
        rw [isOpen_iff_mem_nhds]
        rintro w ⟨hw_We₀, hw_e⟩
        exact Filter.inter_mem (hWe₀_open.mem_nhds hw_We₀)
          ((hmax.continuousAt_and_any_chart hw_We₀.1).1.eventually (e.open_source.mem_nhds hw_e))
      have hz₀_both : z₀ ∈ W_both := ⟨⟨hz₀_max, hm₀_e₀⟩, hm₀_e⟩
      let V_y : Set SpacetimePt4 := D_QM ∩ L_or.symm ⁻¹' W_both
      have hVy_open : IsOpen V_y :=
        hD_open.inter (L_or.symm.continuous.isOpen_preimage _ hWboth_open)
      have hy₀_Vy : y₀ ∈ V_y := ⟨hy₀, hz₀_both⟩
      have hev : ((pushM e) ∘ e_Q.symm) =ᶠ[nhds y₀]
          ((e ∘ e₀.symm) ∘ ((e₀ ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4))) := by
        filter_upwards [hVy_open.mem_nhds hy₀_Vy] with y ⟨hyD, hyB⟩
        rw [(hD_char y hyD).2.2.2]
        dsimp only [Function.comp_apply]
        rw [e₀.left_inv hyB.1.2]
      have hcd_F₀ : ContDiffAt ℝ (⊤ : ℕ∞)
          ((e₀ ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4)) y₀ :=
        (hcd_We₀.contDiffAt (hWe₀_open.mem_nhds ⟨hz₀_max, hm₀_e₀⟩)).comp y₀
          L_or.symm.toContinuousLinearEquiv.contDiff.contDiffAt
      have hx₀_tr : e₀ (maxSyncMap4 S z₀) ∈ e₀.symm ⁻¹' e.source ∩ e₀.target :=
        ⟨by rw [mem_preimage, e₀.left_inv hm₀_e₀]; exact hm₀_e, e₀.map_source hm₀_e₀⟩
      have htr_open : IsOpen (e₀.symm ⁻¹' e.source ∩ e₀.target) := by
        rw [Set.inter_comm]
        exact e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target e.open_source
      have hcd_tr : ContDiffAt ℝ (⊤ : ℕ∞) (e ∘ e₀.symm) (e₀ (maxSyncMap4 S z₀)) :=
        (he_comp.contDiff_from_atlas e₀ he₀).contDiffAt (htr_open.mem_nhds hx₀_tr)
      have hcd_comp : ContDiffAt ℝ (⊤ : ℕ∞)
          ((e ∘ e₀.symm) ∘ ((e₀ ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4))) y₀ :=
        hcd_tr.comp y₀ hcd_F₀
      have hcd_y₀ : ContDiffAt ℝ (⊤ : ℕ∞) ((pushM e) ∘ e_Q.symm) y₀ :=
        hcd_comp.congr_of_eventuallyEq hev
      refine ⟨hcd_y₀, ?_⟩
      rw [← jacMatrix4_det_eq_linearMap_det (hcd_y₀.differentiableAt (by simp))]
      have hJ_eq : jacMatrix4 ((pushM e) ∘ e_Q.symm) y₀ =
          jacMatrix4 ((e ∘ e₀.symm) ∘ ((e₀ ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4))) y₀ := by
        ext μ α
        exact pderivE4_eq_of_eventuallyEq α
          (hev.mono fun y hy => congrFun (congrArg WithLp.ofLp hy) μ)
      have hF₀_y₀ : ((e₀ ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4)) y₀ =
          e₀ (maxSyncMap4 S z₀) := rfl
      have hcd_tr' : ContDiffAt ℝ (⊤ : ℕ∞) (e ∘ e₀.symm)
          (((e₀ ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4)) y₀) := by
        rw [hF₀_y₀]; exact hcd_tr
      rw [hJ_eq, jacMatrix4_comp (ψ₂ := e ∘ e₀.symm)
        (ψ₁ := (e₀ ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4))
        (hcd_tr'.differentiableAt (by simp)) (hcd_F₀.differentiableAt (by simp)),
        Matrix.det_mul, jacMatrix4_det_eq_linearMap_det (hcd_tr'.differentiableAt (by simp))]
      have hdet1 : 0 < LinearMap.det (fderiv ℝ (e ∘ e₀.symm)
          (((e₀ ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4)) y₀)).toLinearMap :=
        he_comp.orient_from_atlas e₀ he₀ _ hx₀_tr
      have hy₀_eq : L_or z₀ = y₀ := L_or.apply_symm_apply y₀
      have hdet2 : 0 < (jacMatrix4 ((e₀ ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4)) y₀).det := by
        rw [← hy₀_eq]; exact hLor_orient e₀ he₀ z₀ hz₀_max hm₀_e₀
      exact mul_pos hdet1 hdet2
    exact ⟨fun y hy => (hpt y hy).1.contDiffWithinAt, fun y hy => (hpt y hy).2⟩
  have htrans_MQ : ∀ {e : OpenPartialHomeomorph M SpacetimePt4},
      IsCompatibleOrientedChart4 dev.atlas e →
      ContDiffOn ℝ (⊤ : ℕ∞) (e_Q ∘ (pushM e).symm) ((pushM e).symm ⁻¹' e_Q.source ∩ (pushM e).target) ∧
      (∀ x ∈ (pushM e).symm ⁻¹' e_Q.source ∩ (pushM e).target,
        0 < LinearMap.det (fderiv ℝ (e_Q ∘ (pushM e).symm) x).toLinearMap) := by
    intro e he_comp
    let D_MQ : Set SpacetimePt4 := (pushM e).symm ⁻¹' e_Q.source ∩ (pushM e).target
    have hD_open : IsOpen D_MQ := by
      dsimp only [D_MQ]; rw [Set.inter_comm]
      exact (pushM e).continuousOn_symm.isOpen_inter_preimage (pushM e).open_target e_Q.open_source
    have hpt : ∀ x₀ ∈ D_MQ,
        ContDiffAt ℝ (⊤ : ℕ∞) (e_Q ∘ (pushM e).symm) x₀ ∧
        0 < LinearMap.det (fderiv ℝ (e_Q ∘ (pushM e).symm) x₀).toLinearMap := by
      intro x₀ hx₀
      have hx₀_tgt : x₀ ∈ e.target := by rw [← (hpush_props e).2.1]; exact hx₀.2
      have hpre₀ : (pushM e).symm x₀ ∈ Set.range ι_Q := by rw [← heQ_src]; exact hx₀.1
      rw [(hpush_props e).2.2.2] at hpre₀
      rcases hpre₀ with ⟨z₀, hz₀_eq⟩
      obtain ⟨hz₀_max, hmap₀⟩ := (hcross_iff (e.symm x₀) z₀).mp hz₀_eq.symm
      have hm₀_e : maxSyncMap4 S z₀.1 ∈ e.source := by
        rw [hmap₀]; exact e.map_target hx₀_tgt
      obtain ⟨e₀, he₀, hm₀_e₀⟩ := dev.atlas.covers (maxSyncMap4 S z₀.1)
      obtain ⟨hWe₀_open, _, _, _, _, hloc₀⟩ := hmax.chart_preimage_props he₀
      obtain ⟨e_loc, hz₀_lsrc, hy₀_ltgt, hloc_coe, hloc_symm_cd⟩ := hloc₀ z₀.1 ⟨hz₀_max, hm₀_e₀⟩
      -- Compose `L_or ∘ e_loc.symm ∘ (e₀ ∘ e.symm)` near `x₀`!
      let U_loc_tgt : Set SpacetimePt4 :=
        e_loc.target ∩ e_loc.symm ⁻¹' (Q ∩ (maxSyncDomain4 S ∩ maxSyncMap4 S ⁻¹' e₀.source))
      have hUloc_open : IsOpen U_loc_tgt :=
        e_loc.continuousOn_symm.isOpen_inter_preimage e_loc.open_target (hQ_open.inter hWe₀_open)
      have hy₀_Uloc : (e₀ ∘ maxSyncMap4 S) z₀.1 ∈ U_loc_tgt := by
        refine ⟨hy₀_ltgt, ?_⟩
        have hl : e_loc.symm ((e₀ ∘ maxSyncMap4 S) z₀.1) = z₀.1 := by
          rw [← hloc_coe]; exact e_loc.left_inv hz₀_lsrc
        rw [mem_preimage, hl]; exact ⟨z₀.2, hz₀_max, hm₀_e₀⟩
      have he₀_x₀ : (e₀ ∘ e.symm) x₀ = (e₀ ∘ maxSyncMap4 S) z₀.1 := by
        dsimp only [Function.comp_apply]; rw [hmap₀]
      have hx₀_tr : x₀ ∈ e.symm ⁻¹' e₀.source ∩ e.target :=
        ⟨by rw [mem_preimage, ← hmap₀]; exact hm₀_e₀, hx₀_tgt⟩
      have htr_open : IsOpen (e.symm ⁻¹' e₀.source ∩ e.target) := by
        rw [Set.inter_comm]
        exact e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
      have hcd_tr : ContDiffAt ℝ (⊤ : ℕ∞) (e₀ ∘ e.symm) x₀ :=
        (he_comp.contDiff_to_atlas e₀ he₀).contDiffAt (htr_open.mem_nhds hx₀_tr)
      let V_x : Set SpacetimePt4 :=
        D_MQ ∩ ((e.symm ⁻¹' e₀.source ∩ e.target) ∩ (e₀ ∘ e.symm) ⁻¹' U_loc_tgt)
      have hVx_nhds : V_x ∈ nhds x₀ := by
        refine Filter.inter_mem (hD_open.mem_nhds hx₀)
          (Filter.inter_mem (htr_open.mem_nhds hx₀_tr) ?_)
        exact (hcd_tr.continuousAt).eventually (hUloc_open.mem_nhds (by rwa [he₀_x₀]))
      have hev : (e_Q ∘ (pushM e).symm) =ᶠ[nhds x₀]
          ((L_or : SpacetimePt4 → SpacetimePt4) ∘ e_loc.symm ∘ (e₀ ∘ e.symm)) := by
        filter_upwards [hVx_nhds] with x ⟨_, hx_tr, hx_U⟩
        let w := e_loc.symm ((e₀ ∘ e.symm) x)
        have hw_mem : w ∈ Q ∩ (maxSyncDomain4 S ∩ maxSyncMap4 S ⁻¹' e₀.source) := hx_U.2
        have hFw : (e₀ ∘ maxSyncMap4 S) w = (e₀ ∘ e.symm) x := by
          rw [← hloc_coe]; exact e_loc.right_inv hx_U.1
        have hmap_w : maxSyncMap4 S w = e.symm x :=
          e₀.injOn hw_mem.2.2 hx_tr.1 hFw
        have hglue_w : ι_M (e.symm x) = ι_Q ⟨w, hw_mem.1⟩ := by
          rw [← hmap_w]; exact (hglue_eq ⟨w, hw_mem.1⟩ hw_mem.2.1).symm
        dsimp only [Function.comp_apply]
        rw [(hpush_props e).2.2.2, hglue_w, heQ_apply]; rfl
      have hcd_loc_inv : ContDiffAt ℝ (⊤ : ℕ∞) e_loc.symm ((e₀ ∘ e.symm) x₀) := by
        have hsub : U_loc_tgt ⊆ e_loc.target ∩ e_loc.symm ⁻¹' (maxSyncDomain4 S ∩ maxSyncMap4 S ⁻¹' e₀.source) :=
          fun y ⟨h1, h2⟩ => ⟨h1, h2.2⟩
        exact (hloc_symm_cd.mono hsub).contDiffAt
          (hUloc_open.mem_nhds (by rwa [he₀_x₀]))
      have hcd_comp : ContDiffAt ℝ (⊤ : ℕ∞)
          ((L_or : SpacetimePt4 → SpacetimePt4) ∘ e_loc.symm ∘ (e₀ ∘ e.symm)) x₀ :=
        L_or.toContinuousLinearEquiv.contDiff.contDiffAt.comp x₀ (hcd_loc_inv.comp x₀ hcd_tr)
      have hcd_x₀ : ContDiffAt ℝ (⊤ : ℕ∞) (e_Q ∘ (pushM e).symm) x₀ :=
        hcd_comp.congr_of_eventuallyEq hev
      refine ⟨hcd_x₀, ?_⟩
      -- Inverse identity `((pushM e) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e).symm) =ᶠ[nhds x₀] id`:
      let y₀ := (e_Q ∘ (pushM e).symm) x₀
      have hy₀_DQM : y₀ ∈ e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target := by
        refine ⟨?_, e_Q.map_source hx₀.1⟩
        dsimp only [y₀, Function.comp_apply]
        rw [mem_preimage, e_Q.left_inv hx₀.1]
        exact (pushM e).map_target hx₀.2
      have hQM_props := htrans_QM he_comp
      have hDQM_open : IsOpen (e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target) := by
        rw [Set.inter_comm]
        exact e_Q.continuousOn_symm.isOpen_inter_preimage e_Q.open_target (pushM e).open_source
      have hdiff_QM : DifferentiableAt ℝ ((pushM e) ∘ e_Q.symm) y₀ :=
        (hQM_props.1.contDiffAt (hDQM_open.mem_nhds hy₀_DQM)).differentiableAt (by simp)
      have hdiff_MQ : DifferentiableAt ℝ (e_Q ∘ (pushM e).symm) x₀ :=
        hcd_x₀.differentiableAt (by simp)
      have hid_ev : (((pushM e) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e).symm)) =ᶠ[nhds x₀] id := by
        filter_upwards [hD_open.mem_nhds hx₀] with x hx
        dsimp only [Function.comp_apply, id_eq]
        rw [e_Q.left_inv hx.1, (pushM e).right_inv hx.2]
      have hJ_id : jacMatrix4 (((pushM e) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e).symm)) x₀ = 1 := by
        ext μ α
        have hev_μ : (fun q => (((pushM e) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e).symm)) q μ) =ᶠ[nhds x₀]
            (fun q : SpacetimePt4 => q μ) :=
          hid_ev.mono fun x hx => congrFun (congrArg WithLp.ofLp hx) μ
        have h1 : jacMatrix4 (((pushM e) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e).symm)) x₀ μ α =
            pderivE4 α (fun q => (((pushM e) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e).symm)) q μ) x₀ := rfl
        rw [h1, pderivE4_eq_of_eventuallyEq α hev_μ, pderivE4_coord_self, Matrix.one_apply]
      have hdet_prod : (jacMatrix4 ((pushM e) ∘ e_Q.symm) y₀).det *
          (jacMatrix4 (e_Q ∘ (pushM e).symm) x₀).det = 1 := by
        rw [← Matrix.det_mul,
          ← jacMatrix4_comp (ψ₂ := (pushM e) ∘ e_Q.symm) (ψ₁ := e_Q ∘ (pushM e).symm) hdiff_QM hdiff_MQ,
          hJ_id, Matrix.det_one]
      have hpos_QM : 0 < (jacMatrix4 ((pushM e) ∘ e_Q.symm) y₀).det := by
        rw [jacMatrix4_det_eq_linearMap_det hdiff_QM]
        exact hQM_props.2 y₀ hy₀_DQM
      rw [← jacMatrix4_det_eq_linearMap_det hdiff_MQ]
      nlinarith
    exact ⟨fun x hx => (hpt x hx).1.contDiffWithinAt, fun x hx => (hpt x hx).2⟩
  -- Helper: every `e ∈ dev.atlas.charts` is `IsCompatibleOrientedChart4 dev.atlas e`:
  have hatlas_comp : ∀ {e : OpenPartialHomeomorph M SpacetimePt4}, e ∈ dev.atlas.charts →
      IsCompatibleOrientedChart4 dev.atlas e := fun {e} he =>
    { contDiff_to_atlas := fun e₀ he₀ => dev.atlas.contDiff_transition e he e₀ he₀
      orient_to_atlas := fun e₀ he₀ => dev.atlas.orient_transition e he e₀ he₀
      contDiff_from_atlas := fun e₀ he₀ => dev.atlas.contDiff_transition e₀ he₀ e he
      orient_from_atlas := fun e₀ he₀ => dev.atlas.orient_transition e₀ he₀ e he }
  -- Build `atlas' : SmoothOrientedAtlas4 M'`:
  let atlas' : SmoothOrientedAtlas4 M' := {
    charts := (pushM '' dev.atlas.charts) ∪ {e_Q}
    covers := fun x => by
      have hcov : (∃ m : M, x = ι_M m) ∨ (∃ z : ↥Q, x = ι_Q z) :=
        Quotient.inductionOn' x fun r =>
          match r with
          | Sum.inl m => Or.inl ⟨m, rfl⟩
          | Sum.inr u => Or.inr ⟨u.down, rfl⟩
      rcases hcov with ⟨m, rfl⟩ | ⟨z, rfl⟩
      · obtain ⟨e, he, hm_e⟩ := dev.atlas.covers m
        exact ⟨pushM e, Or.inl ⟨e, he, rfl⟩, by rw [(hpush_props e).1]; exact ⟨m, hm_e, rfl⟩⟩
      · exact ⟨e_Q, Or.inr rfl, by rw [heQ_src]; exact ⟨z, rfl⟩⟩
    contDiff_transition := by
      rintro e₁' (⟨e₁, he₁, rfl⟩ | rfl) e₂' (⟨e₂, he₂, rfl⟩ | rfl)
      · have hfn : (pushM e₂) ∘ (pushM e₁).symm = e₂ ∘ e₁.symm := by
          funext y; dsimp only [Function.comp_apply]
          rw [(hpush_props e₁).2.2.2, (hpush_props e₂).2.2.1]
        have hdom : (pushM e₁).symm ⁻¹' (pushM e₂).source ∩ (pushM e₁).target =
            e₁.symm ⁻¹' e₂.source ∩ e₁.target := by
          ext y; simp only [mem_inter_iff, mem_preimage, (hpush_props e₁).2.2.2,
            (hpush_props e₂).1, (hpush_props e₁).2.1, mem_image]
          refine and_congr ?_ Iff.rfl
          exact ⟨fun ⟨m, hm, heq⟩ => by rcases hInl_emb.injective heq with rfl; exact hm,
            fun hy => ⟨e₁.symm y, hy, rfl⟩⟩
        rw [hfn, hdom]; exact dev.atlas.contDiff_transition e₁ he₁ e₂ he₂
      · exact (htrans_MQ (hatlas_comp he₁)).1
      · exact (htrans_QM (hatlas_comp he₂)).1
      · have hid : Set.EqOn (e_Q ∘ e_Q.symm) id (e_Q.symm ⁻¹' e_Q.source ∩ e_Q.target) :=
          fun y hy => e_Q.right_inv hy.2
        exact contDiffOn_id.congr hid
    orient_transition := by
      rintro e₁' (⟨e₁, he₁, rfl⟩ | rfl) e₂' (⟨e₂, he₂, rfl⟩ | rfl)
      · have hfn : (pushM e₂) ∘ (pushM e₁).symm = e₂ ∘ e₁.symm := by
          funext y; dsimp only [Function.comp_apply]
          rw [(hpush_props e₁).2.2.2, (hpush_props e₂).2.2.1]
        have hdom : (pushM e₁).symm ⁻¹' (pushM e₂).source ∩ (pushM e₁).target =
            e₁.symm ⁻¹' e₂.source ∩ e₁.target := by
          ext y; simp only [mem_inter_iff, mem_preimage, (hpush_props e₁).2.2.2,
            (hpush_props e₂).1, (hpush_props e₁).2.1, mem_image]
          refine and_congr ?_ Iff.rfl
          exact ⟨fun ⟨m, hm, heq⟩ => by rcases hInl_emb.injective heq with rfl; exact hm,
            fun hy => ⟨e₁.symm y, hy, rfl⟩⟩
        rw [hfn, hdom]; exact dev.atlas.orient_transition e₁ he₁ e₂ he₂
      · exact (htrans_MQ (hatlas_comp he₁)).2
      · exact (htrans_QM (hatlas_comp he₂)).2
      · intro y hy
        have hid_ev : (e_Q ∘ e_Q.symm) =ᶠ[nhds y] id := by
          filter_upwards [e_Q.open_target.mem_nhds hy.2] with w hw using e_Q.right_inv hw
        rw [hid_ev.fderiv_eq, fderiv_id]; simp
  }
  -- Metric `gChart'` on `atlas'`:
  let g_Q : Sym2Field4 := pullbackSym2Field4 T.g_sync (L_or.symm : SpacetimePt4 → SpacetimePt4)
  let gChart' : OpenPartialHomeomorph M' SpacetimePt4 → Sym2Field4 := fun e' =>
    open Classical in
    if e' = e_Q then g_Q
    else if h : ∃ e ∈ dev.atlas.charts, pushM e = e' then dev.gChart (Classical.choose h)
    else minkowskiMetric4
  have hg_eQ : gChart' e_Q = g_Q := by
    classical
    dsimp only [gChart']; simp
  have hg_pushM : ∀ e ∈ dev.atlas.charts, ∀ y ∈ e.target, gChart' (pushM e) y = dev.gChart e y := by
    intro e he y hy
    classical
    have hne : pushM e ≠ e_Q := (heQ_ne_push e).symm
    have hex : ∃ e₀ ∈ dev.atlas.charts, pushM e₀ = pushM e := ⟨e, he, rfl⟩
    dsimp only [gChart']
    simp only [hne, ↓reduceIte, hex, ↓reduceDIte]
    let e₀ := Classical.choose hex
    obtain ⟨he₀, heq_push⟩ := Classical.choose_spec hex
    have htgt_eq : e₀.target = e.target := by
      rw [← (hpush_props e₀).2.1, heq_push, (hpush_props e).2.1]
    have hsrc_eq : e₀.source = e.source := by
      have himg : ι_M '' e₀.source = ι_M '' e.source := by
        rw [← (hpush_props e₀).1, heq_push, (hpush_props e).1]
      exact hInl_emb.injective.image_injective himg
    have hcomp_id : ∀ w ∈ e.target, (e₀ ∘ e.symm) w = w := fun w hw => by
      calc e₀ (e.symm w) = pushM e₀ (ι_M (e.symm w)) := ((hpush_props e₀).2.2.1 _).symm
        _ = pushM e ((pushM e).symm w) := by rw [heq_push, (hpush_props e).2.2.2]
        _ = w := (pushM e).right_inv (by rwa [(hpush_props e).2.1])
    have hev_id : (e₀ ∘ e.symm) =ᶠ[nhds y] id := by
      filter_upwards [e.open_target.mem_nhds hy] with w hw using hcomp_id w hw
    have hy_dom : y ∈ e.symm ⁻¹' e₀.source ∩ e.target :=
      ⟨by rw [mem_preimage, hsrc_eq]; exact e.map_target hy, hy⟩
    ext α β
    have htr := dev.transform_g e he e₀ he₀ y hy_dom α β
    have hp_id : ∀ (γ μ : Fin 4), pderivE4 γ (fun q => e₀ (e.symm q) μ) y = if μ = γ then 1 else 0 := by
      intro γ μ
      have hev_μ : (fun q => e₀ (e.symm q) μ) =ᶠ[nhds y] (fun q : SpacetimePt4 => q μ) :=
        hev_id.mono fun q hq => congrFun (congrArg WithLp.ofLp hq) μ
      rw [pderivE4_eq_of_eventuallyEq γ hev_μ]
      exact pderivE4_coord_self γ μ y
    simp_rw [hp_id] at htr
    have hcomp_y : e₀ (e.symm y) = y := hcomp_id y hy
    rw [hcomp_y] at htr
    change dev.gChart e₀ y α β = dev.gChart e y α β
    rw [htr, Fin.sum_univ_four]
    fin_cases α <;> fin_cases β <;> simp
  -- Smoothness and vacuum property of `gChart'`:
  have hLor_symm_unit : ∀ y : SpacetimePt4,
      IsUnit (jacMatrix4 (L_or.symm : SpacetimePt4 → SpacetimePt4) y).det := by
    intro y; rw [hLor_symm]; exact hLor_unit y
  have heQ_maps_sync : MapsTo (L_or.symm : SpacetimePt4 → SpacetimePt4) e_Q.target T.U_sync := by
    rw [heQ_tgt]
    rintro _ ⟨w, hwQ, rfl⟩
    rw [L_or.symm_apply_apply]
    exact S.hP_sub_sync (hQ_sub_P hwQ)
  have hsmooth_g' : ∀ e' ∈ atlas'.charts, ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => gChart' e' x α β) e'.target := by
    rintro e' (⟨e, he, rfl⟩ | rfl) α β
    · rw [(hpush_props e).2.1]
      exact (dev.smooth_g e he α β).congr fun y hy => congrFun (congrFun (hg_pushM e he y hy) α) β
    · rw [hg_eQ]
      exact contDiffOn_pullbackSym2Field4_top e_Q.open_target T.hg_sync_cd
        (fun μ => ((coordCLM4 μ).contDiff.comp L_or.symm.toContinuousLinearEquiv.contDiff).contDiffOn)
        heQ_maps_sync α β
  have hvac_g' : ∀ e' ∈ atlas'.charts, SatisfiesEinsteinVacuum4 (gChart' e') e'.target := by
    rintro e' (⟨e, he, rfl⟩ | rfl)
    · rw [(hpush_props e).2.1]
      have hvac₀ := dev.vacuum_g e he
      have heq_t : ∀ y ∈ e.target, gChart' (pushM e) y = dev.gChart e y := hg_pushM e he
      refine {
        lorentzian := {
          symm := fun y hy => by rw [heq_t y hy]; exact hvac₀.lorentzian.symm y hy
          det_neg := fun y hy => by rw [heq_t y hy]; exact hvac₀.lorentzian.det_neg y hy
          exists_timelike := fun y hy => by rw [heq_t y hy]; exact hvac₀.lorentzian.exists_timelike y hy
          spatial_posDef := fun y hy => by rw [heq_t y hy]; exact hvac₀.lorentzian.spatial_posDef y hy
        }
        ricci_eq_zero := fun y hy α β => by
          have hev : gChart' (pushM e) =ᶠ[nhds y] dev.gChart e := by
            filter_upwards [e.open_target.mem_nhds hy] with w hw using heq_t w hw
          rw [ricci4_eq_of_eventuallyEq hev]; exact hvac₀.ricci_eq_zero y hy α β
      }
    · rw [hg_eQ]
      exact satisfiesEinsteinVacuum4_pullback T.hU_sync_open e_Q.open_target
        (fun α β => (T.hg_sync_cd α β).of_le (by simp)) T.hg_sync_vac
        (fun μ => (((coordCLM4 μ).contDiff.comp (n := (⊤ : ℕ∞)) L_or.symm.toContinuousLinearEquiv.contDiff).contDiffOn).of_le (by simp))
        heQ_maps_sync (fun y _ => hLor_symm_unit y)
  -- Tensor transformation law `transform_g'` on `atlas'`:
  have htr_g_QM : ∀ e ∈ dev.atlas.charts,
      ∀ y ∈ e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target,
        gChart' e_Q y = pullbackSym2Field4 (gChart' (pushM e)) ((pushM e) ∘ e_Q.symm) y := by
    intro e he y hy
    rw [hg_eQ]
    have hDQM_open : IsOpen (e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target) := by
      rw [Set.inter_comm]
      exact e_Q.continuousOn_symm.isOpen_inter_preimage e_Q.open_target (pushM e).open_source
    have hy_tgt := hy.2; rw [heQ_tgt] at hy_tgt
    rcases hy_tgt with ⟨z_val, hz_Q, rfl⟩
    have hsymm_L : L_or.symm (L_or z_val) = z_val := L_or.symm_apply_apply z_val
    have hz_Q' : L_or.symm (L_or z_val) ∈ Q := by rwa [hsymm_L]
    have hpre := hy.1
    rw [mem_preimage, heQ_symm (L_or z_val) hz_Q', (hpush_props e).1] at hpre
    rcases hpre with ⟨m, hm_e, hmz⟩
    obtain ⟨hz_max', rfl⟩ := (hcross_iff m ⟨L_or.symm (L_or z_val), hz_Q'⟩).mp hmz
    have hz_max : z_val ∈ maxSyncDomain4 S := by
      change L_or.symm (L_or z_val) ∈ maxSyncDomain4 S at hz_max'
      rwa [hsymm_L] at hz_max'
    change maxSyncMap4 S (L_or.symm (L_or z_val)) ∈ e.source at hm_e
    rw [hsymm_L] at hm_e
    obtain ⟨hWe_open, hcd_We, hiso_We, _, _, _⟩ := hmax.chart_preimage_props he
    let V_y : Set SpacetimePt4 :=
      (e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target) ∩
        L_or.symm ⁻¹' (maxSyncDomain4 S ∩ maxSyncMap4 S ⁻¹' e.source)
    have hVy_open : IsOpen V_y :=
      hDQM_open.inter (L_or.symm.continuous.isOpen_preimage _ hWe_open)
    have hy_Vy : L_or z_val ∈ V_y := ⟨hy, by rw [mem_preimage, hsymm_L]; exact ⟨hz_max, hm_e⟩⟩
    have hev : ((pushM e) ∘ e_Q.symm) =ᶠ[nhds (L_or z_val)]
        ((e ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4)) := by
      filter_upwards [hVy_open.mem_nhds hy_Vy] with w ⟨⟨_, hw_t⟩, hw_We⟩
      rw [heQ_tgt] at hw_t; rcases hw_t with ⟨zw, hzw_Q, rfl⟩
      have hsL : L_or.symm (L_or zw) = zw := L_or.symm_apply_apply zw
      have hzw_Q' : L_or.symm (L_or zw) ∈ Q := by rwa [hsL]
      dsimp only [Function.comp_apply]
      rw [heQ_symm (L_or zw) hzw_Q', hglue_eq _ hw_We.1, (hpush_props e).2.2.1]
    have hJ_eq : jacMatrix4 ((pushM e) ∘ e_Q.symm) (L_or z_val) =
        jacMatrix4 ((e ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4)) (L_or z_val) := by
      ext μ α
      exact pderivE4_eq_of_eventuallyEq α
        (hev.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) μ)
    have hval_eq : ((pushM e) ∘ e_Q.symm) (L_or z_val) = e (maxSyncMap4 S z_val) := by
      rw [hev.self_of_nhds]; dsimp only [Function.comp_apply]; rw [hsymm_L]
    have hdiff_F : DifferentiableAt ℝ (e ∘ maxSyncMap4 S) (L_or.symm (L_or z_val)) := by
      rw [hsymm_L]
      exact (hcd_We.contDiffAt (hWe_open.mem_nhds ⟨hz_max, hm_e⟩)).differentiableAt (by simp)
    have hdiff_L : DifferentiableAt ℝ (L_or.symm : SpacetimePt4 → SpacetimePt4) (L_or z_val) :=
      L_or.symm.toContinuousLinearEquiv.differentiableAt
    dsimp only [g_Q]
    have hiso_z : T.g_sync (L_or.symm (L_or z_val)) =
        pullbackSym2Field4 (dev.gChart e) (e ∘ maxSyncMap4 S) (L_or.symm (L_or z_val)) := by
      rw [hsymm_L]; exact hiso_We z_val ⟨hz_max, hm_e⟩
    rw [pullbackSym2Field4_eq_matrix_mul, hiso_z,
      ← pullbackSym2Field4_eq_matrix_mul _ (L_or.symm : SpacetimePt4 → SpacetimePt4) (L_or z_val),
      pullbackSym2Field4_comp (dev.gChart e) hdiff_F hdiff_L,
      pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul,
      hJ_eq, hval_eq, hg_pushM e he _ (e.map_source hm_e)]
    dsimp only [Function.comp_apply]; rw [hsymm_L]
  have htransform_g' : ∀ e₁' ∈ atlas'.charts, ∀ e₂' ∈ atlas'.charts,
      ∀ x ∈ e₁'.symm ⁻¹' e₂'.source ∩ e₁'.target, ∀ α β : Fin 4,
        gChart' e₁' x α β =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            gChart' e₂' (e₂' (e₁'.symm x)) μ ν *
              pderivE4 α (fun y => e₂' (e₁'.symm y) μ) x *
              pderivE4 β (fun y => e₂' (e₁'.symm y) ν) x := by
    intro e₁' he₁' e₂' he₂' x hx α β
    change gChart' e₁' x α β = pullbackSym2Field4 (gChart' e₂') (e₂' ∘ e₁'.symm) x α β
    rcases he₁' with ⟨e₁, he₁, rfl⟩ | rfl <;> rcases he₂' with ⟨e₂, he₂, rfl⟩ | rfl
    · have hfn : (pushM e₂) ∘ (pushM e₁).symm = e₂ ∘ e₁.symm := by
        funext y; dsimp only [Function.comp_apply]
        rw [(hpush_props e₁).2.2.2, (hpush_props e₂).2.2.1]
      have hx₁_t : x ∈ e₁.target := by rw [← (hpush_props e₁).2.1]; exact hx.2
      have hx₂_s : e₁.symm x ∈ e₂.source := by
        have hp := hx.1
        rw [mem_preimage, (hpush_props e₁).2.2.2, (hpush_props e₂).1] at hp
        rcases hp with ⟨m, hm, heq⟩
        rcases hInl_emb.injective heq with rfl; exact hm
      rw [hg_pushM e₁ he₁ x hx₁_t, hfn]
      have hpb_def : pullbackSym2Field4 (gChart' (pushM e₂)) (e₂ ∘ e₁.symm) x α β =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            gChart' (pushM e₂) (e₂ (e₁.symm x)) μ ν *
              pderivE4 α (fun y => e₂ (e₁.symm y) μ) x *
              pderivE4 β (fun y => e₂ (e₁.symm y) ν) x := rfl
      rw [hpb_def, dev.transform_g e₁ he₁ e₂ he₂ x ⟨hx₂_s, hx₁_t⟩ α β]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [hg_pushM e₂ he₂ _ (e₂.map_source hx₂_s)]
    · -- `(pushM e₁) → e_Q`: invert `e_Q → (pushM e₁)`!
      let y := (e_Q ∘ (pushM e₁).symm) x
      have hy_dom : y ∈ e_Q.symm ⁻¹' (pushM e₁).source ∩ e_Q.target :=
        ⟨by dsimp only [y, Function.comp_apply]; rw [mem_preimage, e_Q.left_inv hx.1]; exact (pushM e₁).map_target hx.2,
         e_Q.map_source hx.1⟩
      have hQM_eq := htr_g_QM e₁ he₁ y hy_dom
      have hD_MQ : IsOpen ((pushM e₁).symm ⁻¹' e_Q.source ∩ (pushM e₁).target) := by
        rw [Set.inter_comm]
        exact (pushM e₁).continuousOn_symm.isOpen_inter_preimage (pushM e₁).open_target e_Q.open_source
      have hD_QM : IsOpen (e_Q.symm ⁻¹' (pushM e₁).source ∩ e_Q.target) := by
        rw [Set.inter_comm]
        exact e_Q.continuousOn_symm.isOpen_inter_preimage e_Q.open_target (pushM e₁).open_source
      have hdiff_MQ : DifferentiableAt ℝ (e_Q ∘ (pushM e₁).symm) x :=
        ((atlas'.contDiff_transition (pushM e₁) (Or.inl ⟨e₁, he₁, rfl⟩) e_Q (Or.inr rfl)).contDiffAt
          (hD_MQ.mem_nhds hx)).differentiableAt (by simp)
      have hdiff_QM : DifferentiableAt ℝ ((pushM e₁) ∘ e_Q.symm) y :=
        ((atlas'.contDiff_transition e_Q (Or.inr rfl) (pushM e₁) (Or.inl ⟨e₁, he₁, rfl⟩)).contDiffAt
          (hD_QM.mem_nhds hy_dom)).differentiableAt (by simp)
      have hid_ev : (((pushM e₁) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e₁).symm)) =ᶠ[nhds x] id := by
        filter_upwards [hD_MQ.mem_nhds hx] with w hw
        dsimp only [Function.comp_apply, id_eq]
        rw [e_Q.left_inv hw.1, (pushM e₁).right_inv hw.2]
      have hpb_comp := pullbackSym2Field4_comp (gChart' (pushM e₁))
        (ψ₂ := (pushM e₁) ∘ e_Q.symm) (ψ₁ := e_Q ∘ (pushM e₁).symm) hdiff_QM hdiff_MQ
      have hmat : pullbackSym2Field4 (gChart' e_Q) (e_Q ∘ (pushM e₁).symm) x = gChart' (pushM e₁) x := by
        rw [pullbackSym2Field4_eq_matrix_mul, hQM_eq,
          ← pullbackSym2Field4_eq_matrix_mul _ (e_Q ∘ (pushM e₁).symm) x, hpb_comp,
          pullbackSym2Field4_eq_matrix_mul]
        have hJ_id : jacMatrix4 (((pushM e₁) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e₁).symm)) x = 1 := by
          ext μ γ
          have hev_μ : (fun q => (((pushM e₁) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e₁).symm)) q μ) =ᶠ[nhds x]
              (fun q : SpacetimePt4 => q μ) :=
            hid_ev.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) μ
          have h1 : jacMatrix4 (((pushM e₁) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e₁).symm)) x μ γ =
              pderivE4 γ (fun q => (((pushM e₁) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e₁).symm)) q μ) x := rfl
          rw [h1, pderivE4_eq_of_eventuallyEq γ hev_μ, pderivE4_coord_self, Matrix.one_apply]
        have hval_id : (((pushM e₁) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e₁).symm)) x = x := hid_ev.self_of_nhds
        rw [hJ_id, hval_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      exact congrFun (congrFun hmat.symm α) β
    · exact congrFun (congrFun (htr_g_QM e₂ he₂ x hx) α) β
    · have hid_ev : (e_Q ∘ e_Q.symm) =ᶠ[nhds x] id := by
        filter_upwards [e_Q.open_target.mem_nhds hx.2] with w hw using e_Q.right_inv hw
      have hmat : pullbackSym2Field4 (gChart' e_Q) (e_Q ∘ e_Q.symm) x = gChart' e_Q x := by
        rw [pullbackSym2Field4_eq_matrix_mul]
        have hJ_id : jacMatrix4 (e_Q ∘ e_Q.symm) x = 1 := by
          ext μ γ
          have hev_μ : (fun q => (e_Q ∘ e_Q.symm) q μ) =ᶠ[nhds x] (fun q : SpacetimePt4 => q μ) :=
            hid_ev.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) μ
          have h1 : jacMatrix4 (e_Q ∘ e_Q.symm) x μ γ =
              pderivE4 γ (fun q => (e_Q ∘ e_Q.symm) q μ) x := rfl
          rw [h1, pderivE4_eq_of_eventuallyEq γ hev_μ, pderivE4_coord_self, Matrix.one_apply]
        have hval_id : (e_Q ∘ e_Q.symm) x = x := e_Q.right_inv hx.2
        rw [hJ_id, hval_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      exact congrFun (congrFun hmat.symm α) β
  -- Spacelike embedded hypersurface `ι_M '' dev.cauchySlice`:
  have hspacelike' : IsSmoothEmbeddedSpacelikeHypersurfaceAtlas4 atlas' gChart' (ι_M '' dev.cauchySlice) := by
    rintro _ ⟨p, hp_sl, rfl⟩
    obtain ⟨e_sl, he_sl_comp, hp_src, hsl_img, hposDef_sl⟩ := dev.spacelike_cauchySlice p hp_sl
    let e_sl' := pushM e_sl
    have he_sl'_comp : IsCompatibleOrientedChart4 atlas' e_sl' := {
      contDiff_to_atlas := by
        rintro e₀' (⟨e₀, he₀, rfl⟩ | rfl)
        · have hfn : (pushM e₀) ∘ e_sl'.symm = e₀ ∘ e_sl.symm := by
            funext y; dsimp only [e_sl', Function.comp_apply]
            rw [(hpush_props e_sl).2.2.2, (hpush_props e₀).2.2.1]
          have hdom : e_sl'.symm ⁻¹' (pushM e₀).source ∩ e_sl'.target =
              e_sl.symm ⁻¹' e₀.source ∩ e_sl.target := by
            ext y; simp only [e_sl', mem_inter_iff, mem_preimage, (hpush_props e_sl).2.2.2,
              (hpush_props e₀).1, (hpush_props e_sl).2.1, mem_image]
            refine and_congr ?_ Iff.rfl
            exact ⟨fun ⟨m, hm, heq⟩ => by rcases hInl_emb.injective heq with rfl; exact hm,
              fun hy => ⟨e_sl.symm y, hy, rfl⟩⟩
          rw [hfn, hdom]; exact he_sl_comp.contDiff_to_atlas e₀ he₀
        · exact (htrans_MQ he_sl_comp).1
      orient_to_atlas := by
        rintro e₀' (⟨e₀, he₀, rfl⟩ | rfl)
        · have hfn : (pushM e₀) ∘ e_sl'.symm = e₀ ∘ e_sl.symm := by
            funext y; dsimp only [e_sl', Function.comp_apply]
            rw [(hpush_props e_sl).2.2.2, (hpush_props e₀).2.2.1]
          have hdom : e_sl'.symm ⁻¹' (pushM e₀).source ∩ e_sl'.target =
              e_sl.symm ⁻¹' e₀.source ∩ e_sl.target := by
            ext y; simp only [e_sl', mem_inter_iff, mem_preimage, (hpush_props e_sl).2.2.2,
              (hpush_props e₀).1, (hpush_props e_sl).2.1, mem_image]
            refine and_congr ?_ Iff.rfl
            exact ⟨fun ⟨m, hm, heq⟩ => by rcases hInl_emb.injective heq with rfl; exact hm,
              fun hy => ⟨e_sl.symm y, hy, rfl⟩⟩
          rw [hfn, hdom]; exact he_sl_comp.orient_to_atlas e₀ he₀
        · exact (htrans_MQ he_sl_comp).2
      contDiff_from_atlas := by
        rintro e₀' (⟨e₀, he₀, rfl⟩ | rfl)
        · have hfn : e_sl' ∘ (pushM e₀).symm = e_sl ∘ e₀.symm := by
            funext y; dsimp only [e_sl', Function.comp_apply]
            rw [(hpush_props e₀).2.2.2, (hpush_props e_sl).2.2.1]
          have hdom : (pushM e₀).symm ⁻¹' e_sl'.source ∩ (pushM e₀).target =
              e₀.symm ⁻¹' e_sl.source ∩ e₀.target := by
            ext y; simp only [e_sl', mem_inter_iff, mem_preimage, (hpush_props e₀).2.2.2,
              (hpush_props e_sl).1, (hpush_props e₀).2.1, mem_image]
            refine and_congr ?_ Iff.rfl
            exact ⟨fun ⟨m, hm, heq⟩ => by rcases hInl_emb.injective heq with rfl; exact hm,
              fun hy => ⟨e₀.symm y, hy, rfl⟩⟩
          rw [hfn, hdom]; exact he_sl_comp.contDiff_from_atlas e₀ he₀
        · exact (htrans_QM he_sl_comp).1
      orient_from_atlas := by
        rintro e₀' (⟨e₀, he₀, rfl⟩ | rfl)
        · have hfn : e_sl' ∘ (pushM e₀).symm = e_sl ∘ e₀.symm := by
            funext y; dsimp only [e_sl', Function.comp_apply]
            rw [(hpush_props e₀).2.2.2, (hpush_props e_sl).2.2.1]
          have hdom : (pushM e₀).symm ⁻¹' e_sl'.source ∩ (pushM e₀).target =
              e₀.symm ⁻¹' e_sl.source ∩ e₀.target := by
            ext y; simp only [e_sl', mem_inter_iff, mem_preimage, (hpush_props e₀).2.2.2,
              (hpush_props e_sl).1, (hpush_props e₀).2.1, mem_image]
            refine and_congr ?_ Iff.rfl
            exact ⟨fun ⟨m, hm, heq⟩ => by rcases hInl_emb.injective heq with rfl; exact hm,
              fun hy => ⟨e₀.symm y, hy, rfl⟩⟩
          rw [hfn, hdom]; exact he_sl_comp.orient_from_atlas e₀ he₀
        · exact (htrans_QM he_sl_comp).2
    }
    refine ⟨e_sl', he_sl'_comp, ?_, ?_, ?_⟩
    · dsimp only [e_sl']; rw [(hpush_props e_sl).1]; exact ⟨p, hp_src, rfl⟩
    · have himg_eq : e_sl' '' (e_sl'.source ∩ (ι_M '' dev.cauchySlice)) =
          e_sl '' (e_sl.source ∩ dev.cauchySlice) := by
        ext x; constructor
        · rintro ⟨x', ⟨hx'_s, m, hm_sl, rfl⟩, rfl⟩
          dsimp only [e_sl'] at hx'_s ⊢
          rw [(hpush_props e_sl).1] at hx'_s
          rcases hx'_s with ⟨m', hm'_s, heq⟩
          rcases hInl_emb.injective heq with rfl
          rw [(hpush_props e_sl).2.2.1]; exact ⟨m', ⟨hm'_s, hm_sl⟩, rfl⟩
        · rintro ⟨m, ⟨hm_s, hm_sl⟩, rfl⟩
          refine ⟨ι_M m, ⟨?_, m, hm_sl, rfl⟩, (hpush_props e_sl).2.2.1 m⟩
          dsimp only [e_sl']; rw [(hpush_props e_sl).1]; exact ⟨m, hm_s, rfl⟩
      rw [himg_eq, hsl_img, (hpush_props e_sl).2.1]
    · intro x hx hx0
      have hx_t : x ∈ e_sl.target := by rw [← (hpush_props e_sl).2.1]; exact hx
      -- Compare `pullbackMetricAtlas4 atlas' gChart' e_sl'.symm x` and `pullbackMetricAtlas4 dev.atlas dev.gChart e_sl.symm x`:
      have hpb_eq : pullbackMetricAtlas4 atlas' gChart' e_sl'.symm x =
          pullbackMetricAtlas4 dev.atlas dev.gChart e_sl.symm x := by
        let e_M := Classical.choose (dev.atlas.covers (e_sl.symm x))
        obtain ⟨he_M, hm_eM⟩ := Classical.choose_spec (dev.atlas.covers (e_sl.symm x))
        let e_M' := Classical.choose (atlas'.covers (e_sl'.symm x))
        obtain ⟨he_M', hm_eM'⟩ := Classical.choose_spec (atlas'.covers (e_sl'.symm x))
        have h1 : pullbackMetricAtlas4 dev.atlas dev.gChart e_sl.symm x =
            pullbackSym2Field4 (dev.gChart e_M) (e_M ∘ e_sl.symm) x := rfl
        have h2 : pullbackMetricAtlas4 atlas' gChart' e_sl'.symm x =
            pullbackSym2Field4 (gChart' e_M') (e_M' ∘ e_sl'.symm) x := rfl
        rw [h1, h2]
        -- Both equal `pullbackSym2Field4 (gChart' (pushM e_M)) ((pushM e_M) ∘ e_sl'.symm) x`!
        have hfn_M : (pushM e_M) ∘ e_sl'.symm = e_M ∘ e_sl.symm := by
          funext y; dsimp only [e_sl', Function.comp_apply]
          rw [(hpush_props e_sl).2.2.2, (hpush_props e_M).2.2.1]
        have hpb_pushM : pullbackSym2Field4 (gChart' (pushM e_M)) ((pushM e_M) ∘ e_sl'.symm) x =
            pullbackSym2Field4 (dev.gChart e_M) (e_M ∘ e_sl.symm) x := by
          rw [hfn_M, pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul,
            show (e_M ∘ e_sl.symm) x = e_M (e_sl.symm x) from rfl,
            hg_pushM e_M he_M _ (e_M.map_source hm_eM)]
        rw [← hpb_pushM]
        -- Now relate `e_M'` and `pushM e_M` via `htransform_g'`!
        let y₁ := ((pushM e_M) ∘ e_sl'.symm) x
        have hx'_eM : e_sl'.symm x ∈ (pushM e_M).source := by
          dsimp only [e_sl']; rw [(hpush_props e_sl).2.2.2, (hpush_props e_M).1]
          exact ⟨e_sl.symm x, hm_eM, rfl⟩
        have hy₁_dom : y₁ ∈ (pushM e_M).symm ⁻¹' e_M'.source ∩ (pushM e_M).target :=
          ⟨by dsimp only [y₁, Function.comp_apply]; rw [mem_preimage, (pushM e_M).left_inv hx'_eM]; exact hm_eM',
           (pushM e_M).map_source hx'_eM⟩
        have hpush_mem : pushM e_M ∈ atlas'.charts := Or.inl ⟨e_M, he_M, rfl⟩
        have hg_rel : gChart' (pushM e_M) y₁ =
            pullbackSym2Field4 (gChart' e_M') (e_M' ∘ (pushM e_M).symm) y₁ := by
          ext α β; exact htransform_g' (pushM e_M) hpush_mem e_M' he_M' y₁ hy₁_dom α β
        have hdom_tr : IsOpen ((pushM e_M).symm ⁻¹' e_M'.source ∩ (pushM e_M).target) := by
          rw [Set.inter_comm]
          exact (pushM e_M).continuousOn_symm.isOpen_inter_preimage (pushM e_M).open_target e_M'.open_source
        have hdiff_tr : DifferentiableAt ℝ (e_M' ∘ (pushM e_M).symm) y₁ :=
          ((atlas'.contDiff_transition (pushM e_M) hpush_mem e_M' he_M').contDiffAt
            (hdom_tr.mem_nhds hy₁_dom)).differentiableAt (by simp)
        have hx_sl_dom : x ∈ e_sl'.symm ⁻¹' (pushM e_M).source ∩ e_sl'.target :=
          ⟨hx'_eM, hx⟩
        have hdom_sl : IsOpen (e_sl'.symm ⁻¹' (pushM e_M).source ∩ e_sl'.target) := by
          rw [Set.inter_comm]
          exact e_sl'.continuousOn_symm.isOpen_inter_preimage e_sl'.open_target (pushM e_M).open_source
        have hdiff_sl : DifferentiableAt ℝ ((pushM e_M) ∘ e_sl'.symm) x :=
          ((he_sl'_comp.contDiff_to_atlas (pushM e_M) hpush_mem).contDiffAt
            (hdom_sl.mem_nhds hx_sl_dom)).differentiableAt (by simp)
        have hev_comp : (e_M' ∘ e_sl'.symm) =ᶠ[nhds x]
            ((e_M' ∘ (pushM e_M).symm) ∘ ((pushM e_M) ∘ e_sl'.symm)) := by
          filter_upwards [hdom_sl.mem_nhds hx_sl_dom] with w hw
          dsimp only [Function.comp_apply]
          rw [(pushM e_M).left_inv hw.1]
        have hJ_comp : jacMatrix4 (e_M' ∘ e_sl'.symm) x =
            jacMatrix4 ((e_M' ∘ (pushM e_M).symm) ∘ ((pushM e_M) ∘ e_sl'.symm)) x := by
          ext μ γ
          exact pderivE4_eq_of_eventuallyEq γ
            (hev_comp.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) μ)
        have hval_comp : (e_M' ∘ e_sl'.symm) x =
            ((e_M' ∘ (pushM e_M).symm) ∘ ((pushM e_M) ∘ e_sl'.symm)) x := hev_comp.self_of_nhds
        symm
        rw [pullbackSym2Field4_eq_matrix_mul, hg_rel,
          ← pullbackSym2Field4_eq_matrix_mul _ ((pushM e_M) ∘ e_sl'.symm) x,
          pullbackSym2Field4_comp (gChart' e_M') (ψ₂ := e_M' ∘ (pushM e_M).symm) (ψ₁ := (pushM e_M) ∘ e_sl'.symm) hdiff_tr hdiff_sl,
          pullbackSym2Field4_eq_matrix_mul, pullbackSym2Field4_eq_matrix_mul,
          hJ_comp, hval_comp]
      have hblk : admSpatialBlock4 (pullbackMetricAtlas4 atlas' gChart' e_sl'.symm) x =
          admSpatialBlock4 (pullbackMetricAtlas4 dev.atlas dev.gChart e_sl.symm) x := by
        ext i j; exact congrFun (congrFun hpb_eq (spatialIdx4 i)) (spatialIdx4 j)
      rw [hblk]; exact hposDef_sl x hx_t hx0
  exact ⟨atlas', gChart', rfl, heQ_not_img, hg_eQ, hg_pushM, hsmooth_g', hvac_g',
    htransform_g', hspacelike'⟩


/-- Smooth global future-directed timelike vector field `timeVec'` on `(M', atlas', gChart')`
blending `(ι_M)_* dev.timeVec` and `(e_Q)^* (basisE4 0)` via the Euclidean separation cutoff on
`Ω_good = ((frontier Q) \ maxSyncDomain4 S)ᶜ`. -/
lemma gluedManifold4_timeVec.{u}
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {dev : VacuumDevelopment4 M} {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T)
    {Q : Set SpacetimePt4} (hQ_open : IsOpen Q) (hQ_pre : IsPreconnected Q)
    (h0_Q : (0 : SpacetimePt4) ∈ Q) (hQ_sub_P : Q ⊆ S.P)
    (hclQ_sub_P : closure Q ⊆ S.P) (hclQ_cpt : IsCompact (closure Q))
    (hsl_Q_old : mkSpacetimePt4 S.u_slice 0 ∈ Q ∩ S.P_old)
    {L_or : SpacetimePt4 ≃ₗᵢ[ℝ] SpacetimePt4}
    (hLor_symm : L_or.symm = L_or)
    (hLor_e0 : ∀ z : SpacetimePt4,
      ((jacMatrix4 (L_or : SpacetimePt4 → SpacetimePt4) z).mulVec (fun μ => (basisE4 0) μ)) =
        fun μ => (basisE4 0) μ)
    {atlas' : SmoothOrientedAtlas4 (GluedManifold4.{u} hR hΛ S Q)}
    {gChart' : OpenPartialHomeomorph (GluedManifold4.{u} hR hΛ S Q) SpacetimePt4 → Sym2Field4}
    (hatlas'_eq :
      let htopo := gluedManifold4_topology_props hR hΛ S hQ_open hQ_pre h0_Q hQ_sub_P hsl_Q_old
      atlas'.charts =
        (pushChartOpenEmb4 htopo.2.2.1 (Φ 0) '' dev.atlas.charts) ∪
          {syncPatchChart4 hQ_open h0_Q htopo.2.2.2.1 L_or})
    (hg_eQ :
      let htopo := gluedManifold4_topology_props hR hΛ S hQ_open hQ_pre h0_Q hQ_sub_P hsl_Q_old
      gChart' (syncPatchChart4 hQ_open h0_Q htopo.2.2.2.1 L_or) =
        pullbackSym2Field4 T.g_sync (L_or.symm : SpacetimePt4 → SpacetimePt4))
    (hg_pushM :
      let htopo := gluedManifold4_topology_props hR hΛ S hQ_open hQ_pre h0_Q hQ_sub_P hsl_Q_old
      ∀ e ∈ dev.atlas.charts, ∀ y ∈ e.target,
        gChart' (pushChartOpenEmb4 htopo.2.2.1 (Φ 0) e) y = dev.gChart e y)
    (htransform_g' :
      ∀ e₁' ∈ atlas'.charts, ∀ e₂' ∈ atlas'.charts,
        ∀ x ∈ e₁'.symm ⁻¹' e₂'.source ∩ e₁'.target, ∀ α β : Fin 4,
          gChart' e₁' x α β =
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              gChart' e₂' (e₂' (e₁'.symm x)) μ ν *
                pderivE4 α (fun y => e₂' (e₁'.symm y) μ) x *
                pderivE4 β (fun y => e₂' (e₁'.symm y) ν) x) :
    let M' := GluedManifold4.{u} hR hΛ S Q
    let ι_M := gluingInl4.{u} hR hΛ S Q
    let htopo := gluedManifold4_topology_props hR hΛ S hQ_open hQ_pre h0_Q hQ_sub_P hsl_Q_old
    let pushM := pushChartOpenEmb4 htopo.2.2.1 (Φ 0)
    let e_Q := syncPatchChart4 hQ_open h0_Q htopo.2.2.2.1 L_or
    ∃ timeVec' : OpenPartialHomeomorph M' SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ,
      (∀ e' ∈ atlas'.charts, ∀ μ : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => timeVec' e' x μ) e'.target) ∧
      (∀ e' ∈ atlas'.charts, ∀ x ∈ e'.target,
        dotProduct (timeVec' e' x) ((gChart' e' x).mulVec (timeVec' e' x)) < 0) ∧
      (∀ e₁' ∈ atlas'.charts, ∀ e₂' ∈ atlas'.charts,
        ∀ x ∈ e₁'.symm ⁻¹' e₂'.source ∩ e₁'.target, ∀ μ : Fin 4,
          timeVec' e₂' (e₂' (e₁'.symm x)) μ =
            ∑ α : Fin 4, pderivE4 α (fun y => e₂' (e₁'.symm y) μ) x * timeVec' e₁' x α) ∧
      (∀ e ∈ dev.atlas.charts, ∀ e' ∈ atlas'.charts,
        ∀ x ∈ e.symm ⁻¹' (ι_M ⁻¹' e'.source) ∩ e.target,
          dotProduct
            (fun μ => ∑ α : Fin 4, pderivE4 α (fun y => e' (ι_M (e.symm y)) μ) x * dev.timeVec e x α)
            ((gChart' e' (e' (ι_M (e.symm x)))).mulVec
              (timeVec' e' (e' (ι_M (e.symm x))))) < 0) ∧
      (∀ y ∈ e_Q.target,
        dotProduct (fun μ => (basisE4 0) μ) ((gChart' e_Q y).mulVec (timeVec' e_Q y)) < 0 ∧
        dotProduct (fun μ => (basisE4 0) μ) ((gChart' e_Q y).mulVec (fun μ => (basisE4 0) μ)) = -1) ∧
      (∀ e ∈ dev.atlas.charts, ∀ x ∈ e.target,
        dotProduct (dev.timeVec e x) ((dev.gChart e x).mulVec (timeVec' (pushM e) x)) < 0) := by
  classical
  have hmax := (syncPastLocalIsometry4_max hR hΛ S).1
  let M' := GluedManifold4.{u} hR hΛ S Q
  let ι_M := gluingInl4.{u} hR hΛ S Q
  let ι_Q := gluingInr4.{u} hR hΛ S Q
  let htopo := gluedManifold4_topology_props hR hΛ S hQ_open hQ_pre h0_Q hQ_sub_P hsl_Q_old
  have hglue_eq := htopo.1
  have hcross_iff := htopo.2.1
  have hInl_emb := htopo.2.2.1
  have hInr_emb := htopo.2.2.2.1
  let pushM := pushChartOpenEmb4 hInl_emb (Φ 0)
  let e_Q := syncPatchChart4 hQ_open h0_Q hInr_emb L_or
  obtain ⟨heQ_src, heQ_tgt, heQ_apply, heQ_symm⟩ :=
    syncPatchChart4_props hQ_open h0_Q hInr_emb L_or
  have hpush_props : ∀ e : OpenPartialHomeomorph M SpacetimePt4,
      (pushM e).source = ι_M '' e.source ∧
      (pushM e).target = e.target ∧
      (∀ m : M, pushM e (ι_M m) = e m) ∧
      (∀ y : SpacetimePt4, (pushM e).symm y = ι_M (e.symm y)) :=
    fun e => pushChartOpenEmb4_props hInl_emb (Φ 0) e
  have heQ_in_atlas : e_Q ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inr rfl
  -- Step 1: Build `χ_Q` on `Ω_good := ((frontier Q) \ maxSyncDomain4 S)ᶜ` separating `Q \ maxSyncDomain4 S` and `(frontier Q) ∩ maxSyncDomain4 S`:
  let U_max := maxSyncDomain4 S
  let B_bad : Set SpacetimePt4 := (frontier Q) \ U_max
  have hBbad_closed : IsClosed B_bad := isClosed_frontier.sdiff hmax.hU_open
  let Ω_good : Set SpacetimePt4 := B_badᶜ
  have hΩ_open : IsOpen Ω_good := hBbad_closed.isOpen_compl
  have hQ_sub_Ω : Q ⊆ Ω_good := by
    intro z hz hbad
    have hfr := hbad.1
    rw [frontier, hQ_open.interior_eq] at hfr
    exact hfr.2 hz
  let F₁_cl : Set SpacetimePt4 := (closure Q) \ U_max
  let F₂_cl : Set SpacetimePt4 := frontier Q
  have hF₁_closed : IsClosed F₁_cl := isClosed_closure.sdiff hmax.hU_open
  have hF₂_closed : IsClosed F₂_cl := isClosed_frontier
  have hF_disj : (F₁_cl ∩ Ω_good) ∩ (F₂_cl ∩ Ω_good) = ∅ := by
    ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro ⟨h1, hΩ⟩ h2 _
    exact hΩ ⟨h2, h1.2⟩
  obtain ⟨W₁, W₂, χ_Q, hW₁_open, _, hF₁_sub_W₁, hW₂_open, _, hF₂_sub_W₂,
    hχQ_cd, hχQ_01, hχQ_one, hχQ_zero⟩ :=
    exists_smooth_separation_on_open_euclidean hΩ_open hF₁_closed hF₂_closed hF_disj
  have hQ_diff_sub_W₁ : Q \ U_max ⊆ W₁ := fun z ⟨hzQ, hz_not⟩ =>
    hF₁_sub_W₁ ⟨⟨subset_closure hzQ, hz_not⟩, hQ_sub_Ω hzQ⟩
  have hfr_inter_sub_W₂ : (frontier Q) ∩ U_max ⊆ W₂ := fun z ⟨hz_fr, hz_max⟩ =>
    hF₂_sub_W₂ ⟨hz_fr, fun hbad => hbad.2 hz_max⟩
  -- Key closedness in `M`: `F_supp_M := maxSyncMap4 S '' (Q ∩ U_max ∩ ((closure Q) \ W₂))` is closed in `M`!
  let K_supp_Q : Set SpacetimePt4 := (closure Q) \ W₂
  have hKsupp_cpt : IsCompact K_supp_Q := hclQ_cpt.diff hW₂_open
  let F_supp_M : Set M := maxSyncMap4 S '' ((Q ∩ U_max) ∩ K_supp_Q)
  have hFsupp_closed : IsClosed F_supp_M := by
    -- Sequential closedness in first-countable `[SecondCountableTopology M]`:
    rw [← isSeqClosed_iff_isClosed]
    intro m_seq m₀ hm_mem hm_tend
    have hex_z : ∀ n : ℕ, ∃ z : SpacetimePt4,
        (z ∈ (Q ∩ U_max) ∩ K_supp_Q) ∧ maxSyncMap4 S z = m_seq n := hm_mem
    choose z_seq hz_seq hmap_seq using hex_z
    obtain ⟨q, hq_K, φ_sub, hφ_mono, hz_sub_tend⟩ :=
      hKsupp_cpt.tendsto_subseq (fun n => (hz_seq n).2)
    have hq_P : q ∈ S.P := hclQ_sub_P hq_K.1
    have hψ_sub_tend : Tendsto (fun k => maxSyncMap4 S (z_seq (φ_sub k))) atTop (nhds m₀) := by
      have heq : (fun k => maxSyncMap4 S (z_seq (φ_sub k))) = m_seq ∘ φ_sub := by
        funext k; exact hmap_seq (φ_sub k)
      rw [heq]; exact hm_tend.comp hφ_mono.tendsto_atTop
    have hq_max : q ∈ U_max := by
      by_contra hq_not
      exact no_paired_boundary_limit_on_U_max hR hΛ S hq_P hq_not
        (fun k => (hz_seq (φ_sub k)).1.2) hz_sub_tend hψ_sub_tend
    have hq_in_Q : q ∈ Q := by
      by_contra hq_notQ
      have hq_fr : q ∈ frontier Q := by
        rw [frontier, hQ_open.interior_eq]; exact ⟨hq_K.1, hq_notQ⟩
      exact hq_K.2 (hfr_inter_sub_W₂ ⟨hq_fr, hq_max⟩)
    have hψ_cont_q : Tendsto (fun k => maxSyncMap4 S (z_seq (φ_sub k))) atTop (nhds (maxSyncMap4 S q)) :=
      (hmax.continuousAt_and_any_chart hq_max).1.tendsto.comp hz_sub_tend
    have hm₀_eq : m₀ = maxSyncMap4 S q := tendsto_nhds_unique hψ_sub_tend hψ_cont_q
    rw [hm₀_eq]
    exact ⟨q, ⟨⟨hq_in_Q, hq_max⟩, hq_K⟩, rfl⟩
  let U_M_zero : Set M := F_supp_Mᶜ
  have hUMzero_open : IsOpen U_M_zero := hFsupp_closed.isOpen_compl
  let U_M_ov : Set M := maxSyncMap4 S '' (Q ∩ U_max)
  have hUMov_open : IsOpen U_M_ov :=
    hmax.isOpenMap_on Set.inter_subset_right (hQ_open.inter hmax.hU_open)
  -- Step 2: Define global scalar `χ_M' : M' → ℝ` and chart vector components `V_M_in`, `V_Q_in`, `timeVec'`:
  let χ_M' : M' → ℝ := fun x =>
    if hx : x ∈ Set.range ι_Q then χ_Q (Classical.choose hx).1 else 0
  have hχ_on_Q : ∀ z : ↥Q, χ_M' (ι_Q z) = χ_Q z.1 := fun z => by
    have hr : ι_Q z ∈ Set.range ι_Q := ⟨z, rfl⟩
    dsimp only [χ_M']; simp only [hr, ↓reduceDIte]; rw [hInr_emb.injective (Classical.choose_spec hr)]
  have hχ_01 : ∀ x : M', 0 ≤ χ_M' x ∧ χ_M' x ≤ 1 := fun x => by
    by_cases hx : x ∈ Set.range ι_Q
    · rcases hx with ⟨z, rfl⟩; rw [hχ_on_Q z]; exact hχQ_01 z.1
    · dsimp only [χ_M']; simp only [hx, ↓reduceDIte]; exact ⟨le_rfl, zero_le_one⟩
  have hχ_one_not_M : ∀ x : M', x ∉ Set.range ι_M → χ_M' x = 1 := fun x hx => by
    have hcov : (∃ m : M, x = ι_M m) ∨ (∃ z : ↥Q, x = ι_Q z) :=
      Quotient.inductionOn' x fun r =>
        match r with
        | Sum.inl m => Or.inl ⟨m, rfl⟩
        | Sum.inr u => Or.inr ⟨u.down, rfl⟩
    rcases hcov with ⟨m, rfl⟩ | ⟨z, rfl⟩
    · exact (hx ⟨m, rfl⟩).elim
    · rw [hχ_on_Q z]
      have hz_not : z.1 ∉ U_max := fun hz_m => hx ⟨maxSyncMap4 S z.1, (hglue_eq z hz_m).symm⟩
      exact hχQ_one z.1 (hQ_diff_sub_W₁ ⟨z.2, hz_not⟩)
  have hχ_zero_UMzero : ∀ m ∈ U_M_zero, χ_M' (ι_M m) = 0 := by
    intro m hm_zero
    by_cases hx : ι_M m ∈ Set.range ι_Q
    · rcases hx with ⟨z, hzm⟩
      rw [← hzm, hχ_on_Q z]
      obtain ⟨hz_max, rfl⟩ := (hcross_iff m z).mp hzm.symm
      by_cases hz_W₂ : z.1 ∈ W₂
      · exact hχQ_zero z.1 hz_W₂
      · exfalso; exact hm_zero ⟨z.1, ⟨⟨z.2, hz_max⟩, ⟨subset_closure z.2, hz_W₂⟩⟩, rfl⟩
    · dsimp only [χ_M']; simp only [hx, ↓reduceDIte]
  -- Pointwise chart pushforward of `dev.timeVec` and `e_Q`-coordinate `basisE4 0`:
  let V_M_in : OpenPartialHomeomorph M' SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ := fun e' y =>
    if hx : e'.symm y ∈ Set.range ι_M then
      let m := Classical.choose hx
      let e_m := Classical.choose (dev.atlas.covers m)
      (jacMatrix4 (e' ∘ (pushM e_m).symm) (e_m m)).mulVec (dev.timeVec e_m (e_m m))
    else 0
  let V_Q_in : OpenPartialHomeomorph M' SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ := fun e' y =>
    (jacMatrix4 (e' ∘ e_Q.symm) (e_Q (e'.symm y))).mulVec (fun μ => (basisE4 0) μ)
  let timeVec' : OpenPartialHomeomorph M' SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ := fun e' y μ =>
    (1 - χ_M' (e'.symm y)) * V_M_in e' y μ + χ_M' (e'.symm y) * V_Q_in e' y μ
  -- Independence of `V_M_in e' y` from the covering chart `e_m` on `M`!
  have hVM_chart_eq : ∀ (e' : OpenPartialHomeomorph M' SpacetimePt4) (_he' : e' ∈ atlas'.charts)
      (y : SpacetimePt4) (_hy : y ∈ e'.target) (e₀ : OpenPartialHomeomorph M SpacetimePt4)
      (_he₀ : e₀ ∈ dev.atlas.charts) (m : M) (_hm : m ∈ e₀.source) (_hxm : e'.symm y = ι_M m),
      V_M_in e' y = (jacMatrix4 (e' ∘ (pushM e₀).symm) (e₀ m)).mulVec (dev.timeVec e₀ (e₀ m)) := by
    intro e' he' y hy e₀ he₀ m hm hxm
    have hx_range : e'.symm y ∈ Set.range ι_M := ⟨m, hxm.symm⟩
    dsimp only [V_M_in]; simp only [hx_range, ↓reduceDIte]
    let m_c := Classical.choose hx_range
    have hm_eq : m_c = m := hInl_emb.injective ((Classical.choose_spec hx_range).trans hxm)
    let e_c := Classical.choose (dev.atlas.covers m_c)
    obtain ⟨he_c, hm_ec⟩ := Classical.choose_spec (dev.atlas.covers m_c)
    have hm_ec' : m ∈ e_c.source := hm_eq ▸ hm_ec
    -- Relate `e_c` and `e₀` via `dev.transform_timeVec e₀ he₀ e_c he_c (e₀ m)` + `jacMatrix4_comp`!
    have hx_e' : ι_M m ∈ e'.source := hxm ▸ e'.map_target hy
    have hy₀_dom : e₀ m ∈ (pushM e₀).symm ⁻¹' e'.source ∩ (pushM e₀).target := by
      refine ⟨?_, by rw [(hpush_props e₀).2.1]; exact e₀.map_source hm⟩
      rw [mem_preimage, (hpush_props e₀).2.2.2, e₀.left_inv hm]; exact hx_e'
    have hyc_dom : e_c m ∈ (pushM e_c).symm ⁻¹' e'.source ∩ (pushM e_c).target := by
      refine ⟨?_, by rw [(hpush_props e_c).2.1]; exact e_c.map_source hm_ec'⟩
      rw [mem_preimage, (hpush_props e_c).2.2.2, e_c.left_inv hm_ec']; exact hx_e'
    have hpush_e₀ : pushM e₀ ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e₀, he₀, rfl⟩
    have hpush_ec : pushM e_c ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e_c, he_c, rfl⟩
    have hdom_ec_open : IsOpen ((pushM e_c).symm ⁻¹' e'.source ∩ (pushM e_c).target) := by
      rw [Set.inter_comm]
      exact (pushM e_c).continuousOn_symm.isOpen_inter_preimage (pushM e_c).open_target e'.open_source
    have hdiff_ec : DifferentiableAt ℝ (e' ∘ (pushM e_c).symm) (e_c m) :=
      ((atlas'.contDiff_transition (pushM e_c) hpush_ec e' he').contDiffAt
        (hdom_ec_open.mem_nhds hyc_dom)).differentiableAt (by simp)
    have htr_0c_dom : e₀ m ∈ e₀.symm ⁻¹' e_c.source ∩ e₀.target :=
      ⟨by rw [mem_preimage, e₀.left_inv hm]; exact hm_ec', e₀.map_source hm⟩
    have htr_0c_open : IsOpen (e₀.symm ⁻¹' e_c.source ∩ e₀.target) := by
      rw [Set.inter_comm]
      exact e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target e_c.open_source
    have hdiff_0c : DifferentiableAt ℝ (e_c ∘ e₀.symm) (e₀ m) :=
      ((dev.atlas.contDiff_transition e₀ he₀ e_c he_c).contDiffAt
        (htr_0c_open.mem_nhds htr_0c_dom)).differentiableAt (by simp)
    have hev_comp : (e' ∘ (pushM e₀).symm) =ᶠ[nhds (e₀ m)]
        ((e' ∘ (pushM e_c).symm) ∘ (e_c ∘ e₀.symm)) := by
      filter_upwards [htr_0c_open.mem_nhds htr_0c_dom] with w hw
      dsimp only [Function.comp_apply]
      rw [(hpush_props e_c).2.2.2, e_c.left_inv hw.1, (hpush_props e₀).2.2.2]
    have hJ_eq : jacMatrix4 (e' ∘ (pushM e₀).symm) (e₀ m) =
        jacMatrix4 (e' ∘ (pushM e_c).symm) (e_c m) * jacMatrix4 (e_c ∘ e₀.symm) (e₀ m) := by
      have h1 : jacMatrix4 (e' ∘ (pushM e₀).symm) (e₀ m) =
          jacMatrix4 ((e' ∘ (pushM e_c).symm) ∘ (e_c ∘ e₀.symm)) (e₀ m) := by
        ext μ α
        exact pderivE4_eq_of_eventuallyEq α
          (hev_comp.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) μ)
      have hec_val : (e_c ∘ e₀.symm) (e₀ m) = e_c m := by
        dsimp only [Function.comp_apply]; rw [e₀.left_inv hm]
      have hdiff_ec' : DifferentiableAt ℝ (e' ∘ (pushM e_c).symm) ((e_c ∘ e₀.symm) (e₀ m)) := by
        rw [hec_val]; exact hdiff_ec
      rw [h1, jacMatrix4_comp (ψ₂ := e' ∘ (pushM e_c).symm) (ψ₁ := e_c ∘ e₀.symm) hdiff_ec' hdiff_0c, hec_val]
    have htv_eq : dev.timeVec e_c (e_c m) =
        (jacMatrix4 (e_c ∘ e₀.symm) (e₀ m)).mulVec (dev.timeVec e₀ (e₀ m)) := by
      ext μ
      have htr := dev.transform_timeVec e₀ he₀ e_c he_c (e₀ m) htr_0c_dom μ
      rw [e₀.left_inv hm] at htr
      rw [htr]; rfl
    change (jacMatrix4 (e' ∘ (pushM e_c).symm) (e_c m_c)).mulVec (dev.timeVec e_c (e_c m_c)) = _
    rw [hm_eq, hJ_eq, ← Matrix.mulVec_mulVec, ← htv_eq]
  -- Evaluate `V_M_in (pushM e) y = dev.timeVec e y` and `V_Q_in e_Q y = basisE4 0`:
  have hVM_pushM : ∀ e ∈ dev.atlas.charts, ∀ y ∈ e.target,
      V_M_in (pushM e) y = dev.timeVec e y := by
    intro e he y hy
    have he_in : pushM e ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e, he, rfl⟩
    have hy_t : y ∈ (pushM e).target := by rwa [(hpush_props e).2.1]
    rw [hVM_chart_eq (pushM e) he_in y hy_t e he (e.symm y) (e.map_target hy) ((hpush_props e).2.2.2 y)]
    have hid_ev : ((pushM e) ∘ (pushM e).symm) =ᶠ[nhds y] id := by
      filter_upwards [(pushM e).open_target.mem_nhds hy_t] with w hw using (pushM e).right_inv hw
    have hJ_id : jacMatrix4 ((pushM e) ∘ (pushM e).symm) (e (e.symm y)) = 1 := by
      rw [e.right_inv hy]
      ext μ α
      have hev_μ : (fun q => ((pushM e) ∘ (pushM e).symm) q μ) =ᶠ[nhds y] (fun q : SpacetimePt4 => q μ) :=
        hid_ev.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) μ
      have h1 : jacMatrix4 ((pushM e) ∘ (pushM e).symm) y μ α =
          pderivE4 α (fun q => ((pushM e) ∘ (pushM e).symm) q μ) y := rfl
      rw [h1, pderivE4_eq_of_eventuallyEq α hev_μ, pderivE4_coord_self, Matrix.one_apply]
    rw [hJ_id, e.right_inv hy, Matrix.one_mulVec]
  have hVQ_eQ : ∀ y ∈ e_Q.target, V_Q_in e_Q y = fun μ => (basisE4 0) μ := by
    intro y hy
    dsimp only [V_Q_in]
    rw [e_Q.right_inv hy]
    have hid_ev : (e_Q ∘ e_Q.symm) =ᶠ[nhds y] id := by
      filter_upwards [e_Q.open_target.mem_nhds hy] with w hw using e_Q.right_inv hw
    have hJ_id : jacMatrix4 (e_Q ∘ e_Q.symm) y = 1 := by
      ext μ α
      have hev_μ : (fun q => (e_Q ∘ e_Q.symm) q μ) =ᶠ[nhds y] (fun q : SpacetimePt4 => q μ) :=
        hid_ev.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) μ
      have h1 : jacMatrix4 (e_Q ∘ e_Q.symm) y μ α =
          pderivE4 α (fun q => (e_Q ∘ e_Q.symm) q μ) y := rfl
      rw [h1, pderivE4_eq_of_eventuallyEq α hev_μ, pderivE4_coord_self, Matrix.one_apply]
    rw [hJ_id, Matrix.one_mulVec]
  -- Step 3: Contravariant transformation law `transform_timeVec'` across ALL `(e₁', e₂') ∈ atlas'.charts`:
  have htransform_tv' : ∀ e₁' ∈ atlas'.charts, ∀ e₂' ∈ atlas'.charts,
      ∀ x ∈ e₁'.symm ⁻¹' e₂'.source ∩ e₁'.target, ∀ μ : Fin 4,
        timeVec' e₂' (e₂' (e₁'.symm x)) μ =
          ∑ α : Fin 4, pderivE4 α (fun y => e₂' (e₁'.symm y) μ) x * timeVec' e₁' x α := by
    intro e₁' he₁' e₂' he₂' x hx μ
    let x_pt := e₁'.symm x
    let y₂ := e₂' x_pt
    have hy₂_t : y₂ ∈ e₂'.target := e₂'.map_source hx.1
    have hsymm_y₂ : e₂'.symm y₂ = x_pt := e₂'.left_inv hx.1
    have hdom₁₂_open : IsOpen (e₁'.symm ⁻¹' e₂'.source ∩ e₁'.target) := by
      rw [Set.inter_comm]
      exact e₁'.continuousOn_symm.isOpen_inter_preimage e₁'.open_target e₂'.open_source
    have hdiff₁₂ : DifferentiableAt ℝ (e₂' ∘ e₁'.symm) x :=
      ((atlas'.contDiff_transition e₁' he₁' e₂' he₂').contDiffAt
        (hdom₁₂_open.mem_nhds hx)).differentiableAt (by simp)
    -- Show `(1 - χ_M' x_pt) • V_M_in` and `χ_M' x_pt • V_Q_in` each transform by `jacMatrix4 (e₂' ∘ e₁'.symm) x`!
    have hpart_M : (1 - χ_M' x_pt) * V_M_in e₂' y₂ μ =
        (1 - χ_M' x_pt) * ((jacMatrix4 (e₂' ∘ e₁'.symm) x).mulVec (V_M_in e₁' x)) μ := by
      by_cases hxM : x_pt ∈ Set.range ι_M
      · rcases hxM with ⟨m, hm_eq⟩
        obtain ⟨e₀, he₀, hm_e₀⟩ := dev.atlas.covers m
        have hpush₀ : pushM e₀ ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e₀, he₀, rfl⟩
        rw [hVM_chart_eq e₁' he₁' x hx.2 e₀ he₀ m hm_e₀ hm_eq.symm,
            hVM_chart_eq e₂' he₂' y₂ hy₂_t e₀ he₀ m hm_e₀ (hsymm_y₂.trans hm_eq.symm)]
        have h01_dom : e₀ m ∈ (pushM e₀).symm ⁻¹' e₁'.source ∩ (pushM e₀).target := by
          refine ⟨?_, by rw [(hpush_props e₀).2.1]; exact e₀.map_source hm_e₀⟩
          rw [mem_preimage, (hpush_props e₀).2.2.2, e₀.left_inv hm_e₀, hm_eq]
          exact e₁'.map_target hx.2
        have hdom01_open : IsOpen ((pushM e₀).symm ⁻¹' e₁'.source ∩ (pushM e₀).target) := by
          rw [Set.inter_comm]
          exact (pushM e₀).continuousOn_symm.isOpen_inter_preimage (pushM e₀).open_target e₁'.open_source
        have hdiff01 : DifferentiableAt ℝ (e₁' ∘ (pushM e₀).symm) (e₀ m) :=
          ((atlas'.contDiff_transition (pushM e₀) hpush₀ e₁' he₁').contDiffAt
            (hdom01_open.mem_nhds h01_dom)).differentiableAt (by simp)
        have hval01 : (e₁' ∘ (pushM e₀).symm) (e₀ m) = x := by
          dsimp only [Function.comp_apply]
          rw [(hpush_props e₀).2.2.2, e₀.left_inv hm_e₀, hm_eq]
          exact e₁'.right_inv hx.2
        have hV_nhds : ((pushM e₀).symm ⁻¹' e₁'.source ∩ (pushM e₀).target) ∩
            (e₁' ∘ (pushM e₀).symm) ⁻¹' (e₁'.symm ⁻¹' e₂'.source ∩ e₁'.target) ∈ nhds (e₀ m) :=
          Filter.inter_mem (hdom01_open.mem_nhds h01_dom)
            (hdiff01.continuousAt.eventually (hdom₁₂_open.mem_nhds (by rwa [hval01])))
        have hev_c : (e₂' ∘ (pushM e₀).symm) =ᶠ[nhds (e₀ m)]
            ((e₂' ∘ e₁'.symm) ∘ (e₁' ∘ (pushM e₀).symm)) := by
          filter_upwards [hV_nhds] with w ⟨hw1, _⟩
          dsimp only [Function.comp_apply]; rw [e₁'.left_inv hw1.1]
        have hdiff₁₂' : DifferentiableAt ℝ (e₂' ∘ e₁'.symm) ((e₁' ∘ (pushM e₀).symm) (e₀ m)) := by
          rw [hval01]; exact hdiff₁₂
        have hJ_c : jacMatrix4 (e₂' ∘ (pushM e₀).symm) (e₀ m) =
            jacMatrix4 (e₂' ∘ e₁'.symm) x * jacMatrix4 (e₁' ∘ (pushM e₀).symm) (e₀ m) := by
          have h1 : jacMatrix4 (e₂' ∘ (pushM e₀).symm) (e₀ m) =
              jacMatrix4 ((e₂' ∘ e₁'.symm) ∘ (e₁' ∘ (pushM e₀).symm)) (e₀ m) := by
            ext ν α
            exact pderivE4_eq_of_eventuallyEq α
              (hev_c.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) ν)
          rw [h1, jacMatrix4_comp (ψ₂ := e₂' ∘ e₁'.symm) (ψ₁ := e₁' ∘ (pushM e₀).symm) hdiff₁₂' hdiff01, hval01]
        rw [hJ_c, ← Matrix.mulVec_mulVec]
      · have hχ1 : χ_M' x_pt = 1 := hχ_one_not_M x_pt hxM
        rw [hχ1, sub_self, zero_mul, zero_mul]
    have hpart_Q : χ_M' x_pt * V_Q_in e₂' y₂ μ =
        χ_M' x_pt * ((jacMatrix4 (e₂' ∘ e₁'.symm) x).mulVec (V_Q_in e₁' x)) μ := by
      by_cases hxQ : x_pt ∈ Set.range ι_Q
      · have hx_eQ : x_pt ∈ e_Q.source := by rwa [heQ_src]
        let yQ := e_Q x_pt
        have hyQ_dom : yQ ∈ e_Q.symm ⁻¹' e₁'.source ∩ e_Q.target :=
          ⟨by dsimp only [yQ]; rw [mem_preimage, e_Q.left_inv hx_eQ]; exact e₁'.map_target hx.2,
           e_Q.map_source hx_eQ⟩
        have hdomQ1_open : IsOpen (e_Q.symm ⁻¹' e₁'.source ∩ e_Q.target) := by
          rw [Set.inter_comm]
          exact e_Q.continuousOn_symm.isOpen_inter_preimage e_Q.open_target e₁'.open_source
        have hdiffQ1 : DifferentiableAt ℝ (e₁' ∘ e_Q.symm) yQ :=
          ((atlas'.contDiff_transition e_Q heQ_in_atlas e₁' he₁').contDiffAt
            (hdomQ1_open.mem_nhds hyQ_dom)).differentiableAt (by simp)
        have hvalQ1 : (e₁' ∘ e_Q.symm) yQ = x := by
          dsimp only [yQ, Function.comp_apply]
          rw [e_Q.left_inv hx_eQ]; exact e₁'.right_inv hx.2
        have hV_nhds : (e_Q.symm ⁻¹' e₁'.source ∩ e_Q.target) ∩
            (e₁' ∘ e_Q.symm) ⁻¹' (e₁'.symm ⁻¹' e₂'.source ∩ e₁'.target) ∈ nhds yQ :=
          Filter.inter_mem (hdomQ1_open.mem_nhds hyQ_dom)
            (hdiffQ1.continuousAt.eventually (hdom₁₂_open.mem_nhds (by rwa [hvalQ1])))
        have hev_c : (e₂' ∘ e_Q.symm) =ᶠ[nhds yQ] ((e₂' ∘ e₁'.symm) ∘ (e₁' ∘ e_Q.symm)) := by
          filter_upwards [hV_nhds] with w ⟨hw1, _⟩
          dsimp only [Function.comp_apply]; rw [e₁'.left_inv hw1.1]
        have hdiff₁₂' : DifferentiableAt ℝ (e₂' ∘ e₁'.symm) ((e₁' ∘ e_Q.symm) yQ) := by
          rw [hvalQ1]; exact hdiff₁₂
        have hJ_c : jacMatrix4 (e₂' ∘ e_Q.symm) yQ =
            jacMatrix4 (e₂' ∘ e₁'.symm) x * jacMatrix4 (e₁' ∘ e_Q.symm) yQ := by
          have h1 : jacMatrix4 (e₂' ∘ e_Q.symm) yQ =
              jacMatrix4 ((e₂' ∘ e₁'.symm) ∘ (e₁' ∘ e_Q.symm)) yQ := by
            ext ν α
            exact pderivE4_eq_of_eventuallyEq α
              (hev_c.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) ν)
          rw [h1, jacMatrix4_comp (ψ₂ := e₂' ∘ e₁'.symm) (ψ₁ := e₁' ∘ e_Q.symm) hdiff₁₂' hdiffQ1, hvalQ1]
        dsimp only [V_Q_in]
        rw [hsymm_y₂, show e_Q x_pt = yQ from rfl, hJ_c, ← Matrix.mulVec_mulVec]
      · have hχ0 : χ_M' x_pt = 0 := by dsimp only [χ_M']; simp only [hxQ, ↓reduceDIte]
        rw [hχ0, zero_mul, zero_mul]
    dsimp only [timeVec']
    rw [hsymm_y₂]
    change (1 - χ_M' x_pt) * V_M_in e₂' y₂ μ + χ_M' x_pt * V_Q_in e₂' y₂ μ = _
    rw [hpart_M, hpart_Q]
    dsimp only [Matrix.mulVec, dotProduct]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    change _ = pderivE4 α (fun y => e₂' (e₁'.symm y) μ) x *
      ((1 - χ_M' x_pt) * V_M_in e₁' x α + χ_M' x_pt * V_Q_in e₁' x α)
    have hp : jacMatrix4 (e₂' ∘ e₁'.symm) x μ α = pderivE4 α (fun y => e₂' (e₁'.symm y) μ) x := rfl
    rw [hp]; ring
  -- Step 4: Smoothness `smooth_timeVec'` in every chart `e' ∈ atlas'.charts`:
  have hsmooth_tv' : ∀ e' ∈ atlas'.charts, ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => timeVec' e' x μ) e'.target := by
    intro e' he' μ
    have he'_cases := he'; rw [hatlas'_eq] at he'_cases
    rcases he'_cases with ⟨e, he, rfl⟩ | rfl
    · -- Chart `pushM e`:
      rw [(hpush_props e).2.1]
      intro y₀ hy₀
      have h1_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => dev.timeVec e y μ) y₀ :=
        (dev.smooth_timeVec e he μ).contDiffAt (e.open_target.mem_nhds hy₀)
      -- Show `y ↦ χ_M' ((pushM e).symm y)` and `y ↦ χ_M' ((pushM e).symm y) * V_Q_in (pushM e) y μ` are `C^∞` at `y₀`!
      let m₀ := e.symm y₀
      by_cases hm₀_ov : m₀ ∈ U_M_ov
      · -- `y₀ ∈ (pushM e).symm ⁻¹' e_Q.source ∩ (pushM e).target`!
        rcases hm₀_ov with ⟨w₀, ⟨hw₀_Q, hw₀_max⟩, hm₀_eq⟩
        have hy₀_DMQ : y₀ ∈ (pushM e).symm ⁻¹' e_Q.source ∩ (pushM e).target := by
          refine ⟨?_, by rwa [(hpush_props e).2.1]⟩
          rw [mem_preimage, (hpush_props e).2.2.2, heQ_src]
          exact ⟨⟨w₀, hw₀_Q⟩, (hglue_eq ⟨w₀, hw₀_Q⟩ hw₀_max).trans (congrArg ι_M hm₀_eq)⟩
        have hDMQ_open : IsOpen ((pushM e).symm ⁻¹' e_Q.source ∩ (pushM e).target) := by
          rw [Set.inter_comm]
          exact (pushM e).continuousOn_symm.isOpen_inter_preimage (pushM e).open_target e_Q.open_source
        have he_in : pushM e ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e, he, rfl⟩
        have htr_MQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (e_Q ∘ (pushM e).symm)
            ((pushM e).symm ⁻¹' e_Q.source ∩ (pushM e).target) :=
          atlas'.contDiff_transition (pushM e) he_in e_Q heQ_in_atlas
        have htr_QM_cd : ContDiffOn ℝ (⊤ : ℕ∞) ((pushM e) ∘ e_Q.symm)
            (e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target) :=
          atlas'.contDiff_transition e_Q heQ_in_atlas (pushM e) he_in
        have hDQM_open : IsOpen (e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target) := by
          rw [Set.inter_comm]
          exact e_Q.continuousOn_symm.isOpen_inter_preimage e_Q.open_target (pushM e).open_source
        let yQ₀ := (e_Q ∘ (pushM e).symm) y₀
        have hyQ₀_DQM : yQ₀ ∈ e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target :=
          ⟨by dsimp only [yQ₀, Function.comp_apply]; rw [mem_preimage, e_Q.left_inv hy₀_DMQ.1]; exact (pushM e).map_target hy₀_DMQ.2,
           e_Q.map_source hy₀_DMQ.1⟩
        -- `χ_M' ∘ (pushM e).symm =ᶠ[nhds y₀] χ_Q ∘ L_or.symm ∘ (e_Q ∘ (pushM e).symm)`:
        have hχ_ev : (fun y => χ_M' ((pushM e).symm y)) =ᶠ[nhds y₀]
            (fun y => χ_Q (L_or.symm ((e_Q ∘ (pushM e).symm) y))) := by
          filter_upwards [hDMQ_open.mem_nhds hy₀_DMQ] with y hy
          have hxr : (pushM e).symm y ∈ Set.range ι_Q := by rw [← heQ_src]; exact hy.1
          rcases hxr with ⟨z, hz_eq⟩
          dsimp only [Function.comp_apply]
          rw [← hz_eq, hχ_on_Q z, heQ_apply z, L_or.symm_apply_apply]
        have hyQ₀_Ω : L_or.symm yQ₀ ∈ Ω_good := by
          have ht := hyQ₀_DQM.2; rw [heQ_tgt] at ht
          rcases ht with ⟨zw, hzw_Q, hzw_eq⟩
          rw [← hzw_eq, L_or.symm_apply_apply]; exact hQ_sub_Ω hzw_Q
        have hχ_cd_y₀ : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => χ_M' ((pushM e).symm y)) y₀ := by
          have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) χ_Q (L_or.symm yQ₀) :=
            hχQ_cd.contDiffAt (hΩ_open.mem_nhds hyQ₀_Ω)
          have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => L_or.symm ((e_Q ∘ (pushM e).symm) y)) y₀ :=
            L_or.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y₀
              (htr_MQ_cd.contDiffAt (hDMQ_open.mem_nhds hy₀_DMQ))
          exact (hc1.comp y₀ hc2).congr_of_eventuallyEq hχ_ev
        -- `V_Q_in (pushM e) y μ = pderivE4 0 (fun w => ((pushM e) ∘ e_Q.symm) w μ) ((e_Q ∘ (pushM e).symm) y)`:
        have hVQ_cd_y₀ : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => V_Q_in (pushM e) y μ) y₀ := by
          have hVQ_eq : ∀ y, V_Q_in (pushM e) y μ =
              pderivE4 0 (fun w => ((pushM e) ∘ e_Q.symm) w μ) ((e_Q ∘ (pushM e).symm) y) := by
            intro y
            dsimp only [V_Q_in, Matrix.mulVec, dotProduct, Function.comp_apply]
            simp_rw [basisE4_apply]
            rw [Fin.sum_univ_four]; simp [jacMatrix4]
          simp_rw [hVQ_eq]
          have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞)
              (pderivE4 0 (fun w => ((pushM e) ∘ e_Q.symm) w μ))
              (e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target) :=
            contDiffOn_infty.mpr fun m =>
              contDiffOn_pderivE4 hDQM_open (n := m)
                (((coordCLM4 μ).contDiff.comp_contDiffOn htr_QM_cd).of_le (by simp)) 0
          exact (hp_cd.contDiffAt (hDQM_open.mem_nhds hyQ₀_DQM)).comp y₀
            (htr_MQ_cd.contDiffAt (hDMQ_open.mem_nhds hy₀_DMQ))
        have htv_ev : (fun y => timeVec' (pushM e) y μ) =ᶠ[nhds y₀]
            (fun y => (1 - χ_M' ((pushM e).symm y)) * dev.timeVec e y μ +
              χ_M' ((pushM e).symm y) * V_Q_in (pushM e) y μ) := by
          filter_upwards [e.open_target.mem_nhds hy₀] with y hy
          dsimp only [timeVec']; rw [hVM_pushM e he y hy]
        exact (((contDiffAt_const.sub hχ_cd_y₀).mul h1_cd).add
          (hχ_cd_y₀.mul hVQ_cd_y₀)).congr_of_eventuallyEq htv_ev |>.contDiffWithinAt
      · -- `m₀ ∉ U_M_ov`, hence `m₀ ∈ U_M_zero` (open in `M`!), where `χ_M' (ι_M m) = 0`!
        have hm₀_zero : m₀ ∈ U_M_zero := fun hsupp => by
          rcases hsupp with ⟨w, ⟨hw_QU, _⟩, hmw⟩
          exact hm₀_ov ⟨w, hw_QU, hmw⟩
        have hVz_open : IsOpen (e.target ∩ e.symm ⁻¹' U_M_zero) :=
          e.continuousOn_symm.isOpen_inter_preimage e.open_target hUMzero_open
        have hy₀_Vz : y₀ ∈ e.target ∩ e.symm ⁻¹' U_M_zero := ⟨hy₀, hm₀_zero⟩
        have htv_ev : (fun y => timeVec' (pushM e) y μ) =ᶠ[nhds y₀]
            (fun y => dev.timeVec e y μ) := by
          filter_upwards [hVz_open.mem_nhds hy₀_Vz] with y ⟨hy_t, hy_z⟩
          dsimp only [timeVec']
          rw [(hpush_props e).2.2.2, hχ_zero_UMzero _ hy_z, hVM_pushM e he y hy_t]
          ring
        exact (h1_cd.congr_of_eventuallyEq htv_ev).contDiffWithinAt
    · -- Chart `e_Q`:
      intro y₀ hy₀
      have hy₀_Q_img := hy₀; rw [heQ_tgt] at hy₀_Q_img
      rcases hy₀_Q_img with ⟨z₀, hz₀_Q, rfl⟩
      have hχ_eQ_ev : (fun y => χ_M' (e_Q.symm y)) =ᶠ[nhds (L_or z₀)]
          (fun y => χ_Q (L_or.symm y)) := by
        filter_upwards [e_Q.open_target.mem_nhds hy₀] with y hy
        have hy' := hy; rw [heQ_tgt] at hy'
        rcases hy' with ⟨zw, hzw_Q, rfl⟩
        have hsL : L_or.symm (L_or zw) = zw := L_or.symm_apply_apply zw
        have hzw_Q' : L_or.symm (L_or zw) ∈ Q := by rwa [hsL]
        rw [heQ_symm (L_or zw) hzw_Q', hχ_on_Q]
      have hχ_eQ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => χ_M' (e_Q.symm y)) (L_or z₀) := by
        have hz₀_eq : L_or.symm (L_or z₀) = z₀ := L_or.symm_apply_apply z₀
        have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) χ_Q (L_or.symm (L_or z₀)) := by
          rw [hz₀_eq]; exact hχQ_cd.contDiffAt (hΩ_open.mem_nhds (hQ_sub_Ω hz₀_Q))
        exact (hc1.comp (L_or z₀) L_or.symm.toContinuousLinearEquiv.contDiff.contDiffAt).congr_of_eventuallyEq
          hχ_eQ_ev
      by_cases hz₀_max : z₀ ∈ U_max
      · obtain ⟨e₀, he₀, hm₀_e₀⟩ := dev.atlas.covers (maxSyncMap4 S z₀)
        have hpush₀ : pushM e₀ ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e₀, he₀, rfl⟩
        have hy₀_DQM : L_or z₀ ∈ e_Q.symm ⁻¹' (pushM e₀).source ∩ e_Q.target := by
          refine ⟨?_, hy₀⟩
          have hz₀_Q' : L_or.symm (L_or z₀) ∈ Q := by rw [L_or.symm_apply_apply]; exact hz₀_Q
          rw [mem_preimage, heQ_symm (L_or z₀) hz₀_Q', (hpush_props e₀).1]
          refine ⟨maxSyncMap4 S z₀, hm₀_e₀, ?_⟩
          have hsub_eq : (⟨L_or.symm (L_or z₀), hz₀_Q'⟩ : ↥Q) = ⟨z₀, hz₀_Q⟩ :=
            Subtype.ext (L_or.symm_apply_apply z₀)
          rw [hsub_eq]; exact (hglue_eq ⟨z₀, hz₀_Q⟩ hz₀_max).symm
        have hDQM_open : IsOpen (e_Q.symm ⁻¹' (pushM e₀).source ∩ e_Q.target) := by
          rw [Set.inter_comm]
          exact e_Q.continuousOn_symm.isOpen_inter_preimage e_Q.open_target (pushM e₀).open_source
        have hDMQ_open : IsOpen ((pushM e₀).symm ⁻¹' e_Q.source ∩ (pushM e₀).target) := by
          rw [Set.inter_comm]
          exact (pushM e₀).continuousOn_symm.isOpen_inter_preimage (pushM e₀).open_target e_Q.open_source
        have htr_QM_cd : ContDiffOn ℝ (⊤ : ℕ∞) ((pushM e₀) ∘ e_Q.symm)
            (e_Q.symm ⁻¹' (pushM e₀).source ∩ e_Q.target) :=
          atlas'.contDiff_transition e_Q heQ_in_atlas (pushM e₀) hpush₀
        have htr_MQ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (e_Q ∘ (pushM e₀).symm)
            ((pushM e₀).symm ⁻¹' e_Q.source ∩ (pushM e₀).target) :=
          atlas'.contDiff_transition (pushM e₀) hpush₀ e_Q heQ_in_atlas
        let x₀ := ((pushM e₀) ∘ e_Q.symm) (L_or z₀)
        have hx₀_DMQ : x₀ ∈ (pushM e₀).symm ⁻¹' e_Q.source ∩ (pushM e₀).target :=
          ⟨by dsimp only [x₀, Function.comp_apply]; rw [mem_preimage, (pushM e₀).left_inv hy₀_DQM.1]; exact e_Q.map_target hy₀_DQM.2,
           (pushM e₀).map_source hy₀_DQM.1⟩
        have hx₀_t : x₀ ∈ e₀.target := by rw [← (hpush_props e₀).2.1]; exact hx₀_DMQ.2
        have hVM_ev : (fun y => V_M_in e_Q y μ) =ᶠ[nhds (L_or z₀)]
            (fun y => ((jacMatrix4 (e_Q ∘ (pushM e₀).symm) (((pushM e₀) ∘ e_Q.symm) y)).mulVec
              (dev.timeVec e₀ (((pushM e₀) ∘ e_Q.symm) y))) μ) := by
          filter_upwards [hDQM_open.mem_nhds hy₀_DQM] with y hy
          have hxm : e_Q.symm y ∈ (pushM e₀).source := hy.1
          rw [(hpush_props e₀).1] at hxm
          rcases hxm with ⟨m, hm_e₀, hmy⟩
          have he0m : e₀ m = ((pushM e₀) ∘ e_Q.symm) y := by
            dsimp only [Function.comp_apply]; rw [← hmy, (hpush_props e₀).2.2.1]
          rw [hVM_chart_eq e_Q heQ_in_atlas y hy.2 e₀ he₀ m hm_e₀ hmy.symm, he0m]
        have hVM_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => V_M_in e_Q y μ) (L_or z₀) := by
          have hsum_cd : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun y => ∑ α : Fin 4,
                pderivE4 α (fun w => (e_Q ∘ (pushM e₀).symm) w μ) (((pushM e₀) ∘ e_Q.symm) y) *
                  dev.timeVec e₀ (((pushM e₀) ∘ e_Q.symm) y) α) (L_or z₀) := by
            refine ContDiffAt.sum fun α _ => ?_
            have hp_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                (pderivE4 α (fun w => (e_Q ∘ (pushM e₀).symm) w μ))
                ((pushM e₀).symm ⁻¹' e_Q.source ∩ (pushM e₀).target) :=
              contDiffOn_infty.mpr fun m =>
                contDiffOn_pderivE4 hDMQ_open (n := m)
                  (((coordCLM4 μ).contDiff.comp_contDiffOn htr_MQ_cd).of_le (by simp)) α
            have hc1 := (hp_cd.contDiffAt (hDMQ_open.mem_nhds hx₀_DMQ)).comp (L_or z₀)
              (htr_QM_cd.contDiffAt (hDQM_open.mem_nhds hy₀_DQM))
            have hc2 := ((dev.smooth_timeVec e₀ he₀ α).contDiffAt
              (e₀.open_target.mem_nhds hx₀_t)).comp (L_or z₀)
              (htr_QM_cd.contDiffAt (hDQM_open.mem_nhds hy₀_DQM))
            exact hc1.mul hc2
          exact hsum_cd.congr_of_eventuallyEq hVM_ev
        have htv_ev : (fun y => timeVec' e_Q y μ) =ᶠ[nhds (L_or z₀)]
            (fun y => (1 - χ_M' (e_Q.symm y)) * V_M_in e_Q y μ +
              χ_M' (e_Q.symm y) * (basisE4 0) μ) := by
          filter_upwards [e_Q.open_target.mem_nhds hy₀] with y hy
          dsimp only [timeVec']; rw [hVQ_eQ y hy]
        exact (((contDiffAt_const.sub hχ_eQ_cd).mul hVM_cd).add
          (hχ_eQ_cd.mul contDiffAt_const)).congr_of_eventuallyEq htv_ev |>.contDiffWithinAt
      · -- `z₀ ∈ Q \ U_max ⊆ W₁`, where `χ_Q ≡ 1`, so `timeVec' e_Q y μ = (basisE4 0) μ` near `L_or z₀`!
        have hz₀_W₁ : z₀ ∈ W₁ := hQ_diff_sub_W₁ ⟨hz₀_Q, hz₀_max⟩
        let V_one : Set SpacetimePt4 := e_Q.target ∩ L_or.symm ⁻¹' W₁
        have hVone_open : IsOpen V_one :=
          e_Q.open_target.inter (L_or.symm.continuous.isOpen_preimage _ hW₁_open)
        have hy₀_Vone : L_or z₀ ∈ V_one :=
          ⟨hy₀, by rw [mem_preimage, L_or.symm_apply_apply]; exact hz₀_W₁⟩
        have htv_ev : (fun y => timeVec' e_Q y μ) =ᶠ[nhds (L_or z₀)]
            (fun _ => (basisE4 0) μ) := by
          filter_upwards [hVone_open.mem_nhds hy₀_Vone] with y ⟨hy_t, hy_W₁⟩
          have hy' := hy_t; rw [heQ_tgt] at hy'
          rcases hy' with ⟨zw, hzw_Q, rfl⟩
          have hsL : L_or.symm (L_or zw) = zw := L_or.symm_apply_apply zw
          have hzw_Q' : L_or.symm (L_or zw) ∈ Q := by rwa [hsL]
          have hχ1 : χ_M' (e_Q.symm (L_or zw)) = 1 := by
            rw [heQ_symm (L_or zw) hzw_Q', hχ_on_Q]
            exact hχQ_one _ hy_W₁
          dsimp only [timeVec']
          rw [hχ1, hVQ_eQ _ hy_t]; ring
        exact (contDiffAt_const.congr_of_eventuallyEq htv_ev).contDiffWithinAt
  -- Step 5: Timelikeness `g'(timeVec', timeVec') < 0`, `time_oriented_charts`, and `g_Q(basisE4 0, timeVec' e_Q) < 0`!
  -- First prove the core quadratic pairings on `e_Q.target` and `(pushM e).target`, then transfer by `htransform_g'` + `htransform_tv'`!
  have hgQ_e0_self : ∀ y ∈ e_Q.target,
      dotProduct (fun μ => (basisE4 0) μ) ((gChart' e_Q y).mulVec (fun μ => (basisE4 0) μ)) = -1 := by
    intro y hy
    rw [hg_eQ, ← pullbackSym2Field4_quad_eq]
    have hJ_e0 : (jacMatrix4 (L_or.symm : SpacetimePt4 → SpacetimePt4) y).mulVec (fun μ => (basisE4 0) μ) =
        fun μ => (basisE4 0) μ := by
      rw [hLor_symm]; exact hLor_e0 y
    rw [hJ_e0]
    rw [heQ_tgt] at hy; rcases hy with ⟨z, hzQ, rfl⟩
    rw [L_or.symm_apply_apply]
    have hsync := T.hg_sync_sync z (S.hP_sub_sync (hQ_sub_P hzQ))
    dsimp only [dotProduct, Matrix.mulVec]
    simp_rw [basisE4_apply]
    rw [Fin.sum_univ_four]; simp [hsync.1]
  have heQ_cross_neg : ∀ z ∈ Q ∩ U_max,
      dotProduct (fun μ => (basisE4 0) μ)
        ((gChart' e_Q (L_or z)).mulVec (V_M_in e_Q (L_or z))) < 0 ∧
      dotProduct (V_M_in e_Q (L_or z))
        ((gChart' e_Q (L_or z)).mulVec (V_M_in e_Q (L_or z))) < 0 := by
    rintro z ⟨hz_Q, hz_max⟩
    obtain ⟨e, he, hm_e⟩ := dev.atlas.covers (maxSyncMap4 S z)
    have hy_t : L_or z ∈ e_Q.target := by rw [heQ_tgt]; exact ⟨z, hz_Q, rfl⟩
    have hsymm_y : e_Q.symm (L_or z) = ι_M (maxSyncMap4 S z) := by
      have hz_Q' : L_or.symm (L_or z) ∈ Q := by rw [L_or.symm_apply_apply]; exact hz_Q
      rw [heQ_symm (L_or z) hz_Q']
      have hsub_eq : (⟨L_or.symm (L_or z), hz_Q'⟩ : ↥Q) = ⟨z, hz_Q⟩ :=
        Subtype.ext (L_or.symm_apply_apply z)
      rw [hsub_eq]; exact hglue_eq ⟨z, hz_Q⟩ hz_max
    rw [hVM_chart_eq e_Q heQ_in_atlas (L_or z) hy_t e he (maxSyncMap4 S z) hm_e hsymm_y]
    -- Use `htransform_g'` from `pushM e` to `e_Q` and from `e_Q` to `pushM e`!
    let x_e := e (maxSyncMap4 S z)
    have hpush_e : pushM e ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e, he, rfl⟩
    have hx_DMQ : x_e ∈ (pushM e).symm ⁻¹' e_Q.source ∩ (pushM e).target := by
      refine ⟨?_, by rw [(hpush_props e).2.1]; exact e.map_source hm_e⟩
      dsimp only [x_e]
      rw [mem_preimage, (hpush_props e).2.2.2, e.left_inv hm_e, ← hsymm_y]
      exact e_Q.map_target hy_t
    have hval_MQ : (e_Q ∘ (pushM e).symm) x_e = L_or z := by
      dsimp only [x_e, Function.comp_apply]
      rw [(hpush_props e).2.2.2, e.left_inv hm_e, ← hsymm_y, e_Q.right_inv hy_t]
    have hg_pull_MQ : gChart' (pushM e) x_e =
        pullbackSym2Field4 (gChart' e_Q) (e_Q ∘ (pushM e).symm) x_e := by
      ext α β; exact htransform_g' (pushM e) hpush_e e_Q heQ_in_atlas x_e hx_DMQ α β
    -- 2nd inequality: `g_Q(V_M, V_M) = dev.gChart e x_e (dev.timeVec e x_e, dev.timeVec e x_e) < 0`!
    have hVM_self : dotProduct
        ((jacMatrix4 (e_Q ∘ (pushM e).symm) x_e).mulVec (dev.timeVec e x_e))
        ((gChart' e_Q (L_or z)).mulVec
          ((jacMatrix4 (e_Q ∘ (pushM e).symm) x_e).mulVec (dev.timeVec e x_e))) < 0 := by
      rw [← hval_MQ, pullbackSym2Field4_quad_eq, ← hg_pull_MQ,
        hg_pushM e he x_e (e.map_source hm_e)]
      exact dev.timelike_timeVec e he x_e (e.map_source hm_e)
    -- 1st inequality: push `(basisE4 0)` from `e_Q` at `L_or z` to `pushM e` at `x_e`, where it equals `d(e ∘ maxSyncMap4 S)_z (basisE4 0)`!
    have hy_DQM : L_or z ∈ e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target := by
      refine ⟨?_, hy_t⟩
      rw [mem_preimage, hsymm_y, (hpush_props e).1]
      exact ⟨maxSyncMap4 S z, hm_e, rfl⟩
    have hval_QM : ((pushM e) ∘ e_Q.symm) (L_or z) = x_e := by
      dsimp only [x_e, Function.comp_apply]
      rw [hsymm_y, (hpush_props e).2.2.1]
    have hg_pull_QM : gChart' e_Q (L_or z) =
        pullbackSym2Field4 (gChart' (pushM e)) ((pushM e) ∘ e_Q.symm) (L_or z) := by
      ext α β; exact htransform_g' e_Q heQ_in_atlas (pushM e) hpush_e (L_or z) hy_DQM α β
    -- Also `((pushM e) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e).symm) =ᶠ[nhds x_e] id`, so `J_QM * J_MQ = 1`!
    have hDMQ_open : IsOpen ((pushM e).symm ⁻¹' e_Q.source ∩ (pushM e).target) := by
      rw [Set.inter_comm]
      exact (pushM e).continuousOn_symm.isOpen_inter_preimage (pushM e).open_target e_Q.open_source
    have hDQM_open : IsOpen (e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target) := by
      rw [Set.inter_comm]
      exact e_Q.continuousOn_symm.isOpen_inter_preimage e_Q.open_target (pushM e).open_source
    have hdiff_MQ : DifferentiableAt ℝ (e_Q ∘ (pushM e).symm) x_e :=
      ((atlas'.contDiff_transition (pushM e) hpush_e e_Q heQ_in_atlas).contDiffAt
        (hDMQ_open.mem_nhds hx_DMQ)).differentiableAt (by simp)
    have hdiff_QM : DifferentiableAt ℝ ((pushM e) ∘ e_Q.symm) ((e_Q ∘ (pushM e).symm) x_e) := by
      rw [hval_MQ]
      exact ((atlas'.contDiff_transition e_Q heQ_in_atlas (pushM e) hpush_e).contDiffAt
        (hDQM_open.mem_nhds hy_DQM)).differentiableAt (by simp)
    have hid_ev : (((pushM e) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e).symm)) =ᶠ[nhds x_e] id := by
      filter_upwards [hDMQ_open.mem_nhds hx_DMQ] with w hw
      dsimp only [Function.comp_apply, id_eq]
      rw [e_Q.left_inv hw.1, (pushM e).right_inv hw.2]
    have hJ_prod : jacMatrix4 ((pushM e) ∘ e_Q.symm) (L_or z) *
        jacMatrix4 (e_Q ∘ (pushM e).symm) x_e = 1 := by
      rw [← hval_MQ, ← jacMatrix4_comp (ψ₂ := (pushM e) ∘ e_Q.symm) (ψ₁ := e_Q ∘ (pushM e).symm) hdiff_QM hdiff_MQ]
      ext μ α
      have hev_μ : (fun q => (((pushM e) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e).symm)) q μ) =ᶠ[nhds x_e]
          (fun q : SpacetimePt4 => q μ) :=
        hid_ev.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) μ
      have h1 : jacMatrix4 (((pushM e) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e).symm)) x_e μ α =
          pderivE4 α (fun q => (((pushM e) ∘ e_Q.symm) ∘ (e_Q ∘ (pushM e).symm)) q μ) x_e := rfl
      rw [h1, pderivE4_eq_of_eventuallyEq α hev_μ, pderivE4_coord_self, Matrix.one_apply]
    -- Bilinear polarization / matrix identity: `(J_QMᵀ * G * J_QM) *ᵥ (J_MQ *ᵥ T_e) = J_QMᵀ *ᵥ (G *ᵥ T_e)`, so `e0 ⬝ᵥ g_Q *ᵥ (J_MQ *ᵥ T_e) = (J_QM *ᵥ e0) ⬝ᵥ G *ᵥ T_e`!
    have hbilin_id : dotProduct (fun μ => (basisE4 0) μ)
        ((gChart' e_Q (L_or z)).mulVec
          ((jacMatrix4 (e_Q ∘ (pushM e).symm) x_e).mulVec (dev.timeVec e x_e))) =
        dotProduct ((jacMatrix4 ((pushM e) ∘ e_Q.symm) (L_or z)).mulVec (fun μ => (basisE4 0) μ))
          ((dev.gChart e x_e).mulVec (dev.timeVec e x_e)) := by
      rw [hg_pull_QM, pullbackSym2Field4_eq_matrix_mul, hval_QM,
        hg_pushM e he x_e (e.map_source hm_e)]
      let J₁ := jacMatrix4 ((pushM e) ∘ e_Q.symm) (L_or z)
      let J₂ := jacMatrix4 (e_Q ∘ (pushM e).symm) x_e
      let G := dev.gChart e x_e
      change dotProduct (fun μ => (basisE4 0) μ) ((J₁ᵀ * G * J₁).mulVec (J₂.mulVec (dev.timeVec e x_e))) =
        dotProduct (J₁.mulVec (fun μ => (basisE4 0) μ)) (G.mulVec (dev.timeVec e x_e))
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hJ_prod, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    -- And `J_QM *ᵥ e0 = fun μ => pderivE4 0 (fun q => e (maxSyncMap4 S q) μ) z`!
    obtain ⟨hWe_open, hcd_We, _, _, htime_We, _⟩ := hmax.chart_preimage_props he
    let V_y : Set SpacetimePt4 :=
      (e_Q.symm ⁻¹' (pushM e).source ∩ e_Q.target) ∩
        L_or.symm ⁻¹' (U_max ∩ maxSyncMap4 S ⁻¹' e.source)
    have hVy_open : IsOpen V_y :=
      hDQM_open.inter (L_or.symm.continuous.isOpen_preimage _ hWe_open)
    have hy_Vy : L_or z ∈ V_y :=
      ⟨hy_DQM, by rw [mem_preimage, L_or.symm_apply_apply]; exact ⟨hz_max, hm_e⟩⟩
    have hev_QM : ((pushM e) ∘ e_Q.symm) =ᶠ[nhds (L_or z)]
        ((e ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4)) := by
      filter_upwards [hVy_open.mem_nhds hy_Vy] with w ⟨⟨_, hw_t⟩, hw_We⟩
      rw [heQ_tgt] at hw_t; rcases hw_t with ⟨zw, hzw_Q, rfl⟩
      have hsL : L_or.symm (L_or zw) = zw := L_or.symm_apply_apply zw
      have hzw_Q' : L_or.symm (L_or zw) ∈ Q := by rwa [hsL]
      dsimp only [Function.comp_apply]
      rw [heQ_symm (L_or zw) hzw_Q', hglue_eq _ hw_We.1, (hpush_props e).2.2.1]
    have hJ_QM_eq : jacMatrix4 ((pushM e) ∘ e_Q.symm) (L_or z) =
        jacMatrix4 (e ∘ maxSyncMap4 S) z * jacMatrix4 (L_or.symm : SpacetimePt4 → SpacetimePt4) (L_or z) := by
      have h1 : jacMatrix4 ((pushM e) ∘ e_Q.symm) (L_or z) =
          jacMatrix4 ((e ∘ maxSyncMap4 S) ∘ (L_or.symm : SpacetimePt4 → SpacetimePt4)) (L_or z) := by
        ext μ α
        exact pderivE4_eq_of_eventuallyEq α
          (hev_QM.mono fun w hw => congrFun (congrArg WithLp.ofLp hw) μ)
      have hsL : L_or.symm (L_or z) = z := L_or.symm_apply_apply z
      have hdiff_F : DifferentiableAt ℝ (e ∘ maxSyncMap4 S) (L_or.symm (L_or z)) := by
        rw [hsL]; exact (hcd_We.contDiffAt (hWe_open.mem_nhds ⟨hz_max, hm_e⟩)).differentiableAt (by simp)
      have hdiff_L : DifferentiableAt ℝ (L_or.symm : SpacetimePt4 → SpacetimePt4) (L_or z) :=
        L_or.symm.toContinuousLinearEquiv.differentiableAt
      rw [h1, jacMatrix4_comp hdiff_F hdiff_L, hsL]
    have hJ_e0_vec : (jacMatrix4 ((pushM e) ∘ e_Q.symm) (L_or z)).mulVec (fun μ => (basisE4 0) μ) =
        fun μ => pderivE4 0 (fun q => e (maxSyncMap4 S q) μ) z := by
      rw [hJ_QM_eq, ← Matrix.mulVec_mulVec]
      have hLe0 : (jacMatrix4 (L_or.symm : SpacetimePt4 → SpacetimePt4) (L_or z)).mulVec
          (fun μ => (basisE4 0) μ) = fun μ => (basisE4 0) μ := by
        rw [hLor_symm]; exact hLor_e0 (L_or z)
      rw [hLe0]
      ext μ
      dsimp only [Matrix.mulVec, dotProduct]
      simp_rw [basisE4_apply]
      rw [Fin.sum_univ_four]; simp [jacMatrix4]
    refine ⟨?_, hVM_self⟩
    rw [hbilin_id, hJ_e0_vec]
    exact htime_We z ⟨hz_max, hm_e⟩
  -- Now prove `e0 ⬝ᵥ g_Q y *ᵥ timeVec' e_Q y < 0` and `timeVec' e_Q y ⬝ᵥ g_Q y *ᵥ timeVec' e_Q y < 0` on ALL of `e_Q.target`!
  have heQ_tv_props : ∀ y ∈ e_Q.target,
      dotProduct (fun μ => (basisE4 0) μ) ((gChart' e_Q y).mulVec (timeVec' e_Q y)) < 0 ∧
      dotProduct (timeVec' e_Q y) ((gChart' e_Q y).mulVec (timeVec' e_Q y)) < 0 := by
    intro y hy
    have hy' := hy; rw [heQ_tgt] at hy'
    rcases hy' with ⟨z, hz_Q, rfl⟩
    have hsym : (gChart' e_Q (L_or z)).IsSymm := by
      rw [hg_eQ, pullbackSym2Field4_eq_matrix_mul]
      unfold Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        L_or.symm_apply_apply, (T.hg_sync_vac.lorentzian.symm z (S.hP_sub_sync (hQ_sub_P hz_Q))).eq,
        Matrix.mul_assoc]
    have hbilin : ∀ a b : Fin 4 → ℝ,
        dotProduct a ((gChart' e_Q (L_or z)).mulVec b) =
        dotProduct b ((gChart' e_Q (L_or z)).mulVec a) := fun a b => by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsym.eq]
    let c := χ_M' (e_Q.symm (L_or z))
    have hc_01 : 0 ≤ c ∧ c ≤ 1 := hχ_01 _
    have htv_eq : timeVec' e_Q (L_or z) =
        fun μ => (1 - c) * V_M_in e_Q (L_or z) μ + c * (basisE4 0) μ := by
      ext μ; dsimp only [timeVec', c]; rw [hVQ_eQ (L_or z) hy]
    have he0_self := hgQ_e0_self (L_or z) hy
    by_cases hz_max : z ∈ U_max
    · obtain ⟨hcross, hVM_self⟩ := heQ_cross_neg z ⟨hz_Q, hz_max⟩
      have h1 : dotProduct (fun μ => (basisE4 0) μ)
          ((gChart' e_Q (L_or z)).mulVec (timeVec' e_Q (L_or z))) =
          (1 - c) * dotProduct (fun μ => (basisE4 0) μ)
            ((gChart' e_Q (L_or z)).mulVec (V_M_in e_Q (L_or z))) +
          c * dotProduct (fun μ => (basisE4 0) μ)
            ((gChart' e_Q (L_or z)).mulVec (fun μ => (basisE4 0) μ)) := by
        have htv_lin : timeVec' e_Q (L_or z) =
            (1 - c) • V_M_in e_Q (L_or z) + c • (fun μ => (basisE4 0) μ) := by
          ext μ; rw [htv_eq]; simp [Pi.add_apply, Pi.smul_apply]
        rw [htv_lin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h2 : dotProduct (timeVec' e_Q (L_or z))
          ((gChart' e_Q (L_or z)).mulVec (timeVec' e_Q (L_or z))) =
          (1 - c) ^ 2 * dotProduct (V_M_in e_Q (L_or z))
            ((gChart' e_Q (L_or z)).mulVec (V_M_in e_Q (L_or z))) +
          2 * (1 - c) * c * dotProduct (fun μ => (basisE4 0) μ)
            ((gChart' e_Q (L_or z)).mulVec (V_M_in e_Q (L_or z))) +
          c ^ 2 * dotProduct (fun μ => (basisE4 0) μ)
            ((gChart' e_Q (L_or z)).mulVec (fun μ => (basisE4 0) μ)) := by
        have hba := hbilin (V_M_in e_Q (L_or z)) (fun μ => (basisE4 0) μ)
        have htv_lin : timeVec' e_Q (L_or z) =
            (1 - c) • V_M_in e_Q (L_or z) + c • (fun μ => (basisE4 0) μ) := by
          ext μ; rw [htv_eq]; simp [Pi.add_apply, Pi.smul_apply]
        rw [htv_lin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
          dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hba]
        ring
      refine ⟨?_, ?_⟩
      · rw [h1, he0_self]
        by_cases hc0 : c = 0
        · rw [hc0]; linarith
        · have hc_pos : 0 < c := lt_of_le_of_ne hc_01.1 (Ne.symm hc0)
          have hp1 : (1 - c) * dotProduct (fun μ => (basisE4 0) μ)
              ((gChart' e_Q (L_or z)).mulVec (V_M_in e_Q (L_or z))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [hc_01.2]) (le_of_lt hcross)
          linarith
      · rw [h2, he0_self]
        have hp_mid : 2 * (1 - c) * c * dotProduct (fun μ => (basisE4 0) μ)
            ((gChart' e_Q (L_or z)).mulVec (V_M_in e_Q (L_or z))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by linarith [hc_01.2]) hc_01.1) (le_of_lt hcross)
        by_cases hc0 : c = 0
        · rw [hc0]; linarith
        · have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
          have hp1 : (1 - c) ^ 2 * dotProduct (V_M_in e_Q (L_or z))
              ((gChart' e_Q (L_or z)).mulVec (V_M_in e_Q (L_or z))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hVM_self)
          linarith
    · -- `z ∉ U_max` => `e_Q.symm (L_or z) = ι_Q ⟨z, hz_Q⟩ ∉ Set.range ι_M` => `c = 1`!
      have hsL : L_or.symm (L_or z) = z := L_or.symm_apply_apply z
      have hz_Q' : L_or.symm (L_or z) ∈ Q := by rwa [hsL]
      have hnot_M : e_Q.symm (L_or z) ∉ Set.range ι_M := by
        rw [heQ_symm (L_or z) hz_Q']
        rintro ⟨m, hmz⟩
        have hm := ((hcross_iff m ⟨L_or.symm (L_or z), hz_Q'⟩).mp hmz).1
        change L_or.symm (L_or z) ∈ U_max at hm
        rw [hsL] at hm; exact hz_max hm
      have hc1 : c = 1 := hχ_one_not_M _ hnot_M
      have htv_e0 : timeVec' e_Q (L_or z) = fun μ => (basisE4 0) μ := by
        rw [htv_eq, hc1]; ext μ; ring
      rw [htv_e0, he0_self]; norm_num
  -- Now prove `timelike_timeVec'` and `time_oriented_charts` on EVERY `e' ∈ atlas'.charts`!
  have hpushM_tv_props : ∀ e ∈ dev.atlas.charts, ∀ x ∈ e.target,
      dotProduct (dev.timeVec e x) ((dev.gChart e x).mulVec (timeVec' (pushM e) x)) < 0 ∧
      dotProduct (timeVec' (pushM e) x) ((dev.gChart e x).mulVec (timeVec' (pushM e) x)) < 0 := by
    intro e he x hx
    have hpush_e : pushM e ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e, he, rfl⟩
    by_cases hx_Q : (pushM e).symm x ∈ Set.range ι_Q
    · -- Overlap point: pull back from `e_Q` via `htransform_g'` and `htransform_tv'`!
      have hx_DMQ : x ∈ (pushM e).symm ⁻¹' e_Q.source ∩ (pushM e).target :=
        ⟨by rw [mem_preimage, heQ_src]; exact hx_Q, by rwa [(hpush_props e).2.1]⟩
      let yQ := (e_Q ∘ (pushM e).symm) x
      have hyQ_t : yQ ∈ e_Q.target := e_Q.map_source hx_DMQ.1
      rcases hx_Q with ⟨z, hz_eq⟩
      have hyQ_eq : yQ = L_or z.1 := by
        dsimp only [yQ, Function.comp_apply]; rw [← hz_eq, heQ_apply z]
      obtain ⟨hz_max, _⟩ := (hcross_iff (e.symm x) z).mp
        (((hpush_props e).2.2.2 x).symm.trans hz_eq.symm)
      have htv_tr : timeVec' e_Q yQ =
          (jacMatrix4 (e_Q ∘ (pushM e).symm) x).mulVec (timeVec' (pushM e) x) := by
        ext μ; exact htransform_tv' (pushM e) hpush_e e_Q heQ_in_atlas x hx_DMQ μ
      have hg_tr : dev.gChart e x =
          pullbackSym2Field4 (gChart' e_Q) (e_Q ∘ (pushM e).symm) x := by
        rw [← hg_pushM e he x hx]
        ext α β; exact htransform_g' (pushM e) hpush_e e_Q heQ_in_atlas x hx_DMQ α β
      have hself : dotProduct (timeVec' (pushM e) x)
          ((dev.gChart e x).mulVec (timeVec' (pushM e) x)) < 0 := by
        rw [hg_tr, ← pullbackSym2Field4_quad_eq, ← htv_tr]
        exact (heQ_tv_props yQ hyQ_t).2
      -- For `dev.timeVec e x ⬝ᵥ dev.gChart e x *ᵥ timeVec' (pushM e) x`:
      -- note `(jacMatrix4 (e_Q ∘ (pushM e).symm) x).mulVec (dev.timeVec e x) = V_M_in e_Q yQ`!
      have hVM_yQ : V_M_in e_Q yQ =
          (jacMatrix4 (e_Q ∘ (pushM e).symm) x).mulVec (dev.timeVec e x) := by
        have hsymm_yQ : e_Q.symm yQ = ι_M (e.symm x) := by
          dsimp only [yQ, Function.comp_apply]
          rw [e_Q.left_inv hx_DMQ.1, (hpush_props e).2.2.2]
        rw [hVM_chart_eq e_Q heQ_in_atlas yQ hyQ_t e he (e.symm x) (e.map_target hx) hsymm_yQ,
          e.right_inv hx]
      have hbilin_tr : dotProduct (dev.timeVec e x)
          ((dev.gChart e x).mulVec (timeVec' (pushM e) x)) =
          dotProduct (V_M_in e_Q yQ) ((gChart' e_Q yQ).mulVec (timeVec' e_Q yQ)) := by
        rw [hg_tr, pullbackSym2Field4_eq_matrix_mul, hVM_yQ, htv_tr]
        dsimp only [dotProduct, Matrix.mulVec]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
        ring
      rw [hbilin_tr, hyQ_eq]
      obtain ⟨hcross, hVM_self⟩ := heQ_cross_neg z.1 ⟨z.2, hz_max⟩
      have hsym : (gChart' e_Q (L_or z.1)).IsSymm := by
        rw [hg_eQ, pullbackSym2Field4_eq_matrix_mul]
        unfold Matrix.IsSymm
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          L_or.symm_apply_apply, (T.hg_sync_vac.lorentzian.symm z.1 (S.hP_sub_sync (hQ_sub_P z.2))).eq,
          Matrix.mul_assoc]
      have hcomm : dotProduct (V_M_in e_Q (L_or z.1))
          ((gChart' e_Q (L_or z.1)).mulVec (fun μ => (basisE4 0) μ)) =
          dotProduct (fun μ => (basisE4 0) μ)
            ((gChart' e_Q (L_or z.1)).mulVec (V_M_in e_Q (L_or z.1))) := by
        rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsym.eq]
      let c := χ_M' (e_Q.symm (L_or z.1))
      have hc_01 : 0 ≤ c ∧ c ≤ 1 := hχ_01 _
      have htv_eq : timeVec' e_Q (L_or z.1) =
          fun μ => (1 - c) * V_M_in e_Q (L_or z.1) μ + c * (basisE4 0) μ := by
        ext μ; dsimp only [timeVec', c]; rw [hVQ_eQ (L_or z.1) (hyQ_eq ▸ hyQ_t)]
      have hexp : dotProduct (V_M_in e_Q (L_or z.1))
          ((gChart' e_Q (L_or z.1)).mulVec (timeVec' e_Q (L_or z.1))) =
          (1 - c) * dotProduct (V_M_in e_Q (L_or z.1))
            ((gChart' e_Q (L_or z.1)).mulVec (V_M_in e_Q (L_or z.1))) +
          c * dotProduct (V_M_in e_Q (L_or z.1))
            ((gChart' e_Q (L_or z.1)).mulVec (fun μ => (basisE4 0) μ)) := by
        rw [htv_eq]; dsimp only [dotProduct, Matrix.mulVec]; simp only [Fin.sum_univ_four]; ring
      refine ⟨?_, hself⟩
      rw [hexp, hcomm]
      by_cases hc0 : c = 0
      · rw [hc0]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hVM_self
      · have hc_pos : 0 < c := lt_of_le_of_ne hc_01.1 (Ne.symm hc0)
        have hp1 : (1 - c) * dotProduct (V_M_in e_Q (L_or z.1))
            ((gChart' e_Q (L_or z.1)).mulVec (V_M_in e_Q (L_or z.1))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [hc_01.2]) (le_of_lt hVM_self)
        have hp2 : c * dotProduct (fun μ => (basisE4 0) μ)
            ((gChart' e_Q (L_or z.1)).mulVec (V_M_in e_Q (L_or z.1))) < 0 :=
          mul_neg_of_pos_of_neg hc_pos hcross
        linarith
    · -- Non-overlap point: `χ_M' ((pushM e).symm x) = 0`, so `timeVec' (pushM e) x = dev.timeVec e x`!
      have hχ0 : χ_M' ((pushM e).symm x) = 0 := by dsimp only [χ_M']; simp only [hx_Q, ↓reduceDIte]
      have htv_eq : timeVec' (pushM e) x = dev.timeVec e x := by
        ext μ; dsimp only [timeVec']; rw [hχ0, hVM_pushM e he x hx]; ring
      rw [htv_eq]
      exact ⟨dev.timelike_timeVec e he x hx, dev.timelike_timeVec e he x hx⟩
  have htimelike_tv' : ∀ e' ∈ atlas'.charts, ∀ x ∈ e'.target,
      dotProduct (timeVec' e' x) ((gChart' e' x).mulVec (timeVec' e' x)) < 0 := by
    intro e' he' x hx
    rw [hatlas'_eq] at he'
    rcases he' with ⟨e, he, rfl⟩ | rfl
    · have hx_t : x ∈ e.target := by rw [← (hpush_props e).2.1]; exact hx
      rw [hg_pushM e he x hx_t]
      exact (hpushM_tv_props e he x hx_t).2
    · exact (heQ_tv_props x hx).2
  have htime_orient_emb : ∀ e ∈ dev.atlas.charts, ∀ e' ∈ atlas'.charts,
      ∀ x ∈ e.symm ⁻¹' (ι_M ⁻¹' e'.source) ∩ e.target,
        dotProduct
          (fun μ => ∑ α : Fin 4, pderivE4 α (fun y => e' (ι_M (e.symm y)) μ) x * dev.timeVec e x α)
          ((gChart' e' (e' (ι_M (e.symm x)))).mulVec
            (timeVec' e' (e' (ι_M (e.symm x))))) < 0 := by
    intro e he e' he' x hx
    have hpush_e : pushM e ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e, he, rfl⟩
    have hfn : (fun y => e' (ι_M (e.symm y))) = (e' ∘ (pushM e).symm) := by
      funext y; dsimp only [Function.comp_apply]; rw [(hpush_props e).2.2.2]
    have hx_dom : x ∈ (pushM e).symm ⁻¹' e'.source ∩ (pushM e).target :=
      ⟨by rw [mem_preimage, (hpush_props e).2.2.2]; exact hx.1,
       by rw [(hpush_props e).2.1]; exact hx.2⟩
    have hg_tr : gChart' (pushM e) x =
        pullbackSym2Field4 (gChart' e') (e' ∘ (pushM e).symm) x := by
      ext α β; exact htransform_g' (pushM e) hpush_e e' he' x hx_dom α β
    have htv_tr : timeVec' e' ((e' ∘ (pushM e).symm) x) =
        (jacMatrix4 (e' ∘ (pushM e).symm) x).mulVec (timeVec' (pushM e) x) := by
      ext μ; exact htransform_tv' (pushM e) hpush_e e' he' x hx_dom μ
    have hbilin_eq :
        dotProduct
          (fun μ => ∑ α : Fin 4, pderivE4 α (fun y => e' (ι_M (e.symm y)) μ) x * dev.timeVec e x α)
          ((gChart' e' (e' (ι_M (e.symm x)))).mulVec
            (timeVec' e' (e' (ι_M (e.symm x))))) =
        dotProduct (dev.timeVec e x) ((dev.gChart e x).mulVec (timeVec' (pushM e) x)) := by
      have h1 : (fun μ => ∑ α : Fin 4, pderivE4 α (fun y => e' (ι_M (e.symm y)) μ) x * dev.timeVec e x α) =
          (jacMatrix4 (e' ∘ (pushM e).symm) x).mulVec (dev.timeVec e x) := by
        ext μ
        have hfn_μ : (fun y => e' (ι_M (e.symm y)) μ) = (fun y => (e' ∘ (pushM e).symm) y μ) :=
          funext fun y => congrFun (congrArg WithLp.ofLp (congrFun hfn y)) μ
        rw [hfn_μ]; rfl
      have h2 : e' (ι_M (e.symm x)) = (e' ∘ (pushM e).symm) x := by
        dsimp only [Function.comp_apply]; rw [(hpush_props e).2.2.2]
      rw [h1, h2, htv_tr, ← hg_pushM e he x hx.2, hg_tr, pullbackSym2Field4_eq_matrix_mul]
      dsimp only [dotProduct, Matrix.mulVec]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    rw [hbilin_eq]
    exact (hpushM_tv_props e he x hx.2).1
  exact ⟨timeVec', hsmooth_tv', htimelike_tv', htransform_tv', htime_orient_emb,
    fun y hy => ⟨(heQ_tv_props y hy).1, hgQ_e0_self y hy⟩,
    fun e he x hx => (hpushM_tv_props e he x hx).1⟩


/-! ### Chunk 5d. Cauchy Property on `(M ⊔ Q) / ~`, Maximality Contradiction (`0 ∈ U_max`), and Endpoint Continuation -/

/-- For any open subset `U ⊆ ℝ` and any map `f : ℝ → SpacetimePt4` that is Lipschitz on every
compact interval `Icc a b ⊆ U` (`a ≤ b`), `f` is coordinatewise differentiable at a.e. `s ∈ U`. -/
private lemma ae_differentiableAt_on_open_of_locally_lipschitz4
    {U : Set ℝ} (hU_open : IsOpen U) {f : ℝ → SpacetimePt4}
    (hlip : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → Icc s₁ s₂ ⊆ U → ∃ K : ℝ≥0, LipschitzOnWith K f (Icc s₁ s₂)) :
    ∀ᵐ s : ℝ ∂volume, s ∈ U →
      DifferentiableAt ℝ f s ∧ ∀ μ : Fin 4, DifferentiableAt ℝ (fun r => f r μ) s := by
  have hrat : ∀ p : ℚ × ℚ, ∀ᵐ s : ℝ ∂volume,
      ((p.1 : ℝ) ≤ (p.2 : ℝ) ∧ Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ U) →
      s ∈ Ioo (p.1 : ℝ) (p.2 : ℝ) →
      DifferentiableAt ℝ f s ∧ ∀ μ : Fin 4, DifferentiableAt ℝ (fun r => f r μ) s := by
    intro p
    by_cases hp : (p.1 : ℝ) ≤ (p.2 : ℝ) ∧ Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ U
    · obtain ⟨K, hK⟩ := hlip p.1 p.2 hp.1 hp.2
      obtain ⟨hdiff_ae, _⟩ := lipschitzOnWith_spacetimePt4_ftc hp.1 hK
      filter_upwards [hdiff_ae] with s hs _ hs_ioo
      exact ⟨(hs hs_ioo).1, fun μ => ((hs hs_ioo).2 μ).1⟩
    · exact Eventually.of_forall fun _ h => (hp h).elim
  filter_upwards [ae_all_iff.mpr hrat] with s hs hs_U
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open s hs_U
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (by linarith : s - δ / 2 < s)
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (by linarith : s < s + δ / 2)
  have hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ U := by
    intro r hr
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  exact hs (q₁, q₂) ⟨le_of_lt (lt_trans hq₁_lt hq₂_gt), hsub⟩ ⟨hq₁_lt, hq₂_gt⟩

/-- Reparameterization of an open downward-closed nonempty subset `I_M ⊆ ℝ` (`I_M = univ` or
`I_M = Iio s_top`) by a smooth strictly increasing bijection `φ : ℝ → I_M` with differentiable
inverse `ψ : I_M → ℝ`. -/
private lemma exists_smooth_reparam_downward_open_real
    {I_M : Set ℝ} (hIM_open : IsOpen I_M) (hIM_ne : I_M.Nonempty)
    (hIM_down : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → s₂ ∈ I_M → s₁ ∈ I_M) :
    ∃ (φ ψ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      Monotone φ ∧
      (∀ t : ℝ, 0 < deriv φ t) ∧
      (∀ t : ℝ, φ t ∈ I_M) ∧
      (∀ t : ℝ, ψ (φ t) = t) ∧
      (∀ s ∈ I_M, φ (ψ s) = s) ∧
      DifferentiableOn ℝ ψ I_M ∧
      Tendsto ψ atBot atBot ∧
      (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ∃ K : ℝ≥0, LipschitzOnWith K φ (Icc t₁ t₂)) ∧
      ((I_M = Set.univ ∧ φ = id) ∨ (∃ s_top : ℝ, s_top ∉ I_M ∧ Tendsto φ atTop (nhds s_top))) := by
  by_cases hbdd : BddAbove I_M
  · let s_top : ℝ := sSup I_M
    have hstop_not : s_top ∉ I_M := by
      intro hmem
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hIM_open s_top hmem
      have hmid_mem : s_top + δ / 2 ∈ I_M := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, show (s_top + δ / 2) - s_top = δ / 2 by ring,
          abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      linarith [le_csSup hbdd hmid_mem, half_pos hδ_pos]
    have hIM_eq : I_M = Iio s_top := by
      ext s; constructor
      · intro hs
        exact lt_of_le_of_ne (le_csSup hbdd hs) (fun heq => hstop_not (heq ▸ hs))
      · intro hs
        obtain ⟨s₂, hs₂_mem, hs_lt₂⟩ := exists_lt_of_lt_csSup hIM_ne hs
        exact hIM_down (le_of_lt hs_lt₂) hs₂_mem
    let φ : ℝ → ℝ := fun t => s_top - Real.exp (-t)
    let ψ : ℝ → ℝ := fun s => - Real.log (s_top - s)
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
      contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg)
    have hφ_hasDeriv : ∀ t : ℝ, HasDerivAt φ (Real.exp (-t)) t := fun t => by
      have hd1 : HasDerivAt (fun r : ℝ => -r) (-1) t := (hasDerivAt_id t).neg
      have hd2 : HasDerivAt (fun r : ℝ => Real.exp (-r)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t hd1
      have hd3 : HasDerivAt φ (0 - Real.exp (-t) * (-1)) t :=
        (hasDerivAt_const t s_top).sub hd2
      convert hd3 using 1; ring
    have hφ_deriv : ∀ t : ℝ, deriv φ t = Real.exp (-t) := fun t => (hφ_hasDeriv t).deriv
    have hφ_mono : Monotone φ := fun t₁ t₂ ht => by
      dsimp only [φ]; linarith [Real.exp_le_exp.mpr (neg_le_neg ht)]
    have hφ_mem : ∀ t : ℝ, φ t ∈ I_M := fun t => by
      rw [hIM_eq, mem_Iio]; dsimp only [φ]; linarith [Real.exp_pos (-t)]
    have hψ_φ : ∀ t : ℝ, ψ (φ t) = t := fun t => by
      dsimp only [ψ, φ]
      rw [show s_top - (s_top - Real.exp (-t)) = Real.exp (-t) by ring, Real.log_exp, neg_neg]
    have hφ_ψ : ∀ s ∈ I_M, φ (ψ s) = s := fun s hs => by
      rw [hIM_eq, mem_Iio] at hs
      dsimp only [φ, ψ]
      rw [neg_neg, Real.exp_log (sub_pos.mpr hs)]; ring
    have hψ_diff : DifferentiableOn ℝ ψ I_M := by
      rw [hIM_eq]
      intro s hs
      have hpos : s_top - s ≠ 0 := (sub_pos.mpr hs).ne'
      have hd : DifferentiableAt ℝ ψ s :=
        ((Real.differentiableAt_log hpos).comp s (differentiableAt_const s_top |>.sub differentiableAt_id)).neg
      exact hd.differentiableWithinAt
    have hψ_atBot : Tendsto ψ atBot atBot := by
      have h1 : Tendsto (fun s : ℝ => s_top - s) atBot atTop :=
        Filter.tendsto_atBot_atTop.mpr fun B => ⟨s_top - B, fun s hs => by linarith⟩
      exact Filter.tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp h1)
    have hφ_lip : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → ∃ K : ℝ≥0, LipschitzOnWith K φ (Icc t₁ t₂) := by
      intro t₁ t₂ _
      let K : ℝ≥0 := Real.toNNReal (Real.exp (-t₁))
      refine ⟨K, ?_⟩
      refine Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun t _ => (hφ_hasDeriv t).differentiableAt)
        (fun t ht => ?_) (convex_Icc t₁ t₂)
      rw [← NNReal.coe_le_coe, coe_nnnorm, hφ_deriv t, Real.norm_of_nonneg (Real.exp_pos (-t)).le,
        Real.coe_toNNReal _ (Real.exp_pos (-t₁)).le]
      exact Real.exp_le_exp.mpr (neg_le_neg ht.1)
    have hφ_atTop : Tendsto φ atTop (nhds s_top) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa only [φ, sub_zero] using tendsto_const_nhds.sub h1
    exact ⟨φ, ψ, hφ_cd, hφ_mono, fun t => by rw [hφ_deriv t]; exact Real.exp_pos (-t),
      hφ_mem, hψ_φ, hφ_ψ, hψ_diff, hψ_atBot, hφ_lip, Or.inr ⟨s_top, hstop_not, hφ_atTop⟩⟩
  · have hIM_univ : I_M = Set.univ := by
      ext s; simp only [mem_univ, iff_true]
      by_contra hs_not
      apply hbdd
      refine ⟨s, fun x hx => ?_⟩
      by_contra hnot_le
      exact hs_not (hIM_down (le_of_lt (not_le.mp hnot_le)) hx)
    refine ⟨id, id, contDiff_id, monotone_id, fun t => by simp,
      fun t => by rw [hIM_univ]; trivial, fun _ => rfl, fun _ _ => rfl,
      differentiable_id.differentiableOn, tendsto_id,
      fun t₁ t₂ _ => ⟨1, LipschitzWith.id.lipschitzOnWith⟩, Or.inl ⟨hIM_univ, rfl⟩⟩

set_option maxHeartbeats 1600000 in
/-- **Main Stage IVc Contradiction Theorem (`tip_mem_maxSyncDomain4`)**:
In any maximal 4D vacuum development `(M, dev)`, the synchronous tip `0 ∈ S.P` lies in the
maximal past-closed local isometry domain `maxSyncDomain4 S`. -/
theorem tip_mem_maxSyncDomain4.{u}
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    {dev : VacuumDevelopment4 M} (hmax_dev : IsMaximalVacuumDevelopment4 dev)
    {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M}
    {W : StrictlyOutflowingWindow4 dev R Λ Φ}
    {A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4}
    {D : SeeleyPeriodicBackgroundData4 dev R Λ Φ W A}
    {T : SynchronousTipVacuumData4 dev R Λ Φ W A D}
    (S : ThickenedSyncPatchData4 dev R Λ Φ W A D T) :
    (0 : SpacetimePt4) ∈ maxSyncDomain4 S := by
  classical
  by_contra h0_not
  have hmax := (syncPastLocalIsometry4_max hR hΛ S).1
  obtain ⟨L_or, hLor_symm, hLor_0, hLor_unit, hLor_e0, hLor_orient⟩ :=
    exists_orientEquiv4_on_U_max hR hΛ S
  obtain ⟨_, Q, _, _, hQ_open, hQ_pre, h0_Q, hQ_sub_P, hclQ_sub_P, hclQ_cpt, hsl_Q_old, hQ_trap⟩ :=
    exists_shrunk_gluing_patch_Q hR hΛ S
  let M' := GluedManifold4.{u} hR hΛ S Q
  let ι_M := gluingInl4.{u} hR hΛ S Q
  let ι_Q := gluingInr4.{u} hR hΛ S Q
  let htopo := gluedManifold4_topology_props hR hΛ S hQ_open hQ_pre h0_Q hQ_sub_P hsl_Q_old
  have hglue_eq : ∀ z : ↥Q, z.1 ∈ maxSyncDomain4 S → ι_Q z = ι_M (maxSyncMap4 S z.1) := htopo.1
  have hcross_iff : ∀ (m : M) (z : ↥Q),
      ι_M m = ι_Q z ↔ z.1 ∈ maxSyncDomain4 S ∧ maxSyncMap4 S z.1 = m := htopo.2.1
  have hInl_emb : Topology.IsOpenEmbedding ι_M := htopo.2.2.1
  have hInr_emb : Topology.IsOpenEmbedding ι_Q := htopo.2.2.2.1
  have : T2Space M' := htopo.2.2.2.2.1
  have : SecondCountableTopology M' := htopo.2.2.2.2.2.1
  have : ConnectedSpace M' := htopo.2.2.2.2.2.2
  let pushM := pushChartOpenEmb4 htopo.2.2.1 (Φ 0)
  let e_Q := syncPatchChart4 hQ_open h0_Q htopo.2.2.2.1 L_or
  have hpush_props : ∀ e : OpenPartialHomeomorph M SpacetimePt4,
      (pushM e).source = ι_M '' e.source ∧
      (pushM e).target = e.target ∧
      (∀ m : M, pushM e (ι_M m) = e m) ∧
      (∀ y : SpacetimePt4, (pushM e).symm y = ι_M (e.symm y)) :=
    fun e => pushChartOpenEmb4_props htopo.2.2.1 (Φ 0) e
  obtain ⟨heQ_src, heQ_tgt, heQ_apply, heQ_symm⟩ :=
    syncPatchChart4_props hQ_open h0_Q htopo.2.2.2.1 L_or
  obtain ⟨atlas', gChart', hatlas'_eq, _, hg_eQ, hg_pushM, hsmooth_g', hvac_g', htransform_g', hslice'⟩ :=
    gluedManifold4_atlas_metric_slice hR hΛ S h0_not hQ_open hQ_pre h0_Q hQ_sub_P hsl_Q_old
      hLor_symm hLor_unit hLor_orient
  obtain ⟨timeVec', hsmooth_tv', htimelike_tv', htransform_tv', htime_orient_emb,
    heQ_tv_e0, hpushM_tv_cross⟩ :=
    gluedManifold4_timeVec hR hΛ S hQ_open hQ_pre h0_Q hQ_sub_P hclQ_sub_P hclQ_cpt hsl_Q_old
      hLor_symm hLor_e0 hatlas'_eq hg_eQ hg_pushM htransform_g'
  have heQ_in_atlas : e_Q ∈ atlas'.charts := by
    rw [hatlas'_eq]; exact Or.inr (Set.mem_singleton e_Q)
  have hM'_cover : ∀ x : M', x ∈ Set.range ι_M ∨ x ∈ Set.range ι_Q := fun x =>
    Quotient.inductionOn' x fun r =>
      match r with
      | Sum.inl m => Or.inl ⟨m, rfl⟩
      | Sum.inr u => Or.inr ⟨u.down, rfl⟩
  -- Derivative chain rule for `L_or.symm : SpacetimePt4 → SpacetimePt4`:
  have hLor_symm_deriv : ∀ {f : ℝ → SpacetimePt4} {s : ℝ},
      (∀ α : Fin 4, DifferentiableAt ℝ (fun r => f r α) s) →
      ∀ μ : Fin 4,
        deriv (fun r => (L_or.symm (f r)) μ) s =
          ((jacMatrix4 (L_or.symm : SpacetimePt4 → SpacetimePt4) (f s)).mulVec
            (fun α => deriv (fun r => f r α) s)) μ := by
    intro f s hf μ
    have hlin : (fun r => (L_or.symm (f r)) μ) =
        fun r => ∑ α : Fin 4, (L_or.symm (basisE4 α) μ) * f r α := by
      funext r
      have hfr : f r = ∑ α : Fin 4, (f r α) • basisE4 α := by
        apply PiLp.ext; intro β
        rw [piLp_sum_apply, Finset.sum_eq_single β]
        · simp [basisE4, EuclideanSpace.single]
        · intro α _ hne; simp [basisE4, EuclideanSpace.single, Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ β)).elim
      conv_lhs => rw [hfr]
      rw [map_sum, piLp_sum_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
    have hjac_entry : ∀ α : Fin 4,
        jacMatrix4 (L_or.symm : SpacetimePt4 → SpacetimePt4) (f s) μ α =
          L_or.symm (basisE4 α) μ := fun α => by
      let L_clm : SpacetimePt4 →L[ℝ] ℝ :=
        (coordCLM4 μ).comp L_or.symm.toLinearIsometry.toContinuousLinearMap
      change fderiv ℝ (fun y : SpacetimePt4 => L_clm y) (f s) (basisE4 α) = _
      rw [L_clm.fderiv]; rfl
    rw [hlin]
    have hhd : HasDerivAt (fun r => ∑ α : Fin 4, (L_or.symm (basisE4 α) μ) * f r α)
        (∑ α : Fin 4, (L_or.symm (basisE4 α) μ) * deriv (fun r => f r α) s) s :=
      HasDerivAt.fun_sum fun α _ => ((hf α).hasDerivAt).const_mul (L_or.symm (basisE4 α) μ)
    rw [hhd.deriv]
    dsimp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun α _ => by rw [hjac_entry α]
  -- Helper A: Any segment of an `atlas'`-causal curve `Γ'` lying in `Set.range ι_Q` projects to `IsSyncFutureCausalSeg4 T.g_sync Q`:
  have hseg_in_Q : ∀ {Γ' : ℝ → M'},
      IsInextendibleCausalCurveAtlas4 atlas' gChart' timeVec' Γ' →
      ∀ {a b : ℝ}, a ≤ b → MapsTo Γ' (Icc a b) (Set.range ι_Q) →
        let σ : ℝ → SpacetimePt4 := fun s => L_or.symm (e_Q (Γ' s))
        IsSyncFutureCausalSeg4 T.g_sync Q a b σ ∧
        ∀ s ∈ Icc a b, ∃ hz : σ s ∈ Q, Γ' s = ι_Q ⟨σ s, hz⟩ := by
    intro Γ' hΓ' a b hab hmaps
    let σ : ℝ → SpacetimePt4 := fun s => L_or.symm (e_Q (Γ' s))
    have hmaps_src : MapsTo Γ' (Icc a b) e_Q.source := by rwa [heQ_src]
    have hpt : ∀ s ∈ Icc a b, ∃ hz : σ s ∈ Q, Γ' s = ι_Q ⟨σ s, hz⟩ := by
      intro s hs
      rcases hmaps hs with ⟨z, hzs⟩
      have hσs : σ s = z.1 := by
        dsimp only [σ]; rw [← hzs, heQ_apply z, L_or.symm_apply_apply]
      refine ⟨hσs ▸ z.2, ?_⟩
      rw [← hzs]; congr 1; exact Subtype.ext hσs.symm
    obtain ⟨K, hlip_eQ⟩ := hΓ'.locally_lipschitz e_Q heQ_in_atlas a b hab hmaps_src
    have hlip_σ : LipschitzOnWith (1 * K) σ (Icc a b) :=
      L_or.symm.isometry.lipschitzWith.comp_lipschitzOnWith hlip_eQ
    obtain ⟨hdiff_eQ, _⟩ := lipschitzOnWith_spacetimePt4_ftc hab hlip_eQ
    refine ⟨⟨hab, fun s hs => (hpt s hs).1, ⟨1 * K, hlip_σ⟩, ?_⟩, hpt⟩
    filter_upwards [hdiff_eQ, hΓ'.ae_future_causal e_Q heQ_in_atlas] with s hdiff hcas hs_ioo
    have hs_icc : s ∈ Icc a b := Ioo_subset_Icc_self hs_ioo
    have hs_src : Γ' s ∈ e_Q.source := hmaps_src hs_icc
    have hy_tgt : e_Q (Γ' s) ∈ e_Q.target := e_Q.map_source hs_src
    obtain ⟨hvQ_c, hvQ_t⟩ := hcas hs_src
    let v_Q : Fin 4 → ℝ := fun μ => deriv (fun r => e_Q (Γ' r) μ) s
    let v_σ : Fin 4 → ℝ := fun μ => deriv (fun r => σ r μ) s
    have hvσ_eq : v_σ = (jacMatrix4 (L_or.symm : SpacetimePt4 → SpacetimePt4) (e_Q (Γ' s))).mulVec v_Q := by
      ext μ; exact hLor_symm_deriv (fun α => ((hdiff hs_ioo).2 α).1) μ
    have hvσ_c : dotProduct v_σ ((T.g_sync (σ s)).mulVec v_σ) ≤ 0 := by
      have hq := pullbackSym2Field4_quad_eq T.g_sync (L_or.symm : SpacetimePt4 → SpacetimePt4) (e_Q (Γ' s)) v_Q
      dsimp only [σ, v_σ, v_Q] at hvσ_eq ⊢
      rwa [hvσ_eq, hq, ← hg_eQ]
    -- Use `lorentzian_same_future_causal_cone` on `(gChart' e_Q)` at `y := e_Q (Γ' s)` between `timeVec' e_Q y` and `basisE4 0`:
    have hlor_Q := (hvac_g' e_Q heQ_in_atlas).lorentzian
    obtain ⟨he0_tv, he0_self⟩ := heQ_tv_e0 (e_Q (Γ' s)) hy_tgt
    have htv_self := htimelike_tv' e_Q heQ_in_atlas (e_Q (Γ' s)) hy_tgt
    have hsym_Q := hlor_Q.symm (e_Q (Γ' s)) hy_tgt
    have htv_e0 : dotProduct (timeVec' e_Q (e_Q (Γ' s)))
        ((gChart' e_Q (e_Q (Γ' s))).mulVec (fun μ => (basisE4 0) μ)) < 0 := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsym_Q.eq]
      exact he0_tv
    have hvQ_e0 : dotProduct v_Q
        ((gChart' e_Q (e_Q (Γ' s))).mulVec (fun μ => (basisE4 0) μ)) < 0 :=
      (lorentzian_same_future_causal_cone hlor_Q hy_tgt htv_self
        (by linarith [he0_self]) htv_e0 hvQ_c).mp hvQ_t
    have hLe0 : (jacMatrix4 (L_or.symm : SpacetimePt4 → SpacetimePt4) (e_Q (Γ' s))).mulVec
        (fun μ => (basisE4 0) μ) = fun μ => (basisE4 0) μ := by
      rw [hLor_symm]; exact hLor_e0 (e_Q (Γ' s))
    have hpair_eq : dotProduct v_Q
        ((gChart' e_Q (e_Q (Γ' s))).mulVec (fun μ => (basisE4 0) μ)) = - (v_σ 0) := by
      rw [hg_eQ, pullbackSym2Field4_eq_matrix_mul]
      let J := jacMatrix4 (L_or.symm : SpacetimePt4 → SpacetimePt4) (e_Q (Γ' s))
      let G := T.g_sync (σ s)
      have hJe0 : J.mulVec (fun μ => (basisE4 0) μ) = fun μ => (basisE4 0) μ := hLe0
      change dotProduct v_Q ((Jᵀ * G * J).mulVec (fun μ => (basisE4 0) μ)) = - (v_σ 0)
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJe0,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← hvσ_eq]
      have hsync := T.hg_sync_sync (σ s) (S.hP_sub_sync (hQ_sub_P (hpt s hs_icc).1))
      have hGe0 : G.mulVec (fun μ => (basisE4 0) μ) = fun μ => G μ 0 := by
        ext μ; dsimp only [Matrix.mulVec, dotProduct]
        simp_rw [basisE4_apply]; rw [Fin.sum_univ_four]; simp
      rw [hGe0]
      dsimp only [G, dotProduct]
      rw [Fin.sum_univ_four, hsync.1,
        show T.g_sync (σ s) 1 0 = 0 from (hsync.2 0).2,
        show T.g_sync (σ s) 2 0 = 0 from (hsync.2 1).2,
        show T.g_sync (σ s) 3 0 = 0 from (hsync.2 2).2]
      ring
    rw [hpair_eq] at hvQ_e0
    exact ⟨hvσ_c, neg_neg_iff_pos.mp hvQ_e0⟩
  -- Helper B: `cauchy_property` on `M'` for `ι_M '' dev.cauchySlice`!
  let invM : M' → M := fun x =>
    if hx : x ∈ Set.range ι_M then Classical.choose hx else Φ 0
  have hinvM_inl : ∀ m : M, invM (ι_M m) = m := fun m => by
    have hr : ι_M m ∈ Set.range ι_M := ⟨m, rfl⟩
    dsimp only [invM]; simp only [hr, ↓reduceDIte]
    exact hInl_emb.injective (Classical.choose_spec hr)
  have hinl_invM : ∀ {x : M'}, x ∈ Set.range ι_M → ι_M (invM x) = x := fun {x} hx => by
    dsimp only [invM]; simp only [hx, ↓reduceDIte]
    exact Classical.choose_spec hx
  have hcauchy' : ∀ Γ' : ℝ → M',
      IsInextendibleCausalCurveAtlas4 atlas' gChart' timeVec' Γ' →
      ∃! s : ℝ, Γ' s ∈ ι_M '' dev.cauchySlice := by
    intro Γ' hΓ'
    let I_M : Set ℝ := Γ' ⁻¹' Set.range ι_M
    have hIM_open : IsOpen I_M := hInl_emb.isOpen_range.preimage hΓ'.continuous_γ
    have hIQ_open : IsOpen (Γ' ⁻¹' Set.range ι_Q) := hInr_emb.isOpen_range.preimage hΓ'.continuous_γ
    have hnot_IM_in_Q : ∀ {s : ℝ}, s ∉ I_M → Γ' s ∈ Set.range ι_Q := fun {s} hs => by
      rcases hM'_cover (Γ' s) with hM | hQ
      · exact (hs hM).elim
      · exact hQ
    -- Step B1: `I_M.Nonempty` (otherwise `Γ'` is trapped in `Q \ U_max` as `s → -∞` and converges in `M'`):
    have hIM_ne : I_M.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hall_not : ∀ s : ℝ, s ∉ I_M := fun s hs => by rw [hne] at hs; exact hs
      have hall_Q : ∀ s : ℝ, Γ' s ∈ Set.range ι_Q := fun s => hnot_IM_in_Q (hall_not s)
      let σ : ℝ → SpacetimePt4 := fun s => L_or.symm (e_Q (Γ' s))
      have htrap_pt : ∀ s ≤ (0 : ℝ), σ s ∈ Q ∧ σ s ∉ maxSyncDomain4 S := by
        intro s _
        obtain ⟨_, hpt⟩ := hseg_in_Q hΓ' (le_refl s) (fun r _ => hall_Q r)
        obtain ⟨hz, hΓs⟩ := hpt s ⟨le_rfl, le_rfl⟩
        refine ⟨hz, fun hz_max => hall_not s ?_⟩
        rw [mem_preimage, hΓs]
        change ι_Q ⟨σ s, hz⟩ ∈ Set.range ι_M
        rw [hglue_eq ⟨σ s, hz⟩ hz_max]
        exact ⟨maxSyncMap4 S (σ s), rfl⟩
      have htrap_seg : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → s₂ ≤ (0 : ℝ) →
          IsSyncFutureCausalSeg4 T.g_sync Q s₁ s₂ σ := fun s₁ s₂ hs₁₂ _ =>
        (hseg_in_Q hΓ' hs₁₂ (fun r _ => hall_Q r)).1
      obtain ⟨q_lim, hq_lim, hσ_tend⟩ := hQ_trap htrap_pt htrap_seg
      have hy_lim : L_or q_lim ∈ e_Q.target := by rw [heQ_tgt]; exact ⟨q_lim, hq_lim, rfl⟩
      have hL_tend : Tendsto (fun s => L_or (σ s)) atBot (nhds (L_or q_lim)) :=
        (L_or.continuous.tendsto q_lim).comp hσ_tend
      have heQ_tend : Tendsto (fun s => e_Q.symm (L_or (σ s))) atBot (nhds (e_Q.symm (L_or q_lim))) :=
        (e_Q.continuousOn_symm.continuousAt (e_Q.open_target.mem_nhds hy_lim)).tendsto.comp hL_tend
      have heq_Γ' : (fun s => e_Q.symm (L_or (σ s))) = Γ' := by
        funext s
        dsimp only [σ]
        rw [L_or.apply_symm_apply]
        have hs_src : Γ' s ∈ e_Q.source := by rw [heQ_src]; exact hall_Q s
        exact e_Q.left_inv hs_src
      rw [heq_Γ'] at heQ_tend
      exact hΓ'.past_inextendible ⟨e_Q.symm (L_or q_lim), heQ_tend⟩
    -- Step B2: `I_M` is downward-closed (`s₁ ≤ s₂ → s₂ ∈ I_M → s₁ ∈ I_M`):
    have hIM_down : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ → s₂ ∈ I_M → s₁ ∈ I_M := by
      intro s₁ s₂ hs₁₂ hs₂
      by_contra hs₁_not
      let A_sub : Set ℝ := Icc s₁ s₂ ∩ I_Mᶜ
      have hs₁_A : s₁ ∈ A_sub := ⟨⟨le_rfl, hs₁₂⟩, hs₁_not⟩
      have hA_bdd : BddAbove A_sub := ⟨s₂, fun _ h => h.1.2⟩
      have hA_cl : IsClosed A_sub := isClosed_Icc.inter hIM_open.isClosed_compl
      let s_star : ℝ := sSup A_sub
      have hstar_A : s_star ∈ A_sub := hA_cl.csSup_mem ⟨s₁, hs₁_A⟩ hA_bdd
      have hstar_lt : s_star < s₂ :=
        lt_of_le_of_ne hstar_A.1.2 (fun heq => hstar_A.2 (heq ▸ hs₂))
      have hstar_Q : s_star ∈ Γ' ⁻¹' Set.range ι_Q := hnot_IM_in_Q hstar_A.2
      obtain ⟨δ, hδ_pos, hball_Q⟩ := Metric.isOpen_iff.mp hIQ_open s_star hstar_Q
      let s' : ℝ := min s₂ (s_star + δ / 2)
      have hstar_lt_s' : s_star < s' := lt_min hstar_lt (by linarith)
      have hs'_le_s₂ : s' ≤ s₂ := min_le_left _ _
      have hs'_IM : s' ∈ I_M := by
        by_contra hs'_not
        have hs'_A : s' ∈ A_sub :=
          ⟨⟨le_trans hstar_A.1.1 hstar_lt_s'.le, hs'_le_s₂⟩, hs'_not⟩
        linarith [le_csSup hA_bdd hs'_A, hstar_lt_s']
      have hmaps_Q : MapsTo Γ' (Icc s_star s') (Set.range ι_Q) := by
        intro r hr
        apply hball_Q
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hr_le : r ≤ s_star + δ / 2 := le_trans hr.2 (min_le_right _ _)
        exact ⟨by linarith [hr.1, hδ_pos], by linarith [hr_le, hδ_pos]⟩
      let σ : ℝ → SpacetimePt4 := fun s => L_or.symm (e_Q (Γ' s))
      obtain ⟨hσ_seg_Q, hpt_Q⟩ := hseg_in_Q hΓ' hstar_lt_s'.le hmaps_Q
      have hσ_seg_P : IsSyncFutureCausalSeg4 T.g_sync S.P s_star s' σ :=
        ⟨hσ_seg_Q.le_ab, fun s hs => hQ_sub_P (hσ_seg_Q.maps_to s hs),
          hσ_seg_Q.lipschitz, hσ_seg_Q.ae_causal⟩
      have hsync_P : ∀ z ∈ S.P, T.g_sync z 0 0 = -1 ∧
          ∀ i : Fin 3, T.g_sync z 0 (spatialIdx4 i) = 0 ∧ T.g_sync z (spatialIdx4 i) 0 = 0 :=
        fun z hz => T.hg_sync_sync z (S.hP_sub_sync hz)
      have hsym_P : ∀ z ∈ S.P, (T.g_sync z).IsSymm :=
        fun z hz => T.hg_sync_vac.lorentzian.symm z (S.hP_sub_sync hz)
      have hnear_P : ∀ z ∈ S.P, matL1Norm4 (T.g_sync z - etaMat4) ≤ 1 / 100 :=
        fun z hz => T.hg_sync_near_mink z (S.hP_sub_sync hz)
      have hcont_P : ∀ i j : Fin 3, ContinuousOn (fun z => admSpatialBlock4 T.g_sync z i j) S.P :=
        fun i j => ((T.hg_sync_cd (spatialIdx4 i) (spatialIdx4 j)).continuousOn).mono S.hP_sub_sync
      obtain ⟨γ_u, hγu_curve, hγu_a, hγu_b, _, _⟩ :=
        exists_syncTimeCausalCurve4_of_futureCausalSeg hsync_P hsym_P hnear_P hcont_P hσ_seg_P
      obtain ⟨hz_star, hΓ_star⟩ := hpt_Q s_star ⟨le_rfl, hstar_lt_s'.le⟩
      obtain ⟨hz_s', hΓ_s'⟩ := hpt_Q s' ⟨hstar_lt_s'.le, le_rfl⟩
      rcases hs'_IM with ⟨m', hm'_eq⟩
      have hσs'_max : σ s' ∈ maxSyncDomain4 S :=
        ((hcross_iff m' ⟨σ s', hz_s'⟩).mp (hm'_eq.trans hΓ_s')).1
      have hub_lt : S.u_base < σ s_star 0 := by
        have hP := hQ_sub_P hz_star; rw [S.hP_def] at hP; exact hP.1
      have hend_max : mkSpacetimePt4 (σ s' 0) (γ_u (σ s' 0)) ∈ maxSyncDomain4 S := by
        rw [hγu_b, mkSpacetimePt4_eta]; exact hσs'_max
      have hstart_max : mkSpacetimePt4 (σ s_star 0) (γ_u (σ s_star 0)) ∈ maxSyncDomain4 S :=
        hmax.hpast_closed hub_lt hγu_curve.le_u hγu_curve hend_max
          (σ s_star 0) ⟨le_rfl, hγu_curve.le_u⟩
      rw [hγu_a, mkSpacetimePt4_eta] at hstart_max
      apply hstar_A.2
      rw [mem_preimage, hΓ_star]
      change ι_Q ⟨σ s_star, hz_star⟩ ∈ Set.range ι_M
      rw [hglue_eq ⟨σ s_star, hz_star⟩ hstart_max]
      exact ⟨maxSyncMap4 S (σ s_star), rfl⟩
    -- Step B3: Reparameterize `I_M` by `φ : ℝ → I_M` and pull `Γ'` back to an inextendible causal curve `γ : ℝ → M`:
    obtain ⟨φ, ψ, hφ_cd, hφ_mono, hφ_dpos, hφ_mem, hψ_φ, hφ_ψ, hψ_diff, hψ_atBot, hφ_lip, hφ_top⟩ :=
      exists_smooth_reparam_downward_open_real hIM_open hIM_ne hIM_down
    let γ : ℝ → M := fun t => invM (Γ' (φ t))
    have hι_γ : ∀ t : ℝ, ι_M (γ t) = Γ' (φ t) := fun t => hinl_invM (hφ_mem t)
    have hγ_cont : Continuous γ := by
      rw [hInl_emb.toIsInducing.continuous_iff]
      have heq : ι_M ∘ γ = Γ' ∘ φ := funext hι_γ
      rw [heq]; exact hΓ'.continuous_γ.comp hφ_cd.continuous
    have he_γ_eq : ∀ e : OpenPartialHomeomorph M SpacetimePt4, ∀ t : ℝ,
        e (γ t) = (pushM e) (Γ' (φ t)) := fun e t => by
      rw [← hι_γ t, (hpush_props e).2.2.1]
    have hγ_src_iff : ∀ e : OpenPartialHomeomorph M SpacetimePt4, ∀ t : ℝ,
        γ t ∈ e.source ↔ Γ' (φ t) ∈ (pushM e).source := fun e t => by
      rw [(hpush_props e).1, ← hι_γ t]
      exact ⟨fun h => ⟨γ t, h, rfl⟩, fun ⟨m, hm, heq⟩ => by rwa [hInl_emb.injective heq] at hm⟩
    have hγ_inext : IsInextendibleCausalCurveAtlas4 dev.atlas dev.gChart dev.timeVec γ := by
      refine ⟨hγ_cont, ?_, ?_, ?_, ?_⟩
      · -- `locally_lipschitz`:
        intro e he t₁ t₂ ht₁₂ hmaps_γ
        have hpush_e : pushM e ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e, he, rfl⟩
        have hmaps_Γ' : MapsTo Γ' (Icc (φ t₁) (φ t₂)) (pushM e).source := by
          intro s hs
          have hs_IM : s ∈ I_M := hIM_down hs.2 (hφ_mem t₂)
          have ht_icc : ψ s ∈ Icc t₁ t₂ := by
            refine ⟨?_, ?_⟩
            · by_contra hlt
              have h1 := hφ_mono (le_of_lt (not_le.mp hlt))
              rw [hφ_ψ s hs_IM] at h1
              have heq : φ t₁ = s := le_antisymm hs.1 h1
              have ht_eq : t₁ = ψ s := by rw [← heq, hψ_φ]
              linarith [not_le.mp hlt]
            · by_contra hgt
              have h1 := hφ_mono (le_of_lt (not_le.mp hgt))
              rw [hφ_ψ s hs_IM] at h1
              have heq : s = φ t₂ := le_antisymm hs.2 h1
              have ht_eq : ψ s = t₂ := by rw [heq, hψ_φ]
              linarith [not_le.mp hgt]
          have hγ_mem : γ (ψ s) ∈ e.source := hmaps_γ ht_icc
          rw [hγ_src_iff e (ψ s), hφ_ψ s hs_IM] at hγ_mem
          exact hγ_mem
        obtain ⟨K₁, hlip₁⟩ :=
          hΓ'.locally_lipschitz (pushM e) hpush_e (φ t₁) (φ t₂) (hφ_mono ht₁₂) hmaps_Γ'
        obtain ⟨K₂, hlip₂⟩ := hφ_lip t₁ t₂ ht₁₂
        have hcomp_lip : LipschitzOnWith (K₁ * K₂) (((pushM e) ∘ Γ') ∘ φ) (Icc t₁ t₂) :=
          hlip₁.comp hlip₂ (fun t ht => ⟨hφ_mono ht.1, hφ_mono ht.2⟩)
        have hfeq : e ∘ γ = ((pushM e) ∘ Γ') ∘ φ := funext (he_γ_eq e)
        rw [hfeq]; exact ⟨K₁ * K₂, hcomp_lip⟩
      · -- `ae_future_causal`:
        intro e he
        have hpush_e : pushM e ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e, he, rfl⟩
        let U_e : Set ℝ := Γ' ⁻¹' (pushM e).source
        have hUe_open : IsOpen U_e := (pushM e).open_source.preimage hΓ'.continuous_γ
        have hae_diff := ae_differentiableAt_on_open_of_locally_lipschitz4 hUe_open
          (f := (pushM e) ∘ Γ')
          (fun s₁ s₂ hs₁₂ hsub => hΓ'.locally_lipschitz (pushM e) hpush_e s₁ s₂ hs₁₂ hsub)
        let Good_s : Set ℝ :=
          {s : ℝ | (s ∈ U_e →
              DifferentiableAt ℝ ((pushM e) ∘ Γ') s ∧
              ∀ μ : Fin 4, DifferentiableAt ℝ (fun r => ((pushM e) ∘ Γ') r μ) s) ∧
            (Γ' s ∈ (pushM e).source →
              let v : Fin 4 → ℝ := fun μ => deriv (fun r => (pushM e) (Γ' r) μ) s
              dotProduct v ((gChart' (pushM e) ((pushM e) (Γ' s))).mulVec v) ≤ 0 ∧
              dotProduct v ((gChart' (pushM e) ((pushM e) (Γ' s))).mulVec
                (timeVec' (pushM e) ((pushM e) (Γ' s)))) < 0)}
        have hGood_ae : ∀ᵐ s : ℝ ∂volume, s ∈ Good_s := by
          filter_upwards [hae_diff, hΓ'.ae_future_causal (pushM e) hpush_e] with s h1 h2
          exact ⟨h1, h2⟩
        let Bad_s : Set ℝ := I_M \ Good_s
        have hBad_sub : Bad_s ⊆ I_M := Set.sdiff_subset
        have hBad_zero : volume Bad_s = 0 :=
          measure_mono_null (fun _ hx => hx.2) (ae_iff.mp hGood_ae)
        have hpre_eq : φ ⁻¹' Bad_s = ψ '' Bad_s := by
          ext t; constructor
          · intro ht; exact ⟨φ t, ht, hψ_φ t⟩
          · rintro ⟨s, hs, rfl⟩
            change φ (ψ s) ∈ Bad_s
            rwa [hφ_ψ s hs.1]
        have hpre_zero : volume (φ ⁻¹' Bad_s) = 0 := by
          rw [hpre_eq]
          exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
            volume (hψ_diff.mono hBad_sub) hBad_zero
        have hae_t : ∀ᵐ t : ℝ ∂volume, φ t ∈ Good_s := by
          rw [ae_iff]
          refine measure_mono_null (fun t (ht : ¬ φ t ∈ Good_s) => ?_) hpre_zero
          show φ t ∈ Bad_s
          exact ⟨hφ_mem t, ht⟩
        filter_upwards [hae_t] with t ht_good hγt_src
        have hs_src : Γ' (φ t) ∈ (pushM e).source := (hγ_src_iff e t).mp hγt_src
        have hcoord_diff := (ht_good.1 hs_src).2
        obtain ⟨hv_c, hv_tv'⟩ := ht_good.2 hs_src
        let c_φ : ℝ := deriv φ t
        have hc_pos : 0 < c_φ := hφ_dpos t
        let v_s : Fin 4 → ℝ := fun μ => deriv (fun r => (pushM e) (Γ' r) μ) (φ t)
        let v_t : Fin 4 → ℝ := fun μ => deriv (fun r => e (γ r) μ) t
        have hvt_eq : v_t = c_φ • v_s := by
          ext μ
          have hfn : (fun r => e (γ r) μ) = ((fun r => (pushM e) (Γ' r) μ) ∘ φ) :=
            funext fun r => congrFun (congrArg WithLp.ofLp (he_γ_eq e r)) μ
          have hcd_μ : DifferentiableAt ℝ (fun r => (pushM e) (Γ' r) μ) (φ t) := hcoord_diff μ
          dsimp only [v_t, v_s, c_φ, Pi.smul_apply, smul_eq_mul]
          rw [hfn, deriv_comp t hcd_μ (hφ_cd.differentiable (by simp) t), mul_comm]
        let y_e : SpacetimePt4 := e (γ t)
        have hye_tgt : y_e ∈ e.target := e.map_source hγt_src
        have hye_eq : (pushM e) (Γ' (φ t)) = y_e := (he_γ_eq e t).symm
        rw [hye_eq, hg_pushM e he y_e hye_tgt] at hv_c hv_tv'
        have hvt_c : dotProduct v_t ((dev.gChart e y_e).mulVec v_t) ≤ 0 := by
          rw [hvt_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc_pos)
            (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc_pos) hv_c)
        have hvt_tv' : dotProduct v_t ((dev.gChart e y_e).mulVec (timeVec' (pushM e) y_e)) < 0 := by
          rw [hvt_eq, smul_dotProduct, smul_eq_mul]
          exact mul_neg_of_pos_of_neg hc_pos hv_tv'
        have hlor_e := (dev.vacuum_g e he).lorentzian
        have hsym_e := hlor_e.symm y_e hye_tgt
        have htv'_self : dotProduct (timeVec' (pushM e) y_e)
            ((dev.gChart e y_e).mulVec (timeVec' (pushM e) y_e)) < 0 := by
          rw [← hg_pushM e he y_e hye_tgt]
          exact htimelike_tv' (pushM e) hpush_e y_e (by rwa [(hpush_props e).2.1])
        have htv_self := dev.timelike_timeVec e he y_e hye_tgt
        have htv'_tv : dotProduct (timeVec' (pushM e) y_e)
            ((dev.gChart e y_e).mulVec (dev.timeVec e y_e)) < 0 := by
          rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsym_e.eq]
          exact hpushM_tv_cross e he y_e hye_tgt
        have hvt_tv : dotProduct v_t ((dev.gChart e y_e).mulVec (dev.timeVec e y_e)) < 0 :=
          (lorentzian_same_future_causal_cone hlor_e hye_tgt htv'_self htv_self htv'_tv hvt_c).mp hvt_tv'
        exact ⟨hvt_c, hvt_tv⟩
      · -- `future_inextendible`:
        rintro ⟨q, hq_tend⟩
        have hι_tend : Tendsto (fun t => Γ' (φ t)) atTop (nhds (ι_M q)) := by
          have h1 := (hInl_emb.continuous.tendsto q).comp hq_tend
          have h2 : ι_M ∘ γ = fun t => Γ' (φ t) := funext hι_γ
          rwa [h2] at h1
        rcases hφ_top with ⟨_, rfl⟩ | ⟨s_top, hstop_not, hφ_tend_top⟩
        · exact hΓ'.future_inextendible ⟨ι_M q, hι_tend⟩
        · have hΓ_top : Tendsto (fun t => Γ' (φ t)) atTop (nhds (Γ' s_top)) :=
            (hΓ'.continuous_γ.tendsto s_top).comp hφ_tend_top
          have heq : Γ' s_top = ι_M q := tendsto_nhds_unique hΓ_top hι_tend
          exact hstop_not ⟨q, heq.symm⟩
      · -- `past_inextendible`:
        rintro ⟨q, hq_tend⟩
        have hι_tend : Tendsto (fun t => Γ' (φ t)) atBot (nhds (ι_M q)) := by
          have h1 := (hInl_emb.continuous.tendsto q).comp hq_tend
          have h2 : ι_M ∘ γ = fun t => Γ' (φ t) := funext hι_γ
          rwa [h2] at h1
        have hcomp_tend : Tendsto (fun s => Γ' (φ (ψ s))) atBot (nhds (ι_M q)) :=
          hι_tend.comp hψ_atBot
        obtain ⟨s₀, hs₀_IM⟩ := hIM_ne
        have hev : (fun s => Γ' (φ (ψ s))) =ᶠ[atBot] Γ' := by
          filter_upwards [Iic_mem_atBot s₀] with s hs
          rw [hφ_ψ s (hIM_down hs hs₀_IM)]
        exact hΓ'.past_inextendible ⟨ι_M q, hcomp_tend.congr' hev⟩
    -- Step B4: Transfer unique Cauchy slice intersection from `(M, dev, γ)` to `(M', Γ')`:
    obtain ⟨t₀, ht₀_mem, ht₀_uniq⟩ := dev.cauchy_property γ hγ_inext
    refine ⟨φ t₀, ⟨γ t₀, ht₀_mem, hι_γ t₀⟩, fun s hs_slice => ?_⟩
    rcases hs_slice with ⟨m, hm_slice, hms⟩
    have hs_IM : s ∈ I_M := ⟨m, hms⟩
    have hγ_ψ : γ (ψ s) = m := by
      apply hInl_emb.injective
      rw [hι_γ (ψ s), hφ_ψ s hs_IM, ← hms]
    have hψ_eq : ψ s = t₀ := ht₀_uniq (ψ s) (by dsimp only; rwa [hγ_ψ])
    rw [← hφ_ψ s hs_IM, hψ_eq]
  -- Assemble `dev' : VacuumDevelopment4 M'` and `IsTimeOrientedIsometricEmbedding4 dev dev' ι_M`:
  let dev' : VacuumDevelopment4 M' :=
    { atlas := atlas'
      gChart := gChart'
      timeVec := timeVec'
      cauchySlice := ι_M '' dev.cauchySlice
      smooth_g := hsmooth_g'
      vacuum_g := hvac_g'
      transform_g := htransform_g'
      smooth_timeVec := hsmooth_tv'
      timelike_timeVec := htimelike_tv'
      transform_timeVec := htransform_tv'
      spacelike_cauchySlice := hslice'
      cauchy_property := hcauchy' }
  have hemb : IsTimeOrientedIsometricEmbedding4 dev dev' ι_M := by
    refine ⟨hInl_emb, ?_, ?_, ?_, htime_orient_emb⟩
    · intro e he e' he'
      have hpush_e : pushM e ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e, he, rfl⟩
      have hfn : e' ∘ ι_M ∘ e.symm = e' ∘ (pushM e).symm := by
        funext y; dsimp only [Function.comp_apply]; rw [(hpush_props e).2.2.2]
      have hdom : e.symm ⁻¹' (ι_M ⁻¹' e'.source) ∩ e.target =
          (pushM e).symm ⁻¹' e'.source ∩ (pushM e).target := by
        ext y; simp only [mem_inter_iff, mem_preimage]
        rw [(hpush_props e).2.2.2, (hpush_props e).2.1]
      rw [hfn, hdom]
      exact atlas'.contDiff_transition (pushM e) hpush_e e' he'
    · intro e he e' he' x hx
      have hpush_e : pushM e ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e, he, rfl⟩
      have hfn : e' ∘ ι_M ∘ e.symm = e' ∘ (pushM e).symm := by
        funext y; dsimp only [Function.comp_apply]; rw [(hpush_props e).2.2.2]
      have hx_dom : x ∈ (pushM e).symm ⁻¹' e'.source ∩ (pushM e).target := by
        refine ⟨?_, by rw [(hpush_props e).2.1]; exact hx.2⟩
        rw [mem_preimage, (hpush_props e).2.2.2]; exact hx.1
      rw [hfn]
      exact atlas'.orient_transition (pushM e) hpush_e e' he' x hx_dom
    · intro e he e' he' x hx α β
      have hpush_e : pushM e ∈ atlas'.charts := by rw [hatlas'_eq]; exact Or.inl ⟨e, he, rfl⟩
      have hx_dom : x ∈ (pushM e).symm ⁻¹' e'.source ∩ (pushM e).target := by
        refine ⟨?_, by rw [(hpush_props e).2.1]; exact hx.2⟩
        rw [mem_preimage, (hpush_props e).2.2.2]; exact hx.1
      rw [← hg_pushM e he x hx.2]
      change gChart' (pushM e) x α β =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          gChart' e' (e' (ι_M (e.symm x))) μ ν *
            pderivE4 α (fun y => e' (ι_M (e.symm y)) μ) x *
            pderivE4 β (fun y => e' (ι_M (e.symm y)) ν) x
      have htr := htransform_g' (pushM e) hpush_e e' he' x hx_dom α β
      have hfn_eq : ∀ μ : Fin 4,
          (fun y => e' ((pushM e).symm y) μ) = (fun y => e' (ι_M (e.symm y)) μ) :=
        fun μ => funext fun y => by rw [(hpush_props e).2.2.2]
      rw [(hpush_props e).2.2.2] at htr
      simp_rw [hfn_eq] at htr
      exact htr
  have hsurj : Function.Surjective ι_M := hmax_dev M' dev' ι_M hemb rfl
  obtain ⟨m₀, hm₀_eq⟩ := hsurj (ι_Q ⟨0, h0_Q⟩)
  exact h0_not ((hcross_iff m₀ ⟨0, h0_Q⟩).mp hm₀_eq).1

/-- **Uniform Endpoint Continuation on Any `StrictlyOutflowingWindow4` (`strictly_outflowing_end_continuation`)**:
Combines Stages II–IV (`exists_normalGeodesicAnchorData4`,
`exists_seeley_periodic_background_near_tip`,
`exists_synchronous_vacuum_continuation_near_tip`,
`exists_thickenedSyncPatchData4`, and `tip_mem_maxSyncDomain4`) to show that `Φ(q)` converges
uniformly on `shrinkingCone4 R` as `q 0 → 0⁻` to `p := maxSyncMap4 S 0 ∈ M`. -/
theorem strictly_outflowing_end_continuation.{u} {Λ' : ℝ} (hΛ' : (2 : ℝ) ≤ Λ') :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ConnectedSpace M]
        (dev : VacuumDevelopment4 M),
        IsMaximalVacuumDevelopment4 dev →
        ∀ (R : ℝ) (_hR : 0 < R) (Φ : SpacetimePt4 → M)
          (_W : StrictlyOutflowingWindow4 dev R Λ' Φ),
          HasSmallLogDeformationAvg4 dev R Φ ε →
          ∃ p : M, ∀ O ∈ nhds p, ∃ a : ℝ, 0 < a ∧
            ∀ q ∈ shrinkingCone4 R, -a < q 0 → Φ q ∈ O := by
  obtain ⟨ε, hε_pos, _, hanchor⟩ := exists_normalGeodesicAnchorData4 hΛ'
  refine ⟨ε, hε_pos, ?_⟩
  intro M _ _ _ _ dev hmax_dev R hR Φ W hsmall
  obtain ⟨A⟩ := hanchor dev hR W.toShrinkingVacuumEndWindow4 hsmall
  obtain ⟨D⟩ := exists_seeley_periodic_background_near_tip dev hR hΛ' W A
  obtain ⟨T⟩ := exists_synchronous_vacuum_continuation_near_tip hΛ' D
  obtain ⟨S⟩ := exists_thickenedSyncPatchData4 dev hR hΛ' W A D T
  have h0_max : (0 : SpacetimePt4) ∈ maxSyncDomain4 S :=
    tip_mem_maxSyncDomain4 hmax_dev hR hΛ' S
  have hmax_iso := (syncPastLocalIsometry4_max hR hΛ' S).1
  let p : M := maxSyncMap4 S 0
  refine ⟨p, fun O hO => ?_⟩
  -- Build a compact (hence closed in `[T2Space M]`) neighborhood `K_M ∈ nhds p` with `K_M ⊆ O`:
  obtain ⟨e, he, hp_e⟩ := dev.atlas.covers p
  have hep_t : e p ∈ e.target := e.map_source hp_e
  have hsymm_cont : ContinuousAt e.symm (e p) :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hep_t)
  have hO_ep : e.symm ⁻¹' O ∩ e.target ∈ nhds (e p) :=
    Filter.inter_mem
      (hsymm_cont.eventually (by rwa [e.left_inv hp_e]))
      (e.open_target.mem_nhds hep_t)
  obtain ⟨r_b, hr_b_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hO_ep
  let r_half : ℝ := r_b / 2
  have hrh_pos : 0 < r_half := half_pos hr_b_pos
  have hcb_sub : Metric.closedBall (e p) r_half ⊆ e.symm ⁻¹' O ∩ e.target :=
    Subset.trans (Metric.closedBall_subset_ball (half_lt_self hr_b_pos)) hball_sub
  let K_M : Set M := e.symm '' Metric.closedBall (e p) r_half
  have hKM_sub_O : K_M ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩; exact (hcb_sub hy).1
  have hKM_cpt : IsCompact K_M :=
    (isCompact_closedBall (e p) r_half).image_of_continuousOn
      (e.continuousOn_symm.mono fun y hy => (hcb_sub hy).2)
  have hKM_closed : IsClosed K_M := hKM_cpt.isClosed
  have hKM_nhds : K_M ∈ nhds p := by
    have he_cont : ContinuousAt e p := e.continuousAt hp_e
    have hV_nhds : e.source ∩ e ⁻¹' Metric.ball (e p) r_half ∈ nhds p :=
      Filter.inter_mem (e.open_source.mem_nhds hp_e)
        (he_cont.eventually (Metric.ball_mem_nhds (e p) hrh_pos))
    refine Filter.mem_of_superset hV_nhds ?_
    rintro m ⟨hm_src, hm_ball⟩
    exact ⟨e m, Metric.ball_subset_closedBall hm_ball, e.left_inv hm_src⟩
  -- Pull `K_M ∈ nhds p` back along `maxSyncMap4 S` at `0 ∈ maxSyncDomain4 S` and apply `S.hlate_cone_in_P_old`:
  have hψ_cont_0 : ContinuousAt (maxSyncMap4 S) 0 :=
    (hmax_iso.continuousAt_and_any_chart h0_max).1
  have hU₀_nhds : maxSyncMap4 S ⁻¹' K_M ∈ nhds (0 : SpacetimePt4) :=
    hψ_cont_0.eventually hKM_nhds
  obtain ⟨a, ha_pos, ha_le_R, hlate⟩ := S.hlate_cone_in_P_old (maxSyncMap4 S ⁻¹' K_M) hU₀_nhds
  have hopen_in_KM : ∀ q' ∈ fullOpenCone4 a, Φ q' ∈ K_M := by
    intro q' hq'
    obtain ⟨z, ⟨hz_old, hz_KM⟩, hzq'⟩ := hlate q' hq'
    have hmap_eq : maxSyncMap4 S z = Φ q' := by
      rw [hmax_iso.heq_old z hz_old, hzq']
    rwa [mem_preimage, hmap_eq] at hz_KM
  refine ⟨a, ha_pos, fun q hq hqa => ?_⟩
  apply hKM_sub_O
  -- Radial spatial contraction `q_n ∈ fullOpenCone4 a ⊆ shrinkingCone4 R` converging to `q ∈ shrinkingCone4 R`:
  let q_seq : ℕ → SpacetimePt4 := fun n =>
    mkSpacetimePt4 (q 0) ((((n : ℝ) / ((n : ℝ) + 1))) • spatialPart4 q)
  have hqn_open : ∀ n : ℕ, q_seq n ∈ fullOpenCone4 a := fun n => by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hn_lt1 : (n : ℝ) / ((n : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    refine ⟨hqa, hq.2.1, ?_⟩
    change ‖(((n : ℝ) / ((n : ℝ) + 1))) • spatialPart4 q‖ < - q 0
    rw [norm_smul, Real.norm_of_nonneg hn_nn]
    calc ((n : ℝ) / ((n : ℝ) + 1)) * ‖spatialPart4 q‖
        ≤ ((n : ℝ) / ((n : ℝ) + 1)) * (- q 0) :=
          mul_le_mul_of_nonneg_left hq.2.2 hn_nn
      _ < 1 * (- q 0) :=
          mul_lt_mul_of_pos_right hn_lt1 (neg_pos.mpr hq.2.1)
      _ = - q 0 := one_mul _
  have hqn_cone : ∀ n : ℕ, q_seq n ∈ shrinkingCone4 R := fun n =>
    ⟨by change -R ≤ q 0; linarith [ha_le_R, hqa], hq.2.1, le_of_lt (hqn_open n).2.2⟩
  have hratio_tend : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
    have hfn : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) = 1 - 1 / ((n : ℝ) + 1) := fun n => by
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]; ring
    simp_rw [hfn]
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using tendsto_const_nhds.sub h1
  have hqn_tend : Tendsto q_seq atTop (nhds q) := by
    have hmk_eq : (fun r : ℝ => mkSpacetimePt4 (q 0) (r • spatialPart4 q)) =
        fun r => mkSpacetimePt4 (q 0) 0 + r • mkSpacetimePt4 0 (spatialPart4 q) := by
      funext r; ext μ; fin_cases μ <;> simp [mkSpacetimePt4, spatialPart4]
    have hmk_cont : Continuous (fun r : ℝ => mkSpacetimePt4 (q 0) (r • spatialPart4 q)) := by
      rw [hmk_eq]; exact continuous_const.add (continuous_id.smul continuous_const)
    have h1 := (hmk_cont.tendsto 1).comp hratio_tend
    rw [one_smul, mkSpacetimePt4_eta] at h1
    exact h1
  have hΦ_cont_cone : ContinuousOn Φ (shrinkingCone4 R) := by
    let W₀ := W.toShrinkingVacuumEndWindow4
    exact (W₀.chart.continuousOn_symm.mono W₀.cone_subset_target).congr
      fun w hw => W₀.eq_symm_on_target w (W₀.cone_subset_target hw)
  have hΦ_tend : Tendsto (Φ ∘ q_seq) atTop (nhds (Φ q)) :=
    (hΦ_cont_cone q hq).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      q_seq hqn_tend (Eventually.of_forall hqn_cone))
  exact hKM_closed.mem_of_tendsto hΦ_tend (Eventually.of_forall fun n => hopen_in_KM (q_seq n) (hqn_open n))

end TruthMines.VacuumShrinkingEndContinuation
end
end
