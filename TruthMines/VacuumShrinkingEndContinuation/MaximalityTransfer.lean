module

public import TruthMines.VacuumShrinkingEndContinuation.ThickenedSyncPatch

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


end TruthMines.VacuumShrinkingEndContinuation
end
end
