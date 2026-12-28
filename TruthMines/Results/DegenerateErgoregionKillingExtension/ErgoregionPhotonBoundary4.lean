module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.OpticalConvexity4

/-!
# One-Sided Boundary Kostant Transport, Optical Flow Slice `(S, q_opt)`, and Geodesic Convexity

Formalizes the first part of Subsection 4.3 (Radu Lemma 4.6 and the invariant null-Hessian
comparison `(4.52)–(4.55)`, `arXiv:2609.23872v3`, pages 40–42) for any maximal rotational extension
triple `(H, Z, Φ) ∈ ℱ` (`IsMaximalFamilyExt4 S P ε₀ H Z Φ`, `0 < ε₀`):

* **`3D` Pullback & `2D` Optical Warped Metric Calculus** (`christoffel3_pullbackMetric3_mulVec`,
  `covHessian3_pullbackMetric3_eq`, `exists_short_metric2_geodesic_bvp`,
  `opticalWarpedMetric3_null_pregeodesic`, `covHessian3_opticalWarpedMetric3_graph_eq`, and
  `null_hessian_invariant_modification3`):
  Establishes the diffeomorphism pullback laws for `3D` Christoffel symbols and covariant Hessians,
  the short `2D` geodesic boundary-value problem, the optical-to-`3D` null pre-geodesic lift
  `(4.50)`, the cubic graph second-derivative identity `(3.15)–(3.18)`, and the flow-invariant
  null-Hessian comparison `(4.55)`.
* **One-Sided Boundary Kostant Extension, Flow Slice `(S, q_opt)`, and Short `q_opt`-Geodesic
  Convexity** (`exists_smooth_local_diffeo3`, `exists_kostant_s_transport_extension4`, and
  `one_sided_graph_optical_flow_chart_and_convexity4`, Radu Lemma 4.6):
  Integrates the `20`-component Kostant transport ODE across a local semiconvex boundary graph
  `Σ = {s = v(x)}`, proves `Z̃`-flow invariance of `U_-` and `Σ`, constructs the `Z̃(q₀)^⊥_h`-tangent
  flow chart `(ϕ, y, s)` and smooth `2D` Riemannian optical metric `q_opt` with `dβ = 0` on
  `{s ≤ v_S(y)}`, and establishes short `q_opt`-geodesic convexity of `C = {s ≥ v_S(y)}`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4
open TruthMines.Core.Geometry.Lorentzian

/-! ### 1B. Smooth `3D` local inverse function theorem, one-sided Kostant transport, and Lemma 4.6 -/

/-- Smooth (`C^∞`) `3D` Inverse Function Theorem wrapper: if `Ψ : ℝ³ → ℝ³` is `C^∞` on an open
domain `U ∋ z₀` and `IsUnit (jacMatrix3 Ψ z₀).det`, then `Ψ` restricts to a `C^∞` diffeomorphism
between open neighborhoods `V_z ⊆ U` of `z₀` and `V_q` of `Ψ z₀` with non-singular Jacobian
everywhere on `V_z`. -/
lemma exists_smooth_local_diffeo3
    {U : Set Vec3} (hU : IsOpen U) {Ψ : Vec3 → Vec3}
    (hΨ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ z i) U)
    {z₀ : Vec3} (hz₀ : z₀ ∈ U) (hdet₀ : IsUnit (jacMatrix3 Ψ z₀).det) :
    ∃ (V_z V_q : Set Vec3) (Ψ_inv : Vec3 → Vec3),
      IsOpen V_z ∧ z₀ ∈ V_z ∧ V_z ⊆ U ∧
      IsOpen V_q ∧ Ψ z₀ ∈ V_q ∧
      MapsTo Ψ V_z V_q ∧ MapsTo Ψ_inv V_q V_z ∧
      (∀ z ∈ V_z, Ψ_inv (Ψ z) = z) ∧
      (∀ q ∈ V_q, Ψ (Ψ_inv q) = q) ∧
      (∀ z ∈ V_z, IsUnit (jacMatrix3 Ψ z).det) ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ_inv q i) V_q) := by
  have hΨ_cd_pi : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U := contDiffOn_pi.mpr hΨ_cd
  have hdet_cont : ContinuousOn (fun z => (jacMatrix3 Ψ z).det) U := by
    have hfn : (fun z => (jacMatrix3 Ψ z).det) =
        fun z => ∑ σ : Equiv.Perm (Fin 3),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 3, jacMatrix3 Ψ z (σ i) i := by
      ext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hfn]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun i _ =>
        (contDiffOn_jacMatrix3 hU hΨ_cd (σ i) i).continuousOn)
  let U_det : Set Vec3 := {z ∈ U | (jacMatrix3 Ψ z).det ≠ 0}
  have hU_det_open : IsOpen U_det :=
    hdet_cont.isOpen_inter_preimage hU (isOpen_ne (x := (0 : ℝ)))
  have hz₀_Udet : z₀ ∈ U_det := ⟨hz₀, isUnit_iff_ne_zero.mp hdet₀⟩
  have hfderiv_equiv : ∀ z ∈ U_det, ∃ L_eq : Vec3 ≃L[ℝ] Vec3,
      HasFDerivAt Ψ (L_eq : Vec3 →L[ℝ] Vec3) z := by
    intro z hz
    have huJ : IsUnit (jacMatrix3 Ψ z).det := isUnit_iff_ne_zero.mpr hz.2
    have hΨ_dz : DifferentiableAt ℝ Ψ z :=
      ((hΨ_cd_pi.contDiffAt (hU.mem_nhds hz.1)).of_le (by simp)).differentiableAt one_ne_zero
    have hfd_eq_mul : ∀ v : Vec3, fderiv ℝ Ψ z v = (jacMatrix3 Ψ z).mulVec v := by
      intro v; ext i
      have hci : HasFDerivAt (fun w => Ψ w i)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).comp
            (fderiv ℝ Ψ z)) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp
          z hΨ_dz.hasFDerivAt
      have hp : ∀ a : Fin 3, jacMatrix3 Ψ z i a = (fderiv ℝ Ψ z (basisVec3 a)) i := by
        intro a; unfold jacMatrix3 pderiv3; simp only [Matrix.of_apply]; rw [hci.fderiv]; rfl
      conv_lhs => rw [vec3_eq_sum_basisVec3 v]
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, ← hp, mul_comm]
    let e_lin : Vec3 ≃ₗ[ℝ] Vec3 :=
      LinearEquiv.ofLinearMap
        (Matrix.toLin' (jacMatrix3 Ψ z))
        (Matrix.toLin' (jacMatrix3 Ψ z)⁻¹)
        (LinearMap.ext fun v => by
          change (jacMatrix3 Ψ z).mulVec ((jacMatrix3 Ψ z)⁻¹.mulVec v) = v
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huJ, Matrix.one_mulVec])
        (LinearMap.ext fun v => by
          change (jacMatrix3 Ψ z)⁻¹.mulVec ((jacMatrix3 Ψ z).mulVec v) = v
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huJ, Matrix.one_mulVec])
    let L_eq : Vec3 ≃L[ℝ] Vec3 := e_lin.toContinuousLinearEquiv
    refine ⟨L_eq, ?_⟩
    have hclm : (L_eq : Vec3 →L[ℝ] Vec3) = fderiv ℝ Ψ z := by
      ext v i
      rw [hfd_eq_mul v]
      rfl
    rw [hclm]
    exact hΨ_dz.hasFDerivAt
  obtain ⟨L₀, hΨ_hd₀⟩ := hfderiv_equiv z₀ hz₀_Udet
  have hΨ_at₀ : ContDiffAt ℝ (⊤ : ℕ∞) Ψ z₀ := hΨ_cd_pi.contDiffAt (hU.mem_nhds hz₀)
  let e := hΨ_at₀.toOpenPartialHomeomorph Ψ hΨ_hd₀ (by simp)
  have he_coe : (e : Vec3 → Vec3) = Ψ :=
    hΨ_at₀.toOpenPartialHomeomorph_coe hΨ_hd₀ (by simp)
  have hz₀_src : z₀ ∈ e.source :=
    hΨ_at₀.mem_toOpenPartialHomeomorph_source hΨ_hd₀ (by simp)
  have hq₀_tgt : Ψ z₀ ∈ e.target :=
    hΨ_at₀.image_mem_toOpenPartialHomeomorph_target hΨ_hd₀ (by simp)
  let V_q : Set Vec3 := e.target ∩ e.symm ⁻¹' (e.source ∩ U_det)
  have hVq_open : IsOpen V_q :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (e.open_source.inter hU_det_open)
  have hq₀_Vq : Ψ z₀ ∈ V_q := by
    refine ⟨hq₀_tgt, ?_⟩
    change e.symm (Ψ z₀) ∈ e.source ∩ U_det
    have hsym0 : e.symm (Ψ z₀) = z₀ := by
      rw [← he_coe]; exact e.left_inv hz₀_src
    rw [hsym0]; exact ⟨hz₀_src, hz₀_Udet⟩
  let V_z : Set Vec3 := (e.source ∩ U_det) ∩ e ⁻¹' V_q
  have hVz_open : IsOpen V_z :=
    (e.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (e.open_source.inter hU_det_open) hVq_open
  have hz₀_Vz : z₀ ∈ V_z := by
    refine ⟨⟨hz₀_src, hz₀_Udet⟩, ?_⟩
    change e z₀ ∈ V_q; rw [he_coe]; exact hq₀_Vq
  have hVz_sub_U : V_z ⊆ U := fun _ hz => hz.1.2.1
  have hmaps_Ψ : MapsTo Ψ V_z V_q := by
    intro z hz; rw [← he_coe]; exact hz.2
  have hmaps_inv : MapsTo e.symm V_q V_z := by
    intro q hq
    refine ⟨hq.2, ?_⟩
    change e (e.symm q) ∈ V_q
    rw [e.right_inv hq.1]; exact hq
  have hleft : ∀ z ∈ V_z, e.symm (Ψ z) = z := by
    intro z hz; rw [← he_coe]; exact e.left_inv hz.1.1
  have hright : ∀ q ∈ V_q, Ψ (e.symm q) = q := by
    intro q hq; rw [← he_coe]; exact e.right_inv hq.1
  have hdet_Vz : ∀ z ∈ V_z, IsUnit (jacMatrix3 Ψ z).det :=
    fun z hz => isUnit_iff_ne_zero.mpr hz.1.2.2
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) e.symm V_q := by
    intro q hq
    let z := e.symm q
    have hz_Vz : z ∈ V_z := hmaps_inv hq
    obtain ⟨L_z, hΨ_hdz⟩ := hfderiv_equiv z hz_Vz.1.2
    have hΨ_atz : ContDiffAt ℝ (⊤ : ℕ∞) Ψ z := hΨ_cd_pi.contDiffAt (hU.mem_nhds hz_Vz.1.2.1)
    let e_z := hΨ_atz.toOpenPartialHomeomorph Ψ hΨ_hdz (by simp)
    have hez_coe : (e_z : Vec3 → Vec3) = Ψ :=
      hΨ_atz.toOpenPartialHomeomorph_coe hΨ_hdz (by simp)
    have hz_ez_src : z ∈ e_z.source :=
      hΨ_atz.mem_toOpenPartialHomeomorph_source hΨ_hdz (by simp)
    have hΨz_eq : Ψ z = q := hright q hq
    have hq_ez_tgt : q ∈ e_z.target := by
      rw [← hΨz_eq]
      exact hΨ_atz.image_mem_toOpenPartialHomeomorph_target hΨ_hdz (by simp)
    have hloc_cd : ContDiffAt ℝ (⊤ : ℕ∞) e_z.symm q := by
      rw [← hΨz_eq]
      exact hΨ_atz.to_localInverse hΨ_hdz (by simp)
    have hnhds : V_q ∩ (e_z.target ∩ e_z.symm ⁻¹' V_z) ∈ 𝓝 q := by
      have hopen_ez : IsOpen (e_z.target ∩ e_z.symm ⁻¹' V_z) :=
        e_z.continuousOn_symm.isOpen_inter_preimage e_z.open_target hVz_open
      have hmem_ez : q ∈ e_z.target ∩ e_z.symm ⁻¹' V_z := by
        refine ⟨hq_ez_tgt, ?_⟩
        change e_z.symm q ∈ V_z
        have heq_z : e_z.symm q = z := by
          rw [← hΨz_eq, ← hez_coe]; exact e_z.left_inv hz_ez_src
        rw [heq_z]; exact hz_Vz
      exact (hVq_open.inter hopen_ez).mem_nhds ⟨hq, hmem_ez⟩
    have hev : e.symm =ᶠ[𝓝 q] e_z.symm := by
      filter_upwards [hnhds] with y ⟨hy_Vq, hy_ez_tgt, hy_ez_Vz⟩
      have h1 : e (e.symm y) = y := e.right_inv hy_Vq.1
      have h2 : e (e_z.symm y) = y := by
        rw [he_coe, ← hez_coe]; exact e_z.right_inv hy_ez_tgt
      exact e.injOn (hmaps_inv hy_Vq).1.1 hy_ez_Vz.1.1 (h1.trans h2.symm)
    exact (hloc_cd.congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨V_z, V_q, e.symm, hVz_open, hz₀_Vz, hVz_sub_U, hVq_open, hq₀_Vq,
    hmaps_Ψ, hmaps_inv, hleft, hright, hdet_Vz, fun i => ?_⟩
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff).comp_contDiffOn
    hinv_cd

/-- Local affine box `φ_L(x, s) = q₀ + L (x, s)` (`(x, s) ∈ B₂(0, ρ_x) × (-δ_s, δ_s)`) in which
`Σ = {s = v(x)} ⊆ frontier H` is a Lipschitz semiconvex boundary graph with exterior side
`U_- = {s < v(x)} ⊆ extDomain3 S P H`. -/
structure IsOneSidedSemiconvexGraphBox4
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S)
    (H : Set Vec3) (q₀ : Vec3) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (ρ_x δ_s C' K_lip : ℝ) (v : Vec2 → ℝ) : Prop where
  det_unit : IsUnit L.det
  ρ_pos : 0 < ρ_x
  δ_pos : 0 < δ_s
  C'_nonneg : 0 ≤ C'
  K_pos : 0 < K_lip
  box_in_erg : ∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Ioo (-δ_s) δ_s,
    q₀ + L.mulVec (splitVec3 x s) ∈ S.openErgoregion3 \ closure P.C_minus
  v_zero : v 0 = 0
  v_abs_le : ∀ x ∈ euclidBall2 0 ρ_x, |v x| ≤ δ_s / 2
  v_lip : ∀ x ∈ euclidBall2 0 ρ_x, ∀ y ∈ euclidBall2 0 ρ_x,
    |v y - v x| ≤ K_lip * euclidNorm2 (y - x)
  v_semiconvex : ConvexOn ℝ (euclidBall2 0 ρ_x) (fun x => v x + C' * euclidSqFin 2 x)
  under_in_ext : ∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Ioo (-δ_s) δ_s,
    s < v x → q₀ + L.mulVec (splitVec3 x s) ∈ extDomain3 S P H
  graph_in_frontier : ∀ x ∈ euclidBall2 0 ρ_x,
    q₀ + L.mulVec (splitVec3 x (v x)) ∈ frontier H

/-- Pack a `20`-component `KillJet4` together with `(x : Vec2, s : ℝ)` into `Fin 23 → ℝ`. -/
private def pack23 (x : Vec2) (s : ℝ) (J : KillJet4) : Fin 23 → ℝ :=
  fun k =>
    if k.1 = 0 then x 0
    else if k.1 = 1 then x 1
    else if k.1 = 2 then s
    else if h4 : k.1 < 7 then J.1 ⟨k.1 - 3, by omega⟩
    else J.2 ⟨(k.1 - 7) / 4, by omega⟩ ⟨(k.1 - 7) % 4, by omega⟩

private def unpackX23 (z : Fin 23 → ℝ) : Vec2 := ![z 0, z 1]

private def unpackS23 (z : Fin 23 → ℝ) : ℝ := z 2

private def unpackJet23 (z : Fin 23 → ℝ) : KillJet4 :=
  (fun b : Fin 4 => z ⟨b.1 + 3, by omega⟩,
   fun a b : Fin 4 => z ⟨7 + 4 * a.1 + b.1, by omega⟩)

private lemma unpack_pack23 (x : Vec2) (s : ℝ) (J : KillJet4) :
    unpackX23 (pack23 x s J) = x ∧
    unpackS23 (pack23 x s J) = s ∧
    unpackJet23 (pack23 x s J) = J := by
  refine ⟨?_, rfl, ?_⟩
  · ext a; fin_cases a <;> rfl
  · refine Prod.ext ?_ ?_
    · ext b; fin_cases b <;> rfl
    · ext a b; fin_cases a <;> fin_cases b <;> rfl

/-- Integrate the `20`-component linear Kostant transport ODE `(4.45)` in `s` from `{s = s_-} ⊆ U_-`
across a one-sided semiconvex boundary graph `Σ = {s = v(x)}`, producing a `C^∞` jet field
`J_tilde : Vec2 → ℝ → KillJet4` on a shrunk box `B₂(0, ρ₁) × (-δ₁, δ₁)` (`|v x| ≤ δ₁ / 3`) that
agrees with `killingJetSlice3 S Z (φ_L(x, s))` on `{s < v(x)}`. -/
lemma exists_kostant_s_transport_extension4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} {L : Matrix (Fin 3) (Fin 3) ℝ} {ρ_x δ_s C' K_lip : ℝ} {v : Vec2 → ℝ}
    (hbox : IsOneSidedSemiconvexGraphBox4 S P H q₀ L ρ_x δ_s C' K_lip v) :
    ∃ (ρ₁ δ₁ : ℝ) (J_tilde : Vec2 → ℝ → KillJet4),
      0 < ρ₁ ∧ ρ₁ < ρ_x ∧ 0 < δ₁ ∧ δ₁ < δ_s ∧
      (∀ x ∈ euclidBall2 0 ρ₁, |v x| ≤ δ₁ / 3) ∧
      (∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec2 × ℝ => (J_tilde p.1 p.2).1 b)
        (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁)) ∧
      (∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec2 × ℝ => (J_tilde p.1 p.2).2 a b)
        (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁)) ∧
      (∀ x ∈ euclidBall2 0 ρ₁, ∀ s ∈ Ioo (-δ₁) δ₁,
        (∀ b : Fin 4,
          HasDerivAt (fun r => (J_tilde x r).1 b)
            ((kostantTransportOp4 S.g
              (spacetimePoint4 0 (q₀ + L.mulVec (splitVec3 x s)))
              (spacetimePoint4 0 (L.mulVec ![0, 0, 1]))
              (J_tilde x s)).1 b) s) ∧
        (∀ a b : Fin 4,
          HasDerivAt (fun r => (J_tilde x r).2 a b)
            ((kostantTransportOp4 S.g
              (spacetimePoint4 0 (q₀ + L.mulVec (splitVec3 x s)))
              (spacetimePoint4 0 (L.mulVec ![0, 0, 1]))
              (J_tilde x s)).2 a b) s)) ∧
      (∀ x ∈ euclidBall2 0 ρ₁, ∀ s ∈ Ioo (-δ₁) (v x),
        J_tilde x s = killingJetSlice3 S Z (q₀ + L.mulVec (splitVec3 x s))) := by
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hUΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hdet_ne_Ω : ∀ y ∈ stationaryCylinder4 S.Ω₃, (S.g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hgΩ.lorentzian y hy).det_neg
  let φ_L : Vec2 → ℝ → Vec3 := fun x s => q₀ + L.mulVec (splitVec3 x s)
  let v_dir : Vec4 := spacetimePoint4 0 (L.mulVec ![0, 0, 1])
  let δ₁ : ℝ := δ_s / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hbox.δ_pos
  have hδ₁_lt : δ₁ < δ_s := half_lt_self hbox.δ_pos
  let ρ₁ : ℝ := min (ρ_x / 3) (δ₁ / (6 * (K_lip + 1)))
  have hK1_pos : 0 < 6 * (K_lip + 1) := by linarith [hbox.K_pos]
  have hρ₁_pos : 0 < ρ₁ := lt_min (by linarith [hbox.ρ_pos]) (div_pos hδ₁_pos hK1_pos)
  have h2ρ₁_lt : 2 * ρ₁ < ρ_x := by
    have hle : ρ₁ ≤ ρ_x / 3 := min_le_left _ _
    linarith [hbox.ρ_pos]
  have hρ₁_lt : ρ₁ < ρ_x := by linarith [hρ₁_pos, h2ρ₁_lt]
  have h2ρ₁_pos : 0 < 2 * ρ₁ := by linarith [hρ₁_pos]
  have hv_le_2ρ₁ : ∀ x ∈ euclidBall2 0 (2 * ρ₁), |v x| ≤ δ₁ / 3 := by
    intro x hx
    have hx_ρ : x ∈ euclidBall2 0 ρ_x := by
      rw [mem_euclidBall2_iff_norm h2ρ₁_pos] at hx
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]
      linarith
    have h0_mem : (0 : Vec2) ∈ euclidBall2 0 ρ_x :=
      ⟨hbox.ρ_pos, by rw [sub_zero, euclidSq2_zero]; exact sq_pos_of_pos hbox.ρ_pos⟩
    have hlip := hbox.v_lip 0 h0_mem x hx_ρ
    rw [hbox.v_zero, sub_zero, sub_zero] at hlip
    have hnx : euclidNorm2 x < 2 * ρ₁ := by
      have := (mem_euclidBall2_iff_norm h2ρ₁_pos).mp hx
      simpa [sub_zero] using this
    have hle2 : ρ₁ ≤ δ₁ / (6 * (K_lip + 1)) := min_le_right _ _
    have hKp1_pos : 0 < K_lip + 1 := by linarith [hbox.K_pos]
    have h1 : K_lip * (2 * ρ₁) ≤ (K_lip + 1) * (2 * (δ₁ / (6 * (K_lip + 1)))) := by
      nlinarith [hbox.K_pos, hρ₁_pos, hle2]
    have h2 : (K_lip + 1) * (2 * (δ₁ / (6 * (K_lip + 1)))) = δ₁ / 3 := by
      field_simp [ne_of_gt hKp1_pos]; ring
    calc |v x| ≤ K_lip * euclidNorm2 x := hlip
      _ ≤ K_lip * (2 * ρ₁) := mul_le_mul_of_nonneg_left (le_of_lt hnx) (le_of_lt hbox.K_pos)
      _ ≤ δ₁ / 3 := by linarith
  let s_min : ℝ := -(2 * δ₁ / 3)
  have hs_min_Ioo : s_min ∈ Ioo (-δ₁) (-δ₁ / 2) := by
    dsimp [s_min]; constructor <;> linarith
  have hs_min_lt_v : ∀ x ∈ euclidBall2 0 (2 * ρ₁), s_min < v x := by
    intro x hx
    have habs := (abs_le.mp (hv_le_2ρ₁ x hx)).1
    dsimp [s_min]; linarith
  let U_23 : Set (Fin 23 → ℝ) :=
    {z | unpackX23 z ∈ euclidBall2 0 ρ_x ∧ unpackS23 z ∈ Ioo (-δ_s) δ_s}
  have hcont_X23 : Continuous unpackX23 :=
    continuous_pi fun a => by fin_cases a <;> exact continuous_apply _
  have hcont_S23 : Continuous unpackS23 := continuous_apply 2
  have hU23_open : IsOpen U_23 :=
    ((isOpen_euclidBall2 0 ρ_x).preimage hcont_X23).inter (isOpen_Ioo.preimage hcont_S23)
  let pt4_23 : (Fin 23 → ℝ) → Vec4 :=
    fun z => spacetimePoint4 0 (φ_L (unpackX23 z) (unpackS23 z))
  have hpt4_23_cd : ContDiff ℝ (⊤ : ℕ∞) pt4_23 := by
    have hsplit_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Fin 23 → ℝ => splitVec3 (unpackX23 z) (unpackS23 z)) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ) 0).contDiff
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ) 1).contDiff
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ) 2).contDiff
    have hL_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec3 => q₀ + L.mulVec w) := by
      refine contDiff_const.add (contDiff_pi.mpr fun i => ?_)
      have hfn : (fun w : Vec3 => (L.mulVec w) i) =
          fun w : Vec3 => ∑ j : Fin 3, L i j * coordCLM3 j w := by
        ext w; simp [Matrix.mulVec, dotProduct, coordCLM3]
      rw [hfn]
      exact ContDiff.sum fun j _ => contDiff_const.mul (coordCLM3 j).contDiff
    exact contDiff_spacetimePoint4.comp (contDiff_const.prodMk (hL_cd.comp hsplit_cd))
  have hmaps_23_Ω : MapsTo pt4_23 U_23 (stationaryCylinder4 S.Ω₃) := by
    intro z ⟨hx, hs⟩
    exact (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr
      (S.Q_sub_Ω₃ (hbox.box_in_erg (unpackX23 z) hx (unpackS23 z) hs).1.1)
  let F_23 : (Fin 23 → ℝ) → (Fin 23 → ℝ) :=
    fun z => pack23 0 1 (kostantTransportOp4 S.g (pt4_23 z) v_dir (unpackJet23 z))
  have hF23_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_23 U_23 := by
    have hchr : ∀ τ u b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel4 S.g (pt4_23 z) τ u b) U_23 :=
      fun τ u b =>
        (contDiffOn_christoffel4 hUΩ_open hgΩ.smooth hdet_ne_Ω τ u b).comp
          hpt4_23_cd.contDiffOn hmaps_23_Ω
    have hriem : ∀ b a u s : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemannLow4 S.g (pt4_23 z) b a u s) U_23 :=
      fun b a u s =>
        ContDiffOn.sum fun k _ =>
          ((hgΩ.smooth b k).comp hpt4_23_cd.contDiffOn hmaps_23_Ω).mul
            ((contDiffOn_riemann4 hUΩ_open hgΩ.smooth hdet_ne_Ω k a u s).comp
              hpt4_23_cd.contDiffOn hmaps_23_Ω)
    have hinv : ∀ s p : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (S.g (pt4_23 z))⁻¹ s p) U_23 := by
      intro s p z hz
      have hy : pt4_23 z ∈ stationaryCylinder4 S.Ω₃ := hmaps_23_Ω hz
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (S.g y)⁻¹ s p) (pt4_23 z) :=
        contDiffAt_matrix_inv_entry4
          (fun i j => (hgΩ.smooth i j).contDiffAt (hUΩ_open.mem_nhds hy))
          (hdet_ne_Ω _ hy) s p
      exact (h1.comp z hpt4_23_cd.contDiffAt).contDiffWithinAt
    have hJ1 : ∀ b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 23 → ℝ => (unpackJet23 z).1 b) U_23 :=
      fun b => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ)
        ⟨b.1 + 3, by omega⟩).contDiff).contDiffOn
    have hJ2 : ∀ a b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 23 → ℝ => (unpackJet23 z).2 a b) U_23 :=
      fun a b => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ)
        ⟨7 + 4 * a.1 + b.1, by omega⟩).contDiff).contDiffOn
    have hkop1 : ∀ b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => (kostantTransportOp4 S.g (pt4_23 z) v_dir (unpackJet23 z)).1 b) U_23 := by
      intro b; unfold kostantTransportOp4; dsimp only
      exact ContDiffOn.sum fun u _ =>
        (contDiffOn_const (c := v_dir u)).mul
          ((hJ2 u b).add (ContDiffOn.sum fun τ _ => (hchr τ u b).mul (hJ1 τ)))
    have hkop2 : ∀ a b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => (kostantTransportOp4 S.g (pt4_23 z) v_dir (unpackJet23 z)).2 a b) U_23 := by
      intro a b; unfold kostantTransportOp4; dsimp only
      exact ContDiffOn.sum fun u _ =>
        (contDiffOn_const (c := v_dir u)).mul
          ((ContDiffOn.sum fun τ _ => ((hchr τ u a).mul (hJ2 τ b)).add ((hchr τ u b).mul (hJ2 a τ))).add
           (ContDiffOn.sum fun p _ =>
             (ContDiffOn.sum fun s _ => (hriem b a u s).mul (hinv s p)).mul (hJ1 p)))
    rw [contDiffOn_pi]
    intro k
    simp only [F_23, pack23]
    split_ifs with h0 h1 h2 h4
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hkop1 _
    · exact hkop2 _ _
  let B_init : Set Vec2 := euclidBall2 0 (2 * ρ₁)
  let K_x : Set Vec2 := euclidClosedBall2 0 (3 * ρ₁ / 2)
  have hKx_cpt : IsCompact K_x := isCompact_euclidClosedBall2 0 (3 * ρ₁ / 2)
  have hKx_sub_Binit : K_x ⊆ B_init := by
    intro x hx
    refine ⟨h2ρ₁_pos, ?_⟩
    have hle : euclidSqFin 2 (x - 0) ≤ (3 * ρ₁ / 2) ^ 2 := hx
    nlinarith [hρ₁_pos]
  have hBinit_sub_ρ : B_init ⊆ euclidBall2 0 ρ_x := by
    intro x hx
    rw [mem_euclidBall2_iff_norm h2ρ₁_pos] at hx
    rw [mem_euclidBall2_iff_norm hbox.ρ_pos]
    linarith
  have hUW_open : IsOpen (stationaryCylinder4 (extDomain3 S P H)) :=
    isOpen_stationaryCylinder4 hadm.W_open
  have hUW_sub_Ω : stationaryCylinder4 (extDomain3 S P H) ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => S.Q_sub_Ω₃ (hadm.W_sub_Q hx)
  have hgW : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 (extDomain3 S P H)) :=
    { open_domain := hUW_open
      smooth := fun a b => (hgΩ.smooth a b).mono hUW_sub_Ω
      lorentzian := fun z hz => hgΩ.lorentzian z (hUW_sub_Ω hz) }
  have hJ_UW_cd := contDiffOn_killingJet4 hgW hpflow.killing
  let φ_smin4 : Vec2 → Vec4 := fun x => spacetimePoint4 0 (φ_L x s_min)
  have hφ_smin4_cd : ContDiff ℝ (⊤ : ℕ∞) φ_smin4 := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec2 => splitVec3 x s_min) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (coordCLM2 0).contDiff
      · exact (coordCLM2 1).contDiff
      · exact contDiff_const
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec3 => q₀ + L.mulVec w) := by
      refine contDiff_const.add (contDiff_pi.mpr fun i => ?_)
      have hfn : (fun w : Vec3 => (L.mulVec w) i) =
          fun w : Vec3 => ∑ j : Fin 3, L i j * coordCLM3 j w := by
        ext w; simp [Matrix.mulVec, dotProduct, coordCLM3]
      rw [hfn]
      exact ContDiff.sum fun j _ => contDiff_const.mul (coordCLM3 j).contDiff
    exact contDiff_spacetimePoint4.comp (contDiff_const.prodMk (h2.comp h1))
  have hmaps_smin : MapsTo φ_smin4 B_init (stationaryCylinder4 (extDomain3 S P H)) := by
    intro x hx
    refine (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr ?_
    exact hbox.under_in_ext x (hBinit_sub_ρ hx) s_min
      ⟨by linarith [hs_min_Ioo.1], by linarith [hs_min_Ioo.2]⟩ (hs_min_lt_v x hx)
  let J_init : Vec2 → KillJet4 := fun x => killingJetSlice3 S Z (φ_L x s_min)
  have hJ_init1_cd : ∀ b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (J_init x).1 b) B_init :=
    fun b => (hJ_UW_cd.1 b).comp hφ_smin4_cd.contDiffOn hmaps_smin
  have hJ_init2_cd : ∀ a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (J_init x).2 a b) B_init :=
    fun a b => (hJ_UW_cd.2 a b).comp hφ_smin4_cd.contDiffOn hmaps_smin
  have hJ_init_sq_cont : ContinuousOn (fun x => killJetSq4 (J_init x)) K_x := by
    unfold killJetSq4
    refine (continuousOn_finsetSum _ fun b _ => ?_).add
      (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_)
    · exact (((hJ_init1_cd b).continuousOn).mono hKx_sub_Binit).pow 2
    · exact (((hJ_init2_cd a b).continuousOn).mono hKx_sub_Binit).pow 2
  have hKx_ne : K_x.Nonempty :=
    ⟨0, by
      show euclidSqFin 2 ((0 : Vec2) - 0) ≤ (3 * ρ₁ / 2) ^ 2
      rw [sub_self, euclidSq2_zero]; exact sq_nonneg _⟩
  obtain ⟨x_m0, _, hx_m0_max⟩ := hKx_cpt.exists_isMaxOn hKx_ne hJ_init_sq_cont
  let M_init : ℝ := max 1 (killJetSq4 (J_init x_m0))
  have hM_init_ge1 : 1 ≤ M_init := le_max_left _ _
  have hM_init_bd : ∀ x ∈ K_x, killJetSq4 (J_init x) ≤ M_init :=
    fun x hx => (hx_m0_max hx).trans (le_max_right _ _)
  let K_box : Set (Vec2 × ℝ) := K_x ×ˢ Icc (-δ₁) δ₁
  have hKbox_cpt : IsCompact K_box := hKx_cpt.prod isCompact_Icc
  have hKbox_ne : K_box.Nonempty := hKx_ne.prod ⟨0, by linarith, by linarith⟩
  let pt_box : Vec2 × ℝ → Vec4 := fun p => spacetimePoint4 0 (φ_L p.1 p.2)
  have hpt_box_cont : Continuous pt_box := by
    have h1 : Continuous (fun p : Vec2 × ℝ => splitVec3 p.1 p.2) := continuous_splitVec3
    have h2 : Continuous (fun w : Vec3 => q₀ + L.mulVec w) :=
      (linearChartHomeomorph3 q₀ L hbox.det_unit).continuous
    exact contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk (h2.comp h1))
  have hmaps_Kbox : MapsTo pt_box K_box (stationaryCylinder4 S.Ω₃) := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    refine (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 _).mpr ?_
    exact S.Q_sub_Ω₃
      (hbox.box_in_erg x (hBinit_sub_ρ (hKx_sub_Binit hx)) s
        ⟨lt_of_lt_of_le (neg_lt_neg hδ₁_lt) hs.1, lt_of_le_of_lt hs.2 hδ₁_lt⟩).1.1
  have hMc_cont : ContinuousOn (fun p => kostantCoeffBound4 S.g (pt_box p)) K_box :=
    (continuousOn_kostantCoeffBound4 hgΩ).comp hpt_box_cont.continuousOn hmaps_Kbox
  obtain ⟨p_mc, _, hp_mc_max⟩ := hKbox_cpt.exists_isMaxOn hKbox_ne hMc_cont
  let M_c : ℝ := max 1 (kostantCoeffBound4 S.g (pt_box p_mc))
  have hMc_ge1 : 1 ≤ M_c := le_max_left _ _
  have hMc_bd : ∀ x ∈ K_x, ∀ s ∈ Icc (-δ₁) δ₁,
      kostantCoeffBound4 S.g (spacetimePoint4 0 (φ_L x s)) ≤ M_c := by
    intro x hx s hs
    have hmem : (x, s) ∈ K_box := ⟨hx, hs⟩
    exact (hp_mc_max hmem).trans (le_max_right _ _)
  let V_max : ℝ := 1 + ∑ u : Fin 4, |v_dir u|
  have hV_nn : 0 ≤ V_max := by
    dsimp [V_max]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hv_dir_le : ∀ u : Fin 4, |v_dir u| ≤ V_max := by
    intro u; dsimp [V_max]
    have := Finset.single_le_sum (f := fun w : Fin 4 => |v_dir w|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
    linarith
  let R_sq : ℝ := Real.exp ((2000 * V_max * M_c) * (2 * δ₁)) * M_init + 1
  have hR_sq_pos : 0 < R_sq := by
    dsimp [R_sq]
    have : 0 ≤ Real.exp ((2000 * V_max * M_c) * (2 * δ₁)) * M_init :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
    linarith
  let K_23 : Set (Fin 23 → ℝ) :=
    {z | unpackX23 z ∈ K_x ∧ unpackS23 z ∈ Icc (-δ₁) δ₁ ∧
      killJetSq4 (unpackJet23 z) ≤ 2 * R_sq}
  have hcont_Jsq23 : Continuous (fun z : Fin 23 → ℝ => killJetSq4 (unpackJet23 z)) := by
    unfold killJetSq4 unpackJet23
    exact (continuous_finsetSum Finset.univ fun b : Fin 4 => fun _ =>
        (continuous_apply (⟨b.1 + 3, by omega⟩ : Fin 23)).pow 2).add
      (continuous_finsetSum Finset.univ fun a : Fin 4 => fun _ =>
        continuous_finsetSum Finset.univ fun b : Fin 4 => fun _ =>
          (continuous_apply (⟨7 + 4 * a.1 + b.1, by omega⟩ : Fin 23)).pow 2)
  have hK23_closed : IsClosed K_23 := by
    have hKx_cl : IsClosed K_x := hKx_cpt.isClosed
    have h1 : IsClosed {z : Fin 23 → ℝ | unpackX23 z ∈ K_x} := hKx_cl.preimage hcont_X23
    have h2 : IsClosed {z : Fin 23 → ℝ | unpackS23 z ∈ Icc (-δ₁) δ₁} :=
      isClosed_Icc.preimage hcont_S23
    have h3 : IsClosed {z : Fin 23 → ℝ | killJetSq4 (unpackJet23 z) ≤ 2 * R_sq} :=
      isClosed_le hcont_Jsq23 continuous_const
    exact (h1.inter (h2.inter h3))
  have hK23_bdd : Bornology.IsBounded K_23 := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let B_bound : ℝ := (3 * ρ₁ / 2) + δ₁ + Real.sqrt (2 * R_sq) + 1
    have hB_nn : 0 ≤ B_bound := by
      dsimp [B_bound]; linarith [hρ₁_pos, hδ₁_pos, Real.sqrt_nonneg (2 * R_sq)]
    refine ⟨B_bound, fun z ⟨hzX, hzS, hzJ⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hB_nn]
    intro k
    rw [Real.norm_eq_abs]
    have h3ρ_nn : 0 ≤ 3 * ρ₁ / 2 := by linarith [hρ₁_pos]
    by_cases hk3 : k.1 < 3
    · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · have h0 : (z 0) ^ 2 ≤ (3 * ρ₁ / 2) ^ 2 := by
          have hx := hzX; unfold K_x euclidClosedBall2 euclidSqFin at hx
          simp only [Fin.sum_univ_two, sub_zero] at hx
          change (z 0) ^ 2 + (z 1) ^ 2 ≤ _ at hx
          linarith [sq_nonneg (z 1)]
        have habs : |z 0| ≤ 3 * ρ₁ / 2 := by
          have := Real.sqrt_le_sqrt h0
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq h3ρ_nn] at this
        dsimp [B_bound]; linarith [hδ₁_pos, Real.sqrt_nonneg (2 * R_sq)]
      · have h1 : (z 1) ^ 2 ≤ (3 * ρ₁ / 2) ^ 2 := by
          have hx := hzX; unfold K_x euclidClosedBall2 euclidSqFin at hx
          simp only [Fin.sum_univ_two, sub_zero] at hx
          change (z 0) ^ 2 + (z 1) ^ 2 ≤ _ at hx
          linarith [sq_nonneg (z 0)]
        have habs : |z 1| ≤ 3 * ρ₁ / 2 := by
          have := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq h3ρ_nn] at this
        dsimp [B_bound]; linarith [hδ₁_pos, Real.sqrt_nonneg (2 * R_sq)]
      · have habs : |z 2| ≤ δ₁ := abs_le.mpr hzS
        dsimp [B_bound]; linarith [hρ₁_pos, Real.sqrt_nonneg (2 * R_sq)]
    · have hsq : (z k) ^ 2 ≤ 2 * R_sq := by
        refine le_trans ?_ hzJ
        unfold killJetSq4
        by_cases hk7 : k.1 < 7
        · let b : Fin 4 := ⟨k.1 - 3, by omega⟩
          have hzb : z k = (unpackJet23 z).1 b := by
            dsimp [unpackJet23, b]; congr 1; ext; dsimp; omega
          rw [hzb]
          exact le_trans
            (Finset.single_le_sum (f := fun c : Fin 4 => ((unpackJet23 z).1 c) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
            (le_add_of_nonneg_right
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
        · let a : Fin 4 := ⟨(k.1 - 7) / 4, by omega⟩
          let b : Fin 4 := ⟨(k.1 - 7) % 4, by omega⟩
          have hzab : z k = (unpackJet23 z).2 a b := by
            dsimp [unpackJet23, a, b]; congr 1; ext; dsimp; omega
          rw [hzab]
          have h1 : ((unpackJet23 z).2 a b) ^ 2 ≤ ∑ c : Fin 4, ((unpackJet23 z).2 a c) ^ 2 :=
            Finset.single_le_sum (f := fun c : Fin 4 => ((unpackJet23 z).2 a c) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
          have h2 : (∑ c : Fin 4, ((unpackJet23 z).2 a c) ^ 2) ≤
              ∑ d : Fin 4, ∑ c : Fin 4, ((unpackJet23 z).2 d c) ^ 2 :=
            Finset.single_le_sum
              (f := fun d : Fin 4 => ∑ c : Fin 4, ((unpackJet23 z).2 d c) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
          exact le_trans (le_trans h1 h2)
            (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have habs : |z k| ≤ Real.sqrt (2 * R_sq) := by
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs] at this
      dsimp [B_bound]; linarith [hρ₁_pos, hδ₁_pos]
  have hK23_cpt : IsCompact K_23 := Metric.isCompact_of_isClosed_isBounded hK23_closed hK23_bdd
  have hK23_sub : K_23 ⊆ U_23 := by
    rintro z ⟨hzX, hzS, _⟩
    exact ⟨hBinit_sub_ρ (hKx_sub_Binit hzX),
      ⟨lt_of_lt_of_le (neg_lt_neg hδ₁_lt) hzS.1, lt_of_le_of_lt hzS.2 hδ₁_lt⟩⟩
  obtain ⟨V₁, F_cut, Φ_cut, hV₁_open, hK23_V₁, _, _, hFcut_eq, hΦcut_cd, hΦcut_zero, _,
    hΦcut_hd⟩ := exists_global_cutoff_ode_flow_fin hU23_open hK23_cpt hK23_sub hF23_cd
  let z_init : Vec2 → (Fin 23 → ℝ) := fun x => pack23 x s_min (J_init x)
  let J_tilde : Vec2 → ℝ → KillJet4 :=
    fun x s => unpackJet23 (Φ_cut (s - s_min) (z_init x))
  have hz_init_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_init B_init := by
    rw [contDiffOn_pi]
    intro k
    simp only [z_init, pack23]
    split_ifs with h0 h1 h2 h4
    · exact (coordCLM2 0).contDiff.contDiffOn
    · exact (coordCLM2 1).contDiff.contDiffOn
    · exact contDiffOn_const
    · exact hJ_init1_cd _
    · exact hJ_init2_cd _ _
  have hB1_sub_Kx : euclidBall2 0 ρ₁ ⊆ K_x := by
    intro x hx
    show euclidSqFin 2 (x - 0) ≤ (3 * ρ₁ / 2) ^ 2
    have hlt : euclidSqFin 2 (x - 0) < ρ₁ ^ 2 := hx.2
    nlinarith [hlt, hρ₁_pos]
  have hB1_sub_Binit : euclidBall2 0 ρ₁ ⊆ B_init :=
    fun _ hx => hKx_sub_Binit (hB1_sub_Kx hx)
  have hΦ_comp_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec2 × ℝ => Φ_cut (p.2 - s_min) (z_init p.1))
      (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁) := by
    have harg : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec2 × ℝ => (p.2 - s_min, z_init p.1))
        (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁) := by
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec2 × ℝ => p.2 - s_min)
          (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁) :=
        (contDiff_snd.sub contDiff_const).contDiffOn
      have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec2 × ℝ => z_init p.1)
          (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁) :=
        (hz_init_cd.mono hB1_sub_Binit).comp contDiff_fst.contDiffOn fun p hp => hp.1
      exact h1.prodMk h2
    exact hΦcut_cd.comp_contDiffOn harg
  have htraj_hd (x : Vec2) (r : ℝ) (hr : Φ_cut (r - s_min) (z_init x) ∈ V₁) (k : Fin 23) :
      HasDerivAt (fun u => Φ_cut (u - s_min) (z_init x) k)
        (F_23 (Φ_cut (r - s_min) (z_init x)) k) r := by
    have h1 := hΦcut_hd (r - s_min) (z_init x) k
    rw [hFcut_eq _ hr] at h1
    have hsub : HasDerivAt (fun u => u - s_min) 1 r := by
      simpa using (hasDerivAt_id r).sub_const s_min
    simpa [Function.comp_def] using h1.comp r hsub
  have hjet_hd (x : Vec2) (r : ℝ) (hr : Φ_cut (r - s_min) (z_init x) ∈ V₁)
      (hx : unpackX23 (Φ_cut (r - s_min) (z_init x)) = x)
      (hs : unpackS23 (Φ_cut (r - s_min) (z_init x)) = r) :
      (∀ b, HasDerivAt (fun u => (J_tilde x u).1 b)
        ((kostantTransportOp4 S.g (spacetimePoint4 0 (φ_L x r)) v_dir (J_tilde x r)).1 b) r) ∧
      (∀ a b, HasDerivAt (fun u => (J_tilde x u).2 a b)
        ((kostantTransportOp4 S.g (spacetimePoint4 0 (φ_L x r)) v_dir (J_tilde x r)).2 a b) r) := by
    have hpt : pt4_23 (Φ_cut (r - s_min) (z_init x)) = spacetimePoint4 0 (φ_L x r) := by
      dsimp [pt4_23]; rw [hx, hs]
    have hJ : unpackJet23 (F_23 (Φ_cut (r - s_min) (z_init x))) =
        kostantTransportOp4 S.g (spacetimePoint4 0 (φ_L x r)) v_dir (J_tilde x r) := by
      dsimp only [F_23]; rw [(unpack_pack23 _ _ _).2.2, hpt]
    rw [← hJ]
    exact ⟨fun b => htraj_hd x r hr ⟨b.1 + 3, by omega⟩,
      fun a b => htraj_hd x r hr ⟨7 + 4 * a.1 + b.1, by omega⟩⟩
  have htraj_in_K23 : ∀ x ∈ euclidBall2 0 ρ₁, ∀ s ∈ Icc (-δ₁) δ₁,
      Φ_cut (s - s_min) (z_init x) ∈ K_23 ∧
      unpackX23 (Φ_cut (s - s_min) (z_init x)) = x ∧
      unpackS23 (Φ_cut (s - s_min) (z_init x)) = s := by
    intro x hx
    have hx_Kx : x ∈ K_x := hB1_sub_Kx hx
    have hz0_K23 : z_init x ∈ K_23 := by
      obtain ⟨hX0, hS0, hJ0⟩ := unpack_pack23 x s_min (J_init x)
      refine ⟨by rw [hX0]; exact hx_Kx, ?_, ?_⟩
      · rw [hS0]; exact ⟨le_of_lt hs_min_Ioo.1, by linarith [hs_min_Ioo.2, hδ₁_pos]⟩
      · rw [hJ0]
        have := hM_init_bd x hx_Kx
        have hexp1 : 1 ≤ Real.exp ((2000 * V_max * M_c) * (2 * δ₁)) :=
          Real.one_le_exp (mul_nonneg (mul_nonneg (by positivity) (by linarith [hMc_ge1]))
            (by linarith [hδ₁_pos]))
        have hM_le_R : M_init ≤ R_sq := by
          dsimp [R_sq]; nlinarith [hM_init_ge1, hexp1]
        linarith [hR_sq_pos]
    have hsmin_Icc : s_min ∈ Icc (-δ₁) δ₁ :=
      ⟨le_of_lt hs_min_Ioo.1, by linarith [hs_min_Ioo.2, hδ₁_pos]⟩
    have hseg_props : ∀ s_end ∈ Icc (-δ₁) δ₁,
        (∀ r ∈ uIcc s_min s_end, Φ_cut (r - s_min) (z_init x) ∈ V₁) →
        ∀ r ∈ uIcc s_min s_end,
          unpackX23 (Φ_cut (r - s_min) (z_init x)) = x ∧
          unpackS23 (Φ_cut (r - s_min) (z_init x)) = r ∧
          killJetSq4 (J_tilde x r) ≤ R_sq - 1 := by
      intro s_end hs_end hall_V₁
      have huIcc_sub : uIcc s_min s_end ⊆ Icc (-δ₁) δ₁ := by
        intro r hr
        exact ⟨le_trans (le_min hsmin_Icc.1 hs_end.1) hr.1,
               le_trans hr.2 (max_le hsmin_Icc.2 hs_end.2)⟩
      have hhd_on := fun r hr => htraj_hd x r (hall_V₁ r hr)
      have hX_eq : ∀ r ∈ uIcc s_min s_end, unpackX23 (Φ_cut (r - s_min) (z_init x)) = x := by
        intro r hr
        have hsub_r : uIcc s_min r ⊆ uIcc s_min s_end := uIcc_subset_uIcc_left hr
        let X := fun w => unpackX23 (Φ_cut (w - s_min) (z_init x))
        have hd (u : ℝ) (hu : u ∈ uIcc s_min r) : HasDerivAt X 0 u := by
          apply hasDerivAt_pi.mpr
          intro a
          fin_cases a
          · exact hhd_on u (hsub_r hu) 0
          · exact hhd_on u (hsub_r hu) 1
        have hconst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := X) (f' := fun _ => (0 : Vec2)) (C := 0)
          (fun u hu => (hd u hu).hasDerivWithinAt) (fun _ _ => by simp)
          (convex_uIcc s_min r) left_mem_uIcc right_mem_uIcc
        simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
        have h0 : X s_min = x := by
          dsimp [X]; rw [sub_self, hΦcut_zero]; exact (unpack_pack23 x s_min (J_init x)).1
        exact hconst.trans h0
      have hS_eq : ∀ r ∈ uIcc s_min s_end, unpackS23 (Φ_cut (r - s_min) (z_init x)) = r := by
        intro r hr
        have hsub_r : uIcc s_min r ⊆ uIcc s_min s_end := uIcc_subset_uIcc_left hr
        have h2 : Φ_cut (s_min - s_min) (z_init x) 2 - s_min = 0 := by
          rw [sub_self, hΦcut_zero]; simp [z_init, pack23]
        have hconst : ∀ u ∈ uIcc s_min r,
            HasDerivAt (fun w => Φ_cut (w - s_min) (z_init x) 2 - w) 0 u := by
          intro u hu
          have hd2 : HasDerivAt (fun w => Φ_cut (w - s_min) (z_init x) 2) 1 u := by
            simpa [F_23, pack23] using hhd_on u (hsub_r hu) 2
          simpa [sub_self] using hd2.fun_sub (hasDerivAt_id u)
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun w => Φ_cut (w - s_min) (z_init x) 2 - w) (f' := fun _ => (0 : ℝ)) (C := 0)
          (fun u hu => (hconst u hu).hasDerivWithinAt)
          (fun _ _ => by simp) (convex_uIcc s_min r) left_mem_uIcc right_mem_uIcc
        simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hmvt
        rw [h2] at hmvt
        dsimp [unpackS23]; linarith [hmvt]
      intro r hr
      have hsub_r : uIcc s_min r ⊆ uIcc s_min s_end := uIcc_subset_uIcc_left hr
      refine ⟨hX_eq r hr, hS_eq r hr, ?_⟩
      have hgr := kostant_ode_gronwall_uIcc
        (g := S.g) (γ := fun u => spacetimePoint4 0 (φ_L x u)) (γ' := fun _ => v_dir)
        (J := fun u => J_tilde x u) (t₀ := s_min) (t₁ := r) (M_c := M_c) (V_max := V_max)
        (fun u hu => hMc_bd x hx_Kx u (huIcc_sub (hsub_r hu)))
        hV_nn (fun _ _ => hv_dir_le)
        (fun u hu => (hjet_hd x u (hall_V₁ u (hsub_r hu)) (hX_eq u (hsub_r hu))
          (hS_eq u (hsub_r hu))).1)
        (fun u hu => (hjet_hd x u (hall_V₁ u (hsub_r hu)) (hX_eq u (hsub_r hu))
          (hS_eq u (hsub_r hu))).2)
      have hJ_smin : J_tilde x s_min = J_init x := by
        dsimp [J_tilde]; rw [sub_self, hΦcut_zero]; exact (unpack_pack23 x s_min (J_init x)).2.2
      rw [hJ_smin] at hgr
      have hr_Icc : r ∈ Icc (-δ₁) δ₁ := huIcc_sub hr
      have habs_le : |r - s_min| ≤ 2 * δ₁ := by
        rw [abs_le]; constructor <;> linarith [hr_Icc.1, hr_Icc.2, hsmin_Icc.1, hsmin_Icc.2]
      have hexp_le : Real.exp ((2000 * V_max * M_c) * |r - s_min|) ≤
          Real.exp ((2000 * V_max * M_c) * (2 * δ₁)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_le
          (mul_nonneg (by positivity) (by linarith [hMc_ge1])))
      calc killJetSq4 (J_tilde x r)
          ≤ Real.exp ((2000 * V_max * M_c) * |r - s_min|) * killJetSq4 (J_init x) := hgr
        _ ≤ Real.exp ((2000 * V_max * M_c) * (2 * δ₁)) * M_init :=
            mul_le_mul hexp_le (hM_init_bd x hx_Kx) (killJetSq4_nonneg _)
              (le_of_lt (Real.exp_pos _))
        _ = R_sq - 1 := by dsimp [R_sq]; ring
    intro s hs
    have hIseg_sub : uIcc s_min s ⊆ Icc (-δ₁) δ₁ := by
      intro r hr
      exact ⟨le_trans (le_min hsmin_Icc.1 hs.1) hr.1,
             le_trans hr.2 (max_le hsmin_Icc.2 hs.2)⟩
    let γ_s : ℝ → ℝ := fun t => s_min + t * (s - s_min)
    have hγ_s_cont : Continuous γ_s := continuous_const.add (continuous_id.mul continuous_const)
    have hγ_s_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ_s t ∈ uIcc s_min s := by
      intro t ht
      have hconv : γ_s t = (1 - t) * s_min + t * s := by dsimp [γ_s]; ring
      rw [hconv]
      exact convex_uIcc s_min s left_mem_uIcc right_mem_uIcc (by linarith [ht.2]) ht.1 (by ring)
    have hγ_uIcc : ∀ t ∈ Icc (0 : ℝ) 1, uIcc s_min (γ_s t) = γ_s '' Icc 0 t := by
      intro t ht
      rcases le_total s_min s with hle | hge
      · have hnonneg : 0 ≤ s - s_min := sub_nonneg.mpr hle
        have h1 : s_min ≤ γ_s t := by dsimp [γ_s]; nlinarith [ht.1]
        rw [uIcc_of_le h1]
        ext w; constructor
        · intro hw
          by_cases h0 : s = s_min
          · refine ⟨0, ⟨le_refl 0, ht.1⟩, ?_⟩
            dsimp [γ_s] at hw ⊢; subst h0; simp at hw; linarith [hw]
          · have hpos : 0 < s - s_min := lt_of_le_of_ne hnonneg (Ne.symm (sub_ne_zero.mpr h0))
            refine ⟨(w - s_min) / (s - s_min), ⟨div_nonneg (sub_nonneg.mpr hw.1) hnonneg, ?_⟩, ?_⟩
            · rw [div_le_iff₀ hpos]; dsimp [γ_s] at hw; linarith [hw.2]
            · dsimp [γ_s]; field_simp [ne_of_gt hpos]; ring
        · rintro ⟨u, hu, rfl⟩
          dsimp [γ_s]
          exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      · have hnonpos : s - s_min ≤ 0 := sub_nonpos.mpr hge
        have h1 : γ_s t ≤ s_min := by dsimp [γ_s]; nlinarith [ht.1]
        rw [uIcc_of_ge h1]
        ext w; constructor
        · intro hw
          by_cases h0 : s = s_min
          · refine ⟨0, ⟨le_refl 0, ht.1⟩, ?_⟩
            dsimp [γ_s] at hw ⊢; subst h0; simp at hw; linarith [hw]
          · have hneg : s - s_min < 0 := lt_of_le_of_ne hnonpos (sub_ne_zero.mpr h0)
            refine ⟨(w - s_min) / (s - s_min), ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hw.2) hnonpos, ?_⟩, ?_⟩
            · rw [div_le_iff_of_neg hneg]; dsimp [γ_s] at hw; linarith [hw.1]
            · dsimp [γ_s]; field_simp [ne_of_lt hneg]; ring
        · rintro ⟨u, hu, rfl⟩
          dsimp [γ_s]
          exact ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    by_cases hall_V : ∀ t ∈ Icc (0 : ℝ) 1, Φ_cut (γ_s t - s_min) (z_init x) ∈ V₁
    · have hall_Iseg : ∀ r ∈ uIcc s_min s, Φ_cut (r - s_min) (z_init x) ∈ V₁ := by
        have himg := hγ_uIcc 1 ⟨zero_le_one, le_refl 1⟩
        have hγ1 : γ_s 1 = s := by dsimp [γ_s]; ring
        rw [hγ1] at himg; rw [himg]
        rintro _ ⟨t, ht, rfl⟩; exact hall_V t ht
      have hp := hseg_props s hs hall_Iseg s right_mem_uIcc
      exact ⟨⟨by rw [hp.1]; exact hx_Kx, by rw [hp.2.1]; exact hs,
        by change killJetSq4 (J_tilde x s) ≤ 2 * R_sq; linarith [hp.2.2, hR_sq_pos]⟩,
        hp.1, hp.2.1⟩
    · exfalso
      push Not at hall_V
      obtain ⟨t0, ht0_Icc, ht0_notV⟩ := hall_V
      let F_notV : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun t => Φ_cut (γ_s t - s_min) (z_init x)) ⁻¹' V₁ᶜ
      have hF_closed : IsClosed F_notV :=
        isClosed_Icc.inter (hV₁_open.isClosed_compl.preimage
          (hΦcut_cd.continuous.comp ((hγ_s_cont.sub continuous_const).prodMk continuous_const)))
      have hF_ne : F_notV.Nonempty := ⟨t0, ht0_Icc, ht0_notV⟩
      have hF_bdd : BddBelow F_notV := ⟨0, fun t ht => ht.1.1⟩
      let t_star : ℝ := sInf F_notV
      have ht_star_mem : t_star ∈ F_notV := hF_closed.csInf_mem hF_ne hF_bdd
      have ht_star_pos : 0 < t_star := by
        refine lt_of_le_of_ne ht_star_mem.1.1 fun h0 => ?_
        have hmem := ht_star_mem.2
        rw [← h0] at hmem
        apply hmem
        change Φ_cut (γ_s 0 - s_min) (z_init x) ∈ V₁
        have hγ0 : γ_s 0 = s_min := by dsimp [γ_s]; ring
        rw [hγ0, sub_self, hΦcut_zero]
        exact hK23_V₁ hz0_K23
      have h_lt_in_K23 : ∀ n : ℕ,
          let t_n : ℝ := t_star * (1 - 1 / ((n : ℝ) + 2))
          Φ_cut (γ_s t_n - s_min) (z_init x) ∈ K_23 := by
        intro n t_n
        have hpos_den : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hfrac_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hpos_den
        have hfrac_lt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one hpos_den]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have htn_nonneg : 0 ≤ t_n := mul_nonneg (le_of_lt ht_star_pos) (by linarith)
        have htn_lt : t_n < t_star := by dsimp [t_n]; nlinarith [ht_star_pos, hfrac_pos]
        have htn_Icc : t_n ∈ Icc (0 : ℝ) 1 :=
          ⟨htn_nonneg, le_trans (le_of_lt htn_lt) ht_star_mem.1.2⟩
        have hall_V_tn : ∀ r ∈ uIcc s_min (γ_s t_n), Φ_cut (r - s_min) (z_init x) ∈ V₁ := by
          rw [hγ_uIcc t_n htn_Icc]
          rintro _ ⟨u, hu, rfl⟩
          by_contra hu_notV
          have hu_F : u ∈ F_notV := ⟨⟨hu.1, le_trans hu.2 htn_Icc.2⟩, hu_notV⟩
          have hle_inf : t_star ≤ u := csInf_le hF_bdd hu_F
          linarith [hu.2, htn_lt]
        have hγtn_Icc : γ_s t_n ∈ Icc (-δ₁) δ₁ := hIseg_sub (hγ_s_mem t_n htn_Icc)
        have hp := hseg_props (γ_s t_n) hγtn_Icc hall_V_tn (γ_s t_n) right_mem_uIcc
        exact ⟨by rw [hp.1]; exact hx_Kx, by rw [hp.2.1]; exact hγtn_Icc,
          by change killJetSq4 (J_tilde x (γ_s t_n)) ≤ 2 * R_sq; linarith [hp.2.2, hR_sq_pos]⟩
      have htn_tend : Tendsto (fun n : ℕ => t_star * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 t_star) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := (tendsto_const_nhds (x := t_star)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
        simpa using h2
      have hlim_K23 : Φ_cut (γ_s t_star - s_min) (z_init x) ∈ K_23 :=
        hK23_closed.mem_of_tendsto
          ((hΦcut_cd.continuous.comp ((hγ_s_cont.sub continuous_const).prodMk continuous_const)).tendsto
            t_star |>.comp htn_tend)
          (Eventually.of_forall h_lt_in_K23)
      exact ht_star_mem.2 (hK23_V₁ hlim_K23)
  refine ⟨ρ₁, δ₁, J_tilde, hρ₁_pos, hρ₁_lt, hδ₁_pos, hδ₁_lt,
    fun x hx => hv_le_2ρ₁ x (by
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx
      rw [mem_euclidBall2_iff_norm h2ρ₁_pos]; linarith),
    fun b => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ)
      ⟨b.1 + 3, by omega⟩).contDiff).comp_contDiffOn hΦ_comp_cd),
    fun a b => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 23 => ℝ)
      ⟨7 + 4 * a.1 + b.1, by omega⟩).contDiff).comp_contDiffOn hΦ_comp_cd),
    ?_, ?_⟩
  · intro x hx s hs
    have hs_Icc : s ∈ Icc (-δ₁) δ₁ := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    obtain ⟨hK, hX, hS⟩ := htraj_in_K23 x hx s hs_Icc
    have hV1 : Φ_cut (s - s_min) (z_init x) ∈ V₁ := hK23_V₁ hK
    exact hjet_hd x s hV1 hX hS
  · intro x hx s hs
    have hx_2 : x ∈ euclidBall2 0 (2 * ρ₁) := by
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx
      rw [mem_euclidBall2_iff_norm h2ρ₁_pos]; linarith
    have hvx_le : |v x| ≤ δ₁ / 3 := hv_le_2ρ₁ x hx_2
    have hvx_lt_δ₁ : v x < δ₁ := by linarith [(abs_le.mp hvx_le).2, hδ₁_pos]
    have hsmin_Ioo_v : s_min ∈ Ioo (-δ₁) (v x) := ⟨hs_min_Ioo.1, hs_min_lt_v x hx_2⟩
    have huIcc_v : ∀ r ∈ uIcc s_min s, r ∈ Ioo (-δ₁) (v x) :=
      fun r hr => ⟨lt_of_lt_of_le (lt_min hsmin_Ioo_v.1 hs.1) hr.1,
                   lt_of_le_of_lt hr.2 (max_lt hsmin_Ioo_v.2 hs.2)⟩
    let J_diff : ℝ → KillJet4 :=
      fun r => J_tilde x r - killingJetSlice3 S Z (φ_L x r)
    have hdiff_smin : J_diff s_min = 0 := by
      dsimp [J_diff, J_tilde]
      rw [sub_self, hΦcut_zero, (unpack_pack23 x s_min (J_init x)).2.2]
      exact sub_self _
    have hγ_hd : ∀ r : ℝ, ∀ μ : Fin 4,
        HasDerivAt (fun u => spacetimePoint4 0 (φ_L x u) μ) (v_dir μ) r := by
      intro r μ
      refine Fin.cases ?_ ?_ μ
      · simpa [spacetimePoint4, v_dir] using hasDerivAt_const r (0 : ℝ)
      · intro i
        have hfn : (fun u => spacetimePoint4 0 (φ_L x u) i.succ) =
            fun u => (q₀ i + L i 0 * x 0 + L i 1 * x 1) + u * L i 2 := by
          ext u
          simp [spacetimePoint4, φ_L, splitVec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          ring
        have hv_i : v_dir i.succ = L i 2 := by
          simp [v_dir, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hfn, hv_i]
        simpa using ((hasDerivAt_id r).mul_const (L i 2)).const_add
          (q₀ i + L i 0 * x 0 + L i 1 * x 1)
    have hJ_ode_all : ∀ r ∈ uIcc s_min s,
        (∀ b : Fin 4,
          HasDerivAt (fun u => (J_diff u).1 b)
            ((kostantTransportOp4 S.g (spacetimePoint4 0 (φ_L x r)) v_dir (J_diff r)).1 b) r) ∧
        (∀ a b : Fin 4,
          HasDerivAt (fun u => (J_diff u).2 a b)
            ((kostantTransportOp4 S.g (spacetimePoint4 0 (φ_L x r)) v_dir (J_diff r)).2 a b) r) := by
      intro r hr
      have hr_v := huIcc_v r hr
      have hr_Ioo : r ∈ Ioo (-δ₁) δ₁ := ⟨hr_v.1, lt_trans hr_v.2 hvx_lt_δ₁⟩
      have hr_Icc : r ∈ Icc (-δ₁) δ₁ := ⟨le_of_lt hr_Ioo.1, le_of_lt hr_Ioo.2⟩
      obtain ⟨hK_r, hX_r, hS_r⟩ := htraj_in_K23 x hx r hr_Icc
      have hV1_r : Φ_cut (r - s_min) (z_init x) ∈ V₁ := hK23_V₁ hK_r
      have htrue_UW : spacetimePoint4 0 (φ_L x r) ∈ stationaryCylinder4 (extDomain3 S P H) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
          (hbox.under_in_ext x (hBinit_sub_ρ (hB1_sub_Binit hx)) r
            ⟨lt_trans (neg_lt_neg hδ₁_lt) hr_Ioo.1, lt_trans hr_Ioo.2 hδ₁_lt⟩ hr_v.2)
      obtain ⟨htrue1, htrue2⟩ :=
        killingJet4_hasDerivAt_curve hgW hpflow.killing htrue_UW (hγ_hd r)
      obtain ⟨hd1, hd2⟩ := hjet_hd x r hV1_r hX_r hS_r
      refine ⟨fun b => ?_, fun a b => ?_⟩
      · rw [kostantTransportOp4_sub]
        exact (hd1 b).sub (htrue1 b)
      · rw [kostantTransportOp4_sub]
        exact (hd2 a b).sub (htrue2 a b)
    have hgr_diff := kostant_ode_gronwall_uIcc
      (g := S.g) (γ := fun u => spacetimePoint4 0 (φ_L x u)) (γ' := fun _ => v_dir)
      (J := J_diff) (t₀ := s_min) (t₁ := s) (M_c := M_c) (V_max := V_max)
      (fun r hr => hMc_bd x (hB1_sub_Kx hx) r
        ⟨le_of_lt (huIcc_v r hr).1, le_of_lt (lt_trans (huIcc_v r hr).2 hvx_lt_δ₁)⟩)
      hV_nn (fun _ _ => hv_dir_le)
      (fun r hr => (hJ_ode_all r hr).1)
      (fun r hr => (hJ_ode_all r hr).2)
    rw [hdiff_smin, (killJetSq4_eq_zero_iff 0).mpr rfl, mul_zero] at hgr_diff
    have h0 : killJetSq4 (J_diff s) = 0 := le_antisymm hgr_diff (killJetSq4_nonneg _)
    exact sub_eq_zero.mp ((killJetSq4_eq_zero_iff _).mp h0)

/-- Continuity propagation of `0`-th, `1`-st, and `2`-nd partial derivatives from the open
subgraph `{z ∈ B_z | z 2 < v_S (z 1)}` up to `{z ∈ B_z | z 2 ≤ v_S (z 1)}` on an open box
`B_z = (-δ_ϕ, δ_ϕ) × (-r_y, r_y) × (-r_s, r_s)`. -/
private lemma eq_and_pderiv3_eq_on_le_of_lt
    {δ_ϕ r_y r_s : ℝ} {v_S : ℝ → ℝ}
    (hv_cont : ContinuousOn v_S (Ioo (-r_y) r_y))
    {F G : Vec3 → ℝ}
    (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s})
    (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s})
    (heq_lt : ∀ z : Vec3,
      z 0 ∈ Ioo (-δ_ϕ) δ_ϕ → z 1 ∈ Ioo (-r_y) r_y → z 2 ∈ Ioo (-r_s) r_s →
      z 2 < v_S (z 1) → F z = G z)
    {z : Vec3}
    (hz0 : z 0 ∈ Ioo (-δ_ϕ) δ_ϕ) (hz1 : z 1 ∈ Ioo (-r_y) r_y) (hz2 : z 2 ∈ Ioo (-r_s) r_s)
    (hz_le : z 2 ≤ v_S (z 1)) :
    F z = G z ∧
    (∀ a : Fin 3, pderiv3 a F z = pderiv3 a G z) ∧
    (∀ a b : Fin 3, pderiv3 a (pderiv3 b F) z = pderiv3 a (pderiv3 b G) z) := by
  let B_z : Set Vec3 :=
    {w : Vec3 | w 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ w 1 ∈ Ioo (-r_y) r_y ∧ w 2 ∈ Ioo (-r_s) r_s}
  have hBz_open : IsOpen B_z :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))
  let U_lt : Set Vec3 := {w ∈ B_z | w 2 < v_S (w 1)}
  have hUlt_open : IsOpen U_lt := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwB, hw_lt⟩
    obtain ⟨ε₁, hε₁_pos, hB1⟩ := Metric.isOpen_iff.mp hBz_open w hwB
    let gap : ℝ := (v_S (w 1) - w 2) / 2
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    have hv_ca : ContinuousAt v_S (w 1) := hv_cont.continuousAt (isOpen_Ioo.mem_nhds hwB.2.1)
    obtain ⟨ε₂, hε₂_pos, hv_close⟩ := Metric.continuousAt_iff.mp hv_ca gap hgap_pos
    refine ⟨min ε₁ (min ε₂ gap), lt_min hε₁_pos (lt_min hε₂_pos hgap_pos), fun y hy => ?_⟩
    have hy_B : y ∈ B_z := hB1 (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _))
    refine ⟨hy_B, ?_⟩
    have hdist_y : dist y w < min ε₂ gap :=
      lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
    have hd1 : dist (y 1) (w 1) < ε₂ :=
      lt_of_le_of_lt (dist_le_pi_dist y w 1) (lt_of_lt_of_le hdist_y (min_le_left _ _))
    have hd2 : |y 2 - w 2| < gap := by
      rw [← Real.dist_eq]
      exact lt_of_le_of_lt (dist_le_pi_dist y w 2) (lt_of_lt_of_le hdist_y (min_le_right _ _))
    have hvd : |v_S (y 1) - v_S (w 1)| < gap := by
      simpa [Real.dist_eq] using hv_close hd1
    have h1 := (abs_lt.mp hd2).2
    have h2 := (abs_lt.mp hvd).1
    dsimp [gap] at h1 h2; linarith
  have heq_on_Ult : ∀ w ∈ U_lt,
      F w = G w ∧
      (∀ a : Fin 3, pderiv3 a F w = pderiv3 a G w) ∧
      (∀ a b : Fin 3, pderiv3 a (pderiv3 b F) w = pderiv3 a (pderiv3 b G) w) := by
    intro w hw
    have hev : F =ᶠ[𝓝 w] G := by
      filter_upwards [hUlt_open.mem_nhds hw] with y ⟨hyB, hy_lt⟩
      exact heq_lt y hyB.1 hyB.2.1 hyB.2.2 hy_lt
    have hp1 : ∀ b : Fin 3, pderiv3 b F =ᶠ[𝓝 w] pderiv3 b G := by
      intro b
      filter_upwards [eventually_eventually_nhds.mpr hev] with y (hy : F =ᶠ[𝓝 y] G)
      change fderiv ℝ F y (basisVec3 b) = fderiv ℝ G y (basisVec3 b)
      rw [hy.fderiv_eq]
    refine ⟨hev.self_of_nhds, fun a => (hp1 a).self_of_nhds, fun a b => ?_⟩
    change fderiv ℝ (pderiv3 b F) w (basisVec3 a) = fderiv ℝ (pderiv3 b G) w (basisVec3 a)
    rw [(hp1 b).fderiv_eq]
  let δ_z : ℝ := z 2 - (-r_s)
  have hδz_pos : 0 < δ_z := by dsimp [δ_z]; linarith [hz2.1]
  let z_seq : ℕ → Vec3 := fun n => ![z 0, z 1, z 2 - δ_z / ((n : ℝ) + 2)]
  have hz_seq_mem : ∀ n : ℕ, z_seq n ∈ U_lt := by
    intro n
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < δ_z / ((n : ℝ) + 2) := div_pos hδz_pos hden
    have hfrac_lt : δ_z / ((n : ℝ) + 2) < δ_z := by
      rw [div_lt_iff₀ hden]; nlinarith [hδz_pos, Nat.cast_nonneg (α := ℝ) n]
    refine ⟨⟨hz0, hz1, ?_⟩, ?_⟩
    · dsimp [z_seq, δ_z]; constructor <;> linarith [hz2.2]
    · dsimp [z_seq]; linarith [hz_le]
  have hz_tend : Tendsto z_seq atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · dsimp [z_seq]
      have h0 : Tendsto (fun n : ℕ => δ_z / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := δ_z)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := z 2)).sub h0
  have hz_Bz : z ∈ B_z := ⟨hz0, hz1, hz2⟩
  have hlim_eq : ∀ {Φ₁ Φ₂ : Vec3 → ℝ},
      ContinuousOn Φ₁ B_z → ContinuousOn Φ₂ B_z →
      (∀ w ∈ U_lt, Φ₁ w = Φ₂ w) → Φ₁ z = Φ₂ z := by
    intro Φ₁ Φ₂ hc1 hc2 heq
    have ht1 : Tendsto (Φ₁ ∘ z_seq) atTop (𝓝 (Φ₁ z)) :=
      (hc1.continuousAt (hBz_open.mem_nhds hz_Bz)).tendsto.comp hz_tend
    have ht2 : Tendsto (Φ₂ ∘ z_seq) atTop (𝓝 (Φ₂ z)) :=
      (hc2.continuousAt (hBz_open.mem_nhds hz_Bz)).tendsto.comp hz_tend
    have hev : (Φ₁ ∘ z_seq) =ᶠ[atTop] (Φ₂ ∘ z_seq) :=
      Eventually.of_forall fun n => heq (z_seq n) (hz_seq_mem n)
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  refine ⟨hlim_eq hF_cd.continuousOn hG_cd.continuousOn (fun w hw => (heq_on_Ult w hw).1),
    fun a => hlim_eq (contDiffOn_pderiv3_top a hBz_open hF_cd).continuousOn
      (contDiffOn_pderiv3_top a hBz_open hG_cd).continuousOn
      (fun w hw => (heq_on_Ult w hw).2.1 a),
    fun a b => hlim_eq
      (contDiffOn_pderiv3_top a hBz_open (contDiffOn_pderiv3_top b hBz_open hF_cd)).continuousOn
      (contDiffOn_pderiv3_top a hBz_open (contDiffOn_pderiv3_top b hBz_open hG_cd)).continuousOn
      (fun w hw => (heq_on_Ult w hw).2.2 a b)⟩

/-- Along an open region `U_z` of `(ϕ, y, s)` flow coordinates where `∂_0 Ψ = Z₃ ∘ Ψ`,
`lieDerivMetric3 Z₃ h = 0`, and `∂_j ζ_i - ∂_i ζ_j = 2 ((∂_j ρ / ρ) ζ_i - (∂_i ρ / ρ) ζ_j)`,
the pullback metric `pullbackMetric3 h Ψ` satisfies `∂_0 (pullbackMetric3 h Ψ · a b) = 0` and
the exterior-derivative identity yielding `∂_y β_s = ∂_s β_y`. -/
private lemma flow_pullback_phi_deriv_and_closed_beta
    {h : Sym2Field3} {Ψ : Vec3 → Vec3} {Z₃ : VecField3} {ρ : Vec3 → ℝ}
    {U_z U_q : Set Vec3} (hU_z : IsOpen U_z) (hU_q : IsOpen U_q)
    (hmaps : MapsTo Ψ U_z U_q)
    (hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) U_q)
    (hΨ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ z i) U_z)
    (hZ_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Z₃ q i) U_q)
    (hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ U_q)
    (hρ_pos : ∀ q ∈ U_q, 0 < ρ q)
    (hΨ_p0 : ∀ z ∈ U_z, ∀ i : Fin 3, pderiv3 0 (fun w => Ψ w i) z = Z₃ (Ψ z) i)
    (hZ_kill : ∀ q ∈ U_q, ∀ i j : Fin 3, lieDerivMetric3 Z₃ h q i j = 0)
    (hK_curl : ∀ q ∈ U_q, ∀ j i : Fin 3,
      pderiv3 j (fun y => covectorLower3 h Z₃ y i) q -
        pderiv3 i (fun y => covectorLower3 h Z₃ y j) q =
        2 * ((pderiv3 j ρ q / ρ q) * covectorLower3 h Z₃ q i -
             (pderiv3 i ρ q / ρ q) * covectorLower3 h Z₃ q j))
    {z : Vec3} (hz : z ∈ U_z) :
    (∀ a b : Fin 3, pderiv3 0 (fun w => pullbackMetric3 h Ψ w a b) z = 0) ∧
    (pderiv3 1 (fun w => pullbackMetric3 h Ψ w 2 0) z -
      pderiv3 2 (fun w => pullbackMetric3 h Ψ w 1 0) z =
      (pderiv3 1 (fun w => (ρ (Ψ w)) ^ 2) z / (ρ (Ψ z)) ^ 2) * pullbackMetric3 h Ψ z 2 0 -
      (pderiv3 2 (fun w => (ρ (Ψ w)) ^ 2) z / (ρ (Ψ z)) ^ 2) * pullbackMetric3 h Ψ z 1 0) := by
  have hq : Ψ z ∈ U_q := hmaps hz
  have hΨ_dz : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => Ψ w i) z := fun i =>
    (((hΨ_cd i).contDiffAt (hU_z.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hΨ_cd2 : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun w => Ψ w i) z := fun i =>
    ((hΨ_cd i).contDiffAt (hU_z.mem_nhds hz)).of_le (by simp)
  have hh_dq : ∀ i j : Fin 3, DifferentiableAt ℝ (fun q => h q i j) (Ψ z) := fun i j =>
    (((hh_cd i j).contDiffAt (hU_q.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
  have hZ_dq : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => Z₃ q i) (Ψ z) := fun i =>
    (((hZ_cd i).contDiffAt (hU_q.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
  have hρ_dq : DifferentiableAt ℝ ρ (Ψ z) :=
    ((hρ_cd.contDiffAt (hU_q.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
  have hJ_d : ∀ i a : Fin 3, DifferentiableAt ℝ (fun w => jacMatrix3 Ψ w i a) z := fun i a =>
    (((contDiffOn_jacMatrix3 hU_z hΨ_cd i a).contDiffAt (hU_z.mem_nhds hz)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hJ0_deriv : ∀ a i : Fin 3,
      pderiv3 0 (fun w => jacMatrix3 Ψ w i a) z =
        ∑ k : Fin 3, jacMatrix3 Ψ z k a * pderiv3 k (fun q => Z₃ q i) (Ψ z) := by
    intro a i
    change pderiv3 0 (pderiv3 a (fun w => Ψ w i)) z = _
    rw [pderiv3_comm 0 a (hΨ_cd2 i)]
    have hev : pderiv3 0 (fun w => Ψ w i) =ᶠ[𝓝 z] fun w => Z₃ (Ψ w) i := by
      filter_upwards [hU_z.mem_nhds hz] with w hw
      exact hΨ_p0 w hw i
    have h1 : pderiv3 a (pderiv3 0 (fun w => Ψ w i)) z = pderiv3 a (fun w => Z₃ (Ψ w) i) z := by
      change fderiv ℝ (pderiv3 0 (fun w => Ψ w i)) z (basisVec3 a) =
        fderiv ℝ (fun w => Z₃ (Ψ w) i) z (basisVec3 a)
      rw [hev.fderiv_eq]
    rw [h1]
    exact pderiv3_comp_vec3 (hZ_dq i) hΨ_dz a
  have hh_comp_d : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w => h (Ψ w) i j) z := fun i j =>
    (hh_dq i j).comp z (differentiableAt_pi.mpr hΨ_dz)
  have hh_p0 : ∀ i j : Fin 3,
      pderiv3 0 (fun w => h (Ψ w) i j) z =
        ∑ m : Fin 3, Z₃ (Ψ z) m * pderiv3 m (fun q => h q i j) (Ψ z) := by
    intro i j
    rw [pderiv3_comp_vec3 (hh_dq i j) hΨ_dz 0]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold jacMatrix3; simp only [Matrix.of_apply, hΨ_p0 z hz m]
  have hpderiv3_mul : ∀ {f g : Vec3 → ℝ}, DifferentiableAt ℝ f z → DifferentiableAt ℝ g z →
      ∀ c : Fin 3, pderiv3 c (fun w => f w * g w) z = pderiv3 c f z * g z + f z * pderiv3 c g z := by
    intro f g hf hg c
    unfold pderiv3
    have hm := hf.hasFDerivAt.fun_mul hg.hasFDerivAt
    rw [hm.fderiv]; simp [smul_eq_mul]; ring
  have hpderiv3_sum : ∀ (s : Fin 3 → Vec3 → ℝ), (∀ i, DifferentiableAt ℝ (s i) z) →
      ∀ c : Fin 3, pderiv3 c (fun w => ∑ i : Fin 3, s i w) z = ∑ i : Fin 3, pderiv3 c (s i) z := by
    intro s hs c
    unfold pderiv3
    have hm : HasFDerivAt (fun w => ∑ i : Fin 3, s i w) (∑ i : Fin 3, fderiv ℝ (s i) z) z :=
      HasFDerivAt.fun_sum fun i _ => (hs i).hasFDerivAt
    rw [hm.fderiv]; simp [_root_.sum_apply]
  refine ⟨fun a b => ?_, ?_⟩
  · have hfn : (fun w => pullbackMetric3 h Ψ w a b) =
        fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i a *
          (∑ j : Fin 3, h (Ψ w) i j * jacMatrix3 Ψ w j b) := by
      ext w; unfold pullbackMetric3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    rw [hfn]
    have hinner_d : ∀ i : Fin 3,
        DifferentiableAt ℝ (fun w => ∑ j : Fin 3, h (Ψ w) i j * jacMatrix3 Ψ w j b) z :=
      fun i => DifferentiableAt.fun_sum fun j _ => (hh_comp_d i j).fun_mul (hJ_d j b)
    rw [hpderiv3_sum (fun i w => jacMatrix3 Ψ w i a *
      (∑ j : Fin 3, h (Ψ w) i j * jacMatrix3 Ψ w j b))
      (fun i => (hJ_d i a).fun_mul (hinner_d i))]
    have hstep : ∀ i : Fin 3,
        pderiv3 0 (fun w => jacMatrix3 Ψ w i a *
          (∑ j : Fin 3, h (Ψ w) i j * jacMatrix3 Ψ w j b)) z =
          (∑ k : Fin 3, jacMatrix3 Ψ z k a * pderiv3 k (fun q => Z₃ q i) (Ψ z)) *
            (∑ j : Fin 3, h (Ψ z) i j * jacMatrix3 Ψ z j b) +
          jacMatrix3 Ψ z i a * ∑ j : Fin 3,
            ((∑ m : Fin 3, Z₃ (Ψ z) m * pderiv3 m (fun q => h q i j) (Ψ z)) * jacMatrix3 Ψ z j b +
             h (Ψ z) i j * (∑ l : Fin 3, jacMatrix3 Ψ z l b * pderiv3 l (fun q => Z₃ q j) (Ψ z))) := by
      intro i
      rw [hpderiv3_mul (hJ_d i a) (hinner_d i) 0, hJ0_deriv a i,
        hpderiv3_sum (fun j w => h (Ψ w) i j * jacMatrix3 Ψ w j b)
          (fun j => (hh_comp_d i j).fun_mul (hJ_d j b))]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpderiv3_mul (hh_comp_d i j) (hJ_d j b) 0, hh_p0 i j, hJ0_deriv b j]
    simp_rw [hstep]
    have hreord :
        (∑ i : Fin 3,
          ((∑ k : Fin 3, jacMatrix3 Ψ z k a * pderiv3 k (fun q => Z₃ q i) (Ψ z)) *
            (∑ j : Fin 3, h (Ψ z) i j * jacMatrix3 Ψ z j b) +
           jacMatrix3 Ψ z i a * ∑ j : Fin 3,
            ((∑ m : Fin 3, Z₃ (Ψ z) m * pderiv3 m (fun q => h q i j) (Ψ z)) * jacMatrix3 Ψ z j b +
             h (Ψ z) i j *
               (∑ l : Fin 3, jacMatrix3 Ψ z l b * pderiv3 l (fun q => Z₃ q j) (Ψ z))))) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          jacMatrix3 Ψ z k a * jacMatrix3 Ψ z l b * lieDerivMetric3 Z₃ h (Ψ z) k l := by
      unfold lieDerivMetric3
      simp only [Fin.sum_univ_three]; ring
    rw [hreord]
    simp [hZ_kill (Ψ z) hq]
  · let ζ : Vec3 → Fin 3 → ℝ := fun q i => covectorLower3 h Z₃ q i
    have hζ_dq : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => ζ q i) (Ψ z) := by
      intro i; dsimp [ζ]; unfold covectorLower3
      exact DifferentiableAt.fun_sum fun j _ => (hh_dq i j).mul (hZ_dq j)
    have hζ_comp_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => ζ (Ψ w) i) z :=
      fun i => (hζ_dq i).comp z (differentiableAt_pi.mpr hΨ_dz)
    have hpb_c0 : ∀ c : Fin 3,
        (fun w => pullbackMetric3 h Ψ w c 0) =ᶠ[𝓝 z]
          fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i c * ζ (Ψ w) i := by
      intro c
      filter_upwards [hU_z.mem_nhds hz] with w hw
      dsimp [ζ]
      unfold pullbackMetric3 covectorLower3
      have hp0 : ∀ j : Fin 3, jacMatrix3 Ψ w j 0 = Z₃ (Ψ w) j :=
        fun j => hΨ_p0 w hw j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hp0, Fin.sum_univ_three]; ring
    have hp1_20 :
        pderiv3 1 (fun w => pullbackMetric3 h Ψ w 2 0) z =
          ∑ i : Fin 3, (pderiv3 1 (pderiv3 2 (fun w => Ψ w i)) z * ζ (Ψ z) i +
            jacMatrix3 Ψ z i 2 * ∑ j : Fin 3, jacMatrix3 Ψ z j 1 * pderiv3 j (fun q => ζ q i) (Ψ z)) := by
      have hev := hpb_c0 2
      have h1 : pderiv3 1 (fun w => pullbackMetric3 h Ψ w 2 0) z =
          pderiv3 1 (fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i 2 * ζ (Ψ w) i) z := by
        change fderiv ℝ (fun w => pullbackMetric3 h Ψ w 2 0) z (basisVec3 1) =
          fderiv ℝ (fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i 2 * ζ (Ψ w) i) z (basisVec3 1)
        rw [hev.fderiv_eq]
      rw [h1, hpderiv3_sum (fun i w => jacMatrix3 Ψ w i 2 * ζ (Ψ w) i)
        (fun i => (hJ_d i 2).fun_mul (hζ_comp_d i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpderiv3_mul (hJ_d i 2) (hζ_comp_d i) 1, pderiv3_comp_vec3 (hζ_dq i) hΨ_dz 1]
      rfl
    have hp2_10 :
        pderiv3 2 (fun w => pullbackMetric3 h Ψ w 1 0) z =
          ∑ i : Fin 3, (pderiv3 1 (pderiv3 2 (fun w => Ψ w i)) z * ζ (Ψ z) i +
            jacMatrix3 Ψ z i 1 * ∑ j : Fin 3, jacMatrix3 Ψ z j 2 * pderiv3 j (fun q => ζ q i) (Ψ z)) := by
      have hev := hpb_c0 1
      have h1 : pderiv3 2 (fun w => pullbackMetric3 h Ψ w 1 0) z =
          pderiv3 2 (fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i 1 * ζ (Ψ w) i) z := by
        change fderiv ℝ (fun w => pullbackMetric3 h Ψ w 1 0) z (basisVec3 2) =
          fderiv ℝ (fun w => ∑ i : Fin 3, jacMatrix3 Ψ w i 1 * ζ (Ψ w) i) z (basisVec3 2)
        rw [hev.fderiv_eq]
      rw [h1, hpderiv3_sum (fun i w => jacMatrix3 Ψ w i 1 * ζ (Ψ w) i)
        (fun i => (hJ_d i 1).fun_mul (hζ_comp_d i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpderiv3_mul (hJ_d i 1) (hζ_comp_d i) 2, pderiv3_comp_vec3 (hζ_dq i) hΨ_dz 2]
      have hcomm : pderiv3 2 (fun w => jacMatrix3 Ψ w i 1) z =
          pderiv3 1 (pderiv3 2 (fun w => Ψ w i)) z := by
        change pderiv3 2 (pderiv3 1 (fun w => Ψ w i)) z = _
        exact (pderiv3_comm 1 2 (hΨ_cd2 i)).symm
      rw [hcomm]
    rw [hp1_20, hp2_10]
    have hdiff_curl :
        (∑ i : Fin 3, (pderiv3 1 (pderiv3 2 (fun w => Ψ w i)) z * ζ (Ψ z) i +
          jacMatrix3 Ψ z i 2 * ∑ j : Fin 3, jacMatrix3 Ψ z j 1 * pderiv3 j (fun q => ζ q i) (Ψ z))) -
        (∑ i : Fin 3, (pderiv3 1 (pderiv3 2 (fun w => Ψ w i)) z * ζ (Ψ z) i +
          jacMatrix3 Ψ z i 1 * ∑ j : Fin 3, jacMatrix3 Ψ z j 2 * pderiv3 j (fun q => ζ q i) (Ψ z))) =
        ∑ j : Fin 3, ∑ i : Fin 3,
          jacMatrix3 Ψ z j 1 * jacMatrix3 Ψ z i 2 *
            (pderiv3 j (fun q => ζ q i) (Ψ z) - pderiv3 i (fun q => ζ q j) (Ψ z)) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hdiff_curl]
    have hcurl_sub : ∀ j i : Fin 3,
        pderiv3 j (fun q => ζ q i) (Ψ z) - pderiv3 i (fun q => ζ q j) (Ψ z) =
          2 * ((pderiv3 j ρ (Ψ z) / ρ (Ψ z)) * ζ (Ψ z) i -
               (pderiv3 i ρ (Ψ z) / ρ (Ψ z)) * ζ (Ψ z) j) :=
      fun j i => hK_curl (Ψ z) hq j i
    simp_rw [hcurl_sub]
    have hρ_comp_d : DifferentiableAt ℝ (fun w => ρ (Ψ w)) z :=
      hρ_dq.comp z (differentiableAt_pi.mpr hΨ_dz)
    have hρ2_p : ∀ c : Fin 3,
        pderiv3 c (fun w => (ρ (Ψ w)) ^ 2) z =
          2 * ρ (Ψ z) * ∑ j : Fin 3, jacMatrix3 Ψ z j c * pderiv3 j ρ (Ψ z) := by
      intro c
      have hsq : (fun w => (ρ (Ψ w)) ^ 2) = fun w => ρ (Ψ w) * ρ (Ψ w) := by ext w; ring
      rw [hsq, hpderiv3_mul hρ_comp_d hρ_comp_d c, pderiv3_comp_vec3 hρ_dq hΨ_dz c]
      ring
    have hpb20 : pullbackMetric3 h Ψ z 2 0 = ∑ i : Fin 3, jacMatrix3 Ψ z i 2 * ζ (Ψ z) i :=
      (hpb_c0 2).self_of_nhds
    have hpb10 : pullbackMetric3 h Ψ z 1 0 = ∑ i : Fin 3, jacMatrix3 Ψ z i 1 * ζ (Ψ z) i :=
      (hpb_c0 1).self_of_nhds
    rw [hρ2_p 1, hρ2_p 2, hpb20, hpb10]
    have hρ_ne : ρ (Ψ z) ≠ 0 := ne_of_gt (hρ_pos (Ψ z) hq)
    simp only [Fin.sum_univ_three]
    field_simp [hρ_ne]
    ring

/-- A transverse vector in the initial slice, with a linear time correction, maps
to the sum of that vector and the corresponding multiple of the generator. -/
private lemma flow_slice_column
    {ψ_fl : Vec3 → ℝ → Vec3} {q₀ Z : Vec3} {Ψ : Vec3 → Vec3}
    (hψ_d0 : DifferentiableAt ℝ (uncurry ψ_fl) (q₀, 0))
    (hfd_q : HasFDerivAt (fun q : Vec3 => uncurry ψ_fl (q, 0))
      (ContinuousLinearMap.id ℝ Vec3) q₀)
    (hfd_τ : HasDerivAt (fun τ : ℝ => uncurry ψ_fl (q₀, τ)) Z 0)
    (hΨ : ∀ i, DifferentiableAt ℝ (fun z => Ψ z i) 0)
    (u E : Vec3) (c : ℝ) (hline : ∀ t : ℝ, Ψ (t • u) = ψ_fl (q₀ + t • E) (c * t)) :
    (jacMatrix3 Ψ 0).mulVec u = E + c • Z := by
  have hfd_prod : ∀ (v : Vec3) (a : ℝ),
      fderiv ℝ (uncurry ψ_fl) (q₀, 0) (v, a) = v + a • Z := by
    intro v a
    have hdecomp : (v, a) = (v, (0 : ℝ)) + ((0 : Vec3), a) := by ext <;> simp
    rw [hdecomp, map_add]
    have h1 : fderiv ℝ (uncurry ψ_fl) (q₀, 0) (v, 0) = v := by
      have hc := hψ_d0.hasFDerivAt.comp q₀ ((ContinuousLinearMap.inl ℝ Vec3 ℝ).hasFDerivAt)
      exact congr_arg (fun L => L v) (hc.unique hfd_q)
    have h2 : fderiv ℝ (uncurry ψ_fl) (q₀, 0) (0, a) = a • Z := by
      have hinr : HasDerivAt (fun τ : ℝ => (q₀, τ)) ((0 : Vec3), (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) q₀).prodMk (hasDerivAt_id (0 : ℝ))
      have hc := (hψ_d0.hasFDerivAt.comp_hasDerivAt 0 hinr).unique hfd_τ
      have hsm : ((0 : Vec3), a) = a • ((0 : Vec3), (1 : ℝ)) := by ext <;> simp
      rw [hsm, map_smul, hc]
    rw [h1, h2]
  have harg : HasDerivAt (fun t : ℝ => (q₀ + t • E, c * t)) (E, c) 0 := by
    have hq : HasDerivAt (fun t : ℝ => q₀ + t • E) E 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const E).const_add q₀
    have ht : HasDerivAt (fun t : ℝ => c * t) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    exact hq.prodMk ht
  have hbase : HasFDerivAt (uncurry ψ_fl) (fderiv ℝ (uncurry ψ_fl) (q₀, 0))
      (q₀ + (0 : ℝ) • E, c * 0) := by simpa using hψ_d0.hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => Ψ (t • u)) (E + c • Z) 0 := by
    simp_rw [hline]
    rw [← hfd_prod]
    exact hbase.comp_hasDerivAt 0 harg
  ext i
  have hp : HasDerivAt (fun t : ℝ => Ψ (t • u) i) ((E + c • Z) i) 0 :=
    (coordCLM3 i).hasFDerivAt.comp_hasDerivAt 0 hc
  have hu : ∀ j, HasDerivAt (fun t : ℝ => (t • u) j) (u j) 0 :=
    fun j => by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (u j)
  have hd := hasDerivAt_comp_vec3 (γ := fun t : ℝ => t • u)
    (f := fun z => Ψ z i) (by simpa using hΨ i) hu
  simpa [dirDeriv3, jacMatrix3, Matrix.mulVec, dotProduct, mul_comm] using hd.unique hp

/-- Restrict the local ODE flow so that it preserves both the subgraph and
its boundary. A nonzero timelike generator tangent to a Lipschitz graph
must have nonzero projection to the base of that graph. -/
private lemma local_flow_preserves_graph
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ}
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3}
    {L : Matrix (Fin 3) (Fin 3) ℝ} {ρ_x δ_s C' K_lip : ℝ} {v : Vec2 → ℝ}
    (hbox : IsOneSidedSemiconvexGraphBox4 S P H q₀ L ρ_x δ_s C' K_lip v)
    {ρ₁ δ₁ : ℝ} (hρ₁_pos : 0 < ρ₁) (hρ₁_lt : ρ₁ < ρ_x) (Z₃_tilde : VecField3) :
    let h := quotientMetric3 S
    let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
    let x_coord : Vec3 → Vec2 := fun q => projVec2 (L⁻¹.mulVec (q - q₀))
    let s_coord : Vec3 → ℝ := fun q => (L⁻¹.mulVec (q - q₀)) 2
    let W_raw : Set Vec3 :=
      {q : Vec3 | x_coord q ∈ euclidBall2 0 ρ₁ ∧ s_coord q ∈ Ioo (-δ₁) δ₁}
    let W₁ : Set Vec3 := {q ∈ W_raw | quadForm3 (h q) (Z₃_tilde q) < 0}
    let w₀ : Vec3 := L⁻¹.mulVec (Z₃_tilde q₀)
    ContDiff ℝ (⊤ : ℕ∞) x_coord → ContDiff ℝ (⊤ : ℕ∞) s_coord →
    (∀ q : Vec3, q₀ + L.mulVec (splitVec3 (x_coord q) (s_coord q)) = q) →
    (∀ (x : Vec2) (s : ℝ),
      x_coord (q₀ + L.mulVec (splitVec3 x s)) = x ∧
      s_coord (q₀ + L.mulVec (splitVec3 x s)) = s) →
    (∀ q ∈ W_raw, s_coord q < v (x_coord q) →
      q ∈ extDomain3 S P H ∧ Z₃_tilde q = Z₃ q) →
    IsOpen W₁ → q₀ ∈ W₁ → ContDiffOn ℝ (⊤ : ℕ∞) Z₃_tilde W₁ →
    ∃ (r_fl ε_fl r_fl2 ε_fl2 : ℝ) (ψ_fl : Vec3 → ℝ → Vec3),
      0 < r_fl ∧ 0 < ε_fl ∧ 0 < r_fl2 ∧ 0 < ε_fl2 ∧ r_fl2 ≤ r_fl ∧ ε_fl2 ≤ ε_fl ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (uncurry ψ_fl) (Metric.ball q₀ r_fl ×ˢ Ioo (-ε_fl) ε_fl) ∧
      (∀ x ∈ Metric.ball q₀ r_fl, ψ_fl x 0 = x) ∧
      (∀ x ∈ Metric.ball q₀ r_fl, ∀ t ∈ Ioo (-ε_fl) ε_fl,
        ψ_fl x t ∈ W₁ ∧ HasDerivAt (ψ_fl x) (Z₃_tilde (ψ_fl x t)) t) ∧
      (∀ q ∈ Metric.ball q₀ r_fl2, ∀ τ ∈ Ioo (-ε_fl2) ε_fl2,
        s_coord (ψ_fl q τ) < v (x_coord (ψ_fl q τ)) ↔ s_coord q < v (x_coord q)) ∧
      (∀ q ∈ Metric.ball q₀ r_fl2,
        s_coord q = v (x_coord q) →
        ∀ τ ∈ Ioo (-ε_fl2) ε_fl2, s_coord (ψ_fl q τ) = v (x_coord (ψ_fl q τ))) ∧
      0 < (w₀ 0) ^ 2 + (w₀ 1) ^ 2 := by
  intro h Z₃ x_coord s_coord W_raw W₁ w₀ hx_coord_cd hs_coord_cd hxs_inv hxs_chart
    hZ₃_tilde_eq_under hW₁_open hq₀_W₁ hZ₃_cd_W₁
  have hZ_q0_timelike := hq₀_W₁.2
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hZ₃_kill_W : IsKillingField3 Z₃ h (extDomain3 S P H) :=
    isKillingField3_spatialProj_of_commuting_killing4 S hadm.W_open
      (hadm.W_sub_Q.trans S.Q_sub_Ω₃) hpflow.killing hpflow.commutes_stationary
  let e_L := linearChartHomeomorph3 q₀ L hbox.det_unit
  obtain ⟨r_fl, ε_fl, ψ_fl, hr_fl_pos, hε_fl_pos, hball_fl_sub, hψ_fl_cd, hψ_fl_zero, hψ_fl_ode⟩ :=
    exists_smooth_ode_flow hW₁_open hZ₃_cd_W₁ q₀ hq₀_W₁
  have hH_closed : IsClosed H := hfam.H_compact.isClosed
  have hv_cont_B : ContinuousOn v (euclidBall2 0 ρ_x) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (2 * K_lip), div_pos hε (by linarith [hbox.K_pos]), fun y hy hxy => ?_⟩
    rw [Real.dist_eq]
    have h1 := hbox.v_lip x hx y hy
    have h2 : euclidNorm2 (y - x) ≤ 2 * dist y x := by
      have hsq := euclidSq2_le_two_mul_norm_sq (y - x)
      have hrt := Real.sqrt_le_sqrt hsq
      rw [← sq_euclidNorm2, Real.sqrt_sq (euclidNorm2_nonneg _)] at hrt
      have hr2 : Real.sqrt (2 * ‖y - x‖ ^ 2) ≤ 2 * ‖y - x‖ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖y - x‖)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖y - x‖])
      simpa [dist_eq_norm] using hrt.trans hr2
    have h3 : K_lip * euclidNorm2 (y - x) < K_lip * (2 * (ε / (2 * K_lip))) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt h2 (by linarith [hxy])) hbox.K_pos
    have h4 : K_lip * (2 * (ε / (2 * K_lip))) = ε := by
      field_simp [ne_of_gt hbox.K_pos]
    linarith
  have hflow_under_inv : ∀ p ∈ Metric.ball q₀ r_fl,
      s_coord p < v (x_coord p) →
      ∀ τ ∈ Ioo (-ε_fl) ε_fl,
        s_coord (ψ_fl p τ) < v (x_coord (ψ_fl p τ)) ∧
        ψ_fl p τ = spatialProj4 (Φ τ (spacetimePoint4 0 p)) := by
    intro p hp hp_lt τ hτ
    have hp_W₁ : p ∈ W₁ := hball_fl_sub hp
    have hp_ext : p ∈ extDomain3 S P H := (hZ₃_tilde_eq_under p hp_W₁.1 hp_lt).1
    have hp_cyl : spacetimePoint4 0 p ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 p).mpr hp_ext
    let η_true : ℝ → Vec3 := fun u => spatialProj4 (Φ u (spacetimePoint4 0 p))
    have hη_true_ext : ∀ u : ℝ, η_true u ∈ extDomain3 S P H :=
      fun u => hpflow.flow_maps u (spacetimePoint4 0 p) hp_cyl
    obtain ⟨hZ_stat, _, _⟩ := maximal_ext_stationary_Z hfam
    have hη_true_hd : ∀ u : ℝ, ∀ i : Fin 3,
        HasDerivAt (fun r => η_true r i) (Z₃ (η_true u) i) u := by
      intro u i
      have hd4 := hpflow.hasDerivAt_flow (isOpen_stationaryCylinder4 hadm.W_open)
        hp_cyl u i.succ
      have hΦ_eta : Φ u (spacetimePoint4 0 p) =
          spacetimePoint4 (Φ u (spacetimePoint4 0 p) 0) (η_true u) :=
        (spacetimePoint4_eta _).symm
      have hZ_eq : Z (Φ u (spacetimePoint4 0 p)) i.succ = Z₃ (η_true u) i := by
        dsimp [Z₃, spatialProj4]
        conv_lhs => rw [hΦ_eta, hZ_stat (η_true u) (hη_true_ext u)]
      rwa [hZ_eq] at hd4
    let g_gap : ℝ → ℝ := fun r =>
      s_coord (ψ_fl p (r * τ)) - v (x_coord (ψ_fl p (r * τ)))
    have hrτ_mem : ∀ r ∈ Icc (0 : ℝ) 1, r * τ ∈ Ioo (-ε_fl) ε_fl := by
      intro r hr
      exact ⟨by nlinarith [hτ.1, hτ.2, hr.1, hr.2, hε_fl_pos],
             by nlinarith [hτ.1, hτ.2, hr.1, hr.2, hε_fl_pos]⟩
    have hψ_cont_r : ContinuousOn (fun r => ψ_fl p (r * τ)) (Icc 0 1) := by
      have hc : ContinuousOn (fun r : ℝ => (p, r * τ)) (Icc 0 1) :=
        continuousOn_const.prodMk (continuous_id.mul continuous_const).continuousOn
      exact hψ_fl_cd.continuousOn.comp hc fun r hr => ⟨hp, hrτ_mem r hr⟩
    have hgap_cont : ContinuousOn g_gap (Icc 0 1) := by
      have hs_c : ContinuousOn (fun r => s_coord (ψ_fl p (r * τ))) (Icc 0 1) :=
        hs_coord_cd.continuous.comp_continuousOn hψ_cont_r
      have hx_c : ContinuousOn (fun r => x_coord (ψ_fl p (r * τ))) (Icc 0 1) :=
        hx_coord_cd.continuous.comp_continuousOn hψ_cont_r
      have hmaps_x : MapsTo (fun r => x_coord (ψ_fl p (r * τ))) (Icc 0 1) (euclidBall2 0 ρ_x) := by
        intro r hr
        have hw : ψ_fl p (r * τ) ∈ W₁ := (hψ_fl_ode p hp (r * τ) (hrτ_mem r hr)).1
        have hx1 := hw.1.1
        rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
        rw [mem_euclidBall2_iff_norm hbox.ρ_pos]
        linarith
      exact hs_c.sub (hv_cont_B.comp hx_c hmaps_x)
    have hagrees_until : ∀ r₁ ∈ Icc (0 : ℝ) 1,
        (∀ r ∈ Icc 0 r₁, g_gap r < 0) →
        ∀ r ∈ Icc 0 r₁, ψ_fl p (r * τ) = η_true (r * τ) := by
      intro r₁ hr₁ hneg_on
      have hZ₃_cd1 : ContDiffOn ℝ 1 Z₃ (extDomain3 S P H) :=
        (contDiffOn_pi.mpr hZ₃_kill_W.smooth).of_le (by simp)
      by_cases hτ0 : τ = 0
      · intro r _
        simp only [hτ0, mul_zero, hψ_fl_zero p hp, η_true,
          hpflow.flow_zero (spacetimePoint4 0 p) hp_cyl, spatialProj4_spacetimePoint4]
      · rcases lt_or_gt_of_ne hτ0 with hτ_neg | hτ_pos
        · intro r hr
          have ha_le : r₁ * τ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr₁.1 (le_of_lt hτ_neg)
          have hmem_Icc : ∀ u ∈ Icc (r₁ * τ) 0,
              u / τ ∈ Icc 0 r₁ ∧ (u / τ) * τ = u := by
            intro u hu
            refine ⟨⟨div_nonneg_of_nonpos hu.2 (le_of_lt hτ_neg), ?_⟩, div_mul_cancel₀ u hτ0⟩
            rw [div_le_iff_of_neg hτ_neg]; linarith [hu.1]
          have heq := ode_unique_on_Icc hadm.W_open hZ₃_cd1
            (γ₁ := ψ_fl p) (γ₂ := η_true) (a := r₁ * τ) (b := 0) (t₀ := 0)
            ⟨ha_le, le_refl 0⟩
            (fun u hu => by
              obtain ⟨hur, hu_eq⟩ := hmem_Icc u hu
              have hw : ψ_fl p u ∈ W₁ := by
                rw [← hu_eq]; exact (hψ_fl_ode p hp _ (hrτ_mem _ ⟨hur.1, le_trans hur.2 hr₁.2⟩)).1
              have hlt : s_coord (ψ_fl p u) < v (x_coord (ψ_fl p u)) := by
                have := hneg_on (u / τ) hur; dsimp [g_gap] at this; rw [hu_eq] at this; linarith
              exact (hZ₃_tilde_eq_under _ hw.1 hlt).1)
            (fun u _ => hη_true_ext u)
            (fun u hu i => by
              obtain ⟨hur, hu_eq⟩ := hmem_Icc u hu
              have hu_Ioo : u ∈ Ioo (-ε_fl) ε_fl := by
                rw [← hu_eq]; exact hrτ_mem _ ⟨hur.1, le_trans hur.2 hr₁.2⟩
              obtain ⟨hw, hhd⟩ := hψ_fl_ode p hp u hu_Ioo
              have hlt : s_coord (ψ_fl p u) < v (x_coord (ψ_fl p u)) := by
                have := hneg_on (u / τ) hur; dsimp [g_gap] at this; rw [hu_eq] at this; linarith
              have hZeq := (hZ₃_tilde_eq_under _ hw.1 hlt).2
              have hproj : HasDerivAt (fun w => ψ_fl p w i) (Z₃_tilde (ψ_fl p u) i) u :=
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
                  u hhd
              rwa [hZeq] at hproj)
            (fun u _ i => hη_true_hd u i)
            (by rw [hψ_fl_zero p hp]; dsimp [η_true]; rw [hpflow.flow_zero (spacetimePoint4 0 p) hp_cyl]; rfl)
          exact heq (r * τ) ⟨mul_le_mul_of_nonpos_right hr.2 (le_of_lt hτ_neg),
                             mul_nonpos_of_nonneg_of_nonpos hr.1 (le_of_lt hτ_neg)⟩
        · intro r hr
          have hb_ge : 0 ≤ r₁ * τ := mul_nonneg hr₁.1 (le_of_lt hτ_pos)
          have hmem_Icc : ∀ u ∈ Icc 0 (r₁ * τ),
              u / τ ∈ Icc 0 r₁ ∧ (u / τ) * τ = u := by
            intro u hu
            refine ⟨⟨div_nonneg hu.1 (le_of_lt hτ_pos), ?_⟩, div_mul_cancel₀ u hτ0⟩
            rw [div_le_iff₀ hτ_pos]; linarith [hu.2]
          have heq := ode_unique_on_Icc hadm.W_open hZ₃_cd1
            (γ₁ := ψ_fl p) (γ₂ := η_true) (a := 0) (b := r₁ * τ) (t₀ := 0)
            ⟨le_refl 0, hb_ge⟩
            (fun u hu => by
              obtain ⟨hur, hu_eq⟩ := hmem_Icc u hu
              have hw : ψ_fl p u ∈ W₁ := by
                rw [← hu_eq]; exact (hψ_fl_ode p hp _ (hrτ_mem _ ⟨hur.1, le_trans hur.2 hr₁.2⟩)).1
              have hlt : s_coord (ψ_fl p u) < v (x_coord (ψ_fl p u)) := by
                have := hneg_on (u / τ) hur; dsimp [g_gap] at this; rw [hu_eq] at this; linarith
              exact (hZ₃_tilde_eq_under _ hw.1 hlt).1)
            (fun u _ => hη_true_ext u)
            (fun u hu i => by
              obtain ⟨hur, hu_eq⟩ := hmem_Icc u hu
              have hu_Ioo : u ∈ Ioo (-ε_fl) ε_fl := by
                rw [← hu_eq]; exact hrτ_mem _ ⟨hur.1, le_trans hur.2 hr₁.2⟩
              obtain ⟨hw, hhd⟩ := hψ_fl_ode p hp u hu_Ioo
              have hlt : s_coord (ψ_fl p u) < v (x_coord (ψ_fl p u)) := by
                have := hneg_on (u / τ) hur; dsimp [g_gap] at this; rw [hu_eq] at this; linarith
              have hZeq := (hZ₃_tilde_eq_under _ hw.1 hlt).2
              have hproj : HasDerivAt (fun w => ψ_fl p w i) (Z₃_tilde (ψ_fl p u) i) u :=
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
                  u hhd
              rwa [hZeq] at hproj)
            (fun u _ i => hη_true_hd u i)
            (by rw [hψ_fl_zero p hp]; dsimp [η_true]; rw [hpflow.flow_zero (spacetimePoint4 0 p) hp_cyl]; rfl)
          exact heq (r * τ) ⟨mul_nonneg hr.1 (le_of_lt hτ_pos),
                             mul_le_mul_of_nonneg_right hr.2 (le_of_lt hτ_pos)⟩
    have hall_neg : ∀ r ∈ Icc (0 : ℝ) 1, g_gap r < 0 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨r₀, hr₀_Icc, hr₀_nn⟩ := hnot
      let F_nn : Set ℝ := {r ∈ Icc (0 : ℝ) 1 | 0 ≤ g_gap r}
      have hF_closed : IsClosed F_nn :=
        hgap_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hF_ne : F_nn.Nonempty := ⟨r₀, hr₀_Icc, hr₀_nn⟩
      have hF_bdd : BddBelow F_nn := ⟨0, fun r hr => hr.1.1⟩
      let r_star : ℝ := sInf F_nn
      have hr_star_mem : r_star ∈ F_nn := hF_closed.csInf_mem hF_ne hF_bdd
      have hg0 : g_gap 0 < 0 := by
        dsimp [g_gap]; rw [zero_mul, hψ_fl_zero p hp]; linarith [hp_lt]
      have hr_star_pos : 0 < r_star := by
        refine lt_of_le_of_ne hr_star_mem.1.1 fun h0 => ?_
        have := hr_star_mem.2; rw [← h0] at this; linarith [hg0]
      let r_seq : ℕ → ℝ := fun n => r_star * (1 - 1 / ((n : ℝ) + 2))
      have hr_tend : Tendsto r_seq atTop (𝓝 r_star) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := (tendsto_const_nhds (x := r_star)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
        simpa [r_seq] using h2
      have hr_Icc_all : ∀ n : ℕ, r_seq n ∈ Icc (0 : ℝ) 1 ∧ r_seq n < r_star := by
        intro n
        have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hfp : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hden
        have hfl : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one hden]; linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨⟨mul_nonneg (le_of_lt hr_star_pos) (by linarith),
                le_trans (by dsimp [r_seq]; nlinarith [hr_star_pos, hfp]) hr_star_mem.1.2⟩,
               by dsimp [r_seq]; nlinarith [hr_star_pos, hfp]⟩
      have hgap_zero : g_gap r_star = 0 := by
        refine le_antisymm ?_ hr_star_mem.2
        have hseq_lt : ∀ n : ℕ, g_gap (r_seq n) < 0 := by
          intro n
          by_contra hge; push Not at hge
          have hle := csInf_le hF_bdd ⟨(hr_Icc_all n).1, hge⟩
          linarith [(hr_Icc_all n).2, hle]
        have hgtend : Tendsto (g_gap ∘ r_seq) atTop (𝓝 (g_gap r_star)) :=
          (hgap_cont.continuousWithinAt hr_star_mem.1).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hr_tend, Eventually.of_forall fun n => (hr_Icc_all n).1⟩)
        exact le_of_tendsto hgtend (Eventually.of_forall fun n => le_of_lt (hseq_lt n))
      have heq_star : ψ_fl p (r_star * τ) = η_true (r_star * τ) := by
        have heq_n : ∀ n : ℕ, ψ_fl p (r_seq n * τ) = η_true (r_seq n * τ) := by
          intro n
          refine hagrees_until (r_seq n) (hr_Icc_all n).1 (fun r hr => ?_) (r_seq n)
            ⟨(hr_Icc_all n).1.1, le_refl _⟩
          by_contra hge; push Not at hge
          have hle := csInf_le hF_bdd ⟨⟨hr.1, le_trans hr.2 (hr_Icc_all n).1.2⟩, hge⟩
          linarith [hr.2, (hr_Icc_all n).2, hle]
        have ht1 : Tendsto (fun n => ψ_fl p (r_seq n * τ)) atTop (𝓝 (ψ_fl p (r_star * τ))) :=
          (hψ_cont_r.continuousWithinAt hr_star_mem.1).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hr_tend, Eventually.of_forall fun n => (hr_Icc_all n).1⟩)
        have hη_cont : Continuous η_true :=
          continuous_pi fun i => Differentiable.continuous fun u => (hη_true_hd u i).differentiableAt
        have ht2 : Tendsto (fun n => η_true (r_seq n * τ)) atTop (𝓝 (η_true (r_star * τ))) :=
          (hη_cont.comp (continuous_id.mul continuous_const)).tendsto r_star |>.comp hr_tend
        exact tendsto_nhds_unique (ht1.congr' (Eventually.of_forall heq_n)) ht2
      have hq_star_H : ψ_fl p (r_star * τ) ∈ H := by
        have hw : ψ_fl p (r_star * τ) ∈ W₁ :=
          (hψ_fl_ode p hp _ (hrτ_mem r_star hr_star_mem.1)).1
        have hs_eq : s_coord (ψ_fl p (r_star * τ)) = v (x_coord (ψ_fl p (r_star * τ))) :=
          sub_eq_zero.mp hgap_zero
        have hx_ρ : x_coord (ψ_fl p (r_star * τ)) ∈ euclidBall2 0 ρ_x := by
          have hx1 := hw.1.1
          rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
          rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
        have hfr := hbox.graph_in_frontier _ hx_ρ
        rw [← hs_eq, hxs_inv] at hfr
        rw [← hH_closed.closure_eq]; exact hfr.1
      have hq_star_ext : ψ_fl p (r_star * τ) ∈ extDomain3 S P H := by
        rw [heq_star]; exact hη_true_ext (r_star * τ)
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 _ hq_star_H hq_star_ext
    have h1 := hall_neg 1 ⟨zero_le_one, le_refl 1⟩
    have h2 := hagrees_until 1 ⟨zero_le_one, le_refl 1⟩ hall_neg 1 ⟨zero_le_one, le_refl 1⟩
    dsimp [g_gap] at h1
    rw [one_mul] at h1 h2
    exact ⟨by linarith, h2⟩
  obtain ⟨r_fl2, ε_fl2, hr_fl2_pos, hε_fl2_pos, hr_fl2_le, hε_fl2_le, hψ_maps_ball⟩ :
      ∃ r_fl2 ε_fl2 : ℝ, 0 < r_fl2 ∧ 0 < ε_fl2 ∧ r_fl2 ≤ r_fl ∧ ε_fl2 ≤ ε_fl ∧
        ∀ q ∈ Metric.ball q₀ r_fl2, ∀ τ ∈ Ioo (-ε_fl2) ε_fl2,
          ψ_fl q τ ∈ Metric.ball q₀ r_fl := by
    have h0_mem : (q₀, (0 : ℝ)) ∈ Metric.ball q₀ r_fl ×ˢ Ioo (-ε_fl) ε_fl :=
      ⟨Metric.mem_ball_self hr_fl_pos, neg_lt_zero.mpr hε_fl_pos, hε_fl_pos⟩
    have hca : ContinuousAt (uncurry ψ_fl) (q₀, 0) :=
      hψ_fl_cd.continuousOn.continuousAt
        ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds h0_mem)
    have h0_val : uncurry ψ_fl (q₀, 0) = q₀ := hψ_fl_zero q₀ (Metric.mem_ball_self hr_fl_pos)
    obtain ⟨δ_m, hδ_m_pos, hδ_m_ball⟩ := Metric.continuousAt_iff.mp hca (r_fl / 2) (half_pos hr_fl_pos)
    refine ⟨min (r_fl / 2) (δ_m / 2), min (ε_fl / 2) (δ_m / 2),
      lt_min (half_pos hr_fl_pos) (half_pos hδ_m_pos),
      lt_min (half_pos hε_fl_pos) (half_pos hδ_m_pos),
      le_trans (min_le_left _ _) (half_le_self (le_of_lt hr_fl_pos)),
      le_trans (min_le_left _ _) (half_le_self (le_of_lt hε_fl_pos)),
      fun q hq τ hτ => ?_⟩
    have hdist : dist (q, τ) (q₀, (0 : ℝ)) < δ_m := by
      rw [Prod.dist_eq]
      have h1 : dist q q₀ < δ_m / 2 :=
        lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _)
      have h2 : dist τ 0 < δ_m / 2 := by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_lt_of_le (abs_lt.mpr hτ) (min_le_right _ _)
      exact max_lt (by linarith) (by linarith)
    have hlt := hδ_m_ball hdist
    rw [h0_val] at hlt
    dsimp [uncurry] at hlt
    exact Metric.mem_ball.mpr (by linarith [hr_fl_pos])
  have hψ_inv_tau : ∀ q ∈ Metric.ball q₀ r_fl2, ∀ τ ∈ Ioo (-ε_fl2) ε_fl2,
      ψ_fl (ψ_fl q τ) (-τ) = q := by
    intro q hq τ hτ
    have hq1 : q ∈ Metric.ball q₀ r_fl := Metric.ball_subset_ball hr_fl2_le hq
    have hqτ : ψ_fl q τ ∈ Metric.ball q₀ r_fl := hψ_maps_ball q hq τ hτ
    have hZ₃_cd1 : ContDiffOn ℝ 1 Z₃_tilde W₁ := hZ₃_cd_W₁.of_le (by simp)
    rcases le_total 0 τ with h0τ | hτ0
    · have heq := ode_unique_on_Icc hW₁_open hZ₃_cd1
        (γ₁ := fun u => ψ_fl (ψ_fl q τ) (u - τ)) (γ₂ := ψ_fl q)
        (a := 0) (b := τ) (t₀ := τ) ⟨h0τ, le_refl τ⟩
        (fun u hu => (hψ_fl_ode (ψ_fl q τ) hqτ (u - τ)
          ⟨by linarith [hu.1, hτ.2, hε_fl2_le], by linarith [hu.2, hτ.1, hε_fl2_le, hε_fl_pos]⟩).1)
        (fun u hu => (hψ_fl_ode q hq1 u
          ⟨by linarith [hu.1, hε_fl_pos], by linarith [hu.2, hτ.2, hε_fl2_le]⟩).1)
        (fun u hu i => by
          have hd := (hψ_fl_ode (ψ_fl q τ) hqτ (u - τ)
            ⟨by linarith [hu.1, hτ.2, hε_fl2_le],
             by linarith [hu.2, hτ.1, hε_fl2_le, hε_fl_pos]⟩).2
          have hsub : HasDerivAt (fun w => w - τ) 1 u := by
            simpa using (hasDerivAt_id u).sub_const τ
          have hc := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
            (u - τ) hd).comp u hsub
          simpa [Function.comp_def] using hc)
        (fun u hu i =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
            u (hψ_fl_ode q hq1 u
              ⟨by linarith [hu.1, hε_fl_pos], by linarith [hu.2, hτ.2, hε_fl2_le]⟩).2)
        (by rw [sub_self, hψ_fl_zero _ hqτ])
      simpa [zero_sub, hψ_fl_zero q hq1] using heq 0 ⟨le_refl 0, h0τ⟩
    · have heq := ode_unique_on_Icc hW₁_open hZ₃_cd1
        (γ₁ := fun u => ψ_fl (ψ_fl q τ) (u - τ)) (γ₂ := ψ_fl q)
        (a := τ) (b := 0) (t₀ := τ) ⟨le_refl τ, hτ0⟩
        (fun u hu => (hψ_fl_ode (ψ_fl q τ) hqτ (u - τ)
          ⟨by linarith [hu.1, hε_fl_pos], by linarith [hu.2, hτ.1, hε_fl2_le]⟩).1)
        (fun u hu => (hψ_fl_ode q hq1 u
          ⟨by linarith [hu.1, hτ.1, hε_fl2_le], by linarith [hu.2, hε_fl_pos]⟩).1)
        (fun u hu i => by
          have hd := (hψ_fl_ode (ψ_fl q τ) hqτ (u - τ)
            ⟨by linarith [hu.1, hε_fl_pos], by linarith [hu.2, hτ.1, hε_fl2_le]⟩).2
          have hsub : HasDerivAt (fun w => w - τ) 1 u := by
            simpa using (hasDerivAt_id u).sub_const τ
          have hc := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
            (u - τ) hd).comp u hsub
          simpa [Function.comp_def] using hc)
        (fun u hu i =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
            u (hψ_fl_ode q hq1 u
              ⟨by linarith [hu.1, hτ.1, hε_fl2_le], by linarith [hu.2, hε_fl_pos]⟩).2)
        (by rw [sub_self, hψ_fl_zero _ hqτ])
      simpa [zero_sub, hψ_fl_zero q hq1] using heq 0 ⟨hτ0, le_refl 0⟩
  have hflow_under_iff : ∀ q ∈ Metric.ball q₀ r_fl2, ∀ τ ∈ Ioo (-ε_fl2) ε_fl2,
      s_coord (ψ_fl q τ) < v (x_coord (ψ_fl q τ)) ↔ s_coord q < v (x_coord q) := by
    intro q hq τ hτ
    constructor
    · intro hlt_τ
      have hqτ : ψ_fl q τ ∈ Metric.ball q₀ r_fl := hψ_maps_ball q hq τ hτ
      have hneg_τ : -τ ∈ Ioo (-ε_fl) ε_fl :=
        ⟨by linarith [hτ.2, hε_fl2_le], by linarith [hτ.1, hε_fl2_le]⟩
      have hback := (hflow_under_inv (ψ_fl q τ) hqτ hlt_τ (-τ) hneg_τ).1
      rwa [hψ_inv_tau q hq τ hτ] at hback
    · intro hlt
      exact (hflow_under_inv q (Metric.ball_subset_ball hr_fl2_le hq) hlt τ
        ⟨by linarith [hτ.1, hε_fl2_le], by linarith [hτ.2, hε_fl2_le]⟩).1
  have hflow_graph_inv : ∀ q ∈ Metric.ball q₀ r_fl2,
      s_coord q = v (x_coord q) →
      ∀ τ ∈ Ioo (-ε_fl2) ε_fl2, s_coord (ψ_fl q τ) = v (x_coord (ψ_fl q τ)) := by
    intro q hq hseq τ hτ
    have hq_W1 : q ∈ W₁ := hball_fl_sub (Metric.ball_subset_ball hr_fl2_le hq)
    have hnot_lt : ¬ (s_coord (ψ_fl q τ) < v (x_coord (ψ_fl q τ))) := by
      rw [hflow_under_iff q hq τ hτ, hseq]; exact lt_irrefl _
    let δ_q : ℝ := min (s_coord q - (-δ₁)) (r_fl2 - dist q q₀)
    have hδq_pos : 0 < δ_q :=
      lt_min (by linarith [hq_W1.1.2.1]) (sub_pos.mpr (Metric.mem_ball.mp hq))
    let q_n : ℕ → Vec3 := fun n =>
      q₀ + L.mulVec (splitVec3 (x_coord q) (s_coord q - δ_q / ((n : ℝ) + 2)))
    have hqn_tend : Tendsto q_n atTop (𝓝 q) := by
      have h0 : Tendsto (fun n : ℕ => s_coord q - δ_q / ((n : ℝ) + 2)) atTop (𝓝 (s_coord q)) := by
        have hd : Tendsto (fun n : ℕ => δ_q / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := δ_q)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := s_coord q)).sub hd
      have hsp : Tendsto (fun n : ℕ => splitVec3 (x_coord q) (s_coord q - δ_q / ((n : ℝ) + 2)))
          atTop (𝓝 (splitVec3 (x_coord q) (s_coord q))) :=
        continuous_splitVec3.tendsto (x_coord q, s_coord q) |>.comp
          (tendsto_const_nhds.prodMk_nhds h0)
      have hch := e_L.continuous.tendsto (splitVec3 (x_coord q) (s_coord q)) |>.comp hsp
      have heq_q : e_L (splitVec3 (x_coord q) (s_coord q)) = q := hxs_inv q
      rwa [heq_q] at hch
    have hqn_ball : ∀ᶠ n : ℕ in atTop, q_n n ∈ Metric.ball q₀ r_fl2 :=
      hqn_tend.eventually (Metric.isOpen_ball.mem_nhds hq)
    have hψ_q_tend : Tendsto (fun n => ψ_fl (q_n n) τ) atTop (𝓝 (ψ_fl q τ)) := by
      have hca : ContinuousAt (fun y => ψ_fl y τ) q := by
        have hc1 : ContinuousAt (fun y : Vec3 => (y, τ)) q :=
          continuous_id.continuousAt.prodMk continuousAt_const
        have hmem : (q, τ) ∈ Metric.ball q₀ r_fl ×ˢ Ioo (-ε_fl) ε_fl :=
          ⟨Metric.ball_subset_ball hr_fl2_le hq,
           by linarith [hτ.1, hε_fl2_le], by linarith [hτ.2, hε_fl2_le]⟩
        exact ContinuousAt.comp (g := uncurry ψ_fl) (f := fun y : Vec3 => (y, τ))
          (hψ_fl_cd.continuousOn.continuousAt
            ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hmem)) hc1
      exact hca.tendsto.comp hqn_tend
    have hqτ_W1 : ψ_fl q τ ∈ W₁ :=
      (hψ_fl_ode q (Metric.ball_subset_ball hr_fl2_le hq) τ
        ⟨by linarith [hτ.1, hε_fl2_le], by linarith [hτ.2, hε_fl2_le]⟩).1
    have hxqτ_ρ : x_coord (ψ_fl q τ) ∈ euclidBall2 0 ρ_x := by
      have hx1 := hqτ_W1.1.1
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
    have hle_lim : s_coord (ψ_fl q τ) ≤ v (x_coord (ψ_fl q τ)) := by
      have hs_t : Tendsto (fun n => s_coord (ψ_fl (q_n n) τ)) atTop (𝓝 (s_coord (ψ_fl q τ))) :=
        hs_coord_cd.continuous.tendsto _ |>.comp hψ_q_tend
      have hv_t : Tendsto (fun n => v (x_coord (ψ_fl (q_n n) τ))) atTop
          (𝓝 (v (x_coord (ψ_fl q τ)))) :=
        ((hv_cont_B.continuousAt ((isOpen_euclidBall2 0 ρ_x).mem_nhds hxqτ_ρ)).tendsto).comp
          (hx_coord_cd.continuous.tendsto _ |>.comp hψ_q_tend)
      have hev_lt : ∀ᶠ n : ℕ in atTop,
          s_coord (ψ_fl (q_n n) τ) ≤ v (x_coord (ψ_fl (q_n n) τ)) := by
        filter_upwards [hqn_ball] with n hn_b
        have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hfp : 0 < δ_q / ((n : ℝ) + 2) := div_pos hδq_pos hden
        have hc := hxs_chart (x_coord q) (s_coord q - δ_q / ((n : ℝ) + 2))
        have hlt_n : s_coord (q_n n) < v (x_coord (q_n n)) := by
          dsimp [q_n]; rw [hc.1, hc.2, ← hseq]; linarith
        exact le_of_lt ((hflow_under_iff (q_n n) hn_b τ hτ).mpr hlt_n)
      exact le_of_tendsto_of_tendsto hs_t hv_t hev_lt
    exact le_antisymm hle_lim (not_lt.mp hnot_lt)
  have hw₀_xy_pos : 0 < (w₀ 0) ^ 2 + (w₀ 1) ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hw0_0 : w₀ 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w₀ 1)]) (sq_nonneg _))
    have hw0_1 : w₀ 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w₀ 0)]) (sq_nonneg _))
    have hw0_ne : w₀ ≠ 0 := by
      intro h0
      have hZ0 : Z₃_tilde q₀ = 0 := by
        have := congr_arg L.mulVec h0
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hbox.det_unit, Matrix.one_mulVec,
            Matrix.mulVec_zero] at this
        exact this
      rw [hZ0] at hZ_q0_timelike
      unfold quadForm3 bilinForm3 at hZ_q0_timelike; simp at hZ_q0_timelike
    have hw0_2_ne : w₀ 2 ≠ 0 := by
      intro h2; apply hw0_ne; ext i; fin_cases i <;> assumption
    have hq0_b2 : q₀ ∈ Metric.ball q₀ r_fl2 := Metric.mem_ball_self hr_fl2_pos
    have hq0_seq : s_coord q₀ = v (x_coord q₀) := by
      have h0 : q₀ = q₀ + L.mulVec (splitVec3 0 0) := by
        rw [splitVec3_zero, Matrix.mulVec_zero, add_zero]
      have hc := hxs_chart 0 0
      rw [← h0] at hc; rw [hc.1, hc.2, hbox.v_zero]
    let u_curve : ℝ → Vec3 := fun τ => L⁻¹.mulVec (ψ_fl q₀ τ - q₀)
    have hu_hd : ∀ i : Fin 3, HasDerivAt (fun τ => u_curve τ i) (w₀ i) 0 := by
      intro i
      have hd0 := (hψ_fl_ode q₀ (Metric.mem_ball_self hr_fl_pos) 0
        ⟨neg_lt_zero.mpr hε_fl_pos, hε_fl_pos⟩).2
      rw [hψ_fl_zero q₀ (Metric.mem_ball_self hr_fl_pos)] at hd0
      have hfn : (fun τ => u_curve τ i) =
          fun τ => ∑ j : Fin 3, L⁻¹ i j * (ψ_fl q₀ τ j - q₀ j) := by
        ext τ; simp [u_curve, Matrix.mulVec, dotProduct]
      rw [hfn]
      have hsum : HasDerivAt (fun τ => ∑ j : Fin 3, L⁻¹ i j * (ψ_fl q₀ τ j - q₀ j))
          (∑ j : Fin 3, L⁻¹ i j * Z₃_tilde q₀ j) 0 := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have hj : HasDerivAt (fun τ => ψ_fl q₀ τ j) (Z₃_tilde q₀ j) 0 :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt).comp_hasDerivAt
            0 hd0
        simpa using (hj.sub_const (q₀ j)).const_mul (L⁻¹ i j)
      simpa [w₀, Matrix.mulVec, dotProduct] using hsum
    have hu0 : u_curve 0 = 0 := by
      dsimp [u_curve]; rw [hψ_fl_zero q₀ (Metric.mem_ball_self hr_fl_pos), sub_self, Matrix.mulVec_zero]
    let τ_seq : ℕ → ℝ := fun n => ε_fl2 / ((n : ℝ) + 2)
    have hτ_pos : ∀ n : ℕ, 0 < τ_seq n ∧ τ_seq n < ε_fl2 := by
      intro n
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      refine ⟨div_pos hε_fl2_pos hden, ?_⟩
      rw [div_lt_iff₀ hden]; nlinarith [hε_fl2_pos, Nat.cast_nonneg (α := ℝ) n]
    have hτ_tend : Tendsto τ_seq atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ne_of_gt (hτ_pos n).1⟩
      simpa [τ_seq] using (tendsto_const_nhds (x := ε_fl2)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hquot : ∀ i : Fin 3,
        Tendsto (fun n => u_curve (τ_seq n) i / τ_seq n) atTop (𝓝 (w₀ i)) := by
      intro i
      have hsl := (hu_hd i).tendsto_slope_zero
      have hfn : (fun n => u_curve (τ_seq n) i / τ_seq n) =
          (fun t => t⁻¹ • (u_curve (0 + t) i - u_curve 0 i)) ∘ τ_seq := by
        ext n; simp [zero_add, hu0, smul_eq_mul, div_eq_inv_mul]
      rw [hfn]; exact hsl.comp hτ_tend
    have hlip_seq : ∀ n : ℕ,
        |u_curve (τ_seq n) 2 / τ_seq n| ≤
          K_lip * Real.sqrt ((u_curve (τ_seq n) 0 / τ_seq n) ^ 2 +
                             (u_curve (τ_seq n) 1 / τ_seq n) ^ 2) := by
      intro n
      have hτ_Ioo : τ_seq n ∈ Ioo (-ε_fl2) ε_fl2 :=
        ⟨lt_trans (neg_lt_zero.mpr hε_fl2_pos) (hτ_pos n).1, (hτ_pos n).2⟩
      have hseq_n := hflow_graph_inv q₀ hq0_b2 hq0_seq (τ_seq n) hτ_Ioo
      have hW1_n : ψ_fl q₀ (τ_seq n) ∈ W₁ :=
        (hψ_fl_ode q₀ (Metric.mem_ball_self hr_fl_pos) (τ_seq n)
          ⟨by linarith [hτ_Ioo.1, hε_fl2_le], by linarith [hτ_Ioo.2, hε_fl2_le]⟩).1
      have hx_n_ρ : x_coord (ψ_fl q₀ (τ_seq n)) ∈ euclidBall2 0 ρ_x := by
        have hx1 := hW1_n.1.1
        rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
        rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
      have h0_ρ : (0 : Vec2) ∈ euclidBall2 0 ρ_x :=
        ⟨hbox.ρ_pos, by rw [sub_zero, euclidSq2_zero]; exact sq_pos_of_pos hbox.ρ_pos⟩
      have hlip := hbox.v_lip 0 h0_ρ (x_coord (ψ_fl q₀ (τ_seq n))) hx_n_ρ
      simp only [hbox.v_zero, sub_zero, ← hseq_n] at hlip
      have hτp : 0 < τ_seq n := (hτ_pos n).1
      have hdiv := div_le_div_of_nonneg_right hlip (le_of_lt hτp)
      have hlhs : |s_coord (ψ_fl q₀ (τ_seq n))| / τ_seq n = |u_curve (τ_seq n) 2 / τ_seq n| := by
        rw [abs_div, abs_of_pos hτp]
      have hrhs : K_lip * euclidNorm2 (x_coord (ψ_fl q₀ (τ_seq n))) / τ_seq n =
          K_lip * Real.sqrt ((u_curve (τ_seq n) 0 / τ_seq n) ^ 2 +
                             (u_curve (τ_seq n) 1 / τ_seq n) ^ 2) := by
        have hsq_eq : euclidSqFin 2 (x_coord (ψ_fl q₀ (τ_seq n))) / (τ_seq n) ^ 2 =
            (u_curve (τ_seq n) 0 / τ_seq n) ^ 2 + (u_curve (τ_seq n) 1 / τ_seq n) ^ 2 := by
          unfold euclidSqFin
          simp only [Fin.sum_univ_two, x_coord, projVec2, u_curve,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [ne_of_gt hτp]
        rw [mul_div_assoc]; congr 1
        unfold euclidNorm2
        rw [← hsq_eq, Real.sqrt_div (euclidSqFin_nonneg 2 _), Real.sqrt_sq (le_of_lt hτp)]
      rwa [hlhs, hrhs] at hdiv
    have hlhs_t : Tendsto (fun n => |u_curve (τ_seq n) 2 / τ_seq n|) atTop (𝓝 |w₀ 2|) :=
      continuous_abs.continuousAt.tendsto.comp (hquot 2)
    have hrhs_t : Tendsto (fun n =>
        K_lip * Real.sqrt ((u_curve (τ_seq n) 0 / τ_seq n) ^ 2 +
                           (u_curve (τ_seq n) 1 / τ_seq n) ^ 2)) atTop (𝓝 0) := by
      have hsq0 := ((hquot 0).pow 2).add ((hquot 1).pow 2)
      rw [hw0_0, hw0_1] at hsq0; norm_num at hsq0
      have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
      rw [Real.sqrt_zero] at hrt
      simpa using (tendsto_const_nhds (x := K_lip)).mul hrt
    have habs_le0 : |w₀ 2| ≤ 0 := le_of_tendsto_of_tendsto hlhs_t hrhs_t (Eventually.of_forall hlip_seq)
    exact hw0_2_ne (abs_nonpos_iff.mp habs_le0)
  exact ⟨r_fl, ε_fl, r_fl2, ε_fl2, ψ_fl, hr_fl_pos, hε_fl_pos, hr_fl2_pos, hε_fl2_pos,
    hr_fl2_le, hε_fl2_le, hψ_fl_cd, hψ_fl_zero, hψ_fl_ode, hflow_under_iff, hflow_graph_inv,
    hw₀_xy_pos⟩

/-- Skew part of the lowered Killing derivative on the open ergoregion. -/
private lemma quotient_killing_curl
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ}
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ) :
    let h := quotientMetric3 S
    let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
    let ρ : Vec3 → ℝ := fun q =>
      Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
    ∀ q ∈ extDomain3 S P H ∩ S.openErgoregion3, ∀ j i : Fin 3,
      pderiv3 j (fun y => covectorLower3 h Z₃ y i) q -
        pderiv3 i (fun y => covectorLower3 h Z₃ y j) q =
        2 * ((pderiv3 j ρ q / ρ q) * covectorLower3 h Z₃ q i -
             (pderiv3 i ρ q / ρ q) * covectorLower3 h Z₃ q j) := by
  intro h Z₃ ρ
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hh_cd_Ω : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm_erg : ∀ q ∈ S.openErgoregion3, (h q).IsSymm :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S hq).symm
  have hh_det_erg : ∀ q ∈ S.openErgoregion3, IsUnit (h q).det :=
    fun q hq => isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq).det_neg)
  obtain ⟨hρ_cd_Wp, hρ_props_Wp, hcovZ_Wp, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
  have hZ₃_kill_W : IsKillingField3 Z₃ h (extDomain3 S P H) :=
    isKillingField3_spatialProj_of_commuting_killing4 S hadm.W_open
      (hadm.W_sub_Q.trans S.Q_sub_Ω₃) hpflow.killing hpflow.commutes_stationary
  intro q hq j i
  have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq.2.1
  have hsym_q : ∀ a b : Fin 3, h q b a = h q a b := fun a b => by
    have := congr_fun (congr_fun (hh_symm_erg q hq.2) a) b
    simpa [Matrix.transpose_apply] using this
  have hp_hsym : ∀ k : Fin 3,
      pderiv3 k (fun y => h y j i) q = pderiv3 k (fun y => h y i j) q := by
    intro k
    have hev : (fun y => h y j i) =ᶠ[𝓝 q] (fun y => h y i j) := by
      filter_upwards [S.isOpen_openErgoregion3.mem_nhds hq.2] with y hy
      have := congr_fun (congr_fun (hh_symm_erg y hy) i) j
      simpa [Matrix.transpose_apply] using this
    unfold pderiv3; rw [hev.fderiv_eq]
  have hchr_sym : ∀ s : Fin 3, christoffel3 h q s j i = christoffel3 h q s i j := by
    intro s; unfold christoffel3 Coordinate.christoffel
    simp only [Fin.sum_univ_three, hp_hsym]; ring
  have hdiff_eq :
      pderiv3 j (fun y => covectorLower3 h Z₃ y i) q -
        pderiv3 i (fun y => covectorLower3 h Z₃ y j) q =
      covDerivCovec3 h Z₃ q j i - covDerivCovec3 h Z₃ q i j := by
    unfold covDerivCovec3
    simp_rw [hchr_sym]; ring
  have hcov_lower : ∀ a b : Fin 3,
      covDerivCovec3 h Z₃ q a b =
        ∑ m : Fin 3, h q b m * covDerivAlongVec3 h (basisVec3 a) Z₃ q m := by
    intro a b
    have hh_dq : ∀ k l : Fin 3, DifferentiableAt ℝ (fun y => h y k l) q := fun k l =>
      (((hh_cd_Ω k l).contDiffAt (S.isOpen_Ω₃.mem_nhds hqΩ)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hZ_dq : ∀ k : Fin 3, DifferentiableAt ℝ (fun y => Z₃ y k) q := fun k =>
      (((hZ₃_kill_W.smooth k).contDiffAt (hadm.W_open.mem_nhds hq.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp_zeta :
        pderiv3 a (fun y => covectorLower3 h Z₃ y b) q =
          ∑ m : Fin 3, (pderiv3 a (fun y => h y b m) q * Z₃ q m +
            h q b m * pderiv3 a (fun y => Z₃ y m) q) := by
      unfold covectorLower3 pderiv3
      have hsum : HasFDerivAt (fun y => ∑ m : Fin 3, h y b m * Z₃ y m)
          (∑ m : Fin 3, (Z₃ q m • fderiv ℝ (fun y => h y b m) q +
            h q b m • fderiv ℝ (fun y => Z₃ y m) q)) q :=
        HasFDerivAt.fun_sum fun m _ => by
          have hm := (hh_dq b m).hasFDerivAt.fun_mul (hZ_dq m).hasFDerivAt
          rw [add_comm] at hm; exact hm
      rw [hsum.fderiv]
      simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hp_h_chr : ∀ m : Fin 3,
        pderiv3 a (fun y => h y b m) q =
          (∑ k : Fin 3, h q b k * christoffel3 h q k a m) +
          (∑ k : Fin 3, h q m k * christoffel3 h q k a b) := by
      intro m
      have h1 : pderiv3 a (fun y => h y b m) q =
          ∑ s : Fin 3, (christoffel3 h q s a b * h q s m +
            christoffel3 h q s a m * h q b s) :=
        pderiv3_quotientMetric3_eq_christoffel_sum S hq.2 a b m
      rw [h1, Finset.sum_add_distrib, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by ring
      · refine Finset.sum_congr rfl fun k _ => by rw [hsym_q m k]; ring
    unfold covDerivCovec3 covDerivAlongVec3
    rw [hp_zeta]
    unfold covectorLower3
    simp_rw [hp_h_chr]
    fin_cases a <;>
      simp only [basisVec3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, ite_mul, one_mul, zero_mul, Fin.sum_univ_three] <;>
      (rw [hsym_q 1 0, hsym_q 2 0, hsym_q 2 1]; ring)
  have hK_val : ∀ a b : Fin 3,
      covDerivCovec3 h Z₃ q a b =
        (pderiv3 a ρ q / ρ q) * covectorLower3 h Z₃ q b -
        (pderiv3 b ρ q / ρ q) * covectorLower3 h Z₃ q a := by
    intro a b
    have hcov_a : covDerivAlongVec3 h (basisVec3 a) Z₃ q =
        (dirDeriv3 ρ q (basisVec3 a) / ρ q) • Z₃ q -
        (bilinForm3 (h q) (basisVec3 a) (Z₃ q) / ρ q) • gradVec3 h ρ q :=
      hcovZ_Wp q hq (basisVec3 a)
    rw [hcov_lower a b, hcov_a]
    have hdir_a : dirDeriv3 ρ q (basisVec3 a) = pderiv3 a ρ q := by
      unfold dirDeriv3 basisVec3; simp [ite_mul]
    have hbil_a : bilinForm3 (h q) (basisVec3 a) (Z₃ q) = covectorLower3 h Z₃ q a := by
      unfold bilinForm3 covectorLower3 basisVec3
      simp [Fin.sum_univ_three]
    have hgrad_b : (∑ m : Fin 3, h q b m * gradVec3 h ρ q m) = pderiv3 b ρ q := by
      unfold gradVec3
      have hu : IsUnit (h q).det := hh_det_erg q hq.2
      have hhhinv : ∀ k : Fin 3,
          (∑ m : Fin 3, h q b m * (h q)⁻¹ m k) = if b = k then 1 else 0 := fun k => by
        have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (h q) hu) b) k
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      have hrw : (∑ m : Fin 3, h q b m * ∑ k : Fin 3, (h q)⁻¹ m k * pderiv3 k ρ q) =
          ∑ k : Fin 3, (∑ m : Fin 3, h q b m * (h q)⁻¹ m k) * pderiv3 k ρ q := by
        simp only [Fin.sum_univ_three]; ring
      rw [hrw]; simp [hhhinv]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdir_a, hbil_a]
    have hlin : (∑ m : Fin 3, h q b m *
        (pderiv3 a ρ q / ρ q * Z₃ q m - covectorLower3 h Z₃ q a / ρ q * gradVec3 h ρ q m)) =
        (pderiv3 a ρ q / ρ q) * (∑ m : Fin 3, h q b m * Z₃ q m) -
        (covectorLower3 h Z₃ q a / ρ q) * (∑ m : Fin 3, h q b m * gradVec3 h ρ q m) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hlin, hgrad_b]; unfold covectorLower3; ring
  rw [hdiff_eq, hK_val j i, hK_val i j]; ring

/-- Construct the positive definite optical metric on a transverse slice
and identify its warped form up to the boundary using the Killing equation. -/
private lemma optical_metric_of_flow_chart
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ}
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} {δ_ϕ r_y r_s : ℝ} (hδ_ϕ_pos : 0 < δ_ϕ)
    (hr_y_pos : 0 < r_y) (hr_s_pos : 0 < r_s)
    {Z₃_tilde : VecField3} {ρ_tilde : Vec3 → ℝ} {Ψ_flow : Vec3 → Vec3} {v_S : ℝ → ℝ}
    (hv_S_cont : ContinuousOn v_S (Ioo (-r_y) r_y)) :
    let h := quotientMetric3 S
    let B_z : Set Vec3 :=
      {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
    let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
    (∀ z ∈ B_z, Ψ_flow z ∈ S.openErgoregion3) →
    (∀ z ∈ B_z, 0 < ρ_tilde (Ψ_flow z) ∧
      quadForm3 (h (Ψ_flow z)) (Z₃_tilde (Ψ_flow z)) = -(ρ_tilde (Ψ_flow z)) ^ 2) →
    (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i) B_z) →
    (∀ z ∈ B_z, IsUnit (jacMatrix3 Ψ_flow z).det) → Ψ_flow 0 = q₀ →
    (∀ z ∈ B_z, ∀ i : Fin 3, pderiv3 0 (fun w => Ψ_flow w i) z = Z₃_tilde (Ψ_flow z) i) →
    bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0]) = 0 →
    bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1]) = 0 →
    IsOpen {z ∈ B_z | z 2 < v_S (z 1)} →
    (∀ z ∈ B_z, z 2 < v_S (z 1) → Ψ_flow z ∈ extDomain3 S P H ∧
      Z₃_tilde (Ψ_flow z) = spatialProj4 (Z (spacetimePoint4 0 (Ψ_flow z)))) →
    ∃ (ρ_sq : Vec2 → ℝ) (β_fl : Fin 2 → Vec2 → ℝ) (q_opt : Sym2Field2),
      ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq U₂ ∧
      (∀ p ∈ U₂, 0 < ρ_sq p) ∧
      (∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a) U₂) ∧
      β_fl 0 0 = 0 ∧ β_fl 1 0 = 0 ∧
      (∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b) U₂) ∧
      (∀ p ∈ U₂, (q_opt p).IsSymm) ∧
      (∀ p ∈ U₂, IsUnit (q_opt p).det) ∧
      (∀ p ∈ U₂, ∀ u : Vec2, u ≠ 0 → 0 < quadForm2 (q_opt p) u) ∧
      (∀ z ∈ B_z, z 2 ≤ v_S (z 1) →
        pullbackMetric3 h Ψ_flow z = opticalWarpedMetric3 ρ_sq β_fl q_opt z ∧
        (∀ k a b : Fin 3,
          christoffel3 (pullbackMetric3 h Ψ_flow) z k a b =
            christoffel3 (opticalWarpedMetric3 ρ_sq β_fl q_opt) z k a b) ∧
        pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z)) := by
  intro h B_z U₂ hΨ_erg hρ_Z hΨ_cd_Bz hdet hΨ_flow_0 hΨ_flow_p0 horth_col1 horth_col2
    hUlt_open hBz_under
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hh_cd_Ω : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm_erg : ∀ q ∈ S.openErgoregion3, (h q).IsSymm :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S hq).symm
  have hh_det_erg : ∀ q ∈ S.openErgoregion3, IsUnit (h q).det :=
    fun q hq => isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq).det_neg)
  let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
  let ρ : Vec3 → ℝ := fun q =>
    Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
  obtain ⟨hρ_cd_Wp, hρ_props_Wp, _, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
  have hZ₃_kill_W : IsKillingField3 Z₃ h (extDomain3 S P H) :=
    isKillingField3_spatialProj_of_commuting_killing4 S hadm.W_open
      (hadm.W_sub_Q.trans S.Q_sub_Ω₃) hpflow.killing hpflow.commutes_stationary
  have hBz_open : IsOpen B_z :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))
  have hU₂_open : IsOpen U₂ :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have h0_Bz : (0 : Vec3) ∈ B_z :=
    ⟨⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩,
     ⟨neg_lt_zero.mpr hr_y_pos, hr_y_pos⟩,
     ⟨neg_lt_zero.mpr hr_s_pos, hr_s_pos⟩⟩
  let h_fl : Sym2Field3 := pullbackMetric3 h Ψ_flow
  have hh_fl_cd : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h_fl z a b) B_z := by
    intro a b
    have hfn : (fun z => h_fl z a b) =
        fun z => ∑ i : Fin 3, ∑ j : Fin 3,
          jacMatrix3 Ψ_flow z i a * h (Ψ_flow z) i j * jacMatrix3 Ψ_flow z j b := by
      ext z; unfold h_fl pullbackMetric3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
    rw [hfn]
    have hΨ_pi_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_flow B_z := contDiffOn_pi.mpr hΨ_cd_Bz
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((contDiffOn_jacMatrix3 hBz_open hΨ_cd_Bz i a).mul
        ((hh_cd_Ω i j).comp hΨ_pi_cd
          fun z hz => S.Q_sub_Ω₃ (hΨ_erg _ hz).1)).mul
        (contDiffOn_jacMatrix3 hBz_open hΨ_cd_Bz j b)
  have hh_fl_symm : ∀ z ∈ B_z, (h_fl z).IsSymm := by
    intro z hz
    ext a b
    have hsym := hh_symm_erg (Ψ_flow z) (hΨ_erg _ hz)
    have hij : ∀ i j : Fin 3, h (Ψ_flow z) j i = h (Ψ_flow z) i j := fun i j => by
      have := congr_fun (congr_fun hsym i) j
      simpa [Matrix.transpose_apply] using this
    unfold h_fl pullbackMetric3
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hij 1 0, hij 2 0, hij 2 1]; ring
  let emb0 : Vec2 → Vec3 := fun p => ![0, p 0, p 1]
  have hemb0_cd : ContDiff ℝ (⊤ : ℕ∞) emb0 := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_const
    · exact (coordCLM2 0).contDiff
    · exact (coordCLM2 1).contDiff
  have hmaps_U₂_Bz : MapsTo emb0 U₂ B_z :=
    fun p ⟨hp0, hp1⟩ => ⟨⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩, hp0, hp1⟩
  let ρ_sq : Vec2 → ℝ := fun p => -h_fl (emb0 p) 0 0
  have hρ_sq_eq_tilde : ∀ p ∈ U₂, ρ_sq p = (ρ_tilde (Ψ_flow (emb0 p))) ^ 2 := by
    intro p hp
    have hz_Bz : emb0 p ∈ B_z := hmaps_U₂_Bz hp
    have hz_dom : emb0 p ∈ B_z := hz_Bz
    have h00 : h_fl (emb0 p) 0 0 = quadForm3 (h (Ψ_flow (emb0 p))) (Z₃_tilde (Ψ_flow (emb0 p))) := by
      unfold h_fl pullbackMetric3 quadForm3 bilinForm3
      have hp0 : ∀ i : Fin 3, jacMatrix3 Ψ_flow (emb0 p) i 0 = Z₃_tilde (Ψ_flow (emb0 p)) i :=
        fun i => hΨ_flow_p0 (emb0 p) hz_dom i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hp0, Fin.sum_univ_three]; ring
    dsimp [ρ_sq]
    rw [h00, (hρ_Z _ hz_Bz).2, neg_neg]
  have hρ_sq_pos : ∀ p ∈ U₂, 0 < ρ_sq p := by
    intro p hp
    rw [hρ_sq_eq_tilde p hp]
    exact sq_pos_of_pos (hρ_Z _ (hmaps_U₂_Bz hp)).1
  have hρ_sq_cd : ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq U₂ :=
    ((hh_fl_cd 0 0).comp hemb0_cd.contDiffOn hmaps_U₂_Bz).neg
  let β_fl : Fin 2 → Vec2 → ℝ :=
    fun a p => -h_fl (emb0 p) 0 a.succ / ρ_sq p
  have hβ_fl_cd : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a) U₂ :=
    fun a => (((hh_fl_cd 0 a.succ).comp hemb0_cd.contDiffOn hmaps_U₂_Bz).neg).div
      hρ_sq_cd fun p hp => ne_of_gt (hρ_sq_pos p hp)
  have hβ_fl_00 : β_fl 0 0 = 0 := by
    have he0 : emb0 0 = 0 := by ext i; fin_cases i <;> rfl
    have h01 : h_fl 0 0 1 =
        bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0]) := by
      unfold h_fl pullbackMetric3 bilinForm3
      have hp0 : ∀ i : Fin 3, jacMatrix3 Ψ_flow 0 i 0 = Z₃_tilde q₀ i := by
        intro i; rw [← hΨ_flow_0]; exact hΨ_flow_p0 0 h0_Bz i
      simp only [hΨ_flow_0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        hp0, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    dsimp [β_fl]; rw [he0, h01, horth_col1, neg_zero, zero_div]
  have hβ_fl_10 : β_fl 1 0 = 0 := by
    have he0 : emb0 0 = 0 := by ext i; fin_cases i <;> rfl
    have h02 : h_fl 0 0 2 =
        bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1]) := by
      unfold h_fl pullbackMetric3 bilinForm3
      have hp0 : ∀ i : Fin 3, jacMatrix3 Ψ_flow 0 i 0 = Z₃_tilde q₀ i := by
        intro i; rw [← hΨ_flow_0]; exact hΨ_flow_p0 0 h0_Bz i
      simp only [hΨ_flow_0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        hp0, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring
    dsimp [β_fl]; rw [he0, h02, horth_col2, neg_zero, zero_div]
  let q_opt : Sym2Field2 :=
    fun p => Matrix.of fun a b =>
      h_fl (emb0 p) a.succ b.succ / ρ_sq p + β_fl a p * β_fl b p
  have hq_opt_cd : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b) U₂ := by
    intro a b
    dsimp [q_opt]
    exact (((hh_fl_cd a.succ b.succ).comp hemb0_cd.contDiffOn hmaps_U₂_Bz).div
      hρ_sq_cd fun p hp => ne_of_gt (hρ_sq_pos p hp)).add ((hβ_fl_cd a).mul (hβ_fl_cd b))
  have hq_opt_symm : ∀ p ∈ U₂, (q_opt p).IsSymm := by
    intro p hp
    ext a b
    have hsym := hh_fl_symm (emb0 p) (hmaps_U₂_Bz hp)
    have h1 : h_fl (emb0 p) b.succ a.succ = h_fl (emb0 p) a.succ b.succ := by
      have := congr_fun (congr_fun hsym a.succ) b.succ
      simpa [Matrix.transpose_apply] using this
    simp only [q_opt, Matrix.transpose_apply, Matrix.of_apply, h1]
    ring
  have hq_opt_posDef : ∀ p ∈ U₂, ∀ u : Vec2, u ≠ 0 → 0 < quadForm2 (q_opt p) u := by
    intro p hp u hu_ne
    have hz_Bz : emb0 p ∈ B_z := hmaps_U₂_Bz hp
    have hz_dom : emb0 p ∈ B_z := hz_Bz
    let q_pt : Vec3 := Ψ_flow (emb0 p)
    have hq_erg : q_pt ∈ S.openErgoregion3 := (hΨ_erg _ hz_Bz)
    have hlor3 : IsLorentzianMatrix3 (h q_pt) := isLorentzianMatrix3_quotientMetric3 S hq_erg
    have hρ_p_pos : 0 < ρ_sq p := hρ_sq_pos p hp
    have hρ_p_ne : ρ_sq p ≠ 0 := ne_of_gt hρ_p_pos
    let w_z : Vec3 := ![-(β_fl 0 p * u 0 + β_fl 1 p * u 1), u 0, u 1]
    have hw_z_ne : w_z ≠ 0 := by
      intro h0
      apply hu_ne
      ext a; fin_cases a
      · exact congr_fun h0 1
      · exact congr_fun h0 2
    let X_perp : Vec3 := (jacMatrix3 Ψ_flow (emb0 p)).mulVec w_z
    have hJ_unit : IsUnit (jacMatrix3 Ψ_flow (emb0 p)).det := hdet _ hz_Bz
    have hX_perp_ne : X_perp ≠ 0 := by
      intro h0
      apply hw_z_ne
      have := congr_arg (jacMatrix3 Ψ_flow (emb0 p))⁻¹.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJ_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    have hp0_col : (jacMatrix3 Ψ_flow (emb0 p)).mulVec ![1, 0, 0] = Z₃_tilde q_pt := by
      ext i
      simpa [jacMatrix3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        hΨ_flow_p0 (emb0 p) hz_dom i
    have hbil_pull : ∀ v₁ v₂ : Vec3,
        bilinForm3 (h q_pt) ((jacMatrix3 Ψ_flow (emb0 p)).mulVec v₁)
          ((jacMatrix3 Ψ_flow (emb0 p)).mulVec v₂) =
        bilinForm3 (h_fl (emb0 p)) v₁ v₂ := by
      intro v₁ v₂
      unfold h_fl pullbackMetric3 bilinForm3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]; ring
    have horth_Z : bilinForm3 (h q_pt) (Z₃_tilde q_pt) X_perp = 0 := by
      rw [← hp0_col, hbil_pull]
      unfold bilinForm3
      simp only [w_z, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
        zero_mul, one_mul, add_zero]
      dsimp [β_fl, ρ_sq]
      have h00_ne : h_fl (emb0 p) 0 0 ≠ 0 := by
        have := hρ_p_ne; dsimp [ρ_sq] at this; exact neg_ne_zero.mp this
      field_simp [h00_ne]; ring
    have hquad_rel : quadForm3 (h q_pt) X_perp = ρ_sq p * quadForm2 (q_opt p) u := by
      have h1 : quadForm3 (h q_pt) X_perp = quadForm3 (h_fl (emb0 p)) w_z :=
        hbil_pull w_z w_z
      rw [h1]
      have hsym := hh_fl_symm (emb0 p) hz_Bz
      have hs01 : h_fl (emb0 p) 1 0 = h_fl (emb0 p) 0 1 := by
        have := congr_fun (congr_fun hsym 0) 1; simpa [Matrix.transpose_apply] using this
      have hs02 : h_fl (emb0 p) 2 0 = h_fl (emb0 p) 0 2 := by
        have := congr_fun (congr_fun hsym 0) 2; simpa [Matrix.transpose_apply] using this
      have hs12 : h_fl (emb0 p) 2 1 = h_fl (emb0 p) 1 2 := by
        have := congr_fun (congr_fun hsym 1) 2; simpa [Matrix.transpose_apply] using this
      unfold quadForm3 bilinForm3 quadForm2 bilinForm2
      simp only [w_z, q_opt, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.isValue, hs01, hs02]
      have h00_eq : h_fl (emb0 p) 0 0 = -ρ_sq p := by dsimp [ρ_sq]; ring
      have h01_eq : h_fl (emb0 p) 0 1 = -ρ_sq p * β_fl 0 p := by
        dsimp [β_fl]; field_simp [hρ_p_ne]
      have h02_eq : h_fl (emb0 p) 0 2 = -ρ_sq p * β_fl 1 p := by
        dsimp [β_fl]; field_simp [hρ_p_ne]
      have h1_succ : (0 : Fin 2).succ = (1 : Fin 3) := rfl
      have h2_succ : (1 : Fin 2).succ = (2 : Fin 3) := rfl
      simp only [h1_succ, h2_succ, h00_eq, h01_eq, h02_eq, hs12]
      field_simp [hρ_p_ne]; ring
    let u_time : Vec3 := (ρ_tilde q_pt)⁻¹ • Z₃_tilde q_pt
    have hρ_qpt_pos : 0 < ρ_tilde q_pt := (hρ_Z _ hz_Bz).1
    have hu_time_norm : quadForm3 (h q_pt) u_time = -1 := by
      have hsc : quadForm3 (h q_pt) u_time =
          ((ρ_tilde q_pt)⁻¹) ^ 2 * quadForm3 (h q_pt) (Z₃_tilde q_pt) := by
        dsimp [u_time]; unfold quadForm3 bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      have heq : quadForm3 (h q_pt) (Z₃_tilde q_pt) = -(ρ_tilde q_pt) ^ 2 := (hρ_Z _ hz_Bz).2
      rw [hsc, heq]
      field_simp [ne_of_gt hρ_qpt_pos]
    have hu_time_orth : bilinForm3 (h q_pt) u_time X_perp = 0 := by
      have hsc : bilinForm3 (h q_pt) u_time X_perp =
          (ρ_tilde q_pt)⁻¹ * bilinForm3 (h q_pt) (Z₃_tilde q_pt) X_perp := by
        dsimp [u_time]; unfold bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hsc, horth_Z, mul_zero]
    have hX_pos : 0 < quadForm3 (h q_pt) X_perp :=
      lorentzian3_pos_on_orth_unit_timelike hlor3 hu_time_norm hu_time_orth hX_perp_ne
    rw [hquad_rel] at hX_pos
    exact pos_of_mul_pos_right hX_pos (le_of_lt hρ_p_pos)
  have hq_opt_det : ∀ p ∈ U₂, IsUnit (q_opt p).det := by
    intro p hp
    have h00_pos : 0 < q_opt p 0 0 := by
      have h1 := hq_opt_posDef p hp ![1, 0] (by intro h0; have := congr_fun h0 0; norm_num at this)
      unfold quadForm2 bilinForm2 at h1
      simpa [Fin.sum_univ_two] using h1
    have hsym := hq_opt_symm p hp
    have h10 : q_opt p 1 0 = q_opt p 0 1 := by
      have := congr_fun (congr_fun hsym 0) 1; simpa [Matrix.transpose_apply] using this
    let v_orth : Vec2 := ![-q_opt p 0 1, q_opt p 0 0]
    have hv_ne : v_orth ≠ 0 := by
      intro h0; have := congr_fun h0 1; dsimp [v_orth] at this; linarith
    have hv_pos := hq_opt_posDef p hp v_orth hv_ne
    unfold quadForm2 bilinForm2 at hv_pos
    simp only [v_orth, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, h10] at hv_pos
    have hdet_eq : (q_opt p).det = q_opt p 0 0 * q_opt p 1 1 - (q_opt p 0 1) ^ 2 := by
      rw [Matrix.det_fin_two, h10]; ring
    have hprod_pos : 0 < q_opt p 0 0 * (q_opt p).det := by
      rw [hdet_eq]; linarith
    exact isUnit_iff_ne_zero.mpr (ne_of_gt (pos_of_mul_pos_right hprod_pos (le_of_lt h00_pos)))
  have hopt_at_zero_phi : ∀ p ∈ U₂,
      h_fl (emb0 p) = opticalWarpedMetric3 ρ_sq β_fl q_opt (emb0 p) := by
    intro p hp
    have hproj : projYS3 (emb0 p) = p := by ext a; fin_cases a <;> rfl
    have hρ_ne : ρ_sq p ≠ 0 := ne_of_gt (hρ_sq_pos p hp)
    have hsym := hh_fl_symm (emb0 p) (hmaps_U₂_Bz hp)
    have hs10 : h_fl (emb0 p) 1 0 = h_fl (emb0 p) 0 1 := by
      have := congr_fun (congr_fun hsym 0) 1; simpa [Matrix.transpose_apply] using this
    have hs20 : h_fl (emb0 p) 2 0 = h_fl (emb0 p) 0 2 := by
      have := congr_fun (congr_fun hsym 0) 2; simpa [Matrix.transpose_apply] using this
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [opticalWarpedMetric3, hproj, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hs10, hs20]
    · dsimp [ρ_sq]; ring
    · dsimp [β_fl]; field_simp [hρ_ne]
    · dsimp [β_fl]; field_simp [hρ_ne]
    · dsimp [β_fl]; field_simp [hρ_ne]
    · dsimp [q_opt, β_fl]; field_simp [hρ_ne]; ring
    · dsimp [q_opt, β_fl]; field_simp [hρ_ne]; ring
    · dsimp [β_fl]; field_simp [hρ_ne]
    · dsimp [q_opt, β_fl]; field_simp [hρ_ne]; ring
    · dsimp [q_opt, β_fl]; field_simp [hρ_ne]; ring
  let h_opt3 : Sym2Field3 := opticalWarpedMetric3 ρ_sq β_fl q_opt
  have hh_opt3_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h_opt3 z i j) B_z := by
    have hproj_cd : ContDiff ℝ (⊤ : ℕ∞) projYS3 := by
      refine contDiff_pi.mpr fun a => ?_
      fin_cases a
      · exact (coordCLM3 1).contDiff
      · exact (coordCLM3 2).contDiff
    have hmaps_proj : MapsTo projYS3 B_z U₂ := fun z hz => ⟨hz.2.1, hz.2.2⟩
    have hr_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ρ_sq (projYS3 z)) B_z :=
      hρ_sq_cd.comp hproj_cd.contDiffOn hmaps_proj
    have hb_c : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => β_fl a (projYS3 z)) B_z :=
      fun a => (hβ_fl_cd a).comp hproj_cd.contDiffOn hmaps_proj
    have hq_c : ∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => q_opt (projYS3 z) a b) B_z :=
      fun a b => (hq_opt_cd a b).comp hproj_cd.contDiffOn hmaps_proj
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp [h_opt3, opticalWarpedMetric3]
    · exact hr_c.neg
    · exact hr_c.neg.mul (hb_c 0)
    · exact hr_c.neg.mul (hb_c 1)
    · exact hr_c.neg.mul (hb_c 0)
    · exact hr_c.mul ((hq_c 0 0).sub ((hb_c 0).mul (hb_c 0)))
    · exact hr_c.mul ((hq_c 0 1).sub ((hb_c 0).mul (hb_c 1)))
    · exact hr_c.neg.mul (hb_c 1)
    · exact hr_c.mul ((hq_c 1 0).sub ((hb_c 1).mul (hb_c 0)))
    · exact hr_c.mul ((hq_c 1 1).sub ((hb_c 1).mul (hb_c 1)))
  have hK_curl_Wp := quotient_killing_curl hfam
  have hunder_metric_and_beta : ∀ z ∈ B_z, z 2 < v_S (z 1) →
      (∀ i j : Fin 3, h_fl z i j = h_opt3 z i j) ∧
      pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z) := by
    let U_lt_z : Set Vec3 := {w ∈ B_z | w 2 < v_S (w 1)}
    let W_plus : Set Vec3 := extDomain3 S P H ∩ S.openErgoregion3
    have hWp_open : IsOpen W_plus := hadm.W_open.inter S.isOpen_openErgoregion3
    have hmaps_Ult_Wp : MapsTo Ψ_flow U_lt_z W_plus :=
      fun w ⟨hwB, hw_lt⟩ => ⟨(hBz_under w hwB hw_lt).1, (hΨ_erg _ hwB)⟩
    have hΨ_p0_Ult : ∀ w ∈ U_lt_z, ∀ i : Fin 3,
        pderiv3 0 (fun y => Ψ_flow y i) w = Z₃ (Ψ_flow w) i := by
      intro w ⟨hwB, hw_lt⟩ i
      rw [hΨ_flow_p0 w hwB i, (hBz_under w hwB hw_lt).2]
    have hflow_id : ∀ w ∈ U_lt_z,
        (∀ a b : Fin 3, pderiv3 0 (fun y => h_fl y a b) w = 0) ∧
        (pderiv3 1 (fun y => h_fl y 2 0) w - pderiv3 2 (fun y => h_fl y 1 0) w =
          (pderiv3 1 (fun y => (ρ (Ψ_flow y)) ^ 2) w / (ρ (Ψ_flow w)) ^ 2) * h_fl w 2 0 -
          (pderiv3 2 (fun y => (ρ (Ψ_flow y)) ^ 2) w / (ρ (Ψ_flow w)) ^ 2) * h_fl w 1 0) :=
      fun w hw => flow_pullback_phi_deriv_and_closed_beta hUlt_open hWp_open hmaps_Ult_Wp
        (fun i j => (hh_cd_Ω i j).mono fun q hq => S.Q_sub_Ω₃ hq.2.1)
        (fun i => (hΨ_cd_Bz i).mono inter_subset_left)
        (fun i => (hZ₃_kill_W.smooth i).mono inter_subset_left)
        hρ_cd_Wp (fun q hq => (hρ_props_Wp q hq).1)
        hΨ_p0_Ult (fun q hq => hZ₃_kill_W.killing q hq.1) hK_curl_Wp hw
    have hh_fl_eq_emb0 : ∀ w ∈ U_lt_z, ∀ a b : Fin 3,
        h_fl w a b = h_fl (emb0 (projYS3 w)) a b := by
      intro w ⟨hwB, hw_lt⟩ a b
      have hseg : ∀ ϕ ∈ uIcc 0 (w 0), (![ϕ, w 1, w 2] : Vec3) ∈ U_lt_z := by
        intro ϕ hϕ
        have h0_Ioo : (0 : ℝ) ∈ Ioo (-δ_ϕ) δ_ϕ := ⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩
        have hϕ_Ioo : ϕ ∈ Ioo (-δ_ϕ) δ_ϕ :=
          ⟨lt_of_lt_of_le (lt_min h0_Ioo.1 hwB.1.1) hϕ.1,
           lt_of_le_of_lt hϕ.2 (max_lt h0_Ioo.2 hwB.1.2)⟩
        exact ⟨⟨hϕ_Ioo, hwB.2.1, hwB.2.2⟩, hw_lt⟩
      have hconst : ∀ ϕ ∈ uIcc 0 (w 0),
          HasDerivAt (fun r => h_fl ![r, w 1, w 2] a b) 0 ϕ := by
        intro ϕ hϕ
        have hw_ϕ : (![ϕ, w 1, w 2] : Vec3) ∈ B_z := (hseg ϕ hϕ).1
        have hd_fl : DifferentiableAt ℝ (fun y => h_fl y a b) ![ϕ, w 1, w 2] :=
          (((hh_fl_cd a b).contDiffAt (hBz_open.mem_nhds hw_ϕ)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hl : ∀ j : Fin 3,
            HasDerivAt (fun r => (![r, w 1, w 2] : Vec3) j) (basisVec3 0 j) ϕ := by
          intro j; fin_cases j
          · simpa [basisVec3] using hasDerivAt_id' ϕ
          · simpa [basisVec3] using hasDerivAt_const ϕ (w 1)
          · simpa [basisVec3] using hasDerivAt_const ϕ (w 2)
        have hc := hasDerivAt_comp_vec3 hd_fl hl
        have hdd : dirDeriv3 (fun y => h_fl y a b) ![ϕ, w 1, w 2] (basisVec3 0) =
            pderiv3 0 (fun y => h_fl y a b) ![ϕ, w 1, w 2] := by
          unfold dirDeriv3 basisVec3; simp [ite_mul]
        rw [hdd, (hflow_id _ (hseg ϕ hϕ)).1 a b] at hc
        exact hc
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => h_fl ![r, w 1, w 2] a b) (f' := fun _ => (0 : ℝ)) (C := 0)
        (fun ϕ hϕ => (hconst ϕ hϕ).hasDerivWithinAt)
        (fun _ _ => by simp) (convex_uIcc 0 (w 0)) right_mem_uIcc left_mem_uIcc
      simp only [Real.norm_eq_abs, zero_mul, abs_nonpos_iff, sub_eq_zero] at hmvt
      have hw_eta : (![w 0, w 1, w 2] : Vec3) = w := by ext i; fin_cases i <;> rfl
      have he_eta : (![(0 : ℝ), w 1, w 2] : Vec3) = emb0 (projYS3 w) := by
        ext i; fin_cases i <;> rfl
      rw [hw_eta, he_eta] at hmvt
      exact hmvt.symm
    have hh_fl_eq_opt_Ult : ∀ w ∈ U_lt_z, h_fl w = h_opt3 w := by
      intro w hw
      ext a b
      rw [hh_fl_eq_emb0 w hw a b, hopt_at_zero_phi (projYS3 w) ⟨hw.1.2.1, hw.1.2.2⟩]
      rfl
    intro z hz hlt
    refine ⟨fun i j => by rw [hh_fl_eq_opt_Ult z ⟨hz, hlt⟩], ?_⟩
    let p := projYS3 z
    have hp_U2 : p ∈ U₂ := ⟨hz.2.1, hz.2.2⟩
    let z₀ : Vec3 := emb0 p
    have hz₀_Ult : z₀ ∈ U_lt_z :=
      ⟨hmaps_U₂_Bz hp_U2, by dsimp [z₀, emb0, p, projYS3]; exact hlt⟩
    have hcurl := (hflow_id z₀ hz₀_Ult).2
    have hev20 : (fun y => h_fl y 2 0) =ᶠ[𝓝 z₀]
        fun y => -ρ_sq (projYS3 y) * β_fl 1 (projYS3 y) := by
      filter_upwards [hUlt_open.mem_nhds hz₀_Ult] with y hy
      rw [hh_fl_eq_opt_Ult y hy]; rfl
    have hev10 : (fun y => h_fl y 1 0) =ᶠ[𝓝 z₀]
        fun y => -ρ_sq (projYS3 y) * β_fl 0 (projYS3 y) := by
      filter_upwards [hUlt_open.mem_nhds hz₀_Ult] with y hy
      rw [hh_fl_eq_opt_Ult y hy]; rfl
    have hev_ρ2 : (fun y => (ρ (Ψ_flow y)) ^ 2) =ᶠ[𝓝 z₀]
        fun y => ρ_sq (projYS3 y) := by
      filter_upwards [hUlt_open.mem_nhds hz₀_Ult] with y hy
      have h00 : h_fl y 0 0 = -ρ_sq (projYS3 y) := by
        rw [hh_fl_eq_opt_Ult y hy]; rfl
      have hbu := hBz_under y hy.1 hy.2
      have hy_dom : y ∈ B_z := hy.1
      have hq00 : h_fl y 0 0 = quadForm3 (h (Ψ_flow y)) (Z₃ (Ψ_flow y)) := by
        unfold h_fl pullbackMetric3 quadForm3 bilinForm3
        have hp0 : ∀ i : Fin 3, jacMatrix3 Ψ_flow y i 0 = Z₃ (Ψ_flow y) i := by
          intro i; unfold Z₃; rw [← hbu.2]; exact hΨ_flow_p0 y hy_dom i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hp0, Fin.sum_univ_three]; ring
      rw [hq00, (hρ_props_Wp (Ψ_flow y) ⟨hbu.1, (hΨ_erg _ hy.1)⟩).2.1] at h00
      linarith
    have hp_proj0 : projYS3 z₀ = p := by ext a; fin_cases a <;> rfl
    have hρ_dp : DifferentiableAt ℝ ρ_sq p :=
      ((hρ_sq_cd.contDiffAt (hU₂_open.mem_nhds hp_U2)).of_le (by simp)).differentiableAt one_ne_zero
    have hβ_dp : ∀ a : Fin 2, DifferentiableAt ℝ (β_fl a) p := fun a =>
      (((hβ_fl_cd a).contDiffAt (hU₂_open.mem_nhds hp_U2)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp1_20 : pderiv3 1 (fun y => h_fl y 2 0) z₀ =
        -(pderiv2 0 ρ_sq p * β_fl 1 p + ρ_sq p * pderiv2 0 (β_fl 1) p) := by
      have h1 : pderiv3 1 (fun y => h_fl y 2 0) z₀ =
          pderiv3 1 (fun y => (fun w => -ρ_sq w * β_fl 1 w) (projYS3 y)) z₀ := by
        unfold pderiv3; rw [hev20.fderiv_eq]
      rw [h1]
      have hd_prod : DifferentiableAt ℝ (fun w => -ρ_sq w * β_fl 1 w) (projYS3 z₀) := by
        rw [hp_proj0]; exact hρ_dp.neg.mul (hβ_dp 1)
      rw [(pderiv3_comp_projYS3 hd_prod).2.1, hp_proj0]
      unfold pderiv2
      have hm : HasFDerivAt (fun w => -ρ_sq w * β_fl 1 w)
          ((-ρ_sq p) • fderiv ℝ (β_fl 1) p + β_fl 1 p • (-fderiv ℝ ρ_sq p)) p :=
        (hρ_dp.hasFDerivAt.fun_neg).fun_mul (hβ_dp 1).hasFDerivAt
      rw [hm.fderiv]; simp [smul_eq_mul]; ring
    have hp2_10 : pderiv3 2 (fun y => h_fl y 1 0) z₀ =
        -(pderiv2 1 ρ_sq p * β_fl 0 p + ρ_sq p * pderiv2 1 (β_fl 0) p) := by
      have h1 : pderiv3 2 (fun y => h_fl y 1 0) z₀ =
          pderiv3 2 (fun y => (fun w => -ρ_sq w * β_fl 0 w) (projYS3 y)) z₀ := by
        unfold pderiv3; rw [hev10.fderiv_eq]
      rw [h1]
      have hd_prod : DifferentiableAt ℝ (fun w => -ρ_sq w * β_fl 0 w) (projYS3 z₀) := by
        rw [hp_proj0]; exact hρ_dp.neg.mul (hβ_dp 0)
      rw [(pderiv3_comp_projYS3 hd_prod).2.2, hp_proj0]
      unfold pderiv2
      have hm : HasFDerivAt (fun w => -ρ_sq w * β_fl 0 w)
          ((-ρ_sq p) • fderiv ℝ (β_fl 0) p + β_fl 0 p • (-fderiv ℝ ρ_sq p)) p :=
        (hρ_dp.hasFDerivAt.fun_neg).fun_mul (hβ_dp 0).hasFDerivAt
      rw [hm.fderiv]; simp [smul_eq_mul]; ring
    have hp1_ρ2 : pderiv3 1 (fun y => (ρ (Ψ_flow y)) ^ 2) z₀ = pderiv2 0 ρ_sq p := by
      have h1 : pderiv3 1 (fun y => (ρ (Ψ_flow y)) ^ 2) z₀ =
          pderiv3 1 (fun y => ρ_sq (projYS3 y)) z₀ := by
        unfold pderiv3; rw [hev_ρ2.fderiv_eq]
      rw [h1, (pderiv3_comp_projYS3 (by rwa [hp_proj0])).2.1, hp_proj0]
    have hp2_ρ2 : pderiv3 2 (fun y => (ρ (Ψ_flow y)) ^ 2) z₀ = pderiv2 1 ρ_sq p := by
      have h1 : pderiv3 2 (fun y => (ρ (Ψ_flow y)) ^ 2) z₀ =
          pderiv3 2 (fun y => ρ_sq (projYS3 y)) z₀ := by
        unfold pderiv3; rw [hev_ρ2.fderiv_eq]
      rw [h1, (pderiv3_comp_projYS3 (by rwa [hp_proj0])).2.2, hp_proj0]
    have hv_ρ2 : (ρ (Ψ_flow z₀)) ^ 2 = ρ_sq p := by
      simpa [hp_proj0] using hev_ρ2.self_of_nhds
    have hv20 : h_fl z₀ 2 0 = -ρ_sq p * β_fl 1 p := by
      simpa [hp_proj0] using hev20.self_of_nhds
    have hv10 : h_fl z₀ 1 0 = -ρ_sq p * β_fl 0 p := by
      simpa [hp_proj0] using hev10.self_of_nhds
    rw [hp1_20, hp2_10, hp1_ρ2, hp2_ρ2, hv_ρ2, hv20, hv10] at hcurl
    have hρp_ne : ρ_sq p ≠ 0 := ne_of_gt (hρ_sq_pos p hp_U2)
    have hmul : ρ_sq p * (pderiv2 0 (β_fl 1) p - pderiv2 1 (β_fl 0) p) = 0 := by
      field_simp [hρp_ne] at hcurl
      linear_combination -hcurl
    change pderiv2 0 (β_fl 1) p = pderiv2 1 (β_fl 0) p
    rcases mul_eq_zero.mp hmul with h0 | hdiff
    · exact False.elim (hρp_ne h0)
    · exact sub_eq_zero.mp hdiff
  have hmetric_chr_beta_on_le : ∀ z ∈ B_z, z 2 ≤ v_S (z 1) →
      h_fl z = h_opt3 z ∧
      (∀ k a b : Fin 3, christoffel3 h_fl z k a b = christoffel3 h_opt3 z k a b) ∧
      pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z) := by
    intro z hz hz_le
    have hall_ij : ∀ i j : Fin 3,
        h_fl z i j = h_opt3 z i j ∧
        ∀ c : Fin 3, pderiv3 c (fun w => h_fl w i j) z = pderiv3 c (fun w => h_opt3 w i j) z := by
      intro i j
      have hres := eq_and_pderiv3_eq_on_le_of_lt hv_S_cont (hh_fl_cd i j) (hh_opt3_cd i j)
        (fun w hw0 hw1 hw2 hw_lt => (hunder_metric_and_beta w ⟨hw0, hw1, hw2⟩ hw_lt).1 i j)
        hz.1 hz.2.1 hz.2.2 hz_le
      exact ⟨hres.1, hres.2.1⟩
    have hmat_eq : h_fl z = h_opt3 z := Matrix.ext fun i j => (hall_ij i j).1
    refine ⟨hmat_eq, fun k a b => ?_, ?_⟩
    · unfold christoffel3 Coordinate.christoffel
      rw [hmat_eq]
      congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      rw [(hall_ij b l).2 a, (hall_ij a l).2 b, (hall_ij a b).2 l]
    · have hproj_cd : ContDiff ℝ (⊤ : ℕ∞) projYS3 := by
        refine contDiff_pi.mpr fun a => ?_
        fin_cases a
        · exact (coordCLM3 1).contDiff
        · exact (coordCLM3 2).contDiff
      have hmaps_proj : MapsTo projYS3 B_z U₂ := fun w hw => ⟨hw.2.1, hw.2.2⟩
      have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pderiv2 0 (β_fl 1) (projYS3 w)) B_z :=
        (contDiffOn_pderiv2_top 0 hU₂_open (hβ_fl_cd 1)).comp hproj_cd.contDiffOn hmaps_proj
      have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => pderiv2 1 (β_fl 0) (projYS3 w)) B_z :=
        (contDiffOn_pderiv2_top 1 hU₂_open (hβ_fl_cd 0)).comp hproj_cd.contDiffOn hmaps_proj
      exact (eq_and_pderiv3_eq_on_le_of_lt hv_S_cont hc1 hc2
        (fun w hw0 hw1 hw2 hw_lt => (hunder_metric_and_beta w ⟨hw0, hw1, hw2⟩ hw_lt).2)
        hz.1 hz.2.1 hz.2.2 hz_le).1
  exact ⟨ρ_sq, β_fl, q_opt, hρ_sq_cd, hρ_sq_pos, hβ_fl_cd, hβ_fl_00, hβ_fl_10,
    hq_opt_cd, hq_opt_symm, hq_opt_det, hq_opt_posDef, hmetric_chr_beta_on_le⟩

/-- **Radu Lemma 4.6** (`arXiv:2609.23872v3`, `(4.43)–(4.51)`, pages 40–41):
Near any point `q₀ ∈ Σ ⊆ frontier H ∩ S.openErgoregion3` of a one-sided semiconvex boundary graph
`hbox : IsOneSidedSemiconvexGraphBox4 S P H q₀ L ρ_x δ_s C' K_lip v`, there exist:
* an open neighborhood `U_fl ⊆ S.openErgoregion3 \ closure P.C_minus` of `q₀`, a smooth
  `h`-timelike vector field `Z₃_tilde` and `ρ_tilde = √(-h(Z₃_tilde, Z₃_tilde)) > 0` on `U_fl`
  agreeing with `(Z₃, ρ)` on `U_-`,
* an orthogonal `2 × 2` rotation `R₂` (`R₂ᵀ R₂ = 1`), phase-shift constants `(α_y, α_s)`, and a
  smooth flow diffeomorphism `Ψ_flow : B_z → U_fl` (`Ψ_flow 0 = q₀`, `∂_ϕ Ψ_flow = Z₃_tilde`,
  `T_0 {ϕ = 0} = (Z₃_tilde q₀)^⊥_{h(q₀)}`), in which `v_S y = v (R₂ ![0, y])`,
  `{z ∈ B_z | z 2 < v_S (z 1)}` maps into `extDomain3 S P H`, and `{z ∈ B_z | z 2 = v_S (z 1)}`
  maps into `frontier H`,
* smooth `2D` optical metric data `(ρ_sq, β_fl, q_opt)` on `U₂ = (-r_y, r_y) × (-r_s, r_s)` such
  that `pullbackMetric3 h Ψ_flow` and its Christoffel symbols coincide with
  `opticalWarpedMetric3 ρ_sq β_fl q_opt` and `∂_0 (β_fl 1) = ∂_1 (β_fl 0)` on `{z 2 ≤ v_S (z 1)}`,
* and a radius `r_conv > 0` on which `C = {p | v_S (p 0) ≤ p 1}` is `q_opt`-geodesically convex
  for all short `q_opt`-geodesic chords (`euclidNorm2 (vc u) ≤ 4 * r_conv`). -/
theorem one_sided_graph_optical_flow_chart_and_convexity4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {q₀ : Vec3} (hq₀ : q₀ ∈ frontier H ∩ S.openErgoregion3)
    {L : Matrix (Fin 3) (Fin 3) ℝ} {ρ_x δ_s C' K_lip : ℝ} {v : Vec2 → ℝ}
    (hbox : IsOneSidedSemiconvexGraphBox4 S P H q₀ L ρ_x δ_s C' K_lip v) :
    let h := quotientMetric3 S
    ∃ (U_fl : Set Vec3) (Z₃_tilde : VecField3) (ρ_tilde : Vec3 → ℝ)
      (R₂ : Matrix (Fin 2) (Fin 2) ℝ) (α_y α_s δ_ϕ r_y r_s r_conv : ℝ)
      (Ψ_flow Ψ_flow_inv : Vec3 → Vec3) (v_S : ℝ → ℝ)
      (ρ_sq : Vec2 → ℝ) (β_fl : Fin 2 → Vec2 → ℝ) (q_opt : Sym2Field2),
      let B_z : Set Vec3 :=
        {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
      let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
      IsOpen U_fl ∧ q₀ ∈ U_fl ∧ U_fl ⊆ S.openErgoregion3 \ closure P.C_minus ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Z₃_tilde q i) U_fl) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ρ_tilde U_fl ∧
      (∀ q ∈ U_fl, 0 < ρ_tilde q ∧ quadForm3 (h q) (Z₃_tilde q) = -(ρ_tilde q) ^ 2) ∧
      R₂.transpose * R₂ = 1 ∧
      0 < δ_ϕ ∧ 0 < r_y ∧ 0 < r_s ∧ 0 < r_conv ∧
      r_conv < r_y ∧ r_conv < r_s ∧
      euclidClosedBall2 0 r_conv ⊆ U₂ ∧
      (∀ y : ℝ, v_S y = v (R₂.mulVec ![0, y])) ∧
      v_S 0 = 0 ∧
      (∀ y ∈ Ioo (-r_y) r_y, |v_S y| ≤ r_s / 2 ∧ R₂.mulVec ![0, y] ∈ euclidBall2 0 ρ_x) ∧
      (∀ y₁ ∈ Ioo (-r_y) r_y, ∀ y₂ ∈ Ioo (-r_y) r_y, |v_S y₂ - v_S y₁| ≤ K_lip * |y₂ - y₁|) ∧
      ConvexOn ℝ (Ioo (-r_y) r_y) (fun y => v_S y + C' * y ^ 2) ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i) B_z) ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ_flow_inv q i) U_fl) ∧
      MapsTo Ψ_flow B_z U_fl ∧ MapsTo Ψ_flow_inv U_fl B_z ∧
      (∀ z ∈ B_z, Ψ_flow_inv (Ψ_flow z) = z) ∧
      (∀ q ∈ U_fl, Ψ_flow (Ψ_flow_inv q) = q) ∧
      (∀ z ∈ B_z, IsUnit (jacMatrix3 Ψ_flow z).det) ∧
      Ψ_flow 0 = q₀ ∧ Ψ_flow_inv q₀ = 0 ∧
      (∀ z ∈ B_z, ∀ i : Fin 3, pderiv3 0 (fun w => Ψ_flow w i) z = Z₃_tilde (Ψ_flow z) i) ∧
      (jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0] =
        L.mulVec (splitVec3 (R₂.mulVec ![0, 1]) 0) + α_y • Z₃_tilde q₀ ∧
      (jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1] =
        L.mulVec ![0, 0, 1] + α_s • Z₃_tilde q₀ ∧
      bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0]) = 0 ∧
      bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1]) = 0 ∧
      (∀ z ∈ B_z, z 2 < v_S (z 1) →
        Ψ_flow z ∈ extDomain3 S P H ∧
        Z₃_tilde (Ψ_flow z) = spatialProj4 (Z (spacetimePoint4 0 (Ψ_flow z)))) ∧
      (∀ z ∈ B_z, z 2 = v_S (z 1) → Ψ_flow z ∈ frontier H) ∧
      ((∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Ioo (-δ_s) δ_s,
          (q₀ + L.mulVec (splitVec3 x s) ∈ H ↔ v x ≤ s)) →
        (∀ z ∈ B_z, (Ψ_flow z ∈ H ↔ v_S (z 1) ≤ z 2)) ∧
        (∀ z ∈ B_z, (Ψ_flow z ∈ frontier H ↔ z 2 = v_S (z 1)))) ∧
      (∀ z ∈ B_z, z 2 ≤ v_S (z 1) →
        dirDeriv3 ρ_tilde (Ψ_flow z) (Z₃_tilde (Ψ_flow z)) = 0 ∧
        ∀ u : Vec3,
          covDerivAlongVec3 h u Z₃_tilde (Ψ_flow z) =
            (dirDeriv3 ρ_tilde (Ψ_flow z) u / ρ_tilde (Ψ_flow z)) • Z₃_tilde (Ψ_flow z) -
            (bilinForm3 (h (Ψ_flow z)) u (Z₃_tilde (Ψ_flow z)) / ρ_tilde (Ψ_flow z)) •
              gradVec3 h ρ_tilde (Ψ_flow z)) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) ρ_sq U₂ ∧
      (∀ p ∈ U₂, 0 < ρ_sq p) ∧
      (∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (β_fl a) U₂) ∧
      β_fl 0 0 = 0 ∧ β_fl 1 0 = 0 ∧
      (∀ a b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => q_opt p a b) U₂) ∧
      (∀ p ∈ U₂, (q_opt p).IsSymm) ∧
      (∀ p ∈ U₂, IsUnit (q_opt p).det) ∧
      (∀ p ∈ U₂, ∀ u : Vec2, u ≠ 0 → 0 < quadForm2 (q_opt p) u) ∧
      (∀ z ∈ B_z, z 2 ≤ v_S (z 1) →
        pullbackMetric3 h Ψ_flow z = opticalWarpedMetric3 ρ_sq β_fl q_opt z ∧
        (∀ k a b : Fin 3,
          christoffel3 (pullbackMetric3 h Ψ_flow) z k a b =
            christoffel3 (opticalWarpedMetric3 ρ_sq β_fl q_opt) z k a b) ∧
        pderiv2 0 (β_fl 1) (projYS3 z) = pderiv2 1 (β_fl 0) (projYS3 z)) ∧
      (∀ (c vc ac : ℝ → Vec2),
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
        ∀ u ∈ Icc (0 : ℝ) 1, v_S (c u 0) ≤ c u 1) := by
  intro h
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hUΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hdet_ne_Ω : ∀ y ∈ stationaryCylinder4 S.Ω₃, (S.g y).det ≠ 0 :=
    fun y hy => ne_of_lt (hgΩ.lorentzian y hy).det_neg
  have hh_cd_Ω : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm_erg : ∀ q ∈ S.openErgoregion3, (h q).IsSymm :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S hq).symm
  have hh_det_erg : ∀ q ∈ S.openErgoregion3, IsUnit (h q).det :=
    fun q hq => isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq).det_neg)
  let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
  let ρ : Vec3 → ℝ := fun q =>
    Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
  obtain ⟨hρ_cd_Wp, hρ_props_Wp, hcovZ_Wp, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm
  obtain ⟨ρ₁, δ₁, J_tilde, hρ₁_pos, hρ₁_lt, hδ₁_pos, hδ₁_lt, hv_le_δ₁,
    hJt1_cd, hJt2_cd, _, hJt_eq⟩ := exists_kostant_s_transport_extension4 hfam hbox
  let e_L := linearChartHomeomorph3 q₀ L hbox.det_unit
  let x_coord : Vec3 → Vec2 := fun q => projVec2 (L⁻¹.mulVec (q - q₀))
  let s_coord : Vec3 → ℝ := fun q => (L⁻¹.mulVec (q - q₀)) 2
  have hx_coord_cd : ContDiff ℝ (⊤ : ℕ∞) x_coord := by
    refine contDiff_pi.mpr fun a => ?_
    have hfn : (fun q : Vec3 => x_coord q a) =
        fun q : Vec3 => ∑ j : Fin 3, L⁻¹ a.castSucc j * (coordCLM3 j q - q₀ j) := by
      ext q; fin_cases a <;> simp [x_coord, projVec2, Matrix.mulVec, dotProduct, coordCLM3]
    rw [hfn]
    exact ContDiff.sum fun j _ => contDiff_const.mul ((coordCLM3 j).contDiff.sub contDiff_const)
  have hs_coord_cd : ContDiff ℝ (⊤ : ℕ∞) s_coord := by
    have hfn : s_coord = fun q : Vec3 => ∑ j : Fin 3, L⁻¹ 2 j * (coordCLM3 j q - q₀ j) := by
      ext q; simp [s_coord, Matrix.mulVec, dotProduct, coordCLM3]
    rw [hfn]
    exact ContDiff.sum fun j _ => contDiff_const.mul ((coordCLM3 j).contDiff.sub contDiff_const)
  have hxs_inv : ∀ q : Vec3, q₀ + L.mulVec (splitVec3 (x_coord q) (s_coord q)) = q := by
    intro q
    dsimp [x_coord, s_coord]
    rw [splitVec3_projVec2]
    exact e_L.right_inv q
  have hxs_chart : ∀ (x : Vec2) (s : ℝ),
      x_coord (q₀ + L.mulVec (splitVec3 x s)) = x ∧
      s_coord (q₀ + L.mulVec (splitVec3 x s)) = s := by
    intro x s
    have h1 : L⁻¹.mulVec ((q₀ + L.mulVec (splitVec3 x s)) - q₀) = splitVec3 x s :=
      e_L.left_inv (splitVec3 x s)
    dsimp [x_coord, s_coord]; rw [h1]
    exact ⟨projVec2_splitVec3 x s, rfl⟩
  let W_raw : Set Vec3 :=
    {q : Vec3 | x_coord q ∈ euclidBall2 0 ρ₁ ∧ s_coord q ∈ Ioo (-δ₁) δ₁}
  have hW_raw_open : IsOpen W_raw :=
    ((isOpen_euclidBall2 0 ρ₁).preimage hx_coord_cd.continuous).inter
      (isOpen_Ioo.preimage hs_coord_cd.continuous)
  have hq₀_Wraw : q₀ ∈ W_raw := by
    have h0 : q₀ = q₀ + L.mulVec (splitVec3 0 0) := by
      rw [splitVec3_zero, Matrix.mulVec_zero, add_zero]
    have hc := hxs_chart 0 0
    rw [← h0] at hc
    refine ⟨?_, ?_⟩
    · rw [hc.1]; exact ⟨hρ₁_pos, by rw [sub_zero, euclidSq2_zero]; exact sq_pos_of_pos hρ₁_pos⟩
    · rw [hc.2]; exact ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩
  have hW_raw_erg : W_raw ⊆ S.openErgoregion3 \ closure P.C_minus := by
    intro q ⟨hx, hs⟩
    rw [← hxs_inv q]
    refine hbox.box_in_erg (x_coord q) ?_ (s_coord q)
      ⟨lt_trans (neg_lt_neg hδ₁_lt) hs.1, lt_trans hs.2 hδ₁_lt⟩
    rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx
    rw [mem_euclidBall2_iff_norm hbox.ρ_pos]
    linarith
  let J_ext : Vec3 → KillJet4 := fun q => J_tilde (x_coord q) (s_coord q)
  let Z₃_tilde : VecField3 :=
    fun q => spatialProj4 (vecFromKillJet4 S.g (spacetimePoint4 0 q) (J_ext q))
  have hZ₃_tilde_cd_raw : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Z₃_tilde q i) W_raw := by
    intro i
    have harg : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (x_coord q, s_coord q)) W_raw :=
      (hx_coord_cd.prodMk hs_coord_cd).contDiffOn
    have hmaps_arg : MapsTo (fun q => (x_coord q, s_coord q)) W_raw
        (euclidBall2 0 ρ₁ ×ˢ Ioo (-δ₁) δ₁) := fun _ hq => hq
    have hJ1_cd : ∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (J_ext q).1 b) W_raw :=
      fun b => (hJt1_cd b).comp harg hmaps_arg
    have hpt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (spacetimePoint4 0) W_raw :=
      (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    have hmaps_Ω : MapsTo (spacetimePoint4 0) W_raw (stationaryCylinder4 S.Ω₃) :=
      fun q hq => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr
        (S.Q_sub_Ω₃ (hW_raw_erg hq).1.1)
    have hginv_cd : ∀ ν : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (S.g (spacetimePoint4 0 q))⁻¹ i.succ ν) W_raw := by
      intro ν q hq
      have hy : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := hmaps_Ω hq
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (S.g y)⁻¹ i.succ ν) (spacetimePoint4 0 q) :=
        contDiffAt_matrix_inv_entry4
          (fun a b => (hgΩ.smooth a b).contDiffAt (hUΩ_open.mem_nhds hy))
          (hdet_ne_Ω _ hy) i.succ ν
      exact (h1.comp q (hpt_cd.contDiffAt (hW_raw_open.mem_nhds hq))).contDiffWithinAt
    dsimp [Z₃_tilde, spatialProj4, vecFromKillJet4]
    exact ContDiffOn.sum fun ν _ => (hginv_cd ν).mul (hJ1_cd ν)
  have hZ₃_tilde_eq_under : ∀ q ∈ W_raw, s_coord q < v (x_coord q) →
      q ∈ extDomain3 S P H ∧ Z₃_tilde q = Z₃ q := by
    intro q ⟨hx, hs⟩ hlt
    have hq_ext : q ∈ extDomain3 S P H := by
      rw [← hxs_inv q]
      exact hbox.under_in_ext (x_coord q)
        (by rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx
            rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith)
        (s_coord q) ⟨lt_trans (neg_lt_neg hδ₁_lt) hs.1, lt_trans hs.2 hδ₁_lt⟩ hlt
    refine ⟨hq_ext, ?_⟩
    have hJ : J_ext q = killingJetSlice3 S Z q := by
      dsimp [J_ext]
      rw [hJt_eq (x_coord q) hx (s_coord q) ⟨hs.1, hlt⟩, hxs_inv q]
    dsimp [Z₃_tilde, Z₃]
    rw [hJ]; unfold killingJetSlice3
    have hy : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ :=
      (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 q).mpr
        (S.Q_sub_Ω₃ (hW_raw_erg ⟨hx, hs⟩).1.1)
    rw [vecFromKillJet4_killingJet4 S.g Z (isUnit_iff_ne_zero.mpr (hdet_ne_Ω _ hy))]
  have hZ_q0_timelike : quadForm3 (h q₀) (Z₃_tilde q₀) < 0 := by
    obtain ⟨O_b, _, c_b, _, hOb_open, hq0_Ob_sub, _, hOb_sdiff, _, hc_b_pos, _, hOb_bds, _, _, _⟩ :=
      maximal_ext_boundary_jet_limit hε₀ hfam isCompact_singleton (Set.singleton_subset_iff.mpr hq₀)
    have hq0_Ob : q₀ ∈ O_b := hq0_Ob_sub (Set.mem_singleton q₀)
    let q_seq : ℕ → Vec3 := fun n =>
      q₀ + L.mulVec (splitVec3 0 (-(δ₁ / ((n : ℝ) + 2))))
    have hq_seq_tend : Tendsto q_seq atTop (𝓝 q₀) := by
      have h0 : Tendsto (fun n : ℕ => -(δ₁ / ((n : ℝ) + 2))) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := δ₁)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).neg
      have hsp : Tendsto (fun n : ℕ => splitVec3 0 (-(δ₁ / ((n : ℝ) + 2)))) atTop (𝓝 0) := by
        rw [← splitVec3_zero]
        exact continuous_splitVec3.tendsto (0, 0) |>.comp (tendsto_const_nhds.prodMk_nhds h0)
      have hch := e_L.continuous.tendsto 0 |>.comp hsp
      have he0 : e_L 0 = q₀ := by show q₀ + L.mulVec 0 = q₀; rw [Matrix.mulVec_zero, add_zero]
      rwa [he0] at hch
    have hq_seq_Ob : ∀ᶠ n : ℕ in atTop, q_seq n ∈ O_b :=
      hq_seq_tend.eventually (hOb_open.mem_nhds hq0_Ob)
    have hquad_cont : ContinuousOn (fun q => quadForm3 (h q) (Z₃_tilde q)) W_raw := by
      unfold quadForm3 bilinForm3
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      have hh_ij : ContinuousOn (fun q => h q i j) W_raw :=
        (hh_cd_Ω i j).continuousOn.mono fun q hq => S.Q_sub_Ω₃ (hW_raw_erg hq).1.1
      exact (((hZ₃_tilde_cd_raw i).continuousOn).mul hh_ij).mul ((hZ₃_tilde_cd_raw j).continuousOn)
    have hquad_tend : Tendsto (fun n => quadForm3 (h (q_seq n)) (Z₃_tilde (q_seq n))) atTop
        (𝓝 (quadForm3 (h q₀) (Z₃_tilde q₀))) :=
      (hquad_cont.continuousAt (hW_raw_open.mem_nhds hq₀_Wraw)).tendsto.comp hq_seq_tend
    have hle_neg : ∀ᶠ n : ℕ in atTop,
        quadForm3 (h (q_seq n)) (Z₃_tilde (q_seq n)) ≤ -(c_b ^ 2) := by
      filter_upwards [hq_seq_Ob] with n hn_Ob
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hsn_neg : -(δ₁ / ((n : ℝ) + 2)) < 0 := neg_neg_of_pos (div_pos hδ₁_pos hden)
      have hsn_gt : -δ₁ < -(δ₁ / ((n : ℝ) + 2)) := by
        have : δ₁ / ((n : ℝ) + 2) < δ₁ := by
          rw [div_lt_iff₀ hden]; nlinarith [hδ₁_pos, Nat.cast_nonneg (α := ℝ) n]
        linarith
      have hqn_Wraw : q_seq n ∈ W_raw := by
        have hc := hxs_chart 0 (-(δ₁ / ((n : ℝ) + 2)))
        refine ⟨?_, ?_⟩
        · dsimp [q_seq]; rw [hc.1]
          exact ⟨hρ₁_pos, by rw [sub_zero, euclidSq2_zero]; exact sq_pos_of_pos hρ₁_pos⟩
        · dsimp [q_seq]; rw [hc.2]; exact ⟨hsn_gt, lt_trans hsn_neg hδ₁_pos⟩
      have hlt_v0 : s_coord (q_seq n) < v (x_coord (q_seq n)) := by
        have hc := hxs_chart 0 (-(δ₁ / ((n : ℝ) + 2)))
        dsimp [q_seq]; rw [hc.1, hc.2, hbox.v_zero]; exact hsn_neg
      obtain ⟨hqn_ext, hZ_eq⟩ := hZ₃_tilde_eq_under (q_seq n) hqn_Wraw hlt_v0
      have hqn_erg : q_seq n ∈ S.openErgoregion3 := (hW_raw_erg hqn_Wraw).1
      have hqn_Ob_sdiff : q_seq n ∈ O_b \ H := by
        rw [hOb_sdiff]; exact ⟨hn_Ob, hqn_ext⟩
      have hc_le : c_b ≤ ρ (q_seq n) := (hOb_bds (q_seq n) hqn_Ob_sdiff).2.2.2.2.2.2.1
      have hc2_le : c_b ^ 2 ≤ (ρ (q_seq n)) ^ 2 :=
        sq_le_sq' (by linarith [hc_b_pos, hc_le]) hc_le
      rw [hZ_eq, (hρ_props_Wp (q_seq n) ⟨hqn_ext, hqn_erg⟩).2.1]
      linarith
    have hlim_le : quadForm3 (h q₀) (Z₃_tilde q₀) ≤ -(c_b ^ 2) :=
      le_of_tendsto hquad_tend hle_neg
    have hc2_pos : 0 < c_b ^ 2 := sq_pos_of_pos hc_b_pos
    linarith
  let W₁ : Set Vec3 := {q ∈ W_raw | quadForm3 (h q) (Z₃_tilde q) < 0}
  have hW₁_open : IsOpen W₁ := by
    have hquad_cont : ContinuousOn (fun q => quadForm3 (h q) (Z₃_tilde q)) W_raw := by
      unfold quadForm3 bilinForm3
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      have hh_ij : ContinuousOn (fun q => h q i j) W_raw :=
        (hh_cd_Ω i j).continuousOn.mono fun q hq => S.Q_sub_Ω₃ (hW_raw_erg hq).1.1
      exact (((hZ₃_tilde_cd_raw i).continuousOn).mul hh_ij).mul ((hZ₃_tilde_cd_raw j).continuousOn)
    exact hquad_cont.isOpen_inter_preimage hW_raw_open (isOpen_lt continuous_id continuous_const)
  have hq₀_W₁ : q₀ ∈ W₁ := ⟨hq₀_Wraw, hZ_q0_timelike⟩
  let ρ_tilde : Vec3 → ℝ := fun q => Real.sqrt (-quadForm3 (h q) (Z₃_tilde q))
  have hρ_tilde_cd_W₁ : ContDiffOn ℝ (⊤ : ℕ∞) ρ_tilde W₁ := by
    intro q hq
    have hneg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => -quadForm3 (h y) (Z₃_tilde y)) W₁ := by
      unfold quadForm3 bilinForm3
      refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).neg
      have hh_ij : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h y i j) W₁ :=
        (hh_cd_Ω i j).mono fun y hy => S.Q_sub_Ω₃ (hW_raw_erg hy.1).1.1
      exact (((hZ₃_tilde_cd_raw i).mono inter_subset_left).mul hh_ij).mul
        ((hZ₃_tilde_cd_raw j).mono inter_subset_left)
    have hpos : 0 < -quadForm3 (h q) (Z₃_tilde q) := neg_pos.mpr hq.2
    exact ((Real.contDiffAt_sqrt (ne_of_gt hpos)).comp q
      (hneg_cd.contDiffAt (hW₁_open.mem_nhds hq))).contDiffWithinAt
  have hρ_tilde_props_W₁ : ∀ q ∈ W₁,
      0 < ρ_tilde q ∧ quadForm3 (h q) (Z₃_tilde q) = -(ρ_tilde q) ^ 2 := by
    intro q hq
    have hpos : 0 < -quadForm3 (h q) (Z₃_tilde q) := neg_pos.mpr hq.2
    refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
    dsimp [ρ_tilde]; rw [Real.sq_sqrt (le_of_lt hpos), neg_neg]
  have hZ₃_cd_W₁ : ContDiffOn ℝ (⊤ : ℕ∞) Z₃_tilde W₁ :=
    contDiffOn_pi.mpr fun i => (hZ₃_tilde_cd_raw i).mono inter_subset_left
  obtain ⟨r_fl, ε_fl, r_fl2, ε_fl2, ψ_fl, hr_fl_pos, hε_fl_pos, hr_fl2_pos, hε_fl2_pos,
    hr_fl2_le, hε_fl2_le, hψ_fl_cd, hψ_fl_zero, hψ_fl_ode, hflow_under_iff, hflow_graph_inv,
    hw₀_xy_pos⟩ :=
    local_flow_preserves_graph hfam hbox (δ₁ := δ₁) hρ₁_pos hρ₁_lt Z₃_tilde hx_coord_cd
      hs_coord_cd hxs_inv hxs_chart hZ₃_tilde_eq_under hW₁_open hq₀_W₁ hZ₃_cd_W₁
  have hH_closed : IsClosed H := hfam.H_compact.isClosed
  let w₀ : Vec3 := L⁻¹.mulVec (Z₃_tilde q₀)
  let r_w : ℝ := Real.sqrt ((w₀ 0) ^ 2 + (w₀ 1) ^ 2)
  have hr_w_pos : 0 < r_w := Real.sqrt_pos.mpr hw₀_xy_pos
  have hr_w_ne : r_w ≠ 0 := ne_of_gt hr_w_pos
  have hr_w_sq : r_w ^ 2 = (w₀ 0) ^ 2 + (w₀ 1) ^ 2 := Real.sq_sqrt (le_of_lt hw₀_xy_pos)
  let c_θ : ℝ := w₀ 0 / r_w
  let s_θ : ℝ := w₀ 1 / r_w
  have hcs_sq : c_θ ^ 2 + s_θ ^ 2 = 1 := by
    dsimp [c_θ, s_θ]; field_simp [hr_w_ne]; linarith [hr_w_sq]
  let R₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c_θ, -s_θ], ![s_θ, c_θ]]
  have hR₂tR₂ : R₂.transpose * R₂ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [R₂, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hcs_sq]
  have hR₂_sq_norm : ∀ u : Vec2, euclidSqFin 2 (R₂.mulVec u) = euclidSqFin 2 u := by
    intro u
    unfold euclidSqFin
    simp only [R₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    calc (c_θ * u 0 + -s_θ * u 1) ^ 2 + (s_θ * u 0 + c_θ * u 1) ^ 2
        = (c_θ ^ 2 + s_θ ^ 2) * ((u 0) ^ 2 + (u 1) ^ 2) := by ring
      _ = (u 0) ^ 2 + (u 1) ^ 2 := by rw [hcs_sq, one_mul]
  let E_y : Vec3 := L.mulVec (splitVec3 (R₂.mulVec ![0, 1]) 0)
  let E_s : Vec3 := L.mulVec ![0, 0, 1]
  let α_y : ℝ := bilinForm3 (h q₀) (Z₃_tilde q₀) E_y / (ρ_tilde q₀) ^ 2
  let α_s : ℝ := bilinForm3 (h q₀) (Z₃_tilde q₀) E_s / (ρ_tilde q₀) ^ 2
  have hρ0_pos : 0 < ρ_tilde q₀ := (hρ_tilde_props_W₁ q₀ hq₀_W₁).1
  have hρ0_sq_ne : (ρ_tilde q₀) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hρ0_pos)
  let q_slice : ℝ → ℝ → Vec3 := fun y s => q₀ + y • E_y + s • E_s
  have hq_slice_chart : ∀ y s : ℝ,
      q_slice y s = q₀ + L.mulVec (splitVec3 (R₂.mulVec ![0, y]) s) := by
    intro y s
    dsimp [q_slice, E_y, E_s]
    have hlin : y • L.mulVec (splitVec3 (R₂.mulVec ![0, 1]) 0) + s • L.mulVec ![0, 0, 1] =
        L.mulVec (splitVec3 (R₂.mulVec ![0, y]) s) := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
      congr 1
      ext i; fin_cases i <;> simp [splitVec3, R₂, Matrix.mulVec, dotProduct] <;> ring
    rw [add_assoc, hlin]
  let Ψ_flow : Vec3 → Vec3 :=
    fun z => ψ_fl (q_slice (z 1) (z 2)) (z 0 + α_y * z 1 + α_s * z 2)
  let U_dom_fl : Set Vec3 :=
    {z : Vec3 | q_slice (z 1) (z 2) ∈ Metric.ball q₀ r_fl2 ∧
      z 0 + α_y * z 1 + α_s * z 2 ∈ Ioo (-ε_fl2) ε_fl2}
  have hq_slice_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 => q_slice (z 1) (z 2)) := by
    refine contDiff_pi.mpr fun i => ?_
    have hfn : (fun z : Vec3 => q_slice (z 1) (z 2) i) =
        fun z : Vec3 => q₀ i + coordCLM3 1 z * E_y i + coordCLM3 2 z * E_s i := by
      ext z; simp [q_slice, coordCLM3]
    rw [hfn]
    exact (contDiff_const.add ((coordCLM3 1).contDiff.mul contDiff_const)).add
      ((coordCLM3 2).contDiff.mul contDiff_const)
  have hτ_fl_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 0 + α_y * z 1 + α_s * z 2) :=
    ((coordCLM3 0).contDiff.add (contDiff_const.mul (coordCLM3 1).contDiff)).add
      (contDiff_const.mul (coordCLM3 2).contDiff)
  have hU_dom_fl_open : IsOpen U_dom_fl :=
    (Metric.isOpen_ball.preimage hq_slice_cd.continuous).inter
      (isOpen_Ioo.preimage hτ_fl_cd.continuous)
  have h0_Udom_fl : (0 : Vec3) ∈ U_dom_fl := by
    refine ⟨?_, ?_⟩
    · dsimp [q_slice]; simp [Metric.mem_ball_self hr_fl2_pos]
    · simp [neg_lt_zero.mpr hε_fl2_pos, hε_fl2_pos]
  have hΨ_flow_cd_dom : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i) U_dom_fl := by
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_flow U_dom_fl := by
      refine hψ_fl_cd.comp (hq_slice_cd.prodMk hτ_fl_cd).contDiffOn ?_
      intro z ⟨hz1, hz2⟩
      exact ⟨Metric.ball_subset_ball hr_fl2_le hz1,
             by linarith [hz2.1, hε_fl2_le], by linarith [hz2.2, hε_fl2_le]⟩
    exact fun i =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff).comp_contDiffOn hcomp
  have hΨ_flow_0 : Ψ_flow 0 = q₀ := by
    dsimp [Ψ_flow, q_slice]
    simp [hψ_fl_zero q₀ (Metric.mem_ball_self hr_fl_pos)]
  have hΨ_flow_p0 : ∀ z ∈ U_dom_fl, ∀ i : Fin 3,
      pderiv3 0 (fun w => Ψ_flow w i) z = Z₃_tilde (Ψ_flow z) i := by
    intro z ⟨hz1, hz2⟩ i
    have hhd := (hψ_fl_ode (q_slice (z 1) (z 2)) (Metric.ball_subset_ball hr_fl2_le hz1)
      (z 0 + α_y * z 1 + α_s * z 2)
      ⟨by linarith [hz2.1, hε_fl2_le], by linarith [hz2.2, hε_fl2_le]⟩).2
    have hproj : HasDerivAt (fun τ => ψ_fl (q_slice (z 1) (z 2)) τ i) (Z₃_tilde (Ψ_flow z) i)
        (z 0 + α_y * z 1 + α_s * z 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp_hasDerivAt
        _ hhd
    have hline : HasDerivAt (fun t : ℝ => (z + t • basisVec3 0) 0 +
        α_y * (z + t • basisVec3 0) 1 + α_s * (z + t • basisVec3 0) 2)
        1 0 := by
      have hfn : (fun t : ℝ => (z + t • basisVec3 0) 0 +
          α_y * (z + t • basisVec3 0) 1 + α_s * (z + t • basisVec3 0) 2) =
          fun t : ℝ => t + (z 0 + α_y * z 1 + α_s * z 2) := by
        ext t; simp [basisVec3]; ring
      rw [hfn]; simpa using (hasDerivAt_id (0 : ℝ)).add_const (z 0 + α_y * z 1 + α_s * z 2)
    have h0_val : (z + (0 : ℝ) • basisVec3 0) 0 +
        α_y * (z + (0 : ℝ) • basisVec3 0) 1 + α_s * (z + (0 : ℝ) • basisVec3 0) 2 =
        z 0 + α_y * z 1 + α_s * z 2 := by simp
    rw [← h0_val] at hproj
    have hc := hproj.comp (0 : ℝ) hline
    have hcurve : (fun t : ℝ => Ψ_flow (z + t • basisVec3 0) i) =
        ((fun τ => ψ_fl (q_slice (z 1) (z 2)) τ i) ∘
          fun t : ℝ => (z + t • basisVec3 0) 0 +
            α_y * (z + t • basisVec3 0) 1 + α_s * (z + t • basisVec3 0) 2) := by
      ext t; dsimp [Ψ_flow, Function.comp_def]; simp
    have hc' : HasDerivAt (fun t : ℝ => Ψ_flow (z + t • basisVec3 0) i)
        (Z₃_tilde (Ψ_flow z) i) 0 := by
      rw [hcurve]; simpa using hc
    have hΨ_d : DifferentiableAt ℝ (fun w => Ψ_flow w i) z :=
      (((hΨ_flow_cd_dom i).contDiffAt (hU_dom_fl_open.mem_nhds ⟨hz1, hz2⟩)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hdir : HasDerivAt (fun t : ℝ => Ψ_flow (z + t • basisVec3 0) i)
        (pderiv3 0 (fun w => Ψ_flow w i) z) 0 := by
      have hl : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => (z + t • basisVec3 0) j) (basisVec3 0 j) 0 := by
        intro j
        have hfn : (fun t : ℝ => (z + t • basisVec3 0) j) = fun t : ℝ => z j + t * basisVec3 0 j := by
          ext t; simp
        rw [hfn]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec3 0 j)).const_add (z j)
      have hz0 : z + (0 : ℝ) • basisVec3 0 = z := by simp
      rw [← hz0] at hΨ_d
      have h1 := hasDerivAt_comp_vec3 hΨ_d hl
      rw [hz0] at h1
      have hdd : dirDeriv3 (fun w => Ψ_flow w i) z (basisVec3 0) =
          pderiv3 0 (fun w => Ψ_flow w i) z := by
        unfold dirDeriv3 basisVec3; simp [ite_mul]
      rwa [hdd] at h1
    exact hdir.unique hc'
  have hjac_0_col0 : (jacMatrix3 Ψ_flow 0).mulVec ![1, 0, 0] = Z₃_tilde q₀ := by
    ext i
    simp [jacMatrix3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hΨ_flow_p0 0 h0_Udom_fl i, hΨ_flow_0]
  have hψ_d0 : DifferentiableAt ℝ (uncurry ψ_fl) (q₀, 0) :=
    ((hψ_fl_cd.contDiffAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
      ⟨Metric.mem_ball_self hr_fl_pos, neg_lt_zero.mpr hε_fl_pos, hε_fl_pos⟩)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hfd_q : HasFDerivAt (fun q : Vec3 => uncurry ψ_fl (q, 0))
      (ContinuousLinearMap.id ℝ Vec3) q₀ := by
    have hev : (fun q : Vec3 => uncurry ψ_fl (q, 0)) =ᶠ[𝓝 q₀] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_fl_pos)] with q hq
      exact hψ_fl_zero q hq
    exact (hasFDerivAt_id q₀).congr_of_eventuallyEq hev
  have hfd_τ : HasDerivAt (fun τ : ℝ => uncurry ψ_fl (q₀, τ)) (Z₃_tilde q₀) 0 := by
    have hd := (hψ_fl_ode q₀ (Metric.mem_ball_self hr_fl_pos) 0
      ⟨neg_lt_zero.mpr hε_fl_pos, hε_fl_pos⟩).2
    rwa [hψ_fl_zero q₀ (Metric.mem_ball_self hr_fl_pos)] at hd
  have hΨ_d (i : Fin 3) : DifferentiableAt ℝ (fun w => Ψ_flow w i) 0 :=
    (((hΨ_flow_cd_dom i).contDiffAt (hU_dom_fl_open.mem_nhds h0_Udom_fl)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hjac_0_col1 : (jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0] = E_y + α_y • Z₃_tilde q₀ := by
    apply flow_slice_column hψ_d0 hfd_q hfd_τ hΨ_d
    intro t
    simp [Ψ_flow, q_slice]
  have hjac_0_col2 : (jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1] = E_s + α_s • Z₃_tilde q₀ := by
    apply flow_slice_column hψ_d0 hfd_q hfd_τ hΨ_d
    intro t
    simp [Ψ_flow, q_slice]
  have horth_col1 :
      bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 1, 0]) = 0 := by
    rw [hjac_0_col1]
    have hlin : bilinForm3 (h q₀) (Z₃_tilde q₀) (E_y + α_y • Z₃_tilde q₀) =
        bilinForm3 (h q₀) (Z₃_tilde q₀) E_y + α_y * quadForm3 (h q₀) (Z₃_tilde q₀) := by
      unfold quadForm3 bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, (hρ_tilde_props_W₁ q₀ hq₀_W₁).2]
    dsimp [α_y]; field_simp [hρ0_sq_ne]; ring
  have horth_col2 :
      bilinForm3 (h q₀) (Z₃_tilde q₀) ((jacMatrix3 Ψ_flow 0).mulVec ![0, 0, 1]) = 0 := by
    rw [hjac_0_col2]
    have hlin : bilinForm3 (h q₀) (Z₃_tilde q₀) (E_s + α_s • Z₃_tilde q₀) =
        bilinForm3 (h q₀) (Z₃_tilde q₀) E_s + α_s * quadForm3 (h q₀) (Z₃_tilde q₀) := by
      unfold quadForm3 bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlin, (hρ_tilde_props_W₁ q₀ hq₀_W₁).2]
    dsimp [α_s]; field_simp [hρ0_sq_ne]; ring
  have hdet_Ψ0 : IsUnit (jacMatrix3 Ψ_flow 0).det := by
    let M₀ : Matrix (Fin 3) (Fin 3) ℝ := L⁻¹ * jacMatrix3 Ψ_flow 0
    have hM₀_col0 : M₀.mulVec ![1, 0, 0] = w₀ := by
      dsimp [M₀, w₀]; rw [← Matrix.mulVec_mulVec, hjac_0_col0]
    have hM₀_col1 : M₀.mulVec ![0, 1, 0] = splitVec3 (R₂.mulVec ![0, 1]) 0 + α_y • w₀ := by
      dsimp [M₀, E_y, w₀]
      rw [← Matrix.mulVec_mulVec, hjac_0_col1, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hbox.det_unit, Matrix.one_mulVec]
    have hM₀_col2 : M₀.mulVec ![0, 0, 1] = ![0, 0, 1] + α_s • w₀ := by
      dsimp [M₀, E_s, w₀]
      rw [← Matrix.mulVec_mulVec, hjac_0_col2, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hbox.det_unit, Matrix.one_mulVec]
    have hM₀_entries : ∀ i : Fin 3,
        M₀ i 0 = w₀ i ∧
        M₀ i 1 = (splitVec3 (R₂.mulVec ![0, 1]) 0) i + α_y * w₀ i ∧
        M₀ i 2 = (![0, 0, 1] : Vec3) i + α_s * w₀ i := by
      intro i
      have h0 := congr_fun hM₀_col0 i
      have h1 := congr_fun hM₀_col1 i
      have h2 := congr_fun hM₀_col2 i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        mul_one, mul_zero, add_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    have hM₀_det : M₀.det = r_w := by
      rw [Matrix.det_fin_three]
      simp only [(hM₀_entries 0).1, (hM₀_entries 0).2.1, (hM₀_entries 0).2.2,
        (hM₀_entries 1).1, (hM₀_entries 1).2.1, (hM₀_entries 1).2.2,
        (hM₀_entries 2).1, (hM₀_entries 2).2.1, (hM₀_entries 2).2.2]
      simp only [splitVec3, R₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.isValue, mul_zero, mul_one, zero_add]
      dsimp [c_θ, s_θ]
      field_simp [hr_w_ne]
      linarith [hr_w_sq]
    have hprod : (L * M₀).det = L.det * M₀.det := Matrix.det_mul L M₀
    have hLM₀ : L * M₀ = jacMatrix3 Ψ_flow 0 := by
      dsimp [M₀]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L hbox.det_unit, Matrix.one_mul]
    rw [hLM₀, hM₀_det] at hprod
    rw [hprod]
    exact hbox.det_unit.mul (isUnit_iff_ne_zero.mpr hr_w_ne)
  obtain ⟨V_z0, V_q0, Ψ_flow_inv, hVz0_open, h0_Vz0, hVz0_sub_dom, hVq0_open, hq0_Vq0,
    hmaps_Vz0, hmaps_Vq0, hleft_0, hright_0, hdet_Vz0, hΨ_inv_cd0⟩ :=
    exists_smooth_local_diffeo3 hU_dom_fl_open hΨ_flow_cd_dom h0_Udom_fl hdet_Ψ0
  let v_S : ℝ → ℝ := fun y => v (R₂.mulVec ![0, y])
  have hv_S_0 : v_S 0 = 0 := by
    dsimp [v_S]
    have h0 : R₂.mulVec ![0, (0 : ℝ)] = 0 := by ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct]
    rw [h0, hbox.v_zero]
  obtain ⟨r_box, hr_box_pos, hr_box_sub⟩ := Metric.isOpen_iff.mp hVz0_open 0 h0_Vz0
  let r_s : ℝ := min (r_box / 2) (δ₁ / 2)
  have hr_s_pos : 0 < r_s := lt_min (half_pos hr_box_pos) (half_pos hδ₁_pos)
  let δ_ϕ : ℝ := r_box / 2
  have hδ_ϕ_pos : 0 < δ_ϕ := half_pos hr_box_pos
  let r_y : ℝ := min (min (r_box / 2) (ρ₁ / 2)) (r_s / (2 * (K_lip + 1)))
  have hr_y_pos : 0 < r_y :=
    lt_min (lt_min (half_pos hr_box_pos) (half_pos hρ₁_pos))
      (div_pos hr_s_pos (by linarith [hbox.K_pos]))
  let B_z : Set Vec3 :=
    {z : Vec3 | z 0 ∈ Ioo (-δ_ϕ) δ_ϕ ∧ z 1 ∈ Ioo (-r_y) r_y ∧ z 2 ∈ Ioo (-r_s) r_s}
  let U₂ : Set Vec2 := {p : Vec2 | p 0 ∈ Ioo (-r_y) r_y ∧ p 1 ∈ Ioo (-r_s) r_s}
  have hBz_open : IsOpen B_z :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((isOpen_Ioo.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2)))
  have hU₂_open : IsOpen U₂ :=
    (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
  have h0_Bz : (0 : Vec3) ∈ B_z :=
    ⟨⟨neg_lt_zero.mpr hδ_ϕ_pos, hδ_ϕ_pos⟩,
     ⟨neg_lt_zero.mpr hr_y_pos, hr_y_pos⟩,
     ⟨neg_lt_zero.mpr hr_s_pos, hr_s_pos⟩⟩
  have hBz_sub_Vz0 : B_z ⊆ V_z0 := by
    intro z ⟨hz0, hz1, hz2⟩
    apply hr_box_sub
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_box_pos]
    intro i; rw [Real.norm_eq_abs]
    have hy_le : r_y ≤ r_box / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hs_le : r_s ≤ r_box / 2 := min_le_left _ _
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · have := abs_lt.mpr hz0; dsimp [δ_ϕ] at this; linarith only [this, hr_box_pos]
    · have := abs_lt.mpr hz1; linarith only [this, hr_box_pos, hy_le]
    · have := abs_lt.mpr hz2; linarith only [this, hr_box_pos, hs_le]
  let U_fl : Set Vec3 := V_q0 ∩ Ψ_flow_inv ⁻¹' B_z
  have hU_fl_open : IsOpen U_fl :=
    (contDiffOn_pi.mpr hΨ_inv_cd0).continuousOn.isOpen_inter_preimage hVq0_open hBz_open
  have hΨ_inv_q0 : Ψ_flow_inv q₀ = 0 := by
    rw [← hΨ_flow_0]; exact hleft_0 0 h0_Vz0
  have hq0_Vq0' : q₀ ∈ V_q0 := hΨ_flow_0 ▸ hq0_Vq0
  have hq0_Ufl : q₀ ∈ U_fl := ⟨hq0_Vq0', by change Ψ_flow_inv q₀ ∈ B_z; rw [hΨ_inv_q0]; exact h0_Bz⟩
  have hmaps_Bz_Ufl : MapsTo Ψ_flow B_z U_fl := by
    intro z hz
    have hz_Vz0 : z ∈ V_z0 := hBz_sub_Vz0 hz
    refine ⟨hmaps_Vz0 hz_Vz0, ?_⟩
    change Ψ_flow_inv (Ψ_flow z) ∈ B_z
    rw [hleft_0 z hz_Vz0]; exact hz
  have hmaps_Ufl_Bz : MapsTo Ψ_flow_inv U_fl B_z := fun _ hq => hq.2
  have hU_fl_sub_W1 : U_fl ⊆ W₁ := by
    intro q hq
    have hz : Ψ_flow_inv q ∈ B_z := hq.2
    have hz_dom : Ψ_flow_inv q ∈ U_dom_fl := hVz0_sub_dom (hBz_sub_Vz0 hz)
    have hq_eq : q = Ψ_flow (Ψ_flow_inv q) := (hright_0 q hq.1).symm
    rw [hq_eq]
    exact (hψ_fl_ode _ (Metric.ball_subset_ball hr_fl2_le hz_dom.1) _
      ⟨by linarith [hz_dom.2.1, hε_fl2_le], by linarith [hz_dom.2.2, hε_fl2_le]⟩).1
  have hU_fl_erg : U_fl ⊆ S.openErgoregion3 \ closure P.C_minus :=
    fun _ hq => hW_raw_erg (hU_fl_sub_W1 hq).1
  have hR₂_y_in_ρ₁ : ∀ y ∈ Ioo (-r_y) r_y, R₂.mulVec ![0, y] ∈ euclidBall2 0 ρ₁ := by
    intro y hy
    refine ⟨hρ₁_pos, ?_⟩
    rw [sub_zero, hR₂_sq_norm]
    unfold euclidSqFin; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    have habs : |y| < r_y := abs_lt.mpr hy
    have hry_le : r_y ≤ ρ₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hlt : |y| < ρ₁ := by linarith [hρ₁_pos]
    have hsq : y ^ 2 < ρ₁ ^ 2 := by
      rw [← sq_abs y]; exact sq_lt_sq' (by linarith [abs_nonneg y, hρ₁_pos]) hlt
    linarith
  have hv_S_lip : ∀ y₁ ∈ Ioo (-r_y) r_y, ∀ y₂ ∈ Ioo (-r_y) r_y,
      |v_S y₂ - v_S y₁| ≤ K_lip * |y₂ - y₁| := by
    intro y₁ hy₁ y₂ hy₂
    have hx₁ : R₂.mulVec ![0, y₁] ∈ euclidBall2 0 ρ_x := by
      have h1 := hR₂_y_in_ρ₁ y₁ hy₁
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at h1
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
    have hx₂ : R₂.mulVec ![0, y₂] ∈ euclidBall2 0 ρ_x := by
      have h1 := hR₂_y_in_ρ₁ y₂ hy₂
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at h1
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
    have hlip := hbox.v_lip _ hx₁ _ hx₂
    have hdiff : R₂.mulVec ![0, y₂] - R₂.mulVec ![0, y₁] = R₂.mulVec ![0, y₂ - y₁] := by
      rw [← Matrix.mulVec_sub]; congr 1; ext a; fin_cases a <;> simp
    have hnorm : euclidNorm2 (R₂.mulVec ![0, y₂ - y₁]) = |y₂ - y₁| := by
      unfold euclidNorm2
      rw [hR₂_sq_norm]
      unfold euclidSqFin; simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
    rw [hdiff, hnorm] at hlip
    exact hlip
  have hv_S_abs : ∀ y ∈ Ioo (-r_y) r_y,
      |v_S y| ≤ r_s / 2 ∧ R₂.mulVec ![0, y] ∈ euclidBall2 0 ρ_x := by
    intro y hy
    have hx_ρ : R₂.mulVec ![0, y] ∈ euclidBall2 0 ρ_x := by
      have h1 := hR₂_y_in_ρ₁ y hy
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at h1
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
    refine ⟨?_, hx_ρ⟩
    have h0_mem : (0 : ℝ) ∈ Ioo (-r_y) r_y := ⟨neg_lt_zero.mpr hr_y_pos, hr_y_pos⟩
    have hlip := hv_S_lip 0 h0_mem y hy
    rw [hv_S_0, sub_zero, sub_zero] at hlip
    have habs : |y| < r_y := abs_lt.mpr hy
    have hry_le : r_y ≤ r_s / (2 * (K_lip + 1)) := min_le_right _ _
    have h1 : K_lip * |y| ≤ (K_lip + 1) * (r_s / (2 * (K_lip + 1))) := by
      nlinarith [hbox.K_pos, abs_nonneg y, habs, hry_le, hr_s_pos]
    have h2 : (K_lip + 1) * (r_s / (2 * (K_lip + 1))) = r_s / 2 := by
      have : K_lip + 1 ≠ 0 := by linarith [hbox.K_pos]
      field_simp [this]
    linarith
  have hv_S_semiconv : ConvexOn ℝ (Ioo (-r_y) r_y) (fun y => v_S y + C' * y ^ 2) := by
    refine ⟨convex_Ioo (-r_y) r_y, fun y₁ hy₁ y₂ hy₂ a b ha hb hab => ?_⟩
    have hx₁ : R₂.mulVec ![0, y₁] ∈ euclidBall2 0 ρ_x := (hv_S_abs y₁ hy₁).2
    have hx₂ : R₂.mulVec ![0, y₂] ∈ euclidBall2 0 ρ_x := (hv_S_abs y₂ hy₂).2
    have hc := hbox.v_semiconvex.2 hx₁ hx₂ ha hb hab
    have hlin : a • R₂.mulVec ![0, y₁] + b • R₂.mulVec ![0, y₂] =
        R₂.mulVec ![0, a * y₁ + b * y₂] := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
      congr 1; ext k; fin_cases k <;> simp
    have hsq_u : ∀ u : ℝ, euclidSqFin 2 (R₂.mulVec ![0, u]) = u ^ 2 := by
      intro u; rw [hR₂_sq_norm]; unfold euclidSqFin; simp [Fin.sum_univ_two]
    dsimp [v_S]
    rw [hlin] at hc
    dsimp only at hc
    rw [hsq_u, hsq_u, hsq_u] at hc
    simpa [smul_eq_mul] using hc
  have hv_S_cont : ContinuousOn v_S (Ioo (-r_y) r_y) := by
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    refine ⟨ε / (K_lip + 1), div_pos hε (by linarith [hbox.K_pos]), fun y' hy' hyy' => ?_⟩
    rw [Real.dist_eq] at hyy' ⊢
    have hlip := hv_S_lip y hy y' hy'
    have : K_lip * |y' - y| < (K_lip + 1) * (ε / (K_lip + 1)) := by
      nlinarith [hbox.K_pos, abs_nonneg (y' - y), hyy', hε]
    have h2 : (K_lip + 1) * (ε / (K_lip + 1)) = ε := by
      have : K_lip + 1 ≠ 0 := by linarith [hbox.K_pos]
      field_simp [this]
    linarith
  have hBz_under : ∀ z ∈ B_z, z 2 < v_S (z 1) →
      Ψ_flow z ∈ extDomain3 S P H ∧ Z₃_tilde (Ψ_flow z) = Z₃ (Ψ_flow z) := by
    intro z hz hlt
    have hz_dom : z ∈ U_dom_fl := hVz0_sub_dom (hBz_sub_Vz0 hz)
    have hqs_lt : s_coord (q_slice (z 1) (z 2)) < v (x_coord (q_slice (z 1) (z 2))) := by
      rw [hq_slice_chart]
      have hc := hxs_chart (R₂.mulVec ![0, z 1]) (z 2)
      rw [hc.1, hc.2]; exact hlt
    have hlt_fl : s_coord (Ψ_flow z) < v (x_coord (Ψ_flow z)) :=
      (hflow_under_iff _ hz_dom.1 _ hz_dom.2).mpr hqs_lt
    have hW1_fl : Ψ_flow z ∈ W₁ := hU_fl_sub_W1 (hmaps_Bz_Ufl hz)
    exact hZ₃_tilde_eq_under (Ψ_flow z) hW1_fl.1 hlt_fl
  have hBz_graph : ∀ z ∈ B_z, z 2 = v_S (z 1) → Ψ_flow z ∈ frontier H := by
    intro z hz heq
    have hz_dom : z ∈ U_dom_fl := hVz0_sub_dom (hBz_sub_Vz0 hz)
    have hqs_eq : s_coord (q_slice (z 1) (z 2)) = v (x_coord (q_slice (z 1) (z 2))) := by
      rw [hq_slice_chart]
      have hc := hxs_chart (R₂.mulVec ![0, z 1]) (z 2)
      rw [hc.1, hc.2]; exact heq
    have heq_fl : s_coord (Ψ_flow z) = v (x_coord (Ψ_flow z)) :=
      hflow_graph_inv _ hz_dom.1 hqs_eq _ hz_dom.2
    have hW1_fl : Ψ_flow z ∈ W₁ := hU_fl_sub_W1 (hmaps_Bz_Ufl hz)
    have hx_ρ : x_coord (Ψ_flow z) ∈ euclidBall2 0 ρ_x := by
      have hx1 := hW1_fl.1.1
      rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
      rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
    have hfr := hbox.graph_in_frontier _ hx_ρ
    rwa [← heq_fl, hxs_inv] at hfr
  have hBz_pointed :
      (∀ x ∈ euclidBall2 0 ρ_x, ∀ s ∈ Ioo (-δ_s) δ_s,
        (q₀ + L.mulVec (splitVec3 x s) ∈ H ↔ v x ≤ s)) →
      (∀ z ∈ B_z, (Ψ_flow z ∈ H ↔ v_S (z 1) ≤ z 2)) ∧
      (∀ z ∈ B_z, (Ψ_flow z ∈ frontier H ↔ z 2 = v_S (z 1))) := by
    intro hH_iff
    have h1 : ∀ z ∈ B_z, (Ψ_flow z ∈ H ↔ v_S (z 1) ≤ z 2) := by
      intro z hz
      have hz_dom : z ∈ U_dom_fl := hVz0_sub_dom (hBz_sub_Vz0 hz)
      have hW1_fl : Ψ_flow z ∈ W₁ := hU_fl_sub_W1 (hmaps_Bz_Ufl hz)
      have hx_fl_ρ : x_coord (Ψ_flow z) ∈ euclidBall2 0 ρ_x := by
        have hx1 := hW1_fl.1.1
        rw [mem_euclidBall2_iff_norm hρ₁_pos] at hx1
        rw [mem_euclidBall2_iff_norm hbox.ρ_pos]; linarith
      have hs_fl_δ : s_coord (Ψ_flow z) ∈ Ioo (-δ_s) δ_s :=
        ⟨lt_trans (neg_lt_neg hδ₁_lt) hW1_fl.1.2.1, lt_trans hW1_fl.1.2.2 hδ₁_lt⟩
      have hiff_fl : Ψ_flow z ∈ H ↔ v (x_coord (Ψ_flow z)) ≤ s_coord (Ψ_flow z) := by
        conv_lhs => rw [← hxs_inv (Ψ_flow z)]
        exact hH_iff _ hx_fl_ρ _ hs_fl_δ
      rw [hiff_fl, ← not_lt, hflow_under_iff _ hz_dom.1 _ hz_dom.2, not_lt]
      rw [hq_slice_chart]
      have hc := hxs_chart (R₂.mulVec ![0, z 1]) (z 2)
      change v (x_coord (q₀ + L.mulVec (splitVec3 (R₂.mulVec ![0, z 1]) (z 2)))) ≤
        s_coord (q₀ + L.mulVec (splitVec3 (R₂.mulVec ![0, z 1]) (z 2))) ↔ _
      rw [hc.1, hc.2]
    refine ⟨h1, fun z hz => ⟨fun hfr => ?_, hBz_graph z hz⟩⟩
    have hz_ge : v_S (z 1) ≤ z 2 := (h1 z hz).mp (by rw [← hH_closed.closure_eq]; exact hfr.1)
    by_contra hne
    have hz_gt : v_S (z 1) < z 2 := lt_of_le_of_ne hz_ge (Ne.symm hne)
    let U_gt_q : Set Vec3 := {q ∈ U_fl | v_S ((Ψ_flow_inv q) 1) < (Ψ_flow_inv q) 2}
    have hUgt_open : IsOpen U_gt_q := by
      rw [Metric.isOpen_iff]
      intro q ⟨hqU, hq_gt⟩
      obtain ⟨ε₁, hε₁_pos, hB1⟩ := Metric.isOpen_iff.mp hU_fl_open q hqU
      let gap : ℝ := ((Ψ_flow_inv q) 2 - v_S ((Ψ_flow_inv q) 1)) / 2
      have hgap_pos : 0 < gap := by dsimp [gap]; linarith
      have hinv_ca : ContinuousAt Ψ_flow_inv q :=
        (contDiffOn_pi.mpr hΨ_inv_cd0).continuousOn.continuousAt (hVq0_open.mem_nhds hqU.1)
      have hinv1_ca : ContinuousAt (fun y : Vec3 => (Ψ_flow_inv y) 1) q :=
        ContinuousAt.comp (g := fun p : Vec3 => p 1) (f := Ψ_flow_inv)
          (continuous_apply 1).continuousAt hinv_ca
      have hv_ca : ContinuousAt (fun y : Vec3 => v_S ((Ψ_flow_inv y) 1)) q :=
        ContinuousAt.comp (g := v_S) (f := fun y : Vec3 => (Ψ_flow_inv y) 1)
          (hv_S_cont.continuousAt (isOpen_Ioo.mem_nhds hqU.2.2.1)) hinv1_ca
      have hs_ca : ContinuousAt (fun y : Vec3 => (Ψ_flow_inv y) 2) q :=
        ContinuousAt.comp (g := fun p : Vec3 => p 2) (f := Ψ_flow_inv)
          (continuous_apply 2).continuousAt hinv_ca
      obtain ⟨ε₂, hε₂_pos, hclose⟩ :=
        Metric.continuousAt_iff.mp (hs_ca.sub hv_ca) gap hgap_pos
      refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun y hy => ?_⟩
      refine ⟨hB1 (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left _ _)), ?_⟩
      have hd := hclose (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _))
      rw [Real.dist_eq] at hd
      have h1' := (abs_lt.mp hd).1
      dsimp [gap] at h1'; linarith
    have hUgt_sub_H : U_gt_q ⊆ H := by
      intro q ⟨hqU, hq_gt⟩
      have hq_eq : q = Ψ_flow (Ψ_flow_inv q) := (hright_0 q hqU.1).symm
      rw [hq_eq, h1 (Ψ_flow_inv q) hqU.2]
      exact le_of_lt hq_gt
    have hΨz_Ugt : Ψ_flow z ∈ U_gt_q := by
      refine ⟨hmaps_Bz_Ufl hz, ?_⟩
      rw [hleft_0 z (hBz_sub_Vz0 hz)]; exact hz_gt
    exact hfr.2 (mem_interior.mpr ⟨U_gt_q, hUgt_sub_H, hUgt_open, hΨz_Ugt⟩)
  have hΨ_cd_Bz : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_flow z i) B_z :=
    fun i => (hΨ_flow_cd_dom i).mono fun z hz => hVz0_sub_dom (hBz_sub_Vz0 hz)
  have hZ₃_cd_Ufl : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Z₃_tilde q i) U_fl :=
    fun i => (hZ₃_tilde_cd_raw i).mono fun _ hq => (hU_fl_sub_W1 hq).1
  have hρ_tilde_cd_Ufl : ContDiffOn ℝ (⊤ : ℕ∞) ρ_tilde U_fl :=
    hρ_tilde_cd_W₁.mono hU_fl_sub_W1
  have hUlt_open : IsOpen {z ∈ B_z | z 2 < v_S (z 1)} := by
    have hdiff_cont : ContinuousOn (fun z : Vec3 => z 2 - v_S (z 1)) B_z :=
      (continuous_apply 2).continuousOn.sub
        (hv_S_cont.comp (continuous_apply 1).continuousOn fun z hz => hz.2.1)
    have hpre := hdiff_cont.isOpen_inter_preimage hBz_open
      (isOpen_lt continuous_id (continuous_const (y := (0 : ℝ))))
    convert hpre using 1
    ext z; dsimp; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, sub_lt_zero.mpr h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, sub_lt_zero.mp h2⟩⟩
  have hρ_tilde_eq_under : ∀ q ∈ U_fl ∩ extDomain3 S P H,
      Z₃_tilde q = Z₃ q → ρ_tilde q = ρ q := by
    intro q ⟨hqU, hqW⟩ hZeq
    have hq_erg : q ∈ S.openErgoregion3 := (hU_fl_erg hqU).1
    dsimp [ρ_tilde]
    rw [hZeq, (hρ_props_Wp q ⟨hqW, hq_erg⟩).2.1, neg_neg,
      Real.sqrt_sq (le_of_lt (hρ_props_Wp q ⟨hqW, hq_erg⟩).1)]
  have hcov334_on_le : ∀ z ∈ B_z, z 2 ≤ v_S (z 1) →
      dirDeriv3 ρ_tilde (Ψ_flow z) (Z₃_tilde (Ψ_flow z)) = 0 ∧
      ∀ u : Vec3,
        covDerivAlongVec3 h u Z₃_tilde (Ψ_flow z) =
          (dirDeriv3 ρ_tilde (Ψ_flow z) u / ρ_tilde (Ψ_flow z)) • Z₃_tilde (Ψ_flow z) -
          (bilinForm3 (h (Ψ_flow z)) u (Z₃_tilde (Ψ_flow z)) / ρ_tilde (Ψ_flow z)) •
            gradVec3 h ρ_tilde (Ψ_flow z) := by
    let U_under_q : Set Vec3 := {q ∈ U_fl | (Ψ_flow_inv q) 2 < v_S ((Ψ_flow_inv q) 1)}
    have hU_under_q_open : IsOpen U_under_q := by
      have hinv_cont : ContinuousOn Ψ_flow_inv U_fl :=
        (contDiffOn_pi.mpr hΨ_inv_cd0).continuousOn.mono inter_subset_left
      have hpre := hinv_cont.isOpen_inter_preimage hU_fl_open hUlt_open
      convert hpre using 1
      ext q; dsimp [U_under_q]
      exact ⟨fun ⟨hq1, hq2⟩ => ⟨hq1, hq1.2, hq2⟩, fun ⟨hq1, _, hq2⟩ => ⟨hq1, hq2⟩⟩
    have hZρ_ev_under : ∀ z ∈ B_z, z 2 < v_S (z 1) →
        Z₃_tilde =ᶠ[𝓝 (Ψ_flow z)] Z₃ ∧ ρ_tilde =ᶠ[𝓝 (Ψ_flow z)] ρ := by
      intro z hz hlt
      have hq_mem : Ψ_flow z ∈ U_under_q := by
        refine ⟨hmaps_Bz_Ufl hz, ?_⟩
        rw [hleft_0 z (hBz_sub_Vz0 hz)]; exact hlt
      refine ⟨?_, ?_⟩
      · filter_upwards [hU_under_q_open.mem_nhds hq_mem] with q ⟨hqU, hq_lt⟩
        have hq_eq : q = Ψ_flow (Ψ_flow_inv q) := (hright_0 q hqU.1).symm
        rw [hq_eq]
        exact (hBz_under (Ψ_flow_inv q) hqU.2 hq_lt).2
      · filter_upwards [hU_under_q_open.mem_nhds hq_mem] with q ⟨hqU, hq_lt⟩
        have hq_eq : q = Ψ_flow (Ψ_flow_inv q) := (hright_0 q hqU.1).symm
        have hbu := hBz_under (Ψ_flow_inv q) hqU.2 hq_lt
        rw [← hq_eq] at hbu
        exact hρ_tilde_eq_under q ⟨hqU, hbu.1⟩ hbu.2
    have hΨ_pi_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_flow B_z := contDiffOn_pi.mpr hΨ_cd_Bz
    have hdir_ρ_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w => dirDeriv3 ρ_tilde (Ψ_flow w) (Z₃_tilde (Ψ_flow w))) B_z := by
      unfold dirDeriv3
      refine ContDiffOn.sum fun i _ => ?_
      exact ((hZ₃_cd_Ufl i).comp hΨ_pi_cd hmaps_Bz_Ufl).mul
        ((contDiffOn_pderiv3_top i hU_fl_open hρ_tilde_cd_Ufl).comp hΨ_pi_cd hmaps_Bz_Ufl)
    intro z hz hz_le
    refine ⟨?_, fun u => ?_⟩
    · exact (eq_and_pderiv3_eq_on_le_of_lt hv_S_cont hdir_ρ_cd contDiffOn_const
        (fun w hw0 hw1 hw2 hw_lt => by
          have hw : w ∈ B_z := ⟨hw0, hw1, hw2⟩
          obtain ⟨hZev, hρev⟩ := hZρ_ev_under w hw hw_lt
          have hbu := hBz_under w hw hw_lt
          have hq_Wp : Ψ_flow w ∈ extDomain3 S P H ∩ S.openErgoregion3 :=
            ⟨hbu.1, (hU_fl_erg (hmaps_Bz_Ufl hw)).1⟩
          unfold dirDeriv3
          have hp_eq : ∀ i : Fin 3, pderiv3 i ρ_tilde (Ψ_flow w) = pderiv3 i ρ (Ψ_flow w) := by
            intro i; unfold pderiv3; rw [hρev.fderiv_eq]
          simp_rw [hZev.self_of_nhds, hp_eq]
          exact (hρ_props_Wp (Ψ_flow w) hq_Wp).2.2)
        hz.1 hz.2.1 hz.2.2 hz_le).1
    · ext m
      have hlhs_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w => covDerivAlongVec3 h u Z₃_tilde (Ψ_flow w) m) B_z := by
        unfold covDerivAlongVec3
        refine (ContDiffOn.sum fun j _ => (contDiffOn_const (c := u j)).mul
          ((contDiffOn_pderiv3_top j hU_fl_open (hZ₃_cd_Ufl m)).comp hΨ_pi_cd hmaps_Bz_Ufl)).add
          (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_)
        have hchr : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel3 h q m i j) U_fl :=
          (contDiffOn_christoffel3_quotientMetric3 S m i j).mono fun q hq => (hU_fl_erg hq).1
        exact ((hchr.comp hΨ_pi_cd hmaps_Bz_Ufl).mul (contDiffOn_const (c := u i))).mul
          ((hZ₃_cd_Ufl j).comp hΨ_pi_cd hmaps_Bz_Ufl)
      have hrhs_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w =>
            ((dirDeriv3 ρ_tilde (Ψ_flow w) u / ρ_tilde (Ψ_flow w)) • Z₃_tilde (Ψ_flow w) -
             (bilinForm3 (h (Ψ_flow w)) u (Z₃_tilde (Ψ_flow w)) / ρ_tilde (Ψ_flow w)) •
              gradVec3 h ρ_tilde (Ψ_flow w)) m) B_z := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hρ_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => ρ_tilde (Ψ_flow w)) B_z :=
          hρ_tilde_cd_Ufl.comp hΨ_pi_cd hmaps_Bz_Ufl
        have hρ_ne_Bz : ∀ w ∈ B_z, ρ_tilde (Ψ_flow w) ≠ 0 :=
          fun w hw => ne_of_gt (hρ_tilde_props_W₁ (Ψ_flow w) (hU_fl_sub_W1 (hmaps_Bz_Ufl hw))).1
        have hdρ_u : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => dirDeriv3 ρ_tilde (Ψ_flow w) u) B_z := by
          unfold dirDeriv3
          exact ContDiffOn.sum fun i _ => (contDiffOn_const (c := u i)).mul
            ((contDiffOn_pderiv3_top i hU_fl_open hρ_tilde_cd_Ufl).comp hΨ_pi_cd hmaps_Bz_Ufl)
        have hbil_u : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun w => bilinForm3 (h (Ψ_flow w)) u (Z₃_tilde (Ψ_flow w))) B_z := by
          unfold bilinForm3
          exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
            ((contDiffOn_const (c := u i)).mul ((hh_cd_Ω i j).comp hΨ_pi_cd
              fun w hw => S.Q_sub_Ω₃ (hU_fl_erg (hmaps_Bz_Ufl hw)).1.1)).mul
              ((hZ₃_cd_Ufl j).comp hΨ_pi_cd hmaps_Bz_Ufl)
        have hgrad_m : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => gradVec3 h ρ_tilde (Ψ_flow w) m) B_z := by
          unfold gradVec3
          refine ContDiffOn.sum fun j _ => ?_
          have hinv_mj : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (h q)⁻¹ m j) U_fl := by
            intro q hq
            have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ (hU_fl_erg hq).1.1
            have hdet_ne : (h q).det ≠ 0 := isUnit_iff_ne_zero.mp (hh_det_erg q (hU_fl_erg hq).1)
            exact (contDiffAt_matrix_inv_entry3
              (fun a b => (hh_cd_Ω a b).contDiffAt (S.isOpen_Ω₃.mem_nhds hqΩ))
              hdet_ne m j).contDiffWithinAt
          exact (hinv_mj.comp hΨ_pi_cd hmaps_Bz_Ufl).mul
            ((contDiffOn_pderiv3_top j hU_fl_open hρ_tilde_cd_Ufl).comp hΨ_pi_cd hmaps_Bz_Ufl)
        exact ((hdρ_u.div hρ_comp hρ_ne_Bz).mul ((hZ₃_cd_Ufl m).comp hΨ_pi_cd hmaps_Bz_Ufl)).sub
          ((hbil_u.div hρ_comp hρ_ne_Bz).mul hgrad_m)
      exact (eq_and_pderiv3_eq_on_le_of_lt hv_S_cont hlhs_cd hrhs_cd
        (fun w hw0 hw1 hw2 hw_lt => by
          have hw : w ∈ B_z := ⟨hw0, hw1, hw2⟩
          obtain ⟨hZev, hρev⟩ := hZρ_ev_under w hw hw_lt
          have hbu := hBz_under w hw hw_lt
          have hq_Wp : Ψ_flow w ∈ extDomain3 S P H ∩ S.openErgoregion3 :=
            ⟨hbu.1, (hU_fl_erg (hmaps_Bz_Ufl hw)).1⟩
          have hpZ_eq : ∀ j k : Fin 3,
              pderiv3 j (fun q => Z₃_tilde q k) (Ψ_flow w) =
                pderiv3 j (fun q => Z₃ q k) (Ψ_flow w) := by
            intro j k; unfold pderiv3
            have hevk : (fun q => Z₃_tilde q k) =ᶠ[𝓝 (Ψ_flow w)] (fun q => Z₃ q k) := by
              filter_upwards [hZev] with y hy; rw [hy]
            rw [hevk.fderiv_eq]
          have hpρ_eq : ∀ j : Fin 3, pderiv3 j ρ_tilde (Ψ_flow w) = pderiv3 j ρ (Ψ_flow w) := by
            intro j; unfold pderiv3; rw [hρev.fderiv_eq]
          have hcov_eq : covDerivAlongVec3 h u Z₃_tilde (Ψ_flow w) m =
              covDerivAlongVec3 h u Z₃ (Ψ_flow w) m := by
            unfold covDerivAlongVec3
            simp_rw [hpZ_eq, hZev.self_of_nhds]
          have hdir_eq : dirDeriv3 ρ_tilde (Ψ_flow w) u = dirDeriv3 ρ (Ψ_flow w) u := by
            unfold dirDeriv3; simp_rw [hpρ_eq]
          have hgrad_eq : gradVec3 h ρ_tilde (Ψ_flow w) m = gradVec3 h ρ (Ψ_flow w) m := by
            unfold gradVec3; simp_rw [hpρ_eq]
          rw [hcov_eq, hcovZ_Wp (Ψ_flow w) hq_Wp u]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            hdir_eq, hgrad_eq, hZev.self_of_nhds, hρev.self_of_nhds]
          rfl)
        hz.1 hz.2.1 hz.2.2 hz_le).1
  obtain ⟨ρ_sq, β_fl, q_opt, hρ_sq_cd, hρ_sq_pos, hβ_fl_cd, hβ_fl_00, hβ_fl_10,
    hq_opt_cd, hq_opt_symm, hq_opt_det, hq_opt_posDef, hmetric_chr_beta_on_le⟩ :=
    optical_metric_of_flow_chart hfam (q₀ := q₀) (ρ_tilde := ρ_tilde) (Z₃_tilde := Z₃_tilde)
      (Ψ_flow := Ψ_flow) hδ_ϕ_pos hr_y_pos hr_s_pos hv_S_cont
      (fun _ hz => (hU_fl_erg (hmaps_Bz_Ufl hz)).1)
      (fun _ hz => hρ_tilde_props_W₁ _ (hU_fl_sub_W1 (hmaps_Bz_Ufl hz)))
      hΨ_cd_Bz (fun z hz => hdet_Vz0 z (hBz_sub_Vz0 hz)) hΨ_flow_0
      (fun z hz => hΨ_flow_p0 z (hVz0_sub_dom (hBz_sub_Vz0 hz)))
      horth_col1 horth_col2 hUlt_open hBz_under
  obtain ⟨r_conv, hr_conv_pos, hr_conv_lt_ry, hr_conv_lt_rs, hr_conv_sub_U₂, hconv_geod⟩ :=
    optical_flow_chart_short_geod_convexity4 hε₀ hfam hδ_ϕ_pos hr_y_pos hr_s_pos
      (fun z hz => (hU_fl_erg (hmaps_Bz_Ufl hz)).1) hΨ_cd_Bz
      (fun z hz => hdet_Vz0 z (hBz_sub_Vz0 hz)) hv_S_cont
      (fun z hz hlt => (hBz_under z hz hlt).1) hBz_graph
      hρ_sq_cd hρ_sq_pos hβ_fl_cd hq_opt_cd hq_opt_symm hq_opt_det hq_opt_posDef
      hmetric_chr_beta_on_le
  refine ⟨U_fl, Z₃_tilde, ρ_tilde, R₂, α_y, α_s, δ_ϕ, r_y, r_s, r_conv,
    Ψ_flow, Ψ_flow_inv, v_S, ρ_sq, β_fl, q_opt,
    hU_fl_open, hq0_Ufl, hU_fl_erg, hZ₃_cd_Ufl, hρ_tilde_cd_Ufl,
    fun q hq => hρ_tilde_props_W₁ q (hU_fl_sub_W1 hq),
    hR₂tR₂, hδ_ϕ_pos, hr_y_pos, hr_s_pos, hr_conv_pos,
    hr_conv_lt_ry, hr_conv_lt_rs, hr_conv_sub_U₂,
    fun _ => rfl, hv_S_0, hv_S_abs, hv_S_lip, hv_S_semiconv,
    hΨ_cd_Bz,
    fun i => (hΨ_inv_cd0 i).mono inter_subset_left,
    hmaps_Bz_Ufl, hmaps_Ufl_Bz,
    fun z hz => hleft_0 z (hBz_sub_Vz0 hz),
    fun q hq => hright_0 q hq.1,
    fun z hz => hdet_Vz0 z (hBz_sub_Vz0 hz),
    hΨ_flow_0, hΨ_inv_q0,
    fun z hz i => hΨ_flow_p0 z (hVz0_sub_dom (hBz_sub_Vz0 hz)) i,
    hjac_0_col1, hjac_0_col2, horth_col1, horth_col2,
    hBz_under, hBz_graph, hBz_pointed, hcov334_on_le,
    hρ_sq_cd, hρ_sq_pos, hβ_fl_cd, hβ_fl_00, hβ_fl_10,
    hq_opt_cd, hq_opt_symm, hq_opt_det, hq_opt_posDef,
    hmetric_chr_beta_on_le, hconv_geod⟩

end TruthMines.DegenerateErgoregionKillingExtension
