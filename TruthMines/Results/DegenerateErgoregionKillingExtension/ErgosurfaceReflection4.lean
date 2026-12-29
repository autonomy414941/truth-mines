module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.ErgosurfaceFlatChart4

/-!
# Null geodesic reflection in the adapted ergosurface chart
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-- `8D` first-order affine geodesic ODE vector field `(x, v) ↦ (v, -Γ(x)(v, v))`. -/
private def affGeodVec8 (g : Sym2Field4) (z : Fin 8 → ℝ) : Fin 8 → ℝ :=
  pack44 (unpackV44 z)
    (fun σ => -∑ μ : Fin 4, ∑ ν : Fin 4,
      christoffel4 g (unpackX44 z) σ μ ν * unpackV44 z μ * unpackV44 z ν)

private lemma contDiffOn_affGeodVec8 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (affGeodVec8 S.g)
      {z : Fin 8 → ℝ | unpackX44 z ∈ stationaryCylinder4 S.Ω₃} := by
  let U8 : Set (Fin 8 → ℝ) := {z | unpackX44 z ∈ stationaryCylinder4 S.Ω₃}
  have hΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hdet : ∀ x ∈ stationaryCylinder4 S.Ω₃, (S.g x).det ≠ 0 :=
    fun x hx => ne_of_lt (S.vacuum.lorentzian x hx).det_neg
  have hX : ContDiffOn ℝ (⊤ : ℕ∞) unpackX44 U8 := contDiff_unpackX44.contDiffOn
  have hV : ContDiffOn ℝ (⊤ : ℕ∞) unpackV44 U8 := contDiff_unpackV44.contDiffOn
  have hmapsX : MapsTo unpackX44 U8 (stationaryCylinder4 S.Ω₃) := fun _ hz => hz
  have hchris : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 8 → ℝ => christoffel4 S.g (unpackX44 z) σ μ ν) U8 :=
    fun σ μ ν => (contDiffOn_christoffel4 hΩ_open S.vacuum.smooth hdet σ μ ν).comp hX hmapsX
  have hvc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 8 → ℝ => unpackV44 z μ) U8 :=
    fun μ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.comp
      contDiff_unpackV44).contDiffOn
  have hacc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Fin 8 → ℝ => fun σ : Fin 4 =>
        -∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (unpackX44 z) σ μ ν * unpackV44 z μ * unpackV44 z ν) U8 := by
    refine contDiffOn_pi.mpr fun σ => ?_
    exact (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hchris σ μ ν).mul (hvc μ)).mul (hvc ν)).neg
  exact contDiff_pack44.comp_contDiffOn (hV.prodMk hacc)

/-- Local smooth (`C^∞`) affine geodesic reparametrization of a Euclidean-arclength geodesic
`(γ_ext, v_ext)` around `s₀ ∈ (a, s₀ + ε)`. -/
private lemma exists_affine_reparam_of_euclidGeod_near
    (S : RotatingDegenerateVacuumExterior4)
    {a s₀ ε : ℝ} (has₀ : a < s₀) (hε_pos : 0 < ε)
    {γ_ext v_ext : ℝ → Vec4}
    (hext_Q : ∀ s ∈ Ioo a (s₀ + ε), γ_ext s ∈ stationaryCylinder4 S.Q)
    (hext_γ_hd : ∀ s ∈ Ioo a (s₀ + ε), ∀ μ : Fin 4, HasDerivAt (fun t => γ_ext t μ) (v_ext s μ) s)
    (hext_v_hd : ∀ s ∈ Ioo a (s₀ + ε), ∀ μ : Fin 4,
      HasDerivAt (fun t => v_ext t μ) (euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s) μ) s)
    (hv₀_unit : euclidSq4 (v_ext s₀) = 1) :
    ∃ (τ₁ δ₁ : ℝ) (γ_aff X_aff : ℝ → Vec4) (τ_of_s : ℝ → ℝ),
      0 < τ₁ ∧ 0 < δ₁ ∧ δ₁ < ε ∧ a < s₀ - δ₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) γ_aff ∧
      ContDiff ℝ (⊤ : ℕ∞) X_aff ∧
      ContDiff ℝ (⊤ : ℕ∞) τ_of_s ∧
      γ_aff 0 = γ_ext s₀ ∧ X_aff 0 = v_ext s₀ ∧ τ_of_s s₀ = 0 ∧
      StrictMonoOn τ_of_s (Icc (s₀ - δ₁) (s₀ + δ₁)) ∧
      (∀ τ ∈ Icc (-τ₁) τ₁,
        γ_aff τ ∈ stationaryCylinder4 S.Q ∧
        (∀ μ : Fin 4, HasDerivAt (fun r => γ_aff r μ) (X_aff τ μ) τ) ∧
        (∀ σ : Fin 4, HasDerivAt (fun r => X_aff r σ)
          (-∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (γ_aff τ) σ μ ν * X_aff τ μ * X_aff τ ν) τ)) ∧
      (∀ s ∈ Icc (s₀ - δ₁) (s₀ + δ₁),
        γ_ext s = γ_aff (τ_of_s s) ∧
        ∃ c : ℝ, 0 < c ∧ X_aff (τ_of_s s) = c • v_ext s) ∧
      (∀ τ ∈ Icc (-τ₁) 0, ∃ s ∈ Icc (s₀ - δ₁) s₀,
        τ_of_s s = τ ∧ (τ < 0 → s < s₀)) ∧
      (∃ δ_out ∈ Ioo 0 δ₁, ∀ s ∈ Ioo s₀ (s₀ + δ_out), τ_of_s s ∈ Ioo 0 τ₁) ∧
      (∀ {τ₂ : ℝ}, 0 ≤ τ₂ → τ₂ ≤ τ₁ →
        ∀ (γ₂ X₂ : ℝ → Vec4),
          (∀ τ ∈ Icc 0 τ₂, γ₂ τ ∈ stationaryCylinder4 S.Ω₃) →
          (∀ τ ∈ Icc 0 τ₂, ∀ μ : Fin 4, HasDerivAt (fun r => γ₂ r μ) (X₂ τ μ) τ) →
          (∀ τ ∈ Icc 0 τ₂, ∀ σ : Fin 4, HasDerivAt (fun r => X₂ r σ)
            (-∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 S.g (γ₂ τ) σ μ ν * X₂ τ μ * X₂ τ ν) τ) →
          γ₂ 0 = γ_ext s₀ → X₂ 0 = v_ext s₀ →
          ∀ τ ∈ Icc 0 τ₂, γ_aff τ = γ₂ τ) := by
  have hs₀_Ioo : s₀ ∈ Ioo a (s₀ + ε) := ⟨has₀, lt_add_of_pos_right s₀ hε_pos⟩
  let p₀ : Vec4 := γ_ext s₀
  let v₀ : Vec4 := v_ext s₀
  have hp₀_Q : p₀ ∈ stationaryCylinder4 S.Q := hext_Q s₀ hs₀_Ioo
  let U8_Ω : Set (Fin 8 → ℝ) := {z | unpackX44 z ∈ stationaryCylinder4 S.Ω₃}
  let U8_Q : Set (Fin 8 → ℝ) := {z | unpackX44 z ∈ stationaryCylinder4 S.Q}
  have hU8Ω_open : IsOpen U8_Ω :=
    (isOpen_stationaryCylinder4 S.isOpen_Ω₃).preimage contDiff_unpackX44.continuous
  have hU8Q_open : IsOpen U8_Q :=
    (isOpen_stationaryCylinder4 S.isOpen_Q).preimage contDiff_unpackX44.continuous
  have hU8Q_sub : U8_Q ⊆ U8_Ω := fun _ hz => S.Q_sub_Ω₃ hz
  have hz₀_U8Q : pack44 p₀ v₀ ∈ U8_Q := by
    show unpackX44 (pack44 p₀ v₀) ∈ stationaryCylinder4 S.Q
    rw [unpackX44_pack44]; exact hp₀_Q
  obtain ⟨V8, F8_cut, Φ8_cut, hV8_open, hK8_V8, hV8_sub, _, hF8_eq, hΦ8_cd, hΦ8_0, _, hΦ8_ode⟩ :=
    exists_global_cutoff_ode_flow_fin hU8Q_open (isCompact_singleton (x := pack44 p₀ v₀))
      (singleton_subset_iff.mpr hz₀_U8Q) ((contDiffOn_affGeodVec8 S).mono hU8Q_sub)
  have hz₀_V8 : pack44 p₀ v₀ ∈ V8 := hK8_V8 (mem_singleton _)
  let γ8 : ℝ → Fin 8 → ℝ := fun τ => Φ8_cut τ (pack44 p₀ v₀)
  have hγ8_cd : ContDiff ℝ (⊤ : ℕ∞) γ8 := hΦ8_cd.comp (contDiff_id.prodMk contDiff_const)
  let γ_aff : ℝ → Vec4 := fun τ => unpackX44 (γ8 τ)
  let X_aff : ℝ → Vec4 := fun τ => unpackV44 (γ8 τ)
  have hγ_aff_cd : ContDiff ℝ (⊤ : ℕ∞) γ_aff := contDiff_unpackX44.comp hγ8_cd
  have hX_aff_cd : ContDiff ℝ (⊤ : ℕ∞) X_aff := contDiff_unpackV44.comp hγ8_cd
  have hγ_aff_0 : γ_aff 0 = p₀ := by dsimp [γ_aff, γ8]; rw [hΦ8_0, unpackX44_pack44]
  have hX_aff_0 : X_aff 0 = v₀ := by dsimp [X_aff, γ8]; rw [hΦ8_0, unpackV44_pack44]
  have haff_ode : ∀ τ : ℝ, γ8 τ ∈ V8 →
      γ_aff τ ∈ stationaryCylinder4 S.Q ∧
      (∀ μ : Fin 4, HasDerivAt (fun r => γ_aff r μ) (X_aff τ μ) τ) ∧
      (∀ σ : Fin 4, HasDerivAt (fun r => X_aff r σ)
        (-∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (γ_aff τ) σ μ ν * X_aff τ μ * X_aff τ ν) τ) := by
    intro τ hτV
    have hQ : γ_aff τ ∈ stationaryCylinder4 S.Q := hV8_sub hτV
    have h8 : ∀ k : Fin 8,
        HasDerivAt (fun r => pack44 (γ_aff r) (X_aff r) k) (affGeodVec8 S.g (γ8 τ) k) τ := by
      intro k
      have hfn : (fun r => pack44 (γ_aff r) (X_aff r) k) = fun r => γ8 r k := by
        ext r; dsimp [γ_aff, X_aff, pack44, unpackX44, unpackV44]
        split_ifs with hk
        · rfl
        · congr 1; ext; dsimp; omega
      rw [hfn, ← hF8_eq (γ8 τ) hτV]
      exact hΦ8_ode τ (pack44 p₀ v₀) k
    obtain ⟨hdγ, hdX⟩ := (hasDerivAt_pack44_iff (γ := γ_aff) (v := X_aff)
      (dγ := X_aff τ)
      (dv := fun σ => -∑ μ : Fin 4, ∑ ν : Fin 4,
        christoffel4 S.g (γ_aff τ) σ μ ν * X_aff τ μ * X_aff τ ν) (s := τ)).mp h8
    exact ⟨hQ, hdγ, hdX⟩
  have hX_sq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun τ => euclidSq4 (X_aff τ)) := by
    unfold euclidSq4 euclidSqFin
    exact ContDiff.sum fun μ _ => (((coordCLM4 μ).contDiff.comp hX_aff_cd).pow 2)
  have hX_sq_0 : euclidSq4 (X_aff 0) = 1 := by rw [hX_aff_0]; exact hv₀_unit
  have h0_pre_V8 : (0 : ℝ) ∈ γ8 ⁻¹' V8 := by
    show γ8 0 ∈ V8; dsimp [γ8]; rw [hΦ8_0]; exact hz₀_V8
  have hev_τ : ∀ᶠ τ in 𝓝 (0 : ℝ), γ8 τ ∈ V8 ∧ 0 < euclidSq4 (X_aff τ) :=
    Filter.inter_mem
      ((hV8_open.preimage hγ8_cd.continuous).mem_nhds h0_pre_V8)
      (((hX_sq_cd.continuous.tendsto 0 |> tendsto_order.mp).1 0 (by rw [hX_sq_0]; norm_num)))
  obtain ⟨τ₀, hτ₀_pos, hball_τ₀⟩ := Metric.eventually_nhds_iff.mp hev_τ
  have hτ₀_prop : ∀ τ : ℝ, |τ| < τ₀ → γ8 τ ∈ V8 ∧ 0 < euclidSq4 (X_aff τ) := by
    intro τ hτ
    apply hball_τ₀
    rwa [Real.dist_eq, sub_zero]
  let n₄ : ℝ → ℝ := fun τ => Real.sqrt (euclidSq4 (X_aff τ))
  have hn₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) n₄ (Ioo (-τ₀) τ₀) := by
    intro τ hτ
    have habs : |τ| < τ₀ := abs_lt.mpr hτ
    exact ((hX_sq_cd.contDiffAt.sqrt
      (ne_of_gt (hτ₀_prop τ habs).2)).of_le (by simp)).contDiffWithinAt
  have hn₄_pos : ∀ τ : ℝ, |τ| < τ₀ → 0 < n₄ τ :=
    fun τ hτ => Real.sqrt_pos.mpr (hτ₀_prop τ hτ).2
  have hn₄_0 : n₄ 0 = 1 := by dsimp [n₄]; rw [hX_sq_0, Real.sqrt_one]
  -- 1D autonomous ODE `τ'(s) = (n₄ (τ s))⁻¹`, `τ(s₀) = 0`
  let U1 : Set (Fin 1 → ℝ) := {y | |y 0| < τ₀}
  have hU1_open : IsOpen U1 :=
    isOpen_lt (continuous_abs.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).continuous) continuous_const
  have h0_U1 : (0 : Fin 1 → ℝ) ∈ U1 := by simp [U1, hτ₀_pos]
  let F1 : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y => fun _ => (n₄ (y 0))⁻¹
  have hF1_cd : ContDiffOn ℝ (⊤ : ℕ∞) F1 U1 := by
    rw [contDiffOn_pi]; intro _
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 1 → ℝ => n₄ (y 0)) U1 :=
      hn₄_cd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff.contDiffOn
        (fun y hy => abs_lt.mp hy)
    exact hcomp.inv fun y hy => ne_of_gt (hn₄_pos (y 0) hy)
  obtain ⟨V1, F1_cut, Φ1_cut, hV1_open, hK1_V1, hV1_sub, _, hF1_eq, hΦ1_cd, hΦ1_0, _, hΦ1_ode⟩ :=
    exists_global_cutoff_ode_flow_fin hU1_open (isCompact_singleton (x := (0 : Fin 1 → ℝ)))
      (singleton_subset_iff.mpr h0_U1) hF1_cd
  have h0_V1 : (0 : Fin 1 → ℝ) ∈ V1 := hK1_V1 (mem_singleton _)
  let y1_of_s : ℝ → Fin 1 → ℝ := fun s => Φ1_cut (s - s₀) 0
  have hy1_cd : ContDiff ℝ (⊤ : ℕ∞) y1_of_s :=
    hΦ1_cd.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)
  let τ_of_s : ℝ → ℝ := fun s => y1_of_s s 0
  have hτ_of_s_cd : ContDiff ℝ (⊤ : ℕ∞) τ_of_s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff.comp hy1_cd
  have hτ_of_s_s₀ : τ_of_s s₀ = 0 := by
    dsimp [τ_of_s, y1_of_s]; rw [sub_self, hΦ1_0]; rfl
  obtain ⟨r_s1, hr_s1_pos, hball_V1⟩ :=
    Metric.isOpen_iff.mp (hV1_open.preimage hy1_cd.continuous) s₀
      (by show y1_of_s s₀ ∈ V1; dsimp [y1_of_s]; rw [sub_self, hΦ1_0]; exact h0_V1)
  let δ₁ : ℝ := min (r_s1 / 2) (min (ε / 2) ((s₀ - a) / 2))
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (half_pos hr_s1_pos) (lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr has₀)))
  have hδ₁_lt_ε : δ₁ < ε :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε_pos)
  have ha_lt_δ₁ : a < s₀ - δ₁ := by
    have hle : δ₁ ≤ (s₀ - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hle, has₀]
  have hIcc_sub_Ioo : Icc (s₀ - δ₁) (s₀ + δ₁) ⊆ Ioo a (s₀ + ε) := fun s hs =>
    ⟨lt_of_lt_of_le ha_lt_δ₁ hs.1, lt_of_le_of_lt hs.2 (by linarith only [hδ₁_lt_ε])⟩
  have hy1_in_V1 : ∀ s ∈ Icc (s₀ - δ₁) (s₀ + δ₁), y1_of_s s ∈ V1 := by
    intro s hs
    apply hball_V1
    rw [mem_ball, Real.dist_eq, abs_lt]
    have hle : δ₁ ≤ r_s1 / 2 := min_le_left _ _
    exact ⟨by linarith only [hs.1, hle, hr_s1_pos],
           by linarith only [hs.2, hle, hr_s1_pos]⟩
  have hτ_abs_lt : ∀ s ∈ Icc (s₀ - δ₁) (s₀ + δ₁), |τ_of_s s| < τ₀ :=
    fun s hs => hV1_sub (hy1_in_V1 s hs)
  have hτ_of_s_hd : ∀ s ∈ Icc (s₀ - δ₁) (s₀ + δ₁),
      HasDerivAt τ_of_s ((n₄ (τ_of_s s))⁻¹) s := by
    intro s hs
    have hsh : HasDerivAt (fun r : ℝ => r - s₀) 1 s := by
      simpa using (hasDerivAt_id' s).sub_const s₀
    have hode := hΦ1_ode (s - s₀) 0 0
    rw [hF1_eq _ (hy1_in_V1 s hs)] at hode
    exact (hode.scomp s hsh).congr_deriv (one_smul ℝ _)
  have hτ_mono : StrictMonoOn τ_of_s (Icc (s₀ - δ₁) (s₀ + δ₁)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hτ_of_s_cd.continuous.continuousOn) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hs_cc : s ∈ Icc (s₀ - δ₁) (s₀ + δ₁) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    rw [(hτ_of_s_hd s hs_cc).deriv]
    exact inv_pos.mpr (hn₄_pos (τ_of_s s) (hτ_abs_lt s hs_cc))
  -- Compare `(γ_ext, v_ext)` with `(γ_aff ∘ τ_of_s, (n₄ ∘ τ_of_s)⁻¹ • (X_aff ∘ τ_of_s))`
  let v_raw : ℝ → Vec4 := fun τ => (n₄ τ)⁻¹ • X_aff τ
  have hv_raw_tau_hd : ∀ τ : ℝ, |τ| < τ₀ → ∀ μ : Fin 4,
      HasDerivAt (fun r => v_raw r μ)
        (n₄ τ * euclidGeodAccelVec4 S.g (γ_aff τ) (v_raw τ) μ) τ := by
    intro τ hτ μ
    obtain ⟨_, _, hdX⟩ := haff_ode τ (hτ₀_prop τ hτ).1
    let W₄ : Vec4 := fun σ => -∑ α : Fin 4, ∑ β : Fin 4,
      christoffel4 S.g (γ_aff τ) σ α β * X_aff τ α * X_aff τ β
    have hsq_hd : HasDerivAt (fun r => euclidSq4 (X_aff r))
        (2 * ∑ α : Fin 4, X_aff τ α * W₄ α) τ := by
      have hsum : HasDerivAt (fun r => ∑ α : Fin 4, X_aff r α * X_aff r α)
          (∑ α : Fin 4, (W₄ α * X_aff τ α + X_aff τ α * W₄ α)) τ :=
        HasDerivAt.fun_sum fun α _ => (hdX α).fun_mul (hdX α)
      have hfn : (fun r => euclidSq4 (X_aff r)) = fun r => ∑ α : Fin 4, X_aff r α * X_aff r α := by
        ext r; unfold euclidSq4 euclidSqFin; simp [sq]
      rw [hfn]
      exact hsum.congr_deriv (by simp only [Fin.sum_univ_four]; ring)
    have hn_hd : HasDerivAt n₄ ((∑ α : Fin 4, X_aff τ α * W₄ α) / n₄ τ) τ := by
      have hs := hsq_hd.sqrt (ne_of_gt (hτ₀_prop τ hτ).2)
      exact hs.congr_deriv (by dsimp [n₄]; ring)
    have hn_ne : n₄ τ ≠ 0 := ne_of_gt (hn₄_pos τ hτ)
    have hnsq : (n₄ τ) ^ 2 = euclidSq4 (X_aff τ) :=
      Real.sq_sqrt (le_of_lt (hτ₀_prop τ hτ).2)
    have hv_unit : (∑ α : Fin 4, (v_raw τ α) ^ 2) = 1 := by
      have hsc : (∑ α : Fin 4, (v_raw τ α) ^ 2) = ((n₄ τ)⁻¹) ^ 2 * euclidSq4 (X_aff τ) := by
        dsimp [v_raw]; unfold euclidSq4 euclidSqFin
        simp only [Fin.sum_univ_four]; ring
      rw [hsc, ← hnsq]; field_simp [hn_ne]
    have hX_eq : ∀ α : Fin 4, X_aff τ α = n₄ τ * v_raw τ α := by
      intro α; dsimp [v_raw]; field_simp [hn_ne]
    have hW_eq : ∀ α : Fin 4,
        W₄ α = -(n₄ τ) ^ 2 * ∑ β : Fin 4, ∑ δ : Fin 4,
          christoffel4 S.g (γ_aff τ) α β δ * v_raw τ β * v_raw τ δ := by
      intro α
      dsimp only [W₄]
      simp_rw [hX_eq]
      simp only [Fin.sum_univ_four]; ring
    have hdot_XW :
        (∑ α : Fin 4, X_aff τ α * W₄ α) =
          -(n₄ τ) ^ 3 * euclidGeodScale4 S.g (γ_aff τ) (v_raw τ) := by
      simp_rw [hW_eq, hX_eq]
      unfold euclidGeodScale4
      simp only [Fin.sum_univ_four]; ring
    have hd_prod := (hn_hd.inv hn_ne).fun_mul (hdX μ)
    change HasDerivAt (fun r => (n₄ r)⁻¹ * X_aff r μ) _ τ
    refine hd_prod.congr_deriv ?_
    change -((∑ α : Fin 4, X_aff τ α * W₄ α) / n₄ τ) / (n₄ τ) ^ 2 * X_aff τ μ +
        (n₄ τ)⁻¹ * W₄ μ = n₄ τ * euclidGeodAccelVec4 S.g (γ_aff τ) (v_raw τ) μ
    rw [hdot_XW, hW_eq μ, hX_eq μ]
    unfold euclidGeodAccelVec4
    field_simp [hn_ne]; ring
  let γ_euc2 : ℝ → Vec4 := fun s => γ_aff (τ_of_s s)
  let v_euc2 : ℝ → Vec4 := fun s => v_raw (τ_of_s s)
  have heuc_eq : ∀ s ∈ Icc (s₀ - δ₁) (s₀ + δ₁),
      pack44 (γ_ext s) (v_ext s) = pack44 (γ_euc2 s) (v_euc2 s) := by
    have hs₀_cc : s₀ ∈ Icc (s₀ - δ₁) (s₀ + δ₁) :=
      ⟨by linarith only [hδ₁_pos], by linarith only [hδ₁_pos]⟩
    refine ode_unique_on_Icc hU8Ω_open ((contDiffOn_euclidGeodVec8 S).of_le (by simp)) hs₀_cc
      (fun s hs => by
        show unpackX44 (pack44 (γ_ext s) (v_ext s)) ∈ stationaryCylinder4 S.Ω₃
        rw [unpackX44_pack44]; exact S.Q_sub_Ω₃ (hext_Q s (hIcc_sub_Ioo hs)))
      (fun s hs => by
        show unpackX44 (pack44 (γ_euc2 s) (v_euc2 s)) ∈ stationaryCylinder4 S.Ω₃
        rw [unpackX44_pack44]
        exact S.Q_sub_Ω₃ (haff_ode (τ_of_s s) (hτ₀_prop _ (hτ_abs_lt s hs)).1).1)
      (fun s hs => by
        have h1 := (hasDerivAt_pack44_iff (γ := γ_ext) (v := v_ext)
          (dγ := v_ext s) (dv := euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s)) (s := s)).mpr
          ⟨hext_γ_hd s (hIcc_sub_Ioo hs), hext_v_hd s (hIcc_sub_Ioo hs)⟩
        intro k
        simpa only [euclidGeodVec8, unpackX44_pack44, unpackV44_pack44] using h1 k)
      (fun s hs => by
        have hτs := hτ_abs_lt s hs
        have hn_ne : n₄ (τ_of_s s) ≠ 0 := ne_of_gt (hn₄_pos _ hτs)
        have hdγ : ∀ μ : Fin 4, HasDerivAt (fun r => γ_euc2 r μ) (v_euc2 s μ) s := by
          intro μ
          have h1 := ((haff_ode (τ_of_s s) (hτ₀_prop _ hτs).1).2.1 μ).scomp s (hτ_of_s_hd s hs)
          exact h1.congr_deriv (by dsimp [v_euc2, v_raw])
        have hdv : ∀ μ : Fin 4,
            HasDerivAt (fun r => v_euc2 r μ)
              (euclidGeodAccelVec4 S.g (γ_euc2 s) (v_euc2 s) μ) s := by
          intro μ
          have h1 := (hv_raw_tau_hd (τ_of_s s) hτs μ).scomp s (hτ_of_s_hd s hs)
          refine h1.congr_deriv ?_
          dsimp [γ_euc2, v_euc2]
          field_simp [hn_ne]
        have h2 := (hasDerivAt_pack44_iff (γ := γ_euc2) (v := v_euc2)
          (dγ := v_euc2 s) (dv := euclidGeodAccelVec4 S.g (γ_euc2 s) (v_euc2 s)) (s := s)).mpr
          ⟨hdγ, hdv⟩
        intro k
        simpa only [euclidGeodVec8, unpackX44_pack44, unpackV44_pack44] using h2 k)
      (by
        dsimp [γ_euc2, v_euc2, v_raw]
        rw [hτ_of_s_s₀, hγ_aff_0, hn₄_0, inv_one, one_smul, hX_aff_0])
  let τ₁ : ℝ := min (-τ_of_s (s₀ - δ₁)) (τ_of_s (s₀ + δ₁))
  have h_left_cc : s₀ - δ₁ ∈ Icc (s₀ - δ₁) (s₀ + δ₁) := ⟨le_rfl, by linarith only [hδ₁_pos]⟩
  have h_mid_cc : s₀ ∈ Icc (s₀ - δ₁) (s₀ + δ₁) :=
    ⟨by linarith only [hδ₁_pos], by linarith only [hδ₁_pos]⟩
  have h_right_cc : s₀ + δ₁ ∈ Icc (s₀ - δ₁) (s₀ + δ₁) := ⟨by linarith only [hδ₁_pos], le_rfl⟩
  have hτ_left_neg : τ_of_s (s₀ - δ₁) < 0 := by
    rw [← hτ_of_s_s₀]; exact hτ_mono h_left_cc h_mid_cc (by linarith only [hδ₁_pos])
  have hτ_right_pos : 0 < τ_of_s (s₀ + δ₁) := by
    rw [← hτ_of_s_s₀]; exact hτ_mono h_mid_cc h_right_cc (by linarith only [hδ₁_pos])
  have hτ₁_pos : 0 < τ₁ := lt_min (neg_pos.mpr hτ_left_neg) hτ_right_pos
  have hτ₁_lt_τ₀ : τ₁ < τ₀ := by
    have hle : τ₁ ≤ τ_of_s (s₀ + δ₁) := min_le_right _ _
    have habs : |τ_of_s (s₀ + δ₁)| < τ₀ := hτ_abs_lt (s₀ + δ₁) h_right_cc
    rw [abs_of_pos hτ_right_pos] at habs
    exact lt_of_le_of_lt hle habs
  refine ⟨τ₁, δ₁, γ_aff, X_aff, τ_of_s, hτ₁_pos, hδ₁_pos, hδ₁_lt_ε, ha_lt_δ₁,
    hγ_aff_cd, hX_aff_cd, hτ_of_s_cd, hγ_aff_0, hX_aff_0, hτ_of_s_s₀, hτ_mono,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    have habs : |τ| < τ₀ := by
      rw [abs_lt]
      exact ⟨by linarith only [hτ.1, hτ₁_lt_τ₀], by linarith only [hτ.2, hτ₁_lt_τ₀]⟩
    exact haff_ode τ (hτ₀_prop τ habs).1
  · intro s hs
    have hp := heuc_eq s hs
    have hγs : γ_ext s = γ_aff (τ_of_s s) := by
      have h := congr_arg unpackX44 hp
      simpa only [unpackX44_pack44, γ_euc2] using h
    have hvs : v_ext s = v_raw (τ_of_s s) := by
      have h := congr_arg unpackV44 hp
      simpa only [unpackV44_pack44, v_euc2] using h
    have hnpos : 0 < n₄ (τ_of_s s) := hn₄_pos _ (hτ_abs_lt s hs)
    refine ⟨hγs, n₄ (τ_of_s s), hnpos, ?_⟩
    rw [hvs]
    dsimp [v_raw]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnpos), one_smul]
  · intro τ hτ
    have hle_neg : τ_of_s (s₀ - δ₁) ≤ -τ₁ := by
      have : τ₁ ≤ -τ_of_s (s₀ - δ₁) := min_le_left _ _
      linarith only [this]
    have hτ_iv : τ ∈ Icc (τ_of_s (s₀ - δ₁)) (τ_of_s s₀) := by
      rw [hτ_of_s_s₀]; exact ⟨hle_neg.trans hτ.1, hτ.2⟩
    obtain ⟨s, hs_iv, hs_eq⟩ := intermediate_value_Icc (by linarith only [hδ₁_pos])
      hτ_of_s_cd.continuous.continuousOn hτ_iv
    refine ⟨s, hs_iv, hs_eq, fun hτ_neg => ?_⟩
    by_contra hnot_lt
    have hs_eq_s₀ : s = s₀ := le_antisymm hs_iv.2 (not_lt.mp hnot_lt)
    rw [hs_eq_s₀, hτ_of_s_s₀] at hs_eq
    linarith only [hs_eq, hτ_neg]
  · have hev_out : ∀ᶠ s in 𝓝 s₀, τ_of_s s < τ₁ :=
      (hτ_of_s_cd.continuous.tendsto s₀ |> tendsto_order.mp).2 τ₁
        (by rw [hτ_of_s_s₀]; exact hτ₁_pos)
    obtain ⟨r_out, hr_out_pos, hball_out⟩ := Metric.eventually_nhds_iff.mp hev_out
    let δ_out : ℝ := min (δ₁ / 2) (r_out / 2)
    have hδ_out_pos : 0 < δ_out := lt_min (half_pos hδ₁_pos) (half_pos hr_out_pos)
    have hδ_out_lt : δ_out < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
    refine ⟨δ_out, ⟨hδ_out_pos, hδ_out_lt⟩, fun s hs => ⟨?_, ?_⟩⟩
    · have hs_cc : s ∈ Icc (s₀ - δ₁) (s₀ + δ₁) :=
        ⟨by linarith only [hs.1, hδ₁_pos], by linarith only [hs.2, hδ_out_lt]⟩
      rw [← hτ_of_s_s₀]
      exact hτ_mono h_mid_cc hs_cc hs.1
    · apply hball_out
      rw [Real.dist_eq, abs_lt]
      have hle : δ_out ≤ r_out / 2 := min_le_right _ _
      exact ⟨by linarith only [hs.1, hle, hr_out_pos],
             by linarith only [hs.2, hle, hr_out_pos]⟩
  · intro τ₂ h0_τ₂ hτ₂_le γ₂ X₂ hγ₂_Ω hγ₂_hd hX₂_hd hγ₂_0 hX₂_0 τ hτ
    have h8_eq : pack44 (γ_aff τ) (X_aff τ) = pack44 (γ₂ τ) (X₂ τ) := by
      refine ode_unique_on_Icc hU8Ω_open ((contDiffOn_affGeodVec8 S).of_le (by simp))
        (t₀ := 0) ⟨le_rfl, h0_τ₂⟩
        (fun r hr => by
          have habs : |r| < τ₀ := by
            rw [abs_lt]
            exact ⟨by linarith only [hr.1, hτ₀_pos],
                   by linarith only [hr.2, hτ₂_le, hτ₁_lt_τ₀]⟩
          show unpackX44 (pack44 (γ_aff r) (X_aff r)) ∈ stationaryCylinder4 S.Ω₃
          rw [unpackX44_pack44]
          exact S.Q_sub_Ω₃ (haff_ode r (hτ₀_prop r habs).1).1)
        (fun r hr => by
          show unpackX44 (pack44 (γ₂ r) (X₂ r)) ∈ stationaryCylinder4 S.Ω₃
          rw [unpackX44_pack44]; exact hγ₂_Ω r hr)
        (fun r hr => by
          have habs : |r| < τ₀ := by
            rw [abs_lt]
            exact ⟨by linarith only [hr.1, hτ₀_pos],
                   by linarith only [hr.2, hτ₂_le, hτ₁_lt_τ₀]⟩
          obtain ⟨_, hd1, hd2⟩ := haff_ode r (hτ₀_prop r habs).1
          have hp := (hasDerivAt_pack44_iff (γ := γ_aff) (v := X_aff)
            (dγ := X_aff r)
            (dv := fun σ => -∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 S.g (γ_aff r) σ μ ν * X_aff r μ * X_aff r ν) (s := r)).mpr ⟨hd1, hd2⟩
          intro k
          simpa only [affGeodVec8, unpackX44_pack44, unpackV44_pack44] using hp k)
        (fun r hr => by
          have hp := (hasDerivAt_pack44_iff (γ := γ₂) (v := X₂)
            (dγ := X₂ r)
            (dv := fun σ => -∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 S.g (γ₂ r) σ μ ν * X₂ r μ * X₂ r ν) (s := r)).mpr
            ⟨hγ₂_hd r hr, hX₂_hd r hr⟩
          intro k
          simpa only [affGeodVec8, unpackX44_pack44, unpackV44_pack44] using hp k)
        (by rw [hγ_aff_0, hX_aff_0, hγ₂_0, hX₂_0])
        τ hτ
    have h := congr_arg unpackX44 h8_eq
    simpa only [unpackX44_pack44] using h

/-- Pullback of a Killing vector field whose flow preserves `S.g` (`pullbackSym2_4 (Φ t) S.g = S.g`)
under a local smooth chart `(Ψ_chart, Ξ_chart)` satisfies `lieDerivMetric4 Z̃ g̃ = 0`. -/
private lemma lieDerivMetric4_pullback_eq_zero_of_isometry_flow
    (S : RotatingDegenerateVacuumExterior4)
    {U_z U_p U_H : Set Vec4}
    (hUz_open : IsOpen U_z) (hUp_open : IsOpen U_p) (hUH_open : IsOpen U_H)
    (hUp_sub_Ω : U_p ⊆ stationaryCylinder4 S.Ω₃)
    {Ψ_chart Ξ_chart : Vec4 → Vec4}
    (hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_chart U_z)
    (hΞ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_chart U_p)
    (hmaps_Ψ : MapsTo Ψ_chart U_z U_p)
    (hmaps_Ξ : MapsTo Ξ_chart U_p U_z)
    (hleft : ∀ z ∈ U_z, Ξ_chart (Ψ_chart z) = z)
    (hright : ∀ p ∈ U_p, Ψ_chart (Ξ_chart p) = p)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hflow : IsPeriodicKillingFlow4 Z Φ S.g U_H)
    (hpb_Φ : ∀ t : ℝ, ∀ p ∈ U_H, pullbackSym2_4 (Φ t) S.g p = S.g p) :
    let Z_pb : VecField4 := fun z μ =>
      dirDeriv4 (fun y => Ξ_chart y μ) (Ψ_chart z) (Z (Ψ_chart z))
    let U_sub : Set Vec4 := {z ∈ U_z | Ψ_chart z ∈ U_H}
    (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z_pb z μ) U_sub) ∧
    (∀ z ∈ U_sub, Z (Ψ_chart z) = (jacobianMat4 Ψ_chart z).mulVec (Z_pb z)) ∧
    (∀ z ∈ U_sub, ∀ μ ν : Fin 4,
      lieDerivMetric4 Z_pb (pullbackSym2_4 Ψ_chart S.g) z μ ν = 0) := by
  intro Z_pb U_sub
  have hUsub_open : IsOpen U_sub := hΨ_cd.continuousOn.isOpen_inter_preimage hUz_open hUH_open
  have hZ_pb_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z_pb z μ) U_sub := by
    intro μ
    dsimp only [Z_pb, dirDeriv4]
    refine ContDiffOn.sum fun ρ _ => ?_
    have hZρ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z (Ψ_chart z) ρ) U_sub :=
      (hflow.killing.smooth ρ).comp (hΨ_cd.mono fun _ hz => hz.1) (fun _ hz => hz.2)
    have hΞ_μ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Ξ_chart y μ) U_p :=
      (coordCLM4 μ).contDiff.comp_contDiffOn hΞ_cd
    have hpΞ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => pderiv4 ρ (fun y => Ξ_chart y μ) (Ψ_chart z)) U_sub :=
      (contDiffOn_pderiv4_top ρ hUp_open hΞ_μ).comp
        (hΨ_cd.mono fun _ hz => hz.1) (fun _ hz => hmaps_Ψ hz.1)
    exact hZρ.mul hpΞ
  have hZ_push : ∀ z ∈ U_sub, Z (Ψ_chart z) = (jacobianMat4 Ψ_chart z).mulVec (Z_pb z) := by
    intro z hz
    have hp : Ψ_chart z ∈ U_p := hmaps_Ψ hz.1
    have hΨ_dz : DifferentiableAt ℝ Ψ_chart z :=
      ((hΨ_cd.contDiffAt (hUz_open.mem_nhds hz.1)).of_le (by simp)).differentiableAt one_ne_zero
    have hΞ_dp : DifferentiableAt ℝ Ξ_chart (Ψ_chart z) :=
      ((hΞ_cd.contDiffAt (hUp_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hJ_mul : ∀ a b : Fin 4,
        (∑ μ : Fin 4, jacobianMat4 Ψ_chart z a μ *
          pderiv4 b (fun y => Ξ_chart y μ) (Ψ_chart z)) = if a = b then 1 else 0 := by
      intro a b
      have hΨa_dz : DifferentiableAt ℝ (fun y => Ψ_chart y a) z :=
        ((coordCLM4 a).hasFDerivAt.comp z hΨ_dz.hasFDerivAt).differentiableAt
      have h1 : Ξ_chart (Ψ_chart z) = z := hleft z hz.1
      have hc := pderiv4_comp_vec4 (by rw [h1]; exact hΨa_dz) hΞ_dp b
      rw [h1] at hc
      have hev : (fun y => Ψ_chart (Ξ_chart y) a) =ᶠ[𝓝 (Ψ_chart z)] fun y => y a := by
        filter_upwards [hUp_open.mem_nhds hp] with y hy
        rw [hright y hy]
      rw [pderiv4_eq_of_eventuallyEq hev b, pderiv4_coord b a (Ψ_chart z)] at hc
      simpa only [jacobianMat4, Matrix.of_apply, mul_comm] using hc.symm
    ext a
    simp only [Matrix.mulVec, dotProduct, Z_pb, dirDeriv4]
    have hrw :
        (∑ μ : Fin 4, jacobianMat4 Ψ_chart z a μ *
          ∑ ρ : Fin 4, Z (Ψ_chart z) ρ * pderiv4 ρ (fun y => Ξ_chart y μ) (Ψ_chart z)) =
        ∑ ρ : Fin 4, Z (Ψ_chart z) ρ *
          (∑ μ : Fin 4, jacobianMat4 Ψ_chart z a μ *
            pderiv4 ρ (fun y => Ξ_chart y μ) (Ψ_chart z)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrw]
    simp_rw [hJ_mul a]
    simp
  refine ⟨hZ_pb_cd, hZ_push, fun z₀ hz₀ μ ν => ?_⟩
  let g_pb : Sym2Field4 := pullbackSym2_4 Ψ_chart S.g
  have hg_pb_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_pb z a b) U_z := by
    intro a b
    have hfn : (fun z => g_pb z a b) = fun z =>
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun y => Ψ_chart y α) z *
          S.g (Ψ_chart z) α β *
          pderiv4 b (fun y => Ψ_chart y β) z := by
      ext z; exact pullbackSym2_4_apply Ψ_chart S.g z a b
    rw [hfn]
    refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
    have hp_a : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 a (fun y => Ψ_chart y α)) U_z :=
      contDiffOn_pderiv4_top a hUz_open ((coordCLM4 α).contDiff.comp_contDiffOn hΨ_cd)
    have hp_b : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 b (fun y => Ψ_chart y β)) U_z :=
      contDiffOn_pderiv4_top b hUz_open ((coordCLM4 β).contDiff.comp_contDiffOn hΨ_cd)
    have hg_ab : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g (Ψ_chart z) α β) U_z :=
      (S.vacuum.smooth α β).comp hΨ_cd (fun z hz => hUp_sub_Ω (hmaps_Ψ hz))
    exact (hp_a.mul hg_ab).mul hp_b
  let χ : ℝ → Vec4 → Vec4 := fun τ z => Ξ_chart (Φ τ (Ψ_chart z))
  let Φ_eval : ℝ × Vec4 → Vec4 := fun q => Φ q.1 (Ψ_chart q.2)
  have hΦ_eval_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_eval (Set.univ ×ˢ U_sub) := by
    rw [contDiffOn_pi]; intro α
    exact (hflow.flow_smooth α).comp
      (contDiffOn_fst.prodMk ((hΨ_cd.mono fun _ hz => hz.1).comp contDiffOn_snd
        (fun _ hq => hq.2)))
      (fun _ hq => ⟨ trivial, hq.2.2⟩)
  have hp₀_inter : Φ_eval (0, z₀) ∈ U_p ∩ U_H := by
    dsimp [Φ_eval]; rw [hflow.flow_zero _ hz₀.2]
    exact ⟨hmaps_Ψ hz₀.1, hz₀.2⟩
  have hpre_open : IsOpen ((Set.univ ×ˢ U_sub) ∩ Φ_eval ⁻¹' (U_p ∩ U_H)) :=
    hΦ_eval_cd.continuousOn.isOpen_inter_preimage
      (isOpen_univ.prod hUsub_open) (hUp_open.inter hUH_open)
  obtain ⟨r_χ, hr_χ_pos, hball_χ⟩ :=
    Metric.isOpen_iff.mp hpre_open (0, z₀) ⟨⟨trivial, hz₀⟩, hp₀_inter⟩
  have hχ_mem : ∀ τ : ℝ, |τ| < r_χ → ∀ z : Vec4, dist z z₀ < r_χ →
      z ∈ U_sub ∧ Φ τ (Ψ_chart z) ∈ U_p ∩ U_H := by
    intro τ hτ z hz
    have hm : (τ, z) ∈ Metric.ball ((0 : ℝ), z₀) r_χ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hz⟩
      change dist τ 0 < r_χ
      rwa [Real.dist_eq, sub_zero]
    have h := hball_χ hm
    exact ⟨h.1.2, h.2⟩
  have hχ_cd_at : ∀ τ : ℝ, |τ| < r_χ → ∀ z : Vec4, dist z z₀ < r_χ →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => χ q.1 q.2) (τ, z) := by
    intro τ hτ z hz
    have hm : (τ, z) ∈ Metric.ball ((0 : ℝ), z₀) r_χ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by change dist τ 0 < r_χ; rwa [Real.dist_eq, sub_zero], hz⟩
    have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ_eval (τ, z) :=
      hΦ_eval_cd.contDiffAt ((isOpen_univ.prod hUsub_open).mem_nhds (hball_χ hm).1)
    have hΞ_at : ContDiffAt ℝ (⊤ : ℕ∞) Ξ_chart (Φ_eval (τ, z)) :=
      hΞ_cd.contDiffAt (hUp_open.mem_nhds (hball_χ hm).2.1)
    exact hΞ_at.comp (τ, z) hΦ_at
  have habs0_χ : |(0 : ℝ)| < r_χ := by simpa using hr_χ_pos
  have hdist0_χ : dist z₀ z₀ < r_χ := by simpa using hr_χ_pos
  have hχ_0_id : ∀ z : Vec4, dist z z₀ < r_χ → χ 0 z = z := by
    intro z hz
    have hsub : z ∈ U_sub := (hχ_mem 0 habs0_χ z hz).1
    dsimp [χ]; rw [hflow.flow_zero _ hsub.2, hleft z hsub.1]
  have hχ_z₀_0 : χ 0 z₀ = z₀ := hχ_0_id z₀ hdist0_χ
  have hχ_gen : ∀ z : Vec4, dist z z₀ < r_χ → ∀ ρ : Fin 4,
      HasDerivAt (fun τ => χ τ z ρ) (Z_pb z ρ) 0 := by
    intro z hz ρ
    have hsub : z ∈ U_sub := (hχ_mem 0 habs0_χ z hz).1
    have hΞρ_d : DifferentiableAt ℝ (fun y => Ξ_chart y ρ) (Φ 0 (Ψ_chart z)) := by
      rw [hflow.flow_zero _ hsub.2]
      exact (((coordCLM4 ρ).contDiff.comp_contDiffOn hΞ_cd).contDiffAt
        (hUp_open.mem_nhds (hmaps_Ψ hsub.1)) |>.of_le (by simp)).differentiableAt one_ne_zero
    have hfl_d : ∀ α : Fin 4,
        HasDerivAt (fun τ => Φ τ (Ψ_chart z) α) (Z (Φ 0 (Ψ_chart z)) α) 0 :=
      fun α => hflow.hasDerivAt_flow hUH_open hsub.2 0 α
    have hc := hasDerivAt_comp_vec4 hΞρ_d hfl_d
    rw [hflow.flow_zero _ hsub.2] at hc
    exact hc
  have hJ_χ_0 : ∀ α a : Fin 4, jacobianMat4 (χ 0) z₀ α a = if α = a then 1 else 0 := by
    intro α a
    unfold jacobianMat4; simp only [Matrix.of_apply]
    have hev : (fun z => χ 0 z α) =ᶠ[𝓝 z₀] fun z => z α := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_χ_pos)] with z hz
      rw [hχ_0_id z hz]
    rw [pderiv4_eq_of_eventuallyEq hev a, pderiv4_coord a α z₀]
  have hJ_χ_gen : ∀ α a : Fin 4,
      HasDerivAt (fun τ => jacobianMat4 (χ τ) z₀ α a) (pderiv4 a (fun y => Z_pb y α) z₀) 0 := by
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => χ q.1 q.2)
        (Metric.ball 0 r_χ ×ˢ Metric.ball z₀ r_χ) := by
      intro q hq
      exact (hχ_cd_at q.1 (by simpa [Metric.mem_ball, Real.dist_eq] using hq.1) q.2
        hq.2).contDiffWithinAt
    exact flow_hasDerivAt_jacobian4 (Φ := χ) Metric.isOpen_ball Metric.isOpen_ball hcd
      (Metric.mem_ball_self hr_χ_pos) (Metric.mem_ball_self hr_χ_pos)
      (fun z hz => hχ_gen z hz)
  -- `pullbackSym2_4 (χ τ) g_pb z₀ = g_pb z₀` for `|τ| < r_χ`
  have hpb_χ : ∀ τ : ℝ, |τ| < r_χ → pullbackSym2_4 (χ τ) g_pb z₀ = g_pb z₀ := by
    intro τ hτ
    have hm0 := hχ_mem τ hτ z₀ (by simpa using hr_χ_pos)
    have hχ_dz₀ : DifferentiableAt ℝ (χ τ) z₀ := by
      have h1 := (hχ_cd_at τ hτ z₀ (by simpa using hr_χ_pos)).comp z₀
        (contDiffAt_const.prodMk contDiffAt_id)
      exact (h1.of_le (by simp)).differentiableAt one_ne_zero
    have hχ_in_Uz : χ τ z₀ ∈ U_z := hmaps_Ξ hm0.2.1
    have hΨ_dχ : DifferentiableAt ℝ Ψ_chart (χ τ z₀) :=
      ((hΨ_cd.contDiffAt (hUz_open.mem_nhds hχ_in_Uz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hΨ_dz₀ : DifferentiableAt ℝ Ψ_chart z₀ :=
      ((hΨ_cd.contDiffAt (hUz_open.mem_nhds hz₀.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hΦ_dp : DifferentiableAt ℝ (Φ τ) (Ψ_chart z₀) := by
      have hΦ_cd_p : ContDiffAt ℝ (⊤ : ℕ∞) (Φ τ) (Ψ_chart z₀) := by
        rw [contDiffAt_pi]; intro α
        exact ((hflow.flow_smooth α).contDiffAt
          ((isOpen_univ.prod hUH_open).mem_nhds ⟨trivial, hz₀.2⟩)).comp (Ψ_chart z₀)
          (contDiffAt_const.prodMk contDiffAt_id)
      exact (hΦ_cd_p.of_le (by simp)).differentiableAt one_ne_zero
    have hJ_chain :
        jacobianMat4 Ψ_chart (χ τ z₀) * jacobianMat4 (χ τ) z₀ =
        jacobianMat4 (Φ τ) (Ψ_chart z₀) * jacobianMat4 Ψ_chart z₀ := by
      ext α a
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hΨα_dχ : DifferentiableAt ℝ (fun y => Ψ_chart y α) (χ τ z₀) :=
        ((coordCLM4 α).hasFDerivAt.comp (χ τ z₀) hΨ_dχ.hasFDerivAt).differentiableAt
      have hΦα_dp : DifferentiableAt ℝ (fun y => Φ τ y α) (Ψ_chart z₀) :=
        ((coordCLM4 α).hasFDerivAt.comp (Ψ_chart z₀) hΦ_dp.hasFDerivAt).differentiableAt
      have hc1 := pderiv4_comp_vec4 hΨα_dχ hχ_dz₀ a
      have hc2 := pderiv4_comp_vec4 hΦα_dp hΨ_dz₀ a
      have hev : (fun y => Ψ_chart (χ τ y) α) =ᶠ[𝓝 z₀] fun y => Φ τ (Ψ_chart y) α := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_χ_pos)] with y hy
        dsimp [χ]; rw [hright _ (hχ_mem τ hτ y hy).2.1]
      have heq_p := pderiv4_eq_of_eventuallyEq hev a
      rw [hc1, hc2] at heq_p
      simpa only [jacobianMat4, Matrix.of_apply, mul_comm] using heq_p
    have hpt_eq : Ψ_chart (χ τ z₀) = Φ τ (Ψ_chart z₀) := hright _ hm0.2.1
    calc
      pullbackSym2_4 (χ τ) g_pb z₀
          = (jacobianMat4 Ψ_chart (χ τ z₀) * jacobianMat4 (χ τ) z₀).transpose *
              S.g (Ψ_chart (χ τ z₀)) *
              (jacobianMat4 Ψ_chart (χ τ z₀) * jacobianMat4 (χ τ) z₀) := by
            dsimp only [g_pb]; unfold pullbackSym2_4
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (jacobianMat4 (Φ τ) (Ψ_chart z₀) * jacobianMat4 Ψ_chart z₀).transpose *
              S.g (Φ τ (Ψ_chart z₀)) *
              (jacobianMat4 (Φ τ) (Ψ_chart z₀) * jacobianMat4 Ψ_chart z₀) := by
            rw [hJ_chain, hpt_eq]
      _ = (jacobianMat4 Ψ_chart z₀).transpose *
              (pullbackSym2_4 (Φ τ) S.g (Ψ_chart z₀)) *
              jacobianMat4 Ψ_chart z₀ := by
            unfold pullbackSym2_4
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = g_pb z₀ := by
            rw [hpb_Φ τ (Ψ_chart z₀) hz₀.2]; rfl
  -- Differentiate `τ ↦ pullbackSym2_4 (χ τ) g_pb z₀ μ ν` at `τ = 0`
  have hg_pb_dz₀ : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y => g_pb y α β) (χ 0 z₀) := by
    rw [hχ_z₀_0]
    exact fun α β => (((hg_pb_cd α β).contDiffAt (hUz_open.mem_nhds hz₀.1)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hsum_hd := hasDerivAt_pullbackSym2_4_identity (g := g_pb) (Z := Z_pb) (Φ := χ)
    hg_pb_dz₀ hχ_z₀_0 (hχ_gen z₀ hdist0_χ) hJ_χ_0 hJ_χ_gen μ ν
  have hconst_hd : HasDerivAt (fun τ => pullbackSym2_4 (χ τ) g_pb z₀ μ ν) 0 0 := by
    have hev : (fun τ => pullbackSym2_4 (χ τ) g_pb z₀ μ ν) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => g_pb z₀ μ ν := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_χ_pos)] with τ hτ
      exact congr_fun (congr_fun (hpb_χ τ (by simpa [Real.dist_eq] using hτ)) μ) ν
    exact (hasDerivAt_const (0 : ℝ) (g_pb z₀ μ ν)).congr_of_eventuallyEq hev
  exact hsum_hd.unique hconst_hd

/-- Pointwise Euler–Lagrange diffeomorphism pullback identity: along any `C²` curve `z_c` in `U_z`,
the Euler–Lagrange derivative `(d/dτ)(∑_β g̃_{μβ}(z_c) z_c'^β) - (1/2) ∑_{α,β} ∂_μ g̃_{αβ}(z_c) z_c'^α z_c'^β`
equals `∑_{κ,ρ} J_{κμ}(z_c) g_{κρ}(Ψ(z_c)) (γ_c''^ρ + ∑_{σ,ν} Γ^ρ_{σν}(γ_c) γ_c'^σ γ_c'^ν)`. -/
private lemma euler_lagrange_pullback_at4
    (S : RotatingDegenerateVacuumExterior4)
    {U_z : Set Vec4} (hUz_open : IsOpen U_z)
    {Ψ_chart : Vec4 → Vec4} (hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_chart U_z)
    (hmaps_Ω : MapsTo Ψ_chart U_z (stationaryCylinder4 S.Ω₃))
    {z_c dz_c : ℝ → Vec4} {ddz_τ : Vec4} {τ : ℝ}
    (hz_τ : z_c τ ∈ U_z)
    (hz_hd : ∀ α : Fin 4, HasDerivAt (fun r => z_c r α) (dz_c τ α) τ)
    (hdz_hd : ∀ α : Fin 4, HasDerivAt (fun r => dz_c r α) (ddz_τ α) τ) :
    let g_pb : Sym2Field4 := pullbackSym2_4 Ψ_chart S.g
    let γ_c : ℝ → Vec4 := fun r => Ψ_chart (z_c r)
    let dγ_c : ℝ → Vec4 := fun r => (jacobianMat4 Ψ_chart (z_c r)).mulVec (dz_c r)
    let ddγ_τ : Vec4 := fun ρ =>
      (∑ α : Fin 4, jacobianMat4 Ψ_chart (z_c τ) ρ α * ddz_τ α) +
      (∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 β (pderiv4 α (fun y => Ψ_chart y ρ)) (z_c τ) * dz_c τ α * dz_c τ β)
    (∀ σ : Fin 4, HasDerivAt (fun r => γ_c r σ) (dγ_c τ σ) τ) ∧
    (∀ σ : Fin 4, HasDerivAt (fun r => dγ_c r σ) (ddγ_τ σ) τ) ∧
    (∀ μ : Fin 4,
      HasDerivAt (fun r => ∑ β : Fin 4, g_pb (z_c r) μ β * dz_c r β)
        ((1 / 2 : ℝ) *
            (∑ α : Fin 4, ∑ β : Fin 4,
              pderiv4 μ (fun y => g_pb y α β) (z_c τ) * dz_c τ α * dz_c τ β) +
          ∑ κ : Fin 4, ∑ ρ : Fin 4,
            jacobianMat4 Ψ_chart (z_c τ) κ μ * S.g (γ_c τ) κ ρ *
              (ddγ_τ ρ + ∑ σ : Fin 4, ∑ ν : Fin 4,
                christoffel4 S.g (γ_c τ) ρ σ ν * dγ_c τ σ * dγ_c τ ν)) τ) := by
  intro g_pb γ_c dγ_c ddγ_τ
  have hUΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hp_Ω : γ_c τ ∈ stationaryCylinder4 S.Ω₃ := hmaps_Ω hz_τ
  have hlor : IsLorentzianMatrix4 (S.g (γ_c τ)) := S.vacuum.lorentzian (γ_c τ) hp_Ω
  have hgs : ∀ a b : Fin 4, S.g (γ_c τ) a b = S.g (γ_c τ) b a := fun a b => by
    have := congr_fun (congr_fun hlor.symm b) a
    simpa [Matrix.transpose_apply] using this
  have hΨ_comp_cd : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Ψ_chart y σ) U_z :=
    fun σ => (coordCLM4 σ).contDiff.comp_contDiffOn hΨ_cd
  have hJ_cd : ∀ σ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => jacobianMat4 Ψ_chart y σ α) U_z :=
    fun σ α => contDiffOn_pderiv4_top α hUz_open (hΨ_comp_cd σ)
  have hdγ_hd_0 : ∀ σ : Fin 4, HasDerivAt (fun r => γ_c r σ) (dγ_c τ σ) τ := by
    intro σ
    have hd : DifferentiableAt ℝ (fun y => Ψ_chart y σ) (z_c τ) :=
      (((hΨ_comp_cd σ).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le
        (by simp)).differentiableAt one_ne_zero
    refine (hasDerivAt_comp_vec4 hd hz_hd).congr_deriv ?_
    unfold dirDeriv4
    simp only [dγ_c, Matrix.mulVec, dotProduct, jacobianMat4, Matrix.of_apply, mul_comm]
  have hJ_r_hd : ∀ σ α : Fin 4,
      HasDerivAt (fun r => jacobianMat4 Ψ_chart (z_c r) σ α)
        (∑ β : Fin 4, dz_c τ β * pderiv4 β (pderiv4 α (fun y => Ψ_chart y σ)) (z_c τ)) τ := by
    intro σ α
    have hd : DifferentiableAt ℝ (fun y => jacobianMat4 Ψ_chart y σ α) (z_c τ) :=
      (((hJ_cd σ α).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le
        (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec4 hd hz_hd
  have hddγ_hd_0 : ∀ σ : Fin 4, HasDerivAt (fun r => dγ_c r σ) (ddγ_τ σ) τ := by
    intro σ
    have hfn : (fun r => dγ_c r σ) =
        fun r => ∑ α : Fin 4, jacobianMat4 Ψ_chart (z_c r) σ α * dz_c r α := by
      ext r; simp [dγ_c, Matrix.mulVec, dotProduct]
    rw [hfn]
    refine (HasDerivAt.fun_sum fun α _ => (hJ_r_hd σ α).fun_mul (hdz_hd α)).congr_deriv ?_
    dsimp only [ddγ_τ]
    simp only [Fin.sum_univ_four]; ring
  refine ⟨hdγ_hd_0, hddγ_hd_0, fun μ => ?_⟩
  -- Rewrite `∑_β g_pb (z_c r) μ β * dz_c r β = ∑_κ ∑_ρ J_{κμ}(z_c r) * g_{κρ}(γ_c r) * dγ_c r ρ`
  have hmom_fn :
      (fun r => ∑ β : Fin 4, g_pb (z_c r) μ β * dz_c r β) =
      fun r => ∑ κ : Fin 4, ∑ ρ : Fin 4,
        jacobianMat4 Ψ_chart (z_c r) κ μ * S.g (γ_c r) κ ρ * dγ_c r ρ := by
    ext r
    simp_rw [show ∀ β, g_pb (z_c r) μ β = pullbackSym2_4 Ψ_chart S.g (z_c r) μ β from fun _ => rfl,
      pullbackSym2_4_apply]
    simp only [dγ_c, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [hmom_fn]
  have hg_r_hd : ∀ κ ρ : Fin 4,
      HasDerivAt (fun r => S.g (γ_c r) κ ρ)
        (∑ σ : Fin 4, dγ_c τ σ * pderiv4 σ (fun p => S.g p κ ρ) (γ_c τ)) τ := by
    intro κ ρ
    have hd : DifferentiableAt ℝ (fun p => S.g p κ ρ) (γ_c τ) :=
      (((S.vacuum.smooth κ ρ).contDiffAt (hUΩ_open.mem_nhds hp_Ω)).of_le
        (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec4 hd hdγ_hd_0
  have hmom_hd :
      HasDerivAt
        (fun r => ∑ κ : Fin 4, ∑ ρ : Fin 4,
          jacobianMat4 Ψ_chart (z_c r) κ μ * S.g (γ_c r) κ ρ * dγ_c r ρ)
        (∑ κ : Fin 4, ∑ ρ : Fin 4,
          (((∑ α : Fin 4, dz_c τ α * pderiv4 α (pderiv4 μ (fun y => Ψ_chart y κ)) (z_c τ)) *
              S.g (γ_c τ) κ ρ +
            jacobianMat4 Ψ_chart (z_c τ) κ μ *
              (∑ σ : Fin 4, dγ_c τ σ * pderiv4 σ (fun p => S.g p κ ρ) (γ_c τ))) *
            dγ_c τ ρ +
          (jacobianMat4 Ψ_chart (z_c τ) κ μ * S.g (γ_c τ) κ ρ) * ddγ_τ ρ)) τ :=
    HasDerivAt.fun_sum fun κ _ => HasDerivAt.fun_sum fun ρ _ =>
      (((hJ_r_hd κ μ).fun_mul (hg_r_hd κ ρ)).fun_mul (hddγ_hd_0 ρ))
  refine hmom_hd.congr_deriv ?_
  -- Expand `pderiv4 μ (fun y => g_pb y α β) (z_c τ)` using product rule + Schwarz symmetry
  have hΨ_dz : DifferentiableAt ℝ Ψ_chart (z_c τ) :=
    ((hΨ_cd.contDiffAt (hUz_open.mem_nhds hz_τ)).of_le (by simp)).differentiableAt one_ne_zero
  have hp_g_pb : ∀ α β : Fin 4,
      pderiv4 μ (fun y => g_pb y α β) (z_c τ) =
        ∑ σ : Fin 4, ∑ ν : Fin 4,
          ((pderiv4 α (pderiv4 μ (fun y => Ψ_chart y σ)) (z_c τ) * S.g (γ_c τ) σ ν +
            jacobianMat4 Ψ_chart (z_c τ) σ α *
              (∑ κ : Fin 4, jacobianMat4 Ψ_chart (z_c τ) κ μ *
                pderiv4 κ (fun p => S.g p σ ν) (γ_c τ))) *
              jacobianMat4 Ψ_chart (z_c τ) ν β +
            jacobianMat4 Ψ_chart (z_c τ) σ α * S.g (γ_c τ) σ ν *
              pderiv4 β (pderiv4 μ (fun y => Ψ_chart y ν)) (z_c τ)) := by
    intro α β
    have hfn : (fun y => g_pb y α β) =
        fun y => ∑ σ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β := by
      ext y; exact pullbackSym2_4_apply Ψ_chart S.g y α β
    rw [hfn]
    have hterm_d : ∀ σ ν : Fin 4,
        DifferentiableAt ℝ (fun y => jacobianMat4 Ψ_chart y σ α) (z_c τ) ∧
        DifferentiableAt ℝ (fun y => S.g (Ψ_chart y) σ ν) (z_c τ) ∧
        DifferentiableAt ℝ (fun y => jacobianMat4 Ψ_chart y ν β) (z_c τ) := by
      intro σ ν
      refine ⟨(((hJ_cd σ α).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le
          (by simp)).differentiableAt one_ne_zero,
        ((((S.vacuum.smooth σ ν).comp hΨ_cd hmaps_Ω).contDiffAt
          (hUz_open.mem_nhds hz_τ)).of_le (by simp)).differentiableAt one_ne_zero,
        (((hJ_cd ν β).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le
          (by simp)).differentiableAt one_ne_zero⟩
    have hsum1 :
        pderiv4 μ (fun y => ∑ σ : Fin 4, ∑ ν : Fin 4,
            jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β) (z_c τ) =
        ∑ σ : Fin 4, ∑ ν : Fin 4,
          pderiv4 μ (fun y =>
            jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β) (z_c τ) := by
      have hd_each : ∀ σ ν : Fin 4,
          HasDerivAt
            (fun s : ℝ =>
              jacobianMat4 Ψ_chart (z_c τ + s • basisVec4 μ) σ α *
              S.g (Ψ_chart (z_c τ + s • basisVec4 μ)) σ ν *
              jacobianMat4 Ψ_chart (z_c τ + s • basisVec4 μ) ν β)
            (pderiv4 μ (fun y =>
              jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β)
              (z_c τ)) 0 := by
        intro σ ν
        have hdf : DifferentiableAt ℝ
            (fun y => jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β)
            (z_c τ) :=
          (((hterm_d σ ν).1.mul (hterm_d σ ν).2.1).mul (hterm_d σ ν).2.2)
        have hat : HasFDerivAt
            (fun y => jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β)
            (fderiv ℝ (fun y =>
              jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β) (z_c τ))
            (z_c τ + (0 : ℝ) • basisVec4 μ) := by
          rw [zero_smul, add_zero]; exact hdf.hasFDerivAt
        exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (z_c τ) μ 0)
      have hd_tot : DifferentiableAt ℝ
          (fun y => ∑ σ : Fin 4, ∑ ν : Fin 4,
            jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β)
          (z_c τ) :=
        DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun ν _ =>
          (((hterm_d σ ν).1.mul (hterm_d σ ν).2.1).mul (hterm_d σ ν).2.2)
      exact pderiv4_eq_of_hasDerivAt hd_tot
        (HasDerivAt.fun_sum fun σ _ => HasDerivAt.fun_sum fun ν _ => hd_each σ ν)
    rw [hsum1]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
    obtain ⟨hd1, hd2, hd3⟩ := hterm_d σ ν
    have hmul1 := pderiv4_mul (f₁ := fun y => jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν)
      (f₂ := fun y => jacobianMat4 Ψ_chart y ν β) (hd1.mul hd2) hd3 μ
    have hmul2 := pderiv4_mul (f₁ := fun y => jacobianMat4 Ψ_chart y σ α)
      (f₂ := fun y => S.g (Ψ_chart y) σ ν) hd1 hd2 μ
    rw [hmul1, hmul2]
    have hcomm1 : pderiv4 μ (fun y => jacobianMat4 Ψ_chart y σ α) (z_c τ) =
        pderiv4 α (pderiv4 μ (fun y => Ψ_chart y σ)) (z_c τ) :=
      pderiv4_comm μ α (((hΨ_comp_cd σ).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le (by simp))
    have hcomm2 : pderiv4 μ (fun y => jacobianMat4 Ψ_chart y ν β) (z_c τ) =
        pderiv4 β (pderiv4 μ (fun y => Ψ_chart y ν)) (z_c τ) :=
      pderiv4_comm μ β (((hΨ_comp_cd ν).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le (by simp))
    have hg_dp : DifferentiableAt ℝ (fun p => S.g p σ ν) (γ_c τ) :=
      (((S.vacuum.smooth σ ν).contDiffAt (hUΩ_open.mem_nhds hp_Ω)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hchain := pderiv4_comp_vec4 hg_dp hΨ_dz μ
    rw [hcomm1, hcomm2, hchain]
    dsimp [γ_c]
    simp only [Fin.sum_univ_four]; ring
  -- Combine via metric-Christoffel identity `∑_ρ g_{κρ} Γ^ρ_{σν} = (1/2)(∂_σ g_{νκ} + ∂_ν g_{σκ} - ∂_κ g_{σν})`
  have hg_chr : ∀ κ σ ν : Fin 4,
      (∑ ρ : Fin 4, S.g (γ_c τ) κ ρ * christoffel4 S.g (γ_c τ) ρ σ ν) =
        (1 / 2 : ℝ) * (pderiv4 σ (fun p => S.g p κ ν) (γ_c τ) +
                       pderiv4 ν (fun p => S.g p κ σ) (γ_c τ) -
                       pderiv4 κ (fun p => S.g p σ ν) (γ_c τ)) := by
    intro κ σ ν
    have hu_g : IsUnit (S.g (γ_c τ)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt hlor.det_neg)
    have hmul_inv : ∀ l : Fin 4,
        (∑ ρ : Fin 4, S.g (γ_c τ) κ ρ * (S.g (γ_c τ))⁻¹ ρ l) = if κ = l then 1 else 0 := by
      intro l
      have h := congr_fun (congr_fun (Matrix.mul_nonsing_inv (S.g (γ_c τ)) hu_g) κ) l
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hdg_sym : ∀ u a b : Fin 4,
        pderiv4 u (fun p => S.g p a b) (γ_c τ) = pderiv4 u (fun p => S.g p b a) (γ_c τ) := by
      intro u a b
      have hev : (fun p => S.g p a b) =ᶠ[𝓝 (γ_c τ)] fun p => S.g p b a := by
        filter_upwards [hUΩ_open.mem_nhds hp_Ω] with p hp
        have := congr_fun (congr_fun (S.vacuum.lorentzian p hp).symm b) a
        simpa [Matrix.transpose_apply] using this
      exact pderiv4_eq_of_eventuallyEq hev u
    unfold christoffel4
    have hrw :
        (∑ ρ : Fin 4, S.g (γ_c τ) κ ρ *
          ((1 / 2 : ℝ) * ∑ l : Fin 4, (S.g (γ_c τ))⁻¹ ρ l *
            (pderiv4 σ (fun p => S.g p ν l) (γ_c τ) +
             pderiv4 ν (fun p => S.g p σ l) (γ_c τ) -
             pderiv4 l (fun p => S.g p σ ν) (γ_c τ)))) =
        (1 / 2 : ℝ) * ∑ l : Fin 4,
          (∑ ρ : Fin 4, S.g (γ_c τ) κ ρ * (S.g (γ_c τ))⁻¹ ρ l) *
            (pderiv4 σ (fun p => S.g p ν l) (γ_c τ) +
             pderiv4 ν (fun p => S.g p σ l) (γ_c τ) -
             pderiv4 l (fun p => S.g p σ ν) (γ_c τ)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrw]
    simp_rw [hmul_inv]
    simp only [Fin.sum_univ_four, Fin.isValue]
    fin_cases κ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        zero_mul, one_mul, add_zero, zero_add] <;>
      rw [hdg_sym σ, hdg_sym ν]
  simp_rw [hp_g_pb]
  have hchr_expand : ∀ κ : Fin 4,
      (∑ ρ : Fin 4, jacobianMat4 Ψ_chart (z_c τ) κ μ * S.g (γ_c τ) κ ρ *
        (ddγ_τ ρ + ∑ σ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (γ_c τ) ρ σ ν * dγ_c τ σ * dγ_c τ ν)) =
      (∑ ρ : Fin 4, jacobianMat4 Ψ_chart (z_c τ) κ μ * S.g (γ_c τ) κ ρ * ddγ_τ ρ) +
      jacobianMat4 Ψ_chart (z_c τ) κ μ *
        ∑ σ : Fin 4, ∑ ν : Fin 4,
          (∑ ρ : Fin 4, S.g (γ_c τ) κ ρ * christoffel4 S.g (γ_c τ) ρ σ ν) *
            dγ_c τ σ * dγ_c τ ν := by
    intro κ; simp only [Fin.sum_univ_four]; ring
  simp_rw [hchr_expand, hg_chr]
  simp only [dγ_c, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp_rw [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2]
  ring

/-- `2D` base coordinate square `{x : Vec2 | |x 0| < δ_x ∧ |x 1| < δ_x}` of a flat-fiber chart. -/
private def flatBox2 (δ_x : ℝ) : Set Vec2 :=
  {x : Vec2 | |x 0| < δ_x ∧ |x 1| < δ_x}

/-- Embedding of horizontal indices `Fin 2 → Fin 4` (`0 ↦ 0`, `1 ↦ 1`). -/
private def horizIdx4 (i : Fin 2) : Fin 4 :=
  ⟨i.1, by omega⟩

@[simp] private lemma horizIdx4_zero : horizIdx4 0 = 0 := rfl
@[simp] private lemma horizIdx4_one : horizIdx4 1 = 1 := rfl

private def flatOmegaTheta4 (g_pb : Sym2Field4) (z : Vec4) (i : Fin 2) : ℝ :=
  g_pb z 3 (horizIdx4 i)

private def flatOmegaPhi4 (g_pb : Sym2Field4) (z : Vec4) (i : Fin 2) : ℝ :=
  g_pb z 2 (horizIdx4 i) - z 0 * g_pb z 3 (horizIdx4 i)

private def flatHorizVec4 (g_pb : Sym2Field4) (z : Vec4) (i : Fin 2) : Vec4 :=
  basisVec4 (horizIdx4 i) -
    (flatOmegaTheta4 g_pb z i) • basisVec4 2 -
    (flatOmegaPhi4 g_pb z i) • basisVec4 3

private def flatSigmaMat2 (g_pb : Sym2Field4) (z : Vec4) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    g_pb z (horizIdx4 i) (horizIdx4 j) -
      z 0 * flatOmegaTheta4 g_pb z i * flatOmegaTheta4 g_pb z j -
      flatOmegaTheta4 g_pb z i * flatOmegaPhi4 g_pb z j -
      flatOmegaPhi4 g_pb z i * flatOmegaTheta4 g_pb z j

/-- Algebraic horizontal/vertical block decomposition of any symmetric `4 × 4` matrix field `g_pb`
satisfying `g_pb z 2 2 = z 0`, `g_pb z 2 3 = g_pb z 3 2 = 1`, `g_pb z 3 3 = 0`:
`(flatSigmaMat2 g_pb z)` is symmetric with `(flatSigmaMat2 g_pb z).det = -(g_pb z).det`, and
`quadForm4 (g_pb z) w` splits into `flatSigmaMat2` plus the null-normalized `2D` fiber quadratic
form. -/
private lemma flat_fiber_algebraic_decomp4
    {g_pb : Sym2Field4} {z : Vec4}
    (hsym : (g_pb z).IsSymm)
    (h22 : g_pb z 2 2 = z 0) (h23 : g_pb z 2 3 = 1)
    (h32 : g_pb z 3 2 = 1) (h33 : g_pb z 3 3 = 0) :
    (flatSigmaMat2 g_pb z).IsSymm ∧
    (flatSigmaMat2 g_pb z).det = -(g_pb z).det ∧
    (∀ w : Vec4,
      quadForm4 (g_pb z) w =
        (∑ i : Fin 2, ∑ j : Fin 2,
          flatSigmaMat2 g_pb z i j * w (horizIdx4 i) * w (horizIdx4 j)) +
        z 0 * (flatOmegaTheta4 g_pb z 0 * w 0 + flatOmegaTheta4 g_pb z 1 * w 1 + w 2) ^ 2 +
        2 * (flatOmegaTheta4 g_pb z 0 * w 0 + flatOmegaTheta4 g_pb z 1 * w 1 + w 2) *
            (flatOmegaPhi4 g_pb z 0 * w 0 + flatOmegaPhi4 g_pb z 1 * w 1 + w 3)) ∧
    (∀ i : Fin 2, ∀ w : Vec4,
      (∑ β : Fin 4, g_pb z (horizIdx4 i) β * w β) =
        (∑ j : Fin 2, flatSigmaMat2 g_pb z i j * w (horizIdx4 j)) +
        flatOmegaTheta4 g_pb z i * (∑ β : Fin 4, g_pb z 2 β * w β) +
        flatOmegaPhi4 g_pb z i * (∑ β : Fin 4, g_pb z 3 β * w β)) := by
  have hgs : ∀ a b : Fin 4, g_pb z a b = g_pb z b a := fun a b => by
    have := congr_fun (congr_fun hsym b) a
    simpa [Matrix.transpose_apply] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, flatSigmaMat2, Matrix.of_apply]
    rw [hgs (horizIdx4 j) (horizIdx4 i)]; ring
  · let colL : Fin 4 → Vec4 :=
      ![flatHorizVec4 g_pb z 0, flatHorizVec4 g_pb z 1, basisVec4 2, basisVec4 3]
    let L : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ a => colL a μ
    have hL_det : L.det = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      have h00 : L 0 0 = 1 := by simp [L, colL, flatHorizVec4, basisVec4_apply]
      have h01 : L 0 1 = 0 := by simp [L, colL, flatHorizVec4, basisVec4_apply]
      have h02 : L 0 2 = 0 := by simp [L, colL, basisVec4_apply]
      have h03 : L 0 3 = 0 := by simp [L, colL, basisVec4_apply]
      rw [h00, h01, h02, h03]
      simp [L, colL, flatHorizVec4, basisVec4_apply, Matrix.det_fin_three,
        Matrix.submatrix_apply, Fin.succAbove]
    let B : Matrix (Fin 4) (Fin 4) ℝ := L.transpose * g_pb z * L
    have hB_eq :
        B = !![flatSigmaMat2 g_pb z 0 0, flatSigmaMat2 g_pb z 0 1, 0, 0;
               flatSigmaMat2 g_pb z 1 0, flatSigmaMat2 g_pb z 1 1, 0, 0;
               0, 0, z 0, 1;
               0, 0, 1, 0] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        (simp [B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, L, colL,
           flatHorizVec4, flatSigmaMat2, flatOmegaTheta4, flatOmegaPhi4,
           basisVec4_apply, h22, h23, h32, h33,
           hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 0 1]
         try ring)
    have hB_det1 : B.det = (g_pb z).det := by
      dsimp [B]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det]
      ring
    have hB_det2 : B.det = -(flatSigmaMat2 g_pb z).det := by
      rw [hB_eq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Fin.isValue,
        Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succAbove,
        Matrix.det_fin_two]
      norm_num
      ring
    linarith only [hB_det1, hB_det2]
  · intro w
    unfold quadForm4 bilinForm4 flatSigmaMat2 flatOmegaTheta4 flatOmegaPhi4
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      horizIdx4_zero, horizIdx4_one]
    rw [h22, h23, h32, h33, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 0 1]
    ring
  · intro i w
    fin_cases i
    · unfold flatSigmaMat2 flatOmegaTheta4 flatOmegaPhi4
      simp only [Fin.zero_eta, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, horizIdx4_zero, horizIdx4_one]
      rw [h22, h23, h32, h33, hgs 0 2, hgs 0 3]
      ring
    · unfold flatSigmaMat2 flatOmegaTheta4 flatOmegaPhi4
      simp only [Fin.mk_one, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, horizIdx4_zero, horizIdx4_one]
      rw [h22, h23, h32, h33, hgs 1 2, hgs 1 3, hgs 1 0]
      ring

/-- Diffeomorphism pullback of `papapetrouFourForm4 T Z X g (Ψ_chart z) = 0`: if `T`, `Z`, `X`
push forward from `T_pb`, `Z_pb`, `X_pb` via `jacobianMat4 Ψ_chart` on an open subset `U_sub ⊆ U_z`
mapping into `U_X` (where `g` is smooth Lorentzian and `X` is a smooth Killing vector field), then
the pulled-back coordinate 4-form `T_pb♭ ∧ Z_pb♭ ∧ d(X_pb♭)` vanishes at `z`. -/
private lemma papapetrouFourForm4_pullback_zero
    {g g_pb : Sym2Field4} {U_z U_sub U_X : Set Vec4}
    (hUz_open : IsOpen U_z) (hUsub_open : IsOpen U_sub) (hUsub_sub : U_sub ⊆ U_z)
    (hg_UX : IsSmoothLorentzianMetric4 g U_X)
    {Ψ_chart : Vec4 → Vec4} (hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_chart U_z)
    (hg_pb : g_pb = pullbackSym2_4 Ψ_chart g)
    (hmaps_sub : MapsTo Ψ_chart U_sub U_X)
    {T Z X T_pb Z_pb X_pb : VecField4}
    (hX_kill : IsKillingField4 X g U_X)
    (hT_push : ∀ y ∈ U_sub, T (Ψ_chart y) = (jacobianMat4 Ψ_chart y).mulVec (T_pb y))
    (hZ_push : ∀ y ∈ U_sub, Z (Ψ_chart y) = (jacobianMat4 Ψ_chart y).mulVec (Z_pb y))
    (hX_push : ∀ y ∈ U_sub, X (Ψ_chart y) = (jacobianMat4 Ψ_chart y).mulVec (X_pb y))
    {z : Vec4} (hz : z ∈ U_sub)
    (hpap0 : papapetrouFourForm4 T Z X g (Ψ_chart z) = 0) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a b c d *
        covectorLower4 g_pb T_pb z a *
        covectorLower4 g_pb Z_pb z b *
        (pderiv4 c (fun y => covectorLower4 g_pb X_pb y d) z -
         pderiv4 d (fun y => covectorLower4 g_pb X_pb y c) z)) = 0 := by
  have hz_Uz : z ∈ U_z := hUsub_sub hz
  let p : Vec4 := Ψ_chart z
  have hp_UX : p ∈ U_X := hmaps_sub hz
  let J_fn : Fin 4 → Fin 4 → ℝ := fun α a => jacobianMat4 Ψ_chart z α a
  have hlow_pb : ∀ (V V_pb : VecField4),
      (∀ y ∈ U_sub, V (Ψ_chart y) = (jacobianMat4 Ψ_chart y).mulVec (V_pb y)) →
      ∀ y ∈ U_sub, ∀ a : Fin 4,
        covectorLower4 g_pb V_pb y a =
          ∑ α : Fin 4, pderiv4 a (fun w => Ψ_chart w α) y * covectorLower4 g V (Ψ_chart y) α := by
    intro V V_pb hpush y hy a
    unfold covectorLower4
    simp_rw [hg_pb, pullbackSym2_4_apply, hpush y hy]
    unfold jacobianMat4
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four]
    ring
  have hT_low_z : ∀ a : Fin 4,
      covectorLower4 g_pb T_pb z a = ∑ α : Fin 4, J_fn α a * covectorLower4 g T p α :=
    fun a => hlow_pb T T_pb hT_push z hz a
  have hZ_low_z : ∀ b : Fin 4,
      covectorLower4 g_pb Z_pb z b = ∑ β : Fin 4, J_fn β b * covectorLower4 g Z p β :=
    fun b => hlow_pb Z Z_pb hZ_push z hz b
  have hX_low_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => covectorLower4 g X w α) U_X :=
    fun α => ContDiffOn.sum fun ρ _ => (hg_UX.smooth α ρ).mul (hX_kill.smooth ρ)
  have hX_low_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun w => covectorLower4 g X w α) p :=
    fun α => (((hX_low_cd α).contDiffAt (hg_UX.open_domain.mem_nhds hp_UX)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hΨ_d : DifferentiableAt ℝ Ψ_chart z :=
    ((hΨ_cd.contDiffAt (hUz_open.mem_nhds hz_Uz)).of_le (by simp)).differentiableAt one_ne_zero
  have hpΨ_d : ∀ d α : Fin 4, DifferentiableAt ℝ (pderiv4 d (fun w => Ψ_chart w α)) z :=
    fun d α =>
      (((contDiffOn_pderiv4_top d hUz_open ((coordCLM4 α).contDiff.comp_contDiffOn hΨ_cd)).contDiffAt
        (hUz_open.mem_nhds hz_Uz)).of_le (by simp)).differentiableAt one_ne_zero
  have hXcomp_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => covectorLower4 g X (Ψ_chart y) α) z :=
    fun α => (hX_low_d α).comp z hΨ_d
  have hcurl_pb : ∀ c d : Fin 4,
      pderiv4 c (fun y => covectorLower4 g_pb X_pb y d) z -
      pderiv4 d (fun y => covectorLower4 g_pb X_pb y c) z =
        2 * ∑ γ : Fin 4, ∑ δ : Fin 4,
          J_fn γ c * J_fn δ d * covDerivCovec4 g X p γ δ := by
    intro c d
    have hev_d : (fun y => covectorLower4 g_pb X_pb y d) =ᶠ[𝓝 z]
        fun y => ∑ α : Fin 4,
          pderiv4 d (fun w => Ψ_chart w α) y * covectorLower4 g X (Ψ_chart y) α := by
      filter_upwards [hUsub_open.mem_nhds hz] with y hy
      exact hlow_pb X X_pb hX_push y hy d
    have hev_c : (fun y => covectorLower4 g_pb X_pb y c) =ᶠ[𝓝 z]
        fun y => ∑ α : Fin 4,
          pderiv4 c (fun w => Ψ_chart w α) y * covectorLower4 g X (Ψ_chart y) α := by
      filter_upwards [hUsub_open.mem_nhds hz] with y hy
      exact hlow_pb X X_pb hX_push y hy c
    rw [pderiv4_eq_of_eventuallyEq hev_d c, pderiv4_eq_of_eventuallyEq hev_c d,
        pderiv4_sum univ (fun α _ => (hpΨ_d d α).fun_mul (hXcomp_d α)) c,
        pderiv4_sum univ (fun α _ => (hpΨ_d c α).fun_mul (hXcomp_d α)) d]
    have hstep1 : ∀ m n : Fin 4,
        (∑ α : Fin 4,
          pderiv4 m (fun y => pderiv4 n (fun w => Ψ_chart w α) y *
            covectorLower4 g X (Ψ_chart y) α) z) =
        (∑ α : Fin 4,
          pderiv4 m (pderiv4 n (fun w => Ψ_chart w α)) z * covectorLower4 g X p α) +
        (∑ α : Fin 4, ∑ γ : Fin 4,
          J_fn α n * J_fn γ m * pderiv4 γ (fun w => covectorLower4 g X w α) p) := by
      intro m n
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [pderiv4_mul (hpΨ_d n α) (hXcomp_d α) m,
          pderiv4_comp_vec4 (hX_low_d α) hΨ_d m]
      dsimp [J_fn, p, jacobianMat4]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun γ _ => by ring
    rw [hstep1 c d, hstep1 d c]
    have hcomm_sum :
        (∑ α : Fin 4,
          pderiv4 c (pderiv4 d (fun w => Ψ_chart w α)) z * covectorLower4 g X p α) =
        (∑ α : Fin 4,
          pderiv4 d (pderiv4 c (fun w => Ψ_chart w α)) z * covectorLower4 g X p α) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      have hΨα_cd2 : ContDiffAt ℝ 2 (fun w => Ψ_chart w α) z :=
        (((coordCLM4 α).contDiff.comp_contDiffOn hΨ_cd).contDiffAt
          (hUz_open.mem_nhds hz_Uz)).of_le (by simp)
      rw [pderiv4_comm c d hΨα_cd2]
    rw [hcomm_sum]
    have hswap :
        (∑ α : Fin 4, ∑ γ : Fin 4,
          J_fn α d * J_fn γ c * pderiv4 γ (fun w => covectorLower4 g X w α) p) =
        (∑ γ : Fin 4, ∑ δ : Fin 4,
          J_fn γ c * J_fn δ d * pderiv4 γ (fun w => covectorLower4 g X w δ) p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
    have hswap2 :
        (∑ α : Fin 4, ∑ γ : Fin 4,
          J_fn α c * J_fn γ d * pderiv4 γ (fun w => covectorLower4 g X w α) p) =
        (∑ γ : Fin 4, ∑ δ : Fin 4,
          J_fn γ c * J_fn δ d * pderiv4 δ (fun w => covectorLower4 g X w γ) p) := by
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
    rw [hswap, hswap2]
    have hdiff_sum :
        ((∑ α : Fin 4,
            pderiv4 d (pderiv4 c (fun w => Ψ_chart w α)) z * covectorLower4 g X p α) +
          ∑ γ : Fin 4, ∑ δ : Fin 4,
            J_fn γ c * J_fn δ d * pderiv4 γ (fun w => covectorLower4 g X w δ) p) -
        ((∑ α : Fin 4,
            pderiv4 d (pderiv4 c (fun w => Ψ_chart w α)) z * covectorLower4 g X p α) +
          ∑ γ : Fin 4, ∑ δ : Fin 4,
            J_fn γ c * J_fn δ d * pderiv4 δ (fun w => covectorLower4 g X w γ) p) =
        ∑ γ : Fin 4, ∑ δ : Fin 4,
          J_fn γ c * J_fn δ d *
            (pderiv4 γ (fun w => covectorLower4 g X w δ) p -
             pderiv4 δ (fun w => covectorLower4 g X w γ) p) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun δ _ => by ring
    rw [hdiff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [covDerivCovec4_killing_eq_half_curl hg_UX hX_kill hp_UX γ δ]
    ring
  simp_rw [hT_low_z, hZ_low_z, hcurl_pb]
  -- Factor `a ↔ α`, `b ↔ β`, `(c, d) ↔ (γ, δ)` and apply `sum_leviCivita4_mul_four_eq_det`
  have hcomm4 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, F a b c d α β γ δ) =
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d α β γ δ) := by
    intro F
    have h1 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ x : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, G x α β γ δ) =
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ x : Fin 4, G x α β γ δ) := by
      intro G
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => h1 _,
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 _,
        Finset.sum_congr rfl fun a _ => h1 _,
        h1 _]
  have hfactor :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        leviCivita4 a b c d * (∑ α : Fin 4, J_fn α a * covectorLower4 g T p α) *
          (∑ β : Fin 4, J_fn β b * covectorLower4 g Z p β) *
          (2 * ∑ γ : Fin 4, ∑ δ : Fin 4, J_fn γ c * J_fn δ d * covDerivCovec4 g X p γ δ)) =
      2 * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        covectorLower4 g T p α * covectorLower4 g Z p β * covDerivCovec4 g X p γ δ *
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            J_fn α a * J_fn β b * J_fn γ c * J_fn δ d * leviCivita4 a b c d) := by
    have h1 : ∀ a b c d : Fin 4,
        leviCivita4 a b c d * (∑ α : Fin 4, J_fn α a * covectorLower4 g T p α) *
          (∑ β : Fin 4, J_fn β b * covectorLower4 g Z p β) *
          (2 * ∑ γ : Fin 4, ∑ δ : Fin 4, J_fn γ c * J_fn δ d * covDerivCovec4 g X p γ δ) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          2 * (covectorLower4 g T p α * covectorLower4 g Z p β * covDerivCovec4 g X p γ δ *
            (J_fn α a * J_fn β b * J_fn γ c * J_fn δ d * leviCivita4 a b c d)) := by
      intro a b c d
      rw [Finset.mul_sum (a := leviCivita4 a b c d), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum (a := leviCivita4 a b c d * (J_fn α a * covectorLower4 g T p α)),
          Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum (a := (2 : ℝ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum (a := (2 : ℝ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ => by ring
    have h2 :
        2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          covectorLower4 g T p α * covectorLower4 g Z p β * covDerivCovec4 g X p γ δ *
            (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              J_fn α a * J_fn β b * J_fn γ c * J_fn δ d * leviCivita4 a b c d)) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            2 * (covectorLower4 g T p α * covectorLower4 g Z p β * covDerivCovec4 g X p γ δ *
              (J_fn α a * J_fn β b * J_fn γ c * J_fn δ d * leviCivita4 a b c d)) := by
      simp_rw [Finset.mul_sum]
    simp_rw [h1]
    rw [h2, hcomm4]
  rw [hfactor]
  have hdet_J : ∀ α β γ δ : Fin 4,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        J_fn α a * J_fn β b * J_fn γ c * J_fn δ d * leviCivita4 a b c d) =
      leviCivita4 α β γ δ * (jacobianMat4 Ψ_chart z).det :=
    fun α β γ δ => sum_leviCivita4_mul_four_eq_det (jacobianMat4 Ψ_chart z) α β γ δ
  simp_rw [hdet_J]
  have hdet_out :
      2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        covectorLower4 g T p α * covectorLower4 g Z p β * covDerivCovec4 g X p γ δ *
          (leviCivita4 α β γ δ * (jacobianMat4 Ψ_chart z).det)) =
      2 * (jacobianMat4 Ψ_chart z).det * papapetrouFourForm4 T Z X g p := by
    unfold papapetrouFourForm4
    simp_rw [mul_assoc]
    rw [sum_perm_fin4_eq_sum_leviCivita4
      (fun α β γ δ => covectorLower4 g T p α *
        (covectorLower4 g Z p β * covDerivCovec4 g X p γ δ))]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
  rw [hdet_out, hpap0, mul_zero]

/-- Explicit 6-term expansion of the 4D Levi-Civita contraction against a skew-symmetric 2-form. -/
private lemma sum_leviCivita4_wedge_curl4
    (T_l Z_l : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a b c d * T_l a * Z_l b * (F c d - F d c)) =
    2 * ((T_l 0 * Z_l 1 - T_l 1 * Z_l 0) * (F 2 3 - F 3 2) -
         (T_l 0 * Z_l 2 - T_l 2 * Z_l 0) * (F 1 3 - F 3 1) +
         (T_l 0 * Z_l 3 - T_l 3 * Z_l 0) * (F 1 2 - F 2 1) +
         (T_l 1 * Z_l 2 - T_l 2 * Z_l 1) * (F 0 3 - F 3 0) -
         (T_l 1 * Z_l 3 - T_l 3 * Z_l 1) * (F 0 2 - F 2 0) +
         (T_l 2 * Z_l 3 - T_l 3 * Z_l 2) * (F 0 1 - F 1 0)) := by
  have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
  let S2 : Fin 4 → Fin 4 → ℝ := fun a b =>
    ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 a b c d * (F c d - F d c)
  have hpull : ∀ a b : Fin 4,
      (∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 a b c d * T_l a * Z_l b * (F c d - F d c)) =
      T_l a * Z_l b * S2 a b := by
    intro a b
    dsimp [S2]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hpull]
  have hdiag : ∀ a : Fin 4, S2 a a = 0 := by
    intro a
    dsimp [S2]
    have h0 : ∀ c d : Fin 4, leviCivita4 a a c d = 0 := fun _ _ => by unfold leviCivita4; ring
    simp [h0]
  have hswap : ∀ a b : Fin 4, S2 b a = -S2 a b := by
    intro a b
    dsimp [S2]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => by rw [leviCivita4_swap12]; ring
  have h01 : S2 0 1 = 2 * (F 2 3 - F 3 2) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  have h02 : S2 0 2 = -2 * (F 1 3 - F 3 1) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  have h03 : S2 0 3 = 2 * (F 1 2 - F 2 1) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  have h12 : S2 1 2 = 2 * (F 0 3 - F 3 0) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  have h13 : S2 1 3 = -2 * (F 0 2 - F 2 0) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  have h23 : S2 2 3 = 2 * (F 0 1 - F 1 0) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  simp only [Fin.sum_univ_four, hdiag,
    hswap 0 1, hswap 0 2, hswap 0 3, hswap 1 2, hswap 1 3, hswap 2 3,
    h01, h02, h03, h12, h13, h23]
  ring

/-- Pure `4 × 4` exterior-algebra identity extracting `Ω^ϕ_{01} = 0` from the pulled-back
Papapetrou–Carter circularity equations `T♭ ∧ Z♭ ∧ dT♭ = 0` and `T♭ ∧ Z♭ ∧ dZ♭ = 0` in a
flat-fiber chart. -/
private lemma flat_fiber_circularity_wedge_algebra4
    (T_l Z_l : Fin 4 → ℝ) (dT dZ : Fin 4 → Fin 4 → ℝ)
    (x0 a b ωθ0 ωθ1 ωϕ0 ωϕ1 : ℝ)
    (dωθ0 dωθ1 dωϕ0 dωϕ1 db da : Fin 4 → ℝ)
    (hT : T_l 0 = ωϕ0 + x0 * ωθ0 ∧ T_l 1 = ωϕ1 + x0 * ωθ1 ∧ T_l 2 = x0 ∧ T_l 3 = 1)
    (hZ : Z_l 0 = (ωϕ0 + x0 * ωθ0) * b + ωθ0 * a ∧
          Z_l 1 = (ωϕ1 + x0 * ωθ1) * b + ωθ1 * a ∧
          Z_l 2 = x0 * b + a ∧ Z_l 3 = b)
    (hdT : ∀ c : Fin 4,
      dT c 0 = dωϕ0 c + (if (0 : Fin 4) = c then 1 else 0) * ωθ0 + x0 * dωθ0 c ∧
      dT c 1 = dωϕ1 c + (if (0 : Fin 4) = c then 1 else 0) * ωθ1 + x0 * dωθ1 c ∧
      dT c 2 = (if (0 : Fin 4) = c then 1 else 0) ∧
      dT c 3 = 0)
    (hdZ : ∀ c : Fin 4,
      dZ c 0 = (dωϕ0 c + (if (0 : Fin 4) = c then 1 else 0) * ωθ0 + x0 * dωθ0 c) * b +
               (ωϕ0 + x0 * ωθ0) * db c + dωθ0 c * a + ωθ0 * da c ∧
      dZ c 1 = (dωϕ1 c + (if (0 : Fin 4) = c then 1 else 0) * ωθ1 + x0 * dωθ1 c) * b +
               (ωϕ1 + x0 * ωθ1) * db c + dωθ1 c * a + ωθ1 * da c ∧
      dZ c 2 = (if (0 : Fin 4) = c then 1 else 0) * b + x0 * db c + da c ∧
      dZ c 3 = db c)
    (hd2 : dωθ0 2 = 0 ∧ dωθ1 2 = 0 ∧ dωϕ0 2 = 0 ∧ dωϕ1 2 = 0 ∧
           db 2 = 0 ∧ da 2 = 0 ∧ db 3 = 0 ∧ da 3 = 0)
    (hcT : (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a' b' c d * T_l a' * Z_l b' * (dT c d - dT d c)) = 0)
    (hcZ : (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a' b' c d * T_l a' * Z_l b' * (dZ c d - dZ d c)) = 0) :
    a ^ 2 * (dωϕ1 0 - dωϕ0 1 - ωϕ0 * dωϕ1 3 + ωϕ1 * dωϕ0 3) = 0 := by
  rw [sum_leviCivita4_wedge_curl4] at hcT hcZ
  simp only [hT.1, hT.2.1, hT.2.2.1, hT.2.2.2,
    hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2,
    (hdT 0).2.1, (hdT 0).2.2.1, (hdT 0).2.2.2,
    (hdT 1).1, (hdT 1).2.2.1, (hdT 1).2.2.2,
    (hdT 2).1, (hdT 2).2.1, (hdT 2).2.2.2,
    (hdT 3).1, (hdT 3).2.1, (hdT 3).2.2.1,
    (hdZ 0).2.1, (hdZ 0).2.2.1, (hdZ 0).2.2.2,
    (hdZ 1).1, (hdZ 1).2.2.1, (hdZ 1).2.2.2,
    (hdZ 2).1, (hdZ 2).2.1, (hdZ 2).2.2.2,
    (hdZ 3).1, (hdZ 3).2.1, (hdZ 3).2.2.1,
    hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2.1,
    hd2.2.2.2.2.1, hd2.2.2.2.2.2.1, hd2.2.2.2.2.2.2.1, hd2.2.2.2.2.2.2.2,
    Fin.isValue, Fin.reduceEq, ↓reduceIte] at hcT hcZ
  linear_combination (-1 / 2 : ℝ) * (a + x0 * b) * hcT + (1 / 2 : ℝ) * x0 * hcZ

/-- Pointwise evaluation of `Ω^ϕ_{01} = 0` in a flat-fiber chart from the pulled-back
Papapetrou–Carter circularity 4-forms, factored out with opaque coefficient functions so
partial-derivative rewrites remain small. -/
private lemma flat_fiber_circularity_curv_pt4
    {g_pb : Sym2Field4} {T_pb Z_pb : VecField4}
    {U_z U_sub : Set Vec4} (hUz_open : IsOpen U_z) (hUsub_open : IsOpen U_sub)
    {ωθ0 ωθ1 ωϕ0 ωϕ1 b_fn a_fn : Vec4 → ℝ} {α0 α1 : ℝ}
    {z : Vec4} (hz_Uz : z ∈ U_z) (hz_sub : z ∈ U_sub)
    (hT_low_eq : ∀ y ∈ U_z,
      covectorLower4 g_pb T_pb y 0 = ωϕ0 y + y 0 * ωθ0 y ∧
      covectorLower4 g_pb T_pb y 1 = ωϕ1 y + y 0 * ωθ1 y ∧
      covectorLower4 g_pb T_pb y 2 = y 0 ∧
      covectorLower4 g_pb T_pb y 3 = 1)
    (hZ_low_eq : ∀ y ∈ U_sub,
      covectorLower4 g_pb Z_pb y 0 = (ωϕ0 y + y 0 * ωθ0 y) * b_fn y + ωθ0 y * a_fn y ∧
      covectorLower4 g_pb Z_pb y 1 = (ωϕ1 y + y 0 * ωθ1 y) * b_fn y + ωθ1 y * a_fn y ∧
      covectorLower4 g_pb Z_pb y 2 = y 0 * b_fn y + a_fn y ∧
      covectorLower4 g_pb Z_pb y 3 = b_fn y)
    (hd_θ0 : DifferentiableAt ℝ ωθ0 z) (hd_θ1 : DifferentiableAt ℝ ωθ1 z)
    (hd_ϕ0 : DifferentiableAt ℝ ωϕ0 z) (hd_ϕ1 : DifferentiableAt ℝ ωϕ1 z)
    (hd_b : DifferentiableAt ℝ b_fn z) (hd_a : DifferentiableAt ℝ a_fn z)
    (hp2 : pderiv4 2 ωθ0 z = 0 ∧ pderiv4 2 ωθ1 z = 0 ∧
           pderiv4 2 ωϕ0 z = 0 ∧ pderiv4 2 ωϕ1 z = 0 ∧
           pderiv4 2 b_fn z = 0 ∧ pderiv4 2 a_fn z = 0 ∧
           pderiv4 3 b_fn z = 0 ∧ pderiv4 3 a_fn z = 0)
    (hcT : (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a' b' c d * covectorLower4 g_pb T_pb z a' * covectorLower4 g_pb Z_pb z b' *
        (pderiv4 c (fun y => covectorLower4 g_pb T_pb y d) z -
         pderiv4 d (fun y => covectorLower4 g_pb T_pb y c) z)) = 0)
    (hcZ : (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a' b' c d * covectorLower4 g_pb T_pb z a' * covectorLower4 g_pb Z_pb z b' *
        (pderiv4 c (fun y => covectorLower4 g_pb Z_pb y d) z -
         pderiv4 d (fun y => covectorLower4 g_pb Z_pb y c) z)) = 0)
    (ha_ne : a_fn z ≠ 0)
    (hp3_0 : pderiv4 3 ωϕ0 z = -α0) (hp3_1 : pderiv4 3 ωϕ1 z = -α1) :
    (pderiv4 0 ωϕ1 z + ωϕ0 z * α1) - (pderiv4 1 ωϕ0 z + ωϕ1 z * α0) = 0 := by
  have hd_y0 : DifferentiableAt ℝ (fun y : Vec4 => y 0) z := differentiableAt_coord4 0 z
  have hpT : ∀ c : Fin 4,
      pderiv4 c (fun y => covectorLower4 g_pb T_pb y 0) z =
        pderiv4 c ωϕ0 z + (if (0 : Fin 4) = c then 1 else 0) * ωθ0 z + z 0 * pderiv4 c ωθ0 z ∧
      pderiv4 c (fun y => covectorLower4 g_pb T_pb y 1) z =
        pderiv4 c ωϕ1 z + (if (0 : Fin 4) = c then 1 else 0) * ωθ1 z + z 0 * pderiv4 c ωθ1 z ∧
      pderiv4 c (fun y => covectorLower4 g_pb T_pb y 2) z =
        (if (0 : Fin 4) = c then 1 else 0) ∧
      pderiv4 c (fun y => covectorLower4 g_pb T_pb y 3) z = 0 := by
    intro c
    have hev0 : (fun y => covectorLower4 g_pb T_pb y 0) =ᶠ[𝓝 z] fun y => ωϕ0 y + y 0 * ωθ0 y := by
      filter_upwards [hUz_open.mem_nhds hz_Uz] with y hy; exact (hT_low_eq y hy).1
    have hev1 : (fun y => covectorLower4 g_pb T_pb y 1) =ᶠ[𝓝 z] fun y => ωϕ1 y + y 0 * ωθ1 y := by
      filter_upwards [hUz_open.mem_nhds hz_Uz] with y hy; exact (hT_low_eq y hy).2.1
    have hev2 : (fun y => covectorLower4 g_pb T_pb y 2) =ᶠ[𝓝 z] fun y => y 0 := by
      filter_upwards [hUz_open.mem_nhds hz_Uz] with y hy; exact (hT_low_eq y hy).2.2.1
    have hev3 : (fun y => covectorLower4 g_pb T_pb y 3) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hUz_open.mem_nhds hz_Uz] with y hy; exact (hT_low_eq y hy).2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pderiv4_eq_of_eventuallyEq hev0 c, pderiv4_add hd_ϕ0 (hd_y0.fun_mul hd_θ0) c,
          pderiv4_mul hd_y0 hd_θ0 c, pderiv4_coord c 0 z]; ring
    · rw [pderiv4_eq_of_eventuallyEq hev1 c, pderiv4_add hd_ϕ1 (hd_y0.fun_mul hd_θ1) c,
          pderiv4_mul hd_y0 hd_θ1 c, pderiv4_coord c 0 z]; ring
    · rw [pderiv4_eq_of_eventuallyEq hev2 c, pderiv4_coord c 0 z]
    · rw [pderiv4_eq_of_eventuallyEq hev3 c, pderiv4_const]
  have hpZ : ∀ c : Fin 4,
      pderiv4 c (fun y => covectorLower4 g_pb Z_pb y 0) z =
        (pderiv4 c ωϕ0 z + (if (0 : Fin 4) = c then 1 else 0) * ωθ0 z + z 0 * pderiv4 c ωθ0 z) *
          b_fn z +
        (ωϕ0 z + z 0 * ωθ0 z) * pderiv4 c b_fn z +
        pderiv4 c ωθ0 z * a_fn z + ωθ0 z * pderiv4 c a_fn z ∧
      pderiv4 c (fun y => covectorLower4 g_pb Z_pb y 1) z =
        (pderiv4 c ωϕ1 z + (if (0 : Fin 4) = c then 1 else 0) * ωθ1 z + z 0 * pderiv4 c ωθ1 z) *
          b_fn z +
        (ωϕ1 z + z 0 * ωθ1 z) * pderiv4 c b_fn z +
        pderiv4 c ωθ1 z * a_fn z + ωθ1 z * pderiv4 c a_fn z ∧
      pderiv4 c (fun y => covectorLower4 g_pb Z_pb y 2) z =
        (if (0 : Fin 4) = c then 1 else 0) * b_fn z + z 0 * pderiv4 c b_fn z + pderiv4 c a_fn z ∧
      pderiv4 c (fun y => covectorLower4 g_pb Z_pb y 3) z = pderiv4 c b_fn z := by
    intro c
    have hev0 : (fun y => covectorLower4 g_pb Z_pb y 0) =ᶠ[𝓝 z]
        fun y => (ωϕ0 y + y 0 * ωθ0 y) * b_fn y + ωθ0 y * a_fn y := by
      filter_upwards [hUsub_open.mem_nhds hz_sub] with y hy; exact (hZ_low_eq y hy).1
    have hev1 : (fun y => covectorLower4 g_pb Z_pb y 1) =ᶠ[𝓝 z]
        fun y => (ωϕ1 y + y 0 * ωθ1 y) * b_fn y + ωθ1 y * a_fn y := by
      filter_upwards [hUsub_open.mem_nhds hz_sub] with y hy; exact (hZ_low_eq y hy).2.1
    have hev2 : (fun y => covectorLower4 g_pb Z_pb y 2) =ᶠ[𝓝 z]
        fun y => y 0 * b_fn y + a_fn y := by
      filter_upwards [hUsub_open.mem_nhds hz_sub] with y hy; exact (hZ_low_eq y hy).2.2.1
    have hev3 : (fun y => covectorLower4 g_pb Z_pb y 3) =ᶠ[𝓝 z] b_fn := by
      filter_upwards [hUsub_open.mem_nhds hz_sub] with y hy; exact (hZ_low_eq y hy).2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pderiv4_eq_of_eventuallyEq hev0 c,
          pderiv4_add ((hd_ϕ0.fun_add (hd_y0.fun_mul hd_θ0)).fun_mul hd_b) (hd_θ0.fun_mul hd_a) c,
          pderiv4_mul (hd_ϕ0.fun_add (hd_y0.fun_mul hd_θ0)) hd_b c,
          pderiv4_add hd_ϕ0 (hd_y0.fun_mul hd_θ0) c,
          pderiv4_mul hd_y0 hd_θ0 c, pderiv4_mul hd_θ0 hd_a c, pderiv4_coord c 0 z]; ring
    · rw [pderiv4_eq_of_eventuallyEq hev1 c,
          pderiv4_add ((hd_ϕ1.fun_add (hd_y0.fun_mul hd_θ1)).fun_mul hd_b) (hd_θ1.fun_mul hd_a) c,
          pderiv4_mul (hd_ϕ1.fun_add (hd_y0.fun_mul hd_θ1)) hd_b c,
          pderiv4_add hd_ϕ1 (hd_y0.fun_mul hd_θ1) c,
          pderiv4_mul hd_y0 hd_θ1 c, pderiv4_mul hd_θ1 hd_a c, pderiv4_coord c 0 z]; ring
    · rw [pderiv4_eq_of_eventuallyEq hev2 c, pderiv4_add (hd_y0.fun_mul hd_b) hd_a c,
          pderiv4_mul hd_y0 hd_b c, pderiv4_coord c 0 z]
    · rw [pderiv4_eq_of_eventuallyEq hev3 c]
  have hcomb :
      (a_fn z) ^ 2 *
        (pderiv4 0 ωϕ1 z - pderiv4 1 ωϕ0 z -
          ωϕ0 z * pderiv4 3 ωϕ1 z + ωϕ1 z * pderiv4 3 ωϕ0 z) = 0 :=
    flat_fiber_circularity_wedge_algebra4
      (fun a' => covectorLower4 g_pb T_pb z a')
      (fun b' => covectorLower4 g_pb Z_pb z b')
      (fun c d => pderiv4 c (fun y => covectorLower4 g_pb T_pb y d) z)
      (fun c d => pderiv4 c (fun y => covectorLower4 g_pb Z_pb y d) z)
      (z 0) (a_fn z) (b_fn z) (ωθ0 z) (ωθ1 z) (ωϕ0 z) (ωϕ1 z)
      (fun c => pderiv4 c ωθ0 z) (fun c => pderiv4 c ωθ1 z)
      (fun c => pderiv4 c ωϕ0 z) (fun c => pderiv4 c ωϕ1 z)
      (fun c => pderiv4 c b_fn z) (fun c => pderiv4 c a_fn z)
      (hT_low_eq z hz_Uz) (hZ_low_eq z hz_sub) hpT hpZ hp2 hcT hcZ
  have hcurv0 := (mul_eq_zero.mp hcomb).resolve_left (pow_ne_zero 2 ha_ne)
  rw [hp3_0, hp3_1] at hcurv0
  linarith only [hcurv0]

/-- **Radu `(5.12)–(5.16)`**: in a flat-fiber ergosurface chart `(Ψ_chart, Ξ_chart)` on
`U_z = flatChartBox4 δ_x δ_ϕ ↔ stationaryCylinder4 V_q` with `V_q ⊆ S.Q \ closure P.C_minus`,
for any `(H, Z, Φ)` satisfying `IsMaximalFamilyExt4 S P ε₀ H Z Φ`:
1. `Ψ_chart z ∈ stationaryCylinder4 (extDomain3 S P H) ↔ ![z 0, z 1] ∈ O` for `z ∈ U_z`, `0 < z 0`,
   where `O = {x ∈ flatBox2 δ_x | 0 < x 0 ∧ Ψ_chart ![x 0, x 1, 0, 0] ∈ stationaryCylinder4 (extDomain3 S P H)}`;
2. `spatialProj4 (Ψ_chart z) ∈ frontier H ↔ ![z 0, z 1] ∈ closure O \ O` for `z ∈ U_z`, `0 < z 0`;
3. At every `z ∈ U_z` with `![z 0, z 1] ∈ closure O`, the horizontal metric `flatSigmaMat2 g_pb`,
   all its first partial derivatives, `∂_ϕ ω_ϕ = -α`, and `Ω^ϕ_{01} = 0` agree with their
   `(θ, ϕ)`-independent boundary closures `(σ₀, α_fn)`. -/
private lemma flat_fiber_product_domain_and_closure_identities4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {δ_x δ_ϕ : ℝ} (hδ_ϕ_pos : 0 < δ_ϕ)
    {V_q : Set Vec3} (hVq_open : IsOpen V_q)
    (hVq_sub : V_q ⊆ S.Q \ closure P.C_minus)
    {Ψ_chart Ξ_chart : Vec4 → Vec4}
    (hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_chart (flatChartBox4 δ_x δ_ϕ))
    (hΞ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_chart (stationaryCylinder4 V_q))
    (hmaps_Ψ : MapsTo Ψ_chart (flatChartBox4 δ_x δ_ϕ) (stationaryCylinder4 V_q))
    (hmaps_Ξ : MapsTo Ξ_chart (stationaryCylinder4 V_q) (flatChartBox4 δ_x δ_ϕ))
    (hleft : ∀ z ∈ flatChartBox4 δ_x δ_ϕ, Ξ_chart (Ψ_chart z) = z)
    (hright : ∀ p ∈ stationaryCylinder4 V_q, Ψ_chart (Ξ_chart p) = p)
    (hΞ0_eq : ∀ p ∈ stationaryCylinder4 V_q,
      Ξ_chart p 0 = killingNorm4 stationaryVec4 S.g p)
    (hΞ1_pderiv : ∀ p ∈ stationaryCylinder4 V_q, ∀ μ : Fin 4,
      pderiv4 μ (fun y => Ξ_chart y 1) p = twistOneForm4 S.g stationaryVec4 p μ)
    (hΨ_shift : ∀ z ∈ flatChartBox4 δ_x δ_ϕ, ∀ s : ℝ,
      Ψ_chart ![z 0, z 1, z 2 + s, z 3] = stationaryFlow4 s (Ψ_chart z))
    (hjac_col2 : ∀ z ∈ flatChartBox4 δ_x δ_ϕ, ∀ μ : Fin 4,
      jacobianMat4 Ψ_chart z μ 2 = stationaryVec4 (Ψ_chart z) μ)
    (hdet_symm_neg : ∀ z ∈ flatChartBox4 δ_x δ_ϕ,
      IsUnit (jacobianMat4 Ψ_chart z).det ∧
      (pullbackSym2_4 Ψ_chart S.g z).IsSymm ∧
      (pullbackSym2_4 Ψ_chart S.g z).det < 0)
    (hg_theta_indep : ∀ z ∈ flatChartBox4 δ_x δ_ϕ, ∀ θ : ℝ,
      pullbackSym2_4 Ψ_chart S.g ![z 0, z 1, θ, z 3] =
        pullbackSym2_4 Ψ_chart S.g ![z 0, z 1, 0, z 3])
    (hfiber_block : ∀ z ∈ flatChartBox4 δ_x δ_ϕ,
      pullbackSym2_4 Ψ_chart S.g z 2 2 = z 0 ∧
      pullbackSym2_4 Ψ_chart S.g z 2 3 = 1 ∧
      pullbackSym2_4 Ψ_chart S.g z 3 2 = 1 ∧
      pullbackSym2_4 Ψ_chart S.g z 3 3 = 0) :
    let U_z : Set Vec4 := flatChartBox4 δ_x δ_ϕ
    let U_H : Set Vec4 := stationaryCylinder4 (extDomain3 S P H)
    let g_pb : Sym2Field4 := pullbackSym2_4 Ψ_chart S.g
    let O : Set Vec2 :=
      {x ∈ flatBox2 δ_x | 0 < x 0 ∧ Ψ_chart ![x 0, x 1, 0, 0] ∈ U_H}
    let σ₀ : Vec4 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun z => flatSigmaMat2 g_pb ![z 0, z 1, 0, 0]
    let α_fn : Vec4 → Fin 2 → ℝ :=
      fun z i => -pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) ![z 0, z 1, 0, 0]
    IsOpen O ∧
    (∀ z ∈ U_z, 0 < z 0 → (Ψ_chart z ∈ U_H ↔ ![z 0, z 1] ∈ O)) ∧
    (∀ z ∈ U_z, 0 < z 0 →
      (spatialProj4 (Ψ_chart z) ∈ frontier H ↔ ![z 0, z 1] ∈ closure O \ O)) ∧
    (∀ z ∈ U_z, ![z 0, z 1] ∈ closure O →
      (∀ i j : Fin 2, flatSigmaMat2 g_pb z i j = σ₀ z i j) ∧
      (∀ μ : Fin 4, ∀ i j : Fin 2,
        pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z =
          pderiv4 μ (fun y => σ₀ y i j) z) ∧
      (∀ i : Fin 2,
        pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z = -α_fn z i) ∧
      (pderiv4 0 (fun y => flatOmegaPhi4 g_pb y 1) z +
        flatOmegaPhi4 g_pb z 0 * α_fn z 1) -
      (pderiv4 1 (fun y => flatOmegaPhi4 g_pb y 0) z +
        flatOmegaPhi4 g_pb z 1 * α_fn z 0) = 0) := by
  intro U_z U_H g_pb O σ₀ α_fn
  have hfiber_g : ∀ y ∈ U_z,
      g_pb y 2 2 = y 0 ∧ g_pb y 2 3 = 1 ∧ g_pb y 3 2 = 1 ∧ g_pb y 3 3 = 0 :=
    hfiber_block
  have hg_theta_g : ∀ y ∈ U_z, ∀ θ : ℝ,
      g_pb ![y 0, y 1, θ, y 3] = g_pb ![y 0, y 1, 0, y 3] :=
    hg_theta_indep
  have hUz_open : IsOpen U_z := isOpen_flatChartBox4 δ_x δ_ϕ
  let U_p : Set Vec4 := stationaryCylinder4 V_q
  have hUp_open : IsOpen U_p := isOpen_stationaryCylinder4 hVq_open
  have hWH_open : IsOpen (extDomain3 S P H) := isOpen_extDomain3 S P hfam.H_compact
  have hUH_open : IsOpen U_H := isOpen_stationaryCylinder4 hWH_open
  have hVq_Q : V_q ⊆ S.Q := fun _ hq => (hVq_sub hq).1
  have hVq_Ω : V_q ⊆ S.Ω₃ := hVq_Q.trans S.Q_sub_Ω₃
  have hUp_sub_Ω : U_p ⊆ stationaryCylinder4 S.Ω₃ := fun _ hp => hVq_Ω hp
  have hWH_sub_Ω : extDomain3 S P H ⊆ S.Ω₃ := (extDomain3_subset_Q S P H).trans S.Q_sub_Ω₃
  have hpflow : IsPeriodicKillingFlow4 Z Φ S.g U_H :=
    hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hpb_Φ : ∀ t : ℝ, ∀ p ∈ U_H, pullbackSym2_4 (Φ t) S.g p = S.g p :=
    (spatial_flow_pullbackMetric3_and_jac_bound S hWH_open hWH_sub_Ω hpflow).2.2.2.2.1
  have hadm := hfam.toAdmissible
  obtain ⟨hcirc, hZ_twist, _⟩ := admissible_ext_circularity_and_spacelike S P hadm
  obtain ⟨horbit_pos, haxis_excl⟩ := admissible_ext_orbitArea_pos_and_axis_exclusion S P hadm
  let Z_pb : VecField4 := fun z μ =>
    dirDeriv4 (fun y => Ξ_chart y μ) (Ψ_chart z) (Z (Ψ_chart z))
  let U_sub : Set Vec4 := {z ∈ U_z | Ψ_chart z ∈ U_H}
  have hUsub_open : IsOpen U_sub := hΨ_cd.continuousOn.isOpen_inter_preimage hUz_open hUH_open
  have hpull_Z :
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z_pb z μ) U_sub) ∧
      (∀ z ∈ U_sub, Z (Ψ_chart z) = (jacobianMat4 Ψ_chart z).mulVec (Z_pb z)) ∧
      (∀ z ∈ U_sub, ∀ μ ν : Fin 4, lieDerivMetric4 Z_pb g_pb z μ ν = 0) :=
    lieDerivMetric4_pullback_eq_zero_of_isometry_flow S hUz_open hUp_open hUH_open hUp_sub_Ω
      hΨ_cd hΞ_cd hmaps_Ψ hmaps_Ξ hleft hright hpflow hpb_Φ
  obtain ⟨hZ_pb_cd, hZ_push, hZ_pb_kill⟩ := hpull_Z
  -- Smoothness and `θ`-independence of `g_pb`
  have hg_pb_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_pb z a b) U_z := by
    intro a b
    have hfn : (fun z => g_pb z a b) = fun z =>
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun y => Ψ_chart y α) z *
          S.g (Ψ_chart z) α β *
          pderiv4 b (fun y => Ψ_chart y β) z := by
      ext z; exact pullbackSym2_4_apply Ψ_chart S.g z a b
    rw [hfn]
    refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
    have hp_a : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 a (fun y => Ψ_chart y α)) U_z :=
      contDiffOn_pderiv4_top a hUz_open ((coordCLM4 α).contDiff.comp_contDiffOn hΨ_cd)
    have hp_b : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 b (fun y => Ψ_chart y β)) U_z :=
      contDiffOn_pderiv4_top b hUz_open ((coordCLM4 β).contDiff.comp_contDiffOn hΨ_cd)
    have hg_ab : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g (Ψ_chart z) α β) U_z :=
      (S.vacuum.smooth α β).comp hΨ_cd (fun z hz => hUp_sub_Ω (hmaps_Ψ hz))
    exact (hp_a.mul hg_ab).mul hp_b
  have hp2_g_pb : ∀ z ∈ U_z, ∀ a b : Fin 4, pderiv4 2 (fun y => g_pb y a b) z = 0 := by
    intro z hz a b
    refine pderiv4_eq_zero_of_indep
      ((((hg_pb_cd a b).contDiffAt (hUz_open.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero) ?_
    intro t
    have hsh : z + t • basisVec4 2 = ![z 0, z 1, z 2 + t, z 3] := by
      ext ν; fin_cases ν <;> simp [basisVec4_apply]
    have hz_eta : (![z 0, z 1, z 2, z 3] : Vec4) = z := by ext ν; fin_cases ν <;> rfl
    rw [hsh]
    have h1 := congr_fun (congr_fun (hg_theta_g z hz (z 2 + t)) a) b
    have h2 := congr_fun (congr_fun (hg_theta_g z hz (z 2)) a) b
    rw [hz_eta] at h2
    exact h1.trans h2.symm
  -- `Z` is stationary-invariant (`Z (stationaryFlow4 s p) = Z p` on `U_H`)
  have hZ_stat : ∀ p ∈ U_H, ∀ s : ℝ, Z (stationaryFlow4 s p) = Z p := by
    intro p hp s
    have hsp : stationaryFlow4 s p ∈ U_H := hp
    ext μ
    rw [← hpflow.flow_generator _ hsp μ, ← hpflow.flow_generator _ hp μ]
    have hfn : (fun θ => Φ θ (stationaryFlow4 s p) μ) =
        fun θ => stationaryFlow4 s (Φ θ p) μ := by
      ext θ; rw [hpflow.flow_stationary θ s p hp]
    rw [hfn]
    refine Fin.cases ?_ ?_ μ
    · have hfd : DifferentiableAt ℝ (fun θ => Φ θ p 0) 0 :=
        (((hpflow.flow_smooth 0).contDiffAt
          ((isOpen_univ.prod hUH_open).mem_nhds ⟨trivial, hp⟩)).comp 0
          (contDiffAt_id.prodMk contDiffAt_const) |>.of_le (by simp)).differentiableAt one_ne_zero
      change deriv (fun θ => Φ θ p 0 + s) 0 = deriv (fun θ => Φ θ p 0) 0
      exact (hfd.hasDerivAt.add_const s).deriv
    · intro i; rfl
  -- Structure of `Z_pb` on `U_pos_H := {z ∈ U_sub | 0 < z 0}`: `Z_pb z = ![0, 0, b z, a z]`, `a z ≠ 0`
  have hZ_pb_0 : ∀ z ∈ U_sub, Z_pb z 0 = 0 := by
    intro z hz
    have hp_Up : Ψ_chart z ∈ U_p := hmaps_Ψ hz.1
    have hΞ0_d : DifferentiableAt ℝ (fun y => Ξ_chart y 0) (Φ 0 (Ψ_chart z)) := by
      rw [hpflow.flow_zero _ hz.2]
      exact (((coordCLM4 0).contDiff.comp_contDiffOn hΞ_cd).contDiffAt
        (hUp_open.mem_nhds hp_Up) |>.of_le (by simp)).differentiableAt one_ne_zero
    have hfl_d : ∀ α : Fin 4,
        HasDerivAt (fun τ => Φ τ (Ψ_chart z) α) (Z (Φ 0 (Ψ_chart z)) α) 0 :=
      fun α => hpflow.hasDerivAt_flow hUH_open hz.2 0 α
    have hc := hasDerivAt_comp_vec4 hΞ0_d hfl_d
    rw [hpflow.flow_zero _ hz.2] at hc
    -- On small `|τ|`, `Φ τ (Ψ_chart z) ∈ U_p` and `g_{00}(Φ τ p) = g_{00}(p)`
    have hcont_Φp : ContinuousAt (fun τ : ℝ => Φ τ (Ψ_chart z)) 0 := by
      rw [continuousAt_pi]; intro α
      exact (hpflow.hasDerivAt_flow hUH_open hz.2 0 α).continuousAt
    have hev_Up : ∀ᶠ τ : ℝ in 𝓝 0, Φ τ (Ψ_chart z) ∈ U_p :=
      hcont_Φp.preimage_mem_nhds (hUp_open.mem_nhds (by rw [hpflow.flow_zero _ hz.2]; exact hp_Up))
    have hev_const : (fun τ : ℝ => Ξ_chart (Φ τ (Ψ_chart z)) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => killingNorm4 stationaryVec4 S.g (Ψ_chart z) := by
      filter_upwards [hev_Up] with τ hτ_Up
      rw [hΞ0_eq _ hτ_Up]
      have hp_Ω : Ψ_chart z ∈ stationaryCylinder4 S.Ω₃ := hUp_sub_Ω hp_Up
      have hτ_Ω : Φ τ (Ψ_chart z) ∈ stationaryCylinder4 S.Ω₃ := hUp_sub_Ω hτ_Up
      rw [S.killingNorm_stationary_eq_g00, S.killingNorm_stationary_eq_g00]
      -- `jacobianMat4 (Φ τ) (Ψ_chart z) μ 0 = if μ = 0 then 1 else 0`
      have hJ_col0 : ∀ μ : Fin 4,
          jacobianMat4 (Φ τ) (Ψ_chart z) μ 0 = if μ = 0 then 1 else 0 := by
        intro μ
        unfold jacobianMat4; simp only [Matrix.of_apply]
        have hΦμ_d : DifferentiableAt ℝ (fun y => Φ τ y μ) (Ψ_chart z) :=
          ((((hpflow.flow_smooth μ).contDiffAt
            ((isOpen_univ.prod hUH_open).mem_nhds ⟨trivial, hz.2⟩)).comp (Ψ_chart z)
            (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).differentiableAt one_ne_zero
        refine pderiv4_eq_of_hasDerivAt hΦμ_d ?_
        have hfn : (fun s : ℝ => Φ τ (Ψ_chart z + s • basisVec4 0) μ) =
            fun s : ℝ => stationaryFlow4 s (Φ τ (Ψ_chart z)) μ := by
          ext s
          have hsf : Ψ_chart z + s • basisVec4 0 = stationaryFlow4 s (Ψ_chart z) := by
            ext ν; refine Fin.cases ?_ ?_ ν <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4, basisVec4_apply]
          rw [hsf, hpflow.flow_stationary τ s _ hz.2]
        rw [hfn]
        refine Fin.cases ?_ ?_ μ
        · simp only [↓reduceIte]
          change HasDerivAt (fun s : ℝ => Φ τ (Ψ_chart z) 0 + s) 1 0
          simpa using (hasDerivAt_id' (0 : ℝ)).const_add (Φ τ (Ψ_chart z) 0)
        · intro i
          simp only [Fin.succ_ne_zero, ↓reduceIte]
          exact hasDerivAt_const (0 : ℝ) (Φ τ (Ψ_chart z) i.succ)
      have hpb00 := congr_fun (congr_fun (hpb_Φ τ (Ψ_chart z) hz.2) 0) 0
      rw [pullbackSym2_4_apply] at hpb00
      simp only [hJ_col0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_mul, zero_mul, mul_one, mul_zero, add_zero] at hpb00
      exact hpb00
    exact hc.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev_const)
  have hZ_pb_1 : ∀ z ∈ U_sub, Z_pb z 1 = 0 := by
    intro z hz
    dsimp [Z_pb, dirDeriv4]
    simp_rw [hΞ1_pderiv (Ψ_chart z) (hmaps_Ψ hz.1)]
    exact hZ_twist (Ψ_chart z) hz.2
  let b_fn : Vec4 → ℝ := fun z => Z_pb z 2
  let a_fn : Vec4 → ℝ := fun z => Z_pb z 3
  have ha_ne_zero : ∀ z ∈ U_sub, 0 < z 0 → a_fn z ≠ 0 := by
    intro z hz hz0_pos
    have hp_Up : Ψ_chart z ∈ U_p := hmaps_Ψ hz.1
    have hgTT_pos : 0 < killingNorm4 stationaryVec4 S.g (Ψ_chart z) := by
      rw [← hΞ0_eq _ hp_Up, hleft z hz.1]; exact hz0_pos
    have hZ_ne : Z (Ψ_chart z) ≠ 0 := haxis_excl (Ψ_chart z) hz.2 hgTT_pos
    have hW_pos : 0 < orbitAreaInvariant4 stationaryVec4 Z S.g (Ψ_chart z) :=
      horbit_pos (Ψ_chart z) hz.2 hZ_ne
    have hZ_pb_vec : Z_pb z = ![0, 0, b_fn z, a_fn z] := by
      ext μ; fin_cases μ
      · exact hZ_pb_0 z hz
      · exact hZ_pb_1 z hz
      · rfl
      · rfl
    have hT_vec : stationaryVec4 (Ψ_chart z) = (jacobianMat4 Ψ_chart z).mulVec (basisVec4 2) := by
      ext μ
      rw [← hjac_col2 z hz.1 μ]
      simp [Matrix.mulVec, dotProduct, basisVec4_apply]
    have hbil_pb : ∀ u v : Vec4,
        bilinForm4 (S.g (Ψ_chart z))
          ((jacobianMat4 Ψ_chart z).mulVec u) ((jacobianMat4 Ψ_chart z).mulVec v) =
        bilinForm4 (g_pb z) u v := by
      intro u v
      unfold bilinForm4
      simp_rw [show ∀ a b, g_pb z a b = pullbackSym2_4 Ψ_chart S.g z a b from fun _ _ => rfl,
        pullbackSym2_4_apply]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_g z hz.1
    have hW_eq : orbitAreaInvariant4 stationaryVec4 Z S.g (Ψ_chart z) = (a_fn z) ^ 2 := by
      have hZ2 : (![0, 0, b_fn z, a_fn z] : Vec4) 2 = b_fn z := rfl
      have hZ3 : (![0, 0, b_fn z, a_fn z] : Vec4) 3 = a_fn z := rfl
      unfold orbitAreaInvariant4 killingNorm4 quadForm4
      rw [hT_vec, hZ_push z hz, hbil_pb, hbil_pb, hbil_pb, hZ_pb_vec]
      unfold bilinForm4
      simp only [Fin.sum_univ_four, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, hZ2, hZ3, h22, h23, h32, h33]
      ring
    rw [hW_eq] at hW_pos
    intro ha0; rw [ha0] at hW_pos; norm_num at hW_pos
  -- `θ`-invariance of `U_sub` and `Z_pb`
  have hUsub_shift : ∀ z ∈ U_sub, ∀ s : ℝ, ![z 0, z 1, z 2 + s, z 3] ∈ U_sub := by
    intro z hz s
    refine ⟨hz.1, ?_⟩
    rw [hΨ_shift z hz.1 s]; exact hz.2
  have hZ_pb_shift : ∀ z ∈ U_sub, ∀ s : ℝ, Z_pb ![z 0, z 1, z 2 + s, z 3] = Z_pb z := by
    intro z hz s
    let zs : Vec4 := ![z 0, z 1, z 2 + s, z 3]
    have hzs : zs ∈ U_sub := hUsub_shift z hz s
    have h1 := hZ_push zs hzs
    have h2 := hZ_push z hz
    rw [show Ψ_chart zs = stationaryFlow4 s (Ψ_chart z) from hΨ_shift z hz.1 s,
        hZ_stat (Ψ_chart z) hz.2 s, h2] at h1
    -- `jacobianMat4 Ψ_chart zs = jacobianMat4 Ψ_chart z`? Even simpler: `Ξ_chart (stationaryFlow4 s y) = Ξ_chart y + s • basisVec4 2` on `U_p`!
    have hΞ_shift : ∀ y ∈ U_p,
        Ξ_chart (stationaryFlow4 s y) = ![Ξ_chart y 0, Ξ_chart y 1, Ξ_chart y 2 + s, Ξ_chart y 3] := by
      intro y hy
      let u := Ξ_chart y
      have hu : u ∈ U_z := hmaps_Ξ hy
      have hy_eq : Ψ_chart u = y := hright y hy
      have hsh_u : ![u 0, u 1, u 2 + s, u 3] ∈ U_z := hu
      have hΨ_u := hΨ_shift u hu s
      rw [hy_eq] at hΨ_u
      rw [← hΨ_u, hleft _ hsh_u]
    ext μ
    dsimp only [Z_pb]
    rw [show Ψ_chart zs = stationaryFlow4 s (Ψ_chart z) from hΨ_shift z hz.1 s,
        hZ_stat (Ψ_chart z) hz.2 s]
    unfold dirDeriv4
    refine Finset.sum_congr rfl fun ν _ => congr_arg (Z (Ψ_chart z) ν * ·) ?_
    have hp_Up : Ψ_chart z ∈ U_p := hmaps_Ψ hz.1
    have hsp_Up : stationaryFlow4 s (Ψ_chart z) ∈ U_p := hp_Up
    have hsf_cd : ContDiff ℝ (⊤ : ℕ∞) (stationaryFlow4 s) := by
      rw [contDiff_pi]; intro α; refine Fin.cases ?_ ?_ α
      · exact (contDiff_coord4 0).add contDiff_const
      · intro i; exact contDiff_coord4 i.succ
    have hsf_d : DifferentiableAt ℝ (stationaryFlow4 s) (Ψ_chart z) :=
      (hsf_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
    have hJ_sf : ∀ α β : Fin 4,
        jacobianMat4 (stationaryFlow4 s) (Ψ_chart z) α β = if α = β then 1 else 0 := by
      intro α β
      unfold jacobianMat4; simp only [Matrix.of_apply]
      refine Fin.cases ?_ ?_ α
      · change pderiv4 β (fun y : Vec4 => y 0 + s) (Ψ_chart z) = if (0 : Fin 4) = β then 1 else 0
        rw [pderiv4_add (differentiableAt_coord4 0 _) (differentiableAt_const s) β,
            pderiv4_const, add_zero]
        exact pderiv4_coord β 0 (Ψ_chart z)
      · intro i
        exact pderiv4_coord β i.succ (Ψ_chart z)
    have hΞμ_ds : DifferentiableAt ℝ (fun y => Ξ_chart y μ) (stationaryFlow4 s (Ψ_chart z)) :=
      (((coordCLM4 μ).contDiff.comp_contDiffOn hΞ_cd).contDiffAt
        (hUp_open.mem_nhds hsp_Up) |>.of_le (by simp)).differentiableAt one_ne_zero
    have hΞμ_d0 : DifferentiableAt ℝ (fun y => Ξ_chart y μ) (Ψ_chart z) :=
      (((coordCLM4 μ).contDiff.comp_contDiffOn hΞ_cd).contDiffAt
        (hUp_open.mem_nhds hp_Up) |>.of_le (by simp)).differentiableAt one_ne_zero
    have hchain := pderiv4_comp_vec4 hΞμ_ds hsf_d ν
    simp only [hJ_sf, Fin.sum_univ_four] at hchain
    have hchain_eq :
        pderiv4 ν (fun y => Ξ_chart (stationaryFlow4 s y) μ) (Ψ_chart z) =
        pderiv4 ν (fun y => Ξ_chart y μ) (stationaryFlow4 s (Ψ_chart z)) := by
      rw [hchain]
      fin_cases ν <;> simp
    rw [← hchain_eq]
    have hev : (fun y => Ξ_chart (stationaryFlow4 s y) μ) =ᶠ[𝓝 (Ψ_chart z)]
        fun y => Ξ_chart y μ + if μ = 2 then s else 0 := by
      filter_upwards [hUp_open.mem_nhds hp_Up] with y hy
      rw [hΞ_shift y hy]
      fin_cases μ <;> simp
    rw [pderiv4_eq_of_eventuallyEq hev ν,
        pderiv4_add hΞμ_d0 (differentiableAt_const _) ν, pderiv4_const, add_zero]
  have hp2_Z_pb : ∀ z ∈ U_sub, ∀ μ : Fin 4, pderiv4 2 (fun y => Z_pb y μ) z = 0 := by
    intro z hz μ
    refine pderiv4_eq_zero_of_indep
      ((((hZ_pb_cd μ).contDiffAt (hUsub_open.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero) ?_
    intro s
    have hvec : z + s • basisVec4 2 = ![z 0, z 1, z 2 + s, z 3] := by
      ext ν; fin_cases ν <;> simp [basisVec4_apply]
    rw [hvec, hZ_pb_shift z hz s]
  -- Extract Killing consequences on `U_sub` (`0 < z 0`): `∂_3 b = ∂_3 a = 0`, `a * ∂_3 ω_θ = -∂_i b`,
  -- `a * ∂_3 ω_ϕ = -∂_i a`, and `∂_3 σ = 0`
  have hp_g_const : ∀ z ∈ U_z,
      (∀ μ : Fin 4, pderiv4 μ (fun y => g_pb y 3 3) z = 0) ∧
      (∀ μ : Fin 4, pderiv4 μ (fun y => g_pb y 2 3) z = 0) ∧
      (∀ μ : Fin 4, pderiv4 μ (fun y => g_pb y 3 2) z = 0) ∧
      (∀ μ : Fin 4, pderiv4 μ (fun y => g_pb y 2 2) z = if (0 : Fin 4) = μ then 1 else 0) := by
    intro z hz
    have hev33 : (fun y => g_pb y 3 3) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hUz_open.mem_nhds hz] with y hy; exact (hfiber_block y hy).2.2.2
    have hev23 : (fun y => g_pb y 2 3) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hUz_open.mem_nhds hz] with y hy; exact (hfiber_block y hy).2.1
    have hev32 : (fun y => g_pb y 3 2) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hUz_open.mem_nhds hz] with y hy; exact (hfiber_block y hy).2.2.1
    have hev22 : (fun y => g_pb y 2 2) =ᶠ[𝓝 z] fun y => y 0 := by
      filter_upwards [hUz_open.mem_nhds hz] with y hy; exact (hfiber_block y hy).1
    refine ⟨fun μ => by rw [pderiv4_eq_of_eventuallyEq hev33 μ, pderiv4_const],
      fun μ => by rw [pderiv4_eq_of_eventuallyEq hev23 μ, pderiv4_const],
      fun μ => by rw [pderiv4_eq_of_eventuallyEq hev32 μ, pderiv4_const],
      fun μ => by rw [pderiv4_eq_of_eventuallyEq hev22 μ, pderiv4_coord μ 0 z]⟩
  have hp01_Z_pb_zero : ∀ z ∈ U_sub, ∀ μ : Fin 4,
      pderiv4 μ (fun y => Z_pb y 0) z = 0 ∧ pderiv4 μ (fun y => Z_pb y 1) z = 0 := by
    intro z hz μ
    have hev0 : (fun y => Z_pb y 0) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hUsub_open.mem_nhds hz] with y hy; exact hZ_pb_0 y hy
    have hev1 : (fun y => Z_pb y 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hUsub_open.mem_nhds hz] with y hy; exact hZ_pb_1 y hy
    exact ⟨by rw [pderiv4_eq_of_eventuallyEq hev0 μ, pderiv4_const],
           by rw [pderiv4_eq_of_eventuallyEq hev1 μ, pderiv4_const]⟩
  have hp3_b : ∀ z ∈ U_sub, pderiv4 3 b_fn z = 0 := by
    intro z hz
    have hkill := hZ_pb_kill z hz 3 3
    unfold lieDerivMetric4 at hkill
    obtain ⟨hp33, hp23, hp32, _⟩ := hp_g_const z hz.1
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_block z hz.1
    change g_pb z 2 2 = z 0 at h22
    change g_pb z 2 3 = 1 at h23
    change g_pb z 3 2 = 1 at h32
    change g_pb z 3 3 = 0 at h33
    simp only [Fin.sum_univ_four, hZ_pb_0 z hz, hZ_pb_1 z hz, hp33,
      (hp01_Z_pb_zero z hz 3).1, (hp01_Z_pb_zero z hz 3).2, h23, h32, h33] at hkill
    dsimp [b_fn]; linarith only [hkill]
  have hp3_a : ∀ z ∈ U_sub, pderiv4 3 a_fn z = 0 := by
    intro z hz
    have hkill := hZ_pb_kill z hz 2 3
    unfold lieDerivMetric4 at hkill
    obtain ⟨_, hp23, _, _⟩ := hp_g_const z hz.1
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_block z hz.1
    change g_pb z 2 2 = z 0 at h22
    change g_pb z 2 3 = 1 at h23
    change g_pb z 3 2 = 1 at h32
    change g_pb z 3 3 = 0 at h33
    simp only [Fin.sum_univ_four, hZ_pb_0 z hz, hZ_pb_1 z hz, hp23,
      (hp01_Z_pb_zero z hz 2).1, (hp01_Z_pb_zero z hz 2).2,
      (hp01_Z_pb_zero z hz 3).1, (hp01_Z_pb_zero z hz 3).2,
      hp2_Z_pb z hz 2, hp2_Z_pb z hz 3, show pderiv4 3 (fun y => Z_pb y 2) z = 0 from hp3_b z hz,
      h22, h23, h33] at hkill
    dsimp [a_fn]; linarith only [hkill]
  -- Product invariance `(5.12)` via completeness of `(T, Z)`-flows and `ode_unique_on_Icc`
  have hprod_step : ∀ z₀ z₁ : Vec4,
      z₀ ∈ U_z → z₁ ∈ U_z → z₁ 0 = z₀ 0 → z₁ 1 = z₀ 1 → 0 < z₀ 0 →
      Ψ_chart z₀ ∈ U_H → Ψ_chart z₁ ∈ U_H := by
    intro z₀ z₁ hz₀_Uz hz₁_Uz hx0_eq hx1_eq hz₀_pos hp₀_UH
    have hz₀_sub : z₀ ∈ U_sub := ⟨hz₀_Uz, hp₀_UH⟩
    let a₀ : ℝ := a_fn z₀
    let b₀ : ℝ := b_fn z₀
    have ha₀_ne : a₀ ≠ 0 := ha_ne_zero z₀ hz₀_sub hz₀_pos
    let c_ϕ : ℝ := (z₁ 3 - z₀ 3) / a₀
    let c_θ : ℝ := (z₁ 2 - z₀ 2) - b₀ * c_ϕ
    let p₀' : Vec4 := Ψ_chart z₀
    let η : ℝ → Vec4 := fun τ => Φ (τ * c_ϕ) (stationaryFlow4 (τ * c_θ) p₀')
    let z_seg : ℝ → Vec4 := fun τ =>
      ![z₀ 0, z₀ 1, z₀ 2 + τ * (z₁ 2 - z₀ 2), z₀ 3 + τ * (z₁ 3 - z₀ 3)]
    have hz_seg_Uz : ∀ τ ∈ Icc (0 : ℝ) 1, z_seg τ ∈ U_z := by
      intro τ hτ
      refine ⟨hz₀_Uz.1, hz₀_Uz.2.1, ?_⟩
      dsimp [z_seg]
      rw [abs_lt]
      have h03 := abs_lt.mp hz₀_Uz.2.2
      have h13 := abs_lt.mp hz₁_Uz.2.2
      have hconv : z₀ 3 + τ * (z₁ 3 - z₀ 3) = (1 - τ) * z₀ 3 + τ * z₁ 3 := by ring
      rw [hconv]
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · simpa using h03
      · constructor
        · have h1 : (1 - τ) * (-δ_ϕ) ≤ (1 - τ) * z₀ 3 :=
            mul_le_mul_of_nonneg_left (le_of_lt h03.1) (sub_nonneg.mpr hτ.2)
          have h2 : τ * (-δ_ϕ) < τ * z₁ 3 := mul_lt_mul_of_pos_left h13.1 hτ_pos
          linarith
        · have h1 : (1 - τ) * z₀ 3 ≤ (1 - τ) * δ_ϕ :=
            mul_le_mul_of_nonneg_left (le_of_lt h03.2) (sub_nonneg.mpr hτ.2)
          have h2 : τ * z₁ 3 < τ * δ_ϕ := mul_lt_mul_of_pos_left h13.2 hτ_pos
          linarith
    let ζ : ℝ → Vec4 := fun τ => Ψ_chart (z_seg τ)
    have hη_UH : ∀ τ : ℝ, η τ ∈ U_H := fun τ =>
      hpflow.flow_maps (τ * c_ϕ) _ hp₀_UH
    let X_lin : VecField4 := fun p => c_θ • stationaryVec4 p + c_ϕ • Z p
    have hX_lin_cd : ContDiffOn ℝ (⊤ : ℕ∞) X_lin U_H := by
      rw [contDiffOn_pi]; intro μ
      exact (contDiffOn_const.mul contDiffOn_const).add
        (contDiffOn_const.mul (hpflow.killing.smooth μ))
    have hη_hd : ∀ τ : ℝ, ∀ μ : Fin 4,
        HasDerivAt (fun r => η r μ) (X_lin (η τ) μ) τ := by
      intro τ μ
      -- `η (τ + h) = Φ (h * c_ϕ) (stationaryFlow4 (h * c_θ) (η τ))`
      have hadd_η : ∀ h : ℝ,
          η (τ + h) = Φ (h * c_ϕ) (stationaryFlow4 (h * c_θ) (η τ)) := by
        intro h
        dsimp [η]
        have h1 : (τ + h) * c_ϕ = h * c_ϕ + τ * c_ϕ := by ring
        have h2 : (τ + h) * c_θ = h * c_θ + τ * c_θ := by ring
        have hsf_add : ∀ s₁ s₂ : ℝ, ∀ y : Vec4,
            stationaryFlow4 (s₁ + s₂) y = stationaryFlow4 s₁ (stationaryFlow4 s₂ y) := by
          intro s₁ s₂ y; ext ν; refine Fin.cases ?_ ?_ ν
          · dsimp [stationaryFlow4, spacetimePoint4]; ring
          · intro _; rfl
        have hsf1 : stationaryFlow4 (τ * c_θ) p₀' ∈ U_H := hp₀_UH
        have hsf2 : stationaryFlow4 (h * c_θ) (stationaryFlow4 (τ * c_θ) p₀') ∈ U_H := hp₀_UH
        rw [h1, h2, hsf_add,
            hpflow.flow_add (h * c_ϕ) (τ * c_ϕ) _ hsf2,
            ← hpflow.flow_stationary (τ * c_ϕ) (h * c_θ) _ hsf1]
      let q_τ : Vec4 := η τ
      have hq_UH : q_τ ∈ U_H := hη_UH τ
      -- Compute derivative at `h = 0` via `F_2(u₁, u₂) = Φ u₁ (stationaryFlow4 u₂ q_τ) μ`
      let F2 : ℝ × ℝ → ℝ := fun u => Φ u.1 (stationaryFlow4 u.2 q_τ) μ
      have hF2_d : DifferentiableAt ℝ F2 (0, 0) := by
        have harg2 : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun u : ℝ × ℝ => (u.1, stationaryFlow4 u.2 q_τ)) (0, 0) := by
          refine contDiffAt_fst.prodMk ?_
          rw [contDiffAt_pi]; intro α; refine Fin.cases ?_ ?_ α
          · exact contDiffAt_const.add contDiffAt_snd
          · intro _; exact contDiffAt_const
        have hpt0 : (((0 : ℝ), (0 : ℝ)).1, stationaryFlow4 ((0 : ℝ), (0 : ℝ)).2 q_τ) = ((0 : ℝ), q_τ) := by
          have hsf0 : stationaryFlow4 0 q_τ = q_τ := by
            ext ν; refine Fin.cases ?_ ?_ ν <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
          simp [hsf0]
        have hΦ_at := (hpflow.flow_smooth μ).contDiffAt
          ((isOpen_univ.prod hUH_open).mem_nhds
            (show ((0 : ℝ), q_τ) ∈ Set.univ ×ˢ U_H from ⟨trivial, hq_UH⟩))
        rw [← hpt0] at hΦ_at
        exact ((hΦ_at.comp (0, 0) harg2).of_le (by simp)).differentiableAt one_ne_zero
      have hsf0_q : stationaryFlow4 0 q_τ = q_τ := by
        ext ν; refine Fin.cases ?_ ?_ ν <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      have hd1_F2 : HasDerivAt (fun s : ℝ => F2 (s, 0)) (Z q_τ μ) 0 := by
        have hfn : (fun s : ℝ => F2 (s, 0)) = fun s : ℝ => Φ s q_τ μ := by
          ext s; dsimp [F2]; rw [hsf0_q]
        rw [hfn]
        have hd := hpflow.hasDerivAt_flow hUH_open hq_UH 0 μ
        rwa [hpflow.flow_zero _ hq_UH] at hd
      have hd2_F2 : HasDerivAt (fun s : ℝ => F2 (0, s)) (stationaryVec4 q_τ μ) 0 := by
        have hfn : (fun s : ℝ => F2 (0, s)) = fun s : ℝ => stationaryFlow4 s q_τ μ := by
          ext s; dsimp [F2]
          exact congr_fun (hpflow.flow_zero (stationaryFlow4 s q_τ) hq_UH) μ
        rw [hfn]
        refine Fin.cases ?_ ?_ μ
        · change HasDerivAt (fun s : ℝ => q_τ 0 + s) 1 0
          simpa using (hasDerivAt_id' (0 : ℝ)).const_add (q_τ 0)
        · intro i
          exact hasDerivAt_const (0 : ℝ) (q_τ i.succ)
      have hF2_fderiv1 : fderiv ℝ F2 (0, 0) (1, 0) = Z q_τ μ := by
        have hc : HasDerivAt (fun s : ℝ => F2 ((0, 0) + s • ((1 : ℝ), (0 : ℝ))))
            (fderiv ℝ F2 (0, 0) (1, 0)) 0 := by
          have hl : HasDerivAt (fun s : ℝ => ((0 : ℝ), (0 : ℝ)) + s • ((1 : ℝ), (0 : ℝ)))
              (1, 0) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ))).const_add (0, 0)
          have hat : HasFDerivAt F2 (fderiv ℝ F2 (0, 0))
              ((0, 0) + (0 : ℝ) • ((1 : ℝ), (0 : ℝ))) := by
            simp [hF2_d.hasFDerivAt]
          exact hat.comp_hasDerivAt (0 : ℝ) hl
        have hfn : (fun s : ℝ => F2 ((0, 0) + s • ((1 : ℝ), (0 : ℝ)))) =
            fun s : ℝ => F2 (s, 0) := by ext s; simp
        rw [hfn] at hc
        exact hc.unique hd1_F2
      have hF2_fderiv2 : fderiv ℝ F2 (0, 0) (0, 1) = stationaryVec4 q_τ μ := by
        have hc : HasDerivAt (fun s : ℝ => F2 ((0, 0) + s • ((0 : ℝ), (1 : ℝ))))
            (fderiv ℝ F2 (0, 0) (0, 1)) 0 := by
          have hl : HasDerivAt (fun s : ℝ => ((0 : ℝ), (0 : ℝ)) + s • ((0 : ℝ), (1 : ℝ)))
              (0, 1) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : ℝ), (1 : ℝ))).const_add (0, 0)
          have hat : HasFDerivAt F2 (fderiv ℝ F2 (0, 0))
              ((0, 0) + (0 : ℝ) • ((0 : ℝ), (1 : ℝ))) := by
            simp [hF2_d.hasFDerivAt]
          exact hat.comp_hasDerivAt (0 : ℝ) hl
        have hfn : (fun s : ℝ => F2 ((0, 0) + s • ((0 : ℝ), (1 : ℝ)))) =
            fun s : ℝ => F2 (0, s) := by ext s; simp
        rw [hfn] at hc
        exact hc.unique hd2_F2
      have hd_h0 : HasDerivAt (fun h : ℝ => F2 (h * c_ϕ, h * c_θ))
          (X_lin q_τ μ) 0 := by
        have hl1 : HasDerivAt (fun h : ℝ => h * c_ϕ) c_ϕ (0 : ℝ) :=
          ((hasDerivAt_id' (0 : ℝ)).mul_const c_ϕ).congr_deriv (one_mul _)
        have hl2 : HasDerivAt (fun h : ℝ => h * c_θ) c_θ (0 : ℝ) :=
          ((hasDerivAt_id' (0 : ℝ)).mul_const c_θ).congr_deriv (one_mul _)
        have hl : HasDerivAt (fun h : ℝ => (h * c_ϕ, h * c_θ)) (c_ϕ, c_θ) (0 : ℝ) :=
          (hl1.hasFDerivAt.prodMk hl2.hasFDerivAt).hasDerivAt.congr_deriv (by ext <;> simp)
        have hat : HasFDerivAt F2 (fderiv ℝ F2 (0, 0)) ((0 : ℝ) * c_ϕ, (0 : ℝ) * c_θ) := by
          simp [hF2_d.hasFDerivAt]
        refine (hat.comp_hasDerivAt (0 : ℝ) hl).congr_deriv ?_
        have hdecomp : ((c_ϕ, c_θ) : ℝ × ℝ) = c_ϕ • (1, 0) + c_θ • (0, 1) := by ext <;> simp
        rw [hdecomp, map_add, map_smul, map_smul, hF2_fderiv1, hF2_fderiv2]
        dsimp [X_lin]; ring
      have hsh : HasDerivAt (fun r : ℝ => r - τ) 1 τ :=
        (hasDerivAt_id' τ).sub_const τ
      have hd_sh : HasDerivAt ((fun h : ℝ => F2 (h * c_ϕ, h * c_θ)) ∘ (fun r : ℝ => r - τ))
          (X_lin q_τ μ) τ := by
        have hcomp := HasDerivAt.scomp τ (by rw [sub_self]; exact hd_h0) hsh
        exact hcomp.congr_deriv (one_smul ℝ _)
      have hfn_r : ((fun h : ℝ => F2 (h * c_ϕ, h * c_θ)) ∘ (fun r : ℝ => r - τ)) =
          fun r : ℝ => η r μ := by
        ext r; dsimp [Function.comp]
        have hrw : r = τ + (r - τ) := by ring
        conv_rhs => rw [hrw, hadd_η (r - τ)]
      rwa [hfn_r] at hd_sh
    -- Connectedness / `sSup` continuation of `η = ζ` on `[0, 1]`
    have hη_cont : ContinuousOn η (Set.Icc (0 : ℝ) 1) :=
      continuousOn_pi.mpr fun μ τ _ => (hη_hd τ μ).continuousAt.continuousWithinAt
    have hζ_cont : ContinuousOn ζ (Set.Icc (0 : ℝ) 1) := by
      have hseg_cont : Continuous z_seg := by
        rw [continuous_pi_iff]; intro ν; fin_cases ν
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const.add (continuous_id.mul continuous_const)
        · exact continuous_const.add (continuous_id.mul continuous_const)
      exact hΨ_cd.continuousOn.comp hseg_cont.continuousOn hz_seg_Uz
    let S_τ : Set ℝ := {T ∈ Set.Icc (0 : ℝ) 1 | ∀ τ ∈ Set.Icc (0 : ℝ) T, η τ = ζ τ}
    have h0_Sτ : (0 : ℝ) ∈ S_τ := by
      refine ⟨⟨le_rfl, zero_le_one⟩, fun τ hτ => ?_⟩
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0
      have hsf0 : stationaryFlow4 0 p₀' = p₀' := by
        ext ν; refine Fin.cases ?_ ?_ ν <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      have hseg0 : z_seg 0 = z₀ := by ext ν; fin_cases ν <;> simp [z_seg]
      dsimp [η, ζ]
      rw [zero_mul, zero_mul, hsf0, hpflow.flow_zero _ hp₀_UH, hseg0]
    have hSτ_bdd : BddAbove S_τ := ⟨1, fun _ hT => hT.1.2⟩
    let T_star : ℝ := sSup S_τ
    have hT_star_cc : T_star ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_csSup hSτ_bdd h0_Sτ, csSup_le ⟨0, h0_Sτ⟩ fun _ hT => hT.1.2⟩
    have hagree_star : ∀ τ ∈ Set.Icc (0 : ℝ) T_star, η τ = ζ τ := by
      intro τ hτ
      rcases lt_or_eq_of_le hτ.2 with hlt | rfl
      · obtain ⟨T', hT'_S, hτ_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0_Sτ⟩ hlt
        exact hT'_S.2 τ ⟨hτ.1, le_of_lt hτ_lt⟩
      · by_cases hpos : T_star = 0
        · have hT0 : T_star = 0 := hpos
          rw [hT0]
          exact h0_Sτ.2 0 ⟨le_rfl, le_rfl⟩
        · have hT_pos : 0 < T_star := lt_of_le_of_ne hT_star_cc.1 (Ne.symm hpos)
          have heq_lt : ∀ r ∈ Set.Ico (0 : ℝ) T_star, η r = ζ r := by
            intro r hr
            obtain ⟨T', hT'_S, hr_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0_Sτ⟩ hr.2
            exact hT'_S.2 r ⟨hr.1, le_of_lt hr_lt⟩
          ext μ
          by_contra hne_μ
          have hε_pos : 0 < |η T_star μ - ζ T_star μ| := abs_pos.mpr (sub_ne_zero.mpr hne_μ)
          have hdiff_cont : ContinuousWithinAt (fun r => η r μ - ζ r μ) (Set.Icc (0 : ℝ) 1) T_star :=
            (((continuous_apply μ).comp_continuousOn hη_cont).sub
              ((continuous_apply μ).comp_continuousOn hζ_cont)) T_star hT_star_cc
          obtain ⟨δ₀, hδ₀_pos, hδ₀_close⟩ := Metric.continuousWithinAt_iff.mp hdiff_cont _ hε_pos
          let r₀ : ℝ := max 0 (T_star - δ₀ / 2)
          have hr₀_Ico : r₀ ∈ Set.Ico (0 : ℝ) T_star := by
            refine ⟨le_max_left 0 _, max_lt hT_pos ?_⟩
            linarith
          have hr₀_Icc : r₀ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨hr₀_Ico.1, le_trans (le_of_lt hr₀_Ico.2) hT_star_cc.2⟩
          have hr₀_dist : dist r₀ T_star < δ₀ := by
            rw [Real.dist_eq, abs_lt]
            constructor
            · have : T_star - δ₀ / 2 ≤ r₀ := le_max_right 0 _
              linarith
            · linarith [hr₀_Ico.2]
          have hcl := hδ₀_close hr₀_Icc hr₀_dist
          rw [Real.dist_eq, heq_lt r₀ hr₀_Ico, sub_self, zero_sub, abs_neg] at hcl
          exact lt_irrefl _ hcl
    have hT_eq_one : T_star = 1 := by
      by_contra hne1
      have hT_lt1 : T_star < 1 := lt_of_le_of_ne hT_star_cc.2 hne1
      have hζ_T_UH : ζ T_star ∈ U_H := by
        rw [← hagree_star T_star ⟨hT_star_cc.1, le_rfl⟩]; exact hη_UH T_star
      obtain ⟨ε_U, hε_U_pos, hball_UH⟩ := Metric.isOpen_iff.mp hUH_open (ζ T_star) hζ_T_UH
      obtain ⟨δ₀, hδ₀_pos, hδ₀_ζ⟩ :=
        Metric.continuousWithinAt_iff.mp (hζ_cont T_star hT_star_cc) ε_U hε_U_pos
      let δ : ℝ := min (1 - T_star) (δ₀ / 2)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hT_lt1) (half_pos hδ₀_pos)
      have hTδ_le1 : T_star + δ ≤ 1 := by
        have : δ ≤ 1 - T_star := min_le_left _ _; linarith
      have hζ_UH_ext : ∀ τ ∈ Icc 0 (T_star + δ), ζ τ ∈ U_H := by
        intro τ hτ
        rcases le_or_gt τ T_star with hle | hgt
        · rw [← hagree_star τ ⟨hτ.1, hle⟩]; exact hη_UH τ
        · refine hball_UH (hδ₀_ζ ⟨hτ.1, hτ.2.trans hTδ_le1⟩ ?_)
          rw [Real.dist_eq, abs_lt]
          have hδ_le : δ ≤ δ₀ / 2 := min_le_right _ _
          constructor <;> linarith [hτ.2]
      have hseg_sub : ∀ τ ∈ Icc 0 (T_star + δ), z_seg τ ∈ U_sub := fun τ hτ =>
        ⟨hz_seg_Uz τ ⟨hτ.1, hτ.2.trans hTδ_le1⟩, hζ_UH_ext τ hτ⟩
      have hseg_hd : ∀ τ : ℝ, ∀ ν : Fin 4,
          HasDerivAt (fun r => z_seg r ν)
            ((![0, 0, z₁ 2 - z₀ 2, z₁ 3 - z₀ 3] : Vec4) ν) τ := by
        intro τ ν
        fin_cases ν
        · exact hasDerivAt_const τ (z₀ 0)
        · exact hasDerivAt_const τ (z₀ 1)
        · change HasDerivAt (fun r => z₀ 2 + r * (z₁ 2 - z₀ 2)) (z₁ 2 - z₀ 2) τ
          simpa using ((hasDerivAt_id' τ).mul_const (z₁ 2 - z₀ 2)).const_add (z₀ 2)
        · change HasDerivAt (fun r => z₀ 3 + r * (z₁ 3 - z₀ 3)) (z₁ 3 - z₀ 3) τ
          simpa using ((hasDerivAt_id' τ).mul_const (z₁ 3 - z₀ 3)).const_add (z₀ 3)
      have hseg0 : z_seg 0 = z₀ := by ext ν; fin_cases ν <;> simp [z_seg]
      have hba_const : ∀ τ ∈ Icc 0 (T_star + δ),
          b_fn (z_seg τ) = b₀ ∧ a_fn (z_seg τ) = a₀ := by
        have hconst_aux : ∀ (g_fn : Vec4 → ℝ),
            ContDiffOn ℝ (⊤ : ℕ∞) g_fn U_sub →
            (∀ y ∈ U_sub, pderiv4 2 g_fn y = 0) →
            (∀ y ∈ U_sub, pderiv4 3 g_fn y = 0) →
            ∀ τ ∈ Icc 0 (T_star + δ), g_fn (z_seg τ) = g_fn z₀ := by
          intro g_fn hg_cd hp2 hp3 τ hτ
          have hgd : ∀ r ∈ Icc 0 (T_star + δ), HasDerivAt (fun s => g_fn (z_seg s)) 0 r := by
            intro r hr
            have hy : z_seg r ∈ U_sub := hseg_sub r hr
            have hd_y : DifferentiableAt ℝ g_fn (z_seg r) :=
              ((hg_cd.contDiffAt (hUsub_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
            refine (hasDerivAt_comp_vec4 hd_y (hseg_hd r)).congr_deriv ?_
            unfold dirDeriv4
            simp [Fin.sum_univ_four, hp2 _ hy, hp3 _ hy]
          rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
          · rw [hseg0]
          · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => g_fn (z_seg s))
              (fun _ => (0 : ℝ)) hτ_pos
              (fun r hr => (hgd r ⟨hr.1, hr.2.trans hτ.2⟩).continuousAt.continuousWithinAt)
              (fun r hr => hgd r ⟨le_of_lt hr.1, le_of_lt (hr.2.trans_le hτ.2)⟩)
            rw [sub_zero] at hslope
            have h0 := (div_eq_iff (ne_of_gt hτ_pos)).mp hslope.symm
            rw [zero_mul, sub_eq_zero, hseg0] at h0
            exact h0
        intro τ hτ
        exact ⟨hconst_aux b_fn (hZ_pb_cd 2) (fun y hy => hp2_Z_pb y hy 2) hp3_b τ hτ,
               hconst_aux a_fn (hZ_pb_cd 3) (fun y hy => hp2_Z_pb y hy 3) hp3_a τ hτ⟩
      have hζ_hd : ∀ τ ∈ Icc 0 (T_star + δ), ∀ μ : Fin 4,
          HasDerivAt (fun r => ζ r μ) (X_lin (ζ τ) μ) τ := by
        intro τ hτ μ
        have hy : z_seg τ ∈ U_sub := hseg_sub τ hτ
        have hΨμ_d : DifferentiableAt ℝ (fun w => Ψ_chart w μ) (z_seg τ) :=
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΨ_cd).contDiffAt
            (hUz_open.mem_nhds hy.1) |>.of_le (by simp)).differentiableAt one_ne_zero
        refine (hasDerivAt_comp_vec4 hΨμ_d (hseg_hd τ)).congr_deriv ?_
        obtain ⟨hb_eq, ha_eq⟩ := hba_const τ hτ
        have hcϕ_a : c_ϕ * a₀ = z₁ 3 - z₀ 3 := div_mul_cancel₀ _ ha₀_ne
        have hcθ_b : c_θ + c_ϕ * b₀ = z₁ 2 - z₀ 2 := by dsimp [c_θ]; ring
        have hvel_eq : (![0, 0, z₁ 2 - z₀ 2, z₁ 3 - z₀ 3] : Vec4) =
            c_θ • basisVec4 2 + c_ϕ • Z_pb (z_seg τ) := by
          ext ν
          fin_cases ν
          · simp [basisVec4_apply, hZ_pb_0 _ hy]
          · simp [basisVec4_apply, hZ_pb_1 _ hy]
          · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4_apply, ↓reduceIte]
            change z₁ 2 - z₀ 2 = c_θ * 1 + c_ϕ * b_fn (z_seg τ)
            rw [hb_eq]; linarith only [hcθ_b]
          · simp only [Fin.reduceFinMk, Matrix.cons_val_three, Nat.succ_eq_add_one, Nat.reduceAdd,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
            change z₁ 3 - z₀ 3 = c_θ * 0 + c_ϕ * a_fn (z_seg τ)
            rw [ha_eq]; linarith only [hcϕ_a]
        have hT_col := hjac_col2 (z_seg τ) hy.1 μ
        have hZ_col := congr_fun (hZ_push (z_seg τ) hy) μ
        unfold dirDeriv4
        have hmul_eq :
            (∑ ν : Fin 4, (![0, 0, z₁ 2 - z₀ 2, z₁ 3 - z₀ 3] : Vec4) ν *
              pderiv4 ν (fun w => Ψ_chart w μ) (z_seg τ)) =
            (jacobianMat4 Ψ_chart (z_seg τ)).mulVec ![0, 0, z₁ 2 - z₀ 2, z₁ 3 - z₀ 3] μ := by
          unfold jacobianMat4
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four]; ring
        rw [hmul_eq, hvel_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        have hJb2 : (jacobianMat4 Ψ_chart (z_seg τ)).mulVec (basisVec4 2) μ =
            stationaryVec4 (ζ τ) μ := by
          rw [← hT_col]; simp [Matrix.mulVec, dotProduct, basisVec4_apply]
        simp only [Pi.add_apply, Pi.smul_apply, hJb2, ← hZ_col]
        rfl
      have heq_ext := ode_unique_on_Icc hUH_open (hX_lin_cd.of_le (by simp))
        (a := 0) (b := T_star + δ) (t₀ := 0)
        ⟨le_rfl, by linarith [hT_star_cc.1]⟩
        (fun τ _ => hη_UH τ) hζ_UH_ext
        (fun τ _ μ => hη_hd τ μ) hζ_hd (h0_Sτ.2 0 ⟨le_rfl, le_rfl⟩)
      have hmem_S : T_star + δ ∈ S_τ :=
        ⟨⟨by linarith [hT_star_cc.1], hTδ_le1⟩, heq_ext⟩
      have hle_star : T_star + δ ≤ T_star := le_csSup hSτ_bdd hmem_S
      linarith
    have hseg1 : z_seg 1 = z₁ := by
      ext ν; fin_cases ν <;> simp [z_seg, hx0_eq, hx1_eq]
    have h1_eq := hagree_star 1 ⟨zero_le_one, by rw [hT_eq_one]⟩
    dsimp [ζ] at h1_eq
    rw [hseg1] at h1_eq
    rw [← h1_eq]; exact hη_UH 1
  -- 1. `IsOpen O` and product domain characterization `(5.12)`
  let ι2 : Vec2 → Vec4 := fun x => ![x 0, x 1, 0, 0]
  have hι2_cont : Continuous ι2 := by
    rw [continuous_pi_iff]; intro ν; fin_cases ν
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
    · exact continuous_const
  have hbox2_open : IsOpen (flatBox2 δ_x) :=
    (isOpen_lt (continuous_apply 0).abs continuous_const).inter
      (isOpen_lt (continuous_apply 1).abs continuous_const)
  have hι2_maps : MapsTo ι2 (flatBox2 δ_x) U_z := fun x hx =>
    ⟨hx.1, hx.2, by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
  have hO_open : IsOpen O := by
    have h1 : IsOpen {x ∈ flatBox2 δ_x | Ψ_chart (ι2 x) ∈ U_H} :=
      (hΨ_cd.continuousOn.comp hι2_cont.continuousOn hι2_maps).isOpen_inter_preimage
        hbox2_open hUH_open
    have h2 : O = {x ∈ flatBox2 δ_x | Ψ_chart (ι2 x) ∈ U_H} ∩ {x : Vec2 | 0 < x 0} := by
      ext x; simp only [O, ι2, Set.mem_inter_iff]; exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    rw [h2]
    exact h1.inter (isOpen_lt continuous_const (continuous_apply 0))
  have hprod_iff : ∀ z ∈ U_z, 0 < z 0 → (Ψ_chart z ∈ U_H ↔ ![z 0, z 1] ∈ O) := by
    intro z hz hz0_pos
    have hz00_Uz : (![z 0, z 1, 0, 0] : Vec4) ∈ U_z :=
      ⟨hz.1, hz.2.1, by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
    constructor
    · intro hp_UH
      exact ⟨⟨hz.1, hz.2.1⟩, hz0_pos,
        hprod_step z ![z 0, z 1, 0, 0] hz hz00_Uz rfl rfl hz0_pos hp_UH⟩
    · intro hx_O
      exact hprod_step ![z 0, z 1, 0, 0] z hz00_Uz hz rfl rfl hz0_pos hx_O.2.2
  -- 2. Frontier characterization `spatialProj4 (Ψ_chart z) ∈ frontier H ↔ ![z 0, z 1] ∈ closure O \ O`
  have hWloc_open : IsOpen (V_q ∩ S.openErgoregion3) :=
    hVq_open.inter S.isOpen_openErgoregion3
  have hWloc_compl : ∀ q' ∈ V_q ∩ S.openErgoregion3, q' ∈ extDomain3 S P H ↔ q' ∉ H := by
    intro q' hq'
    constructor
    · intro hq'_ext hq'_H
      rcases hq'_ext with hcp | ⟨⟨_, hnotH⟩, _⟩
      · exact (hfam.H_sub_H0 hq'_H).2 hcp
      · exact hnotH hq'_H
    · intro hnotH
      exact Or.inr ⟨⟨⟨⟨hq'.2.1, le_of_lt hq'.2.2⟩,
        fun hcm => (hVq_sub hq'.1).2 (subset_closure hcm)⟩, hnotH⟩, hq'.2⟩
  have hUz_pos_erg : ∀ y ∈ U_z, 0 < y 0 →
      spatialProj4 (Ψ_chart y) ∈ V_q ∩ S.openErgoregion3 := by
    intro y hy hy0
    have hp_Up : Ψ_chart y ∈ U_p := hmaps_Ψ hy
    have hq_Vq : spatialProj4 (Ψ_chart y) ∈ V_q := hp_Up
    have hq_Q : spatialProj4 (Ψ_chart y) ∈ S.Q := hVq_Q hq_Vq
    have hq_Ω : spatialProj4 (Ψ_chart y) ∈ S.Ω₃ := S.Q_sub_Ω₃ hq_Q
    refine ⟨hq_Vq, hq_Q, ?_⟩
    rw [← S.killingNorm_stationary_spacetimePoint4_eq hq_Ω (Ψ_chart y 0),
        spacetimePoint4_eta, ← hΞ0_eq _ hp_Up, hleft y hy]
    exact hy0
  have hfrontier_iff : ∀ z ∈ U_z, 0 < z 0 →
      (spatialProj4 (Ψ_chart z) ∈ frontier H ↔ ![z 0, z 1] ∈ closure O \ O) := by
    intro z hz hz0_pos
    let p : Vec4 := Ψ_chart z
    let q : Vec3 := spatialProj4 p
    have hq_Wloc : q ∈ V_q ∩ S.openErgoregion3 := hUz_pos_erg z hz hz0_pos
    have hH_closed : IsClosed H := hfam.H_compact.isClosed
    let π2 : Vec4 → Vec2 := fun y => ![y 0, y 1]
    have hπ2_cont : Continuous π2 := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact continuous_apply 0
      · exact continuous_apply 1
    constructor
    · intro hq_fr
      have hq_H : q ∈ H := by
        rw [frontier, hH_closed.closure_eq] at hq_fr; exact hq_fr.1
      have hnot_O : ![z 0, z 1] ∉ O := by
        intro hx_O
        have hp_UH : p ∈ U_H := (hprod_iff z hz hz0_pos).mpr hx_O
        exact (hWloc_compl q hq_Wloc).mp hp_UH hq_H
      refine ⟨Metric.mem_closure_iff.mpr fun ε hε => ?_, hnot_O⟩
      let fq : Vec3 → Vec2 := fun q' => π2 (Ξ_chart (spacetimePoint4 (p 0) q'))
      have hp_Up : p ∈ U_p := hmaps_Ψ hz
      have hsp_cont : Continuous (spacetimePoint4 (p 0)) :=
        contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)
      have hsp_q : spacetimePoint4 (p 0) q = p := spacetimePoint4_eta p
      have hfq_cont : ContinuousAt fq q := by
        have hΞ_at : ContinuousAt Ξ_chart (spacetimePoint4 (p 0) q) := by
          rw [hsp_q]; exact hΞ_cd.continuousOn.continuousAt (hUp_open.mem_nhds hp_Up)
        exact hπ2_cont.continuousAt.comp (hΞ_at.comp hsp_cont.continuousAt)
      have hfq_q : fq q = ![z 0, z 1] := by
        dsimp [fq, π2]; rw [hsp_q, hleft z hz]
      obtain ⟨δ_q, hδ_q_pos, hδ_q_close⟩ := Metric.continuousAt_iff.mp hfq_cont ε hε
      obtain ⟨δ_w, hδ_w_pos, hball_Wloc⟩ := Metric.isOpen_iff.mp hWloc_open q hq_Wloc
      let r_q : ℝ := min δ_q δ_w
      have hr_q_pos : 0 < r_q := lt_min hδ_q_pos hδ_w_pos
      have hnot_int : q ∉ interior H := hq_fr.2
      have hnot_sub : ¬ (Metric.ball q r_q ⊆ H) := by
        intro hsub
        exact hnot_int (mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (Metric.ball_mem_nhds q hr_q_pos) hsub))
      obtain ⟨q', hq'_ball, hq'_notH⟩ := Set.not_subset.mp hnot_sub
      have hq'_Wloc : q' ∈ V_q ∩ S.openErgoregion3 :=
        hball_Wloc (Metric.mem_ball.mpr
          (lt_of_lt_of_le (Metric.mem_ball.mp hq'_ball) (min_le_right _ _)))
      have hq'_ext : q' ∈ extDomain3 S P H := (hWloc_compl q' hq'_Wloc).mpr hq'_notH
      let p' : Vec4 := spacetimePoint4 (p 0) q'
      have hp'_Up : p' ∈ U_p := by
        show spatialProj4 p' ∈ V_q; rw [spatialProj4_spacetimePoint4]; exact hq'_Wloc.1
      have hp'_UH : p' ∈ U_H := by
        show spatialProj4 p' ∈ extDomain3 S P H; rw [spatialProj4_spacetimePoint4]; exact hq'_ext
      let z' : Vec4 := Ξ_chart p'
      have hz'_Uz : z' ∈ U_z := hmaps_Ξ hp'_Up
      have hz'0_pos : 0 < z' 0 := by
        dsimp [z', p']
        rw [hΞ0_eq (spacetimePoint4 (p 0) q') hp'_Up]
        have hq'_Ω : q' ∈ S.Ω₃ := S.Q_sub_Ω₃ hq'_Wloc.2.1
        rw [S.killingNorm_stationary_spacetimePoint4_eq hq'_Ω (p 0)]
        exact hq'_Wloc.2.2
      have hp'_eq : Ψ_chart z' = p' := hright p' hp'_Up
      have hx'_O : ![z' 0, z' 1] ∈ O :=
        (hprod_iff z' hz'_Uz hz'0_pos).mp (by rw [hp'_eq]; exact hp'_UH)
      refine ⟨fq q', hx'_O, ?_⟩
      rw [← hfq_q, dist_comm]
      exact hδ_q_close (lt_of_lt_of_le (Metric.mem_ball.mp hq'_ball) (min_le_left _ _))
    · intro hx_cl
      have hq_not_ext : q ∉ extDomain3 S P H := by
        intro hq_ext
        exact hx_cl.2 ((hprod_iff z hz hz0_pos).mp hq_ext)
      have hq_H : q ∈ H := by
        by_contra hnotH
        exact hq_not_ext ((hWloc_compl q hq_Wloc).mpr hnotH)
      refine ⟨subset_closure hq_H, ?_⟩
      intro hq_int
      let ι_z : Vec2 → Vec4 := fun x => ![x 0, x 1, z 2, z 3]
      have hι_z_cont : Continuous ι_z := by
        rw [continuous_pi_iff]; intro ν; fin_cases ν
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_const
        · exact continuous_const
      have hι_z_maps : MapsTo ι_z (flatBox2 δ_x) U_z := fun x hx =>
        ⟨hx.1, hx.2, hz.2.2⟩
      have hι_z_self : ι_z ![z 0, z 1] = z := by ext ν; fin_cases ν <;> rfl
      let gx : Vec2 → Vec3 := fun x => spatialProj4 (Ψ_chart (ι_z x))
      have hsp4_cont : Continuous spatialProj4 := by
        rw [continuous_pi_iff]; intro i; exact continuous_apply i.succ
      have hgx_cont : ContinuousAt gx ![z 0, z 1] := by
        have hΨ_at : ContinuousAt Ψ_chart (ι_z ![z 0, z 1]) := by
          rw [hι_z_self]; exact hΨ_cd.continuousOn.continuousAt (hUz_open.mem_nhds hz)
        exact hsp4_cont.continuousAt.comp (hΨ_at.comp hι_z_cont.continuousAt)
      have hgx_self : gx ![z 0, z 1] ∈ interior H := by
        dsimp [gx]; rw [hι_z_self]; exact hq_int
      obtain ⟨ε_h, hε_h_pos, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior _ hgx_self
      obtain ⟨δ_x', hδ_x'_pos, hδ_x'_gx⟩ := Metric.continuousAt_iff.mp hgx_cont ε_h hε_h_pos
      obtain ⟨x', hx'_O, hx'_dist⟩ := Metric.mem_closure_iff.mp hx_cl.1 δ_x' hδ_x'_pos
      have hx'_dist' : dist x' ![z 0, z 1] < δ_x' := by rwa [dist_comm]
      have hgx'_H : gx x' ∈ H := interior_subset (hball_int (hδ_x'_gx hx'_dist'))
      have hz'_Uz : ι_z x' ∈ U_z := hι_z_maps hx'_O.1
      have hz'0_pos : 0 < (ι_z x') 0 := hx'_O.2.1
      have hp'_UH : Ψ_chart (ι_z x') ∈ U_H :=
        (hprod_iff (ι_z x') hz'_Uz hz'0_pos).mpr hx'_O
      have hq'_Wloc : gx x' ∈ V_q ∩ S.openErgoregion3 := hUz_pos_erg (ι_z x') hz'_Uz hz'0_pos
      exact (hWloc_compl (gx x') hq'_Wloc).mp hp'_UH hgx'_H
  -- 3. Killing & Papapetrou–Carter circularity identities on `U_O = {z ∈ U_z | ![z 0, z 1] ∈ O}`
  --    and continuous extension to `{z ∈ U_z | ![z 0, z 1] ∈ closure O}`
  let U_O : Set Vec4 := {z ∈ U_z | ![z 0, z 1] ∈ O}
  have hUO_open : IsOpen U_O := by
    have hπ2_c : Continuous (fun z : Vec4 => (![z 0, z 1] : Vec2)) := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact continuous_apply 0
      · exact continuous_apply 1
    exact hUz_open.inter (hO_open.preimage hπ2_c)
  have hUO_sub : U_O ⊆ U_sub := fun z hz =>
    ⟨hz.1, (hprod_iff z hz.1 hz.2.2.1).mpr hz.2⟩
  have hUO_fiber : ∀ z ∈ U_O, ∀ θ' ϕ' : ℝ, |ϕ'| < δ_ϕ → ![z 0, z 1, θ', ϕ'] ∈ U_O :=
    fun z hz _ _ hϕ' => ⟨⟨hz.1.1, hz.1.2.1, hϕ'⟩, hz.2⟩
  -- Killing components `(3, horizIdx4 i)`, `(2, horizIdx4 i)`, and `(horizIdx4 i, horizIdx4 j)` on `U_sub`
  have hgs_Uz : ∀ z ∈ U_z, ∀ a b : Fin 4, g_pb z a b = g_pb z b a := fun z hz a b => by
    have := congr_fun (congr_fun (hdet_symm_neg z hz).2.1 b) a
    simpa [Matrix.transpose_apply] using this
  have hω_cd : ∀ i : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => flatOmegaTheta4 g_pb z i) U_z ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => flatOmegaPhi4 g_pb z i) U_z := fun i =>
    ⟨hg_pb_cd 3 (horizIdx4 i),
     (hg_pb_cd 2 (horizIdx4 i)).sub ((contDiff_coord4 0).contDiffOn.mul (hg_pb_cd 3 (horizIdx4 i)))⟩
  have hσ_cd : ∀ i j : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => flatSigmaMat2 g_pb z i j) U_z := fun i j => by
    unfold flatSigmaMat2
    simp only [Matrix.of_apply]
    exact (((hg_pb_cd (horizIdx4 i) (horizIdx4 j)).sub
      (((contDiff_coord4 0).contDiffOn.mul (hω_cd i).1).mul (hω_cd j).1)).sub
      ((hω_cd i).1.mul (hω_cd j).2)).sub
      ((hω_cd i).2.mul (hω_cd j).1)
  have hkill_3i : ∀ z ∈ U_sub, ∀ i : Fin 2,
      a_fn z * pderiv4 3 (fun y => flatOmegaTheta4 g_pb y i) z = -pderiv4 (horizIdx4 i) b_fn z := by
    intro z hz i
    have hk := hZ_pb_kill z hz 3 (horizIdx4 i)
    unfold lieDerivMetric4 at hk
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_block z hz.1
    change g_pb z 2 2 = z 0 at h22
    change g_pb z 2 3 = 1 at h23
    change g_pb z 3 2 = 1 at h32
    change g_pb z 3 3 = 0 at h33
    simp only [Fin.sum_univ_four, hZ_pb_0 z hz, hZ_pb_1 z hz, hp2_g_pb z hz.1,
      (hp01_Z_pb_zero z hz 3).1, (hp01_Z_pb_zero z hz 3).2,
      (hp01_Z_pb_zero z hz (horizIdx4 i)).1, (hp01_Z_pb_zero z hz (horizIdx4 i)).2,
      show pderiv4 3 (fun y => Z_pb y 2) z = 0 from hp3_b z hz,
      show pderiv4 3 (fun y => Z_pb y 3) z = 0 from hp3_a z hz, h32, h33] at hk
    dsimp [a_fn, b_fn, flatOmegaTheta4] at hk ⊢
    linarith only [hk]
  have hkill_2i : ∀ z ∈ U_sub, ∀ i : Fin 2,
      a_fn z * pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z = -pderiv4 (horizIdx4 i) a_fn z := by
    intro z hz i
    have hk := hZ_pb_kill z hz 2 (horizIdx4 i)
    unfold lieDerivMetric4 at hk
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_block z hz.1
    change g_pb z 2 2 = z 0 at h22
    change g_pb z 2 3 = 1 at h23
    change g_pb z 3 2 = 1 at h32
    change g_pb z 3 3 = 0 at h33
    simp only [Fin.sum_univ_four, hZ_pb_0 z hz, hZ_pb_1 z hz, hp2_g_pb z hz.1,
      (hp01_Z_pb_zero z hz 2).1, (hp01_Z_pb_zero z hz 2).2,
      (hp01_Z_pb_zero z hz (horizIdx4 i)).1, (hp01_Z_pb_zero z hz (horizIdx4 i)).2,
      hp2_Z_pb z hz 2, hp2_Z_pb z hz 3, h22, h23] at hk
    have hp3_ωϕ : pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z =
        pderiv4 3 (fun y => g_pb y 2 (horizIdx4 i)) z -
        z 0 * pderiv4 3 (fun y => flatOmegaTheta4 g_pb y i) z := by
      unfold flatOmegaPhi4
      have hd2 : DifferentiableAt ℝ (fun y => g_pb y 2 (horizIdx4 i)) z :=
        (((hg_pb_cd 2 (horizIdx4 i)).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hd3 : DifferentiableAt ℝ (fun y => g_pb y 3 (horizIdx4 i)) z :=
        (((hg_pb_cd 3 (horizIdx4 i)).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
          (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_sub hd2 ((differentiableAt_coord4 0 z).fun_mul hd3) 3,
          pderiv4_mul (differentiableAt_coord4 0 z) hd3 3, pderiv4_coord 3 0 z]
      simp [flatOmegaTheta4]
    have hk3 := hkill_3i z hz i
    dsimp [a_fn, b_fn] at hk hk3 ⊢
    rw [hp3_ωϕ]
    linear_combination hk - z 0 * hk3
  have hkill_ij : ∀ z ∈ U_sub, ∀ i j : Fin 2,
      a_fn z * pderiv4 3 (fun y => flatSigmaMat2 g_pb y i j) z = 0 := by
    intro z hz i j
    have hk := hZ_pb_kill z hz (horizIdx4 i) (horizIdx4 j)
    unfold lieDerivMetric4 at hk
    simp only [Fin.sum_univ_four, hZ_pb_0 z hz, hZ_pb_1 z hz, hp2_g_pb z hz.1,
      (hp01_Z_pb_zero z hz (horizIdx4 i)).1, (hp01_Z_pb_zero z hz (horizIdx4 i)).2,
      (hp01_Z_pb_zero z hz (horizIdx4 j)).1, (hp01_Z_pb_zero z hz (horizIdx4 j)).2] at hk
    have hd_gij : DifferentiableAt ℝ (fun y => g_pb y (horizIdx4 i) (horizIdx4 j)) z :=
      (((hg_pb_cd (horizIdx4 i) (horizIdx4 j)).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_θi : DifferentiableAt ℝ (fun y => flatOmegaTheta4 g_pb y i) z :=
      ((((hω_cd i).1).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_θj : DifferentiableAt ℝ (fun y => flatOmegaTheta4 g_pb y j) z :=
      ((((hω_cd j).1).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ϕi : DifferentiableAt ℝ (fun y => flatOmegaPhi4 g_pb y i) z :=
      ((((hω_cd i).2).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ϕj : DifferentiableAt ℝ (fun y => flatOmegaPhi4 g_pb y j) z :=
      ((((hω_cd j).2).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp3_σ : pderiv4 3 (fun y => flatSigmaMat2 g_pb y i j) z =
        pderiv4 3 (fun y => g_pb y (horizIdx4 i) (horizIdx4 j)) z -
        z 0 * (pderiv4 3 (fun y => flatOmegaTheta4 g_pb y i) z * flatOmegaTheta4 g_pb z j +
               flatOmegaTheta4 g_pb z i * pderiv4 3 (fun y => flatOmegaTheta4 g_pb y j) z) -
        (pderiv4 3 (fun y => flatOmegaTheta4 g_pb y i) z * flatOmegaPhi4 g_pb z j +
         flatOmegaTheta4 g_pb z i * pderiv4 3 (fun y => flatOmegaPhi4 g_pb y j) z) -
        (pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z * flatOmegaTheta4 g_pb z j +
         flatOmegaPhi4 g_pb z i * pderiv4 3 (fun y => flatOmegaTheta4 g_pb y j) z) := by
      have hfn : (fun y => flatSigmaMat2 g_pb y i j) = fun y =>
          g_pb y (horizIdx4 i) (horizIdx4 j) -
          y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
          flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
          flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j := rfl
      rw [hfn,
          pderiv4_sub ((hd_gij.fun_sub (((differentiableAt_coord4 0 z).fun_mul hd_θi).fun_mul hd_θj)).fun_sub
            (hd_θi.fun_mul hd_ϕj)) (hd_ϕi.fun_mul hd_θj) 3,
          pderiv4_sub (hd_gij.fun_sub (((differentiableAt_coord4 0 z).fun_mul hd_θi).fun_mul hd_θj))
            (hd_θi.fun_mul hd_ϕj) 3,
          pderiv4_sub hd_gij (((differentiableAt_coord4 0 z).fun_mul hd_θi).fun_mul hd_θj) 3,
          pderiv4_mul ((differentiableAt_coord4 0 z).fun_mul hd_θi) hd_θj 3,
          pderiv4_mul (differentiableAt_coord4 0 z) hd_θi 3,
          pderiv4_mul hd_θi hd_ϕj 3, pderiv4_mul hd_ϕi hd_θj 3, pderiv4_coord 3 0 z]
      simp only [Fin.reduceEq, ↓reduceIte]; ring
    have hg_2j : g_pb z 2 (horizIdx4 j) = flatOmegaPhi4 g_pb z j + z 0 * flatOmegaTheta4 g_pb z j := by
      unfold flatOmegaPhi4 flatOmegaTheta4; ring
    have hg_3j : g_pb z 3 (horizIdx4 j) = flatOmegaTheta4 g_pb z j := rfl
    have hg_i2 : g_pb z (horizIdx4 i) 2 = flatOmegaPhi4 g_pb z i + z 0 * flatOmegaTheta4 g_pb z i := by
      rw [hgs_Uz z hz.1 (horizIdx4 i) 2]; unfold flatOmegaPhi4 flatOmegaTheta4; ring
    have hg_i3 : g_pb z (horizIdx4 i) 3 = flatOmegaTheta4 g_pb z i := by
      rw [hgs_Uz z hz.1 (horizIdx4 i) 3]; rfl
    rw [hg_2j, hg_3j, hg_i2, hg_i3] at hk
    have hk3i := hkill_3i z hz i
    have hk3j := hkill_3i z hz j
    have hk2i := hkill_2i z hz i
    have hk2j := hkill_2i z hz j
    dsimp [a_fn, b_fn] at hk hk3i hk3j hk2i hk2j ⊢
    rw [hp3_σ]
    linear_combination hk -
      (flatOmegaPhi4 g_pb z j + z 0 * flatOmegaTheta4 g_pb z j) * hk3i -
      flatOmegaTheta4 g_pb z j * hk2i -
      (flatOmegaPhi4 g_pb z i + z 0 * flatOmegaTheta4 g_pb z i) * hk3j -
      flatOmegaTheta4 g_pb z i * hk2j
  -- Fiber-constancy helper along `(θ, ϕ)` on `U_O`
  have hfiber_const_UO : ∀ (f_fn : Vec4 → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) f_fn U_sub →
      (∀ y ∈ U_O, pderiv4 2 f_fn y = 0) →
      (∀ y ∈ U_O, pderiv4 3 f_fn y = 0) →
      ∀ z ∈ U_O, f_fn z = f_fn ![z 0, z 1, 0, 0] := by
    intro f_fn hf_cd hp2 hp3 z hz
    let γ_f : ℝ → Vec4 := fun τ => ![z 0, z 1, τ * z 2, τ * z 3]
    have hγ_UO : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ_f τ ∈ U_O := by
      intro τ hτ
      refine hUO_fiber z hz (τ * z 2) (τ * z 3) ?_
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hτ.2) hz.1.2.2
    have hγ_hd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun r => f_fn (γ_f r)) 0 τ := by
      intro τ hτ
      have hy_UO : γ_f τ ∈ U_O := hγ_UO τ hτ
      have hy_sub : γ_f τ ∈ U_sub := hUO_sub hy_UO
      have hf_d : DifferentiableAt ℝ f_fn (γ_f τ) :=
        ((hf_cd.contDiffAt (hUsub_open.mem_nhds hy_sub)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hseg_d : ∀ ν : Fin 4,
          HasDerivAt (fun r => γ_f r ν) ((![0, 0, z 2, z 3] : Vec4) ν) τ := by
        intro ν; fin_cases ν
        · exact hasDerivAt_const τ (z 0)
        · exact hasDerivAt_const τ (z 1)
        · change HasDerivAt (fun r : ℝ => r * z 2) (z 2) τ
          exact ((hasDerivAt_id' τ).mul_const (z 2)).congr_deriv (one_mul _)
        · change HasDerivAt (fun r : ℝ => r * z 3) (z 3) τ
          exact ((hasDerivAt_id' τ).mul_const (z 3)).congr_deriv (one_mul _)
      refine (hasDerivAt_comp_vec4 hf_d hseg_d).congr_deriv ?_
      unfold dirDeriv4
      simp [Fin.sum_univ_four, hp2 _ hy_UO, hp3 _ hy_UO]
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => f_fn (γ_f r))
      (fun _ => (0 : ℝ)) zero_lt_one
      (fun τ hτ => (hγ_hd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => hγ_hd τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩)
    rw [sub_zero, div_one] at hslope
    have hγ1 : γ_f 1 = z := by ext ν; fin_cases ν <;> simp [γ_f]
    have hγ0 : γ_f 0 = ![z 0, z 1, 0, 0] := by ext ν; fin_cases ν <;> simp [γ_f]
    rw [hγ1, hγ0] at hslope
    linarith only [hslope]
  have hσ_eq_UO : ∀ z ∈ U_O, ∀ i j : Fin 2, flatSigmaMat2 g_pb z i j = σ₀ z i j := by
    intro z hz i j
    refine hfiber_const_UO (fun y => flatSigmaMat2 g_pb y i j)
      ((hσ_cd i j).mono fun _ hy => hy.1) ?_ ?_ z hz
    · intro y hy
      refine pderiv4_eq_zero_of_indep
        ((((hσ_cd i j).contDiffAt (hUz_open.mem_nhds hy.1)).of_le
          (by simp)).differentiableAt one_ne_zero) ?_
      intro s
      have hsh : y + s • basisVec4 2 = ![y 0, y 1, y 2 + s, y 3] := by
        ext ν; fin_cases ν <;> simp [basisVec4_apply]
      have hy_eta : (![y 0, y 1, y 2, y 3] : Vec4) = y := by ext ν; fin_cases ν <;> rfl
      have hth_eq : g_pb ![y 0, y 1, y 2 + s, y 3] = g_pb y := by
        rw [hg_theta_g y hy.1 (y 2 + s), ← hg_theta_g y hy.1 (y 2), hy_eta]
      have hentry : ∀ a b : Fin 4, g_pb ![y 0, y 1, y 2 + s, y 3] a b = g_pb y a b :=
        fun a b => congr_fun (congr_fun hth_eq a) b
      rw [hsh]
      unfold flatSigmaMat2 flatOmegaTheta4 flatOmegaPhi4
      simp only [Matrix.of_apply, Matrix.cons_val_zero, hentry]
    · intro y hy
      have ha_ne : a_fn y ≠ 0 := ha_ne_zero y (hUO_sub hy) hy.2.2.1
      exact (mul_eq_zero.mp (hkill_ij y (hUO_sub hy) i j)).resolve_left ha_ne
  have hp_σ_eq_UO : ∀ z ∈ U_O, ∀ μ : Fin 4, ∀ i j : Fin 2,
      pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z = pderiv4 μ (fun y => σ₀ y i j) z := by
    intro z hz μ i j
    have hev : (fun y => flatSigmaMat2 g_pb y i j) =ᶠ[𝓝 z] fun y => σ₀ y i j := by
      filter_upwards [hUO_open.mem_nhds hz] with y hy
      exact hσ_eq_UO y hy i j
    exact pderiv4_eq_of_eventuallyEq hev μ
  have hp3_ωϕ_UO : ∀ z ∈ U_O, ∀ i : Fin 2,
      pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z = -α_fn z i := by
    intro z hz i
    have ha_eq : ∀ y ∈ U_O, a_fn y = a_fn ![y 0, y 1, 0, 0] :=
      hfiber_const_UO a_fn (hZ_pb_cd 3)
        (fun y hy => hp2_Z_pb y (hUO_sub hy) 3)
        (fun y hy => hp3_a y (hUO_sub hy))
    let z00 : Vec4 := ![z 0, z 1, 0, 0]
    have hz00_UO : z00 ∈ U_O := hUO_fiber z hz 0 0 (by simpa using hδ_ϕ_pos)
    have ha_ne : a_fn z ≠ 0 := ha_ne_zero z (hUO_sub hz) hz.2.2.1
    have hpa_eq : pderiv4 (horizIdx4 i) a_fn z = pderiv4 (horizIdx4 i) a_fn z00 := by
      have hev_z : a_fn =ᶠ[𝓝 z] fun y => a_fn ![y 0, y 1, 0, 0] := by
        filter_upwards [hUO_open.mem_nhds hz] with y hy; exact ha_eq y hy
      have hev_0 : a_fn =ᶠ[𝓝 z00] fun y => a_fn ![y 0, y 1, 0, 0] := by
        filter_upwards [hUO_open.mem_nhds hz00_UO] with y hy; exact ha_eq y hy
      rw [pderiv4_eq_of_eventuallyEq hev_z (horizIdx4 i),
          pderiv4_eq_of_eventuallyEq hev_0 (horizIdx4 i)]
      let π00 : Vec4 → Vec4 := fun y => ![y 0, y 1, 0, 0]
      have hπ00_d1 : DifferentiableAt ℝ π00 z := by
        rw [differentiableAt_pi]; intro ν; fin_cases ν
        · exact differentiableAt_coord4 0 z
        · exact differentiableAt_coord4 1 z
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
      have hπ00_d2 : DifferentiableAt ℝ π00 z00 := by
        rw [differentiableAt_pi]; intro ν; fin_cases ν
        · exact differentiableAt_coord4 0 z00
        · exact differentiableAt_coord4 1 z00
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
      have ha_d0 : DifferentiableAt ℝ a_fn z00 :=
        (((hZ_pb_cd 3).contDiffAt (hUsub_open.mem_nhds (hUO_sub hz00_UO))).of_le
          (by simp)).differentiableAt one_ne_zero
      have hπ_z : π00 z = z00 := rfl
      have hπ_0 : π00 z00 = z00 := by ext ν; fin_cases ν <;> rfl
      have hJ_π : ∀ w : Vec4, jacobianMat4 π00 w = jacobianMat4 π00 z00 := by
        intro w; ext α β; unfold jacobianMat4; simp only [Matrix.of_apply]
        fin_cases α
        · simp [π00, pderiv4_coord]
        · simp [π00, pderiv4_coord]
        · simp [π00, pderiv4_const]
        · simp [π00, pderiv4_const]
      have hc1 := pderiv4_comp_vec4 (by rw [hπ_z]; exact ha_d0) hπ00_d1 (horizIdx4 i)
      have hc2 := pderiv4_comp_vec4 (by rw [hπ_0]; exact ha_d0) hπ00_d2 (horizIdx4 i)
      rw [hc1, hc2, hJ_π z, hπ_z, hπ_0]
    have hk_z := hkill_2i z (hUO_sub hz) i
    have hk_0 := hkill_2i z00 (hUO_sub hz00_UO) i
    rw [← ha_eq z hz, ← hpa_eq, ← hk_z] at hk_0
    have hmul_eq : a_fn z * pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z =
        a_fn z * (-α_fn z i) := by
      dsimp [α_fn, z00] at hk_0 ⊢
      linarith only [hk_0]
    exact mul_left_cancel₀ ha_ne hmul_eq
  -- Circularity identity `(5.16)` on `U_O`
  have hcurv_UO : ∀ z ∈ U_O,
      (pderiv4 0 (fun y => flatOmegaPhi4 g_pb y 1) z +
        flatOmegaPhi4 g_pb z 0 * α_fn z 1) -
      (pderiv4 1 (fun y => flatOmegaPhi4 g_pb y 0) z +
        flatOmegaPhi4 g_pb z 1 * α_fn z 0) = 0 := by
    intro z hz
    have hz_sub : z ∈ U_sub := hUO_sub hz
    let T_pb : VecField4 := fun _ => basisVec4 2
    have hT_push : ∀ y ∈ U_sub,
        stationaryVec4 (Ψ_chart y) = (jacobianMat4 Ψ_chart y).mulVec (T_pb y) := by
      intro y hy; ext μ
      rw [← hjac_col2 y hy.1 μ]
      simp [T_pb, Matrix.mulVec, dotProduct, basisVec4_apply]
    have hg_UH : IsSmoothLorentzianMetric4 S.g U_H :=
      { open_domain := hUH_open
        smooth := fun μ ν => (S.vacuum.smooth μ ν).mono fun _ hp => hWH_sub_Ω hp
        lorentzian := fun p hp => S.vacuum.lorentzian p (hWH_sub_Ω hp) }
    have hT_kill_UH : IsKillingField4 stationaryVec4 S.g U_H :=
      { smooth := fun μ => (S.stationary_killing.smooth μ).mono fun _ hp => hWH_sub_Ω hp
        killing := fun p hp => S.stationary_killing.killing p (hWH_sub_Ω hp) }
    obtain ⟨hpapT, hpapZ⟩ := hcirc (Ψ_chart z) hz_sub.2
    have hcT := papapetrouFourForm4_pullback_zero hUz_open hUsub_open (fun _ hy => hy.1)
      hg_UH hΨ_cd (g_pb := g_pb) rfl (fun _ hy => hy.2) hT_kill_UH hT_push hZ_push hT_push hz_sub hpapT
    have hcZ := papapetrouFourForm4_pullback_zero hUz_open hUsub_open (fun _ hy => hy.1)
      hg_UH hΨ_cd (g_pb := g_pb) rfl (fun _ hy => hy.2) hpflow.killing hT_push hZ_push hZ_push hz_sub hpapZ
    -- Express `covectorLower4 g_pb T_pb` and `covectorLower4 g_pb Z_pb` around `z`
    let ωθ0 : Vec4 → ℝ := fun y => flatOmegaTheta4 g_pb y 0
    let ωθ1 : Vec4 → ℝ := fun y => flatOmegaTheta4 g_pb y 1
    let ωϕ0 : Vec4 → ℝ := fun y => flatOmegaPhi4 g_pb y 0
    let ωϕ1 : Vec4 → ℝ := fun y => flatOmegaPhi4 g_pb y 1
    have hT_low_eq : ∀ y ∈ U_z,
        covectorLower4 g_pb T_pb y 0 = ωϕ0 y + y 0 * ωθ0 y ∧
        covectorLower4 g_pb T_pb y 1 = ωϕ1 y + y 0 * ωθ1 y ∧
        covectorLower4 g_pb T_pb y 2 = y 0 ∧
        covectorLower4 g_pb T_pb y 3 = 1 := by
      intro y hy
      obtain ⟨h22, _, h32, _⟩ := hfiber_g y hy
      have h02 := hgs_Uz y hy 0 2
      have h12 := hgs_Uz y hy 1 2
      unfold covectorLower4
      simp only [T_pb, Fin.sum_univ_four, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_zero, mul_one, add_zero, zero_add, h02, h12, h22, h32]
      dsimp [ωϕ0, ωϕ1, ωθ0, ωθ1, flatOmegaPhi4, flatOmegaTheta4]
      exact ⟨by ring, by ring, trivial, trivial⟩
    have hZ_low_eq : ∀ y ∈ U_sub,
        covectorLower4 g_pb Z_pb y 0 = (ωϕ0 y + y 0 * ωθ0 y) * b_fn y + ωθ0 y * a_fn y ∧
        covectorLower4 g_pb Z_pb y 1 = (ωϕ1 y + y 0 * ωθ1 y) * b_fn y + ωθ1 y * a_fn y ∧
        covectorLower4 g_pb Z_pb y 2 = y 0 * b_fn y + a_fn y ∧
        covectorLower4 g_pb Z_pb y 3 = b_fn y := by
      intro y hy
      obtain ⟨h22, h23, h32, h33⟩ := hfiber_g y hy.1
      have h02 := hgs_Uz y hy.1 0 2
      have h12 := hgs_Uz y hy.1 1 2
      have h03 := hgs_Uz y hy.1 0 3
      have h13 := hgs_Uz y hy.1 1 3
      unfold covectorLower4
      simp only [Fin.sum_univ_four, hZ_pb_0 y hy, hZ_pb_1 y hy, mul_zero, zero_add,
        h02, h12, h03, h13, h22, h23, h32, h33]
      dsimp [b_fn, a_fn, ωϕ0, ωϕ1, ωθ0, ωθ1, flatOmegaPhi4, flatOmegaTheta4]
      exact ⟨by ring, by ring, by ring, by ring⟩
    have hd_θ0 : DifferentiableAt ℝ ωθ0 z :=
      ((((hω_cd 0).1).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_θ1 : DifferentiableAt ℝ ωθ1 z :=
      ((((hω_cd 1).1).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ϕ0 : DifferentiableAt ℝ ωϕ0 z :=
      ((((hω_cd 0).2).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ϕ1 : DifferentiableAt ℝ ωϕ1 z :=
      ((((hω_cd 1).2).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_b : DifferentiableAt ℝ b_fn z :=
      (((hZ_pb_cd 2).contDiffAt (hUsub_open.mem_nhds hz_sub)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_a : DifferentiableAt ℝ a_fn z :=
      (((hZ_pb_cd 3).contDiffAt (hUsub_open.mem_nhds hz_sub)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_y0 : DifferentiableAt ℝ (fun y : Vec4 => y 0) z := differentiableAt_coord4 0 z
    have hp2_ω : pderiv4 2 ωθ0 z = 0 ∧ pderiv4 2 ωθ1 z = 0 ∧
        pderiv4 2 ωϕ0 z = 0 ∧ pderiv4 2 ωϕ1 z = 0 := by
      have hθ0 : pderiv4 2 ωθ0 z = 0 := hp2_g_pb z hz.1 3 0
      have hθ1 : pderiv4 2 ωθ1 z = 0 := hp2_g_pb z hz.1 3 1
      have hϕ0 : pderiv4 2 ωϕ0 z = 0 := by
        change pderiv4 2 (fun y => g_pb y 2 0 - y 0 * ωθ0 y) z = 0
        rw [pderiv4_sub (((hg_pb_cd 2 0).contDiffAt (hUz_open.mem_nhds hz.1) |>.of_le (by simp)).differentiableAt one_ne_zero)
              (hd_y0.fun_mul hd_θ0) 2,
            pderiv4_mul hd_y0 hd_θ0 2, hp2_g_pb z hz.1 2 0, hθ0, pderiv4_coord 2 0 z]
        simp
      have hϕ1 : pderiv4 2 ωϕ1 z = 0 := by
        change pderiv4 2 (fun y => g_pb y 2 1 - y 0 * ωθ1 y) z = 0
        rw [pderiv4_sub (((hg_pb_cd 2 1).contDiffAt (hUz_open.mem_nhds hz.1) |>.of_le (by simp)).differentiableAt one_ne_zero)
              (hd_y0.fun_mul hd_θ1) 2,
            pderiv4_mul hd_y0 hd_θ1 2, hp2_g_pb z hz.1 2 1, hθ1, pderiv4_coord 2 0 z]
        simp
      exact ⟨hθ0, hθ1, hϕ0, hϕ1⟩
    exact flat_fiber_circularity_curv_pt4 hUz_open hUsub_open hz.1 hz_sub
      hT_low_eq hZ_low_eq hd_θ0 hd_θ1 hd_ϕ0 hd_ϕ1 hd_b hd_a
      ⟨hp2_ω.1, hp2_ω.2.1, hp2_ω.2.2.1, hp2_ω.2.2.2,
        hp2_Z_pb z hz_sub 2, hp2_Z_pb z hz_sub 3, hp3_b z hz_sub, hp3_a z hz_sub⟩
      hcT hcZ (ha_ne_zero z hz_sub hz.2.2.1) (hp3_ωϕ_UO z hz 0) (hp3_ωϕ_UO z hz 1)
  -- Continuous extension from `U_O` to `{z ∈ U_z | ![z 0, z 1] ∈ closure O}`
  have hext_cl : ∀ (F : Vec4 → ℝ),
      ContinuousOn F U_z →
      (∀ y ∈ U_O, F y = 0) →
      ∀ z ∈ U_z, ![z 0, z 1] ∈ closure O → F z = 0 := by
    intro F hF_cont hF_zero z hz hx_cl
    by_contra hne
    have hε_pos : 0 < |F z| := abs_pos.mpr hne
    obtain ⟨δ₀, hδ₀_pos, hδ₀_F⟩ :=
      Metric.continuousWithinAt_iff.mp (hF_cont z hz) |F z| hε_pos
    obtain ⟨x', hx'_O, hx'_dist⟩ := Metric.mem_closure_iff.mp hx_cl δ₀ hδ₀_pos
    let z' : Vec4 := ![x' 0, x' 1, z 2, z 3]
    have hz'_Uz : z' ∈ U_z := ⟨hx'_O.1.1, hx'_O.1.2, hz.2.2⟩
    have hz'_UO : z' ∈ U_O := ⟨hz'_Uz, hx'_O⟩
    have hz'_dist : dist z' z < δ₀ := by
      rw [dist_pi_lt_iff hδ₀_pos]
      intro ν; fin_cases ν
      · exact lt_of_le_of_lt (dist_le_pi_dist x' ![z 0, z 1] 0) (by rwa [dist_comm])
      · exact lt_of_le_of_lt (dist_le_pi_dist x' ![z 0, z 1] 1) (by rwa [dist_comm])
      · simp [z', hδ₀_pos]
      · simp [z', hδ₀_pos]
    have hcl := hδ₀_F hz'_Uz hz'_dist
    rw [Real.dist_eq, hF_zero z' hz'_UO, zero_sub, abs_neg] at hcl
    exact lt_irrefl _ hcl
  have hπ00_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec4 => (![y 0, y 1, 0, 0] : Vec4)) := by
    rw [contDiff_pi]; intro ν; fin_cases ν
    · exact contDiff_coord4 0
    · exact contDiff_coord4 1
    · exact contDiff_const
    · exact contDiff_const
  have hπ00_maps : MapsTo (fun y : Vec4 => (![y 0, y 1, 0, 0] : Vec4)) U_z U_z :=
    fun y hy => ⟨hy.1, hy.2.1, by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
  have hσ₀_cd : ∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => σ₀ z i j) U_z :=
    fun i j => (hσ_cd i j).comp hπ00_cd.contDiffOn hπ00_maps
  have hα_cd : ∀ i : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => α_fn z i) U_z :=
    fun i => ((contDiffOn_pderiv4_top 3 hUz_open (hω_cd i).2).comp
      hπ00_cd.contDiffOn hπ00_maps).neg
  refine ⟨hO_open, hprod_iff, hfrontier_iff, ?_⟩
  intro z hz hx_cl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have h0 := hext_cl (fun y => flatSigmaMat2 g_pb y i j - σ₀ y i j)
      (((hσ_cd i j).sub (hσ₀_cd i j)).continuousOn)
      (fun y hy => sub_eq_zero.mpr (hσ_eq_UO y hy i j)) z hz hx_cl
    exact sub_eq_zero.mp h0
  · intro μ i j
    have h0 := hext_cl
      (fun y => pderiv4 μ (fun w => flatSigmaMat2 g_pb w i j) y -
                pderiv4 μ (fun w => σ₀ w i j) y)
      (((contDiffOn_pderiv4_top μ hUz_open (hσ_cd i j)).sub
        (contDiffOn_pderiv4_top μ hUz_open (hσ₀_cd i j))).continuousOn)
      (fun y hy => sub_eq_zero.mpr (hp_σ_eq_UO y hy μ i j)) z hz hx_cl
    exact sub_eq_zero.mp h0
  · intro i
    have h0 := hext_cl
      (fun y => pderiv4 3 (fun w => flatOmegaPhi4 g_pb w i) y - (-α_fn y i))
      (((contDiffOn_pderiv4_top 3 hUz_open (hω_cd i).2).sub (hα_cd i).neg).continuousOn)
      (fun y hy => sub_eq_zero.mpr (hp3_ωϕ_UO y hy i)) z hz hx_cl
    exact sub_eq_zero.mp h0
  · exact hext_cl
      (fun y =>
        (pderiv4 0 (fun w => flatOmegaPhi4 g_pb w 1) y + flatOmegaPhi4 g_pb y 0 * α_fn y 1) -
        (pderiv4 1 (fun w => flatOmegaPhi4 g_pb w 0) y + flatOmegaPhi4 g_pb y 1 * α_fn y 0))
      ((((contDiffOn_pderiv4_top 0 hUz_open (hω_cd 1).2).add
          ((hω_cd 0).2.mul (hα_cd 1))).sub
        ((contDiffOn_pderiv4_top 1 hUz_open (hω_cd 0).2).add
          ((hω_cd 1).2.mul (hα_cd 0)))).continuousOn)
      hcurv_UO z hz hx_cl

/-- Invertibility of `Jᵀ * G` when `IsUnit J.det` and `G.det < 0`: vanishing of all four pulled-back
Euler–Lagrange contractions implies vanishing of the 4-acceleration residual `acc`. -/
private lemma vanishing_acc_of_el_zero4
    {J G : Matrix (Fin 4) (Fin 4) ℝ} (huJ : IsUnit J.det) (hG_det : G.det < 0)
    {acc : Vec4}
    (hzero : ∀ μ : Fin 4, (∑ κ : Fin 4, ∑ ρ : Fin 4, J κ μ * G κ ρ * acc ρ) = 0) :
    acc = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Jᵀ * G
  have huM : IsUnit M.det := by
    dsimp [M]
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact huJ.mul (isUnit_iff_ne_zero.mpr (ne_of_lt hG_det))
  have hM_acc : M.mulVec acc = 0 := by
    ext μ
    have hμ := hzero μ
    simp only [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Pi.zero_apply, Fin.sum_univ_four] at hμ ⊢
    linarith only [hμ]
  have hinv := congr_arg M⁻¹.mulVec hM_acc
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M huM, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  exact hinv

/-- Partial derivative `∂_μ (wᵀ g̃(y) w)` at any `z ∈ U_z` for a fixed `T`-orthogonal tangent vector
`w : Vec4` (`∑_β g̃_{2β}(z) w^β = 0`): all `∂_μ ω_θ` terms cancel identically against `p_2 = 0`. -/
private lemma flat_fiber_pderiv_quadForm_of_orth4
    {U_z : Set Vec4} (hUz_open : IsOpen U_z)
    {g_pb : Sym2Field4}
    (hg_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_pb y α β) U_z)
    (hsym : ∀ y ∈ U_z, (g_pb y).IsSymm)
    (hfiber : ∀ y ∈ U_z,
      g_pb y 2 2 = y 0 ∧ g_pb y 2 3 = 1 ∧ g_pb y 3 2 = 1 ∧ g_pb y 3 3 = 0)
    {z : Vec4} (hz : z ∈ U_z) {w : Vec4}
    (horth2 : (∑ β : Fin 4, g_pb z 2 β * w β) = 0)
    (μ : Fin 4) :
    let ℓ : ℝ := ∑ β : Fin 4, g_pb z 3 β * w β
    (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 μ (fun y => g_pb y α β) z * w α * w β) =
      (∑ i : Fin 2, ∑ j : Fin 2,
        pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z *
          w (horizIdx4 i) * w (horizIdx4 j)) +
      (if (0 : Fin 4) = μ then 1 else 0) * ℓ ^ 2 +
      2 * ℓ *
        (pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 0) z * w 0 +
         pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 1) z * w 1) := by
  intro ℓ
  have hshift_hd : ∀ (f : Vec4 → ℝ), DifferentiableAt ℝ f z →
      HasDerivAt (fun s : ℝ => f (z + s • basisVec4 μ)) (pderiv4 μ f z) 0 := by
    intro f hf
    have hat : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • basisVec4 μ) := by
      rw [zero_smul, add_zero]; exact hf.hasFDerivAt
    exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 z μ 0)
  have hg_d : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y => g_pb y α β) z := fun α β =>
    (((hg_cd α β).contDiffAt (hUz_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hy0_d : DifferentiableAt ℝ (fun y : Vec4 => y 0) z := differentiableAt_coord4 0 z
  have hωθ_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaTheta4 g_pb y i) z :=
    fun i => hg_d 3 (horizIdx4 i)
  have hωϕ_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaPhi4 g_pb y i) z :=
    fun i => (hg_d 2 (horizIdx4 i)).fun_sub (hy0_d.fun_mul (hωθ_d i))
  have hσ_d : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y => flatSigmaMat2 g_pb y i j) z := by
    intro i j
    show DifferentiableAt ℝ
      (fun y => g_pb y (horizIdx4 i) (horizIdx4 j) -
        y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
        flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
        flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j) z
    exact (((hg_d _ _).fun_sub ((hy0_d.fun_mul (hωθ_d i)).fun_mul (hωθ_d j))).fun_sub
      ((hωθ_d i).fun_mul (hωϕ_d j))).fun_sub ((hωϕ_d i).fun_mul (hωθ_d j))
  let A_θ : Vec4 → ℝ := fun y =>
    flatOmegaTheta4 g_pb y 0 * w 0 + flatOmegaTheta4 g_pb y 1 * w 1 + w 2
  let A_ϕ : Vec4 → ℝ := fun y =>
    flatOmegaPhi4 g_pb y 0 * w 0 + flatOmegaPhi4 g_pb y 1 * w 1 + w 3
  have hAθ_z : A_θ z = ℓ := by
    obtain ⟨_, _, h32, h33⟩ := hfiber z hz
    dsimp [A_θ, ℓ, flatOmegaTheta4]
    simp only [Fin.sum_univ_four, h32, h33]
    ring
  have hAϕ_z : A_ϕ z = -z 0 * ℓ := by
    obtain ⟨h22, h23, _, _⟩ := hfiber z hz
    have h2 : (∑ β : Fin 4, g_pb z 2 β * w β) = z 0 * A_θ z + A_ϕ z := by
      dsimp [A_θ, A_ϕ, flatOmegaTheta4, flatOmegaPhi4]
      simp only [Fin.sum_univ_four, h22, h23]
      ring
    rw [horth2, hAθ_z] at h2
    linarith only [h2]
  have hLHS : HasDerivAt (fun s : ℝ => quadForm4 (g_pb (z + s • basisVec4 μ)) w)
      (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 μ (fun y => g_pb y α β) z * w α * w β) 0 := by
    have hq_eq : (fun s : ℝ => quadForm4 (g_pb (z + s • basisVec4 μ)) w) =
        fun s : ℝ => ∑ α : Fin 4, ∑ β : Fin 4, g_pb (z + s • basisVec4 μ) α β * (w α * w β) := by
      ext s; unfold quadForm4 bilinForm4
      simp only [Fin.sum_univ_four]; ring
    rw [hq_eq]
    refine (HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ =>
      (hshift_hd (fun y => g_pb y α β) (hg_d α β)).mul_const (w α * w β)).congr_deriv ?_
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  let R_fn : Vec4 → ℝ := fun y =>
    (∑ i : Fin 2, ∑ j : Fin 2, flatSigmaMat2 g_pb y i j * w (horizIdx4 i) * w (horizIdx4 j)) +
    y 0 * (A_θ y) ^ 2 + 2 * A_θ y * A_ϕ y
  have hev : (fun s : ℝ => quadForm4 (g_pb (z + s • basisVec4 μ)) w) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => R_fn (z + s • basisVec4 μ) := by
    have hL_cont : Continuous (fun s : ℝ => z + s • basisVec4 μ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : {s : ℝ | z + s • basisVec4 μ ∈ U_z} ∈ 𝓝 (0 : ℝ) :=
      (hUz_open.preimage hL_cont).mem_nhds (by simp [hz])
    filter_upwards [hmem] with s hs
    obtain ⟨h22, h23, h32, h33⟩ := hfiber _ hs
    exact (flat_fiber_algebraic_decomp4 (hsym _ hs) h22 h23 h32 h33).2.2.1 w
  have hd_Aθ : HasDerivAt (fun s : ℝ => A_θ (z + s • basisVec4 μ))
      (pderiv4 μ (fun y => flatOmegaTheta4 g_pb y 0) z * w 0 +
       pderiv4 μ (fun y => flatOmegaTheta4 g_pb y 1) z * w 1) 0 := by
    dsimp [A_θ]
    simpa only [add_zero] using
      (((hshift_hd _ (hωθ_d 0)).mul_const (w 0)).fun_add
        ((hshift_hd _ (hωθ_d 1)).mul_const (w 1))).add_const (w 2)
  have hd_Aϕ : HasDerivAt (fun s : ℝ => A_ϕ (z + s • basisVec4 μ))
      (pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 0) z * w 0 +
       pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 1) z * w 1) 0 := by
    dsimp [A_ϕ]
    simpa only [add_zero] using
      (((hshift_hd _ (hωϕ_d 0)).mul_const (w 0)).fun_add
        ((hshift_hd _ (hωϕ_d 1)).mul_const (w 1))).add_const (w 3)
  have hd_y0 : HasDerivAt (fun s : ℝ => (z + s • basisVec4 μ) 0)
      (if (0 : Fin 4) = μ then 1 else 0) 0 := by
    have h := hshift_hd (fun y : Vec4 => y 0) hy0_d
    rwa [pderiv4_coord μ 0 z] at h
  have hd_σsum : HasDerivAt
      (fun s : ℝ => ∑ i : Fin 2, ∑ j : Fin 2,
        flatSigmaMat2 g_pb (z + s • basisVec4 μ) i j * (w (horizIdx4 i) * w (horizIdx4 j)))
      (∑ i : Fin 2, ∑ j : Fin 2,
        pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z *
          (w (horizIdx4 i) * w (horizIdx4 j))) 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hshift_hd _ (hσ_d i j)).mul_const _
  have hd_R : HasDerivAt (fun s : ℝ => R_fn (z + s • basisVec4 μ))
      ((∑ i : Fin 2, ∑ j : Fin 2,
          pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z *
            w (horizIdx4 i) * w (horizIdx4 j)) +
        (if (0 : Fin 4) = μ then 1 else 0) * ℓ ^ 2 +
        2 * ℓ *
          (pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 0) z * w 0 +
           pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 1) z * w 1)) 0 := by
    have hfn : (fun s : ℝ => R_fn (z + s • basisVec4 μ)) =
        fun s : ℝ =>
          (∑ i : Fin 2, ∑ j : Fin 2,
            flatSigmaMat2 g_pb (z + s • basisVec4 μ) i j * (w (horizIdx4 i) * w (horizIdx4 j))) +
          (z + s • basisVec4 μ) 0 * (A_θ (z + s • basisVec4 μ) * A_θ (z + s • basisVec4 μ)) +
          2 * A_θ (z + s • basisVec4 μ) * A_ϕ (z + s • basisVec4 μ) := by
      ext s; dsimp [R_fn]
      have hs1 : (∑ i : Fin 2, ∑ j : Fin 2,
          flatSigmaMat2 g_pb (z + s • basisVec4 μ) i j * w (horizIdx4 i) * w (horizIdx4 j)) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          flatSigmaMat2 g_pb (z + s • basisVec4 μ) i j * (w (horizIdx4 i) * w (horizIdx4 j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hs1]; ring
    rw [hfn]
    have hraw := (hd_σsum.fun_add (hd_y0.fun_mul (hd_Aθ.fun_mul hd_Aθ))).fun_add
      (((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_mul hd_Aθ).fun_mul hd_Aϕ)
    refine hraw.congr_deriv ?_
    simp only [zero_smul, add_zero, hAθ_z, hAϕ_z]
    have hs2 : (∑ i : Fin 2, ∑ j : Fin 2,
        pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z * (w (horizIdx4 i) * w (horizIdx4 j))) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z * w (horizIdx4 i) * w (horizIdx4 j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hs2]; ring
  exact (hLHS.congr_of_eventuallyEq hev.symm).unique hd_R

/-- Master flat-fiber Euler–Lagrange reduction (Radu `(5.17)–(5.19)`): along any `C²` curve `z_c`
in `U_z` satisfying `p_2 ≡ 0` near `τ` and the boundary closure identities at `z_c τ`, the four
Euler–Lagrange components `el_μ` reduce equivalently to `el_2 = 0`,
`el_3 = ℓ' + ℓ * (α_0 v_0 + α_1 v_1)`, and the horizontal `(x, v, ℓ)` equation for
`el_i - ω_ϕ_i * el_3`. -/
private lemma flat_fiber_reduced_el_identities4
    {U_z : Set Vec4} (hUz_open : IsOpen U_z)
    (hπ00_maps : MapsTo (fun w : Vec4 => (![w 0, w 1, 0, 0] : Vec4)) U_z U_z)
    {g_pb : Sym2Field4}
    (hg_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_pb y α β) U_z)
    (hsym : ∀ y ∈ U_z, (g_pb y).IsSymm)
    (hfiber : ∀ y ∈ U_z,
      g_pb y 2 2 = y 0 ∧ g_pb y 2 3 = 1 ∧ g_pb y 3 2 = 1 ∧ g_pb y 3 3 = 0)
    (hp2_g : ∀ y ∈ U_z, ∀ α β : Fin 4, pderiv4 2 (fun u => g_pb u α β) y = 0)
    (α_fn : Vec4 → Fin 2 → ℝ)
    {z_c dz_c : ℝ → Vec4} {ddz_τ : Vec4} {τ : ℝ}
    (hz_ev : ∀ᶠ r in 𝓝 τ, z_c r ∈ U_z)
    (hz_hd : ∀ α : Fin 4, HasDerivAt (fun r => z_c r α) (dz_c τ α) τ)
    (hdz_hd : ∀ α : Fin 4, HasDerivAt (fun r => dz_c r α) (ddz_τ α) τ)
    (hp2_ev : (fun r => ∑ β : Fin 4, g_pb (z_c r) 2 β * dz_c r β) =ᶠ[𝓝 τ] fun _ => 0)
    (hσ_eq : ∀ i j : Fin 2,
      flatSigmaMat2 g_pb (z_c τ) i j = flatSigmaMat2 g_pb ![z_c τ 0, z_c τ 1, 0, 0] i j)
    (hpσ_eq : ∀ μ : Fin 4, ∀ i j : Fin 2,
      pderiv4 μ (fun w => flatSigmaMat2 g_pb w i j) (z_c τ) =
        pderiv4 μ (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] i j) (z_c τ))
    (hp3_ωϕ : ∀ i : Fin 2,
      pderiv4 3 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) = -α_fn (z_c τ) i)
    (hcurv :
      (pderiv4 0 (fun w => flatOmegaPhi4 g_pb w 1) (z_c τ) +
        flatOmegaPhi4 g_pb (z_c τ) 0 * α_fn (z_c τ) 1) -
      (pderiv4 1 (fun w => flatOmegaPhi4 g_pb w 0) (z_c τ) +
        flatOmegaPhi4 g_pb (z_c τ) 1 * α_fn (z_c τ) 0) = 0) :
    let σ₀ : Vec4 → Matrix (Fin 2) (Fin 2) ℝ := fun y => flatSigmaMat2 g_pb ![y 0, y 1, 0, 0]
    let ℓ_c : ℝ → ℝ := fun r => ∑ β : Fin 4, g_pb (z_c r) 3 β * dz_c r β
    let dp_τ : Fin 4 → ℝ := fun μ =>
      ∑ β : Fin 4,
        (dirDeriv4 (fun y => g_pb y μ β) (z_c τ) (dz_c τ) * dz_c τ β +
         g_pb (z_c τ) μ β * ddz_τ β)
    let el_τ : Fin 4 → ℝ := fun μ =>
      dp_τ μ -
        (1 / 2 : ℝ) *
          ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun y => g_pb y α β) (z_c τ) * dz_c τ α * dz_c τ β
    (∀ μ : Fin 4, HasDerivAt (fun r => ∑ β : Fin 4, g_pb (z_c r) μ β * dz_c r β) (dp_τ μ) τ) ∧
    el_τ 2 = 0 ∧
    el_τ 3 = dp_τ 3 + ℓ_c τ * (α_fn (z_c τ) 0 * dz_c τ 0 + α_fn (z_c τ) 1 * dz_c τ 1) ∧
    (∀ i : Fin 2,
      el_τ (horizIdx4 i) - flatOmegaPhi4 g_pb (z_c τ) i * el_τ 3 =
        (∑ j : Fin 2, σ₀ (z_c τ) i j * ddz_τ (horizIdx4 j)) +
        (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_c τ) *
            dz_c τ (horizIdx4 k) * dz_c τ (horizIdx4 j)) -
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 i) (fun w => σ₀ w j k) (z_c τ) *
            dz_c τ (horizIdx4 j) * dz_c τ (horizIdx4 k)) +
        (z_c τ 0 * α_fn (z_c τ) i -
          (1 / 2 : ℝ) * (if (0 : Fin 2) = i then 1 else 0)) * (ℓ_c τ) ^ 2) := by
  intro σ₀ ℓ_c dp_τ el_τ
  have hz_τ : z_c τ ∈ U_z := hz_ev.self_of_nhds
  have hp2_τ : (∑ β : Fin 4, g_pb (z_c τ) 2 β * dz_c τ β) = 0 := hp2_ev.self_of_nhds
  have hg_d : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y => g_pb y α β) (z_c τ) := fun α β =>
    (((hg_cd α β).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le (by simp)).differentiableAt one_ne_zero
  have hy0_d : DifferentiableAt ℝ (fun y : Vec4 => y 0) (z_c τ) := differentiableAt_coord4 0 (z_c τ)
  have hωθ_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaTheta4 g_pb y i) (z_c τ) :=
    fun i => hg_d 3 (horizIdx4 i)
  have hωϕ_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaPhi4 g_pb y i) (z_c τ) :=
    fun i => (hg_d 2 (horizIdx4 i)).fun_sub (hy0_d.fun_mul (hωθ_d i))
  have hσ_d : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y => flatSigmaMat2 g_pb y i j) (z_c τ) := by
    intro i j
    show DifferentiableAt ℝ
      (fun y => g_pb y (horizIdx4 i) (horizIdx4 j) -
        y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
        flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
        flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j) (z_c τ)
    exact (((hg_d _ _).fun_sub ((hy0_d.fun_mul (hωθ_d i)).fun_mul (hωθ_d j))).fun_sub
      ((hωθ_d i).fun_mul (hωϕ_d j))).fun_sub ((hωϕ_d i).fun_mul (hωθ_d j))
  have hdp_hd : ∀ μ : Fin 4,
      HasDerivAt (fun r => ∑ β : Fin 4, g_pb (z_c r) μ β * dz_c r β) (dp_τ μ) τ :=
    fun μ => HasDerivAt.fun_sum fun β _ =>
      (hasDerivAt_comp_vec4 (hg_d μ β) hz_hd).mul (hdz_hd β)
  -- Partial derivatives of `σ₀` in fiber directions `2` and `3` vanish identically
  have hσ₀_d_at : ∀ i j : Fin 2, DifferentiableAt ℝ (fun w => σ₀ w i j) (z_c τ) := by
    intro i j
    have hπ_d : DifferentiableAt ℝ (fun w : Vec4 => (![w 0, w 1, 0, 0] : Vec4)) (z_c τ) := by
      rw [differentiableAt_pi]; intro ν; fin_cases ν
      · exact differentiableAt_coord4 0 _
      · exact differentiableAt_coord4 1 _
      · exact differentiableAt_const 0
      · exact differentiableAt_const 0
    have hz00 : (![z_c τ 0, z_c τ 1, 0, 0] : Vec4) ∈ U_z := hπ00_maps hz_τ
    have hg0 : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y => g_pb y α β) ![z_c τ 0, z_c τ 1, 0, 0] :=
      fun α β => (((hg_cd α β).contDiffAt (hUz_open.mem_nhds hz00)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hy0 : DifferentiableAt ℝ (fun y : Vec4 => y 0) ![z_c τ 0, z_c τ 1, 0, 0] :=
      differentiableAt_coord4 0 _
    have hθ0 : ∀ k : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaTheta4 g_pb y k) ![z_c τ 0, z_c τ 1, 0, 0] :=
      fun k => hg0 3 (horizIdx4 k)
    have hϕ0 : ∀ k : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaPhi4 g_pb y k) ![z_c τ 0, z_c τ 1, 0, 0] :=
      fun k => (hg0 2 (horizIdx4 k)).fun_sub (hy0.fun_mul (hθ0 k))
    have hσ_d00 : DifferentiableAt ℝ (fun y => flatSigmaMat2 g_pb y i j) ![z_c τ 0, z_c τ 1, 0, 0] := by
      show DifferentiableAt ℝ
        (fun y => g_pb y (horizIdx4 i) (horizIdx4 j) -
          y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
          flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
          flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j) _
      exact (((hg0 _ _).fun_sub ((hy0.fun_mul (hθ0 i)).fun_mul (hθ0 j))).fun_sub
        ((hθ0 i).fun_mul (hϕ0 j))).fun_sub ((hϕ0 i).fun_mul (hθ0 j))
    exact hσ_d00.comp (z_c τ) hπ_d
  have hp2_σ₀ : ∀ i j : Fin 2,
      pderiv4 2 (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] i j) (z_c τ) = 0 := by
    intro i j
    have hfn : (fun s : ℝ => σ₀ (z_c τ + s • basisVec4 2) i j) = fun _ => σ₀ (z_c τ) i j := by
      ext s
      have hv : (![(z_c τ + s • basisVec4 2) 0, (z_c τ + s • basisVec4 2) 1, 0, 0] : Vec4) =
          ![z_c τ 0, z_c τ 1, 0, 0] := by
        ext ν; fin_cases ν <;> simp [basisVec4_apply]
      change flatSigmaMat2 g_pb ![(z_c τ + s • basisVec4 2) 0, (z_c τ + s • basisVec4 2) 1, 0, 0] i j =
        flatSigmaMat2 g_pb ![z_c τ 0, z_c τ 1, 0, 0] i j
      rw [hv]
    have hc : HasDerivAt (fun s : ℝ => σ₀ (z_c τ + s • basisVec4 2) i j) 0 0 := by
      rw [hfn]; exact hasDerivAt_const 0 _
    exact pderiv4_eq_of_hasDerivAt (hσ₀_d_at i j) hc
  have hp3_σ₀ : ∀ i j : Fin 2,
      pderiv4 3 (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] i j) (z_c τ) = 0 := by
    intro i j
    have hfn : (fun s : ℝ => σ₀ (z_c τ + s • basisVec4 3) i j) = fun _ => σ₀ (z_c τ) i j := by
      ext s
      have hv : (![(z_c τ + s • basisVec4 3) 0, (z_c τ + s • basisVec4 3) 1, 0, 0] : Vec4) =
          ![z_c τ 0, z_c τ 1, 0, 0] := by
        ext ν; fin_cases ν <;> simp [basisVec4_apply]
      change flatSigmaMat2 g_pb ![(z_c τ + s • basisVec4 3) 0, (z_c τ + s • basisVec4 3) 1, 0, 0] i j =
        flatSigmaMat2 g_pb ![z_c τ 0, z_c τ 1, 0, 0] i j
      rw [hv]
    have hc : HasDerivAt (fun s : ℝ => σ₀ (z_c τ + s • basisVec4 3) i j) 0 0 := by
      rw [hfn]; exact hasDerivAt_const 0 _
    exact pderiv4_eq_of_hasDerivAt (hσ₀_d_at i j) hc
  have hp2_ωϕ : ∀ i : Fin 2, pderiv4 2 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) = 0 := by
    intro i
    change pderiv4 2 (fun y => g_pb y 2 (horizIdx4 i) - y 0 * g_pb y 3 (horizIdx4 i)) (z_c τ) = 0
    rw [pderiv4_sub (hg_d 2 (horizIdx4 i)) (hy0_d.fun_mul (hg_d 3 (horizIdx4 i))) 2,
        pderiv4_mul hy0_d (hg_d 3 (horizIdx4 i)) 2,
        hp2_g (z_c τ) hz_τ 2 (horizIdx4 i), hp2_g (z_c τ) hz_τ 3 (horizIdx4 i),
        pderiv4_coord 2 0 (z_c τ)]
    simp
  -- 1. `el_τ 2 = 0`
  have hel2 : el_τ 2 = 0 := by
    have hdp2 : dp_τ 2 = 0 :=
      (hdp_hd 2).unique ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hp2_ev)
    dsimp [el_τ]
    rw [hdp2]
    simp [hp2_g (z_c τ) hz_τ]
  -- 2. `el_τ 3`
  have hel3 : el_τ 3 = dp_τ 3 + ℓ_c τ * (α_fn (z_c τ) 0 * dz_c τ 0 + α_fn (z_c τ) 1 * dz_c τ 1) := by
    have hqf3 := flat_fiber_pderiv_quadForm_of_orth4 hUz_open hg_cd hsym hfiber hz_τ hp2_τ 3
    dsimp at hqf3
    change dp_τ 3 - (1 / 2 : ℝ) *
        (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 3 (fun y => g_pb y α β) (z_c τ) * dz_c τ α * dz_c τ β) = _
    rw [hqf3]
    simp only [Fin.sum_univ_two, hpσ_eq 3, hp3_σ₀, hp3_ωϕ, Fin.isValue, zero_mul, add_zero]
    dsimp [ℓ_c]; ring
  -- 3. `el_τ (horizIdx4 i) - ω_ϕ_i * el_τ 3`
  have hdz3_eq : dz_c τ 3 =
      -z_c τ 0 * ℓ_c τ - flatOmegaPhi4 g_pb (z_c τ) 0 * dz_c τ 0 -
        flatOmegaPhi4 g_pb (z_c τ) 1 * dz_c τ 1 := by
    obtain ⟨h22, h23, h32, h33⟩ := hfiber (z_c τ) hz_τ
    have hp3 : ℓ_c τ =
        flatOmegaTheta4 g_pb (z_c τ) 0 * dz_c τ 0 +
        flatOmegaTheta4 g_pb (z_c τ) 1 * dz_c τ 1 + dz_c τ 2 := by
      dsimp [ℓ_c, flatOmegaTheta4]
      simp only [Fin.sum_univ_four, h32, h33]; ring
    have hp2 : (∑ β : Fin 4, g_pb (z_c τ) 2 β * dz_c τ β) =
        z_c τ 0 * ℓ_c τ +
          (flatOmegaPhi4 g_pb (z_c τ) 0 * dz_c τ 0 +
           flatOmegaPhi4 g_pb (z_c τ) 1 * dz_c τ 1 + dz_c τ 3) := by
      rw [hp3]; dsimp [flatOmegaTheta4, flatOmegaPhi4]
      simp only [Fin.sum_univ_four, h22, h23]; ring
    rw [hp2_τ] at hp2
    linarith only [hp2]
  have hel_horiz : ∀ i : Fin 2,
      el_τ (horizIdx4 i) - flatOmegaPhi4 g_pb (z_c τ) i * el_τ 3 =
        (∑ j : Fin 2, σ₀ (z_c τ) i j * ddz_τ (horizIdx4 j)) +
        (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_c τ) *
            dz_c τ (horizIdx4 k) * dz_c τ (horizIdx4 j)) -
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 i) (fun w => σ₀ w j k) (z_c τ) *
            dz_c τ (horizIdx4 j) * dz_c τ (horizIdx4 k)) +
        (z_c τ 0 * α_fn (z_c τ) i -
          (1 / 2 : ℝ) * (if (0 : Fin 2) = i then 1 else 0)) * (ℓ_c τ) ^ 2 := by
    intro i
    have hev_pi :
        (fun r => ∑ β : Fin 4, g_pb (z_c r) (horizIdx4 i) β * dz_c r β) =ᶠ[𝓝 τ]
        fun r =>
          (∑ j : Fin 2, flatSigmaMat2 g_pb (z_c r) i j * dz_c r (horizIdx4 j)) +
          flatOmegaPhi4 g_pb (z_c r) i * ℓ_c r := by
      filter_upwards [hz_ev, hp2_ev] with r hr hp2_r
      obtain ⟨h22, h23, h32, h33⟩ := hfiber (z_c r) hr
      have hmom := (flat_fiber_algebraic_decomp4 (hsym (z_c r) hr) h22 h23 h32 h33).2.2.2 i (dz_c r)
      rw [hmom, hp2_r, mul_zero, add_zero]
    have hRHS_hd : HasDerivAt
        (fun r =>
          (∑ j : Fin 2, flatSigmaMat2 g_pb (z_c r) i j * dz_c r (horizIdx4 j)) +
          flatOmegaPhi4 g_pb (z_c r) i * ℓ_c r)
        ((∑ j : Fin 2,
            (dirDeriv4 (fun w => flatSigmaMat2 g_pb w i j) (z_c τ) (dz_c τ) * dz_c τ (horizIdx4 j) +
             flatSigmaMat2 g_pb (z_c τ) i j * ddz_τ (horizIdx4 j))) +
          (dirDeriv4 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) (dz_c τ) * ℓ_c τ +
           flatOmegaPhi4 g_pb (z_c τ) i * dp_τ 3)) τ :=
      (HasDerivAt.fun_sum fun j _ =>
        (hasDerivAt_comp_vec4 (hσ_d i j) hz_hd).mul (hdz_hd (horizIdx4 j))).add
        ((hasDerivAt_comp_vec4 (hωϕ_d i) hz_hd).mul (hdp_hd 3))
    have hdp_i : dp_τ (horizIdx4 i) =
        (∑ j : Fin 2,
          (dirDeriv4 (fun w => flatSigmaMat2 g_pb w i j) (z_c τ) (dz_c τ) * dz_c τ (horizIdx4 j) +
           flatSigmaMat2 g_pb (z_c τ) i j * ddz_τ (horizIdx4 j))) +
        (dirDeriv4 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) (dz_c τ) * ℓ_c τ +
         flatOmegaPhi4 g_pb (z_c τ) i * dp_τ 3) :=
      (hdp_hd (horizIdx4 i)).unique (hRHS_hd.congr_of_eventuallyEq hev_pi)
    have hqf_i := flat_fiber_pderiv_quadForm_of_orth4 hUz_open hg_cd hsym hfiber hz_τ hp2_τ (horizIdx4 i)
    dsimp at hqf_i
    have hdir_σ : ∀ j : Fin 2,
        dirDeriv4 (fun w => flatSigmaMat2 g_pb w i j) (z_c τ) (dz_c τ) =
          dz_c τ 0 * pderiv4 0 (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] i j) (z_c τ) +
          dz_c τ 1 * pderiv4 1 (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] i j) (z_c τ) := by
      intro j; unfold dirDeriv4
      simp only [Fin.sum_univ_four, hpσ_eq, hp2_σ₀, hp3_σ₀, mul_zero, add_zero]
    have hdir_ωϕ :
        dirDeriv4 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) (dz_c τ) =
          dz_c τ 0 * pderiv4 0 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) +
          dz_c τ 1 * pderiv4 1 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) -
          dz_c τ 3 * α_fn (z_c τ) i := by
      unfold dirDeriv4
      simp only [Fin.sum_univ_four, hp2_ωϕ, hp3_ωϕ, mul_zero, add_zero]
      ring
    have hel_i_def : el_τ (horizIdx4 i) =
        dp_τ (horizIdx4 i) -
          (1 / 2 : ℝ) *
            ∑ α : Fin 4, ∑ β : Fin 4,
              pderiv4 (horizIdx4 i) (fun y => g_pb y α β) (z_c τ) * dz_c τ α * dz_c τ β := rfl
    rw [hel_i_def, hdp_i, hqf_i, hel3]
    dsimp [σ₀]
    simp only [Fin.sum_univ_two, horizIdx4_zero, horizIdx4_one, hσ_eq, hpσ_eq,
      hdir_σ 0, hdir_σ 1, hdir_ωϕ, hdz3_eq]
    fin_cases i
    · simp only [horizIdx4_zero, Fin.zero_eta, Fin.isValue, ↓reduceIte]
      dsimp [ℓ_c]
      linear_combination -(dz_c τ 1 * ℓ_c τ) * hcurv
    · simp only [horizIdx4_one, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      dsimp [ℓ_c]
      linear_combination (dz_c τ 0 * ℓ_c τ) * hcurv
  exact ⟨hdp_hd, hel2, hel3, hel_horiz⟩

/-- **Radu Lemma 5.1 (Ergosurface Boundary Null Geodesic Reflection)**
(`arXiv:2609.23872v3`, §5.1, pages 48–52):
if a Euclidean-arclength `T`-orthogonal null geodesic `(γ_ext, v_ext)` on `(a, s₀ + ε)` (`a < s₀`,
`0 < ε`) remains in `π⁻¹(frontier H)` for `s ∈ (a, s₀)` and touches the ergosurface at `s₀`
(`spatialProj4 (γ_ext s₀) ∈ frontier H` and `killingNorm4 stationaryVec4 S.g (γ_ext s₀) = 0`),
then there exists `δ_ext ∈ (0, ε)` such that `spatialProj4 (γ_ext s) ∈ frontier H` for all
`s ∈ (a, s₀ + δ_ext)`. -/
theorem ergosurface_boundary_null_geodesic_reflection4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {a s₀ ε : ℝ} (has₀ : a < s₀) (hε_pos : 0 < ε)
    {γ_ext v_ext : ℝ → Vec4}
    (h_before : ∀ s ∈ Set.Ioo a s₀, spatialProj4 (γ_ext s) ∈ frontier H)
    (hs₀_fr : spatialProj4 (γ_ext s₀) ∈ frontier H)
    (hext_Q : ∀ s ∈ Set.Ioo a (s₀ + ε), γ_ext s ∈ stationaryCylinder4 S.Q)
    (hext_γ_hd : ∀ s ∈ Set.Ioo a (s₀ + ε), ∀ μ : Fin 4,
      HasDerivAt (fun t => γ_ext t μ) (v_ext s μ) s)
    (hext_v_hd : ∀ s ∈ Set.Ioo a (s₀ + ε), ∀ μ : Fin 4,
      HasDerivAt (fun t => v_ext t μ) (euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s) μ) s)
    (hext_constr : ∀ s ∈ Set.Ioo a (s₀ + ε),
      euclidSq4 (v_ext s) = 1 ∧
      quadForm4 (S.g (γ_ext s)) (v_ext s) = 0 ∧
      bilinForm4 (S.g (γ_ext s)) (stationaryVec4 (γ_ext s)) (v_ext s) = 0)
    (hp₀_null : killingNorm4 stationaryVec4 S.g (γ_ext s₀) = 0) :
    ∃ δ_ext ∈ Set.Ioo 0 ε,
      ∀ s ∈ Set.Ioo a (s₀ + δ_ext), spatialProj4 (γ_ext s) ∈ frontier H := by
  have hs₀_Ioo : s₀ ∈ Set.Ioo a (s₀ + ε) := ⟨has₀, lt_add_of_pos_right s₀ hε_pos⟩
  let p₀ : Vec4 := γ_ext s₀
  let q₀ : Vec3 := spatialProj4 p₀
  have hp₀_Q : p₀ ∈ stationaryCylinder4 S.Q := hext_Q s₀ hs₀_Ioo
  have hp₀_ergo : p₀ ∈ S.ergosurface := ⟨hp₀_Q, hp₀_null⟩
  have hH_closed : IsClosed H := hfam.H_compact.isClosed
  have hq₀_H : q₀ ∈ H := by
    have hfr := hs₀_fr; rw [frontier, hH_closed.closure_eq] at hfr; exact hfr.1
  have hq₀_sub : q₀ ∈ S.Q \ closure P.C_minus := by
    refine ⟨hp₀_Q, fun hcl => ?_⟩
    exact (hfam.H_sub_H0 hq₀_H).2 (P.closure_C_minus_sub ⟨hcl, hp₀_Q⟩)
  -- 1. Collinearity at `s₀`, strict positivity `0 < g(T, T)` on `(s₀ - δ_pos, s₀ + δ_pos) \ {s₀}`,
  --    flat-fiber chart `(Ψ_chart, Ξ_chart)`, and local affine reparametrization `(γ_aff, X_aff)`
  obtain ⟨lam₀, δ_pos, _, _, hv₀_col, hδ_pos_pos, _, _, hpos_near⟩ :=
    ergosurface_geod_collinear_and_strict_pos_near S has₀ hε_pos
      hext_Q hext_γ_hd hext_v_hd hext_constr hp₀_null
  obtain ⟨δ_x, δ_ϕ, V_q, Ψ_chart, Ξ_chart, hδ_x_pos, hδ_ϕ_pos, hVq_open, hVq_sub, hq₀_Vq,
      hΨ_cd, hΞ_cd, hmaps_Ψ, hmaps_Ξ, hleft, hright, hΨ_0, hΞ_p₀, hΞ0_eq, hΞ1_pderiv,
      hΨ_shift, hjac_col2, hdet_symm_neg, hg_theta_indep, hfiber_block⟩ :=
    exists_ergosurface_flat_fiber_chart4 S (S.isOpen_Q.sdiff isClosed_closure)
      (fun _ hq => hq.1) hp₀_ergo hq₀_sub
  obtain ⟨τ₁, δ₁, γ_aff, X_aff, τ_of_s, hτ₁_pos, hδ₁_pos, hδ₁_lt_ε, ha_lt_sδ₁,
      hγ_aff_cd, hX_aff_cd, hτ_cd, hγ_aff_0, hX_aff_0, hτ_s₀, hτ_mono,
      haff_ode, hreparam, hsurj_neg, ⟨δ_out, hδ_out_Ioo, hτ_out⟩, haff_uniq⟩ :=
    exists_affine_reparam_of_euclidGeod_near S has₀ hε_pos
      hext_Q hext_γ_hd hext_v_hd (hext_constr s₀ hs₀_Ioo).1
  let U_z : Set Vec4 := flatChartBox4 δ_x δ_ϕ
  let U_p : Set Vec4 := stationaryCylinder4 V_q
  let g_pb : Sym2Field4 := pullbackSym2_4 Ψ_chart S.g
  let O : Set Vec2 :=
    {x ∈ flatBox2 δ_x | 0 < x 0 ∧
      Ψ_chart ![x 0, x 1, 0, 0] ∈ stationaryCylinder4 (extDomain3 S P H)}
  let σ₀ : Vec4 → Matrix (Fin 2) (Fin 2) ℝ := fun z => flatSigmaMat2 g_pb ![z 0, z 1, 0, 0]
  let α_fn : Vec4 → Fin 2 → ℝ :=
    fun z i => -pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) ![z 0, z 1, 0, 0]
  obtain ⟨_, _, hfrontier_iff, hclosure_id⟩ :=
    flat_fiber_product_domain_and_closure_identities4 hfam hδ_ϕ_pos hVq_open hVq_sub
      hΨ_cd hΞ_cd hmaps_Ψ hmaps_Ξ hleft hright hΞ0_eq hΞ1_pderiv hΨ_shift hjac_col2
      hdet_symm_neg hg_theta_indep hfiber_block
  have hUz_open : IsOpen U_z :=
    (isOpen_lt (continuous_apply 0).abs continuous_const).inter
      ((isOpen_lt (continuous_apply 1).abs continuous_const).inter
        (isOpen_lt (continuous_apply 3).abs continuous_const))
  have hUp_open : IsOpen U_p := isOpen_stationaryCylinder4 hVq_open
  have hmaps_Ω : MapsTo Ψ_chart U_z (stationaryCylinder4 S.Ω₃) :=
    fun _ hz => S.Q_sub_Ω₃ (hVq_sub (hmaps_Ψ hz)).1
  have hg_pb_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_pb z α β) U_z := by
    intro α β
    have hfn : (fun z => g_pb z α β) =
        fun z => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ψ_chart z μ α * S.g (Ψ_chart z) μ ν * jacobianMat4 Ψ_chart z ν β := by
      ext z; exact pullbackSym2_4_apply Ψ_chart S.g z α β
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((contDiffOn_pderiv4_top α hUz_open ((coordCLM4 μ).contDiff.comp_contDiffOn hΨ_cd)).mul
        ((S.vacuum.smooth μ ν).comp hΨ_cd hmaps_Ω)).mul
        (contDiffOn_pderiv4_top β hUz_open ((coordCLM4 ν).contDiff.comp_contDiffOn hΨ_cd)))
  have hp2_g_pb : ∀ y ∈ U_z, ∀ α β : Fin 4, pderiv4 2 (fun u => g_pb u α β) y = 0 := by
    intro y hy α β
    obtain ⟨r_b, hr_b_pos, hball⟩ := Metric.isOpen_iff.mp hUz_open y hy
    have hev : (fun s : ℝ => g_pb (y + s • basisVec4 2) α β) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => g_pb ![y 0, y 1, 0, y 3] α β := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_b_pos)] with s hs
      have hv : y + s • basisVec4 2 = ![y 0, y 1, y 2 + s, y 3] := by
        ext ν; fin_cases ν <;> simp [basisVec4_apply]
      rw [hv]
      exact congr_fun (congr_fun (hg_theta_indep y hy (y 2 + s)) α) β
    exact pderiv4_eq_of_hasDerivAt
      ((((hg_pb_cd α β).contDiffAt (hUz_open.mem_nhds hy)).of_le (by simp)).differentiableAt
        one_ne_zero)
      ((hasDerivAt_const 0 _).congr_of_eventuallyEq hev)
  have hfiber_g : ∀ y ∈ U_z,
      g_pb y 2 2 = y 0 ∧ g_pb y 2 3 = 1 ∧ g_pb y 3 2 = 1 ∧ g_pb y 3 3 = 0 :=
    hfiber_block
  have hπ00_maps : MapsTo (fun w : Vec4 => (![w 0, w 1, 0, 0] : Vec4)) U_z U_z :=
    fun w hw => ⟨hw.1, hw.2.1, by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
  -- 2. Choose open affine window `I_open = (-τ₂', τ₂')` around `0` inside `U_p` with `g(T, X_aff) = 0`
  let δ_in : ℝ := min (δ₁ / 2) (δ_pos / 2)
  have hδ_in_pos : 0 < δ_in := lt_min (half_pos hδ₁_pos) (half_pos hδ_pos_pos)
  have hδ_in_le1 : δ_in ≤ δ₁ := le_trans (min_le_left _ _) (half_le_self (le_of_lt hδ₁_pos))
  have hδ_in_lep : δ_in ≤ δ_pos := le_trans (min_le_right _ _) (half_le_self (le_of_lt hδ_pos_pos))
  have hτ_neg_in : τ_of_s (s₀ - δ_in) < 0 := by
    rw [← hτ_s₀]
    exact hτ_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hτ_pos_in : 0 < τ_of_s (s₀ + δ_in) := by
    rw [← hτ_s₀]
    exact hτ_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hpre_Up : IsOpen {τ : ℝ | γ_aff τ ∈ U_p} := hUp_open.preimage hγ_aff_cd.continuous
  have h0_pre_Up : (0 : ℝ) ∈ {τ : ℝ | γ_aff τ ∈ U_p} := by
    show spatialProj4 (γ_aff 0) ∈ V_q; rw [hγ_aff_0]; exact hq₀_Vq
  obtain ⟨r_Up, hr_Up_pos, hball_Up⟩ := Metric.isOpen_iff.mp hpre_Up 0 h0_pre_Up
  let τ₂' : ℝ := min (min τ₁ r_Up) (min (-τ_of_s (s₀ - δ_in)) (τ_of_s (s₀ + δ_in)))
  have hτ₂'_pos : 0 < τ₂' :=
    lt_min (lt_min hτ₁_pos hr_Up_pos) (lt_min (neg_pos.mpr hτ_neg_in) hτ_pos_in)
  let τ₂ : ℝ := τ₂' / 2
  have hτ₂_pos : 0 < τ₂ := half_pos hτ₂'_pos
  have hτ₂_lt : τ₂ < τ₂' := half_lt_self hτ₂'_pos
  let I_open : Set ℝ := Set.Ioo (-τ₂') τ₂'
  have hI_open : IsOpen I_open := isOpen_Ioo
  have hγ_Up_I : ∀ τ ∈ I_open, γ_aff τ ∈ U_p := by
    intro τ hτ
    apply hball_Up
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hle : τ₂' ≤ r_Up := le_trans (min_le_left _ _) (min_le_right _ _)
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hI_sub_τ₁ : ∀ τ ∈ I_open, τ ∈ Set.Icc (-τ₁) τ₁ := by
    intro τ hτ
    have hle : τ₂' ≤ τ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have horth_I : ∀ τ ∈ I_open,
      bilinForm4 (S.g (γ_aff τ)) (stationaryVec4 (γ_aff τ)) (X_aff τ) = 0 := by
    intro τ hτ
    have hle_l : τ_of_s (s₀ - δ_in) ≤ -τ₂' := by
      have : τ₂' ≤ -τ_of_s (s₀ - δ_in) := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hle_r : τ₂' ≤ τ_of_s (s₀ + δ_in) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hτ_im : τ ∈ τ_of_s '' Set.Icc (s₀ - δ_in) (s₀ + δ_in) := by
      apply intermediate_value_Icc (by linarith) hτ_cd.continuous.continuousOn
      exact ⟨le_trans hle_l (le_of_lt hτ.1), le_trans (le_of_lt hτ.2) hle_r⟩
    obtain ⟨s, hs_in, rfl⟩ := hτ_im
    have hs_δ₁ : s ∈ Set.Icc (s₀ - δ₁) (s₀ + δ₁) :=
      ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
    have hs_Ioo : s ∈ Set.Ioo a (s₀ + ε) :=
      ⟨lt_of_lt_of_le ha_lt_sδ₁ hs_δ₁.1, lt_of_le_of_lt hs_δ₁.2 (by linarith)⟩
    obtain ⟨hγ_eq, c, _, hX_eq⟩ := hreparam s hs_δ₁
    have horth_s := (hext_constr s hs_Ioo).2.2
    rw [hX_eq, ← hγ_eq, bilinForm4_smul_right, horth_s, mul_zero]
  -- 3. Pull back `γ_aff` to `z_γ := Ξ_chart ∘ γ_aff` on `I_open`
  let z_γ : ℝ → Vec4 := fun τ => Ξ_chart (γ_aff τ)
  let dz_γ : ℝ → Vec4 := fun τ α => dirDeriv4 (fun p => Ξ_chart p α) (γ_aff τ) (X_aff τ)
  let ddz_γ : ℝ → Vec4 := fun τ α => deriv (fun r => dz_γ r α) τ
  have hz_γ_Uz : ∀ τ ∈ I_open, z_γ τ ∈ U_z := fun τ hτ => hmaps_Ξ (hγ_Up_I τ hτ)
  have hz_γ_0 : z_γ 0 = 0 := by dsimp [z_γ]; rw [hγ_aff_0, hΞ_p₀]
  have hz_γ_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_γ I_open :=
    hΞ_cd.comp hγ_aff_cd.contDiffOn hγ_Up_I
  have hdz_γ_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => dz_γ τ α) I_open := by
    intro α
    exact ContDiffOn.sum fun ν _ =>
      (((coordCLM4 ν).contDiff.comp hX_aff_cd).contDiffOn).mul
        ((contDiffOn_pderiv4_top ν hUp_open
          ((coordCLM4 α).contDiff.comp_contDiffOn hΞ_cd)).comp hγ_aff_cd.contDiffOn hγ_Up_I)
  have hz_γ_hd : ∀ τ ∈ I_open, ∀ α : Fin 4,
      HasDerivAt (fun r => z_γ r α) (dz_γ τ α) τ := by
    intro τ hτ α
    have hΞ_d : DifferentiableAt ℝ (fun p => Ξ_chart p α) (γ_aff τ) :=
      ((((coordCLM4 α).contDiff.comp_contDiffOn hΞ_cd).contDiffAt
        (hUp_open.mem_nhds (hγ_Up_I τ hτ))).of_le (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec4 hΞ_d (haff_ode τ (hI_sub_τ₁ τ hτ)).2.1
  have hdz_γ_hd : ∀ τ ∈ I_open, ∀ α : Fin 4,
      HasDerivAt (fun r => dz_γ r α) (ddz_γ τ α) τ := by
    intro τ hτ α
    exact (((hdz_γ_cd α).contDiffAt (hI_open.mem_nhds hτ)).of_le
      (by simp)).differentiableAt one_ne_zero |>.hasDerivAt
  have hJ_dz_γ : ∀ τ ∈ I_open,
      (jacobianMat4 Ψ_chart (z_γ τ)).mulVec (dz_γ τ) = X_aff τ := by
    intro τ hτ
    obtain ⟨hdγ, _, _⟩ := euler_lagrange_pullback_at4 S hUz_open hΨ_cd hmaps_Ω
      (hz_γ_Uz τ hτ) (hz_γ_hd τ hτ) (hdz_γ_hd τ hτ)
    have hev_Ψ : ∀ σ : Fin 4, (fun r => γ_aff r σ) =ᶠ[𝓝 τ] fun r => Ψ_chart (z_γ r) σ := by
      intro σ
      filter_upwards [hI_open.mem_nhds hτ] with r hr
      exact (congr_fun (hright (γ_aff r) (hγ_Up_I r hr)) σ).symm
    ext σ
    exact ((hdγ σ).congr_of_eventuallyEq (hev_Ψ σ)).unique ((haff_ode τ (hI_sub_τ₁ τ hτ)).2.1 σ)
  have hdz_γ_0 : dz_γ 0 = lam₀ • basisVec4 2 := by
    have h0_I : (0 : ℝ) ∈ I_open := ⟨neg_lt_zero.mpr hτ₂'_pos, hτ₂'_pos⟩
    have hJ0 := hJ_dz_γ 0 h0_I
    rw [hz_γ_0, hX_aff_0, hv₀_col] at hJ0
    have hcol2 : (jacobianMat4 Ψ_chart 0).mulVec (lam₀ • basisVec4 2) =
        lam₀ • stationaryVec4 p₀ := by
      ext μ
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
        add_zero, zero_add]
      rw [hjac_col2 0 (by simp [flatChartBox4, hδ_x_pos, hδ_ϕ_pos]) μ, hΨ_0]
      ring
    rw [← hcol2] at hJ0
    have huJ0 : IsUnit (jacobianMat4 Ψ_chart 0).det :=
      (hdet_symm_neg 0 (by simp [flatChartBox4, hδ_x_pos, hδ_ϕ_pos])).1
    have hinv := congr_arg (jacobianMat4 Ψ_chart 0)⁻¹.mulVec hJ0
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huJ0, Matrix.one_mulVec] using hinv
  have hp2_γ_I : ∀ τ ∈ I_open, (∑ β : Fin 4, g_pb (z_γ τ) 2 β * dz_γ τ β) = 0 := by
    intro τ hτ
    have h1 : (∑ β : Fin 4, g_pb (z_γ τ) 2 β * dz_γ τ β) =
        bilinForm4 (S.g (Ψ_chart (z_γ τ)))
          (fun μ => jacobianMat4 Ψ_chart (z_γ τ) μ 2)
          ((jacobianMat4 Ψ_chart (z_γ τ)).mulVec (dz_γ τ)) := by
      unfold bilinForm4
      simp only [g_pb, pullbackSym2_4_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    have hT_col : (fun μ => jacobianMat4 Ψ_chart (z_γ τ) μ 2) =
        stationaryVec4 (Ψ_chart (z_γ τ)) :=
      funext (hjac_col2 (z_γ τ) (hz_γ_Uz τ hτ))
    rw [h1, hT_col, hJ_dz_γ τ hτ, hright (γ_aff τ) (hγ_Up_I τ hτ)]
    exact horth_I τ hτ
  -- Frontier & `closure O \ O` membership on `[-τ₂, 0)` and `closure O` on `[-τ₂, 0]`
  have hneg_fr_pos : ∀ τ ∈ Set.Icc (-τ₂) 0, τ < 0 →
      0 < z_γ τ 0 ∧ ![z_γ τ 0, z_γ τ 1] ∈ closure O \ O := by
    intro τ hτ hτ_lt
    have hτ_I : τ ∈ I_open := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨s, hs_δ₁, hs_eq, hs_lt_fn⟩ := hsurj_neg τ ⟨(hI_sub_τ₁ τ hτ_I).1, hτ.2⟩
    have hs_δ₁' : s ∈ Set.Icc (s₀ - δ₁) (s₀ + δ₁) := ⟨hs_δ₁.1, by linarith [hs_δ₁.2, hδ₁_pos]⟩
    have hs_lt : s < s₀ := hs_lt_fn hτ_lt
    have hs_gt_in : s₀ - δ_in < s := by
      by_contra hle; push Not at hle
      have hmono_le : τ_of_s s ≤ τ_of_s (s₀ - δ_in) := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hτ_mono hs_δ₁' ⟨by linarith, by linarith⟩ hlt)
      have hle_τ₂' : τ₂' ≤ -τ_of_s (s₀ - δ_in) := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [hτ.1, hs_eq]
    have hs_Ioo_a : s ∈ Set.Ioo a s₀ := ⟨lt_of_lt_of_le (by linarith) (le_of_lt hs_gt_in), hs_lt⟩
    have hγ_eq : γ_ext s = γ_aff τ := by rw [← hs_eq]; exact (hreparam s hs_δ₁').1
    have hpos_s : 0 < killingNorm4 stationaryVec4 S.g (γ_ext s) :=
      hpos_near s ⟨by linarith, by linarith⟩ (ne_of_lt hs_lt)
    have hz0_pos : 0 < z_γ τ 0 := by
      dsimp [z_γ]; rw [hΞ0_eq (γ_aff τ) (hγ_Up_I τ hτ_I), ← hγ_eq]; exact hpos_s
    have hΨz : Ψ_chart (z_γ τ) = γ_ext s := by
      dsimp [z_γ]; rw [hright (γ_aff τ) (hγ_Up_I τ hτ_I), hγ_eq]
    refine ⟨hz0_pos, (hfrontier_iff (z_γ τ) (hz_γ_Uz τ hτ_I) hz0_pos).mp ?_⟩
    rw [hΨz]; exact h_before s hs_Ioo_a
  have hneg_clO : ∀ τ ∈ Set.Icc (-τ₂) 0, ![z_γ τ 0, z_γ τ 1] ∈ closure O := by
    intro τ hτ
    rcases lt_or_eq_of_le hτ.2 with hlt | rfl
    · exact (hneg_fr_pos τ hτ hlt).2.1
    · rw [Metric.mem_closure_iff]
      intro r hr
      have h0_I : (0 : ℝ) ∈ I_open := ⟨neg_lt_zero.mpr hτ₂'_pos, hτ₂'_pos⟩
      have hc2 : ContinuousAt (fun t : ℝ => (![z_γ t 0, z_γ t 1] : Vec2)) 0 := by
        rw [continuousAt_pi]; intro i; fin_cases i
        · exact (hz_γ_hd 0 h0_I 0).continuousAt
        · exact (hz_γ_hd 0 h0_I 1).continuousAt
      obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousAt_iff.mp hc2 (r / 2) (half_pos hr)
      let t₁ : ℝ := -min (τ₂ / 2) (δ_c / 2)
      have ht₁_neg : t₁ < 0 := neg_lt_zero.mpr (lt_min (half_pos hτ₂_pos) (half_pos hδ_c_pos))
      have ht₁_Icc : t₁ ∈ Set.Icc (-τ₂) 0 := by
        refine ⟨?_, le_of_lt ht₁_neg⟩
        have : min (τ₂ / 2) (δ_c / 2) ≤ τ₂ / 2 := min_le_left _ _
        dsimp [t₁]; linarith
      have ht₁_cl : (![z_γ t₁ 0, z_γ t₁ 1] : Vec2) ∈ closure O :=
        (hneg_fr_pos t₁ ht₁_Icc ht₁_neg).2.1
      obtain ⟨y, hy_O, hy_dist⟩ := Metric.mem_closure_iff.mp ht₁_cl (r / 2) (half_pos hr)
      have hdt₁ : dist t₁ 0 < δ_c := by
        rw [Real.dist_eq, sub_zero, abs_of_neg ht₁_neg]
        have : min (τ₂ / 2) (δ_c / 2) ≤ δ_c / 2 := min_le_right _ _
        dsimp [t₁]; linarith
      have hd_z := hδ_c hdt₁
      refine ⟨y, hy_O, ?_⟩
      have htr := dist_triangle (![z_γ 0 0, z_γ 0 1] : Vec2) (![z_γ t₁ 0, z_γ t₁ 1] : Vec2) y
      rw [dist_comm] at hd_z
      linarith
  -- Reduced equations satisfied by `z_γ` on `[-τ₂, 0]`
  let ℓ_γ : ℝ → ℝ := fun r => ∑ β : Fin 4, g_pb (z_γ r) 3 β * dz_γ r β
  let dp3_γ : ℝ → ℝ := fun τ =>
    ∑ β : Fin 4,
      (dirDeriv4 (fun y => g_pb y 3 β) (z_γ τ) (dz_γ τ) * dz_γ τ β +
       g_pb (z_γ τ) 3 β * ddz_γ τ β)
  have hγ_red_eq : ∀ τ ∈ Set.Icc (-τ₂) 0,
      HasDerivAt ℓ_γ (dp3_γ τ) τ ∧
      dp3_γ τ + ℓ_γ τ * (α_fn (z_γ τ) 0 * dz_γ τ 0 + α_fn (z_γ τ) 1 * dz_γ τ 1) = 0 ∧
      ∀ i : Fin 2,
        (∑ j : Fin 2, σ₀ (z_γ τ) i j * ddz_γ τ (horizIdx4 j)) +
        (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_γ τ) *
            dz_γ τ (horizIdx4 k) * dz_γ τ (horizIdx4 j)) -
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 i) (fun w => σ₀ w j k) (z_γ τ) *
            dz_γ τ (horizIdx4 j) * dz_γ τ (horizIdx4 k)) +
        (z_γ τ 0 * α_fn (z_γ τ) i -
          (1 / 2 : ℝ) * (if (0 : Fin 2) = i then 1 else 0)) * (ℓ_γ τ) ^ 2 = 0 := by
    intro τ hτ
    have hτ_I : τ ∈ I_open := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hz_ev : ∀ᶠ r in 𝓝 τ, z_γ r ∈ U_z := by
      filter_upwards [hI_open.mem_nhds hτ_I] with r hr; exact hz_γ_Uz r hr
    have hp2_ev : (fun r => ∑ β : Fin 4, g_pb (z_γ r) 2 β * dz_γ r β) =ᶠ[𝓝 τ] fun _ => 0 := by
      filter_upwards [hI_open.mem_nhds hτ_I] with r hr; exact hp2_γ_I r hr
    obtain ⟨hσ_c, hpσ_c, hp3_c, hcurv_c⟩ :=
      hclosure_id (z_γ τ) (hz_γ_Uz τ hτ_I) (hneg_clO τ hτ)
    obtain ⟨hdp_hd, _, hel3, hel_h⟩ :=
      flat_fiber_reduced_el_identities4 hUz_open hπ00_maps hg_pb_cd
        (fun y hy => (hdet_symm_neg y hy).2.1) hfiber_g hp2_g_pb α_fn
        hz_ev (hz_γ_hd τ hτ_I) (hdz_γ_hd τ hτ_I) hp2_ev hσ_c hpσ_c hp3_c hcurv_c
    dsimp at hdp_hd hel3 hel_h
    -- Pullback Euler–Lagrange vanishes for `γ_aff`
    obtain ⟨hdγ_el, hddγ_el, hel_pb⟩ :=
      euler_lagrange_pullback_at4 S hUz_open hΨ_cd hmaps_Ω
        (hz_γ_Uz τ hτ_I) (hz_γ_hd τ hτ_I) (hdz_γ_hd τ hτ_I)
    have hddγ_eq : ∀ ρ : Fin 4,
        ((∑ α : Fin 4, jacobianMat4 Ψ_chart (z_γ τ) ρ α * ddz_γ τ α) +
         (∑ α : Fin 4, ∑ β : Fin 4,
           pderiv4 β (pderiv4 α (fun y => Ψ_chart y ρ)) (z_γ τ) * dz_γ τ α * dz_γ τ β)) =
        -∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (γ_aff τ) ρ μ ν * X_aff τ μ * X_aff τ ν := by
      intro ρ
      have hev_d : (fun r => X_aff r ρ) =ᶠ[𝓝 τ]
          fun r => ((jacobianMat4 Ψ_chart (z_γ r)).mulVec (dz_γ r)) ρ := by
        filter_upwards [hI_open.mem_nhds hτ_I] with r hr; exact (congr_fun (hJ_dz_γ r hr) ρ).symm
      exact ((hddγ_el ρ).congr_of_eventuallyEq hev_d).unique
        ((haff_ode τ (hI_sub_τ₁ τ hτ_I)).2.2 ρ)
    have hel_zero : ∀ μ : Fin 4,
        (∑ β : Fin 4,
          (dirDeriv4 (fun y => g_pb y μ β) (z_γ τ) (dz_γ τ) * dz_γ τ β +
           g_pb (z_γ τ) μ β * ddz_γ τ β)) -
        (1 / 2 : ℝ) *
          (∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun y => g_pb y α β) (z_γ τ) * dz_γ τ α * dz_γ τ β) = 0 := by
      intro μ
      have huniq := (hdp_hd μ).unique (hel_pb μ)
      have hacc0 : ∀ ρ : Fin 4,
          ((∑ α : Fin 4, jacobianMat4 Ψ_chart (z_γ τ) ρ α * ddz_γ τ α) +
           (∑ α : Fin 4, ∑ β : Fin 4,
             pderiv4 β (pderiv4 α (fun y => Ψ_chart y ρ)) (z_γ τ) * dz_γ τ α * dz_γ τ β)) +
          (∑ σ : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (Ψ_chart (z_γ τ)) ρ σ ν *
              ((jacobianMat4 Ψ_chart (z_γ τ)).mulVec (dz_γ τ)) σ *
              ((jacobianMat4 Ψ_chart (z_γ τ)).mulVec (dz_γ τ)) ν) = 0 := by
        intro ρ
        rw [hddγ_eq ρ, hJ_dz_γ τ hτ_I, hright (γ_aff τ) (hγ_Up_I τ hτ_I)]
        ring
      simp only [hacc0, mul_zero, Finset.sum_const_zero, add_zero] at huniq
      linarith only [huniq]
    refine ⟨hdp_hd 3, ?_, fun i => ?_⟩
    · rw [← hel3]; exact hel_zero 3
    · rw [← hel_h i, hel_zero (horizIdx4 i), hel_zero 3, mul_zero, sub_zero]
  -- 4. Reflected horizontal/momentum data `(x_r, v_r, ℓ_r)` and `Fin 3 → ℝ` smooth ODE for `(τ, ϕ_r, θ_r)`
  let x_r : ℝ → Vec2 := fun τ => ![z_γ (-τ) 0, z_γ (-τ) 1]
  let v_r : ℝ → Vec2 := fun τ => ![-dz_γ (-τ) 0, -dz_γ (-τ) 1]
  let ℓ_r : ℝ → ℝ := fun τ => ℓ_γ (-τ)
  let U3 : Set (Fin 3 → ℝ) := {y | |y 0| < τ₂' ∧ |y 1| < δ_ϕ}
  have hU3_open : IsOpen U3 :=
    (isOpen_lt (continuous_apply 0).abs continuous_const).inter
      (isOpen_lt (continuous_apply 1).abs continuous_const)
  have h0_U3 : (![0, 0, 0] : Fin 3 → ℝ) ∈ U3 := by
    show |(0 : ℝ)| < τ₂' ∧ |(0 : ℝ)| < δ_ϕ
    simpa using ⟨hτ₂'_pos, hδ_ϕ_pos⟩
  let z_ref : (Fin 3 → ℝ) → Vec4 := fun y => ![x_r (y 0) 0, x_r (y 0) 1, 0, y 1]
  have hz_ref_maps : MapsTo z_ref U3 U_z := by
    intro y hy
    have hneg_I : -(y 0) ∈ I_open := by
      obtain ⟨h1, h2⟩ := abs_lt.mp hy.1
      exact ⟨by linarith, by linarith⟩
    have hz_neg := hz_γ_Uz (-(y 0)) hneg_I
    exact ⟨hz_neg.1, hz_neg.2.1, hy.2⟩
  have hneg_maps3 : MapsTo (fun y : Fin 3 → ℝ => -(y 0)) U3 I_open := by
    intro y hy
    obtain ⟨h1, h2⟩ := abs_lt.mp hy.1
    exact ⟨by linarith, by linarith⟩
  have hy0_neg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => -(y 0)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.neg
  have hz_ref_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_ref U3 := by
    refine contDiffOn_pi.mpr fun ν => ?_
    fin_cases ν
    · exact ((coordCLM4 0).contDiff.comp_contDiffOn hz_γ_cd).comp
        hy0_neg_cd.contDiffOn hneg_maps3
    · exact ((coordCLM4 1).contDiff.comp_contDiffOn hz_γ_cd).comp
        hy0_neg_cd.contDiffOn hneg_maps3
    · exact contDiffOn_const
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.contDiffOn
  have hℓ_γ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ℓ_γ I_open :=
    ContDiffOn.sum fun β _ =>
      ((hg_pb_cd 3 β).comp hz_γ_cd hz_γ_Uz).mul (hdz_γ_cd β)
  let F3 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y =>
    ![1,
      -x_r (y 0) 0 * ℓ_r (y 0) -
        flatOmegaPhi4 g_pb (z_ref y) 0 * v_r (y 0) 0 -
        flatOmegaPhi4 g_pb (z_ref y) 1 * v_r (y 0) 1,
      ℓ_r (y 0) -
        flatOmegaTheta4 g_pb (z_ref y) 0 * v_r (y 0) 0 -
        flatOmegaTheta4 g_pb (z_ref y) 1 * v_r (y 0) 1]
  have hF3_cd : ContDiffOn ℝ (⊤ : ℕ∞) F3 U3 := by
    have hx0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => x_r (y 0) 0) U3 :=
      ((coordCLM4 0).contDiff.comp_contDiffOn hz_γ_cd).comp hy0_neg_cd.contDiffOn hneg_maps3
    have hℓ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => ℓ_r (y 0)) U3 :=
      hℓ_γ_cd.comp hy0_neg_cd.contDiffOn hneg_maps3
    have hv0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => v_r (y 0) 0) U3 :=
      ((hdz_γ_cd 0).comp hy0_neg_cd.contDiffOn hneg_maps3).neg
    have hv1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => v_r (y 0) 1) U3 :=
      ((hdz_γ_cd 1).comp hy0_neg_cd.contDiffOn hneg_maps3).neg
    have hωθ_ref : ∀ i : Fin 2,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => flatOmegaTheta4 g_pb (z_ref y) i) U3 :=
      fun i => (hg_pb_cd 3 (horizIdx4 i)).comp hz_ref_cd hz_ref_maps
    have hωϕ_ref : ∀ i : Fin 2,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => flatOmegaPhi4 g_pb (z_ref y) i) U3 :=
      fun i => ((hg_pb_cd 2 (horizIdx4 i)).comp hz_ref_cd hz_ref_maps).sub
        (hx0_cd.mul (hωθ_ref i))
    refine contDiffOn_pi.mpr fun j => ?_
    fin_cases j
    · exact contDiffOn_const
    · exact ((hx0_cd.neg.mul hℓ_cd).sub ((hωϕ_ref 0).mul hv0_cd)).sub ((hωϕ_ref 1).mul hv1_cd)
    · exact (hℓ_cd.sub ((hωθ_ref 0).mul hv0_cd)).sub ((hωθ_ref 1).mul hv1_cd)
  obtain ⟨V3, F3_cut, Φ3_cut, hV3_open, hK3_V3, hV3_sub, _, hF3_eq, hΦ3_cd, hΦ3_0, _, hΦ3_ode⟩ :=
    exists_global_cutoff_ode_flow_fin hU3_open (isCompact_singleton (x := (![0, 0, 0] : Fin 3 → ℝ)))
      (singleton_subset_iff.mpr h0_U3) hF3_cd
  let y_sol : ℝ → Fin 3 → ℝ := fun τ => Φ3_cut τ ![0, 0, 0]
  have hy_sol_cd : ContDiff ℝ (⊤ : ℕ∞) y_sol :=
    hΦ3_cd.comp (contDiff_id.prodMk contDiff_const)
  have hy_sol_0 : y_sol 0 = ![0, 0, 0] := hΦ3_0 _
  have hpre_V3 : IsOpen {τ : ℝ | y_sol τ ∈ V3} := hV3_open.preimage hy_sol_cd.continuous
  have h0_pre_V3 : (0 : ℝ) ∈ {τ : ℝ | y_sol τ ∈ V3} := by
    show y_sol 0 ∈ V3; rw [hy_sol_0]; exact hK3_V3 (Set.mem_singleton _)
  obtain ⟨r_V3, hr_V3_pos, hball_V3⟩ := Metric.isOpen_iff.mp hpre_V3 0 h0_pre_V3
  let τ₃' : ℝ := min τ₂ r_V3
  have hτ₃'_pos : 0 < τ₃' := lt_min hτ₂_pos hr_V3_pos
  let τ₃ : ℝ := τ₃' / 2
  have hτ₃_pos : 0 < τ₃ := half_pos hτ₃'_pos
  have hτ₃_lt : τ₃ < τ₃' := half_lt_self hτ₃'_pos
  let J_open : Set ℝ := Set.Ioo (-τ₃') τ₃'
  have hJ_open : IsOpen J_open := isOpen_Ioo
  have hy_V3_J : ∀ τ ∈ J_open, y_sol τ ∈ V3 := by
    intro τ hτ
    apply hball_V3
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have : τ₃' ≤ r_V3 := min_le_right _ _
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hneg_J_in_I : ∀ τ ∈ J_open, -τ ∈ I_open := by
    intro τ hτ
    have : τ₃' ≤ τ₂ := min_le_left _ _
    exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hy_sol_0_eq : ∀ τ ∈ J_open, y_sol τ 0 = τ := by
    have hdiff0 : ∀ r ∈ J_open, HasDerivAt (fun s => y_sol s 0 - s) 0 r := by
      intro r hr
      have hd1 := hΦ3_ode r ![0, 0, 0] 0
      change HasDerivAt (fun s => y_sol s 0) (F3_cut (y_sol r) 0) r at hd1
      rw [hF3_eq (y_sol r) (hy_V3_J r hr)] at hd1
      have hd1' : HasDerivAt (fun s => y_sol s 0) 1 r := hd1
      simpa only [sub_self] using hd1'.fun_sub (hasDerivAt_id' r)
    intro τ hτ
    have h0_J : (0 : ℝ) ∈ J_open := ⟨neg_lt_zero.mpr hτ₃'_pos, hτ₃'_pos⟩
    have hsub_J : Set.Icc (min 0 τ) (max 0 τ) ⊆ J_open := by
      intro r hr
      exact ⟨lt_of_lt_of_le (lt_min h0_J.1 hτ.1) hr.1,
        lt_of_le_of_lt hr.2 (max_lt h0_J.2 hτ.2)⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => y_sol s 0 - s) (f' := fun _ => (0 : ℝ)) (C := 0)
      (fun r hr => (hdiff0 r (hsub_J hr)).hasDerivWithinAt)
      (fun _ _ => by simp)
      (convex_Icc (min 0 τ) (max 0 τ))
      ⟨min_le_right 0 τ, le_max_right 0 τ⟩
      ⟨min_le_left 0 τ, le_max_left 0 τ⟩
    rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff] at hmvt
    have h0v : y_sol 0 0 - 0 = 0 := by rw [hy_sol_0]; simp
    linarith [hmvt, h0v]
  -- 5. Assemble reflected curve `z_r` on `J_open` and verify `EL_μ = 0` on `[0, τ₃]`
  let ϕ_r : ℝ → ℝ := fun τ => y_sol τ 1
  let θ_r : ℝ → ℝ := fun τ => y_sol τ 2
  let z_r : ℝ → Vec4 := fun τ => ![x_r τ 0, x_r τ 1, θ_r τ, ϕ_r τ]
  let dz_r : ℝ → Vec4 := fun τ => ![v_r τ 0, v_r τ 1, F3 (y_sol τ) 2, F3 (y_sol τ) 1]
  let ddz_r : ℝ → Vec4 := fun τ α => deriv (fun r => dz_r r α) τ
  have hz_r_Uz : ∀ τ ∈ J_open, z_r τ ∈ U_z := by
    intro τ hτ
    have hyU3 : y_sol τ ∈ U3 := hV3_sub (hy_V3_J τ hτ)
    have hz_neg := hz_γ_Uz (-τ) (hneg_J_in_I τ hτ)
    exact ⟨hz_neg.1, hz_neg.2.1, hyU3.2⟩
  have hg_zr_eq : ∀ τ ∈ J_open, g_pb (z_r τ) = g_pb (z_ref (y_sol τ)) := by
    intro τ hτ
    have h1 := hg_theta_indep (z_r τ) (hz_r_Uz τ hτ) (θ_r τ)
    have hzr_eta : (![z_r τ 0, z_r τ 1, θ_r τ, z_r τ 3] : Vec4) = z_r τ := by
      ext ν; fin_cases ν <;> rfl
    have hzref_eta : (![z_r τ 0, z_r τ 1, 0, z_r τ 3] : Vec4) = z_ref (y_sol τ) := by
      ext ν; fin_cases ν <;> simp [z_r, z_ref, ϕ_r, hy_sol_0_eq τ hτ]
    rw [hzr_eta, hzref_eta] at h1
    exact h1
  have hz_r_hd : ∀ τ ∈ J_open, ∀ α : Fin 4,
      HasDerivAt (fun r => z_r r α) (dz_r τ α) τ := by
    intro τ hτ α
    fin_cases α
    · exact ((hz_γ_hd (-τ) (hneg_J_in_I τ hτ) 0).comp τ (hasDerivAt_neg τ)).congr_deriv
        (by dsimp [dz_r, v_r]; ring)
    · exact ((hz_γ_hd (-τ) (hneg_J_in_I τ hτ) 1).comp τ (hasDerivAt_neg τ)).congr_deriv
        (by dsimp [dz_r, v_r]; ring)
    · have hd := hΦ3_ode τ ![0, 0, 0] 2
      change HasDerivAt θ_r (F3_cut (y_sol τ) 2) τ at hd
      rw [hF3_eq (y_sol τ) (hy_V3_J τ hτ)] at hd
      exact hd
    · have hd := hΦ3_ode τ ![0, 0, 0] 1
      change HasDerivAt ϕ_r (F3_cut (y_sol τ) 1) τ at hd
      rw [hF3_eq (y_sol τ) (hy_V3_J τ hτ)] at hd
      exact hd
  have hdz_r_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => dz_r τ α) J_open := by
    have hF3_y_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => F3 (y_sol τ)) J_open :=
      hF3_cd.comp hy_sol_cd.contDiffOn fun τ hτ => hV3_sub (hy_V3_J τ hτ)
    intro α; fin_cases α
    · exact ((hdz_γ_cd 0).comp contDiff_neg.contDiffOn hneg_J_in_I).neg
    · exact ((hdz_γ_cd 1).comp contDiff_neg.contDiffOn hneg_J_in_I).neg
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.comp_contDiffOn
        hF3_y_cd
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.comp_contDiffOn
        hF3_y_cd
  have hdz_r_hd : ∀ τ ∈ J_open, ∀ α : Fin 4,
      HasDerivAt (fun r => dz_r r α) (ddz_r τ α) τ := fun τ hτ α =>
    (((hdz_r_cd α).contDiffAt (hJ_open.mem_nhds hτ)).of_le
      (by simp)).differentiableAt one_ne_zero |>.hasDerivAt
  have hddz_r_horiz : ∀ τ ∈ J_open, ∀ i : Fin 2,
      ddz_r τ (horizIdx4 i) = ddz_γ (-τ) (horizIdx4 i) := by
    intro τ hτ i
    have hd1 := hdz_r_hd τ hτ (horizIdx4 i)
    have hd2 : HasDerivAt (fun r => dz_r r (horizIdx4 i)) (ddz_γ (-τ) (horizIdx4 i)) τ := by
      fin_cases i
      · dsimp [horizIdx4]
        exact (((hdz_γ_hd (-τ) (hneg_J_in_I τ hτ) 0).comp τ (hasDerivAt_neg τ)).neg).congr_deriv
          (by ring)
      · dsimp [horizIdx4]
        exact (((hdz_γ_hd (-τ) (hneg_J_in_I τ hτ) 1).comp τ (hasDerivAt_neg τ)).neg).congr_deriv
          (by ring)
    exact hd1.unique hd2
  have hp3_r_J : ∀ τ ∈ J_open, (∑ β : Fin 4, g_pb (z_r τ) 3 β * dz_r τ β) = ℓ_r τ := by
    intro τ hτ
    obtain ⟨_, _, h32, h33⟩ := hfiber_g (z_r τ) (hz_r_Uz τ hτ)
    have hg_eq := hg_zr_eq τ hτ
    have hy0 := hy_sol_0_eq τ hτ
    have hθ0 : g_pb (z_r τ) 3 0 = flatOmegaTheta4 g_pb (z_ref (y_sol τ)) 0 :=
      congr_fun (congr_fun hg_eq 3) 0
    have hθ1 : g_pb (z_r τ) 3 1 = flatOmegaTheta4 g_pb (z_ref (y_sol τ)) 1 :=
      congr_fun (congr_fun hg_eq 3) 1
    simp only [Fin.sum_univ_four, h32, h33, hθ0, hθ1, one_mul]
    dsimp [dz_r, F3]
    rw [hy0]; ring
  have hp2_r_J : ∀ τ ∈ J_open, (∑ β : Fin 4, g_pb (z_r τ) 2 β * dz_r τ β) = 0 := by
    intro τ hτ
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_g (z_r τ) (hz_r_Uz τ hτ)
    have hg_eq := hg_zr_eq τ hτ
    have hy0 := hy_sol_0_eq τ hτ
    have hp3 := hp3_r_J τ hτ
    have hdecomp : (∑ β : Fin 4, g_pb (z_r τ) 2 β * dz_r τ β) =
        z_r τ 0 * (∑ β : Fin 4, g_pb (z_r τ) 3 β * dz_r τ β) +
        (flatOmegaPhi4 g_pb (z_r τ) 0 * dz_r τ 0 +
         flatOmegaPhi4 g_pb (z_r τ) 1 * dz_r τ 1 + dz_r τ 3) := by
      dsimp [flatOmegaPhi4]
      simp only [Fin.sum_univ_four, h22, h23, h32, h33]
      ring
    rw [hdecomp, hp3]
    have hz0_ref : z_r τ 0 = z_ref (y_sol τ) 0 := by simp [z_r, z_ref, hy0]
    have hϕ0 : flatOmegaPhi4 g_pb (z_r τ) 0 = flatOmegaPhi4 g_pb (z_ref (y_sol τ)) 0 := by
      dsimp [flatOmegaPhi4]
      rw [congr_fun (congr_fun hg_eq 2) 0, congr_fun (congr_fun hg_eq 3) 0, hz0_ref]
    have hϕ1 : flatOmegaPhi4 g_pb (z_r τ) 1 = flatOmegaPhi4 g_pb (z_ref (y_sol τ)) 1 := by
      dsimp [flatOmegaPhi4]
      rw [congr_fun (congr_fun hg_eq 2) 1, congr_fun (congr_fun hg_eq 3) 1, hz0_ref]
    dsimp [dz_r]
    rw [hϕ0, hϕ1]
    dsimp [F3, z_r]
    rw [hy0]; ring
  -- Verify `γ_r := Ψ_chart ∘ z_r` satisfies the affine geodesic ODE on `[0, τ₃]` with `(p₀, v_ext s₀)`
  let γ_r : ℝ → Vec4 := fun τ => Ψ_chart (z_r τ)
  let X_r : ℝ → Vec4 := fun τ => (jacobianMat4 Ψ_chart (z_r τ)).mulVec (dz_r τ)
  have hz_r_0 : z_r 0 = 0 := by
    ext ν; fin_cases ν <;> simp [z_r, x_r, hz_γ_0, θ_r, ϕ_r, hy_sol_0]
  have hdz_r_0 : dz_r 0 = dz_γ 0 := by
    have h0_Uz : (0 : Vec4) ∈ U_z := by simp [U_z, flatChartBox4, hδ_x_pos, hδ_ϕ_pos]
    obtain ⟨_, _, h32, h33⟩ := hfiber_g 0 h0_Uz
    have hℓ0 : ℓ_r 0 = lam₀ := by
      dsimp [ℓ_r, ℓ_γ]
      rw [neg_zero, hz_γ_0, hdz_γ_0]
      simp only [Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, h32, h33]
      ring
    ext ν; fin_cases ν
    · simp [dz_r, v_r, hdz_γ_0, basisVec4_apply]
    · simp [dz_r, v_r, hdz_γ_0, basisVec4_apply]
    · simp [dz_r, F3, hy_sol_0, v_r, hdz_γ_0, hℓ0, basisVec4_apply]
    · simp [dz_r, F3, hy_sol_0, x_r, hz_γ_0, v_r, hdz_γ_0, basisVec4_apply]
  have hγ_r_0 : γ_r 0 = γ_ext s₀ := by dsimp [γ_r]; rw [hz_r_0, hΨ_0]
  have hX_r_0 : X_r 0 = v_ext s₀ := by
    have h0_I : (0 : ℝ) ∈ I_open := ⟨neg_lt_zero.mpr hτ₂'_pos, hτ₂'_pos⟩
    dsimp [X_r]; rw [hz_r_0, hdz_r_0, ← hz_γ_0, hJ_dz_γ 0 h0_I, hX_aff_0]
  have hγ_r_ode : ∀ τ ∈ Set.Icc 0 τ₃,
      γ_r τ ∈ stationaryCylinder4 S.Ω₃ ∧
      (∀ μ : Fin 4, HasDerivAt (fun r => γ_r r μ) (X_r τ μ) τ) ∧
      (∀ σ : Fin 4, HasDerivAt (fun r => X_r r σ)
        (-∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (γ_r τ) σ μ ν * X_r τ μ * X_r τ ν) τ) := by
    intro τ hτ
    have hτ_J : τ ∈ J_open := ⟨by linarith [hτ.1], lt_of_le_of_lt hτ.2 hτ₃_lt⟩
    have hneg_Icc : -τ ∈ Set.Icc (-τ₂) 0 := by
      have : τ₃' ≤ τ₂ := min_le_left _ _
      exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hz_ev : ∀ᶠ r in 𝓝 τ, z_r r ∈ U_z := by
      filter_upwards [hJ_open.mem_nhds hτ_J] with r hr; exact hz_r_Uz r hr
    have hp2_ev : (fun r => ∑ β : Fin 4, g_pb (z_r r) 2 β * dz_r r β) =ᶠ[𝓝 τ] fun _ => 0 := by
      filter_upwards [hJ_open.mem_nhds hτ_J] with r hr; exact hp2_r_J r hr
    have hx_cl : (![z_r τ 0, z_r τ 1] : Vec2) ∈ closure O := hneg_clO (-τ) hneg_Icc
    obtain ⟨hσ_c, hpσ_c, hp3_c, hcurv_c⟩ :=
      hclosure_id (z_r τ) (hz_r_Uz τ hτ_J) hx_cl
    obtain ⟨hdp_hd, hel2, hel3, hel_h⟩ :=
      flat_fiber_reduced_el_identities4 hUz_open hπ00_maps hg_pb_cd
        (fun y hy => (hdet_symm_neg y hy).2.1) hfiber_g hp2_g_pb α_fn
        hz_ev (hz_r_hd τ hτ_J) (hdz_r_hd τ hτ_J) hp2_ev hσ_c hpσ_c hp3_c hcurv_c
    dsimp at hdp_hd hel2 hel3 hel_h
    obtain ⟨hd_ℓ_neg, hel3_neg, hel_h_neg⟩ := hγ_red_eq (-τ) hneg_Icc
    -- Coefficient agreement between `z_r τ` and `z_γ (-τ)` (depends only on `(z 0, z 1)`)
    have hα_eq : α_fn (z_r τ) = α_fn (z_γ (-τ)) := rfl
    have hpσ₀_eq : ∀ (k i j : Fin 2),
        pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_r τ) =
        pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_γ (-τ)) := by
      intro k i j
      have hfn : (fun s : ℝ => σ₀ (z_r τ + s • basisVec4 (horizIdx4 k)) i j) =
          fun s : ℝ => σ₀ (z_γ (-τ) + s • basisVec4 (horizIdx4 k)) i j := by
        ext s; dsimp [σ₀, z_r, x_r]
      have hd_zr : DifferentiableAt ℝ (fun w => σ₀ w i j) (z_r τ) := by
        have hπ_d : DifferentiableAt ℝ (fun w : Vec4 => (![w 0, w 1, 0, 0] : Vec4)) (z_r τ) := by
          rw [differentiableAt_pi]; intro ν; fin_cases ν
          · exact differentiableAt_coord4 0 _
          · exact differentiableAt_coord4 1 _
          · exact differentiableAt_const 0
          · exact differentiableAt_const 0
        have hz00 : (![z_r τ 0, z_r τ 1, 0, 0] : Vec4) ∈ U_z :=
          ⟨(hz_r_Uz τ hτ_J).1, (hz_r_Uz τ hτ_J).2.1, by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
        have hσ_cd_ij : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatSigmaMat2 g_pb y i j) U_z := by
          show ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => g_pb y (horizIdx4 i) (horizIdx4 j) -
              y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
              flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
              flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j) U_z
          have hy0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => y 0) U_z := (coordCLM4 0).contDiff.contDiffOn
          have hθ : ∀ m : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatOmegaTheta4 g_pb y m) U_z :=
            fun m => hg_pb_cd 3 (horizIdx4 m)
          have hϕ : ∀ m : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatOmegaPhi4 g_pb y m) U_z :=
            fun m => (hg_pb_cd 2 (horizIdx4 m)).sub (hy0.mul (hθ m))
          exact (((hg_pb_cd _ _).sub ((hy0.mul (hθ i)).mul (hθ j))).sub
            ((hθ i).mul (hϕ j))).sub ((hϕ i).mul (hθ j))
        exact (((hσ_cd_ij.contDiffAt (hUz_open.mem_nhds hz00)).of_le (by simp)).differentiableAt
          one_ne_zero).comp (z_r τ) hπ_d
      have hd_zγ : DifferentiableAt ℝ (fun w => σ₀ w i j) (z_γ (-τ)) := by
        have hπ_d : DifferentiableAt ℝ (fun w : Vec4 => (![w 0, w 1, 0, 0] : Vec4)) (z_γ (-τ)) := by
          rw [differentiableAt_pi]; intro ν; fin_cases ν
          · exact differentiableAt_coord4 0 _
          · exact differentiableAt_coord4 1 _
          · exact differentiableAt_const 0
          · exact differentiableAt_const 0
        have hz00 : (![z_γ (-τ) 0, z_γ (-τ) 1, 0, 0] : Vec4) ∈ U_z :=
          ⟨(hz_γ_Uz (-τ) (hneg_J_in_I τ hτ_J)).1, (hz_γ_Uz (-τ) (hneg_J_in_I τ hτ_J)).2.1,
            by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
        have hσ_cd_ij : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatSigmaMat2 g_pb y i j) U_z := by
          show ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => g_pb y (horizIdx4 i) (horizIdx4 j) -
              y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
              flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
              flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j) U_z
          have hy0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => y 0) U_z := (coordCLM4 0).contDiff.contDiffOn
          have hθ : ∀ m : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatOmegaTheta4 g_pb y m) U_z :=
            fun m => hg_pb_cd 3 (horizIdx4 m)
          have hϕ : ∀ m : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatOmegaPhi4 g_pb y m) U_z :=
            fun m => (hg_pb_cd 2 (horizIdx4 m)).sub (hy0.mul (hθ m))
          exact (((hg_pb_cd _ _).sub ((hy0.mul (hθ i)).mul (hθ j))).sub
            ((hθ i).mul (hϕ j))).sub ((hϕ i).mul (hθ j))
        exact (((hσ_cd_ij.contDiffAt (hUz_open.mem_nhds hz00)).of_le (by simp)).differentiableAt
          one_ne_zero).comp (z_γ (-τ)) hπ_d
      have hsh1 : HasDerivAt (fun s : ℝ => σ₀ (z_γ (-τ) + s • basisVec4 (horizIdx4 k)) i j)
          (pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_γ (-τ))) 0 := by
        have hat : HasFDerivAt (fun w => σ₀ w i j) (fderiv ℝ (fun w => σ₀ w i j) (z_γ (-τ)))
            (z_γ (-τ) + (0 : ℝ) • basisVec4 (horizIdx4 k)) := by
          rw [zero_smul, add_zero]; exact hd_zγ.hasFDerivAt
        exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (z_γ (-τ)) (horizIdx4 k) 0)
      rw [← hfn] at hsh1
      exact pderiv4_eq_of_hasDerivAt hd_zr hsh1
    -- Parity: `el_3 = 0` and `el_i = 0` for `z_r` at `τ`
    have hdp3_r :
        (∑ β : Fin 4,
          (dirDeriv4 (fun y => g_pb y 3 β) (z_r τ) (dz_r τ) * dz_r τ β +
           g_pb (z_r τ) 3 β * ddz_r τ β)) = -dp3_γ (-τ) := by
      have hev_p3 : (fun r => ∑ β : Fin 4, g_pb (z_r r) 3 β * dz_r r β) =ᶠ[𝓝 τ] ℓ_r := by
        filter_upwards [hJ_open.mem_nhds hτ_J] with r hr; exact hp3_r_J r hr
      have hd_ℓr : HasDerivAt ℓ_r (-dp3_γ (-τ)) τ :=
        (hd_ℓ_neg.comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)
      exact (hdp_hd 3).unique (hd_ℓr.congr_of_eventuallyEq hev_p3)
    have hel3_r :
        (∑ β : Fin 4,
          (dirDeriv4 (fun y => g_pb y 3 β) (z_r τ) (dz_r τ) * dz_r τ β +
           g_pb (z_r τ) 3 β * ddz_r τ β)) -
        (1 / 2 : ℝ) *
          (∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 3 (fun y => g_pb y α β) (z_r τ) * dz_r τ α * dz_r τ β) = 0 := by
      rw [hel3, hdp3_r, hp3_r_J τ hτ_J, hα_eq]
      dsimp [dz_r, v_r, ℓ_r]
      linear_combination -hel3_neg
    have hel_i_r : ∀ i : Fin 2,
        (∑ β : Fin 4,
          (dirDeriv4 (fun y => g_pb y (horizIdx4 i) β) (z_r τ) (dz_r τ) * dz_r τ β +
           g_pb (z_r τ) (horizIdx4 i) β * ddz_r τ β)) -
        (1 / 2 : ℝ) *
          (∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 (horizIdx4 i) (fun y => g_pb y α β) (z_r τ) * dz_r τ α * dz_r τ β) = 0 := by
      intro i
      have hi := hel_h i
      rw [hel3_r, mul_zero, sub_zero] at hi
      rw [hi, hp3_r_J τ hτ_J, hα_eq]
      have hpσ₀_eq' : ∀ (k a b : Fin 2),
          pderiv4 (horizIdx4 k) (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] a b) (z_r τ) =
          pderiv4 (horizIdx4 k) (fun w => σ₀ w a b) (z_γ (-τ)) := hpσ₀_eq
      have hσ₀_val : ∀ a b : Fin 2,
          flatSigmaMat2 g_pb ![z_r τ 0, z_r τ 1, 0, 0] a b = σ₀ (z_γ (-τ)) a b :=
        fun _ _ => rfl
      simp only [Fin.sum_univ_two, hddz_r_horiz τ hτ_J, hpσ₀_eq', hσ₀_val]
      have hneg_i := hel_h_neg i
      simp only [Fin.sum_univ_two] at hneg_i
      dsimp [z_r, x_r, dz_r, v_r, ℓ_r, horizIdx4] at hneg_i ⊢
      linear_combination hneg_i
    -- Invert `Jᵀ * g` in `euler_lagrange_pullback_at4`
    obtain ⟨hdγ_r, hddγ_r, hel_pb_r⟩ :=
      euler_lagrange_pullback_at4 S hUz_open hΨ_cd hmaps_Ω
        (hz_r_Uz τ hτ_J) (hz_r_hd τ hτ_J) (hdz_r_hd τ hτ_J)
    have hp_Ω : γ_r τ ∈ stationaryCylinder4 S.Ω₃ := hmaps_Ω (hz_r_Uz τ hτ_J)
    have hacc_zero :
        (fun ρ : Fin 4 =>
          ((∑ α : Fin 4, jacobianMat4 Ψ_chart (z_r τ) ρ α * ddz_r τ α) +
           (∑ α : Fin 4, ∑ β : Fin 4,
             pderiv4 β (pderiv4 α (fun y => Ψ_chart y ρ)) (z_r τ) * dz_r τ α * dz_r τ β)) +
          (∑ σ : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (γ_r τ) ρ σ ν * X_r τ σ * X_r τ ν)) = 0 := by
      refine vanishing_acc_of_el_zero4 (hdet_symm_neg (z_r τ) (hz_r_Uz τ hτ_J)).1
        (S.vacuum.lorentzian (γ_r τ) hp_Ω).det_neg fun μ => ?_
      have huniq := (hdp_hd μ).unique (hel_pb_r μ)
      have hel_μ :
          (∑ β : Fin 4,
            (dirDeriv4 (fun y => g_pb y μ β) (z_r τ) (dz_r τ) * dz_r τ β +
             g_pb (z_r τ) μ β * ddz_r τ β)) -
          (1 / 2 : ℝ) *
            (∑ α : Fin 4, ∑ β : Fin 4,
              pderiv4 μ (fun y => g_pb y α β) (z_r τ) * dz_r τ α * dz_r τ β) = 0 := by
        fin_cases μ
        · exact hel_i_r 0
        · exact hel_i_r 1
        · exact hel2
        · exact hel3_r
      linarith only [huniq, hel_μ]
    refine ⟨hp_Ω, hdγ_r, fun σ => ?_⟩
    have hσ0 := congr_fun hacc_zero σ
    dsimp at hσ0
    exact (hddγ_r σ).congr_deriv (by linarith only [hσ0])
  -- 6. ODE uniqueness on `[0, τ₃]` gives `γ_aff τ = γ_r τ`, mapping `(s₀, s₀ + δ_ext)` into `frontier H`
  have hτ₃_le_τ₁ : τ₃ ≤ τ₁ :=
    le_trans (le_of_lt hτ₃_lt)
      (le_trans (min_le_left _ _)
        (le_trans (le_of_lt hτ₂_lt) (le_trans (min_le_left _ _) (min_le_left _ _))))
  have hγ_aff_eq_r : ∀ τ ∈ Set.Icc 0 τ₃, γ_aff τ = γ_r τ :=
    haff_uniq (le_of_lt hτ₃_pos) hτ₃_le_τ₁ γ_r X_r
      (fun τ hτ => (hγ_r_ode τ hτ).1)
      (fun τ hτ => (hγ_r_ode τ hτ).2.1)
      (fun τ hτ => (hγ_r_ode τ hτ).2.2)
      hγ_r_0 hX_r_0
  -- Choose `δ_ext ∈ (0, δ_out)` so `τ_of_s s < τ₃` on `(s₀, s₀ + δ_ext)`
  obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ :=
    Metric.continuousAt_iff.mp (hτ_cd.continuous.continuousAt (x := s₀)) τ₃ hτ₃_pos
  let δ_ext : ℝ := min δ_out (δ_c / 2)
  have hδ_ext_pos : 0 < δ_ext := lt_min hδ_out_Ioo.1 (half_pos hδ_c_pos)
  have hδ_ext_lt_ε : δ_ext < ε :=
    lt_of_le_of_lt (min_le_left _ _) (lt_trans hδ_out_Ioo.2 hδ₁_lt_ε)
  refine ⟨δ_ext, ⟨hδ_ext_pos, hδ_ext_lt_ε⟩, fun s hs => ?_⟩
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · exact h_before s ⟨hs.1, hlt⟩
  · exact hs₀_fr
  · have hs_out : s ∈ Set.Ioo s₀ (s₀ + δ_out) := by
      have : δ_ext ≤ δ_out := min_le_left _ _
      exact ⟨hgt, by linarith [hs.2]⟩
    have hτ_pos : 0 < τ_of_s s := (hτ_out s hs_out).1
    have hs_dist : dist s s₀ < δ_c := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      have : δ_ext ≤ δ_c / 2 := min_le_right _ _
      linarith [hs.2]
    have hτ_lt_τ₃ : τ_of_s s < τ₃ := by
      have hd := hδ_c hs_dist
      rw [hτ_s₀, Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hd
      exact hd
    let τ : ℝ := τ_of_s s
    have hτ_Icc : τ ∈ Set.Icc 0 τ₃ := ⟨le_of_lt hτ_pos, le_of_lt hτ_lt_τ₃⟩
    have hτ_J : τ ∈ J_open := ⟨by linarith, lt_trans hτ_lt_τ₃ hτ₃_lt⟩
    have hneg_Icc : -τ ∈ Set.Icc (-τ₂) 0 := by
      have : τ₃' ≤ τ₂ := min_le_left _ _
      exact ⟨by linarith [le_of_lt hτ_lt_τ₃, le_of_lt hτ₃_lt], by linarith⟩
    obtain ⟨hz0_pos, hx_fr⟩ := hneg_fr_pos (-τ) hneg_Icc (neg_lt_zero.mpr hτ_pos)
    have hs_δ₁ : s ∈ Set.Icc (s₀ - δ₁) (s₀ + δ₁) :=
      ⟨by linarith [hδ₁_pos], le_of_lt (by linarith [hs_out.2, hδ_out_Ioo.2])⟩
    have hγ_s_eq : γ_ext s = Ψ_chart (z_r τ) :=
      (hreparam s hs_δ₁).1.trans (hγ_aff_eq_r τ hτ_Icc)
    rw [hγ_s_eq]
    exact (hfrontier_iff (z_r τ) (hz_r_Uz τ hτ_J) hz0_pos).mpr hx_fr

end TruthMines.DegenerateErgoregionKillingExtension
