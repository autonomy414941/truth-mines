module

public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionPhotonRigidity4

/-!
# Spatial Killing Flow Isometry and Variational Jacobian Bounds

Establishes `4D` `S.g`-pullback invariance, `3D` `quotientMetric3 S`-isometry invariance, and the
variational Gronwall Jacobian bound (`spatial_flow_pullbackMetric3_and_jac_bound`) for the
projected spatial flow `φ_t(q) = spatialProj4 (Φ t (0, q))` of any stationary periodic Killing
flow `(Z, Φ)` on `stationaryCylinder4 W`, providing the transport foundation for Radu
Proposition 4.9 (`arXiv:2609.23872v3`, Subsection 4.3, pages 44–48).
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-! ### 1. Spatial flow `quotientMetric3` isometry, `4D` metric invariance, and Jacobian Gronwall bound -/

/-- Any stationary periodic Killing flow `(Z, Φ)` on `stationaryCylinder4 W` (`W ⊆ S.Ω₃` open)
preserves `S.g` in `4D` (`pullbackSym2_4 (Φ t) S.g x = S.g x`), projects to a smooth `3D` flow
`φ t q = spatialProj4 (Φ t (spacetimePoint4 0 q))` preserving `quotientMetric3 S` on `W`, and
satisfies the variational Gronwall Jacobian bound along every spatial trajectory. -/
lemma spatial_flow_pullbackMetric3_and_jac_bound
    (S : RotatingDegenerateVacuumExterior4)
    {W : Set Vec3} (hW_open : IsOpen W) (hW_sub : W ⊆ S.Ω₃)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hflow : IsPeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W)) :
    let φ : ℝ → Vec3 → Vec3 := fun t q => spatialProj4 (Φ t (spacetimePoint4 0 q))
    let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
    (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => φ p.1 p.2 i) (Set.univ ×ˢ W)) ∧
    (∀ q ∈ W, φ 0 q = q) ∧
    (∀ t : ℝ, ∀ q ∈ W, φ t q ∈ W) ∧
    (∀ t₁ t₂ : ℝ, ∀ q ∈ W, φ (t₁ + t₂) q = φ t₁ (φ t₂ q)) ∧
    (∀ t : ℝ, ∀ x ∈ stationaryCylinder4 W, pullbackSym2_4 (Φ t) S.g x = S.g x) ∧
    (∀ t : ℝ, ∀ q ∈ W,
      pullbackMetric3 (quotientMetric3 S) (φ t) q = quotientMetric3 S q) ∧
    (∀ (t C : ℝ), 1 ≤ C → ∀ q ∈ W,
      (∀ τ ∈ uIcc 0 t, ∀ k i : Fin 3, |pderiv3 k (fun y => Z₃ y i) (φ τ q)| ≤ C) →
      (∑ i : Fin 3, ∑ a : Fin 3, (jacMatrix3 (φ t) q i a) ^ 2) ≤
        Real.exp (6 * C * |t|) * 3) := by
  intro φ Z₃
  have hUW_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW_open
  have hUW_sub_Ω : stationaryCylinder4 W ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => hW_sub hx
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  have hZ_time : ∀ q ∈ W, ∀ s : ℝ, Z (spacetimePoint4 s q) = Z (spacetimePoint4 0 q) := by
    intro q hq s
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    have hxs : spacetimePoint4 s q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W s q).mpr hq
    have hsf : stationaryFlow4 s (spacetimePoint4 0 q) = spacetimePoint4 s q := by
      ext μ; fin_cases μ
      · simp [stationaryFlow4, spacetimePoint4]
      · rfl
      · rfl
      · rfl
    ext μ
    rw [← hflow.flow_generator _ hxs μ, ← hflow.flow_generator _ hx0 μ, ← hsf]
    have hfn : (fun θ => Φ θ (stationaryFlow4 s (spacetimePoint4 0 q)) μ) =
        fun θ => stationaryFlow4 s (Φ θ (spacetimePoint4 0 q)) μ := by
      ext θ; rw [hflow.flow_stationary θ s _ hx0]
    rw [hfn]
    fin_cases μ
    · change deriv (fun θ => Φ θ (spacetimePoint4 0 q) 0 + s) 0 = _
      exact deriv_add_const s
    · rfl
    · rfl
    · rfl
  have hφ_cd : ∀ i : Fin 3,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => φ p.1 p.2 i) (Set.univ ×ˢ W) := by
    intro i
    have harg_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2)) :=
      contDiff_fst.prodMk
        (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_snd))
    have hmaps : MapsTo (fun p : ℝ × Vec3 => (p.1, spacetimePoint4 0 p.2))
        (Set.univ ×ˢ W) (Set.univ ×ˢ stationaryCylinder4 W) :=
      fun p ⟨_, hp2⟩ => ⟨trivial, (mem_stationaryCylinder4_spacetimePoint4 W 0 p.2).mpr hp2⟩
    exact (hflow.flow_smooth i.succ).comp harg_cd.contDiffOn hmaps
  have hφ_zero : ∀ q ∈ W, φ 0 q = q := by
    intro q hq
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    ext i
    change Φ 0 (spacetimePoint4 0 q) i.succ = q i
    rw [hflow.flow_zero _ hx]; simp [spacetimePoint4]
  have hφ_maps : ∀ t : ℝ, ∀ q ∈ W, φ t q ∈ W := by
    intro t q hq
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    exact hflow.flow_maps t _ hx
  have hφ_add : ∀ t₁ t₂ : ℝ, ∀ q ∈ W, φ (t₁ + t₂) q = φ t₁ (φ t₂ q) := by
    intro t₁ t₂ q hq
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    let y : Vec4 := Φ t₂ (spacetimePoint4 0 q)
    have hy_W : spatialProj4 y ∈ W := hflow.flow_maps t₂ _ hx
    have hy_eq : y = stationaryFlow4 (y 0) (spacetimePoint4 0 (spatialProj4 y)) := by
      ext μ; fin_cases μ
      · simp [stationaryFlow4, spacetimePoint4]
      · rfl
      · rfl
      · rfl
    ext i
    change Φ (t₁ + t₂) (spacetimePoint4 0 q) i.succ =
      Φ t₁ (spacetimePoint4 0 (spatialProj4 y)) i.succ
    rw [hflow.flow_add t₁ t₂ _ hx]
    change Φ t₁ y i.succ = _
    rw [hy_eq, hflow.flow_stationary t₁ (y 0) _
      ((mem_stationaryCylinder4_spacetimePoint4 W 0 _).mpr hy_W)]
    rfl
  have hφ_hd : ∀ t : ℝ, ∀ q ∈ W, ∀ i : Fin 3,
      HasDerivAt (fun τ => φ τ q i) (Z₃ (φ t q) i) t := by
    intro t q hq i
    have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    have hd := hflow.hasDerivAt_flow hUW_open hx t i.succ
    let y := Φ t (spacetimePoint4 0 q)
    have hy_eta : y = spacetimePoint4 (y 0) (φ t q) := by
      ext μ; fin_cases μ <;> rfl
    have hZ_eq : Z y i.succ = Z₃ (φ t q) i := by
      change Z y i.succ = Z (spacetimePoint4 0 (φ t q)) i.succ
      rw [hy_eta, hZ_time (φ t q) (hφ_maps t q hq) (y 0)]
    rwa [hZ_eq] at hd
  -- Mixed derivative `d/dt (jacMatrix3 (φ t) q i a) = ∑_k J_t^k_a ∂_k Z₃^i(φ t q)`
  have hZ₃_kill : IsKillingField3 Z₃ (quotientMetric3 S) W :=
    isKillingField3_spatialProj_of_commuting_killing4 S hW_open hW_sub
      hflow.killing hflow.commutes_stationary
  have hJ_hd : ∀ t : ℝ, ∀ q ∈ W, ∀ i a : Fin 3,
      HasDerivAt (fun τ => jacMatrix3 (φ τ) q i a)
        (∑ k : Fin 3, jacMatrix3 (φ t) q k a * pderiv3 k (fun y => Z₃ y i) (φ t q)) t := by
    intro t q hq i a
    have hopen_prod3 : IsOpen (Set.univ ×ˢ W : Set (ℝ × Vec3)) := isOpen_univ.prod hW_open
    let F : ℝ × Vec3 → ℝ := fun p => φ p.1 p.2 i
    have hF_cd_on : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.univ ×ˢ W) := hφ_cd i
    have hF_at : ∀ τ : ℝ, ∀ z ∈ W, ContDiffAt ℝ (⊤ : ℕ∞) F (τ, z) :=
      fun τ z hz => hF_cd_on.contDiffAt (hopen_prod3.mem_nhds ⟨trivial, hz⟩)
    have hF2 : ContDiffAt ℝ 2 F (t, q) := (hF_at t q hq).of_le (by simp)
    have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
    have hfd : DifferentiableAt ℝ (fderiv ℝ F) (t, q) :=
      (hF2.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
    let v₁ : ℝ × Vec3 := (1, 0)
    let v₂ : ℝ × Vec3 := (0, basisVec3 a)
    have hinr_at : ∀ τ : ℝ, ∀ z : Vec3,
        HasFDerivAt (fun w : Vec3 => (τ, w)) (ContinuousLinearMap.inr ℝ ℝ Vec3) z := by
      intro τ z
      have h0 := ((ContinuousLinearMap.inr ℝ ℝ Vec3).hasFDerivAt (x := z)).const_add
        (τ, (0 : Vec3))
      convert h0 using 1
      funext w
      exact Prod.ext (by simp) (by ext j; simp)
    have hZ_eq_fd : ∀ z ∈ W, fderiv ℝ F (t, z) v₁ = Z₃ (φ t z) i := by
      intro z hz
      have hF_d : DifferentiableAt ℝ F (t, z) :=
        ((hF_at t z hz).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt one_ne_zero
      have hcurve : HasDerivAt (fun τ : ℝ => (τ, z)) v₁ t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      have hc := hF_d.hasFDerivAt.comp_hasDerivAt t hcurve
      have h1 : HasDerivAt (fun τ : ℝ => F (τ, z)) (fderiv ℝ F (t, z) v₁) t := by
        convert hc using 1; rfl
      exact h1.unique (hφ_hd t z hz i)
    have hJ_eq_fd : ∀ᶠ τ : ℝ in 𝓝 t, jacMatrix3 (φ τ) q i a = fderiv ℝ F (τ, q) v₂ := by
      filter_upwards [univ_mem] with τ _
      unfold jacMatrix3 pderiv3; simp only [Matrix.of_apply]
      have hF_d : DifferentiableAt ℝ F (τ, q) :=
        ((hF_at τ q hq).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt one_ne_zero
      have hc : HasFDerivAt (fun z : Vec3 => F (τ, z))
          ((fderiv ℝ F (τ, q)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) q :=
        hF_d.hasFDerivAt.comp q (hinr_at τ q)
      change fderiv ℝ (fun z : Vec3 => F (τ, z)) q (basisVec3 a) = _
      rw [hc.fderiv]; rfl
    let ev₂ : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₂
    let ev₁ : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₁
    have h_lhs : HasDerivAt (fun τ : ℝ => fderiv ℝ F (τ, q) v₂)
        (fderiv ℝ (fderiv ℝ F) (t, q) v₁ v₂) t := by
      have hcurve : HasDerivAt (fun τ : ℝ => (τ, q)) v₁ t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
      have hc := (ev₂.hasFDerivAt.comp (t, q) hfd.hasFDerivAt).comp_hasDerivAt t hcurve
      convert hc using 1 <;> rfl
    have h_rhs : pderiv3 a (fun z => Z₃ (φ t z) i) q =
        fderiv ℝ (fderiv ℝ F) (t, q) v₂ v₁ := by
      have hev : (fun z : Vec3 => Z₃ (φ t z) i) =ᶠ[𝓝 q]
          fun z : Vec3 => ev₁ (fderiv ℝ F (t, z)) := by
        filter_upwards [hW_open.mem_nhds hq] with z hz
        dsimp [ev₁]; exact (hZ_eq_fd z hz).symm
      unfold pderiv3
      rw [hev.fderiv_eq]
      have hc : HasFDerivAt (fun z : Vec3 => ev₁ (fderiv ℝ F (t, z)))
          ((ev₁.comp (fderiv ℝ (fderiv ℝ F) (t, q))).comp
            (ContinuousLinearMap.inr ℝ ℝ Vec3)) q :=
        (ev₁.hasFDerivAt.comp (t, q) hfd.hasFDerivAt).comp q (hinr_at t q)
      rw [hc.fderiv]; rfl
    have hsymm : fderiv ℝ (fderiv ℝ F) (t, q) v₁ v₂ =
        fderiv ℝ (fderiv ℝ F) (t, q) v₂ v₁ :=
      (hF2.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω))).eq v₁ v₂
    have hcomp_rhs : pderiv3 a (fun z => Z₃ (φ t z) i) q =
        ∑ k : Fin 3, jacMatrix3 (φ t) q k a * pderiv3 k (fun y => Z₃ y i) (φ t q) := by
      have hZ_d : DifferentiableAt ℝ (fun y => Z₃ y i) (φ t q) :=
        (((hZ₃_kill.smooth i).contDiffAt (hW_open.mem_nhds (hφ_maps t q hq))).of_le
          (by simp)).differentiableAt one_ne_zero
      have hφ_d : ∀ k : Fin 3, DifferentiableAt ℝ (fun z => φ t z k) q := fun k =>
        ((((hφ_cd k).contDiffAt ((isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hq⟩)).comp q
          (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).differentiableAt one_ne_zero
      exact pderiv3_comp_vec3 hZ_d hφ_d a
    have hderiv_eq : fderiv ℝ (fderiv ℝ F) (t, q) v₁ v₂ =
        ∑ k : Fin 3, jacMatrix3 (φ t) q k a * pderiv3 k (fun y => Z₃ y i) (φ t q) := by
      rw [hsymm, ← h_rhs, hcomp_rhs]
    rw [hderiv_eq] at h_lhs
    exact h_lhs.congr_of_eventuallyEq hJ_eq_fd
  -- `4D` metric pullback invariance `pullbackSym2_4 (Φ t) S.g x = S.g x`
  have hpb4_eq : ∀ t : ℝ, ∀ x ∈ stationaryCylinder4 W, pullbackSym2_4 (Φ t) S.g x = S.g x := by
    -- First prove for `0 ≤ t`, then deduce `t < 0` via `Φ (-t) ∘ Φ t = id`
    have hnonneg : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ stationaryCylinder4 W,
        pullbackSym2_4 (Φ t) S.g x = S.g x := by
      intro t ht x hx
      let K_seg : Set Vec3 := (fun s => spatialProj4 (Φ s x)) '' Icc 0 t
      have hΦ_cont : Continuous (fun s : ℝ => spatialProj4 (Φ s x)) := by
        refine continuous_pi fun i => ?_
        have hcd_s : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Φ s x i.succ) := by
          rw [contDiff_iff_contDiffAt]
          intro s
          exact ((hflow.flow_smooth i.succ).contDiffAt
            ((isOpen_univ.prod hUW_open).mem_nhds ⟨trivial, hx⟩)).comp s
            (contDiffAt_id.prodMk contDiffAt_const)
        exact hcd_s.continuous
      have hKseg_cpt : IsCompact K_seg := isCompact_Icc.image hΦ_cont
      have hKseg_W : K_seg ⊆ W := by
        rintro _ ⟨s, _, rfl⟩; exact hflow.flow_maps s x hx
      obtain ⟨V₁, Z_cut, Φ_cut, hV₁_open, hKseg_V₁, hV₁_W, hZ_cut_cd, _, hZ_cut_V₁,
        hΦ_cut_cd, hΦ_cut_zero, hΦ_cut_add, _, hΦ_cut_ode⟩ :=
        exists_global_stationary_cutoff_flow4 hW_open hKseg_cpt hKseg_W
          hflow.killing.smooth hZ_time
      have hUV₁_open : IsOpen (stationaryCylinder4 V₁) := isOpen_stationaryCylinder4 hV₁_open
      have hUV₁_Ω : stationaryCylinder4 V₁ ⊆ stationaryCylinder4 S.Ω₃ :=
        fun _ hy => hW_sub (hV₁_W hy)
      have hkill_V₁ : ∀ y ∈ stationaryCylinder4 V₁, ∀ μ ν : Fin 4,
          lieDerivMetric4 Z_cut S.g y μ ν = 0 := by
        intro y hy μ ν
        have hev : ∀ ρ : Fin 4, (fun z => Z_cut z ρ) =ᶠ[𝓝 y] (fun z => Z z ρ) := fun ρ => by
          filter_upwards [hUV₁_open.mem_nhds hy] with z hz
          rw [hZ_cut_V₁ z hz]
        unfold lieDerivMetric4
        rw [hZ_cut_V₁ y hy]
        simp_rw [pderiv4_eq_of_eventuallyEq (hev _)]
        exact hflow.killing.killing y (hV₁_W hy) μ ν
      -- On an open neighborhood of `x` in `stationaryCylinder4 V₁`, `Φ_cut s y = Φ s y` for `s ∈ [0, t]`
      have hx_V₁ : x ∈ stationaryCylinder4 V₁ :=
        hKseg_V₁ ⟨0, ⟨le_rfl, ht⟩, by
          change spatialProj4 (Φ 0 x) = spatialProj4 x
          rw [hflow.flow_zero x hx]⟩
      have htraj_x : ∀ s ∈ Icc 0 t, Φ s x ∈ stationaryCylinder4 V₁ :=
        fun s hs => hKseg_V₁ ⟨s, hs, rfl⟩
      -- Continuity of `(s, y) ↦ Φ s y` on compact `[0, t] × {x}` gives a ball `B(x, δ_x)` staying in `V₁`
      have hΦ_prod_cont : ContinuousOn (fun p : ℝ × Vec4 => Φ p.1 p.2)
          (Set.univ ×ˢ stationaryCylinder4 W) :=
        continuousOn_pi.mpr fun μ => (hflow.flow_smooth μ).continuousOn
      have hex_ball : ∃ δ_x > 0, ball x δ_x ⊆ stationaryCylinder4 V₁ ∧
          ∀ s ∈ Icc 0 t, ∀ y ∈ ball x δ_x, Φ s y ∈ stationaryCylinder4 V₁ := by
        have hall : ∀ s : Icc 0 t, ∃ (ε_s δ_s : ℝ), 0 < ε_s ∧ 0 < δ_s ∧
            ball x δ_s ⊆ stationaryCylinder4 V₁ ∧
            ∀ τ ∈ ball (s : ℝ) ε_s, ∀ y ∈ ball x δ_s, Φ τ y ∈ stationaryCylinder4 V₁ := by
          intro s
          have hmem : ((s : ℝ), x) ∈ Set.univ ×ˢ stationaryCylinder4 W := ⟨trivial, hx⟩
          have hca : ContinuousAt (fun p : ℝ × Vec4 => Φ p.1 p.2) ((s : ℝ), x) :=
            hΦ_prod_cont.continuousAt ((isOpen_univ.prod hUW_open).mem_nhds hmem)
          obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
            Metric.eventually_nhds_iff.mp (hca.preimage_mem_nhds (hUV₁_open.mem_nhds (htraj_x s.1 s.2)))
          obtain ⟨r₂, hr₂_pos, hr₂_V₁⟩ := Metric.isOpen_iff.mp hUV₁_open x hx_V₁
          let δ := min r₁ r₂
          have hδ_pos : 0 < δ := lt_min hr₁_pos hr₂_pos
          refine ⟨δ, δ, hδ_pos, hδ_pos, (ball_subset_ball (min_le_right _ _)).trans hr₂_V₁,
            fun τ hτ y hy => ?_⟩
          have hd_prod : dist (τ, y) ((s : ℝ), x) < r₁ := by
            rw [Prod.dist_eq]
            exact max_lt (lt_of_lt_of_le (mem_ball.mp hτ) (min_le_left _ _))
              (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _))
          exact hr₁_sub hd_prod
        choose ε_s δ_s hε_s hδ_s hsub_V₁ hmaps_s using hall
        obtain ⟨S_cov, hScov⟩ := isCompact_Icc.elim_finite_subcover
          (fun i : Icc 0 t => ball (i : ℝ) (ε_s i))
          (fun _ => isOpen_ball)
          (fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, mem_ball_self (hε_s ⟨s, hs⟩)⟩)
        obtain ⟨r₀, hr₀_pos, hr₀_V₁⟩ := Metric.isOpen_iff.mp hUV₁_open x hx_V₁
        let δ_x : ℝ := S_cov.fold min r₀ δ_s
        have hδx_pos : 0 < δ_x := by
          dsimp [δ_x]; rw [Finset.lt_fold_min]
          exact ⟨hr₀_pos, fun i _ => hδ_s i⟩
        refine ⟨δ_x, hδx_pos, (ball_subset_ball ?_).trans hr₀_V₁, fun s hs y hy => ?_⟩
        · by_contra hlt; push Not at hlt
          have h1 : r₀ < δ_x := hlt
          dsimp [δ_x] at h1; rw [Finset.lt_fold_min] at h1
          exact lt_irrefl r₀ h1.1
        · obtain ⟨i, hi_mem, hs_ball⟩ := mem_iUnion₂.mp (hScov hs)
          refine hmaps_s i s hs_ball y (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) ?_))
          by_contra hlt; push Not at hlt
          have h1 : δ_s i < δ_x := hlt
          dsimp [δ_x] at h1; rw [Finset.lt_fold_min] at h1
          exact lt_irrefl _ (h1.2 i hi_mem)
      obtain ⟨δ_x, hδx_pos, hball_V₁, hball_traj⟩ := hex_ball
      have heq_on_ball : ∀ y ∈ ball x δ_x, ∀ s ∈ Icc 0 t, Φ_cut s y = Φ s y := by
        intro y hy
        have hyW : y ∈ stationaryCylinder4 W := hV₁_W (hball_V₁ hy)
        exact ode_unique_on_Icc (U := Set.univ) (F := Z_cut)
          isOpen_univ ((hZ_cut_cd.of_le (by simp)).contDiffOn)
          (t₀ := 0) ⟨le_rfl, ht⟩
          (fun _ _ => trivial) (fun _ _ => trivial)
          (fun s _ μ => hΦ_cut_ode s y μ)
          (fun s hs μ => by
            rw [hZ_cut_V₁ (Φ s y) (hball_traj s hs y hy)]
            exact hflow.hasDerivAt_flow hUW_open hyW s μ)
          (by rw [hΦ_cut_zero y, hflow.flow_zero y hyW])
      have hev_Φ : Φ_cut t =ᶠ[𝓝 x] Φ t := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδx_pos)] with y hy
        exact heq_on_ball y hy t ⟨ht, le_rfl⟩
      have hJ_eq : jacobianMat4 (Φ_cut t) x = jacobianMat4 (Φ t) x := by
        ext k c; unfold jacobianMat4 pderiv4; simp only [Matrix.of_apply]
        have hev_k : (fun y => Φ_cut t y k) =ᶠ[𝓝 x] (fun y => Φ t y k) :=
          hev_Φ.fun_comp (fun v : Vec4 => v k)
        rw [hev_k.fderiv_eq]
      have hpb_cut := pullbackSym2_4_eq_of_killing_trajectory4 hgΩ hUV₁_Ω
        hΦ_cut_cd hΦ_cut_zero hΦ_cut_add hΦ_cut_ode hkill_V₁ ht
        (fun s hs => by rw [heq_on_ball x (mem_ball_self hδx_pos) s hs]; exact htraj_x s hs)
      unfold pullbackSym2_4 at hpb_cut ⊢
      rw [← hJ_eq, ← hev_Φ.self_of_nhds]
      exact hpb_cut
    intro t x hx
    rcases le_total 0 t with ht | ht
    · exact hnonneg t ht x hx
    · let y := Φ t x
      have hy : y ∈ stationaryCylinder4 W := hflow.flow_maps t x hx
      have h1 := hnonneg (-t) (by linarith) y hy
      have hcomp_ev : (Φ (-t) ∘ Φ t) =ᶠ[𝓝 x] id := by
        filter_upwards [hUW_open.mem_nhds hx] with z hz
        dsimp [Function.comp_def]
        rw [← hflow.flow_add (-t) t z hz, neg_add_cancel, hflow.flow_zero z hz]
      have hΦt_d : DifferentiableAt ℝ (Φ t) x :=
        differentiableAt_pi.mpr fun μ =>
          ((((hflow.flow_smooth μ).contDiffAt
            ((isOpen_univ.prod hUW_open).mem_nhds ⟨trivial, hx⟩)).comp x
            (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).differentiableAt one_ne_zero
      have hΦnt_d : DifferentiableAt ℝ (Φ (-t)) y :=
        differentiableAt_pi.mpr fun μ =>
          ((((hflow.flow_smooth μ).contDiffAt
            ((isOpen_univ.prod hUW_open).mem_nhds ⟨trivial, hy⟩)).comp y
            (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).differentiableAt one_ne_zero
      have hJ_mul : jacobianMat4 (Φ (-t)) y * jacobianMat4 (Φ t) x = 1 := by
        ext k c
        rw [Matrix.mul_apply, Matrix.one_apply]
        have hf1 : DifferentiableAt ℝ (fun w => Φ (-t) w k) y :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).differentiableAt).comp
            _ hΦnt_d
        have hpc : pderiv4 c (fun z => Φ (-t) (Φ t z) k) x =
            ∑ j : Fin 4, jacobianMat4 (Φ (-t)) y k j * jacobianMat4 (Φ t) x j c :=
          pderiv4_comp_vec4 hf1 hΦt_d c
        have hev_k : (fun z => Φ (-t) (Φ t z) k) =ᶠ[𝓝 x] (fun z => z k) :=
          hcomp_ev.fun_comp (fun v : Vec4 => v k)
        rw [← hpc, pderiv4_eq_of_eventuallyEq hev_k c, pderiv4_coord c k x]
      have hgy_eq : S.g y = pullbackSym2_4 (Φ (-t)) S.g y := h1.symm
      unfold pullbackSym2_4 at hgy_eq ⊢
      have hΦny : Φ (-t) y = x := by
        dsimp [y]; rw [← hflow.flow_add (-t) t x hx, neg_add_cancel, hflow.flow_zero x hx]
      rw [hgy_eq, hΦny]
      calc (jacobianMat4 (Φ t) x).transpose *
              ((jacobianMat4 (Φ (-t)) y).transpose * S.g x * jacobianMat4 (Φ (-t)) y) *
              jacobianMat4 (Φ t) x
          = (jacobianMat4 (Φ (-t)) y * jacobianMat4 (Φ t) x).transpose * S.g x *
              (jacobianMat4 (Φ (-t)) y * jacobianMat4 (Φ t) x) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = S.g x := by rw [hJ_mul]; simp
  -- `3D` quotientMetric3 pullback invariance `pullbackMetric3 (quotientMetric3 S) (φ t) q = quotientMetric3 S q`
  have hh_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => quotientMetric3 S q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm : ∀ q ∈ S.Ω₃, (quotientMetric3 S q).IsSymm := by
    intro q hq; ext i j
    simp only [Matrix.transpose_apply, quotientMetric3, Matrix.of_apply]
    have hsym := (hgΩ.lorentzian (spacetimePoint4 0 q) hq).symm
    have h1 : S.g (spacetimePoint4 0 q) j.succ i.succ =
        S.g (spacetimePoint4 0 q) i.succ j.succ := by
      have := congr_fun (congr_fun hsym i.succ) j.succ
      simpa [Matrix.transpose_apply] using this
    rw [h1]; ring
  have hpb3_eq : ∀ t : ℝ, ∀ q ∈ W,
      pullbackMetric3 (quotientMetric3 S) (φ t) q = quotientMetric3 S q := by
    intro t q hq
    ext a b
    have hpb_hd : ∀ τ : ℝ,
        HasDerivAt (fun s => pullbackMetric3 (quotientMetric3 S) (φ s) q a b) 0 τ := by
      intro τ
      have hfn : (fun s => pullbackMetric3 (quotientMetric3 S) (φ s) q a b) =
          fun s => ∑ i : Fin 3, ∑ j : Fin 3,
            jacMatrix3 (φ s) q i a * quotientMetric3 S (φ s q) i j * jacMatrix3 (φ s) q j b := by
        ext s; unfold pullbackMetric3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
      rw [hfn]
      have hh_hd : ∀ i j : Fin 3,
          HasDerivAt (fun s => quotientMetric3 S (φ s q) i j)
            (∑ m : Fin 3, Z₃ (φ τ q) m *
              pderiv3 m (fun y => quotientMetric3 S y i j) (φ τ q)) τ := by
        intro i j
        have hd_h : DifferentiableAt ℝ (fun y => quotientMetric3 S y i j) (φ τ q) :=
          (((hh_cd i j).contDiffAt (S.isOpen_Ω₃.mem_nhds (hW_sub (hφ_maps τ q hq)))).of_le
            (by simp)).differentiableAt one_ne_zero
        exact (hasDerivAt_comp_vec3 hd_h (hφ_hd τ q hq)).congr_deriv (by
          unfold dirDeriv3; rfl)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          (((hJ_hd τ q hq i a).fun_mul (hh_hd i j)).fun_mul (hJ_hd τ q hq j b))
      refine hsum.congr_deriv ?_
      have hsym_q : ∀ i j : Fin 3,
          quotientMetric3 S (φ τ q) i j = quotientMetric3 S (φ τ q) j i := fun i j => by
        have := congr_fun (congr_fun (hh_symm (φ τ q) (hW_sub (hφ_maps τ q hq))) j) i
        simpa [Matrix.transpose_apply] using this
      have hlie : ∀ i j : Fin 3,
          lieDerivMetric3 Z₃ (quotientMetric3 S) (φ τ q) i j = 0 :=
        hZ₃_kill.killing (φ τ q) (hφ_maps τ q hq)
      have hcalc :
          (∑ i : Fin 3, ∑ j : Fin 3,
            (((∑ k : Fin 3, jacMatrix3 (φ τ) q k a *
                pderiv3 k (fun y => Z₃ y i) (φ τ q)) *
                quotientMetric3 S (φ τ q) i j +
              jacMatrix3 (φ τ) q i a *
                (∑ m : Fin 3, Z₃ (φ τ q) m *
                  pderiv3 m (fun y => quotientMetric3 S y i j) (φ τ q))) *
              jacMatrix3 (φ τ) q j b +
            (jacMatrix3 (φ τ) q i a * quotientMetric3 S (φ τ q) i j) *
              (∑ k : Fin 3, jacMatrix3 (φ τ) q k b *
                pderiv3 k (fun y => Z₃ y j) (φ τ q)))) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            jacMatrix3 (φ τ) q i a * jacMatrix3 (φ τ) q j b *
              lieDerivMetric3 Z₃ (quotientMetric3 S) (φ τ q) i j := by
        unfold lieDerivMetric3
        simp only [Fin.sum_univ_three, hsym_q 1 0, hsym_q 2 0, hsym_q 2 1]
        ring
      rw [hcalc]
      simp [hlie]
    have hconst : pullbackMetric3 (quotientMetric3 S) (φ t) q a b =
        pullbackMetric3 (quotientMetric3 S) (φ 0) q a b := by
      refine convex_univ.is_const_of_fderivWithin_eq_zero
        (fun τ _ => (hpb_hd τ).differentiableAt.differentiableWithinAt)
        (fun τ _ => ?_) trivial trivial
      rw [fderivWithin_univ]
      ext1
      simpa using (hpb_hd τ).deriv
    rw [hconst]
    have hJ0 : jacMatrix3 (φ 0) q = 1 := by
      ext i c
      unfold jacMatrix3; simp only [Matrix.of_apply, Matrix.one_apply]
      have hev : (fun z => φ 0 z i) =ᶠ[𝓝 q] (fun z => z i) := by
        filter_upwards [hW_open.mem_nhds hq] with z hz
        rw [hφ_zero z hz]
      rw [pderiv3_eq_of_eventuallyEq hev c]
      have hd : HasFDerivAt (coordCLM3 i) (coordCLM3 i) q := (coordCLM3 i).hasFDerivAt
      change fderiv ℝ (coordCLM3 i) q (basisVec3 c) = _
      rw [hd.fderiv]
      simp [coordCLM3, basisVec3]
    unfold pullbackMetric3
    rw [hJ0, hφ_zero q hq]
    simp
  -- Gronwall bound on `E(τ) = ∑_{i, a} (jacMatrix3 (φ τ) q i a)^2`
  have hJ_gronwall : ∀ (t C : ℝ), 1 ≤ C → ∀ q ∈ W,
      (∀ τ ∈ uIcc 0 t, ∀ k i : Fin 3, |pderiv3 k (fun y => Z₃ y i) (φ τ q)| ≤ C) →
      (∑ i : Fin 3, ∑ a : Fin 3, (jacMatrix3 (φ t) q i a) ^ 2) ≤
        Real.exp (6 * C * |t|) * 3 := by
    intro t C hC q hq hbd
    let E : ℝ → ℝ := fun τ => ∑ i : Fin 3, ∑ a : Fin 3, (jacMatrix3 (φ τ) q i a) ^ 2
    let dE : ℝ → ℝ := fun τ =>
      ∑ i : Fin 3, ∑ a : Fin 3,
        2 * jacMatrix3 (φ τ) q i a *
          (∑ k : Fin 3, jacMatrix3 (φ τ) q k a * pderiv3 k (fun y => Z₃ y i) (φ τ q))
    have hE_nn : ∀ τ ∈ uIcc 0 t, 0 ≤ E τ := fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE_hd : ∀ τ ∈ uIcc 0 t, HasDerivAt E (dE τ) τ := by
      intro τ _
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ => ?_
      have hd := hJ_hd τ q hq i a
      simpa only [← sq] using (hd.fun_mul hd).congr_deriv (by ring)
    have hE_bd : ∀ τ ∈ uIcc 0 t, |dE τ| ≤ (6 * C) * E τ := by
      intro τ hτ
      have h1 : |dE τ| ≤
          ∑ i : Fin 3, ∑ a : Fin 3, ∑ k : Fin 3,
            C * ((jacMatrix3 (φ τ) q i a) ^ 2 + (jacMatrix3 (φ τ) q k a) ^ 2) := by
        dsimp [dE]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hp_le := hbd τ hτ k i
        have h2ab : 2 * |jacMatrix3 (φ τ) q i a| * |jacMatrix3 (φ τ) q k a| ≤
            (jacMatrix3 (φ τ) q i a) ^ 2 + (jacMatrix3 (φ τ) q k a) ^ 2 := by
          have := sq_nonneg (|jacMatrix3 (φ τ) q i a| - |jacMatrix3 (φ τ) q k a|)
          nlinarith [sq_abs (jacMatrix3 (φ τ) q i a), sq_abs (jacMatrix3 (φ τ) q k a)]
        nlinarith [abs_nonneg (jacMatrix3 (φ τ) q i a), abs_nonneg (jacMatrix3 (φ τ) q k a),
          abs_nonneg (pderiv3 k (fun y => Z₃ y i) (φ τ q)), hC]
      have h2 : (∑ i : Fin 3, ∑ a : Fin 3, ∑ k : Fin 3,
          C * ((jacMatrix3 (φ τ) q i a) ^ 2 + (jacMatrix3 (φ τ) q k a) ^ 2)) = (6 * C) * E τ := by
        dsimp [E]; simp only [Fin.sum_univ_three]; ring
      rwa [h2] at h1
    have hE0 : E 0 = 3 := by
      have hJ0 : ∀ i a : Fin 3, jacMatrix3 (φ 0) q i a = if i = a then 1 else 0 := by
        intro i a
        unfold jacMatrix3; simp only [Matrix.of_apply]
        have hev : (fun z => φ 0 z i) =ᶠ[𝓝 q] (fun z => z i) := by
          filter_upwards [hW_open.mem_nhds hq] with z hz
          rw [hφ_zero z hz]
        rw [pderiv3_eq_of_eventuallyEq hev a]
        have hd : HasFDerivAt (coordCLM3 i) (coordCLM3 i) q := (coordCLM3 i).hasFDerivAt
        change fderiv ℝ (coordCLM3 i) q (basisVec3 a) = _
        rw [hd.fderiv]
        simp [coordCLM3, basisVec3]
      dsimp [E]
      simp [hJ0]
    have hgr := gronwall_le_exp_of_hasDerivAt_uIcc hE_nn hE_hd hE_bd
    rwa [sub_zero, hE0] at hgr
  exact ⟨hφ_cd, hφ_zero, hφ_maps, hφ_add, hpb4_eq, hpb3_eq, hJ_gronwall⟩

end TruthMines.DegenerateErgoregionKillingExtension
