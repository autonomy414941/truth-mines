module

public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionPhotonRigidity4

/-!
# Boundary Non-Support in the Open Ergoregion (Radu Proposition 4.9)

Proves **Radu Proposition 4.9** (`maximal_ext_no_strict_T_null_convex_support4`,
`arXiv:2609.23872v3`, Subsection 4.3, pages 43–46): for any Zorn-maximal extension
`(H, Z, Φ) ∈ ℱ` (`0 < ε₀`), the boundary `frontier H ∩ S.openErgoregion3` admits no smooth
strictly `T`-null-convex supporting hypersurface (`¬ HasStrictTNullConvexSupportAt4 S H p`).

The proof establishes:
1. Spatial flow `quotientMetric3 S`-isometry invariance and variational Gronwall Jacobian bounds
   (`spatial_flow_pullbackMetric3_and_jac_bound`), yielding a connected `2π`-periodic Killing
   orbit tube `(W_tube, Z_ext, Φ_ext)` around the periodic spatial boundary orbit `K_γ` of `p`
   preserving `H` (`maximal_ext_periodic_orbit_tube4`);
2. The `ℱ`-admissible invariant excision theorem (`maximal_ext_excision_contradiction4`),
   aligned `(Z₃_ext(p), E₀, E₁)` quotient frame (`exists_aligned_orth_frame_at_p`), and
   open-neighborhood / compact-cone perturbation stability of strict `quotientMetric3 S`-null
   convexity (`eventually_strict_h_null_convex3`, `exists_pos_perturbation_cone_neg3`);
3. Step 2 (`m = 1`, simple spatial orbit `maximal_ext_no_support_of_simple_spatial_orbit4`) via
   invariant modification `f_inv` + small transverse quadratic perturbation `δ |u_coord|²`, and
   Step 3 (`m ≥ 2`, subperiod spatial orbit `maximal_ext_no_support_of_subperiod_spatial_orbit4`)
   via nontrivial `SO(2)` normal rotation forcing `extNormalCone3 H p = -extNormalCone3 H p`,
   Lemma 4.7 (`no_strict_T_null_convex_support_of_isLineCone4`), and isolated-orbit excision.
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

/-! ### 2. Straight-ray `h`-isometry-jet transport and periodic boundary orbit extension (Step 1) -/

private def pack18 (x w y : Vec3) (J : Matrix (Fin 3) (Fin 3) ℝ) : Fin 18 → ℝ
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => w 0
  | ⟨4, _⟩ => w 1
  | ⟨5, _⟩ => w 2
  | ⟨6, _⟩ => y 0
  | ⟨7, _⟩ => y 1
  | ⟨8, _⟩ => y 2
  | ⟨9, _⟩ => J 0 0
  | ⟨10, _⟩ => J 0 1
  | ⟨11, _⟩ => J 0 2
  | ⟨12, _⟩ => J 1 0
  | ⟨13, _⟩ => J 1 1
  | ⟨14, _⟩ => J 1 2
  | ⟨15, _⟩ => J 2 0
  | ⟨16, _⟩ => J 2 1
  | ⟨17, _⟩ => J 2 2
  | ⟨_ + 18, hk⟩ => absurd hk (by omega)

private def unpackX18 (z : Fin 18 → ℝ) : Vec3 := ![z 0, z 1, z 2]
private def unpackW18 (z : Fin 18 → ℝ) : Vec3 := ![z 3, z 4, z 5]
private def unpackY18 (z : Fin 18 → ℝ) : Vec3 := ![z 6, z 7, z 8]
private def unpackJ18 (z : Fin 18 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![z 9, z 10, z 11], ![z 12, z 13, z 14], ![z 15, z 16, z 17]]

private lemma unpack_pack18 (x w y : Vec3) (J : Matrix (Fin 3) (Fin 3) ℝ) :
    unpackX18 (pack18 x w y J) = x ∧
    unpackW18 (pack18 x w y J) = w ∧
    unpackY18 (pack18 x w y J) = y ∧
    unpackJ18 (pack18 x w y J) = J := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl
  · ext i; fin_cases i <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Step 1A of Radu Proposition 4.9 (`arXiv:2609.23872v3`, page 44):
if `p ∈ frontier H ∩ S.openErgoregion3` admits a smooth strictly `T`-null-convex supporting
function `(V_f, f₃)`, integrating the `18`-component straight-ray `quotientMetric3 S`-isometry-jet
ODE from an interior basepoint `x_0 = p - ε_0 • ∇f₃(p) ∈ {f₃ < 0} ∩ U_amb` produces a globally
smooth `2π`-periodic map `I_ext : ℝ → Vec3 → Vec3` agreeing with the spatial Killing flow
`φ_t(q) = spatialProj4 (Φ t (0, q))` on `{q ∈ euclidBall3 p r_p | f₃ q < 0}` and transporting
strict `T`-null-convex support along the entire boundary orbit `γ(t) = I_ext t p ∈ ∂H ∩ E⁺`. -/
private lemma exists_periodic_boundary_isometry_family4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    {V_f : Set Vec3} {f₃ : Vec3 → ℝ}
    (hVf_open : IsOpen V_f) (hp_Vf : p ∈ V_f) (_hVf_erg : V_f ⊆ S.openErgoregion3)
    (hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ V_f) (hf₃_p : f₃ p = 0)
    (hf₃_H : ∀ q ∈ V_f ∩ H, 0 ≤ f₃ q)
    (hgrad_ne : ∃ i : Fin 3, pderiv3 i f₃ p ≠ 0)
    (hf₃_hess : ∀ u : Vec3, u ≠ 0 → dirDeriv3 f₃ p u = 0 →
      quadForm3 (quotientMetric3 S p) u = 0 →
      covHessian3 (quotientMetric3 S) f₃ p u u < 0) :
    let φ : ℝ → Vec3 → Vec3 := fun t q => spatialProj4 (Φ t (spacetimePoint4 0 q))
    ∃ (I_ext : ℝ → Vec3 → Vec3) (r_p : ℝ) (q_seq : ℕ → Vec3),
      0 < r_p ∧
      euclidBall3 p r_p ⊆ V_f ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec3 => I_ext x.1 x.2) ∧
      (∀ t : ℝ, ∀ q : Vec3, I_ext (t + 2 * Real.pi) q = I_ext t q) ∧
      I_ext 0 p = p ∧
      (∀ t : ℝ, I_ext t p ∈ frontier H ∩ S.openErgoregion3) ∧
      (∀ t : ℝ, HasStrictTNullConvexSupportAt4 S H (I_ext t p)) ∧
      Tendsto q_seq atTop (𝓝 p) ∧
      (∀ n : ℕ, q_seq n ∈ euclidBall3 p r_p ∧ f₃ (q_seq n) < 0 ∧ q_seq n ∈ extDomain3 S P H) ∧
      (∀ t : ℝ, ∀ q ∈ euclidBall3 p r_p, f₃ q < 0 → I_ext t q = φ t q) := by
  intro φ
  let g_0 : Vec3 := fun i => pderiv3 i f₃ p
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hW_open : IsOpen (extDomain3 S P H) := hadm.W_open
  have hW_sub_Ω : extDomain3 S P H ⊆ S.Ω₃ := hadm.W_sub_Q.trans S.Q_sub_Ω₃
  let h : Sym2Field3 := quotientMetric3 S
  let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
  have hh_cd_Ω : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => h q i j) S.Ω₃ :=
    contDiffOn_quotientMetric3 S
  have hh_symm_erg : ∀ q ∈ S.openErgoregion3, (h q).IsSymm :=
    fun q hq => (isLorentzianMatrix3_quotientMetric3 S hq).symm
  have hh_det_erg : ∀ q ∈ S.openErgoregion3, IsUnit (h q).det :=
    fun q hq => isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hq).det_neg)
  obtain ⟨hφ_cd, hφ_zero, hφ_maps, hφ_add, _, hφ_pb3, hφ_J_bd⟩ :=
    spatial_flow_pullbackMetric3_and_jac_bound S hW_open hW_sub_Ω hpflow
  change (∀ t₁ t₂ : ℝ, ∀ q ∈ extDomain3 S P H, φ (t₁ + t₂) q = φ t₁ (φ t₂ q)) at hφ_add
  change (∀ q ∈ extDomain3 S P H, φ 0 q = q) at hφ_zero
  change (∀ t : ℝ, ∀ q ∈ extDomain3 S P H, φ t q ∈ extDomain3 S P H) at hφ_maps
  have hφ_per : ∀ t : ℝ, ∀ q ∈ extDomain3 S P H, φ (t + 2 * Real.pi) q = φ t q := by
    intro t q hq
    rw [add_comm t (2 * Real.pi), hφ_add (2 * Real.pi) t q hq]
    have hx : spacetimePoint4 0 (φ t q) ∈ stationaryCylinder4 (extDomain3 S P H) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hφ_maps t q hq)
    ext i
    change Φ (2 * Real.pi) (spacetimePoint4 0 (φ t q)) i.succ = (φ t q) i
    rw [hpflow.flow_period _ hx]; simp [spacetimePoint4]
  have hφ_zsmul_per : ∀ (k : ℤ) (t : ℝ), ∀ q ∈ extDomain3 S P H,
      φ (t + (k : ℝ) * (2 * Real.pi)) q = φ t q := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t q _; simp
    | succ m ih =>
        intro t q hq
        have hrw : t + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (t + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hrw, hφ_per _ q hq, ih t q hq]
    | pred m ih =>
        intro t q hq
        have hrw : t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            t + (-(m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        have h1 := hφ_per (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) q hq
        rw [hrw] at h1
        rw [← h1]
        simpa using ih t q hq
  -- Compact orbit enclosure `K_orb` and uniform `C¹` bound `C_orb`
  obtain ⟨U_amb, K_orb, hU_amb_open, hp_Uamb, hU_amb_erg, hK_orb_cpt, hK_orb_erg,
    hU_amb_sdiff, hU_amb_orb⟩ := maximal_ext_orbit_in_compact_ergoregion hfam hp
  obtain ⟨C_orb, _, hC_orb_ge1, _, _, hC_orb_bds⟩ :=
    maximal_ext_compact_ergoregion_c1_bounds hε₀ hfam hK_orb_cpt hK_orb_erg
  have hJ_unif_bd : ∀ t : ℝ, ∀ q ∈ U_amb \ H,
      (∑ i : Fin 3, ∑ a : Fin 3, (jacMatrix3 (φ t) q i a) ^ 2) ≤
        Real.exp (6 * C_orb * (2 * Real.pi)) * 3 := by
    intro t q hq
    have hq_W : q ∈ extDomain3 S P H := by
      have : q ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
      exact this.2
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    let k : ℤ := Int.floor (t / (2 * Real.pi))
    let t₀ : ℝ := t - (k : ℝ) * (2 * Real.pi)
    have ht₀_nn : 0 ≤ t₀ := by
      dsimp [t₀, k]
      have := Int.floor_le (t / (2 * Real.pi))
      have := (le_div_iff₀ h2pi_pos).mp this
      linarith
    have ht₀_le : t₀ ≤ 2 * Real.pi := by
      dsimp [t₀, k]
      have := Int.lt_floor_add_one (t / (2 * Real.pi))
      have := (div_lt_iff₀ h2pi_pos).mp this
      linarith
    have hev_t : φ t =ᶠ[𝓝 q] φ t₀ := by
      filter_upwards [hW_open.mem_nhds hq_W] with z hz
      have hsum : t₀ + (k : ℝ) * (2 * Real.pi) = t := by dsimp [t₀]; ring
      rw [← hsum, hφ_zsmul_per k t₀ z hz]
    have hJ_eq : jacMatrix3 (φ t) q = jacMatrix3 (φ t₀) q := by
      ext i a; unfold jacMatrix3; simp only [Matrix.of_apply]
      exact pderiv3_eq_of_eventuallyEq (hev_t.fun_comp (fun v : Vec3 => v i)) a
    rw [hJ_eq]
    have hbd_t₀ := hφ_J_bd t₀ C_orb hC_orb_ge1 q hq_W fun τ _ k' i =>
      (hC_orb_bds (φ τ q) (hU_amb_orb q hq τ).1).2.2.1 k' i.succ
    refine hbd_t₀.trans ?_
    rw [abs_of_nonneg ht₀_nn]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [hC_orb_ge1, ht₀_le])) (by norm_num)
  -- Smooth compact neighborhood `K_sp ⊆ S.openErgoregion3` of `K_orb ∪ {p}`
  obtain ⟨V_sp, K_sp, _, hV_sp_open, hK_sp_cpt, hKp_Vsp, hVsp_Ksp, hKsp_erg, _, _, _⟩ :=
    exists_smooth_compact_cutoff3 S.isOpen_openErgoregion3
      (hK_orb_cpt.union isCompact_singleton)
      (union_subset hK_orb_erg (singleton_subset_iff.mpr hp.2))
  -- Choose radius `r_g > 0` around `p` where `|∇f₃(z) - g_0| ≤ |g_0| / 4`
  have hg₀_ne : g_0 ≠ 0 := by
    obtain ⟨i, hi⟩ := hgrad_ne
    intro h0; exact hi (congr_fun h0 i)
  have hg₀_norm_pos : 0 < euclidNorm3 g_0 := by
    by_contra hle; push Not at hle
    exact hg₀_ne ((euclidNorm3_eq_zero_iff g_0).mp
      (le_antisymm hle (by rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _)))
  have hg₀_sq_pos : 0 < euclidSqFin 3 g_0 := by
    rw [← sq_euclidNorm3']; exact sq_pos_of_pos hg₀_norm_pos
  have hp_inter3 : p ∈ V_f ∩ U_amb ∩ V_sp :=
    ⟨⟨hp_Vf, hp_Uamb⟩, hKp_Vsp (Or.inr rfl)⟩
  have hinter3_open : IsOpen (V_f ∩ U_amb ∩ V_sp) :=
    (hVf_open.inter hU_amb_open).inter hV_sp_open
  obtain ⟨R_0, hR_0_pos, hR_0_sub⟩ := Metric.isOpen_iff.mp hinter3_open p hp_inter3
  have hgrad_cont : ContinuousAt (fun z : Vec3 => euclidNorm3 ((fun i => pderiv3 i f₃ z) - g_0)) p := by
    have hdiff_cont : ContinuousAt (fun z : Vec3 => (fun i => pderiv3 i f₃ z) - g_0) p := by
      refine (continuousAt_pi.mpr fun i => ?_).sub continuousAt_const
      exact ((contDiffOn_pderiv3_top i hVf_open hf₃_cd).continuousOn.continuousAt
        (hVf_open.mem_nhds hp_Vf))
    exact continuous_euclidNorm3.continuousAt.comp hdiff_cont
  have hgrad_at_p : euclidNorm3 ((fun i => pderiv3 i f₃ p) - g_0) = 0 := by
    change euclidNorm3 (g_0 - g_0) = 0
    rw [sub_self, (euclidNorm3_eq_zero_iff 0).mpr rfl]
  obtain ⟨R_1, hR_1_pos, hR_1_bd⟩ :=
    Metric.continuousAt_iff.mp hgrad_cont (euclidNorm3 g_0 / 4) (by positivity)
  let r_g : ℝ := min R_0 R_1 / 2
  have hr_g_pos : 0 < r_g := half_pos (lt_min hR_0_pos hR_1_pos)
  have hKg_sub : euclidClosedBall3 p r_g ⊆ V_f ∩ U_amb ∩ V_sp := by
    intro z hz
    have hnz : euclidNorm3 (z - p) ≤ r_g :=
      (mem_euclidClosedBall3_iff_norm hr_g_pos.le).mp hz
    apply hR_0_sub
    rw [mem_ball, dist_eq_norm]
    have := norm_pi_le_euclidNorm3 (z - p)
    have hr0 : r_g < R_0 :=
      lt_of_lt_of_le (half_lt_self (lt_min hR_0_pos hR_1_pos)) (min_le_left _ _)
    linarith
  have hKg_grad : ∀ z ∈ euclidClosedBall3 p r_g,
      euclidNorm3 ((fun i => pderiv3 i f₃ z) - g_0) ≤ euclidNorm3 g_0 / 4 := by
    intro z hz
    have hnz : euclidNorm3 (z - p) ≤ r_g :=
      (mem_euclidClosedBall3_iff_norm hr_g_pos.le).mp hz
    have hr1 : r_g < R_1 :=
      lt_of_lt_of_le (half_lt_self (lt_min hR_0_pos hR_1_pos)) (min_le_right _ _)
    have hd : dist z p < R_1 := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (norm_pi_le_euclidNorm3 (z - p)) (lt_of_le_of_lt hnz hr1)
    have hb := hR_1_bd hd
    rw [hgrad_at_p, Real.dist_eq, sub_zero,
      abs_of_nonneg (by rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _)] at hb
    exact hb.le
  -- Basepoint `x_0 = p - ε_0 • g_0` and ball radius `r_p = r_g / 8`
  let ε_0 : ℝ := r_g / (2 * euclidNorm3 g_0)
  have hε_0_pos : 0 < ε_0 := div_pos hr_g_pos (by positivity)
  let x_0 : Vec3 := p - ε_0 • g_0
  let r_p : ℝ := r_g / 8
  have hr_p_pos : 0 < r_p := by dsimp [r_p]; positivity
  have hx0_sub_p : x_0 - p = (-ε_0) • g_0 := by
    ext i; dsimp [x_0]; ring
  have hx0_norm : euclidNorm3 (x_0 - p) = 4 * r_p := by
    rw [hx0_sub_p, euclidNorm3_smul, abs_neg, abs_of_pos hε_0_pos]
    dsimp [ε_0, r_p]
    field_simp [ne_of_gt hg₀_norm_pos]
    ring
  have hBp_Vf : euclidBall3 p r_p ⊆ V_f := fun q hq => by
    have hnq : euclidNorm3 (q - p) < r_p := (mem_euclidBall3_iff_norm hr_p_pos).mp hq
    exact (hKg_sub ((mem_euclidClosedBall3_iff_norm hr_g_pos.le).mpr
      (by dsimp [r_p] at hnq; linarith))).1.1
  -- Segment `[x_0, q]` monotonicity of `f₃` for every `q ∈ euclidClosedBall3 p r_p`
  have hseg_props : ∀ q ∈ euclidClosedBall3 p r_p,
      euclidSqFin 3 (q - x_0) ≤ r_g ^ 2 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, x_0 + s • (q - x_0) ∈ euclidClosedBall3 p r_g) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        0 < dirDeriv3 f₃ (x_0 + s • (q - x_0)) (q - x_0)) := by
    intro q hq
    have hqp : euclidNorm3 (q - p) ≤ r_p :=
      (mem_euclidClosedBall3_iff_norm hr_p_pos.le).mp hq
    have hqx0_norm : euclidNorm3 (q - x_0) ≤ 5 * r_p := by
      have hsplit : q - x_0 = (q - p) - (x_0 - p) := by abel
      rw [hsplit]
      calc euclidNorm3 ((q - p) - (x_0 - p))
          = euclidNorm3 ((q - p) + -(x_0 - p)) := by rw [sub_eq_add_neg]
        _ ≤ euclidNorm3 (q - p) + euclidNorm3 (-(x_0 - p)) := euclidNorm3_add_le _ _
        _ = euclidNorm3 (q - p) + euclidNorm3 (x_0 - p) := by rw [euclidNorm3_neg]
        _ ≤ r_p + 4 * r_p := by linarith [hx0_norm]
        _ = 5 * r_p := by ring
    have hqx0_nn : 0 ≤ euclidNorm3 (q - x_0) := by
      rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _
    have hqx0_sq : euclidSqFin 3 (q - x_0) ≤ r_g ^ 2 := by
      rw [← sq_euclidNorm3']
      have h5 : 5 * r_p ≤ r_g := by dsimp [r_p]; linarith
      exact sq_le_sq' (by linarith [hr_g_pos, hqx0_nn]) (hqx0_norm.trans h5)
    have hseg_Kg : ∀ s ∈ Icc (0 : ℝ) 1, x_0 + s • (q - x_0) ∈ euclidClosedBall3 p r_g := by
      intro s hs
      rw [mem_euclidClosedBall3_iff_norm hr_g_pos.le]
      have hcomb : (x_0 + s • (q - x_0)) - p = (1 - s) • (x_0 - p) + s • (q - p) := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hcomb]
      calc euclidNorm3 ((1 - s) • (x_0 - p) + s • (q - p))
          ≤ euclidNorm3 ((1 - s) • (x_0 - p)) + euclidNorm3 (s • (q - p)) :=
            euclidNorm3_add_le _ _
        _ = (1 - s) * euclidNorm3 (x_0 - p) + s * euclidNorm3 (q - p) := by
            rw [euclidNorm3_smul, euclidNorm3_smul,
              abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
        _ ≤ (1 - s) * (4 * r_p) + s * r_p := by
            rw [hx0_norm]; nlinarith [hs.1, hqp]
        _ ≤ r_g := by dsimp [r_p]; nlinarith [hs.1, hs.2, hr_g_pos]
    refine ⟨hqx0_sq, hseg_Kg, fun s hs => ?_⟩
    let z := x_0 + s • (q - x_0)
    have hz_Kg : z ∈ euclidClosedBall3 p r_g := hseg_Kg s hs
    let df_z : Vec3 := fun i => pderiv3 i f₃ z
    have hdd_eq : dirDeriv3 f₃ z (q - x_0) =
        euclidDot3 g_0 (q - x_0) + euclidDot3 (df_z - g_0) (q - x_0) := by
      unfold dirDeriv3 euclidDot3
      simp only [df_z, Pi.sub_apply, Fin.sum_univ_three]; ring
    have hqx0_vec : q - x_0 = ε_0 • g_0 + (q - p) := by
      ext i; dsimp [x_0]; ring
    have hdot1 : euclidDot3 g_0 (q - x_0) ≥ 3 * r_p * euclidNorm3 g_0 := by
      have hlin : euclidDot3 g_0 (q - x_0) =
          ε_0 * euclidSqFin 3 g_0 + euclidDot3 g_0 (q - p) := by
        rw [hqx0_vec]; unfold euclidDot3 euclidSqFin
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      have hε_sq : ε_0 * euclidSqFin 3 g_0 = 4 * r_p * euclidNorm3 g_0 := by
        rw [← sq_euclidNorm3']; dsimp [ε_0, r_p]
        field_simp [ne_of_gt hg₀_norm_pos]; ring
      have hcs1 : |euclidDot3 g_0 (q - p)| ≤ euclidNorm3 g_0 * r_p :=
        (abs_euclidDot3_le g_0 (q - p)).trans
          (mul_le_mul_of_nonneg_left hqp hg₀_norm_pos.le)
      have hlow := (abs_le.mp hcs1).1
      linarith
    have hcs2 : |euclidDot3 (df_z - g_0) (q - x_0)| ≤ (5 / 4) * r_p * euclidNorm3 g_0 := by
      have h1 : |euclidDot3 (df_z - g_0) (q - x_0)| ≤
          euclidNorm3 (df_z - g_0) * euclidNorm3 (q - x_0) := by
        rw [euclidNorm3_eq_sqrt, euclidNorm3_eq_sqrt]
        exact abs_euclidDot3_le (df_z - g_0) (q - x_0)
      have h2 : euclidNorm3 (df_z - g_0) ≤ euclidNorm3 g_0 / 4 := hKg_grad z hz_Kg
      have hdf_nn : 0 ≤ euclidNorm3 (df_z - g_0) := by
        rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _
      have hmul : euclidNorm3 (df_z - g_0) * euclidNorm3 (q - x_0) ≤
          (euclidNorm3 g_0 / 4) * (5 * r_p) :=
        mul_le_mul h2 hqx0_norm hqx0_nn (by positivity)
      linarith
    have hlow2 := (abs_le.mp hcs2).1
    have hpos_prod : 0 < r_p * euclidNorm3 g_0 := mul_pos hr_p_pos hg₀_norm_pos
    linarith
  -- Deduce `f₃(x_0 + s • (q - x_0)) ≤ f₃ q` for `s ∈ [0, 1]`, and `f₃ x_0 < 0`
  have hf₃_seg_mono : ∀ q ∈ euclidClosedBall3 p r_p,
      (∀ s ∈ Icc (0 : ℝ) 1, f₃ (x_0 + s • (q - x_0)) ≤ f₃ q) ∧
      f₃ x_0 < f₃ q := by
    intro q hq
    obtain ⟨_, hseg_Kg, hdd_pos⟩ := hseg_props q hq
    let ψ : ℝ → ℝ := fun s => f₃ (x_0 + s • (q - x_0))
    have hψ_hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ (dirDeriv3 f₃ (x_0 + s • (q - x_0)) (q - x_0)) s := by
      intro s hs
      have hz_Vf : x_0 + s • (q - x_0) ∈ V_f := (hKg_sub (hseg_Kg s hs)).1.1
      have hfd : DifferentiableAt ℝ f₃ (x_0 + s • (q - x_0)) :=
        ((hf₃_cd.contDiffAt (hVf_open.mem_nhds hz_Vf)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hγ_hd : ∀ i : Fin 3, HasDerivAt (fun τ => (x_0 + τ • (q - x_0)) i) ((q - x_0) i) s :=
        fun i => by
          simpa [Pi.add_apply, Pi.smul_apply] using
            ((hasDerivAt_id' s).mul_const ((q - x_0) i)).const_add (x_0 i)
      exact hasDerivAt_comp_vec3 hfd hγ_hd
    have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
      fun s hs => (hψ_hd s hs).continuousAt.continuousWithinAt
    have hψ_diff : DifferentiableOn ℝ ψ (interior (Icc 0 1)) :=
      fun s hs => (hψ_hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    have hψ_strict : StrictMonoOn ψ (Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1) hψ_cont fun s hs => by
        have hs_cc : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
        rw [(hψ_hd s hs_cc).deriv]
        exact hdd_pos s hs_cc
    have hψ1 : ψ 1 = f₃ q := by
      dsimp [ψ]; congr 1; ext i; simp
    have hψ0 : ψ 0 = f₃ x_0 := by
      dsimp [ψ]; congr 1; ext i; simp
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [← hψ1]
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_rfl
      · exact (hψ_strict hs ⟨zero_le_one, le_rfl⟩ hlt).le
    · rw [← hψ0, ← hψ1]
      exact hψ_strict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hp_clBp : p ∈ euclidClosedBall3 p r_p :=
    (mem_euclidClosedBall3_iff_norm hr_p_pos.le).mpr
      (by rw [sub_self, (euclidNorm3_eq_zero_iff 0).mpr rfl]; exact hr_p_pos.le)
  have hf₃_x0_neg : f₃ x_0 < 0 := by
    have hlt := (hf₃_seg_mono p hp_clBp).2
    rwa [hf₃_p] at hlt
  have hx0_Kg : x_0 ∈ euclidClosedBall3 p r_g := by
    have h0 := (hseg_props p hp_clBp).2.1 0 ⟨le_rfl, zero_le_one⟩
    simpa using h0
  have hx0_Uamb_sdiff : x_0 ∈ U_amb \ H := by
    refine ⟨(hKg_sub hx0_Kg).1.2, fun hxH => ?_⟩
    exact not_le_of_gt hf₃_x0_neg (hf₃_H x_0 ⟨(hKg_sub hx0_Kg).1.1, hxH⟩)
  have hx0_W : x_0 ∈ extDomain3 S P H := by
    have : x_0 ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
    exact this.2
  -- Set up the `18`-component straight-ray `h`-isometry-jet autonomous ODE
  let U_18 : Set (Fin 18 → ℝ) :=
    {z | unpackX18 z ∈ S.openErgoregion3 ∧ unpackY18 z ∈ S.openErgoregion3}
  have hcont_X18 : Continuous unpackX18 :=
    continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  have hcont_W18 : Continuous unpackW18 :=
    continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  have hcont_Y18 : Continuous unpackY18 :=
    continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  have hU18_open : IsOpen U_18 :=
    (S.isOpen_openErgoregion3.preimage hcont_X18).inter
      (S.isOpen_openErgoregion3.preimage hcont_Y18)
  let F_18 : (Fin 18 → ℝ) → (Fin 18 → ℝ) := fun z =>
    let x := unpackX18 z
    let w := unpackW18 z
    let y := unpackY18 z
    let J := unpackJ18 z
    pack18 w 0
      (fun m => ∑ a : Fin 3, J m a * w a)
      (Matrix.of fun m b =>
        ∑ a : Fin 3, w a *
          ((∑ d : Fin 3, J m d * christoffel3 h x d a b) -
           (∑ i : Fin 3, ∑ j : Fin 3, christoffel3 h y m i j * J i a * J j b)))
  have hF18_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_18 U_18 := by
    have hX_cd : ContDiff ℝ (⊤ : ℕ∞) unpackX18 :=
      contDiff_pi.mpr fun i => by
        fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 18 => ℝ) _).contDiff
    have hW_cd : ContDiff ℝ (⊤ : ℕ∞) unpackW18 :=
      contDiff_pi.mpr fun i => by
        fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 18 => ℝ) _).contDiff
    have hY_cd : ContDiff ℝ (⊤ : ℕ∞) unpackY18 :=
      contDiff_pi.mpr fun i => by
        fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 18 => ℝ) _).contDiff
    have hJ_cd : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => unpackJ18 z i j) U_18 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 18 => ℝ) _).contDiff).contDiffOn
    have hΓ_erg : ∀ k i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => christoffel3 h q k i j)
        S.openErgoregion3 :=
      contDiffOn_christoffel3_quotientMetric3 S
    have hΓX : ∀ d a b : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel3 h (unpackX18 z) d a b) U_18 :=
      fun d a b => (hΓ_erg d a b).comp hX_cd.contDiffOn (fun _ hz => hz.1)
    have hΓY : ∀ m i j : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffel3 h (unpackY18 z) m i j) U_18 :=
      fun m i j => (hΓ_erg m i j).comp hY_cd.contDiffOn (fun _ hz => hz.2)
    have hw_i : ∀ a : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => unpackW18 z a) U_18 :=
      fun a => ((coordCLM3 a).contDiff.comp hW_cd).contDiffOn
    have hy_rhs : ∀ m : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ∑ a : Fin 3, unpackJ18 z m a * unpackW18 z a) U_18 :=
      fun m => ContDiffOn.sum fun a _ => (hJ_cd m a).mul (hw_i a)
    have hJ_rhs : ∀ m b : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => ∑ a : Fin 3, unpackW18 z a *
            ((∑ d : Fin 3, unpackJ18 z m d * christoffel3 h (unpackX18 z) d a b) -
             (∑ i : Fin 3, ∑ j : Fin 3,
               christoffel3 h (unpackY18 z) m i j * unpackJ18 z i a * unpackJ18 z j b))) U_18 :=
      fun m b => ContDiffOn.sum fun a _ => (hw_i a).mul
        ((ContDiffOn.sum fun d _ => (hJ_cd m d).mul (hΓX d a b)).sub
          (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
            ((hΓY m i j).mul (hJ_cd i a)).mul (hJ_cd j b)))
    rw [contDiffOn_pi]
    intro k
    fin_cases k
    · exact hw_i 0
    · exact hw_i 1
    · exact hw_i 2
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hy_rhs 0
    · exact hy_rhs 1
    · exact hy_rhs 2
    · exact hJ_rhs 0 0
    · exact hJ_rhs 0 1
    · exact hJ_rhs 0 2
    · exact hJ_rhs 1 0
    · exact hJ_rhs 1 1
    · exact hJ_rhs 1 2
    · exact hJ_rhs 2 0
    · exact hJ_rhs 2 1
    · exact hJ_rhs 2 2
  let M_Jsq : ℝ := Real.exp (6 * C_orb * (2 * Real.pi)) * 3 + 1
  have hMJsq_pos : 0 < M_Jsq := by dsimp [M_Jsq]; positivity
  let K_18 : Set (Fin 18 → ℝ) :=
    {z | unpackX18 z ∈ K_sp ∧ euclidSqFin 3 (unpackW18 z) ≤ r_g ^ 2 ∧
      unpackY18 z ∈ K_sp ∧
      (∑ m : Fin 3, ∑ b : Fin 3, (unpackJ18 z m b) ^ 2) ≤ M_Jsq}
  have hcont_Jsq18 : Continuous (fun z : Fin 18 → ℝ =>
      ∑ m : Fin 3, ∑ b : Fin 3, (unpackJ18 z m b) ^ 2) := by
    refine continuous_finsetSum Finset.univ fun m _ =>
      continuous_finsetSum Finset.univ fun b _ => ?_
    fin_cases m <;> fin_cases b <;> exact (continuous_apply _).pow 2
  have hK18_closed : IsClosed K_18 :=
    (hK_sp_cpt.isClosed.preimage hcont_X18).inter
      ((isClosed_le (continuous_euclidSqFin3.comp hcont_W18) continuous_const).inter
        ((hK_sp_cpt.isClosed.preimage hcont_Y18).inter
          (isClosed_le hcont_Jsq18 continuous_const)))
  have hK18_bdd : Bornology.IsBounded K_18 := by
    obtain ⟨B_sp, hB_sp⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hK_sp_cpt.isBounded
    let B_tot : ℝ := |B_sp| + r_g + Real.sqrt M_Jsq + 1
    have hBtot_nn : 0 ≤ B_tot := by dsimp [B_tot]; positivity
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨B_tot, fun z ⟨hzX, hzW, hzY, hzJ⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hBtot_nn]
    intro k; rw [Real.norm_eq_abs]
    have hX_le : ∀ i : Fin 3, |unpackX18 z i| ≤ |B_sp| := fun i => by
      have h1 := mem_closedBall_zero_iff.mp (hB_sp hzX)
      have h2 := (norm_le_pi_norm (unpackX18 z) i).trans h1
      rw [Real.norm_eq_abs] at h2
      exact h2.trans (le_abs_self _)
    have hY_le : ∀ i : Fin 3, |unpackY18 z i| ≤ |B_sp| := fun i => by
      have h1 := mem_closedBall_zero_iff.mp (hB_sp hzY)
      have h2 := (norm_le_pi_norm (unpackY18 z) i).trans h1
      rw [Real.norm_eq_abs] at h2
      exact h2.trans (le_abs_self _)
    have hW_le : ∀ i : Fin 3, |unpackW18 z i| ≤ r_g := fun i => by
      have hi : (unpackW18 z i) ^ 2 ≤ r_g ^ 2 :=
        (Finset.single_le_sum (f := fun j : Fin 3 => (unpackW18 z j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hzW
      have := Real.sqrt_le_sqrt hi
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_g_pos.le] at this
    have hJ_le : ∀ m b : Fin 3, |unpackJ18 z m b| ≤ Real.sqrt M_Jsq := fun m b => by
      have h1 : (unpackJ18 z m b) ^ 2 ≤ ∑ b' : Fin 3, (unpackJ18 z m b') ^ 2 :=
        Finset.single_le_sum (f := fun b' : Fin 3 => (unpackJ18 z m b') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have h2 : (∑ b' : Fin 3, (unpackJ18 z m b') ^ 2) ≤
          ∑ m' : Fin 3, ∑ b' : Fin 3, (unpackJ18 z m' b') ^ 2 :=
        Finset.single_le_sum (f := fun m' : Fin 3 => ∑ b' : Fin 3, (unpackJ18 z m' b') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ m)
      have := Real.sqrt_le_sqrt ((h1.trans h2).trans hzJ)
      rwa [Real.sqrt_sq_eq_abs] at this
    have hpos_aux : 0 ≤ r_g + Real.sqrt M_Jsq + 1 := by positivity
    have hpos_aux2 : 0 ≤ |B_sp| + Real.sqrt M_Jsq + 1 := by positivity
    have hpos_aux3 : 0 ≤ |B_sp| + r_g + 1 := by positivity
    fin_cases k
    · exact (hX_le 0).trans (by dsimp [B_tot]; linarith)
    · exact (hX_le 1).trans (by dsimp [B_tot]; linarith)
    · exact (hX_le 2).trans (by dsimp [B_tot]; linarith)
    · exact (hW_le 0).trans (by dsimp [B_tot]; linarith)
    · exact (hW_le 1).trans (by dsimp [B_tot]; linarith)
    · exact (hW_le 2).trans (by dsimp [B_tot]; linarith)
    · exact (hY_le 0).trans (by dsimp [B_tot]; linarith)
    · exact (hY_le 1).trans (by dsimp [B_tot]; linarith)
    · exact (hY_le 2).trans (by dsimp [B_tot]; linarith)
    · exact (hJ_le 0 0).trans (by dsimp [B_tot]; linarith)
    · exact (hJ_le 0 1).trans (by dsimp [B_tot]; linarith)
    · exact (hJ_le 0 2).trans (by dsimp [B_tot]; linarith)
    · exact (hJ_le 1 0).trans (by dsimp [B_tot]; linarith)
    · exact (hJ_le 1 1).trans (by dsimp [B_tot]; linarith)
    · exact (hJ_le 1 2).trans (by dsimp [B_tot]; linarith)
    · exact (hJ_le 2 0).trans (by dsimp [B_tot]; linarith)
    · exact (hJ_le 2 1).trans (by dsimp [B_tot]; linarith)
    · exact (hJ_le 2 2).trans (by dsimp [B_tot]; linarith)
  have hK18_cpt : IsCompact K_18 := Metric.isCompact_of_isClosed_isBounded hK18_closed hK18_bdd
  have hK18_sub : K_18 ⊆ U_18 := fun _ ⟨hX, _, hY, _⟩ => ⟨hKsp_erg hX, hKsp_erg hY⟩
  obtain ⟨V_18, F_18_cut, Φ_18, _, hK18_V18, _, hF18_cut_cd, hF18_cut_eq,
    hΦ18_cd, hΦ18_zero, _, hΦ18_ode⟩ :=
    exists_global_cutoff_ode_flow_fin hU18_open hK18_cpt hK18_sub hF18_cd
  let z_init : ℝ → Vec3 → (Fin 18 → ℝ) := fun t q =>
    pack18 x_0 (q - x_0) (φ t x_0) (jacMatrix3 (φ t) x_0)
  let I_ext : ℝ → Vec3 → Vec3 := fun t q => unpackY18 (Φ_18 1 (z_init t q))
  -- Smoothness and `2π`-periodicity of `I_ext`
  have hz_init_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec3 => z_init x.1 x.2) := by
    have hφ_x0_cd : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => φ t x_0 i) := fun i => by
      rw [contDiff_iff_contDiffAt]
      intro t
      exact ((hφ_cd i).contDiffAt
        ((isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hx0_W⟩)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    have hJ_x0_cd : ∀ m b : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => jacMatrix3 (φ t) x_0 m b) := by
      intro m b
      rw [contDiff_iff_contDiffAt]
      intro t
      let F_m : ℝ × Vec3 → ℝ := fun w => φ w.1 w.2 m
      have hFm_at : ∀ τ : ℝ, ContDiffAt ℝ (⊤ : ℕ∞) F_m (τ, x_0) := fun τ =>
        (hφ_cd m).contDiffAt ((isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hx0_W⟩)
      let ev_b : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (0, basisVec3 b)
      have heq_ev : (fun τ : ℝ => jacMatrix3 (φ τ) x_0 m b) =
          fun τ : ℝ => ev_b (fderiv ℝ F_m (τ, x_0)) := by
        ext τ
        unfold jacMatrix3 pderiv3; simp only [Matrix.of_apply]
        have hdF : DifferentiableAt ℝ F_m (τ, x_0) :=
          ((hFm_at τ).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt one_ne_zero
        have hinr : HasFDerivAt (fun w : Vec3 => (τ, w)) (ContinuousLinearMap.inr ℝ ℝ Vec3) x_0 := by
          have h0 := ((ContinuousLinearMap.inr ℝ ℝ Vec3).hasFDerivAt (x := x_0)).const_add
            (τ, (0 : Vec3))
          convert h0 using 1; funext w; exact Prod.ext (by simp) (by ext j; simp)
        have hc : HasFDerivAt (fun z : Vec3 => F_m (τ, z))
            ((fderiv ℝ F_m (τ, x_0)).comp (ContinuousLinearMap.inr ℝ ℝ Vec3)) x_0 :=
          hdF.hasFDerivAt.comp x_0 hinr
        change fderiv ℝ (fun z : Vec3 => F_m (τ, z)) x_0 (basisVec3 b) = _
        rw [hc.fderiv]; rfl
      rw [heq_ev]
      have hfd_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ F_m) (t, x_0) :=
        (hFm_at t).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
      exact ev_b.contDiff.contDiffAt.comp t
        (hfd_cd.comp t (contDiffAt_id.prodMk contDiffAt_const))
    refine contDiff_pi.mpr fun k => ?_
    fin_cases k
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
    · exact ((coordCLM3 0).contDiff.comp contDiff_snd).sub contDiff_const
    · exact ((coordCLM3 1).contDiff.comp contDiff_snd).sub contDiff_const
    · exact ((coordCLM3 2).contDiff.comp contDiff_snd).sub contDiff_const
    · exact (hφ_x0_cd 0).comp contDiff_fst
    · exact (hφ_x0_cd 1).comp contDiff_fst
    · exact (hφ_x0_cd 2).comp contDiff_fst
    · exact (hJ_x0_cd 0 0).comp contDiff_fst
    · exact (hJ_x0_cd 0 1).comp contDiff_fst
    · exact (hJ_x0_cd 0 2).comp contDiff_fst
    · exact (hJ_x0_cd 1 0).comp contDiff_fst
    · exact (hJ_x0_cd 1 1).comp contDiff_fst
    · exact (hJ_x0_cd 1 2).comp contDiff_fst
    · exact (hJ_x0_cd 2 0).comp contDiff_fst
    · exact (hJ_x0_cd 2 1).comp contDiff_fst
    · exact (hJ_x0_cd 2 2).comp contDiff_fst
  have hY18_cd : ContDiff ℝ (⊤ : ℕ∞) unpackY18 :=
    contDiff_pi.mpr fun i => by
      fin_cases i <;> exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 18 => ℝ) _).contDiff
  have hI_ext_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec3 => I_ext x.1 x.2) :=
    hY18_cd.comp (hΦ18_cd.comp (contDiff_const.prodMk hz_init_cd))
  have hI_ext_per : ∀ t : ℝ, ∀ q : Vec3, I_ext (t + 2 * Real.pi) q = I_ext t q := by
    intro t q
    have hev : φ (t + 2 * Real.pi) =ᶠ[𝓝 x_0] φ t := by
      filter_upwards [hW_open.mem_nhds hx0_W] with z hz
      exact hφ_per t z hz
    have hJ_eq : jacMatrix3 (φ (t + 2 * Real.pi)) x_0 = jacMatrix3 (φ t) x_0 := by
      ext m b; unfold jacMatrix3; simp only [Matrix.of_apply]
      exact pderiv3_eq_of_eventuallyEq (hev.fun_comp (fun v : Vec3 => v m)) b
    dsimp [I_ext, z_init]
    rw [hφ_per t x_0 hx0_W, hJ_eq]
  -- Agreement `I_ext t q = φ t q` on `W_neg_p = {q ∈ euclidBall3 p r_p | f₃ q < 0}`
  have hI_eq_φ : ∀ t : ℝ, ∀ q ∈ euclidBall3 p r_p, f₃ q < 0 → I_ext t q = φ t q := by
    intro t q hq hf_neg
    have hq_cl : q ∈ euclidClosedBall3 p r_p :=
      (mem_euclidClosedBall3_iff_norm hr_p_pos.le).mpr
        ((mem_euclidBall3_iff_norm hr_p_pos).mp hq).le
    obtain ⟨hqx0_sq, hseg_Kg, _⟩ := hseg_props q hq_cl
    have hseg_mono := (hf₃_seg_mono q hq_cl).1
    let x_s : ℝ → Vec3 := fun s => x_0 + s • (q - x_0)
    have hxs_sdiff : ∀ s ∈ Icc (0 : ℝ) 1, x_s s ∈ U_amb \ H := by
      intro s hs
      have hKg := hseg_Kg s hs
      refine ⟨(hKg_sub hKg).1.2, fun hH => ?_⟩
      have hlt : f₃ (x_s s) < 0 := lt_of_le_of_lt (hseg_mono s hs) hf_neg
      exact not_le_of_gt hlt (hf₃_H (x_s s) ⟨(hKg_sub hKg).1.1, hH⟩)
    have hxs_W : ∀ s ∈ Icc (0 : ℝ) 1, x_s s ∈ extDomain3 S P H := fun s hs => by
      have : x_s s ∈ U_amb ∩ extDomain3 S P H := by
        rw [← hU_amb_sdiff]; exact hxs_sdiff s hs
      exact this.2
    let γ_true : ℝ → (Fin 18 → ℝ) := fun s =>
      pack18 (x_s s) (q - x_0) (φ t (x_s s)) (jacMatrix3 (φ t) (x_s s))
    have hγ_in_K18 : ∀ s ∈ Icc (0 : ℝ) 1, γ_true s ∈ K_18 := by
      intro s hs
      obtain ⟨hX, hW, hY, hJ⟩ := unpack_pack18 (x_s s) (q - x_0) (φ t (x_s s))
        (jacMatrix3 (φ t) (x_s s))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hX]; exact hVsp_Ksp (hKg_sub (hseg_Kg s hs)).2
      · rw [hW]; exact hqx0_sq
      · rw [hY]; exact hVsp_Ksp (hKp_Vsp (Or.inl (hU_amb_orb (x_s s) (hxs_sdiff s hs) t).1.1))
      · rw [hJ]
        have hb := hJ_unif_bd t (x_s s) (hxs_sdiff s hs)
        dsimp [M_Jsq]; linarith
    have hφt_cd_W : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => φ t z i) (extDomain3 S P H) :=
      fun i => (hφ_cd i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun z hz => ⟨trivial, hz⟩)
    have hγ_ode : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k : Fin 18,
        HasDerivAt (fun τ => γ_true τ k) (F_18_cut (γ_true s) k) s := by
      intro s hs k
      rw [hF18_cut_eq (γ_true s) (hK18_V18 (hγ_in_K18 s hs))]
      obtain ⟨hX, hW, hY, hJ⟩ := unpack_pack18 (x_s s) (q - x_0) (φ t (x_s s))
        (jacMatrix3 (φ t) (x_s s))
      have hxs_hd : ∀ a : Fin 3, HasDerivAt (fun τ => x_s τ a) ((q - x_0) a) s := fun a => by
        simpa [x_s, Pi.add_apply, Pi.smul_apply] using
          ((hasDerivAt_id' s).mul_const ((q - x_0) a)).const_add (x_0 a)
      have hxs_erg : x_s s ∈ S.openErgoregion3 := hU_amb_erg (hxs_sdiff s hs).1
      have hφ_xs_erg : φ t (x_s s) ∈ S.openErgoregion3 :=
        hK_orb_erg (hU_amb_orb (x_s s) (hxs_sdiff s hs) t).1.1
      have hJ_unit : IsUnit (jacMatrix3 (φ t) (x_s s)).det := by
        have hpb := hφ_pb3 t (x_s s) (hxs_W s hs)
        have hdet_pb : (pullbackMetric3 h (φ t) (x_s s)).det =
            (jacMatrix3 (φ t) (x_s s)).det * (h (φ t (x_s s))).det *
              (jacMatrix3 (φ t) (x_s s)).det := by
          unfold pullbackMetric3
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        rw [hpb] at hdet_pb
        have hne : (jacMatrix3 (φ t) (x_s s)).det ≠ 0 := by
          intro h0
          have hdet_ne : (h (x_s s)).det ≠ 0 := isUnit_iff_ne_zero.mp (hh_det_erg _ hxs_erg)
          apply hdet_ne; rw [hdet_pb, h0]; ring
        exact isUnit_iff_ne_zero.mpr hne
      let W_plus : Set Vec3 := extDomain3 S P H ∩ S.openErgoregion3
      have hWp_open : IsOpen W_plus := hW_open.inter S.isOpen_openErgoregion3
      have hxs_Wp : x_s s ∈ W_plus := ⟨hxs_W s hs, hxs_erg⟩
      have hp2_eq : ∀ m a b : Fin 3,
          pderiv3 a (pderiv3 b (fun z => φ t z m)) (x_s s) =
            (∑ d : Fin 3, jacMatrix3 (φ t) (x_s s) m d * christoffel3 h (x_s s) d a b) -
            (∑ i : Fin 3, ∑ j : Fin 3,
              christoffel3 h (φ t (x_s s)) m i j *
                jacMatrix3 (φ t) (x_s s) i a * jacMatrix3 (φ t) (x_s s) j b) := by
        intro m a b
        have hchr_eq : ∀ d : Fin 3,
            christoffel3 (pullbackMetric3 h (φ t)) (x_s s) d a b =
              christoffel3 h (x_s s) d a b := by
          intro d; unfold christoffel3
          rw [hφ_pb3 t (x_s s) (hxs_W s hs)]
          congr 1; refine Finset.sum_congr rfl fun l _ => ?_
          have hev_pb : ∀ u v : Fin 3,
              (fun z => pullbackMetric3 h (φ t) z u v) =ᶠ[𝓝 (x_s s)] (fun z => h z u v) := by
            intro u v
            filter_upwards [hW_open.mem_nhds (hxs_W s hs)] with z hz
            exact congr_fun (congr_fun (hφ_pb3 t z hz) u) v
          rw [pderiv3_eq_of_eventuallyEq (hev_pb b l) a,
              pderiv3_eq_of_eventuallyEq (hev_pb a l) b,
              pderiv3_eq_of_eventuallyEq (hev_pb a b) l]
        have hmul := christoffel3_pullbackMetric3_mulVec
          (U_z := U_amb \ H) (U_q := S.openErgoregion3)
          (by rw [hU_amb_sdiff]; exact hU_amb_open.inter hW_open)
          S.isOpen_openErgoregion3
          (fun z hz => hK_orb_erg (hU_amb_orb z hz t).1.1)
          (fun i j => (hh_cd_Ω i j).mono fun z hz => S.Q_sub_Ω₃ hz.1)
          hh_symm_erg hh_det_erg
          (fun i => (hφt_cd_W i).mono fun z hz => by
            have : z ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
            exact this.2)
          (hxs_sdiff s hs) hJ_unit m a b
        have hsum_chr :
            (∑ d : Fin 3, jacMatrix3 (φ t) (x_s s) m d *
              christoffel3 (pullbackMetric3 h (φ t)) (x_s s) d a b) =
            ∑ d : Fin 3, jacMatrix3 (φ t) (x_s s) m d * christoffel3 h (x_s s) d a b :=
          Finset.sum_congr rfl fun d _ => by rw [hchr_eq d]
        linarith [hmul, hsum_chr]
      have hy_hd : ∀ m : Fin 3,
          HasDerivAt (fun τ => φ t (x_s τ) m)
            (∑ a : Fin 3, jacMatrix3 (φ t) (x_s s) m a * (q - x_0) a) s := by
        intro m
        have hd : DifferentiableAt ℝ (fun z => φ t z m) (x_s s) :=
          (((hφt_cd_W m).contDiffAt (hW_open.mem_nhds (hxs_W s hs))).of_le
            (by simp)).differentiableAt one_ne_zero
        exact (hasDerivAt_comp_vec3 hd hxs_hd).congr_deriv (by
          unfold dirDeriv3 jacMatrix3; simp only [Matrix.of_apply, Fin.sum_univ_three]; ring)
      have hJ_hd_s : ∀ m b : Fin 3,
          HasDerivAt (fun τ => jacMatrix3 (φ t) (x_s τ) m b)
            (∑ a : Fin 3, (q - x_0) a *
              ((∑ d : Fin 3, jacMatrix3 (φ t) (x_s s) m d * christoffel3 h (x_s s) d a b) -
               (∑ i : Fin 3, ∑ j : Fin 3,
                 christoffel3 h (φ t (x_s s)) m i j *
                   jacMatrix3 (φ t) (x_s s) i a * jacMatrix3 (φ t) (x_s s) j b))) s := by
        intro m b
        have hd : DifferentiableAt ℝ (fun z => jacMatrix3 (φ t) z m b) (x_s s) :=
          (((contDiffOn_jacMatrix3 hW_open hφt_cd_W m b).contDiffAt
            (hW_open.mem_nhds (hxs_W s hs))).of_le (by simp)).differentiableAt one_ne_zero
        refine (hasDerivAt_comp_vec3 hd hxs_hd).congr_deriv ?_
        unfold dirDeriv3
        refine Finset.sum_congr rfl fun a _ => ?_
        change (q - x_0) a * pderiv3 a (pderiv3 b (fun z => φ t z m)) (x_s s) = _
        rw [hp2_eq m a b]
      dsimp only [F_18]
      rw [hX, hW, hY, hJ]
      fin_cases k
      · exact hxs_hd 0
      · exact hxs_hd 1
      · exact hxs_hd 2
      · exact hasDerivAt_const s _
      · exact hasDerivAt_const s _
      · exact hasDerivAt_const s _
      · exact hy_hd 0
      · exact hy_hd 1
      · exact hy_hd 2
      · exact hJ_hd_s 0 0
      · exact hJ_hd_s 0 1
      · exact hJ_hd_s 0 2
      · exact hJ_hd_s 1 0
      · exact hJ_hd_s 1 1
      · exact hJ_hd_s 1 2
      · exact hJ_hd_s 2 0
      · exact hJ_hd_s 2 1
      · exact hJ_hd_s 2 2
    have huniq := ode_unique_on_Icc (U := Set.univ) (F := F_18_cut)
      isOpen_univ ((hF18_cut_cd.of_le (by simp)).contDiffOn)
      (t₀ := 0) ⟨le_rfl, zero_le_one⟩
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s _ k => hΦ18_ode s (z_init t q) k)
      hγ_ode
      (by
        rw [hΦ18_zero]
        dsimp [z_init, γ_true, x_s]
        have hx0_s : x_0 + (0 : ℝ) • (q - x_0) = x_0 := by ext i; simp
        rw [hx0_s])
    have h1 := huniq 1 ⟨zero_le_one, le_rfl⟩
    dsimp [I_ext]
    rw [h1]
    have hx1 : x_s 1 = q := by dsimp [x_s]; ext i; simp
    dsimp [γ_true]
    rw [hx1, (unpack_pack18 q (q - x_0) (φ t q) (jacMatrix3 (φ t) q)).2.2.1]
  -- Construct sequence `q_seq n = p - (δ₀ / (n + 2)) • g_0 → p` inside `{euclidBall3 p r_p | f₃ < 0}`
  let δ₀ : ℝ := r_p / (2 * euclidNorm3 g_0)
  have hδ₀_pos : 0 < δ₀ := div_pos hr_p_pos (by positivity)
  let q_seq : ℕ → Vec3 := fun n => p - (δ₀ / ((n : ℝ) + 2)) • g_0
  have hq_seq_tendsto : Tendsto q_seq atTop (𝓝 p) := by
    have hdiv_tendsto : Tendsto (fun n : ℕ => δ₀ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (|δ₀| / ε)
      refine ⟨N, fun n hn => ?_⟩
      have hn_pos : 0 < (n : ℝ) + 2 := by positivity
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos]
      have hgt : |δ₀| / ε < (n : ℝ) + 2 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact (div_lt_iff₀ hn_pos).mpr (by
        have := (div_lt_iff₀ hε).mp hgt
        linarith)
    have h1 : Tendsto (fun n : ℕ => p - (δ₀ / ((n : ℝ) + 2)) • g_0) atTop
        (𝓝 (p - (0 : ℝ) • g_0)) :=
      tendsto_const_nhds.sub (hdiv_tendsto.smul_const g_0)
    simpa using h1
  have hq_seq_props : ∀ n : ℕ,
      q_seq n ∈ euclidBall3 p r_p ∧ f₃ (q_seq n) < 0 ∧ q_seq n ∈ extDomain3 S P H := by
    intro n
    let δ := δ₀ / ((n : ℝ) + 2)
    have hδ_pos : 0 < δ := div_pos hδ₀_pos (by positivity)
    have hδ_lt_δ₀ : δ < δ₀ := div_lt_self hδ₀_pos (by linarith)
    have hnorm_qp : euclidNorm3 (q_seq n - p) < r_p := by
      have hsub : q_seq n - p = (-δ) • g_0 := by
        dsimp [q_seq, δ]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub, euclidNorm3_smul, abs_neg, abs_of_pos hδ_pos]
      have : δ₀ * euclidNorm3 g_0 = r_p / 2 := by
        dsimp [δ₀]; field_simp [ne_of_gt hg₀_norm_pos]
      nlinarith [hg₀_norm_pos, hδ_lt_δ₀, hr_p_pos]
    have h_in_Bp : q_seq n ∈ euclidBall3 p r_p :=
      (mem_euclidBall3_iff_norm hr_p_pos).mpr hnorm_qp
    -- Along `τ ∈ [0, δ]`, `τ ↦ f₃(p - τ • g_0)` has derivative `< 0`, so `f₃(q_seq n) < f₃ p = 0`
    let σ_r : ℝ → Vec3 := fun τ => p - τ • g_0
    have hσ_Kg : ∀ τ ∈ Icc (0 : ℝ) δ, σ_r τ ∈ euclidClosedBall3 p r_g := by
      intro τ hτ
      rw [mem_euclidClosedBall3_iff_norm hr_g_pos.le]
      have hsub : σ_r τ - p = (-τ) • g_0 := by
        dsimp [σ_r]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub, euclidNorm3_smul, abs_neg, abs_of_nonneg hτ.1]
      have h1 : τ * euclidNorm3 g_0 ≤ δ * euclidNorm3 g_0 :=
        mul_le_mul_of_nonneg_right hτ.2 hg₀_norm_pos.le
      have h2 : δ * euclidNorm3 g_0 < r_p := by
        have hsub2 : q_seq n - p = (-δ) • g_0 := by
          dsimp [q_seq, δ]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsub2, euclidNorm3_smul, abs_neg, abs_of_pos hδ_pos] at hnorm_qp
        exact hnorm_qp
      dsimp [r_p] at h2; linarith
    have hneg_deriv : ∀ τ ∈ Icc (0 : ℝ) δ,
        HasDerivAt (fun s => f₃ (σ_r s)) (-dirDeriv3 f₃ (σ_r τ) g_0) τ ∧
        -dirDeriv3 f₃ (σ_r τ) g_0 < 0 := by
      intro τ hτ
      have hz_Kg := hσ_Kg τ hτ
      have hfd : DifferentiableAt ℝ f₃ (σ_r τ) :=
        ((hf₃_cd.contDiffAt (hVf_open.mem_nhds (hKg_sub hz_Kg).1.1)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hσ_hd : ∀ i : Fin 3, HasDerivAt (fun s => σ_r s i) (-g_0 i) τ := fun i => by
        have h0 := ((hasDerivAt_id' τ).mul_const (g_0 i)).const_sub (p i)
        simpa [σ_r, Pi.sub_apply, Pi.smul_apply] using h0
      have hcomp : HasDerivAt (fun s => f₃ (σ_r s)) (-dirDeriv3 f₃ (σ_r τ) g_0) τ :=
        (hasDerivAt_comp_vec3 hfd hσ_hd).congr_deriv (by
          unfold dirDeriv3; simp only [Fin.sum_univ_three]; ring)
      refine ⟨hcomp, ?_⟩
      let df_z : Vec3 := fun i => pderiv3 i f₃ (σ_r τ)
      have hsplit : dirDeriv3 f₃ (σ_r τ) g_0 =
          euclidSqFin 3 g_0 + euclidDot3 (df_z - g_0) g_0 := by
        unfold dirDeriv3 euclidSqFin euclidDot3
        simp only [df_z, Pi.sub_apply, Fin.sum_univ_three]; ring
      have hcs : |euclidDot3 (df_z - g_0) g_0| ≤ (euclidNorm3 g_0 / 4) * euclidNorm3 g_0 :=
        (abs_euclidDot3_le (df_z - g_0) g_0).trans
          (mul_le_mul_of_nonneg_right (hKg_grad _ hz_Kg) hg₀_norm_pos.le)
      have hlow := (abs_le.mp hcs).1
      rw [← sq_euclidNorm3'] at hsplit
      nlinarith [sq_pos_of_pos hg₀_norm_pos]
    have hanti : StrictAntiOn (fun s => f₃ (σ_r s)) (Icc 0 δ) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 δ)
        (fun τ hτ => (hneg_deriv τ hτ).1.continuousAt.continuousWithinAt)
        (fun τ hτ => by
          have hcc : τ ∈ Icc (0 : ℝ) δ := interior_subset hτ
          rw [(hneg_deriv τ hcc).1.deriv]
          exact (hneg_deriv τ hcc).2)
    have hf_qn_neg : f₃ (q_seq n) < 0 := by
      have hlt : f₃ (σ_r δ) < f₃ (σ_r 0) := hanti ⟨le_rfl, hδ_pos.le⟩ ⟨hδ_pos.le, le_rfl⟩ hδ_pos
      have h0 : σ_r 0 = p := by dsimp [σ_r]; ext i; simp
      rw [h0, hf₃_p] at hlt
      exact hlt
    have hqn_Kg : q_seq n ∈ euclidClosedBall3 p r_g := hσ_Kg δ ⟨hδ_pos.le, le_rfl⟩
    have hqn_sdiff : q_seq n ∈ U_amb \ H :=
      ⟨(hKg_sub hqn_Kg).1.2, fun hH =>
        not_le_of_gt hf_qn_neg (hf₃_H (q_seq n) ⟨(hKg_sub hqn_Kg).1.1, hH⟩)⟩
    have hqn_W : q_seq n ∈ extDomain3 S P H := by
      have : q_seq n ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
      exact this.2
    exact ⟨h_in_Bp, hf_qn_neg, hqn_W⟩
  -- Deduce `I_ext 0 p = p`, `I_ext t p ∈ frontier H ∩ S.openErgoregion3`, and strict null-convex support
  have hI0_p : I_ext 0 p = p := by
    have hI0_cont : Continuous (I_ext 0) :=
      (hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)).continuous
    have ht1 : Tendsto (fun n => I_ext 0 (q_seq n)) atTop (𝓝 (I_ext 0 p)) :=
      hI0_cont.continuousAt.tendsto.comp hq_seq_tendsto
    have ht2 : Tendsto (fun n => I_ext 0 (q_seq n)) atTop (𝓝 p) := by
      refine hq_seq_tendsto.congr' (Filter.Eventually.of_forall fun n => ?_)
      obtain ⟨hBp, hfneg, hW⟩ := hq_seq_props n
      dsimp only
      rw [hI_eq_φ 0 (q_seq n) hBp hfneg, hφ_zero (q_seq n) hW]
    exact tendsto_nhds_unique ht1 ht2
  have hIt_p_fr : ∀ t : ℝ, I_ext t p ∈ frontier H ∩ S.openErgoregion3 := by
    intro t
    have hIt_cont : Continuous (I_ext t) :=
      (hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)).continuous
    have ht_seq : Tendsto (fun n => φ t (q_seq n)) atTop (𝓝 (I_ext t p)) := by
      refine (hIt_cont.continuousAt.tendsto.comp hq_seq_tendsto).congr'
        (Filter.Eventually.of_forall fun n => ?_)
      exact hI_eq_φ t (q_seq n) (hq_seq_props n).1 (hq_seq_props n).2.1
    have h_in_Korb : I_ext t p ∈ K_orb :=
      hK_orb_cpt.isClosed.mem_of_tendsto ht_seq (Filter.Eventually.of_forall fun n => by
        have hqn_sdiff : q_seq n ∈ U_amb \ H := by
          rw [hU_amb_sdiff]
          exact ⟨(hKg_sub ((mem_euclidClosedBall3_iff_norm hr_g_pos.le).mpr
            (by
              have := (mem_euclidBall3_iff_norm hr_p_pos).mp (hq_seq_props n).1
              dsimp [r_p] at this; linarith))).1.2, (hq_seq_props n).2.2⟩
        exact (hU_amb_orb (q_seq n) hqn_sdiff t).1.1)
    have h_erg : I_ext t p ∈ S.openErgoregion3 := hK_orb_erg h_in_Korb
    have h_clW : I_ext t p ∈ closure (extDomain3 S P H) :=
      mem_closure_of_tendsto ht_seq (Filter.Eventually.of_forall fun n =>
        hφ_maps t (q_seq n) (hq_seq_props n).2.2)
    have hp_H : p ∈ H := hfam.H_compact.isClosed.frontier_subset hp.1
    have h_not_W : I_ext t p ∉ extDomain3 S P H := by
      intro hW_in
      have hφnt_cont : ContinuousAt (φ (-t)) (I_ext t p) :=
        continuousAt_pi.mpr fun i =>
          (((hφ_cd i).contDiffAt
            ((isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hW_in⟩)).comp (I_ext t p)
            (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
      have ht_back : Tendsto (fun n => φ (-t) (φ t (q_seq n))) atTop (𝓝 (φ (-t) (I_ext t p))) :=
        hφnt_cont.tendsto.comp ht_seq
      have ht_id : Tendsto (fun n => φ (-t) (φ t (q_seq n))) atTop (𝓝 p) := by
        refine hq_seq_tendsto.congr' (Filter.Eventually.of_forall fun n => ?_)
        have hWn := (hq_seq_props n).2.2
        dsimp only
        rw [← hφ_add (-t) t (q_seq n) hWn, neg_add_cancel, hφ_zero (q_seq n) hWn]
      have heq_p : p = φ (-t) (I_ext t p) := tendsto_nhds_unique ht_id ht_back
      have hp_in_W : p ∈ extDomain3 S P H := heq_p ▸ hφ_maps (-t) (I_ext t p) hW_in
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 p hp_H hp_in_W
    have h_in_H : I_ext t p ∈ H := by
      by_contra hnotH
      apply h_not_W
      by_cases hcl_Cm : I_ext t p ∈ closure P.C_minus
      · exact Or.inl (P.closure_C_minus_sub ⟨hcl_Cm, h_erg.1⟩)
      · exact Or.inr ⟨⟨⟨⟨h_erg.1, h_erg.2.le⟩, fun hCm => hcl_Cm (subset_closure hCm)⟩,
          hnotH⟩, h_erg⟩
    have h_not_intH : I_ext t p ∉ interior H := by
      intro hint
      obtain ⟨w, hw_int, hw_W⟩ := _root_.mem_closure_iff.mp h_clW (interior H) isOpen_interior hint
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 w (interior_subset hw_int) hw_W
    exact ⟨⟨subset_closure h_in_H, h_not_intH⟩, h_erg⟩
  -- Transport `HasStrictTNullConvexSupportAt4 S H (I_ext t p)` for every `t : ℝ`
  have hIt_supp : ∀ t : ℝ, HasStrictTNullConvexSupportAt4 S H (I_ext t p) := by
    intro t
    have hγ_erg : I_ext t p ∈ S.openErgoregion3 := (hIt_p_fr t).2
    have hIt_cd : ContDiff ℝ (⊤ : ℕ∞) (I_ext t) :=
      hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)
    let U_z0 : Set Vec3 := euclidBall3 p r_p ∩ (I_ext t) ⁻¹' S.openErgoregion3
    have hUz0_open : IsOpen U_z0 :=
      (isOpen_euclidBall3 p r_p).inter (S.isOpen_openErgoregion3.preimage hIt_cd.continuous)
    have hp_Uz0 : p ∈ U_z0 := ⟨mem_euclidBall3_self p hr_p_pos, hγ_erg⟩
    let W_neg_p : Set Vec3 := {q ∈ euclidBall3 p r_p | f₃ q < 0}
    have hWneg_open : IsOpen W_neg_p :=
      (hf₃_cd.continuousOn.mono hBp_Vf).isOpen_inter_preimage (isOpen_euclidBall3 p r_p) isOpen_Iio
    have hpb_cd_Uz0 : ∀ i j : Fin 3,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => pullbackMetric3 h (I_ext t) z i j) U_z0 := by
      intro i j
      have hfn : (fun z => pullbackMetric3 h (I_ext t) z i j) =
          fun z => ∑ a : Fin 3, ∑ b : Fin 3,
            jacMatrix3 (I_ext t) z a i * h (I_ext t z) a b * jacMatrix3 (I_ext t) z b j := by
        ext z; unfold pullbackMetric3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring
      rw [hfn]
      have hIt_i : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => I_ext t z k) U_z0 :=
        fun k => (((coordCLM3 k).contDiff).comp hIt_cd).contDiffOn
      exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        ((contDiffOn_jacMatrix3 hUz0_open hIt_i a i).mul
          ((hh_cd_Ω a b).comp hIt_cd.contDiffOn fun _ hz => S.Q_sub_Ω₃ hz.2.1)).mul
          (contDiffOn_jacMatrix3 hUz0_open hIt_i b j)
    have hpb_on_Wneg : ∀ q ∈ W_neg_p,
        pullbackMetric3 h (I_ext t) q = h q ∧
        (∀ a i j : Fin 3,
          pderiv3 a (fun z => pullbackMetric3 h (I_ext t) z i j) q =
            pderiv3 a (fun z => h z i j) q) := by
      intro q hq
      have hev_I : I_ext t =ᶠ[𝓝 q] φ t := by
        filter_upwards [hWneg_open.mem_nhds hq] with z hz
        exact hI_eq_φ t z hz.1 hz.2
      have hev_J : ∀ m c : Fin 3,
          (fun z => jacMatrix3 (I_ext t) z m c) =ᶠ[𝓝 q] (fun z => jacMatrix3 (φ t) z m c) := by
        intro m c
        filter_upwards [eventually_eventually_nhds.mpr hev_I] with z (hz : I_ext t =ᶠ[𝓝 z] φ t)
        unfold jacMatrix3; simp only [Matrix.of_apply]
        exact pderiv3_eq_of_eventuallyEq (hz.fun_comp (fun v : Vec3 => v m)) c
      have hev_pb : ∀ i j : Fin 3,
          (fun z => pullbackMetric3 h (I_ext t) z i j) =ᶠ[𝓝 q] (fun z => h z i j) := by
        intro i j
        have hq_Kg : q ∈ euclidClosedBall3 p r_g :=
          (mem_euclidClosedBall3_iff_norm hr_g_pos.le).mpr (by
            have := (mem_euclidBall3_iff_norm hr_p_pos).mp hq.1
            dsimp [r_p] at this; linarith)
        have hq_W : q ∈ extDomain3 S P H := by
          have hsdiff : q ∈ U_amb \ H :=
            ⟨(hKg_sub hq_Kg).1.2, fun hH =>
              not_le_of_gt hq.2 (hf₃_H q ⟨(hKg_sub hq_Kg).1.1, hH⟩)⟩
          have : q ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
          exact this.2
        filter_upwards [hWneg_open.mem_nhds hq, hW_open.mem_nhds hq_W,
          hev_I,
          hev_J 0 i, hev_J 1 i, hev_J 2 i,
          hev_J 0 j, hev_J 1 j, hev_J 2 j] with z _ hzW hzI hJ0i hJ1i hJ2i hJ0j hJ1j hJ2j
        have hpb_z : pullbackMetric3 h (φ t) z i j = h z i j :=
          congr_fun (congr_fun (hφ_pb3 t z hzW) i) j
        rw [← hpb_z]
        unfold pullbackMetric3
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          hzI, hJ0i, hJ1i, hJ2i, hJ0j, hJ1j, hJ2j]
      refine ⟨?_, fun a i j => pderiv3_eq_of_eventuallyEq (hev_pb i j) a⟩
      ext i j; exact (hev_pb i j).self_of_nhds
    have hpb_at_p : pullbackMetric3 h (I_ext t) p = h p := by
      ext i j
      have hc1 : ContinuousAt (fun z => pullbackMetric3 h (I_ext t) z i j) p :=
        (hpb_cd_Uz0 i j).continuousOn.continuousAt (hUz0_open.mem_nhds hp_Uz0)
      have hc2 : ContinuousAt (fun z => h z i j) p :=
        (hh_cd_Ω i j).continuousOn.continuousAt (S.isOpen_Ω₃.mem_nhds (S.Q_sub_Ω₃ hp.2.1))
      exact tendsto_nhds_unique (hc1.tendsto.comp hq_seq_tendsto)
        ((hc2.tendsto.comp hq_seq_tendsto).congr fun n =>
          congr_fun (congr_fun (hpb_on_Wneg (q_seq n)
            ⟨(hq_seq_props n).1, (hq_seq_props n).2.1⟩).1 i) j |>.symm)
    have hp_pb_at_p : ∀ a i j : Fin 3,
        pderiv3 a (fun z => pullbackMetric3 h (I_ext t) z i j) p =
          pderiv3 a (fun z => h z i j) p := by
      intro a i j
      have hc1 : ContinuousAt (pderiv3 a (fun z => pullbackMetric3 h (I_ext t) z i j)) p :=
        (contDiffOn_pderiv3_top a hUz0_open (hpb_cd_Uz0 i j)).continuousOn.continuousAt
          (hUz0_open.mem_nhds hp_Uz0)
      have hc2 : ContinuousAt (pderiv3 a (fun z => h z i j)) p :=
        (contDiffOn_pderiv3_top a S.isOpen_Ω₃ (hh_cd_Ω i j)).continuousOn.continuousAt
          (S.isOpen_Ω₃.mem_nhds (S.Q_sub_Ω₃ hp.2.1))
      exact tendsto_nhds_unique (hc1.tendsto.comp hq_seq_tendsto)
        ((hc2.tendsto.comp hq_seq_tendsto).congr fun n =>
          ((hpb_on_Wneg (q_seq n) ⟨(hq_seq_props n).1, (hq_seq_props n).2.1⟩).2 a i j).symm)
    have hchr_pb_p : ∀ d a b : Fin 3,
        christoffel3 (pullbackMetric3 h (I_ext t)) p d a b = christoffel3 h p d a b := by
      intro d a b; unfold christoffel3
      rw [hpb_at_p]
      congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      rw [hp_pb_at_p a b l, hp_pb_at_p b a l, hp_pb_at_p l a b]
    have hJ_p_unit : IsUnit (jacMatrix3 (I_ext t) p).det := by
      have hdet_eq : (pullbackMetric3 h (I_ext t) p).det =
          (jacMatrix3 (I_ext t) p).det * (h (I_ext t p)).det *
            (jacMatrix3 (I_ext t) p).det := by
        unfold pullbackMetric3
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      rw [hpb_at_p] at hdet_eq
      refine isUnit_iff_ne_zero.mpr fun h0 => ?_
      apply isUnit_iff_ne_zero.mp (hh_det_erg p hp.2)
      rw [hdet_eq, h0]; ring
    have hIt_Uz0_cd : ∀ k : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => I_ext t z k) U_z0 :=
      fun k => (((coordCLM3 k).contDiff).comp hIt_cd).contDiffOn
    obtain ⟨V_z, V_q, I_inv, hVz_open, hp_Vz, hVz_sub_Uz0, hVq_open, hγ_Vq,
      hmaps_It, hmaps_Iinv, hleft_inv, hright_inv, _, hIinv_cd⟩ :=
      exists_smooth_local_diffeo3 hUz0_open hIt_Uz0_cd hp_Uz0 hJ_p_unit
    let V_q' : Set Vec3 := V_q ∩ S.openErgoregion3
    have hVq'_open : IsOpen V_q' := hVq_open.inter S.isOpen_openErgoregion3
    have hγ_Vq' : I_ext t p ∈ V_q' := ⟨hγ_Vq, hγ_erg⟩
    let F_t : Vec3 → ℝ := fun y => f₃ (I_inv y)
    have hIinv_cd_pi : ContDiffOn ℝ (⊤ : ℕ∞) I_inv V_q' :=
      (contDiffOn_pi.mpr hIinv_cd).mono inter_subset_left
    have hmaps_Iinv_Vf : MapsTo I_inv V_q' V_f :=
      fun y hy => hBp_Vf (hVz_sub_Uz0 (hmaps_Iinv hy.1)).1
    have hFt_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_t V_q' := hf₃_cd.comp hIinv_cd_pi hmaps_Iinv_Vf
    have hFt_p : F_t (I_ext t p) = 0 := by
      dsimp [F_t]; rw [hleft_inv p hp_Vz, hf₃_p]
    have hFt_H : ∀ y ∈ V_q' ∩ H, 0 ≤ F_t y := by
      intro y ⟨hyVq', hyH⟩
      by_contra hlt; push Not at hlt
      let q := I_inv y
      have hq_Vz : q ∈ V_z := hmaps_Iinv hyVq'.1
      have hq_Bp : q ∈ euclidBall3 p r_p := (hVz_sub_Uz0 hq_Vz).1
      have hy_eq : I_ext t q = y := hright_inv y hyVq'.1
      have hφ_eq : φ t q = y := by
        rw [← hy_eq]; exact (hI_eq_φ t q hq_Bp hlt).symm
      have hq_Kg : q ∈ euclidClosedBall3 p r_g :=
        (mem_euclidClosedBall3_iff_norm hr_g_pos.le).mpr (by
          have := (mem_euclidBall3_iff_norm hr_p_pos).mp hq_Bp
          dsimp [r_p] at this; linarith)
      have hq_W : q ∈ extDomain3 S P H := by
        have hsdiff : q ∈ U_amb \ H :=
          ⟨(hKg_sub hq_Kg).1.2, fun hH =>
            not_le_of_gt hlt (hf₃_H q ⟨(hKg_sub hq_Kg).1.1, hH⟩)⟩
        have : q ∈ U_amb ∩ extDomain3 S P H := by rwa [← hU_amb_sdiff]
        exact this.2
      have hy_W : y ∈ extDomain3 S P H := hφ_eq ▸ hφ_maps t q hq_W
      exact disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 y hyH hy_W
    -- Chain rule and covariant Hessian pullback at `z = p`, `I_ext t p`
    let V_z' : Set Vec3 := V_z ∩ (I_ext t) ⁻¹' V_q'
    have hVz'_open : IsOpen V_z' := hVz_open.inter (hVq'_open.preimage hIt_cd.continuous)
    have hp_Vz' : p ∈ V_z' := ⟨hp_Vz, hγ_Vq'⟩
    have hev_comp : (fun w => F_t (I_ext t w)) =ᶠ[𝓝 p] f₃ := by
      filter_upwards [hVz_open.mem_nhds hp_Vz] with w hw
      dsimp [F_t]; rw [hleft_inv w hw]
    have hFt_d : DifferentiableAt ℝ F_t (I_ext t p) :=
      ((hFt_cd.contDiffAt (hVq'_open.mem_nhds hγ_Vq')).of_le (by simp)).differentiableAt one_ne_zero
    have hIt_dp : ∀ k : Fin 3, DifferentiableAt ℝ (fun w => I_ext t w k) p := fun k =>
      ((((coordCLM3 k).contDiff.comp hIt_cd).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt).differentiableAt one_ne_zero
    have hp_Ft_mul : ∀ b : Fin 3,
        pderiv3 b f₃ p =
          ∑ j : Fin 3, jacMatrix3 (I_ext t) p j b * pderiv3 j F_t (I_ext t p) := by
      intro b
      rw [← pderiv3_eq_of_eventuallyEq hev_comp b]
      exact pderiv3_comp_vec3 hFt_d hIt_dp b
    have hFt_grad_ne : ∃ j : Fin 3, pderiv3 j F_t (I_ext t p) ≠ 0 := by
      by_contra hall_zero; push Not at hall_zero
      obtain ⟨b, hb_ne⟩ := hgrad_ne
      apply hb_ne
      rw [hp_Ft_mul b]
      simp [hall_zero]
    refine ⟨V_q', F_t, hVq'_open, hγ_Vq', inter_subset_right, hFt_cd, hFt_p, hFt_H,
      hFt_grad_ne, fun w hw_ne hw_tan hw_null => ?_⟩
    let J_p := jacMatrix3 (I_ext t) p
    let u : Vec3 := J_p⁻¹.mulVec w
    have hJp_u : J_p.mulVec u = w := by
      dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J_p hJ_p_unit, Matrix.one_mulVec]
    have hu_ne : u ≠ 0 := by
      intro hu0; apply hw_ne; rw [← hJp_u, hu0, Matrix.mulVec_zero]
    have hu_tan : dirDeriv3 f₃ p u = 0 := by
      have h1 : dirDeriv3 f₃ p u = dirDeriv3 F_t (I_ext t p) (J_p.mulVec u) := by
        unfold dirDeriv3
        simp_rw [hp_Ft_mul]
        simp only [J_p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [h1, hJp_u]; exact hw_tan
    have hu_null : quadForm3 (h p) u = 0 := by
      rw [← hpb_at_p]
      have h1 : quadForm3 (pullbackMetric3 h (I_ext t) p) u =
          quadForm3 (h (I_ext t p)) (J_p.mulVec u) := by
        unfold quadForm3 bilinForm3 pullbackMetric3
        simp only [J_p, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]; ring
      rw [h1, hJp_u]; exact hw_null
    have hhess_pull := covHessian3_pullbackMetric3_eq
      (U_z := V_z') (U_q := S.openErgoregion3)
      hVz'_open S.isOpen_openErgoregion3
      (fun z hz => hz.2.2)
      (fun i j => (hh_cd_Ω i j).mono fun z hz => S.Q_sub_Ω₃ hz.1)
      hh_symm_erg hh_det_erg
      (fun k => (hIt_Uz0_cd k).mono fun z hz => hVz_sub_Uz0 hz.1)
      hp_Vz' hJ_p_unit
      ((hFt_cd.contDiffAt (hVq'_open.mem_nhds hγ_Vq')).of_le (by simp))
      u u
    change covHessian3 (pullbackMetric3 h (I_ext t)) (fun z => F_t (I_ext t z)) p u u =
      covHessian3 h F_t (I_ext t p) (J_p.mulVec u) (J_p.mulVec u) at hhess_pull
    rw [hJp_u] at hhess_pull
    have hhess_eq_f₃ :
        covHessian3 (pullbackMetric3 h (I_ext t)) (fun z => F_t (I_ext t z)) p u u =
          covHessian3 h f₃ p u u := by
      have hp1_ev : ∀ d : Fin 3,
          pderiv3 d (fun z => F_t (I_ext t z)) =ᶠ[𝓝 p] pderiv3 d f₃ := by
        intro d
        filter_upwards [eventually_eventually_nhds.mpr hev_comp] with z
          (hz : (fun w => F_t (I_ext t w)) =ᶠ[𝓝 z] f₃)
        exact pderiv3_eq_of_eventuallyEq hz d
      have hp1_p : ∀ d : Fin 3,
          pderiv3 d (fun z => F_t (I_ext t z)) p = pderiv3 d f₃ p :=
        fun d => (hp1_ev d).self_of_nhds
      have hp2_p : ∀ a b : Fin 3,
          pderiv3 a (pderiv3 b (fun z => F_t (I_ext t z))) p = pderiv3 a (pderiv3 b f₃) p :=
        fun a b => pderiv3_eq_of_eventuallyEq (hp1_ev b) a
      unfold covHessian3
      simp_rw [hp2_p, hp1_p, hchr_pb_p]
    rw [← hhess_pull, hhess_eq_f₃]
    exact hf₃_hess u hu_ne hu_tan hu_null
  exact ⟨I_ext, r_p, q_seq, hr_p_pos, hBp_Vf, hI_ext_cd, hI_ext_per, hI0_p, hIt_p_fr, hIt_supp,
    hq_seq_tendsto, hq_seq_props, hI_eq_φ⟩

/-- Step 1B of Radu Proposition 4.9 (`arXiv:2609.23872v3`, pages 44–45):
combining `exists_periodic_boundary_isometry_family4`, Lemma 4.7
(`no_strict_T_null_convex_support_of_isLineCone4`), `local_killing_extension_of_strict_T_null_convex`,
`maximal_ext_boundary_jet_limit`, and `compact_slice_periodic_killing_extension` extends `(Z, Φ)`
to an admissible `2π`-periodic Killing flow `(Z_ext, Φ_ext)` across a connected `Φ_ext`-invariant
tube `W_tube ⊆ O ⊆ S.openErgoregion3` containing the entire periodic boundary orbit `K_γ` of `p`,
such that the projected spatial flow `Ψ₃ θ` preserves `H` on `W_tube`. -/
private lemma maximal_ext_periodic_orbit_tube4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    {V_f : Set Vec3} {f₃ : Vec3 → ℝ}
    (hVf_open : IsOpen V_f) (hp_Vf : p ∈ V_f) (hVf_erg : V_f ⊆ S.openErgoregion3)
    (hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ V_f) (hf₃_p : f₃ p = 0)
    (hf₃_H : ∀ q ∈ V_f ∩ H, 0 ≤ f₃ q)
    (hgrad_ne : ∃ i : Fin 3, pderiv3 i f₃ p ≠ 0)
    (hf₃_hess : ∀ u : Vec3, u ≠ 0 → dirDeriv3 f₃ p u = 0 →
      quadForm3 (quotientMetric3 S p) u = 0 →
      covHessian3 (quotientMetric3 S) f₃ p u u < 0) :
    ∃ (O W_tube : Set Vec3) (Z_ext : VecField4) (Φ_ext : ℝ → Vec4 → Vec4),
      let Ψ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ_ext θ (spacetimePoint4 0 q))
      let K_γ : Set Vec3 := (fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi)
      IsOpen O ∧ O ⊆ S.openErgoregion3 ∧ O \ H = O ∩ extDomain3 S P H ∧
      IsOpen W_tube ∧ IsConnected W_tube ∧ W_tube ⊆ O ∧
      p ∈ K_γ ∧ IsCompact K_γ ∧ K_γ ⊆ W_tube ∧ K_γ ⊆ frontier H ∩ O ∧
      IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext ∧
      (∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube, Φ_ext θ x ∈ stationaryCylinder4 W_tube) ∧
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H),
        Z_ext x = Z x ∧ ∀ θ : ℝ, Φ_ext θ x = Φ θ x) ∧
      (∀ θ : ℝ, ∀ q ∈ W_tube, Ψ₃ θ q ∈ H ↔ q ∈ H) := by
  have hadm := hfam.toAdmissible
  have hpflow := hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hW_open : IsOpen (extDomain3 S P H) := hadm.W_open
  have hW_sub_Ω : extDomain3 S P H ⊆ S.Ω₃ := hadm.W_sub_Q.trans S.Q_sub_Ω₃
  have hgΩ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Ω₃) :=
    S.vacuum.toIsSmoothLorentzianMetric4
  let φ : ℝ → Vec3 → Vec3 := fun t q => spatialProj4 (Φ t (spacetimePoint4 0 q))
  let Z₃ : VecField3 := fun q => spatialProj4 (Z (spacetimePoint4 0 q))
  obtain ⟨hZ_stat, _, _⟩ := maximal_ext_stationary_Z hfam
  obtain ⟨I_ext, r_p, q_seq, hr_p_pos, _, hI_ext_cd, hI_ext_per, hI0_p, hIt_p_fr, hIt_supp,
    hq_seq_tendsto, hq_seq_props, hI_eq_φ⟩ :=
    exists_periodic_boundary_isometry_family4 hε₀ hfam hp hVf_open hp_Vf hVf_erg
      hf₃_cd hf₃_p hf₃_H hgrad_ne hf₃_hess
  let γ : ℝ → Vec3 := fun t => I_ext t p
  have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ :=
    hI_ext_cd.comp (contDiff_id.prodMk contDiff_const)
  have hγ_per : ∀ t : ℝ, γ (t + 2 * Real.pi) = γ t := fun t => hI_ext_per t p
  have hγ_zsmul : ∀ (k : ℤ) (t : ℝ), γ (t + (k : ℝ) * (2 * Real.pi)) = γ t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ m ih =>
        intro t
        have hrw : t + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (t + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hrw, hγ_per, ih t]
    | pred m ih =>
        intro t
        have hrw : t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            t + (-(m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        have h1 := hγ_per (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
        rw [hrw] at h1
        rw [← h1]; simpa using ih t
  let K_γ : Set Vec3 := γ '' Icc 0 (2 * Real.pi)
  have hγ_in_Kγ : ∀ t : ℝ, γ t ∈ K_γ := by
    intro t
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    let k : ℤ := Int.floor (t / (2 * Real.pi))
    let t₀ : ℝ := t - (k : ℝ) * (2 * Real.pi)
    have ht₀_Icc : t₀ ∈ Icc 0 (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · dsimp [t₀, k]
        have := (le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi)))
        linarith
      · dsimp [t₀, k]
        have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
        linarith
    refine ⟨t₀, ht₀_Icc, ?_⟩
    have hsum : t₀ + (k : ℝ) * (2 * Real.pi) = t := by dsimp [t₀]; ring
    rw [← hsum, hγ_zsmul k t₀]
  have hp_Kγ : p ∈ K_γ := by rw [← hI0_p]; exact hγ_in_Kγ 0
  have hKγ_cpt : IsCompact K_γ := isCompact_Icc.image hγ_cd.continuous
  have hKγ_conn : IsConnected K_γ :=
    (isConnected_Icc Real.two_pi_pos.le).image γ hγ_cd.continuous.continuousOn
  have hKγ_sub : K_γ ⊆ frontier H ∩ S.openErgoregion3 := by
    rintro _ ⟨t, _, rfl⟩; exact hIt_p_fr t
  have hKγ_clW : K_γ ⊆ closure (extDomain3 S P H) := by
    rintro _ ⟨t, _, rfl⟩
    have hIt_cont : Continuous (I_ext t) :=
      (hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)).continuous
    have ht_seq : Tendsto (fun n => φ t (q_seq n)) atTop (𝓝 (γ t)) :=
      (hIt_cont.continuousAt.tendsto.comp hq_seq_tendsto).congr'
        (Filter.Eventually.of_forall fun n =>
          hI_eq_φ t (q_seq n) (hq_seq_props n).1 (hq_seq_props n).2.1)
    exact mem_closure_of_tendsto ht_seq (Filter.Eventually.of_forall fun n =>
      hpflow.flow_maps t _
        ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hq_seq_props n).2.2))
  -- Apply `maximal_ext_boundary_jet_limit` to `K_γ`
  obtain ⟨O, _, _, J_lim, hO_open, hKγ_O, hO_erg, hO_sdiff, _, _, _, _, _, _, hO_jet⟩ :=
    maximal_ext_boundary_jet_limit hε₀ hfam hKγ_cpt hKγ_sub
  -- Verify `h_loc` for `compact_slice_periodic_killing_extension`
  have h_loc : ∀ q ∈ K_γ, ∃ (W_q : Set Vec3) (Z_q : VecField4),
      IsOpen W_q ∧ q ∈ W_q ∧ W_q ⊆ S.Ω₃ ∧
      IsKillingField4 Z_q S.g (stationaryCylinder4 W_q) ∧
      (∀ y ∈ W_q, ∀ t : ℝ, Z_q (spacetimePoint4 t y) = Z_q (spacetimePoint4 0 y)) ∧
      (∀ x ∈ stationaryCylinder4 (W_q ∩ extDomain3 S P H), Z_q x = Z x) := by
    rintro q ⟨t_q, _, rfl⟩
    have hq_fr_erg : γ t_q ∈ frontier H ∩ S.openErgoregion3 := hIt_p_fr t_q
    have hq_O : γ t_q ∈ O := hKγ_O (hγ_in_Kγ t_q)
    have hq_supp : HasStrictTNullConvexSupportAt4 S H (γ t_q) := hIt_supp t_q
    have hnot_line : ¬ IsLineCone3 (extNormalCone3 H (γ t_q)) := fun hline =>
      no_strict_T_null_convex_support_of_isLineCone4 hε₀ hfam hq_fr_erg hline hq_supp
    obtain ⟨V_q0, f_q, hVq0_open, hq_Vq0, _, hfq_cd, hfq_0, hfq_H, hfq_grad, hfq_hess⟩ := hq_supp
    let V_q1 : Set Vec3 := V_q0 ∩ O
    have hVq1_open : IsOpen V_q1 := hVq0_open.inter hO_open
    have hq_Vq1 : γ t_q ∈ V_q1 := ⟨hq_Vq0, hq_O⟩
    have hVq1_Ω : V_q1 ⊆ S.Ω₃ := fun _ hy => S.Q_sub_Ω₃ (hO_erg hy.2).1
    let W_neg_q : Set Vec3 := V_q1 ∩ extDomain3 S P H
    have hWneg_q_open : IsOpen W_neg_q := hVq1_open.inter hW_open
    let f4_q : Vec4 → ℝ := fun x => f_q (spatialProj4 x) - 0
    have hf4_cd : ContDiffOn ℝ (⊤ : ℕ∞) f4_q (stationaryCylinder4 V_q1) :=
      ((hfq_cd.mono inter_subset_left).comp contDiff_spatialProj4.contDiffOn
        (fun _ hx => hx)).sub contDiffOn_const
    have hf4_stat : ∀ x ∈ stationaryCylinder4 V_q1,
        dirDeriv4 f4_q x (stationaryVec4 x) = 0 := by
      intro x hx
      have hfd : DifferentiableAt ℝ (fun z => f_q z - 0) (spatialProj4 x) :=
        ((((hfq_cd.mono inter_subset_left).sub contDiffOn_const).contDiffAt
          (hVq1_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
      unfold dirDeriv4 stationaryVec4
      simp only [basisVec4_apply, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_mul, zero_mul, add_zero]
      exact pderiv4_comp_spatialProj4 hfd 0
    have hsp_pt : spatialProj4 (spacetimePoint4 0 (γ t_q)) = γ t_q := by
      ext i; rfl
    have hf4_conv : IsStrictlyTNullConvexAt4 S.g stationaryVec4 f4_q
        (spacetimePoint4 0 (γ t_q)) := by
      refine isStrictlyTNullConvexAt4_comp_spatialProj4 S 0
        (by rw [hsp_pt]; exact hq_fr_erg.2)
        (by rw [hsp_pt]; exact (hfq_cd.contDiffAt (hVq0_open.mem_nhds hq_Vq0)).of_le (by simp))
        (by rw [hsp_pt]; exact hfq_grad)
        (by rw [hsp_pt]; exact hfq_hess)
    have hsub_neg_q : ∀ y ∈ V_q1,
        f4_q (spacetimePoint4 0 y) < f4_q (spacetimePoint4 0 (γ t_q)) → y ∈ W_neg_q := by
      intro y hy hlt
      have hsp_y : spatialProj4 (spacetimePoint4 0 y) = y := by ext i; rfl
      dsimp [f4_q] at hlt
      rw [hsp_y, hsp_pt, hfq_0, sub_zero, sub_zero] at hlt
      have hy_notH : y ∉ H := fun hyH => not_le_of_gt hlt (hfq_H y ⟨hy.1, hyH⟩)
      have hy_sdiff : y ∈ O \ H := ⟨hy.2, hy_notH⟩
      rw [hO_sdiff] at hy_sdiff
      exact ⟨hy, hy_sdiff.2⟩
    have hcyl_sub : stationaryCylinder4 W_neg_q ⊆ stationaryCylinder4 (extDomain3 S P H) :=
      fun _ hx => hx.2
    have hZ_kill_neg : IsKillingField4 Z S.g (stationaryCylinder4 W_neg_q) :=
      ⟨fun μ => (hpflow.killing.smooth μ).mono hcyl_sub,
       fun x hx a b => hpflow.killing.killing x (hcyl_sub hx) a b⟩
    obtain ⟨W_q_ext, Z_q, hWq_ext_open, hq_Wq_ext, hWq_ext_sub, hZq_kill, hZq_time, _, hZq_ag⟩ :=
      local_killing_extension_of_strict_T_null_convex
        S.isOpen_Ω₃ hVq1_open hWneg_q_open hVq1_Ω inter_subset_left
        S.vacuum S.stationary_killing hq_Vq1 hf4_cd hf4_stat hf4_conv hsub_neg_q
        hZ_kill_neg (fun x hx => hpflow.commutes_stationary x (hcyl_sub hx))
    -- Identify `killingJetSlice3 S Z_q (γ t_q) = J_lim (γ t_q)` along a ray in `{f_q < 0}`
    let g_q : Vec3 := fun i => pderiv3 i f_q (γ t_q)
    have hgq_ne : g_q ≠ 0 := by
      obtain ⟨i, hi⟩ := hfq_grad
      intro h0; exact hi (congr_fun h0 i)
    have hfq_d : DifferentiableAt ℝ f_q (γ t_q) :=
      ((hfq_cd.contDiffAt (hVq0_open.mem_nhds hq_Vq0)).of_le (by simp)).differentiableAt one_ne_zero
    have hray_hd : HasDerivAt (fun τ : ℝ => f_q (γ t_q - τ • g_q)) (-euclidSqFin 3 g_q) 0 := by
      have hγq_hd : ∀ i : Fin 3, HasDerivAt (fun τ : ℝ => (γ t_q - τ • g_q) i) (-g_q i) 0 :=
        fun i => by
          have h0 := ((hasDerivAt_id' (0 : ℝ)).mul_const (g_q i)).const_sub (γ t_q i)
          simpa [Pi.sub_apply, Pi.smul_apply] using h0
      have h0_pt : γ t_q - (0 : ℝ) • g_q = γ t_q := by ext i; simp
      have hfd0 : DifferentiableAt ℝ f_q (γ t_q - (0 : ℝ) • g_q) := by rwa [h0_pt]
      refine (hasDerivAt_comp_vec3 hfd0 hγq_hd).congr_deriv ?_
      rw [h0_pt]; unfold dirDeriv3 euclidSqFin
      simp only [g_q, Fin.sum_univ_three]; ring
    have hgq_sq_pos : 0 < euclidSqFin 3 g_q := by
      by_contra hle; push Not at hle
      exact hgq_ne ((euclidNorm3_eq_zero_iff g_q).mp (by
        rw [euclidNorm3_eq_sqrt, le_antisymm hle (euclidSqFin_nonneg 3 g_q), Real.sqrt_zero]))
    have hev_neg : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        γ t_q - τ • g_q ∈ W_q_ext ∧ f_q (γ t_q - τ • g_q) < 0 := by
      have hcont_ray : Continuous (fun τ : ℝ => γ t_q - τ • g_q) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have h_in_W : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), γ t_q - τ • g_q ∈ W_q_ext :=
        (hcont_ray.continuousAt (x := 0)).preimage_mem_nhds (by
          have h0_pt : γ t_q - (0 : ℝ) • g_q = γ t_q := by ext i; simp
          rw [h0_pt]; exact hWq_ext_open.mem_nhds hq_Wq_ext)
      have hsl_tendsto := hray_hd.tendsto_slope_zero_right
      have hsl_neg : ∀ᶠ τ : ℝ in 𝓝[>] 0,
          τ⁻¹ • (f_q (γ t_q - (0 + τ) • g_q) - f_q (γ t_q - (0 : ℝ) • g_q)) < 0 :=
        hsl_tendsto.eventually (isOpen_Iio.mem_nhds (neg_neg_of_pos hgq_sq_pos))
      filter_upwards [nhdsWithin_le_nhds h_in_W, hsl_neg, self_mem_nhdsWithin] with τ hW hsl hτ_pos
      refine ⟨hW, ?_⟩
      have h0_pt : γ t_q - (0 : ℝ) • g_q = γ t_q := by ext i; simp
      rw [zero_add, h0_pt, hfq_0, sub_zero, smul_eq_mul] at hsl
      have hmul := mul_lt_mul_of_pos_left hsl hτ_pos
      rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hτ_pos), one_mul] at hmul
    have hWq_Ω : W_q_ext ⊆ S.Ω₃ := hWq_ext_sub.trans hVq1_Ω
    have hgWq : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 W_q_ext) :=
      { open_domain := isOpen_stationaryCylinder4 hWq_ext_open
        smooth := fun a b => (hgΩ.smooth a b).mono fun _ hx => hWq_Ω hx
        lorentzian := fun z hz => hgΩ.lorentzian z (hWq_Ω hz) }
    have hJet_Zq_cd := contDiffOn_killingJet4 hgWq hZq_kill
    have hJet_Zq_ca : ContinuousAt (killingJetSlice3 S Z_q) (γ t_q) := by
      have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) :=
        contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)
      have hmaps_Wq : MapsTo (spacetimePoint4 0) W_q_ext (stationaryCylinder4 W_q_ext) :=
        fun y hy => (mem_stationaryCylinder4_spacetimePoint4 _ 0 y).mpr hy
      have h1 : ContinuousAt (fun y => (killingJetSlice3 S Z_q y).1) (γ t_q) :=
        continuousAt_pi.mpr fun b =>
          ((hJet_Zq_cd.1 b).comp hpt0_cd.contDiffOn hmaps_Wq).continuousOn.continuousAt
            (hWq_ext_open.mem_nhds hq_Wq_ext)
      have h2 : ContinuousAt (fun y => (killingJetSlice3 S Z_q y).2) (γ t_q) :=
        continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b =>
          ((hJet_Zq_cd.2 a b).comp hpt0_cd.contDiffOn hmaps_Wq).continuousOn.continuousAt
            (hWq_ext_open.mem_nhds hq_Wq_ext)
      exact h1.prodMk h2
    have hray_tendsto_nhds : Tendsto (fun τ : ℝ => γ t_q - τ • g_q) (𝓝[>] 0) (𝓝 (γ t_q)) := by
      have hc : Continuous (fun τ : ℝ => γ t_q - τ • g_q) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have hca : ContinuousAt (fun τ : ℝ => γ t_q - τ • g_q) 0 := hc.continuousAt
      have h0 : γ t_q - (0 : ℝ) • g_q = γ t_q := by ext i; simp
      have ht0 : Tendsto (fun τ : ℝ => γ t_q - τ • g_q) (𝓝 0) (𝓝 (γ t_q)) := by
        simpa only [h0] using hca.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    have hray_tendsto_OH : Tendsto (fun τ : ℝ => γ t_q - τ • g_q) (𝓝[>] 0) (𝓝[O \ H] (γ t_q)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hray_tendsto_nhds, ?_⟩
      filter_upwards [hev_neg] with τ ⟨hW, hneg⟩
      have hVq1 : γ t_q - τ • g_q ∈ V_q1 := hWq_ext_sub hW
      exact ⟨hVq1.2, fun hH => not_le_of_gt hneg (hfq_H _ ⟨hVq1.1, hH⟩)⟩
    have hjet_props := hO_jet (γ t_q) ⟨hq_fr_erg.1, hq_O⟩ hnot_line
    have ht_lim1 : Tendsto (fun τ : ℝ => killingJetSlice3 S Z_q (γ t_q - τ • g_q))
        (𝓝[>] 0) (𝓝 (killingJetSlice3 S Z_q (γ t_q))) :=
      hJet_Zq_ca.tendsto.comp hray_tendsto_nhds
    have ht_lim2 : Tendsto (fun τ : ℝ => killingJetSlice3 S Z_q (γ t_q - τ • g_q))
        (𝓝[>] 0) (𝓝 (J_lim (γ t_q))) := by
      refine (hjet_props.1.comp hray_tendsto_OH).congr' ?_
      filter_upwards [hev_neg] with τ ⟨hW, hneg⟩
      dsimp only [Function.comp_def]
      have hU_nb : IsOpen {y ∈ W_q_ext | f_q y < 0} :=
        ((hfq_cd.mono (hWq_ext_sub.trans inter_subset_left)).continuousOn).isOpen_inter_preimage
          hWq_ext_open isOpen_Iio
      have hev_Z : ∀ x ∈ stationaryCylinder4 {y ∈ W_q_ext | f_q y < 0}, Z_q x = Z x := by
        intro x hx
        refine hZq_ag x hx.1 ?_
        dsimp [f4_q]
        rw [hsp_pt, hfq_0, sub_zero, sub_zero]
        exact hx.2
      let x₀ := spacetimePoint4 0 (γ t_q - τ • g_q)
      have hpt_mem : x₀ ∈ stationaryCylinder4 {y ∈ W_q_ext | f_q y < 0} :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr ⟨hW, hneg⟩
      have hev_Z4 : Z =ᶠ[𝓝 x₀] Z_q := by
        filter_upwards [(isOpen_stationaryCylinder4 hU_nb).mem_nhds hpt_mem] with x hx
        exact (hev_Z x hx).symm
      have hev_cov : ∀ δ : Fin 4,
          (fun y => covectorLower4 S.g Z y δ) =ᶠ[𝓝 x₀]
            (fun y => covectorLower4 S.g Z_q y δ) := fun δ => by
        filter_upwards [hev_Z4] with y hy
        unfold covectorLower4; rw [hy]
      refine Prod.ext (funext fun δ => (hev_cov δ).self_of_nhds)
        (funext fun a => funext fun δ => ?_)
      change covDerivCovec4 S.g Z x₀ a δ = covDerivCovec4 S.g Z_q x₀ a δ
      unfold covDerivCovec4
      rw [pderiv4_eq_of_eventuallyEq (hev_cov δ) a]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      have hcov_σ : covectorLower4 S.g Z x₀ σ = covectorLower4 S.g Z_q x₀ σ :=
        (hev_cov σ).self_of_nhds
      rw [hcov_σ]
    have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hJ_eq_lim : killingJetSlice3 S Z_q (γ t_q) = J_lim (γ t_q) :=
      tendsto_nhds_unique ht_lim1 ht_lim2
    obtain ⟨r_eq, hr_eq_pos, hr_eq_sub, hag_ball⟩ :=
      hjet_props.2.2.2.2 W_q_ext Z_q hWq_ext_open hq_Wq_ext hWq_Ω hZq_kill hZq_time hJ_eq_lim
    exact ⟨euclidBall3 (γ t_q) r_eq, Z_q, isOpen_euclidBall3 _ _,
      mem_euclidBall3_self _ hr_eq_pos, hr_eq_sub.trans hWq_Ω,
      ⟨fun μ => (hZq_kill.smooth μ).mono fun _ hx => hr_eq_sub hx,
       fun x hx a b => hZq_kill.killing x (hr_eq_sub hx) a b⟩,
      fun y hy t => hZq_time y (hr_eq_sub hy) t,
      hag_ball⟩
  -- Verify `h_inv` for `compact_slice_periodic_killing_extension`
  have h_inv : ∀ (V : Set Vec3) (Z_loc : VecField4),
      IsOpen V → V ⊆ O → K_γ ⊆ V →
      IsKillingField4 Z_loc S.g (stationaryCylinder4 V) →
      (∀ q ∈ V, ∀ t : ℝ, Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q)) →
      (∀ x ∈ stationaryCylinder4 (V ∩ extDomain3 S P H), Z_loc x = Z x) →
      ∀ (η : ℝ → Vec3) (T : ℝ), 0 ≤ T →
        η 0 ∈ K_γ →
        (∀ s ∈ Icc 0 T, η s ∈ V) →
        (∀ s ∈ Icc 0 T, ∀ i : Fin 3,
          HasDerivAt (fun u => η u i) (spatialProj4 (Z_loc (spacetimePoint4 0 (η s))) i) s) →
        ∀ s ∈ Icc 0 T, η s ∈ K_γ := by
    intro V Z_loc hV_open _ hKγ_V hZloc_kill _ hZloc_ag η T hT hη0_Kγ hη_V hη_ode
    let Z₃_loc : VecField3 := fun q => spatialProj4 (Z_loc (spacetimePoint4 0 q))
    have hZ₃_loc_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z₃_loc V := by
      refine contDiffOn_pi.mpr fun i => ?_
      have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) :=
        contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)
      exact (hZloc_kill.smooth i.succ).comp hpt0_cd.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 V 0 q).mpr hq
    -- Show `γ' t = Z₃_loc (γ t)` for all `t : ℝ` by passing `q_seq n → p`
    have hγ_ode : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => γ τ i) (Z₃_loc (γ t) i) t := by
      intro t i
      let F_i : ℝ × Vec3 → ℝ := fun x => I_ext x.1 x.2 i
      have hFi_cd : ContDiff ℝ (⊤ : ℕ∞) F_i :=
        ((coordCLM3 i).contDiff).comp hI_ext_cd
      let dI_i : ℝ × Vec3 → ℝ := fun x => fderiv ℝ F_i x (1, 0)
      have hdI_cont : Continuous dI_i := by
        let ev10 : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
        exact ev10.continuous.comp (hFi_cd.continuous_fderiv (by simp))
      have hdI_hd : ∀ (τ : ℝ) (q : Vec3), HasDerivAt (fun s => I_ext s q i) (dI_i (τ, q)) τ := by
        intro τ q
        have hfd : DifferentiableAt ℝ F_i (τ, q) :=
          ((hFi_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt).differentiableAt
            one_ne_zero
        have hcurve : HasDerivAt (fun s : ℝ => (s, q)) ((1 : ℝ), (0 : Vec3)) τ :=
          (hasDerivAt_id τ).prodMk (hasDerivAt_const τ q)
        exact hfd.hasFDerivAt.comp_hasDerivAt τ hcurve
      have hγt_V : γ t ∈ V := hKγ_V (hγ_in_Kγ t)
      have hIt_cont : Continuous (I_ext t) :=
        (hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)).continuous
      have ht_Iqn : Tendsto (fun n => I_ext t (q_seq n)) atTop (𝓝 (γ t)) :=
        hIt_cont.continuousAt.tendsto.comp hq_seq_tendsto
      have hev_in_V : ∀ᶠ n : ℕ in atTop, I_ext t (q_seq n) ∈ V :=
        ht_Iqn.eventually (hV_open.mem_nhds hγt_V)
      have ht_lhs : Tendsto (fun n => dI_i (t, q_seq n)) atTop (𝓝 (dI_i (t, p))) :=
        hdI_cont.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hq_seq_tendsto)
      have ht_rhs : Tendsto (fun n => dI_i (t, q_seq n)) atTop (𝓝 (Z₃_loc (γ t) i)) := by
        have hZloc_ca : ContinuousAt (fun q => Z₃_loc q i) (γ t) :=
          ((contDiffOn_pi.mp hZ₃_loc_cd i).continuousOn).continuousAt (hV_open.mem_nhds hγt_V)
        refine (hZloc_ca.tendsto.comp ht_Iqn).congr' ?_
        filter_upwards [hev_in_V] with n hnV
        dsimp only [Function.comp_def]
        obtain ⟨hBp, hfneg, hWn⟩ := hq_seq_props n
        have hfn_eq : (fun s => I_ext s (q_seq n) i) = fun s => φ s (q_seq n) i := by
          ext s; rw [hI_eq_φ s (q_seq n) hBp hfneg]
        have hd1 := hdI_hd t (q_seq n)
        rw [hfn_eq] at hd1
        have hx0_n : spacetimePoint4 0 (q_seq n) ∈ stationaryCylinder4 (extDomain3 S P H) :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hWn
        have hd2 := hpflow.hasDerivAt_flow (isOpen_stationaryCylinder4 hW_open) hx0_n t i.succ
        let y_n := Φ t (spacetimePoint4 0 (q_seq n))
        have hyn_eta : y_n = spacetimePoint4 (y_n 0) (φ t (q_seq n)) := by
          ext μ; fin_cases μ <;> rfl
        have hZ_yn : Z y_n i.succ = Z₃_loc (I_ext t (q_seq n)) i := by
          change Z y_n i.succ = Z_loc (spacetimePoint4 0 (I_ext t (q_seq n))) i.succ
          have hI_eq_n : I_ext t (q_seq n) = φ t (q_seq n) := hI_eq_φ t (q_seq n) hBp hfneg
          rw [hyn_eta, hZ_stat (φ t (q_seq n)) (hpflow.flow_maps t _ hx0_n) (y_n 0), hI_eq_n]
          exact (congr_fun (hZloc_ag (spacetimePoint4 0 (φ t (q_seq n)))
            ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
              ⟨hI_eq_n ▸ hnV, hpflow.flow_maps t _ hx0_n⟩))
            i.succ).symm
        rw [hZ_yn] at hd2
        exact hd2.unique hd1
      have hd_eq : dI_i (t, p) = Z₃_loc (γ t) i := tendsto_nhds_unique ht_lhs ht_rhs
      rw [← hd_eq]
      exact hdI_hd t p
    obtain ⟨t₀, _, ht₀_eq⟩ := hη0_Kγ
    have huniq := ode_unique_on_Icc (U := V) (F := Z₃_loc) hV_open
      (hZ₃_loc_cd.of_le (by simp))
      (t₀ := 0) ⟨le_rfl, hT⟩
      hη_V
      (fun s _ => hKγ_V (hγ_in_Kγ (t₀ + s)))
      hη_ode
      (fun s _ i => by
        have hc := (hγ_ode (t₀ + s) i).comp s ((hasDerivAt_id s).const_add t₀)
        simpa [Function.comp_def, mul_one] using hc)
      (by rw [add_zero]; exact ht₀_eq.symm)
    intro s hs
    rw [huniq s hs]
    exact hγ_in_Kγ (t₀ + s)
  -- Apply `compact_slice_periodic_killing_extension`
  obtain ⟨W_tube, Z_ext, Φ_ext, hWtube_open, hKγ_Wtube, hWtube_O, hflow_ext,
    hΦext_Wtube, hag_W, hconn_union, hconn_tube⟩ :=
    compact_slice_periodic_killing_extension
      S.isOpen_Ω₃ hW_open hW_sub_Ω hO_open (hO_erg.trans fun _ hq => S.Q_sub_Ω₃ hq.1)
      hKγ_cpt hKγ_O hKγ_clW hgΩ hfam.periodic_flow h_loc h_inv
  let Ψ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ_ext θ (spacetimePoint4 0 q))
  have hadm_ext : IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext :=
    { W_open := hW_open.union hWtube_open
      W_connected := hconn_union hadm.W_connected
      W_sub_Q := union_subset hadm.W_sub_Q (hWtube_O.trans fun _ hq => (hO_erg hq).1)
      C_plus_sub_W := hadm.C_plus_sub_W.trans subset_union_left
      periodic_flow := hflow_ext
      agrees_on_C_plus := fun x hx =>
        (hag_W x (hadm.C_plus_sub_W hx)).1.trans (hadm.agrees_on_C_plus x hx) }
  obtain ⟨hΨ₃_cd, hΨ₃_zero, _, hΨ₃_add, _, _, _⟩ :=
    spatial_flow_pullbackMetric3_and_jac_bound S hadm_ext.W_open
      (hadm_ext.W_sub_Q.trans S.Q_sub_Ω₃) hflow_ext.toIsPeriodicKillingFlow4
  change (∀ q ∈ extDomain3 S P H ∪ W_tube, Ψ₃ 0 q = q) at hΨ₃_zero
  change (∀ t₁ t₂ : ℝ, ∀ q ∈ extDomain3 S P H ∪ W_tube, Ψ₃ (t₁ + t₂) q = Ψ₃ t₁ (Ψ₃ t₂ q)) at hΨ₃_add
  -- Identify `Ψ₃ θ p = γ θ` for all `θ : ℝ`
  have hΨ₃_p_eq_γ : ∀ θ : ℝ, Ψ₃ θ p = γ θ := by
    intro θ
    have hZext_time : ∀ q ∈ W_tube, ∀ t : ℝ,
        Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q) := by
      intro q hq t
      have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
      have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ t q).mpr (Or.inr hq)
      have hsf : stationaryFlow4 t (spacetimePoint4 0 q) = spacetimePoint4 t q := by
        ext μ; fin_cases μ
        · simp [stationaryFlow4, spacetimePoint4]
        · rfl
        · rfl
        · rfl
      ext μ
      rw [← hflow_ext.flow_generator _ hxt μ, ← hflow_ext.flow_generator _ hx0 μ, ← hsf]
      have hfn : (fun s => Φ_ext s (stationaryFlow4 t (spacetimePoint4 0 q)) μ) =
          fun s => stationaryFlow4 t (Φ_ext s (spacetimePoint4 0 q)) μ := by
        ext s; rw [hflow_ext.flow_stationary s t _ hx0]
      rw [hfn]
      fin_cases μ
      · change deriv (fun s => Φ_ext s (spacetimePoint4 0 q) 0 + t) 0 = _
        exact deriv_add_const t
      · rfl
      · rfl
      · rfl
    have hΨ₃_Wtube : ∀ s : ℝ, ∀ q ∈ W_tube, Ψ₃ s q ∈ W_tube :=
      fun s q hq => hΦext_Wtube s (spacetimePoint4 0 q)
        ((mem_stationaryCylinder4_spacetimePoint4 W_tube 0 q).mpr hq)
    have hΨ₃_p_cont : Continuous (fun s : ℝ => Ψ₃ s p) := by
      refine continuous_pi fun i => ?_
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Ψ₃ s p i) := by
        rw [contDiff_iff_contDiffAt]; intro s
        exact ((hΨ₃_cd i).contDiffAt
          ((isOpen_univ.prod hadm_ext.W_open).mem_nhds ⟨trivial, Or.inr (hKγ_Wtube hp_Kγ)⟩)).comp s
          (contDiffAt_id.prodMk contDiffAt_const)
      exact hcd.continuous
    -- On `[0, 2π]`, `s ↦ Ψ₃ s p` and `γ` both solve `y' = Z₃_ext y` in `W_tube` from `p`
    have h2pi_nn : 0 ≤ 2 * Real.pi := Real.two_pi_pos.le
    have hΨ₃_ode : ∀ s : ℝ, ∀ i : Fin 3,
        HasDerivAt (fun τ => Ψ₃ τ p i) (spatialProj4 (Z_ext (spacetimePoint4 0 (Ψ₃ s p))) i) s := by
      intro s i
      have hx0 : spacetimePoint4 0 p ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 p).mpr (Or.inr (hKγ_Wtube hp_Kγ))
      have hd := hflow_ext.toIsPeriodicKillingFlow4.hasDerivAt_flow
        (isOpen_stationaryCylinder4 hadm_ext.W_open) hx0 s i.succ
      let y := Φ_ext s (spacetimePoint4 0 p)
      have hy_eta : y = spacetimePoint4 (y 0) (Ψ₃ s p) := by ext μ; fin_cases μ <;> rfl
      have hZ_eq : Z_ext y i.succ = spatialProj4 (Z_ext (spacetimePoint4 0 (Ψ₃ s p))) i := by
        change Z_ext y i.succ = Z_ext (spacetimePoint4 0 (Ψ₃ s p)) i.succ
        rw [hy_eta, hZext_time (Ψ₃ s p) (hΨ₃_Wtube s p (hKγ_Wtube hp_Kγ)) (y 0)]
      rwa [hZ_eq] at hd
    -- Compare via `h_inv` on `V = W_tube`, `Z_loc = Z_ext`: first show `Ψ₃ s p = γ s` on `[0, 2π]`
    let Z₃_ext : VecField3 := fun q => spatialProj4 (Z_ext (spacetimePoint4 0 q))
    have hZ₃_ext_cd : ContDiffOn ℝ 1 Z₃_ext W_tube := by
      refine contDiffOn_pi.mpr fun i => ?_
      have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) :=
        contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)
      exact ((hflow_ext.killing.smooth i.succ).comp hpt0_cd.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)).of_le
        (by simp)
    have hγ_ode_ext : ∀ s : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => γ τ i) (Z₃_ext (γ s) i) s := by
      intro s i
      let F_i : ℝ × Vec3 → ℝ := fun x => I_ext x.1 x.2 i
      have hFi_cd : ContDiff ℝ (⊤ : ℕ∞) F_i := ((coordCLM3 i).contDiff).comp hI_ext_cd
      let dI_i : ℝ × Vec3 → ℝ := fun x => fderiv ℝ F_i x (1, 0)
      have hdI_cont : Continuous dI_i := by
        let ev10 : ((ℝ × Vec3) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
        exact ev10.continuous.comp (hFi_cd.continuous_fderiv (by simp))
      have hdI_hd : ∀ (τ : ℝ) (q : Vec3), HasDerivAt (fun r => I_ext r q i) (dI_i (τ, q)) τ := by
        intro τ q
        have hfd : DifferentiableAt ℝ F_i (τ, q) :=
          ((hFi_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffAt).differentiableAt
            one_ne_zero
        have hcurve : HasDerivAt (fun r : ℝ => (r, q)) ((1 : ℝ), (0 : Vec3)) τ :=
          (hasDerivAt_id τ).prodMk (hasDerivAt_const τ q)
        exact hfd.hasFDerivAt.comp_hasDerivAt τ hcurve
      have hγs_Wtube : γ s ∈ W_tube := hKγ_Wtube (hγ_in_Kγ s)
      have hIs_cont : Continuous (I_ext s) :=
        (hI_ext_cd.comp (contDiff_const.prodMk contDiff_id)).continuous
      have ht_Iqn : Tendsto (fun n => I_ext s (q_seq n)) atTop (𝓝 (γ s)) :=
        hIs_cont.continuousAt.tendsto.comp hq_seq_tendsto
      have ht_lhs : Tendsto (fun n => dI_i (s, q_seq n)) atTop (𝓝 (dI_i (s, p))) :=
        hdI_cont.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hq_seq_tendsto)
      have ht_rhs : Tendsto (fun n => dI_i (s, q_seq n)) atTop (𝓝 (Z₃_ext (γ s) i)) := by
        have hZca : ContinuousAt (fun q => Z₃_ext q i) (γ s) :=
          ((contDiffOn_pi.mp hZ₃_ext_cd i).continuousOn).continuousAt (hWtube_open.mem_nhds hγs_Wtube)
        refine (hZca.tendsto.comp ht_Iqn).congr' (Filter.Eventually.of_forall fun n => ?_)
        dsimp only [Function.comp_def]
        obtain ⟨hBp, hfneg, hWn⟩ := hq_seq_props n
        have hfn_eq : (fun r => I_ext r (q_seq n) i) = fun r => φ r (q_seq n) i := by
          ext r; rw [hI_eq_φ r (q_seq n) hBp hfneg]
        have hd1 := hdI_hd s (q_seq n)
        rw [hfn_eq] at hd1
        have hx0_n : spacetimePoint4 0 (q_seq n) ∈ stationaryCylinder4 (extDomain3 S P H) :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr hWn
        have hd2 := hpflow.hasDerivAt_flow (isOpen_stationaryCylinder4 hW_open) hx0_n s i.succ
        let y_n := Φ s (spacetimePoint4 0 (q_seq n))
        have hyn_eta : y_n = spacetimePoint4 (y_n 0) (φ s (q_seq n)) := by
          ext μ; fin_cases μ <;> rfl
        have hZ_yn : Z y_n i.succ = Z₃_ext (I_ext s (q_seq n)) i := by
          change Z y_n i.succ = Z_ext (spacetimePoint4 0 (I_ext s (q_seq n))) i.succ
          have hI_eq_n : I_ext s (q_seq n) = φ s (q_seq n) := hI_eq_φ s (q_seq n) hBp hfneg
          rw [hyn_eta, hZ_stat (φ s (q_seq n)) (hpflow.flow_maps s _ hx0_n) (y_n 0), hI_eq_n]
          exact (congr_fun (hag_W (spacetimePoint4 0 (φ s (q_seq n)))
            ((mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
              (hpflow.flow_maps s _ hx0_n))).1
            i.succ).symm
        rw [hZ_yn] at hd2
        exact hd2.unique hd1
      have hd_eq : dI_i (s, p) = Z₃_ext (γ s) i := tendsto_nhds_unique ht_lhs ht_rhs
      rw [← hd_eq]; exact hdI_hd s p
    have heq_Icc : ∀ s ∈ Icc 0 (2 * Real.pi), Ψ₃ s p = γ s :=
      ode_unique_on_Icc (U := W_tube) (F := Z₃_ext) hWtube_open hZ₃_ext_cd
        (t₀ := 0) ⟨le_rfl, h2pi_nn⟩
        (fun s _ => hΨ₃_Wtube s p (hKγ_Wtube hp_Kγ))
        (fun s _ => hKγ_Wtube (hγ_in_Kγ s))
        (fun s _ i => hΨ₃_ode s i)
        (fun s _ i => hγ_ode_ext s i)
        (by rw [hΨ₃_zero p (Or.inr (hKγ_Wtube hp_Kγ))]; exact hI0_p.symm)
    have hΨ₃_per : ∀ t : ℝ, Ψ₃ (t + 2 * Real.pi) p = Ψ₃ t p := by
      intro t
      rw [add_comm t (2 * Real.pi), hΨ₃_add (2 * Real.pi) t p (Or.inr (hKγ_Wtube hp_Kγ))]
      have hx : spacetimePoint4 0 (Ψ₃ t p) ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr
          (Or.inr (hΨ₃_Wtube t p (hKγ_Wtube hp_Kγ)))
      ext i
      change Φ_ext (2 * Real.pi) (spacetimePoint4 0 (Ψ₃ t p)) i.succ = (Ψ₃ t p) i
      rw [hflow_ext.flow_period _ hx]; simp [spacetimePoint4]
    have hΨ₃_zsmul : ∀ (k : ℤ) (t : ℝ), Ψ₃ (t + (k : ℝ) * (2 * Real.pi)) p = Ψ₃ t p := by
      intro k
      induction k using Int.induction_on with
      | zero => intro t; simp
      | succ m ih =>
          intro t
          have hrw : t + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              (t + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [hrw, hΨ₃_per, ih t]
      | pred m ih =>
          intro t
          have hrw : t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
              t + (-(m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
          have h1 := hΨ₃_per (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
          rw [hrw] at h1
          rw [← h1]; simpa using ih t
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let t₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have ht₀_Icc : t₀ ∈ Icc 0 (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · dsimp [t₀, k]
        have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
        linarith
      · dsimp [t₀, k]
        have := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
        linarith
    have hsum : t₀ + (k : ℝ) * (2 * Real.pi) = θ := by dsimp [t₀]; ring
    rw [← hsum, hΨ₃_zsmul k t₀, hγ_zsmul k t₀, heq_Icc t₀ ht₀_Icc]
  have hKγ_eq : ((fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi)) = K_γ := by
    have hfn : (fun θ => Ψ₃ θ p) = γ := funext hΨ₃_p_eq_γ
    rw [hfn]
  -- `Ψ₃ θ` preserves `H` on `W_tube`
  have hΨ₃_pres_H : ∀ θ : ℝ, ∀ q ∈ W_tube, Ψ₃ θ q ∈ H ↔ q ∈ H := by
    have hnotH_imp : ∀ θ : ℝ, ∀ q ∈ W_tube, q ∉ H → Ψ₃ θ q ∉ H := by
      intro θ q hqW hnotH
      have hq_O_sdiff : q ∈ O \ H := ⟨hWtube_O hqW, hnotH⟩
      rw [hO_sdiff] at hq_O_sdiff
      have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr hq_O_sdiff.2
      have hΦ_eq : Φ_ext θ (spacetimePoint4 0 q) = Φ θ (spacetimePoint4 0 q) :=
        (hag_W _ hx0).2 θ
      have hΨ_in_W : Ψ₃ θ q ∈ extDomain3 S P H := by
        dsimp [Ψ₃]; rw [hΦ_eq]
        exact hpflow.flow_maps θ _ hx0
      exact fun hH => disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 _ hH hΨ_in_W
    intro θ q hqW
    have hΨ_Wtube : Ψ₃ θ q ∈ W_tube :=
      hΦext_Wtube θ (spacetimePoint4 0 q)
        ((mem_stationaryCylinder4_spacetimePoint4 W_tube 0 q).mpr hqW)
    constructor
    · intro hH
      by_contra hnot
      exact hnotH_imp θ q hqW hnot hH
    · intro hH
      by_contra hnot
      have hback := hnotH_imp (-θ) (Ψ₃ θ q) hΨ_Wtube hnot
      rw [← hΨ₃_add (-θ) θ q (Or.inr hqW), neg_add_cancel, hΨ₃_zero q (Or.inr hqW)] at hback
      exact hback hH
  refine ⟨O, W_tube, Z_ext, Φ_ext, hO_open, hO_erg, hO_sdiff, hWtube_open,
    hconn_tube hKγ_conn, hWtube_O, ?_, ?_, ?_, ?_,
    hadm_ext, hΦext_Wtube, hag_W, hΨ₃_pres_H⟩
  · change p ∈ (fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi); rw [hKγ_eq]; exact hp_Kγ
  · change IsCompact ((fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi)); rw [hKγ_eq]; exact hKγ_cpt
  · change ((fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi)) ⊆ W_tube; rw [hKγ_eq]; exact hKγ_Wtube
  · change ((fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi)) ⊆ frontier H ∩ O
    rw [hKγ_eq]; exact fun q hq => ⟨(hKγ_sub hq).1, hKγ_O hq⟩

/-! ### 3. Relative excision Zorn contradiction, aligned transverse frame, and null-convexity openness -/

/-- Relative excision contradiction criterion for Zorn-maximal triples `(H, Z, Φ)`:
given `(O, W_tube, Z_ext, Φ_ext)` from `maximal_ext_periodic_orbit_tube4`, if an open set
`V ⊆ W_tube` and a closed set `F_cl` (`C = V ∩ F_cl`) satisfy `p ∈ V \ C`, `Ψ₃`-invariance of
`V \ C`, preconnectedness of `extDomain3 S P H ∪ (V \ C)`, short `T`-orthogonal null geodesic
convexity of `C` inside `V`, and `closure (H ∩ (V \ C)) ⊆ V`, then `H' = H \ (V \ C) ⊊ H` lies in
`ℱ`, contradicting Zorn maximality `hmax`. -/
private lemma maximal_ext_excision_contradiction4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    (hmax : ∀ {H' : Set Vec3} {Z' : VecField4} {Φ' : ℝ → Vec4 → Vec4},
      IsMaximalFamilyExt4 S P ε₀ H' Z' Φ' →
      H' ⊆ H →
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H), Z' x = Z x) →
      H' = H)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    {O W_tube : Set Vec3} {Z_ext : VecField4} {Φ_ext : ℝ → Vec4 → Vec4}
    (hO_erg : O ⊆ S.openErgoregion3)
    (hO_sdiff : O \ H = O ∩ extDomain3 S P H)
    (hWtube_O : W_tube ⊆ O)
    (hadm_ext : IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext)
    (hag_W : ∀ x ∈ stationaryCylinder4 (extDomain3 S P H),
      Z_ext x = Z x ∧ ∀ θ : ℝ, Φ_ext θ x = Φ θ x)
    {V F_cl : Set Vec3}
    (hV_open : IsOpen V) (hV_sub : V ⊆ W_tube) (hF_closed : IsClosed F_cl)
    (hp_exc : p ∈ V \ (V ∩ F_cl))
    (h_inv_exc : ∀ θ : ℝ, ∀ q ∈ V \ (V ∩ F_cl),
      spatialProj4 (Φ_ext θ (spacetimePoint4 0 q)) ∈ V \ (V ∩ F_cl))
    (h_preconn : IsPreconnected (extDomain3 S P H ∪ (V \ (V ∩ F_cl))))
    (hC_conv : ∀ {a₀ b₀ : ℝ} {γ v : ℝ → Vec4},
      IsEuclidUnitTOrthNullGeodOn4 S a₀ b₀ γ v →
      b₀ - a₀ < ε₀ →
      (∀ s ∈ Icc a₀ b₀, spatialProj4 (γ s) ∈ V) →
      spatialProj4 (γ a₀) ∈ V ∩ F_cl →
      spatialProj4 (γ b₀) ∈ V ∩ F_cl →
      ∀ s ∈ Icc a₀ b₀, spatialProj4 (γ s) ∈ V ∩ F_cl)
    (h_cl_sub_V : closure (H ∩ (V \ (V ∩ F_cl))) ⊆ V) :
    False := by
  let C : Set Vec3 := V ∩ F_cl
  let U_exc : Set Vec3 := V \ C
  have hUexc_eq : U_exc = V ∩ F_clᶜ := by
    dsimp [U_exc, C]; ext q; simp
  have hUexc_open : IsOpen U_exc := by
    rw [hUexc_eq]; exact hV_open.inter hF_closed.isOpen_compl
  have hUexc_Wtube : U_exc ⊆ W_tube := Set.sdiff_subset.trans hV_sub
  have hUexc_O : U_exc ⊆ O := hUexc_Wtube.trans hWtube_O
  have hUexc_erg : U_exc ⊆ S.openErgoregion3 := hUexc_O.trans hO_erg
  let H' : Set Vec3 := H \ U_exc
  have hH'_cpt : IsCompact H' := hfam.H_compact.inter_right hUexc_open.isClosed_compl
  have hH'_sub_H0 : H' ⊆ collarH0 S P := Set.sdiff_subset.trans hfam.H_sub_H0
  have hH'_ergosurf : collarH0 S P ∩ S.ergosurface3 ⊆ H' := by
    intro q hq
    refine ⟨hfam.ergosurface_H0_sub_H hq, fun hq_exc => ?_⟩
    have hpos : 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) := (hUexc_erg hq_exc).2
    have hzero : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) = 0 := hq.2.2
    linarith
  have hH'_conv : IsShortTNullGeodConvex3 S ε₀ H' :=
    isShortTNullGeodConvex3_sdiff_relClosed S hfam.H_short_null_convex hV_open hF_closed rfl
      hC_conv h_cl_sub_V
  have hdom_eq : extDomain3 S P H' = extDomain3 S P H ∪ U_exc := by
    ext q
    constructor
    · rintro (hCp | ⟨⟨hqD, hnotH'⟩, hq_erg⟩)
      · exact Or.inl (Or.inl hCp)
      · by_cases hq_exc : q ∈ U_exc
        · exact Or.inr hq_exc
        · have hnotH : q ∉ H := fun hqH => hnotH' ⟨hqH, hq_exc⟩
          exact Or.inl (Or.inr ⟨⟨hqD, hnotH⟩, hq_erg⟩)
    · rintro (hW | hq_exc)
      · exact extDomain3_mono Set.sdiff_subset hW
      · by_cases hqH : q ∈ H
        · exact Or.inr ⟨⟨collarH0_subset_collarD0 S P (hfam.H_sub_H0 hqH),
            fun h' => h'.2 hq_exc⟩, hUexc_erg hq_exc⟩
        · have hq_sdiff : q ∈ O \ H := ⟨hUexc_O hq_exc, hqH⟩
          rw [hO_sdiff] at hq_sdiff
          exact extDomain3_mono Set.sdiff_subset hq_sdiff.2
  have hW'_conn : IsConnected (extDomain3 S P H') := by
    rw [hdom_eq]
    exact ⟨hfam.W_H_connected.nonempty.mono subset_union_left, h_preconn⟩
  have hcyl_sub : stationaryCylinder4 (extDomain3 S P H') ⊆
      stationaryCylinder4 (extDomain3 S P H ∪ W_tube) := by
    intro x hx
    change spatialProj4 x ∈ extDomain3 S P H ∪ W_tube
    have hx' : spatialProj4 x ∈ extDomain3 S P H' := hx
    rw [hdom_eq] at hx'
    exact hx'.elim Or.inl (fun h => Or.inr (hUexc_Wtube h))
  have hprod_sub : (Set.univ ×ˢ stationaryCylinder4 (extDomain3 S P H') : Set (ℝ × Vec4)) ⊆
      Set.univ ×ˢ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
    fun _ hx => ⟨trivial, hcyl_sub hx.2⟩
  have hflow_maps' : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 (extDomain3 S P H'),
      Φ_ext θ x ∈ stationaryCylinder4 (extDomain3 S P H') := by
    intro θ x hx
    change spatialProj4 (Φ_ext θ x) ∈ extDomain3 S P H'
    have hx' : spatialProj4 x ∈ extDomain3 S P H' := hx
    rw [hdom_eq] at hx' ⊢
    rcases hx' with hxW | hx_exc
    · rw [(hag_W x hxW).2 θ]
      exact Or.inl (hfam.periodic_flow.flow_maps θ x hxW)
    · have hx_eq : x = stationaryFlow4 (x 0) (spacetimePoint4 0 (spatialProj4 x)) := by
        ext μ; fin_cases μ
        · simp [stationaryFlow4, spacetimePoint4]
        · rfl
        · rfl
        · rfl
      have h0_mem : spacetimePoint4 0 (spatialProj4 x) ∈
          stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
        (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (Or.inr (hUexc_Wtube hx_exc))
      have hsp_eq : spatialProj4 (Φ_ext θ x) =
          spatialProj4 (Φ_ext θ (spacetimePoint4 0 (spatialProj4 x))) := by
        conv_lhs => rw [hx_eq]
        rw [hadm_ext.periodic_flow.flow_stationary θ (x 0) _ h0_mem]
        ext i; rfl
      rw [hsp_eq]
      exact Or.inr (h_inv_exc θ (spatialProj4 x) hx_exc)
  have hflow' : IsEffectivePeriodicKillingFlow4 Z_ext Φ_ext S.g
      (stationaryCylinder4 (extDomain3 S P H')) :=
    { killing :=
        { smooth := fun μ => (hadm_ext.periodic_flow.killing.smooth μ).mono hcyl_sub
          killing := fun x hx a b => hadm_ext.periodic_flow.killing.killing x (hcyl_sub hx) a b }
      commutes_stationary := fun x hx =>
        hadm_ext.periodic_flow.commutes_stationary x (hcyl_sub hx)
      flow_smooth := fun μ => (hadm_ext.periodic_flow.flow_smooth μ).mono hprod_sub
      flow_maps := hflow_maps'
      flow_zero := fun x hx => hadm_ext.periodic_flow.flow_zero x (hcyl_sub hx)
      flow_add := fun θ₁ θ₂ x hx => hadm_ext.periodic_flow.flow_add θ₁ θ₂ x (hcyl_sub hx)
      flow_stationary := fun θ s x hx =>
        hadm_ext.periodic_flow.flow_stationary θ s x (hcyl_sub hx)
      flow_generator := fun x hx μ => hadm_ext.periodic_flow.flow_generator x (hcyl_sub hx) μ
      flow_period := fun x hx => hadm_ext.periodic_flow.flow_period x (hcyl_sub hx)
      effective_period := fun θ h0 h2pi => by
        obtain ⟨x, hxW, hne⟩ := hfam.periodic_flow.effective_period θ h0 h2pi
        have hxW' : x ∈ stationaryCylinder4 (extDomain3 S P H') :=
          extDomain3_mono Set.sdiff_subset hxW
        exact ⟨x, hxW', by rw [(hag_W x hxW).2 θ]; exact hne⟩ }
  have hfam' : IsMaximalFamilyExt4 S P ε₀ H' Z_ext Φ_ext :=
    { H_compact := hH'_cpt
      H_sub_H0 := hH'_sub_H0
      ergosurface_H0_sub_H := hH'_ergosurf
      H_short_null_convex := hH'_conv
      W_H_connected := hW'_conn
      periodic_flow := hflow'
      agrees_on_C_plus := fun x hx => hadm_ext.agrees_on_C_plus x hx }
  have hH'_eq : H' = H := hmax hfam' Set.sdiff_subset (fun x hx => (hag_W x hx).1)
  have hp_H : p ∈ H := hfam.H_compact.isClosed.frontier_subset hp.1
  have hp_not_H' : p ∉ H' := fun h' => h'.2 hp_exc
  rw [hH'_eq] at hp_not_H'
  exact hp_not_H' hp_H

/-- At `p ∈ W_tube ⊆ S.openErgoregion3`, `Z₃_ext p` is strictly `h(p)`-timelike, `t ↦ f₃(Ψ₃ t p)`
has vanishing first derivative and nonnegative second derivative at `t = 0`, and `(Z₃_ext p)^⊥_{h(p)}`
admits an `h(p)`-orthonormal basis `E : Fin 2 → Vec3` aligned so that `dirDeriv3 f₃ p (E 0) < 0`
and `dirDeriv3 f₃ p (E 1) = 0`. -/
private lemma exists_aligned_orth_frame_at_p
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    {V_f : Set Vec3} {f₃ : Vec3 → ℝ}
    (hVf_open : IsOpen V_f) (hp_Vf : p ∈ V_f)
    (hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ V_f) (hf₃_p : f₃ p = 0)
    (hf₃_H : ∀ q ∈ V_f ∩ H, 0 ≤ f₃ q)
    (hgrad_ne : ∃ i : Fin 3, pderiv3 i f₃ p ≠ 0)
    {O W_tube : Set Vec3} {Z_ext : VecField4} {Φ_ext : ℝ → Vec4 → Vec4}
    (hO_erg : O ⊆ S.openErgoregion3) (hWtube_O : W_tube ⊆ O)
    (hp_Wtube : p ∈ W_tube)
    (hadm_ext : IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext)
    (hΦext_Wtube : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube, Φ_ext θ x ∈ stationaryCylinder4 W_tube)
    (hΨ₃_pres_H : ∀ θ : ℝ, ∀ q ∈ W_tube,
      spatialProj4 (Φ_ext θ (spacetimePoint4 0 q)) ∈ H ↔ q ∈ H) :
    let h := quotientMetric3 S
    let Z₃_ext : VecField3 := fun q => spatialProj4 (Z_ext (spacetimePoint4 0 q))
    let ρ_ext : Vec3 → ℝ := fun q =>
      Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q))
    let Ψ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ_ext θ (spacetimePoint4 0 q))
    0 < ρ_ext p ∧
    quadForm3 (h p) (Z₃_ext p) = -(ρ_ext p) ^ 2 ∧
    (∀ v : Vec3,
      covDerivAlongVec3 h v Z₃_ext p =
        (dirDeriv3 ρ_ext p v / ρ_ext p) • Z₃_ext p -
        (bilinForm3 (h p) v (Z₃_ext p) / ρ_ext p) • gradVec3 h ρ_ext p) ∧
    dirDeriv3 f₃ p (Z₃_ext p) = 0 ∧
    0 ≤ deriv (fun t => deriv (fun r => f₃ (Ψ₃ r p)) t) 0 ∧
    ∃ E : Fin 2 → Vec3,
      (∀ a : Fin 2, bilinForm3 (h p) (Z₃_ext p) (E a) = 0) ∧
      (∀ a b : Fin 2, bilinForm3 (h p) (E a) (E b) = if a = b then 1 else 0) ∧
      dirDeriv3 f₃ p (E 0) < 0 ∧
      dirDeriv3 f₃ p (E 1) = 0 ∧
      IsUnit (Matrix.of fun i (j : Fin 3) =>
        match j with
        | 0 => Z₃_ext p i
        | 1 => E 0 i
        | 2 => E 1 i).det := by
  intro h Z₃_ext ρ_ext Ψ₃
  obtain ⟨_, hρ_props, hcovZ, _⟩ := admissible_ext_quotient_covDeriv3 S P hadm_ext
  have hp_Wp : p ∈ (extDomain3 S P H ∪ W_tube) ∩ S.openErgoregion3 :=
    ⟨Or.inr hp_Wtube, hO_erg (hWtube_O hp_Wtube)⟩
  have hρ_pos : 0 < ρ_ext p := (hρ_props p hp_Wp).1
  have hZ_norm : quadForm3 (h p) (Z₃_ext p) = -(ρ_ext p) ^ 2 := (hρ_props p hp_Wp).2.1
  have hcov_p : ∀ v : Vec3,
      covDerivAlongVec3 h v Z₃_ext p =
        (dirDeriv3 ρ_ext p v / ρ_ext p) • Z₃_ext p -
        (bilinForm3 (h p) v (Z₃_ext p) / ρ_ext p) • gradVec3 h ρ_ext p :=
    hcovZ p hp_Wp
  -- First and second derivatives of `t ↦ f₃ (Ψ₃ t p)` at `t = 0`
  have hp_H : p ∈ H := hfam.H_compact.isClosed.frontier_subset hp.1
  obtain ⟨hΨ₃_cd, hΨ₃_zero, _, _, _, _, _⟩ :=
    spatial_flow_pullbackMetric3_and_jac_bound S hadm_ext.W_open
      (hadm_ext.W_sub_Q.trans S.Q_sub_Ω₃) hadm_ext.periodic_flow.toIsPeriodicKillingFlow4
  change (∀ q ∈ extDomain3 S P H ∪ W_tube, Ψ₃ 0 q = q) at hΨ₃_zero
  have hZext_time : ∀ q ∈ W_tube, ∀ t : ℝ,
      Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q) := by
    intro q hq t
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
    have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ t q).mpr (Or.inr hq)
    have hsf : stationaryFlow4 t (spacetimePoint4 0 q) = spacetimePoint4 t q := by
      ext μ; fin_cases μ
      · simp [stationaryFlow4, spacetimePoint4]
      · rfl
      · rfl
      · rfl
    ext μ
    rw [← hadm_ext.periodic_flow.flow_generator _ hxt μ,
        ← hadm_ext.periodic_flow.flow_generator _ hx0 μ, ← hsf]
    have hfn : (fun s => Φ_ext s (stationaryFlow4 t (spacetimePoint4 0 q)) μ) =
        fun s => stationaryFlow4 t (Φ_ext s (spacetimePoint4 0 q)) μ := by
      ext s; rw [hadm_ext.periodic_flow.flow_stationary s t _ hx0]
    rw [hfn]
    fin_cases μ
    · change deriv (fun s => Φ_ext s (spacetimePoint4 0 q) 0 + t) 0 = _
      exact deriv_add_const t
    · rfl
    · rfl
    · rfl
  let ψ_p : ℝ → Vec3 := fun t => Ψ₃ t p
  have hψp_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_p := by
    refine contDiff_pi.mpr fun i => ?_
    rw [contDiff_iff_contDiffAt]; intro s
    exact ((hΨ₃_cd i).contDiffAt
      ((isOpen_univ.prod hadm_ext.W_open).mem_nhds ⟨trivial, Or.inr hp_Wtube⟩)).comp s
      (contDiffAt_id.prodMk contDiffAt_const)
  have hψp_0 : ψ_p 0 = p := hΨ₃_zero p (Or.inr hp_Wtube)
  have hψp_hd : ∀ s : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => ψ_p τ i) (Z₃_ext (ψ_p s) i) s := by
    intro s i
    have hx0 : spacetimePoint4 0 p ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 p).mpr (Or.inr hp_Wtube)
    have hd := hadm_ext.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow
      (isOpen_stationaryCylinder4 hadm_ext.W_open) hx0 s i.succ
    let y := Φ_ext s (spacetimePoint4 0 p)
    have hy_eta : y = spacetimePoint4 (y 0) (ψ_p s) := by ext μ; fin_cases μ <;> rfl
    have hψ_W : ψ_p s ∈ W_tube :=
      hΦext_Wtube s (spacetimePoint4 0 p)
        ((mem_stationaryCylinder4_spacetimePoint4 W_tube 0 p).mpr hp_Wtube)
    have hZ_eq : Z_ext y i.succ = Z₃_ext (ψ_p s) i := by
      change Z_ext y i.succ = Z_ext (spacetimePoint4 0 (ψ_p s)) i.succ
      rw [hy_eta, hZext_time (ψ_p s) hψ_W (y 0)]
    rwa [hZ_eq] at hd
  obtain ⟨δ_t, hδt_pos, hδt_Vf⟩ := Metric.eventually_nhds_iff.mp
    ((hψp_cd.continuous.continuousAt (x := 0)).preimage_mem_nhds
      (by rw [hψp_0]; exact hVf_open.mem_nhds hp_Vf))
  let r_t : ℝ := δ_t / 2
  have hrt_pos : 0 < r_t := half_pos hδt_pos
  have hψ_in_Vf : ∀ t ∈ Ioo (-δ_t) δ_t, ψ_p t ∈ V_f := by
    intro t ht
    apply hδt_Vf
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ht
  let φ_t : ℝ → ℝ := fun t => f₃ (ψ_p t)
  have hφt_cd : ContDiffOn ℝ (⊤ : ℕ∞) φ_t (Ioo (-δ_t) δ_t) :=
    hf₃_cd.comp hψp_cd.contDiffOn hψ_in_Vf
  have hφt_hd1 : ∀ t ∈ Ioo (-δ_t) δ_t, HasDerivAt φ_t (deriv φ_t t) t := by
    intro t ht
    exact (((hφt_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le
      (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have hdφt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv φ_t) (Ioo (-δ_t) δ_t) := by
    intro t ht
    have hca : ContDiffAt ℝ (⊤ : ℕ∞) φ_t t := hφt_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)
    let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
    have hev : deriv φ_t =ᶠ[𝓝 t] fun s => ev1 (fderiv ℝ φ_t s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s _
      rfl
    exact (ev1.contDiff.contDiffAt.comp t
      (hca.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).congr_of_eventuallyEq hev |>.contDiffWithinAt
  have hφt_hd2 : ∀ t ∈ Ioo (-δ_t) δ_t, HasDerivAt (deriv φ_t) (deriv (deriv φ_t) t) t := by
    intro t ht
    exact (((hdφt_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le
      (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have hddφt_cd : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv φ_t)) (Ioo (-δ_t) δ_t) := by
    intro t ht
    have hca : ContDiffAt ℝ (⊤ : ℕ∞) (deriv φ_t) t := hdφt_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)
    let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
    have hev : deriv (deriv φ_t) =ᶠ[𝓝 t] fun s => ev1 (fderiv ℝ (deriv φ_t) s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s _
      rfl
    exact (ev1.contDiff.contDiffAt.comp t
      (hca.fderiv_right (m := (⊤ : ℕ∞)) (by simp))).congr_of_eventuallyEq hev |>.contDiffWithinAt
  have hIcc_sub : Icc (-r_t) r_t ⊆ Ioo (-δ_t) δ_t := fun t ht => by
    dsimp [r_t] at ht; constructor <;> linarith [hδt_pos, ht.1, ht.2]
  have h0_Ioo_rt : (0 : ℝ) ∈ Ioo (-r_t) r_t := ⟨neg_neg_of_pos hrt_pos, hrt_pos⟩
  have h0_Ioo_δt : (0 : ℝ) ∈ Ioo (-δ_t) δ_t := hIcc_sub ⟨neg_nonpos.mpr hrt_pos.le, hrt_pos.le⟩
  have hmin_φt : ∀ t ∈ Icc (-r_t) r_t, φ_t 0 ≤ φ_t t := by
    intro t ht
    dsimp [φ_t]
    rw [hψp_0, hf₃_p]
    have h_in_Vf : ψ_p t ∈ V_f := hψ_in_Vf t (hIcc_sub ht)
    have h_in_H : ψ_p t ∈ H := (hΨ₃_pres_H t p hp_Wtube).mpr hp_H
    exact hf₃_H (ψ_p t) ⟨h_in_Vf, h_in_H⟩
  obtain ⟨hd1_zero, hd2_nn⟩ := deriv2_nonneg_of_interior_min h0_Ioo_rt hmin_φt
    (fun t ht => hφt_hd1 t (hIcc_sub ht))
    (fun t ht => hφt_hd2 t (hIcc_sub ht))
    (hddφt_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0_Ioo_δt))
  have hd1_eq : deriv φ_t 0 = dirDeriv3 f₃ p (Z₃_ext p) := by
    have hfd : DifferentiableAt ℝ f₃ (ψ_p 0) := by
      rw [hψp_0]
      exact ((hf₃_cd.contDiffAt (hVf_open.mem_nhds hp_Vf)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hc := hasDerivAt_comp_vec3 hfd (hψp_hd 0)
    rw [hψp_0] at hc
    exact (hφt_hd1 0 h0_Ioo_δt).unique hc
  have hZf0 : dirDeriv3 f₃ p (Z₃_ext p) = 0 := by linarith [hd1_zero, hd1_eq]
  -- Construct an `h(p)`-orthonormal basis `E_raw` of `(Z₃_ext p)^⊥_{h(p)}`
  have hlor_p : IsLorentzianMatrix3 (h p) := isLorentzianMatrix3_quotientMetric3 S hp.2
  have hhp_sym : ∀ u v : Vec3, bilinForm3 (h p) u v = bilinForm3 (h p) v u := by
    intro u v
    have h1 : ∀ i j : Fin 3, h p j i = h p i j := fun i j => by
      have := congr_fun (congr_fun hlor_p.symm i) j
      simpa [Matrix.transpose_apply] using this
    unfold bilinForm3; simp only [Fin.sum_univ_three, h1]; ring
  have hbilin_dot : ∀ u v : Vec3, bilinForm3 (h p) u v = euclidDot3 ((h p).mulVec u) v := by
    intro u v
    have h1 : ∀ i j : Fin 3, h p i j = h p j i := fun i j => by
      have := congr_fun (congr_fun hlor_p.symm j) i
      simpa [Matrix.transpose_apply] using this
    unfold bilinForm3 euclidDot3 Matrix.mulVec dotProduct
    simp only [Fin.sum_univ_three]; rw [h1 0 1, h1 0 2, h1 1 2]; ring
  let u_timelike : Vec3 := (ρ_ext p)⁻¹ • Z₃_ext p
  have hu_unit : quadForm3 (h p) u_timelike = -1 := by
    dsimp [u_timelike]
    have : quadForm3 (h p) ((ρ_ext p)⁻¹ • Z₃_ext p) = ((ρ_ext p)⁻¹) ^ 2 * quadForm3 (h p) (Z₃_ext p) := by
      unfold quadForm3 bilinForm3
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [this, hZ_norm]
    field_simp [ne_of_gt hρ_pos]
  obtain ⟨c_orth, hc_orth_pos, hcoerc⟩ :=
    quotientMetric3_orth_unit_timelike_coercive_of_compact S isCompact_singleton
      (singleton_subset_iff.mpr hp.2) (euclidNorm3 u_timelike + 1)
  have horth_pos : ∀ w : Vec3, w ≠ 0 → bilinForm3 (h p) (Z₃_ext p) w = 0 →
      0 < quadForm3 (h p) w := by
    intro w hw_ne horth
    have horth_u : bilinForm3 (h p) u_timelike w = 0 := by
      dsimp [u_timelike]
      have : bilinForm3 (h p) ((ρ_ext p)⁻¹ • Z₃_ext p) w =
          (ρ_ext p)⁻¹ * bilinForm3 (h p) (Z₃_ext p) w := by
        unfold bilinForm3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [this, horth, mul_zero]
    have hu_sq : euclidSqFin 3 u_timelike ≤ (euclidNorm3 u_timelike + 1) ^ 2 := by
      rw [← sq_euclidNorm3']
      have hnn : 0 ≤ euclidNorm3 u_timelike := by rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _
      nlinarith
    have hw_sq_pos : 0 < euclidSqFin 3 w := by
      by_contra hle; push Not at hle
      exact hw_ne ((euclidNorm3_eq_zero_iff w).mp (by
        rw [euclidNorm3_eq_sqrt, le_antisymm hle (euclidSqFin_nonneg 3 w), Real.sqrt_zero]))
    exact lt_of_lt_of_le (mul_pos hc_orth_pos hw_sq_pos)
      (hcoerc p rfl u_timelike w hu_unit hu_sq horth_u)
  refine ⟨hρ_pos, hZ_norm, hcov_p, hZf0, hd2_nn, ?_⟩
  -- Generalize `h p`, `Z₃_ext p`, and `ρ_ext p` to opaque variables to prevent metric unfolding
  have hhp_unit : IsUnit (h p).det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor_p.det_neg)
  generalize hM_eq : h p = M_p at hZ_norm hhp_sym hbilin_dot horth_pos hhp_unit ⊢
  generalize hZ_eq : Z₃_ext p = z_p at hZ_norm hZf0 horth_pos ⊢
  generalize hρ_eq : ρ_ext p = r_p at hρ_pos hZ_norm ⊢
  obtain ⟨e₁, he₁_orth0, he₁_norm⟩ :
      ∃ e₁ : Vec3, bilinForm3 M_p z_p e₁ = 0 ∧ quadForm3 M_p e₁ = 1 := by
    let a_vec : Vec3 := M_p.mulVec z_p
    have ha_ne : a_vec ≠ 0 := by
      intro ha0
      have hq0 : quadForm3 M_p z_p = 0 := by
        unfold quadForm3; rw [hbilin_dot, show M_p.mulVec z_p = a_vec from rfl, ha0]
        unfold euclidDot3; simp
      linarith [hZ_norm, sq_pos_of_pos hρ_pos]
    let w₁ : Vec3 :=
      if a_vec 0 ≠ 0 ∨ a_vec 1 ≠ 0 then ![-a_vec 1, a_vec 0, 0] else ![0, -a_vec 2, a_vec 1]
    have hw₁_ne : w₁ ≠ 0 := by
      by_cases h01 : a_vec 0 ≠ 0 ∨ a_vec 1 ≠ 0
      · have hw_eq : w₁ = ![-a_vec 1, a_vec 0, 0] := by simp [w₁, h01]
        intro hw0; rw [hw_eq] at hw0
        have h1 : (-a_vec 1 : ℝ) = 0 := congr_fun hw0 0
        have h2 : a_vec 0 = 0 := congr_fun hw0 1
        exact h01.elim (fun h0 => h0 h2) (fun h1' => h1' (neg_eq_zero.mp h1))
      · have hw_eq : w₁ = ![0, -a_vec 2, a_vec 1] := by simp [w₁, h01]
        push Not at h01
        have ha2 : a_vec 2 ≠ 0 := fun ha20 => ha_ne (by
          ext i; fin_cases i
          · exact h01.1
          · exact h01.2
          · exact ha20)
        intro hw0; rw [hw_eq] at hw0
        exact ha2 (neg_eq_zero.mp (congr_fun hw0 1))
    have hw₁_orth : bilinForm3 M_p z_p w₁ = 0 := by
      rw [hbilin_dot]; change euclidDot3 a_vec w₁ = 0
      by_cases h01 : a_vec 0 ≠ 0 ∨ a_vec 1 ≠ 0
      · have hw_eq : w₁ = ![-a_vec 1, a_vec 0, 0] := by simp [w₁, h01]
        rw [hw_eq]; unfold euclidDot3; simp [Fin.sum_univ_three]; ring
      · have hw_eq : w₁ = ![0, -a_vec 2, a_vec 1] := by simp [w₁, h01]
        rw [hw_eq]; unfold euclidDot3; simp [Fin.sum_univ_three]; ring
    have hw₁_qpos : 0 < quadForm3 M_p w₁ := horth_pos w₁ hw₁_ne hw₁_orth
    let s₁ : ℝ := Real.sqrt (quadForm3 M_p w₁)
    have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hw₁_qpos
    have hs₁_sq : s₁ ^ 2 = quadForm3 M_p w₁ := Real.sq_sqrt hw₁_qpos.le
    refine ⟨s₁⁻¹ • w₁, ?_, ?_⟩
    · have : bilinForm3 M_p z_p (s₁⁻¹ • w₁) = s₁⁻¹ * bilinForm3 M_p z_p w₁ := by
        unfold bilinForm3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [this, hw₁_orth, mul_zero]
    · have : quadForm3 M_p (s₁⁻¹ • w₁) = (s₁⁻¹) ^ 2 * quadForm3 M_p w₁ := by
        unfold quadForm3 bilinForm3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [this, ← hs₁_sq]
      field_simp [ne_of_gt hs₁_pos]
  obtain ⟨e₂, he₂_orth0, he₁₂_orth, he₂_norm⟩ :
      ∃ e₂ : Vec3, bilinForm3 M_p z_p e₂ = 0 ∧ bilinForm3 M_p e₁ e₂ = 0 ∧ quadForm3 M_p e₂ = 1 := by
    let a_vec : Vec3 := M_p.mulVec z_p
    have ha_ne : a_vec ≠ 0 := by
      intro ha0
      have hq0 : quadForm3 M_p z_p = 0 := by
        unfold quadForm3; rw [hbilin_dot, show M_p.mulVec z_p = a_vec from rfl, ha0]
        unfold euclidDot3; simp
      linarith [hZ_norm, sq_pos_of_pos hρ_pos]
    let b_vec : Vec3 := M_p.mulVec e₁
    let w₂ : Vec3 :=
      ![a_vec 1 * b_vec 2 - a_vec 2 * b_vec 1,
        a_vec 2 * b_vec 0 - a_vec 0 * b_vec 2,
        a_vec 0 * b_vec 1 - a_vec 1 * b_vec 0]
    have hw₂_orth0 : bilinForm3 M_p z_p w₂ = 0 := by
      rw [hbilin_dot]; change euclidDot3 a_vec w₂ = 0
      dsimp [w₂]; unfold euclidDot3; simp [Fin.sum_univ_three]; ring
    have hw₂_orth1 : bilinForm3 M_p e₁ w₂ = 0 := by
      rw [hbilin_dot]; change euclidDot3 b_vec w₂ = 0
      dsimp [w₂]; unfold euclidDot3; simp [Fin.sum_univ_three]; ring
    have hw₂_ne : w₂ ≠ 0 := by
      intro hw20
      have hsq_w2 : euclidSqFin 3 w₂ = 0 := by rw [hw20]; unfold euclidSqFin; simp
      have hlag : euclidSqFin 3 a_vec * euclidSqFin 3 b_vec - (euclidDot3 a_vec b_vec) ^ 2 =
          euclidSqFin 3 w₂ := by
        unfold euclidSqFin euclidDot3
        simp only [w₂, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
        ring
      rw [hsq_w2] at hlag
      have ha_sq_pos : 0 < euclidSqFin 3 a_vec := by
        by_contra hle; push Not at hle
        exact ha_ne ((euclidNorm3_eq_zero_iff a_vec).mp (by
          rw [euclidNorm3_eq_sqrt, le_antisymm hle (euclidSqFin_nonneg 3 a_vec), Real.sqrt_zero]))
      let c_ab : ℝ := euclidDot3 a_vec b_vec / euclidSqFin 3 a_vec
      have hba_zero : euclidSqFin 3 (b_vec - c_ab • a_vec) = 0 := by
        rw [euclidSq3_sub, euclidSq3_smul,
          show euclidDot3 b_vec (c_ab • a_vec) = c_ab * euclidDot3 a_vec b_vec from by
            unfold euclidDot3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring]
        dsimp [c_ab]; field_simp [ne_of_gt ha_sq_pos]; nlinarith
      have hba_eq : b_vec - c_ab • a_vec = 0 := (euclidNorm3_eq_zero_iff _).mp (by
        rw [euclidNorm3_eq_sqrt, hba_zero, Real.sqrt_zero])
      have hM_diff : M_p.mulVec (e₁ - c_ab • z_p) = 0 := by
        ext i
        have hi : b_vec i - c_ab * a_vec i = 0 := by
          simpa using congr_fun hba_eq i
        dsimp [b_vec, a_vec, Matrix.mulVec, dotProduct] at hi ⊢
        simp only [Fin.sum_univ_three] at hi ⊢
        linarith
      have he1_eq : e₁ - c_ab • z_p = 0 := by
        have := congr_arg M_p⁻¹.mulVec hM_diff
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hhp_unit, Matrix.one_mulVec,
          Matrix.mulVec_zero] at this
      have he1_prop : e₁ = c_ab • z_p := sub_eq_zero.mp he1_eq
      have hq_e1 : quadForm3 M_p e₁ = c_ab ^ 2 * quadForm3 M_p z_p := by
        rw [he1_prop]; unfold quadForm3 bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [he₁_norm, hZ_norm] at hq_e1
      nlinarith [sq_nonneg c_ab, sq_pos_of_pos hρ_pos]
    have hw₂_qpos : 0 < quadForm3 M_p w₂ := horth_pos w₂ hw₂_ne hw₂_orth0
    let s₂ : ℝ := Real.sqrt (quadForm3 M_p w₂)
    have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hw₂_qpos
    have hs₂_sq : s₂ ^ 2 = quadForm3 M_p w₂ := Real.sq_sqrt hw₂_qpos.le
    refine ⟨s₂⁻¹ • w₂, ?_, ?_, ?_⟩
    · have : bilinForm3 M_p z_p (s₂⁻¹ • w₂) = s₂⁻¹ * bilinForm3 M_p z_p w₂ := by
        unfold bilinForm3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [this, hw₂_orth0, mul_zero]
    · have : bilinForm3 M_p e₁ (s₂⁻¹ • w₂) = s₂⁻¹ * bilinForm3 M_p e₁ w₂ := by
        unfold bilinForm3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [this, hw₂_orth1, mul_zero]
    · have : quadForm3 M_p (s₂⁻¹ • w₂) = (s₂⁻¹) ^ 2 * quadForm3 M_p w₂ := by
        unfold quadForm3 bilinForm3; simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [this, ← hs₂_sq]
      field_simp [ne_of_gt hs₂_pos]
  -- Rotate `(e₁, e₂)` in `z_p^⊥` so `dirDeriv3 f₃ p (E 0) < 0` and `dirDeriv3 f₃ p (E 1) = 0`
  let d₁ : ℝ := dirDeriv3 f₃ p e₁
  let d₂ : ℝ := dirDeriv3 f₃ p e₂
  have hd12_pos : 0 < d₁ ^ 2 + d₂ ^ 2 := by
    by_contra hle; push Not at hle
    have hd1_0 : d₁ = 0 := by nlinarith [sq_nonneg d₁, sq_nonneg d₂]
    have hd2_0 : d₂ = 0 := by nlinarith [sq_nonneg d₁, sq_nonneg d₂]
    have hspan_all : ∀ v : Vec3,
        v = (-(bilinForm3 M_p z_p v / r_p ^ 2)) • z_p +
            (bilinForm3 M_p e₁ v) • e₁ + (bilinForm3 M_p e₂ v) • e₂ := by
      let B_raw : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i (j : Fin 3) =>
        match j with
        | 0 => z_p i
        | 1 => e₁ i
        | 2 => e₂ i
      have hB_ker : ∀ c : Vec3, B_raw.mulVec c = 0 → c = 0 := by
        intro c hc
        have hvec : c 0 • z_p + c 1 • e₁ + c 2 • e₂ = 0 := by
          ext i; have hi := congr_fun hc i
          dsimp [B_raw, Matrix.mulVec, dotProduct] at hi
          simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Pi.zero_apply] at hi ⊢
          linarith
        have hpair : ∀ w : Vec3,
            c 0 * bilinForm3 M_p w z_p +
              c 1 * bilinForm3 M_p w e₁ +
              c 2 * bilinForm3 M_p w e₂ = 0 := by
          intro w
          have h0 : bilinForm3 M_p w (c 0 • z_p + c 1 • e₁ + c 2 • e₂) = 0 := by
            rw [hvec]; unfold bilinForm3; simp
          have hlin : bilinForm3 M_p w (c 0 • z_p + c 1 • e₁ + c 2 • e₂) =
              c 0 * bilinForm3 M_p w z_p +
                c 1 * bilinForm3 M_p w e₁ +
                c 2 * bilinForm3 M_p w e₂ := by
            unfold bilinForm3
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
          linarith
        have hc0 : c 0 = 0 := by
          have h0 := hpair z_p
          change c 0 * quadForm3 M_p z_p + _ + _ = 0 at h0
          rw [hZ_norm, he₁_orth0, he₂_orth0] at h0
          nlinarith [sq_pos_of_pos hρ_pos]
        have hc1 : c 1 = 0 := by
          have h1 := hpair e₁
          rw [hhp_sym e₁ z_p, he₁_orth0, show bilinForm3 M_p e₁ e₁ = quadForm3 M_p e₁ from rfl,
            he₁_norm, he₁₂_orth] at h1
          linarith
        have hc2 : c 2 = 0 := by
          have h2 := hpair e₂
          rw [hhp_sym e₂ z_p, he₂_orth0, hhp_sym e₂ e₁, he₁₂_orth,
            show bilinForm3 M_p e₂ e₂ = quadForm3 M_p e₂ from rfl, he₂_norm] at h2
          linarith
        ext j; fin_cases j <;> assumption
      have hB_inj : Function.Injective B_raw.mulVecLin := fun u v huv =>
        sub_eq_zero.mp (hB_ker (u - v) (by
          change B_raw.mulVecLin (u - v) = 0
          rw [map_sub, huv, sub_self]))
      have hB_unit : IsUnit B_raw.det :=
        (Matrix.isUnit_iff_isUnit_det B_raw).mp
          ((Matrix.mulVec_injective_iff_isUnit (A := B_raw)).mp hB_inj)
      intro v
      let c_v : Vec3 := B_raw⁻¹.mulVec v
      have hv_eq : B_raw.mulVec c_v = v := by
        dsimp [c_v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB_unit, Matrix.one_mulVec]
      have hv_comb : v = c_v 0 • z_p + c_v 1 • e₁ + c_v 2 • e₂ := by
        ext i; have hi := (congr_fun hv_eq i).symm
        dsimp [B_raw, Matrix.mulVec, dotProduct] at hi
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul] at hi ⊢
        linarith
      have hlin : ∀ w : Vec3,
          bilinForm3 M_p w v =
            c_v 0 * bilinForm3 M_p w z_p +
              c_v 1 * bilinForm3 M_p w e₁ +
              c_v 2 * bilinForm3 M_p w e₂ := by
        intro w; conv_lhs => rw [hv_comb]
        unfold bilinForm3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      have hc0 : c_v 0 = -(bilinForm3 M_p z_p v / r_p ^ 2) := by
        have h0 := hlin z_p
        change bilinForm3 M_p z_p v =
          c_v 0 * quadForm3 M_p z_p + _ + _ at h0
        rw [hZ_norm, he₁_orth0, he₂_orth0] at h0
        field_simp [ne_of_gt (sq_pos_of_pos hρ_pos)]
        linarith
      have hc1 : c_v 1 = bilinForm3 M_p e₁ v := by
        have h1 := hlin e₁
        rw [hhp_sym e₁ z_p, he₁_orth0,
          show bilinForm3 M_p e₁ e₁ = quadForm3 M_p e₁ from rfl, he₁_norm, he₁₂_orth] at h1
        linarith
      have hc2 : c_v 2 = bilinForm3 M_p e₂ v := by
        have h2 := hlin e₂
        rw [hhp_sym e₂ z_p, he₂_orth0, hhp_sym e₂ e₁, he₁₂_orth,
          show bilinForm3 M_p e₂ e₂ = quadForm3 M_p e₂ from rfl, he₂_norm] at h2
        linarith
      exact hv_comb.trans (by rw [hc0, hc1, hc2])
    obtain ⟨i₀, hi₀⟩ := hgrad_ne
    have hdd_basis : dirDeriv3 f₃ p (basisVec3 i₀) = pderiv3 i₀ f₃ p := by
      unfold dirDeriv3; simp [basisVec3]
    have hdd_zero : dirDeriv3 f₃ p (basisVec3 i₀) = 0 := by
      conv_lhs => rw [hspan_all (basisVec3 i₀)]
      have hlin_dd : ∀ (a b c : ℝ),
          dirDeriv3 f₃ p (a • z_p + b • e₁ + c • e₂) =
            a * dirDeriv3 f₃ p z_p + b * d₁ + c * d₂ := by
        intro a b c; dsimp [d₁, d₂]; unfold dirDeriv3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hlin_dd, hZf0, hd1_0, hd2_0]; ring
    exact hi₀ (hdd_basis ▸ hdd_zero)
  let r_d : ℝ := Real.sqrt (d₁ ^ 2 + d₂ ^ 2)
  have hrd_pos : 0 < r_d := Real.sqrt_pos.mpr hd12_pos
  have hrd_sq : r_d ^ 2 = d₁ ^ 2 + d₂ ^ 2 := Real.sq_sqrt hd12_pos.le
  obtain ⟨E, hE0, hE1⟩ :
      ∃ E : Fin 2 → Vec3,
        E 0 = (-(d₁ / r_d)) • e₁ + (-(d₂ / r_d)) • e₂ ∧
        E 1 = (-(d₂ / r_d)) • e₁ + (d₁ / r_d) • e₂ :=
    ⟨fun a => match a with
      | 0 => (-(d₁ / r_d)) • e₁ + (-(d₂ / r_d)) • e₂
      | 1 => (-(d₂ / r_d)) • e₁ + (d₁ / r_d) • e₂, rfl, rfl⟩
  have hbilin_comb : ∀ (a₁ a₂ b₁ b₂ : ℝ),
      bilinForm3 M_p (a₁ • e₁ + a₂ • e₂) (b₁ • e₁ + b₂ • e₂) = a₁ * b₁ + a₂ * b₂ := by
    intro a₁ a₂ b₁ b₂
    have h1 : bilinForm3 M_p (a₁ • e₁ + a₂ • e₂) (b₁ • e₁ + b₂ • e₂) =
        a₁ * b₁ * quadForm3 M_p e₁ + a₁ * b₂ * bilinForm3 M_p e₁ e₂ +
        a₂ * b₁ * bilinForm3 M_p e₂ e₁ + a₂ * b₂ * quadForm3 M_p e₂ := by
      unfold quadForm3 bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [h1, he₁_norm, he₂_norm, hhp_sym e₂ e₁, he₁₂_orth]; ring
  have hE_orthZ : ∀ a : Fin 2, bilinForm3 M_p z_p (E a) = 0 := by
    have hlin : ∀ c₁ c₂ : ℝ, bilinForm3 M_p z_p (c₁ • e₁ + c₂ • e₂) =
        c₁ * bilinForm3 M_p z_p e₁ + c₂ * bilinForm3 M_p z_p e₂ := by
      intro c₁ c₂; unfold bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    intro a; fin_cases a
    · change bilinForm3 M_p z_p (E 0) = 0
      rw [hE0, hlin, he₁_orth0, he₂_orth0]; ring
    · change bilinForm3 M_p z_p (E 1) = 0
      rw [hE1, hlin, he₁_orth0, he₂_orth0]; ring
  have hE_gram : ∀ a b : Fin 2, bilinForm3 M_p (E a) (E b) = if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b
    · change bilinForm3 M_p (E 0) (E 0) = 1
      rw [hE0, hbilin_comb]; field_simp [ne_of_gt hrd_pos]; linarith [hrd_sq]
    · change bilinForm3 M_p (E 0) (E 1) = 0
      rw [hE0, hE1, hbilin_comb]; ring
    · change bilinForm3 M_p (E 1) (E 0) = 0
      rw [hE1, hE0, hbilin_comb]; ring
    · change bilinForm3 M_p (E 1) (E 1) = 1
      rw [hE1, hbilin_comb]; field_simp [ne_of_gt hrd_pos]; linarith [hrd_sq]
  have hE0_dd : dirDeriv3 f₃ p (E 0) < 0 := by
    have h1 : dirDeriv3 f₃ p (E 0) = -(d₁ / r_d) * d₁ - (d₂ / r_d) * d₂ := by
      rw [hE0]; dsimp [d₁, d₂]; unfold dirDeriv3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have h2 : -(d₁ / r_d) * d₁ - (d₂ / r_d) * d₂ = -r_d := by
      field_simp [ne_of_gt hrd_pos]; linarith [hrd_sq]
    rw [h1, h2]; linarith
  have hE1_dd : dirDeriv3 f₃ p (E 1) = 0 := by
    have h1 : dirDeriv3 f₃ p (E 1) = -(d₂ / r_d) * d₁ + (d₁ / r_d) * d₂ := by
      rw [hE1]; dsimp [d₁, d₂]; unfold dirDeriv3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [h1]; ring
  let B_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i (j : Fin 3) =>
    match j with
    | 0 => z_p i
    | 1 => E 0 i
    | 2 => E 1 i
  have hB_unit : IsUnit B_mat.det := by
    have hker : ∀ c : Vec3, B_mat.mulVec c = 0 → c = 0 := by
      intro c hc
      have hvec : c 0 • z_p + c 1 • E 0 + c 2 • E 1 = 0 := by
        ext i; have hi := congr_fun hc i
        dsimp [B_mat, Matrix.mulVec, dotProduct] at hi
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith
      have hpair : ∀ w : Vec3,
          c 0 * bilinForm3 M_p w z_p +
            c 1 * bilinForm3 M_p w (E 0) +
            c 2 * bilinForm3 M_p w (E 1) = 0 := by
        intro w
        have h0 : bilinForm3 M_p w (c 0 • z_p + c 1 • E 0 + c 2 • E 1) = 0 := by
          rw [hvec]; unfold bilinForm3; simp
        have hlin : bilinForm3 M_p w (c 0 • z_p + c 1 • E 0 + c 2 • E 1) =
            c 0 * bilinForm3 M_p w z_p +
              c 1 * bilinForm3 M_p w (E 0) +
              c 2 * bilinForm3 M_p w (E 1) := by
          unfold bilinForm3
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        linarith
      have hc0 : c 0 = 0 := by
        have h0 := hpair z_p
        change c 0 * quadForm3 M_p z_p + _ + _ = 0 at h0
        rw [hZ_norm, hE_orthZ 0, hE_orthZ 1] at h0
        nlinarith [sq_pos_of_pos hρ_pos]
      have hc1 : c 1 = 0 := by
        have h1 := hpair (E 0)
        rw [hhp_sym (E 0) z_p, hE_orthZ 0, hE_gram 0 0, hE_gram 0 1] at h1
        simpa using h1
      have hc2 : c 2 = 0 := by
        have h2 := hpair (E 1)
        rw [hhp_sym (E 1) z_p, hE_orthZ 1, hE_gram 1 0, hE_gram 1 1] at h2
        simpa using h2
      ext j; fin_cases j <;> assumption
    have hinj : Function.Injective B_mat.mulVecLin := fun u v huv =>
      sub_eq_zero.mp (hker (u - v) (by
        change B_mat.mulVecLin (u - v) = 0
        rw [map_sub, huv, sub_self]))
    exact (Matrix.isUnit_iff_isUnit_det B_mat).mp
      ((Matrix.mulVec_injective_iff_isUnit (A := B_mat)).mp hinj)
  exact ⟨E, hE_orthZ, hE_gram, hE0_dd, hE1_dd, hB_unit⟩

/-- Pointwise continuity persistence of strict negativity of a quadratic form `H` on the null-tangent
cone `{u ≠ 0 | L(q) · u = 0 ∧ Q(q)(u, u) = 0}` around `p`. Isolating `(L, Q, H)` as abstract
continuous tensor components avoids unfolding Christoffel symbols during elaboration. -/
private lemma exists_ball_quadratic_cone_neg3
    {U : Set Vec3} (hU_open : IsOpen U) {p : Vec3} (hp_U : p ∈ U)
    {L : Vec3 → Fin 3 → ℝ} {Q H_mat : Vec3 → Fin 3 → Fin 3 → ℝ}
    (hL_co : ∀ i : Fin 3, ContinuousOn (fun q => L q i) U)
    (hQ_co : ∀ i j : Fin 3, ContinuousOn (fun q => Q q i j) U)
    (hH_co : ∀ a b : Fin 3, ContinuousOn (fun q => H_mat q a b) U)
    (hgrad_ne : ∃ i : Fin 3, L p i ≠ 0)
    (hhess_neg : ∀ u : Vec3, u ≠ 0 →
      (∑ i : Fin 3, u i * L p i) = 0 →
      (∑ i : Fin 3, ∑ j : Fin 3, u i * Q p i j * u j) = 0 →
      (∑ a : Fin 3, ∑ b : Fin 3, H_mat p a b * u a * u b) < 0) :
    ∃ r_c > 0, euclidBall3 p r_c ⊆ U ∧
      ∀ q ∈ euclidBall3 p r_c,
        (∃ i : Fin 3, L q i ≠ 0) ∧
        (∀ u : Vec3, u ≠ 0 →
          (∑ i : Fin 3, u i * L q i) = 0 →
          (∑ i : Fin 3, ∑ j : Fin 3, u i * Q q i j * u j) = 0 →
          (∑ a : Fin 3, ∑ b : Fin 3, H_mat q a b * u a * u b) < 0) := by
  let evalL : Vec3 → Vec3 → ℝ := fun q u => ∑ i : Fin 3, u i * L q i
  let evalQ : Vec3 → Vec3 → ℝ := fun q u => ∑ i : Fin 3, ∑ j : Fin 3, u i * Q q i j * u j
  let evalH : Vec3 → Vec3 → ℝ := fun q u => ∑ a : Fin 3, ∑ b : Fin 3, H_mat q a b * u a * u b
  have hopen_prod : IsOpen (U ×ˢ (Set.univ : Set Vec3)) := hU_open.prod isOpen_univ
  have hL_p_co : ContinuousOn (fun x : Vec3 × Vec3 => evalL x.1 x.2) (U ×ˢ (Set.univ : Set Vec3)) :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      (((continuous_apply i).comp continuous_snd).continuousOn).mul
        ((hL_co i).comp continuous_fst.continuousOn fun x hx => hx.1)
  have hQ_p_co : ContinuousOn (fun x : Vec3 × Vec3 => evalQ x.1 x.2) (U ×ˢ (Set.univ : Set Vec3)) :=
    continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
        ((((continuous_apply i).comp continuous_snd).continuousOn).mul
          ((hQ_co i j).comp continuous_fst.continuousOn fun x hx => hx.1)).mul
          (((continuous_apply j).comp continuous_snd).continuousOn)
  have hH_p_co : ContinuousOn (fun x : Vec3 × Vec3 => evalH x.1 x.2) (U ×ˢ (Set.univ : Set Vec3)) :=
    continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ =>
        (((hH_co a b).comp continuous_fst.continuousOn fun x hx => hx.1).mul
          (((continuous_apply a).comp continuous_snd).continuousOn)).mul
          (((continuous_apply b).comp continuous_snd).continuousOn)
  have hL_p_ca : ∀ u : Vec3, ContinuousAt (fun x : Vec3 × Vec3 => evalL x.1 x.2) (p, u) :=
    fun u => hL_p_co.continuousAt (hopen_prod.mem_nhds ⟨hp_U, trivial⟩)
  have hQ_p_ca : ∀ u : Vec3, ContinuousAt (fun x : Vec3 × Vec3 => evalQ x.1 x.2) (p, u) :=
    fun u => hQ_p_co.continuousAt (hopen_prod.mem_nhds ⟨hp_U, trivial⟩)
  have hH_p_ca : ∀ u : Vec3, ContinuousAt (fun x : Vec3 × Vec3 => evalH x.1 x.2) (p, u) :=
    fun u => hH_p_co.continuousAt (hopen_prod.mem_nhds ⟨hp_U, trivial⟩)
  let K_u : Set Vec3 := {u : Vec3 | euclidSqFin 3 u = 1}
  have hKu_closed : IsClosed K_u := isClosed_eq continuous_euclidSqFin3 continuous_const
  have hKu_bdd : Bornology.IsBounded K_u := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun u hu => ?_⟩
    have hu' : euclidSqFin 3 u = 1 := hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs]
    have hi : (u i) ^ 2 ≤ 1 ^ 2 := by
      have h1 := Finset.single_le_sum (f := fun j : Fin 3 => (u j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      change (u i) ^ 2 ≤ euclidSqFin 3 u at h1
      linarith
    have := Real.sqrt_le_sqrt hi
    simpa [Real.sqrt_sq_eq_abs] using this
  have hKu_cpt : IsCompact K_u := Metric.isCompact_of_isClosed_isBounded hKu_closed hKu_bdd
  have h0_sq : euclidSqFin 3 (0 : Vec3) = 0 := by unfold euclidSqFin; simp
  have hloc_u : ∀ u : K_u, ∃ (δ_q δ_u : ℝ), 0 < δ_q ∧ 0 < δ_u ∧
      ∀ q ∈ ball p δ_q, ∀ v ∈ ball (u : Vec3) δ_u,
        evalL q v = 0 → evalQ q v = 0 → evalH q v < 0 := by
    intro u
    have hu_ne : (u : Vec3) ≠ 0 := by
      intro h0
      have hsq : euclidSqFin 3 (u : Vec3) = 1 := u.2
      rw [h0, h0_sq] at hsq
      norm_num at hsq
    by_cases hneg_p : evalH p u.1 < 0
    · obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.continuousAt_iff.mp (hH_p_ca u.1) (-(evalH p u.1) / 2)
          (by linarith)
      refine ⟨δ, δ, hδ_pos, hδ_pos, fun q hq v hv _ _ => ?_⟩
      have hd : dist (q, v) (p, u.1) < δ := by
        rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hq) (mem_ball.mp hv)
      have h1 := hδ_sub hd
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    · have hsum_pos : 0 < (evalL p u.1) ^ 2 + (evalQ p u.1) ^ 2 := by
        by_contra hle; push Not at hle
        have hsq1 := sq_nonneg (evalL p u.1)
        have hsq2 := sq_nonneg (evalQ p u.1)
        have hd0 : evalL p u.1 = 0 := by nlinarith
        have hq0 : evalQ p u.1 = 0 := by nlinarith
        exact hneg_p (hhess_neg u.1 hu_ne hd0 hq0)
      have hsum_ca : ContinuousAt
          (fun x : Vec3 × Vec3 => (evalL x.1 x.2) ^ 2 + (evalQ x.1 x.2) ^ 2) (p, u.1) :=
        ((hL_p_ca u.1).pow 2).add ((hQ_p_ca u.1).pow 2)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.continuousAt_iff.mp hsum_ca (((evalL p u.1) ^ 2 + (evalQ p u.1) ^ 2) / 2)
          (half_pos hsum_pos)
      refine ⟨δ, δ, hδ_pos, hδ_pos, fun q hq v hv hdv hqv => ?_⟩
      have hd : dist (q, v) (p, u.1) < δ := by
        rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hq) (mem_ball.mp hv)
      have h1 := hδ_sub hd
      rw [Real.dist_eq] at h1
      have hgt : 0 < (evalL q v) ^ 2 + (evalQ q v) ^ 2 := by linarith [(abs_lt.mp h1).1]
      rw [hdv, hqv] at hgt; norm_num at hgt
  choose δ_q δ_u hδ_q hδ_u hloc_prop using hloc_u
  obtain ⟨S_u, hSu_cov⟩ := hKu_cpt.elim_finite_subcover
    (fun u : K_u => ball (u : Vec3) (δ_u u))
    (fun _ => isOpen_ball)
    (fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self (hδ_u ⟨u, hu⟩)⟩)
  obtain ⟨r_U, hr_U_pos, hr_U_sub⟩ := Metric.isOpen_iff.mp hU_open p hp_U
  obtain ⟨i₀, hi₀_ne⟩ := hgrad_ne
  obtain ⟨r_g, hr_g_pos, hr_g_ne⟩ := Metric.eventually_nhds_iff.mp
    (((hL_co i₀).continuousAt (hU_open.mem_nhds hp_U)).eventually_ne hi₀_ne)
  let r_raw : ℝ := S_u.fold min (min r_U r_g) δ_q
  have hr_raw_pos : 0 < r_raw := by
    dsimp [r_raw]; rw [Finset.lt_fold_min]
    exact ⟨lt_min hr_U_pos hr_g_pos, fun u _ => hδ_q u⟩
  let r_c : ℝ := r_raw / 2
  have hr_c_pos : 0 < r_c := half_pos hr_raw_pos
  have hr_c_lt_raw : r_c < r_raw := half_lt_self hr_raw_pos
  have hraw_le_min : r_raw ≤ min r_U r_g := by
    by_contra hlt; push Not at hlt
    have h1 : min r_U r_g < r_raw := hlt
    dsimp [r_raw] at h1; rw [Finset.lt_fold_min] at h1
    exact lt_irrefl _ h1.1
  have hraw_le_δq : ∀ u ∈ S_u, r_raw ≤ δ_q u := by
    intro u hu; by_contra hlt; push Not at hlt
    have h1 : δ_q u < r_raw := hlt
    dsimp [r_raw] at h1; rw [Finset.lt_fold_min] at h1
    exact lt_irrefl _ (h1.2 u hu)
  have hBc_sub_ball : ∀ q ∈ euclidBall3 p r_c, dist q p < r_raw := by
    intro q hq
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_pi_le_euclidNorm3 (q - p))
      (lt_of_lt_of_le ((mem_euclidBall3_iff_norm hr_c_pos).mp hq) hr_c_lt_raw.le)
  have hBc_U : euclidBall3 p r_c ⊆ U := fun q hq =>
    hr_U_sub (mem_ball.mpr (lt_of_lt_of_le (hBc_sub_ball q hq)
      (hraw_le_min.trans (min_le_left _ _))))
  refine ⟨r_c, hr_c_pos, hBc_U, fun q hq => ⟨?_, ?_⟩⟩
  · exact ⟨i₀, hr_g_ne (lt_of_lt_of_le (hBc_sub_ball q hq)
      (hraw_le_min.trans (min_le_right _ _)))⟩
  · intro u hu_ne hdu hqu
    have hnu_pos : 0 < euclidNorm3 u := by
      by_contra hle; push Not at hle
      exact hu_ne ((euclidNorm3_eq_zero_iff u).mp
        (le_antisymm hle (by rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _)))
    let s : ℝ := (euclidNorm3 u)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr hnu_pos
    let v : Vec3 := s • u
    have hv_Ku : v ∈ K_u := by
      change euclidSqFin 3 (s • u) = 1
      rw [euclidSq3_smul, ← sq_euclidNorm3']
      dsimp [s]; field_simp [ne_of_gt hnu_pos]
    obtain ⟨u_i, hui_mem, hv_ball⟩ := mem_iUnion₂.mp (hSu_cov hv_Ku)
    have hdv : evalL q v = 0 := by
      have : evalL q (s • u) = s * evalL q u := by
        dsimp [evalL]; simp only [Fin.sum_univ_three]; ring
      dsimp [v]; rw [this]
      change s * (∑ i : Fin 3, u i * L q i) = 0
      rw [hdu, mul_zero]
    have hqv : evalQ q v = 0 := by
      have : evalQ q (s • u) = s ^ 2 * evalQ q u := by
        dsimp [evalQ]; simp only [Fin.sum_univ_three]; ring
      dsimp [v]; rw [this]
      change s ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, u i * Q q i j * u j) = 0
      rw [hqu, mul_zero]
    have hneg_v : evalH q v < 0 :=
      hloc_prop u_i q
        (mem_ball.mpr (lt_of_lt_of_le (hBc_sub_ball q hq) (hraw_le_δq u_i hui_mem)))
        v hv_ball hdv hqv
    have hscale : evalH q v = s ^ 2 * evalH q u := by
      dsimp [v, evalH]; simp only [Fin.sum_univ_three]; ring
    rw [hscale] at hneg_v
    exact neg_of_mul_neg_right hneg_v (sq_pos_of_pos hs_pos).le

/-- Openness of strict `quotientMetric3 S`-null convexity of a `C^∞` function `f` around `p`:
if `df(p) ≠ 0` and `covHessian3 h f p u u < 0` on every nonzero `h(p)`-null `u ∈ ker(df(p))`,
the same holds throughout a small Euclidean ball `euclidBall3 p r_c ⊆ U`. -/
private lemma eventually_strict_h_null_convex3
    (S : RotatingDegenerateVacuumExterior4)
    {U : Set Vec3} (hU_open : IsOpen U) (hU_erg : U ⊆ S.openErgoregion3)
    {f : Vec3 → ℝ} (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {p : Vec3} (hp_U : p ∈ U)
    (hgrad_ne : ∃ i : Fin 3, pderiv3 i f p ≠ 0)
    (hhess_neg : ∀ u : Vec3, u ≠ 0 → dirDeriv3 f p u = 0 →
      quadForm3 (quotientMetric3 S p) u = 0 →
      covHessian3 (quotientMetric3 S) f p u u < 0) :
    ∃ r_c > 0, euclidBall3 p r_c ⊆ U ∧
      ∀ q ∈ euclidBall3 p r_c,
        (∃ i : Fin 3, pderiv3 i f q ≠ 0) ∧
        (∀ u : Vec3, u ≠ 0 → dirDeriv3 f q u = 0 →
          quadForm3 (quotientMetric3 S q) u = 0 →
          covHessian3 (quotientMetric3 S) f q u u < 0) := by
  have hpf_cd : ∀ a : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 a f) U :=
    fun a => contDiffOn_pderiv3_top a hU_open hf_cd
  have hppf_cd : ∀ a b : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 a (pderiv3 b f)) U :=
    fun a b => contDiffOn_pderiv3_top a hU_open (hpf_cd b)
  exact exists_ball_quadratic_cone_neg3 hU_open hp_U
    (L := fun q i => pderiv3 i f q)
    (Q := fun q i j => quotientMetric3 S q i j)
    (H_mat := fun q a b =>
      pderiv3 a (pderiv3 b f) q -
        ∑ d : Fin 3, christoffel3 (quotientMetric3 S) q d a b * pderiv3 d f q)
    (fun i => (hpf_cd i).continuousOn)
    (fun i j => ((contDiffOn_quotientMetric3 S i j).mono
      fun q hq => S.Q_sub_Ω₃ (hU_erg hq).1).continuousOn)
    (fun a b => (hppf_cd a b).continuousOn.sub
      (continuousOn_finsetSum Finset.univ fun d _ =>
        ((contDiffOn_christoffel3_quotientMetric3 S d a b).mono hU_erg).continuousOn.mul
          (hpf_cd d).continuousOn))
    hgrad_ne hhess_neg

/-- Compactness perturbation lemma on the unit sphere `S² ⊆ ℝ³`: if a quadratic form `H₀` is
strictly negative on every nonzero `u` with `L · u = 0` and `Q(u, u) = 0`, then for any quadratic
form `H₁` there exists `δ > 0` such that `H₀ + δ H₁` remains strictly negative on that cone. -/
private lemma exists_pos_perturbation_cone_neg3
    {L : Fin 3 → ℝ} {Q H₀ H₁ : Fin 3 → Fin 3 → ℝ}
    (hneg : ∀ u : Vec3, u ≠ 0 →
      (∑ i : Fin 3, u i * L i) = 0 →
      (∑ i : Fin 3, ∑ j : Fin 3, u i * Q i j * u j) = 0 →
      (∑ a : Fin 3, ∑ b : Fin 3, H₀ a b * u a * u b) < 0) :
    ∃ δ > 0, ∀ u : Vec3, u ≠ 0 →
      (∑ i : Fin 3, u i * L i) = 0 →
      (∑ i : Fin 3, ∑ j : Fin 3, u i * Q i j * u j) = 0 →
      (∑ a : Fin 3, ∑ b : Fin 3, (H₀ a b + δ * H₁ a b) * u a * u b) < 0 := by
  let K_c : Set Vec3 :=
    {u : Vec3 | euclidSqFin 3 u = 1 ∧
      (∑ i : Fin 3, u i * L i) = 0 ∧
      (∑ i : Fin 3, ∑ j : Fin 3, u i * Q i j * u j) = 0}
  have hL_cont : Continuous (fun u : Vec3 => ∑ i : Fin 3, u i * L i) :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const
  have hQ_cont : Continuous (fun u : Vec3 => ∑ i : Fin 3, ∑ j : Fin 3, u i * Q i j * u j) :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
  have hH₀_cont : Continuous (fun u : Vec3 => ∑ a : Fin 3, ∑ b : Fin 3, H₀ a b * u a * u b) :=
    continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun b _ =>
        (continuous_const.mul (continuous_apply a)).mul (continuous_apply b)
  have hH₁_cont : Continuous (fun u : Vec3 => |∑ a : Fin 3, ∑ b : Fin 3, H₁ a b * u a * u b|) :=
    continuous_abs.comp (continuous_finsetSum Finset.univ fun a _ =>
      continuous_finsetSum Finset.univ fun b _ =>
        (continuous_const.mul (continuous_apply a)).mul (continuous_apply b))
  have hKc_closed : IsClosed K_c :=
    (isClosed_eq continuous_euclidSqFin3 continuous_const).inter
      ((isClosed_eq hL_cont continuous_const).inter (isClosed_eq hQ_cont continuous_const))
  have hKc_bdd : Bornology.IsBounded K_c := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Real.norm_eq_abs]
    have hi : (u i) ^ 2 ≤ 1 ^ 2 := by
      have h1 := Finset.single_le_sum (f := fun j : Fin 3 => (u j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      change (u i) ^ 2 ≤ euclidSqFin 3 u at h1
      linarith [hu.1]
    have := Real.sqrt_le_sqrt hi
    simpa [Real.sqrt_sq_eq_abs] using this
  have hKc_cpt : IsCompact K_c := Metric.isCompact_of_isClosed_isBounded hKc_closed hKc_bdd
  have h0_sq : euclidSqFin 3 (0 : Vec3) = 0 := by unfold euclidSqFin; simp
  by_cases hKc_ne : K_c.Nonempty
  · obtain ⟨u_max, hu_max_mem, hu_max⟩ := hKc_cpt.exists_isMaxOn hKc_ne hH₀_cont.continuousOn
    obtain ⟨u_b, _, hu_b⟩ := hKc_cpt.exists_isMaxOn hKc_ne hH₁_cont.continuousOn
    have hu_max_ne : u_max ≠ 0 := by
      intro h0; have h1 := hu_max_mem.1; rw [h0, h0_sq] at h1; norm_num at h1
    have hmax_neg : (∑ a : Fin 3, ∑ b : Fin 3, H₀ a b * u_max a * u_max b) < 0 :=
      hneg u_max hu_max_ne hu_max_mem.2.1 hu_max_mem.2.2
    let m_pos : ℝ := -(∑ a : Fin 3, ∑ b : Fin 3, H₀ a b * u_max a * u_max b)
    have hm_pos : 0 < m_pos := neg_pos.mpr hmax_neg
    let M_1 : ℝ := |∑ a : Fin 3, ∑ b : Fin 3, H₁ a b * u_b a * u_b b| + 1
    have hM1_pos : 0 < M_1 := by dsimp [M_1]; positivity
    let δ : ℝ := m_pos / (2 * M_1)
    have hδ_pos : 0 < δ := div_pos hm_pos (by positivity)
    refine ⟨δ, hδ_pos, fun u hu_ne hdu hqu => ?_⟩
    have hnu_pos : 0 < euclidNorm3 u := by
      by_contra hle; push Not at hle
      exact hu_ne ((euclidNorm3_eq_zero_iff u).mp
        (le_antisymm hle (by rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _)))
    let s : ℝ := (euclidNorm3 u)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr hnu_pos
    let v : Vec3 := s • u
    have hv_Kc : v ∈ K_c := by
      refine ⟨?_, ?_, ?_⟩
      · change euclidSqFin 3 (s • u) = 1
        rw [euclidSq3_smul, ← sq_euclidNorm3']; dsimp [s]; field_simp [ne_of_gt hnu_pos]
      · change (∑ i : Fin 3, (s • u) i * L i) = 0
        have : (∑ i : Fin 3, (s • u) i * L i) = s * (∑ i : Fin 3, u i * L i) := by
          simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [this, hdu, mul_zero]
      · change (∑ i : Fin 3, ∑ j : Fin 3, (s • u) i * Q i j * (s • u) j) = 0
        have : (∑ i : Fin 3, ∑ j : Fin 3, (s • u) i * Q i j * (s • u) j) =
            s ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, u i * Q i j * u j) := by
          simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [this, hqu, mul_zero]
    have hH0_v : (∑ a : Fin 3, ∑ b : Fin 3, H₀ a b * v a * v b) ≤ -m_pos := by
      have h1 : (∑ a : Fin 3, ∑ b : Fin 3, H₀ a b * v a * v b) ≤
          (∑ a : Fin 3, ∑ b : Fin 3, H₀ a b * u_max a * u_max b) := hu_max hv_Kc
      dsimp [m_pos]; linarith
    have hH1_v : (∑ a : Fin 3, ∑ b : Fin 3, H₁ a b * v a * v b) ≤ M_1 := by
      have h1 : |∑ a : Fin 3, ∑ b : Fin 3, H₁ a b * v a * v b| ≤
          |∑ a : Fin 3, ∑ b : Fin 3, H₁ a b * u_b a * u_b b| := hu_b hv_Kc
      have h2 := le_abs_self (∑ a : Fin 3, ∑ b : Fin 3, H₁ a b * v a * v b)
      dsimp [M_1]; linarith
    have hcomb_v : (∑ a : Fin 3, ∑ b : Fin 3, (H₀ a b + δ * H₁ a b) * v a * v b) < 0 := by
      have hsplit : (∑ a : Fin 3, ∑ b : Fin 3, (H₀ a b + δ * H₁ a b) * v a * v b) =
          (∑ a : Fin 3, ∑ b : Fin 3, H₀ a b * v a * v b) +
          δ * (∑ a : Fin 3, ∑ b : Fin 3, H₁ a b * v a * v b) := by
        simp only [Fin.sum_univ_three]; ring
      have hδM : δ * M_1 = m_pos / 2 := by dsimp [δ]; field_simp [ne_of_gt hM1_pos]
      have hmul : δ * (∑ a : Fin 3, ∑ b : Fin 3, H₁ a b * v a * v b) ≤ m_pos / 2 := by
        calc δ * (∑ a : Fin 3, ∑ b : Fin 3, H₁ a b * v a * v b)
            ≤ δ * M_1 := mul_le_mul_of_nonneg_left hH1_v hδ_pos.le
          _ = m_pos / 2 := hδM
      linarith
    have hscale : (∑ a : Fin 3, ∑ b : Fin 3, (H₀ a b + δ * H₁ a b) * v a * v b) =
        s ^ 2 * (∑ a : Fin 3, ∑ b : Fin 3, (H₀ a b + δ * H₁ a b) * u a * u b) := by
      dsimp [v]; simp only [Fin.sum_univ_three]; ring
    rw [hscale] at hcomb_v
    exact neg_of_mul_neg_right hcomb_v (sq_pos_of_pos hs_pos).le
  · refine ⟨1, zero_lt_one, fun u hu_ne hdu hqu => False.elim (hKc_ne ?_)⟩
    have hnu_pos : 0 < euclidNorm3 u := by
      by_contra hle; push Not at hle
      exact hu_ne ((euclidNorm3_eq_zero_iff u).mp
        (le_antisymm hle (by rw [euclidNorm3_eq_sqrt]; exact Real.sqrt_nonneg _)))
    let s : ℝ := (euclidNorm3 u)⁻¹
    refine ⟨s • u, ?_, ?_, ?_⟩
    · rw [euclidSq3_smul, ← sq_euclidNorm3']; dsimp [s]; field_simp [ne_of_gt hnu_pos]
    · have : (∑ i : Fin 3, (s • u) i * L i) = s * (∑ i : Fin 3, u i * L i) := by
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [this, hdu, mul_zero]
    · have : (∑ i : Fin 3, ∑ j : Fin 3, (s • u) i * Q i j * (s • u) j) =
          s ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, u i * Q i j * u j) := by
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [this, hqu, mul_zero]

/-! ### 4. Radu Proposition 4.9: Steps 2 (`m = 1`), 3 (`m ≥ 2`), and Global Boundary Non-Support -/

/-- Smooth `Ψ₃`-invariant transverse disk coordinate `u_coord : Vec3 → Vec2` on an open invariant
thin tube `Tube r_chart ⊆ W_tube` around a simple periodic spatial orbit `θ ↦ Ψ₃ θ p`
(`¬ ∃ θ ∈ Ioo 0 (2 * Real.pi), Ψ₃ θ p = p`). -/
private lemma exists_simple_spatial_orbit_transverse_coord4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {H V_f W_tube : Set Vec3} {p : Vec3} {Z_ext : VecField4} {Φ_ext : ℝ → Vec4 → Vec4}
    (hVf_open : IsOpen V_f) (hp_Vf : p ∈ V_f)
    (hWtube_open : IsOpen W_tube) (hp_Wtube : p ∈ W_tube)
    (hadm_ext : IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext)
    (hΦext_Wtube : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube,
      Φ_ext θ x ∈ stationaryCylinder4 W_tube)
    (h_simple : ¬ ∃ θ ∈ Ioo 0 (2 * Real.pi),
      spatialProj4 (Φ_ext θ (spacetimePoint4 0 p)) = p)
    (E : Fin 2 → Vec3)
    (hB_unit : IsUnit (Matrix.of fun i (j : Fin 3) =>
      match j with
      | 0 => spatialProj4 (Z_ext (spacetimePoint4 0 p)) i
      | 1 => E 0 i
      | 2 => E 1 i).det) :
    let Z₃_ext : VecField3 := fun q => spatialProj4 (Z_ext (spacetimePoint4 0 q))
    let Ψ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ_ext θ (spacetimePoint4 0 q))
    let σ : Vec2 → Vec3 := fun u => p + u 0 • E 0 + u 1 • E 1
    let Ψ_tube : Vec3 → Vec3 := fun z => Ψ₃ (z 0) (σ ![z 1, z 2])
    let Tube : ℝ → Set Vec3 := fun r =>
      {q : Vec3 | ∃ (θ : ℝ) (u : Vec2), euclidSqFin 2 u < r ^ 2 ∧ q = Ψ_tube ![θ, u 0, u 1]}
    ∃ (r_0 r_chart : ℝ) (u_coord : Vec3 → Vec2),
      0 < r_0 ∧ 0 < r_chart ∧ r_chart < r_0 ∧
      (∀ u : Vec2, euclidSqFin 2 u ≤ r_0 ^ 2 → σ u ∈ W_tube ∩ V_f) ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_tube z i)
        {z : Vec3 | (z 1) ^ 2 + (z 2) ^ 2 < r_0 ^ 2}) ∧
      (∀ (k : ℤ), ∀ z ∈ ({z : Vec3 | (z 1) ^ 2 + (z 2) ^ 2 < r_0 ^ 2} : Set Vec3),
        Ψ_tube ![z 0 + (k : ℝ) * (2 * Real.pi), z 1, z 2] = Ψ_tube z) ∧
      (∀ q ∈ W_tube, ∀ (s : ℝ) (i : Fin 3),
        HasDerivAt (fun τ => Ψ₃ τ q i) (Z₃_ext (Ψ₃ s q) i) s) ∧
      (∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → Tube r₁ ⊆ Tube r₂) ∧
      Tube r_chart ⊆ W_tube ∧
      (∀ {r : ℝ}, 0 < r → r ≤ r_chart → ∀ t : ℝ, ∀ q ∈ Tube r, Ψ₃ t q ∈ Tube r) ∧
      (∀ {r : ℝ}, 0 < r → r ≤ r_chart → IsOpen (Tube r)) ∧
      (∀ {r : ℝ}, 0 < r → p ∈ Tube r) ∧
      (∀ (θ : ℝ) (u : Vec2), euclidSqFin 2 u < r_chart ^ 2 →
        u_coord (Ψ_tube ![θ, u 0, u 1]) = u) ∧
      (∀ t : ℝ, ∀ q ∈ Tube r_chart, u_coord (Ψ₃ t q) = u_coord q) ∧
      (∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => u_coord q a) (Tube r_chart)) ∧
      u_coord p = 0 ∧
      (∀ q ∈ Tube r_chart, σ (u_coord q) ∈ W_tube ∩ V_f) := by
  intro Z₃_ext Ψ₃ σ_in Ψ_tube_in Tube_in
  let B_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i (j : Fin 3) =>
    match j with
    | 0 => Z₃_ext p i
    | 1 => E 0 i
    | 2 => E 1 i
  change IsUnit B_mat.det at hB_unit
  obtain ⟨hΨ₃_cd, hΨ₃_zero, _, hΨ₃_add, _, _, _⟩ :=
    spatial_flow_pullbackMetric3_and_jac_bound S hadm_ext.W_open
      (hadm_ext.W_sub_Q.trans S.Q_sub_Ω₃) hadm_ext.periodic_flow.toIsPeriodicKillingFlow4
  change (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec3 => Ψ₃ x.1 x.2 i)
    (Set.univ ×ˢ (extDomain3 S P H ∪ W_tube))) at hΨ₃_cd
  change (∀ q ∈ extDomain3 S P H ∪ W_tube, Ψ₃ 0 q = q) at hΨ₃_zero
  change (∀ t₁ t₂ : ℝ, ∀ q ∈ extDomain3 S P H ∪ W_tube,
    Ψ₃ (t₁ + t₂) q = Ψ₃ t₁ (Ψ₃ t₂ q)) at hΨ₃_add
  have hΨ₃_maps_Wtube : ∀ t : ℝ, ∀ q ∈ W_tube, Ψ₃ t q ∈ W_tube := fun t q hq =>
    hΦext_Wtube t (spacetimePoint4 0 q)
      ((mem_stationaryCylinder4_spacetimePoint4 W_tube 0 q).mpr hq)
  have hΨ₃_per : ∀ t : ℝ, ∀ q ∈ W_tube, Ψ₃ (t + 2 * Real.pi) q = Ψ₃ t q := by
    intro t q hq
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
    dsimp [Ψ₃]
    rw [hadm_ext.periodic_flow.flow_add t (2 * Real.pi) _ hx0,
        hadm_ext.periodic_flow.flow_period _ hx0]
  have hΨ₃_zper : ∀ (k : ℤ) (t : ℝ), ∀ q ∈ W_tube,
      Ψ₃ (t + (k : ℝ) * (2 * Real.pi)) q = Ψ₃ t q := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t q _; simp
    | succ m ih =>
        intro t q hq
        have hrw : t + (((m : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (t + ((m : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hrw, hΨ₃_per _ q hq, ih t q hq]
    | pred m ih =>
        intro t q hq
        have hrw : t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            t + (-(m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        have h1 := hΨ₃_per (t + ((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) q hq
        rw [hrw] at h1; rw [← h1]; simpa using ih t q hq
  have hΨ₃_t_cd : ∀ (t : ℝ) (i : Fin 3),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ₃ t q i) W_tube := by
    intro t i
    exact (hΨ₃_cd i).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun q hq => ⟨trivial, Or.inr hq⟩)
  have hΨ₃_det_unit : ∀ t : ℝ, ∀ q ∈ W_tube, IsUnit (jacMatrix3 (Ψ₃ t) q).det := by
    intro t q hq
    have hqt : Ψ₃ t q ∈ W_tube := hΨ₃_maps_Wtube t q hq
    have hev_id : (fun w => Ψ₃ (-t) (Ψ₃ t w)) =ᶠ[𝓝 q] id := by
      filter_upwards [hWtube_open.mem_nhds hq] with w hw
      rw [← hΨ₃_add (-t) t w (Or.inr hw), neg_add_cancel, hΨ₃_zero w (Or.inr hw)]; rfl
    have hjac_mul : jacMatrix3 (Ψ₃ (-t)) (Ψ₃ t q) * jacMatrix3 (Ψ₃ t) q = 1 := by
      ext i j
      have hp1 : pderiv3 j (fun w => Ψ₃ (-t) (Ψ₃ t w) i) q = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
        have hid_ev : (fun w => Ψ₃ (-t) (Ψ₃ t w) i) =ᶠ[𝓝 q] fun w => w i :=
          hev_id.mono fun w hw => congr_fun hw i
        rw [pderiv3_eq_of_eventuallyEq hid_ev j]
        unfold pderiv3
        have hpr := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
          (x := q)).fderiv
        change fderiv ℝ (fun w : Vec3 => w i) q = _ at hpr
        rw [hpr]
        simp [basisVec3, Matrix.one_apply]
      have hp2 : pderiv3 j (fun w => Ψ₃ (-t) (Ψ₃ t w) i) q =
          (jacMatrix3 (Ψ₃ (-t)) (Ψ₃ t q) * jacMatrix3 (Ψ₃ t) q) i j := by
        have hc := pderiv3_comp_vec3
          (((hΨ₃_t_cd (-t) i).contDiffAt (hWtube_open.mem_nhds hqt)).of_le (by simp)
            |>.differentiableAt one_ne_zero)
          (fun k => (((hΨ₃_t_cd t k).contDiffAt (hWtube_open.mem_nhds hq)).of_le (by simp)
            |>.differentiableAt one_ne_zero)) j
        rw [hc]
        simp only [jacMatrix3, Matrix.mul_apply, Matrix.of_apply, mul_comm]
      exact hp2.symm.trans hp1
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have hd := congr_arg Matrix.det hjac_mul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  -- Transverse disk `σ : Vec2 → Vec3` and tube parametrization `Ψ_tube : Vec3 → Vec3`
  let σ : Vec2 → Vec3 := σ_in
  have hσ_cd : ContDiff ℝ (⊤ : ℕ∞) σ :=
    contDiff_pi.mpr fun i =>
      (contDiff_const.add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).mul
          contDiff_const)).add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).mul
          contDiff_const)
  have hσ0 : σ 0 = p := by dsimp [σ, σ_in]; simp
  obtain ⟨r_0_raw, hr0_raw_pos, hr0_raw_sub⟩ := Metric.isOpen_iff.mp
    ((hWtube_open.inter hVf_open).preimage hσ_cd.continuous) 0
    (by change σ 0 ∈ W_tube ∩ V_f; rw [hσ0]; exact ⟨hp_Wtube, hp_Vf⟩)
  let r_0 : ℝ := r_0_raw / 2
  have hr0_pos : 0 < r_0 := half_pos hr0_raw_pos
  have hσ_ball_sub : ∀ u : Vec2, euclidSqFin 2 u ≤ r_0 ^ 2 → σ u ∈ W_tube ∩ V_f := by
    intro u hu
    apply hr0_raw_sub
    rw [mem_ball, dist_zero_right]
    have hn : ‖u‖ ≤ r_0 := by
      rw [pi_norm_le_iff_of_nonneg hr0_pos.le]
      intro a; rw [Real.norm_eq_abs]
      have ha2 : (u a) ^ 2 ≤ r_0 ^ 2 :=
        le_trans (Finset.single_le_sum (f := fun b : Fin 2 => (u b) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hu
      have hrt := Real.sqrt_le_sqrt ha2
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr0_pos.le] at hrt
    exact lt_of_le_of_lt hn (half_lt_self hr0_raw_pos)
  let U_z0 : Set Vec3 := {z : Vec3 | (z 1) ^ 2 + (z 2) ^ 2 < r_0 ^ 2}
  have hUz0_open : IsOpen U_z0 :=
    isOpen_lt (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)) continuous_const
  have hUz0_σ : ∀ z ∈ U_z0, σ ![z 1, z 2] ∈ W_tube ∩ V_f := by
    intro z hz
    apply hσ_ball_sub
    have hz' : (z 1) ^ 2 + (z 2) ^ 2 < r_0 ^ 2 := hz
    unfold euclidSqFin; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hz'.le
  let Ψ_tube : Vec3 → Vec3 := fun z => Ψ₃ (z 0) (σ ![z 1, z 2])
  have hΨ_tube_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_tube z i) U_z0 := by
    intro i
    have hpair_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 => (z 0, σ ![z 1, z 2])) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff).prodMk
        (hσ_cd.comp (contDiff_pi.mpr fun a => by
          fin_cases a
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff))
    exact (hΨ₃_cd i).comp hpair_cd.contDiffOn fun z hz =>
      ⟨trivial, Or.inr (hUz0_σ z hz).1⟩
  have hΨ_tube_flow : ∀ (t : ℝ), ∀ z ∈ U_z0,
      Ψ₃ t (Ψ_tube z) = Ψ_tube ![t + z 0, z 1, z 2] := by
    intro t z hz
    dsimp [Ψ_tube]
    exact (hΨ₃_add t (z 0) (σ ![z 1, z 2]) (Or.inr (hUz0_σ z hz).1)).symm
  have hΨ_tube_zper : ∀ (k : ℤ), ∀ z ∈ U_z0,
      Ψ_tube ![z 0 + (k : ℝ) * (2 * Real.pi), z 1, z 2] = Ψ_tube z := by
    intro k z hz
    dsimp [Ψ_tube]
    exact hΨ₃_zper k (z 0) (σ ![z 1, z 2]) (hUz0_σ z hz).1
  have hZext_time : ∀ q ∈ W_tube, ∀ t : ℝ,
      Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q) := by
    intro q hq t
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
    have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ t q).mpr (Or.inr hq)
    have hsf : stationaryFlow4 t (spacetimePoint4 0 q) = spacetimePoint4 t q := by
      ext μ; fin_cases μ
      · simp [stationaryFlow4, spacetimePoint4]
      · rfl
      · rfl
      · rfl
    ext μ
    rw [← hadm_ext.periodic_flow.flow_generator _ hxt μ,
        ← hadm_ext.periodic_flow.flow_generator _ hx0 μ, ← hsf]
    have hfn : (fun s => Φ_ext s (stationaryFlow4 t (spacetimePoint4 0 q)) μ) =
        fun s => stationaryFlow4 t (Φ_ext s (spacetimePoint4 0 q)) μ := by
      ext s; rw [hadm_ext.periodic_flow.flow_stationary s t _ hx0]
    rw [hfn]
    fin_cases μ
    · change deriv (fun s => Φ_ext s (spacetimePoint4 0 q) 0 + t) 0 = _
      exact deriv_add_const t
    · rfl
    · rfl
    · rfl
  have hΨ₃_deriv_θ : ∀ (q : Vec3), q ∈ W_tube → ∀ (s : ℝ) (i : Fin 3),
      HasDerivAt (fun τ => Ψ₃ τ q i) (Z₃_ext (Ψ₃ s q) i) s := by
    intro q hq s i
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
    have hd := hadm_ext.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow
      (isOpen_stationaryCylinder4 hadm_ext.W_open) hx0 s i.succ
    let y := Φ_ext s (spacetimePoint4 0 q)
    have hy_eta : y = spacetimePoint4 (y 0) (Ψ₃ s q) := by ext μ; fin_cases μ <;> rfl
    have hZ_eq : Z_ext y i.succ = Z₃_ext (Ψ₃ s q) i := by
      change Z_ext y i.succ = Z_ext (spacetimePoint4 0 (Ψ₃ s q)) i.succ
      rw [hy_eta, hZext_time (Ψ₃ s q) (hΨ₃_maps_Wtube s q hq) (y 0)]
    rwa [hZ_eq] at hd
  -- `jacMatrix3 Ψ_tube ![θ₀, 0, 0] = jacMatrix3 (Ψ₃ θ₀) p * B_mat` has invertible determinant
  have hΨ_tube_det_axis : ∀ θ₀ : ℝ, IsUnit (jacMatrix3 Ψ_tube ![θ₀, 0, 0]).det := by
    intro θ₀
    have hz₀_mem : (![θ₀, 0, 0] : Vec3) ∈ U_z0 := by
      show (0 : ℝ) ^ 2 + 0 ^ 2 < r_0 ^ 2; norm_num; positivity
    have hjac_eq : jacMatrix3 Ψ_tube ![θ₀, 0, 0] = jacMatrix3 (Ψ₃ θ₀) p * B_mat := by
      ext i j
      have hd_tube : DifferentiableAt ℝ (fun z => Ψ_tube z i) ![θ₀, 0, 0] :=
        (((hΨ_tube_cd i).contDiffAt (hUz0_open.mem_nhds hz₀_mem)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hp_col : ∀ b : Fin 3,
          jacMatrix3 Ψ_tube ![θ₀, 0, 0] i b =
            deriv (fun s : ℝ => Ψ_tube (![θ₀, 0, 0] + s • basisVec3 b) i) 0 := by
        intro b
        let L_b : ℝ →L[ℝ] Vec3 := (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec3 b)
        have hlin_fd : HasFDerivAt (fun s : ℝ => (![θ₀, 0, 0] : Vec3) + L_b s) L_b 0 :=
          (L_b.hasFDerivAt (x := 0)).const_add (![θ₀, 0, 0] : Vec3)
        have hfn : (fun s : ℝ => Ψ_tube (![θ₀, 0, 0] + s • basisVec3 b) i) =
            (fun z => Ψ_tube z i) ∘ (fun s : ℝ => (![θ₀, 0, 0] : Vec3) + L_b s) := by
          ext s; simp [Function.comp, L_b]
        have h0_pt : (![θ₀, 0, 0] : Vec3) + L_b 0 = ![θ₀, 0, 0] := by simp [L_b]
        have hfd : HasFDerivAt (fun z => Ψ_tube z i)
            (fderiv ℝ (fun z => Ψ_tube z i) ![θ₀, 0, 0])
            ((![θ₀, 0, 0] : Vec3) + L_b 0) := by
          rw [h0_pt]; exact hd_tube.hasFDerivAt
        have hc := (hfd.comp (0 : ℝ) hlin_fd).hasDerivAt
        rw [← hfn] at hc
        have hval := hc.deriv.symm
        simpa [jacMatrix3, pderiv3, L_b] using hval
      rw [hp_col j]
      have hd_Ψθ : DifferentiableAt ℝ (fun q => Ψ₃ θ₀ q i) p :=
        (((hΨ₃_t_cd θ₀ i).contDiffAt (hWtube_open.mem_nhds hp_Wtube)).of_le
          (by simp)).differentiableAt one_ne_zero
      fin_cases j
      · change deriv (fun s : ℝ => Ψ_tube (![θ₀, 0, 0] + s • basisVec3 0) i) 0 =
          (jacMatrix3 (Ψ₃ θ₀) p * B_mat) i 0
        have hcurve : (fun s : ℝ => Ψ_tube (![θ₀, 0, 0] + s • basisVec3 0) i) =
            fun s : ℝ => Ψ₃ θ₀ (Ψ₃ s p) i := by
          ext s; dsimp [Ψ_tube]
          have h02 : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
          simp only [mul_one, mul_zero, add_zero, h02, hσ0]
          exact congr_fun (hΨ₃_add θ₀ s p (Or.inr hp_Wtube)) i
        rw [hcurve]
        have hc := hasDerivAt_comp_vec3 (by rwa [hΨ₃_zero p (Or.inr hp_Wtube)])
          (hΨ₃_deriv_θ p hp_Wtube 0)
        rw [hΨ₃_zero p (Or.inr hp_Wtube)] at hc
        rw [hc.deriv]
        dsimp [dirDeriv3, jacMatrix3, B_mat]
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, mul_comm]
      · change deriv (fun s : ℝ => Ψ_tube (![θ₀, 0, 0] + s • basisVec3 1) i) 0 =
          (jacMatrix3 (Ψ₃ θ₀) p * B_mat) i 1
        have hcurve : (fun s : ℝ => Ψ_tube (![θ₀, 0, 0] + s • basisVec3 1) i) =
            fun s : ℝ => Ψ₃ θ₀ (p + s • E 0) i := by
          ext s; dsimp [Ψ_tube, σ, σ_in]
          simp
        rw [hcurve]
        have hlin : ∀ k : Fin 3, HasDerivAt (fun s : ℝ => (p + s • E 0) k) (E 0 k) 0 := fun k => by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (E 0 k)).const_add (p k)
        have h0_pt : p + (0 : ℝ) • E 0 = p := by simp
        have hc := hasDerivAt_comp_vec3 (by rwa [h0_pt]) hlin
        rw [h0_pt] at hc; rw [hc.deriv]
        dsimp [dirDeriv3, jacMatrix3, B_mat]
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, mul_comm]
      · change deriv (fun s : ℝ => Ψ_tube (![θ₀, 0, 0] + s • basisVec3 2) i) 0 =
          (jacMatrix3 (Ψ₃ θ₀) p * B_mat) i 2
        have hcurve : (fun s : ℝ => Ψ_tube (![θ₀, 0, 0] + s • basisVec3 2) i) =
            fun s : ℝ => Ψ₃ θ₀ (p + s • E 1) i := by
          ext s; dsimp [Ψ_tube, σ, σ_in]
          simp
        rw [hcurve]
        have hlin : ∀ k : Fin 3, HasDerivAt (fun s : ℝ => (p + s • E 1) k) (E 1 k) 0 := fun k => by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (E 1 k)).const_add (p k)
        have h0_pt : p + (0 : ℝ) • E 1 = p := by simp
        have hc := hasDerivAt_comp_vec3 (by rwa [h0_pt]) hlin
        rw [h0_pt] at hc; rw [hc.deriv]
        dsimp [dirDeriv3, jacMatrix3, B_mat]
        simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, mul_comm]
    rw [hjac_eq, Matrix.det_mul]
    exact (hΨ₃_det_unit θ₀ p hp_Wtube).mul hB_unit
  -- Global transverse uniqueness `u₁ = u₂` on a thin closed ball `euclidClosedBall2 0 r_1`
  have h0_eq_axis : (0 : Vec3) = ![0, 0, 0] := by ext i; fin_cases i <;> rfl
  obtain ⟨V_z_0, _, Ψ_inv_0, hVz0_open, h0_Vz0, _, _, _, _, _, hleft_0, _, _, _⟩ :=
    exists_smooth_local_diffeo3 hUz0_open hΨ_tube_cd
      (z₀ := 0) (by rw [h0_eq_axis]; show (0 : ℝ) ^ 2 + 0 ^ 2 < r_0 ^ 2; norm_num; positivity)
      (by rw [h0_eq_axis]; exact hΨ_tube_det_axis 0)
  obtain ⟨r_inj0, hrinj0_pos, hrinj0_sub⟩ := Metric.isOpen_iff.mp hVz0_open 0 h0_Vz0
  let δ_0 : ℝ := min (r_inj0 / 2) (min (r_0 / 2) (Real.pi / 4))
  have hδ0_pos : 0 < δ_0 := lt_min (half_pos hrinj0_pos)
    (lt_min (half_pos hr0_pos) (by positivity))
  have hδ0_lt_pi4 : δ_0 < Real.pi / 3 :=
    lt_of_le_of_lt (min_le_right _ _)
      (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))
  have hbox_Vz0 : ∀ (θ : ℝ) (u : Vec2), |θ| ≤ δ_0 → euclidSqFin 2 u ≤ δ_0 ^ 2 →
      (![θ, u 0, u 1] : Vec3) ∈ V_z_0 := by
    intro θ u hθ hu
    apply hrinj0_sub
    rw [mem_ball, dist_zero_right]
    have hnorm_le : ‖(![θ, u 0, u 1] : Vec3)‖ ≤ δ_0 := by
      rw [pi_norm_le_iff_of_nonneg hδ0_pos.le]
      intro i; rw [Real.norm_eq_abs]
      fin_cases i
      · simpa using hθ
      · have ha2 : (u 0) ^ 2 ≤ δ_0 ^ 2 :=
          le_trans (Finset.single_le_sum (f := fun b : Fin 2 => (u b) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)) hu
        have hrt := Real.sqrt_le_sqrt ha2
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hδ0_pos.le] at hrt; simpa using hrt
      · have ha2 : (u 1) ^ 2 ≤ δ_0 ^ 2 :=
          le_trans (Finset.single_le_sum (f := fun b : Fin 2 => (u b) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ 1)) hu
        have hrt := Real.sqrt_le_sqrt ha2
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hδ0_pos.le] at hrt; simpa using hrt
    exact lt_of_le_of_lt hnorm_le (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrinj0_pos))
  -- Positive separation `g_min > 0` of `τ ↦ Ψ₃ τ p` from `p` on `[δ_0, 2π - δ_0]`
  let I_far : Set ℝ := Icc δ_0 (2 * Real.pi - δ_0)
  have hpi_Ifar : Real.pi ∈ I_far := ⟨by linarith, by linarith⟩
  have hgap_cont : ContinuousOn (fun τ : ℝ => euclidNorm3 (Ψ₃ τ p - p)) I_far := by
    refine Continuous.continuousOn ?_
    have hc : Continuous (fun τ : ℝ => euclidSqFin 3 (Ψ₃ τ p - p)) :=
      continuous_euclidSqFin3.comp ((continuous_pi fun i =>
        continuous_iff_continuousAt.mpr fun τ =>
          (((hΨ₃_cd i).contDiffAt
            ((isOpen_univ.prod hadm_ext.W_open).mem_nhds ⟨trivial, Or.inr hp_Wtube⟩)).comp τ
            (contDiffAt_id.prodMk contDiffAt_const)).continuousAt).sub continuous_const)
    have hrt : Continuous (fun τ : ℝ => Real.sqrt (euclidSqFin 3 (Ψ₃ τ p - p))) :=
      Real.continuous_sqrt.comp hc
    simpa only [euclidNorm3_eq_sqrt] using hrt
  obtain ⟨τ_min, hτ_min_mem, hτ_min_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨Real.pi, hpi_Ifar⟩ hgap_cont
  let g_min : ℝ := euclidNorm3 (Ψ₃ τ_min p - p)
  have hg_min_pos : 0 < g_min := by
    by_contra hle; push Not at hle
    have h0 : Ψ₃ τ_min p - p = 0 := (euclidNorm3_eq_zero_iff _).mp
      (le_antisymm hle (euclidNorm3_nonneg _))
    exact h_simple ⟨τ_min,
      ⟨lt_of_lt_of_le hδ0_pos hτ_min_mem.1, lt_of_le_of_lt hτ_min_mem.2 (by linarith)⟩,
      sub_eq_zero.mp h0⟩
  -- Uniform continuity of `Ψ_tube` on compact cylinder `K_cyl = [0, 2π] × closedDisk(δ_0)`
  let K_cyl : Set Vec3 :=
    (fun x : ℝ × Vec2 => (![x.1, x.2 0, x.2 1] : Vec3)) ''
      (Icc 0 (2 * Real.pi) ×ˢ euclidClosedBall2 0 δ_0)
  have hKcyl_cpt : IsCompact K_cyl :=
    (isCompact_Icc.prod (isCompact_euclidClosedBall2 0 δ_0)).image
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact (continuous_apply 0).comp continuous_snd
        · exact (continuous_apply 1).comp continuous_snd)
  have hKcyl_sub : K_cyl ⊆ U_z0 := by
    rintro _ ⟨⟨τ, u⟩, ⟨_, hu⟩, rfl⟩
    change (u 0) ^ 2 + (u 1) ^ 2 < r_0 ^ 2
    have hu' : euclidSqFin 2 u ≤ δ_0 ^ 2 := by simpa [euclidClosedBall2] using hu
    have hδ_lt : δ_0 < r_0 :=
      lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0_pos))
    have hsq_lt : δ_0 ^ 2 < r_0 ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hδ0_pos, abs_of_pos hr0_pos]; exact hδ_lt)
    unfold euclidSqFin at hu'; simp only [Fin.sum_univ_two] at hu'
    linarith
  have hΨ_tube_cont_K : ContinuousOn Ψ_tube K_cyl :=
    continuousOn_pi.mpr fun i => (hΨ_tube_cd i).continuousOn.mono hKcyl_sub
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc_prop⟩ := Metric.uniformContinuousOn_iff.mp
    (hKcyl_cpt.uniformContinuousOn_of_continuous hΨ_tube_cont_K) (g_min / 6) (by positivity)
  let r_1 : ℝ := min (δ_0 / 2) (δ_uc / 2)
  have hr1_pos : 0 < r_1 := lt_min (half_pos hδ0_pos) (half_pos hδ_uc_pos)
  have hr1_lt_δ0 : r_1 < δ_0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0_pos)
  have hr1_lt_r0 : r_1 < r_0 :=
    lt_of_lt_of_le hr1_lt_δ0
      ((min_le_right _ _).trans ((min_le_left _ _).trans (half_lt_self hr0_pos).le))
  have hΨ_tube_near_axis : ∀ τ ∈ Icc 0 (2 * Real.pi), ∀ u : Vec2,
      euclidSqFin 2 u ≤ r_1 ^ 2 →
      euclidNorm3 (Ψ_tube ![τ, u 0, u 1] - Ψ₃ τ p) < g_min / 3 := by
    intro τ hτ u hu
    have hu_δ0 : u ∈ euclidClosedBall2 0 δ_0 := by
      change euclidSqFin 2 (u - 0) ≤ δ_0 ^ 2; rw [sub_zero]
      exact le_trans hu (sq_le_sq.mpr (by
        rw [abs_of_pos hr1_pos, abs_of_pos hδ0_pos]; exact hr1_lt_δ0.le))
    have h0_δ0 : (0 : Vec2) ∈ euclidClosedBall2 0 δ_0 := by
      change euclidSqFin 2 ((0 : Vec2) - 0) ≤ δ_0 ^ 2; unfold euclidSqFin; simp; positivity
    have hz1_K : (![τ, u 0, u 1] : Vec3) ∈ K_cyl := ⟨(τ, u), ⟨hτ, hu_δ0⟩, rfl⟩
    have hz0_K : (![τ, 0, 0] : Vec3) ∈ K_cyl := ⟨(τ, 0), ⟨hτ, h0_δ0⟩, rfl⟩
    have hdist_z : dist (![τ, u 0, u 1] : Vec3) ![τ, 0, 0] < δ_uc := by
      rw [dist_eq_norm]
      have hn : ‖(![τ, u 0, u 1] : Vec3) - ![τ, 0, 0]‖ ≤ r_1 := by
        rw [pi_norm_le_iff_of_nonneg hr1_pos.le]
        intro i; rw [Real.norm_eq_abs]
        fin_cases i
        · simp [hr1_pos.le]
        · have ha2 : (u 0) ^ 2 ≤ r_1 ^ 2 :=
            le_trans (Finset.single_le_sum (f := fun b : Fin 2 => (u b) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)) hu
          have hrt := Real.sqrt_le_sqrt ha2
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr1_pos.le] at hrt; simpa using hrt
        · have ha2 : (u 1) ^ 2 ≤ r_1 ^ 2 :=
            le_trans (Finset.single_le_sum (f := fun b : Fin 2 => (u b) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ 1)) hu
          have hrt := Real.sqrt_le_sqrt ha2
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr1_pos.le] at hrt; simpa using hrt
      exact lt_of_le_of_lt hn (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_uc_pos))
    have hd_out := hδ_uc_prop _ hz1_K _ hz0_K hdist_z
    have haxis_eq : Ψ_tube ![τ, 0, 0] = Ψ₃ τ p := by
      dsimp [Ψ_tube]
      have h02 : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
      rw [h02, hσ0]
    rw [haxis_eq, dist_eq_norm] at hd_out
    -- `euclidNorm3 v ≤ 2 * ‖v‖` on `Fin 3 → ℝ`
    have hnorm3_le : ∀ v : Vec3, euclidNorm3 v ≤ 2 * ‖v‖ := by
      intro v
      have hsq : euclidSqFin 3 v ≤ (2 * ‖v‖) ^ 2 := by
        have hv : ∀ i : Fin 3, (v i) ^ 2 ≤ ‖v‖ ^ 2 := fun i => by
          have h1 : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
          have h2 := mul_self_le_mul_self (abs_nonneg (v i)) h1
          simpa [sq] using h2
        unfold euclidSqFin; simp only [Fin.sum_univ_three]
        nlinarith [hv 0, hv 1, hv 2, norm_nonneg v]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [← euclidNorm3_eq_sqrt, Real.sqrt_sq (by positivity)] at hrt
    linarith [hnorm3_le (Ψ_tube ![τ, u 0, u 1] - Ψ₃ τ p)]
  have htrans_unique : ∀ (θ₁ θ₂ : ℝ) (u₁ u₂ : Vec2),
      euclidSqFin 2 u₁ ≤ r_1 ^ 2 → euclidSqFin 2 u₂ ≤ r_1 ^ 2 →
      Ψ_tube ![θ₁, u₁ 0, u₁ 1] = Ψ_tube ![θ₂, u₂ 0, u₂ 1] → u₁ = u₂ := by
    intro θ₁ θ₂ u₁ u₂ hu₁ hu₂ heq
    have hz₁_U : (![θ₁, u₁ 0, u₁ 1] : Vec3) ∈ U_z0 := by
      change (u₁ 0) ^ 2 + (u₁ 1) ^ 2 < r_0 ^ 2
      have hsq_lt : r_1 ^ 2 < r_0 ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hr1_pos, abs_of_pos hr0_pos]; exact hr1_lt_r0)
      unfold euclidSqFin at hu₁; simp only [Fin.sum_univ_two] at hu₁; linarith
    have hz₂_U : (![θ₂, u₂ 0, u₂ 1] : Vec3) ∈ U_z0 := by
      change (u₂ 0) ^ 2 + (u₂ 1) ^ 2 < r_0 ^ 2
      have hsq_lt : r_1 ^ 2 < r_0 ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hr1_pos, abs_of_pos hr0_pos]; exact hr1_lt_r0)
      unfold euclidSqFin at hu₂; simp only [Fin.sum_univ_two] at hu₂; linarith
    have hrot := congr_arg (Ψ₃ (-θ₁)) heq
    rw [hΨ_tube_flow (-θ₁) _ hz₁_U, hΨ_tube_flow (-θ₁) _ hz₂_U] at hrot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, neg_add_cancel] at hrot
    let k : ℤ := Int.floor ((-θ₁ + θ₂) / (2 * Real.pi))
    let τ : ℝ := (-θ₁ + θ₂) - (k : ℝ) * (2 * Real.pi)
    have hτ_Icc : τ ∈ Icc 0 (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · dsimp [τ, k]
        linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((-θ₁ + θ₂) / (2 * Real.pi)))]
      · dsimp [τ, k]
        linarith [(div_lt_iff₀ Real.two_pi_pos).mp
          (Int.lt_floor_add_one ((-θ₁ + θ₂) / (2 * Real.pi)))]
    have hτ_U : (![τ, u₂ 0, u₂ 1] : Vec3) ∈ U_z0 := hz₂_U
    have hrot_τ : Ψ_tube ![0, u₁ 0, u₁ 1] = Ψ_tube ![τ, u₂ 0, u₂ 1] := by
      have hsum : -θ₁ + θ₂ = τ + (k : ℝ) * (2 * Real.pi) := by dsimp [τ]; ring
      rw [hrot, hsum]
      exact hΨ_tube_zper k ![τ, u₂ 0, u₂ 1] hτ_U
    have hu₁_δ0 : euclidSqFin 2 u₁ ≤ δ_0 ^ 2 := le_trans hu₁ (sq_le_sq.mpr (by
      rw [abs_of_pos hr1_pos, abs_of_pos hδ0_pos]; exact hr1_lt_δ0.le))
    have hu₂_δ0 : euclidSqFin 2 u₂ ≤ δ_0 ^ 2 := le_trans hu₂ (sq_le_sq.mpr (by
      rw [abs_of_pos hr1_pos, abs_of_pos hδ0_pos]; exact hr1_lt_δ0.le))
    have hnot_far : τ ∉ I_far := by
      intro hfar
      have hg_le : g_min ≤ euclidNorm3 (Ψ₃ τ p - p) := hτ_min_le hfar
      have hn1 := hΨ_tube_near_axis 0 ⟨le_rfl, Real.two_pi_pos.le⟩ u₁ hu₁
      rw [hΨ₃_zero p (Or.inr hp_Wtube)] at hn1
      have hn2 := hΨ_tube_near_axis τ hτ_Icc u₂ hu₂
      rw [← hrot_τ] at hn2
      have htri : euclidNorm3 (Ψ₃ τ p - p) ≤
          euclidNorm3 (Ψ_tube ![0, u₁ 0, u₁ 1] - Ψ₃ τ p) +
          euclidNorm3 (Ψ_tube ![0, u₁ 0, u₁ 1] - p) := by
        have hrw : Ψ₃ τ p - p =
            (Ψ₃ τ p - Ψ_tube ![0, u₁ 0, u₁ 1]) + (Ψ_tube ![0, u₁ 0, u₁ 1] - p) := by abel
        have hneg_norm : euclidNorm3 (Ψ₃ τ p - Ψ_tube ![0, u₁ 0, u₁ 1]) =
            euclidNorm3 (Ψ_tube ![0, u₁ 0, u₁ 1] - Ψ₃ τ p) := by
          rw [euclidNorm3_eq_sqrt, euclidNorm3_eq_sqrt]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp; ring
        rw [hrw, ← hneg_norm]
        exact euclidNorm3_add_le _ _
      linarith
    by_cases hlt_δ : τ ≤ δ_0
    · have hz0_V : (![0, u₁ 0, u₁ 1] : Vec3) ∈ V_z_0 :=
        hbox_Vz0 0 u₁ (by simp [hδ0_pos.le]) hu₁_δ0
      have hzτ_V : (![τ, u₂ 0, u₂ 1] : Vec3) ∈ V_z_0 :=
        hbox_Vz0 τ u₂ (by rw [abs_of_nonneg hτ_Icc.1]; exact hlt_δ) hu₂_δ0
      have heq_z : (![0, u₁ 0, u₁ 1] : Vec3) = ![τ, u₂ 0, u₂ 1] := by
        rw [← hleft_0 _ hz0_V, ← hleft_0 _ hzτ_V, hrot_τ]
      ext a; fin_cases a
      · exact congr_fun heq_z 1
      · exact congr_fun heq_z 2
    · push Not at hlt_δ
      have hgt_far : 2 * Real.pi - δ_0 < τ := by
        by_contra hle; push Not at hle
        exact hnot_far ⟨hlt_δ.le, hle⟩
      let τ' : ℝ := τ - 2 * Real.pi
      have hτ'_abs : |τ'| ≤ δ_0 := by
        dsimp [τ']; rw [abs_le]; constructor <;> linarith [hτ_Icc.2]
      have hτ'_U : (![τ', u₂ 0, u₂ 1] : Vec3) ∈ U_z0 := hz₂_U
      have hrot_τ' : Ψ_tube ![0, u₁ 0, u₁ 1] = Ψ_tube ![τ', u₂ 0, u₂ 1] := by
        rw [hrot_τ]
        have hrw : τ = τ' + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by dsimp [τ']; ring
        conv_lhs => rw [hrw]
        exact hΨ_tube_zper 1 _ hτ'_U
      have hz0_V : (![0, u₁ 0, u₁ 1] : Vec3) ∈ V_z_0 :=
        hbox_Vz0 0 u₁ (by simp [hδ0_pos.le]) hu₁_δ0
      have hzτ'_V : (![τ', u₂ 0, u₂ 1] : Vec3) ∈ V_z_0 := hbox_Vz0 τ' u₂ hτ'_abs hu₂_δ0
      have heq_z : (![0, u₁ 0, u₁ 1] : Vec3) = ![τ', u₂ 0, u₂ 1] := by
        rw [← hleft_0 _ hz0_V, ← hleft_0 _ hzτ'_V, hrot_τ']
      ext a; fin_cases a
      · exact congr_fun heq_z 1
      · exact congr_fun heq_z 2
  -- Cover `[0, 2π]` by local diffeomorphism charts of `Ψ_tube` to make `Tube r` open and `u_coord` `C^∞`
  have hchart_at : ∀ τ : Icc (0 : ℝ) (2 * Real.pi),
      ∃ (V_z V_q : Set Vec3) (Ψ_inv : Vec3 → Vec3) (δ_c : ℝ),
        0 < δ_c ∧ ball (![τ.1, 0, 0] : Vec3) (2 * δ_c) ⊆ V_z ∧
        IsOpen V_z ∧ V_z ⊆ U_z0 ∧ IsOpen V_q ∧
        MapsTo Ψ_tube V_z V_q ∧ MapsTo Ψ_inv V_q V_z ∧
        (∀ z ∈ V_z, Ψ_inv (Ψ_tube z) = z) ∧
        (∀ q ∈ V_q, Ψ_tube (Ψ_inv q) = q) ∧
        (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ_inv q i) V_q) := by
    intro τ
    obtain ⟨V_z, V_q, Ψ_inv, hVz_open, hτ_Vz, hVz_sub, hVq_open, _,
      hmaps1, hmaps2, hleft, hright, _, hinv_cd⟩ :=
      exists_smooth_local_diffeo3 hUz0_open hΨ_tube_cd
        (z₀ := ![τ.1, 0, 0]) (by show (0 : ℝ) ^ 2 + 0 ^ 2 < r_0 ^ 2; norm_num; positivity)
        (hΨ_tube_det_axis τ.1)
    obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ := Metric.isOpen_iff.mp hVz_open ![τ.1, 0, 0] hτ_Vz
    refine ⟨V_z, V_q, Ψ_inv, r_b / 2, half_pos hr_b_pos, ?_, hVz_open, hVz_sub, hVq_open,
      hmaps1, hmaps2, hleft, hright, hinv_cd⟩
    have : 2 * (r_b / 2) = r_b := by ring
    rwa [this]
  choose V_zc V_qc Ψ_invc δ_c hδc_pos hball_Vzc hVzc_open hVzc_sub hVqc_open
    hmaps_c1 hmaps_c2 hleft_c hright_c hinvc_cd using hchart_at
  obtain ⟨S_τ, hSτ_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun τ : Icc (0 : ℝ) (2 * Real.pi) => Ioo (τ.1 - δ_c τ) (τ.1 + δ_c τ))
    (fun _ => isOpen_Ioo)
    (fun τ hτ => mem_iUnion.mpr ⟨⟨τ, hτ⟩, by
      have hp_δ := hδc_pos ⟨τ, hτ⟩; exact ⟨by linarith, by linarith⟩⟩)
  let r_c_raw : ℝ := S_τ.fold min r_1 δ_c
  have hrc_raw_pos : 0 < r_c_raw := by
    dsimp [r_c_raw]; rw [Finset.lt_fold_min]; exact ⟨hr1_pos, fun τ _ => hδc_pos τ⟩
  let r_chart : ℝ := r_c_raw / 2
  have hr_chart_pos : 0 < r_chart := half_pos hrc_raw_pos
  have hr_chart_lt_raw : r_chart < r_c_raw := half_lt_self hrc_raw_pos
  have hraw_le_r1 : r_c_raw ≤ r_1 := by
    by_contra hlt; push Not at hlt
    have h1 : r_1 < r_c_raw := hlt
    dsimp [r_c_raw] at h1; rw [Finset.lt_fold_min] at h1; exact lt_irrefl _ h1.1
  have hraw_le_δc : ∀ τ ∈ S_τ, r_c_raw ≤ δ_c τ := by
    intro τ hτ; by_contra hlt; push Not at hlt
    have h1 : δ_c τ < r_c_raw := hlt
    dsimp [r_c_raw] at h1; rw [Finset.lt_fold_min] at h1; exact lt_irrefl _ (h1.2 τ hτ)
  have hr_chart_lt_r1 : r_chart < r_1 := lt_of_lt_of_le hr_chart_lt_raw hraw_le_r1
  have hr_chart_lt_r0 : r_chart < r_0 := lt_trans hr_chart_lt_r1 hr1_lt_r0
  let Tube : ℝ → Set Vec3 := fun r =>
    {q : Vec3 | ∃ (θ : ℝ) (u : Vec2), euclidSqFin 2 u < r ^ 2 ∧ q = Ψ_tube ![θ, u 0, u 1]}
  have hTube_mono : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → Tube r₁ ⊆ Tube r₂ := by
    rintro r₁ r₂ hr₁ hle q ⟨θ, u, hu, hq⟩
    refine ⟨θ, u, lt_of_lt_of_le hu (sq_le_sq.mpr ?_), hq⟩
    rw [abs_of_pos hr₁, abs_of_pos (lt_of_lt_of_le hr₁ hle)]; exact hle
  have hTube_sub_Wtube : Tube r_chart ⊆ W_tube := by
    rintro _ ⟨θ, u, hu, rfl⟩
    have hu_r0 : (u 0) ^ 2 + (u 1) ^ 2 < r_0 ^ 2 := by
      have hsq : r_chart ^ 2 < r_0 ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hr_chart_pos, abs_of_pos hr0_pos]; exact hr_chart_lt_r0)
      unfold euclidSqFin at hu; simp only [Fin.sum_univ_two] at hu; linarith
    exact hΨ₃_maps_Wtube θ (σ u) (hUz0_σ ![θ, u 0, u 1] hu_r0).1
  have hTube_inv : ∀ {r : ℝ}, 0 < r → r ≤ r_chart → ∀ t : ℝ, ∀ q ∈ Tube r, Ψ₃ t q ∈ Tube r := by
    rintro r hr_pos hr_le t _ ⟨θ, u, hu, rfl⟩
    have hz_U : (![θ, u 0, u 1] : Vec3) ∈ U_z0 := by
      change (u 0) ^ 2 + (u 1) ^ 2 < r_0 ^ 2
      have hlt : r < r_0 := lt_of_le_of_lt hr_le hr_chart_lt_r0
      have hsq : r ^ 2 < r_0 ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hr_pos, abs_of_pos hr0_pos]; exact hlt)
      unfold euclidSqFin at hu; simp only [Fin.sum_univ_two] at hu; linarith
    exact ⟨t + θ, u, hu, hΨ_tube_flow t _ hz_U⟩
  -- Local chart witness for every `q ∈ Tube r` (`0 < r ≤ r_chart`)
  have hTube_chart : ∀ {r : ℝ}, 0 < r → r ≤ r_chart → ∀ q ∈ Tube r,
      ∃ (τ_i : Icc (0 : ℝ) (2 * Real.pi)) (W_q : Set Vec3),
        τ_i ∈ S_τ ∧ IsOpen W_q ∧ q ∈ W_q ∧ W_q ⊆ V_qc τ_i ∧
        (∀ y ∈ W_q, ((Ψ_invc τ_i y) 1) ^ 2 + ((Ψ_invc τ_i y) 2) ^ 2 < r ^ 2) ∧
        W_q ⊆ Tube r := by
    rintro r hr_pos hr_le q ⟨θ, u, hu, rfl⟩
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let τ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hτ_Icc : τ ∈ Icc 0 (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · dsimp [τ, k]; linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))]
      · dsimp [τ, k]; linarith [(div_lt_iff₀ Real.two_pi_pos).mp
          (Int.lt_floor_add_one (θ / (2 * Real.pi)))]
    have hzτ_U : (![τ, u 0, u 1] : Vec3) ∈ U_z0 := by
      change (u 0) ^ 2 + (u 1) ^ 2 < r_0 ^ 2
      have hlt : r < r_0 := lt_of_le_of_lt hr_le hr_chart_lt_r0
      have hsq : r ^ 2 < r_0 ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hr_pos, abs_of_pos hr0_pos]; exact hlt)
      unfold euclidSqFin at hu; simp only [Fin.sum_univ_two] at hu; linarith
    have hq_eq : Ψ_tube ![θ, u 0, u 1] = Ψ_tube ![τ, u 0, u 1] := by
      have hsum : θ = τ + (k : ℝ) * (2 * Real.pi) := by dsimp [τ]; ring
      conv_lhs => rw [hsum]
      exact hΨ_tube_zper k _ hzτ_U
    obtain ⟨τ_i, hτi_mem, hτ_in_Ioo⟩ := mem_iUnion₂.mp (hSτ_cov hτ_Icc)
    have hδc_gt : r_chart < δ_c τ_i := lt_of_lt_of_le hr_chart_lt_raw (hraw_le_δc τ_i hτi_mem)
    have hzτ_Vzc : (![τ, u 0, u 1] : Vec3) ∈ V_zc τ_i := by
      apply hball_Vzc τ_i
      rw [mem_ball, dist_eq_norm]
      have hn : ‖(![τ, u 0, u 1] : Vec3) - ![τ_i.1, 0, 0]‖ ≤ δ_c τ_i := by
        rw [pi_norm_le_iff_of_nonneg (hδc_pos τ_i).le]
        intro j; rw [Real.norm_eq_abs]
        fin_cases j
        · change |τ - τ_i.1| ≤ δ_c τ_i
          rw [abs_le]; exact ⟨by linarith [hτ_in_Ioo.1], by linarith [hτ_in_Ioo.2]⟩
        · change |u 0 - 0| ≤ δ_c τ_i
          rw [sub_zero]
          have ha2 : (u 0) ^ 2 ≤ r ^ 2 :=
            le_trans (Finset.single_le_sum (f := fun b : Fin 2 => (u b) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)) hu.le
          have hrt := Real.sqrt_le_sqrt ha2
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_pos.le] at hrt
          linarith
        · change |u 1 - 0| ≤ δ_c τ_i
          rw [sub_zero]
          have ha2 : (u 1) ^ 2 ≤ r ^ 2 :=
            le_trans (Finset.single_le_sum (f := fun b : Fin 2 => (u b) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ 1)) hu.le
          have hrt := Real.sqrt_le_sqrt ha2
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_pos.le] at hrt
          linarith
      exact lt_of_le_of_lt hn (by linarith [hδc_pos τ_i])
    have hq_Vqc : Ψ_tube ![θ, u 0, u 1] ∈ V_qc τ_i := by
      rw [hq_eq]; exact hmaps_c1 τ_i hzτ_Vzc
    let W_q : Set Vec3 :=
      {y ∈ V_qc τ_i | ((Ψ_invc τ_i y) 1) ^ 2 + ((Ψ_invc τ_i y) 2) ^ 2 < r ^ 2}
    have hWq_open : IsOpen W_q :=
      (((hinvc_cd τ_i 1).continuousOn.pow 2).add
        ((hinvc_cd τ_i 2).continuousOn.pow 2)).isOpen_inter_preimage
        (hVqc_open τ_i) (isOpen_lt continuous_id continuous_const)
    have hq_Wq : Ψ_tube ![θ, u 0, u 1] ∈ W_q := by
      refine ⟨hq_Vqc, ?_⟩
      rw [hq_eq, hleft_c τ_i _ hzτ_Vzc]
      unfold euclidSqFin at hu; simpa [Fin.sum_univ_two] using hu
    refine ⟨τ_i, W_q, hτi_mem, hWq_open, hq_Wq, fun _ hy => hy.1, fun _ hy => hy.2, ?_⟩
    intro y hy
    let z_y := Ψ_invc τ_i y
    refine ⟨z_y 0, ![z_y 1, z_y 2], ?_, ?_⟩
    · unfold euclidSqFin; simpa [Fin.sum_univ_two] using hy.2
    · change y = Ψ_tube ![z_y 0, z_y 1, z_y 2]
      have h1 := (hright_c τ_i y hy.1).symm
      have heta : z_y = ![z_y 0, z_y 1, z_y 2] := by ext j; fin_cases j <;> rfl
      rwa [← heta]
  have hTube_open : ∀ {r : ℝ}, 0 < r → r ≤ r_chart → IsOpen (Tube r) := by
    intro r hr_pos hr_le
    rw [isOpen_iff_forall_mem_open]
    intro q hq
    obtain ⟨_, W_q, _, hWq_open, hq_Wq, _, _, hWq_sub⟩ := hTube_chart hr_pos hr_le q hq
    exact ⟨W_q, hWq_sub, hWq_open, hq_Wq⟩
  have hp_Tube : ∀ {r : ℝ}, 0 < r → p ∈ Tube r := by
    intro r hr
    refine ⟨0, 0, ?_, ?_⟩
    · unfold euclidSqFin; simp; positivity
    · dsimp [Ψ_tube]
      have h02 : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
      rw [h02, hσ0, hΨ₃_zero p (Or.inr hp_Wtube)]
  -- Transverse coordinate `u_coord : Vec3 → Vec2` on `Tube r_chart`
  classical
  let u_coord : Vec3 → Vec2 := fun q =>
    if hq : q ∈ Tube r_chart then hq.choose_spec.choose else 0
  have hu_coord_eq : ∀ (θ : ℝ) (u : Vec2), euclidSqFin 2 u < r_chart ^ 2 →
      u_coord (Ψ_tube ![θ, u 0, u 1]) = u := by
    intro θ u hu
    have hmem : Ψ_tube ![θ, u 0, u 1] ∈ Tube r_chart := ⟨θ, u, hu, rfl⟩
    have hd : u_coord (Ψ_tube ![θ, u 0, u 1]) = hmem.choose_spec.choose := by
      dsimp only [u_coord]
      exact dite_eq_left_of_eq_true (eq_true hmem)
    rw [hd]
    have hspec := hmem.choose_spec.choose_spec
    have hr_sq : r_chart ^ 2 ≤ r_1 ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hr_chart_pos, abs_of_pos hr1_pos]; exact hr_chart_lt_r1.le)
    exact htrans_unique hmem.choose θ hmem.choose_spec.choose u
      (le_trans hspec.1.le hr_sq) (le_trans hu.le hr_sq) hspec.2.symm
  have hu_coord_inv : ∀ t : ℝ, ∀ q ∈ Tube r_chart, u_coord (Ψ₃ t q) = u_coord q := by
    rintro t _ ⟨θ, u, hu, rfl⟩
    have hz_U : (![θ, u 0, u 1] : Vec3) ∈ U_z0 := by
      change (u 0) ^ 2 + (u 1) ^ 2 < r_0 ^ 2
      have hsq : r_chart ^ 2 < r_0 ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hr_chart_pos, abs_of_pos hr0_pos]; exact hr_chart_lt_r0)
      unfold euclidSqFin at hu; simp only [Fin.sum_univ_two] at hu; linarith
    rw [hΨ_tube_flow t _ hz_U]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [hu_coord_eq (t + θ) u hu, hu_coord_eq θ u hu]
  have hu_coord_cd : ∀ a : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => u_coord q a) (Tube r_chart) := by
    intro a q hq
    obtain ⟨τ_i, W_q, _, hWq_open, hq_Wq, hWq_Vqc, hWq_sq, _⟩ :=
      hTube_chart hr_chart_pos le_rfl q hq
    have hev : (fun y => u_coord y a) =ᶠ[𝓝 q]
        fun y => (![(Ψ_invc τ_i y) 1, (Ψ_invc τ_i y) 2] : Vec2) a := by
      filter_upwards [hWq_open.mem_nhds hq_Wq] with y hy
      let z_y := Ψ_invc τ_i y
      have hy_eq : y = Ψ_tube ![z_y 0, z_y 1, z_y 2] := by
        have h1 := (hright_c τ_i y (hWq_Vqc hy)).symm
        have heta : z_y = ![z_y 0, z_y 1, z_y 2] := by ext j; fin_cases j <;> rfl
        rwa [← heta]
      have hu_lt : euclidSqFin 2 (![z_y 1, z_y 2] : Vec2) < r_chart ^ 2 := by
        unfold euclidSqFin; simpa [Fin.sum_univ_two] using hWq_sq y hy
      conv_lhs => rw [hy_eq]
      have huc := hu_coord_eq (z_y 0) ![z_y 1, z_y 2] hu_lt
      simpa using congr_fun huc a
    have hca_inv : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y => (![(Ψ_invc τ_i y) 1, (Ψ_invc τ_i y) 2] : Vec2) a) q := by
      fin_cases a
      · exact (hinvc_cd τ_i 1).contDiffAt ((hVqc_open τ_i).mem_nhds (hWq_Vqc hq_Wq))
      · exact (hinvc_cd τ_i 2).contDiffAt ((hVqc_open τ_i).mem_nhds (hWq_Vqc hq_Wq))
    exact (hca_inv.congr_of_eventuallyEq hev).contDiffWithinAt
  have hu_coord_p : u_coord p = 0 := by
    have hp_eq : p = Ψ_tube ![0, 0, 0] := by
      dsimp [Ψ_tube]
      have h02 : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
      rw [h02, hσ0, hΨ₃_zero p (Or.inr hp_Wtube)]
    conv_lhs => rw [hp_eq]
    exact hu_coord_eq 0 0 (by unfold euclidSqFin; simp; positivity)
  have hu_coord_Vf : ∀ q ∈ Tube r_chart, σ (u_coord q) ∈ W_tube ∩ V_f := by
    rintro _ ⟨θ, u, hu, rfl⟩
    rw [hu_coord_eq θ u hu]
    apply hσ_ball_sub
    exact le_trans hu.le (sq_le_sq.mpr (by
      rw [abs_of_pos hr_chart_pos, abs_of_pos hr0_pos]; exact hr_chart_lt_r0.le))
  exact ⟨r_0, r_chart, u_coord, hr0_pos, hr_chart_pos, hr_chart_lt_r0, hσ_ball_sub,
    hΨ_tube_cd, hΨ_tube_zper, hΨ₃_deriv_θ,
    fun hr1 hr2 => hTube_mono hr1 hr2, hTube_sub_Wtube,
    fun hr1 hr2 => hTube_inv hr1 hr2,
    fun hr1 hr2 => hTube_open hr1 hr2,
    fun hr => hp_Tube hr,
    hu_coord_eq, hu_coord_inv, hu_coord_cd, hu_coord_p, hu_coord_Vf⟩

/-- **Step 2 of Radu Proposition 4.9** (`arXiv:2609.23872v3`, page 45, eqs. `(4.74)–(4.76)`): when the `2π`-periodic
spatial orbit `θ ↦ Ψ₃ θ p` of `Z₃_ext` through `p ∈ frontier H ∩ S.openErgoregion3` is simple
(`¬ ∃ θ ∈ Ioo 0 (2 * Real.pi), Ψ₃ θ p = p`), the `Ψ₃`-invariant modification `f_inv` of `f₃`
off the transverse disk `σ(u) = p + u₀ E₀ + u₁ E₁` plus a small transverse quadratic term
`δ |u_coord|²` yields an invariant strictly `T`-null-convex excision neighborhood `U_lt` around
`K_γ`, contradicting Zorn maximality via `maximal_ext_excision_contradiction4`. -/
private lemma maximal_ext_no_support_of_simple_spatial_orbit4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    (hmax : ∀ {H' : Set Vec3} {Z' : VecField4} {Φ' : ℝ → Vec4 → Vec4},
      IsMaximalFamilyExt4 S P ε₀ H' Z' Φ' →
      H' ⊆ H →
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H), Z' x = Z x) →
      H' = H)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    {V_f : Set Vec3} {f₃ : Vec3 → ℝ}
    (hVf_open : IsOpen V_f) (hp_Vf : p ∈ V_f)
    (hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ V_f) (hf₃_p : f₃ p = 0)
    (hf₃_H : ∀ q ∈ V_f ∩ H, 0 ≤ f₃ q)
    (hgrad_ne : ∃ i : Fin 3, pderiv3 i f₃ p ≠ 0)
    (hf₃_hess : ∀ u : Vec3, u ≠ 0 → dirDeriv3 f₃ p u = 0 →
      quadForm3 (quotientMetric3 S p) u = 0 →
      covHessian3 (quotientMetric3 S) f₃ p u u < 0)
    {O W_tube : Set Vec3} {Z_ext : VecField4} {Φ_ext : ℝ → Vec4 → Vec4}
    (hO_erg : O ⊆ S.openErgoregion3) (hO_sdiff : O \ H = O ∩ extDomain3 S P H)
    (hWtube_open : IsOpen W_tube) (hWtube_O : W_tube ⊆ O) (hp_Wtube : p ∈ W_tube)
    (hadm_ext : IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext)
    (hΦext_Wtube : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube,
      Φ_ext θ x ∈ stationaryCylinder4 W_tube)
    (hag_W : ∀ x ∈ stationaryCylinder4 (extDomain3 S P H),
      Z_ext x = Z x ∧ ∀ θ : ℝ, Φ_ext θ x = Φ θ x)
    (hΨ₃_pres_H : ∀ θ : ℝ, ∀ q ∈ W_tube,
      spatialProj4 (Φ_ext θ (spacetimePoint4 0 q)) ∈ H ↔ q ∈ H)
    (h_simple : ¬ ∃ θ ∈ Ioo 0 (2 * Real.pi),
      spatialProj4 (Φ_ext θ (spacetimePoint4 0 p)) = p) :
    False := by
  let h : Sym2Field3 := quotientMetric3 S
  let Z₃_ext : VecField3 := fun q => spatialProj4 (Z_ext (spacetimePoint4 0 q))
  let ρ_ext : Vec3 → ℝ := fun q =>
    Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 q))
  let Ψ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ_ext θ (spacetimePoint4 0 q))
  have hWtube_erg : W_tube ⊆ S.openErgoregion3 := hWtube_O.trans hO_erg
  obtain ⟨hρ_pos, hZ_norm, hcov_p, hZf0, hd2_nn, E, hE_orthZ, hE_gram, hE0_dd, hE1_dd, hB_unit⟩ :=
    exists_aligned_orth_frame_at_p hfam hp hVf_open hp_Vf hf₃_cd hf₃_p hf₃_H hgrad_ne
      hO_erg hWtube_O hp_Wtube hadm_ext hΦext_Wtube hΨ₃_pres_H
  obtain ⟨hΨ₃_cd, hΨ₃_zero, _, hΨ₃_add, _, hΨ₃_iso, _⟩ :=
    spatial_flow_pullbackMetric3_and_jac_bound S hadm_ext.W_open
      (hadm_ext.W_sub_Q.trans S.Q_sub_Ω₃) hadm_ext.periodic_flow.toIsPeriodicKillingFlow4
  change (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec3 => Ψ₃ x.1 x.2 i)
    (Set.univ ×ˢ (extDomain3 S P H ∪ W_tube))) at hΨ₃_cd
  change (∀ q ∈ extDomain3 S P H ∪ W_tube, Ψ₃ 0 q = q) at hΨ₃_zero
  change (∀ t₁ t₂ : ℝ, ∀ q ∈ extDomain3 S P H ∪ W_tube,
    Ψ₃ (t₁ + t₂) q = Ψ₃ t₁ (Ψ₃ t₂ q)) at hΨ₃_add
  change (∀ t : ℝ, ∀ q ∈ extDomain3 S P H ∪ W_tube,
    pullbackMetric3 h (Ψ₃ t) q = h q) at hΨ₃_iso
  have hΨ₃_maps_Wtube : ∀ t : ℝ, ∀ q ∈ W_tube, Ψ₃ t q ∈ W_tube := fun t q hq =>
    hΦext_Wtube t (spacetimePoint4 0 q)
      ((mem_stationaryCylinder4_spacetimePoint4 W_tube 0 q).mpr hq)
  have hΨ₃_t_cd : ∀ (t : ℝ) (i : Fin 3),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ₃ t q i) W_tube := fun t i =>
    (hΨ₃_cd i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hq => ⟨trivial, Or.inr hq⟩)
  have hΨ₃_det_unit : ∀ t : ℝ, ∀ q ∈ W_tube, IsUnit (jacMatrix3 (Ψ₃ t) q).det := by
    intro t q hq
    have hqt : Ψ₃ t q ∈ W_tube := hΨ₃_maps_Wtube t q hq
    have hev_id : (fun w => Ψ₃ (-t) (Ψ₃ t w)) =ᶠ[𝓝 q] id := by
      filter_upwards [hWtube_open.mem_nhds hq] with w hw
      rw [← hΨ₃_add (-t) t w (Or.inr hw), neg_add_cancel, hΨ₃_zero w (Or.inr hw)]; rfl
    have hjac_mul : jacMatrix3 (Ψ₃ (-t)) (Ψ₃ t q) * jacMatrix3 (Ψ₃ t) q = 1 := by
      ext i j
      have hp1 : pderiv3 j (fun w => Ψ₃ (-t) (Ψ₃ t w) i) q = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
        have hid_ev : (fun w => Ψ₃ (-t) (Ψ₃ t w) i) =ᶠ[𝓝 q] fun w => w i :=
          hev_id.mono fun w hw => congr_fun hw i
        rw [pderiv3_eq_of_eventuallyEq hid_ev j]
        unfold pderiv3
        have hpr := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
          (x := q)).fderiv
        change fderiv ℝ (fun w : Vec3 => w i) q = _ at hpr
        rw [hpr]
        simp [basisVec3, Matrix.one_apply]
      have hp2 : pderiv3 j (fun w => Ψ₃ (-t) (Ψ₃ t w) i) q =
          (jacMatrix3 (Ψ₃ (-t)) (Ψ₃ t q) * jacMatrix3 (Ψ₃ t) q) i j := by
        have hc := pderiv3_comp_vec3
          (((hΨ₃_t_cd (-t) i).contDiffAt (hWtube_open.mem_nhds hqt)).of_le (by simp)
            |>.differentiableAt one_ne_zero)
          (fun k => (((hΨ₃_t_cd t k).contDiffAt (hWtube_open.mem_nhds hq)).of_le (by simp)
            |>.differentiableAt one_ne_zero)) j
        rw [hc]
        simp only [jacMatrix3, Matrix.mul_apply, Matrix.of_apply, mul_comm]
      exact hp2.symm.trans hp1
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have hd := congr_arg Matrix.det hjac_mul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  let σ : Vec2 → Vec3 := fun u => p + u 0 • E 0 + u 1 • E 1
  have hσ_cd : ContDiff ℝ (⊤ : ℕ∞) σ :=
    contDiff_pi.mpr fun i =>
      (contDiff_const.add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).mul
          contDiff_const)).add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).mul
          contDiff_const)
  have hσ0 : σ 0 = p := by dsimp [σ]; simp
  have hσ_pd : ∀ a : Fin 2, ∀ i : Fin 3, pderiv2 a (fun u => σ u i) 0 = E a i := by
    intro a i
    let L : Vec2 →L[ℝ] ℝ :=
      (E 0 i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) +
      (E 1 i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
    have hfn : (fun u : Vec2 => σ u i) = fun u : Vec2 => p i + L u := by
      ext u; simp [σ, L]; ring
    have hhd : HasFDerivAt (fun u : Vec2 => σ u i) L 0 := by
      rw [hfn]; exact (L.hasFDerivAt (x := 0)).const_add (p i)
    unfold pderiv2; rw [hhd.fderiv]
    fin_cases a <;> simp [L, basisVec2]
  let Ψ_tube : Vec3 → Vec3 := fun z => Ψ₃ (z 0) (σ ![z 1, z 2])
  let Tube : ℝ → Set Vec3 := fun r =>
    {q : Vec3 | ∃ (θ : ℝ) (u : Vec2), euclidSqFin 2 u < r ^ 2 ∧ q = Ψ_tube ![θ, u 0, u 1]}
  obtain ⟨r_0, r_chart, u_coord, hr0_pos, hr_chart_pos, hr_chart_lt_r0, hσ_ball_sub,
    hΨ_tube_cd, hΨ_tube_zper, hΨ₃_deriv_θ, hTube_mono, hTube_sub_Wtube, hTube_inv,
    hTube_open, hp_Tube, hu_coord_eq, hu_coord_inv, hu_coord_cd, hu_coord_p, hu_coord_Vf⟩ :=
    exists_simple_spatial_orbit_transverse_coord4 hVf_open hp_Vf hWtube_open hp_Wtube
      hadm_ext hΦext_Wtube h_simple E hB_unit
  change (∀ q ∈ W_tube, ∀ (s : ℝ) (i : Fin 3),
    HasDerivAt (fun τ => Ψ₃ τ q i) (Z₃_ext (Ψ₃ s q) i) s) at hΨ₃_deriv_θ
  change (∀ (θ : ℝ) (u : Vec2), euclidSqFin 2 u < r_chart ^ 2 →
    u_coord (Ψ_tube ![θ, u 0, u 1]) = u) at hu_coord_eq
  let U_z0 : Set Vec3 := {z : Vec3 | (z 1) ^ 2 + (z 2) ^ 2 < r_0 ^ 2}
  -- Invariant modification `f_inv` and perturbed function `f_δ`
  let f_inv : Vec3 → ℝ := fun q => f₃ (σ (u_coord q))
  have hfinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_inv (Tube r_chart) :=
    hf₃_cd.comp (hσ_cd.contDiffOn.comp (contDiffOn_pi.mpr hu_coord_cd)
      (Set.mapsTo_univ _ _)) (fun q hq => (hu_coord_Vf q hq).2)
  have hfinv_inv : ∀ t : ℝ, ∀ q ∈ Tube r_chart, f_inv (Ψ₃ t q) = f_inv q := by
    intro t q hq; dsimp [f_inv]; rw [hu_coord_inv t q hq]
  have hfinv_Z : ∀ q ∈ Tube r_chart, dirDeriv3 f_inv q (Z₃_ext q) = 0 := by
    intro q hq
    have hq_W : q ∈ W_tube := hTube_sub_Wtube hq
    have hfd : DifferentiableAt ℝ f_inv (Ψ₃ 0 q) := by
      rw [hΨ₃_zero q (Or.inr hq_W)]
      exact ((hfinv_cd.contDiffAt
        ((hTube_open hr_chart_pos le_rfl).mem_nhds hq)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hc := hasDerivAt_comp_vec3 hfd (hΨ₃_deriv_θ q hq_W 0)
    rw [hΨ₃_zero q (Or.inr hq_W)] at hc
    have hconst : (fun τ : ℝ => f_inv (Ψ₃ τ q)) = fun _ : ℝ => f_inv q := by
      ext τ; exact hfinv_inv τ q hq
    rw [hconst] at hc
    exact (hasDerivAt_const (0 : ℝ) (f_inv q)).unique hc |>.symm
  have hfinv_slice : ∀ᶠ u : Vec2 in 𝓝 0, f_inv (σ u) = f₃ (σ u) := by
    have hball_u : {u : Vec2 | euclidSqFin 2 u < r_chart ^ 2} ∈ 𝓝 (0 : Vec2) :=
      (isOpen_lt (continuous_finsetSum Finset.univ fun a _ => (continuous_apply a).pow 2)
        continuous_const).mem_nhds
        (show euclidSqFin 2 (0 : Vec2) < r_chart ^ 2 by unfold euclidSqFin; simp; positivity)
    filter_upwards [hball_u] with u hu
    have hσ_eq : σ u = Ψ_tube ![0, u 0, u 1] := by
      dsimp [Ψ_tube]
      have hu_eta : (![u 0, u 1] : Vec2) = u := by ext a; fin_cases a <;> rfl
      rw [hu_eta, hΨ₃_zero (σ u) (Or.inr (hσ_ball_sub u (le_trans hu.le (sq_le_sq.mpr (by
        rw [abs_of_pos hr_chart_pos, abs_of_pos hr0_pos]; exact hr_chart_lt_r0.le)))).1)]
    dsimp [f_inv]; conv_lhs => rw [hσ_eq]; rw [hu_coord_eq 0 u hu]
  have hZ₃_cd_W : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Z₃_ext q i) W_tube := fun i =>
    (hadm_ext.periodic_flow.killing.smooth i.succ).comp
      (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq))
  have hψp_hd_all : ∀ s : ℝ, ∀ i : Fin 3,
      HasDerivAt (fun τ => Ψ₃ τ p i) (Z₃_ext (Ψ₃ s p) i) s := hΨ₃_deriv_θ p hp_Wtube
  have hdψ_hd0 : ∀ i : Fin 3,
      HasDerivAt (fun r => Z₃_ext (Ψ₃ r p) i) (dirDeriv3 (fun q => Z₃_ext q i) p (Z₃_ext p)) 0 := by
    intro i
    have hZd : DifferentiableAt ℝ (fun q => Z₃_ext q i) (Ψ₃ 0 p) := by
      rw [hΨ₃_zero p (Or.inr hp_Wtube)]
      exact (((hZ₃_cd_W i).contDiffAt (hWtube_open.mem_nhds hp_Wtube)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc := hasDerivAt_comp_vec3 hZd (hψp_hd_all 0)
    rwa [hΨ₃_zero p (Or.inr hp_Wtube)] at hc
  obtain ⟨hfinv_pderiv, hfinv_hess⟩ :=
    null_hessian_invariant_modification3
      (h := h) (Z₃ := Z₃_ext) (ρ := ρ_ext) (p := p)
      (by filter_upwards [S.isOpen_openErgoregion3.mem_nhds hp.2] with q hq
          exact (isLorentzianMatrix3_quotientMetric3 S hq).symm)
      hρ_pos hZ_norm
      (fun i => (((hZ₃_cd_W i).contDiffAt (hWtube_open.mem_nhds hp_Wtube)).of_le
        (by simp)).differentiableAt one_ne_zero)
      hcov_p hE_orthZ hE_gram
      (ψ := fun r => Ψ₃ r p) (dψ := fun r => Z₃_ext (Ψ₃ r p))
      (hΨ₃_zero p (Or.inr hp_Wtube))
      (Filter.Eventually.of_forall hψp_hd_all)
      (Filter.Eventually.of_forall fun _ => rfl)
      hdψ_hd0
      ((hf₃_cd.contDiffAt (hVf_open.mem_nhds hp_Vf)).of_le (by simp))
      ((hfinv_cd.contDiffAt
        ((hTube_open hr_chart_pos le_rfl).mem_nhds (hp_Tube hr_chart_pos))).of_le (by simp))
      hZf0 hd2_nn hf₃_hess
      (by filter_upwards [(hTube_open hr_chart_pos le_rfl).mem_nhds (hp_Tube hr_chart_pos)]
            with q hq; exact hfinv_Z q hq)
      (hσ_cd.contDiffAt.of_le (by simp)) hσ0 hσ_pd hfinv_slice
  -- Transverse quadratic perturbation `N_sq q = euclidSqFin 2 (u_coord q)`
  let N_sq : Vec3 → ℝ := fun q => (u_coord q 0) ^ 2 + (u_coord q 1) ^ 2
  have hNsq_eq : ∀ q : Vec3, N_sq q = euclidSqFin 2 (u_coord q) := by
    intro q; dsimp [N_sq]; unfold euclidSqFin; simp [Fin.sum_univ_two]
  have hNsq_cd : ContDiffOn ℝ (⊤ : ℕ∞) N_sq (Tube r_chart) :=
    ((hu_coord_cd 0).pow 2).add ((hu_coord_cd 1).pow 2)
  have hNsq_p : N_sq p = 0 := by dsimp [N_sq]; rw [hu_coord_p]; simp
  have hNsq_pderiv_p : ∀ k : Fin 3, pderiv3 k N_sq p = 0 := by
    intro k
    have hd0 : DifferentiableAt ℝ (fun q => u_coord q 0) p :=
      (((hu_coord_cd 0).contDiffAt
        ((hTube_open hr_chart_pos le_rfl).mem_nhds (hp_Tube hr_chart_pos))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd1 : DifferentiableAt ℝ (fun q => u_coord q 1) p :=
      (((hu_coord_cd 1).contDiffAt
        ((hTube_open hr_chart_pos le_rfl).mem_nhds (hp_Tube hr_chart_pos))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hfn : N_sq =
        ((fun q => u_coord q 0) * (fun q => u_coord q 0)) +
        ((fun q => u_coord q 1) * (fun q => u_coord q 1)) := by
      ext q; dsimp [N_sq]; ring
    have hhf := (hd0.hasFDerivAt.mul hd0.hasFDerivAt).add
      (hd1.hasFDerivAt.mul hd1.hasFDerivAt)
    rw [← hfn] at hhf
    unfold pderiv3; rw [hhf.fderiv, hu_coord_p]; simp
  obtain ⟨δ, hδ_pos, hδ_cone_neg⟩ :=
    exists_pos_perturbation_cone_neg3
      (L := fun i => pderiv3 i f_inv p)
      (Q := fun i j => h p i j)
      (H₀ := fun a b =>
        pderiv3 a (pderiv3 b f_inv) p - ∑ d : Fin 3, christoffel3 h p d a b * pderiv3 d f_inv p)
      (H₁ := fun a b =>
        pderiv3 a (pderiv3 b N_sq) p - ∑ d : Fin 3, christoffel3 h p d a b * pderiv3 d N_sq p)
      hfinv_hess
  let f_δ : Vec3 → ℝ := fun q => f_inv q + δ * N_sq q
  have hfδ_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_δ (Tube r_chart) :=
    hfinv_cd.add (contDiffOn_const.mul hNsq_cd)
  have hfδ_inv : ∀ t : ℝ, ∀ q ∈ Tube r_chart, f_δ (Ψ₃ t q) = f_δ q := by
    intro t q hq; dsimp [f_δ]; rw [hfinv_inv t q hq, hNsq_eq, hNsq_eq, hu_coord_inv t q hq]
  have hfδ_p : f_δ p = 0 := by
    dsimp [f_δ, f_inv]; rw [hu_coord_p, hσ0, hf₃_p, hNsq_p]; ring
  have hTube_nhds_p : Tube r_chart ∈ 𝓝 p :=
    (hTube_open hr_chart_pos le_rfl).mem_nhds (hp_Tube hr_chart_pos)
  have hfδ_pderiv_ev : ∀ b : Fin 3,
      pderiv3 b f_δ =ᶠ[𝓝 p] fun q => pderiv3 b f_inv q + δ * pderiv3 b N_sq q := by
    intro b
    filter_upwards [hTube_nhds_p] with q hq
    have hd_inv : DifferentiableAt ℝ f_inv q :=
      ((hfinv_cd.contDiffAt ((hTube_open hr_chart_pos le_rfl).mem_nhds hq)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_N : DifferentiableAt ℝ N_sq q :=
      ((hNsq_cd.contDiffAt ((hTube_open hr_chart_pos le_rfl).mem_nhds hq)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hhf : HasFDerivAt f_δ _ q := hd_inv.hasFDerivAt.add (hd_N.hasFDerivAt.const_mul δ)
    unfold pderiv3
    rw [hhf.fderiv]
    simp
  have hfδ_pderiv_p : ∀ b : Fin 3, pderiv3 b f_δ p = pderiv3 b f_inv p := by
    intro b
    rw [(hfδ_pderiv_ev b).self_of_nhds]
    dsimp only []
    rw [hNsq_pderiv_p b, mul_zero, add_zero]
  have hfδ_pp_p : ∀ a b : Fin 3,
      pderiv3 a (pderiv3 b f_δ) p =
        pderiv3 a (pderiv3 b f_inv) p + δ * pderiv3 a (pderiv3 b N_sq) p := by
    intro a b
    rw [pderiv3_eq_of_eventuallyEq (hfδ_pderiv_ev b) a]
    have hp_inv_d : DifferentiableAt ℝ (pderiv3 b f_inv) p :=
      (((contDiffOn_pderiv3_top b (hTube_open hr_chart_pos le_rfl) hfinv_cd).contDiffAt
        hTube_nhds_p).of_le (by simp)).differentiableAt one_ne_zero
    have hp_N_d : DifferentiableAt ℝ (pderiv3 b N_sq) p :=
      (((contDiffOn_pderiv3_top b (hTube_open hr_chart_pos le_rfl) hNsq_cd).contDiffAt
        hTube_nhds_p).of_le (by simp)).differentiableAt one_ne_zero
    have hhf : HasFDerivAt (fun q => pderiv3 b f_inv q + δ * pderiv3 b N_sq q) _ p :=
      hp_inv_d.hasFDerivAt.add (hp_N_d.hasFDerivAt.const_mul δ)
    change (fderiv ℝ (fun q => pderiv3 b f_inv q + δ * pderiv3 b N_sq q) p) (basisVec3 a) = _
    rw [hhf.fderiv]
    simp [pderiv3]
  have hfδ_grad_p : ∃ i : Fin 3, pderiv3 i f_δ p ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hgrad_ne
    exact ⟨i₀, by rw [hfδ_pderiv_p i₀, hfinv_pderiv i₀]; exact hi₀⟩
  have hfδ_hess_p : ∀ u : Vec3, u ≠ 0 → dirDeriv3 f_δ p u = 0 →
      quadForm3 (h p) u = 0 → covHessian3 h f_δ p u u < 0 := by
    intro u hu_ne hdu hqu
    have hdu' : (∑ i : Fin 3, u i * pderiv3 i f_inv p) = 0 := by
      unfold dirDeriv3 at hdu; simp_rw [hfδ_pderiv_p] at hdu; exact hdu
    have hneg := hδ_cone_neg u hu_ne hdu' hqu
    have hhess_eq : covHessian3 h f_δ p u u =
        ∑ a : Fin 3, ∑ b : Fin 3,
          ((pderiv3 a (pderiv3 b f_inv) p -
              ∑ d : Fin 3, christoffel3 h p d a b * pderiv3 d f_inv p) +
           δ * (pderiv3 a (pderiv3 b N_sq) p -
              ∑ d : Fin 3, christoffel3 h p d a b * pderiv3 d N_sq p)) * u a * u b := by
      unfold covHessian3
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hfδ_pp_p a b]
      simp_rw [hfδ_pderiv_p, hNsq_pderiv_p, mul_zero, Finset.sum_const_zero, sub_zero]
      ring
    rwa [hhess_eq]
  -- Apply `eventually_strict_h_null_convex3` around `p` and select thin radius `r_2`
  obtain ⟨r_c, hr_c_pos, hBc_Tube, hBc_conv⟩ :=
    eventually_strict_h_null_convex3 S (hTube_open hr_chart_pos le_rfl)
      (hTube_sub_Wtube.trans hWtube_erg) hfδ_cd (hp_Tube hr_chart_pos) hfδ_grad_p hfδ_hess_p
  let g_slice : Vec2 → ℝ := fun u => f₃ (σ u) + δ * ((u 0) ^ 2 + (u 1) ^ 2)
  let U_u : Set Vec2 := {u : Vec2 | euclidSqFin 2 u < r_chart ^ 2}
  have hUu_open : IsOpen U_u :=
    isOpen_lt (continuous_finsetSum Finset.univ fun a _ => (continuous_apply a).pow 2)
      continuous_const
  have h0_Uu : (0 : Vec2) ∈ U_u := by
    show euclidSqFin 2 (0 : Vec2) < r_chart ^ 2; unfold euclidSqFin; simp; positivity
  have hg_slice_cd : ContDiffOn ℝ (⊤ : ℕ∞) g_slice U_u :=
    (hf₃_cd.comp hσ_cd.contDiffOn fun u hu => (hσ_ball_sub u (le_trans hu.le (sq_le_sq.mpr (by
      rw [abs_of_pos hr_chart_pos, abs_of_pos hr0_pos]; exact hr_chart_lt_r0.le)))).2).add
      (contDiffOn_const.mul
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).contDiffOn.pow 2).add
         (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).contDiffOn.pow 2)))
  let c_d : ℝ := -dirDeriv3 f₃ p (E 0)
  have hcd_pos : 0 < c_d := neg_pos.mpr hE0_dd
  have hpd0_slice_0 : pderiv2 0 g_slice 0 = -c_d := by
    have hcurv : (fun s : ℝ => g_slice (s • basisVec2 0)) =
        fun s : ℝ => f₃ (p + s • E 0) + δ * s ^ 2 := by
      ext s; dsimp [g_slice, σ]; simp [basisVec2]
    have hgd : DifferentiableAt ℝ g_slice 0 :=
      ((hg_slice_cd.contDiffAt (hUu_open.mem_nhds h0_Uu)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hlin_hd : HasDerivAt (fun s : ℝ => s • basisVec2 0) (basisVec2 0) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (basisVec2 0)
    have h0_pt : (0 : ℝ) • basisVec2 0 = (0 : Vec2) := by simp
    have hc1 : HasDerivAt (fun s : ℝ => g_slice (s • basisVec2 0)) (pderiv2 0 g_slice 0) 0 := by
      have hfd_g : HasFDerivAt g_slice (fderiv ℝ g_slice 0) ((0 : ℝ) • basisVec2 0) := by
        rw [h0_pt]; exact hgd.hasFDerivAt
      exact hfd_g.comp_hasDerivAt (0 : ℝ) hlin_hd
    have hfd : DifferentiableAt ℝ f₃ (p + (0 : ℝ) • E 0) := by
      have : p + (0 : ℝ) • E 0 = p := by simp
      rw [this]
      exact ((hf₃_cd.contDiffAt (hVf_open.mem_nhds hp_Vf)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hlin3 : ∀ k : Fin 3, HasDerivAt (fun s : ℝ => (p + s • E 0) k) (E 0 k) 0 := fun k => by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (E 0 k)).const_add (p k)
    have hc2 : HasDerivAt (fun s : ℝ => f₃ (p + s • E 0) + δ * s ^ 2)
        (dirDeriv3 f₃ p (E 0) + 0) 0 := by
      have h1 := hasDerivAt_comp_vec3 hfd hlin3
      have h03 : p + (0 : ℝ) • E 0 = p := by simp
      rw [h03] at h1
      have h2 : HasDerivAt (fun s : ℝ => δ * s ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul δ)
      exact h1.add h2
    rw [hcurv] at hc1
    have heq := hc1.unique hc2
    dsimp [c_d]; linarith
  have hpd0_cont : ContinuousOn (pderiv2 0 g_slice) U_u :=
    (contDiffOn_pderiv2_top 0 hUu_open hg_slice_cd).continuousOn
  obtain ⟨r_sl1, hr_sl1_pos, hr_sl1_prop⟩ := Metric.eventually_nhds_iff.mp
    ((hpd0_cont.continuousAt (hUu_open.mem_nhds h0_Uu)).eventually
      (isOpen_lt continuous_id continuous_const |>.mem_nhds
        (show pderiv2 0 g_slice 0 < -c_d / 2 by rw [hpd0_slice_0]; linarith)))
  obtain ⟨r_sl2, hr_sl2_pos, hr_sl2_prop⟩ := Metric.isOpen_iff.mp
    ((isOpen_euclidBall3 p r_c).preimage hσ_cd.continuous) 0
    (by change σ 0 ∈ euclidBall3 p r_c; rw [hσ0]; exact ⟨hr_c_pos, by unfold euclidSqFin; simp; positivity⟩)
  let r_2 : ℝ := min (r_chart / 2) (min (r_sl1 / 2) (r_sl2 / 2))
  have hr2_pos : 0 < r_2 := lt_min (half_pos hr_chart_pos)
    (lt_min (half_pos hr_sl1_pos) (half_pos hr_sl2_pos))
  have hr2_lt_chart : r_2 < r_chart := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_chart_pos)
  have hr2_props : ∀ u : Vec2, euclidSqFin 2 u ≤ r_2 ^ 2 →
      u ∈ U_u ∧ σ u ∈ euclidBall3 p r_c ∧ pderiv2 0 g_slice u ≤ -c_d / 2 := by
    intro u hu
    have hnorm_u : ‖u‖ ≤ r_2 := by
      rw [pi_norm_le_iff_of_nonneg hr2_pos.le]
      intro a; rw [Real.norm_eq_abs]
      have ha2 : (u a) ^ 2 ≤ r_2 ^ 2 :=
        le_trans (Finset.single_le_sum (f := fun b : Fin 2 => (u b) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hu
      have hrt := Real.sqrt_le_sqrt ha2
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr2_pos.le] at hrt
    refine ⟨?_, ?_, ?_⟩
    · show euclidSqFin 2 u < r_chart ^ 2
      exact lt_of_le_of_lt hu (sq_lt_sq.mpr (by
        rw [abs_of_pos hr2_pos, abs_of_pos hr_chart_pos]; exact hr2_lt_chart))
    · apply hr_sl2_prop
      rw [mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hnorm_u
        (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hr_sl2_pos))
    · have hlt : pderiv2 0 g_slice u < -c_d / 2 := hr_sl1_prop (by
        rw [dist_zero_right]
        exact lt_of_le_of_lt hnorm_u
          (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr_sl1_pos)))
      exact hlt.le
  -- Tube `V = Tube r_2`: verify strict `h`-null convexity of `f_δ` everywhere on `V`
  let V : Set Vec3 := Tube r_2
  have hV_sub_chart : V ⊆ Tube r_chart := hTube_mono hr2_pos hr2_lt_chart.le
  have hV_open : IsOpen V := hTube_open hr2_pos hr2_lt_chart.le
  have hV_sub_Wtube : V ⊆ W_tube := hV_sub_chart.trans hTube_sub_Wtube
  have hV_erg : V ⊆ S.openErgoregion3 := hV_sub_Wtube.trans hWtube_erg
  have hV_inv : ∀ t : ℝ, ∀ q ∈ V, Ψ₃ t q ∈ V := hTube_inv hr2_pos hr2_lt_chart.le
  have hfδ_V_conv : ∀ q ∈ V,
      (∃ i : Fin 3, pderiv3 i f_δ q ≠ 0) ∧
      (∀ u : Vec3, u ≠ 0 → dirDeriv3 f_δ q u = 0 →
        quadForm3 (h q) u = 0 → covHessian3 h f_δ q u u < 0) := by
    rintro _ ⟨θ, u_pt, hu_pt, rfl⟩
    have ⟨hu_Uu, hσ_Bc, _⟩ := hr2_props u_pt hu_pt.le
    obtain ⟨hgrad_σ, hhess_σ⟩ := hBc_conv (σ u_pt) hσ_Bc
    let z₀ : Vec3 := σ u_pt
    let q₀ : Vec3 := Ψ₃ θ z₀
    change (∃ i : Fin 3, pderiv3 i f_δ q₀ ≠ 0) ∧ _
    have hz₀_W : z₀ ∈ W_tube := hTube_sub_Wtube (hBc_Tube hσ_Bc)
    have hq₀_V : q₀ ∈ V := ⟨θ, u_pt, hu_pt, rfl⟩
    have hq₀_W : q₀ ∈ W_tube := hV_sub_Wtube hq₀_V
    have hJ_unit : IsUnit (jacMatrix3 (Ψ₃ θ) z₀).det := hΨ₃_det_unit θ z₀ hz₀_W
    let J : Matrix (Fin 3) (Fin 3) ℝ := jacMatrix3 (Ψ₃ θ) z₀
    have hJ_inv_mul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_unit
    have hJ_mul_inv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_unit
    have hfδ_comp_ev : (fun w => f_δ (Ψ₃ θ w)) =ᶠ[𝓝 z₀] f_δ := by
      filter_upwards [(hTube_open hr_chart_pos le_rfl).mem_nhds (hBc_Tube hσ_Bc)] with w hw
      exact hfδ_inv θ w hw
    have hp_comp : ∀ b : Fin 3, pderiv3 b f_δ z₀ = ∑ j : Fin 3, J j b * pderiv3 j f_δ q₀ := by
      intro b
      rw [← pderiv3_eq_of_eventuallyEq hfδ_comp_ev b]
      exact pderiv3_comp_vec3
        (((hfδ_cd.contDiffAt ((hTube_open hr_chart_pos le_rfl).mem_nhds
          (hV_sub_chart hq₀_V))).of_le (by simp)).differentiableAt one_ne_zero)
        (fun k => (((hΨ₃_t_cd θ k).contDiffAt (hWtube_open.mem_nhds hz₀_W)).of_le
          (by simp)).differentiableAt one_ne_zero) b
    have hdd_mul : ∀ w : Vec3, dirDeriv3 f_δ z₀ w = dirDeriv3 f_δ q₀ (J.mulVec w) := by
      intro w
      unfold dirDeriv3; simp_rw [hp_comp]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hqf_mul : ∀ w : Vec3, quadForm3 (h z₀) w = quadForm3 (h q₀) (J.mulVec w) := by
      intro w
      rw [← hΨ₃_iso θ z₀ (Or.inr hz₀_W)]
      unfold quadForm3 bilinForm3 pullbackMetric3
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
      ring
    have hpb_ev : ∀ i j : Fin 3,
        (fun w => pullbackMetric3 h (Ψ₃ θ) w i j) =ᶠ[𝓝 z₀] fun w => h w i j := by
      intro i j
      filter_upwards [hWtube_open.mem_nhds hz₀_W] with w hw
      rw [hΨ₃_iso θ w (Or.inr hw)]
    have hchr_pb : ∀ d a b : Fin 3,
        christoffel3 (pullbackMetric3 h (Ψ₃ θ)) z₀ d a b = christoffel3 h z₀ d a b := by
      intro d a b
      have hpd_eq : ∀ (c x y : Fin 3),
          pderiv3 c (fun w => pullbackMetric3 h (Ψ₃ θ) w x y) z₀ =
            pderiv3 c (fun w => h w x y) z₀ :=
        fun c x y => pderiv3_eq_of_eventuallyEq (hpb_ev x y) c
      unfold christoffel3
      rw [hΨ₃_iso θ z₀ (Or.inr hz₀_W)]
      simp_rw [hpd_eq]
    have hhess_pb_eq : ∀ w : Vec3,
        covHessian3 h f_δ z₀ w w = covHessian3 h f_δ q₀ (J.mulVec w) (J.mulVec w) := by
      intro w
      have hpull := covHessian3_pullbackMetric3_eq
        (h := h) (Ψ := Ψ₃ θ) (U_z := W_tube) (U_q := W_tube)
        hWtube_open hWtube_open (hΨ₃_maps_Wtube θ)
        (fun i j => (contDiffOn_quotientMetric3 S i j).mono
          fun y hy => S.Q_sub_Ω₃ (hWtube_erg hy).1)
        (fun y hy => (isLorentzianMatrix3_quotientMetric3 S (hWtube_erg hy)).symm)
        (fun y hy => isUnit_iff_ne_zero.mpr
          (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S (hWtube_erg hy)).det_neg))
        (hΨ₃_t_cd θ) hz₀_W hJ_unit
        ((hfδ_cd.contDiffAt ((hTube_open hr_chart_pos le_rfl).mem_nhds
          (hV_sub_chart hq₀_V))).of_le (by simp)) w w
      have hlhs : covHessian3 (pullbackMetric3 h (Ψ₃ θ)) (fun y => f_δ (Ψ₃ θ y)) z₀ w w =
          covHessian3 h f_δ z₀ w w := by
        have hp1 : ∀ c : Fin 3, pderiv3 c (fun y => f_δ (Ψ₃ θ y)) =ᶠ[𝓝 z₀] pderiv3 c f_δ := by
          intro c
          obtain ⟨r_e, hr_e_pos, hr_e_sub⟩ := Metric.eventually_nhds_iff.mp hfδ_comp_ev
          filter_upwards [Metric.ball_mem_nhds z₀ hr_e_pos] with y hy
          refine pderiv3_eq_of_eventuallyEq ?_ c
          filter_upwards [isOpen_ball.mem_nhds hy] with x hx
          exact hr_e_sub (mem_ball.mp hx)
        have hp1_z : ∀ c : Fin 3, pderiv3 c (fun y => f_δ (Ψ₃ θ y)) z₀ = pderiv3 c f_δ z₀ :=
          fun c => (hp1 c).self_of_nhds
        have hp2_z : ∀ a b : Fin 3,
            pderiv3 a (pderiv3 b (fun y => f_δ (Ψ₃ θ y))) z₀ = pderiv3 a (pderiv3 b f_δ) z₀ :=
          fun a b => pderiv3_eq_of_eventuallyEq (hp1 b) a
        unfold covHessian3
        simp_rw [hp2_z, hp1_z, hchr_pb]
      rw [← hpull, hlhs]
    refine ⟨?_, ?_⟩
    · obtain ⟨i₀, hi₀⟩ := hgrad_σ
      by_contra h_all0; push Not at h_all0
      have h0 := hp_comp i₀
      simp_rw [h_all0, mul_zero, Finset.sum_const_zero] at h0
      exact hi₀ h0
    · intro U hU_ne hdU hqU
      change dirDeriv3 f_δ q₀ U = 0 at hdU
      change quadForm3 (h q₀) U = 0 at hqU
      change covHessian3 h f_δ q₀ U U < 0
      let w : Vec3 := J⁻¹.mulVec U
      have hJw : J.mulVec w = U := by
        dsimp [w]; rw [Matrix.mulVec_mulVec, hJ_mul_inv, Matrix.one_mulVec]
      have hw_ne : w ≠ 0 := by
        intro hw0; apply hU_ne; rw [← hJw, hw0, Matrix.mulVec_zero]
      have hdw : dirDeriv3 f_δ z₀ w = 0 := by rw [hdd_mul w, hJw, hdU]
      have hqw : quadForm3 (h z₀) w = 0 := by rw [hqf_mul w, hJw, hqU]
      rw [← hJw, ← hhess_pb_eq w]
      exact hhess_σ w hw_ne hdw hqw
  -- Excision threshold `η > 0`, open sublevel `U_lt = {q ∈ V | f_δ q < η}`, and `F_cl = U_ltᶜ`
  let η : ℝ := min ((δ / 2) * (r_2 / 2) ^ 2) ((c_d / 12) * r_2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  let U_lt : Set Vec3 := {q ∈ V | f_δ q < η}
  have hU_lt_open : IsOpen U_lt :=
    (hfδ_cd.continuousOn.mono hV_sub_chart).isOpen_inter_preimage hV_open
      (isOpen_lt continuous_id continuous_const)
  let F_cl : Set Vec3 := U_ltᶜ
  have hF_closed : IsClosed F_cl := hU_lt_open.isClosed_compl
  have hV_sdiff_eq : V \ (V ∩ F_cl) = U_lt := by
    ext q
    change (q ∈ V ∧ ¬(q ∈ V ∧ q ∉ U_lt)) ↔ q ∈ U_lt
    exact ⟨fun ⟨hqV, hn⟩ => by_contra fun hqU => hn ⟨hqV, hqU⟩,
      fun hqU => ⟨hqU.1, fun ⟨_, hnot⟩ => hnot hqU⟩⟩
  have hV_inter_eq : V ∩ F_cl = {q ∈ V | η ≤ f_δ q} := by
    ext q
    change (q ∈ V ∧ ¬(q ∈ V ∧ f_δ q < η)) ↔ (q ∈ V ∧ η ≤ f_δ q)
    exact ⟨fun ⟨hqV, hn⟩ => ⟨hqV, not_lt.mp fun hlt => hn ⟨hqV, hlt⟩⟩,
      fun ⟨hqV, hle⟩ => ⟨hqV, fun ⟨_, hlt⟩ => not_lt_of_ge hle hlt⟩⟩
  have hp_U_lt : p ∈ U_lt := ⟨hp_Tube hr2_pos, by rw [hfδ_p]; exact hη_pos⟩
  have hU_lt_inv : ∀ θ : ℝ, ∀ q ∈ U_lt, Ψ₃ θ q ∈ U_lt := by
    intro θ q ⟨hqV, hlt⟩
    exact ⟨hV_inv θ q hqV, by rw [hfδ_inv θ q (hV_sub_chart hqV)]; exact hlt⟩
  -- Key estimate on `H ∩ U_lt`: `euclidSqFin 2 (u_coord q) ≤ (r_2 / 2) ^ 2`
  have hH_Ult_u_half : ∀ q ∈ H ∩ U_lt,
      ∃ τ ∈ Icc (0 : ℝ) (2 * Real.pi),
        euclidSqFin 2 (u_coord q) ≤ (r_2 / 2) ^ 2 ∧
        q = Ψ_tube ![τ, u_coord q 0, u_coord q 1] := by
    rintro q ⟨hqH, ⟨⟨θ, u, hu, rfl⟩, hlt⟩⟩
    have hu_chart : euclidSqFin 2 u < r_chart ^ 2 :=
      lt_trans hu (sq_lt_sq.mpr (by
        rw [abs_of_pos hr2_pos, abs_of_pos hr_chart_pos]; exact hr2_lt_chart))
    rw [hu_coord_eq θ u hu_chart]
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    let τ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hτ_Icc : τ ∈ Icc 0 (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · dsimp [τ, k]; linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))]
      · dsimp [τ, k]; linarith [(div_lt_iff₀ Real.two_pi_pos).mp
          (Int.lt_floor_add_one (θ / (2 * Real.pi)))]
    have hzτ_U : (![τ, u 0, u 1] : Vec3) ∈ U_z0 := by
      change (u 0) ^ 2 + (u 1) ^ 2 < r_0 ^ 2
      have hlt_r0 : r_chart < r_0 := hr_chart_lt_r0
      have hsq : r_chart ^ 2 < r_0 ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hr_chart_pos, abs_of_pos hr0_pos]; exact hlt_r0)
      unfold euclidSqFin at hu_chart; simp only [Fin.sum_univ_two] at hu_chart; linarith
    have hq_τ : Ψ_tube ![θ, u 0, u 1] = Ψ_tube ![τ, u 0, u 1] := by
      have hsum : θ = τ + (k : ℝ) * (2 * Real.pi) := by dsimp [τ]; ring
      conv_lhs => rw [hsum]
      exact hΨ_tube_zper k _ hzτ_U
    have hσ_WV : σ u ∈ W_tube ∩ V_f := hσ_ball_sub u (le_trans hu_chart.le (sq_le_sq.mpr (by
      rw [abs_of_pos hr_chart_pos, abs_of_pos hr0_pos]; exact hr_chart_lt_r0.le)))
    have hσ_H : σ u ∈ H := by
      have hΨ_H : Ψ₃ θ (σ u) ∈ H := hqH
      exact (hΨ₃_pres_H θ (σ u) hσ_WV.1).mp hΨ_H
    have hf3_nn : 0 ≤ f₃ (σ u) := hf₃_H (σ u) ⟨hσ_WV.2, hσ_H⟩
    have hfδ_val : f_δ (Ψ_tube ![θ, u 0, u 1]) = f₃ (σ u) + δ * euclidSqFin 2 u := by
      dsimp [f_δ, f_inv]; rw [hNsq_eq, hu_coord_eq θ u hu_chart]
    rw [hfδ_val] at hlt
    have hη_le : η ≤ (δ / 2) * (r_2 / 2) ^ 2 := min_le_left _ _
    have hδu_lt : δ * euclidSqFin 2 u < δ * (r_2 / 2) ^ 2 := by
      have hpos_r : 0 < δ * (r_2 / 2) ^ 2 := by positivity
      linarith
    exact ⟨τ, hτ_Icc, le_of_lt (lt_of_mul_lt_mul_left hδu_lt hδ_pos.le), hq_τ⟩
  -- Closure condition `closure (H ∩ U_lt) ⊆ V`
  have h_cl_sub_V : closure (H ∩ (V \ (V ∩ F_cl))) ⊆ V := by
    rw [hV_sdiff_eq]
    let K_half : Set Vec3 :=
      (fun x : ℝ × Vec2 => Ψ_tube ![x.1, x.2 0, x.2 1]) ''
        (Icc 0 (2 * Real.pi) ×ˢ euclidClosedBall2 0 (r_2 / 2))
    have hK_half_cpt : IsCompact K_half := by
      refine (isCompact_Icc.prod (isCompact_euclidClosedBall2 0 (r_2 / 2))).image_of_continuousOn ?_
      have hmap_cont : Continuous (fun x : ℝ × Vec2 => (![x.1, x.2 0, x.2 1] : Vec3)) :=
        continuous_pi fun i => by
          fin_cases i
          · exact continuous_fst
          · exact (continuous_apply 0).comp continuous_snd
          · exact (continuous_apply 1).comp continuous_snd
      refine (continuousOn_pi.mpr fun i => (hΨ_tube_cd i).continuousOn).comp
        hmap_cont.continuousOn ?_
      rintro ⟨τ, u⟩ ⟨_, hu⟩
      change (u 0) ^ 2 + (u 1) ^ 2 < r_0 ^ 2
      have hu' : euclidSqFin 2 u ≤ (r_2 / 2) ^ 2 := by simpa [euclidClosedBall2] using hu
      have hlt_r0 : r_2 / 2 < r_0 :=
        lt_trans (half_lt_self hr2_pos) (lt_trans hr2_lt_chart hr_chart_lt_r0)
      have hsq : (r_2 / 2) ^ 2 < r_0 ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos (half_pos hr2_pos), abs_of_pos hr0_pos]; exact hlt_r0)
      unfold euclidSqFin at hu'; simp only [Fin.sum_univ_two] at hu'; linarith
    have hH_sub_K : H ∩ U_lt ⊆ K_half := by
      intro q hq
      obtain ⟨τ, hτ, hu_le, hq_eq⟩ := hH_Ult_u_half q hq
      refine ⟨(τ, u_coord q), ⟨hτ, ?_⟩, hq_eq.symm⟩
      change euclidSqFin 2 (u_coord q - 0) ≤ (r_2 / 2) ^ 2
      rwa [sub_zero]
    have hK_sub_V : K_half ⊆ V := by
      rintro _ ⟨⟨τ, u⟩, ⟨_, hu⟩, rfl⟩
      have hu' : euclidSqFin 2 u ≤ (r_2 / 2) ^ 2 := by simpa [euclidClosedBall2] using hu
      refine ⟨τ, u, lt_of_le_of_lt hu' ?_, rfl⟩
      nlinarith [sq_pos_of_pos hr2_pos]
    exact (closure_minimal hH_sub_K hK_half_cpt.isClosed).trans hK_sub_V
  -- Short `T`-null geodesic superlevel convexity of `V ∩ F_cl = {q ∈ V | η ≤ f_δ q}`
  have hC_conv : ∀ {a₀ b₀ : ℝ} {γ v : ℝ → Vec4},
      IsEuclidUnitTOrthNullGeodOn4 S a₀ b₀ γ v →
      b₀ - a₀ < ε₀ →
      (∀ s ∈ Icc a₀ b₀, spatialProj4 (γ s) ∈ V) →
      spatialProj4 (γ a₀) ∈ V ∩ F_cl →
      spatialProj4 (γ b₀) ∈ V ∩ F_cl →
      ∀ s ∈ Icc a₀ b₀, spatialProj4 (γ s) ∈ V ∩ F_cl := by
    intro a₀ b₀ γ v hgeo _ hγ_V ha₀ hb₀
    rw [hV_inter_eq] at ha₀ hb₀
    let f4 : Vec4 → ℝ := fun x => f_δ (spatialProj4 x)
    have hf4_cd : ContDiffOn ℝ (⊤ : ℕ∞) f4 (stationaryCylinder4 V) :=
      (hfδ_cd.mono hV_sub_chart).comp contDiff_spatialProj4.contDiffOn fun _ hx => hx
    have hf4_conv : ∀ x ∈ stationaryCylinder4 V,
        IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun y => f4 y - f4 x) x := by
      intro x hx
      have hxV : spatialProj4 x ∈ V := hx
      exact isStrictlyTNullConvexAt4_comp_spatialProj4 S (f4 x)
        (hV_erg hxV)
        (((hfδ_cd.mono hV_sub_chart).contDiffAt (hV_open.mem_nhds hxV)).of_le (by simp))
        (hfδ_V_conv _ hxV).1 (hfδ_V_conv _ hxV).2
    have hsup := superlevel_of_strict_T_null_convex_along_geod4 S hV_open
      (fun _ hq => (hV_erg hq).1) hf4_cd hf4_conv hgeo hγ_V ha₀.2 hb₀.2
    intro s hs
    rw [hV_inter_eq]
    exact ⟨hγ_V s hs, hsup s hs⟩
  -- Preconnectedness of `extDomain3 S P H ∪ U_lt`
  have h_conn_to_W : ∀ q ∈ U_lt, ∃ Γ : Set Vec3,
      IsPreconnected Γ ∧ q ∈ Γ ∧ Γ ⊆ extDomain3 S P H ∪ U_lt ∧
      (Γ ∩ extDomain3 S P H).Nonempty := by
    intro q hq
    by_cases hqH : q ∈ H
    · obtain ⟨τ, _, hu_le, hq_eq⟩ := hH_Ult_u_half q ⟨hqH, hq⟩
      let u := u_coord q
      let γ_s : ℝ → Vec3 := fun s => Ψ_tube ![τ, u 0 + s, u 1]
      have hseg_r2 : ∀ s ∈ Icc (0 : ℝ) (r_2 / 3),
          euclidSqFin 2 (![u 0 + s, u 1] : Vec2) < r_2 ^ 2 := by
        intro s hs
        have hu0_sq : (u 0) ^ 2 + (u 1) ^ 2 ≤ (r_2 / 2) ^ 2 := by
          unfold euclidSqFin at hu_le; simpa [Fin.sum_univ_two] using hu_le
        have hu0_abs : |u 0| ≤ r_2 / 2 := by
          have hrt := Real.sqrt_le_sqrt (show (u 0) ^ 2 ≤ (r_2 / 2) ^ 2 by nlinarith [sq_nonneg (u 1)])
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (half_pos hr2_pos).le] at hrt
        have hsum_abs : |u 0 + s| ≤ r_2 / 2 + r_2 / 3 := by
          linarith [(abs_le.mp hu0_abs).1, (abs_le.mp hu0_abs).2, hs.1, hs.2, abs_add_le (u 0) s,
            abs_of_nonneg hs.1]
        have h1 : (u 0 + s) ^ 2 ≤ (r_2 / 2 + r_2 / 3) ^ 2 := by
          have := mul_self_le_mul_self (abs_nonneg _) hsum_abs
          simpa [sq] using this
        have h2 : (u 1) ^ 2 ≤ (r_2 / 2) ^ 2 := by nlinarith [sq_nonneg (u 0)]
        unfold euclidSqFin; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith [sq_pos_of_pos hr2_pos]
      have hγs_cont : ContinuousOn γ_s (Icc 0 (r_2 / 3)) := by
        have hmap_c : Continuous (fun s : ℝ => (![τ, u 0 + s, u 1] : Vec3)) :=
          continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_const.add continuous_id
            · exact continuous_const
        refine (continuousOn_pi.mpr fun i => (hΨ_tube_cd i).continuousOn).comp
          hmap_c.continuousOn fun s hs => ?_
        change (u 0 + s) ^ 2 + (u 1) ^ 2 < r_0 ^ 2
        have h1 := hseg_r2 s hs
        have hsq : r_2 ^ 2 < r_0 ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_pos hr2_pos, abs_of_pos hr0_pos]
          exact lt_trans hr2_lt_chart hr_chart_lt_r0)
        unfold euclidSqFin at h1
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        linarith
      -- Estimate `f_δ (γ_s s) ≤ f_δ q - (c_d / 2) * s` on `[0, r_2 / 3]`
      have hfδ_γs : ∀ s ∈ Icc (0 : ℝ) (r_2 / 3),
          f_δ (γ_s s) ≤ f_δ q - (c_d / 2) * s := by
        intro s hs
        let φ_s : ℝ → ℝ := fun r => g_slice ![u 0 + r, u 1] + (c_d / 2) * r
        have hφs_val : ∀ r ∈ Icc (0 : ℝ) (r_2 / 3),
            f_δ (γ_s r) = g_slice ![u 0 + r, u 1] := by
          intro r hr
          have hr_chart : euclidSqFin 2 (![u 0 + r, u 1] : Vec2) < r_chart ^ 2 :=
            lt_trans (hseg_r2 r hr) (sq_lt_sq.mpr (by
              rw [abs_of_pos hr2_pos, abs_of_pos hr_chart_pos]; exact hr2_lt_chart))
          have huc := hu_coord_eq τ (![u 0 + r, u 1] : Vec2) hr_chart
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at huc
          dsimp [γ_s, f_δ, f_inv, g_slice]; rw [hNsq_eq, huc]
          unfold euclidSqFin; simp [Fin.sum_univ_two]
        have hφs_hd : ∀ r ∈ Icc (0 : ℝ) s,
            HasDerivAt φ_s (pderiv2 0 g_slice ![u 0 + r, u 1] + c_d / 2) r := by
          intro r hr
          have hr_full : r ∈ Icc (0 : ℝ) (r_2 / 3) := ⟨hr.1, le_trans hr.2 hs.2⟩
          have hr_Uu : (![u 0 + r, u 1] : Vec2) ∈ U_u := (hr2_props _ (hseg_r2 r hr_full).le).1
          have hgd : DifferentiableAt ℝ g_slice ![u 0 + r, u 1] :=
            ((hg_slice_cd.contDiffAt (hUu_open.mem_nhds hr_Uu)).of_le (by simp)).differentiableAt
              one_ne_zero
          have hlin_hd : HasDerivAt (fun t : ℝ => (![u 0, u 1] : Vec2) + t • basisVec2 0)
              ((1 : ℝ) • basisVec2 0) r :=
            ((hasDerivAt_id' r).smul_const (basisVec2 0)).const_add (![u 0, u 1] : Vec2)
          rw [one_smul] at hlin_hd
          have hcurve_eq : (fun t : ℝ => (![u 0 + t, u 1] : Vec2)) =
              fun t : ℝ => (![u 0, u 1] : Vec2) + t • basisVec2 0 := by
            ext t a; fin_cases a <;> simp [basisVec2]
          rw [← hcurve_eq] at hlin_hd
          exact (hgd.hasFDerivAt.comp_hasDerivAt r hlin_hd).add
            (by simpa using (hasDerivAt_id' r).const_mul (c_d / 2))
        have hφs_anti : AntitoneOn φ_s (Icc 0 s) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
            (fun r hr => (hφs_hd r hr).continuousAt.continuousWithinAt)
            (fun r hr => (hφs_hd r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
          intro r hr
          have hr_Icc : r ∈ Icc (0 : ℝ) s := interior_subset hr
          rw [(hφs_hd r hr_Icc).deriv]
          have hpd_le := (hr2_props _ (hseg_r2 r ⟨hr_Icc.1, le_trans hr_Icc.2 hs.2⟩).le).2.2
          linarith
        have hle0 := hφs_anti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
        dsimp [φ_s] at hle0
        rw [add_zero, mul_zero, add_zero] at hle0
        have h0_eq : γ_s 0 = q := by
          dsimp [γ_s, u]; rw [add_zero, ← hq_eq]
        have hv0 := hφs_val 0 ⟨le_rfl, by positivity⟩
        rw [h0_eq, add_zero] at hv0
        have hvs := hφs_val s hs
        linarith
      let Γ : Set Vec3 := γ_s '' Icc 0 (r_2 / 3)
      have hΓ_pre : IsPreconnected Γ :=
        (isPreconnected_Icc).image γ_s hγs_cont
      have hq_Γ : q ∈ Γ := ⟨0, ⟨le_rfl, by positivity⟩, by dsimp [γ_s, u]; rw [add_zero, ← hq_eq]⟩
      have hΓ_sub : Γ ⊆ extDomain3 S P H ∪ U_lt := by
        rintro _ ⟨s, hs, rfl⟩
        refine Or.inr ⟨⟨τ, ![u 0 + s, u 1], hseg_r2 s hs, rfl⟩, ?_⟩
        have hle := hfδ_γs s hs
        have hnn : 0 ≤ (c_d / 2) * s := mul_nonneg (by positivity) hs.1
        linarith [hq.2]
      have hend_W : γ_s (r_2 / 3) ∈ extDomain3 S P H := by
        have hs_end : r_2 / 3 ∈ Icc (0 : ℝ) (r_2 / 3) := ⟨by positivity, le_rfl⟩
        have hfδ_end : f_δ (γ_s (r_2 / 3)) < 0 := by
          have h1 := hfδ_γs (r_2 / 3) hs_end
          have h2 : f_δ q < η := hq.2
          have h3 : η ≤ (c_d / 12) * r_2 := min_le_right _ _
          linarith
        let u_end : Vec2 := ![u 0 + r_2 / 3, u 1]
        have hu_end_chart : euclidSqFin 2 u_end < r_chart ^ 2 :=
          lt_trans (hseg_r2 (r_2 / 3) hs_end) (sq_lt_sq.mpr (by
            rw [abs_of_pos hr2_pos, abs_of_pos hr_chart_pos]; exact hr2_lt_chart))
        have hfδ_val : f_δ (γ_s (r_2 / 3)) = f₃ (σ u_end) + δ * euclidSqFin 2 u_end := by
          have huc := hu_coord_eq τ u_end hu_end_chart
          dsimp only [u_end, Matrix.cons_val_zero, Matrix.cons_val_one] at huc
          dsimp [γ_s, u_end, f_δ, f_inv]; rw [hNsq_eq, huc]
        have hf3_neg : f₃ (σ u_end) < 0 := by
          have hnn : 0 ≤ δ * euclidSqFin 2 u_end :=
            mul_nonneg hδ_pos.le (euclidSqFin_nonneg 2 u_end)
          linarith
        have hσ_WV : σ u_end ∈ W_tube ∩ V_f := hσ_ball_sub u_end (le_trans hu_end_chart.le
          (sq_le_sq.mpr (by
            rw [abs_of_pos hr_chart_pos, abs_of_pos hr0_pos]; exact hr_chart_lt_r0.le)))
        have hσ_notH : σ u_end ∉ H := fun hH => not_le_of_gt hf3_neg (hf₃_H _ ⟨hσ_WV.2, hH⟩)
        have hend_notH : γ_s (r_2 / 3) ∉ H := fun hH =>
          hσ_notH ((hΨ₃_pres_H τ (σ u_end) hσ_WV.1).mp hH)
        have hend_O : γ_s (r_2 / 3) ∈ O := hWtube_O (hΨ₃_maps_Wtube τ (σ u_end) hσ_WV.1)
        have hsdiff : γ_s (r_2 / 3) ∈ O \ H := ⟨hend_O, hend_notH⟩
        rw [hO_sdiff] at hsdiff
        exact hsdiff.2
      exact ⟨Γ, hΓ_pre, hq_Γ, hΓ_sub, ⟨γ_s (r_2 / 3), ⟨r_2 / 3, ⟨by positivity, le_rfl⟩, rfl⟩, hend_W⟩⟩
    · have hq_O : q ∈ O := hWtube_O (hV_sub_Wtube hq.1)
      have hsdiff : q ∈ O \ H := ⟨hq_O, hqH⟩
      rw [hO_sdiff] at hsdiff
      exact ⟨{q}, isPreconnected_singleton, rfl,
        singleton_subset_iff.mpr (Or.inl hsdiff.2), ⟨q, rfl, hsdiff.2⟩⟩
  have h_preconn : IsPreconnected (extDomain3 S P H ∪ (V \ (V ∩ F_cl))) := by
    rw [hV_sdiff_eq]
    rw [isPreconnected_iff_subset_of_disjoint]
    intro A B hA hB hsub hdisj
    have hW_sub : extDomain3 S P H ⊆ A ∪ B := subset_union_left.trans hsub
    have hW_disj : extDomain3 S P H ∩ (A ∩ B) = ∅ :=
      subset_eq_empty (inter_subset_inter_left _ subset_union_left) hdisj
    rcases isPreconnected_iff_subset_of_disjoint.mp hfam.W_H_connected.isPreconnected
      A B hA hB hW_sub hW_disj with hWA | hWB
    · left
      rintro q (hqW | hqU)
      · exact hWA hqW
      · obtain ⟨Γ, hΓ_pre, hq_Γ, hΓ_sub, ⟨y, hyΓ, hyW⟩⟩ := h_conn_to_W q hqU
        have hΓ_disj : Γ ∩ (A ∩ B) = ∅ :=
          subset_eq_empty (inter_subset_inter_left _ hΓ_sub) hdisj
        rcases isPreconnected_iff_subset_of_disjoint.mp hΓ_pre
          A B hA hB (hΓ_sub.trans hsub) hΓ_disj with hΓA | hΓB
        · exact hΓA hq_Γ
        · exfalso
          have hmem : y ∈ (extDomain3 S P H ∪ U_lt) ∩ (A ∩ B) := ⟨Or.inl hyW, hWA hyW, hΓB hyΓ⟩
          rw [hdisj] at hmem; exact hmem
    · right
      rintro q (hqW | hqU)
      · exact hWB hqW
      · obtain ⟨Γ, hΓ_pre, hq_Γ, hΓ_sub, ⟨y, hyΓ, hyW⟩⟩ := h_conn_to_W q hqU
        have hΓ_disj : Γ ∩ (A ∩ B) = ∅ :=
          subset_eq_empty (inter_subset_inter_left _ hΓ_sub) hdisj
        rcases isPreconnected_iff_subset_of_disjoint.mp hΓ_pre
          A B hA hB (hΓ_sub.trans hsub) hΓ_disj with hΓA | hΓB
        · exfalso
          have hmem : y ∈ (extDomain3 S P H ∪ U_lt) ∩ (A ∩ B) := ⟨Or.inl hyW, hΓA hyΓ, hWB hyW⟩
          rw [hdisj] at hmem; exact hmem
        · exact hΓB hq_Γ
  exact maximal_ext_excision_contradiction4 hfam hmax hp hO_erg hO_sdiff hWtube_O hadm_ext hag_W
    hV_open hV_sub_Wtube hF_closed
    (by rwa [hV_sdiff_eq])
    (by rw [hV_sdiff_eq]; exact hU_lt_inv)
    h_preconn hC_conv h_cl_sub_V

/-- If `θ_min ∈ (0, 2π)` fixes `spacetimePoint4 0 p` under `Φ_ext` on the connected cylinder
`stationaryCylinder4 (extDomain3 S P H ∪ W_tube)`, then the spatial Jacobian
`jacMatrix3 (fun q => spatialProj4 (Φ_ext θ_min (spacetimePoint4 0 q))) p` cannot equal `1`;
otherwise `jacobianMat4 (Φ_ext θ_min) (spacetimePoint4 0 p) = 1`, forcing `Φ_ext θ_min = id`
on `stationaryCylinder4 (extDomain3 S P H)` by connected Lorentzian isometry rigidity and
contradicting effective period `2π`. -/
private lemma subperiod_spatial_orbit_jac_ne_one4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    {O W_tube : Set Vec3} {Z_ext : VecField4} {Φ_ext : ℝ → Vec4 → Vec4}
    (hO_sdiff : O \ H = O ∩ extDomain3 S P H)
    (hWtube_open : IsOpen W_tube) (hWtube_conn : IsConnected W_tube)
    (hWtube_O : W_tube ⊆ O) (hp_Wtube : p ∈ W_tube)
    (hadm_ext : IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext)
    (hag_W : ∀ x ∈ stationaryCylinder4 (extDomain3 S P H),
      Z_ext x = Z x ∧ ∀ θ : ℝ, Φ_ext θ x = Φ θ x)
    (hpb4_eq : ∀ t : ℝ, ∀ x ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube),
      pullbackSym2_4 (Φ_ext t) S.g x = S.g x)
    {θ_min : ℝ} (hθ_min_Ioo : θ_min ∈ Ioo 0 (2 * Real.pi))
    (hΦ_fix4 : Φ_ext θ_min (spacetimePoint4 0 p) = spacetimePoint4 0 p) :
    jacMatrix3 (fun q => spatialProj4 (Φ_ext θ_min (spacetimePoint4 0 q))) p ≠ 1 := by
  intro hA_one
  let Ψ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ_ext θ (spacetimePoint4 0 q))
  let x₀ : Vec4 := spacetimePoint4 0 p
  have hx₀_W4 : x₀ ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
    (mem_stationaryCylinder4_spacetimePoint4 _ 0 p).mpr (Or.inr hp_Wtube)
  let U₃ : Set Vec3 := extDomain3 S P H ∪ W_tube
  let U₄ : Set Vec4 := stationaryCylinder4 U₃
  have hU₄_open : IsOpen U₄ := isOpen_stationaryCylinder4 hadm_ext.W_open
  have hU₄_Ω : U₄ ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => S.Q_sub_Ω₃ (hadm_ext.W_sub_Q hx)
  have hΦθ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Φ_ext θ_min x μ) U₄ := fun μ =>
    (hadm_ext.periodic_flow.flow_smooth μ).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨trivial, hx⟩)
  have hΦθ_d_x0 : ∀ μ : Fin 4, DifferentiableAt ℝ (fun x => Φ_ext θ_min x μ) x₀ := fun μ =>
    (((hΦθ_cd μ).contDiffAt (hU₄_open.mem_nhds hx₀_W4)).of_le (by simp)).differentiableAt
      one_ne_zero
  let J₄ : Matrix (Fin 4) (Fin 4) ℝ := jacobianMat4 (Φ_ext θ_min) x₀
  have hJ4_col0 : ∀ μ : Fin 4, J₄ μ 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) μ 0 := by
    intro μ
    let L₀ : ℝ →L[ℝ] Vec4 := (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec4 0)
    have hlin_fd : HasFDerivAt (fun s : ℝ => x₀ + L₀ s) L₀ 0 :=
      (L₀.hasFDerivAt (x := 0)).const_add x₀
    have h0_pt : x₀ + L₀ 0 = x₀ := by simp [L₀]
    have hfd_μ : HasFDerivAt (fun x => Φ_ext θ_min x μ)
        (fderiv ℝ (fun x => Φ_ext θ_min x μ) x₀) (x₀ + L₀ 0) := by
      rw [h0_pt]; exact (hΦθ_d_x0 μ).hasFDerivAt
    have hc1 := (hfd_μ.comp (0 : ℝ) hlin_fd).hasDerivAt
    have hcurve_eq : ((fun x => Φ_ext θ_min x μ) ∘ (fun s : ℝ => x₀ + L₀ s)) =
        fun s : ℝ => x₀ μ + s * basisVec4 0 μ := by
      ext s; dsimp [Function.comp]
      have hsf_eq : x₀ + L₀ s = stationaryFlow4 s x₀ := by
        ext ν; refine Fin.cases ?_ (fun k => ?_) ν <;>
          simp [L₀, stationaryFlow4, spacetimePoint4, spatialProj4, basisVec4]
      rw [hsf_eq, hadm_ext.periodic_flow.flow_stationary θ_min s x₀ hx₀_W4]
      change stationaryFlow4 s (Φ_ext θ_min x₀) μ = _
      rw [hΦ_fix4]
      refine Fin.cases ?_ (fun k => ?_) μ <;> simp [x₀, stationaryFlow4, spacetimePoint4]
    rw [hcurve_eq] at hc1
    have hc2 : HasDerivAt (fun s : ℝ => x₀ μ + s * basisVec4 0 μ) (basisVec4 0 μ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (basisVec4 0 μ)).const_add (x₀ μ)
    have heq := hc1.unique hc2
    have hval : (fderiv ℝ (fun x => Φ_ext θ_min x μ) x₀ ∘L L₀) 1 = J₄ μ 0 := by
      simp [L₀, J₄, jacobianMat4, pderiv4]
    rw [hval] at heq; rw [heq]
    refine Fin.cases ?_ (fun k => ?_) μ <;> simp [basisVec4]
  have hJ4_spatial : ∀ i j : Fin 3, J₄ i.succ j.succ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    let L_emb : Vec3 →L[ℝ] Vec4 :=
      ContinuousLinearMap.pi fun μ =>
        Fin.cases 0 (fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) μ
    have hsp_eq : (fun q : Vec3 => spacetimePoint4 0 q) = L_emb := by
      ext q μ; refine Fin.cases ?_ (fun k => ?_) μ <;> simp [spacetimePoint4, L_emb]
    have hcomp_eq : (fun q : Vec3 => Ψ₃ θ_min q i) =
        (fun x : Vec4 => Φ_ext θ_min x i.succ) ∘ L_emb := by
      ext q; dsimp [Ψ₃, Function.comp, spatialProj4]; rw [← hsp_eq]
    have hx0_L : L_emb p = x₀ := by rw [← hsp_eq]
    have hfd_i : HasFDerivAt (fun x => Φ_ext θ_min x i.succ)
        (fderiv ℝ (fun x => Φ_ext θ_min x i.succ) x₀) (L_emb p) := by
      rw [hx0_L]; exact (hΦθ_d_x0 i.succ).hasFDerivAt
    have hc := hfd_i.comp p (L_emb.hasFDerivAt (x := p))
    rw [← hcomp_eq] at hc
    have hbv : L_emb (basisVec3 j) = basisVec4 j.succ := by
      ext μ; refine Fin.cases ?_ (fun k => ?_) μ
      · simp [L_emb, basisVec4, (Fin.succ_ne_zero j).symm]
      · simp [L_emb, basisVec3, basisVec4]
    have hAij : jacMatrix3 (Ψ₃ θ_min) p i j = J₄ i.succ j.succ := by
      change pderiv3 j (fun q => Ψ₃ θ_min q i) p =
        pderiv4 j.succ (fun x => Φ_ext θ_min x i.succ) x₀
      unfold pderiv3 pderiv4
      rw [hc.fderiv, ContinuousLinearMap.comp_apply, hbv]
    rw [← hAij]; exact congr_fun (congr_fun hA_one i) j
  have hJ4_row0 : ∀ j : Fin 3, J₄ 0 j.succ = 0 := by
    intro j
    have hpb := congr_fun (congr_fun (hpb4_eq θ_min x₀ hx₀_W4) 0) j.succ
    rw [pullbackSym2_4_apply, hΦ_fix4] at hpb
    change (∑ m : Fin 4, ∑ n : Fin 4, J₄ m 0 * S.g x₀ m n * J₄ n j.succ) =
      S.g x₀ 0 j.succ at hpb
    rw [Fin.sum_univ_succ] at hpb
    have hrest0 :
        (∑ i : Fin 3, ∑ n : Fin 4, J₄ i.succ 0 * S.g x₀ i.succ n * J₄ n j.succ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun n _ => ?_
      have hi0 : J₄ i.succ 0 = 0 := by rw [hJ4_col0 i.succ]; simp
      rw [hi0]; ring
    rw [hrest0, add_zero, Fin.sum_univ_succ, hJ4_col0 0] at hpb
    simp only [Matrix.one_apply, ↓reduceIte, one_mul] at hpb
    have hsp_sum : (∑ k : Fin 3, S.g x₀ 0 k.succ * J₄ k.succ j.succ) = S.g x₀ 0 j.succ := by
      simp_rw [hJ4_spatial]
      simp [Matrix.one_apply]
    rw [hsp_sum] at hpb
    have hmul0 : S.g x₀ 0 0 * J₄ 0 j.succ = 0 := by linarith
    have hg00_pos : 0 < S.g x₀ 0 0 := by
      have hkn : 0 < killingNorm4 stationaryVec4 S.g x₀ := hp.2.2
      have heq_kn : killingNorm4 stationaryVec4 S.g x₀ = S.g x₀ 0 0 := by
        change (∑ μ : Fin 4, ∑ ν : Fin 4, basisVec4 0 μ * S.g x₀ μ ν * basisVec4 0 ν) =
          S.g x₀ 0 0
        simp [basisVec4]
      rwa [heq_kn] at hkn
    exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hg00_pos)
  have hJ4_one : jacobianMat4 (Φ_ext θ_min) x₀ = 1 := by
    change J₄ = 1
    ext μ ν
    refine Fin.cases ?_ (fun i => ?_) μ
    · refine Fin.cases ?_ (fun j => ?_) ν
      · exact hJ4_col0 0
      · rw [hJ4_row0 j]; simp [(Fin.succ_ne_zero j).symm]
    · refine Fin.cases ?_ (fun j => ?_) ν
      · exact hJ4_col0 i.succ
      · rw [hJ4_spatial i j]; simp [Matrix.one_apply]
  have hU3_inter : (extDomain3 S P H ∩ W_tube).Nonempty := by
    by_contra hempty
    have hsub_H : W_tube ⊆ H := by
      intro y hy
      by_contra hy_notH
      have hsdiff : y ∈ O \ H := ⟨hWtube_O hy, hy_notH⟩
      rw [hO_sdiff] at hsdiff
      exact hempty ⟨y, hsdiff.2, hy⟩
    exact hp.1.2 (interior_maximal hsub_H hWtube_open hp_Wtube)
  have hU3_pre : IsPreconnected U₃ :=
    hfam.W_H_connected.isPreconnected.union' hU3_inter hWtube_conn.isPreconnected
  have hU4_pre : IsPreconnected U₄ := by
    have heq : U₄ = (fun x : ℝ × Vec3 => spacetimePoint4 x.1 x.2) '' (Set.univ ×ˢ U₃) := by
      ext z; constructor
      · intro hz
        refine ⟨(z 0, spatialProj4 z), ⟨trivial, hz⟩, ?_⟩
        ext μ; refine Fin.cases ?_ (fun i => ?_) μ <;> rfl
      · rintro ⟨⟨t, q⟩, ⟨_, hq⟩, rfl⟩
        exact (mem_stationaryCylinder4_spacetimePoint4 U₃ t q).mpr hq
    rw [heq]
    exact (isPreconnected_univ.prod hU3_pre).image _
      contDiff_spacetimePoint4.continuous.continuousOn
  have hid_on_U4 := isometry_eq_id_on_connected_of_fix_and_jacobian_one4
    S.vacuum.toIsSmoothLorentzianMetric4 hU₄_open hU4_pre hU₄_Ω
    (fun μ => (hΦθ_cd μ).of_le (by simp))
    (fun x hx => hU₄_Ω (hadm_ext.periodic_flow.flow_maps θ_min x hx))
    (fun x hx => hpb4_eq θ_min x hx)
    hx₀_W4 hΦ_fix4 hJ4_one
  obtain ⟨x_eff, hx_eff, hne_eff⟩ :=
    hfam.periodic_flow.effective_period θ_min hθ_min_Ioo.1 hθ_min_Ioo.2
  apply hne_eff
  rw [← (hag_W x_eff hx_eff).2 θ_min]
  exact hid_on_U4 x_eff (Or.inl hx_eff)

/-- Existence of the minimal positive spatial return period `θ_min = 2π / m` (`2 ≤ m`) and exact
`4D` fixed point `Φ_ext θ_min (spacetimePoint4 0 p) = spacetimePoint4 0 p` when the `2π`-periodic
spatial orbit `θ ↦ Ψ₃ θ p` admits an interior return `∃ θ ∈ (0, 2π), Ψ₃ θ p = p`. -/
private lemma exists_minimal_subperiod_spatial_orbit4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {H W_tube : Set Vec3} {Z_ext : VecField4} {Φ_ext : ℝ → Vec4 → Vec4}
    (hWtube_open : IsOpen W_tube)
    {p : Vec3} (hp_Wtube : p ∈ W_tube)
    (hadm_ext : IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext)
    (hΦext_Wtube : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube,
      Φ_ext θ x ∈ stationaryCylinder4 W_tube)
    (hZ_ne : spatialProj4 (Z_ext (spacetimePoint4 0 p)) ≠ 0)
    (hΨ₃_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ × Vec3 => spatialProj4 (Φ_ext x.1 (spacetimePoint4 0 x.2)) i)
      (Set.univ ×ˢ (extDomain3 S P H ∪ W_tube)))
    (hΨ₃_zero : ∀ q ∈ extDomain3 S P H ∪ W_tube,
      spatialProj4 (Φ_ext 0 (spacetimePoint4 0 q)) = q)
    (hΨ₃_add : ∀ t₁ t₂ : ℝ, ∀ q ∈ extDomain3 S P H ∪ W_tube,
      spatialProj4 (Φ_ext (t₁ + t₂) (spacetimePoint4 0 q)) =
      spatialProj4 (Φ_ext t₁ (spacetimePoint4 0
        (spatialProj4 (Φ_ext t₂ (spacetimePoint4 0 q))))))
    (hΨ₃_deriv_θ : ∀ q ∈ W_tube, ∀ (s : ℝ) (i : Fin 3),
      HasDerivAt (fun τ => spatialProj4 (Φ_ext τ (spacetimePoint4 0 q)) i)
        (spatialProj4 (Z_ext (spacetimePoint4 0
          (spatialProj4 (Φ_ext s (spacetimePoint4 0 q))))) i) s)
    (h_sub : ∃ θ ∈ Ioo 0 (2 * Real.pi),
      spatialProj4 (Φ_ext θ (spacetimePoint4 0 p)) = p) :
    let Ψ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ_ext θ (spacetimePoint4 0 q))
    ∃ (θ_min : ℝ) (m : ℕ),
      θ_min ∈ Ioo 0 (2 * Real.pi) ∧
      2 ≤ m ∧
      2 * Real.pi = (m : ℝ) * θ_min ∧
      Ψ₃ θ_min p = p ∧
      (∀ k : ℕ, Ψ₃ ((k : ℝ) * θ_min) p = p) ∧
      Φ_ext θ_min (spacetimePoint4 0 p) = spacetimePoint4 0 p := by
  intro Ψ₃
  let Z₃_ext : VecField3 := fun q => spatialProj4 (Z_ext (spacetimePoint4 0 q))
  change (∀ q ∈ extDomain3 S P H ∪ W_tube, Ψ₃ 0 q = q) at hΨ₃_zero
  change (∀ t₁ t₂ : ℝ, ∀ q ∈ extDomain3 S P H ∪ W_tube,
    Ψ₃ (t₁ + t₂) q = Ψ₃ t₁ (Ψ₃ t₂ q)) at hΨ₃_add
  change (∀ q ∈ W_tube, ∀ (s : ℝ) (i : Fin 3),
    HasDerivAt (fun τ => Ψ₃ τ q i) (Z₃_ext (Ψ₃ s q) i) s) at hΨ₃_deriv_θ
  have hΨ₃_maps_Wtube : ∀ t : ℝ, ∀ q ∈ W_tube, Ψ₃ t q ∈ W_tube := fun t q hq =>
    hΦext_Wtube t (spacetimePoint4 0 q)
      ((mem_stationaryCylinder4_spacetimePoint4 W_tube 0 q).mpr hq)
  have hΨ₃_2pi : ∀ q ∈ W_tube, Ψ₃ (2 * Real.pi) q = q := by
    intro q hq
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
    dsimp [Ψ₃]; rw [hadm_ext.periodic_flow.flow_period _ hx0]; rfl
  obtain ⟨θ₁, hθ₁_Ioo, hθ₁_fix⟩ := h_sub
  change Ψ₃ θ₁ p = p at hθ₁_fix
  have hex_i₀ : ∃ i₀ : Fin 3, Z₃_ext p i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hZ_ne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  have hψp_cont : Continuous (fun τ : ℝ => Ψ₃ τ p) :=
    continuous_pi fun i =>
      continuous_iff_continuousAt.mpr fun τ =>
        (((hΨ₃_cd i).contDiffAt
          ((isOpen_univ.prod hadm_ext.W_open).mem_nhds ⟨trivial, Or.inr hp_Wtube⟩)).comp τ
          (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
  have hZ₃_i0_cont : ContinuousOn (fun q => Z₃_ext q i₀) W_tube :=
    ((hadm_ext.periodic_flow.killing.smooth i₀.succ).comp
      (contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun q hq => (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq))).continuousOn
  let g₀ : ℝ → ℝ := fun τ => Z₃_ext (Ψ₃ τ p) i₀
  have hg₀_cont : Continuous g₀ :=
    continuous_iff_continuousAt.mpr fun τ =>
      (hZ₃_i0_cont.continuousAt (hWtube_open.mem_nhds (hΨ₃_maps_Wtube τ p hp_Wtube))).comp
        (f := fun τ => Ψ₃ τ p) hψp_cont.continuousAt
  let σ_sgn : ℝ := if 0 < Z₃_ext p i₀ then -1 else 1
  let c_z : ℝ := |Z₃_ext p i₀|
  have hcz_pos : 0 < c_z := abs_pos.mpr hi₀
  have hg₀_0 : σ_sgn * g₀ 0 = -c_z := by
    dsimp [g₀, σ_sgn, c_z]; rw [hΨ₃_zero p (Or.inr hp_Wtube)]
    split_ifs with hpos
    · rw [abs_of_pos hpos]; ring
    · rw [abs_of_nonpos (not_lt.mp hpos)]; ring
  obtain ⟨δ_raw, hδ_raw_pos, hδ_raw_prop⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_const.mul hg₀_cont).continuousAt (x := 0)).eventually
      ((isOpen_lt continuous_id continuous_const).mem_nhds
        (show σ_sgn * g₀ 0 < -c_z / 2 by rw [hg₀_0]; linarith)))
  let δ_p : ℝ := min (δ_raw / 2) θ₁
  have hδ_p_pos : 0 < δ_p := lt_min (half_pos hδ_raw_pos) hθ₁_Ioo.1
  have hδ_p_le_θ₁ : δ_p ≤ θ₁ := min_le_right _ _
  have hno_fix_small : ∀ θ ∈ Ioo 0 δ_p, Ψ₃ θ p ≠ p := by
    intro θ hθ hfix_θ
    let φ_lin : ℝ → ℝ := fun τ => σ_sgn * (Ψ₃ τ p i₀ - p i₀) + (c_z / 2) * τ
    have hφ_hd : ∀ τ : ℝ, HasDerivAt φ_lin (σ_sgn * g₀ τ + c_z / 2) τ := fun τ =>
      (((hΨ₃_deriv_θ p hp_Wtube τ i₀).sub_const (p i₀)).const_mul σ_sgn).add
        (by simpa using (hasDerivAt_id' τ).const_mul (c_z / 2))
    have hanti : AntitoneOn φ_lin (Icc 0 θ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 θ)
        (fun τ _ => (hφ_hd τ).continuousAt.continuousWithinAt)
        (fun τ _ => (hφ_hd τ).differentiableAt.differentiableWithinAt) ?_
      intro τ hτ
      have hτ_Icc := interior_subset hτ
      rw [(hφ_hd τ).deriv]
      have hdist : dist τ 0 < δ_raw := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ_Icc.1]
        exact lt_of_le_of_lt hτ_Icc.2
          (lt_of_lt_of_le hθ.2 ((min_le_left _ _).trans (half_lt_self hδ_raw_pos).le))
      have hlt : σ_sgn * g₀ τ < -c_z / 2 := hδ_raw_prop hdist
      linarith
    have hle := hanti ⟨le_rfl, hθ.1.le⟩ ⟨hθ.1.le, le_rfl⟩ hθ.1.le
    dsimp [φ_lin] at hle
    rw [hΨ₃_zero p (Or.inr hp_Wtube), hfix_θ, sub_self, mul_zero, zero_add, mul_zero] at hle
    nlinarith [hθ.1]
  let S_per : Set ℝ := Icc δ_p (2 * Real.pi) ∩ {θ : ℝ | Ψ₃ θ p = p}
  have hθ₁_Sper : θ₁ ∈ S_per := ⟨⟨hδ_p_le_θ₁, hθ₁_Ioo.2.le⟩, hθ₁_fix⟩
  have hSper_ne : S_per.Nonempty := ⟨θ₁, hθ₁_Sper⟩
  have hSper_bdd : BddBelow S_per := ⟨δ_p, fun _ hx => hx.1.1⟩
  have hSper_closed : IsClosed S_per :=
    isClosed_Icc.inter (isClosed_eq hψp_cont continuous_const)
  let θ_min : ℝ := sInf S_per
  have hθ_min_mem : θ_min ∈ S_per := hSper_closed.csInf_mem hSper_ne hSper_bdd
  have hθ_min_fix : Ψ₃ θ_min p = p := hθ_min_mem.2
  have hθ_min_le_θ₁ : θ_min ≤ θ₁ := csInf_le hSper_bdd hθ₁_Sper
  have hθ_min_Ioo : θ_min ∈ Ioo 0 (2 * Real.pi) :=
    ⟨lt_of_lt_of_le hδ_p_pos hθ_min_mem.1.1, lt_of_le_of_lt hθ_min_le_θ₁ hθ₁_Ioo.2⟩
  have hθ_min_minimal : ∀ θ ∈ Ioo 0 θ_min, Ψ₃ θ p ≠ p := by
    intro θ hθ hfix
    by_cases hlt : θ < δ_p
    · exact hno_fix_small θ ⟨hθ.1, hlt⟩ hfix
    · push Not at hlt
      have hmem : θ ∈ S_per := ⟨⟨hlt, le_trans hθ.2.le hθ_min_Ioo.2.le⟩, hfix⟩
      exact not_le_of_gt hθ.2 (csInf_le hSper_bdd hmem)
  have hΨ₃_k_fix : ∀ k : ℕ, Ψ₃ ((k : ℝ) * θ_min) p = p := by
    intro k
    induction k with
    | zero => simpa using hΨ₃_zero p (Or.inr hp_Wtube)
    | succ k ih =>
        have hrw : (((k + 1 : ℕ) : ℝ) * θ_min) = θ_min + (k : ℝ) * θ_min := by push_cast; ring
        rw [hrw, hΨ₃_add θ_min ((k : ℝ) * θ_min) p (Or.inr hp_Wtube), ih, hθ_min_fix]
  let m_z : ℤ := Int.floor ((2 * Real.pi) / θ_min)
  have hm_z_ge1 : 1 ≤ m_z := by
    dsimp [m_z]; rw [Int.le_floor]; push_cast
    exact (one_le_div hθ_min_Ioo.1).mpr hθ_min_Ioo.2.le
  let m : ℕ := m_z.toNat
  have hm_cast_z : (m : ℤ) = m_z := Int.toNat_of_nonneg (by omega)
  let r_rem : ℝ := 2 * Real.pi - (m : ℝ) * θ_min
  have hr_rem_nn : 0 ≤ r_rem := by
    have hfl := (le_div_iff₀ hθ_min_Ioo.1).mp (Int.floor_le ((2 * Real.pi) / θ_min))
    have hmc : (m : ℝ) = (m_z : ℝ) := by exact_mod_cast hm_cast_z
    dsimp [m_z] at hmc; rw [← hmc] at hfl
    dsimp [r_rem]; linarith
  have hr_rem_lt : r_rem < θ_min := by
    have hfl := (div_lt_iff₀ hθ_min_Ioo.1).mp (Int.lt_floor_add_one ((2 * Real.pi) / θ_min))
    have hmc : (m : ℝ) = (m_z : ℝ) := by exact_mod_cast hm_cast_z
    dsimp [m_z] at hmc; rw [← hmc] at hfl
    dsimp [r_rem]; linarith
  have hr_rem_fix : Ψ₃ r_rem p = p := by
    have hsum : 2 * Real.pi = r_rem + (m : ℝ) * θ_min := by dsimp [r_rem]; ring
    have h1 := hΨ₃_2pi p hp_Wtube
    rw [hsum, hΨ₃_add r_rem ((m : ℝ) * θ_min) p (Or.inr hp_Wtube), hΨ₃_k_fix m] at h1
    exact h1
  have hr_rem_zero : r_rem = 0 := by
    by_contra hne
    exact hθ_min_minimal r_rem ⟨lt_of_le_of_ne hr_rem_nn (Ne.symm hne), hr_rem_lt⟩ hr_rem_fix
  have h2pi_eq_m : 2 * Real.pi = (m : ℝ) * θ_min := by dsimp [r_rem] at hr_rem_zero; linarith
  have hm_ge2 : 2 ≤ m := by
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by
      have : 1 * θ_min < (m : ℝ) * θ_min := by rw [one_mul, ← h2pi_eq_m]; exact hθ_min_Ioo.2
      exact lt_of_mul_lt_mul_right this hθ_min_Ioo.1.le
    have hm_nat_gt1 : 1 < m := by exact_mod_cast hm_gt1
    omega
  let x₀ : Vec4 := spacetimePoint4 0 p
  have hx₀_W4 : x₀ ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
    (mem_stationaryCylinder4_spacetimePoint4 _ 0 p).mpr (Or.inr hp_Wtube)
  let τ_shift : ℝ := Φ_ext θ_min x₀ 0
  have hΦ_shift1 : Φ_ext θ_min x₀ = stationaryFlow4 τ_shift x₀ := by
    ext μ; fin_cases μ
    · simp [stationaryFlow4, x₀, spacetimePoint4, τ_shift]
    · exact congr_fun hθ_min_fix 0
    · exact congr_fun hθ_min_fix 1
    · exact congr_fun hθ_min_fix 2
  have hΦ_shift_k : ∀ k : ℕ,
      Φ_ext ((k : ℝ) * θ_min) x₀ = stationaryFlow4 ((k : ℝ) * τ_shift) x₀ := by
    intro k
    induction k with
    | zero =>
        simp only [Nat.cast_zero, zero_mul]
        rw [hadm_ext.periodic_flow.flow_zero x₀ hx₀_W4]
        ext μ; refine Fin.cases ?_ (fun i => ?_) μ <;>
          simp [stationaryFlow4, spacetimePoint4, spatialProj4]
    | succ k ih =>
        have hrw : (((k + 1 : ℕ) : ℝ) * θ_min) = θ_min + (k : ℝ) * θ_min := by push_cast; ring
        rw [hrw, hadm_ext.periodic_flow.flow_add θ_min ((k : ℝ) * θ_min) x₀ hx₀_W4, ih,
            hadm_ext.periodic_flow.flow_stationary θ_min ((k : ℝ) * τ_shift) x₀ hx₀_W4,
            hΦ_shift1]
        ext μ; refine Fin.cases ?_ (fun i => ?_) μ
        · simp [stationaryFlow4, spacetimePoint4]; ring
        · simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  have hΦ_fix4 : Φ_ext θ_min x₀ = x₀ := by
    have hm_per := hΦ_shift_k m
    rw [← h2pi_eq_m, hadm_ext.periodic_flow.flow_period x₀ hx₀_W4] at hm_per
    have h0_coord : (0 : ℝ) = 0 + (m : ℝ) * τ_shift := congr_fun hm_per 0
    have hmul0 : (m : ℝ) * τ_shift = 0 := by linarith
    have hm_ne0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hτ0 : τ_shift = 0 := (mul_eq_zero.mp hmul0).resolve_left hm_ne0
    rw [hΦ_shift1, hτ0]
    ext μ; refine Fin.cases ?_ (fun i => ?_) μ <;>
      simp [stationaryFlow4, spacetimePoint4, spatialProj4]
  exact ⟨θ_min, m, hθ_min_Ioo, hm_ge2, h2pi_eq_m, hθ_min_fix, hΨ₃_k_fix, hΦ_fix4⟩

/-- Pure `3 × 3` linear-algebraic `SO(2)` decomposition: if `A` preserves a symmetric
nondegenerate bilinear form `h_p`, fixes `Z_p`, has `0 < A.det` and `A ≠ 1`, and `(Z_p, E 0, E 1)`
forms a basis with `E 0, E 1` `h_p`-orthonormal and `h_p`-orthogonal to `Z_p`, then `A` acts on
`span{E 0, E 1}` as a nontrivial `SO(2)` rotation `(c_θ, s_θ)` with `c_θ² + s_θ² = 1` and
`0 < (1 - c_θ)² + s_θ²`. -/
private lemma so2_normal_block_of_quotient_isometry3
    {h_p A : Matrix (Fin 3) (Fin 3) ℝ} {Z_p : Vec3} {E : Fin 2 → Vec3}
    (hh_symm : h_p.IsSymm) (hh_unit : IsUnit h_p.det)
    (hE_orthZ : ∀ a : Fin 2, bilinForm3 h_p Z_p (E a) = 0)
    (hE_gram : ∀ a b : Fin 2, bilinForm3 h_p (E a) (E b) = if a = b then 1 else 0)
    (hB_unit : IsUnit (Matrix.of fun i (j : Fin 3) =>
      match j with
      | 0 => Z_p i
      | 1 => E 0 i
      | 2 => E 1 i).det)
    (hA_Z : A.mulVec Z_p = Z_p)
    (hA_iso : ∀ u v : Vec3, bilinForm3 h_p (A.mulVec u) (A.mulVec v) = bilinForm3 h_p u v)
    (hA_det_pos : 0 < A.det)
    (hA_ne_one : A ≠ 1) :
    ∃ c_θ s_θ : ℝ,
      A.mulVec (E 0) = c_θ • E 0 + s_θ • E 1 ∧
      A.mulVec (E 1) = (-s_θ) • E 0 + c_θ • E 1 ∧
      c_θ ^ 2 + s_θ ^ 2 = 1 ∧
      0 < (1 - c_θ) ^ 2 + s_θ ^ 2 := by
  let B_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i (j : Fin 3) =>
    match j with
    | 0 => Z_p i
    | 1 => E 0 i
    | 2 => E 1 i
  change IsUnit B_mat.det at hB_unit
  have hbil_symm : ∀ u v : Vec3, bilinForm3 h_p u v = bilinForm3 h_p v u := by
    intro u v
    unfold bilinForm3
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hs : h_p j i = h_p i j := by
      have := congr_fun (congr_fun hh_symm i) j
      simpa [Matrix.transpose_apply] using this
    rw [hs]; ring
  have hbil_eq_zero : ∀ w : Vec3,
      bilinForm3 h_p Z_p w = 0 →
      bilinForm3 h_p (E 0) w = 0 →
      bilinForm3 h_p (E 1) w = 0 → w = 0 := by
    intro w hZ h0 h1
    let M_p : Matrix (Fin 3) (Fin 3) ℝ := B_mat.transpose * h_p
    have hMp_unit : IsUnit M_p.det := by
      dsimp [M_p]; rw [Matrix.det_mul, Matrix.det_transpose]; exact hB_unit.mul hh_unit
    have hMw : M_p.mulVec w = 0 := by
      ext j
      have hrow : (M_p.mulVec w) j = bilinForm3 h_p (fun i => B_mat i j) w := by
        dsimp [M_p, bilinForm3]
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_three]
        ring
      rw [hrow]
      fin_cases j
      · exact hZ
      · exact h0
      · exact h1
    calc w = (M_p⁻¹ * M_p).mulVec w := by rw [Matrix.nonsing_inv_mul M_p hMp_unit, Matrix.one_mulVec]
      _ = M_p⁻¹.mulVec (M_p.mulVec w) := (Matrix.mulVec_mulVec w M_p⁻¹ M_p).symm
      _ = 0 := by rw [hMw, Matrix.mulVec_zero]
  let c_00 : ℝ := bilinForm3 h_p (E 0) (A.mulVec (E 0))
  let c_10 : ℝ := bilinForm3 h_p (E 1) (A.mulVec (E 0))
  let c_01 : ℝ := bilinForm3 h_p (E 0) (A.mulVec (E 1))
  let c_11 : ℝ := bilinForm3 h_p (E 1) (A.mulVec (E 1))
  have hE00 : bilinForm3 h_p (E 0) (E 0) = 1 := by simpa using hE_gram 0 0
  have hE11 : bilinForm3 h_p (E 1) (E 1) = 1 := by simpa using hE_gram 1 1
  have hE01 : bilinForm3 h_p (E 0) (E 1) = 0 := by simpa using hE_gram 0 1
  have hE10 : bilinForm3 h_p (E 1) (E 0) = 0 := by simpa using hE_gram 1 0
  have hbil_lin_r : ∀ (u v₁ v₂ : Vec3) (a₁ a₂ : ℝ),
      bilinForm3 h_p u (a₁ • v₁ + a₂ • v₂) =
        a₁ * bilinForm3 h_p u v₁ + a₂ * bilinForm3 h_p u v₂ := by
    intro u v₁ v₂ a₁ a₂
    unfold bilinForm3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hbil_sub_r : ∀ u v₁ v₂ : Vec3,
      bilinForm3 h_p u (v₁ - v₂) = bilinForm3 h_p u v₁ - bilinForm3 h_p u v₂ := by
    intro u v₁ v₂
    unfold bilinForm3
    simp only [Pi.sub_apply, Fin.sum_univ_three]; ring
  have hAE0 : A.mulVec (E 0) = c_00 • E 0 + c_10 • E 1 := by
    apply sub_eq_zero.mp
    refine hbil_eq_zero _ ?_ ?_ ?_
    · rw [hbil_sub_r, ← hA_Z, hA_iso, hA_Z, hE_orthZ 0, hbil_lin_r, hE_orthZ 0, hE_orthZ 1]
      ring
    · rw [hbil_sub_r, hbil_lin_r, hE00, hE01]; dsimp [c_00]; ring
    · rw [hbil_sub_r, hbil_lin_r, hE10, hE11]; dsimp [c_10]; ring
  have hAE1 : A.mulVec (E 1) = c_01 • E 0 + c_11 • E 1 := by
    apply sub_eq_zero.mp
    refine hbil_eq_zero _ ?_ ?_ ?_
    · rw [hbil_sub_r, ← hA_Z, hA_iso, hA_Z, hE_orthZ 1, hbil_lin_r, hE_orthZ 0, hE_orthZ 1]
      ring
    · rw [hbil_sub_r, hbil_lin_r, hE00, hE01]; dsimp [c_01]; ring
    · rw [hbil_sub_r, hbil_lin_r, hE10, hE11]; dsimp [c_11]; ring
  have hnorm0 : c_00 ^ 2 + c_10 ^ 2 = 1 := by
    have h1 := (hA_iso (E 0) (E 0)).symm
    rw [hE00, hAE0, hbil_lin_r, hbil_symm _ (E 0), hbil_symm _ (E 1), hbil_lin_r, hbil_lin_r,
        hE00, hE01, hE10, hE11] at h1
    linarith
  have hnorm1 : c_01 ^ 2 + c_11 ^ 2 = 1 := by
    have h1 := (hA_iso (E 1) (E 1)).symm
    rw [hE11, hAE1, hbil_lin_r, hbil_symm _ (E 0), hbil_symm _ (E 1), hbil_lin_r, hbil_lin_r,
        hE00, hE01, hE10, hE11] at h1
    linarith
  have horth01 : c_00 * c_01 + c_10 * c_11 = 0 := by
    have h1 := (hA_iso (E 0) (E 1)).symm
    rw [hE01, hAE0, hAE1, hbil_lin_r, hbil_symm _ (E 0), hbil_symm _ (E 1), hbil_lin_r, hbil_lin_r,
        hE00, hE01, hE10, hE11] at h1
    linarith
  let M_blk : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![0, c_00, c_01], ![0, c_10, c_11]]
  have hAB_eq : A * B_mat = B_mat * M_blk := by
    ext i j
    fin_cases j
    · change (A * B_mat) i 0 = (B_mat * M_blk) i 0
      have hl : (A * B_mat) i 0 = (A.mulVec Z_p) i := by
        dsimp [B_mat]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hl, hA_Z]
      dsimp [B_mat, M_blk]; simp [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
    · change (A * B_mat) i 1 = (B_mat * M_blk) i 1
      have hl : (A * B_mat) i 1 = (A.mulVec (E 0)) i := by
        dsimp [B_mat]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hl, hAE0]
      dsimp [B_mat, M_blk]; simp [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]; ring
    · change (A * B_mat) i 2 = (B_mat * M_blk) i 2
      have hl : (A * B_mat) i 2 = (A.mulVec (E 1)) i := by
        dsimp [B_mat]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hl, hAE1]
      dsimp [B_mat, M_blk]; simp [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]; ring
  have hdet_R2_pos : 0 < c_00 * c_11 - c_01 * c_10 := by
    have hd := congr_arg Matrix.det hAB_eq
    rw [Matrix.det_mul, Matrix.det_mul] at hd
    have hM_det : M_blk.det = c_00 * c_11 - c_01 * c_10 := by
      dsimp [M_blk]; rw [Matrix.det_fin_three]; simp [Matrix.of_apply]
    rw [hM_det] at hd
    have hB_ne : B_mat.det ≠ 0 := isUnit_iff_ne_zero.mp hB_unit
    have heq : A.det = c_00 * c_11 - c_01 * c_10 :=
      mul_right_cancel₀ hB_ne (by linarith)
    rwa [← heq]
  have hdet_R2_one : c_00 * c_11 - c_01 * c_10 = 1 := by
    have hid : (c_00 * c_11 - c_01 * c_10) ^ 2 + (c_00 * c_01 + c_10 * c_11) ^ 2 =
        (c_00 ^ 2 + c_10 ^ 2) * (c_01 ^ 2 + c_11 ^ 2) := by ring
    rw [horth01, hnorm0, hnorm1] at hid
    nlinarith [hdet_R2_pos]
  have hc11_eq : c_11 = c_00 := by
    have hid : (c_11 - c_00) ^ 2 + (c_01 + c_10) ^ 2 =
        (c_00 ^ 2 + c_10 ^ 2) + (c_01 ^ 2 + c_11 ^ 2) - 2 * (c_00 * c_11 - c_01 * c_10) := by
      ring
    rw [hnorm0, hnorm1, hdet_R2_one] at hid
    nlinarith [sq_nonneg (c_01 + c_10)]
  have hc01_eq : c_01 = -c_10 := by
    have hid : (c_11 - c_00) ^ 2 + (c_01 + c_10) ^ 2 =
        (c_00 ^ 2 + c_10 ^ 2) + (c_01 ^ 2 + c_11 ^ 2) - 2 * (c_00 * c_11 - c_01 * c_10) := by
      ring
    rw [hnorm0, hnorm1, hdet_R2_one] at hid
    nlinarith [sq_nonneg (c_11 - c_00)]
  have hrot_nontriv : 0 < (1 - c_00) ^ 2 + c_10 ^ 2 := by
    by_contra hle; push Not at hle
    have hc00_1 : c_00 = 1 := by nlinarith [sq_nonneg (1 - c_00), sq_nonneg c_10]
    have hc10_0 : c_10 = 0 := by nlinarith [sq_nonneg (1 - c_00), sq_nonneg c_10]
    have hM_one : M_blk = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M_blk, Matrix.of_apply, hc11_eq, hc01_eq, hc00_1, hc10_0]
    apply hA_ne_one
    have h1 : A * B_mat = B_mat := by rw [hAB_eq, hM_one, Matrix.mul_one]
    calc A = (A * B_mat) * B_mat⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv B_mat hB_unit, Matrix.mul_one]
      _ = 1 := by rw [h1, Matrix.mul_nonsing_inv B_mat hB_unit]
  exact ⟨c_00, c_10, hAE0, by rw [hc01_eq, hc11_eq] at hAE1; exact hAE1, hnorm0, hrot_nontriv⟩

/-- Minimal spatial subperiod `θ_min = 2π / m` (`2 ≤ m`) and nontrivial `SO(2)` normal rotation
`A = jacMatrix3 (Ψ₃ θ_min) p` (`0 < (1 - c_θ)² + s_θ²`) when the `2π`-periodic spatial orbit
`θ ↦ Ψ₃ θ p` of `p ∈ frontier H ∩ S.openErgoregion3` admits an interior return
`∃ θ ∈ Ioo 0 (2 * Real.pi), Ψ₃ θ p = p` (Radu Proposition 4.9, pages 45–46, eqs. `(4.71)–(4.73)`). -/
private lemma subperiod_spatial_orbit_nontrivial_rotation4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    {O W_tube : Set Vec3} {Z_ext : VecField4} {Φ_ext : ℝ → Vec4 → Vec4}
    (hO_sdiff : O \ H = O ∩ extDomain3 S P H)
    (hWtube_open : IsOpen W_tube) (hWtube_conn : IsConnected W_tube)
    (hWtube_O : W_tube ⊆ O) (hp_Wtube : p ∈ W_tube)
    (hadm_ext : IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext)
    (hΦext_Wtube : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube,
      Φ_ext θ x ∈ stationaryCylinder4 W_tube)
    (hag_W : ∀ x ∈ stationaryCylinder4 (extDomain3 S P H),
      Z_ext x = Z x ∧ ∀ θ : ℝ, Φ_ext θ x = Φ θ x)
    (hρ_pos : 0 < Real.sqrt
      (orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 p)))
    (hZ_norm : quadForm3 (quotientMetric3 S p)
      (spatialProj4 (Z_ext (spacetimePoint4 0 p))) =
      -(Real.sqrt (orbitAreaInvariant4 stationaryVec4 Z_ext S.g (spacetimePoint4 0 p))) ^ 2)
    (E : Fin 2 → Vec3)
    (hE_orthZ : ∀ a : Fin 2, bilinForm3 (quotientMetric3 S p)
      (spatialProj4 (Z_ext (spacetimePoint4 0 p))) (E a) = 0)
    (hE_gram : ∀ a b : Fin 2,
      bilinForm3 (quotientMetric3 S p) (E a) (E b) = if a = b then 1 else 0)
    (hB_unit : IsUnit (Matrix.of fun i (j : Fin 3) =>
      match j with
      | 0 => spatialProj4 (Z_ext (spacetimePoint4 0 p)) i
      | 1 => E 0 i
      | 2 => E 1 i).det)
    (h_sub : ∃ θ ∈ Ioo 0 (2 * Real.pi),
      spatialProj4 (Φ_ext θ (spacetimePoint4 0 p)) = p) :
    let Z₃_ext : VecField3 := fun q => spatialProj4 (Z_ext (spacetimePoint4 0 q))
    let Ψ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ_ext θ (spacetimePoint4 0 q))
    ∃ (θ_min : ℝ) (m : ℕ) (c_θ s_θ : ℝ),
      let A : Matrix (Fin 3) (Fin 3) ℝ := jacMatrix3 (Ψ₃ θ_min) p
      θ_min ∈ Ioo 0 (2 * Real.pi) ∧
      2 ≤ m ∧
      2 * Real.pi = (m : ℝ) * θ_min ∧
      Ψ₃ θ_min p = p ∧
      A ^ m = 1 ∧
      A.mulVec (Z₃_ext p) = Z₃_ext p ∧
      A.mulVec (E 0) = c_θ • E 0 + s_θ • E 1 ∧
      A.mulVec (E 1) = (-s_θ) • E 0 + c_θ • E 1 ∧
      c_θ ^ 2 + s_θ ^ 2 = 1 ∧
      0 < (1 - c_θ) ^ 2 + s_θ ^ 2 := by
  intro Z₃_ext Ψ₃
  let h : Sym2Field3 := quotientMetric3 S
  let B_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i (j : Fin 3) =>
    match j with
    | 0 => Z₃_ext p i
    | 1 => E 0 i
    | 2 => E 1 i
  change IsUnit B_mat.det at hB_unit
  obtain ⟨hΨ₃_cd, hΨ₃_zero, _, hΨ₃_add, hpb4_eq, hΨ₃_iso, _⟩ :=
    spatial_flow_pullbackMetric3_and_jac_bound S hadm_ext.W_open
      (hadm_ext.W_sub_Q.trans S.Q_sub_Ω₃) hadm_ext.periodic_flow.toIsPeriodicKillingFlow4
  change (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec3 => Ψ₃ x.1 x.2 i)
    (Set.univ ×ˢ (extDomain3 S P H ∪ W_tube))) at hΨ₃_cd
  change (∀ q ∈ extDomain3 S P H ∪ W_tube, Ψ₃ 0 q = q) at hΨ₃_zero
  change (∀ t₁ t₂ : ℝ, ∀ q ∈ extDomain3 S P H ∪ W_tube,
    Ψ₃ (t₁ + t₂) q = Ψ₃ t₁ (Ψ₃ t₂ q)) at hΨ₃_add
  change (∀ t : ℝ, ∀ q ∈ extDomain3 S P H ∪ W_tube,
    pullbackMetric3 h (Ψ₃ t) q = h q) at hΨ₃_iso
  have hΨ₃_maps_Wtube : ∀ t : ℝ, ∀ q ∈ W_tube, Ψ₃ t q ∈ W_tube := fun t q hq =>
    hΦext_Wtube t (spacetimePoint4 0 q)
      ((mem_stationaryCylinder4_spacetimePoint4 W_tube 0 q).mpr hq)
  have hΨ₃_2pi : ∀ q ∈ W_tube, Ψ₃ (2 * Real.pi) q = q := by
    intro q hq
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
    dsimp [Ψ₃]
    rw [hadm_ext.periodic_flow.flow_period _ hx0]; rfl
  have hΨ₃_t_cd : ∀ (t : ℝ) (i : Fin 3),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ₃ t q i) W_tube := fun t i =>
    (hΨ₃_cd i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hq => ⟨trivial, Or.inr hq⟩)
  have hZext_time : ∀ q ∈ W_tube, ∀ t : ℝ,
      Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q) := by
    intro q hq t
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
    have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ t q).mpr (Or.inr hq)
    have hsf : stationaryFlow4 t (spacetimePoint4 0 q) = spacetimePoint4 t q := by
      ext μ; fin_cases μ
      · simp [stationaryFlow4, spacetimePoint4]
      · rfl
      · rfl
      · rfl
    ext μ
    rw [← hadm_ext.periodic_flow.flow_generator _ hxt μ,
        ← hadm_ext.periodic_flow.flow_generator _ hx0 μ, ← hsf]
    have hfn : (fun s => Φ_ext s (stationaryFlow4 t (spacetimePoint4 0 q)) μ) =
        fun s => stationaryFlow4 t (Φ_ext s (spacetimePoint4 0 q)) μ := by
      ext s; rw [hadm_ext.periodic_flow.flow_stationary s t _ hx0]
    rw [hfn]
    fin_cases μ
    · change deriv (fun s => Φ_ext s (spacetimePoint4 0 q) 0 + t) 0 = _
      exact deriv_add_const t
    · rfl
    · rfl
    · rfl
  have hΨ₃_deriv_θ : ∀ q ∈ W_tube, ∀ (s : ℝ) (i : Fin 3),
      HasDerivAt (fun τ => Ψ₃ τ q i) (Z₃_ext (Ψ₃ s q) i) s := by
    intro q hq s i
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
    have hd := hadm_ext.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow
      (isOpen_stationaryCylinder4 hadm_ext.W_open) hx0 s i.succ
    let y := Φ_ext s (spacetimePoint4 0 q)
    have hy_eta : y = spacetimePoint4 (y 0) (Ψ₃ s q) := by ext μ; fin_cases μ <;> rfl
    have hZ_eq : Z_ext y i.succ = Z₃_ext (Ψ₃ s q) i := by
      change Z_ext y i.succ = Z_ext (spacetimePoint4 0 (Ψ₃ s q)) i.succ
      rw [hy_eta, hZext_time (Ψ₃ s q) (hΨ₃_maps_Wtube s q hq) (y 0)]
    rwa [hZ_eq] at hd
  have hΨ₃_jac_add : ∀ t₁ t₂ : ℝ, ∀ q ∈ W_tube,
      jacMatrix3 (Ψ₃ (t₁ + t₂)) q = jacMatrix3 (Ψ₃ t₁) (Ψ₃ t₂ q) * jacMatrix3 (Ψ₃ t₂) q := by
    intro t₁ t₂ q hq
    have hqt₂ : Ψ₃ t₂ q ∈ W_tube := hΨ₃_maps_Wtube t₂ q hq
    ext i j
    have hev : (fun w => Ψ₃ (t₁ + t₂) w i) =ᶠ[𝓝 q] fun w => Ψ₃ t₁ (Ψ₃ t₂ w) i := by
      filter_upwards [hWtube_open.mem_nhds hq] with w hw
      exact congr_fun (hΨ₃_add t₁ t₂ w (Or.inr hw)) i
    change pderiv3 j (fun w => Ψ₃ (t₁ + t₂) w i) q = _
    rw [pderiv3_eq_of_eventuallyEq hev j]
    have hc := pderiv3_comp_vec3
      (((hΨ₃_t_cd t₁ i).contDiffAt (hWtube_open.mem_nhds hqt₂)).of_le (by simp)
        |>.differentiableAt one_ne_zero)
      (fun k => (((hΨ₃_t_cd t₂ k).contDiffAt (hWtube_open.mem_nhds hq)).of_le (by simp)
        |>.differentiableAt one_ne_zero)) j
    rw [hc]
    simp only [jacMatrix3, Matrix.mul_apply, Matrix.of_apply, mul_comm]
  have hΨ₃_jac_zero : ∀ q ∈ W_tube, jacMatrix3 (Ψ₃ 0) q = 1 := by
    intro q hq; ext i j
    have hev : (fun w => Ψ₃ 0 w i) =ᶠ[𝓝 q] fun w => w i := by
      filter_upwards [hWtube_open.mem_nhds hq] with w hw
      exact congr_fun (hΨ₃_zero w (Or.inr hw)) i
    change pderiv3 j (fun w => Ψ₃ 0 w i) q = _
    rw [pderiv3_eq_of_eventuallyEq hev j]
    unfold pderiv3
    have hpr := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
      (x := q)).fderiv
    change fderiv ℝ (fun w : Vec3 => w i) q = _ at hpr
    rw [hpr]; simp [basisVec3, Matrix.one_apply]
  have hΨ₃_det_unit : ∀ t : ℝ, ∀ q ∈ W_tube, IsUnit (jacMatrix3 (Ψ₃ t) q).det := by
    intro t q hq
    have hmul : jacMatrix3 (Ψ₃ (-t)) (Ψ₃ t q) * jacMatrix3 (Ψ₃ t) q = 1 := by
      rw [← hΨ₃_jac_add (-t) t q hq, neg_add_cancel, hΨ₃_jac_zero q hq]
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have hd := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  -- 1 & 2. Minimal positive spatial period `θ_min = 2π / m` (`2 ≤ m`) and `4D` fixed point
  have hZ_ne : Z₃_ext p ≠ 0 := by
    intro h0
    have hq0 : quadForm3 (h p) (Z₃_ext p) = 0 := by
      rw [h0]; unfold quadForm3 bilinForm3; simp
    rw [hZ_norm] at hq0
    nlinarith [sq_pos_of_pos hρ_pos]
  obtain ⟨θ_min, m, hθ_min_Ioo, hm_ge2, h2pi_eq_m, hθ_min_fix, hΨ₃_k_fix, hΦ_fix4⟩ :=
    exists_minimal_subperiod_spatial_orbit4 hWtube_open hp_Wtube hadm_ext hΦext_Wtube hZ_ne
      hΨ₃_cd hΨ₃_zero hΨ₃_add hΨ₃_deriv_θ h_sub
  change Ψ₃ θ_min p = p at hθ_min_fix
  change ∀ k : ℕ, Ψ₃ ((k : ℝ) * θ_min) p = p at hΨ₃_k_fix
  -- 3. Properties of `A = jacMatrix3 (Ψ₃ θ_min) p`: `A ^ m = 1`, `A Z₃ = Z₃`, `0 < A.det`
  let A : Matrix (Fin 3) (Fin 3) ℝ := jacMatrix3 (Ψ₃ θ_min) p
  have hA_pow_k : ∀ k : ℕ, jacMatrix3 (Ψ₃ ((k : ℝ) * θ_min)) p = A ^ k := by
    intro k
    induction k with
    | zero => simpa using hΨ₃_jac_zero p hp_Wtube
    | succ k ih =>
        have hrw : (((k + 1 : ℕ) : ℝ) * θ_min) = θ_min + (k : ℝ) * θ_min := by push_cast; ring
        rw [hrw, hΨ₃_jac_add θ_min ((k : ℝ) * θ_min) p hp_Wtube, hΨ₃_k_fix k, ih, pow_succ']
  have hA_pow_m : A ^ m = 1 := by
    rw [← hA_pow_k m, ← h2pi_eq_m]
    ext i j
    have hev : (fun w => Ψ₃ (2 * Real.pi) w i) =ᶠ[𝓝 p] fun w => w i := by
      filter_upwards [hWtube_open.mem_nhds hp_Wtube] with w hw
      exact congr_fun (hΨ₃_2pi w hw) i
    change pderiv3 j (fun w => Ψ₃ (2 * Real.pi) w i) p = _
    rw [pderiv3_eq_of_eventuallyEq hev j]
    unfold pderiv3
    have hpr := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
      (x := p)).fderiv
    change fderiv ℝ (fun w : Vec3 => w i) p = _ at hpr
    rw [hpr]; simp [basisVec3, Matrix.one_apply]
  have hA_Z : A.mulVec (Z₃_ext p) = Z₃_ext p := by
    ext i
    have hd_Ψ : DifferentiableAt ℝ (fun q => Ψ₃ θ_min q i) (Ψ₃ 0 p) := by
      rw [hΨ₃_zero p (Or.inr hp_Wtube)]
      exact (((hΨ₃_t_cd θ_min i).contDiffAt (hWtube_open.mem_nhds hp_Wtube)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hc1 := hasDerivAt_comp_vec3 hd_Ψ (hΨ₃_deriv_θ p hp_Wtube 0)
    rw [hΨ₃_zero p (Or.inr hp_Wtube)] at hc1
    have hcurve : (fun s : ℝ => Ψ₃ θ_min (Ψ₃ s p) i) = fun s : ℝ => Ψ₃ (θ_min + s) p i := by
      ext s; exact congr_fun (hΨ₃_add θ_min s p (Or.inr hp_Wtube)).symm i
    rw [hcurve] at hc1
    have hshift_hd : HasDerivAt (fun s : ℝ => θ_min + s) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add θ_min
    have h0_add : θ_min + (0 : ℝ) = θ_min := add_zero θ_min
    have hψ_at_θ : HasDerivAt (fun τ : ℝ => Ψ₃ τ p i) (Z₃_ext p i) (θ_min + 0) := by
      rw [h0_add]
      have h1 := hΨ₃_deriv_θ p hp_Wtube θ_min i
      rwa [hθ_min_fix] at h1
    have hc2 : HasDerivAt (fun s : ℝ => Ψ₃ (θ_min + s) p i) (Z₃_ext p i * 1) 0 :=
      hψ_at_θ.comp (0 : ℝ) hshift_hd
    rw [mul_one] at hc2
    have heq := hc1.unique hc2
    have hdd_eq : dirDeriv3 (fun q => Ψ₃ θ_min q i) p (Z₃_ext p) = (A.mulVec (Z₃_ext p)) i := by
      dsimp [dirDeriv3, A, jacMatrix3, Matrix.mulVec, dotProduct]
      simp only [Fin.sum_univ_three]; ring
    rwa [← hdd_eq]
  have hA_iso : ∀ u v : Vec3,
      bilinForm3 (h p) (A.mulVec u) (A.mulVec v) = bilinForm3 (h p) u v := by
    intro u v
    have hbil_dot : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : Vec3),
        bilinForm3 M x y = dotProduct x (M.mulVec y) := by
      intro M x y; unfold bilinForm3
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have hdot_tr : ∀ (x y : Vec3),
        dotProduct (A.mulVec x) y = dotProduct x (A.transpose.mulVec y) := by
      intro x y
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hiso := hΨ₃_iso θ_min p (Or.inr hp_Wtube)
    unfold pullbackMetric3 at hiso
    rw [hθ_min_fix] at hiso
    calc bilinForm3 (h p) (A.mulVec u) (A.mulVec v)
        = dotProduct (A.mulVec u) ((h p).mulVec (A.mulVec v)) := hbil_dot _ _ _
      _ = dotProduct u (A.transpose.mulVec ((h p).mulVec (A.mulVec v))) := hdot_tr _ _
      _ = dotProduct u ((A.transpose * h p * A).mulVec v) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = bilinForm3 (A.transpose * h p * A) u v := (hbil_dot _ _ _).symm
      _ = bilinForm3 (h p) u v := by rw [hiso]
  have hA_det_pos : 0 < A.det := by
    let F_fl : Fin 3 → Vec4 → ℝ := fun i z => Ψ₃ (z 0) (spatialProj4 z) i
    have hFfl_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (F_fl i) (stationaryCylinder4 W_tube) := by
      intro i
      have harg : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 0, spatialProj4 z)) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff).prodMk
          contDiff_spatialProj4
      exact (hΨ₃_cd i).comp harg.contDiffOn fun _ hz => ⟨trivial, Or.inr hz⟩
    let L_emb : Vec3 →L[ℝ] Vec4 :=
      ContinuousLinearMap.pi fun μ =>
        Fin.cases 0 (fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) μ
    have hLemb_bv : ∀ a : Fin 3, L_emb (basisVec3 a) = basisVec4 a.succ := by
      intro a; ext μ; refine Fin.cases ?_ (fun k => ?_) μ
      · simp [L_emb, basisVec4, (Fin.succ_ne_zero a).symm]
      · simp [L_emb, basisVec3, basisVec4]
    have hjac_eq_pd4 : ∀ (s : ℝ) (i a : Fin 3),
        jacMatrix3 (Ψ₃ s) p i a = pderiv4 a.succ (F_fl i) (spacetimePoint4 s p) := by
      intro s i a
      have hzs_W : spacetimePoint4 s p ∈ stationaryCylinder4 W_tube :=
        (mem_stationaryCylinder4_spacetimePoint4 W_tube s p).mpr hp_Wtube
      have hF_d : DifferentiableAt ℝ (F_fl i) (spacetimePoint4 s p) :=
        (((hFfl_cd i).contDiffAt
          ((isOpen_stationaryCylinder4 hWtube_open).mem_nhds hzs_W)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hsp_eq : (fun q : Vec3 => spacetimePoint4 s q) =
          fun q : Vec3 => spacetimePoint4 s 0 + L_emb q := by
        ext q μ; refine Fin.cases ?_ (fun k => ?_) μ <;> simp [spacetimePoint4, L_emb]
      have hsp_fd : HasFDerivAt (fun q : Vec3 => spacetimePoint4 s q) L_emb p := by
        rw [hsp_eq]; exact (L_emb.hasFDerivAt (x := p)).const_add (spacetimePoint4 s 0)
      have hc : HasFDerivAt (fun q : Vec3 => Ψ₃ s q i)
          ((fderiv ℝ (F_fl i) (spacetimePoint4 s p)).comp L_emb) p := by
        have hcomp_eq : (fun q : Vec3 => Ψ₃ s q i) =
            (F_fl i) ∘ (fun q : Vec3 => spacetimePoint4 s q) := by
          ext q; dsimp [F_fl, Function.comp]
          have hpr : spatialProj4 (spacetimePoint4 s q) = q := by ext k; rfl
          rw [hpr]
        rw [hcomp_eq]
        exact hF_d.hasFDerivAt.comp p hsp_fd
      change pderiv3 a (fun q => Ψ₃ s q i) p = _
      unfold pderiv3 pderiv4
      rw [hc.fderiv, ContinuousLinearMap.comp_apply, hLemb_bv a]
    have hJ_entry_cont : ∀ i a : Fin 3, Continuous (fun s : ℝ => jacMatrix3 (Ψ₃ s) p i a) := by
      intro i a
      have hfn : (fun s : ℝ => jacMatrix3 (Ψ₃ s) p i a) =
          fun s : ℝ => pderiv4 a.succ (F_fl i) (spacetimePoint4 s p) := by
        ext s; exact hjac_eq_pd4 s i a
      rw [hfn]
      have hsp_cont : Continuous (fun s : ℝ => spacetimePoint4 s p) :=
        (contDiff_spacetimePoint4.comp (contDiff_id.prodMk contDiff_const)).continuous
      refine continuous_iff_continuousAt.mpr fun s => ?_
      have hzs_W : spacetimePoint4 s p ∈ stationaryCylinder4 W_tube :=
        (mem_stationaryCylinder4_spacetimePoint4 W_tube s p).mpr hp_Wtube
      have hpd_ca : ContinuousAt (pderiv4 a.succ (F_fl i)) (spacetimePoint4 s p) :=
        (contDiffAt_pderiv4 (n := 1) a.succ
          ((hFfl_cd i).contDiffAt ((isOpen_stationaryCylinder4 hWtube_open).mem_nhds hzs_W))
          (by simp)).continuousAt
      exact hpd_ca.comp (f := fun s => spacetimePoint4 s p) hsp_cont.continuousAt
    let g_det : ℝ → ℝ := fun s => (jacMatrix3 (Ψ₃ s) p).det
    have hg_det_cont : Continuous g_det := by
      have hfn : g_det = fun s =>
          jacMatrix3 (Ψ₃ s) p 0 0 * (jacMatrix3 (Ψ₃ s) p 1 1 * jacMatrix3 (Ψ₃ s) p 2 2 -
            jacMatrix3 (Ψ₃ s) p 1 2 * jacMatrix3 (Ψ₃ s) p 2 1) -
          jacMatrix3 (Ψ₃ s) p 0 1 * (jacMatrix3 (Ψ₃ s) p 1 0 * jacMatrix3 (Ψ₃ s) p 2 2 -
            jacMatrix3 (Ψ₃ s) p 1 2 * jacMatrix3 (Ψ₃ s) p 2 0) +
          jacMatrix3 (Ψ₃ s) p 0 2 * (jacMatrix3 (Ψ₃ s) p 1 0 * jacMatrix3 (Ψ₃ s) p 2 1 -
            jacMatrix3 (Ψ₃ s) p 1 1 * jacMatrix3 (Ψ₃ s) p 2 0) := by
        ext s; dsimp [g_det]; rw [Matrix.det_fin_three]; ring
      rw [hfn]
      exact (((hJ_entry_cont 0 0).mul
        (((hJ_entry_cont 1 1).mul (hJ_entry_cont 2 2)).sub
          ((hJ_entry_cont 1 2).mul (hJ_entry_cont 2 1)))).sub
        ((hJ_entry_cont 0 1).mul
          (((hJ_entry_cont 1 0).mul (hJ_entry_cont 2 2)).sub
            ((hJ_entry_cont 1 2).mul (hJ_entry_cont 2 0))))).add
        ((hJ_entry_cont 0 2).mul
          (((hJ_entry_cont 1 0).mul (hJ_entry_cont 2 1)).sub
            ((hJ_entry_cont 1 1).mul (hJ_entry_cont 2 0))))
    have hg0 : g_det 0 = 1 := by dsimp [g_det]; rw [hΨ₃_jac_zero p hp_Wtube, Matrix.det_one]
    by_contra hnot_pos; push Not at hnot_pos
    have h0_mem : (0 : ℝ) ∈ Icc (g_det θ_min) (g_det 0) := ⟨hnot_pos, by rw [hg0]; exact zero_le_one⟩
    obtain ⟨s₀, _, hs₀_eq⟩ :=
      intermediate_value_Icc' hθ_min_Ioo.1.le hg_det_cont.continuousOn h0_mem
    exact isUnit_iff_ne_zero.mp (hΨ₃_det_unit s₀ p hp_Wtube) hs₀_eq
  -- 4 & 5. `SO(2)` representation on `span{E 0, E 1}` and nontriviality via 4D rigidity
  have hh_symm : (h p).IsSymm := (isLorentzianMatrix3_quotientMetric3 S hp.2).symm
  have hh_unit : IsUnit (h p).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (isLorentzianMatrix3_quotientMetric3 S hp.2).det_neg)
  have hA_ne_one : A ≠ 1 :=
    subperiod_spatial_orbit_jac_ne_one4 hfam hp hO_sdiff hWtube_open hWtube_conn
      hWtube_O hp_Wtube hadm_ext hag_W hpb4_eq hθ_min_Ioo hΦ_fix4
  obtain ⟨c_00, c_10, hAE0, hAE1, hnorm0, hrot_nontriv⟩ :=
    so2_normal_block_of_quotient_isometry3 hh_symm hh_unit hE_orthZ hE_gram hB_unit
      hA_Z hA_iso hA_det_pos hA_ne_one
  exact ⟨θ_min, m, c_00, c_10, hθ_min_Ioo, hm_ge2, h2pi_eq_m, hθ_min_fix, hA_pow_m, hA_Z,
    hAE0, hAE1, hnorm0, hrot_nontriv⟩

/-- Under a minimal subperiod return `Ψ₃ θ_min p = p` (`2 ≤ m`) with nontrivial `SO(2)` normal
rotation `A = jacMatrix3 (Ψ₃ θ_min) p` (`0 < (1 - c_θ)² + s_θ²`), every exterior normal vector
`β ∈ extNormalCone3 H p` is Euclidean-orthogonal to `Z₃_ext p` and satisfies
`-β ∈ extNormalCone3 H p` (since `∑_{k < m} (Aᵀ)^k β ∈ extNormalCone3 H p` is fixed by `Aᵀ`,
orthogonal to `Z₃_ext p`, and hence `0`). -/
private lemma extNormalCone3_symm_of_subperiod_rotation4
    {H W_tube : Set Vec3} (hWtube_open : IsOpen W_tube)
    {p : Vec3} (hp_H : p ∈ H) (hp_Wtube : p ∈ W_tube)
    {Z₃_ext : VecField3} {Ψ₃ : ℝ → Vec3 → Vec3}
    (hΨ₃_zero : ∀ q ∈ W_tube, Ψ₃ 0 q = q)
    (hΨ₃_t_cd : ∀ (t : ℝ) (i : Fin 3), ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ₃ t q i) W_tube)
    (hΨ₃_deriv_θ : ∀ q ∈ W_tube, ∀ (s : ℝ) (i : Fin 3),
      HasDerivAt (fun τ => Ψ₃ τ q i) (Z₃_ext (Ψ₃ s q) i) s)
    (hψp_cont : Continuous (fun τ : ℝ => Ψ₃ τ p))
    (hΨ₃_pres_H : ∀ θ : ℝ, ∀ q ∈ W_tube, Ψ₃ θ q ∈ H ↔ q ∈ H)
    {E : Fin 2 → Vec3}
    (hB_unit : IsUnit (Matrix.of fun i (j : Fin 3) =>
      match j with
      | 0 => Z₃_ext p i
      | 1 => E 0 i
      | 2 => E 1 i).det)
    {θ_min : ℝ} {m : ℕ} {c_θ s_θ : ℝ}
    (hm_ge2 : 2 ≤ m) (hθ_min_fix : Ψ₃ θ_min p = p)
    (hA_pow_m : (jacMatrix3 (Ψ₃ θ_min) p) ^ m = 1)
    (hAE0 : (jacMatrix3 (Ψ₃ θ_min) p).mulVec (E 0) = c_θ • E 0 + s_θ • E 1)
    (hAE1 : (jacMatrix3 (Ψ₃ θ_min) p).mulVec (E 1) = (-s_θ) • E 0 + c_θ • E 1)
    (hrot_nontriv : 0 < (1 - c_θ) ^ 2 + s_θ ^ 2) :
    (∀ β ∈ extNormalCone3 H p, euclidDot3 β (Z₃_ext p) = 0) ∧
    (∀ β ∈ extNormalCone3 H p, -β ∈ extNormalCone3 H p) := by
  let B_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i (j : Fin 3) =>
    match j with
    | 0 => Z₃_ext p i
    | 1 => E 0 i
    | 2 => E 1 i
  change IsUnit B_mat.det at hB_unit
  let A : Matrix (Fin 3) (Fin 3) ℝ := jacMatrix3 (Ψ₃ θ_min) p
  change A ^ m = 1 at hA_pow_m
  change A.mulVec (E 0) = c_θ • E 0 + s_θ • E 1 at hAE0
  change A.mulVec (E 1) = (-s_θ) • E 0 + c_θ • E 1 at hAE1
  have hcone_orthZ : ∀ β ∈ extNormalCone3 H p, euclidDot3 β (Z₃_ext p) = 0 := by
    intro β ⟨r_β, C_β, hr_β, _, hbd_β⟩
    let φ_β : ℝ → ℝ := fun t => C_β * euclidSqFin 3 (Ψ₃ t p - p) - euclidDot3 β (Ψ₃ t p - p)
    have hφ0 : φ_β 0 = 0 := by
      dsimp [φ_β]; rw [hΨ₃_zero p hp_Wtube, sub_self]
      unfold euclidSqFin euclidDot3; simp
    have hev_ball : ∀ᶠ t : ℝ in 𝓝 0, Ψ₃ t p ∈ euclidBall3 p r_β :=
      hψp_cont.continuousAt.eventually
        ((isOpen_euclidBall3 p r_β).mem_nhds (by
          dsimp only []; rw [hΨ₃_zero p hp_Wtube]; exact mem_euclidBall3_self p hr_β))
    have hloc : IsLocalMin φ_β 0 := by
      filter_upwards [hev_ball] with t ht
      rw [hφ0]
      have ht_H : Ψ₃ t p ∈ H := (hΨ₃_pres_H t p hp_Wtube).mpr hp_H
      have hle := hbd_β (Ψ₃ t p) ⟨ht_H, ht⟩
      dsimp [φ_β]; linarith
    have hdiff_hd : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => Ψ₃ t p i - p i) (Z₃_ext p i) 0 := by
      intro i
      have h1 := (hΨ₃_deriv_θ p hp_Wtube 0 i).sub_const (p i)
      rwa [hΨ₃_zero p hp_Wtube] at h1
    have hsq_hd : HasDerivAt (fun t : ℝ => euclidSqFin 3 (Ψ₃ t p - p)) 0 0 := by
      have hfn : (fun t : ℝ => euclidSqFin 3 (Ψ₃ t p - p)) =
          fun t : ℝ => ∑ i : Fin 3, (Ψ₃ t p i - p i) * (Ψ₃ t p i - p i) := by
        ext t; unfold euclidSqFin; simp [sq]
      rw [hfn]
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (hdiff_hd i).mul (hdiff_hd i)
      refine hs.congr_deriv ?_
      rw [hΨ₃_zero p hp_Wtube]; simp
    have hdot_hd : HasDerivAt (fun t : ℝ => euclidDot3 β (Ψ₃ t p - p))
        (euclidDot3 β (Z₃_ext p)) 0 := by
      have hfn : (fun t : ℝ => euclidDot3 β (Ψ₃ t p - p)) =
          fun t : ℝ => ∑ i : Fin 3, β i * (Ψ₃ t p i - p i) := rfl
      rw [hfn]
      exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (hdiff_hd i).const_mul (β i)).congr_deriv rfl
    have hφ_hd : HasDerivAt φ_β (C_β * 0 - euclidDot3 β (Z₃_ext p)) 0 :=
      (hsq_hd.const_mul C_β).sub hdot_hd
    have h0_eq := hloc.hasDerivAt_eq_zero hφ_hd
    linarith
  have hcone_AT : ∀ β ∈ extNormalCone3 H p, A.transpose.mulVec β ∈ extNormalCone3 H p := by
    intro β ⟨r_β, C_β, hr_β, _, hbd_β⟩
    let V_β : Set Vec3 := {y ∈ W_tube | Ψ₃ θ_min y ∈ euclidBall3 p r_β}
    have hVβ_open : IsOpen V_β :=
      (continuousOn_pi.mpr fun i => (hΨ₃_t_cd θ_min i).continuousOn).isOpen_inter_preimage
        hWtube_open (isOpen_euclidBall3 p r_β)
    have hp_Vβ : p ∈ V_β := ⟨hp_Wtube, by rw [hθ_min_fix]; exact mem_euclidBall3_self p hr_β⟩
    let g_fn : Fin 3 → Vec3 → ℝ := fun i y => Ψ₃ θ_min y i - p i
    have hgi_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (g_fn i) V_β := fun i =>
      ((hΨ₃_t_cd θ_min i).mono fun _ hy => hy.1).sub contDiffOn_const
    have hgi_p : ∀ i : Fin 3, g_fn i p = 0 := fun i => by dsimp [g_fn]; rw [hθ_min_fix, sub_self]
    let F_β : Vec3 → ℝ := fun y =>
      C_β * euclidSqFin 3 (Ψ₃ θ_min y - p) - euclidDot3 β (Ψ₃ θ_min y - p)
    have hFβ_eq : F_β = fun y =>
        C_β * (g_fn 0 y * g_fn 0 y + g_fn 1 y * g_fn 1 y + g_fn 2 y * g_fn 2 y) -
        (β 0 * g_fn 0 y + β 1 * g_fn 1 y + β 2 * g_fn 2 y) := by
      ext y; dsimp [F_β, g_fn]; unfold euclidSqFin euclidDot3
      simp only [Fin.sum_univ_three, sq, Pi.sub_apply]
    have hFβ_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_β V_β := by
      rw [hFβ_eq]
      exact (contDiffOn_const.mul
        ((((hgi_cd 0).mul (hgi_cd 0)).add ((hgi_cd 1).mul (hgi_cd 1))).add
          ((hgi_cd 2).mul (hgi_cd 2)))).sub
        (((contDiffOn_const.mul (hgi_cd 0)).add (contDiffOn_const.mul (hgi_cd 1))).add
          (contDiffOn_const.mul (hgi_cd 2)))
    have hFβ_p : F_β p = 0 := by rw [hFβ_eq]; simp [hgi_p]
    have hFβ_H : ∀ y ∈ V_β ∩ H, 0 ≤ F_β y := by
      intro y ⟨⟨hyW, hyB⟩, hyH⟩
      have hΨH : Ψ₃ θ_min y ∈ H := (hΨ₃_pres_H θ_min y hyW).mpr hyH
      have hle := hbd_β (Ψ₃ θ_min y) ⟨hΨH, hyB⟩
      dsimp [F_β]; linarith
    have hmem := neg_grad_mem_extNormalCone3_of_support4 hVβ_open hp_Vβ hFβ_cd hFβ_p hFβ_H
    have hgrad_eq : (fun k : Fin 3 => -pderiv3 k F_β p) = A.transpose.mulVec β := by
      ext k
      have hd_Ψ : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => Ψ₃ θ_min y i) p := fun i =>
        (((hΨ₃_t_cd θ_min i).contDiffAt (hWtube_open.mem_nhds hp_Wtube)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hfd_g : ∀ i : Fin 3,
          HasFDerivAt (g_fn i) (fderiv ℝ (fun y => Ψ₃ θ_min y i) p) p := fun i =>
        (hd_Ψ i).hasFDerivAt.sub_const (p i)
      have hhf0 := (((((hfd_g 0).mul (hfd_g 0)).add ((hfd_g 1).mul (hfd_g 1))).add
        ((hfd_g 2).mul (hfd_g 2))).const_mul C_β).sub
        (((((hfd_g 0).const_mul (β 0)).add ((hfd_g 1).const_mul (β 1)))).add
          ((hfd_g 2).const_mul (β 2)))
      have hhf : HasFDerivAt F_β _ p :=
        hhf0.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by
          ext y; dsimp [F_β, g_fn]; unfold euclidSqFin euclidDot3
          simp only [Fin.sum_univ_three, sq, Pi.sub_apply]))
      unfold pderiv3
      rw [hhf.fderiv]
      simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hgi_p,
        zero_mul, mul_zero, add_zero, zero_sub, neg_neg]
      dsimp [A, jacMatrix3, pderiv3, Matrix.mulVec, dotProduct]
      simp only [Fin.sum_univ_three]
      ring
    rwa [← hgrad_eq]
  have hcone_AT_pow : ∀ β ∈ extNormalCone3 H p, ∀ k : ℕ,
      ((A.transpose) ^ k).mulVec β ∈ extNormalCone3 H p := by
    intro β hβ k
    induction k with
    | zero => simpa using hβ
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact hcone_AT _ ih
  have hcone_sum : ∀ (s : Finset ℕ) (f : ℕ → Vec3),
      (∀ k ∈ s, f k ∈ extNormalCone3 H p) →
      (∑ k ∈ s, f k) ∈ extNormalCone3 H p := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simpa using zero_mem_extNormalCone3 H p
    | insert a s ha ih =>
        intro hf
        rw [Finset.sum_insert ha]
        exact extNormalCone3_add (hf a (Finset.mem_insert_self a s))
          (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
  have hAT_pow_eq : ∀ k : ℕ, (A.transpose) ^ k = (A ^ k).transpose := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Matrix.transpose_one]
    | succ k ih => rw [pow_succ, pow_succ', ih, Matrix.transpose_mul]
  have hAT_pow_m : (A.transpose) ^ m = 1 := by
    rw [hAT_pow_eq m, hA_pow_m, Matrix.transpose_one]
  refine ⟨hcone_orthZ, fun β hβ => ?_⟩
  let n : ℕ := m - 1
  have hm_eq : m = n + 1 := by omega
  let S_β : Vec3 := ∑ k ∈ Finset.range m, ((A.transpose) ^ k).mulVec β
  have hSβ_cone : S_β ∈ extNormalCone3 H p :=
    hcone_sum _ _ fun k _ => hcone_AT_pow β hβ k
  have hSβ_orthZ : euclidDot3 S_β (Z₃_ext p) = 0 := hcone_orthZ S_β hSβ_cone
  let R_β : Vec3 := ∑ k ∈ Finset.range n, ((A.transpose) ^ (k + 1)).mulVec β
  have hRβ_cone : R_β ∈ extNormalCone3 H p :=
    hcone_sum _ _ fun k _ => hcone_AT_pow β hβ (k + 1)
  have hSβ_split : S_β = R_β + β := by
    dsimp [S_β, R_β]
    rw [hm_eq, Finset.sum_range_succ', pow_zero, Matrix.one_mulVec]
  have hAT_Sβ : A.transpose.mulVec S_β = S_β := by
    have hmul_sum : ∀ n_s : ℕ,
        A.transpose.mulVec (∑ k ∈ Finset.range n_s, ((A.transpose) ^ k).mulVec β) =
        ∑ k ∈ Finset.range n_s, ((A.transpose) ^ (k + 1)).mulVec β := by
      intro n_s
      induction n_s with
      | zero => simp
      | succ n_s ih =>
          rw [Finset.sum_range_succ, Matrix.mulVec_add, ih, Finset.sum_range_succ,
              pow_succ', Matrix.mulVec_mulVec]
    dsimp [S_β]
    rw [hmul_sum m, hm_eq, Finset.sum_range_succ, ← hm_eq, hAT_pow_m, Matrix.one_mulVec]
    exact hSβ_split.symm
  have hdot_AT : ∀ u w : Vec3,
      euclidDot3 (A.transpose.mulVec u) w = euclidDot3 u (A.mulVec w) := by
    intro u w
    unfold euclidDot3
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]; ring
  have hdot_lin_r : ∀ (u w₁ w₂ : Vec3) (a₁ a₂ : ℝ),
      euclidDot3 u (a₁ • w₁ + a₂ • w₂) = a₁ * euclidDot3 u w₁ + a₂ * euclidDot3 u w₂ := by
    intro u w₁ w₂ a₁ a₂
    unfold euclidDot3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  let x₀_s : ℝ := euclidDot3 S_β (E 0)
  let x₁_s : ℝ := euclidDot3 S_β (E 1)
  have hx0_eq : x₀_s = c_θ * x₀_s + s_θ * x₁_s := by
    calc x₀_s = euclidDot3 (A.transpose.mulVec S_β) (E 0) := by rw [hAT_Sβ]
      _ = euclidDot3 S_β (A.mulVec (E 0)) := hdot_AT S_β (E 0)
      _ = c_θ * x₀_s + s_θ * x₁_s := by rw [hAE0, hdot_lin_r]
  have hx1_eq : x₁_s = -s_θ * x₀_s + c_θ * x₁_s := by
    calc x₁_s = euclidDot3 (A.transpose.mulVec S_β) (E 1) := by rw [hAT_Sβ]
      _ = euclidDot3 S_β (A.mulVec (E 1)) := hdot_AT S_β (E 1)
      _ = -s_θ * x₀_s + c_θ * x₁_s := by rw [hAE1, hdot_lin_r]
  have hx0_zero : x₀_s = 0 := by
    have hid : ((1 - c_θ) ^ 2 + s_θ ^ 2) * x₀_s =
        (1 - c_θ) * ((1 - c_θ) * x₀_s - s_θ * x₁_s) +
        s_θ * (s_θ * x₀_s + (1 - c_θ) * x₁_s) := by ring
    have h1 : (1 - c_θ) * x₀_s - s_θ * x₁_s = 0 := by linarith
    have h2 : s_θ * x₀_s + (1 - c_θ) * x₁_s = 0 := by linarith
    rw [h1, h2, mul_zero, mul_zero, add_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left (ne_of_gt hrot_nontriv)
  have hx1_zero : x₁_s = 0 := by
    have hid : ((1 - c_θ) ^ 2 + s_θ ^ 2) * x₁_s =
        (1 - c_θ) * (s_θ * x₀_s + (1 - c_θ) * x₁_s) -
        s_θ * ((1 - c_θ) * x₀_s - s_θ * x₁_s) := by ring
    have h1 : (1 - c_θ) * x₀_s - s_θ * x₁_s = 0 := by linarith
    have h2 : s_θ * x₀_s + (1 - c_θ) * x₁_s = 0 := by linarith
    rw [h1, h2, mul_zero, mul_zero, sub_self] at hid
    exact (mul_eq_zero.mp hid).resolve_left (ne_of_gt hrot_nontriv)
  have hBT_Sβ : B_mat.transpose.mulVec S_β = 0 := by
    ext j
    have hrow : (B_mat.transpose.mulVec S_β) j = euclidDot3 S_β (fun i => B_mat i j) := by
      unfold euclidDot3
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    rw [hrow]
    fin_cases j
    · exact hSβ_orthZ
    · exact hx0_zero
    · exact hx1_zero
  have hBT_unit : IsUnit B_mat.transpose.det := by rw [Matrix.det_transpose]; exact hB_unit
  have hSβ_zero : S_β = 0 := by
    calc S_β = ((B_mat.transpose)⁻¹ * B_mat.transpose).mulVec S_β := by
          rw [Matrix.nonsing_inv_mul _ hBT_unit, Matrix.one_mulVec]
      _ = (B_mat.transpose)⁻¹.mulVec (B_mat.transpose.mulVec S_β) :=
          (Matrix.mulVec_mulVec S_β _ _).symm
      _ = 0 := by rw [hBT_Sβ, Matrix.mulVec_zero]
  have hneg_eq : -β = R_β := by
    ext i
    have hi := congr_fun (hSβ_split.symm.trans hSβ_zero) i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    simp only [Pi.neg_apply]; linarith
  rwa [hneg_eq]

/-- If `extNormalCone3 H p` is orthogonal to `Z_p` and symmetric (`β ∈ C ⇒ -β ∈ C`), and admits a
nonzero supporting normal `α₀ ∈ extNormalCone3 H p` without being a `1`-dimensional line, then two
linearly independent symmetric normal directions isolate `H` transversely to `{p}` on a small disk
in the affine slice `u ↦ p + u 0 • E 0 + u 1 • E 1`. -/
private lemma exists_transverse_isolation_of_subperiod_cone_symm4
    {H : Set Vec3} {p Z_p : Vec3} {E : Fin 2 → Vec3}
    (hB_unit : IsUnit (Matrix.of fun i (j : Fin 3) =>
      match j with
      | 0 => Z_p i
      | 1 => E 0 i
      | 2 => E 1 i).det)
    (hcone_orthZ : ∀ β ∈ extNormalCone3 H p, euclidDot3 β Z_p = 0)
    (hcone_symm : ∀ β ∈ extNormalCone3 H p, -β ∈ extNormalCone3 H p)
    {α₀ : Vec3} (hα₀_cone : α₀ ∈ extNormalCone3 H p) (hα₀_ne : α₀ ≠ 0)
    (hnot_line : ¬ IsLineCone3 (extNormalCone3 H p)) :
    ∃ r_iso_sq : ℝ, 0 < r_iso_sq ∧
      ∀ u : Vec2, euclidSqFin 2 u < r_iso_sq →
        p + u 0 • E 0 + u 1 • E 1 ∈ H → u = 0 := by
  let B_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i (j : Fin 3) =>
    match j with
    | 0 => Z_p i
    | 1 => E 0 i
    | 2 => E 1 i
  change IsUnit B_mat.det at hB_unit
  have h_not_all_line : ¬ ∀ β ∈ extNormalCone3 H p, ∃ t : ℝ, β = t • α₀ := by
    intro h_all_line
    apply hnot_line
    refine ⟨α₀, hα₀_ne, Set.Subset.antisymm (fun β hβ => h_all_line β hβ) ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : 0 ≤ t
    · exact extNormalCone3_smul hα₀_cone ht
    · push Not at ht
      have hrw : t • α₀ = (-t) • (-α₀) := by ext i; simp
      rw [hrw]
      exact extNormalCone3_smul (hcone_symm α₀ hα₀_cone) (by linarith)
  push Not at h_not_all_line
  obtain ⟨β₁, hβ₁_cone, hβ₁_not_line⟩ := h_not_all_line
  have hα₀_orthZ : euclidDot3 α₀ Z_p = 0 := hcone_orthZ α₀ hα₀_cone
  have hβ₁_orthZ : euclidDot3 β₁ Z_p = 0 := hcone_orthZ β₁ hβ₁_cone
  let a₀₀ : ℝ := euclidDot3 α₀ (E 0)
  let a₀₁ : ℝ := euclidDot3 α₀ (E 1)
  let b₁₀ : ℝ := euclidDot3 β₁ (E 0)
  let b₁₁ : ℝ := euclidDot3 β₁ (E 1)
  let D₂ : ℝ := a₀₀ * b₁₁ - a₀₁ * b₁₀
  have hBT_zero_imp : ∀ w : Vec3,
      euclidDot3 w Z_p = 0 → euclidDot3 w (E 0) = 0 → euclidDot3 w (E 1) = 0 → w = 0 := by
    intro w hZ h0 h1
    have hBT_w : B_mat.transpose.mulVec w = 0 := by
      ext j
      have hrow : (B_mat.transpose.mulVec w) j = euclidDot3 w (fun i => B_mat i j) := by
        unfold euclidDot3
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]; ring
      rw [hrow]; fin_cases j
      · exact hZ
      · exact h0
      · exact h1
    have hBT_unit : IsUnit B_mat.transpose.det := by rw [Matrix.det_transpose]; exact hB_unit
    calc w = ((B_mat.transpose)⁻¹ * B_mat.transpose).mulVec w := by
          rw [Matrix.nonsing_inv_mul _ hBT_unit, Matrix.one_mulVec]
      _ = (B_mat.transpose)⁻¹.mulVec (B_mat.transpose.mulVec w) :=
          (Matrix.mulVec_mulVec w _ _).symm
      _ = 0 := by rw [hBT_w, Matrix.mulVec_zero]
  have hD₂_ne : D₂ ≠ 0 := by
    intro hD0
    have ha_not_both0 : ¬ (a₀₀ = 0 ∧ a₀₁ = 0) := fun ⟨h0, h1⟩ =>
      hα₀_ne (hBT_zero_imp α₀ hα₀_orthZ h0 h1)
    by_cases ha0 : a₀₀ ≠ 0
    · let t : ℝ := b₁₀ / a₀₀
      have ht0 : b₁₀ = t * a₀₀ := by dsimp [t]; field_simp [ha0]
      have ht1 : b₁₁ = t * a₀₁ := by
        have : a₀₀ * (b₁₁ - t * a₀₁) = 0 := by
          calc a₀₀ * (b₁₁ - t * a₀₁) = a₀₀ * b₁₁ - (t * a₀₀) * a₀₁ := by ring
            _ = D₂ := by rw [← ht0]; dsimp [D₂]; ring
            _ = 0 := hD0
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha0)
      apply hβ₁_not_line t
      apply sub_eq_zero.mp
      refine hBT_zero_imp (β₁ - t • α₀) ?_ ?_ ?_
      · have : euclidDot3 (β₁ - t • α₀) Z_p = euclidDot3 β₁ Z_p - t * euclidDot3 α₀ Z_p := by
          unfold euclidDot3
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [this, hβ₁_orthZ, hα₀_orthZ]; ring
      · have : euclidDot3 (β₁ - t • α₀) (E 0) = b₁₀ - t * a₀₀ := by
          dsimp [b₁₀, a₀₀]; unfold euclidDot3
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [this, ht0]; ring
      · have : euclidDot3 (β₁ - t • α₀) (E 1) = b₁₁ - t * a₀₁ := by
          dsimp [b₁₁, a₀₁]; unfold euclidDot3
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [this, ht1]; ring
    · push Not at ha0
      have ha1 : a₀₁ ≠ 0 := fun h1 => ha_not_both0 ⟨ha0, h1⟩
      have hb0 : b₁₀ = 0 := by
        have : -a₀₁ * b₁₀ = 0 := by
          calc -a₀₁ * b₁₀ = D₂ := by dsimp [D₂]; rw [ha0]; ring
            _ = 0 := hD0
        exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr ha1)
      let t : ℝ := b₁₁ / a₀₁
      have ht1 : b₁₁ = t * a₀₁ := by dsimp [t]; field_simp [ha1]
      have ht0 : b₁₀ = t * a₀₀ := by rw [hb0, ha0, mul_zero]
      apply hβ₁_not_line t
      apply sub_eq_zero.mp
      refine hBT_zero_imp (β₁ - t • α₀) ?_ ?_ ?_
      · have : euclidDot3 (β₁ - t • α₀) Z_p = euclidDot3 β₁ Z_p - t * euclidDot3 α₀ Z_p := by
          unfold euclidDot3
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [this, hβ₁_orthZ, hα₀_orthZ]; ring
      · have : euclidDot3 (β₁ - t • α₀) (E 0) = b₁₀ - t * a₀₀ := by
          dsimp [b₁₀, a₀₀]; unfold euclidDot3
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [this, ht0]; ring
      · have : euclidDot3 (β₁ - t • α₀) (E 1) = b₁₁ - t * a₀₁ := by
          dsimp [b₁₁, a₀₁]; unfold euclidDot3
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [this, ht1]; ring
  obtain ⟨r_c1, C_c1, hr_c1, hC_c1, hbd_c1⟩ := id hα₀_cone
  obtain ⟨r_c2, C_c2, hr_c2, hC_c2, hbd_c2⟩ := hcone_symm α₀ hα₀_cone
  obtain ⟨r_c3, C_c3, hr_c3, hC_c3, hbd_c3⟩ := id hβ₁_cone
  obtain ⟨r_c4, C_c4, hr_c4, hC_c4, hbd_c4⟩ := hcone_symm β₁ hβ₁_cone
  let r_c0 : ℝ := min (min r_c1 r_c2) (min r_c3 r_c4)
  have hr_c0_pos : 0 < r_c0 := lt_min (lt_min hr_c1 hr_c2) (lt_min hr_c3 hr_c4)
  let C_c0 : ℝ := max (max C_c1 C_c2) (max C_c3 C_c4) + 1
  have hC_c0_pos : 0 < C_c0 := by
    have : 0 ≤ max (max C_c1 C_c2) (max C_c3 C_c4) :=
      le_trans hC_c1 ((le_max_left _ _).trans (le_max_left _ _))
    dsimp [C_c0]; linarith
  have hcone_abs : ∀ y ∈ H ∩ euclidBall3 p r_c0,
      |euclidDot3 α₀ (y - p)| ≤ C_c0 * euclidSqFin 3 (y - p) ∧
      |euclidDot3 β₁ (y - p)| ≤ C_c0 * euclidSqFin 3 (y - p) := by
    intro y ⟨hyH, _, hy_sq⟩
    have hsub_ball : ∀ {r' : ℝ}, 0 < r' → r_c0 ≤ r' → y ∈ H ∩ euclidBall3 p r' :=
      fun hr' hle => ⟨hyH, hr', lt_of_lt_of_le hy_sq (sq_le_sq.mpr (by
        rw [abs_of_pos hr_c0_pos, abs_of_pos hr']; exact hle))⟩
    have h1 := hbd_c1 y (hsub_ball hr_c1 ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := hbd_c2 y (hsub_ball hr_c2 ((min_le_left _ _).trans (min_le_right _ _)))
    have h3 := hbd_c3 y (hsub_ball hr_c3 ((min_le_right _ _).trans (min_le_left _ _)))
    have h4 := hbd_c4 y (hsub_ball hr_c4 ((min_le_right _ _).trans (min_le_right _ _)))
    have hneg_dot : ∀ γ : Vec3, euclidDot3 (-γ) (y - p) = -euclidDot3 γ (y - p) := by
      intro γ; unfold euclidDot3; simp only [Pi.neg_apply, Fin.sum_univ_three]; ring
    rw [hneg_dot] at h2 h4
    have hsq_nn : 0 ≤ euclidSqFin 3 (y - p) := euclidSqFin_nonneg 3 (y - p)
    have hC1_le : C_c1 ≤ C_c0 :=
      le_trans ((le_max_left _ _).trans (le_max_left _ _)) (by dsimp [C_c0]; linarith)
    have hC2_le : C_c2 ≤ C_c0 :=
      le_trans ((le_max_right _ _).trans (le_max_left _ _)) (by dsimp [C_c0]; linarith)
    have hC3_le : C_c3 ≤ C_c0 :=
      le_trans ((le_max_left _ _).trans (le_max_right _ _)) (by dsimp [C_c0]; linarith)
    have hC4_le : C_c4 ≤ C_c0 :=
      le_trans ((le_max_right _ _).trans (le_max_right _ _)) (by dsimp [C_c0]; linarith)
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [h2, mul_le_mul_of_nonneg_right hC2_le hsq_nn]
    · linarith only [h1, mul_le_mul_of_nonneg_right hC1_le hsq_nn]
    · linarith only [h4, mul_le_mul_of_nonneg_right hC4_le hsq_nn]
    · linarith only [h3, mul_le_mul_of_nonneg_right hC3_le hsq_nn]
  let σ : Vec2 → Vec3 := fun u => p + u 0 • E 0 + u 1 • E 1
  let M_E : ℝ := 2 * (euclidSqFin 3 (E 0) + euclidSqFin 3 (E 1)) + 1
  have hME_pos : 0 < M_E := by
    dsimp [M_E]
    linarith [euclidSqFin_nonneg 3 (E 0), euclidSqFin_nonneg 3 (E 1)]
  have hσ_sq_le : ∀ u : Vec2, euclidSqFin 3 (σ u - p) ≤ M_E * euclidSqFin 2 u := by
    intro u
    have hdiff : σ u - p = u 0 • E 0 + u 1 • E 1 := by ext i; dsimp [σ]; ring
    rw [hdiff]
    have h2ab : ∀ i : Fin 3,
        (u 0 * E 0 i + u 1 * E 1 i) ^ 2 ≤
          2 * ((u 0) ^ 2 * (E 0 i) ^ 2 + (u 1) ^ 2 * (E 1 i) ^ 2) := fun i => by
      nlinarith [sq_nonneg (u 0 * E 0 i - u 1 * E 1 i)]
    have hsum1 : euclidSqFin 3 (u 0 • E 0 + u 1 • E 1) ≤
        2 * ((u 0) ^ 2 * euclidSqFin 3 (E 0) + (u 1) ^ 2 * euclidSqFin 3 (E 1)) := by
      have h0 := h2ab 0; have h1 := h2ab 1; have h2 := h2ab 2
      have hid1 :
          2 * ((u 0) ^ 2 * euclidSqFin 3 (E 0) + (u 1) ^ 2 * euclidSqFin 3 (E 1)) =
            2 * ((u 0) ^ 2 * (E 0 0) ^ 2 + (u 1) ^ 2 * (E 1 0) ^ 2) +
            2 * ((u 0) ^ 2 * (E 0 1) ^ 2 + (u 1) ^ 2 * (E 1 1) ^ 2) +
            2 * ((u 0) ^ 2 * (E 0 2) ^ 2 + (u 1) ^ 2 * (E 1 2) ^ 2) := by
        unfold euclidSqFin; simp only [Fin.sum_univ_three]; ring
      have hlhs : euclidSqFin 3 (u 0 • E 0 + u 1 • E 1) =
          (u 0 * E 0 0 + u 1 * E 1 0) ^ 2 +
          (u 0 * E 0 1 + u 1 * E 1 1) ^ 2 +
          (u 0 * E 0 2 + u 1 * E 1 2) ^ 2 := by
        unfold euclidSqFin
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith only [h0, h1, h2, hid1, hlhs]
    have hsum2 :
        2 * ((u 0) ^ 2 * euclidSqFin 3 (E 0) + (u 1) ^ 2 * euclidSqFin 3 (E 1)) ≤
          M_E * euclidSqFin 2 u := by
      have hrem :
          0 ≤ 2 * ((u 0) ^ 2 * euclidSqFin 3 (E 1) + (u 1) ^ 2 * euclidSqFin 3 (E 0)) +
            ((u 0) ^ 2 + (u 1) ^ 2) :=
        add_nonneg (mul_nonneg zero_le_two
          (add_nonneg (mul_nonneg (sq_nonneg _) (euclidSqFin_nonneg 3 (E 1)))
            (mul_nonneg (sq_nonneg _) (euclidSqFin_nonneg 3 (E 0)))))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hid2 : M_E * euclidSqFin 2 u -
          2 * ((u 0) ^ 2 * euclidSqFin 3 (E 0) + (u 1) ^ 2 * euclidSqFin 3 (E 1)) =
          2 * ((u 0) ^ 2 * euclidSqFin 3 (E 1) + (u 1) ^ 2 * euclidSqFin 3 (E 0)) +
          ((u 0) ^ 2 + (u 1) ^ 2) := by
        dsimp [M_E]; unfold euclidSqFin; simp only [Fin.sum_univ_two]; ring
      linarith only [hrem, hid2]
    exact le_trans hsum1 hsum2
  have hsum_abs_pos : 0 < |b₁₁| + |a₀₁| + |a₀₀| + |b₁₀| + 1 := by
    linarith [abs_nonneg b₁₁, abs_nonneg a₀₁, abs_nonneg a₀₀, abs_nonneg b₁₀]
  let L_coef : ℝ := (|b₁₁| + |a₀₁| + |a₀₀| + |b₁₀| + 1) * C_c0 * M_E
  have hL_pos : 0 < L_coef := mul_pos (mul_pos hsum_abs_pos hC_c0_pos) hME_pos
  let K_cr : ℝ := L_coef ^ 2
  have hKcr_pos : 0 < K_cr := sq_pos_of_pos hL_pos
  let r_iso_sq : ℝ := min ((r_c0 ^ 2) / (2 * M_E)) ((D₂ ^ 2) / (4 * K_cr))
  have hriso_sq_pos : 0 < r_iso_sq :=
    lt_min (div_pos (sq_pos_of_pos hr_c0_pos) (mul_pos zero_lt_two hME_pos))
      (div_pos (sq_pos_of_ne_zero hD₂_ne) (mul_pos (by norm_num) hKcr_pos))
  refine ⟨r_iso_sq, hriso_sq_pos, fun u hu_lt hσH => ?_⟩
  change σ u ∈ H at hσH
  have hσ_ball : σ u ∈ euclidBall3 p r_c0 := by
    refine ⟨hr_c0_pos, ?_⟩
    have h1 := hσ_sq_le u
    have h2 : r_iso_sq ≤ (r_c0 ^ 2) / (2 * M_E) := min_le_left _ _
    have h3 : M_E * euclidSqFin 2 u < M_E * ((r_c0 ^ 2) / (2 * M_E)) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hu_lt h2) hME_pos
    have h4 : M_E * ((r_c0 ^ 2) / (2 * M_E)) = (r_c0 ^ 2) / 2 := by
      field_simp [ne_of_gt hME_pos]
    have hrc_pos : 0 < r_c0 ^ 2 := sq_pos_of_pos hr_c0_pos
    linarith
  obtain ⟨habs_α, habs_β⟩ := hcone_abs (σ u) ⟨hσH, hσ_ball⟩
  have hdot_α : euclidDot3 α₀ (σ u - p) = a₀₀ * u 0 + a₀₁ * u 1 := by
    dsimp [a₀₀, a₀₁, σ]; unfold euclidDot3
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have hdot_β : euclidDot3 β₁ (σ u - p) = b₁₀ * u 0 + b₁₁ * u 1 := by
    dsimp [b₁₀, b₁₁, σ]; unfold euclidDot3
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  let S_u : ℝ := euclidSqFin 2 u
  have hSu_nn : 0 ≤ S_u := euclidSqFin_nonneg 2 u
  have hbd_α : |a₀₀ * u 0 + a₀₁ * u 1| ≤ C_c0 * M_E * S_u := by
    rw [← hdot_α]
    exact le_trans habs_α (by
      have := mul_le_mul_of_nonneg_left (hσ_sq_le u) hC_c0_pos.le
      dsimp [S_u]; linarith)
  have hbd_β : |b₁₀ * u 0 + b₁₁ * u 1| ≤ C_c0 * M_E * S_u := by
    rw [← hdot_β]
    exact le_trans habs_β (by
      have := mul_le_mul_of_nonneg_left (hσ_sq_le u) hC_c0_pos.le
      dsimp [S_u]; linarith)
  have hDu0 : |D₂| * |u 0| ≤ L_coef * S_u := by
    have hcr : D₂ * u 0 = b₁₁ * (a₀₀ * u 0 + a₀₁ * u 1) - a₀₁ * (b₁₀ * u 0 + b₁₁ * u 1) := by
      dsimp [D₂]; ring
    calc |D₂| * |u 0| = |D₂ * u 0| := (abs_mul D₂ (u 0)).symm
      _ = |b₁₁ * (a₀₀ * u 0 + a₀₁ * u 1) + (-a₀₁) * (b₁₀ * u 0 + b₁₁ * u 1)| := by
          rw [hcr]; ring_nf
      _ ≤ |b₁₁ * (a₀₀ * u 0 + a₀₁ * u 1)| + |(-a₀₁) * (b₁₀ * u 0 + b₁₁ * u 1)| :=
          abs_add_le _ _
      _ = |b₁₁| * |a₀₀ * u 0 + a₀₁ * u 1| + |a₀₁| * |b₁₀ * u 0 + b₁₁ * u 1| := by
          rw [abs_mul, abs_mul, abs_neg]
      _ ≤ (|b₁₁| + |a₀₁|) * (C_c0 * M_E * S_u) := by
          have hm1 := mul_le_mul_of_nonneg_left hbd_α (abs_nonneg b₁₁)
          have hm2 := mul_le_mul_of_nonneg_left hbd_β (abs_nonneg a₀₁)
          have hdistr : (|b₁₁| + |a₀₁|) * (C_c0 * M_E * S_u) =
              |b₁₁| * (C_c0 * M_E * S_u) + |a₀₁| * (C_c0 * M_E * S_u) := by ring
          linarith only [hm1, hm2, hdistr]
      _ ≤ L_coef * S_u := by
          have hcoef_le : |b₁₁| + |a₀₁| ≤ |b₁₁| + |a₀₁| + |a₀₀| + |b₁₀| + 1 := by
            linarith only [abs_nonneg a₀₀, abs_nonneg b₁₀]
          have hcm_nn : 0 ≤ C_c0 * M_E * S_u :=
            mul_nonneg (mul_nonneg hC_c0_pos.le hME_pos.le) hSu_nn
          have hm := mul_le_mul_of_nonneg_right hcoef_le hcm_nn
          have hr : (|b₁₁| + |a₀₁| + |a₀₀| + |b₁₀| + 1) * (C_c0 * M_E * S_u) = L_coef * S_u := by
            dsimp [L_coef]; ring
          rwa [hr] at hm
  have hDu1 : |D₂| * |u 1| ≤ L_coef * S_u := by
    have hcr : D₂ * u 1 = a₀₀ * (b₁₀ * u 0 + b₁₁ * u 1) - b₁₀ * (a₀₀ * u 0 + a₀₁ * u 1) := by
      dsimp [D₂]; ring
    calc |D₂| * |u 1| = |D₂ * u 1| := (abs_mul D₂ (u 1)).symm
      _ = |a₀₀ * (b₁₀ * u 0 + b₁₁ * u 1) + (-b₁₀) * (a₀₀ * u 0 + a₀₁ * u 1)| := by
          rw [hcr]; ring_nf
      _ ≤ |a₀₀ * (b₁₀ * u 0 + b₁₁ * u 1)| + |(-b₁₀) * (a₀₀ * u 0 + a₀₁ * u 1)| :=
          abs_add_le _ _
      _ = |a₀₀| * |b₁₀ * u 0 + b₁₁ * u 1| + |b₁₀| * |a₀₀ * u 0 + a₀₁ * u 1| := by
          rw [abs_mul, abs_mul, abs_neg]
      _ ≤ (|a₀₀| + |b₁₀|) * (C_c0 * M_E * S_u) := by
          have hm1 := mul_le_mul_of_nonneg_left hbd_β (abs_nonneg a₀₀)
          have hm2 := mul_le_mul_of_nonneg_left hbd_α (abs_nonneg b₁₀)
          have hdistr : (|a₀₀| + |b₁₀|) * (C_c0 * M_E * S_u) =
              |a₀₀| * (C_c0 * M_E * S_u) + |b₁₀| * (C_c0 * M_E * S_u) := by ring
          linarith only [hm1, hm2, hdistr]
      _ ≤ L_coef * S_u := by
          have hcoef_le : |a₀₀| + |b₁₀| ≤ |b₁₁| + |a₀₁| + |a₀₀| + |b₁₀| + 1 := by
            linarith only [abs_nonneg b₁₁, abs_nonneg a₀₁]
          have hcm_nn : 0 ≤ C_c0 * M_E * S_u :=
            mul_nonneg (mul_nonneg hC_c0_pos.le hME_pos.le) hSu_nn
          have hm := mul_le_mul_of_nonneg_right hcoef_le hcm_nn
          have hr : (|b₁₁| + |a₀₁| + |a₀₀| + |b₁₀| + 1) * (C_c0 * M_E * S_u) = L_coef * S_u := by
            dsimp [L_coef]; ring
          rwa [hr] at hm
  have hsq0 : D₂ ^ 2 * (u 0) ^ 2 ≤ K_cr * S_u ^ 2 := by
    have h1 := mul_self_le_mul_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hDu0
    have hl : (|D₂| * |u 0|) * (|D₂| * |u 0|) = D₂ ^ 2 * (u 0) ^ 2 := by
      calc (|D₂| * |u 0|) * (|D₂| * |u 0|) = |D₂| ^ 2 * |u 0| ^ 2 := by ring
        _ = D₂ ^ 2 * (u 0) ^ 2 := by rw [sq_abs, sq_abs]
    have hr : (L_coef * S_u) * (L_coef * S_u) = K_cr * S_u ^ 2 := by dsimp [K_cr]; ring
    linarith only [h1, hl, hr]
  have hsq1 : D₂ ^ 2 * (u 1) ^ 2 ≤ K_cr * S_u ^ 2 := by
    have h1 := mul_self_le_mul_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hDu1
    have hl : (|D₂| * |u 1|) * (|D₂| * |u 1|) = D₂ ^ 2 * (u 1) ^ 2 := by
      calc (|D₂| * |u 1|) * (|D₂| * |u 1|) = |D₂| ^ 2 * |u 1| ^ 2 := by ring
        _ = D₂ ^ 2 * (u 1) ^ 2 := by rw [sq_abs, sq_abs]
    have hr : (L_coef * S_u) * (L_coef * S_u) = K_cr * S_u ^ 2 := by dsimp [K_cr]; ring
    linarith only [h1, hl, hr]
  have hsum_sq : D₂ ^ 2 * S_u ≤ 2 * K_cr * S_u ^ 2 := by
    have hSu_expand : D₂ ^ 2 * S_u = D₂ ^ 2 * (u 0) ^ 2 + D₂ ^ 2 * (u 1) ^ 2 := by
      dsimp [S_u]; unfold euclidSqFin; simp only [Fin.sum_univ_two]; ring
    linarith only [hSu_expand, hsq0, hsq1]
  have hSu_zero : S_u = 0 := by
    by_contra hSu_ne
    have hSu_pos : 0 < S_u := lt_of_le_of_ne hSu_nn (Ne.symm hSu_ne)
    have hSu_lt_bd : S_u < (D₂ ^ 2) / (4 * K_cr) :=
      lt_of_lt_of_le hu_lt (min_le_right _ _)
    have hmul_lt : 2 * K_cr * S_u < D₂ ^ 2 := by
      have h4 : 4 * K_cr * S_u < D₂ ^ 2 :=
        (lt_div_iff₀' (mul_pos (by norm_num) hKcr_pos)).mp hSu_lt_bd
      have hpos_ks : 0 < K_cr * S_u := mul_pos hKcr_pos hSu_pos
      linarith only [h4, hpos_ks]
    have hprod_lt : 2 * K_cr * S_u ^ 2 < D₂ ^ 2 * S_u := by
      have hm := mul_lt_mul_of_pos_right hmul_lt hSu_pos
      have hr : (2 * K_cr * S_u) * S_u = 2 * K_cr * S_u ^ 2 := by ring
      rwa [hr] at hm
    linarith only [hsum_sq, hprod_lt]
  ext a
  have hSu_expand : (u 0) ^ 2 + (u 1) ^ 2 = 0 := by
    have h1 : S_u = (u 0) ^ 2 + (u 1) ^ 2 := by
      dsimp [S_u]; unfold euclidSqFin; simp [Fin.sum_univ_two]
    linarith only [hSu_zero, h1]
  fin_cases a
  · change u 0 = 0
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [hSu_expand, sq_nonneg (u 1)])
      (sq_nonneg _))
  · change u 1 = 0
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [hSu_expand, sq_nonneg (u 0)])
      (sq_nonneg _))

/-- **Step 3 of Radu Proposition 4.9** (`arXiv:2609.23872v3`, pages 45–46, eqs. `(4.71)–(4.73)` and `(4.77)`): when the `2π`-periodic
spatial orbit `θ ↦ Ψ₃ θ p` of `Z₃_ext` through `p ∈ frontier H ∩ S.openErgoregion3` admits an
interior return `∃ θ ∈ Ioo 0 (2 * Real.pi), Ψ₃ θ p = p`, the nontrivial `SO(2)` normal rotation
`A = jacMatrix3 (Ψ₃ θ_min) p` forces `extNormalCone3 H p` to be symmetric (`β ∈ C ⇒ -β ∈ C`).
If `extNormalCone3 H p` is a `1`-dimensional line this contradicts Lemma 4.7
(`no_strict_T_null_convex_support_of_isLineCone4`); otherwise two linearly independent symmetric
normal directions isolate `H` transversely to `{p}`, yielding an invariant open neighborhood
`V_open` of `K_γ` with `H ∩ V_open ⊆ K_γ` that contradicts Zorn maximality via
`maximal_ext_excision_contradiction4`. -/
private lemma maximal_ext_no_support_of_subperiod_spatial_orbit4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    (hmax : ∀ {H' : Set Vec3} {Z' : VecField4} {Φ' : ℝ → Vec4 → Vec4},
      IsMaximalFamilyExt4 S P ε₀ H' Z' Φ' →
      H' ⊆ H →
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H), Z' x = Z x) →
      H' = H)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3)
    {V_f : Set Vec3} {f₃ : Vec3 → ℝ}
    (hVf_open : IsOpen V_f) (hp_Vf : p ∈ V_f) (hVf_erg : V_f ⊆ S.openErgoregion3)
    (hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ V_f) (hf₃_p : f₃ p = 0)
    (hf₃_H : ∀ q ∈ V_f ∩ H, 0 ≤ f₃ q)
    (hgrad_ne : ∃ i : Fin 3, pderiv3 i f₃ p ≠ 0)
    (hf₃_hess : ∀ u : Vec3, u ≠ 0 → dirDeriv3 f₃ p u = 0 →
      quadForm3 (quotientMetric3 S p) u = 0 →
      covHessian3 (quotientMetric3 S) f₃ p u u < 0)
    {O W_tube : Set Vec3} {Z_ext : VecField4} {Φ_ext : ℝ → Vec4 → Vec4}
    (hO_erg : O ⊆ S.openErgoregion3) (hO_sdiff : O \ H = O ∩ extDomain3 S P H)
    (hWtube_open : IsOpen W_tube) (hWtube_conn : IsConnected W_tube)
    (hWtube_O : W_tube ⊆ O) (hp_Wtube : p ∈ W_tube)
    (hadm_ext : IsAdmissibleErgoregionKillingExt4 S P (extDomain3 S P H ∪ W_tube) Z_ext Φ_ext)
    (hΦext_Wtube : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_tube,
      Φ_ext θ x ∈ stationaryCylinder4 W_tube)
    (hag_W : ∀ x ∈ stationaryCylinder4 (extDomain3 S P H),
      Z_ext x = Z x ∧ ∀ θ : ℝ, Φ_ext θ x = Φ θ x)
    (hΨ₃_pres_H : ∀ θ : ℝ, ∀ q ∈ W_tube,
      spatialProj4 (Φ_ext θ (spacetimePoint4 0 q)) ∈ H ↔ q ∈ H)
    (h_sub : ∃ θ ∈ Ioo 0 (2 * Real.pi),
      spatialProj4 (Φ_ext θ (spacetimePoint4 0 p)) = p) :
    False := by
  let Z₃_ext : VecField3 := fun q => spatialProj4 (Z_ext (spacetimePoint4 0 q))
  let Ψ₃ : ℝ → Vec3 → Vec3 := fun θ q => spatialProj4 (Φ_ext θ (spacetimePoint4 0 q))
  obtain ⟨hρ_pos, hZ_norm, _, _, _, E, hE_orthZ, hE_gram, _, _, hB_unit⟩ :=
    exists_aligned_orth_frame_at_p hfam hp hVf_open hp_Vf hf₃_cd hf₃_p hf₃_H hgrad_ne
      hO_erg hWtube_O hp_Wtube hadm_ext hΦext_Wtube hΨ₃_pres_H
  let B_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i (j : Fin 3) =>
    match j with
    | 0 => Z₃_ext p i
    | 1 => E 0 i
    | 2 => E 1 i
  change IsUnit B_mat.det at hB_unit
  obtain ⟨θ_min, m, c_θ, s_θ, hθ_min_Ioo, hm_ge2, _, hθ_min_fix, hA_pow_m, hA_Z,
    hAE0, hAE1, _, hrot_nontriv⟩ :=
    subperiod_spatial_orbit_nontrivial_rotation4 hfam hp hO_sdiff hWtube_open hWtube_conn
      hWtube_O hp_Wtube hadm_ext hΦext_Wtube hag_W hρ_pos hZ_norm E hE_orthZ hE_gram hB_unit h_sub
  let A : Matrix (Fin 3) (Fin 3) ℝ := jacMatrix3 (Ψ₃ θ_min) p
  change Ψ₃ θ_min p = p at hθ_min_fix
  change A ^ m = 1 at hA_pow_m
  change A.mulVec (Z₃_ext p) = Z₃_ext p at hA_Z
  change A.mulVec (E 0) = c_θ • E 0 + s_θ • E 1 at hAE0
  change A.mulVec (E 1) = (-s_θ) • E 0 + c_θ • E 1 at hAE1
  obtain ⟨hΨ₃_cd, hΨ₃_zero, _, hΨ₃_add, _, _, _⟩ :=
    spatial_flow_pullbackMetric3_and_jac_bound S hadm_ext.W_open
      (hadm_ext.W_sub_Q.trans S.Q_sub_Ω₃) hadm_ext.periodic_flow.toIsPeriodicKillingFlow4
  change (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ × Vec3 => Ψ₃ x.1 x.2 i)
    (Set.univ ×ˢ (extDomain3 S P H ∪ W_tube))) at hΨ₃_cd
  change (∀ q ∈ extDomain3 S P H ∪ W_tube, Ψ₃ 0 q = q) at hΨ₃_zero
  change (∀ t₁ t₂ : ℝ, ∀ q ∈ extDomain3 S P H ∪ W_tube,
    Ψ₃ (t₁ + t₂) q = Ψ₃ t₁ (Ψ₃ t₂ q)) at hΨ₃_add
  have hΨ₃_maps_Wtube : ∀ t : ℝ, ∀ q ∈ W_tube, Ψ₃ t q ∈ W_tube := fun t q hq =>
    hΦext_Wtube t (spacetimePoint4 0 q)
      ((mem_stationaryCylinder4_spacetimePoint4 W_tube 0 q).mpr hq)
  have hΨ₃_per : ∀ t : ℝ, ∀ q ∈ W_tube, Ψ₃ (t + 2 * Real.pi) q = Ψ₃ t q := by
    intro t q hq
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
    dsimp [Ψ₃]
    rw [hadm_ext.periodic_flow.flow_add t (2 * Real.pi) _ hx0,
        hadm_ext.periodic_flow.flow_period _ hx0]
  have hΨ₃_zper : ∀ (k : ℤ) (t : ℝ), ∀ q ∈ W_tube,
      Ψ₃ (t + (k : ℝ) * (2 * Real.pi)) q = Ψ₃ t q := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t q _; simp
    | succ k ih =>
        intro t q hq
        have hrw : t + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (t + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hrw, hΨ₃_per _ q hq, ih t q hq]
    | pred k ih =>
        intro t q hq
        have hrw : t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
            t + (-(k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        have h1 := hΨ₃_per (t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) q hq
        rw [hrw] at h1; rw [← h1]; simpa using ih t q hq
  have hΨ₃_t_cd : ∀ (t : ℝ) (i : Fin 3),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ₃ t q i) W_tube := fun t i =>
    (hΨ₃_cd i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hq => ⟨trivial, Or.inr hq⟩)
  have hZext_time : ∀ q ∈ W_tube, ∀ t : ℝ,
      Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q) := by
    intro q hq t
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
    have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ t q).mpr (Or.inr hq)
    have hsf : stationaryFlow4 t (spacetimePoint4 0 q) = spacetimePoint4 t q := by
      ext μ; fin_cases μ
      · simp [stationaryFlow4, spacetimePoint4]
      · rfl
      · rfl
      · rfl
    ext μ
    rw [← hadm_ext.periodic_flow.flow_generator _ hxt μ,
        ← hadm_ext.periodic_flow.flow_generator _ hx0 μ, ← hsf]
    have hfn : (fun s => Φ_ext s (stationaryFlow4 t (spacetimePoint4 0 q)) μ) =
        fun s => stationaryFlow4 t (Φ_ext s (spacetimePoint4 0 q)) μ := by
      ext s; rw [hadm_ext.periodic_flow.flow_stationary s t _ hx0]
    rw [hfn]
    fin_cases μ
    · change deriv (fun s => Φ_ext s (spacetimePoint4 0 q) 0 + t) 0 = _
      exact deriv_add_const t
    · rfl
    · rfl
    · rfl
  have hΨ₃_deriv_θ : ∀ q ∈ W_tube, ∀ (s : ℝ) (i : Fin 3),
      HasDerivAt (fun τ => Ψ₃ τ q i) (Z₃_ext (Ψ₃ s q) i) s := by
    intro q hq s i
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 (extDomain3 S P H ∪ W_tube) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 q).mpr (Or.inr hq)
    have hd := hadm_ext.periodic_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow
      (isOpen_stationaryCylinder4 hadm_ext.W_open) hx0 s i.succ
    let y := Φ_ext s (spacetimePoint4 0 q)
    have hy_eta : y = spacetimePoint4 (y 0) (Ψ₃ s q) := by ext μ; fin_cases μ <;> rfl
    have hZ_eq : Z_ext y i.succ = Z₃_ext (Ψ₃ s q) i := by
      change Z_ext y i.succ = Z_ext (spacetimePoint4 0 (Ψ₃ s q)) i.succ
      rw [hy_eta, hZext_time (Ψ₃ s q) (hΨ₃_maps_Wtube s q hq) (y 0)]
    rwa [hZ_eq] at hd
  have hp_H : p ∈ H := hfam.H_compact.isClosed.frontier_subset hp.1
  have hψp_cont : Continuous (fun τ : ℝ => Ψ₃ τ p) :=
    continuous_pi fun i =>
      continuous_iff_continuousAt.mpr fun τ =>
        (((hΨ₃_cd i).contDiffAt
          ((isOpen_univ.prod hadm_ext.W_open).mem_nhds ⟨trivial, Or.inr hp_Wtube⟩)).comp τ
          (contDiffAt_id.prodMk contDiffAt_const)).continuousAt
  -- 1. Orthogonality `euclidDot3 β (Z₃_ext p) = 0` and symmetry `-β ∈ extNormalCone3 H p`
  obtain ⟨hcone_orthZ, hcone_symm⟩ :=
    extNormalCone3_symm_of_subperiod_rotation4 hWtube_open hp_H hp_Wtube
      (fun q hq => hΨ₃_zero q (Or.inr hq)) hΨ₃_t_cd hΨ₃_deriv_θ hψp_cont hΨ₃_pres_H
      hB_unit hm_ge2 hθ_min_fix hA_pow_m hAE0 hAE1 hrot_nontriv
  -- 2. Case split: `IsLineCone3 (extNormalCone3 H p)` vs. two independent normal directions
  let α₀ : Vec3 := fun i => -pderiv3 i f₃ p
  have hα₀_cone : α₀ ∈ extNormalCone3 H p :=
    neg_grad_mem_extNormalCone3_of_support4 hVf_open hp_Vf hf₃_cd hf₃_p hf₃_H
  have hα₀_ne : α₀ ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hgrad_ne
    intro h0
    exact hi₀ (neg_eq_zero.mp (congr_fun h0 i₀))
  by_cases hline : IsLineCone3 (extNormalCone3 H p)
  · exact no_strict_T_null_convex_support_of_isLineCone4 hε₀ hfam hp hline
      ⟨V_f, f₃, hVf_open, hp_Vf, hVf_erg, hf₃_cd, hf₃_p, hf₃_H, hgrad_ne, hf₃_hess⟩
  · obtain ⟨r_iso_sq, hriso_sq_pos, hiso_disk⟩ :=
      exists_transverse_isolation_of_subperiod_cone_symm4 hB_unit hcone_orthZ hcone_symm
        hα₀_cone hα₀_ne hline
    let σ : Vec2 → Vec3 := fun u => p + u 0 • E 0 + u 1 • E 1
    have hσ_cd : ContDiff ℝ (⊤ : ℕ∞) σ :=
      contDiff_pi.mpr fun i =>
        (contDiff_const.add
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff).mul
            contDiff_const)).add
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).mul
            contDiff_const)
    have hσ0 : σ 0 = p := by dsimp [σ]; simp
    -- 3. Local diffeomorphism chart of `Ψ_tube` at `0` and invariant excision neighborhood `V_open`
    obtain ⟨r_0_raw, hr0_raw_pos, hr0_raw_sub⟩ := Metric.isOpen_iff.mp
      (hWtube_open.preimage hσ_cd.continuous) 0
      (by change σ 0 ∈ W_tube; rw [hσ0]; exact hp_Wtube)
    let r_0 : ℝ := r_0_raw / 2
    have hr0_pos : 0 < r_0 := half_pos hr0_raw_pos
    have hσ_Wtube : ∀ u : Vec2, euclidSqFin 2 u ≤ r_0 ^ 2 → σ u ∈ W_tube := by
      intro u hu
      apply hr0_raw_sub
      rw [mem_ball, dist_zero_right]
      have hn : ‖u‖ ≤ r_0 := by
        rw [pi_norm_le_iff_of_nonneg hr0_pos.le]
        intro a; rw [Real.norm_eq_abs]
        have ha2 : (u a) ^ 2 ≤ r_0 ^ 2 :=
          le_trans (Finset.single_le_sum (f := fun b : Fin 2 => (u b) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) hu
        have hrt := Real.sqrt_le_sqrt ha2
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr0_pos.le] at hrt
      exact lt_of_le_of_lt hn (half_lt_self hr0_raw_pos)
    let U_z0 : Set Vec3 := {z : Vec3 | (z 1) ^ 2 + (z 2) ^ 2 < r_0 ^ 2}
    have hUz0_open : IsOpen U_z0 :=
      isOpen_lt (((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)) continuous_const
    let Ψ_tube : Vec3 → Vec3 := fun z => Ψ₃ (z 0) (σ ![z 1, z 2])
    have hΨ_tube_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Ψ_tube z i) U_z0 := by
      intro i
      have hpair_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 => (z 0, σ ![z 1, z 2])) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff).prodMk
          (hσ_cd.comp (contDiff_pi.mpr fun a => by
            fin_cases a
            · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff
            · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff))
      exact (hΨ₃_cd i).comp hpair_cd.contDiffOn fun z hz => by
        have hz' : (z 1) ^ 2 + (z 2) ^ 2 < r_0 ^ 2 := hz
        refine ⟨trivial, Or.inr (hσ_Wtube ![z 1, z 2] ?_)⟩
        unfold euclidSqFin; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact hz'.le
    have h0_Uz0 : (0 : Vec3) ∈ U_z0 := by
      show ((0 : Vec3) 1) ^ 2 + ((0 : Vec3) 2) ^ 2 < r_0 ^ 2; simp; positivity
    have hjac_tube_0 : jacMatrix3 Ψ_tube 0 = B_mat := by
      ext i j
      have hd_tube : DifferentiableAt ℝ (fun z => Ψ_tube z i) 0 :=
        (((hΨ_tube_cd i).contDiffAt (hUz0_open.mem_nhds h0_Uz0)).of_le
          (by simp)).differentiableAt one_ne_zero
      let L_j : ℝ →L[ℝ] Vec3 := (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec3 j)
      have h0_Lj : L_j 0 = 0 := map_zero L_j
      have hfd : HasFDerivAt (fun z => Ψ_tube z i)
          (fderiv ℝ (fun z => Ψ_tube z i) 0) (L_j 0) := by
        rw [h0_Lj]; exact hd_tube.hasFDerivAt
      have hc := (hfd.comp (0 : ℝ) (L_j.hasFDerivAt (x := 0))).hasDerivAt
      have hval : (fderiv ℝ (fun z => Ψ_tube z i) 0 ∘L L_j) 1 = jacMatrix3 Ψ_tube 0 i j := by
        simp [L_j, jacMatrix3, pderiv3]
      rw [hval] at hc
      fin_cases j
      · have hcurve : ((fun z => Ψ_tube z i) ∘ L_j) = fun s : ℝ => Ψ₃ s p i := by
          ext s; dsimp [Function.comp, Ψ_tube, L_j]
          have h02 : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
          simp only [mul_one, mul_zero, h02, hσ0]
        rw [hcurve] at hc
        have hc2 := hΨ₃_deriv_θ p hp_Wtube 0 i
        rw [hΨ₃_zero p (Or.inr hp_Wtube)] at hc2
        exact hc.unique hc2
      · have hcurve_ev : ((fun z => Ψ_tube z i) ∘ L_j) =ᶠ[𝓝 0]
            fun s : ℝ => p i + s * E 0 i := by
          have hσ_W_ev : ∀ᶠ s' : ℝ in 𝓝 0, σ ![s', 0] ∈ W_tube :=
            (hσ_cd.continuous.comp (continuous_pi fun a => by
              fin_cases a
              · exact continuous_id
              · exact continuous_const)).continuousAt.eventually
              (hWtube_open.mem_nhds (by
                dsimp [Function.comp]
                have h02 : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
                rw [h02, hσ0]; exact hp_Wtube))
          filter_upwards [hσ_W_ev] with s hs
          dsimp [Function.comp, Ψ_tube, L_j]
          simp only [mul_zero, mul_one]
          rw [hΨ₃_zero _ (Or.inr hs)]
          dsimp [σ]; simp
        have hc' := hc.congr_of_eventuallyEq hcurve_ev.symm
        have hc2 : HasDerivAt (fun s : ℝ => p i + s * E 0 i) (E 0 i) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (E 0 i)).const_add (p i)
        exact hc'.unique hc2
      · have hcurve_ev : ((fun z => Ψ_tube z i) ∘ L_j) =ᶠ[𝓝 0]
            fun s : ℝ => p i + s * E 1 i := by
          have hσ_W_ev : ∀ᶠ s' : ℝ in 𝓝 0, σ ![0, s'] ∈ W_tube :=
            (hσ_cd.continuous.comp (continuous_pi fun a => by
              fin_cases a
              · exact continuous_const
              · exact continuous_id)).continuousAt.eventually
              (hWtube_open.mem_nhds (by
                dsimp [Function.comp]
                have h02 : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
                rw [h02, hσ0]; exact hp_Wtube))
          filter_upwards [hσ_W_ev] with s hs
          dsimp [Function.comp, Ψ_tube, L_j]
          simp only [mul_zero, mul_one]
          rw [hΨ₃_zero _ (Or.inr hs)]
          dsimp [σ]; simp
        have hc' := hc.congr_of_eventuallyEq hcurve_ev.symm
        have hc2 : HasDerivAt (fun s : ℝ => p i + s * E 1 i) (E 1 i) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (E 1 i)).const_add (p i)
        exact hc'.unique hc2
    have hΨ_tube_0_eq : Ψ_tube 0 = p := by
      dsimp [Ψ_tube]
      have h02 : (![(0 : ℝ), 0] : Vec2) = 0 := by ext a; fin_cases a <;> rfl
      change Ψ₃ 0 (σ ![0, 0]) = p
      rw [h02, hσ0, hΨ₃_zero p (Or.inr hp_Wtube)]
    obtain ⟨V_z, V_q, Ψ_inv, hVz_open, h0_Vz, hVz_sub_Uz0, hVq_open, _,
      hmaps_tube, _, hleft_tube, hright_tube, _, hinv_cd⟩ :=
      exists_smooth_local_diffeo3 hUz0_open hΨ_tube_cd h0_Uz0
        (by rw [hjac_tube_0]; exact hB_unit)
    obtain ⟨r_Vz, hr_Vz_pos, hr_Vz_sub⟩ := Metric.isOpen_iff.mp hVz_open 0 h0_Vz
    let r_loc : ℝ := min (r_Vz / 2) (min (r_0 / 3) (Real.sqrt (r_iso_sq / 4)))
    have hr_loc_pos : 0 < r_loc :=
      lt_min (half_pos hr_Vz_pos) (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
    let B_loc : Set Vec3 := Metric.ball (0 : Vec3) r_loc
    have hBloc_Vz : B_loc ⊆ V_z := fun z hz =>
      hr_Vz_sub (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hz)
        ((min_le_left _ _).trans (half_lt_self hr_Vz_pos).le)))
    let U_loc : Set Vec3 := {q ∈ V_q | Ψ_inv q ∈ B_loc}
    have hUloc_open : IsOpen U_loc :=
      (continuousOn_pi.mpr fun i => (hinv_cd i).continuousOn).isOpen_inter_preimage
        hVq_open isOpen_ball
    have hUloc_eq_img : U_loc = Ψ_tube '' B_loc := by
      ext q; constructor
      · rintro ⟨hqVq, hinv_B⟩
        exact ⟨Ψ_inv q, hinv_B, hright_tube q hqVq⟩
      · rintro ⟨z, hzB, rfl⟩
        exact ⟨hmaps_tube (hBloc_Vz hzB), by rw [hleft_tube z (hBloc_Vz hzB)]; exact hzB⟩
    have hp_Uloc : p ∈ U_loc := by
      rw [hUloc_eq_img]
      exact ⟨0, Metric.mem_ball_self hr_loc_pos, hΨ_tube_0_eq⟩
    have hUloc_Wtube : U_loc ⊆ W_tube := by
      rw [hUloc_eq_img]
      rintro _ ⟨z, hzB, rfl⟩
      have hz_U : z ∈ U_z0 := hVz_sub_Uz0 (hBloc_Vz hzB)
      have hz' : (z 1) ^ 2 + (z 2) ^ 2 < r_0 ^ 2 := hz_U
      refine hΨ₃_maps_Wtube (z 0) (σ ![z 1, z 2]) (hσ_Wtube ![z 1, z 2] ?_)
      unfold euclidSqFin; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hz'.le
    have hUloc_pre : IsPreconnected U_loc := by
      rw [hUloc_eq_img]
      exact (convex_ball (0 : Vec3) r_loc).isPreconnected.image Ψ_tube
        ((continuousOn_pi.mpr fun i => (hΨ_tube_cd i).continuousOn).mono
          (hBloc_Vz.trans hVz_sub_Uz0))
    let K_γ : Set Vec3 := (fun θ => Ψ₃ θ p) '' Icc 0 (2 * Real.pi)
    have hKγ_cpt : IsCompact K_γ := isCompact_Icc.image hψp_cont
    have hΨ_in_Kγ : ∀ t : ℝ, Ψ₃ t p ∈ K_γ := by
      intro t
      let k : ℤ := Int.floor (t / (2 * Real.pi))
      let t₀ : ℝ := t - (k : ℝ) * (2 * Real.pi)
      have ht₀ : t₀ ∈ Icc 0 (2 * Real.pi) :=
        ⟨by dsimp [t₀, k]; linarith [(le_div_iff₀ Real.two_pi_pos).mp
              (Int.floor_le (t / (2 * Real.pi)))],
         by dsimp [t₀, k]; linarith [(div_lt_iff₀ Real.two_pi_pos).mp
              (Int.lt_floor_add_one (t / (2 * Real.pi)))]⟩
      refine ⟨t₀, ht₀, ?_⟩
      have hsum : t = t₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [t₀]; ring
      conv_rhs => rw [hsum]
      exact (hΨ₃_zper k t₀ p hp_Wtube).symm
    have hH_Uloc_sub : H ∩ U_loc ⊆ K_γ := by
      rw [hUloc_eq_img]
      rintro _ ⟨hqH, ⟨z, hzB, rfl⟩⟩
      have hz_norm : ‖z‖ < r_loc := by simpa [B_loc, dist_zero_right] using mem_ball.mp hzB
      have hz1_abs : |z 1| < r_loc :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 1) hz_norm
      have hz2_abs : |z 2| < r_loc :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 2) hz_norm
      have hu_sq_lt : euclidSqFin 2 (![z 1, z 2] : Vec2) < r_iso_sq := by
        have h1 : (z 1) ^ 2 < r_loc ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr_loc_pos])
        have h2 : (z 2) ^ 2 < r_loc ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr_loc_pos])
        have hrl_le : r_loc ≤ Real.sqrt (r_iso_sq / 4) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have hrl_sq : r_loc ^ 2 ≤ r_iso_sq / 4 := by
          have := mul_self_le_mul_self hr_loc_pos.le hrl_le
          rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at this
        unfold euclidSqFin; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      have hz_U : z ∈ U_z0 := hVz_sub_Uz0 (hBloc_Vz hzB)
      have hz' : (z 1) ^ 2 + (z 2) ^ 2 < r_0 ^ 2 := hz_U
      have hσ_W : σ ![z 1, z 2] ∈ W_tube := hσ_Wtube ![z 1, z 2] (by
        unfold euclidSqFin; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact hz'.le)
      have hσ_H : σ ![z 1, z 2] ∈ H := (hΨ₃_pres_H (z 0) (σ ![z 1, z 2]) hσ_W).mp hqH
      have hu0 : (![z 1, z 2] : Vec2) = 0 := hiso_disk ![z 1, z 2] hu_sq_lt hσ_H
      dsimp [Ψ_tube]; rw [hu0, hσ0]
      exact hΨ_in_Kγ (z 0)
    -- Flow-saturated open neighborhood `V_open = ⋃ t, {q ∈ W_tube | Ψ₃ t q ∈ U_loc}`
    let V_open : Set Vec3 := ⋃ t : ℝ, {q ∈ W_tube | Ψ₃ t q ∈ U_loc}
    have hVopen_open : IsOpen V_open :=
      isOpen_iUnion fun t =>
        (continuousOn_pi.mpr fun i => (hΨ₃_t_cd t i).continuousOn).isOpen_inter_preimage
          hWtube_open hUloc_open
    have hVopen_sub_W : V_open ⊆ W_tube := iUnion_subset fun _ _ h => h.1
    have hUloc_sub_V : U_loc ⊆ V_open := fun q hq =>
      mem_iUnion.mpr ⟨0, hUloc_Wtube hq, by rw [hΨ₃_zero q (Or.inr (hUloc_Wtube hq))]; exact hq⟩
    have hp_Vopen : p ∈ V_open := hUloc_sub_V hp_Uloc
    have hVopen_inv : ∀ θ : ℝ, ∀ q ∈ V_open, Ψ₃ θ q ∈ V_open := by
      intro θ q hq
      obtain ⟨t, hqW, htU⟩ := mem_iUnion.mp hq
      refine mem_iUnion.mpr ⟨t - θ, hΨ₃_maps_Wtube θ q hqW, ?_⟩
      rw [← hΨ₃_add (t - θ) θ q (Or.inr hqW), sub_add_cancel]
      exact htU
    have hKγ_sub_V : K_γ ⊆ V_open := by
      rintro _ ⟨θ, _, rfl⟩
      exact hVopen_inv θ p hp_Vopen
    have hH_Vopen_sub : H ∩ V_open ⊆ K_γ := by
      rintro q ⟨hqH, hqV⟩
      obtain ⟨t, hqW, htU⟩ := mem_iUnion.mp hqV
      have htH : Ψ₃ t q ∈ H := (hΨ₃_pres_H t q hqW).mpr hqH
      obtain ⟨τ, _, hτ_eq⟩ := hH_Uloc_sub ⟨htH, htU⟩
      dsimp only [] at hτ_eq
      have hq_eq : q = Ψ₃ (-t + τ) p := by
        calc q = Ψ₃ 0 q := (hΨ₃_zero q (Or.inr hqW)).symm
          _ = Ψ₃ (-t + t) q := by rw [neg_add_cancel]
          _ = Ψ₃ (-t) (Ψ₃ t q) := hΨ₃_add (-t) t q (Or.inr hqW)
          _ = Ψ₃ (-t) (Ψ₃ τ p) := by rw [← hτ_eq]
          _ = Ψ₃ (-t + τ) p := (hΨ₃_add (-t) τ p (Or.inr hp_Wtube)).symm
      rw [hq_eq]
      exact hΨ_in_Kγ (-t + τ)
    -- `U_loc` meets `extDomain3 S P H` because `p ∈ U_loc ∩ frontier H`
    have hUloc_meets_W : (U_loc ∩ extDomain3 S P H).Nonempty := by
      by_contra hempty
      have hsub_H : U_loc ⊆ H := by
        intro y hy
        by_contra hy_notH
        have hsdiff : y ∈ O \ H := ⟨hWtube_O (hUloc_Wtube hy), hy_notH⟩
        rw [hO_sdiff] at hsdiff
        exact hempty ⟨y, hy, hsdiff.2⟩
      exact hp.1.2 (interior_maximal hsub_H hUloc_open hp_Uloc)
    obtain ⟨y₀, hy₀_Uloc, hy₀_WH⟩ := hUloc_meets_W
    have hy₀_notH : y₀ ∉ H := fun hyH =>
      disjoint_extDomain3_of_subset_collarH0 hfam.H_sub_H0 y₀ hyH hy₀_WH
    have h_preconn : IsPreconnected (extDomain3 S P H ∪ (V_open \ (V_open ∩ ∅))) := by
      simp only [Set.inter_empty, Set.sdiff_empty]
      rw [isPreconnected_iff_subset_of_disjoint]
      intro A_s B_s hAs hBs hsub hdisj
      have hW_sub : extDomain3 S P H ⊆ A_s ∪ B_s := subset_union_left.trans hsub
      have hW_disj : extDomain3 S P H ∩ (A_s ∩ B_s) = ∅ :=
        subset_eq_empty (inter_subset_inter_left _ subset_union_left) hdisj
      rcases isPreconnected_iff_subset_of_disjoint.mp hfam.W_H_connected.isPreconnected
        A_s B_s hAs hBs hW_sub hW_disj with hWA | hWB
      · left
        rintro q (hqW | hqV)
        · exact hWA hqW
        · obtain ⟨t, hqW, htU⟩ := mem_iUnion.mp hqV
          let Γ : Set Vec3 := (Ψ₃ (-t)) '' U_loc
          have hΓ_pre : IsPreconnected Γ :=
            hUloc_pre.image (Ψ₃ (-t))
              ((continuousOn_pi.mpr fun i => (hΨ₃_t_cd (-t) i).continuousOn).mono hUloc_Wtube)
          have hq_Γ : q ∈ Γ := ⟨Ψ₃ t q, htU, by
            rw [← hΨ₃_add (-t) t q (Or.inr hqW), neg_add_cancel, hΨ₃_zero q (Or.inr hqW)]⟩
          have hΓ_sub : Γ ⊆ extDomain3 S P H ∪ V_open := by
            rintro _ ⟨w, hw, rfl⟩
            exact Or.inr (hVopen_inv (-t) w (hUloc_sub_V hw))
          have hy_t_WH : Ψ₃ (-t) y₀ ∈ extDomain3 S P H := by
            have hy_t_notH : Ψ₃ (-t) y₀ ∉ H := fun hH =>
              hy₀_notH ((hΨ₃_pres_H (-t) y₀ (hUloc_Wtube hy₀_Uloc)).mp hH)
            have hsdiff : Ψ₃ (-t) y₀ ∈ O \ H :=
              ⟨hWtube_O (hΨ₃_maps_Wtube (-t) y₀ (hUloc_Wtube hy₀_Uloc)), hy_t_notH⟩
            rw [hO_sdiff] at hsdiff; exact hsdiff.2
          have hΓ_disj : Γ ∩ (A_s ∩ B_s) = ∅ :=
            subset_eq_empty (inter_subset_inter_left _ hΓ_sub) hdisj
          rcases isPreconnected_iff_subset_of_disjoint.mp hΓ_pre
            A_s B_s hAs hBs (hΓ_sub.trans hsub) hΓ_disj with hΓA | hΓB
          · exact hΓA hq_Γ
          · exfalso
            have hmem : Ψ₃ (-t) y₀ ∈ (extDomain3 S P H ∪ V_open) ∩ (A_s ∩ B_s) :=
              ⟨Or.inl hy_t_WH, hWA hy_t_WH, hΓB ⟨y₀, hy₀_Uloc, rfl⟩⟩
            rw [hdisj] at hmem; exact hmem
      · right
        rintro q (hqW | hqV)
        · exact hWB hqW
        · obtain ⟨t, hqW, htU⟩ := mem_iUnion.mp hqV
          let Γ : Set Vec3 := (Ψ₃ (-t)) '' U_loc
          have hΓ_pre : IsPreconnected Γ :=
            hUloc_pre.image (Ψ₃ (-t))
              ((continuousOn_pi.mpr fun i => (hΨ₃_t_cd (-t) i).continuousOn).mono hUloc_Wtube)
          have hq_Γ : q ∈ Γ := ⟨Ψ₃ t q, htU, by
            rw [← hΨ₃_add (-t) t q (Or.inr hqW), neg_add_cancel, hΨ₃_zero q (Or.inr hqW)]⟩
          have hΓ_sub : Γ ⊆ extDomain3 S P H ∪ V_open := by
            rintro _ ⟨w, hw, rfl⟩
            exact Or.inr (hVopen_inv (-t) w (hUloc_sub_V hw))
          have hy_t_WH : Ψ₃ (-t) y₀ ∈ extDomain3 S P H := by
            have hy_t_notH : Ψ₃ (-t) y₀ ∉ H := fun hH =>
              hy₀_notH ((hΨ₃_pres_H (-t) y₀ (hUloc_Wtube hy₀_Uloc)).mp hH)
            have hsdiff : Ψ₃ (-t) y₀ ∈ O \ H :=
              ⟨hWtube_O (hΨ₃_maps_Wtube (-t) y₀ (hUloc_Wtube hy₀_Uloc)), hy_t_notH⟩
            rw [hO_sdiff] at hsdiff; exact hsdiff.2
          have hΓ_disj : Γ ∩ (A_s ∩ B_s) = ∅ :=
            subset_eq_empty (inter_subset_inter_left _ hΓ_sub) hdisj
          rcases isPreconnected_iff_subset_of_disjoint.mp hΓ_pre
            A_s B_s hAs hBs (hΓ_sub.trans hsub) hΓ_disj with hΓA | hΓB
          · exfalso
            have hmem : Ψ₃ (-t) y₀ ∈ (extDomain3 S P H ∪ V_open) ∩ (A_s ∩ B_s) :=
              ⟨Or.inl hy_t_WH, hΓA ⟨y₀, hy₀_Uloc, rfl⟩, hWB hy_t_WH⟩
            rw [hdisj] at hmem; exact hmem
          · exact hΓB hq_Γ
    exact maximal_ext_excision_contradiction4 hfam hmax hp hO_erg hO_sdiff hWtube_O hadm_ext hag_W
      hVopen_open hVopen_sub_W isClosed_empty
      (by simpa [Set.inter_empty, Set.sdiff_empty] using hp_Vopen)
      (by simpa [Set.inter_empty, Set.sdiff_empty] using hVopen_inv)
      h_preconn
      (fun _ _ _ ha₀ => False.elim ha₀.2)
      (by
        simp only [Set.inter_empty, Set.sdiff_empty]
        exact (closure_minimal hH_Vopen_sub hKγ_cpt.isClosed).trans hKγ_sub_V)

/-- **Radu Proposition 4.9** (`arXiv:2609.23872v3`, Subsection 4.3, pages 43–46):
for any Zorn-maximal extension `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`), no boundary point
`p ∈ frontier H ∩ S.openErgoregion3` admits a smooth strictly `T`-null-convex supporting
hypersurface (`¬ HasStrictTNullConvexSupportAt4 S H p`). -/
theorem maximal_ext_no_strict_T_null_convex_support4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    (hmax : ∀ {H' : Set Vec3} {Z' : VecField4} {Φ' : ℝ → Vec4 → Vec4},
      IsMaximalFamilyExt4 S P ε₀ H' Z' Φ' →
      H' ⊆ H →
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H), Z' x = Z x) →
      H' = H)
    {p : Vec3} (hp : p ∈ frontier H ∩ S.openErgoregion3) :
    ¬ HasStrictTNullConvexSupportAt4 S H p := by
  rintro ⟨V_f, f₃, hVf_open, hp_Vf, hVf_erg, hf₃_cd, hf₃_p, hf₃_H, hgrad_ne, hf₃_hess⟩
  obtain ⟨O, W_tube, Z_ext, Φ_ext, _, hO_erg, hO_sdiff, hWtube_open, hWtube_conn, hWtube_O,
    hp_Kγ, _, hKγ_Wtube, _, hadm_ext, hΦext_Wtube, hag_W, hΨ₃_pres_H⟩ :=
    maximal_ext_periodic_orbit_tube4 hε₀ hfam hp hVf_open hp_Vf hVf_erg
      hf₃_cd hf₃_p hf₃_H hgrad_ne hf₃_hess
  have hp_Wtube : p ∈ W_tube := hKγ_Wtube hp_Kγ
  by_cases h_sub : ∃ θ ∈ Ioo 0 (2 * Real.pi),
      spatialProj4 (Φ_ext θ (spacetimePoint4 0 p)) = p
  · exact maximal_ext_no_support_of_subperiod_spatial_orbit4 hε₀ hfam hmax hp
      hVf_open hp_Vf hVf_erg hf₃_cd hf₃_p hf₃_H hgrad_ne hf₃_hess
      hO_erg hO_sdiff hWtube_open hWtube_conn hWtube_O hp_Wtube
      hadm_ext hΦext_Wtube hag_W hΨ₃_pres_H h_sub
  · exact maximal_ext_no_support_of_simple_spatial_orbit4 hfam hmax hp
      hVf_open hp_Vf hf₃_cd hf₃_p hf₃_H hgrad_ne hf₃_hess
      hO_erg hO_sdiff hWtube_open hWtube_O hp_Wtube
      hadm_ext hΦext_Wtube hag_W hΨ₃_pres_H h_sub

end TruthMines.DegenerateErgoregionKillingExtension
