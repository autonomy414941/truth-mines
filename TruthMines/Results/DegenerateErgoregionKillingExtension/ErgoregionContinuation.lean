module

public import TruthMines.Results.DegenerateErgoregionKillingExtension.ErgosurfaceReflection4

/-!
# Global Smooth (`C^∞`) Ergoregion and Ergosurface Rotational Killing Extension under `NT`

Adapts Subsection 5.1 (Theorem 1.2) and the ergosurface-crossing first step of Proposition 5.2 of
Radu (`arXiv:2609.23872v3`, pages 48–53) to rotating degenerate (`κ = 0`) horizons for any smooth
(`C^∞`, non-analytic) 4D stationary pure-vacuum exterior `S : RotatingDegenerateVacuumExterior4`
equipped with a validated degenerate (`κ = 0`) collar convexity package
`P : DegenerateCollarConvexityPackage4 S`:

* **Flat-Fiber `(g(T, T), ψ)` Ergosurface Reflection (`ergosurface_boundary_null_geodesic_reflection4`,
  Radu Lemma 5.1)**:
  Constructs local flat-fiber coordinates `(x⁰, x¹, θ, ϕ)` around any contact point
  `p₀ ∈ π⁻¹(∂H) ∩ E₀` in which `x⁰ = g(T, T)`, `x¹ = ψ - ψ(p₀)`, `T = ∂_θ`, and the `2D` fiber
  metric takes the canonical null-normalized form `G(x) = !![x⁰, 1; 1, 0]` (`W[T, ∂_ϕ] ≡ 1`);
  proves product invariance `U_H ∩ {x⁰ > 0} = O × P` and the boundary closure identities
  `∂_ϕ σ = 0`, `∂_ϕ ω^ϕ = -α(x)`, `Ω^ϕ_{01} = 0` from Killing invariance and Papapetrou–Carter
  circularity; and reflects the reduced `5`-component geodesic ODE `(x(τ), -v(-τ), ℓ(-τ))` across
  `τ = 0` to continue `(γ, v)` inside `π⁻¹(∂H)` past `s₀`.
* **Vacuity of `H ∩ {g(T, T) > 0}` and `2π`-Periodic Ergosurface Extension**:
  Combines Proposition 4.2, Lemma 5.1, and Lemma 3.3(ii) (`NT` compact length bound) to prove
  `H ∩ S.openErgoregion3 = ∅` (`P.C_plus ∪ S.openErgoregion3 = extDomain3 S P H`), then applies
  strict `T`-null convexity of `-g(T, T)` across `E₀ \ C₊` and `compact_slice_periodic_killing_extension`
  to extend `(Z, Φ)` across a connected stationary open neighborhood of `S.closedErgoregion`,
  yielding global local-timelike Killing coverage on `S.exteriorDomain`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-! ### 2. Global reach across the open ergoregion `H ∩ {g(T, T) > 0} = ∅` (Radu Theorem 1.2) -/

/-- **Radu Theorem 1.2** (`arXiv:2609.23872v3`, Subsection 5.1, eqs. `(5.24)–(5.28)`):
for any Zorn-maximal rotational extension `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`), `H` is disjoint from the
spatial open ergoregion `S.openErgoregion3`, so `extDomain3 S P H = P.C_plus ∪ S.openErgoregion3`. -/
private theorem maximal_ext_disjoint_openErgoregion3
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    (hmax : ∀ {H' : Set Vec3} {Z' : VecField4} {Φ' : ℝ → Vec4 → Vec4},
      IsMaximalFamilyExt4 S P ε₀ H' Z' Φ' →
      H' ⊆ H →
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H), Z' x = Z x) →
      H' = H) :
    H ∩ S.openErgoregion3 = ∅ ∧
    extDomain3 S P H = P.C_plus ∪ S.openErgoregion3 := by
  have hH_closed : IsClosed H := hfam.H_compact.isClosed
  have hdisj : H ∩ S.openErgoregion3 = ∅ := by
    by_contra hne
    obtain ⟨q_h, hqh_H, hqh_erg⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hqh_H0 : q_h ∈ collarH0 S P := hfam.H_sub_H0 hqh_H
    have hqh_D0 : q_h ∈ collarD0 S P := collarH0_subset_collarD0 S P hqh_H0
    -- 1. First entry `q₀ ∈ frontier H ∩ S.openErgoregion3` along a path from `C_+` to `q_h`
    obtain ⟨hD_pc, q_c, ⟨hqc_D, hqc_erg⟩, hqc_Cp⟩ := P.component_meets_C_plus q_h hqh_D0
    have hqh_in : q_h ∈ connectedComponentIn (collarD0 S P) q_h ∩ S.openErgoregion3 :=
      ⟨mem_connectedComponentIn hqh_D0, hqh_erg⟩
    obtain ⟨γ_p, hγ_p_in⟩ := hD_pc.joinedIn q_c ⟨hqc_D, hqc_erg⟩ q_h hqh_in
    have hqc_not_H : q_c ∉ H := fun hH => (hfam.H_sub_H0 hH).2 hqc_Cp
    let c_fn : ℝ → Vec3 := fun t => γ_p (Set.projIcc (0 : ℝ) 1 zero_le_one t)
    have hc_cont : Continuous c_fn :=
      γ_p.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
    have hc_0 : c_fn 0 = q_c := by
      dsimp [c_fn]
      have : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp
      rw [this]; exact γ_p.source
    have hc_1 : c_fn 1 = q_h := by
      dsimp [c_fn]
      have : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by ext; simp
      rw [this]; exact γ_p.target
    have hc_erg : ∀ t ∈ Set.Icc (0 : ℝ) 1, c_fn t ∈ S.openErgoregion3 := by
      intro t ht
      exact (hγ_p_in (Set.projIcc (0 : ℝ) 1 zero_le_one t)).2
    let S_hit : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ c_fn ⁻¹' H
    have hS_closed : IsClosed S_hit := isClosed_Icc.inter (hH_closed.preimage hc_cont)
    have hS_ne : S_hit.Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by show c_fn 1 ∈ H; rw [hc_1]; exact hqh_H⟩
    have hS_bdd : BddBelow S_hit := ⟨0, fun _ ht => ht.1.1⟩
    let t_star : ℝ := sInf S_hit
    have ht_mem : t_star ∈ S_hit := hS_closed.csInf_mem hS_ne hS_bdd
    have ht_pos : 0 < t_star := by
      refine lt_of_le_of_ne ht_mem.1.1 ?_
      intro h0
      have hmem0 : (0 : ℝ) ∈ S_hit := h0 ▸ ht_mem
      have : q_c ∈ H := hc_0 ▸ hmem0.2
      exact hqc_not_H this
    let q₀ : Vec3 := c_fn t_star
    have hq₀_H : q₀ ∈ H := ht_mem.2
    have hq₀_erg : q₀ ∈ S.openErgoregion3 := hc_erg t_star ht_mem.1
    have hq₀_fr : q₀ ∈ frontier H := by
      refine ⟨subset_closure hq₀_H, fun hint => ?_⟩
      have hpre_open : IsOpen (c_fn ⁻¹' interior H) := isOpen_interior.preimage hc_cont
      obtain ⟨r_t, hr_t_pos, hball_t⟩ := Metric.isOpen_iff.mp hpre_open t_star hint
      let t' : ℝ := t_star - min (t_star / 2) (r_t / 2)
      have ht'_lt : t' < t_star := by
        dsimp [t']; linarith [lt_min (half_pos ht_pos) (half_pos hr_t_pos)]
      have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, le_trans (le_of_lt ht'_lt) ht_mem.1.2⟩
        have : min (t_star / 2) (r_t / 2) ≤ t_star / 2 := min_le_left _ _
        dsimp [t']; linarith
      have ht'_ball : t' ∈ Metric.ball t_star r_t := by
        rw [Metric.mem_ball, Real.dist_eq]
        have h1 : min (t_star / 2) (r_t / 2) ≤ r_t / 2 := min_le_right _ _
        have h2 : 0 < min (t_star / 2) (r_t / 2) := lt_min (half_pos ht_pos) (half_pos hr_t_pos)
        dsimp [t']
        rw [abs_of_neg (by linarith)]
        linarith
      have ht'_in_H : c_fn t' ∈ H := interior_subset (hball_t ht'_ball)
      have ht'_S : t' ∈ S_hit := ⟨ht'_Icc, ht'_in_H⟩
      exact not_le_of_gt ht'_lt (csInf_le hS_bdd ht'_S)
    -- 2. Initiate a boundary `T`-orthogonal null geodesic at `q₀` and wrap `euclidGeodVec8 S.g`
    --    in a global `C^∞` cutoff flow around a compact phase-space box `K8` over `H_0`
    obtain ⟨h_init, h_cont⟩ :=
      maximal_ext_boundary_null_geodesic_initiation_and_continuation4 hε₀ hfam hmax
    obtain ⟨η₄, γ₀, v₀, hη₄_pos, hgeo₀, hγ₀_0, hγ₀_fr⟩ := h_init q₀ ⟨hq₀_fr, hq₀_erg⟩
    obtain ⟨C_H0, hC_H0_pos, hH0_len_bd⟩ :=
      euclidUnitTOrthNullGeod_length_bound_of_compact S P.H0_compact (fun _ hq => hq.1.1)
    let L_box : ℝ := C_H0 + 2
    let U8 : Set (Fin 8 → ℝ) := {z : Fin 8 → ℝ | unpackX44 z ∈ stationaryCylinder4 S.Q}
    have hU8_open : IsOpen U8 :=
      (isOpen_stationaryCylinder4 S.isOpen_Q).preimage contDiff_unpackX44.continuous
    have hU8_sub_Ω : U8 ⊆ {z : Fin 8 → ℝ | unpackX44 z ∈ stationaryCylinder4 S.Ω₃} :=
      fun _ hz => S.Q_sub_Ω₃ hz
    let BoxParam : Set (ℝ × Vec3 × Vec4) :=
      Set.Icc (-L_box) L_box ×ˢ
      (collarH0 S P ×ˢ Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-2 : ℝ) 2)
    have hBox_cpt : IsCompact BoxParam :=
      isCompact_Icc.prod (P.H0_compact.prod (isCompact_univ_pi fun _ => isCompact_Icc))
    let packMap : ℝ × Vec3 × Vec4 → (Fin 8 → ℝ) :=
      fun p => pack44 (spacetimePoint4 p.1 p.2.1) p.2.2
    have hpackMap_cont : Continuous packMap := by
      refine continuous_pi fun k => ?_
      dsimp [packMap, pack44]
      split_ifs with hk
      · let μ : Fin 4 := ⟨k.1, hk⟩
        have hsp_c : Continuous (fun p : ℝ × Vec3 × Vec4 => spacetimePoint4 p.1 p.2.1) :=
          continuous_spacetimePoint4.comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
        exact (continuous_apply μ).comp hsp_c
      · let ν : Fin 4 := ⟨k.1 - 4, by omega⟩
        exact (continuous_apply ν).comp (continuous_snd.comp continuous_snd)
    let K8 : Set (Fin 8 → ℝ) := packMap '' BoxParam
    have hK8_cpt : IsCompact K8 := hBox_cpt.image hpackMap_cont
    have hK8_sub_U8 : K8 ⊆ U8 := by
      rintro _ ⟨⟨t, q, v⟩, ⟨_, hq_H0, _⟩, rfl⟩
      show unpackX44 (pack44 (spacetimePoint4 t q) v) ∈ stationaryCylinder4 S.Q
      rw [unpackX44_pack44]
      exact (mem_stationaryCylinder4_spacetimePoint4 S.Q t q).mpr hq_H0.1.1
    obtain ⟨V8, F8_cut, Φ8_cut, hV8_open, hK8_V8, hV8_U8, _, hF8_eq, hΦ8_cd, hΦ8_0, _, hΦ8_ode⟩ :=
      exists_global_cutoff_ode_flow_fin hU8_open hK8_cpt hK8_sub_U8
        ((contDiffOn_euclidGeodVec8 S).mono hU8_sub_Ω)
    let z₀ : Fin 8 → ℝ := pack44 (γ₀ 0) (v₀ 0)
    let z_g : ℝ → (Fin 8 → ℝ) := fun s => Φ8_cut s z₀
    let γ_g : ℝ → Vec4 := fun s => unpackX44 (z_g s)
    let v_g : ℝ → Vec4 := fun s => unpackV44 (z_g s)
    have hz_g_cd : ContDiff ℝ (⊤ : ℕ∞) z_g :=
      hΦ8_cd.comp (contDiff_id.prodMk contDiff_const)
    have hγ_g_cont : Continuous γ_g := contDiff_unpackX44.continuous.comp hz_g_cd.continuous
    have hv_g_cont : Continuous v_g := contDiff_unpackV44.continuous.comp hz_g_cd.continuous
    have h0_Icc4 : (0 : ℝ) ∈ Set.Icc (-η₄) η₄ := ⟨by linarith, by linarith⟩
    have hv_coord_le1 : ∀ {w : Vec4}, euclidSq4 w = 1 → ∀ μ : Fin 4, |w μ| ≤ 1 := by
      intro w hw μ
      have hsq : (w μ) ^ 2 ≤ 1 := by
        rw [← hw]
        exact Finset.single_le_sum (f := fun ν : Fin 4 => (w ν) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
    have hz₀_K8 : z₀ ∈ K8 := by
      refine ⟨(0, q₀, v₀ 0), ⟨⟨by dsimp [L_box]; linarith, by dsimp [L_box]; linarith⟩,
        hfam.H_sub_H0 hq₀_H, fun μ _ => ?_⟩, ?_⟩
      · have h1 := hv_coord_le1 (hgeo₀.unit_speed 0 h0_Icc4) μ
        exact ⟨by linarith [abs_le.mp h1], by linarith [abs_le.mp h1]⟩
      · dsimp [packMap, z₀]; rw [hγ₀_0]
    have hz_g_0 : z_g 0 = z₀ := hΦ8_0 z₀
    have hγ_g_0 : γ_g 0 = spacetimePoint4 0 q₀ := by
      dsimp [γ_g]; rw [hz_g_0, unpackX44_pack44, hγ₀_0]
    have hv_g_0 : v_g 0 = v₀ 0 := by
      dsimp [v_g]; rw [hz_g_0, unpackV44_pack44]
    -- Helper: wherever `z_g s ∈ V8`, `(γ_g, v_g)` satisfies the Euclidean geodesic ODE at `s`
    have hode_at_V8 : ∀ {s : ℝ}, z_g s ∈ V8 →
        γ_g s ∈ stationaryCylinder4 S.Q ∧
        (∀ μ : Fin 4, HasDerivAt (fun t => γ_g t μ) (v_g s μ) s) ∧
        (∀ μ : Fin 4,
          HasDerivAt (fun t => v_g t μ) (euclidGeodAccelVec4 S.g (γ_g s) (v_g s) μ) s) := by
      intro s hzs
      have hQ : γ_g s ∈ stationaryCylinder4 S.Q := hV8_U8 hzs
      have hpack_zg : ∀ t : ℝ, pack44 (γ_g t) (v_g t) = z_g t :=
        fun t => pack44_unpack (z_g t)
      have hode8 : ∀ k : Fin 8,
          HasDerivAt (fun t => pack44 (γ_g t) (v_g t) k)
            (pack44 (v_g s) (euclidGeodAccelVec4 S.g (γ_g s) (v_g s)) k) s := by
        intro k
        have hk := hΦ8_ode s z₀ k
        rw [hF8_eq (z_g s) hzs] at hk
        simpa only [hpack_zg, euclidGeodVec8, γ_g, v_g] using hk
      exact ⟨hQ, (hasDerivAt_pack44_iff.mp hode8).1, (hasDerivAt_pack44_iff.mp hode8).2⟩
    -- 3. Local agreement `z_g = pack44 γ₀ v₀` on `[-η₁, η₁]` (`0 < η₁`)
    obtain ⟨r_g, hr_g_pos, hball_zg⟩ :=
      Metric.isOpen_iff.mp (hV8_open.preimage hz_g_cd.continuous) 0
        (by show z_g 0 ∈ V8; rw [hz_g_0]; exact hK8_V8 hz₀_K8)
    have hpack₀_cont : ContinuousOn (fun s => pack44 (γ₀ s) (v₀ s)) (Set.Icc (-η₄) η₄) := by
      refine continuousOn_pi.mpr fun k s hs => ?_
      dsimp [pack44]
      split_ifs with hk
      · exact (hgeo₀.deriv_pos s hs ⟨k.1, hk⟩).continuousAt.continuousWithinAt
      · exact (hgeo₀.deriv_vel s hs ⟨k.1 - 4, by omega⟩).continuousAt.continuousWithinAt
    have hpack₀_ca : ContinuousAt (fun s => pack44 (γ₀ s) (v₀ s)) 0 :=
      hpack₀_cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨r_0, hr_0_pos, hball_p0⟩ :=
      Metric.eventually_nhds_iff.mp (hpack₀_ca.preimage_mem_nhds (hV8_open.mem_nhds (hK8_V8 hz₀_K8)))
    let η₁ : ℝ := min (min (η₄ / 2) (1 / 2)) (min (r_g / 2) (r_0 / 2))
    have hη₁_pos : 0 < η₁ :=
      lt_min (lt_min (half_pos hη₄_pos) (by norm_num))
        (lt_min (half_pos hr_g_pos) (half_pos hr_0_pos))
    have hη₁_lt_η₄ : η₁ < η₄ :=
      lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hη₄_pos)
    have hη₁_le_half : η₁ ≤ 1 / 2 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hzg_V8_η₁ : ∀ s ∈ Set.Icc (-η₁) η₁, z_g s ∈ V8 := by
      intro s hs
      apply hball_zg
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have : η₁ ≤ r_g / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hp0_V8_η₁ : ∀ s ∈ Set.Icc (-η₁) η₁, pack44 (γ₀ s) (v₀ s) ∈ V8 := by
      intro s hs
      apply hball_p0
      rw [Real.dist_eq, sub_zero, abs_lt]
      have : η₁ ≤ r_0 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hzg_eq_p0 : ∀ s ∈ Set.Icc (-η₁) η₁, z_g s = pack44 (γ₀ s) (v₀ s) := by
      refine ode_unique_on_Icc (U := V8) (F := euclidGeodVec8 S.g) hV8_open
        (((contDiffOn_euclidGeodVec8 S).mono (hV8_U8.trans hU8_sub_Ω)).of_le (by simp))
        (t₀ := 0) ⟨by linarith, by linarith⟩
        hzg_V8_η₁ hp0_V8_η₁
        (fun s hs k => by
          have hk := hΦ8_ode s z₀ k
          rwa [hF8_eq (z_g s) (hzg_V8_η₁ s hs)] at hk)
        (fun s hs => by
          have hs₄ : s ∈ Set.Icc (-η₄) η₄ :=
            ⟨by linarith [hs.1, hη₁_lt_η₄], by linarith [hs.2, hη₁_lt_η₄]⟩
          have hpair := hasDerivAt_pack44_iff.mpr ⟨hgeo₀.deriv_pos s hs₄, hgeo₀.deriv_vel s hs₄⟩
          intro k
          simpa only [euclidGeodVec8, unpackX44_pack44, unpackV44_pack44] using hpair k)
        hz_g_0
    -- 4. Supremum reach `s_+ = sSup T_reach` inside `[0, C_H0 + 1]`
    let T_reach : Set ℝ :=
      {T : ℝ | 0 ≤ T ∧ T ≤ C_H0 + 1 ∧
        ∀ s ∈ Set.Icc (-η₁) T, z_g s ∈ V8 ∧ spatialProj4 (γ_g s) ∈ frontier H}
    have hη₁_mem : η₁ ∈ T_reach := by
      refine ⟨le_of_lt hη₁_pos, by linarith [hC_H0_pos, hη₁_le_half], fun s hs => ?_⟩
      refine ⟨hzg_V8_η₁ s hs, ?_⟩
      have hs₄ : s ∈ Set.Icc (-η₄) η₄ :=
        ⟨by linarith [hs.1, hη₁_lt_η₄], by linarith [hs.2, hη₁_lt_η₄]⟩
      have hγ_eq : γ_g s = γ₀ s := by
        dsimp [γ_g]; rw [hzg_eq_p0 s hs, unpackX44_pack44]
      rw [hγ_eq]
      exact (hγ₀_fr s hs₄).1
    have hT_ne : T_reach.Nonempty := ⟨η₁, hη₁_mem⟩
    have hT_bdd : BddAbove T_reach := ⟨C_H0 + 1, fun _ hT => hT.2.1⟩
    let s_plus : ℝ := sSup T_reach
    have hη₁_le_sp : η₁ ≤ s_plus := le_csSup hT_bdd hη₁_mem
    have hsp_pos : 0 < s_plus := lt_of_lt_of_le hη₁_pos hη₁_le_sp
    have hsp_le_max : s_plus ≤ C_H0 + 1 := csSup_le hT_ne fun _ hT => hT.2.1
    have hbefore_sp : ∀ s ∈ Set.Ico (-η₁) s_plus,
        z_g s ∈ V8 ∧ spatialProj4 (γ_g s) ∈ frontier H := by
      intro s hs
      obtain ⟨T, hT_mem, hs_lt_T⟩ := (lt_csSup_iff hT_bdd hT_ne).mp hs.2
      exact hT_mem.2.2 s ⟨hs.1, le_of_lt hs_lt_T⟩
    -- Constraints hold on `[-η₁, s_+)` and hence by continuity at `s_+`
    have hconstr_before : ∀ s ∈ Set.Ico (-η₁) s_plus,
        euclidSq4 (v_g s) = 1 ∧
        quadForm4 (S.g (γ_g s)) (v_g s) = 0 ∧
        bilinForm4 (S.g (γ_g s)) (stationaryVec4 (γ_g s)) (v_g s) = 0 := by
      intro s hs
      let b : ℝ := max s 0
      have hb_Ico : b ∈ Set.Ico (-η₁) s_plus :=
        ⟨le_trans hs.1 (le_max_left s 0), max_lt hs.2 hsp_pos⟩
      have hsub_b : ∀ u ∈ Set.Icc (-η₁) b, z_g u ∈ V8 := fun u hu =>
        (hbefore_sp u ⟨hu.1, lt_of_le_of_lt hu.2 hb_Ico.2⟩).1
      have hpres := euclidGeod_preserves_constraints4 S
        (a := -η₁) (b := b) (s₀ := 0)
        ⟨by linarith, le_max_right s 0⟩
        (fun u hu => S.Q_sub_Ω₃ (hode_at_V8 (hsub_b u hu)).1)
        (fun u hu => (hode_at_V8 (hsub_b u hu)).2.1)
        (fun u hu => (hode_at_V8 (hsub_b u hu)).2.2)
        (by rw [hv_g_0]; exact hgeo₀.unit_speed 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.null_vel 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.orth_T 0 h0_Icc4)
      exact hpres s ⟨hs.1, le_max_left s 0⟩
    have hsp_fr : spatialProj4 (γ_g s_plus) ∈ frontier H := by
      have hcont_sp : Continuous (fun s => spatialProj4 (γ_g s)) :=
        contDiff_spatialProj4.continuous.comp hγ_g_cont
      have hcl_pre : IsClosed ((fun s => spatialProj4 (γ_g s)) ⁻¹' frontier H) :=
        isClosed_frontier.preimage hcont_sp
      have hmem_cl : s_plus ∈ closure (Set.Ioo (-η₁) s_plus) := by
        rw [closure_Ioo (by linarith : -η₁ ≠ s_plus)]
        exact ⟨by linarith, le_rfl⟩
      exact closure_minimal
        (fun s hs => (hbefore_sp s ⟨le_of_lt hs.1, hs.2⟩).2) hcl_pre hmem_cl
    have hsp_unit : euclidSq4 (v_g s_plus) = 1 := by
      have hcont_u : Continuous (fun s => euclidSq4 (v_g s)) := by
        unfold euclidSq4 euclidSqFin
        exact continuous_finsetSum _ fun μ _ => ((continuous_apply μ).comp hv_g_cont).pow 2
      have hcl_u : IsClosed ((fun s => euclidSq4 (v_g s)) ⁻¹' {(1 : ℝ)}) :=
        isClosed_singleton.preimage hcont_u
      have hmem_cl : s_plus ∈ closure (Set.Ioo (-η₁) s_plus) := by
        rw [closure_Ioo (by linarith : -η₁ ≠ s_plus)]
        exact ⟨by linarith, le_rfl⟩
      exact closure_minimal
        (fun s hs => (hconstr_before s ⟨le_of_lt hs.1, hs.2⟩).1) hcl_u hmem_cl
    have ht_bound_sp : |γ_g s_plus 0| ≤ L_box := by
      have hle_lt : ∀ s ∈ Set.Ioo 0 s_plus, |γ_g s 0| ≤ C_H0 + 1 := by
        intro s hs
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u => γ_g u 0) (f' := fun u => v_g u 0) (C := 1)
          (fun u hu =>
            ((hode_at_V8 (hbefore_sp u ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 hs.2⟩).1).2.1
              0).hasDerivWithinAt)
          (fun u hu => by
            have h1 := hv_coord_le1
              (hconstr_before u ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 hs.2⟩).1 0
            simpa [Real.norm_eq_abs] using h1)
          (convex_Icc 0 s) (left_mem_Icc.mpr (le_of_lt hs.1)) (right_mem_Icc.mpr (le_of_lt hs.1))
        have hγ00 : γ_g 0 0 = 0 := by rw [hγ_g_0]; rfl
        rw [hγ00, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
            abs_of_pos hs.1, one_mul] at hm
        linarith [hs.2, hsp_le_max]
      have hcl_t : IsClosed {s : ℝ | |γ_g s 0| ≤ C_H0 + 1} :=
        isClosed_le (continuous_abs.comp ((continuous_apply 0).comp hγ_g_cont)) continuous_const
      have hmem_cl : s_plus ∈ closure (Set.Ioo 0 s_plus) := by
        rw [closure_Ioo (ne_of_lt hsp_pos)]
        exact ⟨le_of_lt hsp_pos, le_rfl⟩
      have hle1 : |γ_g s_plus 0| ≤ C_H0 + 1 := closure_minimal hle_lt hcl_t hmem_cl
      dsimp [L_box]; linarith
    have hz_sp_K8 : z_g s_plus ∈ K8 := by
      have hq_sp_H : spatialProj4 (γ_g s_plus) ∈ H := by
        have hfr := hsp_fr; rw [frontier, hH_closed.closure_eq] at hfr; exact hfr.1
      refine ⟨(γ_g s_plus 0, spatialProj4 (γ_g s_plus), v_g s_plus),
        ⟨⟨(abs_le.mp ht_bound_sp).1, (abs_le.mp ht_bound_sp).2⟩,
         hfam.H_sub_H0 hq_sp_H, fun μ _ => ?_⟩, ?_⟩
      · have h1 := hv_coord_le1 hsp_unit μ
        exact ⟨by linarith [abs_le.mp h1], by linarith [abs_le.mp h1]⟩
      · dsimp [packMap]; rw [spacetimePoint4_eta]; exact pack44_unpack (z_g s_plus)
    have hz_sp_V8 : z_g s_plus ∈ V8 := hK8_V8 hz_sp_K8
    have hsp_in_T : s_plus ∈ T_reach := by
      refine ⟨le_of_lt hsp_pos, hsp_le_max, fun s hs => ?_⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact ⟨hz_sp_V8, hsp_fr⟩
      · exact hbefore_sp s ⟨hs.1, hlt⟩
    -- 5. Nontrapping length bound `s_+ ≤ C_H0`, so `s_+ < C_H0 + 1`, and open continuation past `s_+`
    have hconstr_Icc : ∀ s ∈ Set.Icc (-η₁) s_plus,
        euclidSq4 (v_g s) = 1 ∧
        quadForm4 (S.g (γ_g s)) (v_g s) = 0 ∧
        bilinForm4 (S.g (γ_g s)) (stationaryVec4 (γ_g s)) (v_g s) = 0 :=
      euclidGeod_preserves_constraints4 S
        (a := -η₁) (b := s_plus) (s₀ := 0)
        ⟨by linarith, le_of_lt hsp_pos⟩
        (fun u hu => S.Q_sub_Ω₃ (hode_at_V8 (hsp_in_T.2.2 u hu).1).1)
        (fun u hu => (hode_at_V8 (hsp_in_T.2.2 u hu).1).2.1)
        (fun u hu => (hode_at_V8 (hsp_in_T.2.2 u hu).1).2.2)
        (by rw [hv_g_0]; exact hgeo₀.unit_speed 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.null_vel 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.orth_T 0 h0_Icc4)
    have hsp_le_CH0 : s_plus ≤ C_H0 := by
      have hbd := hH0_len_bd (le_of_lt hsp_pos) γ_g v_g
        (fun s hs => (hode_at_V8 (hsp_in_T.2.2 s ⟨by linarith [hs.1], hs.2⟩).1).2.1)
        (fun s hs => (hode_at_V8 (hsp_in_T.2.2 s ⟨by linarith [hs.1], hs.2⟩).1).2.2)
        (fun s hs => hconstr_Icc s ⟨by linarith [hs.1], hs.2⟩)
        (fun s hs => by
          have hfr := (hsp_in_T.2.2 s ⟨by linarith [hs.1], hs.2⟩).2
          rw [frontier, hH_closed.closure_eq] at hfr
          exact hfam.H_sub_H0 hfr.1)
      linarith
    obtain ⟨r_sp, hr_sp_pos, hball_sp⟩ :=
      Metric.isOpen_iff.mp (hV8_open.preimage hz_g_cd.continuous) s_plus hz_sp_V8
    let ε_sp : ℝ := min (r_sp / 2) (1 / 2)
    have hε_sp_pos : 0 < ε_sp := lt_min (half_pos hr_sp_pos) (by norm_num)
    have hzg_V8_ext : ∀ s ∈ Set.Icc (-η₁) (s_plus + ε_sp), z_g s ∈ V8 := by
      intro s hs
      rcases le_or_gt s s_plus with hle | hgt
      · exact (hsp_in_T.2.2 s ⟨hs.1, hle⟩).1
      · apply hball_sp
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        have : ε_sp ≤ r_sp / 2 := min_le_left _ _
        linarith [hs.2]
    have hconstr_ext : ∀ s ∈ Set.Icc (-η₁) (s_plus + ε_sp),
        euclidSq4 (v_g s) = 1 ∧
        quadForm4 (S.g (γ_g s)) (v_g s) = 0 ∧
        bilinForm4 (S.g (γ_g s)) (stationaryVec4 (γ_g s)) (v_g s) = 0 :=
      euclidGeod_preserves_constraints4 S
        (a := -η₁) (b := s_plus + ε_sp) (s₀ := 0)
        ⟨by linarith, by linarith⟩
        (fun u hu => S.Q_sub_Ω₃ (hode_at_V8 (hzg_V8_ext u hu)).1)
        (fun u hu => (hode_at_V8 (hzg_V8_ext u hu)).2.1)
        (fun u hu => (hode_at_V8 (hzg_V8_ext u hu)).2.2)
        (by rw [hv_g_0]; exact hgeo₀.unit_speed 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.null_vel 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.orth_T 0 h0_Icc4)
    have hq_sp_H0 : spatialProj4 (γ_g s_plus) ∈ collarH0 S P := by
      have hfr := hsp_fr; rw [frontier, hH_closed.closure_eq] at hfr
      exact hfam.H_sub_H0 hfr.1
    have hq_sp_Ω : spatialProj4 (γ_g s_plus) ∈ S.Ω₃ := S.Q_sub_Ω₃ hq_sp_H0.1.1
    have hkn_eq : killingNorm4 stationaryVec4 S.g (γ_g s_plus) =
        killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (spatialProj4 (γ_g s_plus))) := by
      conv_lhs => rw [← spacetimePoint4_eta (γ_g s_plus)]
      exact S.killingNorm_stationary_spacetimePoint4_eq hq_sp_Ω (γ_g s_plus 0)
    have hkn_nonneg : 0 ≤ killingNorm4 stationaryVec4 S.g (γ_g s_plus) := by
      rw [hkn_eq]; exact hq_sp_H0.1.2
    rcases eq_or_lt_of_le hkn_nonneg with hkn_zero | hkn_pos
    · -- Case A: `g(T, T)(γ_g s_+) = 0` — continue directly via Lemma 5.1 (`ergosurface_boundary_null_geodesic_reflection4`)
      obtain ⟨δ_ext, hδ_ext_Ioo, hfr_ext⟩ :=
        ergosurface_boundary_null_geodesic_reflection4 hfam
          (a := -η₁) (s₀ := s_plus) (ε := ε_sp)
          (by linarith) hε_sp_pos
          (fun s hs => (hbefore_sp s ⟨le_of_lt hs.1, hs.2⟩).2)
          hsp_fr
          (fun s hs => (hode_at_V8 (hzg_V8_ext s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).1)
          (fun s hs => (hode_at_V8 (hzg_V8_ext s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).2.1)
          (fun s hs => (hode_at_V8 (hzg_V8_ext s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).2.2)
          (fun s hs => hconstr_ext s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
          hkn_zero.symm
      let T_new : ℝ := s_plus + δ_ext / 2
      have hT_new_mem : T_new ∈ T_reach := by
        refine ⟨by dsimp [T_new]; linarith [hδ_ext_Ioo.1], ?_, fun s hs => ?_⟩
        · have : ε_sp ≤ 1 / 2 := min_le_right _ _
          dsimp [T_new]; linarith [hsp_le_CH0, hδ_ext_Ioo.2]
        · refine ⟨hzg_V8_ext s ⟨hs.1, by dsimp [T_new] at hs; linarith [hs.2, hδ_ext_Ioo.2]⟩, ?_⟩
          rcases eq_or_lt_of_le hs.1 with rfl | hgt
          · exact (hsp_in_T.2.2 (-η₁) ⟨le_rfl, by linarith⟩).2
          · exact hfr_ext s ⟨hgt, by dsimp [T_new] at hs; linarith [hs.2, hδ_ext_Ioo.1]⟩
      have hle_sp := le_csSup hT_bdd hT_new_mem
      dsimp [T_new] at hle_sp
      linarith [hδ_ext_Ioo.1]
    · -- Case B: `0 < g(T, T)(γ_g s_+)` — continue via Proposition 4.2 + `ode_unique_on_Icc`
      obtain ⟨ε', γ_ext, v_ext, hε'_pos, hag_lt, _, hγ_tend, _, hext_Q, hext_γ_hd, hext_v_hd,
        _, hcont_erg⟩ :=
        h_cont (show -η₁ < s_plus by linarith) γ_g v_g
          (fun s hs => (hode_at_V8 (hbefore_sp s ⟨le_of_lt hs.1, hs.2⟩).1).2.1)
          (fun s hs => (hode_at_V8 (hbefore_sp s ⟨le_of_lt hs.1, hs.2⟩).1).2.2)
          (fun s hs => hconstr_before s ⟨le_of_lt hs.1, hs.2⟩)
          (fun s hs => (hbefore_sp s ⟨le_of_lt hs.1, hs.2⟩).2)
      -- Identify `γ_ext s_plus = γ_g s_plus` by left-limit uniqueness
      have hγ_g_tend : Filter.Tendsto γ_g (𝓝[<] s_plus) (𝓝 (γ_g s_plus)) :=
        hγ_g_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have : (𝓝[<] s_plus).NeBot := nhdsWithin_Iio_neBot le_rfl
      have hγ_sp_eq : γ_ext s_plus = γ_g s_plus :=
        tendsto_nhds_unique hγ_tend hγ_g_tend
      have hsp_erg_ext : spatialProj4 (γ_ext s_plus) ∈ S.openErgoregion3 := by
        rw [hγ_sp_eq]
        exact ⟨hq_sp_H0.1.1, by rwa [← hkn_eq]⟩
      obtain ⟨δ_ext, hδ_ext_Ioo, hfr_ext⟩ := hcont_erg hsp_erg_ext
      let δ_step : ℝ := min (ε_sp / 2) (δ_ext / 2)
      have hδ_step_pos : 0 < δ_step :=
        lt_min (half_pos hε_sp_pos) (half_pos hδ_ext_Ioo.1)
      let T_new : ℝ := s_plus + δ_step
      have huniq_ext : ∀ s ∈ Set.Icc 0 T_new,
          z_g s = pack44 (γ_ext s) (v_ext s) := by
        refine ode_unique_on_Icc (U := U8) (F := euclidGeodVec8 S.g) hU8_open
          (((contDiffOn_euclidGeodVec8 S).mono hU8_sub_Ω).of_le (by simp))
          (t₀ := 0) ⟨le_rfl, by dsimp [T_new]; linarith⟩
          (fun s hs => hV8_U8 (hzg_V8_ext s ⟨by linarith [hs.1], by
            have : δ_step ≤ ε_sp / 2 := min_le_left _ _
            dsimp [T_new] at hs; linarith [hs.2, hε_sp_pos]⟩))
          (fun s hs => by
            show unpackX44 (pack44 (γ_ext s) (v_ext s)) ∈ stationaryCylinder4 S.Q
            rw [unpackX44_pack44]
            refine hext_Q s ⟨by linarith [hs.1], ?_⟩
            have : δ_step ≤ δ_ext / 2 := min_le_right _ _
            dsimp [T_new] at hs; linarith [hs.2, hδ_ext_Ioo.1, hδ_ext_Ioo.2])
          (fun s hs k => by
            have hzs := hzg_V8_ext s ⟨by linarith [hs.1], by
              have : δ_step ≤ ε_sp / 2 := min_le_left _ _
              dsimp [T_new] at hs; linarith [hs.2, hε_sp_pos]⟩
            have hk := hΦ8_ode s z₀ k
            rwa [hF8_eq (z_g s) hzs] at hk)
          (fun s hs => by
            have hs_Ioo : s ∈ Set.Ioo (-η₁) (s_plus + ε') := by
              refine ⟨by linarith [hs.1], ?_⟩
              have : δ_step ≤ δ_ext / 2 := min_le_right _ _
              dsimp [T_new] at hs; linarith [hs.2, hδ_ext_Ioo.1, hδ_ext_Ioo.2]
            have hpair := hasDerivAt_pack44_iff.mpr ⟨hext_γ_hd s hs_Ioo, hext_v_hd s hs_Ioo⟩
            intro k
            simpa only [euclidGeodVec8, unpackX44_pack44, unpackV44_pack44] using hpair k)
          (by
            have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-η₁) s_plus := ⟨by linarith, hsp_pos⟩
            rw [(hag_lt 0 h0_Ioo).1, (hag_lt 0 h0_Ioo).2, hγ_g_0, hv_g_0, ← hγ₀_0]
            exact hz_g_0)
      have hT_new_mem : T_new ∈ T_reach := by
        refine ⟨by dsimp [T_new]; linarith, ?_, fun s hs => ?_⟩
        · have : δ_step ≤ ε_sp / 2 := min_le_left _ _
          have : ε_sp ≤ 1 / 2 := min_le_right _ _
          dsimp [T_new]; linarith [hsp_le_CH0, hε_sp_pos]
        · refine ⟨hzg_V8_ext s ⟨hs.1, by
            have : δ_step ≤ ε_sp / 2 := min_le_left _ _
            dsimp [T_new] at hs; linarith [hs.2, hε_sp_pos]⟩, ?_⟩
          rcases le_or_gt s s_plus with hle | hgt
          · exact (hsp_in_T.2.2 s ⟨hs.1, hle⟩).2
          · have hs_Icc0 : s ∈ Set.Icc 0 T_new := ⟨by linarith, hs.2⟩
            have hγ_eq : γ_g s = γ_ext s := by
              dsimp [γ_g]; rw [huniq_ext s hs_Icc0, unpackX44_pack44]
            rw [hγ_eq]
            refine hfr_ext s ⟨by linarith, ?_⟩
            have : δ_step ≤ δ_ext / 2 := min_le_right _ _
            dsimp [T_new] at hs; linarith [hs.2, hδ_ext_Ioo.1]
      have hle_sp := le_csSup hT_bdd hT_new_mem
      dsimp [T_new] at hle_sp
      linarith [hδ_step_pos]
  refine ⟨hdisj, ?_⟩
  ext q
  simp only [extDomain3, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro (hCp | ⟨_, hq_erg⟩)
    · exact Or.inl hCp
    · exact Or.inr hq_erg
  · rintro (hCp | hq_erg)
    · exact Or.inl hCp
    · by_cases hCm : q ∈ P.C_minus
      · exact Or.inl (P.closure_C_minus_sub ⟨subset_closure hCm, hq_erg.1⟩)
      · refine Or.inr ⟨⟨⟨⟨hq_erg.1, le_of_lt hq_erg.2⟩, hCm⟩, fun hH => ?_⟩, hq_erg⟩
        have hmem : q ∈ H ∩ S.openErgoregion3 := ⟨hH, hq_erg⟩
        rw [hdisj] at hmem
        exact hmem

/-! ### 3. `2π`-periodic gluing across `E₀` and local timelike Killing coverage (Radu §5.2) -/

private lemma isConnected_unitSphere3 : IsConnected unitSphere3 := by
  let e₀ : Vec3 := ![1, 0, 0]
  have he₀ : e₀ ∈ unitSphere3 := by
    show euclidNormSq3 e₀ = 1
    unfold euclidNormSq3
    simp [e₀, Fin.sum_univ_three]
  refine ⟨⟨e₀, he₀⟩, ?_⟩
  suffices hsub : unitSphere3 ⊆ connectedComponentIn unitSphere3 e₀ by
    have heq : connectedComponentIn unitSphere3 e₀ = unitSphere3 :=
      Set.Subset.antisymm (connectedComponentIn_subset unitSphere3 e₀) hsub
    rw [← heq]
    exact isPreconnected_connectedComponentIn
  intro u hu
  have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by
    have h1 : euclidNormSq3 u = 1 := hu
    unfold euclidNormSq3 at h1
    simpa [Fin.sum_univ_three, add_assoc] using h1
  by_cases hanti : u = ![-1, 0, 0]
  · subst hanti
    let γ : ℝ → Vec3 := fun t => ![Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0]
    have hγ_cont : Continuous γ := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
      · exact continuous_const
    have hγ_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ unitSphere3 := by
      intro t _
      show euclidNormSq3 (γ t) = 1
      unfold euclidNormSq3
      have h0 : γ t 0 = Real.cos (Real.pi * t) := rfl
      have h1 : γ t 1 = Real.sin (Real.pi * t) := rfl
      have h2 : γ t 2 = 0 := rfl
      simp only [Fin.sum_univ_three, h0, h1, h2]
      linarith [Real.cos_sq_add_sin_sq (Real.pi * t)]
    have himg_pre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_cont.continuousOn
    have h0_mem : e₀ ∈ γ '' Set.Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i; fin_cases i <;> simp [γ, e₀]⟩
    have h1_mem : (![-1, 0, 0] : Vec3) ∈ γ '' Set.Icc (0 : ℝ) 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by ext i; fin_cases i <;> simp [γ]⟩
    exact himg_pre.subset_connectedComponentIn h0_mem
      (by rintro _ ⟨t, ht, rfl⟩; exact hγ_in t ht) h1_mem
  · let seg : ℝ → Vec3 := fun t => (1 - t) • e₀ + t • u
    have hseg_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < euclidNormSq3 (seg t) := by
      intro t _
      by_contra hle
      push Not at hle
      have h0 : euclidNormSq3 (seg t) = 0 :=
        le_antisymm hle (by unfold euclidNormSq3; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hvec0 : seg t = 0 := by
        refine (euclidNorm3_eq_zero_iff (seg t)).mp ?_
        rw [euclidNorm3_eq_sqrt]
        have h0' : euclidSqFin 3 (seg t) = 0 := by
          unfold euclidSqFin; exact h0
        rw [h0', Real.sqrt_zero]
      have h_c0 : (1 - t) + t * u 0 = 0 := by
        have h := congr_fun hvec0 0
        change (1 - t) * (1 : ℝ) + t * u 0 = 0 at h
        linarith
      have h_c1 : t * u 1 = 0 := by
        have h := congr_fun hvec0 1
        change (1 - t) * (0 : ℝ) + t * u 1 = 0 at h
        linarith
      have h_c2 : t * u 2 = 0 := by
        have h := congr_fun hvec0 2
        change (1 - t) * (0 : ℝ) + t * u 2 = 0 at h
        linarith
      have ht_ne0 : t ≠ 0 := by
        intro ht0; subst ht0; norm_num at h_c0
      have hu1 : u 1 = 0 := (mul_eq_zero.mp h_c1).resolve_left ht_ne0
      have hu2 : u 2 = 0 := (mul_eq_zero.mp h_c2).resolve_left ht_ne0
      have hu0_sq : (u 0) ^ 2 = 1 := by rw [hu1, hu2] at hu_sq; linarith
      have hu0_m1 : u 0 = -1 := by
        rcases sq_eq_one_iff.mp hu0_sq with h1 | hm1
        · rw [h1] at h_c0; linarith
        · exact hm1
      apply hanti; ext i; fin_cases i <;> simp [hu0_m1, hu1, hu2]
    let γ : ℝ → Vec3 := fun t => (1 / Real.sqrt (euclidNormSq3 (seg t))) • seg t
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_pi.mpr fun i => ?_
      dsimp [γ]
      refine ContinuousOn.mul ?_ ((continuous_apply i).comp hseg_cont).continuousOn
      exact continuousOn_const.div
        (Real.continuous_sqrt.comp (continuous_euclidNormSq3.comp hseg_cont)).continuousOn
        fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hseg_pos t ht))
    have hγ_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ unitSphere3 := by
      intro t ht
      show euclidNormSq3 (γ t) = 1
      have hpos := hseg_pos t ht
      unfold euclidNormSq3
      dsimp [γ]
      have hpull : (∑ i : Fin 3, (1 / Real.sqrt (euclidNormSq3 (seg t)) * seg t i) ^ 2) =
          (1 / Real.sqrt (euclidNormSq3 (seg t))) ^ 2 * euclidNormSq3 (seg t) := by
        unfold euclidNormSq3
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos),
          one_div_mul_cancel (ne_of_gt hpos)]
    have himg_pre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_cont
    have h0_mem : e₀ ∈ γ '' Set.Icc (0 : ℝ) 1 := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hs0 : seg 0 = e₀ := by ext i; simp [seg]
      dsimp [γ]; rw [hs0, show euclidNormSq3 e₀ = 1 from he₀, Real.sqrt_one, div_one, one_smul]
    have h1_mem : u ∈ γ '' Set.Icc (0 : ℝ) 1 := by
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      have hs1 : seg 1 = u := by ext i; simp [seg]
      dsimp [γ]; rw [hs1, show euclidNormSq3 u = 1 from hu, Real.sqrt_one, div_one, one_smul]
    exact himg_pre.subset_connectedComponentIn h0_mem
      (by rintro _ ⟨t, ht, rfl⟩; exact hγ_in t ht) h1_mem

private lemma exists_connected_horizon_shell3
    (S : RotatingDegenerateVacuumExterior4)
    {W_amb : Set Vec3} (hW_open : IsOpen W_amb) (hH_sub : S.horizonSection3 ⊆ W_amb) :
    ∃ (W_shell : Set Vec3) (q_sh : Vec3),
      IsOpen W_shell ∧
      S.horizonSection3 ⊆ W_shell ∧
      closure W_shell ⊆ W_amb ∧
      IsCompact (closure W_shell) ∧
      q_sh ∈ W_shell ∩ S.Q ∧
      IsConnected (W_shell ∩ S.Q) := by
  let ε₀ : ℝ := (1 - S.r_in) / 2
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith [S.r_in_lt_one]
  have hε₀_lt : ε₀ < 1 / 2 := by dsimp [ε₀]; linarith [S.r_in_pos]
  let Shell0 : Set Vec3 :=
    {u : Vec3 | (1 - ε₀) ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ (1 + ε₀) ^ 2}
  have hShell0_cpt : IsCompact Shell0 := isCompact_closedShell3 (1 - ε₀) (1 + ε₀)
  have hShell0_sub : Shell0 ⊆ exteriorBall3 S.r_in := by
    intro u hu
    show S.r_in ^ 2 < euclidNormSq3 u
    have hlt : S.r_in < 1 - ε₀ := by dsimp [ε₀]; linarith [S.r_in_lt_one]
    have hrin_pos : 0 < S.r_in := S.r_in_pos
    exact lt_of_lt_of_le (by nlinarith) hu.1
  let K_out : Set Vec3 := Shell0 ∩ (S.Ψ₃ ⁻¹' W_ambᶜ)
  have hK_out_cpt : IsCompact K_out := by
    have hcl : IsClosed (Shell0 ∩ (S.Ψ₃ ⁻¹' W_ambᶜ)) :=
      (S.continuousOn_Ψ₃.mono hShell0_sub).preimage_isClosed_of_isClosed
        hShell0_cpt.isClosed hW_open.isClosed_compl
    exact hShell0_cpt.of_isClosed_subset hcl inter_subset_left
  -- Find `ε₁ ∈ (0, ε₀)` so `S.Ψ₃ '' ShellCl ε₁ ⊆ W_amb`
  have hex_ε₁ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
      ∀ u : Vec3, (1 - ε₁) ^ 2 ≤ euclidNormSq3 u → euclidNormSq3 u ≤ (1 + ε₁) ^ 2 →
        S.Ψ₃ u ∈ W_amb := by
    by_cases hK_emp : K_out = ∅
    · refine ⟨ε₀ / 2, half_pos hε₀_pos, half_le_self (le_of_lt hε₀_pos), fun u h1 h2 => ?_⟩
      by_contra hnot
      have hu_sh0 : u ∈ Shell0 :=
        ⟨le_trans (by nlinarith) h1, le_trans h2 (by nlinarith)⟩
      have hmem : u ∈ K_out := ⟨hu_sh0, hnot⟩
      rw [hK_emp] at hmem; exact hmem
    · obtain ⟨u_min, hu_min, hmin_on⟩ :=
        hK_out_cpt.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hK_emp)
          ((continuous_abs.comp (continuous_euclidNormSq3.sub continuous_const)).continuousOn)
      have hm_pos : 0 < |euclidNormSq3 u_min - 1| := by
        refine abs_pos.mpr fun h0 => ?_
        have h1 : euclidNormSq3 u_min = 1 := sub_eq_zero.mp h0
        have hH : S.Ψ₃ u_min ∈ S.horizonSection3 := ⟨u_min, h1, rfl⟩
        exact hu_min.2 (hH_sub hH)
      let ε₁ : ℝ := min (ε₀ / 2) (|euclidNormSq3 u_min - 1| / 4)
      have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε₀_pos) (by linarith)
      have hε₁_le : ε₁ ≤ ε₀ := le_trans (min_le_left _ _) (half_le_self (le_of_lt hε₀_pos))
      refine ⟨ε₁, hε₁_pos, hε₁_le, fun u h1 h2 => ?_⟩
      by_contra hnot
      have hu_sh0 : u ∈ Shell0 :=
        ⟨le_trans (by nlinarith) h1, le_trans h2 (by nlinarith)⟩
      have hle_min : |euclidNormSq3 u_min - 1| ≤ |euclidNormSq3 u - 1| :=
        hmin_on ⟨hu_sh0, hnot⟩
      have hε₁_lt1 : ε₁ < 1 := lt_of_le_of_lt hε₁_le (by linarith)
      have habs_u : |euclidNormSq3 u - 1| ≤ 3 * ε₁ :=
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have : ε₁ ≤ |euclidNormSq3 u_min - 1| / 4 := min_le_right _ _
      linarith
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hShell1_in_W⟩ := hex_ε₁
  have hε₁_lt_half : ε₁ < 1 / 2 := lt_of_le_of_lt hε₁_le hε₀_lt
  let Shell1 : Set Vec3 :=
    {u : Vec3 | (1 - ε₁) ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ (1 + ε₁) ^ 2}
  have hShell1_sub : Shell1 ⊆ exteriorBall3 S.r_in := fun u hu =>
    hShell0_sub ⟨le_trans (by nlinarith) hu.1, le_trans hu.2 (by nlinarith)⟩
  let K_sh : Set Vec3 := S.Ψ₃ '' Shell1
  have hK_sh_cpt : IsCompact K_sh :=
    (isCompact_closedShell3 (1 - ε₁) (1 + ε₁)).image_of_continuousOn
      (S.continuousOn_Ψ₃.mono hShell1_sub)
  have hK_sh_W : K_sh ⊆ W_amb := by
    rintro _ ⟨u, ⟨h1, h2⟩, rfl⟩
    exact hShell1_in_W u h1 h2
  let W_shell : Set Vec3 :=
    {q ∈ S.Ω₃ |
      (1 - ε₁) ^ 2 < euclidNormSq3 (S.Ψ₃_inv q) ∧
      euclidNormSq3 (S.Ψ₃_inv q) < (1 + ε₁) ^ 2}
  have hW_shell_open : IsOpen W_shell :=
    S.continuousOn_Ψ₃_inv.isOpen_inter_preimage S.isOpen_Ω₃
      (isOpen_Ioo.preimage continuous_euclidNormSq3)
  have hH_in_Wsh : S.horizonSection3 ⊆ W_shell := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_rin := S.unitSphere3_sub_exteriorBall3_r_in hw
    have hw1 : euclidNormSq3 w = 1 := hw
    refine ⟨S.Ψ₃_maps_ambient hw_rin, ?_⟩
    rw [S.Ψ₃_left_inv w hw_rin, hw1]
    exact ⟨by nlinarith [hε₁_pos, hε₁_lt_half], by nlinarith [hε₁_pos]⟩
  have hWsh_sub_K : W_shell ⊆ K_sh := by
    intro q ⟨hq_Ω, h1, h2⟩
    exact ⟨S.Ψ₃_inv q, ⟨le_of_lt h1, le_of_lt h2⟩, S.Ψ₃_right_inv q hq_Ω⟩
  have hcl_sub_K : closure W_shell ⊆ K_sh := closure_minimal hWsh_sub_K hK_sh_cpt.isClosed
  -- Express `W_shell ∩ S.Q` as image of connected `unitSphere3 ×ˢ Ioo 1 (1 + ε₁)`
  let paramMap : Vec3 × ℝ → Vec3 := fun p => S.Ψ₃ (p.2 • p.1)
  let ParamDom : Set (Vec3 × ℝ) := unitSphere3 ×ˢ Set.Ioo (1 : ℝ) (1 + ε₁)
  have hsmul_normSq : ∀ (r : ℝ) (w : Vec3), euclidNormSq3 (r • w) = r ^ 2 * euclidNormSq3 w := by
    intro r w
    unfold euclidNormSq3
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring
  have hWsh_Q_eq : W_shell ∩ S.Q = paramMap '' ParamDom := by
    ext q
    constructor
    · rintro ⟨⟨hq_Ω, _, hlt_up⟩, hq_Q⟩
      have hgt1 : (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv q) := ((S.mem_Q_iff q).mp hq_Q).2
      let u : Vec3 := S.Ψ₃_inv q
      let r : ℝ := Real.sqrt (euclidNormSq3 u)
      have hu_pos : 0 < euclidNormSq3 u := by linarith
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
      have hr_gt1 : 1 < r := by
        dsimp [r]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hr_lt : r < 1 + ε₁ := by
        dsimp [r]
        have hpos_up : 0 ≤ 1 + ε₁ := by linarith
        calc Real.sqrt (euclidNormSq3 u)
            < Real.sqrt ((1 + ε₁) ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hu_pos) hlt_up
          _ = 1 + ε₁ := Real.sqrt_sq hpos_up
      let w : Vec3 := r⁻¹ • u
      have hw_sph : w ∈ unitSphere3 := by
        show euclidNormSq3 w = 1
        rw [hsmul_normSq, inv_pow, Real.sq_sqrt (le_of_lt hu_pos),
            inv_mul_cancel₀ (ne_of_gt hu_pos)]
      refine ⟨(w, r), ⟨hw_sph, hr_gt1, hr_lt⟩, ?_⟩
      dsimp [paramMap, w]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
      exact S.Ψ₃_right_inv q hq_Ω
    · rintro ⟨⟨w, r⟩, ⟨hw_sph, hr1, hr2⟩, rfl⟩
      have hw1 : euclidNormSq3 w = 1 := hw_sph
      have hrw_sq : euclidNormSq3 (r • w) = r ^ 2 := by rw [hsmul_normSq, hw1, mul_one]
      have hrw_rin : r • w ∈ exteriorBall3 S.r_in := by
        show S.r_in ^ 2 < euclidNormSq3 (r • w)
        rw [hrw_sq]
        nlinarith [S.r_in_pos, S.r_in_lt_one]
      have hΩ : S.Ψ₃ (r • w) ∈ S.Ω₃ := S.Ψ₃_maps_ambient hrw_rin
      have hleft : S.Ψ₃_inv (S.Ψ₃ (r • w)) = r • w := S.Ψ₃_left_inv (r • w) hrw_rin
      refine ⟨⟨hΩ, ?_, ?_⟩, (S.mem_Q_iff _).mpr ⟨hΩ, ?_⟩⟩
      · rw [hleft, hrw_sq]; nlinarith
      · rw [hleft, hrw_sq]; nlinarith
      · show (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv (S.Ψ₃ (r • w)))
        rw [hleft, hrw_sq]; nlinarith
  have hparam_cont : ContinuousOn paramMap ParamDom := by
    have hsmul_c : Continuous (fun p : Vec3 × ℝ => p.2 • p.1) :=
      continuous_snd.smul continuous_fst
    refine S.continuousOn_Ψ₃.comp hsmul_c.continuousOn ?_
    rintro ⟨w, r⟩ ⟨hw_sph, hr1, _⟩
    show S.r_in ^ 2 < euclidNormSq3 (r • w)
    have hw1 : euclidNormSq3 w = 1 := hw_sph
    rw [hsmul_normSq, hw1, mul_one]
    nlinarith [S.r_in_pos, S.r_in_lt_one]
  have hDom_conn : IsConnected ParamDom :=
    isConnected_unitSphere3.prod (isConnected_Ioo (by linarith : (1 : ℝ) < 1 + ε₁))
  have hWsh_Q_conn : IsConnected (W_shell ∩ S.Q) := by
    rw [hWsh_Q_eq]
    exact hDom_conn.image paramMap hparam_cont
  obtain ⟨q_sh, hq_sh⟩ := hWsh_Q_conn.nonempty
  exact ⟨W_shell, q_sh, hW_shell_open, hH_in_Wsh, hcl_sub_K.trans hK_sh_W,
    hK_sh_cpt.of_isClosed_subset isClosed_closure hcl_sub_K, hq_sh, hWsh_Q_conn⟩

private lemma mem_closure_openErgoregion3_of_ergosurface3
    (S : RotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.ergosurface3) :
    q ∈ closure S.openErgoregion3 := by
  let p : Vec4 := spacetimePoint4 0 q
  have hp_erg : p ∈ S.ergosurface :=
    ⟨(mem_stationaryCylinder4_spacetimePoint4 S.Q 0 q).mpr hq.1, hq.2⟩
  let f₀ : Vec3 → ℝ := fun y => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 y)
  obtain ⟨i₀, hi₀⟩ := S.ergosurface_exists_spatial_pderiv_ne_zero hp_erg
  let g_v : Vec3 := fun i => pderiv4 i.succ (killingNorm4 stationaryVec4 S.g) p
  have hgv_sq_pos : 0 < euclidSqFin 3 g_v := by
    refine lt_of_le_of_ne (euclidSqFin_nonneg 3 g_v) (Ne.symm fun h0 => hi₀ ?_)
    have hle : (g_v i₀) ^ 2 ≤ 0 := by
      rw [← h0]
      exact Finset.single_le_sum (f := fun j : Fin 3 => (g_v j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hray_hd : HasDerivAt (fun τ : ℝ => f₀ (q + τ • g_v)) (euclidSqFin 3 g_v) 0 := by
    let γ_ray : ℝ → Vec4 := fun τ => spacetimePoint4 0 (q + τ • g_v)
    have hpt_coord : ∀ μ : Fin 4,
        HasDerivAt (fun τ : ℝ => γ_ray τ μ) (spacetimePoint4 0 g_v μ) 0 := by
      intro μ
      cases μ using Fin.cases with
      | zero => simpa [γ_ray, spacetimePoint4] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      | succ i =>
        simpa [γ_ray, spacetimePoint4, Pi.add_apply, Pi.smul_apply] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (g_v i)).const_add (q i)
    have hkn_cd : ContDiffOn ℝ (⊤ : ℕ∞) (killingNorm4 stationaryVec4 S.g)
        (stationaryCylinder4 S.Ω₃) := by
      have heq : killingNorm4 stationaryVec4 S.g = fun x => S.g x 0 0 := by
        ext x; simp [killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
      rw [heq]; exact S.vacuum.smooth 0 0
    have hp_Ω : p ∈ stationaryCylinder4 S.Ω₃ :=
      S.Q_sub_Ω₃ ((mem_stationaryCylinder4_spacetimePoint4 S.Q 0 q).mpr hq.1)
    have hkn_d : DifferentiableAt ℝ (killingNorm4 stationaryVec4 S.g) p :=
      ((hkn_cd.contDiffAt ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hp_Ω)).of_le
        (by simp)).differentiableAt one_ne_zero
    have h0_pt : γ_ray 0 = p := by ext μ; simp [γ_ray, p, spacetimePoint4]
    have hkn_d0 : DifferentiableAt ℝ (killingNorm4 stationaryVec4 S.g) (γ_ray 0) := by
      rwa [h0_pt]
    refine (hasDerivAt_comp_vec4_curve hkn_d0 hpt_coord).congr_deriv ?_
    rw [h0_pt, Fin.sum_univ_succ]
    unfold euclidSqFin
    simp only [spacetimePoint4, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, g_v, sq]
  have hsl := hray_hd.tendsto_slope_zero_right
  have hsl_pos : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      0 < τ⁻¹ • (f₀ (q + (0 + τ) • g_v) - f₀ (q + (0 : ℝ) • g_v)) :=
    hsl.eventually (isOpen_Ioi.mem_nhds hgv_sq_pos)
  have hcont_ray : Continuous (fun τ : ℝ => q + τ • g_v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h_in_Q : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), q + τ • g_v ∈ S.Q :=
    (hcont_ray.continuousAt (x := 0)).preimage_mem_nhds
      (by have : q + (0 : ℝ) • g_v = q := by ext i; simp
          rw [this]; exact S.isOpen_Q.mem_nhds hq.1)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h_in_B : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), q + τ • g_v ∈ Metric.ball q ε :=
    (hcont_ray.continuousAt (x := 0)).preimage_mem_nhds
      (by have : q + (0 : ℝ) • g_v = q := by ext i; simp
          rw [this]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      q + τ • g_v ∈ S.openErgoregion3 ∧ dist q (q + τ • g_v) < ε := by
    filter_upwards [nhdsWithin_le_nhds h_in_Q, nhdsWithin_le_nhds h_in_B,
      hsl_pos, self_mem_nhdsWithin] with τ hQ hB hsl_τ hτ_pos
    refine ⟨⟨hQ, ?_⟩, by rw [dist_comm]; exact Metric.mem_ball.mp hB⟩
    have h0 : q + (0 : ℝ) • g_v = q := by ext i; simp
    have hf0_q : f₀ q = 0 := hq.2
    rw [zero_add, h0, hf0_q, sub_zero, smul_eq_mul] at hsl_τ
    have hmul := mul_lt_mul_of_pos_left hsl_τ hτ_pos
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hτ_pos), one_mul] at hmul
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨τ, h1, h2⟩ := hev.exists
  exact ⟨q + τ • g_v, h1, h2⟩

private lemma exists_local_openErgoregion_connected_nbhd3
    (S : RotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.closedErgoregion3) :
    ∃ (V_q : Set Vec3) (y_q : Vec3),
      IsOpen V_q ∧ q ∈ V_q ∧ V_q ⊆ S.Q ∧
      y_q ∈ V_q ∩ S.openErgoregion3 ∧
      IsPreconnected (V_q ∩ S.openErgoregion3) := by
  rcases eq_or_lt_of_le hq.2 with h0 | hpos
  · have hp_erg : spacetimePoint4 0 q ∈ S.ergosurface :=
      ⟨(mem_stationaryCylinder4_spacetimePoint4 S.Q 0 q).mpr hq.1, h0.symm⟩
    obtain ⟨δ_x, δ_ϕ, V_q, Ψ_chart, Ξ_chart, hδ_x_pos, hδ_ϕ_pos, hVq_open, hVq_sub, hq_Vq,
      hΨ_cd, _, hmaps_Ψ, hmaps_Ξ, hleft, hright, _, _, hΞ0_eq, _, _, _, _, _, _⟩ :=
      exists_ergosurface_flat_fiber_chart4 S S.isOpen_Q Subset.rfl hp_erg
        (by simpa [spatialProj4_spacetimePoint4] using hq.1)
    have hq_Vq' : q ∈ V_q := by simpa [spatialProj4_spacetimePoint4] using hq_Vq
    let HalfBox : Set Vec4 := {z ∈ flatChartBox4 δ_x δ_ϕ | 0 < z 0}
    have hHalf_conv : Convex ℝ HalfBox := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      have h_at : ∀ μ : Fin 4, (a • z₁ + b • z₂) μ = a * z₁ μ + b * z₂ μ :=
        fun _ => rfl
      have habs_comb : ∀ {u₁ u₂ R : ℝ}, |u₁| < R → |u₂| < R →
          |a * u₁ + b * u₂| < R := by
        intro u₁ u₂ R h1 h2
        rw [abs_lt] at h1 h2 ⊢
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_add] at hab; subst hab; simpa using h2
        · have hb_le1 : b * (-R) ≤ b * u₂ := mul_le_mul_of_nonneg_left (le_of_lt h2.1) hb
          have hb_le2 : b * u₂ ≤ b * R := mul_le_mul_of_nonneg_left (le_of_lt h2.2) hb
          have ha_lt1 : a * (-R) < a * u₁ := mul_lt_mul_of_pos_left h1.1 ha_pos
          have ha_lt2 : a * u₁ < a * R := mul_lt_mul_of_pos_left h1.2 ha_pos
          have hsum_neg : a * (-R) + b * (-R) = -R := by linear_combination -R * hab
          have hsum_pos : a * R + b * R = R := by linear_combination R * hab
          exact ⟨by linarith, by linarith⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [h_at 0]; exact habs_comb hz₁.1.1 hz₂.1.1
      · rw [h_at 1]; exact habs_comb hz₁.1.2.1 hz₂.1.2.1
      · rw [h_at 3]; exact habs_comb hz₁.1.2.2 hz₂.1.2.2
      · rw [h_at 0]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_add] at hab; subst hab; simpa using hz₂.2
        · nlinarith [hz₁.2, hz₂.2]
    have hHalf_sub : HalfBox ⊆ flatChartBox4 δ_x δ_ϕ := fun _ hz => hz.1
    have himg_eq : V_q ∩ S.openErgoregion3 =
        (fun z => spatialProj4 (Ψ_chart z)) '' HalfBox := by
      ext y
      constructor
      · rintro ⟨hy_Vq, hy_Q, hy_pos⟩
        let py : Vec4 := spacetimePoint4 0 y
        have hpy_Vq : py ∈ stationaryCylinder4 V_q :=
          (mem_stationaryCylinder4_spacetimePoint4 V_q 0 y).mpr hy_Vq
        let z : Vec4 := Ξ_chart py
        have hz_box : z ∈ flatChartBox4 δ_x δ_ϕ := hmaps_Ξ hpy_Vq
        have hz0 : z 0 = killingNorm4 stationaryVec4 S.g py := hΞ0_eq py hpy_Vq
        refine ⟨z, ⟨hz_box, by rw [hz0]; exact hy_pos⟩, ?_⟩
        dsimp [z]; rw [hright py hpy_Vq, spatialProj4_spacetimePoint4]
      · rintro ⟨z, ⟨hz_box, hz0_pos⟩, rfl⟩
        have hpz_Vq : Ψ_chart z ∈ stationaryCylinder4 V_q := hmaps_Ψ hz_box
        have hy_Vq : spatialProj4 (Ψ_chart z) ∈ V_q := hpz_Vq
        have hy_Q : spatialProj4 (Ψ_chart z) ∈ S.Q := hVq_sub hy_Vq
        have hy_Ω : spatialProj4 (Ψ_chart z) ∈ S.Ω₃ := S.Q_sub_Ω₃ hy_Q
        refine ⟨hy_Vq, hy_Q, ?_⟩
        rw [← S.killingNorm_stationary_spacetimePoint4_eq hy_Ω (Ψ_chart z 0),
            spacetimePoint4_eta, ← hΞ0_eq (Ψ_chart z) hpz_Vq, hleft z hz_box]
        exact hz0_pos
    let z_w : Vec4 := ![δ_x / 2, 0, 0, 0]
    have hzw_mem : z_w ∈ HalfBox := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · show |δ_x / 2| < δ_x; rw [abs_of_pos (half_pos hδ_x_pos)]; exact half_lt_self hδ_x_pos
      · show |(0 : ℝ)| < δ_x; simpa using hδ_x_pos
      · show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos
      · show 0 < δ_x / 2; exact half_pos hδ_x_pos
    refine ⟨V_q, spatialProj4 (Ψ_chart z_w), hVq_open, hq_Vq', hVq_sub, ?_, ?_⟩
    · rw [himg_eq]; exact ⟨z_w, hzw_mem, rfl⟩
    · rw [himg_eq]
      exact hHalf_conv.isPreconnected.image _
        (contDiff_spatialProj4.continuous.comp_continuousOn (hΨ_cd.continuousOn.mono hHalf_sub))
  · obtain ⟨r, hr_pos, hball⟩ :=
      Metric.isOpen_iff.mp S.isOpen_openErgoregion3 q ⟨hq.1, hpos⟩
    have heq : Metric.ball q r ∩ S.openErgoregion3 = Metric.ball q r :=
      Set.inter_eq_self_of_subset_left hball
    refine ⟨Metric.ball q r, q, Metric.isOpen_ball, Metric.mem_ball_self hr_pos,
      fun y hy => (hball hy).1, ?_, ?_⟩
    · rw [heq]; exact Metric.mem_ball_self hr_pos
    · rw [heq]; exact (convex_ball q r).isPreconnected

private lemma bilinForm4_symm_comm
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) (x y : Vec4) :
    bilinForm4 M x y = bilinForm4 M y x := by
  unfold bilinForm4
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by rw [hM.apply b a]; ring

/-- Linear-algebraic rank-0 collapse of a `4 × 4` skew-symmetric matrix `F` (`F a c + F c a = 0`)
vanishing on `T₀ = basisVec4 0` and on two mutually `M`-orthogonal strictly spacelike vectors
`v₁, v₂` both `M`-orthogonal to `T₀` (`Radu` eq. `(5.31)`). -/
private lemma skew4_eq_zero_of_null_and_spacelike_pair_ker
    {M F : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzianMatrix4 M)
    (hF_skew : ∀ a c : Fin 4, F a c + F c a = 0)
    {v₁ v₂ : Vec4}
    (hT_null : quadForm4 M (basisVec4 0) = 0)
    (hv₁_pos : 0 < quadForm4 M v₁) (hv₂_pos : 0 < quadForm4 M v₂)
    (hv12 : bilinForm4 M v₁ v₂ = 0)
    (hTv₁ : bilinForm4 M (basisVec4 0) v₁ = 0)
    (hTv₂ : bilinForm4 M (basisVec4 0) v₂ = 0)
    (hF_T : ∀ a : Fin 4, (∑ c : Fin 4, F a c * basisVec4 0 c) = 0)
    (hF_v₁ : ∀ a : Fin 4, (∑ c : Fin 4, F a c * v₁ c) = 0)
    (hF_v₂ : ∀ a : Fin 4, (∑ c : Fin 4, F a c * v₂ c) = 0) :
    ∀ a c : Fin 4, F a c = 0 := by
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hM.det_neg)
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M huM
  let T₀ : Vec4 := basisVec4 0
  let e₄ : Vec4 := M⁻¹.mulVec (basisVec4 0)
  have hTe₄ : bilinForm4 M T₀ e₄ = 1 := by
    unfold bilinForm4
    have hmul : ∀ a : Fin 4, (∑ b : Fin 4, M a b * e₄ b) = basisVec4 0 a := by
      intro a
      have := congr_fun (congr_fun hM_mul_inv a) 0
      simpa [e₄, Matrix.mul_apply, Matrix.mulVec, dotProduct, basisVec4_apply, Matrix.one_apply]
        using this
    have hrw : (∑ a : Fin 4, ∑ b : Fin 4, T₀ a * M a b * e₄ b) =
        ∑ a : Fin 4, T₀ a * (∑ b : Fin 4, M a b * e₄ b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hrw]
    simp [hmul, T₀, basisVec4_apply]
  let colVec : Fin 4 → Vec4 := ![T₀, v₁, v₂, e₄]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ j => colVec j μ
  have hB_ker : ∀ c : Vec4, B.mulVec c = 0 → c = 0 := by
    intro c hc
    have hsum : c 0 • T₀ + c 1 • v₁ + c 2 • v₂ + c 3 • e₄ = 0 := by
      ext μ
      have hμ := congr_fun hc μ
      simpa [B, colVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc, mul_comm] using hμ
    have hbilin_zero : ∀ w : Vec4,
        c 0 * bilinForm4 M w T₀ + c 1 * bilinForm4 M w v₁ +
        c 2 * bilinForm4 M w v₂ + c 3 * bilinForm4 M w e₄ = 0 := by
      intro w
      have h0 : bilinForm4 M w (c 0 • T₀ + c 1 • v₁ + c 2 • v₂ + c 3 • e₄) = 0 := by
        rw [hsum]; unfold bilinForm4; simp
      rw [← h0]; unfold bilinForm4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      symm
      calc (∑ a : Fin 4, ∑ b : Fin 4, w a * M a b *
              (c 0 * T₀ b + c 1 * v₁ b + c 2 * v₂ b + c 3 * e₄ b))
          = ∑ a : Fin 4, (c 0 * (∑ b : Fin 4, w a * M a b * T₀ b) +
              c 1 * (∑ b : Fin 4, w a * M a b * v₁ b) +
              c 2 * (∑ b : Fin 4, w a * M a b * v₂ b) +
              c 3 * (∑ b : Fin 4, w a * M a b * e₄ b)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsymm : ∀ x y : Vec4, bilinForm4 M x y = bilinForm4 M y x :=
      fun x y => bilinForm4_symm_comm hM.symm x y
    have hc3 : c 3 = 0 := by
      have h0 := hbilin_zero T₀
      have hTT : bilinForm4 M T₀ T₀ = 0 := hT_null
      rw [hTT, hTv₁, hTv₂, hTe₄] at h0
      linarith
    have hc1 : c 1 = 0 := by
      have h0 := hbilin_zero v₁
      have hv11 : bilinForm4 M v₁ v₁ = quadForm4 M v₁ := rfl
      rw [hc3, zero_mul, add_zero, hsymm v₁ T₀, hTv₁, hv11, hv12] at h0
      nlinarith
    have hc2 : c 2 = 0 := by
      have h0 := hbilin_zero v₂
      have hv22 : bilinForm4 M v₂ v₂ = quadForm4 M v₂ := rfl
      rw [hc3, hc1, zero_mul, add_zero, hsymm v₂ T₀, hTv₂, hv22] at h0
      nlinarith
    have hc0 : c 0 = 0 := by
      have h0 := congr_fun hsum 0
      simp only [hc1, hc2, hc3, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, T₀, basisVec4_apply, ↓reduceIte, mul_one] at h0
      exact h0
    ext j; fin_cases j <;> assumption
  have huB : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det B).mp
      (Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw => by
        have h0 : B.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
        exact sub_eq_zero.mp (hB_ker (v - w) h0))
  have huBt : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact huB
  have hFB_3 : ∀ i j : Fin 4, (Bᵀ * F * B) i j = 0 := by
    have hFB_col : ∀ a : Fin 4, ∀ j : Fin 4, j ≠ 3 → (F * B) a j = 0 := by
      intro a j hj
      fin_cases j
      · dsimp [Matrix.mul_apply, B, colVec, T₀]; exact hF_T a
      · dsimp [Matrix.mul_apply, B, colVec]; exact hF_v₁ a
      · dsimp [Matrix.mul_apply, B, colVec]; exact hF_v₂ a
      · exact False.elim (hj rfl)
    have hskew_BtFB : ∀ i j : Fin 4, (Bᵀ * F * B) i j + (Bᵀ * F * B) j i = 0 := by
      intro i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      calc (∑ c : Fin 4, (∑ a : Fin 4, B a i * F a c) * B c j) +
            (∑ c : Fin 4, (∑ a : Fin 4, B a j * F a c) * B c i)
          = ∑ a : Fin 4, ∑ c : Fin 4, B a i * B c j * (F a c + F c a) := by
            have h1 : (∑ c : Fin 4, (∑ a : Fin 4, B a i * F a c) * B c j) =
                ∑ a : Fin 4, ∑ c : Fin 4, B a i * B c j * F a c := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun c _ => by ring
            have h2 : (∑ c : Fin 4, (∑ a : Fin 4, B a j * F a c) * B c i) =
                ∑ a : Fin 4, ∑ c : Fin 4, B a i * B c j * F c a := by
              simp_rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun c _ => by ring
            rw [h1, h2, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by simp [hF_skew]
    intro i j
    by_cases hj : j ≠ 3
    · have hmul : (Bᵀ * F * B) i j = ∑ a : Fin 4, B a i * (F * B) a j := by
        rw [Matrix.mul_assoc]
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hmul]
      exact Finset.sum_eq_zero fun a _ => by rw [hFB_col a j hj, mul_zero]
    · push Not at hj; subst hj
      by_cases hi : i ≠ 3
      · have h0 : (Bᵀ * F * B) 3 i = 0 := by
          have hmul : (Bᵀ * F * B) 3 i = ∑ a : Fin 4, B a 3 * (F * B) a i := by
            rw [Matrix.mul_assoc]
            simp [Matrix.mul_apply, Matrix.transpose_apply]
          rw [hmul]
          exact Finset.sum_eq_zero fun a _ => by rw [hFB_col a i hi, mul_zero]
        have hs := hskew_BtFB i 3
        linarith
      · push Not at hi; subst hi
        have hs := hskew_BtFB 3 3
        linarith
  have hBtFB_zero : Bᵀ * F * B = 0 := Matrix.ext hFB_3
  have hF_zero : F = 0 := by
    calc F = (Bᵀ⁻¹ * Bᵀ) * F * (B * B⁻¹) := by
          rw [Matrix.nonsing_inv_mul Bᵀ huBt, Matrix.mul_nonsing_inv B huB,
              Matrix.one_mul, Matrix.mul_one]
      _ = Bᵀ⁻¹ * (Bᵀ * F * B) * B⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hBtFB_zero]; simp
  intro a c
  exact congr_fun (congr_fun hF_zero a) c

/-- **Radu eqs. `(5.30)–(5.32)` (`g_p(T, Z) ≠ 0` on the ergosurface `E₀`)**:
if `Z_ext` is a smooth time-independent Killing vector field on a connected open domain
`U_ext = stationaryCylinder4 W_ext ⊆ stationaryCylinder4 S.Q` with `Z_ext · ω^T = 0` on `U_ext`
and `∃ x_pos ∈ U_ext, 0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g x_pos`, then at every
ergosurface point `p ∈ S.ergosurface ∩ U_ext` we have `g_p(T, Z_ext) ≠ 0`. -/
private lemma ergosurface_bilin_T_Z_ne_zero4
    (S : RotatingDegenerateVacuumExterior4)
    {W_ext : Set Vec3} {Z_ext : VecField4}
    (hW_open : IsOpen W_ext) (hW_conn : IsConnected W_ext) (hW_sub_Q : W_ext ⊆ S.Q)
    (hZ_kill : IsKillingField4 Z_ext S.g (stationaryCylinder4 W_ext))
    (hZ_time : ∀ q ∈ W_ext, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q))
    (hZ_ω : ∀ x ∈ stationaryCylinder4 W_ext,
      (∑ u : Fin 4, Z_ext x u * twistOneForm4 S.g stationaryVec4 x u) = 0)
    (hx_pos : ∃ x_pos ∈ stationaryCylinder4 W_ext,
      0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g x_pos)
    {p : Vec4} (hp_erg : p ∈ S.ergosurface) (hp_ext : p ∈ stationaryCylinder4 W_ext) :
    bilinForm4 (S.g p) (stationaryVec4 p) (Z_ext p) ≠ 0 := by
  intro hTZ_zero
  let U_ext : Set Vec4 := stationaryCylinder4 W_ext
  have hU_open : IsOpen U_ext := isOpen_stationaryCylinder4 hW_open
  have hU_conn : IsConnected U_ext := isConnected_stationaryCylinder4 hW_conn
  have hU_sub_Ω : U_ext ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => S.Q_sub_Ω₃ (hW_sub_Q hx)
  have hgU : IsSmoothLorentzianMetric4 S.g U_ext :=
    ⟨hU_open, fun a c => (S.vacuum.smooth a c).mono hU_sub_Ω,
     fun x hx => S.vacuum.lorentzian x (hU_sub_Ω hx)⟩
  have hp_Ω : p ∈ stationaryCylinder4 S.Ω₃ := hU_sub_Ω hp_ext
  let M : Matrix (Fin 4) (Fin 4) ℝ := S.g p
  have hM : IsLorentzianMatrix4 M := S.vacuum.lorentzian p hp_Ω
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hM.det_neg)
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M huM
  -- Time derivative `∂_0 Z_ext = 0` on `U_ext`
  have hp0_Z : ∀ x ∈ U_ext, ∀ ν : Fin 4, pderiv4 0 (fun y => Z_ext y ν) x = 0 := by
    intro x hx ν
    have hev : (fun s : ℝ => Z_ext (x + s • basisVec4 0) ν) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => Z_ext (spacetimePoint4 0 (spatialProj4 x)) ν := by
      filter_upwards with s
      have hsp : x + s • basisVec4 0 = spacetimePoint4 (x 0 + s) (spatialProj4 x) := by
        ext μ; cases μ using Fin.cases with
        | zero => simp [spacetimePoint4, basisVec4_apply]
        | succ i => simp [spacetimePoint4, spatialProj4, basisVec4_apply]
      rw [hsp, hZ_time (spatialProj4 x) hx (x 0 + s)]
    exact pderiv4_eq_of_hasDerivAt
      ((((hZ_kill.smooth ν).contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero)
      ((hasDerivAt_const 0 _).congr_of_eventuallyEq hev)
  -- `Z_ext(g(T, T)) = 0` everywhere on `U_ext`
  let f_TT : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  have hf_TT_eq : f_TT = fun y => S.g y 0 0 := by
    ext y; simp [f_TT, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
  have hZ_fTT : ∀ x ∈ U_ext, dirDeriv4 f_TT x (Z_ext x) = 0 := by
    intro x hx
    have hlie := hZ_kill.killing x hx 0 0
    unfold lieDerivMetric4 at hlie
    have h1 : (∑ ρ : Fin 4, S.g x ρ 0 * pderiv4 0 (fun y => Z_ext y ρ) x) = 0 :=
      Finset.sum_eq_zero fun ρ _ => by rw [hp0_Z x hx ρ, mul_zero]
    have h2 : (∑ ρ : Fin 4, S.g x 0 ρ * pderiv4 0 (fun y => Z_ext y ρ) x) = 0 :=
      Finset.sum_eq_zero fun ρ _ => by rw [hp0_Z x hx ρ, mul_zero]
    rw [h1, h2, add_zero, add_zero, ← hf_TT_eq] at hlie
    exact hlie
  -- Construct `v₁ = M⁻¹ df`, `v₂ = M⁻¹ ω^T` and deduce `Z_ext p = b • T p`
  let df : Vec4 := fun μ => pderiv4 μ f_TT p
  let om : Vec4 := twistOneForm4 S.g stationaryVec4 p
  let v₁ : Vec4 := M⁻¹.mulVec df
  let v₂ : Vec4 := M⁻¹.mulVec om
  have hbilin_inv : ∀ (α w : Vec4), bilinForm4 M (M⁻¹.mulVec α) w = ∑ μ : Fin 4, α μ * w μ := by
    intro α w
    unfold bilinForm4
    have hcol : ∀ b : Fin 4, (∑ a : Fin 4, (M⁻¹.mulVec α) a * M a b) = α b := by
      intro b
      calc (∑ a : Fin 4, (∑ c : Fin 4, M⁻¹ a c * α c) * M a b)
          = ∑ c : Fin 4, α c * (∑ a : Fin 4, M b a * M⁻¹ a c) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by rw [hM.symm.apply a b]; ring
        _ = α b := by
            have hentry : ∀ c : Fin 4, (∑ a : Fin 4, M b a * M⁻¹ a c) = if b = c then 1 else 0 :=
              fun c => by
                have := congr_fun (congr_fun hM_mul_inv b) c
                simpa [Matrix.mul_apply, Matrix.one_apply] using this
            simp [hentry]
    calc (∑ a : Fin 4, ∑ b : Fin 4, (M⁻¹.mulVec α) a * M a b * w b)
        = ∑ b : Fin 4, (∑ a : Fin 4, (M⁻¹.mulVec α) a * M a b) * w b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
      _ = ∑ b : Fin 4, α b * w b := Finset.sum_congr rfl fun b _ => by rw [hcol b]
  have hquad_inv : ∀ α β : Vec4,
      bilinForm4 M (M⁻¹.mulVec α) (M⁻¹.mulVec β) = invBilinForm4 M α β := by
    intro α β
    rw [hbilin_inv]
    unfold invBilinForm4 bilinForm4
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  obtain ⟨horth_df_om, hnorm_eq_om, hpos_om⟩ := S.ergosurface_twist_orth_and_norm_eq hp_erg
  have hv₁_pos : 0 < quadForm4 M v₁ := by
    show 0 < bilinForm4 M v₁ v₁
    rw [hquad_inv]; change 0 < invQuadForm4 M df; linarith
  have hv₂_pos : 0 < quadForm4 M v₂ := by
    show 0 < bilinForm4 M v₂ v₂
    rw [hquad_inv]; exact hpos_om
  have hv12 : bilinForm4 M v₁ v₂ = 0 := by
    rw [hquad_inv]; exact horth_df_om
  have hTv₁ : bilinForm4 M (stationaryVec4 p) v₁ = 0 := by
    rw [bilinForm4_symm_comm hM.symm, hbilin_inv]
    simpa [stationaryVec4, basisVec4_apply, df, f_TT] using
      S.pderiv4_zero_killingNorm_stationary hp_Ω
  have hTv₂ : bilinForm4 M (stationaryVec4 p) v₂ = 0 := by
    rw [bilinForm4_symm_comm hM.symm, hbilin_inv]
    simpa [stationaryVec4, basisVec4_apply, om] using
      twistOneForm4_stationary_zero_comp hM.symm
  have hZv₁ : bilinForm4 M (Z_ext p) v₁ = 0 := by
    rw [bilinForm4_symm_comm hM.symm, hbilin_inv]
    have h0 := hZ_fTT p hp_ext
    unfold dirDeriv4 at h0
    simpa [df, mul_comm] using h0
  have hZv₂ : bilinForm4 M (Z_ext p) v₂ = 0 := by
    rw [bilinForm4_symm_comm hM.symm, hbilin_inv]
    simpa [om, mul_comm] using hZ_ω p hp_ext
  have hT_ne : stationaryVec4 p ≠ 0 := by
    intro h0; have := congr_fun h0 0; norm_num [stationaryVec4, basisVec4] at this
  obtain ⟨b, hb_eq⟩ :=
    null_orth_spacelike_pair_orth_collinear4 hM hT_ne hp_erg.2 hv₁_pos hv₂_pos hv12
      hTv₁ hTv₂ hTZ_zero hZv₁ hZv₂
  -- Define `Y = Z_ext - b • T`, so `Y(p) = 0`, `Y` is Killing on `U_ext`, and `D Y♭(p) = 0`
  let Y : VecField4 := fun x => Z_ext x - b • stationaryVec4 x
  have hbT_kill : IsKillingField4 (fun x => b • stationaryVec4 x) S.g U_ext :=
    { smooth := fun μ => by
        show ContDiffOn ℝ (⊤ : ℕ∞) (fun _ => b * basisVec4 0 μ) U_ext
        exact contDiffOn_const
      killing := fun x hx a c => by
        have hT := S.stationary_killing.killing x (hU_sub_Ω hx) a c
        unfold lieDerivMetric4 at hT ⊢
        dsimp only [stationaryVec4, Pi.smul_apply, smul_eq_mul] at hT ⊢
        simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero] at hT ⊢
        calc (∑ μ : Fin 4, b * basisVec4 0 μ * pderiv4 μ (fun y => S.g y a c) x)
            = b * (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun y => S.g y a c) x) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun μ _ => by ring
          _ = 0 := by rw [hT, mul_zero] }
  have hY_kill : IsKillingField4 Y S.g U_ext := isKillingField4_sub hU_open hZ_kill hbT_kill
  have hYp_zero : Y p = 0 := sub_eq_zero.mpr hb_eq
  have hp0_Y : ∀ ν : Fin 4, pderiv4 0 (fun y => Y y ν) p = 0 := by
    intro ν
    have hZ_d : DifferentiableAt ℝ (fun y => Z_ext y ν) p :=
      (((hZ_kill.smooth ν).contDiffAt (hU_open.mem_nhds hp_ext)).of_le (by simp)).differentiableAt
        one_ne_zero
    change pderiv4 0 (fun y => Z_ext y ν - b * basisVec4 0 ν) p = 0
    rw [pderiv4_sub hZ_d (differentiableAt_const _) 0, hp0_Z p hp_ext ν, pderiv4_const, sub_zero]
  let F : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a c => covDerivCovec4 S.g Y p a c
  have hY_d : ∀ ν : Fin 4, DifferentiableAt ℝ (fun y => Y y ν) p := fun ν =>
    (((hY_kill.smooth ν).contDiffAt (hU_open.mem_nhds hp_ext)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hg_d : ∀ c ν : Fin 4, DifferentiableAt ℝ (fun y => S.g y c ν) p := fun c ν =>
    (((hgU.smooth c ν).contDiffAt (hU_open.mem_nhds hp_ext)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hF_eval : ∀ a c : Fin 4,
      F a c = ∑ ν : Fin 4, M c ν * pderiv4 a (fun y => Y y ν) p := by
    intro a c
    show covDerivCovec4 S.g Y p a c = _
    unfold covDerivCovec4 covectorLower4
    have hchr0 : (∑ σ : Fin 4, christoffel4 S.g p σ a c * (∑ μ : Fin 4, S.g p σ μ * Y p μ)) = 0 := by
      simp [hYp_zero]
    rw [hchr0, sub_zero]
    have hsum_p : pderiv4 a (fun y => ∑ ν : Fin 4, S.g y c ν * Y y ν) p =
        ∑ ν : Fin 4, pderiv4 a (fun y => S.g y c ν * Y y ν) p :=
      pderiv4_sum Finset.univ (fun ν _ => (hg_d c ν).fun_mul (hY_d ν)) a
    rw [hsum_p]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pderiv4_mul (hg_d c ν) (hY_d ν) a, show Y p ν = 0 by rw [hYp_zero]; rfl,
        mul_zero, zero_add]
  have hF_skew : ∀ a c : Fin 4, F a c + F c a = 0 := by
    intro a c
    have hlie := hY_kill.killing p hp_ext a c
    unfold lieDerivMetric4 at hlie
    have hdir0 : (∑ μ : Fin 4, Y p μ * pderiv4 μ (fun y => S.g y a c) p) = 0 := by
      simp [hYp_zero]
    rw [hdir0, zero_add] at hlie
    rw [hF_eval a c, hF_eval c a, ← hlie]
    congr 1
    exact Finset.sum_congr rfl fun ν _ =>
      congrArg (· * pderiv4 a (fun y => Y y ν) p) (hM.symm.apply ν c)
  have hF_T : ∀ a : Fin 4, (∑ c : Fin 4, F a c * basisVec4 0 c) = 0 := by
    intro a
    have h0 : F a 0 = 0 := by
      have hs := hF_skew 0 a
      have h0a : F 0 a = 0 := by
        rw [hF_eval 0 a]
        exact Finset.sum_eq_zero fun ν _ => by rw [hp0_Y ν, mul_zero]
      linarith
    simpa [basisVec4_apply] using h0
  -- Helper: if `α` is smooth on `U_ext` and `∑ ν, α y ν * Y y ν = 0` on `U_ext`, then `F · (M⁻¹ α) = 0`
  have hF_orth_of_vanish : ∀ (α : Vec4 → Vec4),
      (∀ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => α y ν) U_ext) →
      (∀ y ∈ U_ext, (∑ ν : Fin 4, α y ν * Y y ν) = 0) →
      ∀ a : Fin 4, (∑ c : Fin 4, F a c * (M⁻¹.mulVec (α p)) c) = 0 := by
    intro α hα_cd hα_zero a
    have hα_d : ∀ ν : Fin 4, DifferentiableAt ℝ (fun y => α y ν) p := fun ν =>
      (((hα_cd ν).contDiffAt (hU_open.mem_nhds hp_ext)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hev0 : (fun y => ∑ ν : Fin 4, α y ν * Y y ν) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hU_open.mem_nhds hp_ext] with y hy
      exact hα_zero y hy
    have hp0 : pderiv4 a (fun y => ∑ ν : Fin 4, α y ν * Y y ν) p = 0 := by
      rw [pderiv4_eq_of_eventuallyEq hev0 a, pderiv4_const]
    rw [pderiv4_sum Finset.univ (fun ν _ => (hα_d ν).fun_mul (hY_d ν)) a] at hp0
    have hsum_α : (∑ ν : Fin 4, α p ν * pderiv4 a (fun y => Y y ν) p) = 0 := by
      rw [← hp0]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [pderiv4_mul (hα_d ν) (hY_d ν) a, show Y p ν = 0 by rw [hYp_zero]; rfl,
          mul_zero, zero_add]
    have hM_mulVec : ∀ ν : Fin 4, (∑ c : Fin 4, M c ν * (M⁻¹.mulVec (α p)) c) = α p ν := by
      intro ν
      have h := hbilin_inv (α p) (basisVec4 ν)
      unfold bilinForm4 at h
      simpa [basisVec4_apply, mul_comm] using h
    calc (∑ c : Fin 4, F a c * (M⁻¹.mulVec (α p)) c)
        = ∑ ν : Fin 4, (∑ c : Fin 4, M c ν * (M⁻¹.mulVec (α p)) c) *
            pderiv4 a (fun y => Y y ν) p := by
          simp_rw [hF_eval a, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ ν : Fin 4, α p ν * pderiv4 a (fun y => Y y ν) p :=
          Finset.sum_congr rfl fun ν _ => by rw [hM_mulVec ν]
      _ = 0 := hsum_α
  have hF_v₁ : ∀ a : Fin 4, (∑ c : Fin 4, F a c * v₁ c) = 0 := by
    refine hF_orth_of_vanish (fun y ν => pderiv4 ν f_TT y)
      (fun ν => contDiffOn_pderiv4_top ν hU_open (by rw [hf_TT_eq]; exact hgU.smooth 0 0))
      (fun y hy => ?_)
    have h1 := hZ_fTT y hy
    have h2 : pderiv4 0 f_TT y = 0 := S.pderiv4_zero_killingNorm_stationary (hU_sub_Ω hy)
    unfold dirDeriv4 at h1
    dsimp [Y]
    calc (∑ ν : Fin 4, pderiv4 ν f_TT y * (Z_ext y ν - b * stationaryVec4 y ν))
        = (∑ ν : Fin 4, Z_ext y ν * pderiv4 ν f_TT y) -
          b * (∑ ν : Fin 4, stationaryVec4 y ν * pderiv4 ν f_TT y) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun ν _ => by ring
      _ = 0 := by
          rw [h1]; simp [stationaryVec4, basisVec4_apply, h2]
  have hF_v₂ : ∀ a : Fin 4, (∑ c : Fin 4, F a c * v₂ c) = 0 := by
    have hTU : IsKillingField4 stationaryVec4 S.g U_ext :=
      ⟨fun μ => (S.stationary_killing.smooth μ).mono hU_sub_Ω,
       fun x hx => S.stationary_killing.killing x (hU_sub_Ω hx)⟩
    refine hF_orth_of_vanish (fun y ν => twistOneForm4 S.g stationaryVec4 y ν)
      (fun ν => contDiffOn_twistOneForm4 hgU hTU ν)
      (fun y hy => ?_)
    have h1 := hZ_ω y hy
    have h2 : twistOneForm4 S.g stationaryVec4 y 0 = 0 :=
      twistOneForm4_stationary_zero_comp (hgU.lorentzian y hy).symm
    dsimp [Y]
    calc (∑ ν : Fin 4, twistOneForm4 S.g stationaryVec4 y ν * (Z_ext y ν - b * stationaryVec4 y ν))
        = (∑ ν : Fin 4, Z_ext y ν * twistOneForm4 S.g stationaryVec4 y ν) -
          b * (∑ ν : Fin 4, stationaryVec4 y ν * twistOneForm4 S.g stationaryVec4 y ν) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun ν _ => by ring
      _ = 0 := by
          rw [h1]; simp [stationaryVec4, basisVec4_apply, h2]
  have hF_zero : ∀ a c : Fin 4, covDerivCovec4 S.g Y p a c = 0 :=
    skew4_eq_zero_of_null_and_spacelike_pair_ker hM hF_skew hp_erg.2 hv₁_pos hv₂_pos
      hv12 hTv₁ hTv₂ hF_T hF_v₁ hF_v₂
  have hzero_kill : IsKillingField4 (fun _ => 0) S.g U_ext :=
    { smooth := fun _ => contDiffOn_const
      killing := fun x _ a c => by unfold lieDerivMetric4; simp [pderiv4_const] }
  have hY_all_zero : ∀ x ∈ U_ext, Y x = 0 :=
    killing_eq_on_connected_of_jet_eq hgU hU_conn.isPreconnected hY_kill hzero_kill hp_ext hYp_zero
      fun a c => by
        rw [hF_zero a c]
        unfold covDerivCovec4 covectorLower4
        simp [pderiv4_const]
  obtain ⟨x_pos, hx_pos_mem, horb_pos⟩ := hx_pos
  have hZ_xpos : Z_ext x_pos = b • stationaryVec4 x_pos :=
    sub_eq_zero.mp (hY_all_zero x_pos hx_pos_mem)
  have horb_zero : orbitAreaInvariant4 stationaryVec4 Z_ext S.g x_pos = 0 := by
    unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    rw [hZ_xpos]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpull1 : (∑ μ : Fin 4, ∑ ν : Fin 4,
        stationaryVec4 x_pos μ * S.g x_pos μ ν * (b * stationaryVec4 x_pos ν)) =
        b * (∑ μ : Fin 4, ∑ ν : Fin 4,
          stationaryVec4 x_pos μ * S.g x_pos μ ν * stationaryVec4 x_pos ν) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    have hpull2 : (∑ μ : Fin 4, ∑ ν : Fin 4,
        (b * stationaryVec4 x_pos μ) * S.g x_pos μ ν * (b * stationaryVec4 x_pos ν)) =
        b ^ 2 * (∑ μ : Fin 4, ∑ ν : Fin 4,
          stationaryVec4 x_pos μ * S.g x_pos μ ν * stationaryVec4 x_pos ν) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hpull1, hpull2]
    ring
  linarith

/-- Smooth linear-combination local timelike Killing construction at every `p ∈ S.exteriorDomain`
(`Radu` eqs. `(5.32)–(5.33)`). -/
private lemma locally_timelike_killing_of_ergoregion_ext4
    (S : RotatingDegenerateVacuumExterior4)
    {W_ext : Set Vec3} {Z_ext : VecField4}
    (hW_open : IsOpen W_ext) (hW_conn : IsConnected W_ext) (hW_sub_Q : W_ext ⊆ S.Q)
    (hcl_sub : S.closedErgoregion ⊆ stationaryCylinder4 W_ext)
    (hZ_kill : IsKillingField4 Z_ext S.g (stationaryCylinder4 W_ext))
    (hZ_time : ∀ q ∈ W_ext, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q))
    (hZ_ω : ∀ x ∈ stationaryCylinder4 W_ext,
      (∑ u : Fin 4, Z_ext x u * twistOneForm4 S.g stationaryVec4 x u) = 0)
    (hx_pos : ∃ x_pos ∈ stationaryCylinder4 W_ext,
      0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g x_pos)
    (hopen_erg : ∀ x ∈ S.openErgoregion,
      0 < killingNorm4 Z_ext S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g x ∧
      Z_ext x ≠ 0) :
    ∀ p ∈ S.exteriorDomain,
      ∃ (V : Set Vec3) (K_p : VecField4),
        IsOpen V ∧ V ⊆ S.Q ∧ spatialProj4 p ∈ V ∧
        IsKillingField4 K_p S.g (stationaryCylinder4 V) ∧
        ∀ x ∈ stationaryCylinder4 V, killingNorm4 K_p S.g x < 0 := by
  have hlin_kill : ∀ (c : ℝ) {V : Set Vec3}, V ⊆ W_ext →
      IsKillingField4 (fun x => stationaryVec4 x + c • Z_ext x) S.g (stationaryCylinder4 V) := by
    intro c V hVW
    have hVΩ : stationaryCylinder4 V ⊆ stationaryCylinder4 S.Ω₃ :=
      fun _ hx => S.Q_sub_Ω₃ (hW_sub_Q (hVW hx))
    have hVU : stationaryCylinder4 V ⊆ stationaryCylinder4 W_ext := fun _ hx => hVW hx
    refine
      { smooth := fun μ =>
          contDiffOn_const.add (contDiffOn_const.mul ((hZ_kill.smooth μ).mono hVU))
        killing := fun x hx a b => ?_ }
    have hT_lie := S.stationary_killing.killing x (hVΩ hx) a b
    have hZ_lie := hZ_kill.killing x (hVU hx) a b
    have hZ_d : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun y => Z_ext y ρ) x := fun ρ =>
      (((hZ_kill.smooth ρ).contDiffAt
        ((isOpen_stationaryCylinder4 hW_open).mem_nhds (hVU hx))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp_lin : ∀ μ ρ : Fin 4,
        pderiv4 μ (fun y => basisVec4 0 ρ + c * Z_ext y ρ) x =
          c * pderiv4 μ (fun y => Z_ext y ρ) x := by
      intro μ ρ
      rw [pderiv4_add (differentiableAt_const _) ((differentiableAt_const c).fun_mul (hZ_d ρ)) μ,
          pderiv4_const, zero_add, pderiv4_const_mul (hZ_d ρ) c μ]
    unfold lieDerivMetric4 at hT_lie hZ_lie ⊢
    dsimp only [stationaryVec4, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hT_lie ⊢
    simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero] at hT_lie
    simp only [hp_lin]
    calc (∑ μ : Fin 4, (basisVec4 0 μ + c * Z_ext x μ) * pderiv4 μ (fun y => S.g y a b) x) +
          (∑ ρ : Fin 4, S.g x ρ b * (c * pderiv4 a (fun y => Z_ext y ρ) x)) +
          (∑ ρ : Fin 4, S.g x a ρ * (c * pderiv4 b (fun y => Z_ext y ρ) x))
        = (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun y => S.g y a b) x) +
          c * ((∑ μ : Fin 4, Z_ext x μ * pderiv4 μ (fun y => S.g y a b) x) +
            (∑ ρ : Fin 4, S.g x ρ b * pderiv4 a (fun y => Z_ext y ρ) x) +
            (∑ ρ : Fin 4, S.g x a ρ * pderiv4 b (fun y => Z_ext y ρ) x)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun μ _ => by ring
      _ = 0 := by rw [hT_lie, hZ_lie, mul_zero, add_zero]
  -- Given `c : ℝ` with `killingNorm4 (T + c • Z_ext) S.g p < 0` at `p ∈ stationaryCylinder4 W_ext`,
  -- slice at `t = 0` to extract an open spatial neighborhood `V ⊆ W_ext` on which `< 0` persists
  have hex_nbhd_of_neg : ∀ {p : Vec4} (hp_W : p ∈ stationaryCylinder4 W_ext) (c : ℝ),
      killingNorm4 (fun x => stationaryVec4 x + c • Z_ext x) S.g p < 0 →
      ∃ (V : Set Vec3) (K_p : VecField4),
        IsOpen V ∧ V ⊆ S.Q ∧ spatialProj4 p ∈ V ∧
        IsKillingField4 K_p S.g (stationaryCylinder4 V) ∧
        ∀ x ∈ stationaryCylinder4 V, killingNorm4 K_p S.g x < 0 := by
    intro p hp_W c hneg_p
    let K_p : VecField4 := fun x => stationaryVec4 x + c • Z_ext x
    have hK_time : ∀ x ∈ stationaryCylinder4 W_ext,
        killingNorm4 K_p S.g x = killingNorm4 K_p S.g (spacetimePoint4 0 (spatialProj4 x)) := by
      intro x hx
      have hq_Ω : spatialProj4 x ∈ S.Ω₃ := S.Q_sub_Ω₃ (hW_sub_Q hx)
      have hg_t : S.g x = S.g (spacetimePoint4 0 (spatialProj4 x)) := by
        ext μ ν
        let g_t : ℝ → ℝ := fun t => S.g (spacetimePoint4 t (spatialProj4 x)) μ ν
        have hg_hd : ∀ t : ℝ, HasDerivAt g_t 0 t := by
          intro t
          let y_t := spacetimePoint4 t (spatialProj4 x)
          have hyt_Ω : y_t ∈ stationaryCylinder4 S.Ω₃ :=
            (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ t (spatialProj4 x)).mpr hq_Ω
          have hgd : DifferentiableAt ℝ (fun w => S.g w μ ν) y_t :=
            (((S.vacuum.smooth μ ν).contDiffAt
              ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hyt_Ω)).of_le
              (by simp)).differentiableAt one_ne_zero
          have hpt_d : ∀ ρ : Fin 4,
              HasDerivAt (fun s => spacetimePoint4 s (spatialProj4 x) ρ) (stationaryVec4 y_t ρ) t := by
            intro ρ
            cases ρ using Fin.cases with
            | zero =>
              change HasDerivAt (fun s : ℝ => s) 1 t
              exact hasDerivAt_id' t
            | succ i =>
              change HasDerivAt (fun _ : ℝ => spatialProj4 x i) 0 t
              exact hasDerivAt_const t (spatialProj4 x i)
          refine (hasDerivAt_comp_vec4_curve hgd hpt_d).congr_deriv ?_
          have hlie := S.stationary_killing.killing y_t hyt_Ω μ ν
          unfold lieDerivMetric4 at hlie
          dsimp only [stationaryVec4] at hlie ⊢
          simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero] at hlie
          exact hlie
        have hconst := is_const_of_deriv_eq_zero
          (fun t => (hg_hd t).differentiableAt) (fun t => (hg_hd t).deriv) (x 0) 0
        dsimp [g_t] at hconst
        rwa [spacetimePoint4_eta] at hconst
      have hK_t : K_p x = K_p (spacetimePoint4 0 (spatialProj4 x)) := by
        dsimp [K_p]
        have hZ_t : Z_ext x = Z_ext (spacetimePoint4 0 (spatialProj4 x)) := by
          conv_lhs => rw [← spacetimePoint4_eta x]
          exact hZ_time (spatialProj4 x) hx (x 0)
        rw [hZ_t]; rfl
      unfold killingNorm4 quadForm4 bilinForm4
      rw [hg_t, hK_t]
    let k3 : Vec3 → ℝ := fun y => killingNorm4 K_p S.g (spacetimePoint4 0 y)
    have hk3_cont : ContinuousOn k3 W_ext := by
      unfold k3 killingNorm4 quadForm4 bilinForm4
      have hpt0 : Continuous (spacetimePoint4 0) :=
        continuous_spacetimePoint4.comp (continuous_const.prodMk continuous_id)
      have hmaps_W : MapsTo (spacetimePoint4 0) W_ext (stationaryCylinder4 W_ext) :=
        fun y hy => (mem_stationaryCylinder4_spacetimePoint4 W_ext 0 y).mpr hy
      have hK_c : ∀ μ : Fin 4, ContinuousOn (fun y => K_p (spacetimePoint4 0 y) μ) W_ext :=
        fun μ => continuousOn_const.add
          (continuousOn_const.mul (((hZ_kill.smooth μ).continuousOn).comp hpt0.continuousOn hmaps_W))
      refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => ?_
      have hg_c : ContinuousOn (fun y => S.g (spacetimePoint4 0 y) μ ν) W_ext :=
        ((S.vacuum.smooth μ ν).continuousOn).comp hpt0.continuousOn
          fun y hy => S.Q_sub_Ω₃ (hW_sub_Q ((mem_stationaryCylinder4_spacetimePoint4 W_ext 0 y).mpr hy))
      exact ((hK_c μ).mul hg_c).mul (hK_c ν)
    let V : Set Vec3 := {y ∈ W_ext | k3 y < 0}
    have hV_open : IsOpen V := hk3_cont.isOpen_inter_preimage hW_open isOpen_Iio
    have hq_V : spatialProj4 p ∈ V := ⟨hp_W, by dsimp only [k3]; rw [← hK_time p hp_W]; exact hneg_p⟩
    refine ⟨V, K_p, hV_open, (fun _ hy => hW_sub_Q hy.1), hq_V,
      hlin_kill c (fun _ hy => hy.1), fun x hx => ?_⟩
    rw [hK_time x hx.1]
    exact hx.2
  -- Expand `quadForm4 (S.g p) (T p + c • Z_ext p)` for `S.g p` symmetric
  have hquad_lin : ∀ (p : Vec4), p ∈ stationaryCylinder4 S.Q → ∀ (c : ℝ),
      killingNorm4 (fun x => stationaryVec4 x + c • Z_ext x) S.g p =
        killingNorm4 stationaryVec4 S.g p +
        2 * c * bilinForm4 (S.g p) (stationaryVec4 p) (Z_ext p) +
        c ^ 2 * killingNorm4 Z_ext S.g p := by
    intro p hpQ c
    have hsymm := (S.vacuum.lorentzian p (S.Q_sub_Ω₃ hpQ)).symm
    unfold killingNorm4 quadForm4 bilinForm4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ a : Fin 4, ∑ b : Fin 4,
        (stationaryVec4 p a + c * Z_ext p a) * S.g p a b *
          (stationaryVec4 p b + c * Z_ext p b)) =
        (∑ a : Fin 4, ∑ b : Fin 4, stationaryVec4 p a * S.g p a b * stationaryVec4 p b) +
        c * (∑ a : Fin 4, ∑ b : Fin 4, stationaryVec4 p a * S.g p a b * Z_ext p b) +
        c * (∑ a : Fin 4, ∑ b : Fin 4, Z_ext p a * S.g p a b * stationaryVec4 p b) +
        c ^ 2 * (∑ a : Fin 4, ∑ b : Fin 4, Z_ext p a * S.g p a b * Z_ext p b) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    have h2 : (∑ a : Fin 4, ∑ b : Fin 4, Z_ext p a * S.g p a b * stationaryVec4 p b) =
        ∑ a : Fin 4, ∑ b : Fin 4, stationaryVec4 p a * S.g p a b * Z_ext p b :=
      bilinForm4_symm_comm hsymm (Z_ext p) (stationaryVec4 p)
    rw [h1, h2]
    ring
  intro p hp_E
  rcases lt_trichotomy (killingNorm4 stationaryVec4 S.g p) 0 with hneg | hzero | hpos
  · -- Outside the closed ergoregion (`g_p(T, T) < 0`): `K_p = T` is locally timelike
    let f3 : Vec3 → ℝ := fun y => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 y)
    have hf3_cont : ContinuousOn f3 S.Q := by
      have heq : f3 = fun y => S.g (spacetimePoint4 0 y) 0 0 := by
        ext y; simp [f3, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
      rw [heq]
      have hpt0 : Continuous (spacetimePoint4 0) :=
        continuous_spacetimePoint4.comp (continuous_const.prodMk continuous_id)
      exact ((S.vacuum.smooth 0 0).continuousOn).comp hpt0.continuousOn
        fun y hy => S.Q_sub_Ω₃ ((mem_stationaryCylinder4_spacetimePoint4 S.Q 0 y).mpr hy)
    let V : Set Vec3 := {y ∈ S.Q | f3 y < 0}
    have hV_open : IsOpen V := hf3_cont.isOpen_inter_preimage S.isOpen_Q isOpen_Iio
    have hp_f3 : killingNorm4 stationaryVec4 S.g p = f3 (spatialProj4 p) := by
      dsimp only [f3]
      conv_lhs => rw [← spacetimePoint4_eta p]
      exact S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hp_E) (p 0)
    refine ⟨V, stationaryVec4, hV_open, Set.inter_subset_left, ⟨hp_E, by rwa [← hp_f3]⟩,
      ⟨fun μ => (S.stationary_killing.smooth μ).mono fun _ hx => S.Q_sub_Ω₃ hx.1,
       fun x hx => S.stationary_killing.killing x (S.Q_sub_Ω₃ hx.1)⟩,
      fun x hx => ?_⟩
    conv_lhs => rw [← spacetimePoint4_eta x]
    rw [S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hx.1) (x 0)]
    exact hx.2
  · -- On the ergosurface (`g_p(T, T) = 0`): `g_p(T, Z_ext) ≠ 0`, use `(5.32)`
    have hp_cl : p ∈ S.closedErgoregion := ⟨hp_E, le_of_eq hzero.symm⟩
    have hp_W : p ∈ stationaryCylinder4 W_ext := hcl_sub hp_cl
    have hβ_ne : bilinForm4 (S.g p) (stationaryVec4 p) (Z_ext p) ≠ 0 :=
      ergosurface_bilin_T_Z_ne_zero4 S hW_open hW_conn hW_sub_Q hZ_kill hZ_time hZ_ω hx_pos
        ⟨hp_E, hzero⟩ hp_W
    let β : ℝ := bilinForm4 (S.g p) (stationaryVec4 p) (Z_ext p)
    let γ_Z : ℝ := killingNorm4 Z_ext S.g p
    let c : ℝ := -β / (|γ_Z| + 1)
    refine hex_nbhd_of_neg hp_W c ?_
    rw [hquad_lin p hp_E c, hzero, zero_add]
    change 2 * c * β + c ^ 2 * γ_Z < 0
    have hden_pos : 0 < |γ_Z| + 1 := by positivity
    have hden_ne : |γ_Z| + 1 ≠ 0 := ne_of_gt hden_pos
    have hcalc : 2 * c * β + c ^ 2 * γ_Z =
        (β / (|γ_Z| + 1)) ^ 2 * (γ_Z - 2 * (|γ_Z| + 1)) := by
      dsimp [c]; field_simp [hden_ne]; ring
    rw [hcalc]
    have hq_pos : 0 < (β / (|γ_Z| + 1)) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hβ_ne hden_ne)
    have hfactor_neg : γ_Z - 2 * (|γ_Z| + 1) < 0 := by
      have : γ_Z ≤ |γ_Z| := le_abs_self γ_Z
      have : 0 ≤ |γ_Z| := abs_nonneg γ_Z
      linarith
    nlinarith
  · -- In the open ergoregion (`0 < g_p(T, T)`): `W[T, Z_ext](p) > 0` and `g_p(Z_ext, Z_ext) > 0`, use `(5.33)`
    have hp_cl : p ∈ S.closedErgoregion := ⟨hp_E, le_of_lt hpos⟩
    have hp_W : p ∈ stationaryCylinder4 W_ext := hcl_sub hp_cl
    obtain ⟨hZ_pos, hW_pos, _⟩ := hopen_erg p ⟨hp_E, hpos⟩
    let β : ℝ := bilinForm4 (S.g p) (stationaryVec4 p) (Z_ext p)
    let γ_Z : ℝ := killingNorm4 Z_ext S.g p
    let c : ℝ := -β / γ_Z
    refine hex_nbhd_of_neg hp_W c ?_
    rw [hquad_lin p hp_E c]
    change killingNorm4 stationaryVec4 S.g p + 2 * c * β + c ^ 2 * γ_Z < 0
    have hγZ_ne : γ_Z ≠ 0 := ne_of_gt hZ_pos
    have hcalc : killingNorm4 stationaryVec4 S.g p + 2 * c * β + c ^ 2 * γ_Z =
        -orbitAreaInvariant4 stationaryVec4 Z_ext S.g p / γ_Z := by
      dsimp [c, β, γ_Z]
      unfold orbitAreaInvariant4
      field_simp [hγZ_ne]
      ring
    rw [hcalc]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hW_pos) hZ_pos

/-- Any nonempty open spatial subset `V_sub ⊆ W_big` of a connected open domain `W_big ⊆ S.Ω₃`
carrying an effective `2π`-periodic Killing flow `(Z, Φ)` contains a moved point `Φ θ x ≠ x`
for every `θ ∈ (0, 2π)`. -/
private lemma exists_nonfixed_in_open_sub_of_effective_flow4
    (S : RotatingDegenerateVacuumExterior4)
    {W_big V_sub : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hW_open : IsOpen W_big) (hW_conn : IsConnected W_big) (hW_sub_Ω : W_big ⊆ S.Ω₃)
    (hV_open : IsOpen V_sub) (hV_ne : V_sub.Nonempty) (hV_sub : V_sub ⊆ W_big)
    (hflow : IsEffectivePeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W_big))
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 2 * Real.pi) :
    ∃ x ∈ stationaryCylinder4 V_sub, Φ θ x ≠ x := by
  by_contra hno
  push Not at hno
  obtain ⟨q₀, hq₀⟩ := hV_ne
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hp₀_V : p₀ ∈ stationaryCylinder4 V_sub :=
    (mem_stationaryCylinder4_spacetimePoint4 V_sub 0 q₀).mpr hq₀
  let U_big : Set Vec4 := stationaryCylinder4 W_big
  have hU_open : IsOpen U_big := isOpen_stationaryCylinder4 hW_open
  have hU_conn : IsConnected U_big := isConnected_stationaryCylinder4 hW_conn
  have hU_sub_Ω : U_big ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => hW_sub_Ω hx
  have hp₀_U : p₀ ∈ U_big := hV_sub hp₀_V
  have hpflow := hflow.toIsPeriodicKillingFlow4
  have hpb_Φ : ∀ x ∈ U_big, pullbackSym2_4 (Φ θ) S.g x = S.g x :=
    (spatial_flow_pullbackMetric3_and_jac_bound S hW_open hW_sub_Ω hpflow).2.2.2.2.1 θ
  have hΦθ_cd : ∀ m : Fin 4, ContDiffOn ℝ 2 (fun x => Φ θ x m) U_big := by
    intro m
    have hin : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => (θ, x)) U_big :=
      contDiffOn_const.prodMk contDiffOn_id
    exact ((hflow.flow_smooth m).comp hin fun x hx => ⟨trivial, hx⟩).of_le (by simp)
  have hev_id : Φ θ =ᶠ[𝓝 p₀] id := by
    filter_upwards [(isOpen_stationaryCylinder4 hV_open).mem_nhds hp₀_V] with x hx
    exact hno x hx
  have hjac_one : jacobianMat4 (Φ θ) p₀ = 1 := by
    ext m b
    unfold jacobianMat4
    simp only [Matrix.of_apply, Matrix.one_apply]
    have hev_m : (fun x : Vec4 => Φ θ x m) =ᶠ[𝓝 p₀] fun x : Vec4 => x m := by
      filter_upwards [hev_id] with x hx; exact congr_fun hx m
    rw [pderiv4_eq_of_eventuallyEq hev_m b, pderiv4_coord]
  have hid_all :=
    isometry_eq_id_on_connected_of_fix_and_jacobian_one4
      S.vacuum.toIsSmoothLorentzianMetric4 hU_open hU_conn.isPreconnected hU_sub_Ω
      hΦθ_cd (fun x hx => hU_sub_Ω (hflow.flow_maps θ x hx)) hpb_Φ
      hp₀_U (hno p₀ hp₀_V) hjac_one
  obtain ⟨x_eff, hx_eff, hne_eff⟩ := hflow.effective_period θ hθ_pos hθ_lt
  exact hne_eff (hid_all x_eff hx_eff)

/-- **Main Continuation Theorem from a Degenerate Collar Convexity Package**
(adapting Radu `arXiv:2609.23872v3`, Theorem 1.2 on the open ergoregion `{g(T, T) > 0}` and the
ergosurface-crossing first step of the proof of Proposition 5.2 across `{g(T, T) = 0}`, p. 53, to a
rotating degenerate `κ = 0` pure-vacuum Killing horizon collar package
`P : DegenerateCollarConvexityPackage4 S`). -/
theorem ergoregion_killing_extension_of_collar_package
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) :
    Nonempty (GlobalErgoregionKillingExtension4 S) := by
  -- 1. Zorn-maximal extension & global reach across `S.openErgoregion3` (`H ∩ {g(T, T) > 0} = ∅`)
  obtain ⟨ε₀, hε₀_pos, hH0_conv⟩ := exists_H0_short_T_null_geod_convex_scale S P
  obtain ⟨H, Z, Φ, hfam, hmax⟩ := exists_maximal_ergoregion_extension4 S P hH0_conv
  obtain ⟨_, hW_H_eq⟩ := maximal_ext_disjoint_openErgoregion3 hε₀_pos hfam hmax
  let W₁ : Set Vec3 := P.C_plus ∪ S.openErgoregion3
  have hadm₁ : IsAdmissibleErgoregionKillingExt4 S P W₁ Z Φ := by
    have hadm := hfam.toAdmissible
    rwa [hW_H_eq] at hadm
  have hW₁_open : IsOpen W₁ := hadm₁.W_open
  have hW₁_sub_Q : W₁ ⊆ S.Q := hadm₁.W_sub_Q
  have hpflow₁ : IsPeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W₁) :=
    hadm₁.periodic_flow.toIsPeriodicKillingFlow4
  have hZ_time₁ : ∀ q ∈ W₁, ∀ t : ℝ, Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q) :=
    IsPeriodicKillingFlow4.time_indep hpflow₁
  obtain ⟨_, _, hZ_space₁⟩ := admissible_ext_circularity_and_spacelike S P hadm₁
  obtain ⟨hZ_orb₁, hZ_nz₁⟩ := admissible_ext_orbitArea_pos_and_axis_exclusion S P hadm₁
  -- Verify `Φ` agrees with `S.Φ_col` on `stationaryCylinder4 P.C_plus` and preserves `S.openErgoregion3`
  have hΦ_eq_col : ∀ x ∈ stationaryCylinder4 P.C_plus, ∀ θ : ℝ, Φ θ x = S.Φ_col θ x := by
    have hag_inter : ∀ x ∈ stationaryCylinder4 W₁ ∩ stationaryCylinder4 P.C_plus,
        Z x = S.Z_col x := fun x hx => hadm₁.agrees_on_C_plus x hx.2
    have heq := periodic_killing_flow_eq_on_inter4
      (isOpen_stationaryCylinder4 hW₁_open)
      (isOpen_stationaryCylinder4 P.C_plus_open)
      hpflow₁ P.periodic_C_plus_flow.toIsPeriodicKillingFlow4 hag_inter
    intro x hx θ
    exact (heq x ⟨Or.inl hx, hx⟩ θ).1
  have hΦ_pres_openErg : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 S.openErgoregion3,
      Φ θ x ∈ stationaryCylinder4 S.openErgoregion3 := by
    intro θ x hx
    have hx_W₁ : x ∈ stationaryCylinder4 W₁ := Or.inr hx
    have hp0_Z : ∀ y ∈ stationaryCylinder4 W₁, ∀ ν : Fin 4,
        pderiv4 0 (fun w => Z w ν) y = 0 := by
      intro y hy ν
      have hev : (fun s : ℝ => Z (y + s • basisVec4 0) ν) =ᶠ[𝓝 (0 : ℝ)]
          fun _ => Z (spacetimePoint4 0 (spatialProj4 y)) ν := by
        filter_upwards with s
        have hsp : y + s • basisVec4 0 = spacetimePoint4 (y 0 + s) (spatialProj4 y) := by
          ext μ; cases μ using Fin.cases with
          | zero => simp [spacetimePoint4, basisVec4_apply]
          | succ i => simp [spacetimePoint4, spatialProj4, basisVec4_apply]
        rw [hsp, hZ_time₁ (spatialProj4 y) hy (y 0 + s)]
      exact pderiv4_eq_of_hasDerivAt
        ((((hpflow₁.killing.smooth ν).contDiffAt
          ((isOpen_stationaryCylinder4 hW₁_open).mem_nhds hy)).of_le
          (by simp)).differentiableAt one_ne_zero)
        ((hasDerivAt_const 0 _).congr_of_eventuallyEq hev)
    let f_orb : ℝ → ℝ := fun s => S.g (Φ s x) 0 0
    have hf_orb_d : ∀ s : ℝ, HasDerivAt f_orb 0 s := by
      intro s
      let y := Φ s x
      have hy_W₁ : y ∈ stationaryCylinder4 W₁ := hpflow₁.flow_maps s x hx_W₁
      have hy_Ω : y ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ (hW₁_sub_Q hy_W₁)
      have hg_d : DifferentiableAt ℝ (fun w => S.g w 0 0) y :=
        (((S.vacuum.smooth 0 0).contDiffAt
          ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hy_Ω)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hhd := hasDerivAt_comp_vec4_curve hg_d
        (fun μ => hpflow₁.hasDerivAt_flow (isOpen_stationaryCylinder4 hW₁_open) hx_W₁ s μ)
      refine hhd.congr_deriv ?_
      have hlie := hpflow₁.killing.killing y hy_W₁ 0 0
      unfold lieDerivMetric4 at hlie
      have h1 : (∑ ρ : Fin 4, S.g y ρ 0 * pderiv4 0 (fun w => Z w ρ) y) = 0 :=
        Finset.sum_eq_zero fun ρ _ => by rw [hp0_Z y hy_W₁ ρ, mul_zero]
      have h2 : (∑ ρ : Fin 4, S.g y 0 ρ * pderiv4 0 (fun w => Z w ρ) y) = 0 :=
        Finset.sum_eq_zero fun ρ _ => by rw [hp0_Z y hy_W₁ ρ, mul_zero]
      rw [h1, h2, add_zero, add_zero] at hlie
      exact hlie
    have hf_const : f_orb θ = f_orb 0 :=
      is_const_of_deriv_eq_zero (fun s => (hf_orb_d s).differentiableAt)
        (fun s => (hf_orb_d s).deriv) θ 0
    have hy_Q : spatialProj4 (Φ θ x) ∈ S.Q := hW₁_sub_Q (hpflow₁.flow_maps θ x hx_W₁)
    refine ⟨hy_Q, ?_⟩
    have hkn_eq : ∀ w ∈ stationaryCylinder4 S.Q,
        killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (spatialProj4 w)) = S.g w 0 0 := by
      intro w hw
      have h1 : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (spatialProj4 w)) =
          killingNorm4 stationaryVec4 S.g w := by
        conv_rhs => rw [← spacetimePoint4_eta w]
        exact (S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hw) (w 0)).symm
      rw [h1]
      simp [killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
    rw [hkn_eq (Φ θ x) hy_Q]
    dsimp [f_orb] at hf_const
    rw [hf_const, hpflow₁.flow_zero x hx_W₁, ← hkn_eq x hx.1]
    exact hx.2
  -- 2. Connected horizon shell `W_shell` and finite-cover path-connected bridge `K_paths ⊆ P.C_plus`
  obtain ⟨W_shell, q_sh, hW_sh_open, hH_Wsh, hcl_Wsh_sub, hcl_Wsh_cpt, hq_sh_mem, hWsh_Q_conn⟩ :=
    exists_connected_horizon_shell3 S P.W_col'_open P.horizon_sub_W_col'
  have hWsh_Q_sub_Cp : W_shell ∩ S.Q ⊆ P.C_plus := by
    intro q ⟨hq_sh, hq_Q⟩
    rw [← P.collar_ext_eq]
    exact ⟨hcl_Wsh_sub (subset_closure hq_sh), hq_Q⟩
  have hq_sh_Cp : q_sh ∈ P.C_plus := hWsh_Q_sub_Cp hq_sh_mem
  let K_erg : Set Vec3 := S.closedErgoregion3 \ (W_shell ∩ S.Q)
  have hK_erg_cpt : IsCompact K_erg :=
    S.isCompact_closedErgoregion3_diff_open hW_sh_open hH_Wsh
  choose V_cov y_cov hV_cov_open hq_V_cov _ hy_cov_mem hV_cov_pre using
    fun (q : K_erg) => exists_local_openErgoregion_connected_nbhd3 S q.2.1
  obtain ⟨F_cov, hF_cov_sub⟩ :=
    hK_erg_cpt.elim_finite_subcover (fun q : K_erg => V_cov q)
      (fun q => hV_cov_open q)
      (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hq_V_cov ⟨q, hq⟩⟩)
  -- Connect every `y_cov i` to a witness `w_cov i ∈ S.openErgoregion3 ∩ P.C_plus` inside `S.openErgoregion3`
  have hex_w_cov : ∀ i : K_erg,
      ∃ w ∈ S.openErgoregion3 ∩ P.C_plus,
        w ∈ connectedComponentIn S.openErgoregion3 (y_cov i) := by
    intro i
    have hy_erg : y_cov i ∈ S.openErgoregion3 := (hy_cov_mem i).2
    by_cases hy_Cp : y_cov i ∈ P.C_plus
    · exact ⟨y_cov i, ⟨hy_erg, hy_Cp⟩, mem_connectedComponentIn hy_erg⟩
    · have hy_not_Cm : y_cov i ∉ P.C_minus := fun hCm =>
        hy_Cp (P.closure_C_minus_sub ⟨subset_closure hCm, hy_erg.1⟩)
      have hy_D0 : y_cov i ∈ collarD0 S P := ⟨⟨hy_erg.1, le_of_lt hy_erg.2⟩, hy_not_Cm⟩
      obtain ⟨hD_pc, w, ⟨hw_D, hw_erg⟩, hw_Cp⟩ := P.component_meets_C_plus (y_cov i) hy_D0
      refine ⟨w, ⟨hw_erg, hw_Cp⟩, ?_⟩
      exact hD_pc.isConnected.isPreconnected.subset_connectedComponentIn
        ⟨mem_connectedComponentIn hy_D0, hy_erg⟩
        Set.inter_subset_right
        ⟨hw_D, hw_erg⟩
  choose w_cov hw_cov_mem hw_cov_comp using hex_w_cov
  obtain ⟨x_ax, hx_ax_Cp, hZcol_ax⟩ := P.axis_in_C_plus
  obtain ⟨x_pos, hx_pos_Cp, _, horb_pos_col⟩ := P.exists_orbit_area_pos_in_C_plus
  let q_ax : Vec3 := spatialProj4 x_ax
  let q_pos : Vec3 := spatialProj4 x_pos
  have hCp_pc : IsPathConnected P.C_plus :=
    P.C_plus_open.isConnected_iff_isPathConnected.mp P.C_plus_connected
  obtain ⟨γ_ax, hγ_ax_in⟩ := hCp_pc.joinedIn q_sh hq_sh_Cp q_ax hx_ax_Cp
  obtain ⟨γ_pos, hγ_pos_in⟩ := hCp_pc.joinedIn q_sh hq_sh_Cp q_pos hx_pos_Cp
  choose γ_w hγ_w_in using
    fun (i : K_erg) => hCp_pc.joinedIn q_sh hq_sh_Cp (w_cov i) (hw_cov_mem i).2
  let K_paths : Set Vec3 :=
    ({q_sh} : Set Vec3) ∪ Set.range γ_ax ∪ Set.range γ_pos ∪
    (⋃ i ∈ F_cov, Set.range (γ_w i))
  have hK_paths_cpt : IsCompact K_paths :=
    (((isCompact_singleton.union (isCompact_range γ_ax.continuous)).union
      (isCompact_range γ_pos.continuous)).union
      (F_cov.isCompact_biUnion fun i _ => isCompact_range (γ_w i).continuous))
  have hK_paths_Cp : K_paths ⊆ P.C_plus := by
    rintro q (((rfl | ⟨t, rfl⟩) | ⟨t, rfl⟩) | hbi)
    · exact hq_sh_Cp
    · exact hγ_ax_in t
    · exact hγ_pos_in t
    · obtain ⟨i, _, ⟨t, rfl⟩⟩ := Set.mem_iUnion₂.mp hbi
      exact hγ_w_in i t
  have hK_paths_pre : IsPreconnected K_paths := by
    have hsub_cc : K_paths ⊆ connectedComponentIn K_paths q_sh := by
      have hq_sh_Kp : q_sh ∈ K_paths := Or.inl (Or.inl (Or.inl rfl))
      have hrange_sub : ∀ {b : Vec3} (γ : Path q_sh b),
          Set.range γ ⊆ K_paths → Set.range γ ⊆ connectedComponentIn K_paths q_sh := by
        intro b γ hsub
        have hpre : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
        have h0 : q_sh ∈ Set.range γ := ⟨0, γ.source⟩
        exact hpre.subset_connectedComponentIn h0 hsub
      rintro q (((rfl | h1) | h2) | hbi)
      · exact mem_connectedComponentIn hq_sh_Kp
      · exact hrange_sub γ_ax (fun _ hx => Or.inl (Or.inl (Or.inr hx))) h1
      · exact hrange_sub γ_pos (fun _ hx => Or.inl (Or.inr hx)) h2
      · obtain ⟨i, hi_F, h3⟩ := Set.mem_iUnion₂.mp hbi
        exact hrange_sub (γ_w i) (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi_F, hx⟩)) h3
    have heq : connectedComponentIn K_paths q_sh = K_paths :=
      Set.Subset.antisymm (connectedComponentIn_subset K_paths q_sh) hsub_cc
    rw [← heq]
    exact isPreconnected_connectedComponentIn
  -- 3. `S¹`-invariant sub-collar `W_col''` containing `W_shell ∪ K_paths` with `closure W_col'' ⊆ P.W_col'`
  let K_base : Set Vec3 := closure W_shell ∪ K_paths
  have hK_base_cpt : IsCompact K_base := hcl_Wsh_cpt.union hK_paths_cpt
  have hK_base_W' : K_base ⊆ P.W_col' :=
    Set.union_subset hcl_Wsh_sub
      (hK_paths_Cp.trans fun q hq => by rw [← P.collar_ext_eq] at hq; exact hq.1)
  let K_swept : Set Vec3 :=
    (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2) ''
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ K_base)
  have hK_swept_cpt : IsCompact K_swept := by
    refine (isCompact_Icc.prod hK_base_cpt).image_of_continuousOn ?_
    exact S.contDiffOn_spatialFlow3_vec.continuousOn.mono
      fun p hp => ⟨trivial, P.W_col'_sub (hK_base_W' hp.2)⟩
  have hK_swept_W' : K_swept ⊆ P.W_col' := by
    rintro _ ⟨⟨α, q⟩, ⟨_, hq⟩, rfl⟩
    exact P.W_col'_flow_invariant α q (hK_base_W' hq)
  choose r_ball hr_ball_pos hball_W' using
    fun (q : K_swept) => Metric.isOpen_iff.mp P.W_col'_open (q : Vec3) (hK_swept_W' q.2)
  obtain ⟨F_ball, hF_ball_sub⟩ :=
    hK_swept_cpt.elim_finite_subcover
      (fun q : K_swept => Metric.ball (q : Vec3) (r_ball q / 2))
      (fun _ => Metric.isOpen_ball)
      (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hr_ball_pos ⟨q, hq⟩))⟩)
  let W₀ : Set Vec3 := ⋃ q ∈ F_ball, Metric.ball (q : Vec3) (r_ball q / 2)
  have hW₀_open : IsOpen W₀ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let K₀_cl : Set Vec3 := ⋃ q ∈ F_ball, Metric.closedBall (q : Vec3) (r_ball q / 2)
  have hK₀_closed : IsClosed K₀_cl :=
    F_ball.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
  have hW₀_sub_K₀ : W₀ ⊆ K₀_cl :=
    Set.iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall
  have hK₀_sub_W' : K₀_cl ⊆ P.W_col' := by
    refine Set.iUnion₂_subset fun q _ y hy => hball_W' q ?_
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (half_lt_self (hr_ball_pos q))
  have hcl_W₀_sub : closure W₀ ⊆ P.W_col' :=
    (closure_minimal hW₀_sub_K₀ hK₀_closed).trans hK₀_sub_W'
  let W_col'' : Set Vec3 :=
    {q ∈ S.W_col | ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S.spatialFlow3 α q ∈ W₀}
  obtain ⟨hW_col''_open, hW_col''_sub_W₀, hW_col''_flow⟩ :=
    S.isOpen_flowCore3 hW₀_open ((hW₀_sub_K₀.trans hK₀_sub_W').trans P.W_col'_sub)
  have hcl_W_col''_sub : closure W_col'' ⊆ P.W_col' :=
    (closure_mono hW_col''_sub_W₀).trans hcl_W₀_sub
  have hK_base_in_W'' : K_base ⊆ W_col'' := by
    intro q hq
    refine ⟨P.W_col'_sub (hK_base_W' hq), fun α hα => ?_⟩
    exact hF_ball_sub ⟨(α, q), ⟨hα, hq⟩, rfl⟩
  have hWsh_sub_W'' : W_shell ⊆ W_col'' :=
    subset_closure.trans (Set.subset_union_left.trans hK_base_in_W'')
  have hKpaths_sub_W'' : K_paths ⊆ W_col'' :=
    Set.subset_union_right.trans hK_base_in_W''
  -- 4. Compact-slice `2π`-periodic gluing across `C_slice := S.ergosurface3 \ C_inner`
  let C_inner : Set Vec3 := W_col'' ∩ S.Q
  have hC_inner_open : IsOpen C_inner := hW_col''_open.inter S.isOpen_Q
  have hC_inner_Cp : C_inner ⊆ P.C_plus := by
    intro q ⟨hq_W'', hq_Q⟩
    rw [← P.collar_ext_eq]
    exact ⟨hcl_W_col''_sub (subset_closure hq_W''), hq_Q⟩
  have hcl_C_inner_Cp : closure C_inner ∩ S.Q ⊆ P.C_plus := by
    intro q ⟨hq_cl, hq_Q⟩
    rw [← P.collar_ext_eq]
    exact ⟨hcl_W_col''_sub (closure_mono Set.inter_subset_left hq_cl), hq_Q⟩
  let W_orig : Set Vec3 := C_inner ∪ S.openErgoregion3
  have hW_orig_open : IsOpen W_orig := hC_inner_open.union S.isOpen_openErgoregion3
  have hW_orig_W₁ : W_orig ⊆ W₁ :=
    Set.union_subset (hC_inner_Cp.trans Set.subset_union_left) Set.subset_union_right
  have hW_orig_Q : W_orig ⊆ S.Q := hW_orig_W₁.trans hW₁_sub_Q
  have hcyl_orig_W₁ : stationaryCylinder4 W_orig ⊆ stationaryCylinder4 W₁ :=
    fun _ hx => hW_orig_W₁ hx
  have hΦ_maps_C_inner : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 C_inner,
      Φ θ x ∈ stationaryCylinder4 C_inner := by
    intro θ x hx
    have hx_Cp : x ∈ stationaryCylinder4 P.C_plus := hC_inner_Cp hx
    rw [hΦ_eq_col x hx_Cp θ]
    have hx_col : x ∈ stationaryCylinder4 S.W_col := hx.1.1
    show spatialProj4 (S.Φ_col θ x) ∈ W_col'' ∩ S.Q
    rw [S.spatialProj4_Φ_col θ hx_col]
    exact ⟨hW_col''_flow θ (spatialProj4 x) hx.1,
      S.spatialFlow3_preserves_Q_inter_collar θ hx.1.1 hx.2⟩
  have hflow_orig : IsEffectivePeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W_orig) :=
    { killing :=
        { smooth := fun μ => (hpflow₁.killing.smooth μ).mono hcyl_orig_W₁
          killing := fun x hx a b => hpflow₁.killing.killing x (hcyl_orig_W₁ hx) a b }
      commutes_stationary := fun x hx =>
        hadm₁.periodic_flow.commutes_stationary x (hcyl_orig_W₁ hx)
      flow_smooth := fun μ =>
        (hpflow₁.flow_smooth μ).mono fun _ hp => ⟨hp.1, hcyl_orig_W₁ hp.2⟩
      flow_maps := fun θ x hx => by
        rcases hx with hxC | hxE
        · exact Or.inl (hΦ_maps_C_inner θ x hxC)
        · exact Or.inr (hΦ_pres_openErg θ x hxE)
      flow_zero := fun x hx => hpflow₁.flow_zero x (hcyl_orig_W₁ hx)
      flow_add := fun θ₁ θ₂ x hx => hpflow₁.flow_add θ₁ θ₂ x (hcyl_orig_W₁ hx)
      flow_stationary := fun θ s x hx => hpflow₁.flow_stationary θ s x (hcyl_orig_W₁ hx)
      flow_generator := fun x hx μ => hpflow₁.flow_generator x (hcyl_orig_W₁ hx) μ
      flow_period := fun x hx => hpflow₁.flow_period x (hcyl_orig_W₁ hx)
      effective_period := fun θ h0 h2pi => by
        obtain ⟨x, hx_sh, hne⟩ :=
          exists_nonfixed_in_open_sub_of_effective_flow4 S
            P.C_plus_open P.C_plus_connected (P.C_plus_sub_Q.trans S.Q_sub_Ω₃)
            (hW_sh_open.inter S.isOpen_Q) ⟨q_sh, hq_sh_mem⟩ hWsh_Q_sub_Cp
            P.periodic_C_plus_flow h0 h2pi
        have hx_Ci : x ∈ stationaryCylinder4 C_inner := ⟨hWsh_sub_W'' hx_sh.1, hx_sh.2⟩
        refine ⟨x, Or.inl hx_Ci, ?_⟩
        rw [hΦ_eq_col x (hC_inner_Cp hx_Ci) θ]
        exact hne }
  let C_slice : Set Vec3 := S.ergosurface3 \ C_inner
  have hC_slice_cpt : IsCompact C_slice := by
    let K_diff : Set Vec3 := S.closedErgoregion3 \ C_inner
    have hK_diff_cpt : IsCompact K_diff :=
      S.isCompact_closedErgoregion3_diff_open hW_col''_open (hH_Wsh.trans hWsh_sub_W'')
    let f3 : Vec3 → ℝ := fun y => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 y)
    have hf3_cont : ContinuousOn f3 S.Ω₃ := by
      have heq : f3 = fun y => S.g (spacetimePoint4 0 y) 0 0 := by
        ext y; simp [f3, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
      rw [heq]
      have hpt0 : Continuous (spacetimePoint4 0) :=
        continuous_spacetimePoint4.comp (continuous_const.prodMk continuous_id)
      exact (S.vacuum.smooth 0 0).continuousOn.comp hpt0.continuousOn
        fun y hy => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 y).mpr hy
    have hcl_sub : IsClosed (K_diff ∩ f3 ⁻¹' {(0 : ℝ)}) :=
      (hf3_cont.mono fun _ hq => S.Q_sub_Ω₃ hq.1.1).preimage_isClosed_of_isClosed
        hK_diff_cpt.isClosed isClosed_singleton
    have heq_set : C_slice = K_diff ∩ f3 ⁻¹' {(0 : ℝ)} := by
      ext q
      simp only [C_slice, K_diff, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, RotatingDegenerateVacuumExterior4.ergosurface3,
        RotatingDegenerateVacuumExterior4.closedErgoregion3, Set.mem_ofPred, f3]
      constructor
      · rintro ⟨⟨hqQ, h0⟩, hnotC⟩
        exact ⟨⟨⟨hqQ, le_of_eq h0.symm⟩, hnotC⟩, h0⟩
      · rintro ⟨⟨⟨hqQ, _⟩, hnotC⟩, h0⟩
        exact ⟨⟨hqQ, h0⟩, hnotC⟩
    rw [heq_set]
    exact hK_diff_cpt.of_isClosed_subset hcl_sub Set.inter_subset_left
  have hC_slice_Q : C_slice ⊆ S.Q := fun _ hq => hq.1.1
  have hC_slice_cl : C_slice ⊆ closure W_orig := fun q hq =>
    closure_mono Set.subset_union_right (mem_closure_openErgoregion3_of_ergosurface3 S hq.1)
  have hUQ_sub_Ω : stationaryCylinder4 S.Q ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => S.Q_sub_Ω₃ hx
  have hgQ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Q) :=
    ⟨isOpen_stationaryCylinder4 S.isOpen_Q,
     fun a b => (S.vacuum.smooth a b).mono hUQ_sub_Ω,
     fun x hx => S.vacuum.lorentzian x (hUQ_sub_Ω hx)⟩
  have hvacQ : SatisfiesEinsteinVacuum4 S.g (stationaryCylinder4 S.Q) :=
    { open_domain := isOpen_stationaryCylinder4 S.isOpen_Q
      smooth := fun a b => (S.vacuum.smooth a b).mono hUQ_sub_Ω
      lorentzian := fun x hx => S.vacuum.lorentzian x (hUQ_sub_Ω hx)
      ricci_zero := fun x hx => S.vacuum.ricci_zero x (hUQ_sub_Ω hx) }
  have hTQ : IsKillingField4 stationaryVec4 S.g (stationaryCylinder4 S.Q) :=
    ⟨fun μ => (S.stationary_killing.smooth μ).mono hUQ_sub_Ω,
     fun x hx => S.stationary_killing.killing x (hUQ_sub_Ω hx)⟩
  -- Verify `h_loc` for `compact_slice_periodic_killing_extension`
  have h_loc : ∀ q ∈ C_slice, ∃ (W_q : Set Vec3) (Z_q : VecField4),
      IsOpen W_q ∧ q ∈ W_q ∧ W_q ⊆ S.Q ∧
      IsKillingField4 Z_q S.g (stationaryCylinder4 W_q) ∧
      (∀ y ∈ W_q, ∀ t : ℝ, Z_q (spacetimePoint4 t y) = Z_q (spacetimePoint4 0 y)) ∧
      (∀ x ∈ stationaryCylinder4 (W_q ∩ W_orig), Z_q x = Z x) := by
    intro q hq
    by_cases hq_Cp : q ∈ P.C_plus
    · have hcyl_Cp : stationaryCylinder4 P.C_plus ⊆ stationaryCylinder4 W₁ :=
        fun _ hx => Or.inl hx
      exact ⟨P.C_plus, Z, P.C_plus_open, hq_Cp, P.C_plus_sub_Q,
        ⟨fun μ => (hpflow₁.killing.smooth μ).mono hcyl_Cp,
         fun x hx a b => hpflow₁.killing.killing x (hcyl_Cp hx) a b⟩,
        fun y hy t => hZ_time₁ y (Or.inl hy) t,
        fun _ _ => rfl⟩
    · have hq_not_clC : q ∉ closure C_inner := fun hcl =>
        hq_Cp (hcl_C_inner_Cp ⟨hcl, hq.1.1⟩)
      let f_neg : Vec4 → ℝ := fun y => -killingNorm4 stationaryVec4 S.g y
      have hf_neg_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_neg (stationaryCylinder4 S.Q) := by
        have heq : f_neg = fun y => -S.g y 0 0 := by
          ext y; simp [f_neg, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
        rw [heq]; exact (hgQ.smooth 0 0).neg
      have hf_neg_stat : ∀ x ∈ stationaryCylinder4 S.Q,
          dirDeriv4 f_neg x (stationaryVec4 x) = 0 := by
        intro x hx
        have hdir : dirDeriv4 f_neg x (stationaryVec4 x) = pderiv4 0 f_neg x := by
          unfold dirDeriv4 stationaryVec4
          simp [basisVec4_apply]
        rw [hdir]
        dsimp [f_neg]
        rw [pderiv4_neg 0, S.pderiv4_zero_killingNorm_stationary (hUQ_sub_Ω hx), neg_zero]
      have hp_erg : spacetimePoint4 0 q ∈ S.ergosurface :=
        ⟨(mem_stationaryCylinder4_spacetimePoint4 S.Q 0 q).mpr hq.1.1, hq.1.2⟩
      have hf_neg_conv : IsStrictlyTNullConvexAt4 S.g stationaryVec4 f_neg
          (spacetimePoint4 0 q) :=
        S.neg_killingNorm_strict_T_null_convex_on_ergosurface hp_erg
      have hsub_openErg : ∀ y ∈ S.Q,
          f_neg (spacetimePoint4 0 y) < f_neg (spacetimePoint4 0 q) →
          y ∈ S.openErgoregion3 := by
        intro y hy hlt
        dsimp [f_neg] at hlt
        rw [hq.1.2, neg_zero, neg_lt_zero] at hlt
        exact ⟨hy, hlt⟩
      have hcyl_E : stationaryCylinder4 S.openErgoregion3 ⊆ stationaryCylinder4 W₁ :=
        fun _ hx => Or.inr hx
      have hZ_kill_E : IsKillingField4 Z S.g (stationaryCylinder4 S.openErgoregion3) :=
        ⟨fun μ => (hpflow₁.killing.smooth μ).mono hcyl_E,
         fun x hx a b => hpflow₁.killing.killing x (hcyl_E hx) a b⟩
      obtain ⟨W_q_ext, Z_q, hWq_open, hq_Wq, hWq_Q, hZq_kill, hZq_time, _, hZq_ag⟩ :=
        local_killing_extension_of_strict_T_null_convex
          S.isOpen_Q S.isOpen_Q S.isOpen_openErgoregion3 Subset.rfl (fun _ hy => hy.1)
          hvacQ hTQ hq.1.1 hf_neg_cd hf_neg_stat hf_neg_conv hsub_openErg
          hZ_kill_E (fun x hx => hadm₁.periodic_flow.commutes_stationary x (hcyl_E hx))
      let W_q : Set Vec3 := W_q_ext \ closure C_inner
      have hWq_sub_ext : stationaryCylinder4 W_q ⊆ stationaryCylinder4 W_q_ext :=
        fun _ hx => hx.1
      refine ⟨W_q, Z_q, hWq_open.sdiff isClosed_closure, ⟨hq_Wq, hq_not_clC⟩,
        (fun _ hy => hWq_Q hy.1),
        ⟨fun μ => (hZq_kill.smooth μ).mono hWq_sub_ext,
         fun x hx a b => hZq_kill.killing x (hWq_sub_ext hx) a b⟩,
        (fun y hy t => hZq_time y hy.1 t),
        fun x ⟨hx_Wq, hx_orig⟩ => ?_⟩
      rcases hx_orig with hx_Ci | hx_E
      · exact False.elim (hx_Wq.2 (subset_closure hx_Ci))
      · refine hZq_ag x hx_Wq.1 ?_
        dsimp [f_neg]
        rw [hq.1.2, neg_zero, neg_lt_zero]
        have hx_Ω : spatialProj4 x ∈ S.Ω₃ := S.Q_sub_Ω₃ hx_E.1
        conv_rhs => rw [← spacetimePoint4_eta x]
        rw [S.killingNorm_stationary_spacetimePoint4_eq hx_Ω (x 0)]
        exact hx_E.2
  -- Verify `h_inv` for `compact_slice_periodic_killing_extension`
  have h_inv : ∀ (V : Set Vec3) (Z_loc : VecField4),
      IsOpen V → V ⊆ S.Q → C_slice ⊆ V →
      IsKillingField4 Z_loc S.g (stationaryCylinder4 V) →
      (∀ q ∈ V, ∀ t : ℝ, Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q)) →
      (∀ x ∈ stationaryCylinder4 (V ∩ W_orig), Z_loc x = Z x) →
      ∀ (η : ℝ → Vec3) (T : ℝ), 0 ≤ T →
        η 0 ∈ C_slice →
        (∀ s ∈ Set.Icc 0 T, η s ∈ V) →
        (∀ s ∈ Set.Icc 0 T, ∀ i : Fin 3,
          HasDerivAt (fun u => η u i) (spatialProj4 (Z_loc (spacetimePoint4 0 (η s))) i) s) →
        ∀ s ∈ Set.Icc 0 T, η s ∈ C_slice := by
    intro V Z_loc hV_open hV_Q _ hZloc_kill hZloc_time hZloc_ag η T hT hη0 hη_V hη_ode
    have hUV_open : IsOpen (stationaryCylinder4 V) := isOpen_stationaryCylinder4 hV_open
    have hp0_Zloc : ∀ x ∈ stationaryCylinder4 V, ∀ ν : Fin 4,
        pderiv4 0 (fun w => Z_loc w ν) x = 0 := by
      intro x hx ν
      have hev : (fun s : ℝ => Z_loc (x + s • basisVec4 0) ν) =ᶠ[𝓝 (0 : ℝ)]
          fun _ => Z_loc (spacetimePoint4 0 (spatialProj4 x)) ν := by
        filter_upwards with s
        have hsp : x + s • basisVec4 0 = spacetimePoint4 (x 0 + s) (spatialProj4 x) := by
          ext μ; cases μ using Fin.cases with
          | zero => simp [spacetimePoint4, basisVec4_apply]
          | succ i => simp [spacetimePoint4, spatialProj4, basisVec4_apply]
        rw [hsp, hZloc_time (spatialProj4 x) hx (x 0 + s)]
      exact pderiv4_eq_of_hasDerivAt
        ((((hZloc_kill.smooth ν).contDiffAt (hUV_open.mem_nhds hx)).of_le
          (by simp)).differentiableAt one_ne_zero)
        ((hasDerivAt_const 0 _).congr_of_eventuallyEq hev)
    -- Step A: `g(T, T)(0, η s) = 0` on `[0, T]`
    let g00_η : ℝ → ℝ := fun s => S.g (spacetimePoint4 0 (η s)) 0 0
    have hg00_hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt g00_η 0 s := by
      intro s hs
      let x_s : Vec4 := spacetimePoint4 0 (η s)
      have hxs_V : x_s ∈ stationaryCylinder4 V :=
        (mem_stationaryCylinder4_spacetimePoint4 V 0 (η s)).mpr (hη_V s hs)
      have hxs_Ω : x_s ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ (hV_Q hxs_V)
      have hg_d : DifferentiableAt ℝ (fun w => S.g w 0 0) x_s :=
        (((S.vacuum.smooth 0 0).contDiffAt
          ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hxs_Ω)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hpt_hd : ∀ μ : Fin 4,
          HasDerivAt (fun u => spacetimePoint4 0 (η u) μ)
            (spacetimePoint4 0 (spatialProj4 (Z_loc x_s)) μ) s := by
        intro μ
        cases μ using Fin.cases with
        | zero => simpa [spacetimePoint4] using hasDerivAt_const s (0 : ℝ)
        | succ i => simpa [spacetimePoint4] using hη_ode s hs i
      refine (hasDerivAt_comp_vec4_curve hg_d hpt_hd).congr_deriv ?_
      have hlie := hZloc_kill.killing x_s hxs_V 0 0
      unfold lieDerivMetric4 at hlie
      have h1 : (∑ ρ : Fin 4, S.g x_s ρ 0 * pderiv4 0 (fun w => Z_loc w ρ) x_s) = 0 :=
        Finset.sum_eq_zero fun ρ _ => by rw [hp0_Zloc x_s hxs_V ρ, mul_zero]
      have h2 : (∑ ρ : Fin 4, S.g x_s 0 ρ * pderiv4 0 (fun w => Z_loc w ρ) x_s) = 0 :=
        Finset.sum_eq_zero fun ρ _ => by rw [hp0_Zloc x_s hxs_V ρ, mul_zero]
      rw [h1, h2, add_zero, add_zero] at hlie
      have hp0_g : pderiv4 0 (fun w => S.g w 0 0) x_s = 0 := by
        have heq : (fun w => S.g w 0 0) = killingNorm4 stationaryVec4 S.g := by
          ext w; simp [killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
        rw [heq]; exact S.pderiv4_zero_killingNorm_stationary hxs_Ω
      rw [Fin.sum_univ_succ, hp0_g, mul_zero, zero_add] at hlie
      change (∑ ρ : Fin 4,
        spacetimePoint4 0 (spatialProj4 (Z_loc x_s)) ρ * pderiv4 ρ (fun w => S.g w 0 0) x_s) = 0
      rw [Fin.sum_univ_succ]
      dsimp only [spacetimePoint4, Fin.cases_zero, Fin.cases_succ, spatialProj4]
      rw [zero_mul, zero_add]
      exact hlie
    have hg00_zero : ∀ s ∈ Set.Icc 0 T, g00_η s = 0 := by
      intro s hs
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g00_η) (f' := fun _ => (0 : ℝ)) (C := 0)
        (fun u hu => (hg00_hd u hu).hasDerivWithinAt)
        (fun _ _ => by simp)
        (convex_Icc 0 T) (left_mem_Icc.mpr hT) hs
      have hg0 : g00_η 0 = 0 := by
        have h0 := hη0.1.2
        simpa [g00_η, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4] using h0
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hg0] at hmvt
      exact hmvt
    -- Step B: `η s ∉ C_inner` on `[0, T]` via backward collar orbit + `ode_unique_on_Icc`
    let Z₃_loc : VecField3 := fun q => spatialProj4 (Z_loc (spacetimePoint4 0 q))
    have hZ₃_loc_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z₃_loc V := by
      refine contDiffOn_pi.mpr fun i => ?_
      have hpt0 : ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) :=
        contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)
      exact (hZloc_kill.smooth i.succ).comp hpt0.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 V 0 q).mpr hq
    have hη_cont : ContinuousOn η (Set.Icc 0 T) :=
      continuousOn_pi.mpr fun i s hs => (hη_ode s hs i).continuousAt.continuousWithinAt
    intro s₁ hs₁
    refine ⟨⟨hV_Q (hη_V s₁ hs₁), ?_⟩, ?_⟩
    · have h0 := hg00_zero s₁ hs₁
      simpa [g00_η, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4] using h0
    · intro hs₁_Ci
      let γ_back : ℝ → Vec3 := fun u => S.spatialFlow3 (u - s₁) (η s₁)
      have hγ_back_Ci : ∀ u : ℝ, γ_back u ∈ C_inner := fun u =>
        ⟨hW_col''_flow (u - s₁) (η s₁) hs₁_Ci.1,
         S.spatialFlow3_preserves_Q_inter_collar (u - s₁) hs₁_Ci.1.1 hs₁_Ci.2⟩
      have hγ_back_cont : Continuous γ_back := by
        have hp : ContinuousOn (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2)
            ((Set.univ : Set ℝ) ×ˢ S.W_col) := S.contDiffOn_spatialFlow3_vec.continuousOn
        exact hp.comp_continuous ((continuous_id.sub continuous_const).prodMk continuous_const)
          fun _ => ⟨trivial, hs₁_Ci.1.1⟩
      have hγ_back_ode : ∀ u : ℝ, γ_back u ∈ V →
          ∀ i : Fin 3, HasDerivAt (fun r => γ_back r i) (Z₃_loc (γ_back u) i) u := by
        intro u hu_V i
        have hx1_col : spacetimePoint4 0 (η s₁) ∈ stationaryCylinder4 S.W_col :=
          (mem_stationaryCylinder4_spacetimePoint4 S.W_col 0 (η s₁)).mpr hs₁_Ci.1.1
        have hhd4 := S.periodic_collar_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow
          (isOpen_stationaryCylinder4 S.W_col_open) hx1_col (u - s₁) i.succ
        have hcomp := hhd4.comp u ((hasDerivAt_id u).sub_const s₁)
        rw [mul_one] at hcomp
        refine hcomp.congr_deriv ?_
        let y_u : Vec4 := S.Φ_col (u - s₁) (spacetimePoint4 0 (η s₁))
        have hsp_yu : spatialProj4 y_u = γ_back u := rfl
        have hZcol_time :=
          IsPeriodicKillingFlow4.time_indep S.periodic_collar_flow.toIsPeriodicKillingFlow4
        have hZcol_eq : S.Z_col y_u = S.Z_col (spacetimePoint4 0 (γ_back u)) := by
          conv_lhs => rw [← spacetimePoint4_eta y_u]
          rw [hsp_yu]
          exact hZcol_time (γ_back u) (hγ_back_Ci u).1.1 (y_u 0)
        have hpt_inter : spacetimePoint4 0 (γ_back u) ∈
            stationaryCylinder4 (V ∩ W_orig) :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr ⟨hu_V, Or.inl (hγ_back_Ci u)⟩
        have hpt_Cp : spacetimePoint4 0 (γ_back u) ∈ stationaryCylinder4 P.C_plus :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hC_inner_Cp (hγ_back_Ci u))
        have hZ_eq : S.Z_col (spacetimePoint4 0 (γ_back u)) =
            Z_loc (spacetimePoint4 0 (γ_back u)) := by
          rw [← hadm₁.agrees_on_C_plus _ hpt_Cp, ← hZloc_ag _ hpt_inter]
        show S.Z_col y_u i.succ = Z_loc (spacetimePoint4 0 (γ_back u)) i.succ
        rw [hZcol_eq, hZ_eq]
      let A_eq : Set ℝ := {s ∈ Set.Icc 0 s₁ | ∀ u ∈ Set.Icc s s₁, η u = γ_back u}
      have hs₁_A : s₁ ∈ A_eq := by
        refine ⟨⟨hs₁.1, le_rfl⟩, fun u hu => ?_⟩
        have hus : u = s₁ := le_antisymm hu.2 hu.1
        subst hus
        dsimp [γ_back]
        rw [sub_self, S.spatialFlow3_zero hs₁_Ci.1.1]
      have hA_bdd : BddBelow A_eq := ⟨0, fun _ hs => hs.1.1⟩
      let s_star : ℝ := sInf A_eq
      have hs_star_Icc : s_star ∈ Set.Icc 0 s₁ :=
        ⟨le_csInf ⟨s₁, hs₁_A⟩ fun _ hs => hs.1.1, csInf_le hA_bdd hs₁_A⟩
      have hs_star_A : s_star ∈ A_eq := by
        refine ⟨hs_star_Icc, fun u hu => ?_⟩
        rcases lt_or_eq_of_le hu.1 with hgt | heq_u
        · obtain ⟨s', hs'_A, hs'_lt⟩ := (csInf_lt_iff hA_bdd ⟨s₁, hs₁_A⟩).mp hgt
          exact hs'_A.2 u ⟨le_of_lt hs'_lt, hu.2⟩
        · rw [← heq_u]
          rcases eq_or_lt_of_le hs_star_Icc.2 with heq_s₁ | hlt_s₁
          · rw [heq_s₁]
            exact hs₁_A.2 s₁ ⟨le_rfl, le_rfl⟩
          · have hsub_Ioo : ∀ r ∈ Set.Ioo s_star s₁, η r = γ_back r := by
              intro r hr
              obtain ⟨s', hs'_A, hs'_lt⟩ := (csInf_lt_iff hA_bdd ⟨s₁, hs₁_A⟩).mp hr.1
              exact hs'_A.2 r ⟨le_of_lt hs'_lt, le_of_lt hr.2⟩
            ext i
            have hmem_cl : s_star ∈ closure (Set.Ioo s_star s₁) := by
              rw [closure_Ioo (ne_of_lt hlt_s₁)]
              exact ⟨le_rfl, le_of_lt hlt_s₁⟩
            have hη_ca : ContinuousWithinAt (fun r => η r i) (Set.Icc 0 T) s_star :=
              ((continuous_apply i).comp_continuousOn hη_cont) s_star
                ⟨hs_star_Icc.1, le_trans hs_star_Icc.2 hs₁.2⟩
            have hIoo_sub : Set.Ioo s_star s₁ ⊆ Set.Icc 0 T :=
              fun r hr => ⟨le_trans hs_star_Icc.1 (le_of_lt hr.1),
                le_trans (le_of_lt hr.2) hs₁.2⟩
            have ht1 : Filter.Tendsto (fun r => η r i) (𝓝[Set.Ioo s_star s₁] s_star)
                (𝓝 (η s_star i)) :=
              hη_ca.mono hIoo_sub
            have ht2 : Filter.Tendsto (fun r => η r i) (𝓝[Set.Ioo s_star s₁] s_star)
                (𝓝 (γ_back s_star i)) := by
              refine (((continuous_apply i).comp hγ_back_cont).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds).congr' ?_
              filter_upwards [self_mem_nhdsWithin] with r hr
              exact (congr_fun (hsub_Ioo r hr) i).symm
            have : (𝓝[Set.Ioo s_star s₁] s_star).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
            exact tendsto_nhds_unique ht1 ht2
      have hs_star_zero : s_star = 0 := by
        by_contra hne0
        have hs_pos : 0 < s_star := lt_of_le_of_ne hs_star_Icc.1 (Ne.symm hne0)
        have hγ_s_V : γ_back s_star ∈ V := by
          rw [← hs_star_A.2 s_star ⟨le_rfl, hs_star_Icc.2⟩]
          exact hη_V s_star ⟨hs_star_Icc.1, le_trans hs_star_Icc.2 hs₁.2⟩
        obtain ⟨r_b, hr_b_pos, hball_γ⟩ :=
          Metric.isOpen_iff.mp (hV_open.preimage hγ_back_cont) s_star hγ_s_V
        let δ : ℝ := min (s_star / 2) (r_b / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hs_pos) (half_pos hr_b_pos)
        have hsub_T : Set.Icc (s_star - δ) s_star ⊆ Set.Icc 0 T := by
          intro u hu
          have : δ ≤ s_star / 2 := min_le_left _ _
          exact ⟨by linarith [hu.1], le_trans hu.2 (le_trans hs_star_Icc.2 hs₁.2)⟩
        have hγ_in_V : ∀ u ∈ Set.Icc (s_star - δ) s_star, γ_back u ∈ V := by
          intro u hu
          apply hball_γ
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]
          have : δ ≤ r_b / 2 := min_le_right _ _
          linarith [hu.1]
        have huniq := ode_unique_on_Icc (U := V) (F := Z₃_loc) hV_open
          (hZ₃_loc_cd.of_le (by simp))
          (t₀ := s_star) ⟨by linarith, le_rfl⟩
          (fun u hu => hη_V u (hsub_T hu))
          hγ_in_V
          (fun u hu => hη_ode u (hsub_T hu))
          (fun u hu => hγ_back_ode u (hγ_in_V u hu))
          (hs_star_A.2 s_star ⟨le_rfl, hs_star_Icc.2⟩)
        have hprev_A : s_star - δ ∈ A_eq := by
          have : δ ≤ s_star / 2 := min_le_left _ _
          refine ⟨⟨by linarith, by linarith [hs_star_Icc.2]⟩, fun u hu => ?_⟩
          rcases le_or_gt u s_star with hle | hgt
          · exact huniq u ⟨hu.1, hle⟩
          · exact hs_star_A.2 u ⟨le_of_lt hgt, hu.2⟩
        have hle := csInf_le hA_bdd hprev_A
        linarith
      have hη0_eq : η 0 = γ_back 0 := by
        have hA0 : (0 : ℝ) ∈ A_eq := hs_star_zero ▸ hs_star_A
        exact hA0.2 0 ⟨le_rfl, hs₁.1⟩
      exact hη0.2 (hη0_eq ▸ hγ_back_Ci 0)
  obtain ⟨W_tube, Z_2, Φ_2, hW_tube_open, hC_slice_tube, hW_tube_Q, hflow_2,
    _, hag_orig, _, _⟩ :=
    compact_slice_periodic_killing_extension
      S.isOpen_Q hW_orig_open hW_orig_Q S.isOpen_Q Subset.rfl
      hC_slice_cpt hC_slice_Q hC_slice_cl hgQ hflow_orig h_loc h_inv
  -- 5. Connected component `W_ext := connectedComponentIn (W_orig ∪ W_tube) q_sh` and `W_col' := W_shell`
  let W_2 : Set Vec3 := W_orig ∪ W_tube
  have hW_2_open : IsOpen W_2 := hW_orig_open.union hW_tube_open
  have hW_2_Q : W_2 ⊆ S.Q := Set.union_subset hW_orig_Q hW_tube_Q
  have hq_sh_Ci : q_sh ∈ C_inner := ⟨hWsh_sub_W'' hq_sh_mem.1, hq_sh_mem.2⟩
  have hq_sh_W2 : q_sh ∈ W_2 := Or.inl (Or.inl hq_sh_Ci)
  let W_ext : Set Vec3 := connectedComponentIn W_2 q_sh
  have hW_ext_open : IsOpen W_ext := hW_2_open.connectedComponentIn
  have hW_ext_conn : IsConnected W_ext :=
    ⟨⟨q_sh, mem_connectedComponentIn hq_sh_W2⟩, isPreconnected_connectedComponentIn⟩
  have hW_ext_sub_W2 : W_ext ⊆ W_2 := connectedComponentIn_subset W_2 q_sh
  have hW_ext_sub_Q : W_ext ⊆ S.Q := hW_ext_sub_W2.trans hW_2_Q
  have hWsh_Q_sub_ext : W_shell ∩ S.Q ⊆ W_ext :=
    hWsh_Q_conn.isPreconnected.subset_connectedComponentIn hq_sh_mem
      (fun _ hq => Or.inl (Or.inl ⟨hWsh_sub_W'' hq.1, hq.2⟩))
  have hKpaths_sub_ext : K_paths ⊆ W_ext :=
    hK_paths_pre.subset_connectedComponentIn (Or.inl (Or.inl (Or.inl rfl)))
      (fun q hq => Or.inl (Or.inl ⟨hKpaths_sub_W'' hq, hK_paths_Cp hq |> P.C_plus_sub_Q⟩))
  have hopenErg_sub_ext : S.openErgoregion3 ⊆ W_ext := by
    intro y hy
    by_cases hy_sh : y ∈ W_shell ∩ S.Q
    · exact hWsh_Q_sub_ext hy_sh
    · have hy_K : y ∈ K_erg := ⟨⟨hy.1, le_of_lt hy.2⟩, hy_sh⟩
      obtain ⟨i, hi_F, hy_Vi⟩ := Set.mem_iUnion₂.mp (hF_cov_sub hy_K)
      have hw_ext : w_cov i ∈ connectedComponentIn W_2 q_sh :=
        hKpaths_sub_ext (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi_F, ⟨1, (γ_w i).target⟩⟩))
      have hcc_sub_W2 : connectedComponentIn S.openErgoregion3 (y_cov i) ⊆ W_2 :=
        (connectedComponentIn_subset S.openErgoregion3 (y_cov i)).trans
          (Set.subset_union_right.trans Set.subset_union_left)
      show y ∈ connectedComponentIn W_2 q_sh
      rw [connectedComponentIn_eq hw_ext]
      have hy_cc : y ∈ connectedComponentIn S.openErgoregion3 (y_cov i) :=
        (hV_cov_pre i).subset_connectedComponentIn (hy_cov_mem i) Set.inter_subset_right ⟨hy_Vi, hy⟩
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (hw_cov_comp i) hcc_sub_W2 hy_cc
  have hclErg3_sub_ext : S.closedErgoregion3 ⊆ W_ext := by
    intro q hq
    rcases eq_or_lt_of_le hq.2 with h0 | hpos
    · have hq_W2 : q ∈ W_2 := by
        by_cases hCi : q ∈ C_inner
        · exact Or.inl (Or.inl hCi)
        · exact Or.inr (hC_slice_tube ⟨⟨hq.1, h0.symm⟩, hCi⟩)
      obtain ⟨r_q, hr_q_pos, hball_q⟩ := Metric.isOpen_iff.mp hW_2_open q hq_W2
      have hcl_E : q ∈ closure S.openErgoregion3 :=
        mem_closure_openErgoregion3_of_ergosurface3 S ⟨hq.1, h0.symm⟩
      obtain ⟨y, hy_E, hdist_y⟩ := Metric.mem_closure_iff.mp hcl_E r_q hr_q_pos
      have hy_ball : y ∈ Metric.ball q r_q := by rw [Metric.mem_ball, dist_comm]; exact hdist_y
      have hy_ext : y ∈ connectedComponentIn W_2 q_sh := hopenErg_sub_ext hy_E
      show q ∈ connectedComponentIn W_2 q_sh
      rw [connectedComponentIn_eq hy_ext]
      exact (convex_ball q r_q).isPreconnected.subset_connectedComponentIn
        hy_ball hball_q (Metric.mem_ball_self hr_q_pos)
    · exact hopenErg_sub_ext ⟨hq.1, hpos⟩
  have hclErg4_sub_ext : S.closedErgoregion ⊆ stationaryCylinder4 W_ext := by
    intro x ⟨hx_E, hx_nn⟩
    apply hclErg3_sub_ext
    refine ⟨hx_E, ?_⟩
    rw [← S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hx_E) (x 0), spacetimePoint4_eta]
    exact hx_nn
  -- `Φ_2`-invariance of `stationaryCylinder4 W_ext` via connected orbit images in `W_2`
  have hΦ2_maps_ext : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_ext,
      Φ_2 θ x ∈ stationaryCylinder4 W_ext := by
    intro θ x hx
    have hx_W2 : x ∈ stationaryCylinder4 W_2 := hW_ext_sub_W2 hx
    let orb3 : ℝ → Vec3 := fun s => spatialProj4 (Φ_2 s x)
    have horb3_cont : Continuous orb3 := by
      refine continuous_pi fun i => ?_
      have hcd := hflow_2.flow_smooth i.succ
      exact (hcd.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun s => ⟨trivial, hx_W2⟩)
    have horb3_W2 : ∀ s : ℝ, orb3 s ∈ W_2 := fun s => hflow_2.flow_maps s x hx_W2
    have h0_eq : orb3 0 = spatialProj4 x := by
      dsimp [orb3]; rw [hflow_2.flow_zero x hx_W2]
    let I_seg : Set ℝ := Set.uIcc 0 θ
    have hpre_img : IsPreconnected (orb3 '' I_seg) :=
      isPreconnected_uIcc.image orb3 horb3_cont.continuousOn
    have hx_cc : spatialProj4 x ∈ connectedComponentIn W_2 q_sh := hx
    show spatialProj4 (Φ_2 θ x) ∈ connectedComponentIn W_2 q_sh
    rw [connectedComponentIn_eq hx_cc]
    exact hpre_img.subset_connectedComponentIn
      ⟨0, Set.left_mem_uIcc, h0_eq⟩
      (by rintro _ ⟨s, _, rfl⟩; exact horb3_W2 s)
      ⟨θ, Set.right_mem_uIcc, rfl⟩
  have hcyl_ext_W2 : stationaryCylinder4 W_ext ⊆ stationaryCylinder4 W_2 :=
    fun _ hx => hW_ext_sub_W2 hx
  have hflow_ext : IsEffectivePeriodicKillingFlow4 Z_2 Φ_2 S.g (stationaryCylinder4 W_ext) :=
    { killing :=
        { smooth := fun μ => (hflow_2.killing.smooth μ).mono hcyl_ext_W2
          killing := fun x hx a b => hflow_2.killing.killing x (hcyl_ext_W2 hx) a b }
      commutes_stationary := fun x hx => hflow_2.commutes_stationary x (hcyl_ext_W2 hx)
      flow_smooth := fun μ => (hflow_2.flow_smooth μ).mono fun _ hp => ⟨hp.1, hcyl_ext_W2 hp.2⟩
      flow_maps := hΦ2_maps_ext
      flow_zero := fun x hx => hflow_2.flow_zero x (hcyl_ext_W2 hx)
      flow_add := fun θ₁ θ₂ x hx => hflow_2.flow_add θ₁ θ₂ x (hcyl_ext_W2 hx)
      flow_stationary := fun θ s x hx => hflow_2.flow_stationary θ s x (hcyl_ext_W2 hx)
      flow_generator := fun x hx μ => hflow_2.flow_generator x (hcyl_ext_W2 hx) μ
      flow_period := fun x hx => hflow_2.flow_period x (hcyl_ext_W2 hx)
      effective_period := fun θ h0 h2pi => by
        obtain ⟨x, hx_sh, hne⟩ :=
          exists_nonfixed_in_open_sub_of_effective_flow4 S
            P.C_plus_open P.C_plus_connected (P.C_plus_sub_Q.trans S.Q_sub_Ω₃)
            (hW_sh_open.inter S.isOpen_Q) ⟨q_sh, hq_sh_mem⟩ hWsh_Q_sub_Cp
            P.periodic_C_plus_flow h0 h2pi
        have hx_ext : x ∈ stationaryCylinder4 W_ext := hWsh_Q_sub_ext hx_sh
        have hx_orig : x ∈ stationaryCylinder4 W_orig :=
          Or.inl ⟨hWsh_sub_W'' hx_sh.1, hx_sh.2⟩
        refine ⟨x, hx_ext, ?_⟩
        rw [(hag_orig x hx_orig).2 θ, hΦ_eq_col x (hWsh_Q_sub_Cp hx_sh) θ]
        exact hne }
  have hag_Wsh : ∀ x ∈ stationaryCylinder4 (W_shell ∩ S.Q), Z_2 x = S.Z_col x := by
    intro x hx
    have hx_orig : x ∈ stationaryCylinder4 W_orig := Or.inl ⟨hWsh_sub_W'' hx.1, hx.2⟩
    rw [(hag_orig x hx_orig).1]
    exact hadm₁.agrees_on_C_plus x (hWsh_Q_sub_Cp hx)
  -- Circularity, `Z_2 · ω^T = 0`, open-ergoregion positivity, and everywhere locally timelike Killing
  have hx_ax_ext : x_ax ∈ stationaryCylinder4 W_ext :=
    hKpaths_sub_ext (Or.inl (Or.inl (Or.inr ⟨1, γ_ax.target⟩)))
  have hx_ax_orig : x_ax ∈ stationaryCylinder4 W_orig :=
    Or.inl ⟨hKpaths_sub_W'' (Or.inl (Or.inl (Or.inr ⟨1, γ_ax.target⟩))), P.C_plus_sub_Q hx_ax_Cp⟩
  have hZ2_ax : Z_2 x_ax = 0 := by
    rw [(hag_orig x_ax hx_ax_orig).1, hadm₁.agrees_on_C_plus x_ax hx_ax_Cp, hZcol_ax]
  obtain ⟨hcirc_ext, hZ2_ω⟩ :=
    papapetrou_circularity_of_zero_point S
      (isOpen_stationaryCylinder4 hW_ext_open)
      (isConnected_stationaryCylinder4 hW_ext_conn).isPreconnected
      (fun _ hx => S.Q_sub_Ω₃ (hW_ext_sub_Q hx))
      hflow_ext.killing hflow_ext.commutes_stationary hx_ax_ext hZ2_ax
  have hx_pos_ext : x_pos ∈ stationaryCylinder4 W_ext :=
    hKpaths_sub_ext (Or.inl (Or.inr ⟨1, γ_pos.target⟩))
  have hx_pos_orig : x_pos ∈ stationaryCylinder4 W_orig :=
    Or.inl ⟨hKpaths_sub_W'' (Or.inl (Or.inr ⟨1, γ_pos.target⟩)), P.C_plus_sub_Q hx_pos_Cp⟩
  have hZ2_xpos : Z_2 x_pos = S.Z_col x_pos := by
    rw [(hag_orig x_pos hx_pos_orig).1, hadm₁.agrees_on_C_plus x_pos hx_pos_Cp]
  have horb_pos_ext : 0 < orbitAreaInvariant4 stationaryVec4 Z_2 S.g x_pos := by
    unfold orbitAreaInvariant4 killingNorm4 at horb_pos_col ⊢
    rw [hZ2_xpos]
    exact horb_pos_col
  have hopen_erg_props : ∀ x ∈ S.openErgoregion,
      0 < killingNorm4 Z_2 S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z_2 S.g x ∧
      Z_2 x ≠ 0 := by
    intro x ⟨hx_E, hx_pos_kn⟩
    have hx_E3 : x ∈ stationaryCylinder4 S.openErgoregion3 := by
      refine ⟨hx_E, ?_⟩
      rw [← S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hx_E) (x 0),
          spacetimePoint4_eta]
      exact hx_pos_kn
    have hZ2_eq : Z_2 x = Z x := (hag_orig x (Or.inr hx_E3)).1
    have hx_W₁ : x ∈ stationaryCylinder4 W₁ := Or.inr hx_E3
    have hnz : Z x ≠ 0 := hZ_nz₁ x hx_W₁ hx_pos_kn
    have hsp : 0 < killingNorm4 Z S.g x := hZ_space₁ x hx_W₁ hnz
    have horb : 0 < orbitAreaInvariant4 stationaryVec4 Z S.g x := hZ_orb₁ x hx_W₁ hnz
    refine ⟨?_, ?_, by rwa [hZ2_eq]⟩
    · unfold killingNorm4 at hsp ⊢; rwa [hZ2_eq]
    · unfold orbitAreaInvariant4 killingNorm4 at horb ⊢; rwa [hZ2_eq]
  have hZ2_time : ∀ q ∈ W_ext, ∀ t : ℝ,
      Z_2 (spacetimePoint4 t q) = Z_2 (spacetimePoint4 0 q) :=
    IsPeriodicKillingFlow4.time_indep hflow_ext.toIsPeriodicKillingFlow4
  have hloc_timelike :=
    locally_timelike_killing_of_ergoregion_ext4 S
      hW_ext_open hW_ext_conn hW_ext_sub_Q hclErg4_sub_ext
      hflow_ext.killing hZ2_time hZ2_ω ⟨x_pos, hx_pos_ext, horb_pos_ext⟩ hopen_erg_props
  exact ⟨{
    W_col' := W_shell
    W_ext := W_ext
    Z := Z_2
    Φ := Φ_2
    W_col'_open := hW_sh_open
    W_col'_sub := fun q hq => P.W_col'_sub (hcl_Wsh_sub (subset_closure hq))
    horizon_sub_W_col' := hH_Wsh
    W_ext_open := hW_ext_open
    W_ext_connected := hW_ext_conn
    W_ext_sub_Q := hW_ext_sub_Q
    collar_sub_ext := hWsh_Q_sub_ext
    closed_ergoregion_sub_ext := hclErg4_sub_ext
    periodic_flow := hflow_ext
    agrees_on_collar := hag_Wsh
    circularity := hcirc_ext
    spacelike_and_orbit_area_pos_on_open_ergoregion := hopen_erg_props
    everywhere_locally_timelike_killing := hloc_timelike
  }⟩

end TruthMines.DegenerateErgoregionKillingExtension
