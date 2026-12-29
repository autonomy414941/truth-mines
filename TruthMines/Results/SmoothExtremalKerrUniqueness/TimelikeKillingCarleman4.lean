module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.CoupledFlowbox4

/-!
# Finite-Dimensional `ad_{K_p}` Companion-Matrix Carleman Continuation Across Timelike-Killing Domains

Establishes pure-`C^∞` (non-analytic) local Euclidean-ball Killing continuation across the entire
exterior domain `S₀.Q = G.W_ext ∪ outerTimelikeRegion3 S₀`, without invoking Müller zum Hagen's
harmonic-coordinate real-analyticity theorem:

1. **Smooth Matrix Exponential & Constant-Coefficient ODE Flow (`expMatFin`)**:
   Provides `expMatFin C_mat t = exp (t • C_mat)` on `Matrix (Fin m) (Fin m) ℝ` with `C^∞`
   entrywise smoothness, group law, and derivative `∂_t (expMatFin C_mat t) = C_mat * expMatFin C_mat t`.
2. **Coupled `|∂₀ G_i| ≤ C_p0 ∑_l |G_l|` Wave–Transport Carleman Uniqueness
   (`coupled_wave_transport_carleman_vanish4`)**:
   Extends the pointwise and integrated wave–transport Carleman estimate from `[T, Z] = 0`
   (`∂₀ G_i = 0`) to finite-dimensional coupled systems (`|∂₀ G_i| ≤ C_p0 ∑_l |G_l|`), observing
   that the `∂₀` contribution to `4 A_T (∂₀ ψ_i)²` produces only a `lam`-independent `O(1) * S_ψ`
   term absorbed directly into `7 * lam² * S_ψ`.
3. **4D Transverse Geodesic `m`-Coupled Killing Continuation
   (`local_coupled_killing_extension_of_strict_T_null_convex4`,
   `timelike_coupled_concentric_ball_killing_extension4`)**:
   Integrates the 4D transverse geodesic time shift `t_geod(y, s)` so `γ_4(t₀, y, τ) =
   (t₀ + t_geod(y, τ), q_box(y, τ))` is a full 4D affine geodesic with velocity `L_all`, propagates
   an `m`-tuple of Killing fields satisfying `∂₀ Z_a = ∑_b C_{a,b} Z_b` via `expMatFin C_mat`,
   verifies the 4D Ionescu–Klainerman Lemmas 2.6–2.8 wave–transport system, and extends the tuple
   across concentric Euclidean balls wherever `g(∂₀, ∂₀) < 0`.
4. **Finite-Dimensional `∂₀`-Companion Reduction & `K_p`-Adapted Flowbox Extension on `G.W_ext`
   (`exists_companion_killing_tuple_of_box_killing4`, `exterior_local_killing_ball_extension4`)**:
   Uses `20`-dimensionality of the Killing jet `(X(p₁), D_α X_β(p₁))` (`killing_eq_on_connected_of_jet_eq`)
   to extract a real minimal `∂₀`-polynomial (`1 ≤ m ≤ 20`, handling complex and repeated Jordan
   eigenvalues over `ℝ` without diagonalization) in `K_p`-adapted coordinates
   `F(s, u) = stationaryFlow4 s (G.Φ (c_p * s) (-ϑ(0, u), u))` (`K_p = T + c_p • G.Z` timelike),
   yielding arbitrary-subball `[T, Z] = 0` Killing extension around every point of `S₀.Q`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

set_option backward.isDefEq.respectTransparency false

/-- **Local Coupled Killing Extension Across a Strictly `T`-Null Convex Hypersurface**:
given a smooth stationary 4D Einstein-vacuum spacetime `(stationaryCylinder4 W_amb, g, T = ∂₀)`,
a `T`-invariant smooth boundary function `f` strictly `T`-null convex at `(0, q₀)`, and an `m`-tuple
of Killing vector fields `Z_neg : Fin m → VecField4` on `stationaryCylinder4 W_neg`
(`{f < f(0, q₀)} ⊆ W_neg`) satisfying `[T, Z_neg a] = ∑_b C_mat a b • Z_neg b`, there exist an open
neighborhood `W_ext ⊆ V_f` of `q₀` and a smooth `m`-tuple of Killing vector fields
`Z_ext : Fin m → VecField4` on `stationaryCylinder4 W_ext` satisfying
`[T, Z_ext a] = ∑_b C_mat a b • Z_ext b` and agreeing with `Z_neg` on `{f < f(0, q₀)}`. -/
theorem local_coupled_killing_extension_of_strict_T_null_convex4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {W_amb V_f W_neg : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_neg : IsOpen W_neg)
    (hV_f_sub : V_f ⊆ W_amb) (hW_neg_sub : W_neg ⊆ V_f)
    {g : Sym2Field4}
    (hg_vac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_convex : IsStrictlyTNullConvexAt4 g stationaryVec4 f (spacetimePoint4 0 q₀))
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg : Fin m → VecField4}
    (hZ_kill : ∀ a : Fin m, IsKillingField4 (Z_neg a) g (stationaryCylinder4 W_neg))
    (hZ_comm : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_neg, ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z_neg a) x μ = ∑ b : Fin m, C_mat a b * Z_neg b x μ) :
    ∃ (W_ext : Set Vec3) (Z_ext : Fin m → VecField4),
      IsOpen W_ext ∧ q₀ ∈ W_ext ∧ W_ext ⊆ V_f ∧
      (∀ a : Fin m, IsKillingField4 (Z_ext a) g (stationaryCylinder4 W_ext)) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_ext, ∀ μ : Fin 4,
        lieBracket4 stationaryVec4 (Z_ext a) x μ = ∑ b : Fin m, C_mat a b * Z_ext b x μ) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_ext,
        f x < f (spacetimePoint4 0 q₀) → Z_ext a x = Z_neg a x) := by
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  obtain ⟨W_loc, L, Z_ext, ω_skew, hW_loc, hq₀_loc, hW_loc_sub,
      hL_cd, hZ_cd, hω_cd, hL_time, hZ_eqv, hω_eqv, hL_geod,
      hZ_agree, hω_agree, hω_skew, hZ_jacobi, hω_transport, htransport_zero, hLf_pos⟩ :=
    exists_coupled_flowbox_candidates4 C_mat hW_amb hV_f hW_neg hV_f_sub hW_neg_sub
      hg hT_kill hq₀ hf_cd hf_stat hf_convex.2.1 hsub_neg hZ_kill hZ_comm
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hW_loc_amb : W_loc ⊆ W_amb := hW_loc_sub.trans hV_f_sub
  have hU_sub_amb : U_loc ⊆ stationaryCylinder4 W_amb := stationaryCylinder4_mono hW_loc_amb
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc, fun μ ν => (hg.smooth μ ν).mono hU_sub_amb,
     fun x hx => hg.lorentzian x (hU_sub_amb hx)⟩
  have hg_vac_loc : SatisfiesEinsteinVacuum4 g U_loc :=
    ⟨hg_loc, fun x hx => hg_vac.ricci_zero x (hU_sub_amb hx)⟩
  have hdet_loc : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  let G_all : (Fin m × ikWaveIdx4) → Vec4 → ℝ :=
    fun p => ikWaveField4 g (Z_ext p.1) (ω_skew p.1) p.2
  let H_all : (Fin m × ikTransIdx4) → Vec4 → ℝ :=
    fun p => ikTransField4 g L (Z_ext p.1) (ω_skew p.1) p.2
  have hπ_cd : ∀ (a : Fin m) (p q : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 (Z_ext a) g y p q) U_loc := by
    intro a p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd a ρ).mul
      (contDiffOn_pderiv4_top ρ hU_loc (hg_loc.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth ρ q).mul
        (contDiffOn_pderiv4_top p hU_loc (hZ_cd a ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth p ρ).mul
        (contDiffOn_pderiv4_top q hU_loc (hZ_cd a ρ)))
  have hB_cd : ∀ (a : Fin m) (γ : Fin 2 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g (Z_ext a) (ω_skew a) y γ) U_loc :=
    fun a γ => contDiffOn_const.mul ((hπ_cd a (γ 0) (γ 1)).add (hω_cd a (γ 0) (γ 1)))
  have hBdot_cd : ∀ (a : Fin m) (γ : Fin 2 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikBdot4 g L (Z_ext a) (ω_skew a) y γ) U_loc := by
    intro a γ; unfold ikBdot4
    have hDB := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (hB_cd a)
    exact ContDiffOn.sum fun ρ _ => (hL_cd ρ).mul (hDB _)
  have hP_cd : ∀ (a : Fin m) (γ : Fin 3 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g (Z_ext a) (ω_skew a) y γ) U_loc := by
    intro a γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2)
      (fun δ => hπ_cd a (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2)
      (fun δ => hω_cd a (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  have hW_cd : ∀ (a : Fin m) (γ : Fin 4 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikW4 g (Z_ext a) (ω_skew a) y γ) U_loc := by
    intro a γ; unfold ikW4 boxProdR4
    have hRl := fun u v w z => contDiffOn_riemannLow4 hU_loc hg_loc.smooth hdet_loc u v w z
    have hR_cd : ∀ δ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemannTensor04 g y δ) U_loc :=
      fun δ => hRl (δ 0) (δ 1) (δ 2) (δ 3)
    have hgi_cd := fun p q => contDiffOn_matrix_inv_entry4 hU_loc hg_loc.smooth hdet_loc p q
    have hLR : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 (Z_ext a) 4 (riemannTensor04 g) y γ) U_loc := by
      unfold lieDeriv04
      exact (ContDiffOn.sum fun σ _ => (hZ_cd a σ).mul
        (contDiffOn_pderiv4_top σ hU_loc (hR_cd γ))).add
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
          (contDiffOn_pderiv4_top (γ j) hU_loc (hZ_cd a ρ)).mul (hR_cd _))
    refine hLR.sub (ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => (hgi_cd σ τ).mul ?_)
    exact ((((hB_cd a _).mul (hRl _ _ _ _)).add ((hB_cd a _).mul (hRl _ _ _ _))).add
           ((hB_cd a _).mul (hRl _ _ _ _))).add ((hB_cd a _).mul (hRl _ _ _ _))
  have hG_cd : ∀ p : Fin m × ikWaveIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (G_all p) U_loc :=
    fun ⟨a, i⟩ => hW_cd a ![i.1, i.2.1, i.2.2.1, i.2.2.2]
  have hbase_cd : ∀ (a : Fin m) (b : ikBaseTransIdx4),
      ContDiffOn ℝ (⊤ : ℕ∞) (ikBaseTransField4 g L (Z_ext a) (ω_skew a) b) U_loc := by
    intro a b; rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_cd a ![u, v]
    · exact hBdot_cd a ![u, v]
    · exact hP_cd a ![u, v, w]
  have hH_cd : ∀ p : Fin m × ikTransIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (H_all p) U_loc := by
    rintro ⟨a, ⟨b, o⟩⟩; cases o with
    | none => exact hbase_cd a b
    | some μ => exact contDiffOn_pderiv4_top μ hU_loc (hbase_cd a b)
  obtain ⟨hG_eqv, hH_eqv⟩ :=
    isExpEquivariant_ikWave_and_ikTrans hW_amb hW_loc hW_loc_amb hg hT_kill
      hL_cd hL_time hZ_cd hω_cd hZ_eqv hω_eqv
  -- `∂₀` linear coupling bound `|pderiv4 0 (G_all p) x| ≤ C_p0 * ∑_q |G_all q x|`
  let C_p0 : ℝ := ∑ a : Fin m, ∑ b : Fin m, |C_mat a b|
  have hC_p0_nn : 0 ≤ C_p0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hG_p0_bound : ∀ p : Fin m × ikWaveIdx4, ∀ x ∈ U_loc,
      |pderiv4 0 (G_all p) x| ≤ C_p0 * ∑ q : Fin m × ikWaveIdx4, |G_all q x| := by
    rintro ⟨a, i⟩ x hx
    have hp0 := (hG_eqv i).pderiv4_zero_eq hW_loc
      (fun b => (hG_cd (b, i)).differentiableOn (by simp)) hx a
    dsimp [G_all] at hp0 ⊢
    rw [hp0]
    calc |∑ b : Fin m, C_mat a b * ikWaveField4 g (Z_ext b) (ω_skew b) i x|
        ≤ ∑ b : Fin m, |C_mat a b| * |ikWaveField4 g (Z_ext b) (ω_skew b) i x| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ => by rw [abs_mul])
      _ ≤ ∑ b : Fin m, C_p0 * |ikWaveField4 g (Z_ext b) (ω_skew b) i x| := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 : |C_mat a b| ≤ ∑ c : Fin m, |C_mat a c| :=
            Finset.single_le_sum (f := fun c : Fin m => |C_mat a c|)
              (fun c _ => abs_nonneg _) (Finset.mem_univ b)
          have h2 : (∑ c : Fin m, |C_mat a c|) ≤ C_p0 :=
            Finset.single_le_sum (f := fun a' : Fin m => ∑ c : Fin m, |C_mat a' c|)
              (fun a' _ => Finset.sum_nonneg fun c _ => abs_nonneg _)
              (Finset.mem_univ a)
          exact h1.trans h2
      _ = C_p0 * ∑ b : Fin m, |ikWaveField4 g (Z_ext b) (ω_skew b) i x| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_p0 * ∑ q : Fin m × ikWaveIdx4, |G_all q x| := by
          refine mul_le_mul_of_nonneg_left ?_ hC_p0_nn
          rw [Fintype.sum_prod_type_right]
          exact Finset.single_le_sum
            (f := fun l : ikWaveIdx4 => ∑ b : Fin m, |G_all (b, l) x|)
            (fun l _ => Finset.sum_nonneg fun b _ => abs_nonneg _)
            (Finset.mem_univ i)
  -- Vanishing of `(G_all, H_all)` on `{x ∈ U_loc | f x < f p₀}`
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  let U_sub : Set Vec4 := {x ∈ U_loc | f x < f p₀}
  have hU_sub_open : IsOpen U_sub :=
    (hf_cd.continuousOn.mono (stationaryCylinder4_mono hW_loc_sub)).isOpen_inter_preimage
      hU_loc isOpen_Iio
  have hU_sub_in_neg : U_sub ⊆ stationaryCylinder4 W_neg := by
    intro y ⟨hy_loc, hfy⟩
    have hqy_Vf : spatialProj4 y ∈ V_f := hW_loc_sub hy_loc
    have hf0 : f (spacetimePoint4 0 (spatialProj4 y)) < f p₀ := by
      rw [← hf_time (spatialProj4 y) hqy_Vf (y 0), spacetimePoint4_eta]; exact hfy
    exact hsub_neg (spatialProj4 y) hqy_Vf hf0
  have hGH_sub_zero : ∀ y ∈ U_loc, f y < f p₀ →
      (∀ p : Fin m × ikWaveIdx4, G_all p y = 0) ∧
      (∀ p : Fin m × ikTransIdx4, H_all p y = 0) := by
    intro y hy_loc hfy
    have hy : y ∈ U_sub := ⟨hy_loc, hfy⟩
    have hg_sub : IsSmoothLorentzianMetric4 g U_sub :=
      ⟨hU_sub_open, fun μ ν => (hg_loc.smooth μ ν).mono (fun _ h => h.1),
       fun z hz => hg_loc.lorentzian z hz.1⟩
    have hπ_zero : ∀ (a : Fin m), ∀ z ∈ U_sub, ∀ u v : Fin 4,
        lieDerivMetric4 (Z_ext a) g z u v = 0 := by
      intro a z hz u v
      unfold lieDerivMetric4
      have hevZ : ∀ ρ : Fin 4, (fun w => Z_ext a w ρ) =ᶠ[𝓝 z] (fun w => Z_neg a w ρ) := by
        intro ρ
        filter_upwards [hU_sub_open.mem_nhds hz] with w hw
        exact congr_fun (hZ_agree a w hw.1 hw.2) ρ
      simp_rw [pderiv4_eq_of_eventuallyEq (hevZ _) _, hZ_agree a z hz.1 hz.2]
      exact (hZ_kill a).killing z (hU_sub_in_neg hz) u v
    have hB_zero : ∀ (a : Fin m), ∀ z ∈ U_sub, ∀ γ : Fin 2 → Fin 4,
        ikB4 g (Z_ext a) (ω_skew a) z γ = 0 := by
      intro a z hz γ; unfold ikB4
      rw [hπ_zero a z hz (γ 0) (γ 1), hω_agree a z hz.1 hz.2 (γ 0) (γ 1)]; ring
    constructor
    · rintro ⟨a, i⟩
      have hZ_kill_sub : IsKillingField4 (Z_ext a) g U_sub :=
        ⟨fun μ => (hZ_cd a μ).mono (fun _ h => h.1), hπ_zero a⟩
      dsimp [G_all, ikWaveField4]; unfold ikW4 boxProdR4
      rw [lieDeriv04_riemannLow4_eq_zero_of_killing hg_sub hZ_kill_sub hy i.1 i.2.1 i.2.2.1 i.2.2.2]
      simp_rw [hB_zero a y hy, zero_mul, add_zero, mul_zero, Finset.sum_const_zero, sub_self]
    · rintro ⟨a, ⟨b, o⟩⟩
      have hbase_zero : ∀ z ∈ U_sub, ∀ b' : ikBaseTransIdx4,
          ikBaseTransField4 g L (Z_ext a) (ω_skew a) b' z = 0 := by
        intro z hz b'
        have hDB0 : ∀ u p q : Fin 4,
            covDeriv04 g 2 (ikB4 g (Z_ext a) (ω_skew a)) z (Fin.cons u ![p, q]) = 0 := by
          intro u p q; rw [covDeriv04_cons]
          have hev : (fun w => ikB4 g (Z_ext a) (ω_skew a) w ![p, q]) =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [hU_sub_open.mem_nhds hz] with w hw
            exact hB_zero a w hw ![p, q]
          rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
          simp_rw [hB_zero a z hz, mul_zero, Finset.sum_const_zero, sub_self]
        have hDπ0 : ∀ u p q : Fin 4,
            covDeriv04 g 2 (ikPi4 g (Z_ext a)) z (Fin.cons u ![p, q]) = 0 := by
          intro u p q; rw [covDeriv04_cons]
          have hev : (fun w => ikPi4 g (Z_ext a) w ![p, q]) =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [hU_sub_open.mem_nhds hz] with w hw
            exact hπ_zero a w hw p q
          rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
          simp_rw [ikPi4, hπ_zero a z hz, mul_zero, Finset.sum_const_zero, sub_self]
        have hDω0 : ∀ u p q : Fin 4,
            covDeriv04 g 2 (fun w idx => ω_skew a w (idx 0) (idx 1)) z (Fin.cons u ![p, q]) = 0 := by
          intro u p q; rw [covDeriv04_cons]
          have hfn : (fun w => ω_skew a w (![p, q] 0) (![p, q] 1)) = (fun w => ω_skew a w p q) := rfl
          have hev : (fun w => ω_skew a w p q) =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [hU_sub_open.mem_nhds hz] with w hw
            exact hω_agree a w hw.1 hw.2 p q
          rw [hfn, pderiv4_eq_of_eventuallyEq hev u, pderiv4_const, zero_sub, neg_eq_zero]
          exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun τ _ => by
            rw [hω_agree a z hz.1 hz.2, mul_zero]
        rcases b' with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
        · exact hB_zero a z hz ![u, v]
        · dsimp [ikBaseTransField4]; unfold ikBdot4
          simp_rw [hDB0, mul_zero, Finset.sum_const_zero]
        · dsimp [ikBaseTransField4]; unfold ikP4
          have hc1 : (![u, v, w] : Fin 3 → Fin 4) 1 = v := rfl
          have hc2 : (![u, v, w] : Fin 3 → Fin 4) 2 = w := rfl
          simp only [Matrix.cons_val_zero, hc1, hc2]
          rw [hDπ0, hDπ0, hDω0]; ring
      cases o with
      | none => exact hbase_zero y hy b
      | some μ =>
        dsimp [H_all, ikTransField4]
        have hev : ikBaseTransField4 g L (Z_ext a) (ω_skew a) b =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [hU_sub_open.mem_nhds hy] with z hz
          exact hbase_zero z hz b
        rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_const]
  -- Closed wave–transport linear combinations for each `a : Fin m`
  have h28 : ∀ a : Fin m, ∀ x ∈ U_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * lieDerivMetric4 (Z_ext a) g x α β = 0 :=
    fun a => ik_orthogonality_of_general_transport4 hW_amb hV_f hW_loc hV_f_sub hW_loc_sub
      hg hf_cd hf_stat hsub_neg (hZ_kill a) hL_cd (hZ_cd a) hL_geod
      (hZ_agree a) (hZ_jacobi a) htransport_zero
  have hwave_lin : ∀ p : Fin m × ikWaveIdx4,
      IsSmoothLinCombOn U_loc (ikFullJetField4 g L (Z_ext p.1) (ω_skew p.1))
        (fun x => waveOp4 g (G_all p) x) :=
    fun ⟨a, i⟩ => ik_lemma_2_8_wave_W hg_vac_loc L (Z_ext a) (hZ_cd a) (hω_cd a) (hω_skew a)
      ![i.1, i.2.1, i.2.2.1, i.2.2.2]
  have htrans_lin : ∀ p : Fin m × ikTransIdx4,
      IsSmoothLinCombOn U_loc (ikFullJetField4 g L (Z_ext p.1) (ω_skew p.1))
        (fun x => dirDeriv4 (H_all p) x (L x)) := by
    rintro ⟨a, ⟨b, o⟩⟩
    have htrans0 := ik_lemma_2_7_transport_of_orthogonality hW_amb hW_loc hV_f_sub hW_loc_sub
      hg hL_cd (hZ_cd a) (hω_cd a) hL_geod (hω_skew a) (hZ_jacobi a) (hω_transport a) (h28 a) b
    have hzero_diff : ∀ idx : ikZeroJetIdx4,
        DifferentiableOn ℝ (ikZeroJetField4 g L (Z_ext a) (ω_skew a) idx) U_loc := by
      intro idx; cases idx with
      | inl i => exact (hG_cd (a, i)).differentiableOn (by simp)
      | inr b' => exact (hbase_cd a b').differentiableOn (by simp)
    cases o with
    | none => exact mem_ikFullJet_of_mem_ikZeroJet htrans0
    | some γ =>
      dsimp only [H_all, ikTransField4]
      have hjet1 := IsSmoothLinCombOn.pderiv4_jet hU_loc hzero_diff htrans0 γ
      have hjet1_full : IsSmoothLinCombOn U_loc (ikFullJetField4 g L (Z_ext a) (ω_skew a))
          (pderiv4 γ (fun y => dirDeriv4 (ikBaseTransField4 g L (Z_ext a) (ω_skew a) b) y (L y))) := by
        refine IsSmoothLinCombOn.map_basis (fun q => ?_) hjet1
        rcases q with ⟨idx, om⟩
        cases idx with
        | inl i =>
          cases om with
          | none => exact IsSmoothLinCombOn.basis _ (Sum.inl (i, none))
          | some μ => exact IsSmoothLinCombOn.basis _ (Sum.inl (i, some μ))
        | inr b' =>
          cases om with
          | none => exact IsSmoothLinCombOn.basis _ (Sum.inr (b', none))
          | some μ => exact IsSmoothLinCombOn.basis _ (Sum.inr (b', some μ))
      have hcomm_term : IsSmoothLinCombOn U_loc (ikFullJetField4 g L (Z_ext a) (ω_skew a))
          (fun x => ∑ ρ : Fin 4,
            pderiv4 γ (fun y => L y ρ) x *
              pderiv4 ρ (ikBaseTransField4 g L (Z_ext a) (ω_skew a) b) x) :=
        IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
          (IsSmoothLinCombOn.basis (ikFullJetField4 g L (Z_ext a) (ω_skew a))
            (Sum.inr (b, some ρ))).smul_smooth (contDiffOn_pderiv4_top γ hU_loc (hL_cd ρ))
      refine (hjet1_full.sub hcomm_term).congr fun x hx => ?_
      exact dirDeriv4_pderiv4_comm_vecField hU_loc hL_cd ((hbase_cd a b).of_le (by simp)) hx γ
  have hjet_le_tot : ∀ (a : Fin m) (x : Vec4),
      (∑ idx : ikFullJetIdx4, |ikFullJetField4 g L (Z_ext a) (ω_skew a) idx x|) ≤
        (∑ q : Fin m × ikWaveIdx4, |G_all q x|) +
        (∑ q : Fin m × ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all q) x|) +
        (∑ r : Fin m × ikTransIdx4, |H_all r x|) := by
    intro a x
    have h1 : (∑ p : ikWaveIdx4 × Option (Fin 4),
        |ikFullJetField4 g L (Z_ext a) (ω_skew a) (Sum.inl p) x|) =
        (∑ l : ikWaveIdx4, |G_all (a, l) x|) +
        (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all (a, l)) x|) := by
      rw [Fintype.sum_prod_type]
      have hopt : ∀ l : ikWaveIdx4,
          (∑ o : Option (Fin 4), |ikFullJetField4 g L (Z_ext a) (ω_skew a) (Sum.inl (l, o)) x|) =
            |G_all (a, l) x| + ∑ μ : Fin 4, |pderiv4 μ (G_all (a, l)) x| :=
        fun l => Fintype.sum_option _
      simp_rw [hopt, Finset.sum_add_distrib]
    have h2 : (∑ p : ikTransIdx4,
        |ikFullJetField4 g L (Z_ext a) (ω_skew a) (Sum.inr p) x|) =
        ∑ j : ikTransIdx4, |H_all (a, j) x| :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [Fintype.sum_sum_type, h1, h2]
    have ha1 : (∑ l : ikWaveIdx4, |G_all (a, l) x|) ≤
        ∑ q : Fin m × ikWaveIdx4, |G_all q x| := by
      conv_rhs => rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum
        (f := fun b : Fin m => ∑ l : ikWaveIdx4, |G_all (b, l) x|)
        (fun b _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have ha2 : (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all (a, l)) x|) ≤
        ∑ q : Fin m × ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all q) x| := by
      conv_rhs => rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum
        (f := fun b : Fin m => ∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all (b, l)) x|)
        (fun b _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    have ha3 : (∑ j : ikTransIdx4, |H_all (a, j) x|) ≤
        ∑ r : Fin m × ikTransIdx4, |H_all r x| := by
      conv_rhs => rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum
        (f := fun b : Fin m => ∑ j : ikTransIdx4, |H_all (b, j) x|)
        (fun b _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    linarith
  have hsys_compact : ∀ K : Set Vec4, IsCompact K → K ⊆ U_loc →
      ∃ M : ℝ, 0 ≤ M ∧
        (∀ x ∈ K, ∀ p : Fin m × ikWaveIdx4,
          |waveOp4 g (G_all p) x| ≤ M *
            ((∑ q : Fin m × ikWaveIdx4, |G_all q x|) +
             (∑ q : Fin m × ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all q) x|) +
             (∑ r : Fin m × ikTransIdx4, |H_all r x|))) ∧
        (∀ x ∈ K, ∀ p : Fin m × ikTransIdx4,
          |dirDeriv4 (H_all p) x (L x)| ≤ M *
            ((∑ q : Fin m × ikWaveIdx4, |G_all q x|) +
             (∑ q : Fin m × ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all q) x|) +
             (∑ r : Fin m × ikTransIdx4, |H_all r x|))) := by
    intro K hK hKU
    choose CG hCG_nn hCG_le using fun p => (hwave_lin p).abs_le_on_compact hK hKU
    choose CH hCH_nn hCH_le using fun p => (htrans_lin p).abs_le_on_compact hK hKU
    let M_G : ℝ := ∑ p : Fin m × ikWaveIdx4, CG p
    let M_H : ℝ := ∑ a : Fin m, ∑ b : ikBaseTransIdx4, ∑ o : Option (Fin 4), CH (a, (b, o))
    have hMG_nn : 0 ≤ M_G := Finset.sum_nonneg fun p _ => hCG_nn p
    have hMH_nn : 0 ≤ M_H := Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun o _ => hCH_nn (a, (b, o))
    have htot_nn : ∀ x : Vec4, 0 ≤
        (∑ q : Fin m × ikWaveIdx4, |G_all q x|) +
        (∑ q : Fin m × ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all q) x|) +
        (∑ r : Fin m × ikTransIdx4, |H_all r x|) := fun x =>
      add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    refine ⟨M_G + M_H, add_nonneg hMG_nn hMH_nn, ?_, ?_⟩
    · intro x hx p
      have h1 : CG p ≤ M_G + M_H :=
        le_add_of_le_of_nonneg
          (Finset.single_le_sum (fun q _ => hCG_nn q) (Finset.mem_univ p)) hMH_nn
      exact (hCG_le p x hx).trans ((mul_le_mul_of_nonneg_left (hjet_le_tot p.1 x) (hCG_nn p)).trans
        (mul_le_mul_of_nonneg_right h1 (htot_nn x)))
    · rintro x hx ⟨a, ⟨b, o⟩⟩
      have ho : CH (a, (b, o)) ≤ ∑ o' : Option (Fin 4), CH (a, (b, o')) :=
        Finset.single_le_sum (fun o' _ => hCH_nn (a, (b, o'))) (Finset.mem_univ o)
      have hb : (∑ o' : Option (Fin 4), CH (a, (b, o'))) ≤
          ∑ b' : ikBaseTransIdx4, ∑ o' : Option (Fin 4), CH (a, (b', o')) :=
        Finset.single_le_sum
          (fun b' _ => Finset.sum_nonneg fun o' _ => hCH_nn (a, (b', o'))) (Finset.mem_univ b)
      have ha : (∑ b' : ikBaseTransIdx4, ∑ o' : Option (Fin 4), CH (a, (b', o'))) ≤ M_H :=
        Finset.single_le_sum
          (fun a' _ => Finset.sum_nonneg fun b' _ =>
            Finset.sum_nonneg fun o' _ => hCH_nn (a', (b', o'))) (Finset.mem_univ a)
      have h1 : CH (a, (b, o)) ≤ M_G + M_H := le_add_of_nonneg_of_le hMG_nn (ho.trans (hb.trans ha))
      exact (hCH_le (a, (b, o)) x hx).trans
        ((mul_le_mul_of_nonneg_left (hjet_le_tot a x) (hCH_nn _)).trans
          (mul_le_mul_of_nonneg_right h1 (htot_nn x)))
  have hp₀_loc : p₀ ∈ U_loc := (mem_stationaryCylinder4_spacetimePoint4 W_loc 0 q₀).mpr hq₀_loc
  have hf_p0_zero : ∀ x ∈ U_loc, pderiv4 0 f x = 0 := by
    intro x hx
    have hs := hf_stat x (hW_loc_sub hx)
    unfold dirDeriv4 stationaryVec4 at hs
    simpa [basisVec4_apply] using hs
  obtain ⟨r_cube, hr_cube_pos, hcube_sub, hH_cube_zero⟩ :=
    coupled_wave_transport_carleman_vanish4 hg_loc hp₀_loc
      (hf_cd.mono (stationaryCylinder4_mono hW_loc_sub)) hf_p0_zero hf_convex
      hL_cd hLf_pos hG_cd hH_cd hC_p0_nn hG_p0_bound hGH_sub_zero hsys_compact
  let W_ext : Set Vec3 := {q ∈ W_loc | spacetimePoint4 0 q ∈ openCube4 p₀ r_cube}
  have hW_ext_open : IsOpen W_ext :=
    hW_loc.inter ((isOpen_openCube4 p₀ r_cube).preimage contDiff_spacetimePoint4_zero.continuous)
  have hq₀_ext : q₀ ∈ W_ext := ⟨hq₀_loc, mem_openCube4_self p₀ hr_cube_pos⟩
  have hW_ext_sub : W_ext ⊆ V_f := fun _ hq => hW_loc_sub hq.1
  have hU_ext_sub_loc : stationaryCylinder4 W_ext ⊆ U_loc := fun _ hx => hx.1
  have hH_zero_cyl : ∀ x ∈ stationaryCylinder4 W_ext,
      ∀ (a : Fin m) (j : ikTransIdx4), H_all (a, j) x = 0 := by
    intro x hx a j
    let q := spatialProj4 x
    have hq : q ∈ W_ext := hx
    have hx_eq : spacetimePoint4 (x 0) q = x := spacetimePoint4_eta x
    rw [← hx_eq]
    dsimp [H_all]
    refine (hH_eqv j a q hq.1 (x 0)).trans (Finset.sum_eq_zero fun c _ => ?_)
    have h0 := hH_cube_zero (spacetimePoint4 0 q) hq.2 (c, j)
    dsimp only [H_all] at h0 ⊢; rw [h0, mul_zero]
  have hZ_kill_ext : ∀ a : Fin m, IsKillingField4 (Z_ext a) g (stationaryCylinder4 W_ext) := by
    intro a
    refine ⟨fun μ => (hZ_cd a μ).mono hU_ext_sub_loc, fun x hx u v => ?_⟩
    have h1 : ikB4 g (Z_ext a) (ω_skew a) x ![u, v] = 0 := hH_zero_cyl x hx a (Sum.inl (u, v), none)
    have h2 : ikB4 g (Z_ext a) (ω_skew a) x ![v, u] = 0 := hH_zero_cyl x hx a (Sum.inl (v, u), none)
    rw [(ikPi4_and_omega_from_ikB4 hg_loc (hω_skew a) (hU_ext_sub_loc hx) u v).1, h1, h2, add_zero]
  have hZ_comm_ext : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_ext, ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z_ext a) x μ = ∑ b : Fin m, C_mat a b * Z_ext b x μ := by
    intro a x hx μ
    rw [lieBracket4_stationaryVec4_eq_pderiv4_zero]
    exact (hZ_eqv μ).pderiv4_zero_eq hW_loc
      (fun b => (hZ_cd b μ).differentiableOn (by simp)) (hU_ext_sub_loc hx) a
  exact ⟨W_ext, Z_ext, hW_ext_open, hq₀_ext, hW_ext_sub, hZ_kill_ext, hZ_comm_ext,
    fun a x hx hfx => hZ_agree a x (hU_ext_sub_loc hx) hfx⟩

/-- Any nonempty intersection `euclidBall3 q₁ ρ₁ ∩ euclidBall3 q₂ ρ₂` of two open Euclidean 3-balls
centered on the sphere `euclidSphere3 q₀ s_star` (`s_star > 0`) meets the inner open ball
`euclidBall3 q₀ s_star` (by distance-nonincreasing radial projection onto `euclidSphere3 q₀ s_star`). -/
lemma euclidBall3_sphere_inter_meets_inner_ball3
    {q₀ q₁ q₂ : Vec3} {s_star ρ₁ ρ₂ : ℝ}
    (hs_pos : 0 < s_star) (_hρ₁ : 0 < ρ₁) (_hρ₂ : 0 < ρ₂)
    (hq₁ : q₁ ∈ euclidSphere3 q₀ s_star) (hq₂ : q₂ ∈ euclidSphere3 q₀ s_star)
    (hinter : (euclidBall3 q₁ ρ₁ ∩ euclidBall3 q₂ ρ₂).Nonempty) :
    ((euclidBall3 q₁ ρ₁ ∩ euclidBall3 q₂ ρ₂) ∩ euclidBall3 q₀ s_star).Nonempty := by
  obtain ⟨y, hy₁, hy₂⟩ := hinter
  rcases lt_or_ge (euclidNormSq3 (y - q₀)) (s_star ^ 2) with hlt | hge
  · exact ⟨y, ⟨hy₁, hy₂⟩, hlt⟩
  · let u : Vec3 := y - q₀
    let R_y : ℝ := Real.sqrt (euclidNormSq3 u)
    have hRy_ge : s_star ≤ R_y := by
      rw [← Real.sqrt_sq (le_of_lt hs_pos)]
      exact Real.sqrt_le_sqrt hge
    have hRy_pos : 0 < R_y := lt_of_lt_of_le hs_pos hRy_ge
    have hRy_sq : R_y ^ 2 = euclidNormSq3 u := Real.sq_sqrt (euclidNormSq3_nonneg u)
    let lam : ℝ := s_star / R_y
    have hlam_le : lam ≤ 1 := (div_le_one hRy_pos).mpr hRy_ge
    have hlam_mul : lam * R_y = s_star := div_mul_cancel₀ s_star (ne_of_gt hRy_pos)
    let z : Vec3 := q₀ + lam • u
    have hz_sph : z ∈ euclidSphere3 q₀ s_star := by
      change euclidNormSq3 (z - q₀) = s_star ^ 2
      have hsub : z - q₀ = lam • u := by dsimp [z]; abel
      rw [hsub, euclidNormSq3_smul, ← hRy_sq, ← mul_pow, hlam_mul]
    have hproj_le : ∀ q_c : Vec3, q_c ∈ euclidSphere3 q₀ s_star →
        euclidNormSq3 (z - q_c) ≤ euclidNormSq3 (y - q_c) := by
      intro q_c hqc
      let v : Vec3 := q_c - q₀
      have hv_sq : euclidNormSq3 v = s_star ^ 2 := hqc
      let ip : ℝ := ∑ k : Fin 3, u k * v k
      have hcs : ip ≤ s_star * R_y := by
        have hsq_nn : 0 ≤ ∑ k : Fin 3, (s_star * u k - R_y * v k) ^ 2 :=
          Finset.sum_nonneg fun k _ => sq_nonneg _
        have hexp : (∑ k : Fin 3, (s_star * u k - R_y * v k) ^ 2) =
            s_star ^ 2 * euclidNormSq3 u + R_y ^ 2 * euclidNormSq3 v -
              2 * s_star * R_y * ip := by
          dsimp [ip]; unfold euclidNormSq3; simp only [Fin.sum_univ_three]; ring
        rw [hexp, ← hRy_sq, hv_sq] at hsq_nn
        have hpos_sr : 0 < s_star * R_y := mul_pos hs_pos hRy_pos
        nlinarith
      have hy_diff : y - q_c = u - v := by dsimp [u, v]; abel
      have hz_diff : z - q_c = lam • u - v := by dsimp [z, v]; abel
      have hdiff_eq : euclidNormSq3 (y - q_c) - euclidNormSq3 (z - q_c) =
          R_y ^ 2 - s_star ^ 2 - 2 * (1 - lam) * ip := by
        rw [hy_diff, hz_diff]
        have hlam_sq : lam ^ 2 * euclidNormSq3 u = s_star ^ 2 := by
          rw [← hRy_sq, ← mul_pow, hlam_mul]
        have h_exp : euclidNormSq3 (u - v) - euclidNormSq3 (lam • u - v) =
            (1 - lam ^ 2) * euclidNormSq3 u - 2 * (1 - lam) * ip := by
          dsimp [ip]; unfold euclidNormSq3
          simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [h_exp]; linarith [hRy_sq, hlam_sq]
      have h1_lam_nn : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le
      have hip_bound : 2 * (1 - lam) * ip ≤ 2 * (R_y - s_star) * s_star := by
        calc 2 * (1 - lam) * ip
            ≤ 2 * (1 - lam) * (s_star * R_y) := by nlinarith
          _ = 2 * (R_y - lam * R_y) * s_star := by ring
          _ = 2 * (R_y - s_star) * s_star := by rw [hlam_mul]
      have hnonneg : 0 ≤ R_y ^ 2 - s_star ^ 2 - 2 * (1 - lam) * ip := by
        nlinarith [sq_nonneg (R_y - s_star), hip_bound]
      linarith
    have hz_in : z ∈ euclidBall3 q₁ ρ₁ ∩ euclidBall3 q₂ ρ₂ :=
      ⟨lt_of_le_of_lt (hproj_le q₁ hq₁) hy₁, lt_of_le_of_lt (hproj_le q₂ hq₂) hy₂⟩
    have hz_cl : z ∈ closure (euclidBall3 q₀ s_star) :=
      euclidSphere3_subset_closure_euclidBall3 q₀ hs_pos hz_sph
    exact mem_closure_iff.mp hz_cl _
      ((isOpen_euclidBall3 q₁ ρ₁).inter (isOpen_euclidBall3 q₂ ρ₂)) hz_in

/-- Concentric Euclidean-ball continuation of an `m`-tuple of Killing vector fields
`Z_in : Fin m → VecField4` satisfying `[T, Z_in a] = ∑_b C_mat a b • Z_in b` from
`euclidBall3 q₀ r_in` to `euclidBall3 q₀ R` on any smooth stationary 4D Einstein-vacuum spacetime
`(stationaryCylinder4 W_amb, g, T = ∂₀)` on which `T` is strictly timelike across `euclidBall3 q₀ R`. -/
theorem timelike_coupled_concentric_ball_killing_extension4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {W_amb : Set Vec3} (_hW_amb : IsOpen W_amb)
    {g : Sym2Field4}
    (hg_vac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} {r_in R : ℝ} (hr_in : 0 < r_in) (hr_le : r_in ≤ R)
    (hB_amb : euclidBall3 q₀ R ⊆ W_amb)
    (hT_timelike : ∀ q ∈ euclidBall3 q₀ R,
      killingNorm4 stationaryVec4 g (spacetimePoint4 0 q) < 0)
    {Z_in : Fin m → VecField4}
    (hZ_kill : ∀ a : Fin m, IsKillingField4 (Z_in a) g (stationaryCylinder4 (euclidBall3 q₀ r_in)))
    (hZ_comm : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in), ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z_in a) x μ = ∑ b : Fin m, C_mat a b * Z_in b x μ) :
    ∃ Z_out : Fin m → VecField4,
      (∀ a : Fin m, IsKillingField4 (Z_out a) g (stationaryCylinder4 (euclidBall3 q₀ R))) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ R), ∀ μ : Fin 4,
        lieBracket4 stationaryVec4 (Z_out a) x μ = ∑ b : Fin m, C_mat a b * Z_out b x μ) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in),
        Z_out a x = Z_in a x) := by
  classical
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  let I_reach : Set ℝ :=
    {r : ℝ | (r_in ≤ r ∧ r ≤ R) ∧
      ∃ Z : Fin m → VecField4,
        (∀ a : Fin m, IsKillingField4 (Z a) g (stationaryCylinder4 (euclidBall3 q₀ r))) ∧
        (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r), ∀ μ : Fin 4,
          lieBracket4 stationaryVec4 (Z a) x μ = ∑ b : Fin m, C_mat a b * Z b x μ) ∧
        (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in), Z a x = Z_in a x)}
  have hrin_mem : r_in ∈ I_reach :=
    ⟨⟨le_rfl, hr_le⟩, Z_in, hZ_kill, hZ_comm, fun _ _ _ => rfl⟩
  have hI_ne : I_reach.Nonempty := ⟨r_in, hrin_mem⟩
  have hI_bdd : BddAbove I_reach := ⟨R, fun _ hr => hr.1.2⟩
  let s_star : ℝ := sSup I_reach
  have hs_ge_in : r_in ≤ s_star := le_csSup hI_bdd hrin_mem
  have hs_le_R : s_star ≤ R := csSup_le hI_ne fun _ hr => hr.1.2
  have hs_pos : 0 < s_star := lt_of_lt_of_le hr_in hs_ge_in
  have hex_at_r : ∀ r < s_star, r_in ≤ r →
      ∃ Z : Fin m → VecField4,
        (∀ a : Fin m, IsKillingField4 (Z a) g (stationaryCylinder4 (euclidBall3 q₀ r))) ∧
        (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r), ∀ μ : Fin 4,
          lieBracket4 stationaryVec4 (Z a) x μ = ∑ b : Fin m, C_mat a b * Z b x μ) ∧
        (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in), Z a x = Z_in a x) := by
    intro r hr_lt hr_ge
    obtain ⟨r', hr'_mem, hr_lt_r'⟩ := (lt_csSup_iff hI_bdd hI_ne).mp hr_lt
    obtain ⟨Z', hZ'_k, hZ'_c, hZ'_a⟩ := hr'_mem.2
    have hsub : stationaryCylinder4 (euclidBall3 q₀ r) ⊆ stationaryCylinder4 (euclidBall3 q₀ r') :=
      fun _ hx => euclidBall3_mono q₀ (le_trans (le_of_lt hr_in) hr_ge) (le_of_lt hr_lt_r') hx
    exact ⟨Z',
      fun a => ⟨fun μ => ((hZ'_k a).smooth μ).mono hsub,
                fun x hx u v => (hZ'_k a).killing x (hsub hx) u v⟩,
      fun a x hx μ => hZ'_c a x (hsub hx) μ,
      hZ'_a⟩
  have hstar_mem : s_star ∈ I_reach := by
    rcases eq_or_lt_of_le hs_ge_in with heq | hgt
    · rw [← heq]; exact hrin_mem
    · choose Z_fam hZ_fam_k hZ_fam_c hZ_fam_a using
        fun (p : {r : ℝ // r_in ≤ r ∧ r < s_star}) => hex_at_r p.1 p.2.2 p.2.1
      have hfam_agree : ∀ (p₁ p₂ : {r : ℝ // r_in ≤ r ∧ r < s_star}) (a : Fin m),
          ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ (min p₁.1 p₂.1)),
            Z_fam p₁ a x = Z_fam p₂ a x := by
        intro p₁ p₂ a x hx
        let r_m := min p₁.1 p₂.1
        have hrm_ge : r_in ≤ r_m := le_min p₁.2.1 p₂.2.1
        have hrm_pos : 0 < r_m := lt_of_lt_of_le hr_in hrm_ge
        have hrm_amb : euclidBall3 q₀ r_m ⊆ W_amb :=
          (euclidBall3_mono q₀ (le_of_lt hrm_pos)
            (le_trans (min_le_left _ _) (le_trans (le_of_lt p₁.2.2) hs_le_R))).trans hB_amb
        have hg_rm : IsSmoothLorentzianMetric4 g (stationaryCylinder4 (euclidBall3 q₀ r_m)) :=
          ⟨isOpen_stationaryCylinder4 (isOpen_euclidBall3 q₀ r_m),
           fun u v => (hg.smooth u v).mono (stationaryCylinder4_mono hrm_amb),
           fun z hz => hg.lorentzian z (hrm_amb hz)⟩
        have hsub1 : stationaryCylinder4 (euclidBall3 q₀ r_m) ⊆
            stationaryCylinder4 (euclidBall3 q₀ p₁.1) :=
          fun _ hz => euclidBall3_mono q₀ (le_of_lt hrm_pos) (min_le_left _ _) hz
        have hsub2 : stationaryCylinder4 (euclidBall3 q₀ r_m) ⊆
            stationaryCylinder4 (euclidBall3 q₀ p₂.1) :=
          fun _ hz => euclidBall3_mono q₀ (le_of_lt hrm_pos) (min_le_right _ _) hz
        have hp₀_in : spacetimePoint4 0 q₀ ∈ stationaryCylinder4 (euclidBall3 q₀ r_in) :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr (mem_euclidBall3_self q₀ hr_in)
        have hp₀_rm : spacetimePoint4 0 q₀ ∈ stationaryCylinder4 (euclidBall3 q₀ r_m) :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr (mem_euclidBall3_self q₀ hrm_pos)
        have hev : Z_fam p₁ a =ᶠ[𝓝 (spacetimePoint4 0 q₀)] Z_fam p₂ a := by
          filter_upwards [(isOpen_stationaryCylinder4 (isOpen_euclidBall3 q₀ r_in)).mem_nhds hp₀_in]
            with z hz
          exact (hZ_fam_a p₁ a z hz).trans (hZ_fam_a p₂ a z hz).symm
        have hcov_eq : ∀ u v : Fin 4,
            covDerivCovec4 g (Z_fam p₁ a) (spacetimePoint4 0 q₀) u v =
              covDerivCovec4 g (Z_fam p₂ a) (spacetimePoint4 0 q₀) u v := by
          intro u v; unfold covDerivCovec4
          have hev_low : covectorLower4 g (Z_fam p₁ a) =ᶠ[𝓝 (spacetimePoint4 0 q₀)]
              covectorLower4 g (Z_fam p₂ a) := by
            filter_upwards [hev] with z hz
            ext σ; unfold covectorLower4; rw [hz]
          rw [pderiv4_eq_of_eventuallyEq (hev_low.mono fun z hz => congr_fun hz v) u,
              hev_low.self_of_nhds]
        exact killing_eq_on_connected_of_jet_eq hg_rm
          (isConnected_stationaryCylinder4 (isConnected_euclidBall3 q₀ hrm_pos)).isPreconnected
          ⟨fun μ => ((hZ_fam_k p₁ a).smooth μ).mono hsub1,
           fun z hz u v => (hZ_fam_k p₁ a).killing z (hsub1 hz) u v⟩
          ⟨fun μ => ((hZ_fam_k p₂ a).smooth μ).mono hsub2,
           fun z hz u v => (hZ_fam_k p₂ a).killing z (hsub2 hz) u v⟩
          hp₀_rm hev.self_of_nhds hcov_eq x hx
      let r_of : Vec3 → ℝ := fun q =>
        max r_in ((Real.sqrt (euclidNormSq3 (q - q₀)) + s_star) / 2)
      have hr_of_mem : ∀ q ∈ euclidBall3 q₀ s_star,
          r_in ≤ r_of q ∧ r_of q < s_star ∧ q ∈ euclidBall3 q₀ (r_of q) := by
        intro q hq
        have hnorm_lt : Real.sqrt (euclidNormSq3 (q - q₀)) < s_star := by
          rw [← Real.sqrt_sq (le_of_lt hs_pos)]
          exact Real.sqrt_lt_sqrt (euclidNormSq3_nonneg _) hq
        have hmid_lt : (Real.sqrt (euclidNormSq3 (q - q₀)) + s_star) / 2 < s_star := by linarith
        have hmid_gt : Real.sqrt (euclidNormSq3 (q - q₀)) <
            (Real.sqrt (euclidNormSq3 (q - q₀)) + s_star) / 2 := by linarith
        refine ⟨le_max_left _ _, max_lt hgt hmid_lt, ?_⟩
        change euclidNormSq3 (q - q₀) < (r_of q) ^ 2
        have hle : (Real.sqrt (euclidNormSq3 (q - q₀)) + s_star) / 2 ≤ r_of q := le_max_right _ _
        have hsq : (Real.sqrt (euclidNormSq3 (q - q₀))) ^ 2 = euclidNormSq3 (q - q₀) :=
          Real.sq_sqrt (euclidNormSq3_nonneg _)
        have hnn : 0 ≤ Real.sqrt (euclidNormSq3 (q - q₀)) := Real.sqrt_nonneg _
        nlinarith
      let Z_star : Fin m → VecField4 := fun a x =>
        if hx : spatialProj4 x ∈ euclidBall3 q₀ s_star then
          Z_fam ⟨r_of (spatialProj4 x),
            ⟨(hr_of_mem _ hx).1, (hr_of_mem _ hx).2.1⟩⟩ a x
        else 0
      have hZ_star_eq_on : ∀ (p : {r : ℝ // r_in ≤ r ∧ r < s_star}) (a : Fin m),
          ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ p.1), Z_star a x = Z_fam p a x := by
        intro p a x hx
        have hx_s : spatialProj4 x ∈ euclidBall3 q₀ s_star :=
          euclidBall3_mono q₀ (le_trans (le_of_lt hr_in) p.2.1) (le_of_lt p.2.2) hx
        dsimp only [Z_star]; simp only [hx_s, ↓reduceDIte]
        let p_x : {r : ℝ // r_in ≤ r ∧ r < s_star} :=
          ⟨r_of (spatialProj4 x), ⟨(hr_of_mem _ hx_s).1, (hr_of_mem _ hx_s).2.1⟩⟩
        have hx_min : x ∈ stationaryCylinder4 (euclidBall3 q₀ (min p_x.1 p.1)) := by
          rcases min_choice p_x.1 p.1 with hm | hm <;>
            change spatialProj4 x ∈ euclidBall3 q₀ (min p_x.1 p.1) <;> rw [hm]
          · exact (hr_of_mem _ hx_s).2.2
          · exact hx
        exact hfam_agree p_x p a x hx_min
      have hZ_star_k : ∀ a : Fin m,
          IsKillingField4 (Z_star a) g (stationaryCylinder4 (euclidBall3 q₀ s_star)) := by
        intro a
        refine ⟨fun μ => contDiffOn_of_locally_contDiffOn fun x hx => ?_,
                fun x hx u v => ?_⟩
        · let p_x : {r : ℝ // r_in ≤ r ∧ r < s_star} :=
            ⟨r_of (spatialProj4 x), ⟨(hr_of_mem _ hx).1, (hr_of_mem _ hx).2.1⟩⟩
          refine ⟨stationaryCylinder4 (euclidBall3 q₀ p_x.1),
            isOpen_stationaryCylinder4 (isOpen_euclidBall3 q₀ p_x.1),
            (hr_of_mem _ hx).2.2,
            (((hZ_fam_k p_x a).smooth μ).mono Set.inter_subset_right).congr fun y hy =>
              congr_fun (hZ_star_eq_on p_x a y hy.2) μ⟩
        · let p_x : {r : ℝ // r_in ≤ r ∧ r < s_star} :=
            ⟨r_of (spatialProj4 x), ⟨(hr_of_mem _ hx).1, (hr_of_mem _ hx).2.1⟩⟩
          have hx_p : x ∈ stationaryCylinder4 (euclidBall3 q₀ p_x.1) := (hr_of_mem _ hx).2.2
          have hev : Z_star a =ᶠ[𝓝 x] Z_fam p_x a := by
            filter_upwards [(isOpen_stationaryCylinder4
              (isOpen_euclidBall3 q₀ p_x.1)).mem_nhds hx_p] with y hy
            exact hZ_star_eq_on p_x a y hy
          unfold lieDerivMetric4
          have hp : ∀ ρ σ : Fin 4,
              pderiv4 ρ (fun w => Z_star a w σ) x = pderiv4 ρ (fun w => Z_fam p_x a w σ) x :=
            fun ρ σ => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw σ) ρ
          simp_rw [hev.self_of_nhds, hp]
          exact (hZ_fam_k p_x a).killing x hx_p u v
      have hZ_star_c : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ s_star),
          ∀ μ : Fin 4,
            lieBracket4 stationaryVec4 (Z_star a) x μ = ∑ b : Fin m, C_mat a b * Z_star b x μ := by
        intro a x hx μ
        let p_x : {r : ℝ // r_in ≤ r ∧ r < s_star} :=
          ⟨r_of (spatialProj4 x), ⟨(hr_of_mem _ hx).1, (hr_of_mem _ hx).2.1⟩⟩
        have hx_p : x ∈ stationaryCylinder4 (euclidBall3 q₀ p_x.1) := (hr_of_mem _ hx).2.2
        have hev : Z_star a =ᶠ[𝓝 x] Z_fam p_x a := by
          filter_upwards [(isOpen_stationaryCylinder4
            (isOpen_euclidBall3 q₀ p_x.1)).mem_nhds hx_p] with y hy
          exact hZ_star_eq_on p_x a y hy
        rw [lieBracket4_stationaryVec4_eq_pderiv4_zero,
            pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw μ) 0,
            ← lieBracket4_stationaryVec4_eq_pderiv4_zero,
            hZ_fam_c p_x a x hx_p μ]
        exact Finset.sum_congr rfl fun b _ => by rw [hZ_star_eq_on p_x b x hx_p]
      have hZ_star_a : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in),
          Z_star a x = Z_in a x := by
        intro a x hx
        let p_in : {r : ℝ // r_in ≤ r ∧ r < s_star} := ⟨r_in, ⟨le_rfl, hgt⟩⟩
        exact (hZ_star_eq_on p_in a x hx).trans (hZ_fam_a p_in a x hx)
      exact ⟨⟨hs_ge_in, hs_le_R⟩, Z_star, hZ_star_k, hZ_star_c, hZ_star_a⟩
  obtain ⟨_, Z_star, hZ_star_k, hZ_star_c, hZ_star_a⟩ := hstar_mem
  by_cases h_eq_R : s_star = R
  · rw [h_eq_R] at hZ_star_k hZ_star_c
    exact ⟨Z_star, hZ_star_k, hZ_star_c, hZ_star_a⟩
  exfalso
  have hs_lt_R : s_star < R := lt_of_le_of_ne hs_le_R h_eq_R
  let W_R : Set Vec3 := euclidBall3 q₀ R
  let W_orig : Set Vec3 := euclidBall3 q₀ s_star
  let C_slice : Set Vec3 := euclidSphere3 q₀ s_star
  have hW_R_open : IsOpen W_R := isOpen_euclidBall3 q₀ R
  have hW_orig_open : IsOpen W_orig := isOpen_euclidBall3 q₀ s_star
  have hW_orig_sub : W_orig ⊆ W_R := euclidBall3_mono q₀ (le_of_lt hs_pos) (le_of_lt hs_lt_R)
  have hC_cpt : IsCompact C_slice := isCompact_euclidSphere3 q₀ (le_of_lt hs_pos)
  have hC_in_R : C_slice ⊆ W_R := fun q hq => by
    change euclidNormSq3 (q - q₀) < R ^ 2; rw [hq]; nlinarith
  have hg_R_vac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 W_R) :=
    ⟨⟨isOpen_stationaryCylinder4 hW_R_open,
      fun u v => (hg.smooth u v).mono (stationaryCylinder4_mono hB_amb),
      fun x hx => hg.lorentzian x (hB_amb hx)⟩,
     fun x hx u v => hg_vac.ricci_zero x (hB_amb hx) u v⟩
  have hT_R : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_R) :=
    ⟨fun μ => (hT_kill.smooth μ).mono (stationaryCylinder4_mono hB_amb),
     fun x hx u v => hT_kill.killing x (hB_amb hx) u v⟩
  let f : Vec4 → ℝ := fun x => euclidNormSq3 (spatialProj4 x - q₀) - s_star ^ 2
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    unfold f euclidNormSq3
    refine (ContDiff.sum fun i _ => ?_).sub contDiff_const
    exact (((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ)).contDiff.sub contDiff_const).pow 2
  have hf_stat : ∀ x : Vec4, dirDeriv4 f x (stationaryVec4 x) = 0 := by
    intro x
    have hp0 : pderiv4 0 f x = 0 :=
      pderiv4_eq_zero_of_indep (hf_cd.differentiable (by simp) x) fun t => by
        dsimp [f]
        have : spatialProj4 (x + t • basisVec4 0) = spatialProj4 x := by
          ext i; simp [spatialProj4, basisVec4_apply]
        rw [this]
    unfold dirDeriv4 stationaryVec4
    simp only [basisVec4_apply, one_mul, zero_mul, ite_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hp0]
  have hf_pderiv_succ : ∀ (i : Fin 3) (x : Vec4),
      pderiv4 i.succ f x = 2 * (spatialProj4 x i - q₀ i) := by
    intro i x
    apply pderiv4_eq_of_hasDerivAt (hf_cd.differentiable (by simp) x)
    have hfn : (fun t : ℝ => f (x + t • basisVec4 i.succ)) =
        fun t : ℝ => (∑ j : Fin 3,
          (spatialProj4 x j - q₀ j + t * (if j = i then (1 : ℝ) else 0)) ^ 2) - s_star ^ 2 := by
      ext t
      dsimp only [f, euclidNormSq3, spatialProj4, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; simp only [basisVec4_apply, Fin.succ_inj]; ring
    rw [hfn]
    have hd_sum : HasDerivAt
        (fun t : ℝ => ∑ j : Fin 3,
          (spatialProj4 x j - q₀ j + t * (if j = i then (1 : ℝ) else 0)) ^ 2)
        (∑ j : Fin 3,
          2 * (spatialProj4 x j - q₀ j + 0 * (if j = i then (1 : ℝ) else 0)) *
            (if j = i then (1 : ℝ) else 0)) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt
          (fun t : ℝ => spatialProj4 x j - q₀ j + t * (if j = i then (1 : ℝ) else 0))
          (if j = i then (1 : ℝ) else 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add
          (spatialProj4 x j - q₀ j)
      have hmul := hlin.mul hlin
      convert hmul using 1
      · ext t; dsimp only [Pi.mul_apply]; ring
      · ring
    have hd := hd_sum.sub_const (s_star ^ 2)
    simpa [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] using hd
  -- At every `q ∈ C_slice`, obtain an Euclidean ball `euclidBall3 q ρ_q ⊆ W_R` carrying a local extension
  have hloc_ball : ∀ q : C_slice, ∃ (ρ : ℝ) (Z_q : Fin m → VecField4),
      0 < ρ ∧ euclidBall3 q.1 ρ ⊆ W_R ∧
      (∀ a : Fin m, IsKillingField4 (Z_q a) g (stationaryCylinder4 (euclidBall3 q.1 ρ))) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q.1 ρ), ∀ μ : Fin 4,
        lieBracket4 stationaryVec4 (Z_q a) x μ = ∑ b : Fin m, C_mat a b * Z_q b x μ) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q.1 ρ ∩ W_orig),
        Z_q a x = Z_star a x) := by
    rintro ⟨q, hq_C⟩
    have hq_R : q ∈ W_R := hC_in_R hq_C
    have hp0_R : spacetimePoint4 0 q ∈ stationaryCylinder4 W_R :=
      (mem_stationaryCylinder4_spacetimePoint4 W_R 0 q).mpr hq_R
    have hdf_nz : ∃ α : Fin 4, pderiv4 α f (spacetimePoint4 0 q) ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hdiff0 : ∀ i : Fin 3, q i - q₀ i = 0 := by
        intro i
        have h := hall0 i.succ
        rw [hf_pderiv_succ i (spacetimePoint4 0 q), spatialProj4_spacetimePoint4] at h
        linarith
      have hsq0 : euclidNormSq3 (q - q₀) = 0 := by
        unfold euclidNormSq3; simp [Pi.sub_apply, hdiff0]
      have hsq_pos : 0 < s_star ^ 2 := sq_pos_of_pos hs_pos
      rw [← hq_C, hsq0] at hsq_pos
      exact lt_irrefl 0 hsq_pos
    have hconv : IsStrictlyTNullConvexAt4 g stationaryVec4 f (spacetimePoint4 0 q) :=
      vacuous_strict_T_null_convex_on_timelike4
        (hg_R_vac.lorentzian _ hp0_R) (hT_timelike q hq_R) (hf_stat _) hdf_nz
    have hf_q0 : f (spacetimePoint4 0 q) = 0 := by
      dsimp [f]; rw [spatialProj4_spacetimePoint4, hq_C, sub_self]
    have hsub_neg : ∀ y ∈ W_R, f (spacetimePoint4 0 y) < f (spacetimePoint4 0 q) → y ∈ W_orig := by
      intro y _ hy_lt
      rw [hf_q0] at hy_lt; dsimp [f] at hy_lt; rw [spatialProj4_spacetimePoint4] at hy_lt
      change euclidNormSq3 (y - q₀) < s_star ^ 2; linarith
    obtain ⟨W_q, Z_q, hW_q_open, hq_Wq, hW_q_sub, hZ_q_k, hZ_q_c, hZ_q_ag⟩ :=
      local_coupled_killing_extension_of_strict_T_null_convex4 C_mat
        hW_R_open hW_R_open hW_orig_open Subset.rfl hW_orig_sub
        hg_R_vac hT_R hq_R hf_cd.contDiffOn (fun x _ => hf_stat x) hconv
        hsub_neg hZ_star_k hZ_star_c
    obtain ⟨r_b, hr_b_pos, hball_Wq⟩ := Metric.isOpen_iff.mp hW_q_open q hq_Wq
    -- `euclidBall3 q (r_b / 2) ⊆ Metric.ball q r_b` since `‖y - q‖_∞ ≤ √(euclidNormSq3 (y - q))`
    let ρ : ℝ := r_b / 2
    have hρ_pos : 0 < ρ := half_pos hr_b_pos
    have hB_sub_Wq : euclidBall3 q ρ ⊆ W_q := by
      intro y hy
      apply hball_Wq
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr_b_pos]
      intro k
      have hsq_k : (y k - q k) ^ 2 ≤ euclidNormSq3 (y - q) :=
        Finset.single_le_sum (f := fun j : Fin 3 => (y j - q j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have hlt_ρ : euclidNormSq3 (y - q) < ρ ^ 2 := hy
      have habs_lt : |y k - q k| < ρ := by
        have := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_le_of_lt hsq_k hlt_ρ)
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hρ_pos)] at this
      exact lt_trans habs_lt (half_lt_self hr_b_pos)
    have hcyl_sub : stationaryCylinder4 (euclidBall3 q ρ) ⊆ stationaryCylinder4 W_q :=
      stationaryCylinder4_mono hB_sub_Wq
    refine ⟨ρ, Z_q, hρ_pos, hB_sub_Wq.trans hW_q_sub,
      fun a => ⟨fun μ => ((hZ_q_k a).smooth μ).mono hcyl_sub,
                fun x hx u v => (hZ_q_k a).killing x (hcyl_sub hx) u v⟩,
      fun a x hx μ => hZ_q_c a x (hcyl_sub hx) μ,
      fun a x hx => hZ_q_ag a x (hcyl_sub hx.1) (by
        rw [hf_q0]; dsimp [f]
        have hlt : euclidNormSq3 (spatialProj4 x - q₀) < s_star ^ 2 := hx.2
        linarith)⟩
  choose ρ_f Z_f hρ_f_pos hB_f_sub hZ_f_k hZ_f_c hZ_f_ag using hloc_ball
  obtain ⟨F_cov, hF_cov⟩ := hC_cpt.elim_finite_subcover
    (fun q : C_slice => euclidBall3 q.1 (ρ_f q))
    (fun q => isOpen_euclidBall3 q.1 (ρ_f q))
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_euclidBall3_self y (hρ_f_pos ⟨y, hy⟩)⟩)
  -- Pairwise agreement of `Z_f q₁` and `Z_f q₂` on `euclidBall3 q₁ (ρ_f q₁) ∩ euclidBall3 q₂ (ρ_f q₂)`
  have hZ_f_pair : ∀ (q₁ q₂ : C_slice) (a : Fin m),
      ∀ x ∈ stationaryCylinder4 (euclidBall3 q₁.1 (ρ_f q₁) ∩ euclidBall3 q₂.1 (ρ_f q₂)),
        Z_f q₁ a x = Z_f q₂ a x := by
    intro q₁ q₂ a x hx
    let B12 : Set Vec3 := euclidBall3 q₁.1 (ρ_f q₁) ∩ euclidBall3 q₂.1 (ρ_f q₂)
    have hB12_open : IsOpen B12 :=
      (isOpen_euclidBall3 q₁.1 _).inter (isOpen_euclidBall3 q₂.1 _)
    have hB12_conv : Convex ℝ B12 :=
      (convex_euclidBall3 q₁.1 (hρ_f_pos q₁)).inter (convex_euclidBall3 q₂.1 (hρ_f_pos q₂))
    have hB12_ne : B12.Nonempty := ⟨spatialProj4 x, hx⟩
    have hB12_conn : IsConnected B12 := ⟨hB12_ne, hB12_conv.isPreconnected⟩
    obtain ⟨y_in, hy_B12, hy_orig⟩ :=
      euclidBall3_sphere_inter_meets_inner_ball3 hs_pos (hρ_f_pos q₁) (hρ_f_pos q₂)
        q₁.2 q₂.2 hB12_ne
    let p_in : Vec4 := spacetimePoint4 0 y_in
    have hp_B12 : p_in ∈ stationaryCylinder4 B12 :=
      (mem_stationaryCylinder4_spacetimePoint4 B12 0 y_in).mpr hy_B12
    have hU_int_open : IsOpen (stationaryCylinder4 (B12 ∩ W_orig)) :=
      isOpen_stationaryCylinder4 (hB12_open.inter hW_orig_open)
    have hp_int : p_in ∈ stationaryCylinder4 (B12 ∩ W_orig) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 y_in).mpr ⟨hy_B12, hy_orig⟩
    have hev : Z_f q₁ a =ᶠ[𝓝 p_in] Z_f q₂ a := by
      filter_upwards [hU_int_open.mem_nhds hp_int] with z hz
      exact (hZ_f_ag q₁ a z ⟨hz.1.1, hz.2⟩).trans (hZ_f_ag q₂ a z ⟨hz.1.2, hz.2⟩).symm
    have hcov_eq : ∀ u v : Fin 4,
        covDerivCovec4 g (Z_f q₁ a) p_in u v = covDerivCovec4 g (Z_f q₂ a) p_in u v := by
      intro u v; unfold covDerivCovec4
      have hev_low : covectorLower4 g (Z_f q₁ a) =ᶠ[𝓝 p_in] covectorLower4 g (Z_f q₂ a) := by
        filter_upwards [hev] with z hz; ext σ; unfold covectorLower4; rw [hz]
      rw [pderiv4_eq_of_eventuallyEq (hev_low.mono fun z hz => congr_fun hz v) u,
          hev_low.self_of_nhds]
    have hB12_amb : B12 ⊆ W_amb := fun z hz => hB_amb (hB_f_sub q₁ hz.1)
    have hg_B12 : IsSmoothLorentzianMetric4 g (stationaryCylinder4 B12) :=
      ⟨isOpen_stationaryCylinder4 hB12_open,
       fun u v => (hg.smooth u v).mono (stationaryCylinder4_mono hB12_amb),
       fun z hz => hg.lorentzian z (hB12_amb hz)⟩
    have hsub1 : stationaryCylinder4 B12 ⊆ stationaryCylinder4 (euclidBall3 q₁.1 (ρ_f q₁)) :=
      fun _ hz => hz.1
    have hsub2 : stationaryCylinder4 B12 ⊆ stationaryCylinder4 (euclidBall3 q₂.1 (ρ_f q₂)) :=
      fun _ hz => hz.2
    exact killing_eq_on_connected_of_jet_eq hg_B12
      (isConnected_stationaryCylinder4 hB12_conn).isPreconnected
      ⟨fun μ => ((hZ_f_k q₁ a).smooth μ).mono hsub1,
       fun z hz u v => (hZ_f_k q₁ a).killing z (hsub1 hz) u v⟩
      ⟨fun μ => ((hZ_f_k q₂ a).smooth μ).mono hsub2,
       fun z hz u v => (hZ_f_k q₂ a).killing z (hsub2 hz) u v⟩
      hp_B12 hev.self_of_nhds hcov_eq x hx
  let V₀ : Set Vec3 := ⋃ q ∈ F_cov, euclidBall3 q.1 (ρ_f q)
  have hV₀_open : IsOpen V₀ := isOpen_biUnion fun q _ => isOpen_euclidBall3 q.1 (ρ_f q)
  have hC_V₀ : C_slice ⊆ V₀ := hF_cov
  let W_new : Set Vec3 := W_orig ∪ V₀
  have hW_new_open : IsOpen W_new := hW_orig_open.union hV₀_open
  let Z_new : Fin m → VecField4 := fun a x =>
    if hx_o : x ∈ stationaryCylinder4 W_orig then Z_star a x
    else if hx_v : ∃ q ∈ F_cov, x ∈ stationaryCylinder4 (euclidBall3 q.1 (ρ_f q)) then
      Z_f hx_v.choose a x
    else 0
  have hZ_new_orig : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_orig,
      Z_new a x = Z_star a x :=
    fun a x hx => by simp only [Z_new, hx, ↓reduceDIte]
  have hZ_new_ball : ∀ (q : C_slice), q ∈ F_cov → ∀ (a : Fin m),
      ∀ x ∈ stationaryCylinder4 (euclidBall3 q.1 (ρ_f q)),
        Z_new a x = Z_f q a x := by
    intro q hq_F a x hx
    dsimp only [Z_new]
    by_cases hx_o : x ∈ stationaryCylinder4 W_orig
    · simp only [hx_o, ↓reduceDIte]; exact (hZ_f_ag q a x ⟨hx, hx_o⟩).symm
    · simp only [hx_o, ↓reduceDIte]
      have hex : ∃ q' ∈ F_cov, x ∈ stationaryCylinder4 (euclidBall3 q'.1 (ρ_f q')) :=
        ⟨q, hq_F, hx⟩
      simp only [hex, ↓reduceDIte]
      exact hZ_f_pair hex.choose q a x ⟨hex.choose_spec.2, hx⟩
  have hZ_new_k : ∀ a : Fin m, IsKillingField4 (Z_new a) g (stationaryCylinder4 W_new) := by
    intro a
    refine ⟨fun μ => contDiffOn_of_locally_contDiffOn fun x hx => ?_,
            fun x hx u v => ?_⟩
    · rcases hx with hx_o | hx_v
      · exact ⟨stationaryCylinder4 W_orig, isOpen_stationaryCylinder4 hW_orig_open, hx_o,
          (((hZ_star_k a).smooth μ).mono Set.inter_subset_right).congr
            fun y hy => congr_fun (hZ_new_orig a y hy.2) μ⟩
      · obtain ⟨q, hq_F, hx_q⟩ := Set.mem_iUnion₂.mp hx_v
        exact ⟨stationaryCylinder4 (euclidBall3 q.1 (ρ_f q)),
          isOpen_stationaryCylinder4 (isOpen_euclidBall3 q.1 _), hx_q,
          (((hZ_f_k q a).smooth μ).mono Set.inter_subset_right).congr
            fun y hy => congr_fun (hZ_new_ball q hq_F a y hy.2) μ⟩
    · rcases hx with hx_o | hx_v
      · have hev : Z_new a =ᶠ[𝓝 x] Z_star a := by
          filter_upwards [(isOpen_stationaryCylinder4 hW_orig_open).mem_nhds hx_o] with y hy
          exact hZ_new_orig a y hy
        unfold lieDerivMetric4
        have hp : ∀ ρ σ : Fin 4,
            pderiv4 ρ (fun w => Z_new a w σ) x = pderiv4 ρ (fun w => Z_star a w σ) x :=
          fun ρ σ => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw σ) ρ
        simp_rw [hev.self_of_nhds, hp]; exact (hZ_star_k a).killing x hx_o u v
      · obtain ⟨q, hq_F, hx_q⟩ := Set.mem_iUnion₂.mp hx_v
        have hev : Z_new a =ᶠ[𝓝 x] Z_f q a := by
          filter_upwards [(isOpen_stationaryCylinder4
            (isOpen_euclidBall3 q.1 _)).mem_nhds hx_q] with y hy
          exact hZ_new_ball q hq_F a y hy
        unfold lieDerivMetric4
        have hp : ∀ ρ σ : Fin 4,
            pderiv4 ρ (fun w => Z_new a w σ) x = pderiv4 ρ (fun w => Z_f q a w σ) x :=
          fun ρ σ => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw σ) ρ
        simp_rw [hev.self_of_nhds, hp]; exact (hZ_f_k q a).killing x hx_q u v
  have hZ_new_c : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_new, ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z_new a) x μ = ∑ b : Fin m, C_mat a b * Z_new b x μ := by
    intro a x hx μ
    rcases hx with hx_o | hx_v
    · have hev : Z_new a =ᶠ[𝓝 x] Z_star a := by
        filter_upwards [(isOpen_stationaryCylinder4 hW_orig_open).mem_nhds hx_o] with y hy
        exact hZ_new_orig a y hy
      rw [lieBracket4_stationaryVec4_eq_pderiv4_zero,
          pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw μ) 0,
          ← lieBracket4_stationaryVec4_eq_pderiv4_zero,
          hZ_star_c a x hx_o μ]
      exact Finset.sum_congr rfl fun b _ => by rw [hZ_new_orig b x hx_o]
    · obtain ⟨q, hq_F, hx_q⟩ := Set.mem_iUnion₂.mp hx_v
      have hev : Z_new a =ᶠ[𝓝 x] Z_f q a := by
        filter_upwards [(isOpen_stationaryCylinder4
          (isOpen_euclidBall3 q.1 _)).mem_nhds hx_q] with y hy
        exact hZ_new_ball q hq_F a y hy
      rw [lieBracket4_stationaryVec4_eq_pderiv4_zero,
          pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw μ) 0,
          ← lieBracket4_stationaryVec4_eq_pderiv4_zero,
          hZ_f_c q a x hx_q μ]
      exact Finset.sum_congr rfl fun b _ => by rw [hZ_new_ball q hq_F b x hx_q]
  -- Extract `r_next ∈ (s_star, R]` with `euclidBall3 q₀ r_next ⊆ W_new`
  have hcb_new : euclidClosedBall3 q₀ s_star ⊆ W_new := by
    intro q hq
    rcases lt_or_eq_of_le (show euclidNormSq3 (q - q₀) ≤ s_star ^ 2 from hq) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (hC_V₀ heq)
  let r_mid : ℝ := (s_star + R) / 2
  have hrmid_gt : s_star < r_mid := by dsimp [r_mid]; linarith
  have hrmid_lt : r_mid < R := by dsimp [r_mid]; linarith
  let K_rem : Set Vec3 := euclidClosedBall3 q₀ r_mid \ W_new
  have hK_rem_cpt : IsCompact K_rem :=
    (isCompact_euclidClosedBall3 q₀ (le_of_lt (lt_trans hs_pos hrmid_gt))).diff hW_new_open
  obtain ⟨r_next, hr_next_gt, hr_next_le, hB_next_sub⟩ :
      ∃ r_next : ℝ, s_star < r_next ∧ r_next ≤ R ∧ euclidBall3 q₀ r_next ⊆ W_new := by
    by_cases hne : K_rem.Nonempty
    · obtain ⟨q_m, hq_m, hmin⟩ := hK_rem_cpt.exists_isMinOn hne
        ((continuous_euclidNormSq3.comp (continuous_id.sub continuous_const)).continuousOn)
      have hgt_sq : s_star ^ 2 < euclidNormSq3 (q_m - q₀) := by
        by_contra hle; exact hq_m.2 (hcb_new (not_lt.mp hle))
      let r_n : ℝ := min r_mid (Real.sqrt (euclidNormSq3 (q_m - q₀)))
      have hsqrt_gt : s_star < Real.sqrt (euclidNormSq3 (q_m - q₀)) := by
        rw [← Real.sqrt_sq (le_of_lt hs_pos)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt_sq
      have hrn_gt : s_star < r_n := lt_min hrmid_gt hsqrt_gt
      have hrn_le : r_n ≤ R := le_trans (min_le_left _ _) (le_of_lt hrmid_lt)
      refine ⟨r_n, hrn_gt, hrn_le, fun q hq => ?_⟩
      by_contra hnotW
      have hrn_pos : 0 < r_n := lt_trans hs_pos hrn_gt
      have hq_cb : q ∈ euclidClosedBall3 q₀ r_mid := by
        change euclidNormSq3 (q - q₀) ≤ r_mid ^ 2
        have hlt : euclidNormSq3 (q - q₀) < r_n ^ 2 := hq
        have hle : r_n ≤ r_mid := min_le_left _ _
        nlinarith [hrn_pos]
      have hge : euclidNormSq3 (q_m - q₀) ≤ euclidNormSq3 (q - q₀) := hmin ⟨hq_cb, hnotW⟩
      have hle_rn : r_n ≤ Real.sqrt (euclidNormSq3 (q_m - q₀)) := min_le_right _ _
      have hsq_le : r_n ^ 2 ≤ euclidNormSq3 (q_m - q₀) := by
        have h1 : r_n ^ 2 ≤ (Real.sqrt (euclidNormSq3 (q_m - q₀))) ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (euclidNormSq3_nonneg _)] at h1
      have hlt : euclidNormSq3 (q - q₀) < r_n ^ 2 := hq
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨r_mid, hrmid_gt, le_of_lt hrmid_lt, fun q hq => ?_⟩
      by_contra hnotW
      have hlt : euclidNormSq3 (q - q₀) < r_mid ^ 2 := hq
      have hmem : q ∈ K_rem := ⟨le_of_lt hlt, hnotW⟩
      rw [hne] at hmem; exact hmem
  have hr_next_mem : r_next ∈ I_reach := by
    have hsub : stationaryCylinder4 (euclidBall3 q₀ r_next) ⊆ stationaryCylinder4 W_new :=
      fun _ hx => hB_next_sub hx
    have hsub_in : stationaryCylinder4 (euclidBall3 q₀ r_in) ⊆ stationaryCylinder4 W_orig :=
      fun _ hx => euclidBall3_mono q₀ (le_of_lt hr_in) hs_ge_in hx
    refine ⟨⟨le_trans hs_ge_in (le_of_lt hr_next_gt), hr_next_le⟩, Z_new,
      fun a => ⟨fun μ => ((hZ_new_k a).smooth μ).mono hsub,
                fun x hx u v => (hZ_new_k a).killing x (hsub hx) u v⟩,
      fun a x hx μ => hZ_new_c a x (hsub hx) μ,
      fun a x hx => (hZ_new_orig a x (hsub_in hx)).trans (hZ_star_a a x hx)⟩
  have : r_next ≤ s_star := le_csSup hI_bdd hr_next_mem
  linarith

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
