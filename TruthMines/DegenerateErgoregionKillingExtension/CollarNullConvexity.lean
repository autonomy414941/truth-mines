module

public import TruthMines.DegenerateErgoregionKillingExtension.CollarNormalCoords4

/-!
# Degenerate (`κ = 0`) Rotating Horizon Collar Geometry and `O(R³)` Strict `T`-Null Convexity

Replaces the bifurcate (`κ > 0`) Kruskal collar analysis of Radu (`arXiv:2609.23872v3`, §2.2,
Lemma 2.4 & Proposition 2.5, where all-null convexity `(2.38)` fails geometrically at `κ = 0`)
for any smooth (`C^∞`) 4D stationary pure-vacuum spacetime `S : RotatingDegenerateVacuumExterior4`:

1. **Horizon NHEK Profile Determination from `Ric(g)|_{R=0} = 0`** (formalizing the axisymmetric
   degenerate vacuum horizon classification, cf. Lewandowski–Pawłowski `gr-qc/0208032`,
   Kunduri–Lucietti `arXiv:0806.2051`, and Dunajski–Lucietti `arXiv:2306.17512`): On the
   axisymmetric degenerate (`κ = 0`) `S²` Killing horizon `ℋ = ℝ × ∂Q`, integrating the `R = 0`
   vacuum ODEs shows that the auxiliary integrating factor `G` (`G' = -B_u G`) and `Q = G · P`
   (for the axial-orbit squared norm `P`) are quadratic in the area-moment coordinate (`G''' = Q''' = 0`),
   which together with absence of conical singularities at both poles of `Z_col` fixes the
   Near-Horizon Extremal Kerr (`NHEK`) profiles (`P = U_tot (1 - y²) / (1 + y²)`, `U_tot > 0`, `k = ±1`).
2. **`O(R³)` Strict `T`-Null Convexity & Transverse Ergosurface Annulus**: For the `S¹`-averaged
   stationary collar function `σ = σ_3 ∘ spatialProj4` constructed in `CollarTubularChart4.lean`
   with `R = 0` radial derivative `1 / (1 + y_S(w)²)`, all `R⁰, R¹, R²` Taylor orders of
   `(D²σ)(X, X)` on `T`-orthogonal null tangent vectors cancel identically, and normalized
   subsequential limits converge to the strictly negative `R³` coefficient
   `-16 / (U_tot² (1 + y_*²)³) < 0`, establishing `(D²σ)(X, X) < 0` on a uniform collar
   neighborhood up to and across its transverse intersection with `E₀ = {g(T, T) = 0}`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set
open scoped ContDiff Topology

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-- Validated initial collar package on `Q` replacing Radu `arXiv:2609.23872v3` Proposition 2.5
for a rotating degenerate (`κ = 0`) 4D pure-vacuum Killing horizon collar, using strict
`T`-orthogonal null convexity (`IsStrictlyTNullConvexAt4`) on a neighborhood of
`π⁻¹(∂C₊ ∩ {g(T, T) ≥ 0})` in place of all-null convexity `(2.38)`. -/
structure DegenerateCollarConvexityPackage4 (S : RotatingDegenerateVacuumExterior4) where
  C_minus : Set Vec3
  C_plus : Set Vec3
  W_col' : Set Vec3
  σ : Vec4 → ℝ
  δ_plus : ℝ
  V_ann : Set Vec3
  δ_plus_pos : 0 < δ_plus
  C_minus_open : IsOpen C_minus
  C_plus_open : IsOpen C_plus
  C_plus_connected : IsConnected C_plus
  W_col'_open : IsOpen W_col'
  W_col'_sub : W_col' ⊆ S.W_col
  horizon_sub_W_col' : S.horizonSection3 ⊆ W_col'
  collar_ext_eq : W_col' ∩ S.Q = C_plus
  closure_C_minus_sub : closure C_minus ∩ S.Q ⊆ C_plus
  C_plus_sub_Q : C_plus ⊆ S.Q
  W_col'_flow_invariant : ∀ α : ℝ, ∀ q ∈ W_col', S.spatialFlow3 α q ∈ W_col'
  C_minus_flow_invariant : ∀ α : ℝ, ∀ q ∈ C_minus, S.spatialFlow3 α q ∈ C_minus
  periodic_C_plus_flow :
    IsEffectivePeriodicKillingFlow4 S.Z_col S.Φ_col S.g (stationaryCylinder4 C_plus)
  D0_compact : IsCompact ({q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} \ C_minus)
  H0_compact : IsCompact ({q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} \ C_plus)
  V_ann_open : IsOpen V_ann
  V_ann_sub_Q : V_ann ⊆ S.Q
  V_ann_sub_W_col : V_ann ⊆ S.W_col
  V_ann_closure_compact : IsCompact (closure V_ann)
  V_ann_closure_sub_Q : closure V_ann ⊆ S.Q
  annulus_sub_V :
    (frontier C_plus ∩ {q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}) ⊆ V_ann
  σ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) σ (stationaryCylinder4 V_ann)
  σ_stationary : ∀ x ∈ stationaryCylinder4 V_ann, dirDeriv4 σ x (stationaryVec4 x) = 0
  σ_lt_iff_mem_C_plus :
    ∀ x ∈ stationaryCylinder4 V_ann, σ x < δ_plus ↔ spatialProj4 x ∈ C_plus
  σ_sublevel_in_C_plus :
    ∀ x ∈ stationaryCylinder4 V_ann, σ x < δ_plus → spatialProj4 x ∈ C_plus
  σ_eq_on_frontier :
    ∀ x ∈ stationaryCylinder4 V_ann,
      spatialProj4 x ∈ frontier C_plus → σ x = δ_plus
  σ_strict_T_null_convex :
    ∀ x ∈ stationaryCylinder4 V_ann,
      IsStrictlyTNullConvexAt4 S.g stationaryVec4 (fun y => σ y - σ x) x
  axis_in_C_plus :
    ∃ x_ax ∈ stationaryCylinder4 C_plus, S.Z_col x_ax = 0
  exists_orbit_area_pos_in_C_plus :
    ∃ x_pos ∈ stationaryCylinder4 C_plus,
      S.Z_col x_pos ≠ 0 ∧ 0 < orbitAreaInvariant4 stationaryVec4 S.Z_col S.g x_pos
  component_meets_C_plus :
    let D0 := {q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} \ C_minus
    ∀ q₀ ∈ D0,
      let D := connectedComponentIn D0 q₀
      IsPathConnected (D ∩ {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}) ∧
      (D ∩ {q ∈ S.Q | 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)} ∩ C_plus).Nonempty

/-! ### 1. Mean-value quotient limits and `R`-jet product rules -/

private def rDeriv31 (F : Vec3 × ℝ → ℝ) (p : Vec3 × ℝ) : ℝ :=
  deriv (fun s : ℝ => F (p.1, s)) p.2

private lemma hasDerivAt_and_contDiffOn_rDeriv31
    {U : Set Vec3} {r₀ : ℝ} {F : Vec3 × ℝ → ℝ}
    (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Set.Ioo (-r₀) r₀)) :
    (∀ w ∈ U, ∀ s ∈ Set.Ioo (-r₀) r₀,
      HasDerivAt (fun t : ℝ => F (w, t)) (rDeriv31 F (w, s)) s) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (rDeriv31 F) (U ×ˢ Set.Ioo (-r₀) r₀) := by
  let Ω : Set (Vec3 × ℝ) := U ×ˢ Set.Ioo (-r₀) r₀
  have hΩ : IsOpen Ω := hU.prod isOpen_Ioo
  have hhd_fderiv : ∀ w ∈ U, ∀ s ∈ Set.Ioo (-r₀) r₀,
      HasDerivAt (fun t : ℝ => F (w, t)) (fderiv ℝ F (w, s) ((0 : Vec3), (1 : ℝ))) s := by
    intro w hw s hs
    have hp : (w, s) ∈ Ω := ⟨hw, hs⟩
    have hFd : DifferentiableAt ℝ F (w, s) :=
      ((hF.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hin : HasDerivAt (fun t : ℝ => (w, t)) ((0 : Vec3), (1 : ℝ)) s :=
      (hasDerivAt_const s w).prodMk (hasDerivAt_id s)
    exact hFd.hasFDerivAt.comp_hasDerivAt s hin
  have heq : ∀ p ∈ Ω, rDeriv31 F p = fderiv ℝ F p ((0 : Vec3), (1 : ℝ)) := by
    intro p hp
    exact (hhd_fderiv p.1 hp.1 p.2 hp.2).deriv
  refine ⟨fun w hw s hs => ?_, ?_⟩
  · rw [heq (w, s) ⟨hw, hs⟩]
    exact hhd_fderiv w hw s hs
  · have hfd_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) Ω :=
      hF.fderiv_of_isOpen hΩ (by simp)
    have happ_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × ℝ => fderiv ℝ F p ((0 : Vec3), (1 : ℝ))) Ω :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : Vec3), (1 : ℝ))).contDiff.comp_contDiffOn hfd_cd
    exact happ_cd.congr fun p hp => heq p hp

private lemma mvt_quotient_tendsto_one
    {U : Set Vec3} {r₀ : ℝ} {F : Vec3 × ℝ → ℝ}
    (hU : IsOpen U) (hr₀ : 0 < r₀)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Set.Ioo (-r₀) r₀))
    (hF0 : ∀ w ∈ U ∩ unitSphere3, F (w, 0) = 0)
    {w_star : Vec3} (hw_star : w_star ∈ U ∩ unitSphere3)
    {w_seq : ℕ → Vec3} {R_seq : ℕ → ℝ}
    (hw_lim : Tendsto w_seq atTop (nhds w_star))
    (hR_lim : Tendsto R_seq atTop (nhds 0))
    (hev : ∀ᶠ n in atTop, w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀) :
    Tendsto (fun n => F (w_seq n, R_seq n) / R_seq n) atTop
      (nhds (rDeriv31 F (w_star, 0))) := by
  obtain ⟨hhd, hdF_cd⟩ := hasDerivAt_and_contDiffOn_rDeriv31 hU hF
  have hex : ∀ n : ℕ,
      (w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀) →
      ∃ c : ℝ, 0 < c ∧ c < R_seq n ∧
        F (w_seq n, R_seq n) / R_seq n = rDeriv31 F (w_seq n, c) := by
    intro n ⟨hwn, hRn_pos, hRn_lt⟩
    have hIcc_sub : ∀ t ∈ Set.Icc (0 : ℝ) (R_seq n),
        (w_seq n, t) ∈ U ×ˢ Set.Ioo (-r₀) r₀ := fun t ht =>
      ⟨hwn.1, by linarith only [hr₀, ht.1], by linarith only [ht.2, hRn_lt]⟩
    have hfc : ContinuousOn (fun t : ℝ => F (w_seq n, t)) (Set.Icc 0 (R_seq n)) :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hIcc_sub
    have hff' : ∀ t ∈ Set.Ioo (0 : ℝ) (R_seq n),
        HasDerivAt (fun s : ℝ => F (w_seq n, s)) (rDeriv31 F (w_seq n, t)) t :=
      fun t ht => hhd (w_seq n) hwn.1 t (hIcc_sub t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).2
    obtain ⟨c, ⟨hc0, hcR⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t => F (w_seq n, t)) (fun t => rDeriv31 F (w_seq n, t))
        hRn_pos hfc hff'
    rw [hF0 (w_seq n) hwn, sub_zero, sub_zero] at hslope
    exact ⟨c, hc0, hcR, hslope.symm⟩
  have hseq : ∀ n : ℕ,
      ∃ c : ℝ,
        (w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀ →
          0 < c ∧ c < R_seq n ∧ F (w_seq n, R_seq n) / R_seq n = rDeriv31 F (w_seq n, c)) ∧
        (¬(w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀) → c = 0) := by
    intro n
    by_cases hn : w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀
    · obtain ⟨c, hc⟩ := hex n hn
      exact ⟨c, fun _ => hc, fun hnot => False.elim (hnot hn)⟩
    · exact ⟨0, fun h => False.elim (hn h), fun _ => rfl⟩
  choose c_seq hc_seq using hseq
  have hc_ge : ∀ᶠ n in atTop, 0 ≤ c_seq n :=
    hev.mono fun n hn => le_of_lt ((hc_seq n).1 hn).1
  have hc_le : ∀ᶠ n in atTop, c_seq n ≤ R_seq n :=
    hev.mono fun n hn => le_of_lt ((hc_seq n).1 hn).2.1
  have hc_lim : Tendsto c_seq atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR_lim hc_ge hc_le
  have hΩ_open : IsOpen (U ×ˢ Set.Ioo (-r₀) r₀) := hU.prod isOpen_Ioo
  have hstar_mem : (w_star, (0 : ℝ)) ∈ U ×ˢ Set.Ioo (-r₀) r₀ :=
    ⟨hw_star.1, by linarith only [hr₀], hr₀⟩
  have hd_lim : Tendsto (fun n => rDeriv31 F (w_seq n, c_seq n)) atTop
      (nhds (rDeriv31 F (w_star, 0))) :=
    (hdF_cd.continuousOn.continuousAt (hΩ_open.mem_nhds hstar_mem)).tendsto.comp
      (hw_lim.prodMk_nhds hc_lim)
  refine hd_lim.congr' ?_
  filter_upwards [hev] with n hn
  exact ((hc_seq n).1 hn).2.2.symm

private lemma mvt_quotient_tendsto_two
    {U : Set Vec3} {r₀ : ℝ} {F : Vec3 × ℝ → ℝ}
    (hU : IsOpen U) (hr₀ : 0 < r₀)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Set.Ioo (-r₀) r₀))
    (hF0 : ∀ w ∈ U ∩ unitSphere3, F (w, 0) = 0)
    (hdF0 : ∀ w ∈ U ∩ unitSphere3, rDeriv31 F (w, 0) = 0)
    {w_star : Vec3} (hw_star : w_star ∈ U ∩ unitSphere3)
    {w_seq : ℕ → Vec3} {R_seq : ℕ → ℝ}
    (hw_lim : Tendsto w_seq atTop (nhds w_star))
    (hR_lim : Tendsto R_seq atTop (nhds 0))
    (hev : ∀ᶠ n in atTop, w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀) :
    Tendsto (fun n => F (w_seq n, R_seq n) / R_seq n ^ 2) atTop
      (nhds ((1 / 2 : ℝ) * rDeriv31 (rDeriv31 F) (w_star, 0))) := by
  obtain ⟨hhd, hdF_cd⟩ := hasDerivAt_and_contDiffOn_rDeriv31 hU hF
  have hex : ∀ n : ℕ,
      (w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀) →
      ∃ c : ℝ, 0 < c ∧ c < R_seq n ∧
        F (w_seq n, R_seq n) / R_seq n ^ 2 = (1 / 2 : ℝ) * (rDeriv31 F (w_seq n, c) / c) := by
    intro n ⟨hwn, hRn_pos, hRn_lt⟩
    have hIcc_sub : ∀ t ∈ Set.Icc (0 : ℝ) (R_seq n),
        (w_seq n, t) ∈ U ×ˢ Set.Ioo (-r₀) r₀ := fun t ht =>
      ⟨hwn.1, by linarith only [hr₀, ht.1], by linarith only [ht.2, hRn_lt]⟩
    have hfc : ContinuousOn (fun t : ℝ => F (w_seq n, t)) (Set.Icc 0 (R_seq n)) :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hIcc_sub
    have hff' : ∀ t ∈ Set.Ioo (0 : ℝ) (R_seq n),
        HasDerivAt (fun s : ℝ => F (w_seq n, s)) (rDeriv31 F (w_seq n, t)) t :=
      fun t ht => hhd (w_seq n) hwn.1 t (hIcc_sub t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).2
    have hgg' : ∀ t ∈ Set.Ioo (0 : ℝ) (R_seq n),
        HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := fun t _ => by
      simpa [pow_one] using (hasDerivAt_pow 2 t)
    obtain ⟨c, ⟨hc0, hcR⟩, hratio⟩ :=
      exists_ratio_hasDerivAt_eq_ratio_slope
        (fun t => F (w_seq n, t)) (fun t => rDeriv31 F (w_seq n, t)) hRn_pos hfc hff'
        (fun t => t ^ 2) (fun t => 2 * t) (continuous_pow 2).continuousOn hgg'
    rw [hF0 (w_seq n) hwn] at hratio
    have hR_ne : R_seq n ≠ 0 := ne_of_gt hRn_pos
    have hc_ne : c ≠ 0 := ne_of_gt hc0
    refine ⟨c, hc0, hcR, ?_⟩
    have h1 : F (w_seq n, R_seq n) * (2 * c) = R_seq n ^ 2 * rDeriv31 F (w_seq n, c) := by
      linarith only [hratio]
    field_simp [hR_ne, hc_ne]
    linarith only [h1]
  have hseq : ∀ n : ℕ,
      ∃ c : ℝ,
        w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀ →
          0 < c ∧ c < R_seq n ∧
            F (w_seq n, R_seq n) / R_seq n ^ 2 = (1 / 2 : ℝ) * (rDeriv31 F (w_seq n, c) / c) := by
    intro n
    by_cases hn : w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀
    · obtain ⟨c, hc⟩ := hex n hn
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => False.elim (hn h)⟩
  choose c_seq hc_seq using hseq
  have hc_ge : ∀ᶠ n in atTop, 0 ≤ c_seq n :=
    hev.mono fun n hn => le_of_lt (hc_seq n hn).1
  have hc_le : ∀ᶠ n in atTop, c_seq n ≤ R_seq n :=
    hev.mono fun n hn => le_of_lt (hc_seq n hn).2.1
  have hc_lim : Tendsto c_seq atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR_lim hc_ge hc_le
  have hev_c : ∀ᶠ n in atTop, w_seq n ∈ U ∩ unitSphere3 ∧ 0 < c_seq n ∧ c_seq n < r₀ :=
    hev.mono fun n hn => ⟨hn.1, (hc_seq n hn).1, lt_trans (hc_seq n hn).2.1 hn.2.2⟩
  have h1 := mvt_quotient_tendsto_one hU hr₀ hdF_cd hdF0 hw_star hw_lim hc_lim hev_c
  refine (tendsto_const_nhds.mul h1).congr' ?_
  filter_upwards [hev] with n hn
  exact (hc_seq n hn).2.2.symm

private lemma mvt_quotient_tendsto_three
    {U : Set Vec3} {r₀ : ℝ} {F : Vec3 × ℝ → ℝ}
    (hU : IsOpen U) (hr₀ : 0 < r₀)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Set.Ioo (-r₀) r₀))
    (hF0 : ∀ w ∈ U ∩ unitSphere3, F (w, 0) = 0)
    (hdF0 : ∀ w ∈ U ∩ unitSphere3, rDeriv31 F (w, 0) = 0)
    (hddF0 : ∀ w ∈ U ∩ unitSphere3, rDeriv31 (rDeriv31 F) (w, 0) = 0)
    {w_star : Vec3} (hw_star : w_star ∈ U ∩ unitSphere3)
    {w_seq : ℕ → Vec3} {R_seq : ℕ → ℝ}
    (hw_lim : Tendsto w_seq atTop (nhds w_star))
    (hR_lim : Tendsto R_seq atTop (nhds 0))
    (hev : ∀ᶠ n in atTop, w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀) :
    Tendsto (fun n => F (w_seq n, R_seq n) / R_seq n ^ 3) atTop
      (nhds ((1 / 6 : ℝ) * rDeriv31 (rDeriv31 (rDeriv31 F)) (w_star, 0))) := by
  obtain ⟨hhd, hdF_cd⟩ := hasDerivAt_and_contDiffOn_rDeriv31 hU hF
  have hex : ∀ n : ℕ,
      (w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀) →
      ∃ c : ℝ, 0 < c ∧ c < R_seq n ∧
        F (w_seq n, R_seq n) / R_seq n ^ 3 = (1 / 3 : ℝ) * (rDeriv31 F (w_seq n, c) / c ^ 2) := by
    intro n ⟨hwn, hRn_pos, hRn_lt⟩
    have hIcc_sub : ∀ t ∈ Set.Icc (0 : ℝ) (R_seq n),
        (w_seq n, t) ∈ U ×ˢ Set.Ioo (-r₀) r₀ := fun t ht =>
      ⟨hwn.1, by linarith only [hr₀, ht.1], by linarith only [ht.2, hRn_lt]⟩
    have hfc : ContinuousOn (fun t : ℝ => F (w_seq n, t)) (Set.Icc 0 (R_seq n)) :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hIcc_sub
    have hff' : ∀ t ∈ Set.Ioo (0 : ℝ) (R_seq n),
        HasDerivAt (fun s : ℝ => F (w_seq n, s)) (rDeriv31 F (w_seq n, t)) t :=
      fun t ht => hhd (w_seq n) hwn.1 t (hIcc_sub t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).2
    have hgg' : ∀ t ∈ Set.Ioo (0 : ℝ) (R_seq n),
        HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := fun t _ => by
      simpa using (hasDerivAt_pow 3 t)
    obtain ⟨c, ⟨hc0, hcR⟩, hratio⟩ :=
      exists_ratio_hasDerivAt_eq_ratio_slope
        (fun t => F (w_seq n, t)) (fun t => rDeriv31 F (w_seq n, t)) hRn_pos hfc hff'
        (fun t => t ^ 3) (fun t => 3 * t ^ 2) (continuous_pow 3).continuousOn hgg'
    rw [hF0 (w_seq n) hwn] at hratio
    have hR_ne : R_seq n ≠ 0 := ne_of_gt hRn_pos
    have hc_ne : c ≠ 0 := ne_of_gt hc0
    refine ⟨c, hc0, hcR, ?_⟩
    have h1 : F (w_seq n, R_seq n) * (3 * c ^ 2) = R_seq n ^ 3 * rDeriv31 F (w_seq n, c) := by
      have h03 : (0 : ℝ) ^ 3 = 0 := by norm_num
      rw [h03] at hratio
      linarith only [hratio]
    field_simp [hR_ne, hc_ne]
    linarith only [h1]
  have hseq : ∀ n : ℕ,
      ∃ c : ℝ,
        w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀ →
          0 < c ∧ c < R_seq n ∧
            F (w_seq n, R_seq n) / R_seq n ^ 3 = (1 / 3 : ℝ) * (rDeriv31 F (w_seq n, c) / c ^ 2) := by
    intro n
    by_cases hn : w_seq n ∈ U ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < r₀
    · obtain ⟨c, hc⟩ := hex n hn
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => False.elim (hn h)⟩
  choose c_seq hc_seq using hseq
  have hc_ge : ∀ᶠ n in atTop, 0 ≤ c_seq n :=
    hev.mono fun n hn => le_of_lt (hc_seq n hn).1
  have hc_le : ∀ᶠ n in atTop, c_seq n ≤ R_seq n :=
    hev.mono fun n hn => le_of_lt (hc_seq n hn).2.1
  have hc_lim : Tendsto c_seq atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR_lim hc_ge hc_le
  have hev_c : ∀ᶠ n in atTop, w_seq n ∈ U ∩ unitSphere3 ∧ 0 < c_seq n ∧ c_seq n < r₀ :=
    hev.mono fun n hn => ⟨hn.1, (hc_seq n hn).1, lt_trans (hc_seq n hn).2.1 hn.2.2⟩
  have h2 := mvt_quotient_tendsto_two hU hr₀ hdF_cd hdF0 hddF0 hw_star hw_lim hc_lim hev_c
  have hgoal_eq :
      (1 / 6 : ℝ) * rDeriv31 (rDeriv31 (rDeriv31 F)) (w_star, 0) =
        (1 / 3 : ℝ) * ((1 / 2 : ℝ) * rDeriv31 (rDeriv31 (rDeriv31 F)) (w_star, 0)) := by ring
  rw [hgoal_eq]
  refine (tendsto_const_nhds.mul h2).congr' ?_
  filter_upwards [hev] with n hn
  exact (hc_seq n hn).2.2.symm

private lemma deriv_mul_on_Ioo {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ s ∈ U, deriv (fun t => f t * g t) s = deriv f s * g s + f s * deriv g s := by
  intro s hs
  exact ((hasDerivAt_deriv_on_open hU hf hs).mul (hasDerivAt_deriv_on_open hU hg hs)).deriv

private lemma deriv2_mul_on_Ioo {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ s ∈ U,
      deriv (deriv (fun t => f t * g t)) s =
        deriv (deriv f) s * g s + 2 * deriv f s * deriv g s + f s * deriv (deriv g) s := by
  intro s hs
  have hdf := contDiffOn_deriv_of_isOpen hU hf
  have hdg := contDiffOn_deriv_of_isOpen hU hg
  have hev : deriv (fun t => f t * g t) =ᶠ[nhds s]
      fun t => deriv f t * g t + f t * deriv g t := by
    filter_upwards [hU.mem_nhds hs] with t ht
    exact deriv_mul_on_Ioo hU hf hg t ht
  rw [hev.deriv_eq]
  have h1 := (hasDerivAt_deriv_on_open hU hdf hs).fun_mul (hasDerivAt_deriv_on_open hU hg hs)
  have h2 := (hasDerivAt_deriv_on_open hU hf hs).fun_mul (hasDerivAt_deriv_on_open hU hdg hs)
  rw [(h1.fun_add h2).deriv]
  ring

private lemma deriv3_mul_at_zero_of_vanish {r₀ : ℝ} (hr₀ : 0 < r₀) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo (-r₀) r₀))
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioo (-r₀) r₀))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hvan : deriv f 0 = 0 ∨ deriv g 0 = 0) :
    f 0 * g 0 = 0 ∧
    deriv (fun t => f t * g t) 0 = 0 ∧
    deriv (deriv (fun t => f t * g t)) 0 = 0 ∧
    deriv (deriv (deriv (fun t => f t * g t))) 0 =
      3 * deriv (deriv f) 0 * deriv g 0 + 3 * deriv f 0 * deriv (deriv g) 0 := by
  let U : Set ℝ := Set.Ioo (-r₀) r₀
  have hU : IsOpen U := isOpen_Ioo
  have h0 : (0 : ℝ) ∈ U := ⟨by linarith only [hr₀], hr₀⟩
  have hdf := contDiffOn_deriv_of_isOpen hU hf
  have hdg := contDiffOn_deriv_of_isOpen hU hg
  have hddf := contDiffOn_deriv_of_isOpen hU hdf
  have hddg := contDiffOn_deriv_of_isOpen hU hdg
  have hd0 : deriv (fun t => f t * g t) 0 = 0 := by
    rw [deriv_mul_on_Ioo hU hf hg 0 h0, hf0, hg0]; ring
  have hdd0 : deriv (deriv (fun t => f t * g t)) 0 = 0 := by
    rw [deriv2_mul_on_Ioo hU hf hg 0 h0, hf0, hg0]
    rcases hvan with hdf0 | hdg0
    · rw [hdf0]; ring
    · rw [hdg0]; ring
  have hev2 : deriv (deriv (fun t => f t * g t)) =ᶠ[nhds 0]
      fun s => deriv (deriv f) s * g s + 2 * deriv f s * deriv g s + f s * deriv (deriv g) s := by
    filter_upwards [hU.mem_nhds h0] with s hs
    exact deriv2_mul_on_Ioo hU hf hg s hs
  refine ⟨by rw [hf0, zero_mul], hd0, hdd0, ?_⟩
  rw [hev2.deriv_eq]
  have h1 := (hasDerivAt_deriv_on_open hU hddf h0).fun_mul (hasDerivAt_deriv_on_open hU hg h0)
  have h2 : HasDerivAt (fun s => 2 * deriv f s * deriv g s)
      ((2 * deriv (deriv f) 0) * deriv g 0 + (2 * deriv f 0) * deriv (deriv g) 0) 0 :=
    ((hasDerivAt_deriv_on_open hU hdf h0).const_mul 2).fun_mul (hasDerivAt_deriv_on_open hU hdg h0)
  have h3 := (hasDerivAt_deriv_on_open hU hf h0).fun_mul (hasDerivAt_deriv_on_open hU hddg h0)
  rw [((h1.fun_add h2).fun_add h3).deriv, hf0, hg0]
  ring

private lemma deriv_fin_sum_on_Ioo {ι : Type*} (s : Finset ι) {U : Set ℝ} (hU : IsOpen U)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) :
    ∀ t ∈ U, deriv (fun u => ∑ i ∈ s, f i u) t = ∑ i ∈ s, deriv (f i) t := by
  intro t ht
  exact (HasDerivAt.fun_sum fun i hi => hasDerivAt_deriv_on_open hU (hf i hi) ht).deriv

/-! ### 2. Exact 2D NHEK profile jets and 4-generator integer polynomial identity -/

private lemma nhek_s1_jets2 {Y : Vec2 → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y (Metric.ball 0 r₀)) :
    let S1 : Vec2 → ℝ := fun x => 1 / (1 + Y x ^ 2)
    let y₀ : ℝ := Y 0
    S1 0 = 1 / (1 + y₀ ^ 2) ∧
    (∀ a : Fin 2,
      pderiv2 a S1 0 = -(2 * y₀ / (1 + y₀ ^ 2) ^ 2) * pderiv2 a Y 0) ∧
    (∀ a b : Fin 2,
      pderiv2 a (pderiv2 b S1) 0 =
        (2 * (3 * y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 3) * pderiv2 a Y 0 * pderiv2 b Y 0 -
        (2 * y₀ / (1 + y₀ ^ 2) ^ 2) * pderiv2 a (pderiv2 b Y) 0) := by
  intro S1 y₀
  let B : Set Vec2 := Metric.ball 0 r₀
  have h0_B : (0 : Vec2) ∈ B := Metric.mem_ball_self hr₀
  have hden_pos : ∀ x : Vec2, 0 < 1 + Y x ^ 2 :=
    fun x => add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hpY_cd : ∀ b : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv2 b Y) B :=
    fun b => contDiffOn_pderiv2_top b Metric.isOpen_ball hY_cd
  have hc1_hd : ∀ x ∈ B,
      HasFDerivAt S1 ((-(2 * Y x / (1 + Y x ^ 2) ^ 2)) • fderiv ℝ Y x) x := by
    intro x hx
    have hY_at : DifferentiableAt ℝ Y x :=
      ((hY_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hden_hd : HasFDerivAt (fun z : Vec2 => 1 + Y z ^ 2)
        ((2 * Y x) • fderiv ℝ Y x) x := by
      have hsq := hY_at.hasFDerivAt.fun_mul hY_at.hasFDerivAt
      have hfn : (fun z : Vec2 => 1 + Y z ^ 2) = fun z : Vec2 => 1 + Y z * Y z := by
        ext z; ring
      rw [hfn]
      refine ((hasFDerivAt_const (1 : ℝ) x).add hsq).congr_fderiv ?_
      ext v; simp; ring
    have hinv := (hasDerivAt_inv (ne_of_gt (hden_pos x))).hasFDerivAt.comp x hden_hd
    have hfn2 : S1 = fun z : Vec2 => (1 + Y z ^ 2)⁻¹ := by
      ext z; dsimp only [S1]; exact one_div _
    rw [hfn2]
    refine hinv.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hne : 1 + Y x ^ 2 ≠ 0 := ne_of_gt (hden_pos x)
    field_simp [hne]
  have hpS1_eq : ∀ b : Fin 2, ∀ x ∈ B,
      pderiv2 b S1 x = -(2 * Y x / (1 + Y x ^ 2) ^ 2) * pderiv2 b Y x := by
    intro b x hx
    unfold pderiv2
    rw [(hc1_hd x hx).fderiv]
    simp [smul_eq_mul]
  refine ⟨rfl, fun a => hpS1_eq a 0 h0_B, fun a b => ?_⟩
  let C : Vec2 → ℝ := fun x => -(2 * Y x / (1 + Y x ^ 2) ^ 2)
  have hev : pderiv2 b S1 =ᶠ[nhds (0 : Vec2)] fun x => C x * pderiv2 b Y x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
    exact hpS1_eq b x hx
  change (fderiv ℝ (pderiv2 b S1) 0) (basisVec2 a) = _
  rw [hev.fderiv_eq]
  have hY0_at : DifferentiableAt ℝ Y 0 :=
    ((hY_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0_B)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hpY0_at : DifferentiableAt ℝ (pderiv2 b Y) 0 :=
    (((hpY_cd b).contDiffAt (Metric.isOpen_ball.mem_nhds h0_B)).of_le (by simp)).differentiableAt
      one_ne_zero
  have h1d : HasDerivAt (fun y : ℝ => -(2 * y / (1 + y ^ 2) ^ 2))
      (2 * (3 * y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 3) y₀ := by
    have hnum : HasDerivAt (fun y : ℝ => -2 * y) (-2) y₀ := by
      simpa using (hasDerivAt_id y₀).const_mul (-2 : ℝ)
    have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y₀) y₀ := by
      simpa [pow_one] using (hasDerivAt_pow 2 y₀).const_add 1
    have hden2 : HasDerivAt (fun y : ℝ => (1 + y ^ 2) ^ 2) (2 * (1 + y₀ ^ 2) * (2 * y₀)) y₀ := by
      have hfn2 : (fun y : ℝ => (1 + y ^ 2) ^ 2) = fun y : ℝ => (1 + y ^ 2) * (1 + y ^ 2) := by
        ext y; ring
      rw [hfn2]
      exact (hq.fun_mul hq).congr_deriv (by ring)
    have hne : (1 + y₀ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (hden_pos 0))
    have hdiv := hnum.div hden2 hne
    have hfn : (fun y : ℝ => -(2 * y / (1 + y ^ 2) ^ 2)) =
        fun y : ℝ => (-2 * y) / (1 + y ^ 2) ^ 2 := by ext y; ring
    rw [hfn]
    refine hdiv.congr_deriv ?_
    have hne1 : 1 + y₀ ^ 2 ≠ 0 := ne_of_gt (hden_pos 0)
    field_simp [hne1]; ring
  have hC_hd : HasFDerivAt C
      ((2 * (3 * y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 3) • fderiv ℝ Y 0) 0 := by
    have hc := h1d.hasFDerivAt.comp (0 : Vec2) hY0_at.hasFDerivAt
    refine hc.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm]
  have hprod_hd := hC_hd.fun_mul hpY0_at.hasFDerivAt
  rw [hprod_hd.fderiv]
  dsimp only [C, y₀, pderiv2]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma nhek_A_jets2 {Y : Vec2 → ℝ} {r₀ U_tot : ℝ} (hr₀ : 0 < r₀) (hU : 0 < U_tot)
    (hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y (Metric.ball 0 r₀)) :
    let A_fn : Vec2 → ℝ := fun x =>
      4 * (Y x ^ 4 + 6 * Y x ^ 2 - 3) / (U_tot * (1 + Y x ^ 2) ^ 3)
    let y₀ : ℝ := Y 0
    ∀ a : Fin 2,
      pderiv2 a A_fn 0 =
        -(8 * y₀ * (y₀ ^ 4 + 10 * y₀ ^ 2 - 15) / (U_tot * (1 + y₀ ^ 2) ^ 4)) *
          pderiv2 a Y 0 := by
  intro A_fn y₀ a
  have h0_B : (0 : Vec2) ∈ Metric.ball (0 : Vec2) r₀ := Metric.mem_ball_self hr₀
  have hY0_at : DifferentiableAt ℝ Y 0 :=
    ((hY_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0_B)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hden0 : 0 < 1 + y₀ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hUne : U_tot ≠ 0 := ne_of_gt hU
  have hdne : 1 + y₀ ^ 2 ≠ 0 := ne_of_gt hden0
  have h1d : HasDerivAt
      (fun y : ℝ => 4 * (y ^ 4 + 6 * y ^ 2 - 3) / (U_tot * (1 + y ^ 2) ^ 3))
      (-(8 * y₀ * (y₀ ^ 4 + 10 * y₀ ^ 2 - 15) / (U_tot * (1 + y₀ ^ 2) ^ 4))) y₀ := by
    have hnum : HasDerivAt (fun y : ℝ => 4 * (y ^ 4 + 6 * y ^ 2 - 3))
        (4 * (4 * y₀ ^ 3 + 12 * y₀)) y₀ := by
      have hp4 : HasDerivAt (fun y : ℝ => y ^ 4) (4 * y₀ ^ 3) y₀ := by
        simpa using hasDerivAt_pow 4 y₀
      have hp2 : HasDerivAt (fun y : ℝ => 6 * y ^ 2) (12 * y₀) y₀ := by
        have h := (hasDerivAt_pow 2 y₀).const_mul 6
        simpa [pow_one] using h.congr_deriv (by ring)
      exact ((hp4.add hp2).sub_const 3).const_mul 4
    have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y₀) y₀ := by
      simpa [pow_one] using (hasDerivAt_pow 2 y₀).const_add 1
    have hden : HasDerivAt (fun y : ℝ => U_tot * (1 + y ^ 2) ^ 3)
        (U_tot * (3 * (1 + y₀ ^ 2) ^ 2 * (2 * y₀))) y₀ := by
      have h3 := (hq.pow 3).const_mul U_tot
      simpa using h3.congr_deriv (by ring)
    have hden_ne : U_tot * (1 + y₀ ^ 2) ^ 3 ≠ 0 := mul_ne_zero hUne (pow_ne_zero 3 hdne)
    refine (hnum.div hden hden_ne).congr_deriv ?_
    field_simp [hUne, hdne]; ring
  unfold pderiv2
  have hc := h1d.hasFDerivAt.comp (0 : Vec2) hY0_at.hasFDerivAt
  change (fderiv ℝ A_fn 0) (basisVec2 a) = _
  have hfeq : A_fn = (fun y : ℝ => 4 * (y ^ 4 + 6 * y ^ 2 - 3) / (U_tot * (1 + y ^ 2) ^ 3)) ∘ Y :=
    rfl
  rw [hfeq, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  change _ = -(8 * y₀ * (y₀ ^ 4 + 10 * y₀ ^ 2 - 15) / (U_tot * (1 + y₀ ^ 2) ^ 4)) *
    (fderiv ℝ Y 0) (basisVec2 a)
  ring

private lemma nhek_om_jets2 {Y G Z : Vec2 → ℝ} {r₀ U_tot k : ℝ} (hr₀ : 0 < r₀) (hU : 0 < U_tot)
    (hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y (Metric.ball 0 r₀))
    (hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) G (Metric.ball 0 r₀))
    (hZ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z (Metric.ball 0 r₀)) :
    let om_fn : Vec2 → ℝ := fun x =>
      -(2 * Y x / (1 + Y x ^ 2)) * G x + (4 * k / (U_tot * (1 + Y x ^ 2))) * Z x
    let y₀ : ℝ := Y 0
    ∀ b : Fin 2,
      pderiv2 b om_fn 0 =
        (2 * (y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 2) * pderiv2 b Y 0 * G 0 -
        (2 * y₀ / (1 + y₀ ^ 2)) * pderiv2 b G 0 -
        (8 * k * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2)) * pderiv2 b Y 0 * Z 0 +
        (4 * k / (U_tot * (1 + y₀ ^ 2))) * pderiv2 b Z 0 := by
  intro om_fn y₀ b
  have h0_B : (0 : Vec2) ∈ Metric.ball (0 : Vec2) r₀ := Metric.mem_ball_self hr₀
  have hY0 : DifferentiableAt ℝ Y 0 :=
    ((hY_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0_B)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hG0 : DifferentiableAt ℝ G 0 :=
    ((hG_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0_B)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hZ0 : DifferentiableAt ℝ Z 0 :=
    ((hZ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0_B)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hden0 : 0 < 1 + y₀ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hdne : 1 + y₀ ^ 2 ≠ 0 := ne_of_gt hden0
  have hUne : U_tot ≠ 0 := ne_of_gt hU
  have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y₀) y₀ := by
    simpa [pow_one] using (hasDerivAt_pow 2 y₀).const_add 1
  have hc1_1d : HasDerivAt (fun y : ℝ => -(2 * y / (1 + y ^ 2)))
      (2 * (y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 2) y₀ := by
    have hnum : HasDerivAt (fun y : ℝ => -2 * y) (-2) y₀ := by
      simpa using (hasDerivAt_id y₀).const_mul (-2 : ℝ)
    have hfn : (fun y : ℝ => -(2 * y / (1 + y ^ 2))) = fun y : ℝ => (-2 * y) / (1 + y ^ 2) := by
      ext y; ring
    rw [hfn]
    refine (hnum.div hq hdne).congr_deriv ?_
    field_simp [hdne]; ring
  have hc2_1d : HasDerivAt (fun y : ℝ => 4 * k / (U_tot * (1 + y ^ 2)))
      (-(8 * k * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2))) y₀ := by
    have hnum : HasDerivAt (fun _ : ℝ => 4 * k) 0 y₀ := hasDerivAt_const y₀ (4 * k)
    have hden : HasDerivAt (fun y : ℝ => U_tot * (1 + y ^ 2)) (U_tot * (2 * y₀)) y₀ :=
      hq.const_mul U_tot
    refine (hnum.div hden (mul_ne_zero hUne hdne)).congr_deriv ?_
    field_simp [hUne, hdne]; ring
  have hc1_hd := hc1_1d.hasFDerivAt.comp (0 : Vec2) hY0.hasFDerivAt
  have hc2_hd := hc2_1d.hasFDerivAt.comp (0 : Vec2) hY0.hasFDerivAt
  have hom_hd := (hc1_hd.fun_mul hG0.hasFDerivAt).fun_add (hc2_hd.fun_mul hZ0.hasFDerivAt)
  change (fderiv ℝ om_fn 0) (basisVec2 b) = _
  have hom_eq : om_fn = fun x =>
      ((fun y : ℝ => -(2 * y / (1 + y ^ 2))) ∘ Y) x * G x +
      ((fun y : ℝ => 4 * k / (U_tot * (1 + y ^ 2))) ∘ Y) x * Z x := rfl
  rw [hom_eq, hom_hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  dsimp only [Function.comp_apply, y₀, pderiv2]
  ring

/-- Exact 4-generator integer polynomial identity over `ℤ[ρ, ξ₀, ξ₁, z₀, z₁, k, y₀, U_tot]`
showing that for every `y₀ ∈ ℝ` (including both poles `y₀ = ±1`, with zero `1 - y₀²` denominators),
the `O(R³)` covariant Hessian coefficient `c_3` on `T`-orthogonal null vectors tangent to `{σ = c}`
equals `-16 / (U_tot² (1 + y₀²)³) < 0`. -/
private lemma nhek_hessian_c3_eq
    {U_tot k y₀ z₀ z₁ ρ ξ₀ ξ₁ : ℝ}
    (hU : 0 < U_tot) (hk : k ^ 2 = 1)
    (hPz : z₀ ^ 2 + z₁ ^ 2 = U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2))
    (htang : (1 / (1 + y₀ ^ 2)) * ρ +
      (-(2 * y₀ / (1 + y₀ ^ 2) ^ 2) * ((2 / U_tot) * z₁)) * ξ₀ +
      (-(2 * y₀ / (1 + y₀ ^ 2) ^ 2) * (-(2 / U_tot) * z₀)) * ξ₁ = 0)
    (horth : 4 * k * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) ^ 2 + z₀ * ξ₀ + z₁ * ξ₁ = 0) :
    let Y_x0 := (2 / U_tot) * z₁
    let Y_x1 := -(2 / U_tot) * z₀
    let Y_x00 := -(8 * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2))
    let Y_x11 := -(8 * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2))
    let Z1_x0 := -4 * y₀ / (1 + y₀ ^ 2) ^ 2
    let Z0_x1 := 4 * y₀ / (1 + y₀ ^ 2) ^ 2
    let s1 := 1 / (1 + y₀ ^ 2)
    let s1_0 := -(2 * y₀ / (1 + y₀ ^ 2) ^ 2) * Y_x0
    let s1_1 := -(2 * y₀ / (1 + y₀ ^ 2) ^ 2) * Y_x1
    let s1_00 := (2 * (3 * y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 3) * Y_x0 * Y_x0 -
      (2 * y₀ / (1 + y₀ ^ 2) ^ 2) * Y_x00
    let s1_01 := (2 * (3 * y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 3) * Y_x0 * Y_x1
    let s1_11 := (2 * (3 * y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 3) * Y_x1 * Y_x1 -
      (2 * y₀ / (1 + y₀ ^ 2) ^ 2) * Y_x11
    let A0 := 4 * (y₀ ^ 4 + 6 * y₀ ^ 2 - 3) / (U_tot * (1 + y₀ ^ 2) ^ 3)
    let A_0 := -(8 * y₀ * (y₀ ^ 4 + 10 * y₀ ^ 2 - 15) / (U_tot * (1 + y₀ ^ 2) ^ 4)) * Y_x0
    let A_1 := -(8 * y₀ * (y₀ ^ 4 + 10 * y₀ ^ 2 - 15) / (U_tot * (1 + y₀ ^ 2) ^ 4)) * Y_x1
    let om0 := -(2 * y₀ / (1 + y₀ ^ 2)) * Y_x0 + (4 * k / (U_tot * (1 + y₀ ^ 2))) * z₀
    let om1 := -(2 * y₀ / (1 + y₀ ^ 2)) * Y_x1 + (4 * k / (U_tot * (1 + y₀ ^ 2))) * z₁
    let om0_0 := (2 * (y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 2) * Y_x0 * Y_x0 -
      (2 * y₀ / (1 + y₀ ^ 2)) * Y_x00 -
      (8 * k * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2)) * Y_x0 * z₀
    let om0_1 := (2 * (y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 2) * Y_x1 * Y_x0 -
      (8 * k * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2)) * Y_x1 * z₀ +
      (4 * k / (U_tot * (1 + y₀ ^ 2))) * Z0_x1
    let om1_0 := (2 * (y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 2) * Y_x0 * Y_x1 -
      (8 * k * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2)) * Y_x0 * z₁ +
      (4 * k / (U_tot * (1 + y₀ ^ 2))) * Z1_x0
    let om1_1 := (2 * (y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 2) * Y_x1 * Y_x1 -
      (2 * y₀ / (1 + y₀ ^ 2)) * Y_x11 -
      (8 * k * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2)) * Y_x1 * z₁
    let H00_3 := -(A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) * A0 -
      (1 / 2 : ℝ) * (s1_0 - om0 * s1) * A_0 - (1 / 2 : ℝ) * (s1_1 - om1 * s1) * A_1
    let H01_1 := A0 * s1 + (1 / 2 : ℝ) * om0 * (om0 * s1 - s1_0) +
      (1 / 2 : ℝ) * om1 * (om1 * s1 - s1_1)
    let H02_2 := (1 / 2 : ℝ) * A_0 * s1 +
      (1 / 2 : ℝ) * om0 * (A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) -
      (1 / 2 : ℝ) * (s1_1 - om1 * s1) * (om1_0 - om0_1)
    let H03_2 := (1 / 2 : ℝ) * A_1 * s1 +
      (1 / 2 : ℝ) * om1 * (A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) -
      (1 / 2 : ℝ) * (s1_0 - om0 * s1) * (om0_1 - om1_0)
    let H12_0 := s1_0 - (1 / 2 : ℝ) * om0 * s1
    let H13_0 := s1_1 - (1 / 2 : ℝ) * om1 * s1
    let H22_1 := s1_00 - om0_0 * s1
    let H23_1 := s1_01 - (1 / 2 : ℝ) * (om1_0 + om0_1) * s1
    let H33_1 := s1_11 - om1_1 * s1
    H00_3 + 2 * H01_1 * ρ + 2 * H02_2 * ξ₀ + 2 * H03_2 * ξ₁ +
      2 * H12_0 * ρ * ξ₀ + 2 * H13_0 * ρ * ξ₁ +
      H22_1 * ξ₀ ^ 2 + 2 * H23_1 * ξ₀ * ξ₁ + H33_1 * ξ₁ ^ 2 =
      -16 / (U_tot ^ 2 * (1 + y₀ ^ 2) ^ 3) := by
  intro Y_x0 Y_x1 Y_x00 Y_x11 Z1_x0 Z0_x1 s1 s1_0 s1_1 s1_00 s1_01 s1_11
    A0 A_0 A_1 om0 om1 om0_0 om0_1 om1_0 om1_1
    H00_3 H01_1 H02_2 H03_2 H12_0 H13_0 H22_1 H23_1 H33_1
  have hUne : U_tot ≠ 0 := ne_of_gt hU
  have hd_pos : 0 < 1 + y₀ ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hd_ne : 1 + y₀ ^ 2 ≠ 0 := ne_of_gt hd_pos
  let P : ℝ := z₀ * ξ₀ + z₁ * ξ₁
  let Q : ℝ := z₁ * ξ₀ - z₀ * ξ₁
  let Pz : ℝ := z₀ ^ 2 + z₁ ^ 2
  have hg1 : U_tot * (y₀ ^ 2 + 1) * ρ - 4 * y₀ * Q = 0 := by
    have hmul := congr_arg (fun t => U_tot * (1 + y₀ ^ 2) ^ 2 * t) htang
    dsimp only [Q] at *
    have hrew : U_tot * (1 + y₀ ^ 2) ^ 2 *
        ((1 / (1 + y₀ ^ 2)) * ρ +
          (-(2 * y₀ / (1 + y₀ ^ 2) ^ 2) * ((2 / U_tot) * z₁)) * ξ₀ +
          (-(2 * y₀ / (1 + y₀ ^ 2) ^ 2) * (-(2 / U_tot) * z₀)) * ξ₁) =
        U_tot * (y₀ ^ 2 + 1) * ρ - 4 * y₀ * (z₁ * ξ₀ - z₀ * ξ₁) := by
      field_simp [hUne, hd_ne]; ring
    rwa [mul_zero, hrew] at hmul
  have hg3 : 4 * k * (1 - y₀ ^ 2) + (y₀ ^ 2 + 1) ^ 2 * P = 0 := by
    have hmul := congr_arg (fun t => (1 + y₀ ^ 2) ^ 2 * t) horth
    dsimp only [P] at *
    have hrew : (1 + y₀ ^ 2) ^ 2 *
        (4 * k * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) ^ 2 + z₀ * ξ₀ + z₁ * ξ₁) =
        4 * k * (1 - y₀ ^ 2) + (y₀ ^ 2 + 1) ^ 2 * (z₀ * ξ₀ + z₁ * ξ₁) := by
      field_simp [hd_ne]; ring
    rwa [mul_zero, hrew] at hmul
  have hg4 : (y₀ ^ 2 + 1) * Pz + U_tot * (y₀ ^ 2 - 1) = 0 := by
    have hmul := congr_arg (fun t => (1 + y₀ ^ 2) * t) hPz
    have hrew : (1 + y₀ ^ 2) * (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2)) = U_tot * (1 - y₀ ^ 2) := by
      field_simp [hd_ne]
    rw [hrew] at hmul
    dsimp only [Pz]
    linarith only [hmul]
  have hg5 : k ^ 2 - 1 = 0 := by linarith only [hk]
  let q₁ : ℝ := 4 * (y₀ ^ 2 + 1) ^ 2 *
    (-U_tot * k * (y₀ ^ 2 + 1) ^ 2 * P - U_tot * y₀ * (y₀ ^ 2 + 1) ^ 2 * Q +
      2 * U_tot * (y₀ ^ 4 + 6 * y₀ ^ 2 - 3) + 4 * k ^ 2 * (y₀ ^ 2 + 1) * Pz)
  let q₃ : ℝ := 16 * k * (U_tot * (y₀ ^ 4 + 6 * y₀ ^ 2 - 3) + 4 * k ^ 2 * (y₀ ^ 2 + 1) * Pz)
  let q₄ : ℝ := 64 * k ^ 2 *
    (4 * k ^ 2 * (y₀ ^ 2 - 1) - y₀ * (y₀ ^ 2 + 1) ^ 2 * Q - (y₀ ^ 4 + 6 * y₀ ^ 2 - 3))
  let q₅ : ℝ := -64 * U_tot *
    (4 * k ^ 2 * (y₀ ^ 2 - 1) ^ 2 - y₀ * (y₀ ^ 2 + 1) ^ 2 * (y₀ ^ 2 - 3) * Q -
      2 * (y₀ ^ 2 - 1) * (y₀ ^ 4 + 4 * y₀ ^ 2 - 1))
  let c3 : ℝ := H00_3 + 2 * H01_1 * ρ + 2 * H02_2 * ξ₀ + 2 * H03_2 * ξ₁ +
    2 * H12_0 * ρ * ξ₀ + 2 * H13_0 * ρ * ξ₁ +
    H22_1 * ξ₀ ^ 2 + 2 * H23_1 * ξ₀ * ξ₁ + H33_1 * ξ₁ ^ 2
  have hid : U_tot ^ 3 * (y₀ ^ 2 + 1) ^ 7 * (c3 + 16 / (U_tot ^ 2 * (1 + y₀ ^ 2) ^ 3)) =
      q₁ * (U_tot * (y₀ ^ 2 + 1) * ρ - 4 * y₀ * Q) +
      q₃ * (4 * k * (1 - y₀ ^ 2) + (y₀ ^ 2 + 1) ^ 2 * P) +
      q₄ * ((y₀ ^ 2 + 1) * Pz + U_tot * (y₀ ^ 2 - 1)) +
      q₅ * (k ^ 2 - 1) := by
    dsimp only [c3, H00_3, H01_1, H02_2, H03_2, H12_0, H13_0, H22_1, H23_1, H33_1,
      s1, s1_0, s1_1, s1_00, s1_01, s1_11, A0, A_0, A_1,
      om0, om1, om0_0, om0_1, om1_0, om1_1,
      Y_x0, Y_x1, Y_x00, Y_x11, Z1_x0, Z0_x1, q₁, q₃, q₄, q₅, P, Q, Pz]
    have hd_ne' : y₀ ^ 2 + 1 ≠ 0 := by linarith only [hd_pos]
    field_simp [hUne, hd_ne, hd_ne']
    ring
  rw [hg1, hg3, hg4, hg5] at hid
  simp only [mul_zero, add_zero] at hid
  have hfac_ne : U_tot ^ 3 * (y₀ ^ 2 + 1) ^ 7 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hUne) (pow_ne_zero 7 (by linarith only [hd_pos]))
  have hc3_zero : c3 + 16 / (U_tot ^ 2 * (1 + y₀ ^ 2) ^ 3) = 0 :=
    (mul_eq_zero.mp hid).resolve_left hfac_ne
  have hc3_val : c3 = -16 / (U_tot ^ 2 * (1 + y₀ ^ 2) ^ 3) := by
    have hneg : -(16 / (U_tot ^ 2 * (1 + y₀ ^ 2) ^ 3)) = -16 / (U_tot ^ 2 * (1 + y₀ ^ 2) ^ 3) :=
      (neg_div (U_tot ^ 2 * (1 + y₀ ^ 2) ^ 3) 16).symm
    linarith only [hc3_zero, hneg]
  exact hc3_val

/-! ### 3. Corotating 2-hemisphere normal chart and `R = 0` covariant Hessian jets -/

private def fin2To4 (a : Fin 2) : Fin 4 :=
  if a = 0 then 2 else 3

private def proj23 (y : Vec4) : Vec2 :=
  ![y 2, y 3]

private def embed23 (x : Vec2) : Vec4 :=
  ![0, 0, x 0, x 1]

private def rayEmbed1 (R : ℝ) : Vec4 :=
  ![0, R, 0, 0]

private lemma contDiff_proj23 : ContDiff ℝ (⊤ : ℕ∞) proj23 := by
  rw [contDiff_pi]
  intro a
  fin_cases a <;> simp only [proj23, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (coordCLM4 2).contDiff
  · exact (coordCLM4 3).contDiff

private lemma contDiff_embed23 : ContDiff ℝ (⊤ : ℕ∞) embed23 := by
  rw [contDiff_pi]
  intro μ
  fin_cases μ <;> simp only [embed23, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  · exact contDiff_const
  · exact contDiff_const
  · exact (coordCLM2 0).contDiff
  · exact (coordCLM2 1).contDiff

private lemma contDiff_rayEmbed1 : ContDiff ℝ (⊤ : ℕ∞) rayEmbed1 := by
  rw [contDiff_pi]
  intro μ
  fin_cases μ <;> simp only [rayEmbed1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  · exact contDiff_const
  · exact contDiff_id
  · exact contDiff_const
  · exact contDiff_const

private lemma proj23_embed23 (x : Vec2) : proj23 (embed23 x) = x := by
  ext a; fin_cases a <;> rfl

private lemma proj23_rayEmbed1 (R : ℝ) : proj23 (rayEmbed1 R) = 0 := by
  ext a; fin_cases a <;> rfl

private lemma embed23_zero_eq_rayEmbed1_zero : embed23 0 = (0 : Vec4) ∧ rayEmbed1 0 = (0 : Vec4) := by
  constructor <;> (ext μ; fin_cases μ <;> rfl)

private lemma hasDerivAt_rayEmbed1 (R : ℝ) :
    HasDerivAt rayEmbed1 (basisVec4 1) R := by
  apply hasDerivAt_vec4_of_coords
  intro μ
  fin_cases μ <;> simp only [rayEmbed1, basisVec4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]
  · exact hasDerivAt_const R 0
  · exact hasDerivAt_id R
  · exact hasDerivAt_const R 0
  · exact hasDerivAt_const R 0

private lemma deriv_comp_rayEmbed1 {F : Vec4 → ℝ} {R : ℝ}
    (hF : DifferentiableAt ℝ F (rayEmbed1 R)) :
    deriv (fun s : ℝ => F (rayEmbed1 s)) R = pderiv4 1 F (rayEmbed1 R) :=
  (hF.hasFDerivAt.comp_hasDerivAt R (hasDerivAt_rayEmbed1 R)).deriv

private lemma pderiv2_comp_embed23 {F : Vec4 → ℝ} {x : Vec2}
    (hF : DifferentiableAt ℝ F (embed23 x)) (a : Fin 2) :
    pderiv2 a (fun z : Vec2 => F (embed23 z)) x = pderiv4 (fin2To4 a) F (embed23 x) := by
  let L : Vec2 →L[ℝ] Vec4 :=
    (coordCLM2 0).smulRight (basisVec4 2) + (coordCLM2 1).smulRight (basisVec4 3)
  have hL_eq : (L : Vec2 → Vec4) = embed23 := by
    ext z μ
    fin_cases μ <;> simp [L, embed23, coordCLM2, basisVec4]
  have hL_bas : L (basisVec2 a) = basisVec4 (fin2To4 a) := by
    ext μ
    fin_cases a <;> fin_cases μ <;> simp [L, fin2To4, coordCLM2, basisVec2, basisVec4]
  unfold pderiv2 pderiv4
  have hhd : HasFDerivAt (fun z : Vec2 => F (embed23 z)) ((fderiv ℝ F (embed23 x)).comp L) x := by
    have hL_hd : HasFDerivAt embed23 L x := by
      rw [← hL_eq]; exact L.hasFDerivAt
    exact hF.hasFDerivAt.comp x hL_hd
  rw [hhd.fderiv, ContinuousLinearMap.comp_apply, hL_bas]

private def corotBox4 (r₀ : ℝ) : Set Vec4 :=
  {y : Vec4 | y 1 ∈ Set.Ioo (-r₀) r₀ ∧ proj23 y ∈ Metric.ball (0 : Vec2) r₀}

private lemma isOpen_corotBox4 (r₀ : ℝ) : IsOpen (corotBox4 r₀) :=
  (isOpen_Ioo.preimage (coordCLM4 1).continuous).inter
    (Metric.isOpen_ball.preimage contDiff_proj23.continuous)

private lemma mem_corotBox4_embed23 {r₀ : ℝ} (hr₀ : 0 < r₀) {x : Vec2}
    (hx : x ∈ Metric.ball (0 : Vec2) r₀) :
    embed23 x ∈ corotBox4 r₀ := by
  refine ⟨⟨by simp [embed23]; linarith only [hr₀], by simp [embed23]; exact hr₀⟩, ?_⟩
  rwa [proj23_embed23]

private lemma mem_corotBox4_rayEmbed1 {r₀ : ℝ} (hr₀ : 0 < r₀) {R : ℝ}
    (hR : R ∈ Set.Ioo (-r₀) r₀) :
    rayEmbed1 R ∈ corotBox4 r₀ := by
  refine ⟨hR, ?_⟩
  rw [proj23_rayEmbed1]
  exact Metric.mem_ball_self hr₀

private def corotNullNormalMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

private lemma corotNullNormalMat4_det : corotNullNormalMat4.det = -1 := by
  rw [det_fin4_expand]
  simp [corotNullNormalMat4]

private def corotSingle4 (S : RotatingDegenerateVacuumExterior4)
    (W_n : Vec2 → Vec3) (y : Vec4) : Vec4 :=
  stationaryFlow4 (S.ε_K * y 0)
    (S.Φ_col (-S.ε_K * S.Ω_rot * y 0)
      (S.transverseJet4 (W_n (proj23 y)) (y 1)))

private def corotFrame4 (S : RotatingDegenerateVacuumExterior4)
    (W_n : Vec2 → Vec3) (b : Fin 4) (R : ℝ) (x : Vec2) : Vec4 :=
  match b with
  | 0 => S.orientedGen4 (S.transverseJet4 (W_n x) R)
  | 1 => S.outwardNull4 (W_n x) + R • S.transverseAccel2 (W_n x)
  | 2 =>
      let v := fderiv ℝ W_n x (basisVec2 0)
      fderiv ℝ S.horizonEmbed4 (W_n x) v +
        R • fderiv ℝ S.outwardNull4 (W_n x) v +
        ((1 / 2 : ℝ) * R ^ 2) • fderiv ℝ S.transverseAccel2 (W_n x) v
  | 3 =>
      let v := fderiv ℝ W_n x (basisVec2 1)
      fderiv ℝ S.horizonEmbed4 (W_n x) v +
        R • fderiv ℝ S.outwardNull4 (W_n x) v +
        ((1 / 2 : ℝ) * R ^ 2) • fderiv ℝ S.transverseAccel2 (W_n x) v

private lemma proj23_shift_fin2To4 (y : Vec4) (a : Fin 2) (t : ℝ) :
    proj23 (y + t • basisVec4 (fin2To4 a)) = proj23 y + t • basisVec2 a := by
  ext c
  fin_cases a <;> fin_cases c <;>
    simp [proj23, fin2To4, basisVec4, basisVec2]

private lemma corotSingle4_jets (S : RotatingDegenerateVacuumExterior4)
    {W_inv : Set Vec3} {σ_3 y_S : Vec3 → ℝ}
    (hWinv_open : IsOpen W_inv) (hWinv_sub : W_inv ⊆ S.W_col)
    (hWinv_flow : ∀ α : ℝ, ∀ q ∈ W_inv, S.spatialFlow3 α q ∈ W_inv)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    (hσ_flow : ∀ α : ℝ, ∀ q ∈ W_inv, σ_3 (S.spatialFlow3 α q) = σ_3 q)
    (hσ_H : ∀ q ∈ W_inv, q ∈ S.horizonSection3 ↔ σ_3 q = 0)
    (hσ_3_rad : ∀ w ∈ unitSphere3,
      fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) = 1 / (1 + (y_S w) ^ 2))
    {W_n : Vec2 → Vec3} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hWn_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_n (Metric.ball 0 r₀))
    (hWn_sph : ∀ x ∈ Metric.ball 0 r₀, W_n x ∈ unitSphere3)
    (hjet_maps : ∀ R ∈ Set.Ioo (-r₀) r₀, ∀ x ∈ Metric.ball 0 r₀,
      S.transverseJet4 (W_n x) R ∈ stationaryCylinder4 W_inv)
    (hmetric0 : ∀ a b : Fin 2,
      bilinForm3 (S.sphereMetric3 (W_n 0))
        (fderiv ℝ W_n 0 (basisVec2 a)) (fderiv ℝ W_n 0 (basisVec2 b)) =
        if a = b then 1 else 0) :
    let Φ := corotSingle4 S W_n
    let h := pullbackSym2_4 Φ S.g
    let S_pb := fun y : Vec4 => σ_3 (spatialProj4 (Φ y))
    MapsTo Φ (corotBox4 r₀) (stationaryCylinder4 W_inv) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) Φ (corotBox4 r₀) ∧
    (∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h y μ ν) (corotBox4 r₀)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) S_pb (corotBox4 r₀) ∧
    (∀ y ∈ corotBox4 r₀, (h y).IsSymm) ∧
    (∀ y ∈ corotBox4 r₀, ∀ b : Fin 4,
      fderiv ℝ Φ y (basisVec4 b) =
        fderiv ℝ (S.Φ_col (-S.ε_K * S.Ω_rot * y 0))
          (S.transverseJet4 (W_n (proj23 y)) (y 1))
          (corotFrame4 S W_n b (y 1) (proj23 y))) ∧
    (∀ y ∈ corotBox4 r₀, ∀ a b : Fin 4,
      h y a b =
        bilinForm4 (S.g (S.transverseJet4 (W_n (proj23 y)) (y 1)))
          (corotFrame4 S W_n a (y 1) (proj23 y))
          (corotFrame4 S W_n b (y 1) (proj23 y))) ∧
    (∀ y ∈ corotBox4 r₀,
      S_pb y = σ_3 (spatialProj4 (S.transverseJet4 (W_n (proj23 y)) (y 1)))) ∧
    (∀ y ∈ corotBox4 r₀, (∀ a b : Fin 4, pderiv4 0 (fun z => h z a b) y = 0) ∧
      pderiv4 0 S_pb y = 0) ∧
    (∀ x ∈ Metric.ball 0 r₀,
      h (embed23 x) 0 0 = 0 ∧
      h (embed23 x) 0 1 = 1 ∧
      h (embed23 x) 1 0 = 1 ∧
      h (embed23 x) 1 1 = 0 ∧
      (∀ a : Fin 2,
        h (embed23 x) 0 (fin2To4 a) = 0 ∧
        h (embed23 x) (fin2To4 a) 0 = 0 ∧
        h (embed23 x) 1 (fin2To4 a) = 0 ∧
        h (embed23 x) (fin2To4 a) 1 = 0) ∧
      (∀ a b : Fin 2,
        h (embed23 x) (fin2To4 a) (fin2To4 b) =
          bilinForm3 (S.sphereMetric3 (W_n x))
            (fderiv ℝ W_n x (basisVec2 a)) (fderiv ℝ W_n x (basisVec2 b))) ∧
      pderiv4 1 (fun z => h z 0 0) (embed23 x) = 0 ∧
      pderiv4 1 (pderiv4 1 (fun z => h z 0 0)) (embed23 x) =
        -2 * S.horizonRedshiftCoeff3 (W_n x) ∧
      (∀ a : Fin 2,
        pderiv4 1 (fun z => h z 0 (fin2To4 a)) (embed23 x) =
          S.horizonTwistForm3 (W_n x) (fderiv ℝ W_n x (basisVec2 a))) ∧
      S_pb (embed23 x) = 0 ∧
      pderiv4 1 S_pb (embed23 x) = 1 / (1 + (y_S (W_n x)) ^ 2)) ∧
    h 0 = corotNullNormalMat4 ∧
    IsUnit (jacobianMat4 Φ 0).det ∧
    pderiv4 1 (fun z => h z 0 1) 0 = 0 ∧
    (let τ : Fin 4 → ℝ → ℝ := fun b R =>
        bilinForm4 (S.g (Φ (rayEmbed1 R))) (stationaryVec4 (Φ (rayEmbed1 R)))
          (fderiv ℝ Φ (rayEmbed1 R) (basisVec4 b));
      (∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (τ b) (Set.Ioo (-r₀) r₀)) ∧
      τ 0 0 = 0 ∧
      deriv (τ 0) 0 = S.Ω_rot * S.horizonTwistAxial3 (W_n 0) ∧
      τ 1 0 = S.ε_K ∧
      ∀ a : Fin 2,
        τ (fin2To4 a) 0 =
          S.Ω_rot * bilinForm3 (S.sphereMetric3 (W_n 0)) (S.sphereGen3 (W_n 0))
            (fderiv ℝ W_n 0 (basisVec2 a))) := by
  intro Φ h S_pb
  let U : Set Vec4 := corotBox4 r₀
  have hU_open : IsOpen U := isOpen_corotBox4 r₀
  let Ucol : Set Vec4 := stationaryCylinder4 S.W_col
  have hUcol_open : IsOpen Ucol := isOpen_stationaryCylinder4 S.W_col_open
  have hΦ_eq_add : ∀ y : Vec4,
      Φ y = S.Φ_col (-S.ε_K * S.Ω_rot * y 0)
        (S.transverseJet4 (W_n (proj23 y)) (y 1)) + (S.ε_K * y 0) • basisVec4 0 :=
    fun y => stationaryFlow4_eq_add_smul _ _
  have hΦ_maps : MapsTo Φ U (stationaryCylinder4 W_inv) := by
    intro y hy
    have hz_Winv : S.transverseJet4 (W_n (proj23 y)) (y 1) ∈ stationaryCylinder4 W_inv :=
      hjet_maps (y 1) hy.1 (proj23 y) hy.2
    have hz_col : S.transverseJet4 (W_n (proj23 y)) (y 1) ∈ Ucol := hWinv_sub hz_Winv
    change spatialProj4 (Φ y) ∈ W_inv
    have hsp : spatialProj4 (Φ y) =
        spatialProj4 (S.Φ_col (-S.ε_K * S.Ω_rot * y 0)
          (S.transverseJet4 (W_n (proj23 y)) (y 1))) := by
      ext k; simp [Φ, corotSingle4, stationaryFlow4, spatialProj4]
    rw [hsp, S.spatialProj4_Φ_col _ hz_col]
    exact hWinv_flow _ _ hz_Winv
  have hΦ_maps_Ω : MapsTo Φ U (stationaryCylinder4 S.Ω₃) :=
    fun _ hy => S.W_col_sub (hWinv_sub (hΦ_maps hy))
  have hΦ_col_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Vec4 => S.Φ_col q.1 q.2) ((Set.univ : Set ℝ) ×ˢ Ucol) :=
    contDiffOn_pi.mpr fun μ => S.periodic_collar_flow.flow_smooth μ
  have hz_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : Vec4 => S.transverseJet4 (W_n (proj23 y)) (y 1)) U := by
    have hW_comp : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => W_n (proj23 y)) U :=
      hWn_cd.comp contDiff_proj23.contDiffOn fun _ hy => hy.2
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : Vec3 × ℝ => S.transverseJet4 p.1 p.2) ∘
        fun y : Vec4 => (W_n (proj23 y), y 1)) U
    exact S.contDiffOn_transverseJet4.comp
      (hW_comp.prodMk (coordCLM4 1).contDiff.contDiffOn)
      fun _ hy => ⟨S.unitSphere3_sub_outwardShell3 (hWn_sph _ hy.2), trivial⟩
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ U := by
    have hang_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => -S.ε_K * S.Ω_rot * y 0) U :=
      contDiffOn_const.mul (coordCLM4 0).contDiff.contDiffOn
    have hfl_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y : Vec4 => S.Φ_col (-S.ε_K * S.Ω_rot * y 0)
          (S.transverseJet4 (W_n (proj23 y)) (y 1))) U := by
      change ContDiffOn ℝ (⊤ : ℕ∞)
        ((fun q : ℝ × Vec4 => S.Φ_col q.1 q.2) ∘
          fun y : Vec4 => (-S.ε_K * S.Ω_rot * y 0,
            S.transverseJet4 (W_n (proj23 y)) (y 1))) U
      exact hΦ_col_joint_cd.comp (hang_cd.prodMk hz_cd)
        fun y hy => ⟨trivial, hWinv_sub (hjet_maps (y 1) hy.1 (proj23 y) hy.2)⟩
    have hsh_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => (S.ε_K * y 0) • basisVec4 0) U :=
      (contDiffOn_const.mul (coordCLM4 0).contDiff.contDiffOn).smul contDiffOn_const
    exact (hfl_cd.add hsh_cd).congr fun y _ => hΦ_eq_add y
  have hh_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h y μ ν) U := by
    intro μ ν
    have hfn : (fun y => h y μ ν) = fun y =>
        ∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 Φ y m μ * S.g (Φ y) m n * jacobianMat4 Φ y n ν := by
      ext y; exact pullbackSym2_4_apply Φ S.g y μ ν
    rw [hfn]
    have hJ_cd : ∀ m d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => jacobianMat4 Φ y m d) U :=
      fun m d => contDiffOn_pderiv4_top d hU_open ((coordCLM4 m).contDiff.comp_contDiffOn hΦ_cd)
    exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun n _ =>
      ((hJ_cd m μ).mul ((S.vacuum.smooth m n).comp hΦ_cd hΦ_maps_Ω)).mul (hJ_cd n ν)
  have hSpb_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_pb U :=
    hσ_cd.comp (contDiff_spatialProj4.comp_contDiffOn hΦ_cd) fun _ hy => hΦ_maps hy
  have hΦ_col_d : ∀ (α : ℝ) {z : Vec4}, z ∈ Ucol → DifferentiableAt ℝ (S.Φ_col α) z := by
    intro α z hz
    have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => S.Φ_col q.1 q.2) (α, z) :=
      hΦ_col_joint_cd.contDiffAt ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hz⟩)
    exact ((hp_cd.comp z (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hfd_basis : ∀ y ∈ U, ∀ b : Fin 4,
      fderiv ℝ Φ y (basisVec4 b) =
        fderiv ℝ (S.Φ_col (-S.ε_K * S.Ω_rot * y 0))
          (S.transverseJet4 (W_n (proj23 y)) (y 1))
          (corotFrame4 S W_n b (y 1) (proj23 y)) := by
    intro y hy b
    let α := -S.ε_K * S.Ω_rot * y 0
    let x := proj23 y
    have hx_B : x ∈ Metric.ball (0 : Vec2) r₀ := hy.2
    have hw_sph : W_n x ∈ unitSphere3 := hWn_sph x hx_B
    have hw_ssh : W_n x ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw_sph
    have hw_osh : W_n x ∈ S.outwardShell3 := S.unitSphere3_sub_outwardShell3 hw_sph
    let z := S.transverseJet4 (W_n x) (y 1)
    have hz : z ∈ Ucol := hWinv_sub (hjet_maps (y 1) hy.1 x hx_B)
    let p_rot := S.Φ_col α z
    have hprot : p_rot ∈ Ucol := S.periodic_collar_flow.flow_maps α z hz
    have hΦ_d : DifferentiableAt ℝ Φ y :=
      (((hΦ_cd.contDiffAt (hU_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero)
    have hlhs : HasDerivAt (fun t : ℝ => Φ (y + t • basisVec4 b))
        (fderiv ℝ Φ y (basisVec4 b)) 0 := by
      have hat : HasFDerivAt Φ (fderiv ℝ Φ y) (y + (0 : ℝ) • basisVec4 b) := by
        simp only [zero_smul, add_zero]; exact hΦ_d.hasFDerivAt
      exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 y b 0)
    have hWn_d : DifferentiableAt ℝ W_n x :=
      (((hWn_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx_B)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hemb_d : DifferentiableAt ℝ S.horizonEmbed4 (W_n x) :=
      (((S.contDiffOn_horizonEmbed4.contDiffAt
        (S.isOpen_sphereShell3.mem_nhds hw_ssh)).of_le (by simp)).differentiableAt one_ne_zero)
    have hL_d : DifferentiableAt ℝ S.outwardNull4 (W_n x) :=
      (((S.contDiffOn_outwardNull4.contDiffAt
        (S.isOpen_outwardShell3.mem_nhds hw_osh)).of_le (by simp)).differentiableAt one_ne_zero)
    have ha2_d : DifferentiableAt ℝ S.transverseAccel2 (W_n x) :=
      (((S.contDiffOn_transverseAccel2.contDiffAt
        (S.isOpen_outwardShell3.mem_nhds hw_osh)).of_le (by simp)).differentiableAt one_ne_zero)
    have htang_case : ∀ a : Fin 2,
        HasDerivAt (fun t : ℝ => Φ (y + t • basisVec4 (fin2To4 a)))
          (fderiv ℝ (S.Φ_col α) z (corotFrame4 S W_n (fin2To4 a) (y 1) x)) 0 := by
      intro a
      have heq : (fun t : ℝ => Φ (y + t • basisVec4 (fin2To4 a))) =
          fun t : ℝ => S.Φ_col α (S.transverseJet4 (W_n (x + t • basisVec2 a)) (y 1)) +
            (S.ε_K * y 0) • basisVec4 0 := by
        ext t μ
        rw [hΦ_eq_add]
        have hc0 : (y + t • basisVec4 (fin2To4 a)) 0 = y 0 := by
          fin_cases a <;> simp [fin2To4, basisVec4]
        have hc1 : (y + t • basisVec4 (fin2To4 a)) 1 = y 1 := by
          fin_cases a <;> simp [fin2To4, basisVec4]
        rw [hc0, hc1, proj23_shift_fin2To4]
      have hsh_hd : HasDerivAt (fun t : ℝ => x + t • basisVec2 a) (basisVec2 a) 0 := by
        let L_a : ℝ →L[ℝ] Vec2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec2 a)
        simpa [L_a] using (L_a.hasDerivAt (x := (0 : ℝ))).const_add x
      have hW_t_hd : HasDerivAt (fun t : ℝ => W_n (x + t • basisVec2 a))
          (fderiv ℝ W_n x (basisVec2 a)) 0 := by
        have hat : HasFDerivAt W_n (fderiv ℝ W_n x) (x + (0 : ℝ) • basisVec2 a) := by
          simp only [zero_smul, add_zero]; exact hWn_d.hasFDerivAt
        exact hat.comp_hasDerivAt 0 hsh_hd
      let v := fderiv ℝ W_n x (basisVec2 a)
      have hd_emb : HasDerivAt (fun t : ℝ => S.horizonEmbed4 (W_n (x + t • basisVec2 a)))
          (fderiv ℝ S.horizonEmbed4 (W_n x) v) 0 := by
        have hat : HasFDerivAt S.horizonEmbed4 (fderiv ℝ S.horizonEmbed4 (W_n x))
            (W_n (x + (0 : ℝ) • basisVec2 a)) := by
          simp only [zero_smul, add_zero]; exact hemb_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S.horizonEmbed4)
          (f := fun t : ℝ => W_n (x + t • basisVec2 a)) hat hW_t_hd
      have hd_L : HasDerivAt (fun t : ℝ => S.outwardNull4 (W_n (x + t • basisVec2 a)))
          (fderiv ℝ S.outwardNull4 (W_n x) v) 0 := by
        have hat : HasFDerivAt S.outwardNull4 (fderiv ℝ S.outwardNull4 (W_n x))
            (W_n (x + (0 : ℝ) • basisVec2 a)) := by
          simp only [zero_smul, add_zero]; exact hL_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S.outwardNull4)
          (f := fun t : ℝ => W_n (x + t • basisVec2 a)) hat hW_t_hd
      have hd_a2 : HasDerivAt (fun t : ℝ => S.transverseAccel2 (W_n (x + t • basisVec2 a)))
          (fderiv ℝ S.transverseAccel2 (W_n x) v) 0 := by
        have hat : HasFDerivAt S.transverseAccel2 (fderiv ℝ S.transverseAccel2 (W_n x))
            (W_n (x + (0 : ℝ) • basisVec2 a)) := by
          simp only [zero_smul, add_zero]; exact ha2_d.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt 0 (l := S.transverseAccel2)
          (f := fun t : ℝ => W_n (x + t • basisVec2 a)) hat hW_t_hd
      have hz_hd : HasDerivAt
          (fun t : ℝ => S.transverseJet4 (W_n (x + t • basisVec2 a)) (y 1))
          (fderiv ℝ S.horizonEmbed4 (W_n x) v +
            (y 1) • fderiv ℝ S.outwardNull4 (W_n x) v +
            ((1 / 2 : ℝ) * (y 1) ^ 2) • fderiv ℝ S.transverseAccel2 (W_n x) v) 0 :=
        (hd_emb.add (hd_L.const_smul (y 1))).add (hd_a2.const_smul ((1 / 2 : ℝ) * (y 1) ^ 2))
      have hcf_eq : corotFrame4 S W_n (fin2To4 a) (y 1) x =
          fderiv ℝ S.horizonEmbed4 (W_n x) v +
            (y 1) • fderiv ℝ S.outwardNull4 (W_n x) v +
            ((1 / 2 : ℝ) * (y 1) ^ 2) • fderiv ℝ S.transverseAccel2 (W_n x) v := by
        fin_cases a <;> rfl
      rw [← hcf_eq] at hz_hd
      have hat_Φ : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) z)
          (S.transverseJet4 (W_n (x + (0 : ℝ) • basisVec2 a)) (y 1)) := by
        simp only [zero_smul, add_zero]; exact (hΦ_col_d α hz).hasFDerivAt
      rw [heq]
      exact (hat_Φ.comp_hasDerivAt 0 hz_hd).add_const ((S.ε_K * y 0) • basisVec4 0)
    fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlhs ⊢
    · have heq : (fun t : ℝ => Φ (y + t • basisVec4 0)) =
          fun t : ℝ => S.Φ_col ((-S.ε_K * S.Ω_rot) * t) p_rot +
            (S.ε_K * (y 0 + t)) • basisVec4 0 := by
        ext t μ
        rw [hΦ_eq_add]
        have hc0 : (y + t • basisVec4 0) 0 = y 0 + t := by simp [basisVec4]
        have hc1 : (y + t • basisVec4 0) 1 = y 1 := by simp [basisVec4]
        have hcp : proj23 (y + t • basisVec4 0) = x := by
          ext c; fin_cases c <;> simp [proj23, x, basisVec4]
        rw [hc0, hc1, hcp]
        have hang : -S.ε_K * S.Ω_rot * (y 0 + t) = (-S.ε_K * S.Ω_rot) * t + α := by
          dsimp only [α]; ring
        rw [hang, S.periodic_collar_flow.flow_add _ _ z hz]
      have hd_fl : HasDerivAt (fun t : ℝ => S.Φ_col ((-S.ε_K * S.Ω_rot) * t) p_rot)
          ((-S.ε_K * S.Ω_rot) • S.Z_col p_rot) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => (-S.ε_K * S.Ω_rot) * t) (-S.ε_K * S.Ω_rot) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-S.ε_K * S.Ω_rot)
        have hat : HasDerivAt (fun s : ℝ => S.Φ_col s p_rot) (S.Z_col p_rot)
            ((-S.ε_K * S.Ω_rot) * 0) := by
          rw [mul_zero]; exact S.hasDerivAt_Φ_col_zero hprot
        have hc := hat.hasFDerivAt.comp_hasDerivAt 0 hlin
        change HasDerivAt (fun t : ℝ => S.Φ_col ((-S.ε_K * S.Ω_rot) * t) p_rot) _ 0 at hc
        simpa only [ContinuousLinearMap.toSpanSingleton_apply] using hc
      have hd_sh : HasDerivAt (fun t : ℝ => (S.ε_K * (y 0 + t)) • basisVec4 0)
          (S.ε_K • basisVec4 0) 0 := by
        have hl : HasDerivAt (fun t : ℝ => S.ε_K * (y 0 + t)) S.ε_K 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (y 0)).const_mul S.ε_K
        simpa using hl.smul_const (basisVec4 0)
      rw [heq] at hlhs
      rw [hlhs.unique (hd_fl.add hd_sh)]
      dsimp only [corotFrame4]
      rw [S.fderiv_Φ_col_orientedGen4 α hz]
      ext μ
      simp only [orientedGen4, rawGen4, stationaryVec4, p_rot, z, x,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have heq : (fun t : ℝ => Φ (y + t • basisVec4 1)) =
          fun t : ℝ => S.Φ_col α (S.transverseJet4 (W_n x) (y 1 + t)) +
            (S.ε_K * y 0) • basisVec4 0 := by
        ext t μ
        rw [hΦ_eq_add]
        have hc0 : (y + t • basisVec4 1) 0 = y 0 := by simp [basisVec4]
        have hc1 : (y + t • basisVec4 1) 1 = y 1 + t := by simp [basisVec4]
        have hcp : proj23 (y + t • basisVec4 1) = x := by
          ext c; fin_cases c <;> simp [proj23, x, basisVec4]
        rw [hc0, hc1, hcp]
      have hz_hd : HasDerivAt (fun t : ℝ => S.transverseJet4 (W_n x) (y 1 + t))
          (corotFrame4 S W_n 1 (y 1) x) 0 := by
        apply hasDerivAt_vec4_of_coords
        intro μ
        have hat : HasFDerivAt (fun s : ℝ => S.transverseJet4 (W_n x) s μ)
            (ContinuousLinearMap.toSpanSingleton ℝ
              (S.outwardNull4 (W_n x) μ + y 1 * S.transverseAccel2 (W_n x) μ))
            (y 1 + 0) := by
          rw [add_zero]
          exact (S.hasDerivAt_transverseJet4_coord (W_n x) (y 1) μ).hasFDerivAt
        have hlin : HasDerivAt (fun t : ℝ => y 1 + t) 1 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_add (y 1)
        have hc := hat.comp_hasDerivAt 0 hlin
        change HasDerivAt (fun t : ℝ => S.transverseJet4 (W_n x) (y 1 + t) μ) _ 0 at hc
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_mul, corotFrame4,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc
      have hat_Φ : HasFDerivAt (S.Φ_col α) (fderiv ℝ (S.Φ_col α) z)
          (S.transverseJet4 (W_n x) (y 1 + 0)) := by
        rw [add_zero]; exact (hΦ_col_d α hz).hasFDerivAt
      rw [heq] at hlhs
      exact hlhs.unique ((hat_Φ.comp_hasDerivAt 0 hz_hd).add_const ((S.ε_K * y 0) • basisVec4 0))
    · exact hlhs.unique (htang_case 0)
    · exact hlhs.unique (htang_case 1)
  have hh_formula : ∀ y ∈ U, ∀ a b : Fin 4,
      h y a b =
        bilinForm4 (S.g (S.transverseJet4 (W_n (proj23 y)) (y 1)))
          (corotFrame4 S W_n a (y 1) (proj23 y))
          (corotFrame4 S W_n b (y 1) (proj23 y)) := by
    intro y hy a b
    have hΦ_d : DifferentiableAt ℝ Φ y :=
      (((hΦ_cd.contDiffAt (hU_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero)
    let α := -S.ε_K * S.Ω_rot * y 0
    let z := S.transverseJet4 (W_n (proj23 y)) (y 1)
    have hz : z ∈ Ucol := hWinv_sub (hjet_maps (y 1) hy.1 (proj23 y) hy.2)
    have hy_Ω : S.Φ_col α z ∈ stationaryCylinder4 S.Ω₃ :=
      S.W_col_sub (S.periodic_collar_flow.flow_maps α z hz)
    dsimp only [h]
    rw [pullbackSym2_4_apply]
    have hrew :
        (∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 Φ y m a * S.g (Φ y) m n * jacobianMat4 Φ y n b) =
        bilinForm4 (S.g (Φ y)) (fderiv ℝ Φ y (basisVec4 a)) (fderiv ℝ Φ y (basisVec4 b)) := by
      unfold bilinForm4
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [jacobianMat4_eq_fderiv_apply hΦ_d m a, jacobianMat4_eq_fderiv_apply hΦ_d n b]
    have hΦy_def : Φ y = stationaryFlow4 (S.ε_K * y 0) (S.Φ_col α z) := rfl
    rw [hrew, hΦy_def, S.g_stationaryFlow4_eq (S.ε_K * y 0) hy_Ω,
        hfd_basis y hy a, hfd_basis y hy b]
    exact S.Φ_col_isometry α hz _ _
  have hSpb_formula : ∀ y ∈ U,
      S_pb y = σ_3 (spatialProj4 (S.transverseJet4 (W_n (proj23 y)) (y 1))) := by
    intro y hy
    let z := S.transverseJet4 (W_n (proj23 y)) (y 1)
    have hz_Winv : z ∈ stationaryCylinder4 W_inv := hjet_maps (y 1) hy.1 (proj23 y) hy.2
    have hz_col : z ∈ Ucol := hWinv_sub hz_Winv
    dsimp only [S_pb, Φ, corotSingle4]
    have hsp : spatialProj4 (stationaryFlow4 (S.ε_K * y 0)
        (S.Φ_col (-S.ε_K * S.Ω_rot * y 0) z)) =
        spatialProj4 (S.Φ_col (-S.ε_K * S.Ω_rot * y 0) z) := by
      ext k; simp [stationaryFlow4, spatialProj4]
    rw [hsp, S.spatialProj4_Φ_col _ hz_col, hσ_flow _ _ hz_Winv]
  have hh_symm : ∀ y ∈ U, (h y).IsSymm := by
    intro y hy
    ext a b
    rw [Matrix.transpose_apply, hh_formula y hy b a, hh_formula y hy a b]
    exact bilinForm4_symm
      (S.vacuum.lorentzian _ (S.W_col_sub (hWinv_sub (hjet_maps (y 1) hy.1 (proj23 y) hy.2)))).symm
      _ _
  have hp0_zero : ∀ y ∈ U, (∀ a b : Fin 4, pderiv4 0 (fun z => h z a b) y = 0) ∧
      pderiv4 0 S_pb y = 0 := by
    intro y hy
    have hmem_t : ∀ t : ℝ, y + t • basisVec4 0 ∈ U := fun t => by
      refine ⟨?_, ?_⟩
      · simpa [basisVec4] using hy.1
      · have hp : proj23 (y + t • basisVec4 0) = proj23 y := by
          ext c; fin_cases c <;> simp [proj23, basisVec4]
        rw [hp]; exact hy.2
    refine ⟨fun a b => ?_, ?_⟩
    · apply pderiv4_eq_zero_of_indep
        ((((hh_cd a b).contDiffAt (hU_open.mem_nhds hy)).of_le (by simp)).differentiableAt
          one_ne_zero)
      intro t
      rw [hh_formula _ (hmem_t t) a b, hh_formula y hy a b]
      have hc1 : (y + t • basisVec4 0) 1 = y 1 := by simp [basisVec4]
      have hcp : proj23 (y + t • basisVec4 0) = proj23 y := by
        ext c; fin_cases c <;> simp [proj23, basisVec4]
      rw [hc1, hcp]
    · apply pderiv4_eq_zero_of_indep
        (((hSpb_cd.contDiffAt (hU_open.mem_nhds hy)).of_le (by simp)).differentiableAt
          one_ne_zero)
      intro t
      rw [hSpb_formula _ (hmem_t t), hSpb_formula y hy]
      have hc1 : (y + t • basisVec4 0) 1 = y 1 := by simp [basisVec4]
      have hcp : proj23 (y + t • basisVec4 0) = proj23 y := by
        ext c; fin_cases c <;> simp [proj23, basisVec4]
      rw [hc1, hcp]
  have hslice_x : ∀ x ∈ Metric.ball (0 : Vec2) r₀,
      h (embed23 x) 0 0 = 0 ∧
      h (embed23 x) 0 1 = 1 ∧
      h (embed23 x) 1 0 = 1 ∧
      h (embed23 x) 1 1 = 0 ∧
      (∀ a : Fin 2,
        h (embed23 x) 0 (fin2To4 a) = 0 ∧
        h (embed23 x) (fin2To4 a) 0 = 0 ∧
        h (embed23 x) 1 (fin2To4 a) = 0 ∧
        h (embed23 x) (fin2To4 a) 1 = 0) ∧
      (∀ a b : Fin 2,
        h (embed23 x) (fin2To4 a) (fin2To4 b) =
          bilinForm3 (S.sphereMetric3 (W_n x))
            (fderiv ℝ W_n x (basisVec2 a)) (fderiv ℝ W_n x (basisVec2 b))) ∧
      pderiv4 1 (fun z => h z 0 0) (embed23 x) = 0 ∧
      pderiv4 1 (pderiv4 1 (fun z => h z 0 0)) (embed23 x) =
        -2 * S.horizonRedshiftCoeff3 (W_n x) ∧
      (∀ a : Fin 2,
        pderiv4 1 (fun z => h z 0 (fin2To4 a)) (embed23 x) =
          S.horizonTwistForm3 (W_n x) (fderiv ℝ W_n x (basisVec2 a))) ∧
      S_pb (embed23 x) = 0 ∧
      pderiv4 1 S_pb (embed23 x) = 1 / (1 + (y_S (W_n x)) ^ 2) := by
    intro x hx
    have hyU : embed23 x ∈ U := mem_corotBox4_embed23 hr₀ hx
    have hw_sph : W_n x ∈ unitSphere3 := hWn_sph x hx
    have hw_ssh : W_n x ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw_sph
    let p_x := S.horizonEmbed4 (W_n x)
    have hp_hor : p_x ∈ stationaryCylinder4 S.horizonSection3 :=
      S.horizonEmbed4_maps_horizon hw_sph
    have hp_col : p_x ∈ Ucol := S.horizonEmbed4_maps_collar hw_ssh
    have hgs : (S.g p_x).IsSymm := (S.vacuum.lorentzian _ (S.W_col_sub hp_col)).symm
    have hvtang : ∀ a : Fin 2, (∑ k : Fin 3, W_n x k * fderiv ℝ W_n x (basisVec2 a) k) = 0 :=
      fun a => fderiv_sphereChart2_orth_self hWn_cd hWn_sph hx a
    have hc1_0 : (embed23 x) 1 = 0 := rfl
    have hcp_x : proj23 (embed23 x) = x := proj23_embed23 x
    have hz0 : S.transverseJet4 (W_n x) 0 = p_x := S.transverseJet4_zero (W_n x)
    have hE0 : corotFrame4 S W_n 0 0 x = S.orientedGen4 p_x := by
      dsimp only [corotFrame4]; rw [hz0]
    have hE1 : corotFrame4 S W_n 1 0 x = S.outwardNull4 (W_n x) := by
      dsimp only [corotFrame4]; simp
    have hEa : ∀ a : Fin 2,
        corotFrame4 S W_n (fin2To4 a) 0 x =
          S.tangEmbedVec4 (W_n x) (fderiv ℝ W_n x (basisVec2 a)) := by
      intro a
      have hcf : corotFrame4 S W_n (fin2To4 a) 0 x =
          fderiv ℝ S.horizonEmbed4 (W_n x) (fderiv ℝ W_n x (basisVec2 a)) := by
        fin_cases a <;> simp [corotFrame4, fin2To4]
      rw [hcf]
      unfold tangEmbedVec4
      rw [tangProj3_eq_self_of_orth (hvtang a)]
    have hh00 : h (embed23 x) 0 0 = 0 := by
      rw [hh_formula _ hyU 0 0, hc1_0, hcp_x, hz0, hE0]
      exact S.orientedGen4_null_on_horizon hp_hor
    have hh01 : h (embed23 x) 0 1 = 1 := by
      rw [hh_formula _ hyU 0 1, hc1_0, hcp_x, hz0, hE0, hE1]
      exact S.bilinForm4_orientedGen4_outwardNull4 hw_sph
    have hh10 : h (embed23 x) 1 0 = 1 := by
      rw [hh_formula _ hyU 1 0, hc1_0, hcp_x, hz0, hE0, hE1, bilinForm4_symm hgs]
      exact S.bilinForm4_orientedGen4_outwardNull4 hw_sph
    have hh11 : h (embed23 x) 1 1 = 0 := by
      rw [hh_formula _ hyU 1 1, hc1_0, hcp_x, hz0, hE1]
      exact S.outwardNull4_null hw_sph
    have hha_orth : ∀ a : Fin 2,
        h (embed23 x) 0 (fin2To4 a) = 0 ∧
        h (embed23 x) (fin2To4 a) 0 = 0 ∧
        h (embed23 x) 1 (fin2To4 a) = 0 ∧
        h (embed23 x) (fin2To4 a) 1 = 0 := by
      intro a
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hh_formula _ hyU 0 (fin2To4 a), hc1_0, hcp_x, hz0, hE0, hEa a]
        exact S.orientedGen4_orth_tangEmbedVec4 hw_sph _
      · rw [hh_formula _ hyU (fin2To4 a) 0, hc1_0, hcp_x, hz0, hE0, hEa a, bilinForm4_symm hgs]
        exact S.orientedGen4_orth_tangEmbedVec4 hw_sph _
      · rw [hh_formula _ hyU 1 (fin2To4 a), hc1_0, hcp_x, hz0, hE1, hEa a]
        exact S.outwardNull4_orth_tangEmbedVec4 hw_sph _
      · rw [hh_formula _ hyU (fin2To4 a) 1, hc1_0, hcp_x, hz0, hE1, hEa a, bilinForm4_symm hgs]
        exact S.outwardNull4_orth_tangEmbedVec4 hw_sph _
    have hhab : ∀ a b : Fin 2,
        h (embed23 x) (fin2To4 a) (fin2To4 b) =
          bilinForm3 (S.sphereMetric3 (W_n x))
            (fderiv ℝ W_n x (basisVec2 a)) (fderiv ℝ W_n x (basisVec2 b)) := by
      intro a b
      rw [hh_formula _ hyU (fin2To4 a) (fin2To4 b), hc1_0, hcp_x, hz0, hEa a, hEa b]
      have hb := S.bilinForm3_sphereMetric3 (W_n x)
        (fderiv ℝ W_n x (basisVec2 a)) (fderiv ℝ W_n x (basisVec2 b))
      rw [hvtang a, zero_mul, zero_add] at hb
      exact hb.symm
    have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀ := ⟨neg_lt_zero.mpr hr₀, hr₀⟩
    have hray_x_mem : ∀ s ∈ Set.Ioo (-r₀) r₀, (![0, s, x 0, x 1] : Vec4) ∈ U := fun s hs => by
      refine ⟨hs, ?_⟩
      have hpj : proj23 ![0, s, x 0, x 1] = x := by ext c; fin_cases c <;> rfl
      rw [hpj]; exact hx
    have hray_x_hd : ∀ s : ℝ,
        HasDerivAt (fun t : ℝ => (![0, t, x 0, x 1] : Vec4)) (basisVec4 1) s := by
      intro s
      apply hasDerivAt_vec4_of_coords
      intro μ
      fin_cases μ <;> simp only [basisVec4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Fin.isValue, ↓reduceIte, Fin.reduceEq]
      · exact hasDerivAt_const s 0
      · exact hasDerivAt_id s
      · exact hasDerivAt_const s (x 0)
      · exact hasDerivAt_const s (x 1)
    have hdR_00 : pderiv4 1 (fun z => h z 0 0) (embed23 x) = 0 := by
      have hd_y : DifferentiableAt ℝ (fun z => h z 0 0) ![0, 0, x 0, x 1] :=
        ((((hh_cd 0 0).contDiffAt (hU_open.mem_nhds hyU)).of_le (by simp)).differentiableAt
          one_ne_zero)
      change pderiv4 1 (fun z => h z 0 0) ![0, 0, x 0, x 1] = 0
      have hp1 : pderiv4 1 (fun z => h z 0 0) ![0, 0, x 0, x 1] =
          deriv (fun s : ℝ => h ![0, s, x 0, x 1] 0 0) 0 :=
        (hd_y.hasFDerivAt.comp_hasDerivAt 0 (hray_x_hd 0)).deriv.symm
      rw [hp1]
      have hev : (fun s : ℝ => h ![0, s, x 0, x 1] 0 0) =ᶠ[nhds 0]
          fun s : ℝ => killingNorm4 S.orientedGen4 S.g (S.transverseJet4 (W_n x) s) := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with s hs
        rw [hh_formula _ (hray_x_mem s hs) 0 0]
        have hpj : proj23 ![0, s, x 0, x 1] = x := by ext c; fin_cases c <;> rfl
        rw [hpj]; rfl
      rw [hev.deriv_eq]
      have hkn_d : DifferentiableAt ℝ (killingNorm4 S.orientedGen4 S.g)
          (S.transverseJet4 (W_n x) 0) := by
        rw [hz0]
        exact (((S.contDiffOn_killingNorm_orientedGen4.contDiffAt
          (hUcol_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero)
      have hc := hasDerivAt_comp_vec4_curve hkn_d
        (fun ν => by simpa using S.hasDerivAt_transverseJet4_coord (W_n x) 0 ν)
      rw [hc.deriv, hz0]
      exact Finset.sum_eq_zero fun ν _ => by
        rw [S.pderiv4_killingNorm_orientedGen4_horizon hw_sph ν, mul_zero]
    have hdRR_00 : pderiv4 1 (pderiv4 1 (fun z => h z 0 0)) (embed23 x) =
        -2 * S.horizonRedshiftCoeff3 (W_n x) := by
      have hp1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 (fun z => h z 0 0)) U :=
        contDiffOn_pderiv4_top 1 hU_open (hh_cd 0 0)
      have hcurve_eq : ∀ s ∈ Set.Ioo (-r₀) r₀,
          pderiv4 1 (fun z => h z 0 0) ![0, s, x 0, x 1] =
            deriv (fun t : ℝ => h ![0, t, x 0, x 1] 0 0) s := by
        intro s hs
        have hmem := hray_x_mem s hs
        have hdy : DifferentiableAt ℝ (fun z => h z 0 0) ![0, s, x 0, x 1] :=
          ((((hh_cd 0 0).contDiffAt (hU_open.mem_nhds hmem)).of_le (by simp)).differentiableAt
            one_ne_zero)
        exact (hdy.hasFDerivAt.comp_hasDerivAt s (hray_x_hd s)).deriv.symm
      have hp2_eq : pderiv4 1 (pderiv4 1 (fun z => h z 0 0)) ![0, 0, x 0, x 1] =
          deriv (fun s : ℝ => pderiv4 1 (fun z => h z 0 0) ![0, s, x 0, x 1]) 0 := by
        have hdy : DifferentiableAt ℝ (pderiv4 1 (fun z => h z 0 0)) ![0, 0, x 0, x 1] :=
          (((hp1_cd.contDiffAt (hU_open.mem_nhds hyU)).of_le (by simp)).differentiableAt
            one_ne_zero)
        exact (hdy.hasFDerivAt.comp_hasDerivAt 0 (hray_x_hd 0)).deriv.symm
      change pderiv4 1 (pderiv4 1 (fun z => h z 0 0)) ![0, 0, x 0, x 1] = _
      rw [hp2_eq]
      have hev1 : (fun s : ℝ => pderiv4 1 (fun z => h z 0 0) ![0, s, x 0, x 1]) =ᶠ[nhds 0]
          deriv (fun t : ℝ => killingNorm4 S.orientedGen4 S.g (S.transverseJet4 (W_n x) t)) := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with s hs
        rw [hcurve_eq s hs]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        rw [hh_formula _ (hray_x_mem t ht) 0 0]
        have hpj : proj23 ![0, t, x 0, x 1] = x := by ext c; fin_cases c <;> rfl
        rw [hpj]; rfl
      rw [hev1.deriv_eq]
      have hjet_cd : ContDiff ℝ (⊤ : ℕ∞) (S.transverseJet4 (W_n x)) := by
        unfold transverseJet4
        exact (contDiff_const.add (contDiff_id.smul contDiff_const)).add
          ((contDiff_const.mul (contDiff_id.pow 2)).smul contDiff_const)
      exact S.second_deriv_killingNorm_orientedGen4_along_curve hw_sph zero_lt_one
        (hjet_cd.contDiffOn.of_le (by simp))
        hz0
        (fun μ => by simpa using S.deriv_transverseJet4_coord (W_n x) 0 μ)
    have hdR_0a : ∀ a : Fin 2,
        pderiv4 1 (fun z => h z 0 (fin2To4 a)) (embed23 x) =
          S.horizonTwistForm3 (W_n x) (fderiv ℝ W_n x (basisVec2 a)) := by
      intro a
      let v := fderiv ℝ W_n x (basisVec2 a)
      have hdy : DifferentiableAt ℝ (fun z => h z 0 (fin2To4 a)) ![0, 0, x 0, x 1] :=
        ((((hh_cd 0 (fin2To4 a)).contDiffAt (hU_open.mem_nhds hyU)).of_le
          (by simp)).differentiableAt one_ne_zero)
      have hp1 : pderiv4 1 (fun z => h z 0 (fin2To4 a)) ![0, 0, x 0, x 1] =
          deriv (fun s : ℝ => h ![0, s, x 0, x 1] 0 (fin2To4 a)) 0 :=
        (hdy.hasFDerivAt.comp_hasDerivAt 0 (hray_x_hd 0)).deriv.symm
      change pderiv4 1 (fun z => h z 0 (fin2To4 a)) ![0, 0, x 0, x 1] = _
      rw [hp1]
      have hev : (fun s : ℝ => h ![0, s, x 0, x 1] 0 (fin2To4 a)) =ᶠ[nhds 0]
          fun s : ℝ => ∑ μ : Fin 4,
            covectorLower4 S.g S.orientedGen4 (S.transverseJet4 (W_n x) s) μ *
              (fderiv ℝ S.horizonEmbed4 (W_n x) v +
                s • fderiv ℝ S.outwardNull4 (W_n x) v +
                ((1 / 2 : ℝ) * s ^ 2) • fderiv ℝ S.transverseAccel2 (W_n x) v) μ := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with s hs
        rw [hh_formula _ (hray_x_mem s hs) 0 (fin2To4 a)]
        have hpj : proj23 ![0, s, x 0, x 1] = x := by ext c; fin_cases c <;> rfl
        have hc1 : (![0, s, x 0, x 1] : Vec4) 1 = s := rfl
        rw [hpj, hc1]
        have hcf : corotFrame4 S W_n (fin2To4 a) s x =
            fderiv ℝ S.horizonEmbed4 (W_n x) v +
              s • fderiv ℝ S.outwardNull4 (W_n x) v +
              ((1 / 2 : ℝ) * s ^ 2) • fderiv ℝ S.transverseAccel2 (W_n x) v := by
          fin_cases a <;> rfl
        rw [hcf]
        dsimp only [corotFrame4]
        unfold covectorLower4 bilinForm4
        have hgs_s := (S.vacuum.lorentzian _
          (S.W_col_sub (hWinv_sub (hjet_maps s hs x hx)))).symm
        have hsym : ∀ c d : Fin 4,
            S.g (S.transverseJet4 (W_n x) s) c d = S.g (S.transverseJet4 (W_n x) s) d c :=
          fun c d => by
            have := congr_fun (congr_fun hgs_s d) c
            simpa [Matrix.transpose_apply] using this
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [hsym ν μ]; ring
      rw [hev.deriv_eq]
      have hterm : ∀ μ : Fin 4,
          HasDerivAt
            (fun s : ℝ => covectorLower4 S.g S.orientedGen4 (S.transverseJet4 (W_n x) s) μ *
              (fderiv ℝ S.horizonEmbed4 (W_n x) v +
                s • fderiv ℝ S.outwardNull4 (W_n x) v +
                ((1 / 2 : ℝ) * s ^ 2) • fderiv ℝ S.transverseAccel2 (W_n x) v) μ)
            ((∑ ν : Fin 4, S.outwardNull4 (W_n x) ν *
                pderiv4 ν (fun z => covectorLower4 S.g S.orientedGen4 z μ) p_x) *
              fderiv ℝ S.horizonEmbed4 (W_n x) v μ +
             covectorLower4 S.g S.orientedGen4 p_x μ *
              fderiv ℝ S.outwardNull4 (W_n x) v μ) 0 := by
        intro μ
        have hcov_d : DifferentiableAt ℝ (fun z => covectorLower4 S.g S.orientedGen4 z μ)
            (S.transverseJet4 (W_n x) 0) := by
          rw [hz0]
          exact (((S.contDiffOn_covectorLower_orientedGen4 μ).contDiffAt
            (hUcol_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero
        have hc1 := hasDerivAt_comp_vec4_curve hcov_d
          (fun ν => by simpa using S.hasDerivAt_transverseJet4_coord (W_n x) 0 ν)
        rw [hz0] at hc1
        have hsq0 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2 *
            fderiv ℝ S.transverseAccel2 (W_n x) v μ) 0 0 := by
          have hsq : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
            simpa [pow_one] using hasDerivAt_pow 2 (0 : ℝ)
          simpa using (hsq.const_mul (1 / 2 : ℝ)).mul_const _
        have hc2 : HasDerivAt
            (fun s : ℝ => (fderiv ℝ S.horizonEmbed4 (W_n x) v +
              s • fderiv ℝ S.outwardNull4 (W_n x) v +
              ((1 / 2 : ℝ) * s ^ 2) • fderiv ℝ S.transverseAccel2 (W_n x) v) μ)
            (fderiv ℝ S.outwardNull4 (W_n x) v μ) 0 := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : HasDerivAt
              (fun s : ℝ => fderiv ℝ S.horizonEmbed4 (W_n x) v μ +
                s * fderiv ℝ S.outwardNull4 (W_n x) v μ)
              (fderiv ℝ S.outwardNull4 (W_n x) v μ) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
              (fderiv ℝ S.outwardNull4 (W_n x) v μ)).const_add
              (fderiv ℝ S.horizonEmbed4 (W_n x) v μ)
          simpa only [add_zero] using h1.fun_add hsq0
        have hm := hc1.fun_mul hc2
        simpa only [hz0, zero_smul, sq, mul_zero, add_zero, Pi.add_apply, Pi.zero_apply] using hm
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hterm μ
      rw [hs.deriv, Finset.sum_add_distrib]
      rfl
    have hq_Winv : S.Ψ₃ (W_n x) ∈ W_inv := by
      have hm : spatialProj4 (S.transverseJet4 (W_n x) 0) ∈ W_inv := hjet_maps 0 h0_Ioo x hx
      rwa [hz0, S.spatialProj4_horizonEmbed4] at hm
    have hSpb0 : S_pb (embed23 x) = 0 := by
      rw [hSpb_formula _ hyU, hc1_0, hcp_x, hz0, S.spatialProj4_horizonEmbed4]
      exact (hσ_H (S.Ψ₃ (W_n x)) hq_Winv).mp ⟨W_n x, hw_sph, rfl⟩
    have hdR_Spb : pderiv4 1 S_pb (embed23 x) = 1 / (1 + (y_S (W_n x)) ^ 2) := by
      have hdy : DifferentiableAt ℝ S_pb ![0, 0, x 0, x 1] :=
        (((hSpb_cd.contDiffAt (hU_open.mem_nhds hyU)).of_le (by simp)).differentiableAt
          one_ne_zero)
      have hp1 : pderiv4 1 S_pb ![0, 0, x 0, x 1] =
          deriv (fun s : ℝ => S_pb ![0, s, x 0, x 1]) 0 :=
        (hdy.hasFDerivAt.comp_hasDerivAt 0 (hray_x_hd 0)).deriv.symm
      change pderiv4 1 S_pb ![0, 0, x 0, x 1] = _
      rw [hp1]
      have hev : (fun s : ℝ => S_pb ![0, s, x 0, x 1]) =ᶠ[nhds 0]
          fun s : ℝ => σ_3 (spatialProj4 (S.transverseJet4 (W_n x) s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with s hs
        rw [hSpb_formula _ (hray_x_mem s hs)]
        have hpj : proj23 ![0, s, x 0, x 1] = x := by ext c; fin_cases c <;> rfl
        rw [hpj]; rfl
      rw [hev.deriv_eq]
      have hσ_d : DifferentiableAt ℝ σ_3 (S.Ψ₃ (W_n x)) :=
        (((hσ_cd.contDiffAt (hWinv_open.mem_nhds hq_Winv)).of_le (by simp)).differentiableAt
          one_ne_zero)
      have hsp_jet_hd : HasDerivAt (fun s : ℝ => spatialProj4 (S.transverseJet4 (W_n x) s))
          (spatialProj4 (S.outwardNull4 (W_n x))) 0 := by
        apply hasDerivAt_vec3_of_coords
        intro k
        simpa [spatialProj4] using S.hasDerivAt_transverseJet4_coord (W_n x) 0 k.succ
      have hσ_at : HasFDerivAt σ_3 (fderiv ℝ σ_3 (S.Ψ₃ (W_n x)))
          (spatialProj4 (S.transverseJet4 (W_n x) 0)) := by
        rw [hz0, S.spatialProj4_horizonEmbed4]; exact hσ_d.hasFDerivAt
      change deriv (σ_3 ∘ fun s : ℝ => spatialProj4 (S.transverseJet4 (W_n x) s)) 0 = _
      rw [(hσ_at.comp_hasDerivAt 0 hsp_jet_hd).deriv]
      exact hσ_3_rad (W_n x) hw_sph
    exact ⟨hh00, hh01, hh10, hh11, hha_orth, hhab, hdR_00, hdRR_00, hdR_0a, hSpb0, hdR_Spb⟩
  have h0_B : (0 : Vec2) ∈ Metric.ball (0 : Vec2) r₀ := Metric.mem_ball_self hr₀
  have h0_U : (0 : Vec4) ∈ U := by
    rw [← embed23_zero_eq_rayEmbed1_zero.1]
    exact mem_corotBox4_embed23 hr₀ h0_B
  have hh0_eq : h 0 = corotNullNormalMat4 := by
    rw [← embed23_zero_eq_rayEmbed1_zero.1]
    obtain ⟨h00, h01, h10, h11, ha_orth, hab, _⟩ := hslice_x 0 h0_B
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, corotNullNormalMat4,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
    · exact h00
    · exact h01
    · exact (ha_orth 0).1
    · exact (ha_orth 1).1
    · exact h10
    · exact h11
    · exact (ha_orth 0).2.2.1
    · exact (ha_orth 1).2.2.1
    · exact (ha_orth 0).2.1
    · exact (ha_orth 0).2.2.2
    · simpa [fin2To4] using (hab 0 0).trans (hmetric0 0 0)
    · simpa [fin2To4] using (hab 0 1).trans (hmetric0 0 1)
    · exact (ha_orth 1).2.1
    · exact (ha_orth 1).2.2.2
    · simpa [fin2To4] using (hab 1 0).trans (hmetric0 1 0)
    · simpa [fin2To4] using (hab 1 1).trans (hmetric0 1 1)
  have hJ0_unit : IsUnit (jacobianMat4 Φ 0).det := by
    have hdet_h : IsUnit (h 0).det := by
      rw [hh0_eq, corotNullNormalMat4_det]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have hdet_eq : (h 0).det =
        (jacobianMat4 Φ 0).det * (S.g (Φ 0)).det * (jacobianMat4 Φ 0).det := by
      dsimp only [h, pullbackSym2_4]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    rw [isUnit_iff_ne_zero] at hdet_h ⊢
    intro h0
    rw [hdet_eq, h0, zero_mul, zero_mul] at hdet_h
    exact hdet_h rfl
  have hdR_01 : pderiv4 1 (fun z => h z 0 1) 0 = 0 := by
    have hG0 : IsUnit (S.g (Φ 0)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (S.vacuum.lorentzian _ (hΦ_maps_Ω h0_U)).det_neg)
    have hΦ_ray : ∀ s ∈ Set.Ioo (-r₀) r₀,
        Φ (rayEmbed1 s) = S.transverseJet4 (W_n 0) s := by
      intro s hs
      rw [hΦ_eq_add]
      have hc0 : (rayEmbed1 s) 0 = 0 := rfl
      have hc1 : (rayEmbed1 s) 1 = s := rfl
      rw [hc0, hc1, proj23_rayEmbed1]
      simp only [mul_zero, zero_smul, add_zero]
      exact S.periodic_collar_flow.flow_zero _ (hWinv_sub (hjet_maps s hs 0 h0_B))
    have hgam11 : ∀ c : Fin 4, christoffel4 h 0 c 1 1 = 0 := by
      intro c
      have h2_le : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
      have h1_le : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
      rw [show christoffel4 h 0 c 1 1 =
          christoffel4 (pullbackSym2_4 Φ S.g) 0 c 1 1 from rfl,
        christoffel4_pullback_on hU_open S.vacuum.open_domain hΦ_maps_Ω
          (hΦ_cd.of_le h2_le)
          (fun p q => (S.vacuum.smooth p q).of_le h1_le)
          (fun z hz => (S.vacuum.lorentzian z hz).symm)
          h0_U hJ0_unit hG0 c 1 1]
      have hbr0 : ∀ k : Fin 4,
          (∑ p : Fin 4, ∑ q : Fin 4,
            christoffel4 S.g (Φ 0) k p q *
              jacobianMat4 Φ 0 p 1 * jacobianMat4 Φ 0 q 1) +
          pderiv4 1 (pderiv4 1 (fun z => Φ z k)) 0 = 0 := by
        intro k
        have hΦk_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Φ z k) U :=
          (coordCLM4 k).contDiff.comp_contDiffOn hΦ_cd
        have hJ1 : ∀ p : Fin 4,
            jacobianMat4 Φ 0 p 1 = deriv (fun s : ℝ => S.transverseJet4 (W_n 0) s p) 0 := by
          intro p
          have hΦp_d : DifferentiableAt ℝ (fun z => Φ z p) (rayEmbed1 0) := by
            rw [embed23_zero_eq_rayEmbed1_zero.2]
            exact (((((coordCLM4 p).contDiff.comp_contDiffOn hΦ_cd).contDiffAt
              (hU_open.mem_nhds h0_U)).of_le (by simp)).differentiableAt one_ne_zero)
          unfold jacobianMat4
          simp only [Matrix.of_apply]
          rw [← embed23_zero_eq_rayEmbed1_zero.2, ← deriv_comp_rayEmbed1 hΦp_d]
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₀, hr₀⟩] with s hs
          exact congr_fun (hΦ_ray s hs) p
        have hdd1 : pderiv4 1 (pderiv4 1 (fun z => Φ z k)) 0 =
            deriv (deriv (fun s : ℝ => S.transverseJet4 (W_n 0) s k)) 0 := by
          have hp1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 1 (fun z => Φ z k)) U :=
            contDiffOn_pderiv4_top 1 hU_open hΦk_cd
          have hp1_d0 : DifferentiableAt ℝ (pderiv4 1 (fun z => Φ z k)) (rayEmbed1 0) := by
            rw [embed23_zero_eq_rayEmbed1_zero.2]
            exact (((hp1_cd.contDiffAt (hU_open.mem_nhds h0_U)).of_le
              (by simp)).differentiableAt one_ne_zero)
          rw [← embed23_zero_eq_rayEmbed1_zero.2, ← deriv_comp_rayEmbed1 hp1_d0]
          have hev1 : (fun s : ℝ => pderiv4 1 (fun z => Φ z k) (rayEmbed1 s)) =ᶠ[nhds 0]
              deriv (fun t : ℝ => S.transverseJet4 (W_n 0) t k) := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr₀, hr₀⟩] with s hs
            have hds : DifferentiableAt ℝ (fun z => Φ z k) (rayEmbed1 s) :=
              (((hΦk_cd.contDiffAt (hU_open.mem_nhds (mem_corotBox4_rayEmbed1 hr₀ hs))).of_le
                (by simp)).differentiableAt one_ne_zero)
            rw [← deriv_comp_rayEmbed1 hds]
            refine Filter.EventuallyEq.deriv_eq ?_
            filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
            exact congr_fun (hΦ_ray t ht) k
          exact hev1.deriv_eq
        have hΦ0 : Φ 0 = S.transverseJet4 (W_n 0) 0 := by
          rw [← embed23_zero_eq_rayEmbed1_zero.2]
          exact hΦ_ray 0 ⟨neg_lt_zero.mpr hr₀, hr₀⟩
        simp_rw [hJ1, hdd1, hΦ0]
        have hga := congr_fun (S.geodesicAccel4_transverseJet4_zero (W_n 0)) k
        unfold geodesicAccel4 at hga
        simp only [Pi.zero_apply] at hga
        linarith only [hga]
      exact Finset.sum_eq_zero fun k _ => by rw [hbr0 k, mul_zero]
    have hh0_unit : IsUnit (h 0).det := by
      rw [hh0_eq, corotNullNormalMat4_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)
    have hsum0 : ∑ c : Fin 4, h 0 0 c * christoffel4 h 0 c 1 1 = 0 := by
      simp_rw [hgam11, mul_zero, Finset.sum_const_zero]
    unfold christoffel4 at hsum0
    have hmul_inv := Matrix.mul_nonsing_inv (h 0) hh0_unit
    have hentry : ∀ ρ : Fin 4, (∑ c : Fin 4, h 0 0 c * (h 0)⁻¹ c ρ) = if 0 = ρ then 1 else 0 :=
      fun ρ => by
        have := congr_fun (congr_fun hmul_inv 0) ρ
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hcollapse :
        (∑ c : Fin 4, h 0 0 c * ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (h 0)⁻¹ c ρ *
          (pderiv4 1 (fun y => h y 1 ρ) 0 + pderiv4 1 (fun y => h y 1 ρ) 0 -
            pderiv4 ρ (fun y => h y 1 1) 0))) =
        (1 / 2 : ℝ) * (2 * pderiv4 1 (fun y => h y 1 0) 0 -
          pderiv4 0 (fun y => h y 1 1) 0) := by
      calc
        (∑ c : Fin 4, h 0 0 c * ((1 / 2 : ℝ) * ∑ ρ : Fin 4, (h 0)⁻¹ c ρ *
            (pderiv4 1 (fun y => h y 1 ρ) 0 + pderiv4 1 (fun y => h y 1 ρ) 0 -
              pderiv4 ρ (fun y => h y 1 1) 0)))
          = (1 / 2 : ℝ) * ∑ ρ : Fin 4, (∑ c : Fin 4, h 0 0 c * (h 0)⁻¹ c ρ) *
              (2 * pderiv4 1 (fun y => h y 1 ρ) 0 - pderiv4 ρ (fun y => h y 1 1) 0) := by
                simp only [Fin.sum_univ_four]; ring
        _ = (1 / 2 : ℝ) * (2 * pderiv4 1 (fun y => h y 1 0) 0 -
              pderiv4 0 (fun y => h y 1 1) 0) := by
                simp_rw [hentry]; simp
    rw [hcollapse, (hp0_zero 0 h0_U).1 1 1, sub_zero] at hsum0
    have hd10 : pderiv4 1 (fun y => h y 1 0) 0 = 0 := by linarith only [hsum0]
    have hsym_ev : (fun y => h y 0 1) =ᶠ[nhds 0] (fun y => h y 1 0) := by
      filter_upwards [hU_open.mem_nhds h0_U] with y hy
      have := congr_fun (congr_fun (hh_symm y hy) 1) 0
      simpa [Matrix.transpose_apply] using this
    rw [pderiv4_eq_of_eventuallyEq hsym_ev 1, hd10]
  -- Evaluate `τ b R` along `R ∈ (-r₀, r₀)`
  refine ⟨hΦ_maps, hΦ_cd, hh_cd, hSpb_cd, hh_symm, hfd_basis, hh_formula, hSpb_formula,
    hp0_zero, hslice_x, hh0_eq, hJ0_unit, hdR_01, ?_⟩
  let τ : Fin 4 → ℝ → ℝ := fun b R =>
    bilinForm4 (S.g (Φ (rayEmbed1 R))) (stationaryVec4 (Φ (rayEmbed1 R)))
      (fderiv ℝ Φ (rayEmbed1 R) (basisVec4 b))
  have hΦ_ray : ∀ s ∈ Set.Ioo (-r₀) r₀, Φ (rayEmbed1 s) = S.transverseJet4 (W_n 0) s := by
    intro s hs
    rw [hΦ_eq_add]
    have hc0 : (rayEmbed1 s) 0 = 0 := rfl
    have hc1 : (rayEmbed1 s) 1 = s := rfl
    rw [hc0, hc1, proj23_rayEmbed1]
    simp only [mul_zero, zero_smul, add_zero]
    exact S.periodic_collar_flow.flow_zero _ (hWinv_sub (hjet_maps s hs 0 h0_B))
  have hfd_ray : ∀ s ∈ Set.Ioo (-r₀) r₀, ∀ b : Fin 4,
      fderiv ℝ Φ (rayEmbed1 s) (basisVec4 b) = corotFrame4 S W_n b s 0 := by
    intro s hs b
    have hs_U := mem_corotBox4_rayEmbed1 hr₀ hs
    rw [hfd_basis _ hs_U b]
    have hc0 : (rayEmbed1 s) 0 = 0 := rfl
    have hc1 : (rayEmbed1 s) 1 = s := rfl
    rw [hc0, hc1, proj23_rayEmbed1]
    simp only [mul_zero]
    have hz : S.transverseJet4 (W_n 0) s ∈ Ucol := hWinv_sub (hjet_maps s hs 0 h0_B)
    have hev_id : S.Φ_col 0 =ᶠ[nhds (S.transverseJet4 (W_n 0) s)] id := by
      filter_upwards [hUcol_open.mem_nhds hz] with z' hz'
      exact S.periodic_collar_flow.flow_zero z' hz'
    rw [hev_id.fderiv_eq]
    simp only [fderiv_id, ContinuousLinearMap.id_apply]
  have hτ_cd : ∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (τ b) (Set.Ioo (-r₀) r₀) := by
    intro b
    have hray_maps : MapsTo rayEmbed1 (Set.Ioo (-r₀) r₀) U :=
      fun _ hs => mem_corotBox4_rayEmbed1 hr₀ hs
    have hfd_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ Φ y (basisVec4 b)) U :=
      (hΦ_cd.fderiv_of_isOpen hU_open (by simp)).clm_apply contDiffOn_const
    unfold τ bilinForm4
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun s => stationaryVec4 (Φ (rayEmbed1 s)) μ) (Set.Ioo (-r₀) r₀) := contDiffOn_const
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => S.g (Φ (rayEmbed1 s)) μ ν) (Set.Ioo (-r₀) r₀) :=
      ((S.vacuum.smooth μ ν).comp hΦ_cd hΦ_maps_Ω).comp contDiff_rayEmbed1.contDiffOn hray_maps
    have h3 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun s => fderiv ℝ Φ (rayEmbed1 s) (basisVec4 b) ν) (Set.Ioo (-r₀) r₀) :=
      ((coordCLM4 ν).contDiff.comp_contDiffOn hfd_cd).comp contDiff_rayEmbed1.contDiffOn hray_maps
    exact (h1.mul h2).mul h3
  have hT_decomp : ∀ z : Vec4,
      stationaryVec4 z = S.ε_K • S.orientedGen4 z + S.Ω_rot • S.Z_col z := by
    intro z; ext μ
    simp only [orientedGen4, rawGen4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hε2 : S.ε_K ^ 2 = 1 := S.ε_K_sq
    calc
      stationaryVec4 z μ
          = (S.ε_K ^ 2) * (stationaryVec4 z μ - S.Ω_rot * S.Z_col z μ) +
              S.Ω_rot * S.Z_col z μ := by rw [hε2]; ring
      _ = S.ε_K * (S.ε_K * (stationaryVec4 z μ - S.Ω_rot * S.Z_col z μ)) +
            S.Ω_rot * S.Z_col z μ := by ring
  have hw0_sph : W_n 0 ∈ unitSphere3 := hWn_sph 0 h0_B
  have hw0_ssh : W_n 0 ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw0_sph
  let p₀ := S.horizonEmbed4 (W_n 0)
  have hp₀_hor : p₀ ∈ stationaryCylinder4 S.horizonSection3 :=
    S.horizonEmbed4_maps_horizon hw0_sph
  have hp₀_col : p₀ ∈ Ucol := S.horizonEmbed4_maps_collar hw0_ssh
  have hz0_0 : S.transverseJet4 (W_n 0) 0 = p₀ := S.transverseJet4_zero (W_n 0)
  have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀ := ⟨neg_lt_zero.mpr hr₀, hr₀⟩
  have hZ_tang0 : S.Z_col p₀ = S.tangEmbedVec4 (W_n 0) (S.sphereGen3 (W_n 0)) := by
    dsimp only [p₀]
    rw [S.Z_col_horizonEmbed4 hw0_ssh]
    unfold tangEmbedVec4
    rw [tangProj3_eq_self_of_orth (S.sphereGen3_tangent_unitSphere3 hw0_sph)]
  have hgs₀ : (S.g p₀).IsSymm := (S.vacuum.lorentzian _ (S.W_col_sub hp₀_col)).symm
  have hτ0_0 : τ 0 0 = 0 := by
    dsimp only [τ]
    rw [hΦ_ray 0 h0_Ioo, hfd_ray 0 h0_Ioo 0]
    dsimp only [corotFrame4]
    rw [hz0_0, hT_decomp p₀, bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left]
    change S.ε_K * quadForm4 (S.g p₀) (S.orientedGen4 p₀) +
        S.Ω_rot * bilinForm4 (S.g p₀) (S.Z_col p₀) (S.orientedGen4 p₀) = 0
    rw [S.orientedGen4_null_on_horizon hp₀_hor, mul_zero, zero_add,
        bilinForm4_symm hgs₀, hZ_tang0, S.orientedGen4_orth_tangEmbedVec4 hw0_sph, mul_zero]
  have hdτ0_0 : deriv (τ 0) 0 = S.Ω_rot * S.horizonTwistAxial3 (W_n 0) := by
    have hev : τ 0 =ᶠ[nhds 0] fun s : ℝ =>
        S.ε_K * h (rayEmbed1 s) 0 0 +
        S.Ω_rot * ∑ μ : Fin 4,
          covectorLower4 S.g S.orientedGen4 (S.transverseJet4 (W_n 0) s) μ *
            S.Z_col (S.transverseJet4 (W_n 0) s) μ := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with s hs
      dsimp only [τ]
      rw [hΦ_ray s hs, hfd_ray s hs 0, hT_decomp, bilinForm4_add_left,
          bilinForm4_smul_left, bilinForm4_smul_left]
      have hh00_s : h (rayEmbed1 s) 0 0 =
          bilinForm4 (S.g (S.transverseJet4 (W_n 0) s))
            (corotFrame4 S W_n 0 s 0) (corotFrame4 S W_n 0 s 0) := by
        rw [hh_formula _ (mem_corotBox4_rayEmbed1 hr₀ hs) 0 0, proj23_rayEmbed1]; rfl
      rw [hh00_s]
      congr 1; congr 1
      dsimp only [corotFrame4]
      have hgs_s := (S.vacuum.lorentzian _
        (S.W_col_sub (hWinv_sub (hjet_maps s hs 0 h0_B)))).symm
      rw [bilinForm4_symm hgs_s]
      unfold covectorLower4 bilinForm4
      have hsym : ∀ c d : Fin 4,
          S.g (S.transverseJet4 (W_n 0) s) c d = S.g (S.transverseJet4 (W_n 0) s) d c :=
        fun c d => by
          have := congr_fun (congr_fun hgs_s d) c
          simpa [Matrix.transpose_apply] using this
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [hsym ν μ]; ring
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (fun s : ℝ => S.ε_K * h (rayEmbed1 s) 0 0) 0 0 := by
      have hh_d0 : DifferentiableAt ℝ (fun z => h z 0 0) (rayEmbed1 0) := by
        rw [embed23_zero_eq_rayEmbed1_zero.2]
        exact ((((hh_cd 0 0).contDiffAt (hU_open.mem_nhds h0_U)).of_le
          (by simp)).differentiableAt one_ne_zero)
      have hc := (hh_d0.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rayEmbed1 0)).const_mul S.ε_K
      have hp0 : pderiv4 1 (fun z => h z 0 0) (rayEmbed1 0) = 0 := by
        rw [embed23_zero_eq_rayEmbed1_zero.2, ← embed23_zero_eq_rayEmbed1_zero.1]
        exact (hslice_x 0 h0_B).2.2.2.2.2.2.1
      refine hc.congr_deriv ?_
      unfold pderiv4 at hp0
      rw [hp0, mul_zero]
    have hZ_d : DifferentiableAt ℝ S.Z_col p₀ :=
      ((((contDiffOn_pi.mpr S.periodic_collar_flow.killing.smooth).contDiffAt
        (hUcol_open.mem_nhds hp₀_col)).of_le (by simp)).differentiableAt one_ne_zero)
    have hjet_hd : HasDerivAt (S.transverseJet4 (W_n 0)) (S.outwardNull4 (W_n 0)) 0 :=
      hasDerivAt_vec4_of_coords fun ν => by
        simpa using S.hasDerivAt_transverseJet4_coord (W_n 0) 0 ν
    have hZ_jet_hd : HasDerivAt (fun s : ℝ => S.Z_col (S.transverseJet4 (W_n 0) s))
        (fderiv ℝ S.outwardNull4 (W_n 0) (S.sphereGen3 (W_n 0))) 0 := by
      have hat : HasFDerivAt S.Z_col (fderiv ℝ S.Z_col p₀) (S.transverseJet4 (W_n 0) 0) := by
        rw [hz0_0]; exact hZ_d.hasFDerivAt
      have hc := hat.comp_hasDerivAt 0 hjet_hd
      rwa [S.fderiv_Z_col_outwardNull4 hw0_sph] at hc
    have hterm : ∀ μ : Fin 4,
        HasDerivAt
          (fun s : ℝ => covectorLower4 S.g S.orientedGen4 (S.transverseJet4 (W_n 0) s) μ *
            S.Z_col (S.transverseJet4 (W_n 0) s) μ)
          ((∑ ν : Fin 4, S.outwardNull4 (W_n 0) ν *
              pderiv4 ν (fun z => covectorLower4 S.g S.orientedGen4 z μ) p₀) *
            fderiv ℝ S.horizonEmbed4 (W_n 0) (S.sphereGen3 (W_n 0)) μ +
           covectorLower4 S.g S.orientedGen4 p₀ μ *
            fderiv ℝ S.outwardNull4 (W_n 0) (S.sphereGen3 (W_n 0)) μ) 0 := by
      intro μ
      have hcov_d : DifferentiableAt ℝ (fun z => covectorLower4 S.g S.orientedGen4 z μ)
          (S.transverseJet4 (W_n 0) 0) := by
        rw [hz0_0]
        exact (((S.contDiffOn_covectorLower_orientedGen4 μ).contDiffAt
          (hUcol_open.mem_nhds hp₀_col)).of_le (by simp)).differentiableAt one_ne_zero
      have hc1 := hasDerivAt_comp_vec4_curve hcov_d
        (fun ν => by simpa using S.hasDerivAt_transverseJet4_coord (W_n 0) 0 ν)
      rw [hz0_0] at hc1
      have hc2 : HasDerivAt (fun s : ℝ => S.Z_col (S.transverseJet4 (W_n 0) s) μ)
          (fderiv ℝ S.outwardNull4 (W_n 0) (S.sphereGen3 (W_n 0)) μ) 0 :=
        (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt 0 hZ_jet_hd
      have hm := hc1.fun_mul hc2
      rw [hz0_0] at hm
      have hZp : S.Z_col p₀ μ = fderiv ℝ S.horizonEmbed4 (W_n 0) (S.sphereGen3 (W_n 0)) μ :=
        congr_fun (S.Z_col_horizonEmbed4 hw0_ssh) μ
      rwa [hZp] at hm
    have hd2 := (HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hterm μ).const_mul S.Ω_rot
    rw [(hd1.fun_add hd2).deriv, zero_add, Finset.sum_add_distrib]
    rfl
  have hτ1_0 : τ 1 0 = S.ε_K := by
    dsimp only [τ]
    rw [hΦ_ray 0 h0_Ioo, hfd_ray 0 h0_Ioo 1]
    dsimp only [corotFrame4]
    simp only [zero_smul, add_zero]
    rw [hz0_0, hT_decomp p₀, bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left,
        S.bilinForm4_orientedGen4_outwardNull4 hw0_sph, mul_one,
        bilinForm4_symm hgs₀, hZ_tang0, S.outwardNull4_orth_tangEmbedVec4 hw0_sph,
        mul_zero, add_zero]
  have hτa_0 : ∀ a : Fin 2,
      τ (fin2To4 a) 0 =
        S.Ω_rot * bilinForm3 (S.sphereMetric3 (W_n 0)) (S.sphereGen3 (W_n 0))
          (fderiv ℝ W_n 0 (basisVec2 a)) := by
    intro a
    dsimp only [τ]
    rw [hΦ_ray 0 h0_Ioo, hfd_ray 0 h0_Ioo (fin2To4 a)]
    have hvtang : (∑ k : Fin 3, W_n 0 k * fderiv ℝ W_n 0 (basisVec2 a) k) = 0 :=
      fderiv_sphereChart2_orth_self hWn_cd hWn_sph h0_B a
    have hcf : corotFrame4 S W_n (fin2To4 a) 0 0 =
        S.tangEmbedVec4 (W_n 0) (fderiv ℝ W_n 0 (basisVec2 a)) := by
      have h1 : corotFrame4 S W_n (fin2To4 a) 0 0 =
          fderiv ℝ S.horizonEmbed4 (W_n 0) (fderiv ℝ W_n 0 (basisVec2 a)) := by
        fin_cases a <;> simp [corotFrame4, fin2To4]
      rw [h1]; unfold tangEmbedVec4; rw [tangProj3_eq_self_of_orth hvtang]
    rw [hz0_0, hcf, hT_decomp p₀, bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left,
        S.orientedGen4_orth_tangEmbedVec4 hw0_sph, mul_zero, zero_add, hZ_tang0]
    congr 1
    have hb := S.bilinForm3_sphereMetric3 (W_n 0)
      (S.sphereGen3 (W_n 0)) (fderiv ℝ W_n 0 (basisVec2 a))
    rw [S.sphereGen3_tangent_unitSphere3 hw0_sph, zero_mul, zero_add] at hb
    exact hb.symm
  exact ⟨hτ_cd, hτ0_0, hdτ0_0, hτ1_0, hτa_0⟩

private lemma corotBox4_mixed_pderiv_zero {r₀ : ℝ} (hr₀ : 0 < r₀) {F : Vec4 → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (corotBox4 r₀)) :
    (∀ a : Fin 2,
      pderiv4 (fin2To4 a) F 0 = pderiv2 a (fun x => F (embed23 x)) 0) ∧
    (∀ a b : Fin 2,
      pderiv4 (fin2To4 a) (pderiv4 (fin2To4 b) F) 0 =
        pderiv2 a (pderiv2 b (fun x => F (embed23 x))) 0) ∧
    (∀ a : Fin 2,
      deriv (fun R => pderiv4 (fin2To4 a) F (rayEmbed1 R)) 0 =
        pderiv2 a (fun x => pderiv4 1 F (embed23 x)) 0) ∧
    (∀ a b : Fin 2,
      deriv (fun R => pderiv4 (fin2To4 a) (pderiv4 (fin2To4 b) F) (rayEmbed1 R)) 0 =
        pderiv2 a (pderiv2 b (fun x => pderiv4 1 F (embed23 x))) 0) ∧
    (∀ a : Fin 2,
      deriv (deriv (fun R => pderiv4 (fin2To4 a) F (rayEmbed1 R))) 0 =
        pderiv2 a (fun x => pderiv4 1 (pderiv4 1 F) (embed23 x)) 0) := by
  let U : Set Vec4 := corotBox4 r₀
  have hU : IsOpen U := isOpen_corotBox4 r₀
  have h0_B : (0 : Vec2) ∈ Metric.ball (0 : Vec2) r₀ := Metric.mem_ball_self hr₀
  have h0_I : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀ := ⟨neg_lt_zero.mpr hr₀, hr₀⟩
  have h0_U : (0 : Vec4) ∈ U := by
    rw [← embed23_zero_eq_rayEmbed1_zero.1]
    exact mem_corotBox4_embed23 hr₀ h0_B
  have hdiff : ∀ {G : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) G U → ∀ y ∈ U, DifferentiableAt ℝ G y :=
    fun hG y hy => (((hG.contDiffAt (hU.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero)
  have hcd2 : ∀ {G : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) G U → ∀ y ∈ U, ContDiffAt ℝ 2 G y :=
    fun hG y hy => (hG.contDiffAt (hU.mem_nhds hy)).of_le (by simp)
  have hp_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ F) U :=
    fun μ => contDiffOn_pderiv4_top μ hU hF
  have hpp_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ (pderiv4 ν F)) U :=
    fun μ ν => contDiffOn_pderiv4_top μ hU (hp_cd ν)
  have hemb_eval : ∀ {G : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) G U → ∀ a : Fin 2,
      pderiv4 (fin2To4 a) G 0 = pderiv2 a (fun x => G (embed23 x)) 0 := by
    intro G hG a
    have h1 := pderiv2_comp_embed23 (x := 0)
      (hdiff hG (embed23 0) (mem_corotBox4_embed23 hr₀ h0_B)) a
    rw [embed23_zero_eq_rayEmbed1_zero.1] at h1
    exact h1.symm
  have hemb_eval2 : ∀ {G : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) G U → ∀ a b : Fin 2,
      pderiv4 (fin2To4 a) (pderiv4 (fin2To4 b) G) 0 =
        pderiv2 a (pderiv2 b (fun x => G (embed23 x))) 0 := by
    intro G hG a b
    have hpb_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 (fin2To4 b) G) U :=
      contDiffOn_pderiv4_top (fin2To4 b) hU hG
    rw [hemb_eval hpb_cd a]
    have hev : (fun x => pderiv4 (fin2To4 b) G (embed23 x)) =ᶠ[nhds (0 : Vec2)]
        pderiv2 b (fun z => G (embed23 z)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
      exact (pderiv2_comp_embed23 (hdiff hG _ (mem_corotBox4_embed23 hr₀ hx)) b).symm
    change (fderiv ℝ (fun x => pderiv4 (fin2To4 b) G (embed23 x)) 0) (basisVec2 a) =
      (fderiv ℝ (pderiv2 b (fun z => G (embed23 z))) 0) (basisVec2 a)
    rw [hev.fderiv_eq]
  have hray_eval : ∀ {G : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) G U →
      deriv (fun R => G (rayEmbed1 R)) 0 = pderiv4 1 G 0 := by
    intro G hG
    have h1 := deriv_comp_rayEmbed1 (R := 0) (hdiff hG (rayEmbed1 0) (mem_corotBox4_rayEmbed1 hr₀ h0_I))
    rwa [embed23_zero_eq_rayEmbed1_zero.2] at h1
  refine ⟨fun a => hemb_eval hF a, fun a b => hemb_eval2 hF a b, fun a => ?_, fun a b => ?_,
    fun a => ?_⟩
  · rw [hray_eval (hp_cd (fin2To4 a)), pderiv4_comm 1 (fin2To4 a) (hcd2 hF 0 h0_U)]
    exact hemb_eval (hp_cd 1) a
  · rw [hray_eval (hpp_cd (fin2To4 a) (fin2To4 b)),
        pderiv4_comm 1 (fin2To4 a) (hcd2 (hp_cd (fin2To4 b)) 0 h0_U)]
    have hev : pderiv4 1 (pderiv4 (fin2To4 b) F) =ᶠ[nhds 0]
        pderiv4 (fin2To4 b) (pderiv4 1 F) := by
      filter_upwards [hU.mem_nhds h0_U] with y hy
      exact pderiv4_comm 1 (fin2To4 b) (hcd2 hF y hy)
    rw [pderiv4_eq_of_eventuallyEq hev (fin2To4 a)]
    exact hemb_eval2 (hp_cd 1) a b
  · have hev : deriv (fun R => pderiv4 (fin2To4 a) F (rayEmbed1 R)) =ᶠ[nhds 0]
        fun R => pderiv4 1 (pderiv4 (fin2To4 a) F) (rayEmbed1 R) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_I] with R hR
      exact deriv_comp_rayEmbed1 (hdiff (hp_cd (fin2To4 a)) _ (mem_corotBox4_rayEmbed1 hr₀ hR))
    rw [hev.deriv_eq, hray_eval (hpp_cd 1 (fin2To4 a))]
    have hev2 : pderiv4 1 (pderiv4 (fin2To4 a) F) =ᶠ[nhds 0]
        pderiv4 (fin2To4 a) (pderiv4 1 F) := by
      filter_upwards [hU.mem_nhds h0_U] with y hy
      exact pderiv4_comm 1 (fin2To4 a) (hcd2 hF y hy)
    rw [pderiv4_eq_of_eventuallyEq hev2 1,
        pderiv4_comm 1 (fin2To4 a) (hcd2 (hp_cd 1) 0 h0_U)]
    exact hemb_eval (hpp_cd 1 1) a

private lemma corotSingle4_hessian_r_jets (S : RotatingDegenerateVacuumExterior4)
    {W_inv : Set Vec3} {σ_3 y_S : Vec3 → ℝ}
    (hWinv_open : IsOpen W_inv) (hWinv_sub : W_inv ⊆ S.W_col)
    (hWinv_flow : ∀ α : ℝ, ∀ q ∈ W_inv, S.spatialFlow3 α q ∈ W_inv)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    (hσ_flow : ∀ α : ℝ, ∀ q ∈ W_inv, σ_3 (S.spatialFlow3 α q) = σ_3 q)
    (hσ_H : ∀ q ∈ W_inv, q ∈ S.horizonSection3 ↔ σ_3 q = 0)
    (hσ_3_rad : ∀ w ∈ unitSphere3,
      fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) = 1 / (1 + (y_S w) ^ 2))
    {W_n : Vec2 → Vec3} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hWn_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_n (Metric.ball 0 r₀))
    (hWn_sph : ∀ x ∈ Metric.ball 0 r₀, W_n x ∈ unitSphere3)
    (hjet_maps : ∀ R ∈ Set.Ioo (-r₀) r₀, ∀ x ∈ Metric.ball 0 r₀,
      S.transverseJet4 (W_n x) R ∈ stationaryCylinder4 W_inv)
    (hmetric0 : ∀ a b : Fin 2,
      bilinForm3 (S.sphereMetric3 (W_n 0))
        (fderiv ℝ W_n 0 (basisVec2 a)) (fderiv ℝ W_n 0 (basisVec2 b)) =
        if a = b then 1 else 0)
    (hdmetric0 : ∀ a b c : Fin 2,
      pderiv2 c (fun x => bilinForm3 (S.sphereMetric3 (W_n x))
        (fderiv ℝ W_n x (basisVec2 a)) (fderiv ℝ W_n x (basisVec2 b))) 0 = 0) :
    let Φ := corotSingle4 S W_n
    let h := pullbackSym2_4 Φ S.g
    let S_pb := fun y : Vec4 => σ_3 (spatialProj4 (Φ y))
    let H_ray : Fin 4 → Fin 4 → ℝ → ℝ := fun μ ν R =>
      pderiv4 μ (pderiv4 ν S_pb) (rayEmbed1 R) -
        ∑ σ : Fin 4, christoffel4 h (rayEmbed1 R) σ μ ν * pderiv4 σ S_pb (rayEmbed1 R)
    let S1_fn : Vec2 → ℝ := fun x => 1 / (1 + (y_S (W_n x)) ^ 2)
    let A_fn : Vec2 → ℝ := fun x => S.horizonRedshiftCoeff3 (W_n x)
    let om_fn : Fin 2 → Vec2 → ℝ := fun a x =>
      S.horizonTwistForm3 (W_n x) (fderiv ℝ W_n x (basisVec2 a))
    let s1 := S1_fn 0
    let s1_0 := pderiv2 0 S1_fn 0
    let s1_1 := pderiv2 1 S1_fn 0
    let s1_00 := pderiv2 0 (pderiv2 0 S1_fn) 0
    let s1_01 := pderiv2 0 (pderiv2 1 S1_fn) 0
    let s1_11 := pderiv2 1 (pderiv2 1 S1_fn) 0
    let A0 := A_fn 0
    let A_0 := pderiv2 0 A_fn 0
    let A_1 := pderiv2 1 A_fn 0
    let om0 := om_fn 0 0
    let om1 := om_fn 1 0
    let om0_0 := pderiv2 0 (om_fn 0) 0
    let om0_1 := pderiv2 1 (om_fn 0) 0
    let om1_0 := pderiv2 0 (om_fn 1) 0
    let om1_1 := pderiv2 1 (om_fn 1) 0
    H_ray 0 0 0 = 0 ∧
    deriv (H_ray 0 0) 0 = 0 ∧
    deriv (deriv (H_ray 0 0)) 0 = 0 ∧
    (1 / 6 : ℝ) * deriv (deriv (deriv (H_ray 0 0))) 0 =
      -(A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) * A0 -
        (1 / 2 : ℝ) * (s1_0 - om0 * s1) * A_0 - (1 / 2 : ℝ) * (s1_1 - om1 * s1) * A_1 ∧
    H_ray 0 1 0 = 0 ∧
    deriv (H_ray 0 1) 0 =
      A0 * s1 + (1 / 2 : ℝ) * om0 * (om0 * s1 - s1_0) +
        (1 / 2 : ℝ) * om1 * (om1 * s1 - s1_1) ∧
    H_ray 0 2 0 = 0 ∧
    deriv (H_ray 0 2) 0 = 0 ∧
    (1 / 2 : ℝ) * deriv (deriv (H_ray 0 2)) 0 =
      (1 / 2 : ℝ) * A_0 * s1 +
        (1 / 2 : ℝ) * om0 * (A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) -
        (1 / 2 : ℝ) * (s1_1 - om1 * s1) * (om1_0 - om0_1) ∧
    H_ray 0 3 0 = 0 ∧
    deriv (H_ray 0 3) 0 = 0 ∧
    (1 / 2 : ℝ) * deriv (deriv (H_ray 0 3)) 0 =
      (1 / 2 : ℝ) * A_1 * s1 +
        (1 / 2 : ℝ) * om1 * (A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) -
        (1 / 2 : ℝ) * (s1_0 - om0 * s1) * (om0_1 - om1_0) ∧
    H_ray 1 2 0 = s1_0 - (1 / 2 : ℝ) * om0 * s1 ∧
    H_ray 1 3 0 = s1_1 - (1 / 2 : ℝ) * om1 * s1 ∧
    H_ray 2 2 0 = 0 ∧
    deriv (H_ray 2 2) 0 = s1_00 - om0_0 * s1 ∧
    H_ray 2 3 0 = 0 ∧
    deriv (H_ray 2 3) 0 = s1_01 - (1 / 2 : ℝ) * (om1_0 + om0_1) * s1 ∧
    H_ray 3 3 0 = 0 ∧
    deriv (H_ray 3 3) 0 = s1_11 - om1_1 * s1 ∧
    (∀ μ ν : Fin 4, H_ray μ ν 0 = H_ray ν μ 0 ∧
      deriv (H_ray μ ν) 0 = deriv (H_ray ν μ) 0 ∧
      deriv (deriv (H_ray μ ν)) 0 = deriv (deriv (H_ray ν μ)) 0) := by
  intro Φ h S_pb H_ray S1_fn A_fn om_fn s1 s1_0 s1_1 s1_00 s1_01 s1_11
    A0 A_0 A_1 om0 om1 om0_0 om0_1 om1_0 om1_1
  have hjets :=
    corotSingle4_jets S hWinv_open hWinv_sub hWinv_flow hσ_cd hσ_flow hσ_H hσ_3_rad
      hr₀ hWn_cd hWn_sph hjet_maps hmetric0
  have hh_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h y μ ν) (corotBox4 r₀) :=
    hjets.2.2.1
  have hSpb_cd : ContDiffOn ℝ (⊤ : ℕ∞) S_pb (corotBox4 r₀) := hjets.2.2.2.1
  have hh_symm : ∀ y ∈ corotBox4 r₀, (h y).IsSymm := hjets.2.2.2.2.1
  have hp0_zero : ∀ y ∈ corotBox4 r₀,
      (∀ a b : Fin 4, pderiv4 0 (fun z => h z a b) y = 0) ∧ pderiv4 0 S_pb y = 0 :=
    hjets.2.2.2.2.2.2.2.2.1
  have hslice_x : ∀ x ∈ Metric.ball 0 r₀,
      h (embed23 x) 0 0 = 0 ∧
      h (embed23 x) 0 1 = 1 ∧
      h (embed23 x) 1 0 = 1 ∧
      h (embed23 x) 1 1 = 0 ∧
      (∀ a : Fin 2,
        h (embed23 x) 0 (fin2To4 a) = 0 ∧
        h (embed23 x) (fin2To4 a) 0 = 0 ∧
        h (embed23 x) 1 (fin2To4 a) = 0 ∧
        h (embed23 x) (fin2To4 a) 1 = 0) ∧
      (∀ a b : Fin 2,
        h (embed23 x) (fin2To4 a) (fin2To4 b) =
          bilinForm3 (S.sphereMetric3 (W_n x))
            (fderiv ℝ W_n x (basisVec2 a)) (fderiv ℝ W_n x (basisVec2 b))) ∧
      pderiv4 1 (fun z => h z 0 0) (embed23 x) = 0 ∧
      pderiv4 1 (pderiv4 1 (fun z => h z 0 0)) (embed23 x) =
        -2 * S.horizonRedshiftCoeff3 (W_n x) ∧
      (∀ a : Fin 2,
        pderiv4 1 (fun z => h z 0 (fin2To4 a)) (embed23 x) =
          S.horizonTwistForm3 (W_n x) (fderiv ℝ W_n x (basisVec2 a))) ∧
      S_pb (embed23 x) = 0 ∧
      pderiv4 1 S_pb (embed23 x) = 1 / (1 + (y_S (W_n x)) ^ 2) :=
    hjets.2.2.2.2.2.2.2.2.2.1
  have hh0_eq : h 0 = corotNullNormalMat4 := hjets.2.2.2.2.2.2.2.2.2.2.1
  have hdR_01 : pderiv4 1 (fun z => h z 0 1) 0 = 0 := hjets.2.2.2.2.2.2.2.2.2.2.2.2.1
  let U : Set Vec4 := corotBox4 r₀
  have hU_open : IsOpen U := isOpen_corotBox4 r₀
  have h0_B : (0 : Vec2) ∈ Metric.ball (0 : Vec2) r₀ := Metric.mem_ball_self hr₀
  have h0_I0 : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀ := ⟨neg_lt_zero.mpr hr₀, hr₀⟩
  have h0_U : (0 : Vec4) ∈ U := by
    rw [← embed23_zero_eq_rayEmbed1_zero.1]; exact mem_corotBox4_embed23 hr₀ h0_B
  -- Shrink `r₀` to `r₁ ∈ (0, r₀]` where `(h (rayEmbed1 R)).det ≠ 0`
  have hdet_cont : ContinuousAt (fun R : ℝ => (h (rayEmbed1 R)).det) 0 := by
    have hent : ∀ μ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => h z μ ν) (rayEmbed1 0) := by
      intro μ ν
      rw [embed23_zero_eq_rayEmbed1_zero.2]
      exact (hh_cd μ ν).contDiffAt (hU_open.mem_nhds h0_U)
    exact ((contDiffAt_matrix_det4 hent).comp 0 contDiff_rayEmbed1.contDiffAt).continuousAt
  have hdet0_ne : (h (rayEmbed1 0)).det ≠ 0 := by
    rw [embed23_zero_eq_rayEmbed1_zero.2, hh0_eq, corotNullNormalMat4_det]
    norm_num
  obtain ⟨δ_det, hδ_det_pos, hδ_det⟩ :=
    Metric.eventually_nhds_iff.mp (hdet_cont.eventually_ne hdet0_ne)
  let r₁ : ℝ := min (r₀ / 2) (δ_det / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₀) (half_pos hδ_det_pos)
  have hr₁_lt : r₁ < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  let I : Set ℝ := Set.Ioo (-r₁) r₁
  have hI_open : IsOpen I := isOpen_Ioo
  have h0_I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hr₁_pos, hr₁_pos⟩
  have hI_sub : I ⊆ Set.Ioo (-r₀) r₀ := fun R hR =>
    ⟨by linarith only [hR.1, hr₁_lt], by linarith only [hR.2, hr₁_lt]⟩
  have hray_maps1 : MapsTo rayEmbed1 I U :=
    fun _ hR => mem_corotBox4_rayEmbed1 hr₀ (hI_sub hR)
  have hdet_I : ∀ R ∈ I, (h (rayEmbed1 R)).det ≠ 0 := by
    intro R hR
    apply hδ_det
    rw [Real.dist_eq, sub_zero, abs_lt]
    have hlt : r₁ < δ_det := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_det_pos)
    exact ⟨by linarith only [hR.1, hlt], by linarith only [hR.2, hlt]⟩
  -- Smoothness and decomposition of `H_ray μ ν = ddS μ ν - ∑ ρ, ξ ρ * Γ_low ρ μ ν` on `I`
  let ξ : Fin 4 → ℝ → ℝ := fun ρ R =>
    ∑ σ : Fin 4, (h (rayEmbed1 R))⁻¹ ρ σ * pderiv4 σ S_pb (rayEmbed1 R)
  let Γ_low : Fin 4 → Fin 4 → Fin 4 → ℝ → ℝ := fun ρ μ ν R =>
    (1 / 2 : ℝ) *
      (pderiv4 μ (fun z => h z ν ρ) (rayEmbed1 R) +
       pderiv4 ν (fun z => h z μ ρ) (rayEmbed1 R) -
       pderiv4 ρ (fun z => h z μ ν) (rayEmbed1 R))
  let ddS : Fin 4 → Fin 4 → ℝ → ℝ := fun μ ν R =>
    pderiv4 μ (pderiv4 ν S_pb) (rayEmbed1 R)
  have hpS_cd : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 σ S_pb) U :=
    fun σ => contDiffOn_pderiv4_top σ hU_open hSpb_cd
  have hppS_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ (pderiv4 ν S_pb)) U :=
    fun μ ν => contDiffOn_pderiv4_top μ hU_open (hpS_cd ν)
  have hph_cd : ∀ α μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 α (fun z => h z μ ν)) U :=
    fun α μ ν => contDiffOn_pderiv4_top α hU_open (hh_cd μ ν)
  have hddS_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (ddS μ ν) I :=
    fun μ ν => (hppS_cd μ ν).comp contDiff_rayEmbed1.contDiffOn hray_maps1
  have hΓ_cd : ∀ ρ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (Γ_low ρ μ ν) I := fun ρ μ ν =>
    contDiffOn_const.mul
      ((((hph_cd μ ν ρ).comp contDiff_rayEmbed1.contDiffOn hray_maps1).add
        ((hph_cd ν μ ρ).comp contDiff_rayEmbed1.contDiffOn hray_maps1)).sub
        ((hph_cd ρ μ ν).comp contDiff_rayEmbed1.contDiffOn hray_maps1))
  have hξ_cd : ∀ ρ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (ξ ρ) I := by
    intro ρ R hR
    have hyU : rayEmbed1 R ∈ U := hray_maps1 hR
    have hhat : ∀ a b : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => h z a b) (rayEmbed1 R) :=
      fun a b => (hh_cd a b).contDiffAt (hU_open.mem_nhds hyU)
    refine (ContDiffAt.sum fun σ _ => ?_).contDiffWithinAt
    have hinv_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (h (rayEmbed1 s))⁻¹ ρ σ) R :=
      (contDiffAt_matrix_inv_entry4 hhat (hdet_I R hR) ρ σ).comp R
        contDiff_rayEmbed1.contDiffAt
    have hp_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => pderiv4 σ S_pb (rayEmbed1 s)) R :=
      ((hpS_cd σ).contDiffAt (hU_open.mem_nhds hyU)).comp R contDiff_rayEmbed1.contDiffAt
    exact hinv_at.mul hp_at
  have hH_decomp : ∀ μ ν : Fin 4, ∀ R ∈ I,
      H_ray μ ν R = ddS μ ν R - ∑ ρ : Fin 4, ξ ρ R * Γ_low ρ μ ν R := by
    intro μ ν R hR
    have hyU : rayEmbed1 R ∈ U := hray_maps1 hR
    have hinv_symm : ((h (rayEmbed1 R))⁻¹).IsSymm := by
      change ((h (rayEmbed1 R))⁻¹)ᵀ = (h (rayEmbed1 R))⁻¹
      rw [Matrix.transpose_nonsing_inv, (hh_symm _ hyU).eq]
    have hinv_entry : ∀ σ ρ : Fin 4,
        (h (rayEmbed1 R))⁻¹ σ ρ = (h (rayEmbed1 R))⁻¹ ρ σ := fun σ ρ => by
      have htr : ((h (rayEmbed1 R))⁻¹)ᵀ ρ σ = (h (rayEmbed1 R))⁻¹ ρ σ :=
        congr_fun (congr_fun hinv_symm.eq ρ) σ
      exact htr
    dsimp only [H_ray, ddS, ξ, Γ_low]
    unfold christoffel4
    congr 1
    simp only [Fin.sum_univ_four]
    rw [hinv_entry 1 0, hinv_entry 2 0, hinv_entry 3 0,
        hinv_entry 2 1, hinv_entry 3 1, hinv_entry 3 2]
    ring
  have hH_symm : ∀ μ ν : Fin 4, ∀ R ∈ I, H_ray μ ν R = H_ray ν μ R := by
    intro μ ν R hR
    have hyU : rayEmbed1 R ∈ U := hray_maps1 hR
    have hcd2_S : ContDiffAt ℝ 2 S_pb (rayEmbed1 R) :=
      (hSpb_cd.contDiffAt (hU_open.mem_nhds hyU)).of_le (by simp)
    have hsym_R : (fun z => h z μ ν) =ᶠ[nhds (rayEmbed1 R)] (fun z => h z ν μ) := by
      filter_upwards [hU_open.mem_nhds hyU] with z hz
      have := congr_fun (congr_fun (hh_symm z hz) ν) μ
      simpa [Matrix.transpose_apply] using this
    have hΓ_sym : ∀ ρ : Fin 4, Γ_low ρ μ ν R = Γ_low ρ ν μ R := by
      intro ρ; dsimp only [Γ_low]
      rw [pderiv4_eq_of_eventuallyEq hsym_R ρ]
      ring
    rw [hH_decomp μ ν R hR, hH_decomp ν μ R hR]
    dsimp only [ddS]
    rw [pderiv4_comm μ ν hcd2_S]
    simp_rw [hΓ_sym]
  -- Linear system `∑ ρ, h (rayEmbed1 R) α ρ * ξ ρ R = pderiv4 α S_pb (rayEmbed1 R)` on `I`
  have hξ_sys : ∀ α : Fin 4, ∀ R ∈ I,
      (∑ ρ : Fin 4, h (rayEmbed1 R) α ρ * ξ ρ R) = pderiv4 α S_pb (rayEmbed1 R) := by
    intro α R hR
    have hu : IsUnit (h (rayEmbed1 R)).det := isUnit_iff_ne_zero.mpr (hdet_I R hR)
    have hmul := Matrix.mul_nonsing_inv (h (rayEmbed1 R)) hu
    have hentry : ∀ σ : Fin 4,
        (∑ ρ : Fin 4, h (rayEmbed1 R) α ρ * (h (rayEmbed1 R))⁻¹ ρ σ) =
          if α = σ then 1 else 0 := fun σ => by
      have := congr_fun (congr_fun hmul α) σ
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    dsimp only [ξ]
    calc
      (∑ ρ : Fin 4, h (rayEmbed1 R) α ρ *
          (∑ σ : Fin 4, (h (rayEmbed1 R))⁻¹ ρ σ * pderiv4 σ S_pb (rayEmbed1 R)))
          = ∑ σ : Fin 4, (∑ ρ : Fin 4, h (rayEmbed1 R) α ρ * (h (rayEmbed1 R))⁻¹ ρ σ) *
              pderiv4 σ S_pb (rayEmbed1 R) := by
            simp only [Fin.sum_univ_four]; ring
      _ = pderiv4 α S_pb (rayEmbed1 R) := by
            simp_rw [hentry]
            fin_cases α <;> simp
  -- Mixed partials of `S_pb` and `h` at `0`
  have hmix_S := corotBox4_mixed_pderiv_zero hr₀ hSpb_cd
  have hmix_h : ∀ μ ν : Fin 4, _ := fun μ ν => corotBox4_mixed_pderiv_zero hr₀ (hh_cd μ ν)
  have hray_eval : ∀ {G : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) G U →
      deriv (fun R => G (rayEmbed1 R)) 0 = pderiv4 1 G 0 := by
    intro G hG
    have h1 := deriv_comp_rayEmbed1 (R := 0)
      (((hG.contDiffAt (hU_open.mem_nhds (mem_corotBox4_rayEmbed1 hr₀ h0_I0))).of_le
        (by simp)).differentiableAt one_ne_zero)
    rwa [embed23_zero_eq_rayEmbed1_zero.2] at h1
  -- `S_pb` jets at `0`
  have hdS_0_all : ∀ R ∈ I, pderiv4 0 S_pb (rayEmbed1 R) = 0 :=
    fun R hR => (hp0_zero _ (hray_maps1 hR)).2
  have hdS_1_0 : pderiv4 1 S_pb 0 = s1 := by
    rw [← embed23_zero_eq_rayEmbed1_zero.1]
    exact (hslice_x 0 h0_B).2.2.2.2.2.2.2.2.2.2
  have hSpb_emb_ev0 : (fun x => S_pb (embed23 x)) =ᶠ[nhds (0 : Vec2)] fun _ => (0 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
    exact (hslice_x x hx).2.2.2.2.2.2.2.2.2.1
  have hdS_a_0 : ∀ a : Fin 2, pderiv4 (fin2To4 a) S_pb 0 = 0 := by
    intro a
    rw [hmix_S.1 a]
    unfold pderiv2; rw [hSpb_emb_ev0.fderiv_eq]; simp
  have hddS_ab_0 : ∀ a b : Fin 2, pderiv4 (fin2To4 a) (pderiv4 (fin2To4 b) S_pb) 0 = 0 := by
    intro a b
    rw [hmix_S.2.1 a b]
    have hev2 : pderiv2 b (fun x => S_pb (embed23 x)) =ᶠ[nhds (0 : Vec2)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
      have hev_x : (fun z => S_pb (embed23 z)) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
        exact (hslice_x z hz).2.2.2.2.2.2.2.2.2.1
      unfold pderiv2; rw [hev_x.fderiv_eq]; simp
    change (fderiv ℝ (pderiv2 b (fun x => S_pb (embed23 x))) 0) (basisVec2 a) = 0
    rw [hev2.fderiv_eq]; simp
  have hdS1_emb_ev : (fun x => pderiv4 1 S_pb (embed23 x)) =ᶠ[nhds (0 : Vec2)] S1_fn := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
    exact (hslice_x x hx).2.2.2.2.2.2.2.2.2.2
  have hdr_dS_0 : deriv (fun R => pderiv4 (fin2To4 0) S_pb (rayEmbed1 R)) 0 = s1_0 := by
    rw [hmix_S.2.2.1 0]; unfold pderiv2; rw [hdS1_emb_ev.fderiv_eq]; rfl
  have hdr_dS_1 : deriv (fun R => pderiv4 (fin2To4 1) S_pb (rayEmbed1 R)) 0 = s1_1 := by
    rw [hmix_S.2.2.1 1]; unfold pderiv2; rw [hdS1_emb_ev.fderiv_eq]; rfl
  have hdr_ddS_ab : ∀ a b : Fin 2,
      deriv (fun R => pderiv4 (fin2To4 a) (pderiv4 (fin2To4 b) S_pb) (rayEmbed1 R)) 0 =
        pderiv2 a (pderiv2 b S1_fn) 0 := by
    intro a b
    rw [hmix_S.2.2.2.1 a b]
    have hev2 : pderiv2 b (fun x => pderiv4 1 S_pb (embed23 x)) =ᶠ[nhds (0 : Vec2)]
        pderiv2 b S1_fn := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
      have hev_x : (fun z => pderiv4 1 S_pb (embed23 z)) =ᶠ[nhds x] S1_fn := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
        exact (hslice_x z hz).2.2.2.2.2.2.2.2.2.2
      unfold pderiv2; rw [hev_x.fderiv_eq]
    change (fderiv ℝ (pderiv2 b (fun x => pderiv4 1 S_pb (embed23 x))) 0) (basisVec2 a) =
      (fderiv ℝ (pderiv2 b S1_fn) 0) (basisVec2 a)
    rw [hev2.fderiv_eq]
  -- `h` jets at `0`
  have hdh_0_all : ∀ μ ν : Fin 4, ∀ R ∈ I, pderiv4 0 (fun z => h z μ ν) (rayEmbed1 R) = 0 :=
    fun μ ν R hR => (hp0_zero _ (hray_maps1 hR)).1 μ ν
  have hsym_ev0 : ∀ μ ν : Fin 4, (fun z => h z μ ν) =ᶠ[nhds 0] (fun z => h z ν μ) := by
    intro μ ν
    filter_upwards [hU_open.mem_nhds h0_U] with z hz
    have := congr_fun (congr_fun (hh_symm z hz) ν) μ
    simpa [Matrix.transpose_apply] using this
  have hdh1_00 : pderiv4 1 (fun z => h z 0 0) 0 = 0 := by
    rw [← embed23_zero_eq_rayEmbed1_zero.1]
    exact (hslice_x 0 h0_B).2.2.2.2.2.2.1
  have hddh1_00 : deriv (fun R => pderiv4 1 (fun z => h z 0 0) (rayEmbed1 R)) 0 = -2 * A0 := by
    rw [hray_eval (hph_cd 1 0 0), ← embed23_zero_eq_rayEmbed1_zero.1]
    exact (hslice_x 0 h0_B).2.2.2.2.2.2.2.1
  have hdh1_10 : pderiv4 1 (fun z => h z 1 0) 0 = 0 := by
    rw [pderiv4_eq_of_eventuallyEq (hsym_ev0 1 0) 1, hdR_01]
  have hdh1_0a : ∀ a : Fin 2, pderiv4 1 (fun z => h z 0 (fin2To4 a)) 0 = om_fn a 0 := by
    intro a
    rw [← embed23_zero_eq_rayEmbed1_zero.1]
    exact (hslice_x 0 h0_B).2.2.2.2.2.2.2.2.1 a
  have hdh1_a0 : ∀ a : Fin 2, pderiv4 1 (fun z => h z (fin2To4 a) 0) 0 = om_fn a 0 := by
    intro a
    rw [pderiv4_eq_of_eventuallyEq (hsym_ev0 (fin2To4 a) 0) 1]
    exact hdh1_0a a
  have hdha_00 : ∀ a : Fin 2, pderiv4 (fin2To4 a) (fun z => h z 0 0) 0 = 0 := by
    intro a
    rw [(hmix_h 0 0).1 a]
    have hev : (fun x => h (embed23 x) 0 0) =ᶠ[nhds (0 : Vec2)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
      exact (hslice_x x hx).1
    unfold pderiv2; rw [hev.fderiv_eq]; simp
  have hdr_dha_00 : ∀ a : Fin 2,
      deriv (fun R => pderiv4 (fin2To4 a) (fun z => h z 0 0) (rayEmbed1 R)) 0 = 0 := by
    intro a
    rw [(hmix_h 0 0).2.2.1 a]
    have hev : (fun x => pderiv4 1 (fun z => h z 0 0) (embed23 x)) =ᶠ[nhds (0 : Vec2)]
        fun _ => (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
      exact (hslice_x x hx).2.2.2.2.2.2.1
    unfold pderiv2; rw [hev.fderiv_eq]; simp
  have hddr_dha_00 : ∀ a : Fin 2,
      deriv (deriv (fun R => pderiv4 (fin2To4 a) (fun z => h z 0 0) (rayEmbed1 R))) 0 =
        -2 * pderiv2 a A_fn 0 := by
    intro a
    rw [(hmix_h 0 0).2.2.2.2 a]
    have hev : (fun x => pderiv4 1 (pderiv4 1 (fun z => h z 0 0)) (embed23 x)) =ᶠ[nhds (0 : Vec2)]
        fun x => -2 * A_fn x := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
      exact (hslice_x x hx).2.2.2.2.2.2.2.1
    have hL_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => pderiv4 1 (pderiv4 1 (fun z => h z 0 0)) (embed23 x))
        (Metric.ball (0 : Vec2) r₀) :=
      (contDiffOn_pderiv4_top 1 hU_open (hph_cd 1 0 0)).comp
        contDiff_embed23.contDiffOn fun _ hx => mem_corotBox4_embed23 hr₀ hx
    have hL_diff : DifferentiableAt ℝ
        (fun x => pderiv4 1 (pderiv4 1 (fun z => h z 0 0)) (embed23 x)) 0 :=
      (((hL_cd.contDiffAt (Metric.isOpen_ball.mem_nhds h0_B)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hA_ev : (fun x => (-1 / 2 : ℝ) *
        pderiv4 1 (pderiv4 1 (fun z => h z 0 0)) (embed23 x)) =ᶠ[nhds (0 : Vec2)] A_fn := by
      filter_upwards [hev] with x hx
      linarith
    have hA_diff : DifferentiableAt ℝ A_fn 0 :=
      (hL_diff.const_mul (-1 / 2 : ℝ)).congr_of_eventuallyEq hA_ev.symm
    change (fderiv ℝ (fun x => pderiv4 1 (pderiv4 1 (fun z => h z 0 0)) (embed23 x)) 0)
        (basisVec2 a) = -2 * pderiv2 a A_fn 0
    rw [hev.fderiv_eq, (hA_diff.hasFDerivAt.const_mul (-2 : ℝ)).fderiv]
    simp [pderiv2]
  have hdha_01 : ∀ a : Fin 2, pderiv4 (fin2To4 a) (fun z => h z 0 1) 0 = 0 := by
    intro a
    rw [(hmix_h 0 1).1 a]
    have hev : (fun x => h (embed23 x) 0 1) =ᶠ[nhds (0 : Vec2)] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
      exact (hslice_x x hx).2.1
    unfold pderiv2; rw [hev.fderiv_eq]; simp
  have hdha_10 : ∀ a : Fin 2, pderiv4 (fin2To4 a) (fun z => h z 1 0) 0 = 0 := by
    intro a
    rw [pderiv4_eq_of_eventuallyEq (hsym_ev0 1 0) (fin2To4 a), hdha_01 a]
  have hdhab_0 : ∀ a b : Fin 2, pderiv4 (fin2To4 b) (fun z => h z 0 (fin2To4 a)) 0 = 0 := by
    intro a b
    rw [(hmix_h 0 (fin2To4 a)).1 b]
    have hev : (fun x => h (embed23 x) 0 (fin2To4 a)) =ᶠ[nhds (0 : Vec2)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
      exact ((hslice_x x hx).2.2.2.2.1 a).1
    unfold pderiv2; rw [hev.fderiv_eq]; simp
  have hdhba_0 : ∀ a b : Fin 2, pderiv4 (fin2To4 b) (fun z => h z (fin2To4 a) 0) 0 = 0 := by
    intro a b
    rw [pderiv4_eq_of_eventuallyEq (hsym_ev0 (fin2To4 a) 0) (fin2To4 b), hdhab_0 a b]
  have hdr_dhab_0 : ∀ a b : Fin 2,
      deriv (fun R => pderiv4 (fin2To4 b) (fun z => h z 0 (fin2To4 a)) (rayEmbed1 R)) 0 =
        pderiv2 b (om_fn a) 0 := by
    intro a b
    rw [(hmix_h 0 (fin2To4 a)).2.2.1 b]
    have hev : (fun x => pderiv4 1 (fun z => h z 0 (fin2To4 a)) (embed23 x)) =ᶠ[nhds (0 : Vec2)]
        om_fn a := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
      exact (hslice_x x hx).2.2.2.2.2.2.2.2.1 a
    unfold pderiv2; rw [hev.fderiv_eq]
  have hdr_dhba_0 : ∀ a b : Fin 2,
      deriv (fun R => pderiv4 (fin2To4 b) (fun z => h z (fin2To4 a) 0) (rayEmbed1 R)) 0 =
        pderiv2 b (om_fn a) 0 := by
    intro a b
    have hev : (fun R => pderiv4 (fin2To4 b) (fun z => h z (fin2To4 a) 0) (rayEmbed1 R)) =ᶠ[nhds 0]
        (fun R => pderiv4 (fin2To4 b) (fun z => h z 0 (fin2To4 a)) (rayEmbed1 R)) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_I] with R hR
      have hyU := hray_maps1 hR
      have hsym_R : (fun z => h z (fin2To4 a) 0) =ᶠ[nhds (rayEmbed1 R)]
          (fun z => h z 0 (fin2To4 a)) := by
        filter_upwards [hU_open.mem_nhds hyU] with z hz
        have := congr_fun (congr_fun (hh_symm z hz) 0) (fin2To4 a)
        simpa [Matrix.transpose_apply] using this
      exact pderiv4_eq_of_eventuallyEq hsym_R (fin2To4 b)
    rw [hev.deriv_eq, hdr_dhab_0 a b]
  have hdhabc_0 : ∀ a b c : Fin 2,
      pderiv4 (fin2To4 c) (fun z => h z (fin2To4 a) (fin2To4 b)) 0 = 0 := by
    intro a b c
    rw [(hmix_h (fin2To4 a) (fin2To4 b)).1 c]
    have hev : (fun x => h (embed23 x) (fin2To4 a) (fin2To4 b)) =ᶠ[nhds (0 : Vec2)]
        fun x => bilinForm3 (S.sphereMetric3 (W_n x))
          (fderiv ℝ W_n x (basisVec2 a)) (fderiv ℝ W_n x (basisVec2 b)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B] with x hx
      exact (hslice_x x hx).2.2.2.2.2.1 a b
    unfold pderiv2 at hdmetric0 ⊢
    rw [hev.fderiv_eq]
    exact hdmetric0 a b c
  -- Solve `ξ` jets at `R = 0` from `hξ_sys`!
  have hh_ray_cd : ∀ α ρ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun R => h (rayEmbed1 R) α ρ) I :=
    fun α ρ => (hh_cd α ρ).comp contDiff_rayEmbed1.contDiffOn hray_maps1
  have hξ0_0 : ξ 0 0 = s1 := by
    have hs := hξ_sys 1 0 h0_I
    rw [embed23_zero_eq_rayEmbed1_zero.2, hh0_eq, hdS_1_0] at hs
    simp [Fin.sum_univ_four, corotNullNormalMat4] at hs
    linarith only [hs]
  have hξ1_0 : ξ 1 0 = 0 := by
    have hs := hξ_sys 0 0 h0_I
    rw [hdS_0_all 0 h0_I, embed23_zero_eq_rayEmbed1_zero.2, hh0_eq] at hs
    simp [Fin.sum_univ_four, corotNullNormalMat4] at hs
    linarith only [hs]
  have hξ2_0 : ξ 2 0 = 0 := by
    have hs := hξ_sys 2 0 h0_I
    have hd2 : pderiv4 2 S_pb (rayEmbed1 0) = 0 := by
      rw [embed23_zero_eq_rayEmbed1_zero.2]; simpa [fin2To4] using hdS_a_0 0
    rw [hd2, embed23_zero_eq_rayEmbed1_zero.2, hh0_eq] at hs
    simp [Fin.sum_univ_four, corotNullNormalMat4] at hs
    linarith only [hs]
  have hξ3_0 : ξ 3 0 = 0 := by
    have hs := hξ_sys 3 0 h0_I
    have hd3 : pderiv4 3 S_pb (rayEmbed1 0) = 0 := by
      rw [embed23_zero_eq_rayEmbed1_zero.2]; simpa [fin2To4] using hdS_a_0 1
    rw [hd3, embed23_zero_eq_rayEmbed1_zero.2, hh0_eq] at hs
    simp [Fin.sum_univ_four, corotNullNormalMat4] at hs
    linarith only [hs]
  have hdξ1_0 : deriv (ξ 1) 0 = 0 := by
    have hev : (fun R => ∑ ρ : Fin 4, h (rayEmbed1 R) 0 ρ * ξ ρ R) =ᶠ[nhds 0]
        fun _ => (0 : ℝ) := by
      filter_upwards [hI_open.mem_nhds h0_I] with R hR
      rw [hξ_sys 0 R hR, hdS_0_all R hR]
    have hd := hev.deriv_eq
    rw [deriv_const, deriv_fin_sum_on_Ioo Finset.univ hI_open
      (fun ρ _ => (hh_ray_cd 0 ρ).mul (hξ_cd ρ)) 0 h0_I] at hd
    simp_rw [deriv_mul_on_Ioo hI_open (hh_ray_cd 0 _) (hξ_cd _) 0 h0_I,
      hray_eval (hh_cd 0 _)] at hd
    rw [embed23_zero_eq_rayEmbed1_zero.2, hh0_eq] at hd
    simp [Fin.sum_univ_four, corotNullNormalMat4, hdh1_00, hdR_01, hξ0_0, hξ1_0, hξ2_0, hξ3_0] at hd
    linarith only [hd]
  have hdξ2_0 : deriv (ξ 2) 0 = s1_0 - om0 * s1 := by
    have hev : (fun R => ∑ ρ : Fin 4, h (rayEmbed1 R) 2 ρ * ξ ρ R) =ᶠ[nhds 0]
        fun R => pderiv4 (fin2To4 0) S_pb (rayEmbed1 R) := by
      filter_upwards [hI_open.mem_nhds h0_I] with R hR
      simpa [fin2To4] using hξ_sys 2 R hR
    have hd := hev.deriv_eq
    rw [hdr_dS_0, deriv_fin_sum_on_Ioo Finset.univ hI_open
      (fun ρ _ => (hh_ray_cd 2 ρ).mul (hξ_cd ρ)) 0 h0_I] at hd
    simp_rw [deriv_mul_on_Ioo hI_open (hh_ray_cd 2 _) (hξ_cd _) 0 h0_I,
      hray_eval (hh_cd 2 _)] at hd
    have h20 : pderiv4 1 (fun z => h z 2 0) 0 = om0 := by
      simpa [fin2To4] using hdh1_a0 0
    rw [embed23_zero_eq_rayEmbed1_zero.2, hh0_eq] at hd
    simp [Fin.sum_univ_four, corotNullNormalMat4, h20, hξ0_0, hξ1_0, hξ2_0, hξ3_0] at hd
    linarith only [hd]
  have hdξ3_0 : deriv (ξ 3) 0 = s1_1 - om1 * s1 := by
    have hev : (fun R => ∑ ρ : Fin 4, h (rayEmbed1 R) 3 ρ * ξ ρ R) =ᶠ[nhds 0]
        fun R => pderiv4 (fin2To4 1) S_pb (rayEmbed1 R) := by
      filter_upwards [hI_open.mem_nhds h0_I] with R hR
      simpa [fin2To4] using hξ_sys 3 R hR
    have hd := hev.deriv_eq
    rw [hdr_dS_1, deriv_fin_sum_on_Ioo Finset.univ hI_open
      (fun ρ _ => (hh_ray_cd 3 ρ).mul (hξ_cd ρ)) 0 h0_I] at hd
    simp_rw [deriv_mul_on_Ioo hI_open (hh_ray_cd 3 _) (hξ_cd _) 0 h0_I,
      hray_eval (hh_cd 3 _)] at hd
    have h30 : pderiv4 1 (fun z => h z 3 0) 0 = om1 := by
      simpa [fin2To4] using hdh1_a0 1
    rw [embed23_zero_eq_rayEmbed1_zero.2, hh0_eq] at hd
    simp [Fin.sum_univ_four, corotNullNormalMat4, h30, hξ0_0, hξ1_0, hξ2_0, hξ3_0] at hd
    linarith only [hd]
  have hddξ1_0 : deriv (deriv (ξ 1)) 0 =
      2 * (A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) := by
    have hev1 : deriv (fun R => ∑ ρ : Fin 4, h (rayEmbed1 R) 0 ρ * ξ ρ R) =ᶠ[nhds 0]
        fun _ => (0 : ℝ) := by
      filter_upwards [hI_open.mem_nhds h0_I] with R hR
      have hev_R : (fun s => ∑ ρ : Fin 4, h (rayEmbed1 s) 0 ρ * ξ ρ s) =ᶠ[nhds R]
          fun _ => (0 : ℝ) := by
        filter_upwards [hI_open.mem_nhds hR] with s hs
        rw [hξ_sys 0 s hs, hdS_0_all s hs]
      rw [hev_R.deriv_eq, deriv_const]
    have hev2 : deriv (fun R => ∑ ρ : Fin 4, h (rayEmbed1 R) 0 ρ * ξ ρ R) =ᶠ[nhds 0]
        fun R => ∑ ρ : Fin 4, deriv (fun s => h (rayEmbed1 s) 0 ρ * ξ ρ s) R := by
      filter_upwards [hI_open.mem_nhds h0_I] with R hR
      exact deriv_fin_sum_on_Ioo Finset.univ hI_open
        (fun ρ _ => (hh_ray_cd 0 ρ).mul (hξ_cd ρ)) R hR
    have hdd := (hev2.symm.trans hev1).deriv_eq
    rw [deriv_const, deriv_fin_sum_on_Ioo Finset.univ hI_open
      (fun ρ _ => contDiffOn_deriv_of_isOpen hI_open ((hh_ray_cd 0 ρ).mul (hξ_cd ρ))) 0 h0_I] at hdd
    simp_rw [deriv2_mul_on_Ioo hI_open (hh_ray_cd 0 _) (hξ_cd _) 0 h0_I] at hdd
    have hdd_h00 : deriv (deriv (fun s => h (rayEmbed1 s) 0 0)) 0 = -2 * A0 := by
      have hevh : deriv (fun s => h (rayEmbed1 s) 0 0) =ᶠ[nhds 0]
          fun s => pderiv4 1 (fun z => h z 0 0) (rayEmbed1 s) := by
        filter_upwards [hI_open.mem_nhds h0_I] with s hs
        exact deriv_comp_rayEmbed1
          ((((hh_cd 0 0).contDiffAt (hU_open.mem_nhds (hray_maps1 hs))).of_le
            (by simp)).differentiableAt one_ne_zero)
      rw [hevh.deriv_eq, hddh1_00]
    simp_rw [hray_eval (hh_cd 0 _)] at hdd
    have h02 : pderiv4 1 (fun z => h z 0 2) 0 = om0 := by simpa [fin2To4] using hdh1_0a 0
    have h03 : pderiv4 1 (fun z => h z 0 3) 0 = om1 := by simpa [fin2To4] using hdh1_0a 1
    rw [embed23_zero_eq_rayEmbed1_zero.2, hh0_eq] at hdd
    simp [Fin.sum_univ_four, corotNullNormalMat4, hdd_h00, hdh1_00, hdR_01, h02, h03,
      hξ0_0, hξ1_0, hξ2_0, hξ3_0, hdξ1_0, hdξ2_0, hdξ3_0] at hdd
    linarith only [hdd]
  -- Helper to differentiate `H_ray μ ν` on `I` at `0`
  have hddS_0_ev : ∀ ν : Fin 4, ∀ R ∈ I, ddS 0 ν R = 0 := by
    intro ν R hR
    have hyU := hray_maps1 hR
    dsimp only [ddS]
    rw [pderiv4_comm 0 ν ((hSpb_cd.contDiffAt (hU_open.mem_nhds hyU)).of_le (by simp))]
    have hev : pderiv4 0 S_pb =ᶠ[nhds (rayEmbed1 R)] fun _ => (0 : ℝ) := by
      filter_upwards [hU_open.mem_nhds hyU] with z hz
      exact (hp0_zero z hz).2
    rw [pderiv4_eq_of_eventuallyEq hev ν, pderiv4_const]
  -- 1. `H_ray 0 0` up to `R^3`
  have hΓ_0_00 : ∀ R ∈ I, Γ_low 0 0 0 R = 0 := by
    intro R hR; dsimp only [Γ_low]; rw [hdh_0_all 0 0 R hR]; ring
  have hΓ_1_00 : ∀ R ∈ I, Γ_low 1 0 0 R = -(1 / 2 : ℝ) * pderiv4 1 (fun z => h z 0 0) (rayEmbed1 R) := by
    intro R hR; dsimp only [Γ_low]; rw [hdh_0_all 0 1 R hR]; ring
  have hΓ_a_00 : ∀ (a : Fin 2), ∀ R ∈ I,
      Γ_low (fin2To4 a) 0 0 R = -(1 / 2 : ℝ) * pderiv4 (fin2To4 a) (fun z => h z 0 0) (rayEmbed1 R) := by
    intro a R hR; dsimp only [Γ_low]; rw [hdh_0_all 0 (fin2To4 a) R hR]; ring
  have hH00_ev : H_ray 0 0 =ᶠ[nhds 0]
      fun R => -(ξ 1 R * Γ_low 1 0 0 R + ξ 2 R * Γ_low 2 0 0 R + ξ 3 R * Γ_low 3 0 0 R) := by
    filter_upwards [hI_open.mem_nhds h0_I] with R hR
    rw [hH_decomp 0 0 R hR, hddS_0_ev 0 R hR]
    simp only [Fin.sum_univ_four, hΓ_0_00 R hR, mul_zero]
    ring
  have hΓ1_00_0 : Γ_low 1 0 0 0 = 0 := by
    rw [hΓ_1_00 0 h0_I, embed23_zero_eq_rayEmbed1_zero.2, hdh1_00, mul_zero]
  have hdΓ1_00_0 : deriv (Γ_low 1 0 0) 0 = A0 := by
    have hev : Γ_low 1 0 0 =ᶠ[nhds 0]
        fun R => -(1 / 2 : ℝ) * pderiv4 1 (fun z => h z 0 0) (rayEmbed1 R) :=
      Filter.eventually_of_mem (hI_open.mem_nhds h0_I) (hΓ_1_00)
    rw [hev.deriv_eq, deriv_const_mul_field, hddh1_00]; ring
  have hΓ2_00_0 : Γ_low 2 0 0 0 = 0 := by
    have h1 := hΓ_a_00 0 0 h0_I
    rw [embed23_zero_eq_rayEmbed1_zero.2, hdha_00 0, mul_zero] at h1
    simpa [fin2To4] using h1
  have hdΓ2_00_0 : deriv (Γ_low 2 0 0) 0 = 0 := by
    have hev : Γ_low 2 0 0 =ᶠ[nhds 0]
        fun R => -(1 / 2 : ℝ) * pderiv4 (fin2To4 0) (fun z => h z 0 0) (rayEmbed1 R) :=
      Filter.eventually_of_mem (hI_open.mem_nhds h0_I) (by simpa [fin2To4] using hΓ_a_00 0)
    rw [hev.deriv_eq, deriv_const_mul_field, hdr_dha_00 0, mul_zero]
  have hddΓ2_00_0 : deriv (deriv (Γ_low 2 0 0)) 0 = A_0 := by
    have hev : deriv (Γ_low 2 0 0) =ᶠ[nhds 0]
        fun R => -(1 / 2 : ℝ) * deriv (fun s => pderiv4 (fin2To4 0) (fun z => h z 0 0) (rayEmbed1 s)) R := by
      filter_upwards [hI_open.mem_nhds h0_I] with R hR
      have hevR : Γ_low 2 0 0 =ᶠ[nhds R]
          fun s => -(1 / 2 : ℝ) * pderiv4 (fin2To4 0) (fun z => h z 0 0) (rayEmbed1 s) :=
        Filter.eventually_of_mem (hI_open.mem_nhds hR) (by simpa [fin2To4] using hΓ_a_00 0)
      rw [hevR.deriv_eq, deriv_const_mul_field]
    rw [hev.deriv_eq, deriv_const_mul_field, hddr_dha_00 0]
    dsimp only [A_0]; ring
  have hΓ3_00_0 : Γ_low 3 0 0 0 = 0 := by
    have h1 := hΓ_a_00 1 0 h0_I
    rw [embed23_zero_eq_rayEmbed1_zero.2, hdha_00 1, mul_zero] at h1
    simpa [fin2To4] using h1
  have hdΓ3_00_0 : deriv (Γ_low 3 0 0) 0 = 0 := by
    have hev : Γ_low 3 0 0 =ᶠ[nhds 0]
        fun R => -(1 / 2 : ℝ) * pderiv4 (fin2To4 1) (fun z => h z 0 0) (rayEmbed1 R) :=
      Filter.eventually_of_mem (hI_open.mem_nhds h0_I) (by simpa [fin2To4] using hΓ_a_00 1)
    rw [hev.deriv_eq, deriv_const_mul_field, hdr_dha_00 1, mul_zero]
  have hddΓ3_00_0 : deriv (deriv (Γ_low 3 0 0)) 0 = A_1 := by
    have hev : deriv (Γ_low 3 0 0) =ᶠ[nhds 0]
        fun R => -(1 / 2 : ℝ) * deriv (fun s => pderiv4 (fin2To4 1) (fun z => h z 0 0) (rayEmbed1 s)) R := by
      filter_upwards [hI_open.mem_nhds h0_I] with R hR
      have hevR : Γ_low 3 0 0 =ᶠ[nhds R]
          fun s => -(1 / 2 : ℝ) * pderiv4 (fin2To4 1) (fun z => h z 0 0) (rayEmbed1 s) :=
        Filter.eventually_of_mem (hI_open.mem_nhds hR) (by simpa [fin2To4] using hΓ_a_00 1)
      rw [hevR.deriv_eq, deriv_const_mul_field]
    rw [hev.deriv_eq, deriv_const_mul_field, hddr_dha_00 1]
    dsimp only [A_1]; ring
  obtain ⟨hp1_0, hdp1_0, hddp1_0, hdddp1_0⟩ :=
    deriv3_mul_at_zero_of_vanish hr₁_pos (hξ_cd 1) (hΓ_cd 1 0 0) hξ1_0 hΓ1_00_0 (Or.inl hdξ1_0)
  obtain ⟨hp2_0, hdp2_0, hddp2_0, hdddp2_0⟩ :=
    deriv3_mul_at_zero_of_vanish hr₁_pos (hξ_cd 2) (hΓ_cd 2 0 0) hξ2_0 hΓ2_00_0 (Or.inr hdΓ2_00_0)
  obtain ⟨hp3_0, hdp3_0, hddp3_0, hdddp3_0⟩ :=
    deriv3_mul_at_zero_of_vanish hr₁_pos (hξ_cd 3) (hΓ_cd 3 0 0) hξ3_0 hΓ3_00_0 (Or.inr hdΓ3_00_0)
  let P123 : ℝ → ℝ := fun R => ξ 1 R * Γ_low 1 0 0 R + ξ 2 R * Γ_low 2 0 0 R + ξ 3 R * Γ_low 3 0 0 R
  have hP123_cd : ContDiffOn ℝ (⊤ : ℕ∞) P123 I :=
    (((hξ_cd 1).mul (hΓ_cd 1 0 0)).add ((hξ_cd 2).mul (hΓ_cd 2 0 0))).add ((hξ_cd 3).mul (hΓ_cd 3 0 0))
  have hH00_0 : H_ray 0 0 0 = 0 := by
    rw [hH00_ev.self_of_nhds]
    dsimp only
    rw [hp1_0, hp2_0, hp3_0]; ring
  have hdP123_ev : ∀ R ∈ I,
      deriv P123 R =
        deriv (fun s => ξ 1 s * Γ_low 1 0 0 s) R +
        deriv (fun s => ξ 2 s * Γ_low 2 0 0 s) R +
        deriv (fun s => ξ 3 s * Γ_low 3 0 0 s) R := fun R hR => by
    have h1 := hasDerivAt_deriv_on_open hI_open ((hξ_cd 1).mul (hΓ_cd 1 0 0)) hR
    have h2 := hasDerivAt_deriv_on_open hI_open ((hξ_cd 2).mul (hΓ_cd 2 0 0)) hR
    have h3 := hasDerivAt_deriv_on_open hI_open ((hξ_cd 3).mul (hΓ_cd 3 0 0)) hR
    exact ((h1.fun_add h2).fun_add h3).deriv
  have hddP123_ev : ∀ R ∈ I,
      deriv (deriv P123) R =
        deriv (deriv (fun s => ξ 1 s * Γ_low 1 0 0 s)) R +
        deriv (deriv (fun s => ξ 2 s * Γ_low 2 0 0 s)) R +
        deriv (deriv (fun s => ξ 3 s * Γ_low 3 0 0 s)) R := fun R hR => by
    have hev : deriv P123 =ᶠ[nhds R] _ := Filter.eventually_of_mem (hI_open.mem_nhds hR) hdP123_ev
    rw [hev.deriv_eq]
    have h1 := hasDerivAt_deriv_on_open hI_open
      (contDiffOn_deriv_of_isOpen hI_open ((hξ_cd 1).mul (hΓ_cd 1 0 0))) hR
    have h2 := hasDerivAt_deriv_on_open hI_open
      (contDiffOn_deriv_of_isOpen hI_open ((hξ_cd 2).mul (hΓ_cd 2 0 0))) hR
    have h3 := hasDerivAt_deriv_on_open hI_open
      (contDiffOn_deriv_of_isOpen hI_open ((hξ_cd 3).mul (hΓ_cd 3 0 0))) hR
    exact ((h1.fun_add h2).fun_add h3).deriv
  have hdddP123_0 :
      deriv (deriv (deriv P123)) 0 =
        deriv (deriv (deriv (fun s => ξ 1 s * Γ_low 1 0 0 s))) 0 +
        deriv (deriv (deriv (fun s => ξ 2 s * Γ_low 2 0 0 s))) 0 +
        deriv (deriv (deriv (fun s => ξ 3 s * Γ_low 3 0 0 s))) 0 := by
    have hev : deriv (deriv P123) =ᶠ[nhds 0] _ :=
      Filter.eventually_of_mem (hI_open.mem_nhds h0_I) hddP123_ev
    rw [hev.deriv_eq]
    have h1 := hasDerivAt_deriv_on_open hI_open
      (contDiffOn_deriv_of_isOpen hI_open
        (contDiffOn_deriv_of_isOpen hI_open ((hξ_cd 1).mul (hΓ_cd 1 0 0)))) h0_I
    have h2 := hasDerivAt_deriv_on_open hI_open
      (contDiffOn_deriv_of_isOpen hI_open
        (contDiffOn_deriv_of_isOpen hI_open ((hξ_cd 2).mul (hΓ_cd 2 0 0)))) h0_I
    have h3 := hasDerivAt_deriv_on_open hI_open
      (contDiffOn_deriv_of_isOpen hI_open
        (contDiffOn_deriv_of_isOpen hI_open ((hξ_cd 3).mul (hΓ_cd 3 0 0)))) h0_I
    exact ((h1.fun_add h2).fun_add h3).deriv
  have hH00_ev' : H_ray 0 0 =ᶠ[nhds 0] fun R => (-1 : ℝ) * P123 R := by
    filter_upwards [hH00_ev] with R hR
    rw [hR]; dsimp only [P123]; ring
  have hdH00_0 : deriv (H_ray 0 0) 0 = 0 := by
    rw [hH00_ev'.deriv_eq, deriv_const_mul_field, hdP123_ev 0 h0_I, hdp1_0, hdp2_0, hdp3_0]; ring
  have hddH00_0 : deriv (deriv (H_ray 0 0)) 0 = 0 := by
    have hev1 : deriv (H_ray 0 0) =ᶠ[nhds 0] fun R => (-1 : ℝ) * deriv P123 R := by
      filter_upwards [hH00_ev'.eventuallyEq_nhds] with R hR
      rw [hR.deriv_eq, deriv_const_mul_field]
    rw [hev1.deriv_eq, deriv_const_mul_field, hddP123_ev 0 h0_I, hddp1_0, hddp2_0, hddp3_0]; ring
  have hdddH00_0 : (1 / 6 : ℝ) * deriv (deriv (deriv (H_ray 0 0))) 0 =
      -(A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) * A0 -
        (1 / 2 : ℝ) * (s1_0 - om0 * s1) * A_0 - (1 / 2 : ℝ) * (s1_1 - om1 * s1) * A_1 := by
    have hev2 : deriv (deriv (H_ray 0 0)) =ᶠ[nhds 0] fun R => (-1 : ℝ) * deriv (deriv P123) R := by
      filter_upwards [hH00_ev'.eventuallyEq_nhds] with R hR
      have hevR : deriv (H_ray 0 0) =ᶠ[nhds R] fun s => (-1 : ℝ) * deriv P123 s := by
        filter_upwards [hR.eventuallyEq_nhds] with s hs
        rw [hs.deriv_eq, deriv_const_mul_field]
      rw [hevR.deriv_eq, deriv_const_mul_field]
    rw [hev2.deriv_eq, deriv_const_mul_field, hdddP123_0, hdddp1_0, hdddp2_0, hdddp3_0,
        hdξ1_0, hddξ1_0, hdΓ1_00_0, hdξ2_0, hdΓ2_00_0, hddΓ2_00_0,
        hdξ3_0, hdΓ3_00_0, hddΓ3_00_0]
    ring
  -- 2. `H_ray 0 1` up to `R^1`
  have hΓ_0_01_0 : Γ_low 0 0 1 0 = 0 := by
    dsimp only [Γ_low]
    rw [hdh_0_all 1 0 0 h0_I, hdh_0_all 0 1 0 h0_I, embed23_zero_eq_rayEmbed1_zero.2, hdh1_00]
    ring
  have hdΓ_0_01_0 : deriv (Γ_low 0 0 1) 0 = -A0 := by
    have hev : Γ_low 0 0 1 =ᶠ[nhds 0]
        fun R => (1 / 2 : ℝ) * pderiv4 1 (fun z => h z 0 0) (rayEmbed1 R) := by
      filter_upwards [hI_open.mem_nhds h0_I] with R hR
      dsimp only [Γ_low]; rw [hdh_0_all 1 0 R hR, hdh_0_all 0 1 R hR]; ring
    rw [hev.deriv_eq, deriv_const_mul_field, hddh1_00]; ring
  have hΓ_1_01 : ∀ R ∈ I, Γ_low 1 0 1 R = 0 := by
    intro R hR; dsimp only [Γ_low]; rw [hdh_0_all 1 1 R hR]; ring
  have hΓ_a_01_0 : ∀ a : Fin 2, Γ_low (fin2To4 a) 0 1 0 = (1 / 2 : ℝ) * om_fn a 0 := by
    intro a
    dsimp only [Γ_low]
    rw [hdh_0_all 1 (fin2To4 a) 0 h0_I, embed23_zero_eq_rayEmbed1_zero.2,
        hdh1_0a a, hdha_01 a]
    ring
  have hH01_0 : H_ray 0 1 0 = 0 := by
    rw [hH_decomp 0 1 0 h0_I, hddS_0_ev 1 0 h0_I]
    simp only [Fin.sum_univ_four, hΓ_0_01_0, hξ1_0, hξ2_0, hξ3_0, mul_zero, zero_mul,
      add_zero, sub_zero]
  have hdH01_0 : deriv (H_ray 0 1) 0 =
      A0 * s1 + (1 / 2 : ℝ) * om0 * (om0 * s1 - s1_0) +
        (1 / 2 : ℝ) * om1 * (om1 * s1 - s1_1) := by
    have hev : H_ray 0 1 =ᶠ[nhds 0]
        fun R => (-1 : ℝ) * ∑ ρ : Fin 4, ξ ρ R * Γ_low ρ 0 1 R := by
      filter_upwards [hI_open.mem_nhds h0_I] with R hR
      rw [hH_decomp 0 1 R hR, hddS_0_ev 1 R hR]; ring
    rw [hev.deriv_eq, deriv_const_mul_field, deriv_fin_sum_on_Ioo Finset.univ hI_open
      (fun ρ _ => (hξ_cd ρ).mul (hΓ_cd ρ 0 1)) 0 h0_I]
    simp_rw [deriv_mul_on_Ioo hI_open (hξ_cd _) (hΓ_cd _ 0 1) 0 h0_I]
    have h2 : Γ_low 2 0 1 0 = (1 / 2 : ℝ) * om0 := by simpa [fin2To4] using hΓ_a_01_0 0
    have h3 : Γ_low 3 0 1 0 = (1 / 2 : ℝ) * om1 := by simpa [fin2To4] using hΓ_a_01_0 1
    simp only [Fin.sum_univ_four, hξ0_0, hξ1_0, hξ2_0, hξ3_0, hdξ1_0, hdξ2_0, hdξ3_0,
      hΓ_0_01_0, hdΓ_0_01_0, hΓ_1_01 0 h0_I, h2, h3]
    ring
  -- 3. `H_ray 0 (fin2To4 a)` (`a = 0, 1`) up to `R^2`
  have hH0a_jets : ∀ a : Fin 2,
      H_ray 0 (fin2To4 a) 0 = 0 ∧
      deriv (H_ray 0 (fin2To4 a)) 0 = 0 ∧
      (1 / 2 : ℝ) * deriv (deriv (H_ray 0 (fin2To4 a))) 0 =
        (1 / 2 : ℝ) * pderiv2 a A_fn 0 * s1 +
          (1 / 2 : ℝ) * om_fn a 0 *
            (A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) -
          (1 / 2 : ℝ) * ((s1_0 - om0 * s1) * (pderiv2 a (om_fn 0) 0 - pderiv2 0 (om_fn a) 0) +
            (s1_1 - om1 * s1) * (pderiv2 a (om_fn 1) 0 - pderiv2 1 (om_fn a) 0)) := by
    intro a
    have hΓ0_ev : ∀ R ∈ I,
        Γ_low 0 0 (fin2To4 a) R =
          (1 / 2 : ℝ) * pderiv4 (fin2To4 a) (fun z => h z 0 0) (rayEmbed1 R) := by
      intro R hR; dsimp only [Γ_low]
      rw [hdh_0_all (fin2To4 a) 0 R hR, hdh_0_all 0 (fin2To4 a) R hR]; ring
    have hΓ0_0 : Γ_low 0 0 (fin2To4 a) 0 = 0 := by
      rw [hΓ0_ev 0 h0_I, embed23_zero_eq_rayEmbed1_zero.2, hdha_00 a, mul_zero]
    have hdΓ0_0 : deriv (Γ_low 0 0 (fin2To4 a)) 0 = 0 := by
      have hev : Γ_low 0 0 (fin2To4 a) =ᶠ[nhds 0] _ :=
        Filter.eventually_of_mem (hI_open.mem_nhds h0_I) hΓ0_ev
      rw [hev.deriv_eq, deriv_const_mul_field, hdr_dha_00 a, mul_zero]
    have hddΓ0_0 : deriv (deriv (Γ_low 0 0 (fin2To4 a))) 0 = -pderiv2 a A_fn 0 := by
      have hev : deriv (Γ_low 0 0 (fin2To4 a)) =ᶠ[nhds 0]
          fun R => (1 / 2 : ℝ) *
            deriv (fun s => pderiv4 (fin2To4 a) (fun z => h z 0 0) (rayEmbed1 s)) R := by
        filter_upwards [hI_open.mem_nhds h0_I] with R hR
        have hevR : Γ_low 0 0 (fin2To4 a) =ᶠ[nhds R] _ :=
          Filter.eventually_of_mem (hI_open.mem_nhds hR) hΓ0_ev
        rw [hevR.deriv_eq, deriv_const_mul_field]
      rw [hev.deriv_eq, deriv_const_mul_field, hddr_dha_00 a]; ring
    have hΓ1_0 : Γ_low 1 0 (fin2To4 a) 0 = -(1 / 2 : ℝ) * om_fn a 0 := by
      dsimp only [Γ_low]
      rw [hdh_0_all (fin2To4 a) 1 0 h0_I, embed23_zero_eq_rayEmbed1_zero.2,
          hdha_01 a, hdh1_0a a]
      ring
    have hΓb_ev : ∀ (b : Fin 2), ∀ R ∈ I,
        Γ_low (fin2To4 b) 0 (fin2To4 a) R =
          (1 / 2 : ℝ) * (pderiv4 (fin2To4 a) (fun z => h z 0 (fin2To4 b)) (rayEmbed1 R) -
            pderiv4 (fin2To4 b) (fun z => h z 0 (fin2To4 a)) (rayEmbed1 R)) := by
      intro b R hR; dsimp only [Γ_low]
      rw [hdh_0_all (fin2To4 a) (fin2To4 b) R hR]; ring
    have hΓb_0 : ∀ b : Fin 2, Γ_low (fin2To4 b) 0 (fin2To4 a) 0 = 0 := by
      intro b
      rw [hΓb_ev b 0 h0_I, embed23_zero_eq_rayEmbed1_zero.2, hdhab_0 b a, hdhab_0 a b]; ring
    have hdΓb_0 : ∀ b : Fin 2,
        deriv (Γ_low (fin2To4 b) 0 (fin2To4 a)) 0 =
          (1 / 2 : ℝ) * (pderiv2 a (om_fn b) 0 - pderiv2 b (om_fn a) 0) := by
      intro b
      have hev : Γ_low (fin2To4 b) 0 (fin2To4 a) =ᶠ[nhds 0] _ :=
        Filter.eventually_of_mem (hI_open.mem_nhds h0_I) (hΓb_ev b)
      rw [hev.deriv_eq, deriv_const_mul_field]
      have hd_sub :
          HasDerivAt (fun R => pderiv4 (fin2To4 a) (fun z => h z 0 (fin2To4 b)) (rayEmbed1 R) -
              pderiv4 (fin2To4 b) (fun z => h z 0 (fin2To4 a)) (rayEmbed1 R))
            (pderiv2 a (om_fn b) 0 - pderiv2 b (om_fn a) 0) 0 := by
        have h1 := hasDerivAt_deriv_on_open hI_open
          ((hph_cd (fin2To4 a) 0 (fin2To4 b)).comp contDiff_rayEmbed1.contDiffOn hray_maps1) h0_I
        have h2 := hasDerivAt_deriv_on_open hI_open
          ((hph_cd (fin2To4 b) 0 (fin2To4 a)).comp contDiff_rayEmbed1.contDiffOn hray_maps1) h0_I
        change HasDerivAt (fun R => pderiv4 (fin2To4 a) (fun z => h z 0 (fin2To4 b)) (rayEmbed1 R))
          (deriv (fun R => pderiv4 (fin2To4 a) (fun z => h z 0 (fin2To4 b)) (rayEmbed1 R)) 0) 0 at h1
        change HasDerivAt (fun R => pderiv4 (fin2To4 b) (fun z => h z 0 (fin2To4 a)) (rayEmbed1 R))
          (deriv (fun R => pderiv4 (fin2To4 b) (fun z => h z 0 (fin2To4 a)) (rayEmbed1 R)) 0) 0 at h2
        rw [hdr_dhab_0 b a] at h1
        rw [hdr_dhab_0 a b] at h2
        exact h1.fun_sub h2
      rw [hd_sub.deriv]
    have hH_0 : H_ray 0 (fin2To4 a) 0 = 0 := by
      rw [hH_decomp 0 (fin2To4 a) 0 h0_I, hddS_0_ev (fin2To4 a) 0 h0_I]
      simp only [Fin.sum_univ_four, hΓ0_0, hξ1_0, hξ2_0, hξ3_0, mul_zero, zero_mul,
        add_zero, sub_zero]
    have hH_ev : H_ray 0 (fin2To4 a) =ᶠ[nhds 0]
        fun R => (-1 : ℝ) * ∑ ρ : Fin 4, ξ ρ R * Γ_low ρ 0 (fin2To4 a) R := by
      filter_upwards [hI_open.mem_nhds h0_I] with R hR
      rw [hH_decomp 0 (fin2To4 a) R hR, hddS_0_ev (fin2To4 a) R hR]; ring
    have hdH_ev : ∀ R ∈ I,
        deriv (fun s => ∑ ρ : Fin 4, ξ ρ s * Γ_low ρ 0 (fin2To4 a) s) R =
          ∑ ρ : Fin 4, deriv (fun s => ξ ρ s * Γ_low ρ 0 (fin2To4 a) s) R :=
      fun R hR => deriv_fin_sum_on_Ioo Finset.univ hI_open
        (fun ρ _ => (hξ_cd ρ).mul (hΓ_cd ρ 0 (fin2To4 a))) R hR
    have hΓ20 : Γ_low 2 0 (fin2To4 a) 0 = 0 := by simpa [fin2To4] using hΓb_0 0
    have hΓ30 : Γ_low 3 0 (fin2To4 a) 0 = 0 := by simpa [fin2To4] using hΓb_0 1
    have hdΓ20 : deriv (Γ_low 2 0 (fin2To4 a)) 0 =
        (1 / 2 : ℝ) * (pderiv2 a (om_fn 0) 0 - pderiv2 0 (om_fn a) 0) := by
      simpa [fin2To4] using hdΓb_0 0
    have hdΓ30 : deriv (Γ_low 3 0 (fin2To4 a)) 0 =
        (1 / 2 : ℝ) * (pderiv2 a (om_fn 1) 0 - pderiv2 1 (om_fn a) 0) := by
      simpa [fin2To4] using hdΓb_0 1
    have hdH_0 : deriv (H_ray 0 (fin2To4 a)) 0 = 0 := by
      rw [hH_ev.deriv_eq, deriv_const_mul_field, hdH_ev 0 h0_I]
      simp_rw [deriv_mul_on_Ioo hI_open (hξ_cd _) (hΓ_cd _ 0 (fin2To4 a)) 0 h0_I]
      simp only [Fin.sum_univ_four, hξ0_0, hξ1_0, hξ2_0, hξ3_0, hdξ1_0,
        hΓ0_0, hdΓ0_0, hΓ20, hΓ30]
      ring
    refine ⟨hH_0, hdH_0, ?_⟩
    have hev1 : deriv (H_ray 0 (fin2To4 a)) =ᶠ[nhds 0]
        fun R => (-1 : ℝ) * ∑ ρ : Fin 4, deriv (fun s => ξ ρ s * Γ_low ρ 0 (fin2To4 a) s) R := by
      filter_upwards [hH_ev.eventuallyEq_nhds, hI_open.mem_nhds h0_I] with R hR hRI
      rw [hR.deriv_eq, deriv_const_mul_field, hdH_ev R hRI]
    rw [hev1.deriv_eq, deriv_const_mul_field, deriv_fin_sum_on_Ioo Finset.univ hI_open
      (fun ρ _ => contDiffOn_deriv_of_isOpen hI_open ((hξ_cd ρ).mul (hΓ_cd ρ 0 (fin2To4 a))))
      0 h0_I]
    simp_rw [deriv2_mul_on_Ioo hI_open (hξ_cd _) (hΓ_cd _ 0 (fin2To4 a)) 0 h0_I]
    simp only [Fin.sum_univ_four, hξ0_0, hξ1_0, hξ2_0, hξ3_0, hdξ1_0, hdξ2_0, hdξ3_0, hddξ1_0,
      hΓ0_0, hdΓ0_0, hddΓ0_0, hΓ1_0, hΓ20, hΓ30, hdΓ20, hdΓ30]
    ring
  -- 4. `H_ray 1 (fin2To4 a) 0` (`a = 0, 1`)
  have hH1a_0 : ∀ a : Fin 2,
      H_ray 1 (fin2To4 a) 0 = pderiv2 a S1_fn 0 - (1 / 2 : ℝ) * om_fn a 0 * s1 := by
    intro a
    rw [hH_decomp 1 (fin2To4 a) 0 h0_I]
    have hdd_val : ddS 1 (fin2To4 a) 0 = pderiv2 a S1_fn 0 := by
      dsimp only [ddS]
      rw [embed23_zero_eq_rayEmbed1_zero.2, ← hray_eval (hpS_cd (fin2To4 a))]
      fin_cases a
      · exact hdr_dS_0
      · exact hdr_dS_1
    have hΓ0_1a : Γ_low 0 1 (fin2To4 a) 0 = (1 / 2 : ℝ) * om_fn a 0 := by
      dsimp only [Γ_low]
      rw [hdh_0_all 1 (fin2To4 a) 0 h0_I, embed23_zero_eq_rayEmbed1_zero.2,
          hdh1_a0 a, hdha_10 a]
      ring
    rw [hdd_val]
    simp only [Fin.sum_univ_four, hξ0_0, hξ1_0, hξ2_0, hξ3_0, hΓ0_1a, zero_mul, add_zero]
    ring
  -- 5. `H_ray (fin2To4 a) (fin2To4 b)` up to `R^1`
  have hHab_jets : ∀ a b : Fin 2,
      H_ray (fin2To4 a) (fin2To4 b) 0 = 0 ∧
      deriv (H_ray (fin2To4 a) (fin2To4 b)) 0 =
        pderiv2 a (pderiv2 b S1_fn) 0 -
          (1 / 2 : ℝ) * (pderiv2 a (om_fn b) 0 + pderiv2 b (om_fn a) 0) * s1 := by
    intro a b
    have hdd0 : ddS (fin2To4 a) (fin2To4 b) 0 = 0 := by
      dsimp only [ddS]; rw [embed23_zero_eq_rayEmbed1_zero.2]; exact hddS_ab_0 a b
    have hddd0 : deriv (ddS (fin2To4 a) (fin2To4 b)) 0 = pderiv2 a (pderiv2 b S1_fn) 0 :=
      hdr_ddS_ab a b
    have hΓ0_ev : ∀ R ∈ I,
        Γ_low 0 (fin2To4 a) (fin2To4 b) R =
          (1 / 2 : ℝ) * (pderiv4 (fin2To4 a) (fun z => h z (fin2To4 b) 0) (rayEmbed1 R) +
            pderiv4 (fin2To4 b) (fun z => h z (fin2To4 a) 0) (rayEmbed1 R)) := by
      intro R hR; dsimp only [Γ_low]
      rw [hdh_0_all (fin2To4 a) (fin2To4 b) R hR]; ring
    have hΓ0_0 : Γ_low 0 (fin2To4 a) (fin2To4 b) 0 = 0 := by
      rw [hΓ0_ev 0 h0_I, embed23_zero_eq_rayEmbed1_zero.2, hdhba_0 b a, hdhba_0 a b]; ring
    have hdΓ0_0 : deriv (Γ_low 0 (fin2To4 a) (fin2To4 b)) 0 =
        (1 / 2 : ℝ) * (pderiv2 a (om_fn b) 0 + pderiv2 b (om_fn a) 0) := by
      have hev : Γ_low 0 (fin2To4 a) (fin2To4 b) =ᶠ[nhds 0] _ :=
        Filter.eventually_of_mem (hI_open.mem_nhds h0_I) hΓ0_ev
      rw [hev.deriv_eq, deriv_const_mul_field]
      have h1 := hasDerivAt_deriv_on_open hI_open
        ((hph_cd (fin2To4 a) (fin2To4 b) 0).comp contDiff_rayEmbed1.contDiffOn hray_maps1) h0_I
      have h2 := hasDerivAt_deriv_on_open hI_open
        ((hph_cd (fin2To4 b) (fin2To4 a) 0).comp contDiff_rayEmbed1.contDiffOn hray_maps1) h0_I
      change HasDerivAt (fun R => pderiv4 (fin2To4 a) (fun z => h z (fin2To4 b) 0) (rayEmbed1 R))
        (deriv (fun R => pderiv4 (fin2To4 a) (fun z => h z (fin2To4 b) 0) (rayEmbed1 R)) 0) 0 at h1
      change HasDerivAt (fun R => pderiv4 (fin2To4 b) (fun z => h z (fin2To4 a) 0) (rayEmbed1 R))
        (deriv (fun R => pderiv4 (fin2To4 b) (fun z => h z (fin2To4 a) 0) (rayEmbed1 R)) 0) 0 at h2
      rw [hdr_dhba_0 b a] at h1
      rw [hdr_dhba_0 a b] at h2
      rw [(h1.fun_add h2).deriv]
    have hΓc_0 : ∀ c : Fin 2, Γ_low (fin2To4 c) (fin2To4 a) (fin2To4 b) 0 = 0 := by
      intro c
      dsimp only [Γ_low]
      rw [embed23_zero_eq_rayEmbed1_zero.2, hdhabc_0 b c a, hdhabc_0 a c b, hdhabc_0 a b c]
      ring
    have hΓ20 : Γ_low 2 (fin2To4 a) (fin2To4 b) 0 = 0 := by simpa [fin2To4] using hΓc_0 0
    have hΓ30 : Γ_low 3 (fin2To4 a) (fin2To4 b) 0 = 0 := by simpa [fin2To4] using hΓc_0 1
    have hH0 : H_ray (fin2To4 a) (fin2To4 b) 0 = 0 := by
      rw [hH_decomp (fin2To4 a) (fin2To4 b) 0 h0_I, hdd0]
      simp only [Fin.sum_univ_four, hΓ0_0, hξ1_0, hξ2_0, hξ3_0, mul_zero, zero_mul,
        add_zero, sub_zero]
    refine ⟨hH0, ?_⟩
    have hev : H_ray (fin2To4 a) (fin2To4 b) =ᶠ[nhds 0]
        fun R => ddS (fin2To4 a) (fin2To4 b) R -
          ∑ ρ : Fin 4, ξ ρ R * Γ_low ρ (fin2To4 a) (fin2To4 b) R :=
      Filter.eventually_of_mem (hI_open.mem_nhds h0_I) (hH_decomp (fin2To4 a) (fin2To4 b))
    rw [hev.deriv_eq]
    have h1 := hasDerivAt_deriv_on_open hI_open (hddS_cd (fin2To4 a) (fin2To4 b)) h0_I
    have h2 := hasDerivAt_deriv_on_open hI_open
      (f := fun R => ∑ ρ : Fin 4, ξ ρ R * Γ_low ρ (fin2To4 a) (fin2To4 b) R)
      (ContDiffOn.sum fun ρ _ => (hξ_cd ρ).mul (hΓ_cd ρ (fin2To4 a) (fin2To4 b))) h0_I
    rw [(h1.fun_sub h2).deriv, hddd0,
        deriv_fin_sum_on_Ioo Finset.univ hI_open
          (fun ρ _ => (hξ_cd ρ).mul (hΓ_cd ρ (fin2To4 a) (fin2To4 b))) 0 h0_I]
    simp_rw [deriv_mul_on_Ioo hI_open (hξ_cd _) (hΓ_cd _ (fin2To4 a) (fin2To4 b)) 0 h0_I]
    simp only [Fin.sum_univ_four, hξ0_0, hξ1_0, hξ2_0, hξ3_0, hdξ1_0,
      hΓ0_0, hdΓ0_0, hΓ20, hΓ30]
    ring
  -- Symmetry of `H_ray μ ν` jets at `0`
  have hH_symm_jets : ∀ μ ν : Fin 4,
      H_ray μ ν 0 = H_ray ν μ 0 ∧
      deriv (H_ray μ ν) 0 = deriv (H_ray ν μ) 0 ∧
      deriv (deriv (H_ray μ ν)) 0 = deriv (deriv (H_ray ν μ)) 0 := by
    intro μ ν
    have hev : H_ray μ ν =ᶠ[nhds 0] H_ray ν μ :=
      Filter.eventually_of_mem (hI_open.mem_nhds h0_I) (hH_symm μ ν)
    have hev1 : deriv (H_ray μ ν) =ᶠ[nhds 0] deriv (H_ray ν μ) := by
      filter_upwards [hev.eventuallyEq_nhds] with R hR
      exact hR.deriv_eq
    exact ⟨hH_symm μ ν 0 h0_I, hev.deriv_eq, hev1.deriv_eq⟩
  have h02 := hH0a_jets 0
  have h03 := hH0a_jets 1
  have h12 := hH1a_0 0
  have h13 := hH1a_0 1
  have h22 := hHab_jets 0 0
  have h23 := hHab_jets 0 1
  have h33 := hHab_jets 1 1
  have hf0 : fin2To4 0 = 2 := rfl
  have hf1 : fin2To4 1 = 3 := rfl
  rw [hf0] at h02 h12 h22 h23
  rw [hf1] at h03 h13 h23 h33
  refine ⟨hH00_0, hdH00_0, hddH00_0, hdddH00_0, hH01_0, hdH01_0,
    h02.1, h02.2.1, ?_, h03.1, h03.2.1, ?_, h12, h13,
    h22.1, ?_, h23.1, h23.2, h33.1, ?_, hH_symm_jets⟩
  · rw [h02.2.2]; dsimp only [A_0, om0, om0_0, om0_1, om1_0]; ring
  · rw [h03.2.2]; dsimp only [A_1, om1, om0_1, om1_0, om1_1]; ring
  · rw [h22.2]; dsimp only [s1_00, om0_0]; ring
  · rw [h33.2]; dsimp only [s1_11, om1_1]; ring


/-! ### 4. Two-hemisphere ray compactness and `O(R³)` strict `T`-null convexity threshold -/

private lemma pderiv4_snd_eq_fderiv_prod_and_contDiffOn
    {U_w : Set Vec3} {U_y : Set Vec4} {F : Vec3 × Vec4 → ℝ}
    (hUw : IsOpen U_w) (hUy : IsOpen U_y)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U_w ×ˢ U_y)) (μ : Fin 4) :
    (∀ w ∈ U_w, ∀ y ∈ U_y,
      pderiv4 μ (fun z => F (w, z)) y = fderiv ℝ F (w, y) ((0 : Vec3), basisVec4 μ)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec4 => pderiv4 μ (fun z => F (p.1, z)) p.2)
      (U_w ×ˢ U_y) := by
  let Ω : Set (Vec3 × Vec4) := U_w ×ˢ U_y
  have hΩ : IsOpen Ω := hUw.prod hUy
  have heq : ∀ w ∈ U_w, ∀ y ∈ U_y,
      pderiv4 μ (fun z => F (w, z)) y = fderiv ℝ F (w, y) ((0 : Vec3), basisVec4 μ) := by
    intro w hw y hy
    have hFd : DifferentiableAt ℝ F (w, y) :=
      ((hF.contDiffAt (hΩ.mem_nhds ⟨hw, hy⟩)).of_le (by simp)).differentiableAt one_ne_zero
    have hin : HasFDerivAt (fun z : Vec4 => (w, z))
        ((0 : Vec4 →L[ℝ] Vec3).prod (ContinuousLinearMap.id ℝ Vec4)) y :=
      (hasFDerivAt_const w y).prodMk (hasFDerivAt_id y)
    unfold pderiv4
    change (fderiv ℝ (F ∘ Prod.mk w) y) (basisVec4 μ) = _
    rw [(hFd.hasFDerivAt.comp y hin).fderiv]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  refine ⟨heq, ?_⟩
  have hfd_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) Ω :=
    hF.fderiv_of_isOpen hΩ (by simp)
  have happ_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec3 × Vec4 => fderiv ℝ F p ((0 : Vec3), basisVec4 μ)) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : Vec3), basisVec4 μ)).contDiff.comp_contDiffOn hfd_cd
  exact happ_cd.congr fun p hp => heq p.1 hp.1 p.2 hp.2

private lemma contDiffOn_matrix_det4_gen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {M : E → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => M p a b) Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (M p).det) Ω := by
  have heq : (fun p => (M p).det) =
      fun p => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (M p (σ 0) 0 * M p (σ 1) 1 * M p (σ 2) 2 * M p (σ 3) 3) := by
    ext p
    simp [Matrix.det_apply, Fin.prod_univ_four, Units.smul_def, zsmul_eq_mul, mul_assoc]
  rw [heq]
  refine ContDiffOn.sum fun σ _ => ?_
  exact contDiffOn_const.mul
    ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))

private lemma contDiffOn_matrix_inv_entry4_gen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {M : E → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => M p a b) Ω)
    (hdet : ∀ p ∈ Ω, (M p).det ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (M p)⁻¹ i j) Ω := by
  have heq : (fun p => (M p)⁻¹ i j) =
      fun p => ((M p).det)⁻¹ * ((M p).updateRow j (Pi.single i 1)).det := by
    ext p; simp [Matrix.inv_def, Matrix.adjugate_apply]
  rw [heq]
  have hdet1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (M p).det) Ω :=
    contDiffOn_matrix_det4_gen hM
  have hdet2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p => ((M p).updateRow j (Pi.single i 1)).det) Ω := by
    refine contDiffOn_matrix_det4_gen fun a b => ?_
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact hM a b
  exact (hdet1.inv hdet).mul hdet2

private lemma exists_open_tube_around_compact
    {K U_base : Set Vec3} {r_max : ℝ} {Ω : Set (Vec3 × ℝ)}
    (hK_cpt : IsCompact K) (hU_open : IsOpen U_base) (hK_sub : K ⊆ U_base)
    (hr_max : 0 < r_max) (hΩ_open : IsOpen Ω)
    (hzero_mem : ∀ w ∈ K, (w, (0 : ℝ)) ∈ Ω) :
    ∃ (U_sub : Set Vec3) (r₁ : ℝ),
      0 < r₁ ∧ r₁ ≤ r_max ∧ IsOpen U_sub ∧ K ⊆ U_sub ∧ U_sub ⊆ U_base ∧
      U_sub ×ˢ Set.Ioo (-r₁) r₁ ⊆ Ω := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ (u v : Vec3) (t : ℝ),
      u ∈ K ∧ dist v u < (1 : ℝ) / ((n : ℝ) + 1) ∧
      |t| < min r_max ((1 : ℝ) / ((n : ℝ) + 1)) ∧ (v, t) ∉ Ω := by
    intro n
    let δn : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hδn : 0 < δn := div_pos one_pos (by positivity)
    let rn : ℝ := min r_max δn
    have hrn : 0 < rn := lt_min hr_max hδn
    let W_n : Set Vec3 := (⋃ u ∈ K, Metric.ball u δn) ∩ U_base
    have hWn_open : IsOpen W_n :=
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball).inter hU_open
    have hK_Wn : K ⊆ W_n := fun u hu =>
      ⟨Set.mem_biUnion hu (Metric.mem_ball_self hδn), hK_sub hu⟩
    obtain ⟨⟨v, t⟩, ⟨⟨hv_un, _⟩, ht_I⟩, hnot_Ω⟩ :=
      Set.not_subset.mp (hno W_n rn hrn (min_le_left _ _) hWn_open hK_Wn Set.inter_subset_right)
    rcases Set.mem_iUnion₂.mp hv_un with ⟨u, hu_K, hvu⟩
    exact ⟨u, v, t, hu_K, hvu, abs_lt.mpr ht_I, hnot_Ω⟩
  choose u_n v_n t_n hu_n hvu_n ht_n hnot_n using hseq
  obtain ⟨u₀, hu₀_K, φ, hφ_mono, hu_lim⟩ := hK_cpt.tendsto_subseq hu_n
  have hzero_lim : Tendsto (fun n : ℕ => (1 : ℝ) / (((φ n : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (h1.comp hφ_mono.tendsto_atTop)
  have hv_lim : Tendsto (fun n : ℕ => v_n (φ n)) atTop (nhds u₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hu_lim) (ε / 2) (half_pos hε),
      hzero_lim.eventually (gt_mem_nhds (half_pos hε))] with n hn1 hn2
    calc
      dist (v_n (φ n)) u₀ ≤ dist (v_n (φ n)) (u_n (φ n)) + dist (u_n (φ n)) u₀ :=
        dist_triangle _ _ _
      _ < (1 : ℝ) / (((φ n : ℕ) : ℝ) + 1) + ε / 2 := add_lt_add (hvu_n (φ n)) hn1
      _ < ε / 2 + ε / 2 := add_lt_add_left hn2 _
      _ = ε := add_halves ε
  have ht_lim : Tendsto (fun n : ℕ => t_n (φ n)) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hzero_lim.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le (ht_n (φ n)) ((min_le_right _ _).trans (le_of_lt hn))
  have hpair_lim : Tendsto (fun n : ℕ => (v_n (φ n), t_n (φ n))) atTop (nhds (u₀, (0 : ℝ))) :=
    hv_lim.prodMk_nhds ht_lim
  obtain ⟨n, hn_Ω⟩ := (hpair_lim.eventually (hΩ_open.mem_nhds (hzero_mem u₀ hu₀_K))).exists
  exact hnot_n (φ n) hn_Ω

private lemma exists_jet_collar_radius (S : RotatingDegenerateVacuumExterior4)
    {W_inv : Set Vec3} (hWinv_open : IsOpen W_inv) (hH_sub : S.horizonSection3 ⊆ W_inv) :
    ∃ r_jet : ℝ, 0 < r_jet ∧ r_jet ≤ 1 / 4 ∧
      ∀ w ∈ unitSphere3, ∀ R ∈ Set.Ioo (-r_jet) r_jet,
        S.transverseJet4 w R ∈ stationaryCylinder4 W_inv := by
  have hjet_cont : ContinuousOn
      (fun p : Vec3 × ℝ => spatialProj4 (S.transverseJet4 p.1 p.2))
      (S.outwardShell3 ×ˢ (Set.univ : Set ℝ)) :=
    (contDiff_spatialProj4.comp_contDiffOn S.contDiffOn_transverseJet4).continuousOn
  let Ω_good : Set (Vec3 × ℝ) :=
    {p ∈ S.outwardShell3 ×ˢ (Set.univ : Set ℝ) |
      spatialProj4 (S.transverseJet4 p.1 p.2) ∈ W_inv}
  have hΩ_good_open : IsOpen Ω_good :=
    hjet_cont.isOpen_inter_preimage
      (S.isOpen_outwardShell3.prod isOpen_univ) hWinv_open
  have hzero_mem : ∀ w ∈ unitSphere3, (w, (0 : ℝ)) ∈ Ω_good := by
    intro w hw
    refine ⟨⟨S.unitSphere3_sub_outwardShell3 hw, trivial⟩, ?_⟩
    rw [S.transverseJet4_zero, S.spatialProj4_horizonEmbed4]
    exact hH_sub ⟨w, hw, rfl⟩
  obtain ⟨U_sub, r_jet, hr_pos, hr_le, _, hS_sub, _, htube_sub⟩ :=
    exists_open_tube_around_compact isCompact_unitSphere3 S.isOpen_outwardShell3
      S.unitSphere3_sub_outwardShell3 (by norm_num : (0 : ℝ) < 1 / 4) hΩ_good_open hzero_mem
  exact ⟨r_jet, hr_pos, hr_le, fun w hw R hR =>
    (@htube_sub (w, R) ⟨hS_sub hw, hR⟩).2⟩

-- Compact NHEK rational jet definitions matching `nhek_hessian_c3_eq` identically (`rfl`)
private def nhekYx0 (U_tot z₁ : ℝ) : ℝ := (2 / U_tot) * z₁
private def nhekYx1 (U_tot z₀ : ℝ) : ℝ := -(2 / U_tot) * z₀
private def nhekYxx (U_tot y₀ : ℝ) : ℝ := -(8 * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2))
private def nhekZ1x0 (y₀ : ℝ) : ℝ := -4 * y₀ / (1 + y₀ ^ 2) ^ 2
private def nhekZ0x1 (y₀ : ℝ) : ℝ := 4 * y₀ / (1 + y₀ ^ 2) ^ 2
private def nhekS1 (y₀ : ℝ) : ℝ := 1 / (1 + y₀ ^ 2)
private def nhekS1_0 (U_tot y₀ z₁ : ℝ) : ℝ := -(2 * y₀ / (1 + y₀ ^ 2) ^ 2) * nhekYx0 U_tot z₁
private def nhekS1_1 (U_tot y₀ z₀ : ℝ) : ℝ := -(2 * y₀ / (1 + y₀ ^ 2) ^ 2) * nhekYx1 U_tot z₀
private def nhekS1_00 (U_tot y₀ z₁ : ℝ) : ℝ :=
  (2 * (3 * y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 3) * nhekYx0 U_tot z₁ * nhekYx0 U_tot z₁ -
    (2 * y₀ / (1 + y₀ ^ 2) ^ 2) * nhekYxx U_tot y₀
private def nhekS1_01 (U_tot y₀ z₀ z₁ : ℝ) : ℝ :=
  (2 * (3 * y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 3) * nhekYx0 U_tot z₁ * nhekYx1 U_tot z₀
private def nhekS1_11 (U_tot y₀ z₀ : ℝ) : ℝ :=
  (2 * (3 * y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 3) * nhekYx1 U_tot z₀ * nhekYx1 U_tot z₀ -
    (2 * y₀ / (1 + y₀ ^ 2) ^ 2) * nhekYxx U_tot y₀
private def nhekA0 (U_tot y₀ : ℝ) : ℝ := 4 * (y₀ ^ 4 + 6 * y₀ ^ 2 - 3) / (U_tot * (1 + y₀ ^ 2) ^ 3)
private def nhekA_0 (U_tot y₀ z₁ : ℝ) : ℝ :=
  -(8 * y₀ * (y₀ ^ 4 + 10 * y₀ ^ 2 - 15) / (U_tot * (1 + y₀ ^ 2) ^ 4)) * nhekYx0 U_tot z₁
private def nhekA_1 (U_tot y₀ z₀ : ℝ) : ℝ :=
  -(8 * y₀ * (y₀ ^ 4 + 10 * y₀ ^ 2 - 15) / (U_tot * (1 + y₀ ^ 2) ^ 4)) * nhekYx1 U_tot z₀
private def nhekOm0 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  -(2 * y₀ / (1 + y₀ ^ 2)) * nhekYx0 U_tot z₁ + (4 * k / (U_tot * (1 + y₀ ^ 2))) * z₀
private def nhekOm1 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  -(2 * y₀ / (1 + y₀ ^ 2)) * nhekYx1 U_tot z₀ + (4 * k / (U_tot * (1 + y₀ ^ 2))) * z₁
private def nhekOm0_0 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  (2 * (y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 2) * nhekYx0 U_tot z₁ * nhekYx0 U_tot z₁ -
    (2 * y₀ / (1 + y₀ ^ 2)) * nhekYxx U_tot y₀ -
    (8 * k * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2)) * nhekYx0 U_tot z₁ * z₀
private def nhekOm0_1 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  (2 * (y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 2) * nhekYx1 U_tot z₀ * nhekYx0 U_tot z₁ -
    (8 * k * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2)) * nhekYx1 U_tot z₀ * z₀ +
    (4 * k / (U_tot * (1 + y₀ ^ 2))) * nhekZ0x1 y₀
private def nhekOm1_0 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  (2 * (y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 2) * nhekYx0 U_tot z₁ * nhekYx1 U_tot z₀ -
    (8 * k * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2)) * nhekYx0 U_tot z₁ * z₁ +
    (4 * k / (U_tot * (1 + y₀ ^ 2))) * nhekZ1x0 y₀
private def nhekOm1_1 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  (2 * (y₀ ^ 2 - 1) / (1 + y₀ ^ 2) ^ 2) * nhekYx1 U_tot z₀ * nhekYx1 U_tot z₀ -
    (2 * y₀ / (1 + y₀ ^ 2)) * nhekYxx U_tot y₀ -
    (8 * k * y₀ / (U_tot * (1 + y₀ ^ 2) ^ 2)) * nhekYx1 U_tot z₀ * z₁

private def nhekH00_3 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  let s1 := nhekS1 y₀
  let s1_0 := nhekS1_0 U_tot y₀ z₁
  let s1_1 := nhekS1_1 U_tot y₀ z₀
  let A0 := nhekA0 U_tot y₀
  let A_0 := nhekA_0 U_tot y₀ z₁
  let A_1 := nhekA_1 U_tot y₀ z₀
  let om0 := nhekOm0 U_tot k y₀ z₀ z₁
  let om1 := nhekOm1 U_tot k y₀ z₀ z₁;
  -(A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) * A0 -
    (1 / 2 : ℝ) * (s1_0 - om0 * s1) * A_0 - (1 / 2 : ℝ) * (s1_1 - om1 * s1) * A_1

private def nhekH01_1 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  let s1 := nhekS1 y₀
  let s1_0 := nhekS1_0 U_tot y₀ z₁
  let s1_1 := nhekS1_1 U_tot y₀ z₀
  let A0 := nhekA0 U_tot y₀
  let om0 := nhekOm0 U_tot k y₀ z₀ z₁
  let om1 := nhekOm1 U_tot k y₀ z₀ z₁
  A0 * s1 + (1 / 2 : ℝ) * om0 * (om0 * s1 - s1_0) + (1 / 2 : ℝ) * om1 * (om1 * s1 - s1_1)

private def nhekH02_2 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  let s1 := nhekS1 y₀
  let s1_0 := nhekS1_0 U_tot y₀ z₁
  let s1_1 := nhekS1_1 U_tot y₀ z₀
  let A0 := nhekA0 U_tot y₀
  let A_0 := nhekA_0 U_tot y₀ z₁
  let om0 := nhekOm0 U_tot k y₀ z₀ z₁
  let om1 := nhekOm1 U_tot k y₀ z₀ z₁
  (1 / 2 : ℝ) * A_0 * s1 +
    (1 / 2 : ℝ) * om0 * (A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) -
    (1 / 2 : ℝ) * (s1_1 - om1 * s1) * (nhekOm1_0 U_tot k y₀ z₀ z₁ - nhekOm0_1 U_tot k y₀ z₀ z₁)

private def nhekH03_2 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  let s1 := nhekS1 y₀
  let s1_0 := nhekS1_0 U_tot y₀ z₁
  let s1_1 := nhekS1_1 U_tot y₀ z₀
  let A0 := nhekA0 U_tot y₀
  let A_1 := nhekA_1 U_tot y₀ z₀
  let om0 := nhekOm0 U_tot k y₀ z₀ z₁
  let om1 := nhekOm1 U_tot k y₀ z₀ z₁
  (1 / 2 : ℝ) * A_1 * s1 +
    (1 / 2 : ℝ) * om1 * (A0 * s1 + om0 * (om0 * s1 - s1_0) + om1 * (om1 * s1 - s1_1)) -
    (1 / 2 : ℝ) * (s1_0 - om0 * s1) * (nhekOm0_1 U_tot k y₀ z₀ z₁ - nhekOm1_0 U_tot k y₀ z₀ z₁)

private def nhekH12_0 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  nhekS1_0 U_tot y₀ z₁ - (1 / 2 : ℝ) * nhekOm0 U_tot k y₀ z₀ z₁ * nhekS1 y₀

private def nhekH13_0 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  nhekS1_1 U_tot y₀ z₀ - (1 / 2 : ℝ) * nhekOm1 U_tot k y₀ z₀ z₁ * nhekS1 y₀

private def nhekH22_1 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  nhekS1_00 U_tot y₀ z₁ - nhekOm0_0 U_tot k y₀ z₀ z₁ * nhekS1 y₀

private def nhekH23_1 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  nhekS1_01 U_tot y₀ z₀ z₁ -
    (1 / 2 : ℝ) * (nhekOm1_0 U_tot k y₀ z₀ z₁ + nhekOm0_1 U_tot k y₀ z₀ z₁) * nhekS1 y₀

private def nhekH33_1 (U_tot k y₀ z₀ z₁ : ℝ) : ℝ :=
  nhekS1_11 U_tot y₀ z₀ - nhekOm1_1 U_tot k y₀ z₀ z₁ * nhekS1 y₀

private structure CorotHemisphereRayFamily4 (S : RotatingDegenerateVacuumExterior4)
    (y_S : Vec3 → ℝ) (U_tot k : ℝ) (σ_3 : Vec3 → ℝ) (i : Fin 2) where
  U_cap : Set Vec3
  r₁ : ℝ
  h_fam : Fin 4 → Fin 4 → Vec3 × ℝ → ℝ
  dS_fam : Fin 4 → Vec3 × ℝ → ℝ
  H_fam : Fin 4 → Fin 4 → Vec3 × ℝ → ℝ
  τ_fam : Fin 4 → Vec3 × ℝ → ℝ
  r₁_pos : 0 < r₁
  U_cap_open : IsOpen U_cap
  cap_sub : hemiCap3 i ⊆ U_cap
  h_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (h_fam μ ν) (U_cap ×ˢ Set.Ioo (-r₁) r₁)
  dS_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (dS_fam μ) (U_cap ×ˢ Set.Ioo (-r₁) r₁)
  H_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (H_fam μ ν) (U_cap ×ˢ Set.Ioo (-r₁) r₁)
  τ_cd : ∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (τ_fam b) (U_cap ×ˢ Set.Ioo (-r₁) r₁)
  pullback_witness :
    ∀ w ∈ U_cap ∩ unitSphere3, ∀ R ∈ Set.Ioo (-r₁) r₁,
      ∀ v : Vec4, v ≠ 0 →
        dirDeriv4 (fun z => σ_3 (spatialProj4 z)) (S.transverseJet4 w R) v = 0 →
        quadForm4 (S.g (S.transverseJet4 w R)) v = 0 →
        bilinForm4 (S.g (S.transverseJet4 w R)) (stationaryVec4 (S.transverseJet4 w R)) v = 0 →
        0 ≤ covHessian4 S.g (fun z => σ_3 (spatialProj4 z)) (S.transverseJet4 w R) v v →
        ∃ ū : Vec4, ū ≠ 0 ∧
          (∑ μ : Fin 4, ū μ * dS_fam μ (w, R)) = 0 ∧
          (∑ μ : Fin 4, ∑ ν : Fin 4, h_fam μ ν (w, R) * ū μ * ū ν) = 0 ∧
          (∑ b : Fin 4, τ_fam b (w, R) * ū b) = 0 ∧
          0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, H_fam μ ν (w, R) * ū μ * ū ν
  h00_eq_orientedGen :
    ∀ w ∈ U_cap ∩ unitSphere3, ∀ R ∈ Set.Ioo (-r₁) r₁,
      h_fam 0 0 (w, R) = killingNorm4 S.orientedGen4 S.g (S.transverseJet4 w R)
  τ0_eq_stationary_orientedGen :
    ∀ w ∈ U_cap ∩ unitSphere3, ∀ R ∈ Set.Ioo (-r₁) r₁,
      τ_fam 0 (w, R) =
        bilinForm4 (S.g (S.transverseJet4 w R))
          (stationaryVec4 (S.transverseJet4 w R))
          (S.orientedGen4 (S.transverseJet4 w R))
  Pz_eq : ∀ w ∈ U_cap ∩ unitSphere3,
    (S.hemiNormalZ2 i 0 w 0) ^ 2 + (S.hemiNormalZ2 i 1 w 0) ^ 2 =
      U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2)
  dS0_eq : ∀ w ∈ U_cap ∩ unitSphere3, ∀ R ∈ Set.Ioo (-r₁) r₁, dS_fam 0 (w, R) = 0
  h_symm : ∀ w ∈ U_cap ∩ unitSphere3, ∀ μ ν : Fin 4, ∀ R ∈ Set.Ioo (-r₁) r₁,
    h_fam μ ν (w, R) = h_fam ν μ (w, R)
  H_symm : ∀ w ∈ U_cap ∩ unitSphere3, ∀ μ ν : Fin 4, ∀ R ∈ Set.Ioo (-r₁) r₁,
    H_fam μ ν (w, R) = H_fam ν μ (w, R)
  dS1_0 : ∀ w ∈ U_cap ∩ unitSphere3, dS_fam 1 (w, 0) = nhekS1 (y_S w)
  dS2_0 : ∀ w ∈ U_cap ∩ unitSphere3, dS_fam 2 (w, 0) = 0
  dr_dS2_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    rDeriv31 (dS_fam 2) (w, 0) = nhekS1_0 U_tot (y_S w) (S.hemiNormalZ2 i 1 w 0)
  dS3_0 : ∀ w ∈ U_cap ∩ unitSphere3, dS_fam 3 (w, 0) = 0
  dr_dS3_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    rDeriv31 (dS_fam 3) (w, 0) = nhekS1_1 U_tot (y_S w) (S.hemiNormalZ2 i 0 w 0)
  h0_eq : ∀ w ∈ U_cap ∩ unitSphere3, ∀ μ ν : Fin 4, h_fam μ ν (w, 0) = corotNullNormalMat4 μ ν
  dr_h00_0 : ∀ w ∈ U_cap ∩ unitSphere3, rDeriv31 (h_fam 0 0) (w, 0) = 0
  ddr_h00_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    (1 / 2 : ℝ) * rDeriv31 (rDeriv31 (h_fam 0 0)) (w, 0) = -nhekA0 U_tot (y_S w)
  dr_h02_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    rDeriv31 (h_fam 0 2) (w, 0) =
      nhekOm0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)
  dr_h03_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    rDeriv31 (h_fam 0 3) (w, 0) =
      nhekOm1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)
  τ0_0 : ∀ w ∈ U_cap ∩ unitSphere3, τ_fam 0 (w, 0) = 0
  dr_τ0_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    rDeriv31 (τ_fam 0) (w, 0) = S.Ω_rot * (4 * k * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) ^ 2)
  τ1_0 : ∀ w ∈ U_cap ∩ unitSphere3, τ_fam 1 (w, 0) = S.ε_K
  τ2_0 : ∀ w ∈ U_cap ∩ unitSphere3, τ_fam 2 (w, 0) = S.Ω_rot * S.hemiNormalZ2 i 0 w 0
  τ3_0 : ∀ w ∈ U_cap ∩ unitSphere3, τ_fam 3 (w, 0) = S.Ω_rot * S.hemiNormalZ2 i 1 w 0
  H00_0 : ∀ w ∈ U_cap ∩ unitSphere3, H_fam 0 0 (w, 0) = 0
  dr_H00_0 : ∀ w ∈ U_cap ∩ unitSphere3, rDeriv31 (H_fam 0 0) (w, 0) = 0
  ddr_H00_0 : ∀ w ∈ U_cap ∩ unitSphere3, rDeriv31 (rDeriv31 (H_fam 0 0)) (w, 0) = 0
  dddr_H00_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    (1 / 6 : ℝ) * rDeriv31 (rDeriv31 (rDeriv31 (H_fam 0 0))) (w, 0) =
      nhekH00_3 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)
  H01_0 : ∀ w ∈ U_cap ∩ unitSphere3, H_fam 0 1 (w, 0) = 0
  dr_H01_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    rDeriv31 (H_fam 0 1) (w, 0) =
      nhekH01_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)
  H02_0 : ∀ w ∈ U_cap ∩ unitSphere3, H_fam 0 2 (w, 0) = 0
  dr_H02_0 : ∀ w ∈ U_cap ∩ unitSphere3, rDeriv31 (H_fam 0 2) (w, 0) = 0
  ddr_H02_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    (1 / 2 : ℝ) * rDeriv31 (rDeriv31 (H_fam 0 2)) (w, 0) =
      nhekH02_2 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)
  H03_0 : ∀ w ∈ U_cap ∩ unitSphere3, H_fam 0 3 (w, 0) = 0
  dr_H03_0 : ∀ w ∈ U_cap ∩ unitSphere3, rDeriv31 (H_fam 0 3) (w, 0) = 0
  ddr_H03_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    (1 / 2 : ℝ) * rDeriv31 (rDeriv31 (H_fam 0 3)) (w, 0) =
      nhekH03_2 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)
  H12_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    H_fam 1 2 (w, 0) = nhekH12_0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)
  H13_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    H_fam 1 3 (w, 0) = nhekH13_0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)
  H22_0 : ∀ w ∈ U_cap ∩ unitSphere3, H_fam 2 2 (w, 0) = 0
  dr_H22_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    rDeriv31 (H_fam 2 2) (w, 0) =
      nhekH22_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)
  H23_0 : ∀ w ∈ U_cap ∩ unitSphere3, H_fam 2 3 (w, 0) = 0
  dr_H23_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    rDeriv31 (H_fam 2 3) (w, 0) =
      nhekH23_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)
  H33_0 : ∀ w ∈ U_cap ∩ unitSphere3, H_fam 3 3 (w, 0) = 0
  dr_H33_0 : ∀ w ∈ U_cap ∩ unitSphere3,
    rDeriv31 (H_fam 3 3) (w, 0) =
      nhekH33_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)

private def corotHFam (S : RotatingDegenerateVacuumExterior4) (i : Fin 2)
    (μ ν : Fin 4) (q : Vec3 × ℝ) : ℝ :=
  pullbackSym2_4 (corotSingle4 S (S.hemiNormalChart3 i q.1)) S.g (rayEmbed1 q.2) μ ν

private def corotDSFam (S : RotatingDegenerateVacuumExterior4) (σ_3 : Vec3 → ℝ) (i : Fin 2)
    (μ : Fin 4) (q : Vec3 × ℝ) : ℝ :=
  pderiv4 μ (fun y => σ_3 (spatialProj4 (corotSingle4 S (S.hemiNormalChart3 i q.1) y)))
    (rayEmbed1 q.2)

private def corotHessFam (S : RotatingDegenerateVacuumExterior4) (σ_3 : Vec3 → ℝ) (i : Fin 2)
    (μ ν : Fin 4) (q : Vec3 × ℝ) : ℝ :=
  let Φ := corotSingle4 S (S.hemiNormalChart3 i q.1)
  let h := pullbackSym2_4 Φ S.g
  let S_pb := fun y : Vec4 => σ_3 (spatialProj4 (Φ y))
  pderiv4 μ (pderiv4 ν S_pb) (rayEmbed1 q.2) -
    ∑ σ : Fin 4, christoffel4 h (rayEmbed1 q.2) σ μ ν * pderiv4 σ S_pb (rayEmbed1 q.2)

private def corotTauFam (S : RotatingDegenerateVacuumExterior4) (i : Fin 2)
    (b : Fin 4) (q : Vec3 × ℝ) : ℝ :=
  let Φ := corotSingle4 S (S.hemiNormalChart3 i q.1)
  bilinForm4 (S.g (Φ (rayEmbed1 q.2))) (stationaryVec4 (Φ (rayEmbed1 q.2)))
    (fderiv ℝ Φ (rayEmbed1 q.2) (basisVec4 b))

set_option maxHeartbeats 1200000 in
private lemma corot_hemisphere_ray_family_smooth_and_witness
    (S : RotatingDegenerateVacuumExterior4)
    {y_S : Vec3 → ℝ}
    {W_inv : Set Vec3} {σ_3 : Vec3 → ℝ}
    (hWinv_open : IsOpen W_inv) (hWinv_sub : W_inv ⊆ S.W_col)
    (_hH_sub_Winv : S.horizonSection3 ⊆ W_inv)
    (hWinv_flow : ∀ α : ℝ, ∀ q ∈ W_inv, S.spatialFlow3 α q ∈ W_inv)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    (hσ_flow : ∀ α : ℝ, ∀ q ∈ W_inv, σ_3 (S.spatialFlow3 α q) = σ_3 q)
    (hσ_H : ∀ q ∈ W_inv, q ∈ S.horizonSection3 ↔ σ_3 q = 0)
    (hσ_3_rad : ∀ w ∈ unitSphere3,
      fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) = 1 / (1 + (y_S w) ^ 2))
    (i : Fin 2)
    {U_cap0 : Set Vec3} {ρ_norm r_jet : ℝ}
    (hρ_pos : 0 < ρ_norm) (hUcap0_open : IsOpen U_cap0) (hcap_sub0 : hemiCap3 i ⊆ U_cap0)
    (hnorm_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec3 × Vec2 => S.hemiNormalChart3 i p.1 p.2)
      (U_cap0 ×ˢ Metric.ball (0 : Vec2) ρ_norm))
    (hnorm_sph : ∀ w ∈ U_cap0, ∀ x ∈ Metric.ball (0 : Vec2) ρ_norm,
      S.hemiNormalChart3 i w x ∈ unitSphere3)
    (hnorm_zero : ∀ w ∈ U_cap0 ∩ unitSphere3, S.hemiNormalChart3 i w 0 = w)
    (hnormMetric_zero : ∀ w ∈ U_cap0 ∩ unitSphere3, ∀ a b : Fin 2,
      S.hemiNormalMetric2 i a b w 0 = if a = b then 1 else 0)
    (hr_jet_pos : 0 < r_jet)
    (hjet_all : ∀ w ∈ unitSphere3, ∀ R ∈ Set.Ioo (-r_jet) r_jet,
      S.transverseJet4 w R ∈ stationaryCylinder4 W_inv) :
    ∃ (U_cap : Set Vec3) (r₁ : ℝ),
      0 < r₁ ∧ r₁ ≤ min ρ_norm r_jet ∧
      IsOpen U_cap ∧ hemiCap3 i ⊆ U_cap ∧ U_cap ⊆ U_cap0 ∧
      (∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (corotHFam S i μ ν) (U_cap ×ˢ Set.Ioo (-r₁) r₁)) ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (corotDSFam S σ_3 i μ) (U_cap ×ˢ Set.Ioo (-r₁) r₁)) ∧
      (∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (corotHessFam S σ_3 i μ ν) (U_cap ×ˢ Set.Ioo (-r₁) r₁)) ∧
      (∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (corotTauFam S i b) (U_cap ×ˢ Set.Ioo (-r₁) r₁)) ∧
      (∀ w ∈ U_cap ∩ unitSphere3, ∀ R ∈ Set.Ioo (-r₁) r₁,
        ∀ v : Vec4, v ≠ 0 →
          dirDeriv4 (fun z => σ_3 (spatialProj4 z)) (S.transverseJet4 w R) v = 0 →
          quadForm4 (S.g (S.transverseJet4 w R)) v = 0 →
          bilinForm4 (S.g (S.transverseJet4 w R)) (stationaryVec4 (S.transverseJet4 w R)) v = 0 →
          0 ≤ covHessian4 S.g (fun z => σ_3 (spatialProj4 z)) (S.transverseJet4 w R) v v →
          ∃ ū : Vec4, ū ≠ 0 ∧
            (∑ μ : Fin 4, ū μ * corotDSFam S σ_3 i μ (w, R)) = 0 ∧
            (∑ μ : Fin 4, ∑ ν : Fin 4, corotHFam S i μ ν (w, R) * ū μ * ū ν) = 0 ∧
            (∑ b : Fin 4, corotTauFam S i b (w, R) * ū b) = 0 ∧
            0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, corotHessFam S σ_3 i μ ν (w, R) * ū μ * ū ν) := by
  let r₀ : ℝ := min ρ_norm r_jet
  have hr₀_pos : 0 < r₀ := lt_min hρ_pos hr_jet_pos
  have hr₀_le_ρ : r₀ ≤ ρ_norm := min_le_left _ _
  have hr₀_le_jet : r₀ ≤ r_jet := min_le_right _ _
  let U_box : Set Vec4 := corotBox4 r₀
  have hUbox_open : IsOpen U_box := isOpen_corotBox4 r₀
  let Ω₀ : Set (Vec3 × Vec4) := U_cap0 ×ˢ U_box
  let Φ_w : Vec3 → Vec4 → Vec4 := fun w y => corotSingle4 S (S.hemiNormalChart3 i w) y
  let h_w : Vec3 → Sym2Field4 := fun w => pullbackSym2_4 (Φ_w w) S.g
  let S_pb_w : Vec3 → Vec4 → ℝ := fun w y => σ_3 (spatialProj4 (Φ_w w y))
  have hball_sub : Metric.ball (0 : Vec2) r₀ ⊆ Metric.ball (0 : Vec2) ρ_norm :=
    Metric.ball_subset_ball hr₀_le_ρ
  have hIoo_sub : Set.Ioo (-r₀) r₀ ⊆ Set.Ioo (-r_jet) r_jet := fun _ ht =>
    ⟨by linarith only [ht.1, hr₀_le_jet], by linarith only [ht.2, hr₀_le_jet]⟩
  have hslice_norm_cd : ∀ {w : Vec3}, w ∈ U_cap0 →
      ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiNormalChart3 i w) (Metric.ball 0 r₀) := fun hw =>
    (hnorm_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hx => ⟨hw, hball_sub hx⟩).congr fun _ _ => rfl
  have hjet_maps_w : ∀ {w : Vec3}, w ∈ U_cap0 →
      ∀ R ∈ Set.Ioo (-r₀) r₀, ∀ x ∈ Metric.ball 0 r₀,
        S.transverseJet4 (S.hemiNormalChart3 i w x) R ∈ stationaryCylinder4 W_inv :=
    fun hw R hR x hx => hjet_all _ (hnorm_sph _ hw x (hball_sub hx)) R (hIoo_sub hR)
  have hΦ_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec4 => Φ_w p.1 p.2) Ω₀ := by
    have hnorm_p_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec4 => S.hemiNormalChart3 i p.1 (proj23 p.2)) Ω₀ :=
      (hnorm_cd.comp
        (contDiff_fst.contDiffOn.prodMk (contDiff_proj23.comp contDiff_snd).contDiffOn)
        fun p hp => ⟨hp.1, hball_sub hp.2.2⟩).congr fun _ _ => rfl
    have hjet_p_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec4 =>
          S.transverseJet4 (S.hemiNormalChart3 i p.1 (proj23 p.2)) (p.2 1)) Ω₀ :=
      (S.contDiffOn_transverseJet4.comp
        (hnorm_p_cd.prodMk ((coordCLM4 1).contDiff.comp contDiff_snd).contDiffOn)
        fun p hp => ⟨S.unitSphere3_sub_outwardShell3 (hnorm_sph p.1 hp.1 _ (hball_sub hp.2.2)),
          trivial⟩).congr fun _ _ => rfl
    have hΦ_col_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : ℝ × Vec4 => S.Φ_col q.1 q.2) ((Set.univ : Set ℝ) ×ˢ stationaryCylinder4 S.W_col) :=
      contDiffOn_pi.mpr fun μ => S.periodic_collar_flow.flow_smooth μ
    have hang_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec4 => -S.ε_K * S.Ω_rot * p.2 0) Ω₀ :=
      contDiffOn_const.mul ((coordCLM4 0).contDiff.comp contDiff_snd).contDiffOn
    have hfl_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec4 =>
          S.Φ_col (-S.ε_K * S.Ω_rot * p.2 0)
            (S.transverseJet4 (S.hemiNormalChart3 i p.1 (proj23 p.2)) (p.2 1))) Ω₀ :=
      (hΦ_col_joint_cd.comp (hang_cd.prodMk hjet_p_cd)
        fun p hp => ⟨trivial, hWinv_sub
          (hjet_maps_w hp.1 (p.2 1) hp.2.1 (proj23 p.2) hp.2.2)⟩).congr fun _ _ => rfl
    have hsh_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec4 => (S.ε_K * p.2 0) • basisVec4 0) Ω₀ :=
      (contDiffOn_const.mul ((coordCLM4 0).contDiff.comp contDiff_snd).contDiffOn).smul
        contDiffOn_const
    exact (hfl_cd.add hsh_cd).congr fun p _ => stationaryFlow4_eq_add_smul _ _
  have hΦ_joint_maps : ∀ p ∈ Ω₀, Φ_w p.1 p.2 ∈ stationaryCylinder4 W_inv := by
    intro p hp
    have hz_Winv := hjet_maps_w hp.1 (p.2 1) hp.2.1 (proj23 p.2) hp.2.2
    have hsp : spatialProj4 (Φ_w p.1 p.2) =
        spatialProj4 (S.Φ_col (-S.ε_K * S.Ω_rot * p.2 0)
          (S.transverseJet4 (S.hemiNormalChart3 i p.1 (proj23 p.2)) (p.2 1))) := by
      ext m; simp [Φ_w, corotSingle4, stationaryFlow4, spatialProj4]
    change spatialProj4 (Φ_w p.1 p.2) ∈ W_inv
    rw [hsp, S.spatialProj4_Φ_col _ (hWinv_sub hz_Winv)]
    exact hWinv_flow _ _ hz_Winv
  have hJ_joint_cd : ∀ m μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec4 => jacobianMat4 (Φ_w p.1) p.2 m μ) Ω₀ :=
    fun m μ => (pderiv4_snd_eq_fderiv_prod_and_contDiffOn hUcap0_open hUbox_open
      ((coordCLM4 m).contDiff.comp_contDiffOn hΦ_joint_cd) μ).2
  have hh_joint_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec4 => h_w p.1 p.2 μ ν) Ω₀ := by
    intro μ ν
    have hfn : (fun p : Vec3 × Vec4 => h_w p.1 p.2 μ ν) = fun p =>
        ∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 (Φ_w p.1) p.2 m μ * S.g (Φ_w p.1 p.2) m n *
            jacobianMat4 (Φ_w p.1) p.2 n ν := by
      ext p; exact pullbackSym2_4_apply (Φ_w p.1) S.g p.2 μ ν
    rw [hfn]
    exact (ContDiffOn.sum fun m _ => ContDiffOn.sum fun n _ =>
      ((hJ_joint_cd m μ).mul
        (((S.vacuum.smooth m n).comp hΦ_joint_cd
          (fun p hp => S.W_col_sub (hWinv_sub (hΦ_joint_maps p hp)))).congr fun _ _ => rfl)).mul
        (hJ_joint_cd n ν)).congr fun _ _ => rfl
  have hph_joint_cd : ∀ α μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec4 => pderiv4 α (fun z => h_w p.1 z μ ν) p.2) Ω₀ :=
    fun α μ ν => (pderiv4_snd_eq_fderiv_prod_and_contDiffOn hUcap0_open hUbox_open
      (hh_joint_cd μ ν) α).2
  have hSpb_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec4 => S_pb_w p.1 p.2) Ω₀ :=
    (hσ_cd.comp ((contDiff_spatialProj4.comp_contDiffOn hΦ_joint_cd).congr fun _ _ => rfl)
      (fun p hp => hΦ_joint_maps p hp)).congr fun _ _ => rfl
  have hpS_joint_cd : ∀ σ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec3 × Vec4 => pderiv4 σ (S_pb_w p.1) p.2) Ω₀ :=
    fun σ => (pderiv4_snd_eq_fderiv_prod_and_contDiffOn hUcap0_open hUbox_open
      hSpb_joint_cd σ).2
  have hppS_joint_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × Vec4 => pderiv4 μ (pderiv4 ν (S_pb_w p.1)) p.2) Ω₀ :=
    fun μ ν => (pderiv4_snd_eq_fderiv_prod_and_contDiffOn hUcap0_open hUbox_open
      (hpS_joint_cd ν) μ).2
  let Ω_ray0 : Set (Vec3 × ℝ) := U_cap0 ×ˢ Set.Ioo (-r₀) r₀
  have hΩ_ray0_open : IsOpen Ω_ray0 := hUcap0_open.prod isOpen_Ioo
  let emb_ray : Vec3 × ℝ → Vec3 × Vec4 := fun q => (q.1, rayEmbed1 q.2)
  have hemb_ray_cd : ContDiff ℝ (⊤ : ℕ∞) emb_ray :=
    contDiff_fst.prodMk (contDiff_rayEmbed1.comp contDiff_snd)
  have hemb_ray_maps0 : MapsTo emb_ray Ω_ray0 Ω₀ :=
    fun q hq => ⟨hq.1, mem_corotBox4_rayEmbed1 hr₀_pos hq.2⟩
  let h_fam := corotHFam S i
  let dS_fam := corotDSFam S σ_3 i
  let H_fam := corotHessFam S σ_3 i
  let τ_fam := corotTauFam S i
  have hh_fam_cd0 : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (h_fam μ ν) Ω_ray0 := by
    intro μ ν
    exact ((hh_joint_cd μ ν).comp hemb_ray_cd.contDiffOn hemb_ray_maps0).congr fun _ _ => rfl
  have hdS_fam_cd0 : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (dS_fam μ) Ω_ray0 := by
    intro μ
    exact ((hpS_joint_cd μ).comp hemb_ray_cd.contDiffOn hemb_ray_maps0).congr fun _ _ => rfl
  have hJ_fam_cd0 : ∀ m μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Vec3 × ℝ => jacobianMat4 (Φ_w q.1) (rayEmbed1 q.2) m μ) Ω_ray0 := by
    intro m μ
    exact ((hJ_joint_cd m μ).comp hemb_ray_cd.contDiffOn hemb_ray_maps0).congr fun _ _ => rfl
  have hh_det_cd0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 × ℝ => (h_w q.1 (rayEmbed1 q.2)).det) Ω_ray0 :=
    contDiffOn_matrix_det4_gen (M := fun q : Vec3 × ℝ => h_w q.1 (rayEmbed1 q.2)) hh_fam_cd0
  have hJ_det_cd0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 × ℝ => (jacobianMat4 (Φ_w q.1) (rayEmbed1 q.2)).det) Ω_ray0 :=
    contDiffOn_matrix_det4_gen
      (M := fun q : Vec3 × ℝ => jacobianMat4 (Φ_w q.1) (rayEmbed1 q.2)) hJ_fam_cd0
  let Ω_det : Set (Vec3 × ℝ) :=
    {q ∈ Ω_ray0 | (h_w q.1 (rayEmbed1 q.2)).det ≠ 0 ∧
      (jacobianMat4 (Φ_w q.1) (rayEmbed1 q.2)).det ≠ 0}
  have hΩ_det_open : IsOpen Ω_det := by
    have h1 : IsOpen {q ∈ Ω_ray0 | (h_w q.1 (rayEmbed1 q.2)).det ≠ 0} :=
      hh_det_cd0.continuousOn.isOpen_inter_preimage hΩ_ray0_open isOpen_ne
    have h2 : IsOpen {q ∈ Ω_ray0 | (jacobianMat4 (Φ_w q.1) (rayEmbed1 q.2)).det ≠ 0} :=
      hJ_det_cd0.continuousOn.isOpen_inter_preimage hΩ_ray0_open isOpen_ne
    convert h1.inter h2 using 1
    ext q
    exact ⟨fun ⟨hq, hd1, hd2⟩ => ⟨⟨hq, hd1⟩, ⟨hq, hd2⟩⟩,
      fun ⟨⟨hq, hd1⟩, ⟨_, hd2⟩⟩ => ⟨hq, hd1, hd2⟩⟩
  have hzero_det : ∀ w ∈ hemiCap3 i, (w, (0 : ℝ)) ∈ Ω_det := by
    intro w hw_cap
    have hw_U0 : w ∈ U_cap0 := hcap_sub0 hw_cap
    have hw_sph : w ∈ unitSphere3 := hemiCap3_sub_unitSphere3 i hw_cap
    have hjets_w :=
      corotSingle4_jets S hWinv_open hWinv_sub hWinv_flow hσ_cd hσ_flow hσ_H hσ_3_rad
        hr₀_pos (hslice_norm_cd hw_U0)
        (fun x hx => hnorm_sph w hw_U0 x (hball_sub hx))
        (hjet_maps_w hw_U0)
        (hnormMetric_zero w ⟨hw_U0, hw_sph⟩)
    have hh0_eq : h_w w 0 = corotNullNormalMat4 := hjets_w.2.2.2.2.2.2.2.2.2.2.1
    have hJ0_unit : IsUnit (jacobianMat4 (Φ_w w) 0).det := hjets_w.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨⟨hw_U0, neg_lt_zero.mpr hr₀_pos, hr₀_pos⟩, ?_, ?_⟩
    · rw [embed23_zero_eq_rayEmbed1_zero.2, hh0_eq, corotNullNormalMat4_det]; norm_num
    · rw [embed23_zero_eq_rayEmbed1_zero.2]; exact isUnit_iff_ne_zero.mp hJ0_unit
  obtain ⟨U_cap, r₁, hr₁_pos, hr₁_le_r₀, hUcap_open, hcap_sub, hU_sub0, htube_det⟩ :=
    exists_open_tube_around_compact (isCompact_hemiCap3 i) hUcap0_open hcap_sub0
      hr₀_pos hΩ_det_open hzero_det
  let Ω_ray : Set (Vec3 × ℝ) := U_cap ×ˢ Set.Ioo (-r₁) r₁
  have hsub_ray0 : Ω_ray ⊆ Ω_ray0 := fun q hq => (@htube_det q hq).1
  have hemb_ray_maps : MapsTo emb_ray Ω_ray Ω₀ := fun q hq => @hemb_ray_maps0 q (@hsub_ray0 q hq)
  have hh_det_ne : ∀ q ∈ Ω_ray, (h_w q.1 (rayEmbed1 q.2)).det ≠ 0 :=
    fun q hq => (@htube_det q hq).2.1
  have hJ_det_ne : ∀ q ∈ Ω_ray, (jacobianMat4 (Φ_w q.1) (rayEmbed1 q.2)).det ≠ 0 :=
    fun q hq => (@htube_det q hq).2.2
  have hh_fam_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (h_fam μ ν) Ω_ray :=
    fun μ ν => (hh_fam_cd0 μ ν).mono hsub_ray0
  have hdS_fam_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (dS_fam μ) Ω_ray :=
    fun μ => (hdS_fam_cd0 μ).mono hsub_ray0
  have hH_fam_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (H_fam μ ν) Ω_ray := by
    intro μ ν
    have hdd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Vec3 × ℝ => pderiv4 μ (pderiv4 ν (S_pb_w q.1)) (rayEmbed1 q.2)) Ω_ray :=
      ((hppS_joint_cd μ ν).comp hemb_ray_cd.contDiffOn hemb_ray_maps).congr fun _ _ => rfl
    have hinv_cd : ∀ σ ρ : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 × ℝ => (h_w q.1 (rayEmbed1 q.2))⁻¹ σ ρ) Ω_ray :=
      fun σ ρ => contDiffOn_matrix_inv_entry4_gen
        (M := fun q : Vec3 × ℝ => h_w q.1 (rayEmbed1 q.2)) hh_fam_cd hh_det_ne σ ρ
    have hph_ray_cd : ∀ α a b : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : Vec3 × ℝ => pderiv4 α (fun z => h_w q.1 z a b) (rayEmbed1 q.2)) Ω_ray :=
      fun α a b => ((hph_joint_cd α a b).comp hemb_ray_cd.contDiffOn hemb_ray_maps).congr
        fun _ _ => rfl
    have hchris_cd : ∀ σ : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : Vec3 × ℝ => christoffel4 (h_w q.1) (rayEmbed1 q.2) σ μ ν) Ω_ray := fun σ =>
      (contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        (hinv_cd σ ρ).mul (((hph_ray_cd μ ν ρ).add (hph_ray_cd ν μ ρ)).sub
          (hph_ray_cd ρ μ ν)))).congr fun _ _ => rfl
    exact (hdd.sub (ContDiffOn.sum fun σ _ => (hchris_cd σ).mul (hdS_fam_cd σ))).congr
      fun _ _ => rfl
  have hτ_eq_on : ∀ b : Fin 4, ∀ q ∈ Ω_ray,
      τ_fam b q = ∑ m : Fin 4, S.g (Φ_w q.1 (rayEmbed1 q.2)) 0 m *
        jacobianMat4 (Φ_w q.1) (rayEmbed1 q.2) m b := by
    intro b q hq
    have hΦw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Φ_w q.1) U_box :=
      (hΦ_joint_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun y hy => ⟨hU_sub0 hq.1, hy⟩).congr fun _ _ => rfl
    have hΦ_d : DifferentiableAt ℝ (Φ_w q.1) (rayEmbed1 q.2) :=
      ((hΦw_cd.contDiffAt (hUbox_open.mem_nhds
        (mem_corotBox4_rayEmbed1 hr₀_pos
          ⟨by linarith only [hq.2.1, hr₁_le_r₀],
           by linarith only [hq.2.2, hr₁_le_r₀]⟩))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hfd_b : ∀ m : Fin 4,
        fderiv ℝ (Φ_w q.1) (rayEmbed1 q.2) (basisVec4 b) m =
          jacobianMat4 (Φ_w q.1) (rayEmbed1 q.2) m b := by
      intro m
      have hm_hd : HasFDerivAt (fun y => Φ_w q.1 y m)
          ((coordCLM4 m).comp (fderiv ℝ (Φ_w q.1) (rayEmbed1 q.2))) (rayEmbed1 q.2) :=
        (coordCLM4 m).hasFDerivAt.comp (rayEmbed1 q.2) hΦ_d.hasFDerivAt
      simpa [jacobianMat4, pderiv4] using
        (congr_arg (fun L => L (basisVec4 b)) hm_hd.fderiv).symm
    dsimp only [τ_fam, corotTauFam]
    change bilinForm4 (S.g (Φ_w q.1 (rayEmbed1 q.2)))
      (stationaryVec4 (Φ_w q.1 (rayEmbed1 q.2)))
      (fderiv ℝ (Φ_w q.1) (rayEmbed1 q.2) (basisVec4 b)) = _
    unfold bilinForm4 stationaryVec4
    simp [Fin.sum_univ_four, basisVec4, hfd_b]
  have hτ_fam_cd : ∀ b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (τ_fam b) Ω_ray := by
    intro b
    have hg0_ray : ∀ m : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Vec3 × ℝ => S.g (Φ_w q.1 (rayEmbed1 q.2)) 0 m) Ω_ray :=
      fun m => (((S.vacuum.smooth 0 m).comp hΦ_joint_cd
        (fun p hp => S.W_col_sub (hWinv_sub (hΦ_joint_maps p hp)))).comp
          hemb_ray_cd.contDiffOn hemb_ray_maps).congr fun _ _ => rfl
    have hsum_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : Vec3 × ℝ => ∑ m : Fin 4, S.g (Φ_w q.1 (rayEmbed1 q.2)) 0 m *
          jacobianMat4 (Φ_w q.1) (rayEmbed1 q.2) m b) Ω_ray :=
      ContDiffOn.sum fun m _ => (hg0_ray m).mul ((hJ_fam_cd0 m b).mono hsub_ray0)
    exact hsum_cd.congr fun q hq => hτ_eq_on b q hq
  -- Pointwise pullback witness
  have hpb_wit :
      ∀ w ∈ U_cap ∩ unitSphere3, ∀ R ∈ Set.Ioo (-r₁) r₁,
        ∀ v : Vec4, v ≠ 0 →
          dirDeriv4 (fun z => σ_3 (spatialProj4 z)) (S.transverseJet4 w R) v = 0 →
          quadForm4 (S.g (S.transverseJet4 w R)) v = 0 →
          bilinForm4 (S.g (S.transverseJet4 w R)) (stationaryVec4 (S.transverseJet4 w R)) v = 0 →
          0 ≤ covHessian4 S.g (fun z => σ_3 (spatialProj4 z)) (S.transverseJet4 w R) v v →
          ∃ ū : Vec4, ū ≠ 0 ∧
            (∑ μ : Fin 4, ū μ * dS_fam μ (w, R)) = 0 ∧
            (∑ μ : Fin 4, ∑ ν : Fin 4, h_fam μ ν (w, R) * ū μ * ū ν) = 0 ∧
            (∑ b : Fin 4, τ_fam b (w, R) * ū b) = 0 ∧
            0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, H_fam μ ν (w, R) * ū μ * ū ν := by
    intro w ⟨hw_U, hw_sph⟩ R hR v hv_ne hdir0 hnull0 horth0 hhess_nn
    have hq_ray : (w, R) ∈ Ω_ray := ⟨hw_U, hR⟩
    have hw_U0 : w ∈ U_cap0 := hU_sub0 hw_U
    have hR0 : R ∈ Set.Ioo (-r₀) r₀ :=
      ⟨by linarith only [hR.1, hr₁_le_r₀], by linarith only [hR.2, hr₁_le_r₀]⟩
    have hy_box : rayEmbed1 R ∈ U_box := mem_corotBox4_rayEmbed1 hr₀_pos hR0
    have hΦ_ray_eq : Φ_w w (rayEmbed1 R) = S.transverseJet4 w R := by
      dsimp only [Φ_w, corotSingle4]
      have hc0 : (rayEmbed1 R) 0 = 0 := rfl
      have hc1 : (rayEmbed1 R) 1 = R := rfl
      rw [hc0, hc1, proj23_rayEmbed1, hnorm_zero w ⟨hw_U0, hw_sph⟩, mul_zero, mul_zero]
      have hz_col : S.transverseJet4 w R ∈ stationaryCylinder4 S.W_col :=
        hWinv_sub (hjet_all w hw_sph R (hIoo_sub hR0))
      rw [S.periodic_collar_flow.flow_zero _ hz_col]
      rw [stationaryFlow4_eq_add_smul, zero_smul, add_zero]
    let J : Matrix (Fin 4) (Fin 4) ℝ := jacobianMat4 (Φ_w w) (rayEmbed1 R)
    have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr (hJ_det_ne (w, R) hq_ray)
    let ū : Vec4 := fun a => ∑ m : Fin 4, J⁻¹ a m * v m
    have hJ_mul : (fun m : Fin 4 => ∑ a : Fin 4, J m a * ū a) = v := by
      have hmul := Matrix.mul_nonsing_inv J hJ_unit
      ext m
      have hentry : ∀ k : Fin 4, (∑ a : Fin 4, J m a * J⁻¹ a k) = if m = k then 1 else 0 :=
        fun k => by
          have := congr_fun (congr_fun hmul m) k
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
      dsimp only [ū]
      calc
        (∑ a : Fin 4, J m a * ∑ k : Fin 4, J⁻¹ a k * v k)
            = ∑ k : Fin 4, (∑ a : Fin 4, J m a * J⁻¹ a k) * v k := by
              simp only [Fin.sum_univ_four]; ring
        _ = v m := by
              simp_rw [hentry]; fin_cases m <;> simp
    have hū_ne : ū ≠ 0 := by
      intro h0
      apply hv_ne
      rw [← hJ_mul, h0]
      ext m; simp
    have hΦw_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Φ_w w) U_box :=
      (hΦ_joint_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun y hy => ⟨hw_U0, hy⟩).congr fun _ _ => rfl
    have hΦw_maps : MapsTo (Φ_w w) U_box (stationaryCylinder4 W_inv) :=
      fun y hy => hΦ_joint_maps (w, y) ⟨hw_U0, hy⟩
    let σ_fn : Vec4 → ℝ := fun z => σ_3 (spatialProj4 z)
    have hσ_fn_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_fn (stationaryCylinder4 W_inv) :=
      (hσ_cd.comp contDiff_spatialProj4.contDiffOn fun _ hz => hz).congr fun _ _ => rfl
    have hΦ_d : DifferentiableAt ℝ (Φ_w w) (rayEmbed1 R) :=
      ((hΦw_cd.contDiffAt (hUbox_open.mem_nhds hy_box)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hσ_d : DifferentiableAt ℝ σ_fn (Φ_w w (rayEmbed1 R)) :=
      ((hσ_fn_cd.contDiffAt
        ((isOpen_stationaryCylinder4 hWinv_open).mem_nhds (hΦw_maps hy_box))).of_le
        (by simp)).differentiableAt one_ne_zero
    refine ⟨ū, hū_ne, ?_, ?_, ?_, ?_⟩
    · have hd := dirDeriv4_pullback hσ_d hΦ_d ū
      change dirDeriv4 (S_pb_w w) (rayEmbed1 R) ū =
        dirDeriv4 σ_fn (Φ_w w (rayEmbed1 R)) (fun k => ∑ a : Fin 4, J k a * ū a) at hd
      rw [hJ_mul, hΦ_ray_eq, hdir0] at hd
      unfold dirDeriv4 at hd
      exact hd
    · have hqf := quadForm4_pullbackSym2_4 (Φ_w w) S.g (rayEmbed1 R) ū
      change quadForm4 (h_w w (rayEmbed1 R)) ū =
        quadForm4 (S.g (Φ_w w (rayEmbed1 R))) (fun k => ∑ a : Fin 4, J k a * ū a) at hqf
      rw [hJ_mul, hΦ_ray_eq, hnull0] at hqf
      unfold quadForm4 bilinForm4 at hqf
      simpa only [h_fam, corotHFam, mul_assoc, mul_left_comm, mul_comm] using hqf
    · have hτ_sum : (∑ b : Fin 4, τ_fam b (w, R) * ū b) =
          bilinForm4 (S.g (S.transverseJet4 w R))
            (stationaryVec4 (S.transverseJet4 w R)) v := by
        simp_rw [hτ_eq_on _ (w, R) hq_ray, hΦ_ray_eq]
        calc
          (∑ b : Fin 4, (∑ m : Fin 4, S.g (S.transverseJet4 w R) 0 m * J m b) * ū b)
              = ∑ m : Fin 4, S.g (S.transverseJet4 w R) 0 m * (∑ b : Fin 4, J m b * ū b) := by
                simp only [Fin.sum_univ_four]; ring
          _ = ∑ m : Fin 4, S.g (S.transverseJet4 w R) 0 m * v m := by
                have hm : ∀ m : Fin 4, (∑ b : Fin 4, J m b * ū b) = v m :=
                  fun m => congr_fun hJ_mul m
                simp_rw [hm]
          _ = bilinForm4 (S.g (S.transverseJet4 w R))
                (stationaryVec4 (S.transverseJet4 w R)) v := by
                unfold bilinForm4 stationaryVec4
                simp [Fin.sum_univ_four, basisVec4]
      rw [hτ_sum, horth0]
    · have hz_Ω : Φ_w w (rayEmbed1 R) ∈ stationaryCylinder4 S.Ω₃ :=
        S.W_col_sub (hWinv_sub (hΦw_maps hy_box))
      have hg_unit : IsUnit (S.g (Φ_w w (rayEmbed1 R))).det :=
        isUnit_iff_ne_zero.mpr (ne_of_lt (S.vacuum.lorentzian _ hz_Ω).det_neg)
      have hch := covHessian4_pullback_on
        (U := U_box) (V := stationaryCylinder4 W_inv) (x := rayEmbed1 R)
        hUbox_open (isOpen_stationaryCylinder4 hWinv_open) hΦw_maps
        (hΦw_cd.of_le (by simp))
        (fun p q => ((S.vacuum.smooth p q).mono
          (fun _ hz => S.W_col_sub (hWinv_sub hz))).of_le (by simp))
        (fun z hz => (S.vacuum.lorentzian z (S.W_col_sub (hWinv_sub hz))).symm)
        (hσ_fn_cd.of_le (by simp))
        hy_box hJ_unit hg_unit ū ū
      change covHessian4 (h_w w) (S_pb_w w) (rayEmbed1 R) ū ū =
        covHessian4 S.g σ_fn (Φ_w w (rayEmbed1 R))
          (fun k => ∑ a : Fin 4, J k a * ū a)
          (fun l => ∑ b : Fin 4, J l b * ū b) at hch
      rw [hJ_mul, hΦ_ray_eq] at hch
      unfold covHessian4 at hch hhess_nn
      dsimp only [σ_fn] at hch
      rw [← hch] at hhess_nn
      simpa only [H_fam, corotHessFam, mul_assoc] using hhess_nn
  exact ⟨U_cap, r₁, hr₁_pos, hr₁_le_r₀, hUcap_open, hcap_sub, hU_sub0,
    hh_fam_cd, hdS_fam_cd, hH_fam_cd, hτ_fam_cd, hpb_wit⟩

set_option maxHeartbeats 600000 in
private lemma exists_corot_hemisphere_ray_family (S : RotatingDegenerateVacuumExterior4)
    {U_H y_S : Vec3 → ℝ} {U_tot k : ℝ}
    (hU_tot_pos : 0 < U_tot)
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    (hy_def : ∀ y : Vec3, y_S y = 1 - 2 * U_H y / U_tot)
    (hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ)))
    (hP_sph : ∀ w ∈ unitSphere3,
      S.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2))
    (hBφ_sph : ∀ w ∈ unitSphere3,
      S.horizonTwistAxial3 w = 4 * k * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) ^ 2)
    (hω_sph : ∀ w ∈ unitSphere3, ∀ X_3 : Vec3, (∑ j : Fin 3, w j * X_3 j) = 0 →
      S.horizonTwistForm3 w X_3 =
        -(2 * y_S w / (1 + y_S w ^ 2)) * (fderiv ℝ y_S w X_3) +
        (4 * k / (U_tot * (1 + y_S w ^ 2))) *
          bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3)
    (hA_sph : ∀ w ∈ unitSphere3,
      S.horizonRedshiftCoeff3 w =
        4 * (y_S w ^ 4 + 6 * y_S w ^ 2 - 3) / (U_tot * (1 + y_S w ^ 2) ^ 3))
    {W_inv : Set Vec3} {σ_3 : Vec3 → ℝ}
    (hWinv_open : IsOpen W_inv) (hWinv_sub : W_inv ⊆ S.W_col)
    (hH_sub_Winv : S.horizonSection3 ⊆ W_inv)
    (hWinv_flow : ∀ α : ℝ, ∀ q ∈ W_inv, S.spatialFlow3 α q ∈ W_inv)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    (hσ_flow : ∀ α : ℝ, ∀ q ∈ W_inv, σ_3 (S.spatialFlow3 α q) = σ_3 q)
    (hσ_H : ∀ q ∈ W_inv, q ∈ S.horizonSection3 ↔ σ_3 q = 0)
    (hσ_3_rad : ∀ w ∈ unitSphere3,
      fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) = 1 / (1 + (y_S w) ^ 2))
    (i : Fin 2) :
    Nonempty (CorotHemisphereRayFamily4 S y_S U_tot k σ_3 i) := by
  obtain ⟨U_cap0, ρ_norm, hρ_pos, hUcap0_open, hcap_sub0, hU0_sub_open,
    hnorm_cd, hnorm_sph, _, hnorm_zero, hnorm_fd0, hnormMetric_zero, hpderiv_normMetric_zero⟩ :=
    S.hemiNormalChart3_props i
  have hnhek_jets := S.hemiNormalChart3_nhek_jets hU_tot_pos hU_hd hy_def hy_cd hP_sph i
    hρ_pos hUcap0_open hU0_sub_open hnorm_cd hnorm_sph
    hnorm_zero hnorm_fd0 hnormMetric_zero hpderiv_normMetric_zero
  obtain ⟨r_jet, hr_jet_pos, _, hjet_all⟩ := exists_jet_collar_radius S hWinv_open hH_sub_Winv
  let r₀ : ℝ := min ρ_norm r_jet
  have hr₀_le_ρ : r₀ ≤ ρ_norm := min_le_left _ _
  have hr₀_le_jet : r₀ ≤ r_jet := min_le_right _ _
  have hball_sub : Metric.ball (0 : Vec2) r₀ ⊆ Metric.ball (0 : Vec2) ρ_norm :=
    Metric.ball_subset_ball hr₀_le_ρ
  have hIoo_sub : Set.Ioo (-r₀) r₀ ⊆ Set.Ioo (-r_jet) r_jet := fun _ ht =>
    ⟨by linarith only [ht.1, hr₀_le_jet], by linarith only [ht.2, hr₀_le_jet]⟩
  have hslice_norm_cd : ∀ {w : Vec3}, w ∈ U_cap0 →
      ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiNormalChart3 i w) (Metric.ball 0 r₀) := by
    intro w hw
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : Vec3 × Vec2 => S.hemiNormalChart3 i p.1 p.2) ∘ fun x : Vec2 => (w, x))
      (Metric.ball 0 r₀)
    exact hnorm_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨hw, hball_sub hx⟩
  have hjet_maps_w : ∀ {w : Vec3}, w ∈ U_cap0 →
      ∀ R ∈ Set.Ioo (-r₀) r₀, ∀ x ∈ Metric.ball 0 r₀,
        S.transverseJet4 (S.hemiNormalChart3 i w x) R ∈ stationaryCylinder4 W_inv :=
    fun hw R hR x hx => hjet_all _ (hnorm_sph _ hw x (hball_sub hx)) R (hIoo_sub hR)
  obtain ⟨U_cap, r₁, hr₁_pos, hr₁_le_r₀, hUcap_open, hcap_sub, hU_sub0,
    hh_fam_cd, hdS_fam_cd, hH_fam_cd, hτ_fam_cd, hpb_wit⟩ :=
    corot_hemisphere_ray_family_smooth_and_witness S hWinv_open hWinv_sub hH_sub_Winv
      hWinv_flow hσ_cd hσ_flow hσ_H hσ_3_rad i hρ_pos hUcap0_open hcap_sub0
      hnorm_cd hnorm_sph hnorm_zero hnormMetric_zero hr_jet_pos hjet_all
  let Φ_w : Vec3 → Vec4 → Vec4 := fun w y => corotSingle4 S (S.hemiNormalChart3 i w) y
  let h_w : Vec3 → Sym2Field4 := fun w => pullbackSym2_4 (Φ_w w) S.g
  let S_pb_w : Vec3 → Vec4 → ℝ := fun w y => σ_3 (spatialProj4 (Φ_w w y))
  let h_fam := corotHFam S i
  let dS_fam := corotDSFam S σ_3 i
  let H_fam := corotHessFam S σ_3 i
  let τ_fam := corotTauFam S i
  -- Pointwise `R = 0` jet bundle across `U_cap ∩ unitSphere3`
  have hall_jets : ∀ w ∈ U_cap ∩ unitSphere3,
      ((∀ R ∈ Set.Ioo (-r₁) r₁,
          h_fam 0 0 (w, R) = killingNorm4 S.orientedGen4 S.g (S.transverseJet4 w R)) ∧
        (∀ R ∈ Set.Ioo (-r₁) r₁,
          τ_fam 0 (w, R) =
            bilinForm4 (S.g (S.transverseJet4 w R))
              (stationaryVec4 (S.transverseJet4 w R))
              (S.orientedGen4 (S.transverseJet4 w R))) ∧
        ((S.hemiNormalZ2 i 0 w 0) ^ 2 + (S.hemiNormalZ2 i 1 w 0) ^ 2 =
          U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2)) ∧
        (∀ R ∈ Set.Ioo (-r₁) r₁, dS_fam 0 (w, R) = 0) ∧
        (∀ μ ν : Fin 4, ∀ R ∈ Set.Ioo (-r₁) r₁, h_fam μ ν (w, R) = h_fam ν μ (w, R)) ∧
        (∀ μ ν : Fin 4, ∀ R ∈ Set.Ioo (-r₁) r₁, H_fam μ ν (w, R) = H_fam ν μ (w, R)) ∧
        dS_fam 1 (w, 0) = nhekS1 (y_S w) ∧
        dS_fam 2 (w, 0) = 0 ∧
        rDeriv31 (dS_fam 2) (w, 0) = nhekS1_0 U_tot (y_S w) (S.hemiNormalZ2 i 1 w 0) ∧
        dS_fam 3 (w, 0) = 0 ∧
        rDeriv31 (dS_fam 3) (w, 0) = nhekS1_1 U_tot (y_S w) (S.hemiNormalZ2 i 0 w 0)) ∧
      ((∀ μ ν : Fin 4, h_fam μ ν (w, 0) = corotNullNormalMat4 μ ν) ∧
        rDeriv31 (h_fam 0 0) (w, 0) = 0 ∧
        (1 / 2 : ℝ) * rDeriv31 (rDeriv31 (h_fam 0 0)) (w, 0) = -nhekA0 U_tot (y_S w) ∧
        rDeriv31 (h_fam 0 2) (w, 0) =
          nhekOm0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) ∧
        rDeriv31 (h_fam 0 3) (w, 0) =
          nhekOm1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) ∧
        τ_fam 0 (w, 0) = 0 ∧
        rDeriv31 (τ_fam 0) (w, 0) = S.Ω_rot * (4 * k * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) ^ 2) ∧
        τ_fam 1 (w, 0) = S.ε_K ∧
        τ_fam 2 (w, 0) = S.Ω_rot * S.hemiNormalZ2 i 0 w 0 ∧
        τ_fam 3 (w, 0) = S.Ω_rot * S.hemiNormalZ2 i 1 w 0) ∧
      (H_fam 0 0 (w, 0) = 0 ∧
        rDeriv31 (H_fam 0 0) (w, 0) = 0 ∧
        rDeriv31 (rDeriv31 (H_fam 0 0)) (w, 0) = 0 ∧
        (1 / 6 : ℝ) * rDeriv31 (rDeriv31 (rDeriv31 (H_fam 0 0))) (w, 0) =
          nhekH00_3 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) ∧
        H_fam 0 1 (w, 0) = 0 ∧
        rDeriv31 (H_fam 0 1) (w, 0) =
          nhekH01_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) ∧
        H_fam 0 2 (w, 0) = 0 ∧
        rDeriv31 (H_fam 0 2) (w, 0) = 0 ∧
        (1 / 2 : ℝ) * rDeriv31 (rDeriv31 (H_fam 0 2)) (w, 0) =
          nhekH02_2 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) ∧
        H_fam 0 3 (w, 0) = 0) ∧
      (rDeriv31 (H_fam 0 3) (w, 0) = 0 ∧
        (1 / 2 : ℝ) * rDeriv31 (rDeriv31 (H_fam 0 3)) (w, 0) =
          nhekH03_2 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) ∧
        H_fam 1 2 (w, 0) =
          nhekH12_0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) ∧
        H_fam 1 3 (w, 0) =
          nhekH13_0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) ∧
        H_fam 2 2 (w, 0) = 0 ∧
        rDeriv31 (H_fam 2 2) (w, 0) =
          nhekH22_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) ∧
        H_fam 2 3 (w, 0) = 0 ∧
        rDeriv31 (H_fam 2 3) (w, 0) =
          nhekH23_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) ∧
        H_fam 3 3 (w, 0) = 0 ∧
        rDeriv31 (H_fam 3 3) (w, 0) =
          nhekH33_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0)) := by
    intro w ⟨hw_U, hw_sph⟩
    have hw_U0 : w ∈ U_cap0 := hU_sub0 hw_U
    have hw_inter : w ∈ U_cap0 ∩ unitSphere3 := ⟨hw_U0, hw_sph⟩
    let W_n : Vec2 → Vec3 := S.hemiNormalChart3 i w
    have hWn0 : W_n 0 = w := hnorm_zero w hw_inter
    have hWn_cd1 : ContDiffOn ℝ (⊤ : ℕ∞) W_n (Metric.ball 0 r₁) :=
      (hslice_norm_cd hw_U0).mono (Metric.ball_subset_ball hr₁_le_r₀)
    have hWn_sph1 : ∀ x ∈ Metric.ball 0 r₁, W_n x ∈ unitSphere3 :=
      fun x hx => hnorm_sph w hw_U0 x (hball_sub (Metric.ball_subset_ball hr₁_le_r₀ hx))
    have hjet_maps1 : ∀ R ∈ Set.Ioo (-r₁) r₁, ∀ x ∈ Metric.ball 0 r₁,
        S.transverseJet4 (W_n x) R ∈ stationaryCylinder4 W_inv :=
      fun R hR x hx => hjet_maps_w hw_U0 R
        ⟨by linarith only [hR.1, hr₁_le_r₀], by linarith only [hR.2, hr₁_le_r₀]⟩
        x (Metric.ball_subset_ball hr₁_le_r₀ hx)
    have hmetric0_w := hnormMetric_zero w hw_inter
    have hdmetric0_w := hpderiv_normMetric_zero w hw_inter
    have hj1 := corotSingle4_jets S hWinv_open hWinv_sub hWinv_flow hσ_cd hσ_flow hσ_H hσ_3_rad
      hr₁_pos hWn_cd1 hWn_sph1 hjet_maps1 hmetric0_w
    have hj2 := corotSingle4_hessian_r_jets S hWinv_open hWinv_sub hWinv_flow hσ_cd hσ_flow
      hσ_H hσ_3_rad hr₁_pos hWn_cd1 hWn_sph1 hjet_maps1 hmetric0_w hdmetric0_w
    have hnj := hnhek_jets w hw_inter
    let Y : Vec2 → ℝ := fun x => y_S (W_n x)
    have h0_B1 : (0 : Vec2) ∈ Metric.ball (0 : Vec2) r₁ := Metric.mem_ball_self hr₁_pos
    have hY0_eq : Y 0 = y_S w := by dsimp only [Y]; rw [hWn0]
    have hY_cd1 : ContDiffOn ℝ (⊤ : ℕ∞) Y (Metric.ball 0 r₁) := by
      refine hy_cd.comp hWn_cd1 fun x hx => ?_
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (W_n x)
      have h1 : euclidNormSq3 (W_n x) = 1 := hWn_sph1 x hx
      rw [h1]; norm_num
    have hs1_j := nhek_s1_jets2 hr₁_pos hY_cd1
    have hA_j := nhek_A_jets2 hr₁_pos hU_tot_pos hY_cd1
    have hZ_cd1 : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (S.hemiNormalZ2 i a w) (Metric.ball 0 r₁) := by
      intro a
      unfold hemiNormalZ2 bilinForm3
      have hfdW_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => fderiv ℝ W_n x (basisVec2 a)) (Metric.ball 0 r₁) :=
        (ContinuousLinearMap.apply ℝ Vec3 (basisVec2 a)).contDiff.comp_contDiffOn
          (hWn_cd1.fderiv_of_isOpen Metric.isOpen_ball (by simp))
      exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
        ((((coordCLM3 p).contDiff.comp_contDiffOn S.contDiffOn_sphereGen3).comp hWn_cd1
          fun x hx => S.unitSphere3_sub_sphereShell3 (hWn_sph1 x hx)).mul
          ((S.contDiffOn_sphereMetric3 p q).comp hWn_cd1
            fun x hx => S.unitSphere3_sub_sphereShell3 (hWn_sph1 x hx))).mul
          ((coordCLM3 q).contDiff.comp_contDiffOn hfdW_cd)
    have hpY_cd1 : ∀ a : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv2 a Y) (Metric.ball 0 r₁) :=
      fun a => contDiffOn_pderiv2_top a Metric.isOpen_ball hY_cd1
    have hom_j : ∀ a : Fin 2, _ :=
      fun a => nhek_om_jets2 (k := k) hr₁_pos hU_tot_pos hY_cd1 (hpY_cd1 a) (hZ_cd1 a)
    let S1_fn : Vec2 → ℝ := fun x => 1 / (1 + Y x ^ 2)
    let A_fn : Vec2 → ℝ := fun x => S.horizonRedshiftCoeff3 (W_n x)
    let A_nhek : Vec2 → ℝ := fun x =>
      4 * (Y x ^ 4 + 6 * Y x ^ 2 - 3) / (U_tot * (1 + Y x ^ 2) ^ 3)
    have hA_ev : A_fn =ᶠ[nhds (0 : Vec2)] A_nhek := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B1] with x hx
      exact hA_sph (W_n x) (hWn_sph1 x hx)
    have hS1_0_eq : S1_fn 0 = nhekS1 (y_S w) := by dsimp only [S1_fn, nhekS1]; rw [hY0_eq]
    have hA0_eq : A_fn 0 = nhekA0 U_tot (y_S w) := by
      dsimp only [A_fn, nhekA0]; rw [hWn0, hA_sph w hw_sph]
    have hpA_eq : ∀ a : Fin 2, pderiv2 a A_fn 0 = pderiv2 a A_nhek 0 := by
      intro a
      change (fderiv ℝ A_fn 0) (basisVec2 a) = (fderiv ℝ A_nhek 0) (basisVec2 a)
      rw [hA_ev.fderiv_eq]
    let om_fn : Fin 2 → Vec2 → ℝ := fun a x =>
      S.horizonTwistForm3 (W_n x) (fderiv ℝ W_n x (basisVec2 a))
    let om_nhek : Fin 2 → Vec2 → ℝ := fun a x =>
      -(2 * Y x / (1 + Y x ^ 2)) * pderiv2 a Y x +
        (4 * k / (U_tot * (1 + Y x ^ 2))) * S.hemiNormalZ2 i a w x
    have hom_ev : ∀ a : Fin 2, om_fn a =ᶠ[nhds (0 : Vec2)] om_nhek a := by
      intro a
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B1] with x hx
      have horth_x : (∑ j : Fin 3, W_n x j * fderiv ℝ W_n x (basisVec2 a) j) = 0 :=
        fderiv_sphereChart2_orth_self hWn_cd1 hWn_sph1 hx a
      dsimp only [om_fn, om_nhek]
      rw [hω_sph (W_n x) (hWn_sph1 x hx) _ horth_x]
      have hWx_ext : W_n x ∈ exteriorBall3 (1 / 2 : ℝ) := by
        change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 (W_n x)
        have h1 : euclidNormSq3 (W_n x) = 1 := hWn_sph1 x hx
        rw [h1]; norm_num
      have hy_d : DifferentiableAt ℝ y_S (W_n x) :=
        ((hy_cd.contDiffAt ((isOpen_exteriorBall3 _).mem_nhds hWx_ext)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hW_d : DifferentiableAt ℝ W_n x :=
        ((hWn_cd1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hch : pderiv2 a Y x = fderiv ℝ y_S (W_n x) (fderiv ℝ W_n x (basisVec2 a)) := by
        unfold pderiv2
        change (fderiv ℝ (y_S ∘ W_n) x) (basisVec2 a) = _
        rw [(hy_d.hasFDerivAt.comp x hW_d.hasFDerivAt).fderiv]
        rfl
      rw [hch]
      rfl
    have hom0_val : ∀ a : Fin 2, om_fn a 0 = om_nhek a 0 :=
      fun a => (hom_ev a).self_of_nhds
    have hpom_eq : ∀ a b : Fin 2, pderiv2 b (om_fn a) 0 = pderiv2 b (om_nhek a) 0 := by
      intro a b
      change (fderiv ℝ (om_fn a) 0) (basisVec2 b) = (fderiv ℝ (om_nhek a) 0) (basisVec2 b)
      rw [(hom_ev a).fderiv_eq]
    have hPz := hnj.1
    have hYx0 : pderiv2 0 Y 0 = nhekYx0 U_tot (S.hemiNormalZ2 i 1 w 0) := hnj.2.1
    have hYx1 : pderiv2 1 Y 0 = nhekYx1 U_tot (S.hemiNormalZ2 i 0 w 0) := hnj.2.2.1
    have hZ0x0 := hnj.2.2.2.1
    have hZ1x1 := hnj.2.2.2.2.1
    have hZ1x0 : pderiv2 0 (S.hemiNormalZ2 i 1 w) 0 = nhekZ1x0 (y_S w) := hnj.2.2.2.2.2.1
    have hZ0x1 : pderiv2 1 (S.hemiNormalZ2 i 0 w) 0 = nhekZ0x1 (y_S w) := hnj.2.2.2.2.2.2.1
    have hYxx := hnj.2.2.2.2.2.2.2
    have hYx00 : pderiv2 0 (pderiv2 0 Y) 0 = nhekYxx U_tot (y_S w) := by simpa [nhekYxx] using hYxx 0 0
    have hYx01 : pderiv2 0 (pderiv2 1 Y) 0 = 0 := by simpa using hYxx 0 1
    have hYx10 : pderiv2 1 (pderiv2 0 Y) 0 = 0 := by simpa using hYxx 1 0
    have hYx11 : pderiv2 1 (pderiv2 1 Y) 0 = nhekYxx U_tot (y_S w) := by simpa [nhekYxx] using hYxx 1 1
    have hs1_0_val : pderiv2 0 S1_fn 0 = nhekS1_0 U_tot (y_S w) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hs1_j.2.1 0; change pderiv2 0 S1_fn 0 = _ at h
      rw [h, hY0_eq, hYx0]; rfl
    have hs1_1_val : pderiv2 1 S1_fn 0 = nhekS1_1 U_tot (y_S w) (S.hemiNormalZ2 i 0 w 0) := by
      have h := hs1_j.2.1 1; change pderiv2 1 S1_fn 0 = _ at h
      rw [h, hY0_eq, hYx1]; rfl
    have hs1_00_val : pderiv2 0 (pderiv2 0 S1_fn) 0 =
        nhekS1_00 U_tot (y_S w) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hs1_j.2.2 0 0; change pderiv2 0 (pderiv2 0 S1_fn) 0 = _ at h
      rw [h, hY0_eq, hYx0, hYx00]; rfl
    have hs1_01_val : pderiv2 0 (pderiv2 1 S1_fn) 0 =
        nhekS1_01 U_tot (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hs1_j.2.2 0 1; change pderiv2 0 (pderiv2 1 S1_fn) 0 = _ at h
      rw [h, hY0_eq, hYx0, hYx1, hYx01, mul_zero, sub_zero]; rfl
    have hs1_11_val : pderiv2 1 (pderiv2 1 S1_fn) 0 =
        nhekS1_11 U_tot (y_S w) (S.hemiNormalZ2 i 0 w 0) := by
      have h := hs1_j.2.2 1 1; change pderiv2 1 (pderiv2 1 S1_fn) 0 = _ at h
      rw [h, hY0_eq, hYx1, hYx11]; rfl
    have hA_0_val : pderiv2 0 A_fn 0 = nhekA_0 U_tot (y_S w) (S.hemiNormalZ2 i 1 w 0) := by
      rw [hpA_eq 0]; have h := hA_j 0; change pderiv2 0 A_nhek 0 = _ at h
      rw [h, hY0_eq, hYx0]; rfl
    have hA_1_val : pderiv2 1 A_fn 0 = nhekA_1 U_tot (y_S w) (S.hemiNormalZ2 i 0 w 0) := by
      rw [hpA_eq 1]; have h := hA_j 1; change pderiv2 1 A_nhek 0 = _ at h
      rw [h, hY0_eq, hYx1]; rfl
    have hom0_0_eq : om_fn 0 0 =
        nhekOm0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      rw [hom0_val 0]; dsimp only [om_nhek, nhekOm0]; rw [hY0_eq, hYx0]
    have hom1_0_eq : om_fn 1 0 =
        nhekOm1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      rw [hom0_val 1]; dsimp only [om_nhek, nhekOm1]; rw [hY0_eq, hYx1]
    have hom0_x0 : pderiv2 0 (om_fn 0) 0 =
        nhekOm0_0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      rw [hpom_eq 0 0]; have h := hom_j 0 0; change pderiv2 0 (om_nhek 0) 0 = _ at h
      rw [h, hY0_eq, hYx0, hYx00, hZ0x0, mul_zero, add_zero]; rfl
    have hom0_x1 : pderiv2 1 (om_fn 0) 0 =
        nhekOm0_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      rw [hpom_eq 0 1]; have h := hom_j 0 1; change pderiv2 1 (om_nhek 0) 0 = _ at h
      rw [h, hY0_eq, hYx1, hYx0, hYx10, hZ0x1]; unfold nhekOm0_1; ring
    have hom1_x0 : pderiv2 0 (om_fn 1) 0 =
        nhekOm1_0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      rw [hpom_eq 1 0]; have h := hom_j 1 0; change pderiv2 0 (om_nhek 1) 0 = _ at h
      rw [h, hY0_eq, hYx0, hYx1, hYx01, hZ1x0]; unfold nhekOm1_0; ring
    have hom1_x1 : pderiv2 1 (om_fn 1) 0 =
        nhekOm1_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      rw [hpom_eq 1 1]; have h := hom_j 1 1; change pderiv2 1 (om_nhek 1) 0 = _ at h
      rw [h, hY0_eq, hYx1, hYx11, hZ1x1, mul_zero, add_zero]; rfl
    have hh_symm1 : ∀ y ∈ corotBox4 r₁, (h_w w y).IsSymm := hj1.2.2.2.2.1
    have hp0_zero1 := hj1.2.2.2.2.2.2.2.2.1
    have hslice1 := hj1.2.2.2.2.2.2.2.2.2.1 0 h0_B1
    have hh0_eq1 : h_w w 0 = corotNullNormalMat4 := hj1.2.2.2.2.2.2.2.2.2.2.1
    have hτ1 := hj1.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hmix_S1 := corotBox4_mixed_pderiv_zero hr₁_pos hj1.2.2.2.1
    have h0_I1 : (0 : ℝ) ∈ Set.Ioo (-r₁) r₁ := ⟨neg_lt_zero.mpr hr₁_pos, hr₁_pos⟩
    have hray_eval1 : ∀ {G : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) G (corotBox4 r₁) →
        deriv (fun R => G (rayEmbed1 R)) 0 = pderiv4 1 G 0 := by
      intro G hG
      have h1 := deriv_comp_rayEmbed1 (R := 0)
        (((hG.contDiffAt ((isOpen_corotBox4 r₁).mem_nhds
          (mem_corotBox4_rayEmbed1 hr₁_pos h0_I1))).of_le (by simp)).differentiableAt one_ne_zero)
      rwa [embed23_zero_eq_rayEmbed1_zero.2] at h1
    have hH_sym_R : ∀ μ ν : Fin 4, ∀ R ∈ Set.Ioo (-r₁) r₁,
        H_fam μ ν (w, R) = H_fam ν μ (w, R) := by
      intro μ ν R hR
      have hy1 : rayEmbed1 R ∈ corotBox4 r₁ := mem_corotBox4_rayEmbed1 hr₁_pos hR
      have hcd2 : ContDiffAt ℝ 2 (S_pb_w w) (rayEmbed1 R) :=
        (hj1.2.2.2.1.contDiffAt ((isOpen_corotBox4 r₁).mem_nhds hy1)).of_le (by simp)
      have hsym_ev : (fun z => h_w w z μ ν) =ᶠ[nhds (rayEmbed1 R)] (fun z => h_w w z ν μ) := by
        filter_upwards [(isOpen_corotBox4 r₁).mem_nhds hy1] with z hz
        exact congr_fun (congr_fun (hh_symm1 z hz) ν) μ
      have hchris_sym : ∀ σ : Fin 4,
          christoffel4 (h_w w) (rayEmbed1 R) σ μ ν =
            christoffel4 (h_w w) (rayEmbed1 R) σ ν μ := by
        intro σ; unfold christoffel4
        congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [pderiv4_eq_of_eventuallyEq hsym_ev ρ]; ring
      have hsum_sym :
          (∑ σ : Fin 4, christoffel4 (h_w w) (rayEmbed1 R) σ μ ν *
            pderiv4 σ (S_pb_w w) (rayEmbed1 R)) =
          ∑ σ : Fin 4, christoffel4 (h_w w) (rayEmbed1 R) σ ν μ *
            pderiv4 σ (S_pb_w w) (rayEmbed1 R) :=
        Finset.sum_congr rfl fun σ _ => by rw [hchris_sym σ]
      change pderiv4 μ (pderiv4 ν (S_pb_w w)) (rayEmbed1 R) -
          (∑ σ : Fin 4, christoffel4 (h_w w) (rayEmbed1 R) σ μ ν *
            pderiv4 σ (S_pb_w w) (rayEmbed1 R)) =
        pderiv4 ν (pderiv4 μ (S_pb_w w)) (rayEmbed1 R) -
          (∑ σ : Fin 4, christoffel4 (h_w w) (rayEmbed1 R) σ ν μ *
            pderiv4 σ (S_pb_w w) (rayEmbed1 R))
      rw [pderiv4_comm μ ν hcd2, hsum_sym]
    have hh_sym_R : ∀ μ ν : Fin 4, ∀ R ∈ Set.Ioo (-r₁) r₁,
        h_fam μ ν (w, R) = h_fam ν μ (w, R) := by
      intro μ ν R hR
      exact congr_fun (congr_fun (hh_symm1 _ (mem_corotBox4_rayEmbed1 hr₁_pos hR)) ν) μ
    have hdS0_R : ∀ R ∈ Set.Ioo (-r₁) r₁, dS_fam 0 (w, R) = 0 :=
      fun R hR => (hp0_zero1 _ (mem_corotBox4_rayEmbed1 hr₁_pos hR)).2
    have hdS1_0 : dS_fam 1 (w, 0) = nhekS1 (y_S w) := by
      dsimp only [dS_fam, corotDSFam, nhekS1]
      rw [embed23_zero_eq_rayEmbed1_zero.2, ← embed23_zero_eq_rayEmbed1_zero.1]
      have h := hslice1.2.2.2.2.2.2.2.2.2.2
      rwa [hWn0] at h
    have hSpb_emb_ev0 : (fun x => S_pb_w w (embed23 x)) =ᶠ[nhds (0 : Vec2)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B1] with x hx
      exact (hj1.2.2.2.2.2.2.2.2.2.1 x hx).2.2.2.2.2.2.2.2.2.1
    have hdS1_emb_ev : (fun x => pderiv4 1 (S_pb_w w) (embed23 x)) =ᶠ[nhds (0 : Vec2)] S1_fn := by
      filter_upwards [Metric.isOpen_ball.mem_nhds h0_B1] with x hx
      exact (hj1.2.2.2.2.2.2.2.2.2.1 x hx).2.2.2.2.2.2.2.2.2.2
    have hdS2_0 : dS_fam 2 (w, 0) = 0 := by
      change pderiv4 2 (S_pb_w w) (rayEmbed1 0) = 0
      rw [embed23_zero_eq_rayEmbed1_zero.2]
      have h := hmix_S1.1 0
      rw [show fin2To4 0 = 2 from rfl] at h
      change pderiv4 2 (S_pb_w w) 0 = pderiv2 0 (fun x => S_pb_w w (embed23 x)) 0 at h
      rw [h]; unfold pderiv2; rw [hSpb_emb_ev0.fderiv_eq]; simp
    have hdS3_0 : dS_fam 3 (w, 0) = 0 := by
      change pderiv4 3 (S_pb_w w) (rayEmbed1 0) = 0
      rw [embed23_zero_eq_rayEmbed1_zero.2]
      have h := hmix_S1.1 1
      rw [show fin2To4 1 = 3 from rfl] at h
      change pderiv4 3 (S_pb_w w) 0 = pderiv2 1 (fun x => S_pb_w w (embed23 x)) 0 at h
      rw [h]; unfold pderiv2; rw [hSpb_emb_ev0.fderiv_eq]; simp
    have hdr_dS2_0 : rDeriv31 (dS_fam 2) (w, 0) = nhekS1_0 U_tot (y_S w) (S.hemiNormalZ2 i 1 w 0) := by
      rw [← hs1_0_val]
      change deriv (fun R => pderiv4 2 (S_pb_w w) (rayEmbed1 R)) 0 = _
      have h := hmix_S1.2.2.1 0
      rw [show fin2To4 0 = 2 from rfl] at h
      change deriv (fun R => pderiv4 2 (S_pb_w w) (rayEmbed1 R)) 0 =
        pderiv2 0 (fun x => pderiv4 1 (S_pb_w w) (embed23 x)) 0 at h
      rw [h]; unfold pderiv2; rw [hdS1_emb_ev.fderiv_eq]
    have hdr_dS3_0 : rDeriv31 (dS_fam 3) (w, 0) = nhekS1_1 U_tot (y_S w) (S.hemiNormalZ2 i 0 w 0) := by
      rw [← hs1_1_val]
      change deriv (fun R => pderiv4 3 (S_pb_w w) (rayEmbed1 R)) 0 = _
      have h := hmix_S1.2.2.1 1
      rw [show fin2To4 1 = 3 from rfl] at h
      change deriv (fun R => pderiv4 3 (S_pb_w w) (rayEmbed1 R)) 0 =
        pderiv2 1 (fun x => pderiv4 1 (S_pb_w w) (embed23 x)) 0 at h
      rw [h]; unfold pderiv2; rw [hdS1_emb_ev.fderiv_eq]
    have hh0_fam : ∀ μ ν : Fin 4, h_fam μ ν (w, 0) = corotNullNormalMat4 μ ν := by
      intro μ ν
      change h_w w (rayEmbed1 0) μ ν = corotNullNormalMat4 μ ν
      rw [embed23_zero_eq_rayEmbed1_zero.2, hh0_eq1]
    have hdr_h00_0 : rDeriv31 (h_fam 0 0) (w, 0) = 0 := by
      change deriv (fun R => h_w w (rayEmbed1 R) 0 0) 0 = 0
      rw [hray_eval1 (hj1.2.2.1 0 0), ← embed23_zero_eq_rayEmbed1_zero.1]
      exact hslice1.2.2.2.2.2.2.1
    have hddr_h00_0 : (1 / 2 : ℝ) * rDeriv31 (rDeriv31 (h_fam 0 0)) (w, 0) = -nhekA0 U_tot (y_S w) := by
      rw [← hA0_eq]
      change (1 / 2 : ℝ) * deriv (deriv (fun R => h_w w (rayEmbed1 R) 0 0)) 0 = -A_fn 0
      have hev : deriv (fun R => h_w w (rayEmbed1 R) 0 0) =ᶠ[nhds 0]
          fun R => pderiv4 1 (fun z => h_w w z 0 0) (rayEmbed1 R) := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_I1] with R hR
        exact deriv_comp_rayEmbed1
          ((((hj1.2.2.1 0 0).contDiffAt
            ((isOpen_corotBox4 r₁).mem_nhds (mem_corotBox4_rayEmbed1 hr₁_pos hR))).of_le
            (by simp)).differentiableAt one_ne_zero)
      rw [hev.deriv_eq, hray_eval1 (contDiffOn_pderiv4_top 1 (isOpen_corotBox4 r₁) (hj1.2.2.1 0 0)),
          ← embed23_zero_eq_rayEmbed1_zero.1, hslice1.2.2.2.2.2.2.2.1]
      dsimp only [A_fn]; ring
    have hdr_h02_0 : rDeriv31 (h_fam 0 2) (w, 0) =
        nhekOm0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      rw [← hom0_0_eq]
      change deriv (fun R => h_w w (rayEmbed1 R) 0 2) 0 = om_fn 0 0
      rw [hray_eval1 (hj1.2.2.1 0 2), ← embed23_zero_eq_rayEmbed1_zero.1]
      simpa [fin2To4] using hslice1.2.2.2.2.2.2.2.2.1 0
    have hdr_h03_0 : rDeriv31 (h_fam 0 3) (w, 0) =
        nhekOm1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      rw [← hom1_0_eq]
      change deriv (fun R => h_w w (rayEmbed1 R) 0 3) 0 = om_fn 1 0
      rw [hray_eval1 (hj1.2.2.1 0 3), ← embed23_zero_eq_rayEmbed1_zero.1]
      simpa [fin2To4] using hslice1.2.2.2.2.2.2.2.2.1 1
    have hτ0_0 : τ_fam 0 (w, 0) = 0 := hτ1.2.1
    have hdτ0_0 : rDeriv31 (τ_fam 0) (w, 0) =
        S.Ω_rot * (4 * k * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) ^ 2) := by
      change deriv (fun R => τ_fam 0 (w, R)) 0 = _
      have h := hτ1.2.2.1
      change deriv (fun R => τ_fam 0 (w, R)) 0 = S.Ω_rot * S.horizonTwistAxial3 (W_n 0) at h
      rw [h, hWn0, hBφ_sph w hw_sph]
    have hτ1_0 : τ_fam 1 (w, 0) = S.ε_K := hτ1.2.2.2.1
    have hτ2_0 : τ_fam 2 (w, 0) = S.Ω_rot * S.hemiNormalZ2 i 0 w 0 := by
      have h := hτ1.2.2.2.2 0
      rw [show fin2To4 0 = 2 from rfl] at h
      exact h
    have hτ3_0 : τ_fam 3 (w, 0) = S.Ω_rot * S.hemiNormalZ2 i 1 w 0 := by
      have h := hτ1.2.2.2.2 1
      rw [show fin2To4 1 = 3 from rfl] at h
      exact h
    have hH00_3_eq : (1 / 6 : ℝ) * rDeriv31 (rDeriv31 (rDeriv31 (H_fam 0 0))) (w, 0) =
        nhekH00_3 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hj2.2.2.2.1
      change (1 / 6 : ℝ) * rDeriv31 (rDeriv31 (rDeriv31 (H_fam 0 0))) (w, 0) =
        -(A_fn 0 * S1_fn 0 + om_fn 0 0 * (om_fn 0 0 * S1_fn 0 - pderiv2 0 S1_fn 0) +
          om_fn 1 0 * (om_fn 1 0 * S1_fn 0 - pderiv2 1 S1_fn 0)) * A_fn 0 -
        (1 / 2 : ℝ) * (pderiv2 0 S1_fn 0 - om_fn 0 0 * S1_fn 0) * pderiv2 0 A_fn 0 -
        (1 / 2 : ℝ) * (pderiv2 1 S1_fn 0 - om_fn 1 0 * S1_fn 0) * pderiv2 1 A_fn 0 at h
      rw [h, hS1_0_eq, hs1_0_val, hs1_1_val, hA0_eq, hA_0_val, hA_1_val, hom0_0_eq, hom1_0_eq]
      rfl
    have hH01_1_eq : rDeriv31 (H_fam 0 1) (w, 0) =
        nhekH01_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hj2.2.2.2.2.2.1
      change rDeriv31 (H_fam 0 1) (w, 0) =
        A_fn 0 * S1_fn 0 + (1 / 2 : ℝ) * om_fn 0 0 * (om_fn 0 0 * S1_fn 0 - pderiv2 0 S1_fn 0) +
          (1 / 2 : ℝ) * om_fn 1 0 * (om_fn 1 0 * S1_fn 0 - pderiv2 1 S1_fn 0) at h
      rw [h, hS1_0_eq, hs1_0_val, hs1_1_val, hA0_eq, hom0_0_eq, hom1_0_eq]
      rfl
    have hH02_2_eq : (1 / 2 : ℝ) * rDeriv31 (rDeriv31 (H_fam 0 2)) (w, 0) =
        nhekH02_2 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hj2.2.2.2.2.2.2.2.2.1
      change (1 / 2 : ℝ) * rDeriv31 (rDeriv31 (H_fam 0 2)) (w, 0) =
        (1 / 2 : ℝ) * pderiv2 0 A_fn 0 * S1_fn 0 +
          (1 / 2 : ℝ) * om_fn 0 0 * (A_fn 0 * S1_fn 0 +
            om_fn 0 0 * (om_fn 0 0 * S1_fn 0 - pderiv2 0 S1_fn 0) +
            om_fn 1 0 * (om_fn 1 0 * S1_fn 0 - pderiv2 1 S1_fn 0)) -
          (1 / 2 : ℝ) * (pderiv2 1 S1_fn 0 - om_fn 1 0 * S1_fn 0) *
            (pderiv2 0 (om_fn 1) 0 - pderiv2 1 (om_fn 0) 0) at h
      rw [h, hS1_0_eq, hs1_0_val, hs1_1_val, hA0_eq, hA_0_val, hom0_0_eq, hom1_0_eq,
          hom1_x0, hom0_x1]
      rfl
    have hH03_2_eq : (1 / 2 : ℝ) * rDeriv31 (rDeriv31 (H_fam 0 3)) (w, 0) =
        nhekH03_2 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hj2.2.2.2.2.2.2.2.2.2.2.2.1
      change (1 / 2 : ℝ) * rDeriv31 (rDeriv31 (H_fam 0 3)) (w, 0) =
        (1 / 2 : ℝ) * pderiv2 1 A_fn 0 * S1_fn 0 +
          (1 / 2 : ℝ) * om_fn 1 0 * (A_fn 0 * S1_fn 0 +
            om_fn 0 0 * (om_fn 0 0 * S1_fn 0 - pderiv2 0 S1_fn 0) +
            om_fn 1 0 * (om_fn 1 0 * S1_fn 0 - pderiv2 1 S1_fn 0)) -
          (1 / 2 : ℝ) * (pderiv2 0 S1_fn 0 - om_fn 0 0 * S1_fn 0) *
            (pderiv2 1 (om_fn 0) 0 - pderiv2 0 (om_fn 1) 0) at h
      rw [h, hS1_0_eq, hs1_0_val, hs1_1_val, hA0_eq, hA_1_val, hom0_0_eq, hom1_0_eq,
          hom0_x1, hom1_x0]
      rfl
    have hH12_0_eq : H_fam 1 2 (w, 0) =
        nhekH12_0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hj2.2.2.2.2.2.2.2.2.2.2.2.2.1
      change H_fam 1 2 (w, 0) = pderiv2 0 S1_fn 0 - (1 / 2 : ℝ) * om_fn 0 0 * S1_fn 0 at h
      rw [h, hS1_0_eq, hs1_0_val, hom0_0_eq]; rfl
    have hH13_0_eq : H_fam 1 3 (w, 0) =
        nhekH13_0 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hj2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      change H_fam 1 3 (w, 0) = pderiv2 1 S1_fn 0 - (1 / 2 : ℝ) * om_fn 1 0 * S1_fn 0 at h
      rw [h, hS1_0_eq, hs1_1_val, hom1_0_eq]; rfl
    have hH22_1_eq : rDeriv31 (H_fam 2 2) (w, 0) =
        nhekH22_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hj2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      change rDeriv31 (H_fam 2 2) (w, 0) =
        pderiv2 0 (pderiv2 0 S1_fn) 0 - pderiv2 0 (om_fn 0) 0 * S1_fn 0 at h
      rw [h, hS1_0_eq, hs1_00_val, hom0_x0]; rfl
    have hH23_1_eq : rDeriv31 (H_fam 2 3) (w, 0) =
        nhekH23_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hj2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      change rDeriv31 (H_fam 2 3) (w, 0) =
        pderiv2 0 (pderiv2 1 S1_fn) 0 -
          (1 / 2 : ℝ) * (pderiv2 0 (om_fn 1) 0 + pderiv2 1 (om_fn 0) 0) * S1_fn 0 at h
      rw [h, hS1_0_eq, hs1_01_val, hom1_x0, hom0_x1]; rfl
    have hH33_1_eq : rDeriv31 (H_fam 3 3) (w, 0) =
        nhekH33_1 U_tot k (y_S w) (S.hemiNormalZ2 i 0 w 0) (S.hemiNormalZ2 i 1 w 0) := by
      have h := hj2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      change rDeriv31 (H_fam 3 3) (w, 0) =
        pderiv2 1 (pderiv2 1 S1_fn) 0 - pderiv2 1 (om_fn 1) 0 * S1_fn 0 at h
      rw [h, hS1_0_eq, hs1_11_val, hom1_x1]; rfl
    have hh00_w : ∀ R ∈ Set.Ioo (-r₁) r₁,
        h_fam 0 0 (w, R) = killingNorm4 S.orientedGen4 S.g (S.transverseJet4 w R) := by
      intro R hR
      have hh_eq := hj1.2.2.2.2.2.2.1 (rayEmbed1 R) (mem_corotBox4_rayEmbed1 hr₁_pos hR) 0 0
      have hc1 : (rayEmbed1 R) 1 = R := rfl
      change h_w w (rayEmbed1 R) 0 0 = _
      dsimp only [h_w]
      rw [hh_eq, proj23_rayEmbed1, hc1]
      dsimp only [corotFrame4]
      rw [hWn0]; rfl
    have hτ0_w : ∀ R ∈ Set.Ioo (-r₁) r₁,
        τ_fam 0 (w, R) =
          bilinForm4 (S.g (S.transverseJet4 w R))
            (stationaryVec4 (S.transverseJet4 w R))
            (S.orientedGen4 (S.transverseJet4 w R)) := by
      intro R hR
      have hfd_eq := hj1.2.2.2.2.2.1 (rayEmbed1 R) (mem_corotBox4_rayEmbed1 hr₁_pos hR) 0
      have hc0 : (rayEmbed1 R) 0 = 0 := rfl
      have hc1 : (rayEmbed1 R) 1 = R := rfl
      have hz_col : S.transverseJet4 w R ∈ stationaryCylinder4 S.W_col :=
        hWinv_sub (hjet_all w hw_sph R
          ⟨by linarith only [hR.1, hr₁_le_r₀, hr₀_le_jet],
           by linarith only [hR.2, hr₁_le_r₀, hr₀_le_jet]⟩)
      have hΦ_ray_eq : Φ_w w (rayEmbed1 R) = S.transverseJet4 w R := by
        change corotSingle4 S W_n (rayEmbed1 R) = S.transverseJet4 w R
        dsimp only [corotSingle4]
        rw [hc0, hc1, proj23_rayEmbed1, hWn0, mul_zero, mul_zero,
            S.periodic_collar_flow.flow_zero _ hz_col]
        rw [stationaryFlow4_eq_add_smul, zero_smul, add_zero]
      dsimp only [τ_fam, corotTauFam]
      change bilinForm4 (S.g (Φ_w w (rayEmbed1 R))) (stationaryVec4 (Φ_w w (rayEmbed1 R)))
        (fderiv ℝ (corotSingle4 S W_n) (rayEmbed1 R) (basisVec4 0)) = _
      rw [hΦ_ray_eq, hfd_eq, hc0, hc1, proj23_rayEmbed1, mul_zero]
      dsimp only [corotFrame4]
      rw [hWn0, S.fderiv_Φ_col_orientedGen4 0 hz_col, S.periodic_collar_flow.flow_zero _ hz_col]
    exact ⟨⟨hh00_w, hτ0_w, hPz, hdS0_R, hh_sym_R, hH_sym_R, hdS1_0,
        hdS2_0, hdr_dS2_0, hdS3_0, hdr_dS3_0⟩,
      ⟨hh0_fam, hdr_h00_0, hddr_h00_0, hdr_h02_0, hdr_h03_0,
        hτ0_0, hdτ0_0, hτ1_0, hτ2_0, hτ3_0⟩,
      ⟨hj2.1, hj2.2.1, hj2.2.2.1, hH00_3_eq,
        hj2.2.2.2.2.1, hH01_1_eq,
        hj2.2.2.2.2.2.2.1, hj2.2.2.2.2.2.2.2.1, hH02_2_eq,
        hj2.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨hj2.2.2.2.2.2.2.2.2.2.2.1, hH03_2_eq,
        hH12_0_eq, hH13_0_eq,
        hj2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hH22_1_eq,
        hj2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hH23_1_eq,
        hj2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hH33_1_eq⟩⟩
  exact ⟨{
    U_cap := U_cap
    r₁ := r₁
    h_fam := corotHFam S i
    dS_fam := corotDSFam S σ_3 i
    H_fam := corotHessFam S σ_3 i
    τ_fam := corotTauFam S i
    r₁_pos := hr₁_pos
    U_cap_open := hUcap_open
    cap_sub := hcap_sub
    h_cd := hh_fam_cd
    dS_cd := hdS_fam_cd
    H_cd := hH_fam_cd
    τ_cd := hτ_fam_cd
    pullback_witness := hpb_wit
    h00_eq_orientedGen := fun w hw => (hall_jets w hw).1.1
    τ0_eq_stationary_orientedGen := fun w hw => (hall_jets w hw).1.2.1
    Pz_eq := fun w hw => (hall_jets w hw).1.2.2.1
    dS0_eq := fun w hw => (hall_jets w hw).1.2.2.2.1
    h_symm := fun w hw => (hall_jets w hw).1.2.2.2.2.1
    H_symm := fun w hw => (hall_jets w hw).1.2.2.2.2.2.1
    dS1_0 := fun w hw => (hall_jets w hw).1.2.2.2.2.2.2.1
    dS2_0 := fun w hw => (hall_jets w hw).1.2.2.2.2.2.2.2.1
    dr_dS2_0 := fun w hw => (hall_jets w hw).1.2.2.2.2.2.2.2.2.1
    dS3_0 := fun w hw => (hall_jets w hw).1.2.2.2.2.2.2.2.2.2.1
    dr_dS3_0 := fun w hw => (hall_jets w hw).1.2.2.2.2.2.2.2.2.2.2
    h0_eq := fun w hw => (hall_jets w hw).2.1.1
    dr_h00_0 := fun w hw => (hall_jets w hw).2.1.2.1
    ddr_h00_0 := fun w hw => (hall_jets w hw).2.1.2.2.1
    dr_h02_0 := fun w hw => (hall_jets w hw).2.1.2.2.2.1
    dr_h03_0 := fun w hw => (hall_jets w hw).2.1.2.2.2.2.1
    τ0_0 := fun w hw => (hall_jets w hw).2.1.2.2.2.2.2.1
    dr_τ0_0 := fun w hw => (hall_jets w hw).2.1.2.2.2.2.2.2.1
    τ1_0 := fun w hw => (hall_jets w hw).2.1.2.2.2.2.2.2.2.1
    τ2_0 := fun w hw => (hall_jets w hw).2.1.2.2.2.2.2.2.2.2.1
    τ3_0 := fun w hw => (hall_jets w hw).2.1.2.2.2.2.2.2.2.2.2
    H00_0 := fun w hw => (hall_jets w hw).2.2.1.1
    dr_H00_0 := fun w hw => (hall_jets w hw).2.2.1.2.1
    ddr_H00_0 := fun w hw => (hall_jets w hw).2.2.1.2.2.1
    dddr_H00_0 := fun w hw => (hall_jets w hw).2.2.1.2.2.2.1
    H01_0 := fun w hw => (hall_jets w hw).2.2.1.2.2.2.2.1
    dr_H01_0 := fun w hw => (hall_jets w hw).2.2.1.2.2.2.2.2.1
    H02_0 := fun w hw => (hall_jets w hw).2.2.1.2.2.2.2.2.2.1
    dr_H02_0 := fun w hw => (hall_jets w hw).2.2.1.2.2.2.2.2.2.2.1
    ddr_H02_0 := fun w hw => (hall_jets w hw).2.2.1.2.2.2.2.2.2.2.2.1
    H03_0 := fun w hw => (hall_jets w hw).2.2.1.2.2.2.2.2.2.2.2.2
    dr_H03_0 := fun w hw => (hall_jets w hw).2.2.2.1
    ddr_H03_0 := fun w hw => (hall_jets w hw).2.2.2.2.1
    H12_0 := fun w hw => (hall_jets w hw).2.2.2.2.2.1
    H13_0 := fun w hw => (hall_jets w hw).2.2.2.2.2.2.1
    H22_0 := fun w hw => (hall_jets w hw).2.2.2.2.2.2.2.1
    dr_H22_0 := fun w hw => (hall_jets w hw).2.2.2.2.2.2.2.2.1
    H23_0 := fun w hw => (hall_jets w hw).2.2.2.2.2.2.2.2.2.1
    dr_H23_0 := fun w hw => (hall_jets w hw).2.2.2.2.2.2.2.2.2.2.1
    H33_0 := fun w hw => (hall_jets w hw).2.2.2.2.2.2.2.2.2.2.2.1
    dr_H33_0 := fun w hw => (hall_jets w hw).2.2.2.2.2.2.2.2.2.2.2.2
  }⟩

private lemma stationary_invariance_sigma_hessian
    (S : RotatingDegenerateVacuumExterior4)
    {W_inv : Set Vec3} {σ_3 : Vec3 → ℝ}
    (hWinv_open : IsOpen W_inv) (hWinv_sub : W_inv ⊆ S.W_col)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    {x z : Vec4} (hx : x ∈ stationaryCylinder4 W_inv)
    (hsp : spatialProj4 z = spatialProj4 x) (c : ℝ) :
    let σ_fn : Vec4 → ℝ := fun y => σ_3 (spatialProj4 y)
    dirDeriv4 (fun y => σ_fn y - c) x (stationaryVec4 x) = 0 ∧
    (fderiv ℝ σ_3 (spatialProj4 x) ≠ 0 → ∃ μ : Fin 4, pderiv4 μ (fun y => σ_fn y - c) x ≠ 0) ∧
    (∀ v : Vec4,
      dirDeriv4 (fun y => σ_fn y - c) x v = dirDeriv4 σ_fn z v ∧
      quadForm4 (S.g x) v = quadForm4 (S.g z) v ∧
      bilinForm4 (S.g x) (stationaryVec4 x) v = bilinForm4 (S.g z) (stationaryVec4 z) v ∧
      covHessian4 S.g (fun y => σ_fn y - c) x v v = covHessian4 S.g σ_fn z v v) := by
  intro σ_fn
  let U : Set Vec4 := stationaryCylinder4 W_inv
  have hU_open : IsOpen U := isOpen_stationaryCylinder4 hWinv_open
  have hz_U : z ∈ U := by change spatialProj4 z ∈ W_inv; rw [hsp]; exact hx
  have hσ_fn_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_fn U :=
    hσ_cd.comp contDiff_spatialProj4.contDiffOn fun _ hy => hy
  have hsub_pderiv : ∀ y ∈ U, ∀ μ : Fin 4,
      pderiv4 μ (fun w => σ_fn w - c) y = pderiv4 μ σ_fn y := by
    intro y hy μ
    have hd : DifferentiableAt ℝ σ_fn y :=
      ((hσ_fn_cd.contDiffAt (hU_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
    unfold pderiv4
    rw [(hd.hasFDerivAt.sub_const c).fderiv]
  have hsub_ppderiv : ∀ y ∈ U, ∀ μ ν : Fin 4,
      pderiv4 μ (pderiv4 ν (fun w => σ_fn w - c)) y = pderiv4 μ (pderiv4 ν σ_fn) y := by
    intro y hy μ ν
    have hev : pderiv4 ν (fun w => σ_fn w - c) =ᶠ[nhds y] pderiv4 ν σ_fn := by
      filter_upwards [hU_open.mem_nhds hy] with w hw
      exact hsub_pderiv w hw ν
    exact pderiv4_eq_of_eventuallyEq hev μ
  -- Linear map representation of `spatialProj4`
  let L_sp : Vec4 →L[ℝ] Vec3 :=
    ∑ k : Fin 3, (coordCLM4 k.succ).smulRight (basisVec3 k)
  have hL_eq : (L_sp : Vec4 → Vec3) = spatialProj4 := by
    ext y k
    fin_cases k <;> simp [L_sp, Fin.sum_univ_three, coordCLM4, basisVec3, spatialProj4]
  have hσ3_d : DifferentiableAt ℝ σ_3 (spatialProj4 x) :=
    ((hσ_cd.contDiffAt (hWinv_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hσ_fn_hd : HasFDerivAt σ_fn ((fderiv ℝ σ_3 (spatialProj4 x)).comp L_sp) x := by
    have hL_hd : HasFDerivAt spatialProj4 L_sp x := by
      rw [← hL_eq]; exact L_sp.hasFDerivAt
    exact hσ3_d.hasFDerivAt.comp x hL_hd
  -- Time translation `T_s(y) = y + (z 0 - x 0) • basisVec4 0` sending `x ↦ z`
  let s : ℝ := z 0 - x 0
  let a_vec : Vec4 := s • basisVec4 0
  have hxa : x + a_vec = z := by
    ext μ
    fin_cases μ
    · simp [a_vec, s, basisVec4]
    · have := congr_fun hsp 0; simpa [a_vec, basisVec4, spatialProj4] using this.symm
    · have := congr_fun hsp 1; simpa [a_vec, basisVec4, spatialProj4] using this.symm
    · have := congr_fun hsp 2; simpa [a_vec, basisVec4, spatialProj4] using this.symm
  have hflow_eq : ∀ y : Vec4, y + a_vec = stationaryFlow4 s y := by
    intro y; exact (stationaryFlow4_eq_add_smul s y).symm
  have hshift_eq : ∀ {F : Vec4 → ℝ}, (∀ y ∈ U, F (y + a_vec) = F y) →
      ∀ y ∈ U, ∀ μ : Fin 4, pderiv4 μ F (y + a_vec) = pderiv4 μ F y := by
    intro F hFinv y hy μ
    have hev : (fun w => F (w + a_vec)) =ᶠ[nhds y] F := by
      filter_upwards [hU_open.mem_nhds hy] with w hw
      exact hFinv w hw
    unfold pderiv4
    rw [← hev.fderiv_eq, fderiv_comp_add_right]
  have hU_shift : ∀ y ∈ U, y + a_vec ∈ U := by
    intro y hy
    change spatialProj4 (y + a_vec) ∈ W_inv
    have h1 : spatialProj4 (y + a_vec) = spatialProj4 y := by
      ext k; simp [a_vec, basisVec4, spatialProj4]
    rw [h1]; exact hy
  have hσ_inv : ∀ y ∈ U, σ_fn (y + a_vec) = σ_fn y := by
    intro y _
    dsimp only [σ_fn]
    congr 1; ext k; simp [a_vec, basisVec4, spatialProj4]
  have hpσ_inv : ∀ ν : Fin 4, ∀ y ∈ U, pderiv4 ν σ_fn (y + a_vec) = pderiv4 ν σ_fn y :=
    fun ν y hy => hshift_eq hσ_inv y hy ν
  have hppσ_inv : ∀ μ ν : Fin 4, ∀ y ∈ U,
      pderiv4 μ (pderiv4 ν σ_fn) (y + a_vec) = pderiv4 μ (pderiv4 ν σ_fn) y :=
    fun μ ν y hy => hshift_eq (hpσ_inv ν) y hy μ
  have hg_inv : ∀ α β : Fin 4, ∀ y ∈ U, S.g (y + a_vec) α β = S.g y α β := by
    intro α β y hy
    rw [hflow_eq y, S.metric_stationaryFlow4_eq (S.W_col_sub (hWinv_sub hy)) s]
  have hpg_inv : ∀ ρ α β : Fin 4, ∀ y ∈ U,
      pderiv4 ρ (fun w => S.g w α β) (y + a_vec) = pderiv4 ρ (fun w => S.g w α β) y :=
    fun ρ α β y hy => hshift_eq (hg_inv α β) y hy ρ
  have hg_mat_eq : S.g z = S.g x := by
    rw [← hxa, hflow_eq x]
    exact S.metric_stationaryFlow4_eq (S.W_col_sub (hWinv_sub hx)) s
  have hchris_eq : ∀ σ μ ν : Fin 4, christoffel4 S.g z σ μ ν = christoffel4 S.g x σ μ ν := by
    intro σ μ ν
    unfold christoffel4
    rw [hg_mat_eq, ← hxa]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hpg_inv μ ν ρ x hx, hpg_inv ν μ ρ x hx, hpg_inv ρ μ ν x hx]
  refine ⟨?_, ?_, fun v => ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold dirDeriv4 stationaryVec4
    simp only [Fin.sum_univ_four, basisVec4, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      one_mul, zero_mul, add_zero]
    rw [hsub_pderiv x hx 0]
    unfold pderiv4
    rw [hσ_fn_hd.fderiv]
    have hL0 : L_sp (basisVec4 0) = 0 := by
      ext k; fin_cases k <;> simp [L_sp, Fin.sum_univ_three, coordCLM4, basisVec4]
    simp [ContinuousLinearMap.comp_apply, hL0]
  · intro hgrad_ne
    by_contra hall0
    push Not at hall0
    apply hgrad_ne
    ext w
    have hw_exp : w = ∑ k : Fin 3, w k • basisVec3 k := by
      ext j; fin_cases j <;> simp [basisVec3]
    rw [hw_exp, map_sum]
    simp only [map_smul, _root_.zero_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk0 := hall0 k.succ
    rw [hsub_pderiv x hx k.succ] at hk0
    unfold pderiv4 at hk0
    rw [hσ_fn_hd.fderiv, ContinuousLinearMap.comp_apply] at hk0
    have hLk : L_sp (basisVec4 k.succ) = basisVec3 k := by
      ext j; fin_cases k <;> fin_cases j <;>
        simp [L_sp, Fin.sum_univ_three, coordCLM4, basisVec4, basisVec3]
    rw [hLk] at hk0
    rw [hk0, mul_zero]
  · unfold dirDeriv4
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hsub_pderiv x hx μ, ← hxa, hpσ_inv μ x hx]
  · rw [hg_mat_eq]
  · rw [hg_mat_eq]; rfl
  · unfold covHessian4
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have hs_eq : (∑ σ : Fin 4, christoffel4 S.g x σ μ ν * pderiv4 σ (fun w => σ_fn w - c) x) =
        ∑ σ : Fin 4, christoffel4 S.g z σ μ ν * pderiv4 σ σ_fn z := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hp_z : pderiv4 σ σ_fn z = pderiv4 σ σ_fn x := by
        rw [← hxa]; exact hpσ_inv σ x hx
      rw [hsub_pderiv x hx σ, hchris_eq σ μ ν, hp_z]
    have hpp_z : pderiv4 μ (pderiv4 ν σ_fn) z = pderiv4 μ (pderiv4 ν σ_fn) x := by
      rw [← hxa]; exact hppσ_inv μ ν x hx
    rw [hsub_ppderiv x hx μ ν, hs_eq, hpp_z]

private lemma quad_bound_of_coeffs
    {q00 q11 q01 l0 l1 aq x0 x1 ML MA : ℝ}
    (hq00 : (3 / 4 : ℝ) < q00) (hq11 : (3 / 4 : ℝ) < q11)
    (hq01 : |q01| < (1 / 8 : ℝ))
    (hl0 : |l0| < ML) (hl1 : |l1| < ML) (haq : |aq| < MA)
    (hquad : q00 * x0 ^ 2 + 2 * q01 * x0 * x1 + q11 * x1 ^ 2 + l0 * x0 + l1 * x1 + aq = 0) :
    x0 ^ 2 + x1 ^ 2 ≤ (8 / 3 : ℝ) * (2 * ML ^ 2 + MA) := by
  have hq01_abs := abs_lt.mp hq01
  have hl0_abs := abs_lt.mp hl0
  have hl1_abs := abs_lt.mp hl1
  have haq_abs := abs_lt.mp haq
  have hcross : -(1 / 8 : ℝ) * (x0 ^ 2 + x1 ^ 2) ≤ 2 * q01 * x0 * x1 := by
    by_cases hprod : 0 ≤ x0 * x1
    · have h2le : -(1 / 4 : ℝ) * (x0 * x1) ≤ 2 * q01 * (x0 * x1) :=
        mul_le_mul_of_nonneg_right (by linarith only [hq01_abs.1]) hprod
      nlinarith [sq_nonneg (x0 - x1), h2le]
    · push Not at hprod
      have h2le : -(1 / 4 : ℝ) * (-(x0 * x1)) ≤ 2 * q01 * (x0 * x1) := by
        nlinarith [hq01_abs.2, hprod]
      nlinarith [sq_nonneg (x0 + x1), h2le]
  have hlin0 : -ML ^ 2 - (1 / 4 : ℝ) * x0 ^ 2 ≤ l0 * x0 := by
    by_cases hx0 : 0 ≤ x0
    · have h1 : -ML * x0 ≤ l0 * x0 := mul_le_mul_of_nonneg_right (le_of_lt hl0_abs.1) hx0
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * x0 - ML), h1]
    · push Not at hx0
      have h1 : ML * x0 ≤ l0 * x0 := by nlinarith [hl0_abs.2, hx0]
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * x0 + ML), h1]
  have hlin1 : -ML ^ 2 - (1 / 4 : ℝ) * x1 ^ 2 ≤ l1 * x1 := by
    by_cases hx1 : 0 ≤ x1
    · have h1 : -ML * x1 ≤ l1 * x1 := mul_le_mul_of_nonneg_right (le_of_lt hl1_abs.1) hx1
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * x1 - ML), h1]
    · push Not at hx1
      have h1 : ML * x1 ≤ l1 * x1 := by nlinarith [hl1_abs.2, hx1]
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * x1 + ML), h1]
  have hq0_lb : (3 / 4 : ℝ) * x0 ^ 2 ≤ q00 * x0 ^ 2 :=
    mul_le_mul_of_nonneg_right (le_of_lt hq00) (sq_nonneg _)
  have hq1_lb : (3 / 4 : ℝ) * x1 ^ 2 ≤ q11 * x1 ^ 2 :=
    mul_le_mul_of_nonneg_right (le_of_lt hq11) (sq_nonneg _)
  nlinarith [hquad, hq0_lb, hq1_lb, hcross, hlin0, hlin1, haq_abs.1]

set_option maxHeartbeats 600000 in
private lemma exists_strict_T_null_convex_threshold (S : RotatingDegenerateVacuumExterior4)
    {U_H y_S : Vec3 → ℝ} {U_tot k : ℝ}
    (hU_tot_pos : 0 < U_tot) (hk_pm : k = 1 ∨ k = -1)
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    (hy_def : ∀ y : Vec3, y_S y = 1 - 2 * U_H y / U_tot)
    (hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ)))
    (hP_sph : ∀ w ∈ unitSphere3,
      S.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2))
    (hBφ_sph : ∀ w ∈ unitSphere3,
      S.horizonTwistAxial3 w = 4 * k * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) ^ 2)
    (hω_sph : ∀ w ∈ unitSphere3, ∀ X_3 : Vec3, (∑ j : Fin 3, w j * X_3 j) = 0 →
      S.horizonTwistForm3 w X_3 =
        -(2 * y_S w / (1 + y_S w ^ 2)) * (fderiv ℝ y_S w X_3) +
        (4 * k / (U_tot * (1 + y_S w ^ 2))) *
          bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3)
    (hA_sph : ∀ w ∈ unitSphere3,
      S.horizonRedshiftCoeff3 w =
        4 * (y_S w ^ 4 + 6 * y_S w ^ 2 - 3) / (U_tot * (1 + y_S w ^ 2) ^ 3))
    {r_tub : ℝ} {W_tub : Set Vec3} {Ξ_inv : Vec3 → Vec3}
    (_hrt_pos : 0 < r_tub) (hrt_le : r_tub ≤ 1 / 4)
    (hW_sub : W_tub ⊆ S.W_col)
    (hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv W_tub)
    (hmaps_inv : MapsTo Ξ_inv W_tub (tubShell3 r_tub))
    (hright : ∀ q ∈ W_tub, S.collarTubularMap3 (Ξ_inv q) = q)
    (hQ_iff : ∀ q ∈ W_tub, q ∈ S.Q ↔ 1 < euclidNorm3 (Ξ_inv q))
    (hH_iff : ∀ q ∈ W_tub, q ∈ S.horizonSection3 ↔ euclidNorm3 (Ξ_inv q) = 1)
    {W_inv : Set Vec3} {σ_3 : Vec3 → ℝ} {δ₀ δ_th : ℝ}
    (_hδ₀_pos : 0 < δ₀) (hδ_th_pos : 0 < δ_th) (hδ_th_le : δ_th ≤ δ₀)
    (hWinv_open : IsOpen W_inv) (hWinv_sub_W : W_inv ⊆ W_tub)
    (hH_sub_Winv : S.horizonSection3 ⊆ W_inv)
    (hWinv_flow : ∀ α : ℝ, ∀ q ∈ W_inv, S.spatialFlow3 α q ∈ W_inv)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    (hσ_flow : ∀ α : ℝ, ∀ q ∈ W_inv, σ_3 (S.spatialFlow3 α q) = σ_3 q)
    (hσ_Q : ∀ q ∈ W_inv, q ∈ S.Q ↔ 0 < σ_3 q)
    (hσ_H : ∀ q ∈ W_inv, q ∈ S.horizonSection3 ↔ σ_3 q = 0)
    (hsublevel_compact : ∀ c : ℝ, 0 ≤ c → c ≤ 2 * δ₀ →
      IsCompact {q ∈ W_inv | |σ_3 q| ≤ c} ∧ IsClosed {q ∈ W_inv | |σ_3 q| ≤ c})
    (hσ_3_rad : ∀ w ∈ unitSphere3,
      fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) = 1 / (1 + (y_S w) ^ 2))
    (hgrad_σ_ne : ∀ q ∈ W_inv ∩ S.Q, σ_3 q ≤ δ_th → fderiv ℝ σ_3 q ≠ 0) :
    ∃ δ_conv : ℝ, 0 < δ_conv ∧ δ_conv ≤ δ_th ∧
      ∀ x ∈ stationaryCylinder4 (W_inv ∩ S.Q),
        σ_3 (spatialProj4 x) ≤ δ_conv →
        IsStrictlyTNullConvexAt4 S.g stationaryVec4
          (fun y => σ_3 (spatialProj4 y) - σ_3 (spatialProj4 x)) x := by
  have hWinv_sub_col : W_inv ⊆ S.W_col := hWinv_sub_W.trans hW_sub
  let σ_fn : Vec4 → ℝ := fun z => σ_3 (spatialProj4 z)
  suffices hex : ∃ δ_conv : ℝ, 0 < δ_conv ∧ δ_conv ≤ δ_th ∧
      ∀ q ∈ W_inv ∩ S.Q, σ_3 q ≤ δ_conv →
        ∀ v : Vec4, v ≠ 0 →
          dirDeriv4 σ_fn (S.transverseJet4 (radialProj3 (Ξ_inv q)) (euclidNorm3 (Ξ_inv q) - 1)) v = 0 →
          quadForm4 (S.g (S.transverseJet4 (radialProj3 (Ξ_inv q)) (euclidNorm3 (Ξ_inv q) - 1))) v = 0 →
          bilinForm4 (S.g (S.transverseJet4 (radialProj3 (Ξ_inv q)) (euclidNorm3 (Ξ_inv q) - 1)))
            (stationaryVec4 (S.transverseJet4 (radialProj3 (Ξ_inv q)) (euclidNorm3 (Ξ_inv q) - 1))) v = 0 →
          covHessian4 S.g σ_fn
            (S.transverseJet4 (radialProj3 (Ξ_inv q)) (euclidNorm3 (Ξ_inv q) - 1)) v v < 0 by
    obtain ⟨δ_conv, hδc_pos, hδc_le, hray_neg⟩ := hex
    refine ⟨δ_conv, hδc_pos, hδc_le, fun x hx hσ_le => ?_⟩
    let q : Vec3 := spatialProj4 x
    have hq_mem : q ∈ W_inv ∩ S.Q := hx
    have hq_Wtub : q ∈ W_tub := hWinv_sub_W hq_mem.1
    let u : Vec3 := Ξ_inv q
    let w : Vec3 := radialProj3 u
    let R : ℝ := euclidNorm3 u - 1
    have hsp_z : spatialProj4 (S.transverseJet4 w R) = q := by
      have h1 : S.collarTubularMap3 u = q := hright q hq_Wtub
      unfold collarTubularMap3 at h1
      exact h1
    obtain ⟨hdir_T, hgrad_ex, htrans⟩ :=
      stationary_invariance_sigma_hessian S hWinv_open hWinv_sub_col hσ_cd
        hq_mem.1 hsp_z (σ_fn x)
    refine ⟨hdir_T, hgrad_ex (hgrad_σ_ne q hq_mem (hσ_le.trans hδc_le)), ?_⟩
    intro v hv_ne hdir_v hnull_v horth_v
    obtain ⟨hd_eq, hq_eq, hb_eq, hh_eq⟩ := htrans v
    rw [hh_eq]
    exact hray_neg q hq_mem hσ_le v hv_ne
      (hd_eq.symm.trans hdir_v) (hq_eq.symm.trans hnull_v) (hb_eq.symm.trans horth_v)
  -- Contradiction + 2-hemisphere compactness proof of `hex`
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ (q : Vec3) (v : Vec4),
      q ∈ W_inv ∩ S.Q ∧ σ_3 q ≤ δ_th / ((n : ℝ) + 1) ∧ v ≠ 0 ∧
      dirDeriv4 σ_fn (S.transverseJet4 (radialProj3 (Ξ_inv q)) (euclidNorm3 (Ξ_inv q) - 1)) v = 0 ∧
      quadForm4 (S.g (S.transverseJet4 (radialProj3 (Ξ_inv q)) (euclidNorm3 (Ξ_inv q) - 1))) v = 0 ∧
      bilinForm4 (S.g (S.transverseJet4 (radialProj3 (Ξ_inv q)) (euclidNorm3 (Ξ_inv q) - 1)))
        (stationaryVec4 (S.transverseJet4 (radialProj3 (Ξ_inv q)) (euclidNorm3 (Ξ_inv q) - 1))) v = 0 ∧
      0 ≤ covHessian4 S.g σ_fn
        (S.transverseJet4 (radialProj3 (Ξ_inv q)) (euclidNorm3 (Ξ_inv q) - 1)) v v := by
    intro n
    have hp : 0 < δ_th / ((n : ℝ) + 1) := div_pos hδ_th_pos (by positivity)
    have hl : δ_th / ((n : ℝ) + 1) ≤ δ_th :=
      div_le_self (le_of_lt hδ_th_pos) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])
    rcases hno _ hp hl with ⟨q, hq, hle, v, hv, hd, hn, ho, hh⟩
    exact ⟨q, v, hq, hle, hv, hd, hn, ho, hh⟩
  choose q_n v_n hq_mem hq_le hv_ne hdir_n hnull_n horth_n hhess_n using hseq
  -- First subsequence: `q_n(φ₁ m) → q_star ∈ S.horizonSection3`
  let K_sub : Set Vec3 := {q ∈ W_inv | |σ_3 q| ≤ 2 * δ₀}
  have hK_cpt : IsCompact K_sub := (hsublevel_compact (2 * δ₀) (by positivity) le_rfl).1
  have hqn_K : ∀ n : ℕ, q_n n ∈ K_sub := by
    intro n
    have hpos : 0 < σ_3 (q_n n) := (hσ_Q _ (hq_mem n).1).mp (hq_mem n).2
    have hle : σ_3 (q_n n) ≤ δ_th :=
      (hq_le n).trans (div_le_self (le_of_lt hδ_th_pos)
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]))
    exact ⟨(hq_mem n).1, by rw [abs_of_pos hpos]; linarith⟩
  obtain ⟨q_star, hq_star_K, φ₁, hφ₁_mono, hq_lim⟩ := hK_cpt.tendsto_subseq hqn_K
  have hq_star_Winv : q_star ∈ W_inv := hq_star_K.1
  have hq_star_Wtub : q_star ∈ W_tub := hWinv_sub_W hq_star_Winv
  have hσ_lim : Tendsto (fun m => σ_3 (q_n (φ₁ m))) atTop (nhds (σ_3 q_star)) :=
    (hσ_cd.continuousOn.continuousAt (hWinv_open.mem_nhds hq_star_Winv)).tendsto.comp hq_lim
  have hzero_lim1 : Tendsto (fun m : ℕ => δ_th / (((φ₁ m : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa using (tendsto_const_nhds (x := δ_th)).div_atTop (h1.comp hφ₁_mono.tendsto_atTop)
  have hσ_star_0 : σ_3 q_star = 0 := by
    have hge : 0 ≤ σ_3 q_star :=
      ge_of_tendsto hσ_lim (Eventually.of_forall fun m =>
        le_of_lt ((hσ_Q _ (hq_mem (φ₁ m)).1).mp (hq_mem (φ₁ m)).2))
    have hle : σ_3 q_star ≤ 0 :=
      le_of_tendsto_of_tendsto hσ_lim hzero_lim1 (Eventually.of_forall fun m => hq_le (φ₁ m))
    exact le_antisymm hle hge
  have hq_star_H : q_star ∈ S.horizonSection3 := (hσ_H q_star hq_star_Winv).mpr hσ_star_0
  let w_star : Vec3 := Ξ_inv q_star
  have hw_star_norm1 : euclidNorm3 w_star = 1 := (hH_iff q_star hq_star_Wtub).mp hq_star_H
  have hw_star_sph : w_star ∈ unitSphere3 := by
    change euclidNormSq3 w_star = 1
    have hsq := sq_euclidNorm3 w_star
    rw [hw_star_norm1] at hsq
    linarith
  have hu_lim : Tendsto (fun m => Ξ_inv (q_n (φ₁ m))) atTop (nhds w_star) :=
    ((hinv_cd.mono hWinv_sub_W).continuousOn.continuousAt
      (hWinv_open.mem_nhds hq_star_Winv)).tendsto.comp hq_lim
  have hw_star_ext : w_star ∈ exteriorBall3 (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w_star
    have h1 : euclidNormSq3 w_star = 1 := hw_star_sph
    rw [h1]; norm_num
  let w_seq1 : ℕ → Vec3 := fun m => radialProj3 (Ξ_inv (q_n (φ₁ m)))
  let R_seq1 : ℕ → ℝ := fun m => euclidNorm3 (Ξ_inv (q_n (φ₁ m))) - 1
  have hw_seq1_lim : Tendsto w_seq1 atTop (nhds w_star) := by
    have hc := (contDiffOn_radialProj3.continuousOn.continuousAt
      ((isOpen_exteriorBall3 _).mem_nhds hw_star_ext)).tendsto.comp hu_lim
    rwa [radialProj3_eq_self hw_star_sph] at hc
  have hR_seq1_lim : Tendsto R_seq1 atTop (nhds 0) := by
    have hc := (contDiffOn_euclidNorm3.continuousOn.continuousAt
      ((isOpen_exteriorBall3 _).mem_nhds hw_star_ext)).tendsto.comp hu_lim
    simpa [R_seq1, hw_star_norm1] using hc.sub_const (1 : ℝ)
  have hw_seq1_sph : ∀ m : ℕ, w_seq1 m ∈ unitSphere3 := by
    intro m
    have hu_sh : Ξ_inv (q_n (φ₁ m)) ∈ exteriorBall3 (1 / 2 : ℝ) :=
      tubShell3_sub_exteriorBall3_half (hrt_le.trans (by norm_num))
        (hmaps_inv (hWinv_sub_W (hq_mem (φ₁ m)).1))
    exact radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 hu_sh)
  have hR_seq1_pos : ∀ m : ℕ, 0 < R_seq1 m := by
    intro m
    have hgt : 1 < euclidNorm3 (Ξ_inv (q_n (φ₁ m))) :=
      (hQ_iff _ (hWinv_sub_W (hq_mem (φ₁ m)).1)).mp (hq_mem (φ₁ m)).2
    dsimp only [R_seq1]; linarith
  -- Choose hemisphere `i ∈ {0, 1}` containing `w_star`
  have hw_cov : w_star ∈ hemiCap3 0 ∪ hemiCap3 1 := by
    rw [hemiCap3_cover]; exact hw_star_sph
  have hi_ex : ∃ i : Fin 2, w_star ∈ hemiCap3 i := by
    rcases hw_cov with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  obtain ⟨i, hw_star_cap⟩ := hi_ex
  obtain ⟨F⟩ := exists_corot_hemisphere_ray_family S hU_tot_pos hU_hd hy_def hy_cd
    hP_sph hBφ_sph hω_sph hA_sph hWinv_open hWinv_sub_col hH_sub_Winv hWinv_flow
    hσ_cd hσ_flow hσ_H hσ_3_rad i
  have hw_star_inter : w_star ∈ F.U_cap ∩ unitSphere3 := ⟨F.cap_sub hw_star_cap, hw_star_sph⟩
  -- Shift index so `(w_seq2 m, R_seq2 m) ∈ (F.U_cap ∩ unitSphere3) × (0, F.r₁)` for ALL `m`
  have hev_in_tube : ∀ᶠ m in atTop,
      w_seq1 m ∈ F.U_cap ∩ unitSphere3 ∧ R_seq1 m ∈ Set.Ioo (-F.r₁) F.r₁ := by
    have h1 := hw_seq1_lim.eventually (F.U_cap_open.mem_nhds (F.cap_sub hw_star_cap))
    have h2 := hR_seq1_lim.eventually
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr F.r₁_pos, F.r₁_pos⟩)
    filter_upwards [h1, h2] with m hm1 hm2
    exact ⟨⟨hm1, hw_seq1_sph m⟩, hm2⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_in_tube
  let idx2 : ℕ → ℕ := fun m => φ₁ (m + M₀)
  let w_2 : ℕ → Vec3 := fun m => w_seq1 (m + M₀)
  let R_2 : ℕ → ℝ := fun m => R_seq1 (m + M₀)
  have hw2_mem : ∀ m : ℕ, w_2 m ∈ F.U_cap ∩ unitSphere3 :=
    fun m => (hM₀ (m + M₀) (Nat.le_add_left M₀ m)).1
  have hR2_Ioo : ∀ m : ℕ, R_2 m ∈ Set.Ioo (-F.r₁) F.r₁ :=
    fun m => (hM₀ (m + M₀) (Nat.le_add_left M₀ m)).2
  have hR2_pos : ∀ m : ℕ, 0 < R_2 m := fun m => hR_seq1_pos (m + M₀)
  have hw2_lim : Tendsto w_2 atTop (nhds w_star) :=
    hw_seq1_lim.comp (tendsto_add_atTop_nat M₀)
  have hR2_lim : Tendsto R_2 atTop (nhds 0) :=
    hR_seq1_lim.comp (tendsto_add_atTop_nat M₀)
  -- Pullback vectors `ū_m ≠ 0` and unit-sphere normalization `ŵ_m ∈ Metric.sphere (0 : Vec4) 1`
  have hex_ū : ∀ m : ℕ, ∃ ū : Vec4, ū ≠ 0 ∧
      (∑ μ : Fin 4, ū μ * F.dS_fam μ (w_2 m, R_2 m)) = 0 ∧
      (∑ μ : Fin 4, ∑ ν : Fin 4, F.h_fam μ ν (w_2 m, R_2 m) * ū μ * ū ν) = 0 ∧
      (∑ b : Fin 4, F.τ_fam b (w_2 m, R_2 m) * ū b) = 0 ∧
      0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, F.H_fam μ ν (w_2 m, R_2 m) * ū μ * ū ν := fun m =>
    F.pullback_witness (w_2 m) (hw2_mem m) (R_2 m) (hR2_Ioo m)
      (v_n (idx2 m)) (hv_ne (idx2 m)) (hdir_n (idx2 m)) (hnull_n (idx2 m))
      (horth_n (idx2 m)) (hhess_n (idx2 m))
  choose ū_2 hū2_ne hū2_dS hū2_h hū2_τ hū2_H using hex_ū
  let ŵ_2 : ℕ → Vec4 := fun m => ‖ū_2 m‖⁻¹ • ū_2 m
  have hŵ2_sph : ∀ m : ℕ, ŵ_2 m ∈ Metric.sphere (0 : Vec4) 1 := by
    intro m
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [ŵ_2]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hū2_ne m))]
  obtain ⟨ŵ_star, hŵ_star_sph, φ₂, hφ₂_mono, hŵ_lim⟩ :=
    (isCompact_sphere (0 : Vec4) 1).tendsto_subseq hŵ2_sph
  let w_3 : ℕ → Vec3 := fun m => w_2 (φ₂ m)
  let R_3 : ℕ → ℝ := fun m => R_2 (φ₂ m)
  let ŵ_3 : ℕ → Vec4 := fun m => ŵ_2 (φ₂ m)
  have hw3_lim : Tendsto w_3 atTop (nhds w_star) := hw2_lim.comp hφ₂_mono.tendsto_atTop
  have hR3_lim : Tendsto R_3 atTop (nhds 0) := hR2_lim.comp hφ₂_mono.tendsto_atTop
  have hpair3_lim : Tendsto (fun m => (w_3 m, R_3 m)) atTop (nhds (w_star, (0 : ℝ))) :=
    hw3_lim.prodMk_nhds hR3_lim
  have hstar_ray : (w_star, (0 : ℝ)) ∈ F.U_cap ×ˢ Set.Ioo (-F.r₁) F.r₁ :=
    ⟨hw_star_inter.1, neg_lt_zero.mpr F.r₁_pos, F.r₁_pos⟩
  have hΩ_ray_open : IsOpen (F.U_cap ×ˢ Set.Ioo (-F.r₁) F.r₁) := F.U_cap_open.prod isOpen_Ioo
  -- Show `ŵ_star 1 = 0`, `ŵ_star 2 = 0`, `ŵ_star 3 = 0`, hence `ŵ_star 0 ≠ 0`
  have hŵ3_dS : ∀ m : ℕ, (∑ μ : Fin 4, ŵ_3 m μ * F.dS_fam μ (w_3 m, R_3 m)) = 0 := by
    intro m
    have heq : (∑ μ : Fin 4, ŵ_3 m μ * F.dS_fam μ (w_3 m, R_3 m)) =
        ‖ū_2 (φ₂ m)‖⁻¹ * ∑ μ : Fin 4, ū_2 (φ₂ m) μ * F.dS_fam μ (w_3 m, R_3 m) := by
      dsimp only [ŵ_3, ŵ_2, w_3, R_3]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [heq, hū2_dS (φ₂ m), mul_zero]
  have hŵ3_h : ∀ m : ℕ, (∑ μ : Fin 4, ∑ ν : Fin 4, F.h_fam μ ν (w_3 m, R_3 m) * ŵ_3 m μ * ŵ_3 m ν) = 0 := by
    intro m
    have heq : (∑ μ : Fin 4, ∑ ν : Fin 4, F.h_fam μ ν (w_3 m, R_3 m) * ŵ_3 m μ * ŵ_3 m ν) =
        (‖ū_2 (φ₂ m)‖⁻¹) ^ 2 *
          ∑ μ : Fin 4, ∑ ν : Fin 4, F.h_fam μ ν (w_3 m, R_3 m) * ū_2 (φ₂ m) μ * ū_2 (φ₂ m) ν := by
      dsimp only [ŵ_3, ŵ_2, w_3, R_3]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [heq, hū2_h (φ₂ m), mul_zero]
  have hŵ_coord_lim : ∀ μ : Fin 4, Tendsto (fun m => ŵ_3 m μ) atTop (nhds (ŵ_star μ)) :=
    fun μ => ((coordCLM4 μ).continuous.tendsto ŵ_star).comp hŵ_lim
  have hdS_lim3 : ∀ μ : Fin 4,
      Tendsto (fun m => F.dS_fam μ (w_3 m, R_3 m)) atTop (nhds (F.dS_fam μ (w_star, 0))) :=
    fun μ => ((F.dS_cd μ).continuousOn.continuousAt (hΩ_ray_open.mem_nhds hstar_ray)).tendsto.comp
      hpair3_lim
  have hh_lim3 : ∀ μ ν : Fin 4,
      Tendsto (fun m => F.h_fam μ ν (w_3 m, R_3 m)) atTop (nhds (F.h_fam μ ν (w_star, 0))) :=
    fun μ ν => ((F.h_cd μ ν).continuousOn.continuousAt (hΩ_ray_open.mem_nhds hstar_ray)).tendsto.comp
      hpair3_lim
  have hŵ_star_1 : ŵ_star 1 = 0 := by
    have hsum_lim : Tendsto (fun m => ∑ μ : Fin 4, ŵ_3 m μ * F.dS_fam μ (w_3 m, R_3 m)) atTop
        (nhds (∑ μ : Fin 4, ŵ_star μ * F.dS_fam μ (w_star, 0))) :=
      tendsto_finsetSum _ fun μ _ => (hŵ_coord_lim μ).mul (hdS_lim3 μ)
    have hsum_eq0 : (∑ μ : Fin 4, ŵ_star μ * F.dS_fam μ (w_star, 0)) = 0 :=
      tendsto_nhds_unique hsum_lim ( by simpa only [hŵ3_dS] using tendsto_const_nhds )
    have hd0 : F.dS_fam 0 (w_star, 0) = 0 :=
      F.dS0_eq w_star hw_star_inter 0 ⟨neg_lt_zero.mpr F.r₁_pos, F.r₁_pos⟩
    simp only [Fin.sum_univ_four, hd0, F.dS1_0 w_star hw_star_inter,
      F.dS2_0 w_star hw_star_inter, F.dS3_0 w_star hw_star_inter,
      mul_zero, zero_add, add_zero] at hsum_eq0
    have hs1_ne : nhekS1 (y_S w_star) ≠ 0 := by
      unfold nhekS1
      exact ne_of_gt (div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)))
    exact (mul_eq_zero.mp hsum_eq0).resolve_right hs1_ne
  have hŵ_star_23 : ŵ_star 2 = 0 ∧ ŵ_star 3 = 0 := by
    have hsum_lim : Tendsto
        (fun m => ∑ μ : Fin 4, ∑ ν : Fin 4, F.h_fam μ ν (w_3 m, R_3 m) * ŵ_3 m μ * ŵ_3 m ν)
        atTop
        (nhds (∑ μ : Fin 4, ∑ ν : Fin 4, F.h_fam μ ν (w_star, 0) * ŵ_star μ * ŵ_star ν)) :=
      tendsto_finsetSum _ fun μ _ => tendsto_finsetSum _ fun ν _ =>
        ((hh_lim3 μ ν).mul (hŵ_coord_lim μ)).mul (hŵ_coord_lim ν)
    have hsum_eq0 : (∑ μ : Fin 4, ∑ ν : Fin 4, F.h_fam μ ν (w_star, 0) * ŵ_star μ * ŵ_star ν) = 0 :=
      tendsto_nhds_unique hsum_lim ( by simpa only [hŵ3_h] using tendsto_const_nhds )
    simp_rw [F.h0_eq w_star hw_star_inter] at hsum_eq0
    simp [Fin.sum_univ_four, corotNullNormalMat4, hŵ_star_1] at hsum_eq0
    exact ⟨by nlinarith [sq_nonneg (ŵ_star 2), sq_nonneg (ŵ_star 3), hsum_eq0],
           by nlinarith [sq_nonneg (ŵ_star 2), sq_nonneg (ŵ_star 3), hsum_eq0]⟩
  have hŵ_star_0_ne : ŵ_star 0 ≠ 0 := by
    intro h0
    have hall : ŵ_star = 0 := by
      ext μ; fin_cases μ
      · exact h0
      · exact hŵ_star_1
      · exact hŵ_star_23.1
      · exact hŵ_star_23.2
    rw [Metric.mem_sphere, dist_zero_right, hall, norm_zero] at hŵ_star_sph
    norm_num at hŵ_star_sph
  -- Shift index so `ŵ_3 m 0 ≠ 0` and `F.dS_fam 1 (w_3 m, R_3 m) > 0` for all `m`
  have hs1_star_pos : 0 < F.dS_fam 1 (w_star, 0) := by
    rw [F.dS1_0 w_star hw_star_inter]; unfold nhekS1
    exact div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  have hev_nz : ∀ᶠ m in atTop, ŵ_3 m 0 ≠ 0 ∧ 0 < F.dS_fam 1 (w_3 m, R_3 m) :=
    ((hŵ_coord_lim 0).eventually_ne hŵ_star_0_ne).and
      ((hdS_lim3 1).eventually (lt_mem_nhds hs1_star_pos))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev_nz
  let w_4 : ℕ → Vec3 := fun m => w_3 (m + M₁)
  let R_4 : ℕ → ℝ := fun m => R_3 (m + M₁)
  let ū_4 : ℕ → Vec4 := fun m => ū_2 (φ₂ (m + M₁))
  let ŵ_4 : ℕ → Vec4 := fun m => ŵ_3 (m + M₁)
  let u_4 : ℕ → Vec4 := fun m => (ŵ_4 m 0)⁻¹ • ŵ_4 m
  have hw4_mem : ∀ m : ℕ, w_4 m ∈ F.U_cap ∩ unitSphere3 := fun m => hw2_mem (φ₂ (m + M₁))
  have hR4_Ioo : ∀ m : ℕ, R_4 m ∈ Set.Ioo (-F.r₁) F.r₁ := fun m => hR2_Ioo (φ₂ (m + M₁))
  have hR4_pos : ∀ m : ℕ, 0 < R_4 m := fun m => hR2_pos (φ₂ (m + M₁))
  have hR4_lt : ∀ m : ℕ, R_4 m < F.r₁ := fun m => (hR4_Ioo m).2
  have hw4_lim : Tendsto w_4 atTop (nhds w_star) := hw3_lim.comp (tendsto_add_atTop_nat M₁)
  have hR4_lim : Tendsto R_4 atTop (nhds 0) := hR3_lim.comp (tendsto_add_atTop_nat M₁)
  have hpair4_lim : Tendsto (fun m => (w_4 m, R_4 m)) atTop (nhds (w_star, (0 : ℝ))) :=
    hw4_lim.prodMk_nhds hR4_lim
  have hŵ4_0_ne : ∀ m : ℕ, ŵ_4 m 0 ≠ 0 := fun m => (hM₁ (m + M₁) (Nat.le_add_left M₁ m)).1
  have hdS1_4_pos : ∀ m : ℕ, 0 < F.dS_fam 1 (w_4 m, R_4 m) :=
    fun m => (hM₁ (m + M₁) (Nat.le_add_left M₁ m)).2
  have hev4 : ∀ᶠ m in atTop, w_4 m ∈ F.U_cap ∩ unitSphere3 ∧ 0 < R_4 m ∧ R_4 m < F.r₁ :=
    Eventually.of_forall fun m => ⟨hw4_mem m, hR4_pos m, hR4_lt m⟩
  -- `u_4 m = c_scale m • ū_4 m` with `c_scale m ≠ 0`, `u_4 m 0 = 1`
  let c_scale : ℕ → ℝ := fun m => (ŵ_4 m 0)⁻¹ * ‖ū_4 m‖⁻¹
  have hu4_eq_smul : ∀ m : ℕ, u_4 m = c_scale m • ū_4 m := by
    intro m; ext μ; dsimp only [u_4, ŵ_4, ŵ_3, ŵ_2, ū_4, c_scale]
    simp [mul_assoc]
  have hu4_0 : ∀ m : ℕ, u_4 m 0 = 1 := fun m => inv_mul_cancel₀ (hŵ4_0_ne m)
  have hu4_dS : ∀ m : ℕ, (∑ μ : Fin 4, u_4 m μ * F.dS_fam μ (w_4 m, R_4 m)) = 0 := by
    intro m
    have heq : (∑ μ : Fin 4, u_4 m μ * F.dS_fam μ (w_4 m, R_4 m)) =
        c_scale m * ∑ μ : Fin 4, ū_4 m μ * F.dS_fam μ (w_4 m, R_4 m) := by
      simp_rw [hu4_eq_smul m, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [heq, hū2_dS (φ₂ (m + M₁)), mul_zero]
  have hu4_h : ∀ m : ℕ, (∑ μ : Fin 4, ∑ ν : Fin 4, F.h_fam μ ν (w_4 m, R_4 m) * u_4 m μ * u_4 m ν) = 0 := by
    intro m
    have heq : (∑ μ : Fin 4, ∑ ν : Fin 4, F.h_fam μ ν (w_4 m, R_4 m) * u_4 m μ * u_4 m ν) =
        (c_scale m) ^ 2 *
          ∑ μ : Fin 4, ∑ ν : Fin 4, F.h_fam μ ν (w_4 m, R_4 m) * ū_4 m μ * ū_4 m ν := by
      simp_rw [hu4_eq_smul m, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [heq, hū2_h (φ₂ (m + M₁)), mul_zero]
  have hu4_τ : ∀ m : ℕ, (∑ b : Fin 4, F.τ_fam b (w_4 m, R_4 m) * u_4 m b) = 0 := by
    intro m
    have heq : (∑ b : Fin 4, F.τ_fam b (w_4 m, R_4 m) * u_4 m b) =
        c_scale m * ∑ b : Fin 4, F.τ_fam b (w_4 m, R_4 m) * ū_4 m b := by
      simp_rw [hu4_eq_smul m, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [heq, hū2_τ (φ₂ (m + M₁)), mul_zero]
  have hu4_H : ∀ m : ℕ, 0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, F.H_fam μ ν (w_4 m, R_4 m) * u_4 m μ * u_4 m ν := by
    intro m
    have heq : (∑ μ : Fin 4, ∑ ν : Fin 4, F.H_fam μ ν (w_4 m, R_4 m) * u_4 m μ * u_4 m ν) =
        (c_scale m) ^ 2 *
          ∑ μ : Fin 4, ∑ ν : Fin 4, F.H_fam μ ν (w_4 m, R_4 m) * ū_4 m μ * ū_4 m ν := by
      simp_rw [hu4_eq_smul m, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    rw [heq]
    exact mul_nonneg (sq_nonneg _) (hū2_H (φ₂ (m + M₁)))
  -- Rescaled transverse variables `ρ_4 m`, `ξ0_4 m`, `ξ1_4 m`
  let ρ_4 : ℕ → ℝ := fun m => u_4 m 1 / (R_4 m) ^ 2
  let ξ0_4 : ℕ → ℝ := fun m => u_4 m 2 / R_4 m
  let ξ1_4 : ℕ → ℝ := fun m => u_4 m 3 / R_4 m
  have hu4_1 : ∀ m : ℕ, u_4 m 1 = (R_4 m) ^ 2 * ρ_4 m := fun m => by
    dsimp only [ρ_4]; rw [mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt (hR4_pos m)))]
  have hu4_2 : ∀ m : ℕ, u_4 m 2 = R_4 m * ξ0_4 m := fun m => by
    dsimp only [ξ0_4]; rw [mul_div_cancel₀ _ (ne_of_gt (hR4_pos m))]
  have hu4_3 : ∀ m : ℕ, u_4 m 3 = R_4 m * ξ1_4 m := fun m => by
    dsimp only [ξ1_4]; rw [mul_div_cancel₀ _ (ne_of_gt (hR4_pos m))]
  -- Tangency equation gives `ρ_4 m = α_4 m * ξ0_4 m + β_4 m * ξ1_4 m`
  let α_4 : ℕ → ℝ := fun m => -(F.dS_fam 2 (w_4 m, R_4 m) / R_4 m) / F.dS_fam 1 (w_4 m, R_4 m)
  let β_4 : ℕ → ℝ := fun m => -(F.dS_fam 3 (w_4 m, R_4 m) / R_4 m) / F.dS_fam 1 (w_4 m, R_4 m)
  have hρ4_eq : ∀ m : ℕ, ρ_4 m = α_4 m * ξ0_4 m + β_4 m * ξ1_4 m := by
    intro m
    have hd := hu4_dS m
    simp only [Fin.sum_univ_four, F.dS0_eq (w_4 m) (hw4_mem m) (R_4 m) (hR4_Ioo m),
      hu4_1 m, hu4_2 m, hu4_3 m, mul_zero, zero_add] at hd
    have hR_ne : R_4 m ≠ 0 := ne_of_gt (hR4_pos m)
    have hR2_ne : (R_4 m) ^ 2 ≠ 0 := pow_ne_zero 2 hR_ne
    have hd1_ne : F.dS_fam 1 (w_4 m, R_4 m) ≠ 0 := ne_of_gt (hdS1_4_pos m)
    dsimp only [α_4, β_4]
    have hdiv := congr_arg (fun t => t / ((R_4 m) ^ 2 * F.dS_fam 1 (w_4 m, R_4 m))) hd
    rw [zero_div] at hdiv
    have hrew : ((R_4 m) ^ 2 * ρ_4 m * F.dS_fam 1 (w_4 m, R_4 m) +
        R_4 m * ξ0_4 m * F.dS_fam 2 (w_4 m, R_4 m) +
        R_4 m * ξ1_4 m * F.dS_fam 3 (w_4 m, R_4 m)) /
        ((R_4 m) ^ 2 * F.dS_fam 1 (w_4 m, R_4 m)) =
        ρ_4 m - (-(F.dS_fam 2 (w_4 m, R_4 m) / R_4 m) / F.dS_fam 1 (w_4 m, R_4 m) * ξ0_4 m +
          -(F.dS_fam 3 (w_4 m, R_4 m) / R_4 m) / F.dS_fam 1 (w_4 m, R_4 m) * ξ1_4 m) := by
      field_simp [hR_ne, hR2_ne, hd1_ne]; ring
    rw [hrew] at hdiv
    linarith only [hdiv]
  -- Quotient limits along `(w_4, R_4)`
  let y_st : ℝ := y_S w_star
  let z0_st : ℝ := S.hemiNormalZ2 i 0 w_star 0
  let z1_st : ℝ := S.hemiNormalZ2 i 1 w_star 0
  have hdS2_q_lim : Tendsto (fun m => F.dS_fam 2 (w_4 m, R_4 m) / R_4 m) atTop
      (nhds (nhekS1_0 U_tot y_st z1_st)) := by
    rw [← F.dr_dS2_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_one F.U_cap_open F.r₁_pos (F.dS_cd 2) F.dS2_0
      hw_star_inter hw4_lim hR4_lim hev4
  have hdS3_q_lim : Tendsto (fun m => F.dS_fam 3 (w_4 m, R_4 m) / R_4 m) atTop
      (nhds (nhekS1_1 U_tot y_st z0_st)) := by
    rw [← F.dr_dS3_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_one F.U_cap_open F.r₁_pos (F.dS_cd 3) F.dS3_0
      hw_star_inter hw4_lim hR4_lim hev4
  have hdS1_4_lim : Tendsto (fun m => F.dS_fam 1 (w_4 m, R_4 m)) atTop (nhds (nhekS1 y_st)) := by
    rw [← F.dS1_0 w_star hw_star_inter]
    exact ((F.dS_cd 1).continuousOn.continuousAt (hΩ_ray_open.mem_nhds hstar_ray)).tendsto.comp
      hpair4_lim
  have hs1_st_ne : nhekS1 y_st ≠ 0 := by
    unfold nhekS1
    exact ne_of_gt (div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)))
  have hα4_lim : Tendsto α_4 atTop (nhds (-nhekS1_0 U_tot y_st z1_st / nhekS1 y_st)) :=
    (hdS2_q_lim.neg).div hdS1_4_lim hs1_st_ne
  have hβ4_lim : Tendsto β_4 atTop (nhds (-nhekS1_1 U_tot y_st z0_st / nhekS1 y_st)) :=
    (hdS3_q_lim.neg).div hdS1_4_lim hs1_st_ne
  have hh00_q_lim : Tendsto (fun m => F.h_fam 0 0 (w_4 m, R_4 m) / (R_4 m) ^ 2) atTop
      (nhds (-nhekA0 U_tot y_st)) := by
    rw [← F.ddr_h00_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_two F.U_cap_open F.r₁_pos (F.h_cd 0 0)
      (fun w hw => F.h0_eq w hw 0 0) F.dr_h00_0 hw_star_inter hw4_lim hR4_lim hev4
  have hh02_q_lim : Tendsto (fun m => F.h_fam 0 2 (w_4 m, R_4 m) / R_4 m) atTop
      (nhds (nhekOm0 U_tot k y_st z0_st z1_st)) := by
    rw [← F.dr_h02_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_one F.U_cap_open F.r₁_pos (F.h_cd 0 2)
      (fun w hw => F.h0_eq w hw 0 2) hw_star_inter hw4_lim hR4_lim hev4
  have hh03_q_lim : Tendsto (fun m => F.h_fam 0 3 (w_4 m, R_4 m) / R_4 m) atTop
      (nhds (nhekOm1 U_tot k y_st z0_st z1_st)) := by
    rw [← F.dr_h03_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_one F.U_cap_open F.r₁_pos (F.h_cd 0 3)
      (fun w hw => F.h0_eq w hw 0 3) hw_star_inter hw4_lim hR4_lim hev4
  have hh_4_lim : ∀ μ ν : Fin 4,
      Tendsto (fun m => F.h_fam μ ν (w_4 m, R_4 m)) atTop (nhds (corotNullNormalMat4 μ ν)) := by
    intro μ ν
    rw [← F.h0_eq w_star hw_star_inter μ ν]
    exact ((F.h_cd μ ν).continuousOn.continuousAt (hΩ_ray_open.mem_nhds hstar_ray)).tendsto.comp
      hpair4_lim
  -- Bound `(ξ0_4 m, ξ1_4 m)` from the divided null equation
  let Q00 : ℕ → ℝ := fun m =>
    F.h_fam 2 2 (w_4 m, R_4 m) +
      F.h_fam 1 1 (w_4 m, R_4 m) * (R_4 m) ^ 2 * (α_4 m) ^ 2 +
      2 * F.h_fam 1 2 (w_4 m, R_4 m) * R_4 m * α_4 m
  let Q01 : ℕ → ℝ := fun m =>
    F.h_fam 2 3 (w_4 m, R_4 m) +
      F.h_fam 1 1 (w_4 m, R_4 m) * (R_4 m) ^ 2 * α_4 m * β_4 m +
      F.h_fam 1 2 (w_4 m, R_4 m) * R_4 m * β_4 m +
      F.h_fam 1 3 (w_4 m, R_4 m) * R_4 m * α_4 m
  let Q11 : ℕ → ℝ := fun m =>
    F.h_fam 3 3 (w_4 m, R_4 m) +
      F.h_fam 1 1 (w_4 m, R_4 m) * (R_4 m) ^ 2 * (β_4 m) ^ 2 +
      2 * F.h_fam 1 3 (w_4 m, R_4 m) * R_4 m * β_4 m
  let L0 : ℕ → ℝ := fun m =>
    2 * (F.h_fam 0 1 (w_4 m, R_4 m) * α_4 m + F.h_fam 0 2 (w_4 m, R_4 m) / R_4 m)
  let L1 : ℕ → ℝ := fun m =>
    2 * (F.h_fam 0 1 (w_4 m, R_4 m) * β_4 m + F.h_fam 0 3 (w_4 m, R_4 m) / R_4 m)
  let A_q : ℕ → ℝ := fun m => F.h_fam 0 0 (w_4 m, R_4 m) / (R_4 m) ^ 2
  have hnull_quad : ∀ m : ℕ,
      Q00 m * (ξ0_4 m) ^ 2 + 2 * Q01 m * ξ0_4 m * ξ1_4 m + Q11 m * (ξ1_4 m) ^ 2 +
        L0 m * ξ0_4 m + L1 m * ξ1_4 m + A_q m = 0 := by
    intro m
    have hq := hu4_h m
    have hsym := fun μ ν => F.h_symm (w_4 m) (hw4_mem m) μ ν (R_4 m) (hR4_Ioo m)
    simp only [Fin.sum_univ_four, hu4_0 m, hu4_1 m, hu4_2 m, hu4_3 m] at hq
    rw [hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2, hρ4_eq m] at hq
    have hR_ne : R_4 m ≠ 0 := ne_of_gt (hR4_pos m)
    have hR2_ne : (R_4 m) ^ 2 ≠ 0 := pow_ne_zero 2 hR_ne
    have hdiv := congr_arg (fun t => t / (R_4 m) ^ 2) hq
    rw [zero_div] at hdiv
    dsimp only [Q00, Q01, Q11, L0, L1, A_q]
    rw [← hdiv]
    field_simp [hR_ne, hR2_ne]
    ring
  have hQ00_lim : Tendsto Q00 atTop (nhds 1) := by
    have h1 : corotNullNormalMat4 2 2 = 1 := rfl
    have h := ((hh_4_lim 2 2).add
      (((hh_4_lim 1 1).mul (hR4_lim.pow 2)).mul (hα4_lim.pow 2))).add
      ((((tendsto_const_nhds (x := (2 : ℝ))).mul (hh_4_lim 1 2)).mul hR4_lim).mul hα4_lim)
    rw [h1] at h
    simpa using h
  have hQ01_lim : Tendsto Q01 atTop (nhds 0) := by
    have h1 : corotNullNormalMat4 2 3 = 0 := rfl
    have h := (((hh_4_lim 2 3).add
      ((((hh_4_lim 1 1).mul (hR4_lim.pow 2)).mul hα4_lim).mul hβ4_lim)).add
      (((hh_4_lim 1 2).mul hR4_lim).mul hβ4_lim)).add
      (((hh_4_lim 1 3).mul hR4_lim).mul hα4_lim)
    rw [h1] at h
    simpa using h
  have hQ11_lim : Tendsto Q11 atTop (nhds 1) := by
    have h1 : corotNullNormalMat4 3 3 = 1 := rfl
    have h := ((hh_4_lim 3 3).add
      (((hh_4_lim 1 1).mul (hR4_lim.pow 2)).mul (hβ4_lim.pow 2))).add
      ((((tendsto_const_nhds (x := (2 : ℝ))).mul (hh_4_lim 1 3)).mul hR4_lim).mul hβ4_lim)
    rw [h1] at h
    simpa using h
  let L0_st : ℝ := 2 * (1 * (-nhekS1_0 U_tot y_st z1_st / nhekS1 y_st) +
    nhekOm0 U_tot k y_st z0_st z1_st)
  let L1_st : ℝ := 2 * (1 * (-nhekS1_1 U_tot y_st z0_st / nhekS1 y_st) +
    nhekOm1 U_tot k y_st z0_st z1_st)
  have hL0_lim : Tendsto L0 atTop (nhds L0_st) := by
    have h01 : corotNullNormalMat4 0 1 = 1 := rfl
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul (((hh_4_lim 0 1).mul hα4_lim).add hh02_q_lim)
    rwa [h01] at h
  have hL1_lim : Tendsto L1 atTop (nhds L1_st) := by
    have h01 : corotNullNormalMat4 0 1 = 1 := rfl
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul (((hh_4_lim 0 1).mul hβ4_lim).add hh03_q_lim)
    rwa [h01] at h
  let M_L : ℝ := |L0_st| + |L1_st| + 1
  let M_A : ℝ := |nhekA0 U_tot y_st| + 1
  have hev_bnd : ∀ᶠ m in atTop,
      (3 / 4 : ℝ) < Q00 m ∧ (3 / 4 : ℝ) < Q11 m ∧ |Q01 m| < (1 / 8 : ℝ) ∧
      |L0 m| < M_L ∧ |L1 m| < M_L ∧ |A_q m| < M_A := by
    have h1 := hQ00_lim.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
    have h2 := hQ11_lim.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
    have h3 := (continuous_abs.tendsto 0 |>.comp hQ01_lim).eventually
      (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 8))
    have h4 := (continuous_abs.tendsto L0_st |>.comp hL0_lim).eventually
      (gt_mem_nhds (by dsimp only [M_L]; linarith [abs_nonneg L1_st] : |L0_st| < M_L))
    have h5 := (continuous_abs.tendsto L1_st |>.comp hL1_lim).eventually
      (gt_mem_nhds (by dsimp only [M_L]; linarith [abs_nonneg L0_st] : |L1_st| < M_L))
    have h6 := (continuous_abs.tendsto (-nhekA0 U_tot y_st) |>.comp hh00_q_lim).eventually
      (gt_mem_nhds (by dsimp only [M_A]; rw [abs_neg]; linarith : |-nhekA0 U_tot y_st| < M_A))
    filter_upwards [h1, h2, h3, h4, h5, h6] with m hm1 hm2 hm3 hm4 hm5 hm6
    exact ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hev_bnd
  let R_rad : ℝ := Real.sqrt ((8 / 3 : ℝ) * (2 * M_L ^ 2 + M_A))
  have hR_rad_nn : 0 ≤ R_rad := Real.sqrt_nonneg _
  let ξ_vec : ℕ → Vec2 := fun m => ![ξ0_4 (m + M₂), ξ1_4 (m + M₂)]
  have hξ_in_ball : ∀ m : ℕ, ξ_vec m ∈ Metric.closedBall (0 : Vec2) R_rad := by
    intro m
    let k_idx := m + M₂
    obtain ⟨hq00, hq11, hq01, hl0, hl1, haq⟩ := hM₂ k_idx (Nat.le_add_left M₂ m)
    have hsq_bnd : (ξ0_4 k_idx) ^ 2 + (ξ1_4 k_idx) ^ 2 ≤ (8 / 3 : ℝ) * (2 * M_L ^ 2 + M_A) :=
      quad_bound_of_coeffs hq00 hq11 hq01 hl0 hl1 haq (hnull_quad k_idx)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_rad_nn]
    intro a
    fin_cases a
    · simp only [ξ_vec, Fin.zero_eta, Matrix.cons_val_zero, Real.norm_eq_abs]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs (ξ0_4 k_idx), sq_nonneg (ξ1_4 k_idx), hsq_bnd])
    · simp only [ξ_vec, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs (ξ1_4 k_idx), sq_nonneg (ξ0_4 k_idx), hsq_bnd])
  obtain ⟨ξ_st, _, φ₃, hφ₃_mono, hξ_lim⟩ :=
    (isCompact_closedBall (0 : Vec2) R_rad).tendsto_subseq hξ_in_ball
  -- Final convergent subsequence `idx5 m := φ₃ m + M₂`
  let idx5 : ℕ → ℕ := fun m => φ₃ m + M₂
  have hidx5_lim : Tendsto idx5 atTop atTop :=
    (tendsto_add_atTop_nat M₂).comp hφ₃_mono.tendsto_atTop
  let w_5 : ℕ → Vec3 := fun m => w_4 (idx5 m)
  let R_5 : ℕ → ℝ := fun m => R_4 (idx5 m)
  let u_5 : ℕ → Vec4 := fun m => u_4 (idx5 m)
  let ρ_5 : ℕ → ℝ := fun m => ρ_4 (idx5 m)
  let ξ0_5 : ℕ → ℝ := fun m => ξ0_4 (idx5 m)
  let ξ1_5 : ℕ → ℝ := fun m => ξ1_4 (idx5 m)
  let ξ0_st : ℝ := ξ_st 0
  let ξ1_st : ℝ := ξ_st 1
  let ρ_st : ℝ := (-nhekS1_0 U_tot y_st z1_st / nhekS1 y_st) * ξ0_st +
    (-nhekS1_1 U_tot y_st z0_st / nhekS1 y_st) * ξ1_st
  have hw5_lim : Tendsto w_5 atTop (nhds w_star) := hw4_lim.comp hidx5_lim
  have hR5_lim : Tendsto R_5 atTop (nhds 0) := hR4_lim.comp hidx5_lim
  have hpair5_lim : Tendsto (fun m => (w_5 m, R_5 m)) atTop (nhds (w_star, (0 : ℝ))) :=
    hw5_lim.prodMk_nhds hR5_lim
  have hev5 : ∀ᶠ m in atTop, w_5 m ∈ F.U_cap ∩ unitSphere3 ∧ 0 < R_5 m ∧ R_5 m < F.r₁ :=
    Eventually.of_forall fun m => ⟨hw4_mem (idx5 m), hR4_pos (idx5 m), hR4_lt (idx5 m)⟩
  have hξ0_5_lim : Tendsto ξ0_5 atTop (nhds ξ0_st) :=
    ((coordCLM2 0).continuous.tendsto ξ_st).comp hξ_lim
  have hξ1_5_lim : Tendsto ξ1_5 atTop (nhds ξ1_st) :=
    ((coordCLM2 1).continuous.tendsto ξ_st).comp hξ_lim
  have hρ5_lim : Tendsto ρ_5 atTop (nhds ρ_st) := by
    have h := ((hα4_lim.comp hidx5_lim).mul hξ0_5_lim).add
      ((hβ4_lim.comp hidx5_lim).mul hξ1_5_lim)
    refine h.congr fun m => ?_
    exact (hρ4_eq (idx5 m)).symm
  -- Limit tangency condition `htang`
  have htang_st : (1 / (1 + y_st ^ 2)) * ρ_st +
      (-(2 * y_st / (1 + y_st ^ 2) ^ 2) * ((2 / U_tot) * z1_st)) * ξ0_st +
      (-(2 * y_st / (1 + y_st ^ 2) ^ 2) * (-(2 / U_tot) * z0_st)) * ξ1_st = 0 := by
    change nhekS1 y_st * ρ_st + nhekS1_0 U_tot y_st z1_st * ξ0_st +
      nhekS1_1 U_tot y_st z0_st * ξ1_st = 0
    dsimp only [ρ_st]
    field_simp [hs1_st_ne]
    ring
  -- Limit `T`-orthogonality condition `horth`
  have hτ0_q_lim : Tendsto (fun m => F.τ_fam 0 (w_5 m, R_5 m) / R_5 m) atTop
      (nhds (S.Ω_rot * (4 * k * (1 - y_st ^ 2) / (1 + y_st ^ 2) ^ 2))) := by
    rw [← F.dr_τ0_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_one F.U_cap_open F.r₁_pos (F.τ_cd 0) F.τ0_0
      hw_star_inter hw5_lim hR5_lim hev5
  have hτ_5_lim : ∀ b : Fin 4,
      Tendsto (fun m => F.τ_fam b (w_5 m, R_5 m)) atTop (nhds (F.τ_fam b (w_star, 0))) :=
    fun b => ((F.τ_cd b).continuousOn.continuousAt (hΩ_ray_open.mem_nhds hstar_ray)).tendsto.comp
      hpair5_lim
  have horth_5_eq : ∀ m : ℕ,
      F.τ_fam 0 (w_5 m, R_5 m) / R_5 m +
        F.τ_fam 1 (w_5 m, R_5 m) * R_5 m * ρ_5 m +
        F.τ_fam 2 (w_5 m, R_5 m) * ξ0_5 m +
        F.τ_fam 3 (w_5 m, R_5 m) * ξ1_5 m = 0 := by
    intro m
    have hτ := hu4_τ (idx5 m)
    simp only [Fin.sum_univ_four, hu4_0 (idx5 m), hu4_1 (idx5 m),
      hu4_2 (idx5 m), hu4_3 (idx5 m)] at hτ
    have hR_ne : R_5 m ≠ 0 := ne_of_gt (hR4_pos (idx5 m))
    have hdiv := congr_arg (fun t => t / R_5 m) hτ
    rw [zero_div] at hdiv
    rw [← hdiv]
    field_simp [hR_ne]
    ring
  have horth_st : 4 * k * (1 - y_st ^ 2) / (1 + y_st ^ 2) ^ 2 +
      z0_st * ξ0_st + z1_st * ξ1_st = 0 := by
    have hlim := (((hτ0_q_lim.add (((hτ_5_lim 1).mul hR5_lim).mul hρ5_lim)).add
      ((hτ_5_lim 2).mul hξ0_5_lim)).add ((hτ_5_lim 3).mul hξ1_5_lim))
    have h0 : F.τ_fam 1 (w_star, 0) * 0 * ρ_st = 0 := by ring
    rw [h0, add_zero, F.τ2_0 w_star hw_star_inter, F.τ3_0 w_star hw_star_inter] at hlim
    have heq0 := tendsto_nhds_unique hlim
      (by simpa only [horth_5_eq] using (tendsto_const_nhds (x := (0 : ℝ))))
    have hfac : S.Ω_rot * (4 * k * (1 - y_st ^ 2) / (1 + y_st ^ 2) ^ 2 +
        z0_st * ξ0_st + z1_st * ξ1_st) = 0 := by linarith only [heq0]
    exact (mul_eq_zero.mp hfac).resolve_left S.Ω_rot_ne_zero
  -- Limit `O(R³)` covariant Hessian inequality `0 ≤ c_3`
  have hH00_q_lim : Tendsto (fun m => F.H_fam 0 0 (w_5 m, R_5 m) / (R_5 m) ^ 3) atTop
      (nhds (nhekH00_3 U_tot k y_st z0_st z1_st)) := by
    rw [← F.dddr_H00_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_three F.U_cap_open F.r₁_pos (F.H_cd 0 0)
      F.H00_0 F.dr_H00_0 F.ddr_H00_0 hw_star_inter hw5_lim hR5_lim hev5
  have hH01_q_lim : Tendsto (fun m => F.H_fam 0 1 (w_5 m, R_5 m) / R_5 m) atTop
      (nhds (nhekH01_1 U_tot k y_st z0_st z1_st)) := by
    rw [← F.dr_H01_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_one F.U_cap_open F.r₁_pos (F.H_cd 0 1)
      F.H01_0 hw_star_inter hw5_lim hR5_lim hev5
  have hH02_q_lim : Tendsto (fun m => F.H_fam 0 2 (w_5 m, R_5 m) / (R_5 m) ^ 2) atTop
      (nhds (nhekH02_2 U_tot k y_st z0_st z1_st)) := by
    rw [← F.ddr_H02_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_two F.U_cap_open F.r₁_pos (F.H_cd 0 2)
      F.H02_0 F.dr_H02_0 hw_star_inter hw5_lim hR5_lim hev5
  have hH03_q_lim : Tendsto (fun m => F.H_fam 0 3 (w_5 m, R_5 m) / (R_5 m) ^ 2) atTop
      (nhds (nhekH03_2 U_tot k y_st z0_st z1_st)) := by
    rw [← F.ddr_H03_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_two F.U_cap_open F.r₁_pos (F.H_cd 0 3)
      F.H03_0 F.dr_H03_0 hw_star_inter hw5_lim hR5_lim hev5
  have hH11_lim : Tendsto (fun m => F.H_fam 1 1 (w_5 m, R_5 m)) atTop
      (nhds (F.H_fam 1 1 (w_star, 0))) :=
    ((F.H_cd 1 1).continuousOn.continuousAt (hΩ_ray_open.mem_nhds hstar_ray)).tendsto.comp hpair5_lim
  have hH12_lim : Tendsto (fun m => F.H_fam 1 2 (w_5 m, R_5 m)) atTop
      (nhds (nhekH12_0 U_tot k y_st z0_st z1_st)) := by
    rw [← F.H12_0 w_star hw_star_inter]
    exact ((F.H_cd 1 2).continuousOn.continuousAt (hΩ_ray_open.mem_nhds hstar_ray)).tendsto.comp
      hpair5_lim
  have hH13_lim : Tendsto (fun m => F.H_fam 1 3 (w_5 m, R_5 m)) atTop
      (nhds (nhekH13_0 U_tot k y_st z0_st z1_st)) := by
    rw [← F.H13_0 w_star hw_star_inter]
    exact ((F.H_cd 1 3).continuousOn.continuousAt (hΩ_ray_open.mem_nhds hstar_ray)).tendsto.comp
      hpair5_lim
  have hH22_q_lim : Tendsto (fun m => F.H_fam 2 2 (w_5 m, R_5 m) / R_5 m) atTop
      (nhds (nhekH22_1 U_tot k y_st z0_st z1_st)) := by
    rw [← F.dr_H22_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_one F.U_cap_open F.r₁_pos (F.H_cd 2 2)
      F.H22_0 hw_star_inter hw5_lim hR5_lim hev5
  have hH23_q_lim : Tendsto (fun m => F.H_fam 2 3 (w_5 m, R_5 m) / R_5 m) atTop
      (nhds (nhekH23_1 U_tot k y_st z0_st z1_st)) := by
    rw [← F.dr_H23_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_one F.U_cap_open F.r₁_pos (F.H_cd 2 3)
      F.H23_0 hw_star_inter hw5_lim hR5_lim hev5
  have hH33_q_lim : Tendsto (fun m => F.H_fam 3 3 (w_5 m, R_5 m) / R_5 m) atTop
      (nhds (nhekH33_1 U_tot k y_st z0_st z1_st)) := by
    rw [← F.dr_H33_0 w_star hw_star_inter]
    exact mvt_quotient_tendsto_one F.U_cap_open F.r₁_pos (F.H_cd 3 3)
      F.H33_0 hw_star_inter hw5_lim hR5_lim hev5
  let H_quot : ℕ → ℝ := fun m =>
    F.H_fam 0 0 (w_5 m, R_5 m) / (R_5 m) ^ 3 +
      2 * (F.H_fam 0 1 (w_5 m, R_5 m) / R_5 m) * ρ_5 m +
      2 * (F.H_fam 0 2 (w_5 m, R_5 m) / (R_5 m) ^ 2) * ξ0_5 m +
      2 * (F.H_fam 0 3 (w_5 m, R_5 m) / (R_5 m) ^ 2) * ξ1_5 m +
      F.H_fam 1 1 (w_5 m, R_5 m) * R_5 m * (ρ_5 m) ^ 2 +
      2 * F.H_fam 1 2 (w_5 m, R_5 m) * ρ_5 m * ξ0_5 m +
      2 * F.H_fam 1 3 (w_5 m, R_5 m) * ρ_5 m * ξ1_5 m +
      (F.H_fam 2 2 (w_5 m, R_5 m) / R_5 m) * (ξ0_5 m) ^ 2 +
      2 * (F.H_fam 2 3 (w_5 m, R_5 m) / R_5 m) * ξ0_5 m * ξ1_5 m +
      (F.H_fam 3 3 (w_5 m, R_5 m) / R_5 m) * (ξ1_5 m) ^ 2
  have hH_quot_nn : ∀ m : ℕ, 0 ≤ H_quot m := by
    intro m
    have hnn := div_nonneg (hu4_H (idx5 m)) (pow_nonneg (le_of_lt (hR4_pos (idx5 m))) 3)
    have hsym := fun μ ν => F.H_symm (w_5 m) (hw4_mem (idx5 m)) μ ν (R_5 m) (hR4_Ioo (idx5 m))
    have heq : (∑ μ : Fin 4, ∑ ν : Fin 4,
        F.H_fam μ ν (w_5 m, R_5 m) * u_5 m μ * u_5 m ν) / (R_5 m) ^ 3 = H_quot m := by
      dsimp only [u_5]
      simp only [Fin.sum_univ_four, hu4_0 (idx5 m), hu4_1 (idx5 m),
        hu4_2 (idx5 m), hu4_3 (idx5 m)]
      rw [hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]
      have hR_ne : R_5 m ≠ 0 := ne_of_gt (hR4_pos (idx5 m))
      have hR3_ne : (R_5 m) ^ 3 ≠ 0 := pow_ne_zero 3 hR_ne
      dsimp only [H_quot, ρ_5, ξ0_5, ξ1_5]
      field_simp [hR_ne, hR3_ne]
      ring
    rwa [heq] at hnn
  let c3_st : ℝ :=
    nhekH00_3 U_tot k y_st z0_st z1_st +
      2 * nhekH01_1 U_tot k y_st z0_st z1_st * ρ_st +
      2 * nhekH02_2 U_tot k y_st z0_st z1_st * ξ0_st +
      2 * nhekH03_2 U_tot k y_st z0_st z1_st * ξ1_st +
      2 * nhekH12_0 U_tot k y_st z0_st z1_st * ρ_st * ξ0_st +
      2 * nhekH13_0 U_tot k y_st z0_st z1_st * ρ_st * ξ1_st +
      nhekH22_1 U_tot k y_st z0_st z1_st * ξ0_st ^ 2 +
      2 * nhekH23_1 U_tot k y_st z0_st z1_st * ξ0_st * ξ1_st +
      nhekH33_1 U_tot k y_st z0_st z1_st * ξ1_st ^ 2
  have hH_quot_lim : Tendsto H_quot atTop (nhds c3_st) := by
    have tc2 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
    have h1 := (((((((((hH00_q_lim.add ((tc2.mul hH01_q_lim).mul hρ5_lim)).add
      ((tc2.mul hH02_q_lim).mul hξ0_5_lim)).add
      ((tc2.mul hH03_q_lim).mul hξ1_5_lim)).add
      ((hH11_lim.mul hR5_lim).mul (hρ5_lim.pow 2))).add
      (((tc2.mul hH12_lim).mul hρ5_lim).mul hξ0_5_lim)).add
      (((tc2.mul hH13_lim).mul hρ5_lim).mul hξ1_5_lim)).add
      (hH22_q_lim.mul (hξ0_5_lim.pow 2))).add
      (((tc2.mul hH23_q_lim).mul hξ0_5_lim).mul hξ1_5_lim)).add
      (hH33_q_lim.mul (hξ1_5_lim.pow 2)))
    have hzero_11 : F.H_fam 1 1 (w_star, 0) * 0 * ρ_st ^ 2 = 0 := by ring
    rw [hzero_11, add_zero] at h1
    exact h1
  have hc3_nn : 0 ≤ c3_st := ge_of_tendsto hH_quot_lim (Eventually.of_forall hH_quot_nn)
  have hk_sq : k ^ 2 = 1 := by rcases hk_pm with rfl | rfl <;> norm_num
  have hc3_eq : c3_st = -16 / (U_tot ^ 2 * (1 + y_st ^ 2) ^ 3) := by
    simpa only [c3_st, nhekH00_3, nhekH01_1, nhekH02_2, nhekH03_2,
      nhekH12_0, nhekH13_0, nhekH22_1, nhekH23_1, nhekH33_1,
      nhekOm0_0, nhekOm0_1, nhekOm1_0, nhekOm1_1, nhekOm0, nhekOm1,
      nhekA0, nhekA_0, nhekA_1, nhekS1, nhekS1_0, nhekS1_1,
      nhekS1_00, nhekS1_01, nhekS1_11, nhekYx0, nhekYx1, nhekYxx,
      nhekZ1x0, nhekZ0x1, y_st, z0_st, z1_st] using
      nhek_hessian_c3_eq hU_tot_pos hk_sq (F.Pz_eq w_star hw_star_inter) htang_st horth_st
  have hc3_neg : c3_st < 0 := by
    rw [hc3_eq]
    have hden_pos : 0 < U_tot ^ 2 * (1 + y_st ^ 2) ^ 3 :=
      mul_pos (pow_pos hU_tot_pos 2)
        (pow_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)) 3)
    exact div_neg_of_neg_of_pos (by norm_num) hden_pos
  linarith only [hc3_nn, hc3_neg]


/-! ### 5. Assembly of `DegenerateCollarConvexityPackage4` -/

private lemma isConnected_C_plus_of_grad_ne_zero
    (S : RotatingDegenerateVacuumExterior4)
    {r_tub : ℝ} {W_tub : Set Vec3} {Ξ_inv : Vec3 → Vec3}
    (hrt_pos : 0 < r_tub) (hrt_le : r_tub ≤ 1 / 4)
    (hW_open : IsOpen W_tub)
    (hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_inv W_tub)
    (hmaps_fwd : MapsTo S.collarTubularMap3 (tubShell3 r_tub) W_tub)
    (hmaps_inv : MapsTo Ξ_inv W_tub (tubShell3 r_tub))
    (hleft : ∀ u ∈ tubShell3 r_tub, Ξ_inv (S.collarTubularMap3 u) = u)
    (hright : ∀ q ∈ W_tub, S.collarTubularMap3 (Ξ_inv q) = q)
    (hQ_iff : ∀ q ∈ W_tub, q ∈ S.Q ↔ 1 < euclidNorm3 (Ξ_inv q))
    (hH_iff : ∀ q ∈ W_tub, q ∈ S.horizonSection3 ↔ euclidNorm3 (Ξ_inv q) = 1)
    {W_inv : Set Vec3} {σ_3 : Vec3 → ℝ} {δ₀ δ_th δ_plus : ℝ}
    (hδ_plus_pos : 0 < δ_plus) (hδ_plus_le_th : δ_plus ≤ δ_th) (hδ_th_le : δ_th ≤ δ₀)
    (hWinv_open : IsOpen W_inv) (hWinv_sub_W : W_inv ⊆ W_tub)
    (hH_sub_Winv : S.horizonSection3 ⊆ W_inv)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    (hσ_Q : ∀ q ∈ W_inv, q ∈ S.Q ↔ 0 < σ_3 q)
    (hσ_H : ∀ q ∈ W_inv, q ∈ S.horizonSection3 ↔ σ_3 q = 0)
    (hsublevel_compact : ∀ c : ℝ, 0 ≤ c → c ≤ 2 * δ₀ →
      IsCompact {q ∈ W_inv | |σ_3 q| ≤ c} ∧ IsClosed {q ∈ W_inv | |σ_3 q| ≤ c})
    (hgrad_σ_ne : ∀ q ∈ W_inv ∩ S.Q, σ_3 q ≤ δ_th → fderiv ℝ σ_3 q ≠ 0) :
    IsConnected ({q ∈ W_inv | |σ_3 q| < δ_plus} ∩ S.Q) := by
  let W_col' : Set Vec3 := {q ∈ W_inv | |σ_3 q| < δ_plus}
  let C_plus : Set Vec3 := W_col' ∩ S.Q
  have hW_col'_open : IsOpen W_col' :=
    (continuous_abs.comp_continuousOn hσ_cd.continuousOn).isOpen_inter_preimage
      hWinv_open (isOpen_lt continuous_id continuous_const)
  have hC_plus_open : IsOpen C_plus := hW_col'_open.inter S.isOpen_Q
  have hH_sub_W' : S.horizonSection3 ⊆ W_col' := fun q hq =>
    ⟨hH_sub_Winv hq, by rw [(hσ_H q (hH_sub_Winv hq)).mp hq, abs_zero]; exact hδ_plus_pos⟩
  have hK_sph : IsCompact unitSphere3 := by
    rw [← hemiCap3_cover]; exact (isCompact_hemiCap3 0).union (isCompact_hemiCap3 1)
  have hconn_sph : IsConnected unitSphere3 := by
    simpa using (isPathConnected_unitSphere3_diff_finite (F := ∅) Set.finite_empty).isConnected
  -- Uniform thin exterior tubular shell `U_shell ⊆ C_plus`
  have hex_rsh : ∃ r_sh : ℝ, 0 < r_sh ∧ r_sh ≤ r_tub ∧
      ∀ w ∈ unitSphere3, ∀ t ∈ Set.Ioo (0 : ℝ) r_sh,
        S.collarTubularMap3 ((1 + t) • w) ∈ W_col' := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ (w : Vec3) (t : ℝ),
        w ∈ unitSphere3 ∧ t ∈ Set.Ioo (0 : ℝ) (r_tub / ((n : ℝ) + 1)) ∧
        S.collarTubularMap3 ((1 + t) • w) ∉ W_col' := by
      intro n
      have hp : 0 < r_tub / ((n : ℝ) + 1) := div_pos hrt_pos (by positivity)
      have hl : r_tub / ((n : ℝ) + 1) ≤ r_tub :=
        div_le_self (le_of_lt hrt_pos) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])
      rcases hno _ hp hl with ⟨w, hw, t, ht, hnot⟩
      exact ⟨w, t, hw, ht, hnot⟩
    choose w_n t_n hw_n ht_n hnot_n using hseq
    obtain ⟨w₀, hw₀_sph, φ, hφ_mono, hw_lim⟩ := hK_sph.tendsto_subseq hw_n
    have ht_lim : Tendsto (fun m => t_n (φ m)) atTop (nhds 0) := by
      have hbd : Tendsto (fun m : ℕ => r_tub / (((φ m : ℕ) : ℝ) + 1)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using (tendsto_const_nhds (x := r_tub)).div_atTop (h1.comp hφ_mono.tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbd
        (fun m => le_of_lt (ht_n (φ m)).1) (fun m => le_of_lt (ht_n (φ m)).2)
    have hu_lim : Tendsto (fun m => (1 + t_n (φ m)) • w_n (φ m)) atTop (nhds w₀) := by
      simpa using (ht_lim.const_add (1 : ℝ)).smul hw_lim
    have hw₀_ext : w₀ ∈ exteriorBall3 (1 / 2 : ℝ) := by
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w₀
      have h1 : euclidNormSq3 w₀ = 1 := hw₀_sph
      rw [h1]; norm_num
    have hq_lim : Tendsto (fun m => S.collarTubularMap3 ((1 + t_n (φ m)) • w_n (φ m)))
        atTop (nhds (S.collarTubularMap3 w₀)) :=
      (S.contDiffOn_collarTubularMap3.continuousOn.continuousAt
        ((isOpen_exteriorBall3 _).mem_nhds hw₀_ext)).tendsto.comp hu_lim
    have hq0_W' : S.collarTubularMap3 w₀ ∈ W_col' := by
      rw [S.collarTubularMap3_on_unitSphere3 hw₀_sph]
      exact hH_sub_W' ⟨w₀, hw₀_sph, rfl⟩
    obtain ⟨m, hm⟩ := (hq_lim.eventually (hW_col'_open.mem_nhds hq0_W')).exists
    exact hnot_n (φ m) hm
  obtain ⟨r_sh, hr_sh_pos, hr_sh_le, hr_sh_mem⟩ := hex_rsh
  let Φ_sh : Vec3 × ℝ → Vec3 := fun p => S.collarTubularMap3 ((1 + p.2) • p.1)
  let U_shell : Set Vec3 := Φ_sh '' (unitSphere3 ×ˢ Set.Ioo (0 : ℝ) r_sh)
  have hU_shell_sub : U_shell ⊆ C_plus := by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    have hw1 : euclidNormSq3 w = 1 := hw
    have hc : 0 < 1 + t := by linarith [ht.1]
    have hnorm_wt : euclidNorm3 ((1 + t) • w) = 1 + t := by
      unfold euclidNorm3
      rw [euclidNormSq3_smul, hw1, mul_one, Real.sqrt_sq (le_of_lt hc)]
    have hsh_wt : (1 + t) • w ∈ tubShell3 r_tub := by
      change |euclidNorm3 ((1 + t) • w) - 1| < r_tub
      rw [hnorm_wt, add_sub_cancel_left, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 hr_sh_le
    have hq_Wtub : Φ_sh (w, t) ∈ W_tub := hmaps_fwd hsh_wt
    have hq_Q : Φ_sh (w, t) ∈ S.Q := by
      rw [hQ_iff _ hq_Wtub, hleft _ hsh_wt, hnorm_wt]
      linarith [ht.1]
    exact ⟨hr_sh_mem w hw t ht, hq_Q⟩
  have hU_shell_conn : IsConnected U_shell := by
    have hmap_cont : ContinuousOn Φ_sh (unitSphere3 ×ˢ Set.Ioo (0 : ℝ) r_sh) := by
      refine S.contDiffOn_collarTubularMap3.continuousOn.comp
        (((continuous_const.add continuous_snd).smul continuous_fst).continuousOn) ?_
      rintro ⟨w, t⟩ ⟨hw, ht⟩
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 ((1 + t) • w)
      have hw1 : euclidNormSq3 w = 1 := hw
      rw [euclidNormSq3_smul, hw1, mul_one]
      nlinarith [ht.1]
    exact (hconn_sph.prod (isConnected_Ioo hr_sh_pos)).image Φ_sh hmap_cont
  -- Every connected component `D` of `C_plus` intersects `U_shell`
  have hcomp_meets_shell : ∀ q₀ ∈ C_plus,
      (connectedComponentIn C_plus q₀ ∩ U_shell).Nonempty := by
    intro q₀ hq₀
    let D : Set Vec3 := connectedComponentIn C_plus q₀
    have hq₀_D : q₀ ∈ D := mem_connectedComponentIn hq₀
    have hD_sub : D ⊆ C_plus := connectedComponentIn_subset C_plus q₀
    have hD_open : IsOpen D := hC_plus_open.connectedComponentIn
    have hδ_le_2 : δ_plus ≤ 2 * δ₀ := by
      have h0 : 0 ≤ δ₀ := le_trans (le_of_lt hδ_plus_pos) (hδ_plus_le_th.trans hδ_th_le)
      linarith [hδ_plus_le_th, hδ_th_le]
    let K_plus : Set Vec3 := {q ∈ W_inv | |σ_3 q| ≤ δ_plus}
    obtain ⟨hKp_cpt, hKp_closed⟩ := hsublevel_compact δ_plus (le_of_lt hδ_plus_pos) hδ_le_2
    have hclD_sub : closure D ⊆ K_plus :=
      closure_minimal (hD_sub.trans fun _ hq => ⟨hq.1.1, le_of_lt hq.1.2⟩) hKp_closed
    have hclD_cpt : IsCompact (closure D) :=
      hKp_cpt.of_isClosed_subset isClosed_closure hclD_sub
    obtain ⟨p_min, hp_cl, hp_min⟩ := hclD_cpt.exists_isMinOn ⟨q₀, subset_closure hq₀_D⟩
      (hσ_cd.continuousOn.mono fun _ hy => (hclD_sub hy).1)
    have hp_min_le : ∀ y ∈ closure D, σ_3 p_min ≤ σ_3 y := isMinOn_iff.mp hp_min
    have hp_Winv : p_min ∈ W_inv := (hclD_sub hp_cl).1
    have hp_σ_nn : 0 ≤ σ_3 p_min := by
      obtain ⟨u_seq, hu_D, hu_lim⟩ := mem_closure_iff_seq_limit.mp hp_cl
      have hσu_lim : Tendsto (fun n => σ_3 (u_seq n)) atTop (nhds (σ_3 p_min)) :=
        (hσ_cd.continuousOn.continuousAt (hWinv_open.mem_nhds hp_Winv)).tendsto.comp hu_lim
      exact ge_of_tendsto hσu_lim (Eventually.of_forall fun n =>
        le_of_lt ((hσ_Q _ (hD_sub (hu_D n)).1.1).mp (hD_sub (hu_D n)).2))
    have hp_σ_lt : σ_3 p_min < δ_plus := by
      have hq₀_pos : 0 < σ_3 q₀ := (hσ_Q q₀ hq₀.1.1).mp hq₀.2
      have hq₀_lt : σ_3 q₀ < δ_plus := by
        have h := hq₀.1.2; rwa [abs_of_pos hq₀_pos] at h
      exact lt_of_le_of_lt (hp_min_le q₀ (subset_closure hq₀_D)) hq₀_lt
    have hp_σ_0 : σ_3 p_min = 0 := by
      rcases eq_or_lt_of_le hp_σ_nn with h0 | hpos
      · exact h0.symm
      · exfalso
        have hp_Q : p_min ∈ S.Q := (hσ_Q p_min hp_Winv).mpr hpos
        have hp_C : p_min ∈ C_plus :=
          ⟨⟨hp_Winv, by rwa [abs_of_pos hpos]⟩, hp_Q⟩
        let D' : Set Vec3 := connectedComponentIn C_plus p_min
        have hD'_open : IsOpen D' := hC_plus_open.connectedComponentIn
        obtain ⟨z, hz_D', hz_D⟩ :=
          mem_closure_iff.mp hp_cl D' hD'_open (mem_connectedComponentIn hp_C)
        have hD_eq : D' = D :=
          (connectedComponentIn_eq hz_D').trans (connectedComponentIn_eq hz_D).symm
        have hp_D : p_min ∈ D := by rw [← hD_eq]; exact mem_connectedComponentIn hp_C
        have hloc_min : IsLocalMin σ_3 p_min :=
          Filter.eventually_of_mem (hD_open.mem_nhds hp_D) fun y hy =>
            hp_min_le y (subset_closure hy)
        exact hgrad_σ_ne p_min ⟨hp_Winv, hp_Q⟩
          (le_of_lt (lt_of_lt_of_le hp_σ_lt hδ_plus_le_th)) hloc_min.fderiv_eq_zero
    have hp_H : p_min ∈ S.horizonSection3 := (hσ_H p_min hp_Winv).mpr hp_σ_0
    have hp_Wtub : p_min ∈ W_tub := hWinv_sub_W hp_Winv
    have hp_norm1 : euclidNorm3 (Ξ_inv p_min) = 1 := (hH_iff p_min hp_Wtub).mp hp_H
    let V_min : Set Vec3 := {q ∈ W_tub | euclidNorm3 (Ξ_inv q) < 1 + r_sh}
    have hV_min_open : IsOpen V_min := by
      have hnc : ContinuousOn (fun q => euclidNorm3 (Ξ_inv q)) W_tub :=
        (contDiffOn_euclidNorm3.comp hinv_cd
          (hmaps_inv.mono_right (tubShell3_sub_exteriorBall3_half
            (hrt_le.trans (by norm_num))))).continuousOn
      exact hnc.isOpen_inter_preimage hW_open (isOpen_lt continuous_id continuous_const)
    have hp_Vmin : p_min ∈ V_min := ⟨hp_Wtub, by rw [hp_norm1]; linarith [hr_sh_pos]⟩
    obtain ⟨q_hit, hq_Vmin, hq_D⟩ := mem_closure_iff.mp hp_cl V_min hV_min_open hp_Vmin
    refine ⟨q_hit, hq_D, ?_⟩
    have hq_C : q_hit ∈ C_plus := hD_sub hq_D
    have hq_Wtub : q_hit ∈ W_tub := hq_Vmin.1
    let u_hit : Vec3 := Ξ_inv q_hit
    have hu_ext : u_hit ∈ exteriorBall3 (1 / 2 : ℝ) :=
      tubShell3_sub_exteriorBall3_half (hrt_le.trans (by norm_num)) (hmaps_inv hq_Wtub)
    have hu_pos : 0 < euclidNorm3 u_hit := euclidNorm3_pos_of_mem_exteriorBall3 hu_ext
    have hu_gt1 : 1 < euclidNorm3 u_hit := (hQ_iff q_hit hq_Wtub).mp hq_C.2
    let w_hit : Vec3 := radialProj3 u_hit
    let t_hit : ℝ := euclidNorm3 u_hit - 1
    have hw_hit_sph : w_hit ∈ unitSphere3 :=
      radialProj3_mem_unitSphere3 (euclidNormSq3_pos_of_mem_exteriorBall3 hu_ext)
    have ht_hit_Ioo : t_hit ∈ Set.Ioo (0 : ℝ) r_sh :=
      ⟨by dsimp only [t_hit]; linarith, by dsimp only [t_hit]; linarith [hq_Vmin.2]⟩
    refine ⟨(w_hit, t_hit), ⟨hw_hit_sph, ht_hit_Ioo⟩, ?_⟩
    dsimp only [Φ_sh, w_hit, t_hit, radialProj3]
    rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ (ne_of_gt hu_pos), one_smul]
    exact hright q_hit hq_Wtub
  obtain ⟨y₀, hy₀_U⟩ := hU_shell_conn.nonempty
  have hy₀_C : y₀ ∈ C_plus := hU_shell_sub hy₀_U
  have hC_eq : C_plus = connectedComponentIn C_plus y₀ := by
    ext q
    constructor
    · intro hq
      obtain ⟨z, hz_D, hz_U⟩ := hcomp_meets_shell q hq
      have hsub_z : U_shell ⊆ connectedComponentIn C_plus z :=
        hU_shell_conn.isPreconnected.subset_connectedComponentIn hz_U hU_shell_sub
      have hy₀_z : y₀ ∈ connectedComponentIn C_plus z := hsub_z hy₀_U
      have heq1 : connectedComponentIn C_plus z = connectedComponentIn C_plus q :=
        (connectedComponentIn_eq hz_D).symm
      have heq2 : connectedComponentIn C_plus y₀ = connectedComponentIn C_plus z :=
        (connectedComponentIn_eq hy₀_z).symm
      rw [heq2, heq1]
      exact mem_connectedComponentIn hq
    · intro hq
      exact connectedComponentIn_subset C_plus y₀ hq
  change IsConnected C_plus
  rw [hC_eq]
  exact isConnected_connectedComponentIn_iff.mpr hy₀_C

private lemma periodic_C_plus_flow_of_collar
    (S : RotatingDegenerateVacuumExterior4)
    {u_south : Vec3} (hu_south : u_south ∈ unitSphere3) (hZ_south : S.sphereGen3 u_south = 0)
    {r_tub : ℝ} {W_tub : Set Vec3} {Ξ_inv : Vec3 → Vec3}
    (hrt_pos : 0 < r_tub)
    (hmaps_fwd : MapsTo S.collarTubularMap3 (tubShell3 r_tub) W_tub)
    (hleft : ∀ u ∈ tubShell3 r_tub, Ξ_inv (S.collarTubularMap3 u) = u)
    (hQ_iff : ∀ q ∈ W_tub, q ∈ S.Q ↔ 1 < euclidNorm3 (Ξ_inv q))
    {W_col' : Set Vec3}
    (hW_col'_open : IsOpen W_col') (hW_col'_sub : W_col' ⊆ S.W_col)
    (hH_sub_W_col' : S.horizonSection3 ⊆ W_col')
    (hW_col'_flow : ∀ α : ℝ, ∀ q ∈ W_col', S.spatialFlow3 α q ∈ W_col') :
    IsEffectivePeriodicKillingFlow4 S.Z_col S.Φ_col S.g
      (stationaryCylinder4 (W_col' ∩ S.Q)) := by
  let C_plus : Set Vec3 := W_col' ∩ S.Q
  have hC_sub_col : stationaryCylinder4 C_plus ⊆ stationaryCylinder4 S.W_col :=
    fun _ hx => hW_col'_sub hx.1
  have hC_flow_maps : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 C_plus,
      S.Φ_col θ x ∈ stationaryCylinder4 C_plus := by
    intro θ x hx
    change spatialProj4 (S.Φ_col θ x) ∈ W_col' ∩ S.Q
    rw [S.spatialProj4_Φ_col θ (hC_sub_col hx)]
    exact ⟨hW_col'_flow θ _ hx.1,
      S.spatialFlow3_preserves_Q_inter_collar θ (hW_col'_sub hx.1) hx.2⟩
  refine {
    killing := {
      smooth := fun μ => (S.periodic_collar_flow.killing.smooth μ).mono hC_sub_col
      killing := fun x hx => S.periodic_collar_flow.killing.killing x (hC_sub_col hx)
    }
    commutes_stationary := fun x hx =>
      S.periodic_collar_flow.commutes_stationary x (hC_sub_col hx)
    flow_smooth := fun μ =>
      (S.periodic_collar_flow.flow_smooth μ).mono fun _ hp => ⟨hp.1, hC_sub_col hp.2⟩
    flow_maps := hC_flow_maps
    flow_zero := fun x hx => S.periodic_collar_flow.flow_zero x (hC_sub_col hx)
    flow_add := fun θ₁ θ₂ x hx =>
      S.periodic_collar_flow.flow_add θ₁ θ₂ x (hC_sub_col hx)
    flow_stationary := fun θ s x hx =>
      S.periodic_collar_flow.flow_stationary θ s x (hC_sub_col hx)
    flow_generator := fun x hx =>
      S.periodic_collar_flow.flow_generator x (hC_sub_col hx)
    flow_period := fun x hx =>
      S.periodic_collar_flow.flow_period x (hC_sub_col hx)
    effective_period := ?_
  }
  intro θ hθ_pos hθ_lt
  -- Step 1: `S.sphereFlow3 θ` cannot fix every point of `unitSphere3`
  have hex_w : ∃ w ∈ unitSphere3, S.sphereFlow3 θ w ≠ w := by
    by_contra hno
    push Not at hno
    obtain ⟨e₁, e₂, he₁_orth, he₂_orth, he₁_unit, he₂_unit, he₁_e₂, hdet_pos, _⟩ :=
      S.exists_oriented_orthonormal_tangent_frame hu_south
    obtain ⟨m', hm'_pm1, hm'_fderiv⟩ :=
      S.pole_rotation_weight_pm_one hu_south hZ_south
        he₁_orth he₂_orth he₁_unit he₂_unit he₁_e₂ hdet_pos
    have hsh_s : u_south ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hu_south
    have hflow_d : DifferentiableAt ℝ (S.sphereFlow3 θ) u_south :=
      ((S.contDiffAt_sphereFlow3_fixed_angle θ hsh_s).of_le
        (by simp)).differentiableAt one_ne_zero
    have hat : HasFDerivAt (S.sphereFlow3 θ) (fderiv ℝ (S.sphereFlow3 θ) u_south)
        (unitSphere3Curve u_south e₁ 0) := by
      rw [unitSphere3Curve_zero]; exact hflow_d.hasFDerivAt
    have hcomp_d : HasDerivAt
        (fun t : ℝ => S.sphereFlow3 θ (unitSphere3Curve u_south e₁ t))
        (fderiv ℝ (S.sphereFlow3 θ) u_south e₁) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (l := S.sphereFlow3 θ)
        (f := unitSphere3Curve u_south e₁) hat (hasDerivAt_unitSphere3Curve u_south e₁)
    have hcurve_eq :
        (fun t : ℝ => S.sphereFlow3 θ (unitSphere3Curve u_south e₁ t)) =
          unitSphere3Curve u_south e₁ := by
      ext t k
      rw [hno _ (unitSphere3Curve_mem hu_south he₁_orth t)]
    rw [hcurve_eq] at hcomp_d
    have hfd_eq : fderiv ℝ (S.sphereFlow3 θ) u_south e₁ = e₁ :=
      hcomp_d.unique (hasDerivAt_unitSphere3Curve u_south e₁)
    have hrot1 := (hm'_fderiv θ).1
    rw [hfd_eq] at hrot1
    have hpair := congr_arg (bilinForm3 (S.sphereMetric3 u_south) e₁) hrot1
    have hexp : bilinForm3 (S.sphereMetric3 u_south) e₁
        (rotMat2 ((m' : ℝ) * θ) 0 0 • e₁ + rotMat2 ((m' : ℝ) * θ) 1 0 • e₂) =
        rotMat2 ((m' : ℝ) * θ) 0 0 * quadForm3 (S.sphereMetric3 u_south) e₁ +
          rotMat2 ((m' : ℝ) * θ) 1 0 * bilinForm3 (S.sphereMetric3 u_south) e₁ e₂ := by
      unfold quadForm3 bilinForm3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    change quadForm3 (S.sphereMetric3 u_south) e₁ = _ at hpair
    rw [hexp, he₁_unit, he₁_e₂, mul_one, mul_zero, add_zero] at hpair
    dsimp only [rotMat2, Matrix.of_apply, Matrix.cons_val_zero] at hpair
    have hcos_θ : Real.cos θ = 1 := by
      rcases hm'_pm1 with rfl | rfl
      · simpa using hpair.symm
      · simpa [Real.cos_neg] using hpair.symm
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (half_pos hθ_pos) (by linarith)
    have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 : θ = 2 * (θ / 2) := by ring
      have hcs := Real.sin_sq_add_cos_sq (θ / 2)
      conv_lhs => rw [h2, Real.cos_two_mul]
      linarith
    nlinarith [sq_pos_of_pos hsin_pos]
  obtain ⟨w, hw_sph, hw_ne⟩ := hex_w
  -- Step 2: Perturb `q₀ = S.Ψ₃ w ∈ S.horizonSection3 ⊆ W_col'` radially outward into `C_plus`
  let q₀ : Vec3 := S.Ψ₃ w
  have hq₀_H : q₀ ∈ S.horizonSection3 := ⟨w, hw_sph, rfl⟩
  have hq₀_W' : q₀ ∈ W_col' := hH_sub_W_col' hq₀_H
  have hq₀_col : q₀ ∈ S.W_col := hW_col'_sub hq₀_W'
  have hflow_q₀ : S.spatialFlow3 θ q₀ ≠ q₀ := by
    intro heq
    apply hw_ne
    have hsh : w ∈ S.sphereShell3 := S.unitSphere3_sub_sphereShell3 hw_sph
    have hsp1 : spatialProj4 (S.Φ_col θ (S.horizonEmbed4 w)) = S.spatialFlow3 θ q₀ := by
      rw [S.spatialProj4_Φ_col θ (S.horizonEmbed4_maps_collar hsh),
          S.spatialProj4_horizonEmbed4 w]
    have hsp2 : spatialProj4 (S.Φ_col θ (S.horizonEmbed4 w)) = S.Ψ₃ (S.sphereFlow3 θ w) := by
      rw [S.Φ_col_horizonEmbed4 θ hsh, S.spatialProj4_horizonEmbed4]
    have hΨ_eq : S.Ψ₃ (S.sphereFlow3 θ w) = S.Ψ₃ w := hsp2.symm.trans (hsp1.trans heq)
    have hw'_rin : S.sphereFlow3 θ w ∈ exteriorBall3 S.r_in :=
      S.unitSphere3_sub_exteriorBall3_r_in (S.sphereFlow3_preserves_unitSphere3 θ hw_sph)
    have hw_rin : w ∈ exteriorBall3 S.r_in := S.unitSphere3_sub_exteriorBall3_r_in hw_sph
    have := congr_arg S.Ψ₃_inv hΨ_eq
    rwa [S.Ψ₃_left_inv _ hw'_rin, S.Ψ₃_left_inv _ hw_rin] at this
  let γ_r : ℝ → Vec3 := fun t => S.collarTubularMap3 ((1 + t) • w)
  have hγ0 : γ_r 0 = q₀ := by
    dsimp only [γ_r, q₀]
    rw [add_zero, one_smul, S.collarTubularMap3_on_unitSphere3 hw_sph]
  have hw_ext : w ∈ exteriorBall3 (1 / 2 : ℝ) := by
    change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
    have h1 : euclidNormSq3 w = 1 := hw_sph
    rw [h1]; norm_num
  have hγ_cont0 : ContinuousAt γ_r 0 := by
    have hin : ContinuousAt (fun t : ℝ => (1 + t) • w) 0 :=
      ((continuous_const.add continuous_id).smul continuous_const).continuousAt
    have hat : ContinuousAt S.collarTubularMap3 ((1 + (0 : ℝ)) • w) := by
      rw [add_zero, one_smul]
      exact S.contDiffOn_collarTubularMap3.continuousOn.continuousAt
        ((isOpen_exteriorBall3 _).mem_nhds hw_ext)
    exact ContinuousAt.comp (g := S.collarTubularMap3) (f := fun t : ℝ => (1 + t) • w) hat hin
  have hflow_θ_cont : ContinuousAt (S.spatialFlow3 θ) q₀ := by
    have h1 : ContinuousAt (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2) (θ, q₀) :=
      S.contDiffOn_spatialFlow3_vec.continuousOn.continuousAt
        ((isOpen_univ.prod S.W_col_open).mem_nhds ⟨trivial, hq₀_col⟩)
    exact h1.comp (continuous_const.prodMk continuous_id).continuousAt
  have hdiff_cont0 : ContinuousAt (fun t : ℝ => S.spatialFlow3 θ (γ_r t)) 0 := by
    have hat : ContinuousAt (S.spatialFlow3 θ) (γ_r 0) := by
      rw [hγ0]; exact hflow_θ_cont
    exact ContinuousAt.comp (g := S.spatialFlow3 θ) (f := γ_r) hat hγ_cont0
  have hev_W' : ∀ᶠ t : ℝ in nhds 0, γ_r t ∈ W_col' :=
    hγ_cont0.eventually (hW_col'_open.mem_nhds (by rw [hγ0]; exact hq₀_W'))
  have hev_ne : ∀ᶠ t : ℝ in nhds 0, S.spatialFlow3 θ (γ_r t) ≠ γ_r t := by
    have hne0 : S.spatialFlow3 θ (γ_r 0) - γ_r 0 ≠ 0 :=
      sub_ne_zero.mpr (by rw [hγ0]; exact hflow_q₀)
    exact ((hdiff_cont0.sub hγ_cont0).eventually (isOpen_ne.mem_nhds hne0)).mono
      fun _ ht => sub_ne_zero.mp ht
  obtain ⟨r_p, hr_p_pos, hball_p⟩ := Metric.eventually_nhds_iff.mp (hev_W'.and hev_ne)
  let t₀ : ℝ := min (r_tub / 2) (r_p / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hrt_pos) (half_pos hr_p_pos)
  have ht₀_lt_tub : t₀ < r_tub := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrt_pos)
  have ht₀_dist : dist t₀ 0 < r_p := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_p_pos)
  obtain ⟨hγ_W', hγ_ne⟩ := hball_p ht₀_dist
  have hsh_t₀ : (1 + t₀) • w ∈ tubShell3 r_tub := by
    change |euclidNorm3 ((1 + t₀) • w) - 1| < r_tub
    have hw1 : euclidNormSq3 w = 1 := hw_sph
    unfold euclidNorm3
    rw [euclidNormSq3_smul, hw1, mul_one,
        Real.sqrt_sq (by linarith [ht₀_pos]), add_sub_cancel_left, abs_of_pos ht₀_pos]
    exact ht₀_lt_tub
  have hγ_Q : γ_r t₀ ∈ S.Q := by
    have hW : γ_r t₀ ∈ W_tub := hmaps_fwd hsh_t₀
    rw [hQ_iff _ hW, hleft _ hsh_t₀]
    have hw1 : euclidNormSq3 w = 1 := hw_sph
    unfold euclidNorm3
    rw [euclidNormSq3_smul, hw1, mul_one, Real.sqrt_sq (by linarith [ht₀_pos])]
    linarith [ht₀_pos]
  let x₀ : Vec4 := spacetimePoint4 0 (γ_r t₀)
  have hx₀_C : x₀ ∈ stationaryCylinder4 C_plus :=
    (mem_stationaryCylinder4_spacetimePoint4 C_plus 0 (γ_r t₀)).mpr ⟨hγ_W', hγ_Q⟩
  refine ⟨x₀, hx₀_C, fun hfix => hγ_ne ?_⟩
  have hsp := congr_arg spatialProj4 hfix
  rw [S.spatialProj4_Φ_col θ (hC_sub_col hx₀_C), spatialProj4_spacetimePoint4] at hsp
  exact hsp

set_option maxHeartbeats 400000 in
private lemma exists_orbit_area_pos_in_C_plus_of_nhek
    (S : RotatingDegenerateVacuumExterior4)
    {U_H y_S : Vec3 → ℝ} {U_tot k : ℝ}
    (hU_tot_pos : 0 < U_tot) (hk_pm : k = 1 ∨ k = -1)
    (hU_hd : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.horizonMomentOneForm3 y) y)
    (hy_def : ∀ y : Vec3, y_S y = 1 - 2 * U_H y / U_tot)
    (hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ)))
    (hy_bounds : ∀ w ∈ unitSphere3, -1 ≤ y_S w ∧ y_S w ≤ 1)
    (hP_sph : ∀ w ∈ unitSphere3,
      S.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2))
    (hZ_zero_iff : ∀ w ∈ unitSphere3, S.sphereGen3 w = 0 ↔ (y_S w = 1 ∨ y_S w = -1))
    (hBφ_sph : ∀ w ∈ unitSphere3,
      S.horizonTwistAxial3 w = 4 * k * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) ^ 2)
    (hω_sph : ∀ w ∈ unitSphere3, ∀ X_3 : Vec3, (∑ j : Fin 3, w j * X_3 j) = 0 →
      S.horizonTwistForm3 w X_3 =
        -(2 * y_S w / (1 + y_S w ^ 2)) * (fderiv ℝ y_S w X_3) +
        (4 * k / (U_tot * (1 + y_S w ^ 2))) *
          bilinForm3 (S.sphereMetric3 w) (S.sphereGen3 w) X_3)
    (hA_sph : ∀ w ∈ unitSphere3,
      S.horizonRedshiftCoeff3 w =
        4 * (y_S w ^ 4 + 6 * y_S w ^ 2 - 3) / (U_tot * (1 + y_S w ^ 2) ^ 3))
    {r_tub : ℝ} {W_tub : Set Vec3} {Ξ_inv : Vec3 → Vec3}
    (hrt_pos : 0 < r_tub)
    (hmaps_fwd : MapsTo S.collarTubularMap3 (tubShell3 r_tub) W_tub)
    (hleft : ∀ u ∈ tubShell3 r_tub, Ξ_inv (S.collarTubularMap3 u) = u)
    (hQ_iff : ∀ q ∈ W_tub, q ∈ S.Q ↔ 1 < euclidNorm3 (Ξ_inv q))
    {W_inv W_col' : Set Vec3} {σ_3 : Vec3 → ℝ}
    (hWinv_open : IsOpen W_inv) (hWinv_sub_col : W_inv ⊆ S.W_col)
    (hH_sub_Winv : S.horizonSection3 ⊆ W_inv)
    (hWinv_flow : ∀ α : ℝ, ∀ q ∈ W_inv, S.spatialFlow3 α q ∈ W_inv)
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_3 W_inv)
    (hσ_flow : ∀ α : ℝ, ∀ q ∈ W_inv, σ_3 (S.spatialFlow3 α q) = σ_3 q)
    (hσ_H : ∀ q ∈ W_inv, q ∈ S.horizonSection3 ↔ σ_3 q = 0)
    (hσ_3_rad : ∀ w ∈ unitSphere3,
      fderiv ℝ σ_3 (S.Ψ₃ w) (spatialProj4 (S.outwardNull4 w)) = 1 / (1 + (y_S w) ^ 2))
    (hW_col'_open : IsOpen W_col') (hW_col'_sub : W_col' ⊆ S.W_col)
    (hH_sub_W_col' : S.horizonSection3 ⊆ W_col') :
    ∃ x_pos ∈ stationaryCylinder4 (W_col' ∩ S.Q),
      S.Z_col x_pos ≠ 0 ∧ 0 < orbitAreaInvariant4 stationaryVec4 S.Z_col S.g x_pos := by
  let C_plus : Set Vec3 := W_col' ∩ S.Q
  obtain ⟨w₀, hw₀_sph, hw₀_ne⟩ := S.isPathConnected_regSphere3.nonempty
  let y₀ : ℝ := y_S w₀
  have hy₀_not_pm1 : ¬(y₀ = 1 ∨ y₀ = -1) :=
    fun h => hw₀_ne ((hZ_zero_iff w₀ hw₀_sph).mpr h)
  have hy₀_bd := hy_bounds w₀ hw₀_sph
  have h1my₀_pos : 0 < 1 - y₀ ^ 2 := by
    have hlt1 : y₀ < 1 := lt_of_le_of_ne hy₀_bd.2 fun h => hy₀_not_pm1 (Or.inl h)
    have hgt1 : -1 < y₀ := lt_of_le_of_ne hy₀_bd.1 fun h => hy₀_not_pm1 (Or.inr h.symm)
    nlinarith
  have hw₀_cov : w₀ ∈ hemiCap3 0 ∪ hemiCap3 1 := by
    rw [hemiCap3_cover]; exact hw₀_sph
  have hi_ex : ∃ i : Fin 2, w₀ ∈ hemiCap3 i := by
    rcases hw₀_cov with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  obtain ⟨i, hw₀_cap⟩ := hi_ex
  obtain ⟨F⟩ := exists_corot_hemisphere_ray_family S hU_tot_pos hU_hd hy_def hy_cd
    hP_sph hBφ_sph hω_sph hA_sph hWinv_open hWinv_sub_col hH_sub_Winv hWinv_flow
    hσ_cd hσ_flow hσ_H hσ_3_rad i
  have hw₀_inter : w₀ ∈ F.U_cap ∩ unitSphere3 := ⟨F.cap_sub hw₀_cap, hw₀_sph⟩
  let r_small : ℝ := min (r_tub / 2) (F.r₁ / 2)
  have hrs_pos : 0 < r_small := lt_min (half_pos hrt_pos) (half_pos F.r₁_pos)
  have hrs_lt_tub : r_small < r_tub := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrt_pos)
  have hrs_lt_r1 : r_small < F.r₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self F.r₁_pos)
  let w_seq : ℕ → Vec3 := fun _ => w₀
  let R_seq : ℕ → ℝ := fun n => r_small / ((n : ℝ) + 2)
  have hw_lim : Tendsto w_seq atTop (nhds w₀) := tendsto_const_nhds
  have hR_lim : Tendsto R_seq atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [R_seq] using (tendsto_const_nhds (x := r_small)).div_atTop h1
  have hR_pos : ∀ n : ℕ, 0 < R_seq n := fun _ => div_pos hrs_pos (by positivity)
  have hR_lt_rs : ∀ n : ℕ, R_seq n < r_small := fun n =>
    div_lt_self hrs_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))])
  have hev_ray : ∀ᶠ n in atTop, w_seq n ∈ F.U_cap ∩ unitSphere3 ∧ 0 < R_seq n ∧ R_seq n < F.r₁ :=
    Eventually.of_forall fun n => ⟨hw₀_inter, hR_pos n, (hR_lt_rs n).trans hrs_lt_r1⟩
  -- Quotient limits for `τ_fam 0 / R` and `h_fam 0 0 / R²`
  have hτ0_q_lim : Tendsto (fun n => F.τ_fam 0 (w_seq n, R_seq n) / R_seq n) atTop
      (nhds (S.Ω_rot * (4 * k * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) ^ 2))) := by
    have h1 := mvt_quotient_tendsto_one F.U_cap_open F.r₁_pos (F.τ_cd 0) F.τ0_0
      hw₀_inter hw_lim hR_lim hev_ray
    rwa [F.dr_τ0_0 w₀ hw₀_inter] at h1
  have hh00_0 : ∀ w ∈ F.U_cap ∩ unitSphere3, F.h_fam 0 0 (w, 0) = 0 := fun w hw => by
    simpa [corotNullNormalMat4] using F.h0_eq w hw 0 0
  have hh00_q_lim : Tendsto (fun n => F.h_fam 0 0 (w_seq n, R_seq n) / (R_seq n) ^ 2) atTop
      (nhds (-nhekA0 U_tot y₀)) := by
    have h1 := mvt_quotient_tendsto_two F.U_cap_open F.r₁_pos (F.h_cd 0 0) hh00_0 F.dr_h00_0
      hw₀_inter hw_lim hR_lim hev_ray
    rwa [F.ddr_h00_0 w₀ hw₀_inter] at h1
  -- Continuity of `z_seq n = S.transverseJet4 w₀ (R_seq n)` and `killingNorm4 stationaryVec4 S.g`
  let z_seq : ℕ → Vec4 := fun n => S.transverseJet4 w₀ (R_seq n)
  let z₀ : Vec4 := S.transverseJet4 w₀ 0
  have hz_lim : Tendsto z_seq atTop (nhds z₀) := by
    have hw₀_out : w₀ ∈ S.outwardShell3 := S.unitSphere3_sub_outwardShell3 hw₀_sph
    have hat : ContinuousAt (fun p : Vec3 × ℝ => S.transverseJet4 p.1 p.2) (w₀, (0 : ℝ)) :=
      ContinuousOn.continuousAt (x := (w₀, (0 : ℝ))) S.contDiffOn_transverseJet4.continuousOn
        ((S.isOpen_outwardShell3.prod isOpen_univ).mem_nhds ⟨hw₀_out, trivial⟩)
    exact (hat.tendsto.comp (hw_lim.prodMk_nhds hR_lim)).congr fun _ => rfl
  have hsp_jet : ∀ R : ℝ, 0 ≤ R →
      spatialProj4 (S.transverseJet4 w₀ R) = S.collarTubularMap3 ((1 + R) • w₀) := by
    intro R hR
    have hc : 0 < 1 + R := by linarith
    have hw1 : euclidNormSq3 w₀ = 1 := hw₀_sph
    have hrad : radialProj3 ((1 + R) • w₀) = w₀ := by
      rw [radialProj3_smul_pos hc, radialProj3_eq_self hw₀_sph]
    have hnorm : euclidNorm3 ((1 + R) • w₀) - 1 = R := by
      unfold euclidNorm3
      rw [euclidNormSq3_smul, hw1, mul_one, Real.sqrt_sq (le_of_lt hc), add_sub_cancel_left]
    unfold collarTubularMap3
    rw [hrad, hnorm]
  have hsp_z₀ : spatialProj4 z₀ = S.Ψ₃ w₀ := by
    dsimp only [z₀]
    rw [hsp_jet 0 le_rfl, add_zero, one_smul, S.collarTubularMap3_on_unitSphere3 hw₀_sph]
  have hz₀_W' : spatialProj4 z₀ ∈ W_col' := by
    rw [hsp_z₀]; exact hH_sub_W_col' ⟨w₀, hw₀_sph, rfl⟩
  have hz₀_Ω : z₀ ∈ stationaryCylinder4 S.Ω₃ :=
    S.W_col_sub (hW_col'_sub hz₀_W')
  have hev_C_plus : ∀ᶠ n in atTop, z_seq n ∈ stationaryCylinder4 C_plus := by
    have hsp_lim : Tendsto (fun n => spatialProj4 (z_seq n)) atTop (nhds (spatialProj4 z₀)) :=
      (contDiff_spatialProj4.continuous.continuousAt.tendsto.comp hz_lim).congr fun _ => rfl
    filter_upwards [hsp_lim.eventually (hW_col'_open.mem_nhds hz₀_W')] with n hn_W'
    have hRn_pos : 0 < R_seq n := hR_pos n
    have hRn_tub : R_seq n < r_tub := (hR_lt_rs n).trans hrs_lt_tub
    have hw1 : euclidNormSq3 w₀ = 1 := hw₀_sph
    have hsh : (1 + R_seq n) • w₀ ∈ tubShell3 r_tub := by
      change |euclidNorm3 ((1 + R_seq n) • w₀) - 1| < r_tub
      unfold euclidNorm3
      rw [euclidNormSq3_smul, hw1, mul_one, Real.sqrt_sq (by linarith),
          add_sub_cancel_left, abs_of_pos hRn_pos]
      exact hRn_tub
    have hn_Q : spatialProj4 (z_seq n) ∈ S.Q := by
      dsimp only [z_seq]
      rw [hsp_jet (R_seq n) (le_of_lt hRn_pos)]
      have hW : S.collarTubularMap3 ((1 + R_seq n) • w₀) ∈ W_tub := hmaps_fwd hsh
      rw [hQ_iff _ hW, hleft _ hsh]
      unfold euclidNorm3
      rw [euclidNormSq3_smul, hw1, mul_one, Real.sqrt_sq (by linarith)]
      linarith
    exact ⟨hn_W', hn_Q⟩
  have hgTT_z₀ : killingNorm4 stationaryVec4 S.g z₀ =
      S.Ω_rot ^ 2 * (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2)) := by
    have hq_Ω : S.Ψ₃ w₀ ∈ S.Ω₃ := by rw [← hsp_z₀]; exact hz₀_Ω
    have h1 : z₀ = spacetimePoint4 (z₀ 0) (S.Ψ₃ w₀) := by
      rw [← hsp_z₀, spacetimePoint4_eta]
    rw [h1, S.killingNorm_stationary_spacetimePoint4_eq hq_Ω (z₀ 0),
        S.killingNorm_stationary_on_horizonSection3 hw₀_sph, hP_sph w₀ hw₀_sph]
  have hgTT_lim : Tendsto (fun n => killingNorm4 stationaryVec4 S.g (z_seq n)) atTop
      (nhds (S.Ω_rot ^ 2 * (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2)))) := by
    have hfn : killingNorm4 stationaryVec4 S.g = fun x => S.g x 0 0 := by
      ext x; exact S.killingNorm_stationary_eq_g00 x
    rw [← hgTT_z₀, hfn]
    exact (((S.vacuum.smooth 0 0).continuousOn.continuousAt
      ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hz₀_Ω)).tendsto.comp hz_lim).congr
      fun _ => rfl
  -- Algebraic orbit-area quotient identity on `z_seq n`
  let L_pos : ℝ := S.Ω_rot ^ 2 * (4 * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) ^ 2)
  have hL_pos : 0 < L_pos := by
    dsimp only [L_pos]
    have hΩ2 : 0 < S.Ω_rot ^ 2 := sq_pos_of_ne_zero S.Ω_rot_ne_zero
    have hden : 0 < (1 + y₀ ^ 2) ^ 2 := pow_pos (by positivity) 2
    exact mul_pos hΩ2 (div_pos (by linarith [h1my₀_pos]) hden)
  have hquot_eq : ∀ᶠ n in atTop,
      (S.Ω_rot ^ 2 * orbitAreaInvariant4 stationaryVec4 S.Z_col S.g (z_seq n)) / (R_seq n) ^ 2 =
        (F.τ_fam 0 (w_seq n, R_seq n) / R_seq n) ^ 2 -
          killingNorm4 stationaryVec4 S.g (z_seq n) *
            (F.h_fam 0 0 (w_seq n, R_seq n) / (R_seq n) ^ 2) := by
    filter_upwards [hev_C_plus] with n hn_C
    let z := z_seq n
    have hz_Ω : z ∈ stationaryCylinder4 S.Ω₃ := S.W_col_sub (hW_col'_sub hn_C.1)
    have hgs : ∀ a b : Fin 4, S.g z a b = S.g z b a := fun a b => by
      have := congr_fun (congr_fun (S.vacuum.lorentzian z hz_Ω).symm b) a
      simpa [Matrix.transpose_apply] using this
    have hRn_Ioo : R_seq n ∈ Set.Ioo (-F.r₁) F.r₁ :=
      ⟨by linarith [hR_pos n, F.r₁_pos], (hR_lt_rs n).trans hrs_lt_r1⟩
    have hτ_eq : F.τ_fam 0 (w_seq n, R_seq n) =
        bilinForm4 (S.g z) (stationaryVec4 z) (S.orientedGen4 z) :=
      F.τ0_eq_stationary_orientedGen w₀ hw₀_inter (R_seq n) hRn_Ioo
    have hh_eq : F.h_fam 0 0 (w_seq n, R_seq n) = quadForm4 (S.g z) (S.orientedGen4 z) :=
      F.h00_eq_orientedGen w₀ hw₀_inter (R_seq n) hRn_Ioo
    have hTK : bilinForm4 (S.g z) (stationaryVec4 z) (S.orientedGen4 z) =
        S.ε_K * (killingNorm4 stationaryVec4 S.g z -
          S.Ω_rot * bilinForm4 (S.g z) (stationaryVec4 z) (S.Z_col z)) := by
      unfold killingNorm4 quadForm4 bilinForm4 orientedGen4 rawGen4
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    have hKK : quadForm4 (S.g z) (S.orientedGen4 z) =
        S.ε_K ^ 2 * (killingNorm4 stationaryVec4 S.g z -
          2 * S.Ω_rot * bilinForm4 (S.g z) (stationaryVec4 z) (S.Z_col z) +
          S.Ω_rot ^ 2 * killingNorm4 S.Z_col S.g z) := by
      unfold killingNorm4 quadForm4 bilinForm4 orientedGen4 rawGen4
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Fin.sum_univ_four]
      rw [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2]; ring
    have horb_alg :
        S.Ω_rot ^ 2 * orbitAreaInvariant4 stationaryVec4 S.Z_col S.g z =
          (bilinForm4 (S.g z) (stationaryVec4 z) (S.orientedGen4 z)) ^ 2 -
            killingNorm4 stationaryVec4 S.g z * quadForm4 (S.g z) (S.orientedGen4 z) := by
      have hε2 : S.ε_K ^ 2 = 1 := S.ε_K_sq
      rw [hTK, hKK]
      unfold orbitAreaInvariant4
      calc
        S.Ω_rot ^ 2 * ((bilinForm4 (S.g z) (stationaryVec4 z) (S.Z_col z)) ^ 2 -
            killingNorm4 stationaryVec4 S.g z * killingNorm4 S.Z_col S.g z)
            = S.ε_K ^ 2 * (S.Ω_rot ^ 2 *
                ((bilinForm4 (S.g z) (stationaryVec4 z) (S.Z_col z)) ^ 2 -
                  killingNorm4 stationaryVec4 S.g z * killingNorm4 S.Z_col S.g z)) := by
              rw [hε2, one_mul]
        _ = (S.ε_K * (killingNorm4 stationaryVec4 S.g z -
              S.Ω_rot * bilinForm4 (S.g z) (stationaryVec4 z) (S.Z_col z))) ^ 2 -
              killingNorm4 stationaryVec4 S.g z *
                (S.ε_K ^ 2 * (killingNorm4 stationaryVec4 S.g z -
                  2 * S.Ω_rot * bilinForm4 (S.g z) (stationaryVec4 z) (S.Z_col z) +
                  S.Ω_rot ^ 2 * killingNorm4 S.Z_col S.g z)) := by ring
    have hR_ne : R_seq n ≠ 0 := ne_of_gt (hR_pos n)
    have hR2_ne : (R_seq n) ^ 2 ≠ 0 := pow_ne_zero 2 hR_ne
    rw [horb_alg, ← hτ_eq, ← hh_eq]
    dsimp only [z]
    field_simp [hR_ne, hR2_ne]
  have hquot_lim : Tendsto
      (fun n => (S.Ω_rot ^ 2 * orbitAreaInvariant4 stationaryVec4 S.Z_col S.g (z_seq n)) /
        (R_seq n) ^ 2) atTop (nhds L_pos) := by
    have h1 := (hτ0_q_lim.pow 2).sub (hgTT_lim.mul hh00_q_lim)
    have hU_ne : U_tot ≠ 0 := ne_of_gt hU_tot_pos
    have hden_ne : 1 + y₀ ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hval :
        (S.Ω_rot * (4 * k * (1 - y₀ ^ 2) / (1 + y₀ ^ 2) ^ 2)) ^ 2 -
          (S.Ω_rot ^ 2 * (U_tot * (1 - y₀ ^ 2) / (1 + y₀ ^ 2))) * (-nhekA0 U_tot y₀) =
        L_pos := by
      rcases hk_pm with rfl | rfl <;>
        (dsimp only [L_pos, nhekA0]; field_simp [hU_ne, hden_ne]; ring)
    rw [hval] at h1
    exact h1.congr' (hquot_eq.mono fun _ h => h.symm)
  have hev_pos : ∀ᶠ n in atTop,
      0 < (S.Ω_rot ^ 2 * orbitAreaInvariant4 stationaryVec4 S.Z_col S.g (z_seq n)) /
        (R_seq n) ^ 2 :=
    hquot_lim.eventually (isOpen_Ioi.mem_nhds hL_pos)
  obtain ⟨n, hn_C, hn_qpos⟩ := (hev_C_plus.and hev_pos).exists
  have hW_pos : 0 < orbitAreaInvariant4 stationaryVec4 S.Z_col S.g (z_seq n) := by
    have hR2_pos : 0 < (R_seq n) ^ 2 := pow_pos (hR_pos n) 2
    have hΩ2_pos : 0 < S.Ω_rot ^ 2 := sq_pos_of_ne_zero S.Ω_rot_ne_zero
    have hmul_pos : 0 < S.Ω_rot ^ 2 * orbitAreaInvariant4 stationaryVec4 S.Z_col S.g (z_seq n) :=
      (div_pos_iff_of_pos_right hR2_pos).mp hn_qpos
    exact pos_of_mul_pos_right hmul_pos (le_of_lt hΩ2_pos)
  have hZ_ne : S.Z_col (z_seq n) ≠ 0 := by
    intro h0
    have hW0 : orbitAreaInvariant4 stationaryVec4 S.Z_col S.g (z_seq n) = 0 := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
      simp [h0]
    linarith
  exact ⟨z_seq n, hn_C, hZ_ne, hW_pos⟩

/-- **Existence of the Validated Degenerate (`κ = 0`) Collar Convexity Package**:
every smooth (`C^∞`) rotating degenerate 4D pure-vacuum exterior spacetime
`S : RotatingDegenerateVacuumExterior4` admits a `DegenerateCollarConvexityPackage4 S`,
providing an `S¹`-invariant open collar pair `C_minus, C_plus ⊆ S.Q` with relative-closure
inclusion `closure C_minus ∩ S.Q ⊆ C_plus`, compact ergoregion remainders
`({g(T, T) ≥ 0} \ C_minus)` and `({g(T, T) ≥ 0} \ C_plus)`, strict `T`-orthogonal
null convexity on an open annulus neighborhood `V_ann` of `∂C_plus ∩ {g(T, T) ≥ 0}`, a collar
symmetry-axis point in `C_plus`, a point of strictly positive two-Killing orbit area `W[T, Z] > 0`
in `C_plus`, and collar reachability for every connected component of `{g(T, T) ≥ 0} \ C_minus`. -/
theorem exists_degenerate_collar_convexity_package
    (S : RotatingDegenerateVacuumExterior4) :
    Nonempty (DegenerateCollarConvexityPackage4 S) := by
  obtain ⟨U_H, y_S, U_tot, k, u_south, _,
    hU_tot_pos, hk_pm, _, hU_hd, hy_def, hy_cd, hy_flow, hy_bounds,
    hu_south, hZ_south, _, _, _, _,
    hP_sph, hZ_zero_iff, _, hBφ_sph, hω_sph, _, hA_sph⟩ :=
    S.exists_global_nhek_horizon_profiles
  obtain ⟨r_tub, W_tub, Ξ_inv, hrt_pos, hrt_le, hW_open, hW_sub, hH_sub_W,
    hinv_cd, hmaps_fwd, hmaps_inv, hleft, hright, hQ_iff, hH_iff⟩ :=
    S.exists_collar_tubular_diffeo
  obtain ⟨W_inv, σ_3, δ₀, hδ₀_pos, hWinv_open, hWinv_sub_W, hH_sub_Winv,
    hWinv_flow, hσ_cd, hσ_flow, hσ_Q, hσ_H, hsublevel_compact, hσ_3_rad⟩ :=
    S.exists_averaged_collar_function hrt_pos hrt_le hW_open hW_sub hH_sub_W
      hinv_cd hmaps_fwd hmaps_inv hleft hright hQ_iff hH_iff hy_cd hy_flow
  obtain ⟨δ_th, hδ_th_pos, hδ_th_le, hgrad_σ_ne, htransv_th⟩ :=
    S.exists_transverse_collar_threshold hU_tot_pos hU_hd hy_def hy_cd
      hP_sph hZ_zero_iff hA_sph hrt_pos hrt_le hW_sub hmaps_fwd hleft hQ_iff
      hδ₀_pos hWinv_open hWinv_sub_W hH_sub_Winv hσ_cd hσ_Q hσ_H hsublevel_compact hσ_3_rad
  obtain ⟨δ_conv, hδ_conv_pos, hδ_conv_le, hσ_strict_conv⟩ :=
    exists_strict_T_null_convex_threshold S hU_tot_pos hk_pm hU_hd hy_def hy_cd
      hP_sph hBφ_sph hω_sph hA_sph hrt_pos hrt_le hW_sub hinv_cd hmaps_inv hright hQ_iff hH_iff
      hδ₀_pos hδ_th_pos hδ_th_le hWinv_open hWinv_sub_W hH_sub_Winv hWinv_flow
      hσ_cd hσ_flow hσ_Q hσ_H hsublevel_compact hσ_3_rad hgrad_σ_ne
  have hWinv_sub_col : W_inv ⊆ S.W_col := hWinv_sub_W.trans hW_sub
  let δ_minus : ℝ := (1 / 3 : ℝ) * δ_conv
  let δ_plus : ℝ := (2 / 3 : ℝ) * δ_conv
  have hδm_pos : 0 < δ_minus := by dsimp only [δ_minus]; linarith
  have hδp_pos : 0 < δ_plus := by dsimp only [δ_plus]; linarith
  have hδm_lt_p : δ_minus < δ_plus := by dsimp only [δ_minus, δ_plus]; linarith
  have hδp_le_conv : δ_plus ≤ δ_conv := by dsimp only [δ_plus]; linarith
  have hδp_le_th : δ_plus ≤ δ_th := hδp_le_conv.trans hδ_conv_le
  have hδ_conv_le_0 : δ_conv ≤ δ₀ := hδ_conv_le.trans hδ_th_le
  let W_minus : Set Vec3 := {q ∈ W_inv | |σ_3 q| < δ_minus}
  let W_col' : Set Vec3 := {q ∈ W_inv | |σ_3 q| < δ_plus}
  let C_minus : Set Vec3 := W_minus ∩ S.Q
  let C_plus : Set Vec3 := W_col' ∩ S.Q
  let V_ann : Set Vec3 :=
    {q ∈ W_inv ∩ S.Q | (1 / 2 : ℝ) * δ_conv < σ_3 q ∧ σ_3 q < (5 / 6 : ℝ) * δ_conv}
  let σ_fn : Vec4 → ℝ := fun x => σ_3 (spatialProj4 x)
  have hW_minus_open : IsOpen W_minus :=
    (continuous_abs.comp_continuousOn hσ_cd.continuousOn).isOpen_inter_preimage
      hWinv_open (isOpen_lt continuous_id continuous_const)
  have hW_col'_open : IsOpen W_col' :=
    (continuous_abs.comp_continuousOn hσ_cd.continuousOn).isOpen_inter_preimage
      hWinv_open (isOpen_lt continuous_id continuous_const)
  have hC_minus_open : IsOpen C_minus := hW_minus_open.inter S.isOpen_Q
  have hC_plus_open : IsOpen C_plus := hW_col'_open.inter S.isOpen_Q
  have hW_col'_sub : W_col' ⊆ S.W_col := fun _ hq => hWinv_sub_col hq.1
  have hH_sub_Wm : S.horizonSection3 ⊆ W_minus := fun q hq =>
    ⟨hH_sub_Winv hq, by rw [(hσ_H q (hH_sub_Winv hq)).mp hq, abs_zero]; exact hδm_pos⟩
  have hH_sub_W' : S.horizonSection3 ⊆ W_col' := fun q hq =>
    ⟨hH_sub_Winv hq, by rw [(hσ_H q (hH_sub_Winv hq)).mp hq, abs_zero]; exact hδp_pos⟩
  have hW_col'_flow : ∀ α : ℝ, ∀ q ∈ W_col', S.spatialFlow3 α q ∈ W_col' := fun α q hq =>
    ⟨hWinv_flow α q hq.1, by rw [hσ_flow α q hq.1]; exact hq.2⟩
  have hC_minus_flow : ∀ α : ℝ, ∀ q ∈ C_minus, S.spatialFlow3 α q ∈ C_minus := fun α q hq =>
    ⟨⟨hWinv_flow α q hq.1.1, by rw [hσ_flow α q hq.1.1]; exact hq.1.2⟩,
     S.spatialFlow3_preserves_Q_inter_collar α (hWinv_sub_col hq.1.1) hq.2⟩
  have hKm_closed : IsClosed {q ∈ W_inv | |σ_3 q| ≤ δ_minus} :=
    (hsublevel_compact δ_minus (le_of_lt hδm_pos)
      (by dsimp only [δ_minus]; linarith [hδ_conv_le_0, hδ₀_pos])).2
  have hKp_closed : IsClosed {q ∈ W_inv | |σ_3 q| ≤ δ_plus} :=
    (hsublevel_compact δ_plus (le_of_lt hδp_pos)
      (by dsimp only [δ_plus]; linarith [hδ_conv_le_0, hδ₀_pos])).2
  have hcl_Cm_sub : closure C_minus ∩ S.Q ⊆ C_plus := by
    rintro q ⟨hq_cl, hq_Q⟩
    have hsub_m : C_minus ⊆ {y ∈ W_inv | |σ_3 y| ≤ δ_minus} :=
      fun _ hy => ⟨hy.1.1, le_of_lt hy.1.2⟩
    have hq_Km : q ∈ {y ∈ W_inv | |σ_3 y| ≤ δ_minus} :=
      closure_minimal hsub_m hKm_closed hq_cl
    exact ⟨⟨hq_Km.1, lt_of_le_of_lt hq_Km.2 hδm_lt_p⟩, hq_Q⟩
  have hV_ann_open : IsOpen V_ann :=
    (hσ_cd.continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (hWinv_open.inter S.isOpen_Q) isOpen_Ioo
  -- Compactness and `S.Q`-containment of `closure V_ann`
  have hV_cl_props : IsCompact (closure V_ann) ∧ closure V_ann ⊆ S.Q := by
    let K_56 : Set Vec3 := {q ∈ W_inv | |σ_3 q| ≤ (5 / 6 : ℝ) * δ_conv}
    let U_12 : Set Vec3 := {q ∈ W_inv | σ_3 q < (1 / 2 : ℝ) * δ_conv}
    obtain ⟨hK56_cpt, hK56_closed⟩ := hsublevel_compact ((5 / 6 : ℝ) * δ_conv)
      (by positivity) (by linarith [hδ_conv_le_0, hδ₀_pos])
    have hU12_open : IsOpen U_12 :=
      hσ_cd.continuousOn.isOpen_inter_preimage hWinv_open
        (isOpen_lt continuous_id continuous_const)
    let K_ann : Set Vec3 := K_56 \ U_12
    have hKann_closed : IsClosed K_ann := hK56_closed.sdiff hU12_open
    have hKann_cpt : IsCompact K_ann := hK56_cpt.diff hU12_open
    have hV_sub_Kann : V_ann ⊆ K_ann := by
      rintro q ⟨⟨hq_Winv, _⟩, hgt, hlt⟩
      have hpos : 0 < σ_3 q := by linarith
      exact ⟨⟨hq_Winv, by rw [abs_of_pos hpos]; exact le_of_lt hlt⟩,
        fun h => not_lt_of_ge (le_of_lt hgt) h.2⟩
    have hcl_sub : closure V_ann ⊆ K_ann := closure_minimal hV_sub_Kann hKann_closed
    refine ⟨hKann_cpt.of_isClosed_subset isClosed_closure hcl_sub, fun q hq => ?_⟩
    obtain ⟨⟨hq_Winv, _⟩, hnot_U12⟩ := hcl_sub hq
    have hge : (1 / 2 : ℝ) * δ_conv ≤ σ_3 q :=
      not_lt.mp fun hlt => hnot_U12 ⟨hq_Winv, hlt⟩
    exact (hσ_Q q hq_Winv).mpr (by linarith)
  -- Exact evaluation `σ_3 q = δ_plus` on `frontier C_plus ∩ S.Q`
  have hσ_on_frontier_Q : ∀ q ∈ frontier C_plus, q ∈ S.Q → q ∈ W_inv ∧ σ_3 q = δ_plus := by
    intro q hq_fr hq_Q
    have hsub_p : C_plus ⊆ {y ∈ W_inv | |σ_3 y| ≤ δ_plus} :=
      fun _ hy => ⟨hy.1.1, le_of_lt hy.1.2⟩
    have hq_Kp : q ∈ {y ∈ W_inv | |σ_3 y| ≤ δ_plus} :=
      closure_minimal hsub_p hKp_closed hq_fr.1
    have hq_Winv : q ∈ W_inv := hq_Kp.1
    have hσ_pos : 0 < σ_3 q := (hσ_Q q hq_Winv).mp hq_Q
    have hσ_le : σ_3 q ≤ δ_plus := by
      have h := hq_Kp.2; rwa [abs_of_pos hσ_pos] at h
    have hnot_C : q ∉ C_plus := by
      have hint : interior C_plus = C_plus := hC_plus_open.interior_eq
      rw [← hint]; exact hq_fr.2
    have hσ_eq : σ_3 q = δ_plus := by
      by_contra hne
      exact hnot_C ⟨⟨hq_Winv, by rw [abs_of_pos hσ_pos]; exact lt_of_le_of_ne hσ_le hne⟩, hq_Q⟩
    exact ⟨hq_Winv, hσ_eq⟩
  have hann_sub_V :
      (frontier C_plus ∩
        {q ∈ S.Q | 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)}) ⊆ V_ann := by
    rintro q ⟨hq_fr, hq_Q, _⟩
    obtain ⟨hq_Winv, hσ_eq⟩ := hσ_on_frontier_Q q hq_fr hq_Q
    refine ⟨⟨hq_Winv, hq_Q⟩, ?_, ?_⟩ <;>
      (rw [hσ_eq]; dsimp only [δ_plus]; linarith)
  have hV_sub_Winv : stationaryCylinder4 V_ann ⊆ stationaryCylinder4 W_inv :=
    fun _ hx => hx.1.1
  have hσ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) σ_fn (stationaryCylinder4 V_ann) :=
    (hσ_cd.comp contDiff_spatialProj4.contDiffOn hV_sub_Winv).congr fun _ _ => rfl
  have hσ_stat : ∀ x ∈ stationaryCylinder4 V_ann, dirDeriv4 σ_fn x (stationaryVec4 x) = 0 := by
    intro x hx
    have h1 := (stationary_invariance_sigma_hessian S hWinv_open hWinv_sub_col hσ_cd
      (hV_sub_Winv hx) (z := x) rfl 0).1
    simpa only [sub_zero] using h1
  have hσ_lt_iff : ∀ x ∈ stationaryCylinder4 V_ann,
      σ_fn x < δ_plus ↔ spatialProj4 x ∈ C_plus := by
    intro x hx
    let q : Vec3 := spatialProj4 x
    have hq_Winv : q ∈ W_inv := hx.1.1
    have hq_Q : q ∈ S.Q := hx.1.2
    have hσ_pos : 0 < σ_3 q := (hσ_Q q hq_Winv).mp hq_Q
    change σ_3 q < δ_plus ↔ (q ∈ W_inv ∧ |σ_3 q| < δ_plus) ∧ q ∈ S.Q
    rw [abs_of_pos hσ_pos]
    exact ⟨fun h => ⟨⟨hq_Winv, h⟩, hq_Q⟩, fun h => h.1.2⟩
  obtain ⟨q_ax, hq_ax, hZ_ax⟩ :=
    S.exists_axis_point_in_collar hu_south hZ_south hW_col'_open hW_col'_sub
      (hH_sub_W' ⟨u_south, hu_south, rfl⟩)
  have haxis_C : ∃ x_ax ∈ stationaryCylinder4 C_plus, S.Z_col x_ax = 0 :=
    ⟨spacetimePoint4 0 q_ax,
     (mem_stationaryCylinder4_spacetimePoint4 C_plus 0 q_ax).mpr hq_ax, hZ_ax⟩
  have horb_pos_C :=
    exists_orbit_area_pos_in_C_plus_of_nhek S hU_tot_pos hk_pm hU_hd hy_def hy_cd
      hy_bounds hP_sph hZ_zero_iff hBφ_sph hω_sph hA_sph hrt_pos hmaps_fwd hleft hQ_iff
      hWinv_open hWinv_sub_col hH_sub_Winv hWinv_flow hσ_cd hσ_flow hσ_H hσ_3_rad
      hW_col'_open hW_col'_sub hH_sub_W'
  have hcomp_C :=
    S.component_meets_collar_of_transverse hWinv_open hH_sub_Winv hσ_cd hσ_Q
      (fun q hq => (hσ_H q hq).mp) hKm_closed hδm_pos hδm_lt_p
      (fun q hq hσ_eq => hgrad_σ_ne q hq
        (by rw [hσ_eq]; exact (le_of_lt hδm_lt_p).trans hδp_le_th))
      (fun q hq hσ_eq => htransv_th q hq
        (by rw [hσ_eq]; exact (le_of_lt hδm_lt_p).trans hδp_le_th))
  exact ⟨{
    C_minus := C_minus
    C_plus := C_plus
    W_col' := W_col'
    σ := σ_fn
    δ_plus := δ_plus
    V_ann := V_ann
    δ_plus_pos := hδp_pos
    C_minus_open := hC_minus_open
    C_plus_open := hC_plus_open
    C_plus_connected :=
      isConnected_C_plus_of_grad_ne_zero S hrt_pos hrt_le hW_open hinv_cd
        hmaps_fwd hmaps_inv hleft hright hQ_iff hH_iff hδp_pos hδp_le_th hδ_th_le
        hWinv_open hWinv_sub_W hH_sub_Winv hσ_cd hσ_Q hσ_H hsublevel_compact hgrad_σ_ne
    W_col'_open := hW_col'_open
    W_col'_sub := hW_col'_sub
    horizon_sub_W_col' := hH_sub_W'
    collar_ext_eq := rfl
    closure_C_minus_sub := hcl_Cm_sub
    C_plus_sub_Q := inter_subset_right
    W_col'_flow_invariant := hW_col'_flow
    C_minus_flow_invariant := hC_minus_flow
    periodic_C_plus_flow :=
      periodic_C_plus_flow_of_collar S hu_south hZ_south hrt_pos hmaps_fwd hleft hQ_iff
        hW_col'_open hW_col'_sub hH_sub_W' hW_col'_flow
    D0_compact := S.isCompact_closedErgoregion3_diff_open hW_minus_open hH_sub_Wm
    H0_compact := S.isCompact_closedErgoregion3_diff_open hW_col'_open hH_sub_W'
    V_ann_open := hV_ann_open
    V_ann_sub_Q := fun _ hq => hq.1.2
    V_ann_sub_W_col := fun _ hq => hWinv_sub_col hq.1.1
    V_ann_closure_compact := hV_cl_props.1
    V_ann_closure_sub_Q := hV_cl_props.2
    annulus_sub_V := hann_sub_V
    σ_smooth := hσ_smooth
    σ_stationary := hσ_stat
    σ_lt_iff_mem_C_plus := hσ_lt_iff
    σ_sublevel_in_C_plus := fun x hx => (hσ_lt_iff x hx).mp
    σ_eq_on_frontier := fun x hx hfr => (hσ_on_frontier_Q (spatialProj4 x) hfr hx.1.2).2
    σ_strict_T_null_convex := fun x hx =>
      hσ_strict_conv x hx.1 (by linarith [hx.2.2])
    axis_in_C_plus := haxis_C
    exists_orbit_area_pos_in_C_plus := horb_pos_C
    component_meets_C_plus := hcomp_C
  }⟩

end TruthMines.DegenerateErgoregionKillingExtension
