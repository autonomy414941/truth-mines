module

public import TruthMines.DegenerateErgoregionKillingExtension.CollarNormalCoords4

/-!
# Degenerate (`κ = 0`) Rotating Horizon Collar Geometry and `O(R³)` Strict `T`-Null Convexity

Replaces the bifurcate (`κ > 0`) Kruskal collar analysis of Radu (`arXiv:2609.23872v3`, §2.2,
Lemma 2.4 & Proposition 2.5, where all-null convexity `(2.38)` fails geometrically at `κ = 0`)
for any smooth (`C^∞`) 4D stationary pure-vacuum spacetime `S : RotatingDegenerateVacuumExterior4`:

1. **Intrinsic NHEK Horizon Geometry from `Ric(g) = 0`**: On the axisymmetric degenerate (`κ = 0`)
   `S²` Killing horizon `ℋ = ℝ × ∂Q`, the `R = 0` vacuum equations `Ric_{yφ} = Ric_{yy} =
   Ric_{φφ} = Ric_{vR} = 0` together with absence of conical singularities at both poles of `Z_col`
   uniquely fix the Near-Horizon Extremal Kerr (`NHEK`) horizon profiles (`U_tot > 0`, `k = ±1`).
2. **Universal `O(R³)` Strict `T`-Null Convexity & Transverse Ergosurface Annulus**: For the
   `S¹`-averaged `NHEK`-adapted stationary collar function `σ = σ_3 ∘ spatialProj4`, all
   `R⁰, R¹, R²` contributions to `(D²σ)(X, X)` on `T`-orthogonal null tangent vectors cancel
   identically and `(D²σ)(X, X)` is strictly negative at `O(R³)` (`-16 (X^v)² R³ / (U_tot² (1 + y²)³)
   + O(R⁴) < 0`) uniformly across the entire compact collar annulus up to and across its transverse
   intersection with the ergosurface `E₀ = {g(T, T) = 0}`.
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

end TruthMines.DegenerateErgoregionKillingExtension
