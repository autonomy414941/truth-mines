module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners.Common
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Weyl Lapse Boundedness (`InfinityAndCornersData.lapseBounded`)

Proves `lapseBounded` uniformly for both nondegenerate (`0 < S.κ`) and degenerate (`S.κ = 0`)
horizons via:

1. **Slice compactness outside any outer end sphere** (`isCompact_slice_diff_endDomain`):
   combining `S.slice_compact_core`, `S.slice_connected`, `S.slice_end_compat`, `c2.horizon_limit`,
   and `c2.orbitMap_proper_end`, proves `IsCompact (S.slice \ S.endChart '' endDomain R)` for all
   `S.R_end ≤ R`.
2. **Normal orthogonality and continuity on `SpacelikeMarking`**
   (`SpacelikeMarking.orth_of_invariant_curve`, `SpacelikeMarking.continuous_form_T_normal`):
   uses `SpacelikeMarking.local_collar` and `SpacelikeMarking.coordinates_smooth` to show that any
   smooth curve remaining inside a spacelike marking has tangent vector orthogonal to the unit
   normal, and `s ↦ S.g.form (m.map s) (S.T (m.map s)) (m.normal s)` is continuous.
3. **Uniform local lapse bound** (`lapseBounded_of_data`):
   covers the compact preimage `K_S = S.slice \ S.endChart '' endDomain R_e` by a compact horizon
   collar patch in `S.sliceCollar` and its compact complement in `S.sliceMarking`, then applies
   `Common.lapseSq_le_sq_form_normal` on both pieces.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners

open Filter Matrix Set Topology Bundle
open scoped ContDiff Manifold Matrix Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## 1. Connectedness of 4D Spatial Shells and Compactness of Bounded Slice Cores -/

private lemma isPathConnected_fin4_ne_zero :
    IsPathConnected ({u : Fin 4 → ℝ | u ≠ 0} : Set (Fin 4 → ℝ)) := by
  let e0 : Fin 4 → ℝ := Pi.single 0 1
  let e1 : Fin 4 → ℝ := Pi.single 1 1
  have he0 : e0 ∈ ({u : Fin 4 → ℝ | u ≠ 0} : Set (Fin 4 → ℝ)) := by
    intro h; have := congrFun h 0; simp [e0] at this
  have he1 : e1 ∈ ({u : Fin 4 → ℝ | u ≠ 0} : Set (Fin 4 → ℝ)) := by
    intro h; have := congrFun h 1; simp [e1] at this
  have hseg : ∀ a b : Fin 4 → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ 0) →
      JoinedIn ({u : Fin 4 → ℝ | u ≠ 0} : Set (Fin 4 → ℝ)) a b := by
    intro a b hne
    refine ⟨{
      toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
      continuous_toFun := by
        exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp }, fun t => hne t t.2⟩
  have he1_e0 : JoinedIn ({u : Fin 4 → ℝ | u ≠ 0} : Set (Fin 4 → ℝ)) e1 e0 := by
    refine hseg e1 e0 fun t ht h0 => ?_
    by_cases ht1 : t = 1
    · subst ht1; simp at h0; exact he0 h0
    · have h1 := congrFun h0 1
      simp [e0, e1] at h1
      exact ht1 (by linarith)
  refine ⟨e0, he0, fun u hu => ?_⟩
  apply JoinedIn.symm
  by_cases hother : ∃ j : Fin 4, j ≠ 0 ∧ u j ≠ 0
  · obtain ⟨j, hj0, huj⟩ := hother
    refine hseg u e0 fun t ht h0 => ?_
    by_cases ht1 : t = 1
    · subst ht1; simp at h0; exact he0 h0
    · have hj := congrFun h0 j
      simp [e0, Pi.single_eq_of_ne hj0] at hj
      exact hj.elim (fun h => ht1 (by linarith)) huj
  · push Not at hother
    have hu0 : u 0 ≠ 0 := by
      intro h0
      apply hu
      ext j
      by_cases hj : j = 0
      · subst hj; exact h0
      · exact hother j hj
    rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · have hu_e1 : JoinedIn ({u : Fin 4 → ℝ | u ≠ 0} : Set (Fin 4 → ℝ)) u e1 := by
        refine hseg u e1 fun t ht h0 => ?_
        by_cases ht1 : t = 1
        · subst ht1; simp at h0; exact he1 h0
        · have h0' := congrFun h0 0
          simp [e1] at h0'
          exact h0'.elim (fun h => ht1 (by linarith)) hu0
      exact hu_e1.trans he1_e0
    · refine hseg u e0 fun t ht h0 => ?_
      have h0' := congrFun h0 0
      simp [e0] at h0'
      have hnonneg : 0 ≤ (1 - t) * u 0 := mul_nonneg (by linarith [ht.2]) hpos.le
      by_cases ht0 : t = 0
      · subst ht0; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        linarith

private lemma isConnected_shell_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsConnected ({x : Coord5 | a < spatialRadius x ∧ spatialRadius x < b ∧ x 0 = 0} : Set Coord5) := by
  let S0 : Set (Fin 4 → ℝ) := {u | u ≠ 0}
  let D : Set (ℝ × (Fin 4 → ℝ)) := Set.Ioo a b ×ˢ S0
  let norm4 : (Fin 4 → ℝ) → ℝ := fun u => Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)
  have hnorm4_pos : ∀ u ∈ S0, 0 < norm4 u := by
    intro u hu
    apply Real.sqrt_pos.mpr
    by_contra hle
    push Not at hle
    apply hu
    ext j
    fin_cases j <;> (dsimp; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)])
  have hnorm4_cont : Continuous norm4 :=
    Real.continuous_sqrt.comp
      ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
        ((continuous_apply 2).pow 2) |>.add ((continuous_apply 3).pow 2))
  let F : ℝ × (Fin 4 → ℝ) → Coord5 := fun p =>
    ![0, (p.1 / norm4 p.2) * p.2 0, (p.1 / norm4 p.2) * p.2 1,
      (p.1 / norm4 p.2) * p.2 2, (p.1 / norm4 p.2) * p.2 3]
  have hD_conn : IsConnected D :=
    ((convex_Ioo a b).isConnected ⟨(a + b) / 2, by linarith, by linarith⟩).prod
      isPathConnected_fin4_ne_zero.isConnected
  have hF_cont : ContinuousOn F D := by
    have hdiv : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) => p.1 / norm4 p.2) D :=
      continuousOn_fst.div (hnorm4_cont.comp continuous_snd).continuousOn fun p hp =>
        (hnorm4_pos p.2 hp.2).ne'
    refine continuousOn_pi.mpr fun i => ?_
    fin_cases i
    · exact continuousOn_const
    · exact hdiv.mul ((continuous_apply 0).comp continuous_snd).continuousOn
    · exact hdiv.mul ((continuous_apply 1).comp continuous_snd).continuousOn
    · exact hdiv.mul ((continuous_apply 2).comp continuous_snd).continuousOn
    · exact hdiv.mul ((continuous_apply 3).comp continuous_snd).continuousOn
  have himg : F '' D = {x : Coord5 | a < spatialRadius x ∧ spatialRadius x < b ∧ x 0 = 0} := by
    ext x
    constructor
    · rintro ⟨⟨t, u⟩, ⟨⟨hta, htb⟩, hu⟩, rfl⟩
      have ht_pos : 0 < t := lt_trans ha hta
      have hnu : 0 < norm4 u := hnorm4_pos u hu
      have hrad : spatialRadius (F (t, u)) = t := by
        change Real.sqrt (((t / norm4 u) * u 0) ^ 2 + ((t / norm4 u) * u 1) ^ 2 +
            ((t / norm4 u) * u 2) ^ 2 + ((t / norm4 u) * u 3) ^ 2) = t
        have hsq : norm4 u ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hsum : ((t / norm4 u) * u 0) ^ 2 + ((t / norm4 u) * u 1) ^ 2 +
            ((t / norm4 u) * u 2) ^ 2 + ((t / norm4 u) * u 3) ^ 2 = t ^ 2 := by
          have hfac : ((t / norm4 u) * u 0) ^ 2 + ((t / norm4 u) * u 1) ^ 2 +
              ((t / norm4 u) * u 2) ^ 2 + ((t / norm4 u) * u 3) ^ 2 =
              (t / norm4 u) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by ring
          rw [hfac, ← hsq]
          field_simp [hnu.ne']
        rw [hsum, Real.sqrt_sq ht_pos.le]
      exact ⟨by rwa [hrad], by rwa [hrad], rfl⟩
    · rintro ⟨hxa, hxb, hx0⟩
      let u : Fin 4 → ℝ := ![x 1, x 2, x 3, x 4]
      have hrad_pos : 0 < spatialRadius x := lt_trans ha hxa
      have hu_ne : u ≠ 0 := by
        intro hu0
        have h1 : x 1 = 0 := congrFun hu0 0
        have h2 : x 2 = 0 := congrFun hu0 1
        have h3 : x 3 = 0 := congrFun hu0 2
        have h4 : x 4 = 0 := congrFun hu0 3
        simp [spatialRadius, h1, h2, h3, h4] at hrad_pos
      have hnu_eq : norm4 u = spatialRadius x := by
        simp [norm4, spatialRadius, u]
      refine ⟨(spatialRadius x, u), ⟨⟨hxa, hxb⟩, hu_ne⟩, ?_⟩
      ext i
      fin_cases i
      · exact hx0.symm
      · simp [F, u, hnu_eq, div_self hrad_pos.ne']
      · simp [F, u, hnu_eq, div_self hrad_pos.ne']
      · simp [F, u, hnu_eq, div_self hrad_pos.ne']
      · simp [F, u, hnu_eq, div_self hrad_pos.ne']
  rw [← himg]
  exact hD_conn.image _ hF_cont

private lemma isConnected_shell_Ioi {a : ℝ} (ha : 0 < a) :
    IsConnected ({x : Coord5 | a < spatialRadius x ∧ x 0 = 0} : Set Coord5) := by
  let S0 : Set (Fin 4 → ℝ) := {u | u ≠ 0}
  let D : Set (ℝ × (Fin 4 → ℝ)) := Set.Ioi a ×ˢ S0
  let norm4 : (Fin 4 → ℝ) → ℝ := fun u => Real.sqrt (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)
  have hnorm4_pos : ∀ u ∈ S0, 0 < norm4 u := by
    intro u hu
    apply Real.sqrt_pos.mpr
    by_contra hle
    push Not at hle
    apply hu
    ext j
    fin_cases j <;> (dsimp; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)])
  have hnorm4_cont : Continuous norm4 :=
    Real.continuous_sqrt.comp
      ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
        ((continuous_apply 2).pow 2) |>.add ((continuous_apply 3).pow 2))
  let F : ℝ × (Fin 4 → ℝ) → Coord5 := fun p =>
    ![0, (p.1 / norm4 p.2) * p.2 0, (p.1 / norm4 p.2) * p.2 1,
      (p.1 / norm4 p.2) * p.2 2, (p.1 / norm4 p.2) * p.2 3]
  have hD_conn : IsConnected D :=
    ((convex_Ioi a).isConnected ⟨a + 1, show a < a + 1 by linarith⟩).prod
      isPathConnected_fin4_ne_zero.isConnected
  have hF_cont : ContinuousOn F D := by
    have hdiv : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) => p.1 / norm4 p.2) D :=
      continuousOn_fst.div (hnorm4_cont.comp continuous_snd).continuousOn fun p hp =>
        (hnorm4_pos p.2 hp.2).ne'
    refine continuousOn_pi.mpr fun i => ?_
    fin_cases i
    · exact continuousOn_const
    · exact hdiv.mul ((continuous_apply 0).comp continuous_snd).continuousOn
    · exact hdiv.mul ((continuous_apply 1).comp continuous_snd).continuousOn
    · exact hdiv.mul ((continuous_apply 2).comp continuous_snd).continuousOn
    · exact hdiv.mul ((continuous_apply 3).comp continuous_snd).continuousOn
  have himg : F '' D = {x : Coord5 | a < spatialRadius x ∧ x 0 = 0} := by
    ext x
    constructor
    · rintro ⟨⟨t, u⟩, ⟨hta, hu⟩, rfl⟩
      have ht_pos : 0 < t := lt_trans ha hta
      have hnu : 0 < norm4 u := hnorm4_pos u hu
      have hrad : spatialRadius (F (t, u)) = t := by
        change Real.sqrt (((t / norm4 u) * u 0) ^ 2 + ((t / norm4 u) * u 1) ^ 2 +
            ((t / norm4 u) * u 2) ^ 2 + ((t / norm4 u) * u 3) ^ 2) = t
        have hsq : norm4 u ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hsum : ((t / norm4 u) * u 0) ^ 2 + ((t / norm4 u) * u 1) ^ 2 +
            ((t / norm4 u) * u 2) ^ 2 + ((t / norm4 u) * u 3) ^ 2 = t ^ 2 := by
          have hfac : ((t / norm4 u) * u 0) ^ 2 + ((t / norm4 u) * u 1) ^ 2 +
              ((t / norm4 u) * u 2) ^ 2 + ((t / norm4 u) * u 3) ^ 2 =
              (t / norm4 u) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by ring
          rw [hfac, ← hsq]
          field_simp [hnu.ne']
        rw [hsum, Real.sqrt_sq ht_pos.le]
      exact ⟨by rwa [hrad], rfl⟩
    · rintro ⟨hxa, hx0⟩
      let u : Fin 4 → ℝ := ![x 1, x 2, x 3, x 4]
      have hrad_pos : 0 < spatialRadius x := lt_trans ha hxa
      have hu_ne : u ≠ 0 := by
        intro hu0
        have h1 : x 1 = 0 := congrFun hu0 0
        have h2 : x 2 = 0 := congrFun hu0 1
        have h3 : x 3 = 0 := congrFun hu0 2
        have h4 : x 4 = 0 := congrFun hu0 3
        simp [spatialRadius, h1, h2, h3, h4] at hrad_pos
      have hnu_eq : norm4 u = spatialRadius x := by
        simp [norm4, spatialRadius, u]
      refine ⟨(spatialRadius x, u), ⟨hxa, hu_ne⟩, ?_⟩
      ext i
      fin_cases i
      · exact hx0.symm
      · simp [F, u, hnu_eq, div_self hrad_pos.ne']
      · simp [F, u, hnu_eq, div_self hrad_pos.ne']
      · simp [F, u, hnu_eq, div_self hrad_pos.ne']
      · simp [F, u, hnu_eq, div_self hrad_pos.ne']
  rw [← himg]
  exact hD_conn.image _ hF_cont

private lemma continuous_spatialRadius : Continuous spatialRadius :=
  Real.continuous_sqrt.comp
    ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
      ((continuous_apply 3).pow 2) |>.add ((continuous_apply 4).pow 2))

private lemma isOpen_endDomain (R : ℝ) : IsOpen (endDomain R) :=
  isOpen_lt continuous_const continuous_spatialRadius

private lemma isOpen_endChart_image (S : SmoothVacuumBlackHoleExterior) {R : ℝ}
    (hR : S.R_end ≤ R) : IsOpen (S.endChart '' endDomain R) := by
  have heq : S.endChart '' endDomain R = S.endRegion ∩ S.endChartInv ⁻¹' endDomain R := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_end : x ∈ endDomain S.R_end := lt_of_le_of_lt hR hx
      refine ⟨⟨x, hx_end, rfl⟩, ?_⟩
      simpa [S.endChart_left_inv x hx_end] using hx
    · rintro ⟨hp_end, hp_inv⟩
      refine ⟨S.endChartInv p, hp_inv, S.endChart_right_inv p hp_end⟩
  rw [heq]
  exact S.endChartInv_smooth.continuousOn.isOpen_inter_preimage S.endChart_open (isOpen_endDomain R)

private lemma isCompact_closed_annulus_slice (S : SmoothVacuumBlackHoleExterior)
    {a b : ℝ} (ha : S.R_end < a) :
    IsCompact (S.endChart '' {x : Coord5 | a ≤ spatialRadius x ∧ spatialRadius x ≤ b ∧ x 0 = 0}) := by
  let A : Set Coord5 := {x : Coord5 | a ≤ spatialRadius x ∧ spatialRadius x ≤ b ∧ x 0 = 0}
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const continuous_spatialRadius).inter
      ((isClosed_le continuous_spatialRadius continuous_const).inter
        (isClosed_eq (continuous_apply 0) continuous_const))
  have hA_sub : A ⊆ Metric.closedBall (0 : Coord5) (max b 0) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right b 0)]
    intro i
    have hrad_le : spatialRadius x ≤ max b 0 := le_trans hx.2.1 (le_max_left b 0)
    have hsq_le : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ (max b 0) ^ 2 := by
      have h0 : 0 ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by positivity
      calc x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2
          = (spatialRadius x) ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ (max b 0) ^ 2 := sq_le_sq'
            (by linarith [show 0 ≤ spatialRadius x from Real.sqrt_nonneg _, le_max_right b 0]) hrad_le
    fin_cases i
    · simp [hx.2.2]
    · dsimp; rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), le_max_right b 0]
    · dsimp; rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4), le_max_right b 0]
    · dsimp; rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4), le_max_right b 0]
    · dsimp; rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), le_max_right b 0]
  have hA_comp : IsCompact A := (isCompact_closedBall (0 : Coord5) (max b 0)).of_isClosed_subset hA_closed hA_sub
  have hA_dom : A ⊆ endDomain S.R_end := fun x hx => lt_of_lt_of_le ha hx.1
  exact hA_comp.image_of_continuousOn (S.endChart_smooth.continuousOn.mono hA_dom)

private lemma isPreconnected_subset_or_subset {α : Type*} [TopologicalSpace α]
    {s u v : Set α} (hs : IsPreconnected s) (hu : IsOpen u) (hv : IsOpen v)
    (hdisj : s ∩ (u ∩ v) = ∅) (hcov : s ⊆ u ∪ v) : s ⊆ u ∨ s ⊆ v := by
  by_cases hvn : (s ∩ v).Nonempty
  · by_cases hun : (s ∩ u).Nonempty
    · obtain ⟨x, hx⟩ := hs u v hu hv hcov hun hvn
      rw [hdisj] at hx
      exact hx.elim
    · exact Or.inr fun x hx => (hcov hx).resolve_left fun hxu => hun ⟨x, hx, hxu⟩
  · exact Or.inl fun x hx => (hcov hx).resolve_right fun hxv => hvn ⟨x, hx, hxv⟩

private lemma rad0_bounded_on_compact_slice (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1)
    {K : Set S.M} (hK : IsCompact K) (hK_sub : K ⊆ S.slice) :
    ∃ M : ℝ, ∀ p ∈ K ∩ S.exterior, rad 0 (c2.orbitMap p) ≤ M := by
  have hrad_cont : Continuous (rad 0) :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add ((continuous_snd.sub continuous_const).pow 2))
  have hloc : ∀ p ∈ K, ∃ W : Set S.M, IsOpen W ∧ p ∈ W ∧
      ∃ M : ℝ, ∀ y ∈ W ∩ S.exterior, rad 0 (c2.orbitMap y) ≤ M := by
    intro p hp
    have hp_sl : p ∈ S.slice := hK_sub hp
    rcases S.slice_subset hp_sl with hp_ext | hp_hor
    · have hcont : ContinuousAt (fun y => rad 0 (c2.orbitMap y)) p :=
        hrad_cont.continuousAt.comp
          (c2.orbitMap_continuous.continuousAt ((isOpen_exterior S).mem_nhds hp_ext))
      have hev := hcont.eventually (Iio_mem_nhds (lt_add_one (rad 0 (c2.orbitMap p))))
      obtain ⟨W, hW_sub, hW_open, hp_W⟩ := mem_nhds_iff.mp hev
      exact ⟨W, hW_open, hp_W, rad 0 (c2.orbitMap p) + 1, fun y hy => (hW_sub hy.1).le⟩
    · have hp_fr : p ∈ S.slice ∩ frontier S.exterior := ⟨hp_sl, hp_hor.1⟩
      dsimp only [SmoothVacuumBlackHoleExterior.exterior] at *; rw [← S.horizonEmb_range] at hp_fr
      obtain ⟨q, rfl⟩ := hp_fr
      obtain ⟨x_H, _, hlim⟩ := c2.horizon_limit q
      have hrad_lim : Tendsto (fun y => rad 0 (c2.orbitMap y))
          (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (rad 0 (0, x_H))) :=
        (hrad_cont.tendsto (0, x_H)).comp hlim
      have hev := hrad_lim.eventually (Iio_mem_nhds (lt_add_one (rad 0 (0, x_H))))
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨W, hW_sub, hW_open, hp_W⟩ := mem_nhds_iff.mp hev
      exact ⟨W, hW_open, hp_W, rad 0 (0, x_H) + 1, fun y hy => (hW_sub hy.1 hy.2).le⟩
  choose W hW_open hp_W hM using fun p : K => hloc p.1 p.2
  choose M hM_bd using hM
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun p : K => W p) (fun p => hW_open p)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hp_W ⟨x, hx⟩⟩)
  by_cases hKe : K.Nonempty
  · have ht_ne : t.Nonempty := by
      obtain ⟨x, hx⟩ := hKe
      have hmem := ht_cov hx
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨p, hp_t, _⟩ := hmem
      exact ⟨p, hp_t⟩
    refine ⟨t.sup' ht_ne M, fun y hy => ?_⟩
    have hmem := ht_cov hy.1
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨p, hp_t, hy_W⟩ := hmem
    exact le_trans (hM_bd p y ⟨hy_W, hy.2⟩) (Finset.le_sup' M hp_t)
  · exact ⟨0, fun y hy => (hKe ⟨y, hy.1⟩).elim⟩

/-- For every `R ≥ S.R_end`, the truncated slice core `S.slice \ S.endChart '' endDomain R` is
compact. -/
theorem isCompact_slice_diff_endDomain (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) {R : ℝ} (hR : S.R_end ≤ R) :
    IsCompact (S.slice \ S.endChart '' endDomain R) := by
  let K0 : Set S.M := S.slice \ S.endRegion
  have hK0_comp : IsCompact K0 := S.slice_compact_core
  have hK0_ne : K0.Nonempty := by
    have : Nonempty S.H := ConnectedSpace.toNonempty
    let q0 : S.H := Classical.arbitrary S.H
    have hq0_mem : S.horizonEmb q0 ∈ S.slice ∩ frontier S.exterior := by
      dsimp only [SmoothVacuumBlackHoleExterior.exterior]; rw [← S.horizonEmb_range]; exact ⟨q0, rfl⟩
    have hq0_not_end : S.horizonEmb q0 ∉ S.endRegion := fun h => by
      have hnot := hq0_mem.2.2
      rw [(isOpen_exterior S).interior_eq] at hnot
      exact hnot (endRegion_subset_exterior S h)
    exact ⟨S.horizonEmb q0, hq0_mem.1, hq0_not_end⟩
  -- Build a relatively compact open neighborhood `U` of `K0` in `S.M` using coordinate charts
  have hloc_comp : ∀ p : S.M, ∃ V : Set S.M, IsOpen V ∧ p ∈ V ∧ IsCompact (closure V) := by
    intro p
    let e := chartAt Coord5 p
    have hp_src : p ∈ e.source := mem_chart_source Coord5 p
    have hp_tgt : e p ∈ e.target := e.map_source hp_src
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) hp_tgt
    have hcb_sub : Metric.closedBall (e p) (ε / 2) ⊆ e.target :=
      Subset.trans (Metric.closedBall_subset_ball (by linarith)) hball
    let V : Set S.M := e.source ∩ e ⁻¹' Metric.ball (e p) (ε / 2)
    have hV_open : IsOpen V := e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hp_V : p ∈ V := ⟨hp_src, Metric.mem_ball_self (by linarith)⟩
    have hK_cb : IsCompact (e.symm '' Metric.closedBall (e p) (ε / 2)) :=
      (isCompact_closedBall (e p) (ε / 2)).image_of_continuousOn (e.continuousOn_invFun.mono hcb_sub)
    have hV_sub : V ⊆ e.symm '' Metric.closedBall (e p) (ε / 2) := by
      intro y hy
      exact ⟨e y, Metric.ball_subset_closedBall hy.2, e.left_inv hy.1⟩
    exact ⟨V, hV_open, hp_V, hK_cb.of_isClosed_subset isClosed_closure
      (closure_minimal hV_sub hK_cb.isClosed)⟩
  choose V hV_open hp_V hV_comp using fun p : S.M => hloc_comp p
  obtain ⟨t, ht_cov⟩ := hK0_comp.elim_finite_subcover V hV_open
    (fun p _ => Set.mem_iUnion.mpr ⟨p, hp_V p⟩)
  let U : Set S.M := ⋃ p ∈ t, V p
  have hU_open : IsOpen U := isOpen_biUnion fun p _ => hV_open p
  have hK0_sub_U : K0 ⊆ U := ht_cov
  have hclU_comp : IsCompact (closure U) := by
    have hcl_eq : closure U = ⋃ p ∈ t, closure (V p) := by
      rw [show U = ⋃ p ∈ t, V p from rfl, t.closure_biUnion]
    rw [hcl_eq]
    exact t.isCompact_biUnion fun p _ => hV_comp p
  have hclUS_comp : IsCompact (closure U ∩ S.slice) :=
    hclU_comp.inter_right S.slice_closed
  -- Bound `rad 0 (c2.orbitMap ·)` on `closure U ∩ S.slice ∩ S.exterior`
  obtain ⟨M_U, hM_U⟩ := rad0_bounded_on_compact_slice S c1 c2 hclUS_comp Set.inter_subset_right
  -- Frontier `F = (closure U ∩ S.slice) \ U` in `S.slice`
  let F : Set S.M := (closure U ∩ S.slice) \ U
  have hF_comp : IsCompact F := hclUS_comp.diff hU_open
  have hF_sub_end : F ⊆ S.slice ∩ S.endRegion := by
    intro p hp
    refine ⟨hp.1.2, ?_⟩
    by_contra hnot
    exact hp.2 (hK0_sub_U ⟨hp.1.2, hnot⟩)
  have hF_ne : F.Nonempty := by
    by_contra hF_empty
    rw [Set.not_nonempty_iff_eq_empty] at hF_empty
    have hU_clopen : closure U ∩ S.slice = U ∩ S.slice := by
      apply Subset.antisymm
      · intro p hp
        refine ⟨?_, hp.2⟩
        by_contra hnot
        have : p ∈ F := ⟨hp, hnot⟩
        rw [hF_empty] at this
        exact this
      · exact Set.inter_subset_inter_left S.slice subset_closure
    have hsub_all : S.slice ⊆ U := by
      have hconn := S.slice_connected.isPreconnected
      have hcov : S.slice ⊆ U ∪ (closure U)ᶜ := fun p hp => by
        by_cases hpU : p ∈ U
        · exact Or.inl hpU
        · refine Or.inr fun hcl => hpU ?_
          have hmem : p ∈ closure U ∩ S.slice := ⟨hcl, hp⟩
          rw [hU_clopen] at hmem
          exact hmem.1
      have hdisj : S.slice ∩ (U ∩ (closure U)ᶜ) = ∅ := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hpU, hnot⟩; exact hnot (subset_closure hpU)
      have h1 : (S.slice ∩ U).Nonempty :=
        let ⟨p, hp⟩ := hK0_ne; ⟨p, hp.1, hK0_sub_U hp⟩
      rcases isPreconnected_subset_or_subset hconn hU_open isClosed_closure.isOpen_compl
          hdisj hcov with hL | hR
      · exact hL
      · obtain ⟨p, hpS, hpU⟩ := h1
        exact (hR hpS (subset_closure hpU)).elim
    obtain ⟨R_big, hR_big_ge, hR_big⟩ := c2.orbitMap_proper_end (M_U + 1)
    let x_big : Coord5 := ![0, R_big + 1, 0, 0, 0]
    have hx_rad : spatialRadius x_big = R_big + 1 := by
      simp [spatialRadius, x_big]
      exact Real.sqrt_sq (by linarith [S.R_end_pos, hR_big_ge])
    have hx_dom : x_big ∈ endDomain S.R_end := by
      change S.R_end < spatialRadius x_big; rw [hx_rad]; linarith [hR_big_ge]
    have hp_sl : S.endChart x_big ∈ S.slice := by
      have : S.endChart x_big ∈ S.slice ∩ S.endRegion := by
        dsimp only [SmoothVacuumBlackHoleExterior.endRegion]; rw [S.slice_end_compat]; exact ⟨x_big, ⟨hx_dom, rfl⟩, rfl⟩
      exact this.1
    have hp_ext : S.endChart x_big ∈ S.exterior :=
      endRegion_subset_exterior S ⟨x_big, hx_dom, rfl⟩
    have hle := hM_U (S.endChart x_big) ⟨⟨subset_closure (hsub_all hp_sl), hp_sl⟩, hp_ext⟩
    have hgt := hR_big x_big (by rw [hx_rad]; linarith)
    linarith
  -- Minimum and maximum of `r = spatialRadius ∘ S.endChartInv` on compact nonempty `F`
  have hr_cont : ContinuousOn (fun p => spatialRadius (S.endChartInv p)) F :=
    continuous_spatialRadius.comp_continuousOn
      (S.endChartInv_smooth.continuousOn.mono (Subset.trans hF_sub_end Set.inter_subset_right))
  obtain ⟨p_min, hp_min_F, hp_min_le⟩ := hF_comp.exists_isMinOn hF_ne hr_cont
  obtain ⟨p_max, hp_max_F, hp_max_ge⟩ := hF_comp.exists_isMaxOn hF_ne hr_cont
  let r_min : ℝ := spatialRadius (S.endChartInv p_min)
  let r_max : ℝ := spatialRadius (S.endChartInv p_max)
  have hr_min_gt : S.R_end < r_min := by
    obtain ⟨x, hx, hxp⟩ := (hF_sub_end hp_min_F).2
    change S.R_end < spatialRadius (S.endChartInv p_min)
    rw [← hxp, S.endChart_left_inv x hx]
    exact hx
  have hr_min_le_max : r_min ≤ r_max := hp_min_le hp_max_F
  -- Inner collar `C_in` is connected and disjoint from `F`, hence `C_in ⊆ U` or `C_in ∩ U = ∅`
  let S_in : Set Coord5 := {x : Coord5 | S.R_end < spatialRadius x ∧ spatialRadius x < r_min ∧ x 0 = 0}
  let C_in : Set S.M := S.endChart '' S_in
  have hCin_conn : IsConnected C_in :=
    (isConnected_shell_Ioo S.R_end_pos hr_min_gt).image S.endChart
      (S.endChart_smooth.continuousOn.mono fun x hx => hx.1)
  have hCin_sub_sl : C_in ⊆ S.slice := by
    rintro _ ⟨x, hx, rfl⟩
    have : S.endChart x ∈ S.slice ∩ S.endRegion := by
      dsimp only [SmoothVacuumBlackHoleExterior.endRegion]; rw [S.slice_end_compat]; exact ⟨x, ⟨hx.1, hx.2.2⟩, rfl⟩
    exact this.1
  have hCin_disj_F : Disjoint C_in F := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hF
    have hge : r_min ≤ spatialRadius (S.endChartInv (S.endChart x)) := hp_min_le hF
    rw [S.endChart_left_inv x hx.1] at hge
    linarith [hx.2.1]
  have hCin_sub_U : C_in ⊆ U := by
    have hcov : C_in ⊆ U ∪ (closure U)ᶜ := fun p hp => by
      by_cases hpU : p ∈ U
      · exact Or.inl hpU
      · refine Or.inr fun hcl => Set.disjoint_left.mp hCin_disj_F hp ⟨⟨hcl, hCin_sub_sl hp⟩, hpU⟩
    have hdisj_in : C_in ∩ (U ∩ (closure U)ᶜ) = ∅ := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hpU, hnot⟩; exact hnot (subset_closure hpU)
    rcases isPreconnected_subset_or_subset hCin_conn.isPreconnected hU_open
        isClosed_closure.isOpen_compl hdisj_in hcov with hL | hR
    · exact hL
    · -- Rule out `C_in ⊆ (closure U)ᶜ` using connectedness of `S.slice`
      exfalso
      let S_out : Set Coord5 := {x : Coord5 | r_max < spatialRadius x ∧ x 0 = 0}
      let C_out : Set S.M := S.endChart '' S_out
      have hCout_conn : IsConnected C_out :=
        (isConnected_shell_Ioi (lt_of_lt_of_le (lt_trans S.R_end_pos hr_min_gt) hr_min_le_max)).image
          S.endChart (S.endChart_smooth.continuousOn.mono fun x hx =>
            lt_of_lt_of_le (lt_of_lt_of_le hr_min_gt hr_min_le_max) hx.1.le)
      have hCout_sub_sl : C_out ⊆ S.slice := by
        rintro _ ⟨x, hx, rfl⟩
        have hx_dom : x ∈ endDomain S.R_end :=
          lt_of_lt_of_le (lt_of_lt_of_le hr_min_gt hr_min_le_max) hx.1.le
        have : S.endChart x ∈ S.slice ∩ S.endRegion := by
          dsimp only [SmoothVacuumBlackHoleExterior.endRegion]; rw [S.slice_end_compat]; exact ⟨x, ⟨hx_dom, hx.2⟩, rfl⟩
        exact this.1
      have hCout_disj_F : Disjoint C_out F := by
        rw [Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ hF
        have hx_dom : x ∈ endDomain S.R_end :=
          lt_of_lt_of_le (lt_of_lt_of_le hr_min_gt hr_min_le_max) hx.1.le
        have hle : spatialRadius (S.endChartInv (S.endChart x)) ≤ r_max := hp_max_ge hF
        rw [S.endChart_left_inv x hx_dom] at hle
        linarith [hx.1]
      have hCout_disj_U : C_out ⊆ (closure U)ᶜ := by
        have hcov_out : C_out ⊆ U ∪ (closure U)ᶜ := fun p hp => by
          by_cases hpU : p ∈ U
          · exact Or.inl hpU
          · exact Or.inr fun hcl => Set.disjoint_left.mp hCout_disj_F hp ⟨⟨hcl, hCout_sub_sl hp⟩, hpU⟩
        have hdisj_out : C_out ∩ (U ∩ (closure U)ᶜ) = ∅ := by
          ext p; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hpU, hnot⟩; exact hnot (subset_closure hpU)
        rcases isPreconnected_subset_or_subset hCout_conn.isPreconnected hU_open
            isClosed_closure.isOpen_compl hdisj_out hcov_out with hL_out | hR_out
        · exfalso
          obtain ⟨R_big, hR_big_ge, hR_big⟩ := c2.orbitMap_proper_end (M_U + 1)
          let R_use : ℝ := max R_big r_max + 1
          let x_big : Coord5 := ![0, R_use, 0, 0, 0]
          have hR_use_pos : 0 < R_use := by
            have := lt_trans S.R_end_pos hr_min_gt
            linarith [le_max_right R_big r_max, hr_min_le_max]
          have hx_rad : spatialRadius x_big = R_use := by
            simp [spatialRadius, x_big, Real.sqrt_sq hR_use_pos.le]
          have hx_out : x_big ∈ S_out := ⟨by rw [hx_rad]; linarith [le_max_right R_big r_max], rfl⟩
          have hp_out : S.endChart x_big ∈ C_out := ⟨x_big, hx_out, rfl⟩
          have hx_dom : x_big ∈ endDomain S.R_end := by
            change S.R_end < spatialRadius x_big
            rw [hx_rad]; linarith [le_max_left R_big r_max, hR_big_ge]
          have hle := hM_U (S.endChart x_big)
            ⟨⟨subset_closure (hL_out hp_out), hCout_sub_sl hp_out⟩,
              endRegion_subset_exterior S ⟨x_big, hx_dom, rfl⟩⟩
          have hgt := hR_big x_big (by rw [hx_rad]; linarith [le_max_left R_big r_max])
          linarith
        · exact hR_out
      let Z : Set S.M := S.endChart ''
        {x : Coord5 | r_min ≤ spatialRadius x ∧ spatialRadius x ≤ r_max ∧ x 0 = 0}
      have hZ_comp : IsCompact Z := isCompact_closed_annulus_slice S hr_min_gt
      have hZ_sub_end : Z ⊆ S.endRegion := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, lt_of_lt_of_le hr_min_gt hx.1, rfl⟩
      let U' : Set S.M := U \ Z
      have hU'_open : IsOpen U' := hU_open.sdiff hZ_comp.isClosed
      have hK0_sub_U' : K0 ⊆ U' := fun p hp => ⟨hK0_sub_U hp, fun hZ => hp.2 (hZ_sub_end hZ)⟩
      have hU'_disj_end : Disjoint (S.slice ∩ U') S.endRegion := by
        rw [Set.disjoint_left]
        rintro p ⟨hp_sl, hp_U, hp_notZ⟩ hp_end
        have hp_mem : p ∈ S.slice ∩ S.endRegion := ⟨hp_sl, hp_end⟩
        dsimp only [SmoothVacuumBlackHoleExterior.endRegion] at *; rw [S.slice_end_compat] at hp_mem
        obtain ⟨x, ⟨hx_dom, hx0⟩, rfl⟩ := hp_mem
        rcases lt_or_ge (spatialRadius x) r_min with hlt | hge
        · exact hR ⟨x, ⟨hx_dom, hlt, hx0⟩, rfl⟩ (subset_closure hp_U)
        · rcases le_or_gt (spatialRadius x) r_max with hle | hgt
          · exact hp_notZ ⟨x, ⟨hge, hle, hx0⟩, rfl⟩
          · exact hCout_disj_U ⟨x, ⟨hgt, hx0⟩, rfl⟩ (subset_closure hp_U)
      have hcov_sl : S.slice ⊆ U' ∪ S.endRegion := fun p hp => by
        by_cases hpe : p ∈ S.endRegion
        · exact Or.inr hpe
        · exact Or.inl (hK0_sub_U' ⟨hp, hpe⟩)
      have hdisj_sl : S.slice ∩ (U' ∩ S.endRegion) = ∅ := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hp_sl, hp_U', hp_end⟩
        exact Set.disjoint_left.mp hU'_disj_end ⟨hp_sl, hp_U'⟩ hp_end
      rcases isPreconnected_subset_or_subset S.slice_connected.isPreconnected hU'_open
          S.endChart_open hdisj_sl hcov_sl with hSL | hSR
      · obtain ⟨p, hp_in⟩ := hCin_conn.nonempty
        exact Set.disjoint_left.mp hU'_disj_end ⟨hCin_sub_sl hp_in, hSL (hCin_sub_sl hp_in)⟩
          (by rcases hp_in with ⟨x, hx, rfl⟩; exact ⟨x, hx.1, rfl⟩)
      · obtain ⟨p, hp0⟩ := hK0_ne
        exact hp0.2 (hSR hp0.1)
  -- Assemble the compact cover for `S.slice \ S.endChart '' endDomain R`
  let R' : ℝ := max R r_min
  let A_mid : Set S.M := S.endChart ''
    {x : Coord5 | r_min ≤ spatialRadius x ∧ spatialRadius x ≤ R' ∧ x 0 = 0}
  have hAmid_comp : IsCompact A_mid := isCompact_closed_annulus_slice S hr_min_gt
  have hclosed : IsClosed (S.slice \ S.endChart '' endDomain R) :=
    S.slice_closed.sdiff (isOpen_endChart_image S hR)
  have hsub : S.slice \ S.endChart '' endDomain R ⊆ (closure U ∩ S.slice) ∪ A_mid := by
    intro p ⟨hp_sl, hp_notR⟩
    by_cases hp_end : p ∈ S.endRegion
    · have hp_mem : p ∈ S.slice ∩ S.endRegion := ⟨hp_sl, hp_end⟩
      dsimp only [SmoothVacuumBlackHoleExterior.endRegion] at *; rw [S.slice_end_compat] at hp_mem
      obtain ⟨x, ⟨hx_dom, hx0⟩, rfl⟩ := hp_mem
      have hle_R : spatialRadius x ≤ R := by
        by_contra hgt
        push Not at hgt
        exact hp_notR ⟨x, hgt, rfl⟩
      rcases lt_or_ge (spatialRadius x) r_min with hlt | hge
      · exact Or.inl ⟨subset_closure (hCin_sub_U ⟨x, ⟨hx_dom, hlt, hx0⟩, rfl⟩), hp_sl⟩
      · exact Or.inr ⟨x, ⟨hge, le_trans hle_R (le_max_left R r_min), hx0⟩, rfl⟩
    · exact Or.inl ⟨subset_closure (hK0_sub_U ⟨hp_sl, hp_end⟩), hp_sl⟩
  exact (hclUS_comp.union hAmid_comp).of_isClosed_subset hclosed hsub

/-! ## 2. Normal Orthogonality and Continuity for `SpacelikeMarking` -/

private lemma spacelikeMarking_orth_of_invariant_curve (S : SmoothVacuumBlackHoleExterior)
    {X N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N]
    (m : SpacelikeMarking S.g X N)
    (hdim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ Coord5)
    (s : N) {f : ℝ → S.M}
    (hf_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ f 0)
    (hf0 : f 0 = m.map s)
    (hf_ran : ∀ θ : ℝ, f θ ∈ Set.range m.map) :
    S.g.form (m.map s) (m.normal s)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f 0 (1 : ℝ)) = 0 := by
  choose γ hγ_eq using hf_ran
  have hγ0 : γ 0 = s := m.embedded.isEmbedding.injective ((hγ_eq 0).trans hf0)
  have hγ_cont : ContinuousAt γ 0 := by
    rw [m.embedded.isEmbedding.isInducing.continuousAt_iff]
    have hcomp : m.map ∘ γ = f := funext hγ_eq
    rw [hcomp]
    exact hf_sm.continuousAt
  let u := chartAt X s
  let c := chartAt Coord5 (m.map s)
  have hu : u ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) ∞ N := IsManifold.chart_mem_maximalAtlas s
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M := IsManifold.chart_mem_maximalAtlas (m.map s)
  obtain ⟨W, e, hW_open, hus_W, hW_sub, _, h0us_src, he_tgt, _, _, he_symm_sm, he_val⟩ :=
    m.local_collar hdim u c hu hc (mem_chart_source X s) (mem_chart_source Coord5 (m.map s))
  -- Near `θ = 0`, `γ θ = u.symm ((e.symm (c (f θ))).2)`, hence `γ` is smooth at `0`
  let g_rhs : ℝ → N := fun θ => u.symm ((e.symm (c (f θ))).2)
  have hγ_ev : γ =ᶠ[𝓝 (0 : ℝ)] g_rhs := by
    have h1 : ∀ᶠ θ in 𝓝 (0 : ℝ), γ θ ∈ u.source :=
      hγ_cont.preimage_mem_nhds (u.open_source.mem_nhds (hγ0.symm ▸ mem_chart_source X s))
    have h2 : ∀ᶠ θ in 𝓝 (0 : ℝ), u (γ θ) ∈ W := by
      have hu_cont : ContinuousAt (fun θ => u (γ θ)) 0 :=
        (u.continuousAt (hγ0.symm ▸ mem_chart_source X s)).comp hγ_cont
      exact hu_cont.preimage_mem_nhds (hW_open.mem_nhds (by simpa [hγ0] using hus_W))
    have h3 : ∀ᶠ θ in 𝓝 (0 : ℝ), ((0 : ℝ), u (γ θ)) ∈ e.source := by
      have hpair : ContinuousAt (fun θ => ((0 : ℝ), u (γ θ))) 0 :=
        continuousAt_const.prodMk ((u.continuousAt (hγ0.symm ▸ mem_chart_source X s)).comp hγ_cont)
      exact hpair.preimage_mem_nhds (e.open_source.mem_nhds (by simpa [hγ0] using h0us_src))
    filter_upwards [h1, h2, h3] with θ hθ1 hθ2 hθ3
    have hcf : c (f θ) = e (0, u (γ θ)) := by
      rw [← hγ_eq θ, (he_val (u (γ θ)) hθ2).1]
      change c (m.map (γ θ)) = c (m.map (u.symm (u (γ θ))))
      rw [u.left_inv hθ1]
    change γ θ = u.symm ((e.symm (c (f θ))).2)
    rw [hcf, e.left_inv hθ3]
    exact (u.left_inv hθ1).symm
  have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, X) γ 0 := by
    have hcf0 : c (f 0) = e (0, u s) := by
      rw [hf0, (he_val (u s) hus_W).1]
      change c (m.map s) = c (m.map (u.symm (u s)))
      rw [u.left_inv (mem_chart_source X s)]
    have hcf_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (c ∘ f) 0 :=
      (contMDiffAt_of_mem_maximalAtlas hc (hf0.symm ▸ mem_chart_source Coord5 (m.map s))).comp 0 hf_sm
    have hes_sm : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ × X) ∞ e.symm (c (f 0)) :=
      (he_symm_sm.contDiffAt (e.open_target.mem_nhds (hcf0 ▸ e.map_source h0us_src))).contMDiffAt
    have hsnd_sm : ContMDiffAt 𝓘(ℝ, ℝ × X) 𝓘(ℝ, X) ∞ Prod.snd (e.symm (c (f 0))) :=
      contDiffAt_snd.contMDiffAt
    have hus_eq : (e.symm (c (f 0))).2 = u s := by
      rw [hcf0, e.left_inv h0us_src]
    have husymm_sm : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, X) ∞ u.symm ((e.symm (c (f 0))).2) :=
      contMDiffAt_symm_of_mem_maximalAtlas hu (hus_eq ▸ u.map_source (mem_chart_source X s))
    have hg_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, X) ∞ g_rhs 0 :=
      husymm_sm.comp 0 (hsnd_sm.comp 0 (hes_sm.comp 0 hcf_sm))
    exact (hg_sm.congr_of_eventuallyEq hγ_ev).mdifferentiableAt (by simp)
  have hm_mdiff : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, Coord5) m.map (γ 0) :=
    m.embedded.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hchain := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, X)) (I'' := 𝓘(ℝ, Coord5)) 0 hm_mdiff hγ_mdiff)
  have hfun_eq : m.map ∘ γ = f := funext hγ_eq
  have hchain' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f 0 (1 : ℝ) =
      (congrArg m.map hγ0 |>.trans hf0.symm) ▸
        mfderiv 𝓘(ℝ, X) 𝓘(ℝ, Coord5) m.map (γ 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, X) γ 0 (1 : ℝ)) := by
    subst hfun_eq
    subst hγ0
    exact hchain
  generalize hq : f 0 = q at hf0 hchain' ⊢
  subst hf0
  subst hγ0
  rw [hchain']
  exact m.orth (γ 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, X) γ 0 (1 : ℝ))

private lemma spacelikeMarking_continuous_form_T_normal (S : SmoothVacuumBlackHoleExterior)
    {X N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N]
    (m : SpacelikeMarking S.g X N) :
    Continuous (fun s : N => S.g.form (m.map s) (S.T (m.map s)) (m.normal s)) := by
  rw [continuous_iff_continuousAt]
  intro s0
  let u := chartAt X s0
  let c := chartAt Coord5 (m.map s0)
  have hu : u ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) ∞ N := IsManifold.chart_mem_maximalAtlas s0
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Coord5) ∞ S.M := IsManifold.chart_mem_maximalAtlas (m.map s0)
  have hs0_u : s0 ∈ u.source := mem_chart_source X s0
  have hms0_c : m.map s0 ∈ c.source := mem_chart_source Coord5 (m.map s0)
  have hV_nhds : {s : N | s ∈ u.source ∧ m.map s ∈ c.source} ∈ 𝓝 s0 :=
    inter_mem (u.open_source.mem_nhds hs0_u)
      ((m.embedded.contMDiff.continuous.continuousAt).preimage_mem_nhds (c.open_source.mem_nhds hms0_c))
  have hm_sm := AtlasChart.metricInChart_smooth S.g.toPseudoRiemannianMetric c hc
  have hcoord := m.coordinates_smooth u c hu hc (u.map_source hs0_u) (by simpa [u.left_inv hs0_u] using hms0_c)
  have hpar_cont : ContinuousAt (fun s : N => c (m.map s)) s0 :=
    (c.continuousAt hms0_c).comp m.embedded.contMDiff.continuous.continuousAt
  have hmet_cont : ContinuousAt
      (fun s : N => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c (c (m.map s))) s0 :=
    ContinuousAt.comp (f := fun s : N => c (m.map s))
      (g := AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c)
      (hm_sm.continuousOn.continuousAt (c.open_target.mem_nhds (c.map_source hms0_c))) hpar_cont
  have hnorm_cont : ContinuousAt (fun s : N => mvfderiv 𝓘(ℝ, Coord5) c (m.map s) (m.normal s)) s0 := by
    have h1 : ContinuousAt (fun s : N => m.normalCoordinates u c (u s)) s0 :=
      hcoord.2.1.continuousAt.comp (u.continuousAt hs0_u)
    refine h1.congr ?_
    filter_upwards [hV_nhds] with s hs
    have hu_eq : u.symm (u s) = s := u.left_inv hs.1
    simp only [SpacelikeMarking.normalCoordinates]
    rw [hu_eq]
  have hT_cont : ContinuousAt (fun s : N => mvfderiv 𝓘(ℝ, Coord5) c (m.map s) (S.T (m.map s))) s0 := by
    let tMap := tangentMap 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c
    have hTc : ContMDiffAt 𝓘(ℝ, Coord5) (𝓘(ℝ, Coord5)).tangent ∞
        (fun p : S.M => TotalSpace.mk' Coord5 p (S.T p)) (m.map s0) :=
      (smooth_T S).contMDiffAt
    have htc : ContMDiffAt (𝓘(ℝ, Coord5)).tangent (𝓘(ℝ, Coord5)).tangent ∞ tMap
        (TotalSpace.mk' Coord5 (m.map s0) (S.T (m.map s0))) :=
      (contMDiffAt_of_mem_maximalAtlas hc hms0_c).contMDiffAt_tangentMap (by simp)
    have hsnd : ContMDiffAt (𝓘(ℝ, Coord5)).tangent 𝓘(ℝ, Coord5) ∞
        (fun z : TangentBundle 𝓘(ℝ, Coord5) Coord5 => z.2)
        (tMap (TotalSpace.mk' Coord5 (m.map s0) (S.T (m.map s0)))) :=
      (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Coord5 𝓘(ℝ, Coord5)).contMDiffAt
    exact (hsnd.comp (m.map s0) (htc.comp (m.map s0) hTc)).continuousAt.comp
      m.embedded.contMDiff.continuous.continuousAt
  have hcomp_cont : ContinuousAt
      (fun s : N => AtlasChart.metricInChart S.g.toPseudoRiemannianMetric c (c (m.map s))
        (mvfderiv 𝓘(ℝ, Coord5) c (m.map s) (S.T (m.map s)))
        (mvfderiv 𝓘(ℝ, Coord5) c (m.map s) (m.normal s))) s0 :=
    (hmet_cont.clm_apply hT_cont).clm_apply hnorm_cont
  refine hcomp_cont.congr ?_
  filter_upwards [hV_nhds] with s hs
  have hinv := AtlasConnection.mvfderiv_chart_isInvertible c hc hs.2
  have h1 : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (m.map s)).inverse
      (mvfderiv 𝓘(ℝ, Coord5) c (m.map s) (S.T (m.map s))) = S.T (m.map s) :=
    hinv.inverse_apply_self (S.T (m.map s))
  have h2 : (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (m.map s)).inverse
      (mvfderiv 𝓘(ℝ, Coord5) c (m.map s) (m.normal s)) = m.normal s :=
    hinv.inverse_apply_self (m.normal s)
  have hleft : c.symm (c (m.map s)) = m.map s := c.left_inv hs.2
  change S.g.form (c.symm (c (m.map s)))
      ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (c.symm (c (m.map s)))).inverse
        (mvfderiv 𝓘(ℝ, Coord5) c (m.map s) (S.T (m.map s))))
      ((mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) c (c.symm (c (m.map s)))).inverse
        (mvfderiv 𝓘(ℝ, Coord5) c (m.map s) (m.normal s))) =
    S.g.form (m.map s) (S.T (m.map s)) (m.normal s)
  generalize c.symm (c (m.map s)) = q at hleft ⊢
  subst hleft
  rw [h1, h2]

/-! ## 3. Uniform Local Lapse Boundedness (`InfinityAndCornersData.lapseBounded`) -/

private lemma axialFlow_mem_frontier_exterior (S : SmoothVacuumBlackHoleExterior)
    (θ₁ θ₂ : ℝ) {p : S.M} (hp : p ∈ frontier S.exterior) :
    S.axialFlow θ₁ θ₂ p ∈ frontier S.exterior := by
  let h : S.M ≃ₜ S.M :=
    { toFun := S.axialFlow θ₁ θ₂
      invFun := S.axialFlow (-θ₁) (-θ₂)
      left_inv := fun q => by rw [← S.axial_add]; simp [S.axial_zero]
      right_inv := fun q => by rw [← S.axial_add]; simp [S.axial_zero]
      continuous_toFun :=
        (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).continuous
      continuous_invFun :=
        (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_const).prodMk contMDiff_id)).continuous }
  have himg : h '' S.exterior = S.exterior := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩; exact axialFlow_mem_exterior S θ₁ θ₂ hx
    · intro hq
      refine ⟨S.axialFlow (-θ₁) (-θ₂) q, axialFlow_mem_exterior S (-θ₁) (-θ₂) hq, ?_⟩
      change S.axialFlow θ₁ θ₂ (S.axialFlow (-θ₁) (-θ₂) q) = q
      rw [← S.axial_add]; simp [S.axial_zero]
  have hfr := h.image_frontier S.exterior
  rw [himg] at hfr
  rw [← hfr]
  exact ⟨p, hp, rfl⟩

/-- **Local Weyl Lapse Boundedness (`InfinityAndCornersData.lapseBounded`)**:
holds uniformly for all `R > 0` in both nondegenerate (`0 < S.κ`) and degenerate (`S.κ = 0`)
regimes. -/
theorem lapseBounded_of_data (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (c2 : GlobalWeylMapData S c1) :
    ∀ R : ℝ, 0 < R → ∃ B : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Set.Ioo (-1 : ℝ) 1 →
      p.1 ≤ R → c2.w.lapseSq (Weyl.meridian c2.e.h p) ≤ B := by
  intro R hR
  -- Every meridian point with `0 < p.1 ≤ R` and `p.2 ∈ (-1, 1)` has `rad 0 ≤ R + e.h / 2`
  let R_W : ℝ := R + c2.e.h / 2 + 1
  obtain ⟨R_e, hRe_ge, hRe_prop⟩ := c2.orbitMap_proper_end R_W
  let K_S : Set S.M := S.slice \ S.endChart '' endDomain R_e
  have hKS_comp : IsCompact K_S := isCompact_slice_diff_endDomain S c1 c2 hRe_ge
  -- Open collar neighborhood `W` of `Set.range S.horizonEmb` contained in a compact collar slice
  obtain ⟨U_H, hUH_open, hUH_hor, hUH_sub⟩ := S.sliceCollar_nhds
  let O_H : Set (HorizonCylinder S.H) := Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ
  have hOH_open : IsOpen O_H := isOpen_Ioo.prod isOpen_univ
  obtain ⟨V_H, hVH_open, hVH_pre⟩ := S.sliceCollar.embedded.isEmbedding.isInducing.isOpen_iff.mp hOH_open
  let W : Set S.M := U_H ∩ V_H
  have hW_open : IsOpen W := hUH_open.inter hVH_open
  have hhor_sub_W : Set.range S.horizonEmb ⊆ W := by
    rintro _ ⟨q, rfl⟩
    refine ⟨hUH_hor ⟨q, rfl⟩, ?_⟩
    rw [← S.sliceCollar_zero q]
    have h0q : ((0 : ℝ), q) ∈ O_H := ⟨⟨by norm_num, by norm_num⟩, trivial⟩
    rw [← hVH_pre] at h0q
    exact h0q
  -- Compact bound `B_hor` on `[-1, 1] × S.H` via `S.sliceCollar`
  let K_col : Set (HorizonCylinder S.H) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.univ
  have hKcol_comp : IsCompact K_col := isCompact_Icc.prod isCompact_univ
  let f_col : HorizonCylinder S.H → ℝ := fun s =>
    (S.g.form (S.sliceCollar.map s) (S.T (S.sliceCollar.map s)) (S.sliceCollar.normal s)) ^ 2
  have hfcol_cont : Continuous f_col :=
    (spacelikeMarking_continuous_form_T_normal S S.sliceCollar).pow 2
  obtain ⟨B_hor, hB_hor⟩ := hKcol_comp.exists_bound_of_continuousOn hfcol_cont.continuousOn
  -- Compact bound `B_int` on `S.sliceMarking.map ⁻¹' (K_S \ W)` via `S.sliceMarking`
  have hKS_diff_comp : IsCompact (K_S \ W) := hKS_comp.diff hW_open
  have hKS_diff_ran : K_S \ W ⊆ Set.range S.sliceMarking.map := by
    intro x ⟨⟨hx_sl, _⟩, hx_notW⟩
    rw [S.sliceMarking_range]
    refine ⟨hx_sl, ?_⟩
    rcases S.slice_subset hx_sl with hx_ext | hx_hor
    · exact hx_ext
    · exfalso
      have hx_fr : x ∈ S.slice ∩ frontier S.exterior := ⟨hx_sl, hx_hor.1⟩
      dsimp only [SmoothVacuumBlackHoleExterior.exterior] at *; rw [← S.horizonEmb_range] at hx_fr
      exact hx_notW (hhor_sub_W hx_fr)
  let K_int : Set S.SliceInt := S.sliceMarking.map ⁻¹' (K_S \ W)
  have hKint_comp : IsCompact K_int := by
    rw [S.sliceMarking.embedded.isEmbedding.isInducing.isCompact_iff]
    rwa [Set.image_preimage_eq_iff.mpr hKS_diff_ran]
  let f_int : S.SliceInt → ℝ := fun s =>
    (S.g.form (S.sliceMarking.map s) (S.T (S.sliceMarking.map s)) (S.sliceMarking.normal s)) ^ 2
  have hfint_cont : Continuous f_int :=
    (spacelikeMarking_continuous_form_T_normal S S.sliceMarking).pow 2
  obtain ⟨B_int, hB_int⟩ := hKint_comp.exists_bound_of_continuousOn hfint_cont.continuousOn
  -- Dimensions for `SpacelikeMarking.local_collar`
  have hdim_col : Module.finrank ℝ (ℝ × (ℝ × Vec3)) = Module.finrank ℝ Coord5 := by
    simp [Coord5, Vec3, Module.finrank_prod]
  have hdim_int : Module.finrank ℝ (ℝ × Coord4) = Module.finrank ℝ Coord5 := by
    simp [Coord4, Coord5, Module.finrank_prod]
  refine ⟨max B_hor B_int, fun p hp1 hp2 hpR => ?_⟩
  let q : Plane := Weyl.meridian c2.e.h p
  have h1m : 0 < 1 - p.2 ^ 2 := by nlinarith [hp2.1, hp2.2]
  have hq1_pos : 0 < q.1 := mul_pos hp1 (Real.sqrt_pos.mpr h1m)
  have hrad_q : rad 0 q ≤ R_W := by
    have h1 : q.1 ^ 2 = p.1 ^ 2 * (1 - p.2 ^ 2) := by
      simp [q, Weyl.meridian, mul_pow, Real.sq_sqrt h1m.le]
    have h2 : q.2 = c2.e.h / 2 + p.1 * p.2 := rfl
    have hsum : q.1 ^ 2 + (q.2 - 0) ^ 2 ≤ R_W ^ 2 := by
      have hexp : q.1 ^ 2 + (q.2 - 0) ^ 2 =
          p.1 ^ 2 + (c2.e.h / 2) ^ 2 + c2.e.h * p.1 * p.2 := by
        rw [h1, h2]; ring
      have hle1 : p.1 ^ 2 + (c2.e.h / 2) ^ 2 + c2.e.h * p.1 * p.2 ≤ (p.1 + c2.e.h / 2) ^ 2 := by
        have h3 : c2.e.h * p.1 * p.2 ≤ c2.e.h * p.1 := by
          nlinarith [mul_nonneg c2.length hp1.le, hp2.2]
        linarith
      have hR_le : p.1 + c2.e.h / 2 ≤ R_W := by dsimp [R_W]; linarith
      nlinarith [c2.length, hR]
    unfold rad
    exact (Real.sqrt_le_iff.mpr ⟨by dsimp [R_W]; linarith [c2.length], hsum⟩)
  -- Lift `q` to a point `x ∈ S.slice ∩ regularExterior S`
  obtain ⟨x0, hx0_ext, hx0_map⟩ := c2.orbitMap_surj_open q hq1_pos
  obtain ⟨s_st, hs_sl, _⟩ := S.slice_meets_orbits x0 hx0_ext
  let x : S.M := S.stationFlow s_st x0
  have hx_ext : x ∈ S.exterior := stationFlow_mem_exterior S s_st hx0_ext
  have hx_map : c2.orbitMap x = q := by
    rw [c2.orbitMap_station s_st x0 hx0_ext, hx0_map]
  have hx_reg : x ∈ regularExterior S :=
    ⟨hx_ext, (c2.orbitMap_pos_iff x hx_ext).mp (hx_map.symm ▸ hq1_pos)⟩
  have hx_KS : x ∈ K_S := by
    refine ⟨hs_sl, ?_⟩
    rintro ⟨y, hy_dom, hy_eq⟩
    have hgt := hRe_prop y hy_dom
    rw [hy_eq, hx_map] at hgt
    linarith
  by_cases hx_W : x ∈ W
  · -- Case 1: `x` lies in the compact horizon collar slice `S.sliceCollar`
    obtain ⟨s_col, hs_col_eq⟩ := hUH_sub ⟨hx_W.1, hs_sl⟩
    have hs_OH : s_col ∈ O_H := by
      rw [← hVH_pre]
      show S.sliceCollar.map s_col ∈ V_H
      rw [hs_col_eq]; exact hx_W.2
    have hs_Kcol : s_col ∈ K_col := ⟨⟨hs_OH.1.1.le, hs_OH.1.2.le⟩, trivial⟩
    have hmap_reg : S.sliceCollar.map s_col ∈ regularExterior S := hs_col_eq.symm ▸ hx_reg
    have hmap_orb : c2.orbitMap (S.sliceCollar.map s_col) = q := by rw [hs_col_eq, hx_map]
    rcases s_col with ⟨ρ_col, q_col⟩
    have hN1 : S.g.form (S.sliceCollar.map (ρ_col, q_col)) (S.sliceCollar.normal (ρ_col, q_col))
        (S.Φ₁ (S.sliceCollar.map (ρ_col, q_col))) = 0 := by
      let p0 := S.sliceCollar.map (ρ_col, q_col)
      have hf_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun θ => S.axialFlow θ 0 p0) 0 :=
        (S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).contMDiffAt
      have hf_ran : ∀ θ : ℝ, S.axialFlow θ 0 p0 ∈ Set.range S.sliceCollar.map := fun θ => by
        have hfr : S.axialFlow θ 0 (S.horizonEmb q_col) ∈ Set.range S.horizonEmb := by
          rw [S.horizonEmb_range]
          have h0 : S.horizonEmb q_col ∈ S.slice ∩ frontier S.exterior := by
            dsimp only [SmoothVacuumBlackHoleExterior.exterior]; rw [← S.horizonEmb_range]; exact ⟨q_col, rfl⟩
          exact ⟨S.slice_axial θ 0 _ h0.1, axialFlow_mem_frontier_exterior S θ 0 h0.2⟩
        obtain ⟨q', hq'⟩ := hfr
        exact ⟨(ρ_col, q'), (S.sliceCollar_axial θ 0 ρ_col q_col q' hq'.symm).symm⟩
      have horth := spacelikeMarking_orth_of_invariant_curve S S.sliceCollar hdim_col (ρ_col, q_col)
        hf_sm (S.axial_zero p0) hf_ran
      rw [S.Φ₁_gen p0]
      exact horth
    have hN2 : S.g.form (S.sliceCollar.map (ρ_col, q_col)) (S.sliceCollar.normal (ρ_col, q_col))
        (S.Φ₂ (S.sliceCollar.map (ρ_col, q_col))) = 0 := by
      let p0 := S.sliceCollar.map (ρ_col, q_col)
      have hf_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun θ => S.axialFlow 0 θ p0) 0 :=
        (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).contMDiffAt
      have hf_ran : ∀ θ : ℝ, S.axialFlow 0 θ p0 ∈ Set.range S.sliceCollar.map := fun θ => by
        have hfr : S.axialFlow 0 θ (S.horizonEmb q_col) ∈ Set.range S.horizonEmb := by
          rw [S.horizonEmb_range]
          have h0 : S.horizonEmb q_col ∈ S.slice ∩ frontier S.exterior := by
            dsimp only [SmoothVacuumBlackHoleExterior.exterior]; rw [← S.horizonEmb_range]; exact ⟨q_col, rfl⟩
          exact ⟨S.slice_axial 0 θ _ h0.1, axialFlow_mem_frontier_exterior S 0 θ h0.2⟩
        obtain ⟨q', hq'⟩ := hfr
        exact ⟨(ρ_col, q'), (S.sliceCollar_axial 0 θ ρ_col q_col q' hq'.symm).symm⟩
      have horth := spacelikeMarking_orth_of_invariant_curve S S.sliceCollar hdim_col (ρ_col, q_col)
        hf_sm (S.axial_zero p0) hf_ran
      rw [S.Φ₂_gen p0]
      exact horth
    have hlapse : c2.w.lapseSq q ≤ f_col (ρ_col, q_col) := by
      rw [← hmap_orb]
      exact lapseSq_le_sq_form_normal S c1 c2 hmap_reg
        (S.sliceCollar.unit (ρ_col, q_col)) hN1 hN2
    have hnorm := hB_hor (ρ_col, q_col) hs_Kcol
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hnorm
    exact le_trans hlapse (le_trans hnorm (le_max_left B_hor B_int))
  · -- Case 2: `x` lies in the compact interior slice region `K_S \ W ⊆ Set.range S.sliceMarking.map`
    obtain ⟨s_int, hs_int_eq⟩ := hKS_diff_ran ⟨hx_KS, hx_W⟩
    have hs_Kint : s_int ∈ K_int := by
      show S.sliceMarking.map s_int ∈ K_S \ W
      rw [hs_int_eq]; exact ⟨hx_KS, hx_W⟩
    have hmap_reg : S.sliceMarking.map s_int ∈ regularExterior S := hs_int_eq.symm ▸ hx_reg
    have hmap_orb : c2.orbitMap (S.sliceMarking.map s_int) = q := by rw [hs_int_eq, hx_map]
    have hmap_sl : S.sliceMarking.map s_int ∈ S.slice := hs_int_eq.symm ▸ hs_sl
    have hmap_ext : S.sliceMarking.map s_int ∈ S.exterior := hs_int_eq.symm ▸ hx_ext
    have hN1 : S.g.form (S.sliceMarking.map s_int) (S.sliceMarking.normal s_int)
        (S.Φ₁ (S.sliceMarking.map s_int)) = 0 := by
      let p0 := S.sliceMarking.map s_int
      have hf_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun θ => S.axialFlow θ 0 p0) 0 :=
        (S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).contMDiffAt
      have hf_ran : ∀ θ : ℝ, S.axialFlow θ 0 p0 ∈ Set.range S.sliceMarking.map := fun θ => by
        rw [S.sliceMarking_range]
        exact ⟨S.slice_axial θ 0 p0 hmap_sl, axialFlow_mem_exterior S θ 0 hmap_ext⟩
      have horth := spacelikeMarking_orth_of_invariant_curve S S.sliceMarking hdim_int s_int
        hf_sm (S.axial_zero p0) hf_ran
      rw [S.Φ₁_gen p0]
      exact horth
    have hN2 : S.g.form (S.sliceMarking.map s_int) (S.sliceMarking.normal s_int)
        (S.Φ₂ (S.sliceMarking.map s_int)) = 0 := by
      let p0 := S.sliceMarking.map s_int
      have hf_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) ∞ (fun θ => S.axialFlow 0 θ p0) 0 :=
        (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).contMDiffAt
      have hf_ran : ∀ θ : ℝ, S.axialFlow 0 θ p0 ∈ Set.range S.sliceMarking.map := fun θ => by
        rw [S.sliceMarking_range]
        exact ⟨S.slice_axial 0 θ p0 hmap_sl, axialFlow_mem_exterior S 0 θ hmap_ext⟩
      have horth := spacelikeMarking_orth_of_invariant_curve S S.sliceMarking hdim_int s_int
        hf_sm (S.axial_zero p0) hf_ran
      rw [S.Φ₂_gen p0]
      exact horth
    have hlapse : c2.w.lapseSq q ≤ f_int s_int := by
      rw [← hmap_orb]
      exact lapseSq_le_sq_form_normal S c1 c2 hmap_reg
        (S.sliceMarking.unit s_int) hN1 hN2
    have hnorm := hB_int s_int hs_Kint
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hnorm
    exact le_trans hlapse (le_trans hnorm (le_max_right B_hor B_int))
end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.InfinityAndCorners
