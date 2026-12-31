module

public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.GlobalBijection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior Bridge to `TruthMines.Results.WeylBlackLens.VacuumExterior`

This module assembles the target structure
`TruthMines.Results.WeylBlackLens.VacuumExterior w e` from the modular interfaces of the
vacuum black lens nonexistence proof:

- `B1WeylChartData w e`: global 5D block-metric pullback `(q, G)` via a smooth surjective
  Weyl map `F : U → H_+`, `w.Chart e.endpoints`, `RodFactorization` along all open rods
  (`x ∉ e.endpoints`), interior angular positivity, and local/far lapse bounds.
- `HorizonPackage w e`: cleanly splits the horizon dichotomy into:
  - `HorizonPackage.nondegenerate` (`0 < e.h`): automatically discharges `PolarBounds` with
    `K = 0` (`polarBounds_zero_of_local_bound`) and `TimeSlices.horizon`
    (`horizon_lapse_bound_of_nondegenerate`) from continuity and angular nondegeneracy at
    the horizon midpoint `(0, e.h / 2)` plus local current bounds.
  - `HorizonPackage.degenerate` (`e.h = 0`): interfaces directly with the B2 near-horizon
    degenerate-puncture pillar (`puncture`, `PolarBounds`, and `TimeSlices.horizon`).
- `AsymptoticCornerData w e`: interfaces directly with the asymptotics and corner-angle
  pillar (`w.Asymptotic`, `AxialEnd`, `orientation`, `first`, `next`).

We prove two assembly theorems:
1. `exterior_bridge`: assembles `VacuumExterior w e` from `(B1WeylChartData, HorizonPackage,
   AsymptoticCornerData)`.
2. `exterior_bridge_isothermal`: end-to-end specialization on the isothermal upper half-plane
   `H_+` (`q = lam • 1`), combining `isothermal_weyl_global_diffeo` (§11.2),
   `weyl_vacuum_of_pullback` (§11.5), `simpleKernel_of_rodFactorization` (§6.2),
   `polarBounds_zero_of_local_bound` (§6.3), and `timeSlices_of_estimates` (§11.4).
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.WeylMap

noncomputable section

open Filter Matrix Set Topology
open scoped ContDiff Matrix Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens

/-- Modular B1 Weyl-map and interior-regularity data for a Weyl field triple `w` and rod
pattern `e`. Discharges `VacuumExterior.vacuum`, `VacuumExterior.openRod`,
`VacuumExterior.length`, `VacuumExterior.time`, and the interior/bounded/far fields of
`VacuumExterior.slices`. -/
structure B1WeylChartData (w : Weyl) (e : Pattern) : Prop where
  chart : w.Chart e.endpoints
  length : 0 ≤ e.h
  time : e.generator 0 = 1
  pullback : ∃ (U : Set Plane) (q : Plane → BaseMat) (G : Plane → Mat)
      (F : Plane → Plane) (A : Plane → ℝ),
      IsOpen U ∧
      ContDiffOn ℝ ∞ F U ∧
      MapsTo F U {p : Plane | 0 < p.1} ∧
      {p : Plane | 0 < p.1} ⊆ F '' U ∧
      (∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U) ∧
      (∀ z ∈ U, IsPosDef2 (q z)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U) ∧
      (∀ z ∈ U, (G z).det < 0) ∧
      ContDiffOn ℝ ∞ A {p : Plane | 0 < p.1} ∧
      (∀ p : Plane, 0 < p.1 → 0 < A p) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun p => w.g p i j) {p : Plane | 0 < p.1}) ∧
      (∀ z ∈ U,
        (weylJacobian (fun u => (F u).1) (fun u => (F u).2) z)ᵀ *
          (A (F z) • (1 : BaseMat)) *
          weylJacobian (fun u => (F u).1) (fun u => (F u).2) z = q z) ∧
      (∀ z ∈ U, w.g (F z) = G z) ∧
      (∀ z ∈ U, ∀ i j : Slot,
        Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (blockMetric q G)))
          z i j = 0)
  openRods : ∀ x : ℝ, x ∉ e.endpoints → RodFactorization w.g (e.n x) x
  angularPos : ∀ p : Plane, 0 < p.1 → 0 < w.g p 1 1 ∧ 0 < angularDet (w.g p)
  lapseBounded : ∀ R : ℝ, 0 < R → ∃ B : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
    p.1 ≤ R → w.lapseSq (Weyl.meridian e.h p) ≤ B
  lapseFar : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
    R ≤ p.1 → w.lapseSq (Weyl.meridian e.h p) ≤ 1 + ε

/-- Horizon dichotomy package interfacing the nondegenerate open-horizon pillar (§6.3) and
the degenerate puncture pillar (B2). -/
inductive HorizonPackage (w : Weyl) (e : Pattern) : Prop
  | nondegenerate
      (hpos : 0 < e.h)
      (segment : ∀ d : End, ContinuousAt (fun z => w.g (0, z)) (d.height e.h e.h))
      (midCont : ContinuousAt w.g (0, e.h / 2))
      (midAngPos : 0 < angularDet (w.g (0, e.h / 2)))
      (currentBound : ∀ C : ℝ, ∃ M : ℝ, ∀ p : Plane, 0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C →
        ‖w.U p‖ ≤ M ∧ ‖w.V p‖ ≤ M)
  | degenerate
      (hzero : e.h = 0)
      (puncture : ∀ d : End, ∃ G, Tendsto (fun z => w.g (0, z)) (d.germ 0) (𝓝 G))
      (polar : ∃ K, w.PolarBounds e.generator K)
      (horizonLapse : ∃ R : ℝ, 0 < R ∧ ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
        p.1 < R → w.lapseSq (Weyl.meridian 0 p) ≤ 1 / 2)

/-- Modular asymptotics, axial ends, and corner-angle data interfacing Track 3 into
`VacuumExterior`. -/
structure AsymptoticCornerData (w : Weyl) (e : Pattern) : Prop where
  flat : w.Asymptotic
  ends : ∀ d : End, AxialEnd w e d
  orientation : e.h < e.right.tip → e.h < e.left.tip ∧
    lapse w e.right.tip ≤ lapse w (e.h - e.left.tip)
  first : e.h < e.left.tip → period w e .right (e.h - e.left.tip) (e.angles .left).first 1
  next : ∀ t ∈ e.left.sites, e.h < t → adjacent e.left.sites t e.left.tip →
    period w e .left (e.h - t) (e.angles .left).first (e.angles .left).next

/-- **Main Exterior Bridge Theorem**: assembles the exact merged target
`TruthMines.Results.WeylBlackLens.VacuumExterior w e` from the B1 Weyl-chart package,
the nondegenerate/degenerate horizon package, and the asymptotics/corner package. -/
theorem exterior_bridge {w : Weyl} {e : Pattern}
    (hB1 : B1WeylChartData w e)
    (hHor : HorizonPackage w e)
    (hAsy : AsymptoticCornerData w e) :
    VacuumExterior w e := by
  have hvac : w.Vacuum e.endpoints := by
    obtain ⟨U, q, G, F, A, hU, hF_smooth, hF_maps, hF_surj, hq_smooth, hq_pos,
      hG_smooth, hG_det, hA_smooth, hA_pos, hwg_smooth, hpb_base, hpb_gram, hric⟩ := hB1.pullback
    exact weyl_vacuum_of_pullback hB1.chart hU hF_smooth hF_maps hF_surj hq_smooth hq_pos
      hG_smooth hG_det hA_smooth hA_pos hwg_smooth hpb_base hpb_gram hric
  have hopen : ∀ x : ℝ, x ∉ e.endpoints → SimpleKernel w (e.n x) x :=
    fun x hx => simpleKernel_of_rodFactorization (hB1.openRods x hx)
  have hsym : ∀ p : Plane, 0 < p.1 → (w.g p)ᵀ = w.g p :=
    fun p hp => hB1.chart.symmetry p hp.le
  have harea : ∀ p : Plane, 0 < p.1 → (w.g p).det = -p.1 ^ 2 / 4 :=
    hB1.chart.area
  cases hHor with
  | nondegenerate hpos hseg hmidCont hmidAng hcurr =>
    have hhorLapse : ∃ R : ℝ, 0 < R ∧ ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
        p.1 < R → w.lapseSq (Weyl.meridian e.h p) ≤ 1 / 2 :=
      horizon_lapse_bound_of_nondegenerate hsym harea (fun p hp => (hB1.angularPos p hp).2)
        hmidCont hmidAng
    refine
      { vacuum := hvac
        flat := hAsy.flat
        length := hB1.length
        time := hB1.time
        segment := fun _ => hseg
        puncture := fun h0 => absurd h0 hpos.ne'
        polar := ⟨0, polarBounds_zero_of_local_bound hcurr, fun _ => rfl⟩
        openRod := hopen
        slices := timeSlices_of_estimates hsym harea hB1.angularPos
          hB1.lapseBounded hhorLapse hB1.lapseFar
        ends := hAsy.ends
        orientation := hAsy.orientation
        first := hAsy.first
        next := hAsy.next }
  | degenerate hzero hpunc hpol hhorLapse =>
    have hhorLapse' : ∃ R : ℝ, 0 < R ∧ ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
        p.1 < R → w.lapseSq (Weyl.meridian e.h p) ≤ 1 / 2 := by
      simpa [hzero] using hhorLapse
    obtain ⟨K, hK⟩ := hpol
    refine
      { vacuum := hvac
        flat := hAsy.flat
        length := hB1.length
        time := hB1.time
        segment := fun hpos => absurd hzero hpos.ne'
        puncture := fun _ => hpunc
        polar := ⟨K, hK, fun hpos => absurd hzero hpos.ne'⟩
        openRod := hopen
        slices := timeSlices_of_estimates hsym harea hB1.angularPos
          hB1.lapseBounded hhorLapse' hB1.lapseFar
        ends := hAsy.ends
        orientation := hAsy.orientation
        first := hAsy.first
        next := hAsy.next }

/-- **End-to-End Isothermal Exterior Bridge**:
starting from global isothermal coordinates `q = lam • 1` on `H_+ = {(v, u) | 0 < v}`, a
smooth Lorentzian Killing Gram matrix `G`, a harmonic doubled area `y` and Hodge conjugate `x`
with boundary condition `y(0, u) = 0` and linear growth, and 5D vacuum `Ric(blockMetric q G) = 0`,
constructs the global Weyl diffeomorphism automatically via `isothermal_weyl_global_diffeo`
and produces `TruthMines.Results.WeylBlackLens.VacuumExterior w e`. -/
theorem exterior_bridge_isothermal {w : Weyl} {e : Pattern}
    {lam y x : Plane → ℝ} {G : Plane → Mat} {C : ℝ}
    (hchart : w.Chart e.endpoints)
    (hlen : 0 ≤ e.h)
    (htime : e.generator 0 = 1)
    (hlam_smooth : ContDiffOn ℝ ∞ lam {p : Plane | 0 < p.1})
    (hlam_pos : ∀ p : Plane, 0 < p.1 → 0 < lam p)
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun p => G p i j) {p : Plane | 0 < p.1})
    (hG_det : ∀ p : Plane, 0 < p.1 → (G p).det < 0)
    (hy_smooth : ContDiffOn ℝ ∞ y {p : Plane | 0 < p.1})
    (hx_smooth : ContDiffOn ℝ ∞ x {p : Plane | 0 < p.1})
    (hconj : ∀ p : Plane, 0 < p.1 →
      ∀ a : Fin 2, partialP a x p = hodgeStar (fun z => lam z • (1 : BaseMat)) y p a)
    (hy_cont : ContinuousOn y {p : Plane | 0 ≤ p.1})
    (hx_cont : ContinuousOn x {p : Plane | 0 ≤ p.1})
    (hy_bdy : ∀ u : ℝ, y (0, u) = 0)
    (hy_pos : ∀ p : Plane, 0 < p.1 → 0 < y p)
    (hgrow : ∀ p : Plane, 0 ≤ p.1 →
      Real.sqrt (x p ^ 2 + y p ^ 2) ≤ C * (1 + Real.sqrt (p.2 ^ 2 + p.1 ^ 2)))
    (hwg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun p => w.g p i j) {p : Plane | 0 < p.1})
    (hpb_gram : ∀ p : Plane, 0 < p.1 → w.g (y p, x p) = G p)
    (hric_start : ∀ p : Plane, 0 < p.1 → ∀ i j : Slot,
      Coordinate.ricci
        (Coordinate.riemann rate
          (Coordinate.christoffel rate (blockMetric (fun z => lam z • (1 : BaseMat)) G)))
        p i j = 0)
    (hopenRods : ∀ x₀ : ℝ, x₀ ∉ e.endpoints → RodFactorization w.g (e.n x₀) x₀)
    (hang : ∀ p : Plane, 0 < p.1 → 0 < w.g p 1 1 ∧ 0 < angularDet (w.g p))
    (hbound : ∀ R : ℝ, 0 < R → ∃ B : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      p.1 ≤ R → w.lapseSq (Weyl.meridian e.h p) ≤ B)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      R ≤ p.1 → w.lapseSq (Weyl.meridian e.h p) ≤ 1 + ε)
    (hHor : HorizonPackage w e)
    (hAsy : AsymptoticCornerData w e) :
    VacuumExterior w e := by
  let H : Set Plane := {p : Plane | 0 < p.1}
  have hH_open : IsOpen H := isOpen_lt continuous_const continuous_fst
  let q : Plane → BaseMat := fun z => lam z • (1 : BaseMat)
  have hy_diff : ∀ p : Plane, 0 < p.1 → DifferentiableAt ℝ y p :=
    fun p hp => (hy_smooth.contDiffAt (hH_open.mem_nhds hp)).differentiableAt (by simp)
  have hx_diff : ∀ p : Plane, 0 < p.1 → DifferentiableAt ℝ x p :=
    fun p hp => (hx_smooth.contDiffAt (hH_open.mem_nhds hp)).differentiableAt (by simp)
  obtain ⟨a, b, ha, haff, hgrad_pos, hconf⟩ :=
    isothermal_weyl_global_diffeo (q := q) (lam := lam)
      hlam_pos (fun _ _ => rfl) hy_diff hx_diff hconj hy_cont hx_cont hy_bdy hy_pos hgrow
  let F : Plane → Plane := fun p => (y p, x p)
  let Finv : Plane → Plane := fun p => (p.1 / a, (p.2 - b) / a)
  let A : Plane → ℝ := fun p => lam (Finv p) / a ^ 2
  have hF_aff : ∀ p : Plane, 0 ≤ p.1 → F p = (a * p.1, a * p.2 + b) := fun p hp => by
    ext
    · exact (haff p hp).1
    · exact (haff p hp).2
  have hFinv_maps : MapsTo Finv H H := fun p hp => div_pos hp ha
  have hFinv_right : ∀ p : Plane, 0 < p.1 → F (Finv p) = p := by
    intro p hp
    have h1 : 0 ≤ (Finv p).1 := (div_pos hp ha).le
    rw [hF_aff (Finv p) h1]
    ext
    · simp only [Finv]; field_simp [ha.ne']
    · simp only [Finv]; field_simp [ha.ne']; ring
  have hFinv_left : ∀ z : Plane, 0 < z.1 → Finv (F z) = z := by
    intro z hz
    rw [hF_aff z hz.le]
    ext
    · simp only [Finv]; field_simp [ha.ne']
    · simp only [Finv]; field_simp [ha.ne']; ring
  have hFinv_smooth : ContDiffOn ℝ ∞ Finv H := by
    exact (contDiffOn_fst.div_const a).prodMk ((contDiffOn_snd.sub contDiffOn_const).div_const a)
  have hA_smooth : ContDiffOn ℝ ∞ A H :=
    (hlam_smooth.comp hFinv_smooth hFinv_maps).div_const (a ^ 2)
  have hA_pos : ∀ p : Plane, 0 < p.1 → 0 < A p :=
    fun p hp => div_pos (hlam_pos _ (hFinv_maps hp)) (sq_pos_of_pos ha)
  have hA_eq_grad : ∀ z : Plane, 0 < z.1 → A (F z) = (gradNormSq q y z)⁻¹ := by
    intro z hz
    have hy_ev : y =ᶠ[𝓝 z] fun r => a * r.1 := by
      filter_upwards [hH_open.mem_nhds hz] with r hr
      exact (haff r hr.le).1
    have hy0 : partialP 0 y z = a := by
      rw [partialP_congr hy_ev]
      have hfd : HasFDerivAt (fun r : Plane => a * r.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
        (hasFDerivAt_fst (𝕜 := ℝ)).const_mul a
      unfold partialP; rw [hfd.fderiv]; simp [dir]
    have hy1 : partialP 1 y z = 0 := by
      rw [partialP_congr hy_ev]
      have hfd : HasFDerivAt (fun r : Plane => a * r.1) (a • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
        (hasFDerivAt_fst (𝕜 := ℝ)).const_mul a
      unfold partialP; rw [hfd.fderiv]; simp [dir]
    have hq_inv : (q z)⁻¹ = (lam z)⁻¹ • (1 : BaseMat) := by
      refine Matrix.inv_eq_right_inv ?_
      simp only [q, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ (hlam_pos z hz).ne', one_smul]
    have hgrad_val : gradNormSq q y z = (lam z)⁻¹ * a ^ 2 := by
      unfold gradNormSq
      rw [hq_inv, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ↓reduceIte, zero_ne_one, mul_one, mul_zero, zero_mul, add_zero, hy0, hy1]
      ring
    simp only [A, hFinv_left z hz, hgrad_val]
    have hlp := (hlam_pos z hz).ne'
    field_simp [hlp, ha.ne']
  have hB1 : B1WeylChartData w e :=
    { chart := hchart
      length := hlen
      time := htime
      pullback := ⟨H, q, G, F, A, hH_open, hy_smooth.prodMk hx_smooth,
        fun z hz => hy_pos z hz,
        fun p hp => ⟨Finv p, hFinv_maps hp, hFinv_right p hp⟩,
        fun i j => by
          by_cases hij : i = j
          · subst hij; simpa [q] using hlam_smooth
          · have hzero : (fun z => q z i j) = fun _ => 0 := by
              funext z; simp [q, hij]
            rw [hzero]; exact contDiffOn_const,
        fun z hz => by
          refine ⟨by simp [q], by simpa [q] using hlam_pos z hz, ?_⟩
          simp only [q, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
          exact sq_pos_of_pos (hlam_pos z hz),
        hG_smooth, hG_det, hA_smooth, hA_pos, hwg_smooth,
        fun z hz => by
          rw [hA_eq_grad z hz]
          exact hconf z hz,
        fun z hz => hpb_gram z hz,
        fun z hz => hric_start z hz⟩
      openRods := hopenRods
      angularPos := hang
      lapseBounded := hbound
      lapseFar := hfar }
  exact exterior_bridge hB1 hHor hAsy

end

end TruthMines.Results.VacuumBlackLensNonexistence.WeylMap
