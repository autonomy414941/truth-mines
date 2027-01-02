/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingGaugeContinuation
public import TruthMines.Results.BlackRingRigidity.RingBandGluing
public import TruthMines.Results.MyersPerryRigidity.RegularShell
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stationary regular-shell continuation across every toroidal level
`R ∈ (1, ν⁻¹)` for perturbations satisfying `strictScalarLevel` on `RingOptics.level ν`. -/

@[expose] public noncomputable section
open Set Matrix Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.MyersPerryRigidity
  (coords translate stationaryOn StationaryKilling TimeInvariant Gauge along)
open TruthMines.Results.MyersPerryRigidity.Multiplier
open TruthMines.Results.MyersPerryRigidity.Radial (zeroTime zero_tr time_zero undo smooth_zero)
open TruthMines.Results.MyersPerryRigidity.Flow (shiftPhase resetPhase)
open TruthMines.Results.MyersPerryRigidity.Congruence
  (force spray invariant_spray inverse_near)
open TruthMines.Results.MyersPerryRigidity.Crossing
  (Coeff Data solves system base_solution affineRhs augmented aug_homogeneous
   homogeneous down up value down_up up_down data_down data_up data_value
   rhs affine_rhs coeff_rhs replace_value conservation solves_down transverse
   Array2 theta affine_theta coeff_theta flip smooth_ij data_flip solves_flip
   theta_zero covariant_theta zero_coeff zero_affine)

namespace TruthMines.Results.BlackRingRigidity.RingRegularShell
open RingModel RingComparison Toroidal

section ToroidalSection
variable {ν R a b δ : ℝ} {V : Set Vec5} {x : Vec5}

def tLevel (ν R : ℝ) : Set Vec5 := {x | x 0 = 0 ∧ RingOptics.level ν x = R}
def tWindow (ν R δ : ℝ) : Set Vec5 := {x | x 0 = 0 ∧ |RingOptics.level ν x - R| ≤ δ}
def tZone (ν R a : ℝ) : Set Vec5 := ToroidalSweep.band ν (R - a) (R + a)
def tInner (ν R a : ℝ) : Set Vec5 := ToroidalSweep.band ν (R - a) R

theorem level_eq (ν : ℝ) : ToroidalSweep.level ν = RingOptics.level ν := rfl

theorem zero_tLevel (ν : ℝ) (x : Vec5) :
    RingOptics.level ν (zeroTime x) = RingOptics.level ν x :=
  RingOptics.level_translate ν (-(x 0)) x

theorem open_tZone (hν : 0 < ν) (R a : ℝ) : IsOpen (tZone ν R a) :=
  ToroidalSweep.band_open hν (R - a) (R + a)

theorem mem_tZone : x ∈ tZone ν R a ↔ |RingOptics.level ν x - R| < a := by
  rw [abs_lt]
  change R - a < RingOptics.level ν x ∧ RingOptics.level ν x < R + a ↔ _
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem center_tZone (ha : 0 < a) (hx : RingOptics.level ν x = R) : x ∈ tZone ν R a := by
  rw [mem_tZone, hx, sub_self, abs_zero]
  exact ha

theorem sub_tZone (hab : a ≤ b) : tZone ν R a ⊆ tZone ν R b :=
  fun _ hx => mem_tZone.mpr ((mem_tZone.mp hx).trans_le hab)

theorem tInner_subset (ha : 0 < a) : tInner ν R a ⊆ tZone ν R a :=
  fun _ hx => ⟨hx.1, hx.2.trans (lt_add_of_pos_right _ ha)⟩

theorem tInner_smaller (hab : a ≤ b) : tInner ν R a ⊆ tInner ν R b :=
  fun _ hx => ⟨(sub_le_sub_left hab _).trans_lt hx.1, hx.2⟩

theorem tZone_domain (hν : 0 < ν) (h1 : 0 < R - a) (h2 : R + a < ν⁻¹) :
    tZone ν R a ⊆ RingOptics.domain ν := by
  intro y hy
  exact (levelDomain_iff hν (coords y)).mpr ((validLevel_iff hν).mpr
    ⟨h1.trans hy.1, hy.2.trans h2⟩)

theorem compact_tShell (hν : 0 < ν) {l u : ℝ} (hu0 : 0 ≤ u) (hu : u < ν⁻¹) :
    IsCompact {y : Vec5 | y 0 = 0 ∧ l ≤ RingOptics.level ν y ∧ RingOptics.level ν y ≤ u} := by
  have hνu : ν * u < 1 := by
    rw [← one_div] at hu
    exact (lt_div_iff₀' hν).mp hu
  have hc := (timeZero_shell_compact hν (a := l) hu0 hνu).image coords.symm.continuous
  convert hc using 1
  ext y
  constructor
  · intro hy
    exact ⟨coords y, hy, coords.symm_apply_apply y⟩
  · rintro ⟨z, hz, rfl⟩
    change coords.symm z 0 = 0 ∧
      l ≤ rho ν (coords (coords.symm z)) ∧ rho ν (coords (coords.symm z)) ≤ u
    rw [coords.apply_symm_apply]
    exact hz

theorem compact_tWindow (hν : 0 < ν) (hu0 : 0 ≤ R + δ) (hu : R + δ < ν⁻¹) :
    IsCompact (tWindow ν R δ) := by
  have hc : IsClosed (tWindow ν R δ) :=
    (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le ((ToroidalSweep.level_continuous hν).sub continuous_const).abs continuous_const)
  refine (compact_tShell hν (l := R - δ) hu0 hu).of_isClosed_subset hc fun y hy => ?_
  have habs := abs_le.mp hy.2
  exact ⟨hy.1, by linarith [habs.1], by linarith [habs.2]⟩

theorem compact_tLevel (hν : 0 < ν) (hR0 : 0 < R) (hR : R < ν⁻¹) :
    IsCompact (tLevel ν R) := by
  have hc : IsClosed (tLevel ν R) :=
    (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (ToroidalSweep.level_continuous hν) continuous_const)
  refine (compact_tWindow (R := R) (δ := 0) hν (by linarith) (by linarith)).of_isClosed_subset hc ?_
  intro y hy
  exact ⟨hy.1, by simp [hy.2]⟩

theorem nonempty_tLevel (hν : 0 < ν) (hR0 : 0 < R) (hR : R < ν⁻¹) :
    (tLevel ν R).Nonempty := by
  have hνR : ν * R < 1 := by
    rw [← one_div] at hR
    exact (lt_div_iff₀' hν).mp hR
  have hr : 0 < Toroidal.radius (ν * R) := Toroidal.radius_pos (mul_pos hν hR0) hνR
  let p3 : V3 := WithLp.toLp 2 ![Toroidal.radius (ν * R), 0, 0]
  let p2 : V2 := WithLp.toLp 2 ![1, 0]
  have hp3 : p3 ∈ Metric.sphere (0 : V3) (Toroidal.radius (ν * R)) := by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) hr.le, norm_sq3]
    change (Toroidal.radius (ν * R)) ^ 2 + 0 ^ 2 + 0 ^ 2 = (Toroidal.radius (ν * R)) ^ 2
    ring
  have hp2 : p2 ∈ Metric.sphere (0 : V2) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq2]
    change (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2
    ring
  have himg := Toroidal.section_image hν hR0 hνR
  have hmem : Toroidal.embed (ν * R) (p3, p2) ∈ {z : E | z 0 = 0 ∧ rho ν z = R} := by
    rw [← himg]
    exact ⟨(p3, p2), ⟨hp3, hp2⟩, rfl⟩
  refine ⟨coords.symm (Toroidal.embed (ν * R) (p3, p2)), hmem.1, ?_⟩
  change rho ν (coords (coords.symm _)) = R
  rw [coords.apply_symm_apply]
  exact hmem.2

theorem center_tWindow (hδ : 0 ≤ δ) : tLevel ν R ⊆ tWindow ν R δ :=
  fun _ hx => ⟨hx.1, by simpa [hx.2] using hδ⟩

theorem tThicken (hν : 0 < ν) (_hR0 : 0 < R) (hR : R < ν⁻¹)
    (ho : IsOpen V) (hi : tLevel ν R ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ R + δ < ν⁻¹ ∧
      ∀ y : Vec5, y 0 = 0 → |RingOptics.level ν y - R| ≤ δ → y ∈ V := by
  let δ₀ := (ν⁻¹ - R) / 2
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hR)
  have hu : R + δ₀ < ν⁻¹ := by dsimp [δ₀]; linarith
  let K := tWindow ν R δ₀ ∩ Vᶜ
  have hk : IsCompact K := (compact_tWindow hν (by linarith) hu).inter_right ho.isClosed_compl
  by_cases hn : K.Nonempty
  · obtain ⟨y, hy, hmin⟩ := hk.exists_isMinOn hn
      (((ToroidalSweep.level_continuous hν).sub continuous_const).abs.continuousOn)
    have he : 0 < |RingOptics.level ν y - R| :=
      abs_pos.mpr (sub_ne_zero.mpr fun hh => hy.2 (hi ⟨hy.1.1, hh⟩))
    let δ := min δ₀ (|RingOptics.level ν y - R| / 2)
    have hδ : 0 < δ := lt_min hδ₀ (half_pos he)
    have hδu : R + δ < ν⁻¹ := by
      have : δ ≤ δ₀ := min_le_left _ _
      linarith
    refine ⟨δ, hδ, hδu, fun z htz hdz => ?_⟩
    by_contra hz
    have hzm : z ∈ K := ⟨⟨htz, hdz.trans (min_le_left _ _)⟩, hz⟩
    have hle : |RingOptics.level ν y - R| ≤ |RingOptics.level ν z - R| := hmin hzm
    exact (half_lt_self he).not_ge (hle.trans (hdz.trans (min_le_right _ _)))
  · refine ⟨δ₀, hδ₀, hu, fun z htz hdz => Classical.byContradiction fun hz =>
      hn ⟨z, ⟨htz, hdz⟩, hz⟩⟩

theorem tContains (hν : 0 < ν) (hR0 : 0 < R) (hR : R < ν⁻¹)
    (ho : IsOpen V) (hk : tLevel ν R ⊆ V) :
    ∃ a : ℝ, 0 < a ∧ R + a < ν⁻¹ ∧ ∀ y ∈ tZone ν R a, zeroTime y ∈ V := by
  obtain ⟨a, ha, hu, h⟩ := tThicken hν hR0 hR ho hk
  refine ⟨a, ha, hu, fun y hy => h _ (time_zero y) ?_⟩
  rw [zero_tLevel]
  exact (mem_tZone.mp hy).le

theorem tExpand (hν : 0 < ν) (hR0 : 0 < R) (hR : R < ν⁻¹)
    (ho : IsOpen V) (hk : tLevel ν R ⊆ V) (ht : ∀ s, MapsTo (translate s) V V) :
    ∃ a : ℝ, 0 < a ∧ R + a < ν⁻¹ ∧ tZone ν R a ⊆ V := by
  obtain ⟨a, ha, hu, h⟩ := tContains hν hR0 hR ho hk
  refine ⟨a, ha, hu, fun y hy => ?_⟩
  rw [← undo y]
  exact ht (y 0) (h y hy)

end ToroidalSection

section ToroidalCongruence
variable {ν R a : ℝ} {m : Sym2Field5} {g : MetricField} {U : Set E} {x : Vec5}

def tLine (ν : ℝ) (x : Vec5) (s : ℝ) : Vec5 :=
  RingOptics.project ν (RingOptics.level ν x + s) x

theorem project_translate (ν b t : ℝ) (x : Vec5) :
    RingOptics.project ν b (translate t x) = translate t (RingOptics.project ν b x) := by
  unfold RingOptics.project
  rw [RingOptics.coords_translate, bandTransport_shift, coords_symm_shift]

theorem project_cdOn (hν : 0 < ν) (hb : validLevel ν R) :
    ContDiffOn ℝ ∞ (RingOptics.project ν R) (RingOptics.domain ν) :=
  fun _ hx => (RingOptics.project_cd hν hb hx).contDiffWithinAt

theorem tLine_zero (hν : 0 < ν) (hx : x ∈ RingOptics.domain ν) :
    tLine ν x 0 = x := by
  simp [tLine, RingOptics.project_identity hν hx]

theorem tLine_level (hν : 0 < ν) (hx : x ∈ RingOptics.domain ν) {s : ℝ}
    (hs : validLevel ν (RingOptics.level ν x + s)) :
    RingOptics.level ν (tLine ν x s) = RingOptics.level ν x + s :=
  RingOptics.project_level hν hs hx

theorem tLine_project (hν : 0 < ν) (hx : x ∈ RingOptics.domain ν) {s : ℝ}
    (hs : validLevel ν (RingOptics.level ν x + s)) :
    RingOptics.project ν R (tLine ν x s) = RingOptics.project ν R x := by
  unfold tLine RingOptics.project
  rw [coords.apply_symm_apply, bandTransport_compose hν hs _ ((levelDomain_iff hν _).mp hx)]

theorem tLine_hasDerivAt (hν : 0 < ν) (hx : x ∈ RingOptics.domain ν) :
    HasDerivAt (tLine ν x) (RingOptics.ray ν x) 0 := by
  have hv := (levelDomain_iff hν (coords x)).mp hx
  have hd := transport_hasDerivAt hν hv hx
  rw [bandTransport_identity hν (coords x) hv] at hd
  have hd' : HasDerivAt (fun t => bandTransport ν t (coords x))
      (RingComparison.radial ν (coords x)) (RingOptics.level ν x + 0) := by
    simpa [RingOptics.level] using hd
  have hs : HasDerivAt (fun s : ℝ => RingOptics.level ν x + s) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add (RingOptics.level ν x)
  have h1 := hd'.scomp (0 : ℝ) hs
  rw [one_smul] at h1
  exact coords.symm.hasFDerivAt.comp_hasDerivAt 0 h1

theorem project_rate_at (hν : 0 < ν) (hR0 : 0 < R) (hR : R < ν⁻¹)
    (hx : RingOptics.level ν x = R) :
    HasFDerivAt (RingOptics.project ν R)
      (ContinuousLinearMap.id ℝ Vec5 -
        (fderiv ℝ (RingOptics.level ν) x).smulRight (RingOptics.ray ν x)) x := by
  have hv : validLevel ν R := (validLevel_iff hν).mpr ⟨hR0, hR⟩
  have hdom : x ∈ RingOptics.domain ν := by
    apply (levelDomain_iff hν (coords x)).mpr
    change validLevel ν (RingOptics.level ν x)
    rwa [hx]
  have hd := ((RingOptics.project_cd hν hv hdom).differentiableAt (by simp)).hasFDerivAt
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  let c := fderiv ℝ (RingOptics.level ν) x u
  let w := u - c • RingOptics.ray ν x
  have hsplit : u = c • RingOptics.ray ν x + w := by simp [w]
  have hw_tan : fderiv ℝ (RingOptics.level ν) x w = 0 := by
    simp [w, c, RingOptics.ray_level hν hdom]
  have hw_proj : fderiv ℝ (RingOptics.project ν R) x w = w := by
    simpa [hx] using RingOptics.project_tangent hν hdom hw_tan
  have hray_proj : fderiv ℝ (RingOptics.project ν R) x (RingOptics.ray ν x) = 0 := by
    have hlin := tLine_hasDerivAt hν hdom
    have h0 : tLine ν x 0 = x := tLine_zero hν hdom
    have hd0 : HasFDerivAt (RingOptics.project ν R)
        (fderiv ℝ (RingOptics.project ν R) x) (tLine ν x 0) := by
      rw [h0]
      exact hd
    have hcomp := hd0.comp_hasDerivAt 0 hlin
    have hev : (RingOptics.project ν R ∘ tLine ν x) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => RingOptics.project ν R x := by
      have hopen : IsOpen {s : ℝ | 0 < R + s ∧ R + s < ν⁻¹} :=
        (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
          (isOpen_lt (continuous_const.add continuous_id) continuous_const)
      have hmem : (0 : ℝ) ∈ {s : ℝ | 0 < R + s ∧ R + s < ν⁻¹} := by simp [hR0, hR]
      filter_upwards [hopen.mem_nhds hmem] with s hs
      have hsv : validLevel ν (RingOptics.level ν x + s) := by
        rw [hx]
        exact (validLevel_iff hν).mpr hs
      exact tLine_project hν hdom hsv
    exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (RingOptics.project ν R x)).congr_of_eventuallyEq
      hev)
  calc
    fderiv ℝ (RingOptics.project ν R) x u
      = c • fderiv ℝ (RingOptics.project ν R) x (RingOptics.ray ν x) +
          fderiv ℝ (RingOptics.project ν R) x w := by
        conv_lhs => rw [hsplit]
        rw [map_add, map_smul]
    _ = w := by rw [hray_proj, hw_proj, smul_zero, zero_add]
    _ = (ContinuousLinearMap.id ℝ Vec5 -
          (fderiv ℝ (RingOptics.level ν) x).smulRight (RingOptics.ray ν x)) u := by
        simp [w, c]

structure tLaunch (ν : ℝ) (m : Sym2Field5) (R : ℝ) where
  width : ℝ
  pos : 0 < width
  lower : 0 < R - width
  upper : R + width < ν⁻¹
  path : ℝ × Vec5 → Vec5 × Vec5
  smooth : ContDiffOn ℝ ∞ path (Ioo (-width) width ×ˢ tZone ν R width)
  starts : ∀ x ∈ tZone ν R width, path (0, x) = (x, RingOptics.ray ν x)
  ode : ∀ x ∈ tZone ν R width, ∀ s ∈ Ioo (-width) width,
    HasDerivAt (fun t => path (t, x)) (spray m (path (s, x))) s
  time : ∀ s, ∀ x ∈ tZone ν R width, ∀ t, path (s, translate t x) = shiftPhase t (path (s, x))

namespace tLaunch
variable (P : tLaunch ν m R)

def position (x : Vec5) : Vec5 :=
  (P.path (RingOptics.level ν x - R, RingOptics.project ν R x)).1

def velocity (x : Vec5) : Vec5 :=
  (P.path (RingOptics.level ν x - R, RingOptics.project ν R x)).2

def liftField (G : Vec5 → Vec5) (x : Vec5) : Vec5 :=
  P.velocity (G (zeroTime x))

include P in
theorem hR_pos : 0 < R := by linarith [P.pos, P.lower]

include P in
theorem hR_lt : R < ν⁻¹ := by linarith [P.pos, P.upper]

theorem regular (hν : 0 < ν) :
    ContDiffOn ℝ ∞ (fun x => P.path (RingOptics.level ν x - R, RingOptics.project ν R x))
      (tZone ν R P.width) := by
  have hdom := tZone_domain hν P.lower P.upper
  have hvR : validLevel ν R := (validLevel_iff hν).mpr ⟨P.hR_pos, P.hR_lt⟩
  refine P.smooth.comp
    ((((RingOptics.level_cd hν).mono hdom).sub contDiffOn_const).prodMk
      ((project_cdOn hν hvR).mono hdom)) ?_
  intro y hy
  exact ⟨abs_lt.mp (mem_tZone.mp hy),
    center_tZone P.pos (RingOptics.project_level hν hvR (hdom hy))⟩

theorem fixed (hν : 0 < ν) (hx : RingOptics.level ν x = R) : P.position x = x := by
  have hz := center_tZone P.pos hx
  have hdom := tZone_domain hν P.lower P.upper hz
  have hp : RingOptics.project ν R x = x := by
    simpa [hx] using RingOptics.project_identity hν hdom
  simp [position, hp, hx, P.starts x hz]

theorem initial (hν : 0 < ν) (hx : RingOptics.level ν x = R) :
    P.velocity x = RingOptics.ray ν x := by
  have hz := center_tZone P.pos hx
  have hdom := tZone_domain hν P.lower P.upper hz
  have hp : RingOptics.project ν R x = x := by
    simpa [hx] using RingOptics.project_identity hν hdom
  simp [velocity, hp, hx, P.starts x hz]

theorem position_tr (hν : 0 < ν) (hx : x ∈ tZone ν R P.width) (t : ℝ) :
    P.position (translate t x) = translate t (P.position x) := by
  have hdom := tZone_domain hν P.lower P.upper hx
  have hvR : validLevel ν R := (validLevel_iff hν).mpr ⟨P.hR_pos, P.hR_lt⟩
  have hpz : RingOptics.project ν R x ∈ tZone ν R P.width :=
    center_tZone P.pos (RingOptics.project_level hν hvR hdom)
  simp only [position, RingOptics.level_translate, project_translate, P.time _ _ hpz, shiftPhase]

theorem velocity_tr (hν : 0 < ν) (hx : x ∈ tZone ν R P.width) (t : ℝ) :
    P.velocity (translate t x) = P.velocity x := by
  have hdom := tZone_domain hν P.lower P.upper hx
  have hvR : validLevel ν R := (validLevel_iff hν).mpr ⟨P.hR_pos, P.hR_lt⟩
  have hpz : RingOptics.project ν R x ∈ tZone ν R P.width :=
    center_tZone P.pos (RingOptics.project_level hν hvR hdom)
  simp only [velocity, RingOptics.level_translate, project_translate, P.time _ _ hpz, shiftPhase]

theorem invariant (G : Vec5 → Vec5) (x : Vec5) (s : ℝ) :
    P.liftField G (translate s x) = P.liftField G x := by
  simp only [liftField, zero_tr]

theorem identity_rate (hν : 0 < ν) (hx : RingOptics.level ν x = R) :
    HasFDerivAt P.position (ContinuousLinearMap.id ℝ Vec5) x := by
  let f := fun z : ℝ × Vec5 => (P.path z).1
  have hi := center_tZone P.pos hx
  have hdom := tZone_domain hν P.lower P.upper hi
  have h0 : (0 : ℝ) ∈ Ioo (-P.width) P.width := ⟨neg_lt_zero.mpr P.pos, P.pos⟩
  have dh : DifferentiableAt ℝ f (0, x) :=
    (P.smooth.fst.contDiffAt ((isOpen_Ioo.prod (open_tZone hν _ _)).mem_nhds
      (show (0, x) ∈ Ioo (-P.width) P.width ×ˢ tZone ν R P.width from ⟨h0, hi⟩))).differentiableAt
      (by simp)
  let D₀ := fderiv ℝ f (0, x)
  have hd : HasFDerivAt f D₀ (0, x) := dh.hasFDerivAt
  have htime : D₀ (1, 0) = RingOptics.ray ν x := by
    have h : HasDerivAt (fun t : ℝ => (t, x)) (1, 0) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const _ x)
    have h₁ := hd.comp_hasDerivAt (0 : ℝ) h
    have h₂ := (ContinuousLinearMap.fst ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt _
      (P.ode _ hi 0 h0)
    have he := h₁.unique h₂
    rw [P.starts x hi] at he
    exact he
  have hspace (u : Vec5) : D₀ (0, u) = u := by
    have h₁ := hd.comp x ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x))
    have he : f ∘ (fun z => ((0 : ℝ), z)) =ᶠ[𝓝 x] id := by
      filter_upwards [(open_tZone hν R P.width).mem_nhds hi] with z hz
      simp only [Function.comp_apply, f, P.starts _ hz, id_eq]
    have hi' := (h₁.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (𝕜 := ℝ) x)
    exact DFunLike.congr_fun hi' u
  have hp : RingOptics.project ν R x = x := by
    simpa [hx] using RingOptics.project_identity hν hdom
  have hF : HasFDerivAt f D₀ (RingOptics.level ν x - R, RingOptics.project ν R x) := by
    rw [hx, sub_self, hp]
    exact hd
  have hlev_diff : DifferentiableAt ℝ (RingOptics.level ν) x :=
    (((RingOptics.level_cd hν).contDiffAt ((RingOptics.domain_open ν).mem_nhds hdom)).differentiableAt
      (by simp))
  have hc := hF.comp x ((hlev_diff.hasFDerivAt.sub_const R).prodMk
    (project_rate_at hν P.hR_pos P.hR_lt hx))
  apply hc.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  let t := fderiv ℝ (RingOptics.level ν) x u
  change D₀ (t, u - t • RingOptics.ray ν x) = u
  have hsplit : (t, u - t • RingOptics.ray ν x) =
      t • ((1, 0) : ℝ × Vec5) + (0, u - t • RingOptics.ray ν x) := by simp
  rw [hsplit, map_add, map_smul, htime, hspace, add_sub_cancel]

theorem along_tLine (hν : 0 < ν) (hx : x ∈ tZone ν R P.width) :
    HasDerivAt (fun t => (P.position (tLine ν x t), P.velocity (tLine ν x t)))
      (P.velocity x, force m (P.position x) (P.velocity x)) 0 := by
  let u := RingOptics.level ν x - R
  have hdom := tZone_domain hν P.lower P.upper hx
  have hvR : validLevel ν R := (validLevel_iff hν).mpr ⟨P.hR_pos, P.hR_lt⟩
  have h₁ := center_tZone P.pos (RingOptics.project_level hν hvR hdom)
  have h₂ : u ∈ Ioo (-P.width) P.width := abs_lt.mp (mem_tZone.mp hx)
  have ht : HasDerivAt (fun s => u + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add _
  have hd := (show HasDerivAt (fun t => P.path (t, RingOptics.project ν R x))
      (spray m (P.path (u, RingOptics.project ν R x))) (u + 0) by
    rw [add_zero]; exact P.ode _ h₁ _ h₂).scomp 0 ht
  rw [one_smul] at hd
  apply hd.congr_of_eventuallyEq
  have hopen : IsOpen {s : ℝ | 0 < RingOptics.level ν x + s ∧ RingOptics.level ν x + s < ν⁻¹} :=
    (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
      (isOpen_lt (continuous_const.add continuous_id) continuous_const)
  have hmem : (0 : ℝ) ∈ {s : ℝ | 0 < RingOptics.level ν x + s ∧ RingOptics.level ν x + s < ν⁻¹} := by
    have hvx := (validLevel_iff hν).mp ((levelDomain_iff hν (coords x)).mp hdom)
    simpa [RingOptics.level] using hvx
  filter_upwards [hopen.mem_nhds hmem] with t ht'
  have htv : validLevel ν (RingOptics.level ν x + t) := (validLevel_iff hν).mpr ht'
  simp only [position, velocity, Function.comp_apply, Prod.mk.eta,
    tLine_level hν hdom htv, tLine_project hν hdom htv,
    show RingOptics.level ν x + t - R = u + t by unfold u; ring]

theorem local_lift (hν : 0 < ν) {G : Vec5 → Vec5} {V : Set Vec5}
    (ho : IsOpen V) (hi : V ⊆ tZone ν R P.width) (hg : LeftInvOn G P.position V)
    (hx : x ∈ V) (ht : P.position x 0 = 0) :
    P.liftField G ∘ P.position =ᶠ[𝓝 x] P.velocity := by
  have h₁ : ContinuousAt P.position x :=
    (P.regular hν).fst.continuousOn.continuousAt ((open_tZone hν _ _).mem_nhds (hi hx))
  have h₂ : ContinuousAt (fun y => translate (-(P.position y 0)) y) x :=
    continuousAt_id.add
      (((proj5CLM 0).continuous.continuousAt.comp h₁).neg.smul continuousAt_const)
  have h₃ : translate (-(P.position x 0)) x ∈ V := by simpa [translate, ht] using hx
  filter_upwards [h₂.preimage_mem_nhds (ho.mem_nhds h₃),
    (open_tZone hν R P.width).mem_nhds (hi hx)] with y hy hyt
  change P.velocity (G (translate (-(P.position y 0)) (P.position y))) = _
  rw [← P.position_tr hν hyt, hg hy, P.velocity_tr hν hyt]

theorem affine_rate (hν : 0 < ν) {G : Vec5 → Vec5} {V : Set Vec5}
    (ho : IsOpen V) (hi : V ⊆ tZone ν R P.width) (hg : LeftInvOn G P.position V)
    {W : Set Vec5} (hoW : IsOpen W) (ht : TimeInvariant W m)
    (hy : zeroTime x ∈ P.position '' V) (hx : x ∈ W)
    (hL : DifferentiableAt ℝ (P.liftField G) x) :
    fderiv ℝ (P.liftField G) x (P.liftField G x) = force m x (P.liftField G x) := by
  obtain ⟨y, hv, he⟩ := hy
  have he' : P.position y 0 = 0 := by rw [he, time_zero]
  have hf := P.local_lift hν ho hi hg hv he'
  have hh : P.liftField G x = P.velocity y := by rw [liftField, ← he, hg hv]
  let z := fun s => translate (x 0) (P.position (tLine ν y s))
  have hdom_y := tZone_domain hν P.lower P.upper (hi hv)
  have h₀ : z 0 = x := by simp only [z, tLine_zero hν hdom_y, he, undo]
  have hd := P.along_tLine hν (hi hv)
  have hpos : HasDerivAt (fun t => P.position (tLine ν y t)) (P.velocity y) 0 :=
    (ContinuousLinearMap.fst ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt _ hd
  have hvel : HasDerivAt (fun t => P.velocity (tLine ν y t))
      (force m (P.position y) (P.velocity y)) 0 :=
    (ContinuousLinearMap.snd ℝ Vec5 Vec5).hasFDerivAt.comp_hasDerivAt _ hd
  have hZ : HasDerivAt z (P.velocity y) 0 := hpos.add_const _
  have hL' : HasFDerivAt (P.liftField G) (fderiv ℝ (P.liftField G) x) (z 0) := by
    rw [h₀]; exact hL.hasFDerivAt
  have hline : Tendsto (tLine ν y) (𝓝 0) (𝓝 y) := by
    simpa only [tLine_zero hν hdom_y] using (tLine_hasDerivAt hν hdom_y).continuousAt.tendsto
  have hlocal : P.liftField G ∘ z =ᶠ[𝓝 (0 : ℝ)] fun t => P.velocity (tLine ν y t) := by
    filter_upwards [hf.comp_tendsto hline] with t h
    simp only [Function.comp_apply, z, P.invariant]
    exact h
  have hD := (hL'.comp_hasDerivAt _ hZ).unique (hvel.congr_of_eventuallyEq hlocal)
  rw [hh, hD, he]
  simp only [force, zeroTime, ht.gamma hoW _ hx]

end tLaunch

theorem exists_tLaunch (hν : 0 < ν) (h : StationaryVacuum ν g U)
    (hR : 1 < R) (hlim : R < ν⁻¹) :
    Nonempty (tLaunch ν (g ∘ coords) R) := by
  let J := fun x => (x, RingOptics.ray ν x)
  have hR₀ := zero_lt_one.trans hR
  have hr : tLevel ν R ⊆ RingOptics.domain ν := fun y hy =>
    (levelDomain_iff hν (coords y)).mpr ((validLevel_iff hν).mpr
      ⟨hR₀.trans_eq hy.2.symm, hy.2.trans_lt hlim⟩)
  have hin := invariant_spray (RingOptics.region_patch h)
    (h.timeInvariant inter_subset_left) (RingOptics.translate_mem hν h)
  have hj : ContDiffOn ℝ ∞ J (RingOptics.domain ν) := contDiffOn_id.prodMk (RingOptics.ray_cd hν)
  have hk := (compact_tLevel hν hR₀ hlim).image_of_continuousOn (hj.continuousOn.mono hr)
  have hi : J '' tLevel ν R ⊆ RingOptics.region ν U ×ˢ (univ : Set Vec5) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨h.covers _ (hR.trans_eq hy.2.symm).le, hr hy⟩, mem_univ _⟩
  obtain ⟨a, W, ha, ho, hw, ⟨D⟩⟩ := hin.near hk hi
  obtain ⟨b, hb, _, hv⟩ := tContains hν hR₀ hlim
    (hj.continuousOn.isOpen_inter_preimage (RingOptics.domain_open ν) ho)
    (fun y hy => ⟨hr hy, hw (mem_image_of_mem J hy)⟩)
  let c := min (min a b) (min (R / 2) ((ν⁻¹ - R) / 2))
  have hc : 0 < c :=
    lt_min (lt_min ha hb) (lt_min (half_pos hR₀) (half_pos (sub_pos.mpr hlim)))
  have hlow : 0 < R - c := by
    have : c ≤ R / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hup : R + c < ν⁻¹ := by
    have : c ≤ (ν⁻¹ - R) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have ht : Ioo (-c) c ⊆ Ioo (-a) a := by
    have h₀ : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
    exact Ioo_subset_Ioo (neg_le_neg h₀) h₀
  have hm : MapsTo J (tZone ν R c) (resetPhase ⁻¹' W) := by
    intro y hy
    have hdom := tZone_domain hν hlow hup hy
    have he : resetPhase (J y) = J (zeroTime y) := by
      simp only [resetPhase, J, zeroTime, RingOptics.invariant_ray hν hdom]
    rw [mem_preimage, he]
    exact (hv y (sub_tZone ((min_le_left _ _).trans (min_le_right _ _)) hy)).2
  refine ⟨⟨c, hc, hlow, hup, fun q => D.flow q.1 (J q.2), ?_,
    fun _ hx => D.initial _ (hm hx), fun _ hx s hs => (D.ode _ (hm hx) s (ht hs)).1, ?_⟩⟩
  · exact D.smooth.comp (contDiffOn_fst.prodMk ((hj.mono (tZone_domain hν hlow hup)).comp
      contDiffOn_snd (fun _ hz => hz.2))) (fun _ hz => ⟨ht hz.1, hm hz.2⟩)
  · intro s y hy t
    have hdom := tZone_domain hν hlow hup hy
    have he : J (translate t y) = shiftPhase t (J y) := by
      simp [J, shiftPhase, RingOptics.invariant_ray hν hdom]
    simp only [he, D.equivariant]

structure tAffine (ν : ℝ) (m : Sym2Field5) (L : VecField5) (R a : ℝ) : Prop where
  pos : 0 < a
  inner : 1 < R - a
  outer : R + a < ν⁻¹
  smooth : ContDiffOn ℝ ∞ L (tZone ν R a)
  stable : stationaryOn L (tZone ν R a)
  outward : ∀ x ∈ tZone ν R a, 0 < along L (RingOptics.level ν) x
  geodesic : ∀ x ∈ tZone ν R a, covDerivVec5 m L L x = 0

theorem tAffine.mono {L : VecField5} {b : ℝ}
    (d : tAffine ν m L R a) (hb : 0 < b) (hab : b ≤ a) : tAffine ν m L R b :=
  ⟨hb, d.inner.trans_le (sub_le_sub_left hab _), (add_le_add_right hab R).trans_lt (by simpa [add_comm] using d.outer),
    d.smooth.mono (sub_tZone hab), fun _ hx => d.stable _ (sub_tZone hab hx),
    fun _ hx => d.outward _ (sub_tZone hab hx), fun _ hx => d.geodesic _ (sub_tZone hab hx)⟩

theorem exists_tAffine (hν : 0 < ν) (h : StationaryVacuum ν g U)
    (hR : 1 < R) (hlim : R < ν⁻¹) :
    ∃ L a, tAffine ν (g ∘ coords) L R a := by
  have hR₀ := zero_lt_one.trans hR
  obtain ⟨P⟩ := exists_tLaunch hν h hR hlim
  obtain ⟨V, H, ho, hv, hi, hleft, ho', hs⟩ := inverse_near (F := P.position)
    (compact_tLevel hν hR₀ hlim) (fun _ hx => center_tZone P.pos hx.2) (open_tZone hν _ _)
    (P.regular hν).fst (fun _ hx => P.fixed hν hx.2) (fun _ hx => P.identity_rate hν hx.2)
  have hK : tLevel ν R ⊆ P.position '' V :=
    fun y hy => ⟨y, hv hy, P.fixed hν hy.2⟩
  obtain ⟨b, hb, _, hB⟩ := tContains hν hR₀ hlim ho' hK
  let L := P.liftField H
  have hm : MapsTo H (P.position '' V) (tZone ν R P.width) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hleft hy]
    exact hi hy
  have hc : ContDiffOn ℝ ∞ L (tZone ν R b) := ((P.regular hν).snd.comp hs hm).comp
    smooth_zero.contDiffOn hB
  have hL : stationaryOn L (tZone ν R b) := fun y _ t => P.invariant _ y t
  have he (y : Vec5) (hy : RingOptics.level ν y = R) : L y = RingOptics.ray ν y := by
    have hz : zeroTime y ∈ tLevel ν R := ⟨time_zero _, (zero_tLevel ν y).trans hy⟩
    have hh := hleft (hv hz)
    rw [P.fixed hν hz.2] at hh
    have hdom_y := tZone_domain hν P.lower P.upper (center_tZone P.pos hy)
    rw [show L y = P.velocity (H (zeroTime y)) from rfl, hh, P.initial hν hz.2, zeroTime,
      RingOptics.invariant_ray hν hdom_y]
  let r := min (min b P.width) (min ((R - 1) / 2) ((ν⁻¹ - R) / 2))
  have hr : 0 < r :=
    lt_min (lt_min hb P.pos) (lt_min (half_pos (sub_pos.mpr hR)) (half_pos (sub_pos.mpr hlim)))
  have hrb : r ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have hR' : 1 < R - r := by
    have : r ≤ (R - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hlim' : R + r < ν⁻¹ := by
    have : r ≤ (ν⁻¹ - R) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hD : tZone ν R r ⊆ coords ⁻¹' U :=
    fun y hy => h.covers (coords y) (hR'.trans hy.1).le
  have hoU := open_tZone hν R r
  have M := h.patch hoU hD
  have hρ := (RingOptics.level_cd hν).mono (tZone_domain hν (zero_lt_one.trans hR') hlim')
  have hs' := Transport.cd_along M (hc.mono (sub_tZone hrb)) hρ
  have hop : IsOpen (tZone ν R r ∩ (along L (RingOptics.level ν) ⁻¹' Ioi 0)) :=
    hs'.continuousOn.isOpen_inter_preimage hoU isOpen_Ioi
  have hKi : tLevel ν R ⊆ tZone ν R r ∩ (along L (RingOptics.level ν) ⁻¹' Ioi 0) := by
    intro y hy
    refine ⟨center_tZone hr hy.2, ?_⟩
    change 0 < along L (RingOptics.level ν) y
    unfold along
    rw [← evaluate, he _ hy.2,
      RingOptics.ray_level hν (tZone_domain hν (zero_lt_one.trans hR') hlim' (center_tZone hr hy.2))]
    exact one_pos
  have him (t : ℝ) : MapsTo (translate t)
      (tZone ν R r ∩ (along L (RingOptics.level ν) ⁻¹' Ioi 0))
      (tZone ν R r ∩ (along L (RingOptics.level ν) ⁻¹' Ioi 0)) := by
    intro y hy
    refine ⟨ToroidalSweep.band_translate hy.1 t, ?_⟩
    have hρ' : TimeInvariant (tZone ν R r) (RingOptics.level ν) :=
      fun z _ s => RingOptics.level_translate ν s z
    change 0 < along L (RingOptics.level ν) (translate t y)
    simp only [along, hL _ (sub_tZone hrb hy.1) t, fun i => hρ'.pd hoU i y hy.1 t]
    exact hy.2
  obtain ⟨a₀, ha₀, _, ha'⟩ := tExpand hν hR₀ hlim hop hKi him
  let d := min a₀ r
  have hd : d ≤ r := min_le_right _ _
  have hd_outer : R + d < ν⁻¹ := by linarith
  refine ⟨L, d, lt_min ha₀ hr, hR'.trans_le (sub_le_sub_left hd _),
    hd_outer, hc.mono (sub_tZone (hd.trans hrb)),
    fun _ hx => hL _ (sub_tZone (hd.trans hrb) hx),
    fun _ hx => (ha' (sub_tZone (min_le_left _ _) hx)).2, ?_⟩
  intro y hy
  have hb₁ := sub_tZone (hd.trans hrb) hy
  have hdiff := (hc.contDiffAt ((open_tZone hν _ _).mem_nhds hb₁)).differentiableAt (by simp)
  exact TruthMines.Results.MyersPerryRigidity.Congruence.Launch.zero_acceleration hdiff
    (P.affine_rate hν ho hi hleft hoU (h.timeInvariant hD) (hB y hb₁) (sub_tZone hd hy) hdiff)

end ToroidalCongruence

section ToroidalTransport
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ν R a : ℝ} {m : Sym2Field5} {L X : VecField5} {F : Vec5 × Y → Y}
  {U₀ : Set Vec5} {u v : Vec5 → Y}

def tSpeed (ν : ℝ) (L : VecField5) (x : Vec5) : ℝ := (along L (RingOptics.level ν) x)⁻¹
def tUnit (ν : ℝ) (L : VecField5) (x : Vec5) : Vec5 := tSpeed ν L x • L x

structure tOutward (ν : ℝ) (X : VecField5) (R a : ℝ) : Prop where
  pos : 0 < a
  lower : 0 < R - a
  upper : R + a < ν⁻¹
  smooth : ContDiffOn ℝ ∞ X (tZone ν R a)
  stable : stationaryOn X (tZone ν R a)
  rate : ∀ x ∈ tZone ν R a, fderiv ℝ (RingOptics.level ν) x (X x) = 1

theorem tOutward.restrict {b : ℝ} (h : tOutward ν X R a) (hb : 0 < b) (hab : b ≤ a) :
    tOutward ν X R b :=
  ⟨hb, h.lower.trans_le (sub_le_sub_left hab _), by linarith [h.upper],
    h.smooth.mono (sub_tZone hab), fun _ hx => h.stable _ (sub_tZone hab hx),
    fun _ hx => h.rate _ (sub_tZone hab hx)⟩

theorem tOutward.hR_pos (h : tOutward ν X R a) : 0 < R := by linarith [h.pos, h.lower]
theorem tOutward.hR_lt (h : tOutward ν X R a) : R < ν⁻¹ := by linarith [h.pos, h.upper]

theorem tSpeed_smooth (hν : 0 < ν) (d : tAffine ν m L R a) :
    ContDiffOn ℝ ∞ (tSpeed ν L) (tZone ν R a) := by
  have hs := (RingOptics.level_cd hν).mono (tZone_domain hν (zero_lt_one.trans d.inner) d.outer)
  have ho := open_tZone hν R a
  have hc : ContDiffOn ℝ ∞ (along L (RingOptics.level ν)) (tZone ν R a) :=
    ContDiffOn.sum fun i _ => (smoothComponent5 d.smooth i).mul
      ((hs.fderiv_of_isOpen ho (by simp)).clm_apply (contDiffOn_const (c := basisVec5 i)))
  exact hc.inv fun y hy => (d.outward y hy).ne'

theorem tSpeed_stationary (hν : 0 < ν) (d : tAffine ν m L R a) :
    TimeInvariant (tZone ν R a) (tSpeed ν L) := by
  have hi : TimeInvariant (tZone ν R a) (RingOptics.level ν) :=
    fun y _ t => RingOptics.level_translate ν t y
  intro y hy t
  simp only [tSpeed, along, d.stable _ hy t, fun i => hi.pd (open_tZone hν _ _) i y hy t]

theorem tNormalize (hν : 0 < ν) (d : tAffine ν m L R a) : tOutward ν (tUnit ν L) R a := by
  refine ⟨d.pos, zero_lt_one.trans d.inner, d.outer, (tSpeed_smooth hν d).smul d.smooth, ?_, ?_⟩
  · intro y hy t
    simp only [tUnit, d.stable _ hy t, tSpeed_stationary hν d _ hy t]
  · intro y hy
    rw [tUnit, map_smul, smul_eq_mul, evaluate]
    exact inv_mul_cancel₀ (d.outward _ hy).ne'

theorem tOutward.system (hν : 0 < ν) (h : tOutward ν X R a) :
    TruthMines.Results.MyersPerryRigidity.Flow.System X (tZone ν R a) :=
  ⟨open_tZone hν _ _, h.smooth⟩

theorem tOutward.travel (hν : 0 < ν) (h : tOutward ν X R a) {l b : ℝ} {f : ℝ → Vec5}
    (hf : TruthMines.Results.MyersPerryRigidity.Flow.solution X (tZone ν R a) f (Ioo l b))
    (h₀ : (0 : ℝ) ∈ Ioo l b) {t : ℝ} (ht : t ∈ Ioo l b) :
    RingOptics.level ν (f t) = RingOptics.level ν (f 0) + t := by
  have hd (s) (hs : s ∈ Ioo l b) :
      HasDerivAt (fun τ => RingOptics.level ν (f τ) - τ) 0 s := by
    have hx := (hf _ hs).2
    have hdom := tZone_domain hν h.lower h.upper hx
    have hlev_diff : DifferentiableAt ℝ (RingOptics.level ν) (f s) :=
      (((RingOptics.level_cd hν).contDiffAt ((RingOptics.domain_open ν).mem_nhds hdom)).differentiableAt
        (by simp))
    have hh := hlev_diff.hasFDerivAt.comp_hasDerivAt s (hf _ hs).1
    have he := hh.sub (hasDerivAt_id' s)
    rw [h.rate _ hx, sub_self] at he
    exact he
  have he := TruthMines.Results.MyersPerryRigidity.Crossing.constant hd ht h₀
  linarith

theorem tOutward.reverse (hν : 0 < ν) (h : tOutward ν X R a) {f g : ℝ → Vec5} {b t : ℝ}
    (hf : TruthMines.Results.MyersPerryRigidity.Flow.solution X (tZone ν R a) f (Ioo (-b) b))
    (hg : TruthMines.Results.MyersPerryRigidity.Flow.solution X (tZone ν R a) g (Ioo (-b) b))
    (ht : t ∈ Ioo (-b) b) (he : g 0 = f t) : g (-t) = f 0 := by
  let I₀ := Ioo (max (-b) (-b - t)) (min b (b - t))
  have hi (s : ℝ) : s ∈ I₀ ↔ s ∈ Ioo (-b) b ∧ s + t ∈ Ioo (-b) b := by
    simp only [I₀, mem_Ioo, max_lt_iff, lt_min_iff]
    constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have h₁ : (0 : ℝ) ∈ I₀ := (hi _).mpr
    ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩, by simpa using ht⟩
  have h₂ : -t ∈ I₀ := (hi _).mpr
    ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩
  have H : TruthMines.Results.MyersPerryRigidity.Flow.solution X (tZone ν R a) (fun s => f (s + t)) I₀ := by
    intro s hs
    obtain ⟨hd, hm⟩ := hf _ ((hi _).mp hs).2
    have h' := hd.scomp s ((hasDerivAt_id' s).add_const t)
    rw [one_smul] at h'
    exact ⟨h', hm⟩
  have hge : TruthMines.Results.MyersPerryRigidity.Flow.solution X (tZone ν R a) g I₀ :=
    fun _ hs => hg _ ((hi _).mp hs).1
  have hv := (h.system hν).unique h₁ hge H (by simpa using he) h₂
  simpa only [neg_add_cancel] using hv

theorem coeff_tInvariant (hν : 0 < ν) (hF : Coeff F (tZone ν R a)) (h : tOutward ν X R a) :
    TruthMines.Results.MyersPerryRigidity.Flow.Invariant (system X F) (tZone ν R a ×ˢ univ) := by
  refine ⟨⟨(open_tZone hν _ _).prod isOpen_univ,
    (h.smooth.comp contDiffOn_fst (fun _ hx => hx.1)).prodMk hF.smooth⟩,
    fun s _ hp => ⟨ToroidalSweep.band_translate hp.1 s, mem_univ _⟩, ?_⟩
  intro p hp t
  simp only [system, shiftPhase, h.stable _ hp.1, hF.stable _ hp.1]

def tBox (ν R b : ℝ) (Y : Type) [NormedAddCommGroup Y] :=
  tZone ν R (5 * b) ×ˢ Metric.closedBall (0 : Y) 1

structure tTable (ν : ℝ) (X : VecField5) (F : Vec5 × Y → Y) (R a : ℝ) where
  width : ℝ
  pos : 0 < width
  small : 5 * width < a
  path : ℝ × Vec5 × Y → Vec5 × Y
  smooth : ContDiffOn ℝ ∞ path (Ioo (-(5 * width)) (5 * width) ×ˢ tBox ν R width Y)
  initial : ∀ p ∈ tBox ν R width Y, path (0, p) = p
  ode : ∀ p ∈ tBox ν R width Y,
    TruthMines.Results.MyersPerryRigidity.Flow.solution (system X F) (tZone ν R a ×ˢ univ)
      (fun t => path (t, p)) (Ioo (-(5 * width)) (5 * width))
  shift : ∀ t s p, path (t, shiftPhase s p) = shiftPhase s (path (t, p))

theorem exists_tTable [FiniteDimensional ℝ Y] (hν : 0 < ν)
    (h : tOutward ν X R a) (hF : Coeff F (tZone ν R a)) :
    Nonempty (tTable ν X F R a) := by
  let _ := FiniteDimensional.complete ℝ Y
  have hk := (compact_tLevel hν h.hR_pos h.hR_lt).prod (isCompact_closedBall (0 : Y) 1)
  have hi : tLevel ν R ×ˢ Metric.closedBall (0 : Y) 1 ⊆ tZone ν R a ×ˢ (univ : Set Y) :=
    fun _ hx => ⟨center_tZone h.pos hx.1.2, mem_univ _⟩
  obtain ⟨τ, W, _, ho, hw, ⟨D⟩⟩ := (coeff_tInvariant hν hF h).near hk hi
  obtain ⟨V, B, hV, _, hv, hB, hm⟩ := generalized_tube_lemma (compact_tLevel hν h.hR_pos h.hR_lt)
    (isCompact_closedBall (0 : Y) 1) ho hw
  obtain ⟨δ, hδ, _, hz⟩ := tContains hν h.hR_pos h.hR_lt hV hv
  let b := min a (min τ δ) / 6
  have hτ : 0 < τ := by assumption
  have hb : 0 < b := by have := h.pos; unfold b; positivity
  have ha : 5 * b < a := by linarith [show 6 * b ≤ a by unfold b; linarith [min_le_left a (min τ δ)]]
  have h₁ : 5 * b ≤ τ := by unfold b; linarith [(min_le_right a (min τ δ)).trans (min_le_left _ _)]
  have h₂ : 5 * b ≤ δ := by unfold b; linarith [(min_le_right a (min τ δ)).trans (min_le_right _ _)]
  have hs : Ioo (-(5 * b)) (5 * b) ⊆ Ioo (-τ) τ := Ioo_subset_Ioo (neg_le_neg h₁) h₁
  have hq : tBox ν R b Y ⊆ resetPhase ⁻¹' W := fun p hp =>
    hm (show resetPhase p ∈ V ×ˢ B from ⟨hz p.1 (sub_tZone h₂ hp.1), hB hp.2⟩)
  exact ⟨⟨b, hb, ha, fun q => D.flow q.1 q.2,
    D.smooth.mono (fun _ hx => ⟨hs hx.1, hq hx.2⟩),
    fun _ hx => D.initial _ (hq hx), fun _ hx t ht => D.ode _ (hq hx) t (hs ht),
    fun t s p => D.equivariant s t p⟩⟩

namespace tTable
variable (P : tTable ν X F R a) {x : Vec5}

def elapsed (x : Vec5) : ℝ := RingOptics.level ν x - (R - 2 * P.width)
def basePt (x : Vec5) : Vec5 := (P.path (-P.elapsed x, x, 0)).1
def bounded (u : Vec5 → Y) : Prop := ∀ x ∈ tZone ν R P.width, ‖u (P.basePt x)‖ ≤ 1
def shoot (u : Vec5 → Y) (x : Vec5) : Y :=
  (P.path (P.elapsed x, P.basePt x, u (P.basePt x))).2

include P in
theorem width_lt : P.width < a := by linarith [P.pos, P.small]

theorem time_bounds (hx : x ∈ tZone ν R P.width) :
    P.width < P.elapsed x ∧ P.elapsed x < 3 * P.width := by
  change R - P.width < RingOptics.level ν x ∧ RingOptics.level ν x < R + P.width at hx
  unfold elapsed
  constructor <;> linarith [hx.1, hx.2]

include P in
theorem zero_time : (0 : ℝ) ∈ Ioo (-(5 * P.width)) (5 * P.width) :=
  ⟨by linarith [P.pos], by linarith [P.pos]⟩

theorem valid (hx : x ∈ tZone ν R P.width) :
    P.elapsed x ∈ Ioo (-(5 * P.width)) (5 * P.width) :=
  ⟨by linarith [(P.time_bounds hx).1, P.pos], by linarith [(P.time_bounds hx).2, P.pos]⟩

theorem backwards (hx : x ∈ tZone ν R P.width) :
    -P.elapsed x ∈ Ioo (-(5 * P.width)) (5 * P.width) :=
  ⟨neg_lt_neg (P.valid hx).2, by linarith [(P.valid hx).1]⟩

theorem seed (hx : x ∈ tZone ν R P.width) : (x, (0 : Y)) ∈ tBox ν R P.width Y :=
  ⟨sub_tZone (by linarith [P.pos]) hx, Metric.mem_closedBall_self zero_le_one⟩

theorem base_level (hν : 0 < ν) (h : tOutward ν X R a) (hx : x ∈ tZone ν R P.width) :
    RingOptics.level ν (P.basePt x) = R - 2 * P.width := by
  have hd := h.travel hν (base_solution (P.ode _ (P.seed hx))) P.zero_time (P.backwards hx)
  rw [P.initial _ (P.seed hx)] at hd
  unfold basePt
  rw [hd]
  unfold elapsed
  ring

theorem base_inner (hν : 0 < ν) (h : tOutward ν X R a) :
    MapsTo P.basePt (tZone ν R P.width) (tInner ν R a) := by
  intro y hy
  have he := P.base_level hν h hy
  exact ⟨by change R - a < RingOptics.level ν _; linarith [P.small, P.pos],
    by change RingOptics.level ν _ < R; linarith [P.pos]⟩

theorem base_box (hν : 0 < ν) (h : tOutward ν X R a) (hx : x ∈ tZone ν R P.width)
    {y : Y} (hy : ‖y‖ ≤ 1) : (P.basePt x, y) ∈ tBox ν R P.width Y := by
  have he := P.base_level hν h hx
  exact ⟨⟨by change R - 5 * P.width < RingOptics.level ν _; linarith [P.pos],
    by change RingOptics.level ν _ < R + 5 * P.width; linarith [P.pos]⟩,
    by simpa only [Metric.mem_closedBall, dist_zero_right] using hy⟩

theorem elapsed_smooth (hν : 0 < ν) (h : tOutward ν X R a) :
    ContDiffOn ℝ ∞ P.elapsed (tZone ν R P.width) := by
  have hlow : 0 < R - P.width := by linarith [h.lower, P.width_lt]
  have hup : R + P.width < ν⁻¹ := by linarith [h.upper, P.width_lt]
  exact ((RingOptics.level_cd hν).mono (tZone_domain hν hlow hup)).sub contDiffOn_const

theorem base_smooth (hν : 0 < ν) (h : tOutward ν X R a) :
    ContDiffOn ℝ ∞ P.basePt (tZone ν R P.width) :=
  (P.smooth.comp ((P.elapsed_smooth hν h).neg.prodMk (contDiffOn_id.prodMk contDiffOn_const))
    (fun _ hx => ⟨P.backwards hx, P.seed hx⟩)).fst

theorem elapsed_shift (x : Vec5) (t : ℝ) : P.elapsed (translate t x) = P.elapsed x := by
  rw [elapsed, RingOptics.level_translate]; rfl

theorem base_shift (x : Vec5) (t : ℝ) : P.basePt (translate t x) = translate t (P.basePt x) := by
  unfold basePt
  rw [P.elapsed_shift, show (translate t x, (0 : Y)) = shiftPhase t (x, (0 : Y)) from rfl,
    P.shift]
  rfl

theorem return_point (hν : 0 < ν) (h : tOutward ν X R a) (hx : x ∈ tZone ν R P.width)
    {y : Y} (hy : ‖y‖ ≤ 1) :
    (P.path (P.elapsed x, P.basePt x, y)).1 = x := by
  have h₀ := P.seed hx
  have h₁ := P.base_box hν h hx hy
  have he : (P.path (0, P.basePt x, y)).1 = P.basePt x := by rw [P.initial _ h₁]
  have H := h.reverse hν (base_solution (P.ode _ h₀)) (base_solution (P.ode _ h₁))
    (P.backwards hx) he
  simpa only [neg_neg, P.initial _ h₀] using H

theorem same_base (hν : 0 < ν) (h : tOutward ν X R a) {p : Vec5 × Y}
    (hp : p ∈ tBox ν R P.width Y) (hr : RingOptics.level ν p.1 = R - 2 * P.width)
    {s : ℝ} (hs : s ∈ Ioo (-(5 * P.width)) (5 * P.width))
    (hx : (P.path (s, p)).1 ∈ tZone ν R P.width) :
    P.elapsed (P.path (s, p)).1 = s ∧ P.basePt (P.path (s, p)).1 = p.1 := by
  have hf := base_solution (P.ode _ hp)
  have he : P.elapsed (P.path (s, p)).1 = s := by
    unfold elapsed
    rw [h.travel hν hf P.zero_time hs, P.initial _ hp, hr]
    ring
  refine ⟨he, ?_⟩
  unfold basePt
  rw [he]
  have H := h.reverse hν hf (base_solution (P.ode _ (P.seed hx))) hs
    (by rw [P.initial _ (P.seed hx)])
  simpa only [P.initial _ hp] using H

theorem graph {W : Set Vec5} {J : Set ℝ} {y : ℝ → Vec5}
    (ho : IsOpen W) (hi : W ⊆ tZone ν R a) (hu : Data u W) (hd : solves X F u W)
    (hy : TruthMines.Results.MyersPerryRigidity.Flow.solution X W y J) :
    TruthMines.Results.MyersPerryRigidity.Flow.solution (system X F) (tZone ν R a ×ˢ univ)
      (fun s => (y s, u (y s))) J := by
  intro s hs
  obtain ⟨hy', hm⟩ := hy s hs
  have hw := ((hu.smooth.contDiffAt (ho.mem_nhds hm)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt _ hy'
  rw [hd _ hm] at hw
  exact ⟨HasDerivAt.prodMk hy' hw, hi hm, mem_univ _⟩

theorem shot_data (hν : 0 < ν) (h : tOutward ν X R a)
    (hu : Data u (tInner ν R a)) (hb : P.bounded u) :
    Data (P.shoot u) (tZone ν R P.width) := by
  refine ⟨?_, ?_⟩
  · exact (P.smooth.comp ((P.elapsed_smooth hν h).prodMk ((P.base_smooth hν h).prodMk
      (hu.smooth.comp (P.base_smooth hν h) (P.base_inner hν h))))
      (fun _ hx => ⟨P.valid hx, P.base_box hν h hx (hb _ hx)⟩)).snd
  · intro y hy t
    unfold shoot
    rw [P.elapsed_shift, P.base_shift, hu.stable _ (P.base_inner hν h hy)]
    have he := congrArg Prod.snd (P.shift (P.elapsed y) t (P.basePt y, u (P.basePt y)))
    exact he

theorem shot_solves (hν : 0 < ν) (h : tOutward ν X R a)
    (hu : Data u (tInner ν R a)) (hb : P.bounded u) :
    solves X F (P.shoot u) (tZone ν R P.width) := by
  intro y hy
  let p := (P.basePt y, u (P.basePt y))
  let z := fun s => P.path (s, p)
  let t := P.elapsed y
  have hp : p ∈ tBox ν R P.width Y := P.base_box hν h hy (hb _ hy)
  have ht := P.valid hy
  have he : z t = (y, P.shoot u y) := Prod.ext (P.return_point hν h hy (hb _ hy)) rfl
  have hd : HasDerivAt z (system X F (z t)) t := (P.ode p hp _ ht).1
  rw [he] at hd
  have h₁ : HasDerivAt (fun s => (z s).1) (X y) t :=
    (ContinuousLinearMap.fst ℝ Vec5 Y).hasFDerivAt.comp_hasDerivAt _ hd
  have h₂ : HasDerivAt (fun s => (z s).2) (F (y, P.shoot u y)) t :=
    (ContinuousLinearMap.snd ℝ Vec5 Y).hasFDerivAt.comp_hasDerivAt _ hd
  have hz : (z t).1 ∈ tZone ν R P.width := by rw [he]; exact hy
  have hs := ((P.shot_data hν h hu hb).smooth.contDiffAt
    ((open_tZone hν _ _).mem_nhds hy)).differentiableAt (by simp)
  have hD : HasFDerivAt (P.shoot u) (fderiv ℝ (P.shoot u) y) (z t).1 := by
    rw [he]; exact hs.hasFDerivAt
  apply (hD.comp_hasDerivAt _ h₁).unique
  apply h₂.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht,
    h₁.continuousAt.preimage_mem_nhds ((open_tZone hν _ _).mem_nhds hz)] with s hs' hv
  obtain ⟨h₃, h₄⟩ := P.same_base hν h hp (P.base_level hν h hy) hs' hv
  change (P.path (P.elapsed (P.path (s, p)).1, P.basePt (P.path (s, p)).1,
    u (P.basePt (P.path (s, p)).1))).2 = _
  rw [h₃, h₄]

theorem shot_agrees (hν : 0 < ν) (h : tOutward ν X R a) (hF : Coeff F (tZone ν R a))
    (hu : Data u (tInner ν R a)) (hb : P.bounded u) (hd : solves X F u (tInner ν R a)) :
    EqOn (P.shoot u) u (tInner ν R P.width) := by
  intro y hy
  have hy' := tInner_subset P.pos hy
  let p := (P.basePt y, u (P.basePt y))
  have hp : p ∈ tBox ν R P.width Y := P.base_box hν h hy' (hb _ hy')
  let z := fun s => P.path (s, p)
  let y₀ := fun s => (z s).1
  let I₀ := Ioo (-P.width) (2 * P.width)
  have h₀ : (0 : ℝ) ∈ I₀ := ⟨neg_lt_zero.mpr P.pos, by linarith [P.pos]⟩
  have hsub : I₀ ⊆ Ioo (-(5 * P.width)) (5 * P.width) :=
    Ioo_subset_Ioo (by linarith [P.pos]) (by linarith [P.pos])
  have hz := P.ode _ hp
  have hy_sol := base_solution hz
  have hm (s) (hs : s ∈ I₀) : y₀ s ∈ tInner ν R a := by
    have H : RingOptics.level ν (y₀ s) = R - 2 * P.width + s := by
      change RingOptics.level ν (P.path (s, p)).1 = _
      rw [h.travel hν hy_sol P.zero_time (hsub hs), P.initial _ hp, P.base_level hν h hy']
    exact ⟨by change R - a < RingOptics.level ν _; linarith [hs.1, P.small, P.pos],
      by change RingOptics.level ν _ < R; linarith [hs.2]⟩
  have hh := graph (ToroidalSweep.band_open hν _ _) (tInner_subset h.pos) hu hd
    (J := I₀) (y := y₀) (fun s hs => ⟨(hy_sol s (hsub hs)).1, hm _ hs⟩)
  have ht : P.elapsed y ∈ I₀ :=
    ⟨by linarith [(P.time_bounds hy').1, P.pos],
      by unfold elapsed; have : RingOptics.level ν y < R := hy.2; linarith⟩
  have he : z 0 = (y₀ 0, u (y₀ 0)) := by unfold y₀ z; rw [P.initial _ hp]
  have H := (coeff_tInvariant hν hF h).unique h₀ (f := z)
    (fun s hs => hz s (hsub hs)) hh he ht
  have hret : y₀ (P.elapsed y) = y := P.return_point hν h hy' (hb _ hy')
  exact (congrArg Prod.snd H).trans (congrArg u hret)

end tTable

theorem tAgree [FiniteDimensional ℝ Y] (hν : 0 < ν) (h : tOutward ν X R a)
    (hF : Coeff F (tZone ν R a)) (hu : Data u (tZone ν R a)) (hv : Data v (tZone ν R a))
    (h₁ : solves X F u (tZone ν R a)) (h₂ : solves X F v (tZone ν R a))
    (he : EqOn u v (tInner ν R a)) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ EqOn u v (tZone ν R b) := by
  obtain ⟨P⟩ := exists_tTable hν h hF
  refine ⟨P.width, P.pos, P.width_lt, fun y hy => ?_⟩
  have hp := P.base_box hν h hy (y := 0) (by simp)
  let y₀ := fun t => (P.path (t, P.basePt y, (0 : Y))).1
  have hy_sol := base_solution (P.ode _ hp)
  have hf := tTable.graph (open_tZone hν _ _) (Subset.refl _) hu h₁ hy_sol
  have hg := tTable.graph (open_tZone hν _ _) (Subset.refl _) hv h₂ hy_sol
  have ha : y₀ 0 ∈ tInner ν R a := by
    unfold y₀
    rw [P.initial _ hp]
    exact P.base_inner hν h hy
  have H := (coeff_tInvariant hν hF h).unique P.zero_time hf hg (Prod.ext rfl (he ha)) (P.valid hy)
  have hh : y₀ (P.elapsed y) = y := P.return_point hν h hy (y := 0) (by simp)
  have he' : u (y₀ (P.elapsed y)) = v (y₀ (P.elapsed y)) := congrArg Prod.snd H
  rwa [hh] at he'

theorem tBound (hν : 0 < ν) (P : tTable ν X F R a) (h : tOutward ν X R a)
    (hu : Data u (tInner ν R a)) :
    ∃ c : ℝ, 0 < c ∧ P.bounded (fun z => c • u z) := by
  have hlow_pos : 0 < R - 2 * P.width := by linarith [h.lower, P.small, P.pos]
  have hlow_lt : R - 2 * P.width < ν⁻¹ := by linarith [h.upper, h.pos, P.pos]
  have hi : tLevel ν (R - 2 * P.width) ⊆ tInner ν R a := by
    intro y hy
    exact ⟨by change R - a < RingOptics.level ν y; linarith [P.pos, P.small, hy.2],
      by change RingOptics.level ν y < R; linarith [P.pos, hy.2]⟩
  obtain ⟨C, hC⟩ := (compact_tLevel hν hlow_pos hlow_lt).exists_bound_of_continuousOn
    (hu.smooth.continuousOn.mono hi)
  refine ⟨(|C| + 1)⁻¹, by positivity, fun y hy => ?_⟩
  have hp := P.base_inner hν h hy
  have h₁ := hC _ (show zeroTime (P.basePt y) ∈ tLevel ν (R - 2 * P.width) from
    ⟨time_zero _, (zero_tLevel ν _).trans (P.base_level hν h hy)⟩)
  rw [zeroTime, hu.stable _ hp] at h₁
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (|C| + 1)⁻¹)]
  exact (inv_mul_le_iff₀ (by positivity : 0 < |C| + 1)).mpr (by linarith [le_abs_self C])

def tExtendsAcross (ν : ℝ) (X : VecField5) (F : Vec5 × Y → Y) (R a : ℝ) (u : Vec5 → Y) :=
  ∃ b : ℝ, 0 < b ∧ b < a ∧ ∃ v, Data v (tZone ν R b) ∧ solves X F v (tZone ν R b) ∧
    EqOn v u (tInner ν R b)

theorem tExtendHomogeneous [FiniteDimensional ℝ Y] (hν : 0 < ν) (h : tOutward ν X R a)
    (hF : Coeff F (tZone ν R a)) (hm : homogeneous F (tZone ν R a))
    (hu : Data u (tInner ν R a)) (hd : solves X F u (tInner ν R a)) :
    tExtendsAcross ν X F R a u := by
  obtain ⟨P⟩ := exists_tTable hν h hF
  obtain ⟨c, hc, hb⟩ := tBound hν P h hu
  have hv := hu.scale c
  have hd' := hd.scale (ToroidalSweep.band_open hν _ _) hu
    (fun _ hx => hm _ (tInner_subset h.pos hx)) c
  have H := P.shot_data hν h hv hb
  have H' := P.shot_solves hν h hv hb
  refine ⟨P.width, P.pos, P.width_lt, _, H.scale c⁻¹,
    H'.scale (open_tZone hν _ _) H (fun _ hx => hm _ (sub_tZone P.width_lt.le hx)) c⁻¹, ?_⟩
  intro y hy
  dsimp only
  rw [P.shot_agrees hν h hF hv hb hd' hy, inv_smul_smul₀ hc.ne']

theorem tLocallyConstant [FiniteDimensional ℝ Y] (hν : 0 < ν) (h : tOutward ν X R a)
    (hu : Data u (tZone ν R a)) (hd : ∀ y ∈ tZone ν R a, fderiv ℝ u y (X y) = 0)
    {c : Y} (he : ∀ y ∈ tInner ν R a, u y = c) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ ∀ y ∈ tZone ν R b, u y = c := by
  have hF : Coeff (fun _ : Vec5 × Y => (0 : Y)) (tZone ν R a) :=
    ⟨contDiffOn_const, fun _ _ _ _ => rfl⟩
  have hc : Data (fun _ => c) (tZone ν R a) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  exact tAgree hν h hF hu hc hd (fun _ _ => by simp) (fun _ hx => he _ hx)

theorem tExtendAffine [FiniteDimensional ℝ Y] (hν : 0 < ν) (h : tOutward ν X R a)
    (hF : Coeff F (tZone ν R a)) (hm : affineRhs F (tZone ν R a))
    (hu : Data u (tInner ν R a)) (hd : solves X F u (tInner ν R a)) :
    tExtendsAcross ν X F R a u := by
  have h₀ : Data (fun y => (u y, (1 : ℝ))) (tInner ν R a) :=
    ⟨hu.smooth.prodMk contDiffOn_const, fun _ hx t => Prod.ext (hu.stable _ hx t) rfl⟩
  obtain ⟨b, hb, ha, v₀, hv, hv', he⟩ := tExtendHomogeneous hν h hF.aug (aug_homogeneous hm) h₀
    (hd.aug (ToroidalSweep.band_open hν _ _) hu)
  have h₁ : Data (fun y => (v₀ y).1) (tZone ν R b) :=
    ⟨hv.smooth.fst, fun _ hx t => congrArg Prod.fst (hv.stable _ hx t)⟩
  have h₂ : Data (fun y => (v₀ y).2) (tZone ν R b) :=
    ⟨hv.smooth.snd, fun _ hx t => congrArg Prod.snd (hv.stable _ hx t)⟩
  have hdv {y} (hy : y ∈ tZone ν R b) :=
    ((hv.smooth.contDiffAt ((open_tZone hν _ _).mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  have hu₂ (y) (hy : y ∈ tZone ν R b) :
      fderiv ℝ (fun z => (v₀ z).2) y (X y) = 0 := by
    rw [(hdv hy).snd.fderiv, ContinuousLinearMap.comp_apply, hv' _ hy]
    rfl
  obtain ⟨c, hc, hc', hC⟩ := tLocallyConstant hν (h.restrict hb ha.le) h₂ hu₂ (c := 1)
    (fun _ hx => congrArg Prod.snd (he hx))
  refine ⟨c, hc, hc'.trans ha, _, h₁.restrict (sub_tZone hc'.le), ?_,
    fun y hy => congrArg Prod.fst (he (tInner_smaller hc'.le hy))⟩
  intro y hy
  have hy' := sub_tZone hc'.le hy
  rw [(hdv hy').fst.fderiv, ContinuousLinearMap.comp_apply, hv' _ hy']
  change F (y, (v₀ y).1) + ((v₀ y).2 - 1) • F (y, 0) = _
  rw [hC _ hy, sub_self, zero_smul, add_zero]

def tAdjusted (ν : ℝ) (L : VecField5) (F : Vec5 × Y → Y) (p : Vec5 × Y) : Y :=
  tSpeed ν L p.1 • F p

theorem tCoeffAdjust (hν : 0 < ν) (hF : Coeff F (tZone ν R a)) (d : tAffine ν m L R a) :
    Coeff (tAdjusted ν L F) (tZone ν R a) := by
  refine ⟨((tSpeed_smooth hν d).comp contDiffOn_fst (fun _ hx => hx.1)).smul hF.smooth, ?_⟩
  intro y hy t w
  simp only [tAdjusted, tSpeed_stationary hν d _ hy t, hF.stable y hy]

theorem tAdjustAffine (hm : affineRhs F U₀) (L : VecField5) :
    affineRhs (tAdjusted ν L F) U₀ := by
  intro y hy c w
  simp only [tAdjusted, hm _ hy, smul_add, smul_comm (tSpeed ν L y)]

theorem tSolvesAdjust (hd : solves L F u U₀) :
    solves (tUnit ν L) (tAdjusted ν L F) u U₀ := by
  intro y hy
  rw [tUnit, map_smul, hd y hy, tAdjusted]

theorem tSolvesRestore (hd : solves (tUnit ν L) (tAdjusted ν L F) u U₀)
    (d : tAffine ν m L R a) (hi : U₀ ⊆ tZone ν R a) : solves L F u U₀ := by
  intro y hy
  have hv := hd y hy
  rw [tUnit, map_smul, tAdjusted] at hv
  exact smul_right_injective Y (inv_ne_zero (d.outward _ (hi hy)).ne') hv

theorem tExtend [FiniteDimensional ℝ Y] (hν : 0 < ν) (d : tAffine ν m L R a)
    (hF : Coeff F (tZone ν R a)) (hm : affineRhs F (tZone ν R a))
    (hu : Data u (tInner ν R a)) (hd : solves L F u (tInner ν R a)) :
    tExtendsAcross ν L F R a u := by
  obtain ⟨b, hb, ha, v₀, hv, hv', he⟩ :=
    tExtendAffine hν (tNormalize hν d) (tCoeffAdjust hν hF d) (tAdjustAffine hm L)
      hu (tSolvesAdjust hd)
  exact ⟨b, hb, ha, v₀, hv, tSolvesRestore hv' d (sub_tZone ha.le), he⟩

theorem tCoincide [FiniteDimensional ℝ Y] (hν : 0 < ν) (d : tAffine ν m L R a)
    (hF : Coeff F (tZone ν R a)) (hu : Data u (tZone ν R a)) (hv : Data v (tZone ν R a))
    (h₁ : solves L F u (tZone ν R a)) (h₂ : solves L F v (tZone ν R a))
    (he : EqOn u v (tInner ν R a)) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ EqOn u v (tZone ν R b) :=
  tAgree hν (tNormalize hν d) (tCoeffAdjust hν hF d) hu hv
    (tSolvesAdjust h₁) (tSolvesAdjust h₂) he

end ToroidalTransport

section ToroidalGaugeConstruction
variable {ν R a l C : ℝ} {m A : Sym2Field5} {Z L : VecField5} {g : MetricField} {U : Set E}

theorem tExtendPair (hν : 0 < ν) (h : Patch m (tZone ν R a)) (ht : TimeInvariant (tZone ν R a) m)
    (d : tAffine ν m L R a) (hz : StationaryKilling m (tInner ν R a) Z) :
    ∃ b : ℝ, 0 < b ∧ b < a ∧ ∃ c B, Data c (tZone ν R b) ∧ Data B (tZone ν R b) ∧
      solves L (fun _ => (0 : ℝ)) c (tZone ν R b) ∧ solves L (rhs m L c) B (tZone ν R b) ∧
      EqOn c (value L (down m Z)) (tInner ν R b) ∧ EqOn B (down m Z) (tInner ν R b) := by
  have hi : tInner ν R a ⊆ tZone ν R a := tInner_subset d.pos
  have hp := TruthMines.Results.MyersPerryRigidity.Crossing.part h
    (ToroidalSweep.band_open hν _ _) hi
  have hl : Data L (tInner ν R a) := ⟨d.smooth.mono hi, fun _ hx => d.stable _ (hi hx)⟩
  have hb := data_down hp (ht.restrict hi) (Z := Z) ⟨hz.smooth, hz.stationary⟩
  have h₁ := solves_down hp hl.smooth hz.smooth hz.killing hb.smooth
  have h₂ : solves L (fun _ => (0 : ℝ)) (value L (down m Z)) (tInner ν R a) := by
    intro y hy
    have hc := conservation hp hy hl.smooth hb.smooth (d.geodesic _ (hi hy)) h₁
    change fderiv ℝ (value L (down m Z)) y (L y) = 0
    linarith
  obtain ⟨r, hr, hra, c, hc, hs, he⟩ := tExtend hν d zero_coeff zero_affine (data_value hl hb) h₂
  have dr := d.mono hr hra.le
  have hp' := TruthMines.Results.MyersPerryRigidity.Crossing.part h
    (open_tZone hν R r) (sub_tZone hra.le)
  have hf := coeff_rhs hp' (ht.restrict (sub_tZone hra.le)) (L := L) ⟨dr.smooth, dr.stable⟩ hc
  have hs' : solves L (rhs m L c) (down m Z) (tInner ν R r) := by
    intro y hy
    rw [replace_value (TruthMines.Results.MyersPerryRigidity.Crossing.part hp'
      (ToroidalSweep.band_open hν _ _) (tInner_subset hr)) he L hy]
    exact h₁ y (tInner_smaller hra.le hy)
  obtain ⟨b, hb', hbr, B, hB, hB', he'⟩ :=
    tExtend hν dr hf (affine_rhs _ _ _ _) (hb.restrict (tInner_smaller hra.le)) hs'
  exact ⟨b, hb', hbr.trans hra, c, B, hc.restrict (sub_tZone hbr.le), hB,
    fun _ hx => hs _ (sub_tZone hbr.le hx), hB',
    fun _ hx => he (tInner_smaller hbr.le hx), he'⟩

theorem tExtendField (hν : 0 < ν) (h : Patch m (tZone ν R a)) (ht : TimeInvariant (tZone ν R a) m)
    (d : tAffine ν m L R a) (hz : StationaryKilling m (tInner ν R a) Z) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧ ∃ Y, Data Y (tZone ν R r) ∧ EqOn Y Z (tInner ν R r) ∧
      ∀ x ∈ tZone ν R r, ∀ j, ∑ i, L x i * lieDerivMetric5 Y m x i j = 0 := by
  obtain ⟨b, hb, hba, c, B, hc, hB, hs, hB', he, he'⟩ := tExtendPair hν h ht d hz
  have db := d.mono hb hba.le
  have hp := TruthMines.Results.MyersPerryRigidity.Crossing.part h
    (open_tZone hν R b) (sub_tZone hba.le)
  have hv := data_value (L := L) ⟨db.smooth, db.stable⟩ hB
  have hv' : solves L (fun _ => (0 : ℝ)) (value L B) (tZone ν R b) := by
    intro y hy
    have hc' := conservation hp hy db.smooth hB.smooth (db.geodesic _ hy) hB'
    rw [hs _ hy, add_zero] at hc'
    exact hc'
  have heq : EqOn c (value L B) (tInner ν R b) := by
    intro y hy
    rw [he hy]
    simp only [value, he' hy]
  obtain ⟨r, hr, hrb, heq'⟩ := tCoincide hν db zero_coeff hc hv hs hv' heq
  have hi : tZone ν R r ⊆ tZone ν R b := sub_tZone hrb.le
  have hY := data_up hp (ht.restrict (sub_tZone hba.le)) hB
  refine ⟨r, hr, hrb.trans hba, up m B, hY.restrict hi, ?_,
    transverse (TruthMines.Results.MyersPerryRigidity.Crossing.part hp (open_tZone hν R r) hi)
      (db.smooth.mono hi) (hY.smooth.mono hi) (hB.smooth.mono hi)
      (fun _ hx => hB' _ (hi hx)) heq'⟩
  intro y hy
  have hy' := tInner_smaller hrb.le hy
  exact (congrArg (fun v => coords.symm ((m y)⁻¹ *ᵥ v)) (he' hy')).trans
    (up_down hp Z (tInner_subset hb hy'))

theorem tExtendForm (hν : 0 < ν) (h : Patch m (tZone ν R a)) (ht : TimeInvariant (tZone ν R a) m)
    (d : tAffine ν m L R a) (hz : Data Z (tZone ν R a)) (hk : IsKillingField5 Z m (tInner ν R a))
    (hd : ∀ x ∈ tZone ν R a, ∀ j, ∑ i, L x i * lieDerivMetric5 Z m x i j = 0) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧ ∃ A, Gauge m (tZone ν R r) Z L A ∧ TimeInvariant (tZone ν R r) A ∧
      ∀ x ∈ tInner ν R r, A x = 0 := by
  have hf := coeff_theta h ht (L := L) ⟨d.smooth, d.stable⟩ hz
  have h₀ : Data (fun _ => (0 : Array2)) (tInner ν R a) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨b, hb, hba, A₀, hA, hs, he⟩ := tExtend hν d hf (affine_theta _ _ _ _) h₀ (theta_zero hk L)
  have hf' := hf.restrict (sub_tZone hba.le)
  have hflip : EqOn A₀ (TruthMines.Results.MyersPerryRigidity.Crossing.flip A₀) (tInner ν R b) := by
    intro y hy
    funext i j
    simp [TruthMines.Results.MyersPerryRigidity.Crossing.flip, he hy]
  obtain ⟨r, hr, hrb, he'⟩ := tCoincide hν (d.mono hb hba.le) hf' hA (data_flip hA) hs
    (solves_flip (open_tZone hν _ _) hA hs) hflip
  have hi : tZone ν R r ⊆ tZone ν R b := sub_tZone hrb.le
  have hj : tZone ν R r ⊆ tZone ν R a := sub_tZone (hrb.trans hba).le
  refine ⟨r, hr, hrb.trans hba, TruthMines.Results.MyersPerryRigidity.Crossing.form A₀,
    ⟨open_tZone hν _ _, hz.smooth.mono hj, d.smooth.mono hj,
      fun i j => (smooth_ij hA i j).mono hi, ?_,
      fun _ hx => d.geodesic _ (hj hx), fun _ hx => hd _ (hj hx),
      fun _ hx => covariant_theta (open_tZone hν _ _) hA hs _ (hi hx)⟩, ?_, ?_⟩
  · intro y hy i j
    exact eq_neg_iff_add_eq_zero.mp (congrFun (congrFun (he' hy) i) j)
  · intro y hy t
    simp only [TruthMines.Results.MyersPerryRigidity.Crossing.form, hA.stable y (hi hy) t]
  · intro y hy
    rw [TruthMines.Results.MyersPerryRigidity.Crossing.form, he (tInner_smaller hrb.le hy)]
    rfl

theorem tConstruct (hν : 0 < ν) (h : Patch m (tZone ν R a)) (ht : TimeInvariant (tZone ν R a) m)
    (d : tAffine ν m L R a) (hz : StationaryKilling m (tInner ν R a) Z) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧ ∃ Y A, Gauge m (tZone ν R r) Y L A ∧
      stationaryOn Y (tZone ν R r) ∧ TimeInvariant (tZone ν R r) A ∧
      EqOn Y Z (tInner ν R r) ∧ ∀ x ∈ tInner ν R r, A x = 0 := by
  obtain ⟨b, hb, hba, Y, hY, he, hd⟩ := tExtendField hν h ht d hz
  have hi : tInner ν R b ⊆ tInner ν R a := tInner_smaller hba.le
  have hz' : StationaryKilling m (tInner ν R b) Z :=
    ⟨hz.smooth.mono hi, fun _ hx => hz.stationary _ (hi hx), fun _ hx => hz.killing _ (hi hx)⟩
  have hk : StationaryKilling m (tInner ν R b) Y :=
    ToroidalSweep.patching hν fun _ hx => ⟨R - b, R, Z, hx, hz', he⟩
  have hj : tZone ν R b ⊆ tZone ν R a := sub_tZone hba.le
  obtain ⟨r, hr, hrb, A, hA, hs, h₀⟩ := tExtendForm hν
    (TruthMines.Results.MyersPerryRigidity.Crossing.part h (open_tZone hν _ _) hj)
    (ht.restrict hj) (d.mono hb hba.le) hY hk.killing hd
  exact ⟨r, hr, hrb.trans hba, Y, A, hA, hY.stable.restrict (sub_tZone hrb.le), hs,
    fun _ hx => he (tInner_smaller hrb.le hx), h₀⟩

theorem tExtendBand (hν : 0 < ν) (h : StationaryVacuum ν g U)
    (hl : 1 < l) (hr : l < R) (hc : R < C) (hClim : C < ν⁻¹)
    (hs : ∀ y : Vec5, RingOptics.level ν y = R →
      strictScalarLevel (g ∘ coords) (RingOptics.level ν) y)
    (d : Gauge (g ∘ coords) (ToroidalSweep.band ν l C) Z L A)
    (hz : stationaryOn Z (ToroidalSweep.band ν l C))
    (ht : stationaryOn L (ToroidalSweep.band ν l C))
    (ha : TimeInvariant (ToroidalSweep.band ν l C) A)
    (hd : ∀ y ∈ ToroidalSweep.band ν l C, 0 < along L (RingOptics.level ν) y)
    (hk : IsKillingField5 Z (g ∘ coords) (ToroidalSweep.band ν l R))
    (hA : ∀ y ∈ ToroidalSweep.band ν l R, A y = 0) :
    ∃ p : ℝ, R < p ∧ p < ν⁻¹ ∧
      StationaryKilling (g ∘ coords) (ToroidalSweep.band ν l p) Z := by
  have hi : ToroidalSweep.band ν l C ⊆ coords ⁻¹' U :=
    fun _ hx => h.covers _ (hl.trans hx.1).le
  have hdom_band : ToroidalSweep.band ν l C ⊆ RingOptics.domain ν := by
    intro y hy
    exact (levelDomain_iff hν (coords y)).mpr ((validLevel_iff hν).mpr
      ⟨(zero_lt_one.trans (hl.trans hy.1)), hy.2.trans hClim⟩)
  have hw : ContDiffOn ℝ ∞ (RingOptics.level ν) (ToroidalSweep.band ν l C) :=
    (RingOptics.level_cd hν).mono hdom_band
  have hR₀ := zero_lt_one.trans (hl.trans hr)
  have hRlim := hc.trans hClim
  have hn := nonempty_tLevel hν hR₀ hRlim
  have hm : tLevel ν R ⊆ ToroidalSweep.band ν l C := fun _ hx =>
    ⟨hr.trans_eq hx.2.symm, hx.2.trans_lt hc⟩
  obtain ⟨γ, β, c, V, hg, hg', hb, hc', ho, hv, hv', hchoice⟩ :=
    RingGauge.scalar_regular_selection (h.patch d.openSet hi) hw
      (compact_tLevel hν hR₀ hRlim) hn hm (fun _ hx => hx.1) (fun _ hx => hs _ hx.2)
  obtain ⟨δ, hδ, hδ_lim, hK⟩ := tThicken hν hR₀ hRlim ho hv
  let K := tWindow ν R δ
  have hKV : K ⊆ V := fun y hy => hK y hy.1 hy.2
  have hKu := hKV.trans hv'
  let q := R - δ
  let p := min (R + δ / 2) C
  have hq : q < R := sub_lt_self _ hδ
  have hp : R < p := lt_min (lt_add_of_pos_right _ (half_pos hδ)) hc
  have hp' : p < R + δ :=
    (min_le_left _ _).trans_lt (add_lt_add_right (half_lt_self hδ) _)
  have hp_lim : p < ν⁻¹ := (min_le_right _ _).trans_lt hClim
  have hstrip : ∀ y ∈ strip (ToroidalSweep.band ν l C) (RingOptics.level ν) q (R + δ),
      y 0 = 0 → y ∈ K := by
    intro y hy h0
    exact ⟨h0, abs_le.mpr (by dsimp [q] at hy; constructor <;> linarith [hy.2.1, hy.2.2])⟩
  have hkl : ToroidalSweep.band ν l R ⊆ ToroidalSweep.band ν l C :=
    fun _ hx => ⟨hx.1, hx.2.trans hc⟩
  have H := RingGauge.regular_propagate h.toIK hi (h.timeInvariant hi) d
    (fun t _ hx => ToroidalSweep.band_translate hx t) hz ht ha hw
    (fun y _ t => RingOptics.level_translate ν t y)
    (compact_tWindow hν (by linarith) hδ_lim)
    (hn.mono (center_tWindow hδ.le)) hKu (hq.trans hp) hp' hstrip
    (fun y hy => hd y (hKu hy)) (ToroidalSweep.band_open hν l R) hkl
    (fun y hy hy' => ⟨(hKu hy).1, hy'.trans_lt hq⟩) hk hA hg.contDiffOn
    (fun y _ => hg' y) hb hc' (fun _ hx => hchoice _ (hKV hx))
  have hu : ToroidalSweep.band ν l p ⊆ ToroidalSweep.band ν l C :=
    fun _ hx => ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  refine ⟨p, hp, hp_lim, d.field.mono hu, fun _ hx => hz _ (hu hx), fun y hy => ?_⟩
  rcases lt_or_ge (RingOptics.level ν y) R with h₁ | h₁
  · exact hk _ ⟨hy.1, h₁⟩
  · exact H y ⟨hu hy, hq.trans_le h₁, hy.2⟩

/-- Regular continuation across every toroidal level `R ∈ (1, ν⁻¹)` for any
stationary vacuum metric satisfying `strictScalarLevel` on `RingOptics.level ν`. -/
theorem toroidal_canExtend (hν : 0 < ν) (h : StationaryVacuum ν g U)
    (hstrict : ∀ y : Vec5, 1 < RingOptics.level ν y → RingOptics.level ν y < ν⁻¹ →
      strictScalarLevel (g ∘ coords) (RingOptics.level ν) y) :
    ToroidalSweep.canExtend ν (g ∘ coords) := by
  intro R hR hlim Z hZ
  obtain ⟨L, _, d⟩ := exists_tAffine hν h hR hlim
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min d.pos (sub_pos.mpr hR))
  obtain ⟨hba, hbl⟩ := lt_min_iff.mp hb'
  have db := d.mono hb hba.le
  have hi : tInner ν R b ⊆ ToroidalSweep.band ν 1 R :=
    fun _ hx => ⟨lt_trans (by linarith : 1 < R - b) hx.1, hx.2⟩
  have hz' : StationaryKilling (g ∘ coords) (tInner ν R b) Z :=
    ⟨hZ.smooth.mono hi, fun _ hx => hZ.stationary _ (hi hx), fun _ hx => hZ.killing _ (hi hx)⟩
  have hj : tZone ν R b ⊆ coords ⁻¹' U :=
    fun _ hx => h.covers _ (db.inner.trans hx.1).le
  obtain ⟨r, hr, hrb, Y, A, hA, hY, hs, he, h₀⟩ :=
    tConstruct hν (h.patch (open_tZone hν _ _) hj) (h.timeInvariant hj) db hz'
  have dr := db.mono hr hrb.le
  have ha1 : 1 < R - r := dr.inner
  have haR : R - r < R := sub_lt_self _ hr
  have hRb : R < R + r := lt_add_of_pos_right _ hr
  have hi' : ToroidalSweep.band ν (R - r) R ⊆ ToroidalSweep.band ν 1 R :=
    fun _ hx => ⟨ha1.trans hx.1, hx.2⟩
  have hZ_sub : StationaryKilling (g ∘ coords) (ToroidalSweep.band ν (R - r) R) Z :=
    ⟨hZ.smooth.mono hi', fun _ hx => hZ.stationary _ (hi' hx), fun _ hx => hZ.killing _ (hi' hx)⟩
  have hY_sub : StationaryKilling (g ∘ coords) (ToroidalSweep.band ν (R - r) R) Y :=
    ToroidalSweep.patching hν fun _ hx => ⟨R - r, R, Z, hx, hZ_sub, he⟩
  obtain ⟨S, hRS, hSlim, hYp⟩ := tExtendBand hν h ha1 haR hRb dr.outer
    (fun y hy => hstrict y (by rwa [hy]) (by rwa [hy]))
    hA hY dr.stable hs dr.outward hY_sub.killing h₀
  obtain ⟨W, hW, heW⟩ := ToroidalSweep.join hν haR hZ hYp he
  exact ⟨S, hRS, hSlim, W, hW, heW⟩

end ToroidalGaugeConstruction

end TruthMines.Results.BlackRingRigidity.RingRegularShell
