/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.ToroidalSections
public import TruthMines.Results.BlackRingRigidity.LevelDerivatives
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! The genuine regular level product coordinates of the balanced black ring.
The tube radius and its center both change with the level; the two normalized
angular variables and the original time are held fixed. -/

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace TruthMines.Results.BlackRingRigidity.Toroidal

/-- Both angular coordinates are well defined below the ring axis. -/
def validLevel (ν b : ℝ) : Prop := 0 < b ∧ ν*b < 1

theorem validLevel_iff {ν b : ℝ} (hν : 0 < ν) :
    validLevel ν b ↔ 0 < b ∧ b < ν⁻¹ := by
  rw [validLevel, ← one_div, lt_div_iff₀ hν, mul_comm b ν]

/-- The normalized polar point of the meridional unit two-sphere. -/
def normalizedPolar (ν : ℝ) (x : E) : V3 :=
  WithLp.toLp 2 ![x 1 / radius (ν*rho ν x), x 2 / radius (ν*rho ν x),
      (Real.sqrt (u2 x)-center (ν*rho ν x))/radius (ν*rho ν x)]

/-- The normalized angular point of the ring unit circle. -/
def normalizedRing (x : E) : V2 :=
  WithLp.toLp 2 ![x 3 / Real.sqrt (u2 x), x 4 / Real.sqrt (u2 x)]

theorem normalizedPolar_mem {ν : ℝ} (hν : 0 < ν) (x : E)
    (hx : validLevel ν (rho ν x)) :
    normalizedPolar ν x ∈ Metric.sphere (0 : V3) 1 := by
  let r := radius (ν*rho ν x)
  let C := center (ν*rho ν x)
  let w := Real.sqrt (u2 x)
  have hr : 0 < r := radius_pos (mul_pos hν hx.1) hx.2
  have he : u1 x+(w-C)^2=r^2 := (rho_eq_iff hν hx.1 hx.2 x).mp rfl
  rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    norm_sq3, one_pow]
  change (x 1/r)^2+(x 2/r)^2+((w-C)/r)^2=1
  field_simp [hr.ne']
  simpa [u1] using he

theorem normalizedRing_mem {ν : ℝ} (hν : 0 < ν) (x : E)
    (hx : validLevel ν (rho ν x)) :
    normalizedRing x ∈ Metric.sphere (0 : V2) 1 := by
  let w := Real.sqrt (u2 x)
  have hu2 := (rho_lt_inv_iff hν x).mp ((validLevel_iff hν).mp hx).2
  have hw : 0 < w := Real.sqrt_pos_of_pos hu2
  have hw2 : w^2=u2 x := Real.sq_sqrt hu2.le
  rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    norm_sq2, one_pow]
  change (x 3/w)^2+(x 4/w)^2=1
  field_simp [hw.ne']
  simpa [u2] using hw2.symm

/-- Actual Cartesian chart of a level; its time coordinate is unrestricted. -/
def bandChart (ν b t : ℝ) (p : V3) (q : V2) : E :=
  ![t, radius (ν*b)*p 0, radius (ν*b)*p 1,
    (center (ν*b)+radius (ν*b)*p 2)*q 0,
    (center (ν*b)+radius (ν*b)*p 2)*q 1]

private theorem chart_cylindrical_pos {ν b : ℝ} (hν : 0 < ν) (hb : validLevel ν b)
    {p : V3} (hp : p ∈ Metric.sphere (0 : V3) 1) :
    0 < center (ν*b)+radius (ν*b)*p 2 := by
  have hp3 : ‖p‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hp
  have hs := norm_sq3 p
  rw [hp3, one_pow] at hs
  have h2 : |p 2| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    nlinarith only [hs, sq_nonneg (p 0), sq_nonneg (p 1)]
  have hr := radius_pos (mul_pos hν hb.1) hb.2
  have hrc := radius_lt_center (mul_pos hν hb.1) hb.2
  have hm := mul_le_mul_of_nonneg_left (show -1 ≤ p 2 by linarith [neg_abs_le (p 2)]) hr.le
  linarith

theorem bandChart_sqrt_u2 {ν b : ℝ} (hν : 0 < ν) (hb : validLevel ν b)
    (t : ℝ) {p : V3} {q : V2} (hp : p ∈ Metric.sphere (0 : V3) 1)
    (hq : q ∈ Metric.sphere (0 : V2) 1) :
    Real.sqrt (u2 (bandChart ν b t p q)) = center (ν*b)+radius (ν*b)*p 2 := by
  let w := center (ν*b)+radius (ν*b)*p 2
  have hw : 0 < w := chart_cylindrical_pos hν hb hp
  have hq2 : ‖q‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hq
  have hs := norm_sq2 q
  rw [hq2, one_pow] at hs
  have he : u2 (bandChart ν b t p q)=w^2 := by
    change (w*q 0)^2+(w*q 1)^2=w^2
    linear_combination -w^2*hs
  rw [he, Real.sqrt_sq_eq_abs, abs_of_pos hw]

theorem bandChart_level {ν b : ℝ} (hν : 0 < ν) (hb : validLevel ν b)
    (t : ℝ) {p : V3} {q : V2} (hp : p ∈ Metric.sphere (0 : V3) 1)
    (hq : q ∈ Metric.sphere (0 : V2) 1) :
    rho ν (bandChart ν b t p q)=b := by
  let r := radius (ν*b)
  let C := center (ν*b)
  have hp3 : ‖p‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hp
  have hs := norm_sq3 p
  rw [hp3, one_pow] at hs
  apply (rho_eq_iff hν hb.1 hb.2 _).mpr
  rw [bandChart_sqrt_u2 hν hb t hp hq]
  change (r*p 0)^2+(r*p 1)^2+(C+r*p 2-C)^2=r^2
  linear_combination -r^2*hs

@[simp] theorem bandChart_time (ν b t : ℝ) (p : V3) (q : V2) :
    bandChart ν b t p q 0=t := rfl

theorem bandChart_polar {ν b : ℝ} (hν : 0 < ν) (hb : validLevel ν b)
    (t : ℝ) {p : V3} {q : V2} (hp : p ∈ Metric.sphere (0 : V3) 1)
    (hq : q ∈ Metric.sphere (0 : V2) 1) :
    normalizedPolar ν (bandChart ν b t p q)=p := by
  have hr := radius_pos (mul_pos hν hb.1) hb.2
  have hρ := bandChart_level hν hb t hp hq
  have hw := bandChart_sqrt_u2 hν hb t hp hq
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · change radius (ν*b)*p 0/radius (ν*rho ν (bandChart ν b t p q))=p 0
    rw [hρ]
    field_simp [hr.ne']
  · change radius (ν*b)*p 1/radius (ν*rho ν (bandChart ν b t p q))=p 1
    rw [hρ]
    field_simp [hr.ne']
  · change (Real.sqrt (u2 (bandChart ν b t p q))-center (ν*rho ν (bandChart ν b t p q)))/
      radius (ν*rho ν (bandChart ν b t p q))=p 2
    rw [hρ, hw]
    field_simp [hr.ne']
    ring

theorem bandChart_ring {ν b : ℝ} (hν : 0 < ν) (hb : validLevel ν b)
    (t : ℝ) {p : V3} {q : V2} (hp : p ∈ Metric.sphere (0 : V3) 1)
    (hq : q ∈ Metric.sphere (0 : V2) 1) :
    normalizedRing (bandChart ν b t p q)=q := by
  let w := center (ν*b)+radius (ν*b)*p 2
  have hw : 0 < w := chart_cylindrical_pos hν hb hp
  have he : Real.sqrt (u2 (bandChart ν b t p q))=w :=
    bandChart_sqrt_u2 hν hb t hp hq
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · change w*q 0 / Real.sqrt (u2 (bandChart ν b t p q))=q 0
    rw [he]
    field_simp [hw.ne']
  · change w*q 1 / Real.sqrt (u2 (bandChart ν b t p q))=q 1
    rw [he]
    field_simp [hw.ne']

theorem bandChart_inverse {ν : ℝ} (hν : 0 < ν) (x : E) (hx : validLevel ν (rho ν x)) :
    bandChart ν (rho ν x) (x 0) (normalizedPolar ν x) (normalizedRing x)=x := by
  let r := radius (ν*rho ν x)
  let C := center (ν*rho ν x)
  let w := Real.sqrt (u2 x)
  have hr : 0 < r := radius_pos (mul_pos hν hx.1) hx.2
  have hw : 0 < w := Real.sqrt_pos_of_pos
    ((rho_lt_inv_iff hν x).mp ((validLevel_iff hν).mp hx).2)
  have he : C+r*((w-C)/r)=w := by
    field_simp [hr.ne']
    ring
  funext i
  fin_cases i
  · rfl
  · change r*(x 1/r)=x 1
    field_simp [hr.ne']
  · change r*(x 2/r)=x 2
    field_simp [hr.ne']
  · change (C+r*((w-C)/r))*(x 3/w)=x 3
    rw [he]
    field_simp [hw.ne']
  · change (C+r*((w-C)/r))*(x 4/w)=x 4
    rw [he]
    field_simp [hw.ne']

/-- Move a point to the specified level, preserving its normalized angles
and its original coordinate time. -/
def bandTransport (ν b : ℝ) (x : E) : E :=
  bandChart ν b (x 0) (normalizedPolar ν x) (normalizedRing x)

@[simp] theorem bandTransport_time (ν b : ℝ) (x : E) :
    bandTransport ν b x 0=x 0 := rfl

theorem bandTransport_level {ν b : ℝ} (hν : 0 < ν) (hb : validLevel ν b)
    (x : E) (hx : validLevel ν (rho ν x)) :
    rho ν (bandTransport ν b x)=b :=
  bandChart_level hν hb _ (normalizedPolar_mem hν x hx) (normalizedRing_mem hν x hx)

theorem bandTransport_identity {ν : ℝ} (hν : 0 < ν) (x : E)
    (hx : validLevel ν (rho ν x)) : bandTransport ν (rho ν x) x=x :=
  bandChart_inverse hν x hx

theorem bandTransport_polar {ν b : ℝ} (hν : 0 < ν) (hb : validLevel ν b)
    (x : E) (hx : validLevel ν (rho ν x)) :
    normalizedPolar ν (bandTransport ν b x)=normalizedPolar ν x :=
  bandChart_polar hν hb _ (normalizedPolar_mem hν x hx) (normalizedRing_mem hν x hx)

theorem bandTransport_ring {ν b : ℝ} (hν : 0 < ν) (hb : validLevel ν b)
    (x : E) (hx : validLevel ν (rho ν x)) :
    normalizedRing (bandTransport ν b x)=normalizedRing x :=
  bandChart_ring hν hb _ (normalizedPolar_mem hν x hx) (normalizedRing_mem hν x hx)

theorem bandTransport_compose {ν b c : ℝ} (hν : 0 < ν) (hb : validLevel ν b)
    (x : E) (hx : validLevel ν (rho ν x)) :
    bandTransport ν c (bandTransport ν b x)=bandTransport ν c x := by
  conv_lhs => rw [bandTransport]
  rw [bandTransport_time, bandTransport_polar hν hb x hx, bandTransport_ring hν hb x hx]
  rfl

@[simp] theorem normalizedPolar_shift (ν s : ℝ) (x : E) :
    normalizedPolar ν (shift s x)=normalizedPolar ν x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> (simp only [normalizedPolar, rho_shift, u2_shift]; simp [shift, e])

@[simp] theorem normalizedRing_shift (s : ℝ) (x : E) :
    normalizedRing (shift s x)=normalizedRing x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> (simp only [normalizedRing, u2_shift]; simp [shift, e])

theorem bandTransport_shift (ν b s : ℝ) (x : E) :
    bandTransport ν b (shift s x)=shift s (bandTransport ν b x) := by
  rw [bandTransport, normalizedPolar_shift, normalizedRing_shift]
  funext i
  fin_cases i <;> simp [bandChart, bandTransport, shift, e]

private theorem center_contDiffAt {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ContDiffAt ℝ ∞ center α := by
  have hd : 0 < 1-α^2 := by
    nlinarith [mul_pos (sub_pos.mpr hα1) (by linarith : 0<1+α)]
  have hpoly : ContDiffAt ℝ ∞ (fun x : ℝ => 1-x^2) α := by fun_prop
  exact contDiffAt_const.div ((Real.contDiffAt_sqrt hd.ne').comp α hpoly)
    (Real.sqrt_pos_of_pos hd).ne'

private theorem radius_contDiffAt {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ContDiffAt ℝ ∞ radius α := contDiffAt_id.mul (center_contDiffAt hα hα1)

theorem bandTransport_contDiffAt {ν b : ℝ} (hν : 0 < ν) (hb : validLevel ν b)
    (x : E) (hx : validLevel ν (rho ν x)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => bandTransport ν z.1 z.2) (b,x) := by
  let z₀ : ℝ × E := (b,x)
  have hreg : x ∈ ringRegular := (rho_pos_iff hν x).mp hx.1
  have hρ := (contDiffOn_rho hν x hreg).contDiffAt (ringRegular_open.mem_nhds hreg)
  have hβ : ContDiffAt ℝ ∞ (fun z : ℝ × E => ν*z.1) z₀ := by fun_prop
  have hα : ContDiffAt ℝ ∞ (fun z : ℝ × E => ν*rho ν z.2) z₀ :=
    contDiffAt_const.mul (hρ.comp z₀ contDiffAt_snd)
  have hC := (center_contDiffAt (mul_pos hν hx.1) hx.2).comp z₀ hα
  have hr := (radius_contDiffAt (mul_pos hν hx.1) hx.2).comp z₀ hα
  have hCb := (center_contDiffAt (mul_pos hν hb.1) hb.2).comp z₀ hβ
  have hrb := (radius_contDiffAt (mul_pos hν hb.1) hb.2).comp z₀ hβ
  have hr0 := (radius_pos (mul_pos hν hx.1) hx.2).ne'
  have hu := (rho_lt_inv_iff hν x).mp ((validLevel_iff hν).mp hx).2
  have hu2 : ContDiffAt ℝ ∞ (fun z : ℝ × E => u2 z.2) z₀ := by unfold u2; fun_prop
  have hw := (Real.contDiffAt_sqrt hu.ne').comp z₀ hu2
  have hw0 := (Real.sqrt_pos_of_pos hu).ne'
  have hcoord (i : I) : ContDiffAt ℝ ∞ (fun z : ℝ × E => z.2 i) z₀ := by fun_prop
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hcoord 0
  · exact hrb.mul ((hcoord 1).div hr hr0)
  · exact hrb.mul ((hcoord 2).div hr hr0)
  · exact (hCb.add (hrb.mul ((hw.sub hC).div hr hr0))).mul ((hcoord 3).div hw hw0)
  · exact (hCb.add (hrb.mul ((hw.sub hC).div hr hr0))).mul ((hcoord 4).div hw hw0)

/-- Smoothness on the joint open domain of target and source levels. -/
theorem bandTransport_contDiffOn {ν : ℝ} (hν : 0 < ν) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => bandTransport ν z.1 z.2)
      {z | validLevel ν z.1 ∧ validLevel ν (rho ν z.2)} :=
  fun z hz => (bandTransport_contDiffAt hν hz.1 z.2 hz.2).contDiffWithinAt

private theorem chart_continuousAt {ν b : ℝ} (hν : 0 < ν) (hb : validLevel ν b)
    (t : ℝ) (p : V3) (q : V2) :
    ContinuousAt (fun z : (ℝ × ℝ) × (V3 × V2) =>
      bandChart ν z.1.1 z.1.2 z.2.1 z.2.2) ((b,t),(p,q)) := by
  let z₀ : (ℝ × ℝ) × (V3 × V2) := ((b,t),(p,q))
  have hβ : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (V3 × V2) => ν*z.1.1) z₀ := by fun_prop
  have hC := ((center_contDiffAt (mul_pos hν hb.1) hb.2).comp z₀ hβ).continuousAt
  have hr := ((radius_contDiffAt (mul_pos hν hb.1) hb.2).comp z₀ hβ).continuousAt
  have hp (i : Fin 3) : ContinuousAt (fun z : (ℝ × ℝ) × (V3 × V2) => z.2.1 i) z₀ := by fun_prop
  have hq (i : Fin 2) : ContinuousAt (fun z : (ℝ × ℝ) × (V3 × V2) => z.2.2 i) z₀ := by fun_prop
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · change ContinuousAt (fun z : (ℝ × ℝ) × (V3 × V2) => z.1.2) z₀
    fun_prop
  · exact hr.mul (hp 0)
  · exact hr.mul (hp 1)
  · exact (hC.add (hr.mul (hp 2))).mul (hq 0)
  · exact (hC.add (hr.mul (hp 2))).mul (hq 1)

/-- Every nonempty open band below the ring axis is the continuous image
of an interval, the original time line, and the two unit spheres. -/
theorem band_pathConnected {ν a c : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (hac : a < c)
    (hc : c ≤ ν⁻¹) : IsPathConnected {x : E | a < rho ν x ∧ rho ν x < c} := by
  let D := (Ioo a c ×ˢ (univ : Set ℝ)) ×ˢ
    (Metric.sphere (0 : V3) 1 ×ˢ Metric.sphere (0 : V2) 1)
  let f : (ℝ × ℝ) × (V3 × V2) → E := fun z => bandChart ν z.1.1 z.1.2 z.2.1 z.2.2
  have hvalid {b : ℝ} (hb : b ∈ Ioo a c) : validLevel ν b :=
    (validLevel_iff hν).mpr ⟨ha.trans_lt hb.1,hb.2.trans_le hc⟩
  have himage : f '' D = {x : E | a < rho ν x ∧ rho ν x < c} := by
    ext x
    constructor
    · rintro ⟨⟨⟨b,t⟩,p,q⟩,hz,rfl⟩
      have hb : b ∈ Ioo a c := hz.1.1
      change a < rho ν (bandChart ν b t p q) ∧ rho ν (bandChart ν b t p q) < c
      rw [bandChart_level hν (hvalid hb) t hz.2.1 hz.2.2]
      exact hb
    · intro hx
      have hb : rho ν x ∈ Ioo a c := hx
      have hρ := hvalid hb
      refine ⟨((rho ν x,x 0),(normalizedPolar ν x,normalizedRing x)),?_ ,?_⟩
      · exact ⟨⟨hb,mem_univ _⟩,normalizedPolar_mem hν x hρ,normalizedRing_mem hν x hρ⟩
      · exact bandChart_inverse hν x hρ
  have hI : IsPathConnected (Ioo a c) := (convex_Ioo a c).isPathConnected (nonempty_Ioo.mpr hac)
  have h3 : IsPathConnected (Metric.sphere (0 : V3) 1) :=
    isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp [V3]) _ zero_le_one
  have h2 : IsPathConnected (Metric.sphere (0 : V2) 1) :=
    isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp [V2]) _ zero_le_one
  have hD : IsPathConnected D := (hI.prod isPathConnected_univ).prod (h3.prod h2)
  rw [← himage]
  exact hD.image' (fun z hz => (chart_continuousAt hν (hvalid hz.1.1) z.1.2 z.2.1 z.2.2).continuousWithinAt)

theorem offAxis_exterior_pathConnected {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    IsPathConnected (exterior ν \ ringAxis) := by
  have he : exterior ν \ ringAxis = {x : E | 1 < rho ν x ∧ rho ν x < ν⁻¹} := by
    ext x
    change (1 < rho ν x ∧ x ∉ ringAxis) ↔ (1 < rho ν x ∧ rho ν x < ν⁻¹)
    rw [rho_below_axis_iff hν]
  rw [he]
  exact band_pathConnected hν zero_le_one ((one_lt_inv₀ hν).mpr hν1) le_rfl

/-- The full exterior has no extra component hidden on the ring axis. -/
theorem exterior_subset_closure_offAxis {ν : ℝ} (hν : 0 < ν) :
    exterior ν ⊆ closure (exterior ν \ ringAxis) := by
  intro x hx
  by_cases ha : x ∈ ringAxis
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    let f : ℝ → E := fun t => x+t • e 3
    have hf : Continuous f := by dsimp [f]; fun_prop
    have h0 : f 0=x := by simp [f]
    have hopen : IsOpen (f ⁻¹' (exterior ν ∩ Metric.ball x ε)) :=
      ((open_exterior hν).inter Metric.isOpen_ball).preimage hf
    have hmem : (0 : ℝ) ∈ f ⁻¹' (exterior ν ∩ Metric.ball x ε) := by
      change f 0 ∈ exterior ν ∩ Metric.ball x ε
      rw [h0]
      exact ⟨hx,Metric.mem_ball_self hε⟩
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hopen 0 hmem
    have ht : δ/2 ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hft : f (δ/2) ∈ exterior ν ∩ Metric.ball x ε := hsub ht
    have h3 : x 3=0 := ha.1
    have hnot : f (δ/2) ∉ ringAxis := by
      intro h
      have h3' : f (δ/2) 3=0 := h.1
      simp [f,e,h3] at h3'
      linarith
    exact ⟨f (δ/2),⟨hft.1,hnot⟩,by
      rw [dist_comm]
      exact hft.2⟩
  · exact subset_closure ⟨hx,ha⟩

theorem exterior_connected {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    IsConnected (exterior ν) :=
  (offAxis_exterior_pathConnected hν hν1).isConnected.subset_closure
    sdiff_subset (exterior_subset_closure_offAxis hν)

/-- The actual outward level curve through each horizon point. -/
def horizonLevelCurve (ν : ℝ) (x : E) (t : ℝ) : E := bandTransport ν (1+t) x

theorem horizonLevelCurve_zero {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (x : E) (hx : rho ν x=1) : horizonLevelCurve ν x 0=x := by
  have hv : validLevel ν (rho ν x) := by rw [hx]; exact ⟨zero_lt_one, by simpa using hν1⟩
  simpa [horizonLevelCurve, hx] using bandTransport_identity hν x hv

theorem horizonLevelCurve_level {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (x : E) (hx : rho ν x=1) {t : ℝ} (ht₁ : -1 < t) (ht₂ : t < ν⁻¹-1) :
    rho ν (horizonLevelCurve ν x t)=1+t := by
  have hv : validLevel ν (rho ν x) := by rw [hx]; exact ⟨zero_lt_one, by simpa using hν1⟩
  exact bandTransport_level hν ((validLevel_iff hν).mpr ⟨by linarith,by linarith⟩) x hv

theorem horizonLevelCurve_contDiffAt {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (x : E) (hx : rho ν x=1) : ContDiffAt ℝ ∞ (horizonLevelCurve ν x) 0 := by
  have h1 : validLevel ν 1 := ⟨zero_lt_one,by simpa using hν1⟩
  have hv : validLevel ν (rho ν x) := by rw [hx]; exact h1
  have hcurve : ContDiffAt ℝ ∞ (fun t : ℝ => (1+t,x)) 0 := by fun_prop
  have htr : ContDiffAt ℝ ∞ (fun z : ℝ × E => bandTransport ν z.1 z.2) ((1:ℝ)+0,x) := by
    simpa using bandTransport_contDiffAt hν h1 x hv
  change ContDiffAt ℝ ∞ ((fun z : ℝ × E => bandTransport ν z.1 z.2) ∘
    (fun t : ℝ => (1+t,x))) 0
  exact htr.comp 0 hcurve

theorem horizonLevelCurve_outward {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (x : E) (hx : rho ν x=1) {t : ℝ} (ht : 0 < t) (ht₂ : t < ν⁻¹-1) :
    horizonLevelCurve ν x t ∈ exterior ν := by
  change 1 < rho ν (horizonLevelCurve ν x t)
  rw [horizonLevelCurve_level hν hν1 x hx (by linarith) ht₂]
  linarith

theorem horizonLevelCurve_derivative {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (x : E) (hx : rho ν x=1) :
    HasDerivAt (fun t => rho ν (horizonLevelCurve ν x t)) 1 0 := by
  have hne : Ioo (-1:ℝ) (ν⁻¹-1) ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num)
    (by linarith [(one_lt_inv₀ hν).mpr hν1])
  have he : (fun t : ℝ => rho ν (horizonLevelCurve ν x t)) =ᶠ[𝓝 0] (fun t => 1+t) := by
    filter_upwards [hne] with t ht
    exact horizonLevelCurve_level hν hν1 x hx ht.1 ht.2
  exact ((hasDerivAt_id (0:ℝ)).const_add 1).congr_of_eventuallyEq he

end TruthMines.Results.BlackRingRigidity.Toroidal
