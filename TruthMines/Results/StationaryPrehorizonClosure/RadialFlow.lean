module

public import TruthMines.Results.StationaryPrehorizonClosure.StationaryFrame
public import TruthMines.Core.Analysis.ODE.SmoothFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Radial parametrization by horizontal lifts

The independent variables are the center and the two-dimensional
displacement. The only ODE unknown is the third spatial coordinate.
We use a single fixed short flow time, rescaling the velocity instead
of varying that time with the length of the displacement.
-/

open Metric TruthMines.Core.Analysis.ODE

abbrev Plane := ℝ × ℝ
abbrev Params := Vec4 × Plane
abbrev Height := Params → ℝ

def pt (q : Vec4) (w : Plane) (z : ℝ) : Vec4 :=
  mkVec4 (q 0) (q 1 + w.1) (q 2 + w.2) z

theorem pt_zero (q : Vec4) : pt q 0 (q 3) = q := by
  ext i
  fin_cases i <;> simp [pt, mkVec4]

def diskPoint (Z : Height) (s : Params) : Vec4 := pt s.1 s.2 (Z s)

def heightAt (Z : Height) (q : Vec4) (w : Plane) := Z (q,w)

def horizontalGraph (a b : Vec4 → ℝ) (q : Vec4) (f : Plane → ℝ) : Prop :=
  f 0 = q 3 ∧ ∀ᶠ w in 𝓝 (0 : Plane),
    DifferentiableAt ℝ f w ∧
    ∀ u : Plane, fderiv ℝ f w u =
      u.1 * a (pt q w (f w)) + u.2 * b (pt q w (f w))

structure IsLift (a b : Vec4 → ℝ) (p : Vec4) (Z : Height) : Prop where
  smooth : ∀ᶠ s in 𝓝 (p, (0 : Plane)), ContDiffAt ℝ ∞ Z s
  initial : ∀ᶠ q in 𝓝 p, Z (q, 0) = q 3
  radial : ∀ᶠ s in 𝓝 (p, (0 : Plane)),
    fderiv ℝ (heightAt Z s.1) s.2 s.2 =
      s.2.1 * a (diskPoint Z s) + s.2.2 * b (diskPoint Z s)
  agrees : ∀ᶠ q in 𝓝 p, ∀ f : Plane → ℝ, horizontalGraph a b q f →
    heightAt Z q =ᶠ[𝓝 0] f

namespace Lift

def evalPt (z : ℝ × ℝ × Params) := pt z.2.2.1 (z.1 • z.2.2.2) z.2.1

def velocity (a b : Vec4 → ℝ) (z : ℝ × ℝ × Params) :=
  z.2.2.2.1 * a (evalPt z) + z.2.2.2.2 * b (evalPt z)

theorem evalPt_smooth : ContDiff ℝ ∞ evalPt := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [evalPt, pt, mkVec4] <;> fun_prop

theorem velocity_smooth {V : Set Vec4} {a b : Vec4 → ℝ}
    (ha : ContDiffOn ℝ ∞ a V) (hb : ContDiffOn ℝ ∞ b V) :
    ContDiffOn ℝ ∞ (velocity a b) (evalPt ⁻¹' V) := by
  have ha' := ha.comp (s := evalPt ⁻¹' V) evalPt_smooth.contDiffOn (fun _ h => h)
  have hb' := hb.comp (s := evalPt ⁻¹' V) evalPt_smooth.contDiffOn (fun _ h => h)
  unfold velocity
  exact (contDiff_snd.snd.snd.fst.contDiffOn.mul ha').add
    (contDiff_snd.snd.snd.snd.contDiffOn.mul hb')

variable {a b : Vec4 → ℝ} {V : Set Vec4} {p : Vec4}
variable (Φ : LocalFlow (velocity a b) (evalPt ⁻¹' V) 0 (p 3) (p,(0 : Plane)))

def step := Φ.timeRadius / 4

def direction (s : Params) : Params := (s.1, (step Φ)⁻¹ • s.2)

def Z (s : Params) := Φ.flow (step Φ) 0 (s.1 3) (direction Φ s)

def ok (s : Params) :=
  s.1 3 ∈ ball (p 3) Φ.xRadius ∧
    direction Φ s ∈ ball (p, (0 : Plane)) Φ.pRadius

def times := Ioo (0 - Φ.timeRadius) (0 + Φ.timeRadius)

theorem step_pos : 0 < step Φ := div_pos Φ.timeRadius_pos (by norm_num)

theorem zero_mem : (0 : ℝ) ∈ times Φ := by
  have := Φ.timeRadius_pos
  constructor <;> linarith

theorem step_mem : step Φ ∈ times Φ := by
  have := Φ.timeRadius_pos
  unfold step
  constructor <;> linarith

theorem ok_near : ∀ᶠ s in 𝓝 (p, (0 : Plane)), ok Φ s := by
  have hx : Continuous (fun s : Params => s.1 3) := by fun_prop
  have hd : Continuous (direction Φ) := by unfold direction; fun_prop
  have he : direction Φ (p,0) = (p,0) := by simp [direction]
  exact Filter.Eventually.and (hx.continuousAt.eventually (ball_mem_nhds _ Φ.xRadius_pos))
    (hd.continuousAt.eventually (by rw [he]; exact ball_mem_nhds _ Φ.pRadius_pos))

theorem Z_smooth (hV : IsOpen V) (ha : ContDiffOn ℝ ∞ a V) (hb : ContDiffOn ℝ ∞ b V)
    {s : Params} (hs : ok Φ s) : ContDiffAt ℝ ∞ (Z Φ) s := by
  have hv := velocity_smooth ha hb
  have hU := hV.preimage evalPt_smooth.continuous
  have hflow := Φ.contDiffOn_flow (by simp : (1 : ℕ∞ω) ≤ ∞) le_rfl hU hv
  let Y : Params → ℝ × ℝ × ℝ × Params := fun y =>
    (step Φ, 0, y.1 3, direction Φ y)
  have hY : ContDiff ℝ ∞ Y := by unfold Y direction; fun_prop
  have hm : Y s ∈ times Φ ×ˢ times Φ ×ˢ ball (p 3) Φ.xRadius ×ˢ ball (p, (0 : Plane)) Φ.pRadius :=
    ⟨step_mem Φ, zero_mem Φ, hs.1, hs.2⟩
  exact (hflow.contDiffAt ((isOpen_Ioo.prod (isOpen_Ioo.prod
    (isOpen_ball.prod isOpen_ball))).mem_nhds hm)).comp s hY.contDiffAt


/-- Evaluate the solution at a varying time by changing just its velocity.
The parameter interval includes zero and an open neighborhood of one. -/
theorem rescale (hV : IsOpen V) (ha : ContDiffOn ℝ ∞ a V)
    (hb : ContDiffOn ℝ ∞ b V) {q : Vec4} {w : Plane} (hs : ok Φ (q,w))
    {r : ℝ} (hr : r ∈ Ioo (-2 : ℝ) 2) (hrw : ok Φ (q,r • w)) :
    Z Φ (q,r • w) = Φ.flow (r * step Φ) 0 (q 3) (direction Φ (q,w)) := by
  let γ := fun t => Φ.flow (r * t) 0 (q 3) (direction Φ (q,w))
  let dom := Ioo (-(2 * step Φ)) (2 * step Φ)
  have hp := step_pos Φ
  have ht : step Φ ∈ dom := by constructor <;> linarith
  have hzero : (0 : ℝ) ∈ dom := by constructor <;> linarith
  have hsub : dom ⊆ times Φ := by
    intro t ht
    have hD := Φ.timeRadius_pos
    obtain ⟨hl, hu⟩ := ht
    unfold step at hl hu
    constructor <;> linarith
  have hsol : ∀ t ∈ dom, HasDerivAt γ
      (velocity a b (t, γ t, direction Φ (q,r • w))) t ∧
      (t, γ t, direction Φ (q,r • w)) ∈ evalPt ⁻¹' V := by
    intro t htm
    have hh : r * t ∈ times Φ := by
      have htr : |t| < 2 * step Φ := abs_lt.mpr htm
      have hre : |r| < 2 := abs_lt.mpr hr
      have hrt : |r * t| < 2 * (2 * step Φ) := by
        rw [abs_mul]
        exact mul_lt_mul' hre.le htr (abs_nonneg _) (by norm_num)
      have hrt' := abs_lt.mp hrt
      unfold step at hrt'
      constructor <;> linarith [hrt'.1, hrt'.2]
    have he : evalPt (t, γ t, direction Φ (q,r • w)) =
        evalPt (r * t, γ t, direction Φ (q,w)) := by
      simp only [evalPt, direction, smul_smul]
      congr 1
      module
    have hv := Φ.hasDerivAt_flow hh (zero_mem Φ) hs.1 hs.2
    have hc := hv.comp t ((hasDerivAt_id' t).const_mul r)
    constructor
    · have hg : HasDerivAt γ
          (velocity a b (r*t, γ t, direction Φ (q,w)) * (r*1)) t := hc
      refine hg.congr_deriv ?_
      unfold velocity
      rw [he]
      simp only [direction, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · rw [mem_preimage, he]
      exact Φ.mem_domain hh (zero_mem Φ) hs.1 hs.2
  have hi : γ 0 = q 3 := by
    dsimp [γ]
    rw [mul_zero]
    exact Φ.flow_init (zero_mem Φ) hs.1 hs.2
  exact (Φ.eqOn_of_hasDerivAt (hV.preimage evalPt_smooth.continuous)
    ((velocity_smooth ha hb).of_le (by simp)) hsub hzero hrw.1 hrw.2 hsol hi ht).symm

theorem initial (hV : IsOpen V) (ha : ContDiffOn ℝ ∞ a V)
    (hb : ContDiffOn ℝ ∞ b V) {q : Vec4} (hq : ok Φ (q,0)) :
    Z Φ (q,0) = q 3 := by
  have he := rescale Φ hV ha hb hq (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by
    constructor <;> norm_num) (by simpa using hq)
  rw [zero_smul, zero_mul] at he
  exact he.trans (Φ.flow_init (zero_mem Φ) hq.1 hq.2)

theorem radial (hV : IsOpen V) (ha : ContDiffOn ℝ ∞ a V)
    (hb : ContDiffOn ℝ ∞ b V) {q : Vec4} {w : Plane} (hs : ok Φ (q,w)) :
    fderiv ℝ (heightAt (Z Φ) q) w w =
      w.1 * a (diskPoint (Z Φ) (q,w)) + w.2 * b (diskPoint (Z Φ) (q,w)) := by
  have he : (fun r : ℝ => Z Φ (q, r • w)) =ᶠ[𝓝 1]
      (fun r => Φ.flow (r * step Φ) 0 (q 3) (direction Φ (q,w))) := by
    have hD : Continuous (fun r : ℝ => direction Φ (q,r • w)) := by
      unfold direction
      fun_prop
    have hm : direction Φ (q,(1 : ℝ) • w) ∈ ball (p, (0 : Plane)) Φ.pRadius := by
      simpa using hs.2
    filter_upwards [Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 1) (by norm_num : (1:ℝ) < 2),
      hD.continuousAt.eventually (isOpen_ball.mem_nhds hm)] with r hr hdr
    exact rescale Φ hV ha hb hs hr ⟨hs.1, hdr⟩
  have hf : DifferentiableAt ℝ (heightAt (Z Φ) q) w :=
    ((Z_smooth Φ hV ha hb hs).comp w (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)
  have hw : HasDerivAt (fun r : ℝ => r • w) w 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const w
  have hf' := hf.hasFDerivAt
  have ha1 : HasDerivAt (fun r : ℝ => Z Φ (q, r • w))
      (fderiv ℝ (heightAt (Z Φ) q) w w) 1 := by
    have hd : HasFDerivAt (heightAt (Z Φ) q) (fderiv ℝ (heightAt (Z Φ) q) w) ((1:ℝ) • w) :=
      by simpa using hf'
    exact hd.comp_hasDerivAt (1 : ℝ) hw
  have hm : (1:ℝ) * step Φ ∈ times Φ := by simpa using step_mem Φ
  have hc := (Φ.hasDerivAt_flow hm (zero_mem Φ) hs.1 hs.2).comp (1 : ℝ)
    ((hasDerivAt_id' (1 : ℝ)).mul_const (step Φ))
  have hb1 := (ha1.congr_of_eventuallyEq he.symm).unique hc
  simp only [one_mul] at hb1
  have hpt : evalPt (step Φ, Φ.flow (step Φ) 0 (q 3) (direction Φ (q,w)),
      direction Φ (q,w)) = diskPoint (Z Φ) (q,w) := by
    simp [evalPt, diskPoint, Z, direction, smul_inv_smul₀ (step_pos Φ).ne']
  rw [hb1]
  unfold velocity
  rw [hpt]
  simp only [direction, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have := step_pos Φ
  field_simp


theorem agrees (hV : IsOpen V) (ha : ContDiffOn ℝ ∞ a V)
    (hb : ContDiffOn ℝ ∞ b V) {q : Vec4} (hq : q ∈ V) (hq' : ok Φ (q,0))
    {f : Plane → ℝ} (hf : horizontalGraph a b q f) :
    heightAt (Z Φ) q =ᶠ[𝓝 0] f := by
  obtain ⟨h0, hf⟩ := hf
  let R : ℝ := Φ.timeRadius
  let speed : Plane → Plane := fun w => (step Φ)⁻¹ • w
  have hc : ContinuousAt (fun w => pt q w (f w)) 0 := by
    have hc' := hf.self_of_nhds.1.continuousAt
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [pt, mkVec4] <;> fun_prop
  have hmem : ∀ᶠ w in 𝓝 (0 : Plane), pt q w (f w) ∈ V :=
    hc.eventually (hV.mem_nhds (by simpa only [h0, pt_zero] using hq))
  let good : Plane → Prop := fun w =>
    pt q w (f w) ∈ V ∧ DifferentiableAt ℝ f w ∧
      ∀ u : Plane, fderiv ℝ f w u =
        u.1 * a (pt q w (f w)) + u.2 * b (pt q w (f w))
  have he : ∀ᶠ w in 𝓝 (0 : Plane), good w := hmem.and hf
  have hall : ∀ᶠ w in 𝓝 (0 : Plane), ∀ t ∈ Icc (-R) R, good (t • speed w) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hm : Continuous (fun z : Plane × ℝ => z.2 • speed z.1) := by unfold speed; fun_prop
    apply hm.continuousAt.eventually
    simpa [speed] using he
  have hd : Continuous (fun w : Plane => direction Φ (q,w)) := by
    unfold direction
    fun_prop
  filter_upwards [hall, hd.continuousAt.eventually (isOpen_ball.mem_nhds hq'.2)] with w hw hdir
  let γ := fun t : ℝ => f (t • speed w)
  have hs : ∀ t ∈ times Φ, HasDerivAt γ
      (velocity a b (t, γ t, direction Φ (q,w))) t ∧
      (t,γ t,direction Φ (q,w)) ∈ evalPt ⁻¹' V := by
    intro t ht
    have ht' : t ∈ Icc (-R) R := by
      simpa [R] using Ioo_subset_Icc_self ht
    obtain ⟨hm, hd', hdf⟩ := hw t ht'
    have hdv : HasDerivAt (fun s : ℝ => s • speed w) (speed w) t := by
      simpa using (hasDerivAt_id' t).smul_const (speed w)
    exact ⟨(hd'.hasFDerivAt.comp_hasDerivAt t hdv).congr_deriv (hdf _), hm⟩
  have hi : γ 0 = q 3 := by simp only [γ, zero_smul, h0]
  have hr := Φ.eqOn_of_hasDerivAt (hV.preimage evalPt_smooth.continuous)
    ((velocity_smooth ha hb).of_le (by simp)) (Subset.rfl : times Φ ⊆ times Φ)
    (zero_mem Φ) hq'.1 hdir hs hi (step_mem Φ)
  have heq : γ (step Φ) = f w := by
    simp [γ, speed, smul_inv_smul₀ (step_pos Φ).ne']
  exact hr.symm.trans heq

end Lift

open Lift

theorem exists_lift {a b : Vec4 → ℝ} {V : Set Vec4} {p : Vec4}
    (hV : IsOpen V) (ha : ContDiffOn ℝ ∞ a V)
    (hb : ContDiffOn ℝ ∞ b V) (hp : p ∈ V) :
    ∃ Z : Height, IsLift a b p Z := by
  have hm : ((0:ℝ), p 3, p, (0 : Plane)) ∈ evalPt ⁻¹' V := by
    simpa [evalPt, pt_zero] using hp
  obtain ⟨Φ, _, _⟩ := exists_localFlow (hV.preimage evalPt_smooth.continuous)
    ((velocity_smooth ha hb).of_le (by simp)) hm
  have hn : ∀ᶠ q in 𝓝 p, ok Φ (q,0) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (ok_near Φ)
  refine ⟨Z Φ, ?_, ?_, ?_, ?_⟩
  · exact (ok_near Φ).mono fun _ hs => Z_smooth Φ hV ha hb hs
  · exact hn.mono fun _ hq => initial Φ hV ha hb hq
  · exact (ok_near Φ).mono fun _ hs => radial Φ hV ha hb hs
  · filter_upwards [hn, hV.eventually_mem hp] with q hq hq' using
      fun _ hf => agrees Φ hV ha hb hq' hq hf

end TruthMines.Results.StationaryPrehorizonClosure
