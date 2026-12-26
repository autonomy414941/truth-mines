module

public import TruthMines.Results.WeakNullPatchEnergy.Momentum
public import TruthMines.Results.WeakNullPatchEnergy.Localize
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A bounded integrating factor for the observer estimate -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {Y : Chart} {p : Event} {C K G : ℝ} {h : ℝ → ℝ}

def prim (h : ℝ → ℝ) (v : ℝ) := ∫ s in (-1 : ℝ)..v, h s

lemma prim_cont (hi : IntegrableOn h (Ico (-1) 0)) :
    ContinuousOn (prim h) (Icc (-1) 0) := by
  have hi' := (integrableOn_Icc_iff_integrableOn_Ico (by finiteness)).mpr hi
  rw [← uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hi' ⊢
  exact intervalIntegral.continuousOn_primitive_interval hi'

lemma prim_deriv (hc : ContinuousOn h (Ico (-1) 0)) {v : ℝ}
    (hv : v ∈ Ioo (-1 : ℝ) 0) : HasDerivAt (prim h) (h v) v := by
  have hsub : Icc (-1) v ⊆ Ico (-1) 0 := fun _ hz => ⟨hz.1, hz.2.trans_lt hv.2⟩
  have hi := (hc.mono hsub).integrableOn_compact (μ := volume) isCompact_Icc
  rw [← uIcc_of_le hv.1.le] at hi
  have hc' := hc.mono Ioo_subset_Ico_self
  exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (hc'.stronglyMeasurableAtFilter isOpen_Ioo v hv)
    (hc'.continuousAt (isOpen_Ioo.mem_nhds hv))

lemma prim_smooth (hc : ContinuousOn h (Ico (-1) 0)) {v : ℝ}
    (hv : v ∈ Ioo (-1 : ℝ) 0) : ContDiffAt ℝ 1 (prim h) v := by
  apply ContDiffOn.contDiffAt (s := Ioo (-1) 0) _ (isOpen_Ioo.mem_nhds hv)
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  refine ⟨fun z hz => (prim_deriv hc hz).differentiableAt.differentiableWithinAt,
    (hc.mono Ioo_subset_Ico_self).congr ?_⟩
  intro z hz
  exact (prim_deriv hc hz).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn z hz)

def damping (C : ℝ) (h : ℝ → ℝ) (p : Event) :=
  Real.exp (-(loss C + 3*C) * (p.2.2 + prim h p.1))

lemma damping_smooth (hc : ContinuousOn h (Ico (-1) 0))
    (hv : p.1 ∈ Ioo (-1 : ℝ) 0) : ContDiffAt ℝ 1 (damping C h) p := by
  have h0 : ContDiffAt ℝ 1 (fun z : Event => prim h z.1) p :=
    (prim_smooth hc hv).comp p contDiffAt_fst
  exact (contDiffAt_const.mul (contDiffAt_snd.snd.add h0)).exp

lemma damping_deriv (hc : ContinuousOn h (Ico (-1) 0))
    (hv : p.1 ∈ Ioo (-1 : ℝ) 0) (V : Event) :
    fderiv ℝ (damping C h) p V =
      damping C h p * (-(loss C + 3*C) * (V.2.2 + h p.1 * V.1)) := by
  have hp := (prim_deriv hc hv).comp_hasFDerivAt (f := Prod.fst) p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hu := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd
  exact DFunLike.congr_fun (((hu.fun_add hp).const_mul (-(loss C + 3*C))).exp.fderiv) V

lemma damping_bounds (C : ℝ) (hi : IntegrableOn h (Ico (-1) 0)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ p ∈ slab, a ≤ damping C h p ∧ damping C h p ≤ b := by
  have hp : ContinuousOn (fun z : Event => prim h z.1) capped :=
    (prim_cont hi).comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hc : ContinuousOn (damping C h) capped :=
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := -(loss C + 3*C))).mul (continuous_snd.snd.continuousOn.add hp))
  obtain ⟨x, hx, hmin⟩ := capped_compact.exists_isMinOn ⟨_, capped_zero⟩ hc
  obtain ⟨y, hy, hmax⟩ := capped_compact.exists_isMaxOn ⟨_, capped_zero⟩ hc
  exact ⟨damping C h x, damping C h y, Real.exp_pos _, Real.exp_pos _,
    fun z hz => ⟨hmin (slab_capped hz), hmax (slab_capped hz)⟩⟩

def weighted (g : Optical) (Y : Chart) (C : ℝ) (h : ℝ → ℝ) (p : Event) :=
  damping C h p * speed g Y p

lemma weighted_upper (hY : Attached Y) (hp : p ∈ slab) (hv : -1 < p.1)
    (hg : g.BoundedAt C (h p.1) p) (hr : g.RegularAt p) (hl : g.NullAt p)
    (hu : UniformAt g Y K p) (hc : 1 ≤ C) (hK : 1 ≤ K)
    (hcont : ContinuousOn h (Ico (-1) 0)) (hh : 1 ≤ h p.1) (hcon : ConnectionAt g Y G p) :
    fderiv ℝ (weighted g Y C h) p (vertical Y p) ≤
      damping C h p * (K ^ 2 * G * speed g Y p - 3 * speed g Y p ^ 2) := by
  have hd := ((damping_smooth (C := C) (p := p) hcont ⟨hv, hp.1.2⟩).differentiableAt
    (by simp)).hasFDerivAt
  have hs := ((speed_smooth hY hp hr).differentiableAt (by simp)).hasFDerivAt
  have he := DFunLike.congr_fun (hd.fun_mul hs).fderiv (vertical Y p)
  simp only [add_apply, smul_apply, smul_eq_mul, damping_deriv hcont ⟨hv, hp.1.2⟩] at he
  change fderiv ℝ (weighted g Y C h) p (vertical Y p) = _ at he
  rw [he]
  have hS := speed_upper hY hp hg hr hl hu hc hK hh hcon
  have hP : speed g Y p ≤ C * ((vertical Y p).2.2 + h p.1 * (vertical Y p).1) := by
    unfold speed
    rw [mul_add, ← mul_assoc]
    exact add_le_add (le_mul_of_one_le_left hu.futureU.le hc)
      (mul_le_mul_of_nonneg_right (hg.upper.trans
        (le_mul_of_one_le_right (by linarith) hh)) hu.futureV.le)
  have hd0 : 0 < damping C h p := Real.exp_pos _
  nlinarith only [mul_le_mul_of_nonneg_left hS hd0.le,
    mul_le_mul_of_nonneg_right hP (mul_pos hd0 (speed_pos hu (hg.apos hc))).le]

end TruthMines.Results.WeakNullPatchEnergy
