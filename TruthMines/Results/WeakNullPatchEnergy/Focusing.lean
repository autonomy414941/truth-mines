module

public import TruthMines.Results.WeakNullPatchEnergy.CutEstimate
public import TruthMines.Results.WeakNullPatchEnergy.AngularFlux
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Localized control of the trace along the shifted generator -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {Y : Chart} {d : Data g Y} {p : Event} {B : ℝ} {z : ℝ × Plane}

def softAbs (x : ℝ) : ℝ := Real.sqrt (1 + x^2)

lemma soft_positive (x : ℝ) : 0 < softAbs x := Real.sqrt_pos.mpr (by positivity)
lemma soft_abs_le (x : ℝ) : |x| ≤ softAbs x := by
  apply le_of_sq_le_sq _ (soft_positive _).le
  rw [sq_abs, softAbs, Real.sq_sqrt (by positivity)]
  linarith
lemma soft_le (x : ℝ) : softAbs x ≤ 1 + |x| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [softAbs, Real.sq_sqrt (by positivity)]
  nlinarith [sq_abs x, abs_nonneg x]

lemma soft_smooth : ContDiff ℝ ∞ softAbs :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun _ => by simp; positivity)

lemma soft_deriv (x : ℝ) : HasDerivAt softAbs (x / softAbs x) x := by
  have h1 := ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).pow 2)).sqrt
    (by dsimp; positivity)
  convert h1 using 1
  · rfl
  simp [softAbs]
  ring

lemma soft_diff {f : Event → ℝ} (hf : DifferentiableAt ℝ f p) (X : Event) :
    |fderiv ℝ (fun z => softAbs (f z)) p X| ≤ |fderiv ℝ f p X| := by
  have h := (soft_deriv (f p)).comp_hasFDerivAt p hf.hasFDerivAt
  refine le_trans (le_of_eq (congrArg abs (DFunLike.congr_fun h.fderiv X))) ?_
  rw [smul_apply, smul_eq_mul, abs_mul, abs_div, abs_of_pos (soft_positive _)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((div_le_one (soft_positive _)).mpr (soft_abs_le _))

namespace Window

variable (W : Window d)

def traceMass (p : Event) := W.η p.2.1 * W.η p.2.1 * softAbs (g.expansion p)

lemma traceMass_smooth (hp : p ∈ slab) : ContDiffAt ℝ ∞ W.traceMass p := by
  have he : ContDiffAt ℝ ∞ (fun z : Event => W.η z.2.1) p :=
    W.η.contDiffAt.comp (f := fun z : Event => z.2.1) p contDiffAt_snd.fst
  have hs := (d.reg p hp).expansion_smooth (d.bd p hp)
  exact (he.mul he).mul (soft_smooth.contDiffAt.comp _ hs)

lemma traceMass_le (hp : p ∈ slab) (hu : p.2.2 = 0) :
    W.traceMass p ≤ 2 * d.h p.1 := by
  have ht := (soft_le (g.expansion p)).trans
    (add_le_add le_rfl (d.focus _ hp hu).1)
  have he : W.η p.2.1 * W.η p.2.1 ≤ 1 :=
    (mul_le_of_le_one_left W.η.nonneg W.η.le_one).trans W.η.le_one
  exact (mul_le_of_le_one_left (soft_positive _).le he).trans (ht.trans (by
    linarith [d.hh _ hp.1]))

lemma traceSq_le (hz : z ∈ cut W.r) :
    W.traceSq z ≤ d.h z.1 * W.traceMass (z.1,z.2,0) := by
  have hf := (d.focus _ (central W.hr hz) rfl).1
  have h := mul_le_mul hf (soft_abs_le (g.expansion (z.1,z.2,0))) (abs_nonneg _) ((abs_nonneg _).trans hf)
  rw [← sq, sq_abs] at h
  unfold traceSq traceMass
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  dsimp
  ring

lemma traceMass_deriv (hp : p ∈ slab) :
    fderiv ℝ W.traceMass p (g.L p) =
    W.η p.2.1 * W.η p.2.1 *
      fderiv ℝ (fun z => softAbs (g.expansion z)) p (g.L p) +
      2 * W.η p.2.1 * D (g.b p) W.η p.2.1 * softAbs (g.expansion p) := by
  have he := ((W.η.contDiff (n := ⊤)).differentiable (by simp) p.2.1).hasFDerivAt.comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst
  have hs : DifferentiableAt ℝ (fun z => softAbs (g.expansion z)) p :=
    (soft_smooth.differentiable (by simp) _).comp p
      (((d.reg _ hp).expansion_smooth (d.bd _ hp)).differentiableAt (by simp))
  have h := ((he.fun_mul he).fun_mul hs.hasFDerivAt).fderiv
  refine (DFunLike.congr_fun h (g.L p)).trans ?_
  simp [D,L]
  ring

lemma marker_gradient
    (hη : ∀ x, ∀ i : Plane, ‖i‖ = 1 → |D i W.η x| ≤ B)
    (hp : p ∈ slab) : |D (g.b p) W.η p.2.1| ≤ 2*d.C*B := by
  have hb := (d.bd _ hp).shift
  have hx := (norm_fst_le _).trans hb
  have hy := (norm_snd_le _).trans hb
  rw [Real.norm_eq_abs] at hx hy
  have he : g.b p = (g.b p).1 • ex + (g.b p).2 • ey := by
    ext <;> simp [ex,ey]
  rw [D, he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hx (hη _ ex norm_ex) (abs_nonneg _) d.cpos.le)
    (mul_le_mul hy (hη _ ey norm_ey) (abs_nonneg _) d.cpos.le)).trans_eq (by ring)

end Window


private lemma advect_bound {t A H C B m z l s b : ℝ}
    (hc : 0 < C) (hh : 1 ≤ H) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (hz : z ≤ C * (1+s^2)) (hd : A ≤ 2*C*B)
    (hm : 0 ≤ m) (hm' : m ≤ 2*H)
    (hl : 0 ≤ l) (hl' : l ≤ 2*H) (hb : b ≤ 2*C) :
    t*t*z + 2*t*A*m + b*l ≤ C*(t*s)^2 + (5*C+8*C*B)*H := by
  have h1 : t*t*z ≤ C*(t*s)^2 + C*H := by
    have hT := ((mul_le_of_le_one_left ht hu).trans hu).trans hh
    nlinarith only [mul_le_mul_of_nonneg_left hz (mul_nonneg ht ht),
      mul_le_mul_of_nonneg_left hT hc.le]
  have h2 : 2*t*A*m ≤ 8*C*B*H := by
    have h3 : 2*t*A ≤ 2*1*(2*C*B) :=
      (mul_le_mul_of_nonneg_left hd (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity))
    exact (mul_le_mul h3 hm' hm (by positivity)).trans_eq (by ring)
  linarith only [h1,h2,mul_le_mul hb hl' hl (by positivity)]

namespace Window
variable (W : Window d)

lemma trace_transport (hB : 0 ≤ B)
    (hη : ∀ x, ∀ i : Plane, ‖i‖ = 1 → |D i W.η x| ≤ B) (hz : z ∈ cut W.r) :
    advect g W.traceMass (z.1,z.2,0) ≤
      d.C * W.energy z + (5*d.C+8*d.C*B)*d.h z.1 := by
  have hp := central W.hr hz
  have hg := d.reg _ hp
  have hf := d.focus _ hp rfl
  have ht := d.hh _ hp.1
  have hm := (soft_le _).trans (add_le_add le_rfl hf.1)
  have hm' : softAbs (g.expansion (z.1,z.2,0)) ≤ 2*d.h z.1 := by linarith only [hm,ht]
  have hT := ((hg.expansion_smooth (d.bd _ hp)).differentiableAt (by simp))
  have hD := (soft_diff hT (g.L _)).trans hf.2
  have hs : 0 ≤ W.traceMass (z.1,z.2,0) := mul_nonneg
    (mul_nonneg W.η.nonneg W.η.nonneg) (soft_positive _).le
  rw [advect_eq hg ((W.traceMass_smooth hp).differentiableAt (by simp)),
    W.traceMass_deriv hp]
  exact advect_bound d.cpos ht hB W.η.nonneg W.η.le_one
    ((le_abs_self _).trans hD) ((le_abs_self _).trans (W.marker_gradient hη hp))
    (soft_positive _).le hm' hs (W.traceMass_le hp rfl)
    ((le_abs_self _).trans (div_bound (d.bd _ hp)))

end Window
end TruthMines.Results.WeakNullPatchEnergy

