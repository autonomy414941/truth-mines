module

public import TruthMines.Results.StationaryPrehorizonClosure.Discrepancy
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Locally uniform estimates for the differentiated Vekua system

The estimates are on the joint space of the real parameter and base point.
This uniformity allows limits of arbitrary surface gravities.
-/

open Asymptotics
abbrev DataSpace := EuclideanSpace ℂ Ix
abbrev Base := ℝ × Vec4

def pack (x : ℝ) (r s : Jx → ℝ) : DataSpace :=
  WithLp.toLp 2 (Fin.cases (x : ℂ) fun i => ⟨r i, s i⟩)

def state (g : Sym2Field4) (k : ℝ) (p : Vec4) : DataSpace :=
  pack (X g p) (fun i => P g k i p) (fun i => W g i p)

def mass (g : Sym2Field4) (z : Base) := state g z.1 z.2

theorem pack_zero_iff (x : ℝ) (r s : Jx → ℝ) :
    pack x r s = 0 ↔ x = 0 ∧ (∀ i, r i = 0) ∧ (∀ i, s i = 0) := by
  constructor
  · intro he
    have h := fun i => congrArg (fun y : DataSpace => y i) he
    exact ⟨congrArg Complex.re (h 0), fun i => congrArg Complex.re (h i.succ),
      fun i => congrArg Complex.im (h i.succ)⟩
  · rintro ⟨rfl, hr, hs⟩
    ext i
    all_goals cases i using Fin.cases <;> simp [pack, hr, hs]
    rfl

section Estimates

variable {M D : Type*} [TopologicalSpace M] [NormedAddCommGroup D]
  {x : M} {f g : M → ℝ} {v : M → D}

lemma coeff_mul (hf : ContinuousAt f x) (hg : g =O[𝓝 x] v) :
    (fun y => f y * g y) =O[𝓝 x] v := by
  obtain ⟨a, ha, he⟩ := hg.exists_pos
  refine IsBigO.of_bound ((‖f x‖ + 1) * a) ?_
  filter_upwards [he.bound, hf.norm.eventually (gt_mem_nhds (by linarith : ‖f x‖ < ‖f x‖ + 1))]
    with y hy hfy
  rw [norm_mul, mul_assoc]
  exact mul_le_mul hfy.le hy (norm_nonneg _) (by positivity)

lemma div_coeff (hf : f =O[𝓝 x] v) (hg : ContinuousAt g x) (hne : g x ≠ 0) :
    (fun y => f y / g y) =O[𝓝 x] v := by
  exact (coeff_mul (hg.inv₀ hne) hf).congr_left fun _ => by rw [div_eq_mul_inv, mul_comm]; rfl

lemma coeff_zero (hf : f =O[𝓝 x] v) (hv : v x = 0) : f x = 0 := by
  obtain ⟨a, _, he⟩ := hf.exists_pos
  have hz := he.bound.self_of_nhds
  simpa [hv] using hz

end Estimates

variable {g : Sym2Field4} {U : Set Vec4} {p : Vec4} {k : ℝ}

abbrev Bound (g : Sym2Field4) (k : ℝ) (p : Vec4) (f : Base → ℝ) :=
  f =O[𝓝 (k,p)] mass g

theorem boundX (g : Sym2Field4) (k : ℝ) (p : Vec4) :
    Bound g k p (fun y => X g y.2) := by
  refine isBigO_of_le _ fun y => ?_
  exact (Complex.abs_re_le_norm ((mass g y) 0)).trans (PiLp.norm_apply_le _ _)

theorem boundP (g : Sym2Field4) (k : ℝ) (p : Vec4) (i : Jx) :
    Bound g k p (fun y => P g y.1 i y.2) := by
  refine isBigO_of_le _ fun y => ?_
  exact (Complex.abs_re_le_norm ((mass g y) i.succ)).trans (PiLp.norm_apply_le _ _)

theorem boundW (g : Sym2Field4) (k : ℝ) (p : Vec4) (i : Jx) :
    Bound g k p (fun y => W g i y.2) := by
  refine isBigO_of_le _ fun y => ?_
  exact (Complex.abs_im_le_norm ((mass g y) i.succ)).trans (PiLp.norm_apply_le _ _)

lemma at_snd {f : Vec4 → ℝ} (hf : ContinuousAt f p) :
    ContinuousAt (fun y : Base => f y.2) (k,p) :=
  hf.comp continuousAt_snd

lemma mul_base {f : Vec4 → ℝ} {v : Base → ℝ}
    (hf : ContinuousAt f p) (hv : Bound g k p v) :
    Bound g k p (fun z => f z.2 * v z) :=
  coeff_mul (at_snd hf) hv

namespace Stationary
variable (h : Stationary g U)
include h

lemma base_nhds (hr : Regular g U p) (k : ℝ) :
    ∀ᶠ y : Base in 𝓝 (k,p), Regular g U y.2 :=
  continuousAt_snd.eventually (h.regular_nhds hr)

lemma boundU (hr : Regular g U p) (k : ℝ) (i : Jx) :
    Bound g k p (fun y => u g i.succ y.2) := by
  have ha := (h.smoothA hr i.succ).continuousAt
  refine ((boundP g k p i).add (mul_base ha (boundP g k p 2))).congr' ?_ .rfl
  filter_upwards [h.base_nhds hr k] with y hy using horizontal_P hy y.1 i

lemma boundScreen (hr : Regular g U p) (k : ℝ) :
    Bound g k p (fun y => twistScreen g y.2) := by
  have hm := fun i => (h.smoothMixed hr i).continuousAt
  have hc : ContinuousAt (c g) p := (h.smoothα hr.mem 3).continuousAt
  have hx : ContinuousAt (X g) p := (h.smoothα hr.mem 0).continuousAt
  have hq : ∀ i, ContinuousAt (Q g i) p := fun i => (h.smoothCurl hr.mem i 3).continuousAt
  have hd := (h.smoothDensity hr.mem).continuousAt
  have he := (h.metric hr.mem 3 3).continuousAt
  have hu := h.boundU hr k
  have ha := mul_base (((hm 1).mul (hq 2)).sub ((hm 2).mul (hq 1))) (boundX g k p)
  have hb := (ha.sub (mul_base ((hm 1).mul hc) (hu 1))).add
    (mul_base ((hm 2).mul hc) (hu 0))
  have ht := div_coeff (hb.sub (mul_base hd (boundW g k p 2)))
    (at_snd ((hc.pow 2).sub (hx.mul he))) hr.coeff.ne'
  refine ht.congr' ?_ .rfl
  filter_upwards [h.base_nhds hr k] with y hy using (h.twistScreen_eq hy).symm

lemma boundCurvature (hr : Regular g U p) (k : ℝ) :
    Bound g k p (fun y => curvature g y.2) := by
  have hc : ContinuousAt (c g) p := (h.smoothα hr.mem 3).continuousAt
  refine (div_coeff (h.boundScreen hr k) (at_snd hc) hr.trans.ne').neg_left.congr' ?_ .rfl
  filter_upwards [h.base_nhds hr k] with y hy using (h.curvature_eq hy).symm


lemma boundEr3 (hr : Regular g U p) (k : ℝ) :
    Bound g k p (fun y => Er g 2 y.2) := by
  have hc : ContinuousAt (c g) p := (h.smoothα hr.mem 3).continuousAt
  have hs := (h.smoothShift hr).continuousAt
  have hd := (h.smoothScale hr).continuousAt
  have hq : ∀ i, ContinuousAt (Q g i) p := fun i => (h.smoothCurl hr.mem i 3).continuousAt
  have ht := (h.smoothRatio hr).continuousAt
  have hm := (h.smoothMixed hr 2).continuousAt
  have hu₁ : Bound g k p (fun y => u g 1 y.2) := h.boundU hr k 0
  have hu₂ : Bound g k p (fun y => u g 2 y.2) := h.boundU hr k 1
  have ha := mul_base (ht.mul ((hq 1).add (hs.mul (hq 2)))) (boundX g k p)
  have hb := mul_base (hc.mul ht) (hu₁.add (mul_base hs hu₂))
  have hz := mul_base ((hc.mul hd).mul hm) (h.boundScreen hr k)
  refine (div_coeff ((ha.sub hb).add hz) (at_snd (h.smoothDensity hr.mem).continuousAt)
    (h.density_pos hr.mem).ne').congr' ?_ .rfl
  filter_upwards [h.base_nhds hr k] with y hy using (h.er₃ hy).symm

lemma boundEi3 (hr : Regular g U p) (k : ℝ) :
    Bound g k p (fun y => Ei g 2 y.2) := by
  have hc : ContinuousAt (c g) p := (h.smoothα hr.mem 3).continuousAt
  have hs := (h.smoothShift hr).continuousAt
  have hd := (h.smoothScale hr).continuousAt
  have hq : ContinuousAt (Q g 2) p := (h.smoothCurl hr.mem 2 3).continuousAt
  have ht := (h.smoothRatio hr).continuousAt
  have hm := fun i => (h.smoothMixed hr i).continuousAt
  have ha := mul_base ((ht.mul hd).mul hq) (boundX g k p)
  have hb := mul_base ((hc.mul ht).mul hd) (h.boundU hr k 1)
  have hz := mul_base (hc.mul ((hm 1).add (hs.mul (hm 2)))) (h.boundScreen hr k)
  refine (div_coeff ((ha.sub hb).sub hz) (at_snd (h.smoothDensity hr.mem).continuousAt)
    (h.density_pos hr.mem).ne').congr' ?_ .rfl
  filter_upwards [h.base_nhds hr k] with y hy using (h.ei₃ hy).symm

lemma boundEr (hr : Regular g U p) (k : ℝ) (i : Jx) :
    Bound g k p (fun y => Er g i y.2) := by
  have hc := h.boundScreen hr k
  have he := h.boundEr3 hr k
  have ha := fun i => (h.smoothA hr i).continuousAt
  fin_cases i
  · refine ((mul_base (h.smoothShift hr).continuousAt.neg hc).sub
      (mul_base (ha 1) he)).congr' ?_ .rfl
    filter_upwards [h.base_nhds hr k] with y hy using hy.er₁.symm
  · refine (hc.sub (mul_base (ha 2) he)).congr' ?_ .rfl
    filter_upwards [h.base_nhds hr k] with y hy using hy.er₂.symm
  · exact he

lemma boundEi (hr : Regular g U p) (k : ℝ) (i : Jx) :
    Bound g k p (fun y => Ei g i y.2) := by
  have hc := h.boundScreen hr k
  have he := h.boundEi3 hr k
  have ha := fun i => (h.smoothA hr i).continuousAt
  fin_cases i
  · refine ((mul_base (h.smoothScale hr).continuousAt.neg hc).sub
      (mul_base (ha 1) he)).congr' ?_ .rfl
    filter_upwards [h.base_nhds hr k] with y hy using hy.ei₁.symm
  · refine (mul_base (ha 2) he).neg_left.congr' ?_ .rfl
    filter_upwards [h.base_nhds hr k] with y hy using hy.ei₂.symm
  · exact he

omit h in
lemma continuousPart {f : Vec4 → ℝ} (hf : ContDiffAt ℝ ∞ f p) (j : Jx) :
    ContinuousAt (part j f) p := by
  exact (hf.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

omit h in
lemma bound_dot {L : Rows} {v : ℝ → Rows} (hs : ∀ i, ContDiffAt ℝ ∞ (L i) p)
    (hv : ∀ i, Bound g k p (fun y => v y.1 i y.2)) (j : Jx) :
    Bound g k p (fun y => cdot L (v y.1) j y.2) := by
  have hb := fun i => mul_base (continuousPart (hs i) j) (hv i)
  simp only [cdot, dot, Fin.sum_univ_three]
  exact ((hb 0).add (hb 1)).add (hb 2)

lemma bound_real (hr : Regular g U p) (k : ℝ) (j : Jx) :
    Bound g k p (fun y =>
      act (reL g) (P g y.1 j) y.2 - act (imL g) (W g j) y.2) := by
  have hf := h.smoothBr hr
  have ha := (mul_base (continuousPart hf j) (boundX g k p)).add
    (mul_base hf.continuousAt (boundP g k p j))
  have hb := bound_dot (v := P g) (h.smoothReL hr) (boundP g k p) j
  have hc := bound_dot (v := fun _ => W g) (h.smoothImL hr) (boundW g k p) j
  have he := coeff_mul continuousAt_fst (h.boundEr hr k j)
  refine (((ha.sub hb).add hc).add he).congr' ?_ .rfl
  filter_upwards [h.base_nhds hr k] with y hy using (h.diff_real hy y.1 j).symm

lemma bound_imag (hr : Regular g U p) (k : ℝ) (j : Jx) :
    Bound g k p (fun y =>
      act (reL g) (W g j) y.2 + act (imL g) (P g y.1 j) y.2) := by
  have hf := h.smoothBi hr
  have ha := (mul_base (continuousPart hf j) (boundX g k p)).add
    (mul_base hf.continuousAt (boundP g k p j))
  have hb := bound_dot (v := fun _ => W g) (h.smoothReL hr) (boundW g k p) j
  have hc := bound_dot (v := P g) (h.smoothImL hr) (boundP g k p) j
  have he := coeff_mul continuousAt_fst (h.boundEi hr k j)
  refine (((ha.sub hb).sub hc).add he).congr' ?_ .rfl
  filter_upwards [h.base_nhds hr k] with y hy using (h.diff_imag hy y.1 j).symm

end Stationary
end TruthMines.Results.StationaryPrehorizonClosure
