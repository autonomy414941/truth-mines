module

public import TruthMines.Results.WeakStationaryEnd.Decay
public import TruthMines.Results.StationaryPrehorizonClosure.Discrepancy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # Scaled screen and twist coefficients -/

variable {ι : Type*} {l : Filter ι} {s : Scale l} {g : Sym2Field4} {a R : ℝ}

lemma Jet.sq {f : Scalar} {u : ℝ} (hf : Jet s 0 f u) :
    Jet s 0 (fun p => f p ^ 2) (u ^ 2) := by
  simpa only [pow_two, Nat.zero_add] using! hf.mul hf

namespace End
variable (h : End g R a) (hs : Far s)
include h hs

theorem beta1 : Jet s 0 (A g 1) 0 := by
  simpa [flat] using! (h.lower hs 1).neg.div (h.transJet hs) one_ne_zero

theorem beta2 : Jet s 0 (A g 2) 0 := by
  simpa [flat] using! (h.lower hs 2).neg.div (h.transJet hs) one_ne_zero

theorem g11 : Jet s 0 (G g 1 1) 1 := by
  have b := h.beta1 hs
  have e := h.met hs
  simpa [flat] using!
    (((e 1 1).add (b.mul (e 3 1))).add (b.mul (e 1 3))).add ((b.mul b).mul (e 3 3))

theorem g22 : Jet s 0 (G g 2 2) 1 := by
  have b := h.beta2 hs
  have e := h.met hs
  simpa [flat] using!
    (((e 2 2).add (b.mul (e 3 2))).add (b.mul (e 2 3))).add ((b.mul b).mul (e 3 3))

theorem g12 : Jet s 0 (G g 1 2) 0 := by
  have b := h.beta1 hs
  have d := h.beta2 hs
  have e := h.met hs
  simpa [flat] using!
    (((e 1 2).add (b.mul (e 3 2))).add (d.mul (e 1 3))).add ((b.mul d).mul (e 3 3))

theorem detJet : Jet s 0 (discr g) 1 := by
  simpa using! ((h.g11 hs).mul (h.g22 hs)).sub (h.g12 hs).sq

theorem areaJet : Jet s 0 (area g) 1 := by
  simpa using! (h.detJet hs).sqrt zero_lt_one

theorem coeffJet : Jet s 0 (fun p => c g p ^ 2 - X g p * g p 3 3) 1 := by
  simpa using! (h.transJet hs).sq.sub ((h.normJet hs).mul (h.met hs 3 3))

theorem regular : ∀ᶠ i in l, Regular g {p | R < radius p} (s.p i) := by
  filter_upwards [inside hs R, (h.transJet hs).val0.eventually (lt_mem_nhds zero_lt_one),
    (h.g22 hs).val0.eventually (lt_mem_nhds zero_lt_one),
    (h.detJet hs).val0.eventually (lt_mem_nhds zero_lt_one),
    (h.coeffJet hs).val0.eventually (lt_mem_nhds zero_lt_one)] with i hi hc hp hd he
  exact ⟨hi,hc,hp,hd,he⟩

theorem spatialJet : Jet s 0 (spatialDet g) 1 := by
  have e := h.met hs
  have h1 := (e 1 1).mul (((e 2 2).mul (e 3 3)).sub ((e 2 3).mul (e 3 2)))
  have h2 := (e 1 2).mul (((e 2 1).mul (e 3 3)).sub ((e 2 3).mul (e 3 1)))
  have h3 := (e 1 3).mul (((e 2 1).mul (e 3 2)).sub ((e 2 2).mul (e 3 1)))
  simpa [flat] using! (h1.sub h2).add h3

theorem densityJet : Jet s 0 (density g) 1 := by
  have hd := (((h.normJet hs).mul (h.spatialJet hs)).sub
    ((h.transJet hs).sq.mul (h.detJet hs))).neg
  have he : Jet s 0 (fun p => -((g p).det)) 1 := by
    simp only [zero_mul, one_pow, one_mul, zero_sub, neg_neg] at hd
    apply hd.congr
    filter_upwards [h.regular hs] with i hi
    filter_upwards [h.stat.regular_nhds hi] with p hp
    rw [h.stat.det_eq hp.mem hp.trans]
  simpa using! he.sqrt zero_lt_one

theorem curlJet (i j : Ix) : Jet s 1 (curl g i j) 0 := by
  simpa using! (h.metricPart hs i j).sub (h.metricPart hs j i)

theorem screenJet : Jet s 1 (twistScreen g) 0 := by
  simpa using! ((h.curlJet hs 1 2).add
    ((h.beta2 hs).mul (h.curlJet hs 1 3))).sub ((h.beta1 hs).mul (h.curlJet hs 2 3))

theorem m1 : Jet s 0 (mixed g 1) 0 := by
  simpa [flat] using! (h.met hs 1 3).add ((h.beta1 hs).mul (h.met hs 3 3))

theorem m2 : Jet s 0 (mixed g 2) 0 := by
  simpa [flat] using! (h.met hs 2 3).add ((h.beta2 hs).mul (h.met hs 3 3))

theorem u1 : Jet s 1 (u g 1) 0 := by
  simpa using! (h.metricPart hs 1 0).add ((h.beta1 hs).mul (h.metricPart hs 3 0))

theorem u2 : Jet s 1 (u g 2) 0 := by
  simpa using! (h.metricPart hs 2 0).add ((h.beta2 hs).mul (h.metricPart hs 3 0))

theorem vertical : Jet s 1 (tw g 3) 0 := by
  have ha := (h.m1 hs).mul (((h.normJet hs).mul (h.curlJet hs 2 3)).sub
    ((h.transJet hs).mul (h.u2 hs)))
  have hb := (h.m2 hs).mul (((h.transJet hs).mul (h.u1 hs)).sub
    ((h.normJet hs).mul (h.curlJet hs 1 3)))
  have hd := ((((h.coeffJet hs).neg.mul (h.screenJet hs)).add ha).add hb).div
    (h.densityJet hs) one_ne_zero
  simp only [mul_zero, sub_zero, add_zero, zero_div] at hd
  apply hd.congr
  filter_upwards [h.regular hs] with i hi
  filter_upwards [h.stat.regular_nhds hi] with p hp
  rw [eq_div_iff (h.stat.density_pos hp.mem).ne', mul_comm, h.stat.tw_vertical hp]
  rfl

theorem shiftJet : Jet s 0 (shift g) 0 := by
  simpa using! (h.g12 hs).neg.div (h.g22 hs) one_ne_zero

theorem scaleJet : Jet s 0 (scale g) 1 := by
  simpa using! (h.areaJet hs).div (h.g22 hs) one_ne_zero

theorem ratioJet : Jet s 0 (ratio g) (-1/(1+1)) := by
  simpa using! (h.spatialJet hs).neg.div
    ((h.densityJet hs).add ((h.transJet hs).mul (h.areaJet hs))) (by norm_num)

theorem brJet : Jet s 1 (br g) 0 := by
  have ha := (h.ratioJet hs).mul ((h.u1 hs).add ((h.shiftJet hs).mul (h.u2 hs)))
  have hb := (h.areaJet hs).mul ((h.curlJet hs 1 3).add
    ((h.shiftJet hs).mul (h.curlJet hs 2 3)))
  have hc := ((h.scaleJet hs).mul (h.m2 hs)).mul (h.screenJet hs)
  simpa using! ((ha.add hb).sub hc).div (h.densityJet hs) one_ne_zero

theorem biJet : Jet s 1 (bi g) 0 := by
  have ha := ((h.ratioJet hs).mul (h.scaleJet hs)).mul (h.u2 hs)
  have hb := ((h.areaJet hs).mul (h.scaleJet hs)).mul (h.curlJet hs 2 3)
  have hc := ((h.m1 hs).add ((h.shiftJet hs).mul (h.m2 hs))).mul (h.screenJet hs)
  simpa using! ((ha.add hb).add hc).div (h.densityJet hs) one_ne_zero

end End
end TruthMines.Results.WeakStationaryEnd
