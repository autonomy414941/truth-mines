module

public import TruthMines.Results.WeakStationaryEnd.Glaeser
public import TruthMines.Results.WeakStationaryEnd.Row
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # Limits after dividing by the size of a mode

The denominator may go to zero arbitrarily fast. It controls the square
root of the norm and the rescaled vertical twist, but no derivative of
a second-order transverse quantity. We never differentiate the denominator.
-/

variable {ι : Type*} {l : Filter ι} {s : Scale l} {g : Sym2Field4} {a R : ℝ}
    {d : ι → ℝ} {b v : ℝ}

def Ratio (s : Scale l) (d : ι → ℝ) (k : ℕ) (f : Scalar) (x : ℝ) : Prop :=
  Tendsto (fun i => s.r i ^ k * f (s.p i) / d i) l (𝓝 x)

namespace Ratio
variable {m n : ℕ} {f w : Scalar} {x y : ℝ} (hf : Ratio s d m f x)
include hf

theorem congr (he : ∀ᶠ i in l, f (s.p i) = w (s.p i)) : Ratio s d m w x := by
  apply Tendsto.congr' _ hf
  filter_upwards [he] with i hi
  rw [hi]

theorem add (hw : Ratio s d m w y) :
    Ratio s d m (fun p => f p + w p) (x+y) := by
  apply (Tendsto.add hf hw).congr
  intro i
  ring

theorem sub (hw : Ratio s d m w y) :
    Ratio s d m (fun p => f p - w p) (x-y) := by
  apply (Tendsto.sub hf hw).congr
  intro i
  ring

theorem mul (hw : Tendsto (fun i => s.r i ^ n * w (s.p i)) l (𝓝 y)) :
    Ratio s d (n+m) (fun p => w p * f p) (y*x) := by
  apply (hw.mul hf).congr
  intro i
  rw [pow_add]
  ring

theorem left (hw : Jet s n w y) :
    Ratio s d (n+m) (fun p => w p * f p) (y*x) :=
  hf.mul hw.val

theorem dz (hw : Jet s n w y) :
    Ratio s d (n+1+m) (fun p => part 2 w p * f p) 0 := by
  simpa only [zero_mul] using! hf.mul (w := part 2 w) (n := n+1) (hw.slope 2)

theorem div (hw : Jet s 0 w y) (hy : y ≠ 0) :
    Ratio s d m (fun p => f p / w p) (x/y) := by
  apply (Tendsto.div hf hw.val0 hy).congr
  intro i
  rw [Pi.div_apply]
  ring

end Ratio

structure Mode (s : Scale l) (g : Sym2Field4) (d : ι → ℝ) (b v : ℝ) : Prop where
  far : Far s
  root : Tendsto (fun i => √(-X g (s.p i)) / d i) l (𝓝 b)
  twist : Ratio s d 1 (tw g 3) v

namespace Mode

variable (z : Mode s g d b v) (h : End g R a)
include h z

theorem norm : Ratio s d 0 (X g) 0 := by
  have ht := (h.normJet z.far).val0.neg.sqrt.neg.mul z.root
  simp only [neg_zero, Real.sqrt_zero, zero_mul] at ht
  apply ht.congr'
  filter_upwards [End.inside z.far R] with i hi
  have hu := Real.sq_sqrt (neg_nonneg.mpr (h.sign _ hi).le)
  simp only [pow_zero, one_mul]
  rw [← mul_div_assoc, neg_mul, ← pow_two, hu, neg_neg]

theorem grad (j : Ix) : Ratio s d 1 (Xd g j) 0 := by
  have ht := (h.improved z.far j).mul z.root
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [End.inside z.far R] with i hi
  have hp := Real.sqrt_pos.mpr (neg_pos.mpr (h.sign _ hi))
  rw [pow_one, ← mul_div_assoc, div_mul_cancel₀ _ hp.ne']

theorem xOne : Ratio s d 1 (u g 1) 0 := by
  simpa using! (z.grad h 1).add ((z.grad h 3).left (h.beta1 z.far))

theorem xTwo : Ratio s d 1 (u g 2) 0 := by
  simpa using! (z.grad h 2).add ((z.grad h 3).left (h.beta2 z.far))

theorem twistOne : Ratio s d 1 (tw g 1) 0 := by
  have hs := z.far
  have hx := (((z.xOne h).left (h.jA hs)).add ((z.xTwo h).left (h.jB hs))).add
    ((z.norm h).left (h.jh₁ hs))
  have hr := hx.sub (z.twist.left (h.beta1 hs))
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at hr
  apply hr.congr
  filter_upwards [h.regular hs] with i hi
  have he := (zeroth h.stat hi).fst
  unfold horiz at he
  rw [← he, add_sub_cancel_right]

theorem twistTwo : Ratio s d 1 (tw g 2) 0 := by
  have hs := z.far
  have hx := (((z.xOne h).left (h.jC hs)).sub ((z.xTwo h).left (h.jA hs))).add
    ((z.norm h).left (h.jh₂ hs))
  have hr := hx.sub (z.twist.left (h.beta2 hs))
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at hr
  apply hr.congr
  filter_upwards [h.regular hs] with i hi
  have he := (zeroth h.stat hi).snd
  unfold horiz at he
  rw [← he, add_sub_cancel_right]

theorem first (j : Jx) : Ratio s d 1 (P g 0 j) 0 := by
  apply (z.grad h j.succ).congr
  exact Eventually.of_forall fun _ => by simp [P]

theorem second (j : Jx) : ∃ t, Ratio s d 1 (W g j) t := by
  fin_cases j
  · exact ⟨_,z.twistOne h⟩
  · exact ⟨_,z.twistTwo h⟩
  · exact ⟨_,z.twist⟩

theorem bracket : Ratio s d 1 (curvature g) v := by
  have hs := z.far
  have h1 := ((h.m1 hs).mul (h.curlJet hs 2 3)).sub ((h.m2 hs).mul (h.curlJet hs 1 3))
  have h2 := (h.m1 hs).mul (h.transJet hs)
  have h3 := (h.m2 hs).mul (h.transJet hs)
  have h4 := ((((z.norm h).left h1).sub ((z.xTwo h).left h2)).add
    ((z.xOne h).left h3)).sub (z.twist.left (h.densityJet hs))
  have h5 := (h4.div (h.coeffJet hs) one_ne_zero).div (h.transJet hs) one_ne_zero
  have h6 := h5.left (Jet.constant s (-1))
  simp only [mul_zero, sub_zero, add_zero, one_mul, zero_sub, div_one, neg_mul, neg_neg] at h6
  apply h6.congr
  filter_upwards [h.regular hs] with i hi
  rw [h.stat.curvature_eq hi, h.stat.twistScreen_eq hi]
  rfl

omit h z in
private lemma dot_zero {M L : Rows}
    (hm : ∀ j, ∃ x, Jet s 0 (M j) x) (hl : ∀ j, ∃ x, Ratio s d 1 (L j) x) :
    Ratio s d 2 (cdot M L 2) 0 := by
  have hx (i : Jx) : Ratio s d 2 (fun p => part 2 (M i) p * L i p) 0 := by
    obtain ⟨_,ha⟩ := hm i
    obtain ⟨_,hb⟩ := hl i
    exact hb.dz ha
  apply Ratio.congr (f := fun p => part 2 (M 0) p * L 0 p +
    part 2 (M 1) p * L 1 p + part 2 (M 2) p * L 2 p)
  · simpa only [zero_add] using ((hx 0).add (hx 1)).add (hx 2)
  · exact Eventually.of_forall fun _ => by simp [cdot, dot, Fin.sum_univ_three]

omit z in
private lemma rea (hs : Far s) (j : Jx) : ∃ x, Jet s 0 (reL g j) x := by
  fin_cases j
  · exact ⟨_,Jet.constant s 1⟩
  · exact ⟨_,h.shiftJet hs⟩
  · exact ⟨_,(h.beta1 hs).add ((h.shiftJet hs).mul (h.beta2 hs))⟩

omit z in
private lemma ima (hs : Far s) (j : Jx) : ∃ x, Jet s 0 (imL g j) x := by
  fin_cases j
  · exact ⟨_,Jet.constant s 0⟩
  · exact ⟨_,h.scaleJet hs⟩
  · exact ⟨_,(h.scaleJet hs).mul (h.beta2 hs)⟩

theorem realErr : Ratio s d 2 (errR g) 0 := by
  have hr := h.brJet z.far
  have he := ((z.norm h).dz hr).add ((z.first h 2).left hr)
  have h1 := dot_zero (rea h z.far) (fun j => ⟨_,z.first h j⟩)
  have h2 := dot_zero (ima h z.far) (z.second h)
  simpa using! (he.sub h1).add h2

theorem imagErr : Ratio s d 2 (errI g) 0 := by
  have hi := h.biJet z.far
  have he := ((z.norm h).dz hi).add ((z.first h 2).left hi)
  have h1 := dot_zero (rea h z.far) (z.second h)
  have h2 := dot_zero (ima h z.far) (fun j => ⟨_,z.first h j⟩)
  simpa using! (he.sub h1).sub h2

theorem residualOne : Ratio s d 2 (err₁ g) 0 := by
  simpa using! (z.imagErr h).sub ((z.realErr h).left (h.jA z.far))

theorem residualTwo : Ratio s d 2 (err₂ g) 0 := by
  simpa only [mul_zero] using! (z.realErr h).left (h.jC z.far).neg

end Mode
end TruthMines.Results.WeakStationaryEnd
