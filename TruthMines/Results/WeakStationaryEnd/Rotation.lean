module

public import TruthMines.Results.WeakStationaryEnd.Point

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # Convergence under a varying rotation -/

variable {ι : Type*} {l : Filter ι} {s : Scale l} {g : Sym2Field4} {a R : ℝ}
variable {θ : ι → ℝ} {t : ℝ}

section
variable (ht : Tendsto θ l (𝓝 t)) {x y z : ι → ℝ} {u v w : ℝ}
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) (hz : Tendsto z l (𝓝 w))

include ht

lemma limCos : Tendsto (fun i => cos (θ i)) l (𝓝 (cos t)) :=
  (Real.continuous_cos.tendsto t).comp ht

lemma limSin : Tendsto (fun i => sin (θ i)) l (𝓝 (sin t)) :=
  (Real.continuous_sin.tendsto t).comp ht

include hx hy

theorem limRad : Tendsto (fun i => rad (θ i) (x i) (y i)) l (𝓝 (rad t u v)) :=
  ((limCos ht).mul hx).add ((limSin ht).mul hy)

theorem limAng : Tendsto (fun i => ang (θ i) (x i) (y i)) l (𝓝 (ang t u v)) :=
  ((limSin ht).neg.mul hx).add ((limCos ht).mul hy)

include hz

theorem limA : Tendsto (fun i => turnA (θ i) (x i) (y i) (z i)) l (𝓝 (turnA t u v w)) :=
  ((((limCos ht).pow 2).sub ((limSin ht).pow 2)).mul hx).add (((limCos ht).mul (limSin ht)).mul (hy.add hz))

theorem limB : Tendsto (fun i => turnB (θ i) (x i) (y i) (z i)) l (𝓝 (turnB t u v w)) :=
  ((((limCos ht).pow 2).mul hy).sub (((limSin ht).pow 2).mul hz)).sub
    ((((limCos ht).const_mul 2).mul (limSin ht)).mul hx)

theorem limC : Tendsto (fun i => turnC (θ i) (x i) (y i) (z i)) l (𝓝 (turnC t u v w)) :=
  ((((limCos ht).pow 2).mul hz).sub (((limSin ht).pow 2).mul hy)).sub
    ((((limCos ht).const_mul 2).mul (limSin ht)).mul hx)

end

namespace End
variable (h : End g R a) (hs : Far s) (ht : Tendsto θ l (𝓝 t))
include h hs ht

theorem maLim : Tendsto (fun i => ma g (θ i) (s.p i)) l (𝓝 0) := by
  have hh : turnA t 0 (-1) 1 = 0 := by unfold turnA; ring
  rw [← hh]
  exact limA ht (h.jA hs).val0 (h.jB hs).val0 (h.jC hs).val0

theorem mbLim : Tendsto (fun i => mb g (θ i) (s.p i)) l (𝓝 (-1)) := by
  have hh : turnB t 0 (-1) 1 = -1 := by
    unfold turnB
    linarith only [Real.cos_sq_add_sin_sq t]
  rw [← hh]
  exact limB ht (h.jA hs).val0 (h.jB hs).val0 (h.jC hs).val0

theorem mcLim : Tendsto (fun i => mc g (θ i) (s.p i)) l (𝓝 1) := by
  have hh : turnC t 0 (-1) 1 = 1 := by
    unfold turnC
    linarith only [Real.cos_sq_add_sin_sq t]
  rw [← hh]
  exact limC ht (h.jA hs).val0 (h.jB hs).val0 (h.jC hs).val0

theorem coeffLim : Tendsto (fun i => coeff g (s.r i) (θ i) (s.p i)) l (𝓝 0) := by
  have hz := limAng ht (h.jh₁ hs).val1 (h.jh₂ hs).val1
  rw [show ang t 0 0 = 0 by simp [ang]] at hz
  apply hz.congr
  intro i
  unfold coeff ang
  ring

theorem speedLim : Tendsto (fun i => speedZ g (s.r i) (θ i) (s.p i)) l (𝓝 0) := by
  have hz := limRad ht ((h.beta1 hs).slope0 2) ((h.beta2 hs).slope0 2)
  rw [show rad t 0 0 = 0 by simp [rad]] at hz
  apply hz.congr
  intro i
  unfold speedZ rad
  ring

omit ht in
private lemma hxy {f : Scalar} {x : ℝ} (hf : Jet s 0 f x) :
    Tendsto (fun i => s.r i * horizontal g f 0 (s.p i)) l (𝓝 0) ∧
    Tendsto (fun i => s.r i * horizontal g f 1 (s.p i)) l (𝓝 0) := by
  have main (j : Jx) (hj : Jet s 0 (A g j.succ) 0) :
      Tendsto (fun i => s.r i * horizontal g f j (s.p i)) l (𝓝 0) := by
    have he := (hf.slope0 j).add (hj.val0.mul (hf.slope0 2))
    simp only [zero_mul, zero_add] at he
    apply he.congr
    intro i
    unfold horizontal
    ring
  exact ⟨main 0 (h.beta1 hs), main 1 (h.beta2 hs)⟩

private lemma drLim {f : Scalar} {x : ℝ} (hf : Jet s 0 f x) :
    Tendsto (fun i => dr g (s.r i) (θ i) (s.p i) f) l (𝓝 0) := by
  obtain ⟨hx, hy⟩ := hxy h hs hf
  have hz := limRad ht hx hy
  rw [show rad t 0 0 = 0 by simp [rad]] at hz
  apply hz.congr
  intro i
  unfold dr rad
  ring

private lemma dyLim {f : Scalar} {x : ℝ} (hf : Jet s 0 f x) :
    Tendsto (fun i => dy g (s.r i) (θ i) (s.p i) f) l (𝓝 0) := by
  obtain ⟨hx, hy⟩ := hxy h hs hf
  have hz := limAng ht hx hy
  rw [show ang t 0 0 = 0 by simp [ang]] at hz
  apply hz.congr
  intro i
  unfold dy ang
  ring

theorem atLim : Tendsto (fun i => mAt g (s.r i) (θ i) (s.p i)) l (𝓝 0) := by
  rw [← show turnA t 0 0 0 = 0 by simp [turnA]]
  exact limA ht (drLim h hs ht (h.jA hs)) (drLim h hs ht (h.jB hs)) (drLim h hs ht (h.jC hs))

theorem ctLim : Tendsto (fun i => mCt g (s.r i) (θ i) (s.p i)) l (𝓝 0) := by
  rw [← show turnC t 0 0 0 = 0 by simp [turnC]]
  exact limC ht (drLim h hs ht (h.jA hs)) (drLim h hs ht (h.jB hs)) (drLim h hs ht (h.jC hs))

theorem ayLim : Tendsto (fun i => mAy g (s.r i) (θ i) (s.p i)) l (𝓝 0) := by
  have ha := limA ht (dyLim h hs ht (h.jA hs)) (dyLim h hs ht (h.jB hs)) (dyLim h hs ht (h.jC hs))
  have he := ((h.mbLim hs ht).add (h.mcLim hs ht)).add ha
  rw [show -1 + 1 + turnA t 0 0 0 = 0 by simp [turnA]] at he
  exact he

theorem byLim : Tendsto (fun i => mBy g (s.r i) (θ i) (s.p i)) l (𝓝 0) := by
  have hb := limB ht (dyLim h hs ht (h.jA hs)) (dyLim h hs ht (h.jB hs)) (dyLim h hs ht (h.jC hs))
  have he := ((h.maLim hs ht).const_mul (-2)).add hb
  rw [show -2 * 0 + turnB t 0 0 0 = 0 by simp [turnB]] at he
  exact he

theorem azLim : Tendsto (fun i => mAz g (s.r i) (θ i) (s.p i)) l (𝓝 0) := by
  rw [← show turnA t 0 0 0 = 0 by simp [turnA]]
  exact limA ht ((h.jA hs).slope0 2) ((h.jB hs).slope0 2) ((h.jC hs).slope0 2)

theorem bzLim : Tendsto (fun i => mBz g (s.r i) (θ i) (s.p i)) l (𝓝 0) := by
  rw [← show turnB t 0 0 0 = 0 by simp [turnB]]
  exact limB ht ((h.jA hs).slope0 2) ((h.jB hs).slope0 2) ((h.jC hs).slope0 2)

end End
end TruthMines.Results.WeakStationaryEnd
