module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftMoment

/-!
# The torsion moment determines the first-stage eigenmode
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {κ μ : ℝ} {o : Vec4} {F : ℝ → DoubleNullJetData4}
    {J V : DoubleNullJetData4}

structure Anchored (κ μ : ℝ) (o : Vec4) (F : ℝ → DoubleNullJetData4)
    (J V : DoubleNullJetData4) : Prop extends Input κ μ o F J V where
  cut : V.toStage0 = V
  left : Closed κ o (fun x => stage1P2 (F x))
  right : Closed κ o (fun x => stage1P3 (F x))

def shiftX (J V : DoubleNullJetData4) (μ : ℝ) (z : Vec4) :=
  dShift J V (stage1P2 J) 2 μ z + V.g22 z * J.b12 z + V.g23 z * J.b13 z

def shiftY (J V : DoubleNullJetData4) (μ : ℝ) (z : Vec4) :=
  dShift J V (stage1P3 J) 3 μ z + V.g23 z * J.b12 z + V.g33 z * J.b13 z

lemma Arc.det_ne (a : Arc κ o F J) :
    ∀ᶠ z in 𝓝 o, J.g22 z * J.g33 z - J.g23 z ^ 2 ≠ 0 := by
  have hc := ((a.g22.pair 0).base_smooth.continuousAt.mul
    (a.g33.pair 0).base_smooth.continuousAt).sub ((a.g23.pair 0).base_smooth.continuousAt.pow 2)
  exact hc.eventually_ne a.good.det.ne'

lemma Anchored.shift (a : Anchored κ μ o F J V) (hm : μ ≠ 0) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 →
      moment κ (κ+μ) (fun x => (F x).b12) z =
        -(J.g33 z * shiftX J V μ z - J.g23 z * shiftY J V μ z) /
          (J.g22 z * J.g33 z - J.g23 z ^ 2) ∧
      moment κ (κ+μ) (fun x => (F x).b13) z =
        -(-J.g23 z * shiftX J V μ z + J.g22 z * shiftY J V μ z) /
          (J.g22 z * J.g33 z - J.g23 z ^ 2) := by
  have hx := a.b12.pair μ
  have hy := a.b13.pair μ
  have hp := (((a.xx.mul hx).add (a.xy.mul hy)).neg).reindex (zero_add _)
  have hq := (((a.xy.mul hx).add (a.yy.mul hy)).neg).reindex (zero_add _)
  have hu := a.shift_moment a.cut hm (G' := stage1P2) (P := stage1P2 J) hp
    a.left (i := 2) (by decide) (fun _ h _ hz h₀ => (h.shift hz h₀).1)
  have hv := a.shift_moment a.cut hm (G' := stage1P3) (P := stage1P3 J) hq
    a.right (i := 3) (by decide) (fun _ h _ hz h₀ => (h.shift hz h₀).2)
  filter_upwards [hu,hv,a.det_ne] with z hu' hv' hd h₀
  refine solve_shift hd ?_ ?_
  · unfold shiftX
    linear_combination -(hu' h₀)
  · unfold shiftY
    linear_combination -(hv' h₀)

theorem Anchored.first {b : ℝ} {hb : |b| < 1} {c : Bool}
    (a : Anchored (unitKerrKappa b) μ o F (unitKerrVacJet b hb c) V) (hm : μ ≠ 0) :
    Profile (unitKerrKappa b) μ o 3 (fun x => (F x).toStage1) (unitKerrVacJet b hb c).toStage1
      (linStage1Step μ b hb c V) := by
  have h := a.shift hm
  have hx := (a.b12.pair μ).extend a.center.face a.b12.proj
    (h.mono fun _ hz h₀ => (hz h₀).1)
  have hy := (a.b13.pair μ).extend a.center.face a.b13.proj
    (h.mono fun _ hz h₀ => (hz h₀).2)
  exact ⟨a.om,a.xx,a.xy,a.yy,hx,hy,Pair.zero,Pair.zero,Pair.zero,Pair.zero,
    Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero⟩


end TruthMines.SubextremalKerrHorizonGluing.Pulse
