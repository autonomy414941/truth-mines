module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LapseMoment

/-!
# The algebraic second shift on the pure shear channel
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

def bX (J W : DoubleNullJetData4) (z : Vec4) :=
  4 * J.Ω₀ z ^ 2 * dR J.toStage3 W 0 2 z + W.g22 z * J.b22 z + W.g23 z * J.b23 z

def bY (J W : DoubleNullJetData4) (z : Vec4) :=
  4 * J.Ω₀ z ^ 2 * dR J.toStage3 W 0 3 z + W.g23 z * J.b22 z + W.g33 z * J.b23 z

lemma Arc.secondShift (a : Arc κ o F J)
    (h : Profile κ μ o 3 (fun x => (F x).toStage3) J.toStage3 V)
    (hΩ : ∀ z, V.Ω₀ z = 0) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 →
      moment κ (2*κ+μ) (fun x => (F x).b22) z =
        -(J.g33 z * bX J V z - J.g23 z * bY J V z) / (J.g22 z * J.g33 z - J.g23 z ^ 2) ∧
      moment κ (2*κ+μ) (fun x => (F x).b23) z =
        -(-J.g23 z * bX J V z + J.g22 z * bY J V z) / (J.g22 z * J.g33 z - J.g23 z ^ 2) := by
  have ha : Admissible o J.toStage3 :=
    ⟨a.good.face,a.good.lapse,a.good.xx,a.good.det⟩
  have hl := ((h.lapse.lapse_prod 4).lower (by decide : 1 ≤ 3))
  have hr (i : Fin 4) (hi : i ≠ 0) :=
    (hl.mul ((h.ricci ha 0 i).reindex (e := κ) (by simp [rate,hi]))).neg.reindex
      (e := 2*κ) (by ring)
  have hx := a.b22.pair μ
  have hy := a.b23.pair μ
  have u := ((h.g22.mul hx).add (h.g23.mul hy)).reindex (zero_add _)
  have v := ((h.g23.mul hx).add (h.g33.mul hy)).reindex (zero_add _)
  have hu := u.identify (hr 2 (by decide))
    (Along.of_strip a.center (a.vac.mono fun _ ha _ hz h₀ => (ha.secondShift hz h₀).1))
  have hv := v.identify (hr 3 (by decide))
    (Along.of_strip a.center (a.vac.mono fun _ ha _ hz h₀ => (ha.secondShift hz h₀).2))
  filter_upwards [hu,hv,a.det_ne] with z ha hb hd h₀
  specialize ha h₀
  specialize hb h₀
  simp only [hΩ,mul_zero,zero_mul,zero_add,DoubleNullJetData4.toStage3] at ha hb
  refine solve_shift hd ?_ ?_
  · simp only [bX,dR,DoubleNullJetData4.toStage3]
    linear_combination ha
  · simp only [bY,dR,DoubleNullJetData4.toStage3]
    linear_combination hb

theorem Arc.fourth {b : ℝ} {hb : |b| < 1} {c : Bool}
    (a : Arc (unitKerrKappa b) o F (unitKerrVacJet b hb c))
    (h : Profile (unitKerrKappa b) μ o 3
      (fun x => (F x).toStage3) (unitKerrVacJet b hb c).toStage3 V)
    (hΩ : ∀ z, V.Ω₀ z = 0) :
    Profile (unitKerrKappa b) μ o 3
      (fun x => (F x).toStage4) (unitKerrVacJet b hb c).toStage4 (linStage4Step b hb c V) := by
  have hp := a.secondShift h hΩ
  have hx := (a.b22.pair μ).extend a.center.face a.b22.proj
    (hp.mono fun _ hz h₀ => (hz h₀).1)
  have hy := (a.b23.pair μ).extend a.center.face a.b23.proj
    (hp.mono fun _ hz h₀ => (hz h₀).2)
  exact ⟨h.lapse,h.g22,h.g23,h.g33,h.b12,h.b13,h.k22,h.k23,h.k33,h.w1,
    hx,hy,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero⟩


end TruthMines.SubextremalKerrHorizonGluing.Pulse
