module

public import TruthMines.Results.SubextremalKerrHorizonGluing.FirstResonance

/-!
# The first transverse lapse at the second resonance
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

lemma Reading.bulk {G : Family} {d : ℝ} {f : Vec4 → ℝ}
    (h : Reading κ o d G f) (h₀ : o 0 = 0) (hc : Closed κ o G) {s g v : Vec4 → ℝ}
    {T : Family} {m : ℕ} (hT : Pair κ μ o m d T g v)
    (he : Along κ o (pd 1 G) T) (hn : d+μ ≠ 0) (hs : ∀ z, s z = v z / (d+μ)) :
    Pair κ μ o 3 d G f (fun z => s (projH4 z)) := by
  have hp := h.pair μ
  have hq := hp.transport hT he hc
  apply hp.extend h₀ h.proj
  filter_upwards [hq] with z hz hface
  rw [hs,eq_div_iff hn,mul_comm,hz hface]

lemma Arc.lapse_drive {W : DoubleNullJetData4} (a : Arc κ o F J)
    (h : Profile κ μ o 3 (fun x => (F x).toStage2) J.toStage2 W) :
    Pair κ μ o 1 κ (fun x z => 1/2 * R (F x).toStage2 0 1 z)
      (fun z => 1/2 * R J.toStage2 0 1 z) (fun z => 1/2 * dR J.toStage2 W 0 1 z) := by
  have hh : Admissible o J.toStage2 :=
    ⟨a.good.face,a.good.lapse,a.good.xx,a.good.det⟩
  exact ((h.ricci hh 0 1).reindex (e := κ) (by simp [rate])).scale (1/2)

lemma Arc.lapse_eq (a : Arc κ o F J) :
    Along κ o (pd 1 (fun x => (F x).w1)) (fun x z => 1/2 * R (F x).toStage2 0 1 z) :=
  Along.of_strip a.center (a.vac.mono fun _ hx _ hz h₀ => hx.firstLapse hz h₀)

theorem Arc.lapse_terminal {W : DoubleNullJetData4} (a : Arc κ o F J)
    (h : Profile κ (-κ) o 3 (fun x => (F x).toStage2) J.toStage2 W) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 →
      variation (fun x => (F x).w1) (boost κ (1/4) z) =
        variation (fun x => (F x).w1) (boost κ (-(1/4)) z) + 1/2 * dR J.toStage2 W 0 1 z :=
  (a.w1.pair (-κ)).extract (a.lapse_drive h) a.lapse_eq (add_neg_cancel _)

theorem Arc.third {b : ℝ} {hb : |b| < 1} {c : Bool} {W : DoubleNullJetData4}
    (a : Arc (unitKerrKappa b) o F (unitKerrVacJet b hb c))
    (h : Profile (unitKerrKappa b) (-2*unitKerrKappa b) o 3
      (fun x => (F x).toStage2) (unitKerrVacJet b hb c).toStage2 W)
    (hc : Closed (unitKerrKappa b) o (fun x => (F x).w1)) :
    Profile (unitKerrKappa b) (-2*unitKerrKappa b) o 3
      (fun x => (F x).toStage3) (unitKerrVacJet b hb c).toStage3
      (linStage3Step b hb c W) := by
  have he : unitKerrKappa b + -2*unitKerrKappa b = -unitKerrKappa b := by ring
  have hn := neg_ne_zero.mpr (unitKerrKappa_pos hb).ne'
  let f := fun z => 1/2 * dR (unitKerrVacJet b hb c).toStage2 W 0 1 z / (-unitKerrKappa b)
  have hw := a.w1.bulk a.center.face hc (a.lapse_drive h) a.lapse_eq
    (he.symm ▸ hn) (s := f) (by intro z; rw [he])
  have hw' := hw.response (v := (linStage3Step b hb c W).w1) (fun z => by
    simp only [linStage3Step,zero_mul,sub_zero]; rfl)
  exact ⟨h.lapse,h.g22,h.g23,h.g33,h.b12,h.b13,h.k22,h.k23,h.k33,hw',
    Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero⟩


end TruthMines.SubextremalKerrHorizonGluing.Pulse
