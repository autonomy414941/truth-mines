module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ShearMoment

/-!
# The first resonance and the intermediate second-stage step
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {b μ : ℝ} {hb : |b| < 1} {c : Bool} {o : Vec4}
    {F : ℝ → DoubleNullJetData4} {V : DoubleNullJetData4}

lemma triple_at (x y w : Vec4 → ℝ) (i : Fin 3) (z : Vec4) :
    triple x y w i z = ![x z, y z, w z] i := by
  fin_cases i <;> rfl

lemma firstDrive_eq (b : ℝ) (hb : |b| < 1) (c : Bool) (V : DoubleNullJetData4)
    (z : Vec4) (i : Fin 3) :
    firstDrive (unitKerrVacJet b hb c) V V i (projH4 z) = linStage2RHS b hb c V z i := by
  simp only [firstDrive,dSweep,K,triple_at,dA,linStage2RHS,linStage2Mat4,angularR,R,dAngular,dR,projH4_idem]

lemma Anchored.measure (a : Anchored (unitKerrKappa b) μ o F (unitKerrVacJet b hb c) V)
    (hm : μ ≠ 0) (i : Fin 3) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 →
      moment (unitKerrKappa b) (unitKerrKappa b + μ) (pd 1 (fun x => K (F x) i)) z =
        linStage2RHS b hb c (linStage1Step μ b hb c V) z i := by
  filter_upwards [a.measure_k (a.first hm) i] with z hz h₀
  rw [hz h₀,← firstDrive_eq,projH4_eq_self h₀]
  rfl

/-- The terminal jump is independent of the intermediate value of K. -/
theorem Anchored.first_terminal
    (a : Anchored (unitKerrKappa b) (-unitKerrKappa b) o F (unitKerrVacJet b hb c) V)
    (i : Fin 3) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 →
      variation (fun x => K (F x) i) (boost (unitKerrKappa b) (1/4) z) -
      variation (fun x => K (F x) i) (boost (unitKerrKappa b) (-(1/4)) z) =
        linStage2RHS b hb c (linStage1Step (-unitKerrKappa b) b hb c V) z i := by
  have hm := neg_ne_zero.mpr (unitKerrKappa_pos hb).ne'
  filter_upwards [a.measure hm i,(a.k i).reg.near] with z hz hr h₀
  rw [terminal (n := 2) hr h₀,add_sub_cancel_left]
  simpa using hz h₀

lemma Anchored.bulk_k
    (a : Anchored (unitKerrKappa b) (-2*unitKerrKappa b) o F (unitKerrVacJet b hb c) V)
    (i : Fin 3) (hc : Closed (unitKerrKappa b) o (fun x => K (F x) i)) :
    Pair (unitKerrKappa b) (-2*unitKerrKappa b) o 3 (unitKerrKappa b) (fun x => K (F x) i)
      (K (unitKerrVacJet b hb c) i)
      (fun z => linStage2RHS b hb c (linStage1Step (-2*unitKerrKappa b) b hb c V) z i /
        (-unitKerrKappa b)) := by
  have hn := (unitKerrKappa_pos hb).ne'
  have hm := mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0) hn
  have he : unitKerrKappa b + -2*unitKerrKappa b = -unitKerrKappa b := by ring
  have hu : ∀ᶠ z in 𝓝 o, z 0 = 0 →
      moment (unitKerrKappa b) (unitKerrKappa b + -2*unitKerrKappa b) (fun x => K (F x) i) z =
        linStage2RHS b hb c (linStage1Step (-2*unitKerrKappa b) b hb c V) z i /
          (-unitKerrKappa b) := by
    filter_upwards [a.measure hm i,(a.k i).reg.near,hc] with z hz hr hcl h₀
    rw [eq_div_iff (neg_ne_zero.mpr hn),← hz h₀,
      bulk _ (n := 2) hr h₀ (hcl h₀).1 (hcl h₀).2,he,mul_comm]
  have hv := ((a.k i).pair (-2*unitKerrKappa b)).extend a.center.face (a.k i).proj hu
  apply hv.response
  intro z
  simp only [linStage2RHS,projH4_idem]

theorem Anchored.second
    (a : Anchored (unitKerrKappa b) (-2*unitKerrKappa b) o F (unitKerrVacJet b hb c) V)
    (hc : ∀ i, Closed (unitKerrKappa b) o (fun x => K (F x) i)) :
    Profile (unitKerrKappa b) (-2*unitKerrKappa b) o 3
      (fun x => (F x).toStage2) (unitKerrVacJet b hb c).toStage2
      (linStage2Step b hb c (linStage1Step (-2*unitKerrKappa b) b hb c V)) := by
  have h := a.first (mul_ne_zero (by norm_num) (unitKerrKappa_pos hb).ne')
  exact ⟨h.lapse,h.g22,h.g23,h.g33,h.b12,h.b13,a.bulk_k 0 (hc 0),a.bulk_k 1 (hc 1),
    a.bulk_k 2 (hc 2),Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,
    Pair.zero,Pair.zero,Pair.zero⟩


end TruthMines.SubextremalKerrHorizonGluing.Pulse
