module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CurvatureBudget
public import TruthMines.Results.SubextremalKerrHorizonGluing.JetProjection

/-!
# The double-null metric and its inverse in the jet filtration
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

/-- Uniform nondegeneracy is needed only on the initial face. -/
structure Gauge (P : Patch) (s n : ℕ) (Ω B C L M N : Field X) : Prop where
  lapse : Budget P s n 0 Ω
  shiftX : Budget P s n (-1) B
  shiftY : Budget P s n (-1) C
  xx : Budget P s n 0 L
  xy : Budget P s n 0 M
  yy : Budget P s n 0 N
  pos : Lower P Ω
  det : Lower P (fun x z => L x z * N x z - M x z ^ 2)

variable {Ω B C L M N : Field X}

namespace Gauge

lemma metric (h : Gauge P s n Ω B C L M N) (i j : Fin 4) :
    Budget P s n (wt i + wt j - 2)
      (fun x z => doubleNullMetric4 (Ω x) (B x) (C x) (L x) (M x) (N x) z i j) := by
  have hv := h.lapse.square.scale (-2)
  have hx := ((h.xx.mul h.shiftX).add (h.xy.mul h.shiftY)).neg
  have hy := ((h.xy.mul h.shiftX).add (h.yy.mul h.shiftY)).neg
  have ht := ((h.xx.mul (h.shiftX.pow 2)).add
    (((h.xy.scale 2).mul h.shiftX).mul h.shiftY)).add (h.yy.mul (h.shiftY.pow 2))
  fin_cases i <;> fin_cases j
  · exact Budget.zero
  · exact hv
  · exact Budget.zero
  · exact Budget.zero
  · exact hv
  · exact ht
  · exact hx
  · exact hy
  · exact Budget.zero
  · exact hx
  · exact h.xx
  · exact h.xy
  · exact Budget.zero
  · exact hy
  · exact h.xy
  · exact h.yy

lemma inverse (h : Gauge P s n Ω B C L M N) (i j : Fin 4) :
    Budget P s n (2 - wt i - wt j)
      (fun x z => doubleNullInvMat4 (Ω x) (B x) (C x) (L x) (M x) (N x) z i j) := by
  have hd : Budget P s n 0 (fun x z => L x z * N x z - M x z ^ 2) :=
    (h.xx.mul h.yy).sub h.xy.square
  have hv := ((Budget.const 1).div (h.lapse.square.scale 2)
    ((Lower.const (by norm_num : (0:ℝ) < 2)).mul h.pos.sq)).neg
  have hx := hv.mul h.shiftX
  have hy := hv.mul h.shiftY
  have hm := h.xy.neg.div hd h.det
  fin_cases i <;> fin_cases j
  · exact Budget.zero
  · exact hv
  · exact hx
  · exact hy
  · exact hv
  · exact Budget.zero
  · exact Budget.zero
  · exact Budget.zero
  · exact hx
  · exact Budget.zero
  · exact h.yy.div hd h.det
  · exact hm
  · exact hy
  · exact Budget.zero
  · exact hm
  · exact h.xx.div hd h.det

theorem tensor (h : Gauge P s (n+1) Ω B C L M N) :
    Tensor P s (n+1)
      (fun x => doubleNullMetric4 (Ω x) (B x) (C x) (L x) (M x) (N x)) := by
  refine ⟨h.metric,fun i j => (h.inverse i j).congr ?_⟩
  have hd : Budget P s (n+1) 0 (fun x z => L x z * N x z - M x z ^ 2) :=
    (h.xx.mul h.yy).sub h.xy.square
  filter_upwards [h.lapse.regular.diff,hd.regular.diff,h.pos.pos,h.det.pos] with q hΩ hD p d
  filter_upwards [hΩ.continuousAt.eventually_ne p.ne',hD.continuousAt.eventually_ne d.ne']
    with z h₁ h₂
  rw [inv_doubleNullMetric4 h₁ h₂]

end Gauge

end TruthMines.SubextremalKerrHorizonGluing.Collar
