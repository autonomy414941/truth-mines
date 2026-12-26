module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseInput

/-!
# Moment of the first transverse shift from the torsion constraint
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

def dR (J V : DoubleNullJetData4) (i j : Fin 4) (z : Vec4) :=
  linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J V) z i j

lemma Pair.lapse_prod {G : Family} {f v : Vec4 → ℝ} {n : ℕ}
    (h : Pair κ μ o n (κ/2) G f v) (c : ℝ) :
    Pair κ μ o n κ (fun x z => c * G x z ^ 2) (fun z => c * f z ^ 2)
      (fun z => 2*c * f z * v z) := by
  apply (((h.pow 2).scale c).reindex (by push_cast; ring)).response
  intro z
  norm_num
  ring

lemma Input.start (a : Input κ μ o F J V) (hc : V.toStage0 = V) :
    Profile κ μ o 3 (fun x => (F x).toStage0) J.toStage0 V := by
  rw [← hc]
  exact ⟨a.om,a.xx,a.xy,a.yy,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,
    Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,Pair.zero,
    Pair.zero,Pair.zero,Pair.zero⟩

lemma Admissible.start (h : Admissible o J) : Admissible o J.toStage0 :=
  ⟨h.face,h.lapse,h.xx,h.det⟩

def shiftSource (J : DoubleNullJetData4) (P : Vec4 → ℝ) (i : Fin 4) (z : Vec4) :=
  drift J z * P z - 4 * J.Ω₀ z ^ 2 * R J.toStage0 1 i z

def dShift (J V : DoubleNullJetData4) (P : Vec4 → ℝ) (i : Fin 4) (μ : ℝ) (z : Vec4) :=
  (dDrift J V z * P z -
      4 * J.Ω₀ z ^ 2 * dR J.toStage0 V 1 i z -
      8 * J.Ω₀ z * V.Ω₀ z * R J.toStage0 1 i z) / μ

theorem Input.shift_moment (a : Input κ μ o F J V) (hc : V.toStage0 = V)
    (hμ : μ ≠ 0) {G' : DoubleNullJetData4 → Vec4 → ℝ} {P U : Vec4 → ℝ}
    (p : Pair κ μ o 3 κ (fun x => G' (F x)) P U) (closed : Closed κ o (fun x => G' (F x)))
    {i : Fin 4} (hi : i ≠ 0)
    (he : ∀ J, Vacuum J → ∀ z ∈ strip, z 0 = 0 →
      pderiv4 1 (G' J) z = shiftSource J (G' J) i z) :
    ∀ᶠ z in 𝓝 o, z 0 = 0 → U z = dShift J V P i μ z := by
  have hr := ((a.start hc).ricci a.good.start 1 i).reindex (e := 0) (by simp [rate,hi])
  have hΩ := (a.om.lapse_prod 4).lower (by decide : 1 ≤ 3)
  have hs := (hΩ.mul hr).reindex (add_zero _)
  have hg := ((a.drift_response.lower (by decide : 1 ≤ 2)).mul
    (p.lower (by decide : 1 ≤ 3))).reindex (zero_add _)
  have hq := p.transport (hg.sub hs) (Along.of_strip a.center (a.vac.mono
    fun _ hx => he _ hx)) closed
  filter_upwards [hq] with z hz h₀
  rw [dShift,eq_div_iff hμ]
  unfold dR R
  linear_combination hz h₀

lemma solve_shift {a b c x y u v : ℝ} (hd : a*c - b^2 ≠ 0)
    (h₁ : a*x + b*y = -u) (h₂ : b*x + c*y = -v) :
    x = -(c*u-b*v)/(a*c-b^2) ∧ y = -(-b*u+a*v)/(a*c-b^2) := by
  constructor <;> rw [eq_div_iff hd]
  · linear_combination c*h₁ - b*h₂
  · linear_combination a*h₂ - b*h₁


end TruthMines.SubextremalKerrHorizonGluing.Pulse
