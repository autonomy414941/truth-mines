module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseTime
public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseArc

/-!
# The first transport response to a compact pulse
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness

/-! ## First-order factors with vanishing background -/

section PulseVanishing

variable {κ μ : ℝ} {o : Vec4} {n : ℕ}
    {F G : Family} {f g u v : Vec4 → ℝ}

namespace Pair

lemma nil_add (h : Pair κ μ o n 0 F (fun _ => 0) u)
    (k : Pair κ μ o n 0 G (fun _ => 0) v) :
    Pair κ μ o n 0 (fun x z => F x z + G x z) (fun _ => 0) (fun z => u z + v z) := by
  simpa only [add_zero] using h.add k

lemma nil_sub (h : Pair κ μ o n 0 F (fun _ => 0) u)
    (k : Pair κ μ o n 0 G (fun _ => 0) v) :
    Pair κ μ o n 0 (fun x z => F x z - G x z) (fun _ => 0) (fun z => u z - v z) := by
  simpa only [sub_zero] using h.sub k

lemma nil_neg (h : Pair κ μ o n 0 F (fun _ => 0) u) :
    Pair κ μ o n 0 (fun x z => -F x z) (fun _ => 0) (fun z => -u z) := by
  simpa only [neg_zero] using h.neg

lemma nil_mul (h : Pair κ μ o n 0 F f u)
    (k : Pair κ μ o n 0 G (fun _ => 0) v) :
    Pair κ μ o n 0 (fun x z => F x z * G x z) (fun _ => 0) (fun z => f z * v z) := by
  simpa only [mul_zero,zero_add] using h.mul k

lemma nil_left {d : ℝ} (h : Pair κ μ o n 0 F (fun _ => 0) u)
    (k : Pair κ μ o n d G g v) :
    Pair κ μ o n d (fun x z => F x z * G x z) (fun _ => 0) (fun z => u z * g z) := by
  simpa only [zero_mul,add_zero,zero_add] using h.mul k

lemma nil_div (h : Pair κ μ o n 0 F (fun _ => 0) u)
    (k : Pair κ μ o n 0 G g v) (hg : g o ≠ 0) :
    Pair κ μ o n 0 (fun x z => F x z / G x z) (fun _ => 0) (fun z => u z / g z) := by
  simpa only [div_eq_mul_inv,neg_zero] using h.nil_left (k.inv hg)

end Pair

end PulseVanishing

/-! ## Linearized drift and angular transport matrix, common to both moments -/

section PulseInput

structure Input (κ μ : ℝ) (o : Vec4) (F : ℝ → DoubleNullJetData4)
    (J V : DoubleNullJetData4) : Prop extends Arc κ o F J where
  om : Pair κ μ o 3 (κ/2) (fun x => (F x).Ω₀) J.Ω₀ V.Ω₀
  xx : Pair κ μ o 3 0 (fun x => (F x).g22) J.g22 V.g22
  xy : Pair κ μ o 3 0 (fun x => (F x).g23) J.g23 V.g23
  yy : Pair κ μ o 3 0 (fun x => (F x).g33) J.g33 V.g33

variable {κ μ : ℝ} {o : Vec4} {F : ℝ → DoubleNullJetData4}
    {J V : DoubleNullJetData4}

def dA (J V : DoubleNullJetData4) (i j : Fin 3) (z : Vec4) :=
  linStage2MatEntry (J.g22 z) (J.g23 z) (J.g33 z)
    (pderiv4 1 V.g22 z) (pderiv4 1 V.g23 z) (pderiv4 1 V.g33 z) i j

def dDrift (J V : DoubleNullJetData4) (z : Vec4) :=
  pderiv4 1 (fun w => 2 * V.Ω₀ w / J.Ω₀ w) z -
    (J.g33 z * pderiv4 1 V.g22 z + J.g22 z * pderiv4 1 V.g33 z -
      2 * J.g23 z * pderiv4 1 V.g23 z) / (2 * (J.g22 z * J.g33 z - J.g23 z ^ 2))

namespace Input

lemma determinant (a : Input κ μ o F J V) :
    ∃ w, Pair κ μ o 2 0 (fun x z => (F x).g22 z * (F x).g33 z - (F x).g23 z ^ 2)
      (fun z => J.g22 z * J.g33 z - J.g23 z ^ 2) w :=
  ⟨_,((a.xx.times a.yy).sub ((a.xy.pow 2).reindex (mul_zero _))).lower (by decide)⟩

lemma drift_response (a : Input κ μ o F J V) :
    Pair κ μ o 2 0 (fun x => drift (F x)) (fun _ => κ) (dDrift J V) := by
  have hΩ := a.om.log_rate a.lapse.proj a.good.lapse.ne'
  have p := (a.yy.lower (by decide : 2 ≤ 3)).nil_mul (a.xx.time_zero a.g22.proj)
  have q := (a.xx.lower (by decide : 2 ≤ 3)).nil_mul (a.yy.time_zero a.g33.proj)
  have r := ((a.xy.lower (by decide : 2 ≤ 3)).scale 2).nil_mul (a.xy.time_zero a.g23.proj)
  obtain ⟨_,hd⟩ := a.determinant
  have he := ((p.nil_add q).nil_sub r).nil_div (hd.scale 2)
    (mul_ne_zero (by norm_num) a.good.det.ne')
  have hv := hΩ.sub he
  rw [show (fun _ : Vec4 => 2*(κ/2)-0) = fun _ => κ from funext fun _ => by ring] at hv
  exact hv

lemma matrix (a : Input κ μ o F J V) (i j : Fin 3) :
    Pair κ μ o 2 0 (fun x => A (F x) i j) (fun _ => 0) (dA J V i j) := by
  have l := a.xx.lower (by decide : 2 ≤ 3)
  have m := a.xy.lower (by decide : 2 ≤ 3)
  have r := a.yy.lower (by decide : 2 ≤ 3)
  have x := a.xx.time_zero a.g22.proj
  have y := a.xy.time_zero a.g23.proj
  have z := a.yy.time_zero a.g33.proj
  obtain ⟨_,hd⟩ := a.determinant
  have hn : 4 * (J.g22 o * J.g33 o - J.g23 o ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) a.good.det.ne'
  have h := hd.scale 4
  fin_cases i <;> fin_cases j
  · exact (((l.nil_mul z).nil_add ((m.scale 2).nil_mul y)).nil_sub
      ((r.scale 2).nil_mul x)).nil_neg.nil_div h hn
  · exact (((l.scale (-4)).nil_mul y).nil_add ((m.scale 2).nil_mul x)).nil_neg.nil_div h hn
  · exact (l.nil_mul x).nil_neg.nil_div h hn
  · exact (((m.scale 2).nil_mul z).nil_sub (r.nil_mul y)).nil_neg.nil_div h hn
  · exact ((l.neg.nil_mul z).nil_sub (r.nil_mul x)).nil_neg.nil_div h hn
  · exact ((l.neg.nil_mul y).nil_add ((m.scale 2).nil_mul x)).nil_neg.nil_div h hn
  · exact (r.nil_mul z).nil_neg.nil_div h hn
  · exact (((m.scale 2).nil_mul z).nil_sub ((r.scale 4).nil_mul y)).nil_neg.nil_div h hn
  · exact ((((l.scale (-2)).nil_mul z).nil_add ((m.scale 2).nil_mul y)).nil_add
      (r.nil_mul x)).nil_neg.nil_div h hn

end Input

end PulseInput

/-! ## Moment of the first transverse shift from the torsion constraint -/

section ShiftMoment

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

end ShiftMoment

/-! ## The torsion moment determines the first-stage eigenmode -/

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
