module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseArc
public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseVanishing

/-!
# Linearized drift and angular transport matrix, common to both moments
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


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


end TruthMines.SubextremalKerrHorizonGluing.Pulse
