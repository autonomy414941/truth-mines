module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseJet

/-!
# From measured jet components to the linearized Ricci tensor
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


lemma Pair.mixed {κ μ : ℝ} {o : Vec4} {n : ℕ} {A B C D : Family}
    {a b c d r s t u : Vec4 → ℝ} (ha : Pair κ μ o n 0 A a r)
    (hb : Pair κ μ o n 0 B b s) (hc : Pair κ μ o n 0 C c t) (hd : Pair κ μ o n 0 D d u) :
    Pair κ μ o n 0 (fun x z => -(A x z * B x z + C x z * D x z))
      (fun z => -(a z * b z + c z * d z))
      (fun z => -(r z * b z + a z * s z + t z * d z + c z * u z)) := by
  apply ((ha.times hb).add (hc.times hd)).neg.response
  intro z
  ring

lemma Pair.energy {κ μ : ℝ} {o : Vec4} {n : ℕ} {A B C D E : Family}
    {a b c d e r s t u v : Vec4 → ℝ} (ha : Pair κ μ o n 0 A a r)
    (hb : Pair κ μ o n 0 B b s) (hc : Pair κ μ o n 0 C c t)
    (hd : Pair κ μ o n 0 D d u) (he : Pair κ μ o n 0 E e v) :
    Pair κ μ o n 0 (fun x z => A x z * D x z ^ 2 + 2 * B x z * D x z * E x z + C x z * E x z ^ 2)
      (fun z => a z * d z ^ 2 + 2 * b z * d z * e z + c z * e z ^ 2)
      (fun z => r z * d z ^ 2 + 2 * a z * d z * u z +
        2 * s z * d z * e z + 2 * b z * u z * e z + 2 * b z * d z * v z +
        t z * e z ^ 2 + 2 * c z * e z * v z) := by
  have hd' := (hd.pow 2).reindex (mul_zero _)
  have he' := (he.pow 2).reindex (mul_zero _)
  apply (((ha.times hd').add (((hb.scale 2).times hd).times he)).add (hc.times he')).response
  intro z
  norm_num
  ring

lemma Pair.lapse_sq {κ μ : ℝ} {o : Vec4} {n : ℕ} {F : Family} {f u : Vec4 → ℝ}
    (h : Pair κ μ o n (κ/2) F f u) :
    Pair κ μ o n κ (fun x z => -2 * F x z ^ 2) (fun z => -2 * f z ^ 2)
      (fun z => -4 * f z * u z) := by
  apply (((h.pow 2).scale (-2)).reindex (by push_cast; ring)).response
  intro z
  norm_num
  ring

variable {κ μ : ℝ} {o : Vec4} {n : ℕ}
    {F : ℝ → DoubleNullJetData4} {J V : DoubleNullJetData4}

structure Admissible (o : Vec4) (J : DoubleNullJetData4) : Prop where
  face : o 0 = 0
  lapse : 0 < J.Ω₀ o
  xx : 0 < J.g22 o
  det : 0 < J.g22 o * J.g33 o - J.g23 o ^ 2

lemma Admissible.nonsing (a : Admissible o J) : (jetDoubleNullMetric4 J o).det ≠ 0 := by
  rw [jetDoubleNullMetric4_at_zero J a.face]
  apply ne_of_lt
  apply IsLorentzianMatrix4.det_neg
  exact isLorentzianMatrix4_doubleNullMetric4 (z := o)
    (Ω := fun _ => J.Ω₀ o) (β2 := fun _ => 0) (β3 := fun _ => 0)
    (γ22 := fun _ => J.g22 o) (γ23 := fun _ => J.g23 o) (γ33 := fun _ => J.g33 o)
    a.lapse.ne' a.xx a.det

lemma Profile.metric (h : Profile κ μ o n F J V) (a : Admissible o J) :
    Metric κ μ o n (fun x => jetDoubleNullMetric4 (F x))
      (jetDoubleNullMetric4 J) (linJetMetric4 J V) := by
  have hΩ := (h.omega a.face).lapse_sq
  have hx := beta a.face h.b12 h.b22 h.b32
  have hy := beta a.face h.b13 h.b23 h.b33
  have hxx := gamma h a.face h.g22 h.k22 h.h22
  have hxy := gamma h a.face h.g23 h.k23 h.h23
  have hyy := gamma h a.face h.g33 h.k33 h.h33
  have htx := hxx.mixed hx hxy hy
  have hty := hxy.mixed hx hyy hy
  have htt := hxx.energy hxy hyy hx hy
  refine ⟨fun i j => ?_,a.nonsing⟩
  fin_cases i <;> fin_cases j <;> simp [rate]
  · exact Pair.zero
  · exact hΩ
  · exact Pair.zero
  · exact Pair.zero
  · exact hΩ
  · exact htt
  · exact htx
  · exact hty
  · exact Pair.zero
  · exact htx
  · exact hxx
  · exact hxy
  · exact Pair.zero
  · exact hty
  · exact hxy
  · exact hyy

theorem Profile.ricci (h : Profile κ μ o (n+2) F J V) (a : Admissible o J)
    (i j : Fin 4) :
    Pair κ μ o n (rate κ i + rate κ j)
      (fun x z => ricci4 (jetDoubleNullMetric4 (F x)) z i j)
      (fun z => ricci4 (jetDoubleNullMetric4 J) z i j)
      (fun z => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J V) z i j) :=
  (h.metric a).ricci i j


end TruthMines.SubextremalKerrHorizonGluing.Pulse
