module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseCurvature

/-!
# Killing weights and the linearized Ricci tensor
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness

/-! ## Killing weights of the double-null jet coefficients -/

section PulseJet

variable {κ μ d e : ℝ} {n m : ℕ} {o z : Vec4}
    {F G : Family} {f g u v : Vec4 → ℝ}

lemma Pair.at_zero (h : Pair κ μ o n d F f u) (h₀ : o 0 = 0) :
    Pair κ μ o n d (fun x z => F x (projH4 z)) (fun z => f (projH4 z))
      (fun z => u (projH4 z)) := by
  have ha : Pair κ μ (projH4 o) n d F f u := by rw [projH4_eq_self h₀]; exact h
  exact ha.proj

lemma Pair.fixed_mul (h : Pair κ μ o n d F f (fun _ => 0))
    (k : Pair κ μ o n e G g v) {p : ℝ} (he : d + e = p) :
    Pair κ μ o n p (fun x z => F x z * G x z) (fun z => f z * g z)
      (fun z => f z * v z) := by
  simpa only [zero_mul,zero_add] using (h.mul k).reindex he

lemma Pair.normal_pow (c : ℝ) (p : ℕ) :
    Pair κ μ o n (p * -κ) (fun _ z => c * z 0 ^ p) (fun z => c * z 0 ^ p) (fun _ => 0) := by
  simpa only [mul_zero] using
    ((normal (κ := κ) (μ := μ) (o := o) (n := n)).pow p).scale c

lemma Pair.times (h : Pair κ μ o n 0 F f u) (k : Pair κ μ o n 0 G g v) :
    Pair κ μ o n 0 (fun x z => F x z * G x z) (fun z => f z * g z)
      (fun z => u z * g z + f z * v z) :=
  (h.mul k).reindex (zero_add _)

/-- All entries of a truncated jet use one of four integer weights,
except for the square root defining the lapse. -/
structure Profile (κ μ : ℝ) (o : Vec4) (n : ℕ) (F : ℝ → DoubleNullJetData4)
    (J V : DoubleNullJetData4) : Prop where
  lapse : Pair κ μ o n (κ/2) (fun x => (F x).Ω₀) J.Ω₀ V.Ω₀
  g22 : Pair κ μ o n 0 (fun x => (F x).g22) J.g22 V.g22
  g23 : Pair κ μ o n 0 (fun x => (F x).g23) J.g23 V.g23
  g33 : Pair κ μ o n 0 (fun x => (F x).g33) J.g33 V.g33
  b12 : Pair κ μ o n κ (fun x => (F x).b12) J.b12 V.b12
  b13 : Pair κ μ o n κ (fun x => (F x).b13) J.b13 V.b13
  k22 : Pair κ μ o n κ (fun x => (F x).k22) J.k22 V.k22
  k23 : Pair κ μ o n κ (fun x => (F x).k23) J.k23 V.k23
  k33 : Pair κ μ o n κ (fun x => (F x).k33) J.k33 V.k33
  w1 : Pair κ μ o n κ (fun x => (F x).w1) J.w1 V.w1
  b22 : Pair κ μ o n (2*κ) (fun x => (F x).b22) J.b22 V.b22
  b23 : Pair κ μ o n (2*κ) (fun x => (F x).b23) J.b23 V.b23
  h22 : Pair κ μ o n (2*κ) (fun x => (F x).h22) J.h22 V.h22
  h23 : Pair κ μ o n (2*κ) (fun x => (F x).h23) J.h23 V.h23
  h33 : Pair κ μ o n (2*κ) (fun x => (F x).h33) J.h33 V.h33
  w2 : Pair κ μ o n (2*κ) (fun x => (F x).w2) J.w2 V.w2
  b32 : Pair κ μ o n (3*κ) (fun x => (F x).b32) J.b32 V.b32
  b33 : Pair κ μ o n (3*κ) (fun x => (F x).b33) J.b33 V.b33
  tau3 : Pair κ μ o n (3*κ) (fun x => (F x).tau3) J.tau3 V.tau3

variable {κ μ : ℝ} {o : Vec4} {n : ℕ}
    {F : ℝ → DoubleNullJetData4} {J V : DoubleNullJetData4}

def dOmega (J V : DoubleNullJetData4) (z : Vec4) : ℝ :=
  let p := projH4 z
  let u := z 0
  V.Ω₀ p * Real.exp (u * J.w1 p + 1/2*u^2*J.w2 p) +
    jetOmega4 J z * (u * V.w1 p + 1/2*u^2*V.w2 p)

lemma Profile.omega (h : Profile κ μ o n F J V) (h₀ : o 0 = 0) :
    Pair κ μ o n (κ/2) (fun x => jetOmega4 (F x)) (jetOmega4 J) (dOmega J V) := by
  have a := Pair.normal.fixed_mul (h.w1.at_zero h₀) (p := 0) (by ring)
  have b := (Pair.normal_pow (1/2) 2).fixed_mul (h.w2.at_zero h₀) (p := 0) (by norm_num)
  apply (((h.lapse.at_zero h₀).mul (a.add b).exp).reindex (add_zero _)).response
  intro z
  unfold dOmega jetOmega4
  dsimp
  ring

lemma beta {A B C : Family} {a b c r s t : Vec4 → ℝ}
    (h₀ : o 0 = 0) (ha : Pair κ μ o n κ A a r) (hb : Pair κ μ o n (2*κ) B b s)
    (hc : Pair κ μ o n (3*κ) C c t) :
    Pair κ μ o n 0
      (fun x z => z 0 * A x (projH4 z) + 1/2 * z 0 ^ 2 * B x (projH4 z) +
        1/6 * z 0 ^ 3 * C x (projH4 z))
      (fun z => z 0 * a (projH4 z) + 1/2 * z 0 ^ 2 * b (projH4 z) +
        1/6 * z 0 ^ 3 * c (projH4 z))
      (fun z => z 0 * r (projH4 z) + 1/2 * z 0 ^ 2 * s (projH4 z) +
        1/6 * z 0 ^ 3 * t (projH4 z)) :=
  ((Pair.normal.fixed_mul (ha.at_zero h₀) (p := 0) (by ring)).add
    ((Pair.normal_pow (1/2) 2).fixed_mul (hb.at_zero h₀) (by norm_num))).add
    ((Pair.normal_pow (1/6) 3).fixed_mul (hc.at_zero h₀) (by norm_num))

lemma gamma {A B C : Family} {a b c r s t : Vec4 → ℝ}
    (h : Profile κ μ o n F J V) (h₀ : o 0 = 0) (ha : Pair κ μ o n 0 A a r)
    (hb : Pair κ μ o n κ B b s) (hc : Pair κ μ o n (2*κ) C c t) :
    Pair κ μ o n 0
      (fun x z => A x (projH4 z) + z 0 * B x (projH4 z) + 1/2 * z 0^2 * C x (projH4 z) +
        1/12 * z 0^3 * (F x).tau3 (projH4 z) * A x (projH4 z))
      (fun z => a (projH4 z) + z 0 * b (projH4 z) + 1/2 * z 0^2 * c (projH4 z) +
        1/12 * z 0^3 * J.tau3 (projH4 z) * a (projH4 z))
      (fun z => r (projH4 z) + z 0 * s (projH4 z) + 1/2 * z 0^2 * t (projH4 z) +
        1/12 * z 0^3 * (V.tau3 (projH4 z) * a (projH4 z) + J.tau3 (projH4 z) * r (projH4 z))) := by
  have hb' := Pair.normal.fixed_mul (hb.at_zero h₀) (p := 0) (by ring)
  have hc' := (Pair.normal_pow (1/2) 2).fixed_mul (hc.at_zero h₀) (p := 0) (by norm_num)
  have ht := (Pair.normal_pow (1/12) 3).fixed_mul (h.tau3.at_zero h₀) (p := 0) (by norm_num)
  apply ((((ha.at_zero h₀).add hb').add hc').add (ht.times (ha.at_zero h₀))).response
  intro z
  ring

end PulseJet

/-! ## From measured jet components to the linearized Ricci tensor -/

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
