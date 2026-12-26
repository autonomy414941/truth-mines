module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseCurvature

/-!
# Killing weights of the double-null jet coefficients
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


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


end TruthMines.SubextremalKerrHorizonGluing.Pulse
