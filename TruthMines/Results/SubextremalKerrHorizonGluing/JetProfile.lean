module

public import TruthMines.Results.SubextremalKerrHorizonGluing.GaugeBudget

/-!
# Nonlinear Ricci traces from the nineteen scalar null jets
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

variable {J : X → DoubleNullJetData4}

structure Seed (P : Patch) (s : ℕ) (Ω L M N : Field X) : Prop where
  lapse : Order P s 0 Ω
  xx : Order P s 0 L
  xy : Order P s 0 M
  yy : Order P s 0 N
  pos : Lower P Ω
  elliptic : Lower P L
  det : Lower P (fun x z => L x z * N x z - M x z ^ 2)

structure Profile (P : Patch) (s : ℕ) (J : X → DoubleNullJetData4) : Prop where
  seed : Seed P s (fun x => (J x).Ω₀) (fun x => (J x).g22)
    (fun x => (J x).g23) (fun x => (J x).g33)
  b12 : Order P s 1 (fun x => (J x).b12)
  b13 : Order P s 1 (fun x => (J x).b13)
  k22 : Order P s 2 (fun x => (J x).k22)
  k23 : Order P s 2 (fun x => (J x).k23)
  k33 : Order P s 2 (fun x => (J x).k33)
  w1 : Order P s 2 (fun x => (J x).w1)
  b22 : Order P s 3 (fun x => (J x).b22)
  b23 : Order P s 3 (fun x => (J x).b23)
  h22 : Order P s 4 (fun x => (J x).h22)
  h23 : Order P s 4 (fun x => (J x).h23)
  h33 : Order P s 4 (fun x => (J x).h33)
  w2 : Order P s 4 (fun x => (J x).w2)
  b32 : Order P s 5 (fun x => (J x).b32)
  b33 : Order P s 5 (fun x => (J x).b33)
  tau3 : Order P s 6 (fun x => (J x).tau3)

omit [NormedSpace ℝ X] in
lemma Lower.congr (hf : Lower P f) (h : ∀ᶠ q in P.near X, f q.1 q.2 = g q.1 q.2) :
    Lower P g := by
  obtain ⟨d,hd,hf⟩ := hf
  exact ⟨d,hd,(hf.and h).mono fun _ hq => hq.1.trans_eq hq.2⟩

namespace Profile

variable (hs : 9 ≤ s)
include hs

lemma omega {w u : Field X} (hf : Order P s 0 f) (hw : Order P s 2 w)
    (hu : Order P s 4 u) :
    Budget P s 3 0 (fun x z => f x (projH4 z) * Real.exp
      (z 0 * w x (projH4 z) + 1 / 2 * (z 0)^2 * u x (projH4 z))) := by
  have t : Budget P s 3 (-2) (fun (_ : X) z => z 0) := Budget.normal
  have h₁ := t.mul_as (hw.extend (n := 3) (by omega)) (c := 0) (by omega)
  have h₂ := ((t.pow 2).scale (1/2)).mul_as (hu.extend (n := 3) (by omega))
    (c := 0) (by norm_num)
  exact (hf.extend (n := 3) (by omega)).mul_as (h₁.add h₂).exp (by omega)

lemma beta {u v w : Field X} (hu : Order P s 1 u) (hv : Order P s 3 v)
    (hw : Order P s 5 w) :
    Budget P s 3 (-1) (fun x z =>
      z 0 * u x (projH4 z) + 1 / 2 * (z 0)^2 * v x (projH4 z) +
        1 / 6 * (z 0)^3 * w x (projH4 z)) := by
  have t : Budget P s 3 (-2) (fun (_ : X) z => z 0) := Budget.normal
  exact ((t.mul_as (hu.extend (by omega)) (c := -1) (by omega)).add
    (((t.pow 2).scale (1/2)).mul_as (hv.extend (by omega)) (by norm_num))).add
    (((t.pow 3).scale (1/6)).mul_as (hw.extend (by omega)) (by norm_num))

lemma gamma {u v w : Field X} (hf : Order P s 0 f) (hu : Order P s 2 u)
    (hv : Order P s 4 v) (hw : Order P s 6 w) :
    Budget P s 3 0 (fun x z =>
      f x (projH4 z) + z 0 * u x (projH4 z) + 1 / 2 * (z 0)^2 * v x (projH4 z) +
      1 / 12 * (z 0)^3 * w x (projH4 z) * f x (projH4 z)) := by
  have t : Budget P s 3 (-2) (fun (_ : X) z => z 0) := Budget.normal
  have p := hf.extend (n := 3) (by omega)
  have v₁ := t.mul_as (hu.extend (by omega)) (c := 0) (by omega)
  have v₂ := ((t.pow 2).scale (1/2)).mul_as (hv.extend (by omega)) (c := 0) (by norm_num)
  have v₃ := ((t.pow 3).scale (1/12)).mul_as (hw.extend (by omega)) (c := 0) (by norm_num)
  exact ((p.add v₁).add v₂).add (v₃.mul_as p (by norm_num))

theorem gauge (h : Profile P s J) :
    Gauge P s 3 (fun x => jetOmega4 (J x)) (fun x => jetBeta2 (J x))
      (fun x => jetBeta3 (J x)) (fun x => jetGamma22 (J x))
      (fun x => jetGamma23 (J x)) (fun x => jetGamma33 (J x)) := by
  refine ⟨omega hs h.seed.lapse h.w1 h.w2, beta hs h.b12 h.b22 h.b32,
    beta hs h.b13 h.b23 h.b33, gamma hs h.seed.xx h.k22 h.h22 h.tau3,
    gamma hs h.seed.xy h.k23 h.h23 h.tau3, gamma hs h.seed.yy h.k33 h.h33 h.tau3,?_,?_⟩
  · apply h.seed.pos.congr
    filter_upwards [near_face] with q hq
    simp [jetOmega4,hq.2,projH4_eq_self hq.2]
  · apply h.seed.det.congr
    filter_upwards [near_face] with q hq
    simp [jetGamma22,jetGamma23,jetGamma33,hq.2,projH4_eq_self hq.2]

theorem ricci (h : Profile P s J) (i j : Fin 4) :
    Order P s (wt i + wt j) (fun x z => ricci4 (jetDoubleNullMetric4 (J x)) (projH4 z) i j) :=
  (((h.gauge hs).tensor.ricci (n := 1) i j).order).proj

theorem incoming (h : Profile P s J) (i j : Fin 4) :
    Order P s (wt i + wt j + 2)
      (fun x z => pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 (J x)) w i j) (projH4 z)) :=
  ((((h.gauge hs).tensor.ricci (n := 1) i j).derive 0).order).proj

end Profile

end TruthMines.SubextremalKerrHorizonGluing.Collar
