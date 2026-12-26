module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeMetric

/-!
# Boost grading of the double-null data

A coefficient of u^j has rate jκ above its field's rate. The lapse has an
additional half weight. The same convention applies to every perturbation,
with the incident rate α added once.
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness

structure Stationary (κ : ℝ) (J : DoubleNullJetData4) where
  lapse : Background κ (κ / 2) J.Ω₀
  g22 : Background κ 0 J.g22
  g23 : Background κ 0 J.g23
  g33 : Background κ 0 J.g33
  b12 : Background κ κ J.b12
  b13 : Background κ κ J.b13
  k22 : Background κ κ J.k22
  k23 : Background κ κ J.k23
  k33 : Background κ κ J.k33
  w1 : Background κ κ J.w1
  b22 : Background κ (2*κ) J.b22
  b23 : Background κ (2*κ) J.b23
  h22 : Background κ (2*κ) J.h22
  h23 : Background κ (2*κ) J.h23
  h33 : Background κ (2*κ) J.h33
  w2 : Background κ (2*κ) J.w2
  b32 : Background κ (3*κ) J.b32
  b33 : Background κ (3*κ) J.b33
  tau3 : Background κ (3*κ) J.tau3

structure Wave (κ α : ℝ) (m : ℤ) (R S : DoubleNullJetData4) where
  lapse : Symbol κ (α + κ / 2) m R.Ω₀ S.Ω₀
  g22 : Symbol κ α m R.g22 S.g22
  g23 : Symbol κ α m R.g23 S.g23
  g33 : Symbol κ α m R.g33 S.g33
  b12 : Symbol κ (α + κ) m R.b12 S.b12
  b13 : Symbol κ (α + κ) m R.b13 S.b13
  k22 : Symbol κ (α + κ) m R.k22 S.k22
  k23 : Symbol κ (α + κ) m R.k23 S.k23
  k33 : Symbol κ (α + κ) m R.k33 S.k33
  w1 : Symbol κ (α + κ) m R.w1 S.w1
  b22 : Symbol κ (α + 2*κ) m R.b22 S.b22
  b23 : Symbol κ (α + 2*κ) m R.b23 S.b23
  h22 : Symbol κ (α + 2*κ) m R.h22 S.h22
  h23 : Symbol κ (α + 2*κ) m R.h23 S.h23
  h33 : Symbol κ (α + 2*κ) m R.h33 S.h33
  w2 : Symbol κ (α + 2*κ) m R.w2 S.w2
  b32 : Symbol κ (α + 3*κ) m R.b32 S.b32
  b33 : Symbol κ (α + 3*κ) m R.b33 S.b33
  tau3 : Symbol κ (α + 3*κ) m R.tau3 S.tau3

variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4}

namespace Stationary

def expFactor (G : Stationary κ J) : Background κ 0 (fun x =>
    Real.exp (x 0 * J.w1 (projH4 x) + 1/2 * (x 0)^2 * J.w2 (projH4 x))) :=
  (((Symbol.normalCoord κ).realMul G.w1.project (γ := 0) (by ring)).realAdd
    (((Symbol.normalCoord κ).sq.scale (1/2)).realMul G.w2.project (by ring))).realExp

def omega (G : Stationary κ J) : Background κ (κ / 2) (jetOmega4 J) :=
  G.lapse.project.realMul G.expFactor (add_zero _)

def beta {p q t : Scalar} (P : Background κ κ p)
    (Q : Background κ (2*κ) q) (T : Background κ (3*κ) t) :
    Background κ 0 (fun x => x 0 * p (projH4 x) + 1/2 * (x 0)^2 * q (projH4 x) +
      1/6 * (x 0)^3 * t (projH4 x)) :=
  (((Symbol.normalCoord κ).realMul P.project (γ := 0) (by ring)).realAdd
    (((Symbol.normalCoord κ).sq.scale (1/2)).realMul Q.project (by ring))).realAdd
    (((Symbol.normalCoord κ).cube.scale (1/6)).realMul T.project (by ring))

def gamma (G : Stationary κ J) {g k h : Scalar} (A : Background κ 0 g)
    (K : Background κ κ k) (H : Background κ (2*κ) h) :
    Background κ 0 (fun x => g (projH4 x) + x 0 * k (projH4 x) +
      1/2 * (x 0)^2 * h (projH4 x) + 1/12 * (x 0)^3 * J.tau3 (projH4 x) * g (projH4 x)) :=
  ((A.project.realAdd ((Symbol.normalCoord κ).realMul K.project (by ring))).realAdd
    (((Symbol.normalCoord κ).sq.scale (1/2)).realMul H.project (by ring))).realAdd
    ((((Symbol.normalCoord κ).cube.scale (1/12)).realMul G.tau3.project
      (γ := 0) (by ring)).times A.project)

def frame (G : Stationary κ J) :
    Frame κ (jetOmega4 J) (jetBeta2 J) (jetBeta3 J) (jetGamma22 J) (jetGamma23 J) (jetGamma33 J) :=
  ⟨G.omega, beta G.b12 G.b22 G.b32, beta G.b13 G.b23 G.b33,
    G.gamma G.g22 G.k22 G.h22, G.gamma G.g23 G.k23 G.h23, G.gamma G.g33 G.k33 G.h33⟩

def metric (G : Stationary κ J) (hΩ : ∀ x, band x → J.Ω₀ x ≠ 0)
    (hΔ : ∀ x, band x → J.g22 x * J.g33 x - (J.g23 x)^2 ≠ 0) :
    Metric κ (jetDoubleNullMetric4 J) :=
  G.frame.metric (fun x hx => by
    simpa [jetOmega4, hx.1, projH4_eq_self hx.1] using hΩ x hx)
    (fun x hx => by
      simpa [jetGamma22, jetGamma23, jetGamma33, hx.1, projH4_eq_self hx.1] using hΔ x hx)

def stage0 (G : Stationary κ J) : Stationary κ J.toStage0 :=
  ⟨G.lapse, G.g22, G.g23, G.g33, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def stage1 (G : Stationary κ J) : Stationary κ J.toStage1 :=
  ⟨G.lapse, G.g22, G.g23, G.g33, G.b12,
    G.b13, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def stage2 (G : Stationary κ J) : Stationary κ J.toStage2 :=
  ⟨G.lapse, G.g22, G.g23, G.g33, G.b12,
    G.b13, G.k22, G.k23, G.k33, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def stage3 (G : Stationary κ J) : Stationary κ J.toStage3 :=
  ⟨G.lapse, G.g22, G.g23, G.g33, G.b12,
    G.b13, G.k22, G.k23, G.k33, G.w1,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

def stage4 (G : Stationary κ J) : Stationary κ J.toStage4 :=
  ⟨G.lapse, G.g22, G.g23, G.g33, G.b12,
    G.b13, G.k22, G.k23, G.k33, G.w1,
    G.b22, G.b23, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _,
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

end Stationary
end TruthMines.SubextremalKerrHorizonGluing.ModeJet
