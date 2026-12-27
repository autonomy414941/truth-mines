module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeVariation
public import TruthMines.Results.SubextremalKerrHorizonGluing.CylindricalCovariance

/-! # Common curvature and transport blocks for the five stages -/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness

variable {κ α : ℝ} {m : ℤ} {J R S : DoubleNullJetData4} {g : Sym2Field4}

def Metric.curvature (G : Metric κ g) (k l i j : Index) :
    Background κ (wt κ l + wt κ i + wt κ j - wt κ k) (fun x => riemann4 g x k l i j) :=
  (((G.connection k j l).realD i (by abel)).realSub
    ((G.connection k i l).realD j (by abel))).realAdd
    (Symbol.realSum fun t : Index =>
      ((G.connection k i t).realMul (G.connection t j l)
        (γ := wt κ l + wt κ i + wt κ j - wt κ k) (by abel)).realSub
        ((G.connection k j t).realMul (G.connection t i l) (by abel)))

def Metric.ricci (G : Metric κ g) (i j : Index) :
    Background κ (wt κ i + wt κ j) (fun x => ricci4 g x i j) :=
  Symbol.realSum fun k : Index =>
    (G.curvature k i k j).castRate (β := wt κ i + wt κ j) (by abel)

structure Regular (J : DoubleNullJetData4) : Prop where
  lapse : ∀ x, band x → J.Ω₀ x ≠ 0
  det : ∀ x, band x → J.g22 x * J.g33 x - J.g23 x ^ 2 ≠ 0

def Stationary.det (G : Stationary κ J) :
    Background κ 0 (fun x => J.g22 x * J.g33 x - J.g23 x ^ 2) :=
  (G.g22.times G.g33).realSub (G.g23.sq.castRate (zero_add _))

def Stationary.curv (G : Stationary κ J) (h : Regular J) (H : Wave κ α m R S) (i j : Index) :
    Symbol κ (α + wt κ i + wt κ j) m
      (fun x => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J R) x i j)
      (fun x => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J S) x i j) :=
  (G.metric h.lapse h.det).linRicci (Wave.variation G H) i j

def three {p : Fin 3 → Sort*} (a : p 0) (b : p 1) (c : p 2) (i : Fin 3) : p i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun j => Fin.elim0 j))) i

def Stationary.k (G : Stationary κ J) (j : Fin 3) :
    Background κ κ (fun x => ![J.k22 x, J.k23 x, J.k33 x] j) := by
  cases j using three
  · exact G.k22
  · exact G.k23
  · exact G.k33

def Stationary.h (G : Stationary κ J) (j : Fin 3) :
    Background κ (2*κ) (fun x => ![J.h22 x, J.h23 x, J.h33 x] j) := by
  cases j using three
  · exact G.h22
  · exact G.h23
  · exact G.h33

lemma wtA (κ : ℝ) (i : Fin 3) : wt κ (tanPairA i) = 0 := by fin_cases i <;> rfl
lemma wtB (κ : ℝ) (i : Fin 3) : wt κ (tanPairB i) = 0 := by fin_cases i <;> rfl

def Stationary.transport (G : Stationary κ J) (h : Regular J) (H : Wave κ α m R S)
    (i j : Fin 3) :
    Symbol κ α m
      (linStage2Mat4 J.g22 J.g23 J.g33 R.g22 R.g23 R.g33 i j)
      (linStage2Mat4 J.g22 J.g23 J.g33 S.g22 S.g23 S.g33 i j) := by
  let a := H.g22.d 1 (show α + wt κ 1 = α from add_zero _)
  let b := H.g23.d 1 (show α + wt κ 1 = α from add_zero _)
  let c := H.g33.d 1 (show α + wt κ 1 = α from add_zero _)
  let quotient {u v : Scalar} (z : Symbol κ α m u v) :=
    (z.neg.div (G.det.scale 4) (fun x hx => mul_ne_zero (by norm_num) (h.det x hx))
      (sub_zero _)).project
  cases i using three <;> cases j using three
  · exact quotient (((Symbol.pre G.g22 c).add (Symbol.pre (G.g23.scale 2) b)).sub
      (Symbol.pre (G.g33.scale 2) a))
  · exact quotient ((Symbol.pre (G.g22.scale (-4)) b).add (Symbol.pre (G.g23.scale 2) a))
  · exact quotient (Symbol.pre G.g22 a)
  · exact quotient ((Symbol.pre (G.g23.scale 2) c).sub (Symbol.pre G.g33 b))
  · exact quotient ((Symbol.pre G.g22.realNeg c).sub (Symbol.pre G.g33 a))
  · exact quotient ((Symbol.pre G.g22.realNeg b).add (Symbol.pre (G.g23.scale 2) a))
  · exact quotient (Symbol.pre G.g33 c)
  · exact quotient ((Symbol.pre (G.g23.scale 2) c).sub (Symbol.pre (G.g33.scale 4) b))
  · exact quotient (((Symbol.pre (G.g22.scale (-2)) c).add (Symbol.pre (G.g23.scale 2) b)).add
      (Symbol.pre G.g33 a))

end TruthMines.SubextremalKerrHorizonGluing.ModeJet
