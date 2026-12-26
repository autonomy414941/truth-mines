module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeSymbol
public import TruthMines.Results.SubextremalKerrHorizonGluing.LinearizedRicci

/-!
# Weighted contractions of the linearized curvature tensor

Only free indices contribute to the rate. In a contraction the contributions
from a raised and a lowered index cancel. The proof is independent of the
Kerr profiles and works at every transverse order.
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness

abbrev Index := Fin 4

structure Metric (κ : ℝ) (g : Sym2Field4) where
  down : ∀ i j, Background κ (wt κ i + wt κ j) (fun x => g x i j)
  up : ∀ i j, Background κ (-(wt κ i + wt κ j)) (fun x => (g x)⁻¹ i j)

def Variation (κ α : ℝ) (m : ℤ) (r s : Sym2Field4) :=
  ∀ i j, Symbol κ (α + wt κ i + wt κ j) m (fun x => r x i j) (fun x => s x i j)

variable {κ α : ℝ} {m : ℤ} {g r s : Sym2Field4}

def Metric.lower (G : Metric κ g) (l i j : Index) :
    Background κ (wt κ l + wt κ i + wt κ j) (fun x => christoffelB4 g x l i j) :=
  ((G.down j l).realD i (by abel)).realAdd
    ((G.down i l).realD j (by abel)) |>.realSub ((G.down i j).realD l (by abel))

def Variation.lower (H : Variation κ α m r s) (l i j : Index) :
    Symbol κ (α + wt κ l + wt κ i + wt κ j) m
      (fun x => christoffelB4 r x l i j) (fun x => christoffelB4 s x l i j) :=
  ((H j l).d i (by abel)).add ((H i l).d j (by abel)) |>.sub ((H i j).d l (by abel))

def Metric.connection (G : Metric κ g) (k i j : Index) :
    Background κ (wt κ i + wt κ j - wt κ k) (fun x => christoffel4 g x k i j) :=
  (Symbol.constant κ (1/2)).realMul
    (Symbol.realSum fun l : Index => (G.up k l).realMul (G.lower l i j)
      (γ := wt κ i + wt κ j - wt κ k) (by abel)) (by abel)

def Metric.raise (G : Metric κ g) (H : Variation κ α m r s) (i j : Index) :
    Symbol κ (α - wt κ i + wt κ j) m
      (fun x => ((g x)⁻¹ * r x) i j) (fun x => ((g x)⁻¹ * s x) i j) :=
  Symbol.sum fun l : Index => Symbol.left (G.up i l) (H l j)
    (γ := α - wt κ i + wt κ j) (by abel)

def Metric.invVariation (G : Metric κ g) (H : Variation κ α m r s) (i j : Index) :
    Symbol κ (α - wt κ i - wt κ j) m
      (fun x => linInv4 g r x i j) (fun x => linInv4 g s x i j) :=
  (Symbol.sum fun l : Index => (G.raise H i l).right (G.up l j)
    (γ := α - wt κ i - wt κ j) (by abel)).neg

def Metric.linConnection (G : Metric κ g) (H : Variation κ α m r s) (k i j : Index) :
    Symbol κ (α + wt κ i + wt κ j - wt κ k) m
      (fun x => linChristoffel4 g r x k i j) (fun x => linChristoffel4 g s x k i j) :=
  Symbol.left (Symbol.constant κ (1/2))
    (Symbol.sum fun l : Index =>
      (Symbol.left (G.up k l) (H.lower l i j)
        (γ := α + wt κ i + wt κ j - wt κ k) (by abel)).add
      ((G.invVariation H k l).right (G.lower l i j) (by abel))) (by abel)

def Metric.linCurvature (G : Metric κ g) (H : Variation κ α m r s) (k l i j : Index) :
    Symbol κ (α + wt κ l + wt κ i + wt κ j - wt κ k) m
      (fun x => linRiemann4 g r x k l i j) (fun x => linRiemann4 g s x k l i j) :=
  (((G.linConnection H k j l).d i (by abel)).sub
    ((G.linConnection H k i l).d j (by abel))).add
    (Symbol.sum fun t : Index =>
      ((((G.linConnection H k i t).right (G.connection t j l)
        (γ := α + wt κ l + wt κ i + wt κ j - wt κ k) (by abel)).add
        (Symbol.left (G.connection k i t) (G.linConnection H t j l) (by abel))).sub
        ((G.linConnection H k j t).right (G.connection t i l) (by abel))).sub
        (Symbol.left (G.connection k j t) (G.linConnection H t i l) (by abel)))

def Metric.linRicci (G : Metric κ g) (H : Variation κ α m r s) (i j : Index) :
    Symbol κ (α + wt κ i + wt κ j) m
      (fun x => linRicci4 g r x i j) (fun x => linRicci4 g s x i j) :=
  Symbol.sum fun k : Index =>
    (G.linCurvature H k i k j).castRate (β := α + wt κ i + wt κ j) (by abel)

end TruthMines.SubextremalKerrHorizonGluing.ModeJet
