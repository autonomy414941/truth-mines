module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModePoles
public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeOutputs
public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolskyKernel

/-! # From one-dimensional boundary problems to the two Fredholm isomorphisms -/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness Filter Set Topology


variable (b : ℝ) (hb : |b| < 1)

/-- A pair of latitude functions. The phase has disappeared completely. -/
def P (k : ℤ) (f g : Datum) : ℝ → ℂ × ℂ := sourceP b hb (f.p g k b)

/-- The three first-moment equations. -/
def Q (k : ℤ) (f g w : Datum) (z : ℝ) : Fin 3 → ℂ :=
  sourceQ b hb (f.qSym g k b) (w.qScalar k b) z

def PUnique : Prop :=
  ∀ (k : ℤ) (f g : Datum), EqOn (P b hb k f g) 0 (Ioo (-1 : ℝ) 1) →
    ∀ z ∈ Ioo (-1 : ℝ) 1, f.q z = 0 ∧ g.q z = 0

def QUnique : Prop :=
  ∀ (k : ℤ) (f g w : Datum), EqOn (Q b hb k f g w) 0 (Ioo (-1 : ℝ) 1) →
    ∀ z ∈ Ioo (-1 : ℝ) 1, f.q z = 0 ∧ g.q z = 0 ∧ w.q z = 0

theorem pModes (hp : PUnique b hb) : PSubModeUnique b := by
  intro k f g hf hg
  let p : Datum := ⟨f, hf⟩
  let n : Datum := ⟨g, hg⟩
  intro m ap am c d e R S eqs
  refine hp k p n ?_
  intro z hz
  exact (sourceP_zero b hb (p.p n k b) hz).mpr (eqs z hz 0)

theorem qModes (hq : QUnique b hb) : QShearModeUnique b := by
  intro k f g w hf hg hw
  let p : Datum := ⟨f, hf⟩
  let n : Datum := ⟨g, hg⟩
  let l : Datum := ⟨w, hw⟩
  intro m ap am o c d e R U S V eqs
  refine hq k p n l ?_
  intro z hz
  funext i
  exact (sourceQ_zero b hb (p.qSym n k b) (l.qScalar k b) hz i).mpr (eqs z hz 0 i)

def pEquiv (hp : PUnique b hb) (s : ℕ) := pSubEquivOfModes b hb s (pModes b hb hp)
def qEquiv (hq : QUnique b hb) (s : ℕ) := qShearEquivOfModes b hb s (qModes b hb hq)

end TruthMines.SubextremalKerrHorizonGluing.ModeJet
