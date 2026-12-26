module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarPropagator
public import TruthMines.Results.SubextremalKerrHorizonGluing.JetTruncation

/-!
# Proof-independent composition of the five transport systems
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable (P : Patch) (a : ℝ) (I : VacuumJetInitialData4) (J : DoubleNullJetData4)

def setShift (J : DoubleNullJetData4) (p : Vec4 → Fin 2 → ℝ) : DoubleNullJetData4 :=
  { J.toStage0 with
    b12 := fun z => -(J.g33 z * p z 0 - J.g23 z * p z 1) /
      (J.g22 z * J.g33 z - (J.g23 z)^2)
    b13 := fun z => -(-J.g23 z * p z 0 + J.g22 z * p z 1) /
      (J.g22 z * J.g33 z - (J.g23 z)^2) }

def setK (J : DoubleNullJetData4) (k : Vec4 → Fin 3 → ℝ) : DoubleNullJetData4 :=
  { J.toStage1 with k22 := fun z => k z 0, k23 := fun z => k z 1, k33 := fun z => k z 2 }

def setH (J : DoubleNullJetData4) (t : Vec4 → ℝ) (h : Vec4 → Fin 2 → ℝ) :
    DoubleNullJetData4 :=
  { J.toStage4 with
    h22 := fun z => h z 0
    h23 := fun z => h z 1
    h33 := fun z => (2 * (J.g22 z * J.g33 z - (J.g23 z)^2) * t z -
      J.g33 z * h z 0 + 2 * J.g23 z * h z 1) / J.g22 z }

def step1 := setShift J (evolve P a (stage1ODE_A4 J.Ω₀ J.g22 J.g23 J.g33)
  (stage1ODE_F4 J) (stage1ODE_y0 I J))

def step2 := setK J (evolve P a (stage2ODE_A4 J.g22 J.g23 J.g33)
  (stage2ODE_F4 J) (stage2ODE_y0 I))

def step3 : DoubleNullJetData4 :=
  { J.toStage2 with
    w1 := fun z => evolve P a zeroFin1ODE_A4 (stage3ODE_F4 J) (stage3ODE_y0 I) z 0 }

def step5 (K : DoubleNullJetData4) :=
  setH K (stage4Tau2 J) (evolve P a (stage5ODE_A4 K.g22 K.g23 K.g33)
    (stage5ODE_F4 J K) (stage5ODE_y0 I))

def step6 : DoubleNullJetData4 :=
  { J.toStage5 with
    w2 := fun z => evolve P a zeroFin1ODE_A4 (stage6ODE_F4 J) (stage6ODE_y0 I) z 0 }

/-- Total map of the characteristic initial data. The algebraic constraints
are inserted exactly where their values first enter a transport source. -/
def run : DoubleNullJetData4 :=
  let J₀ := solveVacuumStage0 I
  let J₁ := step1 P a I J₀
  let J₂ := step2 P a I J₁
  let J₃ := step3 P a I J₂
  let J₄ := solveVacuumStage4 J₃
  let J₅ := step5 P a I J₃ J₄
  let J₆ := step6 P a I J₅
  solveVacuumStage78 J₆

end TruthMines.SubextremalKerrHorizonGluing.Collar
