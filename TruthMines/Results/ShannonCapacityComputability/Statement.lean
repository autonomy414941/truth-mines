module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TruthMines.Results.ShannonCapacityComputability.Statement.NPO
public import TruthMines.Results.ShannonCapacityComputability.Statement.Reversible
public import TruthMines.Results.ShannonCapacityComputability.Statement.AuxiliaryFactor

/-!
# Statements for Shannon Capacity Computability, Meiburg's NPO & Reversible Capacity, and Auxiliary-Factor Multiplicativity

Re-exports the NPO, reversible-automaton, and auxiliary-factor vocabulary and declares all 14
settled headline claims for `TruthMines.Results.ShannonCapacityComputability`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShannonCapacityComputability

open SimpleGraph TruthMines.Core.Combinatorics

namespace Claim

/-- **General Strongly Connected Normal-Form and Operational Reversible Capacity Equality
(Meiburg 2025, Sections 3 & 5)**:
For every nonempty finite simple graph `G`, both its Section 3 strongly connected normal-form
reversible capacity `sccReversibleCapacity G` and its Section 5 unrestricted operational reversible
capacity `reversibleCapacity G` equal `shannonCapacity G`. -/
def meiburgReversibleCapacityEqShannonGeneral.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
    sccReversibleCapacity G = shannonCapacity G ∧
      reversibleCapacity G = shannonCapacity G

/-- **Exact Reversible-Automaton Capacity Equality on All Finite Vertex-Transitive Graphs**:
For every nonempty finite vertex-transitive graph `G`, both `sccReversibleCapacity G` and
`reversibleCapacity G` equal `shannonCapacity G`. -/
def meiburgReversibleCapacityEqShannonVertexTransitive.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V},
    IsVertexTransitive G →
      sccReversibleCapacity G = shannonCapacity G ∧
        reversibleCapacity G = shannonCapacity G

/-- **Separation Between Finite-Dimensional Tensor and Infinite-Dimensional Commuting/Tensor Values
of Meiburg's Unmixed §6.2 Forward-Closed NPO**:
For every finite vertex type `V` with `2 ≤ |V|`, on `K_V = (⊤ : SimpleGraph V)`,
`shannonCapacity K_V = 1` and `meiburgForwardFiniteTensorValue K_V = 1`, whereas
`√|V| ≤ meiburgForwardCommutingValue K_V ≤ |V|`. -/
def meiburgUnmixedFiniteTensorCommutingGapForward.{u} : Prop :=
  ∀ {V : Type u} [Fintype V], 2 ≤ Fintype.card V →
    shannonCapacity (⊤ : SimpleGraph V) = 1 ∧
      meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 ∧
      Real.sqrt (Fintype.card V : ℝ) ≤ meiburgForwardCommutingValue (⊤ : SimpleGraph V) ∧
      meiburgForwardCommutingValue (⊤ : SimpleGraph V) ≤ (Fintype.card V : ℝ) ∧
      meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) <
        meiburgForwardCommutingValue (⊤ : SimpleGraph V)

/-- **Separation Between Finite-Dimensional Tensor and Infinite-Dimensional Commuting/Tensor Values
of Meiburg's Unmixed Algorithm-1 Backwards-Closed NPO**. -/
def meiburgUnmixedFiniteTensorCommutingGapBackward.{u} : Prop :=
  ∀ {V : Type u} [Fintype V], 2 ≤ Fintype.card V →
    shannonCapacity (⊤ : SimpleGraph V) = 1 ∧
      meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 ∧
      Real.sqrt (Fintype.card V : ℝ) ≤ meiburgBackwardCommutingValue (⊤ : SimpleGraph V) ∧
      meiburgBackwardCommutingValue (⊤ : SimpleGraph V) ≤ (Fintype.card V : ℝ) ∧
      meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph V) <
        meiburgBackwardCommutingValue (⊤ : SimpleGraph V)

/-- **Unbounded Multiplicative Separation Between Finite-Dimensional Tensor and Infinite-Dimensional
Commuting/Tensor Values (Unmixed §6.4.1 / Appendix-B Formulation)**. -/
def meiburgUnmixedUnboundedFiniteTensorCommutingGap : Prop :=
  ∀ M : ℝ, ∃ k : ℕ, 2 ≤ k ∧
    meiburgForwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
    meiburgBackwardFiniteTensorValue (⊤ : SimpleGraph (Fin k)) = 1 ∧
    M < meiburgForwardCommutingValue (⊤ : SimpleGraph (Fin k)) ∧
    M < meiburgBackwardCommutingValue (⊤ : SimpleGraph (Fin k))

/-- **Exact Commuting-Operator Value `= |V|` on Every Nonempty Finite Simple Graph Under the
Unmixed Section 6.4.1 / Appendix B NPO Model**. -/
def meiburgUnmixedCommutingValueEqCardAllGraphs.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    meiburgForwardCommutingValue G = (Fintype.card V : ℝ) ∧
      meiburgBackwardCommutingValue G = (Fintype.card V : ℝ)

/-- **Refutation of Meiburg's Conjecture 1 Under the Unmixed Section 6.4.1 / Appendix B NPO Model
and Three-Tier Separation (`1 < √|V| < |V|`)**. -/
def meiburgUnmixedConjecture1SpatialVsCommutingRefuted.{u} : Prop :=
  ∀ {V : Type u} [Fintype V], 2 ≤ Fintype.card V →
    meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 ∧
      meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) = Real.sqrt (Fintype.card V : ℝ) ∧
      meiburgForwardCommutingValue (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) ∧
      meiburgBackwardCommutingValue (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) ∧
      meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) <
        meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) ∧
      meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) <
        meiburgForwardCommutingValue (⊤ : SimpleGraph V)

/-- **Divergence of Commuting-Operator NPO Values Along Meiburg's §5.1 Theorem-11 Graph Joins**. -/
def meiburgTheorem11JoinAmplificationDiverges.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) (m : ℕ),
    let Gm := graphJoin G (⊤ : SimpleGraph (Fin m))
    shannonCapacity Gm = shannonCapacity G ∧
      Real.sqrt ((Fintype.card V : ℝ) + (m : ℝ)) ≤ meiburgForwardCommutingValue Gm ∧
      Real.sqrt ((Fintype.card V : ℝ) + (m : ℝ)) ≤ meiburgBackwardCommutingValue Gm

/-- **Model-Fidelity Dichotomy Between Unmixed §6.4.1 / Appendix-B Transitions and the Literal
§6.2 Mixed Formula `0 ≤ U_{g,0} U_{0,g}† ≤ 1` on `C_5`**. -/
def meiburgSection62LiteralMixedDichotomy : Prop :=
  (IsMeiburgBackwardNPO (SimpleGraph.cycleGraph 5) meiburgC5NPO ∧
    HasMaxHermitianSqEigenvalue (objectiveOp meiburgC5NPO) (Real.sqrt 5) ∧
    Real.sqrt 5 ≤ meiburgBackwardFiniteTensorValue (SimpleGraph.cycleGraph 5) ∧
    ¬ IsLiteralMixedCoreValid (SimpleGraph.cycleGraph 5) meiburgC5NPO) ∧
  (∀ {k : ℕ} (M : ReversiblePartialDFA (Fin 5) k)
    (op : MeiburgNPOOperatorData (Fin 5) (EuclideanSpace ℂ (Fin k × Fin k))),
    (∀ g : Fin 5, op.U_L g = kronLeft (dfaSubpermOp M g)) →
    (∀ h : Fin 5, op.U_R h = kronRight (dfaSubpermOp M h)) →
    op.D = finMaskCLM (fun p : Fin k × Fin k => p.1 = p.2) →
    (IsMeiburgLiteralForwardNPO (SimpleGraph.cycleGraph 5) op ∨
      IsMeiburgLiteralBackwardNPO (SimpleGraph.cycleGraph 5) op) →
    ∀ {lam : ℝ}, HasHermitianSqEigenvalue (objectiveOp op) lam →
      lam ≤ 2 ∧ lam < Real.sqrt 5 ∧ lam < shannonCapacity (SimpleGraph.cycleGraph 5))

/-- **Auxiliary-Factor Multiplicativity on the Petersen Graph `KG(5, 2)` (`χ_c = 3`)**. -/
def petersenAuxiliaryFactorSummary : Prop :=
  auxiliaryFactor petersenGraph = 5 ∧
    auxiliaryFactor petersenGraph = fractionalIndependenceNumber petersenGraph

/-- **Auxiliary-Factor Multiplicativity on Chvátal's `12`-Vertex `4`-Regular Triangle-Free
`4`-Chromatic Graph (`χ = 4`)**. -/
def chvatalGraphAuxiliaryFactorSummary : Prop :=
  chvatalGraph.CliqueFree 3 ∧
    (∀ v : Fin 12, (chvatalGraph.neighborFinset v).card = 4) ∧
    chvatalGraph.Colorable 4 ∧
    ¬ chvatalGraph.Colorable 3 ∧
    auxiliaryFactor chvatalGraph = 6 ∧
    auxiliaryFactor chvatalGraph = fractionalIndependenceNumber chvatalGraph

/-- **Auxiliary-Factor Multiplicativity on All `4`-Chromatic Odd-Cycle Mycielskians `μ(C_{2k+1})`
for `k ≥ 3` (`χ = 4`)**. -/
def mycielskianOddCycleGraphAuxiliaryFactorSummary : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    (mycielskian (SimpleGraph.cycleGraph (2 * k + 1))).CliqueFree 3 ∧
      (mycielskian (SimpleGraph.cycleGraph (2 * k + 1))).Colorable 4 ∧
      ¬ (mycielskian (SimpleGraph.cycleGraph (2 * k + 1))).Colorable 3 ∧
      auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph (2 * k + 1))) =
        (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) / 2 ∧
      auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph (2 * k + 1))) =
        fractionalIndependenceNumber (mycielskian (SimpleGraph.cycleGraph (2 * k + 1)))

/-- **Auxiliary-Factor Multiplicativity on All Triangle-Free Schrijver Graphs `SG(2k+2, k)`
(`k ≥ 3`)**. -/
def schrijverGraphAuxiliaryFactorSummary : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    Fintype.card (SchrijverVert (2 * k + 2) k) = (k + 1) ^ 2 ∧
      (schrijverGraph (2 * k + 2) k).CliqueFree 3 ∧
      (schrijverGraph (2 * k + 2) k).Colorable 4 ∧
      ¬ (schrijverGraph 8 3).Colorable 3 ∧
      auxiliaryFactor (schrijverGraph (2 * k + 2) k) = ((k + 1 : ℝ) ^ 2) / 2 ∧
      auxiliaryFactor (schrijverGraph (2 * k + 2) k) =
        fractionalIndependenceNumber (schrijverGraph (2 * k + 2) k)

/-- **Auxiliary-Factor Multiplicativity on the Grötzsch Graph `μ(C_5)` (`11` Vertices, `χ = 4`)**. -/
def grotzschAuxiliaryFactorSummary : Prop :=
  (mycielskian (SimpleGraph.cycleGraph 5)).CliqueFree 3 ∧
    (mycielskian (SimpleGraph.cycleGraph 5)).Colorable 4 ∧
    ¬ (mycielskian (SimpleGraph.cycleGraph 5)).Colorable 3 ∧
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph 5)) = 11 / 2 ∧
    auxiliaryFactor (mycielskian (SimpleGraph.cycleGraph 5)) =
      fractionalIndependenceNumber (mycielskian (SimpleGraph.cycleGraph 5))

end Claim

end TruthMines.Results.ShannonCapacityComputability
