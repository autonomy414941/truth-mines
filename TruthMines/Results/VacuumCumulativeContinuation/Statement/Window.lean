module

public import TruthMines.Results.VacuumCumulativeContinuation.Statement.History

/-! # Bounded ADM geometry on a shrinking coordinate cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCumulativeContinuation

namespace Atlas

def space (q : V) : Space := WithLp.toLp 2 (fun i : Fin 3 => q i.succ)
def event (t : ℝ) (x : Space) : V := WithLp.toLp 2 (fun i : Idx =>
  if _ : i = 0 then t else x ⟨i.val-1, by omega⟩)

def cone (R : ℝ) := {q : V | -R ≤ q 0 ∧ q 0 < 0 ∧ ‖space q‖ ≤ -q 0}
def foot (R δ : ℝ) := {q : V | q 0 = -R ∧ ‖space q‖ ≤ R+δ}

def shift (m : Mat) : Space :=
  WithLp.toLp 2 ((spatial m)⁻¹.mulVec (fun i => m 0 i.succ))

def lapseSq (m : Mat) : ℝ :=
  dotProduct (fun i => shift m i) ((spatial m).mulVec fun i => shift m i) - m 0 0

def lapse (m : Mat) := Real.sqrt (lapseSq m)

/-- Future unit normal to the time slices. -/
def normal (m : Mat) : Col := fun i =>
  if _ : i = 0 then (lapse m)⁻¹ else -(lapse m)⁻¹ * shift m ⟨i.val - 1, by omega⟩

/-- Bounded lapse, shift and spatial metric. The enlarged base is acausal
in the development. The closed lateral face is allowed to be null. -/
structure Window {X : Type*} [TopologicalSpace X] (P : Presentation X) (S₀ : Set X)
    (R Λ : ℝ) (Φ : V → X) where
  chart : Chart X
  ok : compatible P chart
  domain : cone R ⊆ chart.target
  agreement : ∀ q ∈ chart.target, Φ q = chart.symm q
  δ : ℝ
  pos : 0 < δ
  margin : foot R δ ⊆ chart.target
  acausal : ∀ p ∈ Φ '' foot R δ, ∀ q ∈ Φ '' foot R δ, ¬ reaches P p q
  future : ∀ q ∈ foot R δ, Φ q ∈ S₀ ∨ ∃ p ∈ S₀, reaches P p (Φ q)
  temporal : ∀ q ∈ cone R, pairing P Φ q (normal (form P Φ q)) < 0
  positive : ∀ q ∈ cone R, (spatial (form P Φ q)).PosDef
  clock : ∀ q ∈ cone R, 0 ≤ lapseSq (form P Φ q) ∧ Λ⁻¹ ≤ lapse (form P Φ q) ∧
    lapse (form P Φ q) ≤ Λ
  lengths : ∀ q ∈ cone R, ∀ x : Space,
    let a := dotProduct (fun i => x i) ((spatial (form P Φ q)).mulVec fun i => x i)
    Λ⁻¹ * ‖x‖^2 ≤ a ∧ a ≤ Λ * ‖x‖^2
  drift : ∀ q ∈ cone R, ‖shift (form P Φ q)‖ ≤ Λ
  side : ∀ q ∈ cone R, ‖space q‖ = -q 0 → ∀ v : Col,
    dotProduct v ((form P Φ q).mulVec v) ≤ 0 → pairing P Φ q v < 0 →
    0 ≤ v 0 + ∑ i : Fin 3, (space q i / ‖space q‖)*v i.succ

end Atlas

end TruthMines.Results.VacuumCumulativeContinuation
