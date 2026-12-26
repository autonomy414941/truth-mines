module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Statements for Disproof of Non-Abelian Griffiths' First and Second Inequalities in 4D `SU(3)` Lattice Yang–Mills Theory

Declares the 4D `SU(3)` Wilson lattice gauge theory specializations (`SU3`, `Site4D`,
`shiftSite`, `Link4D`, `Plaquette4D`, `GaugeConfig3`, `configHaar3`, `plaquetteHolonomy`,
`plaquetteRealTrace`, `boltzmannWeight3`, `partitionFunction3`, `wilsonExpectation3`,
`wilsonCovariance3`, `OrientedLink4D`, `startSite`, `endSite`, `stepHolonomy`,
`loopHolonomy`, `wilsonLoopReal`, `IsWalkFromTo`, `IsClosedLoop`, `IsSimpleClosedLoop`),
the 62-link 4D witness loop (`BoxAddr`, `BoxAddr.coord`, `BoxStep`, `witnessLoopBoxIds`,
`embedBoxSite`, `embedBoxLink`, `embedBoxStep`, `witnessLoop`), and the headline claim
`Claim.su3_4d_griffiths_disproof`.
-/

@[expose] public section

namespace TruthMines.Results.YangMills4DSU3Griffiths

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

/-- The special unitary gauge group `SU(3)` of `3 × 3` complex unitary matrices of determinant `1`. -/
abbrev SU3 := SUN 3

/-- Sites of the 4D periodic hypercubic torus `(ℤ / M ℤ)⁴`. -/
abbrev Site4D (M : ℕ) := TruthMines.Core.MeasureTheory.GaugeTheory.Site4D (fun _ => M)

/-- Unit forward shift `x + e_μ` along spacetime axis `μ ∈ Fin 4`. -/
abbrev shiftSite {M : ℕ} (x : Site4D M) (μ : Fin 4) : Site4D M :=
  TruthMines.Core.MeasureTheory.GaugeTheory.shiftSite (L := fun _ => M) x μ

/-- Directed lattice links `(x, μ)` of the 4D periodic torus. -/
abbrev Link4D (M : ℕ) := TruthMines.Core.MeasureTheory.GaugeTheory.Link4D (fun _ => M)

/-- Positively oriented elementary plaquettes `(x, μ, ν)` with `0 ≤ μ < ν < 4`. -/
abbrev Plaquette4D (M : ℕ) := TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D (fun _ => M)

/-- 4D `SU(3)` lattice gauge field configurations. -/
abbrev GaugeConfig3 (M : ℕ) := TruthMines.Core.MeasureTheory.GaugeTheory.GaugeConfig 3 (fun _ => M)

/-- Product Haar probability measure on 4D `SU(3)` gauge field configurations. -/
noncomputable abbrev configHaar3 (M : ℕ) [NeZero M] : Measure (GaugeConfig3 M) :=
  @TruthMines.Core.MeasureTheory.GaugeTheory.configHaar 3 (fun _ => M) (fun _ => ‹NeZero M›)

/-- Oriented elementary plaquette holonomy
`U_p = U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹ ∈ SU(3)`. -/
abbrev plaquetteHolonomy {M : ℕ} (U : GaugeConfig3 M) (p : Plaquette4D M) : SU3 :=
  TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy (N := 3) (L := fun _ => M) U p

/-- Normalized fundamental real plaquette trace `u(U_p) = (1 / 3) Re Tr(U_p) ∈ [-1, 1]`. -/
noncomputable def plaquetteRealTrace {M : ℕ} (U : GaugeConfig3 M) (p : Plaquette4D M) : ℝ :=
  (plaquetteHolonomy U p).1.trace.re / 3

/-- Unnormalized Wilson Boltzmann factor `exp(-S_W(β, U))`. -/
noncomputable abbrev boltzmannWeight3 {M : ℕ} [NeZero M] (β : ℝ) (U : GaugeConfig3 M) : ℝ :=
  @TruthMines.Core.MeasureTheory.GaugeTheory.boltzmannWeight 3 (fun _ => M) (fun _ => ‹NeZero M›) β U

/-- Partition function `Z_{3, M}(β) = ∫ exp(-S_W(β, U)) dμ_M(U)`. -/
noncomputable abbrev partitionFunction3 (M : ℕ) [NeZero M] (β : ℝ) : ℝ :=
  @TruthMines.Core.MeasureTheory.GaugeTheory.partitionFunction 3 (fun _ => M) (fun _ => ‹NeZero M›) β

/-- Normalized 4D `SU(3)` Wilson Gibbs expectation `⟨F⟩_{3, M, β}`. -/
noncomputable abbrev wilsonExpectation3 (M : ℕ) [NeZero M] (β : ℝ)
    (F : GaugeConfig3 M → ℝ) : ℝ :=
  @TruthMines.Core.MeasureTheory.GaugeTheory.wilsonExpectation 3 (fun _ => M) (fun _ => ‹NeZero M›) β F

/-- Connected 4D `SU(3)` Wilson covariance `Cov_{3, M, β}(F, G) = ⟨(F - ⟨F⟩)(G - ⟨G⟩)⟩_{3, M, β}`. -/
noncomputable def wilsonCovariance3 (M : ℕ) [NeZero M] (β : ℝ)
    (F G : GaugeConfig3 M → ℝ) : ℝ :=
  wilsonExpectation3 M β
    (fun U => (F U - wilsonExpectation3 M β F) * (G U - wilsonExpectation3 M β G))

/-- Oriented link step `(e, dirFlag)`: `(e, true)` traverses `e = (x, μ)` forward from `x` to
`x + e_μ`; `(e, false)` traverses `e` backward from `x + e_μ` to `x`. -/
abbrev OrientedLink4D (M : ℕ) := Link4D M × Bool

/-- Initial site of an oriented link step. -/
def startSite {M : ℕ} (oe : OrientedLink4D M) : Site4D M :=
  if oe.2 then oe.1.1 else shiftSite oe.1.1 oe.1.2

/-- Terminal site of an oriented link step. -/
def endSite {M : ℕ} (oe : OrientedLink4D M) : Site4D M :=
  if oe.2 then shiftSite oe.1.1 oe.1.2 else oe.1.1

/-- Single-step `SU(3)` holonomy `U(e)` (forward) or `U(e)⁻¹` (backward). -/
def stepHolonomy {M : ℕ} (U : GaugeConfig3 M) (oe : OrientedLink4D M) : SU3 :=
  if oe.2 then U oe.1 else (U oe.1)⁻¹

/-- Ordered path/loop holonomy `∏_{oe ∈ γ} U(oe) ∈ SU(3)`. -/
def loopHolonomy {M : ℕ} (U : GaugeConfig3 M) (γ : List (OrientedLink4D M)) : SU3 :=
  (γ.map (stepHolonomy U)).prod

/-- Normalized fundamental real Wilson loop observable `u(U_γ) = (1 / 3) Re Tr(U_γ) ∈ [-1, 1]`. -/
noncomputable def wilsonLoopReal {M : ℕ} (γ : List (OrientedLink4D M))
    (U : GaugeConfig3 M) : ℝ :=
  (loopHolonomy U γ).1.trace.re / 3

/-- Composable walk from `u` to `v` on `Site4D M`. -/
def IsWalkFromTo {M : ℕ} : List (OrientedLink4D M) → Site4D M → Site4D M → Prop
  | [], u, v => u = v
  | oe :: rest, u, v => startSite oe = u ∧ IsWalkFromTo rest (endSite oe) v

/-- Non-empty closed oriented lattice loop on `Site4D M`. -/
def IsClosedLoop {M : ℕ} (γ : List (OrientedLink4D M)) : Prop :=
  γ ≠ [] ∧ ∃ x₀ : Site4D M, IsWalkFromTo γ x₀ x₀

/-- Simple (strictly degree-2, vertex-disjoint and link-disjoint, non-self-intersecting) closed
lattice loop on `Site4D M`. -/
def IsSimpleClosedLoop {M : ℕ} (γ : List (OrientedLink4D M)) : Prop :=
  IsClosedLoop γ ∧ (γ.map startSite).Nodup ∧ (γ.map Prod.fst).Nodup

structure BoxAddr where
  x0 : ℕ
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
  s  : ℕ

def BoxAddr.coord (a : BoxAddr) : ℕ → ℕ | 0 => a.x0 | 1 => a.x1 | 2 => a.x2 | _ => a.x3

abbrev BoxStep := BoxAddr × Bool

def witnessLoopBoxIds : List (BoxAddr × Bool) :=
[
  (⟨0, 1, 1, 2, 0⟩, true), (⟨1, 1, 1, 2, 0⟩, true), (⟨2, 1, 1, 2, 0⟩, true), (⟨3, 1, 1, 2, 0⟩, true),
  (⟨4, 1, 1, 2, 1⟩, true), (⟨4, 2, 1, 2, 1⟩, true), (⟨4, 3, 1, 2, 1⟩, true), (⟨4, 4, 1, 2, 1⟩, true),
  (⟨3, 5, 1, 2, 0⟩, false), (⟨2, 5, 1, 2, 0⟩, false), (⟨2, 5, 1, 2, 2⟩, true), (⟨2, 5, 2, 1, 3⟩, false),
  (⟨1, 5, 2, 1, 0⟩, false), (⟨0, 5, 2, 1, 0⟩, false), (⟨0, 4, 2, 1, 1⟩, false), (⟨0, 3, 2, 1, 1⟩, false),
  (⟨0, 2, 2, 1, 1⟩, false), (⟨0, 1, 2, 1, 1⟩, false), (⟨0, 1, 2, 1, 0⟩, true), (⟨1, 0, 2, 1, 1⟩, false),
  (⟨1, 0, 1, 1, 2⟩, false), (⟨1, 0, 1, 1, 0⟩, true), (⟨2, 0, 1, 1, 0⟩, true), (⟨3, 0, 0, 1, 2⟩, false),
  (⟨3, 0, 0, 1, 1⟩, true), (⟨3, 1, 0, 1, 0⟩, true), (⟨4, 1, 0, 1, 1⟩, true), (⟨4, 2, 0, 1, 1⟩, true),
  (⟨4, 3, 0, 1, 1⟩, true), (⟨4, 4, 0, 1, 1⟩, true), (⟨3, 5, 0, 1, 0⟩, false), (⟨2, 5, 0, 1, 0⟩, false),
  (⟨1, 5, 0, 1, 0⟩, false), (⟨0, 5, 0, 1, 0⟩, false), (⟨0, 4, 0, 1, 1⟩, false), (⟨0, 3, 0, 1, 1⟩, false),
  (⟨0, 2, 0, 1, 1⟩, false), (⟨0, 1, 0, 1, 1⟩, false), (⟨0, 1, 0, 0, 3⟩, false), (⟨0, 1, 0, 0, 2⟩, true),
  (⟨0, 1, 1, 0, 0⟩, true), (⟨1, 1, 1, 0, 0⟩, true), (⟨2, 1, 1, 0, 2⟩, true), (⟨2, 1, 2, 0, 3⟩, true),
  (⟨2, 1, 2, 1, 0⟩, true), (⟨3, 1, 2, 1, 0⟩, true), (⟨4, 1, 2, 1, 1⟩, true), (⟨4, 2, 2, 1, 1⟩, true),
  (⟨4, 3, 2, 1, 1⟩, true), (⟨4, 4, 2, 1, 1⟩, true), (⟨3, 5, 2, 1, 0⟩, false), (⟨3, 5, 2, 1, 1⟩, true),
  (⟨2, 6, 2, 1, 0⟩, false), (⟨2, 6, 2, 1, 3⟩, true), (⟨2, 6, 1, 2, 2⟩, false), (⟨1, 6, 1, 2, 0⟩, false),
  (⟨1, 5, 1, 2, 1⟩, false), (⟨0, 5, 1, 2, 0⟩, false), (⟨0, 4, 1, 2, 1⟩, false), (⟨0, 3, 1, 2, 1⟩, false),
  (⟨0, 2, 1, 2, 1⟩, false), (⟨0, 1, 1, 2, 1⟩, false)
]

/-- Embeds a `BoxAddr`'s 4 coordinates `(x0, x1, x2, x3)` into `Site4D M = Fin 4 → ZMod M`. -/
def embedBoxSite (M : ℕ) (a : BoxAddr) : Site4D M :=
  fun d => (a.coord d.val : ZMod M)

/-- Embeds a `BoxAddr` link (`s < 4`) into `Link4D M`. -/
def embedBoxLink (M : ℕ) (ea : BoxAddr) : Link4D M :=
  (embedBoxSite M ea, ⟨ea.s % 4, Nat.mod_lt _ (by decide)⟩)

/-- Embeds an oriented box step into `OrientedLink4D M`. -/
def embedBoxStep (M : ℕ) (st : BoxStep) : OrientedLink4D M :=
  (embedBoxLink M st.1, st.2)

/-- The 62-link simple closed `SU(3)` witness loop `C_4^(3)` on `(ℤ / M ℤ)⁴`. -/
def witnessLoop (M : ℕ) : List (OrientedLink4D M) :=
  witnessLoopBoxIds.map (embedBoxStep M)

/-- **Main Claim (`su3_4d_griffiths_disproof`)**:
On every 4D periodic hypercubic lattice `(ℤ / M ℤ)⁴` of linear extent `M ≥ 63`, the 62-link witness
loop `γ = witnessLoop M` in 4D `SU(3)` Wilson lattice Yang–Mills theory is a simple closed lattice
loop and violates Griffiths' first inequality, coupling monotonicity, and Griffiths' second
inequality at sufficiently strong coupling `β ∈ (0, β₀)`. -/
def Claim.su3_4d_griffiths_disproof : Prop :=
  ∀ {M : ℕ} [NeZero M], 63 ≤ M →
    IsSimpleClosedLoop (witnessLoop M) ∧
    (∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, 0 < β → β < β₀ →
        wilsonExpectation3 M β (wilsonLoopReal (witnessLoop M)) < 0 ∧
        deriv (fun b : ℝ => wilsonExpectation3 M b (wilsonLoopReal (witnessLoop M))) β < 0 ∧
        ∃ Q : Plaquette4D M,
          wilsonCovariance3 M β (wilsonLoopReal (witnessLoop M))
            (fun U => plaquetteRealTrace U Q) < 0)

end TruthMines.Results.YangMills4DSU3Griffiths
