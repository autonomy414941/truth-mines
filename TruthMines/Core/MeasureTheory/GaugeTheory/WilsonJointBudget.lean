module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonHexagonTrial
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonMixedPlaneExit
public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftExterior
import Mathlib.Tactic

/-!
# Joint short sectors and a positive high comparison

Within each spatial center class the three spectral costs are added.
The three classes have multiplicities 1, 3 and 3. The signed remainder
is charged separately, after mixing the two positive parts. Spatial
density domination is applied only at the end of the upper estimate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.JointSector

open Matrix _root_.MeasureTheory

structure Band where
  short : ℝ
  vertical : ℝ
  planar : ℝ
  short₃ : ℝ
  vertical₃ : ℝ
  planar₃ : ℝ

def Band.op (u : Band) := u.short + u.vertical + u.planar

def Band.third (u : Band) := u.short₃ + u.vertical₃ + u.planar₃

structure Costs where
  zero : Band
  one : Band
  two : Band
  low : ℝ
  third : ℝ
  residual : ℝ
  vacuum : ℝ
  tail : ℝ

def Costs.Valid (u : Costs) : Prop :=
  0 ≤ u.low ∧ u.zero.op ≤ u.low ∧ u.one.op ≤ u.low ∧ u.two.op ≤ u.low ∧
  u.zero.third^3 + 3*u.one.third^3 + 3*u.two.third^3 ≤ u.third^3

structure Budget where
  costs : Costs
  entry : HexagonTrial.Price
  eta : ℝ
  Z : ℝ
  net : ℝ
  mid : ℝ
  combined : ℝ
  full : ℝ
  gate : ℝ
  slack : ℝ

def Budget.Valid (u : Budget) : Prop :=
  u.costs.Valid ∧ u.entry.Valid ∧ 0 < u.eta ∧ 0 < u.mid ∧ 0 ≤ u.combined ∧
  0 ≤ u.gate ∧ 0 ≤ u.entry.floor ∧
  u.net/u.Z^2 + u.costs.vacuum ≤ 0.96^2 * u.mid^2 ∧
  SpectralMixture.price u.costs.low u.mid * u.costs.third^3 + u.mid^3 +
    3*u.costs.low*u.mid^2 + 3*u.costs.low^2*u.mid ≤ u.combined^3 ∧
  0.96*(u.combined + u.costs.residual + u.costs.tail) ≤ u.eta*u.full ∧
  u.full^3 ≤ u.gate * u.entry.floor^3 ∧
  2*u.gate + 0.0000024 + u.slack ≤ 0.00990

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

structure Mix (u : Budget) (U : Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ)
    (c r n : ℝ) : Prop where
  cols : Uᵀ * U = 1
  rows : U * Uᵀ = 1
  low : ∀ i, 0 ≤ a i ∧
    (a i ≤ u.costs.zero.op ∨ a i ≤ u.costs.one.op ∨ a i ≤ u.costs.two.op)
  mid : ∀ j, 0 ≤ b j
  third : ∑ i, (a i)^3 ≤
    u.costs.zero.third^3 + 3*u.costs.one.third^3 + 3*u.costs.two.third^3
  second : 0.96^2 * ∑ j, (b j)^2 ≤ u.net/u.Z^2 + u.costs.vacuum
  cube : c^3 ≤ trace ((diagonal a + SpectralMixture.rotated U b)^3)
  rest : r ≤ u.costs.residual
  full : u.eta*n ≤ 0.96 * (c + r + u.costs.tail)

variable {u : Budget} {U : Matrix I J ℝ} {a : I → ℝ} {b : J → ℝ} {c r n : ℝ}

theorem Mix.bound (h : Mix u U a b c r n) (hu : u.Valid) : n ≤ u.full := by
  obtain ⟨⟨hl,h₀,h₁,h₂,h₃⟩, _, he, hm, hc, _, _, hs, ht, hf, _⟩ := hu
  have hs' : (∑ j, (b j)^2) ≤ u.mid^2 := by linarith only [h.second, hs]
  have ha (i : I) : 0 ≤ a i ∧ a i ≤ u.costs.low := by
    refine ⟨(h.low i).1, ?_⟩
    rcases (h.low i).2 with h' | h' | h'
    · exact h'.trans h₀
    · exact h'.trans h₁
    · exact h'.trans h₂
  have hm' := SpectralMixture.trace_bound U h.cols h.rows a b u.costs.low u.mid u.costs.third
    hm hl ha h.mid (h.third.trans h₃) hs'
  have hc' := MixedPlane.of_power hc (by decide : 3 ≠ 0) (h.cube.trans (hm'.trans ht))
  apply le_of_mul_le_mul_left _ he
  linarith only [h.full, h.rest, hf, hc']

theorem Budget.Valid.comparison (hu : u.Valid) {A : ℝ}
    (hn : 0 ≤ n) (hs : n ≤ u.full) (ha : u.entry.floor ≤ A) :
    n^3 ≤ u.gate * A^3 := by
  obtain ⟨_, _, _, _, _, hg, hp, _, _, _, hc, _⟩ := hu
  exact (pow_le_pow_left₀ hn hs 3).trans
    (hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp ha 3) hg))

end TruthMines.Core.MeasureTheory.GaugeTheory.JointSector
