/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Ambient
public import TruthMines.Results.TripleProductBasic.Statement.HarishChandra

/-!
# All representatives of the support and their logarithmic heights
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical

namespace Geometry

/-- Use χ on the physical line bundle and −χ on the Whittaker
side, also in the last Fourier variable. -/
def opposite (χ : Scale v) : Scale v :=
  ⟨-χ.val, by simpa using χ.property⟩

/-- A physical Iwasawa frame, including all compact and
unipotent coordinates. -/
structure Frame where
  x : Base
  w : Angles v
  d : LocalField v
  r : Rotation v
  u : Uppers v
  k : CompactFactors v

def Frame.point (e : Frame v) : Ambient v :=
  turn v (coordinates v (fun i => e.x.T i) (fun i => e.x.κ i) e.w e.d) e.r

def Frame.matrices (e : Frame v) : Groups v :=
  fun i => (block v e.r i)⁻¹ * ((e.u i).val * iwasawaDiagonal v (e.x.diagonal i) * (e.k i).val)

def Frame.y (e : Frame v) : Triple v := fun i => (e.u i).val.val 1 2

/-- Permute the three rows and the corresponding axes of the
tensor cube, in the tensor basis of the statement. -/
def exchange (s : Equiv.Perm B) (p : Ambient v) : Ambient v :=
  (p.1 ∘ s,fun a => p.2 (a ∘ s.symm))

/-- Full S₃ symmetry for uniform auxiliary weights. More generally
every permutation preserving the two sets of weights acts. -/
def symmetric (A : Weights) (b : Physical v) : Prop :=
  ∀ s : Equiv.Perm B, A.standard ∘ s = A.standard → A.rankin ∘ s = A.rankin →
    ∀ p g, b (exchange v s p) (g ∘ s) = b p g

def covered (b : Physical v) : Prop :=
  ∀ p g, b p g ≠ 0 → ∃ e : Frame v, p = e.point v ∧ g = e.matrices v

/-- v.step governs the ambient metric. Logarithmic size uses
the normalized field module q per step. -/
def depth (z : LocalField v) : ℕ := sInf {n : ℕ | ‖z‖ ≤ v.step ^ n}

def heightAt (l : ℕ) : ℝ := 1 + l * Real.log (v.asIdeal.absNorm : ℝ)

/-- Bound the two diagonal entries of the lower block and
the off-diagonals of that matrix and its inverse. -/
def lowerLevel (x : Base) (y : Triple v) : ℕ :=
  univ.sup fun i => max ((x.b i : ℤ) - x.a i).natAbs
    (max (depth v (y i)) (depth v (y i * power v ((x.b i : ℤ) - x.a i))))

/-- In row coordinates retain both orders, the inverse product
of the pivots and the unipotent coordinate d / [c]. -/
def rowLevel (x : Base) (w : Angles v) (d : LocalField v) : ℕ :=
  max (univ.sup x.T) (max (∑ i, x.κ i) (depth v (d / ∏ i, fiber v x w i)))

/-- A product representative as in (4.2.8). We include both
top and bottom diagonal scales, which also bounds the convention
using just the bottom one. -/
def height (x : Base) (w : Angles v) (y : Triple v) (d : LocalField v) : ℝ :=
  heightAt v (univ.sup fun i => 2 * x.a i + x.b i) *
    heightAt v (univ.sup fun i => ((x.a i : ℤ) - x.b i).natAbs) *
    heightAt v (univ.sup x.a) * heightAt v (lowerLevel v x y) *
    heightAt v (rowLevel v x w d)

/-- Every matrix and row representative of every supported point
satisfies the bound. Powers of the product height accommodate
the exponent comparison in (4.2.9). -/
def physicalRapid (cutoff : ℕ → ℝ) (b : Physical v) : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ (cutoff D ≤ rootQ v → C = 1) ∧
    ∀ e : Frame v,
      ‖b (e.point v) (e.matrices v)‖ * height v e.x e.w (e.y v) e.d ^ D ≤
        C * HC.xi v e.x (e.y v)

end Geometry

end TruthMines.Results.TripleProductBasic
