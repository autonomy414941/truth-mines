/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Glue

/-!
# A well-defined physical section on the open orbit

We give the value on every frame, extend by zero off the orbit
and prove compact invariance for arbitrary rotations.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

@[expose] public def Extends (F : Bundle v) (b : Physical v) : Prop :=
  (∀ T κ w d r g, b (turn v (coordinates v T κ w d) r) g =
    prolong F T κ w d (block v r * g)) ∧
  ∀ p g, p ∉ openOrbit v → b p g = 0

public lemma extension {F : Bundle v} (hf : frameInvariant v F) : ∃ b, Extends F b := by
  have he (p : Ambient v) (g : Groups v) : ∃ z : ℂ,
      (∀ T κ w d r, p = turn v (coordinates v T κ w d) r →
        z = prolong F T κ w d (block v r * g)) ∧
      (p ∉ openOrbit v → z = 0) := by
    by_cases hp : p ∈ openOrbit v
    · obtain ⟨T,κ,w,d,r,h⟩ := hp
      exact ⟨_,fun _ _ _ _ _ h' => overlap hf (h.symm.trans h') g,
        fun hn => (hn ⟨T,κ,w,d,r,h⟩).elim⟩
    · exact ⟨0,fun T κ w d r h => (hp ⟨T,κ,w,d,r,h⟩).elim,fun _ => rfl⟩
  choose b hb using he
  exact ⟨b,fun _ _ _ _ _ g => (hb _ g).1 _ _ _ _ _ rfl,fun p g => (hb p g).2⟩

namespace Extends

variable {F : Bundle v} {b : Physical v} (h : Extends F b)
include h

public lemma physical : normalized v b = F := by
  funext T κ w d g
  rw [normalized]
  rw [← turn_one (coordinates v _ _ w d),h.1,block_one,one_mul,prolong]
  have hp (t : Orders) : (0 : Levels) ≤ (fun i => (t i : ℤ)) := fun i => Int.natCast_nonneg _
  have hn : (rootQ v : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne'
  simp only [ite_eq_left (And.intro (hp T) (hp κ)),Int.toNat_natCast,_root_.zpow_neg,
    mul_inv_cancel_left₀ (zpow_ne_zero _ hn)]

public lemma compact (hr : compactRight v F) : physicalCompact v b := by
  intro p s g k
  by_cases hp : p ∈ openOrbit v
  swap
  · have hn : turn v p s ∉ openOrbit v := by
      rintro ⟨T,κ,w,d,r,he⟩
      apply hp
      exact ⟨T,κ,w,d,r*s⁻¹,by rw [← turn_mul,← he,turn_mul,mul_inv_cancel,turn_one]⟩
    rw [h.2 _ _ hn,h.2 _ _ hp]
  obtain ⟨T,κ,w,d,r,rfl⟩ := hp
  rw [turn_mul,h.1,h.1,block_mul]
  have he : block v r * block v s * (fun i => (block v s i)⁻¹ * g i * (k i).val) =
      (fun i => (block v r * g) i * (k i).val) := by
    funext i
    simp only [Pi.mul_apply]
    group
  rw [he,prolong,prolong,hr]

end Extends

end Geometry

end TruthMines.Results.TripleProductBasic
