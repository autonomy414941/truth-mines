-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Extract the valuation ring and PlaceBound from Height.Center and WeilHeight.
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TruthMines.Core.NumberTheory.Vojta.Geometry.Ultrafield.Basic
public import TruthMines.Core.NumberTheory.Arith.Place.Value
import TruthMines.Core.NumberTheory.Arith.Place.Product

/-! # The valuation ring of bounded elements at a sequence of places -/

noncomputable section
open Filter Topology
open TruthMines.Core.NumberTheory.Arith

public section

namespace TruthMines.Core.NumberTheory.Vojta.Geometry

abbrev PlaceBound := Option Nat.Primes →₀ ℝ

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} (u : Ultrafilter ι) {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (v : ∀ i, Place (F i))

lemma exists_placeBound {f : Place K → ℝ} (hf : Function.HasFiniteSupport f) :
    ∃ C : PlaceBound, ∀ w, f w ≤ C w.base := by
  let g : Place K → PlaceBound := fun w => Finsupp.single w.base (f w)
  obtain ⟨C, hC⟩ := ((show (Function.support f).Finite from hf).image g).bddAbove
  refine ⟨C ⊔ 0, fun w => ?_⟩
  change f w ≤ max (C _) 0
  by_cases hw : f w = 0
  · rw [hw]
    exact le_max_right ..
  refine le_max_of_le_left ?_
  simpa [g] using hC (show g w ∈ _ from ⟨w, hw, rfl⟩) w.base

lemma exists_abv_placeBound (a : K) :
    ∃ C : PlaceBound, ∀ w : Place K, w.abv a ≤ Real.exp (C w.base) := by
  obtain ⟨C, hC⟩ := exists_placeBound (Place.hasFiniteSupport_log a)
  exact ⟨C, fun w => (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (hC w))⟩

private def upperSet : Set (Ultrafield u F) :=
  {a | ∃ b, Ultrafield.mk b = a ∧
    ∃ C : PlaceBound, ∀ᶠ i in u, (v i).abv (b i) ≤ Real.exp (C (v i).base)}

private lemma triangle (w : Place K) {a b : K} {M : ℝ}
    (ha : w.abv a ≤ Real.exp M) (hb : w.abv b ≤ Real.exp M) :
    w.abv (a + b) ≤ Real.exp (Finsupp.single none (Real.log 2) w.base + M) := by
  by_cases hw : w.IsInf
  · rw [show w.base = none from hw, Finsupp.single_eq_same, Real.exp_add,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), two_mul]
    exact (w.abv.add_le ..).trans (add_le_add ha hb)
  · rw [Finsupp.single_eq_of_ne (show w.base ≠ none from hw), zero_add]
    exact (w.isNonarchimedean hw ..).trans (max_le ha hb)

/-- Ring of adèlically bounded elements at the given ultrasequence of places. -/
def centerRing : ValuationSubring (Ultrafield u F) where
  carrier := upperSet u v
  zero_mem' := ⟨0, map_zero _, 0, Eventually.of_forall fun _ => by simp⟩
  one_mem' := ⟨1, map_one _, 0, Eventually.of_forall fun _ => by simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl, C, h⟩
    exact ⟨-a, map_neg .., C, by simpa using h⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl, C, ha⟩ ⟨b, rfl, D, hb⟩
    refine ⟨a+b, map_add .., Finsupp.single none (Real.log 2) + (C ⊔ D), ?_⟩
    filter_upwards [ha, hb] with i ha hb
    exact triangle (v i)
      (ha.trans (Real.exp_le_exp.mpr (le_max_left ..)))
      (hb.trans (Real.exp_le_exp.mpr (le_max_right ..)))
  mul_mem' := by
    rintro _ _ ⟨a, rfl, C, ha⟩ ⟨b, rfl, D, hb⟩
    refine ⟨a*b, map_mul .., C+D, ?_⟩
    filter_upwards [ha, hb] with i ha hb
    rw [Finsupp.add_apply, Real.exp_add, Pi.mul_apply, map_mul]
    exact mul_le_mul ha hb ((v i).abv.nonneg _) (Real.exp_pos _).le
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ := Ultrafield.mk_surjective x
    have : ∀ᶠ i in u, (v i).abv (a i) ≤ 1 ∨ 1 ≤ (v i).abv (a i) :=
      Eventually.of_forall fun _ => le_total ..
    rcases Ultrafilter.eventually_or.mp this with h|h
    · exact Or.inl ⟨a, rfl, 0, by simpa using h⟩
    · refine Or.inr ⟨a⁻¹, Ultrafield.mk_inv a, 0, ?_⟩
      filter_upwards [h] with i hi
      simpa using inv_le_one_of_one_le₀ hi

lemma mk_mem_centerRing (a : ∀ i, F i) :
    Ultrafield.mk a ∈ centerRing u v ↔
      ∃ C : PlaceBound, ∀ᶠ i in u, (v i).abv (a i) ≤ Real.exp (C (v i).base) := by
  refine ⟨?_, fun h => ⟨a, rfl, h⟩⟩
  rintro ⟨b, e, C, hb⟩
  refine ⟨C, ?_⟩
  filter_upwards [Ultrafield.mk_eq_mk.mp e, hb] with i hi hi'
  rwa [← hi]

end TruthMines.Core.NumberTheory.Vojta.Geometry
