module

public import TruthMines.Results.DigitIndependence.Band
public import TruthMines.Results.DigitIndependence.Directions

/-!
# Finite tables with restrictions on the support of coefficients

An integer-valued prefix uses nonnegative powers of the base. We record
this by the nonnegativity of their rates at the real place. Passing to
an independent table will cost a fixed amount in this bound.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

variable [Sampling] {A I : Type} [Fintype A] [Fintype I] {w : Place ℚ}
  {P Q R : ℝ → ℝ → Prop} {x : A → Limit} {z : I → Limit} {u v : Limit} {c : ℝ}

def Written (w : Place ℚ) (P : ℝ → ℝ → Prop) (x : A → Limit) (u : Limit) :=
  ∃ a : A → Limit, (∀ i, InBand w P (a i)) ∧ ∑ i, x i * a i = u

namespace Written

theorem entry (x : A → Limit) (i : A) (hu : InBand w P u) : Written w P x (x i * u) := by
  refine ⟨fun j => if i = j then u else 0,fun j => ?_,by simp⟩
  dsimp only
  split
  · exact hu
  · exact InBand.zero

theorem add (hu : Written w P x u) (hv : Written w P x v) : Written w P x (u+v) := by
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  refine ⟨fun i => a i + b i,fun i => (ha i).add (hb i),?_⟩
  simp only [mul_add]
  erw [Finset.sum_add_distrib]

theorem sub (hu : Written w P x u) (hv : Written w P x v) : Written w P x (u-v) := by
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  refine ⟨fun i => a i - b i,fun i => (ha i).sub (hb i),?_⟩
  simp only [mul_sub]
  erw [Finset.sum_sub_distrib]
  rfl

theorem mul (hu : Written w P x u) (hv : InBand w Q v)
    (h : ∀ a b c d, P a b → Q c d → R (a+c) (b+d)) : Written w R x (u*v) := by
  obtain ⟨a,ha,rfl⟩ := hu
  refine ⟨fun i => a i * v,fun i => (ha i).mul hv h,?_⟩
  erw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm

/-- Change coordinates after multiplication by a fixed denominator. -/
theorem transform (hu : Written w P x u) (hv : ∀ j, Written w Q z (v * x j))
    (h : ∀ a b c d, Q a b → P c d → R (a+c) (b+d)) : Written w R z (v*u) := by
  obtain ⟨a,ha,rfl⟩ := hu
  choose b hb he using hv
  refine ⟨fun i => ∑ j, b j i * a j, fun i => InBand.sum fun j _ => (hb j i).mul (ha j) h,?_⟩
  conv_lhs =>
    enter [2,i]
    erw [Finset.mul_sum]
  erw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← mul_assoc,← he j]
    erw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc ..).symm

end Written

def above (c k a b : ℝ) := line c a b ∧ -a ≤ k

omit [Sampling] in
theorem line_add (c : ℝ) (a b u v : ℝ) (h : line c a b) (h' : line c u v) :
    line c (a+u) (b+v) := by
  unfold line at *
  rw [h,h',mul_add]

omit [Sampling] in
theorem above_add (c k : ℝ) (a b u v : ℝ) (h : above c k a b) (h' : above c 0 u v) :
    above c k (a+u) (b+v) :=
  ⟨line_add c _ _ _ _ h.1 h'.1,by linarith only [h.2,h'.2]⟩

end TruthMines.DigitIndependence
