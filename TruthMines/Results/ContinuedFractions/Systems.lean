module

public import TruthMines.Results.ContinuedFractions.TraceAction
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ActionAlgebra

/-!
# Simultaneous trace systems

The finite set of selected exponent sequences is allowed to grow with
precision. The coordinates and total height cost are fixed first.
All traces at a given matrix use a single box, even for arbitrarily
many exponent sequences.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter Finset
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along)

abbrev Selection := Finset (ℕ → ℕ)

variable [Sampling]

structure System (F : IntermediateField ℚ ℂ) {ι : Type} (x : ι → ℕ → ℚ) where
  control : ∀ i, LinearHeight (x i)
  cost : ℝ
  nonneg : 0 ≤ cost
  family : Selection → ResidueFamily cost

namespace System

variable {F : IntermediateField ℚ ℂ} {I ι : Type} {x : ι → ℕ → ℚ}

/-- All traces that will be used in a finite calculation can act at once. -/
def Reads {C : ℝ} (F : IntermediateField ℚ ℂ) (x : ι → ℕ → ℚ)
    (R : ResidueFamily C) (S : Selection) (P : TraceScale) : Prop :=
  ∀ s ∈ S, (∀ᶠ n in along, s n ≤ P.length n) → ∀ w,
    Acts F x R w 0 1 (complexify (P.entry s))

private theorem combine (P : I → TraceScale)
    (hc : ∀ i, complexify (P i).clock ∈ parameters F x) (S : Selection) (T : Finset I) :
    ∃ R : ResidueFamily (∑ i ∈ T, (P i).cost), ∀ i ∈ T, Reads F x R S (P i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    have he : ∑ b ∈ (∅ : Finset Radix), b.cost = 0 := sum_empty
    exact ⟨he ▸ ResidueFamily.digits ∅ (fun _ : Unit => 0), by simp⟩
  | @insert i T hi ih =>
    rw [sum_insert hi]
    obtain ⟨R, hR⟩ := ih
    let f : S → ℕ → ℕ := Subtype.val
    refine ⟨((P i).family f).prod R, fun j hj s hs h w => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact (TraceScale.acts (f := f) (hc j) ⟨s,hs⟩ h w).left R
    · exact (hR j hj s hs h w).right _

theorem exists_reads [Fintype I] (P : I → TraceScale) (hx : ∀ i, LinearHeight (x i))
    (hc : ∀ i, complexify (P i).clock ∈ parameters F x) :
    ∃ A : System F x, ∀ S i, Reads F x (A.family S) S (P i) := by
  choose R h using fun S => combine P hc S univ
  exact ⟨⟨hx, _, sum_nonneg fun i _ => (P i).nonneg, R⟩, fun S i => h S i (mem_univ i)⟩

/-- At fixed precision, after selecting sufficiently many exponents,
the cost in ordinary degree is zero. -/
def Fits (A : System F x) (w : ℝ) (u : ℕ → ℂ) : Prop :=
  ∀ᶠ S in (atTop : Filter Selection), ∃ l, Acts F x (A.family S) w 0 l u

variable {A : System F x} {u v : ℕ → ℂ} {w W : ℝ}

theorem reads {P : TraceScale} (h : ∀ S, Reads F x (A.family S) S P)
    {s : ℕ → ℕ} (hs : ∀ᶠ n in along, s n ≤ P.length n) (w : ℝ) :
    A.Fits w (complexify (P.entry s)) := by
  filter_upwards [eventually_ge_atTop ({s} : Selection)] with S hS
  exact ⟨1, h S s (hS (mem_singleton_self _)) hs w⟩

theorem param (A : System F x) (h : u ∈ parameters F x) (w : ℝ) : A.Fits w u :=
  Eventually.of_forall fun _ => ⟨0, Acts.level (parameter_level h)⟩

theorem fits_zero (A : System F x) (w : ℝ) : A.Fits w 0 :=
  Eventually.of_forall fun _ => ⟨0, Acts.level (Submodule.zero_mem _)⟩

theorem Fits.approx (h : A.Fits w u) (hv : v - u ∈ growth (-w)) : A.Fits w v := by
  filter_upwards [h] with S hS
  obtain ⟨l, hl⟩ := hS
  exact ⟨l, hl.approx hv⟩

theorem Fits.congr (h : A.Fits w u) (he : u =ᶠ[along] v) : A.Fits w v :=
  h.approx (growth_of_eventuallyEq he.symm)

theorem Fits.add (h : A.Fits w u) (g : A.Fits w v) : A.Fits w (u+v) := by
  filter_upwards [h,g] with S hS gS
  obtain ⟨l,hl⟩ := hS
  obtain ⟨k,hk⟩ := gS
  exact ⟨max l k, (hl.mono (Set.Subset.refl _) le_rfl le_rfl (le_max_left ..)).add
    (hk.mono (Set.Subset.refl _) le_rfl le_rfl (le_max_right ..))⟩

theorem Fits.neg (h : A.Fits w u) : A.Fits w (-u) := by
  filter_upwards [h] with S hS
  obtain ⟨l,hl⟩ := hS
  refine ⟨l, Acts.of_basis fun m i => ?_⟩
  rw [mul_neg]
  exact Submodule.neg_mem _ (hl.apply ((A.family S).mem F m i))

theorem Fits.sub (h : A.Fits w u) (g : A.Fits w v) : A.Fits w (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Fits.mul_gain [Fintype ι] {a : ℝ} (h : A.Fits W u) (g : A.Fits w v)
    (hv : v ∈ growth a) (hw : w + a ≤ W) :
    A.Fits w (u*v) := by
  obtain ⟨H,_,hb⟩ := height_monomials A.control
  filter_upwards [h,g] with S hS gS
  obtain ⟨l,hl⟩ := hS
  obtain ⟨k,hk⟩ := gS
  have hh := Acts.mul (w := w) hl hk hv (generators_growth hb) (by simp) hw
  simp only [Nat.add_zero] at hh
  exact ⟨l+k, hh⟩

theorem Fits.mul [Fintype ι] (h : A.Fits w u) (g : A.Fits w v) (hv : v ∈ growth 0) :
    A.Fits w (u*v) :=
  h.mul_gain g hv (by simp)

/-- A constant represented as one ordinary coordinate plus a term
that can be evaluated to every precision at zero cost. -/
theorem joint (A : System F x) (a : ℂ) (hu : u ∈ level F x 1)
    (h : ∀ w, A.Fits w ((fun _ => a) - u)) [Fintype ι] : JointAction F {a} := by
  refine ⟨ι, inferInstance, x, A.control, A.cost, 1, A.nonneg, fun w => ?_⟩
  obtain ⟨S, l, hl⟩ := (h w).exists
  refine ⟨(A.family S).stride l, ?_⟩
  rintro _ rfl
  have hh := (hl.stride.mono (Set.Subset.refl _) le_rfl (Nat.zero_le 1) le_rfl).add
    (Acts.level hu)
  rwa [sub_add_cancel] at hh

end System
end TruthMines.ContinuedFractions
