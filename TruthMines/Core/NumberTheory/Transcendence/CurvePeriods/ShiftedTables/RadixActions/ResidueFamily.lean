module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ResidueBoxes

/-!
# Families of rational residues

The height cost is uniform in the size of the box. Polynomial growth in
its side is needed only for a fixed choice of precision and positions.
Products allow independent choices of residues to be used together.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling)

open Module

variable [Sampling] {C D : ℝ} {F : IntermediateField ℚ ℂ}

/-- Rational coordinates of bounded size and uniform exponential height. -/
structure ResidueFamily (C : ℝ) where
  I : ℕ → Type
  [ft : ∀ m, Fintype (I m)]
  v : ∀ m, I m → ℕ → ℚ
  nonneg : 0 ≤ C
  one : ∀ m, 1 ∈ Set.range (v m)
  mono : Monotone fun m => Set.range (v m)
  bounded : ∀ m i, complexify (v m i) ∈ growth 0
  height : ∀ m, HeightBound (v m) C
  poly : ∃ a b : ℕ, ∀ m, Fintype.card (I m) ≤ a * (m + 1) ^ b

attribute [instance] ResidueFamily.ft

namespace ResidueFamily

def span (R : ResidueFamily C) (F : IntermediateField ℚ ℂ) (m : ℕ) : Submodule F (ℕ → ℂ) :=
  Submodule.span F (Set.range fun i => complexify (R.v m i))

variable (R : ResidueFamily C) (S : ResidueFamily D) {m l : ℕ}

theorem mem (F : IntermediateField ℚ ℂ) (m : ℕ) (i : R.I m) :
    complexify (R.v m i) ∈ R.span F m :=
  Submodule.subset_span (Set.mem_range_self _)

theorem one_mem (F : IntermediateField ℚ ℂ) (m : ℕ) : (1 : ℕ → ℂ) ∈ R.span F m := by
  obtain ⟨i, hi⟩ := R.one m
  simpa only [hi, map_one] using R.mem F m i

theorem span_mono (h : m ≤ l) : R.span F m ≤ R.span F l := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := R.mono h (Set.mem_range_self i)
  exact ⟨j, congrArg complexify hj⟩

theorem span_growth : R.span F m ≤ (growth 0).restrictScalars F := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact R.bounded m i

def prod : ResidueFamily (C + D) where
  I m := R.I m × S.I m
  v m p := R.v m p.1 * S.v m p.2
  nonneg := add_nonneg R.nonneg S.nonneg
  one m := by
    obtain ⟨i, hi⟩ := R.one m
    obtain ⟨j, hj⟩ := S.one m
    exact ⟨(i, j), by simp [hi, hj]⟩
  mono := by
    intro m l h
    rintro _ ⟨p, rfl⟩
    obtain ⟨i, hi⟩ := R.mono h (Set.mem_range_self p.1)
    obtain ⟨j, hj⟩ := S.mono h (Set.mem_range_self p.2)
    exact ⟨(i,j), by simp [hi, hj]⟩
  bounded m p := by
    rw [map_mul]
    simpa only [zero_add] using growth.mul (R.bounded m p.1) (S.bounded m p.2)
  height m := (R.height m).prod (S.height m)
  poly := by
    obtain ⟨a,b,h⟩ := R.poly
    obtain ⟨c,d,k⟩ := S.poly
    refine ⟨a*c,b+d,fun m => ?_⟩
    rw [Fintype.card_prod, pow_add, mul_mul_mul_comm a]
    exact Nat.mul_le_mul (h m) (k m)

theorem span_prod (m : ℕ) :
    (R.prod S).span F m = R.span F m * S.span F m := by
  rw [span, span, span, Submodule.span_mul_span]
  congr 1
  ext u
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, (map_mul complexify _ _).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i,j), map_mul complexify _ _⟩

/-- Count a fixed number of multiplications as one step. -/
def stride (k : ℕ) : ResidueFamily C where
  I m := R.I (m * k)
  v m := R.v (m * k)
  nonneg := R.nonneg
  one m := R.one _
  mono := fun _ _ h => R.mono (Nat.mul_le_mul_right _ h)
  bounded m := R.bounded _
  height m := R.height _
  poly := by
    obtain ⟨a,b,h⟩ := R.poly
    refine ⟨a * (k + 1) ^ b,b,fun m => (h _).trans ?_⟩
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

open scoped Classical in
def digits {κ : Type} [Fintype κ] (B : Finset Radix) (f : κ → Positions) :
    ResidueFamily (∑ b ∈ B, b.cost) where
  I m := Powers κ m
  ft _ := inferInstance
  v _ a := residue B (total f a)
  nonneg := cost_nonneg B
  one m := ⟨0, by simp⟩
  mono := by
    intro m l h
    rintro _ ⟨a, rfl⟩
    exact ⟨fun j => ⟨(a j).val, (a j).isLt.trans_le (Nat.succ_le_succ h)⟩, rfl⟩
  bounded _ _ := residue_growth _ _
  height m := (height_residues B).comp (fun a : Powers κ m => total f a)
  poly := ⟨1, Fintype.card κ, fun m => by simp [Powers]⟩

end ResidueFamily
end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
