module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Levels

/-!
# Comparing partial and total degrees

Monomials in a box of side length `D` span all polynomials of total degree
at most `D`, and have total degree at most the number of coordinates times
`D`. The bound on their sampled rank will use a covering of a dilated box
by translates of the original box.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence
open scoped Pointwise

variable {F : IntermediateField ℚ ℂ}

variable {ι : Type} [Fintype ι] {x : ι → ℕ → ℚ} {D E : ℕ}

/-- Span of all the monomials with partial degrees bounded by `D`. -/
def boxSpan (F : IntermediateField ℚ ℂ) (x : ι → ℕ → ℚ) (D : ℕ) : Submodule F (ℕ → ℂ) :=
  Submodule.span F (Set.range fun a : Powers ι D => complexify (powerProduct x _ a))

theorem mem_boxSpan (x : ι → ℕ → ℚ) (a : Powers ι D) : complexify (powerProduct x _ a) ∈ boxSpan F x D :=
  Submodule.subset_span (Set.mem_range_self a)

theorem one_le_boxSpan : 1 ≤ boxSpan F x D := by
  rw [Submodule.one_le]
  simpa using mem_boxSpan (F := F) x (0 : Powers ι D)

theorem generators_le_boxSpan : generators F x ≤ boxSpan F x 1 := by
  classical
  refine sup_le one_le_boxSpan (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  let a : Powers ι 1 := fun j => if j = i then 1 else 0
  have he : powerProduct x _ a = x i := by
    unfold powerProduct
    rw [Finset.prod_eq_single i]
    · simp [a]
    · intro j _ hj
      simp [a, hj]
    · simp
  rw [Function.comp_apply, ← he]
  exact mem_boxSpan x a

theorem boxSpan_mul : boxSpan F x D * boxSpan F x E ≤ boxSpan F x (D + E) := by
  unfold boxSpan
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  let c : Powers ι (D + E) := fun i =>
    ⟨(a i).val + (b i).val, by have := (a i).isLt; have := (b i).isLt; omega⟩
  apply Submodule.subset_span
  exact ⟨c, by simp [powerProduct, c, pow_add, Finset.prod_mul_distrib]⟩

theorem pow_le_boxSpan : generators F x ^ D ≤ boxSpan F x D := by
  induction D with
  | zero => rw [pow_zero]; exact one_le_boxSpan
  | succ D ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih generators_le_boxSpan).trans boxSpan_mul

omit [Fintype ι] in
private theorem prod_generators_mem (a : Powers ι D) (s : Finset ι) :
    ∏ i ∈ s, complexify (x i) ^ (a i).val ∈ generators F x ^ (s.card * D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Submodule.one_le.mp (le_refl (1 : Submodule F (ℕ → ℂ)))]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm (s.card * D) D, pow_add]
    exact Submodule.mul_mem_mul ((pow_le_pow_right' (one_le_generators (F := F) (x := x))
      (Nat.le_of_lt_succ (a i).isLt)) (Submodule.pow_mem_pow _ (mem_generators (F := F) x i) _)) ih

theorem boxSpan_le_pow : boxSpan F x D ≤ generators F x ^ (Fintype.card ι * D) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  simpa [powerProduct, map_prod] using prod_generators_mem (F := F) (x := x) a Finset.univ

theorem generators_growth [Sampling] {H : ℝ}
    (h : ∀ D : ℕ, HeightBound (fun a : Powers ι D => powerProduct x _ a) (D * H)) :
    generators F x ≤ (growth H).restrictScalars F := by
  refine generators_le_boxSpan.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨a, rfl⟩
  have hu := (h 1).growth a
  simpa only [Nat.cast_one, one_mul] using! hu

/-- Strip off a multiple of the side length in every exponent. -/
theorem split_monomial (x : ι → ℕ → ℚ) (hD : 0 < D) (L : ℕ) (b : Powers ι (L * D)) :
    ∃ (a : Powers ι L) (r : Powers ι D),
      powerProduct x _ b = powerProduct x _ a ^ D * powerProduct x _ r := by
  let a : Powers ι L := fun i => ⟨(b i).val / D, (Nat.div_lt_iff_lt_mul hD).mpr (by
    rw [Nat.succ_mul]
    have := (b i).isLt
    omega)⟩
  let r : Powers ι D := fun i => ⟨(b i).val % D, (Nat.mod_lt _ hD).trans (Nat.lt_succ_self _)⟩
  refine ⟨a, r, ?_⟩
  simp only [powerProduct, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_add]
  exact congrArg (fun k : ℕ => x i ^ k) (by simpa [a, r, mul_comm] using
    (Nat.div_add_mod (b i).val D).symm)

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
