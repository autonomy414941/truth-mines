module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.ZeroBoxes

/-!
# Multiplicity-weighted integration over the primitive zero family

All sums below use the native finite zero boxes and their analytic
orders. Keeping this positive linear functional explicit simplifies
both the type-I and type-II bounds.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Finset
open scoped Classical

/-- Sum of a real-valued test function over a character's actual zeros,
weighted by analytic multiplicity. The zero conductor is excluded. -/
noncomputable def zeroWeightedSum {q:ℕ} (χ:DirichletCharacter ℂ q)
    (σ T:ℝ) (f:ℂ→ℝ) : ℝ :=
  if hq:q=0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ z∈dirichletZeroBox χ σ T,(analyticOrderNatAt (poleFreeLFunction χ) z:ℝ)*f z

theorem zeroWeightedSum_eq {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (σ T:ℝ) (f:ℂ→ℝ) :
    zeroWeightedSum χ σ T f =
    ∑ z∈dirichletZeroBox χ σ T,(analyticOrderNatAt (poleFreeLFunction χ) z:ℝ)*f z := by
  simp [zeroWeightedSum, NeZero.ne q]

/-- The positive functional over all primitive characters of bounded
positive conductor and their nontrivial zeros in the given box. -/
noncomputable def familyZeroWeightedSum (Q:ℕ) (σ T:ℝ)
    (f:∀ q:ℕ,DirichletCharacter ℂ q→ℂ→ℝ) : ℝ :=
  ∑ q∈Icc 1 Q,∑ χ:DirichletCharacter ℂ q with χ.IsPrimitive,
    zeroWeightedSum χ σ T (f q χ)

theorem familyZeroWeightedSum_one (Q:ℕ) (σ T:ℝ) :
    familyZeroWeightedSum Q σ T (fun _ _ _=>1)=dirichletFamilyZeroCount Q σ T := by
  unfold familyZeroWeightedSum dirichletFamilyZeroCount
  apply sum_congr rfl
  intro q hq
  let : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
  apply sum_congr rfl
  intro χ _
  rw [zeroWeightedSum_eq,dirichletZeroBoxCount_eq]
  simp

theorem familyZeroWeightedSum_mono {Q:ℕ} {σ T:ℝ}
    {f g:∀ q:ℕ,DirichletCharacter ℂ q→ℂ→ℝ}
    (h:∀ q∈Icc 1 Q,∀ [NeZero q] (χ:DirichletCharacter ℂ q),χ.IsPrimitive→
      ∀ z∈dirichletZeroBox χ σ T,f q χ z≤g q χ z) :
    familyZeroWeightedSum Q σ T f≤familyZeroWeightedSum Q σ T g := by
  unfold familyZeroWeightedSum
  refine sum_le_sum fun q hq=>?_
  let : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
  refine sum_le_sum fun χ hχ=>?_
  rw [zeroWeightedSum_eq,zeroWeightedSum_eq]
  exact sum_le_sum fun z hz=>mul_le_mul_of_nonneg_left
    (h q hq χ (mem_filter.mp hχ).2 z hz) (by positivity)

theorem familyZeroWeightedSum_zero (Q:ℕ) (σ T:ℝ) :
    familyZeroWeightedSum Q σ T (fun _ _ _=>0)=0 := by
  simp [familyZeroWeightedSum,zeroWeightedSum]

theorem familyZeroWeightedSum_nonneg {Q:ℕ} {σ T:ℝ}
    {f:∀ q:ℕ,DirichletCharacter ℂ q→ℂ→ℝ}
    (h:∀ q∈Icc 1 Q,∀ [NeZero q] (χ:DirichletCharacter ℂ q),χ.IsPrimitive→
      ∀ z∈dirichletZeroBox χ σ T,0≤f q χ z) :
    0≤familyZeroWeightedSum Q σ T f := by
  rw [← familyZeroWeightedSum_zero Q σ T]
  exact familyZeroWeightedSum_mono h

theorem familyZeroWeightedSum_add (Q:ℕ) (σ T:ℝ)
    (f g:∀ q:ℕ,DirichletCharacter ℂ q→ℂ→ℝ) :
    familyZeroWeightedSum Q σ T (fun q χ z=>f q χ z+g q χ z)=
      familyZeroWeightedSum Q σ T f+familyZeroWeightedSum Q σ T g := by
  unfold familyZeroWeightedSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q hq=>?_
  let : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
  rw [← sum_add_distrib]
  refine sum_congr rfl fun χ _=>?_
  simp only [zeroWeightedSum_eq,mul_add,sum_add_distrib]

theorem familyZeroWeightedSum_const_mul (Q:ℕ) (σ T c:ℝ)
    (f:∀ q:ℕ,DirichletCharacter ℂ q→ℂ→ℝ) :
    familyZeroWeightedSum Q σ T (fun q χ z=>c*f q χ z)=
      c*familyZeroWeightedSum Q σ T f := by
  unfold familyZeroWeightedSum
  rw [mul_sum]
  refine sum_congr rfl fun q hq=>?_
  let : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
  rw [mul_sum]
  refine sum_congr rfl fun χ _=>?_
  rw [zeroWeightedSum_eq,zeroWeightedSum_eq,mul_sum]
  exact sum_congr rfl fun _ _=>by ring

end TruthMines.Core.NumberTheory.Analytic
