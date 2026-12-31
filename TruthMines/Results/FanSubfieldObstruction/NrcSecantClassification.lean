module

public import TruthMines.Results.FanSubfieldObstruction.NrcSecantRigidity
public import TruthMines.Results.FanSubfieldObstruction.NrcSecantPoles
public import TruthMines.Results.FanSubfieldObstruction.NrcSecantCremona

/-! # Classification of the degree-two Chowdhury kernel on a conjugate secant -/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open TruthMines.ArcMatrixKernelRigidity
variable {K : Type*} [Field K]

/-- The parent drops rank exactly at the two geometric poles whenever they exist.
The mixed kernel instead persists throughout the admissible part of the line. -/
def SecantClassification.Statement (K : Type*) [Field K] : Prop :=
  ∀ (φ : F9 →+* K) (t : K), (∀ z, t ≠ φ z) →
    IsArc (lift φ t) ∧
    (∃ x, InHeightPencil (lift φ t) 0 pivot x ∧ ∃ C, C.card = 5 ∧ 0 ∉ C ∧ x C ≠ 0) ∧
    ((∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧ InChowdhuryLeftKernel (lift φ t) 2 y) ↔
      t^2 = φ delta) ∧
    (LiesOnNRC (lift φ t) ↔ t^2 = φ delta) ∧
    (ReciprocalClass φ (height φ t) ↔ t^2 = φ delta)

theorem secant_classification [CharP K 3] : SecantClassification.Statement K := by
  intro φ t ht
  refine ⟨isArc φ t ht,secant_mixed_kernel φ t,⟨?_,fun hp => (pole_has_kernel φ t ht hp).2⟩,
    ⟨pole_of_liesOnNRC φ t ht,fun hp => (pole_has_kernel φ t ht hp).1⟩,
    reciprocalClass_iff φ t ht⟩
  rintro ⟨y,⟨C,hC,hne⟩,hy⟩
  by_contra hp
  exact hne (parent_zero_of_nonpole φ t ht hp hy C hC)

/-- An actual GF(81) arc with a nonzero mixed vector, full parent rank and
no containing normal rational curve. -/
theorem mixed_false_positive_gf81 :
    ∃ (φ : F9 →+* GaloisField 3 4) (t : GaloisField 3 4),
      IsArc (lift φ t) ∧ ¬ ReciprocalClass φ (height φ t) ∧ ¬ LiesOnNRC (lift φ t) ∧
      (∃ x, InHeightPencil (lift φ t) 0 pivot x ∧ ∃ C, C.card = 5 ∧ 0 ∉ C ∧ x C ≠ 0) ∧
      ∀ y, InChowdhuryLeftKernel (lift φ t) 2 y → ∀ C, C.card = 5 → y C = 0 := by
  obtain ⟨i,hi⟩ := exists_sqrt_neg_one_galoisField_3_2_mul 2 (by decide)
  let φ : F9 →+* GaloisField 3 4 := F9.embedF9 i hi
  obtain ⟨t,ht,hp⟩ := exists_nonpole_gf81 φ
  obtain ⟨ha,hm,_,hn,hr⟩ := secant_classification φ t ht
  exact ⟨φ,t,ha,fun h => hp (hr.mp h),fun h => hp (hn.mp h),hm,
    fun _ hy => parent_zero_of_nonpole φ t ht hp hy⟩

end TruthMines.FanSubfieldObstruction.NrcSecant
