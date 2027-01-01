/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.AngularFredholm
public import TruthMines.Core.Analysis.HolderSpaces.PeriodicCompactInclusion
public import TruthMines.Core.OperatorTheory.Fredholm.Atkinson

/-! # Fredholm index for every real angular constant shift -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 700000

open scoped NNReal

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces TruthMines.Core.OperatorTheory.Fredholm

variable {m : ℕ} {α : ℝ≥0}

theorem angularInclusion_isCompact (hα : 0<α) (hα₁ : α<1) :
    IsCompactOperator (angularInclusionCLM (m:=m) hα₁.le) := by
  have h : angularInclusionCLM (m:=m) hα₁.le =
      evenPeriodicLowerCLM (m:=m) (n:=m+2) (by omega) hα₁.le := by
    ext u x
    rw [angularInclusionCLM_apply,evenPeriodicLowerCLM_apply]
  rw [h]
  exact isCompactOperator_evenPeriodicLowerCLM (by omega) hα hα₁

/-- All real shifts of the weighted angular operator are Fredholm of
index zero, including the negative spectral shifts. The explicit
kernel and solvability statements for nonnegative shifts remain as
in the preceding theorem. -/
theorem weightedAngular_isFredholm_index_zero_allShifts (hα : 0<α) (hα₁ : α<1)
    (i j : ℕ) {k : ℝ} (hk : 0<k) (ν : ℝ) :
    (weightedAngularOperator (m:=m) hα hα₁.le i j k ν).IsFredholm ∧
      (weightedAngularOperator (m:=m) hα hα₁.le i j k ν).index=0 := by
  let T := weightedAngularOperator (m:=m) hα hα₁.le i j k 0
  let K := (-ν) • angularInclusionCLM (m:=m) hα₁.le
  have hT : T.IsFredholm ∧ T.index=0 :=
    weightedAngular_isFredholm_index_zero hα hα₁ i j hk (le_refl 0)
  have hK : IsCompactOperator K := by
    change IsCompactOperator ((-ν) • (⇑(angularInclusionCLM (m:=m) hα₁.le)))
    exact (angularInclusion_isCompact (m:=m) hα hα₁).smul (-ν)
  have he : weightedAngularOperator (m:=m) hα hα₁.le i j k ν=T+K := by
    ext u x
    simp only [T,K,weightedAngularOperator,sub_apply,
      add_apply,smul_apply,EvenPeriodic2.sub_apply,
      EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply]
    ring
  rw [he]
  exact ⟨isFredholm_add_compact hT.1 hK,(index_add_compact hT.1 hK).trans hT.2⟩

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
