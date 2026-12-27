module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullRun

/-!
# Agreement with the classical double-null vacuum hierarchy
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {P : Patch} {a : ℝ}

section

variable (ha : a ∈ Ioo P.lo P.hi) (I : VacuumJetInitialData4)
    (J K : DoubleNullJetData4)
    (hJ : JetDataContDiffOn4 2 P.lo P.hi J)
    (hK : JetDataContDiffOn4 3 P.lo P.hi K)
    (hl : ∀ z ∈ cylH4 P.lo P.hi, 0 < J.Ω₀ z)
    (hg : ∀ z ∈ cylH4 P.lo P.hi, 0 < J.g22 z)
    (hd : ∀ z ∈ cylH4 P.lo P.hi, 0 < J.g22 z * J.g33 z - (J.g23 z)^2)
    (hl' : ∀ z ∈ cylH4 P.lo P.hi, 0 < K.Ω₀ z)
    (hg' : ∀ z ∈ cylH4 P.lo P.hi, 0 < K.g22 z)
    (hd' : ∀ z ∈ cylH4 P.lo P.hi, 0 < K.g22 z * K.g33 z - (K.g23 z)^2)

lemma step1_eq :
    step1 P a I J = solveVacuumStage1 ha I J hJ hl hg hd := by
  have he : evolve P a (stage1ODE_A4 J.Ω₀ J.g22 J.g23 J.g33) (stage1ODE_F4 J) (stage1ODE_y0 I J) =
      stage1SolP ha I J hJ hl hg hd := by
    unfold stage1SolP
    apply evolve_eq
  unfold step1
  rw [he]
  rfl

lemma step2_eq :
    step2 P a I J = solveVacuumStage2 ha I J hJ hl hg hd := by
  have he : evolve P a (stage2ODE_A4 J.g22 J.g23 J.g33) (stage2ODE_F4 J) (stage2ODE_y0 I) =
      stage2SolK ha I J hJ hl hg hd := by
    unfold stage2SolK
    apply evolve_eq
  unfold step2
  rw [he]
  rfl

lemma step3_eq :
    step3 P a I J = solveVacuumStage3 ha I J hJ hl hg hd := by
  have he : evolve P a (zeroFin1ODE_A4) (stage3ODE_F4 J) (stage3ODE_y0 I) =
      stage3SolW1 ha I J hJ hl hg hd := by
    unfold stage3SolW1
    apply evolve_eq
  unfold step3
  rw [he]
  rfl

lemma step5_eq :
    step5 P a I J K = solveVacuumStage5 ha I J K hJ hK hl hg hd hl' hg' hd' := by
  have he : evolve P a (stage5ODE_A4 K.g22 K.g23 K.g33) (stage5ODE_F4 J K) (stage5ODE_y0 I) =
      stage5SolH ha I J K hJ hK hl hg hd hl' hg' hd' := by
    unfold stage5SolH
    apply evolve_eq
  unfold step5
  rw [he]
  rfl

lemma step6_eq :
    step6 P a I K = solveVacuumStage6 ha I K hK hl' hg' hd' := by
  have he : evolve P a (zeroFin1ODE_A4) (stage6ODE_F4 K) (stage6ODE_y0 I) =
      stage6SolW2 ha I K hK hl' hg' hd' := by
    unfold stage6SolW2
    apply evolve_eq
  unfold step6
  rw [he]
  rfl

end

theorem run_eq {r : ℕ} (ha : a ∈ Ioo P.lo P.hi) (I : VacuumJetInitialData4)
    (hI : VacuumJetInitialContDiffOn4 (r + 17) P.lo P.hi I)
    (hl : ∀ z ∈ cylH4 P.lo P.hi, 0 < I.Ω₀ z)
    (hg : ∀ z ∈ cylH4 P.lo P.hi, 0 < I.g22 z)
    (hd : ∀ z ∈ cylH4 P.lo P.hi, 0 < I.g22 z * I.g33 z - (I.g23 z)^2) :
    run P a I = solveDoubleNullVacuumJet ha I hI hl hg hd := by
  unfold solveDoubleNullVacuumJet
  simp only [← step6_eq (P := P),← step5_eq (P := P),← step3_eq (P := P),
    ← step2_eq (P := P),← step1_eq (P := P)]
  rfl

end TruthMines.SubextremalKerrHorizonGluing.Collar
