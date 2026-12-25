module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.FiniteCondensation

/-!
# Symmetric control of the actual vortex free energy

Unlike the odd-sector sign from reflection positivity, this uses no parity
hypothesis: the same positive occupation argument is applied to the twisted
reference law and to the untwisted one.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

open _root_.MeasureTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Ratio of the partition with one nontrivial center twist to the ordinary partition. -/
noncomputable def twistRatio (β : ℝ) (d : Fin 4) : ℝ :=
  twistedPartition (L := L) β (stack d 0 0) / partitionFunction 2 L β

/-- The vortex free-energy cost in thermal units, `−log(Z⁻/Z)`. -/
noncomputable def vortexFreeEnergy (β : ℝ) (d : Fin 4) : ℝ :=
  -Real.log (twistRatio (L := L) β d)

/-- Finite-volume error budget, transverse prefactor times normal-area exponential. -/
noncomputable def errorBudget (β : ℝ) (d : Fin 4) : ℝ :=
  transverseArea L d * (400*(Real.exp (2*β)-1))^(L d*L 0)

/-- Both normalizations are controlled: for `ε < 1`, the true partition
ratio is between `1−ε` and `1/(1−ε)` on all periodic tori. -/
theorem twistRatio_bounds {β : ℝ} (hβ : 0 ≤ β) (d : Fin 4) (hd : d ≠ 0)
    (hε : errorBudget (L := L) β d < 1) :
    1-errorBudget (L := L) β d ≤ twistRatio (L := L) β d ∧
      twistRatio (L := L) β d ≤ (1-errorBudget (L := L) β d)⁻¹ := by
  let E := errorBudget (L := L) β d
  let t := stack (L := L) d 0 0
  let Z := partitionFunction 2 L β
  let T := twistedPartition β t
  have hZ : 0 < Z := partitionFunction_pos _ _ _
  have lo := electricFlux_le_area_rate (L := L) hβ d hd (0 : ZMod (L d))
  change 2*((1-T/Z)/2) ≤ E at lo
  have rev := partition_difference_le (L := L) hβ d t (fun _ => false)
    (fun A hA => weight_eq_on_avoiding β d hd A hA)
  rw [twistedPartition_false,roots_card d hd] at rev
  have hT : 0 ≤ T := integral_nonneg fun U => (Real.exp_pos _).le
  have upper : T-Z ≤ E*T := rev.trans
    (mul_le_mul_of_nonneg_right (count_weight_le hβ _ _) hT)
  constructor
  · change 1-E ≤ T/Z
    linarith
  · change T/Z ≤ (1-E)⁻¹
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hZ (sub_pos.mpr hε)).mpr
    linarith

/-- Finite-volume vortex free-energy area estimate, expressed directly for
the classical free energy rather than only its electric-sector Fourier dual. -/
theorem abs_vortexFreeEnergy_le {β : ℝ} (hβ : 0 ≤ β) (d : Fin 4) (hd : d ≠ 0)
    (hε : errorBudget (L := L) β d < 1) :
    |vortexFreeEnergy (L := L) β d| ≤ -Real.log (1-errorBudget (L := L) β d) := by
  obtain ⟨lo,hi⟩ := twistRatio_bounds hβ d hd hε
  have hpos := lt_of_lt_of_le (sub_pos.mpr hε) lo
  have hlo := Real.log_le_log (sub_pos.mpr hε) lo
  have hhi := Real.log_le_log hpos hi
  rw [Real.log_inv] at hhi
  unfold vortexFreeEnergy
  rw [abs_neg, abs_le]
  constructor <;> linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
