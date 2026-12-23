import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWCorrectedScalarRprimeBundleProbe

noncomputable section
open Set Complex MeasureTheory
open scoped SchwartzMap Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex

namespace OSWForwardTubeSuffixDirection

/-- Physical translation of the later slots across one cut. In momentum
coordinates its dual axis is the sum of the later momenta, not the
difference of two neighbouring momentum coordinates. -/
def suffixTime {k : ℕ} (j : Fin k) : Tuples (k+1) :=
  fun i => if j.val < i.val then EuclideanSpace.single 0 (1:ℝ) else 0

theorem suffixTime_0 {k : ℕ} (j : Fin k) (i : Fin (k+1)) :
    suffixTime j i 0=(if j.val < i.val then 1 else 0) := by
  unfold suffixTime
  split <;> simp [EuclideanSpace.single]

theorem suffixTime_spatial {k : ℕ} (j : Fin k) (i : Fin (k+1)) (p : Fin 3) :
    suffixTime j i p.succ=0 := by
  unfold suffixTime
  split <;> simp [EuclideanSpace.single,Fin.succ_ne_zero]

theorem suffixTime_nonzero {k : ℕ} (j : Fin k) : suffixTime j≠0 := by
  intro he
  have h := congrArg (fun x : Tuples (k+1)=>x j.succ 0) he
  rw [suffixTime_0,if_pos (by simpa only [Fin.val_succ] using Nat.lt_succ_self j.val)] at h
  simpa using h

theorem suffixTime_change_spaceGaps {k : ℕ} (i : Fin k) (t : ℝ) (X : Tuples (k+1)) :
    spaceGaps (X+t • suffixTime i)=spaceGaps X := by
  funext j
  ext p
  change (X+t • suffixTime i) j.succ p.succ-(X+t • suffixTime i) j.castSucc p.succ =
    X j.succ p.succ-X j.castSucc p.succ
  simp only [Pi.add_apply,Pi.smul_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    suffixTime_spatial,mul_zero,add_zero]

theorem suffixTime_change_timeGaps {k : ℕ} (i : Fin k) (t : ℝ) (X : Tuples (k+1)) :
    timeGaps (X+t • suffixTime i)=Function.update (timeGaps X) i (timeGaps X i+t) := by
  funext j
  by_cases h : i=j
  · subst j
    rw [Function.update_self]
    simp only [timeGaps,Pi.add_apply,Pi.smul_apply,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul,suffixTime_0]
    have h₀ : ¬ i.val < i.castSucc.val := by simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have h₁ : i.val < i.succ.val := by simp only [Fin.val_castSucc, Fin.val_succ]; omega
    simp only [h₀,h₁,if_true,if_false,mul_one,mul_zero,add_zero]
    push_cast
    ring
  · rw [Function.update_of_ne (Ne.symm h)]
    simp only [timeGaps,Pi.add_apply,Pi.smul_apply,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul,suffixTime_0]
    have hval : i.val≠j.val := fun he => h (Fin.ext he)
    by_cases hil : i.val < j.val
    · have h₀ : i.val < j.castSucc.val := by simp only [Fin.val_castSucc, Fin.val_succ]; omega
      have h₁ : i.val < j.succ.val := by simp only [Fin.val_castSucc, Fin.val_succ]; omega
      simp only [h₀,h₁,if_true,mul_one]
      push_cast
      ring
    · have h₀ : ¬ i.val < j.castSucc.val := by simp only [Fin.val_castSucc, Fin.val_succ]; omega
      have h₁ : ¬ i.val < j.succ.val := by simp only [Fin.val_castSucc, Fin.val_succ]; omega
      simp only [h₀,h₁,if_false,mul_zero,add_zero]

#print axioms suffixTime_nonzero
#print axioms suffixTime_change_spaceGaps
#print axioms suffixTime_change_timeGaps
end OSWForwardTubeSuffixDirection
