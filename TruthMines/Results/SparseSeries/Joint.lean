module

public import TruthMines.Results.SparseSeries.Sampling
public import TruthMines.Results.ContinuedFractions.Disjoint

/-!
# Simultaneous sampling with previously known fields

Select the scales jointly with the digit errors at each horizon.
The other generators admit representations for any sampling filter.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.ContinuedFractions Digits TruthMines.Core.Combinatorics.Words

theorem digits_admit {b K R : ℕ} {x : ℝ} (hb : 1 < b) (h : LogErrors b x K R) :
    Admits (x : ℂ) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually
    (h.comparison hb)
  obtain ⟨E,hE,he⟩ := eventually_iff_exists_mem.mp ht
  choose! y hy hd using he
  let P (t : ℕ) := errors b x (y t) 0 (2^t)
  refine ⟨P,id,R*log (2:ℝ),mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)),?_,?_⟩
  · filter_upwards [hE] with t h
    refine (hd t h).trans_eq ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
    ring
  intro s T M hW
  apply finiteApproximationField_le_actionField
  refine FiniteRep.mem ⟨⊥, inferInstance, ?_⟩
  apply represent_with_errors ⊥ (y := fun n => y (T n)) (K := (K+1)*4) hb
  · filter_upwards [hW.tends.eventually hE, (eventually_gt_atTop 0).filter_mono along_le]
      with n h hn
    rw [mul_assoc]
    exact hy _ h _ (by omega)
  · intro j
    obtain ⟨B,hB⟩ := hW.middle (2^j)
    refine ⟨B, ?_⟩
    filter_upwards [hB, hW.fits (2^j)] with n hn hf
    apply hn
    · exact filter_subset_filter _ (Ico_subset_Ico (Nat.zero_le _) hf)
    · intro k hk
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hk).1
      exact ⟨h₁,h₂.le⟩

theorem joint_le : fractionField ⊔ combinedField ≤ windowField := by
  refine sup_le (windowField_of_all (@fractionField_le)) ?_
  unfold combinedField
  refine sup_le (windowField_of_all ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
  · intro s
    exact (sup_le mahlerField_finite_le lacunaryField_finite_le).trans
      finiteApproximationField_le_actionField
  · rintro _ ⟨b,K,R,x,hb,hx,rfl⟩
    exact (digits_admit hb hx).mem

end TruthMines.SparseSeries
