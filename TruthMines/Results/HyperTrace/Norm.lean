module

public import TruthMines.Results.HyperTrace.Visible
public import TruthMines.Results.HyperTrace.Ranks
public import TruthMines.Results.HyperTrace.Costs
public import TruthMines.Results.MatrixTrace.Evaluation

/-!
# Bounding an iterated inverse on shared masks

The normalized inverse on all axes after the first is a bounded linear
functional on the admissible coefficient class. Applying it coefficient
by coefficient gives an ordinary triangular state on the first axis.
-/

@[expose] public section

namespace TruthMines.Results.HyperTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace MatrixTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}
variable {M D R r : ℕ} {S A B L K δ ε : ℝ} {α β z : ℂ}

lemma inverse_congr {f g : Axes d → ℂ} (p : Parameter) {I : Axes d} (hi : short n d I)
    (h : ∀ J, short n d J → f J = g J) : inverse p d f I = inverse p d g I := by
  induction d with
  | zero => exact h () trivial
  | succ d ih =>
    obtain ⟨I,J⟩ := I
    change I.length ≤ n ∧ short n d J at hi
    rw [inverse,inverse]
    have ht := inv_map p id I (fun L => inverse p d (fun K => f (L,K)) J)
      (fun L => inverse p d (fun K => g (L,K)) J) (by
        intro L hL _
        rw [List.map_id]
        apply ih hi.2
        exact fun K hK => h _ ⟨hL.trans hi.1,hK⟩)
    simpa using ht

lemma joint_bound (h : Plan p n R M S) {f : Axes d → ℂ}
    (hf : (grades n R d).valid (angular S/M) M (fun I => f (expand n d I)))
    {J : Axes d} (hJ : short n d J) :
    ‖inverse p d f J‖ ≤ exp (charge R S d M) := by
  induction d generalizing M with
  | zero =>
    rw [charge,exp_zero]
    exact hf
  | succ d ih =>
    obtain ⟨I,J⟩ := J
    change I.length ≤ n ∧ short n d J at hJ
    obtain ⟨A,hA,hf⟩ := hf
    rw [Budget.further h] at hA
    let B := exp (charge R S d (R*M))
    have hB : 0 < B := exp_pos _
    let L (g : Mini n d → ℂ) := inverse p d (fun K => g (clip n d K)) J / B
    have hs := hA.apply L (by
      intro u v α β
      unfold L
      rw [inverse_mix p d J (fun K => u (clip n d K)) (fun K => v (clip n d K))]
      ring) (by
        intro u hu
        unfold L
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB,div_le_one hB]
        apply ih (Budget.down h) _ hJ.2
        simpa only [clip_expand])
    have he := inv_map p id I (fun U => inverse p d (fun K => f (U,K)) J / B)
      (fun U => L (A U)) (by
        intro U hU _
        rw [List.map_id]
        unfold L
        congr 1
        apply inverse_congr p hJ.2
        intro K hK
        have ht := congrFun hf (⟨U,hU.trans hJ.1⟩,clip n d K)
        change f (U,expand n d (clip n d K)) = _ at ht
        rw [expand_clip hK] at ht
        exact ht)
    rw [List.map_id,MatrixTrace.inv_div] at he
    have ht := CircularTrace.inverse_bound hs (h.room_many (le_refl n)) le_rfl hJ.1
    rw [← he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB,
      div_le_iff₀ hB] at ht
    rw [inverse,charge,exp_add]
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ hB.le)
    rw [pow_mul,exp_nat_mul]
    exact pow_le_pow_left₀ (by unfold AverageTrace.capacity; positivity) h.rank_budget _

lemma source_bound (h : Plan p n R M S) {f : Axes d → ℂ}
    (hf : (grades n R d).valid (angular S/M) M (fun I => f (expand n d I)))
    {I : Axes d} (hI : short n d I) : ‖f I‖ ≤ exp (charge R S d M) := by
  rw [← inverse_exact p d I f]
  exact cm_bound fun _ hj => joint_bound h hf (masks_short hI hj)

end

end TruthMines.Results.HyperTrace
