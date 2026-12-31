module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.Variations

/-! Local fault mass bounds the optimized rejection cost of the clean trajectory. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {ι : Type} [Fintype ι] {b d c q : ℕ} {R : Run ι b d c q}
  {V : View b c q} {H : Op (Space b d c q)}


private theorem residual (hR : R.valid) (hs : V.supports H)
    {a : Bias c} (ha : ∀ i, a i ≠ 0) (hk : H *ᵥ R.history a = 0) :
    ∃ w : Space b d c q → ℂ, (∀ z, w (0,z) = 0) ∧
      H *ᵥ (R.clean V a + w) = 0 ∧ vectorNormSq w ≤ R.budget V a := by
  let W : Network 1 b d c q := ⟨fun _ => 0, ∅, R.noise, R.coeff, fun _ => R.branch,
    fun _ _ => 0⟩
  have hf : W.faultMass V.groups 0 = R.tail V.groups := by
    simp only [W, Network.faultMass, Run.tail, hR.2.2.2.2.1, mul_one]
  refine ⟨rest W V a 0,?_,conditioned (W := W) hR.2.2.1 hs ha 0 hk,?_⟩
  · intro z
    simp [rest]
  · rw [Run.budget, ← hf]
    exact rest_bound W V a 0

public theorem run_variational (hR : R.valid) (he : effect H) (hs : V.supports H)
    (hc : R.corrects V.qubits) {a : Bias c} (ha : ∀ i, a i ≠ 0)
    (hk : H *ᵥ R.history a = 0) :
    variational (R.mass V a) (R.charge H) (R.budget V a) := by
  obtain ⟨w,hz,hker,hw⟩ := residual hR hs ha hk
  intro g
  have h : H *ᵥ (trial R V a g + (trial R V a (1-g) + w)) = 0 := by
    rw [← add_assoc, trial_clean hR, hker]
  have hb := (kernel_transfer he.1 h).le.trans (he.2 _).2
  rw [trial_energy hs hc, trial_split R V a _ hz, trial_norm hR] at hb
  simp_rw [mul_sub, sum_sub_distrib]
  apply sub_le_iff_le_add'.mpr
  apply hb.trans
  exact add_le_add (le_of_eq (sum_congr rfl fun i _ => by
    rw [Pi.sub_apply, Pi.one_apply, sub_sq_comm])) hw

public theorem run_zero_mass (hR : R.valid) (V : View b c q) (a : Bias c) :
    (min R.noise (1-R.noise))^V.reads.card ≤
      ∑ i ∈ univ.filter (fun i : ι × Data c => ∀ j ∈ V.reads, i.2 j = 0), R.mass V a i := by
  let p := (min R.noise (1-R.noise))^V.reads.card
  have eq : (∑ i, ‖R.amp i‖^2) * p = p := by
    rw [show (∑ i, ‖R.amp i‖^2) = 1 from hR.2.2.2.1, one_mul]
  rw [sum_filter, Fintype.sum_prod_type]
  apply le_trans eq.ge
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  apply le_trans (mul_le_mul_of_nonneg_left (noisy_mass hR i V.reads) (sq_nonneg _))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro y _
  by_cases hy : ∀ j ∈ V.reads, y j = 0
  · have ht : tilt a V.reads y = 1 := by
      apply prod_eq_one
      intro j hj
      rw [ite_eq_left (hy j hj)]
    simp [Run.mass, ht, mul_pow]
  · simp [hy]

omit [Fintype ι] in
public theorem Run.budget_nonneg (R : Run ι b d c q) (V : View b c q) (a : Bias c) :
    0 ≤ R.budget V a := by
  unfold Run.budget Run.tail
  exact mul_nonneg (prod_nonneg fun _ _ => le_trans (sq_nonneg _) (le_max_right _ _))
    (sum_nonneg fun _ _ => by
      split
      · exact sq_nonneg _
      · exact le_rfl)

public theorem odds_verified : Claim.noisy_odds := by
  intro ι inst b d c q R hR V a H he hs hc ha hk
  have var := run_variational hR he hs hc ha hk
  have hm (i) : 0 ≤ R.mass V a i := sq_nonneg _
  have hn (i) : 0 ≤ R.charge H i := (he.2 _).1
  have hb := R.budget_nonneg V a
  have hop := odds_optimal var hm hn hb
  have hne : Nonempty ι := by
    by_contra! hf
    have h := hR.2.2.2.1
    simp [vectorNormSq] at h
  obtain ⟨i⟩ := hne
  let j : ι × Data c := (i,0)
  refine ⟨hop.1, hop.2, R.charge H j, hn j, ?_, embed_energy hs hc j⟩
  exact mass_cap var hm hn hb _ _ _ (pow_pos (lt_min hR.1 (sub_pos.mpr hR.2.1)) _)
    (run_zero_mass hR V a)
    (fun k h => private_diag hs hc k j (mem_filter.mp h).2)

end
end TruthMines.Results.DistributedReadoutBarrier
