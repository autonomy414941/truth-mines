module

public import TruthMines.Results.MatrixTrace.Total
public import TruthMines.Results.MatrixTrace.Evaluation
public import TruthMines.Results.MatrixTrace.Seed
public import TruthMines.Results.MatrixTrace.Projection

/-!
# Pairwise separation by a bounded submatrix test

The column mark first separates two different rows. Starting from that
mark we separate the two sequences of rows, preserving the shared-mask
condition. Both inverses then operate on the same observed submatrix.
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

variable {p : Parameter} {n R : ℕ} {S : ℝ} {U V : Grid}

lemma separate (h : Horizon p n R S) (hu : Square n U) (hv : Square n V) (hne : U ≠ V) :
    ∃ F : Probe, Layer (singles n) (angular S/(↑(1:ℕ):ℝ)) (angular S/R) (R*R) R
      (fun U I => F (columns U I.val)) ∧ exp (-(initialLoss R S*S^131)) ≤ ‖F U-F V‖ := by
  obtain ⟨d,hd,hs⟩ := split_exists hu.1 hv.1 hne
  have hp : Pairing U V n d := ⟨hu.1,hv.1,hd,hs⟩
  obtain ⟨x,y,hx,hy,hxy,he⟩ := first_row hp hu hv
  obtain ⟨f,hf,hb,hg⟩ := seed h hx hy hxy
  let _ := gridMarks (singles n) (fun I => pick I.val) R (inner h).aperture
  have ht : ∀ a δ, Live a δ 1 (columnMark n f) := fun _ _ => column_valid hf hb
  have hh := start (outer h) hp (initial_one h) ht (column_diff hb U V) (by rwa [he])
  simp only [Nat.cast_one,one_mul] at hh
  obtain ⟨r,P,z,hr,hP,hz,hgap⟩ := (outer h).amplify le_rfl hp
    (by simpa using initial_one h : (↑(1:ℕ):ℝ) ≤ initialLoss R S) hh
  have hP' : Balanced (singles n) (fun I => pick I.val) R (angular S/R) 0 (angular S/(↑(1:ℕ):ℝ)) r P := hP
  exact ⟨totalMark z P,hP'.total (inner h).aperture (outer h).aperture hz hr,hgap⟩

lemma size_bound (h : Horizon p n R S) :
    (capacity S^1)^R * (capacity S^R)^(R*R) ≤ exp (2*S^266) := by
  have hs := h.pos
  have hR : (R:ℝ) ≤ S^4 := by linarith [h.cost_rank]
  have hu : (R:ℝ)*(R*S^131) ≤ S^266 := by
    refine le_trans ?_ (h.power (show 4+(4+131) ≤ 266 by decide))
    rw [pow_add,pow_add]
    gcongr
  rw [pow_mul _ R R]
  refine (mul_le_mul (outer h).rank_budget
    (pow_le_pow_left₀ (by unfold AverageTrace.capacity; positivity) (inner h).rank_budget R)
    (by unfold AverageTrace.capacity; positivity) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,Nat.cast_one,one_mul,exp_le_exp]
  linarith [h.power (show 131 ≤ 266 by decide)]

lemma loss_bound (h : Horizon p n R S) : initialLoss R S * S^131 ≤ 2*S^266 := by
  have hs := h.pos
  have hR : (R:ℝ) ≤ S^4 := by linarith [h.cost_rank]
  rw [initialLoss,mul_assoc 2,show (266:ℕ) = 4+131+131 from rfl,pow_add,pow_add]
  gcongr

lemma test (h : Horizon p n R S) (hu : Square n U) (hv : Square n V) (hne : U ≠ V) :
    ∃ T : Grid → ℝ, bounded T ∧
      2*exp (-(5*S^266)) ≤ (submatrix p n U).E T - (submatrix p n V).E T := by
  obtain ⟨F,hF,hg⟩ := separate h hu hv hne
  have H := (outer h).room_many (le_refl n)
  rw [Nat.mul_one] at H
  have hb (W : Grid) (hw : Square n W) (V : Grid) (hm : 0 < (submatrix p n W).mass V) :
      ‖recover p F V‖ ≤ exp (2*S^266) :=
    (hF.recover_bound ((inner h).room_many le_rfl) H (dimensions hm hw.1).1
      (dimensions hm hw.1).2).trans (size_bound h)
  obtain ⟨T,ht,he⟩ := project (hb U hu) (hb V hv)
    (by rw [unbiased_grid p F hu,unbiased_grid p F hv]; exact (exp_pos _).trans_le hg)
  refine ⟨T,ht,?_⟩
  rw [he,unbiased_grid p F hu,unbiased_grid p F hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (exp_pos _).le)
  rw [← exp_add]
  exact times_exp (by linarith [loss_bound h,one_le_pow₀ h.one (n := 266)])

end

end TruthMines.Results.MatrixTrace
