module

public import TruthMines.Results.WilsonSlabOverlap.Relative

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion RealInnerProductSpace

variable {ι : Type} [Fintype ι] {t : ℝ} {X : ι → ℍ}

/-- The dual norm tested on the signal subspace. -/
def Quiet (t r : ℝ) (X : ι → ℍ) (Y : Rows ι) : Prop :=
  ∀ T, |t * ⟪signals X T, Y⟫| ≤ r * ‖signals X T‖

theorem quiet_of_not_loud {K : ℝ} {Y : Rows ι} (h : ¬Loud t K X Y) :
    Quiet t (16*K) X Y := fun T => le_of_not_gt fun hh => h ⟨T,hh⟩

theorem Quiet.add {r s : ℝ} {Y Z : Rows ι} (hy : Quiet t r X Y) (hz : Quiet t s X Z) :
    Quiet t (r+s) X (Y+Z) := by
  intro T
  rw [inner_add_right,mul_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hy T) (hz T))

theorem Quiet.sub {r s : ℝ} {Y Z : Rows ι} (hy : Quiet t r X Y) (hz : Quiet t s X Z) :
    Quiet t (r+s) X (Y-Z) := by
  intro T
  rw [inner_sub_right,mul_sub,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hy T) (hz T))

theorem quiet_small {r : ℝ} {Y : Rows ι} (ht : 0 ≤ t) (h : t * ‖Y‖ ≤ r) :
    Quiet t r X Y := by
  intro T
  rw [abs_mul,abs_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) ht).trans ?_
  rw [mul_comm ‖signals X T‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem Quiet.signal {r : ℝ} (hr : 0 ≤ r) (T : ℍ →ₗ[ℝ] ℍ)
    (h : Quiet t r X (signals X T)) : t * ‖signals X T‖ ≤ r := by
  rcases (norm_nonneg (signals X T)).eq_or_lt with hz|hp
  · rwa [← hz,mul_zero]
  have hT := (le_abs_self _).trans (h T)
  rw [real_inner_self_eq_norm_sq, sq,← mul_assoc] at hT
  exact le_of_mul_le_mul_right hT hp

theorem quiet_error {r : ℝ} {Y : Rows ι} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (h : ∀ i, ‖Y i‖ ≤ r) (hm : t * (Fintype.card ι * r) ≤ 1) : Quiet t 1 X Y := by
  refine quiet_small ht (le_trans (mul_le_mul_of_nonneg_left ?_ ht) hm)
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow]
  calc
    _ ≤ ∑ _i : ι, r ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_self_pow (by decide) _) (sq_nonneg _)

theorem signal_bound {r K : ℝ} {Y Z : Rows ι} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (T : ℍ →ₗ[ℝ] ℍ) (hy : Quiet t (64*K) X Y) (hz : Quiet t (64*K) X Z)
    (hr : 0 ≤ r) (h : ∀ i, ‖((Y-Z) - signals X T) i‖ ≤ r)
    (hm : t * (Fintype.card ι * r) ≤ 1) :
    t^2 * ‖signals X T‖^2 ≤ (128*K + 1)^2 := by
  have he : Quiet t 1 X ((Y-Z) - signals X T) := quiet_error ht hr h hm
  have hf := (hy.sub hz).sub he
  rw [sub_sub_cancel,show 64*K + 64*K = 128*K by ring] at hf
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (Quiet.signal (by positivity) _ hf) _

end TruthMines.Results.WilsonSlabOverlap
