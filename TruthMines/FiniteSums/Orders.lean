module

public import TruthMines.FiniteSums.Power

/-!
# From power sums to all finite positive Rényi orders
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

theorem lower_order (p : Law A) {a b : ℝ} (hb : b < 1) (hba : b ≤ a) :
    p.R a ≤ log (p.M b) / (1-b) := by
  have ht := sub_pos.mpr hb
  have h₀ : p.H ≤ log (p.M b) / (1-b) :=
    (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact p.H_le b)
  rw [R]
  rcases lt_trichotomy a 1 with ha | rfl | ha
  · rw [ite_eq_right ha.ne]
    let c := (1-a)/(1-b)
    have hc : 0 < c := div_pos (sub_pos.mpr ha) ht
    have hu : c ≤ 1 := (div_le_one ht).mpr (by linarith)
    have h := p.power_mean hc hu (fun x ↦ p.p x ^ (b-1)) (fun _ ↦ rpow_nonneg (p.nn _) _)
    have he : (b-1)*c = a-1 := by
      unfold c
      field_simp
      ring
    have hm : p.M a ≤ (p.M b)^c := by
      rw [M_eq,M_eq]
      simpa only [← rpow_mul (p.nn _),he] using h
    have hh := log_le_log (p.M_pos a) hm
    rw [log_rpow (p.M_pos _)] at hh
    rw [div_le_iff₀ (sub_pos.mpr ha)]
    exact hh.trans_eq (by unfold c; ring)
  · simpa using h₀
  · rw [ite_eq_right ha.ne']
    refine le_trans ?_ h₀
    rw [div_le_iff_of_neg (sub_neg.mpr ha),mul_comm]
    exact p.H_le a

/-- Min-entropy, using a maximizer of the mass on its support. -/
def Hinf (p : Law A) := -log (p.p p.maximum.choose)

theorem Hinf_nn (p : Law A) : 0 ≤ p.Hinf := p.p_log _

end Law

end TruthMines.FiniteSums
