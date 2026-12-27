module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ThermalLagPack
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Connected

/-!
# Detecting absence of a vacuum matrix element by one-point functions

It suffices to know the one-point function vanishes on every positive
multiple of the tested period, as for odd winding sectors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H) {p n i j t d : ℕ}

variable {o : T.Index} {A : H →L[ℂ] H}

theorem leg_diag_le (ho : 0 < T.value o) (hp : 0 < p) (hm : T.mean p 0 A = 0) :
    ‖⟪T.basis o,A (T.basis o)⟫_ℂ‖ ≤ T.excitation o p * ‖A‖ := by
  classical
  have hs : HasSum (fun k => (T.mass p k : ℂ) * ⟪T.basis k,A (T.basis k)⟫_ℂ) 0 := by
    simpa only [mass,Nat.sub_zero,hm] using T.hasSum_mean hp A
  have hx : T.mass p o * T.excitation o p = 1 - T.mass p o := by
    unfold mass excitation
    have hz := T.pos p hp
    have hv := pow_pos ho p
    field_simp
  have h := (hasSum_ite_sub_hasSum hs o).norm_le_of_bounded
    ((hasSum_ite_sub_hasSum (T.hasSum_mass hp) o).mul_right ‖A‖) (fun k => by
      by_cases hk : k = o
      · simp [hk]
      simp only [ite_eq_right hk,norm_mul,Complex.norm_real,Real.norm_of_nonneg (T.mass_nonneg hp k)]
      apply mul_le_mul_of_nonneg_left _ (T.mass_nonneg hp k)
      refine (norm_inner_le_norm _ _).trans ?_
      simpa only [T.basis.orthonormal.1,one_mul,mul_one] using A.le_opNorm (T.basis k))
  have hmo : 0 < T.mass p o := div_pos (pow_pos ho _) (T.pos p hp)
  rw [zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg hmo.le,
    ← hx,mul_assoc] at h
  exact le_of_mul_le_mul_left h hmo

theorem leg_diag_zero (ho : 0 < T.value o) (ht : 0 < t) (he : T.excitation o t < 1)
    (hm : ∀ m, 0 < m → T.mean (t*m) 0 A = 0) :
    ⟪T.basis o,A (T.basis o)⟫_ℂ = 0 := by
  have hq := T.excitation_nonneg ho ht
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one hq he).mul_const ‖A‖
  rw [zero_mul] at hh
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hh
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with m hm'
  have hp := Nat.mul_pos ht hm'
  have h : T.excitation o (t*m) ≤ T.excitation o t ^ m := by
    have h' := T.moment_excitation ho ht hp (by decide : 0 < 1) hm' (Nat.mul_one _)
    rwa [pow_one] at h'
  exact (T.leg_diag_le ho hp (hm m hm')).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
