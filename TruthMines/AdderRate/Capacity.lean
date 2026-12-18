module

public import TruthMines.AdderRate.Reflection
public import TruthMines.IntegerAdder.Capacity

/-!
# A sum-rate converse for the zero-error binary adder
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRate

open Finset Function Real
open scoped Classical

open IntegerAdder Data Poly

private theorem reflected_end :
    reflected.t 1 = initialT ∧ initialV ≤ reflected.V.val 1 := by
  constructor
  · norm_num [initialT, Path.t, Path.p, reflected, val_add, val_mul, val_nat, val_frac, val_X]
  · norm_num [initialV, reflected, Poly.val, Coeff.value]

private theorem reflected_start :
    reflected.t 0 = 0 ∧ reflected.V.val 0 = 1.025793168 := by
  constructor
  · norm_num [Path.t, Path.p, reflected, val_add, val_mul, val_nat, val_frac, val_X]
  · norm_num [reflected, Poly.val, Coeff.value]

section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  {X : A → I → Letter 0} {Y : B → I → Letter 0}

private theorem terminal (hd : Decodes X Y) :
    log (partitionSum X Y (fun _ ↦ 0) (reflected.t 1) (reflected.w.val 1)) ≤
      Fintype.card I * reflected.rate 1 := by
  have he := first_estimate hd (fun _ ↦ 0)
  rw [partition_zero] at he
  rw [partition_zero, Path.rate, reflected_end.1]
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add_left reflected_end.2 _) (by positivity))

/-- Finite-length bound in nats. The two inputs can have different sizes
and arbitrary dependencies between coordinates within each word. -/
theorem binary_adder_log (hd : Decodes X Y) :
    log (Fintype.card (A × B)) ≤ Fintype.card I * (1.025793168:ℝ) := by
  have h := propagate X Y (fun _ ↦ 0) hd reflected_regular
    (fun x _ ↦ reflected_line x) (terminal hd)
  rw [partition_zero, Path.rate, reflected_start.1, reflected_start.2] at h
  simpa using h

end

/-- Zero-error sum capacity in bits per channel use, with both encoders
using the binary alphabet and the receiver observing integer sums. -/
theorem binary_adder_capacity : capacity 0 ≤ 1.479906718 := by
  have hn : (rates 0).Nonempty :=
    ⟨0,1,1,1,by decide,by decide,by decide,fun _ _ ↦ 0,fun _ _ ↦ 0,
      fun _ _ _ _ _ ↦ ⟨Subsingleton.elim .., Subsingleton.elim ..⟩,by simp⟩
  apply csSup_le hn
  rintro _ ⟨n,a,b,hn',ha,hb,X,Y,hd,rfl⟩
  let : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have h := binary_adder_log hd
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)), div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)),
    mul_comm (1.479906718:ℝ), mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity))

end TruthMines.AdderRate
