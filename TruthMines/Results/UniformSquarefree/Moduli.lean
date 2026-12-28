module

public import TruthMines.Results.UniformSquarefree.Change

/-! # Counting moduli with small residual part -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

lemma moduli_card {s : Finset ℕ} {D : ℕ} {T : ℝ} (hd : 0 < D) (ht : 0 ≤ T)
    (hs : ∀ m ∈ s, 0 < m ∧ (residual m D : ℝ) ≤ T) :
    (#s : ℝ) ≤ #D.divisors * T := by
  let t := D.divisors ×ˢ Icc 1 ⌊T⌋₊
  have hc : #s ≤ #t := by
    refine card_le_card_of_injOn (fun m => (m.gcd D,residual m D)) ?_ ?_
    · intro m hm
      obtain ⟨hp,hr⟩ := hs m hm
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hd.ne'⟩,
        mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left ..))
          (Nat.gcd_pos_of_pos_left _ hp),Nat.le_floor hr⟩⟩
    · intro a _ b _ he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      exact (factor a D).trans ((congrArg₂ Nat.mul h₁ h₂).trans (factor b D).symm)
  simp only [t,card_product,Nat.card_Icc,Nat.add_sub_cancel] at hc
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le ht) (by positivity)

lemma modulus_le {m D : ℕ} {T : ℝ} (hd : 0 < D) (hm : (residual m D : ℝ) ≤ T) :
    (m : ℝ) ≤ (D : ℝ) * T := by
  have he : (m : ℝ) = (m.gcd D : ℝ) * (residual m D : ℝ) := by exact_mod_cast factor m D
  rw [he]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.gcd_dvd_right ..))) hm
    (by positivity) (by positivity)

end UniformSquarefree
