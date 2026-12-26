module

public import TruthMines.Results.Composition.Profile

/-!
# A uniform logarithmic upper bound on the prefix cost at s = q
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {q k : ℕ}

theorem profile_ties (hk : k = q/20) :
    ((fiber q (shape q k)).card:ℝ) * exp (2*(lf q - (4*k*log 2 + k*log 6))) ≤
      (ties q q).card := by
  let S := fiber q (shape q k)
  have he : S.image profile ⊆ histograms q q := by
    intro u hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    exact mem_histograms.mpr (profile_sum hk hw)
  rw [collision_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he
    (f := fun u ↦ ((fiber q u).card:ℝ)^2) (fun _ _ _ ↦ sq_nonneg _))
  rw [sum_image (profile_inj q).injOn]
  let d := exp (2*(lf q - (4*k*log 2 + k*log 6)))
  change (S.card:ℝ)*d ≤ _
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro w hw
  have hh := profile_sum hk hw
  have hp : (0:ℝ) < (fiber q (profile w)).card := Nat.cast_pos.mpr (fiber_pos hh)
  apply (le_log_iff_exp_le (by positivity)).mp
  rw [log_pow,fiber_log hh,profile_factorials hw,Nat.cast_ofNat]

theorem head_cost (hq : 10000 ≤ q) : log (inverseChance q q) ≤ 1.272*q := by
  let k := q/20
  have hn := shape_sum (q := q) (k := k) rfl
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hw : (0:ℝ) < (fiber q (shape q k)).card := Nat.cast_pos.mpr (fiber_pos hn)
  have he := log_le_log (by positivity) (profile_ties (k := k) (q := q) rfl)
  rw [log_mul hw.ne' (exp_pos _).ne',log_exp] at he
  rw [inverseChance,log_div (by positivity) (ties_pos (by omega : 2 ≤ q) q).ne',log_pow]
  push_cast
  linarith [(factorial_bounds q (by omega)).1,shape_count hq (k := k) rfl]

end TruthMines.Results.Composition
