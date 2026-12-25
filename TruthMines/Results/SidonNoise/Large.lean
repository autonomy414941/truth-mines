module

public import TruthMines.Results.SidonNoise.MediumProfiles

/-!
# All consecutive dilations from width seventeen onwards
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

open Profiles

private theorem broad (k : ℕ) (hk : 17 ≤ k) :
    Fits (65*k) (unit 168216*k) ∧ Fits (65*(k+1)) (unit 168216*k) ∧
    Below (unit 168216*((k:ℝ)+0.5)) (unit 168216*k) (unit 151316*k) ∧
    Below (unit 168216*((k:ℝ)+0.5)) (unit 168216*(k+1:ℕ)) (unit 151316*(k+1:ℕ)) := by
  have hh : (17:ℝ) ≤ k := by exact_mod_cast hk
  have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17) hh 2
  unfold Fits Below unit
  push_cast
  norm_num
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> nlinarith [sq_nonneg ((k:ℝ)-17)]

theorem unbounded_tail : Tail (unit 168216 * 17) := by
  intro q hq ht
  have hd : 0 < unit 168216 := by norm_num [unit]
  let k := ⌊target q / unit 168216⌋₊
  have hk : 17 ≤ k := by
    apply Nat.le_floor
    rw [le_div_iff₀ hd]
    norm_num
    rwa [mul_comm]
  have hk' : 0 < k := by omega
  have h1 : unit 168216*k ≤ target q := by
    rw [mul_comm]
    exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ((by positivity : 0 ≤ unit 168216 * 17).trans ht) hd.le))
  have h2 : target q ≤ unit 168216*(k+1:ℕ) := by
    rw [mul_comm, ← div_le_iff₀ hd, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  obtain ⟨h3,h4,h5,h6⟩ := broad k hk
  exact interpolate hq (f13 q k hk' (h3.lt hq h1))
    (f13 q (k+1) (by omega) (h4.lt hq h1)) h1 h2 h5 h6

end TruthMines.Results.SidonNoise
