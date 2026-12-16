import TruthMines.PrimeRank.Powers
import TruthMines.PrimeRank.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Reduction of a fixed integer tensor modulo a varying prime. -/

namespace TruthMines.PrimeRank
open SharpBias Filter
open scoped Topology
noncomputable section

abbrev Prime := {p : ℕ // p.Prime}

local instance : Nonempty Prime := ⟨⟨2,Nat.prime_two⟩⟩

def modRank {I : Type} [Fintype I] (T : I → I → I → ℤ) (p : Prime) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  analyticRank (reduce (ZMod p.val) T)

theorem large_prime {a : ℕ} (h : a.Coprime 4) (n : ℕ) :
    ∃ p : Prime, n < p.val ∧ p.val % 4 = a % 4 := by
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.forall_exists_prime_gt_and_modEq n (by decide : 4 ≠ 0) h
  exact ⟨⟨p,h₁⟩,hp,h₂⟩

theorem primes_tend : Tendsto (fun p : Prime => p.val) atTop atTop := by
  refine tendsto_atTop.2 fun n => eventually_atTop.2 ?_
  obtain ⟨p,hp,_⟩ := large_prime (by decide : Nat.Coprime 1 4) n
  exact ⟨p,fun _ h => hp.le.trans h⟩

theorem approx (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Prime in atTop,
      r * target p.val - ε < modRank (blocks r) p ∧ modRank (blocks r) p ≤ r * target p.val := by
  have ht : Tendsto (fun p : Prime => Real.log (p.val : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp primes_tend)
  have he := (ht.const_div_atTop (r * Real.log 4)).eventually (gt_mem_nhds hε)
  filter_upwards [he,primes_tend.eventually (eventually_gt_atTop 2)] with p hp h₂
  let : Fact p.val.Prime := ⟨p.property⟩
  have hh := bounds (ZMod p.val) (by rw [ZMod.ringChar_zmod_n]; exact ne_of_gt h₂)
  rw [ZMod.card] at hh
  have hx : modRank (blocks r) p = r * analyticRank (tensor (ZMod p.val)) :=
    block_rank (ZMod p.val) r
  change r * Real.log 4 / Real.log (p.val : ℝ) < ε at hp
  rw [hx]
  refine ⟨?_,mul_le_mul_of_nonneg_left hh.2 (by positivity)⟩
  have hw := mul_le_mul_of_nonneg_left hh.1 (Nat.cast_nonneg (α := ℝ) r)
  rw [mul_sub,← mul_div_assoc] at hw
  linarith only [hp,hw]

end
end TruthMines.PrimeRank
