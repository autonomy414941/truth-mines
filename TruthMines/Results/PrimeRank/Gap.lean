module

public import TruthMines.Results.PrimeRank.Primes

/-! Exact lower and upper limits for the integer tensors, answering
the prime-reduction gap question of Kopparty, Moshkovitz and Zuiddam. -/

@[expose] public section

namespace TruthMines.Results.PrimeRank
open Filter
open scoped Topology
noncomputable section

local instance : Nonempty Prime := ⟨⟨2,Nat.prime_two⟩⟩

private theorem coarse (r : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (modRank (blocks r)) ∧
    IsBoundedUnder (· ≥ ·) atTop (modRank (blocks r)) := by
  have he : ∀ᶠ p : Prime in atTop, 3*(r:ℝ)-1 ≤ modRank (blocks r) p ∧
      modRank (blocks r) p ≤ 4*r := by
    filter_upwards [approx r (by norm_num : (0:ℝ) < 1)] with p hp
    unfold target at hp
    split at hp <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r]
  exact ⟨⟨4*r,he.mono fun _ h => h.2⟩,⟨3*r-1,he.mono fun _ h => h.1⟩⟩

theorem lower_limit_proof (r : ℕ) :
    liminf (modRank (blocks r)) atTop = 3*r := by
  obtain ⟨hu,hl⟩ := coarse r
  apply le_antisymm
  · apply liminf_le_of_le hl
    intro b hb
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and (approx r (by norm_num : (0:ℝ) < 1)))
    obtain ⟨p,hp,h⟩ := large_prime (by decide : Nat.Coprime 1 4) N.val
    have hh := hN p hp.le
    have ht : target p.val = 3 := by norm_num [target,h]
    rw [ht] at hh
    linarith
  · apply le_of_forall_lt_imp_le_of_dense
    intro b hb
    apply le_liminf_of_le hu.isCoboundedUnder_ge
    filter_upwards [approx r (sub_pos.mpr hb)] with p hp
    unfold target at hp
    split at hp <;> linarith [Nat.cast_nonneg (α := ℝ) r]

theorem upper_limit_proof (r : ℕ) :
    limsup (modRank (blocks r)) atTop = 4*r := by
  obtain ⟨hu,hl⟩ := coarse r
  apply le_antisymm
  · apply limsup_le_of_le hl.isCoboundedUnder_le
    filter_upwards [approx r (by norm_num : (0:ℝ) < 1)] with p hp
    unfold target at hp
    split at hp <;> linarith [Nat.cast_nonneg (α := ℝ) r]
  · apply le_limsup_of_le hu
    intro b hb
    by_contra! h
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and (approx r (sub_pos.mpr h)))
    obtain ⟨p,hp,h'⟩ := large_prime (by decide : Nat.Coprime 3 4) N.val
    have hh := hN p hp.le
    have ht : target p.val = 4 := by norm_num [target,h']
    rw [ht] at hh
    linarith

/-- An additive gap of r for the r-fold block diagonal tensor. -/
theorem gap_proof (r : ℕ) :
    limsup (modRank (blocks r)) atTop - liminf (modRank (blocks r)) atTop = r := by
  rw [lower_limit_proof,upper_limit_proof]
  ring

/-- Already the 4 by 4 by 4 integer array fails to have a limit. -/
theorem no_limit_proof (a : ℝ) : ¬ Tendsto (modRank coeff) atTop (𝓝 a) := by
  have he : modRank (blocks 1) = modRank coeff := by
    funext p
    let : Fact p.val.Prime := ⟨p.property⟩
    change SharpBias.analyticRank (reduce (ZMod p.val) (blocks 1)) =
      SharpBias.analyticRank (tensor (ZMod p.val))
    rw [block_rank,Nat.cast_one,one_mul]
  intro h
  have hh := gap_proof 1
  rw [he,h.limsup_eq,h.liminf_eq] at hh
  norm_num at hh

end
end TruthMines.Results.PrimeRank
