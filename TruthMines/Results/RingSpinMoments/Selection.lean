module

public import TruthMines.Results.RingSpinMoments.NullFrame
public import TruthMines.Results.RingSpinMoments.Rotations
public import TruthMines.Results.RingSpinMoments.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Two independent rotations determine the tensor component and the derivative order. -/
@[expose] public noncomputable section
open Matrix Filter
open scoped Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


variable {d : ℕ} {L : Operator d} {u z n m : Vec}

lemma Isotropic.rescale (h : Isotropic L) (hf : NullFrame u z n m)
    (a b : Lifted) {r : ℂ} (hr : r ≠ 0) :
    symbol L n z u z (scaled z m a r) (scaled z m b r) = symbol L n z u z a b := by
  have he := h _ _ hf.second r hr n z u z a b
  rw [turn_fixed hf.nz hf.nm, turn_fixed hf.uz hf.um, hf.second.turn_left] at he
  rw [scaled_eq _ _ _ hr, scaled_eq _ _ _ hr, symbol_smul, ← he]
  simpa only [one_smul, one_pow, one_mul, mul_one] using
    (symbol_scale L n z u z (extendTurn z m r a) (extendTurn z m r b) 1 r 1 r).symm

lemma Isotropic.project (h : Isotropic L) (hf : NullFrame u z n m)
    (a b : Lifted) :
    symbol L n z u z a b = (spatial a ⬝ᵥ z)*(spatial b ⬝ᵥ z) *
      symbol L n z u z (embed m) (embed m) := by
  have hc := symbol_continuous L n z u z (scaled_continuous z m a)
    (scaled_continuous z m b)
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have e : Tendsto (fun r => symbol L n z u z (scaled z m a r) (scaled z m b r))
      (𝓝[≠] 0) (𝓝 (symbol L n z u z a b)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h.rescale hf a b hr).symm
  simpa only [scaled_zero,symbol_smul] using tendsto_nhds_unique e ht

lemma Isotropic.order (h : Isotropic L) (hf : NullFrame u z n m) (hd : d ≠ 1) :
    symbol L n z u z (embed m) (embed m) = 0 := by
  have hzu := dotProduct_comm z u |>.trans hf.uz
  have hzn := dotProduct_comm z n |>.trans hf.nz
  have hmu := dotProduct_comm m u |>.trans hf.um
  have hmn := dotProduct_comm m n |>.trans hf.nm
  have he := h _ _ hf.first (2⁻¹) (by norm_num) n z u z (embed m) (embed m)
  rw [turn_fixed hzu hzn, extend_fixed hmu hmn, hf.first.turn_left, hf.first.turn_right,
    inv_inv] at he
  have hp := symbol_scale L n z u z (embed m) (embed m) 2 1 2⁻¹ 1
  rw [one_smul, he, mul_one, mul_one] at hp
  have hpow : (2 : ℂ)^d ≠ 2 := by
    have hx : (2 : ℕ)^d ≠ 2 := by
      exact fun hh => hd (Nat.pow_right_injective (by decide : 1 < 2) (by simpa using hh))
    exact_mod_cast hx
  apply mul_left_cancel₀ (sub_ne_zero.mpr hpow)
  rw [mul_zero]
  linear_combination -2*hp

lemma Isotropic.selection (h : Isotropic L) (hf : NullFrame u z n m) :
    ∃ c : ℂ, (d ≠ 1 → c = 0) ∧ ∀ p q,
      component L n z u z p q = embed z p * embed z q * c := by
  refine ⟨_, h.order hf, fun p q => ?_⟩
  simpa only [symbol_slot,spatial_slot] using h.project hf (slot p) (slot q)

end Kelvin

end TruthMines.Results.RingSpinMoments
