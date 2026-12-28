module

public import TruthMines.Results.PowerMoment.Packet

/-! # Primitive integral representatives for a rational tangent direction -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace PowerMoment

private lemma common (w : J → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : Dirs, ∀ k, (N:ℚ)*w k = z k := by
  let N := ∏ k, (w k).den
  have hn : 0 < N := prod_pos fun i _ => (w i).den_pos
  have hd (k) : (w k).den ∣ N := dvd_prod_of_mem _ (mem_univ k)
  choose q hq using hd
  refine ⟨N,hn,fun k => (q k:ℤ)*(w k).num,fun k => ?_⟩
  rw [hq,Nat.cast_mul,mul_comm (↑(w k).den : ℚ),mul_assoc,Rat.den_mul_eq_num]
  simp

lemma primitive_direction (w : J → ℚ) (hw : w 0 = 1) :
    ∃ (N : ℕ) (z : Dirs), 0 < N ∧ (∀ k, (N:ℚ)*w k = z k) ∧
      Primitive (fun k => (z k).natAbs) := by
  let N := Nat.find (common w)
  obtain ⟨hn,z,hz⟩ := Nat.find_spec (common w)
  change 0 < N at hn
  change ∀ k, (N:ℚ)*w k = z k at hz
  have h0 := hz 0
  rw [hw,mul_one] at h0
  have ht : z 0 = (N : ℤ) := by exact_mod_cast h0.symm
  refine ⟨N,z,hn,hz,fun t h => ?_⟩
  have hd : t ∣ N := by simpa [ht] using h 0
  have hp := Nat.pos_of_dvd_of_pos hd hn
  by_contra he
  have hl : 1 < t := by omega
  choose v hv using fun k => Int.natCast_dvd.mpr (h k)
  refine Nat.find_min (common w) (Nat.div_lt_self hn hl)
    ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hp,v,fun k => ?_⟩
  apply mul_left_cancel₀ (show (t:ℚ) ≠ 0 by positivity)
  rw [← mul_assoc,← Nat.cast_mul,Nat.mul_div_cancel' hd,hz,hv,Int.cast_mul,Int.cast_natCast]

lemma integral_relation (ℓ : ℕ) (w : J → ℚ) (x : Triple) (hw : ∀ k, w k ≠ 0) (hn : w 0 = 1)
    (h : ∑ k, w k * (x k:ℚ)^(ℓ - 1) = 0) :
    ∃ (N : ℕ) (z : Dirs), 0 < N ∧ (∀ k, w k = (z k:ℚ) / N) ∧
      Primitive (fun k => (z k).natAbs) ∧ Relation ℓ x z := by
  obtain ⟨N,z,hN,hz,hp⟩ := primitive_direction w hn
  refine ⟨N,z,hN,fun k => (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (hz k)),hp,
    fun k e => mul_ne_zero (show (N:ℚ) ≠ 0 by positivity) (hw k)
      ((hz k).trans (by rw [e,Int.cast_zero])),?_⟩
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_zero,← hz,
    mul_assoc,← mul_sum,h,mul_zero]

end PowerMoment
