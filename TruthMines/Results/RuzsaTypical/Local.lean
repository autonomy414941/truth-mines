module

public import TruthMines.Results.RuzsaTypical.Convex
public import TruthMines.Results.RuzsaTypical.Primitive
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local classes of coefficients

A short direction `(u,v,t)` determines a pair of residues by normalizing the
first two coefficients to sum to `s`. Its third coefficient changes sign in
the original equation. There are order `p` such pairs, and they turn the
equation into a convex average on more than `p^(2/3)` digits.
-/

open Finset

@[expose] public section

namespace TruthMines.Results.RuzsaTypical

variable {p s T u v t : ℕ}

private theorem parameters (hp : 32768 ≤ p) :
    ∃ T : ℕ, 2 ≤ T ∧ 4096 * T ^ 3 ≤ p ∧ p < 32768 * T ^ 3 := by
  let k := Nat.log 8 p - 4
  have hk : 5 ≤ Nat.log 8 p := Nat.le_log_of_pow_le (by decide)
    (show 8 ^ 5 ≤ p from hp)
  have he : Nat.log 8 p = k + 4 := by dsimp [k]; omega
  have hr : 8 ^ k = (2 ^ k) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  have hlo := Nat.pow_log_le_self 8 (show p ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 8) p
  rw [he, pow_add, hr, mul_comm] at hlo
  rw [he, show (k + 4).succ = k + 5 from rfl, pow_add, hr, mul_comm] at hhi
  exact ⟨2 ^ k, one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (show k ≠ 0 by omega), hlo, hhi⟩

private theorem eq_of_cast {x y : ℕ} (hx : x < p) (hy : y < p)
    (he : (x : ZMod p) = (y : ZMod p)) : x = y := by
  simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using congrArg ZMod.val he

private theorem pos_cast {x : ℕ} (hx : 0 < x) (hxp : x < p) : (x : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ hxp.not_ge (Nat.le_of_dvd hx h)

private theorem small_sum (h : 2 * T ^ 2 < p)
    (hu : 1 ≤ u ∧ u ≤ T) (hv : 1 ≤ v ∧ v ≤ T) :
    (u : ZMod p) + v ≠ 0 := by
  rw [← Nat.cast_add]
  exact pos_cast (by omega) (by nlinarith [hu.1, hu.2, hv.2])

section Field

variable [Fact p.Prime]

private def residue (s p : ℕ) [Fact p.Prime] (f : (ℕ × ℕ) × ℕ) : ℕ × ℕ :=
  (((s : ZMod p) * f.1.1 / (f.1.1 + (f.1.2 : ZMod p))).val,
    (-(s : ZMod p) * f.2 / (f.1.1 + (f.1.2 : ZMod p))).val)

private theorem residue_inj (hs : ¬p ∣ s) (h : 2 * T ^ 2 < p) :
    Set.InjOn (residue s p) (directions T : Set ((ℕ × ℕ) × ℕ)) := by
  rintro ⟨⟨u, v⟩, t⟩ hf ⟨⟨u', v'⟩, t'⟩ hg he
  obtain ⟨⟨hu, hv⟩, huv, ht⟩ := mem_directions.mp hf
  obtain ⟨⟨hu', hv'⟩, huv', ht'⟩ := mem_directions.mp hg
  have hs' : (s : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff s p).not.mpr hs
  have hd := small_sum h hu hv
  have hd' := small_sum h hu' hv'
  have hu₁ := congrArg (fun q : ℕ × ℕ ↦ (q.1 : ZMod p)) he
  have ht₁ := congrArg (fun q : ℕ × ℕ ↦ (q.2 : ZMod p)) he
  simp only [residue, ZMod.natCast_zmod_val, div_eq_div_iff hd hd', mul_assoc,
    mul_right_inj' hs', mul_right_inj' (neg_ne_zero.mpr hs')] at hu₁ ht₁
  have hcross : u * v' = u' * v := by
    refine eq_of_cast (p := p) ?_ ?_ ?_
    · exact lt_of_le_of_lt (Nat.mul_le_mul hu.2 hv'.2) (by nlinarith)
    · exact lt_of_le_of_lt (Nat.mul_le_mul hu'.2 hv.2) (by nlinarith)
    · push_cast
      linear_combination hu₁
  have eu : u = u' := Nat.dvd_antisymm
    (huv.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_right u v' : u ∣ u' * v))
    (huv'.dvd_of_dvd_mul_right (hcross.symm ▸ dvd_mul_right u' v : u' ∣ u * v'))
  subst u'
  have ev := Nat.eq_of_mul_eq_mul_left hu.1 hcross
  subst v'
  have et : t = t' := eq_of_cast (p := p) (by nlinarith [ht.2, hu.1, hu.2])
    (by nlinarith [ht'.2, hu.1, hu.2]) (mul_right_cancel₀ hd ht₁)
  rw [et]

private theorem convex_eq (hs : ¬p ∣ s) (hd : (u : ZMod p) + v ≠ 0)
    {a c x y z w : ℕ} (ha : a ≤ s) (hc : c ≤ s)
    (hr : (a % p, c % p) = residue s p ((u, v), t))
    (he : (a : ZMod p) * x + ((s - a : ℕ) : ZMod p) * y =
      (c : ZMod p) * z + ((s - c : ℕ) : ZMod p) * w) :
    ((u * x + v * y + t * z : ℕ) : ZMod p) = (((u + v + t) * w : ℕ) : ZMod p) := by
  have ha' := congrArg (fun q : ℕ × ℕ ↦ (q.1 : ZMod p)) hr
  have hc' := congrArg (fun q : ℕ × ℕ ↦ (q.2 : ZMod p)) hr
  simp only [residue, ZMod.natCast_zmod_val, ZMod.natCast_mod, eq_div_iff hd] at ha' hc'
  rw [Nat.cast_sub ha, Nat.cast_sub hc] at he
  have hs' : (s : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff s p).not.mpr hs
  apply mul_left_cancel₀ hs'
  push_cast
  linear_combination ((u : ZMod p) + v) * he + ((y : ZMod p) - x) * ha' +
    ((z : ZMod p) - w) * hc'

end Field

/-- For each sufficiently large prime away from `s`, between `p/131072`
and `p` residue pairs guarantee the desired exponent. -/
theorem local_classes (hp : p.Prime) (hlarge : 32768 ≤ p) (hs : ¬p ∣ s) :
    ∃ G : Finset (ℕ × ℕ), G ⊆ range p ×ˢ range p ∧
      p ≤ 131072 * G.card ∧ G.card ≤ p ∧
      ∀ a c : ℕ, a ≤ s → c ≤ s → (a % p, c % p) ∈ G → BeatsTwoThirds s a c := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, hT, hlo, hhi⟩ := parameters hlarge
  have hsq : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hc : 2 * T ^ 2 < p := by omega
  have hcard : ((directions T).image (residue s p)).card = (directions T).card :=
    card_image_of_injOn (residue_inj hs hc)
  refine ⟨(directions T).image (residue s p), ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨f, _, rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨mem_range.mpr (ZMod.val_lt _), mem_range.mpr (ZMod.val_lt _)⟩
  · rw [hcard]
    have := directions_lower hT
    omega
  · rw [hcard]
    have := directions_upper T
    omega
  intro a c ha hc' h
  obtain ⟨⟨⟨u, v⟩, t⟩, hf, he⟩ := mem_image.mp h
  obtain ⟨⟨hu, hv⟩, _, ht⟩ := mem_directions.mp hf
  let D := 1280 * T ^ 2
  have hsize : p ^ 2 < D ^ 3 := by
    calc
      _ < (32768 * T ^ 3) ^ 2 := Nat.pow_lt_pow_left hhi (by decide)
      _ < D ^ 3 := by
        dsimp only [D]
        ring_nf
        gcongr
        norm_num
  have hcap : (u + v + t) * D < p := by
    calc
      _ ≤ 3 * T * D := Nat.mul_le_mul_right _ (by omega)
      _ = 3840 * T ^ 3 := by dsimp only [D]; ring
      _ < _ := by omega
  have hspos : 0 < s := Nat.pos_of_ne_zero (fun e ↦ hs (e ▸ dvd_zero p))
  refine beats_of_convex hspos ha hc' hp.one_lt (D := D) (by dsimp only [D]; omega)
    hsize hu.1 hv.1 ht.1 ?_
  intro x y z w hx hy hz hw hxy
  refine eq_of_cast (p := p) (lt_of_le_of_lt ?_ hcap)
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ hw.le) hcap)
    (convex_eq hs (small_sum hc hu hv) ha hc' he.symm hxy)
  rw [add_mul, add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hx.le)
    (Nat.mul_le_mul_left _ hy.le)) (Nat.mul_le_mul_left _ hz.le)

end TruthMines.Results.RuzsaTypical
