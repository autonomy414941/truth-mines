module

public import TruthMines.Results.OddFuglede.Filtered

/-!
# Discarding the primary phase in each finest slice
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

def block (z : K) (N : ℕ) (B : J → ℤ) (x : ZMod N) (d : ℤ) :=
  partSum N B x (fun j => z ^ (d * B j))

lemma block_sum (z : K) (N : ℕ) (B : J → ℤ) (x : ZMod N) (d : ℤ) :
    block z N B x d = ∑ j : Class N B x, z ^ (d * B j.val) :=
  partSum_sub _ _ _ _

lemma twisted (hz : IsPrimitiveRoot z (N*b)) (hn : N*b ≠ 0)
    (x : ZMod N) {d e : ℤ} (he : (b : ℤ) ∣ d - e) :
    block z N B x d = z ^ ((d - e) * (x.cast : ℤ)) * block z N B x e := by
  rw [block_sum, block_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← zpow_add₀ (hz.ne_zero hn)]
  apply phase_eq hz hn
  have hd : (N : ℤ) ∣ B j.val - (x.cast : ℤ) := by
    rw [same_iff, ZMod.intCast_zmod_cast, j.property]
  rw [Nat.cast_mul]
  convert mul_dvd_mul hd he using 1
  ring

lemma strip_eq {c : ℤ} (hd : (b : ℤ) ∣ c - 1) (hz : IsPrimitiveRoot z (N*b))
    (hn : N*b ≠ 0) (x : ZMod N) (d : ℤ) :
    block z N B x d = z ^ ((1-c) * d * (x.cast : ℤ)) * block (z^c) N B x d := by
  have he : (b : ℤ) ∣ d - c*d := by
    convert dvd_mul_of_dvd_right hd (-d) using 1
    ring
  rw [twisted (B := B) hz hn x he, show d - c*d = (1-c)*d by ring]
  simp only [block_sum, mul_assoc, zpow_mul z c]

lemma Pair.cross (h : Pair K (p*m*b) A B) (hp : p.Prime) (hm : m = p^n)
    (hc : p.Coprime b) {c : ℤ} (hs : ((p*m : ℕ) : ℤ) ∣ c) (hd : (b : ℤ) ∣ c - 1)
    (hz : IsPrimitiveRoot z (p*m*b)) {x y : ZMod (p*m)} (e : siblings m x y)
    {i j : I} (hne : ¬ (p : ℤ) ∣ A i - A j) :
    block (z^c) (p*m) B x (A i - A j) = block (z^c) (p*m) B y (A i - A j) := by
  have hi : i ≠ j := by rintro rfl; simp at hne
  have hpm : p*m = p^(n+1) := by rw [hm, pow_succ']
  have hv : IsPrimitiveRoot ((z^b) ^ (A i - A j)) (p*m) := by
    apply root_pow_int (hz.pow h.pos (Nat.mul_comm _ _))
    rw [hpm]
    exact (coprime_int hp hne).pow_right _
  have hn := h.modulus
  rw [Nat.cast_mul] at hn
  refine weighted_equal hv (left_ne_zero_of_mul hn) B (fun t => (z^c) ^ ((A i - A j)*B t)) ?_ e
  intro t ht
  have hu : IsCoprime (c + b*(t : ℤ)) (b : ℤ) := by
    obtain ⟨v, hv⟩ := hd
    exact ⟨1, -v-t, by linear_combination hv⟩
  have he : ¬ (p : ℤ) ∣ c + b*(t : ℤ) := by
    intro he
    have hh := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right p m)) hs
    have hbt := (dvd_add_right hh).mp he
    exact ht (Int.natCast_dvd_natCast.mp ((cop_int hc).dvd_of_dvd_mul_left hbt))
  have hr := coprime_int hp he
  have hz' : IsPrimitiveRoot (z ^ (c + b*(t : ℤ))) (p*m*b) := by
    apply root_pow_int hz
    rw [hpm]
    exact (hr.pow_right _).mul_right (coprime_cast.mp hu)
  rw [← h.rows _ hz' i j hi]
  refine sum_congr rfl fun l _ => ?_
  rw [← zpow_natCast z b, ← zpow_mul, ← zpow_mul, ← zpow_mul z (b : ℤ),
    ← zpow_add₀ (hz.ne_zero h.pos.ne'), ← zpow_mul]
  congr 1
  ring

end TruthMines.Results.OddFuglede
