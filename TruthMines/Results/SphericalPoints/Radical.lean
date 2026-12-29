module

public import TruthMines.Results.SphericalPoints.Strata
public import TruthMines.Core.NumberTheory.AbcCounting.Triples

/-!
# Radical saving at the largest of the three exponents

If a residual label has product W, the ratio of radical to height
is at most X² / W^(1/(k(k+1))), for height at most X^m and all
exponents at most k.
-/

@[expose] public section

open TruthMines.Core.NumberTheory ABC.Effective TruthMines.Core.NumberTheory.AbcCounting
open TruthMines.Core.NumberTheory.Campana
  (Form Full coeff index index_pos pad radical_triple_le)

namespace SphericalPoints

variable {s : Signature} {n k I : ℕ} {t : RawTriple}

def maxExp (s : Signature) := max (max (s.p .a) (s.p .b)) (s.p .c)

lemma le_maxExp (s : Signature) (i : Slot) : s.p i ≤ maxExp s := by
  cases i <;> unfold maxExp <;> omega

def power (s : Signature) := index (maxExp s)

lemma power_pos (s : Signature) : 0 < power s :=
  index_pos ((s.ppos .a).trans_le (le_maxExp s .a))

lemma le_power (s : Signature) (i : Slot) : index (s.p i) ≤ power s :=
  Nat.mul_le_mul (le_maxExp _ _) (Nat.add_le_add_right (le_maxExp _ _) 1)

lemma entry (i : Slot) (hn : 0 < n) (h : Full (s.p i) n) :
    (coeff (s.p i) n * ABC.radical n ^ power s)^s.m ≤ (n ^ s.n i)^power s := by
  have he := Nat.pow_le_pow_left (pad (s.ppos i) hn h (le_power s i)) (s.n i)
  rwa [← pow_mul,mul_comm (s.p i),s.product,← pow_mul n,mul_comm (power s),pow_mul n] at he

theorem radical_weight (ht : Good (s.p .a) (s.p .b) (s.p .c) t) :
    ((label s t).weight * (rad t)^power s)^s.m ≤
      (t.2.2 ^ (s.m+2))^power s := by
  obtain ⟨ha,hx,hy,hz⟩ := ht
  have hx' := entry .a ha.1 hx
  have hy' := entry .b ha.2.1 hy
  have hz' := entry .c (sum_pos ha) hz
  have hc : t.1 ^ s.n .a * t.2.1 ^ s.n .b * t.2.2 ^ s.n .c ≤ t.2.2 ^ (s.m+2) := by
    rw [← s.sum,pow_add,pow_add]
    have := ha.2.2.1
    gcongr <;> omega
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (radical_triple_le t.1 t.2.1 t.2.2) _)) _).trans
  refine le_trans ?_ (Nat.pow_le_pow_left hc _)
  rw [mul_pow,mul_pow,mul_pow,mul_pow]
  unfold Form.weight label
  dsimp only
  simp only [mul_pow] at hx' hy' hz' ⊢
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul (Nat.mul_le_mul hx' hy') hz')

end SphericalPoints
