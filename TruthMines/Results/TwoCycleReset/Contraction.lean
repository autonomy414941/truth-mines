module

public import TruthMines.Results.TwoCycleReset.Profile
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Large ratios of flow between the cycles

Suppose no lexicographic improvement of $(s,l)$ is possible for $h$
steps. A profile $(i,j)$ with higher score must have $i<s$. Its mean
gain in the first coordinate covers at least a $1/E$ fraction of
$s-i$. Averaging a linear bound on the score excess and iterating
therefore gives an exponential discount. Integrality rules out even
one point of excess after a logarithmic number of blocks.
-/

@[expose] public section

namespace TruthMines.Results.TwoCycleReset

/-- All profiles through t are lexicographically at most (s,l). -/
def Ceiling (hit : ℕ → ℕ → ℕ → Prop) (t s l : ℕ) :=
  ∀ x y, hit t x y → x ≤ s ∧ (x = s → y ≤ l)

namespace Profiles

variable {n a b N M t i j s l K E D L : ℕ} {hit : ℕ → ℕ → ℕ → Prop}
    (P : Profiles n a b N M hit)

private lemma deficit (ha : 0 < a) (hb : 0 < b) (hi : i < s)
    (hK : s*b ≤ K*a) (hm : 2*K*M ≤ N) (hg : score N M s l < score N M i j)
    (hE : 4*b ≤ E*N) :
    (s : ℚ)-i ≤ E * shift a b M i j := by
  have hh := shift_lower (M := M) (j := j) ha hb hi.le hK
  have hn : (N : ℚ)*(s-i) ≤ M*j := by
    have := show N*s + M*l < N*i + M*j from hg
    have h : (N : ℚ)*s + M*l < N*i + M*j := by exact_mod_cast this
    linarith only [h, show (0:ℚ) ≤ M*l by positivity]
  have hi' : (i : ℚ)+1 ≤ s := by exact_mod_cast hi
  have hm' : 2*(K:ℚ)*M ≤ N := by exact_mod_cast hm
  have h₁ : (N : ℚ)*(s-i) ≤ 4*b*shift a b M i j := by
    linarith only [hh,hn,hm',mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg (α := ℚ) N)]
  have he : 4*(b : ℚ) ≤ E*N := by exact_mod_cast hE
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 4*b by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℚ) E),
    mul_le_mul_of_nonneg_right he (by linarith only [hi'] : (0:ℚ) ≤ s-i)]

include P

private lemma excess (hK : s*b ≤ K*a) (hm : 2*K*M ≤ N)
    (he : 0 < E) (hE : 4*b ≤ E*N) (h : ℕ) (ht : hit t i j)
    (hc : Ceiling hit (t+h) s l) :
    (1+1/(E : ℚ))^h * (score N M i j - (score N M s l : ℚ)) ≤
      2*(n : ℚ)^2*(s-i) := by
  induction h generalizing t i j with
  | zero =>
    obtain ⟨hi,hj⟩ := hc i j (by simpa using ht)
    have hu : score N M i j ≤ score N M s l + 2*n^2*(s-i) := by
      rcases hi.eq_or_lt with rfl | hi
      · simp [score, Nat.mul_le_mul_left M (hj rfl)]
      have hmj : M*j ≤ 2*n^2 := by
        rw [sq, ← mul_assoc]
        exact Nat.mul_le_mul P.bound ((P.size ht).trans P.le')
      have hh := Nat.le_mul_of_pos_right (2*n^2) (by omega : 0 < s-i)
      unfold score
      exact Nat.add_le_add ((Nat.mul_le_mul_left N hi.le).trans (Nat.le_add_right _ _))
        (hmj.trans hh)
    have hu' : (score N M i j : ℚ) ≤ score N M s l + 2*(n:ℚ)^2*((s-i:ℕ) : ℚ) := by
      exact_mod_cast hu
    rw [Nat.cast_sub hi] at hu'
    simpa [sub_le_iff_le_add,add_comm] using hu'
  | succ h ih =>
    let B := 2*(n : ℚ)^2
    let V := (1+1/(E : ℚ))^h
    have ht' := P.mono (Nat.le_add_right t (h+1)) ht
    obtain ⟨hi,hj⟩ := hc i j ht'
    by_cases hg : score N M i j ≤ score N M s l
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (by exact_mod_cast hg)))
        (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hi)))
    have his : i < s := by
      refine lt_of_le_of_ne hi (fun e => hg ?_)
      exact (show N*i+M*j ≤ N*s+M*l from
        Nat.add_le_add (by rw [e]) (Nat.mul_le_mul_left _ (hj e)))
    have hd := deficit P.left P.right his hK hm (lt_of_not_ge hg) hE
    have hv := P.mean ht B V (B*s + V * score N M s l) (by
      intro x y he'
      have hxy := ih he' (by simpa only [Nat.succ_eq_add_one,add_assoc,add_comm 1] using hc)
      change V * _ ≤ B * _ at hxy
      linarith only [hxy])
    let z := V * (score N M i j - (score N M s l : ℚ))
    have hz : z ≤ B*((s:ℚ)-i) - B*shift a b M i j := by
      unfold z
      linarith only [hv]
    have h₀ : 0 ≤ B := by unfold B; positivity
    have h₁ : 0 ≤ B*shift a b M i j := by
      apply mul_nonneg h₀
      exact nonneg_of_mul_nonneg_right
        ((sub_nonneg.mpr (by exact_mod_cast hi : (i:ℚ) ≤ s)).trans hd)
        (by positivity : (0:ℚ) < E)
    have h₂ : z / E ≤ B*shift a b M i j := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hz,h₁,mul_le_mul_of_nonneg_left hd h₀]
    rw [pow_succ', mul_assoc]
    change (1+1/(E:ℚ))*z ≤ B*_
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [hz,h₂]

omit P in
private lemma discount (hE : 0 < E) (hL : n ≤ 2^L) :
    2*(n:ℚ)^2*n < (1+1/(E:ℚ))^(E*(3*L+2)) := by
  have h : (2:ℚ) ≤ (1+1/(E:ℚ))^E := by
    refine le_trans ?_ (one_add_mul_le_pow (a := 1/(E:ℚ)) (by
      have : (0:ℚ) < 1/E := by positivity
      linarith) E)
    rw [mul_one_div, div_self (by positivity)]
    norm_num
  have hn : (n : ℚ) ≤ 2^L := by exact_mod_cast hL
  rw [pow_mul]
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num) h _)
  rw [pow_add,mul_comm 3 L,pow_mul]
  have hh := pow_le_pow_left₀ (by positivity) hn 3
  linarith only [hh,show (0:ℚ) < (2^L)^3 by positivity]

/-- At sufficiently large flow ratio, a strict score increase gives
a lexicographic improvement within the indicated budget. -/
theorem lex_step (ht : hit t s l) (hs : 0 < s) (ha : s < a)
    (hK : s*b ≤ K*a) (hm : 2*K*M ≤ N)
    (he : 0 < E) (hE : 4*b ≤ E*N) (hL : n ≤ 2^L) (hD : E*(3*L+2) ≤ D) :
    ∃ x y, hit (t+(D+1)) x y ∧ (s < x ∨ (x=s ∧ l<y)) := by
  by_contra! hh
  have hc : Ceiling hit (t+1+E*(3*L+2)) s l := by
    intro x y hxy
    exact hh x y (P.mono (by omega) hxy)
  obtain ⟨i,j,hij,hg⟩ := P.improve ht (by omega) ha
  have h := P.excess hK hm he hE _ hij hc
  have hg' : 1 ≤ score N M i j - (score N M s l : ℚ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast Nat.succ_le_iff.mpr hg |>.trans' (le_of_eq (Nat.add_comm _ _))
  have hs' : (s:ℚ)-i ≤ n := by
    exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast ha.le.trans P.le)
  exact (not_le_of_gt (discount he hL)) (le_trans
    (le_mul_of_one_le_right (by positivity) hg') (h.trans
      (mul_le_mul_of_nonneg_left hs' (by positivity))))

end Profiles
end TruthMines.Results.TwoCycleReset
