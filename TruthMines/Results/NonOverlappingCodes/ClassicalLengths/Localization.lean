/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Ratio

/-!
# Localizing a potential improvement

The coarse bound on the weights implies that a competing root
has extremely small relative error. At that precision it suffices
to save d/1000 in the average weight.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}

variable {x u e : ℝ} {M : ℕ}

namespace Root

variable (p : Root k n d t)
include p

private lemma compare {U : ℝ} (hu : 2*u = 1+d*(1+x)) (hx : -1 ≤ x)
    (hbetter : comp k (n-k-1) < M) (hbound : (M:ℝ)*u^n ≤ d*(1+x)*U) :
    bench k d * (1+x-penalty k d*|x|+x^2/10) ≤ (1+x)*U := by
  let y := (1+d*(1+x))/(1+d)
  have hy : 0 ≤ y := div_nonneg
    (by linarith [mul_nonneg p.pos.le (show 0 ≤ 1+x by linarith)]) (by linarith [p.pos])
  have he : t*y = u := by
    unfold y
    have := p.pos
    field_simp
    linarith only [congrArg (fun w => t*w) hu, congrArg (fun w => u*w) p.eq]
  have hb : (comp k (n-k-1):ℝ) ≤ M := by exact_mod_cast hbetter.le
  have hh : bench k d * d ≤ (M:ℝ)*t^n :=
    p.count_lower.trans (mul_le_mul_of_nonneg_right hb (pow_pos p.t_pos _).le)
  have ht := mul_le_mul_of_nonneg_right hh (pow_nonneg hy n)
  rw [mul_assoc (M:ℝ), ← mul_pow, he] at ht
  apply le_of_mul_le_mul_left _ p.pos
  have hs : 1+x-penalty k d*|x|+x^2/10 ≤ y^n := p.ratio hx
  linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg
    (by linarith [p.bench_bounds.1] : 0 ≤ bench k d) p.pos.le),ht,hbound]

private lemma close_aux (hx : -1 ≤ x)
    (hh : bench k d * (1+x-penalty k d*|x|+x^2/10) ≤
      (1+x)*(1/2+(k+10:ℝ)*(d*(1+x))+2*d)) :
    ((k:ℝ)+1)*|x| ≤ 1/10^8 := by
  have hd := p.pos
  let z := ((k:ℝ)+1)*d
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1/10^140 := p.kd
  have he : penalty k d = 2000*z := by unfold z penalty; ring
  have h1x : 0 ≤ 1+x := by linarith
  have hb : x^2/20 ≤ 2000*z*|x| + 10*z*(1+x)^2 + 2*z*(1+x) := by
    rw [he] at hh
    have hlo := p.bench_bounds.1
    have hhi := p.bench_bounds.2
    have h1 : (k+10:ℝ)*d ≤ 10*z := by
      unfold z; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd.le]
    have h2 : d ≤ z := by unfold z; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith only [hh, mul_le_mul_of_nonneg_right hlo h1x, mul_le_mul_of_nonneg_right hlo (sq_nonneg x),
      mul_le_mul_of_nonneg_right hhi (mul_nonneg hz (abs_nonneg x)),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (1+x)),mul_le_mul_of_nonneg_right h2 h1x]
  have hu : 2000*z*|x| + 10*z*(1+x)^2 + 2*z*(1+x) ≤ 3000*z*(1+x^2) := by
    have hu1 : |x| ≤ 1+x^2 := by nlinarith [sq_abs x, sq_nonneg (|x|-1)]
    have hu2 : (1+x)^2 ≤ 2*(1+x^2) := by nlinarith [sq_nonneg (x-1)]
    have hu3 : 1+x ≤ 2*(1+x^2) := by linarith [hu1,le_abs_self x,sq_nonneg x]
    linarith only [hz,mul_nonneg hz (sq_nonneg x),mul_le_mul_of_nonneg_left hu1 hz,
      mul_le_mul_of_nonneg_left hu2 hz,mul_le_mul_of_nonneg_left hu3 hz]
  have hs : x^2 ≤ 10^5*z := by
    linarith only [hb,hu,mul_le_mul_of_nonneg_right hz' (sq_nonneg x),sq_nonneg x]
  have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg ((k:ℝ)+1))
  have hk : ((k:ℝ)+1)^2*z ≤ 1/10^140 := by
    unfold z
    linarith only [p.length.tiny hd.le (by linarith [p.near.2])]
  have hsq : (((k:ℝ)+1)*|x|)^2 ≤ (1/10^8:ℝ)^2 := by
    rw [mul_pow,sq_abs]
    linarith only [hm,hk]
  nlinarith

private lemma impossible (hx : ((k:ℝ)+1)*|x| ≤ 1/10^8)
    (hh : bench k d * (1+x-penalty k d*|x|+x^2/10) ≤ (1+x)*goal k (d*(1+x))) :
    False := by
  have hxs : |x| ≤ 1/10^8 := by
    linarith only [hx,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg x)]
  have he : penalty k d * |x| ≤ d/10^4 := by
    unfold penalty
    linarith only [mul_le_mul_of_nonneg_right hx p.pos.le,p.pos]
  have hg : goal k (d*(1+x)) ≤ bench k d - d/2000 := by
    have hh := abs_le.mp hxs
    have hk : ((k:ℝ)+1)*x ≤ 1/10^8 :=
      (mul_le_mul_of_nonneg_left (le_abs_self x) (by positivity)).trans hx
    unfold goal ceiling bench
    linarith only [mul_le_mul_of_nonneg_right hk p.pos.le,
      mul_le_mul_of_nonneg_right hh.1 p.pos.le,p.pos]
  have hx' : 1/2 ≤ 1+x := by linarith [(abs_le.mp hxs).1]
  have h0 : 0 ≤ bench k d := by linarith [p.bench_bounds.1]
  linarith only [hh, mul_le_mul_of_nonneg_left he h0, mul_le_mul_of_nonneg_right p.bench_bounds.2 p.pos.le,
    mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1+x),mul_le_mul_of_nonneg_right hx' p.pos.le,
    mul_nonneg h0 (sq_nonneg x),p.pos]

theorem localize (hu : 2*u = 1+e) (he : 0 ≤ e)
    (hbetter : comp k (n-k-1) < M)
    (hbound : (M:ℝ)*u^n ≤ e*(1/2+(k+10:ℝ)*e+(1/2)^k)) :
    Scale k e u ∧ 9/10 ≤ n*e ∧ n*e ≤ 11/10 ∧ e*goal k e < (M:ℝ)*u^n := by
  let x := e/d-1
  have hx : -1 ≤ x := by unfold x; linarith [div_nonneg he p.pos.le]
  have hxe : d*(1+x) = e := by unfold x; rw [add_sub_cancel, mul_div_cancel₀ _ p.pos.ne']
  have hu' : 2*u = 1+d*(1+x) := by rw [hxe,hu]
  have hpow : (1/2:ℝ)^k ≤ 2*d := by
    calc
      _ = 2*(1/2:ℝ)^(k+1) := by rw [pow_succ]; ring
      _ ≤ _ := by
        conv_rhs => rw [← p.root]
        gcongr; exact p.t_lo
  have hh : (M:ℝ)*u^n ≤ d*(1+x)*(1/2+(k+10:ℝ)*(d*(1+x))+2*d) := by
    rw [hxe]
    exact hbound.trans (mul_le_mul_of_nonneg_left (by linarith) he)
  have hs := p.close_aux hx (p.compare hu' hx hbetter hh)
  have hxs : |x| ≤ 1/10^8 := by
    linarith only [hs,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg x)]
  have hb : 9/10 ≤ n*e ∧ n*e ≤ 11/10 := by
    rw [← hxe, ← mul_assoc]
    exact ⟨le_trans (by norm_num : (9:ℝ)/10 ≤ 99/100*(99/100))
      (mul_le_mul p.near.1 (by linarith [(abs_le.mp hxs).1]) (by norm_num)
        (by linarith [p.near.1])),
      (mul_le_mul p.near.2 (by linarith [(abs_le.mp hxs).2] : 1+x ≤ 11/10)
        (by linarith [(abs_le.mp hxs).1]) (by norm_num)).trans (by norm_num)⟩
  have hpos : 0 < e := pos_of_mul_pos_right (by linarith [hb.1] : 0 < n*e) (by positivity)
  refine ⟨⟨p.large,hpos,hu,p.length.tiny_two he (by linarith [hb.2])⟩,hb.1,hb.2,?_⟩
  by_contra! h
  exact p.impossible hs (p.compare hu' hx hbetter (by rw [hxe]; exact h))

end Root

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
