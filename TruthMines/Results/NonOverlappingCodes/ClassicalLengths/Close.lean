/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Start

/-!
# A deviation in the last 22 positions

The entire remaining mass on the left and each right coefficient
after the first now have size at most a fixed multiple of d.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

/-- Parameters in the narrow range where losing O(d) would be too costly. -/
structure Close (k n r : ℕ) (A B W : ℕ → ℝ) (d t : ℝ) : Prop
    extends Long k n r A B W d t where
  near : k < r+22

namespace Close

variable (p : Close k n r A B W d t)
include p

lemma target : Target r d (ceiling k d) := by
  have hr : (r:ℝ) ≤ k := by exact_mod_cast p.rmax
  constructor <;> unfold ceiling
  · linarith only [mul_le_mul_of_nonneg_right p.k_big p.pos.le,p.pos]
  · linarith only [mul_le_mul_of_nonneg_right hr p.pos.le]

lemma r_big : 10^8 ≤ r := by have := p.near; have := p.large; omega

lemma many : 2*r+20000 ≤ n/2 := by have := p.rmax; have := p.room; omega

lemma remaining : d+rest A r ≤ 10^8*d := by
  have h1 : (n:ℝ) ≤ 2^r * 2^22 := by
    rw [← pow_add]
    refine le_trans (b := (2:ℝ)^(k+1)) ?_
      (pow_le_pow_right₀ (by norm_num) (by have := p.near; omega))
    linarith [p.len.real_eq,p.k_big]
  have h2 := mul_le_mul_of_nonneg_right h1 p.pos.le
  have h3 := p.geom (i := r) (by have := p.rmax; omega)
  have ht : t^r ≤ 10^7*d := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^r)
    linarith only [p.lo,h2,h3]
  linarith only [ht,p.xr_upper,p.pos]

lemma x_cap (hi : r-1 ≤ i) : rest A i ≤ 10^8*d := by
  refine (rest_anti p.f.left hi).trans ?_
  rw [← p.xeq]
  linarith [p.remaining,p.pos]

lemma b_cap (hi : 2 ≤ i) (hu : i ≤ n/2) : B i ≤ 10^8*d :=
  (p.right hi hu).trans p.remaining

lemma y_early (hi : 1 ≤ i) (hu : i ≤ 2*r+20000) :
    12/25 ≤ rest B i := by
  have hh := p.many
  have hk := p.rmax
  have hs : ((i-1:ℕ):ℝ) ≤ 20000*((k:ℝ)+1) := by
    exact_mod_cast (show i-1 ≤ 20000*(k+1) by omega)
  have ht := rest_drop hi (A := B) (fun u hui huj => p.b_cap (by omega) (by omega))
  rw [rest_one,p.b] at ht
  linarith only [ht,p.t_hi,p.kd,mul_le_mul_of_nonneg_right hs p.pos.le]

lemma b_safe (hj : r < j) (hu : j ≤ n/2) (hy : 1/20 ≤ rest B (j-1))
    (ih : ∀ i, 1 ≤ i → i < j → W i ≤ ceiling k d) :
    1/100 ≤ ceiling k d * rest B (j-1) - B j + credit B W (ceiling k d) j := by
  exact le_trans (by linarith only [hy]) (p.b_gap p.target hj hu ih)

end Close

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
