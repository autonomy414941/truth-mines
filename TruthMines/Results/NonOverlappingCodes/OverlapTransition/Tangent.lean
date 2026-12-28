/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.FirstUpper

/-!
# Upper estimates at the full root

The tangent bound tolerates a small extra slope. This permits
keeping the cost of the missing early layers after optimizing
the scale for an arbitrary profile.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

/-- Sum of the positive powers of the reciprocal alphabet size. -/
def correction (q : ℕ) : ℝ := 1/((q:ℝ)-1)

lemma correction_bounds (hq : 2 ≤ q) : 0 ≤ correction q ∧ correction q ≤ 1 := by
  have hh : (2:ℝ) ≤ q := by exact_mod_cast hq
  unfold correction
  exact ⟨by have : 0 < (q:ℝ)-1 := by linarith
            positivity, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

lemma geom_deficit (hq : 2 ≤ q) (m : ℕ) :
    ∑ i ∈ Icc 1 m, (1-(1/(q:ℝ))^i) =
      (m:ℝ) - correction q + correction q*(1/(q:ℝ))^m := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq' : 0 < (q:ℝ) := by linarith
  have hu : 0 < (q:ℝ)-1 := by linarith
  have he : (1+correction q)*(1/(q:ℝ))=correction q := by
    unfold correction
    field_simp
    ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega),ih,Nat.cast_succ,pow_succ]
    linarith only [congrArg (fun z => z*(1/(q:ℝ))^m) he]

variable (w : Window q k l t d)
include w

lemma full_root (F : FeasibleProfile q (k+1)) (a : ℕ) :
    ∃ y : ℝ, 0 ≤ y ∧ ∀ b, b ≤ a →
      (1+b*y)*adjusted F d a - y*(∑ i ∈ Icc 1 b, adjusted F d i) ≤ y / ratio k d y := by
  have hk : 1 ≤ k := by have := w.length; omega
  obtain ⟨u,hu,f,he⟩ := scale_at_cut F w.alphabet hk (by omega)
  let y := (q:ℝ)*u-1
  have hy : 0 ≤ y := f.positive
  have hs : (q:ℝ)*u = 1+y := by unfold y; ring
  have hm : mass k a (scaled F.l u) (scaled F.r u) ≤ y := by
    rw [mass,over_total f.toSegment hk,he,add_zero]
    exact sub_le_self _ (over_nonneg f.left f.right)
  refine ⟨y,hy,?_⟩
  intro b hb
  rw [le_div_iff₀ (ratio_pos k w.d_pos.le hy)]
  refine le_trans ?_ ((scale_up F w.alphabet hy hs hb).trans hm)
  simp only [adjusted,← mul_sum]
  rw [← ratio_times k w.d_pos.le y]
  exact le_of_eq (by ring)

lemma trivial_bound (F : FeasibleProfile q (k+1)) (a : ℕ) : adjusted F d a ≤ d := by
  obtain ⟨y,hy,h⟩ := full_root w F a
  have ht := h 0 (Nat.zero_le a)
  simp only [Nat.cast_zero,zero_mul,add_zero,Icc_eq_empty_of_lt (by decide : 0 < 1),
    sum_empty,mul_zero,sub_zero,one_mul] at ht
  exact ht.trans ((div_le_iff₀ (ratio_pos k w.d_pos.le hy)).mpr (ratio_linear w hy))

lemma tangent (hy : 0 ≤ y) (hx : 0 ≤ x) (hxd : x ≤ d) :
    y / ratio k d y ≤ d + x*(y-d) + 3*d^3 := by
  have hd := w.d_pos
  have hr := ratio_pos k hd.le hy
  rcases le_or_gt d y with hge | hlt
  · have hh := (div_le_iff₀ hr).mpr (ratio_linear w hy)
    exact hh.trans (by linarith [mul_nonneg hx (sub_nonneg.mpr hge),pow_pos hd 3])
  have hr' : ratio k d y ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hs : d-y/ratio k d y ≥ d*((k:ℝ)*y-1)^2/9 := by
    have hc := (div_le_iff₀ hr).mpr (ratio_linear w hy)
    have h := mul_le_of_le_one_left (sub_nonneg.mpr hc) hr'
    rw [mul_sub,mul_div_cancel₀ _ hr.ne'] at h
    have hu := mul_le_mul_of_nonneg_left (ratio_quadratic w hy) hd.le
    linarith only [h,hu,congrArg (fun z => z*y) w.unit]
  have hk : y-d = d*(k*y-1) := by linarith only [congrArg (fun z => z*y) w.unit]
  have hi := mul_le_mul_of_nonpos_right hxd (sub_nonpos.mpr hlt.le)
  linarith only [hs,hi,mul_nonneg hd.le (sq_nonneg ((k:ℝ)*y-1+9*d/2)),
    congrArg (fun z => z*d) hk,pow_pos hd 3]

end

end TruthMines.NonOverlappingCodes.OverlapTransition
