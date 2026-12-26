module

public import TruthMines.Results.ProjectiveSplitting.Centers

/-!
# Backward invariance of the input conditions

Both roots of (z−m)(z−n) = p b are totally positive, bounded above by
p², integral, and split at p in the prescribed nonsquare residues.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {m n : ℕ} {b z : A}

private lemma product_lower {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : d ≤ a^2) (hv : d ≤ b^2) : d ≤ a*b := by
  rcases le_total a b with h|h
  · nlinarith
  · nlinarith

private lemma Centers.real (h : Centers p m n) {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hr' : r < (p.val:ℝ)^2) (hw : (w-m)*(w-n) = p.val * r) :
    ∃ t : ℝ, w = (t:ℂ) ∧ 0 < t ∧ t < (p.val:ℝ)^2 := by
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    zero_mul,mul_zero,zero_add] at hre him
  have hp : 0 < (p.val:ℝ) := Nat.cast_pos.mpr p.property.pos
  have hpos := mul_pos hp hr
  have hlt : p.val*r < (p.val:ℝ)^3 := by
    rw [show (p.val:ℝ)^3 = p.val*(p.val:ℝ)^2 by ring]
    exact mul_lt_mul_of_pos_left hr' hp
  have hi : w.im = 0 := by
    have H : ((w.re-m)+(w.re-n))*w.im = 0 := by linear_combination him
    rcases mul_eq_zero.mp H with he|he
    · have he' : w.re-m = -(w.re-n) := eq_neg_of_add_eq_zero_left he
      rw [he'] at hre
      nlinarith [sq_nonneg (w.re-n)]
    · exact he
  rw [hi,zero_mul,sub_zero] at hre
  have hm := h.first
  have hn := h.second
  refine ⟨w.re,Complex.ext rfl (by rw [hi,Complex.ofReal_im]),?_,?_⟩
  · have H := product_lower hm.lower.le hn.lower.le hm.left hn.left
    by_contra! hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hm.lower.le,
      mul_nonpos_of_nonpos_of_nonneg hle hn.lower.le]
  · have H := product_lower (sub_nonneg.mpr hm.upper.le) (sub_nonneg.mpr hn.upper.le)
      hm.right hn.right
    by_contra! hle
    have hmul := mul_le_mul (sub_le_sub_right hle (m:ℝ)) (sub_le_sub_right hle (n:ℝ))
      (sub_nonneg.mpr hn.upper.le) (sub_nonneg.mpr (hm.upper.le.trans hle))
    exact hlt.not_ge (hre ▸ H.trans hmul)

private lemma large_sub {v : Emb A} (hv : v.base ≠ none) (hz : 1 < v.abv z) (m : ℕ) :
    v.abv z ≤ v.abv (z-m) := by
  have hm := (Emb.isIntegral_iff _).mp (isIntegral_natCast m : IsIntegral ℤ (m:A)) v hv
  have hh := v.isNonarchimedean hv (z-m) m
  rw [sub_add_cancel,le_max_iff] at hh
  exact hh.resolve_right (hm.trans_lt hz).not_ge

lemma Centers.back (h : Centers p m n) (hb : Input p b)
    (hz : (z-m)*(z-n) = p.val*b) : Input p z where
  localData σ := by
    obtain ⟨t,ht,_⟩ := hb.localData σ
    have H := congrArg σ hz
    simp only [map_mul,map_sub,map_natCast] at H
    obtain ⟨u,hu,hu'⟩ := split_quadratic (m : ℤ_[p.val]) n (p.val*t) (m : ZMod p.val)
      (by simp) (by simp [sub_ne_zero.mpr h.distinct]) (z := σ z) (by simpa [ht] using H)
    refine ⟨u,hu,?_⟩
    rcases hu' with hh|hh
    · rw [hh,h.firstClass]
    · rw [hh,map_natCast,map_natCast,add_sub_cancel_left,h.secondClass]
  finite v hv := by
    by_contra! hlt
    have hp : v.abv p.val ≤ 1 := (Emb.isIntegral_iff _).mp (isIntegral_natCast _) v hv
    have H := mul_le_mul (large_sub hv hlt m) (large_sub hv hlt n)
      (v.abv.nonneg _) (v.abv.nonneg _)
    rw [← map_mul (v.abv) (z-m),hz,map_mul] at H
    exact (one_lt_mul_of_lt_of_le hlt hlt.le).not_ge
      (H.trans ((mul_le_of_le_one_left (v.abv.nonneg _) hp).trans (hb.finite v hv)))
  arch σ := by
    obtain ⟨r,hr,hr0,hr1⟩ := hb.arch σ
    exact h.real hr0 hr1 (by simpa only [map_mul,map_sub,map_natCast,hr] using congrArg σ hz)

end TruthMines.Results.ProjectiveSplitting
