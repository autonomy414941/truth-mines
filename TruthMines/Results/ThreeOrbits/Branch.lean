module

public import TruthMines.Results.ThreeOrbits.Simple

/-!
# Separability on the parameter line

The critical points of S/B³ away from its poles are 0, ±1 and ±3,
where the two terms in the pencil have strictly positive sum.
The extra factor in the odd-degree case is coprime to this pencil.
-/

@[expose] public section

open Polynomial Finset
open scoped Classical

noncomputable section

namespace ThreeOrbits

lemma no_base (x : K) (h : valAt S x = 0) : valAt (B^3) x ≠ 0 := by
  intro hz
  have hg : valAt B x = 0 := eq_zero_of_pow_eq_zero
    (show valAt B x ^ 3 = 0 by simpa [valAt,overQ] using hz)
  have he : 4*x^2*(x^2-9)^2 = 0 := by
    simpa only [valAt,overQ,S,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_sub,Polynomial.map_X,Polynomial.map_ofNat,map_mul,map_pow,map_sub,
      map_ofNat,aeval_X] using h
  norm_num [valAt,overQ,map_ofNat,B] at hg
  rw [show x^2 = -3 by linear_combination hg] at he
  norm_num at he

lemma core_simple {g : ℕ} (hg : 2 ≤ g) : (overQ (core g)).Separable := by
  have hw (x : K) (hb : valAt (B^3) x ≠ 0)
      (h : valAt (derivative S * B^3 - S * derivative (B^3)) x = 0) :
      ∃ t : ℚ, x = t ∧ 0 ≤ (overQ S).eval t ∧ 0 < (overQ (B^3)).eval t := by
    have hb' : (x^2+3) ≠ 0 := by intro hz; apply hb; simp [valAt,overQ,map_ofNat,B,hz]
    have hd : (derivative S * B^3 - S * derivative (B^3)) =
        216*B^2*X*(X-1)*(X+1)*(X-3)*(X+3) := by
      norm_num [S,B,derivative_mul,derivative_pow]
      ring
    rw [hd] at h
    norm_num [valAt,overQ,map_ofNat,B,hb'] at h
    have hr : ∃ t : ℚ, x = t := by
      rcases h with (((hx|hx)|hx)|hx)|hx
      · exact ⟨0,by norm_num; linear_combination hx⟩
      · exact ⟨1,by norm_num; linear_combination hx⟩
      · exact ⟨-1,by norm_num; linear_combination hx⟩
      · exact ⟨3,by norm_num; linear_combination hx⟩
      · exact ⟨-3,by norm_num; linear_combination hx⟩
    obtain ⟨t,rfl⟩ := hr
    refine ⟨t,rfl,?_,?_⟩ <;> norm_num [overQ,S,B] <;> positivity
  rw [overQ,core,Polynomial.map_mul,map_C]
  exact (pencil (k_pos hg) S (B^3) no_base hw).unit_mul (isUnit_C.mpr (by norm_num))

lemma parameter_simple {g : ℕ} (hg : 2 ≤ g) : (overQ (parameter g)).Separable := by
  unfold parameter
  split
  · have hb : (overQ B).Separable := by
      rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℚ) K]
      intro x
      apply or_iff_not_imp_right.mpr
      norm_num [overQ,B,map_ofNat,derivative_pow]
      intro hx
      norm_num [hx]
    rw [overQ,Polynomial.map_mul]
    apply hb.mul (core_simple hg)
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℚ) K]
    intro x
    apply or_iff_not_imp_left.mpr
    rw [not_ne_iff]
    intro hx
    have hb : valAt (B^3) x = 0 := by
      rw [valAt,overQ,Polynomial.map_pow,map_pow,show aeval x (B.map (algebraMap ℤ ℚ)) = 0 from hx]
      norm_num
    have hs : valAt S x ≠ 0 := fun h => no_base x h hb
    change valAt (core g) x ≠ 0
    simp [valAt,overQ] at hb hs ⊢
    norm_num [core,overQ,map_ofNat,hb,hs,(k_pos hg).ne']
  exact core_simple hg

end ThreeOrbits
