module

public import TruthMines.Results.AbcDensity.ConicArc
public import TruthMines.Results.AbcDensity.SmallRadicals
public import TruthMines.Core.NumberTheory.AdelicPlaceCharges

/-!
# Counting primitive points with fixed coefficients

A class contributes at most 10 X/T, where T is the product of the
three coefficients and T ≤ X. We retain the divisor counts for
averaging over coefficients instead of using a pointwise estimate.
-/

@[expose] public section

open Filter Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective
  TruthMines.Core.NumberTheory.AdelicPlaceCharges

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {X : ℝ} {p t d : RawTriple}

lemma class_count (hp : Admissible p) (hp' : coeffs p = t)
    (ht : 0 < volume t) (hT : (volume t:ℝ) ≤ X) (s : Finset RawTriple)
    (hs : ∀ i ∈ s, Admissible i ∧ (i.2.2:ℝ) ≤ X ∧ coeffs i = t ∧ record t p i = d) :
    (#s : ℝ) ≤ 10*X/volume t := by
  let r := (volume t:ℝ)/(2*X)
  have ht' : (0:ℝ) < volume t := Nat.cast_pos.mpr ht
  have hx := ht'.trans_le hT
  have hr : 0 < r := by unfold r; positivity
  have hbin (q : Finset RawTriple) (hq : q ⊆ s)
      (h : ∀ i ∈ q, ∀ j ∈ q, |angle i-angle j| ≤ r) : #q ≤ 2 := by
    by_contra! hh
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hh
    obtain ⟨hi₀,hXi,hi',h₁⟩ := hs i (hq hi)
    obtain ⟨hj₀,hXj,hj',h₂⟩ := hs j (hq hj)
    obtain ⟨hk₀,hXk,hk',h₃⟩ := hs k (hq hk)
    exact arc_exclusion hp hi₀ hj₀ hk₀ hp' hi' hj' hk' h₁ h₂ h₃ hij hik hjk ht hT
      hXi hXj hXk (h i hi k hk) (h j hj k hk)
  refine (bin_bound s angle hr (by norm_num : (0:ℝ) ≤ 2)
    (fun i hi => angle_range (hs i hi).1) hbin).trans ?_
  unfold r
  rw [Nat.cast_ofNat]
  field_simp
  linarith

def divisor_weight (n : ℕ) := (#n.divisors:ℝ) / n

lemma divisor_weight_nonneg (n : ℕ) : 0 ≤ divisor_weight n := by unfold divisor_weight; positivity

theorem coeff_count (t : RawTriple) (hx : 0 ≤ X) (s : Finset RawTriple)
    (hs : ∀ i ∈ s, Admissible i ∧ (i.2.2:ℝ) ≤ X ∧ coeffs i = t ∧ (volume t:ℝ) ≤ X) :
    (#s:ℝ) ≤ 10*X*prod3 divisor_weight t := by
  rcases s.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (prod3_nonneg divisor_weight_nonneg t)
  obtain ⟨ha,hb,hc,hd⟩ := hs p hp
  have ht := coeffs_cube ha hb
  rw [hc] at ht
  have hm : Set.MapsTo (record t p) s (classes t) :=
    fun i _ => record_mem (cube_pos ht) p i
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ classes t, 10*X/volume t := by
      apply sum_le_sum
      intro d _
      apply class_count ha hc (cube_volume ht) hd (d := d)
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨ha,hb,hc,_⟩ := hs i hi
      exact ⟨ha,hb,hc,he⟩
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,classes,card_product,prod3,divisor_weight,volume,
        Nat.cast_mul,div_eq_mul_inv,mul_inv]
      ring

end TruthMines.Results.AbcDensity
