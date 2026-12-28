module

public import TruthMines.Results.RadoBoundedness.SubsetSumRadical

/-!
# Heights of the three opposite pair products

In the ordered equation `ax+by=cz`, the three pair-product maxima control
the height after allowing for the pair sums and total sum. The real
colourings supply the gap between `a` and `c` in the region `4c ≤ b`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.QuadraticAbc

/-- Product of the larger terms of the three quadratic identities. -/
def maxProduct (a b c t : ℕ) := max (a*b) (c*t) * max (a*c) (b*t) * max (a*t) (b*c)

private theorem close_product {a b c t H v : ℕ} (hb : H≤4*b) (hc : H≤4*c)
    (hH : H=max b c) (hv : v=max a t) :
    H^4*v^2 ≤ 64*maxProduct a b c t := by
  have lift {x y u w : ℕ} (hx : H≤4*x) (hy : H≤4*y) (he : v=max u w) :
      H*v ≤ 4*max (u*x) (y*w) := by
    rcases le_total w u with h|h
    · rw [he,max_eq_left h]
      calc H*u ≤ (4*x)*u := by gcongr
           _ = 4*(u*x) := by ring
           _ ≤ _ := by gcongr; exact le_max_left ..
    · rw [he,max_eq_right h]
      calc H*w ≤ (4*y)*w := by gcongr
           _ = 4*(y*w) := by ring
           _ ≤ _ := by gcongr; exact le_max_right ..
  have hbc : H^2 ≤ 4*max (a*t) (b*c) := by
    have cap : H^2 ≤ 4*(b*c) := by
      rcases le_total b c with h | h
      · have e := hH.trans (max_eq_right h)
        calc H^2 = H*c := by rw [e]; ring
             _ ≤ (4*b)*c := by gcongr
             _ = _ := by ring
      · have e := hH.trans (max_eq_left h)
        calc H^2 = H*b := by rw [e]; ring
             _ ≤ (4*c)*b := by gcongr
             _ = _ := by ring
    exact cap.trans (Nat.mul_le_mul_left _ (le_max_right ..))
  calc
    _ = (H*v)*(H*v)*H^2 := by ring
    _ ≤ (4*max (a*b) (c*t))*(4*max (a*c) (b*t))*(4*max (a*t) (b*c)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (lift hb hc hv) (lift hc hb hv)) hbc
    _ = _ := by unfold maxProduct; ring

private theorem far_product {a b c t : ℕ} (ht : b≤2*t) :
    b^4*(max a c)^2 ≤ 8*maxProduct a b c t := by
  have h₁ : b*max a c ≤ 2*max (a*b) (c*t) := by
    rcases le_total a c with h|h
    · rw [max_eq_right h]
      calc b*c ≤ (2*t)*c := by gcongr
           _ = 2*(c*t) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right ..)
    · rw [max_eq_left h, mul_comm b a]
      omega
  have h₂ : b^2 ≤ 2*max (a*c) (b*t) := calc
    _ = b*b := by ring
    _ ≤ b*(2*t) := Nat.mul_le_mul_left _ ht
    _ = 2*(b*t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right ..)
  have h₃ : b*max a c ≤ 2*max (a*t) (b*c) := by
    rcases le_total a c with h|h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      calc b*a ≤ (2*t)*a := by gcongr
           _ = 2*(a*t) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ (le_max_left ..)
  calc
    _ = (b*max a c)*b^2*(b*max a c) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
    _ = _ := by unfold maxProduct; ring

private theorem cap_ranges {a b c : ℝ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hcap : c < archWeightCap a c + archWeightCap b c) :
    c≤4*b ∧ (4*c≤b → c≤2*a) := by
  have hb := ha.trans_le hab
  constructor
  · by_contra! h
    have ac : a<c := by linarith
    have bc : b<c := by linarith
    simp only [archWeightCap,ac,bc,ite_true] at hcap
    have hsle : Real.sqrt (a*c) ≤ Real.sqrt (b*c) := by gcongr
    have ht : 0 < 2*Real.sqrt (b*c)-c := by linarith
    have hp : 0 < 2*Real.sqrt (b*c)+c := by positivity
    nlinarith [mul_pos ht hp,Real.sq_sqrt (mul_nonneg hb.le hc.le),mul_pos hc (sub_pos.mpr h)]
  · intro h
    by_contra! bad
    have ac : a<c := by linarith
    have bc : ¬ b<c := by linarith
    simp only [archWeightCap,ac,bc,ite_true,ite_false] at hcap
    have hs : Real.sqrt (a*c) ≤ 3*c/4 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (mul_nonneg ha.le hc.le)]
      nlinarith [mul_nonneg hc.le (sub_pos.mpr bad).le,sq_nonneg c]
    have hq : c^2/b ≤ c/4 := (div_le_iff₀ hb).mpr (by
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h)])
    linarith

/-- Archimedean estimate after weighting the pair-sum product to the third
power and the total sum to the fifth power. -/
theorem opposite_height {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hno : ¬AvoidsThree a b (-c) 11) :
    (max b.natAbs c.natAbs)^10*((a+b).natAbs*(a-c).natAbs*(b-c).natAbs)^3*
      (a+b-c).natAbs^5 ≤ 4^15*(maxProduct a.natAbs b.natAbs c.natAbs (a+b-c).natAbs)^4 := by
  have R := cap_ranges (Int.cast_pos.mpr ha) (by exact_mod_cast hab) (Int.cast_pos.mpr hc)
    (arch_weight_cap_sum_of_not_avoids_11 ha (ha.trans_le hab) hc
      (by have := hn.h₁₃; omega) (by have := hn.h₂₃; omega) hno)
  have comp : c≤4*b := by exact_mod_cast R.1
  let H := max b.natAbs c.natAbs
  let T := (a+b-c).natAbs
  let D := (a+b).natAbs*(a-c).natAbs*(b-c).natAbs
  let N := maxProduct a.natAbs b.natAbs c.natAbs T
  change H^10*D^3*T^5 ≤ 4^15*N^4
  by_cases far : 4*c≤b
  · have ca : c≤2*a := by exact_mod_cast R.2 (by exact_mod_cast far)
    have gap : |a-c|^3*b^5 ≤ 8*(max a c)^3*c^5 :=
      le_of_lt (lt_of_not_ge (fun h => hno (avoidsThree_11_of_mixed_gap ha hc hab ca (by omega) h)))
    let v := max a.natAbs c.natAbs
    have gap' : (a-c).natAbs^3*b.natAbs^5 ≤ 8*v^8 := by
      have h : (a-c).natAbs^3*b.natAbs^5 ≤ 8*v^3*c.natAbs^5 := by
        have vv : (v : ℤ)=max a c := by dsimp [v]; omega
        exact_mod_cast (show ((a-c).natAbs:ℤ)^3*(b.natAbs:ℤ)^5 ≤ 8*(v:ℤ)^3*(c.natAbs:ℤ)^5 by
          simpa only [Int.natCast_natAbs,abs_of_pos (ha.trans_le hab),abs_of_pos hc,vv] using gap)
      calc _ ≤ _ := h
           _ ≤ 8*v^3*v^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right ..) _)
           _ = _ := by ring
    have hH : H=b.natAbs := by dsimp [H]; omega
    have ht : T≤2*b.natAbs := by dsimp [T]; omega
    have hd : D≤2*b.natAbs^2*(a-c).natAbs := calc
      _ ≤ (2*b.natAbs)*(a-c).natAbs*b.natAbs :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
      _ = _ := by ring
    have n : b.natAbs^4*v^2 ≤ 8*N := far_product (by dsimp [T]; omega)
    rw [hH]
    calc
      _ ≤ b.natAbs^10*(2*b.natAbs^2*(a-c).natAbs)^3*(2*b.natAbs)^5 := by gcongr
      _ = 2^8*b.natAbs^16*((a-c).natAbs^3*b.natAbs^5) := by ring
      _ ≤ 2^8*b.natAbs^16*(8*v^8) := Nat.mul_le_mul_left _ gap'
      _ = 2^11*(b.natAbs^4*v^2)^4 := by ring
      _ ≤ 2^11*(8*N)^4 := by gcongr
      _ ≤ _ := by ring_nf; omega
  · let v := max a.natAbs T
    have d₁ : (a+b).natAbs≤2*H := by dsimp [H]; omega
    have d₂ : (a-c).natAbs≤H := by dsimp [H]; omega
    have d₃ : (b-c).natAbs≤2*v := by dsimp [v,T]; omega
    have hd : D≤4*H^2*v := calc
      _ ≤ (2*H)*H*(2*v) := Nat.mul_le_mul (Nat.mul_le_mul d₁ d₂) d₃
      _ = _ := by ring
    have ht : T≤v := le_max_right ..
    have n : H^4*v^2 ≤ 64*N :=
      close_product (by dsimp [H]; omega) (by dsimp [H]; omega) rfl rfl
    calc
      _ ≤ H^10*(4*H^2*v)^3*v^5 := by gcongr
      _ = 4^3*(H^4*v^2)^4 := by ring
      _ ≤ 4^3*(64*N)^4 := by gcongr
      _ = _ := by ring

end TruthMines.RadoBoundedness.QuadraticAbc
