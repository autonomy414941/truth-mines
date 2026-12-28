module

public import TruthMines.Results.RadoBoundedness.TwoScale11
public import TruthMines.Results.RadoBoundedness.CoefficientHeight

/-!
# The Archimedean height estimate for the radical obstruction

Write `Z = |abc|`, `D = |(a+b)(a-c)(b-c)|`, and `T = |a+b-c|`.
On the compact region all three coefficients control the height. When one
coefficient is small, the remaining difference has eighth power at most
a constant times `a^5 c^3`. When `b` is large, the mixed five-thirds
estimate and the integral gap `|a-c| ≥ 1` control the height.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

private lemma pow_two_le {m n : ℕ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
  pow_le_pow_right₀ (by norm_num) h

private lemma compact_bound {H D T Z : ℝ} (hh : 1 ≤ H)
    (hd : 0 ≤ D) (ht : 0 ≤ T) (_hz : 0 ≤ Z)
    (hD : D ≤ 8*H^3) (hT : T ≤ 2*H) (hZ : H^3 ≤ 2^20*Z) :
    H * D^270 * T^314 ≤ 2^9500 * Z^380 := by
  have hH : 0 ≤ H := le_trans (by norm_num) hh
  have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
  calc
    H*D^270*T^314 ≤ H*(8*H^3)^270*(2*H)^314 := by gcongr
    _ = 2^1124*H^1125 := by
      rw [h8, mul_pow, mul_pow, ←pow_mul, ←pow_mul]
      calc H * (2 ^ (3 * 270) * H ^ (3 * 270)) * (2 ^ 314 * H ^ 314)
          = (2 ^ (3 * 270) * 2 ^ 314) * (H ^ 1 * H ^ (3 * 270) * H ^ 314) := by ring
        _ = 2 ^ 1124 * H ^ 1125 := by rw [←pow_add, ←pow_add, ←pow_add]
    _ ≤ 2^1124*H^1140 := by gcongr; decide
    _ = 2^1124*(H^3)^380 := by rw [←pow_mul]
    _ ≤ 2^1124*(2^20*Z)^380 := by gcongr
    _ = 2^8724*Z^380 := by rw [mul_pow, ←pow_mul, ←mul_assoc, ←pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_two_le (by decide)) (by positivity)

private lemma small_bound {a c g H D T Z : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c)
    (_hg : 0 ≤ g) (_hH : 0 ≤ H) (hD : 0 ≤ D) (hT : 0 ≤ T) (_hZ : 0 ≤ Z)
    (hh : H ≤ 2*c) (hd : D ≤ 4*c^2*g) (ht : T ≤ 2*g)
    (hz : a*c^2 ≤ 4*Z) (hsmall : g^8 ≤ 4^8*a^5*c^3) :
    H * D^270 * T^314 ≤ 2^9500 * Z^380 := by
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  calc
    H*D^270*T^314 ≤ (2*c)*(4*c^2*g)^270*(2*g)^314 := by gcongr
    _ = 2^855*c^541*(g^8)^73 := by
      rw [h4, mul_pow, mul_pow, mul_pow, ←pow_mul, ←pow_mul]
      calc (2 * c) * (2 ^ (2 * 270) * c ^ (2 * 270) * g ^ 270) * (2 ^ 314 * g ^ 314)
          = (2 ^ 1 * 2 ^ (2 * 270) * 2 ^ 314) * (c ^ 1 * c ^ (2 * 270)) * (g ^ 270 * g ^ 314) := by ring
        _ = 2 ^ 855 * c ^ 541 * (g ^ 8) ^ 73 := by rw [←pow_add, ←pow_add, ←pow_add, ←pow_add, ←pow_mul]
    _ ≤ 2^855*c^541*(4^8*a^5*c^3)^73 := by gcongr
    _ = 2^2023*a^365*c^760 := by
      rw [h4, mul_pow, mul_pow, ←pow_mul, ←pow_mul, ←pow_mul, ←pow_mul]
      calc 2 ^ 855 * c ^ 541 * (2 ^ (2 * 8 * 73) * a ^ (5 * 73) * c ^ (3 * 73))
          = (2 ^ 855 * 2 ^ (2 * 8 * 73)) * a ^ (5 * 73) * (c ^ 541 * c ^ (3 * 73)) := by ring
        _ = 2 ^ 2023 * a ^ 365 * c ^ 760 := by rw [←pow_add, ←pow_add]
    _ ≤ 2^2023*a^380*c^760 := by gcongr; decide
    _ = 2^2023*(a*c^2)^380 := by rw [mul_pow, ←pow_mul, mul_assoc]
    _ ≤ 2^2023*(4*Z)^380 := by gcongr
    _ = 2^2783*Z^380 := by rw [h4, mul_pow, ←pow_mul, ←mul_assoc, ←pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_two_le (by decide)) (by positivity)

private lemma large_bound {b c d D T Z : ℝ} (hb : 0 ≤ b) (_hc : 0 ≤ c) (hd : 1 ≤ d)
    (hD : 0 ≤ D) (hT : 0 ≤ T) (_hZ : 0 ≤ Z)
    (hpair : D ≤ 2*b^2*d) (hsum : T ≤ 2*b) (hz : b*c^2 ≤ 2*Z)
    (hgap : d^3*b^5 ≤ 64*c^8) :
    b * D^270 * T^314 ≤ 2^9500 * Z^380 := by
  have hd0 : 0 ≤ d := le_trans (by norm_num) hd
  have h64 : (64 : ℝ) = 2 ^ 6 := by norm_num
  have hheight : b^5 ≤ 64*c^8 := calc
    b^5 = 1^3*b^5 := by ring
    _ ≤ d^3*b^5 := by gcongr
    _ ≤ _ := hgap
  calc
    b*D^270*T^314 ≤ b*(2*b^2*d)^270*(2*b)^314 := by gcongr
    _ = 2^584*(d^3*b^5)^90*b^405 := by
      rw [mul_pow, mul_pow, mul_pow, ←pow_mul]
      calc b * (2 ^ 270 * b ^ (2 * 270) * d ^ 270) * (2 ^ 314 * b ^ 314)
          = (2 ^ 270 * 2 ^ 314) * d ^ 270 * (b ^ 1 * b ^ (2 * 270) * b ^ 314) := by ring
        _ = 2 ^ 584 * d ^ (3 * 90) * b ^ (5 * 90 + 405) := by rw [←pow_add, ←pow_add, ←pow_add]
        _ = 2 ^ 584 * (d ^ 3 * b ^ 5) ^ 90 * b ^ 405 := by
          rw [pow_add, mul_pow, ←pow_mul, ←pow_mul]; ring
    _ ≤ 2^584*(64*c^8)^90*b^405 := by gcongr
    _ = 2^1124*c^720*b^380*(b^5)^5 := by
      rw [h64, mul_pow, ←pow_mul, ←pow_mul]
      calc 2 ^ 584 * (2 ^ (6 * 90) * c ^ (8 * 90)) * b ^ 405
          = (2 ^ 584 * 2 ^ (6 * 90)) * c ^ (8 * 90) * b ^ (380 + 5 * 5) := by ring
        _ = 2 ^ 1124 * c ^ 720 * b ^ 380 * (b ^ 5) ^ 5 := by
          rw [←pow_add, pow_add, ←pow_mul]; ring
    _ ≤ 2^1124*c^720*b^380*(64*c^8)^5 := by gcongr
    _ = 2^1154*(b*c^2)^380 := by
      rw [h64, mul_pow, ←pow_mul, ←pow_mul]
      calc 2 ^ 1124 * c ^ 720 * b ^ 380 * (2 ^ (6 * 5) * c ^ (8 * 5))
          = (2 ^ 1124 * 2 ^ (6 * 5)) * (b ^ 380 * (c ^ 720 * c ^ (8 * 5))) := by ring
        _ = 2 ^ 1154 * (b * c ^ 2) ^ 380 := by rw [←pow_add, ←pow_add, mul_pow, ←pow_mul]
    _ ≤ 2^1154*(2*Z)^380 := by gcongr
    _ = 2^1534*Z^380 := by rw [mul_pow, ←mul_assoc, ←pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_two_le (by decide)) (by positivity)

private lemma ratios {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hcap : c < archWeightCap a c + archWeightCap b c) :
    a ≤ 2*c ∧ c ≤ 4*b ∧ (16*a ≤ c → b ≤ 2*c) ∧ (4*c ≤ b → c ≤ 2*a) := by
  have hb := ha.trans_le hab
  have below {x t : ℝ} (hx : x < c) (ht : 0 ≤ t) (h : x*c ≤ t^2) :
      archWeightCap x c ≤ t := by
    rw [archWeightCap, ite_eq_left hx]
    exact (Real.sqrt_le_iff).mpr ⟨ht,h⟩
  have above {x t : ℝ} (hx : c ≤ x) (h : c^2 ≤ t*x) : archWeightCap x c ≤ t := by
    rw [archWeightCap, ite_eq_right hx.not_gt]
    exact (div_le_iff₀ (hc.trans_le hx)).mpr h
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have h1 := above (x:=a) (t:=c/2) (by linarith) (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h.le)])
    have h2 := above (x:=b) (t:=c/2) (by linarith) (by nlinarith [mul_nonneg hc.le (show 0 ≤ b-2*c by linarith)])
    linarith
  · by_contra! h
    have h1 := below (x:=a) (t:=c/2) (by linarith) (by positivity)
      (by nlinarith [mul_nonneg hc.le (show 0 ≤ c-4*a by linarith)])
    have h2 := below (x:=b) (t:=c/2) (by linarith) (by positivity)
      (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h.le)])
    linarith
  · intro hs
    by_contra! h
    have h1 := below (x:=a) (t:=c/2) (by linarith) (by positivity)
      (by nlinarith [mul_nonneg hc.le (show 0 ≤ c-4*a by linarith)])
    have h2 := above (x:=b) (t:=c/2) (by linarith) (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h.le)])
    linarith
  · intro hl
    by_contra! h
    have h1 := below (x:=a) (t:=3*c/4) (by linarith) (by positivity)
      (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h.le),sq_nonneg c])
    have h2 := above (x:=b) (t:=c/4) (by linarith) (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hl)])
    linarith

/-- Every positive ordered eleven-colour obstruction obeys the Archimedean
height bound used in the radical inequality. -/
theorem abc_arch_height {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hn : NonRadoThree a b (-c)) (hno : ¬ AvoidsThree a b (-c) 11) :
    max a.natAbs (max b.natAbs c.natAbs) *
        ((a+b).natAbs * (a-c).natAbs * (b-c).natAbs)^270 * (a+b-c).natAbs^314 ≤
      2^9500 * (a.natAbs * b.natAbs * c.natAbs)^380 := by
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hb0 : (0:ℝ) < b := by exact_mod_cast ha.trans_le hab
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hac : a ≠ c := by have := hn.h₁₃; omega
  have hbc : b ≠ c := by have := hn.h₂₃; omega
  have hcap := arch_weight_cap_sum_of_not_avoids_11 ha (ha.trans_le hab) hc hac hbc hno
  obtain ⟨hac2,hcb4,hsmall,hlarge⟩ := ratios ha0 hab' hc0 hcap
  let H := max (b:ℝ) c
  let D := ((a:ℝ)+b) * |(a:ℝ)-c| * |(b:ℝ)-c|
  let T := |(a:ℝ)+b-c|
  let Z := (a:ℝ)*b*c
  have hHa : (a:ℝ) ≤ H := hab'.trans (le_max_left _ _)
  have hHb : (b:ℝ) ≤ H := le_max_left _ _
  have hHc : (c:ℝ) ≤ H := le_max_right _ _
  have hH : 1 ≤ H := hc1.trans hHc
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hT : 0 ≤ T := abs_nonneg _
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  suffices main : H*D^270*T^314 ≤ 2^9500*Z^380 by
    have hEq : max (a:ℝ) (max (b:ℝ) c) = H := max_eq_right hHa
    apply (Nat.cast_le (α:=ℝ)).mp
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_max,Nat.cast_natAbs,Nat.cast_ofNat,
      Int.cast_abs,Int.cast_add,Int.cast_sub,abs_of_pos ha0,abs_of_pos hb0,abs_of_pos hc0,
      abs_of_pos (add_pos ha0 hb0),hEq]
    exact main
  by_cases hs : 16*a ≤ c
  · have hs' : 16*(a:ℝ) ≤ c := by exact_mod_cast hs
    have hh := hsmall hs'
    have hgap := small_source_gap_of_not_avoids_11 ha (ha.trans_le hab) hc hs
      (by exact_mod_cast hcb4) (by exact_mod_cast hh) hno
    let g := max (a:ℝ) |(b:ℝ)-c|
    have hga : (a:ℝ) ≤ g := le_max_left _ _
    have hgd : |(b:ℝ)-c| ≤ g := le_max_right _ _
    have hG : g^8 ≤ 4^8*(a:ℝ)^5*c^3 := by
      rcases le_total (a:ℝ) |(b:ℝ)-c| with h|h
      · simpa only [g,max_eq_right h] using hgap
      · rw [show g = (a:ℝ) from max_eq_left h]
        calc
          (a:ℝ)^8 = a^5*(a:ℝ)^3 := by ring
          _ ≤ (a:ℝ)^5*c^3 := by gcongr; linarith
          _ ≤ _ := by nlinarith only [show 0 ≤ (a:ℝ)^5*(c:ℝ)^3 by positivity]
    apply small_bound ha1 hc0.le (ha0.le.trans hga) (by linarith) hD hT hZ
      (max_le hh (by linarith)) _ _ _ hG
    · dsimp [D]
      calc
        _ ≤ (4*(c:ℝ))*c*g := by
          gcongr
          · linarith
          · exact abs_le.mpr ⟨by linarith,by linarith⟩
        _ = _ := by ring
    · dsimp [T]
      have htri := abs_add_le (a:ℝ) ((b:ℝ)-c)
      rw [abs_of_pos ha0] at htri
      rw [add_sub_assoc]
      linarith
    · dsimp [Z]
      nlinarith only [mul_le_mul_of_nonneg_right hcb4 (mul_nonneg ha0.le hc0.le)]
  by_cases hl : 4*c ≤ b
  · have hl' : 4*(c:ℝ) ≤ b := by exact_mod_cast hl
    have hca := hlarge hl'
    have hgap : |(a:ℝ)-c|^3*(b:ℝ)^5 < 8*(max (a:ℝ) c)^3*(c:ℝ)^5 := by
      exact_mod_cast (lt_of_not_ge fun h => hno (avoidsThree_11_of_mixed_gap ha hc hab
        (by exact_mod_cast hca) (by omega) h))
    have hgap' : |(a:ℝ)-c|^3*(b:ℝ)^5 ≤ 64*(c:ℝ)^8 := calc
      _ ≤ _ := hgap.le
      _ ≤ 8*(2*(c:ℝ))^3*(c:ℝ)^5 := by gcongr; exact max_le hac2 (by linarith)
      _ = _ := by ring
    have hd1 : (1:ℝ) ≤ |(a:ℝ)-c| := by exact_mod_cast (show 1 ≤ |a-c| by
      rw [le_abs]; omega)
    have hEq : H = b := max_eq_left (by linarith)
    rw [hEq]
    apply large_bound hb0.le hc0.le hd1 hD hT hZ _ _ _ hgap'
    · dsimp [D]
      calc
        _ ≤ (2*(b:ℝ))*|(a:ℝ)-c| *b := by
          gcongr
          · linarith
          · exact abs_le.mpr ⟨by linarith,by linarith⟩
        _ = _ := by ring
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · dsimp [Z]
      nlinarith only [mul_le_mul_of_nonneg_right hca (mul_nonneg hb0.le hc0.le)]
  have hsa : (c:ℝ) ≤ 16*a := by exact_mod_cast (show c≤16*a by omega)
  have hsb : (b:ℝ) ≤ 4*c := by exact_mod_cast (show b≤4*c by omega)
  have hHca : H ≤ 64*a := max_le (by linarith) (by linarith)
  have hHcb : H ≤ 4*b := max_le (by linarith) hcb4
  have hHcc : H ≤ 4*c := max_le hsb (by linarith)
  apply compact_bound hH hD hT hZ
  · dsimp [D]
    calc
      _ ≤ (2*H)*H*H := by
        gcongr
        · linarith
        · exact abs_le.mpr ⟨by linarith,by linarith⟩
        · exact abs_le.mpr ⟨by linarith,by linarith⟩
      _ ≤ _ := by nlinarith [show 0 ≤ H^3 by positivity]
  · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · dsimp [Z]
    calc
      H^3 = H*H*H := by ring
      _ ≤ (64*(a:ℝ))*(4*(b:ℝ))*(4*(c:ℝ)) := by gcongr
      _ ≤ _ := by nlinarith only [show (0:ℝ) ≤ a*b*c by positivity]

end TruthMines.RadoBoundedness
