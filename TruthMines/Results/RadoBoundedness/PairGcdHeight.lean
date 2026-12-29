module

public import TruthMines.Results.RadoBoundedness.CuspQuality

/-!
# Height bounds for all three coefficient gcds

In the remaining real region, each degree-eleven pair product is at most a
constant times its degree-thirteen coefficient product divided by the square
of the height. Only primes common to the complementary pair can compensate
for this loss in the local divisibility estimate.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness
namespace PairGcdHeight

private def Bound (h u v w : ℝ) : Prop :=
  h^2 * ((|u+v| * |u+w|)^3 * |u+v+w|^5) ≤ 8192*(|u|^3*(|v| * |w|)^5)

private theorem scale {h u v w k : ℝ} (hk : 0 ≤ k) (H : Bound h u v w) :
    Bound (k*h) (k*u) (k*v) (k*w) := by
  unfold Bound at H ⊢
  simp only [← mul_add,abs_mul,abs_of_nonneg hk]
  convert mul_le_mul_of_nonneg_left H (pow_nonneg hk 13) using 1 <;> ring

private theorem normalized {x w e : ℝ} (hx : 0<x) (hw : 0<w) (hx1 : x≤1)
    (xw : x≤w) (wl : 1/2≤w) (he : 0≤e) (h8 : e^8=x^5)
    (hd : |w-1|≤2*e) (ht : |x+w-1|≤2*e) :
    w≤3 ∧ Bound 1 x w (-1) ∧ Bound 1 w x (-1) ∧ Bound 1 (-1) x w := by
  have e1 : e ≤ 1 := by
    by_contra! hh
    have := pow_lt_pow_left₀ hh (by norm_num) (by decide : 8 ≠ 0)
    rw [one_pow,h8] at this
    exact (not_lt_of_ge (pow_le_one₀ hx.le hx1)) this
  have e5 : e^5 ≤ x^3 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0)).mp
    calc
      _ = (e^8)^5 := by ring
      _ = x^24*x := by rw [h8]; ring
      _ ≤ x^24*1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
      _ = _ := by ring
  have w2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) wl 2
  have w5 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) wl 5
  have xw2 : |x+w| ≤ 2*w := by rw [abs_of_pos (add_pos hx hw)]; linarith
  have xm : |x-1| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨by linarith [(abs_le.mp hd).2],?_,?_,?_⟩
  · unfold Bound
    simp only [one_pow,one_mul,abs_of_pos hx,abs_of_pos hw,abs_neg,abs_one,mul_one,
      ←sub_eq_add_neg]
    calc
      _ ≤ ((2*w)*1)^3*(2*e)^5 := by gcongr
      _ = 256*w^3*e^5 := by ring
      _ ≤ 256*w^3*x^3 := by gcongr
      _ ≤ 8192*(x^3*w^5) := by
        nlinarith only [mul_nonneg (show 0 ≤ 8192*w^2-256 by linarith only [w2])
          (show 0 ≤ x^3*w^3 by positivity)]
  · unfold Bound
    simp only [one_pow,one_mul,abs_of_pos hx,abs_of_pos hw,abs_neg,abs_one,mul_one,
      add_comm w x,←sub_eq_add_neg]
    calc
      _ ≤ ((2*w)*(2*e))^3*(2*e)^5 := by gcongr
      _ = 2048*w^3*e^8 := by ring
      _ ≤ 8192*(w^3*x^5) := by rw [h8]; nlinarith only [show 0 ≤ w^3*x^5 by positivity]
  · unfold Bound
    rw [show -1+x=x-1 by ring,show -1+w=w-1 by ring,show x-1+w=x+w-1 by ring]
    simp only [one_pow,one_mul,abs_of_pos hx,abs_of_pos hw,abs_neg,abs_one]
    calc
      _ ≤ (1*(2*e))^3*(2*e)^5 := by gcongr
      _ = 256*e^8 := by ring
      _ ≤ 8192*(x*w)^5 := by
        rw [h8,mul_pow]
        nlinarith only [mul_nonneg (show 0≤8192*w^5-256 by linarith only [w5])
          (show 0≤x^5 by positivity)]

private theorem gcd_bound {H : ℝ} {u v w : ℤ} (hn : NonRadoThree u v w)
    (hg : (u.natAbs.gcd v.natAbs).gcd w.natAbs = 1) (hno : ¬AvoidsThree u v w 11)
    (bound : Bound H u v w) : H^2 ≤ 8192*(v.natAbs.gcd w.natAbs : ℝ)^10 := by
  have h₁ := Int.natAbs_pos.mpr hn.h₁
  have h₂ := Int.natAbs_pos.mpr hn.h₂
  have h₃ := Int.natAbs_pos.mpr hn.h₃
  have h₁₂ := Int.natAbs_pos.mpr hn.h₁₂
  have h₁₃ := Int.natAbs_pos.mpr hn.h₁₃
  have h₁₂₃ := Int.natAbs_pos.mpr hn.h₁₂₃
  have hgc := Nat.gcd_pos_of_pos_left w.natAbs h₂
  have dvd := Nat.le_of_dvd (by positivity) (pair_gcd_dvd_of_not_avoids_11 hn hg hno)
  let G := v.natAbs.gcd w.natAbs
  let N := |(u:ℝ)|^3*(|(v:ℝ)| * |(w:ℝ)|)^5
  let D := (|(u:ℝ)+v| * |(u:ℝ)+w|)^3* |(u:ℝ)+v+w|^5
  have low : N ≤ (G:ℝ)^10*D := by
    simpa only [N,G,D,Nat.cast_pow,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,Int.cast_add]
      using (Nat.cast_le (α := ℝ)).mpr dvd
  have pos : 0 < N := by
    have uv : (u:ℝ) ≠ 0 := by exact_mod_cast hn.h₁
    have vv : (v:ℝ) ≠ 0 := by exact_mod_cast hn.h₂
    have wv : (w:ℝ) ≠ 0 := by exact_mod_cast hn.h₃
    exact mul_pos (pow_pos (abs_pos.mpr uv) _) (pow_pos (mul_pos (abs_pos.mpr vv) (abs_pos.mpr wv)) _)
  apply (mul_le_mul_iff_left₀ pos).mp
  calc
    H^2*N ≤ H^2*((G:ℝ)^10*D) := mul_le_mul_of_nonneg_left low (sq_nonneg _)
    _ = (G:ℝ)^10*(H^2*D) := by ring
    _ ≤ (G:ℝ)^10*(8192*N) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

/-- The least gcd of two coefficient magnitudes. -/
def pairMinimum (a b c : ℤ) : ℕ :=
  min (a.natAbs.gcd b.natAbs) (min (a.natAbs.gcd c.natAbs) (b.natAbs.gcd c.natAbs))

/-- In an ordered primitive obstruction, the fifth root of the height is
bounded by a constant times each of the three pair gcds. -/
theorem height_le {a b c : ℤ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hn : NonRadoThree a b (-c)) (hg : (a.natAbs.gcd b.natAbs).gcd c.natAbs=1)
    (hno : ¬AvoidsThree a b (-c) 11) :
    (max b.natAbs c.natAbs)^2 ≤ 73728*(pairMinimum a b c)^10 := by
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  let x := (a:ℝ)/c
  let w := (b:ℝ)/c
  have ax : (a:ℝ) = c*x := (mul_div_cancel₀ _ cp.ne').symm
  have bw : (b:ℝ) = c*w := (mul_div_cancel₀ _ cp.ne').symm
  have x0 : 0<x := div_pos (by exact_mod_cast ha) cp
  have w0 : 0<w := div_pos (by exact_mod_cast ha.trans_le hab) cp
  have xw : x≤w := div_le_div_of_nonneg_right (by exact_mod_cast hab) cp.le
  have asp := QuadraticAbc.aspect_ratio_of_not_avoids_11 ha hab hc hn hg hno
  have small : x ≤ 1/8 := by
    apply (div_le_iff₀ cp).mpr
    have sm : 8*a ≤ c := by omega
    have sm' : (8:ℝ)*a ≤ c := by exact_mod_cast sm
    linarith
  obtain ⟨e,he,h8,wl,hd,ht⟩ := SingletonFifth.small x0 w0 small
    (SingletonFifth.ratio_chart ha hab hc hn hno ax bw)
  obtain ⟨w3,hA,hB,hC⟩ := normalized x0 w0 (by linarith) xw (by linarith) he h8 hd ht
  have c3 : (max b.natAbs c.natAbs : ℝ) ≤ 3*c := by
    have bb := mul_le_mul_of_nonneg_left w3 cp.le
    simp only [Nat.cast_natAbs,Int.cast_abs,abs_of_pos cp,
      abs_of_pos (show (0:ℝ)<b by exact_mod_cast ha.trans_le hab)]
    exact max_le (by linarith only [bw,bb]) (by linarith)
  have general {u v z : ℤ} (hN : NonRadoThree u v z)
      (hG : (u.natAbs.gcd v.natAbs).gcd z.natAbs=1) (no : ¬AvoidsThree u v z 11)
      (B : Bound c u v z) : (max b.natAbs c.natAbs)^2 ≤ 73728*(v.natAbs.gcd z.natAbs)^10 := by
    have h := gcd_bound hN hG no B
    have m := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (max b.natAbs c.natAbs : ℝ)) c3 2
    exact_mod_cast (show (max b.natAbs c.natAbs : ℝ)^2 ≤
      73728*(v.natAbs.gcd z.natAbs : ℝ)^10 by nlinarith only [m,h])
  have gb := general hn (by simpa using hg) hno (by
    simpa only [mul_one,mul_neg,←ax,←bw,Int.cast_neg] using scale cp.le hA)
  have ga := general (nonRadoThree_swap₁₂ hn) (by
    simpa only [Int.natAbs_neg,Nat.gcd_comm b.natAbs a.natAbs] using hg)
    (fun h => hno (avoidsThree_swap₁₂ h)) (by
      simpa only [mul_one,mul_neg,←ax,←bw,Int.cast_neg] using scale cp.le hB)
  have gc := general (nonRadoThree_swap₁₂ (nonRadoThree_swap₂₃ hn)) (by
    simpa only [Int.natAbs_neg,Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using hg)
    (fun h => hno (avoidsThree_swap₂₃ (avoidsThree_swap₁₂ h))) (by
      simpa only [mul_one,mul_neg,←ax,←bw,Int.cast_neg] using scale cp.le hC)
  simp only [Int.natAbs_neg] at ga gb
  unfold pairMinimum
  rcases le_total (a.natAbs.gcd c.natAbs) (b.natAbs.gcd c.natAbs) with h | h
  · rw [min_eq_left h]
    rcases le_total (a.natAbs.gcd b.natAbs) (a.natAbs.gcd c.natAbs) with hh | hh
    · simpa only [min_eq_left hh] using gc
    · simpa only [min_eq_right hh] using ga
  · rw [min_eq_right h]
    rcases le_total (a.natAbs.gcd b.natAbs) (b.natAbs.gcd c.natAbs) with hh | hh
    · simpa only [min_eq_left hh] using gc
    · simpa only [min_eq_right hh] using gb

private def condition (a b c : ℤ) : Prop :=
  (a.natAbs.gcd b.natAbs).gcd c.natAbs=1 ∧ pairMinimum a b c ≤ 10^24

private theorem primitive {a b c : ℤ} (hn : NonRadoThree a b c) (h : condition a b c) :
    AvoidsThree a b c 11 := by
  apply avoidsThree_of_ordered_condition (P := condition) _ _ _ _ hn h
  · rintro x y z ⟨hg,hs⟩
    exact ⟨by simpa only [Nat.gcd_comm y.natAbs x.natAbs] using hg,by
      simpa only [pairMinimum,Nat.gcd_comm,min_comm,min_left_comm,min_assoc] using hs⟩
  · rintro x y z ⟨hg,hs⟩
    exact ⟨by simpa only [Nat.gcd_comm,Nat.gcd_left_comm,Nat.gcd_assoc] using hg,by
      simpa only [pairMinimum,Nat.gcd_comm,min_comm,min_left_comm,min_assoc] using hs⟩
  · intro x y z H
    simpa only [condition,pairMinimum,Int.natAbs_neg] using H
  · rintro x y z hx hxy hz hN ⟨hg,hs⟩
    simp only [Int.natAbs_neg] at hg
    have hs' : pairMinimum x y z ≤ 10^24 := by simpa only [pairMinimum,Int.natAbs_neg] using hs
    by_contra hno
    have HH := (QuadraticAbc.cusp_bounds hx hxy hz hN hg hno).1
    have upper := (height_le hx hxy hz hN hg hno).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs' 10))
    have lower := Nat.pow_le_pow_left HH.le 2
    exact (by decide : ¬ (10^126:ℕ)^2 ≤ 73728*(10^24)^10) (lower.trans upper)

end PairGcdHeight
open PairGcdHeight

/-- Eleven colours suffice when one pair gcd is at most ten to the
twenty-fourth power times the gcd of all three coefficients. -/
theorem minColours_le_11_of_small_pair_gcd (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : ∃ i j : Fin 3, i ≠ j ∧ (a i).natAbs.gcd (a j).natAbs ≤
      10^24 * (((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs)) : minColours a ≤ 11 := by
  apply minColours_le_of_avoids
  apply avoidsColoring_of_avoidsThree
  have hN := nonRadoThree_of_not_radoCondition hn
  obtain ⟨hg,E,F,G,hgcd⟩ := natAbs_ediv_gcd_coprime hN.h₁ (a₂ := a 1) (a₃ := a 2)
  let g := ((a 0).natAbs.gcd (a 1).natAbs).gcd (a 2).natAbs
  let b := fun i => a i / (g:ℤ)
  have scale (i : Fin 3) : a i = (g:ℤ)*b i := by fin_cases i <;> assumption
  have hg0 : 0 < g := hg
  have hN' : NonRadoThree (b 0) (b 1) (b 2) := by
    apply nonRadoThree_of_scale (g := (g:ℤ))
    rwa [←scale 0,←scale 1,←scale 2]
  obtain ⟨i,j,hij,small⟩ := h
  have norm (k : Fin 3) : (a k).natAbs = g*(b k).natAbs := by
    rw [scale k,Int.natAbs_mul,Int.natAbs_natCast]
  change _ ≤ 10^24*g at small
  rw [norm i,norm j,Nat.gcd_mul_left,Nat.mul_comm (10^24) g] at small
  have sm := (Nat.mul_le_mul_left_iff hg0).mp small
  have sr : (b j).natAbs.gcd (b i).natAbs ≤ 10^24 := by rwa [Nat.gcd_comm]
  have least : pairMinimum (b 0) (b 1) (b 2) ≤ 10^24 := by
    unfold pairMinimum
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact (min_le_left ..).trans sm
      | exact (min_le_right ..).trans ((min_le_left ..).trans sm)
      | exact (min_le_right ..).trans ((min_le_right ..).trans sm)
      | exact (min_le_left ..).trans sr
      | exact (min_le_right ..).trans ((min_le_left ..).trans sr)
      | exact (min_le_right ..).trans ((min_le_right ..).trans sr)
  have C := primitive hN' ⟨hgcd,least⟩
  exact (congr (congr (congrArg (fun x y z => AvoidsThree x y z 11) E) F) G).mpr
    (avoidsThree_scale (Nat.cast_ne_zero.mpr hg0.ne') C)

end TruthMines.RadoBoundedness
