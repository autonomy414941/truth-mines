import TruthMines.RadoBoundedness.ArchimedeanColoring

/-!
# Two logarithmic scales in eleven colours

For coarse and fine bucket indices `j` and `i`, choose the unique integer in
`[j,j+2]` congruent to `i` modulo three, and reduce it modulo eleven.
Coarse buckets at distance three through eight have disjoint palettes. At
distances up to eight, a common colour lifts to the same integer in both
palettes, so it also forces equality of the fine indices modulo three.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness

private def liftBucket (j i : ℤ) : ℤ := j + (i - j) % 3

private noncomputable def twoScaleEleven (R S : ℝ) (n : ℕ) : Fin 11 :=
  ⟨((liftBucket (logBucket R n) (logBucket S n)) % 11).toNat, by omega⟩

private lemma close_buckets {R S : ℝ} {x z : ℕ}
    (hcol : twoScaleEleven R S x = twoScaleEleven R S z)
    (hlo : logBucket R z ≤ logBucket R x) (hhi : logBucket R x ≤ logBucket R z + 8) :
    logBucket R x ≤ logBucket R z + 2 ∧ logBucket S x % 3 = logBucket S z % 3 := by
  have h := congrArg Fin.val hcol
  change (liftBucket (logBucket R x) (logBucket S x) % 11).toNat =
    (liftBucket (logBucket R z) (logBucket S z) % 11).toNat at h
  unfold liftBucket at h
  omega

private lemma floor_log_power_mul {R : ℝ} (hR : 1 < R) (k : ℕ) {z : ℕ} (hz : 0 < z) :
    ⌊Real.logb R (R ^ k * (z : ℝ))⌋ = (k : ℤ) + logBucket R z := by
  have hR0 : 0 < R := by linarith
  have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
  rw [Real.logb_mul (pow_ne_zero _ hR0.ne') hz0.ne', Real.logb_pow,
    Real.logb_self_eq_one hR, mul_one, Int.floor_natCast_add]
  rfl

private lemma bucket_upper {R : ℝ} (hR : 1 < R) (k : ℕ) {x z : ℕ} (hx : 0 < x) (hz : 0 < z)
    (h : (x : ℝ) ≤ R ^ k * (z : ℝ)) : logBucket R x ≤ (k : ℤ) + logBucket R z := by
  rw [← floor_log_power_mul hR k hz]
  exact Int.floor_mono (Real.logb_le_logb_of_le hR (by exact_mod_cast hx) h)

private lemma bucket_lower {R : ℝ} (hR : 1 < R) (k : ℕ) {x z : ℕ} (hz : 0 < z)
    (h : R ^ k * (z : ℝ) ≤ (x : ℝ)) : (k : ℤ) + logBucket R z ≤ logBucket R x := by
  have hR0 : 0 < R := by linarith
  rw [← floor_log_power_mul hR k hz]
  exact Int.floor_mono (Real.logb_le_logb_of_le hR (by positivity) h)

/-- For `ax + by = cz`, take the coarse scale `R` for `x/z` and the fine scale
`S` for `y/z`. The two forbidden intervals are `[R³,R⁸]` and `[S,S²]`. -/
theorem avoidsThree_eleven_of_two_scales {a b c : ℤ} (ha : 0 < a) (hb : 0 < b)
    {R S : ℝ} (hR : 1 < R) (hS : 1 < S) (hscale : S ^ 2 ≤ R ^ 8)
    (hA : (c : ℝ) ≤ a * R ^ 8) (hB : (c : ℝ) ≤ b * S ^ 2)
    (hsum : (a : ℝ) * R ^ 3 + b * S ≤ c) : AvoidsThree a b (-c) 11 := by
  refine ⟨twoScaleEleven R S, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have heq' : (a : ℝ) * x + b * y = c * z := by
    exact_mod_cast (show a * (x : ℤ) + b * (y : ℤ) = c * (z : ℤ) by linarith)
  have hcx : (x : ℝ) ≤ R ^ 8 * z := by
    apply (mul_le_mul_iff_right₀ ha').mp
    rw [← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right hA hz'.le, mul_pos hb' hy']
  have hcy : (y : ℝ) ≤ S ^ 2 * z := by
    apply (mul_le_mul_iff_right₀ hb').mp
    rw [← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right hB hz'.le, mul_pos ha' hx']
  have hxsmall : (x : ℝ) < R ^ 3 * z := by
    by_contra! h
    have hlo := bucket_lower hR 3 hz h
    have hhi := bucket_upper hR 8 hx hz hcx
    have hnear := (close_buckets (hxy.trans hyz) (by omega) (by omega)).1
    omega
  have hysmall : (y : ℝ) < S * z := by
    by_contra! h
    have hle : (z : ℝ) ≤ y := by nlinarith
    have hlo := bucket_lower hR 0 hz (by simpa using hle)
    have hupper := hcy.trans (mul_le_mul_of_nonneg_right hscale hz'.le)
    have hhi := bucket_upper hR 8 hy hz hupper
    have hres := (close_buckets hyz (by omega) (by omega)).2
    have hslo := bucket_lower hS 1 hz (by simpa using h)
    have hshi := bucket_upper hS 2 hy hz hcy
    omega
  have hlt := add_lt_add (mul_lt_mul_of_pos_left hxsmall ha')
    (mul_lt_mul_of_pos_left hysmall hb')
  rw [← mul_assoc, ← mul_assoc, ← add_mul] at hlt
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hsum hz'.le)) (heq' ▸ hlt)

/-- With `0 < a ≤ b < c`, eleven colours suffice if
`a (c/a)^(3/8) + b √(c/b) ≤ c`, or equivalently
`(a/c)^(5/8) + (b/c)^(1/2) ≤ 1`. -/
theorem minColours_le_eleven_of_two_scales {a b c : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b < c)
    (hsum : (a : ℝ) * (((c : ℝ) / a) ^ (3 / 8 : ℝ)) +
      b * Real.sqrt ((c : ℝ) / b) ≤ c) : minColours ![a, b, -c] ≤ 11 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hb' : (0 : ℝ) < b := ha'.trans_le hab'
  have hc' : (0 : ℝ) < c := hb'.trans hbc'
  let R := ((c : ℝ) / a) ^ (1 / 8 : ℝ)
  let S := Real.sqrt ((c : ℝ) / b)
  have hR : 1 < R := Real.one_lt_rpow ((one_lt_div ha').mpr (hab'.trans_lt hbc')) (by norm_num)
  have hS : 1 < S := (Real.lt_sqrt (by norm_num)).mpr (by
    simpa using (one_lt_div hb').mpr hbc')
  have hR8 : R ^ 8 = (c : ℝ) / a := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hc'.le ha'.le)]
    norm_num
  have hR3 : R ^ 3 = ((c : ℝ) / a) ^ (3 / 8 : ℝ) := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hc'.le ha'.le)]
    norm_num
  have hS2 : S ^ 2 = (c : ℝ) / b := Real.sq_sqrt (div_nonneg hc'.le hb'.le)
  apply minColours_le_of_avoids
  apply (avoidsColoring_iff_avoidsThree a b (-c) 11).mpr
  apply avoidsThree_eleven_of_two_scales ha (ha.trans_le hab) hR hS
  · rw [hR8, hS2]
    exact div_le_div_of_nonneg_left hc'.le ha' hab'
  · rw [hR8, mul_div_cancel₀ _ ha'.ne']
  · rw [hS2, mul_div_cancel₀ _ hb'.ne']
  · rwa [hR3]

private lemma fine_interval {R S : ℝ} (hR : 1 < R) (hS : 1 < S)
    {x z : ℕ} (hx : 0 < x) (hz : 0 < z)
    (hcol : twoScaleEleven R S x = twoScaleEleven R S z)
    (hlo : S * (z : ℝ) ≤ x) (hhi : (x : ℝ) ≤ S ^ 2 * z)
    (hcoarse : (x : ℝ) ≤ R ^ 8 * z) : False := by
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hle : (z : ℝ) ≤ x := by nlinarith
  have h0 := bucket_lower hR 0 hz (by simpa using hle)
  have h8 := bucket_upper hR 8 hx hz hcoarse
  have hres := (close_buckets hcol (by omega) (by omega)).2
  have h1 := bucket_lower hS 1 hz (by simpa using hlo)
  have h2 := bucket_upper hS 2 hx hz hhi
  omega

private lemma mixed_scales {a b c : ℤ} {A R S : ℝ} (hc : 0 < c) (hA0 : 0 < A)
    (hA : A * c = a) (hB : R ^ 3 * c = b) (hR : 1 < R) (hS : 1 < S)
    (hpair : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → A*x + R^3*y = z →
      R^8*y < z →
      (S*z ≤ x ∧ x ≤ S^2*z ∧ x ≤ R^8*z) ∨ (S*x ≤ z ∧ z ≤ S^2*x ∧ z ≤ R^8*x)) :
    AvoidsThree a b (-c) 11 := by
  refine ⟨twoScaleEleven R S, fun x y z hx hy hz hxy hyz heq => ?_⟩
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have he : (a : ℝ)*x + b*y = c*z := by
    exact_mod_cast (show a*(x : ℤ) + b*(y : ℤ) = c*z by linarith)
  have eqn : A*x + R^3*y = z := by
    apply (mul_left_cancel₀ hc'.ne')
    rw [← hA, ← hB] at he
    linear_combination he
  have hlarge : R^3*(y : ℝ) ≤ z := by linarith [mul_pos hA0 hx']
  have h8 : R^8*(y : ℝ) < z := by
    by_contra! h
    have hlo := bucket_lower hR 3 hy hlarge
    have hhi := bucket_upper hR 8 hz hy h
    have hnear := (close_buckets hyz.symm (by omega) (by omega)).1
    omega
  rcases hpair x y z hx' hy' hz' eqn h8 with h | h
  · exact fine_interval hR hS hx hz (hxy.trans hyz) h.1 h.2.1 h.2.2
  · exact fine_interval hR hS hz hx (hxy.trans hyz).symm h.1 h.2.1 h.2.2

/-- For near-cancelling coefficients and a large positive third coefficient,
an eleven-colour obstruction forces the relative gap below twice
the five-thirds power of the ratio of the cancelling coefficient to the largest. -/
theorem avoidsThree_eleven_of_mixed_gap {a b c : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hab : a ≤ b) (hnear : c ≤ 2*a) (hfar : 2*c ≤ b)
    (hgap : 8 * (max a c)^3 * c^5 ≤ |a-c|^3 * b^5) :
    AvoidsThree a b (-c) 11 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hb' : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
  let A := (a : ℝ) / c
  let R := ((b : ℝ) / c) ^ (1/3 : ℝ)
  have hA : A * c = a := div_mul_cancel₀ _ hc'.ne'
  have hA0 : 0 < A := div_pos ha' hc'
  have hR : 1 < R := Real.one_lt_rpow ((one_lt_div hc').mpr (by exact_mod_cast (show c < b by omega)))
    (by norm_num)
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hR3 : R^3 = (b : ℝ) / c := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hb'.le hc'.le)]
    norm_num
  have hB : R^3 * c = b := hR3 ▸ div_mul_cancel₀ _ hc'.ne'
  have hgapR : ((2 * max (a : ℝ) c)^3 * c^5) ≤
      (|(a : ℝ)-c| * R^5)^3 * c^5 := by
    have hg : (8:ℝ) * (max (a : ℝ) c)^3 * c^5 ≤ |(a:ℝ)-c|^3 * b^5 := by
      exact_mod_cast hgap
    calc
      _ = (8:ℝ) * (max (a : ℝ) c)^3 * c^5 := by ring
      _ ≤ _ := hg
      _ = _ := by rw [← hB]; ring
  have hgap' : 2 * max (a:ℝ) c ≤ |(a:ℝ)-c| * R^5 := by
    exact le_of_not_gt fun h =>
      (not_lt_of_ge ((mul_le_mul_iff_left₀ (show 0 < (c:ℝ)^5 by positivity)).mp hgapR))
        (pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0))
  have hbase : 2 ≤ R^3 := by
    apply (mul_le_mul_iff_left₀ hc').mp
    rw [hB]
    exact_mod_cast hfar
  have hpow (m n : ℕ) (hmn : m ≤ n) : R^m ≤ R^n := pow_le_pow_right₀ hR.le hmn
  have hneq : (a : ℝ) ≠ c := by
    intro e
    rw [e, sub_self, abs_zero, zero_mul, max_self] at hgap'
    linarith
  rcases lt_or_gt_of_ne hneq with h | h
  · let S := (1+A)/(2*A)
    have hlt : A < 1 := (div_lt_one hc').mpr h
    have hS : 1 < S := (one_lt_div (by positivity)).mpr (by linarith)
    have hAS : A*S = (1+A)/2 := by dsimp only [S]; field_simp
    have hAS2 : 1 ≤ A*S^2 := by
      dsimp only [S]
      field_simp
      nlinarith [sq_nonneg (1-A), mul_nonneg hA0.le (sq_nonneg (1-A))]
    have hnear' : 1 ≤ 2*A := (mul_le_mul_iff_left₀ hc').mp (by
      rw [mul_assoc, hA, one_mul]
      exact_mod_cast hnear)
    have hsmall : 2 ≤ (1-A)*R^5 := by
      rw [max_eq_right h.le, abs_of_nonpos (sub_nonpos.mpr h.le)] at hgap'
      apply (mul_le_mul_iff_left₀ hc').mp
      linear_combination hgap' + R^5*hA
    apply mixed_scales hc hA0 hA hB hR hS
    intro x y z hx hy hz he h8
    left
    have he' := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ R^3*y by positivity)
    have he'' := mul_le_mul_of_nonneg_left h8.le (sub_nonneg.mpr hlt.le)
    have hres : 2*(R^3*y) ≤ (1-A)*z := by nlinarith only [he',he'']
    refine ⟨(mul_le_mul_iff_right₀ hA0).mp ?_, (mul_le_mul_iff_right₀ hA0).mp ?_, ?_⟩
    · nlinarith only [he,hres,congrArg (fun r : ℝ => r*z) hAS]
    · nlinarith only [he, mul_le_mul_of_nonneg_right hAS2 hz.le, show 0 < R^3*y by positivity]
    · have h2x := mul_le_mul_of_nonneg_right hnear' hx.le
      have h2z := mul_le_mul_of_nonneg_right (hbase.trans (hpow 3 8 (by decide))) hz.le
      nlinarith only [he,h2x,h2z,show 0 < R^3*y by positivity]
  · have hS : 1 < A := (one_lt_div hc').mpr h
    have hsmall : A ≤ (A-1)*R^5 := by
      rw [max_eq_left h.le, abs_of_nonneg (sub_nonneg.mpr h.le)] at hgap'
      apply (mul_le_mul_iff_left₀ hc').mp
      linear_combination hgap' + (1-R^5)*hA + ha'.le
    have hleB : A ≤ R^3 := by
      rw [hR3]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hab) hc'.le
    have hS2 : A^2 ≤ R^8 := calc
      A^2 ≤ (R^3)^2 := by gcongr
      _ = R^6 := by ring
      _ ≤ _ := hpow 6 8 (by decide)
    apply mixed_scales hc hA0 hA hB hR hS
    intro x y z hx hy hz he h8
    right
    have h1 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ R^3*y by positivity)
    have h2 := mul_le_mul_of_nonneg_left h8.le (sub_nonneg.mpr hS.le)
    have h3 : A*(R^3*y) ≤ (A-1)*z := by nlinarith only [h1,h2]
    have h4 : z ≤ A^2*x := by linear_combination h3 - A*he
    exact ⟨by linarith [show 0 < R^3*y by positivity], h4,
      h4.trans (mul_le_mul_of_nonneg_right hS2 hx.le)⟩

/-- When the positive coefficient `a` is small, the remaining two coefficients
must nearly cancel. The eighth power removes the fractional exponent from the bound. -/
theorem small_source_gap_of_not_avoids_eleven {a b c : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hs : 16*a ≤ c) (hlo : c ≤ 4*b) (hhi : b ≤ 2*c)
    (hno : ¬ AvoidsThree a b (-c) 11) :
    |(b:ℝ)-c|^8 ≤ 4^8*(a:ℝ)^5*c^3 := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  let A := (a:ℝ)/c
  let B := (b:ℝ)/c
  let R := ((c:ℝ)/a) ^ (1/8:ℝ)
  have hA : A*c = a := div_mul_cancel₀ _ hc'.ne'
  have hB : B*c = b := div_mul_cancel₀ _ hc'.ne'
  have hA0 : 0 < A := div_pos ha' hc'
  have hB0 : 0 < B := div_pos hb' hc'
  have hR : 1 < R := Real.one_lt_rpow ((one_lt_div ha').mpr (by exact_mod_cast (show a<c by omega))) (by norm_num)
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hR8 : R^8 = (c:ℝ)/a := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hc'.le ha'.le)]
    norm_num
  have hAR : A*R^8 = 1 := by rw [hR8]; dsimp only [A]; field_simp
  have h16 : 16 ≤ R^8 := by rw [hR8]; exact (le_div_iff₀ ha').mpr (by exact_mod_cast hs)
  have hblo : 1 ≤ 4*B := (mul_le_mul_iff_left₀ hc').mp (by rw [mul_assoc,hB,one_mul]; exact_mod_cast hlo)
  have hbhi : B ≤ 2 := (div_le_iff₀ hc').mpr (by exact_mod_cast hhi)
  by_contra! hbad
  have hwide : 4*(c:ℝ) < |(b:ℝ)-c| *R^5 := by
    by_contra! h
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ |(b:ℝ)-c| *R^5) h 8
    have hr : R^8*(a:ℝ) = c := hR8 ▸ div_mul_cancel₀ _ ha'.ne'
    have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ (a:ℝ)^5 by positivity)
    apply hbad.not_ge
    apply (mul_le_mul_iff_left₀ (show 0 < (c:ℝ)^5 by positivity)).mp
    calc
      |(b:ℝ)-c|^8*c^5 = (|(b:ℝ)-c| *R^5)^8*(a:ℝ)^5 := by rw [← hr]; ring
      _ ≤ _ := hh
      _ = _ := by ring
  have hscaled : 4 < |B-1| *R^5 := by
    apply (mul_lt_mul_iff_left₀ hc').mp
    calc
      4*(c:ℝ) < |(b:ℝ)-c| *R^5 := hwide
      _ = |(B-1)*c| *R^5 := by rw [sub_mul,one_mul,hB]
      _ = _ := by rw [abs_mul,abs_of_pos hc']; ring
  have hneq : B ≠ 1 := by rintro he; norm_num [he] at hscaled
  have witness (S : ℝ) (hS : 1 < S) (hband : ∀ y z : ℝ, 0 < y → 0 < z →
      B*y < z → R^5*(z-B*y) < z →
      (S*z ≤ y ∧ y ≤ S^2*z ∧ y ≤ R^8*z) ∨ (S*y ≤ z ∧ z ≤ S^2*y ∧ z ≤ R^8*y)) : False := by
    apply hno
    refine ⟨twoScaleEleven R S, fun x y z hx hy hz hxy hyz heq => ?_⟩
    have hx' : (0:ℝ)<x := by exact_mod_cast hx
    have hy' : (0:ℝ)<y := by exact_mod_cast hy
    have hz' : (0:ℝ)<z := by exact_mod_cast hz
    have he : (a:ℝ)*x+b*y=c*z := by exact_mod_cast (show a*(x:ℤ)+b*(y:ℤ)=c*z by linarith)
    have eqn : A*x+B*y=z := by
      apply mul_left_cancel₀ hc'.ne'
      rw [←hA,←hB] at he
      linear_combination he
    have hxhi : (x:ℝ) ≤ R^8*z := by
      apply (mul_le_mul_iff_right₀ hA0).mp
      nlinarith only [eqn,congrArg (fun r:ℝ => r*z) hAR,mul_pos hB0 hy']
    have hxlo : (x:ℝ) < R^3*z := by
      by_contra! h
      have h1 := bucket_lower hR 3 hz h
      have h2 := bucket_upper hR 8 hx hz hxhi
      have h3 := (close_buckets (hxy.trans hyz) (by omega) (by omega)).1
      omega
    have hres : R^5*(z-B*y) < z := by
      have hstep := mul_lt_mul_of_pos_left hxlo (show 0 < A*R^5 by positivity)
      nlinarith only [hstep,congrArg (fun r:ℝ => R^5*r) eqn,congrArg (fun r:ℝ => r*z) hAR]
    rcases hband y z hy' hz' (by linarith [mul_pos hA0 hx']) hres with h|h
    · exact fine_interval hR hS hy hz hyz h.1 h.2.1 h.2.2
    · exact fine_interval hR hS hz hy hyz.symm h.1 h.2.1 h.2.2
  rcases lt_or_gt_of_ne hneq with h|h
  · let S := (1+B)/(2*B)
    have hS : 1 < S := (one_lt_div (by positivity)).mpr (by linarith)
    have hBS : B*S=(1+B)/2 := by dsimp only [S]; field_simp
    have hBS2 : 1 ≤ B*S^2 := by
      dsimp only [S]
      field_simp
      nlinarith [mul_nonneg hB0.le (sq_nonneg (1-B))]
    rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hscaled
    apply witness S hS
    intro y z hy hz hby hr
    left
    have h1 := mul_le_mul_of_nonneg_right hscaled.le (sub_nonneg.mpr hby.le)
    have h2 := mul_le_mul_of_nonneg_left hr.le (sub_nonneg.mpr h.le)
    have hres : 2*(z-B*y) ≤ (1-B)*z := by nlinarith only [h1,h2,hby]
    refine ⟨(mul_le_mul_iff_right₀ hB0).mp ?_,(mul_le_mul_iff_right₀ hB0).mp ?_,?_⟩
    · nlinarith only [hres,congrArg (fun r:ℝ=>r*z) hBS]
    · nlinarith only [hby,mul_le_mul_of_nonneg_right hBS2 hz.le]
    · nlinarith only [hby,mul_le_mul_of_nonneg_right hblo hy.le,mul_le_mul_of_nonneg_right h16 hz.le,hz]
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at hscaled
    apply witness B h
    intro y z hy hz hby hr
    right
    have h1 := mul_le_mul_of_nonneg_right hscaled.le (sub_nonneg.mpr hby.le)
    have h2 := mul_le_mul_of_nonneg_left hr.le (sub_nonneg.mpr h.le)
    have h3 := mul_le_mul_of_nonneg_right hbhi (sub_nonneg.mpr hby.le)
    have hres : z ≤ B^2*y := by nlinarith only [h1,h2,h3,hby]
    have h4 : B^2 ≤ R^8 := (pow_le_pow_left₀ hB0.le hbhi 2).trans (by nlinarith only [h16])
    exact ⟨hby.le,hres,hres.trans (mul_le_mul_of_nonneg_right h4 hy.le)⟩


private lemma coarse_forbidden {R S : ℝ} (hR : 1 < R)
    {x z : ℕ} (hz : 0 < z) (hx : 0 < x)
    (hcol : twoScaleEleven R S x = twoScaleEleven R S z)
    (hlo : R^3*(z:ℝ) ≤ x) (hhi : (x:ℝ) ≤ R^8*z) : False := by
  have h₁ := bucket_lower hR 3 hz hlo
  have h₂ := bucket_upper hR 8 hx hz hhi
  have := (close_buckets hcol (by omega) (by omega)).1
  omega

/-- Either end of the coarse forbidden interval may be assigned to the first
coefficient. The second coefficient likewise admits both orientations. -/
theorem two_scale_cap_sum {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hno : ¬ AvoidsThree a b (-c) 11) {R S : ℝ} (hR : 1 < R) (hS : 1 < S)
    (hscale : S^2 ≤ R^8)
    (hA : (a:ℝ)*R^8 = c ∨ a = (c:ℝ)*R^3)
    (hB : (b:ℝ)*S^2 = c ∨ b = (c:ℝ)*S) : 1 < 1/R^5 + 1/S := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hRp : 0 < R := zero_lt_one.trans hR
  have hSp : 0 < S := zero_lt_one.trans hS
  by_contra! h
  apply hno
  refine ⟨twoScaleEleven R S, fun x y z hx hy hz hxy hyz eqn => ?_⟩
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  have he : (a:ℝ)*x + b*y = c*z := by
    exact_mod_cast (show a*(x:ℤ)+b*(y:ℤ)=c*(z:ℤ) by linarith)
  have hxz := hxy.trans hyz
  have hax : (a:ℝ)*x < c*z := by linarith [mul_pos hb' hy']
  have hby : (b:ℝ)*y < c*z := by linarith [mul_pos ha' hx']
  have h₁ : (a:ℝ)*x < (c*z:ℝ)/R^5 := by
    apply (lt_div_iff₀ (pow_pos hRp 5)).mpr
    rcases hA with h | h
    · have upper : (x:ℝ) < R^8*z := by
        apply (mul_lt_mul_iff_right₀ ha').mp
        rwa [← mul_assoc,h]
      have near : (x:ℝ) < R^3*z := lt_of_not_ge fun lower =>
        coarse_forbidden hR hz hx hxz lower upper.le
      calc
        _ < (a:ℝ)*(R^3*z)*R^5 := by gcongr
        _ = ((a:ℝ)*R^8)*z := by ring
        _ = _ := by rw [h]
    · have lower : R^3*(x:ℝ) < z := by
        apply (mul_lt_mul_iff_right₀ hc').mp
        rwa [← mul_assoc, ← h]
      have far : R^8*(x:ℝ) < z := lt_of_not_ge fun upper =>
        coarse_forbidden hR hx hz hxz.symm lower.le upper
      calc
        _ = (c:ℝ)*(R^8*x) := by rw [h]; ring
        _ < _ := mul_lt_mul_of_pos_left far hc'
  have h₂ : (b:ℝ)*y < (c*z:ℝ)/S := by
    apply (lt_div_iff₀ hSp).mpr
    rcases hB with h | h
    · have upper : (y:ℝ) < S^2*z := by
        apply (mul_lt_mul_iff_right₀ hb').mp
        rwa [← mul_assoc,h]
      have near : (y:ℝ) < S*z := lt_of_not_ge fun lower =>
        fine_interval hR hS hy hz hyz lower upper.le
          (upper.le.trans (mul_le_mul_of_nonneg_right hscale hz'.le))
      calc
        _ < (b:ℝ)*(S*z)*S := by gcongr
        _ = ((b:ℝ)*S^2)*z := by ring
        _ = _ := by rw [h]
    · have lower : S*(y:ℝ) < z := by
        apply (mul_lt_mul_iff_right₀ hc').mp
        rwa [← mul_assoc, ← h]
      have far : S^2*(y:ℝ) < z := lt_of_not_ge fun upper =>
        fine_interval hR hS hz hy hyz.symm lower.le upper
          (upper.trans (mul_le_mul_of_nonneg_right hscale hy'.le))
      calc
        _ = (c:ℝ)*(S^2*y) := by rw [h]; ring
        _ < _ := mul_lt_mul_of_pos_left far hc'
  have sum := add_lt_add h₁ h₂
  rw [he] at sum
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg hc'.le hz'.le)
  linarith [show (c*z:ℝ)*(1/R^5+1/S) = c*z/R^5+c*z/S by ring]

end TruthMines.RadoBoundedness
