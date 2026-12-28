module

public import TruthMines.Results.RadoBoundedness.CoefficientHeight
public import TruthMines.Results.RadoBoundedness.CoprimePairPolynomial

/-! # Archimedean estimate for a coprime pair of coefficients -/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

private theorem pair_swap {s u v w : ℝ} (h : pairArchIneq s u v w) :
    pairArchIneq s u w v := by
  simpa only [pairArchIneq, add_right_comm u v w, mul_comm (u + v) (u + w), mul_comm |v| |w|]
    using h

private theorem perm_two {v w a b : ℝ} (h : [v,w].Perm [a,b]) :
    (v = a ∧ w = b) ∨ (v = b ∧ w = a) := by
  have hv := h.mem_iff.mp (show v ∈ [v,w] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  have hs := h.sum_eq
  simp only [List.sum_cons, List.sum_nil, add_zero] at hs
  rcases hv with hv | hv
  · exact Or.inl ⟨hv, by linarith⟩
  · exact Or.inr ⟨hv, by linarith⟩

private theorem select_pair {a b c s u v w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hperm : [u,v,w].Perm [a,b,-c]) (hmax : |u| ≤ max |v| |w|)
    (hA : pairArchIneq s a b (-c)) (hB : b ≤ max a c → pairArchIneq s b a (-c))
    (hC : c ≤ max a b → pairArchIneq s (-c) a b) : pairArchIneq s u v w := by
  have hu := hperm.mem_iff.mp (show u ∈ [u,v,w] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with hu | hu | hu
  · subst u
    rcases perm_two hperm.cons_inv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hA
    · exact pair_swap hA
  · subst u
    have h := hperm.trans (List.Perm.swap _ _ _)
    rcases perm_two h.cons_inv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hB (by simpa [abs_of_pos ha, abs_of_pos hb, abs_of_pos hc] using hmax)
    · apply pair_swap
      exact hB (by simpa [abs_of_pos ha, abs_of_pos hb, abs_of_pos hc, max_comm] using hmax)
  · subst u
    have h' : [a,b,-c].Perm [-c,a,b] := by
      exact (List.Perm.cons a (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    rcases perm_two (hperm.trans h').cons_inv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hC (by simpa [abs_of_pos ha, abs_of_pos hb, abs_of_pos hc] using hmax)
    · apply pair_swap
      exact hC (by simpa [abs_of_pos ha, abs_of_pos hb, abs_of_pos hc, max_comm] using hmax)

private theorem sqrt_scaled {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    c * Real.sqrt (a / c) = Real.sqrt (a * c) := by
  calc
    _ = Real.sqrt ((c * Real.sqrt (a / c)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ = _ := by
      congr 1
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp

private theorem sqrt_ratio_lt_one {a c : ℝ} (hc : 0 < c) (h : a < c) :
    Real.sqrt (a / c) < 1 := by
  apply (Real.sqrt_lt' zero_lt_one).mpr
  simpa using (div_lt_one hc).mpr h

/-- Under the logarithmic coordinate cap, any distinguished coefficient whose absolute
value is at most one of the other two satisfies the homogeneous pair-product bound. -/
theorem coprime_pair_arch_bound {a b c u v w : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hac : a ≠ c) (hbc : b ≠ c) (hcap : c < archWeightCap a c + archWeightCap b c)
    (hperm : [u,v,w].Perm [a,b,-c]) (hmax : |u| ≤ max |v| |w|) :
    (min a c)^2 * |(u+v)*(u+w)|^3 * |u+v+w|^5 ≤ 61 * |u|^3 * (|v| * |w|)^5 := by
  have hb := ha.trans_le hab
  change pairArchIneq (min a c) u v w
  rcases lt_or_gt_of_ne hac with hac | hca
  · rw [min_eq_left hac.le]
    let x := Real.sqrt (a / c)
    have hx : x < 1 := sqrt_ratio_lt_one hc hac
    have hx2 : x^2 = a / c := Real.sq_sqrt (by positivity)
    rcases lt_or_gt_of_ne hbc with hbc | hcb
    · let y := Real.sqrt (b / c)
      have hy : y < 1 := sqrt_ratio_lt_one hc hbc
      have hxy : x ≤ y := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab hc.le)
      have hy2 : y ^ 2 = b / c := Real.sq_sqrt (by positivity)
      simp only [archWeightCap, ite_eq_left hac, ite_eq_left hbc, ← sqrt_scaled ha hc, ← sqrt_scaled hb hc] at hcap
      have hr : 0 < x + y - 1 := by
        have hh : c * 1 < c * (x + y) := by simpa only [mul_one, mul_add, x, y] using hcap
        linarith [(mul_lt_mul_iff_right₀ hc).mp hh]
      have h := coprime_pair_projective_I (1-y) (y-x) (x+y-1) (by linarith) (by linarith) hr
      dsimp only at h
      have hD : 2*(1-y)+(y-x)+(x+y-1) = 1 := by ring
      have hX : 1-y+(x+y-1) = x := by ring
      have hY : 1-y+(y-x)+(x+y-1) = y := by ring
      simp only [hD, hX, hY, one_pow] at h
      have h1 := pairArchIneq_scale hc.le h.1
      have h2 := pairArchIneq_scale hc.le h.2
      have hxmul : c * x^2 = a := by rw [hx2]; field_simp
      have hymul : c * y^2 = b := by rw [hy2]; field_simp
      simp only [hxmul, hymul, mul_neg, mul_one] at h1 h2
      apply select_pair ha hb hc hperm hmax h1 (fun _ => h2)
      intro hbad
      rw [max_eq_right hab] at hbad
      linarith
    · let y := c / b
      have hy : y < 1 := (div_lt_one hb).mpr hcb
      have hyb : b*y=c := by dsimp only [y]; field_simp
      have hcy : c*y=c^2/b := by dsimp only [y]; ring
      simp only [archWeightCap, ite_eq_left hac, ite_eq_right hcb.not_gt, ← sqrt_scaled ha hc, ← hcy] at hcap
      have hr : 0 < x + y - 1 := by
        have hh : c * 1 < c * (x + y) := by simpa only [mul_one, mul_add, x] using hcap
        linarith [(mul_lt_mul_iff_right₀ hc).mp hh]
      have h := coprime_pair_projective_II (1-x) (1-y) (x+y-1) (by linarith) (by linarith) hr
      dsimp only at h
      have hD : (1-x)+(1-y)+(x+y-1) = 1 := by ring
      have hX : (1-y)+(x+y-1) = x := by ring
      have hY : (1-x)+(x+y-1) = y := by ring
      simp only [hD, hX, hY, one_pow, one_mul] at h
      have hs : b * (x ^ 2 * y) = a := by rw [hx2, mul_left_comm, hyb]; field_simp
      have h1 := pairArchIneq_scale hb.le h.1
      have h2 := pairArchIneq_scale hb.le h.2
      simp only [hs, hyb, mul_neg, mul_one] at h1 h2
      apply select_pair ha hb hc hperm hmax h1 _ (fun _ => h2)
      intro hbad
      rw [max_eq_right hac.le] at hbad
      linarith
  · rw [min_eq_right hca.le]
    let x := c / a
    let y := c / b
    have hx : x < 1 := (div_lt_one ha).mpr hca
    have hxy : y ≤ x := div_le_div_of_nonneg_left hc.le ha hab
    have hcx : c*x=c^2/a := by dsimp only [x]; ring
    have hcy : c*y=c^2/b := by dsimp only [y]; ring
    simp only [archWeightCap, ite_eq_right hca.not_gt, ite_eq_right (hca.trans_le hab).not_gt, ← hcx, ← hcy] at hcap
    have hr : 0 < x + y - 1 := by
      have hh : c * 1 < c * (x + y) := by simpa only [mul_one, mul_add] using hcap
      linarith [(mul_lt_mul_iff_right₀ hc).mp hh]
    have h := coprime_pair_projective_III (1-x) (x-y) (x+y-1) (by linarith) (by linarith) hr
    dsimp only at h
    have hD : 2*(1-x)+(x-y)+(x+y-1) = 1 := by ring
    have hX : (1-x)+(x-y)+(x+y-1) = x := by ring
    have hY : (1-x)+(x+y-1) = y := by ring
    simp only [hD, hX, hY, one_mul] at h
    let t := a*b/c
    have ht : 0 < t := by dsimp only [t]; positivity
    have htY : t*y=a := by dsimp only [t,y]; field_simp
    have htX : t*x=b := by dsimp only [t,x]; field_simp
    have htXY : t*(x*y)=c := by dsimp only [t,x,y]; field_simp
    have h1 := pairArchIneq_scale ht.le h.1
    have h2 := pairArchIneq_scale ht.le h.2
    simp only [htX, htY, htXY, mul_neg] at h1 h2
    apply select_pair ha hb hc hperm hmax h1 _ (fun _ => h2)
    intro hbad
    rw [max_eq_left hca.le] at hbad
    exact hab.antisymm hbad ▸ h1

end TruthMines.RadoBoundedness
