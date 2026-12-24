module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.DiskPoles
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Window

/-! # The actual ordinate-window partial fraction expansion on the right half-strip -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeromorphicOn Metric Set Filter Topology

private theorem separated_sum_le (S : Finset ℂ) (z : ℂ) (m : ℂ → ℕ)
    (hsep : ∀ w ∈ S, 1/4 ≤ ‖z-w‖) :
    ‖∑ w ∈ S, (m w : ℂ)/(z-w)‖ ≤ 4 * ∑ w ∈ S, (m w : ℝ) := by
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro w hw
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by linarith [hsep w hw] : 0 < ‖z-w‖)).2
  nlinarith [mul_le_mul_of_nonneg_left (hsep w hw) (Nat.cast_nonneg (m w) : 0 ≤ (m w:ℝ))]

private theorem separated_sum_difference (S T : Finset ℂ) (z : ℂ) (m : ℂ → ℕ)
    (hST : ∀ w ∈ S \ T, 1/4 ≤ ‖z-w‖) (hTS : ∀ w ∈ T \ S, 1/4 ≤ ‖z-w‖) :
    ‖(∑ w ∈ S, (m w:ℂ)/(z-w)) - ∑ w ∈ T, (m w:ℂ)/(z-w)‖ ≤
      4 * ((∑ w ∈ S, (m w:ℝ)) + ∑ w ∈ T, (m w:ℝ)) := by
  classical
  let a (w : ℂ) := (m w:ℂ)/(z-w)
  have heq : (∑ w ∈ S,a w) - ∑ w ∈ T,a w = (∑ w ∈ S \ T,a w) - ∑ w ∈ T \ S,a w := by
    have hs := Finset.sum_inter_add_sum_sdiff S T a
    have ht := Finset.sum_inter_add_sum_sdiff T S a
    rw [Finset.inter_comm T S] at ht
    linear_combination hs.symm - ht.symm
  change ‖(∑ w ∈ S,a w) - ∑ w ∈ T,a w‖ ≤ _
  rw [heq]
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s:=S) (t:=T))
    (fun w _ _ => Nat.cast_nonneg (m w) : ∀ w ∈ S, w ∉ S \ T → (0:ℝ) ≤ m w)
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s:=T) (t:=S))
    (fun w _ _ => Nat.cast_nonneg (m w) : ∀ w ∈ T, w ∉ T \ S → (0:ℝ) ≤ m w)
  exact (norm_sub_le _ _).trans ((add_le_add (separated_sum_le _ _ _ hST)
    (separated_sum_le _ _ _ hTS)).trans (by linarith))

/-- All actual zeros of the pole-removed character function in the fixed disc used by
the quantitative local logarithmic derivative estimate. No primitivity is needed. -/
noncomputable def dirichletRightDiskZeros {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (t : ℝ) : Finset ℂ :=
  zerosInClosedDisc (poleFreeLFunction χ) (dirichletZeroCenter t) (7/4)

/-- Conductor-uniform analytic remainder on the right-hand disc, including multiplicity
mass. The same remainder controls all derivatives at points with a fixed interior margin. -/
theorem poleFree_disc_analytic_remainder_right {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (t : ℝ) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R (ball (dirichletZeroCenter t) (7/4)) ∧
      (∀ z, ‖z-dirichletZeroCenter t‖ ≤ 3/2 →
        ‖R z‖ ≤ 224*(dirichletWindowLog N t +
          (∑ w ∈ dirichletRightDiskZeros χ t,
            (analyticOrderNatAt (poleFreeLFunction χ) w:ℝ))*Real.log 14)) ∧
      (∀ z ∈ ball (dirichletZeroCenter t) (7/4), poleFreeLFunction χ z ≠ 0 →
        logDeriv (poleFreeLFunction χ) z = R z +
          ∑ w ∈ dirichletRightDiskZeros χ t,
            (analyticOrderNatAt (poleFreeLFunction χ) w:ℂ)/(z-w)) ∧
      (∑ w ∈ dirichletRightDiskZeros χ t,
        (analyticOrderNatAt (poleFreeLFunction χ) w:ℝ)) ≤
          dirichletWindowLog N t/Real.log (30/29) := by
  classical
  let d := Real.log (30/29 : ℝ)
  let c := dirichletZeroCenter t
  let f := poleFreeLFunction χ
  let S := dirichletRightDiskZeros χ t
  let m := analyticOrderNatAt f
  let B := dirichletWindowLog N t
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (dirichletWindowLog_one_le N t)
  have hc : f c ≠ 0 := poleFreeLFunction_ne_zero_of_one_le_re χ (by simp [c])
  have hs (w) : w ∈ S ↔ w ∈ closedBall c (7/4) ∧ f w = 0 :=
    mem_zerosInClosedDisc (differentiable_poleFreeLFunction χ) hc
  have houter (w) (hw : w ∈ sphere c (15/8)) : ‖f w‖ ≤ Real.exp B * ‖f c‖ := by
    have hG := dirichlet_jensen_disc_growth χ t (le_of_eq (mem_sphere_iff_norm.mp hw))
    have hH := half_le_norm_poleFreeLFunction χ (dirichletZeroCenter_re t)
    have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
    change _ ≤ Real.exp (Real.log (48*N*(|t|+5)^2))*‖poleFreeLFunction χ (dirichletZeroCenter t)‖
    rw [Real.exp_log (by positivity)]
    exact hG.trans (by nlinarith [mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 48*(N:ℝ)*(|t|+5)^2)])
  obtain ⟨R,hRa,hRb,hReq⟩ := exists_logDeriv_disk_remainder
    (differentiable_poleFreeLFunction χ) hb hc S hs houter
  have hSm : (∑ w ∈ S, (m w:ℝ)) ≤ B/d := by
    have hi := sum_analyticOrderNat_le_disc (differentiable_poleFreeLFunction χ) c (29/16) S
      (fun w hw => closedBall_subset_closedBall (by norm_num : (7/4:ℝ) ≤ 29/16) ((hs w).1 hw).1)
    exact (by exact_mod_cast hi : (∑ w ∈ S, (m w:ℝ)) ≤ ((∑ᶠ w, divisor f (closedBall c (29/16)) w : ℤ):ℝ))
      |>.trans (dirichlet_jensen_local_mass χ t)
  exact ⟨R,hRa,hRb,hReq,hSm⟩

/-- The quantitative disc expansion and divisor-mass bound before replacing the disc by an
ordinate window. This holds for all characters, including imprimitive ones. -/
theorem poleFree_disc_fraction_right {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (s : ℂ) (hσ : 1/2 ≤ s.re) (hσ' : s.re ≤ 2) (hfs : poleFreeLFunction χ s ≠ 0) :
    ‖logDeriv (poleFreeLFunction χ) s -
        ∑ w ∈ dirichletRightDiskZeros χ s.im,
          (analyticOrderNatAt (poleFreeLFunction χ) w : ℂ)/(s-w)‖ ≤
      224*(dirichletWindowLog N s.im +
        (∑ w ∈ dirichletRightDiskZeros χ s.im,
          (analyticOrderNatAt (poleFreeLFunction χ) w:ℝ))*Real.log 14) ∧
    (∑ w ∈ dirichletRightDiskZeros χ s.im,
      (analyticOrderNatAt (poleFreeLFunction χ) w:ℝ)) ≤
      dirichletWindowLog N s.im/Real.log (30/29) := by
  obtain ⟨R,_,hR,heq,hmass⟩ := poleFree_disc_analytic_remainder_right χ s.im
  have hsc : ‖s-dirichletZeroCenter s.im‖ ≤ 3/2 := by
    have he : s-dirichletZeroCenter s.im = ((s.re-2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [dirichletZeroCenter]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    linarith
  refine ⟨?_,hmass⟩
  rw [heq s (mem_ball_iff_norm.mpr (by linarith)) hfs,add_sub_cancel_right]
  exact hR s hsc

/-- Normalized right-half expansion, valid even at low heights, because the principal pole has
been removed. The local sum still uses the zeros of the ordinary L-function. -/
theorem poleFree_local_fraction_right :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}, IsPrimitive χ →
      ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → poleFreeLFunction χ s ≠ 0 →
        ‖logDeriv (poleFreeLFunction χ) s - dirichletLocalPoleSum χ s‖ ≤
          C * Real.log ((N : ℝ) * (|s.im|+2)) := by
  classical
  let d := Real.log (30/29 : ℝ)
  have hd : 0 < d := Real.log_pos (by norm_num)
  let A := 224 * (1 + Real.log 14 / d) + 12/d
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨12*A,by positivity,?_⟩
  intro N _ χ hχ s hσ hσ' hfs
  let t := s.im
  let c := dirichletZeroCenter t
  let f := poleFreeLFunction χ
  let S := dirichletRightDiskZeros χ t
  let T := dirichletZeroWindow χ t
  let m := analyticOrderNatAt f
  let B := dirichletWindowLog N t
  have hc : f c ≠ 0 := poleFreeLFunction_ne_zero_of_one_le_re χ (by simp [c])
  have hs (w) : w ∈ S ↔ w ∈ closedBall c (7/4) ∧ f w = 0 :=
    mem_zerosInClosedDisc (differentiable_poleFreeLFunction χ) hc
  have hsc : ‖s-c‖ ≤ 3/2 := by
    have he : s-c = ((s.re-2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c,t]
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]; linarith
  obtain ⟨hloc,hSm⟩ := poleFree_disc_fraction_right χ s hσ hσ' hfs
  change (∑ w ∈ S, (m w:ℝ)) ≤ B/d at hSm
  have hTm := dirichlet_local_zero_count_explicit hχ t T (fun w hw => by
    obtain ⟨h0,h1,ht,_⟩ := mem_dirichletZeroWindow.mp hw; exact ⟨h0,h1,ht.le⟩)
  change (∑ w ∈ T, (m w:ℝ)) ≤ 2*(B/d) at hTm
  have hST (w) (hw : w ∈ S \ T) : 1/4 ≤ ‖s-w‖ := by
    obtain ⟨hwS,hwT⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hball,hzero⟩ := (hs w).1 hwS
    have hr := (Complex.abs_re_le_norm (w-c)).trans (mem_closedBall_iff_norm.mp hball)
    simp only [c,sub_re,dirichletZeroCenter_re,abs_le] at hr
    have h0 : 0 < w.re := by linarith [hr.1]
    have h1 : w.re < 1 := lt_of_not_ge (fun h => (poleFreeLFunction_ne_zero_of_one_le_re χ h) hzero)
    have hgap : 1 ≤ |w.im - t| := le_of_not_gt (fun h => hwT (mem_dirichletZeroWindow.mpr
      ⟨h0,h1,h,(poleFree_eq_zero_iff_strip χ h1).mp hzero⟩))
    have hnorm := Complex.abs_im_le_norm (s-w)
    rw [sub_im,abs_sub_comm] at hnorm; dsimp [t] at hgap; linarith
  have hTS (w) (hw : w ∈ T \ S) : 1/4 ≤ ‖s-w‖ := by
    obtain ⟨hwT,hwS⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨_,h1,_,hz⟩ := mem_dirichletZeroWindow.mp hwT
    have hball : w ∉ closedBall c (7/4) := fun h => hwS ((hs w).2
      ⟨h,(poleFree_eq_zero_iff_strip χ h1).mpr hz⟩)
    rw [mem_closedBall_iff_norm,not_le] at hball
    linarith [norm_sub_le_norm_sub_add_norm_sub w s c, norm_sub_rev w s]
  have hswap := separated_sum_difference S T s m hST hTS
  have hlocalSum : dirichletLocalPoleSum χ s = ∑ w ∈ T, (m w:ℂ)/(s-w) := by
    apply Finset.sum_congr rfl; intro w hw
    obtain ⟨h0,h1,_,_⟩ := mem_dirichletZeroWindow.mp hw
    rw [dirichletNontrivialZeroOrder_eq_poleFree χ h0 h1]
  rw [hlocalSum]
  have htri := norm_sub_le_norm_sub_add_norm_sub (logDeriv f s)
    (∑ w ∈ S,(m w:ℂ)/(s-w)) (∑ w ∈ T,(m w:ℂ)/(s-w))
  change ‖logDeriv f s - ∑ w ∈ S,(m w:ℂ)/(s-w)‖ ≤ 224*(B+(∑ w ∈ S,(m w:ℝ))*Real.log 14) at hloc
  calc _ ≤ A * B := by
          apply htri.trans ((add_le_add hloc hswap).trans ?_)
          calc _ ≤ 224*(B+(B/d)*Real.log 14) + 4*(B/d+2*(B/d)) := by gcongr
            _ = _ := by dsimp [A]; ring
    _ ≤ A * (12 * Real.log ((N : ℝ)*(|s.im|+2))) := by
          gcongr; exact dirichletWindowLog_le_log t
    _ = _ := by ring

end TruthMines.Core.NumberTheory.Analytic
