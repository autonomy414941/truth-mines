module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.TimeDependent

@[expose] public section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

theorem norm_sub_le_integral_of_hasDerivWithinAt {F D : ℝ → SpinOp d}
    (hF : ∀ u ∈ Icc a b, HasDerivWithinAt F (D u) (Icc a b) u)
    (hD : ContinuousOn D (Icc a b)) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖F t - F s‖ ≤ ∫ u in s..t, ‖D u‖ := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hFc : ContinuousOn F (Icc a b) := fun u hu => (hF u hu).continuousWithinAt
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := F) (f' := D) hst (hFc.mono hsub) (fun u hu => by
      have hu' : u ∈ Icc a b := ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩
      exact (hF u hu').hasDerivAt (Icc_mem_nhds (hs.1.trans_lt hu.1) (hu.2.trans_le ht.2)))
    ((hD.mono hsub).intervalIntegrable_of_Icc hst)
  rw [← hInt]
  exact intervalIntegral.norm_integral_le_integral_norm hst

private theorem eq_on_of_zero_derivative {F : ℝ → SpinOp d}
    (hF : ∀ u ∈ Icc a b, HasDerivWithinAt F (0 : SpinOp d) (Icc a b) u)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : F t = F s := by
  have hforward (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      F y = F x := by
    have h : ‖F y - F x‖ ≤ 0 := by
      simpa only [norm_zero, intervalIntegral.integral_zero] using
        norm_sub_le_integral_of_hasDerivWithinAt hF continuousOn_const hx hy hxy
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  rcases le_total s t with h | h
  · exact hforward s t hs ht h
  · exact (hforward t s ht hs h).symm

/-- Two physical propagators of the same nonautonomous generator agree on
the interval. This identifies the propagator used by a norm bound with a
propagator constructed on its smaller tensor factor. -/
theorem propagator_eq_of_same_generator {H : ℝ → SpinOp d}
    {U V : ℝ → ℝ → SpinOp d} (hU : IsMatrixPropagator H a b U)
    (hV : IsMatrixPropagator H a b V) (hHerm : ∀ u ∈ Icc a b, (H u).IsHermitian)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : U t s = V t s := by
  let F : ℝ → SpinOp d := fun u => star (U u s) * V u s
  have hF (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt F (0 : SpinOp d) (Icc a b) u := by
    have h := (star_propagator_derivative hU hu hs (hHerm u hu)).mul
      (hV.hasDerivWithinAt s hs u hu)
    have he : (Complex.I • (star (U u s) * H u)) * V u s +
        star (U u s) * ((-Complex.I) • (H u * V u s)) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul]
      simp only [neg_smul, mul_assoc, add_neg_cancel]
    rw [he] at h
    exact h
  have he : F t = 1 := by
    rw [eq_on_of_zero_derivative hF hs ht]
    simp only [F, hU.identity s hs, hV.identity s hs, star_one, mul_one]
  calc
    _ = U t s * F t := by rw [he, mul_one]
    _ = (U t s * star (U t s)) * V t s := by simp only [F, mul_assoc]
    _ = _ := by rw [Unitary.mul_star_self_of_mem (hU.unitary t ht s hs), one_mul]

/-- A fixed matrix commuting with each instantaneous generator commutes
with the actual nonautonomous propagator. -/
theorem propagator_commutes_of_generator_commutes {H : ℝ → SpinOp d}
    {U : ℝ → ℝ → SpinOp d} (hU : IsMatrixPropagator H a b U)
    (hHerm : ∀ u ∈ Icc a b, (H u).IsHermitian) (O : SpinOp d)
    (hComm : ∀ u ∈ Icc a b, Commute (H u) O)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : Commute (U t s) O := by
  let F : ℝ → SpinOp d := fun u => heisenberg U u s O
  have hF (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt F (0 : SpinOp d) (Icc a b) u := by
    have h := heisenberg_hasDerivWithinAt hU hu hs (hHerm u hu)
      (hasDerivWithinAt_const (x := u) (s := Icc a b) O)
    simpa only [F, (hComm u hu).lie_eq, heisenberg, mul_zero, zero_mul, smul_zero,
      add_zero] using h
  have hEq : star (U t s) * O * U t s = O := by
    have h := eq_on_of_zero_derivative hF hs ht
    simpa only [F, heisenberg, hU.identity s hs, star_one, one_mul, mul_one] using h
  show U t s * O = O * U t s
  calc
    _ = U t s * (star (U t s) * O * U t s) := by rw [hEq]
    _ = (U t s * star (U t s)) * O * U t s := by simp only [mul_assoc]
    _ = _ := by rw [Unitary.mul_star_self_of_mem (hU.unitary t ht s hs), one_mul]

/-- Conjugation by the relative propagation on two overlapping regions is
controlled by a time integral of its interaction-picture commutator. -/
theorem relative_conj_error_le {HP HQ : ℝ → SpinOp d} {P Q : ℝ → ℝ → SpinOp d}
    (hP : IsMatrixPropagator HP a b P) (hQ : IsMatrixPropagator HQ a b Q)
    (hPc : ContinuousOn HP (Icc a b)) (hQc : ContinuousOn HQ (Icc a b))
    (hHP : ∀ u ∈ Icc a b, (HP u).IsHermitian)
    (hHQ : ∀ u ∈ Icc a b, (HQ u).IsHermitian)
    (O : SpinOp d) {s r : ℝ} (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) (hsr : s ≤ r) :
    let W := P r s * star (Q r s)
    ‖W * O * star W - O‖ ≤
      ∫ u in s..r, ‖⁅heisenberg Q u r (HP u - HQ u), O⁆‖ := by
  let F : ℝ → SpinOp d := fun u => star (P u r) * Q u r
  let G : ℝ → SpinOp d := fun u => heisenberg Q u r (HP u - HQ u)
  let X : ℝ → SpinOp d := fun u => F u * O * star (F u)
  let DX : ℝ → SpinOp d := fun u => Complex.I • (F u * ⁅G u, O⁆ * star (F u))
  have hFu (u : ℝ) (hu : u ∈ Icc a b) : F u ∈ Matrix.unitaryGroup (SpinWord d) ℂ :=
    (Matrix.unitaryGroup (SpinWord d) ℂ).mul_mem
      (Unitary.star_mem (hP.unitary u hu r hr)) (hQ.unitary u hu r hr)
  have hF (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt F (Complex.I • (F u * G u)) (Icc a b) u := by
    have h := (star_propagator_derivative hP hu hr (hHP u hu)).mul
      (hQ.hasDerivWithinAt r hr u hu)
    have hFG : F u * G u = star (P u r) * (HP u - HQ u) * Q u r := by
      calc
        _ = star (P u r) * (Q u r * star (Q u r)) * (HP u - HQ u) * Q u r := by
          simp only [F, G, heisenberg, mul_assoc]
        _ = _ := by rw [Unitary.mul_star_self_of_mem (hQ.unitary u hu r hr), mul_one]
    have hD :
        (Complex.I • (star (P u r) * HP u)) * Q u r +
          star (P u r) * ((-Complex.I) • (HQ u * Q u r)) =
          Complex.I • (F u * G u) := by
      rw [hFG, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, smul_sub]
      simp only [neg_smul, sub_eq_add_neg, mul_assoc]
    rw [hD] at h
    exact h
  have hX (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt X (DX u) (Icc a b) u := by
    have hGH : (G u).IsHermitian := heisenberg_isHermitian Q u r ((hHP u hu).sub (hHQ u hu))
    have hstar : star (Complex.I • (F u * G u)) =
        (-Complex.I) • (G u * star (F u)) := by
      rw [star_smul, star_mul, show star (G u) = G u from hGH]
      simp
    have hFstar := (hF u hu).star
    rw [hstar] at hFstar
    have h := ((hF u hu).mul_const O).mul hFstar
    have hD :
        ((Complex.I • (F u * G u)) * O) * star (F u) +
          (F u * O) * ((-Complex.I) • (G u * star (F u))) = DX u := by
      dsimp only [DX, Ring.lie_def]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, smul_sub]
      simp only [neg_smul, sub_eq_add_neg, mul_assoc]
    rw [hD] at h
    exact h
  have hFc : ContinuousOn F (Icc a b) := fun u hu => (hF u hu).continuousWithinAt
  have hQr : ContinuousOn (fun u => Q u r) (Icc a b) :=
    fun u hu => (hQ.hasDerivWithinAt r hr u hu).continuousWithinAt
  have hGc : ContinuousOn G (Icc a b) :=
    ((hQr.star.mul (hPc.sub hQc)).mul hQr)
  have hBc : ContinuousOn (fun u => ⁅G u, O⁆) (Icc a b) :=
    (hGc.mul continuousOn_const).sub (continuousOn_const.mul hGc)
  have hDXc : ContinuousOn DX (Icc a b) := by
    have hi : ContinuousOn (fun _ : ℝ => Complex.I) (Icc a b) := continuousOn_const
    exact hi.smul ((hFc.mul hBc).mul hFc.star)
  have hInt : (∫ u in s..r, ‖DX u‖) = ∫ u in s..r, ‖⁅G u, O⁆‖ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hsr]
    intro u hu
    dsimp only [DX]
    rw [norm_smul, Complex.norm_I, one_mul,
      norm_reverse_unitary_conjugate (hFu u (Icc_subset_Icc hs.1 hr.2 hu))]
  have h := norm_sub_le_integral_of_hasDerivWithinAt hX hDXc hs hr hsr
  rw [hInt, norm_sub_rev] at h
  have hFr : F r = 1 := by simp only [F, hP.identity r hr, hQ.identity r hr, star_one, mul_one]
  have hFs : F s = P r s * star (Q r s) := by
    simp only [F, hP.reverse_eq_star hr hs, hQ.reverse_eq_star hr hs, star_star]
  simpa only [X, hFs, hFr, star_one, one_mul, mul_one, G] using h

/-- Differentiate the three factors and remove the full physical propagation.
The operator-norm comparison is the integral of the actual generator defect. -/
theorem overlap_evolution_error_le
    {HP HQ HR HS : ℝ → SpinOp d} {P Q R S : ℝ → ℝ → SpinOp d}
    (hP : IsMatrixPropagator HP a b P) (hQ : IsMatrixPropagator HQ a b Q)
    (hR : IsMatrixPropagator HR a b R) (hS : IsMatrixPropagator HS a b S)
    (hPc : ContinuousOn HP (Icc a b)) (hQc : ContinuousOn HQ (Icc a b))
    (hRc : ContinuousOn HR (Icc a b)) (hSc : ContinuousOn HS (Icc a b))
    (hHQ : ∀ u ∈ Icc a b, (HQ u).IsHermitian) (hHS : ∀ u ∈ Icc a b, (HS u).IsHermitian)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    let W : ℝ → SpinOp d := fun u => P u s * star (Q u s)
    ‖W t * R t s - S t s‖ ≤
      ∫ u in s..t, ‖HS u - (HP u + W u * (HR u - HQ u) * star (W u))‖ := by
  let W : ℝ → SpinOp d := fun u => P u s * star (Q u s)
  let V : ℝ → SpinOp d := fun u => W u * R u s
  let K : ℝ → SpinOp d := fun u => HP u + W u * (HR u - HQ u) * star (W u)
  let F : ℝ → SpinOp d := fun u => star (S u s) * V u
  let E : ℝ → SpinOp d := fun u => HS u - K u
  let D : ℝ → SpinOp d := fun u => Complex.I • (star (S u s) * E u * V u)
  have hWu (u : ℝ) (hu : u ∈ Icc a b) : W u ∈ Matrix.unitaryGroup (SpinWord d) ℂ :=
    (Matrix.unitaryGroup (SpinWord d) ℂ).mul_mem
      (hP.unitary u hu s hs) (Unitary.star_mem (hQ.unitary u hu s hs))
  have hVu (u : ℝ) (hu : u ∈ Icc a b) : V u ∈ Matrix.unitaryGroup (SpinWord d) ℂ :=
    (Matrix.unitaryGroup (SpinWord d) ℂ).mul_mem (hWu u hu) (hR.unitary u hu s hs)
  have hV (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt V ((-Complex.I) • (K u * V u)) (Icc a b) u := by
    have hx := ((hP.hasDerivWithinAt s hs u hu).mul
      (star_propagator_derivative hQ hu hs (hHQ u hu))).mul (hR.hasDerivWithinAt s hs u hu)
    have hKV : K u * V u = HP u * V u + W u * HR u * R u s - W u * HQ u * R u s := by
      calc
        _ = HP u * V u + W u * (HR u - HQ u) * (star (W u) * W u) * R u s := by
          simp only [K, V, add_mul, mul_assoc]
        _ = _ := by
          rw [Unitary.star_mul_self_of_mem (hWu u hu), mul_one, mul_sub, sub_mul]
          abel
    have he :
        (((-Complex.I) • (HP u * P u s)) * star (Q u s) +
          P u s * (Complex.I • (star (Q u s) * HQ u))) * R u s +
          (P u s * star (Q u s)) * ((-Complex.I) • (HR u * R u s)) =
          (-Complex.I) • (K u * V u) := by
      rw [hKV, add_mul, smul_sub, smul_add]
      simp only [W, V, Matrix.smul_mul, Matrix.mul_smul]
      simp only [neg_smul, sub_eq_add_neg, neg_neg, mul_assoc]
      abel
    simp only [Pi.mul_apply] at hx
    rw [he] at hx
    exact hx
  have hF (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt F (D u) (Icc a b) u := by
    have hx := (star_propagator_derivative hS hu hs (hHS u hu)).mul (hV u hu)
    have he : (Complex.I • (star (S u s) * HS u)) * V u +
        star (S u s) * ((-Complex.I) • (K u * V u)) = D u := by
      dsimp only [D, E]
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, smul_sub]
      simp only [neg_smul, sub_eq_add_neg, mul_assoc]
    rw [he] at hx
    exact hx
  have hPs : ContinuousOn (fun u => P u s) (Icc a b) :=
    fun u hu => (hP.hasDerivWithinAt s hs u hu).continuousWithinAt
  have hQs : ContinuousOn (fun u => Q u s) (Icc a b) :=
    fun u hu => (hQ.hasDerivWithinAt s hs u hu).continuousWithinAt
  have hSs : ContinuousOn (fun u => S u s) (Icc a b) :=
    fun u hu => (hS.hasDerivWithinAt s hs u hu).continuousWithinAt
  have hWc : ContinuousOn W (Icc a b) := hPs.mul hQs.star
  have hVc : ContinuousOn V (Icc a b) := fun u hu => (hV u hu).continuousWithinAt
  have hKc : ContinuousOn K (Icc a b) := hPc.add ((hWc.mul (hRc.sub hQc)).mul hWc.star)
  have hDc : ContinuousOn D (Icc a b) := by
    have hi : ContinuousOn (fun _ : ℝ => Complex.I) (Icc a b) := continuousOn_const
    exact hi.smul ((hSs.star.mul (hSc.sub hKc)).mul hVc)
  have hNorm (u : ℝ) (hu : u ∈ Icc a b) : ‖D u‖ = ‖E u‖ := by
    let U : unitary (SpinOp d) := ⟨S u s, hS.unitary u hu s hs⟩
    let U' : unitary (SpinOp d) := ⟨V u, hVu u hu⟩
    change ‖Complex.I • ((↑(star U) : SpinOp d) * E u * (↑U' : SpinOp d))‖ = ‖E u‖
    rw [norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
  have hInt : (∫ u in s..t, ‖D u‖) = ∫ u in s..t, ‖E u‖ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    exact fun u hu => hNorm u (Icc_subset_Icc hs.1 ht.2 hu)
  have hFs : F s = 1 := by
    simp only [F, V, W, hS.identity s hs, hR.identity s hs, hP.identity s hs, hQ.identity s hs,
      star_one, mul_one]
  have hErr : ‖F t - F s‖ = ‖V t - S t s‖ := by
    let U : unitary (SpinOp d) := ⟨S t s, hS.unitary t ht s hs⟩
    have ht' : (↑(star U) : SpinOp d) * S t s = 1 :=
      Unitary.star_mul_self_of_mem (hS.unitary t ht s hs)
    calc
      _ = ‖(↑(star U) : SpinOp d) * (V t - S t s)‖ := by
        rw [mul_sub, ht', hFs]
        rfl
      _ = _ := CStarRing.norm_coe_unitary_mul (star U) _
  have h := norm_sub_le_integral_of_hasDerivWithinAt hF hDc hs ht hst
  rw [hInt, hErr] at h
  exact h

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.OverlapDecomposition
