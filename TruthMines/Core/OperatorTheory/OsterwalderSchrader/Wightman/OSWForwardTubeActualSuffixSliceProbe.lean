module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeSuffixDirectionProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeBoundarySupportProbe

@[expose] public section

noncomputable section
open Set Complex MeasureTheory Filter
open scoped Topology SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWActualTemporalBoundary OSWForwardTubeBoundarySupport OSWForwardTubeSuffixDirection

namespace OSWForwardTubeActualSuffixSlice

/-- The scalar kernel on one physical suffix translation is the actual
one-gap slice of the original product half-plane. The other gaps stay
at their independent cutoffs and their actual spatial separations. -/
theorem suffixTime_has_halfplane {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (j : Fin k) (Y : Tuples (k+1)) (e : Fin k→ℝ)
    (he : ∀ i,0<e i) {r : ℝ} (hr : 0<r) :
    ∃ (J : ℂ→ℂ) (A : ℝ) (q : ℕ), 0≤A ∧
      DifferentiableOn ℂ J {w | 0<w.re} ∧
      (∀ w, r*e j≤w.re → ‖J w‖≤A*(1+‖w‖)^q) ∧
      ∀ t : ℝ,J (((r*e j:ℝ):ℂ)-I*(t:ℂ)) =
        K.eval k (fun i => (e i:ℂ)-I*timeGaps (Y+(t/r) • suffixTime j) i)
          (spaceGaps (Y+(t/r) • suffixTime j)) := by
  let a (i : Fin k) := (e i:ℂ)-I*timeGaps Y i
  let L (w : ℂ) := (r⁻¹:ℝ) • w-I*timeGaps Y j
  let Q (w : ℂ) := Function.update a j (L w)
  let J (w : ℂ) := K.eval k (Q w) (spaceGaps Y)
  have hLa : ∀ w : ℂ,(L w).re=r⁻¹*w.re := by
    intro w
    simp [L, timeGaps, Complex.sub_re,Complex.mul_re]
  have hia (i : Fin k) : (a i).re=e i := by
    simp [a,timeGaps,Complex.sub_re,Complex.mul_re]
  have hPos (w : ℂ) (hw : 0<w.re) : Q w∈positiveProductTube k := by
    intro i
    by_cases hi : i=j
    · subst i
      rw [show Q w j=L w by simp [Q],hLa]
      positivity
    · rw [show Q w i=a i by simp [Q,hi],hia]
      exact he i
  have hQdiff : Differentiable ℂ Q := by
    apply differentiable_pi.mpr
    intro i
    by_cases hi : i=j
    · subst i
      simp only [Q, Function.update_self]
      change Differentiable ℂ (fun w : ℂ => ((r⁻¹:ℝ):ℂ)*w-I*timeGaps Y j)
      fun_prop
    · simp only [Q,Function.update_of_ne hi]
      exact differentiable_const _
  have hJ : DifferentiableOn ℂ J {w | 0<w.re} :=
    (K.time_hol k (spaceGaps Y)).comp hQdiff.differentiableOn hPos
  obtain ⟨M,A₀,B,_,hA₀,_,hG⟩ := K.linear_tube_growth
  let C₀ := 1+∑ i, (‖a i‖+‖timeGaps Y j‖+r⁻¹)
  let C₁ := 1+∑ i, (e i)⁻¹
  have hC₀ : 0≤C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0≤C₁ := by
    dsimp [C₁]
    refine add_nonneg zero_le_one (Finset.sum_nonneg fun i _=>inv_nonneg.mpr (he i).le)
  let A := A₀*Real.exp (B*(k:ℝ)^2)*(((1+‖spaceGaps Y‖)*C₀*C₁)^(M*k))
  refine ⟨J,A,M*k,by dsimp [A]; positivity,hJ,?_,?_⟩
  · intro w hw
    have hw₀ : 0<w.re := (mul_pos hr (he j)).trans_le hw
    have hQi (i : Fin k) : e i≤(Q w i).re := by
      by_cases hi : i=j
      · subst i
        rw [show Q w j=L w by simp [Q],hLa]
        have H := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hr.le)
        rw [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] at H
        exact H
      · rw [show Q w i=a i by simp [Q,hi],hia]
    have hInv : 1+∑ i, (Q w i).re⁻¹≤C₁ := by
      dsimp [C₁]
      exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => inv_anti₀ (he i) (hQi i))
    have hnorm (i : Fin k) : ‖Q w i‖ ≤ (‖a i‖+‖timeGaps Y j‖+r⁻¹)*(1+‖w‖) := by
      have hR : 0≤r⁻¹ := inv_nonneg.mpr hr.le
      by_cases hi : i=j
      · subst i
        rw [show Q w j=L w by simp [Q],show L w=(r⁻¹:ℝ) • w-I*timeGaps Y j by rfl]
        apply (norm_sub_le _ _).trans
        rw [norm_smul,Real.norm_of_nonneg hR,norm_mul,Complex.norm_I,one_mul]
        nlinarith [norm_nonneg (a j),norm_nonneg w,norm_nonneg (timeGaps Y j)]
      · rw [show Q w i=a i by simp [Q,hi]]
        nlinarith [norm_nonneg (a i),norm_nonneg w,norm_nonneg (timeGaps Y j)]
    have hSum : 1+∑ i,‖Q w i‖≤C₀*(1+‖w‖) := by
      dsimp [C₀]
      rw [add_mul,one_mul,Finset.sum_mul]
      exact add_le_add (le_add_of_nonneg_right (norm_nonneg _)) (Finset.sum_le_sum fun i _=>hnorm i)
    have h0 : ((1+‖spaceGaps Y‖)*(1+∑ i,‖Q w i‖)*(1+∑ i,(Q w i).re⁻¹)) ≤
        ((1+‖spaceGaps Y‖)*C₀*C₁)*(1+‖w‖) := by
      calc
        _ ≤ (1+‖spaceGaps Y‖)*(C₀*(1+‖w‖))*C₁ := by
          have hi : 0≤1+∑ i,(Q w i).re⁻¹ := by
            exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => inv_nonneg.mpr ((he i).le.trans (hQi i)))
          gcongr
        _ = _ := by ring
    refine (hG k (Q w) (hPos w hw₀) (spaceGaps Y)).trans ?_
    have hx : 0≤(1+‖spaceGaps Y‖)*(1+∑ i,‖Q w i‖)*(1+∑ i,(Q w i).re⁻¹) := by
      have hi := add_nonneg zero_le_one
        (Finset.sum_nonneg fun i (_ : i∈Finset.univ) => inv_nonneg.mpr ((he i).le.trans (hQi i)))
      positivity
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h0 _) (by positivity)).trans_eq
    dsimp [A]; rw [mul_pow]; ring
  · intro t
    rw [suffixTime_change_spaceGaps,suffixTime_change_timeGaps]
    change K.eval k (Q (((r*e j:ℝ):ℂ)-I*(t:ℂ))) (spaceGaps Y)=_
    congr 1
    funext i
    by_cases hi : i=j
    · subst i
      simp only [Q,Function.update_self,L,Complex.real_smul]
      push_cast
      field_simp [hr.ne']
      ring
    · simp [Q,Function.update_of_ne hi,a]

end OSWForwardTubeActualSuffixSlice
