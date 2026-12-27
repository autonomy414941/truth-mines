-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.Statement
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! Geometry of the actual real quartic chamber. These elementary arithmetic
facts do not identify the numerical trigonometric expression with a distribution character. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial Complex
open scoped BigOperators Classical Polynomial ComplexConjugate

theorem steinbergCharPoly_four {R : Type*} [CommRing R] (y : Fin 3 → R) (c : R) :
    steinbergCharPoly 4 y c =
      X^4-C (y 0)*X^3+C (y 1)*X^2-C (y 2)*X+C c := by
  simp [steinbergCharPoly,Fin.sum_univ_three]
  ring

theorem quartic_monic {R : Type*} [CommRing R] [Nontrivial R] (y : Fin 3 → R) (c : R) :
    (steinbergCharPoly 4 y c).Monic := by
  rw [steinbergCharPoly_four,show X^4-C (y 0)*X^3+C (y 1)*X^2-C (y 2)*X+C c =
    X^4-(C (y 0)*X^3-C (y 1)*X^2+C (y 2)*X-C c) by ring]
  apply monic_X_pow_sub
  compute_degree; norm_num

theorem quartic_natDegree {R : Type*} [CommRing R] [Nontrivial R] (y : Fin 3 → R) (c : R) :
    (steinbergCharPoly 4 y c).natDegree = 4 := by
  rw [steinbergCharPoly_four]
  compute_degree <;> norm_num

/-- The real quadratic for a conjugate pair. -/
def conjugateQuadratic (z : ℂ) : ℝ[X] :=
  X^2-C (2*z.re)*X+C (Complex.normSq z)

theorem conjugateQuadratic_monic (z : ℂ) : (conjugateQuadratic z).Monic := by
  rw [conjugateQuadratic,show X^2-C (2*z.re)*X+C (Complex.normSq z) =
    X^2-(C (2*z.re)*X-C (Complex.normSq z)) by ring]
  apply monic_X_pow_sub
  compute_degree; norm_num

theorem conjugateQuadratic_natDegree (z : ℂ) : (conjugateQuadratic z).natDegree=2 := by
  unfold conjugateQuadratic
  compute_degree <;> norm_num

theorem conjugateQuadratic_factor (z : ℂ) :
    (conjugateQuadratic z).map Complex.ofRealHom = (X-C (conj z))*(X-C z) := by
  have hsum : conj z + z = ((2*z.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  have hprod : conj z*z = (Complex.normSq z : ℂ) := by
    rw [mul_comm]
    exact Complex.mul_conj z
  simp only [conjugateQuadratic,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
  change X^2-C ((2*z.re:ℝ):ℂ)*X+C (Complex.normSq z:ℂ) = _
  rw [←hsum,←hprod,C_add,C_mul]
  ring

theorem quartic_vieta_factor (z w : ℂ) :
    steinbergCharPoly 4 (totallyComplexQuarticVieta z w) (Complex.normSq z*Complex.normSq w) =
      conjugateQuadratic z*conjugateQuadratic w := by
  rw [steinbergCharPoly_four]
  simp [totallyComplexQuarticVieta,conjugateQuadratic,C_add,C_mul]
  simp only [C_ofNat]
  ring

/-- Exact discriminant polynomial factorization. -/
theorem quartic_vieta_discriminant (z w : ℂ) :
    quarticDiscReal (totallyComplexQuarticVieta z w) (Complex.normSq z*Complex.normSq w) =
      16*z.im^2*w.im^2*
        (((z.re-w.re)^2+(z.im-w.im)^2)*((z.re-w.re)^2+(z.im+w.im)^2))^2 := by
  simp [quarticDiscReal,totallyComplexQuarticVieta,Complex.normSq_apply]
  ring

theorem quartic_positive_discriminant {y : Fin 3 → ℝ} (hy : y ∈ totallyComplexQuarticChamber) :
    0 < quarticDiscReal y 1 := by
  obtain ⟨z,w,hz,hw,hn,hdet,rfl⟩ := hy
  rw [← hdet,quartic_vieta_discriminant]
  have hdiff : 0 < (z.re-w.re)^2+(z.im-w.im)^2 := by
    by_contra! h
    have hr : z.re=w.re := by nlinarith [sq_nonneg (z.re-w.re),sq_nonneg (z.im-w.im)]
    have hi : z.im=w.im := by nlinarith [sq_nonneg (z.re-w.re),sq_nonneg (z.im-w.im)]
    exact hn (Complex.ext hr hi)
  have hsum : 0 < (z.re-w.re)^2+(z.im+w.im)^2 := by positivity
  positivity

theorem quartic_chamber_nonempty : totallyComplexQuarticChamber.Nonempty := by
  refine ⟨totallyComplexQuarticVieta ⟨0,1/2⟩ ⟨0,2⟩,⟨⟨0,1/2⟩,⟨0,2⟩,?_,?_,?_,?_,rfl⟩⟩
  · norm_num
  · norm_num
  · intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  · norm_num [Complex.normSq_apply]

theorem quartic_eval_positive {y : Fin 3 → ℝ} (hy : y ∈ totallyComplexQuarticChamber)
    (x : ℝ) : 0 < (steinbergCharPoly 4 y 1).eval x := by
  obtain ⟨z,w,hz,hw,_,hdet,rfl⟩ := hy
  rw [← hdet,quartic_vieta_factor,eval_mul]
  have hq (v : ℂ) (hv : 0<v.im) : 0 < (conjugateQuadratic v).eval x := by
    have h : (conjugateQuadratic v).eval x=(x-v.re)^2+v.im^2 := by
      simp [conjugateQuadratic,Complex.normSq_apply]
      ring
    rw [h]
    positivity
  exact mul_pos (hq z hz) (hq w hw)

/-- Two distinct nonreal upper-half-plane roots determine the exact quartic and
the unit-determinant Vieta coordinates. -/
theorem quartic_chamber_of_two_roots {y : Fin 3 → ℝ} {z w : ℂ}
    (hz : 0<z.im) (hw : 0<w.im) (hzw : z≠w)
    (hrz : (steinbergCharPoly 4 y 1).aeval z=0)
    (hrw : (steinbergCharPoly 4 y 1).aeval w=0) : y ∈ totallyComplexQuarticChamber := by
  let P := steinbergCharPoly 4 y (1:ℝ)
  let Q := conjugateQuadratic z*conjugateQuadratic w
  have hzd : conjugateQuadratic z ∣ P := by
    simpa [P,conjugateQuadratic,Complex.normSq_eq_norm_sq] using
      P.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hrz hz.ne'
  have hwd : conjugateQuadratic w ∣ P := by
    simpa [P,conjugateQuadratic,Complex.normSq_eq_norm_sq] using
      P.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hrw hw.ne'
  have hn₁ : conj z≠w := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hn₂ : z≠conj w := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hn₃ : conj z≠conj w := by
    intro h
    apply hzw
    simpa using congrArg conj h
  have hc (a b : ℂ) (h : a≠b) : IsCoprime (X-C a) (X-C b) :=
    isCoprime_X_sub_C_of_isUnit_sub (.mk0 _ (sub_ne_zero.mpr h))
  have hdmap : Q.map Complex.ofRealHom ∣ P.map Complex.ofRealHom := by
    rw [Polynomial.map_mul,conjugateQuadratic_factor,conjugateQuadratic_factor]
    apply IsCoprime.mul_dvd
    · exact ((hc _ _ hn₃).mul_right (hc _ _ hn₁)).mul_left
        ((hc _ _ hn₂).mul_right (hc _ _ hzw))
    · simpa only [conjugateQuadratic_factor] using map_dvd Complex.ofRealHom hzd
    · simpa only [conjugateQuadratic_factor] using map_dvd Complex.ofRealHom hwd
  have hQm : Q.Monic := (conjugateQuadratic_monic z).mul (conjugateQuadratic_monic w)
  have hQdeg : Q.natDegree=4 := by
    dsimp [Q]
    rw [(conjugateQuadratic_monic z).natDegree_mul (conjugateQuadratic_monic w),
      conjugateQuadratic_natDegree,conjugateQuadratic_natDegree]
  have hQ : P=Q := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    apply eq_of_monic_of_dvd_of_natDegree_le (hQm.map _) ((quartic_monic y 1).map _) hdmap
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective,natDegree_map_eq_of_injective Complex.ofReal_injective,
      hQdeg,show P.natDegree=4 from quartic_natDegree y 1]
  have hP : steinbergCharPoly 4 y 1 =
      steinbergCharPoly 4 (totallyComplexQuarticVieta z w)
        (Complex.normSq z*Complex.normSq w) := hQ.trans (quartic_vieta_factor z w).symm
  have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) hP
  have hdet : Complex.normSq z*Complex.normSq w=1 := by
    simpa [steinbergCharPoly_four,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_one] using h0.symm
  refine ⟨z,w,hz,hw,hzw,hdet,?_⟩
  funext i
  fin_cases i
  · have h := congrArg (fun p : ℝ[X] => p.coeff 3) hP
    simpa [steinbergCharPoly_four,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_one] using h
  · have h := congrArg (fun p : ℝ[X] => p.coeff 2) hP
    simpa [steinbergCharPoly_four,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_one] using h
  · have h := congrArg (fun p : ℝ[X] => p.coeff 1) hP
    simpa [steinbergCharPoly_four,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_one] using h

/-- At each point of the chamber, the two chosen upper-half-plane roots are roots of the quartic. -/
theorem quartic_chamber_roots (z w : ℂ) (hdet : Complex.normSq z*Complex.normSq w=1) :
    (steinbergCharPoly 4 (totallyComplexQuarticVieta z w) 1).aeval z=0 ∧
      (steinbergCharPoly 4 (totallyComplexQuarticVieta z w) 1).aeval w=0 := by
  rw [← hdet,quartic_vieta_factor]
  have hQ (u : ℂ) : (conjugateQuadratic u).aeval u=0 := by
    rw [← eval_map_algebraMap,show algebraMap ℝ ℂ = Complex.ofRealHom from rfl,
      conjugateQuadratic_factor]
    simp [eval_mul]
  exact ⟨by rw [map_mul,hQ,zero_mul],by rw [map_mul,hQ,mul_zero]⟩

/-- The chamber is open in the full coefficient space, by the continuity of both distinct
upper-half-plane roots. -/
theorem quartic_chamber_open : IsOpen totallyComplexQuarticChamber := by
  rw [Metric.isOpen_iff]
  intro y hy
  obtain ⟨z,w,hz,hw,hzw,hdet,rfl⟩ := hy
  let y := totallyComplexQuarticVieta z w
  let P := steinbergCharPoly 4 y (1:ℝ)
  let δ := min (min z.im w.im) (‖z-w‖/3)
  have hδ : 0<δ := lt_min (lt_min hz hw) (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzw)) (by norm_num))
  let B := max (max ‖z‖ 1) (max ‖w‖ 1)+1
  have hB : 0<B := by dsimp [B]; positivity
  let ε := (δ/B)^4/5
  have hε : 0<ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro y' hy'
  let Q := steinbergCharPoly 4 y' (1:ℝ)
  have hc (i : Fin 3) : ‖y' i-y i‖ < ε :=
    (norm_le_pi_norm (y'-y) i).trans_lt (by simpa [Metric.mem_ball,dist_eq_norm,y] using hy')
  have hcoeff (i : ℕ) : ‖Q.coeff i-P.coeff i‖<ε := by
    by_cases hi : i<5
    · interval_cases i <;> simp only [Q,P,steinbergCharPoly_four,coeff_add,coeff_sub,
        coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_C] <;> norm_num
      · exact hε
      · rw [show -y' 2 + y 2 = -(y' 2-y 2) by ring,abs_neg]
        exact hc 2
      · exact hc 1
      · rw [show -y' 0 + y 0=-(y' 0-y 0) by ring,abs_neg]
        exact hc 0
      · exact hε
    · have h1 : Q.natDegree < i := by rw [show Q.natDegree=4 from quartic_natDegree y' 1]; omega
      have h2 : P.natDegree < i := by rw [show P.natDegree=4 from quartic_natDegree y 1]; omega
      rw [coeff_eq_zero_of_natDegree_lt h1,coeff_eq_zero_of_natDegree_lt h2,sub_zero,norm_zero]
      exact hε
  have hdeg : Q.natDegree=P.natDegree := by rw [show Q.natDegree=4 from quartic_natDegree y' 1,
    show P.natDegree=4 from quartic_natDegree y 1]
  have hp := quartic_chamber_roots z w hdet
  have hsplit : (Q.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  obtain ⟨z',hz',hdz⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε
    (show P.aeval z=0 from hp.1) (quartic_monic y 1) (quartic_monic y' 1) hdeg hcoeff hsplit
  obtain ⟨w',hw',hdw⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε
    (show P.aeval w=0 from hp.2) (quartic_monic y 1) (quartic_monic y' 1) hdeg hcoeff hsplit
  have hscale : (((P.natDegree:ℝ)+1)*ε)^((P.natDegree:ℝ)⁻¹) = δ/B := by
    rw [show P.natDegree=4 from quartic_natDegree y 1]
    have he : (5:ℝ)*ε=(δ/B)^4 := by dsimp [ε]; ring
    norm_num
    rw [he,← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  rw [hscale] at hdz hdw
  have hBz : max ‖z‖ 1<B := by
    dsimp [B]; linarith [le_max_left (max ‖z‖ 1) (max ‖w‖ 1)]
  have hBw : max ‖w‖ 1<B := by
    dsimp [B]; linarith [le_max_right (max ‖z‖ 1) (max ‖w‖ 1)]
  have hdz' : ‖z-z'‖<δ := hdz.trans (by calc
    _ < (δ/B)*B := mul_lt_mul_of_pos_left hBz (div_pos hδ hB)
    _ = _ := div_mul_cancel₀ _ hB.ne')
  have hdw' : ‖w-w'‖<δ := hdw.trans (by calc
    _ < (δ/B)*B := mul_lt_mul_of_pos_left hBw (div_pos hδ hB)
    _ = _ := div_mul_cancel₀ _ hB.ne')
  have hzi : 0<z'.im := by
    have hi := Complex.abs_im_le_norm (z-z')
    rw [Complex.sub_im] at hi
    have hδz : δ≤z.im := (min_le_left _ _).trans (min_le_left _ _)
    linarith [le_abs_self (z.im-z'.im)]
  have hwi : 0<w'.im := by
    have hi := Complex.abs_im_le_norm (w-w')
    rw [Complex.sub_im] at hi
    have hδw : δ≤w.im := (min_le_left _ _).trans (min_le_right _ _)
    linarith [le_abs_self (w.im-w'.im)]
  have hn : z'≠w' := by
    intro he
    have ht : ‖z-w‖ ≤ ‖z-z'‖+‖w-w'‖ := by
      rw [show z-w=(z-z')-(w-w') by rw [he]; ring]
      exact norm_sub_le _ _
    have hδn : δ≤‖z-w‖/3 := min_le_right _ _
    linarith
  exact quartic_chamber_of_two_roots hzi hwi hn
    (by simpa using (mem_aroots.mp hz').2) (by simpa using (mem_aroots.mp hw').2)

/-- The trigonometric diagonal identity for the defined numerical expression.
No claim about an actual representation character is used. -/
theorem speh_diagonal_identity (κ : ℕ) (r θ : ℝ) (hr : 0<r) (hθ : 0<θ)
    (hθπ : θ<Real.pi) :
    spehNormalizedChar4 κ r θ r θ=8*(Real.sin θ)^2 ∧
      0<spehNormalizedChar4 κ r θ r θ := by
  let A := ((κ:ℝ)-1)*θ
  have h₁ : (κ:ℝ)*θ=A+θ := by dsimp [A]; ring
  have h₂ : ((κ:ℝ)-2)*θ=A-θ := by dsimp [A]; ring
  have h : spehNormalizedChar4 κ r θ r θ=8*(Real.sin θ)^2 := by
    unfold spehNormalizedChar4
    rw [div_self hr.ne',h₁,h₂,Real.sin_add,Real.sin_sub]
    change 4*((1+1)*Real.sin A*Real.sin A -
      (Real.sin A*Real.cos θ+Real.cos A*Real.sin θ)*
        (Real.sin A*Real.cos θ-Real.cos A*Real.sin θ) -
      (Real.sin A*Real.cos θ+Real.cos A*Real.sin θ)*
        (Real.sin A*Real.cos θ-Real.cos A*Real.sin θ)) = _
    nlinarith [Real.sin_sq_add_cos_sq A,Real.sin_sq_add_cos_sq θ,
      congrArg (fun x : ℝ => Real.sin A^2*x) (Real.sin_sq_add_cos_sq θ),
      congrArg (fun x : ℝ => Real.sin θ^2*x) (Real.sin_sq_add_cos_sq A)]
  exact ⟨h,by rw [h]; positivity [Real.sin_pos_of_pos_of_lt_pi hθ hθπ]⟩

end TruthMines.Results.ArthurStratificationInversion
