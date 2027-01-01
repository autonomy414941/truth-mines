/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PathJets

/-!
# Weighted path Hessian perturbation

The weighted derivative bounds use the actual path length second
moment, not the maximum length. A separate finite-link incidence load
can consequently be multiplied by the exact constants 48 and
32(13/2+4). The second jet is controlled by the literal residual matrix.
-/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

variable {J I : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype I]

section Frobenius

open scoped Matrix.Norms.Frobenius

omit [Nonempty J] [Fintype I] in
theorem hsLength_abs_sub (A B : Mat J) :
    |hsLength A-hsLength B| ≤ hsLength (A-B) := by
  simpa only [hsLength_eq_frobenius] using abs_norm_sub_norm_le A B

end Frobenius

/-- Weighted mean of the actual path jets, with real scalar weights. -/
def meanJet (w : I → ℝ) (l : I → List (Factor J)) (t : ℝ) : Jet J :=
  ⟨∑ i,w i • (pathJet t (l i)).val,
    ∑ i,w i • (pathJet t (l i)).first,
    ∑ i,w i • (pathJet t (l i)).second⟩

def meanZeroJet (w : I → ℝ) (l : I → List (Factor J)) : Jet J :=
  ⟨∑ i,w i • (zeroJet (l i)).val,
    ∑ i,w i • (zeroJet (l i)).first,
    ∑ i,w i • (zeroJet (l i)).second⟩

omit [Nonempty J] in
theorem meanJet_zero (w : I → ℝ) (l : I → List (Factor J)) :
    meanJet w l 0 = meanZeroJet w l := by
  simp [meanJet,meanZeroJet,pathJet_zero_eq]

def meanPathValue (w : I → ℝ) (l : I → List (Factor J)) (t : ℝ) : Mat J :=
  (meanJet w l t).val

omit [Nonempty J] in
theorem meanPathValue_hasDerivAt (w : I → ℝ) (l : I → List (Factor J)) (t : ℝ) :
    HasDerivAt (fun z => (meanJet w l z).val) (meanJet w l t).first t := by
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (pathValue_hasDerivAt (l i) t).const_smul (w i)

omit [Nonempty J] in
theorem meanFirst_hasDerivAt (w : I → ℝ) (l : I → List (Factor J)) (t : ℝ) :
    HasDerivAt (fun z => (meanJet w l z).first) (meanJet w l t).second t := by
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    (pathFirst_hasDerivAt (l i) t).const_smul (w i)

omit [Fintype J] [DecidableEq J] [Nonempty J] in
private theorem weighted_cauchy (w a b : I → ℝ) (hw : ∀ i,0≤w i) :
    (∑ i,w i*a i*b i) ≤ Real.sqrt (∑ i,w i*a i^2)*Real.sqrt (∑ i,w i*b i^2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => Real.sqrt (w i)*a i) (fun i => Real.sqrt (w i)*b i)
  have e1 : (∑ i,Real.sqrt (w i)*a i*(Real.sqrt (w i)*b i)) = ∑ i,w i*a i*b i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show Real.sqrt (w i)*a i*(Real.sqrt (w i)*b i) =
      Real.sqrt (w i)^2*a i*b i by ring,Real.sq_sqrt (hw i)]
  have e2 (f : I → ℝ) : (∑ i,(Real.sqrt (w i)*f i)^2) = ∑ i,w i*f i^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,Real.sq_sqrt (hw i)]
  rw [e1,e2,e2] at h
  exact h

omit [Fintype J] [DecidableEq J] [Nonempty J] in
private theorem weighted_sum_le (w a : I → ℝ) (hw : ∀ i,0≤w i)
    (hw1 : ∑ i,w i=1) :
    (∑ i,w i*a i) ≤ Real.sqrt (∑ i,w i*a i^2) := by
  have h := weighted_cauchy w (fun _=>1) a hw
  simpa [hw1] using h

def tangentSquareMean (w : I→ℝ) (l : I→List (Factor J)) : ℝ :=
  ∑ i,w i*(tangentSize (l i))^2

omit [Nonempty J] in
theorem tangentSquareMean_nonneg (w : I→ℝ) (l : I→List (Factor J))
    (hw : ∀ i,0≤w i) : 0 ≤ tangentSquareMean w l :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem meanFirst_bound (w : I→ℝ) (l : I→List (Factor J))
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) :
    hsLength (meanZeroJet w l).first ≤ Real.sqrt (tangentSquareMean w l) := by
  change hsLength (∑ i,w i • (zeroJet (l i)).first) ≤ _
  calc
    _ ≤ ∑ i,hsLength (w i • (zeroJet (l i)).first) := hsLength_sum _ _
    _ ≤ ∑ i,w i*tangentSize (l i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hsLength_smul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (zeroJet_first_bound (l i)) (hw i)
    _ ≤ _ := weighted_sum_le _ _ hw hw1

theorem meanFirst_difference_bound (w : I→ℝ) (l : I→List (Factor J)) (L : I→ℝ)
    (hw : ∀ i,0≤w i) (ε : ℝ) (he : 0≤ε) (hmove : ∀ i,backgroundSize (l i)≤ε/2*L i) :
    hsLength ((meanZeroJet w l).first-(meanZeroJet w (fun i=>flatPath (l i))).first) ≤
      ε/2*Real.sqrt (∑ i,w i*(L i)^2)*Real.sqrt (tangentSquareMean w l) := by
  change hsLength ((∑ i,w i • (zeroJet (l i)).first)-
    ∑ i,w i • (zeroJet (flatPath (l i))).first) ≤ _
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  calc
    _ ≤ ∑ i,hsLength (w i • ((zeroJet (l i)).first-(zeroJet (flatPath (l i))).first)) :=
      hsLength_sum _ _
    _ ≤ ∑ i,w i*(ε/2*L i*tangentSize (l i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hsLength_smul,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left ((zeroJet_first_difference (l i)).trans
        (mul_le_mul_of_nonneg_right (hmove i) (tangentSize_nonneg _))) (hw i)
    _ = ε/2*(∑ i,w i*L i*tangentSize (l i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left
        (weighted_cauchy w L (fun i=>tangentSize (l i)) hw) (by positivity : 0≤ε/2)
      simpa [tangentSquareMean,mul_assoc] using h

theorem meanFirst_square_difference_bound (w : I→ℝ) (l : I→List (Factor J)) (L : I→ℝ)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (ε K : ℝ) (he : 0≤ε) (hK : 0≤K)
    (hmove : ∀ i,backgroundSize (l i)≤ε/2*L i)
    (hL : ∑ i,w i*(L i)^2 ≤ K^2) :
    |hsLength (meanZeroJet w l).first^2-
      hsLength (meanZeroJet w (fun i=>flatPath (l i))).first^2| ≤
      ε*K*tangentSquareMean w l := by
  let A := (meanZeroJet w l).first
  let B := (meanZeroJet w (fun i=>flatPath (l i))).first
  let S := Real.sqrt (tangentSquareMean w l)
  have hS : 0≤S := Real.sqrt_nonneg _
  have hS2 : S^2=tangentSquareMean w l := Real.sq_sqrt (tangentSquareMean_nonneg w l hw)
  have ha : hsLength A≤S := meanFirst_bound w l hw hw1
  have hb : hsLength B≤S := by
    have h := meanFirst_bound w (fun i=>flatPath (l i)) hw hw1
    simpa [B,S,tangentSquareMean,flat_tangentSize] using h
  have hLK : Real.sqrt (∑ i,w i*(L i)^2)≤K := by
    rw [Real.sqrt_le_left hK]
    exact hL
  have hd : hsLength (A-B)≤ε/2*K*S := by
    exact (meanFirst_difference_bound w l L hw ε he hmove).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLK (by positivity)) hS)
  change |hsLength A^2-hsLength B^2|≤_
  rw [show hsLength A^2-hsLength B^2 =
    (hsLength A-hsLength B)*(hsLength A+hsLength B) by ring,
    abs_mul,abs_of_nonneg (add_nonneg (hsLength_nonneg _) (hsLength_nonneg _))]
  calc
    _ ≤ hsLength (A-B)*(hsLength A+hsLength B) :=
      mul_le_mul_of_nonneg_right (hsLength_abs_sub _ _) (add_nonneg (hsLength_nonneg _) (hsLength_nonneg _))
    _ ≤ (ε/2*K*S)*(S+S) := by
      exact mul_le_mul hd (add_le_add ha hb) (add_nonneg (hsLength_nonneg _) (hsLength_nonneg _))
        (by positivity)
    _ = _ := by rw [←hS2]; ring

/-- The background chord of the averaged path product, using the first
path length moment. -/
theorem meanVal_chord (w : I→ℝ) (l : I→List (Factor J)) (L : I→ℝ)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) (ε : ℝ)
    (hmove : ∀ i,backgroundSize (l i)≤ε/2*L i)
    (hL : ∑ i,w i*L i=6) :
    ‖(meanZeroJet w l).val-1‖≤3*ε := by
  change ‖(∑ i,w i • (zeroJet (l i)).val)-1‖≤_
  rw [show (1:Mat J)=(∑ i,w i • (1:Mat J)) by rw [← Finset.sum_smul,hw1,one_smul],
    ←Finset.sum_sub_distrib]
  simp only [← smul_sub]
  calc
    _ ≤ ∑ i,‖w i • ((zeroJet (l i)).val-1)‖ := norm_sum_le _ _
    _ ≤ ∑ i,w i*(ε/2*L i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left ((zeroJet_val_sub_one _).trans (hmove i)) (hw i)
    _ = ε/2*(∑ i,w i*L i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hL]; ring

theorem meanSecond_trace_bound (w : I→ℝ) (l : I→List (Factor J))
    (hw : ∀ i,0≤w i) (R : Mat J) :
    ‖(R*(meanZeroJet w l).second).trace‖≤‖R‖*tangentSquareMean w l := by
  change ‖(R*(∑ i,w i • (zeroJet (l i)).second)).trace‖≤_
  simp only [Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul]
  calc
    _ ≤ ∑ i,‖w i • (R*(zeroJet (l i)).second).trace‖ := norm_sum_le _ _
    _ ≤ ∑ i,w i*(‖R‖*tangentSize (l i)^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (zeroJet_second_trace (l i) R) (hw i)
    _ = _ := by
      rw [tangentSquareMean,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Hessian of the normalized Wilson trace along a literal path. -/
def wilsonPathHessian (l : List (Factor J)) : ℝ := -(zeroJet l).second.trace.re

/-- Hessian of stiffness-16 squared chordal blocking, using the
actual mean-path first and second derivatives. -/
def chordalPathHessian (w : I→ℝ) (l : I→List (Factor J)) (T : Mat J) : ℝ :=
  32*(hsLength (meanZeroJet w l).first^2+
    (((meanZeroJet w l).val-T)ᴴ*(meanZeroJet w l).second).trace.re)

theorem wilsonPathHessian_difference (l : List (Factor J)) :
    |wilsonPathHessian l-wilsonPathHessian (flatPath l)| ≤
      backgroundSize l*tangentSize l^2 := by
  have h := zeroJet_second_trace_difference l (1:Mat J)
  rw [one_mul,norm_one,one_mul] at h
  unfold wilsonPathHessian
  calc
    _ = |(((zeroJet l).second-(zeroJet (flatPath l)).second).trace).re| := by
      rw [Matrix.trace_sub,Complex.sub_re,← abs_neg]
      congr 1
      ring
    _ ≤ ‖((zeroJet l).second-(zeroJet (flatPath l)).second).trace‖ := Complex.abs_re_le_norm _
    _ ≤ _ := h

omit [Nonempty J] in
theorem meanFlat_val (w : I→ℝ) (l : I→List (Factor J)) (hw1 : ∑ i,w i=1) :
    (meanZeroJet w (fun i=>flatPath (l i))).val=1 := by
  change (∑ i,w i • (zeroJet (flatPath (l i))).val)=1
  simp only [zeroJet_flat_val,← Finset.sum_smul,hw1,one_smul]

/-- The exact weighted path perturbation estimate for chordal
stiffness sixteen, with (E L=6) and (E L^2≤(13/2)^2). -/
theorem chordalPathHessian_difference (w : I→ℝ) (l : I→List (Factor J)) (L : I→ℝ)
    (hw : ∀ i,0≤w i) (hw1 : ∑ i,w i=1) (ε : ℝ) (he : 0≤ε)
    (hmove : ∀ i,backgroundSize (l i)≤ε/2*L i)
    (hL1 : ∑ i,w i*L i=6) (hL2 : ∑ i,w i*(L i)^2≤(13/2:ℝ)^2)
    (T : Mat J) (hT : ‖T-1‖≤ε) :
    |chordalPathHessian w l T-chordalPathHessian w (fun i=>flatPath (l i)) 1| ≤
      32*(13/2+4)*ε*tangentSquareMean w l := by
  have hA := meanFirst_square_difference_bound w l L hw hw1 ε (13/2)
    he (by norm_num) hmove hL2
  let R := ((meanZeroJet w l).val-T)ᴴ
  have hR : ‖R‖≤4*ε := by
    rw [show R=((meanZeroJet w l).val-T)ᴴ by rfl,Matrix.l2_opNorm_conjTranspose,
      show (meanZeroJet w l).val-T=((meanZeroJet w l).val-1)-(T-1) by abel]
    calc
      _ ≤ ‖(meanZeroJet w l).val-1‖+‖T-1‖ := norm_sub_le _ _
      _ ≤ 3*ε+ε := add_le_add (meanVal_chord w l L hw hw1 ε hmove hL1) hT
      _ = _ := by ring
  have hB : |(R*(meanZeroJet w l).second).trace.re|≤4*ε*tangentSquareMean w l :=
    (Complex.abs_re_le_norm _).trans ((meanSecond_trace_bound w l hw R).trans
      (mul_le_mul_of_nonneg_right hR (tangentSquareMean_nonneg w l hw)))
  unfold chordalPathHessian
  rw [meanFlat_val w l hw1,sub_self,Matrix.conjTranspose_zero,zero_mul,Matrix.trace_zero,Complex.zero_re,add_zero]
  change |32*(hsLength (meanZeroJet w l).first^2+(R*(meanZeroJet w l).second).trace.re)-
    32*hsLength (meanZeroJet w (fun i=>flatPath (l i))).first^2|≤_
  rw [show 32*(hsLength (meanZeroJet w l).first^2+(R*(meanZeroJet w l).second).trace.re)-
    32*hsLength (meanZeroJet w (fun i=>flatPath (l i))).first^2 =
      32*((hsLength (meanZeroJet w l).first^2-
      hsLength (meanZeroJet w (fun i=>flatPath (l i))).first^2)+(R*(meanZeroJet w l).second).trace.re) by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤32)]
  calc
    _ ≤ 32*(|hsLength (meanZeroJet w l).first^2-
      hsLength (meanZeroJet w (fun i=>flatPath (l i))).first^2|+|(R*(meanZeroJet w l).second).trace.re|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ 32*(ε*(13/2)*tangentSquareMean w l+4*ε*tangentSquareMean w l) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)
    _ = _ := by ring

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
