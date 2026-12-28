-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.GaussianMultipoleShift4

/-! # Exact finite-residue contour transfer on an arbitrary open strip -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set Complex
open scoped Classical BigOperators Interval Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem gaussianPole_horizontalBound4 (p x y u t : ℝ)
    (hp : p∈Icc x y) (hu : u∈Icc x y) (ht : 1≤|t|) :
    ‖gaussianPole4 p (vertical4 u t)‖≤Real.exp ((y-x)^2)*Real.exp (-t^2) := by
  let z := vertical4 u t-(p:ℂ)
  have hre : z.re=u-p := by simp [z,vertical4]
  have him : z.im=t := by simp [z,vertical4]
  have hn : 1≤‖z‖ := ht.trans (by rw [←him]; exact Complex.abs_im_le_norm z)
  change ‖Complex.exp (z^2)/z‖≤_
  rw [norm_div]
  apply (div_le_self (norm_nonneg _) hn).trans
  rw [Complex.norm_exp,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [pow_two,Complex.mul_re,hre,him]
  have hab : |u-p|≤y-x := abs_le.mpr ⟨by linarith [hp.2,hu.1],by linarith [hp.1,hu.2]⟩
  nlinarith [sq_abs (u-p),mul_nonneg (sub_nonneg.mpr hab) (by linarith [abs_nonneg (u-p)] : 0≤y-x+|u-p|)]

/-- A holomorphic regularizing numerator on an open neighborhood of the
strip suffices for the full integral shift, including every real residue. -/
theorem multiResidueContour4 (P : Finset ℝ) (U : Set ℂ) (hU : IsOpen U)
    (F H : ℂ→ℂ) (R : ℝ→ℂ) (x y : ℝ) (hxy : x≤y)
    (hstrip : {z : ℂ | z.re∈Icc x y}⊆U)
    (hP : ∀ p∈P,p∈Ioo x y) (hH : DifferentiableOn ℂ H U)
    (hEq : ∀ z∈U,(∀ p∈P,z≠(p:ℂ))→H z=F z*realPoleProduct4 P z)
    (hRes : ∀ p∈P,H (p:ℂ)=R p*realPoleProduct4 (P.erase p) (p:ℂ))
    (hx : Integrable (fun t : ℝ=>F (vertical4 x t)))
    (hy : Integrable (fun t : ℝ=>F (vertical4 y t)))
    (C : ℝ) (hC : 0≤C)
    (hBound : ∀ u∈Icc x y,∀ t : ℝ,1≤|t|→
      ‖F (vertical4 u t)‖≤C*Real.exp (-(1/2:ℝ)*t^2)) :
    ((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,F (vertical4 y t)) =
      (∑ p∈P,R p)+((2*Real.pi:ℝ):ℂ)⁻¹*(∫ t : ℝ,F (vertical4 x t)) := by
  have hPU (p : ℝ) (hp : p∈P) : (p:ℂ)∈U := hstrip (by simpa using Ioo_subset_Icc_self (hP p hp))
  obtain ⟨G,hG,hG_eq⟩ := gaussianPoleRemoval4 P U hU F H R hH hPU hEq hRes
  let Q := fun z : ℂ=>∑ p∈P,R p*gaussianPole4 p z
  have hGU (v : ℝ) (hv : v∈Icc x y) (t : ℝ) : vertical4 v t∈U :=
    hstrip (by simpa [vertical4] using hv)
  have hne (v : ℝ) (hv : ∀ p∈P,v≠p) (t : ℝ) : ∀ p∈P,vertical4 v t≠(p:ℂ) :=
    fun p hp h=>hv p hp (by simpa [vertical4] using congrArg Complex.re h)
  have hx' (p : ℝ) (hp : p∈P) : x≠p := (hP p hp).1.ne
  have hy' (p : ℝ) (hp : p∈P) : y≠p := (hP p hp).2.ne'
  have hQ (v : ℝ) (hv : ∀ p∈P,v≠p) :
      Integrable (fun t : ℝ=>Q (vertical4 v t)) :=
    integrable_finsetSum _ (fun p hp=>((gaussianPole_vertical4 p v (hv p hp)).1.const_mul (R p)))
  have hL (v : ℝ) (hv : v∈Icc x y) (he : ∀ p∈P,v≠p) :
      (fun t : ℝ=>G (vertical4 v t))=(fun t : ℝ=>F (vertical4 v t)-Q (vertical4 v t)) :=
    funext fun t=>hG_eq _ (hGU v hv t) (hne v he t)
  have hGL := hL x ⟨le_rfl,hxy⟩ hx'
  have hGR := hL y ⟨hxy,le_rfl⟩ hy'
  have hGA : Integrable (fun t : ℝ=>G (vertical4 x t)) := by rw [hGL]; exact hx.sub (hQ x hx')
  have hGB : Integrable (fun t : ℝ=>G (vertical4 y t)) := by rw [hGR]; exact hy.sub (hQ y hy')
  let B := C+(∑ p∈P,‖R p‖)*Real.exp ((y-x)^2)
  have hB : 0≤B := add_nonneg hC (mul_nonneg (Finset.sum_nonneg fun p _=>norm_nonneg _) (Real.exp_nonneg _))
  have hGbound (u : ℝ) (hu : u∈Icc x y) (t : ℝ) (ht : 1≤|t|) :
      ‖G (vertical4 u t)‖≤B*Real.exp (-(1/2:ℝ)*t^2) := by
    have ht0 : t≠0 := by intro h; rw [h,abs_zero] at ht; norm_num at ht
    have he : ∀ p∈P,vertical4 u t≠(p:ℂ) := fun p _ h=>ht0 (by simpa [vertical4] using congrArg Complex.im h)
    rw [hG_eq _ (hGU u hu t) he]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hBound u hu t ht) (norm_sum_le _ _)).trans
    have hh : Real.exp (-t^2)≤Real.exp (-(1/2:ℝ)*t^2) := Real.exp_le_exp.mpr (by nlinarith)
    calc
      _ ≤ C*Real.exp (-(1/2:ℝ)*t^2)+∑ p∈P,‖R p‖*(Real.exp ((y-x)^2)*Real.exp (-(1/2:ℝ)*t^2)) := by
        gcongr with p hp
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((gaussianPole_horizontalBound4 p x y u t (Ioo_subset_Icc_self (hP p hp)) hu ht).trans
          (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _))) (norm_nonneg _)
      _ = _ := by rw [←Finset.sum_mul]; unfold B; ring
  have hHoriz (sgn : ℝ) (hsgn : |sgn|=1) :
      Tendsto (fun n : ℕ=>∫ u : ℝ in x..y,G (vertical4 u (sgn*horizontalHeight4 n))) atTop (𝓝 0) := by
    have hPow := (tendsto_pow_atTop (by decide : (2:ℕ)≠0) : Tendsto (fun t : ℝ=>t^2) atTop atTop).comp horizontalHeight4_tendsto
    have hExp := Real.tendsto_exp_atBot.comp (hPow.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ)<0))
    have hlim : Tendsto (fun n : ℕ=>B * |y-x| * Real.exp (-(1/2:ℝ)*(horizontalHeight4 n)^2)) atTop (𝓝 0) :=
      by simpa using hExp.const_mul (B*|y-x|)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall fun _=>norm_nonneg _) ?_ hlim
    filter_upwards [horizontalHeight4_tendsto.eventually (Ici_mem_atTop 1)] with n hn
    have hT : 1≤|sgn*horizontalHeight4 n| := by rw [abs_mul,hsgn,one_mul,abs_of_nonneg (horizontalHeight4_pos n).le]; exact hn
    have hs : sgn^2=1 := by nlinarith [sq_abs sgn]
    have hb (u : ℝ) (hu : u∈uIoc x y) :
        ‖G (vertical4 u (sgn*horizontalHeight4 n))‖≤B*Real.exp (-(1/2:ℝ)*(horizontalHeight4 n)^2) := by
      have hh := hGbound u (by simpa [uIcc_of_le hxy] using uIoc_subset_uIcc hu) _ hT
      rwa [mul_pow,hs,one_mul] at hh
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq (by ring)
  have hShift := vertical_shift_sequence4 G x y hxy (hG.mono hstrip) hGA hGB
    (by simpa using hHoriz 1 (by norm_num)) (by simpa using hHoriz (-1) (by norm_num))
  rw [hGL,hGR,integral_sub hx (hQ x hx'),integral_sub hy (hQ y hy')] at hShift
  let c : ℂ := ((2*Real.pi:ℝ):ℂ)⁻¹
  have hEval (v : ℝ) (hv : ∀ p∈P,v≠p) :
      c*(∫ t : ℝ,Q (vertical4 v t))=∑ p∈P,R p*(if p<v then 1/2 else -(1/2)) := by
    unfold Q
    rw [integral_finsetSum _ (fun p hp=>((gaussianPole_vertical4 p v (hv p hp)).1.const_mul (R p))),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [integral_const_mul,←mul_assoc,mul_comm c (R p),mul_assoc,
      (gaussianPole_vertical4 p v (hv p hp)).2]
  have hX : c*(∫ t : ℝ,Q (vertical4 x t))= -(1/2)*(∑ p∈P,R p) := by
    rw [hEval x hx',Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ite_eq_right (not_lt_of_ge (hP p hp).1.le),mul_comm]
  have hY : c*(∫ t : ℝ,Q (vertical4 y t))= (1/2)*(∑ p∈P,R p) := by
    rw [hEval y hy',Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ite_eq_left (hP p hp).2,mul_comm]
  change c*(∫ t : ℝ,F (vertical4 y t))=_
  linear_combination (-c)*hShift+hY-hX

end TruthMines.Results.GL4BeyondEndoscopy
