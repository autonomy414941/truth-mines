/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskConcentrationLower

/-! # The open-horizon atom threshold

For a superharmonic sequence, a uniform integral of the exponential on
a central line rules out a source concentration of mass 2π. The proof
uses fixed separated annuli on the line, not a probability-measure proxy
or an assumed weak limit.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- Uniform actual local area L¹ and central line exponential bounds
force strictly subcritical source mass on some smaller disk. -/
theorem exists_eventually_subcritical_source_mass
    (q : ℕ → Plane → ℝ) {R M A : ℝ} (hR : 0<R)
    (e : Plane) (he : ‖e‖=1)
    (hgood : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball 0 (4*R)) ∧
      (∀ x ∈ ball 0 (3*R), Laplacian.laplacian (q n) x ≤ 0) ∧
      (∫ x in ball (0:Plane) (3*R), |q n x|) ≤ M ∧
      IntegrableOn (fun t:ℝ=>Real.exp (q n (t • e))) (Ioo (-R) R) ∧
      (∫ t in Ioo (-R) R, Real.exp (q n (t • e))) ≤ A) :
    ∃ r∈Ioo (0:ℝ) R, ∃ m, 0≤m ∧ m<surfaceMass ∧
      ∀ᶠ n in atTop, (∫ x in ball (0:Plane) r, -Laplacian.laplacian (q n) x) ≤ m := by
  let C := M/(3*R^2/2)/surfaceMass
  let B := Real.exp (-C-1)*(R/2)
  have hB : 0<B := by dsimp [B]; positivity
  let a := (R/4)*Real.exp (-(max A 0/B+1))
  have ha : 0<a := by dsimp [a]; positivity
  have ha' : a<R/4 := by
    have hnn : 0≤max A 0/B := by positivity
    have h := Real.exp_lt_one_iff.mpr (show -(max A 0/B+1)<0 by linarith)
    dsimp [a]
    nlinarith [mul_pos (show 0<R/4 by positivity) (sub_pos.mpr h)]
  let H := Real.log (R/(2*a))
  have hH : 0<H := Real.log_pos ((lt_div_iff₀ (by positivity : 0<2*a)).2 (by linarith))
  let m := surfaceMass - surfaceMass/(1+H)
  have hm : 0≤m := by
    dsimp [m]
    have h := (div_le_iff₀ (by linarith : 0<1+H)).2
      (show surfaceMass≤surfaceMass*(1+H) by nlinarith [surfaceMass_pos])
    linarith
  have hm' : m<surfaceMass := sub_lt_self _ (div_pos surfaceMass_pos (by linarith))
  by_contra hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 hgood
  have hex : ∃ n≥N, m < ∫ x in ball (0:Plane) a, -Laplacian.laplacian (q n) x := by
    by_contra! hh
    exact hn ⟨a,⟨ha,by linarith⟩,m,hm,hm',eventually_atTop.2 ⟨N,hh⟩⟩
  obtain ⟨n,hnN,hnm⟩ := hex
  obtain ⟨hq,hneg,hmean,hil,hline⟩ := hN n hnN
  have hpoint (t:ℝ) (ht:t∈Ioo a (R/4)) :
      B*t⁻¹ ≤ Real.exp (q n (t • e)) := by
    have htp := ha.trans ht.1
    have hnorm : ‖t • e‖ = t := by simp [norm_smul,Real.norm_eq_abs,abs_of_pos htp,he]
    have hl := concentration_disk_lower hR hq hneg hmean (z:=t • e) ha
      (by rw [hnorm]; exact ht.1.le) (by rw [hnorm]; exact ht.2)
    rw [hnorm] at hl
    let L := Real.log (R/(2*t))
    have hL : 0≤L := Real.log_nonneg ((le_div_iff₀ (by positivity : 0<2*t)).2 (by linarith [ht.2]))
    have hLH : L≤H := by
      apply Real.log_le_log (div_pos hR (by positivity))
      exact div_le_div_of_nonneg_left hR.le (by positivity) (by linarith [ht.1])
    have hsmall : (surfaceMass/(1+H))*L≤surfaceMass := by
      calc
        _ ≤ (surfaceMass/(1+H))*(1+H) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg surfaceMass_pos.le (by linarith))
        _ = _ := div_mul_cancel₀ _ (by linarith)
    have hml := mul_le_mul_of_nonneg_left hnm.le hL
    have hC : surfaceMass*C=M/(3*R^2/2) := by
      dsimp [C]
      field_simp [surfaceMass_pos.ne']
    have hl' : L-C-1 ≤ q n (t • e) := by
      apply le_of_mul_le_mul_left _ surfaceMass_pos
      dsimp [m] at hml
      dsimp [L] at hL hsmall hml ⊢
      nlinarith only [hl,hml,hsmall,hC]
    calc
      B*t⁻¹ = Real.exp (L-C-1) := by
        unfold B L
        rw [show Real.log (R/(2*t))-C-1 = (-C-1)+Real.log (R/(2*t)) by ring,
          Real.exp_add,Real.exp_log (div_pos hR (by positivity))]
        ring
      _ ≤ _ := Real.exp_le_exp.mpr hl'
  have hsub : Ioo a (R/4) ⊆ Ioo (-R) R := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hii : IntegrableOn (fun t:ℝ=>B*t⁻¹) (Ioo a (R/4)) := by
    have hi : ContinuousOn (fun t:ℝ=>B*t⁻¹) (Icc a (R/4)) :=
      continuousOn_const.mul (continuousOn_id.inv₀ fun t ht=>(ha.trans_le ht.1).ne')
    exact (hi.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hn' := setIntegral_mono_on hii (hil.mono_set hsub) measurableSet_Ioo hpoint
  have hbound := (hn'.trans (setIntegral_mono_set hil
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Filter.Eventually.of_forall hsub))).trans hline
  have hcalc : (∫ t in Ioo a (R/4), B*t⁻¹) = B*(Real.log (R/4)-Real.log a) := by
    rw [integral_const_mul,setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le ha'.le,
      integral_inv (by
        rw [uIcc_of_le ha'.le]
        exact fun h=>not_lt_of_ge h.1 ha)]
    congr 1
    rw [Real.log_div (by positivity : R/4≠0) ha.ne']
  rw [hcalc] at hbound
  have hloga : Real.log a = Real.log (R/4)-(max A 0/B+1) := by
    unfold a
    rw [Real.log_mul (by positivity : R/4≠0) (Real.exp_ne_zero _),Real.log_exp]
    ring
  rw [hloga] at hbound
  have haux : B*(max A 0/B)=max A 0 := by field_simp [hB.ne']
  nlinarith [le_max_left A 0]

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
