/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ColdAreaBranches
public import TruthMines.Results.KerrDeSitterUniqueness.ModelParameters
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Fixed-spin horizon area coordinates

The physical mass is M/xi². The horizon equation is equivalent to
m² = H(rho); the adopted dimensionless ColdArea polynomial fixes the
two critical areas, and the actual mass levels have three ordered roots.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

def fixedSpinAreaMassSq (Λ J ρ : ℝ) : ℝ :=
  ρ*(1-(Λ/3)*ρ)^2/4+J^2*(1-(Λ/3)*ρ)/ρ

def fixedSpinAreaMassRate (Λ J ρ : ℝ) : ℝ :=
  (1-(Λ/3)*ρ)*(1-Λ*ρ)/4-J^2/ρ^2

theorem fixedSpinAreaMassSq_smooth (Λ J : ℝ) :
    ContDiffOn ℝ ∞ (fixedSpinAreaMassSq Λ J) (Ioi 0) := by
  unfold fixedSpinAreaMassSq
  exact (by fun_prop : ContDiff ℝ ∞ (fun ρ:ℝ=>ρ*(1-(Λ/3)*ρ)^2/4)).contDiffOn.add
    ((by fun_prop : ContDiff ℝ ∞ (fun ρ:ℝ=>J^2*(1-(Λ/3)*ρ))).contDiffOn.div
      contDiff_id.contDiffOn (fun ρ hρ=>ne_of_gt hρ))

theorem fixedSpinAreaMassSq_derivative (Λ J : ℝ) {ρ : ℝ} (hρ : ρ≠0) :
    HasDerivAt (fixedSpinAreaMassSq Λ J) (fixedSpinAreaMassRate Λ J ρ) ρ := by
  have d := ((hasDerivAt_id ρ).const_mul (Λ/3)).const_sub 1
  have H := (((hasDerivAt_id ρ).mul (d.pow 2)).div_const 4).add
    ((d.const_mul (J^2)).div (hasDerivAt_id ρ) hρ)
  convert H using 1
  · ext t
    simp [fixedSpinAreaMassSq]
  · unfold fixedSpinAreaMassRate
    simp only [id_eq,Nat.cast_ofNat,Pi.pow_apply]
    field_simp [hρ]
    ring

theorem fixedSpinAreaMassRate_polynomial {Λ J ρ : ℝ}
    (hΛ : 0<Λ) (hρ : 0<ρ) :
    fixedSpinAreaMassRate Λ J ρ =
      (ColdArea.spinPolynomial (Λ*ρ)-4*(Λ*J)^2)/(4*(Λ*ρ)^2) := by
  unfold fixedSpinAreaMassRate ColdArea.spinPolynomial
  field_simp [hΛ.ne',hρ.ne']

theorem fixedSpinAreaMassSq_pos {Λ J ρ : ℝ}
    (hΛ : 0<Λ) (hρ : 0<ρ) (ht : ρ<3/Λ) :
    0<fixedSpinAreaMassSq Λ J ρ := by
  have h : 0<1-(Λ/3)*ρ := by
    have := (lt_div_iff₀ hΛ).mp ht
    nlinarith
  unfold fixedSpinAreaMassSq
  exact add_pos_of_pos_of_nonneg (by positivity)
    (div_nonneg (mul_nonneg (sq_nonneg _) h.le) hρ.le)

theorem fixedSpinAreaMassSq_end {Λ J : ℝ} (hΛ : 0<Λ) :
    fixedSpinAreaMassSq Λ J (3/Λ)=0 := by
  have h : (Λ/3)*(3/Λ)=1 := by field_simp [hΛ.ne']
  simp [fixedSpinAreaMassSq,h]

/-- The dimensionful critical areas inherit their exact order and
polynomial values from the native cold/Nariai root theorem. -/
structure FixedSpinAreaLevels (Λ J : ℝ) where
  lambdaPos : 0<Λ
  spinNe : J≠0
  c : ℝ
  n : ℝ
  c_mem : Λ*c∈Ioo 0 ColdArea.criticalArea
  n_mem : Λ*n∈Ioo ColdArea.criticalArea 1
  c_eq : ColdArea.spinPolynomial (Λ*c)=4*(Λ*J)^2
  n_eq : ColdArea.spinPolynomial (Λ*n)=4*(Λ*J)^2

theorem fixedSpinAreaLevels_exists {Λ J : ℝ} (hΛ : 0<Λ) (hJ : J≠0)
    (hmax : 4*(Λ*J)^2<ColdArea.peakSpinSquared) :
    Nonempty (FixedSpinAreaLevels Λ J) := by
  obtain ⟨l,u,hl,hu,el,eu,_,_,_⟩ := ColdArea.cold_nariai_roots
    (show 0<4*(Λ*J)^2 from mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hΛ.ne' hJ))) hmax
  have e (z:ℝ) : Λ*(z/Λ)=z := by field_simp [hΛ.ne']
  exact ⟨⟨hΛ,hJ,l/Λ,u/Λ,by rw [e]; exact hl,by rw [e]; exact hu,
    by rw [e]; exact el,by rw [e]; exact eu⟩⟩

namespace FixedSpinAreaLevels
variable {Λ J : ℝ} (K : FixedSpinAreaLevels Λ J)
local notation "H" => fixedSpinAreaMassSq Λ J
local notation "D" => fixedSpinAreaMassRate Λ J

theorem c_pos : 0<K.c :=
  pos_of_mul_pos_right K.c_mem.1 K.lambdaPos.le

theorem c_lt_n : K.c<K.n :=
  lt_of_mul_lt_mul_left (K.c_mem.2.trans K.n_mem.1) K.lambdaPos.le

theorem n_pos : 0<K.n := K.c_pos.trans K.c_lt_n

theorem n_lt_end : K.n<3/Λ := by
  apply (lt_div_iff₀ K.lambdaPos).2
  nlinarith [K.n_mem.2]

theorem c_rate_zero : D K.c=0 := by
  simp [fixedSpinAreaMassRate_polynomial K.lambdaPos K.c_pos,K.c_eq]

theorem n_rate_zero : D K.n=0 := by
  simp [fixedSpinAreaMassRate_polynomial K.lambdaPos K.n_pos,K.n_eq]

theorem rate_neg_inner {ρ : ℝ} (hρ : ρ∈Ioo 0 K.c) : D ρ<0 := by
  have hΛ := K.lambdaPos
  have h : Λ*ρ<Λ*K.c := mul_lt_mul_of_pos_left hρ.2 hΛ
  have h' : ColdArea.spinPolynomial (Λ*ρ)<ColdArea.spinPolynomial (Λ*K.c) :=
    ColdArea.spinPolynomial_mono ⟨mul_nonneg hΛ.le hρ.1.le,h.le.trans K.c_mem.2.le⟩
      ⟨K.c_mem.1.le,K.c_mem.2.le⟩ h
  rw [fixedSpinAreaMassRate_polynomial hΛ hρ.1]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (h'.trans_eq K.c_eq)) (by positivity [hρ.1])

theorem rate_pos_blackHole {ρ : ℝ} (hρ : ρ∈Ioo K.c K.n) : 0<D ρ := by
  have hΛ := K.lambdaPos
  have h0 := K.c_pos.trans hρ.1
  have h1 : Λ*K.c<Λ*ρ := mul_lt_mul_of_pos_left hρ.1 hΛ
  have h2 : Λ*ρ<Λ*K.n := mul_lt_mul_of_pos_left hρ.2 hΛ
  have h : 4*(Λ*J)^2<ColdArea.spinPolynomial (Λ*ρ) := by
    by_cases hx : Λ*ρ≤ColdArea.criticalArea
    · rw [←K.c_eq]
      exact ColdArea.spinPolynomial_mono ⟨K.c_mem.1.le,K.c_mem.2.le⟩
        ⟨by positivity,hx⟩ h1
    · rw [←K.n_eq]
      exact ColdArea.spinPolynomial_anti
        ⟨(le_of_not_ge hx),h2.le.trans K.n_mem.2.le⟩
        ⟨K.n_mem.1.le,K.n_mem.2.le⟩ h2
  rw [fixedSpinAreaMassRate_polynomial hΛ h0]
  exact div_pos (sub_pos.mpr h) (by positivity)

theorem rate_neg_cosmological {ρ : ℝ} (hρ : ρ∈Ioo K.n (3/Λ)) : D ρ<0 := by
  have hΛ := K.lambdaPos
  have h0:=K.n_pos.trans hρ.1
  have h1 : Λ*K.n<Λ*ρ := mul_lt_mul_of_pos_left hρ.1 hΛ
  have h : ColdArea.spinPolynomial (Λ*ρ)<4*(Λ*J)^2 := by
    by_cases hx : Λ*ρ≤1
    · rw [←K.n_eq]
      exact ColdArea.spinPolynomial_anti
        ⟨K.n_mem.1.le,K.n_mem.2.le⟩ ⟨K.n_mem.1.le.trans h1.le,hx⟩ h1
    · have hx3 : Λ*ρ<3 := by
        nlinarith [(lt_div_iff₀ hΛ).mp hρ.2]
      have hn : ColdArea.spinPolynomial (Λ*ρ)≤0 := by
        unfold ColdArea.spinPolynomial
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
          (by linarith)
      exact hn.trans_lt (mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hΛ.ne' K.spinNe)))
  rw [fixedSpinAreaMassRate_polynomial hΛ h0]
  exact div_neg_of_neg_of_pos (sub_neg.mpr h) (by positivity)

theorem H_inner_anti : StrictAntiOn H (Ioc 0 K.c) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) ((fixedSpinAreaMassSq_smooth Λ J).continuousOn.mono
    (fun x hx=>hx.1))
  intro x hx
  rw [interior_Ioc] at hx
  rw [(fixedSpinAreaMassSq_derivative Λ J hx.1.ne').deriv]
  exact K.rate_neg_inner hx

theorem H_blackHole_mono : StrictMonoOn H (Icc K.c K.n) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((fixedSpinAreaMassSq_smooth Λ J).continuousOn.mono
    (fun x hx=>K.c_pos.trans_le hx.1))
  intro x hx
  rw [interior_Icc] at hx
  rw [(fixedSpinAreaMassSq_derivative Λ J (K.c_pos.trans hx.1).ne').deriv]
  exact K.rate_pos_blackHole hx

theorem H_cosmological_anti : StrictAntiOn H (Icc K.n (3/Λ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ((fixedSpinAreaMassSq_smooth Λ J).continuousOn.mono
    (fun x hx=>K.n_pos.trans_le hx.1))
  intro x hx
  rw [interior_Icc] at hx
  rw [(fixedSpinAreaMassSq_derivative Λ J (K.n_pos.trans hx.1).ne').deriv]
  exact K.rate_neg_cosmological hx

theorem mass_levels : 0<H K.c ∧ H K.c<H K.n :=
  ⟨fixedSpinAreaMassSq_pos K.lambdaPos K.c_pos (K.c_lt_n.trans K.n_lt_end),
    K.H_blackHole_mono ⟨le_rfl,K.c_lt_n.le⟩ ⟨K.c_lt_n.le,le_rfl⟩ K.c_lt_n⟩

theorem inner_anchor_exists : ∃ρ∈Ioo 0 K.c,H K.n<H ρ := by
  have hm : 0<H K.n := K.mass_levels.1.trans K.mass_levels.2
  let ρ:=min (K.c/2) (J^2/(4*H K.n))
  have hp : 0<ρ := lt_min (by positivity [K.c_pos]) (by positivity [sq_pos_of_ne_zero K.spinNe])
  have hlo : ρ<K.c := (min_le_left _ _).trans_lt (half_lt_self K.c_pos)
  have hhi : ρ≤J^2/(4*H K.n) := min_le_right _ _
  have ht : Λ*ρ<1 := (mul_lt_mul_of_pos_left (hlo.trans K.c_lt_n) K.lambdaPos).trans K.n_mem.2
  have hq : 2/3≤1-(Λ/3)*ρ := by nlinarith
  have he : 4*H K.n*ρ≤J^2 := by
    have e := (le_div_iff₀ (show 0<4*H K.n by positivity)).mp hhi
    nlinarith only [e]
  have hfrac : 2*H K.n≤J^2*(1-(Λ/3)*ρ)/ρ := by
    apply (le_div_iff₀ hp).2
    have e := mul_le_mul_of_nonneg_left hq (sq_nonneg J)
    nlinarith only [e,he,sq_nonneg J]
  refine ⟨ρ,⟨hp,hlo⟩,?_⟩
  change H K.n < ρ*(1-(Λ/3)*ρ)^2/4+J^2*(1-(Λ/3)*ρ)/ρ
  linarith [div_nonneg (mul_nonneg hp.le (sq_nonneg (1-(Λ/3)*ρ))) (by norm_num:0≤(4:ℝ)),hfrac]

/-- For every mass level between the two critical masses, each of the
three physical area branches has its unique root. The closed intervals
give the exact coalescing endpoint values too. -/
theorem area_branches_exists :
    ∃lo∈Ioo 0 K.c, H K.n<H lo ∧
      ∀v∈Icc (H K.c) (H K.n),
        (∃! ρ,ρ∈Icc lo K.c ∧ H ρ=v) ∧
        (∃! ρ,ρ∈Icc K.c K.n ∧ H ρ=v) ∧
        (∃! ρ,ρ∈Icc K.n (3/Λ) ∧ H ρ=v) := by
  obtain ⟨lo,hlo,hm⟩:=K.inner_anchor_exists
  refine ⟨lo,hlo,hm,?_⟩
  intro v hv
  have hc (a b : ℝ) (ha : 0<a) : ContinuousOn H (Icc a b) :=
    (fixedSpinAreaMassSq_smooth Λ J).continuousOn.mono (fun x hx=>ha.trans_le hx.1)
  obtain ⟨im,him,eim⟩ := intermediate_value_Icc' hlo.2.le (hc lo K.c hlo.1)
    (show v∈Icc (H K.c) (H lo) from ⟨hv.1,hv.2.trans hm.le⟩)
  obtain ⟨bh,hbh,ebh⟩ := intermediate_value_Icc K.c_lt_n.le (hc K.c K.n K.c_pos) hv
  obtain ⟨ch,hch,ech⟩ := intermediate_value_Icc' K.n_lt_end.le (hc K.n _ K.n_pos)
    (show v∈Icc (H (3/Λ)) (H K.n) by
      rw [fixedSpinAreaMassSq_end K.lambdaPos]
      exact ⟨K.mass_levels.1.le.trans hv.1,hv.2⟩)
  exact ⟨⟨im,⟨him,eim⟩,fun ρ h=>K.H_inner_anti.injOn
      ⟨hlo.1.trans_le h.1.1,h.1.2⟩ ⟨hlo.1.trans_le him.1,him.2⟩ (h.2.trans eim.symm)⟩,
    ⟨bh,⟨hbh,ebh⟩,fun ρ h=>K.H_blackHole_mono.injOn h.1 hbh (h.2.trans ebh.symm)⟩,
    ⟨ch,⟨hch,ech⟩,fun ρ h=>K.H_cosmological_anti.injOn h.1 hch (h.2.trans ech.symm)⟩⟩
end FixedSpinAreaLevels

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
