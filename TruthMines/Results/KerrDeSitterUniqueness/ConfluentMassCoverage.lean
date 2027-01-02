/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentMassBranches
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-! Exhaustion of the actual ordered subextremal models by the selected
physical mass branches. Rolle's theorem and the exact derivative sign
diagram locate all three positive roots; no monotonicity proxy is used. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels
variable {Λ J : ℝ} (K : FixedSpinAreaLevels Λ J)
local notation "H" => fixedSpinAreaMassSq Λ J
local notation "D" => fixedSpinAreaMassRate Λ J

theorem rate_zero_iff {ρ : ℝ} (hρ : ρ∈Ioo 0 (3/Λ)) :
    D ρ=0 ↔ ρ=K.c ∨ ρ=K.n := by
  constructor
  · intro h
    rcases lt_trichotomy ρ K.c with hlt|he|hgt
    · exact False.elim ((K.rate_neg_inner ⟨hρ.1,hlt⟩).ne h)
    · exact Or.inl he
    rcases lt_trichotomy ρ K.n with hlt|he|hgt'
    · exact False.elim ((K.rate_pos_blackHole ⟨hgt,hlt⟩).ne' h)
    · exact Or.inr he
    · exact False.elim ((K.rate_neg_cosmological ⟨hgt',hρ.2⟩).ne h)
  · rintro (rfl|rfl)
    · exact K.c_rate_zero
    · exact K.n_rate_zero

theorem three_area_roots_order {im bh ch v : ℝ}
    (hi : im∈Ioo 0 (3/Λ)) (hb : bh∈Ioo 0 (3/Λ)) (hc : ch∈Ioo 0 (3/Λ))
    (hib : im<bh) (hbc : bh<ch) (ei : H im=v) (eb : H bh=v) (ec : H ch=v) :
    im<K.c ∧ K.c<bh ∧ bh<K.n ∧ K.n<ch ∧ v∈K.interiorMassInterval := by
  have hcont (a b : ℝ) (ha : 0<a) : ContinuousOn H (Icc a b) :=
    (fixedSpinAreaMassSq_smooth Λ J).continuousOn.mono (fun _ hx=>ha.trans_le hx.1)
  obtain ⟨x,hx,dx⟩:=exists_deriv_eq_zero hib (hcont im bh hi.1) (ei.trans eb.symm)
  obtain ⟨y,hy,dy⟩:=exists_deriv_eq_zero hbc (hcont bh ch hb.1) (eb.trans ec.symm)
  have hx0:=hi.1.trans hx.1
  have hy0:=hb.1.trans hy.1
  rw [(fixedSpinAreaMassSq_derivative Λ J hx0.ne').deriv] at dx
  rw [(fixedSpinAreaMassSq_derivative Λ J hy0.ne').deriv] at dy
  have ex := (K.rate_zero_iff ⟨hx0,hx.2.trans hb.2⟩).mp dx
  have ey := (K.rate_zero_iff ⟨hy0,hy.2.trans hc.2⟩).mp dy
  have hxy:=hx.2.trans hy.1
  have hx' : x=K.c := by rcases ex with h|h <;> rcases ey with e|e <;> linarith [K.c_lt_n]
  have hy' : y=K.n := by rcases ey with h|h <;> linarith
  rw [hx'] at hx
  rw [hy'] at hy
  have hm1 := K.H_blackHole_mono ⟨le_rfl,K.c_lt_n.le⟩
    ⟨hx.2.le,hy.1.le⟩ hx.2
  have hm2 := K.H_blackHole_mono ⟨hx.2.le,hy.1.le⟩
    ⟨K.c_lt_n.le,le_rfl⟩ hy.1
  exact ⟨hx.1,hx.2,hy.1,hy.2,⟨hm1.trans_eq eb,eb.symm.trans_lt hm2⟩⟩

namespace MassBranches
variable {K} (B : K.MassBranches)

theorem actual_model_exhausted (P : SubextremalKerrDeSitterParams)
    (hl : P.Λ=Λ) (hj : P.komarAngularMomentum=J) :
    let v := (physicalModelMass P)^2
    v∈K.interiorMassInterval ∧ P.M=fixedSpinMass Λ J (sqrt v) ∧
      P.a=fixedSpinAngular J (sqrt v) ∧ P.r_m=B.innerRadius v ∧
      P.r_b=B.blackRadius v ∧ P.r_c=B.cosmRadius v ∧
      physicalHorizonArea P P.r_m=B.inner v ∧
      physicalHorizonArea P P.r_b=B.black v ∧ physicalHorizonArea P P.r_c=B.cosm v := by
  have hm0 : 0<P.r_m := by
    apply lt_of_le_of_ne P.r_m_nonneg
    intro h
    have hr0 := P.root_m
    rw [←h] at hr0
    have ha : P.a=0 := by simpa [kdsDeltaRScalar] using hr0
    have hJ := hj
    unfold SubextremalKerrDeSitterParams.komarAngularMomentum at hJ
    simp [ha] at hJ
    exact K.spinNe hJ.symm
  have hb0 := hm0.trans P.r_m_lt_r_b
  have hc0 := hb0.trans P.r_b_lt_r_c
  let im:=physicalHorizonArea P P.r_m
  let bh:=physicalHorizonArea P P.r_b
  let ch:=physicalHorizonArea P P.r_c
  let m:=physicalModelMass P
  let v:=m^2
  have hm : 0<m := physicalModelMass_pos P
  have hsq : sqrt v=m := Real.sqrt_sq hm.le
  have hmi:=physicalRoot_area_mass P hm0 P.root_m
  have hmb:=physicalRoot_area_mass P hb0 P.root_b
  have hmc:=physicalRoot_area_mass P hc0 P.root_c
  dsimp only at hmi hmb hmc
  rw [hl,hj] at hmi hmb hmc
  have hi : im∈Ioo 0 (3/Λ) := hmi.1
  have hb : bh∈Ioo 0 (3/Λ) := hmb.1
  have hc : ch∈Ioo 0 (3/Λ) := hmc.1
  have ei : H im=v := hmi.2.1
  have eb : H bh=v := hmb.2.1
  have ec : H ch=v := hmc.2.1
  have hxi : 0<kdsXiScalar P.Λ P.a := by unfold kdsXiScalar; positivity [P.Λ_pos]
  have hib : im<bh := by
    unfold im bh physicalHorizonArea
    exact (div_lt_div_iff_of_pos_right hxi).2 (by
      linarith [(sq_lt_sq₀ hm0.le hb0.le).2 P.r_m_lt_r_b])
  have hbc : bh<ch := by
    unfold bh ch physicalHorizonArea
    exact (div_lt_div_iff_of_pos_right hxi).2 (by
      linarith [(sq_lt_sq₀ hb0.le hc0.le).2 P.r_b_lt_r_c])
  obtain ⟨hic,hcb,hbn,hnc,hv⟩:=K.three_area_roots_order hi hb hc hib hbc ei eb ec
  have hvc : v∈K.massInterval := Ioo_subset_Icc_self hv
  have umi : im=B.inner v := K.H_inner_anti.injOn ⟨hi.1,hic.le⟩
    ⟨B.lo_mem.1.trans_le (B.inner_mem hvc).1,(B.inner_mem hvc).2⟩
    (ei.trans (B.inner_eq _ hvc).symm)
  have umb : bh=B.black v := K.H_blackHole_mono.injOn ⟨hcb.le,hbn.le⟩
    (B.black_mem hvc) (eb.trans (B.black_eq _ hvc).symm)
  have umc : ch=B.cosm v := K.H_cosmological_anti.injOn ⟨hnc.le,hc.2.le⟩
    (B.cosm_mem hvc) (ec.trans (B.cosm_eq _ hvc).symm)
  refine ⟨hv,?_,?_,?_,?_,?_,umi,umb,umc⟩
  · rw [hsq]
    exact hmi.2.2.2.2
  · rw [hsq]
    exact hmi.2.2.2.1
  · unfold innerRadius
    rw [hsq,←umi]
    exact hmi.2.2.1
  · unfold blackRadius
    rw [hsq,←umb]
    exact hmb.2.2.1
  · unfold cosmRadius
    rw [hsq,←umc]
    exact hmc.2.2.1

end MassBranches
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels
end
