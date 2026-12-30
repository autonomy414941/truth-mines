/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellEnergyJensen
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FinitePartitionPositivity
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonHaarTopWinding
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredHaarMonomerDimer

/-! # Model-specific relative-density estimates and their exact constants -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem wilsonHaar_relativeDensity (hL : ∀ i, 4≤L i) (Nf : ℕ) (κ : ℝ) :
    (1+8*|κ|)^(8*Nf*Fintype.card (Site4D L)) ≤
      18^(8*Nf*Fintype.card (Site4D L))*wilsonCompactHaarPartition L (2*Nf) κ := by
  let p := Nf*Fintype.card (Site4D L)
  let q := 8*p
  have heq : 8*Nf*Fintype.card (Site4D L)=q := by unfold q p; ring
  rw [heq]
  by_cases hs : |κ|≤1/16
  · have hκ : |κ|<1/8 := by linarith
    have hlow := wilsonCompactHaarPartition_subcritical_lower (L := L) Nf κ hκ
    rw [← pow_mul,show 2*(4*Nf*Fintype.card (Site4D L))=q by unfold q p; ring] at hlow
    have hbase : 1+8*|κ|≤18*(1-8*|κ|) := by linarith
    have h := pow_le_pow_left₀ (by positivity : 0≤1+8*|κ|) hbase q
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hlow (by positivity))
  · have hκ : 1/16 < |κ| := lt_of_not_ge hs
    have htop := wilsonCompactHaarPartition_topWinding_lower hL Nf κ
    change (16*κ^8)^p≤_ at htop
    have hbase : 1+8*|κ|≤24*|κ| := by linarith
    have h₈ := pow_le_pow_left₀ (by positivity : 0≤1+8*|κ|) hbase 8
    rw [mul_pow] at h₈
    have habs : |κ|^8=κ^8 := by
      rw [← abs_pow,abs_of_nonneg (by positivity)]
    rw [habs] at h₈
    have hconst : (24:ℝ)^8≤16*18^8 := by norm_num
    have hb : (1+8*|κ|)^8≤18^8*(16*κ^8) := by
      calc
        _ ≤ 24^8*κ^8 := h₈
        _ ≤ (16*18^8)*κ^8 := mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = _ := by ring
    change (1+8*|κ|)^(8*p)≤18^(8*p)*_
    have h := pow_le_pow_left₀ (by positivity : 0≤(1+8*|κ|)^8) hb p
    rw [mul_pow] at h
    simpa only [← pow_mul] using h.trans (mul_le_mul_of_nonneg_left htop (by positivity : 0≤(18^8:ℝ)^p))

theorem staggeredHaar_relativeDensity (hL : ∀ i, 4≤L i) (hEven : ∀ i, 2∣L i)
    (Nf : ℕ) (hNf : 1≤Nf) (m : ℝ) (hm : 0≤m) :
    (m^2+4)^(Nf*(Fintype.card (Site4D L)/2))≤
      4^(Nf*Fintype.card (Site4D L))*staggeredCompactHaarPartition L Nf m := by
  let p := Nf*(Fintype.card (Site4D L)/2)
  have hlow := staggeredCompactHaarPartition_monomerDimer_lower hL hEven Nf hNf m hm
  have hb : m^2+4≤16*(m^2+1/4) := by nlinarith [sq_nonneg m]
  have hp := pow_le_pow_left₀ (by positivity : 0≤m^2+4) hb p
  rw [mul_pow] at hp
  have he : 2*p≤Nf*Fintype.card (Site4D L) := by
    unfold p
    rw [← Nat.mul_assoc,Nat.mul_comm 2 Nf,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₄ : (16:ℝ)^p≤4^(Nf*Fintype.card (Site4D L)) := by
    rw [show (16:ℝ)=4^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) he
  exact hp.trans (mul_le_mul h₄ hlow (by positivity) (by positivity))

theorem wilsonPartition_positive_of_haar (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i)
    (hL : ∀ i, L i=4*K i) (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) :
    0<wilsonPartitionFunction L (2*Nf) κ e₀ ξ := by
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hp := wilsonCompactHaarPartition_positive hs Nf κ
  have h := hp.trans_le (wilsonCompactHaarPartition_le_ratio K hK hL Nf κ e₀ ξ he hξ)
  unfold wilsonPartitionRatio at h
  exact (div_pos_iff.mp h).resolve_right (fun h ↦ (not_lt_of_ge (freeMaxwellPartitionFunction_pos e₀ ξ he hξ).le) h.2) |>.1

theorem staggeredPartition_positive_of_haar (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i)
    (hL : ∀ i, L i=4*K i) (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ : ℝ) (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ) :
    0<staggeredPartitionFunction L Nf m e₀ ξ := by
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hEven (i : Fin 4) : 2∣L i := by rw [hL]; omega
  have hp := staggeredCompactHaarPartition_positive hs hEven Nf hNf m hm
  have h := hp.trans_le (staggeredCompactHaarPartition_le_ratio K hK hL Nf m e₀ ξ hm he hξ)
  unfold staggeredPartitionRatio at h
  exact (div_pos_iff.mp h).resolve_right (fun h ↦ (not_lt_of_ge (freeMaxwellPartitionFunction_pos e₀ ξ he hξ).le) h.2) |>.1

theorem wilsonMaxwellEnergyRatio_lower (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i) (hL : ∀ i, L i=4*K i)
    (hN : 1<Fintype.card (Site4D L)) (Nf : ℕ) (κ e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) :
    wilsonUniformMaxwellRatioLowerBound L Nf≤wilsonMaxwellEnergyRatio L (2*Nf) κ e₀ ξ := by
  let W := wilsonFermionWeight (L := L) (2*Nf) κ e₀
  let C := (1+8*|κ|)^(8*Nf*Fintype.card (Site4D L))
  let B := (18:ℝ)^(8*Nf*Fintype.card (Site4D L))
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hw (A : NoncompactGaugeConfig L) : 0≤W A := wilson_det_even_nonneg Nf κ e₀ A
  have hC (A : NoncompactGaugeConfig L) : |W A|≤C := by
    rw [abs_of_nonneg (hw A)]
    exact wilson_even_weight_upper Nf κ e₀ A
  have hZ_eq : shiftedFermionIntegral e₀ ξ W 0=wilsonPartitionFunction L (2*Nf) κ e₀ ξ := by
    unfold shiftedFermionIntegral W
    simp only [add_zero]
    rfl
  have hZ : 0<shiftedFermionIntegral e₀ ξ W 0 := by rw [hZ_eq]; exact wilsonPartition_positive_of_haar K hK hL Nf κ e₀ ξ he hξ
  have hB : 1≤B := one_le_pow₀ (by norm_num)
  have hcomp : C≤B*wilsonPartitionRatio L (2*Nf) κ e₀ ξ :=
    (wilsonHaar_relativeDensity hs Nf κ).trans
      (mul_le_mul_of_nonneg_left (wilsonCompactHaarPartition_le_ratio K hK hL Nf κ e₀ ξ he hξ)
        (by positivity : 0≤B))
  have hcompare : C*freeMaxwellPartitionFunction L e₀ ξ≤B*shiftedFermionIntegral e₀ ξ W 0 := by
    have hFZ := freeMaxwellPartitionFunction_pos (L := L) e₀ ξ he hξ
    calc
      _ ≤ (B*wilsonPartitionRatio L (2*Nf) κ e₀ ξ)*freeMaxwellPartitionFunction L e₀ ξ :=
        mul_le_mul_of_nonneg_right hcomp hFZ.le
      _ = _ := by rw [wilsonPartitionRatio,mul_assoc,div_mul_cancel₀ _ hFZ.ne',hZ_eq]
  have h := fermionWeightedEnergy_jensen_lower e₀ ξ he hξ hN W
    (continuous_wilsonFermionWeight (2*Nf) κ e₀) C hC hw hZ B hB hcompare
  have hE : fermionWeightedExpectation e₀ ξ W maxwellAction=
      wilsonExpectation L (2*Nf) κ e₀ ξ maxwellAction := by
    unfold fermionWeightedExpectation
    rw [hZ_eq]
    rfl
  rw [hE] at h
  change Real.exp _≤wilsonMaxwellEnergyRatio L (2*Nf) κ e₀ ξ at h
  unfold wilsonUniformMaxwellRatioLowerBound
  convert h using 1
  unfold B
  rw [Real.log_pow]
  congr 1
  push_cast [Nat.cast_sub (by omega : 1≤Fintype.card (Site4D L))]
  have hV : (Fintype.card (Site4D L):ℝ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hN))
  field_simp [hV]
  ring

theorem staggeredMaxwellEnergyRatio_lower (K : Fin 4→ℕ) (hK : ∀ i, 1≤K i) (hL : ∀ i, L i=4*K i)
    (hN : 1<Fintype.card (Site4D L)) (Nf : ℕ) (hNf : 1≤Nf) (m e₀ ξ : ℝ)
    (hm : 0≤m) (he : 0<e₀) (hξ : 0<ξ) :
    staggeredUniformMaxwellRatioLowerBound L Nf≤staggeredMaxwellEnergyRatio L Nf m e₀ ξ := by
  let W := staggeredFermionWeight (L := L) Nf m e₀
  let C := (m^2+4)^(Nf*(Fintype.card (Site4D L)/2))
  let B := (4:ℝ)^(Nf*Fintype.card (Site4D L))
  have hs (i : Fin 4) : 4≤L i := by rw [hL]; have := hK i; omega
  have hEven (i : Fin 4) : 2∣L i := by rw [hL]; omega
  have hw (A : NoncompactGaugeConfig L) : 0≤W A := staggered_det_pow_nonneg hEven Nf m e₀ hm A
  have hC (A : NoncompactGaugeConfig L) : |W A|≤C := by
    unfold W
    rw [staggeredFermionWeight_scale]
    exact staggered_weight_upper hs hEven Nf m hm _
  have hZ_eq : shiftedFermionIntegral e₀ ξ W 0=staggeredPartitionFunction L Nf m e₀ ξ := by
    unfold shiftedFermionIntegral W
    simp only [add_zero]
    rfl
  have hZ : 0<shiftedFermionIntegral e₀ ξ W 0 := by rw [hZ_eq]; exact staggeredPartition_positive_of_haar K hK hL Nf hNf m e₀ ξ hm he hξ
  have hB : 1≤B := one_le_pow₀ (by norm_num)
  have hcomp : C≤B*staggeredPartitionRatio L Nf m e₀ ξ :=
    (staggeredHaar_relativeDensity hs hEven Nf hNf m hm).trans
      (mul_le_mul_of_nonneg_left (staggeredCompactHaarPartition_le_ratio K hK hL Nf m e₀ ξ hm he hξ)
        (by positivity : 0≤B))
  have hcompare : C*freeMaxwellPartitionFunction L e₀ ξ≤B*shiftedFermionIntegral e₀ ξ W 0 := by
    have hFZ := freeMaxwellPartitionFunction_pos (L := L) e₀ ξ he hξ
    calc
      _ ≤ (B*staggeredPartitionRatio L Nf m e₀ ξ)*freeMaxwellPartitionFunction L e₀ ξ :=
        mul_le_mul_of_nonneg_right hcomp hFZ.le
      _ = _ := by rw [staggeredPartitionRatio,mul_assoc,div_mul_cancel₀ _ hFZ.ne',hZ_eq]
  have h := fermionWeightedEnergy_jensen_lower e₀ ξ he hξ hN W
    (continuous_staggeredFermionWeight Nf m e₀) C hC hw hZ B hB hcompare
  have hE : fermionWeightedExpectation e₀ ξ W maxwellAction=
      staggeredExpectation L Nf m e₀ ξ maxwellAction := by
    unfold fermionWeightedExpectation
    rw [hZ_eq]
    rfl
  rw [hE] at h
  change Real.exp _≤staggeredMaxwellEnergyRatio L Nf m e₀ ξ at h
  unfold staggeredUniformMaxwellRatioLowerBound
  convert h using 1
  unfold B
  rw [Real.log_pow,show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  congr 1
  push_cast [Nat.cast_sub (by omega : 1≤Fintype.card (Site4D L))]
  have hV : (Fintype.card (Site4D L):ℝ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hN))
  field_simp [hV]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
