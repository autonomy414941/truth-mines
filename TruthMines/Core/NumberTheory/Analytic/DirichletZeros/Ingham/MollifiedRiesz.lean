module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.Mollifier
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.Riesz
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.PoleRemoval

/-!
# Riesz smoothing of the mollified L-function

The exact contour identity has a unit term and two finite Dirichlet
polynomials. All indices up to the mollifier length cancel, rather
than being absorbed into an error.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeasureTheory Finset
open DirichletAFE
open scoped Classical

/-- The nonconstant part of the Riesz polynomial after cancellation of
the Möbius coefficients for indices up to X. -/
noncomputable def mollifiedRieszTail {q:ℕ} (χ:DirichletCharacter ℂ q)
    (X:ℕ) (Y:ℝ) (k:ℕ) (s:ℂ) : ℂ :=
  ∑ n∈Ioc X ⌊Y⌋₊, χ (n:ZMod q)*mollifiedCoefficient X n*(n:ℂ)^(-s)*
    ((max (1-(n:ℝ)/Y) 0)^k:ℝ)

private noncomputable def shiftedCoeff {q:ℕ} (χ:DirichletCharacter ℂ q) (X:ℕ) (ρ:ℂ) (n:ℕ) : ℂ :=
  χ (n:ZMod q)*mollifiedCoefficient X n*(n:ℂ)^(-ρ)

private theorem hasSum_shiftedCoeff {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (X:ℕ) {ρ w:ℂ} (h:1<(ρ+w).re) :
    LSeriesHasSum (shiftedCoeff χ X ρ) w (LFunction χ (ρ+w)*moebiusMollifier χ X (ρ+w)) := by
  have he (n:ℕ) : LSeries.term (shiftedCoeff χ X ρ) w n=
      LSeries.term (fun n:ℕ=>χ (n:ZMod q)*mollifiedCoefficient X n) (ρ+w) n := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn,shiftedCoeff,div_eq_mul_inv,← cpow_neg]
      rw [neg_add,cpow_add _ _ (by exact_mod_cast hn : (n:ℂ)≠0)]
      ring
  have hm := hasSum_mollifiedLFunction χ X h
  change HasSum (LSeries.term (shiftedCoeff χ X ρ) w) _
  rw [funext he]
  exact hm

private theorem shiftedCoeff_zero {q:ℕ} (χ:DirichletCharacter ℂ q) (X:ℕ) (ρ:ℂ) :
    shiftedCoeff χ X ρ 0=0 := by simp [shiftedCoeff]

private theorem hasSum_shiftedRiesz {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {X:ℕ} (hX:1≤X) {Y:ℝ} (hY:1≤Y) {k:ℕ} (hk:1≤k) (ρ:ℂ) :
    HasSum (fun n:ℕ=>shiftedCoeff χ X ρ n*((max (1-(n:ℝ)/Y) 0)^k:ℝ))
      (((1-1/Y)^k:ℝ)+mollifiedRieszTail χ X Y k ρ) := by
  let K := Icc 1 ⌊Y⌋₊
  have hfin (n:ℕ) (hn:n∉K) :
      shiftedCoeff χ X ρ n*((max (1-(n:ℝ)/Y) 0)^k:ℝ)=0 := by
    rcases eq_or_ne n 0 with rfl|hn0
    · simp [shiftedCoeff_zero]
    · have hnY : ⌊Y⌋₊<n := by
        by_contra! h
        exact hn (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0,h⟩)
      have he : Y<n := (Nat.floor_lt (by linarith : 0≤Y)).mp hnY
      have hw : 1-(n:ℝ)/Y≤0 := by
        rw [sub_nonpos,le_div_iff₀ (by linarith : 0<Y),one_mul]
        exact he.le
      simp [max_eq_right hw,zero_pow (by omega : k≠0)]
  have h : HasSum (fun n:ℕ=>shiftedCoeff χ X ρ n*((max (1-(n:ℝ)/Y) 0)^k:ℝ))
      (∑ n∈K,shiftedCoeff χ X ρ n*((max (1-(n:ℝ)/Y) 0)^k:ℝ)) :=
    hasSum_sum_of_ne_finset_zero hfin
  have h1 : (1:ℕ)∈K := mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by exact_mod_cast hY)⟩
  have hsplit : K.erase 1 = Ioc X ⌊Y⌋₊ ∪ ((K.erase 1).filter (fun n=>n≤X)) := by
    ext n
    simp only [mem_erase,mem_Icc,mem_union,mem_Ioc,mem_filter,K]
    omega
  have hd : Disjoint (Ioc X ⌊Y⌋₊) ((K.erase 1).filter (fun n=>n≤X)) := by
    apply Finset.disjoint_left.mpr
    intro n hn h
    exact (not_le_of_gt (mem_Ioc.mp hn).1) (mem_filter.mp h).2
  have hsumzero : ∑ n∈(K.erase 1).filter (fun n=>n≤X),
      shiftedCoeff χ X ρ n*((max (1-(n:ℝ)/Y) 0)^k:ℝ)=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hnx := mem_filter.mp hn
    have hn1 := mem_erase.mp hnx.1
    have hn2 : 1<n := by have := (mem_Icc.mp hn1.2).1; omega
    simp [shiftedCoeff,mollifiedCoefficient_small hn2 hnx.2]
  have hone : shiftedCoeff χ X ρ 1*((max (1-(1:ℕ)/Y) 0)^k:ℝ)=((1-1/Y)^k:ℝ) := by
    have hw : 0≤1-1/Y := by rw [sub_nonneg,div_le_iff₀ (by linarith : 0<Y),one_mul]; exact hY
    have hw' : 0≤1-Y⁻¹ := by simpa [one_div] using hw
    simp [shiftedCoeff,mollifiedCoefficient_one hX,max_eq_left hw']
  have he : ∑ n∈K,shiftedCoeff χ X ρ n*((max (1-(n:ℝ)/Y) 0)^k:ℝ)=
      ((1-1/Y)^k:ℝ)+mollifiedRieszTail χ X Y k ρ := by
    rw [← Finset.sum_erase_add _ _ h1,hsplit,Finset.sum_union hd,hsumzero,add_zero,hone,add_comm]
    rfl
  rw [← he]
  exact h

/-- The Riesz-smoothed mollified function on the right vertical line
equals its finite Dirichlet polynomial, including its unit term. -/
theorem mollifiedRiesz_right {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {X:ℕ} (hX:1≤X) {Y:ℝ} (hY:1≤Y) {k:ℕ} (hk:2≤k) {ρ:ℂ} (hρ:0≤ρ.re) :
    Integrable (fun t:ℝ=>(Y:ℂ)^(2+(t:ℂ)*I)*
      (LFunction χ (ρ+(2+(t:ℂ)*I))*moebiusMollifier χ X (ρ+(2+(t:ℂ)*I)))*
      rieszMellinKernel k (2+(t:ℂ)*I)) ∧
    verticalIntegral (fun w=>(Y:ℂ)^w*(LFunction χ (ρ+w)*moebiusMollifier χ X (ρ+w))*
      rieszMellinKernel k w) 2 =
      ((1-1/Y)^k:ℝ)+mollifiedRieszTail χ X Y k ρ := by
  have hs := hasSum_shiftedCoeff χ X (ρ:=ρ) (w:=2) (by simp; linarith)
  obtain ⟨hi,hr⟩ := hasSum_rieszMellinKernel (shiftedCoeff_zero χ X ρ) hs.summable k hk
    (by linarith : 0<Y)
  have hL (t:ℝ) : LSeries (shiftedCoeff χ X ρ) (2+(t:ℂ)*I)=
      LFunction χ (ρ+(2+(t:ℂ)*I))*moebiusMollifier χ X (ρ+(2+(t:ℂ)*I)) := by
    exact (hasSum_shiftedCoeff χ X (by simp; linarith : 1<(ρ+(2+(t:ℂ)*I)).re)).tsum_eq
  simp_rw [hL] at hi
  refine ⟨hi,?_⟩
  have he := hr.unique (hasSum_shiftedRiesz χ hX hY (by omega : 1≤k) ρ)
  unfold verticalIntegral at he ⊢
  norm_num at he ⊢
  simp_rw [hL] at he
  exact he

/-- Right contour identity after multiplication by the genuine linear
pole-removing factor. -/
theorem corrected_mollifiedRiesz_right {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    {X:ℕ} (hX:1≤X) {Y:ℝ} (hY:1≤Y) {ρ:ℂ} (hρ:0≤ρ.re) (hρ':ρ≠1) :
    verticalIntegral (fun w=>(Y:ℂ)^w*poleCorrectedShift χ ρ w*moebiusMollifier χ X (ρ+w)*
      rieszMellinKernel 20 w) 2 =
      (1-20*mollifierPoleCorrection χ ρ)*(((1-1/Y)^20:ℝ)+mollifiedRieszTail χ X Y 20 ρ)+
      20*mollifierPoleCorrection χ ρ*(((1-1/Y)^19:ℝ)+mollifiedRieszTail χ X Y 19 ρ) := by
  let d:=mollifierPoleCorrection χ ρ
  obtain ⟨hi20,h20⟩:=mollifiedRiesz_right χ hX hY (k:=20) (by omega) hρ
  obtain ⟨hi19,h19⟩:=mollifiedRiesz_right χ hX hY (k:=19) (by omega) hρ
  let G (k:ℕ) (w:ℂ) := (Y:ℂ)^w*(LFunction χ (ρ+w)*moebiusMollifier χ X (ρ+w))*rieszMellinKernel k w
  have hE (t:ℝ) : ((Y:ℂ)^(2+(t:ℂ)*I)*poleCorrectedShift χ ρ (2+(t:ℂ)*I)*
      moebiusMollifier χ X (ρ+(2+(t:ℂ)*I))*rieszMellinKernel 20 (2+(t:ℂ)*I))=
      (1-20*d)*G 20 (2+(t:ℂ)*I)+20*d*G 19 (2+(t:ℂ)*I) := by
    have hw:ρ+(2+(t:ℂ)*I)≠1 := by
      intro h; have h' := congrArg Complex.re h; simp at h'; linarith
    rw [poleCorrectedShift_eq χ hρ' hw]
    have he := linear_rieszMellinKernel 19 (z:=2+(t:ℂ)*I) (by norm_num) d
    norm_num at he
    unfold G d
    calc
      _ = (Y:ℂ)^(2+(t:ℂ)*I)*(LFunction χ (ρ+(2+(t:ℂ)*I))*
          moebiusMollifier χ X (ρ+(2+(t:ℂ)*I)))*
        ((1+mollifierPoleCorrection χ ρ*(2+(t:ℂ)*I))*rieszMellinKernel 20 (2+(t:ℂ)*I)) := by ring
      _ = _ := by rw [he]; ring
  unfold verticalIntegral at h20 h19 ⊢
  norm_num at h20 h19 ⊢
  rw [integral_congr_ae (Filter.Eventually.of_forall hE),
    integral_add (hi20.const_mul (1-20*d)) (hi19.const_mul (20*d)),
    integral_const_mul,integral_const_mul]
  change _ = (1-20*d)*_ +20*d*_
  rw [← h20,← h19]
  ring

end TruthMines.Core.NumberTheory.Analytic
