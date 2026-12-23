/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RankTwoLevels
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Covariance

/-! # Cyclicity of the rank-two Iwahori flag vector -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

section

open Matrix MeasureTheory Metric Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G₂" => FinitePlaceGL 2 v
local notation "K₂" => finitePlaceIntegralSubgroup 2 v
local notation "B₂" => upperBorel (F := Fv) 2
local notation "O" => Place.subring (Place.fin v)

def scaleUnit (m : ℕ) : Fvˣ := v.uniformizer^(m-1)

def levelDiagonal (m : ℕ) : B₂ :=
  diagonalInBorel (fun i : Fin 2 => if i = 0 then 1 else scaleUnit v m)

private theorem scaleUnit_norm (m : ℕ) : ‖(scaleUnit v m : Fv)‖ = v.step⁻¹^(m-1) := by
  have hu : ‖(v.uniformizer : Fv)‖ = v.step⁻¹ := by
    rw [v.norm_eq,v.ord_uniformizer,_root_.zpow_neg_one]
  rw [scaleUnit,Units.val_pow_eq_pow_val,norm_pow,hu]

private theorem levelDiagonal_val (m : ℕ) :
    (levelDiagonal v m).val.val = Matrix.diagonal
      (fun i : Fin 2 => if i = 0 then (1:Fv) else (scaleUnit v m : Fv)) := by
  change Matrix.diagonal (fun i : Fin 2 =>
    (((if i = 0 then 1 else scaleUnit v m) : Fvˣ) : Fv)) = _
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [hi]

def lowerGL (x : Fv) : G₂ :=
  GeneralLinearGroup.transvection (1 : Fin 2) 0 rankTwoSimple.lt.ne' x

private theorem lowerGL_mul_levelDiagonal (m : ℕ) (x : Fv) :
    lowerGL v x * (levelDiagonal v m).val =
      (levelDiagonal v m).val * lowerGL v (x/(scaleUnit v m : Fv)) := by
  apply Units.ext
  change Matrix.transvection (1 : Fin 2) 0 x * (levelDiagonal v m).val.val =
    (levelDiagonal v m).val.val * Matrix.transvection 1 0 (x/(scaleUnit v m:Fv))
  rw [levelDiagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transvection]
  field_simp [Units.ne_zero]

private theorem bottomLeft_mul_levelDiagonal (m : ℕ) (g : G₂) :
    (g*(levelDiagonal v m).val).val 1 0 = g.val 1 0 := by
  change (g.val*(levelDiagonal v m).val.val) 1 0 = _
  rw [levelDiagonal_val,Matrix.mul_diagonal]
  simp

private theorem bottomRight_mul_levelDiagonal (m : ℕ) (g : G₂) :
    (g*(levelDiagonal v m).val).val 1 1 = g.val 1 1 * (scaleUnit v m : Fv) := by
  change (g.val*(levelDiagonal v m).val.val) 1 1 = _
  rw [levelDiagonal_val,Matrix.mul_diagonal]
  simp

private theorem rankTwoBorel_mul_bottomRow (b : B₂) (g : G₂) (j : Fin 2) :
    (b.val*g).val 1 j = b.val.val 1 1 * g.val 1 j := by
  have hb : b.val.val 1 0 = 0 := b.property.1 (show (0:Fin 2)<1 by decide)
  change (b.val.val*g.val) 1 j = _
  rw [Matrix.mul_apply,Fin.sum_univ_two,hb,zero_mul,zero_add]

private theorem radius_split (m : ℕ) (hm : 1 ≤ m) :
    v.step⁻¹^m = (v.step⁻¹)^(m-1) * v.step⁻¹ := by
  conv_lhs => rw [show m = (m-1)+1 by omega,pow_add,pow_one]

private theorem rankTwo_shift_support (m : ℕ) (hm : 1 ≤ m) (g k : K₂) (b : B₂)
    (he : g.val*(levelDiagonal v m).val = b.val*k.val)
    (hk : k ∈ rankTwoOpenLevel v 1) : g ∈ rankTwoOpenLevel v m := by
  have hc : g.val.val 1 0 = b.val.val 1 1 * k.val.val 1 0 := by
    rw [← bottomLeft_mul_levelDiagonal v m g.val,he,rankTwoBorel_mul_bottomRow]
  have hd : g.val.val 1 1 * (scaleUnit v m : Fv) = b.val.val 1 1 * k.val.val 1 1 := by
    rw [← bottomRight_mul_levelDiagonal v m g.val,he,rankTwoBorel_mul_bottomRow]
  have hnorm : ‖g.val.val 1 0‖ = ‖g.val.val 1 1‖ * ‖(scaleUnit v m : Fv)‖ * ‖k.val.val 1 0‖ := by
    have heq : g.val.val 1 0 * k.val.val 1 1 =
        g.val.val 1 1 * (scaleUnit v m : Fv) * k.val.val 1 0 := by rw [hc,hd]; ring
    have hnorm := congrArg norm heq
    simpa only [norm_mul,rankTwoLeadingUnit v 1 le_rfl k hk,mul_one] using hnorm
  have hkc := (mem_rankTwoOpenLevel v 1 k).1 hk
  rw [pow_one] at hkc
  rw [mem_rankTwoOpenLevel,hnorm,scaleUnit_norm v m,radius_split v m hm]
  exact mul_le_mul
    (mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr v.step_pos.le) _) (rankTwoIntegralEntryNorm v g 1 1))
    hkc (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr v.step_pos.le) _)

/-- Translating the first Iwahori-cell indicator by the actual diagonal element
produces the indicator of the deeper cell, up to the nonzero inducing scalar. -/
theorem rankTwoLevelCompact_diagonal_translate (α : Fin 2 → ℂˣ) (m : ℕ) (hm : 1 ≤ m) :
    compactTranslation v α (levelDiagonal v m).val (rankTwoLevelCompact v 1) =
      (normalizedUnramifiedCharacter v α (levelDiagonal v m) : ℂ) • rankTwoLevelCompact v m := by
  apply Subtype.ext
  funext g
  change (compactTranslation v α (levelDiagonal v m).val (rankTwoLevelCompact v 1)).val g =
    (normalizedUnramifiedCharacter v α (levelDiagonal v m) : ℂ) * (rankTwoLevelCompact v m).val g
  rw [compactTranslation_apply,rankTwoLevelCompact_apply]
  by_cases hg : g ∈ rankTwoOpenLevel v m
  · obtain ⟨b,x,hb,hx,he⟩ := factorRankTwoLevel v m hm g hg
    let y : Fv := x.val/(scaleUnit v m : Fv)
    have hy : ‖y‖ ≤ v.step⁻¹ := by
      change ‖x.val/(scaleUnit v m : Fv)‖ ≤ _
      rw [norm_div,scaleUnit_norm v m,div_le_iff₀ (pow_pos (inv_pos.mpr v.step_pos) _),mul_comm]
      exact hx.trans_eq (radius_split v m hm)
    let z : O := ⟨y,Local.mem_integers.mpr (hy.trans
      (inv_le_one_of_one_le₀ v.one_lt_step.le))⟩
    have hz : lowerIntegral v rankTwoSimple z ∈ rankTwoOpenLevel v 1 := by
      rw [lowerIntegral_mem_level_iff,pow_one]
      exact hy
    have hProd : g.val*(levelDiagonal v m).val =
        (b*(levelDiagonal v m)).val * (lowerIntegral v rankTwoSimple z).val := by
      rw [he,mul_assoc]
      change b.val*(lowerGL v x.val*(levelDiagonal v m).val) =
        (b.val*(levelDiagonal v m).val)*lowerGL v y
      rw [lowerGL_mul_levelDiagonal, mul_assoc]
    rw [hProd,compactExtend_at_bk,rankTwoLevelCompact_apply,ite_eq_left hz,ite_eq_left hg,map_mul,Units.val_mul,
      normalizedUnramifiedCharacter_apply_integral v α b hb,Units.val_one,one_mul]
  · obtain ⟨b,hb,k,hk,he⟩ := finitePlace_iwasawa 2 v (g.val*(levelDiagonal v m).val)
    let b' : B₂ := ⟨b,hb⟩
    let k' : K₂ := ⟨k,hk⟩
    have hProd : g.val*(levelDiagonal v m).val = b'.val*k'.val := he
    have hn : k' ∉ rankTwoOpenLevel v 1 := fun hk => hg (rankTwo_shift_support v m hm g k' b' hProd hk)
    rw [hProd,compactExtend_at_bk,rankTwoLevelCompact_apply,ite_eq_right hn,ite_eq_right hg,mul_zero,mul_zero]

end

section

open Matrix Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining


variable {K : Type*} [Field K] [NumberField K]
variable (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G₂" => FinitePlaceGL 2 v
local notation "K₂" => finitePlaceIntegralSubgroup 2 v

def flagGenerator (α : Fin 2 → ℂˣ) : UnramifiedPrincipalSeriesSpace v α :=
  compactExtend v α (rankTwoLevelCompact v 1)

def levelVector (α : Fin 2 → ℂˣ) (m : ℕ) : UnramifiedPrincipalSeriesSpace v α :=
  compactExtend v α (rankTwoLevelCompact v m)

private theorem translate_generator_eq_level (α : Fin 2 → ℂˣ) (m : ℕ) (hm : 1 ≤ m) :
    unramifiedPrincipalSeries v α (levelDiagonal v m).val (flagGenerator v α) =
      (normalizedUnramifiedCharacter v α (levelDiagonal v m) : ℂ) • levelVector v α m := by
  let E := compactPictureEquiv v α
  have ht := rankTwoLevelCompact_diagonal_translate v α m hm
  change E (((unramifiedPrincipalSeries v α) (levelDiagonal v m).val)
    (E.symm (rankTwoLevelCompact v 1))) =
      (normalizedUnramifiedCharacter v α (levelDiagonal v m) : ℂ) • rankTwoLevelCompact v m at ht
  apply E.injective
  rw [map_smul]
  change E (unramifiedPrincipalSeries v α (levelDiagonal v m).val
    (E.symm (rankTwoLevelCompact v 1))) =
    (normalizedUnramifiedCharacter v α (levelDiagonal v m) : ℂ) •
      E (E.symm (rankTwoLevelCompact v m))
  rw [E.apply_symm_apply]
  exact ht

private theorem level_eq_translate_generator (α : Fin 2 → ℂˣ) (m : ℕ) (hm : 1 ≤ m) :
    levelVector v α m = (normalizedUnramifiedCharacter v α (levelDiagonal v m) : ℂ)⁻¹ •
      unramifiedPrincipalSeries v α (levelDiagonal v m).val (flagGenerator v α) := by
  rw [translate_generator_eq_level v α m hm,smul_smul,inv_mul_cancel₀ (Units.ne_zero _),one_smul]

def compactEval (α : Fin 2 → ℂˣ) (k : K₂) :
    UnramifiedPrincipalSeriesSpace v α →ₗ[ℂ] ℂ where
  toFun f := f.val.val k.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Iwahori indicator of the first cell is a cyclic vector of the genuine
rank-two unramified principal series at every inducing character. -/
theorem rankTwoFlag_is_cyclic (α : Fin 2 → ℂˣ) :
    Submodule.span ℂ (Set.range fun g : G₂ => unramifiedPrincipalSeries v α g (flagGenerator v α)) = ⊤ := by
  classical
  let ρ := unramifiedPrincipalSeries v α
  let P := Submodule.span ℂ (Set.range fun g : G₂ => ρ g (flagGenerator v α))
  apply Submodule.eq_top_iff'.2
  intro f
  let E := compactPictureEquiv v α
  let ψ := E f
  obtain ⟨m,hm,hmψ⟩ := rankTwoCompact_left_level v ψ
  let H := rankTwoOpenLevel v m
  let Q := K₂ ⧸ H.toSubgroup
  have : CompactSpace K₂ :=
    isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact 2 v)
  let : Fintype Q := Fintype.ofFinite Q
  let cst (u : Q) : ℂ := ψ.val u.out⁻¹
  let rhs := ∑ u : Q, cst u • ρ u.out.val (levelVector v α m)
  have hexp : f = rhs := by
    apply E.injective
    apply Subtype.ext
    funext k
    let ev := compactEval v α k
    change ev f = ev rhs
    change ψ.val k = ev rhs
    rw [show rhs = ∑ u : Q, cst u • ρ u.out.val (levelVector v α m) by rfl,map_sum]
    simp only [map_smul,smul_eq_mul]
    let a : Q := QuotientGroup.mk k⁻¹
    have hmem (u : Q) : k*u.out ∈ H ↔ a = u := by
      conv_rhs => rw [← QuotientGroup.out_eq' u]
      have hh := QuotientGroup.eq (s := H.toSubgroup) (a := k⁻¹) (b := u.out)
      change k*u.out ∈ H.toSubgroup ↔ (QuotientGroup.mk k⁻¹ : Q) = QuotientGroup.mk u.out
      simpa only [inv_inv] using hh.symm
    have ha : ψ.val k = cst a := by
      obtain ⟨h,hh⟩ := QuotientGroup.mk_out_eq_mul H.toSubgroup k⁻¹
      change ψ.val k = ψ.val ((QuotientGroup.mk k⁻¹ : Q).out)⁻¹
      rw [hh,_root_.mul_inv_rev,inv_inv]
      exact (hmψ h.val⁻¹ k (H.inv_mem h.property)).symm
    have hx (u : Q) : ev (ρ u.out.val (levelVector v α m)) = if a = u then 1 else 0 := by
      change (compactExtend v α (rankTwoLevelCompact v m)).val.val (k*u.out).val = _
      rw [compactExtend_at_compact,rankTwoLevelCompact_apply]
      change (if k*u.out ∈ H then (1:ℂ) else 0) = _
      rw [hmem]
      by_cases hu : a = u <;> simp [hu]
    simp_rw [hx,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single a]
    · simpa using ha
    · intro u _ hu
      exact ite_eq_right (Ne.symm hu)
    · simp
  change f ∈ P
  rw [hexp]
  apply P.sum_mem
  intro u _
  apply P.smul_mem
  rw [level_eq_translate_generator v α m hm,map_smul]
  apply P.smul_mem
  have hmul : ρ u.out.val (ρ (levelDiagonal v m).val (flagGenerator v α)) =
      ρ (u.out.val*(levelDiagonal v m).val) (flagGenerator v α) := by
    rw [map_mul]
    rfl
  rw [hmul]
  exact Submodule.subset_span ⟨_,rfl⟩

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
