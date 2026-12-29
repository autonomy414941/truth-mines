/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.RootMatrices
public import TruthMines.Results.TripleProductBasic.GroupValue
public import TruthMines.Results.TripleProductBasic.MatrixSupport
public import TruthMines.Results.TripleProductBasic.PhysicalSmooth
public import TruthMines.Results.TripleProductBasic.PhysicalSupport

/-!
# Reading the bundle and compact root tests from the physical section
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Recovering the bundle from an arbitrary integral spherical section
-/

section

variable {v} {b : Physical v} {χ : Scale v}

public structure PhysicalData (χ : Scale v) (b : Physical v) : Prop where
  regular : physicalSmooth v b
  compact : physicalCompact v b
  support : physicalSupport v b
  character : physicalRadical v χ b

public lemma turn_value (hb : physicalCompact v b) (p : Ambient v)
    (r : Rotation v) (g : Groups v) : b (turn v p r) g = b p (block v r * g) := by
  have he := hb p r (block v r * g) 1
  simpa only [Pi.mul_apply,inv_mul_cancel_left,Pi.one_apply,Subgroup.coe_one,mul_one] using he

public lemma nonnegative_orders (hb : physicalSupport v b) {T κ : Levels}
    {w : Angles v} {d : LocalField v} {g : Groups v} (h : b (coordinates v T κ w d) g ≠ 0) :
    0 ≤ T ∧ 0 ≤ κ := by
  obtain ⟨_,ht,hk,_⟩ := hb _ _ h
  constructor
  · intro i
    have ha : ‖power v (T i)‖ ≤ 1 := ht i 0
    rw [norm_power,← zpow_zero v.step,step_cmp] at ha
    exact neg_nonpos.mp ha
  · intro i
    have ha := hk (tip i)
    rw [coordinate_tip,norm_entry,← zpow_zero v.step,step_cmp] at ha
    exact neg_nonpos.mp ha

public lemma read_extension (hb : physicalSupport v b) (hc : physicalCompact v b) :
    Extends (normalized v b) b := by
  constructor
  · intro T κ w d r g
    rw [turn_value hc,prolong]
    split
    next h =>
      have hn : (rootQ v : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (rootQ_pos v)).ne'
      simp only [normalized,Int.toNat_of_nonneg (h.1 _),Int.toNat_of_nonneg (h.2 _),
        _root_.zpow_neg,inv_mul_cancel_left₀ (zpow_ne_zero _ hn)]
    next h =>
      by_contra hn
      exact h (nonnegative_orders hb hn)
  · intro p g hp
    by_contra hn
    exact hp (hb _ _ hn).1

public lemma read_right (hc : physicalCompact v b) : compactRight v (normalized v b) := by
  intro T κ w d g k
  rw [normalized,normalized]
  have ht := hc (coordinates v (fun i => T i) (fun i => κ i) w d) 1 g k
  simp only [turn_one,block_one,Pi.one_apply,inv_one,one_mul] at ht
  rw [ht]

public lemma read_radical (hr : physicalRadical v χ b) :
    radical v (opposite v χ) (normalized v b) := by
  intro T κ w d g u hu
  rw [normalized,hr _ _ _ hu,normalized,TruthMines.Results.TripleProductBasic.charge,
    inverse_phase,mul_left_comm]
  simp only [coordinates,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    zero_mul,add_zero]
  rfl

public lemma read_model (hb : physicalSupport v b) : integralModel v (normalized v b) := by
  intro T κ w d g hn
  rw [normalized] at hn
  obtain ⟨_,_,ha,hg⟩ := hb _ _ (right_ne_zero_of_mul hn)
  exact ⟨by simpa only [coordinate_top] using ha top,hg⟩

end

/-!
## Restriction to the triangular chart without assuming chart regularity
-/

section

variable {v} {b : Physical v} {F : Bundle v} {ξ : Scale v}

public lemma read_smooth (hr : physicalSmooth v b) :
    smooth v (restriction v (normalized v b)) := by
  intro x
  let p : Domain v → Ambient v := fun z =>
    coordinates v (fun i => x.T i) (fun i => x.κ i) z.1 z.2.2
  have hp : Continuous p :=
    continuous_coordinates _ _ continuous_fst continuous_snd.snd
  have ho (z) : p z ∈ openOrbit v :=
    ⟨_,_,_,_,1,(turn_one (p z)).symm⟩
  let g : Domain v → Groups v := fun z i =>
    shear v (z.2.1 i) * iwasawaDiagonal v (x.diagonal i)
  have hg : Continuous g := by
    have hy : Continuous (shear v) := continuous_root v _ _ (by decide)
    exact continuous_pi fun i =>
      (hy.comp ((continuous_apply i).comp continuous_snd.fst)).mul continuous_const
  exact (IsLocallyConstant.const _).mul
    (hr.comp_continuous ((hp.subtype_mk ho).prodMk hg))

public lemma matrix_level {m : Exponents} {u : Uppers v} {T κ : Orders}
    {w : Angles v} {d : LocalField v} (h : integralModel v F)
    (hn : F T κ w d (matrixTuple u m 1) ≠ 0) :
    (Base.read T κ m).diagonal = m := by
  have he (i) := (h _ _ _ _ _ hn).2 i
  funext i
  have hd := (he i).1
  have hu := (he i).2
  simp only [matrixTuple,Pi.one_apply,Subgroup.coe_one,mul_one,Units.val_mul] at hd hu
  have h₀ : m i 0 + m i 1 + m i 2 = 0 := by
    rw [Matrix.det_mul,unitriangular_det,one_mul] at hd
    change ‖(Matrix.diagonal (fun j => power v (m i j))).det‖ = 1 at hd
    rw [Matrix.det_diagonal,norm_prod,Fin.prod_univ_three,norm_power,norm_power,norm_power,
      ← zpow_add₀ v.step_pos.ne',← zpow_add₀ v.step_pos.ne',← zpow_zero v.step] at hd
    have hi := (step_cmp v _ _).mp hd.le
    have hj := (step_cmp v _ _).mp hd.ge
    omega
  have hl (j : B) (hj : j ≠ 0) : 0 ≤ m i j := by
    have hb := hu j hj j
    change ‖((u i).val.val * Matrix.diagonal (fun l => power v (m i l))) j j‖ ≤ 1 at hb
    rw [Matrix.mul_diagonal,Upper.lower _ le_rfl,ite_eq_left rfl,one_mul,norm_power,
      ← zpow_zero v.step,step_cmp] at hb
    omega
  funext j
  have h₁ := hl 1 (by decide)
  have h₂ := hl 2 (by decide)
  fin_cases j <;> simp [Base.diagonal,Base.read] <;> omega

public lemma read_chart (hr : compactRight v F) (hu : radical v ξ F)
    (hi : integralModel v F) : Lifts ξ (restriction v F) F := by
  intro T κ w d u m k
  have he : matrixTuple u m k = fun i => matrixTuple u m 1 i * (k i).val := by
    funext i
    simp [matrixTuple]
  rw [he,hr,value]
  split
  next hm =>
    let r := fun i => Upper.translate (lastRoot u i)
    let a : Uppers v := u * r⁻¹
    have ha (i) : (a i).val.val 1 2 = 0 := by
      simp only [a,r,Pi.mul_apply,Pi.inv_apply,Upper.second,Upper.second_inv,
        Upper.translate_second,lastRoot,add_neg_cancel]
    have hq : TruthMines.Results.TripleProductBasic.charge v ξ T a =
        TruthMines.Results.TripleProductBasic.charge v ξ T u := by
      simp only [TruthMines.Results.TripleProductBasic.charge,a,r,Pi.mul_apply,Pi.inv_apply,
        Upper.first,Upper.first_inv,Upper.translate_first,neg_zero,add_zero]
    let g : Groups v := fun i => shear v (lastRoot u i) * iwasawaDiagonal v (m i)
    have hg : matrixTuple u m 1 = fun i => (a i).val * g i := by
      funext i
      change (u i).val * iwasawaDiagonal v (m i) * 1 = (u i).val * (r i).val⁻¹ *
        ((r i).val * iwasawaDiagonal v (m i))
      group
    rw [restriction,hm,hg,hu _ _ _ _ _ _ ha,hq]
    rfl
  next hm =>
    by_contra hn
    exact hm (matrix_level hi hn)

end

/-!
## The two simple roots in the compact stabilizer of a diagonal
-/

section

variable {v}

open TruthMines.Core.NumberTheory.Automorphic.Intertwining

private def firstRoot (s : LocalField v) : Upper v := by
  refine ⟨Matrix.GeneralLinearGroup.transvection (0 : B) 1 (by decide) s,?_⟩
  rw [← Whittaker.Exhaustion.longestInversion_eq_upperUnipotent]
  exact (Whittaker.Genericity.upperUnipotentRoot (by decide : (0 : B) < 1) s).property

public lemma compact_root {n : ℕ} {i j : Fin n} (h : i ≠ j) {a : LocalField v} (ha : ‖a‖ ≤ 1) :
    Matrix.GeneralLinearGroup.transvection i j h a ∈ finitePlaceIntegralSubgroup n v :=
  transvection_mem_integralSubgroup (Place.fin v).subring h ((Place.mem_subring_fin v _).mpr ha)

public lemma compact_pair {s t : LocalField v} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    ∃ a : Upper v, a.val ∈ finitePlaceIntegralSubgroup 3 v ∧
      a.val.val 0 1 = s ∧ a.val.val 1 2 = t := by
  refine ⟨firstRoot s * Upper.translate t,Subgroup.mul_mem _
    (compact_root (by decide : (0 : B) ≠ 1) hs) (compact_root (by decide : (1 : B) ≠ 2) ht),
    ?_,?_⟩
  · rw [Upper.first,Upper.translate_first,add_zero]
    change Matrix.transvection (0 : B) 1 s 0 1 = s
    simp [Matrix.transvection]
  · rw [Upper.second,Upper.translate_second]
    change Matrix.transvection (0 : B) 1 s 1 2 + t = t
    simp [Matrix.transvection]

public lemma compact_shift (m : B → ℤ) {s t : LocalField v} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    ∃ (a : Upper v) (k : ↥(finitePlaceIntegralSubgroup 3 v)),
      a.val * iwasawaDiagonal v m = iwasawaDiagonal v m * k.val ∧
      a.val.val 0 1 = power v (m 0 - m 1) * s ∧ a.val.val 1 2 = power v (m 1 - m 2) * t := by
  obtain ⟨a,ha,h₁,h₂⟩ := compact_pair hs ht
  let b : B → (LocalField v)ˣ := fun i => v.uniformizer ^ m i
  refine ⟨Upper.conjugate b a,⟨a.val,ha⟩,Upper.conjugate_mul b a,?_,?_⟩
  · rw [Upper.conjugate_val,h₁,sub_eq_add_neg,power_add,power_neg,mul_right_comm]
    rfl
  · rw [Upper.conjugate_val,h₂,sub_eq_add_neg,power_add,power_neg,mul_right_comm]
    rfl

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
