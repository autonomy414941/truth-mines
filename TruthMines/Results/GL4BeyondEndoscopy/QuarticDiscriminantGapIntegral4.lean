-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticRootGapBounds4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticVietaAllSignatures4
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Genuine singular gap majorants on every real quartic chart -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V4" => Fin 4→ℝ

def fullDisc4 (x : V4) : ℝ := quarticDiscPoly (fun i : Fin 3=>x i.castSucc) (x 3)

theorem fullQuarticDisc_split4 (a b c d : ℝ) :
    fullDisc4 (fullQuarticVieta4 false false ![a,b,c,d])=
      (splitVandermonde4 ![a,b,c,d])^2 := by
  simp [fullDisc4,fullQuarticVieta4,quarticPairCoeff4,quadraticRootPair4,
    quadraticProductCoeff4,quarticDiscPoly,splitVandermonde4]
  ring

theorem fullQuarticDisc_mixed4 (a b r y : ℝ) :
    fullDisc4 (fullQuarticVieta4 false true ![a,b,r,y])=
      -(2*y*(a-b)*((a-r)^2+y^2)*((b-r)^2+y^2))^2 := by
  simp [fullDisc4,fullQuarticVieta4,quarticPairCoeff4,quadraticRootPair4,
    quadraticProductCoeff4,quarticDiscPoly]
  ring

theorem fullQuarticDisc_elliptic4 (a y b v : ℝ) :
    fullDisc4 (fullQuarticVieta4 true true ![a,y,b,v])=
      (4*y*v*((a-b)^2+(y-v)^2)*((a-b)^2+(y+v)^2))^2 := by
  simp [fullDisc4,fullQuarticVieta4,quarticPairCoeff4,quadraticRootPair4,
    quadraticProductCoeff4,quarticDiscPoly]
  ring

def halfBoxRpow4 (R q : ℝ) : ℝ→ℝ := (Icc 0 R).indicator fun x=>x^q

def boxAbsRpow4 (R q : ℝ) (x : ℝ) : ℝ :=
  halfBoxRpow4 R q x+halfBoxRpow4 R q (-x)

theorem halfBoxRpow4_nonneg (R q x : ℝ) : 0≤halfBoxRpow4 R q x := by
  unfold halfBoxRpow4
  by_cases h : x∈Icc (0:ℝ) R
  · rw [indicator_of_mem h]
    exact Real.rpow_nonneg h.1 _
  · rw [indicator_of_notMem h]

theorem boxAbsRpow4_nonneg (R q x : ℝ) : 0≤boxAbsRpow4 R q x :=
  add_nonneg (halfBoxRpow4_nonneg R q x) (halfBoxRpow4_nonneg R q (-x))

theorem absRpow_le_boxAbsRpow4 (R q x : ℝ) (hx : |x| ≤R) :
    |x| ^ q≤boxAbsRpow4 R q x := by
  unfold boxAbsRpow4
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx ⊢
    have hm : x∈Icc (0:ℝ) R:=⟨h,hx⟩
    rw [show halfBoxRpow4 R q x=x^q from indicator_of_mem hm _]
    exact le_add_of_nonneg_right (halfBoxRpow4_nonneg R q (-x))
  · rw [abs_of_nonpos h] at hx ⊢
    have hm : -x∈Icc (0:ℝ) R:=⟨neg_nonneg.mpr h,hx⟩
    rw [show halfBoxRpow4 R q (-x)=(-x)^q from indicator_of_mem hm _]
    exact le_add_of_nonneg_left (halfBoxRpow4_nonneg R q x)

theorem integrable_halfBoxRpow4 (R q : ℝ) (hR : 0≤R) (hq : -1<q) :
    Integrable (halfBoxRpow4 R q) := by
  rw [halfBoxRpow4,integrable_indicator_iff measurableSet_Icc]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mp
    (intervalIntegral.intervalIntegrable_rpow' hq)

theorem integrable_boxAbsRpow4 (R q : ℝ) (hR : 0≤R) (hq : -1<q) :
    Integrable (boxAbsRpow4 R q) := by
  have h := integrable_halfBoxRpow4 R q hR hq
  exact h.add ((measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable h)

def rootGapMajorant4 (R q : ℝ) (x : V4) : ℝ :=
  ∏ i : Fin 4, boxAbsRpow4 R (if i=0 then 0 else q) (x i)

theorem rootGapMajorant4_nonneg (R q : ℝ) (x : V4) :
    0≤rootGapMajorant4 R q x :=
  Finset.prod_nonneg fun i _=>boxAbsRpow4_nonneg _ _ _

theorem integrable_rootGapMajorant4 (R q : ℝ) (hR : 0≤R) (hq : -1<q) :
    Integrable (rootGapMajorant4 R q) volume := by
  apply Integrable.fintype_prod
  intro i
  apply integrable_boxAbsRpow4 R _ hR
  split_ifs <;> linarith

/-- The product bound is stable under every invertible linear coordinate
change, in particular the consecutive gap matrices of all three signatures. -/
theorem integrable_rootGapMajorant4_comp (R q : ℝ) (hR : 0≤R) (hq : -1<q)
    (L : Matrix (Fin 4) (Fin 4) ℝ) (hL : L.det≠0) :
    Integrable (fun x : V4=>rootGapMajorant4 R q (L*ᵥx)) volume := by
  let T := Matrix.toLin' L
  have hM : Measurable T := T.continuous_on_pi.measurable
  have hi : Integrable (rootGapMajorant4 R q) (Measure.map T volume) := by
    rw [show Measure.map T volume=ENNReal.ofReal |L.det⁻¹| • (volume:Measure V4) from
      Real.map_matrix_volume_pi_eq_smul_volume_pi hL]
    exact (integrable_rootGapMajorant4 R q hR hq).smul_measure ENNReal.ofReal_ne_top
  exact hi.comp_aemeasurable hM.aemeasurable

/-- The exact product bound after replacing the three independent gaps
by their signed linear coordinates. -/
theorem rootGapMajorant4_dominates (R q : ℝ) (x : V4) (hx : ∀ i,|x i| ≤R) :
    (|x 1| * |x 2| * |x 3|)^q≤rootGapMajorant4 R q x := by
  rw [Real.mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _),rootGapMajorant4,Fin.prod_univ_four]
  have h₀ : 1≤boxAbsRpow4 R 0 (x 0) := by
    simpa using absRpow_le_boxAbsRpow4 R 0 (x 0) (hx 0)
  simp only [Fin.isValue,ite_true,show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,
    show (3:Fin 4)≠0 by decide,ite_false]
  calc
    _ = 1*(|x 1| ^ q)*(|x 2| ^ q)*(|x 3| ^ q) := by ring
    _ ≤ _ := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul h₀ (absRpow_le_boxAbsRpow4 R q (x 1) (hx 1))
            (Real.rpow_nonneg (abs_nonneg _) _) (boxAbsRpow4_nonneg R 0 (x 0))
        · exact absRpow_le_boxAbsRpow4 R q (x 2) (hx 2)
        · exact Real.rpow_nonneg (abs_nonneg _) _
        · exact mul_nonneg (boxAbsRpow4_nonneg R 0 (x 0)) (boxAbsRpow4_nonneg R q (x 1))
      · exact absRpow_le_boxAbsRpow4 R q (x 3) (hx 3)
      · exact Real.rpow_nonneg (abs_nonneg _) _
      · exact mul_nonneg (mul_nonneg (boxAbsRpow4_nonneg R 0 (x 0)) (boxAbsRpow4_nonneg R q (x 1)))
          (boxAbsRpow4_nonneg R q (x 2))

end TruthMines.Results.GL4BeyondEndoscopy
