-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealBlockOrbitAlgebra4
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Finite free-coordinate support volumes with precisely the reciprocal root gaps -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "K2" => orthInGL 2
local notation "K4" => orthInGL 4
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "G2" => Gn 2 ℝ

def entryBox2_4 (R : ℝ) : Set M2 := {A | ∀ i j,|A i j| ≤ R}

theorem entryBox2_4_measurable (R : ℝ) : MeasurableSet (entryBox2_4 R) := by
  have he : entryBox2_4 R=⋂ i : Fin 2,⋂ j : Fin 2,(fun A : M2=>|A i j|) ⁻¹' Iic R := by ext A; simp [entryBox2_4]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  have h : Measurable (fun A : M2=>A i j) := (show Continuous (fun A : M2=>A i j) by fun_prop).measurable
  exact (continuous_abs.measurable.comp h) measurableSet_Iic

theorem entryBox2_4_finite (R : ℝ) : realMatrixMeasure 2 (entryBox2_4 R)≠⊤ := by
  have h : entryBox2_4 R=Set.pi univ (fun _ : Fin 2=>Icc (fun _ : Fin 2=>-R) (fun _=>R)) := by
    ext A
    change (∀ i j,|A i j| ≤R)↔∀ i∈(univ:Set (Fin 2)), A i∈Icc (fun _ : Fin 2=>-R) (fun _=>R)
    constructor
    · intro h i hi
      exact ⟨fun j=>(abs_le.mp (h i j)).1,fun j=>(abs_le.mp (h i j)).2⟩
    · intro h i j
      exact abs_le.mpr ⟨(h i (mem_univ i)).1 j,(h i (mem_univ i)).2 j⟩
  rw [h]
  change (volume:Measure (Fin 2→Fin 2→ℝ)) _≠⊤
  exact (isCompact_univ_pi (fun _ : Fin 2=>(isCompact_Icc : IsCompact (Icc (fun _ : Fin 2=>-R) (fun _=>R))))).measure_ne_top

/-- Orthogonal conjugation leaves all entries uniformly bounded on
bounded entry sets. The deliberately generous factor 16 avoids choice
of any matrix norm convention. -/
theorem orthogonal_entry_bound2_4 (k : K2) (A : M2) (R : ℝ) (hR : 0≤R)
    (hA : A∈entryBox2_4 R) : k.val.val*A*(k.val⁻¹).val ∈ entryBox2_4 (4*R) := by
  have hk := (Matrix.mem_orthogonalGroup_iff _ _).mp ((orthInGL_iff _ _).mp k.property)
  have ht : (k.val⁻¹).val=k.val.valᵀ := by
    calc _ = (k.val⁻¹).val*(k.val.val*k.val.valᵀ) := by rw [hk,mul_one]
      _ = _ := by rw [←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul]
  have hb (i j : Fin 2) : |k.val.val i j| ≤1 := by
    have he := congrFun (congrFun hk i) i
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] at he
    have hsq : k.val.val i j^2≤1 := by
      fin_cases j
      · change k.val.val i 0^2≤1
        nlinarith [sq_nonneg (k.val.val i 1)]
      · change k.val.val i 1^2≤1
        nlinarith [sq_nonneg (k.val.val i 0)]
    have hh : |k.val.val i j|^2≤1^2 := by rwa [sq_abs,one_pow]
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hh
  intro i j
  rw [ht,Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ l : Fin 2, (2*R)*1 := by
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul]
      apply mul_le_mul _ (hb j l) (abs_nonneg _) (by positivity)
      rw [Matrix.mul_apply]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ : Fin 2,1*R := by
          apply Finset.sum_le_sum
          intro m hm
          rw [abs_mul]
          exact mul_le_mul (hb i m) (hA m l) (abs_nonneg _) zero_le_one
        _ = 2*R := by simp <;> ring
    _ = 4*R := by simp <;> ring

def splitInternalRegion4 (R d : ℝ) : Set (ℝ×K2) := Icc (-(R/d)) (R/d) ×ˢ univ

theorem splitInternalRegion4_measurable (R d : ℝ) : MeasurableSet (splitInternalRegion4 R d) :=
  measurableSet_Icc.prod MeasurableSet.univ

theorem splitInternalRegion4_measure (R d : ℝ) (hR : 0≤R) (hd : 0<d) :
    splitBlockFreeMeasure4 (splitInternalRegion4 R d)=ENNReal.ofReal (2*R/d) := by
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  rw [splitBlockFreeMeasure4,splitInternalRegion4,Measure.prod_prod,measure_univ,mul_one,Real.volume_Icc]
  congr 1
  ring

theorem splitInternalRegion4_contains (a b : ℝˣ) (q : ℝ×K2) (R : ℝ) (hR : 0≤R)
    (hd : a.val≠b.val)
    (h : ((splitBlockFree4 q)⁻¹*splitGL2_4 a b*splitBlockFree4 q).val∈entryBox2_4 R) :
    q∈splitInternalRegion4 (4*R) |a.val-b.val| := by
  have hh := orthogonal_entry_bound2_4 q.2 _ R hR h
  have he : q.2.val*((splitBlockFree4 q)⁻¹*splitGL2_4 a b*splitBlockFree4 q)*q.2.val⁻¹=
      (realUpper2 q.1)⁻¹*splitGL2_4 a b*realUpper2 q.1 := by unfold splitBlockFree4; group
  have hx := hh 0 1
  rw [←Units.val_mul,←Units.val_mul,he,realUpper2_inv] at hx
  have hval : ((realUpper2 (-q.1)*splitGL2_4 a b*realUpper2 q.1).val) 0 1=
      (a.val-b.val)*q.1 := by
    simp [realUpper2,splitGL2_4,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    ring
  rw [hval,abs_mul] at hx
  exact ⟨abs_le.mp ((le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hd))).mpr (by rwa [mul_comm] : |q.1| *|a.val-b.val|≤4*R)),mem_univ _⟩

def complexInternalRegion4 (L : ℝ) : Set (PositiveScalar4×(ℝ×K2)) :=
  {p | p.1.val≤L ∧ |p.2.1| ≤ Real.sqrt L*p.1.val^(-(1:ℝ)/2)}

theorem complexInternalRegion4_measurable (L : ℝ) : MeasurableSet (complexInternalRegion4 L) := by
  apply (measurableSet_le (measurable_subtype_coe.comp measurable_fst) measurable_const).inter
  have hx : Measurable (fun p : PositiveScalar4×(ℝ×K2)=>p.2.1) := measurable_fst.comp measurable_snd
  have ht : Measurable (fun p : PositiveScalar4×(ℝ×K2)=>p.1.val) := measurable_subtype_coe.comp measurable_fst
  exact measurableSet_le (continuous_abs.measurable.comp hx) (measurable_const.mul (ht.pow_const _))

theorem complexInternalRegion4_measure (L : ℝ) (hL : 0<L) :
    complexBlockFreeMeasure4 (complexInternalRegion4 L)=ENNReal.ofReal (4*L) := by
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  let : SigmaFinite positiveScalarLebesgue4 := positiveScalarLebesgue4_sigmaFinite
  let : SigmaFinite splitBlockFreeMeasure4 := inferInstanceAs
    (SigmaFinite ((volume:Measure ℝ).prod (realCompactHaar 2)))
  rw [complexBlockFreeMeasure4,Measure.prod_apply (complexInternalRegion4_measurable L)]
  let F (t : ℝ) := (Ioc (0:ℝ) L).indicator (fun t=>ENNReal.ofReal (2*Real.sqrt L*t^(-(1:ℝ)/2))) t
  have heq (t : PositiveScalar4) : splitBlockFreeMeasure4 (Prod.mk t ⁻¹' complexInternalRegion4 L)=F t.val := by
    by_cases ht : t.val≤L
    · have hset : Prod.mk t ⁻¹' complexInternalRegion4 L=
          Icc (-(Real.sqrt L*t.val^(-(1:ℝ)/2))) (Real.sqrt L*t.val^(-(1:ℝ)/2)) ×ˢ (univ:Set K2) := by
        ext p
        simp [complexInternalRegion4,ht,abs_le]
      rw [hset,splitBlockFreeMeasure4,Measure.prod_prod,measure_univ,mul_one,Real.volume_Icc]
      change _=(Ioc (0:ℝ) L).indicator (fun t=>ENNReal.ofReal (2*Real.sqrt L*t^(-(1:ℝ)/2))) t.val
      rw [indicator_of_mem (show t.val∈Ioc (0:ℝ) L from ⟨t.property,ht⟩)]
      congr 1
      ring
    · have hset : Prod.mk t ⁻¹' complexInternalRegion4 L=∅ := by ext p; simp [complexInternalRegion4,ht]
      simp [hset,F,ht]
  simp_rw [heq]
  let e : PositiveScalar4→ℝ := Subtype.val
  have he := MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a:=(0:ℝ)))
  change (∫⁻ t,F (e t) ∂positiveScalarLebesgue4)=_
  rw [←he.lintegral_map,positiveScalarLebesgue4,he.map_comap,Subtype.range_coe]
  unfold F
  rw [lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (0:ℝ) L ⊆ Ioi 0 from fun t ht=>ht.1)]
  have hInt : IntegrableOn (fun t : ℝ=>2*Real.sqrt L*t^(-(1:ℝ)/2)) (Ioc 0 L) := by
    apply Integrable.const_mul
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ)< -(1:ℝ)/2))
  rw [←ofReal_integral_eq_lintegral_ofReal hInt
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht=>mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)),
    ←intervalIntegral.integral_of_le hL.le,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(1:ℝ)/2))]
  congr 1
  norm_num [show -(1:ℝ)/2+1=1/2 by ring,Real.zero_rpow,←Real.sqrt_eq_rpow]
  nlinarith [Real.sq_sqrt hL.le]

theorem complexInternalRegion4_contains (z : ℂˣ) (q : PositiveScalar4×(ℝ×K2))
    (R : ℝ) (hR : 0≤R) (hy : z.val.im≠0)
    (h : ((complexBlockFree4 q)⁻¹*complexGL2_4 z*complexBlockFree4 q).val∈entryBox2_4 R) :
    q∈complexInternalRegion4 (R/|z.val.im|) := by
  let y := z.val.im
  let t := q.1.val
  let x := q.2.1
  let k := q.2.2
  have h1 : 0 < |y| := abs_pos.mpr hy
  have ht : 0<t := q.1.property
  have hs : |y*k.val.val.det| = |y| := by rw [abs_mul,realBlockDetAbs4,mul_one]
  have he : (complexBlockFree4 q)⁻¹*complexGL2_4 z*complexBlockFree4 q=
      complexBlockConj4 z k t ht x := rfl
  have hc := complexBlockConj4_entries z k t ht x
  rw [he,hc] at h
  have hlow := h 1 0
  change |y*k.val.val.det*t| ≤R at hlow
  rw [abs_mul,hs,abs_of_pos ht] at hlow
  have hup := h 0 1
  change |-(y*k.val.val.det)/t-(y*k.val.val.det)*t*x^2| ≤R at hup
  have hval : -(y*k.val.val.det)/t-(y*k.val.val.det)*t*x^2=-(y*k.val.val.det)*(t⁻¹+t*x^2) := by ring
  rw [hval,abs_mul,abs_neg,hs,abs_of_nonneg (by positivity : 0≤t⁻¹+t*x^2)] at hup
  have hL : 0≤R/|y| := div_nonneg hR h1.le
  have hxx : t*x^2≤R/|y| := (le_div_iff₀ h1).mpr (by
    calc t*x^2*|y| ≤ (t⁻¹+t*x^2)*|y| := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (inv_nonneg.mpr ht.le)) h1.le
      _ ≤ R := by rwa [mul_comm])
  refine ⟨(le_div_iff₀ h1).mpr (by rwa [mul_comm]),?_⟩
  have hrr : (Real.sqrt (R/|y|)*t^(-(1:ℝ)/2))^2=R/|y|/t := by
    rw [mul_pow,Real.sq_sqrt hL,←Real.rpow_mul_natCast ht.le]
    norm_num [show -(1:ℝ)/2*2= -1 by ring,Real.rpow_neg_one,div_eq_mul_inv]
  apply (sq_le_sq₀ (abs_nonneg x) (by positivity : 0≤Real.sqrt (R/|y|)*t^(-(1:ℝ)/2))).mp
  rw [sq_abs,hrr]
  exact (le_div_iff₀ ht).mpr (by rwa [mul_comm])

end TruthMines.Results.GL4BeyondEndoscopy
