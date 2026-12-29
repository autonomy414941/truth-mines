/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Frames

/-!
# Covariance, support and smoothness on the matrix quotient
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Top radical and hyperspecial covariance

These actions are on arbitrary matrices, including those outside
the supported orbits.
-/

section

variable {v}

public lemma charge_mul (χ : Scale v) (T : Orders) (u u' : Uppers v) :
    charge v χ T (u*u') = charge v χ T u * charge v χ T u' := by
  simp only [charge,Pi.mul_apply,Upper.first,mul_add,sum_add_distrib,neg_add,
    AddChar.map_add_eq_mul]

namespace Lifts

variable {χ : Scale v} {f : Section v} {F : Bundle v} (h : Lifts χ f F)
include h

public lemma right : compactRight v F := by
  intro T κ w d g k'
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  have he : (fun i => matrixTuple u m k i * (k' i).val) = matrixTuple u m (k*k') := by
    funext i
    simp only [matrixTuple,Pi.mul_apply,Subgroup.coe_mul,mul_assoc]
  rw [he,h,h]

public lemma left : radical v χ F := by
  intro T κ w d g u' hn
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  have he : (fun i => (u' i).val * matrixTuple u m k i) = matrixTuple (u'*u) m k := by
    funext i
    simp only [matrixTuple,Pi.mul_apply,Subgroup.coe_mul,mul_assoc]
  have hu : lastRoot (u'*u) = lastRoot u := by
    funext i
    rw [lastRoot,Pi.mul_apply,Upper.second,hn,zero_add]
    rfl
  rw [he,h,h,value,value,charge_mul,hu]
  split <;> simp [mul_assoc]

end Lifts

public lemma scaled_frame (u : Upper v) (m : B → ℤ)
    (k : ↥(finitePlaceIntegralSubgroup 3 v)) (a : Angular v) (s : LocalField v) :
    ∃ (u' : Upper v) (k' : ↥(finitePlaceIntegralSubgroup 3 v)),
      shear v (-s) * Gn.diag ![1,1,a.val] * (u.val * iwasawaDiagonal v m * k.val) =
        u'.val * iwasawaDiagonal v m * k'.val ∧
      u'.val.val 0 1 = u.val.val 0 1 ∧ u'.val.val 1 2 = a.val.val⁻¹ * u.val.val 1 2 - s := by
  let t : B → (LocalField v)ˣ := ![1,1,a.val]
  have ht : Gn.diag t ∈ finitePlaceIntegralSubgroup 3 v := by
    apply compact_diagonal
    intro i
    fin_cases i
    · exact norm_one
    · exact norm_one
    · exact (Place.mem_subgroup_fin v a.val).mp a.property
  have hc : Gn.diag t * iwasawaDiagonal v m = iwasawaDiagonal v m * Gn.diag t := by
    rw [iwasawaDiagonal,← map_mul,← map_mul,mul_comm t]
  refine ⟨Upper.translate (-s) * Upper.conjugate t u,⟨Gn.diag t,ht⟩*k,?_,?_,?_⟩
  · change shear v (-s) * Gn.diag t * _ = shear v (-s) *
      (Gn.diag t * u.val * (Gn.diag t)⁻¹) * iwasawaDiagonal v m * (Gn.diag t * k.val)
    rw [mul_assoc _ (iwasawaDiagonal v m) (Gn.diag t * k.val),
      ← mul_assoc (iwasawaDiagonal v m),← hc]
    group
  · rw [Upper.first,Upper.translate_first,Upper.conjugate_val]
    change 0 + (1 : LocalField v) * _ * (1 : LocalField v)⁻¹ = _
    simp
  · rw [Upper.second,Upper.translate_second,Upper.conjugate_val]
    change -s + (1 : LocalField v) * _ * a.val.val⁻¹ = _
    ring

public lemma Lifts.frame {χ : Scale v} {f : Section v} {F : Bundle v}
    (h : Lifts χ f F) (hs : spherical v f) : frameInvariant v F := by
  intro T κ w w' d g ε a s hε hu
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  choose u' k' he h₁ h₂ using fun i => scaled_frame (u i) (m i) (k i) (a i) (s i)
  have he' : (fun i => shear v (-s i) * Gn.diag ![1,1,(a i).val] * matrixTuple u m k i) =
      matrixTuple u' m k' := funext he
  let x := Base.read T κ m
  have hc : charge v χ T u' = charge v χ T u := by simp only [charge,h₁]
  have hb : f x w' (lastRoot u') (ε*d + ∑ i, entry v (κ i) (w' i) * s i) =
      f x w (lastRoot u) d := by
    apply hs x w w' _ _ _ _ ε (fun i => (a i).val.val) s 0 hε _ rfl
    intro i
    refine ⟨(Place.mem_subgroup_fin v _).mp (a i).property,(hu i).1,by simp,?_,?_⟩
    · rw [fiber,fiber,entry,entry,(hu i).2]
      ring
    · rw [lastRoot,h₂,Pi.zero_apply,mul_zero,add_zero]
      rfl
  rw [he',h,h,value,value,hc]
  split
  · exact congrArg _ hb
  · rfl

end

/-!
## Support in the affine integral model

The determinant of each matrix is a unit and the actual bottom
two rows have integral entries. For rank three these are the
Plücker tests of Lemma 3.8 in the frame of (3.6.4).
-/

section

variable {v}

open IsUltrametricDist

public lemma unitriangular_det (u : Upper v) : u.val.val.det = 1 := by
  have ht : u.val.val.IsUpperTriangular := by
    intro i j h
    have hij : j < i := h
    rw [Upper.lower u hij.le,ite_eq_right hij.ne']
  rw [Matrix.det_of_isUpperTriangular ht]
  exact prod_eq_one (fun i _ => by rw [Upper.lower u le_rfl,ite_eq_left rfl])

private lemma unit_order_det (v : FinPlace K) (x : Base) (i : B) :
    ‖(iwasawaDiagonal v (x.diagonal i)).val.det‖ = 1 := by
  change ‖(Matrix.diagonal (fun j => power v (x.diagonal i j))).det‖ = 1
  rw [Matrix.det_diagonal,norm_prod,Fin.prod_univ_three,norm_power,norm_power,norm_power,
    ← zpow_add₀ v.step_pos.ne',← zpow_add₀ v.step_pos.ne']
  have h : -x.diagonal i 0 + -x.diagonal i 1 + -x.diagonal i 2 = 0 := by
    change - -((x.a i : ℤ) + x.b i) + -(x.a i : ℤ) + -(x.b i : ℤ) = 0
    ring
  rw [h,zpow_zero]

private lemma row_bound {x : Base} {u : Uppers v} (i : B)
    (hy : ‖lastRoot u i * power v (x.b i)‖ ≤ 1) (j : B) (hj : j ≠ 0) (l : B) :
    ‖((u i).val * iwasawaDiagonal v (x.diagonal i)).val j l‖ ≤ 1 := by
  change ‖((u i).val.val * Matrix.diagonal (fun j => power v (x.diagonal i j))) j l‖ ≤ 1
  rw [Matrix.mul_diagonal]
  by_cases h : l ≤ j
  · rw [Upper.lower _ h]
    split
    next h' =>
      subst l
      rw [one_mul,norm_power]
      apply zpow_le_one_of_nonpos₀ v.one_lt_step.le
      have he := (by decide : ∀ j : B, j ≠ 0 → j = 1 ∨ j = 2) j hj
      rcases he with rfl|rfl
      · change -(x.a i : ℤ) ≤ 0
        omega
      · change -(x.b i : ℤ) ≤ 0
        omega
    next => simp
  · have hj' : j = 1 := (by decide : ∀ j l : B, j ≠ 0 → ¬l ≤ j → j = 1) j l hj h
    have hl : l = 2 := (by decide : ∀ j l : B, j ≠ 0 → ¬l ≤ j → l = 2) j l hj h
    subst j l
    exact hy

public lemma Lifts.integral {χ : Scale v} {f : Section v} {F : Bundle v}
    (h : Lifts χ f F) (hf : supported v f) : integralModel v F := by
  intro T κ w d g hn
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  rw [h,value] at hn
  split at hn
  next he =>
    obtain ⟨_,hd,hy⟩ := hf _ _ _ _ (right_ne_zero_of_mul hn)
    refine ⟨hd,fun i => ?_⟩
    let x := Base.read T κ m
    have hm : m i = x.diagonal i := congrFun he.symm i
    simp only [matrixTuple,hm,Units.val_mul]
    constructor
    · rw [Matrix.det_mul,Matrix.det_mul,unitriangular_det,one_mul,norm_mul,unit_order_det,
        finitePlaceIntegralSubgroup_norm_det v (k i).property,one_mul]
    · intro j hj l
      rw [Matrix.mul_apply]
      apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro a _
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (finitePlaceIntegralEntryNorm v (k i).property a l)).trans
        (row_bound (x := x) (u := u) i (hy i) j hj a)
  next => exact (hn rfl).elim

end

/-!
## Joint local constancy on matrices and fiber coordinates

Fixing a representative gives local constancy in the fiber.
The same representative works in a full compact open coset.
-/

section

variable {v}

namespace Lifts

variable {χ : Scale v} {f : Section v} {F : Bundle v} (h : Lifts χ f F)
include h

private lemma fixed (hf : smooth v f) (T κ : Orders) (g : Groups v) :
    IsLocallyConstant (fun z : Angles v × LocalField v => F T κ z.1 z.2 g) := by
  obtain ⟨u,m,k,rfl⟩ := frame_exists g
  unfold Lifts at h
  simp only [h,value]
  by_cases hm : (Base.read T κ m).diagonal = m
  · simp only [ite_eq_left hm]
    have hc : Continuous (fun z : Angles v × LocalField v => (z.1,lastRoot u,z.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    exact (IsLocallyConstant.const _).mul ((hf _).comp_continuous hc)
  · simp only [ite_eq_right hm]
    exact IsLocallyConstant.const _

public lemma smoothness (hf : smooth v f) : bundleSmooth v F := by
  intro T κ
  rw [IsLocallyConstant.iff_exists_open]
  rintro ⟨w,d,g⟩
  obtain ⟨U,hU,hwd,hf'⟩ :=
    (IsLocallyConstant.iff_exists_open _).mp (h.fixed hf T κ g) (w,d)
  let R : Set (Groups v) := Set.univ.pi fun _ => (finitePlaceIntegralSubgroup 3 v :
    Set (FinitePlaceGL 3 v))
  have hr : IsOpen R := isOpen_set_pi Set.finite_univ
    (fun _ _ => finitePlaceIntegralSubgroup_isOpen 3 v)
  let map : Angles v × LocalField v × Groups v → (Angles v × LocalField v) × Groups v :=
    fun z => ((z.1,z.2.1),g⁻¹ * z.2.2)
  have hc : Continuous map := (continuous_fst.prodMk continuous_snd.fst).prodMk
    (continuous_const.mul continuous_snd.snd)
  refine ⟨map ⁻¹' (U ×ˢ R),(hU.prod hr).preimage hc,⟨hwd,?_⟩,?_⟩
  · change g⁻¹ * g ∈ R
    rw [inv_mul_cancel]
    exact fun _ _ => (finitePlaceIntegralSubgroup 3 v).one_mem
  · rintro ⟨w',d',g'⟩ ⟨hwd',hg'⟩
    let k : CompactFactors v := fun i => ⟨(g i)⁻¹ * g' i,hg' i (Set.mem_univ _)⟩
    have he : (fun i => g i * (k i).val) = g' := funext fun _ => mul_inv_cancel_left _ _
    exact (show F T κ w' d' g' = F T κ w' d' g by
      simpa only [he] using h.right T κ w' d' g k).trans (hf' _ hwd')

end Lifts

end

end TruthMines.Results.TripleProductBasic
