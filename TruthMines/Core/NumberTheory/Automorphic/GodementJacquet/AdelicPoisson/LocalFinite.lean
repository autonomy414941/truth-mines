-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.Poisson
import Mathlib.MeasureTheory.Integral.Pi

/-! # Fourier inversion for arbitrary compact locally constant vectors

The true product Haar and scalar arithmetic character give the vector Fourier transform.
A compactly supported locally constant function on the ultrametric product is a finite
linear combination of compact open cubes.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set Filter NumberField Topology Metric Function
open TruthMines.Core.NumberTheory.Arith
open scoped ENNReal Classical

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

noncomputable section

variable {I K : Type*} [Fintype I] [Field K] [NumberField K]

abbrev localVecMeasure (v : Place K) : Measure (I → v.Completion) :=
  Measure.pi (fun _ => v.dx)

def localVecFourier (v : Place K) (f : (I → v.Completion) → ℂ)
    (y : I → v.Completion) : ℂ :=
  ∫ x, f x * v.psi (-(∑ i, y i * x i)) ∂(localVecMeasure v)

private lemma psi_sum (v : Place K) (a : I → v.Completion) :
    v.psi (-(∑ i, a i)) = ∏ i, v.psi (-a i) := by
  have h (S : Finset I) : v.psi (∑ i ∈ S, -a i) = ∏ i ∈ S, v.psi (-a i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
  simpa only [Finset.sum_neg_distrib] using h Finset.univ

theorem localVecFourier_product (v : Place K) (f : I → v.Completion → ℂ) (y : I → v.Completion) :
    localVecFourier v (fun x => ∏ i, f i (x i)) y = ∏ i, v.fourier (f i) (y i) := by
  unfold localVecFourier
  simp_rw [psi_sum, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (fun i x => f i x * v.psi (-(y i * x)))

variable (v : Place K)

def CompactLocallyConstant (f : (I → v.Completion) → ℂ) : Prop :=
  IsLocallyConstant f ∧ HasCompactSupport f

lemma CompactLocallyConstant.integrable {f : (I → v.Completion) → ℂ}
    (hf : CompactLocallyConstant v f) : Integrable f (localVecMeasure v) :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

omit [Fintype I] in
lemma CompactLocallyConstant.scale {f : (I → v.Completion) → ℂ}
    (hf : CompactLocallyConstant v f) (z : ℂ) : CompactLocallyConstant v (fun x => z * f x) :=
  ⟨hf.1.comp (z * ·), hf.2.mul_left (f := fun _ => z)⟩

omit [Fintype I] in
lemma CompactLocallyConstant.add {f g : (I → v.Completion) → ℂ}
    (hf : CompactLocallyConstant v f) (hg : CompactLocallyConstant v g) :
    CompactLocallyConstant v (f + g) := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma CompactLocallyConstant.product {f : I → v.Completion → ℂ}
    (hf : ∀ i, IsLocallyConstant (f i) ∧ HasCompactSupport (f i)) :
    CompactLocallyConstant v (fun x => ∏ i, f i (x i)) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h (i : I) : ∀ᶠ y in 𝓝 x, f i (y i) = f i (x i) :=
      ((continuous_apply i).tendsto x).eventually
        (((IsLocallyConstant.iff_eventually_eq (f i)).mp (hf i).1) (x i))
    filter_upwards [eventually_all.mpr h] with y hy
    exact Finset.prod_congr rfl fun i _ => hy i
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi (s := fun i => tsupport (f i)) fun i => (hf i).2) ?_
    intro x hx
    apply Set.mem_pi.mpr
    intro i _
    apply subset_tsupport
    intro h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) h)

private lemma localVecFourier_add {f g : (I → v.Completion) → ℂ}
    (hf : Integrable f (localVecMeasure v)) (hg : Integrable g (localVecMeasure v))
    (y : I → v.Completion) :
    localVecFourier v (f + g) y = localVecFourier v f y + localVecFourier v g y := by
  have hψ : Continuous (fun x : I → v.Completion => v.psi (-(∑ i, y i * x i))) := by
    exact v.continuous_psi.comp ((continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i)).neg)
  unfold localVecFourier
  simp only [Pi.add_apply, add_mul]
  exact integral_add (hf.mono (hf.1.mul hψ.aestronglyMeasurable) (by simp))
    (hg.mono (hg.1.mul hψ.aestronglyMeasurable) (by simp))

private lemma localVecFourier_scale (f : (I → v.Completion) → ℂ) (z : ℂ) (y : I → v.Completion) :
    localVecFourier v (fun x => z * f x) y = z * localVecFourier v f y := by
  simp only [localVecFourier, mul_assoc, integral_const_mul]

variable (w : FinPlace K)

local notation "F" => Place.Completion (Place.fin w)

private lemma cube_isOpen (x : I → F) {r : ℝ} (hr : 0 < r) : IsOpen (closedBall x r) := by
  rw [closedBall_pi _ hr.le]
  exact isOpen_set_pi (Set.finite_univ) fun i _ => (IsUltrametricDist.isClopen_closedBall (x i) hr.ne').isOpen

private lemma finiteVec_induction {p : ((I → F) → ℂ) → Prop} {f : (I → F) → ℂ}
    (hf : CompactLocallyConstant (Place.fin w) f) (zero : p 0)
    (add : ∀ g h, p g → p h → p (g+h))
    (ballCase : ∀ (x : I → F) (r : ℝ), 0 < r → ∀ z : ℂ,
      p ((closedBall x r).indicator (fun _ => z))) : p f := by
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric hf.2 hf.1.isOpen_fiber
    (fun x _ => mem_iUnion.mpr ⟨f x,rfl⟩)
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrd : r < δ := half_lt_self hδ
  let J := {s : Set (I → F) // ∃ x z, s = closedBall x r ∧ ∀ y ∈ s, f y = z}
  let U : J → Set (I → F) := Subtype.val
  have op (j : J) : IsOpen (U j) := by
    obtain ⟨_,x,z,rfl,-⟩ := j
    exact cube_isOpen w x hr
  have cover : tsupport f ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨z,hz⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨_,x,z,rfl,fun y hy => hz (closedBall_subset_ball hrd hy)⟩,
      mem_closedBall_self hr.le⟩
  obtain ⟨t,ht⟩ := hf.2.elim_finite_subcover U op cover
  have disj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    rintro ⟨_,x,z,rfl,_⟩ ⟨_,y,z',rfl,_⟩ ne
    apply Set.disjoint_left.2
    intro a hx hy
    apply ne
    apply Subtype.ext
    change closedBall x r = closedBall y r
    change a ∈ closedBall x r at hx
    change a ∈ closedBall y r at hy
    rw [closedBall_pi x hr.le] at hx
    rw [closedBall_pi y hr.le] at hy
    rw [closedBall_pi x hr.le, closedBall_pi y hr.le]
    apply congrArg (Set.pi (Set.univ : Set I))
    funext i
    rw [IsUltrametricDist.closedBall_eq_of_mem (hx i (Set.mem_univ _)),
      IsUltrametricDist.closedBall_eq_of_mem (hy i (Set.mem_univ _))]
  have expansion : f = ∑ j ∈ t, (U j).indicator f := by
    ext x
    simp only [Finset.sum_apply]
    rcases em (∃ j ∈ t, x ∈ U j) with ⟨j, hj, hx⟩ | hx
    · symm
      calc
        _ = (U j).indicator f x := by
          refine Finset.sum_eq_single_of_mem j hj ?_
          intro k _ hkj
          exact Set.indicator_of_notMem
            (fun h => Set.disjoint_left.mp (disj hkj) h hx) _
        _ = f x := Set.indicator_of_mem hx _
    · have notCell (j : J) (hj : j ∈ t) : x ∉ U j := fun h => hx ⟨j, hj, h⟩
      have vanish : f x = 0 := by
        by_contra hx'
        obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp (ht (subset_tsupport f hx'))
        exact notCell j hj h
      rw [vanish]
      symm
      exact Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (notCell j hj) _
  rw [expansion]
  apply Finset.sum_induction _ p add zero
  rintro ⟨_,x,z,rfl,hz⟩ _
  change p ((closedBall x r).indicator f)
  rw [indicator_congr hz]
  exact ballCase x r hr z

private lemma closedBall_indicator_eq (x y : I → F) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (closedBall x r).indicator (fun _ => z) y =
      z * ∏ i, (closedBall (x i) r).indicator (fun _ => (1 : ℂ)) (y i) := by
  by_cases h : y ∈ closedBall x r
  · have h' (i : I) : y i ∈ closedBall (x i) r :=
      (closedBall_pi x hr.le ▸ h) i (Set.mem_univ _)
    simp [h, h']
  · have h' : ∃ i : I, y i ∉ closedBall (x i) r := by
      contrapose! h
      rw [closedBall_pi _ hr.le]
      exact Set.mem_pi.mpr fun i _ => h i
    obtain ⟨i,hi⟩ := h'
    rw [indicator_of_notMem h, Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), mul_zero]

theorem finiteVec_inversion {f : (I → F) → ℂ} (hf : CompactLocallyConstant (Place.fin w) f) :
    CompactLocallyConstant (Place.fin w) (localVecFourier (Place.fin w) f) ∧
    ∀ x, localVecFourier (Place.fin w) (localVecFourier (Place.fin w) f) x = f (-x) := by
  let v := Place.fin w
  let p (f : (I → F) → ℂ) : Prop :=
    CompactLocallyConstant v f ∧ CompactLocallyConstant v (localVecFourier v f) ∧
      ∀ x, localVecFourier v (localVecFourier v f) x = f (-x)
  have hp : p f := by
    apply finiteVec_induction w hf
    · have e : localVecFourier v (0 : (I → F) → ℂ) = 0 := by ext; simp [localVecFourier]
      simp only [p, e]
      exact ⟨⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩,
        ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩, fun _ => rfl⟩
    · intro f g hf hg
      have h₁ : localVecFourier v (f+g) = localVecFourier v f + localVecFourier v g :=
        funext (localVecFourier_add v hf.1.integrable hg.1.integrable)
      refine ⟨hf.1.add _ hg.1, h₁.symm ▸ hf.2.1.add _ hg.2.1, ?_⟩
      intro x
      rw [h₁, localVecFourier_add v hf.2.1.integrable hg.2.1.integrable, hf.2.2 x, hg.2.2 x]
      rfl
    · intro x r hr z
      let f₁ (i : I) := (closedBall (x i) r).indicator (fun _ => (1 : ℂ))
      have h₁ (i : I) : v.Test (f₁ i) :=
        Place.test_indicator (isCompact_closedBall ..)
          (IsUltrametricDist.isClopen_closedBall _ hr.ne').isOpen _
      have h₂ (i : I) : v.Test (v.fourier (f₁ i)) := (h₁ i).fourier
      have he : (closedBall x r).indicator (fun _ => z) = fun y => z * ∏ i, f₁ i (y i) :=
        funext fun y => closedBall_indicator_eq w x y hr z
      rw [he]
      have hh (g : I → F → ℂ) :
          localVecFourier v (fun y => z * ∏ i, g i (y i)) =
            fun y => z * ∏ i, v.fourier (g i) (y i) := by
        ext y
        rw [localVecFourier_scale, localVecFourier_product]
      refine ⟨(CompactLocallyConstant.product v h₁).scale _ z, ?_, ?_⟩
      · rw [hh]
        exact (CompactLocallyConstant.product v h₂).scale _ z
      · rw [hh, hh]
        intro y
        simp_rw [Place.Test.fourier_fourier (h₁ _)]
        rfl
  exact hp.2


end

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

end
