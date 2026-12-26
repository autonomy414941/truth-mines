/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.WeightedCuspidalGraph

/-! # The genuine right action on complete weighted rapid cusp spaces -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open scoped Classical ENNReal BoundedContinuousFunction
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G" => AdelicGL (n+1) K
local notation "G₁" => normOneGL (n+1) K
local notation "L" => lp (fun _ : normOneGL (n+1) K=>ℂ) ∞
local notation "H" => multiplicativeQuotientHeight
local notation "p₁" => normOneProjection (Nat.succ_pos n)

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "B" => boundedConstituent χ μ S
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
local notation "ρ" => boundedConstituentAction χ μ (Nat.succ_pos n) S hS

/-- The exact polynomial operator bound furnished by the arithmetic
height of the norm-one part of an adelic group element. -/
def weightedTranslateBound (k : ℕ) (a : G) : ℝ :=
  multiplicativeGLHeight (p₁ a)⁻¹.val ^ k

theorem one_le_weightedTranslateBound (k : ℕ) (a : G) : 1≤weightedTranslateBound k a :=
  one_le_pow₀ (one_le_multiplicativeGLHeight _)

theorem quotientHeight_le_translated (a : G) (g : G₁) :
    H g.val≤H (g*p₁ a).val*multiplicativeGLHeight (p₁ a)⁻¹.val := by
  have h := multiplicativeQuotientHeight_right_mul (g*p₁ a).val (p₁ a)⁻¹.val
  have he : (g*p₁ a).val*(p₁ a)⁻¹.val=g.val := by
    change (g.val*(p₁ a).val)*(p₁ a).val⁻¹=g.val
    group
  rwa [he] at h

/-- Actual fixed-central-character representatives undergo the norm-one
translation with no additional modulus in the absolute value. -/
theorem norm_boundedConstituentAction_eval (a : G) (f : B) (g : G₁) :
    ‖(ρ a f).val.val g.val‖=‖f.val.val (g*p₁ a).val‖ := by
  let b := p₁ a
  let t := Real.log (determinantModulus (n+1) K a)
  have ha : a=b.val*splitCenter (n+1) t :=
    ((normOneCenterHomeomorph (Nat.succ_pos n)).symm_apply_apply a).symm
  change ‖f.val.val (g.val*a)‖=‖f.val.val (g.val*b.val)‖
  rw [ha,←mul_assoc,f.property.1.1 (g.val*b.val) t,norm_mul,Circle.norm_coe,one_mul]

theorem norm_weightedCuspEval_translate_le (k : ℕ) (a : G) (f : B) (g : G₁) :
    ‖weightedCuspEval μ χ S k (ρ a f) g‖≤
      weightedTranslateBound k a*‖weightedCuspEval μ χ S k f (g*p₁ a)‖ := by
  rw [norm_weightedCuspEval,norm_boundedConstituentAction_eval μ χ S hS,
    norm_weightedCuspEval]
  calc
    _ ≤ (H (g*p₁ a).val*multiplicativeGLHeight (p₁ a)⁻¹.val)^k *
        ‖f.val.val (g*p₁ a).val‖ := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (zero_le_one.trans (one_le_multiplicativeQuotientHeight _))
        (quotientHeight_le_translated a g) _) (norm_nonneg _)
    _ = _ := by rw [weightedTranslateBound,mul_pow]; ring

/-- The weighted coordinate of the actual right translate. -/
def weightedTranslateFamily (k : ℕ) (a : G) (x : weightedCuspGraph μ χ S k) : L :=
  ⟨weightedCuspEval μ χ S k (ρ a x.val.1),by
    refine memℓp_infty ⟨weightedTranslateBound k a*‖x.val.2‖,?_⟩
    rintro _ ⟨g,rfl⟩
    refine (norm_weightedCuspEval_translate_le μ χ S hS k a x.val.1 g).trans ?_
    rw [←(weightedCuspGraph_coordinates μ χ S k x).2]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x.val.2 (g*p₁ a))
      (zero_le_one.trans (one_le_weightedTranslateBound k a))⟩

theorem norm_weightedTranslateFamily_le (k : ℕ) (a : G) (x : weightedCuspGraph μ χ S k) :
    ‖weightedTranslateFamily μ χ S hS k a x‖≤weightedTranslateBound k a*‖x.val.2‖ := by
  apply lp.norm_le_of_forall_le (mul_nonneg
    (zero_le_one.trans (one_le_weightedTranslateBound k a)) (norm_nonneg _))
  intro g
  change ‖weightedCuspEval μ χ S k (ρ a x.val.1) g‖≤_
  refine (norm_weightedCuspEval_translate_le μ χ S hS k a x.val.1 g).trans ?_
  rw [←(weightedCuspGraph_coordinates μ χ S k x).2]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x.val.2 (g*p₁ a))
    (zero_le_one.trans (one_le_weightedTranslateBound k a))

theorem weightedTail_weightedTranslateFamily (k : ℕ) (a : G) (x : weightedCuspGraph μ χ S k) :
    weightedTail (weightedTranslateFamily μ χ S hS k a x) := by
  intro ε hε
  let P := weightedTranslateBound k a
  let C := multiplicativeGLHeight (p₁ a)⁻¹.val
  have hp : 0<P := zero_lt_one.trans_le (one_le_weightedTranslateBound k a)
  have hc : 0<C := zero_lt_one.trans_le (one_le_multiplicativeGLHeight _)
  obtain ⟨R,hR⟩ := (weightedCuspGraph_coordinates μ χ S k x).1
    (ε/P) (div_pos hε hp)
  refine ⟨R*C,fun g hg=>?_⟩
  have hgc : R*C<H (g*p₁ a).val*C := hg.trans_le (quotientHeight_le_translated a g)
  have hgr : R<H (g*p₁ a).val := lt_of_mul_lt_mul_right hgc hc.le
  change ‖weightedCuspEval μ χ S k (ρ a x.val.1) g‖≤_
  refine (norm_weightedCuspEval_translate_le μ χ S hS k a x.val.1 g).trans ?_
  rw [←(weightedCuspGraph_coordinates μ χ S k x).2]
  exact (mul_le_mul_of_nonneg_left (hR _ hgr) hp.le).trans_eq
    (by change P*(ε/P)=ε; rw [mul_comm,div_mul_cancel₀ _ hp.ne'])

/-- Actual right translation in the complete weighted graph space. -/
def weightedCuspTranslate (k : ℕ) (a : G) (x : weightedCuspGraph μ χ S k) :
    weightedCuspGraph μ χ S k :=
  ⟨(ρ a x.val.1,weightedTranslateFamily μ χ S hS k a x),
    weightedTail_weightedTranslateFamily μ χ S hS k a x,fun _=>rfl⟩

@[simp] theorem weightedCuspGraph_projection_translate (k : ℕ) (a : G) (x : weightedCuspGraph μ χ S k) :
    weightedCuspGraph_projection μ χ S k (weightedCuspTranslate μ χ S hS k a x)=
      ρ a (weightedCuspGraph_projection μ χ S k x) := rfl

theorem norm_weightedCuspTranslate_le (k : ℕ) (a : G) (x : weightedCuspGraph μ χ S k) :
    ‖weightedCuspTranslate μ χ S hS k a x‖≤weightedTranslateBound k a*‖x‖ := by
  change max ‖ρ a x.val.1‖ ‖weightedTranslateFamily μ χ S hS k a x‖ ≤
    weightedTranslateBound k a * max ‖x.val.1‖ ‖x.val.2‖
  rw [norm_boundedConstituentAction χ μ (Nat.succ_pos n) S hS]
  apply max_le
  · exact (le_max_left ‖x.val.1‖ ‖x.val.2‖).trans
      (le_mul_of_one_le_left (norm_nonneg _ |>.trans (le_max_left ..)) (one_le_weightedTranslateBound k a))
  · exact (norm_weightedTranslateFamily_le μ χ S hS k a x).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..)
        (zero_le_one.trans (one_le_weightedTranslateBound k a)))

set_option maxHeartbeats 800000 in
/-- The native representation on each weighted graph. It intertwines
with the original bounded constituent by the injective projection. -/
def weightedCuspAction (k : ℕ) :
    G→*(weightedCuspGraph μ χ S k→L[ℂ] weightedCuspGraph μ χ S k) where
  toFun a :=
    ({toFun := weightedCuspTranslate μ χ S hS k a
      map_add' := by
        intro x y
        apply weightedCuspGraph_projection_injective μ χ S k
        simp [map_add]
      map_smul' := by
        intro c x
        apply weightedCuspGraph_projection_injective μ χ S k
        simp [map_smul] } : weightedCuspGraph μ χ S k→ₗ[ℂ] weightedCuspGraph μ χ S k).mkContinuous
      (weightedTranslateBound k a) (norm_weightedCuspTranslate_le μ χ S hS k a)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply weightedCuspGraph_projection_injective μ χ S k
    change weightedCuspGraph_projection μ χ S k (weightedCuspTranslate μ χ S hS k 1 x)=_
    simp
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    apply weightedCuspGraph_projection_injective μ χ S k
    change weightedCuspGraph_projection μ χ S k (weightedCuspTranslate μ χ S hS k (a*b) x)=
      weightedCuspGraph_projection μ χ S k
        (weightedCuspTranslate μ χ S hS k a (weightedCuspTranslate μ χ S hS k b x))
    simp [map_mul,ContinuousLinearMap.mul_apply]

@[simp] theorem weightedCuspAction_intertwines (k : ℕ) (a : G) (x : weightedCuspGraph μ χ S k) :
    weightedCuspGraph_projection μ χ S k (weightedCuspAction μ χ S hS k a x)=
      ρ a (weightedCuspGraph_projection μ χ S k x) := rfl

theorem norm_weightedCuspAction_le (k : ℕ) (a : G) (x : weightedCuspGraph μ χ S k) :
    ‖weightedCuspAction μ χ S hS k a x‖≤weightedTranslateBound k a*‖x‖ :=
  norm_weightedCuspTranslate_le μ χ S hS k a x

end TruthMines.Core.NumberTheory.Automorphic.Global
end
