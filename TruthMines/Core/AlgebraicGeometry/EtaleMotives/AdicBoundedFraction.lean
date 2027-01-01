module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicChangeCoefficients

/-!
# Local fractions of continuous adic coefficients

Integral continuous sections with an explicit power-of-l denominator form
the actual bounded-denominator subgroup of rational continuous sections.
A rational section has such a denominator locally on its source space.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory
open TopologicalSpace

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false

variable (l : ℕ) [Fact l.Prime]
variable (T : Type u) [TopologicalSpace T]

/-- Multiplication by the indicated power of l in integral sections. -/
def integralSectionScale (n : ℕ) : C(T, ℤ_[l]) →+ C(T, ℤ_[l]) where
  toFun f := ContinuousMap.const T ((l : ℤ_[l]) ^ n) * f
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [mul_add]

/-- The actual inclusion of integral sections with denominator l^n. -/
def rationalFraction (n : ℕ) : C(T, ℤ_[l]) →+ C(T, ℚ_[l]) where
  toFun f := ContinuousMap.const T (((l : ℚ_[l]) ^ n)⁻¹) *
    (⟨algebraMap ℤ_[l] ℚ_[l], continuousPadicAlgebraMap l⟩ : C(ℤ_[l], ℚ_[l])).comp f
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [mul_add]

lemma rationalFraction_apply (n : ℕ) (f : C(T, ℤ_[l])) (x : T) :
    rationalFraction l T n f x = ((l : ℚ_[l]) ^ n)⁻¹ * (f x : ℚ_[l]) := rfl

private lemma primeCast_ne_zero : (l : ℚ_[l]) ≠ 0 := by
  exact_mod_cast (Fact.out : l.Prime).ne_zero

lemma rationalFraction_injective (n : ℕ) :
    Function.Injective (rationalFraction l T n) := by
  intro f g h
  ext x
  have hx := congrArg (fun f : C(T, ℚ_[l]) => f x) h
  rw [rationalFraction_apply, rationalFraction_apply] at hx
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ (primeCast_ne_zero l))) hx

lemma rationalFraction_scale (n k : ℕ) (f : C(T, ℤ_[l])) :
    rationalFraction l T (n+k) (integralSectionScale l T k f) =
      rationalFraction l T n f := by
  ext x
  rw [rationalFraction_apply, rationalFraction_apply]
  change ((l : ℚ_[l]) ^ (n+k))⁻¹ * ((l : ℤ_[l]) ^ k * f x : ℤ_[l]) =
    ((l : ℚ_[l]) ^ n)⁻¹ * f x
  push_cast
  rw [pow_add]
  field_simp [primeCast_ne_zero l]

/-- Every rational section with one global integral numerator and l-power
denominator lies in this actual subgroup of continuous rational sections. -/
def boundedFractionSections : AddSubgroup C(T, ℚ_[l]) where
  carrier := {f | ∃ n g, rationalFraction l T n g = f}
  zero_mem' := ⟨0, 0, map_zero _⟩
  neg_mem' := by rintro f ⟨n,g,rfl⟩; exact ⟨n, -g, map_neg _ _⟩
  add_mem' := by
    rintro f h ⟨n,g,rfl⟩ ⟨m,k,rfl⟩
    let a := max n m
    have hn : n+(a-n) = a := Nat.add_sub_of_le (le_max_left _ _)
    have hm : m+(a-m) = a := Nat.add_sub_of_le (le_max_right _ _)
    refine ⟨a, integralSectionScale l T (a-n) g +
      integralSectionScale l T (a-m) k, ?_⟩
    have hg := rationalFraction_scale l T n (a-n) g
    have hk := rationalFraction_scale l T m (a-m) k
    rw [hn] at hg
    rw [hm] at hk
    rw [map_add, hg, hk]

/-- The bounded fraction group receives the n-th integral section copy. -/
def boundedFractionMap (n : ℕ) : C(T, ℤ_[l]) →+ boundedFractionSections l T where
  toFun f := ⟨rationalFraction l T n f, ⟨n, f, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ f g)

lemma boundedFractionMap_scale (n k : ℕ) (f : C(T, ℤ_[l])) :
    boundedFractionMap l T (n+k) (integralSectionScale l T k f) =
      boundedFractionMap l T n f :=
  Subtype.ext (rationalFraction_scale l T n k f)

/-- Restrict a bounded fraction along an actual continuous map. -/
def boundedFractionComp {S : Type u} [TopologicalSpace S] (h : C(S,T)) :
    boundedFractionSections l T →+ boundedFractionSections l S where
  toFun f := ⟨f.val.comp h, by
    obtain ⟨n, g, hg⟩ := f.property
    refine ⟨n, g.comp h, ?_⟩
    ext x
    rw [rationalFraction_apply, ContinuousMap.comp_apply, ← hg]
    rfl⟩
  map_zero' := by
    apply Subtype.ext
    rfl
  map_add' f g := by
    apply Subtype.ext
    change (f.val + g.val).comp h = f.val.comp h + g.val.comp h
    rfl

lemma exists_integral_scale_lt_one (a : ℚ_[l]) :
    ∃ n : ℕ, ‖(l : ℚ_[l]) ^ n * a‖ < 1 := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr ha))
    (Padic.norm_p_lt_one (p := l))
  refine ⟨n, ?_⟩
  rw [norm_mul, norm_pow]
  exact (lt_div_iff₀ (norm_pos_iff.mpr ha)).mp (by simpa [one_div] using hn)

/-- Open subsets on which a rational section has an integral numerator. -/
def fractionOpen (f : C(T, ℚ_[l])) (n : ℕ) : Opens T :=
  ⟨{x | ‖(l : ℚ_[l]) ^ n * f x‖ < 1},
    isOpen_lt (continuous_const.mul f.continuous).norm continuous_const⟩

/-- The denominator opens cover the whole space, even without compactness. -/
theorem fractionOpen_cover (f : C(T, ℚ_[l])) :
    IsOpenCover (fractionOpen l T f) := by
  apply IsOpenCover.mk
  apply top_unique
  intro x _
  rw [Opens.mem_iSup]
  exact exists_integral_scale_lt_one l (f x)

/-- The integral numerator on the corresponding denominator open. -/
def fractionNumerator (f : C(T, ℚ_[l])) (n : ℕ) :
    C((fractionOpen l T f n : Set T), ℤ_[l]) :=
  ⟨fun x => Padic.lift ((l : ℚ_[l]) ^ n * f x.1)
      (le_of_lt (show ‖(l : ℚ_[l]) ^ n * f x.1‖ < 1 from x.property)),
    (continuous_const.mul (f.continuous.comp continuous_subtype_val)).subtype_mk _⟩

theorem rationalFraction_numerator (f : C(T, ℚ_[l])) (n : ℕ) :
    rationalFraction l _ n (fractionNumerator l T f n) =
      f.comp ⟨Subtype.val, continuous_subtype_val⟩ := by
  ext x
  rw [rationalFraction_apply]
  change ((l : ℚ_[l]) ^ n)⁻¹ * ((l : ℚ_[l]) ^ n * f x.1) = f x.1
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (primeCast_ne_zero l)), one_mul]

section Desc

variable {B : Type*} [AddCommGroup B]
variable (h : ℕ → C(T, ℤ_[l]) →+ B)
variable (hw : ∀ (m n : ℕ), m ≤ n → ∀ f,
  h n (integralSectionScale l T (n-m) f) = h m f)

def fractionDescVal (z : boundedFractionSections l T) : B :=
  h z.property.choose z.property.choose_spec.choose

include hw in
private theorem fractionDescVal_eq (z : boundedFractionSections l T)
    (n : ℕ) (f : C(T, ℤ_[l])) (hf : rationalFraction l T n f = z.val) :
    fractionDescVal l T h z = h n f := by
  let m := z.property.choose
  let g := z.property.choose_spec.choose
  have hg : rationalFraction l T m g = z.val := z.property.choose_spec.choose_spec
  let k := max m n
  have hm : m ≤ k := le_max_left _ _
  have hn : n ≤ k := le_max_right _ _
  have hmk : m+(k-m) = k := Nat.add_sub_of_le hm
  have hnk : n+(k-n) = k := Nat.add_sub_of_le hn
  have hgm := rationalFraction_scale l T m (k-m) g
  have hfn := rationalFraction_scale l T n (k-n) f
  rw [hmk, hg] at hgm
  rw [hnk, hf] at hfn
  have hgf := rationalFraction_injective l T k (hgm.trans hfn.symm)
  change h m g = h n f
  calc
    h m g = h k (integralSectionScale l T (k-m) g) := (hw m k hm g).symm
    _ = h k (integralSectionScale l T (k-n) f) := congrArg (h k) hgf
    _ = h n f := hw n k hn f

/-- Every compatible family of additive maps from the integral sections
uniquely extends to the actual bounded rational fraction group. -/
def boundedFractionDesc : boundedFractionSections l T →+ B where
  toFun := fractionDescVal l T h
  map_zero' := by
    rw [fractionDescVal_eq l T h hw 0 0 0 (map_zero _), map_zero]
  map_add' a b := by
    obtain ⟨m, f, hf⟩ := a.property
    obtain ⟨n, g, hg⟩ := b.property
    let k := max m n
    let F := integralSectionScale l T (k-m) f
    let G := integralSectionScale l T (k-n) g
    have hF : rationalFraction l T k F = a.val := by
      have e := rationalFraction_scale l T m (k-m) f
      rwa [Nat.add_sub_of_le (le_max_left m n), hf] at e
    have hG : rationalFraction l T k G = b.val := by
      have e := rationalFraction_scale l T n (k-n) g
      rwa [Nat.add_sub_of_le (le_max_right m n), hg] at e
    have hFG : rationalFraction l T k (F+G) = (a+b).val := by
      rw [map_add, hF, hG]
      rfl
    rw [fractionDescVal_eq l T h hw (a+b) k (F+G) hFG,
        fractionDescVal_eq l T h hw a k F hF,
        fractionDescVal_eq l T h hw b k G hG, map_add]

theorem boundedFractionDesc_map (n : ℕ) (f : C(T, ℤ_[l])) :
    boundedFractionDesc l T h hw (boundedFractionMap l T n f) = h n f :=
  fractionDescVal_eq l T h hw _ n f rfl

end Desc

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
