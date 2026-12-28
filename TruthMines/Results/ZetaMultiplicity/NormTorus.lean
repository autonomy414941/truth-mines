module

public import TruthMines.Results.ZetaMultiplicity.TraceFibers
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Complementary trace counts on the norm-one tori

For each trace, its multiplicities on the split and nonsplit tori
sum to two. Counting both tori in norm coordinates avoids any choice
of generators or quadratic field extension.
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F]

def normTorus (d : F) : Subgroup SL(2,F) where
  carrier := {g | g 1 1 = g 0 0 ∧ g 0 1 = d * g 1 0}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨hg,hg'⟩ ⟨hh,hh'⟩
    simp only [Set.mem_ofPred,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      hg,hg',hh,hh']
    constructor <;> ring
  inv_mem' := by
    rintro g ⟨hg,hg'⟩
    simp [SpecialLinearGroup.coe_inv,adjugate_fin_two,hg,hg']

theorem neg_one_mem_norm (d : F) : (-1 : SL(2,F)) ∈ normTorus d := by
  simp [normTorus]

abbrev normPair (d : F) := Σ x : F, {y : F // d*y^2 = x^2-1}

def normEquiv (d : F) : normPair d ≃ normTorus d :=
  Equiv.ofBijective (fun p =>
    ⟨⟨!![p.1, d*p.2.val; p.2.val, p.1],by rw [det_fin_two_of]; linear_combination -p.2.property⟩,
      rfl,rfl⟩) (by
    constructor
    · rintro ⟨x,⟨y,hy⟩⟩ ⟨z,⟨u,hu⟩⟩ he
      have hx : x = z := congrArg (fun g : normTorus d => g.val 0 0) he
      have h : y = u := congrArg (fun g : normTorus d => g.val 1 0) he
      subst z u
      rfl
    · rintro ⟨g,hg,hg'⟩
      have he := g.property
      rw [det_fin_two,hg,hg'] at he
      refine ⟨⟨g 0 0,g 1 0,by linear_combination -he⟩,Subtype.ext (Subtype.ext ?_)⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hg,hg'])

private def splitParam (h : (2:F) ≠ 0) (u : Fˣ) : normPair (1:F) :=
  ⟨((u:F) + ↑u⁻¹)/2,((u:F) - ↑u⁻¹)/2,by
    field_simp
    linear_combination -4 * (Units.mul_inv u)⟩

private def splitEquiv (h : (2:F) ≠ 0) : Fˣ ≃ normPair (1:F) where
  toFun := splitParam h
  invFun p := ⟨p.1+p.2.val,p.1-p.2.val,by linear_combination -p.2.property,
    by linear_combination -p.2.property⟩
  left_inv u := by
    apply Units.ext
    change ((u:F) + ↑u⁻¹)/2 + ((u:F) - ↑u⁻¹)/2 = (u:F)
    field_simp
    ring
  right_inv := by
    rintro ⟨x,⟨y,hy⟩⟩
    have he : (x+y+(x-y))/2 = x := by field_simp; ring
    have he' : (x+y-(x-y))/2 = y := by field_simp; ring
    apply Sigma.ext he
    refine (Subtype.heq_iff_coe_eq ?_).mpr he'
    intro u
    exact iff_of_eq (congrArg (fun z : F => 1 * u^2 = z^2-1) he)

variable [Fintype F]

private theorem split_sum (h : (2:F) ≠ 0) (f : F → ℝ) :
    ∑ g : torus F, f g.val.val.trace = ∑ g : normTorus (1:F), f g.val.val.trace := by
  rw [← Equiv.sum_comp torusEquiv,← Equiv.sum_comp (normEquiv 1),
    ← Equiv.sum_comp (splitEquiv h)]
  refine sum_congr rfl fun u _ => congrArg f ?_
  rw [trace_fin_two,trace_fin_two]
  change (u:F) + ↑u⁻¹ = ((u:F) + ↑u⁻¹)/2 + ((u:F) + ↑u⁻¹)/2
  field_simp
  ring

private theorem norm_sum (d : F) (f : F → ℝ) :
    ∑ g : normTorus d, f g.val.val.trace =
      ∑ x : F, (Fintype.card {y : F // d*y^2 = x^2-1} : ℝ) * f (2*x) := by
  rw [← Equiv.sum_comp (normEquiv d),Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  change ∑ y : {y : F // d*y^2 = x^2-1}, f (trace !![x,d*y.val; y.val,x]) = _
  simp [trace_fin_two,two_mul]

private theorem norm_count (h : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) (t : F) :
    (Fintype.card {y : F // d*y^2 = t} : ℤ) = quadraticChar F (d⁻¹ * t) + 1 := by
  have he : (fun y : F => d*y^2 = t) = (fun y : F => y^2 = d⁻¹ * t) := by
    funext y
    apply propext
    field_simp
  rw [← Nat.card_eq_fintype_card,he,← quadraticChar_card_sqrts h, Set.toFinset_card,
    Nat.card_eq_fintype_card]
  rfl

theorem complementary_traces (h : ringChar F ≠ 2) {d : F} (hd : ¬ IsSquare d)
    (f : F → ℝ) :
    (∑ g : torus F, f g.val.val.trace) + (∑ g : normTorus d, f g.val.val.trace) =
      2 * ∑ t : F, f t := by
  have hn : d ≠ 0 := by rintro rfl; exact hd ⟨0,by simp⟩
  have hi : ¬ IsSquare d⁻¹ := by simpa using hd
  have h₂ : (2:F) ≠ 0 := Ring.two_ne_zero h
  rw [split_sum h₂,norm_sum,norm_sum,← sum_add_distrib,← Equiv.sum_comp
    (Equiv.mulLeft₀ (2:F) h₂) f,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← add_mul]
  change _ * f (2*x) = 2 * f (2*x)
  congr 1
  have he := congrArg₂ (·+·) (norm_count h (one_ne_zero : (1:F) ≠ 0) (x^2-1))
    (norm_count h hn (x^2-1))
  rw [inv_one,one_mul,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hi] at he
  have he' : (Fintype.card {y : F // 1*y^2 = x^2-1} : ℤ) +
      Fintype.card {y : F // d*y^2 = x^2-1} = 2 := by
    rw [he]
    ring
  exact_mod_cast he'

end TruthMines.ZetaMultiplicity.Odd
