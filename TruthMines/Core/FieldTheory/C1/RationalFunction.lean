/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.Basic
public import TruthMines.Core.FieldTheory.C1.NagataSystems
public import TruthMines.Core.FieldTheory.C1.PolynomialParameterization
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Localization.Integer

/-!
# Tsen for the rational function field

Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
first edition, Theorem 6.2.8, rational transcendental base step.
After clearing denominators, generic polynomial coordinates reduce
a homogeneous equation of degree d in n>d variables to fewer
homogeneous equations than independent scalar coordinates.
-/

@[expose] public noncomputable section
open scoped Polynomial RatFunc nonZeroDivisors
open MvPolynomial

namespace TruthMines.Core.FieldTheory.C1

universe u v
variable {K : Type u} [Field K] {ι : Type v}

/-- A homogeneous rational-function form can be cleared by a
single nonzero denominator, retaining homogeneity. -/
theorem exists_clear_homogeneous_ratFunc {d : ℕ} (f : MvPolynomial ι (RatFunc K))
    (hf : f.IsHomogeneous d) :
    ∃ (b : K[X]) (g : MvPolynomial ι K[X]), b ≠ 0 ∧ g.IsHomogeneous d ∧
      MvPolynomial.map (algebraMap K[X] (RatFunc K)) g =
        C (algebraMap K[X] (RatFunc K) b) * f := by
  classical
  let b := IsLocalization.commonDenom (nonZeroDivisors K[X]) f.support f.coeff
  let F := C (algebraMap K[X] (RatFunc K) b.val) * f
  have hF : F ∈ Set.range (MvPolynomial.map (algebraMap K[X] (RatFunc K))) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨m,hm,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hz
    have hm' : m ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h
      apply hm
      simp [F,MvPolynomial.coeff_C_mul,h]
    refine ⟨IsLocalization.integerMultiple (nonZeroDivisors K[X]) f.support f.coeff ⟨m,hm'⟩,?_⟩
    rw [IsLocalization.map_integerMultiple]
    change (b.val : K[X]) • f.coeff m = F.coeff m
    rw [Algebra.smul_def]
    simp [F,MvPolynomial.coeff_C_mul]
  obtain ⟨g,hg⟩ := hF
  refine ⟨b.val,g,nonZeroDivisors.coe_ne_zero b,?_,hg⟩
  have hhom : F.IsHomogeneous d := hf.C_mul _
  rw [← hg] at hhom
  intro m hm
  apply hhom
  rw [MvPolynomial.coeff_map]
  exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hm

/-- The Lang--Nagata rational step: if K is C_i, the actual rational
function field K(t) is C_{i+1}. The coefficient equations are the
genuine degree-d homogeneous forms from polynomial parameterization. -/
theorem IsCiField.ratFunc {i : ℕ} (hK : IsCiField K i) : IsCiField (RatFunc K) (i+1) := by
  classical
  intro n d hd hlt f hf
  obtain ⟨b,g,hb,hg,hclear⟩ := exists_clear_homogeneous_ratFunc f hf
  let r := g.support.sup (fun m => (g.coeff m).natDegree)
  have hr (m) (hm : m ∈ g.support) : (g.coeff m).natDegree ≤ r :=
    Finset.le_sup (f:=fun m => (g.coeff m).natDegree) hm
  let N := (r+1)*d^i
  let D := d*N+r
  let q := parameterizedForm N g
  let V := Fin n × Fin (N+1)
  have hdeg : q.natDegree ≤ D := parameterizedForm_natDegree_le N hg hr
  have hcount : Fintype.card (Fin (D+1))*d^i < Fintype.card V := by
    simp only [V,Fintype.card_fin,Fintype.card_prod]
    have hn : d*d^i < n := by simpa [pow_succ',Nat.mul_comm] using hlt
    calc
      (D+1)*d^i = (d*d^i+1)*N := by dsimp [D,N]; ring
      _ < (d*d^i+1)*(N+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by omega)
      _ ≤ n*(N+1) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hn)
  have hhom (j : Fin (D+1)) : (q.coeff j).IsHomogeneous d :=
    parameterizedForm_coeff_homogeneous N hg j
  obtain ⟨c,hc,hczero⟩ := hK.exists_common_zero_finite hd hcount
    (fun j : Fin (D+1) => q.coeff j) hhom
  have hqzero : q.map (MvPolynomial.eval c) = 0 := by
    ext j
    rw [Polynomial.coeff_map,Polynomial.coeff_zero]
    by_cases hj : j ≤ D
    · exact hczero ⟨j,Nat.lt_succ_of_le hj⟩
    · have he := Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.lt_of_not_ge hj))
      rw [he,map_zero]
  let y := evaluatedCoordinate N c
  have hy : MvPolynomial.eval y g = 0 := by
    rw [← parameterizedForm_eval]
    exact hqzero
  let x : Fin n → RatFunc K := (algebraMap K[X] (RatFunc K)) ∘ y
  refine ⟨x,?_,?_⟩
  · intro hx
    apply hc
    funext p
    have hy0 : y p.1 = 0 := by
      apply (IsFractionRing.injective K[X] (RatFunc K))
      simpa [x,Function.comp_apply] using congrFun hx p.1
    have he := evaluatedCoordinate_coeff N c p.1 p.2
    rw [show evaluatedCoordinate N c p.1 = y p.1 by rfl,hy0,Polynomial.coeff_zero] at he
    exact he.symm
  · have he : (MvPolynomial.eval x)
        (MvPolynomial.map (algebraMap K[X] (RatFunc K)) g) = 0 := by
      rw [MvPolynomial.eval_map]
      change MvPolynomial.eval₂ _ ((algebraMap K[X] (RatFunc K)) ∘ y) g = 0
      rw [← MvPolynomial.eval₂_comp,hy,map_zero]
    rw [hclear,map_mul,MvPolynomial.eval_C] at he
    exact (mul_eq_zero.mp he).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hb)

/-- Tsen's rational-step theorem is the i=0 specialization. -/
theorem isC1Field_ratFunc [IsAlgClosed K] : IsC1Field (RatFunc K) :=
  isCiField_one.mp (isCiField_zero_of_isAlgClosed.ratFunc)

end TruthMines.Core.FieldTheory.C1
