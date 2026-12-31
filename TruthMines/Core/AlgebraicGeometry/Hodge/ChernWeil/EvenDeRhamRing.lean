
module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.DeRhamCup
public import Mathlib.Algebra.DirectSum.Ring
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The even genuine smooth de Rham cohomology ring

Cup multiplication assembles the even-degree quotients into the native
graded direct-sum ring. The dimension of the real tangent spaces gives
the finite support of any family of even-degree cohomology classes.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped BigOperators ContDiff Manifold DirectSum
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Coh (k : ℕ) := SmoothDeRhamCohomology (E := E) (M := M) k

private theorem cup_add_left {i j : ℕ} (a b : Coh (E := E) (M := M) i) (c : Coh (E := E) (M := M) j) :
    deRhamCup (a + b) c = deRhamCup a c + deRhamCup b c := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  change deRhamCup (deRhamClass x + deRhamClass y) (deRhamClass z) =
    deRhamCup (deRhamClass x) (deRhamClass z) + deRhamCup (deRhamClass y) (deRhamClass z)
  simp only [← deRhamClass_add, deRhamCup_class]
  apply congrArg deRhamClass
  apply Subtype.ext
  simp only [closedWedge_val, Submodule.coe_add]
  exact (SmoothForm.wedgeFixedRight z.val).map_add _ _

private theorem cup_add_right {i j : ℕ} (a : Coh (E := E) (M := M) i) (b c : Coh (E := E) (M := M) j) :
    deRhamCup a (b + c) = deRhamCup a b + deRhamCup a c := by
  refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
  change deRhamCup (deRhamClass x) (deRhamClass y + deRhamClass z) =
    deRhamCup (deRhamClass x) (deRhamClass y) + deRhamCup (deRhamClass x) (deRhamClass z)
  simp only [← deRhamClass_add, deRhamCup_class]
  apply congrArg deRhamClass
  apply Subtype.ext
  simp only [closedWedge_val, Submodule.coe_add]
  exact (SmoothForm.wedgeFixedLeft x.val).map_add _ _

private theorem cup_zero_left {i j : ℕ} (b : Coh (E := E) (M := M) j) :
    deRhamCup (0 : Coh (E := E) (M := M) i) b = 0 := by
  have h := cup_add_left (0 : Coh (E := E) (M := M) i) 0 b
  rw [zero_add] at h
  exact (add_right_inj (a := deRhamCup (0 : Coh (E := E) (M := M) i) b)).mp
    (by simpa only [add_zero] using h.symm)

private theorem cup_zero_right {i j : ℕ} (a : Coh (E := E) (M := M) i) :
    deRhamCup a (0 : Coh (E := E) (M := M) j) = 0 := by
  have h := cup_add_right a (0 : Coh (E := E) (M := M) j) 0
  rw [zero_add] at h
  exact (add_right_inj (a := deRhamCup a (0 : Coh (E := E) (M := M) j))).mp
    (by simpa only [add_zero] using h.symm)

private theorem cup_cast_left {i i' j : ℕ} (h : i = i')
    (a : Coh (E := E) (M := M) i) (b : Coh (E := E) (M := M) j) :
    deRhamCup (cast (congrArg (Coh (E := E) (M := M)) h) a) b =
      cast (congrArg (Coh (E := E) (M := M)) (congrArg (· + j) h)) (deRhamCup a b) := by
  subst i'
  rfl

private theorem cup_cast_right {i j j' : ℕ} (h : j = j')
    (a : Coh (E := E) (M := M) i) (b : Coh (E := E) (M := M) j) :
    deRhamCup a (cast (congrArg (Coh (E := E) (M := M)) h) b) =
      cast (congrArg (Coh (E := E) (M := M)) (congrArg (i + ·) h)) (deRhamCup a b) := by
  subst j'
  rfl

omit [FiniteDimensional ℝ E] in
private theorem cohomology_cast_add {i j : ℕ} (h : i = j)
    (a b : Coh (E := E) (M := M) i) :
    cast (congrArg (Coh (E := E) (M := M)) h) (a + b) =
      cast (congrArg (Coh (E := E) (M := M)) h) a + cast (congrArg (Coh (E := E) (M := M)) h) b := by
  subst j
  rfl

omit [FiniteDimensional ℝ E] in
private theorem cohomology_cast_zero {i j : ℕ} (h : i = j) :
    cast (congrArg (Coh (E := E) (M := M)) h) (0 : Coh (E := E) (M := M) i) = 0 := by
  subst j
  rfl

/-- Constant functions give an additive map into degree-zero de Rham cohomology. -/
def deRhamConstantAddHom : ℂ →+ SmoothDeRhamCohomology (E := E) (M := M) 0 where
  toFun := deRhamConstant
  map_zero' := by
    simp only [deRhamConstant_eq_class]
    rw [← deRhamClass_zero 0]
    apply congrArg deRhamClass
    apply Subtype.ext
    exact closedConstantZeroForm_val (E := E) (M := M) 0 |>.trans constantZeroForm_zero
  map_add' a b := by
    simp only [deRhamConstant_eq_class]
    rw [← deRhamClass_add]
    apply congrArg deRhamClass
    apply Subtype.ext
    simp only [closedConstantZeroForm_val, Submodule.coe_add, constantZeroForm_add]

/-- The homogeneous grade `n` consists of the actual degree-`2n` quotient
of closed forms by exact forms. -/
abbrev EvenDeRhamGrade (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (n : ℕ) :=
  SmoothDeRhamCohomology (E := E) (M := M) (2 * n)

/-- Expose the native quotient additive group for the indexed family of
even grades: instance search for the dependent family required by
`DirectSum` does not find it from the quotient abbreviation alone. -/
@[instance_reducible] instance evenDeRhamGradeAddCommGroup (k : ℕ) :
    AddCommGroup (EvenDeRhamGrade E M k) := by
  letI : AddCommGroup ↥(closedForms (E := E) (M := M) (2 * k)) :=
    Submodule.addCommGroup (R := ℝ) (M := SmoothForm E M (2 * k))
      (closedForms (E := E) (M := M) (2 * k))
  exact Submodule.Quotient.addCommGroup (exactForms (E := E) (M := M) (2 * k))

/-- The homogeneous cup product, transported from degree `2i + 2j` to
degree `2(i+j)`. -/
@[no_expose] def evenCup {i j : ℕ} (a : EvenDeRhamGrade E M i) (b : EvenDeRhamGrade E M j) :
    EvenDeRhamGrade E M (i + j) :=
  cast (congrArg (Coh (E := E) (M := M)) (Nat.mul_add 2 i j).symm) (deRhamCup a b)

/-- The transported homogeneous product is the actual cup product. -/
theorem evenCup_eq {i j : ℕ} (a : EvenDeRhamGrade E M i) (b : EvenDeRhamGrade E M j) :
    evenCup a b =
      cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (Nat.mul_add 2 i j).symm) (deRhamCup a b) := by
  unfold evenCup
  rfl

private theorem evenCup_assoc {i j k : ℕ}
    (a : EvenDeRhamGrade E M i) (b : EvenDeRhamGrade E M j) (c : EvenDeRhamGrade E M k) :
    cast (congrArg (EvenDeRhamGrade E M) (Nat.add_assoc i j k)) (evenCup (evenCup a b) c) =
      evenCup a (evenCup b c) := by
  unfold evenCup
  rw [cup_cast_left (Nat.mul_add 2 i j).symm (deRhamCup a b) c,
    cup_cast_right (Nat.mul_add 2 j k).symm a (deRhamCup b c), cast_cast, cast_cast,
    ← deRhamCup_assoc a b c, cast_cast]
  simp only [cast_cast]

private theorem evenCup_comm {i j : ℕ} (a : EvenDeRhamGrade E M i) (b : EvenDeRhamGrade E M j) :
    cast (congrArg (EvenDeRhamGrade E M) (Nat.add_comm i j)) (evenCup a b) = evenCup b a := by
  unfold evenCup
  have h := deRhamCup_swap b a
  have he : Even ((2 * j) * (2 * i)) := ⟨j * (2 * i), by ring⟩
  rw [he.neg_one_pow, one_smul] at h
  rw [← h, cast_cast, cast_cast]

private theorem evenCup_one_left {i : ℕ} (a : EvenDeRhamGrade E M i) :
    cast (congrArg (EvenDeRhamGrade E M) (Nat.zero_add i)) (evenCup (deRhamConstant 1) a) = a := by
  unfold evenCup
  rw [cast_cast]
  exact deRhamCup_one_left a

private theorem evenCup_one_right {i : ℕ} (a : EvenDeRhamGrade E M i) :
    cast (congrArg (EvenDeRhamGrade E M) (Nat.add_zero i)) (evenCup a (deRhamConstant 1)) = a := by
  rw [← evenCup_comm (i := 0) (j := i) (deRhamConstant 1) a, cast_cast]
  exact evenCup_one_left a

omit [FiniteDimensional ℝ E] in
private theorem graded_mk_eq {i j : ℕ} (h : i = j)
    {a : EvenDeRhamGrade E M i} {b : EvenDeRhamGrade E M j}
    (hab : cast (congrArg (EvenDeRhamGrade E M) h) a = b) :
    GradedMonoid.mk i a = GradedMonoid.mk j b := by
  subst j
  simpa only [cast_eq] using congrArg (GradedMonoid.mk i) hab

section RingLaws

local instance evenGOne : GradedMonoid.GOne (EvenDeRhamGrade E M) := ⟨deRhamConstant 1⟩

local instance evenGMul : GradedMonoid.GMul (EvenDeRhamGrade E M) where
  mul := evenCup

@[no_expose] instance evenDeRhamGCommRing : DirectSum.GCommRing (EvenDeRhamGrade E M) where
  one := deRhamConstant 1
  mul := evenCup
  one_mul := by
    rintro ⟨i, a⟩
    exact graded_mk_eq (Nat.zero_add i) (evenCup_one_left a)
  mul_one := by
    rintro ⟨i, a⟩
    exact graded_mk_eq (Nat.add_zero i) (evenCup_one_right a)
  mul_assoc := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩
    exact graded_mk_eq (Nat.add_assoc i j k) (evenCup_assoc a b c)
  mul_comm := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    exact graded_mk_eq (Nat.add_comm i j) (evenCup_comm a b)
  mul_zero := by
    intro i j a
    rw [evenCup, cup_zero_right a]
    exact cohomology_cast_zero (Nat.mul_add 2 i j).symm
  zero_mul := by
    intro i j b
    rw [evenCup, cup_zero_left b]
    exact cohomology_cast_zero (Nat.mul_add 2 i j).symm
  mul_add := by
    intro i j a b c
    simp only [evenCup]
    rw [cup_add_right a b c]
    exact cohomology_cast_add (Nat.mul_add 2 i j).symm _ _
  add_mul := by
    intro i j a b c
    simp only [evenCup]
    rw [cup_add_left a b c]
    exact cohomology_cast_add (Nat.mul_add 2 i j).symm _ _
  natCast n := deRhamConstantAddHom (E := E) (M := M) (n : ℂ)
  natCast_zero := by simp
  natCast_succ n := by
    let c : ℂ →+ EvenDeRhamGrade E M 0 := deRhamConstantAddHom
    change c ((n + 1 : ℕ) : ℂ) = c (n : ℂ) + c 1
    rw [Nat.cast_succ, map_add]
  intCast n := deRhamConstantAddHom (E := E) (M := M) (n : ℂ)
  intCast_ofNat _ := by simp
  intCast_negSucc_ofNat n := by
    let c : ℂ →+ EvenDeRhamGrade E M 0 := deRhamConstantAddHom
    change c (Int.negSucc n : ℤ) = -c ((n + 1 : ℕ) : ℂ)
    rw [Int.cast_negSucc, map_neg, Nat.cast_succ]

end RingLaws

/-- The actual even smooth de Rham ring, as a direct sum of quotient cohomologies. -/
abbrev EvenSmoothDeRham (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :=
  ⨁ n : ℕ, EvenDeRhamGrade E M n

/-- The unit in the even ring is the constant unit class in degree zero. -/
theorem evenSmoothDeRham_one :
    (1 : EvenSmoothDeRham E M) = DirectSum.of (EvenDeRhamGrade E M) 0 (deRhamConstant 1) :=
  DirectSum.one_def (EvenDeRhamGrade E M)

/-- Forms, and hence de Rham classes, vanish in degrees above the real dimension. -/
theorem deRham_eq_zero_of_dimension_lt {k : ℕ} (h : Module.finrank ℝ E < k)
    (a : SmoothDeRhamCohomology (E := E) (M := M) k) : a = 0 := by
  refine Quotient.inductionOn a (fun x => ?_)
  change deRhamClass x = 0
  rw [← deRhamClass_zero k]
  apply congrArg deRhamClass
  apply Subtype.ext
  apply SmoothForm.ext
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  change (x.val.field y).toAlternatingMap v = 0
  apply AlternatingMap.map_linearDependent
  intro hv
  have hfin : k ≤ Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) := by
    simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank
  change k ≤ Module.finrank ℝ E at hfin
  exact (not_le_of_gt h) hfin


/-- Assemble the homogeneous classes into genuine even cohomology.
The dimension bound, not an extra input assumption, gives finite support. -/
@[no_expose] def evenDeRhamOfFamily (a : ∀ n, EvenDeRhamGrade E M n) : EvenSmoothDeRham E M :=
  DFinsupp.mk (Finset.range (Module.finrank ℝ E / 2 + 1)) (fun n => a n)

/-- Every homogeneous coordinate is recovered, including above the dimension bound. -/
theorem evenDeRhamOfFamily_apply (a : ∀ n, EvenDeRhamGrade E M n) (n : ℕ) :
    evenDeRhamOfFamily a n = a n := by
  rw [evenDeRhamOfFamily, DFinsupp.mk_apply]
  split
  · rfl
  · rename_i hn
    rw [Finset.mem_range] at hn
    exact (deRham_eq_zero_of_dimension_lt (E := E)
      (k := 2 * n) (by omega) (a n)).symm

/-- Multiplication in the genuine even de Rham ring is the homogeneous
cup convolution. -/
theorem evenDeRham_mul_apply (a b : EvenSmoothDeRham E M) (n : ℕ) :
    (a * b) n =
      ∑ p : ↥(Finset.antidiagonal n),
        cast (congrArg (EvenDeRhamGrade E M) (Finset.mem_antidiagonal.mp p.property))
          (evenCup (a p.val.1) (b p.val.2)) := by
  classical
  let f : ℕ × ℕ → EvenDeRhamGrade E M n := fun p =>
    if h : p.1 + p.2 = n then
      cast (congrArg (EvenDeRhamGrade E M) h) (evenCup (a p.1) (b p.2))
    else 0
  let s := DFinsupp.support a ×ˢ DFinsupp.support b
  let d := Finset.antidiagonal n
  have h₁ : ∀ p ∈ s, p ∉ s ∩ d → f p = 0 := by
    intro p hs hnd
    have h : p.1 + p.2 ≠ n := fun h => hnd (Finset.mem_inter.mpr ⟨hs, Finset.mem_antidiagonal.mpr h⟩)
    exact dite_eq_right h
  have h₂ : ∀ p ∈ d, p ∉ s ∩ d → f p = 0 := by
    intro p hd hns
    have h : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hd
    unfold f
    rw [dite_eq_left h]
    have hp : p ∉ s := fun hs => hns (Finset.mem_inter.mpr ⟨hs, hd⟩)
    rcases not_and_or.mp (fun hh => hp (Finset.mem_product.mpr hh)) with ha | hb
    · have ha' : a p.1 = 0 := by simpa only [DFinsupp.mem_support_toFun, not_not] using ha
      rw [ha']
      unfold evenCup
      rw [cup_zero_left, cohomology_cast_zero (Nat.mul_add 2 p.1 p.2).symm]
      exact cohomology_cast_zero (congrArg (2 * ·) h)
    · have hb' : b p.2 = 0 := by simpa only [DFinsupp.mem_support_toFun, not_not] using hb
      rw [hb']
      unfold evenCup
      rw [cup_zero_right, cohomology_cast_zero (Nat.mul_add 2 p.1 p.2).symm]
      exact cohomology_cast_zero (congrArg (2 * ·) h)
  calc
    (a * b) n = ∑ p ∈ s, f p := by
      rw [DirectSum.mul_eq_sum_support_ghas_mul]
      change (DFinsupp.evalAddMonoidHom (β := EvenDeRhamGrade E M) n) (∑ p ∈ s, DirectSum.of _ (p.1 + p.2)
        (evenCup (a p.1) (b p.2))) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro p _
      change DirectSum.of _ (p.1 + p.2) (evenCup (a p.1) (b p.2)) n = _
      rw [DirectSum.of_apply]
      by_cases h : p.1 + p.2 = n
      · simp only [f, dite_eq_left h]
        cases h
        rfl
      · simp only [f, dite_eq_right h]
    _ = ∑ p ∈ s ∩ d, f p := (Finset.sum_subset Finset.inter_subset_left h₁).symm
    _ = ∑ p ∈ d, f p := Finset.sum_subset Finset.inter_subset_right h₂
    _ = _ := by
      rw [← Finset.sum_attach d f]
      apply Finset.sum_congr rfl
      intro p _
      unfold f
      exact dite_eq_left (Finset.mem_antidiagonal.mp p.property)


end
end TruthMines.Core.AlgebraicGeometry.Hodge
