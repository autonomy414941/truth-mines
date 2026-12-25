module

public import TruthMines.Results.SevenQuadratics.Gram
public import TruthMines.Results.SevenQuadratics.Rows

/-!
# Differencing the first five variables

These identities work over the integers and over any residue ring.
-/

@[expose] public section

open Finset
open scoped Classical ComplexConjugate Pointwise
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {R : Type} [CommRing R] (Q : Form)

def Form.base (Q : Form) (h : V R) : R :=
  (∑ i, h i * row (Q.m i) h) + row Q.lin h

lemma cross_terms (x h : V R) :
    (∑ i, x i * row (Q.m i) h) + (∑ i, h i * row (Q.m i) x) =
    ∑ i, row (Q.N i) h * x i := by
  have he : ∑ i, h i * row (Q.m i) x = ∑ i, ∑ j, h j * ((Q.m j i : R) * x i) := by
    simp only [row, mul_sum]
    rw [sum_comm]
  rw [he, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [row, Form.N, Int.cast_add, mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

lemma eval_shift (x h : V R) (s : Plane R) :
    Q.eval (x+h, s) - Q.eval (x, s) =
      Q.base h + s.1 * row Q.a h + s.2 * row Q.b h + ∑ i, row (Q.N i) h * x i := by
  have he : ∑ i, (x+h) i * row (Q.m i) (x+h) =
      (∑ i, x i * row (Q.m i) x) + (∑ i, h i * row (Q.m i) h) +
        ((∑ i, x i * row (Q.m i) h) + (∑ i, h i * row (Q.m i) x)) := by
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Pi.add_apply, row_add]
    ring
  simp only [Form.eval, Form.base]
  rw [he, cross_terms]
  simp only [row_add]
  ring

lemma char_sum (χ : AddChar R ℂ) {α : Type} (s : Finset α) (f : α → R) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma char_diff (χ : AddChar R ℂ) (hχ : ∀ a, ‖χ a‖ = 1) (a b : R) :
    χ a * conj (χ b) = χ (a-b) := by
  have hh : χ b ≠ 0 := fun h ↦ by simpa [h] using hχ b
  apply mul_left_cancel₀ hh
  rw [← AddChar.map_add_eq_mul, add_sub_cancel, mul_left_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hχ]
  simp

def cube (X : Finset R) := Fintype.piFinset (fun _ : I ↦ X)

omit [CommRing R] in
lemma mem_cube {X : Finset R} {x : V R} : x ∈ cube X ↔ ∀ i, x i ∈ X :=
  Fintype.mem_piFinset

def integrand (χ : AddChar R ℂ) (f : I → R → ℂ) (s : Plane R) (x : V R) :=
  χ (Q.eval (x,s)) * ∏ i, f i (x i)

def innerSum (χ : AddChar R ℂ) (X : Finset R) (f : I → R → ℂ) (s : Plane R) : ℂ :=
  ∑ x ∈ cube X, integrand Q χ f s x

def slice (X : Finset R) (d : R) := X.filter fun x ↦ x+d ∈ X

def corr (χ : AddChar R ℂ) (X : Finset R) (f : R → ℂ) (d v : R) : ℂ :=
  ∑ x ∈ slice X d, f (x+d) * conj (f x) * χ (v*x)

def slices (X : Finset R) (h : V R) := Fintype.piFinset (fun i ↦ slice X (h i))

lemma mem_slices {X : Finset R} {h x : V R} :
    x ∈ slices X h ↔ x ∈ cube X ∧ x+h ∈ cube X := by
  simp only [slices, Fintype.mem_piFinset, slice, mem_filter, mem_cube, Pi.add_apply, forall_and]

lemma sum_shift (X T : Finset R) (hT : ∀ x ∈ X, ∀ y ∈ X, x-y ∈ T)
    (F : V R → V R → ℂ) :
    ∑ y ∈ cube X, ∑ x ∈ cube X, F y x =
      ∑ h ∈ cube T, ∑ x ∈ slices X h, F (x+h) x := by
  rw [← sum_product' (cube X) (cube X) F]
  have he : ∑ h ∈ cube T, ∑ x ∈ slices X h, F (x+h) x =
      ∑ p ∈ (cube T ×ˢ cube X).filter (fun p ↦ p.2+p.1 ∈ cube X), F (p.2+p.1) p.2 := by
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun h _ ↦ ?_
    have hh : slices X h = (cube X).filter fun x ↦ x+h ∈ cube X := by
      ext x
      simp only [mem_slices,mem_filter]
    rw [hh,sum_filter]
  rw [he]
  refine sum_bij' (fun p _ ↦ (p.1-p.2,p.2)) (fun p _ ↦ (p.2+p.1,p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hy,hx⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_cube.mpr ?_,hx⟩, ?_⟩
    · exact fun i ↦ hT _ (mem_cube.mp hy i) _ (mem_cube.mp hx i)
    · simpa using hy
  · intro p hp
    exact mem_product.mpr ⟨(mem_filter.mp hp).2, (mem_product.mp (mem_filter.mp hp).1).2⟩
  · intro p _; simp
  · intro p _; simp
  · intro p _; simp

lemma inner_expand (χ : AddChar R ℂ) (hχ : ∀ a, ‖χ a‖ = 1)
    (X T : Finset R) (hT : ∀ x ∈ X, ∀ y ∈ X, x-y ∈ T)
    (f : I → R → ℂ) (s : Plane R) :
    ((‖innerSum Q χ X f s‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ cube T, χ (Q.base h + s.1 * row Q.a h + s.2 * row Q.b h) *
        ∏ i, corr χ X (f i) (h i) (row (Q.N i) h) := by
  rw [innerSum,expand_sq,sum_shift X T hT (fun y x ↦ integrand Q χ f s y *
    conj (integrand Q χ f s x))]
  apply sum_congr rfl
  intro h _
  simp only [corr]
  rw [prod_univ_sum, mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [integrand, map_mul (starRingEnd ℂ), map_prod, Pi.add_apply]
  rw [mul_mul_mul_comm, char_diff χ hχ, eval_shift, AddChar.map_add_eq_mul, char_sum]
  simp only [prod_mul_distrib]
  ring

end TruthMines.Results.SevenQuadratics
