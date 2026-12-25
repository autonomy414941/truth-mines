module

public import TruthMines.Results.SevenQuadratics.Expansion

/-! A common five-correlation bound for exact and approximate rational points. -/

@[expose] public section

open Finset
open scoped Classical ComplexConjugate
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {R : Type} [CommRing R] (Q : Form)

def expBox (χ : AddChar R ℂ) (X : Finset R) (f : I → R → ℂ) (g h : R → ℂ) : ℂ :=
  ∑ p ∈ cube X ×ˢ X ×ˢ X, χ (Q.eval p) * ((∏ i, f i (p.1 i)) * g p.2.1 * h p.2.2)

lemma expBox_swap (χ : AddChar R ℂ) (X : Finset R) (f : I → R → ℂ) (g h : R → ℂ) :
    expBox Q χ X f g h = ∑ s ∈ X ×ˢ X, innerSum Q χ X f s * (g s.1 * h s.2) := by
  rw [expBox,sum_product,sum_comm]
  apply sum_congr rfl
  intro s _
  rw [innerSum,sum_mul]
  apply sum_congr rfl
  intro x _
  simp only [integrand]
  ring

def transform (χ : AddChar R ℂ) (Y : Finset R) (w : R → ℝ) (a : R) :=
  ∑ y ∈ Y, (w y : ℂ) * χ (y*a)

/-- A positive majorant for the last two variables, with a bound and a
support condition on its transform. -/
structure Window (χ : AddChar R ℂ) (X Y : Finset R) (w : R → ℝ) (D : ℝ) (P : R → Prop) : Prop where
  sub : X ⊆ Y
  major : ∀ x ∈ X, 1 ≤ w x
  pos : ∀ y ∈ Y, 0 ≤ w y
  bound : ∀ a, ‖transform χ Y w a‖ ≤ D
  supp : ∀ a, ¬ P a → transform χ Y w a = 0

def testDiff (Q : Form) (T : Finset R) (P : R → Prop) :=
  (cube T).filter fun d ↦ P (row Q.a d) ∧ P (row Q.b d)

def majorSq (χ : AddChar R ℂ) (X Y : Finset R) (w : R → ℝ) (f : I → R → ℂ) :=
  ∑ s ∈ Y ×ˢ Y, (w s.1 * w s.2) * ‖innerSum Q χ X f s‖ ^ 2

variable {X Y T : Finset R} {χ : AddChar R ℂ} {w : R → ℝ} {D : ℝ} {P : R → Prop}

lemma first_cs (W : Window χ X Y w D P) (f : I → R → ℂ) {g h : R → ℂ}
    (hg : ∀ x ∈ X, ‖g x‖ ≤ 1) (hh : ∀ x ∈ X, ‖h x‖ ≤ 1) :
    ‖expBox Q χ X f g h‖ ^ 2 ≤ (#X : ℝ)^2 * majorSq Q χ X Y w f := by
  rw [expBox_swap]
  refine (complex_cs _ _).trans ?_
  rw [card_product,Nat.cast_mul,sq (#X : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsub : X ×ˢ X ⊆ Y ×ˢ Y := product_subset_product W.sub W.sub
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun s ↦ w s.1 * w s.2 * ‖innerSum Q χ X f s‖ ^ 2) ?_)
  swap
  · intro s hs _
    obtain ⟨hy,hz⟩ := mem_product.mp hs
    exact mul_nonneg (mul_nonneg (W.pos _ hy) (W.pos _ hz)) (sq_nonneg _)
  apply sum_le_sum
  intro s hs
  obtain ⟨hy,hz⟩ := mem_product.mp hs
  calc
    _ ≤ ‖innerSum Q χ X f s‖^2 := by
      rw [norm_mul, norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (hg _ hy)).trans (hh _ hz))) 2
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
      (W.major _ hy) (W.major _ hz))

lemma weight_sum (χ : AddChar R ℂ) (Y : Finset R) (w : R → ℝ) (a b c : R) (z : ℂ) :
    ∑ s ∈ Y ×ˢ Y, ((w s.1:ℂ) * (w s.2:ℂ)) * (χ (c + s.1*a + s.2*b) * z) =
      (transform χ Y w a * transform χ Y w b) * (χ c * z) := by
  rw [sum_product, transform,transform,sum_mul_sum,sum_mul]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro u _
  simp only [AddChar.map_add_eq_mul]
  ring

lemma major_expand (hχ : ∀ a, ‖χ a‖ = 1) (hT : ∀ x ∈ X, ∀ y ∈ X, x-y ∈ T)
    (f : I → R → ℂ) (Y : Finset R) (w : R → ℝ) :
    (majorSq Q χ X Y w f : ℂ) =
    ∑ d ∈ cube T, (transform χ Y w (row Q.a d) * transform χ Y w (row Q.b d)) *
      (χ (Q.base d) * ∏ i, corr χ X (f i) (d i) (row (Q.N i) d)) := by
  rw [majorSq,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, inner_expand Q χ hχ X T hT, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  exact weight_sum χ Y w _ _ _ _

lemma major_bound (W : Window χ X Y w D P) (hχ : ∀ a, ‖χ a‖ = 1)
    (hT : ∀ x ∈ X, ∀ y ∈ X, x-y ∈ T) (f : I → R → ℂ) :
    majorSq Q χ X Y w f ≤ D ^ 2 *
      ∑ d ∈ testDiff Q T P, ∏ i, ‖corr χ X (f i) (d i) (row (Q.N i) d)‖ := by
  have hp : 0 ≤ majorSq Q χ X Y w f := by
    refine sum_nonneg fun s hs ↦ ?_
    obtain ⟨hy,hz⟩ := mem_product.mp hs
    exact mul_nonneg (mul_nonneg (W.pos _ hy) (W.pos _ hz)) (sq_nonneg _)
  rw [← norm_ofReal_of_nonneg hp, major_expand Q hχ hT]
  refine (norm_sum_le _ _).trans ?_
  rw [testDiff, sum_filter,mul_sum]
  apply sum_le_sum
  intro d _
  split_ifs with h
  · rw [norm_mul,norm_mul,norm_mul,norm_prod,hχ,one_mul,sq D]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (W.bound _) (W.bound _) (norm_nonneg _) ((norm_nonneg _).trans (W.bound 0))) (prod_nonneg fun _ _ ↦ norm_nonneg _)
  · rcases not_and_or.mp h with ha|hb
    · simp [W.supp _ ha]
    · simp [W.supp _ hb]

lemma five_corr (W : Window χ X Y w D P) (hχ : ∀ a, ‖χ a‖ = 1)
    (hT : ∀ x ∈ X, ∀ y ∈ X, x-y ∈ T) (f : I → R → ℂ) {g h : R → ℂ}
    (hg : ∀ x ∈ X, ‖g x‖ ≤ 1) (hh : ∀ x ∈ X, ‖h x‖ ≤ 1) :
    ‖expBox Q χ X f g h‖ ^ 2 ≤ (#X:ℝ)^2 * (D^2 *
      ∑ d ∈ testDiff Q T P, ∏ i, ‖corr χ X (f i) (d i) (row (Q.N i) d)‖) :=
  (first_cs Q W f hg hh).trans (mul_le_mul_of_nonneg_left
    (major_bound Q W hχ hT f) (sq_nonneg _))

end TruthMines.Results.SevenQuadratics
