import TruthMines.SquarefreeBoxes.Tail

/-! # Counting incidences of nonzero values with square moduli -/

open Real Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α : Type} [Fintype α]

def hits (F : MvPolynomial α ℤ) (N m : ℕ) :=
  (cube α N).filter fun x => output F x ≠ 0 ∧ (m : ℤ)^2 ∣ output F x

def actual (F : MvPolynomial α ℤ) (N m : ℕ) : ℝ := #(hits F N m)

lemma actual_nonneg (F : MvPolynomial α ℤ) (N m : ℕ) : 0 ≤ actual F N m :=
  Nat.cast_nonneg _

def onSet (F : MvPolynomial α ℤ) (r : Finset (α → ℕ)) (m : ℕ) :=
  r.filter fun x => output F x ≠ 0 ∧ (m : ℤ)^2 ∣ output F x

def SetTail (F : MvPolynomial α ℤ) (r : Finset (α → ℕ)) (N d : ℕ) (C δ : ℝ) : Prop :=
  ∀ Z : ℝ, 0 < Z → Z ≤ N → ∀ u : Finset (α → ℕ),
    (∀ x ∈ u, x ∈ r ∧ HasSquare F Z x) →
    Z * #u ≤ C * (N : ℝ)^d * (N : ℝ)^δ

abbrev Pair (α : Type) := Σ _ : ℕ, (α → ℕ)

def trunc (N : ℕ) (i : Pair α) : ℝ := min (i.1 : ℝ) (N : ℝ)

lemma fibre_card (F : MvPolynomial α ℤ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 0 < N → ∀ r ⊆ cube α N,
    ∀ s : Finset ℕ, (∀ m ∈ s, Squarefree m) →
    ∀ x : α → ℕ, ∀ u ⊆ s.sigma (onSet F r), (∀ i ∈ u, i.2 = x) →
      (#u : ℝ) ≤ B * (N : ℝ)^δ := by
  obtain ⟨B,hB,h⟩ := output_choices F (B := 1) zero_le_one hd
  refine ⟨B,hB,?_⟩
  intro N hN r hr s hs x u hu he
  rcases u.eq_empty_or_nonempty with h0 | ⟨i,hi⟩
  · rw [h0, card_empty, Nat.cast_zero]; positivity
  have hh (j) (hj : j ∈ u) :
      j.1 ∈ s ∧ x ∈ cube α N ∧ output F x ≠ 0 ∧ (j.1 : ℤ)^2 ∣ output F x := by
    obtain ⟨hm,hx⟩ := mem_sigma.mp (hu hj)
    rw [he j hj, onSet, mem_filter] at hx
    exact ⟨hm,hr hx.1,hx.2⟩
  obtain ⟨-,hx,hn,-⟩ := hh i hi
  have hi' : Set.InjOn (fun i : Pair α => i.1) ↑u := by
    intro a ha b hb hab
    exact Sigma.ext hab (heq_of_eq ((he a ha).trans (he b hb).symm))
  rw [← card_image_of_injOn hi']
  have hb := h N (by exact_mod_cast hN) x
    (fun j => by exact_mod_cast (mem_cube.mp hx j).le) hn (u.image (fun i => i.1)) (by
      intro m hm
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      obtain ⟨hm,-,-,hm'⟩ := hh j hj
      exact ⟨Int.natCast_dvd.mp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hm'), hs _ hm⟩)
  simpa using hb

theorem pair_tail (F : MvPolynomial α ℤ) (d : ℕ)
    {C δ : ℝ} (hC : 0 < C) (hd : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 0 < N → ∀ r ⊆ cube α N,
    SetTail F r N d C (δ/2) → ∀ s : Finset ℕ, (∀ m ∈ s, Squarefree m) →
    ∀ t ⊆ s.sigma (onSet F r), ∀ Y : ℝ, 0 < Y → (∀ i ∈ t, Y ≤ trunc N i) →
      (#t : ℝ) * Y ≤ A * (N : ℝ)^((d : ℝ)+δ) := by
  obtain ⟨B,hB,hb⟩ := fibre_card F (half_pos hd)
  refine ⟨2*C*B,by positivity,?_⟩
  intro N hN r hr hc s hs t ht Y hY hy
  rcases t.eq_empty_or_nonempty with h0 | ⟨i,hi⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul]; positivity
  have h := hc (Y/2) (half_pos hY) ((half_le_self hY.le).trans (le_min_iff.mp
    (hy i hi)).2) (t.image (fun j => j.2)) (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hm,hx⟩ := mem_sigma.mp (ht hj)
      obtain ⟨hx,hn,hm'⟩ := mem_filter.mp hx
      exact ⟨hx,hn,j.1,hs _ hm,(half_lt_self hY).trans_le (le_min_iff.mp (hy j hj)).1,hm'⟩)
  have hc' := count_by t (t.image (fun j => j.2)) 1 (fun _ => B * (N : ℝ)^(δ/2))
    (fun j x => j.2 = x) (fun j hj => ⟨_,mem_image_of_mem _ hj,rfl⟩)
    (fun x _ u hu he => by rw [one_mul]; exact hb N hN r hr s hs x u (hu.trans ht) he)
  rw [one_mul,sum_const,nsmul_eq_mul] at hc'
  apply (mul_le_mul_of_nonneg_right hc' hY.le).trans
  rw [rpow_add (by positivity : 0 < (N : ℝ)), rpow_natCast,
    show (N : ℝ)^δ = (N : ℝ)^(δ/2) * (N : ℝ)^(δ/2) from
      by rw [← rpow_add (by positivity : 0 < (N : ℝ)), add_halves]]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ B * (N : ℝ)^(δ/2))]

end SquarefreeBoxes
