module

public import TruthMines.Results.BernoulliEndpoint.Phase

/-!
# Counting collisions by character orthogonality
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

open scoped ComplexConjugate

variable {G ι : Type} [AddCommGroup G] [Fintype G]

lemma orthogonal (χ ψ : AddChar G ℂ) :
    ∑ x, χ x * conj (ψ x) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  have he (x : G) : χ x * conj (ψ x) = (χ - ψ) x := by
    rw [← ψ.inv_apply_eq_conj]
    rw [AddChar.sub_apply', div_eq_mul_inv]
  simp only [he]
  rw [AddChar.sum_eq_ite]
  simp only [sub_eq_zero]

/-- Every equal pair contributes the full group size. -/
lemma second_moment {α : Type} (s : Finset α) (χ : α → AddChar G ℂ) :
    ∑ x, ‖∑ a ∈ s, χ a x‖ ^ 2 =
      (Fintype.card G : ℝ) * (∑ a ∈ s, ∑ b ∈ s, if χ a = χ b then (1:ℝ) else 0) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
    Complex.ofReal_mul, Complex.ofReal_natCast, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero]
  have h (x : G) : (∑ a ∈ s, χ a x) * (∑ b ∈ s, conj (χ b x)) =
      ∑ a ∈ s, ∑ b ∈ s, χ a x * conj (χ b x) := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ ↦ mul_sum ..
  simp only [h]
  rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ by
    rw [orthogonal]
    split <;> simp

lemma distinct_moment {α : Type} (s : Finset α) (χ : α → AddChar G ℂ)
    (hi : Set.InjOn χ s) :
    ∑ x, ‖∑ a ∈ s, χ a x‖ ^ 2 = (Fintype.card G : ℝ) * s.card := by
  rw [second_moment]
  congr 1
  refine Eq.trans (b := ∑ _ ∈ s, (1:ℝ)) ?_ (by simp)
  apply sum_congr rfl
  intro a ha
  have hh (b) (hb : b ∈ s) : (if χ a = χ b then (1:ℝ) else 0) =
      if a = b then 1 else 0 := by simp only [hi.eq_iff ha hb]
  rw [sum_congr rfl hh]
  simp [ha]

def label (χ : ι → AddChar G ℂ) (A : Finset ι) := ∑ i ∈ A, χ i

def deltaProd (χ : ι → AddChar G ℂ) (x : G) (T : Finset ι) :=
  ∏ i ∈ T, (conj (χ i x) - 1)

def packet (χ : ι → AddChar G ℂ) (U : Finset (Finset ι)) (x : G) (T : Finset ι) :=
  ∑ A ∈ U with T ⊆ A, label χ A x

lemma expansion_single (χ : ι → AddChar G ℂ) (x : G) {s A : Finset ι} (ha : A ⊆ s) :
    ∑ T ∈ s.powerset, deltaProd χ x T *
      (if T ⊆ A then label χ A x else 0) = 1 := by
  rw [← sum_subset (powerset_mono.mpr ha) (fun T _ ht ↦ by
    simp [show ¬T ⊆ A from mt mem_powerset.mpr ht])]
  rw [sum_congr rfl (g := fun T ↦ deltaProd χ x T * label χ A x)
    (fun T hT ↦ by rw [ite_eq_left (mem_powerset.mp hT)])]
  rw [← sum_mul]
  unfold deltaProd label
  rw [← prod_add_one, AddChar.sum_apply, ← prod_mul_distrib]
  exact prod_eq_one fun i _ ↦ by
    rw [sub_add_cancel, ← AddChar.inv_apply_eq_conj, inv_mul_cancel₀]
    exact norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; norm_num)

lemma expansion (χ : ι → AddChar G ℂ) (s : Finset ι) (U : Finset (Finset ι))
    (hs : U ⊆ s.powerset) (x : G) :
    ∑ T ∈ s.powerset, deltaProd χ x T * packet χ U x T = (U.card : ℂ) := by
  unfold packet
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  exact Eq.trans (sum_congr rfl (g := fun _ ↦ (1:ℂ)) (fun A hA ↦
    expansion_single χ x (mem_powerset.mp (hs hA)))) (by simp)

end TruthMines.Results.BernoulliEndpoint
