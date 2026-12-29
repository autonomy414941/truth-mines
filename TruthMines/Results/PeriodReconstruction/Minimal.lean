module

public import TruthMines.Results.PeriodReconstruction.Statement
public import TruthMines.Results.PeriodReconstruction.Gradient
public import TruthMines.Results.PeriodReconstruction.Weight
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A second weighted determinant forces the factors to generate the original ideal. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

variable [Fintype σ] [DecidableEq σ]

private theorem unit_change (e b : σ → ℕ) (B : Matrix σ σ (MvPolynomial σ K))
    (hs : ∑ i, e i = ∑ i, b i)
    (hr : ∀ i j, (b i < e j → B i j = 0) ∧
      (b i = e j → ∃ c : K, B i j = C c))
    (hn : B.det ≠ 0) : IsUnit B.det := by
  apply detUnit B hn
  intro τ hp
  have hl (i : σ) : e i ≤ b (τ i) :=
    le_of_not_gt fun h => hp (prod_eq_zero (mem_univ i) ((hr (τ i) i).1 h))
  have heq (i : σ) : b (τ i) = e i := by
    by_contra h
    have hlt : ∑ j, e j < ∑ j, b (τ j) :=
      sum_lt_sum (fun j _ => hl j) ⟨i, mem_univ i, lt_of_le_of_ne (hl i) (Ne.symm h)⟩
    rw [Equiv.sum_comp τ b, hs] at hlt
    exact lt_irrefl _ hlt
  have hc (i : σ) : (B (τ i) i).IsHomogeneous 0 := by
    obtain ⟨a, ha⟩ := (hr (τ i) i).2 (heq i)
    rw [ha]
    exact isHomogeneous_C _ _
  simpa only [sum_const_zero] using
    (IsHomogeneous.prod univ (fun i => B (τ i) i) (fun _ => 0) fun i _ => hc i)

private theorem minimal (e b : σ → ℕ) (g w u : σ → MvPolynomial σ K)
    (hs : ∑ i, e i = ∑ i, b i)
    (hg : ∀ i, (g i).IsHomogeneous (e i))
    (hw : ∀ i, (w i).IsHomogeneous (b i))
    (hm : ∀ i, w i ∈ Ideal.span (Set.range g))
    (hu : ∀ i, u i ∈ Ideal.span (Set.range w))
    (hr : ∀ A : Matrix σ σ (MvPolynomial σ K), A *ᵥ g = u → A.det ≠ 0) :
    Ideal.span (Set.range g) = Ideal.span (Set.range w) := by
  choose B hB hd using fun i => equations hg (hw i) (hm i)
  let M := Matrix.of B
  have hM : M *ᵥ g = w := funext hB
  choose A hA using fun i => Ideal.mem_span_range_iff_exists_fun.mp (hu i)
  have h' : (Matrix.of A * M) *ᵥ g = u := by
    rw [← mulVec_mulVec, hM]
    exact funext hA
  have hn : M.det ≠ 0 := by
    intro hz
    apply hr _ h'
    rw [det_mul, hz, mul_zero]
  have hunit := unit_change e b M hs hd hn
  let J := Ideal.span (Set.range w)
  let f := Ideal.Quotient.mk J
  have hz (i : σ) : f (w i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr Ideal.mem_span_range_self
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (hunit.map f).mul_left_cancel
    rw [mul_zero, ← cramer_image f M g i]
    exact sum_eq_zero fun j _ => by rw [hM, hz, mul_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hm i

/-- A sum of products in the ideal cannot leave out a generator, since
its gradient would then admit a singular coefficient matrix. -/
theorem recover (g : σ → MvPolynomial σ K) (e : σ → ℕ) (F : MvPolynomial σ K) (d r : ℕ)
    (hc : Fintype.card σ = r+r)
    (hs : 2 * (∑ i, e i) = Fintype.card σ * d)
    (hg : ∀ i, (g i).IsHomogeneous (e i))
    (hr : ∀ A : Matrix σ σ (MvPolynomial σ K), A *ᵥ g = (fun k => pderiv k F) → A.det ≠ 0)
    (a : Fin r → ℕ) (u v : Fin r → MvPolynomial σ K)
    (ha : ∀ i, 0 < a i ∧ a i < d ∧ (u i).IsHomogeneous (a i) ∧
      (v i).IsHomogeneous (d-a i) ∧ u i ∈ Ideal.span (Set.range g) ∧
      v i ∈ Ideal.span (Set.range g))
    (hf : (∑ i, u i * v i) = F) : Paired F (Ideal.span (Set.range g)) d r := by
  refine ⟨a,u,v, fun i => ⟨(ha i).1, (ha i).2.1, (ha i).2.2.1,
    (ha i).2.2.2.1⟩, hf, ?_⟩
  let Z := Fintype.equivOfCardEq (show Fintype.card σ = Fintype.card (Fin r ⊕ Fin r)
    by simp [hc])
  let b : (Fin r ⊕ Fin r) → ℕ := Sum.elim a (fun i => d - a i)
  let w : (Fin r ⊕ Fin r) → MvPolynomial σ K := Sum.elim u v
  have hb (j : Fin r ⊕ Fin r) :
      (w j).IsHomogeneous (b j) ∧ w j ∈ Ideal.span (Set.range g) := by
    cases j with
    | inl i => exact ⟨(ha i).2.2.1, (ha i).2.2.2.2.1⟩
    | inr i => exact ⟨(ha i).2.2.2.1, (ha i).2.2.2.2.2⟩
  have he : ∑ i, e i = ∑ i, (b ∘ Z) i := by
    rw [show (∑ i, (b ∘ Z) i) = ∑ i, b i from Equiv.sum_comp Z b,
      Fintype.sum_sum_type, ← sum_add_distrib]
    have hd (i : Fin r) : b (Sum.inl i) + b (Sum.inr i) = d :=
      Nat.add_sub_of_le (ha i).2.1.le
    simp only [hd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hc, add_mul] at hs
    omega
  have hset : Set.range (w ∘ Z) = Set.range u ∪ Set.range v := by
    ext p
    constructor
    · rintro ⟨i,rfl⟩
      change w (Z i) ∈ _
      cases Z i with
      | inl j => exact Or.inl ⟨j,rfl⟩
      | inr j => exact Or.inr ⟨j,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨Z.symm (.inl i), by simp [w]⟩
      · exact ⟨Z.symm (.inr i), by simp [w]⟩
  rw [← hset]
  refine minimal e _ g _ _ he hg (fun i => (hb (Z i)).1) (fun i => (hb (Z i)).2) ?_ hr
  intro k
  rw [hset, ← hf, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [pderiv_mul]
  exact Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨i,rfl⟩)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl ⟨i,rfl⟩)))

end TruthMines.Results.PeriodReconstruction
