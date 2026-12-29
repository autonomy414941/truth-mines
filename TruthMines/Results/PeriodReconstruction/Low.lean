module

public import TruthMines.Results.PeriodReconstruction.Statement

/-! Split a homogeneous element of the ordinary square into low and middle terms. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

private def lowPart (g : σ → MvPolynomial σ K) (e : σ → ℕ) (I : Ideal (MvPolynomial σ K)) (d : ℕ)
    (L : Finset σ) : Submodule K (MvPolynomial σ K) where
  carrier := {p | ∃ b : L → MvPolynomial σ K, (∀ i, b i ∈ I ∧ (b i).IsHomogeneous (d-e i)) ∧
    ∑ i : L, g i * b i = p}
  zero_mem' := by
    refine ⟨0, fun i => ⟨I.zero_mem, isHomogeneous_zero _ _ _⟩, ?_⟩
    simp
  add_mem' := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    refine ⟨b+c, fun i =>
      ⟨I.add_mem (hb i).1 (hc i).1, (hb i).2.add (hc i).2⟩, ?_⟩
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  smul_mem' := by
    rintro a _ ⟨b, hb, rfl⟩
    refine ⟨fun i => C a * b i, fun i =>
      ⟨I.mul_mem_left _ (hb i).1, (hb i).2.C_mul a⟩, ?_⟩
    rw [MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem low_mem (g : σ → MvPolynomial σ K) (e : σ → ℕ) (I : Ideal (MvPolynomial σ K))
    (d : ℕ) (L : Finset σ) (i : σ) (hi : i ∈ L)
    (p : MvPolynomial σ K) (hp : p ∈ I) (hh : p.IsHomogeneous (d-e i)) :
    g i * p ∈ lowPart g e I d L := by
  classical
  let j : L := ⟨i,hi⟩
  refine ⟨Pi.single j p, ?_, ?_⟩
  · intro k
    by_cases h : k = j
    · subst k
      rw [Pi.single_eq_same]
      exact ⟨hp, hh⟩
    · rw [Pi.single_eq_of_ne h]
      exact ⟨I.zero_mem, isHomogeneous_zero _ _ _⟩
  · simp [Pi.single_apply, j]

private theorem low_mid_product (g : σ → MvPolynomial σ K) (e : σ → ℕ) (I : Ideal (MvPolynomial σ K))
    (d : ℕ) (L M : Finset σ)
    (hl : ∀ i, i ∈ L ↔ 2*e i < d)
    (hm : ∀ i, i ∈ M ↔ 2*e i = d)
    (hI : ∀ i, g i ∈ I) (hg : ∀ i, (g i).IsHomogeneous (e i))
    (U : Submodule K (MvPolynomial σ K)) (hU : ∀ i ∈ M, g i ∈ U)
    (i j : σ) (p : MvPolynomial σ K) :
    homogeneousComponent d ((g i*g j)*p) ∈ (lowPart g e I d L ⊔ U*U) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add]
    exact Submodule.add_mem _ hp hq
  | monomial v a =>
    have hv := isHomogeneous_monomial (d := v) a rfl
    rw [homogeneousComponent_of_mem (((hg i).mul (hg j)).mul hv)]
    split
    next hd =>
      by_cases hi : 2*e i < d
      · apply Submodule.mem_sup_left
        rw [mul_assoc]
        apply low_mem g e I d L i ((hl i).mpr hi) _ (I.mul_mem_right _ (hI j))
        rw [show d - e i = e j + v.degree by omega]
        exact (hg j).mul hv
      by_cases hj : 2*e j < d
      · apply Submodule.mem_sup_left
        rw [mul_comm (g i), mul_assoc]
        apply low_mem g e I d L j ((hl j).mpr hj) _ (I.mul_mem_right _ (hI i))
        rw [show d - e j = e i + v.degree by omega]
        exact (hg i).mul hv
      apply Submodule.mem_sup_right
      have hz : (monomial v a).IsHomogeneous 0 := by
        rwa [show v.degree = 0 by omega] at hv
      rw [totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hz),
        mul_comm (g i * g j), C_mul']
      exact (U*U).smul_mem _ (Submodule.mul_mem_mul
        (hU i ((hm i).mpr (by omega))) (hU j ((hm j).mpr (by omega))))
    next => exact Submodule.zero_mem _

/-- The low generators can each be used once, retaining a complementary
form in I. The remainder is quadratic in the degree-d/2 forms. -/
theorem low_mid (g : σ → MvPolynomial σ K) (e : σ → ℕ) (I : Ideal (MvPolynomial σ K))
    (d : ℕ) (L M : Finset σ)
    (hl : ∀ i, i ∈ L ↔ 2*e i < d)
    (hm : ∀ i, i ∈ M ↔ 2*e i = d)
    (hi : I = Ideal.span (Set.range g)) (hg : ∀ i, (g i).IsHomogeneous (e i))
    (U : Submodule K (MvPolynomial σ K)) (hU : ∀ i ∈ M, g i ∈ U)
    (F : MvPolynomial σ K) (hF : F.IsHomogeneous d) (hs : F ∈ I ^ 2) :
    ∃ b : L → MvPolynomial σ K, (∀ i, b i ∈ I ∧ (b i).IsHomogeneous (d-e i)) ∧
      ∃ q ∈ U*U, (∑ i : L, g i * b i) + q = F := by
  let V := lowPart g e I d L ⊔ U*U
  have hI (i : σ) : g i ∈ I := by rw [hi]; exact Ideal.mem_span_range_self
  have hp : F ∈ V := by
    suffices hx : ∀ p, homogeneousComponent d (F*p) ∈ V by
      simpa only [mul_one, homogeneousComponent_eq_self hF] using hx 1
    clear hF
    rw [hi, sq, Ideal.span_mul_span] at hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩ := hx
      exact low_mid_product g e I d L M hl hm hI hg U hU i j
    | zero => simp
    | add x y _ _ hx hy =>
      intro p
      rw [add_mul, map_add]
      exact V.add_mem (hx p) (hy p)
    | smul a x _ hx =>
      intro p
      rw [smul_eq_mul, mul_comm a x, mul_assoc]
      exact hx _
  obtain ⟨u, hu, q, hq, ht⟩ := Submodule.mem_sup.mp hp
  obtain ⟨b,hb,rfl⟩ := hu
  exact ⟨b,hb,q,hq,ht⟩

end TruthMines.Results.PeriodReconstruction
