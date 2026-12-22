module

public import TruthMines.HereditarilyIndecomposableIsometries.Basic
public import TruthMines.HereditarilyIndecomposableIsometries.Decomposition

/-!
# Two ways to contradict hereditary indecomposability

* `IsHereditarilyIndecomposable.false_of_contractions`: a normalised sequence `x` for which, up to a
  summable error, every finite coordinate projection is induced by a contraction of the whole space.
  Such a sequence is close to an unconditional basic sequence.
* `IsHereditarilyIndecomposable.eq_of_not_boundedBelowCofinite`: at most one scalar `μ` has the
  property that `A - μ` is not bounded below on any closed subspace of finite codimension.
-/

@[expose] public section

open Module Set

namespace TruthMines.HereditarilyIndecomposableIsometries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

omit [NormedSpace ℂ X] in
theorem sum_range_two_mul (f : ℕ → X) (N : ℕ) : ∑ j ∈ Finset.range (2 * N), f j =
    ∑ k ∈ Finset.range N, f (2 * k) + ∑ k ∈ Finset.range N, f (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

/-- A normalised sequence whose finite coordinate projections are induced, up to a summable error,
by contractions of `X` cannot exist in a hereditarily indecomposable space. -/
theorem IsHereditarilyIndecomposable.false_of_contractions [CompleteSpace X]
    (hX : IsHereditarilyIndecomposable X) (x : ℕ → X) (hx : ∀ n, ‖x n‖ = 1) (δ : ℕ → ℝ)
    (hδ : ∀ s : Finset ℕ, ∑ j ∈ s, δ j ≤ 1 / 2)
    (h : ∀ (s : Finset ℕ) (p : ℕ → Prop), ∃ Φ : X →L[ℂ] X, (∀ y, ‖Φ y‖ ≤ ‖y‖) ∧
      ∀ j ∈ s, (p j → ‖Φ (x j) - x j‖ ≤ δ j) ∧ (¬ p j → ‖Φ (x j)‖ ≤ δ j)) : False := by
  -- the error made by such a contraction on a finite combination
  have key : ∀ (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℂ) (M : ℝ),
      (∀ j ∈ s, ‖c j‖ ≤ M) → 0 ≤ M →
      ‖∑ j ∈ s with p j, c j • x j‖ ≤ ‖∑ j ∈ s, c j • x j‖ + M / 2 := by
    intro s p _ c M hM hM0
    obtain ⟨Φ, hΦ, hΦs⟩ := h s p
    have h1 : ∑ j ∈ s with p j, c j • x j =
        Φ (∑ j ∈ s, c j • x j) - ∑ j ∈ s, c j • (Φ (x j) - if p j then x j else 0) := by
      rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [smul_sub]
    have h2 : ‖∑ j ∈ s, c j • (Φ (x j) - if p j then x j else 0)‖ ≤ M / 2 := by
      calc ‖∑ j ∈ s, c j • (Φ (x j) - if p j then x j else 0)‖ ≤ ∑ j ∈ s, M * δ j := by
            refine norm_sum_le_of_le _ fun j hj => ?_
            have h3 : ‖Φ (x j) - if p j then x j else 0‖ ≤ δ j := by
              split_ifs with hp
              · exact (hΦs j hj).1 hp
              · rw [sub_zero]; exact (hΦs j hj).2 hp
            rw [norm_smul]
            exact mul_le_mul (hM j hj) h3 (norm_nonneg _) hM0
        _ = M * ∑ j ∈ s, δ j := by rw [Finset.mul_sum]
        _ ≤ M / 2 := by nlinarith [hδ s]
    rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add (hΦ _) h2)
  -- the coefficients are controlled by the norm of the combination
  have hcoef : ∀ (s : Finset ℕ) (c : ℕ → ℂ), ∀ j ∈ s, ‖c j‖ ≤ 2 * ‖∑ i ∈ s, c i • x i‖ := by
    intro s c j hj
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => ‖c i‖) ⟨j, hj⟩
    have h1 := key s (· = i) c ‖c i‖ hmax (norm_nonneg _)
    rw [Finset.filter_eq' s i, ite_eq_left hi, Finset.sum_singleton, norm_smul, hx, mul_one] at h1
    linarith [hmax j hj]
  have hli : LinearIndependent ℂ x := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    have := hcoef s c j hj
    rw [hc, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.mp this
  -- the spans of the even and of the odd terms
  let Y : Submodule ℂ X := Submodule.span ℂ (range fun k : ℕ => x (2 * k))
  let Z : Submodule ℂ X := Submodule.span ℂ (range fun k : ℕ => x (2 * k + 1))
  have hinf : ∀ φ : ℕ → ℕ, Function.Injective φ →
      ¬ FiniteDimensional ℂ (Submodule.span ℂ (range fun k => x (φ k))) := by
    intro φ hφ hfin
    have h1 : LinearIndependent ℂ fun k => x (φ k) := hli.comp φ hφ
    have h2 := (linearIndependent_span h1).finite
    exact not_finite ℕ
  have hsep : ∀ y ∈ Y, ∀ z ∈ Z, ‖y‖ ≤ 2 * ‖y + z‖ := by
    intro y hy z hz
    obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hy
    obtain ⟨b, hb⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hz
    let c : ℕ → ℂ := fun j => if Even j then a (j / 2) else b (j / 2)
    obtain ⟨N, hN⟩ : ∃ N, ∀ k, N ≤ k → a k = 0 ∧ b k = 0 := by
      refine ⟨(a.support ∪ b.support).sup id + 1, fun k hk => ?_⟩
      have h1 : k ∉ a.support ∪ b.support := fun hmem => by
        have := Finset.le_sup (f := id) hmem
        simp only [id] at this
        omega
      simpa [not_or] using h1
    have hy' : ∑ k ∈ Finset.range N, a k • x (2 * k) = y := by
      rw [← ha, Finsupp.sum]
      refine (Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_).symm
      · by_contra hk'
        exact (Finsupp.mem_support_iff.mp hk) (hN k (by simpa using hk')).1
      · rw [Finsupp.notMem_support_iff.mp hk, zero_smul]
    have hz' : ∑ k ∈ Finset.range N, b k • x (2 * k + 1) = z := by
      rw [← hb, Finsupp.sum]
      refine (Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_).symm
      · by_contra hk'
        exact (Finsupp.mem_support_iff.mp hk) (hN k (by simpa using hk')).2
      · rw [Finsupp.notMem_support_iff.mp hk, zero_smul]
    let s : Finset ℕ := Finset.range (2 * N)
    have hsum : ∀ f : ℕ → X, ∑ j ∈ s, f j =
        ∑ k ∈ Finset.range N, f (2 * k) + ∑ k ∈ Finset.range N, f (2 * k + 1) :=
      fun f => sum_range_two_mul f N
    have hyz : ∑ j ∈ s, c j • x j = y + z := by
      rw [hsum, ← hy', ← hz']
      congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
      · simp [c]
      · have h1 : ¬ Even (2 * k + 1) := by simp
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [c, ite_eq_right h1, h2]
    have hye : ∑ j ∈ s with Even j, c j • x j = y := by
      rw [Finset.sum_filter, hsum, ← hy']
      have h1 : ∀ k, ¬ Even (2 * k + 1) := fun k => by simp
      simp [c, h1]
    have h1 := key s Even c _ (hcoef s c) (by positivity)
    rw [hye, hyz] at h1
    linarith
  rcases hX.finiteDimensional_or_of_norm_le Y Z 2 hsep with h' | h'
  · exact hinf (fun k => 2 * k) (fun a b h => by simpa using h) h'
  · exact hinf (fun k => 2 * k + 1) (fun a b h => by simpa using h) h'

end TruthMines.HereditarilyIndecomposableIsometries
