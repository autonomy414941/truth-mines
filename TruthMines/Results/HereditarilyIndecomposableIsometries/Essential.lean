module

public import TruthMines.Results.HereditarilyIndecomposableIsometries.Basic
public import TruthMines.Results.HereditarilyIndecomposableIsometries.Decomposition

/-!
# Essential scalars of an operator

If `A` is not bounded below on any closed subspace of finite codimension, then `A` has arbitrarily
small norm on suitable infinite-dimensional subspaces. In a hereditarily indecomposable space this
can happen for `A - μ` with at most one scalar `μ`.
-/

@[expose] public section

open Module Set

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If `A` is not bounded below on any closed subspace of finite codimension, then for every `ε > 0`
there is an infinite-dimensional subspace on which `A` has norm at most `ε`. -/
theorem exists_infinite_subspace_norm_le {A : X →L[ℂ] X} (hA : ¬ BoundedBelowCofinite A) {ε : ℝ}
    (hε : 0 < ε) : ∃ Y : Submodule ℂ X, ¬ FiniteDimensional ℂ Y ∧ ∀ y ∈ Y, ‖A y‖ ≤ ε * ‖y‖ := by
  classical
  -- unit vectors annihilated by finitely many functionals on which `A` is small
  have hunit : ∀ (s : Finset (X →L[ℂ] ℂ)) (η : ℝ), 0 < η →
      ∃ x : X, ‖x‖ = 1 ∧ (∀ f ∈ s, f x = 0) ∧ ‖A x‖ ≤ η := by
    intro s η hη
    let g : X →L[ℂ] (s → ℂ) := ContinuousLinearMap.pi fun f => f.1
    have hfin : FiniteDimensional ℂ (X ⧸ g.ker) :=
      (LinearMap.quotKerEquivRange g.toLinearMap).symm.finiteDimensional
    by_contra hcon
    push Not at hcon
    refine hA ⟨g.ker, g.isClosed_ker, hfin, η, hη, fun x hx => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h1 := hcon (((‖x‖⁻¹ : ℝ) : ℂ) • x)
      (by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])
      (fun f hf => by
        have h2 : g x = 0 := hx
        have h3 : f x = 0 := congrFun h2 ⟨f, hf⟩
        rw [map_smul, h3, smul_zero])
    rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_eq_div,
      lt_div_iff₀ hpos] at h1
    exact h1.le
  -- a triangular system of vectors and functionals
  let P : ℕ × X × (X →L[ℂ] ℂ) → Prop := fun q =>
    ‖q.2.1‖ = 1 ∧ q.2.2 q.2.1 = 1 ∧ ‖q.2.2‖ ≤ 1 ∧ ‖A q.2.1‖ ≤ ε * (1 / 4) ^ (q.1 + 1)
  let r : ℕ × X × (X →L[ℂ] ℂ) → ℕ × X × (X →L[ℂ] ℂ) → Prop := fun q q' =>
    q.1 < q'.1 ∧ q.2.2 q'.2.1 = 0
  obtain ⟨F, hP, hr⟩ := exists_seq_of_forall_finset_exists P r fun s _ => by
    let n := s.sup Prod.fst + 1
    obtain ⟨x, hx, hxs, hAx⟩ :=
      hunit (s.image fun q => q.2.2) (ε * (1 / 4) ^ (n + 1)) (by positivity)
    have hx0 : x ≠ 0 := fun h => by simp [h] at hx
    obtain ⟨f, hf, hfx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx0)
    refine ⟨(n, x, f), ⟨hx, ?_, hf.le, hAx⟩, fun q hq => ⟨?_, hxs _ (Finset.mem_image_of_mem _ hq)⟩⟩
    · change f x = 1
      rw [hfx, hx]; simp
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hq)
  let x : ℕ → X := fun n => (F n).2.1
  let f : ℕ → X →L[ℂ] ℂ := fun n => (F n).2.2
  have hmono : StrictMono fun n => (F n).1 := strictMono_nat_of_lt_succ fun n =>
    (hr n (n + 1) n.lt_succ_self).1
  have hAx : ∀ n, ‖A (x n)‖ ≤ ε * (1 / 4) ^ (n + 1) := fun n => by
    refine (hP n).2.2.2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (hmono.id_le n))
  have hfx : ∀ i j, i < j → f i (x j) = 0 := fun i j hij => (hr i j hij).2
  -- the coefficients are controlled by the norm
  have hcoef : ∀ (N : ℕ) (c : ℕ → ℂ), ∀ j < N,
      ‖c j‖ ≤ 2 ^ j * ‖∑ i ∈ Finset.range N, c i • x i‖ := by
    intro N c j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      let y := ∑ i ∈ Finset.range N, c i • x i
      have h1 : f j y = c j + ∑ i ∈ Finset.range j, c i * f j (x i) := by
        have h2 : f j y = ∑ i ∈ Finset.range N, c i * f j (x i) := by
          simp only [y, map_sum, map_smul, smul_eq_mul]
        have h3 : ∑ i ∈ Finset.range N, c i * f j (x i) =
            ∑ i ∈ Finset.range (j + 1), c i * f j (x i) := by
          refine (Finset.sum_subset (by simpa using hj) fun i _ hi => ?_).symm
          rw [hfx j i (by simpa using hi), mul_zero]
        rw [h2, h3, Finset.sum_range_succ, show f j (x j) = 1 from (hP j).2.1, mul_one, add_comm]
      have h4 : ‖f j y‖ ≤ ‖y‖ := by
        have := (f j).le_of_opNorm_le (hP j).2.2.1 y
        rwa [one_mul] at this
      have h5 : ‖∑ i ∈ Finset.range j, c i * f j (x i)‖ ≤ (2 ^ j - 1) * ‖y‖ := by
        calc ‖∑ i ∈ Finset.range j, c i * f j (x i)‖ ≤ ∑ i ∈ Finset.range j, 2 ^ i * ‖y‖ := by
              refine norm_sum_le_of_le _ fun i hi => ?_
              have hij : i < j := by simpa using hi
              have h6 : ‖f j (x i)‖ ≤ 1 := by
                have := (f j).le_of_opNorm_le (hP j).2.2.1 (x i)
                rwa [show ‖x i‖ = 1 from (hP i).1, one_mul] at this
              rw [norm_mul]
              calc ‖c i‖ * ‖f j (x i)‖ ≤ ‖c i‖ * 1 :=
                    mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
                _ ≤ _ := by rw [mul_one]; exact ih i hij (hij.trans hj)
          _ = (2 ^ j - 1) * ‖y‖ := by
              rw [← Finset.sum_mul, geom_sum_eq (by norm_num)]; norm_num
      have h7 : c j = f j y - ∑ i ∈ Finset.range j, c i * f j (x i) := by rw [h1]; ring
      calc ‖c j‖ ≤ ‖f j y‖ + ‖∑ i ∈ Finset.range j, c i * f j (x i)‖ := by
            rw [h7]; exact norm_sub_le _ _
        _ ≤ ‖y‖ + (2 ^ j - 1) * ‖y‖ := add_le_add h4 h5
        _ = 2 ^ j * ‖y‖ := by ring
  have hli : LinearIndependent ℂ x := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    let N := s.sup id + 1
    have hsN : s ⊆ Finset.range N := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    have h1 : ∑ i ∈ Finset.range N, (if i ∈ s then c i else 0) • x i = 0 := by
      rw [← hc, ← Finset.sum_subset hsN fun i _ hi => by simp [hi]]
      exact Finset.sum_congr rfl fun i hi => by simp [hi]
    have h2 := hcoef N (fun i => if i ∈ s then c i else 0) j (Finset.mem_range.mp (hsN hj))
    rw [h1, norm_zero, mul_zero] at h2
    simpa [hj] using norm_le_zero_iff.mp h2
  refine ⟨Submodule.span ℂ (range x), fun hfin => ?_, fun y hy => ?_⟩
  · have h2 := (linearIndependent_span hli).finite
    exact not_finite ℕ
  · obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hy
    let N := a.support.sup id + 1
    have hsN : a.support ⊆ Finset.range N := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    have hy' : ∑ i ∈ Finset.range N, a i • x i = y := by
      rw [← ha, Finsupp.sum]
      exact (Finset.sum_subset hsN fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]).symm
    calc ‖A y‖ = ‖∑ i ∈ Finset.range N, a i • A (x i)‖ := by rw [← hy', map_sum]; simp
      _ ≤ ∑ i ∈ Finset.range N, (1 / 2) ^ (i + 1) * (ε / 2 * ‖y‖) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          have h1 := hcoef N a i (Finset.mem_range.mp hi)
          rw [hy'] at h1
          rw [norm_smul]
          calc ‖a i‖ * ‖A (x i)‖ ≤ (2 ^ i * ‖y‖) * (ε * (1 / 4) ^ (i + 1)) :=
                mul_le_mul h1 (hAx i) (norm_nonneg _) (by positivity)
            _ = (2 * (1 / 4)) ^ i * (1 / 4) * (ε * ‖y‖) := by rw [mul_pow, pow_succ]; ring
            _ = _ := by rw [pow_succ]; norm_num; ring
      _ = (∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i) * (ε / 4 * ‖y‖) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
      _ ≤ 2 * (ε / 4 * ‖y‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact sum_geometric_two_le N
      _ ≤ ε * ‖y‖ := by nlinarith [norm_nonneg y, mul_nonneg hε.le (norm_nonneg y)]

/-- In a hereditarily indecomposable space, `A - μ` fails to be bounded below on every closed
subspace of finite codimension for at most one scalar `μ`. -/
theorem IsHereditarilyIndecomposable.eq_of_not_boundedBelowCofinite [CompleteSpace X]
    (hX : IsHereditarilyIndecomposable X) (A : X →L[ℂ] X) {μ ν : ℂ}
    (hμ : ¬ BoundedBelowCofinite (A - μ • 1)) (hν : ¬ BoundedBelowCofinite (A - ν • 1)) :
    μ = ν := by
  by_contra hne
  have hd : 0 < ‖ν - μ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let ε := ‖ν - μ‖ / 4
  have hε : 0 < ε := by positivity
  obtain ⟨Y, hYinf, hY⟩ := exists_infinite_subspace_norm_le hμ hε
  obtain ⟨Z, hZinf, hZ⟩ := exists_infinite_subspace_norm_le hν hε
  let M := ‖A - ν • 1‖
  have hsep : ∀ y ∈ Y, ∀ z ∈ Z, ‖y‖ ≤ ((M + ε) / (2 * ε)) * ‖y + z‖ := by
    intro y hy z hz
    have h1 : (ν - μ) • y = (A - μ • 1) y - ((A - ν • 1) (y + z) - (A - ν • 1) z) := by
      rw [map_add, add_sub_cancel_right]
      simp only [sub_apply, smul_apply, one_apply_eq_self, sub_smul]
      abel
    have h2 : ‖ν - μ‖ * ‖y‖ ≤ ε * ‖y‖ + (M * ‖y + z‖ + ε * ‖z‖) := by
      rw [← norm_smul, h1]
      refine (norm_sub_le _ _).trans (add_le_add (hY y hy) ?_)
      exact (norm_sub_le _ _).trans (add_le_add ((A - ν • 1).le_opNorm _) (hZ z hz))
    have h3 : ‖z‖ ≤ ‖y + z‖ + ‖y‖ := by
      have : z = (y + z) - y := by abel
      calc ‖z‖ = ‖(y + z) - y‖ := by rw [← this]
        _ ≤ _ := norm_sub_le _ _
    have h4 : ‖ν - μ‖ = 4 * ε := by simp only [ε]; ring
    rw [h4] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hε.le]
  rcases hX.finiteDimensional_or_of_norm_le Y Z _ hsep with h | h
  · exact hYinf h
  · exact hZinf h

end TruthMines.Results.HereditarilyIndecomposableIsometries
