module

public import TruthMines.Results.MahlerPeriods.QuotientGerms

/-!
# A finite initial segment determines the coefficient field

In a polynomial Mahler system the order of the diagonal factor on the
left can delay the recurrence for the Taylor coefficients. Once the index
exceeds every such order, the power substitution on the right ensures
that only strictly earlier coefficients are needed.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Filter Topology

variable {K : Subfield ℂ} {q : ℕ}

private theorem power_coeff (hq : 1 < q) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ)
    (hc : ∀ m : ℕ, m*q ≤ k → iteratedDeriv m f 0 ∈ K) :
    iteratedDeriv k (fun z : ℂ => f (z ^ q)) 0 ∈ K := by
  let g : ℂ → ℂ := fun z => z ^ q
  have hg : AnalyticAt ℂ g 0 := analyticAt_id.pow _
  have hg0 : g 0 = 0 := zero_pow (Nat.zero_lt_of_lt hq).ne'
  change iteratedDeriv k (f ∘ g) 0 ∈ K
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    cases k with
    | zero => simpa [hg0] using hc 0 (by simp)
    | succ k =>
      have hf' : AnalyticAt ℂ f (g 0) := by rwa [hg0]
      have he : deriv (f ∘ g) =ᶠ[𝓝 0] (deriv f ∘ g) * deriv g := by
        filter_upwards [hg.eventually_analyticAt,
          hg.continuousAt.eventually hf'.eventually_analyticAt] with z hj hi
        exact (hi.differentiableAt.hasDerivAt.comp z hj.differentiableAt.hasDerivAt).deriv
      rw [iteratedDeriv_succ', he.iteratedDeriv_eq,
        iteratedDeriv_mul (hf'.deriv.comp hg).contDiffAt hg.deriv.contDiffAt]
      refine K.sum_mem fun i hi => ?_
      rw [← iteratedDeriv_succ', show g = (fun z : ℂ => z ^ q) from rfl, iteratedDeriv_fun_pow_zero]
      split
      · rename_i h
        refine mul_mem (mul_mem (natCast_mem _ _) ?_) (natCast_mem _ _)
        refine ih i (Finset.mem_range.mp hi) hf.deriv fun m hm => ?_
        rw [← iteratedDeriv_succ']
        exact hc (m+1) (by rw [Nat.succ_mul]; omega)
      · simp

variable {I : Type} [Fintype I]

/-- Propagate membership of Taylor coefficients in a field, after clearing
denominators separately in each row. -/
theorem taylor_recurrence {f v : I → ℂ → ℂ} {u : I → I → ℂ → ℂ}
    (hq : 1 < q) (hf : ∀ i, AnalyticAt ℂ (f i) 0) (hv : ∀ i, TaylorOver K 0 (v i))
    (hu : ∀ i j, TaylorOver K 0 (u i j))
    (he : ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), v i z * f i z = ∑ j, u i j z * f j (z ^ q))
    (d : I → ℕ) (h0 : ∀ i n, n < d i → iteratedDeriv n (v i) 0 = 0)
    (hd : ∀ i, iteratedDeriv (d i) (v i) 0 ≠ 0)
    (hc : ∀ i n, n ≤ Finset.univ.sup d → iteratedDeriv n (f i) 0 ∈ K) :
    ∀ i, TaylorOver K 0 (f i) := by
  have hg : AnalyticAt ℂ (fun z : ℂ => z ^ q) 0 := analyticAt_id.pow q
  have hp (j : I) : AnalyticAt ℂ (fun z : ℂ => f j (z ^ q)) 0 :=
    (show AnalyticAt ℂ (f j) ((fun z : ℂ => z ^ q) 0) by
      dsimp only; rw [zero_pow (Nat.zero_lt_of_lt hq).ne']; exact hf _).comp (f := fun z : ℂ => z ^ q) hg
  intro i
  refine ⟨hf i, fun n => ?_⟩
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hn : n ≤ Finset.univ.sup d
    · exact hc _ _ hn
    have hdi : d i < n := lt_of_le_of_lt (Finset.le_sup (f := d) (Finset.mem_univ _))
      (lt_of_not_ge hn)
    let w (j : I) := u i j * fun z : ℂ => f j (z ^ q)
    have hw (j : I) : AnalyticAt ℂ (w j) 0 := (hu i j).analytic.mul (hp j)
    have eq : v i * f i =ᶠ[𝓝 0] ∑ j, w j := by
      have ha : AnalyticAt ℂ (∑ j, w j) 0 := Finset.analyticAt_sum _ (fun j _ => hw j)
      apply (((hv i).analytic.mul (hf i)).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        ha.continuousAt).mp
      filter_upwards [he i] with z hz
      rw [Finset.sum_apply]
      exact hz
    refine QuotientOver.cancel_coeff (hv i) (hf i) (h0 i) (hd i) (fun k hk => ih k hk i) ?_
    rw [eq.iteratedDeriv_eq, iteratedDeriv_sum (fun j _ => (hw j).contDiffAt)]
    refine K.sum_mem fun j _ => ?_
    unfold w
    rw [iteratedDeriv_mul (hu i j).analytic.contDiffAt (hp j).contDiffAt]
    refine K.sum_mem fun k _ => mul_mem (mul_mem (natCast_mem _ _) ((hu i j).coeff _))
      (power_coeff hq (hf j) _ (fun m hm => ih m ?_ j))
    have := Nat.mul_le_mul_left m (show 2 ≤ q from hq)
    omega

end TruthMines.MahlerPeriods
