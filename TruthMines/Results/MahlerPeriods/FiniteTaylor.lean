module

public import TruthMines.Results.MahlerPeriods.Systems
import TruthMines.Results.MahlerPeriods.TaylorRecurrence

/-!
# A single number field for every coefficient of a Mahler system

One can clear denominators even if the matrix has poles at zero. Adjoin
the coefficients of the resulting polynomials and a finite initial segment
of the jets. The power substitution then gives a triangular recurrence.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.MahlerSystem

open Core.NumberTheory.Transcendence Filter Topology Polynomial

variable {I : Type} [Fintype I] {f : I → ℂ → ℂ} {q : ℕ}

private theorem finite_envelope {J : Type} [Finite J] (x : J → ℂ) (hx : ∀ j, x j ∈ qbar) :
    ∃ F : IntermediateField ℚ ℂ, Module.Finite ℚ F ∧ ∀ j, x j ∈ F := by
  refine ⟨IntermediateField.adjoin ℚ (Set.range x), ?_, fun j =>
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)⟩
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨j, rfl⟩
  exact (mem_algebraicClosure_iff.mp (hx j)).isIntegral

private theorem polynomial_coeff (P : Polynomial qbar) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => aeval z P) 0 = (n.factorial : ℂ) * (P.coeff n : ℂ) := by
  induction n generalizing P with
  | zero =>
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero,
      aeval_def, ← map_zero (algebraMap qbar ℂ), eval₂_at_apply]
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', show deriv (fun z : ℂ => aeval z P) = _ from
      funext (fun z : ℂ => P.deriv_aeval (x := z)), ih, coeff_derivative, Nat.factorial_succ]
    simp only [IntermediateField.coe_mul, IntermediateField.coe_add, show ((n : qbar) : ℂ) = n from
      map_natCast (algebraMap qbar ℂ) n,
      IntermediateField.coe_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private theorem polynomial_envelope {J : Type} [Finite J] (P : J → Polynomial qbar) :
    ∃ F : IntermediateField ℚ ℂ, Module.Finite ℚ F ∧
      ∀ G : IntermediateField ℚ ℂ, F ≤ G → ∀ j, TaylorOver G.toSubfield 0 (fun z => aeval z (P j)) := by
  let c (s : Σ j, Fin ((P j).natDegree + 1)) : ℂ := ((P s.1).coeff s.2 : ℂ)
  obtain ⟨F, hf, hc⟩ := finite_envelope c (fun s => ((P s.1).coeff s.2).property)
  refine ⟨F, hf, fun G h j => ⟨(P j).differentiable_aeval.analyticAt _, fun n => ?_⟩⟩
  rw [polynomial_coeff]
  refine mul_mem (natCast_mem _ _) ?_
  rcases le_or_gt n (P j).natDegree with hn | hn
  · exact h (hc ⟨j, ⟨n, Nat.lt_succ_iff.mpr hn⟩⟩)
  · simp [coeff_eq_zero_of_natDegree_lt hn]

private theorem clear_rows (h : MahlerSystem q f) :
    ∃ (D : I → Polynomial qbar) (R : I → I → Polynomial qbar), (∀ i, D i ≠ 0) ∧
      ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), aeval z (D i) * f i z =
        ∑ j, aeval z (R i j) * f j (z ^ q) := by
  classical
  obtain ⟨P, Q, hQ, he⟩ := h.equation
  let B (i j : I) := ∏ k ∈ Finset.univ.erase j, Q i k
  refine ⟨fun i => ∏ j, Q i j, fun i j => P i j * B i j,
    fun i => Finset.prod_ne_zero_iff.mpr (fun j _ => hQ i j), fun i => ?_⟩
  filter_upwards [he i, eventually_all.mpr (fun j => eventually_aeval_ne (hQ i j) 0)] with z hz hn
  rw [hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : (∏ k, Q i k) = Q i j * B i j :=
    (Finset.mul_prod_erase Finset.univ (Q i) (Finset.mem_univ _)).symm
  rw [hd, map_mul, map_mul]
  have := hn j
  field_simp

/-- Although each Taylor coefficient is only assumed algebraic, the
system forces all of them into a common finite extension of the rationals. -/
theorem finite_taylor (h : MahlerSystem q f) :
    ∃ F : IntermediateField ℚ ℂ, Module.Finite ℚ F ∧ ∀ i, AlgebraicTaylor (f i) F := by
  classical
  obtain ⟨D, R, hD, he⟩ := clear_rows h
  obtain ⟨A, ha, hA⟩ := polynomial_envelope D
  obtain ⟨B, hb, hB⟩ := polynomial_envelope (Function.uncurry R)
  have hv := hA A le_rfl
  have hn (i : I) := QuotientOver.nonzero_order (hv i).analytic (eventually_aeval_ne (hD i) 0)
  let d (i : I) := Nat.find (hn i)
  let c (p : I × Fin (Finset.univ.sup d + 1)) := iteratedDeriv p.2 (f p.1) 0
  have ht (i : I) := algebraicTaylor_iff.mp (h.taylor i)
  obtain ⟨C, hc, hC⟩ := finite_envelope c (fun p => (ht p.1).coeff p.2)
  let F := A ⊔ B ⊔ C
  have hR (i j : I) : TaylorOver F.toSubfield 0 (fun z => aeval z (R i j)) :=
    hB F (le_sup_of_le_left le_sup_right) (i, j)
  refine ⟨F, inferInstance, fun i => algebraicTaylor_iff.mpr (taylor_recurrence
    h.base (fun j => (ht j).analytic) (hA F (le_sup_of_le_left le_sup_left)) hR he d
    (fun j k hk => not_ne_iff.mp (Nat.find_min (hn j) hk)) (fun j => Nat.find_spec (hn j))
    (fun j k hk => ?_) i)⟩
  exact (show C ≤ F from le_sup_right) (hC (j, ⟨k, Nat.lt_succ_iff.mpr hk⟩))

end TruthMines.MahlerPeriods.MahlerSystem
