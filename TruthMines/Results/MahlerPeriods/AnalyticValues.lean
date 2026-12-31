module

public import TruthMines.Results.MahlerPeriods.Taylor
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.FiniteCoefficients
public import TruthMines.Results.MahlerPeriods.TraceHeight

/-!
# Values from a finite system of analytic germs

The identities need only hold eventually. There is no functional
independence condition on the germs, the weights, or the parameter.
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along_le)

open Core.NumberTheory.Transcendence Filter

variable {I : Type} [Fintype I] {u : I → ℕ → ℂ} {t : ℕ → ℂ} {f : I → ℂ → ℂ} {z : ℂ}

theorem Generated.together (h : ∀ i, Generated (u i)) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → ℚ), (∀ i, LinearHeight (x i)) ∧
      ∀ i, u i ∈ generators qbar x := by
  unfold Generated at h
  choose ι fi x hx hu using h
  let _ : ∀ i, Fintype (ι i) := fi
  refine ⟨Σ i, ι i, inferInstance, fun p => x p.1 p.2, fun p => hx p.1 p.2, fun i => ?_⟩
  apply generators_mono _ (hu i)
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨i, j⟩, rfl⟩

theorem Generated.together_finite (h : ∀ i, Generated (u i)) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℕ → ℚ) (G : IntermediateField ℚ ℂ),
      (∀ i, LinearHeight (x i)) ∧ Module.Finite ℚ G ∧ ∀ i, u i ∈ generators G x := by
  obtain ⟨ι, _, x, hx, hu⟩ := Generated.together h
  choose G hg hm using fun i => finite_generators (hu i)
  exact ⟨ι, inferInstance, x, _, hx, finite_sup hg Finset.univ, fun i =>
    generators_mono_field (Finset.le_sup (Finset.mem_univ _)) (hm i)⟩

variable {F : IntermediateField ℚ ℂ}

private theorem approximate_sum [Sampling] {ι : Type} {x : ι → ℕ → ℚ} {H : ℝ}
    (hx : generators F x ≤ (growth H).restrictScalars F)
    (hu : ∀ i, u i ∈ generators F x) (ht : t ∈ parameters F x)
    (hf : ∀ i, AlgebraicTaylor (f i) F)
    (he : ∀ᶠ n in atTop, z = ∑ i, u i n * f i (t n)) :
    ShiftApprox F ∅ x 1 z := by
  apply ShiftApprox.plain
  intro w
  choose v hv he' using fun i => (hf i).approx ht (H + w)
  refine ⟨∑ i, u i * v i, Submodule.sum_mem _ (fun i _ => ?_), ?_⟩
  · have hm : u i ∈ level F x 1 := pow_le_level (by rw [pow_one]; exact hu i)
    exact level_mul (x := x) (k := 1) (l := 0) (Submodule.mul_mem_mul hm (hv i))
  have hs : ∑ i, u i * ((fun n => f i (t n)) - v i) ∈ growth (-w) := by
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have hm := growth.mul (show u i ∈ growth H from hx (hu i)) (he' i)
    rwa [neg_add, ← add_assoc, add_neg_cancel, zero_add] at hm
  obtain ⟨c, hc, h⟩ := hs
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, he.filter_mono along_le] with n hn hen
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hn
  simpa only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, hen] using hn

/-- A fixed value obtained by evaluating analytic germs at an exponentially
small algebraic parameter, with weights of at most exponential height,
has bounded-degree approximations to every exponential precision. -/
theorem representable_of_expansion_over [Sampling]
    (hu : ∀ i, Generated (u i)) (ht : Generated t) (hs : t ∈ growth (-1))
    (hf : ∀ i, AlgebraicTaylor (f i) F)
    (he : ∀ᶠ n in atTop, z = ∑ i, u i n * f i (t n)) :
    ∃ G : IntermediateField ℚ ℂ, Module.Finite ℚ G ∧ Representable z (F ⊔ G) := by
  let v : Option I → ℕ → ℂ := fun i => i.elim t u
  have hv : ∀ i, Generated (v i) := by
    rintro (_ | i)
    · exact ht
    · exact hu i
  obtain ⟨ι, _, x, G, hx, hg, h⟩ := Generated.together_finite hv
  have hm (i) := generators_mono_field (show G ≤ F ⊔ G from le_sup_right) (h i)
  obtain ⟨H, _, hb⟩ := height_monomials hx
  exact ⟨G, hg, ι, inferInstance, x, hx, ∅, 1, approximate_sum (generators_growth hb)
    (u := u) (fun i => hm (some i)) (t := t) ⟨hm none, hs⟩ (fun i => (hf i).mono le_sup_left) he⟩

theorem representable_of_expansion [Sampling]
    (hu : ∀ i, Generated (u i)) (ht : Generated t) (hs : t ∈ growth (-1))
    (hf : ∀ i, AlgebraicTaylor (f i))
    (he : ∀ᶠ n in atTop, z = ∑ i, u i n * f i (t n)) :
    Representable z := by
  obtain ⟨G, hg, hr⟩ := representable_of_expansion_over (f := f) (u := u) (t := t) (z := z) hu ht hs hf he
  exact hr.mono (sup_le le_rfl (le_algebraicClosure ℚ ℂ G))

end TruthMines.MahlerPeriods
