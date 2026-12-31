module

public import TruthMines.Results.SparseSeries.Table
public import Mathlib.FieldTheory.Normal.Closure

/-!
# Expansions over an arbitrary number field

A change of the field of definition leaves all complex terms and
absolute heights unchanged. Only the coordinates of the proof need
to pass to a Galois closure.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open TruthMines.MahlerPeriods Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)
open scoped Classical Topology

variable {K E I : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Fintype I]
    [Sampling] {α : I → K} {z : ℂ}

theorem Expands.map (τ : K →ₐ[ℚ] E) (σ : E →ₐ[ℚ] ℂ)
    (he : Expands (σ.comp τ) α z) : Expands σ (τ ∘ α) z := by
  intro A hA
  obtain ⟨T,ft,g,v,hg,hv,h⟩ := he A hA
  refine ⟨T,ft,g,v,hg,hv, fun w => ?_⟩
  obtain ⟨J,fj,c,u,f,hc,hu,ha⟩ := h w
  refine ⟨J,fj,fun n j => τ (c n j),u,f,fun j => ?_,hu,?_⟩
  · simp only [height_map]
    exact hc j
  · have ht (j : J) : term σ (τ ∘ α) (fun n k => τ (c n k)) u j =
        term (σ.comp τ) α c u j := by
      funext n
      simp only [term, mon, Function.comp_apply, AlgHom.comp_apply, map_mul, map_prod, map_pow]
    simp only [ht]
    exact ha

/-- A fixed table with moving algebraic monomials at every precision
gives membership in the action algebra. -/
theorem Expands.action {σ : K →ₐ[ℚ] ℂ} (he : Expands σ α z)
    (hα : ∀ i, ‖σ (α i)‖ < 1) : HasAction z := by
  let E := IntermediateField.normalClosure ℚ K ℂ
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : IsNormalClosure ℚ K E := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    (fun x => IsAlgClosed.splits _)
  let : Normal ℚ E := IsNormalClosure.normal (K := K)
  let : IsGalois ℚ E := ⟨⟩
  obtain ⟨τ,hτ⟩ := (normalClosure.algHomEquiv ℚ K ℂ).surjective σ
  change E.val.comp τ = σ at hτ
  subst σ
  exact (he.map τ E.val).galois hα

end TruthMines.SparseSeries
