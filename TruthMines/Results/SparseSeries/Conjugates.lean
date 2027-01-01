module

public import TruthMines.Results.SparseSeries.Rows
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ResidueAction

/-!
# Conjugate components of rational rows

After scaling, every conjugate belongs to the span of the rational
rows. Conversely, in a Galois field each rational row is a fixed
linear combination of these conjugates. This lets us analyze the
multiplicative action one conjugate at a time.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.SparseSeries

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Transcendence
open Filter Real Finset Module
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables (Powers)
open TruthMines.Core.Combinatorics.Words (Sampling)
open scoped Classical Topology NumberField

variable {K J : Type} [Field K] [NumberField K] {H : ℝ} {m : ℕ}
    (σ : K →ₐ[ℚ] ℂ) (s : Scaling K H) {F : IntermediateField ℚ ℂ}

abbrev Sym (K : Type) [Field K] [NumberField K] := K ≃ₐ[ℚ] K

def component (τ : Sym K) (v : ℕ → K) : ℕ → ℂ :=
  fun n => σ (τ (v n)) / (s.B : ℂ)^n

def scalar (hF : σ.fieldRange ≤ F) (z : K) : F :=
  ⟨σ z,hF (AlgHom.mem_fieldRange.mpr ⟨z,rfl⟩)⟩

variable [Sampling] {u : (J → ℕ) → ℕ → K} [Fintype J]

theorem component_mem (hF : σ.fieldRange ≤ F) (hH : 0 ≤ H) (hu : Covered (H := H) u)
    (τ : Sym K) (a : Powers J m) :
    component σ s τ (u (counts a)) ∈ (family s hH hu).span F m := by
  let b := NumberField.integralBasis K
  have he : component σ s τ (u (counts a)) = ∑ i, scalar σ hF (τ (b i)) •
      complexify (row s u m (some (i,a))) := by
    funext n
    rw [component]
    conv_lhs => rw [← b.sum_repr (u (counts a) n)]
    rw [map_sum, map_sum, sum_div, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [Pi.smul_apply, complexify_apply]
    change σ (τ (b.repr _ i • b i)) / _ =
      σ (τ (b i)) * ((b.repr (u (counts a) n) i / (s.B : ℚ)^n : ℚ) : ℂ)
    rw [Rat.smul_def, map_mul, map_ratCast, map_mul, map_ratCast,
      Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, mul_comm, mul_div_assoc]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    ((family s hH hu).mem F m (some (i,a))))

variable [IsGalois ℚ K]

omit [Sampling] [Fintype J] in
theorem row_components (hF : σ.fieldRange ≤ F) (i : Free.ChooseBasisIndex ℤ (𝓞 K)) (a : Powers J m) :
    complexify (row s u m (some (i,a))) =
      ∑ τ : Sym K, scalar σ hF (τ ((NumberField.integralBasis K).traceDual i)) •
        component σ s τ (u (counts a)) := by
  funext n
  have hc : (NumberField.integralBasis K).repr (u (counts a) n) i =
      Algebra.trace ℚ K (u (counts a) n * (NumberField.integralBasis K).traceDual i) := by
    simpa only [Basis.traceDual_traceDual, Algebra.traceForm_apply] using
      (NumberField.integralBasis K).traceDual.traceDual_repr_apply (u (counts a) n) i
  rw [complexify_apply, row, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, hc]
  rw [show ∀ x : ℚ, (x : ℂ) = σ (algebraMap ℚ K x) from fun x => (σ.commutes x).symm,
    trace_eq_sum_automorphisms, map_sum, sum_div, Finset.sum_apply]
  apply sum_congr rfl
  intro τ _
  rw [Pi.smul_apply, map_mul, map_mul, mul_comm, mul_div_assoc]
  rfl

theorem acts_of_components {ι : Type} {x : ι → ℕ → ℚ} {w : ℝ} {z : ℕ → ℂ}
    (hF : σ.fieldRange ≤ F) (hH : 0 ≤ H) (hu : Covered (H := H) u)
    (hone : ∀ m : ℕ, z ∈ level F x 0 * (family s hH hu).span F (m+1) ⊔
      (growth (-w)).restrictScalars F)
    (he : ∀ m (a : Powers J m) (τ : Sym K), component σ s τ (u (counts a)) * z ∈
      level F x 0 * (family s hH hu).span F (m+1) ⊔ (growth (-w)).restrictScalars F) :
    Acts F x (family s hH hu) w 0 1 z := by
  apply Acts.of_basis
  intro m r
  change index K J m at r
  change complexify (row s u m r) * z ∈ _
  rcases r with (_|⟨i,a⟩)
  · rw [row, map_one, one_mul]
    exact hone m
  rw [row_components σ s hF, sum_mul]
  exact Submodule.sum_mem _ fun τ _ => by
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (he m a τ)

end TruthMines.SparseSeries
