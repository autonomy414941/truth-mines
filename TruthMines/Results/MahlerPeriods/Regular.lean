module

public import TruthMines.Results.MahlerPeriods.OrbitSystems
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Relations

/-!
# Regular Mahler systems

This formulation allows a different rational function in each entry.
There is no nonsingularity requirement on the transition matrix. The
identity and absence of poles need only hold at the orbit points.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence Polynomial

/-- Rationality over the algebraic numbers with a denominator that
does not vanish on the indicated set. -/
def RationalOn (U : Set ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ P Q : Polynomial qbar, ∀ z ∈ U, aeval z Q ≠ (0 : ℂ) ∧ g z = aeval z P / aeval z Q

variable {I : Type} [Fintype I] {U : Set ℂ} {f : I → ℂ → ℂ}
  {A : I → I → ℂ → ℂ} {q : ℕ} {a : qbar}

theorem RationalOn.orbit {g : ℂ → ℂ} (hg : RationalOn U g) (hq : 1 < q)
    (hu : ∀ k : ℕ, (a : ℂ) ^ (q ^ k) ∈ U) :
    ∃ v : ℕ → qbar, OrbitBound q v ∧ ∀ k, (v k : ℂ) = g ((a : ℂ) ^ (q ^ k)) := by
  obtain ⟨P, Q, h⟩ := hg
  have hb := OrbitBound.orbit q a
  refine ⟨_, (hb.eval hq P).div (hb.eval hq Q), fun k => ?_⟩
  rw [(h _ (hu k)).2, IntermediateField.coe_div]
  have he (R : Polynomial qbar) : ((R.eval (a ^ (q ^ k)) : qbar) : ℂ) =
      aeval ((a : ℂ) ^ (q ^ k)) R := by
    rw [aeval_def, ← IntermediateField.coe_pow]
    exact (eval₂_at_apply (algebraMap qbar ℂ) (a ^ (q ^ k))).symm
  rw [he, he]

/-- Every component evaluated on a regular orbit belongs to the
approximation algebra. -/
theorem representable_of_system_over [Sampling] {F : IntermediateField ℚ ℂ}
    (hq : 1 < q) (ha : ‖(a : ℂ)‖ < 1)
    (hf : ∀ i, AlgebraicTaylor (f i) F) (hA : ∀ i j, RationalOn U (A i j))
    (hu : ∀ k : ℕ, (a : ℂ) ^ (q ^ k) ∈ U)
    (he : ∀ z ∈ U, ∀ i, f i z = ∑ j, A i j z * f j (z ^ q)) (i : I) :
    ∃ G : IntermediateField ℚ ℂ, Module.Finite ℚ G ∧ Representable (f i a) (F ⊔ G) := by
  choose v hv ev using fun i j => (hA i j).orbit hq hu
  refine representable_of_orbit_over (A := fun k i j => v i j k) hq ha hf hv (fun k l => ?_) i
  simp only [ev, pow_succ q k, pow_mul]
  exact he _ (hu k) l

theorem representable_of_system [Sampling] (hq : 1 < q) (ha : ‖(a : ℂ)‖ < 1)
    (hf : ∀ i, AlgebraicTaylor (f i)) (hA : ∀ i j, RationalOn U (A i j))
    (hu : ∀ k : ℕ, (a : ℂ) ^ (q ^ k) ∈ U)
    (he : ∀ z ∈ U, ∀ i, f i z = ∑ j, A i j z * f j (z ^ q)) (i : I) :
    Representable (f i a) := by
  obtain ⟨G, hg, hr⟩ := representable_of_system_over (A := A) hq ha hf hA hu he i
  exact hr.mono (sup_le le_rfl (le_algebraicClosure ℚ ℂ G))

end TruthMines.MahlerPeriods
