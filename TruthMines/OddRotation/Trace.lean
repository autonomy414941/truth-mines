module

public import TruthMines.OddRotation.RealForm
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Real.Sqrt

/-!
# The degree-two trace and its two real embeddings
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

variable {E : Type*} [Field E] [CharZero E]

theorem trace_real [FiniteDimensional ℚ E] (hd : finrank ℚ E = 2)
    {σ τ : E →ₐ[ℚ] ℝ} (hne : σ ≠ τ) (z : E) :
    algebraMap ℚ ℝ (Algebra.trace ℚ E z) = σ z + τ z := by
  classical
  let K := AlgebraicClosure ℝ
  let i := IsScalarTower.toAlgHom ℚ ℝ K
  have hh : i.comp σ ≠ i.comp τ := by
    intro h
    apply hne
    ext x
    exact i.injective (DFunLike.congr_fun h x)
  have he : {i.comp σ, i.comp τ} = (Finset.univ : Finset (E →ₐ[ℚ] K)) :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hh, AlgHom.card, hd])
  apply (show Function.Injective i from i.injective)
  rw [i.commutes, trace_eq_sum_embeddings K, ← he, Finset.sum_pair hh, map_add]
  rfl

abbrev Quad (E : Type*) := Fin 4 → E

/-- Realification of the rational points in the trace of a diagonal form. -/
def atPlace (σ : E →ₐ[ℚ] ℝ) (a : Quad E) : Quad E →ₗ[ℚ] V where
  toFun x i := Real.sqrt |σ (a i)| * σ (x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [Algebra.smul_def]; ring

def realPoint (σ τ : E →ₐ[ℚ] ℝ) (a : Quad E) : Quad E →ₗ[ℚ] Slots :=
  (atPlace σ a).prod (atPlace τ a)

theorem place_inj (σ : E →ₐ[ℚ] ℝ) (a : Quad E) (ha : ∀ i, a i ≠ 0) :
    Function.Injective (atPlace σ a) := by
  intro x y h
  ext i
  have h₀ : 0 < Real.sqrt |σ (a i)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr ((map_ne_zero_iff σ σ.injective).mpr (ha i)))
  apply σ.injective
  exact mul_left_cancel₀ h₀.ne' (congrFun h i)

end

end TruthMines.OddRotation
