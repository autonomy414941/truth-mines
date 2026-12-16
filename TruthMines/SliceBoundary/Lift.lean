import TruthMines.SliceBoundary.Filtration
import Mathlib.FieldTheory.PrimitiveElement

/-! Lift vectors to low-degree polynomials at a simple generator. -/

open Module Finset TruthMines.InseparableSlice

namespace TruthMines.SliceBoundary

noncomputable section

variable {ι : Type} [Fintype ι] {K E : Type} [Field K] [Field E] [Algebra K E] {m : ℕ}

def embed (E : Type) [Field E] [Algebra K E] (x : ι → K) : ι → E :=
  fun i => algebraMap K E (x i)

def ev (α : E) (m : ℕ) : Blocks ι K m →ₗ[K] (ι → E) where
  toFun p := ∑ i : Fin m, α ^ i.val • embed E (p i)
  map_add' x y := by
    funext a
    simp [Finset.sum_apply, embed, mul_add, sum_add_distrib]
  map_smul' t x := by
    funext a
    simp [Finset.sum_apply, embed, Algebra.smul_def, mul_sum, mul_left_comm]

theorem lift_space [FiniteDimensional K E] (α : E) (hm : 0 < m)
    (hd : finrank K E ≤ 3*m) (U : Submodule E (ι → E)) :
    ∃ (j : Fin m) (V : Submodule K (ι → K)), codim V ≤ 3 * codim U ∧
      ∀ x ∈ V, ∃ p : Blocks ι K m, ev α m p ∈ U ∧ p j = x ∧
        ∀ i : Fin m, j < i → p i = 0 := by
  let L := (U.mkQ.restrictScalars K).comp (ev (ι := ι) α m)
  have he := L.finrank_range_add_finrank_ker
  have hr := L.range.finrank_le
  have hq : finrank E ((ι → E) ⧸ U) = codim U := by
    have := U.finrank_quotient_add_finrank
    rw [finrank_pi] at this
    unfold codim
    omega
  rw [← finrank_mul_finrank K E ((ι → E) ⧸ U), hq] at hr
  have hs : finrank K (Blocks ι K m) = m * Fintype.card ι := by
    rw [finrank_pi_fintype]
    simp
  rw [hs] at he
  obtain ⟨j, V, hv, hl⟩ := leading L.ker hm (finrank K E * codim U) (by omega)
  refine ⟨j, V, ?_, ?_⟩
  · have := hv.trans (Nat.mul_le_mul_right (codim U) hd)
    rw [mul_comm 3 m, mul_assoc] at this
    exact Nat.le_of_mul_le_mul_left this hm
  · intro x hx
    obtain ⟨p,hp,hj,hi⟩ := hl x hx
    exact ⟨p, (Submodule.Quotient.mk_eq_zero U).mp (LinearMap.mem_ker.mp hp), hj, hi⟩

end
end TruthMines.SliceBoundary
