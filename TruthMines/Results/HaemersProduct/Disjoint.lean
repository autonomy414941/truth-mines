module

public import TruthMines.Results.HaemersProduct.Compression

/-! At any one vertex the m auxiliary demands can occupy disjoint
coordinates. A simultaneous nonvanishing argument then works for
all vertices. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.HaemersProduct

open MycielskiHaemers Matrix

variable {V A B D N : Type} {K : Type*} [Field K] {G : SimpleGraph V} {m : ℕ}
  [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype N]
  [DecidableEq D] [Fintype D]
  (R : Rep G K A B) (P : Rep (withClique G m) K D N)

theorem disjoint_test (e : Fin m × A ↪ B) (v : V) :
    ∃ z, (rows R P z v * cols R P z v).det ≠ 0 := by
  let f (i : Fin m) (a : A) := e (i,a)
  have hf (i) : Function.Injective (f i) :=
    fun _ _ h => (Prod.mk.inj (e.injective h)).2
  choose M hM hx hy using fun i =>
    align (R.X v) (R.Y v) (R.self v) (pick K (f i))ᵀ (pick K (f i)) (pick_self (hf i))
  let z : Vars m B → K := fun p => M p.1 p.2.1 p.2.2
  have hm (i) : basis z i = M i := rfl
  have eq : rows R P z v * cols R P z v =
      diagonal (fun s : Fin m × A × D => (M s.1).det) := by
    ext ⟨i,a,u⟩ ⟨j,b,t⟩
    rw [entry, hm, hm, hy, hx, Matrix.smul_mul]
    by_cases hij : i = j
    · subst j
      rw [pick_self (hf i), P.self, Matrix.smul_apply, Matrix.one_apply,
        Matrix.one_apply, Matrix.diagonal_apply]
      by_cases ha : a = b <;> by_cases hu : u = t <;> simp [ha, hu]
    · have hne : ∀ a b, f i a ≠ f j b :=
        fun _ _ h => hij (Prod.mk.inj (e.injective h)).1
      rw [pick_disjoint hne, smul_zero, Matrix.zero_apply, zero_mul,
        Matrix.diagonal_apply_ne _ (fun h => hij (congrArg Prod.fst h))]
  refine ⟨z, ?_⟩
  rw [eq, Matrix.det_diagonal]
  exact prod_ne_zero_iff.mpr fun s _ => hM s.1

include R P in
theorem combine [Infinite K] [Fintype V] (h : m * Fintype.card A ≤ Fintype.card B) :
    Nonempty (Rep G K (Fin m × A × D) (B × N)) := by
  obtain ⟨e⟩ : Nonempty (Fin m × A ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_prod, Fintype.card_fin]; exact h)
  obtain ⟨z, hz⟩ := simultaneous _ (test R P) (disjoint_test R P e)
  exact ⟨normalize (cols R P z) (rows R P z) hz (edges R P z)⟩

end TruthMines.Results.HaemersProduct
