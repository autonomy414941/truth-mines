import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Slice rank for a single trilinear form, in the product-of-subspaces
definition of Adiprasito, Kazhdan and Ziegler. -/

open Module Matrix

namespace TruthMines.InseparableSlice

noncomputable section

variable {ι : Type} [Fintype ι] {K : Type} [Field K]

abbrev Table (ι K : Type) := ι → ι → ι → K

def contraction (T : Table ι K) (x : ι → K) : Matrix ι ι K :=
  ∑ a, x a • Matrix.of (T a)

def form (T : Table ι K) (x y z : ι → K) : K :=
  (contraction T x *ᵥ z) ⬝ᵥ y

def Vanishes (T : Table ι K) (U V W : Submodule K (ι → K)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W, form T x y z = 0

def codim (U : Submodule K (ι → K)) : ℕ := Fintype.card ι - finrank K U

def HasCover (T : Table ι K) (r : ℕ) : Prop :=
  ∃ U V W : Submodule K (ι → K), Vanishes T U V W ∧ codim U + codim V + codim W ≤ r

theorem cover_exists (T : Table ι K) : ∃ r, HasCover T r := by
  refine ⟨Fintype.card ι, ⊥, ⊤, ⊤, ?_, ?_⟩
  · intro x hx y _ z _
    rw [Submodule.mem_bot] at hx
    simp [form, contraction, hx]
  · simp [codim]

/-- Equivalently, the slice rank of the span of the given array. -/
def sliceRank (T : Table ι K) : ℕ := by
  classical
  exact Nat.find (cover_exists T)

theorem sliceRank_le {T : Table ι K} {r : ℕ} (h : HasCover T r) :
    sliceRank T ≤ r := by
  classical
  exact Nat.find_min' (cover_exists T) h

/-- If every nonzero first contraction is nonsingular, the form has full slice rank. -/
theorem full_rank [DecidableEq ι] (T : Table ι K)
    (h : ∀ x, x ≠ 0 → Function.Injective (contraction T x).mulVecLin) :
    Fintype.card ι ≤ sliceRank T := by
  classical
  have hc : HasCover T (sliceRank T) := Nat.find_spec (cover_exists T)
  obtain ⟨U, V, W, hv, hr⟩ := hc
  by_cases hu : U = ⊥
  · rw [hu] at hr
    simp [codim] at hr
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  let L := ((dotProductEquiv K ι).toLinearMap.comp (contraction T x).mulVecLin).comp W.subtype
  have hinj : Function.Injective L :=
    (dotProductEquiv K ι).injective.comp ((h x hx0).comp Subtype.val_injective)
  have he : LinearMap.range L ≤ V.dualAnnihilator := by
    rintro _ ⟨w, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun y hy => hv x hx y hy w w.property
  have hrw := Submodule.finrank_mono he
  rw [LinearMap.finrank_range_of_inj hinj] at hrw
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [finrank_pi] at hdim
  unfold codim at hr
  omega

end

end TruthMines.InseparableSlice
