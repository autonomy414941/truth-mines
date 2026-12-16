import TruthMines.ExponentialRank.Forms
import TruthMines.SharpBias.Generic

/-! A generic section of dimension r of a cone of codimension at least r.
The normalization by one extra independent scalar is essential. -/

namespace TruthMines.ExponentialRank
open SharpBias AlgebraicIndependent Set
noncomputable section

variable {F K I S J P L O : Type} [Field F] [Fintype I] [Fintype S] [Fintype J]

def extend (K : Type) [Field K] [Algebra F K] (T : O → J → F) : O → J → K :=
  fun o j => algebraMap F K (T o j)

/-- Coordinate transcendence degree formulation of codimension at least r. -/
def Codim (a : J → S → I) (T : O → J → F) (r : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] (x : I → E),
    (∀ o, value a (extend E T o) x = 0) →
      (matroid F E).eRk (range x) + r ≤ (↑(Fintype.card I) : ℕ∞)

variable {a : J → S → I} {T : O → J → F} {r : ℕ}

theorem Codim.le_card (h : Codim a T r) [Nonempty S] : r ≤ Fintype.card I := by
  have hh := h F 0 (by simp [value])
  exact ENat.natCast_le_natCast.mp (le_trans (le_add_self) hh)

variable [Fintype P] [DecidableEq P] [Fintype L]

theorem generic_section (K : Type) [Field K] [Algebra F K] (h : Codim a T r)
    (e : I ≃ P ⊕ L) (hr : Fintype.card P = r) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : IsAlgClosed E)
      (b : L → P → E), ∀ u : P → E,
        (∀ o, value a (extend E (extend K T) o) (rise e b u) = 0) → u = 0 := by
  classical
  obtain ⟨E, _, _, _, g, hg⟩ := free_points K (Option (L × P))
  let : Algebra F E := Algebra.compHom E (algebraMap F K)
  let : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' rfl
  have hg' := hg.restrictScalars (algebraMap F K).injective
  let b := fun l i => g (some (l,i))
  let c := g none
  refine ⟨E, inferInstance, inferInstance, inferInstance, b, ?_⟩
  intro u hz
  by_contra hne
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hne
  change u p ≠ 0 at hp
  let u' := (c / u p) • u
  have hu' : u' p = c := div_mul_cancel₀ _ hp
  let x := rise e b u'
  let z : L × {i // i ≠ p} → E := fun li => b li.1 li.2.val
  have hxz : ∀ o, value a (extend E T o) x = 0 := by
    intro o
    dsimp only [x,u']
    rw [rise_smul, scale]
    exact mul_eq_zero_of_right _ (hz o)
  let Y := range x ∪ range z
  have hx : range x ⊆ Y := subset_union_left
  have hy : range g ⊆ (matroid F E).closure Y := by
    rw [range_subset_iff]
    rintro (_ | ⟨l,i⟩)
    · apply (matroid F E).subset_closure Y
      exact hx ⟨e.symm (.inl p), by unfold x; rw [rise_left]; exact hu'⟩
    · apply recover_column (show u' p ≠ 0 by rw [hu']; exact hg.ne_zero _) hx _ l i
      exact fun l i hi => Or.inr ⟨(l,⟨i,hi⟩),rfl⟩
  have hc := add_le_add_left (recover_size hg' z hy) (↑r : ℕ∞)
  rw [add_right_comm] at hc
  have hh := hc.trans (add_le_add_left (h E x hxz) _)
  rw [Fintype.card_congr e] at hh
  have hpc : Fintype.card {i // i ≠ p} = Fintype.card P - 1 := by
    rw [Fintype.card_subtype_compl (· = p), Fintype.card_subtype_eq]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, hpc, hr] at hh
  norm_cast at hh
  have hpos : 0 < r := hr ▸ Fintype.card_pos_iff.mpr ⟨p⟩
  have he : Fintype.card L * (r-1) + Fintype.card L = Fintype.card L * r := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
  omega

end
end TruthMines.ExponentialRank
