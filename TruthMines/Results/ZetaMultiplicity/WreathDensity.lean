module

public import TruthMines.Results.ZetaMultiplicity.SignedTuples
import all TruthMines.Results.ZetaMultiplicity.StronglyReal
import Mathlib.FieldTheory.Finite.Basic

/-!
# Large orders for wreath products in characteristic two

Independent inversions and permutations of the factors amplify the
order detected by a tuple of split Borel characters. We only require
that the factor permutations are realized by conjugacies in the
automorphism group of the number field.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence
open Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Wreath

open Heilbronn Split

variable {X F M : Type} [Group X] [Field F] [CharP F 2] [Field M] [NumberField M] {n : ℕ}

def reindex (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool) : Equiv.Perm (Fin n → X) where
  toFun h i := turn (b (σ.symm i)) (h (σ.symm i))
  invFun h i := turn (b i) (h (σ i))
  left_inv h := funext fun i => by simp [turn]; split <;> simp
  right_inv h := funext fun i => by simp [turn]; split <;> simp

omit [CharP F 2] in
theorem tensor_reindex (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool)
    (x : Fin n → Dual Fˣ) (h : Fin n → borel F) :
    tensor F n (fun i => signed x (σ i,b i)) h = tensor F n x (reindex σ b h) := by
  change (∏ i, lift F (turn (b i) (x (σ i))) (h i)) =
    ∏ i, lift F (x i) (reindex σ b h i)
  rw [← Equiv.prod_comp σ (fun i => lift F (x i) (reindex σ b h i))]
  refine prod_congr rfl fun i _ => ?_
  cases hb : b i <;> simp [reindex, hb, turn]

theorem turn_conj (b : Fin n → Bool) (g : Fin n → SL(2,F)) :
    IsConj g (fun i => turn (b i) (g i)) := by
  have hc (i : Fin n) : IsConj (g i) (turn (b i) (g i)) := by
    unfold turn
    split
    · obtain ⟨j,_,hj⟩ := Split.reverse (g i)
      exact isConj_iff.mpr ⟨j, mul_inv_eq_iff_eq_mul.mpr hj⟩
    · exact IsConj.refl _
  choose j hj using fun i => isConj_iff.mp (hc i)
  exact isConj_iff.mpr ⟨j, funext hj⟩

variable (ρ : (Fin n → SL(2,F)) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    (hp : ∀ (σ : Equiv.Perm (Fin n)) g, IsConj (ρ g) (ρ (g ∘ σ)))

include hp in
theorem reindex_conj (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool) (h : Fin n → borel F) :
    IsConj (ρ (incl F n h)) (ρ (incl F n (reindex σ b h))) := by
  apply (ρ.map_isConj (turn_conj b (incl F n h))).trans
  have he : incl F n (reindex σ b h) =
      (fun i => turn (b i) (incl F n h i)) ∘ σ.symm := by
    funext j
    simp [reindex, turn, incl, apply_ite Subtype.val]
  rw [he]
  exact hp _ _

variable [Fintype F]

theorem odd_units (F : Type) [Field F] [Fintype F] [CharP F 2] :
    Odd (Nat.card (Dual Fˣ)) := by
  rw [card_dual, Nat.card_eq_fintype_card, Nat.odd_iff]
  have he := FiniteField.even_card_of_char_two (F := F) (ringChar.eq F 2)
  rw [card_field F] at he
  omega

include hp hρ in
theorem certificate :
    ((Fintype.card F : ℝ)+1)^n *
      ((∏ j ∈ range n, (Fintype.card Fˣ - (2*j+1)) : ℕ) : ℝ) /
      (2^n * ((Fintype.card Fˣ : ℝ) * Fintype.card F)^n) ≤
    certifiedDensity M (n.factorial * (Fintype.card F+1)^n) := by
  let A := Equiv.Perm (Fin n) × (Fin n → Bool)
  have hc : Fintype.card A = n.factorial * 2^n := by
    simp [A, Fintype.card_prod, Fintype.card_perm]
  have hn : 2^n * (n.factorial * (Fintype.card F+1)^n) ≤
      (Fintype.card F+1)^n * Fintype.card A := by rw [hc]; exact le_of_eq (by ring)
  refine le_trans (le_of_eq ?_) (orbit_certificate (A := A) (MonoidHom.id (Gal(M/ℚ)))
    (fun _ _ h => h) (ρ.comp (incl F n)) (hρ.comp incl_injective) (tensor F n)
    tuples_support tuples_stable (by positivity) hn ?_ ?_)
  · rw [tuples_card (odd_units F), card_dual, Nat.card_eq_fintype_card,
      Nat.card_fun, Nat.card_fin, card_borel]
    push_cast
    rfl
  · intro s v hv
    have hu := hv.comp hρ
    push_cast
    exact tensor_bound (v ∘ ρ) (fun _ _ h => hu.invariant h) hu.positive hu.one
  · intro s v hv x hx
    refine ⟨_, signed_injective (mem_tuples.mp hx), ?_⟩
    rintro ⟨σ,b⟩
    refine ⟨mem_filter.mpr ⟨mem_univ _, fun i => signed_ne_one (mem_tuples.mp hx) _⟩, ?_⟩
    exact weight_reindex (reindex σ b) _ _ _ _
      (fun h => hv.invariant (reindex_conj ρ hp σ b h)) (tensor_reindex σ b x)

end TruthMines.ZetaMultiplicity.Wreath
