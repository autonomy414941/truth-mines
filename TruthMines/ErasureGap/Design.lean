module

public import TruthMines.ErasureGap.Capacity

/-!
# A strict rate gap for separable two-item designs
-/

@[expose] public section

noncomputable section

namespace TruthMines.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

variable {A C I : Type}

/-- Outputs distinguish all unordered pairs of distinct messages.
No restriction is imposed on the diagonal. -/
def Separates (X : A → I → C) : Prop :=
  ∀ a b c d, a ≠ b → c ≠ d → output X X (a,b) = output X X (c,d) →
    ({a,b} : Finset A) = {c,d}

variable {X : A → I → C}

theorem split_injective (h : Separates X) (U V : Finset A) (hn : ∀ a ∈ U, a ∉ V) :
    Injective (output (fun a : U ↦ X a) (fun b : V ↦ X b)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have ne (u : U) (v : V) : (u:A) ≠ v := fun h' ↦ hn _ u.2 (h' ▸ v.2)
  have hh := h a b c d (ne a b) (ne c d) he
  have ha : (a:A) ∈ ({(c:A),(d:A)} : Finset A) := hh ▸ mem_insert_self _ _
  have hb : (b:A) ∈ ({(c:A),(d:A)} : Finset A) := hh ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [mem_insert,mem_singleton] at ha hb
  exact Prod.ext (Subtype.ext (ha.resolve_right (ne a d))) (Subtype.ext (hb.resolve_left (ne c b).symm))

variable [Fintype I] [Fintype C] [Nontrivial C] [Fintype A]

/-- At every block length, twice the log size is below the improved
sum-rate bound up to the single additive constant log 6. -/
theorem erasure_design_gap (h : Separates X) (hm : 2 ≤ Fintype.card A) :
    2 * log (Fintype.card A) ≤ log 6 + Fintype.card I * (1.49991 * log 2) := by
  obtain ⟨U,_,hs⟩ := exists_subset_card_eq
    (show Fintype.card A / 2 ≤ (univ : Finset A).card by rw [card_univ]; omega)
  let V := Uᶜ
  have ht : V.card = Fintype.card A - U.card := card_compl U
  have ha : 0 < U.card := by omega
  have hb : 0 < V.card := by omega
  let _ : Nonempty U := (card_pos.mp ha).to_subtype
  let _ : Nonempty V := (card_pos.mp hb).to_subtype
  have hh := uniform_erasure_gap (split_injective h U V (fun _ hu hv ↦ (mem_compl.mp hv) hu))
  have hl : (Fintype.card A : ℝ)^2 ≤ 6 * (Fintype.card (U × V) : ℝ) := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]
    have hn := Nat.mul_le_mul (show Fintype.card A ≤ 3*U.card by omega)
      (show Fintype.card A ≤ 2*V.card by omega)
    have he : (Fintype.card A)^2 ≤ 6 * (U.card * V.card) := by linarith
    exact_mod_cast he
  have hl' := log_le_log (by positivity) hl
  rw [log_pow,log_mul (by norm_num) (by positivity)] at hl'
  push_cast at hl'
  linarith

end TruthMines.ErasureGap
