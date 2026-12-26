module

public import TruthMines.Results.ErasureGap.Statement
import TruthMines.Results.ErasureGap.Budget
import TruthMines.Results.ErasureGap.Weights

/-!
# Proofs for a uniform zero-error gap for the erasure MAC
-/

noncomputable section

namespace TruthMines.Results.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

/-- The two codebooks can be completely arbitrary. The sum-rate gap
holds at every length, even if the alphabet grows with the length. -/
public theorem uniform_erasure_gap : Claim.uniform_erasure_gap := by
  intro A B C I _ _ _ _ _ _ _ X Y hd
  obtain ⟨l,r,h⟩ := budget hd
  have he := penalty_log hd l r
  have hl := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  unfold ceiling at h
  linarith

public theorem sum_rate_bits : Claim.sum_rate_bits := by
  intro A B C I _ _ _ _ _ _ _ X Y _ hd
  have hh := uniform_erasure_gap hd
  rw [Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hh
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)]
  linarith

private theorem split_injective {A C I : Type} {X : A → I → C}
    (h : Separates X) (U V : Finset A) (hn : ∀ a ∈ U, a ∉ V) :
    Injective (output (fun a : U ↦ X a) (fun b : V ↦ X b)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have ne (u : U) (v : V) : (u:A) ≠ v := fun h' ↦ hn _ u.2 (h' ▸ v.2)
  have hh := h a b c d (ne a b) (ne c d) he
  have ha : (a:A) ∈ ({(c:A),(d:A)} : Finset A) := hh ▸ mem_insert_self _ _
  have hb : (b:A) ∈ ({(c:A),(d:A)} : Finset A) := hh ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [mem_insert,mem_singleton] at ha hb
  exact Prod.ext (Subtype.ext (ha.resolve_right (ne a d))) (Subtype.ext (hb.resolve_left (ne c b).symm))

/-- At every block length, twice the log size is below the improved
sum-rate bound up to the single additive constant log 6. -/
public theorem erasure_design_gap : Claim.erasure_design_gap := by
  intro A C I X _ _ _ _ h hm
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

end TruthMines.Results.ErasureGap
