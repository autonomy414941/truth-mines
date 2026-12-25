module

public import TruthMines.Results.ShortLaw.Statement
import TruthMines.Results.ShortLaw.Descent

/-!
# Proofs for Superlinear Length of Laws for Symmetric Groups
-/

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

private def readWord : List Sym → Tape
  | [] => fun _ => (false, true)
  | a :: L => fun i => Nat.casesOn i a (fun j => readWord L j)

private theorem read_reduced (L : List Sym) (h : FreeGroup.IsReduced L) :
    Reduced (readWord L) L.length := by
  induction L with
  | nil => simp [Reduced]
  | cons a L ih =>
    have ht : FreeGroup.IsReduced L := by
      cases L with
      | nil => exact List.IsChain.nil
      | cons b L => exact (List.isChain_cons_cons.mp h).2
    intro i hi
    cases i with
    | succ j =>
      simp only [List.length_cons] at hi
      exact ih ht j (by omega)
    | zero =>
      cases L with
      | nil => simp at hi
      | cons b L =>
        change b ≠ bar a
        intro he
        subst b
        have hg := (List.isChain_cons_cons.mp h).1 rfl
        simp [bar] at hg

private theorem reading {N : ℕ} (σ : Bool → Equiv.Perm (Fin N)) (L : List Sym)
    (x : ℕ → Fin N)
    (h : ∀ i, i < L.length → x (i + 1) =
      if (readWord L i).2 then σ (readWord L i).1 (x i)
      else (σ (readWord L i).1).symm (x i)) :
    x 0 = FreeGroup.lift (fun b => (σ b)⁻¹) (FreeGroup.mk L) (x L.length) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    have ht := ih (fun i => x (i + 1)) (fun i hi => h (i + 1) (by simp [hi]))
    change x 1 = _ at ht
    have hg := h 0 (by simp)
    rw [FreeGroup.lift_mk] at ht
    rw [FreeGroup.lift_mk, List.map_cons, List.prod_cons, List.length_cons, Equiv.Perm.mul_apply,
      ← ht]
    cases a with
    | mk b s =>
      cases s
      · change x 1 = (σ b).symm (x 0) at hg
        simp [hg]
      change x 1 = σ b (x 0) at hg
      simp [hg]

public theorem symmetric_group_laws : Claim.symmetric_group_laws := by
  intro C
  refine ⟨cutoffLaw C, ?_⟩
  intro N hN w hw h
  have hn : w.toWord ≠ [] := fun he => hw (FreeGroup.toWord_eq_nil_iff.mp he)
  apply superlinear (read_reduced _ FreeGroup.isReduced_toWord) (List.length_pos_iff.mpr hn)
    _ hN
  intro σ x hx
  have he := reading σ w.toWord x hx
  rw [FreeGroup.mk_toWord, h] at he
  exact he

end TruthMines.Results.ShortLaw
