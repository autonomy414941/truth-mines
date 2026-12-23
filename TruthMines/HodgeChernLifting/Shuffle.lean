module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.WedgeAlgebra
import TruthMines.Core.Geometry.Hodge.CovectorShuffle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The six terms in the exterior product of two two-forms

Use the same continuous covectors and the same shuffle quotient as the
geometric Chern character. We index its six elements by explicit
representatives so that no normalization convention enters the minor
calculation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open Equiv

private def perm : Fin 6 → Perm (Fin 4) :=
  ![1, swap 1 2, swap 2 3 * swap 1 2, swap 0 1 * swap 1 2,
    swap 0 1 * swap 2 3 * swap 1 2, swap 0 2 * swap 1 3]

private def sh (i : Fin 6) : Perm (Fin 2 ⊕ Fin 2) :=
  finSumFinEquiv.symm.permCongr (perm i)

private theorem sh_left (i : Fin 6) (j : Fin 2) :
    finSumFinEquiv (sh i (Sum.inl j)) = perm i (j.castAdd 2) := by
  simp [sh, Equiv.permCongr_apply]
  rfl

private theorem sh_right (i : Fin 6) (j : Fin 2) :
    finSumFinEquiv (sh i (Sum.inr j)) = perm i (Fin.natAdd 2 j) := by
  simp [sh, Equiv.permCongr_apply]
  fin_cases j <;> rfl

private theorem distinguish :
    ∀ i j : Fin 6, (∀ x : Fin 4, (∃ k : Fin 2, perm i (k.castAdd 2) = x) ↔
      ∃ k : Fin 2, perm j (k.castAdd 2) = x) → i = j := by decide

private def six : Fin 6 ≃ Perm.ModSumCongr (Fin 2) (Fin 2) :=
  Equiv.ofBijective (fun i => Quotient.mk'' (sh i)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro i j h
      apply distinguish i j
      intro x
      have e : shuffleEquiv (Quotient.mk'' (sh i)) = shuffleEquiv (Quotient.mk'' (sh j)) :=
        congrArg shuffleEquiv h
      have hmem := (mem_shuffleEquiv_mk (sh i) x).symm.trans
        ((show x ∈ (shuffleEquiv (Quotient.mk'' (sh i))).val ↔
          x ∈ (shuffleEquiv (Quotient.mk'' (sh j))).val by rw [e]).trans
            (mem_shuffleEquiv_mk (sh j) x))
      simpa only [sh_left] using hmem
    · rw [Fintype.card_congr (shuffleEquiv (k := 2) (l := 2)), Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
      rfl)

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

private def term (a b : E [⋀^Fin 2]→L[ℝ] ℂ) (v : Fin 4 → E) (i : Fin 6) : ℂ :=
  (perm i).sign •
    (a ![v (perm i 0), v (perm i 1)] * b ![v (perm i 2), v (perm i 3)])

private theorem two_shuffle (a b : E [⋀^Fin 2]→L[ℝ] ℂ) (v : Fin 4 → E) :
    wedgeCovector a b v = ∑ i : Fin 6, term a b v i := by
  classical
  change wedgeAlt a b v = _
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, sum_apply, map_sum]
  refine (Equiv.sum_comp six _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have hi : six i = Quotient.mk'' (sh i) := rfl
  have hs : (sh i).sign = (perm i).sign := Perm.sign_permCongr _ _
  have hl : (fun j : Fin 2 => v (perm i (j.castAdd 2))) = ![v (perm i 0), v (perm i 1)] := by
    funext j
    fin_cases j <;> rfl
  have hr : (fun j : Fin 2 => v (perm i (Fin.natAdd 2 j))) = ![v (perm i 2), v (perm i 3)] := by
    funext j
    fin_cases j <;> rfl
  rw [hi, AlternatingMap.domCoprod.summand_mk'']
  simp only [smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, map_zsmul_unit, LinearMap.mul'_apply, Function.comp_apply,
    sh_left, sh_right, hl, hr, hs]
  rfl

theorem wedge_two_two (a b : E [⋀^Fin 2]→L[ℝ] ℂ) (x y z w : E) :
    wedgeCovector a b ![x,y,z,w] =
      a ![x,y]*b ![z,w] - a ![x,z]*b ![y,w] + a ![x,w]*b ![y,z] +
      a ![y,z]*b ![x,w] - a ![y,w]*b ![x,z] + a ![z,w]*b ![x,y] := by
  rw [two_shuffle]
  simp [Fin.sum_univ_succ, term, perm, swap_apply_def, Units.smul_def]
  ring

theorem wedge_one_one (a b : E [⋀^Fin 1]→L[ℝ] ℂ) (x y : E) :
    wedgeCovector a b ![x,y] = a ![x]*b ![y] - a ![y]*b ![x] := by
  have h := wedgeCovector_one_eval a b ![x,y]
  rw [Fin.sum_univ_two] at h
  have hv : ![x,y] ∘ finCongr (Nat.add_comm 1 1) = ![x,y] := rfl
  have h0 : ![x,y] ∘ (0 : Fin 2).succAbove = ![y] := by funext i; fin_cases i; rfl
  have h1 : ![x,y] ∘ (1 : Fin 2).succAbove = ![x] := by funext i; fin_cases i; rfl
  have ha (x : E) : (fun _ : Fin 1 => x) = ![x] := by funext i; fin_cases i; rfl
  rw [hv, h0, h1, ha, ha] at h
  simpa [sub_eq_add_neg] using h

end TruthMines.HodgeChernLifting.Torus
