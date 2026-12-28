module

public import TruthMines.Results.SymplecticTorus.Rows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.SumZero


def s : P := Equiv.swap 0 1
def t : P := Equiv.swap 1 2

lemma root_rows (x : Q) : (root x).val.ofLp = ![-x,x,0] := by
  change ![-x-0,x,0] = _
  rw [sub_zero]

lemma difference (x : T) : x - perm s x = root (x.val 1 - x.val 0) := by
  apply chart.injective
  rw [map_sub]
  change (x.val 1,x.val 2) - (x.val 0,x.val 2) = chart (chart.symm (x.val 1 - x.val 0,0))
  rw [chart.apply_symm_apply]
  exact Prod.ext rfl (sub_self _)

lemma decompose (x : T) : root (x.val 1) + perm t (root (x.val 2)) = x := by
  apply chart.injective
  rw [map_add]
  change (x.val 1,0) + (0,x.val 2) = (x.val 1,x.val 2)
  simp

lemma root_comm (f : Q →ₗ[ℝ] Q) (x : Q) : columns f (root x) = root (f x) := by
  apply chart.injective
  change (f x,f 0) = (f x,0)
  rw [map_zero]

lemma all_roots (U : Submodule ℝ T)
    (hi : ∀ x ∈ U, columns iMap x ∈ U) (hj : ∀ x ∈ U, columns jMap x ∈ U)
    {a : Q} (ha : root a ∈ U) (hn : a ≠ 0) : ∀ z, root z ∈ U := by
  let q : Fin 4 → Q := ![a,iMap a,jMap a,iMap (jMap a)]
  have hli : LinearIndependent ℝ q := Action.four_independent iMap jMap sqI sqJ
    (fun x => by rw [anti,neg_neg]) hn
  have hspan : Submodule.span ℝ (Set.range q) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_span_eq_card hli,finrank_top,Fintype.card_fin,finrank_euclideanSpace_fin]
  have h : (⊤ : Submodule ℝ Q) ≤ U.comap root := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change root (q i) ∈ U
    have hI := hi _ ha
    have hJ := hj _ ha
    have hK := hi _ hJ
    simp only [root_comm] at hI hJ hK
    fin_cases i <;> first | exact ha | exact hI | exact hJ | exact hK
  exact fun _ => h Submodule.mem_top

lemma irreducible (U : Submodule ℝ T)
    (hi : ∀ x ∈ U, columns iMap x ∈ U) (hj : ∀ x ∈ U, columns jMap x ∈ U)
    (hg : ∀ g, ∀ x ∈ U, perm g x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases he : ∀ x ∈ U, x.val 1 = x.val 0
  · left
    apply eq_bot_iff.mpr
    intro x hx
    have h₁ := he x hx
    have h₂ : x.val 2 = x.val 0 := he _ (hg t x hx)
    have h₃ := row_sum x
    rw [h₁,h₂] at h₃
    have hz : x.val 0 = 0 := by
      have h : (3:ℝ) • x.val 0 = 0 := by
        convert h₃ using 1
        module
      exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    change x = 0
    apply chart.injective
    rw [map_zero]
    change (x.val 1,x.val 2) = (0,0)
    rw [h₁,h₂,hz]
  right
  push Not at he
  obtain ⟨x,hx,hne⟩ := he
  have hr := U.sub_mem hx (hg s x hx)
  rw [difference] at hr
  have hu := all_roots U hi hj hr (sub_ne_zero.mpr hne)
  apply eq_top_iff.mpr
  intro y _
  exact (decompose y) ▸ U.add_mem (hu (y.val 1)) (hg t _ (hu (y.val 2)))

def action : Action P T lattice where
  ρ := perm
  faithful := faithful
  iso := iso
  integral := integral
  b := fun _ => 0
  cocycle := by intros; simp
  I := rotation iMap sqI orthI
  J := rotation jMap sqJ orthJ
  sqI := columns_sq iMap sqI
  sqJ := columns_sq jMap sqJ
  anti := fun x => Subtype.ext (PiLp.ext fun i => anti (x.val i))
  commI := fun _ _ => rfl
  commJ := fun _ _ => rfl
  irreducible := irreducible

end TruthMines.Results.SymplecticTorus.SumZero
