module

public import TruthMines.Core.FieldTheory.InseparableGeneration
public import TruthMines.Results.InseparableSlice.Nonsingular

/-! A field with no finite generators over the squares has arbitrarily
long lists of independent squarefree monomials. -/

open TruthMines.Results.InseparableSlice TruthMines.Core.FieldTheory.InseparableGeneration

@[expose] public section

namespace TruthMines.Results.SliceBoundary

noncomputable section

variable {K : Type} [Field K] {n : ℕ}

def quad (t : Fin n → K) (x : Word n → K) : K :=
  ∑ a, x a ^ 2 * weight t a

theorem quad_mem (F : Subfield K) (hs : ∀ a : K, a ^ 2 ∈ F)
    (t : Fin n → K) (ht : ∀ i, t i ∈ F) (x : Word n → K) : quad t x ∈ F := by
  apply F.sum_mem
  intro a _
  refine F.mul_mem (hs _) (F.prod_mem ?_)
  intro i _
  unfold factor
  split
  · exact ht i
  · exact F.one_mem

def addBit (b : Bool) (a : Word n) : Word (n+1) :=
  Fin.consEquiv (fun _ : Fin (n+1) => Bool) (b,a)

theorem quad_cons (u : K) (t : Fin n → K) (x : Word (n+1) → K) :
    quad (Fin.cons u t : Fin (n+1) → K) x =
      u * quad t (x ∘ addBit true) + quad t (x ∘ addBit false) := by
  unfold quad
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.mul_sum]
  have hw (b : Bool) (a : Word n) :
      weight (Fin.cons u t : Fin (n+1) → K) (addBit b a) = factor u b * weight t a := by
    unfold weight
    rw [Fin.prod_univ_succ]
    simp [addBit, Fin.consEquiv]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    change x (addBit true a) ^ 2 * weight _ (addBit true a) = _
    rw [hw]
    simp [factor, mul_left_comm]
  · refine Finset.sum_congr rfl fun a _ => ?_
    change x (addBit false a) ^ 2 * weight _ (addBit false a) = _
    rw [hw]
    simp [factor]

theorem independent (h : ¬ ∃ b : List K, Generates 2 b) (n : ℕ) :
    ∃ t : Fin n → K, ∀ x : Word n → K, quad t x = 0 → x = 0 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun x hx => ?_⟩
    funext a
    have hz : quad (n := 0) Fin.elim0 x = (x a) ^ 2 := by
      unfold quad
      rw [Fintype.sum_eq_single a]
      · simp [weight]
      · intro b hb
        exact (hb (Subsingleton.elim _ _)).elim
    exact eq_zero_of_pow_eq_zero (hz.symm.trans hx)
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    have hn : ¬ Generates 2 (List.ofFn t) := fun hg => h ⟨_,hg⟩
    unfold Generates at hn
    push Not at hn
    obtain ⟨F,hs,hb,u,hu⟩ := hn
    have hm := quad_mem F hs t (fun i => hb _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    refine ⟨Fin.cons u t, fun x hx => ?_⟩
    rw [quad_cons] at hx
    have h1 : quad t (x ∘ addBit true) = 0 := by
      by_contra he
      have hh := (eq_div_iff he).mpr (eq_neg_of_add_eq_zero_left hx)
      apply hu
      rw [hh]
      exact F.div_mem (F.neg_mem (hm _)) (hm _)
    rw [h1, mul_zero, zero_add] at hx
    have hz (b : Bool) : x ∘ addBit b = 0 := by
      cases b
      · exact ht _ hx
      · exact ht _ h1
    funext a
    obtain ⟨⟨b,w⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective a
    exact congrFun (hz b) w

end
end TruthMines.Results.SliceBoundary
