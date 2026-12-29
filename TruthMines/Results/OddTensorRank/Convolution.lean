module

public import TruthMines.Results.OddTensorRank.Concavity
public import TruthMines.Results.OddTensorRank.Tripling
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomial multiplication with arbitrarily many inputs

The input at `i` consists of monomials of degree at most `D i`. The output
reads their sum of degrees. Singling out an input gives the shift tensors
of the block inequalities. Interpolation gives the matching upper growth
bound, with the full set of sites allowed to share labels.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel TensorPrice TensorRate Tensor

namespace TruthMines.OddTensorRank.Convolution

variable {K S I : Type} [Field K] [Fintype I]

abbrev Inputs (D : I → ℕ) := ∀ i, Fin (D i + 1)

abbrev space (x : I → S) (D : I → ℕ) : Layout S (Inputs D) :=
  Layout.pi fun i => Layout.atom (x i) (Fin (D i + 1))

def inputs (x : I → S) (D : I → ℕ) : Window S (Inputs D) where
  lay := space x D
  degree y := ∑ i, (y i).val
  span := ∑ i, D i
  bound y := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (y i).isLt

abbrev layout (x : Option I → S) (D : I → ℕ) :=
  (space (x ∘ some) D).prod (Layout.atom (x none) (Fin ((∑ i, D i) + 1)))

variable (K) in
/-- Multiplication of univariate polynomials in the monomial bases. -/
abbrev tensor (x : Option I → S) (D : I → ℕ) : Raw K S :=
  .of (layout x D) fun y => if ∑ i, (y.1 i).val = y.2.val then 1 else 0

section Split

variable [DecidableEq I]

abbrev rest (i : I) (D : I → ℕ) : {j // j ≠ i} → ℕ := fun j => D j
abbrev sites (i : I) (x : Option I → S) : {j // j ≠ i} → S := fun j => x (some j)

theorem split (p : Price K S) (x : Option I → S) (D : I → ℕ) (i : I) :
    p (tensor K x D).obj =
      p ((inputs (sites i x) (rest i D)).shift K (x (some i)) (x none) (D i + 1)).obj := by
  let q := inputs (sites i x) (rest i D)
  have he : (∑ j, D j) + 1 = D i + 1 + q.span := by
    rw [Fintype.sum_eq_add_sum_subtype_ne D i, add_right_comm]
    rfl
  let e : (tensor K x D).X ≃ (q.shift K (x (some i)) (x none) (D i + 1)).X :=
    (Equiv.prodCongr ((Equiv.piSplitAt i (fun j => Fin (D j+1))).trans
      (Equiv.prodComm _ _)) (finCongr he)).trans (Equiv.prodAssoc _ _ _)
  apply congrArg p
  refine Raw.obj_eq.mpr (.inl ⟨e, ?_, ?_⟩)
  · intro s a b h
    exact ⟨fun j => h.1 j.val, h.1 i, fun l => congrArg (finCongr he) (h.2 l)⟩
  · intro y
    change (if ∑ j, (y.1 j).val = y.2.val then (1:K) else 0) =
      if (y.1 i).val + ∑ j : {j // j ≠ i}, (y.1 j.val).val = y.2.val then 1 else 0
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]

omit [Fintype I] in
theorem sites_flip (i : I) (x : Option I → S) :
    sites i (x ∘ Equiv.swap (some i) none) = sites i x := by
  funext j
  dsimp only [sites, Function.comp_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [j.property]) (by simp)]

omit [Fintype I] in
theorem rest_update (i : I) (D : I → ℕ) (r : ℕ) :
    rest i (Function.update D i r) = rest i D :=
  funext fun j => Function.update_of_ne j.property _ _

end Split

theorem supp (x : Option I → S) (D : I → ℕ) :
    (layout x D).supp ⊆ Set.range x := by
  intro a ha
  rcases Layout.supp_prod _ _ ha with h|h
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ h)
    exact ⟨some i, (Layout.supp_atom _ _ hi).symm⟩
  · exact ⟨none, (Layout.supp_atom _ _ h).symm⟩

open Polynomial in
private theorem interpolate {d : ℕ} (u : Fin (d+1) ↪ K) {n : ℕ} (hn : n ≤ d) (k : ℕ) :
    (if n = k then (1:K) else 0) =
      ∑ i, u i ^ n * (Lagrange.basis Finset.univ u i).coeff k := by
  have h : (X ^ n : Polynomial K).degree < (Finset.univ : Finset (Fin (d+1))).card := by
    rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hn
  have e := congrArg (fun f : Polynomial K => f.coeff k)
    (Lagrange.eq_interpolate u.injective.injOn h)
  simpa only [coeff_X_pow, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    eval_pow, eval_X, eq_comm] using e

theorem upper [Infinite K] (p : Price K S) (x : Option I → S) (D : I → ℕ)
    (hw : p.width x ≤ 1) :
    p (tensor K x D).obj ≤ Real.logb 2 ((∑ i, D i : ℕ) + (1:ℝ)) := by
  let d := ∑ i, D i
  let u : Fin (d+1) ↪ K := (Fin.valEmbedding).trans (Infinite.natEmbedding K)
  let t (j : Fin (d+1)) (y : Inputs D × Fin (d+1)) : K :=
    (∏ i, u j ^ (y.1 i).val) * (Lagrange.basis Finset.univ u j).coeff y.2.val
  have h (j : Fin (d+1)) : (layout x D).Pure (t j) := by
    have hu (i : I) : (layout x D).At (x (some i)) (fun y => u j ^ (y.1 i).val) :=
      fun _ _ l => congrArg (fun k : Fin (D i + 1) => u j ^ k.val) (l.1 i rfl)
    have hv : (layout x D).At (x none)
        (fun y => (Lagrange.basis Finset.univ u j).coeff y.2.val) :=
      fun _ _ l => congrArg (fun k : Fin (d+1) =>
        (Lagrange.basis Finset.univ u j).coeff k.val) (l.2 rfl)
    exact (Layout.pure_prod (T := fun i y => u j ^ (y.1 i).val)
      (fun i _ => (hu i).pure)).mul hv.pure
  have hv : (tensor K x D).val = ∑ j, t j := by
    funext y
    rw [Finset.sum_apply]
    simp only [t, Finset.prod_pow_eq_pow_sum]
    exact interpolate u ((inputs (x ∘ some) D).bound y.1) y.2.val
  obtain ⟨j,hj⟩ := p.summation _ t x (supp x D)
  rw [p.pure_cost (Raw.of (layout x D) (t j)) (h j), zero_add, ← hv] at hj
  refine hj.trans ((mul_le_mul_of_nonneg_right hw (bits_nonneg _)).trans ?_)
  simp [bits, d]

end TruthMines.OddTensorRank.Convolution
