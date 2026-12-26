/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.ProjectiveZeros
public import Mathlib.FieldTheory.ChevalleyWarning

/-!
# C1 fields

A C1 field (quasi-algebraically closed field) is one over which
every homogeneous form of positive degree d in more than d
variables has a nontrivial zero. Algebraically closed and finite
fields are C1, by dimension theory and Chevalley–Warning
respectively.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace TruthMines.Core.FieldTheory.C1

universe u v
variable {K : Type u} [Field K]

/-- The standard C1 property for all positive degrees and all
numbers of variables greater than the degree. -/
def IsC1Field (K : Type u) [Field K] : Prop :=
  ∀ n d : ℕ, 0 < d → d < n → ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d →
    ∃ x : Fin n → K, x ≠ 0 ∧ eval x f = 0

/-- A positive-degree homogeneous form vanishes at the origin. -/
theorem homogeneous_eval_zero {ι : Type v} {d : ℕ} (f : MvPolynomial ι K)
    (hf : f.IsHomogeneous d) (hd : 0 < d) :
    eval (0 : ι → K) f = 0 := by
  rw [MvPolynomial.eval_zero,constantCoeff_eq]
  apply hf.coeff_eq_zero
  simpa using hd.ne

/-- The C1 axiom applies to every finite indexing type, by actual
renaming of the polynomial. -/
theorem IsC1Field.exists_zero (h : IsC1Field K) {ι : Type v} [Fintype ι]
    {d : ℕ} (hd : 0 < d) (hlt : d < Fintype.card ι) (f : MvPolynomial ι K)
    (hf : f.IsHomogeneous d) :
    ∃ x : ι → K, x ≠ 0 ∧ eval x f = 0 := by
  let e := Fintype.equivFin ι
  obtain ⟨x,hx,hf'⟩ := h _ d hd hlt (rename e f) (hf.rename_isHomogeneous)
  refine ⟨x ∘ e,?_ ,?_⟩
  · intro he
    apply hx
    funext j
    have hh := congrFun he (e.symm j)
    simpa [Function.comp_apply] using hh
  · rwa [← eval_rename]

/-- Every algebraically closed field is C1 by the genuine
dimension-theoretic nonzero common zero theorem. -/
theorem isC1Field_of_isAlgClosed [IsAlgClosed K] : IsC1Field K := by
  intro n d hd hlt f hf
  obtain ⟨x,hx,h⟩ := exists_nonzero_common_zero (K:=K) (J:=Unit) (fun _ => f)
    (by simpa using (show 1 < n by omega)) (fun _ => homogeneous_eval_zero f hf hd)
  exact ⟨x,hx,h ()⟩

/-- Every finite field is C1 (Chevalley), using the actual
Chevalley–Warning divisibility for the number of solutions. -/
theorem isC1Field_of_finite [Finite K] : IsC1Field K := by
  classical
  let := Fintype.ofFinite K
  let : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  intro n d hd hlt f hf
  have hdegree : f.totalDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hf.totalDegree_le.trans_lt hlt
  have hdiv := char_dvd_card_solutions (ringChar K) hdegree
  by_contra hnone
  let Z := {x : Fin n → K // eval x f = 0}
  let z : Z := ⟨0,homogeneous_eval_zero f hf hd⟩
  have hs (x : Z) : x = z := by
    apply Subtype.ext
    by_contra hn
    exact hnone ⟨x,hn,x.prop⟩
  have : Unique Z := ⟨⟨z⟩,hs⟩
  have hone : Fintype.card Z = 1 := Fintype.card_unique
  change ringChar K ∣ Fintype.card Z at hdiv
  rw [hone] at hdiv
  exact (CharP.char_is_prime K (ringChar K)).ne_one (Nat.dvd_one.mp hdiv)

end TruthMines.Core.FieldTheory.C1
