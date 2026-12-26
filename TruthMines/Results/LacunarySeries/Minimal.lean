module

public import TruthMines.Results.LacunarySeries.Interpolation
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec

/-!
# First-order tests for a relation of least degree

Any linear relation over the ground field between the partial derivatives
at the given tuple must hold identically as a polynomial identity. This
converts tests on the gradient into tests on individual coefficient vectors.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods
open MvPolynomial
open scoped Classical

variable {ι : Type} {y : ι → ℂ} {p : MvPolynomial ι PeriodComplex}

structure LeastRelation (y : ι → ℂ) (p : MvPolynomial ι PeriodComplex) : Prop where
  ne : p ≠ 0
  vanishes : aeval y p = 0
  least : ∀ q : MvPolynomial ι PeriodComplex, aeval y q = 0 →
    q.totalDegree < p.totalDegree → q = 0

theorem LeastRelation.pos (h : LeastRelation y p) : 0 < p.totalDegree := by
  by_contra! hle
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hle)
  have hc := (congrArg (aeval y) he).symm.trans h.vanishes
  rw [aeval_C] at hc
  exact h.ne (he.trans (by rw [(algebraMap PeriodComplex ℂ).injective
    (hc.trans (map_zero _).symm), map_zero]))

theorem exists_least_relation (h : ¬AlgebraicIndependent PeriodComplex y) :
    ∃ p, LeastRelation y p := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  have hs : ∃ n : ℕ, ∃ p : MvPolynomial ι PeriodComplex,
      aeval y p = 0 ∧ p ≠ 0 ∧ p.totalDegree = n := by
    obtain ⟨p,hp,hn⟩ := h
    exact ⟨_,p,hp,hn,rfl⟩
  obtain ⟨p,hp,hn,he⟩ := Nat.find_spec hs
  refine ⟨p,hn,hp,?_⟩
  intro q hq hlt
  by_contra hne
  exact hlt.not_ge (he.trans_le (Nat.find_min' hs ⟨q,hq,hne,rfl⟩))

theorem LeastRelation.restrict (h : LeastRelation y p) :
    p.vars.Nonempty ∧ ∃ q : MvPolynomial p.vars PeriodComplex,
      LeastRelation (fun i : p.vars => y i) q ∧ ∀ i, i ∈ q.vars := by
  have hn : p.vars.Nonempty := by
    by_contra! he
    have := totalDegree_eq_zero_iff_eq_C.mpr (vars_eq_empty_iff_eq_C.mp he)
    exact h.pos.ne' this
  have : Nonempty p.vars := hn.to_subtype
  obtain ⟨q,hq⟩ := exists_rename_coe_vars_eq p
  let f : p.vars → ι := Subtype.val
  obtain ⟨g,hg⟩ := (show Function.Injective f from Subtype.val_injective).hasLeftInverse
  have he : rename g p = q := by
    refine (congrArg (rename g) hq.symm).trans ?_
    rw [rename_rename, show g ∘ Subtype.val = id from hg.comp_eq_id, rename_id_apply]
  have hy := h.vanishes
  rw [← hq, aeval_rename] at hy
  refine ⟨hn,q,⟨?_,hy,?_⟩,?_⟩
  · intro hz
    exact h.ne (by rw [← hq,hz,map_zero])
  · intro t ht hd
    apply rename_injective f Subtype.val_injective
    rw [map_zero]
    refine h.least _ (by rw [aeval_rename]; exact ht) ?_
    exact (totalDegree_rename_le _ _).trans_lt
      (hd.trans_le ((congrArg totalDegree he.symm).le.trans (totalDegree_rename_le _ _)))
  · intro i
    have hi := (congrArg (fun t : MvPolynomial ι PeriodComplex => i.val ∈ t.vars) hq).mpr i.property
    obtain ⟨j,hj,hij⟩ := mem_vars_rename _ _ hi
    exact (Subtype.ext hij : j = i) ▸ hj

theorem LeastRelation.coefficients [Fintype ι] (h : LeastRelation y p)
    (w : ι → PeriodComplex) (hw : ∑ i, (w i : ℂ) * aeval y (pderiv i p) = 0)
    (m : ι →₀ ℕ) :
    ∑ i, (w i : ℂ) * ((pderiv i p).coeff m : ℂ) = 0 := by
  have he : ∑ i, w i • pderiv i p = 0 := by
    apply h.least
    · simp only [map_sum, smul_eq_C_mul, map_mul, aeval_C]
      exact hw
    · have hp := h.pos
      suffices (∑ i, w i • pderiv i p).totalDegree ≤ p.totalDegree - 1 by omega
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
      exact fun i _ => (totalDegree_smul_le _ _).trans (partial_degree_le p i)
  have h' := congrArg (fun q : MvPolynomial ι PeriodComplex => q.coeff m) he
  simpa [coeff_sum, coeff_smul, smul_eq_mul] using
    congrArg (algebraMap PeriodComplex ℂ) h'

end TruthMines.LacunarySeries
