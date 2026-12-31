module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Nullstellensatz

/-!
# Transferring a rank defect

Suppose multiplication by each of a family of complex scalars carries a finite
dimensional space over the algebraic numbers into another one. A dependence
among the scalars over a larger field forces a large rank defect in the second
space over that field. The key is that a pencil of matrices over an algebraically
closed field with no singular member stays so under extension of scalars.
-/

public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open Module

variable {E F : Type*} [Field E] [Field F] [Algebra E F] [IsAlgClosed E]

open MvPolynomial in
private theorem specialize {σ : Type*} [Finite σ] (x : σ → F)
    (p : MvPolynomial σ E) (hp : aeval x p ≠ 0) :
    ∃ z : σ → E, aeval z p ≠ 0 ∧
      ∀ q : MvPolynomial σ E, aeval x q = 0 → aeval z q = 0 := by
  let P := vanishingIdeal E {x}
  have h : p ∉ P := mt (mem_vanishingIdeal_singleton_iff x p).mp hp
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := E) P, mem_vanishingIdeal_iff] at h
  push Not at h
  obtain ⟨z, hz, hz'⟩ := h
  exact ⟨z, hz', fun q hq => hz q ((mem_vanishingIdeal_singleton_iff x q).mpr hq)⟩

variable {ι J K : Type*} [Fintype ι] [Fintype J]

open MvPolynomial in
/-- Full column rank of every nonzero linear combination survives any
field extension of an algebraically closed field. -/
theorem pencil_independent (a : ι → J → K → E)
    (ha : ∀ x : ι → E, x ≠ 0 →
      LinearIndependent E (fun j k => ∑ i, x i * a i j k))
    {c : ι → F} (hc : c ≠ 0) :
    LinearIndependent F (fun j k => ∑ i, c i * algebraMap E F (a i j k)) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  refine Fintype.linearIndependent_iff.mpr fun b hb j => ?_
  by_contra hj
  let p : MvPolynomial (ι ⊕ J) E := X (.inl i) * X (.inr j)
  obtain ⟨z, hz, hz'⟩ := specialize (Sum.elim c b) p (by
    simp only [p, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero hi hj)
  simp only [p, map_mul, aeval_X, mul_ne_zero_iff] at hz
  have hli := ha (fun i => z (.inl i)) (fun e => hz.1 (congrFun e i))
  refine hz.2 (Fintype.linearIndependent_iff.mp hli (fun j => z (.inr j)) ?_ j)
  ext k
  let q : MvPolynomial (ι ⊕ J) E :=
    ∑ j, X (.inr j) * ∑ i, X (.inl i) * C (a i j k)
  have he : aeval (Sum.elim c b) q = 0 := by
    simpa [q, Finset.sum_apply] using congrFun hb k
  simpa [q, Finset.sum_apply] using hz' q he

variable {L V : Type*} [Field L] [AddCommGroup V] [Algebra E L] [Algebra F L]
  [Module E V] [Module F V] [Module L V] [IsScalarTower E L V] [IsScalarTower F L V]
  [IsScalarTower E F V]

omit [IsAlgClosed E] [Algebra E L] [IsScalarTower E L V] in
theorem synthesize_columns [Fintype K] {y : ι → L} {u : V} {w : K → V} {a : ι → K → E}
    (h : ∀ i, ∑ k, a i k • w k = y i • u) (c : ι → F) :
    Fintype.linearCombination F w (fun k => ∑ i, c i * algebraMap E F (a i k)) =
      (∑ i, c i • y i) • u := by
  rw [Fintype.linearCombination_apply]
  simp_rw [Finset.sum_smul, mul_smul, IsScalarTower.algebraMap_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, h, smul_assoc]

omit [IsAlgClosed E] [Algebra E L] [IsScalarTower E L V] in
/-- Each column of the combined multiplication matrix gives a relation.
Independence of these columns measures the resulting rank loss. -/
theorem rank_increment_of_columns {y : ι → L} {c : ι → F}
    (hcy : ∑ i, c i • y i = 0)
    (U W : Submodule E V) [Module.Finite E U] [Module.Finite E W]
    (h : ∀ i, ∀ u ∈ U, y i • u ∈ W)
    (columns : ∀ {J K : Type} [Fintype J] [Fintype K] (u : J → V) (w : K → V)
      (a : ι → J → K → E), LinearIndependent E u →
      (∀ j i, ∑ k, a i j k • w k = y i • u j) →
      LinearIndependent F (fun j k => ∑ i, c i * algebraMap E F (a i j k))) :
    finrank F (Submodule.span F (W : Set V)) + finrank E U ≤ finrank E W := by
  classical
  let u := finBasis E U
  let w := finBasis E W
  let u' := U.subtype ∘ u
  let w' := W.subtype ∘ w
  have hu : LinearIndependent E u' :=
    u.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  have hw : Submodule.span E (Set.range w') = W := by
    rw [show w' = W.subtype ∘ w from rfl, Set.range_comp, ← Submodule.map_span,
      w.span_eq, Submodule.map_top, W.range_subtype]
  let a := fun i j k => w.repr ⟨y i • u' j, h i _ (u j).property⟩ k
  have ha (j) (i) : ∑ k, a i j k • w' k = y i • u' j := by
    simpa only [map_sum, map_smul] using! congrArg W.subtype
      (w.sum_repr ⟨y i • u' j, h i _ (u j).property⟩)
  let f := Fintype.linearCombination F w'
  let r := fun j k => ∑ i, c i * algebraMap E F (a i j k)
  have hr : Submodule.span F (Set.range r) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr ((synthesize_columns (ha j) c).trans (by rw [hcy, zero_smul]))
  have hdim := Submodule.finrank_mono hr
  rw [finrank_span_eq_card (columns u' w' a hu ha), Fintype.card_fin] at hdim
  have hsum := f.finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, ← Submodule.span_span_of_tower E F, hw,
    Module.finrank_pi, Fintype.card_fin] at hsum
  exact (Nat.add_le_add_left hdim _).trans_eq hsum

/-- A dependence over the extension field forces a rank loss at least as
large as the entire common domain of the multiplication maps. -/
theorem rank_increment {y : ι → L} (hy : LinearIndependent E y)
    {c : ι → F} (hc : c ≠ 0) (hcy : ∑ i, c i • y i = 0)
    (U W : Submodule E V) [Module.Finite E U] [Module.Finite E W]
    (h : ∀ i, ∀ u ∈ U, y i • u ∈ W) :
    finrank F (Submodule.span F (W : Set V)) + finrank E U ≤ finrank E W := by
  apply rank_increment_of_columns hcy U W h
  intro J K _ _ u' w' a hu ha
  have hinj (x : ι → E) (hx : x ≠ 0) :
      LinearIndependent E (fun j k => ∑ i, x i * a i j k) := by
    have hne : ∑ i, x i • y i ≠ 0 := fun he =>
      hx (funext (Fintype.linearIndependent_iff.mp hy x he))
    refine Fintype.linearIndependent_iff.mpr fun b hb => Fintype.linearIndependent_iff.mp hu b ?_
    have he := congrArg (Fintype.linearCombination E w') hb
    rw [map_sum, map_zero] at he
    have he' (j) : Fintype.linearCombination E w' (fun k => ∑ i, x i * a i j k) =
        (∑ i, x i • y i) • u' j := synthesize_columns (ha j) x
    simp_rw [map_smul, he', smul_comm (b _) (∑ i, x i • y i), ← Finset.smul_sum] at he
    exact (smul_eq_zero.mp he).resolve_left hne
  exact pencil_independent a hinj hc

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
