module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.SetTheory.Cardinal.ToNat

/-!
# Transcendence degree on an affine hypersurface

In a quotient by a nonzero nonconstant polynomial involving a coordinate
`i`, the remaining coordinates are algebraically independent. On the other
hand a nonzero relation among all the coordinates rules out full
transcendence degree. This gives the dimension drop needed for the field
dimension function without assuming catenarity.
-/

@[expose] public noncomputable section

open Function Set MvPolynomial Cardinal Algebra

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable (K : Type u) [Field K]

/-- Evaluation at the images of the coordinate variables is the quotient map. -/
private theorem quotient_aeval_variables {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk I (X i)) = Ideal.Quotient.mkₐ K I := by
  ext i
  simp

/-- A nontrivial prime quotient of affine `n`-space has transcendence
degree strictly smaller than `n`. -/
theorem polynomial_prime_quotient_trdeg_lt {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    [I.IsPrime] (hI : I ≠ ⊥) : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ I) < n := by
  let x : Fin n → (MvPolynomial (Fin n) K ⧸ I) := fun i => Ideal.Quotient.mk I (X i)
  have hgen : Algebra.adjoin K (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    change (MvPolynomial.aeval (fun i => Ideal.Quotient.mk I (X i))).range = ⊤
    rw [quotient_aeval_variables]
    exact (AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective K I)
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) (MvPolynomial (Fin n) K ⧸ I) := by
    rw [hgen]
    let : Algebra.IsIntegral (⊤ : Subalgebra K (MvPolynomial (Fin n) K ⧸ I)) (MvPolynomial (Fin n) K ⧸ I) :=
      Algebra.isIntegral_of_surjective fun a => ⟨⟨a,by trivial⟩,rfl⟩
    infer_instance
  by_contra! hn
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K x
    (by simpa using hn)
  have hinj := hb.1
  change Function.Injective (MvPolynomial.aeval (fun i => Ideal.Quotient.mk I (X i))) at hinj
  rw [quotient_aeval_variables] at hinj
  apply hI
  exact le_bot_iff.mp fun a ha => hinj
    (by simpa only [Ideal.Quotient.mkₐ_eq_mk, map_zero] using Ideal.Quotient.eq_zero_iff_mem.2 ha)

/-- Eliminating one variable of an equation leaves all the other coordinate
classes algebraically independent in the quotient. -/
theorem hypersurface_other_coordinates_independent {n : ℕ} (f : MvPolynomial (Fin (n+1)) K)
    {i : Fin (n+1)} (hi : i ∈ f.vars) :
    AlgebraicIndependent K (fun l : Fin n =>
      Ideal.Quotient.mk (Ideal.span {f}) (X (i.succAbove l))) := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  let I : Ideal (MvPolynomial (Fin (n+1)) K) := Ideal.span {f}
  have hmap : MvPolynomial.aeval (fun l : Fin n => Ideal.Quotient.mk I (X (i.succAbove l))) =
      (Ideal.Quotient.mkₐ K I).comp (rename i.succAbove) := by
    ext l
    simp
  rw [hmap] at hp
  have hmem : rename i.succAbove p ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hp
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hmem
  by_contra hn
  have hp' : rename i.succAbove p ≠ 0 := fun hz => hn
    (rename_injective _ Fin.succAbove_right_injective (hz.trans (map_zero _).symm))
  have hf : f ≠ 0 := by rintro rfl; simp at hi
  have hq' : q ≠ 0 := fun hz => hp' (by simpa [hz] using hq)
  have hzero : (rename i.succAbove p).degreeOf i = 0 := by
    by_contra h
    obtain ⟨l, _, hl⟩ := mem_vars_rename i.succAbove p (mem_vars_iff_degreeOf_ne_zero.2 h)
    exact i.succAbove_ne l hl
  rw [hq, degreeOf_mul_eq hf hq'] at hzero
  exact (mem_vars_iff_degreeOf_ne_zero.1 hi) (by omega)

/-- The prime hypersurface of a nonconstant equation in affine `(n+1)`-space
has transcendence degree exactly `n`, over any base field. -/
theorem hypersurface_trdeg {n : ℕ} (f : MvPolynomial (Fin (n+1)) K)
    [(Ideal.span {f}).IsPrime] (hf : f.vars.Nonempty) :
    Algebra.trdeg K (MvPolynomial (Fin (n+1)) K ⧸ Ideal.span {f}) = n := by
  obtain ⟨i, hi⟩ := hf
  have hn : (Ideal.span {f} : Ideal (MvPolynomial (Fin (n+1)) K)) ≠ ⊥ := by
    intro hz
    have hm : f ∈ (⊥ : Ideal (MvPolynomial (Fin (n+1)) K)) := hz ▸ Ideal.mem_span_singleton_self f
    have h0 : f = 0 := hm
    simp [h0] at hi
  have hu := polynomial_prime_quotient_trdeg_lt K _ hn
  have hl : (n : Cardinal.{u}) ≤ Algebra.trdeg K (MvPolynomial (Fin (n+1)) K ⧸ Ideal.span {f}) := by
    simpa using (hypersurface_other_coordinates_independent K f hi).lift_cardinalMk_le_trdeg
  exact le_antisymm (by simpa using Cardinal.lt_natCast_add_one_iff.mp (by simpa using hu)) hl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
