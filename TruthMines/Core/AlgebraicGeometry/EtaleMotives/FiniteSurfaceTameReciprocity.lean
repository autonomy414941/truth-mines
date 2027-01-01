/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteSurfaceRowSupport

/-! # Two-dimensional tame reciprocity pushed down from a finite normal cover

There is no regularity, unibranch, separability or perfectness condition on
the local surface. The signed first boundary takes genuine residue-field norms
at all the codimension-one branches, and the second boundary on each singular
curve is the length-valued order, not a choice of valuation. -/
@[expose] public noncomputable section
open IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

private def lyingFiber (p : PrimeSpectrum A) : p.asIdeal.primesOver B ≃
    {q : PrimeSpectrum B // q.comap (algebraMap A B) = p} where
  toFun q := ⟨⟨q.1,q.property.1⟩, PrimeSpectrum.ext (Ideal.primesOver.liesOver p.asIdeal q).over.symm⟩
  invFun q := ⟨q.1.asIdeal, q.1.isPrime, ⟨(congrArg PrimeSpectrum.asIdeal q.2).symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_over_fibers {X Y : Type*} (c : X → Y) (f : X → ℤ)
    (hf : (Function.support f).Finite) :
    (∑ᶠ p : Y, ∑ᶠ q : {q : X // c q = p}, f q.1) = ∑ᶠ q, f q := by
  classical
  let s := hf.toFinset
  calc
    _ = ∑ᶠ p, ∑ q ∈ s with c q = p, f q := by
      apply finsum_congr
      intro p
      rw [finsum_subtype_eq_finsum_cond]
      apply finsum_cond_eq_sum_of_cond_iff
      intro q hn
      have hh : q ∈ s := hf.mem_toFinset.mpr hn
      simp [hh]
    _ = ∑ q ∈ s, f q := finsum_sum_filter c s f
    _ = _ := (finsum_eq_sum f hf).symm

variable [IsDomain A] [IsDomain B] [IsNoetherianRing A] [IsNoetherianRing B] [IsIntegrallyClosed B]
  [FaithfulSMul A B] [Module.Finite A B] [IsLocalRing A]
variable {F : Type v} [Field F] [Algebra B F] [IsFractionRing B F]

/-- The contribution of any point downstairs, extended by zero off codimension one. -/
def flag (hd : ringKrullDim A = 2) (p : PrimeSpectrum A) (x y : Fˣ) : ℤ :=
  if hp : p.asIdeal.height = 1 then DivisorTame.residueOrder p hp hd (symbol (B := B) p hp x y) else 0

/-- The integer flag sum has actual finite support even before reciprocity. -/
theorem finite_flag_support (hd : ringKrullDim A = 2) (x y : Fˣ) :
    (Function.support (fun p ↦ flag (B := B) hd p x y)).Finite := by
  apply (finite_support (A := A) (B := B) x y).subset
  intro p h
  change flag (B := B) hd p x y ≠ 0 at h
  by_cases hp : p.asIdeal.height = 1
  · refine ⟨hp, fun he ↦ h ?_⟩
    haveI := surfacePrimeQuotient_krullDimLE hd p hp
    simp [flag, hp, he, DivisorTame.residueOrder]
  · exact (h (by simp [flag,hp])).elim

/-- Two successive boundary maps kill a symbol on a finite dominant normal
model of a two-dimensional Noetherian local domain, after pushing each
height-one residue to its true field of definition. -/
theorem finsum_normed_orders_eq_zero (hd : ringKrullDim A = 2) (x y : Fˣ) :
    (∑ᶠ p : PrimeSpectrum A, flag (B := B) hd p x y) = 0 := by
  classical
  letI : Finite (MaximalSpectrum B) := ChowPush.finite_maximalSpectrum (A := A)
  letI := Fintype.ofFinite (MaximalSpectrum B)
  let t := (Finset.univ : Finset (MaximalSpectrum B))
  let g (q : PrimeSpectrum B) (P : MaximalSpectrum B) := (P.asIdeal.inertiaDeg A : ℤ) * row P q x y
  let f (q : PrimeSpectrum B) := ∑ P ∈ t, g q P
  have hs (P : MaximalSpectrum B) : (Function.support (fun q ↦ g q P)).Finite := by
    apply (row_support P x y).subset
    intro q h
    change row P q x y ≠ 0
    exact fun hz ↦ h (by simp [g, hz])
  have hf : (Function.support f).Finite := by
    apply (t.finite_toSet.biUnion (fun P _ ↦ hs P)).subset
    intro q h
    obtain ⟨P,hP,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hP,hn⟩⟩
  have hp (p : PrimeSpectrum A) : flag (B := B) hd p x y =
      ∑ᶠ q : {q : PrimeSpectrum B // q.comap (algebraMap A B) = p}, f q.1 := by
    by_cases h : p.asIdeal.height = 1
    · rw [flag, dif_pos h, second_symbol]
      apply finsum_eq_of_bijective (lyingFiber p) (lyingFiber (B := B) p).bijective
      intro w
      exact (column hd p h w x y).trans (finsum_eq_sum_of_fintype _)
    · rw [flag, dif_neg h]
      symm
      apply finsum_eq_zero_of_forall_eq_zero
      intro w
      apply Finset.sum_eq_zero
      intro P _
      have hz : row P w.1 x y = 0 := by
        by_contra hn
        apply h
        rw [← w.2]
        exact row_base_heightOne hd P w.1 x y hn
      simp [g,hz]
  calc
    _ = ∑ᶠ q : PrimeSpectrum B, f q := (finsum_congr hp).trans (sum_over_fibers _ f hf)
    _ = ∑ P ∈ t, ∑ᶠ q : PrimeSpectrum B, g q P := finsum_sum_comm t g (fun P _ ↦ hs P)
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro P _
      let hrow := row_support P x y
      rw [finsum_eq_sum_of_support_subset _ (s := hrow.toFinset) (by
        intro q h; exact hrow.mem_toFinset.mpr (fun hz ↦ h (by simp [g,hz])))]
      change (∑ q ∈ hrow.toFinset, (P.asIdeal.inertiaDeg A : ℤ) * row P q x y) = 0
      rw [← Finset.mul_sum, ← finsum_eq_sum _ hrow, row_total, mul_zero]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
