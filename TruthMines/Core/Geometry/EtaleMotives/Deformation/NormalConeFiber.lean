/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ExtendedRees

/-! # The special fibre as the ordinary Rees ring modulo the original ideal

The comparison identifies every homogeneous coefficient and its kernel, including for nonreduced rings. -/

open LaurentPolynomial AddMonoidAlgebra
open scoped LaurentPolynomial Polynomial nonZeroDivisors
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
universe u
variable {R : Type u} [CommRing R]

theorem mem_specialIdeal (I : Ideal R) (z : extendedRees I) :
    z ∈ Ideal.span {parameter I} ↔ ∀ n : ℤ, z.val.coeff n ∈ I ^ (n+1).toNat := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g,rfl⟩ n
    change (T (-1) * g.val).coeff n ∈ _
    rw [mul_comm,coeff_mul_shift]
    simpa only [sub_neg_eq_add] using g.property (n+1)
  · intro h
    have hg : z.val * T 1 ∈ extendedRees I := by
      intro n
      rw [coeff_mul_shift]
      simpa using h (n-1)
    refine ⟨⟨z.val * T 1,hg⟩,Subtype.ext ?_⟩
    change z.val = T (-1) * (z.val * T 1)
    rw [mul_comm (T (-1)),mul_T_assoc]
    simp

theorem trunc_coeff (f : LaurentPolynomial R) (n : ℕ) :
    (trunc f).coeff n = f.coeff n := by rfl

theorem toLaurent_coeff_nat (p : Polynomial R) (n : ℕ) :
    (Polynomial.toLaurent p).coeff n = p.coeff n := by
  rw [←trunc_coeff,Polynomial.trunc_toLaurent]

theorem toLaurent_coeff_neg (p : Polynomial R) (n : ℤ) (hn : n < 0) :
    (Polynomial.toLaurent p).coeff n = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]; change (Polynomial.toLaurent p).coeff n + (Polynomial.toLaurent q).coeff n = 0; rw [hp,hq,zero_add]
  | monomial i a =>
    rw [Polynomial.toLaurent_C_mul_T,← single_eq_C_mul_T]
    exact Finsupp.single_eq_of_ne (by omega)

def positiveEmbedding (I : Ideal R) : reesAlgebra I →ₐ[R] extendedRees I :=
  (Polynomial.toLaurentAlg.comp (reesAlgebra I).val).codRestrict _ (fun p n ↦ by
    change (Polynomial.toLaurent p.val).coeff n ∈ I ^ n.toNat
    cases n with
    | ofNat n =>
      change (Polynomial.toLaurent p.val).coeff (n : ℤ) ∈ I ^ n
      rw [toLaurent_coeff_nat]; exact p.property n
    | negSucc n => rw [toLaurent_coeff_neg _ _ (by omega)]; exact Ideal.zero_mem _)

def specialMap (I : Ideal R) : reesAlgebra I →+* (extendedRees I ⧸ Ideal.span {parameter I}) :=
  (Ideal.Quotient.mk _).comp (positiveEmbedding I).toRingHom

theorem specialMap_surjective (I : Ideal R) : Function.Surjective (specialMap I) := by
  intro y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  let p := trunc z.val
  have hp : p ∈ reesAlgebra I := fun n ↦ by
    change (trunc z.val).coeff n ∈ _
    rw [trunc_coeff]
    simpa using z.property (n : ℤ)
  refine ⟨⟨p,hp⟩,(Ideal.Quotient.eq.mpr ((mem_specialIdeal I _).mpr ?_))⟩
  intro n
  change (Polynomial.toLaurent p-z.val).coeff n ∈ _
  by_cases hn : n < 0
  · have h : (n+1).toNat = 0 := by omega
    simp [h]
  · lift n to ℕ using le_of_not_gt hn
    change (Polynomial.toLaurent p).coeff n - z.val.coeff n ∈ _
    rw [toLaurent_coeff_nat,trunc_coeff,sub_self]
    exact Ideal.zero_mem _

theorem specialMap_mem_ker (I : Ideal R) (p : reesAlgebra I) :
    p ∈ RingHom.ker (specialMap I) ↔ ∀ n : ℕ, p.val.coeff n ∈ I ^ (n+1) := by
  change Ideal.Quotient.mk _ (positiveEmbedding I p) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,mem_specialIdeal]
  constructor
  · intro h n
    have hn := h (n : ℤ)
    change (Polynomial.toLaurent p.val).coeff n ∈ I ^ ((n:ℤ)+1).toNat at hn
    rw [toLaurent_coeff_nat] at hn
    exact hn
  · intro h n
    change (Polynomial.toLaurent p.val).coeff n ∈ _
    cases n with
    | ofNat n =>
      change (Polynomial.toLaurent p.val).coeff (n:ℤ) ∈ I^(n+1)
      rw [toLaurent_coeff_nat]; exact h n
    | negSucc n => rw [toLaurent_coeff_neg _ _ (by omega)]; exact Ideal.zero_mem _

private def homogeneous (I : Ideal R) (n : ℕ) (a : R) (ha : a ∈ I^n) : reesAlgebra I :=
  ⟨Polynomial.monomial n a,reesAlgebra.monomial_mem.mpr ha⟩

private theorem raise_monomial (I : Ideal R) (n : ℕ) {a : R} (h : a ∈ I ^ (n+1)) :
    ∃ ha : a ∈ I^n, homogeneous I n a ha ∈ I.map (algebraMap R (reesAlgebra I)) := by
  rw [pow_succ'] at h
  refine Submodule.smul_induction_on h ?_ ?_
  · intro r hr t ht
    have he : r*t ∈ I^n := Ideal.mul_mem_left _ _ ht
    refine ⟨he,?_⟩
    have e : homogeneous I n (r*t) he =
        algebraMap R (reesAlgebra I) r * homogeneous I n t ht := by
      apply Subtype.ext
      change Polynomial.monomial n (r*t) = Polynomial.C r * Polynomial.monomial n t
      rw [Polynomial.C_mul_monomial]
    change homogeneous I n (r*t) he ∈ _
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr)
  · rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨Ideal.add_mem _ hx hy,?_⟩
    have e : homogeneous I n (x+y) (Ideal.add_mem _ hx hy) = homogeneous I n x hx + homogeneous I n y hy :=
      Subtype.ext (map_add (Polynomial.monomial n) x y)
    rw [e]
    exact Ideal.add_mem _ hx' hy'

theorem ker_specialMap (I : Ideal R) :
    RingHom.ker (specialMap I) = I.map (algebraMap R (reesAlgebra I)) := by
  apply le_antisymm
  · intro p hp
    have h := (specialMap_mem_ker I p).mp hp
    rw [reesAlgebra.as_sum_support p]
    apply Ideal.sum_mem
    intro n hn
    exact (raise_monomial I n (h n)).choose_spec
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change algebraMap R (reesAlgebra I) r ∈ RingHom.ker (specialMap I)
    apply (specialMap_mem_ker I _).mpr
    intro n
    change (Polynomial.C r).coeff n ∈ _
    cases n with
    | zero => simpa using hr
    | succ n => simp

/-- Specialization at the deformation parameter zero is the genuine
normal-cone algebra: the ordinary Rees ring modulo the extended ideal,
with degree n piece I^n / I^(n+1). -/
def normalConeSpecialFiber (I : Ideal R) :
    (reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I))) ≃+*
      (extendedRees I ⧸ Ideal.span {parameter I}) :=
  (Ideal.quotEquivOfEq (ker_specialMap I).symm).trans
    (RingHom.quotientKerEquivOfSurjective (specialMap_surjective I))

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
