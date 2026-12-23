module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Finite module cancellation by counting injections from every finite
test module. Partition homomorphisms according to their kernel and
induct on the size of the source. This avoids a choice of rational
canonical form.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

universe u v w
variable {R : Type u} [Ring R]

private def exactKernelEquiv {P V : Type v} [AddCommGroup P] [Module R P]
    [AddCommGroup V] [Module R V] (Q : Submodule R P) :
    {f : P →ₗ[R] V // LinearMap.ker f = Q} ≃
      {g : P ⧸ Q →ₗ[R] V // Function.Injective g} where
  toFun f := ⟨Q.liftQ f.1 (by rw [f.2]), by
    apply LinearMap.ker_eq_bot.mp
    ext z
    obtain ⟨x, rfl⟩ := Q.mkQ_surjective z
    change f.1 x = 0 ↔ (Submodule.Quotient.mk x : P ⧸ Q) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_ker.symm.trans (by rw [f.2])⟩
  invFun g := ⟨g.1.comp Q.mkQ, by
    ext x
    change g.1 (Q.mkQ x) = 0 ↔ x ∈ Q
    rw [← map_zero g.1, g.2.eq_iff]
    exact Submodule.Quotient.mk_eq_zero Q⟩
  left_inv f := Subtype.ext (Q.liftQ_mkQ _ _)
  right_inv g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Q.mkQ_surjective z
    rfl

private abbrev HomInj (P V : Type v) [AddCommGroup P] [Module R P] [AddCommGroup V] [Module R V] :=
  {g : P →ₗ[R] V // Function.Injective g}

private theorem card_linearMap_eq_sum_card_homInj {P V : Type v}
    [AddCommGroup P] [Module R P] [Finite P] [AddCommGroup V] [Module R V] [Finite V]
    [Fintype (Submodule R P)] :
    Nat.card (P →ₗ[R] V) = ∑ Q : Submodule R P, Nat.card (HomInj (R := R) (P ⧸ Q) V) := by
  let : Finite (P →ₗ[R] V) := Finite.of_injective _ DFunLike.coe_injective
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (fun f : P →ₗ[R] V ↦ LinearMap.ker f)).symm, Nat.card_sigma]
  exact Finset.sum_congr rfl fun Q _ ↦ Nat.card_congr (exactKernelEquiv Q)

private theorem finite_quotient_card_lt {P : Type v} [AddCommGroup P] [Module R P] [Finite P]
    (Q : Submodule R P) (hQ : Q ≠ ⊥) : Nat.card (P ⧸ Q) < Nat.card P := by
  have hle := Nat.card_le_card_of_surjective Q.mkQ Q.mkQ_surjective
  have hne : Nat.card (P ⧸ Q) ≠ Nat.card P := by
    intro h
    let : Finite (P ⧸ Q) := Finite.of_surjective Q.mkQ Q.mkQ_surjective
    have hh : Function.Bijective Q.mkQ := Q.mkQ_surjective.bijective_of_nat_card_le h.ge
    apply hQ
    exact (Submodule.ker_mkQ Q).symm.trans (LinearMap.ker_eq_bot.mpr hh.1)
  exact lt_of_le_of_ne hle hne

private def botQuotHomInjEquiv {P V : Type v}
    [AddCommGroup P] [Module R P] [AddCommGroup V] [Module R V] :
    HomInj (R := R) (P ⧸ (⊥ : Submodule R P)) V ≃ HomInj (R := R) P V where
  toFun x := ⟨x.1.comp (⊥ : Submodule R P).mkQ,
    x.2.comp (LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ _))⟩
  invFun x := (exactKernelEquiv (⊥ : Submodule R P)) ⟨x.1, LinearMap.ker_eq_bot.mpr x.2⟩
  left_inv _x := (exactKernelEquiv (⊥ : Submodule R P)).apply_symm_apply _x
  right_inv _x := Subtype.ext ((⊥ : Submodule R P).liftQ_mkQ _ _)

variable {M N : Type v} [AddCommGroup M] [Module R M] [Finite M]
variable [AddCommGroup N] [Module R N] [Finite N]

private theorem card_homInj_eq_of_forall_card_linearMap_eq
    (h : ∀ (P : Type v) [AddCommGroup P] [Module R P] [Finite P],
      Nat.card (P →ₗ[R] M) = Nat.card (P →ₗ[R] N)) :
    ∀ (P : Type v) [AddCommGroup P] [Module R P] [Finite P],
      Nat.card (HomInj (R := R) P M) = Nat.card (HomInj (R := R) P N) := by
  classical
  suffices ∀ (m : ℕ) (P : Type v) [AddCommGroup P] [Module R P] [Finite P], Nat.card P = m →
      Nat.card (HomInj (R := R) P M) = Nat.card (HomInj (R := R) P N) by
    intro P _ _ _
    exact this _ P rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P _ _ _ hP
    let : Finite (Submodule R P) := Finite.of_injective (fun Q : Submodule R P ↦ (Q : Set P))
      SetLike.coe_injective
    let : Fintype (Submodule R P) := Fintype.ofFinite _
    let wM (Q : Submodule R P) := Nat.card (HomInj (R := R) (P ⧸ Q) M)
    let wN (Q : Submodule R P) := Nat.card (HomInj (R := R) (P ⧸ Q) N)
    have hsum : ∑ Q, wM Q = ∑ Q, wN Q :=
      (card_linearMap_eq_sum_card_homInj (V := M)).symm.trans
        ((h P).trans (card_linearMap_eq_sum_card_homInj (V := N)))
    have hother : ∑ Q ∈ Finset.univ.erase (⊥ : Submodule R P), wM Q =
        ∑ Q ∈ Finset.univ.erase (⊥ : Submodule R P), wN Q := by
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      let : Finite (P ⧸ Q) := Finite.of_surjective Q.mkQ Q.mkQ_surjective
      have hlt := finite_quotient_card_lt Q (Finset.mem_erase.mp hQ).1
      exact ih _ (hP ▸ hlt) (P ⧸ Q) rfl
    have hbot : wM ⊥ = wN ⊥ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⊥),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ⊥), hother] at hsum
      exact Nat.add_right_cancel hsum
    exact (Nat.card_congr botQuotHomInjEquiv).symm.trans
      (hbot.trans (Nat.card_congr botQuotHomInjEquiv))

private def homPiEquiv (I : Type w) (P V : Type v)
    [AddCommGroup P] [Module R P] [AddCommGroup V] [Module R V] :
    (P →ₗ[R] (I → V)) ≃ (I → P →ₗ[R] V) where
  toFun f i := (LinearMap.proj i).comp f
  invFun f := LinearMap.pi f
  left_inv f := by ext x i; rfl
  right_inv f := by ext i x; rfl

/-- A nonempty finite direct power cancels on finite modules. -/
theorem finite_modules_cancel_pi (I : Type w) [Finite I] [Nonempty I]
    (e : (I → M) ≃ₗ[R] (I → N)) : Nonempty (M ≃ₗ[R] N) := by
  have hd : Nat.card I ≠ 0 := Nat.card_pos.ne'
  have hmn : Nat.card M = Nat.card N := by
    have h := Nat.card_congr e.toEquiv
    rw [Nat.card_fun, Nat.card_fun] at h
    exact Nat.pow_left_injective hd h
  have hHom (P : Type v) [AddCommGroup P] [Module R P] [Finite P] :
      Nat.card (P →ₗ[R] M) = Nat.card (P →ₗ[R] N) := by
    let E : (P →ₗ[R] (I → M)) ≃ (P →ₗ[R] (I → N)) :=
      { toFun := fun f ↦ e.toLinearMap.comp f
        invFun := fun f ↦ e.symm.toLinearMap.comp f
        left_inv := fun f ↦ LinearMap.ext fun x ↦ e.symm_apply_apply (f x)
        right_inv := fun f ↦ LinearMap.ext fun x ↦ e.apply_symm_apply (f x) }
    have hEq := Nat.card_congr ((homPiEquiv I P M).symm.trans (E.trans (homPiEquiv I P N)))
    rw [Nat.card_fun, Nat.card_fun] at hEq
    exact Nat.pow_left_injective hd hEq
  have hInj := card_homInj_eq_of_forall_card_linearMap_eq hHom M
  let : Finite (M →ₗ[R] M) := Finite.of_injective _ DFunLike.coe_injective
  let : Finite (M →ₗ[R] N) := Finite.of_injective _ DFunLike.coe_injective
  have hp : 0 < Nat.card (HomInj (R := R) M M) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨LinearMap.id, fun _ _ h ↦ h⟩⟩, inferInstance⟩
  have hN : Nonempty (HomInj (R := R) M N) := (Nat.card_pos_iff.mp (hInj ▸ hp)).1
  obtain ⟨f, hf⟩ := hN.some
  exact ⟨LinearEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hmn⟩)⟩

end TruthMines.Core.NumberTheory.Automorphic.Shintani
