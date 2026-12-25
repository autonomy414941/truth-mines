/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.SmoothContragredient
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LocalModel

/-! # Double-coset operators on the genuine smooth contragredient

Evaluation pairs an operator with the inverse double coset. Equality of the
two coset counts follows from spherical commutativity at the identity.
No finite-dimensionality of the fixed vectors is required. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open Representation CompactOpenHecke
open scoped BigOperators

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A bi-invariant matrix coefficient is constant on a double coset, including
on every right coset in the actual Hecke sum. -/
theorem eval_doubleCosetOperator (ρ : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (he : ∀ u : H, ell ∘ₗ ρ u.val = ell)
    (w : invariants (ρ.comp H.subtype)) (a : G) (ha : (doubleCosetSupport H a).Finite) :
    ell (doubleCosetOperator H a ha ρ w).val = ha.toFinset.card • ell (ρ a w.val) := by
  classical
  change ell (∑ c ∈ ha.toFinset, ρ (Quotient.out c) w.val) = _
  rw [map_sum]
  calc
    _ = ∑ _c ∈ ha.toFinset, ell (ρ a w.val) := by
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨b,hb,hq⟩ := ha.mem_toFinset.mp hc
      obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hb
      have hout : QuotientGroup.mk (s := H) (Quotient.out c) =
          QuotientGroup.mk (u*a*v) := (Quotient.out_eq c).trans hq.symm
      rw [subgroupAction_eq_of_coset_eq H ρ w hout, map_mul, map_mul]
      change ell (ρ u (ρ a (ρ v w.val))) = _
      rw [show ρ v w.val = w.val from w.property ⟨v,hv⟩]
      exact LinearMap.congr_fun (he ⟨u,hu⟩) (ρ a w.val)
    _ = _ := Finset.sum_const _

/-- Evaluating the inverse pair of true double cosets at the identity counts
**all** the right cosets on the first side. -/
theorem inverseDoubleCoset_at_identity (H : Subgroup G) (a : G)
    (ha : (doubleCosetSupport H a).Finite) (hi : (doubleCosetSupport H a⁻¹).Finite) :
    (symbol H (trueDoubleCoset ℂ H a ha * trueDoubleCoset ℂ H a⁻¹ hi)).val.coeff
      (QuotientGroup.mk 1) = (ha.toFinset.card : ℂ) := by
  classical
  rw [doubleCosetProduct_count]
  congr 2
  apply Finset.filter_true_of_mem
  intro c hc
  have hm := ha.mem_toFinset.mp hc
  have hout : (QuotientGroup.mk (Quotient.out c) : G ⧸ H) = c := Quotient.out_eq c
  have eq₁ := (doubleOfCoset_eq_iff H c a).mpr hm
  rw [← hout, doubleOfCoset_mk] at eq₁
  obtain ⟨u,hu,v,hv,hout'⟩ := DoubleCoset.eq.mp eq₁.symm
  have hinv : (Quotient.out c)⁻¹ ∈ DoubleCoset.doubleCoset a⁻¹ H H :=
    DoubleCoset.mem_doubleCoset.mpr ⟨v⁻¹,H.inv_mem hv,u⁻¹,H.inv_mem hu,by rw [hout']; group⟩
  refine ⟨(Quotient.out c)⁻¹,hinv,?_⟩
  change QuotientGroup.mk (s := H) (Quotient.out c)⁻¹ = QuotientGroup.mk ((Quotient.out c)⁻¹ * 1)
  rw [mul_one]

open TruthMines.Core.NumberTheory.Arith

/-- The two inverse spherical double cosets in the actual local general linear
group have the same number of right cosets. -/
theorem finitePlace_card_inverse_doubleCoset {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (v : FinPlace K) (a : FinitePlaceGL n v) :
    (sphericalCosetSupport_finite v a).toFinset.card =
    (sphericalCosetSupport_finite v a⁻¹).toFinset.card := by
  let H := Hyperspecial n v
  let sa := trueDoubleCoset ℂ H a (sphericalCosetSupport_finite v a)
  let si := trueDoubleCoset ℂ H a⁻¹ (sphericalCosetSupport_finite v a⁻¹)
  have hf := inverseDoubleCoset_at_identity H a (sphericalCosetSupport_finite v a)
    (sphericalCosetSupport_finite v a⁻¹)
  have hr := inverseDoubleCoset_at_identity H a⁻¹ (sphericalCosetSupport_finite v a⁻¹)
    (sphericalCosetSupport_finite v a⁻¹⁻¹)
  have hs : trueDoubleCoset ℂ H a⁻¹⁻¹ (sphericalCosetSupport_finite v a⁻¹⁻¹) = sa := by
    simp [sa]
  rw [hs] at hr
  change (symbol H (sa*si)).val.coeff _ = _ at hf
  change (symbol H (si*sa)).val.coeff _ = _ at hr
  rw [localHecke_mul_comm v sa si] at hf
  exact_mod_cast hf.symm.trans hr

/-- The adjointness identity for the complete algebraic smooth dual pairing.
The only group theoretic input is equality of the two relevant coset counts. -/
theorem smoothContragredient_doubleCoset_pairing [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : Representation ℂ G V) (H : Subgroup G) (a : G)
    (ha : (doubleCosetSupport H a).Finite) (hi : (doubleCosetSupport H a⁻¹).Finite)
    (hcard : ha.toFinset.card = hi.toFinset.card)
    (ell : invariants ((smoothContragredient ρ).comp H.subtype))
    (w : invariants (ρ.comp H.subtype)) :
    (doubleCosetOperator H a ha (smoothContragredient ρ) ell).val.val w.val =
      ell.val.val (doubleCosetOperator H a⁻¹ hi ρ w).val := by
  let evw : Module.Dual ℂ (smoothVectorSpace ρ.dual) :=
    { toFun := fun f => f.val w.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev (u : H) : evw ∘ₗ (smoothContragredient ρ) u.val = evw := by
    ext f
    change f.val (ρ u.val⁻¹ w.val) = f.val w.val
    exact congrArg f.val (w.property u⁻¹)
  have hd (u : H) : ρ.dual u.val ell.val.val = ell.val.val := congrArg Subtype.val (ell.property u)
  have he := dual_eval_invariant ρ H hd
  change evw (doubleCosetOperator H a ha (smoothContragredient ρ) ell).val = _
  rw [eval_doubleCosetOperator _ H evw hev, eval_doubleCosetOperator _ H ell.val.val he, hcard]
  rfl

end TruthMines.Core.NumberTheory.Automorphic.Spherical
