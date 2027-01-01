/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Representation Trace Forms and the Casimir Operator

This file develops the structural prerequisites for Weyl's complete reducibility theorem over a
field of characteristic zero, following:

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §6.2.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, GTM 129, §9.3.
* J.-P. Serre, *Complex Semisimple Lie Algebras*, Ch. I, §6.
* A. W. Knapp, *Lie Groups Beyond an Introduction* (2nd ed.), Ch. I, §4.

## Main Results

* `derivedSeries_one_eq_top_of_isSemisimple`: for a semisimple Lie algebra `L`, `⁅L, L⁆ = L`.
* `trace_toEnd_eq_zero_of_isSemisimple`: every element of a finite-dimensional semisimple Lie
  algebra acts with trace zero on any finite-dimensional module.
* `isTrivial_of_finrank_eq_one`: every one-dimensional representation of a semisimple Lie
  algebra is trivial.
* `isKilling_of_ideal` and `isKilling_quotient`: ideals and quotients of a finite-dimensional
  Killing (hence char-0 semisimple) Lie algebra are again Killing and semisimple.
* `traceForm_nondegenerate`: for a faithful finite-dimensional representation `M` of a
  finite-dimensional semisimple Lie algebra `L` over a field of characteristic zero, the
  representation trace form `LieModule.traceForm K L M` is nondegenerate.
* `casimir`, `casimirOfBasis_eq`, `casimirHom`: the basis-independent, `L`-equivariant Casimir
  endomorphism associated to any nondegenerate symmetric `L`-invariant bilinear form `β` on `L`.
* `trace_casimir_traceForm`: when `β = LieModule.traceForm K L M`,
  `LinearMap.trace K M (casimir β hβ) = Module.finrank K L`.
* `casimir_bijective_of_isIrreducible_of_isFaithful` and
  `effectiveCasimirHom_bijective_of_isIrreducible`: for any nontrivial irreducible
  finite-dimensional `L`-module `M`, the Casimir operator of the effective semisimple ideal is
  bijective on `M`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.RepresentationTheory.WeylCompleteReducibility

open LieAlgebra LieModule LinearMap Module

attribute [local instance 100] LieRing.ofAssociativeRing

section SemisimpleStructure

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- In a semisimple Lie algebra `L`, every atomic ideal satisfies `⁅I, I⁆ = I`, hence the derived
ideal `⁅L, L⁆` equals `L`. -/
theorem derivedSeries_one_eq_top_of_isSemisimple [LieAlgebra.IsSemisimple K L] :
    LieAlgebra.derivedSeries K L 1 = ⊤ := by
  rw [eq_top_iff, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := L)]
  refine sSup_le ?_
  intro I hI
  have hnonab : ¬ IsLieAbelian I := LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI
  have hlie_ne : (⁅I, I⁆ : LieIdeal K L) ≠ ⊥ := by
    intro hbot
    exact hnonab ((LieSubmodule.lie_abelian_iff_lie_self_eq_bot (R := K) (L := L) (I := I)).mpr hbot)
  have hlie_eq : (⁅I, I⁆ : LieIdeal K L) = I :=
    (hI.le_iff.mp (LieSubmodule.lie_le_left I I)).resolve_left hlie_ne
  rw [← hlie_eq, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
  intro x _ y _
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

/-- Every element of a semisimple Lie algebra acts with trace zero on any finite-dimensional
representation. -/
theorem trace_toEnd_eq_zero_of_isSemisimple [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (x : L) :
    LinearMap.trace K M (LieModule.toEnd K L M x) = 0 := by
  have hx : x ∈ (LieAlgebra.derivedSeries K L 1 : LieIdeal K L) := by
    rw [derivedSeries_one_eq_top_of_isSemisimple]
    exact LieSubmodule.mem_top x
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨a, -, b, -, rfl⟩
    simp [LieHom.map_lie]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul c y _ hy => simp [hy]

/-- Every one-dimensional representation of a semisimple Lie algebra is trivial. -/
theorem isTrivial_of_finrank_eq_one [LieAlgebra.IsSemisimple K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (hdim : Module.finrank K M = 1) :
    LieModule.IsTrivial L M := by
  have hfin : Module.Finite K M := Module.finite_of_finrank_pos (R := K) (M := M) (by omega)
  obtain ⟨v, hv_ne, hv_span⟩ : ∃ v : M, v ≠ 0 ∧ ∀ m : M, ∃ c : K, m = c • v := by
    have hnt : Nontrivial M := Module.nontrivial_of_finrank_pos (R := K) (M := M) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    refine ⟨v, hv, fun m => ?_⟩
    have hle : Submodule.span K {v} = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_singleton hv, hdim]
    have hm : m ∈ Submodule.span K {v} := hle ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨c, rfl⟩
  have hcomm : ∀ f g : Module.End K M, f ∘ₗ g = g ∘ₗ f := by
    intro f g
    obtain ⟨cf, hcf⟩ := hv_span (f v)
    obtain ⟨cg, hcg⟩ := hv_span (g v)
    ext m
    obtain ⟨c, rfl⟩ := hv_span m
    simp only [LinearMap.comp_apply, map_smul, hcf, hcg, smul_smul]
    rw [mul_comm cf cg]
  refine ⟨fun x m => ?_⟩
  have hx : x ∈ (LieAlgebra.derivedSeries K L 1 : LieIdeal K L) := by
    rw [derivedSeries_one_eq_top_of_isSemisimple]
    exact LieSubmodule.mem_top x
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
  suffices LieModule.toEnd K L M x = 0 by
    simpa [LieModule.toEnd_apply_apply] using LinearMap.congr_fun this m
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨a, -, b, -, rfl⟩
    rw [LieHom.map_lie, Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      hcomm, sub_self]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul c y _ hy => simp [hy]

/-- Any ideal of a finite-dimensional Killing Lie algebra is itself a Killing Lie algebra. -/
theorem isKilling_of_ideal [Module.Finite K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : LieAlgebra.IsKilling K I := by
  have hcompl : IsCompl I I.killingCompl := LieIdeal.isCompl_killingCompl I
  have hcompl_sub : IsCompl I.toSubmodule ((killingForm K L).orthogonal I.toSubmodule) := by
    rw [← LieIdeal.toSubmodule_killingCompl]
    exact (LieSubmodule.isCompl_toSubmodule).mpr hcompl
  have hnd : ((killingForm K L).restrict I.toSubmodule).Nondegenerate :=
    (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal
      (LieModule.traceForm_isSymm K L L).isRefl).mpr hcompl_sub
  have hker : LinearMap.ker (killingForm K I) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply hnd.1 x
    intro y
    have hEq := LieIdeal.killingForm_eq (R := K) (L := L) I
    have hEq' : killingForm K I x y = (killingForm K L).restrict I.toSubmodule x y := by
      exact congr_fun (congr_arg DFunLike.coe (congr_fun (congr_arg DFunLike.coe hEq) x)) y
    rw [← hEq']
    simpa using LinearMap.congr_fun hx y
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  have hxker : x ∈ LinearMap.ker (killingForm K I) := by
    rw [LinearMap.mem_ker]
    ext y
    rw [LieModule.traceForm_comm K I I]
    exact (LieIdeal.mem_killingCompl K I ⊤).mp hx y (LieSubmodule.mem_top y)
  rw [hker] at hxker
  simpa using hxker

/-- Any ideal of a finite-dimensional Killing Lie algebra is semisimple. -/
theorem isSemisimple_of_ideal [Module.Finite K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : LieAlgebra.IsSemisimple K I := by
  have : LieAlgebra.IsKilling K I := isKilling_of_ideal I
  infer_instance

/-- For any ideal `I` of a finite-dimensional Killing Lie algebra `L`, the Killing complement
`I.killingCompl` is isomorphic as a Lie algebra to the quotient `L ⧸ I`. -/
noncomputable def killingComplEquivQuotient [Module.Finite K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : I.killingCompl ≃ₗ⁅K⁆ L ⧸ I := by
  have hcompl : IsCompl I I.killingCompl := LieIdeal.isCompl_killingCompl I
  let f : I.killingCompl →ₗ⁅K⁆ L ⧸ I :=
    { (LieSubmodule.Quotient.mk' I).toLinearMap.comp I.killingCompl.incl.toLinearMap with
      map_lie' := fun {x y} => LieSubmodule.Quotient.mk_bracket I (x : L) (y : L) }
  have hinj : Function.Injective f := by
    rw [← LieHom.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LieHom.mem_ker] at hx
    have hxI : (x : L) ∈ I := (LieSubmodule.Quotient.mk_eq_zero I).mp hx
    have hx0 : (x : L) ∈ (I ⊓ I.killingCompl : LieIdeal K L) := ⟨hxI, x.2⟩
    rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hx0
    exact Subtype.ext hx0
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' I q
    have hx : x ∈ (I ⊔ I.killingCompl : LieIdeal K L) := by
      rw [hcompl.sup_eq_top]
      exact LieSubmodule.mem_top x
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule,
      Submodule.mem_sup] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    refine ⟨⟨b, hb⟩, ?_⟩
    change LieSubmodule.Quotient.mk' I b = LieSubmodule.Quotient.mk' I (a + b)
    rw [map_add, (LieSubmodule.Quotient.mk_eq_zero I).mpr ha, zero_add]
  exact LieEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- Every quotient of a finite-dimensional Killing Lie algebra by an ideal is again Killing. -/
theorem isKilling_quotient [Module.Finite K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : LieAlgebra.IsKilling K (L ⧸ I) := by
  have : LieAlgebra.IsKilling K I.killingCompl := isKilling_of_ideal I.killingCompl
  exact (killingComplEquivQuotient I).isKilling

/-- Every quotient of a finite-dimensional Killing Lie algebra by an ideal is semisimple. -/
theorem isSemisimple_quotient [Module.Finite K L] [LieAlgebra.IsKilling K L]
    (I : LieIdeal K L) : LieAlgebra.IsSemisimple K (L ⧸ I) := by
  have : LieAlgebra.IsKilling K (L ⧸ I) := isKilling_quotient I
  infer_instance

end SemisimpleStructure

section TraceFormNondegeneracy

variable {K L M : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [Module.Finite K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [Module.Finite K M]

/-- **Nondegeneracy of the representation trace form** (Humphreys §6.2; Serre Ch. I, §6):
for any faithful finite-dimensional representation `M` of a finite-dimensional Lie algebra `L`
with trivial solvable radical (in particular, any semisimple Lie algebra) over a field of
characteristic zero, the trace form `LieModule.traceForm K L M` is nondegenerate. -/
theorem traceForm_nondegenerate [LieAlgebra.HasTrivialRadical K L]
    [LieModule.IsFaithful K L M] :
    (LieModule.traceForm K L M).Nondegenerate := by
  let β := LieModule.traceForm K L M
  let S : LieIdeal K L :=
    LieAlgebra.InvariantForm.orthogonal β (LieModule.traceForm_lieInvariant K L M) ⊤
  have hS_trace : LieModule.traceForm K S M = 0 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    change β x y = 0
    rw [LieModule.traceForm_comm K L M]
    exact hx y (LieSubmodule.mem_top y)
  have hnilp_mod : LieModule.IsNilpotent (LieAlgebra.derivedSeries K S 1) M :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero hS_trace
  set DS : LieIdeal K S := LieAlgebra.derivedSeries K S 1
  have hnilp_DS : LieRing.IsNilpotent DS := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
    intro x
    have htoEnd_nilp : IsNilpotent (LieModule.toEnd K DS M x) :=
      (LieModule.isNilpotent_iff_forall' (R := K)).mp hnilp_mod x
    have had_end_nilp : IsNilpotent (LieAlgebra.ad K (Module.End K M) (LieModule.toEnd K DS M x)) :=
      LieAlgebra.ad_nilpotent_of_nilpotent htoEnd_nilp
    obtain ⟨n, hn⟩ := had_end_nilp
    refine ⟨n, ?_⟩
    apply LinearMap.ext
    intro y
    have hinj : Function.Injective (LieModule.toEnd K DS M) := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact LieModule.IsFaithful.injective_toEnd (R := K) (L := L) (M := M) hab
    apply hinj
    have hcomm : ∀ k (z : DS),
        LieModule.toEnd K DS M ((LieAlgebra.ad K DS x ^ k) z) =
        (LieAlgebra.ad K (Module.End K M) (LieModule.toEnd K DS M x) ^ k)
          (LieModule.toEnd K DS M z) := by
      intro k
      induction k with
      | zero => intro z; simp
      | succ k ih =>
        intro z
        simp only [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply, LieHom.map_lie, ih]
    rw [hcomm n y, hn]
    simp
  have : LieRing.IsNilpotent DS := hnilp_DS
  have : LieAlgebra.IsSolvable DS := inferInstance
  have hS_solv : LieAlgebra.IsSolvable S := by
    obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable K DS
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
    refine LieAlgebra.IsSolvable.mk (R := K) (k := k + 1) ?_
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
    exact hk
  have : LieAlgebra.IsSolvable S := hS_solv
  have hS_bot : S = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable S
  refine (LieModule.traceForm_isSymm K L M).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  rw [LinearMap.separatingLeft_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hxS : x ∈ S := by
    intro y _
    rw [LieModule.traceForm_comm K L M]
    exact LinearMap.congr_fun hx y
  rw [hS_bot, LieSubmodule.mem_bot] at hxS
  exact hxS

end TraceFormNondegeneracy

section CasimirOperator

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- Helper for composing a sum of endomorphisms on the left. -/
private lemma end_sum_comp {ι : Type*} (s : Finset ι) (f : ι → Module.End K M)
    (g : Module.End K M) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext m
  simp [LinearMap.sum_apply]

/-- Helper for composing a sum of endomorphisms on the right. -/
private lemma end_comp_sum {ι : Type*} (s : Finset ι) (f : Module.End K M)
    (g : ι → Module.End K M) :
    f ∘ₗ (∑ i ∈ s, g i) = ∑ i ∈ s, f ∘ₗ g i := by
  ext m
  simp [LinearMap.sum_apply, map_sum]

/-- The Casimir endomorphism of a representation `M` computed using a finite basis `b` of `L`
and its `β`-dual basis `β.dualBasis hβ b`. -/
noncomputable def casimirOfBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : LinearMap.BilinForm K L) (hβ : β.Nondegenerate) (b : Basis ι K L) :
    Module.End K M :=
  ∑ i : ι, (LieModule.toEnd K L M (b i)) ∘ₗ (LieModule.toEnd K L M (β.dualBasis hβ b i))

/-- Expanding a vector in `b` using the `β`-dual basis when `β` is symmetric. -/
private lemma basis_repr_eq_bilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : LinearMap.BilinForm K L) (hβ : β.Nondegenerate) (hβ_symm : β.IsSymm)
    (b : Basis ι K L) (x : L) (i : ι) :
    b.repr x i = β x (β.dualBasis hβ b i) := by
  have h := β.dualBasis_repr_apply hβ (β.dualBasis hβ b) x i
  rwa [β.dualBasis_dualBasis hβ hβ_symm b] at h

/-- **Basis independence of the Casimir operator**: `casimirOfBasis β hβ b` is independent of
the choice of finite basis `b` of `L`. -/
theorem casimirOfBasis_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (β : LinearMap.BilinForm K L) (hβ : β.Nondegenerate) (hβ_symm : β.IsSymm)
    (b₁ : Basis ι₁ K L) (b₂ : Basis ι₂ K L) :
    casimirOfBasis (M := M) β hβ b₁ = casimirOfBasis (M := M) β hβ b₂ := by
  let d₁ := β.dualBasis hβ b₁
  let d₂ := β.dualBasis hβ b₂
  let φ := LieModule.toEnd K L M
  have hb₁ : ∀ i : ι₁, b₁ i = ∑ j : ι₂, β (b₁ i) (d₂ j) • b₂ j := by
    intro i
    conv_lhs => rw [← b₂.sum_repr (b₁ i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [basis_repr_eq_bilin β hβ hβ_symm b₂ (b₁ i) j]
  have hd₁ : ∀ i : ι₁, d₁ i = ∑ k : ι₂, β (d₁ i) (b₂ k) • d₂ k := by
    intro i
    conv_lhs => rw [← d₂.sum_repr (d₁ i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [β.dualBasis_repr_apply hβ b₂ (d₁ i) k]
  have hdelta : ∀ j k : ι₂,
      ∑ i : ι₁, β (b₁ i) (d₂ j) * β (d₁ i) (b₂ k) = if k = j then 1 else 0 := by
    intro j k
    have hd₂_exp : d₂ j = ∑ i : ι₁, β (b₁ i) (d₂ j) • d₁ i := by
      conv_lhs => rw [← d₁.sum_repr (d₂ j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [β.dualBasis_repr_apply hβ b₁ (d₂ j) i, hβ_symm.eq]
    have hcalc : β (d₂ j) (b₂ k) = ∑ i : ι₁, β (b₁ i) (d₂ j) * β (d₁ i) (b₂ k) := by
      conv_lhs => rw [hd₂_exp]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [← hcalc, β.apply_dualBasis_left hβ b₂ j k]
  unfold casimirOfBasis
  calc
    ∑ i : ι₁, φ (b₁ i) ∘ₗ φ (d₁ i)
        = ∑ i : ι₁,
            (∑ j : ι₂, β (b₁ i) (d₂ j) • φ (b₂ j)) ∘ₗ
            (∑ k : ι₂, β (d₁ i) (b₂ k) • φ (d₂ k)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [hb₁ i, hd₁ i]
          simp [φ, map_sum, map_smul]
    _ = ∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₂,
          (β (b₁ i) (d₂ j) * β (d₁ i) (b₂ k)) • (φ (b₂ j) ∘ₗ φ (d₂ k)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [end_sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [end_comp_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_comm]
    _ = ∑ j : ι₂, ∑ k : ι₂,
          (∑ i : ι₁, β (b₁ i) (d₂ j) * β (d₁ i) (b₂ k)) • (φ (b₂ j) ∘ₗ φ (d₂ k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_smul]
    _ = ∑ j : ι₂, φ (b₂ j) ∘ₗ φ (d₂ j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hdelta, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]

variable [Module.Finite K L]

/-- The **Casimir endomorphism** of a representation `M` associated to a nondegenerate bilinear
form `β` on a finite-dimensional Lie algebra `L`. When `β` is symmetric, it equals
`casimirOfBasis β hβ b` for every finite basis `b` of `L`. -/
noncomputable def casimir (β : LinearMap.BilinForm K L) (hβ : β.Nondegenerate) :
    Module.End K M :=
  casimirOfBasis (M := M) β hβ (Module.finBasis K L)

theorem casimir_eq_casimirOfBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : LinearMap.BilinForm K L) (hβ : β.Nondegenerate) (hβ_symm : β.IsSymm)
    (b : Basis ι K L) :
    casimir (M := M) β hβ = casimirOfBasis (M := M) β hβ b :=
  casimirOfBasis_eq β hβ hβ_symm (Module.finBasis K L) b

/-- The Casimir operator commutes with the action of every `x : L` whenever `β` is symmetric and
`L`-invariant. -/
theorem casimir_commute_toEnd
    (β : LinearMap.BilinForm K L) (hβ : β.Nondegenerate) (hβ_symm : β.IsSymm)
    (hβ_inv : β.lieInvariant L) (x : L) :
    (LieModule.toEnd K L M x) ∘ₗ casimir (M := M) β hβ =
    casimir (M := M) β hβ ∘ₗ (LieModule.toEnd K L M x) := by
  let b := Module.finBasis K L
  let d := β.dualBasis hβ b
  let φ := LieModule.toEnd K L M
  rw [← sub_eq_zero]
  have hterm : ∀ i : Fin (Module.finrank K L),
      φ x ∘ₗ (φ (b i) ∘ₗ φ (d i)) - (φ (b i) ∘ₗ φ (d i)) ∘ₗ φ x =
      φ ⁅x, b i⁆ ∘ₗ φ (d i) + φ (b i) ∘ₗ φ ⁅x, d i⁆ := by
    intro i
    have h1 : φ ⁅x, b i⁆ = φ x ∘ₗ φ (b i) - φ (b i) ∘ₗ φ x := by
      rw [LieHom.map_lie, Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    have h2 : φ ⁅x, d i⁆ = φ x ∘ₗ φ (d i) - φ (d i) ∘ₗ φ x := by
      rw [LieHom.map_lie, Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    rw [h1, h2]
    ext m
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub]
    abel
  have hsum : φ x ∘ₗ casimir (M := M) β hβ - casimir (M := M) β hβ ∘ₗ φ x =
      (∑ i, φ ⁅x, b i⁆ ∘ₗ φ (d i)) + (∑ i, φ (b i) ∘ₗ φ ⁅x, d i⁆) := by
    unfold casimir casimirOfBasis
    rw [end_comp_sum, end_sum_comp, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum]
  have h1 : ∑ i, φ ⁅x, b i⁆ ∘ₗ φ (d i) =
      ∑ i, ∑ j, β ⁅x, b i⁆ (d j) • (φ (b j) ∘ₗ φ (d i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : ⁅x, b i⁆ = ∑ j, β ⁅x, b i⁆ (d j) • b j := by
      conv_lhs => rw [← b.sum_repr ⁅x, b i⁆]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [basis_repr_eq_bilin β hβ hβ_symm b ⁅x, b i⁆ j]
    conv_lhs => rw [hexp]
    rw [map_sum, end_sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_comp]
  have h2 : ∑ i, φ (b i) ∘ₗ φ ⁅x, d i⁆ =
      ∑ i, ∑ j, β ⁅x, d j⁆ (b i) • (φ (b j) ∘ₗ φ (d i)) := by
    have h2' : ∑ j, φ (b j) ∘ₗ φ ⁅x, d j⁆ =
        ∑ j, ∑ i, β ⁅x, d j⁆ (b i) • (φ (b j) ∘ₗ φ (d i)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : ⁅x, d j⁆ = ∑ i, β ⁅x, d j⁆ (b i) • d i := by
        conv_lhs => rw [← d.sum_repr ⁅x, d j⁆]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [β.dualBasis_repr_apply hβ b ⁅x, d j⁆ i]
      conv_lhs => rw [hexp]
      rw [map_sum, end_comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.comp_smul]
    rw [h2', Finset.sum_comm]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← add_smul]
  have hcoeff : β ⁅x, b i⁆ (d j) + β ⁅x, d j⁆ (b i) = 0 := by
    rw [hβ_symm.eq (⁅x, d j⁆) (b i), hβ_inv x (b i) (d j), neg_add_cancel]
  rw [hcoeff, zero_smul]

/-- The Casimir operator promoted to an `L`-module endomorphism `M →ₗ⁅K,L⁆ M`. -/
noncomputable def casimirHom
    (β : LinearMap.BilinForm K L) (hβ : β.Nondegenerate) (hβ_symm : β.IsSymm)
    (hβ_inv : β.lieInvariant L) : M →ₗ⁅K,L⁆ M where
  toLinearMap := casimir (M := M) β hβ
  map_lie' {x m} := by
    have h := LinearMap.congr_fun (casimir_commute_toEnd (M := M) β hβ hβ_symm hβ_inv x) m
    simpa [LieModule.toEnd_apply_apply] using h.symm

@[simp]
lemma casimirHom_toLinearMap
    (β : LinearMap.BilinForm K L) (hβ : β.Nondegenerate) (hβ_symm : β.IsSymm)
    (hβ_inv : β.lieInvariant L) :
    (casimirHom (M := M) β hβ hβ_symm hβ_inv : M →ₗ[K] M) = casimir (M := M) β hβ :=
  rfl

/-- Helper lemma expressing symmetry of `LieModule.traceForm` as `BilinForm.IsSymm`. -/
lemma traceForm_bilinIsSymm (K L M : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] :
    (LieModule.traceForm K L M).IsSymm :=
  ⟨fun x y => LieModule.traceForm_comm K L M x y⟩

/-- **Trace formula for the Casimir operator**: for `β = LieModule.traceForm K L M`, the trace of
the Casimir endomorphism equals `dim_K L`. -/
theorem trace_casimir_traceForm [Module.Finite K M]
    (hβ : (LieModule.traceForm K L M).Nondegenerate) :
    LinearMap.trace K M (casimir (M := M) (LieModule.traceForm K L M) hβ) =
    (Module.finrank K L : K) := by
  let β := LieModule.traceForm K L M
  let b := Module.finBasis K L
  let d := β.dualBasis hβ b
  unfold casimir casimirOfBasis
  rw [map_sum]
  have hterm : ∀ i : Fin (Module.finrank K L),
      LinearMap.trace K M ((LieModule.toEnd K L M (b i)) ∘ₗ (LieModule.toEnd K L M (d i))) = 1 := by
    intro i
    change β (b i) (d i) = 1
    rw [β.apply_dualBasis_right hβ (traceForm_bilinIsSymm K L M) b i i]
    simp
  calc
    ∑ i : Fin (Module.finrank K L),
        LinearMap.trace K M ((LieModule.toEnd K L M (b i)) ∘ₗ (LieModule.toEnd K L M (d i)))
      = ∑ _i : Fin (Module.finrank K L), (1 : K) := Finset.sum_congr rfl fun i _ => hterm i
    _ = (Module.finrank K L : K) := by simp

/-- For a faithful finite-dimensional irreducible representation `M` of a nontrivial
finite-dimensional semisimple Lie algebra `L` over a field of characteristic zero, the Casimir
operator of the trace form is bijective on `M`. -/
theorem casimir_bijective_of_isIrreducible_of_isFaithful [CharZero K]
    [LieAlgebra.HasTrivialRadical K L] [Module.Finite K M]
    [LieModule.IsIrreducible K L M] [LieModule.IsFaithful K L M] [Nontrivial L] :
    Function.Bijective
      (casimir (M := M) (LieModule.traceForm K L M)
        (traceForm_nondegenerate (K := K) (L := L) (M := M))) := by
  have hβ : (LieModule.traceForm K L M).Nondegenerate :=
    traceForm_nondegenerate (K := K) (L := L) (M := M)
  let c : M →ₗ⁅K,L⁆ M :=
    casimirHom (M := M) (LieModule.traceForm K L M) hβ
      (traceForm_bilinIsSymm K L M) (LieModule.traceForm_lieInvariant K L M)
  have htr : LinearMap.trace K M c.toLinearMap ≠ 0 := by
    rw [casimirHom_toLinearMap, trace_casimir_traceForm]
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  have hc_ne : c ≠ 0 := by
    intro h0
    apply htr
    rw [h0]
    exact map_zero _
  have hker_ne_top : c.ker ≠ ⊤ := by
    intro htop
    apply hc_ne
    ext m
    have hm : m ∈ c.ker := htop ▸ LieSubmodule.mem_top m
    simpa [LieModuleHom.mem_ker] using hm
  have hker_bot : c.ker = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top c.ker).resolve_right hker_ne_top
  have hinj : Function.Injective (c : M →ₗ[K] M) := by
    rw [← LinearMap.ker_eq_bot]
    exact congr_arg LieSubmodule.toSubmodule hker_bot
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- For any finite-dimensional module `M` over a finite-dimensional Killing Lie algebra `L`, the
**effective ideal** `effectiveIdeal K L M` is the Killing complement of the representation kernel
`LieModule.ker K L M`. It is isomorphic to `L ⧸ LieModule.ker K L M`, acts faithfully on `M`,
and is semisimple. -/
noncomputable def effectiveIdeal (K L M : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] :
    LieIdeal K L :=
  (LieModule.ker K L M).killingCompl

theorem isKilling_effectiveIdeal [LieAlgebra.IsKilling K L] :
    LieAlgebra.IsKilling K (effectiveIdeal K L M) :=
  isKilling_of_ideal (effectiveIdeal K L M)

theorem isFaithful_effectiveIdeal [LieAlgebra.IsKilling K L] :
    LieModule.IsFaithful K (effectiveIdeal K L M) M := by
  have hcompl : IsCompl (LieModule.ker K L M) (effectiveIdeal K L M) :=
    LieIdeal.isCompl_killingCompl (LieModule.ker K L M)
  refine ⟨?_⟩
  intro x y hxy
  have hmem_ker : ((x - y : effectiveIdeal K L M) : L) ∈ LieModule.ker K L M := by
    rw [LieModule.mem_ker]
    intro m
    have hsub := LinearMap.congr_fun hxy m
    change ⁅(x : L), m⁆ = ⁅(y : L), m⁆ at hsub
    change ⁅(x : L) - (y : L), m⁆ = 0
    rw [sub_lie, hsub, sub_self]
  have hmem_inf : ((x - y : effectiveIdeal K L M) : L) ∈
      (LieModule.ker K L M ⊓ effectiveIdeal K L M : LieIdeal K L) :=
    ⟨hmem_ker, (x - y).2⟩
  rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at hmem_inf
  exact sub_eq_zero.mp (Subtype.ext hmem_inf)

theorem nontrivial_effectiveIdeal_of_not_isTrivial [LieAlgebra.IsKilling K L]
    (hnt : ¬ LieModule.IsTrivial L M) :
    Nontrivial (effectiveIdeal K L M) := by
  rw [LieSubmodule.nontrivial_iff_ne_bot]
  intro hbot
  have hcompl : IsCompl (LieModule.ker K L M) (effectiveIdeal K L M) :=
    LieIdeal.isCompl_killingCompl (LieModule.ker K L M)
  have hker_top : LieModule.ker K L M = ⊤ := by
    have hsup := hcompl.sup_eq_top
    rwa [hbot, sup_bot_eq] at hsup
  apply hnt
  refine ⟨fun x m => ?_⟩
  have hx : x ∈ LieModule.ker K L M := hker_top ▸ LieSubmodule.mem_top x
  exact (LieModule.mem_ker K L M x).mp hx m

/-- The Casimir operator of `M` computed via the faithful trace form on `effectiveIdeal K L M`,
promoted to a full `L`-module endomorphism `M →ₗ⁅K,L⁆ M`. -/
noncomputable def effectiveCasimirHom [CharZero K] [LieAlgebra.IsKilling K L] [Module.Finite K M] :
    M →ₗ⁅K,L⁆ M := by
  haveI : LieAlgebra.IsKilling K (effectiveIdeal K L M) := isKilling_effectiveIdeal
  haveI : LieAlgebra.HasTrivialRadical K (effectiveIdeal K L M) := inferInstance
  haveI : LieModule.IsFaithful K (effectiveIdeal K L M) M := isFaithful_effectiveIdeal
  let L₀ := effectiveIdeal K L M
  have hβ : (LieModule.traceForm K L₀ M).Nondegenerate :=
    traceForm_nondegenerate (K := K) (L := L₀) (M := M)
  let c₀ : M →ₗ⁅K,L₀⁆ M :=
    casimirHom (M := M) (LieModule.traceForm K L₀ M) hβ
      (traceForm_bilinIsSymm K L₀ M) (LieModule.traceForm_lieInvariant K L₀ M)
  refine
    { toLinearMap := c₀.toLinearMap
      map_lie' := ?_ }
  intro x m
  have hcompl : IsCompl (LieModule.ker K L M) L₀ :=
    LieIdeal.isCompl_killingCompl (LieModule.ker K L M)
  have hx : x ∈ (LieModule.ker K L M ⊔ L₀ : LieIdeal K L) := by
    rw [hcompl.sup_eq_top]
    exact LieSubmodule.mem_top x
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hx
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  have ha_zero : ∀ v : M, ⁅a, v⁆ = 0 := (LieModule.mem_ker K L M a).mp ha
  have hb_comm : c₀ ⁅(⟨b, hb⟩ : L₀), m⁆ = ⁅(⟨b, hb⟩ : L₀), c₀ m⁆ := c₀.map_lie ⟨b, hb⟩ m
  change c₀ ⁅a + b, m⁆ = ⁅a + b, c₀ m⁆
  rw [add_lie, add_lie, map_add, ha_zero m, ha_zero (c₀ m), map_zero, zero_add, zero_add]
  exact hb_comm

/-- The trace of `effectiveCasimirHom` equals the dimension of `effectiveIdeal K L M`. -/
theorem trace_effectiveCasimirHom [CharZero K] [LieAlgebra.IsKilling K L] [Module.Finite K M] :
    LinearMap.trace K M (effectiveCasimirHom (K := K) (L := L) (M := M)).toLinearMap =
    (Module.finrank K (effectiveIdeal K L M) : K) := by
  have : LieAlgebra.IsKilling K (effectiveIdeal K L M) := isKilling_effectiveIdeal
  have : LieAlgebra.HasTrivialRadical K (effectiveIdeal K L M) := inferInstance
  have : LieModule.IsFaithful K (effectiveIdeal K L M) M := isFaithful_effectiveIdeal
  simpa [effectiveCasimirHom] using
    trace_casimir_traceForm (K := K) (L := effectiveIdeal K L M) (M := M)
      (traceForm_nondegenerate (K := K) (L := effectiveIdeal K L M) (M := M))

/-- For any nontrivial irreducible finite-dimensional module `M` over a finite-dimensional
semisimple Lie algebra `L` in characteristic zero, `effectiveCasimirHom` is bijective on `M`. -/
theorem effectiveCasimirHom_bijective_of_isIrreducible [CharZero K] [LieAlgebra.IsKilling K L]
    [Module.Finite K M] [LieModule.IsIrreducible K L M] (hnt : ¬ LieModule.IsTrivial L M) :
    Function.Bijective (effectiveCasimirHom (K := K) (L := L) (M := M)) := by
  have : Nontrivial (effectiveIdeal K L M) := nontrivial_effectiveIdeal_of_not_isTrivial hnt
  let c := effectiveCasimirHom (K := K) (L := L) (M := M)
  have htr : LinearMap.trace K M c.toLinearMap ≠ 0 := by
    rw [trace_effectiveCasimirHom]
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  have hc_ne : c ≠ 0 := by
    intro h0
    apply htr
    rw [h0]
    exact map_zero _
  have hker_ne_top : c.ker ≠ ⊤ := by
    intro htop
    apply hc_ne
    ext m
    have hm : m ∈ c.ker := htop ▸ LieSubmodule.mem_top m
    simpa [LieModuleHom.mem_ker] using hm
  have hker_bot : c.ker = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top c.ker).resolve_right hker_ne_top
  have hinj : Function.Injective (c : M →ₗ[K] M) := by
    rw [← LinearMap.ker_eq_bot]
    exact congr_arg LieSubmodule.toSubmodule hker_bot
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end CasimirOperator

end TruthMines.Core.RepresentationTheory.WeylCompleteReducibility
