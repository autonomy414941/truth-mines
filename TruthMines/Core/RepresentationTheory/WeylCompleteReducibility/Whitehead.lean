/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.RepresentationTheory.WeylCompleteReducibility.WeylTheorem
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Nilpotent

import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.IdealOperations

/-!
# Whitehead's First Lemma and Invariants–Coinvariants Splitting

Building on Weyl's Complete Reducibility Theorem (`WeylTheorem.lean`), this file proves:

* **Whitehead's First Lemma (`H¹(L, M) = 0`) for arbitrary finite-dimensional modules**
  (Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §6.2–6.3;
  Serre, *Complex Semisimple Lie Algebras*, Ch. I, §6; Knapp, *Lie Groups Beyond an Introduction*,
  Ch. I, §4):
  - `whitehead_first_lemma`: every module-valued Lie derivation `D : LieDerivation K L M` from a
    finite-dimensional semisimple Lie algebra `L` over a characteristic-0 field into an arbitrary
    finite-dimensional `L`-module `M` is inner (`∃ m : M, D = LieDerivation.inner K L M m`).
  - `exists_eq_bracket_of_lieDerivation` and `surjective_inner_of_isSemisimple`:
    `LieDerivation.inner K L M` is surjective.
  - `ker_d₁₂_eq_range_d₀₁`: in terms of Mathlib's Chevalley–Eilenberg low-degree cochains
    (`LieModule.Cohomology.oneCochain`, `LieModule.Cohomology.d₁₂`), the space of 1-cocycles
    `ker (d₁₂ K L M)` equals the space of 1-coboundaries `range (d₀₁ K L M)`.
  (For the adjoint case `M = L`, Mathlib already proves `LieDerivation.IsKilling.exists_eq_ad`
  in `Mathlib.Algebra.Lie.Derivation.Killing`; here we establish the general module theorem.)
* **Invariants–Coinvariants Splitting**:
  - `isCompl_maxTrivSubmodule_lowerCentralSeries` and `isCompl_maxTrivSubmodule_lieSpan`:
    for every finite-dimensional `L`-module `M`, `M = M^L ⊕ [L, M]` canonically, and each summand
    is the unique `L`-submodule complement of the other.
  - `lowerCentralSeries_one_eq_top_iff_maxTrivSubmodule_eq_bot`: `M^L = ⊥ ↔ [L, M] = ⊤`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.RepresentationTheory.WeylCompleteReducibility

open LieAlgebra LieModule LinearMap Module

section WhiteheadFirstLemma

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The 0-to-1 Chevalley–Eilenberg coboundary map `d₀₁ : M →ₗ[K] oneCochain K L M`,
sending `m` to the linear map `x ↦ ⁅x, m⁆`. -/
def d₀₁ (K L M : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] :
    M →ₗ[K] LieModule.Cohomology.oneCochain K L M where
  toFun m :=
    { toFun := fun x => ⁅x, m⁆
      map_add' := fun x y => add_lie x y m
      map_smul' := fun c x => smul_lie c x m }
  map_add' m₁ m₂ := by ext x; exact lie_add x m₁ m₂
  map_smul' c m := by ext x; exact lie_smul c x m

@[simp]
lemma d₀₁_apply (m : M) (x : L) : d₀₁ K L M m x = ⁅x, m⁆ := rfl

/-- Every 1-coboundary `d₀₁ K L M m` is a 1-cocycle (lies in `ker (d₁₂ K L M)`). -/
theorem d₁₂_comp_d₀₁_eq_zero :
    (LieModule.Cohomology.d₁₂ K L M).comp (d₀₁ K L M) = 0 := by
  ext m x y
  change ⁅x, ⁅y, m⁆⁆ - ⁅y, ⁅x, m⁆⁆ - ⁅⁅x, y⁆, m⁆ = 0
  rw [leibniz_lie x y m]
  abel

/-- Wrapper around `M × K` carrying the split-extension `L`-module structure twisted by a
Lie derivation `D : LieDerivation K L M`: `⁅x, (m, c)⁆ = (⁅x, m⁆ + c • D x, 0)`. -/
private def CocycleExt (_D : LieDerivation K L M) : Type _ := M × K

namespace CocycleExt

variable {D : LieDerivation K L M}

private instance : AddCommGroup (CocycleExt D) :=
  inferInstanceAs (AddCommGroup (M × K))

private instance : Module K (CocycleExt D) :=
  inferInstanceAs (Module K (M × K))

private instance [Module.Finite K M] : Module.Finite K (CocycleExt D) :=
  inferInstanceAs (Module.Finite K (M × K))

private instance : Bracket L (CocycleExt D) where
  bracket x u := (⁅x, u.1⁆ + u.2 • D x, (0 : K))

private instance : LieRingModule L (CocycleExt D) where
  add_lie x y u := by
    apply Prod.ext
    · change ⁅x + y, u.1⁆ + u.2 • D (x + y) =
        (⁅x, u.1⁆ + u.2 • D x) + (⁅y, u.1⁆ + u.2 • D y)
      rw [add_lie, map_add, smul_add]
      abel
    · change (0 : K) = 0 + 0; simp
  lie_add x u v := by
    apply Prod.ext
    · change ⁅x, u.1 + v.1⁆ + (u.2 + v.2) • D x =
        (⁅x, u.1⁆ + u.2 • D x) + (⁅x, v.1⁆ + v.2 • D x)
      rw [lie_add, add_smul]
      abel
    · change (0 : K) = 0 + 0; simp
  leibniz_lie x y u := by
    apply Prod.ext
    · change ⁅x, ⁅y, u.1⁆ + u.2 • D y⁆ + (0 : K) • D x =
        (⁅⁅x, y⁆, u.1⁆ + u.2 • D ⁅x, y⁆) + (⁅y, ⁅x, u.1⁆ + u.2 • D x⁆ + (0 : K) • D y)
      rw [zero_smul, zero_smul, add_zero, add_zero,
        lie_add, lie_add, lie_smul, lie_smul, leibniz_lie x y u.1,
        LieDerivation.apply_lie_eq_sub D x y, smul_sub]
      abel
    · change (0 : K) = 0 + 0; simp

private instance : LieModule K L (CocycleExt D) where
  smul_lie c x u := by
    apply Prod.ext
    · change ⁅c • x, u.1⁆ + u.2 • D (c • x) = c • (⁅x, u.1⁆ + u.2 • D x)
      rw [smul_lie, map_smul, smul_add, smul_comm]
    · change (0 : K) = c * 0; simp
  lie_smul c x u := by
    apply Prod.ext
    · change ⁅x, c • u.1⁆ + (c * u.2) • D x = c • (⁅x, u.1⁆ + u.2 • D x)
      rw [lie_smul, mul_smul, smul_add]
    · change (0 : K) = c * 0; simp

end CocycleExt

/-- **Whitehead's First Lemma** (`H¹(L, M) = 0`, Humphreys §6.2–6.3; Serre Ch. I, §6;
Knapp Ch. I, §4):
every module-valued Lie derivation `D : LieDerivation K L M` from a finite-dimensional semisimple
Lie algebra `L` over a field of characteristic zero into an arbitrary finite-dimensional
`L`-module `M` is inner (`D = LieDerivation.inner K L M m`). -/
theorem whitehead_first_lemma [CharZero K] [Module.Finite K L] [LieAlgebra.IsSemisimple K L]
    [Module.Finite K M] (D : LieDerivation K L M) :
    ∃ m : M, D = LieDerivation.inner K L M m := by
  let N : LieSubmodule K L (CocycleExt D) :=
    { carrier := { u : CocycleExt D | u.2 = 0 }
      add_mem' := fun {u v} hu hv => by
        change u.2 + v.2 = (0 : K)
        rw [hu, hv, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {u} hu => by
        change c * u.2 = (0 : K)
        rw [hu, mul_zero]
      lie_mem := fun {_ _} _ => rfl }
  obtain ⟨N', hN'⟩ := weyl_complete_reducibility (K := K) (L := L) (M := CocycleExt D) N
  let e01 : CocycleExt D := ((0 : M), (1 : K))
  have h01 : e01 ∈ (N ⊔ N' : LieSubmodule K L (CocycleExt D)) := by
    rw [hN'.sup_eq_top]
    exact LieSubmodule.mem_top e01
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at h01
  rcases h01 with ⟨u, huN, v, hvN', huv⟩
  have hvsnd : v.2 = 1 := by
    have hsnd : u.2 + v.2 = 1 := congr_arg Prod.snd huv
    have husnd : u.2 = 0 := huN
    rw [husnd, zero_add] at hsnd
    exact hsnd
  refine ⟨-v.1, ?_⟩
  ext x
  have hxv_N : ⁅x, v⁆ ∈ N := rfl
  have hxv_N' : ⁅x, v⁆ ∈ N' := N'.lie_mem hvN'
  have hxv_bot : ⁅x, v⁆ ∈ (N ⊓ N' : LieSubmodule K L (CocycleExt D)) := ⟨hxv_N, hxv_N'⟩
  rw [hN'.inf_eq_bot, LieSubmodule.mem_bot] at hxv_bot
  have hfst : ⁅x, v.1⁆ + v.2 • D x = 0 := congr_arg Prod.fst hxv_bot
  rw [hvsnd, one_smul] at hfst
  have hDx : D x = -⁅x, v.1⁆ := eq_neg_of_add_eq_zero_right hfst
  change D x = ⁅x, -v.1⁆
  rw [lie_neg, hDx]

/-- Element-wise form of Whitehead's First Lemma: every `D : LieDerivation K L M` satisfies
`∀ x, D x = ⁅x, m⁆` for some `m : M`. -/
theorem exists_eq_bracket_of_lieDerivation [CharZero K] [Module.Finite K L]
    [LieAlgebra.IsSemisimple K L] [Module.Finite K M] (D : LieDerivation K L M) :
    ∃ m : M, ∀ x : L, D x = ⁅x, m⁆ := by
  obtain ⟨m, rfl⟩ := whitehead_first_lemma D
  exact ⟨m, fun _ => rfl⟩

/-- The inner-derivation map `LieDerivation.inner K L M : M →ₗ[K] LieDerivation K L M` is
surjective for every finite-dimensional module `M` over a finite-dimensional semisimple Lie
algebra `L` in characteristic zero. -/
theorem surjective_inner_of_isSemisimple [CharZero K] [Module.Finite K L]
    [LieAlgebra.IsSemisimple K L] [Module.Finite K M] :
    Function.Surjective (LieDerivation.inner K L M) := fun D => by
  obtain ⟨m, hm⟩ := whitehead_first_lemma D
  exact ⟨m, hm.symm⟩

/-- **Whitehead's First Lemma in cochain form (`H¹(L, M) = 0`)**:
the kernel of `LieModule.Cohomology.d₁₂ K L M` (1-cocycles) equals the range of `d₀₁ K L M`
(1-coboundaries). -/
theorem ker_d₁₂_eq_range_d₀₁ [CharZero K] [Module.Finite K L]
    [LieAlgebra.IsSemisimple K L] [Module.Finite K M] :
    LinearMap.ker (LieModule.Cohomology.d₁₂ K L M) = LinearMap.range (d₀₁ K L M) := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    let D : LieDerivation K L M :=
      { toLinearMap := f
        leibniz' := fun x y => by
          have hxy : LieModule.Cohomology.d₁₂ K L M f x y = 0 := by
            rw [hf]; rfl
          change ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆ = 0 at hxy
          exact (sub_eq_zero.mp hxy).symm }
    obtain ⟨m, hm⟩ := exists_eq_bracket_of_lieDerivation D
    refine ⟨m, ?_⟩
    ext x
    exact (hm x).symm
  · rintro _ ⟨m, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun d₁₂_comp_d₀₁_eq_zero m

end WhiteheadFirstLemma

section InvariantsCoinvariants

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

omit [LieModule K L M] in
/-- The first lower central series submodule `lowerCentralSeries K L M 1 = ⁅⊤, ⊤⁆` coincides
with the `LieSubmodule` spanned by all elements of the form `⁅x, y⁆`. -/
theorem lowerCentralSeries_one_eq_lieSpan :
    LieModule.lowerCentralSeries K L M 1 =
    LieSubmodule.lieSpan K L { m : M | ∃ (x : L) (y : M), ⁅x, y⁆ = m } := by
  rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_span]
  congr 1
  ext m
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x.1, y.1, rfl⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨⟨x, LieSubmodule.mem_top x⟩, ⟨y, LieSubmodule.mem_top y⟩, rfl⟩

variable [CharZero K] [Module.Finite K L] [LieAlgebra.IsSemisimple K L] [Module.Finite K M]

/-- **Invariants–Coinvariants Splitting**: for every finite-dimensional representation `M` of a
finite-dimensional semisimple Lie algebra `L` over a field of characteristic zero, the module
decomposes canonically as `M = M^L ⊕ [L, M]`. -/
theorem isCompl_maxTrivSubmodule_lowerCentralSeries :
    IsCompl (LieModule.maxTrivSubmodule K L M) (LieModule.lowerCentralSeries K L M 1) := by
  let I := LieModule.maxTrivSubmodule K L M
  let C := LieModule.lowerCentralSeries K L M 1
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · -- Disjointness: take any complement `I'` of `I`; then `C ≤ I'`.
    obtain ⟨I', hI'⟩ := weyl_complete_reducibility I
    have hC_le_I' : C ≤ I' := by
      rw [show C = ⁅(⊤ : LieIdeal K L), (⊤ : LieSubmodule K L M)⁆ from
        LieModule.lowerCentralSeries_succ K L M 0, LieSubmodule.lie_le_iff]
      intro x _ m _
      have hm : m ∈ (I ⊔ I' : LieSubmodule K L M) := by
        rw [hI'.sup_eq_top]
        exact LieSubmodule.mem_top m
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hm
      rcases hm with ⟨a, ha, b, hb, rfl⟩
      rw [lie_add, (LieModule.mem_maxTrivSubmodule K L M a).mp ha x, zero_add]
      exact I'.lie_mem hb
    exact hI'.disjoint.mono_right hC_le_I'
  · -- Codisjointness: take any complement `C'` of `C`; then `C' ≤ I`.
    obtain ⟨C', hC'⟩ := weyl_complete_reducibility C
    have hC'_le_I : C' ≤ I := by
      intro m hm
      rw [LieModule.mem_maxTrivSubmodule]
      intro x
      have hxm_C : ⁅x, m⁆ ∈ C := by
        rw [show C = ⁅(⊤ : LieIdeal K L), (⊤ : LieSubmodule K L M)⁆ from
          LieModule.lowerCentralSeries_succ K L M 0]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top m)
      have hxm_C' : ⁅x, m⁆ ∈ C' := C'.lie_mem hm
      have h0 : ⁅x, m⁆ ∈ (C ⊓ C' : LieSubmodule K L M) := ⟨hxm_C, hxm_C'⟩
      rw [hC'.inf_eq_bot, LieSubmodule.mem_bot] at h0
      exact h0
    exact (hC'.codisjoint.symm).mono_left hC'_le_I

/-- Invariants–coinvariants splitting written directly with `LieSubmodule.lieSpan`. -/
theorem isCompl_maxTrivSubmodule_lieSpan :
    IsCompl (LieModule.maxTrivSubmodule K L M)
      (LieSubmodule.lieSpan K L { m : M | ∃ (x : L) (y : M), ⁅x, y⁆ = m }) := by
  rw [← lowerCentralSeries_one_eq_lieSpan]
  exact isCompl_maxTrivSubmodule_lowerCentralSeries

/-- `M^L` is the unique `L`-submodule complement of `[L, M]`. -/
theorem eq_maxTrivSubmodule_of_isCompl_lowerCentralSeries
    {N : LieSubmodule K L M}
    (hN : IsCompl N (LieModule.lowerCentralSeries K L M 1)) :
    N = LieModule.maxTrivSubmodule K L M := by
  have hle : N ≤ LieModule.maxTrivSubmodule K L M := by
    intro m hm
    rw [LieModule.mem_maxTrivSubmodule]
    intro x
    have hxm_C : ⁅x, m⁆ ∈ LieModule.lowerCentralSeries K L M 1 := by
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top m)
    have h0 : ⁅x, m⁆ ∈ (N ⊓ LieModule.lowerCentralSeries K L M 1 : LieSubmodule K L M) :=
      ⟨N.lie_mem hm, hxm_C⟩
    rw [hN.inf_eq_bot, LieSubmodule.mem_bot] at h0
    exact h0
  refine le_antisymm hle ?_
  intro m hm
  have hm_top : m ∈ (N ⊔ LieModule.lowerCentralSeries K L M 1 : LieSubmodule K L M) := by
    rw [hN.sup_eq_top]
    exact LieSubmodule.mem_top m
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hm_top
  rcases hm_top with ⟨n, hn, c, hc, rfl⟩
  have hc_I : c ∈ LieModule.maxTrivSubmodule K L M := by
    have := (LieModule.maxTrivSubmodule K L M).sub_mem hm (hle hn)
    simpa [add_sub_cancel_left] using this
  have hc0 : c = 0 := by
    have hmem : c ∈ (LieModule.maxTrivSubmodule K L M ⊓
        LieModule.lowerCentralSeries K L M 1 : LieSubmodule K L M) := ⟨hc_I, hc⟩
    rw [isCompl_maxTrivSubmodule_lowerCentralSeries.inf_eq_bot, LieSubmodule.mem_bot] at hmem
    exact hmem
  simpa [hc0] using hn

/-- `[L, M]` is the unique `L`-submodule complement of `M^L`. -/
theorem eq_lowerCentralSeries_of_isCompl_maxTrivSubmodule
    {N : LieSubmodule K L M}
    (hN : IsCompl (LieModule.maxTrivSubmodule K L M) N) :
    N = LieModule.lowerCentralSeries K L M 1 := by
  have hle : LieModule.lowerCentralSeries K L M 1 ≤ N := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lie_le_iff]
    intro x _ m _
    have hm : m ∈ (LieModule.maxTrivSubmodule K L M ⊔ N : LieSubmodule K L M) := by
      rw [hN.sup_eq_top]
      exact LieSubmodule.mem_top m
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hm
    rcases hm with ⟨a, ha, b, hb, rfl⟩
    rw [lie_add, (LieModule.mem_maxTrivSubmodule K L M a).mp ha x, zero_add]
    exact N.lie_mem hb
  refine le_antisymm ?_ hle
  intro m hm
  have hm_top : m ∈ (LieModule.maxTrivSubmodule K L M ⊔
      LieModule.lowerCentralSeries K L M 1 : LieSubmodule K L M) := by
    rw [isCompl_maxTrivSubmodule_lowerCentralSeries.sup_eq_top]
    exact LieSubmodule.mem_top m
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.sup_toSubmodule, Submodule.mem_sup] at hm_top
  rcases hm_top with ⟨a, ha, c, hc, rfl⟩
  have ha_N : a ∈ N := by
    have := N.sub_mem hm (hle hc)
    simpa [add_sub_cancel_right] using this
  have ha0 : a = 0 := by
    have hmem : a ∈ (LieModule.maxTrivSubmodule K L M ⊓ N : LieSubmodule K L M) := ⟨ha, ha_N⟩
    rw [hN.inf_eq_bot, LieSubmodule.mem_bot] at hmem
    exact hmem
  simpa [ha0] using hc

/-- If `M` has no nonzero `L`-invariants (`M^L = ⊥`), then `[L, M] = M` (and conversely). -/
theorem lowerCentralSeries_one_eq_top_iff_maxTrivSubmodule_eq_bot :
    LieModule.lowerCentralSeries K L M 1 = ⊤ ↔ LieModule.maxTrivSubmodule K L M = ⊥ := by
  have h := isCompl_maxTrivSubmodule_lowerCentralSeries (K := K) (L := L) (M := M)
  constructor
  · intro htop
    have := h.inf_eq_bot
    rwa [htop, inf_top_eq] at this
  · intro hbot
    have := h.sup_eq_top
    rwa [hbot, bot_sup_eq] at this

/-- Conversely, `L` acts trivially on `M` iff `[L, M] = ⊥`. -/
theorem maxTrivSubmodule_eq_top_iff_lowerCentralSeries_one_eq_bot :
    LieModule.maxTrivSubmodule K L M = ⊤ ↔ LieModule.lowerCentralSeries K L M 1 = ⊥ := by
  have h := isCompl_maxTrivSubmodule_lowerCentralSeries (K := K) (L := L) (M := M)
  constructor
  · intro htop
    have := h.inf_eq_bot
    rwa [htop, top_inf_eq] at this
  · intro hbot
    have := h.sup_eq_top
    rwa [hbot, sup_bot_eq] at this

end InvariantsCoinvariants

end TruthMines.Core.RepresentationTheory.WeylCompleteReducibility
