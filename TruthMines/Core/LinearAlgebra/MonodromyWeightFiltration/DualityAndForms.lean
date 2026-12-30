/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration.PrimitiveDecomposition
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Duality Compatibility and Polarized Bilinear Forms

This module establishes the compatibility of Deligne's monodromy weight filtration with
algebraic duality and infinitesimally invariant nondegenerate bilinear forms over an
arbitrary field `k` (P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980),
§1.6.1; W. Schmid, *Invent. Math.* 22 (1973), Lemma 6.4; C. A. M. Peters and J. H. M. Steenbrink,
*Mixed Hodge Structures*, Springer (2008), §11.1.3, Lemma 11.9).

## Main definitions

* `gradedPairing S hN hrefl hinv m`: the nondegenerate bilinear pairing
  `gr W m →ₗ[k] gr W (-m) →ₗ[k] k` induced by an infinitesimally invariant nondegenerate
  reflexive bilinear form `S`.
* `lefschetzForm S hN hrefl hinv m`: the nondegenerate Lefschetz bilinear form
  `S_m(x, y) := S̄_m(x, grPow(N^m)(y))` on `gr W m` for `m : ℕ`.

## Main results

* `monodromyWeightFiltration_dual`: `W_i(V*, -N.dualMap) = (W_{-i-1}(V, N)).dualAnnihilator`,
  and `monodromyWeightFiltration_dualMap` for `+N.dualMap`.
* `grDualEquiv`: canonical equivalence `gr W(V*, -N.dualMap) i ≃ₗ[k] Dual k (gr W(V, N) (-i))`.
* `orthogonalBilin_monodromyWeightFiltration`: `W_i^{⊥_S} = W_{-i-1}` for any nondegenerate
  reflexive form `S` satisfying `S (N x) y + S x (N y) = 0`.
* `gradedPairing_nondegenerate` and `lefschetzForm_nondegenerate`.
* Symmetry/alternating laws: `lefschetzForm_flip_of_isSymm`, `lefschetzForm_flip_of_isAlt`,
  `lefschetzForm_isSymm_of_isSymm_even`, `lefschetzForm_isAlt_of_isAlt_even`,
  `lefschetzForm_isSymm_of_isAlt_odd`, and `lefschetzForm_isAlt_of_isSymm_odd` (requiring
  `NeZero (2 : k)`).
* `lefschetzForm_orthogonal_summands`, `lefschetzForm_nondegenerate_restrict_summand`,
  `lefschetzForm_nondegenerate_restrict_primitive`, and `lefschetzForm_grPow_isometry`.
* `charTwo_lefschetzForm_not_isAlt_counterexample`: over `ZMod 2`, a symmetric nondegenerate
  form with `S (N x) y + S x (N y) = 0` gives a non-alternating `S_1`.
-/

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration

section Duality

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
lemma dualMap_pow (N : Module.End k V) (m : ℕ) :
    (N.dualMap) ^ m = (N ^ m).dualMap := by
  induction m with
  | zero => ext φ x; rfl
  | succ m ih =>
    ext φ x
    rw [pow_succ', Module.End.mul_apply, ih, LinearMap.dualMap_apply, LinearMap.dualMap_apply,
      pow_succ]
    rfl

private lemma neg_end_pow {M : Type*} [AddCommGroup M] [Module k M]
    (f : Module.End k M) (m : ℕ) : (-f) ^ m = (-1 : k) ^ m • f ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, pow_succ', pow_succ']
    ext x; simp [Module.End.mul_apply]

omit [FiniteDimensional k V] in
lemma isNilpotent_neg_dualMap {N : Module.End k V} (hN : IsNilpotent N) :
    IsNilpotent (-N.dualMap) := by
  obtain ⟨m, hm⟩ := hN
  refine ⟨m, ?_⟩
  rw [neg_end_pow, dualMap_pow, hm]
  ext φ x; simp

omit [FiniteDimensional k V] in
lemma isNilpotent_dualMap {N : Module.End k V} (hN : IsNilpotent N) :
    IsNilpotent N.dualMap := by
  obtain ⟨m, hm⟩ := hN
  refine ⟨m, ?_⟩
  rw [dualMap_pow, hm]
  ext φ x; simp

/-- Canonical isomorphism `gr (fun i => (W (-i - 1)).dualAnnihilator) i ≃ₗ[k] Dual k (gr W (-i))`
induced by restricting functionals to `W (-i)`. -/
noncomputable def grDualAnnihilatorEquiv (W : ℤ → Submodule k V) (hmono : Monotone W) (i : ℤ) :
    gr (fun j => (W (-j - 1)).dualAnnihilator) i ≃ₗ[k] Module.Dual k (gr W (-i)) :=
  let inner : (W (-i - 1)).dualAnnihilator →ₗ[k] Module.Dual k (gr W (-i)) :=
    { toFun := fun φ => Submodule.liftQ ((W (-i - 1)).comap (W (-i)).subtype)
        (φ.1.comp (W (-i)).subtype)
        (fun x hx => (Submodule.mem_dualAnnihilator _).mp φ.2 x.1 hx)
      map_add' := fun _ _ => gr_hom_ext fun _ => rfl
      map_smul' := fun _ _ => gr_hom_ext fun _ => rfl }
  let f : gr (fun j => (W (-j - 1)).dualAnnihilator) i →ₗ[k] Module.Dual k (gr W (-i)) :=
    Submodule.liftQ _ inner (fun φ hφ => by
      rw [LinearMap.mem_ker]
      refine gr_hom_ext fun x => ?_
      change φ.1 x.1 = 0
      exact (Submodule.mem_dualAnnihilator _).mp hφ x.1
        (by rw [show -(i - 1) - 1 = -i by ring]; exact x.2))
  LinearEquiv.ofBijective f (by
    constructor
    · intro a b hab
      rw [← sub_eq_zero, ← map_sub] at hab
      rw [← sub_eq_zero]
      obtain ⟨φ, hφeq⟩ := grMk_surjective (fun j => (W (-j - 1)).dualAnnihilator) i (a - b)
      rw [← hφeq] at hab ⊢
      rw [grMk_eq_zero_iff]
      change φ.1 ∈ (W (-(i - 1) - 1)).dualAnnihilator
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      have hx' : x ∈ W (-i) := by rwa [show -(i - 1) - 1 = -i by ring] at hx
      exact LinearMap.congr_fun hab (grMk W (-i) ⟨x, hx'⟩)
    · intro ψ
      let ψ₀ : W (-i) →ₗ[k] k := ψ.comp (grMk W (-i))
      obtain ⟨φ, hφ⟩ := ψ₀.exists_extend
      have hφ_mem : φ ∈ (W (-i - 1)).dualAnnihilator := by
        rw [Submodule.mem_dualAnnihilator]
        intro x hx
        have hx' : x ∈ W (-i) := hmono (by linarith) hx
        have := LinearMap.congr_fun hφ ⟨x, hx'⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, ψ₀] at this
        rw [this, (grMk_eq_zero_iff W (-i) ⟨x, hx'⟩).mpr hx, map_zero]
      refine ⟨grMk (fun j => (W (-j - 1)).dualAnnihilator) i ⟨φ, hφ_mem⟩, gr_hom_ext fun x => ?_⟩
      exact LinearMap.congr_fun hφ x)

omit [FiniteDimensional k V] in
@[simp]
lemma grDualAnnihilatorEquiv_grMk (W : ℤ → Submodule k V) (hmono : Monotone W) (i : ℤ)
    (φ : (W (-i - 1)).dualAnnihilator) (x : W (-i)) :
    grDualAnnihilatorEquiv W hmono i (grMk (fun j => (W (-j - 1)).dualAnnihilator) i φ)
      (grMk W (-i) x) = φ.1 x.1 := by
  simp only [grDualAnnihilatorEquiv, LinearEquiv.ofBijective_apply, grMk,
    Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/-- Duality compatibility (Deligne, *Weil II*, §1.6.1):
`W_i(V*, -N.dualMap) = (W_{-i-1}(V, N)).dualAnnihilator` for all `i : ℤ`. -/
theorem monodromyWeightFiltration_dual {N : Module.End k V} (hN : IsNilpotent N) (i : ℤ) :
    monodromyWeightFiltration (-N.dualMap) (isNilpotent_neg_dualMap hN) i =
      (monodromyWeightFiltration N hN (-i - 1)).dualAnnihilator := by
  let W := monodromyWeightFiltration N hN
  have hW := isMonodromyWeightFiltration_monodromyWeightFiltration N hN
  let U : ℤ → Submodule k (Module.Dual k V) := fun j => (W (-j - 1)).dualAnnihilator
  have hmono : Monotone U := fun a b hab φ hφ => by
    rw [Submodule.mem_dualAnnihilator] at hφ ⊢
    exact fun x hx => hφ x (hW.mono (by linarith) hx)
  have hbot : ∃ a : ℤ, ∀ j ≤ a, U j = ⊥ := by
    obtain ⟨b, hb⟩ := hW.exists_top
    refine ⟨-b - 1, fun j hj => eq_bot_iff.mpr fun φ hφ => ?_⟩
    rw [Submodule.mem_bot]; ext x
    have hφ' := (Submodule.mem_dualAnnihilator _).mp hφ
    exact hφ' x (by rw [show W (-j - 1) = ⊤ from hb (-j - 1) (by linarith)]; trivial)
  have htop : ∃ b : ℤ, ∀ j ≥ b, U j = ⊤ := by
    obtain ⟨a, ha⟩ := hW.exists_bot
    refine ⟨-a - 1, fun j hj => eq_top_iff.mpr fun φ _ => ?_⟩
    change φ ∈ (W (-j - 1)).dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]; intro x hx
    change x ∈ monodromyWeightFiltration N hN (-j - 1) at hx
    rw [ha (-j - 1) (by linarith), Submodule.mem_bot] at hx
    simp [hx]
  have hshift : ∀ j : ℤ, (U j).map (-N.dualMap) ≤ U (j - 2) := by
    rintro j _ ⟨φ, hφ, rfl⟩
    change φ ∈ (W (-j - 1)).dualAnnihilator at hφ
    change (-N.dualMap) φ ∈ (W (-(j - 2) - 1)).dualAnnihilator
    rw [Submodule.mem_dualAnnihilator] at hφ ⊢
    intro x hx
    simp only [LinearMap.neg_apply, LinearMap.dualMap_apply, neg_eq_zero]
    exact hφ (N x) (by
      have := hW.maps_le (-(j - 2) - 1) ⟨x, hx, rfl⟩
      convert this using 2; ring)
  have hbij : ∀ m : ℕ, Function.Bijective (grPow (-N.dualMap) U hshift (m : ℤ) m) := by
    intro m
    let e1 : gr U (m : ℤ) ≃ₗ[k] Module.Dual k (gr W (-(m : ℤ))) :=
      grDualAnnihilatorEquiv W hW.mono (m : ℤ)
    let eCast : gr W (m : ℤ) ≃ₗ[k] gr W (-(-(m : ℤ))) :=
      grCast W (by ring : (m : ℤ) = -(-(m : ℤ)))
    let e2 : gr U ((m : ℤ) - 2 * m) ≃ₗ[k] Module.Dual k (gr W (m : ℤ)) :=
      ((grCast U (by ring : (m : ℤ) - 2 * m = -(m : ℤ))).trans
        (grDualAnnihilatorEquiv W hW.mono (-(m : ℤ)))).trans
        eCast.dualMap
    let gm : gr W (m : ℤ) →ₗ[k] gr W (-(m : ℤ)) :=
      (grCast W (by ring : (m : ℤ) - 2 * m = -(m : ℤ))).toLinearMap.comp
        (grPow N W hW.maps_le (m : ℤ) m)
    have hgm_bij : Function.Bijective gm :=
      (grCast W _).bijective.comp (hW.bijective_grPow m)
    have hdual_bij : Function.Bijective ((-1 : k) ^ m • gm.dualMap) := by
      have hc : ((-1 : k) ^ m) ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
      have hsc : Function.Bijective (fun φ : Module.Dual k (gr W (m : ℤ)) => (-1 : k) ^ m • φ) :=
        ⟨fun a b hab => smul_right_injective _ hc hab,
         fun φ => ⟨((-1 : k) ^ m)⁻¹ • φ, by dsimp; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩⟩
      exact hsc.comp (LinearEquiv.ofBijective gm hgm_bij).dualMap.bijective
    have hcomm : ∀ q : gr U (m : ℤ),
        e2 (grPow (-N.dualMap) U hshift (m : ℤ) m q) =
          ((-1 : k) ^ m • gm.dualMap) (e1 q) := by
      intro q
      obtain ⟨φ, rfl⟩ := grMk_surjective U (m : ℤ) q
      apply gr_hom_ext; intro x
      have hneg : ((-N.dualMap) ^ m) φ.1 = (-1 : k) ^ m • (N ^ m).dualMap φ.1 := by
        rw [neg_end_pow, dualMap_pow]; rfl
      change (e2 (grPow (-N.dualMap) U hshift (m : ℤ) m (grMk U (m : ℤ) φ))) (grMk W (m : ℤ) x) =
        (-1 : k) ^ m * (e1 (grMk U (m : ℤ) φ)) (gm (grMk W (m : ℤ) x))
      have hlhs : (e2 (grPow (-N.dualMap) U hshift (m : ℤ) m (grMk U (m : ℤ) φ))) (grMk W (m : ℤ) x) =
          (((-N.dualMap) ^ m) φ.1) x.1 := by
        simp only [e2, eCast, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
          grPow_grMk, grCast_grMk]
        exact grDualAnnihilatorEquiv_grMk W hW.mono (-(m : ℤ)) _ _
      have hrhs : (e1 (grMk U (m : ℤ) φ)) (gm (grMk W (m : ℤ) x)) = φ.1 ((N ^ m) x.1) := by
        simp only [e1, gm, LinearMap.comp_apply, LinearEquiv.coe_coe,
          grPow_grMk, grCast_grMk]
        exact grDualAnnihilatorEquiv_grMk W hW.mono (m : ℤ) _ _
      rw [hlhs, hrhs, hneg, LinearMap.smul_apply, LinearMap.dualMap_apply, smul_eq_mul]
    have hcomp_eq : e2 ∘ grPow (-N.dualMap) U hshift (m : ℤ) m =
        ((-1 : k) ^ m • gm.dualMap) ∘ e1 := funext hcomm
    have hbij_comp : Function.Bijective (e2 ∘ grPow (-N.dualMap) U hshift (m : ℤ) m) := by
      rw [hcomp_eq]; exact hdual_bij.comp e1.bijective
    have heq : ⇑(grPow (-N.dualMap) U hshift (m : ℤ) m) =
        e2.symm ∘ (e2 ∘ grPow (-N.dualMap) U hshift (m : ℤ) m) := funext fun y => by simp
    rw [heq]
    exact e2.symm.bijective.comp hbij_comp
  exact congrFun ((eq_monodromyWeightFiltration_iff (-N.dualMap)
    (isNilpotent_neg_dualMap hN) U).mpr ⟨hmono, hbot, htop, hshift, hbij⟩).symm i

/-- The same annihilator formula holds for `+N.dualMap` by sign invariance. -/
theorem monodromyWeightFiltration_dualMap {N : Module.End k V} (hN : IsNilpotent N) (i : ℤ) :
    monodromyWeightFiltration N.dualMap (isNilpotent_dualMap hN) i =
      (monodromyWeightFiltration N hN (-i - 1)).dualAnnihilator := by
  have h := monodromyWeightFiltration_neg (isNilpotent_dualMap hN)
  have := congrFun h i
  rw [← this]
  exact monodromyWeightFiltration_dual hN i

/-- Canonical equivalence `gr W(V*, -N.dualMap) i ≃ₗ[k] Dual k (gr W(V, N) (-i))`. -/
noncomputable def grDualEquiv {N : Module.End k V} (hN : IsNilpotent N) (i : ℤ) :
    gr (monodromyWeightFiltration (-N.dualMap) (isNilpotent_neg_dualMap hN)) i ≃ₗ[k]
    Module.Dual k (gr (monodromyWeightFiltration N hN) (-i)) :=
  let W' := monodromyWeightFiltration (-N.dualMap) (isNilpotent_neg_dualMap hN)
  let U : ℤ → Submodule k (Module.Dual k V) :=
    fun j => (monodromyWeightFiltration N hN (-j - 1)).dualAnnihilator
  have hW := isMonodromyWeightFiltration_monodromyWeightFiltration N hN
  have hEq : ∀ j : ℤ, W' j = U j := monodromyWeightFiltration_dual hN
  let fTop : W' i ≃ₗ[k] U i := LinearEquiv.ofEq (W' i) (U i) (hEq i)
  let eTop : gr W' i ≃ₗ[k] gr U i :=
    Submodule.Quotient.equiv _ _ fTop (by
      ext φ
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨ψ, hψ, rfl⟩
        change ψ.1 ∈ U (i - 1)
        exact hEq (i - 1) ▸ hψ
      · intro hφ
        refine ⟨fTop.symm φ, ?_, fTop.apply_symm_apply φ⟩
        change φ.1 ∈ W' (i - 1)
        exact (hEq (i - 1)).symm ▸ hφ)
  eTop.trans (grDualAnnihilatorEquiv (monodromyWeightFiltration N hN) hW.mono i)

end Duality

section BilinearForms

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
/-- Iteration of infinitesimal invariance `S (N x) y + S x (N y) = 0`. -/
lemma bilin_apply_pow_right {S : LinearMap.BilinForm k V} {N : Module.End k V}
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (m : ℕ) (x y : V) :
    S x ((N ^ m) y) = (-1 : k) ^ m * S ((N ^ m) x) y := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hstep : S x (N ((N ^ m) y)) = -S (N x) ((N ^ m) y) := eq_neg_of_add_eq_zero_right (hinv x _)
    rw [hstep, ih (N x) y]
    have hpow : (N ^ m) (N x) = N ((N ^ m) x) := by
      rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
    rw [hpow, pow_succ, Module.End.mul_apply]
    ring

/-- Bilinear-form orthogonality (Deligne, *Weil II*, §1.6.1; Peters–Steenbrink Lemma 11.9):
if `S` is a nondegenerate reflexive bilinear form on `V` satisfying `S (N x) y + S x (N y) = 0`,
then `orthogonalBilin S (W i) = W (-i - 1)` for all `i : ℤ`. -/
theorem orthogonalBilin_monodromyWeightFiltration
    {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (i : ℤ) :
    Submodule.orthogonalBilin S (monodromyWeightFiltration N hN i) =
      monodromyWeightFiltration N hN (-i - 1) := by
  let θ : V ≃ₗ[k] Module.Dual k V := S.toDual hnd
  have hcomm : θ.toLinearMap.comp N = (-N.dualMap).comp θ.toLinearMap := by
    ext x y
    change S (N x) y = -S x (N y)
    exact eq_neg_of_add_eq_zero_left (hinv x y)
  have hmap := map_monodromyWeightFiltration_eq_of_equiv hN (isNilpotent_neg_dualMap hN) θ hcomm (-i - 1)
  rw [monodromyWeightFiltration_dual hN (-i - 1)] at hmap
  have heq : -(-i - 1) - 1 = i := by ring
  rw [heq] at hmap
  ext y
  rw [Submodule.mem_orthogonalBilin]
  constructor
  · intro hy
    have hθy : θ y ∈ (monodromyWeightFiltration N hN i).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      exact hrefl x y (hy x hx)
    rw [← hmap] at hθy
    rcases hθy with ⟨z, hz, hzy⟩
    exact θ.injective hzy ▸ hz
  · intro hy x hx
    have hθy : θ y ∈ (monodromyWeightFiltration N hN i).dualAnnihilator :=
      hmap ▸ ⟨y, hy, rfl⟩
    exact hrefl y x ((Submodule.mem_dualAnnihilator _).mp hθy x hx)

/-- The nondegenerate bilinear pairing `S̄_m : gr W m →ₗ[k] gr W (-m) →ₗ[k] k` descended from `S`. -/
noncomputable def gradedPairing {N : Module.End k V} (hN : IsNilpotent N)
    (S : LinearMap.BilinForm k V)
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (m : ℤ) :
    gr (monodromyWeightFiltration N hN) m →ₗ[k]
    gr (monodromyWeightFiltration N hN) (-m) →ₗ[k] k :=
  let W := monodromyWeightFiltration N hN
  let horth := orthogonalBilin_monodromyWeightFiltration hN hnd hrefl hinv
  let inner (x : W m) : gr W (-m) →ₗ[k] k :=
    Submodule.liftQ ((W (-m - 1)).comap (W (-m)).subtype)
      ((S x.1).comp (W (-m)).subtype)
      (fun y hy => by
        have hy' : y.1 ∈ Submodule.orthogonalBilin S (W m) := by
          rw [show Submodule.orthogonalBilin S (W m) = W (-m - 1) from horth m]
          exact hy
        exact (Submodule.mem_orthogonalBilin.mp hy') x.1 x.2)
  Submodule.liftQ ((W (m - 1)).comap (W m).subtype)
    { toFun := inner
      map_add' := fun x₁ x₂ => gr_hom_ext fun y => by
        change S (x₁.1 + x₂.1) y.1 = S x₁.1 y.1 + S x₂.1 y.1
        simp [map_add]
      map_smul' := fun c x => gr_hom_ext fun y => by
        change S (c • x.1) y.1 = c * S x.1 y.1
        simp [map_smul] }
    (fun x hx => gr_hom_ext fun y => by
      change S x.1 y.1 = 0
      have hx' : x.1 ∈ Submodule.orthogonalBilin S (W (-m)) := by
        rw [show Submodule.orthogonalBilin S (W (-m)) = W (m - 1) by
          simpa [neg_neg] using horth (-m)]
        exact hx
      exact hrefl y.1 x.1 ((Submodule.mem_orthogonalBilin.mp hx') y.1 y.2))

@[simp]
lemma gradedPairing_grMk {N : Module.End k V} (hN : IsNilpotent N)
    (S : LinearMap.BilinForm k V)
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (m : ℤ)
    (x : monodromyWeightFiltration N hN m)
    (y : monodromyWeightFiltration N hN (-m)) :
    gradedPairing hN S hnd hrefl hinv m (grMk _ m x) (grMk _ (-m) y) = S x.1 y.1 := rfl

/-- Nondegeneracy of the induced graded pairing `S̄_m : gr W m × gr W (-m) → k`. -/
theorem gradedPairing_nondegenerate {N : Module.End k V} (hN : IsNilpotent N)
    (S : LinearMap.BilinForm k V)
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (m : ℤ) :
    (gradedPairing hN S hnd hrefl hinv m).Nondegenerate := by
  let W := monodromyWeightFiltration N hN
  let horth := orthogonalBilin_monodromyWeightFiltration hN hnd hrefl hinv
  constructor
  · intro q hq
    obtain ⟨x, rfl⟩ := grMk_surjective W m q
    rw [grMk_eq_zero_iff]
    have hmem : x.1 ∈ Submodule.orthogonalBilin S (W (-m)) := by
      rw [Submodule.mem_orthogonalBilin]
      intro y hy
      exact hrefl x.1 y (hq (grMk W (-m) ⟨y, hy⟩))
    rw [horth] at hmem
    convert hmem using 2; ring
  · intro q hq
    obtain ⟨y, rfl⟩ := grMk_surjective W (-m) q
    rw [grMk_eq_zero_iff]
    have hmem : y.1 ∈ Submodule.orthogonalBilin S (W m) := by
      rw [Submodule.mem_orthogonalBilin]
      intro x hx
      exact hq (grMk W m ⟨x, hx⟩)
    rw [horth] at hmem
    exact hmem

/-- The Lefschetz bilinear form `S_m(x, y) := S̄_m(x, grPow(N^m)(y))` on `gr W m` for `m : ℕ`
(Deligne, *Weil II*, §1.6.1; Schmid, Lemma 6.4; Peters–Steenbrink, Lemma 11.9). -/
noncomputable def lefschetzForm {N : Module.End k V} (hN : IsNilpotent N)
    (S : LinearMap.BilinForm k V)
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (m : ℕ) :
    LinearMap.BilinForm k (gr (monodromyWeightFiltration N hN) (m : ℤ)) :=
  (gradedPairing hN S hnd hrefl hinv (m : ℤ)).compl₂ (hardLefschetzEquiv hN m).toLinearMap

@[simp]
lemma lefschetzForm_grMk {N : Module.End k V} (hN : IsNilpotent N)
    (S : LinearMap.BilinForm k V)
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (m : ℕ)
    (x y : monodromyWeightFiltration N hN (m : ℤ)) :
    lefschetzForm hN S hnd hrefl hinv m (grMk _ (m : ℤ) x) (grMk _ (m : ℤ) y) =
      S x.1 ((N ^ m) y.1) := by
  simp only [lefschetzForm, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
    hardLefschetzEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    grPow_grMk, grCast_grMk, gradedPairing_grMk]

/-- Nondegeneracy of the Lefschetz form `S_m` on `gr W m` over any field `k`. -/
theorem lefschetzForm_nondegenerate {N : Module.End k V} (hN : IsNilpotent N)
    (S : LinearMap.BilinForm k V)
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (m : ℕ) :
    (lefschetzForm hN S hnd hrefl hinv m).Nondegenerate := by
  have hgp := gradedPairing_nondegenerate hN S hnd hrefl hinv (m : ℤ)
  let e := hardLefschetzEquiv hN m
  constructor
  · intro x hx
    exact hgp.1 x fun y => by simpa [lefschetzForm, e] using hx (e.symm y)
  · intro y hy
    exact e.injective (by
      rw [map_zero]
      exact hgp.2 (e y) fun x => by simpa [lefschetzForm, e] using hy x)

/-- Symmetry relation when `S` is symmetric: `S_m y x = (-1)^m * S_m x y`. -/
theorem lefschetzForm_flip_of_isSymm {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (hsym : S.IsSymm)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (m : ℕ)
    (x y : gr (monodromyWeightFiltration N hN) (m : ℤ)) :
    lefschetzForm hN S hnd hsym.isRefl hinv m y x =
      (-1 : k) ^ m * lefschetzForm hN S hnd hsym.isRefl hinv m x y := by
  obtain ⟨u, rfl⟩ := grMk_surjective _ (m : ℤ) x
  obtain ⟨v, rfl⟩ := grMk_surjective _ (m : ℤ) y
  rw [lefschetzForm_grMk, lefschetzForm_grMk, bilin_apply_pow_right hinv m u.1 v.1,
    hsym.eq ((N ^ m) u.1) v.1]
  have : ((-1 : k) ^ m) * ((-1 : k) ^ m) = 1 := by
    rw [← mul_pow]; simp
  rw [← mul_assoc, this, one_mul]

/-- Symmetry relation when `S` is alternating: `S_m y x = -(-1)^m * S_m x y`. -/
theorem lefschetzForm_flip_of_isAlt {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (halt : S.IsAlt)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (m : ℕ)
    (x y : gr (monodromyWeightFiltration N hN) (m : ℤ)) :
    lefschetzForm hN S hnd halt.isRefl hinv m y x =
      -((-1 : k) ^ m) * lefschetzForm hN S hnd halt.isRefl hinv m x y := by
  obtain ⟨u, rfl⟩ := grMk_surjective _ (m : ℤ) x
  obtain ⟨v, rfl⟩ := grMk_surjective _ (m : ℤ) y
  rw [lefschetzForm_grMk, lefschetzForm_grMk, bilin_apply_pow_right hinv m u.1 v.1]
  have hneg : S v.1 ((N ^ m) u.1) = -S ((N ^ m) u.1) v.1 := by
    have h := halt (v.1 + (N ^ m) u.1)
    simp only [map_add, LinearMap.add_apply, halt v.1, halt ((N ^ m) u.1), zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hsq : ((-1 : k) ^ m) * ((-1 : k) ^ m) = 1 := by rw [← mul_pow]; simp
  rw [hneg]
  calc -S ((N ^ m) u.1) v.1 = -(1 * S ((N ^ m) u.1) v.1) := by ring
    _ = -(((-1 : k) ^ m) * ((-1 : k) ^ m) * S ((N ^ m) u.1) v.1) := by rw [hsq]
    _ = -((-1 : k) ^ m) * ((-1 : k) ^ m * S ((N ^ m) u.1) v.1) := by ring

/-- If `S` is symmetric and `m` is even, `S_m` is symmetric (any field `k`). -/
theorem lefschetzForm_isSymm_of_isSymm_even {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (hsym : S.IsSymm)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) {m : ℕ} (hm : Even m) :
    (lefschetzForm hN S hnd hsym.isRefl hinv m).IsSymm := by
  refine ⟨fun x y => ?_⟩
  rw [lefschetzForm_flip_of_isSymm hN hnd hsym hinv m y x, hm.neg_one_pow, one_mul]

/-- If `S` is alternating and `m` is even, `S_m` is alternating (any field `k`, including `char 2`). -/
theorem lefschetzForm_isAlt_of_isAlt_even {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (halt : S.IsAlt)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) {m : ℕ} (hm : Even m) :
    (lefschetzForm hN S hnd halt.isRefl hinv m).IsAlt := by
  obtain ⟨r, rfl⟩ := hm
  intro x
  obtain ⟨u, rfl⟩ := grMk_surjective _ _ x
  rw [lefschetzForm_grMk, pow_add, Module.End.mul_apply,
    bilin_apply_pow_right hinv r u.1 ((N ^ r) u.1), halt ((N ^ r) u.1), mul_zero]

/-- If `S` is alternating and `m` is odd, `S_m` is symmetric (any field `k`). -/
theorem lefschetzForm_isSymm_of_isAlt_odd {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (halt : S.IsAlt)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) {m : ℕ} (hm : Odd m) :
    (lefschetzForm hN S hnd halt.isRefl hinv m).IsSymm := by
  refine ⟨fun x y => ?_⟩
  rw [lefschetzForm_flip_of_isAlt hN hnd halt hinv m y x, hm.neg_one_pow]
  ring

/-- If `S` is symmetric, `m` is odd, and `char k ≠ 2`, then `S_m` is alternating. -/
theorem lefschetzForm_isAlt_of_isSymm_odd [NeZero (2 : k)] {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (hsym : S.IsSymm)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) {m : ℕ} (hm : Odd m) :
    (lefschetzForm hN S hnd hsym.isRefl hinv m).IsAlt := by
  intro x
  have hflip := lefschetzForm_flip_of_isSymm hN hnd hsym hinv m x x
  rw [hm.neg_one_pow, neg_one_mul] at hflip
  have h2 : (2 : k) * lefschetzForm hN S hnd hsym.isRefl hinv m x x = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr hflip
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : k))

/-- Helper: `S_m`-orthogonality for `j < r`. -/
private lemma lefschetzForm_orthogonal_lt {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0)
    (m j r : ℕ) (hjr : j < r)
    {x y : gr (monodromyWeightFiltration N hN) (m : ℤ)}
    (hx : x ∈ lefschetzSummand N hN (m : ℤ) j)
    (hy : y ∈ lefschetzSummand N hN (m : ℤ) r) :
    lefschetzForm hN S hnd hrefl hinv m x y = 0 := by
  let W := monodromyWeightFiltration N hN
  let hs := monodromyWeightFiltration_maps_le hN
  have h1 : 0 ≤ (m : ℤ) + 2 * (j : ℤ) := by positivity
  have h2 : 0 ≤ (m : ℤ) + 2 * (r : ℤ) := by positivity
  simp only [lefschetzSummand, dite_eq_left h1, dite_eq_left h2, Submodule.mem_map,
    LinearMap.comp_apply, LinearEquiv.coe_coe] at hx hy
  obtain ⟨u, huP, rfl⟩ := hx
  obtain ⟨v, hvP, rfl⟩ := hy
  obtain ⟨u', rfl⟩ := grMk_surjective W _ u
  obtain ⟨v', rfl⟩ := grMk_surjective W _ v
  rw [grPow_grMk, grCast_grMk, grPow_grMk, grCast_grMk, lefschetzForm_grMk]
  change S ((N ^ j) u'.1) ((N ^ m) ((N ^ r) v'.1)) = 0
  rw [← Module.End.mul_apply, ← pow_add, bilin_apply_pow_right hinv (m + r) ((N ^ j) u'.1) v'.1]
  have hu_prim : (N ^ (((m : ℤ) + 2 * (j : ℤ)).toNat + 1)) u'.1 ∈
      W ((((m : ℤ) + 2 * (j : ℤ)).toNat : ℤ) - 2 * (((m : ℤ) + 2 * (j : ℤ)).toNat + 1) - 1) := by
    rw [mem_primitiveSubspace_iff, grPow_grMk, grMk_eq_zero_iff] at huP
    exact huP
  let t : ℕ := r - j - 1
  have hpow_eq : m + r + j = t + (((m : ℤ) + 2 * (j : ℤ)).toNat + 1) := by omega
  have hmem : (N ^ (m + r)) ((N ^ j) u'.1) ∈ W (-((m : ℤ) + 2 * (r : ℤ)) - 1) := by
    rw [← Module.End.mul_apply, ← pow_add, hpow_eq, pow_add, Module.End.mul_apply]
    have hshift := map_pow_le_of_shift N W hs
      ((((m : ℤ) + 2 * (j : ℤ)).toNat : ℤ) - 2 * (((m : ℤ) + 2 * (j : ℤ)).toNat + 1) - 1) t
      ⟨_, hu_prim, rfl⟩
    convert hshift using 2; omega
  have horth := orthogonalBilin_monodromyWeightFiltration hN hnd hrefl hinv
    (((m : ℤ) + 2 * (r : ℤ)).toNat : ℤ)
  have hmem_orth : (N ^ (m + r)) ((N ^ j) u'.1) ∈
      Submodule.orthogonalBilin S (W (((m : ℤ) + 2 * (r : ℤ)).toNat : ℤ)) := by
    rw [horth]; convert hmem using 2; omega
  rw [hrefl v'.1 _ ((Submodule.mem_orthogonalBilin.mp hmem_orth) v'.1 v'.2), mul_zero]

/-- Orthogonality of the Lefschetz primitive decomposition under `S_m` (any field `k`):
distinct summands `lefschetzSummand N hN m j` and `lefschetzSummand N hN m r` (`j ≠ r`)
are mutually `S_m`-orthogonal. -/
theorem lefschetzForm_orthogonal_summands {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0)
    (m j r : ℕ) (hjr : j ≠ r)
    {x y : gr (monodromyWeightFiltration N hN) (m : ℤ)}
    (hx : x ∈ lefschetzSummand N hN (m : ℤ) j)
    (hy : y ∈ lefschetzSummand N hN (m : ℤ) r) :
    lefschetzForm hN S hnd hrefl hinv m x y = 0 := by
  rcases lt_or_gt_of_ne hjr with hlt | hgt
  · exact lefschetzForm_orthogonal_lt hN hnd hrefl hinv m j r hlt hx hy
  · have h0 := lefschetzForm_orthogonal_lt hN hnd hrefl hinv m r j hgt hy hx
    obtain ⟨u, rfl⟩ := grMk_surjective _ (m : ℤ) x
    obtain ⟨v, rfl⟩ := grMk_surjective _ (m : ℤ) y
    rw [lefschetzForm_grMk] at h0 ⊢
    rw [bilin_apply_pow_right hinv m u.1 v.1]
    rw [bilin_apply_pow_right hinv m v.1 u.1] at h0
    have h1 : S ((N ^ m) v.1) u.1 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
    have h2 : S u.1 ((N ^ m) v.1) = 0 := hrefl ((N ^ m) v.1) u.1 h1
    have h3 : S ((N ^ m) u.1) v.1 = 0 := by
      have := bilin_apply_pow_right hinv m u.1 v.1
      rw [h2] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
    rw [h3, mul_zero]

/-- Nondegeneracy of the restriction of `S_m` to every Lefschetz summand `N^j(P_{m+2j})`. -/
theorem lefschetzForm_nondegenerate_restrict_summand {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (m j : ℕ) :
    ((lefschetzForm hN S hnd hrefl hinv m).restrict (lefschetzSummand N hN (m : ℤ) j)).Nondegenerate := by
  let Sm := lefschetzForm hN S hnd hrefl hinv m
  have hSm_nd := lefschetzForm_nondegenerate hN S hnd hrefl hinv m
  have hdecomp := lefschetz_primitive_decomposition_nat hN m
  have hsup : ⨆ r : ℕ, lefschetzSummand N hN (m : ℤ) r = ⊤ :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hdecomp).2
  have hleft : ∀ x : lefschetzSummand N hN (m : ℤ) j,
      (∀ y : lefschetzSummand N hN (m : ℤ) j, Sm x.1 y.1 = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    refine hSm_nd.1 x.1 fun y => ?_
    have hy : y ∈ ⨆ r : ℕ, lefschetzSummand N hN (m : ℤ) r := hsup ▸ trivial
    let K : Submodule k (gr (monodromyWeightFiltration N hN) (m : ℤ)) :=
      LinearMap.ker (Sm x.1)
    have hle : (⨆ r : ℕ, lefschetzSummand N hN (m : ℤ) r) ≤ K := iSup_le fun r z hz => by
      change Sm x.1 z = 0
      by_cases hr : r = j
      · subst hr; exact hx ⟨z, hz⟩
      · exact lefschetzForm_orthogonal_summands hN hnd hrefl hinv m j r (Ne.symm hr) x.2 hz
    exact hle hy
  have hright : ∀ y : lefschetzSummand N hN (m : ℤ) j,
      (∀ x : lefschetzSummand N hN (m : ℤ) j, Sm x.1 y.1 = 0) → y = 0 := by
    intro y hy
    apply Subtype.ext
    refine hSm_nd.2 y.1 fun x => ?_
    have hx : x ∈ ⨆ r : ℕ, lefschetzSummand N hN (m : ℤ) r := hsup ▸ trivial
    let K : Submodule k (gr (monodromyWeightFiltration N hN) (m : ℤ)) :=
      LinearMap.ker (Sm.flip y.1)
    have hle : (⨆ r : ℕ, lefschetzSummand N hN (m : ℤ) r) ≤ K := iSup_le fun r z hz => by
      change Sm z y.1 = 0
      by_cases hr : r = j
      · subst hr; exact hy ⟨z, hz⟩
      · exact lefschetzForm_orthogonal_summands hN hnd hrefl hinv m r j hr hz y.2
    exact hle hx
  exact ⟨hleft, hright⟩

/-- In particular, `S_m` restricts to a nondegenerate bilinear form on `P_m`. -/
theorem lefschetzForm_nondegenerate_restrict_primitive {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0) (m : ℕ) :
    ((lefschetzForm hN S hnd hrefl hinv m).restrict (primitiveSubspace N hN m)).Nondegenerate := by
  have h0 := lefschetzForm_nondegenerate_restrict_summand hN hnd hrefl hinv m 0
  have heq : lefschetzSummand N hN (m : ℤ) 0 = primitiveSubspace N hN m := by
    let W := monodromyWeightFiltration N hN
    let hs := monodromyWeightFiltration_maps_le hN
    unfold lefschetzSummand
    rw [dite_eq_left (by omega : 0 ≤ (m : ℤ) + 2 * ((0 : ℕ) : ℤ))]
    have aux : ∀ (r : ℕ) (_ : r = m) (h : (r : ℤ) - 2 * ((0 : ℕ) : ℤ) = (m : ℤ)),
        (primitiveSubspace N hN r).map
          ((grCast W h).toLinearMap.comp (grPow N W hs (r : ℤ) 0)) =
        primitiveSubspace N hN m := by
      rintro r rfl h; ext x
      simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (grPow_zero N W hs (r : ℤ) y).symm ▸ hy,
             fun hx => ⟨x, hx, grPow_zero N W hs (r : ℤ) x⟩⟩
    exact aux _ (by omega) _
  rwa [heq] at h0

/-- Exact isometry sign on primitive summands: for `u, v ∈ gr W (m + 2j)`,
`S_m(N^j u, N^j v) = (-1)^j * S_{m + 2j}(u, v)`. -/
theorem lefschetzForm_grPow_isometry {N : Module.End k V} (hN : IsNilpotent N)
    {S : LinearMap.BilinForm k V}
    (hnd : S.Nondegenerate) (hrefl : S.IsRefl)
    (hinv : ∀ x y : V, S (N x) y + S x (N y) = 0)
    (m j : ℕ)
    (u v : gr (monodromyWeightFiltration N hN) ((m + 2 * j : ℕ) : ℤ)) :
    let W := monodromyWeightFiltration N hN
    let hs := monodromyWeightFiltration_maps_le hN
    let fj := (grCast W (by push_cast; ring :
      ((m + 2 * j : ℕ) : ℤ) - 2 * (j : ℕ) = (m : ℤ))).toLinearMap.comp
        (grPow N W hs ((m + 2 * j : ℕ) : ℤ) j)
    lefschetzForm hN S hnd hrefl hinv m (fj u) (fj v) =
      (-1 : k) ^ j * lefschetzForm hN S hnd hrefl hinv (m + 2 * j) u v := by
  intro W hs fj
  obtain ⟨u', rfl⟩ := grMk_surjective W _ u
  obtain ⟨v', rfl⟩ := grMk_surjective W _ v
  have hfj : ∀ w : W ((m + 2 * j : ℕ) : ℤ),
      fj (grMk W ((m + 2 * j : ℕ) : ℤ) w) =
        grMk W (m : ℤ) ⟨(N ^ j) w.1, by
          have := map_pow_le_of_shift N W hs ((m + 2 * j : ℕ) : ℤ) j ⟨w.1, w.2, rfl⟩
          rwa [show ((m + 2 * j : ℕ) : ℤ) - 2 * (j : ℕ) = (m : ℤ) by push_cast; ring] at this⟩ := by
    intro w; simp only [fj, LinearMap.comp_apply, LinearEquiv.coe_coe, grPow_grMk, grCast_grMk]
  rw [hfj u', hfj v', lefschetzForm_grMk, lefschetzForm_grMk]
  rw [← Module.End.mul_apply, ← pow_add]
  have hstep : ∀ (l : ℕ) (a b : V), S ((N ^ l) a) b = (-1 : k) ^ l * S a ((N ^ l) b) := by
    intro l; induction l with
    | zero => intro _ _; simp
    | succ l ihl =>
      intro a b
      rw [pow_succ', Module.End.mul_apply]
      have h1 : S (N ((N ^ l) a)) b = -S ((N ^ l) a) (N b) :=
        eq_neg_of_add_eq_zero_left (hinv _ _)
      rw [h1, ihl a (N b), pow_succ]
      have hpow : (N ^ l) (N b) = N ((N ^ l) b) := by
        rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
      rw [hpow]; simp only [Module.End.mul_apply]; ring
  rw [hstep j u'.1 ((N ^ (m + j)) v'.1), ← Module.End.mul_apply, ← pow_add,
    show j + (m + j) = m + 2 * j by omega]

end BilinearForms

section CharTwoCounterexample

/-- Symmetric nondegenerate dot product `S(x, y) = x₀ y₀ + x₁ y₁` on `Fin 2 → ZMod 2`. -/
def charTwoSymForm : LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y => x 0 * y 0 + x 1 * y 1)
    (fun x₁ x₂ y => by simp; ring)
    (fun c x y => by simp; ring)
    (fun x y₁ y₂ => by simp; ring)
    (fun c x y => by simp; ring)

/-- Nilpotent endomorphism `N(a, b) = (a + b, a + b)` on `Fin 2 → ZMod 2` (`N^2 = 0`). -/
def charTwoNilpEnd : Module.End (ZMod 2) (Fin 2 → ZMod 2) where
  toFun v := ![v 0 + v 1, v 0 + v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

/-- Characteristic-`2` counterexample showing that `[NeZero (2 : k)]` is necessary for
`lefschetzForm_isAlt_of_isSymm_odd`: on `V = Fin 2 → ZMod 2` with `charTwoSymForm` and
`charTwoNilpEnd`, we have `N^2 = 0` and `S(Nx, y) + S(x, Ny) = 0`, yet `S_1` is not
alternating (`S_1(ē₀, ē₀) = 1 ≠ 0`). -/
theorem charTwo_lefschetzForm_not_isAlt_counterexample :
    ∃ (hN : IsNilpotent charTwoNilpEnd)
      (hnd : charTwoSymForm.Nondegenerate)
      (_hsym : charTwoSymForm.IsSymm)
      (hrefl : charTwoSymForm.IsRefl)
      (hinv : ∀ x y : Fin 2 → ZMod 2,
        charTwoSymForm (charTwoNilpEnd x) y + charTwoSymForm x (charTwoNilpEnd y) = 0),
      ¬ LinearMap.BilinForm.IsAlt
        (lefschetzForm hN charTwoSymForm hnd hrefl hinv 1) := by
  let S := charTwoSymForm
  let N := charTwoNilpEnd
  have hNsq : N ^ 2 = 0 := by
    apply LinearMap.ext; intro v; ext i; fin_cases i <;> simp [sq, N, charTwoNilpEnd] <;> ring_nf <;> rfl
  have hN : IsNilpotent N := ⟨2, hNsq⟩
  have hsym : S.IsSymm := ⟨fun x y => by change x 0 * y 0 + x 1 * y 1 = y 0 * x 0 + y 1 * x 1; ring⟩
  have hnd : S.Nondegenerate := by
    have hleft : S.SeparatingLeft := fun x hx => by
      ext i; fin_cases i
      · have h := hx ![1, 0]; change x 0 * 1 + x 1 * 0 = 0 at h; simpa using h
      · have h := hx ![0, 1]; change x 0 * 0 + x 1 * 1 = 0 at h; simpa using h
    exact ⟨hleft, fun y hy => hleft y fun x => hsym.isRefl x y (hy x)⟩
  have hinv : ∀ x y, S (N x) y + S x (N y) = 0 := by
    intro x y
    change (x 0 + x 1) * y 0 + (x 0 + x 1) * y 1 + (x 0 * (y 0 + y 1) + x 1 * (y 0 + y 1)) = 0
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc (x 0 + x 1) * y 0 + (x 0 + x 1) * y 1 + (x 0 * (y 0 + y 1) + x 1 * (y 0 + y 1))
        = (2 : ZMod 2) * ((x 0 + x 1) * (y 0 + y 1)) := by ring
      _ = 0 := by rw [h2, zero_mul]
  refine ⟨hN, hnd, hsym, hsym.isRefl, hinv, ?_⟩
  intro halt
  have htop : monodromyWeightFiltration N hN 1 = ⊤ :=
    monodromyWeightFiltration_eq_top_of_pow_eq_zero hN hNsq (by omega)
  have hmem : (![1, 0] : Fin 2 → ZMod 2) ∈ monodromyWeightFiltration N hN 1 := by
    rw [htop]; trivial
  have h0 := halt (grMk (monodromyWeightFiltration charTwoNilpEnd hN) ((1 : ℕ) : ℤ) ⟨![1, 0], hmem⟩)
  rw [lefschetzForm_grMk] at h0
  change (1 : ZMod 2) * (1 + 0) + 0 * (1 + 0) = 0 at h0
  norm_num at h0

end CharTwoCounterexample

end TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration
