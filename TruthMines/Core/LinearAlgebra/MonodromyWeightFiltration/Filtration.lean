/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.Nilpotent.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Monodromy Weight Filtration of a Nilpotent Endomorphism

This module develops the existence, uniqueness, explicit formulas, support bounds,
direct-sum compatibility, functoriality, and scalar invariance of Deligne's monodromy
weight filtration over an arbitrary field `k` (P. Deligne, *La conjecture de Weil. II*,
Publ. Math. IHÉS 52 (1980), Prop. 1.6.1 and §1.6.2; C. A. M. Peters and J. H. M. Steenbrink,
*Mixed Hodge Structures*, Springer (2008), §11.1.3).

## Main definitions

* `gr W i`: the `i`-th associated graded quotient `W i ⧸ (W (i - 1)).comap (W i).subtype`.
* `grPow N W hshift i m`: the induced linear map `gr W i →ₗ[k] gr W (i - 2 * m)` for `N ^ m`.
* `IsMonodromyWeightFiltration N W`: predicate asserting that a finite ascending `ℤ`-filtration
  `W` is a monodromy weight filtration for `N` centered at `0`.
* `IsMonodromyWeightFiltrationCentered N w W`: the version centered at an arbitrary `w : ℤ`.
* `monodromyWeightFiltration N hN`: the unique monodromy weight filtration of a nilpotent
  endomorphism `N : Module.End k V` on a finite-dimensional vector space `V`.

## Main results

* `nilpotent_cyclic_decomposition`: every finite-dimensional `(V, N)` with `N` nilpotent
  decomposes as a finite internal direct sum of `N`-invariant cyclic (Jordan-block) subspaces.
* `existsUnique_monodromyWeightFiltration`: existence and uniqueness of the monodromy weight
  filtration centered at `0` (Deligne, *Weil II*, Prop. 1.6.1), and
  `existsUnique_monodromyWeightFiltrationCentered` for any center `w : ℤ`.
* Support bounds: `monodromyWeightFiltration_eq_bot_of_pow_eq_zero`,
  `monodromyWeightFiltration_neg_eq_range`, `monodromyWeightFiltration_sub_one_eq_ker`,
  `monodromyWeightFiltration_eq_top_of_pow_eq_zero`.
* Closed-form formulas: `monodromyWeightFiltration_eq_iSup_ker_inf_range`,
  `monodromyWeightFiltration_eq_iSup_ker_inf_range_single`, and
  `monodromyWeightFiltration_eq_iInf_ker_sup_range`.
* Compatibility and invariance: `monodromyWeightFiltration_prod`,
  `map_monodromyWeightFiltration_le`, `map_monodromyWeightFiltration_eq_of_equiv`,
  `monodromyWeightFiltration_smul`, `monodromyWeightFiltration_neg`.
* Sharpness counterexamples: `nonStrictness_inclusion_counterexample` and
  `nonStrictness_projection_counterexample` showing intertwining maps need not be strict.
-/

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration

section AssociatedGraded

variable {k V V₁ V₂ : Type*} [Field k]
  [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂]

/-- The `i`-th associated graded quotient `W i / (W i ∩ W (i - 1))` of an ascending
`ℤ`-filtration `W : ℤ → Submodule k V`. When `W` is monotone, this is `W i / W (i - 1)`. -/
abbrev gr (W : ℤ → Submodule k V) (i : ℤ) : Type _ :=
  W i ⧸ (W (i - 1)).comap (W i).subtype

/-- Canonical projection from `W i` to `gr W i`. -/
def grMk (W : ℤ → Submodule k V) (i : ℤ) : W i →ₗ[k] gr W i :=
  Submodule.mkQ ((W (i - 1)).comap (W i).subtype)

@[simp]
lemma grMk_eq_zero_iff (W : ℤ → Submodule k V) (i : ℤ) (x : W i) :
    grMk W i x = 0 ↔ (x : V) ∈ W (i - 1) := by
  simp [grMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

lemma grMk_surjective (W : ℤ → Submodule k V) (i : ℤ) :
    Function.Surjective (grMk W i) :=
  Submodule.mkQ_surjective _

lemma gr_hom_ext {W : ℤ → Submodule k V} {i : ℤ} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : gr W i →ₗ[k] M} (h : ∀ x : W i, f (grMk W i x) = g (grMk W i x)) : f = g := by
  apply LinearMap.ext; intro y
  obtain ⟨x, rfl⟩ := grMk_surjective W i y
  exact h x

/-- Transport equivalence between `gr W i` and `gr W j` along an index equality `i = j`. -/
def grCast (W : ℤ → Submodule k V) {i j : ℤ} (h : i = j) : gr W i ≃ₗ[k] gr W j :=
  h ▸ LinearEquiv.refl k (gr W i)

@[simp]
lemma grCast_rfl (W : ℤ → Submodule k V) (i : ℤ) :
    grCast W (rfl : i = i) = LinearEquiv.refl k (gr W i) := rfl

@[simp]
lemma grCast_grMk (W : ℤ → Submodule k V) {i j : ℤ} (h : i = j) (x : W i) :
    grCast W h (grMk W i x) = grMk W j ⟨x.1, h ▸ x.2⟩ := by
  subst h; rfl

/-- Linear map induced on associated graded pieces by a linear map `f : V₁ →ₗ[k] V₂`
carrying `W₁ i₁` into `W₂ i₂` and `W₁ (i₁ - 1)` into `W₂ (i₂ - 1)`. -/
def grMap {W₁ : ℤ → Submodule k V₁} {W₂ : ℤ → Submodule k V₂}
    (f : V₁ →ₗ[k] V₂) (i₁ i₂ : ℤ)
    (hi : (W₁ i₁).map f ≤ W₂ i₂)
    (hpred : (W₁ (i₁ - 1)).map f ≤ W₂ (i₂ - 1)) :
    gr W₁ i₁ →ₗ[k] gr W₂ i₂ :=
  Submodule.mapQ
    ((W₁ (i₁ - 1)).comap (W₁ i₁).subtype)
    ((W₂ (i₂ - 1)).comap (W₂ i₂).subtype)
    (f.restrict fun x hx => hi ⟨x, hx, rfl⟩)
    (by
      intro x hx
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.restrict_apply] at hx ⊢
      exact hpred ⟨x.1, hx, rfl⟩)

@[simp]
lemma grMap_grMk {W₁ : ℤ → Submodule k V₁} {W₂ : ℤ → Submodule k V₂}
    (f : V₁ →ₗ[k] V₂) (i₁ i₂ : ℤ)
    (hi : (W₁ i₁).map f ≤ W₂ i₂)
    (hpred : (W₁ (i₁ - 1)).map f ≤ W₂ (i₂ - 1))
    (x : W₁ i₁) :
    grMap f i₁ i₂ hi hpred (grMk W₁ i₁ x) =
      grMk W₂ i₂ ⟨f x.1, hi ⟨x.1, x.2, rfl⟩⟩ := rfl

lemma grMap_id (W : ℤ → Submodule k V) (i : ℤ)
    (hi : (W i).map (LinearMap.id : V →ₗ[k] V) ≤ W i)
    (hpred : (W (i - 1)).map (LinearMap.id : V →ₗ[k] V) ≤ W (i - 1)) :
    grMap (LinearMap.id : V →ₗ[k] V) i i hi hpred = LinearMap.id :=
  gr_hom_ext fun _ => rfl

lemma map_pow_le_of_shift (N : Module.End k V) (W : ℤ → Submodule k V)
    (hshift : ∀ i : ℤ, (W i).map N ≤ W (i - 2)) (i : ℤ) (m : ℕ) :
    (W i).map (N ^ m) ≤ W (i - 2 * m) := by
  induction m with
  | zero =>
    rintro y ⟨x, hx, rfl⟩
    simpa using hx
  | succ m ih =>
    rintro y ⟨x, hx, rfl⟩
    rw [pow_succ', Module.End.mul_apply]
    have h1 : (N ^ m) x ∈ W (i - 2 * m) := ih ⟨x, hx, rfl⟩
    have h2 : N ((N ^ m) x) ∈ W (i - 2 * m - 2) := hshift (i - 2 * m) ⟨_, h1, rfl⟩
    convert h2 using 2
    push_cast; ring

/-- The linear map `gr W i →ₗ[k] gr W (i - 2 * m)` induced by `N ^ m` when `N` shifts `W`
by `-2`. -/
def grPow (N : Module.End k V) (W : ℤ → Submodule k V)
    (hshift : ∀ i : ℤ, (W i).map N ≤ W (i - 2)) (i : ℤ) (m : ℕ) :
    gr W i →ₗ[k] gr W (i - 2 * m) :=
  grMap (N ^ m) i (i - 2 * m)
    (map_pow_le_of_shift N W hshift i m)
    (by
      have h := map_pow_le_of_shift N W hshift (i - 1) m
      convert h using 2
      ring)

@[simp]
lemma grPow_grMk (N : Module.End k V) (W : ℤ → Submodule k V)
    (hshift : ∀ i : ℤ, (W i).map N ≤ W (i - 2)) (i : ℤ) (m : ℕ) (x : W i) :
    grPow N W hshift i m (grMk W i x) =
      grMk W (i - 2 * m) ⟨(N ^ m) x.1, map_pow_le_of_shift N W hshift i m ⟨x.1, x.2, rfl⟩⟩ :=
  rfl

lemma grMk_val_eq (W : ℤ → Submodule k V) {i : ℤ} {x y : W i} (h : x.1 = y.1) :
    grMk W i x = grMk W i y :=
  congrArg (grMk W i) (Subtype.ext h)

lemma grMk_eq_grMk_iff (W : ℤ → Submodule k V) (i : ℤ) (x y : W i) :
    grMk W i x = grMk W i y ↔ x.1 - y.1 ∈ W (i - 1) := by
  rw [← sub_eq_zero, ← map_sub, grMk_eq_zero_iff]; rfl

lemma grPow_zero (N : Module.End k V) (W : ℤ → Submodule k V)
    (hshift : ∀ i : ℤ, (W i).map N ≤ W (i - 2)) (i : ℤ) (x : gr W i) :
    grCast W (by ring : i - 2 * (0 : ℕ) = i) (grPow N W hshift i 0 x) = x := by
  obtain ⟨v, rfl⟩ := grMk_surjective W i x
  rw [grPow_grMk, grCast_grMk]
  exact grMk_val_eq W (by simp)

lemma grPow_comp_grPow (N : Module.End k V) (W : ℤ → Submodule k V)
    (hshift : ∀ i : ℤ, (W i).map N ≤ W (i - 2)) (i : ℤ) (a b : ℕ) (x : gr W i) :
    grCast W (by ring : i - 2 * a - 2 * b = i - 2 * (a + b))
      (grPow N W hshift (i - 2 * a) b (grPow N W hshift i a x)) =
      grPow N W hshift i (a + b) x := by
  obtain ⟨v, rfl⟩ := grMk_surjective W i x
  rw [grPow_grMk, grPow_grMk, grCast_grMk, grPow_grMk]
  exact grMk_val_eq W (by dsimp only; rw [add_comm a b, pow_add, Module.End.mul_apply])

lemma grPow_eq_zero_of_pow_eq_zero (N : Module.End k V) (W : ℤ → Submodule k V)
    (hshift : ∀ i : ℤ, (W i).map N ≤ W (i - 2)) (i : ℤ) (m : ℕ) (hNm : N ^ m = 0) :
    grPow N W hshift i m = 0 :=
  gr_hom_ext fun v => by simp [grPow_grMk, hNm]

lemma subsingleton_gr_of_eq (W : ℤ → Submodule k V) (i : ℤ) (h : W i = W (i - 1)) :
    Subsingleton (gr W i) := by
  refine Submodule.Quotient.subsingleton_iff.mpr ?_
  ext x
  exact ⟨fun _ => trivial, fun _ => by show x.1 ∈ W (i - 1); rw [← h]; exact x.2⟩

lemma eq_of_subsingleton_gr (W : ℤ → Submodule k V) (hmono : Monotone W) (i : ℤ)
    (h : Subsingleton (gr W i)) : W i = W (i - 1) := by
  apply le_antisymm
  · intro x hx
    exact (grMk_eq_zero_iff W i ⟨x, hx⟩).mp (Subsingleton.elim _ _)
  · exact hmono (by linarith)

/-- A finite ascending `ℤ`-filtration `W : ℤ → Submodule k V` is a monodromy weight filtration
for `N : Module.End k V` (centered at `0`) if `N(W i) ≤ W (i - 2)` for all `i : ℤ` and the
induced map `grPow N W maps_le m m : gr W m →ₗ[k] gr W (-m)` is bijective for every `m : ℕ`
(Deligne, *Weil II*, Prop. 1.6.1). -/
structure IsMonodromyWeightFiltration (N : Module.End k V) (W : ℤ → Submodule k V) : Prop where
  mono : Monotone W
  exists_bot : ∃ a : ℤ, ∀ i ≤ a, W i = ⊥
  exists_top : ∃ b : ℤ, ∀ i ≥ b, W i = ⊤
  maps_le : ∀ i : ℤ, (W i).map N ≤ W (i - 2)
  bijective_grPow : ∀ m : ℕ, Function.Bijective (grPow N W maps_le (m : ℤ) m)

/-- A finite ascending `ℤ`-filtration `W` is a monodromy weight filtration for `N` centered
at `w : ℤ` if its shift `i ↦ W (i + w)` is a monodromy weight filtration centered at `0`. -/
def IsMonodromyWeightFiltrationCentered (N : Module.End k V) (w : ℤ)
    (W : ℤ → Submodule k V) : Prop :=
  IsMonodromyWeightFiltration N (fun i => W (i + w))

/-- Transport equivalence between `gr (fun i => W (i + w)) i` and `gr W (i + w)`. -/
private def grShiftEquiv (W : ℤ → Submodule k V) (w i : ℤ) :
    gr (fun j => W (j + w)) i ≃ₗ[k] gr W (i + w) :=
  { toFun := Submodule.mapQ _ _ LinearMap.id (fun x hx => by
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.id_apply] at hx ⊢
      convert hx using 2; ring)
    invFun := Submodule.mapQ _ _ LinearMap.id (fun x hx => by
      simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.id_apply] at hx ⊢
      convert hx using 2; ring)
    left_inv := fun q => by
      obtain ⟨x, rfl⟩ := grMk_surjective _ _ q; rfl
    right_inv := fun q => by
      obtain ⟨x, rfl⟩ := grMk_surjective _ _ q; rfl
    map_add' := map_add _
    map_smul' := map_smul _ }

/-- Explicit characterization of `IsMonodromyWeightFiltrationCentered`. -/
theorem isMonodromyWeightFiltrationCentered_iff (N : Module.End k V) (w : ℤ)
    (W : ℤ → Submodule k V) :
    IsMonodromyWeightFiltrationCentered N w W ↔
      Monotone W ∧
      (∃ a : ℤ, ∀ i ≤ a, W i = ⊥) ∧
      (∃ b : ℤ, ∀ i ≥ b, W i = ⊤) ∧
      ∃ hshift : ∀ i : ℤ, (W i).map N ≤ W (i - 2),
        ∀ m : ℕ, Function.Bijective (grPow N W hshift (w + m) m) := by
  constructor
  · intro h
    have hshift : ∀ i : ℤ, (W i).map N ≤ W (i - 2) := fun i => by
      have := h.maps_le (i - w)
      have h1 : i - w + w = i := by ring
      have h2 : i - w - 2 + w = i - 2 := by ring
      simpa [h1, h2] using this
    refine ⟨fun i j hij => by simpa using h.mono (show i - w ≤ j - w by linarith),
      let ⟨a, ha⟩ := h.exists_bot; ⟨a + w, fun i hi => by simpa using ha (i - w) (by linarith)⟩,
      let ⟨b, hb⟩ := h.exists_top; ⟨b + w, fun i hi => by simpa using hb (i - w) (by linarith)⟩,
      hshift, fun m => ?_⟩
    let e1 := (grShiftEquiv W w m).trans (grCast W (by ring : (m : ℤ) + w = w + m))
    let e2 := (grShiftEquiv W w ((m : ℤ) - 2 * m)).trans
      (grCast W (by ring : (m : ℤ) - 2 * m + w = w + m - 2 * m))
    have hcomm : ∀ x, grPow N W hshift (w + m) m (e1 x) =
        e2 (grPow N (fun i => W (i + w)) h.maps_le m m x) := by
      intro x
      obtain ⟨v, rfl⟩ := grMk_surjective _ _ x
      change grPow N W hshift (w + m) m (grCast W _ (grMk W _ _)) =
        grCast W _ (grMk W _ _)
      rw [grCast_grMk, grPow_grMk, grCast_grMk]
      rfl
    have hcomp : Function.Bijective (grPow N W hshift (w + m) m ∘ e1) := by
      have : grPow N W hshift (w + m) m ∘ e1 =
          e2 ∘ grPow N (fun i => W (i + w)) h.maps_le m m := funext hcomm
      rw [this]
      exact e2.bijective.comp (h.bijective_grPow m)
    have heq : ⇑(grPow N W hshift (w + m) m) =
        (grPow N W hshift (w + m) m ∘ e1) ∘ e1.symm := funext fun y => by simp
    rw [heq]
    exact hcomp.comp e1.symm.bijective
  · rintro ⟨hmono, ⟨a, ha⟩, ⟨b, hb⟩, hshift, hbij⟩
    have hshift' : ∀ i : ℤ, (W (i + w)).map N ≤ W (i - 2 + w) := fun i => by
      have := hshift (i + w)
      have heq : i + w - 2 = i - 2 + w := by ring
      simpa [heq] using this
    refine ⟨fun i j hij => hmono (by linarith),
      ⟨a - w, fun i hi => ha (i + w) (by linarith)⟩,
      ⟨b - w, fun i hi => hb (i + w) (by linarith)⟩,
      hshift', fun m => ?_⟩
    let e1 := (grShiftEquiv W w m).trans (grCast W (by ring : (m : ℤ) + w = w + m))
    let e2 := (grShiftEquiv W w ((m : ℤ) - 2 * m)).trans
      (grCast W (by ring : (m : ℤ) - 2 * m + w = w + m - 2 * m))
    have hcomm : ∀ x, e2 (grPow N (fun i => W (i + w)) hshift' m m x) =
        grPow N W hshift (w + m) m (e1 x) := by
      intro x
      obtain ⟨v, rfl⟩ := grMk_surjective _ _ x
      change grCast W _ (grMk W _ _) =
        grPow N W hshift (w + m) m (grCast W _ (grMk W _ _))
      rw [grCast_grMk, grCast_grMk, grPow_grMk]
      rfl
    have hcomp : Function.Bijective (e2 ∘ grPow N (fun i => W (i + w)) hshift' m m) := by
      have : e2 ∘ grPow N (fun i => W (i + w)) hshift' m m =
          grPow N W hshift (w + m) m ∘ e1 := funext hcomm
      rw [this]
      exact (hbij m).comp e1.bijective
    have heq : ⇑(grPow N (fun i => W (i + w)) hshift' m m) =
        e2.symm ∘ (e2 ∘ grPow N (fun i => W (i + w)) hshift' m m) := funext fun y => by simp
    rw [heq]
    exact e2.symm.bijective.comp hcomp

end AssociatedGraded

section CyclicDecomposition

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- If `N ^ d = 0` and `N ^ (d - 1) v ≠ 0` with `d ≥ 1`, then `v, N v, ..., N ^ (d - 1) v`
are linearly independent. -/
private lemma linearIndependent_orbit {N : Module.End k V} {d : ℕ} (hd : 0 < d)
    (hNd : N ^ d = 0) {v : V} (hv : (N ^ (d - 1)) v ≠ 0) :
    LinearIndependent k (fun r : Fin d => (N ^ (r : ℕ)) v) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  have hex : ∃ r : ℕ, ∃ hr : r < d, c ⟨r, hr⟩ ≠ 0 := by
    obtain ⟨⟨r, hr⟩, hcr⟩ := hne; exact ⟨r, hr, hcr⟩
  let r0 := Nat.find hex
  obtain ⟨hr0, hcr0⟩ := Nat.find_spec hex
  have hmin : ∀ r : Fin d, (r : ℕ) < r0 → c r = 0 := fun r hr => by
    by_contra h; exact Nat.find_min hex hr ⟨r.isLt, h⟩
  have happ : (N ^ (d - 1 - r0)) (∑ r : Fin d, c r • (N ^ (r : ℕ)) v) = 0 := by
    rw [hc, map_zero]
  rw [map_sum] at happ
  have hterm : ∀ r : Fin d,
      (N ^ (d - 1 - r0)) (c r • (N ^ (r : ℕ)) v) =
        if r = ⟨r0, hr0⟩ then c ⟨r0, hr0⟩ • (N ^ (d - 1)) v else 0 := by
    intro r
    rw [map_smul]
    by_cases hlt : (r : ℕ) < r0
    · have : r ≠ ⟨r0, hr0⟩ := fun h => by have h' := congrArg Fin.val h; dsimp only at h'; omega
      simp [this, hmin r hlt]
    · by_cases heq : (r : ℕ) = r0
      · have hreq : r = ⟨r0, hr0⟩ := Fin.ext heq
        rw [ite_eq_left hreq, hreq]
        congr 1; rw [← Module.End.mul_apply, ← pow_add]; congr 2; omega
      · have hreq : r ≠ ⟨r0, hr0⟩ := fun h => heq (congrArg Fin.val h)
        rw [ite_eq_right hreq]
        have hsub : d - 1 - r0 + (r : ℕ) = (d - 1 - r0 + (r : ℕ) - d) + d := by omega
        have hpow : (N ^ (d - 1 - r0)) ((N ^ (r : ℕ)) v) = 0 := by
          rw [← Module.End.mul_apply, ← pow_add, hsub, pow_add, hNd, mul_zero]; rfl
        simp [hpow]
  simp_rw [hterm] at happ
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
  exact (smul_eq_zero.mp happ).elim hcr0 hv

/-- Existence of a complementary `N`-invariant subspace to a maximal-length cyclic block. -/
private lemma exists_cyclic_complement [FiniteDimensional k V]
    {N : Module.End k V} {d : ℕ} (hd : 0 < d) (hNd : N ^ d = 0)
    {v : V} (hv : (N ^ (d - 1)) v ≠ 0) :
    ∃ U : Submodule k V,
      U.map N ≤ U ∧
      IsCompl (Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v)) U := by
  let C : Submodule k V := Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v)
  have hlin : LinearIndependent k (fun r : Fin d => (N ^ (r : ℕ)) v) :=
    linearIndependent_orbit hd hNd hv
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V, φ ((N ^ (d - 1)) v) = 1 := by
    have hli : LinearIndependent k (fun _ : Unit => (N ^ (d - 1)) v) :=
      linearIndependent_unique_iff.mpr hv
    let S : Submodule k V := Submodule.span k (Set.range fun _ : Unit => (N ^ (d - 1)) v)
    let bS : Module.Basis Unit k S := Module.Basis.span hli
    let ψ : S →ₗ[k] k := bS.coord ()
    obtain ⟨φ, hφ⟩ := ψ.exists_extend
    refine ⟨φ, ?_⟩
    have hmem : (N ^ (d - 1)) v ∈ S := Submodule.subset_span ⟨(), rfl⟩
    have h1 : φ (bS ()) = ψ (bS ()) := LinearMap.congr_fun hφ (bS ())
    have hval : (bS () : V) = (N ^ (d - 1)) v := congrArg Subtype.val (Module.Basis.span_apply hli ())
    have hcomp : φ.comp S.subtype (bS ()) = φ (bS ()) := rfl
    have hψ : ψ (bS ()) = 1 := by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    have := LinearMap.congr_fun hφ (bS ())
    simpa [LinearMap.comp_apply, hval, hψ] using this
  let U : Submodule k V := ⨅ j : Fin d, LinearMap.ker (φ.comp (N ^ (j : ℕ)))
  have hU_inv : U.map N ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    change N x ∈ U
    have hx' : x ∈ U := hx
    rw [Submodule.mem_iInf] at hx' ⊢
    intro j
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    change φ ((N ^ (j : ℕ)) (N x)) = 0
    rw [← Module.End.mul_apply, ← pow_succ]
    by_cases hj : (j : ℕ) + 1 < d
    · exact hx' ⟨(j : ℕ) + 1, hj⟩
    · have heq : (j : ℕ) + 1 = d := by omega
      rw [heq, hNd]; simp
  have hdisj : Disjoint C U := by
    classical
    rw [Submodule.disjoint_def]
    intro x hxC hxU
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hxC
    suffices ∀ r : Fin d, c r = 0 by simp [this]
    by_contra hne'; push Not at hne'
    have hex : ∃ r : ℕ, ∃ hr : r < d, c ⟨r, hr⟩ ≠ 0 := by
      obtain ⟨⟨r, hr⟩, hcr⟩ := hne'; exact ⟨r, hr, hcr⟩
    let r0 := Nat.find hex
    obtain ⟨hr0, hcr0⟩ := Nat.find_spec hex
    have hmin : ∀ r : Fin d, (r : ℕ) < r0 → c r = 0 := fun r hr => by
      by_contra h; exact Nat.find_min hex hr ⟨r.isLt, h⟩
    let j0 : Fin d := ⟨d - 1 - r0, by omega⟩
    rw [Submodule.mem_iInf] at hxU
    have happ := hxU j0
    rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sum, map_sum] at happ
    have hterm : ∀ r : Fin d,
        φ ((N ^ (j0 : ℕ)) (c r • (N ^ (r : ℕ)) v)) =
          if r = ⟨r0, hr0⟩ then c ⟨r0, hr0⟩ else 0 := by
      intro r
      rw [map_smul, map_smul]
      by_cases hlt : (r : ℕ) < r0
      · have hreq : r ≠ ⟨r0, hr0⟩ := fun h => by have h' := congrArg Fin.val h; dsimp only at h'; omega
        simp [hreq, hmin r hlt]
      · by_cases heq : (r : ℕ) = r0
        · have hreq : r = ⟨r0, hr0⟩ := Fin.ext heq
          rw [ite_eq_left hreq, hreq]
          have hpow : (N ^ (j0 : ℕ)) ((N ^ r0) v) = (N ^ (d - 1)) v := by
            rw [← Module.End.mul_apply, ← pow_add]; congr 2
            change d - 1 - r0 + r0 = d - 1; omega
          rw [hpow, hφ, smul_eq_mul, mul_one]
        · have hreq : r ≠ ⟨r0, hr0⟩ := fun h => heq (congrArg Fin.val h)
          rw [ite_eq_right hreq]
          have hsub : (j0 : ℕ) + (r : ℕ) = ((j0 : ℕ) + (r : ℕ) - d) + d := by
            change d - 1 - r0 + (r : ℕ) = (d - 1 - r0 + (r : ℕ) - d) + d; omega
          have hpow : (N ^ (j0 : ℕ)) ((N ^ (r : ℕ)) v) = 0 := by
            rw [← Module.End.mul_apply, ← pow_add, hsub, pow_add, hNd, mul_zero]; rfl
          simp [hpow]
    simp_rw [hterm] at happ
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
    exact hcr0 happ
  have hfinC : Module.finrank k C = d := by rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hfinU : Module.finrank k V ≤ Module.finrank k U + d := by
    let Φ : V →ₗ[k] (Fin d → k) := LinearMap.pi fun j : Fin d => φ.comp (N ^ (j : ℕ))
    have hker : LinearMap.ker Φ = U := by ext x; simp [Φ, U, funext_iff]
    have hrank := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hker] at hrank
    have hle : Module.finrank k (LinearMap.range Φ) ≤ d :=
      (Submodule.finrank_le _).trans_eq (by simp)
    omega
  have hcod : C ⊔ U = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq C U
    rw [hdisj.eq_bot, finrank_bot, add_zero, hfinC] at hsum
    have hle : Module.finrank k ↥(C ⊔ U) ≤ Module.finrank k V := Submodule.finrank_le _
    have hVle : Module.finrank k V ≤ Module.finrank k U + d := hfinU
    omega
  exact ⟨U, hU_inv, hdisj, codisjoint_iff.mpr hcod⟩

/-- Nilpotent cyclic (Jordan-block) decomposition over an arbitrary field `k`:
every finite-dimensional vector space equipped with a nilpotent endomorphism `N` decomposes
as a finite internal direct sum of `N`-invariant cyclic subspaces. -/
theorem nilpotent_cyclic_decomposition [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) :
    ∃ (s : ℕ) (d : Fin s → ℕ) (v : Fin s → V),
      (∀ i, 0 < d i) ∧
      (∀ i, (N ^ d i) (v i) = 0) ∧
      (∀ i, LinearIndependent k (fun r : Fin (d i) => (N ^ (r : ℕ)) (v i))) ∧
      (∀ i, (Submodule.span k (Set.range fun r : Fin (d i) => (N ^ (r : ℕ)) (v i))).map N ≤
        Submodule.span k (Set.range fun r : Fin (d i) => (N ^ (r : ℕ)) (v i))) ∧
      DirectSum.IsInternal (fun i =>
        Submodule.span k (Set.range fun r : Fin (d i) => (N ^ (r : ℕ)) (v i))) := by
  suffices h : ∀ n : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module k W] [FiniteDimensional k W],
      Module.finrank k W ≤ n → ∀ {M : Module.End k W}, IsNilpotent M →
      ∃ (s : ℕ) (d : Fin s → ℕ) (v : Fin s → W),
        (∀ i, 0 < d i) ∧
        (∀ i, (M ^ d i) (v i) = 0) ∧
        (∀ i, LinearIndependent k (fun r : Fin (d i) => (M ^ (r : ℕ)) (v i))) ∧
        (∀ i, (Submodule.span k (Set.range fun r : Fin (d i) => (M ^ (r : ℕ)) (v i))).map M ≤
          Submodule.span k (Set.range fun r : Fin (d i) => (M ^ (r : ℕ)) (v i))) ∧
        DirectSum.IsInternal (fun i =>
          Submodule.span k (Set.range fun r : Fin (d i) => (M ^ (r : ℕ)) (v i))) by
    exact h (Module.finrank k V) V le_rfl hN
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ hfin M hM
    by_cases hsub : Subsingleton W
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, ?_⟩
      exact ⟨fun x y _ => Subsingleton.elim x y, fun w => ⟨0, Subsingleton.elim _ _⟩⟩
    · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
      let d0 := Nat.find hM
      have hMd0 : M ^ d0 = 0 := Nat.find_spec hM
      have hd0_pos : 0 < d0 := by
        by_contra h0
        have heq : d0 = 0 := by omega
        rw [heq, pow_zero] at hMd0
        obtain ⟨w, hw⟩ := exists_ne (0 : W)
        exact hw (by change (1 : Module.End k W) w = 0; rw [hMd0]; rfl)
      have hprev_ne : M ^ (d0 - 1) ≠ 0 := fun h0 =>
        Nat.find_min hM (by omega : d0 - 1 < d0) h0
      obtain ⟨v0, hv0⟩ : ∃ v : W, (M ^ (d0 - 1)) v ≠ 0 := by
        by_contra h; push Not at h; exact hprev_ne (LinearMap.ext h)
      let C0 : Submodule k W := Submodule.span k (Set.range fun r : Fin d0 => (M ^ (r : ℕ)) v0)
      have hlin0 : LinearIndependent k (fun r : Fin d0 => (M ^ (r : ℕ)) v0) :=
        linearIndependent_orbit hd0_pos hMd0 hv0
      have hC0_inv : C0.map M ≤ C0 := by
        rintro _ ⟨x, hx, rfl⟩
        induction hx using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨r, rfl⟩
          rw [← Module.End.mul_apply, ← pow_succ']
          by_cases hr : (r : ℕ) + 1 < d0
          · exact Submodule.subset_span ⟨⟨(r : ℕ) + 1, hr⟩, rfl⟩
          · have heq : (r : ℕ) + 1 = d0 := by omega
            rw [heq, hMd0]; exact Submodule.zero_mem _
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
      obtain ⟨U, hU_inv, hcompl⟩ := exists_cyclic_complement hd0_pos hMd0 hv0
      let MU : Module.End k U := M.restrict fun x hx => hU_inv ⟨x, hx, rfl⟩
      have hpow_U : ∀ (m : ℕ) (x : U), ((MU ^ m) x : W) = (M ^ m) (x : W) := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro x; rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
          change M ((MU ^ m) x : W) = M ((M ^ m) (x : W)); rw [ihm]
      have hMU_nilp : IsNilpotent MU :=
        ⟨d0, LinearMap.ext fun x => Subtype.ext (by rw [hpow_U, hMd0]; rfl)⟩
      have hfinC0 : Module.finrank k C0 = d0 := by rw [finrank_span_eq_card hlin0, Fintype.card_fin]
      have hfinU_lt : Module.finrank k U < n := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq C0 U
        rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot,
          add_zero, hfinC0] at hsum
        omega
      obtain ⟨s, dU, vU, hdU_pos, hMU_zero, hlinU, hinvU, hintU⟩ :=
        ih (Module.finrank k U) hfinU_lt U le_rfl hMU_nilp
      let d : Fin (s + 1) → ℕ := Fin.cons d0 dU
      let v : Fin (s + 1) → W := Fin.cons v0 (fun i => (vU i : W))
      let C : Fin (s + 1) → Submodule k W := fun i =>
        Submodule.span k (Set.range fun r : Fin (d i) => (M ^ (r : ℕ)) (v i))
      let CU : Fin s → Submodule k U := fun i =>
        Submodule.span k (Set.range fun r : Fin (dU i) => (MU ^ (r : ℕ)) (vU i))
      have hC_succ : ∀ i : Fin s, C i.succ = (CU i).map U.subtype := by
        intro i
        simp only [C, CU, d, v, Fin.cons_succ, Submodule.map_span]
        congr 1; ext w; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Submodule.coe_subtype, hpow_U]
        exact ⟨fun ⟨y, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy⟩⟩
      have hCU_le : ∀ j : Fin s, C j.succ ≤ U := fun j => by
        rw [hC_succ j]; exact Submodule.map_subtype_le U (CU j)
      refine ⟨s + 1, d, v, fun i => Fin.cases hd0_pos hdU_pos i, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases ?_ (fun j => ?_) i
        · simpa [d, v] using congrArg (fun f : Module.End k W => f v0) hMd0
        · simp only [d, v, Fin.cons_succ]; rw [← hpow_U, hMU_zero j]; rfl
      · intro i; refine Fin.cases hlin0 (fun j => ?_) i
        simp only [d, v, Fin.cons_succ]
        have hcomp : (fun r : Fin (dU j) => (M ^ (r : ℕ)) (vU j : W)) =
            U.subtype ∘ (fun r : Fin (dU j) => (MU ^ (r : ℕ)) (vU j)) :=
          funext fun r => (hpow_U r (vU j)).symm
        exact (hcomp ▸ (hlinU j).map' U.subtype (Submodule.ker_subtype U))
      · intro i; refine Fin.cases hC0_inv (fun j => ?_) i
        change (C j.succ).map M ≤ C j.succ
        rw [hC_succ j]
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨MU x, hinvU j ⟨x, hx, rfl⟩, rfl⟩
      · refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top C).mpr ⟨?_, ?_⟩
        · rw [iSupIndep_def]
          intro i; refine Fin.cases ?_ (fun j' => ?_) i
          · exact hcompl.disjoint.mono_right (iSup₂_le fun j hj => by
              cases j using Fin.cases with
              | zero => exact absurd rfl hj
              | succ j' => exact hCU_le j')
          · have hUind :=
              ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top CU).mp hintU).1
            have hdisjU := iSupIndep_def.mp hUind j'
            rw [Submodule.disjoint_def]
            intro w hw1 hw2
            have hsplit : (⨆ (t : Fin (s + 1)) (_ : t ≠ j'.succ), C t) =
                C0 ⊔ (⨆ (t : Fin s) (_ : t ≠ j'), C t.succ) := by
              apply le_antisymm
              · refine iSup₂_le fun t ht => ?_
                cases t using Fin.cases with
                | zero => exact le_sup_left
                | succ t' =>
                  exact le_trans (le_iSup₂_of_le t' (fun h => ht (congrArg Fin.succ h)) le_rfl)
                    le_sup_right
              · refine sup_le (le_iSup₂_of_le 0 (Fin.succ_ne_zero j').symm le_rfl)
                  (iSup₂_le fun t' ht' =>
                    le_iSup₂_of_le t'.succ (fun h => ht' (Fin.succ_injective _ h)) le_rfl)
            rw [hsplit, Submodule.mem_sup] at hw2
            obtain ⟨c0, hc0, u', hu', hsum⟩ := hw2
            have hc0U : c0 ∈ U := by
              have : c0 = w - u' := by rw [← hsum]; abel
              rw [this]; exact U.sub_mem (hCU_le j' hw1) ((iSup₂_le fun t' _ => hCU_le t') hu')
            have hc0_zero : c0 = 0 := Submodule.disjoint_def.mp hcompl.disjoint c0 hc0 hc0U
            rw [hc0_zero, zero_add] at hsum; subst hsum
            rw [hC_succ j'] at hw1; rcases hw1 with ⟨u1, hu1, hu1eq⟩
            have hmap : (⨆ (t : Fin s) (_ : t ≠ j'), C t.succ) =
                (⨆ (t : Fin s) (_ : t ≠ j'), CU t).map U.subtype := by
              simp_rw [hC_succ, Submodule.map_iSup]
            rw [hmap] at hu'; rcases hu' with ⟨u2, hu2, hu2eq⟩
            have heq : u1 = u2 := Subtype.ext (hu1eq.trans hu2eq.symm)
            rw [← hu1eq, Submodule.disjoint_def.mp hdisjU u1 hu1 (heq ▸ hu2), map_zero]
        · have hUsup :=
            ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top CU).mp hintU).2
          have hmap : (⨆ j : Fin s, C j.succ) = U := by
            have : (⨆ j : Fin s, C j.succ) = (⨆ j : Fin s, CU j).map U.subtype := by
              simp_rw [hC_succ, Submodule.map_iSup]
            rw [this, hUsup, Submodule.map_top, Submodule.range_subtype]
          apply le_antisymm le_top
          rw [← hcompl.codisjoint.eq_top]
          exact sup_le (le_iSup C 0) (hmap ▸ iSup_le fun j => le_iSup C j.succ)

end CyclicDecomposition

section UniquenessAndBounds

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Support bounds and boundary formulas for any monodromy weight filtration of `N`
whenever `N ^ (n + 1) = 0` (Deligne, *Weil II*, Prop. 1.6.1). -/
theorem monodromyWeightFiltration_bounds {N : Module.End k V} {W : ℤ → Submodule k V}
    (hW : IsMonodromyWeightFiltration N W) {n : ℕ} (hN : N ^ (n + 1) = 0) :
    (∀ i : ℤ, i ≤ -(n : ℤ) - 1 → W i = ⊥) ∧
    W (-(n : ℤ)) = LinearMap.range (N ^ n) ∧
    W ((n : ℤ) - 1) = LinearMap.ker (N ^ n) ∧
    (∀ i : ℤ, (n : ℤ) ≤ i → W i = ⊤) := by
  have hsub_ge : ∀ r : ℕ, n + 1 ≤ r →
      W r = W ((r : ℤ) - 1) ∧ W (-(r : ℤ)) = W (-(r : ℤ) - 1) := by
    intro r hr
    have hNr : N ^ r = 0 := by
      have hsub : r = (r - (n + 1)) + (n + 1) := by omega
      rw [hsub, pow_add, hN, mul_zero]
    have h0 := grPow_eq_zero_of_pow_eq_zero N W hW.maps_le (r : ℤ) r hNr
    have hbij := hW.bijective_grPow r
    rw [h0] at hbij
    have hs1 : Subsingleton (gr W r) := ⟨fun a b => hbij.1 (by simp)⟩
    have hs2 : Subsingleton (gr W ((r : ℤ) - 2 * r)) := ⟨fun a b => by
      obtain ⟨a', rfl⟩ := hbij.2 a; obtain ⟨b', rfl⟩ := hbij.2 b; simp⟩
    have hs2' : Subsingleton (gr W (-(r : ℤ))) :=
      (grCast W (by ring : (r : ℤ) - 2 * r = -(r : ℤ))).symm.subsingleton
    exact ⟨eq_of_subsingleton_gr W hW.mono r hs1, eq_of_subsingleton_gr W hW.mono (-(r : ℤ)) hs2'⟩
  have htop : ∀ i : ℤ, (n : ℤ) ≤ i → W i = ⊤ := by
    obtain ⟨b, hb⟩ := hW.exists_top
    intro i hi
    have hstep : ∀ d : ℕ, W ((n : ℤ) + d) = W (n : ℤ) := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        have h := (hsub_ge (n + d + 1) (by omega)).1
        have h1 : ((n + d + 1 : ℕ) : ℤ) = (n : ℤ) + (d + 1 : ℕ) := by push_cast; ring
        have h2 : (n : ℤ) + (d + 1 : ℕ) - 1 = (n : ℤ) + d := by push_cast; ring
        rw [h1, h2] at h; exact h.trans ih
    have hWn : W (n : ℤ) = ⊤ := by
      let d := (max b (n : ℤ) - n).toNat
      calc W (n : ℤ) = W ((n : ℤ) + d) := (hstep d).symm
        _ = W (max b (n : ℤ)) := by congr 1; omega
        _ = ⊤ := hb _ (le_max_left _ _)
    exact eq_top_iff.mpr (hWn ▸ hW.mono hi)
  have hbot : ∀ i : ℤ, i ≤ -(n : ℤ) - 1 → W i = ⊥ := by
    obtain ⟨a, ha⟩ := hW.exists_bot
    intro i hi
    have hstep : ∀ d : ℕ, W (-(n : ℤ) - 1 - d) = W (-(n : ℤ) - 1) := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        have h := (hsub_ge (n + d + 1) (by omega)).2
        have h1 : -((n + d + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 - d := by push_cast; ring
        have h2 : -(n : ℤ) - 1 - d - 1 = -(n : ℤ) - 1 - (d + 1 : ℕ) := by push_cast; ring
        rw [h1, h2] at h; exact h.symm.trans ih
    have hWn : W (-(n : ℤ) - 1) = ⊥ := by
      let d := (-(n : ℤ) - 1 - min a (-(n : ℤ) - 1)).toNat
      calc W (-(n : ℤ) - 1) = W (-(n : ℤ) - 1 - d) := (hstep d).symm
        _ = W (min a (-(n : ℤ) - 1)) := by congr 1; omega
        _ = ⊥ := ha _ (min_le_left _ _)
    exact eq_bot_iff.mpr (hWn ▸ hW.mono hi)
  have hbij_n := hW.bijective_grPow n
  have hrange : W (-(n : ℤ)) = LinearMap.range (N ^ n) := by
    apply le_antisymm
    · intro y hy
      have hy' : y ∈ W ((n : ℤ) - 2 * n) := (show (n : ℤ) - 2 * n = -(n : ℤ) by ring).symm ▸ hy
      obtain ⟨x, hx⟩ := hbij_n.2 (grMk W ((n : ℤ) - 2 * n) ⟨y, hy'⟩)
      obtain ⟨v, rfl⟩ := grMk_surjective W (n : ℤ) x
      rw [grPow_grMk] at hx
      have hsub : (N ^ n) v.1 - y ∈ W ((n : ℤ) - 2 * n - 1) :=
(grMk_eq_grMk_iff _ _ _ _).mp hx
      rw [hbot _ (by omega), Submodule.mem_bot, sub_eq_zero] at hsub
      exact ⟨v.1, hsub⟩
    · rintro y ⟨v, rfl⟩
      have hv : v ∈ W (n : ℤ) := by rw [htop (n : ℤ) le_rfl]; trivial
      exact (show (n : ℤ) - 2 * n = -(n : ℤ) by ring) ▸
        map_pow_le_of_shift N W hW.maps_le (n : ℤ) n ⟨v, hv, rfl⟩
  have hker : W ((n : ℤ) - 1) = LinearMap.ker (N ^ n) := by
    apply le_antisymm
    · intro x hx
      have h := map_pow_le_of_shift N W hW.maps_le ((n : ℤ) - 1) n ⟨x, hx, rfl⟩
      rw [hbot _ (by omega), Submodule.mem_bot] at h
      exact h
    · intro x hx
      have hxtop : x ∈ W (n : ℤ) := by rw [htop (n : ℤ) le_rfl]; trivial
      have h0 : grPow N W hW.maps_le (n : ℤ) n (grMk W (n : ℤ) ⟨x, hxtop⟩) = 0 := by
        rw [grPow_grMk, grMk_eq_zero_iff]; simp [LinearMap.mem_ker.mp hx]
      exact (grMk_eq_zero_iff W (n : ℤ) ⟨x, hxtop⟩).mp (hbij_n.1 (h0.trans (map_zero _).symm))
  exact ⟨hbot, hrange, hker, htop⟩

/-- Helper: given a monodromy weight filtration `W` for `N` with `N ^ (n + 1) = 0` (`n ≥ 1`),
the induced filtration on `ker (N ^ n) ⧸ range (N ^ n)` is a monodromy weight filtration for
the induced endomorphism. -/
private lemma induced_monodromyWeightFiltration {N : Module.End k V} {W : ℤ → Submodule k V}
    (hW : IsMonodromyWeightFiltration N W) {n : ℕ} (hn : 1 ≤ n) (hN : N ^ (n + 1) = 0) :
    let K : Submodule k V := LinearMap.ker (N ^ n)
    let R : Submodule k K := (LinearMap.range (N ^ n)).comap K.subtype
    let NK : Module.End k K := N.restrict fun x hx => by
      show (N ^ n) (N x) = 0
      have h0 : (N ^ n) x = 0 := hx
      calc (N ^ n) (N x) = (N ^ n * N) x := rfl
        _ = (N * N ^ n) x := by rw [← pow_succ, pow_succ']
        _ = N ((N ^ n) x) := rfl
        _ = 0 := by rw [h0, map_zero]
    let N' : Module.End k (K ⧸ R) := Submodule.mapQ R R NK (by
      rintro x ⟨y, hy⟩
      refine ⟨N y, ?_⟩
      change (N ^ n) (N y) = N x.1
      have hy' : (N ^ n) y = x.1 := hy
      rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hy'])
    let W' : ℤ → Submodule k (K ⧸ R) := fun i =>
      if i ≤ -(n : ℤ) then ⊥
      else if (n : ℤ) - 1 ≤ i then ⊤
      else ((W i).comap K.subtype).map R.mkQ
    IsMonodromyWeightFiltration N' W' ∧
      ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ (n : ℤ) - 1 →
        (W' i).comap R.mkQ = (W i).comap K.subtype := by
  intro K R NK N' W'
  obtain ⟨hbot, hrange, hker, _⟩ := monodromyWeightFiltration_bounds hW hN
  have hR_le : ∀ i : ℤ, -(n : ℤ) ≤ i → R ≤ (W i).comap K.subtype := fun i hi x hx =>
    hW.mono hi (hrange.symm ▸ hx)
  have hcomap_eq : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ (n : ℤ) - 1 →
      (W' i).comap R.mkQ = (W i).comap K.subtype := by
    intro i hlo hhi
    by_cases h1 : i ≤ -(n : ℤ)
    · have hi : i = -(n : ℤ) := le_antisymm h1 hlo
      rw [hi]; simp only [W', le_refl, ↓reduceIte, Submodule.comap_bot, Submodule.ker_mkQ]
      ext x; simp [R, hrange]
    · by_cases h2 : (n : ℤ) - 1 ≤ i
      · have hi : i = (n : ℤ) - 1 := le_antisymm hhi h2
        have hW'i : W' i = ⊤ := by
          dsimp only [W']
          rw [ite_eq_right h1, ite_eq_left h2]
        rw [hW'i, Submodule.comap_top, hi]
        ext x; simp [hker, K]
      · simp only [W', h1, h2, ↓reduceIte, Submodule.comap_map_eq, Submodule.ker_mkQ]
        exact sup_eq_left.mpr (hR_le i (by linarith))
  have hW_mem_iff : ∀ (i : ℤ), -(n : ℤ) ≤ i → i ≤ (n : ℤ) - 1 → ∀ x : K,
      R.mkQ x ∈ W' i ↔ x.1 ∈ W i := fun i hlo hhi x => by
    simpa using SetLike.ext_iff.mp (hcomap_eq i hlo hhi) x
  have hmono' : Monotone W' := by
    intro i j hij; dsimp only [W']
    split_ifs <;> try exact bot_le
    all_goals try exact le_top
    all_goals try linarith
    exact Submodule.map_mono (Submodule.comap_mono (hW.mono hij))
  have hshift' : ∀ i : ℤ, (W' i).map N' ≤ W' (i - 2) := by
    rintro i _ ⟨q, hq, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective R q
    change R.mkQ (NK x) ∈ W' (i - 2)
    by_cases hi1 : i ≤ -(n : ℤ)
    · dsimp only [W'] at hq; rw [ite_eq_left hi1] at hq
      have hsub : i - 2 ≤ -(n : ℤ) := by linarith
      simp only [W', hsub, ↓reduceIte, Submodule.mem_bot]
      have hxR : x ∈ R := by rwa [← Submodule.ker_mkQ R, LinearMap.mem_ker]
      rcases hxR with ⟨z, hz⟩
      have hmemR : NK x ∈ R := ⟨N z, by
        change (N ^ n) (N z) = N x.1
        have hz' : (N ^ n) z = x.1 := hz
        rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hz']⟩
      rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    · have hxW : x.1 ∈ W i := by
        by_cases hi2 : (n : ℤ) - 1 ≤ i
        · exact hW.mono hi2 (hker.symm ▸ x.2)
        · exact (hW_mem_iff i (by linarith) (by linarith) x).mp hq
      have hNmem : (NK x : V) ∈ W (i - 2) := hW.maps_le i ⟨x.1, hxW, rfl⟩
      by_cases hsub1 : i - 2 ≤ -(n : ℤ)
      · simp only [W', hsub1, ↓reduceIte, Submodule.mem_bot]
        have hmemR : NK x ∈ R := by
          change (NK x : V) ∈ LinearMap.range (N ^ n)
          rw [← hrange]; exact hW.mono hsub1 hNmem
        rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
      · by_cases hsub2 : (n : ℤ) - 1 ≤ i - 2
        · dsimp only [W']; rw [ite_eq_right hsub1, ite_eq_left hsub2]; trivial
        · exact (hW_mem_iff (i - 2) (by linarith) (by linarith) (NK x)).mpr hNmem
  have hpow_mkQ : ∀ (m : ℕ) (x : K), (N' ^ m) (R.mkQ x) = R.mkQ ((NK ^ m) x) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ihm => intro x; rw [pow_succ', Module.End.mul_apply, ihm, pow_succ', Module.End.mul_apply]; rfl
  have hpow_sub : ∀ (m : ℕ) (x : K), ((NK ^ m) x : V) = (N ^ m) x.1 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro x; rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change N ((NK ^ m) x : V) = N ((N ^ m) x.1); rw [ihm]
  have hbij' : ∀ m : ℕ, Function.Bijective (grPow N' W' hshift' (m : ℤ) m) := by
    intro m
    by_cases hm : m < n
    · have hbijm := hW.bijective_grPow m
      have hWm_le_K : W (m : ℤ) ≤ K := by change W (m : ℤ) ≤ LinearMap.ker (N ^ n); rw [← hker]; exact hW.mono (by omega)
      constructor
      · intro a b hab
        obtain ⟨qa, rfl⟩ := grMk_surjective W' (m : ℤ) a
        obtain ⟨qb, rfl⟩ := grMk_surjective W' (m : ℤ) b
        obtain ⟨xa, hxa⟩ := Submodule.mkQ_surjective R qa.1
        obtain ⟨xb, hxb⟩ := Submodule.mkQ_surjective R qb.1
        have hxaW : xa.1 ∈ W (m : ℤ) :=
          (hW_mem_iff _ (by omega) (by omega) xa).mp (hxa.symm ▸ qa.2)
        have hxbW : xb.1 ∈ W (m : ℤ) :=
          (hW_mem_iff _ (by omega) (by omega) xb).mp (hxb.symm ▸ qb.2)
        have hsub0 : (N' ^ m) (qa.1 - qb.1) ∈ W' ((m : ℤ) - 2 * m - 1) :=
          (grMk_eq_zero_iff _ _ _).mp (by
            have h := congrArg (fun z => z) (sub_eq_zero.mpr hab)
            rwa [← map_sub, ← map_sub, grPow_grMk] at h)
        have hqsub : qa.1 - qb.1 = R.mkQ (xa - xb) := by rw [map_sub, hxa, hxb]
        rw [hqsub, hpow_mkQ] at hsub0
        have hdiff_in : (N ^ m) (xa.1 - xb.1) ∈ W ((m : ℤ) - 2 * m - 1) := by
          have := (hW_mem_iff _ (by omega) (by omega) ((NK ^ m) (xa - xb))).mp hsub0
          rwa [hpow_sub] at this
        have hdiff_eq : grPow N W hW.maps_le (m : ℤ) m
            (grMk W (m : ℤ) ⟨xa.1 - xb.1, (W (m : ℤ)).sub_mem hxaW hxbW⟩) = 0 := by
          rw [grPow_grMk, grMk_eq_zero_iff]; exact hdiff_in
        have hmem_pred : xa.1 - xb.1 ∈ W ((m : ℤ) - 1) :=
          (grMk_eq_zero_iff _ _ _).mp (hbijm.1 (hdiff_eq.trans (map_zero _).symm))
        rw [← sub_eq_zero, ← map_sub, grMk_eq_zero_iff]
        change qa.1 - qb.1 ∈ W' ((m : ℤ) - 1)
        rw [hqsub]
        exact (hW_mem_iff _ (by omega) (by omega) (xa - xb)).mpr hmem_pred
      · intro b
        obtain ⟨qb, rfl⟩ := grMk_surjective W' ((m : ℤ) - 2 * m) b
        obtain ⟨xb, hxb⟩ := Submodule.mkQ_surjective R qb.1
        have hxbW : xb.1 ∈ W ((m : ℤ) - 2 * m) :=
          (hW_mem_iff _ (by omega) (by omega) xb).mp (hxb.symm ▸ qb.2)
        obtain ⟨a, ha⟩ := hbijm.2 (grMk W ((m : ℤ) - 2 * m) ⟨xb.1, hxbW⟩)
        obtain ⟨va, rfl⟩ := grMk_surjective W (m : ℤ) a
        rw [grPow_grMk] at ha
        have hsub : (N ^ m) va.1 - xb.1 ∈ W ((m : ℤ) - 2 * m - 1) :=
          (grMk_eq_grMk_iff W ((m : ℤ) - 2 * m)
            ⟨(N ^ m) va.1, map_pow_le_of_shift N W hW.maps_le m m ⟨va.1, va.2, rfl⟩⟩ ⟨xb.1, hxbW⟩).mp ha
        let ka : K := ⟨va.1, hWm_le_K va.2⟩
        have hkaW : R.mkQ ka ∈ W' (m : ℤ) :=
          (hW_mem_iff _ (by omega) (by omega) ka).mpr va.2
        refine ⟨grMk W' (m : ℤ) ⟨R.mkQ ka, hkaW⟩, ?_⟩
        rw [grPow_grMk, ← sub_eq_zero, ← map_sub, grMk_eq_zero_iff]
        change (N' ^ m) (R.mkQ ka) - qb.1 ∈ W' ((m : ℤ) - 2 * m - 1)
        rw [hpow_mkQ, ← hxb, ← map_sub]
        exact (hW_mem_iff _ (by omega) (by omega) _).mpr (by
          change ((NK ^ m) ka - xb : V) ∈ _
          rw [hpow_sub]; exact hsub)
    · have hs1 : Subsingleton (gr W' (m : ℤ)) := subsingleton_gr_of_eq W' (m : ℤ) (by
        dsimp only [W']
        rw [ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)])
      have hs2 : Subsingleton (gr W' ((m : ℤ) - 2 * m)) :=
        subsingleton_gr_of_eq W' ((m : ℤ) - 2 * m) (by
          simp [W', show (m : ℤ) - 2 * m ≤ -(n : ℤ) by omega,
            show (m : ℤ) - 2 * m - 1 ≤ -(n : ℤ) by omega])
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  exact ⟨⟨hmono', ⟨-(n : ℤ), fun i hi => by simp [W', hi]⟩,
    ⟨(n : ℤ) - 1, fun i hi => by dsimp only [W']; rw [ite_eq_right (by omega), ite_eq_left (by omega)]⟩,
    hshift', hbij'⟩, hcomap_eq⟩

/-- Uniqueness of the monodromy weight filtration (Deligne, *Weil II*, Prop. 1.6.1). -/
theorem monodromyWeightFiltration_unique {N : Module.End k V} {W₁ W₂ : ℤ → Submodule k V}
    (hN : IsNilpotent N)
    (hW₁ : IsMonodromyWeightFiltration N W₁)
    (hW₂ : IsMonodromyWeightFiltration N W₂) : W₁ = W₂ := by
  suffices h : ∀ n : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module k W]
      {M : Module.End k W}, M ^ (n + 1) = 0 →
      ∀ {F₁ F₂ : ℤ → Submodule k W},
        IsMonodromyWeightFiltration M F₁ →
        IsMonodromyWeightFiltration M F₂ → F₁ = F₂ by
    obtain ⟨m, hm⟩ := hN
    exact h m V (by rw [pow_succ, hm, zero_mul]) hW₁ hW₂
  intro n; induction n with
  | zero =>
    intro W _ _ M hM F₁ F₂ hF₁ hF₂
    obtain ⟨hb1, _, _, ht1⟩ := monodromyWeightFiltration_bounds hF₁ hM
    obtain ⟨hb2, _, _, ht2⟩ := monodromyWeightFiltration_bounds hF₂ hM
    funext i
    by_cases hi : 0 ≤ i
    · rw [ht1 i (by simpa using hi), ht2 i (by simpa using hi)]
    · rw [hb1 i (by omega), hb2 i (by omega)]
  | succ n ih =>
    intro W _ _ M hM F₁ F₂ hF₁ hF₂
    obtain ⟨hb1, _, hk1, ht1⟩ := monodromyWeightFiltration_bounds hF₁ hM
    obtain ⟨hb2, _, hk2, ht2⟩ := monodromyWeightFiltration_bounds hF₂ hM
    obtain ⟨hF₁', hc1⟩ := induced_monodromyWeightFiltration hF₁ (Nat.succ_pos n) hM
    obtain ⟨hF₂', hc2⟩ := induced_monodromyWeightFiltration hF₂ (Nat.succ_pos n) hM
    let K : Submodule k W := LinearMap.ker (M ^ (n + 1))
    let R : Submodule k K := (LinearMap.range (M ^ (n + 1))).comap K.subtype
    let MK : Module.End k K := M.restrict fun x hx => by
      show (M ^ (n + 1)) (M x) = 0
      have h0 : (M ^ (n + 1)) x = 0 := hx
      calc (M ^ (n + 1)) (M x) = (M ^ (n + 1) * M) x := rfl
        _ = (M * M ^ (n + 1)) x := by rw [← pow_succ, pow_succ']
        _ = M ((M ^ (n + 1)) x) := rfl
        _ = 0 := by rw [h0, map_zero]
    let M' : Module.End k (K ⧸ R) := Submodule.mapQ R R MK (by
      rintro x ⟨y, hy⟩; refine ⟨M y, ?_⟩
      change (M ^ (n + 1)) (M y) = M x.1
      have hy' : (M ^ (n + 1)) y = x.1 := hy
      rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hy'])
    have hM'_pow : M' ^ (n + 1) = 0 := by
      apply LinearMap.ext; intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective R q
      have hpow_mkQ : ∀ (m : ℕ) (y : K), (M' ^ m) (R.mkQ y) = R.mkQ ((MK ^ m) y) := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro y; rw [pow_succ', Module.End.mul_apply, ihm, pow_succ', Module.End.mul_apply]; rfl
      have hpow_sub : ∀ (m : ℕ) (y : K), ((MK ^ m) y : W) = (M ^ m) y.1 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro y; rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
          change M ((MK ^ m) y : W) = M ((M ^ m) y.1); rw [ihm]
      rw [hpow_mkQ, LinearMap.zero_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      change ((MK ^ (n + 1)) x : W) ∈ LinearMap.range (M ^ (n + 1))
      rw [hpow_sub, LinearMap.mem_ker.mp x.2]
      exact Submodule.zero_mem _
    have hF'_eq := ih (K ⧸ R) hM'_pow hF₁' hF₂'
    funext i
    by_cases hlo : i ≤ -((n + 1 : ℕ) : ℤ) - 1
    · rw [hb1 i hlo, hb2 i hlo]
    · by_cases hhi : ((n + 1 : ℕ) : ℤ) ≤ i
      · rw [ht1 i hhi, ht2 i hhi]
      · have hcom : (F₁ i).comap K.subtype = (F₂ i).comap K.subtype := by
          rw [← hc1 i (by omega) (by omega), ← hc2 i (by omega) (by omega), hF'_eq]
        have hle1 : F₁ i ≤ K := by change F₁ i ≤ LinearMap.ker (M ^ (n + 1)); rw [← hk1]; exact hF₁.mono (by omega)
        have hle2 : F₂ i ≤ K := by change F₂ i ≤ LinearMap.ker (M ^ (n + 1)); rw [← hk2]; exact hF₂.mono (by omega)
        ext x
        exact ⟨fun hx => show (⟨x, hle1 hx⟩ : K) ∈ (F₂ i).comap K.subtype from hcom ▸ hx,
               fun hx => show (⟨x, hle2 hx⟩ : K) ∈ (F₁ i).comap K.subtype from hcom.symm ▸ hx⟩

end UniquenessAndBounds

section ExistenceAndFormulas

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Basis of a cyclic subspace `C = span {v, N v, ..., N^(d-1) v}`. -/
private noncomputable def cyclicBasis {N : Module.End k V} {d : ℕ} {v : V}
    (hlin : LinearIndependent k (fun r : Fin d => (N ^ (r : ℕ)) v)) :
    Module.Basis (Fin d) k (Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v)) :=
  Module.Basis.span hlin

private lemma cyclicBasis_val {N : Module.End k V} {d : ℕ} {v : V}
    (hlin : LinearIndependent k (fun r : Fin d => (N ^ (r : ℕ)) v)) (r : Fin d) :
    ((cyclicBasis hlin r : Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v)) : V) =
      (N ^ (r : ℕ)) v :=
  congrArg Subtype.val (Module.Basis.span_apply hlin r)

private lemma cyclic_pow_basis {N : Module.End k V} {d : ℕ} {v : V}
    (hNd : (N ^ d) v = 0)
    (hlin : LinearIndependent k (fun r : Fin d => (N ^ (r : ℕ)) v))
    (hinv : (Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v)).map N ≤
      Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v))
    (m : ℕ) (r : Fin d) :
    let NC := N.restrict fun x hx => hinv ⟨x, hx, rfl⟩
    (NC ^ m) (cyclicBasis hlin r) =
      if h : (r : ℕ) + m < d then cyclicBasis hlin ⟨(r : ℕ) + m, h⟩ else 0 := by
  intro NC
  have hsub : ∀ l : ℕ, ((NC ^ l) (cyclicBasis hlin r) : V) = (N ^ (l + (r : ℕ))) v := by
    intro l; induction l with
    | zero => simpa using cyclicBasis_val hlin r
    | succ l ihl =>
      rw [pow_succ', Module.End.mul_apply]
      change N ((NC ^ l) (cyclicBasis hlin r) : V) = (N ^ (l + 1 + (r : ℕ))) v
      rw [ihl, ← Module.End.mul_apply, ← pow_succ']; congr 2; omega
  split_ifs with h
  · apply Subtype.ext; rw [hsub, cyclicBasis_val, add_comm]
  · apply Subtype.ext; rw [hsub]
    have heq : m + (r : ℕ) = (m + (r : ℕ) - d) + d := by omega
    rw [heq, pow_add, Module.End.mul_apply, hNd, map_zero]; rfl

private lemma repr_cyclic_pow {N : Module.End k V} {d : ℕ} {v : V}
    (hNd : (N ^ d) v = 0)
    (hlin : LinearIndependent k (fun r : Fin d => (N ^ (r : ℕ)) v))
    (hinv : (Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v)).map N ≤
      Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v))
    (m : ℕ) (x : Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v))
    (r : Fin d) :
    let NC := N.restrict fun y hy => hinv ⟨y, hy, rfl⟩
    let b := cyclicBasis hlin
    b.repr ((NC ^ m) x) r =
      if h : m ≤ (r : ℕ) then b.repr x ⟨(r : ℕ) - m, by omega⟩ else 0 := by
  intro NC b
  conv_lhs => rw [← b.sum_repr x, map_sum, map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.smul_apply]
  have hterm : ∀ r' : Fin d,
      b.repr x r' • b.repr ((NC ^ m) (b r')) r =
        if h : m ≤ (r : ℕ) then
          if r' = ⟨(r : ℕ) - m, by omega⟩ then b.repr x r' else 0
        else 0 := by
    intro r'
    rw [cyclic_pow_basis hNd hlin hinv m r']
    split_ifs with h1 h2 h3
    · have : (⟨(r' : ℕ) + m, h1⟩ : Fin d) = r := Fin.ext (by
        have h' : (r' : ℕ) = (r : ℕ) - m := congrArg Fin.val h3
        change (r' : ℕ) + m = (r : ℕ); omega)
      rw [this, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · have hne : (⟨(r' : ℕ) + m, h1⟩ : Fin d) ≠ r := fun heq =>
        h3 (Fin.ext (by
          have h' : (r' : ℕ) + m = (r : ℕ) := congrArg Fin.val heq
          change (r' : ℕ) = (r : ℕ) - m; omega))
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · have hne : (⟨(r' : ℕ) + m, h1⟩ : Fin d) ≠ r := fun heq =>
        h2 (by
          have h' : (r' : ℕ) + m = (r : ℕ) := congrArg Fin.val heq
          omega)
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · exfalso
      have h' : (r' : ℕ) = (r : ℕ) - m := congrArg Fin.val (by assumption : r' = ⟨(r : ℕ) - m, _⟩)
      have := r.isLt; omega
    · rw [map_zero, Finsupp.zero_apply, smul_zero]
    · rw [map_zero, Finsupp.zero_apply, smul_zero]
  simp_rw [hterm]
  split_ifs with h
  · simp [Finset.sum_ite_eq']
  · simp

/-- The explicit monodromy weight filtration on a cyclic block spanned by `v, N v, ..., N^(d-1) v`
with `N^d v = 0`: `W_i = span { N^r v | d - 1 - 2r ≤ i }`. -/
private noncomputable def cyclicWeight {N : Module.End k V} {d : ℕ} {v : V}
    (hlin : LinearIndependent k (fun r : Fin d => (N ^ (r : ℕ)) v)) (i : ℤ) :
    Submodule k (Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v)) :=
  Submodule.span k ((cyclicBasis hlin) '' {r : Fin d | (d : ℤ) - 1 - 2 * (r : ℤ) ≤ i})

private lemma mem_cyclicWeight_iff {N : Module.End k V} {d : ℕ} {v : V}
    (hlin : LinearIndependent k (fun r : Fin d => (N ^ (r : ℕ)) v)) (i : ℤ)
    (x : Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v)) :
    x ∈ cyclicWeight hlin i ↔
      ∀ r : Fin d, ¬ ((d : ℤ) - 1 - 2 * (r : ℤ) ≤ i) → (cyclicBasis hlin).repr x r = 0 := by
  let b := cyclicBasis hlin
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨r0, hr0, rfl⟩
      intro r hr
      have hne : r0 ≠ r := fun h => hr (h ▸ hr0)
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
    | zero => intro _ _; simp
    | add a c _ _ ha hc =>
      intro r hr; rw [map_add, Finsupp.add_apply, ha r hr, hc r hr, add_zero]
    | smul s a _ ha =>
      intro r hr; rw [map_smul, Finsupp.smul_apply, ha r hr, smul_zero]
  · intro h
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hr : (d : ℤ) - 1 - 2 * (r : ℤ) ≤ i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)
    · rw [h r hr, zero_smul]; exact Submodule.zero_mem _

private lemma isMonodromyWeightFiltration_cyclic {N : Module.End k V} {d : ℕ} {v : V}
    (hNd : (N ^ d) v = 0)
    (hlin : LinearIndependent k (fun r : Fin d => (N ^ (r : ℕ)) v))
    (hinv : (Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v)).map N ≤
      Submodule.span k (Set.range fun r : Fin d => (N ^ (r : ℕ)) v)) :
    IsMonodromyWeightFiltration (N.restrict fun x hx => hinv ⟨x, hx, rfl⟩) (cyclicWeight hlin) := by
  let NC := N.restrict fun x hx => hinv ⟨x, hx, rfl⟩
  let W := cyclicWeight hlin
  let b := cyclicBasis hlin
  have hmono : Monotone W := fun i j hij x hx => by
    rw [mem_cyclicWeight_iff] at hx ⊢
    exact fun r hr => hx r fun h => hr (h.trans hij)
  have hbot : ∃ a : ℤ, ∀ i ≤ a, W i = ⊥ :=
    ⟨-(d : ℤ), fun i hi => eq_bot_iff.mpr fun x hx => by
      rw [mem_cyclicWeight_iff] at hx
      exact (Submodule.mem_bot k).mpr (b.repr.injective (by
        ext r; simpa [b] using hx r (by omega)))⟩
  have htop : ∃ a : ℤ, ∀ i ≥ a, W i = ⊤ :=
    ⟨(d : ℤ) - 1, fun i hi => eq_top_iff.mpr fun x _ => by
      rw [mem_cyclicWeight_iff]; intro r hr; omega⟩
  have hshift : ∀ i : ℤ, (W i).map NC ≤ W (i - 2) := by
    rintro i _ ⟨x, hx, rfl⟩
    change NC x ∈ cyclicWeight hlin (i - 2)
    change x ∈ cyclicWeight hlin i at hx
    rw [mem_cyclicWeight_iff] at hx ⊢
    intro r hr
    have h1 := repr_cyclic_pow hNd hlin hinv 1 x r
    simp only [pow_one] at h1
    change b.repr ((NC ^ 1) x) r = 0
    rw [repr_cyclic_pow hNd hlin hinv 1 x r]
    split_ifs with hle
    · exact hx ⟨(r : ℕ) - 1, by omega⟩ (by dsimp only; omega)
    · rfl
  have hbij : ∀ m : ℕ, Function.Bijective (grPow NC W hshift (m : ℤ) m) := by
    intro m
    by_cases hpar : ∃ r0 : Fin d, (d : ℤ) - 1 - 2 * (r0 : ℤ) = (m : ℤ)
    · obtain ⟨r0, hr0⟩ := hpar
      have hr0lt := r0.isLt
      let r1 : Fin d := ⟨(r0 : ℕ) + m, by omega⟩
      have hr1 : (d : ℤ) - 1 - 2 * (r1 : ℤ) = (m : ℤ) - 2 * m := by
        change (d : ℤ) - 1 - 2 * (((r0 : ℕ) + m : ℕ) : ℤ) = (m : ℤ) - 2 * m
        push_cast; linarith
      have hbr0 : b r0 ∈ W (m : ℤ) := Submodule.subset_span ⟨r0, le_of_eq hr0, rfl⟩
      have hbr1 : b r1 ∈ W ((m : ℤ) - 2 * m) := Submodule.subset_span ⟨r1, le_of_eq hr1, rfl⟩
      have hrepr_mod : ∀ (i : ℤ) (ri : Fin d), (d : ℤ) - 1 - 2 * (ri : ℤ) = i →
          ∀ x : W i, x.1 - b.repr x.1 ri • b ri ∈ W (i - 1) := by
        intro i ri hri x
        rw [mem_cyclicWeight_iff]; intro r hr
        rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, Module.Basis.repr_self]
        by_cases heq : r = ri
        · subst heq; change b.repr x.1 r - b.repr x.1 r * (Finsupp.single r (1 : k) r) = 0; simp
        · rw [Finsupp.single_eq_of_ne heq, smul_zero, sub_zero]
          exact (mem_cyclicWeight_iff hlin i x.1).mp x.2 r fun hle =>
            hr (by have : (d : ℤ) - 1 - 2 * (r : ℤ) ≠ i := fun h => heq (Fin.ext (by omega)); omega)
      have hNC_br0 : (NC ^ m) (b r0) = b r1 := by
        rw [cyclic_pow_basis hNd hlin hinv m r0, dite_eq_left r1.isLt]
      constructor
      · intro a₁ a₂ ha
        obtain ⟨x₁, rfl⟩ := grMk_surjective W (m : ℤ) a₁
        obtain ⟨x₂, rfl⟩ := grMk_surjective W (m : ℤ) a₂
        have hsub0 : (NC ^ m) (x₁.1 - x₂.1) ∈ W ((m : ℤ) - 2 * m - 1) :=
          (grMk_eq_zero_iff _ _ _).mp (by
            have h := sub_eq_zero.mpr ha
            rwa [← map_sub, ← map_sub, grPow_grMk] at h)
        have h0 := (mem_cyclicWeight_iff hlin _ _).mp hsub0 r1 (by omega)
        rw [repr_cyclic_pow hNd hlin hinv m _ r1, dite_eq_left (by change m ≤ (r0 : ℕ) + m; omega)] at h0
        have hr0_eq : (⟨(r1 : ℕ) - m, by omega⟩ : Fin d) = r0 := Fin.ext (by
          change (r0 : ℕ) + m - m = (r0 : ℕ); omega)
        rw [hr0_eq] at h0
        rw [← sub_eq_zero, ← map_sub, grMk_eq_zero_iff]
        have := hrepr_mod (m : ℤ) r0 hr0 (x₁ - x₂)
        change (x₁ - x₂).1 - b.repr (x₁ - x₂).1 r0 • b r0 ∈ W ((m : ℤ) - 1) at this
        have heq_val : b.repr (x₁ - x₂).1 r0 = 0 := h0
        rwa [heq_val, zero_smul, sub_zero] at this
      · intro y
        obtain ⟨x, rfl⟩ := grMk_surjective W ((m : ℤ) - 2 * m) y
        let c := b.repr x.1 r1
        refine ⟨grMk W (m : ℤ) ⟨c • b r0, (W (m : ℤ)).smul_mem c hbr0⟩, ?_⟩
        rw [grPow_grMk, ← sub_eq_zero, ← map_sub, grMk_eq_zero_iff]
        change (NC ^ m) (c • b r0) - x.1 ∈ W ((m : ℤ) - 2 * m - 1)
        rw [map_smul, hNC_br0, show c • b r1 - x.1 = -(x.1 - c • b r1) by abel]
        exact Submodule.neg_mem _ (hrepr_mod ((m : ℤ) - 2 * m) r1 hr1 x)
    · have hs1 : Subsingleton (gr W (m : ℤ)) := subsingleton_gr_of_eq W (m : ℤ) (by
        ext x
        constructor
        · intro hx
          rw [mem_cyclicWeight_iff] at hx ⊢
          exact fun r hr => hx r fun hle => hpar ⟨r, by omega⟩
        · intro hx
          rw [mem_cyclicWeight_iff] at hx ⊢
          exact fun r hr => hx r (by omega))
      have hs2 : Subsingleton (gr W ((m : ℤ) - 2 * m)) :=
        subsingleton_gr_of_eq W ((m : ℤ) - 2 * m) (by
          ext x
          constructor
          · intro hx
            rw [mem_cyclicWeight_iff] at hx ⊢
            exact fun r hr => hx r fun hle => hpar ⟨⟨(r : ℕ) - m, by omega⟩, by
              have hlt := r.isLt; change (d : ℤ) - 1 - 2 * (((r : ℕ) - m : ℕ) : ℤ) = (m : ℤ); omega⟩
          · intro hx
            rw [mem_cyclicWeight_iff] at hx ⊢
            exact fun r hr => hx r (by omega))
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  exact ⟨hmono, hbot, htop, hshift, hbij⟩

/-- Internal direct-sum compatibility of monodromy weight filtrations. -/
private lemma isMonodromyWeightFiltration_of_isInternal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Module.End k V} {C : ι → Submodule k V}
    (hint : DirectSum.IsInternal C)
    (hinv : ∀ i, (C i).map N ≤ C i)
    (W : ∀ i, ℤ → Submodule k (C i))
    (hW : ∀ i, IsMonodromyWeightFiltration (N.restrict fun x hx => hinv i ⟨x, hx, rfl⟩) (W i)) :
    IsMonodromyWeightFiltration N (fun j => ⨆ i : ι, (W i j).map (C i).subtype) := by
  let F : ℤ → Submodule k V := fun j => ⨆ i : ι, (W i j).map (C i).subtype
  let NC : ∀ i, Module.End k (C i) := fun i => N.restrict fun x hx => hinv i ⟨x, hx, rfl⟩
  let e : DirectSum ι (fun i => C i) ≃ₗ[k] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap C) hint
  have hdecomp : ∀ x : V, x = ∑ i : ι, (e.symm x i : V) := by
    intro x
    have h1 : e.symm x = ∑ i : ι, DirectSum.of (fun i => C i) i (e.symm x i) := by
      ext i; simp [DirectSum.sum_apply, DirectSum.of_apply]
    conv_lhs => rw [← e.apply_symm_apply x, h1]
    change DirectSum.coeLinearMap C _ = _
    rw [map_sum]; simp [DirectSum.coeLinearMap_of]
  have hcomp_pow : ∀ (m : ℕ) (x : V) (i : ι), e.symm ((N ^ m) x) i = ((NC i) ^ m) (e.symm x i) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro x i
      have h1 : ∀ y : V, ∀ j : ι, e.symm (N y) j = NC j (e.symm y j) := by
        intro y j
        have hNy : N y = e (∑ t : ι, DirectSum.of (fun t => C t) t (NC t (e.symm y t))) := by
          conv_lhs => rw [hdecomp y, map_sum]
          change _ = DirectSum.coeLinearMap C _
          rw [map_sum]; congr 1; ext t; simp [DirectSum.coeLinearMap_of, NC]
        rw [hNy, e.symm_apply_apply]; simp [DirectSum.sum_apply, DirectSum.of_apply]
      rw [pow_succ', Module.End.mul_apply, h1, ihm, pow_succ', Module.End.mul_apply]
  have hmem_F : ∀ (j : ℤ) (x : V), x ∈ F j ↔ ∀ i : ι, e.symm x i ∈ W i j := by
    intro j x
    constructor
    · intro hx
      let S : Submodule k V :=
        { carrier := {y | ∀ i : ι, e.symm y i ∈ W i j}
          zero_mem' := fun i => by simp
          add_mem' := fun ha hb i => by
            show e.symm (_ + _) i ∈ W i j
            rw [map_add, DirectSum.add_apply]
            exact Submodule.add_mem _ (ha i) (hb i)
          smul_mem' := fun c _ ha i => by
            show e.symm (c • _) i ∈ W i j
            rw [map_smul, DirectSum.smul_apply]
            exact Submodule.smul_mem _ c (ha i) }
      have hle : F j ≤ S := iSup_le fun i _ hy t => by
        rcases hy with ⟨y, hy, hyx⟩
        subst hyx
        have : e.symm ((C i).subtype y) = DirectSum.of (fun i => C i) i y :=
          e.injective (by
            rw [e.apply_symm_apply]
            change (C i).subtype y = DirectSum.coeLinearMap C (DirectSum.of (fun i => C i) i y)
            rw [DirectSum.coeLinearMap_of]; rfl)
        rw [this]
        by_cases h : t = i
        · subst h; simp only [DirectSum.of_eq_same]; exact hy
        · rw [DirectSum.of_eq_of_ne i t _ h]; exact Submodule.zero_mem _
      exact hle hx
    · intro hx
      rw [hdecomp x]
      exact Submodule.sum_mem _ fun i _ =>
        le_iSup (fun i => (W i j).map (C i).subtype) i ⟨e.symm x i, hx i, rfl⟩
  have hmono : Monotone F := fun a b hab x hx => by
    rw [hmem_F] at hx ⊢; exact fun i => (hW i).mono hab (hx i)
  have hbot : ∃ a : ℤ, ∀ j ≤ a, F j = ⊥ := by
    by_cases hne : Nonempty ι
    · choose a ha using fun i => (hW i).exists_bot
      refine ⟨Finset.univ.inf' Finset.univ_nonempty a, fun j hj => eq_bot_iff.mpr fun x hx => ?_⟩
      rw [hmem_F] at hx
      refine (Submodule.mem_bot k).mpr (e.symm.injective ?_)
      ext i
      have hmem := hx i
      rw [ha i j (hj.trans (Finset.inf'_le a (Finset.mem_univ i))), Submodule.mem_bot] at hmem
      simp [hmem]
    · exact ⟨0, fun j _ => eq_bot_iff.mpr fun x _ =>
        (Submodule.mem_bot k).mpr (e.symm.injective (by ext i; exact (hne ⟨i⟩).elim))⟩
  have htop : ∃ b : ℤ, ∀ j ≥ b, F j = ⊤ := by
    by_cases hne : Nonempty ι
    · choose b hb using fun i => (hW i).exists_top
      refine ⟨Finset.univ.sup' Finset.univ_nonempty b, fun j hj => eq_top_iff.mpr fun x _ => ?_⟩
      rw [hmem_F]; intro i
      rw [hb i j ((Finset.le_sup' b (Finset.mem_univ i)).trans hj)]; trivial
    · exact ⟨0, fun j _ => eq_top_iff.mpr fun x _ =>
        (hmem_F j x).mpr fun i => (hne ⟨i⟩).elim⟩
  have hshift : ∀ j : ℤ, (F j).map N ≤ F (j - 2) := by
    rintro j _ ⟨x, hx, rfl⟩
    rw [hmem_F]
    have hx' : ∀ i, e.symm x i ∈ W i j := (hmem_F j x).mp hx
    intro i
    have := hcomp_pow 1 x i; simp only [pow_one] at this; rw [this]
    exact (hW i).maps_le j ⟨e.symm x i, hx' i, rfl⟩
  have hbij : ∀ m : ℕ, Function.Bijective (grPow N F hshift (m : ℤ) m) := by
    intro m
    constructor
    · intro a₁ a₂ ha
      obtain ⟨x₁, rfl⟩ := grMk_surjective F (m : ℤ) a₁
      obtain ⟨x₂, rfl⟩ := grMk_surjective F (m : ℤ) a₂
      have hsub0 : (N ^ m) (x₁.1 - x₂.1) ∈ F ((m : ℤ) - 2 * m - 1) :=
        (grMk_eq_zero_iff _ _ _).mp (by
          have h := sub_eq_zero.mpr ha
          rwa [← map_sub, ← map_sub, grPow_grMk] at h)
      rw [hmem_F] at hsub0
      rw [← sub_eq_zero, ← map_sub, grMk_eq_zero_iff, hmem_F]
      intro i
      have hmem_i : e.symm (x₁.1 - x₂.1) i ∈ W i (m : ℤ) := (hmem_F _ _).mp (x₁ - x₂).2 i
      have h0_i : grPow (NC i) (W i) (hW i).maps_le (m : ℤ) m
          (grMk (W i) (m : ℤ) ⟨e.symm (x₁.1 - x₂.1) i, hmem_i⟩) = 0 := by
        rw [grPow_grMk, grMk_eq_zero_iff]
        change ((NC i) ^ m) (e.symm (x₁.1 - x₂.1) i) ∈ W i ((m : ℤ) - 2 * m - 1)
        rw [← hcomp_pow]; exact hsub0 i
      exact (grMk_eq_zero_iff _ _ _).mp (((hW i).bijective_grPow m).1 (h0_i.trans (map_zero _).symm))
    · intro y
      obtain ⟨x, rfl⟩ := grMk_surjective F ((m : ℤ) - 2 * m) y
      have hx := (hmem_F _ _).mp x.2
      have hex : ∀ i : ι, ∃ u : W i (m : ℤ),
          ((NC i) ^ m) u.1 - e.symm x.1 i ∈ W i ((m : ℤ) - 2 * m - 1) := by
        intro i
        obtain ⟨a, ha⟩ := ((hW i).bijective_grPow m).2 (grMk (W i) _ ⟨e.symm x.1 i, hx i⟩)
        obtain ⟨u, rfl⟩ := grMk_surjective (W i) (m : ℤ) a
        rw [grPow_grMk] at ha
        exact ⟨u, (grMk_eq_grMk_iff (W i) ((m : ℤ) - 2 * m)
          ⟨((NC i) ^ m) u.1, map_pow_le_of_shift _ _ (hW i).maps_le m m ⟨u.1, u.2, rfl⟩⟩
          ⟨e.symm x.1 i, hx i⟩).mp ha⟩
      choose u hu using hex
      let z : V := e (∑ i : ι, DirectSum.of (fun i => C i) i (u i).1)
      have hz_symm : ∀ i : ι, e.symm z i = (u i).1 := fun i => by
        simp [z, DirectSum.sum_apply, DirectSum.of_apply]
      refine ⟨grMk F (m : ℤ) ⟨z, (hmem_F _ _).mpr fun i => hz_symm i ▸ (u i).2⟩, ?_⟩
      rw [grPow_grMk, ← sub_eq_zero, ← map_sub, grMk_eq_zero_iff, hmem_F]
      intro i
      change e.symm ((N ^ m) z - x.1) i ∈ W i ((m : ℤ) - 2 * m - 1)
      rw [map_sub, DirectSum.sub_apply, hcomp_pow, hz_symm]
      exact hu i
  exact ⟨hmono, hbot, htop, hshift, hbij⟩

/-- **Deligne's Monodromy Weight Filtration Theorem** (Deligne, *Weil II*, Prop. 1.6.1):
every nilpotent endomorphism `N` on a finite-dimensional vector space `V` over an arbitrary
field `k` admits a unique monodromy weight filtration centered at `0`. -/
theorem existsUnique_monodromyWeightFiltration [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) :
    ∃! W : ℤ → Submodule k V, IsMonodromyWeightFiltration N W := by
  obtain ⟨s, d, v, _, hNd, hlin, hinv, hint⟩ := nilpotent_cyclic_decomposition hN
  let W : ℤ → Submodule k V := fun j =>
    ⨆ i : Fin s, (cyclicWeight (hlin i) j).map
      (Submodule.span k (Set.range fun r : Fin (d i) => (N ^ (r : ℕ)) (v i))).subtype
  have hW : IsMonodromyWeightFiltration N W :=
    isMonodromyWeightFiltration_of_isInternal hint hinv
      (fun i => cyclicWeight (hlin i))
      (fun i => isMonodromyWeightFiltration_cyclic (hNd i) (hlin i) (hinv i))
  exact ⟨W, hW, fun W' hW' => monodromyWeightFiltration_unique hN hW' hW⟩

/-- The unique monodromy weight filtration `W_•(N)` centered at `0` of a nilpotent endomorphism
`N` on a finite-dimensional vector space `V` over any field `k`. -/
noncomputable def monodromyWeightFiltration [FiniteDimensional k V]
    (N : Module.End k V) (hN : IsNilpotent N) : ℤ → Submodule k V :=
  (existsUnique_monodromyWeightFiltration hN).choose

theorem isMonodromyWeightFiltration_monodromyWeightFiltration [FiniteDimensional k V]
    (N : Module.End k V) (hN : IsNilpotent N) :
    IsMonodromyWeightFiltration N (monodromyWeightFiltration N hN) :=
  (existsUnique_monodromyWeightFiltration hN).choose_spec.1

theorem eq_monodromyWeightFiltration_iff [FiniteDimensional k V]
    (N : Module.End k V) (hN : IsNilpotent N) (W : ℤ → Submodule k V) :
    W = monodromyWeightFiltration N hN ↔ IsMonodromyWeightFiltration N W :=
  ⟨fun h => h ▸ isMonodromyWeightFiltration_monodromyWeightFiltration N hN,
   fun h => (existsUnique_monodromyWeightFiltration hN).choose_spec.2 W h⟩

/-- Existence and uniqueness of the monodromy weight filtration centered at any `w : ℤ`. -/
theorem existsUnique_monodromyWeightFiltrationCentered [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) (w : ℤ) :
    ∃! W : ℤ → Submodule k V, IsMonodromyWeightFiltrationCentered N w W := by
  refine ⟨fun i => monodromyWeightFiltration N hN (i - w), ?_, ?_⟩
  · change IsMonodromyWeightFiltration N (fun i => monodromyWeightFiltration N hN (i + w - w))
    simpa using isMonodromyWeightFiltration_monodromyWeightFiltration N hN
  · intro W hW
    have hshift : (fun i => W (i + w)) = monodromyWeightFiltration N hN :=
      (eq_monodromyWeightFiltration_iff N hN _).mpr hW
    funext i
    simpa using congrFun hshift (i - w)

/-- The unique monodromy weight filtration centered at `w : ℤ`. -/
noncomputable def monodromyWeightFiltrationCentered [FiniteDimensional k V]
    (N : Module.End k V) (hN : IsNilpotent N) (w : ℤ) : ℤ → Submodule k V :=
  fun i => monodromyWeightFiltration N hN (i - w)

theorem monodromyWeightFiltrationCentered_eq_iff [FiniteDimensional k V]
    (N : Module.End k V) (hN : IsNilpotent N) (w : ℤ) (W : ℤ → Submodule k V) :
    W = monodromyWeightFiltrationCentered N hN w ↔ IsMonodromyWeightFiltrationCentered N w W :=
  ⟨fun h => by
    subst h
    change IsMonodromyWeightFiltration N (fun i => monodromyWeightFiltration N hN (i + w - w))
    simpa using isMonodromyWeightFiltration_monodromyWeightFiltration N hN,
   fun h => (existsUnique_monodromyWeightFiltrationCentered hN w).unique h (by
    change IsMonodromyWeightFiltration N (fun i => monodromyWeightFiltration N hN (i + w - w))
    simpa using isMonodromyWeightFiltration_monodromyWeightFiltration N hN)⟩

/-- Support bound `W_i = ⊥` for `i ≤ -n - 1` whenever `N ^ (n + 1) = 0`. -/
theorem monodromyWeightFiltration_eq_bot_of_pow_eq_zero [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) {n : ℕ} (hpow : N ^ (n + 1) = 0)
    {i : ℤ} (hi : i ≤ -(n : ℤ) - 1) :
    monodromyWeightFiltration N hN i = ⊥ :=
  (monodromyWeightFiltration_bounds (isMonodromyWeightFiltration_monodromyWeightFiltration N hN)
    hpow).1 i hi

/-- Boundary formula `W_{-n} = range (N ^ n)` whenever `N ^ (n + 1) = 0`. -/
theorem monodromyWeightFiltration_neg_eq_range [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) {n : ℕ} (hpow : N ^ (n + 1) = 0) :
    monodromyWeightFiltration N hN (-(n : ℤ)) = LinearMap.range (N ^ n) :=
  (monodromyWeightFiltration_bounds (isMonodromyWeightFiltration_monodromyWeightFiltration N hN)
    hpow).2.1

/-- Boundary formula `W_{n - 1} = ker (N ^ n)` whenever `N ^ (n + 1) = 0`. -/
theorem monodromyWeightFiltration_sub_one_eq_ker [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) {n : ℕ} (hpow : N ^ (n + 1) = 0) :
    monodromyWeightFiltration N hN ((n : ℤ) - 1) = LinearMap.ker (N ^ n) :=
  (monodromyWeightFiltration_bounds (isMonodromyWeightFiltration_monodromyWeightFiltration N hN)
    hpow).2.2.1

/-- Support bound `W_i = ⊤` for `n ≤ i` whenever `N ^ (n + 1) = 0`. -/
theorem monodromyWeightFiltration_eq_top_of_pow_eq_zero [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) {n : ℕ} (hpow : N ^ (n + 1) = 0)
    {i : ℤ} (hi : (n : ℤ) ≤ i) :
    monodromyWeightFiltration N hN i = ⊤ :=
  (monodromyWeightFiltration_bounds (isMonodromyWeightFiltration_monodromyWeightFiltration N hN)
    hpow).2.2.2 i hi

/-- For `N = 0`, `W_i = ⊥` for `i < 0` and `W_i = ⊤` for `i ≥ 0`. -/
theorem monodromyWeightFiltration_zero [FiniteDimensional k V] (i : ℤ) :
    monodromyWeightFiltration (0 : Module.End k V) IsNilpotent.zero i =
      if i < 0 then ⊥ else ⊤ := by
  have hpow : (0 : Module.End k V) ^ (0 + 1) = 0 := by simp
  split_ifs with hi
  · exact monodromyWeightFiltration_eq_bot_of_pow_eq_zero IsNilpotent.zero hpow (by omega)
  · exact monodromyWeightFiltration_eq_top_of_pow_eq_zero IsNilpotent.zero hpow (by omega)

/-- On a trivial vector space, `W_i = ⊥` for all `i : ℤ`. -/
theorem monodromyWeightFiltration_subsingleton [FiniteDimensional k V] [Subsingleton V]
    (N : Module.End k V) (hN : IsNilpotent N) (i : ℤ) :
    monodromyWeightFiltration N hN i = ⊥ :=
  Subsingleton.elim _ _

/-- Closed-form sum formula (Deligne, *Weil II*, §1.6.1):
`W_i(N) = ⨆_{p, q ∈ ℕ, p - q = i} ker(N^{p+1}) ∩ range(N^q)`. -/
theorem monodromyWeightFiltration_eq_iSup_ker_inf_range [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) (i : ℤ) :
    monodromyWeightFiltration N hN i =
      ⨆ (p : ℕ) (q : ℕ) (_ : (p : ℤ) - q = i),
        LinearMap.ker (N ^ (p + 1)) ⊓ LinearMap.range (N ^ q) := by
  obtain ⟨s, d, v, hd, hNd, hlin, hinv, hint⟩ := nilpotent_cyclic_decomposition hN
  let C : Fin s → Submodule k V := fun t =>
    Submodule.span k (Set.range fun r : Fin (d t) => (N ^ (r : ℕ)) (v t))
  let W : ℤ → Submodule k V := fun j =>
    ⨆ t : Fin s, (cyclicWeight (hlin t) j).map (C t).subtype
  have hWeq : monodromyWeightFiltration N hN = W :=
    ((eq_monodromyWeightFiltration_iff N hN W).mpr
      (isMonodromyWeightFiltration_of_isInternal hint hinv
        (fun t => cyclicWeight (hlin t))
        (fun t => isMonodromyWeightFiltration_cyclic (hNd t) (hlin t) (hinv t)))).symm
  rw [hWeq]
  let e : DirectSum (Fin s) (fun t => C t) ≃ₗ[k] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap C) hint
  let NC : ∀ t, Module.End k (C t) := fun t => N.restrict fun x hx => hinv t ⟨x, hx, rfl⟩
  have hdecomp : ∀ x : V, x = ∑ t : Fin s, (e.symm x t : V) := by
    intro x
    have h1 : e.symm x = ∑ t : Fin s, DirectSum.of (fun t => C t) t (e.symm x t) := by
      ext t; simp [DirectSum.sum_apply, DirectSum.of_apply]
    conv_lhs => rw [← e.apply_symm_apply x, h1]
    change DirectSum.coeLinearMap C _ = _
    rw [map_sum]; simp [DirectSum.coeLinearMap_of]
  have hpow_comp : ∀ (m : ℕ) (x : V) (t : Fin s),
      e.symm ((N ^ m) x) t = ((NC t) ^ m) (e.symm x t) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro x t
      have h1 : ∀ y : V, ∀ j : Fin s, e.symm (N y) j = NC j (e.symm y j) := by
        intro y j
        have hNy : N y = e (∑ r : Fin s, DirectSum.of (fun r => C r) r (NC r (e.symm y r))) := by
          conv_lhs => rw [hdecomp y, map_sum]
          change _ = DirectSum.coeLinearMap C _
          rw [map_sum]; congr 1; ext r; simp [DirectSum.coeLinearMap_of, NC]
        rw [hNy, e.symm_apply_apply]; simp [DirectSum.sum_apply, DirectSum.of_apply]
      rw [pow_succ', Module.End.mul_apply, h1, ihm, pow_succ', Module.End.mul_apply]
  have hsub_pow : ∀ (t : Fin s) (l : ℕ) (y : C t), (((NC t) ^ l) y : V) = (N ^ l) (y : V) := by
    intro t l; induction l with
    | zero => intro _; rfl
    | succ l ihl =>
      intro y; rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change N (((NC t) ^ l) y : V) = N ((N ^ l) (y : V)); rw [ihl]
  apply le_antisymm
  · refine iSup_le fun t _ hx => ?_
    rcases hx with ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨r, hr, rfl⟩
      have hr' : (d t : ℤ) - 1 - 2 * (r : ℤ) ≤ i := hr
      have hrlt := r.isLt
      let q : ℕ := (r : ℕ)
      let p : ℕ := (i + q).toNat
      have hpq : (p : ℤ) - q = i := by
        have hnonneg : 0 ≤ i + q := by dsimp only [q]; omega
        dsimp only [p]; omega
      refine Submodule.mem_iSup_of_mem p ?_
      refine Submodule.mem_iSup_of_mem q ?_
      refine Submodule.mem_iSup_of_mem hpq ?_
      refine ⟨?_, ⟨v t, (cyclicBasis_val (hlin t) r).symm⟩⟩
      change (N ^ (p + 1)) (cyclicBasis (hlin t) r : V) = 0
      rw [cyclicBasis_val, ← Module.End.mul_apply, ← pow_add]
      have heq : p + 1 + q = (p + 1 + q - d t) + d t := by omega
      rw [heq, pow_add, Module.End.mul_apply, hNd t, map_zero]
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ c ha
  · refine iSup₂_le fun p q => iSup_le fun hpq x hx => ?_
    rcases hx with ⟨hker, y, rfl⟩
    rw [hdecomp y, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    let yt : C t := e.symm y t
    have hker_t : ((NC t) ^ (p + 1)) (((NC t) ^ q) yt) = 0 := by
      rw [← hpow_comp, ← hpow_comp]
      have h0 : (N ^ (p + 1)) ((N ^ q) y) = 0 := LinearMap.mem_ker.mp hker
      rw [h0, map_zero, DirectSum.zero_apply]
    have hmem_t : ((NC t) ^ q) yt ∈ cyclicWeight (hlin t) i := by
      rw [mem_cyclicWeight_iff]; intro r hr
      by_cases hlt : (r : ℕ) + (p + 1) < d t
      · let r1 : Fin (d t) := ⟨(r : ℕ) + (p + 1), hlt⟩
        have h0 := congrArg (fun z => (cyclicBasis (hlin t)).repr z r1) hker_t
        rw [repr_cyclic_pow (hNd t) (hlin t) (hinv t) (p + 1) _ r1,
          dite_eq_left (by change p + 1 ≤ (r : ℕ) + (p + 1); omega)] at h0
        have hr_eq : (⟨(r1 : ℕ) - (p + 1), by omega⟩ : Fin (d t)) = r := Fin.ext (by
          change (r : ℕ) + (p + 1) - (p + 1) = (r : ℕ); omega)
        simpa [hr_eq] using h0
      · rw [repr_cyclic_pow (hNd t) (hlin t) (hinv t) q yt r]
        split_ifs with hq
        · omega
        · rfl
    rw [← hsub_pow t q yt]
    exact le_iSup (fun t => (cyclicWeight (hlin t) i).map (C t).subtype) t
      ⟨((NC t) ^ q) yt, hmem_t, rfl⟩

/-- Single-index form of the closed-form sum formula:
`W_i(N) = ⨆_{j ≥ max(0, -i)} ker(N^{i + j + 1}) ∩ range(N^j)`. -/
theorem monodromyWeightFiltration_eq_iSup_ker_inf_range_single [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) (i : ℤ) :
    monodromyWeightFiltration N hN i =
      ⨆ (j : ℕ) (_ : max 0 (-i) ≤ (j : ℤ)),
        LinearMap.ker (N ^ ((i + j).toNat + 1)) ⊓ LinearMap.range (N ^ j) := by
  rw [monodromyWeightFiltration_eq_iSup_ker_inf_range hN i]
  apply le_antisymm
  · refine iSup₂_le fun p q => iSup_le fun hpq => ?_
    exact le_iSup₂_of_le q (by omega) (by rw [show (i + q).toNat = p by omega])
  · refine iSup₂_le fun j hj => ?_
    exact le_iSup₂_of_le (i + j).toNat j (le_iSup_of_le (by omega) le_rfl)

/-- Closed-form dual intersection formula (Deligne, *Weil II*, §1.6.1):
`W_i(N) = ⨅_{p, q ∈ ℕ, q - p = i + 1} ker(N^q) ⊔ range(N^{p+1})`. -/
theorem monodromyWeightFiltration_eq_iInf_ker_sup_range [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) (i : ℤ) :
    monodromyWeightFiltration N hN i =
      ⨅ (p : ℕ) (q : ℕ) (_ : (q : ℤ) - p = i + 1),
        LinearMap.ker (N ^ q) ⊔ LinearMap.range (N ^ (p + 1)) := by
  obtain ⟨s, d, v, _, hNd, hlin, hinv, hint⟩ := nilpotent_cyclic_decomposition hN
  let C : Fin s → Submodule k V := fun t =>
    Submodule.span k (Set.range fun r : Fin (d t) => (N ^ (r : ℕ)) (v t))
  let W : ℤ → Submodule k V := fun j =>
    ⨆ t : Fin s, (cyclicWeight (hlin t) j).map (C t).subtype
  have hWeq : monodromyWeightFiltration N hN = W :=
    ((eq_monodromyWeightFiltration_iff N hN W).mpr
      (isMonodromyWeightFiltration_of_isInternal hint hinv
        (fun t => cyclicWeight (hlin t))
        (fun t => isMonodromyWeightFiltration_cyclic (hNd t) (hlin t) (hinv t)))).symm
  rw [hWeq]
  let e : DirectSum (Fin s) (fun t => C t) ≃ₗ[k] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap C) hint
  let NC : ∀ t, Module.End k (C t) := fun t => N.restrict fun x hx => hinv t ⟨x, hx, rfl⟩
  have hdecomp : ∀ x : V, x = ∑ t : Fin s, (e.symm x t : V) := by
    intro x
    have h1 : e.symm x = ∑ t : Fin s, DirectSum.of (fun t => C t) t (e.symm x t) := by
      ext t; simp [DirectSum.sum_apply, DirectSum.of_apply]
    conv_lhs => rw [← e.apply_symm_apply x, h1]
    change DirectSum.coeLinearMap C _ = _
    rw [map_sum]; simp [DirectSum.coeLinearMap_of]
  have hpow_comp : ∀ (m : ℕ) (x : V) (t : Fin s),
      e.symm ((N ^ m) x) t = ((NC t) ^ m) (e.symm x t) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro x t
      have h1 : ∀ y : V, ∀ j : Fin s, e.symm (N y) j = NC j (e.symm y j) := by
        intro y j
        have hNy : N y = e (∑ r : Fin s, DirectSum.of (fun r => C r) r (NC r (e.symm y r))) := by
          conv_lhs => rw [hdecomp y, map_sum]
          change _ = DirectSum.coeLinearMap C _
          rw [map_sum]; congr 1; ext r; simp [DirectSum.coeLinearMap_of, NC]
        rw [hNy, e.symm_apply_apply]; simp [DirectSum.sum_apply, DirectSum.of_apply]
      rw [pow_succ', Module.End.mul_apply, h1, ihm, pow_succ', Module.End.mul_apply]
  apply le_antisymm
  · refine iSup_le fun t _ hx => ?_
    rcases hx with ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨r, hr, rfl⟩
      have hr' : (d t : ℤ) - 1 - 2 * (r : ℤ) ≤ i := hr
      rw [Submodule.mem_iInf]; intro p; rw [Submodule.mem_iInf]; intro q
      rw [Submodule.mem_iInf]; intro hqp
      by_cases h1 : (r : ℕ) < p + 1
      · apply Submodule.mem_sup_left
        change (N ^ q) (cyclicBasis (hlin t) r : V) = 0
        rw [cyclicBasis_val, ← Module.End.mul_apply, ← pow_add]
        have heq : q + (r : ℕ) = (q + (r : ℕ) - d t) + d t := by have := r.isLt; omega
        rw [heq, pow_add, Module.End.mul_apply, hNd t, map_zero]
      · apply Submodule.mem_sup_right
        refine ⟨(N ^ ((r : ℕ) - (p + 1))) (v t), ?_⟩
        rw [← Module.End.mul_apply, ← pow_add, show p + 1 + ((r : ℕ) - (p + 1)) = (r : ℕ) by omega]; exact (cyclicBasis_val (hlin t) r).symm
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ c ha
  · intro x hx
    rw [hdecomp x]
    refine Submodule.sum_mem _ fun t _ => ?_
    refine le_iSup (fun t => (cyclicWeight (hlin t) i).map (C t).subtype) t ⟨e.symm x t, ?_, rfl⟩
    show e.symm x t ∈ cyclicWeight (hlin t) i
    rw [mem_cyclicWeight_iff]; intro r hr
    let q : ℕ := ((r : ℤ) + i + 1).toNat
    let p : ℕ := ((q : ℤ) - i - 1).toNat
    have hpq : (q : ℤ) - p = i + 1 := by omega
    have hp1_gt : (r : ℕ) < p + 1 := by omega
    have hqr_lt : (r : ℕ) + q < d t := by omega
    have hx_pq : x ∈ LinearMap.ker (N ^ q) ⊔ LinearMap.range (N ^ (p + 1)) := by
      rw [Submodule.mem_iInf] at hx; have h1 := hx p
      rw [Submodule.mem_iInf] at h1; have h2 := h1 q
      rw [Submodule.mem_iInf] at h2; exact h2 hpq
    rw [Submodule.mem_sup] at hx_pq
    obtain ⟨a, ha, b, ⟨z, rfl⟩, hab⟩ := hx_pq
    have hxt_eq : e.symm x t = e.symm a t + ((NC t) ^ (p + 1)) (e.symm z t) := by
      have := congrArg (fun y => e.symm y t) hab
      simp only [map_add, DirectSum.add_apply, hpow_comp] at this
      exact this.symm
    have hrep_z : (cyclicBasis (hlin t)).repr (((NC t) ^ (p + 1)) (e.symm z t)) r = 0 := by
      rw [repr_cyclic_pow (hNd t) (hlin t) (hinv t) (p + 1) _ r, dite_eq_right (by omega)]
    have hrep_a : (cyclicBasis (hlin t)).repr (e.symm a t) r = 0 := by
      let r1 : Fin (d t) := ⟨(r : ℕ) + q, hqr_lt⟩
      have hker_a : ((NC t) ^ q) (e.symm a t) = 0 := by
        rw [← hpow_comp, LinearMap.mem_ker.mp ha, map_zero, DirectSum.zero_apply]
      have h0 := congrArg (fun y => (cyclicBasis (hlin t)).repr y r1) hker_a
      rw [repr_cyclic_pow (hNd t) (hlin t) (hinv t) q _ r1,
        dite_eq_left (by change q ≤ (r : ℕ) + q; omega)] at h0
      have hr_eq : (⟨(r1 : ℕ) - q, by omega⟩ : Fin (d t)) = r := Fin.ext (by
        change (r : ℕ) + q - q = (r : ℕ); omega)
      simpa [hr_eq] using h0
    rw [hxt_eq, map_add, Finsupp.add_apply, hrep_a, hrep_z, add_zero]

end ExistenceAndFormulas

section CompatibilityAndInvariance

variable {k V V₁ V₂ : Type*} [Field k]
  [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂]

lemma isNilpotent_prodMap {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂) :
    IsNilpotent (LinearMap.prodMap N₁ N₂) := by
  obtain ⟨m₁, hm₁⟩ := hN₁; obtain ⟨m₂, hm₂⟩ := hN₂
  refine ⟨max m₁ m₂, LinearMap.ext fun ⟨x₁, x₂⟩ => ?_⟩
  have hpow : ∀ m : ℕ, (LinearMap.prodMap N₁ N₂ ^ m) (x₁, x₂) = ((N₁ ^ m) x₁, (N₂ ^ m) x₂) := by
    intro m; induction m with
    | zero => rfl
    | succ m ihm =>
      rw [pow_succ', Module.End.mul_apply, ihm, pow_succ', Module.End.mul_apply,
        pow_succ', Module.End.mul_apply]; rfl
  rw [hpow]
  have h1 : N₁ ^ max m₁ m₂ = 0 := by
    rw [show max m₁ m₂ = (max m₁ m₂ - m₁) + m₁ by omega, pow_add, hm₁, mul_zero]
  have h2 : N₂ ^ max m₁ m₂ = 0 := by
    rw [show max m₁ m₂ = (max m₁ m₂ - m₂) + m₂ by omega, pow_add, hm₂, mul_zero]
  simp [h1, h2]

/-- Direct-sum compatibility: `W_i(V₁ × V₂, N₁ × N₂) = W_i(V₁, N₁) × W_i(V₂, N₂)`. -/
theorem monodromyWeightFiltration_prod [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    (hNp : IsNilpotent (LinearMap.prodMap N₁ N₂) := isNilpotent_prodMap hN₁ hN₂) (i : ℤ) :
    monodromyWeightFiltration (LinearMap.prodMap N₁ N₂) hNp i =
      (monodromyWeightFiltration N₁ hN₁ i).prod (monodromyWeightFiltration N₂ hN₂ i) := by
  let N := LinearMap.prodMap N₁ N₂
  let W₁ := monodromyWeightFiltration N₁ hN₁
  let W₂ := monodromyWeightFiltration N₂ hN₂
  have hW₁ := isMonodromyWeightFiltration_monodromyWeightFiltration N₁ hN₁
  have hW₂ := isMonodromyWeightFiltration_monodromyWeightFiltration N₂ hN₂
  let W : ℤ → Submodule k (V₁ × V₂) := fun j => (W₁ j).prod (W₂ j)
  have hpow : ∀ (m : ℕ) (x₁ : V₁) (x₂ : V₂), (N ^ m) (x₁, x₂) = ((N₁ ^ m) x₁, (N₂ ^ m) x₂) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro x₁ x₂
      rw [pow_succ', Module.End.mul_apply, ihm, pow_succ', Module.End.mul_apply,
        pow_succ', Module.End.mul_apply]; rfl
  have hW : IsMonodromyWeightFiltration N W := by
    refine ⟨fun a b hab ⟨x₁, x₂⟩ ⟨h₁, h₂⟩ => ⟨hW₁.mono hab h₁, hW₂.mono hab h₂⟩, ?_, ?_, ?_, ?_⟩
    · obtain ⟨a₁, ha₁⟩ := hW₁.exists_bot; obtain ⟨a₂, ha₂⟩ := hW₂.exists_bot
      exact ⟨min a₁ a₂, fun j hj => by
        ext ⟨x₁, x₂⟩
        simp only [W, Submodule.mem_prod, Submodule.mem_bot, Prod.mk_eq_zero]
        change x₁ ∈ monodromyWeightFiltration N₁ hN₁ j ∧ x₂ ∈ monodromyWeightFiltration N₂ hN₂ j ↔ _
        rw [ha₁ j (hj.trans (min_le_left _ _)), ha₂ j (hj.trans (min_le_right _ _))]
        simp⟩
    · obtain ⟨b₁, hb₁⟩ := hW₁.exists_top; obtain ⟨b₂, hb₂⟩ := hW₂.exists_top
      exact ⟨max b₁ b₂, fun j hj => by
        ext ⟨x₁, x₂⟩
        simp only [W, Submodule.mem_prod, Submodule.mem_top, iff_true]
        change x₁ ∈ monodromyWeightFiltration N₁ hN₁ j ∧ x₂ ∈ monodromyWeightFiltration N₂ hN₂ j
        rw [hb₁ j ((le_max_left _ _).trans hj), hb₂ j ((le_max_right _ _).trans hj)]
        exact ⟨trivial, trivial⟩⟩
    · rintro j _ ⟨⟨x₁, x₂⟩, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hW₁.maps_le j ⟨x₁, h₁, rfl⟩, hW₂.maps_le j ⟨x₂, h₂, rfl⟩⟩
    · intro m; constructor
      · intro a b hab
        obtain ⟨x, rfl⟩ := grMk_surjective W (m : ℤ) a
        obtain ⟨y, rfl⟩ := grMk_surjective W (m : ℤ) b
        have hsub0 : (N ^ m) (x.1 - y.1) ∈ W ((m : ℤ) - 2 * m - 1) :=
          (grMk_eq_zero_iff _ _ _).mp (by
            have h := sub_eq_zero.mpr hab
            rwa [← map_sub, ← map_sub, grPow_grMk] at h)
        rw [show x.1 - y.1 = (x.1.1 - y.1.1, x.1.2 - y.1.2) from rfl, hpow] at hsub0
        have h1 : grPow N₁ W₁ hW₁.maps_le (m : ℤ) m
            (grMk W₁ (m : ℤ) ⟨x.1.1 - y.1.1, (W₁ _).sub_mem x.2.1 y.2.1⟩) = 0 := by
          rw [grPow_grMk, grMk_eq_zero_iff]; exact hsub0.1
        have h2 : grPow N₂ W₂ hW₂.maps_le (m : ℤ) m
            (grMk W₂ (m : ℤ) ⟨x.1.2 - y.1.2, (W₂ _).sub_mem x.2.2 y.2.2⟩) = 0 := by
          rw [grPow_grMk, grMk_eq_zero_iff]; exact hsub0.2
        rw [← sub_eq_zero, ← map_sub, grMk_eq_zero_iff]
        exact ⟨(grMk_eq_zero_iff _ _ _).mp ((hW₁.bijective_grPow m).1 (h1.trans (map_zero _).symm)),
               (grMk_eq_zero_iff _ _ _).mp ((hW₂.bijective_grPow m).1 (h2.trans (map_zero _).symm))⟩
      · intro b
        obtain ⟨y, rfl⟩ := grMk_surjective W ((m : ℤ) - 2 * m) b
        obtain ⟨a₁, ha₁⟩ := (hW₁.bijective_grPow m).2 (grMk W₁ _ ⟨y.1.1, y.2.1⟩)
        obtain ⟨a₂, ha₂⟩ := (hW₂.bijective_grPow m).2 (grMk W₂ _ ⟨y.1.2, y.2.2⟩)
        obtain ⟨x₁, rfl⟩ := grMk_surjective W₁ (m : ℤ) a₁
        obtain ⟨x₂, rfl⟩ := grMk_surjective W₂ (m : ℤ) a₂
        rw [grPow_grMk] at ha₁ ha₂
        have h1 : (N₁ ^ m) x₁.1 - y.1.1 ∈ W₁ ((m : ℤ) - 2 * m - 1) :=
          (grMk_eq_grMk_iff W₁ ((m : ℤ) - 2 * m)
            ⟨(N₁ ^ m) x₁.1, map_pow_le_of_shift N₁ W₁ hW₁.maps_le m m ⟨x₁.1, x₁.2, rfl⟩⟩ ⟨y.1.1, y.2.1⟩).mp ha₁
        have h2 : (N₂ ^ m) x₂.1 - y.1.2 ∈ W₂ ((m : ℤ) - 2 * m - 1) :=
          (grMk_eq_grMk_iff W₂ ((m : ℤ) - 2 * m)
            ⟨(N₂ ^ m) x₂.1, map_pow_le_of_shift N₂ W₂ hW₂.maps_le m m ⟨x₂.1, x₂.2, rfl⟩⟩ ⟨y.1.2, y.2.2⟩).mp ha₂
        refine ⟨grMk W (m : ℤ) ⟨(x₁.1, x₂.1), ⟨x₁.2, x₂.2⟩⟩, ?_⟩
        rw [grPow_grMk, ← sub_eq_zero, ← map_sub, grMk_eq_zero_iff]
        change (N ^ m) (x₁.1, x₂.1) - y.1 ∈ W ((m : ℤ) - 2 * m - 1)
        rw [hpow]; exact ⟨h1, h2⟩
  exact congrFun ((eq_monodromyWeightFiltration_iff N hNp W).mpr hW).symm i

private lemma comp_pow_of_comm {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    {f : V₁ →ₗ[k] V₂} (hcomm : f.comp N₁ = N₂.comp f) (m : ℕ) :
    f.comp (N₁ ^ m) = (N₂ ^ m).comp f := by
  induction m with
  | zero => ext x; simp
  | succ m ihm =>
    ext x
    simp only [LinearMap.comp_apply, pow_succ', Module.End.mul_apply]
    calc f (N₁ ((N₁ ^ m) x)) = N₂ (f ((N₁ ^ m) x)) := LinearMap.congr_fun hcomm _
      _ = N₂ ((N₂ ^ m) (f x)) := by rw [show f ((N₁ ^ m) x) = (N₂ ^ m) (f x) from
          LinearMap.congr_fun ihm x]

/-- Functoriality: any linear map intertwining nilpotent endomorphisms preserves their
monodromy weight filtrations. -/
theorem map_monodromyWeightFiltration_le [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    (f : V₁ →ₗ[k] V₂) (hcomm : f.comp N₁ = N₂.comp f) (i : ℤ) :
    (monodromyWeightFiltration N₁ hN₁ i).map f ≤ monodromyWeightFiltration N₂ hN₂ i := by
  rw [monodromyWeightFiltration_eq_iSup_ker_inf_range hN₁ i,
    monodromyWeightFiltration_eq_iSup_ker_inf_range hN₂ i]
  rw [Submodule.map_iSup]; refine iSup_le fun p => ?_
  rw [Submodule.map_iSup]; refine iSup_le fun q => ?_
  rw [Submodule.map_iSup]; refine iSup_le fun hpq => ?_
  refine le_iSup₂_of_le p q (le_iSup_of_le hpq ?_)
  rintro _ ⟨x, ⟨hxker, y, rfl⟩, rfl⟩
  refine ⟨?_, ⟨f y, (LinearMap.congr_fun (comp_pow_of_comm hcomm q) y).symm⟩⟩
  change (N₂ ^ (p + 1)) (f ((N₁ ^ q) y)) = 0
  rw [← LinearMap.comp_apply, ← comp_pow_of_comm hcomm (p + 1), LinearMap.comp_apply,
    LinearMap.mem_ker.mp hxker, map_zero]

/-- Linear map on associated graded spaces induced by an intertwining map `f`. -/
noncomputable def grMapFun [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    (f : V₁ →ₗ[k] V₂) (hcomm : f.comp N₁ = N₂.comp f) (i : ℤ) :
    gr (monodromyWeightFiltration N₁ hN₁) i →ₗ[k]
    gr (monodromyWeightFiltration N₂ hN₂) i :=
  grMap f i i
    (map_monodromyWeightFiltration_le hN₁ hN₂ f hcomm i)
    (map_monodromyWeightFiltration_le hN₁ hN₂ f hcomm (i - 1))

/-- `grMapFun` commutes with `grPow`. -/
theorem grMapFun_comp_grPow [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    (f : V₁ →ₗ[k] V₂) (hcomm : f.comp N₁ = N₂.comp f) (i : ℤ) (m : ℕ) :
    (grMapFun hN₁ hN₂ f hcomm (i - 2 * m)).comp
      (grPow N₁ _ (isMonodromyWeightFiltration_monodromyWeightFiltration N₁ hN₁).maps_le i m) =
    (grPow N₂ _ (isMonodromyWeightFiltration_monodromyWeightFiltration N₂ hN₂).maps_le i m).comp
      (grMapFun hN₁ hN₂ f hcomm i) :=
  gr_hom_ext fun v => by
    simp only [LinearMap.comp_apply, grPow_grMk, grMapFun, grMap_grMk]
    exact grMk_val_eq _ (LinearMap.congr_fun (comp_pow_of_comm hcomm m) v.1)

/-- Isomorphism invariance: any intertwining linear equivalence carries `W_i(N₁)` onto `W_i(N₂)`. -/
theorem map_monodromyWeightFiltration_eq_of_equiv
    [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    (e : V₁ ≃ₗ[k] V₂) (hcomm : e.toLinearMap.comp N₁ = N₂.comp e.toLinearMap) (i : ℤ) :
    (monodromyWeightFiltration N₁ hN₁ i).map e.toLinearMap =
      monodromyWeightFiltration N₂ hN₂ i := by
  have hcomm_symm : e.symm.toLinearMap.comp N₂ = N₁.comp e.symm.toLinearMap := by
    ext x
    have := LinearMap.congr_fun hcomm (e.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact e.injective (by simp [this])
  apply le_antisymm (map_monodromyWeightFiltration_le hN₁ hN₂ e.toLinearMap hcomm i)
  intro y hy
  exact ⟨e.symm y,
    map_monodromyWeightFiltration_le hN₂ hN₁ e.symm.toLinearMap hcomm_symm i ⟨y, hy, rfl⟩,
    e.apply_symm_apply y⟩

/-- Scalar invariance: for any nonzero `c : k`, `W_•(c • N) = W_•(N)`. -/
theorem monodromyWeightFiltration_smul [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) {c : k} (hc : c ≠ 0) :
    monodromyWeightFiltration (c • N)
      (by obtain ⟨m, hm⟩ := hN; exact ⟨m, by rw [smul_pow, hm, smul_zero]⟩) =
    monodromyWeightFiltration N hN := by
  have hcN : IsNilpotent (c • N) := by
    obtain ⟨m, hm⟩ := hN; exact ⟨m, by rw [smul_pow, hm, smul_zero]⟩
  funext i
  rw [monodromyWeightFiltration_eq_iSup_ker_inf_range hcN i,
    monodromyWeightFiltration_eq_iSup_ker_inf_range hN i]
  congr 1; funext p; congr 1; funext q; congr 1; funext _
  congr 1
  · ext x; simp [smul_pow, hc]
  · ext x
    simp only [LinearMap.mem_range, smul_pow, LinearMap.smul_apply]
    exact ⟨fun ⟨y, hy⟩ => ⟨c ^ q • y, by rw [map_smul, hy]⟩,
           fun ⟨y, hy⟩ => ⟨(c ^ q)⁻¹ • y, by
             rw [map_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero q hc), one_smul, hy]⟩⟩

/-- Sign invariance: `W_•(-N) = W_•(N)`. -/
theorem monodromyWeightFiltration_neg [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) :
    monodromyWeightFiltration (-N) hN.neg = monodromyWeightFiltration N hN := by
  have h := monodromyWeightFiltration_smul hN (neg_ne_zero.mpr (one_ne_zero (α := k)))
  convert h using 2
  ext x; simp

end CompatibilityAndInvariance

section NonStrictnessCounterexample

variable {k : Type*} [Field k]

/-- The standard `2 × 2` nilpotent Jordan block on `Fin 2 → k`: `(a, b) ↦ (b, 0)`. -/
def jordanBlockTwo : Module.End k (Fin 2 → k) where
  toFun v := ![v 1, 0]
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

lemma jordanBlockTwo_sq : (jordanBlockTwo (k := k)) ^ 2 = 0 := by
  ext v i; fin_cases i <;> simp [sq, jordanBlockTwo]

lemma jordanBlockTwo_isNilpotent : IsNilpotent (jordanBlockTwo (k := k)) :=
  ⟨2, jordanBlockTwo_sq⟩

/-- Non-strictness of inclusions: on `Fin 2 → k` with `N(a, b) = (b, 0)`, the `N`-invariant
line `U = range N` satisfies `W_{-1}(U, 0) = ⊥` whereas `U ⊓ W_{-1}(V, N) = U ≠ ⊥`. -/
theorem nonStrictness_inclusion_counterexample :
    let N : Module.End k (Fin 2 → k) := jordanBlockTwo
    let U : Submodule k (Fin 2 → k) := LinearMap.range N
    let NU : Module.End k U := N.restrict fun x hx => by
      rcases hx with ⟨y, rfl⟩; exact ⟨N y, rfl⟩
    (∀ x : U, NU x = 0) ∧
    (monodromyWeightFiltration NU (by
      have h0 : NU = 0 := LinearMap.ext fun ⟨x, y, hy⟩ => Subtype.ext (by
        have := LinearMap.congr_fun (jordanBlockTwo_sq (k := k)) y
        simpa [NU, sq, N, ← hy] using this)
      rw [h0]; exact IsNilpotent.zero) (-1)).map U.subtype ≠
      U ⊓ monodromyWeightFiltration N jordanBlockTwo_isNilpotent (-1) := by
  intro N U NU
  have hNU0 : NU = 0 := LinearMap.ext fun ⟨x, y, hy⟩ => Subtype.ext (by
    have := LinearMap.congr_fun (jordanBlockTwo_sq (k := k)) y
    simpa [NU, sq, N, ← hy] using this)
  refine ⟨fun x => by rw [hNU0]; rfl, ?_⟩
  have hW_U : monodromyWeightFiltration NU (by rw [hNU0]; exact IsNilpotent.zero) (-1) = ⊥ := by
    have : monodromyWeightFiltration NU (by rw [hNU0]; exact IsNilpotent.zero) =
        monodromyWeightFiltration (0 : Module.End k U) IsNilpotent.zero := by congr 1
    rw [this, monodromyWeightFiltration_zero]; simp
  have hW_V : monodromyWeightFiltration N jordanBlockTwo_isNilpotent (-1) = U := by
    simpa [U, N] using
      monodromyWeightFiltration_neg_eq_range (jordanBlockTwo_isNilpotent (k := k)) (n := 1)
        (jordanBlockTwo_sq (k := k))
  rw [hW_U, Submodule.map_bot, hW_V, inf_idem]
  intro hbot
  have hmem : (![1, 0] : Fin 2 → k) ∈ U := ⟨![0, 1], by ext i; fin_cases i <;> simp [N, jordanBlockTwo]⟩
  rw [← hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (α := k) (by simpa using congrFun hmem 0)

/-- Non-strictness of projections: on `Fin 2 → k` with `N(a, b) = (b, 0)` and quotient
`Q = V ⧸ range N` with induced `N_Q = 0`, `(W_0(V, N)).map mkQ = ⊥` whereas `W_0(Q, 0) = ⊤ ≠ ⊥`. -/
theorem nonStrictness_projection_counterexample :
    let N : Module.End k (Fin 2 → k) := jordanBlockTwo
    let U : Submodule k (Fin 2 → k) := LinearMap.range N
    let NQ : Module.End k ((Fin 2 → k) ⧸ U) :=
      Submodule.mapQ U U N (by rintro _ ⟨y, rfl⟩; exact ⟨N y, rfl⟩)
    (monodromyWeightFiltration N jordanBlockTwo_isNilpotent 0).map U.mkQ ≠
      monodromyWeightFiltration NQ (by
        have h0 : NQ = 0 := LinearMap.ext fun q => by
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective U q
          change U.mkQ (N v) = 0
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact ⟨v, rfl⟩
        rw [h0]; exact IsNilpotent.zero) 0 := by
  intro N U NQ
  have hNQ0 : NQ = 0 := LinearMap.ext fun q => by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective U q
    change U.mkQ (N v) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact ⟨v, rfl⟩
  have hW_V0 : monodromyWeightFiltration N jordanBlockTwo_isNilpotent 0 = U := by
    have hker := monodromyWeightFiltration_sub_one_eq_ker (jordanBlockTwo_isNilpotent (k := k)) (n := 1)
      (jordanBlockTwo_sq (k := k))
    have hker_eq : LinearMap.ker (N ^ 1) = U := by
      ext v
      simp only [pow_one, LinearMap.mem_ker]
      constructor
      · intro hv
        have hv1 : v 1 = 0 := by simpa [N, jordanBlockTwo] using congrFun hv 0
        exact ⟨![0, v 0], by ext i; fin_cases i <;> simp [N, jordanBlockTwo, hv1]⟩
      · rintro ⟨w, rfl⟩; ext i; fin_cases i <;> simp [N, jordanBlockTwo]
    rw [show (0 : ℤ) = (1 : ℕ) - 1 by norm_num, hker]
    exact hker_eq
  have hW_Q0 : monodromyWeightFiltration NQ (by rw [hNQ0]; exact IsNilpotent.zero) 0 = ⊤ := by
    have : monodromyWeightFiltration NQ (by rw [hNQ0]; exact IsNilpotent.zero) =
        monodromyWeightFiltration (0 : Module.End k ((Fin 2 → k) ⧸ U)) IsNilpotent.zero := by
      congr 1
    rw [this, monodromyWeightFiltration_zero]; simp
  rw [hW_V0, hW_Q0]
  have hmap : U.map U.mkQ = ⊥ := by
    ext q; simp only [Submodule.mem_map, Submodule.mem_bot]
    exact ⟨fun ⟨x, hx, hxq⟩ => hxq.symm.trans (by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]),
           fun h => ⟨0, U.zero_mem, h ▸ map_zero _⟩⟩
  rw [hmap]
  intro hbot_top
  have hmem : U.mkQ ![0, 1] ∈ (⊥ : Submodule k ((Fin 2 → k) ⧸ U)) := by rw [hbot_top]; trivial
  rw [Submodule.mem_bot, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hmem
  rcases hmem with ⟨w, hw⟩
  have := congrFun hw 1
  simp [N, jordanBlockTwo] at this

end NonStrictnessCounterexample

end TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration
