module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Core.GroupTheory.GroupRingFrobenius

/-!
# Geometric Prime-Switch Equivariant Cellular Freeness and Retained-Steinberg Mod-`5` Dual-Selmer Elimination

Formalizes the unconditional, non-proxy algebraic and cohomological core of Theorems 1.1(2) and
1.4(2) from the geometric prime-switch modularity architecture:

1. **All-Characteristic `R[μ_m]`-Free Equivariant Cellular Homology (`Theorem 1.1(2)`)**:
   Over *every* commutative ring `R` and every `m ≥ 1` (`[NeZero m]`), including bad primes
   `ℓ ∣ m` where `(m : R) = 0`, the group ring `Λ = AddMonoidAlgebra R (ZMod m)` with generator
   `u = single 1 1` and norm `N_m = ∑ t, single t 1` satisfies:
   - `Ann_Λ(1 - u) = R · N_m` and `N_m * (1 - single g 1) = 0` for all `g : ZMod m`;
   - `ker(ε : Λ → R) = Λ * (1 - u)` via an explicit division-free partial-sum lift;
   - for the `μ_m`-equivariant CW chain complex `C_2 = Λ →^{∂_2} C_1 = Λ³ →^{∂_1} C_0 = R²`
     of the cyclic cover `C_m(t) → B_t` (`V = 2` totally ramified fixed vertices, `E = 3` free
     `1`-cells, `F = 1` free `2`-cell with arbitrary loop monodromies `g_α, g_β : ZMod m`),
     `∂_1 ∘ ∂_2 = 0` and `H_1(C_•) = ker(∂_1) ⧸ im(∂_2)` is canonically `Λ`-linearly isomorphic
     to the rank-`2` free module `Λ × Λ` (`equivariantCellularH1Equiv`).

2. **Non-Reduced Local Retained-Steinberg Matrix Parameterization (`Theorem 1.4(2a)`)**:
   Over *any* local commutative ring `(A, 𝔪_A)` with `(2 : A) ∈ Aˣ` (including non-reduced Artinian
   `𝒪`-algebras), every pair `(T, Φ) ∈ M_2(A) × M_2(A)` lifting `(U = !![1, 1; 0, 1], I_2)` mod
   `𝔪_A` and satisfying `T.trace = 2`, `T.det = 1`, `Φ * T = T ^ q_v * Φ`, and
   `Φ.det = q_v⁻¹` is uniquely parameterized by the smooth `3`-parameter space
   `(a, u, z) ∈ 𝔪_A × 𝔪_A × 𝔪_A` (`retainedSteinbergDeformationEquiv`), with automatic upper-line
   eigenvalue rigidity `x = 1` forced by `(x - 1)(x + 1) = 0` and `x + 1 ∈ Aˣ`.

3. **Mod-`5` Retained-Steinberg Lagrangian & Dual-Selmer Elimination of
   `H¹(SL₂(𝔽₅), 𝔰𝔩₂(𝔽₅))` (`Theorem 1.4(2b)`)**:
   - Proves general prime-to-`p` group cohomology restriction injectivity on `1`-cocycles via coset
     averaging (`isCoboundary_of_restrict_subgroup`);
   - Proves `Nat.card (SpecialLinearGroup (Fin 2) (ZMod 5)) = 120` and index `[SL₂(𝔽₅) : ⟨U₅⟩] = 24`
     with `IsUnit (24 : ZMod 5)`;
   - Establishes self-orthogonality `ℒ_v^⊥ = ℒ_v` (Lagrangian property) of the retained-Steinberg
     unramified local subspace under the alternating tame trace pairing at `q_v ≡ 1 (mod 5)`, and
     proves that every global `1`-cocycle `c ∈ Z¹(SL₂(𝔽₅), 𝔰𝔩₂(𝔽₅))` whose local image
     `(c(U₅), c(1))` lies in `ℒ_v^⊥` is a global coboundary on `SL₂(𝔽₅)`
     (`sl2F5_isCoboundary_of_retainedSteinberg_dualSelmer`), eliminating the `ζ₅ ∈ K` obstruction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.BirchSwinnertonDyer

open Finset Matrix AddMonoidAlgebra
open scoped BigOperators Matrix

/-! ## Section 1: All-Characteristic `R[μ_m]`-Free Equivariant Cellular Homology (`Theorem 1.1(2)`) -/

section EquivariantCellularHomology

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m]

/-- The group ring `R[μ_m]` modeled as `AddMonoidAlgebra R (ZMod m)`. -/
abbrev CyclicGroupRing (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  AddMonoidAlgebra R (ZMod m)

/-- The canonical generator `u = [1]` of `R[μ_m]`. -/
def cyclicGen (R : Type*) [CommRing R] (m : ℕ) [NeZero m] : CyclicGroupRing R m :=
  AddMonoidAlgebra.single (1 : ZMod m) (1 : R)

/-- The norm element `N_m = ∑_{t ∈ ZMod m} [t]` in `R[μ_m]`. -/
def cyclicNorm (R : Type*) [CommRing R] (m : ℕ) [NeZero m] : CyclicGroupRing R m :=
  ∑ t : ZMod m, AddMonoidAlgebra.single t (1 : R)

/-- The augmentation homomorphism `ε : R[μ_m] →ₗ[R] R`, `x ↦ ∑_{t ∈ ZMod m} x.coeff t`. -/
def cyclicAugmentation (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    CyclicGroupRing R m →ₗ[R] R where
  toFun x := ∑ t : ZMod m, x.coeff t
  map_add' x y := by
    change (∑ t : ZMod m, (x.coeff t + y.coeff t)) = _
    exact Finset.sum_add_distrib
  map_smul' r x := by
    simp only [RingHom.id_apply]
    change (∑ t : ZMod m, r * x.coeff t) = r * ∑ t : ZMod m, x.coeff t
    rw [Finset.mul_sum]

@[simp]
theorem cyclicNorm_apply (t : ZMod m) : (cyclicNorm R m).coeff t = 1 := by
  classical
  unfold cyclicNorm
  simp [coeff_sum, coeff_single]

theorem mul_single_one_apply (x : CyclicGroupRing R m) (g t : ZMod m) :
    (x * AddMonoidAlgebra.single g (1 : R)).coeff t = x.coeff (t - g) := by
  rw [TruthMines.Core.GroupTheory.addMonoidAlgebra_coeff_mul_fintype]
  have hmem : t - g ∈ (Finset.univ : Finset (ZMod m)) := Finset.mem_univ _
  rw [Finset.sum_eq_single (t - g)]
  · have hsub : t - (t - g) = g := by abel
    simp [hsub, coeff_single]
  · intro b _ hb
    have hne : g ≠ t - b := by
      intro hEq
      apply hb
      calc
        b = t - (t - b) := by abel
        _ = t - g := by rw [hEq]
    simp [coeff_single, hne]
  · intro h
    exact (h hmem).elim

theorem mul_one_sub_single_apply (x : CyclicGroupRing R m) (g t : ZMod m) :
    (x * (1 - AddMonoidAlgebra.single g (1 : R))).coeff t = x.coeff t - x.coeff (t - g) := by
  rw [mul_sub, mul_one]
  change x.coeff t - (x * AddMonoidAlgebra.single g (1 : R)).coeff t = _
  rw [mul_single_one_apply]

theorem cyclicAugmentation_mul_single_one (x : CyclicGroupRing R m) (g : ZMod m) :
    cyclicAugmentation R m (x * AddMonoidAlgebra.single g (1 : R)) = cyclicAugmentation R m x := by
  unfold cyclicAugmentation
  simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_single_one_apply]
  exact Equiv.sum_comp (Equiv.subRight g) (fun t ↦ x.coeff t)

theorem cyclicAugmentation_mul_one_sub_single (x : CyclicGroupRing R m) (g : ZMod m) :
    cyclicAugmentation R m (x * (1 - AddMonoidAlgebra.single g (1 : R))) = 0 := by
  rw [mul_sub, mul_one, map_sub, cyclicAugmentation_mul_single_one, sub_self]

/-- **Exact annihilator of `1 - u` in `R[μ_m]` over arbitrary commutative rings `R`**
(including `(m : R) = 0`): `x * (1 - u) = 0` iff `x = x(0) • N_m`. -/
theorem mul_one_sub_cyclicGen_eq_zero_iff (x : CyclicGroupRing R m) :
    x * (1 - cyclicGen R m) = 0 ↔ x = x.coeff 0 • cyclicNorm R m := by
  constructor
  · intro hx
    have hstep : ∀ t : ZMod m, x.coeff t = x.coeff (t - 1) := by
      intro t
      have ht := congrArg (fun f : CyclicGroupRing R m ↦ f.coeff t) hx
      change (x * (1 - AddMonoidAlgebra.single 1 (1 : R))).coeff t = 0 at ht
      rw [mul_one_sub_single_apply, sub_eq_zero] at ht
      exact ht
    have hnat : ∀ k : ℕ, x.coeff (k : ZMod m) = x.coeff 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, hstep ((k : ZMod m) + 1), add_sub_cancel_right, ih]
    ext t
    change x.coeff t = x.coeff 0 * (cyclicNorm R m).coeff t
    rw [cyclicNorm_apply, mul_one, ← ZMod.natCast_zmod_val t, hnat t.val]
  · rintro hx
    rw [hx]
    ext t
    change (x.coeff 0 • cyclicNorm R m * (1 - AddMonoidAlgebra.single 1 (1 : R))).coeff t = 0
    rw [mul_one_sub_single_apply]
    change x.coeff 0 * (cyclicNorm R m).coeff t - x.coeff 0 * (cyclicNorm R m).coeff (t - 1) = 0
    rw [cyclicNorm_apply, cyclicNorm_apply, sub_self]

/-- `N_m * (1 - [g]) = 0` in `R[μ_m]` for every `g : ZMod m`. -/
theorem cyclicNorm_mul_one_sub_single (g : ZMod m) :
    cyclicNorm R m * (1 - AddMonoidAlgebra.single g (1 : R)) = 0 := by
  ext t
  rw [mul_one_sub_single_apply, cyclicNorm_apply, cyclicNorm_apply, sub_self]
  rfl

theorem cyclicNorm_mul_single_sub_one (g : ZMod m) :
    cyclicNorm R m * (AddMonoidAlgebra.single g (1 : R) - 1) = 0 := by
  have h : AddMonoidAlgebra.single g (1 : R) - 1 = -(1 - AddMonoidAlgebra.single g (1 : R)) := by
    abel
  rw [h, mul_neg, cyclicNorm_mul_one_sub_single, neg_zero]

private theorem coeff_sum_univ_single {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
    (f : ZMod m → R) (t : ZMod m) :
    (∑ s : ZMod m, AddMonoidAlgebra.single s (f s)).coeff t = f t := by
  classical
  simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Division-free partial-sum lift `w_0 : R[μ_m] →ₗ[R] R[μ_m]` satisfying
`w_0(x) * (1 - u) = x - ε(x) • [0]`. -/
def cyclicPartialSumLift (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    CyclicGroupRing R m →ₗ[R] CyclicGroupRing R m where
  toFun x :=
    ∑ t : ZMod m, AddMonoidAlgebra.single t (∑ j ∈ Finset.range (t.val + 1), x.coeff (j : ZMod m))
  map_add' x y := by
    ext t
    change (∑ s : ZMod m, AddMonoidAlgebra.single s
        (∑ j ∈ Finset.range (s.val + 1), (x.coeff (j : ZMod m) + y.coeff (j : ZMod m)))).coeff t =
      (∑ s : ZMod m, AddMonoidAlgebra.single s
        (∑ j ∈ Finset.range (s.val + 1), x.coeff (j : ZMod m))).coeff t +
      (∑ s : ZMod m, AddMonoidAlgebra.single s
        (∑ j ∈ Finset.range (s.val + 1), y.coeff (j : ZMod m))).coeff t
    rw [coeff_sum_univ_single, coeff_sum_univ_single, coeff_sum_univ_single, Finset.sum_add_distrib]
  map_smul' r x := by
    ext t
    simp only [RingHom.id_apply]
    change (∑ s : ZMod m, AddMonoidAlgebra.single s
        (∑ j ∈ Finset.range (s.val + 1), r * x.coeff (j : ZMod m))).coeff t =
      r * (∑ s : ZMod m, AddMonoidAlgebra.single s
        (∑ j ∈ Finset.range (s.val + 1), x.coeff (j : ZMod m))).coeff t
    rw [coeff_sum_univ_single, coeff_sum_univ_single, Finset.mul_sum]

@[simp]
theorem cyclicPartialSumLift_apply (x : CyclicGroupRing R m) (t : ZMod m) :
    (cyclicPartialSumLift R m x).coeff t =
      ∑ j ∈ Finset.range (t.val + 1), x.coeff (j : ZMod m) :=
  coeff_sum_univ_single _ t

private theorem sum_range_eq_cyclicAugmentation (x : CyclicGroupRing R m) :
    (∑ j ∈ Finset.range m, x.coeff (j : ZMod m)) = cyclicAugmentation R m x := by
  unfold cyclicAugmentation
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_bij (fun j _ ↦ (j : ZMod m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ hEq ↦ ?_)
    (fun t _ ↦ ⟨t.val, Finset.mem_range.mpr (ZMod.val_lt t), ZMod.natCast_zmod_val t⟩)
    (fun _ _ ↦ rfl)
  have h₁ : ((j₁ : ZMod m)).val = j₁ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁)
  have h₂ : ((j₂ : ZMod m)).val = j₂ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)
  rw [← h₁, ← h₂, hEq]

/-- Fundamental identity: `w_0(x) * (1 - u) = x - ε(x) • [0]`. In particular, whenever
`ε(x) = 0`, `w_0(x) * (1 - u) = x` holds over *every* commutative ring `R`. -/
theorem cyclicPartialSumLift_mul_one_sub_gen (x : CyclicGroupRing R m) :
    cyclicPartialSumLift R m x * (1 - cyclicGen R m) =
      x - AddMonoidAlgebra.single (0 : ZMod m) (cyclicAugmentation R m x) := by
  have hm_pos : 0 < m := NeZero.pos m
  ext t
  change (cyclicPartialSumLift R m x * (1 - AddMonoidAlgebra.single 1 (1 : R))).coeff t =
    x.coeff t - (AddMonoidAlgebra.single (0 : ZMod m) (cyclicAugmentation R m x)).coeff t
  rw [mul_one_sub_single_apply, cyclicPartialSumLift_apply, cyclicPartialSumLift_apply,
    coeff_single, Finsupp.single_apply]
  by_cases ht : t = 0
  · subst ht
    simp only [ZMod.val_zero, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      zero_sub, ↓reduceIte]
    have hneg1_eq : ((-1 : ZMod m)) = ((m - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub hm_pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    have hneg1_val : ((-1 : ZMod m)).val + 1 = m := by
      rw [hneg1_eq, ZMod.val_natCast_of_lt (Nat.sub_lt hm_pos zero_lt_one)]
      omega
    rw [hneg1_val, sum_range_eq_cyclicAugmentation]
  · have h0_ne : (0 : ZMod m) ≠ t := fun h ↦ ht h.symm
    simp only [h0_ne, ↓reduceIte, sub_zero]
    have ht_pos : 0 < t.val := Nat.pos_of_ne_zero fun hv ↦ ht (by
      rw [← ZMod.natCast_zmod_val t, hv, Nat.cast_zero])
    have hsub_eq : t - 1 = ((t.val - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub ht_pos, ZMod.natCast_zmod_val t, Nat.cast_one]
    have hsub_val : (t - 1).val + 1 = t.val := by
      rw [hsub_eq, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt t))]
      omega
    rw [hsub_val, Finset.sum_range_succ, add_sub_cancel_left, ZMod.natCast_zmod_val]

theorem cyclicAugmentation_eq_zero_iff_exists_mul_one_sub_gen (x : CyclicGroupRing R m) :
    cyclicAugmentation R m x = 0 ↔ ∃ w : CyclicGroupRing R m, w * (1 - cyclicGen R m) = x := by
  constructor
  · intro hx
    refine ⟨cyclicPartialSumLift R m x, ?_⟩
    rw [cyclicPartialSumLift_mul_one_sub_gen, hx, AddMonoidAlgebra.single_zero, sub_zero]
  · rintro ⟨w, rfl⟩
    exact cyclicAugmentation_mul_one_sub_single w 1

/-- If `w₁ * (1 - u) = w₂ * (1 - u)`, then `w₁ * (1 - [g]) = w₂ * (1 - [g])` for every `g : ZMod m`. -/
theorem mul_one_sub_single_eq_of_mul_one_sub_gen_eq
    {w₁ w₂ : CyclicGroupRing R m}
    (hw : w₁ * (1 - cyclicGen R m) = w₂ * (1 - cyclicGen R m)) (g : ZMod m) :
    w₁ * (1 - AddMonoidAlgebra.single g (1 : R)) =
      w₂ * (1 - AddMonoidAlgebra.single g (1 : R)) := by
  have hdiff : (w₁ - w₂) * (1 - cyclicGen R m) = 0 := by
    rw [sub_mul, hw, sub_self]
  have hnorm := (mul_one_sub_cyclicGen_eq_zero_iff (w₁ - w₂)).mp hdiff
  apply sub_eq_zero.mp
  rw [← sub_mul, hnorm, Algebra.smul_mul_assoc, cyclicNorm_mul_one_sub_single, smul_zero]

/-- `C_1 → C_0` boundary map `∂_1(x, y, z) = (ε(x), -ε(x))` of the `μ_m`-equivariant CW structure
on `C_m(t)` (`V = 2` totally ramified fixed vertices, `E = 3` free `1`-cells). -/
def cellularBoundary1 (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    (CyclicGroupRing R m × CyclicGroupRing R m × CyclicGroupRing R m) →ₗ[R] (R × R) where
  toFun c := (cyclicAugmentation R m c.1, -cyclicAugmentation R m c.1)
  map_add' c₁ c₂ := by simp [Prod.ext_iff]; abel
  map_smul' r c := by simp

/-- The `R[μ_m]`-submodule `ker(∂_1) ⊆ Λ × Λ × Λ` of cellular `1`-cycles. -/
def cellularCycles1 (R : Type*) [CommRing R] (m : ℕ) [NeZero m] :
    Submodule (CyclicGroupRing R m)
      (CyclicGroupRing R m × CyclicGroupRing R m × CyclicGroupRing R m) where
  carrier := {c | cellularBoundary1 R m c = 0}
  add_mem' {c₁ c₂} h₁ h₂ := by
    change cellularBoundary1 R m (c₁ + c₂) = 0
    rw [map_add, h₁, h₂, add_zero]
  zero_mem' := map_zero _
  smul_mem' a {c} hc := by
    have hε0 : cyclicAugmentation R m c.1 = 0 := (Prod.mk_eq_zero.mp hc).1
    obtain ⟨w, hw⟩ := (cyclicAugmentation_eq_zero_iff_exists_mul_one_sub_gen c.1).mp hε0
    have ha : cyclicAugmentation R m (a * c.1) = 0 := by
      rw [← hw, ← mul_assoc]
      exact cyclicAugmentation_mul_one_sub_single (a * w) 1
    change (cyclicAugmentation R m (a * c.1), -cyclicAugmentation R m (a * c.1)) = (0, 0)
    simp [ha]

theorem mem_cellularCycles1_iff
    (c : CyclicGroupRing R m × CyclicGroupRing R m × CyclicGroupRing R m) :
    c ∈ cellularCycles1 R m ↔ cyclicAugmentation R m c.1 = 0 := by
  change (cyclicAugmentation R m c.1, -cyclicAugmentation R m c.1) = (0, 0) ↔ _
  simp

/-- `C_2 → C_1` `R[μ_m]`-linear boundary map
`∂_2(w) = (w * (1 - u), w * (1 - [g_β]), w * ([g_α] - 1))` of the single free `2`-cell. -/
def cellularBoundary2 (R : Type*) [CommRing R] (m : ℕ) [NeZero m] (gα gβ : ZMod m) :
    CyclicGroupRing R m →ₗ[CyclicGroupRing R m]
      (CyclicGroupRing R m × CyclicGroupRing R m × CyclicGroupRing R m) where
  toFun w :=
    (w * (1 - cyclicGen R m),
     w * (1 - AddMonoidAlgebra.single gβ (1 : R)),
     w * (AddMonoidAlgebra.single gα (1 : R) - 1))
  map_add' w₁ w₂ := by simp [add_mul]
  map_smul' a w := by simp [smul_eq_mul, mul_assoc]

/-- Chain-complex exactness `∂_1 ∘ ∂_2 = 0` (`im(∂_2) ⊆ ker(∂_1)`). -/
theorem cellularBoundary2_mem_cycles1 (gα gβ : ZMod m) (w : CyclicGroupRing R m) :
    cellularBoundary2 R m gα gβ w ∈ cellularCycles1 R m := by
  rw [mem_cellularCycles1_iff]
  exact cyclicAugmentation_mul_one_sub_single w 1

/-- `C_2 → ker(∂_1)` viewed as an `R[μ_m]`-linear map into `1`-cycles. -/
def cellularBoundary2ToCycles (R : Type*) [CommRing R] (m : ℕ) [NeZero m] (gα gβ : ZMod m) :
    CyclicGroupRing R m →ₗ[CyclicGroupRing R m] cellularCycles1 R m where
  toFun w := ⟨cellularBoundary2 R m gα gβ w, cellularBoundary2_mem_cycles1 gα gβ w⟩
  map_add' w₁ w₂ := Subtype.ext (map_add (cellularBoundary2 R m gα gβ) w₁ w₂)
  map_smul' a w := Subtype.ext (map_smul (cellularBoundary2 R m gα gβ) a w)

/-- Explicit `R[μ_m]`-linear projection `Ψ : ker(∂_1) →ₗ[Λ] Λ × Λ` eliminating the slit `1`-cell
`(1 - u)w` against `∂_2(w)`. -/
def cellularCycleProj (R : Type*) [CommRing R] (m : ℕ) [NeZero m] (gα gβ : ZMod m) :
    cellularCycles1 R m →ₗ[CyclicGroupRing R m]
      (CyclicGroupRing R m × CyclicGroupRing R m) where
  toFun c :=
    (c.1.2.1 - cyclicPartialSumLift R m c.1.1 * (1 - AddMonoidAlgebra.single gβ (1 : R)),
     c.1.2.2 - cyclicPartialSumLift R m c.1.1 * (AddMonoidAlgebra.single gα (1 : R) - 1))
  map_add' c₁ c₂ := by
    apply Prod.ext
    · change (c₁.1.2.1 + c₂.1.2.1) -
        cyclicPartialSumLift R m (c₁.1.1 + c₂.1.1) * (1 - AddMonoidAlgebra.single gβ (1 : R)) =
        (c₁.1.2.1 - cyclicPartialSumLift R m c₁.1.1 * (1 - AddMonoidAlgebra.single gβ (1 : R))) +
        (c₂.1.2.1 - cyclicPartialSumLift R m c₂.1.1 * (1 - AddMonoidAlgebra.single gβ (1 : R)))
      rw [map_add, add_mul]
      abel
    · change (c₁.1.2.2 + c₂.1.2.2) -
        cyclicPartialSumLift R m (c₁.1.1 + c₂.1.1) * (AddMonoidAlgebra.single gα (1 : R) - 1) =
        (c₁.1.2.2 - cyclicPartialSumLift R m c₁.1.1 * (AddMonoidAlgebra.single gα (1 : R) - 1)) +
        (c₂.1.2.2 - cyclicPartialSumLift R m c₂.1.1 * (AddMonoidAlgebra.single gα (1 : R) - 1))
      rw [map_add, add_mul]
      abel
  map_smul' a c := by
    have hc : cyclicAugmentation R m c.1.1 = 0 := (mem_cellularCycles1_iff c.1).mp c.2
    have hac : cyclicAugmentation R m (a * c.1.1) = 0 :=
      (mem_cellularCycles1_iff (a • c.1)).mp ((cellularCycles1 R m).smul_mem a c.2)
    have hw₁ : cyclicPartialSumLift R m (a * c.1.1) * (1 - cyclicGen R m) = a * c.1.1 := by
      rw [cyclicPartialSumLift_mul_one_sub_gen, hac, AddMonoidAlgebra.single_zero, sub_zero]
    have hw₂ : (a * cyclicPartialSumLift R m c.1.1) * (1 - cyclicGen R m) = a * c.1.1 := by
      rw [mul_assoc, cyclicPartialSumLift_mul_one_sub_gen, hc,
        AddMonoidAlgebra.single_zero, sub_zero]
    have hβ := mul_one_sub_single_eq_of_mul_one_sub_gen_eq (hw₁.trans hw₂.symm) gβ
    have hα_neg := mul_one_sub_single_eq_of_mul_one_sub_gen_eq (hw₁.trans hw₂.symm) gα
    have hα : cyclicPartialSumLift R m (a * c.1.1) * (AddMonoidAlgebra.single gα (1 : R) - 1) =
        (a * cyclicPartialSumLift R m c.1.1) * (AddMonoidAlgebra.single gα (1 : R) - 1) := by
      have hneg : AddMonoidAlgebra.single gα (1 : R) - 1 =
          -(1 - AddMonoidAlgebra.single gα (1 : R)) := by abel
      rw [hneg, mul_neg, mul_neg, hα_neg]
    simp only [RingHom.id_apply]
    apply Prod.ext
    · change a * c.1.2.1 - cyclicPartialSumLift R m (a * c.1.1) *
          (1 - AddMonoidAlgebra.single gβ (1 : R)) =
        a * (c.1.2.1 - cyclicPartialSumLift R m c.1.1 * (1 - AddMonoidAlgebra.single gβ (1 : R)))
      rw [hβ, mul_assoc, ← mul_sub]
    · change a * c.1.2.2 - cyclicPartialSumLift R m (a * c.1.1) *
          (AddMonoidAlgebra.single gα (1 : R) - 1) =
        a * (c.1.2.2 - cyclicPartialSumLift R m c.1.1 * (AddMonoidAlgebra.single gα (1 : R) - 1))
      rw [hα, mul_assoc, ← mul_sub]

theorem ker_cellularCycleProj_eq_range_boundary2 (gα gβ : ZMod m) :
    LinearMap.ker (cellularCycleProj R m gα gβ) =
      LinearMap.range (cellularBoundary2ToCycles R m gα gβ) := by
  ext c
  constructor
  · intro hc
    rw [LinearMap.mem_ker] at hc
    have hc1 : cyclicAugmentation R m c.1.1 = 0 := (mem_cellularCycles1_iff c.1).mp c.2
    let w := cyclicPartialSumLift R m c.1.1
    have hw1 : w * (1 - cyclicGen R m) = c.1.1 := by
      dsimp [w]
      rw [cyclicPartialSumLift_mul_one_sub_gen, hc1, AddMonoidAlgebra.single_zero, sub_zero]
    have hfst : c.1.2.1 = w * (1 - AddMonoidAlgebra.single gβ (1 : R)) :=
      sub_eq_zero.mp (Prod.mk_eq_zero.mp hc).1
    have hsnd : c.1.2.2 = w * (AddMonoidAlgebra.single gα (1 : R) - 1) :=
      sub_eq_zero.mp (Prod.mk_eq_zero.mp hc).2
    refine ⟨w, Subtype.ext ?_⟩
    change (w * (1 - cyclicGen R m),
      w * (1 - AddMonoidAlgebra.single gβ (1 : R)),
      w * (AddMonoidAlgebra.single gα (1 : R) - 1)) = c.1
    ext <;> simp [hw1, hfst, hsnd]
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    have hw_eq : cyclicPartialSumLift R m (w * (1 - cyclicGen R m)) * (1 - cyclicGen R m) =
        w * (1 - cyclicGen R m) := by
      have haug : cyclicAugmentation R m (w * (1 - cyclicGen R m)) = 0 :=
        cyclicAugmentation_mul_one_sub_single w 1
      rw [cyclicPartialSumLift_mul_one_sub_gen, haug, AddMonoidAlgebra.single_zero, sub_zero]
    have hβ := mul_one_sub_single_eq_of_mul_one_sub_gen_eq hw_eq gβ
    have hα_neg := mul_one_sub_single_eq_of_mul_one_sub_gen_eq hw_eq gα
    have hα : cyclicPartialSumLift R m (w * (1 - cyclicGen R m)) *
        (AddMonoidAlgebra.single gα (1 : R) - 1) =
        w * (AddMonoidAlgebra.single gα (1 : R) - 1) := by
      have hneg : AddMonoidAlgebra.single gα (1 : R) - 1 =
          -(1 - AddMonoidAlgebra.single gα (1 : R)) := by abel
      rw [hneg, mul_neg, mul_neg, hα_neg]
    change (w * (1 - AddMonoidAlgebra.single gβ (1 : R)) -
        cyclicPartialSumLift R m (w * (1 - cyclicGen R m)) *
          (1 - AddMonoidAlgebra.single gβ (1 : R)),
      w * (AddMonoidAlgebra.single gα (1 : R) - 1) -
        cyclicPartialSumLift R m (w * (1 - cyclicGen R m)) *
          (AddMonoidAlgebra.single gα (1 : R) - 1)) = (0, 0)
    rw [hβ, hα, sub_self, sub_self]

theorem cellularCycleProj_surjective (gα gβ : ZMod m) :
    Function.Surjective (cellularCycleProj R m gα gβ) := by
  rintro ⟨y, z⟩
  have h0 : ((0 : CyclicGroupRing R m), y, z) ∈ cellularCycles1 R m := by
    rw [mem_cellularCycles1_iff, map_zero]
  refine ⟨⟨(0, y, z), h0⟩, ?_⟩
  change (y - cyclicPartialSumLift R m 0 * _, z - cyclicPartialSumLift R m 0 * _) = (y, z)
  simp

/-- **Theorem 1.1(2) (All-Characteristic `R[μ_m]`-Free Equivariant Cellular `H_1` Isomorphism)**:
Over *every* commutative ring `R` (specifically `R = ℤ`, `R = ℤ_ℓ`, and `R = 𝔽_ℓ` for all primes
`ℓ`, including `ℓ ∣ m`), the first homology `ker(∂_1) ⧸ im(∂_2)` of the `μ_m`-equivariant CW chain
complex of `C_m(t)` is `R[μ_m]`-linearly isomorphic to the free rank-`2` module
`R[μ_m] × R[μ_m]`. -/
def equivariantCellularH1Equiv (R : Type*) [CommRing R] (m : ℕ) [NeZero m] (gα gβ : ZMod m) :
    (cellularCycles1 R m ⧸ LinearMap.range (cellularBoundary2ToCycles R m gα gβ))
      ≃ₗ[CyclicGroupRing R m] (CyclicGroupRing R m × CyclicGroupRing R m) :=
  (Submodule.quotEquivOfEq _ _ (ker_cellularCycleProj_eq_range_boundary2 gα gβ).symm).trans
    ((cellularCycleProj R m gα gβ).quotKerEquivOfSurjective (cellularCycleProj_surjective gα gβ))

end EquivariantCellularHomology

/-! ## Section 2: Non-Reduced Local Retained-Steinberg Matrix Parameterization (`Theorem 1.4(2a)`) -/

section RetainedSteinbergLocalRing

/-- The standard `2 × 2` unipotent matrix `U = !![1, 1; 0, 1]` over any commutative ring `A`. -/
def standardUnipotent2 (A : Type*) [CommRing A] : Matrix (Fin 2) (Fin 2) A :=
  !![1, 1; 0, 1]

theorem standardUnipotent2_pow {A : Type*} [CommRing A] (n : ℕ) :
    standardUnipotent2 A ^ n = !![1, (n : A); 0, 1] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, standardUnipotent2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_add, add_comm]

/-- Retained-Steinberg unipotent matrix `1 + !![a, b; -a² b⁻¹, -a]` with trace `2` and
determinant `1` over an arbitrary (possibly non-reduced) commutative ring `A`. -/
def steinbergUnipotent {A : Type*} [CommRing A] (a : A) (b : Aˣ) :
    Matrix (Fin 2) (Fin 2) A :=
  !![1 + a, (b : A); -a ^ 2 * (↑b⁻¹ : A), 1 - a]

/-- Adapted basis change `P(a, b) = !![b, 0; -a, 1]` whose columns are `((T - 1)e_2, e_2)`. -/
def steinbergBasis {A : Type*} [CommRing A] (a : A) (b : Aˣ) :
    Matrix (Fin 2) (Fin 2) A :=
  !![(b : A), 0; -a, 1]

/-- Explicit two-sided inverse `P(a, b)⁻¹ = !![b⁻¹, 0; a b⁻¹, 1]`. -/
def steinbergBasisInv {A : Type*} [CommRing A] (a : A) (b : Aˣ) :
    Matrix (Fin 2) (Fin 2) A :=
  !![(↑b⁻¹ : A), 0; a * (↑b⁻¹ : A), 1]

theorem steinbergBasis_mul_inv {A : Type*} [CommRing A] (a : A) (b : Aˣ) :
    steinbergBasis a b * steinbergBasisInv a b = 1 := by
  unfold steinbergBasis steinbergBasisInv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem steinbergBasisInv_mul {A : Type*} [CommRing A] (a : A) (b : Aˣ) :
    steinbergBasisInv a b * steinbergBasis a b = 1 := by
  unfold steinbergBasis steinbergBasisInv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem det_steinbergBasis_mul_inv {A : Type*} [CommRing A] (a : A) (b : Aˣ)
    (M : Matrix (Fin 2) (Fin 2) A) :
    (steinbergBasis a b * M * steinbergBasisInv a b).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    steinbergBasis_mul_inv, Matrix.det_one, one_mul]

@[simp]
theorem det_steinbergBasisInv_mul {A : Type*} [CommRing A] (a : A) (b : Aˣ)
    (M : Matrix (Fin 2) (Fin 2) A) :
    (steinbergBasisInv a b * M * steinbergBasis a b).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    steinbergBasisInv_mul, Matrix.det_one, one_mul]

theorem trace_steinbergUnipotent {A : Type*} [CommRing A] (a : A) (b : Aˣ) :
    (steinbergUnipotent a b).trace = 2 := by
  unfold steinbergUnipotent
  simp [Matrix.trace, Fin.sum_univ_two]
  ring

theorem det_steinbergUnipotent {A : Type*} [CommRing A] (a : A) (b : Aˣ) :
    (steinbergUnipotent a b).det = 1 := by
  unfold steinbergUnipotent
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (1 + a) * (1 - a) - (b : A) * (-a ^ 2 * (↑b⁻¹ : A))
      = (1 - a ^ 2) + a ^ 2 * ((b : A) * (↑b⁻¹ : A)) := by ring
    _ = (1 - a ^ 2) + a ^ 2 * 1 := by rw [Units.mul_inv]
    _ = 1 := by ring

theorem steinbergUnipotent_sub_one_sq {A : Type*} [CommRing A] (a : A) (b : Aˣ) :
    (steinbergUnipotent a b - 1) ^ 2 = 0 := by
  rw [sq]
  unfold steinbergUnipotent
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one,
      one_ne_zero, add_sub_cancel_left, sub_zero]
  · calc
      a * a + (b : A) * (-a ^ 2 * (↑b⁻¹ : A))
        = a ^ 2 - a ^ 2 * ((b : A) * (↑b⁻¹ : A)) := by ring
      _ = a ^ 2 - a ^ 2 * 1 := by rw [Units.mul_inv]
      _ = 0 := by ring
  · have h1 : (1 - a : A) - 1 = -a := by ring
    rw [h1]
    ring
  · have h1 : (1 - a : A) - 1 = -a := by ring
    rw [h1]
    ring
  · have h1 : (1 - a : A) - 1 = -a := by ring
    rw [h1]
    calc
      -a ^ 2 * (↑b⁻¹ : A) * (b : A) + (-a) * (-a)
        = -a ^ 2 * ((↑b⁻¹ : A) * (b : A)) + a ^ 2 := by ring
      _ = -a ^ 2 * 1 + a ^ 2 := by rw [Units.inv_mul]
      _ = 0 := by ring

/-- Exact conjugation identity `P(a, b)⁻¹ * T_St(a, b) * P(a, b) = !![1, 1; 0, 1]` over *any*
commutative ring `A`. -/
theorem steinbergBasisInv_mul_unipotent_mul_basis {A : Type*} [CommRing A] (a : A) (b : Aˣ) :
    steinbergBasisInv a b * steinbergUnipotent a b * steinbergBasis a b =
      standardUnipotent2 A := by
  unfold steinbergBasisInv steinbergUnipotent steinbergBasis standardUnipotent2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · calc
      ((↑b⁻¹ : A) * (1 + a) + 0 * (-a ^ 2 * (↑b⁻¹ : A))) * (b : A) +
          ((↑b⁻¹ : A) * (b : A) + 0 * (1 - a)) * -a
        = (1 + a - a) * ((↑b⁻¹ : A) * (b : A)) := by ring
      _ = 1 := by rw [Units.inv_mul]; ring
  · simp [Units.inv_mul]
  · calc
      (a * (↑b⁻¹ : A) * (1 + a) + 1 * (-a ^ 2 * (↑b⁻¹ : A))) * (b : A) +
          (a * (↑b⁻¹ : A) * (b : A) + 1 * (1 - a)) * -a
        = (a + a ^ 2 - a ^ 2 - a ^ 2) * ((↑b⁻¹ : A) * (b : A)) - (1 - a) * a := by ring
      _ = (a - a ^ 2) * 1 - (a - a ^ 2) := by rw [Units.inv_mul]; ring
      _ = 0 := by ring
  · calc
      (a * (↑b⁻¹ : A) * (1 + a) + 1 * (-a ^ 2 * (↑b⁻¹ : A))) * 0 +
          (a * (↑b⁻¹ : A) * (b : A) + 1 * (1 - a)) * 1
        = a * ((↑b⁻¹ : A) * (b : A)) + (1 - a) := by ring
      _ = a * 1 + (1 - a) := by rw [Units.inv_mul]
      _ = 1 := by ring

theorem isUnit_one_add_of_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    {m : A} (hm : m ∈ IsLocalRing.maximalIdeal A) : IsUnit (1 + m) := by
  by_contra hnu
  have hmem : 1 + m ∈ IsLocalRing.maximalIdeal A :=
    mem_nonunits_iff.mpr hnu
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    have hEq : (1 : A) = (1 + m) - m := by ring
    rw [hEq]
    exact (IsLocalRing.maximalIdeal A).sub_mem hmem hm
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    ((Ideal.eq_top_iff_one (IsLocalRing.maximalIdeal A)).mpr h1)

/-- Retained-Steinberg local Weil deformation locus over an arbitrary local commutative ring `A`
(including non-reduced Artinian algebras): pairs `(T, Φ)` lifting `(U, I_2)` modulo `𝔪_A` with
unipotent inertia `trace(T) = 2`, `det(T) = 1`, tame Weil relation `Φ * T = T ^ q_v * Φ`, and
fixed cyclotomic determinant `q_v * det(Φ) = 1`. -/
def IsRetainedSteinbergPair {A : Type*} [CommRing A] [IsLocalRing A]
    (qv : ℕ) (T Φ : Matrix (Fin 2) (Fin 2) A) : Prop :=
  (∀ i j, T i j - standardUnipotent2 A i j ∈ IsLocalRing.maximalIdeal A) ∧
  (∀ i j, Φ i j - (1 : Matrix (Fin 2) (Fin 2) A) i j ∈ IsLocalRing.maximalIdeal A) ∧
  T.trace = 2 ∧ T.det = 1 ∧
  Φ * T = T ^ qv * Φ ∧ (qv : A) * Φ.det = 1

/-- Explicit `3`-parameter construction `(a, u, z) ∈ 𝔪_A³ ↦ (T, Φ)` of a retained-Steinberg
local Weil lift. -/
def retainedSteinbergPairOfCoords {A : Type*} [CommRing A] [IsLocalRing A]
    {qv : ℕ} (hqv : (qv : A) - 1 ∈ IsLocalRing.maximalIdeal A)
    (p : ↥(IsLocalRing.maximalIdeal A) × ↥(IsLocalRing.maximalIdeal A) ×
      ↥(IsLocalRing.maximalIdeal A)) :
    Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A :=
  let a : A := p.1.1
  let u : A := p.2.1.1
  let z : A := p.2.2.1
  let b : Aˣ := (isUnit_one_add_of_mem_maximalIdeal p.2.1.2).unit
  let hq : Aˣ := (show IsUnit (qv : A) by
    have hEq : (qv : A) = 1 + ((qv : A) - 1) := by ring
    rw [hEq]
    exact isUnit_one_add_of_mem_maximalIdeal hqv).unit
  (steinbergUnipotent a b,
   steinbergBasis a b * !![1, z; 0, (↑hq⁻¹ : A)] * steinbergBasisInv a b)

theorem isRetainedSteinbergPair_ofCoords {A : Type*} [CommRing A] [IsLocalRing A]
    {qv : ℕ} (hqv : (qv : A) - 1 ∈ IsLocalRing.maximalIdeal A)
    (p : ↥(IsLocalRing.maximalIdeal A) × ↥(IsLocalRing.maximalIdeal A) ×
      ↥(IsLocalRing.maximalIdeal A)) :
    IsRetainedSteinbergPair qv
      (retainedSteinbergPairOfCoords hqv p).1
      (retainedSteinbergPairOfCoords hqv p).2 := by
  let M := IsLocalRing.maximalIdeal A
  let a : A := p.1.1
  let ha : a ∈ M := p.1.2
  let u : A := p.2.1.1
  let hu : u ∈ M := p.2.1.2
  let z : A := p.2.2.1
  let hz : z ∈ M := p.2.2.2
  let b : Aˣ := (isUnit_one_add_of_mem_maximalIdeal hu).unit
  have hb_val : (b : A) = 1 + u := rfl
  let hq : Aˣ := (show IsUnit (qv : A) by
    have hEq : (qv : A) = 1 + ((qv : A) - 1) := by ring
    rw [hEq]
    exact isUnit_one_add_of_mem_maximalIdeal hqv).unit
  have hq_val : (hq : A) = (qv : A) := rfl
  have hbinv_sub : (↑b⁻¹ : A) - 1 ∈ M := by
    have hEq : (↑b⁻¹ : A) - 1 = -(u * (↑b⁻¹ : A)) := by
      calc
        (↑b⁻¹ : A) - 1 = (↑b⁻¹ : A) - (b : A) * (↑b⁻¹ : A) := by rw [Units.mul_inv]
        _ = -(u * (↑b⁻¹ : A)) := by rw [hb_val]; ring
    rw [hEq]
    exact M.neg_mem (M.mul_mem_right _ hu)
  have hqinv_sub : (↑hq⁻¹ : A) - 1 ∈ M := by
    have hEq : (↑hq⁻¹ : A) - 1 = -(((qv : A) - 1) * (↑hq⁻¹ : A)) := by
      calc
        (↑hq⁻¹ : A) - 1 = (↑hq⁻¹ : A) - (hq : A) * (↑hq⁻¹ : A) := by rw [Units.mul_inv]
        _ = -(((qv : A) - 1) * (↑hq⁻¹ : A)) := by rw [hq_val]; ring
    rw [hEq]
    exact M.neg_mem (M.mul_mem_right _ hqv)
  refine ⟨?_, ?_, trace_steinbergUnipotent a b, det_steinbergUnipotent a b, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [retainedSteinbergPairOfCoords, steinbergUnipotent, standardUnipotent2,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · have h : (1 + a) - 1 = a := by ring
      rw [h]
      exact ha
    · have h : (b : A) - 1 = u := by rw [hb_val]; ring
      rw [h]
      exact hu
    · rw [sub_zero]
      have h : -a ^ 2 * (↑b⁻¹ : A) = a * (-a * (↑b⁻¹ : A)) := by ring
      rw [h]
      exact M.mul_mem_right _ ha
    · have h : (1 - a) - 1 = -a := by ring
      rw [h]
      exact M.neg_mem ha
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [retainedSteinbergPairOfCoords, steinbergBasis, steinbergBasisInv,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    · have h : ((b : A) * 1 + 0 * 0) * (↑b⁻¹ : A) + ((b : A) * z + 0 * (↑hq⁻¹ : A)) *
          (a * (↑b⁻¹ : A)) - 1 = ((b : A) * (↑b⁻¹ : A) - 1) + a * ((b : A) * (↑b⁻¹ : A)) * z := by
        ring
      rw [h, Units.mul_inv, sub_self, zero_add, mul_one]
      exact M.mul_mem_left _ hz
    · have h : ((b : A) * 1 + 0 * 0) * 0 + ((b : A) * z + 0 * (↑hq⁻¹ : A)) * 1 - 0 =
          (b : A) * z := by ring
      rw [h]
      exact M.mul_mem_left _ hz
    · have h : (-a * 1 + 1 * 0) * (↑b⁻¹ : A) + (-a * z + 1 * (↑hq⁻¹ : A)) *
          (a * (↑b⁻¹ : A)) - 0 = a * (↑b⁻¹ : A) * (((↑hq⁻¹ : A) - 1) - a * z) := by ring
      rw [h]
      exact M.mul_mem_right _ (M.mul_mem_right _ ha)
    · have h : (-a * 1 + 1 * 0) * 0 + (-a * z + 1 * (↑hq⁻¹ : A)) * 1 - 1 =
          ((↑hq⁻¹ : A) - 1) - a * z := by ring
      rw [h]
      exact M.sub_mem hqinv_sub (M.mul_mem_left _ hz)
  · dsimp only [retainedSteinbergPairOfCoords]
    have hT : steinbergUnipotent a b =
        steinbergBasis a b * standardUnipotent2 A * steinbergBasisInv a b := by
      calc
        steinbergUnipotent a b
          = steinbergBasis a b *
              (steinbergBasisInv a b * steinbergUnipotent a b * steinbergBasis a b) *
              steinbergBasisInv a b := by
            simp only [← Matrix.mul_assoc, steinbergBasis_mul_inv, Matrix.one_mul]
            rw [Matrix.mul_assoc, steinbergBasis_mul_inv, Matrix.mul_one]
        _ = steinbergBasis a b * standardUnipotent2 A * steinbergBasisInv a b := by
            rw [steinbergBasisInv_mul_unipotent_mul_basis]
    have hTpow : ∀ n : ℕ, (steinbergUnipotent a b) ^ n =
        steinbergBasis a b * (standardUnipotent2 A ^ n) * steinbergBasisInv a b := by
      intro n
      induction n with
      | zero => simp [steinbergBasis_mul_inv]
      | succ n ih =>
        calc
          (steinbergUnipotent a b) ^ (n + 1)
            = (steinbergBasis a b * (standardUnipotent2 A ^ n) * steinbergBasisInv a b) *
                (steinbergBasis a b * standardUnipotent2 A * steinbergBasisInv a b) := by
              rw [pow_succ, ih, hT]
          _ = steinbergBasis a b * (standardUnipotent2 A ^ n) *
                ((steinbergBasisInv a b * steinbergBasis a b) *
                  (standardUnipotent2 A * steinbergBasisInv a b)) := by
              simp only [Matrix.mul_assoc]
          _ = steinbergBasis a b * (standardUnipotent2 A ^ (n + 1)) * steinbergBasisInv a b := by
              rw [steinbergBasisInv_mul, Matrix.one_mul, pow_succ]
              simp only [Matrix.mul_assoc]
    rw [hTpow qv, standardUnipotent2_pow]
    conv_lhs => rw [hT]
    have hmid : (!![(1 : A), z; 0, (↑hq⁻¹ : A)] : Matrix (Fin 2) (Fin 2) A) *
        standardUnipotent2 A =
        (!![1, (qv : A); 0, 1] : Matrix (Fin 2) (Fin 2) A) *
          !![1, z; 0, (↑hq⁻¹ : A)] := by
      unfold standardUnipotent2
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ← hq_val, Units.mul_inv, add_comm]
    have hL : (steinbergBasis a b * !![1, z; 0, (↑hq⁻¹ : A)] * steinbergBasisInv a b) *
        (steinbergBasis a b * standardUnipotent2 A * steinbergBasisInv a b) =
        steinbergBasis a b * (!![1, z; 0, (↑hq⁻¹ : A)] * standardUnipotent2 A) *
          steinbergBasisInv a b := by
      calc
        (steinbergBasis a b * !![1, z; 0, (↑hq⁻¹ : A)] * steinbergBasisInv a b) *
            (steinbergBasis a b * standardUnipotent2 A * steinbergBasisInv a b)
          = steinbergBasis a b * !![1, z; 0, (↑hq⁻¹ : A)] *
              ((steinbergBasisInv a b * steinbergBasis a b) *
                (standardUnipotent2 A * steinbergBasisInv a b)) := by
            simp only [Matrix.mul_assoc]
        _ = steinbergBasis a b * (!![1, z; 0, (↑hq⁻¹ : A)] * standardUnipotent2 A) *
              steinbergBasisInv a b := by
            rw [steinbergBasisInv_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
    have hR : (steinbergBasis a b * !![1, (qv : A); 0, 1] * steinbergBasisInv a b) *
        (steinbergBasis a b * !![1, z; 0, (↑hq⁻¹ : A)] * steinbergBasisInv a b) =
        steinbergBasis a b * (!![1, (qv : A); 0, 1] * !![1, z; 0, (↑hq⁻¹ : A)]) *
          steinbergBasisInv a b := by
      calc
        (steinbergBasis a b * !![1, (qv : A); 0, 1] * steinbergBasisInv a b) *
            (steinbergBasis a b * !![1, z; 0, (↑hq⁻¹ : A)] * steinbergBasisInv a b)
          = steinbergBasis a b * !![1, (qv : A); 0, 1] *
              ((steinbergBasisInv a b * steinbergBasis a b) *
                (!![1, z; 0, (↑hq⁻¹ : A)] * steinbergBasisInv a b)) := by
            simp only [Matrix.mul_assoc]
        _ = steinbergBasis a b * (!![1, (qv : A); 0, 1] * !![1, z; 0, (↑hq⁻¹ : A)]) *
              steinbergBasisInv a b := by
            rw [steinbergBasisInv_mul, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
    rw [hL, hR, hmid]
  · dsimp only [retainedSteinbergPairOfCoords]
    rw [det_steinbergBasis_mul_inv, Matrix.det_fin_two]
    simp [← hq_val, Units.mul_inv]

/-- Unit `b(T) ∈ Aˣ` with `(b(T) : A) = T 0 1` extracted from `T 0 1 - 1 ∈ 𝔪_A`. -/
def unitBOfPair {A : Type*} [CommRing A] [IsLocalRing A]
    {qv : ℕ} {T Φ : Matrix (Fin 2) (Fin 2) A} (h : IsRetainedSteinbergPair qv T Φ) : Aˣ :=
  (show IsUnit (T 0 1) by
    have hu : T 0 1 - 1 ∈ IsLocalRing.maximalIdeal A := h.1 0 1
    have hEq : T 0 1 = 1 + (T 0 1 - 1) := by ring
    rw [hEq]
    exact isUnit_one_add_of_mem_maximalIdeal hu).unit

@[simp]
theorem coe_unitBOfPair {A : Type*} [CommRing A] [IsLocalRing A]
    {qv : ℕ} {T Φ : Matrix (Fin 2) (Fin 2) A} (h : IsRetainedSteinbergPair qv T Φ) :
    (unitBOfPair h : A) = T 0 1 := rfl

/-- Coordinate extraction `(T, Φ) ↦ (a, u, z) ∈ 𝔪_A³` from any retained-Steinberg local Weil
pair. -/
def coordsOfRetainedSteinbergPair {A : Type*} [CommRing A] [IsLocalRing A]
    {qv : ℕ} {T Φ : Matrix (Fin 2) (Fin 2) A} (h : IsRetainedSteinbergPair qv T Φ) :
    ↥(IsLocalRing.maximalIdeal A) × ↥(IsLocalRing.maximalIdeal A) ×
      ↥(IsLocalRing.maximalIdeal A) :=
  (⟨T 0 0 - 1, h.1 0 0⟩,
   ⟨T 0 1 - 1, h.1 0 1⟩,
   ⟨(steinbergBasisInv (T 0 0 - 1) (unitBOfPair h) * Φ *
      steinbergBasis (T 0 0 - 1) (unitBOfPair h)) 0 1, by
      let M := IsLocalRing.maximalIdeal A
      simp only [steinbergBasisInv, steinbergBasis, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, mul_zero,
        zero_add, mul_one, zero_mul, add_zero]
      have h01 : Φ 0 1 ∈ M := by
        have h' := h.2.1 0 1
        have h101 : (1 : Matrix (Fin 2) (Fin 2) A) 0 1 = 0 := rfl
        rw [h101, sub_zero] at h'
        exact h'
      exact M.mul_mem_left _ h01⟩)

/-- **Theorem 1.4(2a) (Non-Reduced Local Retained-Steinberg Smooth `3`-Parameter Equivalence)**:
Over *any* local commutative ring `(A, 𝔪_A)` with `IsUnit (2 : A)` (including arbitrary
non-reduced Artinian `ℤ₅`-algebras) and `(q_v : A) ≡ 1 (mod 𝔪_A)`, the set of retained-Steinberg
local Weil lifts `(T, Φ)` of `(U, I_2)` is in canonical bijection with `𝔪_A × 𝔪_A × 𝔪_A`
(`R_v^{□, St, ε₅⁻¹} ≃ 𝒪[[a, u, z]]`). -/
def retainedSteinbergDeformationEquiv {A : Type*} [CommRing A] [IsLocalRing A]
    (h2 : IsUnit (2 : A)) {qv : ℕ} (hqv : (qv : A) - 1 ∈ IsLocalRing.maximalIdeal A) :
    (↥(IsLocalRing.maximalIdeal A) × ↥(IsLocalRing.maximalIdeal A) ×
      ↥(IsLocalRing.maximalIdeal A)) ≃
      {pair : Matrix (Fin 2) (Fin 2) A × Matrix (Fin 2) (Fin 2) A //
        IsRetainedSteinbergPair qv pair.1 pair.2} where
  toFun p := ⟨retainedSteinbergPairOfCoords hqv p, isRetainedSteinbergPair_ofCoords hqv p⟩
  invFun pair := coordsOfRetainedSteinbergPair pair.2
  left_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨u, hu⟩, ⟨z, hz⟩⟩
    let hp := isRetainedSteinbergPair_ofCoords hqv (⟨a, ha⟩, ⟨u, hu⟩, ⟨z, hz⟩)
    let b₁ : Aˣ := (isUnit_one_add_of_mem_maximalIdeal hu).unit
    let hq : Aˣ := (show IsUnit (qv : A) by
      have hEq : (qv : A) = 1 + ((qv : A) - 1) := by ring
      rw [hEq]
      exact isUnit_one_add_of_mem_maximalIdeal hqv).unit
    have hT00 : (retainedSteinbergPairOfCoords hqv (⟨a, ha⟩, ⟨u, hu⟩, ⟨z, hz⟩)).1 0 0 - 1 = a := by
      change (1 + a) - 1 = a
      ring
    have hT01 : (retainedSteinbergPairOfCoords hqv (⟨a, ha⟩, ⟨u, hu⟩, ⟨z, hz⟩)).1 0 1 - 1 = u := by
      change (1 + u) - 1 = u
      ring
    have hb_eq : unitBOfPair hp = b₁ := by
      apply Units.ext
      change (retainedSteinbergPairOfCoords hqv (⟨a, ha⟩, ⟨u, hu⟩, ⟨z, hz⟩)).1 0 1 = 1 + u
      rfl
    apply Prod.ext
    · exact Subtype.ext hT00
    · apply Prod.ext
      · exact Subtype.ext hT01
      · apply Subtype.ext
        change (steinbergBasisInv
            ((retainedSteinbergPairOfCoords hqv (⟨a, ha⟩, ⟨u, hu⟩, ⟨z, hz⟩)).1 0 0 - 1)
            (unitBOfPair hp) *
          (steinbergBasis a b₁ * !![1, z; 0, (↑hq⁻¹ : A)] * steinbergBasisInv a b₁) *
          steinbergBasis
            ((retainedSteinbergPairOfCoords hqv (⟨a, ha⟩, ⟨u, hu⟩, ⟨z, hz⟩)).1 0 0 - 1)
            (unitBOfPair hp)) 0 1 = z
        rw [hT00, hb_eq]
        have hconj : steinbergBasisInv a b₁ *
            (steinbergBasis a b₁ * !![1, z; 0, (↑hq⁻¹ : A)] * steinbergBasisInv a b₁) *
            steinbergBasis a b₁ = !![1, z; 0, (↑hq⁻¹ : A)] := by
          calc
            steinbergBasisInv a b₁ *
                (steinbergBasis a b₁ * !![1, z; 0, (↑hq⁻¹ : A)] * steinbergBasisInv a b₁) *
                steinbergBasis a b₁
              = (steinbergBasisInv a b₁ * steinbergBasis a b₁) * !![1, z; 0, (↑hq⁻¹ : A)] *
                  (steinbergBasisInv a b₁ * steinbergBasis a b₁) := by
                simp only [Matrix.mul_assoc]
            _ = !![1, z; 0, (↑hq⁻¹ : A)] := by
                rw [steinbergBasisInv_mul, Matrix.one_mul, Matrix.mul_one]
        rw [hconj]
        rfl
  right_inv := by
    rintro ⟨⟨T, Φ⟩, h⟩
    let M := IsLocalRing.maximalIdeal A
    have ha : T 0 0 - 1 ∈ M := h.1 0 0
    have hu : T 0 1 - 1 ∈ M := h.1 0 1
    let a : A := T 0 0 - 1
    let b : Aˣ := unitBOfPair h
    have hb_val : (b : A) = T 0 1 := rfl
    have hT11 : T 1 1 = 1 - a := by
      have htr : T 0 0 + T 1 1 = 2 := by simpa [Matrix.trace, Fin.sum_univ_two] using h.2.2.1
      dsimp [a]
      linear_combination htr
    have hT10 : T 1 0 = -a ^ 2 * (↑b⁻¹ : A) := by
      have hdet : T 0 0 * T 1 1 - T 0 1 * T 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using h.2.2.2.1
      have h00 : T 0 0 = 1 + a := by dsimp [a]; ring
      rw [h00, hT11, ← hb_val] at hdet
      have hb10 : (b : A) * T 1 0 = -a ^ 2 := by linear_combination -hdet
      calc
        T 1 0 = ((↑b⁻¹ : A) * (b : A)) * T 1 0 := by rw [Units.inv_mul, one_mul]
        _ = (↑b⁻¹ : A) * ((b : A) * T 1 0) := by ring
        _ = -a ^ 2 * (↑b⁻¹ : A) := by rw [hb10]; ring
    have hT_eq : T = steinbergUnipotent a b := by
      ext i j
      fin_cases i <;> fin_cases j
      · dsimp [steinbergUnipotent, a]; ring
      · exact hb_val.symm
      · exact hT10
      · exact hT11
    let Φstd := steinbergBasisInv a b * Φ * steinbergBasis a b
    have hU_rel : Φstd * standardUnipotent2 A = (standardUnipotent2 A ^ qv) * Φstd := by
      have hTP : steinbergBasisInv a b * T * steinbergBasis a b = standardUnipotent2 A := by
        rw [hT_eq, steinbergBasisInv_mul_unipotent_mul_basis]
      have hTP_pow : ∀ n : ℕ, steinbergBasisInv a b * (T ^ n) * steinbergBasis a b =
          standardUnipotent2 A ^ n := by
        intro n
        induction n with
        | zero => simp [steinbergBasisInv_mul]
        | succ n ih =>
          calc
            steinbergBasisInv a b * (T ^ (n + 1)) * steinbergBasis a b
              = (steinbergBasisInv a b * (T ^ n) * steinbergBasis a b) *
                  (steinbergBasisInv a b * T * steinbergBasis a b) := by
                rw [pow_succ]
                calc
                  steinbergBasisInv a b * (T ^ n * T) * steinbergBasis a b
                    = steinbergBasisInv a b * (T ^ n) *
                        ((steinbergBasis a b * steinbergBasisInv a b) *
                          (T * steinbergBasis a b)) := by
                      rw [steinbergBasis_mul_inv, Matrix.one_mul]
                      simp only [Matrix.mul_assoc]
                  _ = (steinbergBasisInv a b * (T ^ n) * steinbergBasis a b) *
                        (steinbergBasisInv a b * T * steinbergBasis a b) := by
                      simp only [Matrix.mul_assoc]
            _ = standardUnipotent2 A ^ (n + 1) := by
                rw [ih, hTP, pow_succ]
      calc
        Φstd * standardUnipotent2 A
          = (steinbergBasisInv a b * Φ * steinbergBasis a b) *
              (steinbergBasisInv a b * T * steinbergBasis a b) := by rw [hTP]
        _ = steinbergBasisInv a b * Φ *
              ((steinbergBasis a b * steinbergBasisInv a b) * (T * steinbergBasis a b)) := by
            simp only [Matrix.mul_assoc]
        _ = steinbergBasisInv a b * (Φ * T) * steinbergBasis a b := by
            rw [steinbergBasis_mul_inv, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = steinbergBasisInv a b * (T ^ qv * Φ) * steinbergBasis a b := by rw [h.2.2.2.2.1]
        _ = steinbergBasisInv a b * (T ^ qv) *
              ((steinbergBasis a b * steinbergBasisInv a b) * (Φ * steinbergBasis a b)) := by
            rw [steinbergBasis_mul_inv, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = (steinbergBasisInv a b * (T ^ qv) * steinbergBasis a b) * Φstd := by
            dsimp only [Φstd]
            simp only [Matrix.mul_assoc]
        _ = (standardUnipotent2 A ^ qv) * Φstd := by rw [hTP_pow qv]
    rw [standardUnipotent2_pow] at hU_rel
    have hw0 : Φstd 1 0 = 0 := by
      have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X 1 1) hU_rel
      simp only [standardUnipotent2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, mul_one, zero_mul,
        zero_add] at h11
      linear_combination h11
    have hxy : Φstd 0 0 = (qv : A) * Φstd 1 1 := by
      have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) A ↦ X 0 1) hU_rel
      simp only [standardUnipotent2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, mul_one, one_mul] at h01
      linear_combination h01
    have hdet_std : Φstd.det = Φ.det := det_steinbergBasisInv_mul a b Φ
    have hx_sq : Φstd 0 0 ^ 2 = 1 := by
      have hdet2 : Φstd.det = Φstd 0 0 * Φstd 1 1 := by
        rw [Matrix.det_fin_two, hw0, mul_zero, sub_zero]
      calc
        Φstd 0 0 ^ 2 = Φstd 0 0 * ((qv : A) * Φstd 1 1) := by rw [sq, ← hxy]
        _ = (qv : A) * (Φstd 0 0 * Φstd 1 1) := by ring
        _ = (qv : A) * Φ.det := by rw [← hdet2, hdet_std]
        _ = 1 := h.2.2.2.2.2
    have hx_mod : Φstd 0 0 - 1 ∈ M := by
      dsimp only [Φstd, steinbergBasisInv, steinbergBasis]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, zero_mul, add_zero]
      have hEq : (↑b⁻¹ : A) * Φ 0 0 * (b : A) + (↑b⁻¹ : A) * Φ 0 1 * -a - 1 =
          (Φ 0 0 - 1) - a * (↑b⁻¹ : A) * Φ 0 1 := by
        calc
          (↑b⁻¹ : A) * Φ 0 0 * (b : A) + (↑b⁻¹ : A) * Φ 0 1 * -a - 1
            = Φ 0 0 * ((↑b⁻¹ : A) * (b : A)) - 1 - a * (↑b⁻¹ : A) * Φ 0 1 := by ring
          _ = (Φ 0 0 - 1) - a * (↑b⁻¹ : A) * Φ 0 1 := by rw [Units.inv_mul, mul_one]
      rw [hEq]
      have hΦ00 : Φ 0 0 - 1 ∈ M := h.2.1 0 0
      exact M.sub_mem hΦ00 (M.mul_mem_right _ (M.mul_mem_right _ ha))
    have hx_plus_unit : IsUnit (Φstd 0 0 + 1) := by
      let u2 : Aˣ := h2.unit
      have hu2 : (u2 : A) = 2 := rfl
      have hEq : Φstd 0 0 + 1 = (u2 : A) * (1 + (↑u2⁻¹ : A) * (Φstd 0 0 - 1)) := by
        calc
          Φstd 0 0 + 1 = 2 + 1 * (Φstd 0 0 - 1) := by ring
          _ = (u2 : A) + ((u2 : A) * (↑u2⁻¹ : A)) * (Φstd 0 0 - 1) := by
              rw [Units.mul_inv, hu2]
          _ = (u2 : A) * (1 + (↑u2⁻¹ : A) * (Φstd 0 0 - 1)) := by ring
      rw [hEq]
      exact u2.isUnit.mul (isUnit_one_add_of_mem_maximalIdeal (M.mul_mem_left _ hx_mod))
    have hx1 : Φstd 0 0 = 1 := by
      have hprod : (Φstd 0 0 - 1) * (Φstd 0 0 + 1) = 0 := by linear_combination hx_sq
      exact sub_eq_zero.mp (hx_plus_unit.mul_left_eq_zero.mp hprod)
    let hq : Aˣ := (show IsUnit (qv : A) by
      have hEq : (qv : A) = 1 + ((qv : A) - 1) := by ring
      rw [hEq]
      exact isUnit_one_add_of_mem_maximalIdeal hqv).unit
    have hq_val : (hq : A) = (qv : A) := rfl
    have hy : Φstd 1 1 = (↑hq⁻¹ : A) := by
      have h1 : (hq : A) * Φstd 1 1 = 1 := by rw [hq_val, ← hxy, hx1]
      calc
        Φstd 1 1 = ((↑hq⁻¹ : A) * (hq : A)) * Φstd 1 1 := by rw [Units.inv_mul, one_mul]
        _ = (↑hq⁻¹ : A) * ((hq : A) * Φstd 1 1) := by ring
        _ = (↑hq⁻¹ : A) := by rw [h1, mul_one]
    have hΦstd_eq : Φstd = !![1, Φstd 0 1; 0, (↑hq⁻¹ : A)] := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact hx1
      · rfl
      · exact hw0
      · exact hy
    have hΦ_eq : Φ = steinbergBasis a b * !![1, Φstd 0 1; 0, (↑hq⁻¹ : A)] *
        steinbergBasisInv a b := by
      rw [← hΦstd_eq]
      dsimp only [Φstd]
      calc
        Φ = (steinbergBasis a b * steinbergBasisInv a b) * Φ *
              (steinbergBasis a b * steinbergBasisInv a b) := by
            rw [steinbergBasis_mul_inv, Matrix.one_mul, Matrix.mul_one]
        _ = steinbergBasis a b * (steinbergBasisInv a b * Φ * steinbergBasis a b) *
              steinbergBasisInv a b := by
            simp only [Matrix.mul_assoc]
    let b_coord : Aˣ := (isUnit_one_add_of_mem_maximalIdeal hu).unit
    have hb_coord : b_coord = b := by
      apply Units.ext
      change 1 + (T 0 1 - 1) = T 0 1
      ring
    apply Subtype.ext
    apply Prod.ext
    · change steinbergUnipotent a b_coord = T
      rw [hb_coord, ← hT_eq]
    · change steinbergBasis a b_coord * !![1, Φstd 0 1; 0, (↑hq⁻¹ : A)] *
          steinbergBasisInv a b_coord = Φ
      rw [hb_coord, ← hΦ_eq]

end RetainedSteinbergLocalRing

/-! ## 3. Mod-`5` Retained-Steinberg Lagrangian & Dual-Selmer Elimination (`Theorem 1.4(2b)`) -/

section RetainedSteinbergDualSelmerMod5

/-- Left-multiplication permutation `q ↦ g • q` on the left-coset space `G ⧸ H`. -/
def leftCosetEquiv {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    (G ⧸ H) ≃ (G ⧸ H) where
  toFun := Quotient.map' (fun x ↦ g * x) (fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have hEq : (g * a)⁻¹ * (g * b) = a⁻¹ * b := by group
    rwa [hEq])
  invFun := Quotient.map' (fun x ↦ g⁻¹ * x) (fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have hEq : (g⁻¹ * a)⁻¹ * (g⁻¹ * b) = a⁻¹ * b := by group
    rwa [hEq])
  left_inv q := by
    induction q using Quotient.inductionOn' with
    | h x =>
      change (QuotientGroup.mk (g⁻¹ * (g * x)) : G ⧸ H) = QuotientGroup.mk x
      rw [inv_mul_cancel_left]
  right_inv q := by
    induction q using Quotient.inductionOn' with
    | h x =>
      change (QuotientGroup.mk (g * (g⁻¹ * x)) : G ⧸ H) = QuotientGroup.mk x
      rw [mul_inv_cancel_left]

/-- **Prime-to-`p` Coset-Averaging `1`-Cocycle Restriction Injectivity**:
Let `G` act `R`-linearly on `M` via `ρ : G →* (M →ₗ[R] M)`, and let `H ≤ G` be a finite-index
subgroup whose index `(H.index : R)` is invertible in `R`. Then every `1`-cocycle `c : G → M`
whose restriction to `H` is a coboundary on `H` is already a global coboundary on `G`. -/
theorem isCoboundary_of_restrict_subgroup
    {G : Type*} [Group G] (H : Subgroup G) [hfi : H.FiniteIndex]
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (ρ : G →* (M →ₗ[R] M))
    (c : G → M)
    (hc : ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + ρ g₁ (c g₂))
    (hidx : IsUnit (H.index : R))
    (hres : ∃ m₀ : M, ∀ h : H, c h = ρ h m₀ - m₀) :
    ∃ m : M, ∀ g : G, c g = ρ g m - m := by
  classical
  obtain ⟨m₀, hm₀⟩ := hres
  let c' : G → M := fun g ↦ c g - (ρ g m₀ - m₀)
  have hc'_cocycle : ∀ g₁ g₂ : G, c' (g₁ * g₂) = c' g₁ + ρ g₁ (c' g₂) := by
    intro g₁ g₂
    dsimp only [c']
    have hmul : (ρ (g₁ * g₂)) m₀ = ρ g₁ (ρ g₂ m₀) := by
      rw [map_mul]
      rfl
    rw [hc g₁ g₂, hmul, map_sub, map_sub]
    abel
  have hc'_H : ∀ {h : G}, h ∈ H → c' h = 0 := by
    intro h hh
    dsimp only [c']
    rw [hm₀ ⟨h, hh⟩, sub_self]
  have hc'_mul_H : ∀ (g : G) {h : G}, h ∈ H → c' (g * h) = c' g := by
    intro g h hh
    rw [hc'_cocycle g h, hc'_H hh, map_zero, add_zero]
  have hfin_quot : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hfi.index_ne_zero
  let fq : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hcard_quot : @Fintype.card (G ⧸ H) fq = H.index := by
    rw [← @Nat.card_eq_fintype_card (G ⧸ H) fq]
    rfl
  let S : M := @Finset.sum (G ⧸ H) M _ (@Finset.univ (G ⧸ H) fq) (fun q ↦ c' (Quotient.out q))
  have hsum_inv : ∀ g : G,
      @Finset.sum (G ⧸ H) M _ (@Finset.univ (G ⧸ H) fq)
        (fun q ↦ c' (g * Quotient.out q)) = S := by
    intro g
    let _ : Fintype (G ⧸ H) := fq
    have hpt : ∀ q : G ⧸ H,
        c' (g * Quotient.out q) = c' (Quotient.out (leftCosetEquiv H g q)) := by
      intro q
      let r : G := Quotient.out (leftCosetEquiv H g q)
      have hq_eq : (QuotientGroup.mk r : G ⧸ H) = QuotientGroup.mk (g * Quotient.out q) := by
        dsimp only [r]
        have h1 : (QuotientGroup.mk (Quotient.out (leftCosetEquiv H g q)) : G ⧸ H) =
            leftCosetEquiv H g q := Quotient.out_eq _
        rw [h1]
        conv_lhs => rw [← Quotient.out_eq q]
        rfl
      have hmem : r⁻¹ * (g * Quotient.out q) ∈ H := QuotientGroup.eq.mp hq_eq
      have hmul : g * Quotient.out q = r * (r⁻¹ * (g * Quotient.out q)) := by group
      rw [hmul, hc'_mul_H r hmem]
    calc
      ∑ q : G ⧸ H, c' (g * Quotient.out q)
        = ∑ q : G ⧸ H, c' (Quotient.out (leftCosetEquiv H g q)) := by
            refine Finset.sum_congr rfl fun q _ ↦ hpt q
      _ = ∑ q : G ⧸ H, c' (Quotient.out q) :=
            Equiv.sum_comp (leftCosetEquiv H g) (fun q : G ⧸ H ↦ c' (Quotient.out q))
  let u : Rˣ := hidx.unit
  have hu_val : (u : R) = (H.index : R) := rfl
  let m₁ : M := -((↑u⁻¹ : R) • S)
  refine ⟨m₀ + m₁, fun g ↦ ?_⟩
  let _ : Fintype (G ⧸ H) := fq
  have hnsmul : ∀ (n : ℕ) (x : M), n • x = (n : R) • x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  have hlin : (H.index : R) • c' g = -(ρ g S - S) := by
    have h1 := hsum_inv g
    have h2 : ∑ q : G ⧸ H, c' (g * Quotient.out q) =
        (H.index : R) • c' g + ρ g S := by
      calc
        ∑ q : G ⧸ H, c' (g * Quotient.out q)
          = ∑ q : G ⧸ H, (c' g + ρ g (c' (Quotient.out q))) := by
              refine Finset.sum_congr rfl fun q _ ↦ hc'_cocycle g (Quotient.out q)
        _ = (∑ _q : G ⧸ H, c' g) + ∑ q : G ⧸ H, ρ g (c' (Quotient.out q)) :=
              Finset.sum_add_distrib
        _ = (H.index : R) • c' g + ρ g S := by
              rw [Finset.sum_const, Finset.card_univ, hcard_quot, hnsmul, map_sum]
    rw [h2] at h1
    calc
      (H.index : R) • c' g = ((H.index : R) • c' g + ρ g S) - ρ g S := by abel
      _ = S - ρ g S := by rw [h1]
      _ = -(ρ g S - S) := by abel
  have hc'_eq : c' g = ρ g m₁ - m₁ := by
    dsimp only [m₁]
    have hLHS : c' g = -((↑u⁻¹ : R) • (ρ g S - S)) := by
      calc
        c' g = (1 : R) • c' g := (one_smul R _).symm
        _ = ((↑u⁻¹ : R) * (u : R)) • c' g := by rw [Units.inv_mul]
        _ = (↑u⁻¹ : R) • ((H.index : R) • c' g) := by rw [hu_val, mul_smul]
        _ = (↑u⁻¹ : R) • (-(ρ g S - S)) := by rw [hlin]
        _ = -((↑u⁻¹ : R) • (ρ g S - S)) := smul_neg _ _
    rw [hLHS, smul_sub, ← map_smul, map_neg]
    abel
  have hfinal : c g = c' g + (ρ g m₀ - m₀) := by
    dsimp only [c']
    abel
  rw [hfinal, hc'_eq, map_add]
  abel

/-- Underlying `2 × 2` matrix of determinant `1` reconstructed from a nonzero first column
`(a, c)` and free parameter `t`. -/
def sl2MatrixOfCoords {F : Type*} [Field F] [DecidableEq F]
    (p : {v : F × F // v ≠ (0, 0)} × F) : Matrix (Fin 2) (Fin 2) F :=
  if p.1.1.1 ≠ 0 then
    !![p.1.1.1, p.2; p.1.1.2, (1 + p.2 * p.1.1.2) / p.1.1.1]
  else
    !![0, -(p.1.1.2)⁻¹; p.1.1.2, p.2]

theorem det_sl2MatrixOfCoords {F : Type*} [Field F] [DecidableEq F]
    (p : {v : F × F // v ≠ (0, 0)} × F) :
    (sl2MatrixOfCoords p).det = 1 := by
  unfold sl2MatrixOfCoords
  split_ifs with ha
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_cancel₀ _ ha]
    ring
  · have ha0 : p.1.1.1 = 0 := not_not.mp ha
    have hc : p.1.1.2 ≠ 0 := fun hc0 ↦ p.1.2 (by ext <;> simp [ha0, hc0])
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, neg_mul, zero_sub, neg_neg, inv_mul_cancel₀ hc]

/-- Explicit bijection `SL₂(F) ≃ ((F × F) \ {(0, 0)}) × F` over any field `F`, parameterizing
`g ∈ SL₂(F)` by its nonzero first column `(a, c)` together with `b` (when `a ≠ 0`) or `d`
(when `a = 0`). -/
def sl2EquivNonzeroVecProdField (F : Type*) [Field F] [DecidableEq F] :
    SpecialLinearGroup (Fin 2) F ≃ {v : F × F // v ≠ (0, 0)} × F where
  toFun g :=
    (⟨(g.1 0 0, g.1 1 0), by
      intro h0
      have ha : g.1 0 0 = 0 := congrArg Prod.fst h0
      have hc : g.1 1 0 = 0 := congrArg Prod.snd h0
      have hdet := g.2
      rw [Matrix.det_fin_two, ha, hc, zero_mul, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet⟩,
     if g.1 0 0 ≠ 0 then g.1 0 1 else g.1 1 1)
  invFun p := ⟨sl2MatrixOfCoords p, det_sl2MatrixOfCoords p⟩
  left_inv g := by
    apply Subtype.ext
    change sl2MatrixOfCoords _ = g.1
    unfold sl2MatrixOfCoords
    dsimp only
    split_ifs with ha
    · ext i j
      fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · rfl
      · change (1 + g.1 0 1 * g.1 1 0) / g.1 0 0 = g.1 1 1
        have hdet := g.2
        rw [Matrix.det_fin_two] at hdet
        have hnum : 1 + g.1 0 1 * g.1 1 0 = g.1 0 0 * g.1 1 1 := by
          linear_combination -hdet
        rw [hnum, mul_div_cancel_left₀ _ ha]
    · have ha0 : g.1 0 0 = 0 := not_not.mp ha
      have hdet := g.2
      rw [Matrix.det_fin_two, ha0, zero_mul, zero_sub] at hdet
      have hc : g.1 1 0 ≠ 0 := by
        intro hc0
        rw [hc0, mul_zero, neg_zero] at hdet
        exact zero_ne_one hdet
      have hb : -(g.1 1 0)⁻¹ = g.1 0 1 := by
        apply mul_right_cancel₀ hc
        rw [neg_mul, inv_mul_cancel₀ hc]
        linear_combination hdet
      ext i j
      fin_cases i <;> fin_cases j
      · exact ha0.symm
      · exact hb
      · rfl
      · rfl
  right_inv p := by
    rcases p with ⟨⟨⟨a, c⟩, hv⟩, t⟩
    apply Prod.ext
    · apply Subtype.ext
      change ((sl2MatrixOfCoords (⟨(a, c), hv⟩, t)) 0 0,
        (sl2MatrixOfCoords (⟨(a, c), hv⟩, t)) 1 0) = (a, c)
      unfold sl2MatrixOfCoords
      dsimp only
      split_ifs with ha
      · rfl
      · have ha0 : a = 0 := not_not.mp ha
        subst ha0
        rfl
    · change (if (sl2MatrixOfCoords (⟨(a, c), hv⟩, t)) 0 0 ≠ 0 then
        (sl2MatrixOfCoords (⟨(a, c), hv⟩, t)) 0 1
      else
        (sl2MatrixOfCoords (⟨(a, c), hv⟩, t)) 1 1) = t
      unfold sl2MatrixOfCoords
      dsimp only
      split_ifs with ha h1 h2
      · rfl
      · exact (h1 ha).elim
      · exact (h2 rfl).elim
      · rfl

/-- Exact order formula `#SL₂(F) = (#F² - 1) · #F` for every finite field `F`. -/
theorem card_specialLinearGroup_fin_two (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (SpecialLinearGroup (Fin 2) F) =
      (Fintype.card F ^ 2 - 1) * Fintype.card F := by
  rw [Fintype.card_congr (sl2EquivNonzeroVecProdField F), Fintype.card_prod]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_subtype_eq (0, 0), sq]

/-- `#SL₂(𝔽₅) = 120`. -/
theorem card_sl2_zmod5 :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Nat.card_eq_fintype_card, card_specialLinearGroup_fin_two (ZMod 5), ZMod.card 5]
  norm_num

/-- Standard unipotent generator `U₅ = !![1, 1; 0, 1] ∈ SL₂(𝔽₅)`. -/
def U5 : SpecialLinearGroup (Fin 2) (ZMod 5) :=
  ⟨standardUnipotent2 (ZMod 5), by simp [standardUnipotent2, Matrix.det_fin_two]⟩

@[simp]
theorem U5_coe_pow (n : ℕ) :
    (((U5 ^ n : SpecialLinearGroup (Fin 2) (ZMod 5)) :
      Matrix (Fin 2) (Fin 2) (ZMod 5))) = !![1, (n : ZMod 5); 0, 1] := by
  have hcoe : ∀ k : ℕ, (((U5 ^ k : SpecialLinearGroup (Fin 2) (ZMod 5)) :
      Matrix (Fin 2) (Fin 2) (ZMod 5))) = standardUnipotent2 (ZMod 5) ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (((U5 ^ k : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5))) *
        (U5 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = _
      rw [ih, pow_succ]
      rfl
  rw [hcoe, standardUnipotent2_pow]

theorem U5_pow_five : (U5 ^ 5 : SpecialLinearGroup (Fin 2) (ZMod 5)) = 1 := by
  apply Subtype.ext
  rw [U5_coe_pow 5]
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
  rw [h5]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit equivalence `ZMod 5 ≃ ⟨U₅⟩` proving `#⟨U₅⟩ = 5`. -/
def zmod5EquivZpowersU5 : ZMod 5 ≃ Subgroup.zpowers U5 where
  toFun k := ⟨U5 ^ k.val, Subgroup.npow_mem_zpowers U5 k.val⟩
  invFun g := g.1.1 0 1
  left_inv k := by
    dsimp only
    rw [U5_coe_pow k.val]
    simp
  right_inv g := by
    rcases g with ⟨g, hg⟩
    apply Subtype.ext
    change U5 ^ (g.1 0 1).val = g
    obtain ⟨m, hm_eq⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hm : ∃ q : ℤ, ∃ k : ℕ, k < 5 ∧ m = 5 * q + (k : ℤ) :=
      ⟨m / 5, (m % 5).toNat, by omega, by omega⟩
    rcases hm with ⟨q, k, hk5, rfl⟩
    have hg_pow : g = U5 ^ k := by
      rw [← hm_eq, zpow_add, zpow_mul, zpow_natCast,
        show U5 ^ (5 : ℤ) = (1 : SpecialLinearGroup (Fin 2) (ZMod 5)) from U5_pow_five,
        one_zpow, one_mul]
    rw [hg_pow]
    have h01 : (((U5 ^ k : SpecialLinearGroup (Fin 2) (ZMod 5)) :
        Matrix (Fin 2) (Fin 2) (ZMod 5))) 0 1 = (k : ZMod 5) := by
      rw [U5_coe_pow k]
      rfl
    rw [h01, ZMod.val_natCast_of_lt hk5]

theorem card_zpowers_U5 : Nat.card (Subgroup.zpowers U5) = 5 := by
  rw [Nat.card_congr zmod5EquivZpowersU5.symm, Nat.card_eq_fintype_card, ZMod.card 5]

/-- `[SL₂(𝔽₅) : ⟨U₅⟩] = 24`. -/
theorem index_zpowers_U5 : (Subgroup.zpowers U5).index = 24 := by
  have hmul := Subgroup.index_mul_card (Subgroup.zpowers U5)
  rw [card_zpowers_U5, card_sl2_zmod5] at hmul
  omega

/-- The subgroup index `[SL₂(𝔽₅) : ⟨U₅⟩] = 24 ≡ 4 (mod 5)` is a unit in `𝔽₅`. -/
theorem isUnit_index_zpowers_U5_zmod5 :
    IsUnit (((Subgroup.zpowers U5).index : ℕ) : ZMod 5) := by
  rw [index_zpowers_U5]
  refine isUnit_iff_exists_inv.mpr ⟨(4 : ZMod 5), ?_⟩
  decide

/-- The trace-zero Lie algebra `𝔰𝔩₂(𝔽₅) = {X ∈ M₂(𝔽₅) | tr(X) = 0}`. -/
def sl2F5 : Submodule (ZMod 5) (Matrix (Fin 2) (Fin 2) (ZMod 5)) where
  carrier := {X | X.trace = 0}
  add_mem' {X Y} hX hY := by
    change (X + Y).trace = 0
    rw [Matrix.trace_add, hX, hY, add_zero]
  zero_mem' := Matrix.trace_zero (Fin 2) (ZMod 5)
  smul_mem' r {X} hX := by
    change (r • X).trace = 0
    rw [Matrix.trace_smul, hX, smul_zero]

/-- Linear action `X ↦ g X g⁻¹` of `g ∈ SL₂(𝔽₅)` on `𝔰𝔩₂(𝔽₅)`. -/
def adSL2F5Map (g : SpecialLinearGroup (Fin 2) (ZMod 5)) : sl2F5 →ₗ[ZMod 5] sl2F5 where
  toFun X :=
    ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod 5)) * X.1 *
        ((g⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5)), by
      change Matrix.trace _ = 0
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hginv : ((g⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5)) *
          (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1 := by
        have h1 : g⁻¹ * g = 1 := inv_mul_cancel g
        exact congrArg Subtype.val h1
      rw [hginv, Matrix.one_mul]
      exact X.2⟩
  map_add' X Y := by
    apply Subtype.ext
    change (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) * (X.1 + Y.1) *
        ((g⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5)) = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' r X := by
    apply Subtype.ext
    change (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) * (r • X.1) *
        ((g⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5)) = _
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- Adjoint representation `Ad : SL₂(𝔽₅) →* End_{𝔽₅}(𝔰𝔩₂(𝔽₅))`, `Ad(g)(X) = g X g⁻¹`. -/
def adSL2F5 : SpecialLinearGroup (Fin 2) (ZMod 5) →* (sl2F5 →ₗ[ZMod 5] sl2F5) where
  toFun := adSL2F5Map
  map_one' := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change ((1 : SpecialLinearGroup (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) * X.1 *
        (((1⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5))) = X.1
    rw [inv_one]
    change (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) * X.1 * (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = X.1
    rw [Matrix.one_mul, Matrix.mul_one]
  map_mul' g₁ g₂ := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    have hinv : (((g₁ * g₂)⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
        Matrix (Fin 2) (Fin 2) (ZMod 5)) =
        ((g₂⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5)) *
        ((g₁⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
      rw [mul_inv_rev]
      rfl
    change (((g₁ * g₂ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
        Matrix (Fin 2) (Fin 2) (ZMod 5)) * X.1 *
        (((g₁ * g₂)⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5))) =
      (g₁ : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
        ((g₂ : Matrix (Fin 2) (Fin 2) (ZMod 5)) * X.1 *
          ((g₂⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
            Matrix (Fin 2) (Fin 2) (ZMod 5))) *
        ((g₁⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5))
    have hmul : (((g₁ * g₂ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
        Matrix (Fin 2) (Fin 2) (ZMod 5))) =
        (g₁ : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
        (g₂ : Matrix (Fin 2) (Fin 2) (ZMod 5)) := rfl
    rw [hmul, hinv]
    simp only [Matrix.mul_assoc]

@[simp]
theorem adSL2F5_coe_apply (g : SpecialLinearGroup (Fin 2) (ZMod 5)) (X : sl2F5) :
    (adSL2F5 g X).1 =
      (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) * X.1 *
        ((g⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5)) := rfl

theorem U5_inv_coe :
    (((U5⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
      Matrix (Fin 2) (Fin 2) (ZMod 5))) = !![(1 : ZMod 5), -1; 0, 1] := by
  let V : SpecialLinearGroup (Fin 2) (ZMod 5) :=
    ⟨!![(1 : ZMod 5), -1; 0, 1], by simp [Matrix.det_fin_two]⟩
  have h : U5 * V = 1 := by
    apply Subtype.ext
    change (U5 : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
      (V : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U5, V, standardUnipotent2, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : U5⁻¹ = V := inv_eq_of_mul_eq_one_right h
  exact congrArg Subtype.val hinv

/-- Nilpotent upper-triangular basis vector `e = !![0, 1; 0, 0] ∈ 𝔰𝔩₂(𝔽₅)`. -/
def eF5 : sl2F5 :=
  ⟨!![(0 : ZMod 5), 1; 0, 0], by
    change Matrix.trace _ = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

/-- Nilpotent lower-triangular basis vector `f = !![0, 0; 1, 0] ∈ 𝔰𝔩₂(𝔽₅)`. -/
def fF5 : sl2F5 :=
  ⟨!![(0 : ZMod 5), 0; 1, 0], by
    change Matrix.trace _ = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

theorem sl2F5_trace_eq_zero (X : sl2F5) : X.1 0 0 + X.1 1 1 = 0 := by
  have h : X.1.trace = 0 := X.2
  simpa [Matrix.trace, Fin.sum_univ_two] using h

/-- Explicit matrix formula for `Ad(U₅^j)(X)` on `𝔰𝔩₂(𝔽₅)`. -/
theorem adSL2F5_U5_pow_coe (j : ℕ) (X : sl2F5) :
    (adSL2F5 (U5 ^ j) X).1 =
      !![X.1 0 0 + (j : ZMod 5) * X.1 1 0,
         X.1 0 1 + (j : ZMod 5) * (X.1 1 1 - X.1 0 0) - (j : ZMod 5) ^ 2 * X.1 1 0;
         X.1 1 0,
         X.1 1 1 - (j : ZMod 5) * X.1 1 0] := by
  have hinv :
      ((((U5 ^ j)⁻¹ : SpecialLinearGroup (Fin 2) (ZMod 5)) :
        Matrix (Fin 2) (Fin 2) (ZMod 5))) = !![(1 : ZMod 5), -(j : ZMod 5); 0, 1] := by
    let Vj : SpecialLinearGroup (Fin 2) (ZMod 5) :=
      ⟨!![(1 : ZMod 5), -(j : ZMod 5); 0, 1], by simp [Matrix.det_fin_two]⟩
    have hmul : (U5 ^ j) * Vj = 1 := by
      apply Subtype.ext
      change (((U5 ^ j : SpecialLinearGroup (Fin 2) (ZMod 5)) :
          Matrix (Fin 2) (Fin 2) (ZMod 5))) * (Vj : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1
      rw [U5_coe_pow]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [Vj, Matrix.mul_apply, Fin.sum_univ_two]
    have hinvj : (U5 ^ j)⁻¹ = Vj := inv_eq_of_mul_eq_one_right hmul
    exact congrArg Subtype.val hinvj
  rw [adSL2F5_coe_apply, U5_coe_pow, hinv]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

theorem adSL2F5_U5_coe (X : sl2F5) :
    (adSL2F5 U5 X).1 =
      !![X.1 0 0 + X.1 1 0, X.1 0 1 + (X.1 1 1 - X.1 0 0) - X.1 1 0;
         X.1 1 0, X.1 1 1 - X.1 1 0] := by
  have h1 := adSL2F5_U5_pow_coe 1 X
  rw [pow_one] at h1
  simpa using h1

/-- Exact characterization of `U₅`-invariants `𝔰𝔩₂(𝔽₅)^{U₅} = 𝔽₅ · e`:
`Ad(U₅)(X) = X` if and only if `X` is strictly upper-triangular (`X₀₀ = X₁₀ = X₁₁ = 0`). -/
theorem adSL2F5_U5_eq_self_iff (X : sl2F5) :
    adSL2F5 U5 X = X ↔ X.1 0 0 = 0 ∧ X.1 1 0 = 0 ∧ X.1 1 1 = 0 := by
  have htr := sl2F5_trace_eq_zero X
  constructor
  · intro h
    have hmat := congrArg Subtype.val h
    rw [adSL2F5_U5_coe] at hmat
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ M 0 0) hmat
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ M 0 1) hmat
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
    have hw : X.1 1 0 = 0 := by linear_combination h00
    have h2x : X.1 0 0 * (2 : ZMod 5) = 0 := by
      linear_combination -h01 + htr - hw
    have h2u : IsUnit (2 : ZMod 5) :=
      isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 5), by decide⟩
    have hx : X.1 0 0 = 0 := h2u.mul_left_eq_zero.mp h2x
    have hy : X.1 1 1 = 0 := by linear_combination htr - hx
    exact ⟨hx, hw, hy⟩
  · rintro ⟨hx, hw, hy⟩
    apply Subtype.ext
    rw [adSL2F5_U5_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hx, hw, hy]

/-- Exact characterization of the `U₅`-coboundary image `im(Ad(U₅) - I) ⊂ 𝔰𝔩₂(𝔽₅)`:
`X = Ad(U₅)(Y) - Y` for some `Y ∈ 𝔰𝔩₂(𝔽₅)` if and only if `X₁₀ = 0` (upper-triangular). -/
theorem exists_adSL2F5_U5_sub_self_iff (X : sl2F5) :
    (∃ Y : sl2F5, adSL2F5 U5 Y - Y = X) ↔ X.1 1 0 = 0 := by
  have htr := sl2F5_trace_eq_zero X
  constructor
  · rintro ⟨Y, hY⟩
    have h10 := congrArg (fun Z : sl2F5 ↦ Z.1 1 0) hY
    change ((adSL2F5 U5 Y).1 - Y.1) 1 0 = X.1 1 0 at h10
    rw [adSL2F5_U5_coe] at h10
    dsimp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h10
    linear_combination -h10
  · intro hw
    let c : ZMod 5 := -(3 : ZMod 5) * (X.1 0 1 + X.1 0 0)
    let Y : sl2F5 :=
      ⟨!![c, (0 : ZMod 5); X.1 0 0, -c], by
        change Matrix.trace _ = 0
        simp [Matrix.trace, Fin.sum_univ_two]⟩
    refine ⟨Y, ?_⟩
    apply Subtype.ext
    change (adSL2F5 U5 Y).1 - Y.1 = X.1
    rw [adSL2F5_U5_coe]
    have h6 : ((6 : ℕ) : ZMod 5) = 1 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Y, c, Matrix.sub_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · ring
    · calc
        0 + (-(-(3 : ZMod 5) * (X.1 0 1 + X.1 0 0)) - -(3 : ZMod 5) * (X.1 0 1 + X.1 0 0)) -
            X.1 0 0 - 0
          = ((6 : ℕ) : ZMod 5) * (X.1 0 1 + X.1 0 0) - X.1 0 0 := by push_cast; ring
        _ = X.1 0 1 := by rw [h6, one_mul, add_sub_cancel_right]
    · rw [sub_self]
      exact hw.symm
    · linear_combination -htr

/-- Characteristic-`5` unipotent trace identity `∑_{j=0}^4 Ad(U₅^j)(X) = 0` on `𝔰𝔩₂(𝔽₅)`, ensuring
that at every `q_v ≡ 1 (mod 5)` the tame relation `ϕ_v τ_v = τ_v^{q_v} ϕ_v` reduces on
`1`-cocycles `(X_τ, X_ϕ)` to `Ad(U₅)(X_ϕ) = X_ϕ`. -/
theorem sum_adSL2F5_U5_pow_five (X : sl2F5) :
    ∑ j ∈ range 5, adSL2F5 (U5 ^ j) X = 0 := by
  apply Subtype.ext
  have h5 : ((5 : ℕ) : ZMod 5) = 0 := by decide
  have h10 : ((10 : ℕ) : ZMod 5) = 0 := by decide
  have h30 : ((30 : ℕ) : ZMod 5) = 0 := by decide
  have hsum_val :
      (∑ j ∈ range 5, adSL2F5 (U5 ^ j) X).1 =
        ∑ j ∈ range 5, (adSL2F5 (U5 ^ j) X).1 :=
    AddSubmonoidClass.coe_finsetSum (fun j ↦ adSL2F5 (U5 ^ j) X) (range 5)
  rw [hsum_val]
  change (∑ j ∈ range 5, (adSL2F5 (U5 ^ j) X).1) = (0 : Matrix (Fin 2) (Fin 2) (ZMod 5))
  ext i k
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.zero_apply, adSL2F5_U5_pow_coe,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sum_range_succ, range_zero,
      sum_empty, zero_add]
  · calc
      (X.1 0 0 + ((0 : ℕ) : ZMod 5) * X.1 1 0) +
          (X.1 0 0 + ((1 : ℕ) : ZMod 5) * X.1 1 0) +
          (X.1 0 0 + ((2 : ℕ) : ZMod 5) * X.1 1 0) +
          (X.1 0 0 + ((3 : ℕ) : ZMod 5) * X.1 1 0) +
          (X.1 0 0 + ((4 : ℕ) : ZMod 5) * X.1 1 0)
        = ((5 : ℕ) : ZMod 5) * X.1 0 0 + ((10 : ℕ) : ZMod 5) * X.1 1 0 := by push_cast; ring
      _ = 0 := by rw [h5, h10, zero_mul, zero_mul, add_zero]
  · calc
      (X.1 0 1 + ((0 : ℕ) : ZMod 5) * (X.1 1 1 - X.1 0 0) - ((0 : ℕ) : ZMod 5) ^ 2 * X.1 1 0) +
          (X.1 0 1 + ((1 : ℕ) : ZMod 5) * (X.1 1 1 - X.1 0 0) - ((1 : ℕ) : ZMod 5) ^ 2 * X.1 1 0) +
          (X.1 0 1 + ((2 : ℕ) : ZMod 5) * (X.1 1 1 - X.1 0 0) - ((2 : ℕ) : ZMod 5) ^ 2 * X.1 1 0) +
          (X.1 0 1 + ((3 : ℕ) : ZMod 5) * (X.1 1 1 - X.1 0 0) - ((3 : ℕ) : ZMod 5) ^ 2 * X.1 1 0) +
          (X.1 0 1 + ((4 : ℕ) : ZMod 5) * (X.1 1 1 - X.1 0 0) - ((4 : ℕ) : ZMod 5) ^ 2 * X.1 1 0)
        = ((5 : ℕ) : ZMod 5) * X.1 0 1 + ((10 : ℕ) : ZMod 5) * (X.1 1 1 - X.1 0 0) -
            ((30 : ℕ) : ZMod 5) * X.1 1 0 := by push_cast; ring
      _ = 0 := by rw [h5, h10, h30, zero_mul, zero_mul, zero_mul, add_zero, sub_zero]
  · calc
      X.1 1 0 + X.1 1 0 + X.1 1 0 + X.1 1 0 + X.1 1 0 = ((5 : ℕ) : ZMod 5) * X.1 1 0 := by
        push_cast; ring
      _ = 0 := by rw [h5, zero_mul]
  · calc
      (X.1 1 1 - ((0 : ℕ) : ZMod 5) * X.1 1 0) +
          (X.1 1 1 - ((1 : ℕ) : ZMod 5) * X.1 1 0) +
          (X.1 1 1 - ((2 : ℕ) : ZMod 5) * X.1 1 0) +
          (X.1 1 1 - ((3 : ℕ) : ZMod 5) * X.1 1 0) +
          (X.1 1 1 - ((4 : ℕ) : ZMod 5) * X.1 1 0)
        = ((5 : ℕ) : ZMod 5) * X.1 1 1 - ((10 : ℕ) : ZMod 5) * X.1 1 0 := by push_cast; ring
      _ = 0 := by rw [h5, h10, zero_mul, zero_mul, sub_zero]

/-- At any split prime `v` with `q_v ≡ 1 (mod 5)`, the tame inertia-Frobenius `1`-cocycle equation
`c(ϕ_v) + Ad(1) c(τ_v) = (∑_{j < q_v} Ad(U₅^j) c(τ_v)) + Ad(U₅^{q_v}) c(ϕ_v)` holds for
`(X_τ, X_ϕ) ∈ 𝔰𝔩₂(𝔽₅) × 𝔰𝔩₂(𝔽₅)` if and only if `Ad(U₅)(X_ϕ) = X_ϕ`. -/
theorem tameCocycleRelation_iff_adSL2F5_U5_fixed
    {qv : ℕ} (hqv : qv % 5 = 1) (Xτ Xφ : sl2F5) :
    Xφ + Xτ = (∑ j ∈ range qv, adSL2F5 (U5 ^ j) Xτ) + adSL2F5 (U5 ^ qv) Xφ ↔
      adSL2F5 U5 Xφ = Xφ := by
  have hdecomp : qv = 5 * (qv / 5) + 1 := by omega
  have hU5_qv : U5 ^ qv = U5 := by
    conv_lhs => rw [hdecomp]
    rw [pow_add, pow_mul, U5_pow_five, one_pow, one_mul, pow_one]
  have hsum_mult : ∀ k : ℕ, ∑ j ∈ range (5 * k), adSL2F5 (U5 ^ j) Xτ = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : 5 * (k + 1) = 5 * k + 5 := by ring
      rw [hsplit, sum_range_add, ih, zero_add]
      have hper : ∀ j : ℕ, U5 ^ (5 * k + j) = U5 ^ j := by
        intro j
        rw [pow_add, pow_mul, U5_pow_five, one_pow, one_mul]
      calc
        ∑ j ∈ range 5, adSL2F5 (U5 ^ (5 * k + j)) Xτ
          = ∑ j ∈ range 5, adSL2F5 (U5 ^ j) Xτ := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [hper j]
        _ = 0 := sum_adSL2F5_U5_pow_five Xτ
  have hsum_qv : ∑ j ∈ range qv, adSL2F5 (U5 ^ j) Xτ = Xτ := by
    conv_lhs => rw [hdecomp]
    rw [sum_range_succ, hsum_mult (qv / 5), zero_add]
    have h1 : U5 ^ (5 * (qv / 5)) = 1 := by
      rw [pow_mul, U5_pow_five, one_pow]
    rw [h1, map_one]
    rfl
  rw [hsum_qv, hU5_qv]
  constructor
  · intro h
    have h' : Xτ + Xφ = Xτ + adSL2F5 U5 Xφ := by
      rw [add_comm Xτ Xφ]
      exact h
    exact (add_left_cancel h').symm
  · intro h
    rw [h, add_comm]

/-- Tame local `1`-cocycle space `Z¹_tame(F_v, 𝔰𝔩₂(𝔽₅))` at `q_v ≡ 1 (mod 5)`: pairs
`(X_τ, X_ϕ) ∈ 𝔰𝔩₂(𝔽₅) × 𝔰𝔩₂(𝔽₅)` with `Ad(U₅)(X_ϕ) = X_ϕ`. -/
def TameLocalCocycleF5 : Submodule (ZMod 5) (sl2F5 × sl2F5) where
  carrier := {u | adSL2F5 U5 u.2 = u.2}
  add_mem' {u v} hu hv := by
    change adSL2F5 U5 (u.2 + v.2) = u.2 + v.2
    rw [map_add, hu, hv]
  zero_mem' := by
    change adSL2F5 U5 0 = 0
    exact map_zero _
  smul_mem' r {u} hu := by
    change adSL2F5 U5 (r • u.2) = r • u.2
    rw [map_smul, hu]

/-- Retained-Steinberg tangent cocycle subspace `L̃_v ⊂ Z¹_tame(F_v, 𝔰𝔩₂(𝔽₅))` (first-order
`(a, u, z)`-tangent space of Section 2's smooth local ring `retainedSteinbergDeformationEquiv`):
`(X_τ, X_ϕ)` with `X_τ ∈ im(Ad(U₅) - I)` (`(X_τ)₁₀ = 0`) and `Ad(U₅)(X_ϕ) = X_ϕ`. -/
def RetainedSteinbergTangentF5 : Submodule (ZMod 5) (sl2F5 × sl2F5) where
  carrier := {u | u.1.1 1 0 = 0 ∧ adSL2F5 U5 u.2 = u.2}
  add_mem' {u v} hu hv := by
    refine ⟨?_, ?_⟩
    · change (u.1.1 + v.1.1) 1 0 = 0
      rw [Matrix.add_apply, hu.1, hv.1, add_zero]
    · change adSL2F5 U5 (u.2 + v.2) = u.2 + v.2
      rw [map_add, hu.2, hv.2]
  zero_mem' := ⟨rfl, map_zero _⟩
  smul_mem' r {u} hu := by
    refine ⟨?_, ?_⟩
    · change (r • u.1.1) 1 0 = 0
      rw [Matrix.smul_apply, hu.1, smul_zero]
    · change adSL2F5 U5 (r • u.2) = r • u.2
      rw [map_smul, hu.2]

theorem retainedSteinbergTangentF5_le_tameLocalCocycleF5 :
    RetainedSteinbergTangentF5 ≤ TameLocalCocycleF5 :=
  fun _ hu ↦ hu.2

/-- Alternating tame local trace pairing `⟨(X_τ, X_ϕ), (Y_τ, Y_ϕ)⟩_loc = tr(X_τ Y_ϕ) - tr(Y_τ X_ϕ)`
representing the local Tate cup-product pairing on `Z¹_tame(F_v, 𝔰𝔩₂(𝔽₅))` when `q_v ≡ 1 (mod 5)`
(so `𝔰𝔩₂(𝔽₅)(1) ≅ 𝔰𝔩₂(𝔽₅)` via `μ₅ ⊂ F_v`). -/
def tameLocalPairing (u v : sl2F5 × sl2F5) : ZMod 5 :=
  Matrix.trace (u.1.1 * v.2.1) - Matrix.trace (v.1.1 * u.2.1)

/-- The alternating tame local pairing vanishes identically on all local coboundaries
`B¹_tame = {(Ad(U₅) Y - Y, 0) | Y ∈ 𝔰𝔩₂(𝔽₅)}` against `Z¹_tame`, hence descends unconditionally
to `H¹_tame = Z¹_tame ⧸ B¹_tame`. -/
theorem tameLocalPairing_coboundary_left
    (Y : sl2F5) {v : sl2F5 × sl2F5} (hv : v ∈ TameLocalCocycleF5) :
    tameLocalPairing (adSL2F5 U5 Y - Y, 0) v = 0 := by
  obtain ⟨hx, hw, hy⟩ := (adSL2F5_U5_eq_self_iff v.2).mp hv
  let Z : sl2F5 := adSL2F5 U5 Y - Y
  have h10 : Z.1 1 0 = 0 :=
    (exists_adSL2F5_U5_sub_self_iff Z).mp ⟨Y, rfl⟩
  change Matrix.trace (Z.1 * v.2.1) -
    Matrix.trace (v.1.1 * (0 : Matrix (Fin 2) (Fin 2) (ZMod 5))) = 0
  have htr1 : Matrix.trace (Z.1 * v.2.1) = 0 := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hx, hw, hy, h10]
  have htr2 : Matrix.trace (v.1.1 * (0 : Matrix (Fin 2) (Fin 2) (ZMod 5))) = 0 := by
    simp
  rw [htr1, htr2, sub_self]

/-- Non-degeneracy witness on the complementary lines `(f, 0)` and `(0, e)`:
`⟨(f, 0), (0, e)⟩_loc = 1 ≠ 0 ∈ 𝔽₅`. -/
theorem tameLocalPairing_fF5_eF5 :
    tameLocalPairing (fF5, 0) (0, eF5) = 1 := by
  change Matrix.trace (fF5.1 * eF5.1) -
    Matrix.trace ((0 : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
      (0 : Matrix (Fin 2) (Fin 2) (ZMod 5))) = 1
  simp [fF5, eF5, Matrix.trace, Fin.sum_univ_two]

/-- **Exact Lagrangian Self-Orthogonality (`L̃_v^⊥ = L̃_v`)**:
Inside `Z¹_tame(F_v, 𝔰𝔩₂(𝔽₅))`, a tame local cocycle `u = (X_τ, X_ϕ)` is orthogonal to
`RetainedSteinbergTangentF5` under `tameLocalPairing` if and only if `u` itself lies in
`RetainedSteinbergTangentF5`. -/
theorem retainedSteinbergTangentF5_orthogonal_iff
    {u : sl2F5 × sl2F5} (hu : u ∈ TameLocalCocycleF5) :
    (∀ v ∈ RetainedSteinbergTangentF5, tameLocalPairing u v = 0) ↔
      u ∈ RetainedSteinbergTangentF5 := by
  obtain ⟨hux00, hux10, hux11⟩ := (adSL2F5_U5_eq_self_iff u.2).mp hu
  constructor
  · intro horth
    refine ⟨?_, hu⟩
    have hv_e : ((0 : sl2F5), eF5) ∈ RetainedSteinbergTangentF5 := by
      refine ⟨rfl, ?_⟩
      rw [adSL2F5_U5_eq_self_iff]
      exact ⟨rfl, rfl, rfl⟩
    have h0 := horth ((0 : sl2F5), eF5) hv_e
    change Matrix.trace (u.1.1 * eF5.1) -
      Matrix.trace ((0 : Matrix (Fin 2) (Fin 2) (ZMod 5)) * u.2.1) = 0 at h0
    have htr : Matrix.trace (u.1.1 * eF5.1) -
        Matrix.trace ((0 : Matrix (Fin 2) (Fin 2) (ZMod 5)) * u.2.1) = u.1.1 1 0 := by
      simp [eF5, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    exact htr.symm.trans h0
  · rintro ⟨hu10, _⟩ v ⟨hv10, hvφ⟩
    obtain ⟨hvx00, hvx10, hvx11⟩ := (adSL2F5_U5_eq_self_iff v.2).mp hvφ
    dsimp only [tameLocalPairing]
    have h1 : Matrix.trace (u.1.1 * v.2.1) = 0 := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hvx00, hvx10, hvx11, hu10]
    have h2 : Matrix.trace (v.1.1 * u.2.1) = 0 := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hux00, hux10, hux11, hv10]
    rw [h1, h2, sub_self]

/-- **Dual-Selmer Elimination of `H¹(SL₂(𝔽₅), 𝔰𝔩₂(𝔽₅))` (`Theorem 1.4(2b)`)**:
Every global `1`-cocycle `c ∈ Z¹(SL₂(𝔽₅), 𝔰𝔩₂(𝔽₅))` whose tame local evaluation `(c(U₅), c(1))` at
the retained-Steinberg protected place `v` lies in the dual-Selmer orthogonal complement
`RetainedSteinbergTangentF5^⊥` is a global coboundary on `SL₂(𝔽₅)`. -/
theorem sl2F5_isCoboundary_of_retainedSteinberg_dualSelmer
    (c : SpecialLinearGroup (Fin 2) (ZMod 5) → sl2F5)
    (hc : ∀ g₁ g₂ : SpecialLinearGroup (Fin 2) (ZMod 5),
      c (g₁ * g₂) = c g₁ + adSL2F5 g₁ (c g₂))
    (hdual : ∀ v ∈ RetainedSteinbergTangentF5, tameLocalPairing (c U5, c 1) v = 0) :
    ∃ m : sl2F5, ∀ g : SpecialLinearGroup (Fin 2) (ZMod 5),
      c g = adSL2F5 g m - m := by
  have hc1 : c 1 = 0 := by
    have h := hc 1 1
    rw [mul_one, map_one] at h
    have h' : c 1 + c 1 = c 1 := h.symm
    exact add_eq_left.mp h'
  have htame : (c U5, c 1) ∈ TameLocalCocycleF5 := by
    change adSL2F5 U5 (c 1) = c 1
    rw [hc1, map_zero]
  have htan : (c U5, c 1) ∈ RetainedSteinbergTangentF5 :=
    (retainedSteinbergTangentF5_orthogonal_iff htame).mp hdual
  obtain ⟨m₀, hm₀⟩ := (exists_adSL2F5_U5_sub_self_iff (c U5)).mpr htan.1
  have hpow_nat : ∀ n : ℕ, c (U5 ^ n) = adSL2F5 (U5 ^ n) m₀ - m₀ := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, hc1, map_one]
      change (0 : sl2F5) = m₀ - m₀
      rw [sub_self]
    | succ n ih =>
      rw [pow_succ', hc U5 (U5 ^ n), ih, ← hm₀, map_sub]
      have hmul : adSL2F5 U5 (adSL2F5 (U5 ^ n) m₀) = adSL2F5 (U5 * U5 ^ n) m₀ := by
        rw [map_mul]
        rfl
      rw [hmul]
      abel
  have hpow_int : ∀ z : ℤ, c (U5 ^ z) = adSL2F5 (U5 ^ z) m₀ - m₀ := by
    intro z
    have hmod : ∃ q : ℤ, ∃ k : ℕ, k < 5 ∧ z = 5 * q + (k : ℤ) :=
      ⟨z / 5, (z % 5).toNat, by omega, by omega⟩
    rcases hmod with ⟨q, k, _, rfl⟩
    have hz : U5 ^ (5 * q + (k : ℤ)) = U5 ^ k := by
      rw [zpow_add, zpow_mul, zpow_natCast,
        show U5 ^ (5 : ℤ) = (1 : SpecialLinearGroup (Fin 2) (ZMod 5)) from U5_pow_five,
        one_zpow, one_mul]
    rw [hz, hpow_nat k]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let H : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 5)) := Subgroup.zpowers U5
  have : Fintype (SpecialLinearGroup (Fin 2) (ZMod 5)) := inferInstance
  have : H.FiniteIndex := inferInstance
  refine isCoboundary_of_restrict_subgroup H adSL2F5 c hc isUnit_index_zpowers_U5_zmod5 ⟨m₀, ?_⟩
  rintro ⟨h, hh⟩
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  exact hpow_int z

end RetainedSteinbergDualSelmerMod5

end TruthMines.Results.BirchSwinnertonDyer

end
