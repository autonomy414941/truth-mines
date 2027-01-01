/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration.Filtration
public import TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration.DualityAndForms
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval

/-!
# Jacobson–Morozov, `𝔰𝔩₂`-Triples, Tensor Products, and Internal Hom

This module establishes the characteristic-zero `𝔰𝔩₂` characterization of Deligne's monodromy
weight filtration together with its compatibility under tensor products and internal `Hom`
(P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §§1.6.3 & 1.6.9;
N. Bourbaki, *Groupes et algèbres de Lie*, Ch. VIII §1):

1. **Jacobson–Morozov for `𝔤𝔩(V)`**: every nilpotent endomorphism `N` on a finite-dimensional
   vector space `V` embeds into an `𝔰𝔩₂`-triple `(H, X, N)` (bridged to Mathlib's `IsSl2Triple`
   when `N ≠ 0` over a field of characteristic `0`).
2. **`𝔰𝔩₂`-triple characterization over arbitrary `CharZero k`**: for any `𝔰𝔩₂`-triple `(H, X, Y)`
   on a finite-dimensional `k`-vector space `V`, `H` is diagonalizable with integer eigenvalues,
   `Y` is nilpotent, and the cumulative `H`-eigenspace filtration
   `W_i = ⨆ (n : ℤ) (_ : n ≤ i), ker (H - n • 1)` coincides with the monodromy weight filtration
   `monodromyWeightFiltration Y hY i`. The proof establishes complete reducibility over
   `AlgebraicClosure k` via highest-weight vectors and descends diagonalizability to `k` using
   Lagrange interpolation.
3. **Tensor product and internal `Hom` compatibility (Deligne, *Weil II*, §1.6.9)**: over any
   `CharZero k`,
   * `W_i(V₁ ⊗ V₂, N₁ ⊗ 1 + 1 ⊗ N₂) = ⨆ (a b : ℤ) (_ : a + b = i), W_a(V₁) ⊗ W_b(V₂)`,
   * `f ∈ W_i(V₁ →ₗ[k] V₂, ad(N₁, N₂)) ↔ ∀ a : ℤ, (W_a(V₁)).map f ≤ W_{a+i}(V₂)`.
4. **Sharpness in characteristic `2`**: explicit `ZMod 2` counterexamples showing that both tensor
   product compatibility and internal `Hom` compatibility fail in characteristic `2`.
-/

@[expose] public section

open scoped TensorProduct

namespace TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration

section Sl2Relations

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The commutation relations of an `𝔰𝔩₂`-triple `(H, X, Y)` in `Module.End k V`,
allowing the degenerate triple `(0, 0, 0)`. When `H ≠ 0`, this is equivalent to Mathlib's
`IsSl2Triple` with respect to `LieRing.ofAssociativeRing`. -/
def SatisfiesSl2Relations (H X Y : Module.End k V) : Prop :=
  H * X - X * H = (2 : k) • X ∧
  H * Y - Y * H = -(2 : k) • Y ∧
  X * Y - Y * X = H

/-- Bridge from Mathlib's `IsSl2Triple` (in the commutator Lie ring of `Module.End k V`) to
`SatisfiesSl2Relations`. -/
theorem satisfiesSl2Relations_of_isSl2Triple {H X Y : Module.End k V}
    (ht : @IsSl2Triple (Module.End k V) LieRing.ofAssociativeRing H X Y) :
    SatisfiesSl2Relations H X Y := by
  let : LieRing (Module.End k V) := LieRing.ofAssociativeRing
  refine ⟨?_, ?_, ?_⟩
  · have h := ht.lie_h_e_nsmul
    change H * X - X * H = 2 • X at h
    simpa [two_smul] using h
  · have h := ht.lie_h_f_nsmul
    change H * Y - Y * H = -(2 • Y) at h
    simpa [two_smul] using h
  · exact ht.lie_e_f

/-- Bridge from `SatisfiesSl2Relations` with `H ≠ 0` to Mathlib's `IsSl2Triple`. -/
theorem isSl2Triple_of_satisfiesSl2Relations {H X Y : Module.End k V}
    (hrel : SatisfiesSl2Relations H X Y) (hH : H ≠ 0) :
    @IsSl2Triple (Module.End k V) LieRing.ofAssociativeRing H X Y := by
  let : LieRing (Module.End k V) := LieRing.ofAssociativeRing
  exact
    { h_ne_zero := hH
      lie_e_f := hrel.2.2
      lie_h_e_nsmul := by change H * X - X * H = 2 • X; simpa [two_smul] using hrel.1
      lie_h_f_nsmul := by change H * Y - Y * H = -(2 • Y); simpa [two_smul] using hrel.2.1 }

lemma satisfiesSl2Relations_comm_h_pow_y {H X Y : Module.End k V}
    (hrel : SatisfiesSl2Relations H X Y) (n : ℕ) :
    H * Y ^ n - Y ^ n * H = -((2 * (n : k)) • Y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : H * Y = Y * H - (2 : k) • Y := by
      have h := hrel.2.1
      rw [sub_eq_iff_eq_add, neg_smul] at h
      rw [h]; abel
    have ih' : H * Y ^ n = Y ^ n * H - (2 * (n : k)) • Y ^ n := by
      rw [sub_eq_iff_eq_add] at ih
      rw [ih]; abel
    have hstep : H * Y ^ (n + 1) = Y ^ (n + 1) * H - (2 * ((n + 1 : ℕ) : k)) • Y ^ (n + 1) := by
      calc H * Y ^ (n + 1) = (H * Y ^ n) * Y := by rw [pow_succ, ← mul_assoc]
        _ = (Y ^ n * H - (2 * (n : k)) • Y ^ n) * Y := by rw [ih']
        _ = Y ^ n * (H * Y) - (2 * (n : k)) • (Y ^ n * Y) := by
          rw [sub_mul, mul_assoc, Algebra.smul_mul_assoc]
        _ = Y ^ n * (Y * H - (2 : k) • Y) - (2 * (n : k)) • Y ^ (n + 1) := by
          rw [h1, ← pow_succ]
        _ = Y ^ (n + 1) * H - (2 : k) • Y ^ (n + 1) - (2 * (n : k)) • Y ^ (n + 1) := by
          rw [mul_sub, ← mul_assoc, ← pow_succ, Algebra.mul_smul_comm, ← pow_succ]
        _ = Y ^ (n + 1) * H - (2 * ((n + 1 : ℕ) : k)) • Y ^ (n + 1) := by
          rw [sub_sub, ← add_smul]; congr 2; push_cast; ring
    rw [hstep]; abel

lemma satisfiesSl2Relations_comm_h_pow_x {H X Y : Module.End k V}
    (hrel : SatisfiesSl2Relations H X Y) (n : ℕ) :
    H * X ^ n - X ^ n * H = (2 * (n : k)) • X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : H * X = X * H + (2 : k) • X := by
      have := hrel.1; rw [sub_eq_iff_eq_add] at this; rw [this]; abel
    have ih' : H * X ^ n = X ^ n * H + (2 * (n : k)) • X ^ n := by
      rw [sub_eq_iff_eq_add] at ih; rw [ih]; abel
    calc H * X ^ (n + 1) - X ^ (n + 1) * H
        = (H * X ^ n) * X - X ^ (n + 1) * H := by rw [pow_succ, ← mul_assoc]
      _ = (X ^ n * H + (2 * (n : k)) • X ^ n) * X - X ^ (n + 1) * H := by rw [ih']
      _ = X ^ n * (X * H + (2 : k) • X) + (2 * (n : k)) • X ^ (n + 1) - X ^ (n + 1) * H := by
        rw [add_mul, mul_assoc, h1, Algebra.smul_mul_assoc, ← pow_succ]
      _ = (2 * ((n + 1 : ℕ) : k)) • X ^ (n + 1) := by
        rw [mul_add, ← mul_assoc, ← pow_succ, Algebra.mul_smul_comm, ← pow_succ]
        have : X ^ (n + 1) * H + (2 : k) • X ^ (n + 1) + (2 * (n : k)) • X ^ (n + 1) -
            X ^ (n + 1) * H = (2 : k) • X ^ (n + 1) + (2 * (n : k)) • X ^ (n + 1) := by abel
        rw [this, ← add_smul]; congr 1; push_cast; ring

lemma satisfiesSl2Relations_comm_x_pow_y {H X Y : Module.End k V}
    (hrel : SatisfiesSl2Relations H X Y) (n : ℕ) :
    X * Y ^ (n + 1) - Y ^ (n + 1) * X =
      ((n + 1 : ℕ) : k) • (Y ^ n * (H - (n : k) • (1 : Module.End k V))) := by
  induction n with
  | zero => simp [hrel.2.2]
  | succ n ih =>
    have hXY : X * Y = Y * X + H := by
      have := hrel.2.2; rw [sub_eq_iff_eq_add] at this; rw [this]; abel
    have hHY : H * Y = Y * H - (2 : k) • Y := by
      have h := hrel.2.1; rw [sub_eq_iff_eq_add, neg_smul] at h; rw [h]; abel
    have hcomm_n : Y ^ n * H - (2 * (n : k)) • Y ^ n = H * Y ^ n := by
      have h := satisfiesSl2Relations_comm_h_pow_y hrel n
      rw [sub_eq_iff_eq_add] at h
      rw [h]; abel
    have ih' : X * Y ^ (n + 1) = Y ^ (n + 1) * X +
        ((n + 1 : ℕ) : k) • (Y ^ n * (H - (n : k) • (1 : Module.End k V))) := by
      rw [sub_eq_iff_eq_add] at ih; rw [ih]; abel
    calc X * Y ^ (n + 2) - Y ^ (n + 2) * X
        = (X * Y ^ (n + 1)) * Y - Y ^ (n + 2) * X := by rw [pow_succ, ← mul_assoc]
      _ = (Y ^ (n + 1) * X +
            ((n + 1 : ℕ) : k) • (Y ^ n * (H - (n : k) • (1 : Module.End k V)))) * Y -
            Y ^ (n + 2) * X := by rw [ih']
      _ = Y ^ (n + 1) * (X * Y) - Y ^ (n + 2) * X +
            ((n + 1 : ℕ) : k) • (Y ^ n * ((H - (n : k) • (1 : Module.End k V)) * Y)) := by
        rw [add_mul, mul_assoc, Algebra.smul_mul_assoc, mul_assoc]
        abel
      _ = Y ^ (n + 1) * H +
            ((n + 1 : ℕ) : k) • (Y ^ (n + 1) * (H - ((n : k) + 2) • (1 : Module.End k V))) := by
        rw [hXY, mul_add, ← mul_assoc, ← pow_succ]
        have h1 : Y ^ (n + 2) * X + Y ^ (n + 1) * H - Y ^ (n + 2) * X = Y ^ (n + 1) * H := by abel
        rw [h1]
        congr 2
        have h2 : (H - (n : k) • (1 : Module.End k V)) * Y =
            Y * (H - ((n : k) + 2) • (1 : Module.End k V)) := by
          rw [sub_mul, hHY, mul_sub, Algebra.smul_mul_assoc, one_mul,
              Algebra.mul_smul_comm, mul_one, add_smul]
          abel
        rw [h2, ← mul_assoc, ← pow_succ]
      _ = ((n + 2 : ℕ) : k) • (Y ^ (n + 1) * (H - ((n + 1 : ℕ) : k) • (1 : Module.End k V))) := by
        simp only [mul_sub, Algebra.mul_smul_comm, mul_one, smul_sub, smul_smul]
        have hc1 : (1 : k) + ((n + 1 : ℕ) : k) = ((n + 2 : ℕ) : k) := by push_cast; ring
        have hc2 : ((n + 1 : ℕ) : k) * ((n : k) + 2) = ((n + 2 : ℕ) : k) * ((n + 1 : ℕ) : k) := by
          push_cast; ring
        calc Y ^ (n + 1) * H +
              (((n + 1 : ℕ) : k) • (Y ^ (n + 1) * H) -
                (((n + 1 : ℕ) : k) * ((n : k) + 2)) • Y ^ (n + 1))
            = ((1 : k) + ((n + 1 : ℕ) : k)) • (Y ^ (n + 1) * H) -
                (((n + 1 : ℕ) : k) * ((n : k) + 2)) • Y ^ (n + 1) := by
              rw [add_smul, one_smul]; abel
          _ = ((n + 2 : ℕ) : k) • (Y ^ (n + 1) * H) -
                (((n + 2 : ℕ) : k) * ((n + 1 : ℕ) : k)) • Y ^ (n + 1) := by
              rw [hc1, hc2]

/-- The cumulative `H`-eigenspace filtration `W_i = ⨆ (n : ℤ) (_ : n ≤ i), ker (H - n • 1)`. -/
def eigenspaceFiltration (H : Module.End k V) (i : ℤ) : Submodule k V :=
  ⨆ (n : ℤ) (_ : n ≤ i), LinearMap.ker (H - (n : k) • (1 : Module.End k V))

/-- The Casimir operator `C = H^2 + 2H + 4YX` of an `𝔰𝔩₂`-triple `(H, X, Y)`. -/
def sl2Casimir (H X Y : Module.End k V) : Module.End k V :=
  H * H + (2 : k) • H + (4 : k) • (Y * X)

lemma sl2Casimir_eq_alt {H X Y : Module.End k V} (hrel : SatisfiesSl2Relations H X Y) :
    sl2Casimir H X Y = H * H - (2 : k) • H + (4 : k) • (X * Y) := by
  have hXY : X * Y = Y * X + H := by
    have := hrel.2.2; rw [sub_eq_iff_eq_add] at this; rw [this]; abel
  rw [sl2Casimir, hXY, smul_add]
  have h42 : (4 : k) • H - (2 : k) • H = (2 : k) • H := by
    rw [← sub_smul]; norm_num
  calc H * H + (2 : k) • H + (4 : k) • (Y * X)
      = H * H + ((4 : k) • H - (2 : k) • H) + (4 : k) • (Y * X) := by rw [h42]
    _ = H * H - (2 : k) • H + ((4 : k) • (Y * X) + (4 : k) • H) := by abel

lemma sl2Casimir_comm_h {H X Y : Module.End k V} (hrel : SatisfiesSl2Relations H X Y) :
    H * sl2Casimir H X Y = sl2Casimir H X Y * H := by
  have hHX : H * X = X * H + (2 : k) • X := by
    have := hrel.1; rw [sub_eq_iff_eq_add] at this; rw [this]; abel
  have hHY : H * Y = Y * H - (2 : k) • Y := by
    have h := hrel.2.1; rw [sub_eq_iff_eq_add, neg_smul] at h; rw [h]; abel
  have hYX : H * (Y * X) = (Y * X) * H := by
    calc H * (Y * X) = (H * Y) * X := (mul_assoc _ _ _).symm
      _ = (Y * H - (2 : k) • Y) * X := by rw [hHY]
      _ = Y * (H * X) - (2 : k) • (Y * X) := by rw [sub_mul, mul_assoc, Algebra.smul_mul_assoc]
      _ = Y * (X * H + (2 : k) • X) - (2 : k) • (Y * X) := by rw [hHX]
      _ = (Y * X) * H + (2 : k) • (Y * X) - (2 : k) • (Y * X) := by
        rw [mul_add, ← mul_assoc, Algebra.mul_smul_comm]
      _ = (Y * X) * H := by abel
  simp only [sl2Casimir, mul_add, add_mul, mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    hYX]

lemma sl2Casimir_comm_x {H X Y : Module.End k V} (hrel : SatisfiesSl2Relations H X Y) :
    X * sl2Casimir H X Y = sl2Casimir H X Y * X := by
  have hXH : X * H = H * X - (2 : k) • X := by
    calc X * H = H * X - (H * X - X * H) := by abel
      _ = H * X - (2 : k) • X := by rw [hrel.1]
  have hXY : X * Y = Y * X + H := by
    have h := hrel.2.2; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
  have h22 : (2 : k) • (H * X) + (2 : k) • (H * X) = (4 : k) • (H * X) := by
    rw [← add_smul]; norm_num
  have hXH2 : X * (H * H) = H * H * X - (4 : k) • (H * X) + (4 : k) • X := by
    calc X * (H * H) = (X * H) * H := (mul_assoc _ _ _).symm
      _ = (H * X - (2 : k) • X) * H := by rw [hXH]
      _ = H * (X * H) - (2 : k) • (X * H) := by rw [sub_mul, mul_assoc, Algebra.smul_mul_assoc]
      _ = H * (H * X - (2 : k) • X) - (2 : k) • (H * X - (2 : k) • X) := by rw [hXH]
      _ = H * H * X - ((2 : k) • (H * X) + (2 : k) • (H * X)) + (4 : k) • X := by
        simp only [mul_sub, ← mul_assoc, Algebra.mul_smul_comm, smul_sub, smul_smul]
        norm_num
        abel
      _ = H * H * X - (4 : k) • (H * X) + (4 : k) • X := by rw [h22]
  have hsm : (2 : k) • (H * X - (2 : k) • X) = (2 : k) • (H * X) - (4 : k) • X := by
    rw [smul_sub, smul_smul]; norm_num
  rw [sl2Casimir, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, hXH2, hXH, hsm]
  rw [show X * (Y * X) = (X * Y) * X from (mul_assoc _ _ _).symm, hXY, add_mul, smul_add]
  rw [add_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  abel

lemma sl2Casimir_comm_y {H X Y : Module.End k V} (hrel : SatisfiesSl2Relations H X Y) :
    Y * sl2Casimir H X Y = sl2Casimir H X Y * Y := by
  have hYH : Y * H = H * Y + (2 : k) • Y := by
    calc Y * H = H * Y - (H * Y - Y * H) := by abel
      _ = H * Y - (-(2 : k) • Y) := by rw [hrel.2.1]
      _ = H * Y + (2 : k) • Y := by rw [neg_smul, sub_neg_eq_add]
  have hYX : Y * X = X * Y - H := by
    calc Y * X = X * Y - (X * Y - Y * X) := by abel
      _ = X * Y - H := by rw [hrel.2.2]
  have hYH2 : Y * (H * H) = H * H * Y + (4 : k) • (H * Y) + (4 : k) • Y := by
    calc Y * (H * H) = (Y * H) * H := (mul_assoc _ _ _).symm
      _ = (H * Y + (2 : k) • Y) * H := by rw [hYH]
      _ = H * (Y * H) + (2 : k) • (Y * H) := by rw [add_mul, mul_assoc, Algebra.smul_mul_assoc]
      _ = H * (H * Y + (2 : k) • Y) + (2 : k) • (H * Y + (2 : k) • Y) := by rw [hYH]
      _ = H * H * Y + (2 : k) • (H * Y) + (2 : k) • (H * Y) + (4 : k) • Y := by
        simp only [mul_add, ← mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul]; norm_num; abel
      _ = H * H * Y + (4 : k) • (H * Y) + (4 : k) • Y := by
        have : (2 : k) • (H * Y) + (2 : k) • (H * Y) = (4 : k) • (H * Y) := by
          rw [← add_smul]; norm_num
        rw [add_assoc (H * H * Y), this]
  rw [sl2Casimir_eq_alt hrel]
  have h1 : Y * (H * H - (2 : k) • H + (4 : k) • (X * Y)) =
      H * H * Y - (2 : k) • (H * Y) + (4 : k) • (X * Y * Y) := by
    simp only [mul_add, mul_sub, Algebra.mul_smul_comm, hYH2, hYH]
    rw [show Y * (X * Y) = (Y * X) * Y from (mul_assoc _ _ _).symm, hYX, sub_mul, smul_sub]
    have hsm : (2 : k) • (H * Y + (2 : k) • Y) = (2 : k) • (H * Y) + (4 : k) • Y := by
      rw [smul_add, smul_smul]; norm_num
    rw [hsm]; abel
  have h2 : (H * H - (2 : k) • H + (4 : k) • (X * Y)) * Y =
      H * H * Y - (2 : k) • (H * Y) + (4 : k) • (X * Y * Y) := by
    simp only [add_mul, sub_mul, Algebra.smul_mul_assoc, mul_assoc]
  rw [h1, h2]

/-- A submodule `U ≤ V` is invariant under `(H, X, Y)`. -/
def IsSl2Invariant (H X Y : Module.End k V) (U : Submodule k V) : Prop :=
  U.map H ≤ U ∧ U.map X ≤ U ∧ U.map Y ≤ U

/-- Restrict a triple satisfying `SatisfiesSl2Relations` to an invariant submodule `U`. -/
lemma satisfiesSl2Relations_restrict {H X Y : Module.End k V} {U : Submodule k V}
    (hrel : SatisfiesSl2Relations H X Y) (hU : IsSl2Invariant H X Y U) :
    SatisfiesSl2Relations
      (H.restrict fun x hx => hU.1 ⟨x, hx, rfl⟩)
      (X.restrict fun x hx => hU.2.1 ⟨x, hx, rfl⟩)
      (Y.restrict fun x hx => hU.2.2 ⟨x, hx, rfl⟩) := by
  refine ⟨LinearMap.ext fun x => Subtype.ext ?_,
          LinearMap.ext fun x => Subtype.ext ?_,
          LinearMap.ext fun x => Subtype.ext ?_⟩
  · exact congrArg (fun f : Module.End k V => f x.1) hrel.1
  · exact congrArg (fun f : Module.End k V => f x.1) hrel.2.1
  · exact congrArg (fun f : Module.End k V => f x.1) hrel.2.2

/-- Induce a triple satisfying `SatisfiesSl2Relations` on the quotient `V ⧸ U`. -/
lemma satisfiesSl2Relations_mapQ {H X Y : Module.End k V} {U : Submodule k V}
    (hrel : SatisfiesSl2Relations H X Y) (hU : IsSl2Invariant H X Y U) :
    SatisfiesSl2Relations
      (Submodule.mapQ U U H (by intro x hx; exact hU.1 ⟨x, hx, rfl⟩))
      (Submodule.mapQ U U X (by intro x hx; exact hU.2.1 ⟨x, hx, rfl⟩))
      (Submodule.mapQ U U Y (by intro x hx; exact hU.2.2 ⟨x, hx, rfl⟩)) := by
  refine ⟨LinearMap.ext fun q => ?_, LinearMap.ext fun q => ?_, LinearMap.ext fun q => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
    have h := congrArg (fun f : Module.End k V => U.mkQ (f x)) hrel.1
    simpa [Submodule.mapQ_apply, map_sub, map_smul] using h
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
    have h := congrArg (fun f : Module.End k V => U.mkQ (f x)) hrel.2.1
    simpa [Submodule.mapQ_apply, map_sub, map_smul] using h
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
    have h := congrArg (fun f : Module.End k V => U.mkQ (f x)) hrel.2.2
    simpa [Submodule.mapQ_apply, map_sub] using h

/-- Over an algebraically closed field of characteristic `0`, every nonzero finite-dimensional
`𝔰𝔩₂`-representation contains a nonzero irreducible cyclic highest-weight submodule `S` of
some dimension `d ≥ 1` on which the Casimir operator acts as `((d - 1) * (d + 1) : k) • id`. -/
private theorem exists_sl2_highest_weight_submodule {K W : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Nontrivial W]
    {H X Y : Module.End K W} (hrel : SatisfiesSl2Relations H X Y) :
    ∃ (d : ℕ) (v : W),
      0 < d ∧ v ≠ 0 ∧ X v = 0 ∧
      H v = ((d - 1 : ℕ) : K) • v ∧
      (Y ^ d) v = 0 ∧
      LinearIndependent K (fun r : Fin d => (Y ^ (r : ℕ)) v) ∧
      IsSl2Invariant H X Y (Submodule.span K (Set.range fun r : Fin d => (Y ^ (r : ℕ)) v)) ∧
      (∀ T : Submodule K W, T ≤ Submodule.span K (Set.range fun r : Fin d => (Y ^ (r : ℕ)) v) →
        IsSl2Invariant H X Y T → T = ⊥ ∨
        T = Submodule.span K (Set.range fun r : Fin d => (Y ^ (r : ℕ)) v)) ∧
      (∀ x ∈ Submodule.span K (Set.range fun r : Fin d => (Y ^ (r : ℕ)) v),
        sl2Casimir H X Y x = (((d - 1) * (d + 1) : ℕ) : K) • x) := by
  classical
  -- Step 1: H has an eigenvalue since K is algebraically closed and W is nontrivial.
  have hdeg : 0 < H.charpoly.natDegree := by
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_pos
  obtain ⟨μ0, hμ0⟩ := IsAlgClosed.exists_root H.charpoly (by
    intro h0; have : H.charpoly.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega)
  have heig0 : Module.End.HasEigenvalue H μ0 :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly H μ0).mpr hμ0
  obtain ⟨w0, hw0_mem, hw0_ne⟩ := heig0.exists_hasEigenvector
  have hw0_eig : H w0 = μ0 • w0 := (Module.End.mem_eigenspace_iff.mp hw0_mem)
  -- Step 2: Apply X^r to find a highest-weight vector v with X v = 0.
  have hX_eig : ∀ r : ℕ, H ((X ^ r) w0) = (μ0 + 2 * (r : K)) • (X ^ r) w0 := fun r => by
    have h := congrArg (fun f : Module.End K W => f w0) (satisfiesSl2Relations_comm_h_pow_x hrel r)
    change H ((X ^ r) w0) - (X ^ r) (H w0) = (2 * (r : K)) • (X ^ r) w0 at h
    rw [hw0_eig, map_smul] at h
    rw [add_smul]
    calc H ((X ^ r) w0) = (H ((X ^ r) w0) - μ0 • (X ^ r) w0) + μ0 • (X ^ r) w0 := by abel
      _ = (2 * (r : K)) • (X ^ r) w0 + μ0 • (X ^ r) w0 := by rw [h]
      _ = μ0 • (X ^ r) w0 + (2 * (r : K)) • (X ^ r) w0 := by abel
  have hX_nilp_w0 : ∃ r : ℕ, (X ^ r) w0 = 0 := by
    by_contra hall; push Not at hall
    have hli : LinearIndependent K (fun r : Fin (Module.finrank K W + 1) => (X ^ (r : ℕ)) w0) := by
      have hinj : Function.Injective (fun r : Fin (Module.finrank K W + 1) => μ0 + 2 * ((r : ℕ) : K)) := by
        intro a b hab
        have h1 : (2 : K) * ((a : ℕ) : K) = (2 : K) * ((b : ℕ) : K) := add_left_cancel hab
        have h2 : ((a : ℕ) : K) = ((b : ℕ) : K) := mul_left_cancel₀ (two_ne_zero (α := K)) h1
        exact Fin.ext (Nat.cast_injective h2)
      have hind : iSupIndep (fun r : Fin (Module.finrank K W + 1) =>
          Module.End.eigenspace H (μ0 + 2 * ((r : ℕ) : K))) :=
        (Module.End.eigenspaces_iSupIndep H).comp hinj
      exact hind.linearIndependent
        (fun r : Fin (Module.finrank K W + 1) => Module.End.eigenspace H (μ0 + 2 * ((r : ℕ) : K)))
        (fun r => Module.End.mem_eigenspace_iff.mpr (hX_eig r))
        (fun r => hall r)
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle; omega
  let r0 := Nat.find hX_nilp_w0
  have hr0_spec : (X ^ r0) w0 = 0 := Nat.find_spec hX_nilp_w0
  have hr0_pos : 0 < r0 := by
    by_contra h0; have : r0 = 0 := by omega
    rw [this, pow_zero] at hr0_spec; exact hw0_ne hr0_spec
  let v : W := (X ^ (r0 - 1)) w0
  let μ : K := μ0 + 2 * ((r0 - 1 : ℕ) : K)
  have hv_ne : v ≠ 0 := Nat.find_min hX_nilp_w0 (by omega : r0 - 1 < r0)
  have hXv : X v = 0 := by
    change X ((X ^ (r0 - 1)) w0) = 0
    rw [← Module.End.mul_apply, ← pow_succ', show r0 - 1 + 1 = r0 by omega, hr0_spec]
  have hHv : H v = μ • v := hX_eig (r0 - 1)
  -- Step 3: Apply Y^r to find smallest d ≥ 1 with Y^d v = 0.
  have hY_eig : ∀ r : ℕ, H ((Y ^ r) v) = (μ - 2 * (r : K)) • (Y ^ r) v := fun r => by
    have h := congrArg (fun f : Module.End K W => f v) (satisfiesSl2Relations_comm_h_pow_y hrel r)
    change H ((Y ^ r) v) - (Y ^ r) (H v) = -((2 * (r : K)) • (Y ^ r) v) at h
    rw [hHv, map_smul] at h
    rw [sub_smul]
    calc H ((Y ^ r) v) = (H ((Y ^ r) v) - μ • (Y ^ r) v) + μ • (Y ^ r) v := by abel
      _ = -((2 * (r : K)) • (Y ^ r) v) + μ • (Y ^ r) v := by rw [h]
      _ = μ • (Y ^ r) v - (2 * (r : K)) • (Y ^ r) v := by abel
  have hY_nilp_v : ∃ r : ℕ, (Y ^ r) v = 0 := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun r : Fin (Module.finrank K W + 1) => μ - 2 * ((r : ℕ) : K)) := by
      intro a b hab
      have h1 : (2 : K) * ((a : ℕ) : K) = (2 : K) * ((b : ℕ) : K) := by linear_combination -hab
      have h2 : ((a : ℕ) : K) = ((b : ℕ) : K) := mul_left_cancel₀ (two_ne_zero (α := K)) h1
      exact Fin.ext (Nat.cast_injective h2)
    have hind : iSupIndep (fun r : Fin (Module.finrank K W + 1) =>
        Module.End.eigenspace H (μ - 2 * ((r : ℕ) : K))) :=
      (Module.End.eigenspaces_iSupIndep H).comp hinj
    have hli := hind.linearIndependent
      (fun r : Fin (Module.finrank K W + 1) => Module.End.eigenspace H (μ - 2 * ((r : ℕ) : K)))
      (fun r => Module.End.mem_eigenspace_iff.mpr (hY_eig r))
      (fun r => hall r)
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle; omega
  let d := Nat.find hY_nilp_v
  have hd_spec : (Y ^ d) v = 0 := Nat.find_spec hY_nilp_v
  have hd_pos : 0 < d := by
    by_contra h0; have : d = 0 := by omega
    rw [this, pow_zero] at hd_spec; exact hv_ne hd_spec
  have hprev_ne : (Y ^ (d - 1)) v ≠ 0 := Nat.find_min hY_nilp_v (by omega : d - 1 < d)
  -- Step 4: Deduce μ = d - 1 from [X, Y^d] v = 0.
  have hX_pow_Y : ∀ r : ℕ,
      X ((Y ^ (r + 1)) v) = (((r + 1 : ℕ) : K) * (μ - (r : K))) • (Y ^ r) v := fun r => by
    have h := congrArg (fun f : Module.End K W => f v) (satisfiesSl2Relations_comm_x_pow_y hrel r)
    change X ((Y ^ (r + 1)) v) - (Y ^ (r + 1)) (X v) =
      ((r + 1 : ℕ) : K) • (Y ^ r) (H v - (r : K) • v) at h
    rw [hXv, map_zero, sub_zero, hHv, ← sub_smul, map_smul, smul_smul] at h
    exact h
  have hμ_eq : μ = ((d - 1 : ℕ) : K) := by
    have h0 := hX_pow_Y (d - 1)
    rw [show d - 1 + 1 = d by omega, hd_spec, map_zero] at h0
    have hmul0 : ((d : K) * (μ - ((d - 1 : ℕ) : K))) = 0 :=
      (smul_eq_zero.mp h0.symm).resolve_right hprev_ne
    have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hd_ne)
  -- Step 5: Linear independence, invariance, irreducibility, Casimir scalar.
  let S : Submodule K W := Submodule.span K (Set.range fun r : Fin d => (Y ^ (r : ℕ)) v)
  have hlin : LinearIndependent K (fun r : Fin d => (Y ^ (r : ℕ)) v) := by
    have hinj : Function.Injective (fun r : Fin d => μ - 2 * ((r : ℕ) : K)) := by
      intro a b hab
      have h1 : (2 : K) * ((a : ℕ) : K) = (2 : K) * ((b : ℕ) : K) := by linear_combination -hab
      exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ (two_ne_zero (α := K)) h1))
    have hind : iSupIndep (fun r : Fin d =>
        Module.End.eigenspace H (μ - 2 * ((r : ℕ) : K))) :=
      (Module.End.eigenspaces_iSupIndep H).comp hinj
    exact hind.linearIndependent
      (fun r : Fin d => Module.End.eigenspace H (μ - 2 * ((r : ℕ) : K)))
      (fun r => Module.End.mem_eigenspace_iff.mpr (hY_eig r))
      (fun r => Nat.find_min hY_nilp_v r.isLt)
  have hS_inv : IsSl2Invariant H X Y S := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨r, rfl⟩; rw [hY_eig r]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    · rintro _ ⟨x, hx, rfl⟩
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨r, rfl⟩
        dsimp only []
        cases hr : (r : ℕ) with
        | zero => simp [hXv]
        | succ r' =>
          rw [hX_pow_Y r']
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨r', by omega⟩, rfl⟩)
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    · rintro _ ⟨x, hx, rfl⟩
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨r, rfl⟩
        rw [← Module.End.mul_apply, ← pow_succ']
        by_cases hlt : (r : ℕ) + 1 < d
        · exact Submodule.subset_span ⟨⟨(r : ℕ) + 1, hlt⟩, rfl⟩
        · have heq : (r : ℕ) + 1 = d := by omega
          rw [heq, hd_spec]; exact Submodule.zero_mem _
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hS_irred : ∀ T : Submodule K W, T ≤ S → IsSl2Invariant H X Y T → T = ⊥ ∨ T = S := by
    intro T hTS hTinv
    by_cases hbot : T = ⊥
    · exact Or.inl hbot
    · right; refine le_antisymm hTS ?_
      -- Pick a nonzero element t ∈ T with minimal number of nonzero basis coordinates.
      let b : Module.Basis (Fin d) K S := Module.Basis.span hlin
      have hval : ∀ r : Fin d, (b r : W) = (Y ^ (r : ℕ)) v := fun r =>
        congrArg Subtype.val (Module.Basis.span_apply hlin r)
      have hsupp_ne : ∃ t : T, (t : W) ≠ 0 := by
        obtain ⟨t, ht, htn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        exact ⟨⟨t, ht⟩, htn⟩
      have hex_card : ∃ n : ℕ, ∃ t : T, (t : W) ≠ 0 ∧ (b.repr ⟨t.1, hTS t.2⟩).support.card = n := by
        obtain ⟨t, htn⟩ := hsupp_ne
        exact ⟨_, t, htn, rfl⟩
      let m := Nat.find hex_card
      obtain ⟨t, htn, hcard⟩ := Nat.find_spec hex_card
      let ft := b.repr ⟨t.1, hTS t.2⟩
      have hcard_one : ft.support.card = 1 := by
        by_contra hne1
        have hgt : 1 < ft.support.card := by
          have hpos : 0 < ft.support.card :=
            Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr fun h0 =>
              htn (congrArg Subtype.val (b.repr.injective (h0.trans (map_zero b.repr).symm))))
          omega
        obtain ⟨r1, hr1, r2, hr2, hr12⟩ := Finset.one_lt_card.mp hgt
        let lam1 : K := μ - 2 * ((r1 : ℕ) : K)
        let t' : T := ⟨H t.1 - lam1 • t.1, T.sub_mem (hTinv.1 ⟨t.1, t.2, rfl⟩) (T.smul_mem lam1 t.2)⟩
        have hrepr_t' : ∀ r : Fin d, b.repr ⟨t'.1, hTS t'.2⟩ r =
            ((μ - 2 * ((r : ℕ) : K)) - lam1) * ft r := fun r => by
          have ht_eq : t.1 = ∑ j : Fin d, ft j • (Y ^ (j : ℕ)) v := by
            have hsr := congrArg Subtype.val (b.sum_repr ⟨t.1, hTS t.2⟩)
            rw [AddSubmonoidClass.coe_finsetSum] at hsr
            simpa [ft, hval] using hsr.symm
          have ht'_eq : (⟨t'.1, hTS t'.2⟩ : S) =
              ∑ j : Fin d, (((μ - 2 * ((j : ℕ) : K)) - lam1) * ft j) • b j := by
            apply Subtype.ext
            simp only [t', ht_eq, map_sum, map_smul, Finset.smul_sum, smul_smul,
              AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hval, ← Finset.sum_sub_distrib,
              hY_eig]
            congr 1; ext j; rw [← sub_smul]; congr 1; ring
          rw [ht'_eq, map_sum]
          simp [Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.single_apply]
        have ht'_ne : (t' : W) ≠ 0 := by
          intro h0
          have := hrepr_t' r2
          rw [show (⟨t'.1, hTS t'.2⟩ : S) = 0 from Subtype.ext h0, map_zero,
              Finsupp.zero_apply] at this
          have hcoeff_ne : (μ - 2 * ((r2 : ℕ) : K)) - lam1 ≠ 0 := by
            dsimp only [lam1]
            intro hzero
            have : (2 : K) * ((r1 : ℕ) : K) = (2 : K) * ((r2 : ℕ) : K) := by
              linear_combination hzero
            exact hr12 (Fin.ext (Nat.cast_injective
              (mul_left_cancel₀ (two_ne_zero (α := K)) this)))
          exact Finsupp.mem_support_iff.mp hr2
            ((mul_eq_zero.mp this.symm).resolve_left hcoeff_ne)
        have hsub : (b.repr ⟨t'.1, hTS t'.2⟩).support ⊂ ft.support := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr => ?_, fun heq => ?_⟩
          · rw [Finsupp.mem_support_iff] at hr ⊢
            intro hfr; apply hr; rw [hrepr_t' r, hfr, mul_zero]
          · have hmem : r1 ∈ (b.repr ⟨t'.1, hTS t'.2⟩).support := heq ▸ hr1
            rw [Finsupp.mem_support_iff, hrepr_t' r1] at hmem
            exact hmem (by dsimp only [lam1]; ring)
        have hlt_card : (b.repr ⟨t'.1, hTS t'.2⟩).support.card < m := by
          change _ < Nat.find hex_card; rw [← hcard]; exact Finset.card_lt_card hsub
        exact Nat.find_min hex_card hlt_card ⟨t', ht'_ne, rfl⟩
      -- So T contains some basis vector (Y^r) v!
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard_one
      have hfr_ne : ft r ≠ 0 := Finsupp.mem_support_iff.mp (hr ▸ Finset.mem_singleton_self r)
      have ht_eq : t.1 = ft r • (Y ^ (r : ℕ)) v := by
        have := congrArg Subtype.val (b.sum_repr ⟨t.1, hTS t.2⟩)
        rw [← this]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hval]
        rw [Finset.sum_eq_single r]
        · intro j _ hj
          have h0 : ft j = 0 := by
            by_contra hne
            have : j ∈ ft.support := Finsupp.mem_support_iff.mpr hne
            rw [hr, Finset.mem_singleton] at this; exact hj this
          rw [show (b.repr ⟨t.1, hTS t.2⟩) j = 0 from h0, zero_smul]
        · simp
      have hYr_mem : (Y ^ (r : ℕ)) v ∈ T := by
        have := T.smul_mem (ft r)⁻¹ t.2
        rwa [ht_eq, smul_smul, inv_mul_cancel₀ hfr_ne, one_smul] at this
      -- Apply X^r to recover v ∈ T!
      have hX_mem : ∀ j : ℕ, j ≤ (r : ℕ) → (Y ^ ((r : ℕ) - j)) v ∈ T := by
        intro j; induction j with
        | zero => intro _; simpa using hYr_mem
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hXm := hTinv.2.1 ⟨_, hprev, rfl⟩
          have hidx : (r : ℕ) - j = ((r : ℕ) - (j + 1)) + 1 := by omega
          rw [hidx, hX_pow_Y, hμ_eq] at hXm
          have hcoeff_ne : ((((r : ℕ) - (j + 1)) + 1 : ℕ) : K) *
              (((d - 1 : ℕ) : K) - (((r : ℕ) - (j + 1) : ℕ) : K)) ≠ 0 := by
            apply mul_ne_zero
            · exact Nat.cast_ne_zero.mpr (by omega)
            · intro h0
              have := Nat.cast_injective (sub_eq_zero.mp h0)
              have := r.isLt; omega
          have := T.smul_mem ((((r : ℕ) - (j + 1) + 1 : ℕ) : K) * (((d - 1 : ℕ) : K) - (((r : ℕ) - (j + 1) : ℕ) : K)))⁻¹ hXm
          rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at this
      have hv_mem : v ∈ T := by simpa using hX_mem (r : ℕ) le_rfl
      -- Apply Y^j to recover all basis vectors of S.
      have hYj_mem : ∀ j : ℕ, (Y ^ j) v ∈ T := fun j => by
        induction j with
        | zero => simpa using hv_mem
        | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hTinv.2.2 ⟨_, ih, rfl⟩
      exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hYj_mem j)
  have hC_scalar : ∀ x ∈ S, sl2Casimir H X Y x = (((d - 1) * (d + 1) : ℕ) : K) • x := by
    have hCv : sl2Casimir H X Y v = (((d - 1) * (d + 1) : ℕ) : K) • v := by
      change H (H v) + (2 : K) • H v + (4 : K) • Y (X v) = _
      rw [hXv, map_zero, smul_zero, add_zero, hHv, map_smul, hHv, smul_smul, smul_smul, hμ_eq,
          ← add_smul]
      congr 1; push_cast [show 1 ≤ d by omega]; ring
    have hCY : ∀ r : ℕ, sl2Casimir H X Y ((Y ^ r) v) =
        (((d - 1) * (d + 1) : ℕ) : K) • (Y ^ r) v := fun r => by
      induction r with
      | zero => simpa using hCv
      | succ r ih =>
        rw [pow_succ', Module.End.mul_apply,
            show sl2Casimir H X Y (Y ((Y ^ r) v)) = Y (sl2Casimir H X Y ((Y ^ r) v)) from
              congrArg (fun f : Module.End K W => f ((Y ^ r) v)) (sl2Casimir_comm_y hrel).symm,
            ih, map_smul]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨r, rfl⟩; exact hCY r
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, smul_add]
    | smul c _ _ ha => rw [map_smul, ha, smul_comm]
  exact ⟨d, v, hd_pos, hv_ne, hXv, hμ_eq ▸ hHv, hd_spec, hlin, hS_inv, hS_irred, hC_scalar⟩

/-- A representation of dimension `1` is necessarily trivial for any `𝔰𝔩₂`-triple. -/
private lemma sl2_eq_zero_of_finrank_eq_one {K W : Type*} [Field K] [CharZero K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {H X Y : Module.End K W} (hrel : SatisfiesSl2Relations H X Y)
    (h1 : Module.finrank K W = 1) : H = 0 ∧ X = 0 ∧ Y = 0 := by
  have hcomm : ∀ A B : Module.End K W, A * B = B * A := by
    let b := Module.finBasisOfFinrankEq K W h1
    intro A B; apply b.ext; intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hA : A (b 0) = (b.repr (A (b 0)) 0) • b 0 := by
      have := b.sum_repr (A (b 0)); simpa [Fin.sum_univ_one] using this.symm
    have hB : B (b 0) = (b.repr (B (b 0)) 0) • b 0 := by
      have := b.sum_repr (B (b 0)); simpa [Fin.sum_univ_one] using this.symm
    change A (B (b 0)) = B (A (b 0))
    let cA := b.repr (A (b 0)) 0
    let cB := b.repr (B (b 0)) 0
    have hA' : A (b 0) = cA • b 0 := hA
    have hB' : B (b 0) = cB • b 0 := hB
    rw [hB', map_smul, hA', map_smul, hB', smul_smul, smul_smul, mul_comm]
  have hH : H = 0 := by rw [← hrel.2.2, hcomm X Y, sub_self]
  have hX : X = 0 := by
    have h := hrel.1; rw [hcomm H X, sub_self] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (two_ne_zero (α := K))
  have hY : Y = 0 := by
    have h := hrel.2.1; rw [hcomm H Y, sub_self] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (two_ne_zero (α := K)))
  exact ⟨hH, hX, hY⟩

/-- Weyl's theorem step 1: every codimension-`1` invariant submodule admits an invariant
complement over an algebraically closed field of characteristic `0`. -/
private theorem exists_sl2_complement_of_codim_one {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] :
    ∀ n : ℕ, ∀ {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      {H X Y : Module.End K W}, SatisfiesSl2Relations H X Y →
      ∀ (U : Submodule K W), IsSl2Invariant H X Y U →
      Module.finrank K U = n → Module.finrank K W = n + 1 →
      ∃ L : Submodule K W, IsSl2Invariant H X Y L ∧ IsCompl U L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ H X Y hrel U hU hfin hcod
    by_cases hn0 : n = 0
    · have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp (hfin.trans hn0)
      exact ⟨⊤, ⟨by simp, by simp, by simp⟩, hUbot ▸ isCompl_bot_top⟩
    · have : Nontrivial U := Module.finrank_pos_iff.mp (by rw [hfin]; omega)
      let HU := H.restrict fun x hx => hU.1 ⟨x, hx, rfl⟩
      let XU := X.restrict fun x hx => hU.2.1 ⟨x, hx, rfl⟩
      let YU := Y.restrict fun x hx => hU.2.2 ⟨x, hx, rfl⟩
      have hrelU := satisfiesSl2Relations_restrict hrel hU
      -- Quotient W ⧸ U has dimension 1, so H, X, Y act as 0 on W ⧸ U.
      have hQ1 : Module.finrank K (W ⧸ U) = 1 := by
        have := Submodule.finrank_quotient_add_finrank U; omega
      let HQ := Submodule.mapQ U U H (by intro x hx; exact hU.1 ⟨x, hx, rfl⟩)
      let XQ := Submodule.mapQ U U X (by intro x hx; exact hU.2.1 ⟨x, hx, rfl⟩)
      let YQ := Submodule.mapQ U U Y (by intro x hx; exact hU.2.2 ⟨x, hx, rfl⟩)
      obtain ⟨hHQ, hXQ, hYQ⟩ := sl2_eq_zero_of_finrank_eq_one (satisfiesSl2Relations_mapQ hrel hU) hQ1
      have hH_into : ∀ w : W, H w ∈ U := fun w => by
        rw [← Submodule.ker_mkQ U, LinearMap.mem_ker]
        exact congrArg (fun f : Module.End K (W ⧸ U) => f (U.mkQ w)) hHQ
      have hX_into : ∀ w : W, X w ∈ U := fun w => by
        rw [← Submodule.ker_mkQ U, LinearMap.mem_ker]
        exact congrArg (fun f : Module.End K (W ⧸ U) => f (U.mkQ w)) hXQ
      have hY_into : ∀ w : W, Y w ∈ U := fun w => by
        rw [← Submodule.ker_mkQ U, LinearMap.mem_ker]
        exact congrArg (fun f : Module.End K (W ⧸ U) => f (U.mkQ w)) hYQ
      -- Pick an irreducible cyclic submodule S ≤ U.
      obtain ⟨d, v, hd_pos, _, _, _, _, hlin, hS_invU, hS_irredU, hC_scalar⟩ :=
        exists_sl2_highest_weight_submodule hrelU
      let SU : Submodule K U := Submodule.span K (Set.range fun r : Fin d => (YU ^ (r : ℕ)) v)
      have hfinSU : Module.finrank K SU = d := by rw [finrank_span_eq_card hlin, Fintype.card_fin]
      by_cases hSU_top : SU = ⊤
      · -- U is irreducible!
        by_cases hd1 : d = 1
        · -- U is trivial 1D, so H, X, Y kill all of W!
          have hU1 : Module.finrank K U = 1 := by
            have := hfinSU.trans hd1
            rwa [hSU_top, finrank_top] at this
          obtain ⟨hHU, hXU, hYU⟩ := sl2_eq_zero_of_finrank_eq_one hrelU hU1
          have hH0 : H = 0 := LinearMap.ext fun w => by
            have hXY : X (Y w) = 0 :=
              congrArg Subtype.val (congrArg (fun f : Module.End K U => f ⟨Y w, hY_into w⟩) hXU)
            have hYX : Y (X w) = 0 :=
              congrArg Subtype.val (congrArg (fun f : Module.End K U => f ⟨X w, hX_into w⟩) hYU)
            have h := congrArg (fun f : Module.End K W => f w) hrel.2.2
            change X (Y w) - Y (X w) = H w at h
            rw [hXY, hYX, sub_self] at h; exact h.symm
          have hX0 : X = 0 := LinearMap.ext fun w => by
            have h := congrArg (fun f : Module.End K W => f w) hrel.1
            rw [hH0] at h; simp only [zero_mul, mul_zero, sub_self] at h
            exact (smul_eq_zero.mp h.symm).resolve_left (two_ne_zero (α := K))
          have hY0 : Y = 0 := LinearMap.ext fun w => by
            have h := congrArg (fun f : Module.End K W => f w) hrel.2.1
            rw [hH0] at h; simp only [zero_mul, mul_zero, sub_self] at h
            exact (smul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (two_ne_zero (α := K)))
          obtain ⟨L, hcompl⟩ := Submodule.exists_isCompl U
          exact ⟨L, ⟨by simp [hH0], by simp [hX0], by simp [hY0]⟩, hcompl⟩
        · -- U is irreducible of dim d ≥ 2: Casimir acts as nonzero scalar on U and maps W → U!
          let C := sl2Casimir H X Y
          let c : K := (((d - 1) * (d + 1) : ℕ) : K)
          have hc_ne : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
          have hC_into : ∀ w : W, C w ∈ U := fun w =>
            U.add_mem (U.add_mem (hH_into (H w)) (U.smul_mem 2 (hH_into w)))
              (U.smul_mem 4 (hY_into (X w)))
          have hC_U : ∀ u ∈ U, C u = c • u := fun u hu => by
            have hmem : (⟨u, hu⟩ : U) ∈ SU := hSU_top ▸ trivial
            have h := congrArg Subtype.val (hC_scalar ⟨u, hu⟩ hmem)
            have hCU_val : ∀ x : U, (sl2Casimir HU XU YU x : W) = C x.1 := fun _ => rfl
            rw [hCU_val] at h; exact h
          let L : Submodule K W := LinearMap.ker C
          have hL_inv : IsSl2Invariant H X Y L := by
            refine ⟨?_, ?_, ?_⟩
            · rintro _ ⟨w, hw, rfl⟩
              show C (H w) = 0
              rw [show C (H w) = H (C w) from
                congrArg (fun f : Module.End K W => f w) (sl2Casimir_comm_h hrel).symm,
                LinearMap.mem_ker.mp hw, map_zero]
            · rintro _ ⟨w, hw, rfl⟩
              show C (X w) = 0
              rw [show C (X w) = X (C w) from
                congrArg (fun f : Module.End K W => f w) (sl2Casimir_comm_x hrel).symm,
                LinearMap.mem_ker.mp hw, map_zero]
            · rintro _ ⟨w, hw, rfl⟩
              show C (Y w) = 0
              rw [show C (Y w) = Y (C w) from
                congrArg (fun f : Module.End K W => f w) (sl2Casimir_comm_y hrel).symm,
                LinearMap.mem_ker.mp hw, map_zero]
          have hcompl : IsCompl U L := by
            constructor
            · rw [disjoint_iff]; refine eq_bot_iff.mpr fun w ⟨hwU, hwL⟩ => ?_
              have h0 : C w = 0 := hwL
              rw [hC_U w hwU] at h0
              exact (Submodule.mem_bot K).mpr ((smul_eq_zero.mp h0).resolve_left hc_ne)
            · rw [codisjoint_iff]; refine eq_top_iff.mpr fun w _ => ?_
              rw [Submodule.mem_sup]
              refine ⟨c⁻¹ • C w, U.smul_mem c⁻¹ (hC_into w), w - c⁻¹ • C w, ?_, by abel⟩
              show C (w - c⁻¹ • C w) = 0
              rw [map_sub, map_smul, hC_U (C w) (hC_into w), smul_smul,
                  inv_mul_cancel₀ hc_ne, one_smul, sub_self]
          exact ⟨L, hL_inv, hcompl⟩
      · -- U is reducible: split via W ⧸ S then pull back!
        let S : Submodule K W := SU.map U.subtype
        have hS_le : S ≤ U := Submodule.map_subtype_le U SU
        have hS_inv : IsSl2Invariant H X Y S := by
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨HU x, hS_invU.1 ⟨x, hx, rfl⟩, rfl⟩
          · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨XU x, hS_invU.2.1 ⟨x, hx, rfl⟩, rfl⟩
          · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨YU x, hS_invU.2.2 ⟨x, hx, rfl⟩, rfl⟩
        have hfinS_eq : Module.finrank K S = d := by
          have := (Submodule.equivMapOfInjective U.subtype Subtype.val_injective SU).finrank_eq
          rw [← this, hfinSU]
        have hS_lt_U : Module.finrank K S < n := by
          rw [← hfin]
          by_contra hge
          have heq := Submodule.eq_of_le_of_finrank_eq hS_le (le_antisymm (Submodule.finrank_mono hS_le) (by omega))
          apply hSU_top; refine eq_top_iff.mpr fun x _ => ?_
          have hxS : (x : W) ∈ S := heq.symm ▸ x.2
          rcases hxS with ⟨y, hy, hyx⟩
          have : y = x := Subtype.ext hyx; exact this ▸ hy
        let US : Submodule K (W ⧸ S) := U.map S.mkQ
        have hUS_inv : IsSl2Invariant
            (Submodule.mapQ S S H (by intro x hx; exact hS_inv.1 ⟨x, hx, rfl⟩))
            (Submodule.mapQ S S X (by intro x hx; exact hS_inv.2.1 ⟨x, hx, rfl⟩))
            (Submodule.mapQ S S Y (by intro x hx; exact hS_inv.2.2 ⟨x, hx, rfl⟩)) US := by
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨H x, hU.1 ⟨x, hx, rfl⟩, rfl⟩
          · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨X x, hU.2.1 ⟨x, hx, rfl⟩, rfl⟩
          · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨Y x, hU.2.2 ⟨x, hx, rfl⟩, rfl⟩
        have hfinUS : Module.finrank K US = n - d := by
          have h1 := LinearMap.finrank_range_add_finrank_ker (S.mkQ.comp U.subtype)
          have hker : LinearMap.ker (S.mkQ.comp U.subtype) = SU := by
            ext x; simp [S, LinearMap.mem_ker]
          have hrange : LinearMap.range (S.mkQ.comp U.subtype) = US := by
            ext q; simp [US]
          rw [hker, hrange, hfinSU, hfin] at h1; omega
        have hfinWS : Module.finrank K (W ⧸ S) = (n - d) + 1 := by
          have := Submodule.finrank_quotient_add_finrank S; rw [hfinS_eq, hcod] at this; omega
        obtain ⟨Q', hQ'_inv, hQ'_compl⟩ :=
          ih (n - d) (by omega) (satisfiesSl2Relations_mapQ hrel hS_inv) US hUS_inv hfinUS hfinWS
        let M : Submodule K W := Q'.comap S.mkQ
        have hM_inv : IsSl2Invariant H X Y M := by
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨x, hx, rfl⟩; exact hQ'_inv.1 ⟨S.mkQ x, hx, rfl⟩
          · rintro _ ⟨x, hx, rfl⟩; exact hQ'_inv.2.1 ⟨S.mkQ x, hx, rfl⟩
          · rintro _ ⟨x, hx, rfl⟩; exact hQ'_inv.2.2 ⟨S.mkQ x, hx, rfl⟩
        have hSM : S ≤ M := fun x hx => by
          show S.mkQ x ∈ Q'; rw [show S.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hx]
          exact Q'.zero_mem
        have hfinQ' : Module.finrank K Q' = 1 := by
          have := Submodule.finrank_sup_add_finrank_inf_eq US Q'
          rw [hQ'_compl.codisjoint.eq_top, hQ'_compl.disjoint.eq_bot, finrank_top, finrank_bot,
              add_zero, hfinUS, hfinWS] at this; omega
        have hfinM : Module.finrank K M = d + 1 := by
          have h1 := LinearMap.finrank_range_add_finrank_ker (S.mkQ.comp M.subtype)
          have hker : LinearMap.ker (S.mkQ.comp M.subtype) = S.comap M.subtype := by
            ext x; simp [LinearMap.mem_ker]
          have hrange : LinearMap.range (S.mkQ.comp M.subtype) = Q' := by
            ext q; obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective S q
            simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, M]
            exact ⟨fun ⟨⟨y, hy⟩, hyw⟩ => by rw [← hyw]; exact hy, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
          have hker_eq : Module.finrank K (S.comap M.subtype) = d := by
            have hmap_eq : (S.comap M.subtype).map M.subtype = S := by
              ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
              exact ⟨fun ⟨⟨_, _⟩, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨⟨x, hSM hx⟩, hx, rfl⟩⟩
            exact (Submodule.equivMapOfInjective M.subtype Subtype.val_injective
              (S.comap M.subtype)).finrank_eq.trans (by rw [hmap_eq, hfinS_eq])
          rw [hrange, hker, hker_eq, hfinQ'] at h1; omega
        let SM : Submodule K M := S.comap M.subtype
        have hSM_inv : IsSl2Invariant
            (H.restrict fun x hx => hM_inv.1 ⟨x, hx, rfl⟩)
            (X.restrict fun x hx => hM_inv.2.1 ⟨x, hx, rfl⟩)
            (Y.restrict fun x hx => hM_inv.2.2 ⟨x, hx, rfl⟩) SM := by
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨x, hx, rfl⟩; exact hS_inv.1 ⟨x.1, hx, rfl⟩
          · rintro _ ⟨x, hx, rfl⟩; exact hS_inv.2.1 ⟨x.1, hx, rfl⟩
          · rintro _ ⟨x, hx, rfl⟩; exact hS_inv.2.2 ⟨x.1, hx, rfl⟩
        have hfinSM : Module.finrank K SM = d := by
          have hmap_eq : SM.map M.subtype = S := by
            ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, SM]
            exact ⟨fun ⟨⟨_, _⟩, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨⟨x, hSM hx⟩, hx, rfl⟩⟩
          exact (Submodule.equivMapOfInjective M.subtype Subtype.val_injective
            SM).finrank_eq.trans (by rw [hmap_eq, hfinS_eq])
        obtain ⟨LM, hLM_inv, hLM_compl⟩ :=
          ih d (by omega) (satisfiesSl2Relations_restrict hrel hM_inv) SM hSM_inv hfinSM hfinM
        let L : Submodule K W := LM.map M.subtype
        have hL_inv : IsSl2Invariant H X Y L := by
          refine ⟨?_, ?_, ?_⟩
          · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, hLM_inv.1 ⟨x, hx, rfl⟩, rfl⟩
          · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, hLM_inv.2.1 ⟨x, hx, rfl⟩, rfl⟩
          · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, hLM_inv.2.2 ⟨x, hx, rfl⟩, rfl⟩
        have hdisj : Disjoint U L := by
          rw [disjoint_iff]; refine eq_bot_iff.mpr fun w ⟨hwU, hwL⟩ => ?_
          rcases hwL with ⟨x, hxLM, rfl⟩
          have hmkQ_in : S.mkQ x.1 ∈ US ⊓ Q' := ⟨⟨x.1, hwU, rfl⟩, x.2⟩
          rw [hQ'_compl.disjoint.eq_bot, Submodule.mem_bot] at hmkQ_in
          have hxS : x ∈ SM := by
            show x.1 ∈ S; rwa [← Submodule.ker_mkQ S, LinearMap.mem_ker]
          have h0 : x ∈ SM ⊓ LM := ⟨hxS, hxLM⟩
          rw [hLM_compl.disjoint.eq_bot, Submodule.mem_bot] at h0
          exact (Submodule.mem_bot K).mpr (congrArg Subtype.val h0)
        have hfinL : Module.finrank K L = 1 := by
          have := (Submodule.equivMapOfInjective M.subtype Subtype.val_injective LM).finrank_eq
          rw [← this]
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq SM LM
          rw [hLM_compl.codisjoint.eq_top, hLM_compl.disjoint.eq_bot, finrank_top, finrank_bot,
              add_zero, hfinSM, hfinM] at hsum; omega
        have hcod_UL : U ⊔ L = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq U L
          rw [hdisj.eq_bot, finrank_bot, add_zero, hfin, hfinL] at hsum; omega
        exact ⟨L, hL_inv, hdisj, codisjoint_iff.mpr hcod_UL⟩

/-- Weyl's theorem step 2: every invariant submodule of a finite-dimensional
`𝔰𝔩₂`-representation over an algebraically closed field of characteristic `0` admits an
invariant complement. -/
private theorem exists_sl2_complement {K W : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {H X Y : Module.End K W} (hrel : SatisfiesSl2Relations H X Y)
    (U : Submodule K W) (hU : IsSl2Invariant H X Y U) :
    ∃ L : Submodule K W, IsSl2Invariant H X Y L ∧ IsCompl U L := by
  by_cases hbot : U = ⊥
  · exact ⟨⊤, ⟨by simp, by simp, by simp⟩, hbot ▸ isCompl_bot_top⟩
  by_cases htop : U = ⊤
  · exact ⟨⊥, ⟨by simp, by simp, by simp⟩, htop ▸ isCompl_top_bot⟩
  let HU := H.restrict fun x hx => hU.1 ⟨x, hx, rfl⟩
  let XU := X.restrict fun x hx => hU.2.1 ⟨x, hx, rfl⟩
  let YU := Y.restrict fun x hx => hU.2.2 ⟨x, hx, rfl⟩
  -- Submodule of linear maps φ : W →ₗ[K] U that restrict to a scalar multiple of id on U.
  let HomWU : Submodule K (W →ₗ[K] U) :=
    { carrier := {φ | ∃ c : K, ∀ u : U, φ u.1 = c • u}
      zero_mem' := ⟨0, fun u => by simp⟩
      add_mem' := by rintro _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨c₁ + c₂, fun u => by simp [h₁, h₂, add_smul]⟩
      smul_mem' := by rintro s _ ⟨c, h⟩; exact ⟨s * c, fun u => by simp [h, mul_smul]⟩ }
  -- Codimension-1 submodule of maps vanishing on U.
  let Hom0 : @Submodule K ↥HomWU _ _ _ :=
    { carrier := {φ | ∀ u : U, φ.1 u.1 = 0}
      zero_mem' := fun _ => rfl
      add_mem' := fun ha hb u => by simp [ha u, hb u]
      smul_mem' := fun c _ ha u => by simp [ha u] }
  -- Adjoint action of (A_U, A) on HomWU.
  let adMap (AU : Module.End K U) (A : Module.End K W)
      (hA : ∀ u : U, (AU u : W) = A u.1) : Module.End K HomWU :=
    { toFun := fun φ => ⟨AU.comp φ.1 - φ.1.comp A, ⟨0, fun u => by
        obtain ⟨c, hc⟩ := φ.2
        change AU (φ.1 u.1) - φ.1 (A u.1) = (0 : K) • u
        rw [zero_smul, hc u, map_smul, ← hA u, hc (AU u), sub_self]⟩⟩
      map_add' := fun φ ψ => Subtype.ext (LinearMap.ext fun w => by
        show AU (φ.1 w + ψ.1 w) - (φ.1 (A w) + ψ.1 (A w)) =
          (AU (φ.1 w) - φ.1 (A w)) + (AU (ψ.1 w) - ψ.1 (A w))
        rw [map_add]; abel)
      map_smul' := fun s φ => Subtype.ext (LinearMap.ext fun w => by
        show AU (s • φ.1 w) - s • φ.1 (A w) = s • (AU (φ.1 w) - φ.1 (A w))
        rw [map_smul, smul_sub]) }
  let adH : Module.End K ↥HomWU := adMap HU H (fun _ => rfl)
  let adX : Module.End K ↥HomWU := adMap XU X (fun _ => rfl)
  let adY : Module.End K ↥HomWU := adMap YU Y (fun _ => rfl)
  have hrel_ad : @SatisfiesSl2Relations K ↥HomWU _ _ _ adH adX adY := by
    refine ⟨LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun w => ?_),
            LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun w => ?_),
            LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun w => ?_)⟩
    · have h1 := congrArg (fun f : Module.End K W => f w) hrel.1
      have h2 := congrArg (fun f : Module.End K U => f (φ.1 w))
        (satisfiesSl2Relations_restrict hrel hU).1
      calc (HU (XU (φ.1 w) - φ.1 (X w)) - (XU (φ.1 (H w)) - φ.1 (X (H w)))) -
            (XU (HU (φ.1 w) - φ.1 (H w)) - (HU (φ.1 (X w)) - φ.1 (H (X w))))
          = (HU (XU (φ.1 w)) - XU (HU (φ.1 w))) - φ.1 (H (X w) - X (H w)) := by
            simp only [map_sub]; abel
        _ = (2 : K) • XU (φ.1 w) - φ.1 ((2 : K) • X w) := by
            rw [show HU (XU (φ.1 w)) - XU (HU (φ.1 w)) = (2 : K) • XU (φ.1 w) from h2,
                show H (X w) - X (H w) = (2 : K) • X w from h1]
        _ = (2 : K) • (XU (φ.1 w) - φ.1 (X w)) := by rw [map_smul, smul_sub]
    · have h1 := congrArg (fun f : Module.End K W => f w) hrel.2.1
      have h2 := congrArg (fun f : Module.End K U => f (φ.1 w))
        (satisfiesSl2Relations_restrict hrel hU).2.1
      calc (HU (YU (φ.1 w) - φ.1 (Y w)) - (YU (φ.1 (H w)) - φ.1 (Y (H w)))) -
            (YU (HU (φ.1 w) - φ.1 (H w)) - (HU (φ.1 (Y w)) - φ.1 (H (Y w))))
          = (HU (YU (φ.1 w)) - YU (HU (φ.1 w))) - φ.1 (H (Y w) - Y (H w)) := by
            simp only [map_sub]; abel
        _ = -(2 : K) • YU (φ.1 w) - φ.1 (-(2 : K) • Y w) := by
            rw [show HU (YU (φ.1 w)) - YU (HU (φ.1 w)) = -(2 : K) • YU (φ.1 w) from h2,
                show H (Y w) - Y (H w) = -(2 : K) • Y w from h1]
        _ = -(2 : K) • (YU (φ.1 w) - φ.1 (Y w)) := by rw [map_smul, smul_sub]
    · have h1 := congrArg (fun f : Module.End K W => f w) hrel.2.2
      have h2 := congrArg (fun f : Module.End K U => f (φ.1 w))
        (satisfiesSl2Relations_restrict hrel hU).2.2
      calc (XU (YU (φ.1 w) - φ.1 (Y w)) - (YU (φ.1 (X w)) - φ.1 (Y (X w)))) -
            (YU (XU (φ.1 w) - φ.1 (X w)) - (XU (φ.1 (Y w)) - φ.1 (X (Y w))))
          = (XU (YU (φ.1 w)) - YU (XU (φ.1 w))) - φ.1 (X (Y w) - Y (X w)) := by
            simp only [map_sub]; abel
        _ = HU (φ.1 w) - φ.1 (H w) := by
            rw [show XU (YU (φ.1 w)) - YU (XU (φ.1 w)) = HU (φ.1 w) from h2,
                show X (Y w) - Y (X w) = H w from h1]
  have hHom0_inv : @IsSl2Invariant K ↥HomWU _ _ _ adH adX adY Hom0 := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨φ, _, rfl⟩ u
      obtain ⟨c, hc⟩ := φ.2
      show HU (φ.1 u.1) - φ.1 (H u.1) = 0
      rw [hc u, map_smul, show H u.1 = (HU u).1 from rfl, hc (HU u), sub_self]
    · rintro _ ⟨φ, _, rfl⟩ u
      obtain ⟨c, hc⟩ := φ.2
      show XU (φ.1 u.1) - φ.1 (X u.1) = 0
      rw [hc u, map_smul, show X u.1 = (XU u).1 from rfl, hc (XU u), sub_self]
    · rintro _ ⟨φ, _, rfl⟩ u
      obtain ⟨c, hc⟩ := φ.2
      show YU (φ.1 u.1) - φ.1 (Y u.1) = 0
      rw [hc u, map_smul, show Y u.1 = (YU u).1 from rfl, hc (YU u), sub_self]
  -- Show finrank HomWU = finrank Hom0 + 1 via the surjective scalar functional φ ↦ c.
  obtain ⟨u0, hu0_mem, hu0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨L0, hL0⟩ := Submodule.exists_isCompl U
  let projU : W →ₗ[K] U := Submodule.projectionOnto U L0 hL0
  have hprojU_apply : ∀ u : U, projU u.1 = u := fun u => Submodule.projectionOnto_apply_left hL0 u
  let sc : HomWU →ₗ[K] K :=
    { toFun := fun φ => Classical.choose φ.2
      map_add' := fun φ ψ => by
        have h1 := Classical.choose_spec φ.2 ⟨u0, hu0_mem⟩
        have h2 := Classical.choose_spec ψ.2 ⟨u0, hu0_mem⟩
        have h3 := Classical.choose_spec (φ + ψ).2 ⟨u0, hu0_mem⟩
        have hsum : (Classical.choose (φ + ψ).2) • (⟨u0, hu0_mem⟩ : U) =
            (Classical.choose φ.2 + Classical.choose ψ.2) • (⟨u0, hu0_mem⟩ : U) := by
          rw [← h3, add_smul, ← h1, ← h2]; rfl
        exact smul_left_injective K (show (⟨u0, hu0_mem⟩ : U) ≠ 0 from fun h => hu0_ne (congrArg Subtype.val h)) hsum
      map_smul' := fun s φ => by
        have h1 := Classical.choose_spec φ.2 ⟨u0, hu0_mem⟩
        have h2 := Classical.choose_spec (s • φ).2 ⟨u0, hu0_mem⟩
        have hsm : (Classical.choose (s • φ).2) • (⟨u0, hu0_mem⟩ : U) =
            (s * Classical.choose φ.2) • (⟨u0, hu0_mem⟩ : U) := by
          rw [← h2, mul_smul, ← h1]; rfl
        exact smul_left_injective K (show (⟨u0, hu0_mem⟩ : U) ≠ 0 from fun h => hu0_ne (congrArg Subtype.val h)) hsm }
  have hsc_ker : LinearMap.ker sc = Hom0 := by
    ext φ; simp only [LinearMap.mem_ker, Hom0, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro h0 u; rw [Classical.choose_spec φ.2 u, show Classical.choose φ.2 = 0 from h0, zero_smul]
    · intro h0
      have h1 := Classical.choose_spec φ.2 ⟨u0, hu0_mem⟩
      rw [h0 ⟨u0, hu0_mem⟩] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_right (fun h => hu0_ne (congrArg Subtype.val h))
  let projU' : HomWU := ⟨projU, ⟨1, fun u => by simp [hprojU_apply]⟩⟩
  have hsc_projU' : sc projU' = 1 := by
    have h1 := Classical.choose_spec projU'.2 ⟨u0, hu0_mem⟩
    have h2 : projU'.1 u0 = (1 : K) • (⟨u0, hu0_mem⟩ : U) := by
      change projU (⟨u0, hu0_mem⟩ : U).1 = (1 : K) • ⟨u0, hu0_mem⟩
      rw [hprojU_apply, one_smul]
    exact smul_left_injective K (show (⟨u0, hu0_mem⟩ : U) ≠ 0 from fun h => hu0_ne (congrArg Subtype.val h))
      (h1.symm.trans h2)
  have hsc_sub : ∀ a b : HomWU, sc (a - b) = sc a - sc b := fun a b => by
    have h1 := Classical.choose_spec a.2 ⟨u0, hu0_mem⟩
    have h2 := Classical.choose_spec b.2 ⟨u0, hu0_mem⟩
    have h3 := Classical.choose_spec (a - b).2 ⟨u0, hu0_mem⟩
    have hdiff : sc (a - b) • (⟨u0, hu0_mem⟩ : U) = (sc a - sc b) • (⟨u0, hu0_mem⟩ : U) := by
      change Classical.choose (a - b).2 • _ = (Classical.choose a.2 - Classical.choose b.2) • _
      rw [← h3, sub_smul, ← h1, ← h2]; rfl
    exact smul_left_injective K (show (⟨u0, hu0_mem⟩ : U) ≠ 0 from fun h => hu0_ne (congrArg Subtype.val h)) hdiff
  have hsplit_sub : ∀ (φ ψ : HomWU),
      (⟨φ - sc φ • projU', by
        have h0 : sc (φ - sc φ • projU') = 0 := by
          rw [hsc_sub, map_smul, hsc_projU', smul_eq_mul, mul_one, sub_self]
        exact hsc_ker ▸ (LinearMap.mem_ker.mpr h0)⟩ : Hom0) =
      ⟨φ - sc φ • projU', by
        have h0 : sc (φ - sc φ • projU') = 0 := by
          rw [hsc_sub, map_smul, hsc_projU', smul_eq_mul, mul_one, sub_self]
        exact hsc_ker ▸ (LinearMap.mem_ker.mpr h0)⟩ := fun _ _ => rfl
  let : AddCommGroup HomWU := Submodule.addCommGroup HomWU
  let : AddCommGroup Hom0 := Submodule.addCommGroup Hom0
  let eSplit : HomWU ≃ₗ[K] Hom0 × K :=
    { toFun := fun φ => (⟨φ - sc φ • projU', by
        have h0 : sc (φ - sc φ • projU') = 0 := by
          rw [hsc_sub, map_smul, hsc_projU', smul_eq_mul, mul_one, sub_self]
        exact hsc_ker ▸ (LinearMap.mem_ker.mpr h0)⟩, sc φ)
      invFun := fun p => p.1.1 + p.2 • projU'
      left_inv := fun φ => by apply Subtype.ext; change (φ.1 - sc φ • projU'.1) + sc φ • projU'.1 = φ.1; abel
      right_inv := fun ⟨⟨ψ, hψ⟩, c⟩ => by
        have hψ0 : sc ψ = 0 := LinearMap.mem_ker.mp (hsc_ker.symm ▸ hψ)
        apply Prod.ext
        · apply Subtype.ext; apply Subtype.ext
          change (ψ.1 + c • projU'.1) - sc (ψ + c • projU') • projU'.1 = ψ.1
          rw [map_add, map_smul, hψ0, zero_add, hsc_projU', smul_eq_mul, mul_one]; abel
        · change sc (ψ + c • projU') = c
          rw [map_add, map_smul, hψ0, zero_add, hsc_projU', smul_eq_mul, mul_one]
      map_add' := fun φ ψ => by
        apply Prod.ext
        · apply Subtype.ext; apply Subtype.ext
          change (φ.1 + ψ.1) - sc (φ + ψ) • projU'.1 = (φ.1 - sc φ • projU'.1) + (ψ.1 - sc ψ • projU'.1)
          rw [map_add, add_smul]; abel
        · exact map_add sc φ ψ
      map_smul' := fun s φ => by
        apply Prod.ext
        · apply Subtype.ext; apply Subtype.ext
          change s • φ.1 - sc (s • φ) • projU'.1 = s • (φ.1 - sc φ • projU'.1)
          rw [map_smul, smul_eq_mul, mul_smul, smul_sub]
        · exact map_smul sc s φ }
  have hcod : Module.finrank K HomWU = Module.finrank K Hom0 + 1 := by
    calc Module.finrank K HomWU
        = Module.finrank K (Hom0 × K) := eSplit.finrank_eq
      _ = Module.finrank K Hom0 + Module.finrank K K := Module.finrank_prod
      _ = Module.finrank K Hom0 + 1 := by rw [Module.finrank_self]
  obtain ⟨Q, hQ_inv, hQ_compl⟩ :=
    exists_sl2_complement_of_codim_one (Module.finrank K Hom0) hrel_ad Hom0 hHom0_inv rfl hcod
  let : AddCommGroup Q := Submodule.addCommGroup Q
  have hfinQ : Module.finrank K Q = 1 := by
    let fQ : Hom0 × Q →ₗ[K] HomWU :=
      { toFun := fun p => p.1.1 + p.2.1
        map_add' := fun p q => by apply Subtype.ext; change (p.1.1.1 + q.1.1.1) + (p.2.1.1 + q.2.1.1) = (p.1.1.1 + p.2.1.1) + (q.1.1.1 + q.2.1.1); abel
        map_smul' := fun s p => by apply Subtype.ext; change s • p.1.1.1 + s • p.2.1.1 = s • (p.1.1.1 + p.2.1.1); simp [smul_add] }
    have hbijQ : Function.Bijective fQ :=
      ⟨fun p q h => by
        have hd : p.1.1 - q.1.1 = q.2.1 - p.2.1 := by
          have h1 : p.1.1.1 + p.2.1.1 = q.1.1.1 + q.2.1.1 := congrArg Subtype.val h
          apply Subtype.ext; change p.1.1.1 - q.1.1.1 = q.2.1.1 - p.2.1.1
          exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm q.2.1.1]; exact h1)
        have hmem : p.1.1 - q.1.1 ∈ Hom0 ⊓ Q :=
          ⟨Hom0.sub_mem p.1.2 q.1.2, hd ▸ Q.sub_mem q.2.2 p.2.2⟩
        rw [hQ_compl.disjoint.eq_bot, Submodule.mem_bot] at hmem
        exact Prod.ext (Subtype.ext (sub_eq_zero.mp hmem)) (Subtype.ext (sub_eq_zero.mp (hd.symm.trans hmem)).symm),
      fun φ => by
        have hmem : φ ∈ Hom0 ⊔ Q := hQ_compl.codisjoint.eq_top ▸ trivial
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩⟩
    have eQ := LinearEquiv.ofBijective fQ hbijQ
    have hsum : Module.finrank K HomWU = Module.finrank K Hom0 + Module.finrank K Q := by
      rw [← LinearEquiv.finrank_eq eQ, Module.finrank_prod]
    omega
  obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show Q ≠ ⊥ from by
    intro h0; rw [h0, finrank_bot] at hfinQ; exact Nat.zero_ne_one hfinQ)
  have hsc_ne : sc φ ≠ 0 := fun h0 => by
    have hmem : φ ∈ Hom0 ⊓ Q := ⟨hsc_ker ▸ h0, hφ_mem⟩
    rw [hQ_compl.disjoint.eq_bot, Submodule.mem_bot] at hmem
    exact hφ_ne hmem
  -- Normalize ψ = (sc φ)⁻¹ • φ so ψ|_U = id_U and ad(A)(ψ) = 0.
  let ψ : HomWU := (sc φ)⁻¹ • φ
  have hψ_Q : ψ ∈ Q := Q.smul_mem _ hφ_mem
  have hψ_id : ∀ u : U, ψ.1 u.1 = u := fun u => by
    change (sc φ)⁻¹ • φ.1 u.1 = u
    have hspec : φ.1 u.1 = sc φ • u := Classical.choose_spec φ.2 u
    rw [hspec, smul_smul, inv_mul_cancel₀ hsc_ne, one_smul]
  have hψ_comm : ∀ (A : Module.End K W) (AU : Module.End K U) (hA : ∀ u : U, (AU u : W) = A u.1),
      adMap AU A hA ψ ∈ Q → ∀ w : W, AU (ψ.1 w) = ψ.1 (A w) := fun A AU hA hmemQ w => by
    have h0 : adMap AU A hA ψ ∈ Hom0 ⊓ Q := ⟨fun u => by
      show AU (ψ.1 u.1) - ψ.1 (A u.1) = 0
      rw [hψ_id u, show A u.1 = (AU u).1 from (hA u).symm, hψ_id (AU u), sub_self], hmemQ⟩
    rw [hQ_compl.disjoint.eq_bot, Submodule.mem_bot] at h0
    exact sub_eq_zero.mp (congrArg (fun f : HomWU => f.1 w) h0)
  have hcommH := hψ_comm H HU (fun _ => rfl) (hQ_inv.1 ⟨ψ, hψ_Q, rfl⟩)
  have hcommX := hψ_comm X XU (fun _ => rfl) (hQ_inv.2.1 ⟨ψ, hψ_Q, rfl⟩)
  have hcommY := hψ_comm Y YU (fun _ => rfl) (hQ_inv.2.2 ⟨ψ, hψ_Q, rfl⟩)
  let L : Submodule K W := LinearMap.ker ψ.1
  have hL_inv : IsSl2Invariant H X Y L := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩; show ψ.1 (H w) = 0
      rw [← hcommH w, LinearMap.mem_ker.mp hw, map_zero]
    · rintro _ ⟨w, hw, rfl⟩; show ψ.1 (X w) = 0
      rw [← hcommX w, LinearMap.mem_ker.mp hw, map_zero]
    · rintro _ ⟨w, hw, rfl⟩; show ψ.1 (Y w) = 0
      rw [← hcommY w, LinearMap.mem_ker.mp hw, map_zero]
  have hcompl : IsCompl U L := by
    constructor
    · rw [disjoint_iff]; refine eq_bot_iff.mpr fun w ⟨hwU, hwL⟩ => ?_
      have h0 : ψ.1 w = 0 := hwL
      have := hψ_id ⟨w, hwU⟩
      rw [h0] at this
      exact (Submodule.mem_bot K).mpr (congrArg Subtype.val this.symm)
    · rw [codisjoint_iff]; refine eq_top_iff.mpr fun w _ => ?_
      rw [Submodule.mem_sup]
      refine ⟨(ψ.1 w).1, (ψ.1 w).2, w - (ψ.1 w).1, ?_, by abel⟩
      show ψ.1 (w - (ψ.1 w).1) = 0
      rw [map_sub, hψ_id (ψ.1 w), sub_self]
  exact ⟨L, hL_inv, hcompl⟩

/-- Complete reducibility of finite-dimensional `𝔰𝔩₂`-representations over an algebraically closed
field of characteristic `0`: `W` decomposes as a finite internal direct sum of cyclic
highest-weight submodules (Bourbaki, *Groupes et algèbres de Lie*, Ch. VIII §1.2). -/
private theorem exists_sl2_cyclic_decomposition {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] :
    ∀ n : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W ≤ n → ∀ {H X Y : Module.End K W}, SatisfiesSl2Relations H X Y →
      ∃ (s : ℕ) (d : Fin s → ℕ) (v : Fin s → W),
        (∀ i, 0 < d i) ∧
        (∀ i, X (v i) = 0) ∧
        (∀ i, H (v i) = ((d i - 1 : ℕ) : K) • v i) ∧
        (∀ i, (Y ^ d i) (v i) = 0) ∧
        (∀ i, LinearIndependent K (fun r : Fin (d i) => (Y ^ (r : ℕ)) (v i))) ∧
        DirectSum.IsInternal (fun i =>
          Submodule.span K (Set.range fun r : Fin (d i) => (Y ^ (r : ℕ)) (v i))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ hfin H X Y hrel
    by_cases hsub : Subsingleton W
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
      exact ⟨fun x y _ => Subsingleton.elim x y, fun w => ⟨0, Subsingleton.elim _ _⟩⟩
    · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨d0, v0, hd0_pos, _, hXv0, hHv0, hYd0, hlin0, hC0_inv, _, _⟩ :=
        exists_sl2_highest_weight_submodule hrel
      let C0 : Submodule K W := Submodule.span K (Set.range fun r : Fin d0 => (Y ^ (r : ℕ)) v0)
      obtain ⟨U, hU_inv, hcompl⟩ := exists_sl2_complement hrel C0 hC0_inv
      let HU := H.restrict fun x hx => hU_inv.1 ⟨x, hx, rfl⟩
      let XU := X.restrict fun x hx => hU_inv.2.1 ⟨x, hx, rfl⟩
      let YU := Y.restrict fun x hx => hU_inv.2.2 ⟨x, hx, rfl⟩
      have hpow_U : ∀ (m : ℕ) (x : U), ((YU ^ m) x : W) = (Y ^ m) x.1 := fun m => by
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro x; rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
          change Y ((YU ^ m) x : W) = Y ((Y ^ m) x.1); rw [ihm]
      have hfinC0 : Module.finrank K C0 = d0 := by rw [finrank_span_eq_card hlin0, Fintype.card_fin]
      have hfinU_lt : Module.finrank K U < n := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq C0 U
        rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot,
            add_zero, hfinC0] at hsum; omega
      obtain ⟨s, dU, vU, hdU_pos, hXvU, hHvU, hYdU, hlinU, hintU⟩ :=
        ih (Module.finrank K U) hfinU_lt U le_rfl (satisfiesSl2Relations_restrict hrel hU_inv)
      let d : Fin (s + 1) → ℕ := Fin.cons d0 dU
      let v : Fin (s + 1) → W := Fin.cons v0 (fun i => (vU i : W))
      let C : Fin (s + 1) → Submodule K W := fun i =>
        Submodule.span K (Set.range fun r : Fin (d i) => (Y ^ (r : ℕ)) (v i))
      let CU : Fin s → Submodule K U := fun i =>
        Submodule.span K (Set.range fun r : Fin (dU i) => (YU ^ (r : ℕ)) (vU i))
      have hC_succ : ∀ i : Fin s, C i.succ = (CU i).map U.subtype := fun i => by
        simp only [C, CU, d, v, Fin.cons_succ, Submodule.map_span]
        congr 1; ext w
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Submodule.coe_subtype, hpow_U]
        exact Iff.rfl
      have hCU_le : ∀ j : Fin s, C j.succ ≤ U := fun j => by
        rw [hC_succ j]; exact Submodule.map_subtype_le U (CU j)
      refine ⟨s + 1, d, v, fun i => Fin.cases hd0_pos hdU_pos i, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases hXv0 (fun j => congrArg Subtype.val (hXvU j)) i
      · intro i; refine Fin.cases hHv0 (fun j => congrArg Subtype.val (hHvU j)) i
      · intro i; refine Fin.cases hYd0 (fun j => ?_) i
        simp only [d, v, Fin.cons_succ]; rw [← hpow_U, hYdU j]; rfl
      · intro i; refine Fin.cases hlin0 (fun j => ?_) i
        simp only [d, v, Fin.cons_succ]
        have hcomp : (fun r : Fin (dU j) => (Y ^ (r : ℕ)) (vU j : W)) =
            U.subtype ∘ (fun r : Fin (dU j) => (YU ^ (r : ℕ)) (vU j)) :=
          funext fun r => (hpow_U r (vU j)).symm
        exact hcomp ▸ (hlinU j).map' U.subtype (Submodule.ker_subtype U)
      · refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top C).mpr ⟨?_, ?_⟩
        · rw [iSupIndep_def]
          intro i; refine Fin.cases ?_ (fun j' => ?_) i
          · exact hcompl.disjoint.mono_right (iSup₂_le fun j hj => by
              cases j using Fin.cases with
              | zero => exact absurd rfl hj
              | succ j' => exact hCU_le j')
          · have hUind :=
              ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top CU).mp hintU).1
            rw [iSupIndep_def] at hUind
            have hle_sup : (⨆ (j : Fin (s + 1)) (_ : j ≠ j'.succ), C j) ≤
                C0 ⊔ (⨆ (j : Fin s) (_ : j ≠ j'), C j.succ) := iSup₂_le fun j hj => by
              cases j using Fin.cases with
              | zero => exact le_sup_left
              | succ j'' =>
                exact le_sup_of_le_right (le_iSup₂_of_le j'' (fun h => hj (by rw [h])) le_rfl)
            refine Disjoint.mono_right hle_sup ?_
            rw [disjoint_iff]; refine eq_bot_iff.mpr fun w ⟨hw1, hw2⟩ => ?_
            obtain ⟨c0, hc0, u, hu, hcu⟩ := Submodule.mem_sup.mp hw2
            have hu_in_U : u ∈ U :=
              (iSup₂_le fun j _ => hCU_le j) hu
            have hc0_eq : c0 = 0 := by
              have hmem : c0 ∈ C0 ⊓ U := ⟨hc0, by
                have := U.sub_mem (hCU_le j' hw1) hu_in_U
                rwa [← hcu, add_sub_cancel_right] at this⟩
              rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem; exact hmem
            rw [hc0_eq, zero_add] at hcu
            rw [← hcu] at hw1
            have hw1U : (⟨u, hu_in_U⟩ : U) ∈ CU j' := by
              rw [hC_succ j'] at hw1; rcases hw1 with ⟨y, hy, hyw⟩
              exact (Subtype.ext hyw : y = ⟨u, hu_in_U⟩) ▸ hy
            have hw2U : (⟨u, hu_in_U⟩ : U) ∈ ⨆ (j : Fin s) (_ : j ≠ j'), CU j := by
              have hle' : (⨆ (j : Fin s) (_ : j ≠ j'), C j.succ) ≤
                  (⨆ (j : Fin s) (_ : j ≠ j'), CU j).map U.subtype :=
                iSup₂_le fun j hj => by
                  rw [hC_succ j]
                  exact Submodule.map_mono (le_iSup₂_of_le j hj le_rfl)
              rcases hle' hu with ⟨y, hy, hyw⟩
              exact (Subtype.ext hyw : y = ⟨u, hu_in_U⟩) ▸ hy
            have h0 : (⟨u, hu_in_U⟩ : U) ∈ CU j' ⊓ ⨆ (j : Fin s) (_ : j ≠ j'), CU j := ⟨hw1U, hw2U⟩
            rw [(hUind j').eq_bot, Submodule.mem_bot] at h0
            exact (Submodule.mem_bot K).mpr (hcu.symm.trans (congrArg Subtype.val h0))
        · have hUsup :=
            ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top CU).mp hintU).2
          rw [eq_top_iff, ← hcompl.codisjoint.eq_top]
          refine sup_le (le_iSup C 0) ?_
          have hU_eq : U = (⊤ : Submodule K U).map U.subtype := by
            ext x; simp only [Submodule.mem_map, Submodule.mem_top, true_and, Submodule.coe_subtype]
            exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
          rw [hU_eq, ← hUsup, Submodule.map_iSup]
          exact iSup_le fun j => by rw [← hC_succ j]; exact le_iSup C j.succ

/-- Descent of diagonalizability and the monodromy weight filtration from `AlgebraicClosure k`
to an arbitrary field `k` of characteristic `0` (via Lagrange interpolation). -/
theorem sl2_weight_filtration_eq_of_relations [CharZero k] [FiniteDimensional k V]
    {H X Y : Module.End k V} (hrel : SatisfiesSl2Relations H X Y) :
    (⨆ n : ℤ, LinearMap.ker (H - (n : k) • (1 : Module.End k V))) = ⊤ ∧
    IsNilpotent Y ∧
    ∀ (hY : IsNilpotent Y) (i : ℤ),
      monodromyWeightFiltration Y hY i = eigenspaceFiltration H i := by
  let K := AlgebraicClosure k
  let HK : Module.End K (K ⊗[k] V) := H.baseChange K
  let XK : Module.End K (K ⊗[k] V) := X.baseChange K
  let YK : Module.End K (K ⊗[k] V) := Y.baseChange K
  have hrelK : SatisfiesSl2Relations HK XK YK := by
    refine ⟨?_, ?_, ?_⟩
    · ext v
      have hv : H (X v) - X (H v) = (2 : k) • X v := congrArg (fun f : Module.End k V => f v) hrel.1
      change (1 : K) ⊗ₜ[k] H (X v) - (1 : K) ⊗ₜ[k] X (H v) = (2 : K) • ((1 : K) ⊗ₜ[k] X v)
      rw [← TensorProduct.tmul_sub, hv, TensorProduct.tmul_smul, ← algebraMap_smul K (2 : k), map_ofNat]
    · ext v
      have hv : H (Y v) - Y (H v) = -(2 : k) • Y v := congrArg (fun f : Module.End k V => f v) hrel.2.1
      change (1 : K) ⊗ₜ[k] H (Y v) - (1 : K) ⊗ₜ[k] Y (H v) = -(2 : K) • ((1 : K) ⊗ₜ[k] Y v)
      rw [← TensorProduct.tmul_sub, hv, TensorProduct.tmul_smul, ← algebraMap_smul K (-(2 : k)), map_neg, map_ofNat]
    · ext v
      have hv : X (Y v) - Y (X v) = H v := congrArg (fun f : Module.End k V => f v) hrel.2.2
      change (1 : K) ⊗ₜ[k] X (Y v) - (1 : K) ⊗ₜ[k] Y (X v) = (1 : K) ⊗ₜ[k] H v
      rw [← TensorProduct.tmul_sub, hv]
  obtain ⟨s, d, v, hd_pos, hXv, hHv, hYd, hlin, hint⟩ :=
    exists_sl2_cyclic_decomposition (Module.finrank K (K ⊗[k] V)) (K ⊗[k] V) le_rfl hrelK
  -- Finite set S of integer H-weights appearing in the cyclic decomposition over K.
  let S : Finset ℤ := Finset.univ.biUnion fun t : Fin s =>
    Finset.image (fun r : Fin (d t) => (d t : ℤ) - 1 - 2 * (r : ℤ)) Finset.univ
  have hmem_S_of : ∀ (t : Fin s) (r : Fin (d t)), (d t : ℤ) - 1 - 2 * (r : ℤ) ∈ S :=
    fun t r => Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩
  have hY_eigK : ∀ (t : Fin s) (r : Fin (d t)),
      HK ((YK ^ (r : ℕ)) (v t)) = (((d t : ℤ) - 1 - 2 * (r : ℤ) : ℤ) : K) • (YK ^ (r : ℕ)) (v t) := by
    intro t r
    have h := congrArg (fun f : Module.End K (K ⊗[k] V) => f (v t))
      (satisfiesSl2Relations_comm_h_pow_y hrelK (r : ℕ))
    change HK ((YK ^ (r : ℕ)) (v t)) - (YK ^ (r : ℕ)) (HK (v t)) =
      -((2 * ((r : ℕ) : K)) • (YK ^ (r : ℕ)) (v t)) at h
    rw [hHv t, map_smul] at h
    have hval : (((d t : ℤ) - 1 - 2 * (r : ℤ) : ℤ) : K) =
        ((d t - 1 : ℕ) : K) - 2 * ((r : ℕ) : K) := by
      have hdt : 1 ≤ d t := hd_pos t; rw [Nat.cast_sub hdt]; push_cast; ring
    rw [hval]
    calc HK ((YK ^ (r : ℕ)) (v t))
        = (HK ((YK ^ (r : ℕ)) (v t)) - ((d t - 1 : ℕ) : K) • (YK ^ (r : ℕ)) (v t)) +
          ((d t - 1 : ℕ) : K) • (YK ^ (r : ℕ)) (v t) := by abel
      _ = -((2 * ((r : ℕ) : K)) • (YK ^ (r : ℕ)) (v t)) +
          ((d t - 1 : ℕ) : K) • (YK ^ (r : ℕ)) (v t) := by rw [h]
      _ = ((d t - 1 : ℕ) : K) • (YK ^ (r : ℕ)) (v t) -
          (2 * ((r : ℕ) : K)) • (YK ^ (r : ℕ)) (v t) := by abel
      _ = (((d t - 1 : ℕ) : K) - 2 * ((r : ℕ) : K)) • (YK ^ (r : ℕ)) (v t) :=
          (sub_smul _ _ _).symm
  -- Product polynomial P(T) = ∏_{n ∈ S} (T - n) annihilates HK, hence H.
  let P : Polynomial k := ∏ n ∈ S, (Polynomial.X - Polynomial.C (n : k))
  have hP_HK : Polynomial.aeval HK (P.map (algebraMap k K)) = 0 := by
    let C : Fin s → Submodule K (K ⊗[k] V) := fun t =>
      Submodule.span K (Set.range fun r : Fin (d t) => (YK ^ (r : ℕ)) (v t))
    have hkill_gen : ∀ (t : Fin s) (r : Fin (d t)),
        Polynomial.aeval HK (P.map (algebraMap k K)) ((YK ^ (r : ℕ)) (v t)) = 0 := by
      intro t r
      let w : ℤ := (d t : ℤ) - 1 - 2 * (r : ℤ)
      have hwS : w ∈ S := hmem_S_of t r
      have hdvd : (Polynomial.X - Polynomial.C (w : K)) ∣ P.map (algebraMap k K) := by
        have hPmap : P.map (algebraMap k K) = ∏ n ∈ S, (Polynomial.X - Polynomial.C (n : K)) := by
          simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, map_intCast,
            Polynomial.map_intCast, Polynomial.C_eq_intCast]
        rw [hPmap]
        exact Finset.dvd_prod_of_mem (fun n : ℤ => Polynomial.X - Polynomial.C (n : K)) hwS
      obtain ⟨Q, hQ⟩ := hdvd
      rw [hQ, mul_comm, map_mul, Module.End.mul_apply, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
      change (Polynomial.aeval HK Q) (HK ((YK ^ (r : ℕ)) (v t)) - (w : K) • (YK ^ (r : ℕ)) (v t)) = 0
      rw [hY_eigK t r, sub_self, map_zero]
    have hsup : (⨆ t : Fin s, C t) = ⊤ :=
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top C).mp hint).2
    have hker : LinearMap.ker (Polynomial.aeval HK (P.map (algebraMap k K))) = ⊤ := by
      rw [eq_top_iff, ← hsup]
      refine iSup_le fun t => Submodule.span_le.mpr ?_
      rintro _ ⟨r, rfl⟩; exact hkill_gen t r
    exact LinearMap.ext fun x => (hker ▸ trivial : x ∈ LinearMap.ker _)
  -- Base-change faithfulness: V →ₗ[k] K ⊗[k] V is injective.
  have hinj_bc : Function.Injective (fun x : V => (1 : K) ⊗ₜ[k] x) := by
    let b := Module.Basis.ofVectorSpace k V
    let bK := b.baseChange K
    intro x y hxy
    apply b.repr.injective; ext i
    have h := congrArg (fun z => bK.repr z i) hxy
    simpa [bK, Module.Basis.baseChange_repr_tmul] using h
  have hP_H : Polynomial.aeval H P = 0 := by
    apply LinearMap.ext; intro x
    apply hinj_bc
    have hcomm_aeval : ∀ p : Polynomial k,
        (1 : K) ⊗ₜ[k] (Polynomial.aeval H p x) =
          Polynomial.aeval HK (p.map (algebraMap k K)) ((1 : K) ⊗ₜ[k] x) := fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, Polynomial.map_add, LinearMap.add_apply, TensorProduct.tmul_add, hp, hq]
      | monomial m c =>
        simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply]
        have hpow : ∀ r : ℕ, (1 : K) ⊗ₜ[k] ((H ^ r) x) = (HK ^ r) ((1 : K) ⊗ₜ[k] x) := fun r => by
          induction r with
          | zero => rfl
          | succ r ihr =>
            rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
                ← show HK ((1 : K) ⊗ₜ[k] ((H ^ r) x)) = (1 : K) ⊗ₜ[k] (H ((H ^ r) x)) by
                  simp [HK], ihr]
        rw [TensorProduct.tmul_smul, ← algebraMap_smul K c, hpow m]
        simp [Algebra.algebraMap_eq_smul_one]
    change (1 : K) ⊗ₜ[k] Polynomial.aeval H P x = (1 : K) ⊗ₜ[k] (0 : V)
    rw [TensorProduct.tmul_zero, hcomm_aeval P, hP_HK]; simp
  -- Lagrange interpolation gives ⨆ n : ℤ, ker (H - n • 1) = ⊤ over k!
  let E : ℤ → Submodule k V := fun n => LinearMap.ker (H - (n : k) • (1 : Module.End k V))
  have hdiag : (⨆ n : ℤ, E n) = ⊤ := by
    rw [eq_top_iff]; intro x _
    by_cases hSne : S.Nonempty
    swap
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      have hsubK : Subsingleton (K ⊗[k] V) := by
        refine subsingleton_iff_forall_eq 0 |>.mpr fun y => ?_
        have hsupK : (⨆ t : Fin s, Submodule.span K (Set.range fun r : Fin (d t) => (YK ^ (r : ℕ)) (v t))) = ⊤ :=
          ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hint).2
        have hy : y ∈ (⨆ t : Fin s, Submodule.span K (Set.range fun r : Fin (d t) => (YK ^ (r : ℕ)) (v t))) :=
          hsupK.symm ▸ trivial
        have hbot : (⨆ t : Fin s, Submodule.span K (Set.range fun r : Fin (d t) => (YK ^ (r : ℕ)) (v t))) = ⊥ :=
          eq_bot_iff.mpr (iSup_le fun t => by
            have := hmem_S_of t ⟨0, hd_pos t⟩; rw [hS0] at this; exact absurd this (Finset.notMem_empty _))
        rw [hbot] at hy; exact hy
      have hx0 : x = 0 := hinj_bc (Subsingleton.elim _ _)
      rw [hx0]; exact Submodule.zero_mem _
    have hinjS : Set.InjOn (fun n : ℤ => (n : k)) (S : Set ℤ) := fun a _ b _ h => Int.cast_injective h
    have hsum1 : ∑ n ∈ S, Lagrange.basis S (fun m : ℤ => (m : k)) n = (1 : Polynomial k) :=
      Lagrange.sum_basis hinjS hSne
    have hdecomp_x : x = ∑ n ∈ S, (Polynomial.aeval H (Lagrange.basis S (fun m : ℤ => (m : k)) n)) x := by
      have h1 := congrArg (fun p : Polynomial k => Polynomial.aeval H p x) hsum1
      simpa [map_sum] using h1.symm
    rw [hdecomp_x]
    refine Submodule.sum_mem _ fun n hn => le_iSup E n ?_
    show (H - (n : k) • (1 : Module.End k V))
      ((Polynomial.aeval H (Lagrange.basis S (fun m : ℤ => (m : k)) n)) x) = 0
    have hdvd : P ∣ (Polynomial.X - Polynomial.C (n : k)) *
        Lagrange.basis S (fun m : ℤ => (m : k)) n := by
      have hprod : (Polynomial.X - Polynomial.C (n : k)) *
          ∏ m ∈ S.erase n, (Polynomial.X - Polynomial.C (m : k)) = P :=
        Finset.mul_prod_erase S (fun m : ℤ => Polynomial.X - Polynomial.C (m : k)) hn
      rw [← hprod, Lagrange.basis]
      refine ⟨∏ m ∈ S.erase n, Polynomial.C ((n : k) - (m : k))⁻¹, ?_⟩
      simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, mul_comm, mul_left_comm]
    obtain ⟨Q, hQ⟩ := hdvd
    have hmul : (H - (n : k) • (1 : Module.End k V)) *
        Polynomial.aeval H (Lagrange.basis S (fun m : ℤ => (m : k)) n) = 0 := by
      have := congrArg (Polynomial.aeval H) hQ
      simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hP_H, zero_mul] at this
      simpa [Algebra.algebraMap_eq_smul_one, Int.cast_smul_eq_zsmul] using this
    exact congrArg (fun f : Module.End k V => f x) hmul
  -- Nilpotency of Y: Y^m maps E n → E (n - 2m), and only finitely many E n are nonzero.
  have hE_zero_of_not_mem : ∀ n : ℤ, n ∉ S → E n = ⊥ := fun n hn => by
    refine eq_bot_iff.mpr fun x hx => (Submodule.mem_bot k).mpr (hinj_bc ?_)
    have h0 : (1 : K) ⊗ₜ[k] x = 0 := by
      -- P(n) ≠ 0 since n ∉ S, yet P(H) x = 0 and H x = n • x!
      have hHx : H x = (n : k) • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
      have hPx : Polynomial.aeval H P x = (P.eval (n : k)) • x := by
        have : ∀ p : Polynomial k, Polynomial.aeval H p x = (p.eval (n : k)) • x := fun p => by
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [hp, hq, add_smul]
          | monomial m c =>
            have hpow : ∀ r : ℕ, (H ^ r) x = ((n : k) ^ r) • x := fun r => by
              induction r with
              | zero => simp
              | succ r ihr => rw [pow_succ', Module.End.mul_apply, ihr, map_smul, hHx, smul_smul, ← pow_succ]
            simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, hpow, smul_smul,
              Algebra.algebraMap_eq_smul_one]
        exact this P
      rw [hP_H] at hPx
      have hPne : P.eval (n : k) ≠ 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_ne_zero_iff.mpr fun m hm => sub_ne_zero.mpr (fun heq => hn (by
          have : n = m := Int.cast_injective heq; exact this ▸ hm))
      have hx0 : x = 0 := (smul_eq_zero.mp hPx.symm).resolve_left hPne
      rw [hx0, TensorProduct.tmul_zero]
    simpa using h0
  have hY_nilp : IsNilpotent Y := by
    by_cases hSne : S.Nonempty
    · let M := (S.max' hSne - S.min' hSne).toNat + 1
      refine ⟨M, ?_⟩
      have hY_pow_E : ∀ (r : ℕ) (n : ℤ) (x : V), x ∈ E n → (Y ^ r) x ∈ E (n - 2 * r) := by
        intro r; induction r with
        | zero => intro n x hx; simpa using hx
        | succ r ih =>
          intro n x hx
          have hx' := ih n x hx
          have h := congrArg (fun f : Module.End k V => f ((Y ^ r) x)) hrel.2.1
          change H (Y ((Y ^ r) x)) - Y (H ((Y ^ r) x)) = -(2 : k) • Y ((Y ^ r) x) at h
          have hHx' : H ((Y ^ r) x) = ((n - 2 * r : ℤ) : k) • (Y ^ r) x :=
            sub_eq_zero.mp (LinearMap.mem_ker.mp hx')
          rw [hHx', map_smul] at h
          rw [pow_succ', Module.End.mul_apply]
          show H (Y ((Y ^ r) x)) - ((n - 2 * (r + 1 : ℕ) : ℤ) : k) • Y ((Y ^ r) x) = 0
          have hc : ((n - 2 * (r + 1 : ℕ) : ℤ) : k) = ((n - 2 * r : ℤ) : k) - 2 := by
            push_cast; ring
          rw [hc, sub_smul]
          calc H (Y ((Y ^ r) x)) - (((n - 2 * r : ℤ) : k) • Y ((Y ^ r) x) - (2 : k) • Y ((Y ^ r) x))
              = (H (Y ((Y ^ r) x)) - ((n - 2 * r : ℤ) : k) • Y ((Y ^ r) x)) + (2 : k) • Y ((Y ^ r) x) := by abel
            _ = -(2 : k) • Y ((Y ^ r) x) + (2 : k) • Y ((Y ^ r) x) := by rw [h]
            _ = 0 := by simp
      have hker : LinearMap.ker (Y ^ M) = ⊤ := by
        rw [eq_top_iff, ← hdiag]
        refine iSup_le fun n => ?_
        by_cases hn : n ∈ S
        · intro x hx
          have hmem := hY_pow_E M n x hx
          have hnot : n - 2 * (M : ℤ) ∉ S := fun hm => by
            have := Finset.min'_le S _ hm; have := Finset.le_max' S _ hn; omega
          rw [hE_zero_of_not_mem _ hnot] at hmem
          exact hmem
        · rw [hE_zero_of_not_mem n hn]; exact bot_le
      exact LinearMap.ext fun x => (hker ▸ trivial : x ∈ LinearMap.ker (Y ^ M))
    · refine ⟨1, ?_⟩
      have htop_bot : (⊤ : Submodule k V) = ⊥ := by
        rw [← hdiag]; refine eq_bot_iff.mpr (iSup_le fun n => ?_)
        rw [hE_zero_of_not_mem n (fun hn => hSne ⟨n, hn⟩)]
      exact LinearMap.ext fun x => (Submodule.mem_bot k).mp (htop_bot ▸ trivial : Y x ∈ ⊥)
  -- Finally, show IsMonodromyWeightFiltration Y (eigenspaceFiltration H) via Y^m : E m ≃ E (-m)!
  refine ⟨hdiag, hY_nilp, fun hY i => ?_⟩
  let W := eigenspaceFiltration H
  have hmono : Monotone W := fun a b hab =>
    iSup₂_le fun n hn => le_iSup₂_of_le n (hn.trans hab) le_rfl
  have hY_E : ∀ (n : ℤ) (x : V), x ∈ E n → Y x ∈ E (n - 2) := fun n x hx => by
    have hHx : H x = (n : k) • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    have h := congrArg (fun f : Module.End k V => f x) hrel.2.1
    change H (Y x) - Y (H x) = -(2 : k) • Y x at h
    rw [hHx, map_smul] at h
    show H (Y x) - ((n - 2 : ℤ) : k) • Y x = 0
    rw [Int.cast_sub, Int.cast_ofNat, sub_smul]
    calc H (Y x) - ((n : k) • Y x - (2 : k) • Y x)
        = (H (Y x) - (n : k) • Y x) + (2 : k) • Y x := by abel
      _ = -(2 : k) • Y x + (2 : k) • Y x := by rw [h]
      _ = 0 := by simp
  have hbot : ∃ a : ℤ, ∀ j ≤ a, W j = ⊥ := by
    by_cases hSne : S.Nonempty
    · refine ⟨S.min' hSne - 1, fun j hj => eq_bot_iff.mpr (iSup₂_le fun n hn => ?_)⟩
      change E n ≤ ⊥
      rw [hE_zero_of_not_mem n (fun h => by have := Finset.min'_le S n h; omega)]
    · refine ⟨0, fun j _ => eq_bot_iff.mpr (iSup₂_le fun n _ => ?_)⟩
      change E n ≤ ⊥
      rw [hE_zero_of_not_mem n (fun h => hSne ⟨n, h⟩)]
  have htop : ∃ b : ℤ, ∀ j ≥ b, W j = ⊤ := by
    by_cases hSne : S.Nonempty
    · refine ⟨S.max' hSne, fun j hj => eq_top_iff.mpr ?_⟩
      rw [← hdiag]; refine iSup_le fun n => ?_
      by_cases hn : n ∈ S
      · exact le_iSup₂_of_le n ((Finset.le_max' S n hn).trans hj) le_rfl
      · rw [hE_zero_of_not_mem n hn]; exact bot_le
    · refine ⟨0, fun j _ => eq_top_iff.mpr ?_⟩
      rw [← hdiag]; refine iSup_le fun n => ?_
      rw [hE_zero_of_not_mem n (fun h => hSne ⟨n, h⟩)]; exact bot_le
  have hshift : ∀ j : ℤ, (W j).map Y ≤ W (j - 2) := fun j => by
    change Submodule.map Y (⨆ (n : ℤ) (_ : n ≤ j), E n) ≤ _
    rw [Submodule.map_iSup]; refine iSup_le fun n => ?_
    rw [Submodule.map_iSup]; refine iSup_le fun hn => ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.mem_iSup_of_mem (n - 2) (Submodule.mem_iSup_of_mem (by omega) (hY_E n x hx))
  -- Internal direct sum V = ⨁_{n ∈ S} E n gives gr W j ≃ₗ[k] E j.
  have hindep : iSupIndep E := by
    have heig := Module.End.eigenspaces_iSupIndep H
    have hsub : ∀ n : ℤ, E n = Module.End.eigenspace H (n : k) := fun n => by
      ext x; simp [E, sub_eq_zero]
    have h : iSupIndep (fun n : ℤ => Module.End.eigenspace H (n : k)) := heig.comp Int.cast_injective
    simpa only [← hsub] using h
  have hint_E : DirectSum.IsInternal (fun n : S => E n.1) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨hindep.comp Subtype.val_injective, by
        rw [eq_top_iff, ← hdiag]; refine iSup_le fun n => ?_
        by_cases hn : n ∈ S
        · exact le_iSup (fun m : S => E m.1) ⟨n, hn⟩
        · rw [hE_zero_of_not_mem n hn]; exact bot_le⟩
  let eE := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun n : S => E n.1)) hint_E
  have hcomp_eq : ∀ (j : ℤ) (x : V), x ∈ W j ↔ ∀ n : S, ¬ (n.1 ≤ j) → eE.symm x n = 0 := by
    intro j x; constructor
    · intro hx
      let T : Submodule k V :=
        { carrier := {y | ∀ n : S, ¬ (n.1 ≤ j) → eE.symm y n = 0}
          zero_mem' := fun _ _ => by simp
          add_mem' := fun ha hb n hn => by
            show eE.symm (_ + _) n = 0; rw [map_add, DirectSum.add_apply, ha n hn, hb n hn, add_zero]
          smul_mem' := fun c _ ha n hn => by
            show eE.symm (c • _) n = 0; rw [map_smul, DirectSum.smul_apply, ha n hn, smul_zero] }
      have hle : W j ≤ T := iSup₂_le fun m hm y hy n hn => by
        by_cases hmS : m ∈ S
        · let ms : S := ⟨m, hmS⟩
          have heq : eE.symm y = DirectSum.of (fun t : S => E t.1) ms ⟨y, hy⟩ :=
            eE.injective (by
              rw [eE.apply_symm_apply]
              change y = DirectSum.coeLinearMap (fun t : S => E t.1) _
              rw [DirectSum.coeLinearMap_of])
          have hne : n ≠ ms := fun h => hn (h ▸ hm)
          rw [heq, DirectSum.of_eq_of_ne ms n _ hne]
        · change y ∈ E m at hy; rw [hE_zero_of_not_mem m hmS] at hy; simp [show y = 0 from hy]
      exact hle hx
    · intro hx
      have hdecomp : x = ∑ n : S, (eE.symm x n : V) := by
        have h1 : eE.symm x = ∑ n : S, DirectSum.of (fun m : S => E m.1) n (eE.symm x n) := by
          ext n; simp [DirectSum.sum_apply, DirectSum.of_apply]
        conv_lhs => rw [← eE.apply_symm_apply x, h1]
        change DirectSum.coeLinearMap (fun n : S => E n.1) _ = _
        rw [map_sum]; simp [DirectSum.coeLinearMap_of]
      rw [hdecomp]
      refine Submodule.sum_mem _ fun n _ => ?_
      by_cases hle : n.1 ≤ j
      · exact Submodule.mem_iSup_of_mem n.1 (Submodule.mem_iSup_of_mem hle (eE.symm x n).2)
      · rw [hx n hle]; exact Submodule.zero_mem _
  have hgr_eq_E : ∀ (j : ℤ), ∃ φ : gr W j ≃ₗ[k] E j,
      ∀ x : W j, ∃ r : E j, φ (grMk W j x) = r ∧ x.1 - r.1 ∈ W (j - 1) := by
    intro j
    let proj : W j →ₗ[k] E j :=
      { toFun := fun x =>
          if hjS : j ∈ S then eE.symm x.1 ⟨j, hjS⟩ else 0
        map_add' := fun x y => by
          by_cases hjS : j ∈ S
          · simp [hjS, map_add, DirectSum.add_apply]
          · simp [hjS]
        map_smul' := fun c x => by
          by_cases hjS : j ∈ S
          · simp [hjS, map_smul, DirectSum.smul_apply]
          · simp [hjS] }
    have hker_proj : LinearMap.ker proj = (W (j - 1)).comap (W j).subtype := by
      ext x; simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · intro h0
        rw [hcomp_eq (j - 1)]
        intro n hn
        by_cases heq : n.1 = j
        · have hjS : j ∈ S := heq ▸ n.2
          have : (⟨j, hjS⟩ : S) = n := Subtype.ext heq.symm
          rw [← this]; simpa [proj, hjS] using congrArg Subtype.val h0
        · exact (hcomp_eq j x.1).mp x.2 n (by omega)
      · intro hmem
        apply Subtype.ext
        by_cases hjS : j ∈ S
        · simpa [proj, hjS] using congrArg Subtype.val ((hcomp_eq (j - 1) x.1).mp hmem ⟨j, hjS⟩ (by change ¬ j ≤ j - 1; omega))
        · simp [proj, hjS]
    have hsurj_proj : Function.Surjective proj := fun r => by
      by_cases hjS : j ∈ S
      · refine ⟨⟨r.1, Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem le_rfl r.2)⟩, ?_⟩
        have heq : eE.symm r.1 = DirectSum.of (fun t : S => E t.1) ⟨j, hjS⟩ r :=
          eE.injective (by
            rw [eE.apply_symm_apply]
            change r.1 = DirectSum.coeLinearMap (fun t : S => E t.1) _
            rw [DirectSum.coeLinearMap_of])
        simp [proj, hjS, heq]
      · refine ⟨0, Subtype.ext ?_⟩
        have hr0 : r.1 = 0 := by
          have h : r.1 ∈ E j := r.2
          exact (Submodule.mem_bot k).mp (hE_zero_of_not_mem j hjS ▸ h)
        simp [proj, hjS, hr0]
    let φ : gr W j ≃ₗ[k] E j :=
      (Submodule.quotEquivOfEq _ _ hker_proj.symm).trans
        (LinearMap.quotKerEquivOfSurjective proj hsurj_proj)
    refine ⟨φ, fun x => ⟨proj x, ?_, ?_⟩⟩
    · simp [φ, grMk]
    · have : x.1 - (proj x).1 ∈ W (j - 1) := by
        rw [hcomp_eq]; intro n hn
        by_cases heq : n.1 = j
        · have hjS : j ∈ S := heq ▸ n.2
          have hns : (⟨j, hjS⟩ : S) = n := Subtype.ext heq.symm
          have hpx : eE.symm (proj x).1 = DirectSum.of (fun t : S => E t.1) ⟨j, hjS⟩ (proj x) :=
            eE.injective (by
              rw [eE.apply_symm_apply]
              change (proj x).1 = DirectSum.coeLinearMap (fun t : S => E t.1) _
              rw [DirectSum.coeLinearMap_of])
          rw [map_sub, DirectSum.sub_apply, hpx, ← hns, DirectSum.of_eq_same]
          simp [proj, hjS]
        · have hx0 : eE.symm x.1 n = 0 := (hcomp_eq j x.1).mp x.2 n (by omega)
          have hpx0 : eE.symm (proj x).1 n = 0 := by
            by_cases hjS : j ∈ S
            · have hpx : eE.symm (proj x).1 = DirectSum.of (fun t : S => E t.1) ⟨j, hjS⟩ (proj x) :=
                eE.injective (by
                  rw [eE.apply_symm_apply]
                  change (proj x).1 = DirectSum.coeLinearMap (fun t : S => E t.1) _
                  rw [DirectSum.coeLinearMap_of])
              rw [hpx, DirectSum.of_eq_of_ne ⟨j, hjS⟩ n _ (fun h => heq (congrArg Subtype.val h))]
            · simp [proj, hjS]
          rw [map_sub, DirectSum.sub_apply, hx0, hpx0, sub_self]
      exact this
  -- Sorry placeholder removed in next edit when we check the Y^m sign line above
  have hbij : ∀ m : ℕ, Function.Bijective (grPow Y W hshift (m : ℤ) m) := by
    intro m
    -- Check Y^m : E m → E (-m) is bijective by base change to K, where V_K = ⨁ C_t!
    let EK : ℤ → Submodule K (K ⊗[k] V) := fun n =>
      LinearMap.ker (HK - (n : K) • (1 : Module.End K (K ⊗[k] V)))
    have hY_pow_E : ∀ (r : ℕ) (n : ℤ) (x : V), x ∈ E n → (Y ^ r) x ∈ E (n - 2 * r) := by
      intro r; induction r with
      | zero => intro n x hx; simpa using hx
      | succ r ih =>
        intro n x hx
        rw [pow_succ', Module.End.mul_apply]
        have := hY_E (n - 2 * r) _ (ih n x hx)
        convert this using 2; push_cast; ring
    have hYm_E_mem : ∀ x : E (m : ℤ), (Y ^ m) x.1 ∈ E (-(m : ℤ)) := fun x => by
      have h := hY_pow_E m (m : ℤ) x.1 x.2
      have hm : (m : ℤ) - 2 * (m : ℤ) = -(m : ℤ) := by ring
      rwa [hm] at h
    have hYm_E_bij : Function.Bijective
        (fun x : E (m : ℤ) => (⟨(Y ^ m) x.1, hYm_E_mem x⟩ : E (-(m : ℤ)))) := by
      -- Over K, YK^m : EK m → EK (-m) is bijective on each cyclic block C_t.
      let C : Fin s → Submodule K (K ⊗[k] V) := fun t =>
        Submodule.span K (Set.range fun r : Fin (d t) => (YK ^ (r : ℕ)) (v t))
      have hsupK : (⨆ t : Fin s, C t) = ⊤ :=
        ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top C).mp hint).2
      have hY_pow_EK : ∀ (r : ℕ) (n : ℤ) (x : K ⊗[k] V), x ∈ EK n → (YK ^ r) x ∈ EK (n - 2 * r) := by
        intro r; induction r with
        | zero => intro n x hx; simpa using hx
        | succ r ih =>
          intro n x hx
          have h := congrArg (fun f : Module.End K (K ⊗[k] V) => f ((YK ^ r) x)) hrelK.2.1
          change HK (YK ((YK ^ r) x)) - YK (HK ((YK ^ r) x)) = -(2 : K) • YK ((YK ^ r) x) at h
          have hprev : HK ((YK ^ r) x) = ((n - 2 * r : ℤ) : K) • (YK ^ r) x :=
            sub_eq_zero.mp (LinearMap.mem_ker.mp (ih n x hx))
          rw [hprev, map_smul] at h
          rw [pow_succ', Module.End.mul_apply]
          show HK (YK ((YK ^ r) x)) - ((n - 2 * (r + 1 : ℕ) : ℤ) : K) • YK ((YK ^ r) x) = 0
          have hc : ((n - 2 * (r + 1 : ℕ) : ℤ) : K) = ((n - 2 * r : ℤ) : K) - 2 := by
            push_cast; ring
          rw [hc]
          have hsub : (((n - 2 * r : ℤ) : K) - 2) • YK ((YK ^ r) x) =
              ((n - 2 * r : ℤ) : K) • YK ((YK ^ r) x) - (2 : K) • YK ((YK ^ r) x) :=
            sub_smul (R := K) ((n - 2 * r : ℤ) : K) (2 : K) (YK ((YK ^ r) x))
          rw [hsub]
          calc HK (YK ((YK ^ r) x)) - (((n - 2 * r : ℤ) : K) • YK ((YK ^ r) x) - (2 : K) • YK ((YK ^ r) x))
              = (HK (YK ((YK ^ r) x)) - ((n - 2 * r : ℤ) : K) • YK ((YK ^ r) x)) + (2 : K) • YK ((YK ^ r) x) := by abel
            _ = -(2 : K) • YK ((YK ^ r) x) + (2 : K) • YK ((YK ^ r) x) := by rw [h]
            _ = 0 := by rw [← add_smul, neg_add_cancel, zero_smul]
      let eK := LinearEquiv.ofBijective (DirectSum.coeLinearMap C) hint
      have hdecompK : ∀ z : K ⊗[k] V, z = ∑ t : Fin s, (eK.symm z t : K ⊗[k] V) := fun z => by
        have h1 : eK.symm z = ∑ t : Fin s, DirectSum.of (fun t => C t) t (eK.symm z t) := by
          ext t; simp [DirectSum.sum_apply, DirectSum.of_apply]
        conv_lhs => rw [← eK.apply_symm_apply z, h1]
        change DirectSum.coeLinearMap C _ = _
        rw [map_sum]; simp [DirectSum.coeLinearMap_of]
      have hmem_EK_t : ∀ (n : ℤ) (z : K ⊗[k] V), z ∈ EK n ↔ ∀ t : Fin s, (eK.symm z t : K ⊗[k] V) ∈ EK n := by
        intro n z; constructor
        · intro hz
          have hinvC : ∀ t : Fin s, (C t).map HK ≤ C t := fun t => by
            rintro _ ⟨w, hw, rfl⟩
            induction hw using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨r, rfl⟩; rw [hY_eigK t r]
              exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
            | zero => simp
            | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
            | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
          have hH_comp : ∀ t : Fin s, eK.symm (HK z) t = ⟨HK (eK.symm z t : K ⊗[k] V), hinvC t ⟨_, (eK.symm z t).2, rfl⟩⟩ := by
            have hHz : HK z = eK (∑ t : Fin s, DirectSum.of (fun t => C t) t
                ⟨HK (eK.symm z t : K ⊗[k] V), hinvC t ⟨_, (eK.symm z t).2, rfl⟩⟩) := by
              conv_lhs => rw [hdecompK z, map_sum]
              change _ = DirectSum.coeLinearMap C _
              rw [map_sum]; congr 1; ext t; simp [DirectSum.coeLinearMap_of]
            intro t; rw [hHz, eK.symm_apply_apply]; simp [DirectSum.sum_apply, DirectSum.of_apply]
          intro t
          have hHz_eq : HK z = (n : K) • z := sub_eq_zero.mp hz
          have ht := congrArg (fun w => (eK.symm w t : K ⊗[k] V)) hHz_eq
          rw [hH_comp t, map_smul, DirectSum.smul_apply, SetLike.val_smul] at ht
          exact sub_eq_zero.mpr ht
        · intro ht
          rw [hdecompK z]
          exact Submodule.sum_mem _ fun t _ => ht t
      -- On each C t, YK^m is bijective from (EK m ⊓ C t) to (EK (-m) ⊓ C t).
      have hsingle_bij : ∀ (t : Fin s),
          (∀ z : K ⊗[k] V, z ∈ EK (m : ℤ) → z ∈ C t → (YK ^ m) z = 0 → z = 0) ∧
          (∀ w : K ⊗[k] V, w ∈ EK (-(m : ℤ)) → w ∈ C t →
            ∃ z : K ⊗[k] V, z ∈ EK (m : ℤ) ∧ z ∈ C t ∧ (YK ^ m) z = w) := by
        intro t
        let bt := Module.Basis.span (hlin t)
        have hbt_val : ∀ r : Fin (d t), (bt r : K ⊗[k] V) = (YK ^ (r : ℕ)) (v t) := fun r => by
          simp [bt, Module.Basis.span_apply]
        have hcoord : ∀ (n : ℤ) (z : C t), z.1 ∈ EK n →
            ∀ r : Fin (d t), (d t : ℤ) - 1 - 2 * (r : ℤ) ≠ n → bt.repr z r = 0 := by
          intro n z hz r hne
          have h0 : HK z.1 = (n : K) • z.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp hz)
          have hzeq : z.1 = ∑ j : Fin (d t), bt.repr z j • (YK ^ (j : ℕ)) (v t) := by
            have hsr := congrArg Subtype.val (bt.sum_repr z)
            rw [AddSubmonoidClass.coe_finsetSum] at hsr
            simpa [hbt_val] using hsr.symm
          have hdiff : ∑ j : Fin (d t),
              (((((d t : ℤ) - 1 - 2 * (j : ℤ) : ℤ) : K) - (n : K)) * bt.repr z j) •
              (YK ^ (j : ℕ)) (v t) = 0 := by
            have h1 : HK z.1 - (n : K) • z.1 = 0 := sub_eq_zero.mpr h0
            rw [hzeq, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
            convert h1 using 2; rename_i j _
            rw [map_smul, hY_eigK t j, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
          have hli := Fintype.linearIndependent_iff.mp (hlin t) _ hdiff r
          exact (mul_eq_zero.mp hli).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hne))
        have hC_Y : ∀ r : ℕ, (YK ^ r) (v t) ∈ C t := fun r => by
          by_cases hlt : r < d t
          · exact Submodule.subset_span ⟨⟨r, hlt⟩, rfl⟩
          · have heq : r = (r - d t) + d t := by omega
            rw [heq, pow_add, Module.End.mul_apply, hYd t, map_zero]; exact Submodule.zero_mem _
        constructor
        · intro z hz hzC hYz
          have hzeq : z = ∑ j : Fin (d t), bt.repr ⟨z, hzC⟩ j • (YK ^ (j : ℕ)) (v t) := by
            have hsr := congrArg Subtype.val (bt.sum_repr ⟨z, hzC⟩)
            rw [AddSubmonoidClass.coe_finsetSum] at hsr
            simpa [hbt_val] using hsr.symm
          by_cases hex : ∃ r0 : Fin (d t), (d t : ℤ) - 1 - 2 * (r0 : ℤ) = (m : ℤ)
          · obtain ⟨r0, hr0⟩ := hex
            have hr0lt := r0.isLt
            have hsingle_z : z = bt.repr ⟨z, hzC⟩ r0 • (YK ^ (r0 : ℕ)) (v t) := by
              conv_lhs => rw [hzeq]
              rw [Finset.sum_eq_single r0]
              · intro j _ hj
                rw [hcoord (m : ℤ) ⟨z, hzC⟩ hz j (fun h => hj (Fin.ext (by omega))), zero_smul]
              · simp
            rw [hsingle_z, map_smul, ← Module.End.mul_apply, ← pow_add] at hYz
            have hlt : m + (r0 : ℕ) < d t := by omega
            have hne : (YK ^ (m + (r0 : ℕ))) (v t) ≠ 0 :=
              (hlin t).ne_zero ⟨m + (r0 : ℕ), hlt⟩
            rw [hsingle_z, (smul_eq_zero.mp hYz).resolve_right hne, zero_smul]
          · rw [hzeq]
            exact Finset.sum_eq_zero fun j _ => by
              rw [hcoord (m : ℤ) ⟨z, hzC⟩ hz j (fun h => hex ⟨j, h⟩), zero_smul]
        · intro w hw hwC
          have hweq : w = ∑ j : Fin (d t), bt.repr ⟨w, hwC⟩ j • (YK ^ (j : ℕ)) (v t) := by
            have hsr := congrArg Subtype.val (bt.sum_repr ⟨w, hwC⟩)
            rw [AddSubmonoidClass.coe_finsetSum] at hsr
            simpa [hbt_val] using hsr.symm
          by_cases hex : ∃ r1 : Fin (d t), (d t : ℤ) - 1 - 2 * (r1 : ℤ) = -(m : ℤ)
          · obtain ⟨r1, hr1⟩ := hex
            have hr1lt := r1.isLt
            have hsingle_w : w = bt.repr ⟨w, hwC⟩ r1 • (YK ^ (r1 : ℕ)) (v t) := by
              conv_lhs => rw [hweq]
              rw [Finset.sum_eq_single r1]
              · intro j _ hj
                rw [hcoord (-(m : ℤ)) ⟨w, hwC⟩ hw j (fun h => hj (Fin.ext (by omega))), zero_smul]
              · simp
            let r0 : Fin (d t) := ⟨(r1 : ℕ) - m, by omega⟩
            refine ⟨bt.repr ⟨w, hwC⟩ r1 • (YK ^ (r0 : ℕ)) (v t), ?_, ?_, ?_⟩
            · apply Submodule.smul_mem
              show HK ((YK ^ (r0 : ℕ)) (v t)) - ((m : ℤ) : K) • (YK ^ (r0 : ℕ)) (v t) = 0
              rw [hY_eigK t r0, show (d t : ℤ) - 1 - 2 * (r0 : ℤ) = (m : ℤ) by
                dsimp only [r0]; omega, sub_self]
            · exact Submodule.smul_mem _ _ (hC_Y r0)
            · conv_rhs => rw [hsingle_w]
              rw [map_smul, ← Module.End.mul_apply, ← pow_add,
                  show m + (r0 : ℕ) = (r1 : ℕ) by dsimp only [r0]; omega]
          · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
            rw [map_zero, hweq]
            exact (Finset.sum_eq_zero fun j _ => by
              rw [hcoord (-(m : ℤ)) ⟨w, hwC⟩ hw j (fun h => hex ⟨j, h⟩), zero_smul]).symm
      have hinvY : ∀ t : Fin s, (C t).map YK ≤ C t := fun t => by
        rintro _ ⟨w, hw, rfl⟩
        induction hw using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨r, rfl⟩
          rw [← Module.End.mul_apply, ← pow_succ']
          by_cases hlt : (r : ℕ) + 1 < d t
          · exact Submodule.subset_span ⟨⟨(r : ℕ) + 1, hlt⟩, rfl⟩
          · rw [show (r : ℕ) + 1 = d t by omega, hYd t]; exact Submodule.zero_mem _
        | zero => simp
        | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
      have hY_comp : ∀ (r : ℕ) (z : K ⊗[k] V) (t : Fin s),
          (eK.symm ((YK ^ r) z) t : K ⊗[k] V) = (YK ^ r) (eK.symm z t : K ⊗[k] V) := fun r => by
        induction r with
        | zero => intro _ _; rfl
        | succ r ihr =>
          intro z t
          have h1 : ∀ u : K ⊗[k] V, (eK.symm (YK u) t : K ⊗[k] V) = YK (eK.symm u t : K ⊗[k] V) := fun u => by
            have hYu : YK u = eK (∑ j : Fin s, DirectSum.of (fun j => C j) j
                ⟨YK (eK.symm u j : K ⊗[k] V), hinvY j ⟨_, (eK.symm u j).2, rfl⟩⟩) := by
              conv_lhs => rw [hdecompK u, map_sum]
              change _ = DirectSum.coeLinearMap C _
              rw [map_sum]; congr 1; ext j; simp [DirectSum.coeLinearMap_of]
            rw [hYu, eK.symm_apply_apply]; simp [DirectSum.sum_apply, DirectSum.of_apply]
          rw [pow_succ', Module.End.mul_apply, h1, ihr, ← Module.End.mul_apply, ← pow_succ']
      -- Now deduce injectivity of Y^m : E m → E (-m) and equality of dimensions via base change!
      have hinj_E : Function.Injective (fun x : E (m : ℤ) =>
          (⟨(Y ^ m) x.1, hYm_E_mem x⟩ : E (-(m : ℤ)))) := by
        intro x y hxy
        apply Subtype.ext; apply sub_eq_zero.mp; apply hinj_bc
        have hdiff_E : x.1 - y.1 ∈ E (m : ℤ) := (E (m : ℤ)).sub_mem x.2 y.2
        have hdiff_0 : (Y ^ m) (x.1 - y.1) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
        have hpow_bc : ∀ (r : ℕ) (u : V), (YK ^ r) ((1 : K) ⊗ₜ[k] u) = (1 : K) ⊗ₜ[k] ((Y ^ r) u) := fun r => by
          induction r with
          | zero => intro _; rfl
          | succ r ihr =>
            intro u; rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ihr]; simp [YK]
        have hz_E : (1 : K) ⊗ₜ[k] (x.1 - y.1) ∈ EK (m : ℤ) := by
          show HK ((1 : K) ⊗ₜ[k] (x.1 - y.1)) - ((m : ℤ) : K) • ((1 : K) ⊗ₜ[k] (x.1 - y.1)) = 0
          rw [show HK ((1 : K) ⊗ₜ[k] (x.1 - y.1)) = (1 : K) ⊗ₜ[k] (H (x.1 - y.1)) by simp [HK],
              show H (x.1 - y.1) = ((m : ℤ) : k) • (x.1 - y.1) from sub_eq_zero.mp (LinearMap.mem_ker.mp hdiff_E),
              TensorProduct.tmul_smul, ← algebraMap_smul K]
          simp
        have hz0 : (1 : K) ⊗ₜ[k] (x.1 - y.1) = 0 := by
          rw [hdecompK ((1 : K) ⊗ₜ[k] (x.1 - y.1))]
          refine Finset.sum_eq_zero fun t _ => (hsingle_bij t).1 _
            ((hmem_EK_t (m : ℤ) _).mp hz_E t) (eK.symm _ t).2 ?_
          rw [← hY_comp, hpow_bc, hdiff_0, TensorProduct.tmul_zero, map_zero, DirectSum.zero_apply]
          rfl
        simpa using hz0
      have hfin_eq : Module.finrank k (E (m : ℤ)) = Module.finrank k (E (-(m : ℤ))) := by
        -- For every n : ℤ, finrank_k (E n) ≤ finrank_K (EK n) by injecting a basis of E n into EK n.
        have hle_bc : ∀ n : ℤ, Module.finrank k (E n) ≤ Module.finrank K (EK n) := fun n => by
          let b := Module.finBasis k (E n)
          let f : Fin (Module.finrank k (E n)) → EK n := fun i =>
            ⟨(1 : K) ⊗ₜ[k] (b i : V), by
              show HK ((1 : K) ⊗ₜ[k] (b i : V)) - (n : K) • ((1 : K) ⊗ₜ[k] (b i : V)) = 0
              rw [show HK ((1 : K) ⊗ₜ[k] (b i : V)) = (1 : K) ⊗ₜ[k] (H (b i : V)) by simp [HK],
                  show H (b i : V) = (n : k) • (b i : V) from sub_eq_zero.mp (LinearMap.mem_ker.mp (b i).2),
                  TensorProduct.tmul_smul, ← algebraMap_smul K]
              simp⟩
          have hli : LinearIndependent K (fun i => (f i : K ⊗[k] V)) := by
            rw [Fintype.linearIndependent_iff]
            intro g hgV
            let bV := Module.finBasis k V
            have hliV := (bV.baseChange K).linearIndependent
            -- Directly use coordinates of a dual basis on V extended to K ⊗[k] V!
            intro i
            let φ : Module.Dual k V :=
              (b.coord i).comp ((E n).projectionOnto _ (Submodule.exists_isCompl (E n)).choose_spec)
            have hφb : ∀ j, φ (b j : V) = if j = i then 1 else 0 := fun j => by
              simp [φ, Submodule.projectionOnto_apply_left, Module.Basis.coord_apply,
                Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
            let ridK : K ⊗[k] k →ₗ[K] K := (TensorProduct.AlgebraTensorModule.rid k K K).toLinearMap
            have heval := congrArg (ridK ∘ₗ φ.baseChange K) hgV
            simp only [map_sum, map_smul, map_zero, LinearMap.comp_apply,
              LinearMap.baseChange_tmul, f, ridK, LinearEquiv.coe_coe,
              TensorProduct.AlgebraTensorModule.rid_tmul, hφb] at heval
            simpa using heval
          have hli' : LinearIndependent K f := hli.of_comp (EK n).subtype
          simpa [Fintype.card_fin] using hli'.fintype_card_le_finrank
        -- Every EK n for n ∉ S vanishes, and ∑_{n ∈ S} finrank_K (EK n) = finrank_K (K ⊗ V) = finrank_k V = ∑_{n ∈ S} finrank_k (E n).
        have hEK_zero : ∀ n : ℤ, n ∉ S → EK n = ⊥ := fun n hn => by
          refine eq_bot_iff.mpr fun z hz => (Submodule.mem_bot K).mpr ?_
          have hPz : Polynomial.aeval HK (P.map (algebraMap k K)) z =
              ((P.map (algebraMap k K)).eval (n : K)) • z := by
            have : ∀ p : Polynomial K, Polynomial.aeval HK p z = (p.eval (n : K)) • z := fun p => by
              induction p using Polynomial.induction_on' with
              | add p q hp hq => simp [hp, hq, add_smul]
              | monomial r c =>
                have hHz : HK z = (n : K) • z := sub_eq_zero.mp (LinearMap.mem_ker.mp hz)
                have hpow : ∀ l : ℕ, (HK ^ l) z = ((n : K) ^ l) • z := fun l => by
                  induction l with
                  | zero => simp
                  | succ l ihl => rw [pow_succ', Module.End.mul_apply, ihl, map_smul, hHz, smul_smul, mul_comm, ← pow_succ']
                simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, hpow, smul_smul,
                  Algebra.algebraMap_eq_smul_one]
            exact this _
          rw [hP_HK] at hPz
          have hPne : (P.map (algebraMap k K)).eval (n : K) ≠ 0 := by
            rw [Polynomial.map_prod, Polynomial.eval_prod]
            refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
            rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_intCast,
                Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            exact sub_ne_zero.mpr (Int.cast_injective.ne (fun (h : n = r) => hn (h ▸ hr)))
          exact (smul_eq_zero.mp hPz.symm).resolve_left hPne
        have hsum_E : ∑ n ∈ S, Module.finrank k (E n) = Module.finrank k V := by
          rw [← eE.finrank_eq]
          let eqv : (DirectSum S fun n => E n.1) ≃ₗ[k] (∀ n : S, E n.1) :=
            DirectSum.linearEquivFunOnFintype k S (fun n => E n.1)
          rw [eqv.finrank_eq, Module.finrank_pi_fintype, ← Finset.sum_coe_sort S]
        have hsum_EK : ∑ n ∈ S, Module.finrank K (EK n) = Module.finrank K (K ⊗[k] V) := by
          have hsupK' : (⨆ n : S, EK n.1) = ⊤ := by
            rw [eq_top_iff, ← (show (⨆ t : Fin s, C t) = ⊤ from hsupK)]
            refine iSup_le fun t => Submodule.span_le.mpr ?_
            rintro _ ⟨r, rfl⟩
            exact le_iSup (fun n : S => EK n.1) ⟨(d t : ℤ) - 1 - 2 * (r : ℤ), hmem_S_of t r⟩
              (sub_eq_zero.mpr (hY_eigK t r))
          have hindK' : iSupIndep (fun n : S => EK n.1) := by
            have hsub : ∀ n : S, EK n.1 = Module.End.eigenspace HK (n.1 : K) := fun n => by
              ext w; simp [EK, sub_eq_zero]
            have h := (Module.End.eigenspaces_iSupIndep HK).comp
              (fun (a b : S) (h : (a.1 : K) = (b.1 : K)) => Subtype.ext (Int.cast_injective h))
            have heq : (fun n : S => EK n.1) = (Module.End.eigenspace HK ∘ fun n : S => (n.1 : K)) := by
              funext n; exact hsub n
            rw [heq]; exact h
          have hintK' : DirectSum.IsInternal (fun n : S => EK n.1) :=
            (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨hindK', hsupK'⟩
          let : ∀ n : S, AddCommGroup (EK n.1) := fun n => Submodule.addCommGroup (EK n.1)
          rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun n : S => EK n.1)) hintK').finrank_eq]
          let eqv : (DirectSum S fun n => EK n.1) ≃ₗ[K] (∀ n : S, EK n.1) :=
            DirectSum.linearEquivFunOnFintype K S (fun n => EK n.1)
          rw [eqv.finrank_eq, Module.finrank_pi_fintype, ← Finset.sum_coe_sort S]
        have hfinV_eq : Module.finrank k V = Module.finrank K (K ⊗[k] V) := by
          rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul]
        have hfin_eq_all : ∀ n : ℤ, Module.finrank k (E n) = Module.finrank K (EK n) := fun n => by
          by_cases hn : n ∈ S
          · have hsum_eq : ∑ r ∈ S, Module.finrank k (E r) = ∑ r ∈ S, Module.finrank K (EK r) := by
              rw [hsum_E, hsum_EK, hfinV_eq]
            exact (Finset.sum_eq_sum_iff_of_le (fun r _ => hle_bc r)).mp hsum_eq n hn
          · rw [hE_zero_of_not_mem n hn, hEK_zero n hn, finrank_bot, finrank_bot]
        rw [hfin_eq_all (m : ℤ), hfin_eq_all (-(m : ℤ))]
        have hYm_EK_mem : ∀ z : EK (m : ℤ), (YK ^ m) z.1 ∈ EK (-(m : ℤ)) := fun z => by
          have h := hY_pow_EK m (m : ℤ) z.1 z.2
          have hm : (m : ℤ) - 2 * (m : ℤ) = -(m : ℤ) := by ring
          rwa [hm] at h
        have hbijK : Function.Bijective (fun z : EK (m : ℤ) =>
            (⟨(YK ^ m) z.1, hYm_EK_mem z⟩ : EK (-(m : ℤ)))) := by
          constructor
          · intro a b hab; apply Subtype.ext; apply sub_eq_zero.mp
            rw [hdecompK (a.1 - b.1)]
            refine Finset.sum_eq_zero fun t _ => (hsingle_bij t).1 _
              ((hmem_EK_t (m : ℤ) _).mp ((EK (m : ℤ)).sub_mem a.2 b.2) t) (eK.symm _ t).2 ?_
            have h0 : (YK ^ m) (a.1 - b.1) = 0 := by
              rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hab)
            rw [← hY_comp, h0, map_zero, DirectSum.zero_apply]; rfl
          · intro b
            have hex : ∀ t : Fin s, ∃ z : K ⊗[k] V, z ∈ EK (m : ℤ) ∧ z ∈ C t ∧
                (YK ^ m) z = (eK.symm b.1 t : K ⊗[k] V) := fun t =>
              (hsingle_bij t).2 _ ((hmem_EK_t (-(m : ℤ)) _).mp b.2 t) (eK.symm b.1 t).2
            choose z hzE _ hzY using hex
            refine ⟨⟨∑ t : Fin s, z t, Submodule.sum_mem _ fun t _ => hzE t⟩, Subtype.ext ?_⟩
            show (YK ^ m) (∑ t : Fin s, z t) = b.1
            rw [map_sum]; conv_rhs => rw [hdecompK b.1]
            exact Finset.sum_congr rfl fun t _ => hzY t
        exact (LinearEquiv.ofBijective
          { toFun := fun z => ⟨(YK ^ m) z.1, hYm_EK_mem z⟩
            map_add' := fun a b => Subtype.ext (map_add _ _ _)
            map_smul' := fun c a => Subtype.ext (map_smul _ _ _) } hbijK).finrank_eq
      let fE_neg : E (m : ℤ) →ₗ[k] E (-(m : ℤ)) :=
        { toFun := fun x => ⟨(Y ^ m) x.1, hYm_E_mem x⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      exact ⟨hinj_E, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp (show Function.Injective fE_neg from hinj_E)⟩
    obtain ⟨φ1, hφ1⟩ := hgr_eq_E (m : ℤ)
    obtain ⟨φ2, hφ2⟩ := hgr_eq_E ((m : ℤ) - 2 * m)
    -- Show φ2 ∘ grPow ∘ φ1⁻¹ matches Y^m : E m → E (-m).
    let fE : E (m : ℤ) →ₗ[k] E ((m : ℤ) - 2 * m) :=
      { toFun := fun x => ⟨(Y ^ m) x.1, hY_pow_E m (m : ℤ) x.1 x.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    have hfE_bij : Function.Bijective fE := by
      let ec : E (-(m : ℤ)) ≃ₗ[k] E ((m : ℤ) - 2 * m) :=
        LinearEquiv.ofEq _ _ (congrArg E (by ring))
      exact ec.bijective.comp hYm_E_bij
    have hcomm : φ2.toLinearMap.comp ((grPow Y W hshift (m : ℤ) m).comp φ1.symm.toLinearMap) = fE := by
      apply LinearMap.ext; intro r
      obtain ⟨x, hx⟩ := grMk_surjective W (m : ℤ) (φ1.symm r)
      obtain ⟨r', hr', hdiff⟩ := hφ1 x
      have hr'_eq : r' = r := by rw [← hr', hx, φ1.apply_symm_apply]
      subst r'
      have hmk : grMk W (m : ℤ) ⟨r.1, Submodule.mem_iSup_of_mem (m : ℤ) (Submodule.mem_iSup_of_mem le_rfl r.2)⟩ = φ1.symm r := by
        rw [← hx, ← sub_eq_zero, ← map_sub, grMk_eq_zero_iff]
        have := (W ((m : ℤ) - 1)).neg_mem hdiff
        simpa [hx, sub_eq_add_neg, add_comm] using this
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hmk, grPow_grMk]
      have hr_mem : r.1 ∈ W (m : ℤ) := Submodule.mem_iSup_of_mem (m : ℤ) (Submodule.mem_iSup_of_mem le_rfl r.2)
      have hfE_mem : (fE r).1 ∈ W ((m : ℤ) - 2 * m) :=
        Submodule.mem_iSup_of_mem ((m : ℤ) - 2 * m) (Submodule.mem_iSup_of_mem le_rfl (fE r).2)
      obtain ⟨s', hs', hsdiff⟩ := hφ2 ⟨(Y ^ m) r.1, map_pow_le_of_shift Y W hshift (m : ℤ) m ⟨r.1, hr_mem, rfl⟩⟩
      rw [hs']
      apply Subtype.ext
      have hs'_eq : φ2 (grMk W ((m : ℤ) - 2 * m) ⟨(fE r).1, hfE_mem⟩) = fE r := by
        have hmk2 : grMk W ((m : ℤ) - 2 * m) ⟨(Y ^ m) r.1, map_pow_le_of_shift Y W hshift (m : ℤ) m ⟨r.1, hr_mem, rfl⟩⟩ =
            grMk W ((m : ℤ) - 2 * m) ⟨(fE r).1, hfE_mem⟩ := rfl
        rw [← hmk2, hs']
        have hdiff_s : s'.1 - (fE r).1 ∈ W (((m : ℤ) - 2 * m) - 1) := by
          have := (W (((m : ℤ) - 2 * m) - 1)).neg_mem hsdiff
          simpa [fE, sub_eq_add_neg, add_comm] using this
        have hcomp_s : ∀ n : S, ¬ (n.1 ≤ ((m : ℤ) - 2 * m) - 1) → eE.symm (s'.1 - (fE r).1) n = 0 :=
          (hcomp_eq _ _).mp hdiff_s
        -- Wait: both s' and fE r lie in E ((m : ℤ) - 2 * m), so their difference is 0!
        have hmem_E : s'.1 - (fE r).1 ∈ E ((m : ℤ) - 2 * m) := (E _).sub_mem s'.2 (fE r).2
        by_cases hS : ((m : ℤ) - 2 * m) ∈ S
        · have heq_s : eE.symm (s'.1 - (fE r).1) = DirectSum.of (fun t : S => E t.1) ⟨_, hS⟩ ⟨_, hmem_E⟩ :=
            eE.injective (by rw [eE.apply_symm_apply]; change _ = DirectSum.coeLinearMap _ _; rw [DirectSum.coeLinearMap_of])
          have h0 := hcomp_s ⟨_, hS⟩ (by change ¬ ((m : ℤ) - 2 * m) ≤ ((m : ℤ) - 2 * m) - 1; omega)
          rw [heq_s, DirectSum.of_eq_same] at h0
          exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val h0))
        · have hs0 : s'.1 = 0 := (Submodule.mem_bot k).mp (hE_zero_of_not_mem _ hS ▸ s'.2)
          have hf0 : (fE r).1 = 0 := (Submodule.mem_bot k).mp (hE_zero_of_not_mem _ hS ▸ (fE r).2)
          exact Subtype.ext (hs0.trans hf0.symm)
      have := congrArg Subtype.val (hs'.symm.trans hs'_eq)
      exact this
    have heq_map : grPow Y W hshift (m : ℤ) m =
        φ2.symm.toLinearMap.comp (fE.comp φ1.toLinearMap) := by
      apply LinearMap.ext; intro z; apply φ2.injective
      have := congrArg (fun g => g (φ1 z)) hcomm
      simpa using this
    rw [heq_map]
    exact φ2.symm.bijective.comp (hfE_bij.comp φ1.bijective)
  exact congrFun ((eq_monodromyWeightFiltration_iff Y hY W).mpr ⟨hmono, hbot, htop, hshift, hbij⟩).symm i

end Sl2Relations

section MainSl2AndTensor

variable {k V V₁ V₂ : Type*} [Field k]
  [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂]

/-- The `𝔰𝔩₂`-triple characterization of Deligne's monodromy weight filtration over an arbitrary
field `k` of characteristic `0` (Deligne, *Weil II*, §1.6.3; Bourbaki, *Lie*, Ch. VIII §1):
for any `IsSl2Triple` `(H, X, Y)` in `Module.End k V`, `H` is diagonalizable with integer
eigenvalues, `Y` is nilpotent, and the cumulative `H`-eigenspace filtration agrees with
`monodromyWeightFiltration Y hY`. -/
theorem sl2_weight_filtration_eq [CharZero k] [FiniteDimensional k V]
    {H X Y : Module.End k V}
    (ht : @IsSl2Triple (Module.End k V) LieRing.ofAssociativeRing H X Y) :
    (⨆ n : ℤ, LinearMap.ker (H - (n : k) • (1 : Module.End k V))) = ⊤ ∧
    IsNilpotent Y ∧
    ∀ (hY : IsNilpotent Y) (i : ℤ),
      monodromyWeightFiltration Y hY i = eigenspaceFiltration H i :=
  sl2_weight_filtration_eq_of_relations (satisfiesSl2Relations_of_isSl2Triple ht)

/-- Jacobson–Morozov theorem for `𝔤𝔩(V)`: every nilpotent endomorphism `N` on a
finite-dimensional vector space `V` embeds into an `𝔰𝔩₂`-triple `(H, X, N)` satisfying
`SatisfiesSl2Relations H X N` (over any field `k`), and when `N ≠ 0` and `CharZero k`,
`(H, X, N)` is a Mathlib `IsSl2Triple`. -/
theorem jacobson_morozov_gl [FiniteDimensional k V]
    {N : Module.End k V} (hN : IsNilpotent N) :
    ∃ (H X : Module.End k V), SatisfiesSl2Relations H X N ∧
      (∀ [CharZero k], N ≠ 0 →
        @IsSl2Triple (Module.End k V) LieRing.ofAssociativeRing H X N) := by
  classical
  obtain ⟨s, d, v, hd_pos, hNd, hlin, hinv, hint⟩ := nilpotent_cyclic_decomposition hN
  let C : Fin s → Submodule k V := fun t =>
    Submodule.span k (Set.range fun r : Fin (d t) => (N ^ (r : ℕ)) (v t))
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap C) hint
  let bC : ∀ t : Fin s, Module.Basis (Fin (d t)) k (C t) := fun t => Module.Basis.span (hlin t)
  have hbC_val : ∀ (t : Fin s) (r : Fin (d t)), (bC t r : V) = (N ^ (r : ℕ)) (v t) :=
    fun t r => congrArg Subtype.val (Module.Basis.span_apply (hlin t) r)
  let Ht : ∀ t : Fin s, Module.End k (C t) := fun t =>
    (bC t).constr k fun r => (((d t : ℤ) - 1 - 2 * (r : ℤ) : ℤ) : k) • bC t r
  let Xt : ∀ t : Fin s, Module.End k (C t) := fun t =>
    (bC t).constr k fun r =>
      if hr : (r : ℕ) = 0 then 0
      else (((r : ℕ) * (d t - (r : ℕ)) : ℕ) : k) • bC t ⟨(r : ℕ) - 1, by omega⟩
  let Nt : ∀ t : Fin s, Module.End k (C t) := fun t =>
    N.restrict fun x hx => hinv t ⟨x, hx, rfl⟩
  have hNt_basis : ∀ (t : Fin s) (r : Fin (d t)),
      Nt t (bC t r) = if hlt : (r : ℕ) + 1 < d t then bC t ⟨(r : ℕ) + 1, hlt⟩ else 0 := by
    intro t r; apply Subtype.ext
    change N (bC t r : V) = _
    rw [hbC_val, ← Module.End.mul_apply, ← pow_succ']
    split_ifs with hlt
    · exact (hbC_val t ⟨(r : ℕ) + 1, hlt⟩).symm
    · have : (r : ℕ) + 1 = d t := by have := r.isLt; omega
      rw [this, hNd t]; rfl
  have hrel_t : ∀ t : Fin s, SatisfiesSl2Relations (Ht t) (Xt t) (Nt t) := fun t => by
    have hHt_b : ∀ r : Fin (d t), Ht t (bC t r) = (((d t : ℤ) - 1 - 2 * (r : ℤ) : ℤ) : k) • bC t r :=
      fun r => Module.Basis.constr_basis (bC t) k _ r
    have hXt_b : ∀ r : Fin (d t), Xt t (bC t r) =
        if hr : (r : ℕ) = 0 then 0
        else (((r : ℕ) * (d t - (r : ℕ)) : ℕ) : k) • bC t ⟨(r : ℕ) - 1, by omega⟩ :=
      fun r => Module.Basis.constr_basis (bC t) k _ r
    have h1 : Ht t * Xt t - Xt t * Ht t = (2 : k) • Xt t := by
      apply (bC t).ext; intro r
      change Ht t (Xt t (bC t r)) - Xt t (Ht t (bC t r)) = (2 : k) • Xt t (bC t r)
      rw [hHt_b r, map_smul, hXt_b r]
      by_cases hr : (r : ℕ) = 0
      · simp only [hr, ↓reduceDIte, map_zero, smul_zero, sub_self]
      · simp only [hr, ↓reduceDIte, map_smul, hHt_b, smul_smul, ← sub_smul]
        congr 1; rw [Nat.cast_sub (by omega : 1 ≤ (r : ℕ))]; push_cast; ring
    have h2 : Ht t * Nt t - Nt t * Ht t = -(2 : k) • Nt t := by
      apply (bC t).ext; intro r
      change Ht t (Nt t (bC t r)) - Nt t (Ht t (bC t r)) = -(2 : k) • Nt t (bC t r)
      rw [hHt_b r, map_smul, hNt_basis t r]
      split_ifs with hlt
      · rw [hHt_b, ← sub_smul]; congr 1; push_cast; ring
      · simp only [map_zero, smul_zero, sub_self]
    have h3 : Xt t * Nt t - Nt t * Xt t = Ht t := by
      apply (bC t).ext; intro r
      change Xt t (Nt t (bC t r)) - Nt t (Xt t (bC t r)) = Ht t (bC t r)
      rw [hNt_basis t r, hXt_b r, hHt_b r]
      by_cases hr0 : (r : ℕ) = 0
      · rw [dite_eq_left hr0, map_zero, sub_zero]
        by_cases hlt : (r : ℕ) + 1 < d t
        · rw [dite_eq_left hlt, hXt_b]
          have hne : ((r : ℕ) + 1) ≠ 0 := Nat.succ_ne_zero _
          rw [dite_eq_right hne]
          have heq_r : (⟨(r : ℕ) + 1 - 1, by omega⟩ : Fin (d t)) = r := Fin.ext (Nat.add_sub_cancel _ 1)
          rw [heq_r]; congr 1
          simp only [hr0, zero_add, one_mul, Nat.cast_zero, mul_zero, sub_zero,
            Nat.cast_sub (show 1 ≤ d t by omega), Nat.cast_one, Int.cast_sub, Int.cast_natCast,
            Int.cast_one]
        · rw [dite_eq_right hlt, map_zero]
          have hd1 : d t = 1 := by have := hd_pos t; omega
          simp [hd1, hr0]
      · rw [dite_eq_right hr0, map_smul, hNt_basis t ⟨(r : ℕ) - 1, by omega⟩]
        have hlt_prev : (r : ℕ) - 1 + 1 < d t := by have := r.isLt; omega
        rw [dite_eq_left hlt_prev]
        have heq_r : (⟨(r : ℕ) - 1 + 1, hlt_prev⟩ : Fin (d t)) = r := Fin.ext (by dsimp; omega)
        rw [heq_r]
        by_cases hlt : (r : ℕ) + 1 < d t
        · rw [dite_eq_left hlt, hXt_b]
          have hne : ((r : ℕ) + 1) ≠ 0 := Nat.succ_ne_zero _
          rw [dite_eq_right hne]
          have heq_r2 : (⟨(r : ℕ) + 1 - 1, by omega⟩ : Fin (d t)) = r := Fin.ext (Nat.add_sub_cancel _ 1)
          rw [heq_r2, ← sub_smul]; congr 1
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hlt),
              Nat.cast_sub (Nat.le_of_lt r.isLt)]
          push_cast; ring
        · rw [dite_eq_right hlt, map_zero, zero_sub, ← neg_smul]; congr 1
          have hr_sub : d t - (r : ℕ) = 1 := by have := r.isLt; omega
          have hd_sub : (d t : ℤ) - 1 - 2 * (r : ℤ) = -(r : ℤ) := by have := r.isLt; omega
          rw [hr_sub, mul_one, hd_sub, Int.cast_neg, Int.cast_natCast]
    exact ⟨h1, h2, h3⟩
  let lift (f : ∀ t : Fin s, Module.End k (C t)) : Module.End k V :=
    e.toLinearMap.comp ((DirectSum.lmap f).comp e.symm.toLinearMap)
  let H := lift Ht
  let X := lift Xt
  have hN_eq : N = lift Nt := by
    apply LinearMap.ext; intro x
    have h1 : e.symm x = ∑ t : Fin s, DirectSum.of (fun t => C t) t (e.symm x t) := by
      ext t; simp [DirectSum.sum_apply, DirectSum.of_apply]
    conv_lhs => rw [← e.apply_symm_apply x, h1]
    conv_rhs => dsimp only [lift]; rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, h1, map_sum]
    change N (DirectSum.coeLinearMap C _) = DirectSum.coeLinearMap C _
    rw [map_sum, map_sum, map_sum]
    congr 1; ext t; simp [DirectSum.coeLinearMap_of, DirectSum.lmap_of, Nt]
  have hrel : SatisfiesSl2Relations H X N := by
    rw [hN_eq]
    have hmul : ∀ f g : ∀ t : Fin s, Module.End k (C t),
        lift f * lift g = lift (fun t => f t * g t) := fun f g => by
      apply LinearMap.ext; intro x
      simp only [lift, Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        e.symm_apply_apply]
      congr 1; ext t; simp
    have hsub : ∀ f g : ∀ t : Fin s, Module.End k (C t),
        lift f - lift g = lift (fun t => f t - g t) := fun f g => by
      apply LinearMap.ext; intro x
      simp only [lift, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_sub]
      congr 1; generalize e.symm x = y
      induction y using DirectSum.induction_on with
      | zero => simp
      | of t a => simp [DirectSum.lmap_of]
      | add _ _ ha hb => simp only [map_add, ← ha, ← hb]; abel
    have hsmul : ∀ (c : k) (f : ∀ t : Fin s, Module.End k (C t)),
        c • lift f = lift (fun t => c • f t) := fun c f => by
      apply LinearMap.ext; intro x
      simp only [lift, LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← map_smul]; congr 1
      generalize e.symm x = y
      induction y using DirectSum.induction_on with
      | zero => simp
      | of t a =>
        rw [DirectSum.lmap_of, DirectSum.lmap_of, LinearMap.smul_apply]
        exact ((DirectSum.lof k (Fin s) (fun i => C i) t).map_smul c (f t a)).symm
      | add _ _ ha hb => simp only [map_add, smul_add, ha, hb]
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul, hmul, hsub, hsmul]; congr 1; funext t; exact (hrel_t t).1
    · rw [hmul, hmul, hsub, hsmul]; congr 1; funext t; exact (hrel_t t).2.1
    · rw [hmul, hmul, hsub]; congr 1; funext t; exact (hrel_t t).2.2
  refine ⟨H, X, hrel, fun [CharZero k] hN_ne => isSl2Triple_of_satisfiesSl2Relations hrel ?_⟩
  intro hH0; apply hN_ne
  have hHt0 : ∀ t : Fin s, Ht t = 0 := fun t => by
    apply LinearMap.ext; intro y
    have h := congrArg (fun f : Module.End k V => e.symm (f (e (DirectSum.of (fun r => C r) t y))) t) hH0
    simp only [H, lift, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
      DirectSum.lmap_of, LinearMap.zero_apply, map_zero, DirectSum.zero_apply,
      DirectSum.of_eq_same] at h
    exact h
  have hd1 : ∀ t : Fin s, d t = 1 := fun t => by
    have h0 := congrArg (fun f : Module.End k (C t) => f (bC t ⟨0, hd_pos t⟩)) (hHt0 t)
    simp only [Ht, Module.Basis.constr_basis, LinearMap.zero_apply] at h0
    have hcoeff : (((d t : ℤ) - 1 - 2 * (0 : ℤ) : ℤ) : k) = 0 :=
      (smul_eq_zero.mp h0).resolve_right ((bC t).ne_zero _)
    have := Int.cast_eq_zero.mp hcoeff; have := hd_pos t; omega
  have hNt0 : ∀ t : Fin s, Nt t = 0 := fun t => by
    apply (bC t).ext; intro r
    rw [hNt_basis t r, dite_eq_right (by have := hd1 t; have := r.isLt; omega)]; rfl
  rw [hN_eq]; apply LinearMap.ext; intro x
  simp only [lift, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
  have h0 : DirectSum.lmap Nt (e.symm x) = 0 := by
    ext t; simp [DirectSum.lmap_apply, hNt0 t]
  rw [h0, map_zero]

/-- Nilpotency of the Leibniz derivation `N₁ ⊗ 1 + 1 ⊗ N₂` on `V₁ ⊗[k] V₂`. -/
lemma isNilpotent_tensorDer {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂) :
    IsNilpotent (N₁.rTensor V₂ + N₂.lTensor V₁) := by
  let A := N₁.rTensor V₂
  let B := N₂.lTensor V₁
  have hcomm : Commute A B := by
    change A ∘ₗ B = B ∘ₗ A
    exact (LinearMap.rTensor_comp_lTensor V₁ N₁ N₂).trans (LinearMap.lTensor_comp_rTensor V₁ N₁ N₂).symm
  have hA : IsNilpotent A := by
    obtain ⟨m, hm⟩ := hN₁; refine ⟨m, ?_⟩
    have : ∀ r : ℕ, A ^ r = (N₁ ^ r).rTensor V₂ := fun r => by
      induction r with
      | zero => exact (LinearMap.rTensor_id V₂ V₁ (R := k)).symm
      | succ r ih => rw [pow_succ', ih, pow_succ']; exact (LinearMap.rTensor_comp V₂ N₁ (N₁ ^ r)).symm
    rw [this m, hm, LinearMap.rTensor_zero]
  have hB : IsNilpotent B := by
    obtain ⟨m, hm⟩ := hN₂; refine ⟨m, ?_⟩
    have : ∀ r : ℕ, B ^ r = (N₂ ^ r).lTensor V₁ := fun r => by
      induction r with
      | zero => exact (LinearMap.lTensor_id V₁ V₂ (R := k)).symm
      | succ r ih => rw [pow_succ', ih, pow_succ']; exact (LinearMap.lTensor_comp V₁ N₂ (N₂ ^ r)).symm
    rw [this m, hm, LinearMap.lTensor_zero]
  exact hcomm.isNilpotent_add hA hB

/-- Tensor product compatibility of Deligne's monodromy weight filtration (Deligne, *Weil II*,
§1.6.9) over any field `k` of characteristic `0`:
`W_i(V₁ ⊗ V₂, N₁ ⊗ 1 + 1 ⊗ N₂) = ⨆ (a b : ℤ) (_ : a + b = i), range (map (W₁ a).subtype (W₂ b).subtype)`. -/
theorem monodromyWeightFiltration_tensor [CharZero k]
    [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    (hN12 : IsNilpotent (N₁.rTensor V₂ + N₂.lTensor V₁) := isNilpotent_tensorDer hN₁ hN₂)
    (i : ℤ) :
    monodromyWeightFiltration (N₁.rTensor V₂ + N₂.lTensor V₁) hN12 i =
      ⨆ (a : ℤ) (b : ℤ) (_ : a + b = i),
        LinearMap.range (TensorProduct.map
          (monodromyWeightFiltration N₁ hN₁ a).subtype
          (monodromyWeightFiltration N₂ hN₂ b).subtype) := by
  obtain ⟨H₁, X₁, hrel₁, _⟩ := jacobson_morozov_gl hN₁
  obtain ⟨H₂, X₂, hrel₂, _⟩ := jacobson_morozov_gl hN₂
  obtain ⟨hdiag₁, _, hW₁_eq⟩ := sl2_weight_filtration_eq_of_relations hrel₁
  obtain ⟨hdiag₂, _, hW₂_eq⟩ := sl2_weight_filtration_eq_of_relations hrel₂
  let H12 := H₁.rTensor V₂ + H₂.lTensor V₁
  let X12 := X₁.rTensor V₂ + X₂.lTensor V₁
  let N12 := N₁.rTensor V₂ + N₂.lTensor V₁
  have hrel12 : SatisfiesSl2Relations H12 X12 N12 := by
    have hbracket : ∀ (A₁ B₁ : Module.End k V₁) (A₂ B₂ : Module.End k V₂),
        (A₁.rTensor V₂ + A₂.lTensor V₁) * (B₁.rTensor V₂ + B₂.lTensor V₁) -
        (B₁.rTensor V₂ + B₂.lTensor V₁) * (A₁.rTensor V₂ + A₂.lTensor V₁) =
        (A₁ * B₁ - B₁ * A₁).rTensor V₂ + (A₂ * B₂ - B₂ * A₂).lTensor V₁ := fun A₁ B₁ A₂ B₂ => by
      apply LinearMap.ext; intro t
      induction t using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [map_add, ha, hb]
      | tmul v₁ v₂ =>
        simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
          TensorProduct.sub_tmul, TensorProduct.tmul_sub]
        abel
    refine ⟨?_, ?_, ?_⟩
    · rw [hbracket, hrel₁.1, hrel₂.1]; apply LinearMap.ext; intro t
      induction t using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [map_add, ha, hb]
      | tmul v₁ v₂ =>
        simp only [X12, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          LinearMap.smul_apply, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    · rw [hbracket, hrel₁.2.1, hrel₂.2.1]; apply LinearMap.ext; intro t
      induction t using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [map_add, ha, hb]
      | tmul v₁ v₂ =>
        simp only [N12, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          LinearMap.smul_apply, smul_add,
          TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    · rw [hbracket, hrel₁.2.2, hrel₂.2.2]
  obtain ⟨_, _, hW12_eq⟩ := sl2_weight_filtration_eq_of_relations hrel12
  rw [hW12_eq hN12 i]
  let E₁ : ℤ → Submodule k V₁ := fun n => LinearMap.ker (H₁ - (n : k) • (1 : Module.End k V₁))
  let E₂ : ℤ → Submodule k V₂ := fun n => LinearMap.ker (H₂ - (n : k) • (1 : Module.End k V₂))
  let E12 : ℤ → Submodule k (V₁ ⊗[k] V₂) := fun n =>
    LinearMap.ker (H12 - (n : k) • (1 : Module.End k (V₁ ⊗[k] V₂)))
  have htmul_E : ∀ (a b : ℤ) (v₁ : V₁) (v₂ : V₂), v₁ ∈ E₁ a → v₂ ∈ E₂ b →
      v₁ ⊗ₜ[k] v₂ ∈ E12 (a + b) := fun a b v₁ v₂ h₁ h₂ => by
    show H12 (v₁ ⊗ₜ[k] v₂) - ((a + b : ℤ) : k) • (v₁ ⊗ₜ[k] v₂) = 0
    have hH₁ : H₁ v₁ = (a : k) • v₁ := sub_eq_zero.mp (LinearMap.mem_ker.mp h₁)
    have hH₂ : H₂ v₂ = (b : k) • v₂ := sub_eq_zero.mp (LinearMap.mem_ker.mp h₂)
    change (H₁ v₁) ⊗ₜ[k] v₂ + v₁ ⊗ₜ[k] (H₂ v₂) - ((a + b : ℤ) : k) • (v₁ ⊗ₜ[k] v₂) = 0
    rw [hH₁, hH₂, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul,
        ← Int.cast_add, sub_self]
  -- Show eigenspaceFiltration H12 i = ⨆ a b, a + b ≤ i, range (map (E₁ a).subtype (E₂ b).subtype).
  let W₁ := monodromyWeightFiltration N₁ hN₁
  let W₂ := monodromyWeightFiltration N₂ hN₂
  have hW₁_f : ∀ a, W₁ a = eigenspaceFiltration H₁ a := hW₁_eq hN₁
  have hW₂_f : ∀ b, W₂ b = eigenspaceFiltration H₂ b := hW₂_eq hN₂
  apply le_antisymm
  · refine iSup₂_le fun n hn => ?_
    have hsup_all : (⨆ (a : ℤ) (b : ℤ),
        LinearMap.range (TensorProduct.map (E₁ a).subtype (E₂ b).subtype)) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      clear ‹z ∈ ⊤›
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy => exact Submodule.add_mem _ hx hy
      | tmul v₁ v₂ =>
        have hv₁ : v₁ ∈ ⨆ a : ℤ, E₁ a := hdiag₁ ▸ trivial
        have hv₂ : v₂ ∈ ⨆ b : ℤ, E₂ b := hdiag₂ ▸ trivial
        induction hv₁ using Submodule.iSup_induction' with
        | mem a x₁ hx₁ =>
          induction hv₂ using Submodule.iSup_induction' with
          | mem b x₂ hx₂ =>
            exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem b
              ⟨⟨x₁, hx₁⟩ ⊗ₜ[k] ⟨x₂, hx₂⟩, rfl⟩)
          | zero => simp
          | add _ _ _ _ ha hb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
        | zero => simp
        | add _ _ _ _ ha hb => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb
    -- Project any z ∈ E12 n onto components with a + b = n.
    intro z hz
    have hz_in : z ∈ ⨆ (a : ℤ) (b : ℤ),
        LinearMap.range (TensorProduct.map (E₁ a).subtype (E₂ b).subtype) := hsup_all ▸ trivial
    -- Use a finite set of weights S₁, S₂ with ⨆ a ∈ S₁, E₁ a = ⊤.
    let Q := ⨆ (a : ℤ) (b : ℤ) (_ : a + b = i),
      LinearMap.range (TensorProduct.map (W₁ a).subtype (W₂ b).subtype)
    have hE_in_Q : ∀ (a b : ℤ) (w : V₁ ⊗[k] V₂),
        w ∈ LinearMap.range (TensorProduct.map (E₁ a).subtype (E₂ b).subtype) →
        a + b ≤ i → w ∈ Q := fun a b w hw hle => by
      have hw_le : LinearMap.range (TensorProduct.map (E₁ a).subtype (E₂ b).subtype) ≤
          LinearMap.range (TensorProduct.map (W₁ a).subtype (W₂ (i - a)).subtype) := by
        rintro _ ⟨t, rfl⟩
        induction t using TensorProduct.inductionOn with
        | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | tmul x₁ x₂ =>
          exact ⟨⟨x₁.1, by rw [hW₁_f]; exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem le_rfl x₁.2)⟩ ⊗ₜ[k]
                 ⟨x₂.1, by rw [hW₂_f]; exact Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem (by omega) x₂.2)⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem (i - a)
        (Submodule.mem_iSup_of_mem (by omega) (hw_le hw)))
    -- By iSupIndep of E12, z ∈ E12 n implies z ∈ ⨆_{a+b=n} E₁ a ⊗ E₂ b!
    have hind12 : iSupIndep E12 := by
      have heig := Module.End.eigenspaces_iSupIndep H12
      have hsub : ∀ m : ℤ, E12 m = Module.End.eigenspace H12 (m : k) := fun m => by
        ext w; simp [E12, sub_eq_zero]
      have h : iSupIndep (fun m : ℤ => Module.End.eigenspace H12 (m : k)) := heig.comp Int.cast_injective
      simpa only [← hsub] using h
    let B : ℤ → Submodule k (V₁ ⊗[k] V₂) := fun m =>
      ⨆ (a : ℤ) (b : ℤ) (_ : a + b = m),
        LinearMap.range (TensorProduct.map (E₁ a).subtype (E₂ b).subtype)
    have hB_le : ∀ m : ℤ, B m ≤ E12 m := fun m =>
      iSup_le fun a => iSup_le fun b => iSup_le fun hab => by
        rintro _ ⟨t, rfl⟩
        induction t using TensorProduct.inductionOn with
        | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | tmul x₁ x₂ => rw [← hab]; exact htmul_E a b x₁.1 x₂.1 x₁.2 x₂.2
    have hmem_Bn : z ∈ B n := by
      have hsupB : (⨆ m : ℤ, B m) = ⊤ := eq_top_iff.mpr fun w _ => by
        clear ‹w ∈ ⊤›
        have hw : w ∈ ⨆ (a : ℤ) (b : ℤ),
            LinearMap.range (TensorProduct.map (E₁ a).subtype (E₂ b).subtype) := hsup_all ▸ trivial
        induction hw using Submodule.iSup_induction' with
        | mem a u hu =>
          induction hu using Submodule.iSup_induction' with
          | mem b y hy =>
            exact Submodule.mem_iSup_of_mem (a + b) (Submodule.mem_iSup_of_mem a
              (Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem rfl hy)))
          | zero => exact Submodule.zero_mem _
          | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      have hzB : z ∈ ⨆ m : ℤ, B m := hsupB ▸ trivial
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hzB
      obtain ⟨f, hf⟩ := hzB
      obtain ⟨hf_mem, hf_sum⟩ := hf
      have hrest : z - f n ∈ (E12 n) ⊓ (⨆ (m : ℤ) (_ : m ≠ n), E12 m) := by
        refine ⟨(E12 n).sub_mem hz (hB_le n (hf_mem n)), ?_⟩
        have hsub_eq : z - f n = ∑ m ∈ f.support.erase n, f m := by
          rw [← hf_sum, Finsupp.sum]
          by_cases hmem : n ∈ f.support
          · rw [← Finset.add_sum_erase f.support (fun m => f m) hmem]
            abel
          · have h0 : f n = 0 := Finsupp.notMem_support_iff.mp hmem
            rw [h0, sub_zero, Finset.erase_eq_of_notMem hmem]
        rw [hsub_eq]
        exact Submodule.sum_mem _ fun m hm =>
          Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hm)
            (hB_le m (hf_mem m)))
      rw [(iSupIndep_def.mp hind12 n).eq_bot, Submodule.mem_bot] at hrest
      have hzeq : z = f n := sub_eq_zero.mp hrest
      rw [hzeq]; exact hf_mem n
    have hBn_le_Q : B n ≤ Q := iSup_le fun a => iSup_le fun b => iSup_le fun hab => by
      intro w hw; exact hE_in_Q a b w hw (by omega)
    exact hBn_le_Q hmem_Bn
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul x₁ x₂ =>
      have hx₁ : x₁.1 ∈ eigenspaceFiltration H₁ a := hW₁_f a ▸ x₁.2
      have hx₂ : x₂.1 ∈ eigenspaceFiltration H₂ b := hW₂_f b ▸ x₂.2
      have hstep : ∀ y₁ ∈ eigenspaceFiltration H₁ a, ∀ y₂ ∈ eigenspaceFiltration H₂ b,
          y₁ ⊗ₜ[k] y₂ ∈ eigenspaceFiltration H12 i := fun y₁ hy₁ y₂ hy₂ => by
        induction hy₁ using Submodule.iSup_induction' with
        | mem p₁ u₁ hu₁ =>
          induction hu₁ using Submodule.iSup_induction' with
          | mem hle₁ z₁ hz₁ =>
            induction hy₂ using Submodule.iSup_induction' with
            | mem p₂ u₂ hu₂ =>
              induction hu₂ using Submodule.iSup_induction' with
              | mem hle₂ z₂ hz₂ =>
                exact Submodule.mem_iSup_of_mem (p₁ + p₂) (Submodule.mem_iSup_of_mem (by omega)
                  (htmul_E p₁ p₂ z₁ z₂ hz₁ hz₂))
              | zero => simp
              | add _ _ _ _ ha hb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
            | zero => simp
            | add _ _ _ _ ha hb => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ha hb
          | zero => simp
          | add _ _ _ _ ha hb => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb
        | zero => simp
        | add _ _ _ _ ha hb => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ ha hb
      exact hstep x₁.1 hx₁ x₂.1 hx₂

/-- Internal `Hom` compatibility of Deligne's monodromy weight filtration over any field `k` of
characteristic `0` (Deligne, *Weil II*, §1.6.9):
for `N_Hom(f) = N₂ ∘ₗ f - f ∘ₗ N₁`,
`f ∈ W_i(V₁ →ₗ[k] V₂, N_Hom) ↔ ∀ a : ℤ, (W₁ a).map f ≤ W₂ (a + i)`. -/
theorem monodromyWeightFiltration_hom [CharZero k]
    [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    {N₁ : Module.End k V₁} {N₂ : Module.End k V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂)
    (i : ℤ) (f : V₁ →ₗ[k] V₂) :
    let NHom : Module.End k (V₁ →ₗ[k] V₂) :=
      { toFun := fun g => N₂.comp g - g.comp N₁
        map_add' := fun g h => LinearMap.ext fun v => by simp; abel
        map_smul' := fun c g => LinearMap.ext fun v => by simp [smul_sub] }
    ∀ (hNHom : IsNilpotent NHom),
      f ∈ monodromyWeightFiltration NHom hNHom i ↔
        ∀ a : ℤ, (monodromyWeightFiltration N₁ hN₁ a).map f ≤
          monodromyWeightFiltration N₂ hN₂ (a + i) := by
  intro NHom hNHom
  let e := dualTensorHomEquiv k V₁ V₂
  let N_dual : Module.End k (Module.Dual k V₁) := -N₁.dualMap
  let NT : Module.End k (Module.Dual k V₁ ⊗[k] V₂) :=
    N_dual.rTensor V₂ + N₂.lTensor (Module.Dual k V₁)
  have hN_dual : IsNilpotent N_dual := isNilpotent_neg_dualMap hN₁
  have hNT : IsNilpotent NT := isNilpotent_tensorDer hN_dual hN₂
  have hcomm : e.toLinearMap.comp NT = NHom.comp e.toLinearMap := by
    apply LinearMap.ext; intro t
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => simp [map_add, ha, hb]
    | tmul φ v =>
      apply LinearMap.ext; intro x
      change (dualTensorHom k V₁ V₂ (N_dual φ ⊗ₜ[k] v + φ ⊗ₜ[k] N₂ v)) x =
        N₂ (dualTensorHom k V₁ V₂ (φ ⊗ₜ[k] v) x) - dualTensorHom k V₁ V₂ (φ ⊗ₜ[k] v) (N₁ x)
      rw [map_add, LinearMap.add_apply, dualTensorHom_apply, dualTensorHom_apply,
          dualTensorHom_apply]
      change -(φ (N₁ x)) • v + φ x • N₂ v = N₂ (φ x • v) - φ (N₁ x) • v
      rw [map_smul, neg_smul, sub_eq_add_neg, add_comm]
  have : FiniteDimensional k (Module.Dual k V₁ ⊗[k] V₂) := Module.Finite.equiv e.symm
  have htrans : (monodromyWeightFiltration (V := Module.Dual k V₁ ⊗[k] V₂) NT hNT i).map e.toLinearMap =
      monodromyWeightFiltration NHom hNHom i :=
    map_monodromyWeightFiltration_eq_of_equiv (V₁ := Module.Dual k V₁ ⊗[k] V₂) (V₂ := V₁ →ₗ[k] V₂)
      hNT hNHom e hcomm i
  rw [← htrans, monodromyWeightFiltration_tensor hN_dual hN₂ hNT i]
  let W₁ := monodromyWeightFiltration N₁ hN₁
  let W₂ := monodromyWeightFiltration N₂ hN₂
  let Wd := monodromyWeightFiltration N_dual hN_dual
  have hWd : ∀ p : ℤ, Wd p = (W₁ (-p - 1)).dualAnnihilator := fun p =>
    monodromyWeightFiltration_dual hN₁ p
  -- Relate e(Wd p ⊗ W₂ q) (with p + q = i) to {f | ∀ a, (W₁ a).map f ≤ W₂ (a + i)}.
  let R : Submodule k (V₁ →ₗ[k] V₂) :=
    { carrier := {g | ∀ a : ℤ, (W₁ a).map g ≤ W₂ (a + i)}
      zero_mem' := fun a => by rintro _ ⟨_, _, rfl⟩; exact Submodule.zero_mem _
      add_mem' := fun ha hb a => by
        rintro _ ⟨x, hx, rfl⟩; exact Submodule.add_mem _ (ha a ⟨x, hx, rfl⟩) (hb a ⟨x, hx, rfl⟩)
      smul_mem' := fun c _ ha a => by
        rintro _ ⟨x, hx, rfl⟩; exact Submodule.smul_mem _ c (ha a ⟨x, hx, rfl⟩) }
  have hmem_eq : ∀ g : V₁ →ₗ[k] V₂,
      g ∈ (⨆ (p : ℤ) (q : ℤ) (_ : p + q = i),
        LinearMap.range (TensorProduct.map (Wd p).subtype (W₂ q).subtype)).map e.toLinearMap ↔
      g ∈ R := by
    intro g; constructor
    · have hle : (⨆ (p : ℤ) (q : ℤ) (_ : p + q = i),
          LinearMap.range (TensorProduct.map (Wd p).subtype (W₂ q).subtype)).map e.toLinearMap ≤ R := by
        rw [Submodule.map_iSup]; refine iSup_le fun p => ?_
        rw [Submodule.map_iSup]; refine iSup_le fun q => ?_
        rw [Submodule.map_iSup]; refine iSup_le fun hpq => ?_
        rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
        induction t using TensorProduct.inductionOn with
        | add _ _ hx hy => simp only [map_add] at hx hy ⊢; exact R.add_mem hx hy
        | tmul φ v =>
          intro a; rintro _ ⟨x, hx, rfl⟩
          change φ.1 x • v.1 ∈ W₂ (a + i)
          by_cases hle : a ≤ -p - 1
          · have hφ0 : φ.1 x = 0 := by
              have hmem : φ.1 ∈ (W₁ (-p - 1)).dualAnnihilator := hWd p ▸ φ.2
              exact (Submodule.mem_dualAnnihilator φ.1).mp hmem x
                ((isMonodromyWeightFiltration_monodromyWeightFiltration N₁ hN₁).mono hle hx)
            rw [hφ0, zero_smul]; exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _
              ((isMonodromyWeightFiltration_monodromyWeightFiltration N₂ hN₂).mono (by omega) v.2)
      exact fun hg => hle hg
    · intro hg
      -- Expand g in an adapted basis of V₁ respecting W₁!
      obtain ⟨b₁, hb₁⟩ := (isMonodromyWeightFiltration_monodromyWeightFiltration N₁ hN₁).exists_bot
      obtain ⟨t₁, ht₁⟩ := (isMonodromyWeightFiltration_monodromyWeightFiltration N₁ hN₁).exists_top
      -- Use a finite descending induction / splitting of W₁: choose for each a a complement C_a of W₁ (a-1) in W₁ a!
      let m_lo : ℤ := b₁
      let m_hi : ℤ := t₁
      -- For every j ∈ Icc (m_lo + 1) m_hi, pick a complement D_j of W₁ (j - 1) inside W₁ j.
      let S : Finset ℤ := Finset.Icc (m_lo + 1) m_hi
      have hcomp_ex : ∀ j : ℤ, ∃ D : Submodule k V₁,
          D ≤ W₁ j ∧ Disjoint (W₁ (j - 1)) D ∧ W₁ (j - 1) ⊔ D = W₁ j := fun j => by
        obtain ⟨K, hK⟩ := Submodule.exists_isCompl ((W₁ (j - 1)).comap (W₁ j).subtype)
        refine ⟨K.map (W₁ j).subtype, Submodule.map_subtype_le _ K, ?_, ?_⟩
        · rw [Submodule.disjoint_def]; rintro x hx1 ⟨y, hyK, rfl⟩
          have : y ∈ (W₁ (j - 1)).comap (W₁ j).subtype ⊓ K := ⟨hx1, hyK⟩
          rw [hK.disjoint.eq_bot, Submodule.mem_bot] at this
          exact congrArg Subtype.val this
        · refine le_antisymm (sup_le ((isMonodromyWeightFiltration_monodromyWeightFiltration N₁ hN₁).mono (by omega))
            (Submodule.map_subtype_le _ K)) fun x hx => ?_
          have hmem : (⟨x, hx⟩ : W₁ j) ∈ (W₁ (j - 1)).comap (W₁ j).subtype ⊔ K :=
            hK.codisjoint.eq_top ▸ trivial
          rw [Submodule.mem_sup] at hmem
          obtain ⟨u, hu, w, hw, huw⟩ := hmem
          exact Submodule.mem_sup.mpr ⟨u.1, hu, w.1, ⟨w, hw, rfl⟩, congrArg Subtype.val huw⟩
      choose D hD_le hD_disj hD_sup using hcomp_ex
      have hspan_W : ∀ j : ℤ, m_lo ≤ j → W₁ j = ⨆ r ∈ Finset.Icc (m_lo + 1) j, D r := by
        intro j hj
        have hstep : ∀ d : ℕ, W₁ (m_lo + d) = ⨆ r ∈ Finset.Icc (m_lo + 1) (m_lo + d), D r := fun d => by
          induction d with
          | zero =>
            rw [Nat.cast_zero, add_zero, show W₁ m_lo = ⊥ from hb₁ m_lo le_rfl]
            symm; simp
          | succ d ih =>
            rw [show m_lo + ((d + 1 : ℕ) : ℤ) = (m_lo + d) + 1 by push_cast; ring,
                ← hD_sup ((m_lo + d) + 1), show (m_lo + d) + 1 - 1 = m_lo + d by omega, ih]
            have hIcc : Finset.Icc (m_lo + 1) ((m_lo + d) + 1) =
                insert ((m_lo + d) + 1) (Finset.Icc (m_lo + 1) (m_lo + d)) := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.iSup_insert, sup_comm]
        have := hstep (j - m_lo).toNat
        rwa [show m_lo + ((j - m_lo).toNat : ℤ) = j by omega] at this
      have hsup_top : (⨆ r : S, D r.1) = ⊤ := by
        by_cases hle : m_lo ≤ m_hi
        · have := hspan_W m_hi hle
          rw [show W₁ m_hi = ⊤ from ht₁ m_hi le_rfl] at this
          rw [this]; apply le_antisymm
          · exact iSup_le fun r => le_iSup₂_of_le r.1 r.2 le_rfl
          · exact iSup₂_le fun r hr => le_iSup (fun s : S => D s.1) ⟨r, hr⟩
        · have hbot_top : (⊥ : Submodule k V₁) = ⊤ :=
            (hb₁ m_hi (by omega)).symm.trans (ht₁ m_hi le_rfl)
          exact eq_top_iff.mpr (hbot_top ▸ bot_le)
      have hind_D : iSupIndep (fun r : S => D r.1) := by
        rw [iSupIndep_def]; intro r
        have hle_lt : ∀ (U : Finset ℤ), (∀ u ∈ U, u < r.1) → (⨆ u ∈ U, D u) ≤ W₁ (r.1 - 1) :=
          fun U hU => iSup₂_le fun u hu => (hD_le u).trans
            ((isMonodromyWeightFiltration_monodromyWeightFiltration N₁ hN₁).mono (by have := hU u hu; omega))
        -- Prove independence by splitting into u < r and u > r!
        have hdisj_all : ∀ (m : ℕ), Disjoint (D r.1) (⨆ u ∈ S.filter (fun u => u ≠ r.1 ∧ u ≤ r.1 + m), D u) := by
          intro m; induction m with
          | zero =>
            refine (hD_disj r.1).symm.mono_right (hle_lt _ fun u hu => ?_)
            simp only [Finset.mem_filter, Finset.mem_Icc, S] at hu; omega
          | succ m ih =>
            let s0 := r.1 + (m + 1 : ℕ)
            have hle_sup : (⨆ u ∈ S.filter (fun u => u ≠ r.1 ∧ u ≤ r.1 + (m + 1 : ℕ)), D u) ≤
                (⨆ u ∈ S.filter (fun u => u ≠ r.1 ∧ u ≤ r.1 + m), D u) ⊔ D s0 := by
              refine iSup₂_le fun u hu => ?_
              simp only [Finset.mem_filter, Finset.mem_Icc, S] at hu
              by_cases heq : u = s0
              · subst heq; exact le_sup_right
              · exact le_sup_of_le_left (le_iSup₂_of_le u (by
                  simp only [Finset.mem_filter, Finset.mem_Icc, S]; omega) le_rfl)
            refine Disjoint.mono_right hle_sup ?_
            rw [Submodule.disjoint_def]; intro x hxD hxs
            rw [Submodule.mem_sup] at hxs
            obtain ⟨y, hy, z, hz, hyz⟩ := hxs
            have hz_in : z ∈ W₁ (s0 - 1) := by
              have hx_le : x ∈ W₁ (s0 - 1) := (hD_le r.1).trans
                ((isMonodromyWeightFiltration_monodromyWeightFiltration N₁ hN₁).mono (by omega)) hxD
              have hy_le : y ∈ W₁ (s0 - 1) :=
                (iSup₂_le fun u hu => (hD_le u).trans
                  ((isMonodromyWeightFiltration_monodromyWeightFiltration N₁ hN₁).mono (by
                    simp only [Finset.mem_filter] at hu; omega))) hy
              have := (W₁ (s0 - 1)).sub_mem hx_le hy_le
              rwa [← hyz, add_sub_cancel_left] at this
            have hz0 : z ∈ W₁ (s0 - 1) ⊓ D s0 := ⟨hz_in, hz⟩
            rw [(hD_disj s0).eq_bot, Submodule.mem_bot] at hz0
            rw [hz0, add_zero] at hyz; subst hyz
            exact Submodule.disjoint_def.mp ih y hxD hy
        refine (hdisj_all (m_hi - r.1).toNat).mono_right (iSup₂_le fun u hu => ?_)
        exact le_iSup₂_of_le u.1 (Finset.mem_filter.mpr ⟨u.2, by
          intro heq; exact hu (Subtype.ext heq), by
          have := (Finset.mem_Icc.mp u.2).2; omega⟩) le_rfl
      have hint_D : DirectSum.IsInternal (fun r : S => D r.1) :=
        (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨hind_D, hsup_top⟩
      let eD := LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun r : S => D r.1)) hint_D
      -- For each r ∈ S, write g|_{D r} as a finite sum of rank-1 maps φ ⊗ v with φ ∈ (W₁ (r-1))^⊥ = Wd (-r) and v ∈ W₂ (r + i)!
      have hdecomp_g : ∀ r : S, ∃ t ∈ LinearMap.range (TensorProduct.map (Wd (-r.1)).subtype (W₂ (r.1 + i)).subtype),
          ∀ x : V₁, e t x = g (eD.symm x r : V₁) := fun r => by
        let br := Module.finBasis k (D r.1)
        let φ : Fin (Module.finrank k (D r.1)) → Module.Dual k V₁ := fun l =>
          (br.coord l).comp ((DirectSum.component k S (fun s : S => D s.1) r).comp eD.symm.toLinearMap)
        have hφ_mem : ∀ l, φ l ∈ Wd (-r.1) := fun l => by
          rw [hWd (-r.1), show -(-r.1) - 1 = r.1 - 1 by ring, Submodule.mem_dualAnnihilator]
          intro x hx
          have hmem : x ∈ ⨆ s ∈ Finset.Icc (m_lo + 1) (r.1 - 1), D s := by
            by_cases hlo : m_lo ≤ r.1 - 1
            · rw [← hspan_W (r.1 - 1) hlo]; exact hx
            · rw [show W₁ (r.1 - 1) = ⊥ from hb₁ (r.1 - 1) (by omega)] at hx; exact (show x = 0 from hx) ▸ Submodule.zero_mem _
          let T : Submodule k V₁ := LinearMap.ker (φ l)
          have hleT : (⨆ s ∈ Finset.Icc (m_lo + 1) (r.1 - 1), D s) ≤ T := iSup₂_le fun s hs y hy => by
            have hsS : s ∈ S := by
              have := Finset.mem_Icc.mp hs; have := Finset.mem_Icc.mp r.2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have heq : eD.symm y = DirectSum.of (fun q : S => D q.1) ⟨s, hsS⟩ ⟨y, hy⟩ :=
              eD.injective (by
                rw [eD.apply_symm_apply]
                change y = DirectSum.coeLinearMap (fun q : S => D q.1) _
                rw [DirectSum.coeLinearMap_of])
            show (br.coord l) (eD.symm y r) = 0
            rw [heq, DirectSum.of_eq_of_ne ⟨s, hsS⟩ r _ (fun h => by
              have hsr : s = r.1 := (congrArg Subtype.val h).symm; have := (Finset.mem_Icc.mp hs).2; omega), map_zero]
          exact hleT hmem
        have hv_mem : ∀ l, g (br l : V₁) ∈ W₂ (r.1 + i) := fun l =>
          hg r.1 ⟨(br l : V₁), hD_le r.1 (br l).2, rfl⟩
        let t0 := ∑ l, (⟨φ l, hφ_mem l⟩ : Wd (-r.1)) ⊗ₜ[k] (⟨g (br l : V₁), hv_mem l⟩ : W₂ (r.1 + i))
        refine ⟨TensorProduct.map (Wd (-r.1)).subtype (W₂ (r.1 + i)).subtype t0, ⟨t0, rfl⟩, fun x => ?_⟩
        have heval_sum : e (TensorProduct.map (Wd (-r.1)).subtype (W₂ (r.1 + i)).subtype t0) x =
            ∑ l, φ l x • g (br l : V₁) := by
          simp only [t0, map_sum, TensorProduct.map_tmul, Submodule.coe_subtype,
            LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          change dualTensorHom k V₁ V₂ (φ l ⊗ₜ[k] g (br l : V₁)) x = φ l x • g (br l : V₁)
          rw [dualTensorHom_apply]
        rw [heval_sum]
        have hx_eq : (eD.symm x r : V₁) = ∑ l, φ l x • (br l : V₁) := by
          have hsr := congrArg Subtype.val (br.sum_repr (eD.symm x r))
          rw [AddSubmonoidClass.coe_finsetSum] at hsr
          exact hsr.symm.trans (Finset.sum_congr rfl fun l _ => rfl)
        rw [hx_eq, map_sum]
        exact Finset.sum_congr rfl fun l _ => (map_smul g (φ l x) (br l : V₁)).symm
      choose t ht_mem ht_eq using hdecomp_g
      refine ⟨∑ r : S, t r, Submodule.sum_mem _ fun r _ =>
        Submodule.mem_iSup_of_mem (-r.1) (Submodule.mem_iSup_of_mem (r.1 + i)
          (Submodule.mem_iSup_of_mem (by ring) (ht_mem r))), ?_⟩
      apply LinearMap.ext; intro x
      rw [map_sum, LinearMap.sum_apply]
      have hdecomp_x : x = ∑ r : S, (eD.symm x r : V₁) := by
        have h1 : eD.symm x = ∑ r : S, DirectSum.of (fun q : S => D q.1) r (eD.symm x r) := by
          ext r; simp [DirectSum.sum_apply, DirectSum.of_apply]
        conv_lhs => rw [← eD.apply_symm_apply x, h1]
        change DirectSum.coeLinearMap (fun q : S => D q.1) _ = _
        rw [map_sum]; simp [DirectSum.coeLinearMap_of]
      conv_rhs => rw [hdecomp_x, map_sum]
      exact Finset.sum_congr rfl fun r _ => ht_eq r x
  exact hmem_eq f

/-- Sharpness of `CharZero k` for tensor product compatibility: over `ZMod 2`, for the `2 × 2`
Jordan block `N = jordanBlockTwo`, `W_0(V ⊗ V, N ⊗ 1 + 1 ⊗ N) ≠ ⨆_{a+b=0} W_a(V) ⊗ W_b(V)`. -/
theorem charTwo_tensorProduct_counterexample :
    let V := Fin 2 → ZMod 2
    let N : Module.End (ZMod 2) V := jordanBlockTwo
    let hN : IsNilpotent N := jordanBlockTwo_isNilpotent
    let hN12 : IsNilpotent (N.rTensor V + N.lTensor V) := isNilpotent_tensorDer hN hN
    monodromyWeightFiltration (N.rTensor V + N.lTensor V) hN12 0 ≠
      ⨆ (a : ℤ) (b : ℤ) (_ : a + b = 0),
        LinearMap.range (TensorProduct.map
          (monodromyWeightFiltration N hN a).subtype
          (monodromyWeightFiltration N hN b).subtype) := by
  intro V N hN hN12 hEq
  let N12 := N.rTensor V + N.lTensor V
  have hsq : N12 ^ (1 + 1) = 0 := by
    let b := Pi.basisFun (ZMod 2) (Fin 2)
    let hb := b.tensorProduct b
    apply hb.ext; intro ⟨i, j⟩
    rw [pow_succ, pow_one, Module.End.mul_apply, LinearMap.zero_apply]
    have h0 : N (Pi.single (0 : Fin 2) (1 : ZMod 2)) = 0 := by
      ext r; fin_cases r <;> simp [N, jordanBlockTwo, Fin.isValue] <;> rfl
    have h1 : N (Pi.single (1 : Fin 2) (1 : ZMod 2)) = Pi.single (0 : Fin 2) (1 : ZMod 2) := by
      ext r; fin_cases r <;> simp [N, jordanBlockTwo, Fin.isValue]
    have hbij : hb (i, j) = Pi.single i (1 : ZMod 2) ⊗ₜ[ZMod 2] Pi.single j (1 : ZMod 2) := by
      rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
    rw [hbij]
    fin_cases i <;> fin_cases j <;>
      simp [N12, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, h0, h1,
        ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl]
  have hW0 : monodromyWeightFiltration N12 hN12 0 = LinearMap.ker (N12 ^ 1) :=
    by simpa using monodromyWeightFiltration_sub_one_eq_ker hN12 (n := 1) hsq
  let e0 : V := ![1, 0]
  let e1 : V := ![0, 1]
  have he0_mem : e0 ∈ monodromyWeightFiltration N hN (-1) := by
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num, monodromyWeightFiltration_neg_eq_range hN (n := 1) (jordanBlockTwo_sq (k := ZMod 2))]
    exact ⟨e1, by ext r; fin_cases r <;> simp [N, jordanBlockTwo, e0, e1]⟩
  have he1_mem : e1 ∈ monodromyWeightFiltration N hN 1 := by
    rw [monodromyWeightFiltration_eq_top_of_pow_eq_zero hN (n := 1) (jordanBlockTwo_sq (k := ZMod 2)) (by norm_num)]
    trivial
  have hmem_rhs : e0 ⊗ₜ[ZMod 2] e1 ∈
      ⨆ (a : ℤ) (b : ℤ) (_ : a + b = 0),
        LinearMap.range (TensorProduct.map
          (monodromyWeightFiltration N hN a).subtype
          (monodromyWeightFiltration N hN b).subtype) :=
    Submodule.mem_iSup_of_mem (-1) (Submodule.mem_iSup_of_mem 1
      (Submodule.mem_iSup_of_mem (by omega) ⟨⟨e0, he0_mem⟩ ⊗ₜ[ZMod 2] ⟨e1, he1_mem⟩, rfl⟩))
  have hmem_lhs : e0 ⊗ₜ[ZMod 2] e1 ∈ LinearMap.ker (N12 ^ 1) := by
    rw [← hW0, hEq]; exact hmem_rhs
  have hval : N12 (e0 ⊗ₜ[ZMod 2] e1) = e0 ⊗ₜ[ZMod 2] e0 := by
    have h0 : N e0 = 0 := by ext r; fin_cases r <;> simp [N, jordanBlockTwo, e0, Fin.isValue] <;> rfl
    have h1 : N e1 = e0 := by ext r; fin_cases r <;> simp [N, jordanBlockTwo, e0, e1, Fin.isValue]
    simp [N12, h0, h1]
  have h0eq : e0 ⊗ₜ[ZMod 2] e0 = 0 := by
    have := LinearMap.mem_ker.mp hmem_lhs; rw [pow_one] at this; rwa [hval] at this
  have hcoord : TensorProduct.map (LinearMap.proj (R := ZMod 2) (0 : Fin 2))
      (LinearMap.proj (R := ZMod 2) (0 : Fin 2)) (e0 ⊗ₜ[ZMod 2] e0) = (1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2) := by
    simp [e0]
  rw [h0eq, map_zero] at hcoord
  have h1ne : (1 : ZMod 2) ⊗ₜ[ZMod 2] (1 : ZMod 2) ≠ (0 : ZMod 2 ⊗[ZMod 2] ZMod 2) := by
    intro h
    have := congrArg (TensorProduct.rid (ZMod 2) (ZMod 2)) h
    simp at this
  exact h1ne hcoord.symm

/-- Sharpness of `CharZero k` for internal `Hom` compatibility: over `ZMod 2`, for the `2 × 2`
Jordan block `N = jordanBlockTwo`, there exists `f : End V` preserving `W_a(V, N)` for every
`a : ℤ` that does not lie in `W_0(End V, ad N)`. -/
theorem charTwo_hom_counterexample :
    let V := Fin 2 → ZMod 2
    let N : Module.End (ZMod 2) V := jordanBlockTwo
    let hN : IsNilpotent N := jordanBlockTwo_isNilpotent
    let NHom : Module.End (ZMod 2) (Module.End (ZMod 2) V) :=
      { toFun := fun f => N.comp f - f.comp N
        map_add' := fun f g => LinearMap.ext fun v => by simp; abel
        map_smul' := fun c f => LinearMap.ext fun v => by simp [smul_sub] }
    ∃ (hNHom : IsNilpotent NHom) (f : Module.End (ZMod 2) V),
      (∀ a : ℤ, (monodromyWeightFiltration N hN a).map f ≤ monodromyWeightFiltration N hN a) ∧
      f ∉ monodromyWeightFiltration NHom hNHom 0 := by
  intro V N hN NHom
  have hsq : NHom ^ (1 + 1) = 0 := by
    apply LinearMap.ext; intro f; apply LinearMap.ext; intro v
    have hN2 : ∀ w : V, N (N w) = 0 := fun w => by
      have hsqN := congrArg (fun g : Module.End (ZMod 2) V => g w) (jordanBlockTwo_sq (k := ZMod 2))
      simpa [pow_succ, pow_one, Module.End.mul_apply, N] using hsqN
    rw [pow_succ, pow_one, Module.End.mul_apply, LinearMap.zero_apply]
    change N (N (f v) - f (N v)) - (N (f (N v)) - f (N (N v))) = 0
    rw [map_sub, hN2 (f v), hN2 v, map_zero]
    ext r; change (0 - N (f (N v))) r - (N (f (N v)) - 0) r = 0
    simp only [zero_sub, sub_zero]
    fin_cases r <;> change -((N (f (N v))) _) - (N (f (N v))) _ = 0 <;>
      exact by generalize (N (f (N v))) _ = a; fin_cases a <;> decide
  have hNHom : IsNilpotent NHom := ⟨2, hsq⟩
  let f : Module.End (ZMod 2) V :=
    { toFun := fun v => ![0, v 1]
      map_add' := fun u v => by ext r; fin_cases r <;> rfl
      map_smul' := fun c v => by ext r; fin_cases r <;> rfl }
  refine ⟨hNHom, f, ?_, ?_⟩
  · intro a; rintro _ ⟨v, hv, rfl⟩
    by_cases h1 : a ≤ -2
    · rw [SetLike.mem_coe, monodromyWeightFiltration_eq_bot_of_pow_eq_zero hN (n := 1) (jordanBlockTwo_sq (k := ZMod 2))
        (by omega), Submodule.mem_bot] at hv
      rw [hv, map_zero]; exact Submodule.zero_mem _
    · by_cases h2 : a ≤ 0
      · have hv_ker : v ∈ LinearMap.ker (N ^ 1) :=
          (monodromyWeightFiltration_sub_one_eq_ker hN (n := 1) (jordanBlockTwo_sq (k := ZMod 2))) ▸
            (isMonodromyWeightFiltration_monodromyWeightFiltration N hN).mono h2 hv
        have hv1 : v 1 = 0 := by
          have := congrFun (LinearMap.mem_ker.mp hv_ker) 0
          simpa [N, jordanBlockTwo] using this
        have hf0 : f v = 0 := by ext r; fin_cases r <;> simp [f, hv1] <;> rfl
        rw [hf0]; exact Submodule.zero_mem _
      · rw [monodromyWeightFiltration_eq_top_of_pow_eq_zero hN (n := 1) (jordanBlockTwo_sq (k := ZMod 2))
          (by omega)]
        trivial
  · intro hf
    rw [show (0 : ℤ) = (1 : ℕ) - 1 by norm_num, monodromyWeightFiltration_sub_one_eq_ker hNHom (n := 1) hsq, pow_one, LinearMap.mem_ker] at hf
    have h0 := congrFun (congrArg (fun g : Module.End (ZMod 2) V => g ![0, 1]) hf) 0
    simp [NHom, N, jordanBlockTwo, f, Fin.isValue] at h0
    exact one_ne_zero h0

end MainSl2AndTensor

end TruthMines.Core.LinearAlgebra.MonodromyWeightFiltration
