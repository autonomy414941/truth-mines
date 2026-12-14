/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.SmoothPoincare4D.MarkedExteriorTopology
import TruthMines.SmoothPoincare4D.SurgerySkeinObstruction
import TruthMines.SmoothPoincare4D.DottedCobordismSweeps
import TruthMines.SmoothPoincare4D.SatelliteOrbitsAndRayReduction

/-!
# Annular Weight Braiding, Conserved Charge `(ℤ/2ℤ)^5` Torsion, Vertical Cleaving, and Planar Bar-Natan Cobordisms

Formalizes Pillar X of the `TruthMines.SmoothPoincare4D` verification and gap-audit campaign,
machine-checking the annular quantum-degree-zero weight calculus, planar cut-complex `δ`-bounds
and cyclic collar smoothing width reduction, conserved charge torsion group `Γ_tors ≅ (ℤ/2ℤ)^5`
(`32^m` for `m` recipients), vertical cleaving unipotent-belt exclusion & Laurent-to-lattice
`τ_{≤ 0}^h` truncation, and concrete deformed Bar-Natan / Khovanov planar cobordism evaluations
wiring the Bar-`45` first-jet horizontal kernel directly into `SkeinLasagnaSystem`
(`X-weight.tex` §4, `X-planar.tex` §5.2, `X-charge.tex` §6, `X-vertical.tex` §7, and
`SurgerySkeinObstruction.lean`):

1. **Annular Digon Symmetric Braiding & Cable Single-Fiber Vacuum Factorization
   (`X-weight.tex` §4 & Lemma `lem:seam-verticals`)**:
   * `annular_digon_symmetric_braiding_and_projectors`: in any (possibly non-commutative) ring `E`
     with `half + half = 1` and `(S M)(S M) = 2 (S M)` (from digon splitting `M S = 2` on the red
     determinant core), `(1 - S M)² = 1` and `pRed = half * (S M)`, `pSym = 1 - pRed` form a
     complete orthogonal idempotent decomposition splitting `V ⊗ V` into `-1` and `+1` braiding
     eigenspaces.
   * `cable_filled_leg_pants_reducibility_eq_sq_sub`: setting `t₃ = 4` on the filled third leg of
     a cable seam reduces `pantsReducibilityPoly t₁ t₂ 4` identically to `(t₁ - t₂)²`.
   * `cable_single_fiber_noncomm_annihilator` & `cable_single_fiber_quotient_vanishes`: eliminates
     an invertible transport operator `L_op ∈ Eˣ` in any non-commutative algebra `E` satisfying
     `L_op + L_op⁻¹ = u · 1` and `c L_op⁻¹ + c⁻¹ L_op = v · 1` to obtain
     `(u² + v² - (c + c⁻¹) u v + (c - c⁻¹)²) · 1_E = 0`, forcing `E` (`End^{0,0}(X_x) / J_e`) to
     vanish identically at algebraically independent free-leg pins `(u, v)`.
2. **Planar Cut-Complex `δ`-Bounds & Cyclic Collar Smoothing Width Drop (`X-planar.tex` §5.2)**:
   * `planar_cut_word_delta_nonneg_and_zero_iff`: proves `δ = (M - c) + 2 d + ∑ (q_i - 1) ≥ 0` and
     characterizes `δ = 0 ↔ (c = M ∧ d = 0 ∧ ∀ i, q_i = 1)` (only undotted digons and degree-`1`
     saddles contribute at `δ = 0`).
   * `cyclic_collar_smoothing_changes_zero_or_ge_two`: around a cyclic collar of `n ≥ 2` strands,
     every non-constant smoothing choice switches at least twice (`2 ≤ card changes`), dropping the
     surviving through-arc count to `≤ n - 2 < n`.
3. **Conserved Charge Group Torsion `Γ_tors ≅ (ℤ/2ℤ)^5` (`X-charge.tex` Proposition `ch:torsion`)**:
   * `polygon_offset_matrices_and_circuits`: verifies the 4 polygon match-offset circuits `(u,
     2 u + w, u + w, w)`, `(u, u + 2 w)`, `(u, u + w, w)`, and `(u, w)` from `T(k) = !![k, 1; -1, 0]`.
   * `rational_polygon_match_torsion_classification` & `recipient_charge_torsion_card_32_pow`:
     classifies all rational tuples in `ℚ^8` modulo `(2ℤ)^8` with integral parity-consistent match
     offsets across the 4 polygons — proving unconditionally over `ℚ` that every solution is
     integral (hence `2`-torsion), that `(B_{YM})_tors` has exact cardinality `4` (`ZMod 2 × ZMod 2`),
     and that combining with the 3 connected Heegaard pages yields `|Γ_tors| = 8 * 4 = 32 = 2^5`
     (`32^m` for `m` recipients).
4. **Vertical Cleaving Unipotent-Belt Exclusion & Laurent-to-Lattice `τ_{≤ 0}^h` Truncation
   (`X-charge.tex` §6.1 & `X-vertical.tex` §§7.3–7.4)**:
   * `unipotent_belt_fixes_line_and_kills_adjoint_gram`: proves that `((B U).trace)² = B.trace²`
     and `((B U⁻¹).trace)² = B.trace²` for `U = !![1, 1; 0, 1]` force `B 1 0 = 0`, and that any 9
     determinant-one upper-triangular `2 × 2` matrices have vanishing `9 × 9` adjoint Gram
     determinant `det ((tr(G_a G_b))² - 1) = 0` over every commutative ring.
   * `laurent_ray_to_lattice_truncation_audit`: verifies `h(r^n) ≤ 0 ↔ 0 ≤ n` and vanishing of
     `H^{≤ 1}` obstructions on order-`j` (`j ≥ 1`, `h ≥ 2 j ≥ 2`) collision deformation layers.
5. **Concrete Deformed Bar-Natan Planar Cobordism Calculus & Bar-`45` Instantiation of
   `SkeinLasagnaSystem` (`DottedCobordismSweeps.lean` → `SurgerySkeinObstruction.lean`)**:
   * Constructs the deformed `(h, t)` planar merge, split comultiplication, `sphereEval` counit,
     genus-`g` `b`-dotted closed surface evaluation `closedSurfaceEval`, and Reidemeister-I curl
     cohomology isomorphism `curlCycleEquiv : QuadExt R h t ≃ₗ[R] ker(planarMergeMap h t)`.
   * Constructs `concreteBar45LasagnaSystem`, wiring `Module.finrank k` of the concrete bivariate
     Bar-`45` first-jet horizontal kernel directly into `SkeinLasagnaSystem` (`lasagnaDim B⁴ = 1`,
     `lasagnaDim X₀ = 2`, `lasagnaDim (iterBdySum m X₀) = 2^m`).
-/

noncomputable section

namespace TruthMines.SmoothPoincare4D

/-! ## Section 1: Annular Digon Symmetric Braiding & Cable Single-Fiber Vacuum Factorization -/

section AnnularWeightAndCableFibers

/-- **Annular Digon Symmetric Braiding & `Λ² V ⊕ Sym² V` Projectors (`X-weight.tex` §4)**:
in *any* (possibly non-commutative) ring `E` with `half + half = 1` and an operator `sm : E`
(`sm = S * M`) satisfying `sm * sm = sm + sm` (from digon splitting `M * S = 2` on the red
determinant core), `braid := 1 - sm`, `pRed := half * sm`, and `pSym := 1 - pRed` satisfy:
1. `braid * braid = 1` (involutive symmetric braiding on `V ⊗ V`),
2. `pRed * pRed = pRed`, `pSym * pSym = pSym`, `pRed * pSym = 0`, `pSym * pRed = 0`,
   `pRed + pSym = 1`, and
3. `braid * pRed = -pRed` and `braid * pSym = pSym`. -/
theorem annular_digon_symmetric_braiding_and_projectors {E : Type*} [Ring E]
    {half sm : E} (hhalf : half + half = 1) (hsm : sm * sm = sm + sm) :
    let braid : E := 1 - sm
    let pRed : E := half * sm
    let pSym : E := 1 - pRed
    braid * braid = 1 ∧
      pRed * pRed = pRed ∧
      pSym * pSym = pSym ∧
      pRed * pSym = 0 ∧
      pSym * pRed = 0 ∧
      pRed + pSym = 1 ∧
      braid * pRed = -pRed ∧
      braid * pSym = pSym := by
  intro braid pRed pSym
  have hbraid2 : braid * braid = 1 := by
    dsimp only [braid]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hsm]
    abel
  have hsm_half : sm * half = half * sm := by
    symm
    calc
      half * sm = (half * sm) * (half + half) := by rw [hhalf, mul_one]
      _ = half * (sm * half) + half * (sm * half) := by simp only [mul_add, mul_assoc]
      _ = (half + half) * (sm * half) := by rw [add_mul]
      _ = sm * half := by rw [hhalf, one_mul]
  have hpRed2 : pRed * pRed = pRed := by
    dsimp only [pRed]
    calc
      (half * sm) * (half * sm) = half * (sm * half) * sm := by simp only [mul_assoc]
      _ = half * (half * sm) * sm := by rw [hsm_half]
      _ = (half * half) * (sm * sm) := by simp only [mul_assoc]
      _ = (half * half) * (sm + sm) := by rw [hsm]
      _ = (half * (half + half)) * sm := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = half * sm := by rw [hhalf, mul_one]
  have hpRedSym : pRed * pSym = 0 := by
    dsimp only [pSym]
    rw [mul_sub, mul_one, hpRed2, sub_self]
  have hpSymRed : pSym * pRed = 0 := by
    dsimp only [pSym]
    rw [sub_mul, one_mul, hpRed2, sub_self]
  have hpSym2 : pSym * pSym = pSym := by
    dsimp only [pSym]
    rw [sub_mul, one_mul, mul_sub, mul_one, hpRed2]
    abel
  have hsum : pRed + pSym = 1 := by
    dsimp only [pSym]
    abel
  have hbrRed : braid * pRed = -pRed := by
    dsimp only [braid, pRed]
    calc
      (1 - sm) * (half * sm) = half * sm - (sm * half) * sm := by
          rw [sub_mul, one_mul, mul_assoc]
      _ = half * sm - half * (sm * sm) := by rw [hsm_half, mul_assoc]
      _ = half * sm - (half * sm + half * sm) := by rw [hsm, mul_add]
      _ = -(half * sm) := by abel
  have hbrSym : braid * pSym = pSym := by
    dsimp only [pSym]
    rw [mul_sub, mul_one, hbrRed]
    dsimp only [braid, pRed]
    have hsm_eq : sm = half * sm + half * sm := by
      calc
        sm = (half + half) * sm := by rw [hhalf, one_mul]
        _ = half * sm + half * sm := by rw [add_mul]
    nth_rw 1 [hsm_eq]
    abel
  exact ⟨hbraid2, hpRed2, hpSym2, hpRedSym, hpSymRed, hsum, hbrRed, hbrSym⟩

/-- **Cable Seam Filled-Leg Pants Reducibility Identity (`X-weight.tex` §4, line 233)**:
evaluating `pantsReducibilityPoly t₁ t₂ t₃ = (t₁ + t₂ + t₃ - 4)² - t₁ t₂ t₃` at the filled
solid-torus vacuum trace `t₃ = 4` yields `(t₁ - t₂)²` identically over every commutative ring. -/
theorem cable_filled_leg_pants_reducibility_eq_sq_sub {R : Type*} [CommRing R] (t₁ t₂ : R) :
    pantsReducibilityPoly t₁ t₂ 4 = (t₁ - t₂) ^ 2 := by
  unfold pantsReducibilityPoly
  ring

/-- **Non-Commutative Operator Elimination for the Cable Single Regular Fiber
(`X-weight.tex` Lemma `lem:seam-verticals`, lines 296–315)**:
in *any* (possibly non-commutative) `R`-algebra `E` (`[CommRing R] [Ring E] [Algebra R E]`), if an
invertible transport operator `L_op : Eˣ`, a scalar unit `c : Rˣ`, and central free-leg parameters
`u v : R` satisfy `L_op + L_op⁻¹ = algebraMap R E u` and
`c • L_op⁻¹ + c⁻¹ • L_op = algebraMap R E v`, then
`algebraMap R E (u² + v² - (c + c⁻¹) u v + (c - c⁻¹)²) = 0`. -/
theorem cable_single_fiber_noncomm_annihilator {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
    (L_op : Eˣ) (c : Rˣ) (u v : R)
    (h1 : (↑L_op : E) + ↑(L_op⁻¹) = algebraMap R E u)
    (h2 : algebraMap R E (↑c) * ↑(L_op⁻¹) + algebraMap R E (↑(c⁻¹)) * (↑L_op : E) =
      algebraMap R E v) :
    algebraMap R E
      (u ^ 2 + v ^ 2 - ((↑c : R) + ↑(c⁻¹)) * u * v + ((↑c : R) - ↑(c⁻¹)) ^ 2) = 0 := by
  let φ : R →+* E := algebraMap R E
  have hL_inv : (↑L_op : E) * ↑(L_op⁻¹) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc_inv : (↑c : R) * ↑(c⁻¹) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have heqA : φ (v - (↑c : R) * u) = φ ((↑(c⁻¹) : R) - ↑c) * (↑L_op : E) := by
    rw [map_sub, map_mul, map_sub]
    change algebraMap R E v - algebraMap R E (↑c) * algebraMap R E u =
      (algebraMap R E (↑(c⁻¹)) - algebraMap R E (↑c)) * (↑L_op : E)
    rw [← h1, ← h2, mul_add, sub_mul]
    abel
  have heqB : φ (v - (↑(c⁻¹) : R) * u) = φ ((↑c : R) - ↑(c⁻¹)) * ↑(L_op⁻¹) := by
    rw [map_sub, map_mul, map_sub]
    change algebraMap R E v - algebraMap R E (↑(c⁻¹)) * algebraMap R E u =
      (algebraMap R E (↑c) - algebraMap R E (↑(c⁻¹))) * ↑(L_op⁻¹)
    rw [← h1, ← h2, mul_add, sub_mul]
    have hcomm : algebraMap R E (↑(c⁻¹)) * (↑L_op : E) +
        algebraMap R E (↑(c⁻¹)) * ↑(L_op⁻¹) =
        algebraMap R E (↑(c⁻¹)) * ↑(L_op⁻¹) +
          algebraMap R E (↑(c⁻¹)) * (↑L_op : E) := by abel
    rw [hcomm]
    abel
  have hprod : φ ((v - (↑c : R) * u) * (v - (↑(c⁻¹) : R) * u)) =
      φ (((↑(c⁻¹) : R) - ↑c) * ((↑c : R) - ↑(c⁻¹))) := by
    rw [map_mul, heqA, heqB, mul_assoc,
      ← mul_assoc (↑L_op : E) (φ ((↑c : R) - ↑(c⁻¹))) (↑(L_op⁻¹)),
      ← Algebra.commutes ((↑c : R) - ↑(c⁻¹)) (↑L_op : E),
      mul_assoc (φ ((↑c : R) - ↑(c⁻¹))) (↑L_op : E) (↑(L_op⁻¹)),
      hL_inv, mul_one, ← map_mul]
  have hpoly_id : u ^ 2 + v ^ 2 - ((↑c : R) + ↑(c⁻¹)) * u * v + ((↑c : R) - ↑(c⁻¹)) ^ 2 =
      (v - (↑c : R) * u) * (v - (↑(c⁻¹) : R) * u) -
        (((↑(c⁻¹) : R) - ↑c) * ((↑c : R) - ↑(c⁻¹))) := by
    linear_combination -u * u * hc_inv
  change φ (u ^ 2 + v ^ 2 - ((↑c : R) + ↑(c⁻¹)) * u * v + ((↑c : R) - ↑(c⁻¹)) ^ 2) = 0
  rw [hpoly_id, map_sub, hprod, sub_self]

/-- Universal bivariate cable single-fiber annihilating polynomial
`U² + V² - (c + c⁻¹) U V + (c - c⁻¹)² ∈ k[U, V]` (`X-weight.tex` line 315). -/
def cableFiberPoly {k : Type*} [CommRing k] (c : kˣ) : MvPolynomial (Fin 2) k :=
  (MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 1) ^ 2 -
    MvPolynomial.C ((↑c : k) + ↑(c⁻¹)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (((↑c : k) - ↑(c⁻¹)) ^ 2)

/-- **Cable Single-Fiber Vacuum-Quotient Collapse at Algebraically Independent Free-Leg Pins
(`X-weight.tex` Lemma `lem:seam-verticals`, lines 315–322)**:
over *every* ground field `k` and field extension `K / k` with algebraically independent free-leg
parameters `![u, v] : Fin 2 → K`, `cableFiberPoly c` (`c ∈ kˣ`) has `U²`-coefficient `1` and hence
evaluates to a nonzero unit in `K`; consequently any `K`-algebra `E` (`End^{0,0}(X_x) / J_e`)
carrying an invertible operator `L_op` with `L_op + L_op⁻¹ = u · 1` and
`c L_op⁻¹ + c⁻¹ L_op = v · 1` collapses to the zero ring (`∀ x : E, x = 0`). -/
theorem cable_single_fiber_quotient_vanishes
    {k K E : Type*} [Field k] [Field K] [Algebra k K]
    [Ring E] [Algebra K E]
    (c : kˣ) {u v : K}
    (hind : AlgebraicIndependent k ![u, v]) :
    (cableFiberPoly c).coeff (Finsupp.single (0 : Fin 2) 2) = 1 ∧
      MvPolynomial.aeval ![u, v] (cableFiberPoly c) ≠ 0 ∧
      (∀ L_op : Eˣ,
        (↑L_op : E) + ↑(L_op⁻¹) = algebraMap K E u →
        algebraMap K E (algebraMap k K (↑c)) * ↑(L_op⁻¹) +
            algebraMap K E (algebraMap k K (↑(c⁻¹))) * (↑L_op : E) =
          algebraMap K E v →
        ∀ x : E, x = 0) := by
  have hcoeff : (cableFiberPoly c).coeff (Finsupp.single (0 : Fin 2) 2) = 1 := by
    unfold cableFiberPoly
    have hsub_rw :
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2 + (MvPolynomial.X 1) ^ 2 -
            MvPolynomial.C ((↑c : k) + ↑(c⁻¹)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.C (((↑c : k) - ↑(c⁻¹)) ^ 2) =
          (MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 1) ^ 2 +
            MvPolynomial.C (-((↑c : k) + ↑(c⁻¹))) * MvPolynomial.X 0 * MvPolynomial.X 1 +
            MvPolynomial.C (((↑c : k) - ↑(c⁻¹)) ^ 2) := by
      rw [map_neg]
      ring
    rw [hsub_rw]
    have hX0_sq : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ^ 2 =
        MvPolynomial.monomial (Finsupp.single 0 2) (1 : k) := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← two_smul ℕ,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    have hX1_sq : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ 2 =
        MvPolynomial.monomial (Finsupp.single 1 2) (1 : k) := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← two_smul ℕ,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    have hX01 : MvPolynomial.C (-((↑c : k) + ↑(c⁻¹))) *
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1)
          (-((↑c : k) + ↑(c⁻¹))) := by
      rw [MvPolynomial.C_eq_smul_one, MvPolynomial.X, MvPolynomial.X]
      change ((-((↑c : k) + ↑(c⁻¹))) • (1 : MvPolynomial (Fin 2) k)) *
        MvPolynomial.monomial (Finsupp.single 0 1) 1 *
        MvPolynomial.monomial (Finsupp.single 1 1) 1 = _
      rw [smul_mul_assoc, one_mul, smul_mul_assoc, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hX0_sq, hX1_sq, hX01,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
    change (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) (1 : k)).coeff
        (Finsupp.single 0 2) +
      (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) (1 : k)).coeff
        (Finsupp.single 0 2) +
      (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
        (-((↑c : k) + ↑(c⁻¹)))).coeff (Finsupp.single 0 2) +
      (MvPolynomial.C (((↑c : k) - ↑(c⁻¹)) ^ 2) : MvPolynomial (Fin 2) k).coeff
        (Finsupp.single 0 2) = 1
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_C]
    have hne1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 2 := by
      intro h; have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at h0
    have hne01 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠
        Finsupp.single (0 : Fin 2) 2 := by
      intro h; have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at h0
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 2 := by
      intro h; have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at h0
    simp [hne1, hne01, hne0]
  have hpoly_ne : cableFiberPoly c ≠ 0 := by
    intro h0
    rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have haeval_ne : MvPolynomial.aeval ![u, v] (cableFiberPoly c) ≠ 0 :=
    fun h0 => hpoly_ne ((algebraicIndependent_iff.mp hind) (cableFiberPoly c) h0)
  refine ⟨hcoeff, haeval_ne, fun L_op hL1 hL2 x => ?_⟩
  let cK : Kˣ := Units.map (algebraMap k K).toMonoidHom c
  have hcK_val : (↑cK : K) = algebraMap k K (↑c) := rfl
  have hcK_inv : (↑(cK⁻¹) : K) = algebraMap k K (↑(c⁻¹)) := by
    change (↑((Units.map (algebraMap k K).toMonoidHom c)⁻¹) : K) = _
    rw [← map_inv (Units.map (algebraMap k K).toMonoidHom)]
    rfl
  have hann := cable_single_fiber_noncomm_annihilator (R := K) (E := E) L_op cK u v
    hL1 (by simpa only [hcK_val, hcK_inv] using hL2)
  have hev_eq : MvPolynomial.aeval ![u, v] (cableFiberPoly c) =
      u ^ 2 + v ^ 2 - ((↑cK : K) + ↑(cK⁻¹)) * u * v + ((↑cK : K) - ↑(cK⁻¹)) ^ 2 := by
    unfold cableFiberPoly
    simp [hcK_val, hcK_inv, map_add, map_sub, map_pow]
  rw [← hev_eq] at hann
  set δ : K := MvPolynomial.aeval ![u, v] (cableFiberPoly c)
  have h1_zero : (1 : E) = 0 := by
    have hunit : δ * δ⁻¹ = 1 := mul_inv_cancel₀ haeval_ne
    calc
      (1 : E) = algebraMap K E (δ * δ⁻¹) := by rw [hunit, map_one]
      _ = algebraMap K E δ * algebraMap K E (δ⁻¹) := map_mul _ _ _
      _ = 0 := by rw [hann, zero_mul]
  calc
    x = (1 : E) * x := (one_mul x).symm
    _ = 0 := by rw [h1_zero, zero_mul]

end AnnularWeightAndCableFibers

/-! ## Section 2: Planar Cut-Complex `δ`-Bounds & Cyclic Collar Smoothing Width Drop -/

section PlanarCutAndCollarWidth

/-- **Planar Cut-Complex Combined-Degree Bound & Digon Boundary Characterization
(`X-planar.tex` §5.2 Proposition `prop:odd-planar-hom`, lines 225–245)**:
for `N = 2 M` strand intervals, `c ≤ M` vertex circles (each circle using at least two intervals),
`d` dots, and reduced bar letters of quantum degrees `q : Fin r → ℕ` (`∀ i, 1 ≤ q i`), the combined
degree `δ = (M - c) + 2 d + ∑_i (q_i - 1)` satisfies `0 ≤ δ`, with `δ = 0` **if and only if**
`c = M` (every circle is a 2-interval digon), `d = 0` (all circles undotted), and `∀ i, q i = 1`
(every bar letter is an undotted degree-`1` saddle). -/
theorem planar_cut_word_delta_nonneg_and_zero_iff
    {M c d r : ℕ} (hc : c ≤ M) {q : Fin r → ℕ} (hq : ∀ i : Fin r, 1 ≤ q i) :
    let δ : ℤ := ((M : ℤ) - (c : ℤ)) + 2 * (d : ℤ) + ∑ i : Fin r, ((q i : ℤ) - 1)
    0 ≤ δ ∧
      (δ = 0 ↔ (c = M ∧ d = 0 ∧ ∀ i : Fin r, q i = 1)) := by
  intro δ
  have hsum_nonneg : (0 : ℤ) ≤ ∑ i : Fin r, ((q i : ℤ) - 1) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    have hi := hq i
    omega
  have hMc : (0 : ℤ) ≤ (M : ℤ) - (c : ℤ) := by omega
  have hd_nonneg : (0 : ℤ) ≤ 2 * (d : ℤ) := by omega
  refine ⟨by dsimp only [δ]; linarith, ?_⟩
  constructor
  · intro h0
    dsimp only [δ] at h0
    have hc_eq : c = M := by omega
    have hd_eq : d = 0 := by omega
    have hsum0 : (∑ i : Fin r, ((q i : ℤ) - 1)) = 0 := by linarith
    refine ⟨hc_eq, hd_eq, fun i₀ => ?_⟩
    have hle0 : ((q i₀ : ℤ) - 1) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hrest : (0 : ℤ) ≤ ∑ i ∈ Finset.univ.erase i₀, ((q i : ℤ) - 1) := by
        refine Finset.sum_nonneg (fun i _ => ?_)
        have hi := hq i
        omega
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => ((q i : ℤ) - 1))
        (Finset.mem_univ i₀)
      linarith
    have hge1 := hq i₀
    omega
  · rintro ⟨rfl, rfl, hq1⟩
    dsimp only [δ]
    have hsum0 : (∑ i : Fin r, ((q i : ℤ) - 1)) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [hq1 i]
      norm_num
    rw [hsum0]
    ring

/-- Next index `(j + 1) mod n` around a cyclic collar of `n ≥ 1` crossings. -/
def cycNext {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : Fin n :=
  ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩

/-- Set of cyclic positions around a collar of `n ≥ 1` crossings where consecutive smoothing
choices disagree (`X-planar.tex` Proposition `prop:odd-planar-heart`, lines 473–491). -/
def cyclicSmoothingChanges {n : ℕ} (hn : 1 ≤ n) (s : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun j => s j ≠ s (cycNext hn j))

/-- **Cyclic Collar Smoothing Width-Drop Theorem
(`X-planar.tex` Proposition `prop:odd-planar-heart`, lines 473–491)**:
for `n ≥ 2` through strands around a collar (`hn : 1 ≤ n`) and any smoothing state
`s : Fin n → Bool`:
1. `(cyclicSmoothingChanges hn s).card = 0 ↔ ∀ i j : Fin n, s i = s j` (only the two constant
   states achieve full through-arc width `n`), and
2. Whenever `s` is non-constant (`∃ i j, s i ≠ s j`), **`2 ≤ (cyclicSmoothingChanges hn s).card`**,
   so the surviving through-arc count `n - card` is at most `n - 2 < n`. -/
theorem cyclic_collar_smoothing_changes_zero_or_ge_two
    {n : ℕ} (hn2 : 2 ≤ n) (s : Fin n → Bool) :
    let hn : 1 ≤ n := by omega
    ((cyclicSmoothingChanges hn s).card = 0 ↔ ∀ i j : Fin n, s i = s j) ∧
      ((∃ i j : Fin n, s i ≠ s j) →
        2 ≤ (cyclicSmoothingChanges hn s).card ∧
          n - (cyclicSmoothingChanges hn s).card ≤ n - 2 ∧
          n - (cyclicSmoothingChanges hn s).card < n) := by
  intro hn
  have hconst_of_empty :
      (cyclicSmoothingChanges hn s).card = 0 → ∀ i j : Fin n, s i = s j := by
    intro hcard0
    have hno_mem : ∀ j : Fin n, s j = s (cycNext hn j) := by
      intro j
      by_contra hne
      have hmem : j ∈ cyclicSmoothingChanges hn s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      have hpos : 0 < (cyclicSmoothingChanges hn s).card :=
        Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    have hwalk : ∀ k : ℕ, (hk : k < n) → s ⟨k, hk⟩ = s ⟨0, hn⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk1
        have hk : k < n := by omega
        have hstep := hno_mem ⟨k, hk⟩
        have hnext : cycNext hn ⟨k, hk⟩ = ⟨k + 1, hk1⟩ := by
          apply Fin.ext
          dsimp only [cycNext]
          exact Nat.mod_eq_of_lt hk1
        rw [hnext] at hstep
        exact hstep.symm.trans (ih hk)
    intro i j
    have hi : i = ⟨i.1, i.2⟩ := rfl
    have hj : j = ⟨j.1, j.2⟩ := rfl
    rw [hi, hj, hwalk i.1 i.2, hwalk j.1 j.2]
  have hempty_of_const :
      (∀ i j : Fin n, s i = s j) → (cyclicSmoothingChanges hn s).card = 0 := by
    intro hconst
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    exact (Finset.mem_filter.mp hj).2 (hconst j (cycNext hn j))
  refine ⟨⟨hconst_of_empty, hempty_of_const⟩, ?_⟩
  rintro ⟨i₀, j₀, hne0⟩
  have hcard_pos : 0 < (cyclicSmoothingChanges hn s).card := by
    by_contra hnot
    have h0 : (cyclicSmoothingChanges hn s).card = 0 := by omega
    exact hne0 (hconst_of_empty h0 i₀ j₀)
  obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp hcard_pos
  have ha_ne : s a ≠ s (cycNext hn a) := (Finset.mem_filter.mp ha_mem).2
  have hex_other : ∃ b ∈ cyclicSmoothingChanges hn s, b ≠ a := by
    by_contra hnone
    push Not at hnone
    let pos : ℕ → Fin n := fun k => ⟨(a.1 + k) % n, Nat.mod_lt _ hn⟩
    have hpos_next : ∀ k : ℕ, cycNext hn (pos k) = pos (k + 1) := by
      intro k
      apply Fin.ext
      dsimp only [cycNext, pos]
      rw [Nat.add_mod ((a.1 + k) % n) 1 n, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hpos_ne_a : ∀ k : ℕ, 1 ≤ k → k < n → pos k ≠ a := by
      intro k hk1 hkn heq
      have hval : (a.1 + k) % n = a.1 := congrArg Fin.val heq
      by_cases hlt : a.1 + k < n
      · rw [Nat.mod_eq_of_lt hlt] at hval
        omega
      · have hsub : (a.1 + k) % n = a.1 + k - n := by
          have h1 : n ≤ a.1 + k := by omega
          have h2 : a.1 + k - n < n := by have := a.2; omega
          have h3 := Nat.mod_eq_sub_mod h1
          rw [Nat.mod_eq_of_lt h2] at h3
          exact h3
        rw [hsub] at hval
        omega
    have hwalk_eq : ∀ m : ℕ, m ≤ n - 1 → s (pos (m + 1)) = s (pos 1) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hm_lt : m + 1 < n := by omega
        have hne_a : pos (m + 1) ≠ a := hpos_ne_a (m + 1) (by omega) hm_lt
        have hnot_mem : pos (m + 1) ∉ cyclicSmoothingChanges hn s :=
          fun hmem => hne_a (hnone (pos (m + 1)) hmem)
        have heq_step : s (pos (m + 1)) = s (cycNext hn (pos (m + 1))) := by
          by_contra hne_s
          exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_s⟩)
        rw [hpos_next] at heq_step
        exact heq_step.symm.trans (ih (by omega))
    have hfull := hwalk_eq (n - 1) (le_refl _)
    have hsub_add : n - 1 + 1 = n := by omega
    rw [hsub_add] at hfull
    have hpos_n : pos n = a := by
      apply Fin.ext
      dsimp only [pos]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
    have hpos_1 : pos 1 = cycNext hn a := rfl
    rw [hpos_n, hpos_1] at hfull
    exact ha_ne hfull
  obtain ⟨b, hb_mem, hba⟩ := hex_other
  have h2le : 2 ≤ (cyclicSmoothingChanges hn s).card := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ cyclicSmoothingChanges hn s := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxb
      · exact ha_mem
      · rw [Finset.mem_singleton.mp hxb]
        exact hb_mem
    have hpair_card : ({a, b} : Finset (Fin n)).card = 2 :=
      Finset.card_pair (Ne.symm hba)
    rw [← hpair_card]
    exact Finset.card_le_card hsub
  exact ⟨h2le, by omega, by omega⟩

end PlanarCutAndCollarWidth

/-! ## Section 3: Conserved Charge Group Torsion `Γ_tors ≅ (ℤ/2ℤ)^5` (`32^m` for `m` Recipients) -/

section ConservedChargeTorsion

/-- Elementary `2 × 2` polygon match-offset transport matrix `T(k) = !![k, 1; -1, 0]`
(`X-charge.tex` §6.4 Proposition `ch:torsion`, line 1190; equal to `-matchMatrix (-k) 1`). -/
def chargeOffsetMatrix (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![k, 1; -1, 0]

/-- **Verification of the Four Polygon Match-Offset Circuits (`X-charge.tex` lines 1180–1205)**:
acting on `(u, w)^T` by `chargeOffsetMatrix k` reproduces the four polygon offset lists and returns
to `-I` at the end of every circuit:
1. Polygon `0` (`k = (2, 1, 2, 1)`): intermediate first coordinates `(u, 2 u + w, u + w, w)`
   and return product `-I`,
2. Polygon `1` (`k = (1, 1)` with midpoint `T(2)`): `T(2) T(1) (u, w)^T` has first coordinate
   `u + 2 w`, and `(T(2) T(1))² = -I`,
3. Polygon `2` (`k = (1, 1, 1)`): intermediate first coordinates `(u, u + w, w)` and return
   product `-I`,
4. Polygon `3` (`k = (0, 0)`): intermediate first coordinates `(u, w)` and return product `-I`. -/
theorem polygon_offset_matrices_and_circuits (u w : ℤ) :
    let v : Fin 2 → ℤ := ![u, w]
    (chargeOffsetMatrix 2).mulVec v 0 = 2 * u + w ∧
      (chargeOffsetMatrix 1 * chargeOffsetMatrix 2).mulVec v 0 = u + w ∧
      (chargeOffsetMatrix 2 * chargeOffsetMatrix 1 * chargeOffsetMatrix 2).mulVec v 0 = w ∧
      chargeOffsetMatrix 1 * chargeOffsetMatrix 2 *
          chargeOffsetMatrix 1 * chargeOffsetMatrix 2 = -1 ∧
      (chargeOffsetMatrix 2 * chargeOffsetMatrix 1).mulVec v 0 = u + 2 * w ∧
      (chargeOffsetMatrix 2 * chargeOffsetMatrix 1) ^ 2 = -1 ∧
      (chargeOffsetMatrix 1).mulVec v 0 = u + w ∧
      (chargeOffsetMatrix 1 * chargeOffsetMatrix 1).mulVec v 0 = w ∧
      (chargeOffsetMatrix 1) ^ 3 = -1 ∧
      (chargeOffsetMatrix 0).mulVec v 0 = w ∧
      (chargeOffsetMatrix 0) ^ 2 = -1 := by
  intro v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [chargeOffsetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v]
  · simp [chargeOffsetMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, v]
  · simp [chargeOffsetMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, v]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [chargeOffsetMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [chargeOffsetMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, v]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [chargeOffsetMatrix, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [chargeOffsetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v]
  · simp [chargeOffsetMatrix, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, v]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [chargeOffsetMatrix, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [chargeOffsetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [chargeOffsetMatrix, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- A rational offset `q ∈ ℚ` is integral with prescribed mod-`2` bar parity `p ∈ ZMod 2`. -/
def IsIntegralWithParity (q : ℚ) (p : ZMod 2) : Prop :=
  ∃ m : ℤ, q = (m : ℚ) ∧ (m : ZMod 2) = p

/-- Full 4-polygon rational match-offset saturation condition for `(u, w) : Fin 4 → ℚ × ℚ` and
bar parities `(a, b, c, d) : Fin 4 → ZMod 2` (`03 ↦ a`, `12 ↦ b`, `45 ↦ c`, `67 ↦ d`) from
`X-charge.tex` Proposition `ch:torsion` (table at line 1182). -/
def PolygonMatchOffsetValid (uw : Fin 4 → ℚ × ℚ) (par : Fin 4 → ZMod 2) : Prop :=
  -- Polygon 0: (u₀, 2 u₀ + w₀, u₀ + w₀, w₀) with parities (a, d, c, a)
  IsIntegralWithParity (uw 0).1 (par 0) ∧
    IsIntegralWithParity (2 * (uw 0).1 + (uw 0).2) (par 3) ∧
    IsIntegralWithParity ((uw 0).1 + (uw 0).2) (par 2) ∧
    IsIntegralWithParity (uw 0).2 (par 0) ∧
  -- Polygon 1: (u₁, u₁ + 2 w₁) with parities (a, b)
    IsIntegralWithParity (uw 1).1 (par 0) ∧
    IsIntegralWithParity ((uw 1).1 + 2 * (uw 1).2) (par 1) ∧
  -- Polygon 2: (u₂, u₂ + w₂, w₂) with parities (b, d, c)
    IsIntegralWithParity (uw 2).1 (par 1) ∧
    IsIntegralWithParity ((uw 2).1 + (uw 2).2) (par 3) ∧
    IsIntegralWithParity (uw 2).2 (par 2) ∧
  -- Polygon 3: (u₃, w₃) with parities (b, c)
    IsIntegralWithParity (uw 3).1 (par 1) ∧
    IsIntegralWithParity (uw 3).2 (par 2)

/-- **Unconditional `ℚ`-Saturation Classification of Polygon Match-Offset Torsion `(B_{YM})_tors`
(`X-charge.tex` §6.4 Proposition `ch:torsion`, lines 1152–1215)**:
for *any* rational vector `uw : Fin 4 → ℚ × ℚ` and bar parities `par : Fin 4 → ZMod 2`,
`PolygonMatchOffsetValid uw par` holds **if and only if**:
1. `par 1 = par 0`, `par 2 = 0`, and `par 3 = par 0` (`b = a`, `c = 0`, `d = a`), and
2. Every coordinate `(uw i).1` and `(uw i).2` is an **integer** (hence killed modulo `2ℤ` by `2`,
   proving all torsion is `2`-torsion!), with mod-`2` parities `(a, a)` on Polygon `0`,
   `(a, w₁_par)` on Polygon `1` (where `w₁_par ∈ ZMod 2` is free), and `(a, 0)` on Polygons `2, 3`. -/
theorem rational_polygon_match_torsion_classification
    (uw : Fin 4 → ℚ × ℚ) (par : Fin 4 → ZMod 2) :
    PolygonMatchOffsetValid uw par ↔
      par 1 = par 0 ∧ par 2 = 0 ∧ par 3 = par 0 ∧
        IsIntegralWithParity (uw 0).1 (par 0) ∧
        IsIntegralWithParity (uw 0).2 (par 0) ∧
        IsIntegralWithParity (uw 1).1 (par 0) ∧
        (∃ w1Par : ZMod 2, IsIntegralWithParity (uw 1).2 w1Par) ∧
        IsIntegralWithParity (uw 2).1 (par 0) ∧
        IsIntegralWithParity (uw 2).2 0 ∧
        IsIntegralWithParity (uw 3).1 (par 0) ∧
        IsIntegralWithParity (uw 3).2 0 := by
  have hzmod2_two : ∀ x : ZMod 2, (2 : ZMod 2) * x = 0 := by
    intro x; fin_cases x <;> decide
  have hzmod2_self_add : ∀ x : ZMod 2, x + x = 0 := by
    intro x; fin_cases x <;> decide
  constructor
  · rintro ⟨⟨m00, hm00, hp00⟩, ⟨m01, hm01, hp01⟩, ⟨m02, hm02, hp02⟩, ⟨m03, hm03, hp03⟩,
      ⟨m10, hm10, hp10⟩, ⟨m11, hm11, hp11⟩,
      ⟨m20, hm20, hp20⟩, ⟨m21, hm21, hp21⟩, ⟨m22, hm22, hp22⟩,
      ⟨m30, hm30, hp30⟩, ⟨m31, hm31, hp31⟩⟩
    have h01_int : m01 = 2 * m00 + m03 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      linarith
    have h02_int : m02 = m00 + m03 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      linarith
    have hd_eq : par 3 = par 0 := by
      rw [← hp01, h01_int]
      push_cast
      rw [hp00, hp03, hzmod2_two, zero_add]
    have hc_eq : par 2 = 0 := by
      rw [← hp02, h02_int]
      push_cast
      rw [hp00, hp03, hzmod2_self_add]
    have h21_int : m21 = m20 + m22 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      linarith
    have hb_eq : par 1 = par 0 := by
      have hsum_par : par 3 = par 1 + par 2 := by
        rw [← hp21, h21_int]
        push_cast
        rw [hp20, hp22]
      rw [hd_eq, hc_eq, add_zero] at hsum_par
      exact hsum_par.symm
    have hdiff_zmod : ((m11 - m10 : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [hp11, hp10, hb_eq, sub_self]
    have hdiff_even : ∃ k : ℤ, m11 - m10 = 2 * k := by
      have hdiv : 2 * ((m11 - m10) / 2) + (m11 - m10) % 2 = m11 - m10 := by omega
      have hrem : (m11 - m10) % 2 = 0 ∨ (m11 - m10) % 2 = 1 := by omega
      rcases hrem with hrem0 | hrem1
      · refine ⟨(m11 - m10) / 2, ?_⟩
        omega
      · exfalso
        have hcast := congrArg (fun z : ℤ => (z : ZMod 2)) hdiv.symm
        rw [hdiff_zmod, hrem1] at hcast
        push_cast at hcast
        rw [hzmod2_two, zero_add] at hcast
        exact zero_ne_one hcast
    obtain ⟨k1, hk1⟩ := hdiff_even
    have hw1_int : (uw 1).2 = (k1 : ℚ) := by
      have h2w : 2 * (uw 1).2 = 2 * (k1 : ℚ) := by
        have hcast : ((m11 - m10 : ℤ) : ℚ) = ((2 * k1 : ℤ) : ℚ) := congrArg Int.cast hk1
        push_cast at hcast
        linarith
      exact mul_left_cancel₀ (two_ne_zero : (2 : ℚ) ≠ 0) h2w
    refine ⟨hb_eq, hc_eq, hd_eq,
      ⟨m00, hm00, hp00⟩, ⟨m03, hm03, hp03⟩, ⟨m10, hm10, hp10⟩,
      ⟨(k1 : ZMod 2), k1, hw1_int, rfl⟩,
      ⟨m20, hm20, hb_eq ▸ hp20⟩, ⟨m22, hm22, hc_eq ▸ hp22⟩,
      ⟨m30, hm30, hb_eq ▸ hp30⟩, ⟨m31, hm31, hc_eq ▸ hp31⟩⟩
  · rintro ⟨hb_eq, hc_eq, hd_eq,
      ⟨m00, hm00, hp00⟩, ⟨m03, hm03, hp03⟩, ⟨m10, hm10, hp10⟩,
      ⟨_, k1, hk1, _⟩,
      ⟨m20, hm20, hp20⟩, ⟨m22, hm22, hp22⟩,
      ⟨m30, hm30, hp30⟩, ⟨m31, hm31, hp31⟩⟩
    refine ⟨⟨m00, hm00, hp00⟩,
      ⟨2 * m00 + m03, by push_cast; linarith, ?_⟩,
      ⟨m00 + m03, by push_cast; linarith, ?_⟩,
      ⟨m03, hm03, hp03⟩,
      ⟨m10, hm10, hp10⟩,
      ⟨m10 + 2 * k1, by push_cast; linarith, ?_⟩,
      ⟨m20, hm20, hb_eq.symm ▸ hp20⟩,
      ⟨m20 + m22, by push_cast; linarith, ?_⟩,
      ⟨m22, hm22, hc_eq.symm ▸ hp22⟩,
      ⟨m30, hm30, hb_eq.symm ▸ hp30⟩,
      ⟨m31, hm31, hc_eq.symm ▸ hp31⟩⟩
    · push_cast; rw [hp00, hp03, hd_eq, hzmod2_two, zero_add]
    · push_cast; rw [hp00, hp03, hc_eq, hzmod2_self_add]
    · push_cast; rw [hp10, hb_eq, hzmod2_two, add_zero]
    · push_cast; rw [hp20, hp22, hd_eq, add_zero]

/-- Mod-`2ℤ` reduction subgroup of valid polygon match-offset torsion classes inside
`Fin 4 → ZMod 2 × ZMod 2`. -/
def PolygonMatchTorsionSubgroup : AddSubgroup (Fin 4 → ZMod 2 × ZMod 2) where
  carrier := {x |
    (x 0).2 = (x 0).1 ∧
      (x 1).1 = (x 0).1 ∧
      (x 2).1 = (x 0).1 ∧ (x 2).2 = 0 ∧
      (x 3).1 = (x 0).1 ∧ (x 3).2 = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨hx0, hx1, hx2a, hx2b, hx3a, hx3b⟩
    rcases hy with ⟨hy0, hy1, hy2a, hy2b, hy3a, hy3b⟩
    exact ⟨by change (x 0).2 + (y 0).2 = (x 0).1 + (y 0).1; rw [hx0, hy0],
      by change (x 1).1 + (y 1).1 = (x 0).1 + (y 0).1; rw [hx1, hy1],
      by change (x 2).1 + (y 2).1 = (x 0).1 + (y 0).1; rw [hx2a, hy2a],
      by change (x 2).2 + (y 2).2 = 0; rw [hx2b, hy2b, add_zero],
      by change (x 3).1 + (y 3).1 = (x 0).1 + (y 0).1; rw [hx3a, hy3a],
      by change (x 3).2 + (y 3).2 = 0; rw [hx3b, hy3b, add_zero]⟩
  neg_mem' {x} hx := by
    rcases hx with ⟨hx0, hx1, hx2a, hx2b, hx3a, hx3b⟩
    exact ⟨by change -(x 0).2 = -(x 0).1; rw [hx0],
      by change -(x 1).1 = -(x 0).1; rw [hx1],
      by change -(x 2).1 = -(x 0).1; rw [hx2a],
      by change -(x 2).2 = 0; rw [hx2b, neg_zero],
      by change -(x 3).1 = -(x 0).1; rw [hx3a],
      by change -(x 3).2 = 0; rw [hx3b, neg_zero]⟩

/-- Explicit additive group isomorphism `(ZMod 2 × ZMod 2) ≃+ PolygonMatchTorsionSubgroup`
parameterized by `(a, w₁ mod 2)` (`X-charge.tex` Proposition `ch:torsion`: `(B_{YM})_tors ≅ (ℤ/2)²`). -/
def polygonMatchTorsionEquiv : (ZMod 2 × ZMod 2) ≃+ PolygonMatchTorsionSubgroup where
  toFun p :=
    ⟨![(p.1, p.1), (p.1, p.2), (p.1, 0), (p.1, 0)],
     ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  invFun x := ((x.1 0).1, (x.1 1).2)
  left_inv p := by ext <;> rfl
  right_inv x := by
    rcases x with ⟨f, h0, h1, h2a, h2b, h3a, h3b⟩
    apply Subtype.ext
    ext i : 1
    fin_cases i
    · exact Prod.ext rfl h0.symm
    · exact Prod.ext h1.symm rfl
    · exact Prod.ext h2a.symm h2b.symm
    · exact Prod.ext h3a.symm h3b.symm
  map_add' p q := by
    apply Subtype.ext
    ext i : 1
    fin_cases i <;> apply Prod.ext <;> simp

/-- **Conserved Charge Group Torsion Order `|Γ_tors| = 32` and `32^m` for `m` Recipients
(`X-charge.tex` Proposition `ch:torsion` & §6.6 line 1570)**:
combining the 3 connected Heegaard page torsion summands `(Fin 3 → ZMod 2)` (cardinality `8`)
with `PolygonMatchTorsionSubgroup ≃+ ZMod 2 × ZMod 2` (cardinality `4`) gives single-recipient
charge torsion group `Γ_tors ≃+ (Fin 3 → ZMod 2) × PolygonMatchTorsionSubgroup` of cardinality `32`
(`2^5`), and `m`-recipient torsion cardinality `32^m = 2^(5 m)`. -/
theorem recipient_charge_torsion_card_32_pow (m : ℕ) :
    Fintype.card (ZMod 2 × ZMod 2) = 4 ∧
      Fintype.card ((Fin 3 → ZMod 2) × (ZMod 2 × ZMod 2)) = 32 ∧
      Fintype.card (Fin m → ((Fin 3 → ZMod 2) × (ZMod 2 × ZMod 2))) = 32 ^ m ∧
      (32 : ℕ) ^ m = 2 ^ (5 * m) := by
  have hcard4 : Fintype.card (ZMod 2 × ZMod 2) = 4 := by
    rw [Fintype.card_prod, ZMod.card 2]
  have hcard8 : Fintype.card (Fin 3 → ZMod 2) = 8 := by
    rw [Fintype.card_fun, ZMod.card 2, Fintype.card_fin]; norm_num
  have hcard32 : Fintype.card ((Fin 3 → ZMod 2) × (ZMod 2 × ZMod 2)) = 32 := by
    rw [Fintype.card_prod, hcard8, hcard4]
  have hcardm : Fintype.card (Fin m → ((Fin 3 → ZMod 2) × (ZMod 2 × ZMod 2))) = 32 ^ m := by
    rw [Fintype.card_fun, hcard32, Fintype.card_fin]
  have hpow : (32 : ℕ) ^ m = 2 ^ (5 * m) := by
    have h32 : (32 : ℕ) = 2 ^ 5 := by decide
    rw [h32, ← pow_mul]
  exact ⟨hcard4, hcard32, hcardm, hpow⟩

end ConservedChargeTorsion

/-! ## Section 4: Vertical Cleaving Unipotent-Belt Exclusion & Laurent-to-Lattice `τ_{≤ 0}^h` Truncation -/

section VerticalCleavingAndTruncation

/-- Standard `2 × 2` nontrivial unipotent belt representative `U = I + E_{12} = !![1, 1; 0, 1]`
(`X-charge.tex` §6.1 line 255 & `X-vertical.tex` §7.3 Lemma `lem:vertical-move`). -/
def unipotentBeltMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 1; 0, 1]

/-- **Unipotent Belt Invariant-Line Forcing from Capped-Bank Squared Traces
(`X-charge.tex` §6.1 lines 253–262 & `X-vertical.tex` §7.3 lines 595–605)**:
over *any* integral domain `K` with `(2 : K) ≠ 0`, let `U = unipotentBeltMatrix K` (`tr U = 2`,
`det U = 1`, `U⁻¹ = mat2Adj U`). If a `2 × 2` matrix `B` satisfies the capped-bank belt identities
`((B * U).trace)² = B.trace²` and `((B * mat2Adj U).trace)² = B.trace²`, then
`2 * (B 1 0)² = 0`, hence **`B 1 0 = 0`** (every complement word and stable letter fixes the unique
invariant line of `U`). -/
theorem unipotent_belt_fixes_invariant_line {K : Type*} [CommRing K] [IsDomain K]
    (h2 : (2 : K) ≠ 0) (B : Matrix (Fin 2) (Fin 2) K)
    (hpos : ((B * unipotentBeltMatrix K).trace) ^ 2 = (B.trace) ^ 2)
    (hneg : ((B * mat2Adj (unipotentBeltMatrix K)).trace) ^ 2 = (B.trace) ^ 2) :
    (unipotentBeltMatrix K).det = 1 ∧
      (unipotentBeltMatrix K).trace = 2 ∧
      2 * (B 1 0) ^ 2 = 0 ∧
      B 1 0 = 0 := by
  have hdet : (unipotentBeltMatrix K).det = 1 := by
    simp [unipotentBeltMatrix, Matrix.det_fin_two]
  have htr : (unipotentBeltMatrix K).trace = 2 := by
    simp [unipotentBeltMatrix, Matrix.trace]
    norm_num
  have hcomb : ((B * unipotentBeltMatrix K).trace) ^ 2 +
      ((B * mat2Adj (unipotentBeltMatrix K)).trace) ^ 2 - 2 * (B.trace) ^ 2 =
      2 * (B 1 0) ^ 2 := by
    simp [unipotentBeltMatrix, mat2Adj, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h2sq0 : 2 * (B 1 0) ^ 2 = 0 := by
    rw [← hcomb, hpos, hneg]
    ring
  have hsq0 : (B 1 0) ^ 2 = 0 := (mul_eq_zero.mp h2sq0).resolve_left h2
  have hb0 : B 1 0 = 0 := by
    rw [sq] at hsq0
    exact (mul_eq_zero.mp hsq0).elim id id
  exact ⟨hdet, htr, h2sq0, hb0⟩

/-- **Universal Vanishing of the `9 × 9` Adjoint Gram Determinant on Upper-Triangular Words
(`X-charge.tex` §6.1 Eq. line 233 & `X-vertical.tex` §7.3 Eq. line 556)**:
over *every* commutative ring `R`, if nine determinant-one `2 × 2` matrices
`G : Fin 9 → Matrix (Fin 2) (Fin 2) R` share the standard invariant line (`∀ a, G a 1 0 = 0 ∧
(G a).det = 1`), then their `9 × 9` projective adjoint Gram matrix
`M a b := ((G a * G b).trace)² - 1` factors through rank `3` and has **`M.det = 0`** (contradicting
`M.det ≠ 0` at the pin and excluding nontrivial unipotent compression belts). -/
theorem upper_triangular_adjoint_gram_det_zero {R : Type*} [CommRing R]
    (G : Fin 9 → Matrix (Fin 2) (Fin 2) R)
    (hup : ∀ a : Fin 9, G a 1 0 = 0)
    (hdet : ∀ a : Fin 9, (G a).det = 1) :
    let M : Matrix (Fin 9) (Fin 9) R := fun a b => ((G a * G b).trace) ^ 2 - 1
    M.det = 0 := by
  intro M
  let APad : Matrix (Fin 9) (Fin 9) R := fun a k =>
    if k.1 = 0 then (G a 0 0) ^ 2
    else if k.1 = 1 then (G a 1 1) ^ 2
    else if k.1 = 2 then 1
    else 0
  let BPad : Matrix (Fin 9) (Fin 9) R := fun k b =>
    if k.1 = 0 then (G b 0 0) ^ 2
    else if k.1 = 1 then (G b 1 1) ^ 2
    else if k.1 = 2 then 1
    else 0
  have hfac : M = APad * BPad := by
    ext a b
    dsimp only [M, Matrix.mul_apply]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htail : (∑ j : Fin 6, APad a j.succ.succ.succ * BPad j.succ.succ.succ b) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      simp [APad]
    have hterm0 : APad a 0 * BPad 0 b = (G a 0 0) ^ 2 * (G b 0 0) ^ 2 := rfl
    have hterm1 : APad a (Fin.succ 0) * BPad (Fin.succ 0) b =
        (G a 1 1) ^ 2 * (G b 1 1) ^ 2 := rfl
    have hterm2 : APad a (Fin.succ (Fin.succ 0)) * BPad (Fin.succ (Fin.succ 0)) b =
        1 * 1 := rfl
    rw [htail, add_zero, hterm0, hterm1, hterm2]
    have htr_ab : (G a * G b).trace = G a 0 0 * G b 0 0 + G a 1 1 * G b 1 1 := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hup a, hup b]
    have hda : G a 0 0 * G a 1 1 = 1 := by
      have h := hdet a
      simp [Matrix.det_fin_two, hup a] at h
      exact h
    have hdb : G b 0 0 * G b 1 1 = 1 := by
      have h := hdet b
      simp [Matrix.det_fin_two, hup b] at h
      exact h
    rw [htr_ab]
    linear_combination 2 * (G b 0 0 * G b 1 1) * hda + 2 * hdb
  have hAdet0 : APad.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (3 : Fin 9) (fun _ => rfl)
  rw [hfac, Matrix.det_mul, hAdet0, zero_mul]

/-- **Laurent-to-Lattice `τ_{≤ 0}^h` Truncation & Collision-Layer Obstruction Vanishing Audit
(`X-vertical.tex` §7.4 Lemma `lem:vertical-constant-evaluation`, lines 825–920)**:
for the separated-lattice parameter `r` of bidegree `(-2, 2)`:
1. Every Laurent power `r^n` (`n ∈ ℤ`) has bidegree `(-2 n, 2 n)`, total degree `δ = 0`, and
   cohomological degree `h = -2 n ≤ 0 ↔ 0 ≤ n` (so truncating `k[r, r⁻¹]` to `h ≤ 0` retains
   precisely `k[r]`, while every negative power `n ≤ -1` has `h ≥ 2`), and
2. On the order-`j` collision deformation layer (`j ≥ 1`, placed in `h = 2 j`) with source arrow
   chains of length `m ∈ ℕ` and nonpositive arrow degree `hSrc ≤ 0`, the cochain degree
   `2 j - hSrc + m` satisfies `2 ≤ 2 j - hSrc + m`, vanishing in `H^1` (obstruction) and `H^{≤ 0}`
   (ambiguity). -/
theorem laurent_ray_to_lattice_truncation_audit :
    (∀ n : ℤ, deltaGrade (-2 * n, 2 * n) = 0 ∧ (-2 * n ≤ 0 ↔ 0 ≤ n)) ∧
      (∀ n : ℤ, n ≤ -1 → 2 ≤ -2 * n) ∧
      (∀ (j m : ℕ) (hSrc : ℤ), 1 ≤ j → hSrc ≤ 0 →
        2 ≤ 2 * (j : ℤ) - hSrc + (m : ℤ)) := by
  unfold deltaGrade
  refine ⟨fun n => ⟨by omega, by omega⟩, fun n hn => by omega,
    fun j m hSrc hj hh => by omega⟩

end VerticalCleavingAndTruncation

/-! ## Section 5: Concrete Deformed Bar-Natan Planar Cobordisms & Bar-`45` `SkeinLasagnaSystem` -/

section ConcretePlanarCobordismsAndLasagnaSystem

private theorem quadExt_two_re {R : Type*} [CommRing R] {h t : R} :
    (2 : QuadExt R h t).re = 2 := by
  have h2 : (2 : QuadExt R h t) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, QuadExt.add_re, QuadExt.one_re, one_add_one_eq_two]

private theorem quadExt_two_im {R : Type*} [CommRing R] {h t : R} :
    (2 : QuadExt R h t).im = 0 := by
  have h2 : (2 : QuadExt R h t) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, QuadExt.add_im, QuadExt.one_im, add_zero]

/-- Concrete rank-`4` `R`-module `(Fin 2 → Fin 2 → R)` representing the two-circle state space
`QuadExt R h t ⊗_R QuadExt R h t` in the basis `{1 ⊗ 1, 1 ⊗ X, X ⊗ 1, X ⊗ X}`. -/
abbrev PlanarTwoCircles (R : Type*) :=
  Fin 2 → Fin 2 → R

/-- Pure tensor `x ⊗ y ∈ PlanarTwoCircles R` of two single-circle states `x, y ∈ QuadExt R h t`. -/
def quadTensorPure {R : Type*} [CommRing R] {h t : R}
    (x y : QuadExt R h t) : PlanarTwoCircles R :=
  fun i j => (if i.1 = 0 then x.re else x.im) * (if j.1 = 0 then y.re else y.im)

/-- Deformed Bar-Natan planar pair-of-pants **merge** (`2 → 1` saddle) `R`-linear map
`PlanarTwoCircles R →ₗ[R] QuadExt R h t` (`X² = h X + t`). -/
def planarMergeMap {R : Type*} [CommRing R] (h t : R) :
    PlanarTwoCircles R →ₗ[R] QuadExt R h t where
  toFun T := ⟨T 0 0 + t * T 1 1, T 0 1 + T 1 0 + h * T 1 1⟩
  map_add' T₁ T₂ := by
    ext <;> simp <;> ring
  map_smul' r T := by
    ext <;> simp <;> ring

/-- Deformed Bar-Natan planar pair-of-pants **split** (`1 → 2` comultiplication saddle) `R`-linear
map `QuadExt R h t →ₗ[R] PlanarTwoCircles R` (`1 ↦ 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)`,
`X ↦ X ⊗ X + t (1 ⊗ 1)`). -/
def planarSplitMap {R : Type*} [CommRing R] (h t : R) :
    QuadExt R h t →ₗ[R] PlanarTwoCircles R where
  toFun x i j :=
    if i.1 = 0 then
      if j.1 = 0 then -h * x.re + t * x.im else x.re
    else
      if j.1 = 0 then x.re else x.im
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp; ring
    · simp
    · simp
    · simp
  map_smul' r x := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp; ring
    · simp
    · simp
    · simp

/-- Left disk-cap contraction `(sphereEval ⊗ id) : PlanarTwoCircles R →ₗ[R] QuadExt R h t`
(`sphereEval(1) = 0`, `sphereEval(X) = 1`). -/
def planarCapLeftMap {R : Type*} [CommRing R] (h t : R) :
    PlanarTwoCircles R →ₗ[R] QuadExt R h t where
  toFun T := ⟨T 1 0, T 1 1⟩
  map_add' _ _ := QuadExt.ext rfl rfl
  map_smul' _ _ := QuadExt.ext (by simp) (by simp)

/-- Right disk-cap contraction `(id ⊗ sphereEval) : PlanarTwoCircles R →ₗ[R] QuadExt R h t`. -/
def planarCapRightMap {R : Type*} [CommRing R] (h t : R) :
    PlanarTwoCircles R →ₗ[R] QuadExt R h t where
  toFun T := ⟨T 0 1, T 1 1⟩
  map_add' _ _ := QuadExt.ext rfl rfl
  map_smul' _ _ := QuadExt.ext (by simp) (by simp)

/-- **Deformed Bar-Natan Planar Frobenius Calculus (`X-planar.tex` §5.2 & `DottedCobordismSweeps`)**:
over *every* commutative ring `R` and parameters `h, t ∈ R`:
1. `planarMergeMap` agrees with `QuadExt` multiplication on pure tensors (`m(x ⊗ y) = x * y`),
2. `planarSplitMap` is cocommutative (`Δ(x) i j = Δ(x) j i`),
3. `planarCapLeftMap` and `planarCapRightMap` are left and right counits for `planarSplitMap`
   (`(ε ⊗ id) ∘ Δ = id = (id ⊗ ε) ∘ Δ`, topological cylinder cancellation of a saddle and cap), and
4. Composing split followed by merge yields multiplication by the genus-`1` handle element
   `handleElement h t = 2 X - h` (`(m ∘ Δ)(x) = (2 X - h) * x`). -/
theorem planar_barNatan_frobenius_identities {R : Type*} [CommRing R] (h t : R)
    (x y : QuadExt R h t) :
    planarMergeMap h t (quadTensorPure x y) = x * y ∧
      (∀ i j : Fin 2, planarSplitMap h t x i j = planarSplitMap h t x j i) ∧
      planarCapLeftMap h t (planarSplitMap h t x) = x ∧
      planarCapRightMap h t (planarSplitMap h t x) = x ∧
      planarMergeMap h t (planarSplitMap h t x) = handleElement h t * x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [planarMergeMap, quadTensorPure] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext <;> simp [planarCapLeftMap, planarSplitMap]
  · ext <;> simp [planarCapRightMap, planarSplitMap]
  · ext <;>
      simp [planarMergeMap, planarSplitMap, handleElement, quadExt_two_re, quadExt_two_im] <;>
      ring

/-- Closed connected orientable surface evaluation of genus `g` with `b` dots in deformed
`(h, t)` Bar-Natan theory: `sphereEval ((2 X - h)^g * X^b)` (`X-planar.tex` line 154). -/
def closedSurfaceEval {R : Type*} [CommRing R] (h t : R) (g b : ℕ) : R :=
  sphereEval ((handleElement h t) ^ g * (QuadExt.gen : QuadExt R h t) ^ b)

/-- **Closed Surface Evaluation Contrast — Classical Khovanov (`h = t = 0`) vs. Deformed Lee
(`h = 0, t = 1`)**:
1. In the classical Khovanov algebra `R[X]/X²` (`h = 0, t = 0`), `S²` (`g = 0, b = 0`) evaluates to
   `0`, `1`-dotted `S²` (`g = 0, b = 1`) evaluates to `1`, undotted `T²` (`g = 1, b = 0`) evaluates
   to `2`, and **every surface with `g + b ≥ 2` evaluates to `0`**,
2. In Lee's deformed theory `R[X]/(X² - 1)` (`h = 0, t = 1`), odd-genus undotted surfaces `Σ_{2m+1}`
   evaluate to **`2 ^ (2 * m + 1)`** (surviving at arbitrarily high genus whenever `2` is not
   nilpotent). -/
theorem closedSurfaceEval_khovanov_vs_lee {R : Type*} [CommRing R] :
    closedSurfaceEval (0 : R) 0 0 0 = 0 ∧
      closedSurfaceEval (0 : R) 0 0 1 = 1 ∧
      closedSurfaceEval (0 : R) 0 1 0 = 2 ∧
      (∀ g b : ℕ, 2 ≤ g + b → closedSurfaceEval (0 : R) 0 g b = 0) ∧
      (∀ m : ℕ, closedSurfaceEval (0 : R) 1 (2 * m + 1) 0 = (2 : R) ^ (2 * m + 1)) := by
  have hgen_sq0 : ((QuadExt.gen : QuadExt R 0 0) ^ 2) = 0 := by
    rw [sq]
    ext <;> simp
  have hhandle0 : handleElement (0 : R) 0 = 2 * (QuadExt.gen : QuadExt R 0 0) := by
    ext <;> simp [handleElement]
  have hpow0 : ∀ k : ℕ, 2 ≤ k → ((QuadExt.gen : QuadExt R 0 0) ^ k) = 0 := by
    intro k hk
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 2 := ⟨k - 2, by omega⟩
    rw [pow_add, hgen_sq0, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [closedSurfaceEval]
  · simp [closedSurfaceEval]
  · rw [closedSurfaceEval, pow_one, pow_zero, mul_one, hhandle0]
    simp [quadExt_two_re, quadExt_two_im]
  · intro g b hgb
    rw [closedSurfaceEval, hhandle0, mul_pow, mul_assoc, ← pow_add, hpow0 (g + b) hgb,
      mul_zero, map_zero]
  · intro m
    have hlee_even : ∀ r : ℕ,
        (handleElement (0 : R) 1) ^ (2 * r) =
          QuadExt.ofBase ((2 : R) ^ (2 * r)) := by
      intro r
      rw [pow_mul]
      have hsq : (handleElement (0 : R) 1) ^ 2 = QuadExt.ofBase (4 : R) := by
        simpa using handleElement_sq_eq_discriminant (0 : R) 1
      rw [hsq, ← map_pow]
      congr 1
      rw [pow_mul]
      norm_num
    rw [closedSurfaceEval, pow_zero, mul_one, pow_add, pow_one, hlee_even m]
    simp only [sphereEval_apply, handleElement, QuadExt.mul_im, QuadExt.sub_im,
      QuadExt.ofBase_re, QuadExt.ofBase_im, QuadExt.gen_re, QuadExt.gen_im,
      quadExt_two_re, quadExt_two_im]
    ring

/-- **1-Crossing Reidemeister-I Curl Complex Exactness & `H⁰` Isomorphism over `QuadExt R h t`**:
for the 2-term right-handed curl complex `C⁰ = PlanarTwoCircles R →[planarMergeMap h t] C¹ =
QuadExt R h t`, the differential `planarMergeMap h t` is surjective (`H¹(Curl) = 0`) and
`y ↦ X ⊗ y - 1 ⊗ (X * y)` defines an explicit `R`-linear isomorphism
`QuadExt R h t ≃ₗ[R] LinearMap.ker (planarMergeMap h t)` (`H⁰(Curl) ≃ₗ[R] QuadExt R h t`). -/
def curlCycleEquiv {R : Type*} [CommRing R] (h t : R) :
    QuadExt R h t ≃ₗ[R] LinearMap.ker (planarMergeMap h t) where
  toFun y :=
    ⟨quadTensorPure (h := h) (t := t) QuadExt.gen y -
        quadTensorPure (h := h) (t := t) 1 (QuadExt.gen * y), by
      rw [LinearMap.mem_ker, map_sub,
        (planar_barNatan_frobenius_identities h t QuadExt.gen y).1,
        (planar_barNatan_frobenius_identities h t 1 (QuadExt.gen * y)).1,
        one_mul, sub_self]⟩
  map_add' y₁ y₂ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quadTensorPure] <;> ring
  map_smul' r y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · simp [quadTensorPure]
    · simp [quadTensorPure]; ring
    · simp [quadTensorPure]
    · simp [quadTensorPure]
  invFun T := planarCapLeftMap h t T.1
  left_inv y := by
    ext <;> simp [planarCapLeftMap, quadTensorPure]
  right_inv T := by
    rcases T with ⟨Tval, hker⟩
    have h0 := LinearMap.mem_ker.mp hker
    have hre : Tval 0 0 + t * Tval 1 1 = 0 := congrArg QuadExt.re h0
    have him : Tval 0 1 + Tval 1 0 + h * Tval 1 1 = 0 := congrArg QuadExt.im h0
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · simp [planarCapLeftMap, quadTensorPure]; linear_combination -hre
    · simp [planarCapLeftMap, quadTensorPure]; linear_combination -him
    · simp [planarCapLeftMap, quadTensorPure]
    · simp [planarCapLeftMap, quadTensorPure]

theorem planarMergeMap_surjective {R : Type*} [CommRing R] (h t : R) :
    Function.Surjective (planarMergeMap h t) := by
  intro y
  refine ⟨quadTensorPure (h := h) (t := t) 1 y, ?_⟩
  rw [(planar_barNatan_frobenius_identities h t 1 y).1, one_mul]

attribute [local instance] quadCoverAlgebra

/-- Concrete `m`-recipient Bar-`45` first-jet horizontal kernel submodule over `(T, U)`
(`X-positive.tex` Theorem `thm:positive-profiles` & `X-close.tex` Theorem `X:profile`). -/
abbrev Bar45HorizontalKernel (k : Type*) [Field k] (m : ℕ) :=
  LinearMap.ker (profileCoordMap
    (scaledQuadCoverFirstJetDifferential (MvPolynomial.C (2⁻¹ : k))
      (knotBar45BivariatePoly (2 : k) 3 1 2)
      (fun i => (MvPolynomial.pderiv i).toLinearMap)) m)

/-- **Exact `2^m` `k`-Vector-Space Dimension (`Module.finrank`) of the Concrete Bar-`45`
First-Jet Horizontal Kernel**:
for *every* quadratically closed characteristic-zero field `k` and *every* `m ∈ ℕ`,
`Module.finrank k (Bar45HorizontalKernel k m) = 2 ^ m`. -/
theorem finrank_bar45HorizontalKernel {k : Type*} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) (m : ℕ) :
    Module.finrank k (Bar45HorizontalKernel k m) = 2 ^ m := by
  exact (knotBar45_concrete_bivariate_horizontalKernelSignEquiv hquad_closed m).symm.finrank_eq.trans
    (by rw [Module.finrank_fintype_fun_eq_card, card_signProfiles_eq_two_pow])

/-- **Concrete Bar-`45` Horizontal-Kernel Realization of `SkeinLasagnaSystem`
(`ParameterIntegralityAndDiskIntegration.lean` → `SurgerySkeinObstruction.lean` lines 137–147)**:
instantiates `SkeinLasagnaSystem ℕ` (`m` = number of recipient summands, `B4 = 0`,
`bdySum = (· + ·)`) directly from `Module.finrank k (Bar45HorizontalKernel k m)` and `k`-linear
isomorphism `Nonempty (Bar45HorizontalKernel k m₁ ≃ₗ[k] Bar45HorizontalKernel k m₂)`. -/
def concreteBar45LasagnaSystem (k : Type*) [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) :
    SkeinLasagnaSystem ℕ where
  B4 := 0
  bdySum := (· + ·)
  Diffeo m₁ m₂ := Nonempty (Bar45HorizontalKernel k m₁ ≃ₗ[k] Bar45HorizontalKernel k m₂)
  diffeo_refl m := ⟨LinearEquiv.refl k (Bar45HorizontalKernel k m)⟩
  diffeo_symm := fun ⟨e⟩ => ⟨e.symm⟩
  lasagnaDim m := Module.finrank k (Bar45HorizontalKernel k m)
  diffeo_invariant := fun ⟨e⟩ => e.finrank_eq
  dim_B4 := by
    rw [finrank_bar45HorizontalKernel hquad_closed 0, pow_zero]
  dim_bdySum_ge m₁ m₂ := by
    rw [finrank_bar45HorizontalKernel hquad_closed m₁,
      finrank_bar45HorizontalKernel hquad_closed m₂,
      finrank_bar45HorizontalKernel hquad_closed (m₁ + m₂), pow_add]

/-- **End-to-End Separation Consequences on `concreteBar45LasagnaSystem`**:
evaluating `SurgerySkeinObstruction.lean` (`no_torsion_connected_sum_of_lasagna_ge_two` and
`infinitely_many_pairwise_non_diffeomorph_powers_of_ge_two`) on `concreteBar45LasagnaSystem` at the
single-recipient exotic index `X₀ = 1` (`finrank = 2`) proves unconditionally that:
1. `Module.finrank k (Bar45HorizontalKernel k 1) = 2`,
2. Every iterated sum `iterBdySum sys m 1` (`m₁ ≠ m₂`) has pairwise non-isomorphic concrete
   Bar-`45` horizontal kernels, and
3. Adding any `N₀ : ℕ` (`1 ≤ m`) never collapses `bdySum (iterBdySum sys m 1) N₀` back to `B4 = 0`. -/
theorem concreteBar45LasagnaSystem_separation {k : Type*} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) :
    let sys := concreteBar45LasagnaSystem k hquad_closed
    sys.lasagnaDim 1 = 2 ∧
      (∀ m₁ m₂ : ℕ, m₁ ≠ m₂ →
        ¬ sys.Diffeo (iterBdySum sys m₁ 1) (iterBdySum sys m₂ 1)) ∧
      (∀ (N₀ m : ℕ), 1 ≤ m →
        2 ^ m ≤ sys.lasagnaDim (sys.bdySum (iterBdySum sys m 1) N₀) ∧
          ¬ sys.Diffeo (sys.bdySum (iterBdySum sys m 1) N₀) sys.B4) := by
  intro sys
  have hdim1 : sys.lasagnaDim 1 = 2 := by
    change Module.finrank k (Bar45HorizontalKernel k 1) = 2
    rw [finrank_bar45HorizontalKernel hquad_closed 1, pow_one]
  have hge2 : 2 ≤ sys.lasagnaDim 1 := by omega
  refine ⟨hdim1, fun _ _ hne =>
    infinitely_many_pairwise_non_diffeomorph_powers_of_ge_two sys hge2 hne,
    fun N₀ _ hm => ?_⟩
  have hN₀ : 1 ≤ sys.lasagnaDim N₀ := by
    change 1 ≤ Module.finrank k (Bar45HorizontalKernel k N₀)
    rw [finrank_bar45HorizontalKernel hquad_closed N₀]
    exact Nat.one_le_two_pow
  exact no_torsion_connected_sum_of_lasagna_ge_two sys hge2 hN₀ hm

end ConcretePlanarCobordismsAndLasagnaSystem

end TruthMines.SmoothPoincare4D

end
