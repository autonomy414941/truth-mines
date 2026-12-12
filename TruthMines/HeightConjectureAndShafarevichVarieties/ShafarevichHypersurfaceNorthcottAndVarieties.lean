/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Computability.Partrec
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Quantitative Northcott Bound, `Szpiro ⟹ Count` Hypersurface Clause Collapse, Fermat Ramified-Prime Barrier, and Valuation-Ring Submodule Algebra

This module formalizes and analyzes the smooth-hypersurface and general-type projective-variety
architecture from Levent Alpöge's December 7, 2026 `ShafarevichVarieties.lean` (lines 12–245):

1. **Quantitative Northcott Cardinality Bound over Arbitrary Number Fields
   (`exists_finset_logHeight₁_le_card_bound`,
   `exists_finset_homogeneous_mvPolynomial_logHeight₁_le_card_bound`)**:
   Combining `NumberField.exists_nat_le_mulHeight₁` (`1 ≤ q ≤ ⌊e^L⌋₊` with `q * x ∈ 𝓞 K`) and
   `NumberField.Embeddings.coeff_bdd_of_norm_le` on `minpoly ℤ (q * x)` produces an explicit
   `Finset K` covering `{x : K | Height.logHeight₁ x ≤ L}` of cardinality at most
   `Real.exp (18 * (Module.finrank ℚ K : ℝ) ^ 2 * max L 1)`, and an explicit `Finset` of degree-`d`
   homogeneous `n`-variable polynomials of coefficient height `≤ L` of cardinality at most
   `Real.exp (18 * (Module.finrank ℚ K : ℝ) ^ 2 * ((d + 1) ^ n : ℝ) * max L 1)`.
2. **Non-Weakening Top-Level Clause Collapse of `ShafarevichVarieties.Hypersurfaces`
   (`alpogeHypersurfaceSzpiro_imp_count`, `alpogeShafarevichHypersurfaces_iff_szpiro`)**:
   Preserving `Computable G` via the primitive-recursive shift `G'(k) = G k + (k * k + 7)`,
   `AlpogeHypersurfaceSzpiro` (`SmoothHypersurfaces.EffectiveCase.Szpiro`) unconditionally implies
   `AlpogeHypersurfaceCount` (`SmoothHypersurfaces.EffectiveCase.Count`), collapsing
   `AlpogeShafarevichHypersurfaces` (`Count ∧ Szpiro`) to `AlpogeHypersurfaceSzpiro`.
3. **Unconditional Low-Dimension (`n ≤ 1`) Resolution & `n ≥ 2` Equivalence for `Szpiro` + Fermat
   Ramified-Prime Obstruction to `IsSmoothForm` (`alpogeHypersurfaceSzpiro_dim_le_one`,
   `alpogeHypersurfaceSzpiro_iff_dim_ge_two`,
   `not_alpogeIsSmoothForm_fermat_of_mem_proper_ideal`)**:
   Proves that `Szpiro` holds unconditionally for `n = 0` and `n = 1` across every `G : ℕ → ℕ`,
   `d ≥ 3`, number field `K`, and bad-prime set `S` (reducing `AlpogeHypersurfaceSzpiro` without
   loss to `2 ≤ n`), whereas for `n ≥ 2` and `d ≥ 1`, the Fermat hypersurface
   `∑_{i : Fin n} X_i^d` fails `AlpogeIsSmoothForm` over any commutative ring `A` in which `(d : A)`
   lies in a proper ideal `I ≠ ⊤` (in particular over `(v.valuation K).valuationSubring` at every
   prime `v` dividing `d`).
4. **Valuation-Ring `k`-Submodule and Tensor-Power Algebra of `BirationalTypes.Regular` and
   Equivalence Structure of `SameModel` (`alpogeBirationalRegular_zero`,
   `alpogeBirationalRegular_smul`, `alpogeBirationalRegular_add`,
   `alpogeBirationalRegular_pow`, `alpogeSameModel_refl`, `alpogeSameModel_symm`,
   `alpogeSameModel_trans`)**:
   Using total valuation divisibility in any `ValuationSubring K`, proves that
   `AlpogeBirationalRegular D m` is a `k`-vector subspace of `K` closed under positive powers
   `(m, g) ↦ (m * r, g ^ r)`, and that `AlpogeSameModel K` is an equivalence relation.
-/

set_option autoImplicit false

namespace TruthMines.HeightConjectureAndShafarevichVarieties

open scoped BigOperators Classical Polynomial
open IsDedekindDomain Matrix Module MvPolynomial NumberField

/-! ## 1. Verbatim `ShafarevichVarieties` definitions -/

/-- Verbatim `SmoothHypersurfaces.IsSmoothForm` (`ShafarevichVarieties.lean` line 15). -/
def AlpogeIsSmoothForm {A : Type} [CommRing A] {n : ℕ} (F : MvPolynomial (Fin n) A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin n → k),
    MvPolynomial.eval₂ φ x F = 0 →
      (∀ i, MvPolynomial.eval₂ φ x (MvPolynomial.pderiv i F) = 0) → x = 0

/-- Verbatim `SmoothHypersurfaces.subst` (`ShafarevichVarieties.lean` line 18). -/
noncomputable def alpogeSubst {A : Type} [CommRing A] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) :
    MvPolynomial (Fin n) A :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (g i j) * MvPolynomial.X j) F

/-- Verbatim `SmoothHypersurfaces.Quantitative.GoodReduction` (`ShafarevichVarieties.lean` line 32). -/
def AlpogeGoodReduction {n : ℕ} {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (F : MvPolynomial (Fin n) K) : Prop :=
  ∃ (a : Kˣ) (g : Matrix.GeneralLinearGroup (Fin n) K)
    (F₀ : MvPolynomial (Fin n) (v.valuation K).valuationSubring),
      MvPolynomial.map (v.valuation K).valuationSubring.subtype F₀ =
        MvPolynomial.C (a : K) * alpogeSubst g.val F ∧
      AlpogeIsSmoothForm F₀

/-- Verbatim `SmoothHypersurfaces.EffectiveCase.cond` (`ShafarevichVarieties.lean` line 46). -/
noncomputable def alpogeHypersurfaceCond {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  1 + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) + Real.log |(NumberField.discr K : ℝ)|

/-- Verbatim `SmoothHypersurfaces.EffectiveCase.Szpiro` (`ShafarevichVarieties.lean` line 49). -/
def AlpogeHypersurfaceSzpiro : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧
    ∀ (n d : ℕ), 3 ≤ d →
      ∀ (K : Type) [Field K] [NumberField K]
        (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) K),
        F.IsHomogeneous d →
        (∀ v ∉ S, AlpogeGoodReduction v F) →
        ∃ (a : Kˣ) (g : Matrix.GeneralLinearGroup (Fin n) K),
          ∀ α, Height.logHeight₁ ((MvPolynomial.C (a : K) * alpogeSubst g.val F).coeff α) ≤
            ((2 * Module.finrank ℚ K : ℕ) ^ G (n + d) : ℝ) * alpogeHypersurfaceCond S

/-- Verbatim `SmoothHypersurfaces.EffectiveCase.Count` (`ShafarevichVarieties.lean` line 55). -/
def AlpogeHypersurfaceCount : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧
    ∀ (n d : ℕ), 3 ≤ d →
      ∀ (K : Type) [Field K] [NumberField K]
        (S : Finset (HeightOneSpectrum (𝓞 K))),
        ∃ T : Finset (MvPolynomial (Fin n) K),
          (T.card : ℝ) ≤
            Real.exp (((2 * Module.finrank ℚ K : ℕ) ^ G (n + d) : ℝ) * alpogeHypersurfaceCond S) ∧
          ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d →
            (∀ v ∉ S, AlpogeGoodReduction v F) →
            ∃ (a : Kˣ) (g : Matrix.GeneralLinearGroup (Fin n) K),
              MvPolynomial.C (a : K) * alpogeSubst g.val F ∈ T

/-- Verbatim `ShafarevichVarieties.Hypersurfaces` (`ShafarevichVarieties.lean` line 232). -/
def AlpogeShafarevichHypersurfaces : Prop :=
  AlpogeHypersurfaceCount ∧ AlpogeHypersurfaceSzpiro

/-- Verbatim `BirationalTypes.Regular` (`ShafarevichVarieties.lean` line 73). -/
def AlpogeBirationalRegular {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
    (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O),
      g = (a : K) * (Matrix.of fun i j => D i (u j : K)).det ^ m

/-- Verbatim `ProjectiveVarieties.GeneralTypeCase.Local` (`ShafarevichVarieties.lean` line 170). -/
def alpogeProjectiveLocal {N : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]
    (x : Fin N → R) (O : ValuationSubring R) : Set R :=
  {a | ∃ (f g : MvPolynomial (Fin N) K) (m : ℕ) (l : Fin N),
    f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ x l ≠ 0 ∧
      (∀ j, x j / x l ∈ O) ∧
      O.valuation (MvPolynomial.aeval x g / x l ^ m) = 1 ∧
      a = MvPolynomial.aeval x f / MvPolynomial.aeval x g}

/-- Verbatim `ProjectiveVarieties.GeneralTypeCase.SameModel` (`ShafarevichVarieties.lean` line 175). -/
def AlpogeSameModel {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]
    (x : Fin N → R) (x' : Fin N' → R) : Prop :=
  ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) →
    alpogeProjectiveLocal K x O = alpogeProjectiveLocal K x' O

/-! ## 2. Quantitative Northcott cardinality bounds over arbitrary number fields -/

private theorem alpogeHypersurfaceCond_ge_one {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    1 ≤ alpogeHypersurfaceCond S := by
  unfold alpogeHypersurfaceCond
  have hsum_nn : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    refine Finset.sum_nonneg fun v _ => Real.log_nonneg ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
  have hdiscr_nn : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
    refine Real.log_nonneg ?_
    have hge1 : (1 : ℤ) ≤ |NumberField.discr K| :=
      Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast hge1
  linarith

private theorem finset_one_le_prod_real {α : Type} (s : Finset α) (f : α → ℝ)
    (h : ∀ b ∈ s, 1 ≤ f b) : 1 ≤ ∏ b ∈ s, f b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
      rw [Finset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le
        (h a (Finset.mem_cons_self a t))
        (ih fun b hb => h b (Finset.mem_cons_of_mem hb))

private theorem embedding_norm_le_mulHeight₁ {K : Type} [Field K] [NumberField K]
    (x : K) (φ : K →+* ℂ) :
    ‖φ x‖ ≤ Height.mulHeight₁ x := by
  rw [NumberField.mulHeight₁_eq]
  let v : InfinitePlace K := InfinitePlace.mk φ
  have hv_eq : v x = ‖φ x‖ := rfl
  have hfin_ge1 : (1 : ℝ) ≤ ∏ᶠ w : FinitePlace K, max (w x) 1 :=
    one_le_finprod fun _ => le_max_right _ _
  have harch_term : ‖φ x‖ ≤ max (v x) 1 ^ v.mult := by
    rw [← hv_eq]
    calc v x ≤ max (v x) 1 := le_max_left _ _
      _ = max (v x) 1 ^ 1 := (pow_one _).symm
      _ ≤ max (v x) 1 ^ v.mult :=
        pow_le_pow_right₀ (le_max_right _ _) (Nat.one_le_iff_ne_zero.mpr v.mult_ne_zero)
  have hprod_ge : max (v x) 1 ^ v.mult ≤
      ∏ u : InfinitePlace K, max (u x) 1 ^ u.mult := by
    rw [← Finset.mul_prod_erase Finset.univ (fun u : InfinitePlace K => max (u x) 1 ^ u.mult)
      (Finset.mem_univ v)]
    exact le_mul_of_one_le_right
      (pow_nonneg (le_trans zero_le_one (le_max_right (v x) 1)) _)
      (finset_one_le_prod_real _ _ fun u _ => one_le_pow₀ (le_max_right (u x) 1))
  have harch_nn : 0 ≤ ∏ u : InfinitePlace K, max (u x) 1 ^ u.mult :=
    Finset.prod_nonneg fun u _ => pow_nonneg (le_trans zero_le_one (le_max_right (u x) 1)) _
  exact le_trans harch_term (le_trans hprod_ge (le_mul_of_one_le_right harch_nn hfin_ge1))

private def intCenteredBox (C : ℕ) : Finset ℤ :=
  (Finset.range (2 * C + 1)).image fun k : ℕ => (k : ℤ) - (C : ℤ)

private theorem card_intCenteredBox_le (C : ℕ) :
    (intCenteredBox C).card ≤ 2 * C + 1 :=
  le_trans Finset.card_image_le (by simp [Finset.card_range])

private theorem mem_intCenteredBox_of_abs_le {C : ℕ} {z : ℤ} (hz : |z| ≤ (C : ℤ)) :
    z ∈ intCenteredBox C := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz
  dsimp [intCenteredBox]
  rw [Finset.mem_image]
  refine ⟨(z + (C : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩

private noncomputable def polyOfCoeffVec {m : ℕ} (v : Fin (m + 1) → ℤ) : ℤ[X] :=
  ∑ i : Fin (m + 1), Polynomial.monomial (i : ℕ) (v i)

private theorem natDegree_polyOfCoeffVec_le {m : ℕ} (v : Fin (m + 1) → ℤ) :
    (polyOfCoeffVec v).natDegree ≤ m := by
  dsimp [polyOfCoeffVec]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le m, fun i _ => ?_⟩
  exact le_trans (Polynomial.natDegree_monomial_le (v i)) (Nat.le_of_lt_succ i.isLt)

private theorem polyOfCoeffVec_eq_of_natDegree_le {m : ℕ} {P : ℤ[X]} (hdeg : P.natDegree ≤ m) :
    polyOfCoeffVec (fun i : Fin (m + 1) => P.coeff (i : ℕ)) = P := by
  ext k
  dsimp [polyOfCoeffVec]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ≤ m
  · let ik : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    rw [Finset.sum_eq_single ik]
    · simp [ik]
    · intro j _ hj_ne
      have hj_val : (j : ℕ) ≠ k := fun hval => hj_ne (Fin.ext hval)
      simp [hj_val]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ ik))
  · push Not at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk),
      Finset.sum_eq_zero]
    intro j _
    have hj_ne : (j : ℕ) ≠ k := ne_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hk)
    simp [hj_ne]

/-- **Quantitative Northcott Theorem over an Arbitrary Number Field `K`**:
for every number field `K` and every real height threshold `L : ℝ`, there exists an explicit
`S_L : Finset K` containing every `x : K` with `Height.logHeight₁ x ≤ L` and satisfying
`(S_L.card : ℝ) ≤ Real.exp (18 * (Module.finrank ℚ K : ℝ) ^ 2 * max L 1)`. -/
theorem exists_finset_logHeight₁_le_card_bound (K : Type) [Field K] [NumberField K] (L : ℝ) :
    ∃ S_L : Finset K,
      (∀ x : K, Height.logHeight₁ x ≤ L → x ∈ S_L) ∧
      (S_L.card : ℝ) ≤ Real.exp (18 * (Module.finrank ℚ K : ℝ) ^ 2 * max L 1) := by
  let m : ℕ := Module.finrank ℚ K
  have hm_pos : 1 ≤ m := Module.finrank_pos
  have hm_real_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  let L₁ : ℝ := max L 1
  have hL₁_ge1 : 1 ≤ L₁ := le_max_right L 1
  have hL_le_L₁ : L ≤ L₁ := le_max_left L 1
  let H : ℝ := Real.exp L₁
  have hH_ge1 : 1 ≤ H := Real.one_le_exp (le_trans zero_le_one hL₁_ge1)
  let B : ℝ := H ^ 2
  have hB_ge1 : 1 ≤ B := by dsimp [B]; nlinarith
  let C : ℕ := Nat.ceil (B ^ m * (m.choose (m / 2) : ℝ))
  let coeffVecs : Finset (Fin (m + 1) → ℤ) :=
    Fintype.piFinset fun _ : Fin (m + 1) => intCenteredBox C
  let intBox : Finset K :=
    coeffVecs.biUnion fun v => ((polyOfCoeffVec v).map (algebraMap ℤ K)).roots.toFinset
  let denomBox : Finset ℕ := (Finset.range (Nat.floor H)).image (· + 1)
  let S_L : Finset K := (denomBox ×ˢ intBox).image fun p : ℕ × K => p.2 / (p.1 : K)
  refine ⟨S_L, ?_, ?_⟩
  · intro x hx_log
    have hmul_le : Height.mulHeight₁ x ≤ H := by
      have hlog_le : Real.log (Height.mulHeight₁ x) ≤ L₁ :=
        le_trans hx_log hL_le_L₁
      rw [← Real.exp_log (Height.mulHeight₁_pos x)]
      exact Real.exp_le_exp.mpr hlog_le
    obtain ⟨q, hq_ne, hq_le_mul, hqx_int⟩ := NumberField.exists_nat_le_mulHeight₁ x
    have hq_le_H : (q : ℝ) ≤ H := le_trans hq_le_mul hmul_le
    have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq_ne
    have hq_le_floor : q ≤ Nat.floor H := Nat.le_floor hq_le_H
    have hq_mem : q ∈ denomBox := by
      dsimp [denomBox]
      rw [Finset.mem_image]
      exact ⟨q - 1, Finset.mem_range.mpr (by omega), by omega⟩
    let y : K := (q : K) * x
    have hy_int : IsIntegral ℤ y := hqx_int
    have hy_norm : ∀ φ : K →+* ℂ, ‖φ y‖ ≤ B := by
      intro φ
      dsimp [y, B]
      rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
      have hφx : ‖φ x‖ ≤ H := le_trans (embedding_norm_le_mulHeight₁ x φ) hmul_le
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    let P : ℤ[X] := minpoly ℤ y
    have hP_map_Q : P.map (algebraMap ℤ ℚ) = minpoly ℚ y :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hy_int).symm
    have hP_deg : P.natDegree ≤ m := by
      rw [← (minpoly.monic hy_int).natDegree_map (algebraMap ℤ ℚ), hP_map_Q]
      exact minpoly.natDegree_le y
    let vP : Fin (m + 1) → ℤ := fun i => P.coeff (i : ℕ)
    have hvP_eq : polyOfCoeffVec vP = P := polyOfCoeffVec_eq_of_natDegree_le hP_deg
    have hvP_mem : vP ∈ coeffVecs := by
      dsimp [coeffVecs]
      rw [Fintype.mem_piFinset]
      intro i
      refine mem_intCenteredBox_of_abs_le ?_
      rw [← @Int.cast_le ℝ, Int.cast_abs]
      have hbdd := NumberField.Embeddings.coeff_bdd_of_norm_le hy_norm (i : ℕ)
      rw [max_eq_left hB_ge1] at hbdd
      have hcoeff_eq : ‖(minpoly ℚ y).coeff (i : ℕ)‖ = |(P.coeff (i : ℕ) : ℝ)| := by
        rw [← hP_map_Q, Polynomial.coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs]
      dsimp [vP]
      rw [← hcoeff_eq]
      exact le_trans hbdd (Nat.le_ceil _)
    have hy_mem : y ∈ intBox := by
      dsimp [intBox]
      rw [Finset.mem_biUnion]
      refine ⟨vP, hvP_mem, ?_⟩
      rw [hvP_eq, Multiset.mem_toFinset]
      refine (Polynomial.mem_roots (((minpoly.monic hy_int).map _).ne_zero)).mpr ?_
      rw [Polynomial.IsRoot.def, Polynomial.eval_map]
      exact minpoly.aeval ℤ y
    dsimp [S_L]
    rw [Finset.mem_image]
    have hqK_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq_ne
    exact ⟨(q, y), Finset.mem_product.mpr ⟨hq_mem, hy_mem⟩, mul_div_cancel_left₀ x hqK_ne⟩
  · have hcard_denom : denomBox.card ≤ Nat.floor H :=
      le_trans Finset.card_image_le (by simp [Finset.card_range])
    have hcard_vecs : coeffVecs.card ≤ (2 * C + 1) ^ (m + 1) := by
      dsimp [coeffVecs]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_left (card_intCenteredBox_le C) (m + 1)
    have hcard_roots : ∀ v : Fin (m + 1) → ℤ,
        (((polyOfCoeffVec v).map (algebraMap ℤ K)).roots.toFinset).card ≤ m := by
      intro v
      refine le_trans (Multiset.toFinset_card_le _) ?_
      refine le_trans (Polynomial.card_roots' _) ?_
      exact le_trans Polynomial.natDegree_map_le (natDegree_polyOfCoeffVec_le v)
    have hcard_int : intBox.card ≤ coeffVecs.card * m := by
      dsimp [intBox]
      refine le_trans Finset.card_biUnion_le ?_
      simpa [smul_eq_mul] using Finset.sum_le_card_nsmul coeffVecs
        (fun v => (((polyOfCoeffVec v).map (algebraMap ℤ K)).roots.toFinset).card) m
        (fun v _ => hcard_roots v)
    have hcard_SL_nat : S_L.card ≤ Nat.floor H * (m * (2 * C + 1) ^ (m + 1)) := by
      dsimp [S_L]
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_product]
      refine Nat.mul_le_mul hcard_denom ?_
      calc intBox.card ≤ coeffVecs.card * m := hcard_int
        _ ≤ (2 * C + 1) ^ (m + 1) * m := Nat.mul_le_mul_right m hcard_vecs
        _ = m * (2 * C + 1) ^ (m + 1) := mul_comm _ _
    have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hchoose_le : (m.choose (m / 2) : ℝ) ≤ Real.exp (m : ℝ) := by
      have hpow : (m.choose (m / 2) : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast Nat.choose_le_two_pow m (m / 2)
      calc (m.choose (m / 2) : ℝ) ≤ (2 : ℝ) ^ m := hpow
        _ ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) h2_le_exp1 m
        _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hBm_eq : B ^ m = Real.exp (2 * (m : ℝ) * L₁) := by
      dsimp [B, H]
      rw [← pow_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hprod_le : B ^ m * (m.choose (m / 2) : ℝ) ≤ Real.exp (3 * (m : ℝ) * L₁) := by
      calc B ^ m * (m.choose (m / 2) : ℝ)
          ≤ Real.exp (2 * (m : ℝ) * L₁) * Real.exp (m : ℝ) := by
            rw [← hBm_eq]
            exact mul_le_mul_of_nonneg_left hchoose_le (by positivity)
        _ = Real.exp (2 * (m : ℝ) * L₁ + (m : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (3 * (m : ℝ) * L₁) := by
            apply Real.exp_le_exp.mpr
            nlinarith
    have hC_le : (C : ℝ) ≤ 2 * Real.exp (3 * (m : ℝ) * L₁) := by
      have hlt := Nat.ceil_lt_add_one (a := B ^ m * (m.choose (m / 2) : ℝ)) (by positivity)
      have h1_le_exp : (1 : ℝ) ≤ Real.exp (3 * (m : ℝ) * L₁) :=
        Real.one_le_exp (by positivity)
      linarith
    have h2C1_le : ((2 * C + 1 : ℕ) : ℝ) ≤ Real.exp (8 * (m : ℝ) * L₁) := by
      have h5_le : (5 : ℝ) ≤ Real.exp 5 := by
        linarith [Real.add_one_le_exp (4 : ℝ),
          Real.exp_le_exp.mpr (by norm_num : (4 : ℝ) ≤ 5)]
      have h1_le_exp : (1 : ℝ) ≤ Real.exp (3 * (m : ℝ) * L₁) :=
        Real.one_le_exp (by positivity)
      have hcast : ((2 * C + 1 : ℕ) : ℝ) = 2 * (C : ℝ) + 1 := by push_cast; ring
      calc ((2 * C + 1 : ℕ) : ℝ)
          ≤ 5 * Real.exp (3 * (m : ℝ) * L₁) := by rw [hcast]; linarith
        _ ≤ Real.exp 5 * Real.exp (3 * (m : ℝ) * L₁) :=
            mul_le_mul_of_nonneg_right h5_le (by positivity)
        _ = Real.exp (3 * (m : ℝ) * L₁ + 5) := by rw [← Real.exp_add, add_comm]
        _ ≤ Real.exp (8 * (m : ℝ) * L₁) := by
            apply Real.exp_le_exp.mpr
            have hmL_ge1 : (1 : ℝ) ≤ (m : ℝ) * L₁ := one_le_mul_of_one_le_of_one_le hm_real_ge1 hL₁_ge1
            linarith
    have hpow_le : (((2 * C + 1) ^ (m + 1) : ℕ) : ℝ) ≤ Real.exp (16 * (m : ℝ) ^ 2 * L₁) := by
      push_cast
      have hm1_le : m + 1 ≤ 2 * m := by omega
      have h1_le_base : (1 : ℝ) ≤ ((2 * C + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * C + 1)
      calc ((2 * (C : ℝ) + 1)) ^ (m + 1)
          ≤ ((2 * (C : ℝ) + 1)) ^ (2 * m) := pow_le_pow_right₀ (by exact_mod_cast h1_le_base) hm1_le
        _ ≤ (Real.exp (8 * (m : ℝ) * L₁)) ^ (2 * m) :=
            pow_le_pow_left₀ (by positivity) (by simpa [Nat.cast_add, Nat.cast_mul] using h2C1_le) (2 * m)
        _ = Real.exp (16 * (m : ℝ) ^ 2 * L₁) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
    have hfloor_le : (Nat.floor H : ℝ) ≤ Real.exp ((m : ℝ) ^ 2 * L₁) := by
      calc (Nat.floor H : ℝ) ≤ H := Nat.floor_le (by positivity)
        _ = Real.exp L₁ := rfl
        _ ≤ Real.exp ((m : ℝ) ^ 2 * L₁) := by
            apply Real.exp_le_exp.mpr
            have hm2_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
            nlinarith
    have hm_le_exp : (m : ℝ) ≤ Real.exp ((m : ℝ) ^ 2 * L₁) := by
      calc (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
        _ ≤ Real.exp (m : ℝ) := Real.add_one_le_exp (m : ℝ)
        _ ≤ Real.exp ((m : ℝ) ^ 2 * L₁) := by
            apply Real.exp_le_exp.mpr
            nlinarith
    have hSL_real : (S_L.card : ℝ) ≤
        (Nat.floor H : ℝ) * ((m : ℝ) * (((2 * C + 1) ^ (m + 1) : ℕ) : ℝ)) := by
      exact_mod_cast hcard_SL_nat
    calc (S_L.card : ℝ)
        ≤ (Nat.floor H : ℝ) * ((m : ℝ) * (((2 * C + 1) ^ (m + 1) : ℕ) : ℝ)) := hSL_real
      _ ≤ Real.exp ((m : ℝ) ^ 2 * L₁) *
            (Real.exp ((m : ℝ) ^ 2 * L₁) * Real.exp (16 * (m : ℝ) ^ 2 * L₁)) := by
          refine mul_le_mul hfloor_le (mul_le_mul hm_le_exp hpow_le (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = Real.exp (18 * (m : ℝ) ^ 2 * L₁) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring

private noncomputable def mvPolyOfBoxTable {n d : ℕ} {K : Type} [Field K]
    (g : (Fin n → Fin (d + 1)) → K) : MvPolynomial (Fin n) K :=
  ∑ e : (Fin n → Fin (d + 1)),
    if (∑ i : Fin n, (e i : ℕ)) = d then
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))) (g e)
    else 0

private theorem mvPolyOfBoxTable_recover {n d : ℕ} {K : Type} [Field K]
    {F : MvPolynomial (Fin n) K} (hF_hom : F.IsHomogeneous d) :
    mvPolyOfBoxTable
      (fun e : Fin n → Fin (d + 1) =>
        F.coeff (Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ)))) = F := by
  apply MvPolynomial.ext
  intro α
  dsimp [mvPolyOfBoxTable]
  rw [MvPolynomial.coeff_sum]
  by_cases hα_all : ∀ i : Fin n, α i ≤ d
  · let eα : Fin n → Fin (d + 1) := fun i => ⟨α i, Nat.lt_succ_of_le (hα_all i)⟩
    have heα_symm : Finsupp.equivFunOnFinite.symm (fun i => (eα i : ℕ)) = α := by
      ext i; simp [eα]
    rw [Finset.sum_eq_single eα]
    · by_cases hsum : (∑ i : Fin n, (eα i : ℕ)) = d
      · simp only [hsum, ↓reduceIte, heα_symm, MvPolynomial.coeff_monomial]
      · simp only [hsum, ↓reduceIte]
        change 0 = F.coeff α
        symm
        by_contra hcoeff_ne
        have hw : Finsupp.weight 1 α = d := hF_hom hcoeff_ne
        have hw_sum : Finsupp.weight 1 α = ∑ i : Fin n, (eα i : ℕ) := by
          simp [Finsupp.weight_apply, Finsupp.sum_fintype, eα]
        exact hsum (hw_sum.symm.trans hw)
    · intro e _ he_ne
      by_cases hsum : (∑ i : Fin n, (e i : ℕ)) = d
      · simp only [hsum, ↓reduceIte, MvPolynomial.coeff_monomial]
        have hne_fs : Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ)) ≠ α := by
          intro heq
          apply he_ne
          ext i
          have hi := congrArg (fun f : Fin n →₀ ℕ => f i) heq
          simpa [eα] using hi
        simp [hne_fs]
      · simp only [hsum, ↓reduceIte]
        rfl
    · intro hnot; exact False.elim (hnot (Finset.mem_univ eα))
  · push Not at hα_all
    rcases hα_all with ⟨i₀, hi₀_gt⟩
    have hcoeff0 : F.coeff α = 0 := by
      by_contra hcoeff_ne
      have hw : Finsupp.weight 1 α = d := hF_hom hcoeff_ne
      have hi₀_le_w : α i₀ ≤ Finsupp.weight 1 α := by
        have hsum : Finsupp.weight 1 α = ∑ i : Fin n, α i := by
          simp [Finsupp.weight_apply, Finsupp.sum_fintype]
        rw [hsum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    rw [hcoeff0, Finset.sum_eq_zero]
    intro e _
    by_cases hsum : (∑ i : Fin n, (e i : ℕ)) = d
    · simp only [hsum, ↓reduceIte, MvPolynomial.coeff_monomial]
      have hne_fs : Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ)) ≠ α := by
        intro heq
        have hi := congrArg (fun f : Fin n →₀ ℕ => f i₀) heq
        have hi' : (e i₀ : ℕ) = α i₀ := by simpa using hi
        have he_le : (e i₀ : ℕ) ≤ d := Nat.le_of_lt_succ (e i₀).isLt
        omega
      simp [hne_fs]
    · simp only [hsum, ↓reduceIte]
      rfl

/-- Explicit `Finset` covering all homogeneous polynomials `F : MvPolynomial (Fin n) K` of degree
`d` whose coefficients satisfy `Height.logHeight₁ (F.coeff α) ≤ L`, with cardinality at most
`Real.exp (18 * (Module.finrank ℚ K : ℝ) ^ 2 * ((d + 1) ^ n : ℝ) * max L 1)`. -/
theorem exists_finset_homogeneous_mvPolynomial_logHeight₁_le_card_bound
    (K : Type) [Field K] [NumberField K] (n d : ℕ) (L : ℝ) :
    ∃ T : Finset (MvPolynomial (Fin n) K),
      (∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d →
        (∀ α, Height.logHeight₁ (F.coeff α) ≤ L) → F ∈ T) ∧
      (T.card : ℝ) ≤
        Real.exp (18 * (Module.finrank ℚ K : ℝ) ^ 2 * (((d + 1) ^ n : ℕ) : ℝ) * max L 1) := by
  obtain ⟨S_L, hS_mem, hS_card⟩ := exists_finset_logHeight₁_le_card_bound K L
  let tables : Finset ((Fin n → Fin (d + 1)) → K) :=
    Fintype.piFinset fun _ : (Fin n → Fin (d + 1)) => S_L
  let T : Finset (MvPolynomial (Fin n) K) := tables.image mvPolyOfBoxTable
  refine ⟨T, ?_, ?_⟩
  · intro F hF_hom hF_bdd
    dsimp [T]
    rw [Finset.mem_image]
    refine ⟨fun e => F.coeff (Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))), ?_,
      mvPolyOfBoxTable_recover hF_hom⟩
    dsimp [tables]
    rw [Fintype.mem_piFinset]
    intro e
    exact hS_mem _ (hF_bdd _)
  · have hT_nat : T.card ≤ S_L.card ^ ((d + 1) ^ n) := by
      dsimp [T, tables]
      refine le_trans Finset.card_image_le ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hT_real : (T.card : ℝ) ≤ (S_L.card : ℝ) ^ ((d + 1) ^ n) := by
      exact_mod_cast hT_nat
    calc (T.card : ℝ)
        ≤ (S_L.card : ℝ) ^ ((d + 1) ^ n) := hT_real
      _ ≤ (Real.exp (18 * (Module.finrank ℚ K : ℝ) ^ 2 * max L 1)) ^ ((d + 1) ^ n) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hS_card _
      _ = Real.exp (18 * (Module.finrank ℚ K : ℝ) ^ 2 * (((d + 1) ^ n : ℕ) : ℝ) * max L 1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring

/-! ## 3. Non-weakening top-level clause collapse `Szpiro ⟹ Count` -/

private theorem two_pow_ge_succ (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => decide
  | succ k ih =>
      rw [pow_succ]
      omega

/-- **Non-Weakening Top-Level Clause Collapse (`Szpiro ⟹ Count`)**:
`AlpogeHypersurfaceSzpiro` (`SmoothHypersurfaces.EffectiveCase.Szpiro`) unconditionally implies
`AlpogeHypersurfaceCount` (`SmoothHypersurfaces.EffectiveCase.Count`), preserving `Computable G`
via `G'(k) = G k + (k * k + 7)`. -/
theorem alpogeHypersurfaceSzpiro_imp_count
    (hszpiro : AlpogeHypersurfaceSzpiro) :
    AlpogeHypersurfaceCount := by
  rcases hszpiro with ⟨G, hG_comp, hG⟩
  let G' : ℕ → ℕ := fun k => G k + (k * k + 7)
  have hG'_comp : Computable G' :=
    Computable₂.comp Primrec.nat_add.to_comp hG_comp
      ((Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id Primrec.id)
        (Primrec.const 7)).to_comp)
  refine ⟨G', hG'_comp, ?_⟩
  intro n d hd3 K _ _ S
  let m : ℕ := Module.finrank ℚ K
  have hm_pos : 1 ≤ m := Module.finrank_pos
  have h2m_ge2 : 2 ≤ 2 * m := by omega
  let L : ℝ := ((2 * m : ℕ) ^ G (n + d) : ℝ) * alpogeHypersurfaceCond S
  have hcond_ge1 : 1 ≤ alpogeHypersurfaceCond S := alpogeHypersurfaceCond_ge_one S
  have hpow_ge1 : (1 : ℝ) ≤ ((2 * m : ℕ) ^ G (n + d) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (G (n + d)) (2 * m) (by omega)
  have hL_ge1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hpow_ge1 hcond_ge1
  obtain ⟨T, hT_mem, hT_card⟩ :=
    exists_finset_homogeneous_mvPolynomial_logHeight₁_le_card_bound K n d L
  refine ⟨T, ?_, ?_⟩
  · rw [max_eq_left hL_ge1] at hT_card
    refine le_trans hT_card (Real.exp_le_exp.mpr ?_)
    have h18_le : 18 ≤ (2 * m) ^ 5 := by
      calc 18 ≤ 32 := by decide
        _ = 2 ^ 5 := by decide
        _ ≤ (2 * m) ^ 5 := Nat.pow_le_pow_left h2m_ge2 5
    have hm2_le : m ^ 2 ≤ (2 * m) ^ 2 :=
      Nat.pow_le_pow_left (by omega : m ≤ 2 * m) 2
    have hd1_pow_le : (d + 1) ^ n ≤ (2 * m) ^ ((n + d) * (n + d)) := by
      have hd1 : d + 1 ≤ 2 ^ (n + d) :=
        le_trans (two_pow_ge_succ d) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left d n))
      calc (d + 1) ^ n ≤ (2 ^ (n + d)) ^ n := Nat.pow_le_pow_left hd1 n
        _ = 2 ^ ((n + d) * n) := (pow_mul 2 (n + d) n).symm
        _ ≤ 2 ^ ((n + d) * (n + d)) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (n + d) (Nat.le_add_right n d))
        _ ≤ (2 * m) ^ ((n + d) * (n + d)) := Nat.pow_le_pow_left h2m_ge2 _
    have hnat_coeff :
        18 * m ^ 2 * ((d + 1) ^ n) * ((2 * m) ^ G (n + d)) ≤ (2 * m) ^ G' (n + d) := by
      calc 18 * m ^ 2 * ((d + 1) ^ n) * ((2 * m) ^ G (n + d))
          ≤ (2 * m) ^ 5 * (2 * m) ^ 2 * ((2 * m) ^ ((n + d) * (n + d))) *
              ((2 * m) ^ G (n + d)) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul h18_le hm2_le) hd1_pow_le)
              (le_rfl)
        _ = (2 * m) ^ G' (n + d) := by
            dsimp [G']
            simp only [← pow_add]
            congr 1
            omega
    have hreal_coeff :
        (18 : ℝ) * (m : ℝ) ^ 2 * (((d + 1) ^ n : ℕ) : ℝ) * (((2 * m : ℕ) ^ G (n + d)) : ℝ) ≤
          (((2 * m : ℕ) ^ G' (n + d)) : ℝ) := by
      exact_mod_cast hnat_coeff
    dsimp [L]
    have hcond_nn : 0 ≤ alpogeHypersurfaceCond S := le_trans zero_le_one hcond_ge1
    calc 18 * (m : ℝ) ^ 2 * (((d + 1) ^ n : ℕ) : ℝ) *
            ((((2 * m : ℕ) ^ G (n + d)) : ℝ) * alpogeHypersurfaceCond S)
        = (18 * (m : ℝ) ^ 2 * (((d + 1) ^ n : ℕ) : ℝ) * (((2 * m : ℕ) ^ G (n + d)) : ℝ)) *
            alpogeHypersurfaceCond S := by ring
      _ ≤ (((2 * m : ℕ) ^ G' (n + d)) : ℝ) * alpogeHypersurfaceCond S :=
          mul_le_mul_of_nonneg_right hreal_coeff hcond_nn
  · intro F hF_hom hgood
    obtain ⟨a, g, hbdd⟩ := hG n d hd3 K S F hF_hom hgood
    refine ⟨a, g, hT_mem _ ?_ hbdd⟩
    -- Prove `C (a : K) * alpogeSubst g.val F` is homogeneous of degree `d`
    have hsum_hom : ∀ (s : Finset (Fin n)) (i : Fin n),
        (∑ j ∈ s, MvPolynomial.C (g.val i j) * MvPolynomial.X j).IsHomogeneous 1 := by
      intro s i
      induction s using Finset.cons_induction with
      | empty => simpa using MvPolynomial.isHomogeneous_zero (Fin n) K 1
      | cons j t hj ih =>
          rw [Finset.sum_cons]
          have hterm : (MvPolynomial.C (g.val i j) * MvPolynomial.X j).IsHomogeneous 1 := by
            simpa using (MvPolynomial.isHomogeneous_C (Fin n) (g.val i j)).mul
              (MvPolynomial.isHomogeneous_X K j)
          exact hterm.add ih
    have hsub_hom : (alpogeSubst g.val F).IsHomogeneous d := by
      unfold alpogeSubst
      rw [MvPolynomial.aeval_def]
      have h1 : (MvPolynomial.eval₂ MvPolynomial.C
          (fun i => ∑ j, MvPolynomial.C (g.val i j) * MvPolynomial.X j) F).IsHomogeneous
          (1 * d) :=
        hF_hom.eval₂ MvPolynomial.C
          (fun i => ∑ j, MvPolynomial.C (g.val i j) * MvPolynomial.X j)
          (fun r => MvPolynomial.isHomogeneous_C (Fin n) r)
          (fun i => hsum_hom Finset.univ i)
      rwa [one_mul] at h1
    simpa using (MvPolynomial.isHomogeneous_C (Fin n) (a : K)).mul hsub_hom

/-- Exact top-level equivalence `AlpogeShafarevichHypersurfaces ↔ AlpogeHypersurfaceSzpiro`. -/
theorem alpogeShafarevichHypersurfaces_iff_szpiro :
    AlpogeShafarevichHypersurfaces ↔ AlpogeHypersurfaceSzpiro :=
  ⟨fun h => h.2, fun h => ⟨alpogeHypersurfaceSzpiro_imp_count h, h⟩⟩

/-! ## 4. Low-dimension (`n ≤ 1`) unconditional resolution and Fermat ramified-prime barrier -/

private theorem alpogeSubst_one {A : Type} [CommRing A] {n : ℕ} (F : MvPolynomial (Fin n) A) :
    alpogeSubst (1 : Matrix (Fin n) (Fin n) A) F = F := by
  unfold alpogeSubst
  have hfun : (fun i : Fin n => ∑ j : Fin n,
      MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) A) i j) * MvPolynomial.X j) =
      MvPolynomial.X := by
    ext i : 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  rw [hfun]
  exact MvPolynomial.aeval_X_left_apply F

/-- In ambient variable counts `n ≤ 1` (`n = 0` or `n = 1`), the `Szpiro` height bound on degree-`d`
(`d ≥ 3`) homogeneous polynomials holds unconditionally for **every** growth schedule `G : ℕ → ℕ`. -/
theorem alpogeHypersurfaceSzpiro_dim_le_one
    (G : ℕ → ℕ) {n d : ℕ} (hn : n ≤ 1) (hd3 : 3 ≤ d)
    (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) K)
    (hF_hom : F.IsHomogeneous d) :
    ∃ (a : Kˣ) (g : Matrix.GeneralLinearGroup (Fin n) K),
      ∀ α, Height.logHeight₁ ((MvPolynomial.C (a : K) * alpogeSubst g.val F).coeff α) ≤
        ((2 * Module.finrank ℚ K : ℕ) ^ G (n + d) : ℝ) * alpogeHypersurfaceCond S := by
  have hRHS_nn : 0 ≤ ((2 * Module.finrank ℚ K : ℕ) ^ G (n + d) : ℝ) *
      alpogeHypersurfaceCond S :=
    mul_nonneg (by positivity) (le_trans zero_le_one (alpogeHypersurfaceCond_ge_one S))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · have hF0 : F = 0 := by
      apply MvPolynomial.ext
      intro α
      change F.coeff α = 0
      by_contra hne
      have hw : Finsupp.weight 1 α = d := hF_hom hne
      have hα0 : α = 0 := Finsupp.ext fun i => Fin.elim0 i
      rw [hα0, map_zero] at hw
      omega
    refine ⟨1, 1, fun α => ?_⟩
    rw [hF0, Units.val_one, map_one, one_mul,
      show (1 : Matrix.GeneralLinearGroup (Fin 0) K).val = 1 from rfl, alpogeSubst_one]
    change Height.logHeight₁ (0 : K) ≤ _
    rw [Height.logHeight₁_zero]
    exact hRHS_nn
  · have hF_mon : F = MvPolynomial.monomial (Finsupp.single 0 d)
        (F.coeff (Finsupp.single 0 d)) := by
      apply MvPolynomial.ext
      intro α
      have hα_eq : α = Finsupp.single 0 (α 0) :=
        Finsupp.ext fun i => by
          have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
          subst hi; simp
      by_cases hαd : α = Finsupp.single 0 d
      · subst hαd; simp
      · simp only [MvPolynomial.coeff_monomial, Ne.symm hαd, ↓reduceIte]
        by_contra hne
        have hw : Finsupp.weight 1 α = d := hF_hom hne
        rw [hα_eq] at hw
        simp [Finsupp.weight_apply, Finsupp.sum_single_index] at hw
        exact hαd (hα_eq.trans (congrArg (Finsupp.single 0) hw))
    let c : K := F.coeff (Finsupp.single 0 d)
    by_cases hc0 : c = 0
    · refine ⟨1, 1, fun α => ?_⟩
      have hF0 : F = 0 := by rw [hF_mon]; change MvPolynomial.monomial _ c = 0; rw [hc0, MvPolynomial.monomial_zero]
      rw [hF0, Units.val_one, map_one, one_mul,
        show (1 : Matrix.GeneralLinearGroup (Fin 1) K).val = 1 from rfl, alpogeSubst_one]
      change Height.logHeight₁ (0 : K) ≤ _
      rw [Height.logHeight₁_zero]
      exact hRHS_nn
    · refine ⟨Units.mk0 c⁻¹ (inv_ne_zero hc0), 1, fun α => ?_⟩
      rw [show (1 : Matrix.GeneralLinearGroup (Fin 1) K).val = 1 from rfl, alpogeSubst_one]
      have hnorm : MvPolynomial.C ((Units.mk0 c⁻¹ (inv_ne_zero hc0) : Kˣ) : K) * F =
          MvPolynomial.monomial (Finsupp.single 0 d) (1 : K) := by
        rw [hF_mon]
        change MvPolynomial.C c⁻¹ * MvPolynomial.monomial (Finsupp.single 0 d) c = _
        rw [MvPolynomial.C_mul_monomial, inv_mul_cancel₀ hc0]
      rw [hnorm, MvPolynomial.coeff_monomial]
      split_ifs
      · rw [Height.logHeight₁_one]; exact hRHS_nn
      · rw [Height.logHeight₁_zero]; exact hRHS_nn

/-- `AlpogeHypersurfaceSzpiro` restricted to ambient dimensions `n ≥ 2` (`ℙ^{n-1}` of positive
projective dimension). -/
def AlpogeHypersurfaceSzpiroDimGeTwo : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧
    ∀ (n d : ℕ), 2 ≤ n → 3 ≤ d →
      ∀ (K : Type) [Field K] [NumberField K]
        (S : Finset (HeightOneSpectrum (𝓞 K))) (F : MvPolynomial (Fin n) K),
        F.IsHomogeneous d →
        (∀ v ∉ S, AlpogeGoodReduction v F) →
        ∃ (a : Kˣ) (g : Matrix.GeneralLinearGroup (Fin n) K),
          ∀ α, Height.logHeight₁ ((MvPolynomial.C (a : K) * alpogeSubst g.val F).coeff α) ≤
            ((2 * Module.finrank ℚ K : ℕ) ^ G (n + d) : ℝ) * alpogeHypersurfaceCond S

/-- Non-weakening reduction of `AlpogeHypersurfaceSzpiro` to `n ≥ 2`. -/
theorem alpogeHypersurfaceSzpiro_iff_dim_ge_two :
    AlpogeHypersurfaceSzpiro ↔ AlpogeHypersurfaceSzpiroDimGeTwo := by
  refine ⟨fun ⟨G, hcomp, hG⟩ => ⟨G, hcomp, fun n d _ hd3 K _ _ S F hhom hgood =>
    hG n d hd3 K S F hhom hgood⟩, ?_⟩
  rintro ⟨G, hcomp, hG⟩
  refine ⟨G, hcomp, fun n d hd3 K _ _ S F hhom hgood => ?_⟩
  by_cases hn2 : 2 ≤ n
  · exact hG n d hn2 hd3 K S F hhom hgood
  · exact alpogeHypersurfaceSzpiro_dim_le_one G (by omega) hd3 K S F hhom

/-- The degree-`d` Fermat hypersurface `∑_{i : Fin n} X_i^d` over a commutative ring `A`. -/
noncomputable def fermatHypersurfaceForm (A : Type) [CommRing A] (n d : ℕ) :
    MvPolynomial (Fin n) A :=
  ∑ i : Fin n, (MvPolynomial.X i) ^ d

/-- **Fermat Ramified-Prime Obstruction to `AlpogeIsSmoothForm`**:
for every commutative ring `A : Type`, every `n ≥ 2`, and every `d ≥ 1`, if `(d : A)` lies in any
proper ideal `I : Ideal A` (`I ≠ ⊤`, such as the maximal ideal of `(v.valuation K).valuationSubring`
at any prime `v` dividing `d`), then `¬ AlpogeIsSmoothForm (fermatHypersurfaceForm A n d)`. -/
theorem not_alpogeIsSmoothForm_fermat_of_mem_proper_ideal
    (A : Type) [CommRing A] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {I : Ideal A} (hI_ne_top : I ≠ ⊤) (hd_mem : (d : A) ∈ I) :
    ¬ AlpogeIsSmoothForm (fermatHypersurfaceForm A n d) := by
  intro hsmooth
  obtain ⟨M, hM_max, hIM⟩ := I.exists_le_maximal hI_ne_top
  let _ : M.IsMaximal := hM_max
  let κ : Type := A ⧸ M
  let _ : Field κ := Ideal.Quotient.field M
  let k : Type := AlgebraicClosure κ
  let φ : A →+* k := (algebraMap κ k).comp (Ideal.Quotient.mk M)
  have hd_zero_k : (d : k) = 0 := by
    have hφd : φ (d : A) = 0 := by
      dsimp [φ]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIM hd_mem), map_zero]
    simpa [map_natCast] using hφd
  let P : k[X] := Polynomial.X ^ d + 1
  have hP_deg : P.degree ≠ 0 := by
    dsimp [P]
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · rw [Polynomial.degree_X_pow]
      intro h0
      have hd0 : d = 0 := WithBot.coe_eq_coe.mp h0
      omega
    · rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hd
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root P hP_deg
  have h1_add_ζd : (1 : k) + ζ ^ d = 0 := by
    have hev : Polynomial.eval ζ P = 0 := hζ
    dsimp [P] at hev
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hev
    rwa [add_comm] at hev
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi1_ne_i0 : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let x : Fin n → k := fun i => if i = i0 then 1 else if i = i1 then ζ else 0
  have hx_ne : x ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i0
    simp [x] at h1
  have heval_F : MvPolynomial.eval₂ φ x (fermatHypersurfaceForm A n d) = 0 := by
    unfold fermatHypersurfaceForm
    rw [MvPolynomial.eval₂_sum]
    have hsum_pair :
        (∑ i : Fin n, MvPolynomial.eval₂ φ x (MvPolynomial.X i ^ d)) =
          MvPolynomial.eval₂ φ x (MvPolynomial.X i0 ^ d) +
            MvPolynomial.eval₂ φ x (MvPolynomial.X i1 ^ d) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi1_ne_i0, Finset.mem_univ i1⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
          MvPolynomial.eval₂ φ x (MvPolynomial.X i ^ d) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_ne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hi_ne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [x, hi_ne0, hi_ne1, zero_pow (by omega : d ≠ 0)]
      rw [hrest, add_zero]
    rw [hsum_pair]
    simp [x, hi1_ne_i0, one_pow, h1_add_ζd]
  have heval_pderiv : ∀ j : Fin n,
      MvPolynomial.eval₂ φ x (MvPolynomial.pderiv j (fermatHypersurfaceForm A n d)) = 0 := by
    intro j
    unfold fermatHypersurfaceForm
    rw [map_sum, MvPolynomial.eval₂_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MvPolynomial.pderiv_pow, MvPolynomial.eval₂_mul]
    have hcast : MvPolynomial.eval₂ φ x (d : MvPolynomial (Fin n) A) = (d : k) := by
      rw [← MvPolynomial.C_eq_coe_nat, MvPolynomial.eval₂_C, map_natCast]
    rw [MvPolynomial.eval₂_mul, hcast, hd_zero_k, zero_mul, zero_mul]
  exact hx_ne (hsmooth k φ x heval_F heval_pderiv)

/-! ## 5. Valuation-ring `k`-submodule & power algebra of `BirationalTypes.Regular` and `SameModel` -/

/-- `0` satisfies `AlpogeBirationalRegular D m 0` for every derivation tuple `D` and weight `m`. -/
theorem alpogeBirationalRegular_zero {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (D : Fin n → Derivation k K K) (m : ℕ) :
    AlpogeBirationalRegular D m 0 := by
  intro O _ _
  refine ⟨0, fun _ => 0, ?_⟩
  simp

/-- `AlpogeBirationalRegular D m` is closed under base-field scalar multiplication `c : k`. -/
theorem alpogeBirationalRegular_smul {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (D : Fin n → Derivation k K K) (m : ℕ) (c : k) {g : K}
    (hg : AlpogeBirationalRegular D m g) :
    AlpogeBirationalRegular D m (algebraMap k K c * g) := by
  intro O hO hk
  obtain ⟨a, u, rfl⟩ := hg O hO hk
  refine ⟨⟨algebraMap k K c, hk c⟩ * a, u, ?_⟩
  simp [mul_assoc]

/-- **Additive Closure of `AlpogeBirationalRegular D m` via Total Valuation Divisibility**:
for every `D : Fin n → Derivation k K K`, every `m : ℕ`, and every `g₁ g₂ : K`,
`AlpogeBirationalRegular D m g₁ → AlpogeBirationalRegular D m g₂ →
 AlpogeBirationalRegular D m (g₁ + g₂)`. -/
theorem alpogeBirationalRegular_add {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (D : Fin n → Derivation k K K) (m : ℕ) {g₁ g₂ : K}
    (hg₁ : AlpogeBirationalRegular D m g₁) (hg₂ : AlpogeBirationalRegular D m g₂) :
    AlpogeBirationalRegular D m (g₁ + g₂) := by
  intro O hO hk
  obtain ⟨a₁, u₁, rfl⟩ := hg₁ O hO hk
  obtain ⟨a₂, u₂, rfl⟩ := hg₂ O hO hk
  let δ₁ : K := (Matrix.of fun i j => D i (u₁ j : K)).det
  let δ₂ : K := (Matrix.of fun i j => D i (u₂ j : K)).det
  by_cases hδ₂ : δ₂ = 0
  · by_cases hm0 : m = 0
    · subst hm0
      refine ⟨a₁ + a₂, u₁, ?_⟩
      simp
    · refine ⟨a₁, u₁, ?_⟩
      change (a₁ : K) * δ₁ ^ m + (a₂ : K) * δ₂ ^ m = (a₁ : K) * δ₁ ^ m
      rw [hδ₂, zero_pow hm0, mul_zero, add_zero]
  · by_cases hδ₁ : δ₁ = 0
    · by_cases hm0 : m = 0
      · subst hm0
        refine ⟨a₁ + a₂, u₂, ?_⟩
        simp
      · refine ⟨a₂, u₂, ?_⟩
        change (a₁ : K) * δ₁ ^ m + (a₂ : K) * δ₂ ^ m = (a₂ : K) * δ₂ ^ m
        rw [hδ₁, zero_pow hm0, mul_zero, zero_add]
    · rcases O.mem_or_inv_mem (δ₁ * δ₂⁻¹) with hq_mem | hqinv_mem
      · let q : O := ⟨δ₁ * δ₂⁻¹, hq_mem⟩
        refine ⟨a₁ * q ^ m + a₂, u₂, ?_⟩
        have hδ₁_eq : δ₁ = (q : K) * δ₂ := by
          dsimp [q]
          rw [mul_assoc, inv_mul_cancel₀ hδ₂, mul_one]
        change (a₁ : K) * δ₁ ^ m + (a₂ : K) * δ₂ ^ m = ((a₁ * q ^ m + a₂ : O) : K) * δ₂ ^ m
        rw [hδ₁_eq, mul_pow]
        push_cast
        ring
      · have hrev : δ₂ * δ₁⁻¹ ∈ O := by
          have heq : (δ₁ * δ₂⁻¹)⁻¹ = δ₂ * δ₁⁻¹ := by
            rw [_root_.mul_inv_rev, inv_inv]
          rwa [← heq]
        let q' : O := ⟨δ₂ * δ₁⁻¹, hrev⟩
        refine ⟨a₁ + a₂ * q' ^ m, u₁, ?_⟩
        have hδ₂_eq : δ₂ = (q' : K) * δ₁ := by
          dsimp [q']
          rw [mul_assoc, inv_mul_cancel₀ hδ₁, mul_one]
        change (a₁ : K) * δ₁ ^ m + (a₂ : K) * δ₂ ^ m = ((a₁ + a₂ * q' ^ m : O) : K) * δ₁ ^ m
        rw [hδ₂_eq, mul_pow]
        push_cast
        ring

/-- Tensor-power closure of `AlpogeBirationalRegular`:
`AlpogeBirationalRegular D m g → AlpogeBirationalRegular D (m * r) (g ^ r)`. -/
theorem alpogeBirationalRegular_pow {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (D : Fin n → Derivation k K K) (m r : ℕ) {g : K}
    (hg : AlpogeBirationalRegular D m g) :
    AlpogeBirationalRegular D (m * r) (g ^ r) := by
  intro O hO hk
  obtain ⟨a, u, rfl⟩ := hg O hO hk
  refine ⟨a ^ r, u, ?_⟩
  rw [mul_pow, ← pow_mul]
  push_cast
  rfl

/-- Reflexivity, symmetry, and transitivity of `AlpogeSameModel K`. -/
theorem alpogeSameModel_equiv {N₁ N₂ N₃ : ℕ} (K : Type) {R : Type}
    [Field K] [Field R] [Algebra K R]
    (x₁ : Fin N₁ → R) (x₂ : Fin N₂ → R) (x₃ : Fin N₃ → R) :
    AlpogeSameModel K x₁ x₁ ∧
      (AlpogeSameModel K x₁ x₂ → AlpogeSameModel K x₂ x₁) ∧
      (AlpogeSameModel K x₁ x₂ → AlpogeSameModel K x₂ x₃ → AlpogeSameModel K x₁ x₃) :=
  ⟨fun _ _ => rfl,
   fun h O hk => (h O hk).symm,
   fun h₁ h₂ O hk => (h₁ O hk).trans (h₂ O hk)⟩

end TruthMines.HeightConjectureAndShafarevichVarieties
