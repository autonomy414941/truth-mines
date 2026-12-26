/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.EllipticHeightMatrixIndependence.Statement
public import TruthMines.Results.EllipticHeightMatrixIndependence.IntegralJBashmakovSah
public import TruthMines.NumberFieldBsdRegulatorAndPeriods.AdelicGl2AndMultiEmbeddingHeisenberg
import TruthMines.Core.NumberTheory.Transcendence.Drive.Closure

/-!
# Uniform Pairwise Bashmakov–Sah Heisenberg Isolation and Full Height-Matrix Elimination

Constructs for each upper-triangular index `ab : UpperTriIdx r` (`ab.1.1 ≤ ab.1.2`) a double
commutator `γ_ab = [[g_A, σ₁], [g_B, σ₁]] ∈ GK K_gauss` that shifts solely the single `(ab.1.1, ab.1.2)`
Néron–Tate height-pairing observable linearly with nonzero `ℓ`-adic slope while holding invariant
every other upper-triangular height-pairing entry, every `𝔾_m` rational-factor logarithm, and the
first-kind / `𝔾_m` periods `(ω₁, ω₁ τ, 2πi)`. Inductive application of
`algebraicIndependent_cons_of_motivic_orbit` followed by birational homogenization in `ω₁` yields
full joint algebraic independence of any `ℚ`-independent period base `(base : Fin (k + 1) → ℝ)`
with all `r (r + 1) / 2` upper-triangular entries of `bsdHeightMatrix E P`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.EllipticHeightMatrixIndependence

open Matrix WeierstrassCurve WeierstrassCurve.Affine Complex MvPolynomial
open scoped MatrixGroups BigOperators
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.Curves
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods
open TruthMines.NumberFieldBsdRegulatorAndPeriods

section BirationalPeriodHomogenization

/-- Single-coordinate birational division by `s 0 ≠ 0`: if `Fin.cons (s 0 * y) s` is algebraically
independent over `ℚ` (`s : Fin (m + 1) → ℝ`, `s 0 ≠ 0`), then `Fin.cons y s` is algebraically
independent over `ℚ`. -/
private theorem algebraicIndependent_cons_of_mul_zero
    {m : ℕ} {s : Fin (m + 1) → ℝ} (_hs0 : s 0 ≠ 0) {y : ℝ}
    (hAI : AlgebraicIndependent ℚ (Fin.cons (s 0 * y) s)) :
    AlgebraicIndependent ℚ (Fin.cons y s) := by
  classical
  rw [algebraicIndependent_iff]
  intro f hf
  let P : Polynomial (MvPolynomial (Fin (m + 1)) ℚ) := MvPolynomial.finSuccEquiv ℚ (m + 1) f
  let D : ℕ := P.natDegree
  let X₀ : MvPolynomial (Fin (m + 1)) ℚ := MvPolynomial.X 0
  let Q : Polynomial (MvPolynomial (Fin (m + 1)) ℚ) :=
    ∑ d ∈ P.support, Polynomial.C (P.coeff d * X₀ ^ (D - d)) * Polynomial.X ^ d
  let F : MvPolynomial (Fin (m + 2)) ℚ := (MvPolynomial.finSuccEquiv ℚ (m + 1)).symm Q
  have hfinSucc_eval : ∀ (z : ℝ) (g : MvPolynomial (Fin (m + 2)) ℚ),
      Polynomial.eval z
        ((MvPolynomial.finSuccEquiv ℚ (m + 1) g).map
          (MvPolynomial.aeval s : MvPolynomial (Fin (m + 1)) ℚ →ₐ[ℚ] ℝ).toRingHom) =
        MvPolynomial.aeval (Fin.cons z s) g := by
    intro z g
    let evRHS : MvPolynomial (Fin (m + 2)) ℚ →ₐ[ℚ] ℝ :=
      { toRingHom := (Polynomial.evalRingHom z).comp
          ((Polynomial.mapRingHom
              (MvPolynomial.aeval s : MvPolynomial (Fin (m + 1)) ℚ →ₐ[ℚ] ℝ).toRingHom).comp
            (MvPolynomial.finSuccEquiv ℚ (m + 1)).toAlgHom.toRingHom)
        commutes' := fun q ↦ by
          change Polynomial.eval z (Polynomial.map (MvPolynomial.aeval s).toRingHom
            ((MvPolynomial.finSuccEquiv ℚ (m + 1)).toAlgHom (algebraMap ℚ _ q))) =
            algebraMap ℚ ℝ q
          rw [AlgHom.commutes]
          change Polynomial.eval z (Polynomial.map (MvPolynomial.aeval s).toRingHom
            (Polynomial.C (MvPolynomial.C q))) = algebraMap ℚ ℝ q
          rw [Polynomial.map_C, Polynomial.eval_C]
          exact (MvPolynomial.aeval s).commutes q }
    have hhom_eq : evRHS = MvPolynomial.aeval (Fin.cons z s) := by
      apply MvPolynomial.algHom_ext
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change Polynomial.eval z (Polynomial.map (MvPolynomial.aeval s).toRingHom
          (MvPolynomial.finSuccEquiv ℚ (m + 1) (MvPolynomial.X 0))) = _
        rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
          MvPolynomial.aeval_X, Fin.cons_zero]
      · change Polynomial.eval z (Polynomial.map (MvPolynomial.aeval s).toRingHom
          (MvPolynomial.finSuccEquiv ℚ (m + 1) (MvPolynomial.X j.succ))) = _
        rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C,
          MvPolynomial.aeval_X, Fin.cons_succ]
        exact MvPolynomial.aeval_X s j
    exact DFunLike.congr_fun hhom_eq g
  have hF_eval : MvPolynomial.aeval (Fin.cons (s 0 * y) s) F = 0 := by
    rw [← hfinSucc_eval (s 0 * y) F]
    have hQF : MvPolynomial.finSuccEquiv ℚ (m + 1) F = Q :=
      (MvPolynomial.finSuccEquiv ℚ (m + 1)).apply_symm_apply Q
    rw [hQF]
    have hP0 : Polynomial.eval y
        (P.map (MvPolynomial.aeval s : MvPolynomial (Fin (m + 1)) ℚ →ₐ[ℚ] ℝ).toRingHom) = 0 := by
      change Polynomial.eval y (Polynomial.map (MvPolynomial.aeval s).toRingHom
        (MvPolynomial.finSuccEquiv ℚ (m + 1) f)) = 0
      rw [hfinSucc_eval y f]
      exact hf
    have hQ_eval : Polynomial.eval (s 0 * y)
        (Q.map (MvPolynomial.aeval s : MvPolynomial (Fin (m + 1)) ℚ →ₐ[ℚ] ℝ).toRingHom) =
        (s 0) ^ D * Polynomial.eval y
          (P.map (MvPolynomial.aeval s : MvPolynomial (Fin (m + 1)) ℚ →ₐ[ℚ] ℝ).toRingHom) := by
      dsimp [Q]
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum,
        Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_le : d ≤ D := Polynomial.le_natDegree_of_mem_supp d hd
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      change MvPolynomial.aeval s (P.coeff d * X₀ ^ (D - d)) * (s 0 * y) ^ d =
        (s 0) ^ D * (MvPolynomial.aeval s (P.coeff d) * y ^ d)
      rw [map_mul, map_pow, show MvPolynomial.aeval s X₀ = s 0 from MvPolynomial.aeval_X s 0,
        mul_pow]
      have hpow : (s 0) ^ (D - d) * (s 0) ^ d = (s 0) ^ D := by
        rw [← pow_add, Nat.sub_add_cancel hd_le]
      calc (MvPolynomial.aeval s (P.coeff d) * (s 0) ^ (D - d)) * ((s 0) ^ d * y ^ d)
          = ((s 0) ^ (D - d) * (s 0) ^ d) * (MvPolynomial.aeval s (P.coeff d) * y ^ d) := by ring
        _ = (s 0) ^ D * (MvPolynomial.aeval s (P.coeff d) * y ^ d) := by rw [hpow]
    rw [hQ_eval, hP0, mul_zero]
  have hF0 : F = 0 := algebraicIndependent_iff.mp hAI F hF_eval
  have hQ0 : Q = 0 := by
    have h1 := congrArg (MvPolynomial.finSuccEquiv ℚ (m + 1)) hF0
    rwa [(MvPolynomial.finSuccEquiv ℚ (m + 1)).apply_symm_apply Q, map_zero] at h1
  have hX₀_ne : X₀ ≠ 0 := MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin (m + 1))
  have hP0_poly : P = 0 := by
    refine Polynomial.ext fun d ↦ ?_
    rw [Polynomial.coeff_zero]
    by_cases hd : d ∈ P.support
    · have hc := congrArg (fun p ↦ p.coeff d) hQ0
      rw [Polynomial.coeff_zero] at hc
      dsimp [Q] at hc
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d
        (fun b _ hbd ↦ by rw [Polynomial.coeff_C_mul_X_pow]; simp [hbd.symm])
        (fun hnot ↦ (hnot hd).elim)] at hc
      rw [Polynomial.coeff_C_mul_X_pow] at hc
      simp only [↓reduceIte] at hc
      exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero (D - d) hX₀_ne)
    · exact Polynomial.notMem_support_iff.mp hd
  exact (MvPolynomial.finSuccEquiv ℚ (m + 1)).injective (hP0_poly.trans (map_zero _).symm)

/-- Multi-coordinate birational division by `(q : ℝ) * base 0` (`q : ℚ`, `q ≠ 0`, `base 0 ≠ 0`):
if `Sum.elim base (fun a : α ↦ ((q : ℝ) * base 0) * ys a)` is algebraically independent over `ℚ`,
then `Sum.elim base ys` is algebraically independent over `ℚ`. -/
theorem algebraicIndependent_div_inl_zero
    {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {base : Fin (k + 1) → ℝ} {ys : α → ℝ} {q : ℚ}
    (hq : q ≠ 0) (hbase0 : base 0 ≠ 0)
    (hAI : AlgebraicIndependent ℚ (Sum.elim base (fun a : α ↦ ((q : ℝ) * base 0) * ys a))) :
    AlgebraicIndependent ℚ (Sum.elim base ys) := by
  classical
  -- Step 1: Remove the rational factor `q` via `algebraicIndependent_scale_rat`:
  let c_rat : Fin (k + 1) ⊕ α → ℚ
    | .inl _ => 1
    | .inr _ => q⁻¹
  have hc_ne : ∀ idx, c_rat idx ≠ 0 := by
    rintro (_ | _)
    · exact one_ne_zero
    · exact inv_ne_zero hq
  have hAI_scaled := algebraicIndependent_scale_rat hAI c_rat hc_ne
  have hqR_ne : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hscaled_eq :
      (fun idx : Fin (k + 1) ⊕ α ↦
        (c_rat idx : ℝ) * Sum.elim base (fun a : α ↦ ((q : ℝ) * base 0) * ys a) idx) =
      Sum.elim base (fun a : α ↦ base 0 * ys a) := by
    ext idx
    cases idx with
    | inl i => simp [c_rat]
    | inr a =>
      dsimp [c_rat]
      rw [Rat.cast_inv]
      calc (q : ℝ)⁻¹ * (((q : ℝ) * base 0) * ys a)
          = ((q : ℝ)⁻¹ * (q : ℝ)) * (base 0 * ys a) := by ring
        _ = base 0 * ys a := by rw [inv_mul_cancel₀ hqR_ne, one_mul]
  rw [hscaled_eq] at hAI_scaled
  -- Step 2: Reindex `α ≃ Fin N` and divide out `base 0` coordinate-by-coordinate:
  let N := Fintype.card α
  let eα : Fin N ≃ α := (Fintype.equivFin α).symm
  let w : Fin N → ℝ := fun i ↦ ys (eα i)
  let hybrid (j : ℕ) : Fin (k + 1) ⊕ Fin N → ℝ
    | .inl i => base i
    | .inr i => if i.1 < j then w i else base 0 * w i
  have hhyb0 : AlgebraicIndependent ℚ (hybrid 0) := by
    let e_sum : Fin (k + 1) ⊕ Fin N ≃ Fin (k + 1) ⊕ α := (Equiv.refl _).sumCongr eα
    have heq : hybrid 0 = Sum.elim base (fun a : α ↦ base 0 * ys a) ∘ e_sum := by
      ext idx
      cases idx with
      | inl i => rfl
      | inr i => simp [hybrid, e_sum, w]
    rw [heq]
    exact hAI_scaled.comp e_sum e_sum.injective
  have hstep : ∀ j : ℕ, j ≤ N → AlgebraicIndependent ℚ (hybrid j) := by
    intro j
    induction j with
    | zero => intro _; exact hhyb0
    | succ j ih =>
      intro hj_succ
      have hj_lt : j < N := Nat.lt_of_succ_le hj_succ
      have hprev : AlgebraicIndependent ℚ (hybrid j) := ih hj_lt.le
      let j_fin : Fin N := ⟨j, hj_lt⟩
      -- Equivalence `Fin ((k + N))` placing `.inr j_fin` at `0` and `.inl 0` at `1` (`s 0 = base 0`):
      let Rest := {idx : Fin (k + 1) ⊕ Fin N // idx ≠ .inr j_fin ∧ idx ≠ .inl 0}
      let M_rest := Fintype.card Rest
      let e_rest : Fin M_rest ≃ Rest := (Fintype.equivFin Rest).symm
      let φ : Fin (M_rest + 2) → Fin (k + 1) ⊕ Fin N :=
        Fin.cases (.inr j_fin) (Fin.cases (.inl 0) (fun t ↦ (e_rest t).1))
      have hφ_inj : Function.Injective φ := by
        intro u v h
        rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u₁, rfl⟩
        · rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v₁, rfl⟩
          · rfl
          · rcases Fin.eq_zero_or_eq_succ v₁ with rfl | ⟨t₂, rfl⟩
            · simp only [φ, Fin.cases_zero, Fin.cases_succ] at h
              nomatch h
            · simp only [φ, Fin.cases_zero, Fin.cases_succ] at h
              exact False.elim ((e_rest t₂).2.1 h.symm)
        · rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v₁, rfl⟩
          · rcases Fin.eq_zero_or_eq_succ u₁ with rfl | ⟨t₁, rfl⟩
            · simp only [φ, Fin.cases_zero, Fin.cases_succ] at h
              nomatch h
            · simp only [φ, Fin.cases_zero, Fin.cases_succ] at h
              exact False.elim ((e_rest t₁).2.1 h)
          · refine congrArg Fin.succ ?_
            rcases Fin.eq_zero_or_eq_succ u₁ with rfl | ⟨t₁, rfl⟩
            · rcases Fin.eq_zero_or_eq_succ v₁ with rfl | ⟨t₂, rfl⟩
              · rfl
              · simp only [φ, Fin.cases_zero, Fin.cases_succ] at h
                exact False.elim ((e_rest t₂).2.2 h.symm)
            · rcases Fin.eq_zero_or_eq_succ v₁ with rfl | ⟨t₂, rfl⟩
              · simp only [φ, Fin.cases_zero, Fin.cases_succ] at h
                exact False.elim ((e_rest t₁).2.2 h)
              · simp only [φ, Fin.cases_succ] at h
                exact congrArg Fin.succ (e_rest.injective (Subtype.ext h))
      have hcard_eq : M_rest + 2 = Fintype.card (Fin (k + 1) ⊕ Fin N) := by
        have h1 : Fintype.card Rest + 2 = Fintype.card (Fin (k + 1) ⊕ Fin N) := by
          have hne_pair : (.inr j_fin : Fin (k + 1) ⊕ Fin N) ≠ .inl 0 := by simp
          have huniv : (Finset.univ.filter
              (fun idx : Fin (k + 1) ⊕ Fin N ↦ idx ≠ .inr j_fin ∧ idx ≠ .inl 0)).card + 2 =
              (Finset.univ : Finset (Fin (k + 1) ⊕ Fin N)).card := by
            have hs1 : Finset.univ.filter
                (fun idx : Fin (k + 1) ⊕ Fin N ↦ idx ≠ .inr j_fin ∧ idx ≠ .inl 0) =
                (Finset.univ.erase (.inr j_fin)).erase (.inl 0) := by
              ext x
              simp [and_comm]
            rw [hs1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _)]
            have hge2 : 2 ≤ (Finset.univ : Finset (Fin (k + 1) ⊕ Fin N)).card := by
              rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
              omega
            omega
          simpa [Rest, Fintype.card_subtype] using huniv
        exact h1
      let e_φ : Fin (M_rest + 2) ≃ Fin (k + 1) ⊕ Fin N :=
        Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
          ⟨hφ_inj, by rw [Fintype.card_fin]; exact hcard_eq⟩)
      let s_tail : Fin (M_rest + 1) → ℝ :=
        Fin.cases (base 0) (fun t ↦ hybrid j (e_rest t).1)
      have hs_tail0 : s_tail 0 = base 0 := rfl
      have hcomp_j : hybrid j ∘ e_φ = Fin.cons (s_tail 0 * w j_fin) s_tail := by
        ext u
        refine Fin.cases ?_ (fun u' ↦ ?_) u
        · change hybrid j (.inr j_fin) = base 0 * w j_fin
          simp [hybrid, j_fin]
        · refine Fin.cases ?_ (fun t ↦ ?_) u'
          · rfl
          · rfl
      have hcomp_succ : hybrid (j + 1) ∘ e_φ = Fin.cons (w j_fin) s_tail := by
        ext u
        refine Fin.cases ?_ (fun u' ↦ ?_) u
        · change hybrid (j + 1) (.inr j_fin) = w j_fin
          simp [hybrid, j_fin]
        · refine Fin.cases ?_ (fun t ↦ ?_) u'
          · rfl
          · change hybrid (j + 1) (e_rest t).1 = hybrid j (e_rest t).1
            rcases hidx : (e_rest t).1 with i | i
            · rfl
            · have hne : i ≠ j_fin := fun h0 ↦ (e_rest t).2.1 (by rw [hidx, h0])
              have hne_val : i.1 ≠ j := fun h0 ↦ hne (Fin.ext h0)
              have hiff : (i.1 < j + 1) ↔ (i.1 < j) := by omega
              dsimp [hybrid]
              simp [hiff]
      have hAI_cons_mul : AlgebraicIndependent ℚ (Fin.cons (s_tail 0 * w j_fin) s_tail) := by
        rw [← hcomp_j]
        exact hprev.comp e_φ e_φ.injective
      have hAI_cons : AlgebraicIndependent ℚ (Fin.cons (w j_fin) s_tail) :=
        algebraicIndependent_cons_of_mul_zero (by rw [hs_tail0]; exact hbase0) hAI_cons_mul
      rw [← hcomp_succ] at hAI_cons
      have hback : hybrid (j + 1) = (hybrid (j + 1) ∘ e_φ) ∘ e_φ.symm := by
        ext x; simp
      rw [hback]
      exact hAI_cons.comp e_φ.symm e_φ.symm.injective
  have hhybN := hstep N le_rfl
  let e_inv : Fin (k + 1) ⊕ α ≃ Fin (k + 1) ⊕ Fin N := (Equiv.refl _).sumCongr eα.symm
  have hfinal_eq : Sum.elim base ys = hybrid N ∘ e_inv := by
    ext idx
    cases idx with
    | inl i => rfl
    | inr a =>
      change ys a = if (eα.symm a).1 < N then w (eα.symm a) else base 0 * w (eα.symm a)
      simp only [(eα.symm a).2, ↓reduceIte]
      dsimp [w]
      rw [eα.apply_symm_apply]
  rw [hfinal_eq]
  exact hhybN.comp e_inv e_inv.injective

end BirationalPeriodHomogenization

section PairwiseHeisenbergAndElimination

private instance instDriveClosurePairwise : Drive.Closure := Drive.Closure.assembled
attribute [local instance] Curves.analyticCurve

local instance instNeZeroEllLvlPair (ℓ : ℕ) [NeZero ℓ] (n : ℕ) : NeZero (ellLvl ℓ n) :=
  ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩

private theorem periodMat_mul_heisenberg4_center_pair {A B : ℤ}
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : AnalyticPointData A B hω₁ τ hA_τ hB_τ S) (z : ℂ) (a b : Fin 4) :
    (D.periodMat * heisenberg4 (0 : ℂ) 0 z) a b =
      D.periodMat a b + if a = 2 ∧ b = 3 then (2 * Real.pi * I) * z else 0 := by
  (fin_cases a <;> fin_cases b <;>
    simp [AnalyticPointData.periodMat, heisenberg4, Matrix.mul_apply, Fin.sum_univ_four]); ring

private theorem map_heisenberg4_center_pair {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (c : R) :
    (heisenberg4 (0 : R) 0 c).map φ = heisenberg4 (0 : S) 0 (φ c) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [heisenberg4]

private theorem aeval_rename_comp_pair {σ τ R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (f : σ → τ) (g : τ → A) (p : MvPolynomial σ R) :
    aeval g (MvPolynomial.rename f p) = aeval (g ∘ f) p := by
  have h : (aeval g).comp (MvPolynomial.rename (R := R) f) = aeval (g ∘ f) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp
  exact DFunLike.congr_fun h p

/-- **Uniform Pairwise Bashmakov–Sah Heisenberg Commutator Construction**:
Given level-`n` Bashmakov–Sah Kummer surjectivity `hsurj` and `σ₁ : GK K_gauss` acting as `-I₂`
mod `ℓ` (`ℓ ≥ 5`), constructs for any target index `ab : UpperTriIdx r` (`ab.1.1 ≤ ab.1.2`)
elements `g_A, g_B, τ_A, τ_B, γ_ab : GK K_gauss` such that `τ_A` shifts division tower `ab.1.1`
by `![2, 0]` mod `ℓ` while fixing all towers `i ≠ ab.1.1` at every level `ℓ^{n+1}`, and `τ_B`
shifts division tower `ab.1.2` by `![0, 2]` mod `ℓ` while fixing all towers `i ≠ ab.1.2` at every
level `ℓ^{n+1}`. -/
private theorem exists_pairwise_heisenberg_commutator
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {r : ℕ} (hr : 0 < r)
    {Q : Fin r → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : ∀ i : Fin r, AnalyticPointData A B hω₁ τ hA_τ hB_τ (Q i))
    {ℓ : ℕ} [hℓ_fact : Fact ℓ.Prime] [NeZero ℓ]
    (σ₁ : GK K_gauss)
    (hσ₁_0 : (galoisTorsionRep (analyticTorsionEquiv (D ⟨0, hr⟩) ℓ 0) (σ₁ : GQ)).val = -1)
    (hsurj : ∀ (n : ℕ) (target : Fin r → (Fin 2 → ZMod (ellLvl ℓ n))),
      ∃ h : GK K_gauss,
        (∀ T ∈ torsionAddSubgroup
            (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
            (ellLvl ℓ n),
          Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
            (h : GQ).toAlgHom T = T) ∧
        (∀ i : Fin r,
          Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (h : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
            (D i).divPt (ellLvl ℓ n) +
              (analyticTorsionEquiv (D ⟨0, hr⟩) ℓ n (target i)).1))
    (ab : UpperTriIdx r) :
    let Ψ_an := analyticTorsionEquiv (D ⟨0, hr⟩) ℓ
    ∃ (g_A g_B τ_A τ_B γ_ab : GK K_gauss),
      τ_A = g_A * σ₁ * g_A⁻¹ * σ₁⁻¹ ∧
      τ_B = g_B * σ₁ * g_B⁻¹ * σ₁⁻¹ ∧
      γ_ab = τ_A * τ_B * τ_A⁻¹ * τ_B⁻¹ ∧
      (∀ n : ℕ,
        galoisTorsionRep (Ψ_an n) (τ_A : GQ) = 1 ∧
          galoisTorsionRep (Ψ_an n) (τ_B : GQ) = 1) ∧
      (∀ (n : ℕ) (i : Fin r), i ≠ ab.1.1 →
        Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
            (τ_A : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (D i).divPt (ellLvl ℓ n)) ∧
      (∀ (n : ℕ) (i : Fin r), i ≠ ab.1.2 →
        Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
            (τ_B : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (D i).divPt (ellLvl ℓ n)) ∧
      Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
          (τ_A : GQ).toAlgHom ((D ab.1.1).divPt ℓ) =
        (D ab.1.1).divPt ℓ + (Ψ_an 0 ![(2 : ZMod ℓ), 0]).1 ∧
      Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
          (τ_B : GQ).toAlgHom ((D ab.1.2).divPt ℓ) =
        (D ab.1.2).divPt ℓ + (Ψ_an 0 ![0, (2 : ZMod ℓ)]).1 := by
  classical
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let D₀ := D ⟨0, hr⟩
  let Ψ_an := analyticTorsionEquiv D₀ ℓ
  have hℓ : ℓ.Prime := hℓ_fact.out
  have hΨ_apply : ∀ (m : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ m)),
      Ψ_an m v = D₀.torsionHom (ellLvl ℓ m) v := fun _ _ ↦ rfl
  let mkTargetSet (tIdx : Fin r) (b_nat : Fin 2 → ℕ) (n : ℕ) : Set (GK K_gauss) :=
    (⋂ v : Fin 2 → ZMod (ellLvl ℓ n),
      {g : GK K_gauss |
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom (Ψ_an n v).1 = (Ψ_an n v).1}) ∩
    (⋂ i : Fin r,
      {g : GK K_gauss |
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (D i).divPt (ellLvl ℓ n) +
            (Ψ_an n (if i = tIdx then fun c ↦ (b_nat c : ZMod (ellLvl ℓ n)) else 0)).1})
  have hClosed_target : ∀ (tIdx : Fin r) (b_nat : Fin 2 → ℕ) (n : ℕ),
      IsClosed (mkTargetSet tIdx b_nat n) := by
    intro tIdx b_nat n
    exact (isClosed_iInter fun v ↦ isClosed_galPoint_eq _ _).inter
      (isClosed_iInter fun i ↦ isClosed_galPoint_eq _ _)
  have hNonempty_target : ∀ (tIdx : Fin r) (b_nat : Fin 2 → ℕ) (n : ℕ),
      (mkTargetSet tIdx b_nat n).Nonempty := by
    intro tIdx b_nat n
    let t_n : Fin r → (Fin 2 → ZMod (ellLvl ℓ n)) :=
      fun i ↦ if i = tIdx then fun c ↦ (b_nat c : ZMod (ellLvl ℓ n)) else 0
    obtain ⟨h, hh_tors, hh_div⟩ := hsurj n t_n
    exact ⟨h, Set.mem_inter
      (Set.mem_iInter.mpr fun v ↦ hh_tors (Ψ_an n v).1 (Ψ_an n v).2)
      (Set.mem_iInter.mpr fun i ↦ hh_div i)⟩
  have hStep_target : ∀ (tIdx : Fin r) (b_nat : Fin 2 → ℕ) (n : ℕ),
      mkTargetSet tIdx b_nat (n + 1) ⊆ mkTargetSet tIdx b_nat n := by
    intro tIdx b_nat n g ⟨hg_tors, hg_div⟩
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    refine Set.mem_inter ?_ ?_
    · refine Set.mem_iInter.mpr fun v ↦ ?_
      let w : Fin 2 → ZMod (ellLvl ℓ (n + 1)) := fun c ↦ ((v c).val : ZMod (ellLvl ℓ (n + 1)))
      have hw : Point.map (W' := E.toAffine) (g : GQ).toAlgHom (Ψ_an (n + 1) w).1 =
          (Ψ_an (n + 1) w).1 := Set.mem_iInter.mp hg_tors w
      have hℓw := congrArg (fun P ↦ ℓ • P) hw
      have h1 := D₀.div_nsmul_torsionHom hdvd w
      rw [hquot] at h1
      have hcast_w : (fun c : Fin 2 ↦ (w c).cast) = v := by
        ext c; dsimp [w]; rw [ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]
      rw [hcast_w, ← hΨ_apply (n + 1), ← hΨ_apply n] at h1
      change Point.map (g : GQ).toAlgHom (Ψ_an n v).1 = (Ψ_an n v).1
      rw [← h1, map_nsmul]; exact hℓw
    · refine Set.mem_iInter.mpr fun i ↦ ?_
      have hi : Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ (n + 1))) =
          (D i).divPt (ellLvl ℓ (n + 1)) +
            (Ψ_an (n + 1) (if i = tIdx then fun c ↦ (b_nat c : ZMod (ellLvl ℓ (n + 1))) else 0)).1 :=
        Set.mem_iInter.mp hg_div i
      have hℓi := congrArg (fun P ↦ ℓ • P) hi
      have hdiv_lo : ℓ • (D i).divPt (ellLvl ℓ (n + 1)) = (D i).divPt (ellLvl ℓ n) := by
        have h1 := (D i).div_nsmul_divPt hdvd; rwa [hquot] at h1
      rw [← map_nsmul, nsmul_add, hdiv_lo] at hℓi
      have htors_lo : ℓ • (Ψ_an (n + 1)
          (if i = tIdx then fun c ↦ (b_nat c : ZMod (ellLvl ℓ (n + 1))) else 0)).1 =
          (Ψ_an n (if i = tIdx then fun c ↦ (b_nat c : ZMod (ellLvl ℓ n)) else 0)).1 := by
        have h1 := D₀.div_nsmul_torsionHom hdvd
          (if i = tIdx then fun c ↦ (b_nat c : ZMod (ellLvl ℓ (n + 1))) else 0)
        rw [hquot, ← hΨ_apply (n + 1)] at h1
        refine h1.trans ?_
        rw [← hΨ_apply n]
        refine congrArg Subtype.val (congrArg (Ψ_an n) ?_)
        ext c; split_ifs <;> simp [ZMod.cast_natCast hdvd]
      rw [htors_lo] at hℓi; exact hℓi
  obtain ⟨g_A, hg_A_all⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (mkTargetSet ab.1.1 ![1, 0]) (hStep_target ab.1.1 ![1, 0]) (hNonempty_target ab.1.1 ![1, 0])
    (hClosed_target ab.1.1 ![1, 0] 0).isCompact (hClosed_target ab.1.1 ![1, 0])
  obtain ⟨g_B, hg_B_all⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (mkTargetSet ab.1.2 ![0, 1]) (hStep_target ab.1.2 ![0, 1]) (hNonempty_target ab.1.2 ![0, 1])
    (hClosed_target ab.1.2 ![0, 1] 0).isCompact (hClosed_target ab.1.2 ![0, 1])
  have hact_comp : ∀ (u v : GQ) (P : (Affine.baseChange E.toAffine qbar).Point),
      Point.map (W' := E.toAffine) (u * v).toAlgHom P =
        Point.map u.toAlgHom (Point.map v.toAlgHom P) := by
    intro u v P
    cases P with
    | zero =>
      change Point.map (u * v).toAlgHom 0 = Point.map u.toAlgHom (Point.map v.toAlgHom 0)
      rw [Point.map_zero, Point.map_zero, Point.map_zero]
    | some x y hns => rw [Point.map_some, Point.map_some, Point.map_some]; rfl
  have hact_one : ∀ P : (Affine.baseChange E.toAffine qbar).Point,
      Point.map (W' := E.toAffine) (1 : GQ).toAlgHom P = P := by
    intro P
    cases P with
    | zero => change Point.map (1 : GQ).toAlgHom 0 = 0; rw [Point.map_zero]
    | some x y hns => rw [Point.map_some]; rfl
  let τ_A : GK K_gauss := g_A * σ₁ * g_A⁻¹ * σ₁⁻¹
  let τ_B : GK K_gauss := g_B * σ₁ * g_B⁻¹ * σ₁⁻¹
  let γ_ab : GK K_gauss := τ_A * τ_B * τ_A⁻¹ * τ_B⁻¹
  have hcomm_props : ∀ (tIdx : Fin r) {b_nat : Fin 2 → ℕ} {g : GK K_gauss}
      (hg : g ∈ ⋂ n : ℕ, mkTargetSet tIdx b_nat n),
      let τ_g : GK K_gauss := g * σ₁ * g⁻¹ * σ₁⁻¹
      (∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1) ∧
      (∀ (n : ℕ) (i : Fin r), i ≠ tIdx →
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (D i).divPt (ellLvl ℓ n)) ∧
      (Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D tIdx).divPt ℓ) =
        (D tIdx).divPt ℓ + (Ψ_an 0 (fun c ↦ (2 : ZMod ℓ) * (b_nat c : ZMod ℓ))).1) := by
    intro tIdx b_nat g hg τ_g
    have hg_rep1 : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (g : GQ) = 1 := by
      intro n
      obtain ⟨hg_tors, _⟩ := Set.mem_iInter.mp hg n
      apply Units.ext; ext a' b'
      have hv := Set.mem_iInter.mp hg_tors (Pi.single b' 1)
      have hmv := (galoisTorsionRep_mulVec_iff (Ψ_an n) (g : GQ) (Pi.single b' 1)
        (Pi.single b' 1)).mpr hv
      simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using
        congrFun hmv a'
    have hg_fix_tors : ∀ (n : ℕ) {T : (Affine.baseChange E.toAffine qbar).Point},
        T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom T = T ∧
          Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom T = T := by
      intro n T hT
      obtain ⟨hg_tors, _⟩ := Set.mem_iInter.mp hg n
      obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
      have h1 : Point.map (W' := E.toAffine) (g : GQ).toAlgHom T = T := by
        rw [← hv1]; exact Set.mem_iInter.mp hg_tors v
      refine ⟨h1, ?_⟩
      have h2 := congrArg (Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom) h1
      rw [← hact_comp, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, hact_one] at h2
      exact h2.symm
    have hshift_tors : ∀ (n : ℕ) (u : GQ) (i : Fin r),
        Point.map (W' := E.toAffine) u.toAlgHom ((D i).divPt (ellLvl ℓ n)) -
          (D i).divPt (ellLvl ℓ n) ∈
        torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
      intro n u i
      change (ellLvl ℓ n) • (Point.map u.toAlgHom ((D i).divPt (ellLvl ℓ n)) -
        (D i).divPt (ellLvl ℓ n)) = 0
      have h1 : (ellLvl ℓ n) • Point.map u.toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (ellLvl ℓ n) • (D i).divPt (ellLvl ℓ n) := by
        rw [← map_nsmul, (D i).nsmul_divPt, point_map_toBaseChangePoint E u.toAlgHom (Q i)]
      have hsub_add : Point.map u.toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (Point.map u.toAlgHom ((D i).divPt (ellLvl ℓ n)) - (D i).divPt (ellLvl ℓ n)) +
            (D i).divPt (ellLvl ℓ n) := by abel
      have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsub_add
      rw [nsmul_add, h1] at h2
      exact add_right_cancel (h2.symm.trans (zero_add _).symm)
    have hτ_rep1 : ∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1 := by
      intro n
      dsimp [τ_g]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hg_rep1 n, one_mul, inv_one, mul_one,
        mul_inv_cancel]
    have hσ₁_act0 : ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ,
        Point.map (W' := E.toAffine) (σ₁ : GQ).toAlgHom T = -T := by
      intro T hT
      obtain ⟨v, hv⟩ := (Ψ_an 0).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an 0 v).1 = T := congrArg Subtype.val hv
      have hneg1 : (Ψ_an 0 (-v)).1 = -(Ψ_an 0 v).1 := by rw [map_neg, AddSubgroup.coe_neg]
      rw [← hv1, ← hneg1]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an 0) (σ₁ : GQ) v (-v)).mp
      rw [hσ₁_0]; ext c; fin_cases c <;> simp
    refine ⟨hτ_rep1, ?_, ?_⟩
    · intro n i hi_ne
      obtain ⟨_, hg_div⟩ := Set.mem_iInter.mp hg n
      have hgi : Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (D i).divPt (ellLvl ℓ n) := by
        have h := Set.mem_iInter.mp hg_div i
        simp only [hi_ne, ↓reduceIte, map_zero, AddSubgroup.coe_zero, add_zero] at h; exact h
      have hginv_i : Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom
          ((D i).divPt (ellLvl ℓ n)) = (D i).divPt (ellLvl ℓ n) := by
        have h := congrArg (Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom) hgi
        rw [← hact_comp, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, hact_one] at h
        exact h.symm
      set S_inv := Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom
        ((D i).divPt (ellLvl ℓ n)) - (D i).divPt (ellLvl ℓ n)
      have hS_tors : S_inv ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) :=
        hshift_tors n ((σ₁⁻¹ : GK K_gauss) : GQ) i
      have hσinv_split : Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom
          ((D i).divPt (ellLvl ℓ n)) = (D i).divPt (ellLvl ℓ n) + S_inv := by
        dsimp [S_inv]; abel
      have h1 : Point.map (W' := E.toAffine)
          (((g⁻¹ * σ₁⁻¹ : GK K_gauss) : GQ)).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (D i).divPt (ellLvl ℓ n) + S_inv := by
        rw [Subgroup.coe_mul, hact_comp, hσinv_split, map_add, hginv_i,
          (hg_fix_tors n hS_tors).2]
      have h2 : Point.map (W' := E.toAffine)
          (((σ₁ * (g⁻¹ * σ₁⁻¹) : GK K_gauss) : GQ)).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
          (D i).divPt (ellLvl ℓ n) := by
        rw [Subgroup.coe_mul, hact_comp, h1, ← hσinv_split, ← hact_comp, ← Subgroup.coe_mul,
          mul_inv_cancel, Subgroup.coe_one, hact_one]
      have hτ_eq : τ_g = g * (σ₁ * (g⁻¹ * σ₁⁻¹)) := by dsimp [τ_g]; group
      rw [hτ_eq, Subgroup.coe_mul, hact_comp, h2, hgi]
    · obtain ⟨_, hg_div0⟩ := Set.mem_iInter.mp hg 0
      let b_vec : Fin 2 → ZMod ℓ := fun c ↦ (b_nat c : ZMod ℓ)
      have hg0 : Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D tIdx).divPt ℓ) =
          (D tIdx).divPt ℓ + (Ψ_an 0 b_vec).1 := by
        have h := Set.mem_iInter.mp hg_div0 tIdx
        simpa [ellLvl, b_vec] using h
      have hginv0 : Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom
          ((D tIdx).divPt ℓ) = (D tIdx).divPt ℓ - (Ψ_an 0 b_vec).1 := by
        have h := congrArg (Point.map (W' := E.toAffine) ((g⁻¹ : GK K_gauss) : GQ).toAlgHom) hg0
        rw [← hact_comp, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, hact_one,
          map_add, (hg_fix_tors 0 (Ψ_an 0 b_vec).2).2] at h
        exact eq_sub_of_add_eq h.symm
      set S_inv := Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom
        ((D tIdx).divPt ℓ) - (D tIdx).divPt ℓ
      have hS_tors : S_inv ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ :=
        hshift_tors 0 ((σ₁⁻¹ : GK K_gauss) : GQ) tIdx
      have hσinv_split : Point.map (W' := E.toAffine) ((σ₁⁻¹ : GK K_gauss) : GQ).toAlgHom
          ((D tIdx).divPt ℓ) = (D tIdx).divPt ℓ + S_inv := by
        dsimp [S_inv]; abel
      have h1 : Point.map (W' := E.toAffine)
          (((g⁻¹ * σ₁⁻¹ : GK K_gauss) : GQ)).toAlgHom ((D tIdx).divPt ℓ) =
          (D tIdx).divPt ℓ - (Ψ_an 0 b_vec).1 + S_inv := by
        rw [Subgroup.coe_mul, hact_comp, hσinv_split, map_add, hginv0,
          (hg_fix_tors 0 hS_tors).2]
      have hσ_restore : Point.map (W' := E.toAffine) (σ₁ : GQ).toAlgHom
          ((D tIdx).divPt ℓ + S_inv) = (D tIdx).divPt ℓ := by
        rw [← hσinv_split, ← hact_comp, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one,
          hact_one]
      have h2 : Point.map (W' := E.toAffine)
          (((σ₁ * (g⁻¹ * σ₁⁻¹) : GK K_gauss) : GQ)).toAlgHom ((D tIdx).divPt ℓ) =
          (D tIdx).divPt ℓ + (Ψ_an 0 b_vec).1 := by
        have hrw : (D tIdx).divPt ℓ - (Ψ_an 0 b_vec).1 + S_inv =
            ((D tIdx).divPt ℓ + S_inv) - (Ψ_an 0 b_vec).1 := by abel
        rw [Subgroup.coe_mul, hact_comp, h1, hrw, map_sub, hσ_restore,
          hσ₁_act0 _ (Ψ_an 0 b_vec).2, sub_neg_eq_add]
      have hτ_eq : τ_g = g * (σ₁ * (g⁻¹ * σ₁⁻¹)) := by dsimp [τ_g]; group
      rw [hτ_eq, Subgroup.coe_mul, hact_comp, h2, map_add, hg0,
        (hg_fix_tors 0 (Ψ_an 0 b_vec).2).1, add_assoc]
      congr 1
      have hadd_b : (fun c ↦ (2 : ZMod ℓ) * (b_nat c : ZMod ℓ)) = b_vec + b_vec := by
        ext c; dsimp [b_vec]; ring
      rw [hadd_b, map_add, AddSubgroup.coe_add]
  obtain ⟨hτ_A_rep1, hτ_A_ne, hτ_A_eq⟩ := hcomm_props ab.1.1 hg_A_all
  obtain ⟨hτ_B_rep1, hτ_B_ne, hτ_B_eq⟩ := hcomm_props ab.1.2 hg_B_all
  have hbA : (fun c : Fin 2 ↦ (2 : ZMod ℓ) * ((![1, 0] : Fin 2 → ℕ) c : ZMod ℓ)) =
      ![(2 : ZMod ℓ), 0] := by ext c; fin_cases c <;> simp
  have hbB : (fun c : Fin 2 ↦ (2 : ZMod ℓ) * ((![0, 1] : Fin 2 → ℕ) c : ZMod ℓ)) =
      ![0, (2 : ZMod ℓ)] := by ext c; fin_cases c <;> simp
  rw [hbA] at hτ_A_eq
  rw [hbB] at hτ_B_eq
  exact ⟨g_A, g_B, τ_A, τ_B, γ_ab, rfl, rfl, rfl,
    fun n ↦ ⟨hτ_A_rep1 n, hτ_B_rep1 n⟩, hτ_A_ne, hτ_B_ne, hτ_A_eq, hτ_B_eq⟩

private def stageVecAux {k N : ℕ} (base : Fin (k + 1) → ℝ) (y : Fin N → ℝ) :
    ∀ m : ℕ, Fin (k + 1 + m) → ℝ
  | 0 => base
  | m + 1 =>
      if hm : m < N then
        Fin.cons (y ⟨m, hm⟩) (stageVecAux base y m)
      else
        Fin.cons 0 (stageVecAux base y m)

private def stagePolyAux {R σ : Type*} [CommSemiring R] {k N : ℕ}
    (baseP : Fin (k + 1) → MvPolynomial σ R) (yP : Fin N → MvPolynomial σ R) :
    ∀ m : ℕ, Fin (k + 1 + m) → MvPolynomial σ R
  | 0 => baseP
  | m + 1 =>
      if hm : m < N then
        Fin.cons (yP ⟨m, hm⟩) (stagePolyAux baseP yP m)
      else
        Fin.cons 0 (stagePolyAux baseP yP m)

private def idxBaseAux {k : ℕ} : ∀ (m : ℕ), Fin (k + 1) → Fin (k + 1 + m)
  | 0, i => i
  | m + 1, i => (idxBaseAux m i).succ

private lemma idxBaseAux_val {k : ℕ} (m : ℕ) (i : Fin (k + 1)) :
    (idxBaseAux m i).1 = i.1 + m := by
  induction m with
  | zero => simp [idxBaseAux]
  | succ m ih =>
    change (idxBaseAux m i).1 + 1 = i.1 + (m + 1)
    rw [ih]; omega

private lemma stageVecAux_idxBaseAux {k N : ℕ} (base : Fin (k + 1) → ℝ) (y : Fin N → ℝ)
    (m : ℕ) (i : Fin (k + 1)) :
    stageVecAux base y m (idxBaseAux m i) = base i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [stageVecAux, idxBaseAux]
    split_ifs <;> simpa using ih

private def idxYAux {k N : ℕ} : ∀ (m : ℕ) (j : Fin N), j.1 < m → Fin (k + 1 + m)
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, j, hj =>
      if hjm : j.1 = m then
        0
      else
        (idxYAux m j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm)).succ

private lemma idxYAux_val {k N : ℕ} (m : ℕ) (j : Fin N) (hj : j.1 < m) :
    (idxYAux (k := k) m j hj).1 = m - 1 - j.1 := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    dsimp [idxYAux]
    split_ifs with hjm
    · change 0 = m + 1 - 1 - j.1; omega
    · have hj_lt : j.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm
      change (idxYAux (k := k) m j hj_lt).1 + 1 = m + 1 - 1 - j.1
      rw [ih hj_lt]; omega

private lemma stageVecAux_idxYAux {k N : ℕ} (base : Fin (k + 1) → ℝ) (y : Fin N → ℝ)
    (m : ℕ) (hm_le : m ≤ N) (j : Fin N) (hj : j.1 < m) :
    stageVecAux base y m (idxYAux (k := k) m j hj) = y j := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hm_le
    dsimp [stageVecAux, idxYAux]
    simp only [hm_lt, ↓reduceDIte]
    split_ifs with hjm
    · simp only [Fin.cons_zero]
      exact congrArg y (Fin.ext hjm.symm)
    · simp only [Fin.cons_succ]
      exact ih hm_lt.le (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm)

private theorem algebraicIndependent_sum_elim_of_stageVecAux
    {k N : ℕ} {base : Fin (k + 1) → ℝ} {y : Fin N → ℝ}
    (hAI : AlgebraicIndependent ℚ (stageVecAux base y N)) :
    AlgebraicIndependent ℚ (Sum.elim base y) := by
  let ψ : Fin (k + 1) ⊕ Fin N → Fin (k + 1 + N)
    | .inl i => idxBaseAux N i
    | .inr j => idxYAux (k := k) N j j.2
  have hψ_inj : Function.Injective ψ := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · have hv := congrArg Fin.val h
      rw [idxBaseAux_val, idxBaseAux_val] at hv
      exact congrArg Sum.inl (Fin.ext (by omega))
    · have hv := congrArg Fin.val h
      dsimp [ψ] at hv
      rw [idxBaseAux_val, idxYAux_val] at hv
      have hj₂ : j₂.1 < N := j₂.2
      omega
    · have hv := congrArg Fin.val h
      dsimp [ψ] at hv
      rw [idxYAux_val, idxBaseAux_val] at hv
      have hj₁ : j₁.1 < N := j₁.2
      omega
    · have hv := congrArg Fin.val h
      dsimp [ψ] at hv
      rw [idxYAux_val, idxYAux_val] at hv
      have hj₁ : j₁.1 < N := j₁.2
      have hj₂ : j₂.1 < N := j₂.2
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hcomp : stageVecAux base y N ∘ ψ = Sum.elim base y := by
    ext idx
    cases idx with
    | inl i => exact stageVecAux_idxBaseAux base y N i
    | inr j => exact stageVecAux_idxYAux base y N le_rfl j j.2
  rw [← hcomp]
  exact hAI.comp ψ hψ_inj

set_option maxHeartbeats 400000 in
/-- **Full Upper-Triangular Height-Matrix Adjoining Over Short Integral Rational Models**:
For any integral short Weierstrass curve `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)`
(`4 A³ + 27 B² ≠ 0`), any real Tate uniformization `(τ, q_r, ω₁)`, any `ℤ`-linearly independent
`r`-tuple `P : Fin r → E.toAffine.Point` (`0 < r`), and any `ℚ`-algebraically independent period
base `base : Fin (k + 1) → ℝ` with `base 0 = (c₀ : ℝ) * ω₁` (`c₀ : ℚ`, `c₀ ≠ 0`) represented by
`basePoly : Fin (k + 1) → MvPolynomial (Fin 3) K_gauss` on `![ω₁, ω₁ τ, 2πi]`, the combined family
`Sum.elim base (fun ij : UpperTriIdx r ↦ bsdHeightMatrix E P ij.1.1 ij.1.2)` is algebraically
independent over `ℚ`. -/
theorem algebraicIndependent_shortIntegral_periods_and_heightMatrix
    (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hΔ_ne0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {τ : UpperHalfPlane} {q_r ω₁ : ℝ}
    (hq0 : 0 < |q_r|) (hq1 : |q_r| < 1) (hω₁ : 0 < ω₁)
    (hq_eq : cexp (2 * Real.pi * I * (τ : ℂ)) = (q_r : ℂ))
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hP : LinearIndependent ℤ P)
    {k : ℕ} (base : Fin (k + 1) → ℝ)
    (hbase_AI : AlgebraicIndependent ℚ base)
    {c₀ : ℚ} (hc₀_ne : c₀ ≠ 0)
    (hbase0 : base 0 = (c₀ : ℝ) * ω₁)
    (basePoly : Fin (k + 1) → MvPolynomial (Fin 3) K_gauss)
    (hbasePoly_eval : ∀ j : Fin (k + 1),
      MvPolynomial.aeval ![(ω₁ : ℂ), (ω₁ : ℂ) * (τ : ℂ), 2 * Real.pi * I] (basePoly j) =
        (base j : ℂ)) :
    AlgebraicIndependent ℚ
      (Sum.elim base
        (fun ij : UpperTriIdx r ↦
          bsdHeightMatrix (shortWeierstrassCurve (A : ℚ) (B : ℚ)) P ij.1.1 ij.1.2)) := by
  classical
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let singleZ (idx : Fin r) (v : ℤ) : Fin r → ℤ := Pi.single idx v
  have hP_inf : ∀ i : Fin r, ¬ IsOfFinAddOrder (P i) := by
    intro i hfin
    obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    have hsum : ∑ j : Fin r, singleZ i (m : ℤ) j • P j = 0 := by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [singleZ, Pi.single_eq_of_ne hji])
        (fun hnot ↦ (hnot (Finset.mem_univ i)).elim)]
      simpa [singleZ, natCast_zsmul] using hm0
    have hi0 := Fintype.linearIndependent_iff.mp hP (singleZ i (m : ℤ)) hsum i
    simp [singleZ] at hi0; omega
  obtain ⟨M, hM_ge1, hM_bad1, hM_bad2⟩ :=
    exists_common_shortDen_clearing_multiple_all A B hΔ_ne0 hP_inf
  let PairIdx := {ij : Fin r × Fin r // ij.1 < ij.2}
  let Idx := Fin r ⊕ PairIdx
  let halfPt : Idx → E.toAffine.Point
    | .inl i => M • P i
    | .inr ij => M • P ij.1.1 + M • P ij.1.2
  let ptOf (s : Idx) : E.toAffine.Point := (2 : ℕ) • halfPt s
  let Q : Fin r → E.toAffine.Point := fun i ↦ ptOf (.inl i)
  have hQ_eq_nsmul : ∀ i : Fin r, Q i = (2 * M) • P i :=
    fun i ↦ (mul_nsmul' (P i) 2 M).symm
  have h2M_ne0 : ((2 * M : ℕ) : ℤ) ≠ 0 := by omega
  have hQ_indep : LinearIndependent ℤ Q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : ∑ j : Fin r, (c j * ((2 * M : ℕ) : ℤ)) • P j = 0 := by
      have heq : (∑ j : Fin r, (c j * ((2 * M : ℕ) : ℤ)) • P j) =
          ∑ j : Fin r, c j • Q j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hQ_eq_nsmul j, ← natCast_zsmul, smul_smul]
      exact heq.trans hc
    have hci := Fintype.linearIndependent_iff.mp hP (fun j ↦ c j * ((2 * M : ℕ) : ℤ)) hsum i
    exact (mul_eq_zero.mp hci).resolve_right h2M_ne0
  have hpt_inf : ∀ s : Idx, ¬ IsOfFinAddOrder (ptOf s) := by
    rintro (i | ij) hfin
    · obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
      have hsum : ∑ j : Fin r, singleZ i (m : ℤ) j • Q j = 0 := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [singleZ, Pi.single_eq_of_ne hji])
          (fun hnot ↦ (hnot (Finset.mem_univ i)).elim)]
        simpa [singleZ, natCast_zsmul] using hm0
      have hi0 := Fintype.linearIndependent_iff.mp hQ_indep (singleZ i (m : ℤ)) hsum i
      simp [singleZ] at hi0; omega
    · obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
      have hpt_add : ptOf (.inr ij) = Q ij.1.1 + Q ij.1.2 := nsmul_add _ _ 2
      rw [hpt_add, nsmul_add] at hm0
      let c : Fin r → ℤ := singleZ ij.1.1 (m : ℤ) + singleZ ij.1.2 (m : ℤ)
      have hsum : ∑ j : Fin r, c j • Q j = 0 := by
        have hsplit : (∑ j : Fin r, c j • Q j) =
            (∑ j : Fin r, singleZ ij.1.1 (m : ℤ) j • Q j) +
              (∑ j : Fin r, singleZ ij.1.2 (m : ℤ) j • Q j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦
            add_smul (singleZ ij.1.1 (m : ℤ) j) (singleZ ij.1.2 (m : ℤ) j) (Q j)
        rw [hsplit,
          Finset.sum_eq_single ij.1.1 (fun j _ hji ↦ by simp [singleZ, Pi.single_eq_of_ne hji])
            (fun hnot ↦ (hnot (Finset.mem_univ _)).elim),
          Finset.sum_eq_single ij.1.2 (fun j _ hji ↦ by simp [singleZ, Pi.single_eq_of_ne hji])
            (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
        simpa [singleZ, natCast_zsmul] using hm0
      have hi0 := Fintype.linearIndependent_iff.mp hQ_indep c hsum ij.1.1
      have hne : ij.1.1 ≠ ij.1.2 := ij.2.ne
      dsimp [c, singleZ] at hi0
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero] at hi0
      omega
  have hpt_bad : ∀ (s : Idx) (q' : ℕ), q'.Prime →
      (q' : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) → q' ∣ shortDen A B ((2 : ℕ) • halfPt s) := by
    intro s q' hq' hdvd
    have hpt_ne0 : (2 : ℕ) • halfPt s ≠ 0 := fun h0 ↦
      hpt_inf s (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, by simpa using h0⟩)
    cases s with
    | inl i => exact (hM_bad1 i q' hq' hdvd).resolve_left hpt_ne0
    | inr ij => exact (hM_bad2 ij.1.1 ij.1.2 q' hq' hdvd).resolve_left hpt_ne0
  let D_all (s : Idx) : AnalyticPointData A B hω₁ τ hA_τ hB_τ (ptOf s) :=
    (exists_analyticPointData_of_two_nsmul hq0 hq1 hq_eq hω₁ hA_τ hB_τ
      (hpt_inf s) (hpt_bad s)).some
  let EF_all (s : Idx) : EllipticPeriodFrame (D_all s) :=
    (D_all s).exists_periodFrame.some
  let V_gm (s : Idx) : Drive.Vertex K_gauss (Word Unit 1) :=
    (exists_gm_log_vertex_trivial_on_double_commutator
      (D_all s).r_S (D_all s).hr_S_pos).choose
  have hV_gm_spec : ∀ s : Idx,
      (V_gm s).Ready False ∧
      Continuous (V_gm s).gal ∧
      (V_gm s).P.val GM.letter GM.empty = (Real.log ((D_all s).r_S : ℝ) : ℂ) ∧
      ∀ {g₁ g₀ σ₁ τ₁ τ₀ γ_heis : GK K_gauss},
        τ₁ = g₁ * σ₁ * g₁⁻¹ * σ₁⁻¹ →
        τ₀ = g₀ * σ₁ * g₀⁻¹ * σ₁⁻¹ →
        γ_heis = τ₁ * τ₀ * τ₁⁻¹ * τ₀⁻¹ →
        ∀ m : ℕ, (V_gm s).gal (γ_heis ^ m) = 1 :=
    fun s ↦ (exists_gm_log_vertex_trivial_on_double_commutator
      (D_all s).r_S (D_all s).hr_S_pos).choose_spec
  let i₀ : Fin r := ⟨0, hr⟩
  obtain ⟨ℓ, hℓ_fact, hℓ_ne, hℓ_ge5, σ₁, hσ₁_0, hsurj⟩ :=
    exists_universal_bashmakov_sah_supply hΔ_ne0 hω₁ τ hA_τ hB_τ
      hr hQ_indep (fun i ↦ D_all (.inl i))
  let Ψ_an := analyticTorsionEquiv (D_all (.inl i₀)) ℓ
  have hΨ_hom0 : ∀ n : ℕ, (Ψ_an n).toAddMonoidHom = (D_all (.inl i₀)).torsionHom (ellLvl ℓ n) :=
    fun _ ↦ rfl
  have hΨ_hom_s : ∀ (s : Idx) (n : ℕ),
      (Ψ_an n).toAddMonoidHom = (D_all s).torsionHom (ellLvl ℓ n) :=
    fun s n ↦ (hΨ_hom0 n).trans ((D_all (.inl i₀)).torsionHom_eq (D_all s) (ellLvl ℓ n))
  have hadd_tors : ∀ (ij : PairIdx) (n : ℕ),
      (D_all (.inr ij)).divPt (ellLvl ℓ n) -
        ((D_all (.inl ij.1.1)).divPt (ellLvl ℓ n) +
          (D_all (.inl ij.1.2)).divPt (ellLvl ℓ n)) ∈
      torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
    intro ij n
    let M_n := ellLvl ℓ n
    change M_n • ((D_all (.inr ij)).divPt M_n -
      ((D_all (.inl ij.1.1)).divPt M_n + (D_all (.inl ij.1.2)).divPt M_n)) = 0
    have hpt_map : toBaseChangePoint E qbar (ptOf (.inr ij)) =
        toBaseChangePoint E qbar (ptOf (.inl ij.1.1)) +
          toBaseChangePoint E qbar (ptOf (.inl ij.1.2)) := by
      dsimp only [ptOf]; rw [nsmul_add, map_add]
    have hsplit : (D_all (.inr ij)).divPt M_n =
        ((D_all (.inr ij)).divPt M_n -
          ((D_all (.inl ij.1.1)).divPt M_n + (D_all (.inl ij.1.2)).divPt M_n)) +
        ((D_all (.inl ij.1.1)).divPt M_n + (D_all (.inl ij.1.2)).divPt M_n) := by abel
    have hmul := congrArg (fun X ↦ M_n • X) hsplit
    rw [nsmul_add, nsmul_add, (D_all (.inr ij)).nsmul_divPt,
      (D_all (.inl ij.1.1)).nsmul_divPt, (D_all (.inl ij.1.2)).nsmul_divPt,
      hpt_map] at hmul
    exact add_right_cancel (hmul.symm.trans (zero_add _).symm)
  have hkum_fix : ∀ (τ_g : GK K_gauss) (tIdx : Fin r),
      (∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1) →
      (∀ (n : ℕ) (i : Fin r), i ≠ tIdx →
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D_all (.inl i)).divPt (ellLvl ℓ n)) =
          (D_all (.inl i)).divPt (ellLvl ℓ n)) →
      ∀ (i : Fin r), i ≠ tIdx →
        (EF_all (.inl i)).GHom ℓ τ_g 0 3 = 0 ∧ (EF_all (.inl i)).GHom ℓ τ_g 1 3 = 0 := by
    intro τ_g tIdx hfix_g hfix_div i hi
    have hmod : ∀ n : ℕ,
        toZModEllLvl ℓ n ((EF_all (.inl i)).GHom ℓ τ_g 0 3) = 0 ∧
          toZModEllLvl ℓ n ((EF_all (.inl i)).GHom ℓ τ_g 1 3) = 0 := by
      intro n
      have h0 : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
          ((D_all (.inl i)).divPt (ellLvl ℓ n)) =
          (D_all (.inl i)).divPt (ellLvl ℓ n) + (Ψ_an n 0).1 := by
        rw [map_zero, AddSubgroup.coe_zero, add_zero]; exact hfix_div n i hi
      exact ((EF_all (.inl i)).GHom_eq_heisenberg4_of_fix_torsion
        ℓ Ψ_an (hΨ_hom_s (.inl i)) τ_g hfix_g).2 n 0 h0
    exact ⟨padicInt_ext_of_toZModEllLvl fun n ↦ by simpa using (hmod n).1,
      padicInt_ext_of_toZModEllLvl fun n ↦ by simpa using (hmod n).2⟩
  have hkum_pair : ∀ (τ_g : GK K_gauss),
      (∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1) →
      ∀ (ij : PairIdx),
        (EF_all (.inr ij)).GHom ℓ τ_g 0 3 =
          (EF_all (.inl ij.1.1)).GHom ℓ τ_g 0 3 + (EF_all (.inl ij.1.2)).GHom ℓ τ_g 0 3 ∧
        (EF_all (.inr ij)).GHom ℓ τ_g 1 3 =
          (EF_all (.inl ij.1.1)).GHom ℓ τ_g 1 3 + (EF_all (.inl ij.1.2)).GHom ℓ τ_g 1 3 := by
    intro τ_g hfix_g ij
    have hfix_pt : ∀ (n : ℕ) (T : (Affine.baseChange E.toAffine qbar).Point),
        T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) →
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom T = T := by
      intro n T hT
      obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
      rw [← hv1]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an n) (τ_g : GQ) v v).mp
      rw [hfix_g n, Units.val_one, Matrix.one_mulVec]
    have hex_u : ∀ (s : Idx) (n : ℕ), ∃ u_n : Fin 2 → ZMod (ellLvl ℓ n),
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D_all s).divPt (ellLvl ℓ n)) =
          (D_all s).divPt (ellLvl ℓ n) + (Ψ_an n u_n).1 := by
      intro s n
      let T_n := Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
        ((D_all s).divPt (ellLvl ℓ n)) - (D_all s).divPt (ellLvl ℓ n)
      have hTn : T_n ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
        change (ellLvl ℓ n) • T_n = 0
        have h1 : (ellLvl ℓ n) • Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
            ((D_all s).divPt (ellLvl ℓ n)) = (ellLvl ℓ n) • (D_all s).divPt (ellLvl ℓ n) := by
          rw [← map_nsmul, (D_all s).nsmul_divPt,
            point_map_toBaseChangePoint E (τ_g : GQ).toAlgHom (ptOf s)]
        have hsp : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
            ((D_all s).divPt (ellLvl ℓ n)) = T_n + (D_all s).divPt (ellLvl ℓ n) := by
          dsimp [T_n]; abel
        have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsp
        rw [nsmul_add, h1] at h2
        exact add_right_cancel (h2.symm.trans (zero_add _).symm)
      refine ⟨(Ψ_an n).symm ⟨T_n, hTn⟩, ?_⟩
      have hΨu : (Ψ_an n ((Ψ_an n).symm ⟨T_n, hTn⟩)).1 = T_n :=
        congrArg Subtype.val ((Ψ_an n).apply_symm_apply ⟨T_n, hTn⟩)
      rw [hΨu]; dsimp [T_n]; abel
    have hmod : ∀ n : ℕ,
        toZModEllLvl ℓ n ((EF_all (.inr ij)).GHom ℓ τ_g 0 3) =
          toZModEllLvl ℓ n ((EF_all (.inl ij.1.1)).GHom ℓ τ_g 0 3 +
            (EF_all (.inl ij.1.2)).GHom ℓ τ_g 0 3) ∧
        toZModEllLvl ℓ n ((EF_all (.inr ij)).GHom ℓ τ_g 1 3) =
          toZModEllLvl ℓ n ((EF_all (.inl ij.1.1)).GHom ℓ τ_g 1 3 +
            (EF_all (.inl ij.1.2)).GHom ℓ τ_g 1 3) := by
      intro n
      obtain ⟨u₁_n, hu₁_n⟩ := hex_u (.inl ij.1.1) n
      obtain ⟨u₂_n, hu₂_n⟩ := hex_u (.inl ij.1.2) n
      have h1 := ((EF_all (.inl ij.1.1)).GHom_eq_heisenberg4_of_fix_torsion
        ℓ Ψ_an (hΨ_hom_s (.inl ij.1.1)) τ_g hfix_g).2 n u₁_n hu₁_n
      have h2 := ((EF_all (.inl ij.1.2)).GHom_eq_heisenberg4_of_fix_torsion
        ℓ Ψ_an (hΨ_hom_s (.inl ij.1.2)) τ_g hfix_g).2 n u₂_n hu₂_n
      set T_add := (D_all (.inr ij)).divPt (ellLvl ℓ n) -
        ((D_all (.inl ij.1.1)).divPt (ellLvl ℓ n) + (D_all (.inl ij.1.2)).divPt (ellLvl ℓ n))
      have hT_fix : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom T_add = T_add :=
        hfix_pt n T_add (hadd_tors ij n)
      have hdecomp : (D_all (.inr ij)).divPt (ellLvl ℓ n) =
          (D_all (.inl ij.1.1)).divPt (ellLvl ℓ n) +
            (D_all (.inl ij.1.2)).divPt (ellLvl ℓ n) + T_add := by
        dsimp [T_add]; abel
      have hu12 : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
          ((D_all (.inr ij)).divPt (ellLvl ℓ n)) =
          (D_all (.inr ij)).divPt (ellLvl ℓ n) + (Ψ_an n (u₁_n + u₂_n)).1 := by
        conv_lhs => rw [hdecomp]
        rw [map_add, map_add, hu₁_n, hu₂_n, hT_fix, map_add (Ψ_an n), AddSubgroup.coe_add, hdecomp]
        abel
      have h12 := ((EF_all (.inr ij)).GHom_eq_heisenberg4_of_fix_torsion
        ℓ Ψ_an (hΨ_hom_s (.inr ij)) τ_g hfix_g).2 n (u₁_n + u₂_n) hu12
      rw [map_add, map_add, h1.1, h1.2, h2.1, h2.2]
      exact h12
    exact ⟨padicInt_ext_of_toZModEllLvl fun n ↦ (hmod n).1,
      padicInt_ext_of_toZModEllLvl fun n ↦ (hmod n).2⟩
  -- Build combined `Drive.Vertex.sigma V_comp`:
  let Comp := Idx ⊕ Idx
  let δ : Comp → Type
    | .inl s => Word (EF_all s).α 1
    | .inr _ => Word Unit 1
  let _ : ∀ c : Comp, Fintype (δ c) := fun c ↦ by cases c <;> dsimp [δ] <;> infer_instance
  let _ : ∀ c : Comp, DecidableEq (δ c) := fun c ↦ by cases c <;> dsimp [δ] <;> infer_instance
  let V_comp : ∀ c : Comp, Drive.Vertex K_gauss (δ c)
    | .inl s => (EF_all s).frame.vertex 1
    | .inr s => V_gm s
  let ι_tot := Σ c : Comp, δ c
  let V_tot : Drive.Vertex K_gauss ι_tot := Drive.Vertex.sigma V_comp
  have hV_tot_ready : V_tot.Ready False :=
    Drive.Vertex.Ready.sigma fun c ↦ by
      cases c with
      | inl s => exact (EF_all s).ready_qual
      | inr s => exact (hV_gm_spec s).1
  have hV_tot_cont : Continuous V_tot.gal :=
    Drive.Vertex.continuous_gal_sigma fun c ↦ by
      cases c with
      | inl s => exact (EF_all s).continuous_gal
      | inr s => exact (hV_gm_spec s).2.1
  let e_ℓ := stdEmbInt ℓ
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ_fact.out⟩
  let φ_ℓ : ZHat →+* ℂ := e_ℓ.comp (ZHat.proj p_ℓ)
  let evalP : ι_tot × ι_tot → ℂ := fun ij ↦ V_tot.P.val ij.1 ij.2
  let evalGalGen (σ : GK K_gauss) : ι_tot × ι_tot → ℂ := fun ij ↦
    (V_tot.P * GeneralLinearGroup.map φ_ℓ (V_tot.gal σ)).val ij.1 ij.2
  let liftComp (c : Comp) (f : MvPolynomial (δ c × δ c) K_gauss) :
      MvPolynomial (ι_tot × ι_tot) K_gauss :=
    MvPolynomial.rename (fun uv : δ c × δ c ↦ ((⟨c, uv.1⟩ : ι_tot), (⟨c, uv.2⟩ : ι_tot))) f
  have haeval_lift_P : ∀ (c : Comp) (f : MvPolynomial (δ c × δ c) K_gauss),
      aeval evalP (liftComp c f) = aeval (fun uv : δ c × δ c ↦ (V_comp c).P.val uv.1 uv.2) f := by
    intro c f
    rw [aeval_rename_comp_pair]
    refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun uv ↦ ?_)) f
    simp only [aeval_X, Function.comp_apply]
    change (Drive.Vertex.sigma V_comp).P.val ⟨c, uv.1⟩ ⟨c, uv.2⟩ = _
    rw [Drive.Vertex.sigma_P, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]
  have haeval_lift_galGen : ∀ (σ : GK K_gauss) (c : Comp) (f : MvPolynomial (δ c × δ c) K_gauss),
      aeval (evalGalGen σ) (liftComp c f) =
        aeval (fun uv : δ c × δ c ↦
          ((V_comp c).P * GeneralLinearGroup.map φ_ℓ ((V_comp c).gal σ)).val
            uv.1 uv.2) f := by
    intro σ c f
    rw [aeval_rename_comp_pair]
    refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun uv ↦ ?_)) f
    simp only [aeval_X, Function.comp_apply]
    change ((Drive.Vertex.sigma V_comp).P *
      GeneralLinearGroup.map φ_ℓ ((Drive.Vertex.sigma V_comp).gal σ)).val
      ⟨c, uv.1⟩ ⟨c, uv.2⟩ = _
    rw [Drive.Vertex.sigma_P, Drive.Vertex.sigma_gal, Groups.map_glBlock,
      ← map_mul Groups.glBlock, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]; rfl
  let Y_ell (s : Idx) (a b : Fin 4) : MvPolynomial (ι_tot × ι_tot) K_gauss :=
    liftComp (.inl s) ((EF_all s).YPoly a b)
  let L_log (s : Idx) : MvPolynomial (ι_tot × ι_tot) K_gauss :=
    liftComp (.inr s) (MvPolynomial.X (GM.letter, GM.empty))
  have hY_P : ∀ (s : Idx) (a b : Fin 4), aeval evalP (Y_ell s a b) = (D_all s).periodMat a b :=
    fun s a b ↦ (haeval_lift_P (.inl s) ((EF_all s).YPoly a b)).trans ((EF_all s).aeval_YPoly_P a b)
  have hL_P : ∀ s : Idx, aeval evalP (L_log s) = (Real.log ((D_all s).r_S : ℝ) : ℂ) := by
    intro s
    rw [haeval_lift_P (.inr s) (MvPolynomial.X (GM.letter, GM.empty)), MvPolynomial.aeval_X]
    exact (hV_gm_spec s).2.2.1
  let HPoly (s : Idx) : MvPolynomial (ι_tot × ι_tot) K_gauss :=
    MvPolynomial.C (2 : K_gauss) * Y_ell s 0 0 * Y_ell s 2 3 +
      MvPolynomial.C (4 : K_gauss) * Y_ell s 0 0 * Y_ell s 1 3 * Y_ell s 0 3 -
      MvPolynomial.C (4 : K_gauss) * Y_ell s 1 0 * Y_ell s 0 3 * Y_ell s 0 3 +
      MvPolynomial.C (4 * (D_all s).lam_S : K_gauss) * Y_ell s 0 0 * Y_ell s 0 3 +
      MvPolynomial.C (2 : K_gauss) * Y_ell s 0 0 * L_log s -
      MvPolynomial.C ((D_all s).k_S : K_gauss) * Y_ell s 0 0 * Y_ell s 2 2
  have hH_P : ∀ s : Idx,
      aeval evalP (HPoly s) = 8 * (ω₁ : ℂ) * (neronTateHeight E (ptOf s) : ℂ) := by
    intro s
    dsimp [HPoly]
    simp only [map_sub, map_add, map_mul, MvPolynomial.aeval_C, map_ofNat, map_ratCast,
      map_intCast, hY_P, hL_P]
    simp only [AnalyticPointData.periodMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [(D_all s).hheight]
    ring
  let M_poly : Matrix (Fin r) (Fin r) (MvPolynomial (ι_tot × ι_tot) K_gauss) :=
    Matrix.of fun i j ↦
      if hlt : i < j then
        HPoly (.inr ⟨(i, j), hlt⟩) - HPoly (.inl i) - HPoly (.inl j)
      else if hgt : j < i then
        HPoly (.inr ⟨(j, i), hgt⟩) - HPoly (.inl j) - HPoly (.inl i)
      else
        MvPolynomial.C (2 : K_gauss) * HPoly (.inl i)
  have hM_P_entry : ∀ i j : Fin r,
      aeval evalP (M_poly i j) = (8 * (ω₁ : ℂ)) * (bsdHeightMatrix E Q i j : ℂ) := by
    intro i j
    dsimp -zeta only [M_poly]
    rw [Matrix.of_apply]
    change aeval evalP
        (if hlt : i < j then
          HPoly (.inr ⟨(i, j), hlt⟩) - HPoly (.inl i) - HPoly (.inl j)
        else if hgt : j < i then
          HPoly (.inr ⟨(j, i), hgt⟩) - HPoly (.inl j) - HPoly (.inl i)
        else
          MvPolynomial.C (2 : K_gauss) * HPoly (.inl i)) =
      (8 * (ω₁ : ℂ)) * (neronTatePairing E (Q i) (Q j) : ℂ)
    split_ifs with hlt hgt
    · rw [map_sub, map_sub, hH_P (.inr ⟨(i, j), hlt⟩), hH_P (.inl i), hH_P (.inl j)]
      have hpt : ptOf (.inr ⟨(i, j), hlt⟩) = Q i + Q j := nsmul_add _ _ 2
      rw [hpt]; unfold neronTatePairing; push_cast; ring
    · rw [map_sub, map_sub, hH_P (.inr ⟨(j, i), hgt⟩), hH_P (.inl j), hH_P (.inl i)]
      have hpt : ptOf (.inr ⟨(j, i), hgt⟩) = Q j + Q i := nsmul_add _ _ 2
      rw [hpt, neronTatePairing_comm E (Q i) (Q j)]; unfold neronTatePairing; push_cast; ring
    · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hij
      rw [map_mul, MvPolynomial.aeval_C, map_ofNat, hH_P (.inl i), neronTatePairing_self]
      push_cast; ring
  -- Lift `basePoly` onto `(Y_ell (.inl i₀) 0 0, Y_ell (.inl i₀) 0 1, Y_ell (.inl i₀) 2 2)`:
  let Base_lift (j : Fin (k + 1)) : MvPolynomial (ι_tot × ι_tot) K_gauss :=
    MvPolynomial.aeval ![Y_ell (.inl i₀) 0 0, Y_ell (.inl i₀) 0 1, Y_ell (.inl i₀) 2 2]
      (basePoly j)
  have hBase_eval_comp : ∀ (j : Fin (k + 1)) (ev : ι_tot × ι_tot → ℂ),
      aeval ev (Base_lift j) =
        MvPolynomial.aeval
          ![aeval ev (Y_ell (.inl i₀) 0 0),
            aeval ev (Y_ell (.inl i₀) 0 1),
            aeval ev (Y_ell (.inl i₀) 2 2)] (basePoly j) := by
    intro j ev
    have hc : (MvPolynomial.aeval ev).comp
        (MvPolynomial.aeval ![Y_ell (.inl i₀) 0 0, Y_ell (.inl i₀) 0 1, Y_ell (.inl i₀) 2 2]) =
        MvPolynomial.aeval
          ![aeval ev (Y_ell (.inl i₀) 0 0),
            aeval ev (Y_ell (.inl i₀) 0 1),
            aeval ev (Y_ell (.inl i₀) 2 2)] := by
      apply MvPolynomial.algHom_ext
      intro t; fin_cases t <;> simp
    exact DFunLike.congr_fun hc (basePoly j)
  have hper00 : (D_all (.inl i₀)).periodMat 0 0 = (ω₁ : ℂ) := (D_all (.inl i₀)).hγ₁_inv
  have hper01 : (D_all (.inl i₀)).periodMat 0 1 = (ω₁ : ℂ) * (τ : ℂ) := (D_all (.inl i₀)).hγ₂_inv
  have hper22 : (D_all (.inl i₀)).periodMat 2 2 = 2 * Real.pi * I := by
    simp [AnalyticPointData.periodMat]
  have hBase_P : ∀ j : Fin (k + 1), aeval evalP (Base_lift j) = (base j : ℂ) := by
    intro j
    rw [hBase_eval_comp j evalP, hY_P (.inl i₀) 0 0, hY_P (.inl i₀) 0 1, hY_P (.inl i₀) 2 2,
      hper00, hper01, hper22]
    exact hbasePoly_eval j
  -- Enumerate `UpperTriIdx r` and run the pairwise Heisenberg isolation step for any `ab`:
  let N := Fintype.card (UpperTriIdx r)
  let e_tri : Fin N ≃ UpperTriIdx r := (Fintype.equivFin (UpperTriIdx r)).symm
  let y_scaled (idx : Fin N) : ℝ :=
    (8 * ω₁) * bsdHeightMatrix E Q (e_tri idx).1.1 (e_tri idx).1.2
  let y_poly (idx : Fin N) : MvPolynomial (ι_tot × ι_tot) K_gauss :=
    M_poly (e_tri idx).1.1 (e_tri idx).1.2
  have hy_poly_P : ∀ idx : Fin N, aeval evalP (y_poly idx) = (y_scaled idx : ℂ) := by
    intro idx
    dsimp [y_poly, y_scaled]
    rw [hM_P_entry]
    push_cast; ring
  have hpair_step : ∀ ab : UpperTriIdx r,
      ∃ (γ_ab : GK K_gauss) (κ_ab : ℂ),
        κ_ab ≠ 0 ∧
        (∀ (n : ℕ) (j : Fin (k + 1)),
          aeval (evalGalGen (γ_ab ^ n)) (Base_lift j) = (base j : ℂ)) ∧
        (∀ (n : ℕ) (pq : UpperTriIdx r), pq ≠ ab →
          aeval (evalGalGen (γ_ab ^ n)) (M_poly pq.1.1 pq.1.2) =
            aeval evalP (M_poly pq.1.1 pq.1.2)) ∧
        (∀ n : ℕ,
          aeval (evalGalGen (γ_ab ^ n)) (M_poly ab.1.1 ab.1.2) =
            aeval evalP (M_poly ab.1.1 ab.1.2) + (n : ℂ) * κ_ab) := by
    intro ab
    obtain ⟨g_A, g_B, τ_A, τ_B, γ_ab, hτ_A, hτ_B, hγ_ab, hfix_AB,
        hfix_A_ne, hfix_B_ne, hshift_A, hshift_B⟩ :=
      exists_pairwise_heisenberg_commutator hr (fun i ↦ D_all (.inl i)) σ₁ hσ₁_0 hsurj ab
    let u0 (s : Idx) : ℤ_[ℓ] := (EF_all s).GHom ℓ τ_A 0 3
    let u1 (s : Idx) : ℤ_[ℓ] := (EF_all s).GHom ℓ τ_A 1 3
    let v0 (s : Idx) : ℤ_[ℓ] := (EF_all s).GHom ℓ τ_B 0 3
    let v1 (s : Idx) : ℤ_[ℓ] := (EF_all s).GHom ℓ τ_B 1 3
    let Δ_ab (s : Idx) : ℤ_[ℓ] := u0 s * v1 s - u1 s * v0 s
    have hu_ne : ∀ i : Fin r, i ≠ ab.1.1 → u0 (.inl i) = 0 ∧ u1 (.inl i) = 0 :=
      hkum_fix τ_A ab.1.1 (fun n ↦ (hfix_AB n).1) hfix_A_ne
    have hv_ne : ∀ i : Fin r, i ≠ ab.1.2 → v0 (.inl i) = 0 ∧ v1 (.inl i) = 0 :=
      hkum_fix τ_B ab.1.2 (fun n ↦ (hfix_AB n).2) hfix_B_ne
    have hu_pair : ∀ ij : PairIdx,
        u0 (.inr ij) = u0 (.inl ij.1.1) + u0 (.inl ij.1.2) ∧
        u1 (.inr ij) = u1 (.inl ij.1.1) + u1 (.inl ij.1.2) :=
      hkum_pair τ_A (fun n ↦ (hfix_AB n).1)
    have hv_pair : ∀ ij : PairIdx,
        v0 (.inr ij) = v0 (.inl ij.1.1) + v0 (.inl ij.1.2) ∧
        v1 (.inr ij) = v1 (.inl ij.1.1) + v1 (.inl ij.1.2) :=
      hkum_pair τ_B (fun n ↦ (hfix_AB n).2)
    have hu_modA : toZModEllLvl ℓ 0 (u0 (.inl ab.1.1)) = 2 ∧
        toZModEllLvl ℓ 0 (u1 (.inl ab.1.1)) = 0 := by
      have h1 := ((EF_all (.inl ab.1.1)).GHom_eq_heisenberg4_of_fix_torsion
        ℓ Ψ_an (hΨ_hom_s (.inl ab.1.1)) τ_A (fun n ↦ (hfix_AB n).1)).2 0 ![(2 : ZMod ℓ), 0] hshift_A
      exact ⟨by simpa [u0] using h1.1, by simpa [u1] using h1.2⟩
    have hv_modB : toZModEllLvl ℓ 0 (v0 (.inl ab.1.2)) = 0 ∧
        toZModEllLvl ℓ 0 (v1 (.inl ab.1.2)) = 2 := by
      have h1 := ((EF_all (.inl ab.1.2)).GHom_eq_heisenberg4_of_fix_torsion
        ℓ Ψ_an (hΨ_hom_s (.inl ab.1.2)) τ_B (fun n ↦ (hfix_AB n).2)).2 0 ![0, (2 : ZMod ℓ)] hshift_B
      exact ⟨by simpa [v0] using h1.1, by simpa [v1] using h1.2⟩
    have hY_gal_ab : ∀ (n : ℕ) (s : Idx) (a' b' : Fin 4),
        aeval (evalGalGen (γ_ab ^ n)) (Y_ell s a' b') =
          (D_all s).periodMat a' b' +
            if a' = 2 ∧ b' = 3 then
              (2 * Real.pi * I) * e_ℓ (4 * (n : ℤ_[ℓ]) * Δ_ab s)
            else 0 := by
      intro n s a' b'
      rw [haeval_lift_galGen (γ_ab ^ n) (.inl s) ((EF_all s).YPoly a' b')]
      change aeval (fun uv ↦ (((EF_all s).frame.vertex 1).P *
          GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
            (((EF_all s).frame.vertex 1).gal (γ_ab ^ n))).val uv.1 uv.2)
        ((EF_all s).YPoly a' b') = _
      rw [(EF_all s).aeval_YPoly_gal ℓ (γ_ab ^ n) a' b']
      have hpow := (EF_all s).GHom_heisenberg_pow ℓ Ψ_an (hΨ_hom_s s) hγ_ab
        (fun m ↦ (hfix_AB m).1) (fun m ↦ (hfix_AB m).2) n
      change (EF_all s).GHom ℓ (γ_ab ^ n) = heisenberg4 0 0 (4 * (n : ℤ_[ℓ]) * Δ_ab s) at hpow
      rw [hpow, map_heisenberg4_center_pair, periodMat_mul_heisenberg4_center_pair]
    have hL_gal_ab : ∀ (n : ℕ) (s : Idx),
        aeval (evalGalGen (γ_ab ^ n)) (L_log s) = (Real.log ((D_all s).r_S : ℝ) : ℂ) := by
      intro n s
      rw [haeval_lift_galGen (γ_ab ^ n) (.inr s) (MvPolynomial.X (GM.letter, GM.empty)),
        MvPolynomial.aeval_X]
      change ((V_gm s).P * GeneralLinearGroup.map φ_ℓ ((V_gm s).gal (γ_ab ^ n))).val
        GM.letter GM.empty = _
      rw [(hV_gm_spec s).2.2.2 hτ_A hτ_B hγ_ab n, map_one, mul_one]
      exact (hV_gm_spec s).2.2.1
    have hH_gal_ab : ∀ (n : ℕ) (s : Idx),
        aeval (evalGalGen (γ_ab ^ n)) (HPoly s) =
          aeval evalP (HPoly s) +
            (n : ℂ) * (8 * (ω₁ : ℂ) * (2 * Real.pi * I) * e_ℓ (Δ_ab s)) := by
      intro n s
      have hdiff : aeval (evalGalGen (γ_ab ^ n)) (HPoly s) - aeval evalP (HPoly s) =
          2 * (D_all s).periodMat 0 0 * ((2 * Real.pi * I) * e_ℓ (4 * (n : ℤ_[ℓ]) * Δ_ab s)) := by
        dsimp [HPoly]
        simp only [map_sub, map_add, map_mul, MvPolynomial.aeval_C, map_ofNat, map_ratCast,
          map_intCast, hY_gal_ab, hY_P, hL_gal_ab, hL_P]
        norm_num
        ring
      have h00 : (D_all s).periodMat 0 0 = (ω₁ : ℂ) := (D_all s).hγ₁_inv
      have he_mul : e_ℓ (4 * (n : ℤ_[ℓ]) * Δ_ab s) = 4 * (n : ℂ) * e_ℓ (Δ_ab s) := by
        rw [map_mul, map_mul, map_ofNat, map_natCast]
      rw [h00, he_mul] at hdiff
      linear_combination hdiff
    have hBase_gal_ab : ∀ (n : ℕ) (j : Fin (k + 1)),
        aeval (evalGalGen (γ_ab ^ n)) (Base_lift j) = (base j : ℂ) := by
      intro n j
      rw [hBase_eval_comp j (evalGalGen (γ_ab ^ n)),
        hY_gal_ab n (.inl i₀) 0 0, hY_gal_ab n (.inl i₀) 0 1, hY_gal_ab n (.inl i₀) 2 2]
      norm_num
      rw [hper00, hper01, hper22]
      exact hbasePoly_eval j
    -- Compute the shift coefficient `δ_entry pq : ℤ_[ℓ]` of `M_poly pq.1.1 pq.1.2` for `pq : UpperTriIdx r`:
    let δ_entry (pq : UpperTriIdx r) : ℤ_[ℓ] :=
      if hlt : pq.1.1 < pq.1.2 then
        Δ_ab (.inr ⟨(pq.1.1, pq.1.2), hlt⟩) - Δ_ab (.inl pq.1.1) - Δ_ab (.inl pq.1.2)
      else
        2 * Δ_ab (.inl pq.1.1)
    have hM_gal_entry : ∀ (n : ℕ) (pq : UpperTriIdx r),
        aeval (evalGalGen (γ_ab ^ n)) (M_poly pq.1.1 pq.1.2) =
          aeval evalP (M_poly pq.1.1 pq.1.2) +
            (n : ℂ) * (8 * (ω₁ : ℂ) * (2 * Real.pi * I) * e_ℓ (δ_entry pq)) := by
      intro n pq
      have hM_eq : M_poly pq.1.1 pq.1.2 =
          if hlt : pq.1.1 < pq.1.2 then
            HPoly (.inr ⟨(pq.1.1, pq.1.2), hlt⟩) - HPoly (.inl pq.1.1) - HPoly (.inl pq.1.2)
          else if hgt : pq.1.2 < pq.1.1 then
            HPoly (.inr ⟨(pq.1.2, pq.1.1), hgt⟩) - HPoly (.inl pq.1.2) - HPoly (.inl pq.1.1)
          else C 2 * HPoly (.inl pq.1.1) := rfl
      have hδ_eq : δ_entry pq =
          if hlt : pq.1.1 < pq.1.2 then
            Δ_ab (.inr ⟨(pq.1.1, pq.1.2), hlt⟩) - Δ_ab (.inl pq.1.1) - Δ_ab (.inl pq.1.2)
          else 2 * Δ_ab (.inl pq.1.1) := rfl
      rw [hM_eq, hδ_eq]
      have hsub3 : ∀ (ev : ι_tot × ι_tot → ℂ) (x y z : MvPolynomial (ι_tot × ι_tot) K_gauss),
          aeval ev (x - y - z) = aeval ev x - aeval ev y - aeval ev z :=
        fun ev x y z ↦ by rw [map_sub, map_sub]
      by_cases hlt : pq.1.1 < pq.1.2
      · simp only [hlt, ↓reduceDIte]
        have he_sub :
            e_ℓ (Δ_ab (.inr ⟨(pq.1.1, pq.1.2), hlt⟩) - Δ_ab (.inl pq.1.1) - Δ_ab (.inl pq.1.2)) =
              e_ℓ (Δ_ab (.inr ⟨(pq.1.1, pq.1.2), hlt⟩)) - e_ℓ (Δ_ab (.inl pq.1.1)) -
                e_ℓ (Δ_ab (.inl pq.1.2)) := by
          rw [map_sub, map_sub]
        rw [hsub3, hsub3,
          hH_gal_ab n (.inr ⟨(pq.1.1, pq.1.2), hlt⟩), hH_gal_ab n (.inl pq.1.1),
          hH_gal_ab n (.inl pq.1.2), he_sub]
        ring
      · have hnot_gt : ¬ (pq.1.2 < pq.1.1) := not_lt.mpr pq.2
        simp only [hlt, hnot_gt, ↓reduceDIte]
        rw [map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C, map_ofNat,
          hH_gal_ab n (.inl pq.1.1), map_mul, map_ofNat]
        ring
    have hδ_pair_formula : ∀ (p q : Fin r) (hlt : p < q),
        Δ_ab (.inr ⟨(p, q), hlt⟩) - Δ_ab (.inl p) - Δ_ab (.inl q) =
          (u0 (.inl p) * v1 (.inl q) - u1 (.inl p) * v0 (.inl q)) +
          (u0 (.inl q) * v1 (.inl p) - u1 (.inl q) * v0 (.inl p)) := by
      intro p q hlt
      obtain ⟨hu0_pq, hu1_pq⟩ := hu_pair ⟨(p, q), hlt⟩
      obtain ⟨hv0_pq, hv1_pq⟩ := hv_pair ⟨(p, q), hlt⟩
      dsimp -zeta only [Δ_ab]
      rw [hu0_pq, hu1_pq, hv0_pq, hv1_pq]
      ring
    have hδ_other_zero : ∀ pq : UpperTriIdx r, pq ≠ ab → δ_entry pq = 0 := by
      intro pq hpq_ne
      dsimp -zeta only [δ_entry]
      split_ifs with hlt
      · rw [hδ_pair_formula pq.1.1 pq.1.2 hlt]
        have hterm1 : u0 (.inl pq.1.1) * v1 (.inl pq.1.2) -
            u1 (.inl pq.1.1) * v0 (.inl pq.1.2) = 0 := by
          by_cases hp : pq.1.1 = ab.1.1
          · have hq : pq.1.2 ≠ ab.1.2 := fun hq_eq ↦
              hpq_ne (Subtype.ext (Prod.ext hp hq_eq))
            obtain ⟨hv0_0, hv1_0⟩ := hv_ne pq.1.2 hq
            rw [hv0_0, hv1_0]; ring
          · obtain ⟨hu0_0, hu1_0⟩ := hu_ne pq.1.1 hp
            rw [hu0_0, hu1_0]; ring
        have hterm2 : u0 (.inl pq.1.2) * v1 (.inl pq.1.1) -
            u1 (.inl pq.1.2) * v0 (.inl pq.1.1) = 0 := by
          by_cases hq : pq.1.2 = ab.1.1
          · have hp : pq.1.1 ≠ ab.1.2 := by
              intro hp_eq
              have h1 : pq.1.1 < pq.1.2 := hlt
              have h2 : ab.1.1 ≤ ab.1.2 := ab.2
              rw [hp_eq, hq] at h1
              exact not_lt_of_ge h2 h1
            obtain ⟨hv0_0, hv1_0⟩ := hv_ne pq.1.1 hp
            rw [hv0_0, hv1_0]; ring
          · obtain ⟨hu0_0, hu1_0⟩ := hu_ne pq.1.2 hq
            rw [hu0_0, hu1_0]; ring
        rw [hterm1, hterm2, add_zero]
      · have heq_pq : pq.1.1 = pq.1.2 := le_antisymm pq.2 (not_lt.mp hlt)
        by_cases hp : pq.1.1 = ab.1.1
        · have hne_b : pq.1.1 ≠ ab.1.2 := fun hb_eq ↦
            hpq_ne (Subtype.ext (Prod.ext hp (heq_pq.symm.trans hb_eq)))
          obtain ⟨hv0_0, hv1_0⟩ := hv_ne pq.1.1 hne_b
          dsimp -zeta only [Δ_ab]
          rw [hv0_0, hv1_0]; ring
        · obtain ⟨hu0_0, hu1_0⟩ := hu_ne pq.1.1 hp
          dsimp -zeta only [Δ_ab]
          rw [hu0_0, hu1_0]; ring
    have hδ_self_ne0 : δ_entry ab ≠ 0 := by
      dsimp -zeta only [δ_entry]
      split_ifs with hlt
      · rw [hδ_pair_formula ab.1.1 ab.1.2 hlt]
        have hterm2 : u0 (.inl ab.1.2) * v1 (.inl ab.1.1) -
            u1 (.inl ab.1.2) * v0 (.inl ab.1.1) = 0 := by
          obtain ⟨hu0_0, hu1_0⟩ := hu_ne ab.1.2 hlt.ne'
          rw [hu0_0, hu1_0]; ring
        rw [hterm2, add_zero]
        have hmod4 : toZModEllLvl ℓ 0
            (u0 (.inl ab.1.1) * v1 (.inl ab.1.2) - u1 (.inl ab.1.1) * v0 (.inl ab.1.2)) =
            (4 : ZMod ℓ) := by
          rw [map_sub, map_mul, map_mul, hu_modA.1, hu_modA.2, hv_modB.1, hv_modB.2]
          norm_num
        have h4_ne0 : (4 : ZMod ℓ) ≠ 0 := by
          intro hz
          have hdvd : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 ℓ).mp (by simpa using hz)
          have : ℓ ≤ 4 := Nat.le_of_dvd (by omega) hdvd
          omega
        intro h0; rw [h0, map_zero] at hmod4; exact h4_ne0 hmod4.symm
      · have heq_ab : ab.1.1 = ab.1.2 := le_antisymm ab.2 (not_lt.mp hlt)
        have hmod8 : toZModEllLvl ℓ 0 (2 * Δ_ab (.inl ab.1.1)) = (8 : ZMod ℓ) := by
          dsimp -zeta only [Δ_ab]
          rw [map_mul, map_ofNat, map_sub, map_mul, map_mul, hu_modA.1, hu_modA.2]
          rw [heq_ab, hv_modB.1, hv_modB.2]
          norm_num
        have h8_ne0 : (8 : ZMod ℓ) ≠ 0 := by
          intro hz
          have hdvd : ℓ ∣ 8 := (ZMod.natCast_eq_zero_iff 8 ℓ).mp (by simpa using hz)
          have : ℓ ≤ 8 := Nat.le_of_dvd (by omega) hdvd
          have h2 : ℓ ∣ 2 := hℓ_fact.out.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 3 from hdvd)
          have : ℓ ≤ 2 := Nat.le_of_dvd (by omega) h2
          omega
        intro h0; rw [h0, map_zero] at hmod8; exact h8_ne0 hmod8.symm
    let κ_ab : ℂ := 8 * (ω₁ : ℂ) * (2 * Real.pi * I) * e_ℓ (δ_entry ab)
    have hκ_ne : κ_ab ≠ 0 := by
      have h8ω_ne : (8 * (ω₁ : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hω₁.ne')
      have h2piI_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have he_ne : e_ℓ (δ_entry ab) ≠ 0 := by
        intro h0; apply hδ_self_ne0; apply stdEmbInt_injective ℓ; rw [h0, map_zero]
      exact mul_ne_zero (mul_ne_zero h8ω_ne h2piI_ne) he_ne
    refine ⟨γ_ab, κ_ab, hκ_ne, hBase_gal_ab, ?_, fun n ↦ hM_gal_entry n ab⟩
    intro n pq hpq
    rw [hM_gal_entry n pq, hδ_other_zero pq hpq, map_zero, mul_zero, mul_zero, add_zero]
  -- Inductive `LoopD.DQual.assembled` adjoining across all `m ≤ N`:
  have hstage_P : ∀ (m : ℕ), m ≤ N → ∀ t : Fin (k + 1 + m),
      aeval evalP (stagePolyAux Base_lift y_poly m t) = (stageVecAux base y_scaled m t : ℂ) := by
    intro m
    induction m with
    | zero => intro _ t; exact hBase_P t
    | succ m ih =>
      intro hm_succ t
      have hm_lt : m < N := Nat.lt_of_succ_le hm_succ
      dsimp [stagePolyAux, stageVecAux]
      simp only [hm_lt, ↓reduceDIte]
      refine Fin.cases ?_ (fun t' ↦ ?_) t
      · simp only [Fin.cons_zero]
        exact hy_poly_P ⟨m, hm_lt⟩
      · simp only [Fin.cons_succ]
        exact ih hm_lt.le t'
  have hstage_gal_inv : ∀ (m : ℕ) (hm_le : m ≤ N) (idx : Fin N), m ≤ idx.1 →
      ∀ {γ : GK K_gauss},
        (∀ j : Fin (k + 1), aeval (evalGalGen γ) (Base_lift j) = (base j : ℂ)) →
        (∀ pq : UpperTriIdx r, pq ≠ e_tri idx →
          aeval (evalGalGen γ) (M_poly pq.1.1 pq.1.2) = aeval evalP (M_poly pq.1.1 pq.1.2)) →
        ∀ t : Fin (k + 1 + m),
          aeval (evalGalGen γ) (stagePolyAux Base_lift y_poly m t) =
            (stageVecAux base y_scaled m t : ℂ) := by
    intro m
    induction m with
    | zero =>
      intro _ _ _ _ hB _ t
      exact hB t
    | succ m ih =>
      intro hm_succ idx hidx γ hB hM t
      have hm_lt : m < N := Nat.lt_of_succ_le hm_succ
      dsimp [stagePolyAux, stageVecAux]
      simp only [hm_lt, ↓reduceDIte]
      refine Fin.cases ?_ (fun t' ↦ ?_) t
      · simp only [Fin.cons_zero]
        have hne_idx : (⟨m, hm_lt⟩ : Fin N) ≠ idx := fun h0 ↦ by
          have hv : m = idx.1 := congrArg Fin.val h0
          omega
        have hne_tri : e_tri ⟨m, hm_lt⟩ ≠ e_tri idx := fun h0 ↦ hne_idx (e_tri.injective h0)
        dsimp [y_poly]
        rw [hM (e_tri ⟨m, hm_lt⟩) hne_tri]
        exact hy_poly_P ⟨m, hm_lt⟩
      · simp only [Fin.cons_succ]
        exact ih hm_lt.le idx (Nat.le_of_succ_le hidx) hB hM t'
  have hstage_AI : ∀ m : ℕ, m ≤ N → AlgebraicIndependent ℚ (stageVecAux base y_scaled m) := by
    intro m
    induction m with
    | zero => intro _; exact hbase_AI
    | succ m ih =>
      intro hm_succ
      have hm_lt : m < N := Nat.lt_of_succ_le hm_succ
      let idx_m : Fin N := ⟨m, hm_lt⟩
      let ab := e_tri idx_m
      obtain ⟨γ_ab, κ_ab, hκ_ne, hBase_gal, hOther_gal, hSelf_gal⟩ := hpair_step ab
      let P_lin : Polynomial ℂ := Polynomial.C (y_scaled idx_m : ℂ) + Polynomial.X
      have hP_lin_deg : 1 ≤ P_lin.natDegree := by
        refine Polynomial.le_natDegree_of_ne_zero ?_
        simp [P_lin]
      have hinf_y :
          (Set.range fun n : ℕ ↦ (y_scaled idx_m : ℂ) + (n : ℂ) * κ_ab).Infinite := by
        have hfn : (fun n : ℕ ↦ (y_scaled idx_m : ℂ) + (n : ℂ) * κ_ab) =
            (fun n : ℕ ↦ P_lin.eval ((n : ℂ) * κ_ab)) := by
          ext n; simp [P_lin]
        rw [hfn]
        exact infinite_range_poly_eval_nat_mul hP_lin_deg hκ_ne
      have hcons := algebraicIndependent_cons_of_motivic_orbit
        V_tot hV_tot_ready hV_tot_cont (ih hm_lt.le) (y_scaled idx_m)
        (stagePolyAux Base_lift y_poly m) 1 (y_poly idx_m) 1 one_ne_zero
        p_ℓ (fun n ↦ γ_ab ^ n) (fun n ↦ (y_scaled idx_m : ℂ) + (n : ℂ) * κ_ab) hinf_y
        (hstage_P m hm_lt.le)
        (fun n t ↦ hstage_gal_inv m hm_lt.le idx_m le_rfl (hBase_gal n) (hOther_gal n) t)
        (map_one _) (fun _ ↦ map_one _)
        (by rw [one_mul]; exact hy_poly_P idx_m)
        (fun n ↦ by
          rw [one_mul]
          change aeval (evalGalGen (γ_ab ^ n)) (M_poly (e_tri idx_m).1.1 (e_tri idx_m).1.2) = _
          rw [hSelf_gal n, hy_poly_P idx_m])
      dsimp [stageVecAux]
      simp only [hm_lt, ↓reduceDIte]
      exact hcons
  have hsum_finN : AlgebraicIndependent ℚ (Sum.elim base y_scaled) :=
    algebraicIndependent_sum_elim_of_stageVecAux (hstage_AI N le_rfl)
  -- Reindex `Fin N` back to `UpperTriIdx r`:
  let e_back : Fin (k + 1) ⊕ UpperTriIdx r ≃ Fin (k + 1) ⊕ Fin N :=
    (Equiv.refl _).sumCongr e_tri.symm
  have hsum_scaled :
      AlgebraicIndependent ℚ
        (Sum.elim base
          (fun ij : UpperTriIdx r ↦
            (((8 / c₀ : ℚ) : ℝ) * base 0) * bsdHeightMatrix E Q ij.1.1 ij.1.2)) := by
    have hc₀R_ne : (c₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc₀_ne
    have h8ω_eq : ((8 / c₀ : ℚ) : ℝ) * base 0 = 8 * ω₁ := by
      rw [hbase0, Rat.cast_div, Rat.cast_ofNat]
      field_simp [hc₀R_ne]
    have hcomp :
        Sum.elim base
          (fun ij : UpperTriIdx r ↦
            (((8 / c₀ : ℚ) : ℝ) * base 0) * bsdHeightMatrix E Q ij.1.1 ij.1.2) =
        Sum.elim base y_scaled ∘ e_back := by
      ext idx
      cases idx with
      | inl j => rfl
      | inr ij =>
        change (((8 / c₀ : ℚ) : ℝ) * base 0) * bsdHeightMatrix E Q ij.1.1 ij.1.2 =
          8 * ω₁ * bsdHeightMatrix E Q (e_tri (e_tri.symm ij)).1.1 (e_tri (e_tri.symm ij)).1.2
        rw [h8ω_eq, e_tri.apply_symm_apply]
    rw [hcomp]
    exact hsum_finN.comp e_back e_back.injective
  -- Divide out `((8 / c₀ : ℚ) : ℝ) * base 0 = 8 * ω₁ ≠ 0`:
  have hbase0_ne : base 0 ≠ 0 := by
    rw [hbase0]
    exact mul_ne_zero (Rat.cast_ne_zero.mpr hc₀_ne) hω₁.ne'
  have h8c₀_ne : (8 / c₀ : ℚ) ≠ 0 := div_ne_zero (by norm_num) hc₀_ne
  have hAI_Q :
      AlgebraicIndependent ℚ
        (Sum.elim base (fun ij : UpperTriIdx r ↦ bsdHeightMatrix E Q ij.1.1 ij.1.2)) :=
    algebraicIndependent_div_inl_zero h8c₀_ne hbase0_ne hsum_scaled
  -- Rescale `bsdHeightMatrix E Q` (`Q i = (2 * M) • P i`) to `bsdHeightMatrix E P`:
  let q_M : ℚ := (((2 * M : ℕ) ^ 2 : ℕ) : ℚ)⁻¹
  have hq_M_ne : q_M ≠ 0 := by
    dsimp [q_M]
    refine inv_ne_zero ?_
    exact_mod_cast pow_ne_zero 2 (show 2 * M ≠ 0 by omega)
  let c_M : Fin (k + 1) ⊕ UpperTriIdx r → ℚ
    | .inl _ => 1
    | .inr _ => q_M
  have hc_M_ne : ∀ idx, c_M idx ≠ 0 := by
    rintro (_ | _)
    · exact one_ne_zero
    · exact hq_M_ne
  have hAI_P := algebraicIndependent_scale_rat hAI_Q c_M hc_M_ne
  have hP_eq :
      (fun idx : Fin (k + 1) ⊕ UpperTriIdx r ↦
        (c_M idx : ℝ) *
          Sum.elim base (fun ij : UpperTriIdx r ↦ bsdHeightMatrix E Q ij.1.1 ij.1.2) idx) =
      Sum.elim base (fun ij : UpperTriIdx r ↦ bsdHeightMatrix E P ij.1.1 ij.1.2) := by
    ext idx
    cases idx with
    | inl j => simp [c_M]
    | inr ij =>
      dsimp [c_M, q_M, bsdHeightMatrix]
      rw [hQ_eq_nsmul ij.1.1, hQ_eq_nsmul ij.1.2, neronTatePairing_nsmul_left,
        neronTatePairing_comm E (P ij.1.1), neronTatePairing_nsmul_left,
        neronTatePairing_comm E (P ij.1.2), Rat.cast_inv]
      have h2MR_ne : (((2 * M : ℕ) : ℝ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
      push_cast
      field_simp [h2MR_ne]
  rwa [hP_eq] at hAI_P

end PairwiseHeisenbergAndElimination

end TruthMines.Results.EllipticHeightMatrixIndependence
