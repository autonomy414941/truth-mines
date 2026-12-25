module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TruthMines.Results.RMQuarticDivisibility.QuadraticField

/-!
# Exterior Contraction Bridge, Integrality, and One-Way `Π(c)` Reduction

This module proves the exterior-algebraic integrality bridge across **all** full `ℤ`-lattices
`Λ ⊂ F⁴` (without any `𝓞_F`-module or local-splitting hypothesis):

* Volume formula `varpi_eq_four_mul_orthogSymp_det` on any orthogonal symplectic quadruple
  `(e₁, f₁, e₂, f₂)` and rational nonvanishing `exists_rat_varpi_quarter` (`ϖ = 4 W_q`,
  `W_q ∈ ℚ \ {0}`).
* Alternating multilinearity for `extWedge`, `extPow2`, `thetaMonomial`, and
  `HermitianModelClass.degreeForm`, giving the basis criterion `isIntegralOn_iff_basis` and
  `ℤ`-linear closure of `IsIntegralOn`.
* Rational eigenvalue integrality `int_of_rat_real_eigenvalue` for integer matrices, applied to the
  `64 × 64` contraction operator on `Fin 8 × Fin 8` to show `D(C) ∈ ℤ` for all `C ∈ L_R(Λ)`.
* Poincaré-dual bivector `H = #U` identities (`∫ L_g ∧ U = 2(g₁ h₂ + g₂ h₁) ∈ ℤ`, `χ(c) ∈ 2ℤ`,
  and `E₀, E₁, G ∈ L_R⁴(Λ)`), specializing `quartic_determinant_polar_identity` to the one-way
  inclusion `Π(c) ∈ 4 · ⟨D(L_R⁴(Λ))⟩_ℤ` (`poincare_dual_bridge_core`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.RMQuarticDivisibility

open scoped BigOperators Matrix

/-! ### Part 1: Rational Eigenvalues of Integer Matrices Lie in `ℤ` -/

/-- Any rational number `q : ℚ` whose real cast `(q : ℝ)` is an eigenvalue of an integer matrix
`M : Matrix ι ι ℤ` (with a nonzero real eigenvector `v : ι → ℝ`) is an integer (`∃ m : ℤ, q = m`). -/
lemma int_of_rat_real_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (q : ℚ) (v : ι → ℝ) (hv : v ≠ 0)
    (heig : (M.map (Int.cast : ℤ → ℝ)).mulVec v = (q : ℝ) • v) :
    ∃ m : ℤ, q = (m : ℚ) := by
  let N_Q : Matrix ι ι ℚ := q • (1 : Matrix ι ι ℚ) - M.map Int.cast
  have hN_det : N_Q.det = 0 := by
    by_contra hdet_ne
    let N_R : Matrix ι ι ℝ := N_Q.map Rat.cast
    have hNR_eq : N_R = (q : ℝ) • (1 : Matrix ι ι ℝ) - M.map Int.cast := by
      ext i j
      dsimp [N_R, N_Q]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hNR_v : N_R.mulVec v = 0 := by
      rw [hNR_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
    have hadj : (N_R.adjugate * N_R).mulVec v = 0 := by
      rw [← Matrix.mulVec_mulVec, hNR_v, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    have hdetR : N_R.det = (N_Q.det : ℝ) := by
      simpa [N_R] using (RingHom.map_det (Rat.castHom ℝ) N_Q).symm
    rw [hdetR] at hadj
    have hdetR_ne : (N_Q.det : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hdet_ne
    apply hv
    ext i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hdetR_ne
  let a : ℤ := q.num
  let d : ℤ := (q.den : ℤ)
  let A_Z : Matrix ι ι ℤ := Matrix.of fun i j => (if i = j then a else 0) - d * M i j
  have hAZ_map : A_Z.map (Int.cast : ℤ → ℚ) = (d : ℚ) • N_Q := by
    ext i j
    have hqd : (q.den : ℚ) * q = (q.num : ℚ) := by
      rw [mul_comm, Rat.mul_den_eq_num]
    by_cases hij : i = j
    · subst hij
      simp only [A_Z, N_Q, a, d, Matrix.map_apply, Matrix.of_apply, ↓reduceIte,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      linear_combination -hqd
    · simp only [A_Z, N_Q, a, d, Matrix.map_apply, Matrix.of_apply, hij, ↓reduceIte,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
        zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
      ring
  have hAZ_det : A_Z.det = 0 := by
    have hQ : (A_Z.det : ℚ) = 0 := by
      have hm := (RingHom.map_det (Int.castRingHom ℚ) A_Z).symm
      change ((A_Z.map (Int.cast : ℤ → ℚ)).det) = (A_Z.det : ℚ) at hm
      rw [← hm, hAZ_map, Matrix.det_smul, hN_det, mul_zero]
    exact Int.cast_injective hQ
  have hd_dvd_pow : d ∣ a ^ Fintype.card ι := by
    rw [Matrix.det_apply] at hAZ_det
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm ι))] at hAZ_det
    have hrest : d ∣ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι),
        Equiv.Perm.sign σ • ∏ i : ι, A_Z (σ i) i := by
      refine Finset.dvd_sum (fun σ hσ => ?_)
      have hne1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      have hex_ne : ∃ i₀ : ι, σ i₀ ≠ i₀ := by
        by_contra hall
        push Not at hall
        apply hne1
        ext i
        exact hall i
      obtain ⟨i₀, hi₀⟩ := hex_ne
      rw [Units.smul_def, zsmul_eq_mul]
      refine dvd_mul_of_dvd_right ?_ _
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun i => A_Z (σ i) i) (Finset.mem_univ i₀))
      simp only [A_Z, Matrix.of_apply, hi₀, ↓reduceIte, zero_sub]
      exact (dvd_mul_right d _).neg_right
    have hdiag_diff : d ∣ (∏ i : ι, A_Z i i) - a ^ Fintype.card ι := by
      have hmod : ∀ s : Finset ι, d ∣ (∏ i ∈ s, (a - d * M i i)) - (∏ _i ∈ s, a) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
            rw [Finset.prod_insert hx, Finset.prod_insert hx]
            have hdecomp :
                (a - d * M x x) * (∏ i ∈ s, (a - d * M i i)) - a * (∏ _i ∈ s, a) =
                a * ((∏ i ∈ s, (a - d * M i i)) - (∏ _i ∈ s, a)) -
                d * (M x x * (∏ i ∈ s, (a - d * M i i))) := by ring
            rw [hdecomp]
            exact dvd_sub (dvd_mul_of_dvd_right ih a) (dvd_mul_right d _)
      have h1 : (∏ i : ι, A_Z i i) = ∏ i ∈ Finset.univ, (a - d * M i i) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        simp [A_Z]
      have h2 : (∏ _i ∈ (Finset.univ : Finset ι), a) = a ^ Fintype.card ι := by
        simp [Finset.prod_const, Finset.card_univ]
      rw [h1, ← h2]
      exact hmod Finset.univ
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply] at hAZ_det
    have hd_prod : d ∣ ∏ i : ι, A_Z i i := by
      rcases hrest with ⟨k, hk⟩
      exact ⟨-k, by linarith⟩
    rcases hd_prod with ⟨k₁, hk₁⟩
    rcases hdiag_diff with ⟨k₂, hk₂⟩
    exact ⟨k₁ - k₂, by linarith⟩
  have hden_one : q.den = 1 := by
    have hnat : q.den ∣ q.num.natAbs ^ Fintype.card ι := by
      rw [← Int.natAbs_pow]
      exact Int.natCast_dvd.mp hd_dvd_pow
    have hcop : Nat.Coprime (q.num.natAbs ^ Fintype.card ι) q.den :=
      q.reduced.pow_left (Fintype.card ι)
    have hdvd1 : q.den ∣ 1 := by
      have hg := Nat.dvd_gcd hnat (dvd_refl q.den)
      rwa [hcop.gcd_eq_one] at hg
    exact Nat.eq_one_of_dvd_one hdvd1
  refine ⟨q.num, ?_⟩
  conv_lhs => rw [← Rat.num_div_den q, hden_one]
  simp

/-! ### Part 2: Alternating Multilinear Exterior Forms Over `ℤ`, `ℚ`, and `ℝ` -/

/-- An `n`-form `ω : (Fin n → V) → ℝ` is alternating under `Equiv.Perm (Fin n)` if permuting slots
multiplies `ω` by `Equiv.Perm.sign`. -/
def IsAltForm {V : Type*} {n : ℕ} (ω : (Fin n → V) → ℝ) : Prop :=
  ∀ (v : Fin n → V) (σ : Equiv.Perm (Fin n)),
    ω (v ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ω v

lemma IsAltForm.zero_of_eq {V : Type*} {n : ℕ} {ω : (Fin n → V) → ℝ} (hω : IsAltForm ω)
    (v : Fin n → V) {i j : Fin n} (hij : i ≠ j) (heq : v i = v j) : ω v = 0 := by
  have hcomp : v ∘ Equiv.swap i j = v := by
    ext k
    simp only [Function.comp_apply]
    by_cases hki : k = i
    · subst hki; simp [heq]
    · by_cases hkj : k = j
      · subst hkj; simp [heq]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h1 := hω v (Equiv.swap i j)
  rw [hcomp, Equiv.Perm.sign_swap hij] at h1
  push_cast at h1
  linarith

lemma IsAltForm.zero_of_not_injective {V : Type*} {n m : ℕ} {ω : (Fin n → V) → ℝ}
    (hω : IsAltForm ω) (b : Fin m → V) (f : Fin n → Fin m) (hnot : ¬ Function.Injective f) :
    ω (b ∘ f) = 0 := by
  rw [Function.Injective] at hnot
  push Not at hnot
  rcases hnot with ⟨i, j, hfij, hij⟩
  exact hω.zero_of_eq (b ∘ f) hij (by simp [hfij])

lemma isAltForm_extWedge {V : Type*} {r s : ℕ}
    (α : (Fin r → V) → ℝ) (β : (Fin s → V) → ℝ) :
    IsAltForm (extWedge α β) := by
  intro v σ
  dsimp [extWedge]
  rw [← mul_assoc, mul_comm (((Equiv.Perm.sign σ : ℤ) : ℝ)), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun π => ?_)
  change ((Equiv.Perm.sign π : ℤ) : ℝ) *
      α (fun i => v (σ (π (Fin.castAdd s i)))) *
      β (fun j => v (σ (π (Fin.natAdd r j)))) =
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * (((Equiv.Perm.sign (σ * π) : ℤ) : ℝ) *
      α (fun i => v ((σ * π) (Fin.castAdd s i))) *
      β (fun j => v ((σ * π) (Fin.natAdd r j))))
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign (σ * π) : ℤ) : ℝ) =
      ((Equiv.Perm.sign π : ℤ) : ℝ) := by
    rw [map_mul]
    push_cast
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    calc ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ))
        = (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
            ((Equiv.Perm.sign π : ℤ) : ℝ) := by ring
      _ = ((Equiv.Perm.sign π : ℤ) : ℝ) := by rw [hsq, one_mul]
  simp only [Equiv.Perm.mul_apply]
  linear_combination - (α (fun i => v (σ (π (Fin.castAdd s i)))) *
    β (fun j => v (σ (π (Fin.natAdd r j))))) * hsign

lemma isAltForm_castForm {V : Type*} {m n : ℕ} (h : m = n) {ω : (Fin m → V) → ℝ}
    (hω : IsAltForm ω) : IsAltForm (castForm h ω) := by
  subst h
  intro v σ
  exact hω v σ

lemma isAltForm_extPow2 {V : Type*} (ω : (Fin 2 → V) → ℝ) :
    ∀ i : ℕ, IsAltForm (extPow2 ω i)
  | 0 => fun v σ => by
      have h1 : σ = 1 := by
        ext x
        exact Fin.elim0 x
      subst h1
      simp [extPow2]
  | i + 1 => isAltForm_castForm _ (isAltForm_extWedge _ _)

/-- Slotwise `K`-linearity of an `n`-form `ω : (Fin n → V) → ℝ` via a ring homomorphism
`toR : K →+* ℝ`. -/
structure IsKLinearInSlots (K : Type*) [CommRing K] (toR : K →+* ℝ)
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} (ω : (Fin n → V) → ℝ) : Prop where
  map_add_slot : ∀ (k : Fin n) (v : Fin n → V) (u₁ u₂ : V),
    ω (Function.update v k (u₁ + u₂)) =
      ω (Function.update v k u₁) + ω (Function.update v k u₂)
  map_smul_slot : ∀ (k : Fin n) (v : Fin n → V) (c : K) (u : V),
    ω (Function.update v k (c • u)) = toR c * ω (Function.update v k u)

lemma IsKLinearInSlots.map_zero_slot {K : Type*} [CommRing K] {toR : K →+* ℝ}
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {ω : (Fin n → V) → ℝ}
    (hω : IsKLinearInSlots K toR ω) (k : Fin n) (v : Fin n → V) :
    ω (Function.update v k 0) = 0 := by
  have h := hω.map_smul_slot k v 0 0
  simp at h
  exact h

lemma IsKLinearInSlots.map_sum_slot {K : Type*} [CommRing K] {toR : K →+* ℝ}
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {ω : (Fin n → V) → ℝ}
    (hω : IsKLinearInSlots K toR ω) {ι : Type*} (s : Finset ι)
    (k : Fin n) (v : Fin n → V) (c : ι → K) (b : ι → V) :
    ω (Function.update v k (∑ j ∈ s, c j • b j)) =
      ∑ j ∈ s, toR (c j) * ω (Function.update v k (b j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [hω.map_zero_slot]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hω.map_add_slot, hω.map_smul_slot, ih]

/-- Multi-slot expansion of a `K`-multilinear `n`-form over finite linear combinations. -/
lemma IsKLinearInSlots.expand_all {K : Type*} [CommRing K] {toR : K →+* ℝ}
    {V : Type*} [AddCommGroup V] [Module K V] {n m : ℕ} {ω : (Fin n → V) → ℝ}
    (hω : IsKLinearInSlots K toR ω) (M : Fin n → Fin m → K) (b : Fin m → V) :
    ω (fun i => ∑ j : Fin m, M i j • b j) =
      ∑ f : Fin n → Fin m, (∏ i : Fin n, toR (M i (f i))) * ω (b ∘ f) := by
  let v₀ : Fin n → V := fun i => ∑ j : Fin m, M i j • b j
  have haux : ∀ (r : ℕ) (hr : r ≤ n),
      ω v₀ =
        ∑ f : Fin r → Fin m,
          (∏ i : Fin r, toR (M ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ (f i))) *
            ω (fun k : Fin n =>
              if hk : k.val < r then b (f ⟨k.val, hk⟩) else v₀ k) := by
    intro r
    induction r with
    | zero =>
        intro hr
        simp
    | succ r ih =>
        intro hr
        rw [ih (Nat.le_of_succ_le hr)]
        let idx : Fin n := ⟨r, hr⟩
        have hstep : ∀ f : Fin r → Fin m,
            ω (fun k : Fin n => if hk : k.val < r then b (f ⟨k.val, hk⟩) else v₀ k) =
              ∑ j : Fin m, toR (M idx j) *
                ω (Function.update
                  (fun k : Fin n => if hk : k.val < r then b (f ⟨k.val, hk⟩) else v₀ k)
                  idx (b j)) := by
          intro f
          let w : Fin n → V := fun k : Fin n => if hk : k.val < r then b (f ⟨k.val, hk⟩) else v₀ k
          have hw_eq : w = Function.update w idx (∑ j : Fin m, M idx j • b j) := by
            ext k
            by_cases hk : k = idx
            · subst hk
              simp [w, idx, v₀]
            · simp [Function.update_of_ne hk]
          change ω w = _
          conv_lhs => rw [hw_eq]
          exact hω.map_sum_slot Finset.univ idx w (M idx) b
        simp_rw [hstep, Finset.mul_sum]
        let ev : ((Fin r → Fin m) × Fin m) ≃ (Fin (r + 1) → Fin m) :=
          { toFun := fun p i => if hi : i.val < r then p.1 ⟨i.val, hi⟩ else p.2
            invFun := fun g => (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, g ⟨r, Nat.lt_succ_self r⟩)
            left_inv := fun ⟨f, j⟩ => by
              ext i
              · simp [i.isLt]
              · simp
            right_inv := fun g => by
              ext i
              by_cases hi : i.val < r
              · simp [hi]
              · have hval : i.val = r := Nat.eq_of_lt_succ_of_not_lt i.isLt hi
                have hir : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hval
                rw [hir]
                simp }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ev _ _ (fun ⟨f, j⟩ => ?_)
        rw [Fin.prod_univ_castSucc]
        have hlast : ev (f, j) (Fin.last r) = j := by simp [ev, Fin.last]
        have hinit : ∀ i : Fin r, ev (f, j) i.castSucc = f i := fun i => by
          simp [ev, i.isLt]
        have harg : Function.update
            (fun k : Fin n => if hk : k.val < r then b (f ⟨k.val, hk⟩) else v₀ k) idx (b j) =
            (fun k : Fin n =>
              if hk : k.val < r + 1 then b (ev (f, j) ⟨k.val, hk⟩) else v₀ k) := by
          ext k
          by_cases hk_eq : k = idx
          · subst hk_eq
            simp [ev, idx]
          · rw [Function.update_of_ne hk_eq]
            have hne_val : k.val ≠ r := fun h => hk_eq (Fin.ext h)
            by_cases hlt : k.val < r
            · have hlt1 : k.val < r + 1 := Nat.lt_succ_of_lt hlt
              simp [hlt, hlt1, ev]
            · have hnot1 : ¬ k.val < r + 1 := by omega
              simp [hlt, hnot1]
        rw [harg, hlast]
        simp_rw [hinit]
        dsimp [idx]
        ring
  have hmain := haux n (le_refl n)
  dsimp [v₀] at hmain ⊢
  rw [hmain]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  congr 1
  congr 1
  ext k
  simp [k.isLt]

/-- Determinant scaling law for any `K`-multilinear alternating `n`-form:
`ω (fun i => ∑ j, M i j • b j) = toR M.det * ω b`. -/
lemma IsKLinearInSlots.eval_matrix_mul {K : Type*} [CommRing K] {toR : K →+* ℝ}
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {ω : (Fin n → V) → ℝ}
    (hlin : IsKLinearInSlots K toR ω) (halt : IsAltForm ω)
    (M : Matrix (Fin n) (Fin n) K) (b : Fin n → V) :
    ω (fun i => ∑ j : Fin n, M i j • b j) = toR M.det * ω b := by
  classical
  rw [hlin.expand_all M b, ← Matrix.det_transpose, Matrix.det_apply, map_sum, Finset.sum_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin n → Fin n => Function.Injective f)]
  have hzero : ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => ¬ Function.Injective f),
      (∏ i : Fin n, toR (M i (f i))) * ω (b ∘ f) = 0 := by
    refine Finset.sum_eq_zero (fun f hf => ?_)
    have hnot : ¬ Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [halt.zero_of_not_injective b f hnot, mul_zero]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
    (fun σ₁ _ σ₂ _ h => Equiv.ext (congrFun h))
    (fun f hf => ?_)
    (fun σ _ => ?_)
  · have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj),
      Finset.mem_univ _, rfl⟩
  · rw [halt b σ]
    simp only [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod]
    ring

private lemma castAdd_ne_natAdd {r s : ℕ} (i : Fin r) (j : Fin s) :
    Fin.castAdd s i ≠ Fin.natAdd r j := by
  intro h
  have h1 : (Fin.castAdd s i).val < r := i.isLt
  have h2 : r ≤ (Fin.natAdd r j).val := Nat.le_add_right r j.val
  rw [h] at h1
  omega

lemma isKLinearInSlots_extWedge {K : Type*} [CommRing K] (toR : K →+* ℝ)
    {V : Type*} [AddCommGroup V] [Module K V] {r s : ℕ}
    {α : (Fin r → V) → ℝ} {β : (Fin s → V) → ℝ}
    (hα : IsKLinearInSlots K toR α) (hβ : IsKLinearInSlots K toR β) :
    IsKLinearInSlots K toR (extWedge α β) where
  map_add_slot k v u₁ u₂ := by
    dsimp [extWedge]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun π _ => ?_)
    obtain ⟨m, hm⟩ : ∃ m : Fin (r + s), π m = k := ⟨π⁻¹ k, by simp⟩
    rcases Fin.addCases
      (m := r) (n := s)
      (motive := fun x => π x = k →
        ((Equiv.Perm.sign π : ℤ) : ℝ) *
          α (fun i => Function.update v k (u₁ + u₂) (π (Fin.castAdd s i))) *
          β (fun j => Function.update v k (u₁ + u₂) (π (Fin.natAdd r j))) =
        ((Equiv.Perm.sign π : ℤ) : ℝ) *
          α (fun i => Function.update v k u₁ (π (Fin.castAdd s i))) *
          β (fun j => Function.update v k u₁ (π (Fin.natAdd r j))) +
        ((Equiv.Perm.sign π : ℤ) : ℝ) *
          α (fun i => Function.update v k u₂ (π (Fin.castAdd s i))) *
          β (fun j => Function.update v k u₂ (π (Fin.natAdd r j))))
      (fun i₀ hi₀ => by
        have hβ_eq : ∀ u : V, (fun j => Function.update v k u (π (Fin.natAdd r j))) =
            (fun j => v (π (Fin.natAdd r j))) := by
          intro u; ext j
          have hne : π (Fin.natAdd r j) ≠ k := by
            rw [← hi₀]
            exact fun h => castAdd_ne_natAdd i₀ j (π.injective h).symm
          rw [Function.update_of_ne hne]
        have hα_upd : ∀ u : V, (fun i => Function.update v k u (π (Fin.castAdd s i))) =
            Function.update (fun i => v (π (Fin.castAdd s i))) i₀ u := by
          intro u; ext i
          by_cases hi : i = i₀
          · subst hi; simp [hi₀]
          · have hne : π (Fin.castAdd s i) ≠ k := by
              rw [← hi₀]; exact fun h => hi (Fin.castAdd_injective r s (π.injective h))
            rw [Function.update_of_ne hne, Function.update_of_ne hi]
        rw [hβ_eq, hβ_eq, hβ_eq, hα_upd, hα_upd, hα_upd, hα.map_add_slot]
        ring)
      (fun j₀ hj₀ => by
        have hα_eq : ∀ u : V, (fun i => Function.update v k u (π (Fin.castAdd s i))) =
            (fun i => v (π (Fin.castAdd s i))) := by
          intro u; ext i
          have hne : π (Fin.castAdd s i) ≠ k := by
            rw [← hj₀]
            exact fun h => castAdd_ne_natAdd i j₀ (π.injective h)
          rw [Function.update_of_ne hne]
        have hβ_upd : ∀ u : V, (fun j => Function.update v k u (π (Fin.natAdd r j))) =
            Function.update (fun j => v (π (Fin.natAdd r j))) j₀ u := by
          intro u; ext j
          by_cases hj : j = j₀
          · subst hj; simp [hj₀]
          · have hne : π (Fin.natAdd r j) ≠ k := by
              rw [← hj₀]; exact fun h => hj (Fin.natAdd_injective s r (π.injective h))
            rw [Function.update_of_ne hne, Function.update_of_ne hj]
        rw [hα_eq, hα_eq, hα_eq, hβ_upd, hβ_upd, hβ_upd, hβ.map_add_slot]
        ring) m with hcase
    exact hcase hm
  map_smul_slot k v c u := by
    dsimp [extWedge]
    rw [← mul_assoc, mul_comm (toR c), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    obtain ⟨m, hm⟩ := (⟨π⁻¹ k, by simp⟩ : ∃ m : Fin (r + s), π m = k)
    rcases Fin.addCases
      (m := r) (n := s)
      (motive := fun x => π x = k →
        ((Equiv.Perm.sign π : ℤ) : ℝ) *
          α (fun i => Function.update v k (c • u) (π (Fin.castAdd s i))) *
          β (fun j => Function.update v k (c • u) (π (Fin.natAdd r j))) =
        toR c * (((Equiv.Perm.sign π : ℤ) : ℝ) *
          α (fun i => Function.update v k u (π (Fin.castAdd s i))) *
          β (fun j => Function.update v k u (π (Fin.natAdd r j)))))
      (fun i₀ hi₀ => by
        have hβ_eq : ∀ w : V, (fun j => Function.update v k w (π (Fin.natAdd r j))) =
            (fun j => v (π (Fin.natAdd r j))) := by
          intro w; ext j
          have hne : π (Fin.natAdd r j) ≠ k := by
            rw [← hi₀]
            exact fun h => castAdd_ne_natAdd i₀ j (π.injective h).symm
          rw [Function.update_of_ne hne]
        have hα_upd : ∀ w : V, (fun i => Function.update v k w (π (Fin.castAdd s i))) =
            Function.update (fun i => v (π (Fin.castAdd s i))) i₀ w := by
          intro w; ext i
          by_cases hi : i = i₀
          · subst hi; simp [hi₀]
          · have hne : π (Fin.castAdd s i) ≠ k := by
              rw [← hi₀]; exact fun h => hi (Fin.castAdd_injective r s (π.injective h))
            rw [Function.update_of_ne hne, Function.update_of_ne hi]
        rw [hβ_eq, hβ_eq, hα_upd, hα_upd, hα.map_smul_slot]
        ring)
      (fun j₀ hj₀ => by
        have hα_eq : ∀ w : V, (fun i => Function.update v k w (π (Fin.castAdd s i))) =
            (fun i => v (π (Fin.castAdd s i))) := by
          intro w; ext i
          have hne : π (Fin.castAdd s i) ≠ k := by
            rw [← hj₀]
            exact fun h => castAdd_ne_natAdd i j₀ (π.injective h)
          rw [Function.update_of_ne hne]
        have hβ_upd : ∀ w : V, (fun j => Function.update v k w (π (Fin.natAdd r j))) =
            Function.update (fun j => v (π (Fin.natAdd r j))) j₀ w := by
          intro w; ext j
          by_cases hj : j = j₀
          · subst hj; simp [hj₀]
          · have hne : π (Fin.natAdd r j) ≠ k := by
              rw [← hj₀]; exact fun h => hj (Fin.natAdd_injective s r (π.injective h))
            rw [Function.update_of_ne hne, Function.update_of_ne hj]
        rw [hα_eq, hα_eq, hβ_upd, hβ_upd, hβ.map_smul_slot]
        ring) m with hcase
    exact hcase hm

lemma isKLinearInSlots_castForm {K : Type*} [CommRing K] (toR : K →+* ℝ)
    {V : Type*} [AddCommGroup V] [Module K V] {m n : ℕ} (h : m = n)
    {ω : (Fin m → V) → ℝ} (hω : IsKLinearInSlots K toR ω) :
    IsKLinearInSlots K toR (castForm h ω) := by
  subst h
  exact hω

lemma isKLinearInSlots_extPow2 {K : Type*} [CommRing K] (toR : K →+* ℝ)
    {V : Type*} [AddCommGroup V] [Module K V] {ω : (Fin 2 → V) → ℝ}
    (hω : IsKLinearInSlots K toR ω) :
    ∀ i : ℕ, IsKLinearInSlots K toR (extPow2 ω i)
  | 0 => ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  | i + 1 => isKLinearInSlots_castForm toR _
      (isKLinearInSlots_extWedge toR (isKLinearInSlots_extPow2 toR hω i) hω)

/-! ### Part 3: Degree-Form Multilinearity, Basis Criterion, and Standard `ℝ⁸` Volume `ϖ = 4 W_q` -/

section LatticeMultilinearity

variable {F : Type*} [Field F] [NumberField F]

private lemma perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  fin_cases σ <;> decide

lemma isAltForm_thetaMonomial (L : RMFourfoldLattice F) (i j : ℕ) :
    IsAltForm (L.thetaMonomial i j) :=
  isAltForm_castForm _ (isAltForm_extWedge _ _)

lemma isAltForm_degreeForm (L : RMFourfoldLattice F) (c : HermitianModelClass F) (k : ℕ) :
    IsAltForm (c.degreeForm L k) := by
  intro v σ
  dsimp [HermitianModelClass.degreeForm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · have halt := isAltForm_castForm (by omega : 2 * (i.val + j.val) = 2 * k)
      (isAltForm_thetaMonomial L i.val j.val) v σ
    change L.σ₁ (c.mat i j) *
        (castForm (by omega) (L.thetaMonomial i.val j.val)) (v ∘ σ) = _
    rw [halt]
    ring
  · ring

private lemma rat_smul_E_left (L : RMFourfoldLattice F) (q : ℚ) (u w : Fin 4 → F) :
    L.E (q • u) w = algebraMap ℚ F q * L.E u w := by
  have h : q • u = (algebraMap ℚ F q) • u := by
    ext r; simp [Algebra.smul_def]
  rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma rat_smul_E_right (L : RMFourfoldLattice F) (q : ℚ) (u w : Fin 4 → F) :
    L.E u (q • w) = algebraMap ℚ F q * L.E u w := by
  have h : q • w = (algebraMap ℚ F q) • w := by
    ext r; simp [Algebra.smul_def]
  rw [h, map_smul, smul_eq_mul]

lemma isQLinear_theta₁ (L : RMFourfoldLattice F) :
    IsKLinearInSlots ℚ (Rat.castHom ℝ) L.theta₁ where
  map_add_slot k v u₁ u₂ := by
    fin_cases k
    · dsimp [RMFourfoldLattice.theta₁]; simp [map_add]
    · dsimp [RMFourfoldLattice.theta₁]; simp [map_add]
  map_smul_slot k v q u := by
    fin_cases k
    · dsimp [RMFourfoldLattice.theta₁]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [rat_smul_E_left, map_mul, map_algebraMap_rat]
    · dsimp [RMFourfoldLattice.theta₁]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [rat_smul_E_right, map_mul, map_algebraMap_rat]

lemma isQLinear_theta₂ (L : RMFourfoldLattice F) :
    IsKLinearInSlots ℚ (Rat.castHom ℝ) L.theta₂ where
  map_add_slot k v u₁ u₂ := by
    fin_cases k
    · dsimp [RMFourfoldLattice.theta₂]; simp [map_add]
    · dsimp [RMFourfoldLattice.theta₂]; simp [map_add]
  map_smul_slot k v q u := by
    fin_cases k
    · dsimp [RMFourfoldLattice.theta₂]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [rat_smul_E_left, map_mul, map_algebraMap_rat]
    · dsimp [RMFourfoldLattice.theta₂]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [rat_smul_E_right, map_mul, map_algebraMap_rat]

lemma isQLinear_thetaMonomial (L : RMFourfoldLattice F) (i j : ℕ) :
    IsKLinearInSlots ℚ (Rat.castHom ℝ) (L.thetaMonomial i j) :=
  isKLinearInSlots_castForm (Rat.castHom ℝ) _
    (isKLinearInSlots_extWedge (Rat.castHom ℝ)
      (isKLinearInSlots_extPow2 (Rat.castHom ℝ) (isQLinear_theta₁ L) i)
      (isKLinearInSlots_extPow2 (Rat.castHom ℝ) (isQLinear_theta₂ L) j))

lemma isQLinear_degreeForm (L : RMFourfoldLattice F) (c : HermitianModelClass F) (k : ℕ) :
    IsKLinearInSlots ℚ (Rat.castHom ℝ) (c.degreeForm L k) where
  map_add_slot idx v u₁ u₂ := by
    dsimp [HermitianModelClass.degreeForm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h
    · have hlin := isKLinearInSlots_castForm (Rat.castHom ℝ)
        (by omega : 2 * (i.val + j.val) = 2 * k) (isQLinear_thetaMonomial L i.val j.val)
      rw [hlin.map_add_slot, mul_add]
    · ring
  map_smul_slot idx v q u := by
    dsimp [HermitianModelClass.degreeForm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h
    · have hlin := isKLinearInSlots_castForm (Rat.castHom ℝ)
        (by omega : 2 * (i.val + j.val) = 2 * k) (isQLinear_thetaMonomial L i.val j.val)
      rw [hlin.map_smul_slot]
      change L.σ₁ (c.mat i j) * ((q : ℝ) * _) = (q : ℝ) * (L.σ₁ (c.mat i j) * _)
      ring
    · ring

lemma isZLinear_of_isQLinear {V : Type*} [AddCommGroup V] [Module ℚ V] {n : ℕ}
    {ω : (Fin n → V) → ℝ} (hω : IsKLinearInSlots ℚ (Rat.castHom ℝ) ω) :
    IsKLinearInSlots ℤ (Int.castRingHom ℝ) ω where
  map_add_slot := hω.map_add_slot
  map_smul_slot k v m u := by
    have hz : (m : ℤ) • u = ((m : ℚ) • u) := (Int.cast_smul_eq_zsmul ℚ m u).symm
    rw [hz, hω.map_smul_slot]
    simp

lemma mem_lattice_iff_exists_z_comb (L : RMFourfoldLattice F) (w : Fin 4 → F) :
    w ∈ L.lattice ↔ ∃ z : Fin 8 → ℤ, w = ∑ j : Fin 8, z j • L.basisVec j := by
  constructor
  · intro hw
    refine Submodule.span_induction
      (p := fun x _ => ∃ z : Fin 8 → ℤ, x = ∑ j : Fin 8, z j • L.basisVec j)
      (fun x hx => ?_)
      ⟨0, by simp⟩
      (fun x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩ =>
        ⟨zx + zy, by simp [hzx, hzy, add_smul, Finset.sum_add_distrib]⟩)
      (fun m x _ ⟨zx, hzx⟩ =>
        ⟨m • zx, by simp [hzx, Finset.smul_sum, mul_smul]⟩)
      hw
    rcases hx with ⟨j₀, rfl⟩
    refine ⟨fun j => if j = j₀ then 1 else 0, ?_⟩
    simp
  · rintro ⟨z, rfl⟩
    exact Submodule.sum_mem _ (fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

/-- **Basis-tuple criterion for exterior integrality `c.IsIntegralOn L`**: `c` takes integer values
on all tuples in `Λ` if and only if it takes integer values on all tuples of basis vectors
`L.basisVec ∘ f`. -/
lemma isIntegralOn_iff_basis (L : RMFourfoldLattice F) (c : HermitianModelClass F) :
    c.IsIntegralOn L ↔
      ∀ k : ℕ, k ≤ 4 →
        ∀ f : Fin (2 * k) → Fin 8,
          ∃ n : ℤ, c.degreeForm L k (L.basisVec ∘ f) = (n : ℝ) := by
  constructor
  · intro hint k hk f
    exact hint k hk (L.basisVec ∘ f) (fun m => Submodule.subset_span ⟨f m, rfl⟩)
  · intro hbas k hk v hv
    choose M hM using fun m => (mem_lattice_iff_exists_z_comb L (v m)).mp (hv m)
    have hv_eq : v = (fun m => ∑ j : Fin 8, M m j • L.basisVec j) := funext hM
    rw [hv_eq, (isZLinear_of_isQLinear (isQLinear_degreeForm L c k)).expand_all M L.basisVec]
    choose N hN using hbas k hk
    refine ⟨∑ f : Fin (2 * k) → Fin 8, (∏ i : Fin (2 * k), M i (f i)) * N f, ?_⟩
    push_cast
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [hN f]
    simp

lemma isIntegralOn_add (L : RMFourfoldLattice F) {c₁ c₂ : HermitianModelClass F}
    (h₁ : c₁.IsIntegralOn L) (h₂ : c₂.IsIntegralOn L) :
    (c₁ + c₂).IsIntegralOn L := by
  intro k hk v hv
  obtain ⟨n₁, hn₁⟩ := h₁ k hk v hv
  obtain ⟨n₂, hn₂⟩ := h₂ k hk v hv
  refine ⟨n₁ + n₂, ?_⟩
  have hdeg : (c₁ + c₂).degreeForm L k v = c₁.degreeForm L k v + c₂.degreeForm L k v := by
    dsimp [HermitianModelClass.degreeForm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hmat : (c₁ + c₂).mat i j = c₁.mat i j + c₂.mat i j := rfl
    rw [hmat]
    split_ifs <;> simp [map_add, add_mul]
  rw [hdeg, hn₁, hn₂]
  push_cast
  ring

/-- Integer scalar multiplication on `HermitianModelClass F`. -/
def zsmulHerm (m : ℤ) (c : HermitianModelClass F) : HermitianModelClass F where
  mat := Matrix.of fun i j => (m : F) * c.mat i j
  isHerm i j := by
    simp only [Matrix.of_apply, c.isHerm i j]
    dsimp [qConj]
    have htr : Algebra.trace ℚ F ((m : F) * c.mat i j) =
        (m : ℚ) * Algebra.trace ℚ F (c.mat i j) := by
      have hmul : (m : F) * c.mat i j = m • c.mat i j := (zsmul_eq_mul (c.mat i j) m).symm
      rw [hmul, map_zsmul, zsmul_eq_mul]
    rw [htr, map_mul, map_intCast]
    ring

lemma isIntegralOn_zsmulHerm (L : RMFourfoldLattice F) (m : ℤ) {c : HermitianModelClass F}
    (hc : c.IsIntegralOn L) : (zsmulHerm m c).IsIntegralOn L := by
  intro k hk v hv
  obtain ⟨n, hn⟩ := hc k hk v hv
  refine ⟨m * n, ?_⟩
  have hdeg : (zsmulHerm m c).degreeForm L k v = (m : ℝ) * c.degreeForm L k v := by
    dsimp [HermitianModelClass.degreeForm, zsmulHerm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp [map_mul, mul_assoc]
  rw [hdeg, hn]
  push_cast
  ring

end LatticeMultilinearity

/-! ### Part 3b: Standard `ℝ⁸` Symplectic Model and Exact Volume Formula `ϖ = 4 W_q` -/

section StandardR8Model

lemma extPow2_one_alt {V : Type*} {ω : (Fin 2 → V) → ℝ} (hω : IsAltForm ω) :
    extPow2 ω 1 = ω := by
  ext v
  dsimp [extPow2, castForm, extWedge]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin (0 + 2)))) =
      {1, Equiv.swap (0 : Fin (0 + 2)) 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  have h1 : (fun j : Fin 2 => v ((1 : Equiv.Perm (Fin 2)) (Fin.natAdd 0 j))) = v := by
    ext j; fin_cases j <;> rfl
  have h2 : (fun j : Fin 2 => v ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 0 j))) =
      v ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext j; fin_cases j <;> rfl
  change ((Nat.factorial 0 * Nat.factorial 2 : ℕ) : ℝ)⁻¹ *
      ((((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) : ℝ) * 1 *
        ω (fun j => v ((1 : Equiv.Perm (Fin 2)) (Fin.natAdd 0 j)))) +
       (((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : ℝ) * 1 *
        ω (fun j => v ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 0 j))))) = ω v
  rw [h1, h2, hω v (Equiv.swap 0 1), Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  norm_num
  ring

private def skew4 (p q i j : Fin 4) : ℤ :=
  if i = p ∧ j = q then 1 else if i = q ∧ j = p then -1 else 0

private lemma perm4_skew_sum (p₁ q₁ p₂ q₂ : Fin 4) :
    p₁ < q₁ → p₂ < q₂ →
    (∑ π : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign π : ℤ) * skew4 p₁ q₁ (π 0) (π 1) * skew4 p₂ q₂ (π 2) (π 3)) =
      if (p₁ = 0 ∧ q₁ = 1 ∧ p₂ = 2 ∧ q₂ = 3) ∨
         (p₁ = 0 ∧ q₁ = 3 ∧ p₂ = 1 ∧ q₂ = 2) ∨
         (p₁ = 1 ∧ q₁ = 2 ∧ p₂ = 0 ∧ q₂ = 3) ∨
         (p₁ = 2 ∧ q₁ = 3 ∧ p₂ = 0 ∧ q₂ = 1) then 4
      else if (p₁ = 0 ∧ q₁ = 2 ∧ p₂ = 1 ∧ q₂ = 3) ∨
              (p₁ = 1 ∧ q₁ = 3 ∧ p₂ = 0 ∧ q₂ = 2) then -4
      else 0 := by
  revert p₁ q₁ p₂ q₂
  decide

/-- Explicit `6`-term formula for `(α ∧ β)(v₀, v₁, v₂, v₃)` of two alternating `2`-forms. -/
lemma extWedge_two_two_alt {V : Type*} {α β : (Fin 2 → V) → ℝ}
    (hα : IsAltForm α) (hβ : IsAltForm β) (v : Fin 4 → V) :
    extWedge α β v =
      α ![v 0, v 1] * β ![v 2, v 3] -
      α ![v 0, v 2] * β ![v 1, v 3] +
      α ![v 0, v 3] * β ![v 1, v 2] +
      α ![v 2, v 3] * β ![v 0, v 1] -
      α ![v 1, v 3] * β ![v 0, v 2] +
      α ![v 1, v 2] * β ![v 0, v 3] := by
  have halt2 : ∀ {γ : (Fin 2 → V) → ℝ}, IsAltForm γ → ∀ x y : V, γ ![y, x] = -γ ![x, y] := by
    intro γ hγ x y
    have h := hγ ![x, y] (Equiv.swap 0 1)
    have hcomp : (![x, y] : Fin 2 → V) ∘ Equiv.swap 0 1 = ![y, x] := by
      ext k; fin_cases k <;> rfl
    rw [hcomp, Equiv.Perm.sign_swap (by decide)] at h
    push_cast at h
    linarith
  have hdiag2 : ∀ {γ : (Fin 2 → V) → ℝ}, IsAltForm γ → ∀ x : V, γ ![x, x] = 0 := by
    intro γ hγ x
    exact hγ.zero_of_eq ![x, x] (by decide : (0 : Fin 2) ≠ 1) rfl
  have hdecomp : ∀ {γ : (Fin 2 → V) → ℝ}, IsAltForm γ → ∀ i j : Fin 4,
      γ ![v i, v j] =
        ∑ p : Fin 4, ∑ q : Fin 4,
          if p < q then γ ![v p, v q] * (skew4 p q i j : ℝ) else 0 := by
    intro γ hγ i j
    simp only [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      { dsimp [skew4]
        norm_num
        try { exact hdiag2 hγ _ }
        try { exact halt2 hγ _ _ } }
  dsimp [extWedge]
  have harg1 : ∀ π : Equiv.Perm (Fin 4),
      (fun i : Fin 2 => v (π (Fin.castAdd 2 i))) = ![v (π 0), v (π 1)] := by
    intro π; ext i; fin_cases i <;> rfl
  have harg2 : ∀ π : Equiv.Perm (Fin 4),
      (fun j : Fin 2 => v (π (Fin.natAdd 2 j))) = ![v (π 2), v (π 3)] := by
    intro π; ext j; fin_cases j <;> rfl
  simp_rw [harg1, harg2]
  have hsum : (∑ π : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign π : ℤ) : ℝ) * α ![v (π 0), v (π 1)] * β ![v (π 2), v (π 3)]) =
      ∑ p₁ : Fin 4, ∑ q₁ : Fin 4, ∑ p₂ : Fin 4, ∑ q₂ : Fin 4,
        if p₁ < q₁ ∧ p₂ < q₂ then
          α ![v p₁, v q₁] * β ![v p₂, v q₂] *
            ((∑ π : Equiv.Perm (Fin 4),
              (Equiv.Perm.sign π : ℤ) * skew4 p₁ q₁ (π 0) (π 1) * skew4 p₂ q₂ (π 2) (π 3) : ℤ) : ℝ)
        else 0 := by
    trans (∑ π : Equiv.Perm (Fin 4),
      ∑ p₁ : Fin 4, ∑ q₁ : Fin 4, ∑ p₂ : Fin 4, ∑ q₂ : Fin 4,
        if p₁ < q₁ ∧ p₂ < q₂ then
          α ![v p₁, v q₁] * β ![v p₂, v q₂] *
            (((Equiv.Perm.sign π : ℤ) : ℝ) * (skew4 p₁ q₁ (π 0) (π 1) : ℝ) *
              (skew4 p₂ q₂ (π 2) (π 3) : ℝ))
        else 0)
    · refine Finset.sum_congr rfl (fun π _ => ?_)
      rw [hdecomp hα (π 0) (π 1), hdecomp hβ (π 2) (π 3)]
      have hpull : ∀ (s A B : ℝ), (s * A) * B = A * (B * s) := fun _ _ _ => by ring
      rw [hpull, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p₁ _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q₁ _ => ?_)
      by_cases h1 : p₁ < q₁
      · simp only [h1, ↓reduceIte]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p₂ _ => ?_)
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q₂ _ => ?_)
        by_cases h2 : p₂ < q₂
        · simp only [h2, and_self, ↓reduceIte]; ring
        · simp only [h2, and_false, ↓reduceIte, zero_mul, mul_zero]
      · simp only [h1, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun q₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p₂ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun q₂ _ => ?_)
      by_cases h : p₁ < q₁ ∧ p₂ < q₂
      · simp only [h.1, h.2, and_self, ↓reduceIte]
        rw [← Finset.mul_sum]
        push_cast
        rfl
      · simp [h]
  rw [hsum]
  have hinner : ∀ p₁ q₁ p₂ q₂ : Fin 4,
      (if p₁ < q₁ ∧ p₂ < q₂ then
        α ![v p₁, v q₁] * β ![v p₂, v q₂] *
          ((∑ π : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign π : ℤ) * skew4 p₁ q₁ (π 0) (π 1) * skew4 p₂ q₂ (π 2) (π 3) : ℤ) : ℝ)
      else 0) =
      (if p₁ < q₁ ∧ p₂ < q₂ then
        α ![v p₁, v q₁] * β ![v p₂, v q₂] *
          ((if (p₁ = 0 ∧ q₁ = 1 ∧ p₂ = 2 ∧ q₂ = 3) ∨
               (p₁ = 0 ∧ q₁ = 3 ∧ p₂ = 1 ∧ q₂ = 2) ∨
               (p₁ = 1 ∧ q₁ = 2 ∧ p₂ = 0 ∧ q₂ = 3) ∨
               (p₁ = 2 ∧ q₁ = 3 ∧ p₂ = 0 ∧ q₂ = 1) then (4 : ℤ)
            else if (p₁ = 0 ∧ q₁ = 2 ∧ p₂ = 1 ∧ q₂ = 3) ∨
                    (p₁ = 1 ∧ q₁ = 3 ∧ p₂ = 0 ∧ q₂ = 2) then -4
            else 0 : ℤ) : ℝ)
      else 0) := by
    intro p₁ q₁ p₂ q₂
    by_cases h : p₁ < q₁ ∧ p₂ < q₂
    · simp only [h, perm4_skew_sum p₁ q₁ p₂ q₂ h.1 h.2]
    · simp [h]
  simp_rw [hinner, Fin.sum_univ_four]
  norm_num
  ring

/-- Explicit `3`-term Pfaffian formula for `(ω ∧ ω)(v₀, v₁, v₂, v₃)` of an alternating `2`-form. -/
lemma extPow2_two_alt {V : Type*} {ω : (Fin 2 → V) → ℝ}
    (hω : IsAltForm ω) (v : Fin 4 → V) :
    extPow2 ω 2 v =
      2 * (ω ![v 0, v 1] * ω ![v 2, v 3] -
           ω ![v 0, v 2] * ω ![v 1, v 3] +
           ω ![v 0, v 3] * ω ![v 1, v 2]) := by
  change castForm rfl (extWedge (extPow2 ω 1) ω) v = _
  rw [extPow2_one_alt hω]
  change extWedge ω ω v = _
  rw [extWedge_two_two_alt hω hω v]
  ring

private def blockSumEquiv (r s : ℕ) : Fin r ⊕ Fin s ≃ Fin (r + s) where
  toFun
    | Sum.inl i => Fin.castAdd s i
    | Sum.inr j => Fin.natAdd r j
  invFun x :=
    if h : x.val < r then Sum.inl ⟨x.val, h⟩
    else Sum.inr ⟨x.val - r, by omega⟩
  left_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr j => by
        have hnot : ¬ (r + j.val < r) := by omega
        simp [Fin.natAdd, hnot]
  right_inv x := by
    by_cases h : x.val < r
    · simp [h, Fin.castAdd]
    · simp only [h, ↓reduceDIte, Fin.natAdd]
      exact Fin.ext (by dsimp; omega)

/-- Block-support factorization of `extWedge` when `α` vanishes outside the first `r` indices. -/
lemma sum_perm_block_support {r s : ℕ}
    (F₁ : (Fin r → Fin (r + s)) → ℝ) (F₂ : (Fin s → Fin (r + s)) → ℝ)
    (hsupp : ∀ π : Equiv.Perm (Fin (r + s)),
      (∃ i : Fin r, r ≤ (π (Fin.castAdd s i)).val) → F₁ (π ∘ Fin.castAdd s) = 0) :
    (∑ π : Equiv.Perm (Fin (r + s)),
      ((Equiv.Perm.sign π : ℤ) : ℝ) * F₁ (π ∘ Fin.castAdd s) * F₂ (π ∘ Fin.natAdd r)) =
    (∑ τ₁ : Equiv.Perm (Fin r), ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) * F₁ (Fin.castAdd s ∘ τ₁)) *
    (∑ τ₂ : Equiv.Perm (Fin s), ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) * F₂ (Fin.natAdd r ∘ τ₂)) := by
  classical
  let P : Equiv.Perm (Fin (r + s)) → Prop :=
    fun π => ∀ i : Fin r, (π (Fin.castAdd s i)).val < r
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero : ∑ π ∈ Finset.univ.filter (fun π => ¬ P π),
      ((Equiv.Perm.sign π : ℤ) : ℝ) * F₁ (π ∘ Fin.castAdd s) * F₂ (π ∘ Fin.natAdd r) = 0 := by
    refine Finset.sum_eq_zero (fun π hπ => ?_)
    have hnot : ¬ P π := (Finset.mem_filter.mp hπ).2
    dsimp [P] at hnot
    push Not at hnot
    rw [hsupp π hnot]
    ring
  rw [hzero, add_zero, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let embed : Equiv.Perm (Fin r) × Equiv.Perm (Fin s) → Equiv.Perm (Fin (r + s)) :=
    fun p => (blockSumEquiv r s).permCongr (Equiv.Perm.sumCongr p.1 p.2)
  symm
  refine Finset.sum_bij (fun p _ => embed p)
    (fun p _ => ?_)
    (fun p₁ _ p₂ _ heq => ?_)
    (fun π hπ => ?_)
    (fun ⟨τ₁, τ₂⟩ _ => ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    change ((blockSumEquiv r s) ((Equiv.Perm.sumCongr p.1 p.2)
      ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inl i))))).val < r
    simp [blockSumEquiv, (p.1 i).isLt]
  · have h1 : Equiv.Perm.sumCongr p₁.1 p₁.2 = Equiv.Perm.sumCongr p₂.1 p₂.2 :=
      (Equiv.permCongr (blockSumEquiv r s)).injective heq
    refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun j => ?_)
    · have := Equiv.Perm.congr_fun h1 (Sum.inl i)
      simpa using this
    · have := Equiv.Perm.congr_fun h1 (Sum.inr j)
      simpa using this
  · have hP : ∀ i : Fin r, (π (Fin.castAdd s i)).val < r := (Finset.mem_filter.mp hπ).2
    let f₁ : Fin r → Fin r := fun i => ⟨(π (Fin.castAdd s i)).val, hP i⟩
    have hf₁_inj : Function.Injective f₁ := by
      intro i₁ i₂ h
      have hval : (f₁ i₁).val = (f₁ i₂).val := congrArg Fin.val h
      dsimp [f₁] at hval
      exact Fin.castAdd_injective r s (π.injective (Fin.ext hval))
    let τ₁ : Equiv.Perm (Fin r) := Equiv.ofBijective f₁ ((Finite.injective_iff_bijective).mp hf₁_inj)
    have hP₂ : ∀ j : Fin s, r ≤ (π (Fin.natAdd r j)).val := by
      intro j
      by_contra hlt
      push Not at hlt
      obtain ⟨i, hi⟩ := τ₁.surjective ⟨(π (Fin.natAdd r j)).val, hlt⟩
      have hval : (τ₁ i).val = (π (Fin.natAdd r j)).val := congrArg Fin.val hi
      change (π (Fin.castAdd s i)).val = (π (Fin.natAdd r j)).val at hval
      exact castAdd_ne_natAdd i j (π.injective (Fin.ext hval))
    let f₂ : Fin s → Fin s := fun j =>
      ⟨(π (Fin.natAdd r j)).val - r, by have := hP₂ j; omega⟩
    have hf₂_inj : Function.Injective f₂ := by
      intro j₁ j₂ h
      have hsub : (f₂ j₁).val = (f₂ j₂).val := congrArg Fin.val h
      dsimp [f₂] at hsub
      have hge1 := hP₂ j₁
      have hge2 := hP₂ j₂
      have hval : (π (Fin.natAdd r j₁)).val = (π (Fin.natAdd r j₂)).val := by omega
      exact Fin.natAdd_injective s r (π.injective (Fin.ext hval))
    let τ₂ : Equiv.Perm (Fin s) := Equiv.ofBijective f₂ ((Finite.injective_iff_bijective).mp hf₂_inj)
    refine ⟨(τ₁, τ₂), Finset.mem_univ _, ?_⟩
    ext x
    rcases (blockSumEquiv r s).surjective x with ⟨y, rfl⟩
    cases y with
    | inl i =>
        change ((blockSumEquiv r s) ((Equiv.Perm.sumCongr τ₁ τ₂)
          ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inl i))))).val =
          (π ((blockSumEquiv r s) (Sum.inl i))).val
        rw [Equiv.symm_apply_apply]
        dsimp [blockSumEquiv]
        exact rfl
    | inr j =>
        change ((blockSumEquiv r s) ((Equiv.Perm.sumCongr τ₁ τ₂)
          ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inr j))))).val =
          (π ((blockSumEquiv r s) (Sum.inr j))).val
        rw [Equiv.symm_apply_apply]
        dsimp [blockSumEquiv]
        have hge := hP₂ j
        change r + ((π (Fin.natAdd r j)).val - r) = (π (Fin.natAdd r j)).val
        omega
  · have hsign : Equiv.Perm.sign (embed (τ₁, τ₂)) =
        Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
      dsimp [embed]
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    have hc1 : embed (τ₁, τ₂) ∘ Fin.castAdd s = Fin.castAdd s ∘ τ₁ := by
      ext i
      change ((blockSumEquiv r s) ((Equiv.Perm.sumCongr τ₁ τ₂)
        ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inl i))))).val = _
      rw [Equiv.symm_apply_apply]
      rfl
    have hc2 : embed (τ₁, τ₂) ∘ Fin.natAdd r = Fin.natAdd r ∘ τ₂ := by
      ext j
      change ((blockSumEquiv r s) ((Equiv.Perm.sumCongr τ₁ τ₂)
        ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inr j))))).val = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hsign, hc1, hc2]
    push_cast
    ring

/-- Standard symplectic `2`-forms `ω₁, ω₂` on `ℝ⁸ = ℝ⁴ × ℝ⁴`. -/
def stdTh1R : (Fin 2 → (Fin 8 → ℝ)) → ℝ :=
  fun v => (v 0 0 * v 1 1 - v 0 1 * v 1 0) + (v 0 2 * v 1 3 - v 0 3 * v 1 2)

def stdTh2R : (Fin 2 → (Fin 8 → ℝ)) → ℝ :=
  fun v => (v 0 4 * v 1 5 - v 0 5 * v 1 4) + (v 0 6 * v 1 7 - v 0 7 * v 1 6)

def stdBasis8 : Fin 8 → (Fin 8 → ℝ) :=
  fun k => Pi.single k 1

lemma isAltForm_stdTh1R : IsAltForm stdTh1R := by
  intro v σ
  rcases perm_fin_two_cases σ with rfl | rfl
  · simp [stdTh1R]
  · rw [Equiv.Perm.sign_swap (by decide)]
    dsimp [stdTh1R]
    norm_num
    ring

lemma isAltForm_stdTh2R : IsAltForm stdTh2R := by
  intro v σ
  rcases perm_fin_two_cases σ with rfl | rfl
  · simp [stdTh2R]
  · rw [Equiv.Perm.sign_swap (by decide)]
    dsimp [stdTh2R]
    norm_num
    ring

lemma isRLinear_stdTh1R : IsKLinearInSlots ℝ (RingHom.id ℝ) stdTh1R where
  map_add_slot k v u₁ u₂ := by
    fin_cases k <;> { dsimp [stdTh1R]; simp; ring }
  map_smul_slot k v c u := by
    fin_cases k <;> { dsimp [stdTh1R]; simp; ring }

lemma isRLinear_stdTh2R : IsKLinearInSlots ℝ (RingHom.id ℝ) stdTh2R where
  map_add_slot k v u₁ u₂ := by
    fin_cases k <;> { dsimp [stdTh2R]; simp; ring }
  map_smul_slot k v c u := by
    fin_cases k <;> { dsimp [stdTh2R]; simp; ring }

def stdThetaMonomial (i j : ℕ) : (Fin (2 * (i + j)) → (Fin 8 → ℝ)) → ℝ :=
  castForm (by omega) (extWedge (extPow2 stdTh1R i) (extPow2 stdTh2R j))

lemma isAltForm_stdThetaMonomial (i j : ℕ) : IsAltForm (stdThetaMonomial i j) :=
  isAltForm_castForm _ (isAltForm_extWedge _ _)

lemma isRLinear_stdThetaMonomial (i j : ℕ) :
    IsKLinearInSlots ℝ (RingHom.id ℝ) (stdThetaMonomial i j) :=
  isKLinearInSlots_castForm (RingHom.id ℝ) _
    (isKLinearInSlots_extWedge (RingHom.id ℝ)
      (isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh1R i)
      (isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh2R j))

lemma stdTh1R_zero_of_ge_four {a b : Fin 8} (h : 4 ≤ a.val ∨ 4 ≤ b.val) :
    stdTh1R ![stdBasis8 a, stdBasis8 b] = 0 := by
  dsimp [stdTh1R, stdBasis8]
  fin_cases a <;> fin_cases b <;> simp at h ⊢

lemma stdVarpi0_eq_four : stdThetaMonomial 2 2 stdBasis8 = 4 := by
  change extWedge (extPow2 stdTh1R 2) (extPow2 stdTh2R 2) stdBasis8 = 4
  dsimp [extWedge]
  have hsupp : ∀ π : Equiv.Perm (Fin 8),
      (∃ i : Fin 4, 4 ≤ (π (Fin.castAdd 4 i)).val) →
      extPow2 stdTh1R 2 (stdBasis8 ∘ (π ∘ Fin.castAdd 4)) = 0 := by
    intro π ⟨i, hi⟩
    rw [extPow2_two_alt isAltForm_stdTh1R]
    have hc0 : Fin.castAdd 4 (0 : Fin 4) = 0 := rfl
    have hc1 : Fin.castAdd 4 (1 : Fin 4) = 1 := rfl
    have hc2 : Fin.castAdd 4 (2 : Fin 4) = 2 := rfl
    have hc3 : Fin.castAdd 4 (3 : Fin 4) = 3 := rfl
    dsimp only [Function.comp_apply]
    rw [hc0, hc1, hc2, hc3]
    fin_cases i
    · dsimp [Fin.castAdd] at hi
      rw [stdTh1R_zero_of_ge_four (Or.inl hi), stdTh1R_zero_of_ge_four (Or.inl hi),
        stdTh1R_zero_of_ge_four (Or.inl hi)]; ring
    · dsimp [Fin.castAdd] at hi
      rw [stdTh1R_zero_of_ge_four (Or.inr hi), stdTh1R_zero_of_ge_four (Or.inl hi),
        stdTh1R_zero_of_ge_four (Or.inl hi)]; ring
    · dsimp [Fin.castAdd] at hi
      rw [stdTh1R_zero_of_ge_four (Or.inr hi), stdTh1R_zero_of_ge_four (Or.inr hi),
        stdTh1R_zero_of_ge_four (Or.inl hi)]; ring
    · dsimp [Fin.castAdd] at hi
      rw [stdTh1R_zero_of_ge_four (Or.inr hi), stdTh1R_zero_of_ge_four (Or.inr hi),
        stdTh1R_zero_of_ge_four (Or.inr hi)]; ring
  have hsum := sum_perm_block_support
    (r := 4) (s := 4)
    (fun f => extPow2 stdTh1R 2 (stdBasis8 ∘ f))
    (fun g => extPow2 stdTh2R 2 (stdBasis8 ∘ g))
    hsupp
  change ((Nat.factorial 4 * Nat.factorial 4 : ℕ) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Fin 8),
        ((Equiv.Perm.sign π : ℤ) : ℝ) *
          extPow2 stdTh1R 2 (stdBasis8 ∘ (π ∘ Fin.castAdd 4)) *
          extPow2 stdTh2R 2 (stdBasis8 ∘ (π ∘ Fin.natAdd 4))) = 4
  rw [hsum]
  have hv1 : extPow2 stdTh1R 2 (stdBasis8 ∘ Fin.castAdd 4) = 2 := by
    rw [extPow2_two_alt isAltForm_stdTh1R]
    dsimp [stdTh1R, stdBasis8]
    norm_num
  have hv2 : extPow2 stdTh2R 2 (stdBasis8 ∘ Fin.natAdd 4) = 2 := by
    rw [extPow2_two_alt isAltForm_stdTh2R]
    dsimp [stdTh2R, stdBasis8]
    norm_num
  have hs1 : ∑ τ₁ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) * extPow2 stdTh1R 2 (stdBasis8 ∘ (Fin.castAdd 4 ∘ τ₁)) =
      24 * 2 := by
    have hterm : ∀ τ₁ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) * extPow2 stdTh1R 2 (stdBasis8 ∘ (Fin.castAdd 4 ∘ τ₁)) = 2 := by
      intro τ₁
      change ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) *
        extPow2 stdTh1R 2 ((stdBasis8 ∘ Fin.castAdd 4) ∘ τ₁) = 2
      rw [isAltForm_extPow2 stdTh1R 2 _ τ₁, hv1]
      have hsq : ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) * ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ₁) with h | h <;> simp [h]
      linear_combination 2 * hsq
    simp_rw [hterm]
    have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    simp [Finset.sum_const, Finset.card_univ, hcard]
  have hs2 : ∑ τ₂ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) * extPow2 stdTh2R 2 (stdBasis8 ∘ (Fin.natAdd 4 ∘ τ₂)) =
      24 * 2 := by
    have hterm : ∀ τ₂ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) * extPow2 stdTh2R 2 (stdBasis8 ∘ (Fin.natAdd 4 ∘ τ₂)) = 2 := by
      intro τ₂
      change ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) *
        extPow2 stdTh2R 2 ((stdBasis8 ∘ Fin.natAdd 4) ∘ τ₂) = 2
      rw [isAltForm_extPow2 stdTh2R 2 _ τ₂, hv2]
      have hsq : ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) * ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ₂) with h | h <;> simp [h]
      linear_combination 2 * hsq
    simp_rw [hterm]
    have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    simp [Finset.sum_const, Finset.card_univ, hcard]
  rw [hs1, hs2]
  have hfac : Nat.factorial 4 = 24 := by decide
  rw [hfac]
  norm_num

/-- Determinant of an `8 × 8` block-diagonal matrix of four `2 × 2` blocks `(0,1), (2,3), (4,5), (6,7)`. -/
lemma det_four_two_by_two_blocks (D : Matrix (Fin 8) (Fin 8) ℝ)
    (hblock : ∀ i j : Fin 8, i.val / 2 ≠ j.val / 2 → D i j = 0) :
    D.det =
      (D 0 0 * D 1 1 - D 0 1 * D 1 0) *
      (D 2 2 * D 3 3 - D 2 3 * D 3 2) *
      (D 4 4 * D 5 5 - D 4 5 * D 5 4) *
      (D 6 6 * D 7 7 - D 6 7 * D 7 6) := by
  classical
  rw [Matrix.det_apply]
  let P : Equiv.Perm (Fin 8) → Prop := fun σ => ∀ i : Fin 8, (σ i).val / 2 = i.val / 2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero : ∑ σ ∈ Finset.univ.filter (fun σ => ¬ P σ),
      Equiv.Perm.sign σ • ∏ i : Fin 8, D (σ i) i = 0 := by
    refine Finset.sum_eq_zero (fun σ hσ => ?_)
    have hnot : ¬ P σ := (Finset.mem_filter.mp hσ).2
    dsimp [P] at hnot
    push Not at hnot
    rcases hnot with ⟨i₀, hi₀⟩
    have hprod0 : (∏ i : Fin 8, D (σ i) i) = 0 :=
      Finset.prod_eq_zero (i := i₀) (Finset.mem_univ i₀) (hblock (σ i₀) i₀ hi₀)
    rw [hprod0, smul_zero]
  rw [hzero, add_zero]
  let mkPerm : (Bool × Bool × Bool × Bool) → Equiv.Perm (Fin 8) :=
    fun ⟨b0, b1, b2, b3⟩ =>
      (if b0 then Equiv.swap 0 1 else 1) *
      (if b1 then Equiv.swap 2 3 else 1) *
      (if b2 then Equiv.swap 4 5 else 1) *
      (if b3 then Equiv.swap 6 7 else 1)
  have hsigns : ∀ b0 b1 b2 b3 : Bool,
      (Equiv.Perm.sign (mkPerm (b0, b1, b2, b3)) : ℤ) =
        (if b0 then -1 else 1) * (if b1 then -1 else 1) *
        (if b2 then -1 else 1) * (if b3 then -1 else 1) := by
    decide
  have happ : ∀ (b0 b1 b2 b3 : Bool) (i : Fin 8),
      mkPerm (b0, b1, b2, b3) i =
        if i = 0 then (if b0 then 1 else 0)
        else if i = 1 then (if b0 then 0 else 1)
        else if i = 2 then (if b1 then 3 else 2)
        else if i = 3 then (if b1 then 2 else 3)
        else if i = 4 then (if b2 then 5 else 4)
        else if i = 5 then (if b2 then 4 else 5)
        else if i = 6 then (if b3 then 7 else 6)
        else (if b3 then 6 else 7) := by
    decide
  have hbij : Finset.univ.filter P = Finset.image mkPerm Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hP
      let b0 : Bool := decide (σ 0 = 1)
      let b1 : Bool := decide (σ 2 = 3)
      let b2 : Bool := decide (σ 4 = 5)
      let b3 : Bool := decide (σ 6 = 7)
      refine ⟨(b0, b1, b2, b3), ?_⟩
      have h0 : (σ 0).val / 2 = 0 := hP 0
      have h1 : (σ 1).val / 2 = 0 := hP 1
      have h2 : (σ 2).val / 2 = 1 := hP 2
      have h3 : (σ 3).val / 2 = 1 := hP 3
      have h4 : (σ 4).val / 2 = 2 := hP 4
      have h5 : (σ 5).val / 2 = 2 := hP 5
      have h6 : (σ 6).val / 2 = 3 := hP 6
      have h7 : (σ 7).val / 2 = 3 := hP 7
      have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      have hne23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
      have hne45 : σ 4 ≠ σ 5 := σ.injective.ne (by decide)
      have hne67 : σ 6 ≠ σ 7 := σ.injective.ne (by decide)
      ext k
      rw [happ]
      fin_cases k
      · dsimp [b0]
        have : (σ 0).val = 0 ∨ (σ 0).val = 1 := by omega
        rcases this with hs | hs
        · have hs' : σ 0 = 0 := Fin.ext hs; simp [hs']
        · have hs' : σ 0 = 1 := Fin.ext hs; simp [hs']
      · dsimp [b0]
        have : ((σ 0).val = 0 ∧ (σ 1).val = 1) ∨ ((σ 0).val = 1 ∧ (σ 1).val = 0) := by
          have : (σ 0).val ≠ (σ 1).val := fun h => hne01 (Fin.ext h)
          omega
        rcases this with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
        · have h0' : σ 0 = 0 := Fin.ext hs0; have h1' : σ 1 = 1 := Fin.ext hs1; simp [h0', h1']
        · have h0' : σ 0 = 1 := Fin.ext hs0; have h1' : σ 1 = 0 := Fin.ext hs1; simp [h0', h1']
      · dsimp [b1]
        have : (σ 2).val = 2 ∨ (σ 2).val = 3 := by omega
        rcases this with hs | hs
        · have hs' : σ 2 = 2 := Fin.ext hs; simp [hs']
        · have hs' : σ 2 = 3 := Fin.ext hs; simp [hs']
      · dsimp [b1]
        have : ((σ 2).val = 2 ∧ (σ 3).val = 3) ∨ ((σ 2).val = 3 ∧ (σ 3).val = 2) := by
          have : (σ 2).val ≠ (σ 3).val := fun h => hne23 (Fin.ext h)
          omega
        rcases this with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
        · have h0' : σ 2 = 2 := Fin.ext hs0; have h1' : σ 3 = 3 := Fin.ext hs1; simp [h0', h1']
        · have h0' : σ 2 = 3 := Fin.ext hs0; have h1' : σ 3 = 2 := Fin.ext hs1; simp [h0', h1']
      · dsimp [b2]
        have : (σ 4).val = 4 ∨ (σ 4).val = 5 := by omega
        rcases this with hs | hs
        · have hs' : σ 4 = 4 := Fin.ext hs; simp [hs']
        · have hs' : σ 4 = 5 := Fin.ext hs; simp [hs']
      · dsimp [b2]
        have : ((σ 4).val = 4 ∧ (σ 5).val = 5) ∨ ((σ 4).val = 5 ∧ (σ 5).val = 4) := by
          have : (σ 4).val ≠ (σ 5).val := fun h => hne45 (Fin.ext h)
          omega
        rcases this with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
        · have h0' : σ 4 = 4 := Fin.ext hs0; have h1' : σ 5 = 5 := Fin.ext hs1; simp [h0', h1']
        · have h0' : σ 4 = 5 := Fin.ext hs0; have h1' : σ 5 = 4 := Fin.ext hs1; simp [h0', h1']
      · dsimp [b3]
        have : (σ 6).val = 6 ∨ (σ 6).val = 7 := by omega
        rcases this with hs | hs
        · have hs' : σ 6 = 6 := Fin.ext hs; simp [hs']
        · have hs' : σ 6 = 7 := Fin.ext hs; simp [hs']
      · dsimp [b3]
        have : ((σ 6).val = 6 ∧ (σ 7).val = 7) ∨ ((σ 6).val = 7 ∧ (σ 7).val = 6) := by
          have : (σ 6).val ≠ (σ 7).val := fun h => hne67 (Fin.ext h)
          omega
        rcases this with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
        · have h0' : σ 6 = 6 := Fin.ext hs0; have h1' : σ 7 = 7 := Fin.ext hs1; simp [h0', h1']
        · have h0' : σ 6 = 7 := Fin.ext hs0; have h1' : σ 7 = 6 := Fin.ext hs1; simp [h0', h1']
    · rintro ⟨⟨b0, b1, b2, b3⟩, rfl⟩
      intro i
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> fin_cases i <;> decide
  have hinj : ∀ p₁ p₂ : Bool × Bool × Bool × Bool, mkPerm p₁ = mkPerm p₂ → p₁ = p₂ := by
    decide
  rw [hbij, Finset.sum_image (fun p₁ _ p₂ _ h => hinj p₁ p₂ h)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_eight,
    Units.smul_def, zsmul_eq_mul]
  simp_rw [hsigns, happ]
  simp only [↓reduceIte]
  norm_num
  ring

end StandardR8Model

section VolumeFormula

variable {F : Type*} [Field F] [NumberField F]

/-- Rescale an orthogonal symplectic quadruple `Q` to a unit quadruple `(e₁, s⁻¹ f₁, e₂, t⁻¹ f₂)`. -/
def unitizeQuadruple {E : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F}
    (Q : OrthogSympQuadruple E) : OrthogSympQuadruple E where
  e₁ := Q.e₁
  f₁ := (E Q.e₁ Q.f₁)⁻¹ • Q.f₁
  e₂ := Q.e₂
  f₂ := (E Q.e₂ Q.f₂)⁻¹ • Q.f₂
  s_ne := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ Q.s_ne]; exact one_ne_zero
  t_ne := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ Q.t_ne]; exact one_ne_zero
  e₁_e₂ := Q.e₁_e₂
  e₁_f₂ := by rw [map_smul, smul_eq_mul, Q.e₁_f₂, mul_zero]
  f₁_e₂ := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Q.f₁_e₂, mul_zero]
  f₁_f₂ := by rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, Q.f₁_f₂,
    mul_zero, mul_zero]

lemma unitizeQuadruple_pairings {E : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F}
    (Q : OrthogSympQuadruple E) :
    E (unitizeQuadruple Q).e₁ (unitizeQuadruple Q).f₁ = 1 ∧
    E (unitizeQuadruple Q).e₂ (unitizeQuadruple Q).f₂ = 1 := by
  dsimp [unitizeQuadruple]
  exact ⟨by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ Q.s_ne],
    by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ Q.t_ne]⟩

/-- Real-coordinate embedding `F⁴ → ℝ⁸` associated to a unit orthogonal symplectic quadruple `Q₀`. -/
def stdEmbed (L : RMFourfoldLattice F) (Q₀ : OrthogSympQuadruple L.E)
    (u : Fin 4 → F) : Fin 8 → ℝ :=
  fun col =>
    if h : col.val < 4 then
      L.σ₁ ((Q₀.fBasis L.E_alt).repr u ⟨col.val, h⟩)
    else
      L.σ₂ ((Q₀.fBasis L.E_alt).repr u ⟨col.val - 4, by omega⟩)

lemma stdEmbed_add (L : RMFourfoldLattice F) (Q₀ : OrthogSympQuadruple L.E)
    (u w : Fin 4 → F) :
    stdEmbed L Q₀ (u + w) = stdEmbed L Q₀ u + stdEmbed L Q₀ w := by
  ext col
  dsimp [stdEmbed]
  split_ifs <;> simp [map_add]

lemma stdEmbed_rat_smul (L : RMFourfoldLattice F) (Q₀ : OrthogSympQuadruple L.E)
    (q : ℚ) (u : Fin 4 → F) :
    stdEmbed L Q₀ (q • u) = (q : ℝ) • stdEmbed L Q₀ u := by
  have hqu : q • u = (algebraMap ℚ F q) • u := by ext r; simp [Algebra.smul_def]
  ext col
  rw [hqu]
  dsimp [stdEmbed]
  split_ifs <;> simp [map_smul, smul_eq_mul, map_mul]

lemma E_eq_unit_symp_coords (L : RMFourfoldLattice F) (Q₀ : OrthogSympQuadruple L.E)
    (hs1 : L.E Q₀.e₁ Q₀.f₁ = 1) (ht1 : L.E Q₀.e₂ Q₀.f₂ = 1)
    (u w : Fin 4 → F) :
    let bF := Q₀.fBasis L.E_alt
    L.E u w =
      (bF.repr u 0 * bF.repr w 1 - bF.repr u 1 * bF.repr w 0) +
      (bF.repr u 2 * bF.repr w 3 - bF.repr u 3 * bF.repr w 2) := by
  intro bF
  have hu : u = bF.repr u 0 • Q₀.e₁ + bF.repr u 1 • Q₀.f₁ +
      bF.repr u 2 • Q₀.e₂ + bF.repr u 3 • Q₀.f₂ := by
    have hs := bF.sum_repr u
    rw [Fin.sum_univ_four] at hs
    have h0 : bF 0 = Q₀.e₁ := by simp [bF, OrthogSympQuadruple.fBasis]
    have h1 : bF 1 = Q₀.f₁ := by simp [bF, OrthogSympQuadruple.fBasis]
    have h2 : bF 2 = Q₀.e₂ := by simp [bF, OrthogSympQuadruple.fBasis]
    have h3 : bF 3 = Q₀.f₂ := by simp [bF, OrthogSympQuadruple.fBasis]
    rw [h0, h1, h2, h3] at hs
    simpa [add_assoc] using hs.symm
  have hw : w = bF.repr w 0 • Q₀.e₁ + bF.repr w 1 • Q₀.f₁ +
      bF.repr w 2 • Q₀.e₂ + bF.repr w 3 • Q₀.f₂ := by
    have hs := bF.sum_repr w
    rw [Fin.sum_univ_four] at hs
    have h0 : bF 0 = Q₀.e₁ := by simp [bF, OrthogSympQuadruple.fBasis]
    have h1 : bF 1 = Q₀.f₁ := by simp [bF, OrthogSympQuadruple.fBasis]
    have h2 : bF 2 = Q₀.e₂ := by simp [bF, OrthogSympQuadruple.fBasis]
    have h3 : bF 3 = Q₀.f₂ := by simp [bF, OrthogSympQuadruple.fBasis]
    rw [h0, h1, h2, h3] at hs
    simpa [add_assoc] using hs.symm
  have hfe1 : L.E Q₀.f₁ Q₀.e₁ = -1 := by rw [altForm_skew L.E L.E_alt, hs1]
  have hfe2 : L.E Q₀.f₂ Q₀.e₂ = -1 := by rw [altForm_skew L.E L.E_alt, ht1]
  have he2e1 : L.E Q₀.e₂ Q₀.e₁ = 0 := by rw [altForm_skew L.E L.E_alt, Q₀.e₁_e₂, neg_zero]
  have hf2e1 : L.E Q₀.f₂ Q₀.e₁ = 0 := by rw [altForm_skew L.E L.E_alt, Q₀.e₁_f₂, neg_zero]
  have he2f1 : L.E Q₀.e₂ Q₀.f₁ = 0 := by rw [altForm_skew L.E L.E_alt, Q₀.f₁_e₂, neg_zero]
  have hf2f1 : L.E Q₀.f₂ Q₀.f₁ = 0 := by rw [altForm_skew L.E L.E_alt, Q₀.f₁_f₂, neg_zero]
  conv_lhs => rw [hu, hw]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    L.E_alt, hs1, ht1, hfe1, hfe2, Q₀.e₁_e₂, Q₀.e₁_f₂, Q₀.f₁_e₂, Q₀.f₁_f₂,
    he2e1, hf2e1, he2f1, hf2f1]
  ring

lemma theta₁_eq_stdTh1R (L : RMFourfoldLattice F) (Q₀ : OrthogSympQuadruple L.E)
    (hs1 : L.E Q₀.e₁ Q₀.f₁ = 1) (ht1 : L.E Q₀.e₂ Q₀.f₂ = 1)
    (v : Fin 2 → (Fin 4 → F)) :
    L.theta₁ v = stdTh1R (stdEmbed L Q₀ ∘ v) := by
  dsimp [RMFourfoldLattice.theta₁, stdTh1R, stdEmbed]
  rw [E_eq_unit_symp_coords L Q₀ hs1 ht1 (v 0) (v 1)]
  simp [map_add, map_sub, map_mul]

lemma theta₂_eq_stdTh2R (L : RMFourfoldLattice F) (Q₀ : OrthogSympQuadruple L.E)
    (hs1 : L.E Q₀.e₁ Q₀.f₁ = 1) (ht1 : L.E Q₀.e₂ Q₀.f₂ = 1)
    (v : Fin 2 → (Fin 4 → F)) :
    L.theta₂ v = stdTh2R (stdEmbed L Q₀ ∘ v) := by
  dsimp [RMFourfoldLattice.theta₂, stdTh2R, stdEmbed]
  rw [E_eq_unit_symp_coords L Q₀ hs1 ht1 (v 0) (v 1)]
  simp [map_add, map_sub, map_mul]

private lemma extWedge_comp_pullback {V W : Type*} (Φ : V → W) {r s : ℕ}
    {α : (Fin r → V) → ℝ} {α' : (Fin r → W) → ℝ}
    {β : (Fin s → V) → ℝ} {β' : (Fin s → W) → ℝ}
    (hα : ∀ v, α v = α' (Φ ∘ v)) (hβ : ∀ v, β v = β' (Φ ∘ v))
    (v : Fin (r + s) → V) :
    extWedge α β v = extWedge α' β' (Φ ∘ v) := by
  dsimp [extWedge]
  congr 1
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [hα, hβ]
  rfl

private lemma extPow2_comp_pullback {V W : Type*} (Φ : V → W)
    {ω : (Fin 2 → V) → ℝ} {ω' : (Fin 2 → W) → ℝ}
    (hω : ∀ v, ω v = ω' (Φ ∘ v)) :
    ∀ (i : ℕ) (v : Fin (2 * i) → V), extPow2 ω i v = extPow2 ω' i (Φ ∘ v)
  | 0, _ => rfl
  | i + 1, v => by
      dsimp [extPow2, castForm]
      exact extWedge_comp_pullback Φ (extPow2_comp_pullback Φ hω i) hω _

lemma thetaMonomial_eq_std (L : RMFourfoldLattice F) (Q₀ : OrthogSympQuadruple L.E)
    (hs1 : L.E Q₀.e₁ Q₀.f₁ = 1) (ht1 : L.E Q₀.e₂ Q₀.f₂ = 1)
    (i j : ℕ) (v : Fin (2 * (i + j)) → (Fin 4 → F)) :
    L.thetaMonomial i j v = stdThetaMonomial i j (stdEmbed L Q₀ ∘ v) := by
  dsimp [RMFourfoldLattice.thetaMonomial, stdThetaMonomial, castForm]
  exact extWedge_comp_pullback (stdEmbed L Q₀)
    (extPow2_comp_pullback (stdEmbed L Q₀) (theta₁_eq_stdTh1R L Q₀ hs1 ht1) i)
    (extPow2_comp_pullback (stdEmbed L Q₀) (theta₂_eq_stdTh2R L Q₀ hs1 ht1) j) _

/-- `8 × 8` real basis matrix `B_ℝ` whose `i`-th row is `stdEmbed L Q₀ (L.basisVec i)`. -/
def stdBasisMatrix (L : RMFourfoldLattice F) (Q₀ : OrthogSympQuadruple L.E) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i col => stdEmbed L Q₀ (L.basisVec i) col

lemma stdEmbed_basisVec_eq_sum (L : RMFourfoldLattice F) (Q₀ : OrthogSympQuadruple L.E)
    (i : Fin 8) :
    stdEmbed L Q₀ (L.basisVec i) =
      ∑ col : Fin 8, stdBasisMatrix L Q₀ i col • stdBasis8 col := by
  ext c
  simp [stdBasisMatrix, stdBasis8, Pi.single_apply]

lemma varpi_eq_four_mul_stdBasisMatrix_det (L : RMFourfoldLattice F)
    (Q₀ : OrthogSympQuadruple L.E)
    (hs1 : L.E Q₀.e₁ Q₀.f₁ = 1) (ht1 : L.E Q₀.e₂ Q₀.f₂ = 1) :
    L.varpi = 4 * (stdBasisMatrix L Q₀).det := by
  dsimp [RMFourfoldLattice.varpi]
  rw [thetaMonomial_eq_std L Q₀ hs1 ht1 2 2 L.basisVec]
  have hcomp : stdEmbed L Q₀ ∘ L.basisVec =
      (fun i : Fin 8 => ∑ col : Fin 8, stdBasisMatrix L Q₀ i col • stdBasis8 col) := by
    ext i c
    exact congrFun (stdEmbed_basisVec_eq_sum L Q₀ i) c
  rw [hcomp,
    (isRLinear_stdThetaMonomial 2 2).eval_matrix_mul (isAltForm_stdThetaMonomial 2 2),
    stdVarpi0_eq_four]
  dsimp
  ring

private def colPerm8 : Equiv.Perm (Fin 8) :=
  (Equiv.swap 1 2 * Equiv.swap 1 4) * (Equiv.swap 3 6 * Equiv.swap 3 5)

private lemma colPerm8_sign : Equiv.Perm.sign colPerm8 = 1 := by decide

private lemma colPerm8_vals :
    colPerm8 0 = 0 ∧ colPerm8 1 = 4 ∧ colPerm8 2 = 1 ∧ colPerm8 3 = 5 ∧
    colPerm8 4 = 2 ∧ colPerm8 5 = 6 ∧ colPerm8 6 = 3 ∧ colPerm8 7 = 7 := by
  decide

/-- **Exact Volume Formula on Any Orthogonal Symplectic Quadruple**:
For any `ℤ`-basis `b = ![1, ω]` of `𝓞_F`, any orthogonal symplectic quadruple
`Q = (e₁, f₁, e₂, f₂)` of `(F⁴, L.E)`, and `b8 = Q.ratBasis L.E_alt bQ`,
`L.varpi = 4 * ((NumberField.discr F : ℚ) ^ 2 * qNorm (L.E Q.e₁ Q.f₁) * qNorm (L.E Q.e₂ Q.f₂) * M_Q.det : ℚ)`. -/
theorem varpi_eq_four_mul_orthogSymp_det (L : RMFourfoldLattice F)
    (b : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers F)) (hb0 : b 0 = 1)
    (Q : OrthogSympQuadruple L.E) :
    let bQ := ratBasisOfIntBasis L.finrank_eq_two b
    let b8 := Q.ratBasis L.E_alt bQ
    let M_Q : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i k => b8.repr (L.basisVec i) k
    L.varpi =
      4 * (((NumberField.discr F : ℚ) ^ 2 *
        qNorm (L.E Q.e₁ Q.f₁) * qNorm (L.E Q.e₂ Q.f₂) * M_Q.det : ℚ) : ℝ) := by
  intro bQ b8 M_Q
  let Q₀ := unitizeQuadruple Q
  obtain ⟨hs1, ht1⟩ := unitizeQuadruple_pairings Q
  rw [varpi_eq_four_mul_stdBasisMatrix_det L Q₀ hs1 ht1]
  let B_b8 : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun k col => stdEmbed L Q₀ (b8 k) col
  have hmat_mul : stdBasisMatrix L Q₀ = (M_Q.map Rat.cast) * B_b8 := by
    ext i col
    dsimp [stdBasisMatrix, B_b8, M_Q]
    rw [Matrix.mul_apply]
    have hvec : L.basisVec i = ∑ k : Fin 8, (b8.repr (L.basisVec i) k) • b8 k :=
      (b8.sum_repr (L.basisVec i)).symm
    conv_lhs => rw [hvec]
    have hlin : ∀ s : Finset (Fin 8),
        stdEmbed L Q₀ (∑ k ∈ s, (b8.repr (L.basisVec i) k) • b8 k) col =
          ∑ k ∈ s, (b8.repr (L.basisVec i) k : ℝ) * stdEmbed L Q₀ (b8 k) col := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          have h0 : stdEmbed L Q₀ 0 = 0 := by
            have := stdEmbed_rat_smul L Q₀ 0 0
            simpa using this
          simp [h0]
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, stdEmbed_add, stdEmbed_rat_smul]
          simp [ih]
    exact hlin Finset.univ
  rw [hmat_mul, Matrix.det_mul]
  have hM_det : (M_Q.map Rat.cast).det = (M_Q.det : ℝ) := by
    simpa using (RingHom.map_det (Rat.castHom ℝ) M_Q).symm
  let D : Matrix (Fin 8) (Fin 8) ℝ := B_b8.submatrix id colPerm8
  have hD_det : D.det = B_b8.det := by
    have hsub : D = B_b8 * ((1 : Matrix (Fin 8) (Fin 8) ℝ).submatrix id colPerm8) := by
      ext i j
      rw [Matrix.mul_apply]
      simp [D, Matrix.one_apply]
    rw [hsub, Matrix.det_mul]
    have hperm_det : ((1 : Matrix (Fin 8) (Fin 8) ℝ).submatrix id colPerm8).det = 1 := by
      rw [Matrix.det_apply]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ colPerm8)]
      have hrest : ∑ σ ∈ Finset.univ.erase colPerm8,
          Equiv.Perm.sign σ • ∏ i : Fin 8,
            ((1 : Matrix (Fin 8) (Fin 8) ℝ).submatrix id colPerm8) (σ i) i = 0 := by
        refine Finset.sum_eq_zero (fun σ hσ => ?_)
        have hne : σ ≠ colPerm8 := (Finset.mem_erase.mp hσ).1
        have hex : ∃ i₀ : Fin 8, σ i₀ ≠ colPerm8 i₀ := by
          by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hp0 : (∏ i : Fin 8,
            ((1 : Matrix (Fin 8) (Fin 8) ℝ).submatrix id colPerm8) (σ i) i) = 0 := by
          refine Finset.prod_eq_zero (i := i₀) (Finset.mem_univ i₀) ?_
          simp [Matrix.submatrix_apply, hi₀]
        rw [hp0, smul_zero]
      rw [hrest, add_zero, colPerm8_sign, one_smul]
      refine Finset.prod_eq_one (fun i _ => ?_)
      simp [Matrix.submatrix_apply, Matrix.one_apply]
    rw [hperm_det, mul_one]
  let s_val : F := L.E Q.e₁ Q.f₁
  let t_val : F := L.E Q.e₂ Q.f₂
  let ω_F : F := (b 1 : F)
  have hbQ0 : bQ 0 = 1 := by simp [bQ, ratBasisOfIntBasis, hb0]
  have hbQ1 : bQ 1 = ω_F := by simp [bQ, ratBasisOfIntBasis, ω_F]
  have hf_repr : ∀ (x : F) (r : Fin 4),
      let w : Fin 4 → F := x • (Q.fBasis L.E_alt r)
      (Q₀.fBasis L.E_alt).repr w 0 = (if r = 0 then x else 0) ∧
      (Q₀.fBasis L.E_alt).repr w 1 = (if r = 1 then x * s_val else 0) ∧
      (Q₀.fBasis L.E_alt).repr w 2 = (if r = 2 then x else 0) ∧
      (Q₀.fBasis L.E_alt).repr w 3 = (if r = 3 then x * t_val else 0) := by
    intro x r
    dsimp
    obtain ⟨hr0, hr1, hr2, hr3⟩ := Q₀.fBasis_repr L.E_alt (x • Q.fBasis L.E_alt r)
    have hs1' : L.E Q₀.e₁ Q₀.f₁ = 1 := hs1
    have ht1' : L.E Q₀.e₂ Q₀.f₂ = 1 := ht1
    rw [hs1', inv_one] at hr0 hr1
    rw [ht1', inv_one] at hr2 hr3
    rw [hr0, hr1, hr2, hr3]
    dsimp [Q₀, unitizeQuadruple]
    have hfe1 : L.E Q.f₁ Q.e₁ = -s_val := by rw [altForm_skew L.E L.E_alt]
    have hfe2 : L.E Q.f₂ Q.e₂ = -t_val := by rw [altForm_skew L.E L.E_alt]
    have he2e1 : L.E Q.e₂ Q.e₁ = 0 := by rw [altForm_skew L.E L.E_alt, Q.e₁_e₂, neg_zero]
    have hf2e1 : L.E Q.f₂ Q.e₁ = 0 := by rw [altForm_skew L.E L.E_alt, Q.e₁_f₂, neg_zero]
    have he2f1 : L.E Q.e₂ Q.f₁ = 0 := by rw [altForm_skew L.E L.E_alt, Q.f₁_e₂, neg_zero]
    have hf2f1 : L.E Q.f₂ Q.f₁ = 0 := by rw [altForm_skew L.E L.E_alt, Q.f₁_f₂, neg_zero]
    fin_cases r
    · simp [OrthogSympQuadruple.fBasis, map_smul, LinearMap.smul_apply, smul_eq_mul, L.E_alt,
        Q.e₁_e₂, Q.e₁_f₂]
      exact by field_simp [Q.s_ne]
    · simp [OrthogSympQuadruple.fBasis, map_smul, LinearMap.smul_apply, smul_eq_mul, L.E_alt,
        Q.f₁_e₂, Q.f₁_f₂, hfe1, s_val]
    · simp [OrthogSympQuadruple.fBasis, map_smul, LinearMap.smul_apply, smul_eq_mul, L.E_alt,
        he2e1, he2f1]
      exact by field_simp [Q.t_ne]
    · simp [OrthogSympQuadruple.fBasis, map_smul, LinearMap.smul_apply, smul_eq_mul, L.E_alt,
        hf2e1, hf2f1, hfe2, t_val]
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := colPerm8_vals
  have hD_block : ∀ i j : Fin 8, i.val / 2 ≠ j.val / 2 → D i j = 0 := by
    intro i j hij
    change stdEmbed L Q₀ (b8 i) (colPerm8 j) = 0
    rw [Q.ratBasis_apply L.E_alt bQ i]
    obtain ⟨r0, r1, r2, r3⟩ := hf_repr (bQ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) ⟨i.val / 2, by omega⟩
    fin_cases j
    · change stdEmbed L Q₀ _ (colPerm8 0) = 0; rw [hc0]; dsimp [stdEmbed]; rw [r0]
      have : (⟨i.val / 2, by omega⟩ : Fin 4) ≠ 0 := fun h => hij (by simpa using congrArg Fin.val h)
      simp [this]
    · change stdEmbed L Q₀ _ (colPerm8 1) = 0; rw [hc1]; dsimp [stdEmbed]; rw [r0]
      have : (⟨i.val / 2, by omega⟩ : Fin 4) ≠ 0 := fun h => hij (by simpa using congrArg Fin.val h)
      simp [this]
    · change stdEmbed L Q₀ _ (colPerm8 2) = 0; rw [hc2]; dsimp [stdEmbed]; rw [r1]
      have : (⟨i.val / 2, by omega⟩ : Fin 4) ≠ 1 := fun h => hij (by simpa using congrArg Fin.val h)
      simp [this]
    · change stdEmbed L Q₀ _ (colPerm8 3) = 0; rw [hc3]; dsimp [stdEmbed]; rw [r1]
      have : (⟨i.val / 2, by omega⟩ : Fin 4) ≠ 1 := fun h => hij (by simpa using congrArg Fin.val h)
      simp [this]
    · change stdEmbed L Q₀ _ (colPerm8 4) = 0; rw [hc4]; dsimp [stdEmbed]; rw [r2]
      have : (⟨i.val / 2, by omega⟩ : Fin 4) ≠ 2 := fun h => hij (by simpa using congrArg Fin.val h)
      simp [this]
    · change stdEmbed L Q₀ _ (colPerm8 5) = 0; rw [hc5]; dsimp [stdEmbed]; rw [r2]
      have : (⟨i.val / 2, by omega⟩ : Fin 4) ≠ 2 := fun h => hij (by simpa using congrArg Fin.val h)
      simp [this]
    · change stdEmbed L Q₀ _ (colPerm8 6) = 0; rw [hc6]; dsimp [stdEmbed]; rw [r3]
      have : (⟨i.val / 2, by omega⟩ : Fin 4) ≠ 3 := fun h => hij (by simpa using congrArg Fin.val h)
      simp [this]
    · change stdEmbed L Q₀ _ (colPerm8 7) = 0; rw [hc7]; dsimp [stdEmbed]; rw [r3]
      have : (⟨i.val / 2, by omega⟩ : Fin 4) ≠ 3 := fun h => hij (by simpa using congrArg Fin.val h)
      simp [this]
  have hD_eval := det_four_two_by_two_blocks D hD_block
  rw [← hD_det, hM_det, hD_eval]
  have hd00 : D 0 0 = 1 := by
    dsimp [D, B_b8]; rw [hc0, Q.ratBasis_apply L.E_alt bQ 0]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 0) 0).1, hbQ0]; simp
  have hd01 : D 0 1 = 1 := by
    dsimp [D, B_b8]; rw [hc1, Q.ratBasis_apply L.E_alt bQ 0]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 0) 0).1, hbQ0]; simp
  have hd10 : D 1 0 = L.σ₁ ω_F := by
    dsimp [D, B_b8]; rw [hc0, Q.ratBasis_apply L.E_alt bQ 1]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 1) 0).1, hbQ1]; simp
  have hd11 : D 1 1 = L.σ₂ ω_F := by
    dsimp [D, B_b8]; rw [hc1, Q.ratBasis_apply L.E_alt bQ 1]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 1) 0).1, hbQ1]; simp
  have hd22 : D 2 2 = L.σ₁ s_val := by
    dsimp [D, B_b8]; rw [hc2, Q.ratBasis_apply L.E_alt bQ 2]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 0) 1).2.1, hbQ0]; simp
  have hd23 : D 2 3 = L.σ₂ s_val := by
    dsimp [D, B_b8]; rw [hc3, Q.ratBasis_apply L.E_alt bQ 2]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 0) 1).2.1, hbQ0]; simp
  have hd32 : D 3 2 = L.σ₁ ω_F * L.σ₁ s_val := by
    dsimp [D, B_b8]; rw [hc2, Q.ratBasis_apply L.E_alt bQ 3]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 1) 1).2.1, hbQ1]; simp [map_mul]
  have hd33 : D 3 3 = L.σ₂ ω_F * L.σ₂ s_val := by
    dsimp [D, B_b8]; rw [hc3, Q.ratBasis_apply L.E_alt bQ 3]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 1) 1).2.1, hbQ1]; simp [map_mul]
  have hd44 : D 4 4 = 1 := by
    dsimp [D, B_b8]; rw [hc4, Q.ratBasis_apply L.E_alt bQ 4]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 0) 2).2.2.1, hbQ0]; simp
  have hd45 : D 4 5 = 1 := by
    dsimp [D, B_b8]; rw [hc5, Q.ratBasis_apply L.E_alt bQ 4]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 0) 2).2.2.1, hbQ0]; simp
  have hd54 : D 5 4 = L.σ₁ ω_F := by
    dsimp [D, B_b8]; rw [hc4, Q.ratBasis_apply L.E_alt bQ 5]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 1) 2).2.2.1, hbQ1]; simp
  have hd55 : D 5 5 = L.σ₂ ω_F := by
    dsimp [D, B_b8]; rw [hc5, Q.ratBasis_apply L.E_alt bQ 5]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 1) 2).2.2.1, hbQ1]; simp
  have hd66 : D 6 6 = L.σ₁ t_val := by
    dsimp [D, B_b8]; rw [hc6, Q.ratBasis_apply L.E_alt bQ 6]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 0) 3).2.2.2, hbQ0]; simp
  have hd67 : D 6 7 = L.σ₂ t_val := by
    dsimp [D, B_b8]; rw [hc7, Q.ratBasis_apply L.E_alt bQ 6]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 0) 3).2.2.2, hbQ0]; simp
  have hd76 : D 7 6 = L.σ₁ ω_F * L.σ₁ t_val := by
    dsimp [D, B_b8]; rw [hc6, Q.ratBasis_apply L.E_alt bQ 7]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 1) 3).2.2.2, hbQ1]; simp [map_mul]
  have hd77 : D 7 7 = L.σ₂ ω_F * L.σ₂ t_val := by
    dsimp [D, B_b8]; rw [hc7, Q.ratBasis_apply L.E_alt bQ 7]; dsimp [stdEmbed]
    rw [(hf_repr (bQ 1) 3).2.2.2, hbQ1]; simp [map_mul]
  rw [hd00, hd01, hd10, hd11, hd22, hd23, hd32, hd33,
      hd44, hd45, hd54, hd55, hd66, hd67, hd76, hd77]
  have hdiscr := discr_cast_real_eq_sub_sq L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj b hb0
  have hns := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj s_val
  have hnt := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj t_val
  push_cast
  rw [hdiscr, hns, hnt]
  dsimp [ω_F, s_val, t_val]
  ring

/-- `W = L.varpi / 4` is a nonzero rational number (`L.varpi = 4 * W_q` with `W_q ∈ ℚ \ {0}`). -/
theorem exists_rat_varpi_quarter (L : RMFourfoldLattice F) :
    ∃ W_q : ℚ, W_q ≠ 0 ∧ L.varpi = 4 * (W_q : ℝ) := by
  obtain ⟨b, hb0⟩ := exists_one_omega_basis (F := F) L.finrank_eq_two
  obtain ⟨Q, hs1, ht1⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
  let bQ := ratBasisOfIntBasis L.finrank_eq_two b
  let b8 := Q.ratBasis L.E_alt bQ
  let M_Q : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i k => b8.repr (L.basisVec i) k
  have hvp := varpi_eq_four_mul_orthogSymp_det L b hb0 Q
  dsimp only [bQ, b8, M_Q] at hvp
  have hqn1 : qNorm (1 : F) = 1 := by
    simpa using qNorm_ratCast L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj 1
  rw [hs1, ht1, hqn1] at hvp
  let W_q : ℚ := (NumberField.discr F : ℚ) ^ 2 * 1 * 1 * M_Q.det
  refine ⟨W_q, ?_, hvp⟩
  have hd_ge5 := (five_le_discr_and_mod_four L.finrank_eq_two L.σ₁ L.σ₂
    L.embeddings_ne L.σ₂_eq_conj).1
  have hd_ne : (NumberField.discr F : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : NumberField.discr F ≠ 0)
  have hM_ne : M_Q.det ≠ 0 := by
    let bL : Module.Basis (Fin 8) ℚ (Fin 4 → F) :=
      basisOfLinearIndependentOfCardEqFinrank L.basis_linIndep
        (Module.finrank_eq_card_basis b8).symm
    let N_Q : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun k j => bL.repr (b8 k) j
    have hmul : M_Q * N_Q = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      dsimp [M_Q, N_Q]
      have h1 : L.basisVec i = ∑ k : Fin 8, (b8.repr (L.basisVec i) k) • b8 k :=
        (b8.sum_repr (L.basisVec i)).symm
      have h2 := congrArg (fun w => bL.repr w j) h1
      have hself : bL.repr (L.basisVec i) j = if i = j then 1 else 0 := by
        have hbL_i : bL i = L.basisVec i := by simp [bL]
        rw [← hbL_i, bL.repr_self, Finsupp.single_apply]
      rw [hself] at h2
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      simpa [Matrix.one_apply] using h2.symm
    intro h0
    have hdet1 : (M_Q * N_Q).det = 1 := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  dsimp [W_q]
  simp [hd_ne, hM_ne]

lemma stdBasisMatrix_det_eq_varpi_div_four (L : RMFourfoldLattice F)
    (Q₀ : OrthogSympQuadruple L.E)
    (hs1 : L.E Q₀.e₁ Q₀.f₁ = 1) (ht1 : L.E Q₀.e₂ Q₀.f₂ = 1) :
    (stdBasisMatrix L Q₀).det = L.varpi / 4 := by
  rw [varpi_eq_four_mul_stdBasisMatrix_det L Q₀ hs1 ht1]
  ring

end VolumeFormula

/-! ### Part 4: Poincaré-Dual Contractions, `64 × 64` Eigenvalue Integrality, and Value Subgroups -/

section SharpOperators

/-- General complementary contraction `(♯ω)(f)` of an alternating `s`-form `ω` with respect to an
`(r + s)`-tuple `b`, using any choice of permutations `π₀ f ∈ S_{r+s}` extending injective
`f : Fin r → Fin (r + s)` on the first `r` slots. -/
def sharpFromPerm {V : Type*} {r s : ℕ}
    (π₀ : (Fin r → Fin (r + s)) → Equiv.Perm (Fin (r + s)))
    (ω : (Fin s → V) → ℝ) (b : Fin (r + s) → V) (f : Fin r → Fin (r + s)) : ℝ :=
  if Function.Injective f then
    ((Equiv.Perm.sign (π₀ f) : ℤ) : ℝ) * ω (fun m : Fin s => b (π₀ f (Fin.natAdd r m)))
  else 0

lemma sharpFromPerm_eq_any_perm {V : Type*} {r s : ℕ}
    {π₀ : (Fin r → Fin (r + s)) → Equiv.Perm (Fin (r + s))}
    (hπ₀ : ∀ f : Fin r → Fin (r + s), Function.Injective f → π₀ f ∘ Fin.castAdd s = f)
    {ω : (Fin s → V) → ℝ} (hω : IsAltForm ω) (b : Fin (r + s) → V)
    {f : Fin r → Fin (r + s)} (hf : Function.Injective f)
    (σ : Equiv.Perm (Fin (r + s))) (hσ : σ ∘ Fin.castAdd s = f) :
    sharpFromPerm π₀ ω b f =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ω (fun m : Fin s => b (σ (Fin.natAdd r m))) := by
  dsimp [sharpFromPerm]
  simp only [hf, ↓reduceIte]
  let ρ : Equiv.Perm (Fin (r + s)) := (π₀ f)⁻¹ * σ
  have hρ_left : ∀ p : Fin r, ρ (Fin.castAdd s p) = Fin.castAdd s p := by
    intro p
    change (π₀ f).symm (σ (Fin.castAdd s p)) = Fin.castAdd s p
    have h1 : σ (Fin.castAdd s p) = f p := congrFun hσ p
    have h2 : π₀ f (Fin.castAdd s p) = f p := congrFun (hπ₀ f hf) p
    rw [h1, ← h2, Equiv.symm_apply_apply]
  have hρ_right : ∀ m : Fin s, r ≤ (ρ (Fin.natAdd r m)).val := by
    intro m
    by_contra hlt
    push Not at hlt
    let p : Fin r := ⟨(ρ (Fin.natAdd r m)).val, hlt⟩
    have hp : Fin.castAdd s p = ρ (Fin.natAdd r m) := Fin.ext rfl
    rw [← hρ_left p] at hp
    exact castAdd_ne_natAdd p m (ρ.injective hp)
  let g : Fin s → Fin s := fun m => ⟨(ρ (Fin.natAdd r m)).val - r, by have := hρ_right m; omega⟩
  have hg_inj : Function.Injective g := by
    intro m₁ m₂ hm
    have hsub : (g m₁).val = (g m₂).val := congrArg Fin.val hm
    dsimp [g] at hsub
    have h1 := hρ_right m₁
    have h2 := hρ_right m₂
    have hval : (ρ (Fin.natAdd r m₁)).val = (ρ (Fin.natAdd r m₂)).val := by omega
    exact Fin.natAdd_injective s r (ρ.injective (Fin.ext hval))
  let τ : Equiv.Perm (Fin s) := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hg_inj)
  have hρ_eq : ρ = (blockSumEquiv r s).permCongr (Equiv.Perm.sumCongr 1 τ) := by
    refine Equiv.ext (fun x => ?_)
    rcases (blockSumEquiv r s).surjective x with ⟨y, rfl⟩
    cases y with
    | inl p =>
        change ρ (Fin.castAdd s p) =
          (blockSumEquiv r s) ((Equiv.Perm.sumCongr 1 τ)
            ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inl p))))
        rw [Equiv.symm_apply_apply, hρ_left p]
        rfl
    | inr m =>
        refine Fin.ext ?_
        change (ρ (Fin.natAdd r m)).val =
          ((blockSumEquiv r s) ((Equiv.Perm.sumCongr 1 τ)
            ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inr m))))).val
        rw [Equiv.symm_apply_apply]
        dsimp [blockSumEquiv, τ, g]
        have := hρ_right m
        omega
  have hσ_eq : σ = π₀ f * ρ := by simp [ρ]
  have hsign_ρ : Equiv.Perm.sign ρ = Equiv.Perm.sign τ := by
    rw [hρ_eq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, one_mul]
  have hsign_σ : Equiv.Perm.sign σ = Equiv.Perm.sign (π₀ f) * Equiv.Perm.sign τ := by
    rw [hσ_eq, map_mul, hsign_ρ]
  have hcomp : (fun m : Fin s => b (σ (Fin.natAdd r m))) =
      (fun m : Fin s => b (π₀ f (Fin.natAdd r m))) ∘ τ := by
    funext m
    dsimp
    rw [hσ_eq, Equiv.Perm.mul_apply]
    have hrm : ρ (Fin.natAdd r m) = Fin.natAdd r (τ m) := by
      rw [hρ_eq]
      change (blockSumEquiv r s) ((Equiv.Perm.sumCongr 1 τ)
        ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inr m)))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hrm]
  rw [hcomp, hω _ τ, hsign_σ, Units.val_mul, Int.cast_mul]
  have hsq : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  linear_combination ((Equiv.Perm.sign (π₀ f) : ℤ) : ℝ) *
    ω (fun m : Fin s => b ((π₀ f) (Fin.natAdd r m))) * (-hsq)

lemma sharpFromPerm_eq_sum_perm {V : Type*} {r s : ℕ}
    {π₀ : (Fin r → Fin (r + s)) → Equiv.Perm (Fin (r + s))}
    (hπ₀ : ∀ f : Fin r → Fin (r + s), Function.Injective f → π₀ f ∘ Fin.castAdd s = f)
    {ω : (Fin s → V) → ℝ} (hω : IsAltForm ω) (b : Fin (r + s) → V)
    (f : Fin r → Fin (r + s)) :
    sharpFromPerm π₀ ω b f =
      ((Nat.factorial s : ℕ) : ℝ)⁻¹ *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (r + s)) => σ ∘ Fin.castAdd s = f),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ω (fun m : Fin s => b (σ (Fin.natAdd r m))) := by
  classical
  by_cases hf : Function.Injective f
  · have hterm : ∀ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (r + s)) => σ ∘ Fin.castAdd s = f),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ω (fun m : Fin s => b (σ (Fin.natAdd r m))) =
          sharpFromPerm π₀ ω b f := by
      intro σ hσ
      exact (sharpFromPerm_eq_any_perm hπ₀ hω b hf σ (Finset.mem_filter.mp hσ).2).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    let mkσ : Equiv.Perm (Fin s) → Equiv.Perm (Fin (r + s)) :=
      fun τ => π₀ f * (blockSumEquiv r s).permCongr (Equiv.Perm.sumCongr 1 τ)
    have hcard : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (r + s)) => σ ∘ Fin.castAdd s = f)).card =
        Nat.factorial s := by
      have hbij : Finset.univ.filter
          (fun σ : Equiv.Perm (Fin (r + s)) => σ ∘ Fin.castAdd s = f) =
          Finset.image mkσ Finset.univ := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hσ
          let ρ : Equiv.Perm (Fin (r + s)) := (π₀ f)⁻¹ * σ
          have hρ_left : ∀ p : Fin r, ρ (Fin.castAdd s p) = Fin.castAdd s p := by
            intro p
            change (π₀ f).symm (σ (Fin.castAdd s p)) = Fin.castAdd s p
            have h1 : σ (Fin.castAdd s p) = f p := congrFun hσ p
            have h2 : π₀ f (Fin.castAdd s p) = f p := congrFun (hπ₀ f hf) p
            rw [h1, ← h2, Equiv.symm_apply_apply]
          have hρ_right : ∀ m : Fin s, r ≤ (ρ (Fin.natAdd r m)).val := by
            intro m
            by_contra hlt
            push Not at hlt
            let p : Fin r := ⟨(ρ (Fin.natAdd r m)).val, hlt⟩
            have hp : Fin.castAdd s p = ρ (Fin.natAdd r m) := Fin.ext rfl
            rw [← hρ_left p] at hp
            exact castAdd_ne_natAdd p m (ρ.injective hp)
          let g : Fin s → Fin s :=
            fun m => ⟨(ρ (Fin.natAdd r m)).val - r, by have := hρ_right m; omega⟩
          have hg_inj : Function.Injective g := by
            intro m₁ m₂ hm
            have hsub : (g m₁).val = (g m₂).val := congrArg Fin.val hm
            dsimp [g] at hsub
            have h1 := hρ_right m₁; have h2 := hρ_right m₂
            exact Fin.natAdd_injective s r (ρ.injective (Fin.ext (by omega)))
          let τ : Equiv.Perm (Fin s) :=
            Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hg_inj)
          refine ⟨τ, Equiv.ext (fun x => ?_)⟩
          rcases (blockSumEquiv r s).surjective x with ⟨y, rfl⟩
          cases y with
          | inl p =>
              change (π₀ f) ((blockSumEquiv r s) ((Equiv.Perm.sumCongr 1 τ)
                ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inl p))))) =
                σ (Fin.castAdd s p)
              have h1 : σ (Fin.castAdd s p) = f p := congrFun hσ p
              have h2 : π₀ f (Fin.castAdd s p) = f p := congrFun (hπ₀ f hf) p
              rw [Equiv.symm_apply_apply]
              change (π₀ f) (Fin.castAdd s p) = σ (Fin.castAdd s p)
              rw [h2, h1]
          | inr m =>
              have hrm : (blockSumEquiv r s) ((Equiv.Perm.sumCongr 1 τ)
                  ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inr m)))) = ρ (Fin.natAdd r m) := by
                rw [Equiv.symm_apply_apply]
                refine Fin.ext ?_
                dsimp [blockSumEquiv, τ, g]
                have := hρ_right m
                omega
              change (π₀ f) ((blockSumEquiv r s) ((Equiv.Perm.sumCongr 1 τ)
                ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inr m))))) =
                σ (Fin.natAdd r m)
              rw [hrm]
              simp [ρ]
        · rintro ⟨τ, rfl⟩
          funext p
          change (π₀ f) ((blockSumEquiv r s) ((Equiv.Perm.sumCongr 1 τ)
            ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inl p))))) = f p
          rw [Equiv.symm_apply_apply]
          exact congrFun (hπ₀ f hf) p
      have hinj : Function.Injective mkσ := by
        intro τ₁ τ₂ h
        have h1 : (blockSumEquiv r s).permCongr (Equiv.Perm.sumCongr 1 τ₁) =
            (blockSumEquiv r s).permCongr (Equiv.Perm.sumCongr 1 τ₂) :=
          mul_left_cancel h
        have h2 : Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin r)) τ₁ =
            Equiv.Perm.sumCongr 1 τ₂ :=
          (Equiv.permCongr (blockSumEquiv r s)).injective h1
        refine Equiv.ext (fun m => ?_)
        have hm := Equiv.Perm.congr_fun h2 (Sum.inr m)
        simpa using hm
      rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]
    rw [hcard]
    have hfac_ne : ((Nat.factorial s : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    rw [← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
  · have hemp : Finset.univ.filter
        (fun σ : Equiv.Perm (Fin (r + s)) => σ ∘ Fin.castAdd s = f) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hσ
      apply hf
      rw [← hσ]
      exact σ.injective.comp (Fin.castAdd_injective r s)
    simp [sharpFromPerm, hf, hemp]

lemma isAltForm_sharpFromPerm {V : Type*} {r s : ℕ}
    {π₀ : (Fin r → Fin (r + s)) → Equiv.Perm (Fin (r + s))}
    (hπ₀ : ∀ f : Fin r → Fin (r + s), Function.Injective f → π₀ f ∘ Fin.castAdd s = f)
    {ω : (Fin s → V) → ℝ} (hω : IsAltForm ω) (b : Fin (r + s) → V) :
    IsAltForm (sharpFromPerm π₀ ω b) := by
  intro f τ
  by_cases hf : Function.Injective f
  · have hfτ : Function.Injective (f ∘ τ) := hf.comp τ.injective
    let σ_τ : Equiv.Perm (Fin (r + s)) :=
      π₀ f * (blockSumEquiv r s).permCongr (Equiv.Perm.sumCongr τ 1)
    have hστ_left : σ_τ ∘ Fin.castAdd s = f ∘ τ := by
      funext p
      change (π₀ f) ((blockSumEquiv r s) ((Equiv.Perm.sumCongr τ 1)
        ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inl p))))) = f (τ p)
      rw [Equiv.symm_apply_apply]
      exact congrFun (hπ₀ f hf) (τ p)
    have hστ_right : ∀ m : Fin s, σ_τ (Fin.natAdd r m) = π₀ f (Fin.natAdd r m) := by
      intro m
      change (π₀ f) ((blockSumEquiv r s) ((Equiv.Perm.sumCongr τ 1)
        ((blockSumEquiv r s).symm ((blockSumEquiv r s) (Sum.inr m))))) = _
      rw [Equiv.symm_apply_apply]
      rfl
    rw [sharpFromPerm_eq_any_perm hπ₀ hω b hfτ σ_τ hστ_left]
    dsimp [sharpFromPerm]
    simp only [hf, ↓reduceIte]
    have hsign : Equiv.Perm.sign σ_τ = Equiv.Perm.sign (π₀ f) * Equiv.Perm.sign τ := by
      dsimp [σ_τ]
      rw [map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one,
        mul_one]
    simp_rw [hστ_right]
    rw [hsign, Units.val_mul, Int.cast_mul]
    ring
  · have hfτ : ¬ Function.Injective (f ∘ τ) := by
      intro h
      apply hf
      have heq : f = (f ∘ ⇑τ) ∘ ⇑(τ⁻¹) := by funext p; simp
      rw [heq]
      exact h.comp (τ⁻¹).injective
    simp [sharpFromPerm, hf, hfτ]

/-- **Universal Determinant Pullback Law for `sharpFromPerm`**:
expanding `b_B row = ∑ col, B row col • e col` and contracting the `r` free indices with `B`
multiplies `sharpFromPerm π₀ ω` by `B.det`, with zero Cauchy–Binet combinatorics. -/
theorem sharpFromPerm_pullback_det {V : Type*} [AddCommGroup V] [Module ℝ V] {r s : ℕ}
    {π₀ : (Fin r → Fin (r + s)) → Equiv.Perm (Fin (r + s))}
    (hπ₀ : ∀ f : Fin r → Fin (r + s), Function.Injective f → π₀ f ∘ Fin.castAdd s = f)
    {ω : (Fin s → V) → ℝ} (hω : IsAltForm ω)
    (hlin : IsKLinearInSlots ℝ (RingHom.id ℝ) ω)
    (B : Matrix (Fin (r + s)) (Fin (r + s)) ℝ)
    (e : Fin (r + s) → V) (f₀ : Fin r → Fin (r + s)) :
    (∑ f : Fin r → Fin (r + s),
      (∏ p : Fin r, B (f p) (f₀ p)) *
        sharpFromPerm π₀ ω (fun row => ∑ col, B row col • e col) f) =
    B.det * sharpFromPerm π₀ ω e f₀ := by
  classical
  let joinFG : (Fin s → Fin (r + s)) → Fin (r + s) → Fin (r + s) :=
    fun g x =>
      match (blockSumEquiv r s).symm x with
      | Sum.inl p => f₀ p
      | Sum.inr m => g m
  have hjoin_left : ∀ (g : Fin s → Fin (r + s)) (p : Fin r),
      joinFG g (Fin.castAdd s p) = f₀ p := by
    intro g p
    change joinFG g ((blockSumEquiv r s) (Sum.inl p)) = f₀ p
    dsimp [joinFG]
    rw [Equiv.symm_apply_apply]
  have hjoin_right : ∀ (g : Fin s → Fin (r + s)) (m : Fin s),
      joinFG g (Fin.natAdd r m) = g m := by
    intro g m
    change joinFG g ((blockSumEquiv r s) (Sum.inr m)) = g m
    dsimp [joinFG]
    rw [Equiv.symm_apply_apply]
  have hcore : ∀ M : Matrix (Fin (r + s)) (Fin (r + s)) ℝ,
      (∑ f : Fin r → Fin (r + s),
        (∏ p : Fin r, M (f p) (f₀ p)) *
          sharpFromPerm π₀ ω (fun row => ∑ col, M row col • e col) f) =
      ((Nat.factorial s : ℕ) : ℝ)⁻¹ *
        ∑ g : Fin s → Fin (r + s),
          ω (e ∘ g) * (M.submatrix id (joinFG g)).det := by
    intro M
    simp_rw [sharpFromPerm_eq_sum_perm hπ₀ hω (fun row => ∑ col, M row col • e col)]
    simp_rw [← mul_assoc, mul_comm _ (((Nat.factorial s : ℕ) : ℝ)⁻¹), mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    have hpart :
        (∑ f : Fin r → Fin (r + s),
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (r + s)) => σ ∘ Fin.castAdd s = f),
            (∏ p : Fin r, M (f p) (f₀ p)) *
              (((Equiv.Perm.sign σ : ℤ) : ℝ) *
                ω (fun m : Fin s => ∑ col, M (σ (Fin.natAdd r m)) col • e col))) =
        ∑ σ : Equiv.Perm (Fin (r + s)),
          (∏ p : Fin r, M (σ (Fin.castAdd s p)) (f₀ p)) *
            (((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ω (fun m : Fin s => ∑ col, M (σ (Fin.natAdd r m)) col • e col)) := by
      have hrw : ∀ f : Fin r → Fin (r + s),
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (r + s)) => σ ∘ Fin.castAdd s = f),
            (∏ p : Fin r, M (f p) (f₀ p)) *
              (((Equiv.Perm.sign σ : ℤ) : ℝ) *
                ω (fun m : Fin s => ∑ col, M (σ (Fin.natAdd r m)) col • e col)) =
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (r + s)) => σ ∘ Fin.castAdd s = f),
            (∏ p : Fin r, M (σ (Fin.castAdd s p)) (f₀ p)) *
              (((Equiv.Perm.sign σ : ℤ) : ℝ) *
                ω (fun m : Fin s => ∑ col, M (σ (Fin.natAdd r m)) col • e col)) := by
        intro f
        refine Finset.sum_congr rfl (fun σ hσ => ?_)
        have hfσ : σ ∘ Fin.castAdd s = f := (Finset.mem_filter.mp hσ).2
        rw [← hfσ]
        rfl
      simp_rw [hrw]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext σ
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, exists_eq']
      · intro f₁ _ f₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h₁ h₂
        exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [hpart]
    have hexp : ∀ σ : Equiv.Perm (Fin (r + s)),
        ω (fun m : Fin s => ∑ col, M (σ (Fin.natAdd r m)) col • e col) =
          ∑ g : Fin s → Fin (r + s),
            (∏ m : Fin s, M (σ (Fin.natAdd r m)) (g m)) * ω (e ∘ g) := by
      intro σ
      simpa using hlin.expand_all (fun m col => M (σ (Fin.natAdd r m)) col) e
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hprod_split :
        (∏ i : Fin (r + s), M (σ i) (joinFG g i)) =
        (∏ p : Fin r, M (σ (Fin.castAdd s p)) (f₀ p)) *
          (∏ m : Fin s, M (σ (Fin.natAdd r m)) (g m)) := by
      rw [← Equiv.prod_comp (blockSumEquiv r s), Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl (fun p _ => ?_)
        change M (σ (Fin.castAdd s p)) (joinFG g (Fin.castAdd s p)) = _
        rw [hjoin_left]
      · refine Finset.prod_congr rfl (fun m _ => ?_)
        change M (σ (Fin.natAdd r m)) (joinFG g (Fin.natAdd r m)) = _
        rw [hjoin_right]
    simp only [Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
    rw [hprod_split]
    ring
  rw [hcore B]
  have hsub_det : ∀ g : Fin s → Fin (r + s),
      (B.submatrix id (joinFG g)).det =
        B.det * ((1 : Matrix (Fin (r + s)) (Fin (r + s)) ℝ).submatrix id (joinFG g)).det := by
    intro g
    have hmul : B.submatrix id (joinFG g) =
        B * ((1 : Matrix (Fin (r + s)) (Fin (r + s)) ℝ).submatrix id (joinFG g)) := by
      ext i j
      rw [Matrix.mul_apply]
      simp [Matrix.one_apply]
    rw [hmul, Matrix.det_mul]
  simp_rw [hsub_det, ← mul_assoc, mul_comm (ω _) B.det, mul_assoc]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((Nat.factorial s : ℕ) : ℝ)⁻¹) B.det, mul_assoc,
    ← hcore 1]
  congr 1
  have he1 : (fun row : Fin (r + s) =>
      ∑ col : Fin (r + s), (1 : Matrix (Fin (r + s)) (Fin (r + s)) ℝ) row col • e col) = e := by
    funext row
    simp [Matrix.one_apply]
  rw [he1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f₀)]
  have hrest : ∑ f ∈ Finset.univ.erase f₀,
      (∏ p : Fin r, (1 : Matrix (Fin (r + s)) (Fin (r + s)) ℝ) (f p) (f₀ p)) *
        sharpFromPerm π₀ ω e f = 0 := by
    refine Finset.sum_eq_zero (fun f hf => ?_)
    have hne : f ≠ f₀ := (Finset.mem_erase.mp hf).1
    have hex : ∃ p₀ : Fin r, f p₀ ≠ f₀ p₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨p₀, hp₀⟩
    have hp0 : (∏ p : Fin r, (1 : Matrix (Fin (r + s)) (Fin (r + s)) ℝ) (f p) (f₀ p)) = 0 :=
      Finset.prod_eq_zero (i := p₀) (Finset.mem_univ p₀) (Matrix.one_apply_ne hp₀)
    rw [hp0, zero_mul]
  rw [hrest, add_zero]
  have hp1 : (∏ p : Fin r, (1 : Matrix (Fin (r + s)) (Fin (r + s)) ℝ) (f₀ p) (f₀ p)) = 1 :=
    Finset.prod_eq_one (fun _ _ => by simp)
  rw [hp1, one_mul]

end SharpOperators

section KroneckerT2AndEigenvalues

def swap8 (x y z : Fin 8) : Fin 8 :=
  if z == x then y else if z == y then x else z

private def swapSign8 (x y : Fin 8) : ℤ :=
  if x == y then 1 else -1

private lemma equiv_swap_apply_eq_swap8 (x y z : Fin 8) :
    Equiv.swap x y z = swap8 x y z := by
  dsimp [swap8]
  by_cases hzx : z = x
  · subst hzx; simp
  · by_cases hzy : z = y
    · subst hzy; simp [hzx]
    · simp [hzx, hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma swap8_left (x y : Fin 8) : swap8 x y x = y := by
  simp [swap8]

private lemma swap8_invol (x y z : Fin 8) : swap8 x y (swap8 x y z) = z := by
  rw [← equiv_swap_apply_eq_swap8, ← equiv_swap_apply_eq_swap8, Equiv.swap_apply_self]

private lemma swap8_of_ne {x y z : Fin 8} (hzx : z ≠ x) (hzy : z ≠ y) : swap8 x y z = z := by
  rw [← equiv_swap_apply_eq_swap8, Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma sign_swap_eq_swapSign8 (x y : Fin 8) :
    (Equiv.Perm.sign (Equiv.swap x y) : ℤ) = swapSign8 x y := by
  dsimp [swapSign8]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Equiv.Perm.sign_swap h]

/-- Concrete 2-swap permutation of `Fin 8` sending `0 ↦ i` and `1 ↦ j` whenever `i ≠ j`. -/
def permOfPair (i j : Fin 8) : Equiv.Perm (Fin 8) :=
  Equiv.swap (0 : Fin 8) i * Equiv.swap (1 : Fin 8) (swap8 0 i j)

lemma permOfPair_left {i j : Fin 8} (hij : i ≠ j) :
    permOfPair i j 0 = i ∧ permOfPair i j 1 = j := by
  let j' := swap8 0 i j
  have hj0 : j' ≠ 0 := by
    intro h
    have := congrArg (swap8 0 i) h
    rw [swap8_invol, swap8_left] at this
    exact hij this.symm
  constructor
  · change (Equiv.swap (0 : Fin 8) i) (Equiv.swap (1 : Fin 8) j' 0) = i
    rw [equiv_swap_apply_eq_swap8, equiv_swap_apply_eq_swap8,
      swap8_of_ne (by decide) hj0.symm, swap8_left]
  · change (Equiv.swap (0 : Fin 8) i) (Equiv.swap (1 : Fin 8) j' 1) = j
    rw [equiv_swap_apply_eq_swap8, equiv_swap_apply_eq_swap8, swap8_left, swap8_invol]

lemma permOfPair_castAdd (f : Fin 2 → Fin 8) (hf : Function.Injective f) :
    permOfPair (f 0) (f 1) ∘ Fin.castAdd 6 = f := by
  have hne : f 0 ≠ f 1 := hf.ne (by decide)
  obtain ⟨h0, h1⟩ := permOfPair_left hne
  funext p
  fin_cases p
  · exact h0
  · exact h1

/-- Concrete 4-swap permutation of `Fin 8` sending `(0, 1, 2, 3) ↦ (i, j, k, l)` on distinct inputs. -/
def permOfQuad (i j k l : Fin 8) : Equiv.Perm (Fin 8) :=
  let j' := swap8 0 i j
  let k' := swap8 1 j' (swap8 0 i k)
  let l' := swap8 2 k' (swap8 1 j' (swap8 0 i l))
  Equiv.swap 0 i * Equiv.swap 1 j' * Equiv.swap 2 k' * Equiv.swap 3 l'

private def quadFn (i j k l : Fin 8) : Fin 8 → Fin 8 :=
  let j' := swap8 0 i j
  let k' := swap8 1 j' (swap8 0 i k)
  let l' := swap8 2 k' (swap8 1 j' (swap8 0 i l))
  fun x => swap8 0 i (swap8 1 j' (swap8 2 k' (swap8 3 l' x)))

private def quadSign (i j k l : Fin 8) : ℤ :=
  let j' := swap8 0 i j
  let k' := swap8 1 j' (swap8 0 i k)
  let l' := swap8 2 k' (swap8 1 j' (swap8 0 i l))
  swapSign8 0 i * swapSign8 1 j' * swapSign8 2 k' * swapSign8 3 l'

private lemma permOfQuad_apply_eq_quadFn (i j k l x : Fin 8) :
    permOfQuad i j k l x = quadFn i j k l x := by
  dsimp [permOfQuad, quadFn]
  simp only [equiv_swap_apply_eq_swap8]

private lemma sign_permOfQuad_eq_quadSign (i j k l : Fin 8) :
    (Equiv.Perm.sign (permOfQuad i j k l) : ℤ) = quadSign i j k l := by
  dsimp [permOfQuad, quadSign]
  simp only [map_mul, Units.val_mul, sign_swap_eq_swapSign8]

lemma permOfQuad_castAdd (f : Fin 4 → Fin 8) (hf : Function.Injective f) :
    permOfQuad (f 0) (f 1) (f 2) (f 3) ∘ Fin.castAdd 4 = f := by
  let a := f 0; let b := f 1; let c := f 2; let d := f 3
  let j' := swap8 0 a b
  let k' := swap8 1 j' (swap8 0 a c)
  let l' := swap8 2 k' (swap8 1 j' (swap8 0 a d))
  have hj0 : j' ≠ 0 := fun h =>
    hf.ne (by decide : (0 : Fin 4) ≠ 1) (by
      have := congrArg (swap8 0 a) h; rw [swap8_invol, swap8_left] at this; exact this.symm)
  have hk0 : k' ≠ 0 := fun h =>
    hf.ne (by decide : (0 : Fin 4) ≠ 2) (by
      have h1 := congrArg (swap8 1 j') h
      rw [swap8_invol, swap8_of_ne (by decide) hj0.symm] at h1
      have h2 := congrArg (swap8 0 a) h1
      rw [swap8_invol, swap8_left] at h2; exact h2.symm)
  have hk1 : k' ≠ 1 := fun h =>
    hf.ne (by decide : (1 : Fin 4) ≠ 2) (by
      have h1 := congrArg (swap8 1 j') h
      rw [swap8_invol, swap8_left] at h1
      have h2 := congrArg (swap8 0 a) h1
      rw [swap8_invol, swap8_invol] at h2; exact h2.symm)
  have hl0 : l' ≠ 0 := fun h =>
    hf.ne (by decide : (0 : Fin 4) ≠ 3) (by
      have h1 := congrArg (swap8 2 k') h
      rw [swap8_invol, swap8_of_ne (by decide) hk0.symm] at h1
      have h2 := congrArg (swap8 1 j') h1
      rw [swap8_invol, swap8_of_ne (by decide) hj0.symm] at h2
      have h3 := congrArg (swap8 0 a) h2
      rw [swap8_invol, swap8_left] at h3; exact h3.symm)
  have hl1 : l' ≠ 1 := fun h =>
    hf.ne (by decide : (1 : Fin 4) ≠ 3) (by
      have h1 := congrArg (swap8 2 k') h
      rw [swap8_invol, swap8_of_ne (by decide) hk1.symm] at h1
      have h2 := congrArg (swap8 1 j') h1
      rw [swap8_invol, swap8_left] at h2
      have h3 := congrArg (swap8 0 a) h2
      rw [swap8_invol, swap8_invol] at h3; exact h3.symm)
  have hl2 : l' ≠ 2 := fun h =>
    hf.ne (by decide : (2 : Fin 4) ≠ 3) (by
      have h1 := congrArg (swap8 2 k') h
      rw [swap8_invol, swap8_left] at h1
      have h2 := congrArg (swap8 1 j') h1
      rw [swap8_invol, swap8_invol] at h2
      have h3 := congrArg (swap8 0 a) h2
      rw [swap8_invol, swap8_invol] at h3; exact h3.symm)
  have hq0 : quadFn a b c d 0 = a := by
    change swap8 0 a (swap8 1 j' (swap8 2 k' (swap8 3 l' 0))) = a
    rw [swap8_of_ne (by decide) hl0.symm, swap8_of_ne (by decide) hk0.symm,
      swap8_of_ne (by decide) hj0.symm, swap8_left]
  have hq1 : quadFn a b c d 1 = b := by
    change swap8 0 a (swap8 1 j' (swap8 2 k' (swap8 3 l' 1))) = b
    rw [swap8_of_ne (by decide) hl1.symm, swap8_of_ne (by decide) hk1.symm,
      swap8_left, swap8_invol]
  have hq2 : quadFn a b c d 2 = c := by
    change swap8 0 a (swap8 1 j' (swap8 2 k' (swap8 3 l' 2))) = c
    rw [swap8_of_ne (by decide) hl2.symm, swap8_left, swap8_invol, swap8_invol]
  have hq3 : quadFn a b c d 3 = d := by
    change swap8 0 a (swap8 1 j' (swap8 2 k' (swap8 3 l' 3))) = d
    rw [swap8_left, swap8_invol, swap8_invol, swap8_invol]
  funext p
  dsimp only [Function.comp_apply]
  rw [permOfQuad_apply_eq_quadFn]
  fin_cases p
  · exact hq0
  · exact hq1
  · exact hq2
  · exact hq3

/-- `64`-vector `(♯U)_{(i,j)}` of an alternating `6`-form `U` with respect to an `8`-tuple `b`. -/
def sharp2Vec {V : Type*} (U : (Fin 6 → V) → ℝ) (b : Fin 8 → V) : (Fin 8 × Fin 8) → ℝ :=
  fun p => sharpFromPerm (r := 2) (s := 6) (fun f => permOfPair (f 0) (f 1)) U b ![p.1, p.2]

/-- `64 × 64` matrix `(♯C)_{(i,j),(k,l)}` of an alternating `4`-form `C` on `b`. -/
def sharp4Mat {V : Type*} (C : (Fin 4 → V) → ℝ) (b : Fin 8 → V) :
    Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℝ :=
  Matrix.of fun p q =>
    sharpFromPerm (r := 4) (s := 4) (fun f => permOfQuad (f 0) (f 1) (f 2) (f 3)) C b
      ![p.1, p.2, q.1, q.2]

/-- `64 × 64` matrix `C(b_i, b_j, b_k, b_l)` of a `4`-form `C` on `b`. -/
def form4Mat {V : Type*} (C : (Fin 4 → V) → ℝ) (b : Fin 8 → V) :
    Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℝ :=
  Matrix.of fun p q => C ![b p.1, b p.2, b q.1, b q.2]

/-- Kronecker square `T₂(B)_{(i,j),(a,b)} = B_{i,a} B_{j,b}` on `Fin 8 × Fin 8`. -/
def kron2 (B : Matrix (Fin 8) (Fin 8) ℝ) : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℝ :=
  Matrix.of fun p q => B p.1 q.1 * B p.2 q.2

lemma kron2_one : kron2 (1 : Matrix (Fin 8) (Fin 8) ℝ) = 1 := by
  ext ⟨i, j⟩ ⟨a, b⟩
  dsimp [kron2]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2, Matrix.one_apply, Prod.ext_iff]

lemma kron2_transpose (B : Matrix (Fin 8) (Fin 8) ℝ) : (kron2 B)ᵀ = kron2 Bᵀ := by
  ext ⟨i, j⟩ ⟨a, b⟩
  rfl

lemma kron2_mul (A B : Matrix (Fin 8) (Fin 8) ℝ) : kron2 (A * B) = kron2 A * kron2 B := by
  ext ⟨i, j⟩ ⟨a, b⟩
  dsimp [kron2]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl (fun ⟨r, s⟩ _ => by ring)

private def fin2Equiv : (Fin 8 × Fin 8) ≃ (Fin 2 → Fin 8) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv p := by simp
  right_inv f := by funext k; fin_cases k <;> rfl

private def fin4SwapEquiv : ((Fin 8 × Fin 8) × (Fin 8 × Fin 8)) ≃ (Fin 4 → Fin 8) where
  toFun pq := ![pq.2.1, pq.2.2, pq.1.1, pq.1.2]
  invFun f := ((f 2, f 3), (f 0, f 1))
  left_inv pq := by simp
  right_inv f := by funext k; fin_cases k <;> rfl

lemma sharp2Vec_pullback {V : Type*} [AddCommGroup V] [Module ℝ V]
    {U : (Fin 6 → V) → ℝ} (hU : IsAltForm U) (hlin : IsKLinearInSlots ℝ (RingHom.id ℝ) U)
    (B : Matrix (Fin 8) (Fin 8) ℝ) (e : Fin 8 → V) :
    (kron2 B)ᵀ.mulVec (sharp2Vec U (fun row => ∑ col, B row col • e col)) =
      B.det • sharp2Vec U e := by
  funext ⟨a, b⟩
  dsimp [Matrix.mulVec, dotProduct, kron2, sharp2Vec]
  have hpull := sharpFromPerm_pullback_det (r := 2) (s := 6)
    permOfPair_castAdd hU hlin B e ![a, b]
  rw [← hpull]
  refine Fintype.sum_equiv fin2Equiv _ _ (fun ⟨i, j⟩ => ?_)
  simp [fin2Equiv, Fin.prod_univ_two]

lemma sharp4Mat_pullback {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : (Fin 4 → V) → ℝ} (hC : IsAltForm C) (hlin : IsKLinearInSlots ℝ (RingHom.id ℝ) C)
    (B : Matrix (Fin 8) (Fin 8) ℝ) (e : Fin 8 → V) :
    (kron2 B)ᵀ * sharp4Mat C (fun row => ∑ col, B row col • e col) * kron2 B =
      B.det • sharp4Mat C e := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    kron2, sharp4Mat, Matrix.of_apply]
  simp_rw [Finset.sum_mul, ← Fintype.sum_prod_type']
  have hpull := sharpFromPerm_pullback_det (r := 4) (s := 4)
    permOfQuad_castAdd hC hlin B e ![a, b, c, d]
  rw [← hpull]
  refine Fintype.sum_equiv fin4SwapEquiv _ _ (fun ⟨⟨k, l⟩, ⟨i, j⟩⟩ => ?_)
  simp only [fin4SwapEquiv, Equiv.coe_fn_mk, Fin.prod_univ_four]
  dsimp
  ring

lemma form4Mat_pullback {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : (Fin 4 → V) → ℝ} (hlin : IsKLinearInSlots ℝ (RingHom.id ℝ) C)
    (B : Matrix (Fin 8) (Fin 8) ℝ) (e : Fin 8 → V) :
    form4Mat C (fun row => ∑ col, B row col • e col) =
      kron2 B * form4Mat C e * (kron2 B)ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  dsimp [form4Mat, kron2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  let M : Fin 4 → Fin 8 → ℝ := fun m col => (![i, j, k, l] m |> fun r => B r col)
  have hv : (![∑ col, B i col • e col, ∑ col, B j col • e col,
      ∑ col, B k col • e col, ∑ col, B l col • e col] : Fin 4 → V) =
      (fun m : Fin 4 => ∑ col : Fin 8, M m col • e col) := by
    funext m; fin_cases m <;> rfl
  rw [hv, hlin.expand_all M e]
  simp_rw [Finset.sum_mul, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv fin4SwapEquiv _ _ (fun ⟨⟨c, d⟩, ⟨a, b⟩⟩ => ?_)
  simp only [fin4SwapEquiv, Equiv.coe_fn_mk, Fin.prod_univ_four]
  have he : (e ∘ ![a, b, c, d]) = ![e a, e b, e c, e d] := by
    funext m; fin_cases m <;> rfl
  rw [he]
  dsimp [M]
  ring

/-- Two alternating `4`-forms on `b : Fin 8 → V` agree everywhere if they agree on `a < b < c < d`. -/
private lemma eq_of_isAltForm_four_lt {V : Type*} {Φ Ψ : (Fin 4 → V) → ℝ}
    (hΦ : IsAltForm Φ) (hΨ : IsAltForm Ψ) (b : Fin 8 → V)
    (hlt : ∀ a b' c d : Fin 8, a < b' → b' < c → c < d →
      Φ (b ∘ ![a, b', c, d]) = Ψ (b ∘ ![a, b', c, d]))
    (f : Fin 4 → Fin 8) : Φ (b ∘ f) = Ψ (b ∘ f) := by
  by_cases hinj : Function.Injective f
  · let σ₁ : Equiv.Perm (Fin 4) := if f 1 < f 0 then Equiv.swap 0 1 else 1
    let f₁ := f ∘ σ₁
    have h01 : f₁ 0 ≤ f₁ 1 := by
      dsimp [f₁, σ₁]; split_ifs with h
      · simp [le_of_lt h]
      · simp [not_lt.mp h]
    let σ₂ : Equiv.Perm (Fin 4) := if f₁ 3 < f₁ 2 then Equiv.swap 2 3 else 1
    let f₂ := f₁ ∘ σ₂
    have h23 : f₂ 2 ≤ f₂ 3 ∧ f₂ 0 ≤ f₂ 1 := by
      dsimp [f₂, σ₂]; split_ifs with h
      · refine ⟨?_, ?_⟩
        · change f₁ 3 ≤ f₁ 2; exact le_of_lt h
        · change f₁ 0 ≤ f₁ 1; exact h01
      · refine ⟨?_, h01⟩
        change f₁ 2 ≤ f₁ 3; exact not_lt.mp h
    let σ₃ : Equiv.Perm (Fin 4) := if f₂ 2 < f₂ 0 then Equiv.swap 0 2 else 1
    let f₃ := f₂ ∘ σ₃
    have h_f3 : f₃ 0 ≤ f₃ 2 ∧ f₃ 0 ≤ f₃ 1 ∧ f₃ 0 ≤ f₃ 3 ∧ (f₃ 2 ≤ f₃ 1 ∨ f₃ 2 ≤ f₃ 3) := by
      dsimp [f₃, σ₃]; split_ifs with h
      · refine ⟨?_, ?_, ?_, Or.inl ?_⟩
        · change f₂ 2 ≤ f₂ 0; exact le_of_lt h
        · change f₂ 2 ≤ f₂ 1; exact le_trans (le_of_lt h) h23.2
        · change f₂ 2 ≤ f₂ 3; exact h23.1
        · change f₂ 0 ≤ f₂ 1; exact h23.2
      · have h02 : f₂ 0 ≤ f₂ 2 := not_lt.mp h
        refine ⟨h02, h23.2, le_trans h02 h23.1, Or.inr h23.1⟩
    let σ₄ : Equiv.Perm (Fin 4) := if f₃ 3 < f₃ 1 then Equiv.swap 1 3 else 1
    let f₄ := f₃ ∘ σ₄
    have h_f4 : f₄ 0 ≤ f₄ 1 ∧ f₄ 0 ≤ f₄ 2 ∧ f₄ 1 ≤ f₄ 3 ∧ f₄ 2 ≤ f₄ 3 := by
      dsimp [f₄, σ₄]; split_ifs with h
      · refine ⟨?_, ?_, ?_, ?_⟩
        · change f₃ 0 ≤ f₃ 3; exact h_f3.2.2.1
        · change f₃ 0 ≤ f₃ 2; exact h_f3.1
        · change f₃ 3 ≤ f₃ 1; exact le_of_lt h
        · change f₃ 2 ≤ f₃ 1
          rcases h_f3.2.2.2 with h1 | h3
          · exact h1
          · exact le_trans h3 (le_of_lt h)
      · have h13 : f₃ 1 ≤ f₃ 3 := not_lt.mp h
        refine ⟨h_f3.2.1, h_f3.1, h13, ?_⟩
        change f₃ 2 ≤ f₃ 3
        rcases h_f3.2.2.2 with h1 | h3
        · exact le_trans h1 h13
        · exact h3
    let σ₅ : Equiv.Perm (Fin 4) := if f₄ 2 < f₄ 1 then Equiv.swap 1 2 else 1
    let f₅ := f₄ ∘ σ₅
    have h_f5 : f₅ 0 ≤ f₅ 1 ∧ f₅ 1 ≤ f₅ 2 ∧ f₅ 2 ≤ f₅ 3 := by
      dsimp [f₅, σ₅]; split_ifs with h
      · refine ⟨?_, ?_, ?_⟩
        · change f₄ 0 ≤ f₄ 2; exact h_f4.2.1
        · change f₄ 2 ≤ f₄ 1; exact le_of_lt h
        · change f₄ 1 ≤ f₄ 3; exact h_f4.2.2.1
      · exact ⟨h_f4.1, not_lt.mp h, h_f4.2.2.2⟩
    let σ : Equiv.Perm (Fin 4) := σ₁ * σ₂ * σ₃ * σ₄ * σ₅
    have hf5_eq : f₅ = f ∘ σ := by funext k; rfl
    have hinj5 : Function.Injective f₅ := by
      rw [hf5_eq]; exact hinj.comp σ.injective
    have hlt01 : f₅ 0 < f₅ 1 := lt_of_le_of_ne h_f5.1 (hinj5.ne (by decide))
    have hlt12 : f₅ 1 < f₅ 2 := lt_of_le_of_ne h_f5.2.1 (hinj5.ne (by decide))
    have hlt23 : f₅ 2 < f₅ 3 := lt_of_le_of_ne h_f5.2.2 (hinj5.ne (by decide))
    have hf_recover : (b ∘ f) = (b ∘ ![f₅ 0, f₅ 1, f₅ 2, f₅ 3]) ∘ ⇑(σ⁻¹) := by
      funext k
      have hvec : ![f₅ 0, f₅ 1, f₅ 2, f₅ 3] = f₅ := by funext m; fin_cases m <;> rfl
      rw [hvec, hf5_eq]
      dsimp
      simp
    rw [hf_recover, hΦ _ σ⁻¹, hΨ _ σ⁻¹, hlt (f₅ 0) (f₅ 1) (f₅ 2) (f₅ 3) hlt01 hlt12 hlt23]
  · rw [hΦ.zero_of_not_injective b f hinj, hΨ.zero_of_not_injective b f hinj]

/-! #### Fast Computable Standard-Basis Identities on `ℝ⁸` -/

private def stdTh1Z (a b : Fin 8) : ℤ :=
  (if a == 0 && b == 1 then 1 else if a == 1 && b == 0 then -1 else 0) +
  (if a == 2 && b == 3 then 1 else if a == 3 && b == 2 then -1 else 0)

private def stdTh2Z (a b : Fin 8) : ℤ :=
  (if a == 4 && b == 5 then 1 else if a == 5 && b == 4 then -1 else 0) +
  (if a == 6 && b == 7 then 1 else if a == 7 && b == 6 then -1 else 0)

private lemma stdTh1R_stdBasis8 (a b : Fin 8) :
    stdTh1R ![stdBasis8 a, stdBasis8 b] = (stdTh1Z a b : ℝ) := by
  dsimp [stdTh1R, stdBasis8, stdTh1Z]
  fin_cases a <;> fin_cases b <;> simp

private lemma stdTh2R_stdBasis8 (a b : Fin 8) :
    stdTh2R ![stdBasis8 a, stdBasis8 b] = (stdTh2Z a b : ℝ) := by
  dsimp [stdTh2R, stdBasis8, stdTh2Z]
  fin_cases a <;> fin_cases b <;> simp

private def pf1Z (a b c d : Fin 8) : ℤ :=
  stdTh1Z a b * stdTh1Z c d - stdTh1Z a c * stdTh1Z b d + stdTh1Z a d * stdTh1Z b c

private def pf2Z (a b c d : Fin 8) : ℤ :=
  stdTh2Z a b * stdTh2Z c d - stdTh2Z a c * stdTh2Z b d + stdTh2Z a d * stdTh2Z b c

private def w12Z (a b c d : Fin 8) : ℤ :=
  stdTh1Z a b * stdTh2Z c d - stdTh1Z a c * stdTh2Z b d + stdTh1Z a d * stdTh2Z b c +
  stdTh1Z c d * stdTh2Z a b - stdTh1Z b d * stdTh2Z a c + stdTh1Z b c * stdTh2Z a d

private lemma extPow2_stdTh1R_stdBasis8 (a b c d : Fin 8) :
    extPow2 stdTh1R 2 ![stdBasis8 a, stdBasis8 b, stdBasis8 c, stdBasis8 d] =
      2 * (pf1Z a b c d : ℝ) := by
  rw [extPow2_two_alt isAltForm_stdTh1R]
  dsimp [pf1Z]
  simp only [stdTh1R_stdBasis8]
  push_cast
  ring

private lemma extPow2_stdTh2R_stdBasis8 (a b c d : Fin 8) :
    extPow2 stdTh2R 2 ![stdBasis8 a, stdBasis8 b, stdBasis8 c, stdBasis8 d] =
      2 * (pf2Z a b c d : ℝ) := by
  rw [extPow2_two_alt isAltForm_stdTh2R]
  dsimp [pf2Z]
  simp only [stdTh2R_stdBasis8]
  push_cast
  ring

private lemma stdThetaMonomial_11_stdBasis8 (a b c d : Fin 8) :
    stdThetaMonomial 1 1 ![stdBasis8 a, stdBasis8 b, stdBasis8 c, stdBasis8 d] =
      (w12Z a b c d : ℝ) := by
  change extWedge (extPow2 stdTh1R 1) (extPow2 stdTh2R 1)
    ![stdBasis8 a, stdBasis8 b, stdBasis8 c, stdBasis8 d] = _
  rw [extPow2_one_alt isAltForm_stdTh1R, extPow2_one_alt isAltForm_stdTh2R,
    extWedge_two_two_alt isAltForm_stdTh1R isAltForm_stdTh2R]
  dsimp [w12Z]
  simp only [stdTh1R_stdBasis8, stdTh2R_stdBasis8]
  push_cast
  ring

private def sharp4SortedZ (F : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℤ) (a b c d : Fin 8) : ℤ :=
  let f := quadFn a b c d
  quadSign a b c d * F (f 4) (f 5) (f 6) (f 7)

private lemma sharp4SortedZ_std_70 :
    ∀ a b c d : Fin 8, a < b → b < c → c < d →
      sharp4SortedZ pf1Z a b c d = pf2Z a b c d ∧
      sharp4SortedZ pf2Z a b c d = pf1Z a b c d ∧
      sharp4SortedZ w12Z a b c d = w12Z a b c d := by
  decide

lemma sharp4Mat_std_combo (x₁ y x₂ : ℝ) :
    let C0 : (Fin 4 → (Fin 8 → ℝ)) → ℝ := fun v =>
      (x₁ / 2) * extPow2 stdTh1R 2 v + y * stdThetaMonomial 1 1 v +
        (x₂ / 2) * extPow2 stdTh2R 2 v
    let sC0 : (Fin 4 → (Fin 8 → ℝ)) → ℝ := fun v =>
      (x₂ / 2) * extPow2 stdTh1R 2 v + y * stdThetaMonomial 1 1 v +
        (x₁ / 2) * extPow2 stdTh2R 2 v
    sharp4Mat C0 stdBasis8 = form4Mat sC0 stdBasis8 := by
  intro C0 sC0
  have hC_alt : IsAltForm C0 := by
    intro v σ
    dsimp [C0]
    rw [isAltForm_extPow2 stdTh1R 2 v σ, isAltForm_stdThetaMonomial 1 1 v σ,
      isAltForm_extPow2 stdTh2R 2 v σ]
    ring
  have hsC_alt : IsAltForm sC0 := by
    intro v σ
    dsimp [sC0]
    rw [isAltForm_extPow2 stdTh1R 2 v σ, isAltForm_stdThetaMonomial 1 1 v σ,
      isAltForm_extPow2 stdTh2R 2 v σ]
    ring
  have hsharp_alt : IsAltForm (sharpFromPerm (r := 4) (s := 4)
      (fun f => permOfQuad (f 0) (f 1) (f 2) (f 3)) C0 stdBasis8) :=
    isAltForm_sharpFromPerm permOfQuad_castAdd hC_alt stdBasis8
  ext ⟨a, b⟩ ⟨c, d⟩
  dsimp [sharp4Mat, form4Mat]
  let Ψ₁ : (Fin 4 → Fin 8) → ℝ :=
    sharpFromPerm (r := 4) (s := 4) (fun f => permOfQuad (f 0) (f 1) (f 2) (f 3)) C0 stdBasis8
  let Ψ₂ : (Fin 4 → Fin 8) → ℝ := fun f => sC0 (stdBasis8 ∘ f)
  have hcomp_id : ∀ f : Fin 4 → Fin 8, (id ∘ f) = f := fun _ => rfl
  have hΨ₁ : IsAltForm Ψ₁ := hsharp_alt
  have hΨ₂ : IsAltForm Ψ₂ := fun f σ => hsC_alt (stdBasis8 ∘ f) σ
  have heq := eq_of_isAltForm_four_lt hΨ₁ hΨ₂ id (fun p q r s hpq hqr hrs => ?_) ![a, b, c, d]
  · simp only [hcomp_id] at heq
    have h4 : (stdBasis8 ∘ ![a, b, c, d]) =
        ![stdBasis8 a, stdBasis8 b, stdBasis8 c, stdBasis8 d] := by
      funext m; fin_cases m <;> rfl
    simpa [Ψ₁, Ψ₂, h4] using heq
  · simp only [hcomp_id]
    dsimp [Ψ₁, Ψ₂, sharpFromPerm]
    have hinj : Function.Injective ![p, q, r, s] := by
      intro m₁ m₂ hm
      fin_cases m₁ <;> fin_cases m₂ <;> dsimp at hm ⊢ <;> omega
    simp only [hinj, ↓reduceIte]
    have h4_comp : (fun m : Fin 4 =>
        stdBasis8 (permOfQuad p q r s (Fin.natAdd 4 m))) =
        ![stdBasis8 (quadFn p q r s 4), stdBasis8 (quadFn p q r s 5),
          stdBasis8 (quadFn p q r s 6), stdBasis8 (quadFn p q r s 7)] := by
      funext m
      rw [permOfQuad_apply_eq_quadFn]
      fin_cases m <;> rfl
    have h4_dir : (stdBasis8 ∘ ![p, q, r, s]) =
        ![stdBasis8 p, stdBasis8 q, stdBasis8 r, stdBasis8 s] := by
      funext m; fin_cases m <;> rfl
    rw [h4_comp, h4_dir, sign_permOfQuad_eq_quadSign]
    dsimp [C0, sC0]
    rw [extPow2_stdTh1R_stdBasis8, stdThetaMonomial_11_stdBasis8, extPow2_stdTh2R_stdBasis8,
      extPow2_stdTh1R_stdBasis8, stdThetaMonomial_11_stdBasis8, extPow2_stdTh2R_stdBasis8]
    obtain ⟨h1, h2, h3⟩ := sharp4SortedZ_std_70 p q r s hpq hqr hrs
    dsimp [sharp4SortedZ] at h1 h2 h3
    have h1R : (quadSign p q r s : ℝ) *
        (pf1Z (quadFn p q r s 4) (quadFn p q r s 5) (quadFn p q r s 6) (quadFn p q r s 7) : ℝ) =
        (pf2Z p q r s : ℝ) := by exact_mod_cast h1
    have h2R : (quadSign p q r s : ℝ) *
        (pf2Z (quadFn p q r s 4) (quadFn p q r s 5) (quadFn p q r s 6) (quadFn p q r s 7) : ℝ) =
        (pf1Z p q r s : ℝ) := by exact_mod_cast h2
    have h3R : (quadSign p q r s : ℝ) *
        (w12Z (quadFn p q r s 4) (quadFn p q r s 5) (quadFn p q r s 6) (quadFn p q r s 7) : ℝ) =
        (w12Z p q r s : ℝ) := by exact_mod_cast h3
    linear_combination x₁ * h1R + y * h3R + x₂ * h2R

/-! #### Standard `ℝ⁸` Evaluation of `sharp2Vec` on Degree-`6` Monomials -/

private lemma stdTh2R_zero_of_lt_four {a b : Fin 8} (h : a.val < 4 ∨ b.val < 4) :
    stdTh2R ![stdBasis8 a, stdBasis8 b] = 0 := by
  dsimp [stdTh2R, stdBasis8]
  fin_cases a <;> fin_cases b <;> simp at h ⊢

private def shuf24 : Equiv.Perm (Fin 6) :=
  (Equiv.swap 2 4 * Equiv.swap 3 5) * (Equiv.swap 0 2 * Equiv.swap 1 3)

private lemma shuf24_props :
    Equiv.Perm.sign shuf24 = 1 ∧
    shuf24 0 = 4 ∧ shuf24 1 = 5 ∧
    shuf24 2 = 0 ∧ shuf24 3 = 1 ∧ shuf24 4 = 2 ∧ shuf24 5 = 3 := by
  decide

private lemma extWedge_two_four_comm {V : Type*}
    (α : (Fin 2 → V) → ℝ) (β : (Fin 4 → V) → ℝ) (v : Fin 6 → V) :
    extWedge α β v = extWedge β α v := by
  dsimp [extWedge]
  rw [Nat.mul_comm]
  congr 1
  obtain ⟨hsgn, h0, h1, h2, h3, h4, h5⟩ := shuf24_props
  let eqv : Equiv.Perm (Fin 6) ≃ Equiv.Perm (Fin 6) :=
    { toFun := fun π => π * shuf24
      invFun := fun π => π * shuf24⁻¹
      left_inv := fun π => mul_inv_cancel_right π shuf24
      right_inv := fun π => inv_mul_cancel_right π shuf24 }
  refine (Fintype.sum_equiv eqv _ _ (fun π => ?_)).symm
  simp only [eqv, Equiv.coe_fn_mk]
  have hsign : Equiv.Perm.sign (π * shuf24) = Equiv.Perm.sign π := by
    rw [map_mul, hsgn, mul_one]
  have hleft : (fun i : Fin 2 => v ((π * shuf24) (Fin.castAdd 4 i))) =
      (fun i : Fin 2 => v (π (Fin.natAdd 4 i))) := by
    funext i
    fin_cases i
    · change v (π (shuf24 0)) = v (π 4); rw [h0]
    · change v (π (shuf24 1)) = v (π 5); rw [h1]
  have hright : (fun j : Fin 4 => v ((π * shuf24) (Fin.natAdd 2 j))) =
      (fun j : Fin 4 => v (π (Fin.castAdd 2 j))) := by
    funext j
    fin_cases j
    · change v (π (shuf24 2)) = v (π 0); rw [h2]
    · change v (π (shuf24 3)) = v (π 1); rw [h3]
    · change v (π (shuf24 4)) = v (π 2); rw [h4]
    · change v (π (shuf24 5)) = v (π 3); rw [h5]
  rw [hsign, hleft, hright]
  ring

private lemma stdThetaMonomial_21_block (p q : Fin 8) (hp : 4 ≤ p.val) (hq : 4 ≤ q.val) :
    stdThetaMonomial 2 1 (stdBasis8 ∘ ![0, 1, 2, 3, p, q]) =
      2 * stdTh2R ![stdBasis8 p, stdBasis8 q] := by
  let tup : Fin 6 → Fin 8 := ![0, 1, 2, 3, p, q]
  change extWedge (extPow2 stdTh1R 2) (extPow2 stdTh2R 1) (stdBasis8 ∘ tup) = _
  rw [extPow2_one_alt isAltForm_stdTh2R]
  dsimp [extWedge]
  have htup_ge : ∀ x : Fin 6, 4 ≤ x.val → 4 ≤ (tup x).val := by
    intro x hx
    fin_cases x <;> dsimp [tup] at hx ⊢ <;> omega
  have hsupp : ∀ π : Equiv.Perm (Fin 6),
      (∃ i : Fin 4, 4 ≤ (π (Fin.castAdd 2 i)).val) →
      extPow2 stdTh1R 2 ((stdBasis8 ∘ tup) ∘ (π ∘ Fin.castAdd 2)) = 0 := by
    intro π ⟨i, hi⟩
    have hge : 4 ≤ (tup (π (Fin.castAdd 2 i))).val := htup_ge _ hi
    rw [extPow2_two_alt isAltForm_stdTh1R]
    have hc0 : Fin.castAdd 2 (0 : Fin 4) = 0 := rfl
    have hc1 : Fin.castAdd 2 (1 : Fin 4) = 1 := rfl
    have hc2 : Fin.castAdd 2 (2 : Fin 4) = 2 := rfl
    have hc3 : Fin.castAdd 2 (3 : Fin 4) = 3 := rfl
    dsimp only [Function.comp_apply]
    rw [hc0, hc1, hc2, hc3]
    fin_cases i
    · dsimp [Fin.castAdd] at hge
      rw [stdTh1R_zero_of_ge_four (Or.inl hge), stdTh1R_zero_of_ge_four (Or.inl hge),
        stdTh1R_zero_of_ge_four (Or.inl hge)]; ring
    · dsimp [Fin.castAdd] at hge
      rw [stdTh1R_zero_of_ge_four (Or.inr hge), stdTh1R_zero_of_ge_four (Or.inl hge),
        stdTh1R_zero_of_ge_four (Or.inl hge)]; ring
    · dsimp [Fin.castAdd] at hge
      rw [stdTh1R_zero_of_ge_four (Or.inr hge), stdTh1R_zero_of_ge_four (Or.inr hge),
        stdTh1R_zero_of_ge_four (Or.inl hge)]; ring
    · dsimp [Fin.castAdd] at hge
      rw [stdTh1R_zero_of_ge_four (Or.inr hge), stdTh1R_zero_of_ge_four (Or.inr hge),
        stdTh1R_zero_of_ge_four (Or.inr hge)]; ring
  have hsum := sum_perm_block_support (r := 4) (s := 2)
    (fun f => extPow2 stdTh1R 2 ((stdBasis8 ∘ tup) ∘ f))
    (fun g => stdTh2R ((stdBasis8 ∘ tup) ∘ g))
    hsupp
  change ((Nat.factorial 4 * Nat.factorial 2 : ℕ) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Fin 6),
        ((Equiv.Perm.sign π : ℤ) : ℝ) *
          extPow2 stdTh1R 2 ((stdBasis8 ∘ tup) ∘ (π ∘ Fin.castAdd 2)) *
          stdTh2R ((stdBasis8 ∘ tup) ∘ (π ∘ Fin.natAdd 4))) = _
  rw [hsum]
  have hv1 : extPow2 stdTh1R 2 ((stdBasis8 ∘ tup) ∘ Fin.castAdd 2) = 2 := by
    have h4 : ((stdBasis8 ∘ tup) ∘ Fin.castAdd 2) = stdBasis8 ∘ Fin.castAdd 4 := by
      funext k; fin_cases k <;> rfl
    rw [h4, extPow2_two_alt isAltForm_stdTh1R]
    dsimp [stdTh1R, stdBasis8]
    norm_num
  have hs1 : ∑ τ₁ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) *
        extPow2 stdTh1R 2 ((stdBasis8 ∘ tup) ∘ (Fin.castAdd 2 ∘ τ₁)) = 24 * 2 := by
    have hterm : ∀ τ₁ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) *
          extPow2 stdTh1R 2 ((stdBasis8 ∘ tup) ∘ (Fin.castAdd 2 ∘ τ₁)) = 2 := by
      intro τ₁
      change ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) *
        extPow2 stdTh1R 2 (((stdBasis8 ∘ tup) ∘ Fin.castAdd 2) ∘ τ₁) = 2
      rw [isAltForm_extPow2 stdTh1R 2 _ τ₁, hv1]
      have hsq : ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) * ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ₁) with h | h <;> simp [h]
      linear_combination 2 * hsq
    simp_rw [hterm]
    have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    simp [Finset.sum_const, Finset.card_univ, hcard]
  have hv2 : ((stdBasis8 ∘ tup) ∘ Fin.natAdd 4) = ![stdBasis8 p, stdBasis8 q] := by
    funext k; fin_cases k <;> rfl
  have hs2 : ∑ τ₂ : Equiv.Perm (Fin 2),
      ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) *
        stdTh2R ((stdBasis8 ∘ tup) ∘ (Fin.natAdd 4 ∘ τ₂)) =
      2 * stdTh2R ![stdBasis8 p, stdBasis8 q] := by
    have hterm : ∀ τ₂ : Equiv.Perm (Fin 2),
        ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) *
          stdTh2R ((stdBasis8 ∘ tup) ∘ (Fin.natAdd 4 ∘ τ₂)) =
        stdTh2R ![stdBasis8 p, stdBasis8 q] := by
      intro τ₂
      change ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) *
        stdTh2R (((stdBasis8 ∘ tup) ∘ Fin.natAdd 4) ∘ τ₂) = _
      rw [isAltForm_stdTh2R _ τ₂, hv2]
      have hsq : ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) * ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ₂) with h | h <;> simp [h]
      linear_combination stdTh2R ![stdBasis8 p, stdBasis8 q] * hsq
    simp_rw [hterm]
    have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
    simp [Finset.sum_const, Finset.card_univ, hcard]
  rw [hs1, hs2]
  ring

private lemma stdThetaMonomial_12_block (p q : Fin 8) (hp : p.val < 4) (hq : q.val < 4) :
    stdThetaMonomial 1 2 (stdBasis8 ∘ ![4, 5, 6, 7, p, q]) =
      2 * stdTh1R ![stdBasis8 p, stdBasis8 q] := by
  let tup : Fin 6 → Fin 8 := ![4, 5, 6, 7, p, q]
  change extWedge (extPow2 stdTh1R 1) (extPow2 stdTh2R 2) (stdBasis8 ∘ tup) = _
  rw [extPow2_one_alt isAltForm_stdTh1R, extWedge_two_four_comm]
  dsimp [extWedge]
  have htup_lt : ∀ x : Fin 6, 4 ≤ x.val → (tup x).val < 4 := by
    intro x hx
    fin_cases x <;> dsimp [tup] at hx ⊢ <;> omega
  have hsupp : ∀ π : Equiv.Perm (Fin 6),
      (∃ i : Fin 4, 4 ≤ (π (Fin.castAdd 2 i)).val) →
      extPow2 stdTh2R 2 ((stdBasis8 ∘ tup) ∘ (π ∘ Fin.castAdd 2)) = 0 := by
    intro π ⟨i, hi⟩
    have hlt : (tup (π (Fin.castAdd 2 i))).val < 4 := htup_lt _ hi
    rw [extPow2_two_alt isAltForm_stdTh2R]
    have hc0 : Fin.castAdd 2 (0 : Fin 4) = 0 := rfl
    have hc1 : Fin.castAdd 2 (1 : Fin 4) = 1 := rfl
    have hc2 : Fin.castAdd 2 (2 : Fin 4) = 2 := rfl
    have hc3 : Fin.castAdd 2 (3 : Fin 4) = 3 := rfl
    dsimp only [Function.comp_apply]
    rw [hc0, hc1, hc2, hc3]
    fin_cases i
    · dsimp [Fin.castAdd] at hlt
      rw [stdTh2R_zero_of_lt_four (Or.inl hlt), stdTh2R_zero_of_lt_four (Or.inl hlt),
        stdTh2R_zero_of_lt_four (Or.inl hlt)]; ring
    · dsimp [Fin.castAdd] at hlt
      rw [stdTh2R_zero_of_lt_four (Or.inr hlt), stdTh2R_zero_of_lt_four (Or.inl hlt),
        stdTh2R_zero_of_lt_four (Or.inl hlt)]; ring
    · dsimp [Fin.castAdd] at hlt
      rw [stdTh2R_zero_of_lt_four (Or.inr hlt), stdTh2R_zero_of_lt_four (Or.inr hlt),
        stdTh2R_zero_of_lt_four (Or.inl hlt)]; ring
    · dsimp [Fin.castAdd] at hlt
      rw [stdTh2R_zero_of_lt_four (Or.inr hlt), stdTh2R_zero_of_lt_four (Or.inr hlt),
        stdTh2R_zero_of_lt_four (Or.inr hlt)]; ring
  have hsum := sum_perm_block_support (r := 4) (s := 2)
    (fun f => extPow2 stdTh2R 2 ((stdBasis8 ∘ tup) ∘ f))
    (fun g => stdTh1R ((stdBasis8 ∘ tup) ∘ g))
    hsupp
  change ((Nat.factorial 4 * Nat.factorial 2 : ℕ) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Fin 6),
        ((Equiv.Perm.sign π : ℤ) : ℝ) *
          extPow2 stdTh2R 2 ((stdBasis8 ∘ tup) ∘ (π ∘ Fin.castAdd 2)) *
          stdTh1R ((stdBasis8 ∘ tup) ∘ (π ∘ Fin.natAdd 4))) = _
  rw [hsum]
  have hv1 : extPow2 stdTh2R 2 ((stdBasis8 ∘ tup) ∘ Fin.castAdd 2) = 2 := by
    have h4 : ((stdBasis8 ∘ tup) ∘ Fin.castAdd 2) = stdBasis8 ∘ Fin.natAdd 4 := by
      funext k; fin_cases k <;> rfl
    rw [h4, extPow2_two_alt isAltForm_stdTh2R]
    dsimp [stdTh2R, stdBasis8]
    norm_num
  have hs1 : ∑ τ₁ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) *
        extPow2 stdTh2R 2 ((stdBasis8 ∘ tup) ∘ (Fin.castAdd 2 ∘ τ₁)) = 24 * 2 := by
    have hterm : ∀ τ₁ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) *
          extPow2 stdTh2R 2 ((stdBasis8 ∘ tup) ∘ (Fin.castAdd 2 ∘ τ₁)) = 2 := by
      intro τ₁
      change ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) *
        extPow2 stdTh2R 2 (((stdBasis8 ∘ tup) ∘ Fin.castAdd 2) ∘ τ₁) = 2
      rw [isAltForm_extPow2 stdTh2R 2 _ τ₁, hv1]
      have hsq : ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) * ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ₁) with h | h <;> simp [h]
      linear_combination 2 * hsq
    simp_rw [hterm]
    have hcard : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
    simp [Finset.sum_const, Finset.card_univ, hcard]
  have hv2 : ((stdBasis8 ∘ tup) ∘ Fin.natAdd 4) = ![stdBasis8 p, stdBasis8 q] := by
    funext k; fin_cases k <;> rfl
  have hs2 : ∑ τ₂ : Equiv.Perm (Fin 2),
      ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) *
        stdTh1R ((stdBasis8 ∘ tup) ∘ (Fin.natAdd 4 ∘ τ₂)) =
      2 * stdTh1R ![stdBasis8 p, stdBasis8 q] := by
    have hterm : ∀ τ₂ : Equiv.Perm (Fin 2),
        ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) *
          stdTh1R ((stdBasis8 ∘ tup) ∘ (Fin.natAdd 4 ∘ τ₂)) =
        stdTh1R ![stdBasis8 p, stdBasis8 q] := by
      intro τ₂
      change ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) *
        stdTh1R (((stdBasis8 ∘ tup) ∘ Fin.natAdd 4) ∘ τ₂) = _
      rw [isAltForm_stdTh1R _ τ₂, hv2]
      have hsq : ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) * ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ₂) with h | h <;> simp [h]
      linear_combination stdTh1R ![stdBasis8 p, stdBasis8 q] * hsq
    simp_rw [hterm]
    have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
    simp [Finset.sum_const, Finset.card_univ, hcard]
  rw [hs1, hs2]
  ring

private def basePerm21 : Equiv.Perm (Fin 8) :=
  (Equiv.swap 2 4 * Equiv.swap 3 5) * (Equiv.swap 0 2 * Equiv.swap 1 3)

private def perm21 (i j : Fin 8) : Equiv.Perm (Fin 8) :=
  if i == 4 && j == 5 then basePerm21
  else if i == 4 && j == 6 then Equiv.swap 5 6 * basePerm21
  else if i == 4 && j == 7 then Equiv.swap 5 7 * basePerm21
  else if i == 5 && j == 6 then (Equiv.swap 4 5 * Equiv.swap 5 6) * basePerm21
  else if i == 5 && j == 7 then (Equiv.swap 4 5 * Equiv.swap 5 7) * basePerm21
  else (Equiv.swap 4 6 * Equiv.swap 5 7) * basePerm21

private lemma perm21_props :
    ∀ i j : Fin 8, 4 ≤ i.val → i < j →
      perm21 i j 0 = i ∧ perm21 i j 1 = j ∧
      perm21 i j 2 = 0 ∧ perm21 i j 3 = 1 ∧ perm21 i j 4 = 2 ∧ perm21 i j 5 = 3 ∧
      4 ≤ (perm21 i j 6).val ∧ 4 ≤ (perm21 i j 7).val ∧
      (Equiv.Perm.sign (perm21 i j) : ℤ) * stdTh2Z (perm21 i j 6) (perm21 i j 7) = stdTh2Z i j := by
  decide

private def basePerm12 : Equiv.Perm (Fin 8) :=
  (Equiv.swap 2 4 * Equiv.swap 3 5) * (Equiv.swap 4 6 * Equiv.swap 5 7)

private def perm12 (i j : Fin 8) : Equiv.Perm (Fin 8) :=
  if i == 0 && j == 1 then basePerm12
  else if i == 0 && j == 2 then Equiv.swap 1 2 * basePerm12
  else if i == 0 && j == 3 then Equiv.swap 1 3 * basePerm12
  else if i == 1 && j == 2 then (Equiv.swap 0 1 * Equiv.swap 1 2) * basePerm12
  else if i == 1 && j == 3 then (Equiv.swap 0 1 * Equiv.swap 1 3) * basePerm12
  else (Equiv.swap 0 2 * Equiv.swap 1 3) * basePerm12

private lemma perm12_props :
    ∀ i j : Fin 8, i < j → j.val < 4 →
      perm12 i j 0 = i ∧ perm12 i j 1 = j ∧
      perm12 i j 2 = 4 ∧ perm12 i j 3 = 5 ∧ perm12 i j 4 = 6 ∧ perm12 i j 5 = 7 ∧
      (perm12 i j 6).val < 4 ∧ (perm12 i j 7).val < 4 ∧
      (Equiv.Perm.sign (perm12 i j) : ℤ) * stdTh1Z (perm12 i j 6) (perm12 i j 7) = stdTh1Z i j := by
  decide

private lemma eq_of_isAltForm_two_lt {V : Type*} {Φ Ψ : (Fin 2 → V) → ℝ}
    (hΦ : IsAltForm Φ) (hΨ : IsAltForm Ψ) (b : Fin 8 → V)
    (hlt : ∀ i j : Fin 8, i < j → Φ (b ∘ ![i, j]) = Ψ (b ∘ ![i, j]))
    (f : Fin 2 → Fin 8) : Φ (b ∘ f) = Ψ (b ∘ f) := by
  have hf : f = ![f 0, f 1] := by funext k; fin_cases k <;> rfl
  rw [hf]
  rcases lt_trichotomy (f 0) (f 1) with h | h | h
  · exact hlt (f 0) (f 1) h
  · rw [hΦ.zero_of_eq _ (by decide : (0 : Fin 2) ≠ 1) (by simp [h]),
      hΨ.zero_of_eq _ (by decide : (0 : Fin 2) ≠ 1) (by simp [h])]
  · have hcomp : (b ∘ ![f 0, f 1]) = (b ∘ ![f 1, f 0]) ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext k; fin_cases k <;> rfl
    rw [hcomp, hΦ _ (Equiv.swap 0 1), hΨ _ (Equiv.swap 0 1), hlt (f 1) (f 0) h]

lemma sharp2Vec_stdThetaMonomial_21 :
    sharp2Vec (stdThetaMonomial 2 1) stdBasis8 =
      fun p => 2 * stdTh2R ![stdBasis8 p.1, stdBasis8 p.2] := by
  have hΨ₁ : IsAltForm (sharpFromPerm (r := 2) (s := 6)
      (fun f => permOfPair (f 0) (f 1)) (stdThetaMonomial 2 1) stdBasis8) :=
    isAltForm_sharpFromPerm permOfPair_castAdd (isAltForm_stdThetaMonomial 2 1) stdBasis8
  have hΨ₂ : IsAltForm (fun f : Fin 2 → Fin 8 => 2 * stdTh2R (stdBasis8 ∘ f)) := by
    intro f σ
    dsimp
    rw [show (stdBasis8 ∘ (f ∘ σ)) = (stdBasis8 ∘ f) ∘ σ from rfl, isAltForm_stdTh2R]
    ring
  funext ⟨a, b⟩
  dsimp [sharp2Vec]
  have heq := eq_of_isAltForm_two_lt hΨ₁ hΨ₂ id (fun i j hij => ?_) ![a, b]
  · have h2 : (stdBasis8 ∘ ![a, b]) = ![stdBasis8 a, stdBasis8 b] := by
      funext k; fin_cases k <;> rfl
    simpa [h2] using heq
  · simp only [Function.id_comp]
    have hinj : Function.Injective ![i, j] := by
      intro m₁ m₂ hm
      fin_cases m₁ <;> fin_cases m₂ <;> dsimp at hm ⊢ <;> omega
    by_cases hi4 : 4 ≤ i.val
    · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hsgn⟩ := perm21_props i j hi4 hij
      have hleft : perm21 i j ∘ Fin.castAdd 6 = ![i, j] := by
        funext k; fin_cases k
        · exact h0
        · exact h1
      rw [sharpFromPerm_eq_any_perm permOfPair_castAdd (isAltForm_stdThetaMonomial 2 1)
        stdBasis8 hinj (perm21 i j) hleft]
      have hright : (fun m : Fin 6 => stdBasis8 (perm21 i j (Fin.natAdd 2 m))) =
          stdBasis8 ∘ ![0, 1, 2, 3, perm21 i j 6, perm21 i j 7] := by
        funext m
        fin_cases m
        · change stdBasis8 (perm21 i j 2) = stdBasis8 0; rw [h2]
        · change stdBasis8 (perm21 i j 3) = stdBasis8 1; rw [h3]
        · change stdBasis8 (perm21 i j 4) = stdBasis8 2; rw [h4]
        · change stdBasis8 (perm21 i j 5) = stdBasis8 3; rw [h5]
        · rfl
        · rfl
      have h2_ij : (stdBasis8 ∘ ![i, j]) = ![stdBasis8 i, stdBasis8 j] := by
        funext k; fin_cases k <;> rfl
      rw [hright, h2_ij, stdThetaMonomial_21_block _ _ h6 h7, stdTh2R_stdBasis8, stdTh2R_stdBasis8]
      have hsgnR : ((Equiv.Perm.sign (perm21 i j) : ℤ) : ℝ) *
          (stdTh2Z (perm21 i j 6) (perm21 i j 7) : ℝ) = (stdTh2Z i j : ℝ) := by
        exact_mod_cast hsgn
      linear_combination 2 * hsgnR
    · push Not at hi4
      have hrhs : 2 * stdTh2R (stdBasis8 ∘ ![i, j]) = 0 := by
        have h2_ij : (stdBasis8 ∘ ![i, j]) = ![stdBasis8 i, stdBasis8 j] := by
          funext k; fin_cases k <;> rfl
        rw [h2_ij, stdTh2R_zero_of_lt_four (Or.inl hi4), mul_zero]
      rw [hrhs]
      dsimp [sharpFromPerm]
      simp only [hinj, ↓reduceIte]
      have hzero6 : stdThetaMonomial 2 1
          (fun m : Fin 6 => stdBasis8 (permOfPair i j (Fin.natAdd 2 m))) = 0 := by
        change extWedge (extPow2 stdTh1R 2) (extPow2 stdTh2R 1) _ = 0
        dsimp [extWedge]
        suffices hsum0 : (∑ π : Equiv.Perm (Fin 6),
            ((Equiv.Perm.sign π : ℤ) : ℝ) *
              extPow2 stdTh1R 2 (fun k : Fin 4 =>
                stdBasis8 (permOfPair i j (Fin.natAdd 2 (π (Fin.castAdd 2 k))))) *
              extPow2 stdTh2R 1 (fun k : Fin 2 =>
                stdBasis8 (permOfPair i j (Fin.natAdd 2 (π (Fin.natAdd 4 k)))))) = 0 by
          rw [hsum0, mul_zero]
        refine Finset.sum_eq_zero (fun π _ => ?_)
        let g : Fin 4 → Fin 8 := fun k => permOfPair i j (Fin.natAdd 2 (π (Fin.castAdd 2 k)))
        have hg_inj : Function.Injective g :=
          (permOfPair i j).injective.comp
            ((Fin.natAdd_injective 6 2).comp (π.injective.comp (Fin.castAdd_injective 4 2)))
        have hg_ne_i : ∀ k : Fin 4, g k ≠ i := by
          intro k hk
          have h0 : permOfPair i j 0 = i := (permOfPair_left (ne_of_lt hij)).1
          rw [← h0] at hk
          have hval := congrArg Fin.val ((permOfPair i j).injective hk)
          dsimp [Fin.natAdd] at hval; omega
        have hex4 : ∃ k : Fin 4, 4 ≤ (g k).val := by
          by_contra hall
          push Not at hall
          let S : Finset (Fin 8) := (Finset.univ.filter (fun x : Fin 8 => x.val < 4)).erase i
          have hsub : Finset.image g Finset.univ ⊆ S := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
            exact Finset.mem_erase.mpr ⟨hg_ne_i k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall k⟩⟩
          have hcard4 : (Finset.image g Finset.univ).card = 4 := by
            rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
          have hcard3 : S.card = 3 := by
            have hi_mem : i ∈ Finset.univ.filter (fun x : Fin 8 => x.val < 4) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi4⟩
            rw [Finset.card_erase_of_mem hi_mem]
            have hc4 : (Finset.univ.filter (fun x : Fin 8 => x.val < 4)).card = 4 := by decide
            rw [hc4]
          have hle := Finset.card_le_card hsub
          omega
        rcases hex4 with ⟨k₀, hk₀⟩
        have hth0 : extPow2 stdTh1R 2 (stdBasis8 ∘ g) = 0 := by
          rw [extPow2_two_alt isAltForm_stdTh1R]
          dsimp only [Function.comp_apply]
          fin_cases k₀ <;> dsimp at hk₀
          · rw [stdTh1R_zero_of_ge_four (Or.inl hk₀), stdTh1R_zero_of_ge_four (Or.inl hk₀),
              stdTh1R_zero_of_ge_four (Or.inl hk₀)]; ring
          · rw [stdTh1R_zero_of_ge_four (Or.inr hk₀), stdTh1R_zero_of_ge_four (Or.inl hk₀),
              stdTh1R_zero_of_ge_four (Or.inl hk₀)]; ring
          · rw [stdTh1R_zero_of_ge_four (Or.inr hk₀), stdTh1R_zero_of_ge_four (Or.inr hk₀),
              stdTh1R_zero_of_ge_four (Or.inl hk₀)]; ring
          · rw [stdTh1R_zero_of_ge_four (Or.inr hk₀), stdTh1R_zero_of_ge_four (Or.inr hk₀),
              stdTh1R_zero_of_ge_four (Or.inr hk₀)]; ring
        change ((Equiv.Perm.sign π : ℤ) : ℝ) * extPow2 stdTh1R 2 (stdBasis8 ∘ g) * _ = 0
        rw [hth0]; ring
      rw [hzero6, mul_zero]

lemma sharp2Vec_stdThetaMonomial_12 :
    sharp2Vec (stdThetaMonomial 1 2) stdBasis8 =
      fun p => 2 * stdTh1R ![stdBasis8 p.1, stdBasis8 p.2] := by
  have hΨ₁ : IsAltForm (sharpFromPerm (r := 2) (s := 6)
      (fun f => permOfPair (f 0) (f 1)) (stdThetaMonomial 1 2) stdBasis8) :=
    isAltForm_sharpFromPerm permOfPair_castAdd (isAltForm_stdThetaMonomial 1 2) stdBasis8
  have hΨ₂ : IsAltForm (fun f : Fin 2 → Fin 8 => 2 * stdTh1R (stdBasis8 ∘ f)) := by
    intro f σ
    dsimp
    rw [show (stdBasis8 ∘ (f ∘ σ)) = (stdBasis8 ∘ f) ∘ σ from rfl, isAltForm_stdTh1R]
    ring
  funext ⟨a, b⟩
  dsimp [sharp2Vec]
  have heq := eq_of_isAltForm_two_lt hΨ₁ hΨ₂ id (fun i j hij => ?_) ![a, b]
  · have h2 : (stdBasis8 ∘ ![a, b]) = ![stdBasis8 a, stdBasis8 b] := by
      funext k; fin_cases k <;> rfl
    simpa [h2] using heq
  · simp only [Function.id_comp]
    have hinj : Function.Injective ![i, j] := by
      intro m₁ m₂ hm
      fin_cases m₁ <;> fin_cases m₂ <;> dsimp at hm ⊢ <;> omega
    by_cases hj4 : j.val < 4
    · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hsgn⟩ := perm12_props i j hij hj4
      have hleft : perm12 i j ∘ Fin.castAdd 6 = ![i, j] := by
        funext k; fin_cases k
        · exact h0
        · exact h1
      rw [sharpFromPerm_eq_any_perm permOfPair_castAdd (isAltForm_stdThetaMonomial 1 2)
        stdBasis8 hinj (perm12 i j) hleft]
      have hright : (fun m : Fin 6 => stdBasis8 (perm12 i j (Fin.natAdd 2 m))) =
          stdBasis8 ∘ ![4, 5, 6, 7, perm12 i j 6, perm12 i j 7] := by
        funext m
        fin_cases m
        · change stdBasis8 (perm12 i j 2) = stdBasis8 4; rw [h2]
        · change stdBasis8 (perm12 i j 3) = stdBasis8 5; rw [h3]
        · change stdBasis8 (perm12 i j 4) = stdBasis8 6; rw [h4]
        · change stdBasis8 (perm12 i j 5) = stdBasis8 7; rw [h5]
        · rfl
        · rfl
      have h2_ij : (stdBasis8 ∘ ![i, j]) = ![stdBasis8 i, stdBasis8 j] := by
        funext k; fin_cases k <;> rfl
      rw [hright, h2_ij, stdThetaMonomial_12_block _ _ h6 h7, stdTh1R_stdBasis8, stdTh1R_stdBasis8]
      have hsgnR : ((Equiv.Perm.sign (perm12 i j) : ℤ) : ℝ) *
          (stdTh1Z (perm12 i j 6) (perm12 i j 7) : ℝ) = (stdTh1Z i j : ℝ) := by
        exact_mod_cast hsgn
      linear_combination 2 * hsgnR
    · push Not at hj4
      have hrhs : 2 * stdTh1R (stdBasis8 ∘ ![i, j]) = 0 := by
        have h2_ij : (stdBasis8 ∘ ![i, j]) = ![stdBasis8 i, stdBasis8 j] := by
          funext k; fin_cases k <;> rfl
        rw [h2_ij, stdTh1R_zero_of_ge_four (Or.inr hj4), mul_zero]
      rw [hrhs]
      dsimp [sharpFromPerm]
      simp only [hinj, ↓reduceIte]
      have hzero6 : stdThetaMonomial 1 2
          (fun m : Fin 6 => stdBasis8 (permOfPair i j (Fin.natAdd 2 m))) = 0 := by
        change extWedge (extPow2 stdTh1R 1) (extPow2 stdTh2R 2) _ = 0
        dsimp [extWedge]
        suffices hsum0 : (∑ π : Equiv.Perm (Fin 6),
            ((Equiv.Perm.sign π : ℤ) : ℝ) *
              extPow2 stdTh1R 1 (fun k : Fin 2 =>
                stdBasis8 (permOfPair i j (Fin.natAdd 2 (π (Fin.castAdd 4 k))))) *
              extPow2 stdTh2R 2 (fun k : Fin 4 =>
                stdBasis8 (permOfPair i j (Fin.natAdd 2 (π (Fin.natAdd 2 k)))))) = 0 by
          rw [hsum0, mul_zero]
        refine Finset.sum_eq_zero (fun π _ => ?_)
        let g : Fin 4 → Fin 8 := fun k => permOfPair i j (Fin.natAdd 2 (π (Fin.natAdd 2 k)))
        have hg_inj : Function.Injective g :=
          (permOfPair i j).injective.comp
            ((Fin.natAdd_injective 6 2).comp (π.injective.comp (Fin.natAdd_injective 4 2)))
        have hg_ne_j : ∀ k : Fin 4, g k ≠ j := by
          intro k hk
          have h1 : permOfPair i j 1 = j := (permOfPair_left (ne_of_lt hij)).2
          rw [← h1] at hk
          have hval := congrArg Fin.val ((permOfPair i j).injective hk)
          dsimp [Fin.natAdd] at hval; omega
        have hex4 : ∃ k : Fin 4, (g k).val < 4 := by
          by_contra hall
          push Not at hall
          let S : Finset (Fin 8) := (Finset.univ.filter (fun x : Fin 8 => 4 ≤ x.val)).erase j
          have hsub : Finset.image g Finset.univ ⊆ S := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
            exact Finset.mem_erase.mpr ⟨hg_ne_j k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall k⟩⟩
          have hcard4 : (Finset.image g Finset.univ).card = 4 := by
            rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
          have hcard3 : S.card = 3 := by
            have hj_mem : j ∈ Finset.univ.filter (fun x : Fin 8 => 4 ≤ x.val) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj4⟩
            rw [Finset.card_erase_of_mem hj_mem]
            have hc4 : (Finset.univ.filter (fun x : Fin 8 => 4 ≤ x.val)).card = 4 := by decide
            rw [hc4]
          have hle := Finset.card_le_card hsub
          omega
        rcases hex4 with ⟨k₀, hk₀⟩
        have hth0 : extPow2 stdTh2R 2 (stdBasis8 ∘ g) = 0 := by
          rw [extPow2_two_alt isAltForm_stdTh2R]
          dsimp only [Function.comp_apply]
          fin_cases k₀ <;> dsimp at hk₀
          · rw [stdTh2R_zero_of_lt_four (Or.inl hk₀), stdTh2R_zero_of_lt_four (Or.inl hk₀),
              stdTh2R_zero_of_lt_four (Or.inl hk₀)]; ring
          · rw [stdTh2R_zero_of_lt_four (Or.inr hk₀), stdTh2R_zero_of_lt_four (Or.inl hk₀),
              stdTh2R_zero_of_lt_four (Or.inl hk₀)]; ring
          · rw [stdTh2R_zero_of_lt_four (Or.inr hk₀), stdTh2R_zero_of_lt_four (Or.inr hk₀),
              stdTh2R_zero_of_lt_four (Or.inl hk₀)]; ring
          · rw [stdTh2R_zero_of_lt_four (Or.inr hk₀), stdTh2R_zero_of_lt_four (Or.inr hk₀),
              stdTh2R_zero_of_lt_four (Or.inr hk₀)]; ring
        change ((Equiv.Perm.sign π : ℤ) : ℝ) * _ * extPow2 stdTh2R 2 (stdBasis8 ∘ g) = 0
        rw [hth0]; ring
      rw [hzero6, mul_zero]

/-! #### 2-Step Sparse Standard-Basis Eigenvectors and Integrality `D(c) ∈ ℤ` -/

def skewPairZ (p₀ q₀ i j : Fin 8) : ℤ :=
  if i == p₀ && j == q₀ then 1 else if i == q₀ && j == p₀ then -1 else 0

def stdSkewVec (p₀ q₀ : Fin 8) : (Fin 8 × Fin 8) → ℝ :=
  fun r => (skewPairZ p₀ q₀ r.1 r.2 : ℝ)

private lemma eig_step_02 :
    ∀ p q : Fin 8,
      pf1Z p q 0 2 = -skewPairZ 1 3 p q ∧ pf2Z p q 0 2 = 0 ∧ w12Z p q 0 2 = 0 ∧
      pf1Z p q 1 3 = -skewPairZ 0 2 p q ∧ pf2Z p q 1 3 = 0 ∧ w12Z p q 1 3 = 0 := by
  decide

private lemma eig_step_04 :
    ∀ p q : Fin 8,
      pf1Z p q 0 4 = 0 ∧ pf2Z p q 0 4 = 0 ∧ w12Z p q 0 4 = -skewPairZ 1 5 p q ∧
      pf1Z p q 1 5 = 0 ∧ pf2Z p q 1 5 = 0 ∧ w12Z p q 1 5 = -skewPairZ 0 4 p q := by
  decide

private lemma mulVec_stdSkewVec {M : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℝ}
    (p₀ q₀ : Fin 8) (hne : p₀ ≠ q₀)
    (hswap : ∀ p : Fin 8 × Fin 8, M p (q₀, p₀) = -M p (p₀, q₀)) :
    M.mulVec (stdSkewVec p₀ q₀) = fun p => 2 * M p (p₀, q₀) := by
  funext p
  dsimp [Matrix.mulVec, dotProduct, stdSkewVec]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (p₀, q₀))]
  have hmem2 : (q₀, p₀) ∈ Finset.univ.erase (p₀, q₀) :=
    Finset.mem_erase.mpr ⟨fun h => hne (Prod.mk.inj h).1.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem2]
  have hrest : ∑ r ∈ (Finset.univ.erase (p₀, q₀)).erase (q₀, p₀),
      M p r * (skewPairZ p₀ q₀ r.1 r.2 : ℝ) = 0 := by
    refine Finset.sum_eq_zero (fun ⟨r₁, r₂⟩ hr => ?_)
    have hne2 : (r₁, r₂) ≠ (q₀, p₀) := (Finset.mem_erase.mp hr).1
    have hne1 : (r₁, r₂) ≠ (p₀, q₀) := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hsz : skewPairZ p₀ q₀ r₁ r₂ = 0 := by
      dsimp [skewPairZ]
      by_cases h1 : r₁ = p₀ ∧ r₂ = q₀
      · exact False.elim (hne1 (Prod.ext h1.1 h1.2))
      · by_cases h2 : r₁ = q₀ ∧ r₂ = p₀
        · exact False.elim (hne2 (Prod.ext h2.1 h2.2))
        · simp [h1, h2]
    simp [hsz]
  rw [hrest, add_zero]
  have hs1 : skewPairZ p₀ q₀ p₀ q₀ = 1 := by simp [skewPairZ]
  have hs2 : skewPairZ p₀ q₀ q₀ p₀ = -1 := by simp [skewPairZ, hne.symm]
  rw [hs1, hs2, hswap p]
  push_cast
  ring

lemma std_eigenvec_02 (x₁ y x₂ : ℝ) :
    let C0 : (Fin 4 → (Fin 8 → ℝ)) → ℝ := fun v =>
      (x₁ / 2) * extPow2 stdTh1R 2 v + y * stdThetaMonomial 1 1 v +
        (x₂ / 2) * extPow2 stdTh2R 2 v
    (form4Mat C0 stdBasis8 * sharp4Mat C0 stdBasis8).mulVec (stdSkewVec 0 2) =
      (4 * x₁ * x₂) • stdSkewVec 0 2 := by
  intro C0
  let sC0 : (Fin 4 → (Fin 8 → ℝ)) → ℝ := fun v =>
    (x₂ / 2) * extPow2 stdTh1R 2 v + y * stdThetaMonomial 1 1 v +
      (x₁ / 2) * extPow2 stdTh2R 2 v
  rw [sharp4Mat_std_combo x₁ y x₂, ← Matrix.mulVec_mulVec]
  have hC_alt : IsAltForm C0 := by
    intro v σ; dsimp [C0]
    rw [isAltForm_extPow2 stdTh1R 2 v σ, isAltForm_stdThetaMonomial 1 1 v σ,
      isAltForm_extPow2 stdTh2R 2 v σ]; ring
  have hsC_alt : IsAltForm sC0 := by
    intro v σ; dsimp [sC0]
    rw [isAltForm_extPow2 stdTh1R 2 v σ, isAltForm_stdThetaMonomial 1 1 v σ,
      isAltForm_extPow2 stdTh2R 2 v σ]; ring
  have hswap_form : ∀ (Φ : (Fin 4 → (Fin 8 → ℝ)) → ℝ), IsAltForm Φ →
      ∀ (a b : Fin 8) (p : Fin 8 × Fin 8),
        form4Mat Φ stdBasis8 p (b, a) = -form4Mat Φ stdBasis8 p (a, b) := by
    intro Φ hΦ a b ⟨p₁, p₂⟩
    dsimp [form4Mat]
    have hcomp : ![stdBasis8 p₁, stdBasis8 p₂, stdBasis8 b, stdBasis8 a] =
        ![stdBasis8 p₁, stdBasis8 p₂, stdBasis8 a, stdBasis8 b] ∘ Equiv.swap (2 : Fin 4) 3 := by
      funext m; fin_cases m <;> rfl
    rw [hcomp, hΦ _ (Equiv.swap 2 3), Equiv.Perm.sign_swap (by decide)]
    norm_num
  have hstep1 : (form4Mat sC0 stdBasis8).mulVec (stdSkewVec 0 2) =
      (-2 * x₂) • stdSkewVec 1 3 := by
    rw [mulVec_stdSkewVec 0 2 (by decide) (hswap_form sC0 hsC_alt 0 2)]
    funext ⟨p, q⟩
    dsimp [form4Mat, sC0, stdSkewVec]
    rw [extPow2_stdTh1R_stdBasis8, stdThetaMonomial_11_stdBasis8, extPow2_stdTh2R_stdBasis8]
    obtain ⟨h1, h2, h3, _, _, _⟩ := eig_step_02 p q
    rw [h1, h2, h3]
    push_cast
    ring
  have hstep2 : (form4Mat C0 stdBasis8).mulVec (stdSkewVec 1 3) =
      (-2 * x₁) • stdSkewVec 0 2 := by
    rw [mulVec_stdSkewVec 1 3 (by decide) (hswap_form C0 hC_alt 1 3)]
    funext ⟨p, q⟩
    dsimp [form4Mat, C0, stdSkewVec]
    rw [extPow2_stdTh1R_stdBasis8, stdThetaMonomial_11_stdBasis8, extPow2_stdTh2R_stdBasis8]
    obtain ⟨_, _, _, h4, h5, h6⟩ := eig_step_02 p q
    rw [h4, h5, h6]
    push_cast
    ring
  change (form4Mat C0 stdBasis8).mulVec ((form4Mat sC0 stdBasis8).mulVec (stdSkewVec 0 2)) = _
  rw [hstep1, Matrix.mulVec_smul, hstep2, smul_smul]
  congr 1
  ring

lemma std_eigenvec_04 (x₁ y x₂ : ℝ) :
    let C0 : (Fin 4 → (Fin 8 → ℝ)) → ℝ := fun v =>
      (x₁ / 2) * extPow2 stdTh1R 2 v + y * stdThetaMonomial 1 1 v +
        (x₂ / 2) * extPow2 stdTh2R 2 v
    (form4Mat C0 stdBasis8 * sharp4Mat C0 stdBasis8).mulVec (stdSkewVec 0 4) =
      (4 * y ^ 2) • stdSkewVec 0 4 := by
  intro C0
  let sC0 : (Fin 4 → (Fin 8 → ℝ)) → ℝ := fun v =>
    (x₂ / 2) * extPow2 stdTh1R 2 v + y * stdThetaMonomial 1 1 v +
      (x₁ / 2) * extPow2 stdTh2R 2 v
  rw [sharp4Mat_std_combo x₁ y x₂, ← Matrix.mulVec_mulVec]
  have hC_alt : IsAltForm C0 := by
    intro v σ; dsimp [C0]
    rw [isAltForm_extPow2 stdTh1R 2 v σ, isAltForm_stdThetaMonomial 1 1 v σ,
      isAltForm_extPow2 stdTh2R 2 v σ]; ring
  have hsC_alt : IsAltForm sC0 := by
    intro v σ; dsimp [sC0]
    rw [isAltForm_extPow2 stdTh1R 2 v σ, isAltForm_stdThetaMonomial 1 1 v σ,
      isAltForm_extPow2 stdTh2R 2 v σ]; ring
  have hswap_form : ∀ (Φ : (Fin 4 → (Fin 8 → ℝ)) → ℝ), IsAltForm Φ →
      ∀ (a b : Fin 8) (p : Fin 8 × Fin 8),
        form4Mat Φ stdBasis8 p (b, a) = -form4Mat Φ stdBasis8 p (a, b) := by
    intro Φ hΦ a b ⟨p₁, p₂⟩
    dsimp [form4Mat]
    have hcomp : ![stdBasis8 p₁, stdBasis8 p₂, stdBasis8 b, stdBasis8 a] =
        ![stdBasis8 p₁, stdBasis8 p₂, stdBasis8 a, stdBasis8 b] ∘ Equiv.swap (2 : Fin 4) 3 := by
      funext m; fin_cases m <;> rfl
    rw [hcomp, hΦ _ (Equiv.swap 2 3), Equiv.Perm.sign_swap (by decide)]
    norm_num
  have hstep1 : (form4Mat sC0 stdBasis8).mulVec (stdSkewVec 0 4) =
      (-2 * y) • stdSkewVec 1 5 := by
    rw [mulVec_stdSkewVec 0 4 (by decide) (hswap_form sC0 hsC_alt 0 4)]
    funext ⟨p, q⟩
    dsimp [form4Mat, sC0, stdSkewVec]
    rw [extPow2_stdTh1R_stdBasis8, stdThetaMonomial_11_stdBasis8, extPow2_stdTh2R_stdBasis8]
    obtain ⟨h1, h2, h3, _, _, _⟩ := eig_step_04 p q
    rw [h1, h2, h3]
    push_cast
    ring
  have hstep2 : (form4Mat C0 stdBasis8).mulVec (stdSkewVec 1 5) =
      (-2 * y) • stdSkewVec 0 4 := by
    rw [mulVec_stdSkewVec 1 5 (by decide) (hswap_form C0 hC_alt 1 5)]
    funext ⟨p, q⟩
    dsimp [form4Mat, C0, stdSkewVec]
    rw [extPow2_stdTh1R_stdBasis8, stdThetaMonomial_11_stdBasis8, extPow2_stdTh2R_stdBasis8]
    obtain ⟨_, _, _, h4, h5, h6⟩ := eig_step_04 p q
    rw [h4, h5, h6]
    push_cast
    ring
  change (form4Mat C0 stdBasis8).mulVec ((form4Mat sC0 stdBasis8).mulVec (stdSkewVec 0 4)) = _
  rw [hstep1, Matrix.mulVec_smul, hstep2, smul_smul]
  congr 1
  ring

/-- Upper-triangular indicator matrix `P_up` (`1` if `i < j`, else `0`) on `Fin 8 × Fin 8`. -/
def projUpZ : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℤ :=
  Matrix.of fun p q => if p = q ∧ p.1 < p.2 then 1 else 0

private lemma projUp_mulVec_apply (w : (Fin 8 × Fin 8) → ℝ) (q : Fin 8 × Fin 8) :
    ((projUpZ.map (Int.cast : ℤ → ℝ)).mulVec w) q = if q.1 < q.2 then w q else 0 := by
  rcases q with ⟨a, b⟩
  change (∑ r : Fin 8 × Fin 8, ((if (a, b) = r ∧ a < b then (1 : ℤ) else 0 : ℤ) : ℝ) * w r) =
    if a < b then w (a, b) else 0
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (a, b))]
  have h0 : ∑ r ∈ Finset.univ.erase (a, b),
      ((if (a, b) = r ∧ a < b then (1 : ℤ) else 0 : ℤ) : ℝ) * w r = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    have hne : (a, b) ≠ r := (Finset.mem_erase.mp hr).1.symm
    simp [hne]
  rw [h0, add_zero]
  by_cases hlt : a < b <;> simp [hlt]

private lemma mulVec_projUp_of_skew
    (K : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℝ)
    (hK : ∀ p : Fin 8 × Fin 8, ∀ a b : Fin 8, K p (b, a) = -K p (a, b))
    (w : (Fin 8 × Fin 8) → ℝ)
    (hw : ∀ a b : Fin 8, w (b, a) = -w (a, b)) :
    K.mulVec ((projUpZ.map (Int.cast : ℤ → ℝ)).mulVec w) = (1 / 2 : ℝ) • K.mulVec w := by
  funext p
  change (∑ q : Fin 8 × Fin 8, K p q * ((projUpZ.map (Int.cast : ℤ → ℝ)).mulVec w) q) =
    (1 / 2 : ℝ) * ∑ q : Fin 8 × Fin 8, K p q * w q
  simp_rw [projUp_mulVec_apply]
  suffices h2 : 2 * (∑ q : Fin 8 × Fin 8, K p q * (if q.1 < q.2 then w q else 0)) =
      ∑ q : Fin 8 × Fin 8, K p q * w q by
    linarith
  have hswap_sum : (∑ q : Fin 8 × Fin 8, K p q * (if q.1 < q.2 then w q else 0)) =
      ∑ q : Fin 8 × Fin 8, K p q * (if q.2 < q.1 then w q else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm (Fin 8) (Fin 8)) _ _ (fun ⟨a, b⟩ => ?_)
    change K p (a, b) * (if a < b then w (a, b) else 0) =
      K p (b, a) * (if a < b then w (b, a) else 0)
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte]; rw [hK p a b, hw a b]; ring
    · simp only [hab, ↓reduceIte, mul_zero]
  conv_lhs => rw [two_mul]
  conv_lhs => rhs; rw [hswap_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ⟨a, b⟩ _ => ?_)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hnot : ¬ b < a := not_lt.mpr (le_of_lt hlt)
    simp only [hlt, hnot, ↓reduceIte, mul_zero, add_zero]
  · have h0 : w (a, a) = 0 := by have := hw a a; linarith
    have hn : ¬ a < a := lt_irrefl a
    simp only [hn, ↓reduceIte, h0, mul_zero, add_zero]
  · have hnot : ¬ a < b := not_lt.mpr (le_of_lt hgt)
    simp only [hgt, hnot, ↓reduceIte, mul_zero, zero_add]

/-- For every exterior-integral class `c ∈ L_R(Λ)`, both `W a₁ a₂` and `λ = W b²` are integers,
where `W = ϖ / 4`, `a₁ = 2 σ₁(c₂₀)`, `a₂ = 2 σ₁(c₀₂)`, and `b = σ₁(c₁₁)`. -/
theorem deg4_cross_eigenvalues_int {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (c : HermitianModelClass F) (hint : c.IsIntegralOn L) :
    let W := L.varpi / 4
    let a₁ := 2 * L.σ₁ (c.mat 2 0)
    let a₂ := 2 * L.σ₁ (c.mat 0 2)
    let b := L.σ₁ (c.mat 1 1)
    (∃ m₁ : ℤ, W * (a₁ * a₂) = (m₁ : ℝ)) ∧
    (∃ m₂ : ℤ, W * b ^ 2 = (m₂ : ℝ)) := by
  intro W a₁ a₂ b
  obtain ⟨W_q, hWq_ne, hvp⟩ := exists_rat_varpi_quarter L
  have hW_eq : W = (W_q : ℝ) := by
    dsimp [W]; rw [hvp]; ring
  have hW_ne : W ≠ 0 := by
    rw [hW_eq]; exact Rat.cast_ne_zero.mpr hWq_ne
  obtain ⟨Q₀, hs1, ht1⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
  let B : Matrix (Fin 8) (Fin 8) ℝ := stdBasisMatrix L Q₀
  have hB_det : B.det = W := stdBasisMatrix_det_eq_varpi_div_four L Q₀ hs1 ht1
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rw [hB_det]; exact hW_ne)
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_unit
  have hBinvB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB_unit
  have hkron_inv : kron2 B * kron2 B⁻¹ = 1 ∧ kron2 B⁻¹ * kron2 B = 1 := by
    exact ⟨by rw [← kron2_mul, hBBinv, kron2_one], by rw [← kron2_mul, hBinvB, kron2_one]⟩
  have hkronT_inv : (kron2 B)ᵀ * (kron2 B⁻¹)ᵀ = 1 ∧ (kron2 B⁻¹)ᵀ * (kron2 B)ᵀ = 1 := by
    constructor
    · rw [← Matrix.transpose_mul, hkron_inv.2, Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, hkron_inv.1, Matrix.transpose_one]
  let C0 : (Fin 4 → (Fin 8 → ℝ)) → ℝ := fun v =>
    (a₁ / 2) * extPow2 stdTh1R 2 v + b * stdThetaMonomial 1 1 v +
      (a₂ / 2) * extPow2 stdTh2R 2 v
  have hC0_alt : IsAltForm C0 := by
    intro v σ; dsimp [C0]
    rw [isAltForm_extPow2 stdTh1R 2 v σ, isAltForm_stdThetaMonomial 1 1 v σ,
      isAltForm_extPow2 stdTh2R 2 v σ]; ring
  have hC0_lin : IsKLinearInSlots ℝ (RingHom.id ℝ) C0 := by
    refine ⟨fun k v u₁ u₂ => ?_, fun k v r u => ?_⟩
    · dsimp [C0]
      rw [(isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh1R 2).map_add_slot,
        (isRLinear_stdThetaMonomial 1 1).map_add_slot,
        (isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh2R 2).map_add_slot]
      ring
    · dsimp [C0]
      rw [(isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh1R 2).map_smul_slot,
        (isRLinear_stdThetaMonomial 1 1).map_smul_slot,
        (isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh2R 2).map_smul_slot]
      dsimp; ring
  have hdeg2_eq : ∀ v : Fin 4 → (Fin 4 → F),
      c.degreeForm L 2 v = C0 (stdEmbed L Q₀ ∘ v) := by
    intro v
    have hm20 := thetaMonomial_eq_std L Q₀ hs1 ht1 2 0 v
    have hm11 := thetaMonomial_eq_std L Q₀ hs1 ht1 1 1 v
    have hm02 := thetaMonomial_eq_std L Q₀ hs1 ht1 0 2 v
    have h20 : stdThetaMonomial 2 0 (stdEmbed L Q₀ ∘ v) =
        extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) := by
      change extWedge (extPow2 stdTh1R 2) (extPow2 stdTh2R 0) (stdEmbed L Q₀ ∘ v) = _
      have hz0 : ∀ u, extPow2 stdTh2R 0 u = 1 := fun _ => rfl
      dsimp only [extWedge]
      simp only [hz0]
      have hterm : ∀ π : Equiv.Perm (Fin (4 + 0)),
          ((Equiv.Perm.sign π : ℤ) : ℝ) *
            extPow2 stdTh1R 2 (fun i : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.castAdd 0 i))) * 1 =
          extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) := by
        intro π
        have hc : (fun i : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.castAdd 0 i))) =
            (stdEmbed L Q₀ ∘ v) ∘ π := by funext i; rfl
        rw [hc, isAltForm_extPow2 stdTh1R 2 _ π]
        have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> { rw [h]; norm_num }
        linear_combination extPow2 stdTh1R 2 (stdEmbed L Q₀ ∘ v) * hsq
      rw [Finset.sum_congr rfl (fun π _ => hterm π)]
      have hcard : Fintype.card (Equiv.Perm (Fin (4 + 0))) = 24 := by decide
      have hf4 : Nat.factorial 4 = 24 := by decide
      have hf0 : Nat.factorial 0 = 1 := by decide
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hf4, hf0]
      norm_num
      ring
    have h02 : stdThetaMonomial 0 2 (stdEmbed L Q₀ ∘ v) =
        extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) := by
      change extWedge (extPow2 stdTh1R 0) (extPow2 stdTh2R 2) (stdEmbed L Q₀ ∘ v) = _
      have hz0 : ∀ u, extPow2 stdTh1R 0 u = 1 := fun _ => rfl
      dsimp only [extWedge]
      simp only [hz0]
      have hterm : ∀ π : Equiv.Perm (Fin (0 + 4)),
          ((Equiv.Perm.sign π : ℤ) : ℝ) * 1 *
            extPow2 stdTh2R 2 (fun j : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.natAdd 0 j))) =
          extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) := by
        intro π
        have hc : (fun j : Fin 4 => (stdEmbed L Q₀ ∘ v) (π (Fin.natAdd 0 j))) =
            (stdEmbed L Q₀ ∘ v) ∘ π := by funext j; fin_cases j <;> rfl
        rw [hc, isAltForm_extPow2 stdTh2R 2 _ π]
        have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> { rw [h]; norm_num }
        linear_combination extPow2 stdTh2R 2 (stdEmbed L Q₀ ∘ v) * hsq
      rw [Finset.sum_congr rfl (fun π _ => hterm π)]
      have hcard : Fintype.card (Equiv.Perm (Fin (0 + 4))) = 24 := by decide
      have hf4 : Nat.factorial 4 = 24 := by decide
      have hf0 : Nat.factorial 0 = 1 := by decide
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hf4, hf0]
      norm_num
      ring
    unfold HermitianModelClass.degreeForm
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceDIte]
    have hc02 : castForm rfl (L.thetaMonomial 0 2) v = L.thetaMonomial 0 2 v := rfl
    have hc11 : castForm rfl (L.thetaMonomial 1 1) v = L.thetaMonomial 1 1 v := rfl
    have hc20 : castForm rfl (L.thetaMonomial 2 0) v = L.thetaMonomial 2 0 v := rfl
    rw [hc02, hc11, hc20, hm20, hm11, hm02, h20, h02]
    dsimp [C0, a₁, a₂, b]
    ring
  let b_B : Fin 8 → (Fin 8 → ℝ) := fun row => ∑ col : Fin 8, B row col • stdBasis8 col
  have hb_B : ∀ i : Fin 8, stdEmbed L Q₀ (L.basisVec i) = b_B i :=
    stdEmbed_basisVec_eq_sum L Q₀
  have hKC_eq : form4Mat (c.degreeForm L 2) L.basisVec = form4Mat C0 b_B := by
    ext ⟨i, j⟩ ⟨k, l⟩
    dsimp [form4Mat]
    rw [hdeg2_eq]
    have h4 : stdEmbed L Q₀ ∘ ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l] =
        ![b_B i, b_B j, b_B k, b_B l] := by
      funext m; fin_cases m <;> simp [hb_B]
    rw [h4]
  have hKsC_eq : sharp4Mat (c.degreeForm L 2) L.basisVec = sharp4Mat C0 b_B := by
    ext ⟨i, j⟩ ⟨k, l⟩
    dsimp [sharp4Mat, sharpFromPerm]
    split_ifs with hinj
    · congr 1
      rw [hdeg2_eq]
      congr 1
      funext m; simp [hb_B]
    · rfl
  have hconj : (form4Mat C0 b_B * sharp4Mat C0 b_B) * kron2 B =
      W • (kron2 B * (form4Mat C0 stdBasis8 * sharp4Mat C0 stdBasis8)) := by
    have h1 := form4Mat_pullback hC0_lin B stdBasis8
    have h2 := sharp4Mat_pullback hC0_alt hC0_lin B stdBasis8
    change (form4Mat C0 b_B * sharp4Mat C0 b_B) * kron2 B = _
    have h2' : sharp4Mat C0 b_B * kron2 B = W • ((kron2 B⁻¹)ᵀ * sharp4Mat C0 stdBasis8) := by
      have hm := congrArg (fun X => (kron2 B⁻¹)ᵀ * X) h2
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hkronT_inv.2, Matrix.one_mul,
        Matrix.mul_smul, hB_det] at hm
      exact hm
    rw [Matrix.mul_assoc, h2', h1, Matrix.mul_smul]
    congr 1
    calc (kron2 B * form4Mat C0 stdBasis8 * (kron2 B)ᵀ) * ((kron2 B⁻¹)ᵀ * sharp4Mat C0 stdBasis8)
        = kron2 B * form4Mat C0 stdBasis8 * ((kron2 B)ᵀ * (kron2 B⁻¹)ᵀ) * sharp4Mat C0 stdBasis8 := by
            simp only [Matrix.mul_assoc]
      _ = kron2 B * (form4Mat C0 stdBasis8 * sharp4Mat C0 stdBasis8) := by
            rw [hkronT_inv.1, Matrix.mul_one, Matrix.mul_assoc]
  -- Build the `64 × 64` integer matrix `M_Z`
  have hbas_int := (isIntegralOn_iff_basis L c).mp hint 2 (by omega)
  choose C_Z hC_Z using hbas_int
  let K_CZ : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℤ :=
    Matrix.of fun p q => C_Z ![p.1, p.2, q.1, q.2]
  let K_sCZ : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℤ :=
    Matrix.of fun p q =>
      if Function.Injective (![p.1, p.2, q.1, q.2] : Fin 4 → Fin 8) then
        let π := permOfQuad p.1 p.2 q.1 q.2
        (Equiv.Perm.sign π : ℤ) * C_Z (fun m : Fin 4 => π (Fin.natAdd 4 m))
      else 0
  have hKCZ_cast : K_CZ.map (Int.cast : ℤ → ℝ) = form4Mat C0 b_B := by
    rw [← hKC_eq]
    ext ⟨i, j⟩ ⟨k, l⟩
    dsimp [K_CZ, form4Mat]
    have h4 : (L.basisVec ∘ ![i, j, k, l]) =
        ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l] := by
      funext m; fin_cases m <;> rfl
    rw [← hC_Z ![i, j, k, l], h4]
  have hKsCZ_cast : K_sCZ.map (Int.cast : ℤ → ℝ) = sharp4Mat C0 b_B := by
    rw [← hKsC_eq]
    ext ⟨i, j⟩ ⟨k, l⟩
    dsimp [K_sCZ, sharp4Mat, sharpFromPerm]
    split_ifs with hinj
    · push_cast
      rw [← hC_Z (fun m : Fin 4 => permOfQuad i j k l (Fin.natAdd 4 m))]
      rfl
    · simp
  let M_Z : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℤ := projUpZ * K_CZ * projUpZ * K_sCZ
  have hKC_skew : ∀ p : Fin 8 × Fin 8, ∀ x y : Fin 8,
      form4Mat C0 b_B p (y, x) = -form4Mat C0 b_B p (x, y) := by
    intro ⟨p₁, p₂⟩ x y
    dsimp [form4Mat]
    have hc : ![b_B p₁, b_B p₂, b_B y, b_B x] =
        ![b_B p₁, b_B p₂, b_B x, b_B y] ∘ Equiv.swap (2 : Fin 4) 3 := by
      funext m; fin_cases m <;> rfl
    rw [hc, hC0_alt _ (Equiv.swap 2 3), Equiv.Perm.sign_swap (by decide)]
    norm_num
  have hKC_row_skew : ∀ q : Fin 8 × Fin 8, ∀ x y : Fin 8,
      form4Mat C0 b_B (y, x) q = -form4Mat C0 b_B (x, y) q := by
    intro ⟨q₁, q₂⟩ x y
    dsimp [form4Mat]
    have hc : ![b_B y, b_B x, b_B q₁, b_B q₂] =
        ![b_B x, b_B y, b_B q₁, b_B q₂] ∘ Equiv.swap (0 : Fin 4) 1 := by
      funext m; fin_cases m <;> rfl
    rw [hc, hC0_alt _ (Equiv.swap 0 1), Equiv.Perm.sign_swap (by decide)]
    norm_num
  have hsC_alt_bB : IsAltForm (sharpFromPerm (r := 4) (s := 4)
      (fun f => permOfQuad (f 0) (f 1) (f 2) (f 3)) C0 b_B) :=
    isAltForm_sharpFromPerm permOfQuad_castAdd hC0_alt b_B
  have hKsC_skew : ∀ p : Fin 8 × Fin 8, ∀ x y : Fin 8,
      sharp4Mat C0 b_B p (y, x) = -sharp4Mat C0 b_B p (x, y) := by
    intro ⟨p₁, p₂⟩ x y
    dsimp [sharp4Mat]
    have hc : (![p₁, p₂, y, x] : Fin 4 → Fin 8) = ![p₁, p₂, x, y] ∘ Equiv.swap (2 : Fin 4) 3 := by
      funext m; fin_cases m <;> rfl
    rw [hc, hsC_alt_bB _ (Equiv.swap 2 3), Equiv.Perm.sign_swap (by decide)]
    norm_num
  have hKsC_row_skew : ∀ q : Fin 8 × Fin 8, ∀ x y : Fin 8,
      sharp4Mat C0 b_B (y, x) q = -sharp4Mat C0 b_B (x, y) q := by
    intro ⟨q₁, q₂⟩ x y
    dsimp [sharp4Mat]
    have hc : (![y, x, q₁, q₂] : Fin 4 → Fin 8) = ![x, y, q₁, q₂] ∘ Equiv.swap (0 : Fin 4) 1 := by
      funext m; fin_cases m <;> rfl
    rw [hc, hsC_alt_bB _ (Equiv.swap 0 1), Equiv.Perm.sign_swap (by decide)]
    norm_num
  have heig_from_std : ∀ (v₀ : (Fin 8 × Fin 8) → ℝ) (lam0 : ℝ),
      v₀ ≠ 0 →
      (∀ x y : Fin 8, v₀ (y, x) = -v₀ (x, y)) →
      (form4Mat C0 stdBasis8 * sharp4Mat C0 stdBasis8).mulVec v₀ = (4 * lam0) • v₀ →
      ∃ u : (Fin 8 × Fin 8) → ℝ, u ≠ 0 ∧
        (M_Z.map (Int.cast : ℤ → ℝ)).mulVec u = (W * lam0) • u := by
    intro v₀ lam0 hv₀_ne hv₀_skew hstd
    let P_R := projUpZ.map (Int.cast : ℤ → ℝ)
    let w := (kron2 B).mulVec v₀
    have hw_skew : ∀ x y : Fin 8, w (y, x) = -w (x, y) := by
      intro x y
      dsimp [w, Matrix.mulVec, dotProduct, kron2]
      have hflip : (∑ r : Fin 8 × Fin 8, B y r.1 * B x r.2 * v₀ r) =
          ∑ r : Fin 8 × Fin 8, B y r.2 * B x r.1 * v₀ (r.2, r.1) :=
        Fintype.sum_equiv (Equiv.prodComm (Fin 8) (Fin 8)) _ _ (fun _ => rfl)
      rw [hflip, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun ⟨r₁, r₂⟩ _ => by
        dsimp
        rw [hv₀_skew r₁ r₂]
        ring)
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv₀_ne
      have hrec : (kron2 B⁻¹).mulVec w = v₀ := by
        dsimp [w]
        rw [Matrix.mulVec_mulVec, hkron_inv.2, Matrix.one_mulVec]
      rw [hw0, Matrix.mulVec_zero] at hrec
      exact hrec.symm
    let u := P_R.mulVec w
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hw_ne
      funext ⟨x, y⟩
      change w (x, y) = 0
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have h1 : u (x, y) = w (x, y) := by
          change (P_R.mulVec w) (x, y) = w (x, y)
          rw [projUp_mulVec_apply]
          simp only [hlt, ↓reduceIte]
        have h2 : u (x, y) = 0 := by rw [hu0]; rfl
        linarith
      · have := hw_skew x x; linarith
      · have h1 : u (y, x) = w (y, x) := by
          change (P_R.mulVec w) (y, x) = w (y, x)
          rw [projUp_mulVec_apply]
          simp only [hgt, ↓reduceIte]
        have h2 : u (y, x) = 0 := by rw [hu0]; rfl
        have h3 := hw_skew x y; linarith
    refine ⟨u, hu_ne, ?_⟩
    have hmap_mul : ∀ (X Y : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℤ),
        (X * Y).map (Int.cast : ℤ → ℝ) = X.map Int.cast * Y.map Int.cast := by
      intro X Y; ext p q; simp [Matrix.mul_apply]
    have hMZ_map : M_Z.map (Int.cast : ℤ → ℝ) =
        P_R * form4Mat C0 b_B * P_R * sharp4Mat C0 b_B := by
      dsimp only [M_Z, P_R]
      rw [hmap_mul, hmap_mul, hmap_mul, hKCZ_cast, hKsCZ_cast]
    rw [hMZ_map]
    simp only [← Matrix.mulVec_mulVec]
    have hs1 : (sharp4Mat C0 b_B).mulVec u = (1 / 2 : ℝ) • (sharp4Mat C0 b_B).mulVec w :=
      mulVec_projUp_of_skew _ hKsC_skew w hw_skew
    rw [hs1, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
    let w₁ := (sharp4Mat C0 b_B).mulVec w
    have hw₁_skew : ∀ x y : Fin 8, w₁ (y, x) = -w₁ (x, y) := by
      intro x y
      dsimp [w₁, Matrix.mulVec, dotProduct]
      simp_rw [hKsC_row_skew _ x y, neg_mul]
      rw [Finset.sum_neg_distrib]
    have hs2 : (form4Mat C0 b_B).mulVec (P_R.mulVec w₁) = (1 / 2 : ℝ) • (form4Mat C0 b_B).mulVec w₁ :=
      mulVec_projUp_of_skew _ hKC_skew w₁ hw₁_skew
    rw [hs2, Matrix.mulVec_smul, smul_smul]
    have hprod : (form4Mat C0 b_B).mulVec w₁ = (4 * W * lam0) • w := by
      dsimp [w₁, w]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hstd, Matrix.mulVec_smul, smul_smul]
      congr 1; ring
    rw [hprod, Matrix.mulVec_smul, smul_smul]
    change (((1 / 2 : ℝ) * (1 / 2) * (4 * W * lam0)) • u) = (W * lam0) • u
    congr 1; ring
  -- Verify rationality of `W * (a₁ * a₂)` and `W * b ^ 2`
  have ha1a2_rat : a₁ * a₂ = ((4 * qNorm (c.mat 2 0) : ℚ) : ℝ) := by
    have h02 : c.mat 0 2 = qConj (c.mat 2 0) := c.isHerm 2 0
    have hqn := qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj (c.mat 2 0)
    dsimp [a₁, a₂]
    rw [h02, ← L.σ₂_eq_conj]
    push_cast
    linear_combination 4 * hqn.symm
  let b_q : ℚ := (1 / 2 : ℚ) * Algebra.trace ℚ F (c.mat 1 1)
  have hb_rat : b = (b_q : ℝ) := by
    have h11 : c.mat 1 1 = qConj (c.mat 1 1) := c.isHerm 1 1
    dsimp [qConj] at h11
    have h2 : c.mat 1 1 = algebraMap ℚ F b_q := by
      dsimp [b_q]
      rw [map_mul, map_div₀, map_one, map_ofNat]
      linear_combination (1 / 2 : F) * h11
    dsimp [b]
    rw [h2, map_algebraMap_rat]
  have hv02_ne : stdSkewVec 0 2 ≠ 0 := by
    intro h; have := congrFun h (0, 2); simp [stdSkewVec, skewPairZ] at this
  have hv04_ne : stdSkewVec 0 4 ≠ 0 := by
    intro h; have := congrFun h (0, 4); simp [stdSkewVec, skewPairZ] at this
  have hskewZ02 : ∀ x y : Fin 8, skewPairZ 0 2 y x = -skewPairZ 0 2 x y := by decide
  have hskewZ04 : ∀ x y : Fin 8, skewPairZ 0 4 y x = -skewPairZ 0 4 x y := by decide
  have hv02_skew : ∀ x y : Fin 8, stdSkewVec 0 2 (y, x) = -stdSkewVec 0 2 (x, y) := by
    intro x y; dsimp [stdSkewVec]; rw [hskewZ02]; push_cast; rfl
  have hv04_skew : ∀ x y : Fin 8, stdSkewVec 0 4 (y, x) = -stdSkewVec 0 4 (x, y) := by
    intro x y; dsimp [stdSkewVec]; rw [hskewZ04]; push_cast; rfl
  obtain ⟨u₁, hu₁_ne, hu₁_eig⟩ := heig_from_std (stdSkewVec 0 2) (a₁ * a₂) hv02_ne hv02_skew
    (by simpa [C0, mul_assoc] using std_eigenvec_02 a₁ b a₂)
  obtain ⟨u₂, hu₂_ne, hu₂_eig⟩ := heig_from_std (stdSkewVec 0 4) (b ^ 2) hv04_ne hv04_skew
    (by simpa [C0] using std_eigenvec_04 a₁ b a₂)
  have hq1 : W * (a₁ * a₂) = ((W_q * (4 * qNorm (c.mat 2 0)) : ℚ) : ℝ) := by
    rw [hW_eq, ha1a2_rat]; push_cast; rfl
  have hq2 : W * b ^ 2 = ((W_q * b_q ^ 2 : ℚ) : ℝ) := by
    rw [hW_eq, hb_rat]; push_cast; rfl
  rw [hq1] at hu₁_eig ⊢
  rw [hq2] at hu₂_eig ⊢
  obtain ⟨m₁, hm₁⟩ := int_of_rat_real_eigenvalue M_Z _ u₁ hu₁_ne hu₁_eig
  obtain ⟨m₂, hm₂⟩ := int_of_rat_real_eigenvalue M_Z _ u₂ hu₂_ne hu₂_eig
  exact ⟨⟨m₁, by exact_mod_cast hm₁⟩, ⟨m₂, by exact_mod_cast hm₂⟩⟩

/-- Integrality of `D(c)`: for every `c ∈ L_R(Λ)` on every full `ℤ`-lattice `Λ`,
`c.deg4Invariant L ∈ ℤ`. -/
theorem deg4Invariant_int_of_isIntegralOn {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (c : HermitianModelClass F) (hint : c.IsIntegralOn L) :
    ∃ m : ℤ, c.deg4Invariant L = (m : ℝ) := by
  obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := deg4_cross_eigenvalues_int L c hint
  refine ⟨m₁ - m₂, ?_⟩
  dsimp [HermitianModelClass.deg4Invariant]
  push_cast
  linarith

end KroneckerT2AndEigenvalues

/-! ### Part 5: Poincaré-Dual Degree-Six Bridge, Evenness of `χ(c)`, and Value Subgroups -/

section ValueSubgroupBridge

/-- Integer additive value subgroup `⟨D(L_R⁴(Λ))⟩_ℤ ⊂ ℤ` generated by all integer values of `D(C)`
on pure degree-`4` exterior-integral classes `C ∈ L_R⁴(Λ)`. -/
def deg4ValueSubgroup {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) : AddSubgroup ℤ :=
  AddSubgroup.closure
    { m : ℤ |
      ∃ C : HermitianModelClass F,
        C.IsPureDegreeFour ∧ C.IsIntegralOn L ∧ C.deg4Invariant L = (m : ℝ) }

private lemma skew_dot_eq_two_sum_lt (A B : (Fin 8 × Fin 8) → ℝ)
    (hA : ∀ x y : Fin 8, A (y, x) = -A (x, y))
    (hB : ∀ x y : Fin 8, B (y, x) = -B (x, y)) :
    (∑ p : Fin 8 × Fin 8, A p * B p) =
      2 * ∑ p : Fin 8 × Fin 8, if p.1 < p.2 then A p * B p else 0 := by
  have hswap : (∑ p : Fin 8 × Fin 8, if p.1 < p.2 then A p * B p else 0) =
      ∑ p : Fin 8 × Fin 8, if p.2 < p.1 then A p * B p else 0 := by
    refine Fintype.sum_equiv (Equiv.prodComm (Fin 8) (Fin 8)) _ _ (fun ⟨x, y⟩ => ?_)
    change (if x < y then A (x, y) * B (x, y) else 0) =
      (if x < y then A (y, x) * B (y, x) else 0)
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte]; rw [hA x y, hB x y]; ring
    · simp only [hxy, ↓reduceIte]
  conv_rhs => rw [two_mul]
  conv_rhs => rhs; rw [hswap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ⟨x, y⟩ _ => ?_)
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hnot : ¬ y < x := not_lt.mpr (le_of_lt hlt)
    simp only [hlt, hnot, ↓reduceIte, add_zero]
  · have h0 : A (x, x) = 0 := by have := hA x x; linarith
    have hn : ¬ x < x := lt_irrefl x
    simp only [hn, ↓reduceIte, h0, zero_mul, add_zero]
  · have hnot : ¬ x < y := not_lt.mpr (le_of_lt hgt)
    simp only [hgt, hnot, ↓reduceIte, zero_add]

private lemma stdTh_dot_sums :
    (∑ p : Fin 8 × Fin 8, stdTh1Z p.1 p.2 * stdTh1Z p.1 p.2) = 4 ∧
    (∑ p : Fin 8 × Fin 8, stdTh2Z p.1 p.2 * stdTh2Z p.1 p.2) = 4 ∧
    (∑ p : Fin 8 × Fin 8, stdTh1Z p.1 p.2 * stdTh2Z p.1 p.2) = 0 := by
  decide

private lemma stdDeg4_contract_stdTh :
    ∀ r s : Fin 8,
      (∑ q : Fin 8 × Fin 8, pf1Z r s q.1 q.2 * stdTh1Z q.1 q.2) = 2 * stdTh1Z r s ∧
      (∑ q : Fin 8 × Fin 8, pf1Z r s q.1 q.2 * stdTh2Z q.1 q.2) = 0 ∧
      (∑ q : Fin 8 × Fin 8, pf2Z r s q.1 q.2 * stdTh1Z q.1 q.2) = 0 ∧
      (∑ q : Fin 8 × Fin 8, pf2Z r s q.1 q.2 * stdTh2Z q.1 q.2) = 2 * stdTh2Z r s ∧
      (∑ q : Fin 8 × Fin 8, w12Z r s q.1 q.2 * stdTh1Z q.1 q.2) = 4 * stdTh2Z r s ∧
      (∑ q : Fin 8 × Fin 8, w12Z r s q.1 q.2 * stdTh2Z q.1 q.2) = 4 * stdTh1Z r s := by
  decide

private lemma extWedge_extPow2_zero_right {V : Type*} (α : (Fin 4 → V) → ℝ) (hα : IsAltForm α)
    (ω : (Fin 2 → V) → ℝ) (v : Fin 4 → V) :
    extWedge α (extPow2 ω 0) v = α v := by
  have hz0 : ∀ u, extPow2 ω 0 u = 1 := fun _ => rfl
  dsimp only [extWedge]
  simp only [hz0]
  have hterm : ∀ π : Equiv.Perm (Fin (4 + 0)),
      ((Equiv.Perm.sign π : ℤ) : ℝ) * α (fun i : Fin 4 => v (π (Fin.castAdd 0 i))) * 1 = α v := by
    intro π
    have hc : (fun i : Fin 4 => v (π (Fin.castAdd 0 i))) = v ∘ π := by funext i; rfl
    rw [hc, hα v π]
    have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> { rw [h]; norm_num }
    linear_combination α v * hsq
  rw [Finset.sum_congr rfl (fun π _ => hterm π)]
  have hcard : Fintype.card (Equiv.Perm (Fin (4 + 0))) = 24 := by decide
  have hf4 : Nat.factorial 4 = 24 := by decide
  have hf0 : Nat.factorial 0 = 1 := by decide
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hf4, hf0]
  norm_num
  ring

private lemma extWedge_extPow2_zero_left {V : Type*} (ω : (Fin 2 → V) → ℝ)
    (β : (Fin 4 → V) → ℝ) (hβ : IsAltForm β) (v : Fin 4 → V) :
    extWedge (extPow2 ω 0) β v = β v := by
  have hz0 : ∀ u, extPow2 ω 0 u = 1 := fun _ => rfl
  dsimp only [extWedge]
  simp only [hz0]
  have hterm : ∀ π : Equiv.Perm (Fin (0 + 4)),
      ((Equiv.Perm.sign π : ℤ) : ℝ) * 1 * β (fun j : Fin 4 => v (π (Fin.natAdd 0 j))) = β v := by
    intro π
    have hc : (fun j : Fin 4 => v (π (Fin.natAdd 0 j))) = v ∘ π := by
      funext j; fin_cases j <;> rfl
    rw [hc, hβ v π]
    have hsq : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> { rw [h]; norm_num }
    linear_combination β v * hsq
  rw [Finset.sum_congr rfl (fun π _ => hterm π)]
  have hcard : Fintype.card (Equiv.Perm (Fin (0 + 4))) = 24 := by decide
  have hf4 : Nat.factorial 4 = 24 := by decide
  have hf0 : Nat.factorial 0 = 1 := by decide
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hf4, hf0]
  norm_num
  ring

/-- Construct a pure degree-`4` Hermitian class with `(2 c₂₀, 2 c₀₂, c₁₁) = (x, qConj x, y)`. -/
def mkPureDeg4 {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (x : F) (y : ℚ) : HermitianModelClass F where
  mat :=
    !![0, 0, qConj x / 2;
       0, algebraMap ℚ F y, 0;
       x / 2, 0, 0]
  isHerm i j := by
    have hhalf : ∀ z : F, qConj (z / 2) = qConj z / 2 := by
      intro z
      have h1 : z / 2 = z * algebraMap ℚ F (1 / 2) := by simp; ring
      rw [h1, qConj_mul_of_embeddings L.σ₁ L.σ₂ L.σ₂_eq_conj, qConj_ratCast L.finrank_eq_two]
      simp; ring
    have hy : qConj (y : F) = (y : F) := qConj_ratCast L.finrank_eq_two y
    fin_cases i <;> fin_cases j <;> simp [qConj_zero, hhalf, qConj_qConj L.finrank_eq_two, hy]

lemma isPureDegreeFour_mkPureDeg4 {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (x : F) (y : ℚ) :
    (mkPureDeg4 L x y).IsPureDegreeFour := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [mkPureDeg4] at hij ⊢

lemma isPureDegreeFour_add {F : Type*} [Field F] [NumberField F]
    {P Q : HermitianModelClass F} (hP : P.IsPureDegreeFour) (hQ : Q.IsPureDegreeFour) :
    (P + Q).IsPureDegreeFour := by
  intro i j hij
  change P.mat i j + Q.mat i j = 0
  rw [hP i j hij, hQ i j hij, add_zero]

lemma isPureDegreeFour_zsmulHerm {F : Type*} [Field F] [NumberField F]
    (m : ℤ) {P : HermitianModelClass F} (hP : P.IsPureDegreeFour) :
    (zsmulHerm m P).IsPureDegreeFour := by
  intro i j hij
  dsimp [zsmulHerm]
  rw [hP i j hij, mul_zero]

lemma mkPureDeg4_deg4Invariant {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (x : F) (y : ℚ) :
    (mkPureDeg4 L x y).deg4Invariant L =
      quadD (L.varpi / 4) (L.σ₁ x) (L.σ₂ x) (y : ℝ) := by
  dsimp [HermitianModelClass.deg4Invariant, mkPureDeg4, quadD]
  congr 1
  simp [map_div₀, map_ofNat, ← L.σ₂_eq_conj x]
  ring

lemma mkPureDeg4_degreeForm_ne_two {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (x : F) (y : ℚ) {k : ℕ} (hk : k ≠ 2)
    (v : Fin (2 * k) → (Fin 4 → F)) :
    (mkPureDeg4 L x y).degreeForm L k v = 0 := by
  unfold HermitianModelClass.degreeForm
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
  split_ifs with hij
  · have h0 : (mkPureDeg4 L x y).mat i j = 0 :=
      isPureDegreeFour_mkPureDeg4 L x y i j (by omega)
    rw [h0, map_zero, zero_mul]
  · rfl

lemma mkPureDeg4_degreeForm_two {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (x : F) (y : ℚ)
    (v : Fin 4 → (Fin 4 → F)) :
    (mkPureDeg4 L x y).degreeForm L 2 v =
      (L.σ₁ x / 2) * L.thetaMonomial 2 0 v +
      (y : ℝ) * L.thetaMonomial 1 1 v +
      (L.σ₂ x / 2) * L.thetaMonomial 0 2 v := by
  unfold HermitianModelClass.degreeForm
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, ↓reduceDIte]
  have hc02 : castForm rfl (L.thetaMonomial 0 2) v = L.thetaMonomial 0 2 v := rfl
  have hc11 : castForm rfl (L.thetaMonomial 1 1) v = L.thetaMonomial 1 1 v := rfl
  have hc20 : castForm rfl (L.thetaMonomial 2 0) v = L.thetaMonomial 2 0 v := rfl
  rw [hc02, hc11, hc20]
  dsimp [mkPureDeg4]
  simp [map_div₀, map_ofNat, ← L.σ₂_eq_conj x]
  ring

lemma isIntegralOn_mkPureDeg4_of_deg2 {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (x : F) (y : ℚ)
    (h2 : ∀ f : Fin 4 → Fin 8, ∃ n : ℤ, (mkPureDeg4 L x y).degreeForm L 2 (L.basisVec ∘ f) = (n : ℝ)) :
    (mkPureDeg4 L x y).IsIntegralOn L := by
  rw [isIntegralOn_iff_basis]
  intro k _ f
  by_cases hk : k = 2
  · subst hk; exact h2 f
  · exact ⟨0, by simp [mkPureDeg4_degreeForm_ne_two L x y hk]⟩

private lemma thetaMonomial_zero_zero {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (v : Fin 0 → (Fin 4 → F)) :
    L.thetaMonomial 0 0 v = 1 := by
  change extWedge (extPow2 L.theta₁ 0) (extPow2 L.theta₂ 0) v = 1
  dsimp [extWedge, extPow2]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin (0 + 0)))) = {1} := by decide
  rw [huniv, Finset.sum_singleton, Equiv.Perm.sign_one]
  norm_num

private lemma stdThetaMonomial_one_zero (w : Fin 2 → (Fin 8 → ℝ)) :
    stdThetaMonomial 1 0 w = stdTh1R w := by
  change extWedge (extPow2 stdTh1R 1) (extPow2 stdTh2R 0) w = stdTh1R w
  rw [extPow2_one_alt isAltForm_stdTh1R]
  dsimp [extWedge, extPow2]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin (2 + 0)))) =
      {1, Equiv.swap (0 : Fin (2 + 0)) 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  have h1 : (fun i : Fin 2 => w ((1 : Equiv.Perm (Fin 2)) (Fin.castAdd 0 i))) = w := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 2 => w ((Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 0 i))) =
      w ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i; fin_cases i <;> rfl
  change ((Nat.factorial 2 * Nat.factorial 0 : ℕ) : ℝ)⁻¹ *
      ((((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) : ℝ) *
        stdTh1R (fun i : Fin 2 => w ((1 : Equiv.Perm (Fin 2)) (Fin.castAdd 0 i))) * 1) +
       (((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : ℝ) *
        stdTh1R (fun i : Fin 2 => w ((Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 0 i))) * 1)) =
      stdTh1R w
  rw [h1, h2, isAltForm_stdTh1R w (Equiv.swap 0 1), Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide)]
  norm_num
  ring

private lemma stdThetaMonomial_zero_one (w : Fin 2 → (Fin 8 → ℝ)) :
    stdThetaMonomial 0 1 w = stdTh2R w := by
  change extWedge (extPow2 stdTh1R 0) (extPow2 stdTh2R 1) w = stdTh2R w
  rw [extPow2_one_alt isAltForm_stdTh2R]
  dsimp [extWedge, extPow2]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin (0 + 2)))) =
      {1, Equiv.swap (0 : Fin (0 + 2)) 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  have h1 : (fun j : Fin 2 => w ((1 : Equiv.Perm (Fin 2)) (Fin.natAdd 0 j))) = w := by
    funext j; fin_cases j <;> rfl
  have h2 : (fun j : Fin 2 => w ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 0 j))) =
      w ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext j; fin_cases j <;> rfl
  change ((Nat.factorial 0 * Nat.factorial 2 : ℕ) : ℝ)⁻¹ *
      ((((Equiv.Perm.sign (1 : Equiv.Perm (Fin 2)) : ℤ) : ℝ) * 1 *
        stdTh2R (fun j : Fin 2 => w ((1 : Equiv.Perm (Fin 2)) (Fin.natAdd 0 j)))) +
       (((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : ℝ) * 1 *
        stdTh2R (fun j : Fin 2 => w ((Equiv.swap (0 : Fin 2) 1) (Fin.natAdd 0 j))))) =
      stdTh2R w
  rw [h1, h2, isAltForm_stdTh2R w (Equiv.swap 0 1), Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide)]
  norm_num
  ring

private lemma form2Vec_pullback {Φ : (Fin 2 → (Fin 8 → ℝ)) → ℝ}
    (hlin : IsKLinearInSlots ℝ (RingHom.id ℝ) Φ)
    (B : Matrix (Fin 8) (Fin 8) ℝ) :
    (fun p : Fin 8 × Fin 8 =>
      Φ ![∑ col, B p.1 col • stdBasis8 col, ∑ col, B p.2 col • stdBasis8 col]) =
    (kron2 B).mulVec (fun q : Fin 8 × Fin 8 => Φ ![stdBasis8 q.1, stdBasis8 q.2]) := by
  funext ⟨i, j⟩
  dsimp [Matrix.mulVec, dotProduct, kron2]
  let M : Fin 2 → Fin 8 → ℝ := fun m col => (![i, j] m |> fun r => B r col)
  have hv : (![∑ col, B i col • stdBasis8 col, ∑ col, B j col • stdBasis8 col] :
      Fin 2 → (Fin 8 → ℝ)) = (fun m : Fin 2 => ∑ col : Fin 8, M m col • stdBasis8 col) := by
    funext m; fin_cases m <;> rfl
  rw [hv, hlin.expand_all M stdBasis8]
  symm
  refine Fintype.sum_equiv fin2Equiv _ _ (fun ⟨a, b⟩ => ?_)
  simp only [fin2Equiv, Equiv.coe_fn_mk, Fin.prod_univ_two]
  have he : (stdBasis8 ∘ ![a, b]) = ![stdBasis8 a, stdBasis8 b] := by
    funext m; fin_cases m <;> rfl
  rw [he]
  dsimp [M]

private lemma mukaiSelfPairing_trace_identity
    (W r z a₁ a₂ b g₁ g₂ h₁ h₂ : ℝ) (hW : W ≠ 0) :
    let S : Matrix (Fin 4) (Fin 4) ℝ :=
      !![r,  g₁, g₂, b;
         g₁, a₁, b,  h₁ / W;
         g₂, b,  a₂, h₂ / W;
         b,  h₁ / W, h₂ / W, z / W]
    W * Matrix.trace ((S * HermitianModelClass.surfacePairingMatrix) *
        (S * HermitianModelClass.surfacePairingMatrix)) =
      2 * (r * z + W * (a₁ * a₂) + 2 * (W * b ^ 2) - 2 * (g₁ * h₂ + g₂ * h₁)) := by
  intro S
  simp [Matrix.trace, Fin.sum_univ_four, S, HermitianModelClass.surfacePairingMatrix]
  field_simp [hW]
  ring

private lemma deg4_add_polar {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (P Q : HermitianModelClass F) :
    (P + Q).deg4Invariant L - P.deg4Invariant L - Q.deg4Invariant L =
      polarD (L.varpi / 4)
        (2 * L.σ₁ (P.mat 2 0)) (2 * L.σ₁ (P.mat 0 2)) (L.σ₁ (P.mat 1 1))
        (2 * L.σ₁ (Q.mat 2 0)) (2 * L.σ₁ (Q.mat 0 2)) (L.σ₁ (Q.mat 1 1)) := by
  have hmat : ∀ a b : Fin 3, (P + Q).mat a b = P.mat a b + Q.mat a b := fun _ _ => rfl
  dsimp [HermitianModelClass.deg4Invariant, polarD, quadD]
  simp only [hmat, map_add]
  ring

private lemma deg4_mem_valueSubgroup {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) {C : HermitianModelClass F}
    (hpure : C.IsPureDegreeFour) (hint : C.IsIntegralOn L) :
    ∃ m : ℤ, m ∈ deg4ValueSubgroup L ∧ C.deg4Invariant L = (m : ℝ) := by
  obtain ⟨m, hm⟩ := deg4Invariant_int_of_isIntegralOn L C hint
  exact ⟨m, AddSubgroup.subset_closure ⟨C, hpure, hint, hm⟩, hm⟩

/-- Core Poincaré-dual degree-`6` bridge for any exterior-integral class `c ∈ L_R(Λ)`:
simultaneously proves `χ(c) ∈ 2ℤ` and decomposes `Π(c) = 4 m` with `m ∈ deg4ValueSubgroup L`. -/
theorem poincare_dual_bridge_core {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (c : HermitianModelClass F) (hint : c.IsIntegralOn L) :
    (∃ m_chi : ℤ, c.mukaiSelfPairing L = (2 * m_chi : ℝ)) ∧
    (∃ m : ℤ, m ∈ deg4ValueSubgroup L ∧ c.quarticInvariant L = 4 * (m : ℝ)) := by
  obtain ⟨W_q, hWq_ne, hvp⟩ := exists_rat_varpi_quarter L
  let W : ℝ := L.varpi / 4
  have hW_eq : W = (W_q : ℝ) := by dsimp [W]; rw [hvp]; ring
  have hW_ne : W ≠ 0 := by rw [hW_eq]; exact Rat.cast_ne_zero.mpr hWq_ne
  obtain ⟨Q₀, hs1, ht1⟩ := exists_unit_symp_quadruple L.E L.E_alt L.E_nondeg
  let B : Matrix (Fin 8) (Fin 8) ℝ := stdBasisMatrix L Q₀
  have hB_det : B.det = W := stdBasisMatrix_det_eq_varpi_div_four L Q₀ hs1 ht1
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr (by rw [hB_det]; exact hW_ne)
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_unit
  have hBinvB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB_unit
  have hkron_inv : kron2 B * kron2 B⁻¹ = 1 ∧ kron2 B⁻¹ * kron2 B = 1 :=
    ⟨by rw [← kron2_mul, hBBinv, kron2_one], by rw [← kron2_mul, hBinvB, kron2_one]⟩
  have hkronT_inv : (kron2 B)ᵀ * (kron2 B⁻¹)ᵀ = 1 ∧ (kron2 B⁻¹)ᵀ * (kron2 B)ᵀ = 1 := by
    refine ⟨?_, ?_⟩
    · rw [← Matrix.transpose_mul, hkron_inv.2, Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, hkron_inv.1, Matrix.transpose_one]
  let b_B : Fin 8 → (Fin 8 → ℝ) := fun row => ∑ col : Fin 8, B row col • stdBasis8 col
  have hb_B : ∀ i : Fin 8, stdEmbed L Q₀ (L.basisVec i) = b_B i :=
    stdEmbed_basisVec_eq_sum L Q₀
  let r : ℝ := L.σ₁ (c.mat 0 0)
  let g₁ : ℝ := L.σ₁ (c.mat 1 0)
  let g₂ : ℝ := L.σ₁ (c.mat 0 1)
  let a₁ : ℝ := 2 * L.σ₁ (c.mat 2 0)
  let a₂ : ℝ := 2 * L.σ₁ (c.mat 0 2)
  let b : ℝ := L.σ₁ (c.mat 1 1)
  let h₁ : ℝ := 2 * W * L.σ₁ (c.mat 2 1)
  let h₂ : ℝ := 2 * W * L.σ₁ (c.mat 1 2)
  let z : ℝ := L.varpi * L.σ₁ (c.mat 2 2)
  have hbas := (isIntegralOn_iff_basis L c).mp hint
  -- Step 1: `r ∈ ℤ` and `z ∈ ℤ` from degrees `0` and `8`, plus `W a₁ a₂, W b² ∈ ℤ`
  obtain ⟨r_Z, hr_Z_raw⟩ := hbas 0 (by omega) Fin.elim0
  have hr_Z : r = (r_Z : ℝ) := by
    unfold HermitianModelClass.degreeForm at hr_Z_raw
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three] at hr_Z_raw
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceDIte] at hr_Z_raw
    have hc00 : castForm rfl (L.thetaMonomial 0 0) (L.basisVec ∘ Fin.elim0) =
        L.thetaMonomial 0 0 (L.basisVec ∘ Fin.elim0) := rfl
    rw [hc00, thetaMonomial_zero_zero] at hr_Z_raw
    dsimp [r]; linarith
  obtain ⟨z_Z, hz_Z_raw⟩ := hbas 4 (by omega) id
  have hz_Z : z = (z_Z : ℝ) := by
    unfold HermitianModelClass.degreeForm at hz_Z_raw
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three] at hz_Z_raw
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceDIte] at hz_Z_raw
    have hc22 : castForm rfl (L.thetaMonomial 2 2) (L.basisVec ∘ id) = L.varpi := rfl
    rw [hc22] at hz_Z_raw
    dsimp [z]; linarith
  obtain ⟨⟨ma_Z, hma_Z⟩, ⟨lam_Z, hlam_Z⟩⟩ := deg4_cross_eigenvalues_int L c hint
  -- Step 2: `L_vec` (degree `2`) and `H_lat = sharp2Vec U` (degree `6`) on `Fin 8 × Fin 8`
  let L_vec : (Fin 8 × Fin 8) → ℝ := fun p => c.degreeForm L 1 ![L.basisVec p.1, L.basisVec p.2]
  let H_lat : (Fin 8 × Fin 8) → ℝ := sharp2Vec (c.degreeForm L 3) L.basisVec
  choose L_Z_fn hL_Z_fn using hbas 1 (by omega)
  let L_Z : (Fin 8 × Fin 8) → ℤ := fun p => L_Z_fn ![p.1, p.2]
  have hLZ_cast : ∀ p : Fin 8 × Fin 8, L_vec p = (L_Z p : ℝ) := by
    intro ⟨i, j⟩
    dsimp [L_vec, L_Z]
    have h2 : (L.basisVec ∘ ![i, j]) = ![L.basisVec i, L.basisVec j] := by
      funext m; fin_cases m <;> rfl
    rw [← hL_Z_fn ![i, j], h2]
  choose C_Z hC_Z using hbas 2 (by omega)
  choose U_Z hU_Z using hbas 3 (by omega)
  let H_Z : (Fin 8 × Fin 8) → ℤ := fun p =>
    if Function.Injective (![p.1, p.2] : Fin 2 → Fin 8) then
      let π := permOfPair p.1 p.2
      (Equiv.Perm.sign π : ℤ) * U_Z (fun m : Fin 6 => π (Fin.natAdd 2 m))
    else 0
  have hHZ_cast : ∀ p : Fin 8 × Fin 8, H_lat p = (H_Z p : ℝ) := by
    intro ⟨i, j⟩
    dsimp [H_lat, sharp2Vec, sharpFromPerm, H_Z]
    split_ifs with hinj
    · push_cast
      rw [← hU_Z (fun m : Fin 6 => permOfPair i j (Fin.natAdd 2 m))]
      rfl
    · simp
  have hL_skew : ∀ x y : Fin 8, L_vec (y, x) = -L_vec (x, y) := by
    intro x y
    dsimp [L_vec]
    have hc : ![L.basisVec y, L.basisVec x] =
        ![L.basisVec x, L.basisVec y] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext m; fin_cases m <;> rfl
    rw [hc, isAltForm_degreeForm L c 1 _ (Equiv.swap 0 1), Equiv.Perm.sign_swap (by decide)]
    norm_num
  have hH_alt : IsAltForm (sharpFromPerm (r := 2) (s := 6)
      (fun f => permOfPair (f 0) (f 1)) (c.degreeForm L 3) L.basisVec) :=
    isAltForm_sharpFromPerm permOfPair_castAdd (isAltForm_degreeForm L c 3) L.basisVec
  have hH_skew : ∀ x y : Fin 8, H_lat (y, x) = -H_lat (x, y) := by
    intro x y
    dsimp [H_lat, sharp2Vec]
    have hc : (![y, x] : Fin 2 → Fin 8) = ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext m; fin_cases m <;> rfl
    rw [hc, hH_alt _ (Equiv.swap 0 1), Equiv.Perm.sign_swap (by decide)]
    norm_num
  -- Pullbacks of degree-`2`, degree-`4`, and degree-`6` forms to `stdEmbed L Q₀`
  let L0 : (Fin 2 → (Fin 8 → ℝ)) → ℝ := fun w => g₁ * stdTh1R w + g₂ * stdTh2R w
  have hL0_lin : IsKLinearInSlots ℝ (RingHom.id ℝ) L0 := by
    refine ⟨fun k w u₁ u₂ => ?_, fun k w s u => ?_⟩
    · dsimp [L0]; rw [isRLinear_stdTh1R.map_add_slot, isRLinear_stdTh2R.map_add_slot]; ring
    · dsimp [L0]; rw [isRLinear_stdTh1R.map_smul_slot, isRLinear_stdTh2R.map_smul_slot]; dsimp; ring
  have hdeg1_eq : ∀ v : Fin 2 → (Fin 4 → F),
      c.degreeForm L 1 v = L0 (stdEmbed L Q₀ ∘ v) := by
    intro v
    have hm10 := thetaMonomial_eq_std L Q₀ hs1 ht1 1 0 v
    have hm01 := thetaMonomial_eq_std L Q₀ hs1 ht1 0 1 v
    unfold HermitianModelClass.degreeForm
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, ↓reduceDIte]
    have hc01 : castForm rfl (L.thetaMonomial 0 1) v = L.thetaMonomial 0 1 v := rfl
    have hc10 : castForm rfl (L.thetaMonomial 1 0) v = L.thetaMonomial 1 0 v := rfl
    rw [hc01, hc10, hm10, hm01, stdThetaMonomial_one_zero, stdThetaMonomial_zero_one]
    dsimp [L0, g₁, g₂]; ring
  have hL_pull : L_vec = (kron2 B).mulVec
      (fun q : Fin 8 × Fin 8 => g₁ * (stdTh1Z q.1 q.2 : ℝ) + g₂ * (stdTh2Z q.1 q.2 : ℝ)) := by
    have h1 : L_vec = (fun p : Fin 8 × Fin 8 => L0 ![b_B p.1, b_B p.2]) := by
      funext ⟨i, j⟩
      dsimp [L_vec]
      rw [hdeg1_eq]
      have h2 : stdEmbed L Q₀ ∘ ![L.basisVec i, L.basisVec j] = ![b_B i, b_B j] := by
        funext m; fin_cases m <;> simp [hb_B]
      rw [h2]
    rw [h1, form2Vec_pullback hL0_lin B]
    congr 1; funext ⟨i, j⟩
    dsimp [L0]; rw [stdTh1R_stdBasis8, stdTh2R_stdBasis8]
  let U0 : (Fin 6 → (Fin 8 → ℝ)) → ℝ := fun w =>
    (h₁ / (2 * W)) * stdThetaMonomial 2 1 w + (h₂ / (2 * W)) * stdThetaMonomial 1 2 w
  have hU0_alt : IsAltForm U0 := by
    intro w σ; dsimp [U0]
    rw [isAltForm_stdThetaMonomial 2 1 w σ, isAltForm_stdThetaMonomial 1 2 w σ]; ring
  have hU0_lin : IsKLinearInSlots ℝ (RingHom.id ℝ) U0 := by
    refine ⟨fun k w u₁ u₂ => ?_, fun k w s u => ?_⟩
    · dsimp [U0]
      rw [(isRLinear_stdThetaMonomial 2 1).map_add_slot,
        (isRLinear_stdThetaMonomial 1 2).map_add_slot]; ring
    · dsimp [U0]
      rw [(isRLinear_stdThetaMonomial 2 1).map_smul_slot,
        (isRLinear_stdThetaMonomial 1 2).map_smul_slot]; dsimp; ring
  have hdeg3_eq : ∀ v : Fin 6 → (Fin 4 → F),
      c.degreeForm L 3 v = U0 (stdEmbed L Q₀ ∘ v) := by
    intro v
    have hm21 := thetaMonomial_eq_std L Q₀ hs1 ht1 2 1 v
    have hm12 := thetaMonomial_eq_std L Q₀ hs1 ht1 1 2 v
    unfold HermitianModelClass.degreeForm
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, ↓reduceDIte]
    have hc12 : castForm rfl (L.thetaMonomial 1 2) v = L.thetaMonomial 1 2 v := rfl
    have hc21 : castForm rfl (L.thetaMonomial 2 1) v = L.thetaMonomial 2 1 v := rfl
    rw [hc12, hc21, hm21, hm12]
    dsimp [U0, h₁, h₂]
    field_simp [hW_ne]; ring
  have hH_bB : H_lat = sharp2Vec U0 b_B := by
    funext ⟨i, j⟩
    dsimp [H_lat, sharp2Vec, sharpFromPerm]
    split_ifs with hinj
    · congr 1
      rw [hdeg3_eq]
      congr 1; funext m; simp [hb_B]
    · rfl
  let η₀ : (Fin 2 → (Fin 8 → ℝ)) → ℝ := fun w => h₂ * stdTh1R w + h₁ * stdTh2R w
  have hη₀_alt : IsAltForm η₀ := by
    intro w σ; dsimp [η₀]; rw [isAltForm_stdTh1R w σ, isAltForm_stdTh2R w σ]; ring
  have hη₀_lin : IsKLinearInSlots ℝ (RingHom.id ℝ) η₀ := by
    refine ⟨fun k w u₁ u₂ => ?_, fun k w s u => ?_⟩
    · dsimp [η₀]; rw [isRLinear_stdTh1R.map_add_slot, isRLinear_stdTh2R.map_add_slot]; ring
    · dsimp [η₀]; rw [isRLinear_stdTh1R.map_smul_slot, isRLinear_stdTh2R.map_smul_slot]; dsimp; ring
  have hH_pull : (kron2 B)ᵀ.mulVec H_lat =
      (fun q : Fin 8 × Fin 8 => η₀ ![stdBasis8 q.1, stdBasis8 q.2]) := by
    rw [hH_bB, sharp2Vec_pullback hU0_alt hU0_lin B stdBasis8, hB_det]
    funext ⟨i, j⟩
    have hlin_s : sharp2Vec U0 stdBasis8 (i, j) =
        (h₁ / (2 * W)) * sharp2Vec (stdThetaMonomial 2 1) stdBasis8 (i, j) +
        (h₂ / (2 * W)) * sharp2Vec (stdThetaMonomial 1 2) stdBasis8 (i, j) := by
      dsimp [sharp2Vec, sharpFromPerm, U0]
      split_ifs <;> ring
    change W * sharp2Vec U0 stdBasis8 (i, j) = _
    rw [hlin_s, sharp2Vec_stdThetaMonomial_21, sharp2Vec_stdThetaMonomial_12]
    dsimp [η₀]
    field_simp [hW_ne]; ring
  -- Step 3: `intLU = 2 (g₁ h₂ + g₂ h₁) ∈ ℤ` and `χ(c) ∈ 2ℤ`
  let intLU_Z : ℤ := ∑ p : Fin 8 × Fin 8, if p.1 < p.2 then L_Z p * H_Z p else 0
  have hintLU_eq : 2 * (g₁ * h₂ + g₂ * h₁) = (intLU_Z : ℝ) := by
    have hdot_int : (∑ p : Fin 8 × Fin 8, L_vec p * H_lat p) = 2 * (intLU_Z : ℝ) := by
      rw [skew_dot_eq_two_sum_lt L_vec H_lat hL_skew hH_skew]
      dsimp [intLU_Z]; push_cast
      congr 1; refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [hLZ_cast p, hHZ_cast p]
    have hdot_std : (∑ p : Fin 8 × Fin 8, L_vec p * H_lat p) = 4 * (g₁ * h₂ + g₂ * h₁) := by
      let stdL : (Fin 8 × Fin 8) → ℝ :=
        fun q => g₁ * (stdTh1Z q.1 q.2 : ℝ) + g₂ * (stdTh2Z q.1 q.2 : ℝ)
      have hL_eq : L_vec = (kron2 B).mulVec stdL := hL_pull
      have hswap_mv : (∑ p : Fin 8 × Fin 8, ((kron2 B).mulVec stdL) p * H_lat p) =
          ∑ q : Fin 8 × Fin 8, stdL q * (((kron2 B)ᵀ.mulVec H_lat) q) := by
        dsimp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        simp_rw [mul_comm (kron2 B _ q) (stdL q), mul_assoc, ← Finset.mul_sum]
      rw [hL_eq, hswap_mv, hH_pull]
      have hrew : ∀ q : Fin 8 × Fin 8,
          stdL q * η₀ ![stdBasis8 q.1, stdBasis8 q.2] =
            g₁ * h₂ * ((stdTh1Z q.1 q.2 * stdTh1Z q.1 q.2 : ℤ) : ℝ) +
            g₂ * h₁ * ((stdTh2Z q.1 q.2 * stdTh2Z q.1 q.2 : ℤ) : ℝ) +
            (g₁ * h₁ + g₂ * h₂) * ((stdTh1Z q.1 q.2 * stdTh2Z q.1 q.2 : ℤ) : ℝ) := by
        intro ⟨a, b'⟩
        dsimp [stdL, η₀]
        rw [stdTh1R_stdBasis8, stdTh2R_stdBasis8]
        push_cast; ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Int.cast_sum]
      obtain ⟨hd1, hd2, hd12⟩ := stdTh_dot_sums
      rw [hd1, hd2, hd12]
      push_cast; ring
    linarith
  have hS_eq : c.surfaceSymmetricMatrix L =
      !![r,  g₁, g₂, b;
         g₁, a₁, b,  h₁ / W;
         g₂, b,  a₂, h₂ / W;
         b,  h₁ / W, h₂ / W, z / W] := by
    have hWR : (W_q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hWq_ne
    have h33 : 4 * L.σ₁ (c.mat 2 2) = z * W⁻¹ := by
      change 4 * L.σ₁ (c.mat 2 2) = (L.varpi * L.σ₁ (c.mat 2 2)) * (L.varpi / 4)⁻¹
      rw [hvp]
      field_simp [hWR]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals dsimp [HermitianModelClass.surfaceSymmetricMatrix, r, g₁, g₂, a₁, a₂, b, h₁, h₂]
    all_goals try simp
    all_goals try exact h33
    all_goals try { field_simp [hW_ne] }
  have hchi_even : ∃ m_chi : ℤ, c.mukaiSelfPairing L = (2 * m_chi : ℝ) := by
    refine ⟨r_Z * z_Z + ma_Z + 2 * lam_Z - intLU_Z, ?_⟩
    dsimp [HermitianModelClass.mukaiSelfPairing, HermitianModelClass.surfaceEndomorphism]
    change W * Matrix.trace ((c.surfaceSymmetricMatrix L * _) * (c.surfaceSymmetricMatrix L * _)) = _
    rw [hS_eq, mukaiSelfPairing_trace_identity W r z a₁ a₂ b g₁ g₂ h₁ h₂ hW_ne]
    push_cast
    rw [← hr_Z, ← hz_Z, ← hma_Z, ← hlam_Z, ← hintLU_eq]
  -- Step 4: Construct `C_pure, E₀, E₁, G ∈ L_R⁴(Λ)` over `F`
  let g_F : F := c.mat 1 0
  let a_F : F := 2 * c.mat 2 0
  let b_q : ℚ := (1 / 2 : ℚ) * Algebra.trace ℚ F (c.mat 1 1)
  let h_F : F := 2 * algebraMap ℚ F W_q * c.mat 2 1
  let k_F : F := a_F * qConj h_F + 2 * algebraMap ℚ F b_q * h_F
  have hgF_1 : L.σ₁ g_F = g₁ := rfl
  have hgF_2 : L.σ₂ g_F = g₂ := by
    dsimp [g_F, g₂]; rw [L.σ₂_eq_conj, ← c.isHerm 1 0]
  have haF_1 : L.σ₁ a_F = a₁ := by simp [a_F, a₁, map_ofNat]
  have haF_2 : L.σ₂ a_F = a₂ := by
    dsimp [a_F, a₂]; rw [map_mul, map_ofNat, L.σ₂_eq_conj, ← c.isHerm 2 0]
  have hb_rat : b = (b_q : ℝ) := by
    have h11 : c.mat 1 1 = qConj (c.mat 1 1) := c.isHerm 1 1
    dsimp [qConj] at h11
    have h2 : c.mat 1 1 = algebraMap ℚ F b_q := by
      dsimp [b_q]; rw [map_mul, map_div₀, map_one, map_ofNat]
      linear_combination (1 / 2 : F) * h11
    dsimp [b]; rw [h2, map_algebraMap_rat]
  have hhF_1 : L.σ₁ h_F = h₁ := by
    dsimp [h_F, h₁]; rw [map_mul, map_mul, map_ofNat, map_algebraMap_rat, ← hW_eq]
  have hhF_2 : L.σ₂ h_F = h₂ := by
    dsimp [h_F, h₂]
    rw [map_mul, map_mul, map_ofNat, map_algebraMap_rat, ← hW_eq, L.σ₂_eq_conj, ← c.isHerm 2 1]
  let k₁ : ℝ := a₁ * h₂ + 2 * b * h₁
  let k₂ : ℝ := a₂ * h₁ + 2 * b * h₂
  have hkF_1 : L.σ₁ k_F = k₁ := by
    have h1 : L.σ₁ (a_F * qConj h_F) = a₁ * h₂ := by
      rw [map_mul, haF_1, ← L.σ₂_eq_conj h_F, hhF_2]
    have h2 : L.σ₁ (2 * algebraMap ℚ F b_q * h_F) = 2 * b * h₁ := by
      rw [map_mul, map_mul, map_ofNat, map_algebraMap_rat, ← hb_rat, hhF_1]
    dsimp [k_F, k₁]; rw [map_add, h1, h2]
  have hkF_2 : L.σ₂ k_F = k₂ := by
    have hcc : L.σ₂ (qConj h_F) = h₁ := by
      rw [L.σ₂_eq_conj, qConj_qConj L.finrank_eq_two, hhF_1]
    have h1 : L.σ₂ (a_F * qConj h_F) = a₂ * h₁ := by
      rw [map_mul, haF_2, hcc]
    have h2 : L.σ₂ (2 * algebraMap ℚ F b_q * h_F) = 2 * b * h₂ := by
      rw [map_mul, map_mul, map_ofNat, map_algebraMap_rat, ← hb_rat, hhF_2]
    dsimp [k_F, k₂]; rw [map_add, h1, h2]
  -- `C_pure ∈ L_R⁴(Λ)`
  let C_pure := mkPureDeg4 L a_F b_q
  have hCpure_int : C_pure.IsIntegralOn L := by
    refine isIntegralOn_mkPureDeg4_of_deg2 L a_F b_q (fun f => ⟨C_Z f, ?_⟩)
    rw [← hC_Z f, mkPureDeg4_degreeForm_two, haF_1, haF_2, ← hb_rat]
    unfold HermitianModelClass.degreeForm
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, ↓reduceDIte]
    have hc02 : castForm rfl (L.thetaMonomial 0 2) (L.basisVec ∘ f) =
        L.thetaMonomial 0 2 (L.basisVec ∘ f) := rfl
    have hc11 : castForm rfl (L.thetaMonomial 1 1) (L.basisVec ∘ f) =
        L.thetaMonomial 1 1 (L.basisVec ∘ f) := rfl
    have hc20 : castForm rfl (L.thetaMonomial 2 0) (L.basisVec ∘ f) =
        L.thetaMonomial 2 0 (L.basisVec ∘ f) := rfl
    rw [hc02, hc11, hc20]
    dsimp [a₁, a₂, b]; ring
  -- Helper rewriting `thetaMonomial 2 0, 1 1, 0 2` on `L.basisVec ∘ f` in terms of `b_B`
  have hdeg2_bB : ∀ (x : F) (y : ℚ) (f : Fin 4 → Fin 8),
      (mkPureDeg4 L x y).degreeForm L 2 (L.basisVec ∘ f) =
        (L.σ₁ x / 2) * extPow2 stdTh1R 2 ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] +
        (y : ℝ) * extWedge stdTh1R stdTh2R ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] +
        (L.σ₂ x / 2) * extPow2 stdTh2R 2 ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] := by
    intro x y f
    rw [mkPureDeg4_degreeForm_two,
      thetaMonomial_eq_std L Q₀ hs1 ht1 2 0,
      thetaMonomial_eq_std L Q₀ hs1 ht1 1 1,
      thetaMonomial_eq_std L Q₀ hs1 ht1 0 2]
    have h4 : stdEmbed L Q₀ ∘ (L.basisVec ∘ f) = ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] := by
      funext m; fin_cases m <;> simp [hb_B]
    rw [h4]
    have hs20 : stdThetaMonomial 2 0 ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] =
        extPow2 stdTh1R 2 ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] :=
      extWedge_extPow2_zero_right _ (isAltForm_extPow2 stdTh1R 2) _ _
    have hs02 : stdThetaMonomial 0 2 ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] =
        extPow2 stdTh2R 2 ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] :=
      extWedge_extPow2_zero_left _ _ (isAltForm_extPow2 stdTh2R 2) _
    have hs11 : stdThetaMonomial 1 1 ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] =
        extWedge stdTh1R stdTh2R ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] := by
      change extWedge (extPow2 stdTh1R 1) (extPow2 stdTh2R 1) _ = _
      rw [extPow2_one_alt isAltForm_stdTh1R, extPow2_one_alt isAltForm_stdTh2R]
    rw [hs20, hs02, hs11]
  have hL_bB : ∀ i j : Fin 8, L_vec (i, j) = g₁ * stdTh1R ![b_B i, b_B j] + g₂ * stdTh2R ![b_B i, b_B j] := by
    intro i j
    dsimp [L_vec]
    rw [hdeg1_eq]
    have h2 : stdEmbed L Q₀ ∘ ![L.basisVec i, L.basisVec j] = ![b_B i, b_B j] := by
      funext m; fin_cases m <;> simp [hb_B]
    rw [h2]
  -- `E₀ ∈ L_R⁴(Λ)`
  let E₀ := mkPureDeg4 L (g_F ^ 2) (qNorm g_F)
  have hE0_int : E₀.IsIntegralOn L := by
    refine isIntegralOn_mkPureDeg4_of_deg2 L (g_F ^ 2) (qNorm g_F) (fun f => ?_)
    refine ⟨L_Z (f 0, f 1) * L_Z (f 2, f 3) -
            L_Z (f 0, f 2) * L_Z (f 1, f 3) +
            L_Z (f 0, f 3) * L_Z (f 1, f 2), ?_⟩
    rw [hdeg2_bB, map_pow, map_pow, hgF_1, hgF_2,
      qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj g_F, hgF_1, hgF_2,
      extPow2_two_alt isAltForm_stdTh1R, extPow2_two_alt isAltForm_stdTh2R,
      extWedge_two_two_alt isAltForm_stdTh1R isAltForm_stdTh2R]
    push_cast
    simp only [← hLZ_cast, hL_bB]
    ring
  -- `E₁ ∈ L_R⁴(Λ)`
  let E₁ := mkPureDeg4 L (h_F ^ 2 / algebraMap ℚ F W_q) (qNorm h_F / W_q)
  have hE1_int : E₁.IsIntegralOn L := by
    let M_dual : Matrix (Fin 8) (Fin 8) ℝ := (B⁻¹)ᵀ
    let b_dual : Fin 8 → (Fin 8 → ℝ) := fun row => ∑ col, M_dual row col • stdBasis8 col
    have hH_dual : ∀ i j : Fin 8, H_lat (i, j) = η₀ ![b_dual i, b_dual j] := by
      have hp := form2Vec_pullback hη₀_lin M_dual
      have hmul : (kron2 M_dual).mulVec (fun q => η₀ ![stdBasis8 q.1, stdBasis8 q.2]) = H_lat := by
        dsimp [M_dual]
        rw [← kron2_transpose, ← hH_pull, Matrix.mulVec_mulVec, hkronT_inv.2, Matrix.one_mulVec]
      rw [hmul] at hp
      intro i j
      exact (congrFun hp (i, j)).symm
    let C_η : (Fin 4 → (Fin 8 → ℝ)) → ℝ := fun v => (1 / 2 : ℝ) * extPow2 η₀ 2 v
    have hCη_alt : IsAltForm C_η := by
      intro v σ; dsimp [C_η]; rw [isAltForm_extPow2 η₀ 2 v σ]; ring
    have hCη_lin : IsKLinearInSlots ℝ (RingHom.id ℝ) C_η := by
      refine ⟨fun k v u₁ u₂ => ?_, fun k v s u => ?_⟩
      · dsimp [C_η]; rw [(isKLinearInSlots_extPow2 (RingHom.id ℝ) hη₀_lin 2).map_add_slot]; ring
      · dsimp [C_η]; rw [(isKLinearInSlots_extPow2 (RingHom.id ℝ) hη₀_lin 2).map_smul_slot]; dsimp; ring
    have hCη_combo : C_η = (fun v =>
        (h₂ ^ 2 / 2) * extPow2 stdTh1R 2 v + (h₁ * h₂) * stdThetaMonomial 1 1 v +
        (h₁ ^ 2 / 2) * extPow2 stdTh2R 2 v) := by
      funext v
      have hs11 : stdThetaMonomial 1 1 v = extWedge stdTh1R stdTh2R v := by
        change extWedge (extPow2 stdTh1R 1) (extPow2 stdTh2R 1) v = _
        rw [extPow2_one_alt isAltForm_stdTh1R, extPow2_one_alt isAltForm_stdTh2R]
      dsimp [C_η, η₀]
      rw [hs11, extPow2_two_alt hη₀_alt, extPow2_two_alt isAltForm_stdTh1R,
        extPow2_two_alt isAltForm_stdTh2R, extWedge_two_two_alt isAltForm_stdTh1R isAltForm_stdTh2R]
      dsimp [η₀]; ring
    let sC_η : (Fin 4 → (Fin 8 → ℝ)) → ℝ := fun v =>
      (h₁ ^ 2 / 2) * extPow2 stdTh1R 2 v + (h₁ * h₂) * stdThetaMonomial 1 1 v +
      (h₂ ^ 2 / 2) * extPow2 stdTh2R 2 v
    have hsCη_lin : IsKLinearInSlots ℝ (RingHom.id ℝ) sC_η := by
      refine ⟨fun k v u₁ u₂ => ?_, fun k v s u => ?_⟩
      · dsimp [sC_η]
        rw [(isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh1R 2).map_add_slot,
          (isRLinear_stdThetaMonomial 1 1).map_add_slot,
          (isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh2R 2).map_add_slot]; ring
      · dsimp [sC_η]
        rw [(isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh1R 2).map_smul_slot,
          (isRLinear_stdThetaMonomial 1 1).map_smul_slot,
          (isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh2R 2).map_smul_slot]; dsimp; ring
    have hMdual_det : M_dual.det = W⁻¹ := by
      dsimp [M_dual]
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, hB_det, Ring.inverse_eq_inv']
    have hsharp_pull := sharp4Mat_pullback hCη_alt hCη_lin M_dual stdBasis8
    change (kron2 M_dual)ᵀ * sharp4Mat C_η b_dual * kron2 M_dual =
      M_dual.det • sharp4Mat C_η stdBasis8 at hsharp_pull
    have hkm1 : (kron2 M_dual)ᵀ = kron2 B⁻¹ := by
      dsimp [M_dual]; rw [kron2_transpose, Matrix.transpose_transpose]
    have hkm2 : kron2 M_dual = (kron2 B⁻¹)ᵀ := by
      dsimp [M_dual]; rw [kron2_transpose]
    rw [hkm1, hkm2, hMdual_det] at hsharp_pull
    have hiso : sharp4Mat C_η b_dual =
        W⁻¹ • (kron2 B * form4Mat sC_η stdBasis8 * (kron2 B)ᵀ) := by
      have hm := congrArg (fun X => kron2 B * X * (kron2 B)ᵀ) hsharp_pull
      have hleft : kron2 B * (kron2 B⁻¹ * sharp4Mat C_η b_dual * (kron2 B⁻¹)ᵀ) * (kron2 B)ᵀ =
          sharp4Mat C_η b_dual := by
        calc kron2 B * (kron2 B⁻¹ * sharp4Mat C_η b_dual * (kron2 B⁻¹)ᵀ) * (kron2 B)ᵀ
            = (kron2 B * kron2 B⁻¹) * sharp4Mat C_η b_dual * ((kron2 B⁻¹)ᵀ * (kron2 B)ᵀ) := by
                simp only [Matrix.mul_assoc]
          _ = sharp4Mat C_η b_dual := by
                rw [hkron_inv.1, hkronT_inv.2, Matrix.one_mul, Matrix.mul_one]
      rw [hleft, Matrix.mul_smul, Matrix.smul_mul, hCη_combo,
        sharp4Mat_std_combo (h₂ ^ 2) (h₁ * h₂) (h₁ ^ 2)] at hm
      simpa only [hCη_combo, sC_η] using hm
    rw [← form4Mat_pullback hsCη_lin B stdBasis8] at hiso
    refine isIntegralOn_mkPureDeg4_of_deg2 L _ _ (fun f => ?_)
    have heval : (mkPureDeg4 L (h_F ^ 2 / algebraMap ℚ F W_q) (qNorm h_F / W_q)).degreeForm L 2
        (L.basisVec ∘ f) = sharp4Mat C_η b_dual (f 0, f 1) (f 2, f 3) := by
      rw [hiso]
      change _ = W⁻¹ * sC_η ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)]
      rw [hdeg2_bB]
      have hs11 : stdThetaMonomial 1 1 ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] =
          extWedge stdTh1R stdTh2R ![b_B (f 0), b_B (f 1), b_B (f 2), b_B (f 3)] := by
        change extWedge (extPow2 stdTh1R 1) (extPow2 stdTh2R 1) _ = _
        rw [extPow2_one_alt isAltForm_stdTh1R, extPow2_one_alt isAltForm_stdTh2R]
      dsimp [sC_η]
      rw [hs11, map_div₀, map_div₀, map_pow, map_pow, map_algebraMap_rat, map_algebraMap_rat,
        Rat.cast_div, qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj h_F,
        hhF_1, hhF_2, ← hW_eq]
      field_simp [hW_ne]
    rw [heval]
    dsimp [sharp4Mat, sharpFromPerm]
    by_cases hinj : Function.Injective ![f 0, f 1, f 2, f 3]
    · simp only [hinj, ↓reduceIte]
      let π := permOfQuad (f 0) (f 1) (f 2) (f 3)
      let g : Fin 4 → Fin 8 := fun m => π (Fin.natAdd 4 m)
      refine ⟨(Equiv.Perm.sign π : ℤ) *
        (H_Z (g 0, g 1) * H_Z (g 2, g 3) -
         H_Z (g 0, g 2) * H_Z (g 1, g 3) +
         H_Z (g 0, g 3) * H_Z (g 1, g 2)), ?_⟩
      change ((Equiv.Perm.sign π : ℤ) : ℝ) * C_η (b_dual ∘ g) = _
      dsimp [C_η]
      rw [extPow2_two_alt hη₀_alt]
      dsimp only [Function.comp_apply]
      simp only [← hH_dual, hHZ_cast]
      push_cast; ring
    · exact ⟨0, by simp [hinj]⟩
  -- `G ∈ L_R⁴(Λ)`
  let y_G : ℚ := Algebra.trace ℚ F (g_F * qConj k_F)
  have hyG_cast : (y_G : ℝ) = g₁ * k₂ + g₂ * k₁ := by
    have htr := add_qConj (g_F * qConj k_F)
    rw [qConj_mul_of_embeddings L.σ₁ L.σ₂ L.σ₂_eq_conj, qConj_qConj L.finrank_eq_two] at htr
    have hσ := congrArg L.σ₁ htr.symm
    rw [map_algebraMap_rat] at hσ
    rw [map_add, L.σ₁.map_mul, L.σ₁.map_mul,
      ← L.σ₂_eq_conj k_F, ← L.σ₂_eq_conj g_F, hgF_1, hgF_2, hkF_1, hkF_2] at hσ
    dsimp [y_G]; exact hσ
  let G := mkPureDeg4 L (2 * g_F * k_F) y_G
  have hG_int : G.IsIntegralOn L := by
    let C0 : (Fin 4 → (Fin 8 → ℝ)) → ℝ := fun v =>
      (a₁ / 2) * extPow2 stdTh1R 2 v + b * stdThetaMonomial 1 1 v +
      (a₂ / 2) * extPow2 stdTh2R 2 v
    have hC0_lin : IsKLinearInSlots ℝ (RingHom.id ℝ) C0 := by
      refine ⟨fun k v u₁ u₂ => ?_, fun k v s u => ?_⟩
      · dsimp [C0]
        rw [(isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh1R 2).map_add_slot,
          (isRLinear_stdThetaMonomial 1 1).map_add_slot,
          (isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh2R 2).map_add_slot]; ring
      · dsimp [C0]
        rw [(isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh1R 2).map_smul_slot,
          (isRLinear_stdThetaMonomial 1 1).map_smul_slot,
          (isKLinearInSlots_extPow2 (RingHom.id ℝ) isRLinear_stdTh2R 2).map_smul_slot]; dsimp; ring
    have hKC_bB : form4Mat (c.degreeForm L 2) L.basisVec = form4Mat C0 b_B := by
      ext ⟨i, j⟩ ⟨k, l⟩
      dsimp [form4Mat]
      have hm20 := thetaMonomial_eq_std L Q₀ hs1 ht1 2 0 ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l]
      have hm11 := thetaMonomial_eq_std L Q₀ hs1 ht1 1 1 ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l]
      have hm02 := thetaMonomial_eq_std L Q₀ hs1 ht1 0 2 ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l]
      have h4 : stdEmbed L Q₀ ∘ ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l] =
          ![b_B i, b_B j, b_B k, b_B l] := by
        funext m; fin_cases m <;> simp [hb_B]
      unfold HermitianModelClass.degreeForm
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceDIte]
      have hc02 : castForm rfl (L.thetaMonomial 0 2) ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l] =
          L.thetaMonomial 0 2 ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l] := rfl
      have hc11 : castForm rfl (L.thetaMonomial 1 1) ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l] =
          L.thetaMonomial 1 1 ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l] := rfl
      have hc20 : castForm rfl (L.thetaMonomial 2 0) ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l] =
          L.thetaMonomial 2 0 ![L.basisVec i, L.basisVec j, L.basisVec k, L.basisVec l] := rfl
      have hs20 : stdThetaMonomial 2 0 ![b_B i, b_B j, b_B k, b_B l] =
          extPow2 stdTh1R 2 ![b_B i, b_B j, b_B k, b_B l] :=
        extWedge_extPow2_zero_right _ (isAltForm_extPow2 stdTh1R 2) _ _
      have hs02 : stdThetaMonomial 0 2 ![b_B i, b_B j, b_B k, b_B l] =
          extPow2 stdTh2R 2 ![b_B i, b_B j, b_B k, b_B l] :=
        extWedge_extPow2_zero_left _ _ (isAltForm_extPow2 stdTh2R 2) _
      rw [hc02, hc11, hc20, hm20, hm11, hm02, h4, hs20, hs02]
      dsimp [C0, a₁, a₂, b]; ring
    let K_Z : (Fin 8 × Fin 8) → ℤ := fun rs =>
      ∑ p : Fin 8 × Fin 8, if p.1 < p.2 then C_Z ![rs.1, rs.2, p.1, p.2] * H_Z p else 0
    let K_vec : (Fin 8 × Fin 8) → ℝ :=
      (1 / 2 : ℝ) • (form4Mat (c.degreeForm L 2) L.basisVec).mulVec H_lat
    have hKZ_cast : ∀ rs : Fin 8 × Fin 8, K_vec rs = (K_Z rs : ℝ) := by
      intro ⟨r₀, s₀⟩
      change (1 / 2 : ℝ) * (∑ p : Fin 8 × Fin 8,
        form4Mat (c.degreeForm L 2) L.basisVec (r₀, s₀) p * H_lat p) = _
      have hrow_skew : ∀ x y : Fin 8,
          form4Mat (c.degreeForm L 2) L.basisVec (r₀, s₀) (y, x) =
            -form4Mat (c.degreeForm L 2) L.basisVec (r₀, s₀) (x, y) := by
        intro x y
        dsimp [form4Mat]
        have hc : ![L.basisVec r₀, L.basisVec s₀, L.basisVec y, L.basisVec x] =
            ![L.basisVec r₀, L.basisVec s₀, L.basisVec x, L.basisVec y] ∘ Equiv.swap (2 : Fin 4) 3 := by
          funext m; fin_cases m <;> rfl
        rw [hc, isAltForm_degreeForm L c 2 _ (Equiv.swap 2 3), Equiv.Perm.sign_swap (by decide)]
        norm_num
      rw [skew_dot_eq_two_sum_lt _ H_lat hrow_skew hH_skew]
      dsimp [K_Z]; push_cast
      have hhalf : (1 / 2 : ℝ) * (2 * ∑ p : Fin 8 × Fin 8,
          if p.1 < p.2 then form4Mat (c.degreeForm L 2) L.basisVec (r₀, s₀) p * H_lat p else 0) =
          ∑ p : Fin 8 × Fin 8,
          if p.1 < p.2 then form4Mat (c.degreeForm L 2) L.basisVec (r₀, s₀) p * H_lat p else 0 := by
        ring
      rw [hhalf]
      refine Finset.sum_congr rfl (fun ⟨i, j⟩ _ => ?_)
      split_ifs with hij
      · dsimp [form4Mat]
        have h4 : ![L.basisVec r₀, L.basisVec s₀, L.basisVec i, L.basisVec j] =
            (L.basisVec ∘ ![r₀, s₀, i, j]) := by funext m; fin_cases m <;> rfl
        rw [h4, hC_Z ![r₀, s₀, i, j], hHZ_cast (i, j)]
      · rfl
    let κ0 : (Fin 2 → (Fin 8 → ℝ)) → ℝ := fun w => k₁ * stdTh1R w + k₂ * stdTh2R w
    have hκ0_lin : IsKLinearInSlots ℝ (RingHom.id ℝ) κ0 := by
      refine ⟨fun k w u₁ u₂ => ?_, fun k w s u => ?_⟩
      · dsimp [κ0]; rw [isRLinear_stdTh1R.map_add_slot, isRLinear_stdTh2R.map_add_slot]; ring
      · dsimp [κ0]; rw [isRLinear_stdTh1R.map_smul_slot, isRLinear_stdTh2R.map_smul_slot]; dsimp; ring
    have hK_bB : ∀ i j : Fin 8, K_vec (i, j) = κ0 ![b_B i, b_B j] := by
      have hmv : K_vec = (kron2 B).mulVec (fun q => κ0 ![stdBasis8 q.1, stdBasis8 q.2]) := by
        dsimp [K_vec]
        rw [hKC_bB, form4Mat_pullback hC0_lin B stdBasis8, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hH_pull, ← Matrix.mulVec_smul]
        congr 1
        funext ⟨r₀, s₀⟩
        change (1 / 2 : ℝ) * (∑ q : Fin 8 × Fin 8,
            form4Mat C0 stdBasis8 (r₀, s₀) q * η₀ ![stdBasis8 q.1, stdBasis8 q.2]) =
          κ0 ![stdBasis8 r₀, stdBasis8 s₀]
        have hterm : ∀ q : Fin 8 × Fin 8,
            form4Mat C0 stdBasis8 (r₀, s₀) q * η₀ ![stdBasis8 q.1, stdBasis8 q.2] =
              a₁ * h₂ * ((pf1Z r₀ s₀ q.1 q.2 * stdTh1Z q.1 q.2 : ℤ) : ℝ) +
              a₁ * h₁ * ((pf1Z r₀ s₀ q.1 q.2 * stdTh2Z q.1 q.2 : ℤ) : ℝ) +
              a₂ * h₂ * ((pf2Z r₀ s₀ q.1 q.2 * stdTh1Z q.1 q.2 : ℤ) : ℝ) +
              a₂ * h₁ * ((pf2Z r₀ s₀ q.1 q.2 * stdTh2Z q.1 q.2 : ℤ) : ℝ) +
              b * h₂ * ((w12Z r₀ s₀ q.1 q.2 * stdTh1Z q.1 q.2 : ℤ) : ℝ) +
              b * h₁ * ((w12Z r₀ s₀ q.1 q.2 * stdTh2Z q.1 q.2 : ℤ) : ℝ) := by
          intro ⟨q₁, q₂⟩
          dsimp [form4Mat, C0, η₀]
          rw [extPow2_stdTh1R_stdBasis8, stdThetaMonomial_11_stdBasis8, extPow2_stdTh2R_stdBasis8,
            stdTh1R_stdBasis8, stdTh2R_stdBasis8]
          push_cast; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Int.cast_sum]
        obtain ⟨hs11, hs12, hs21, hs22, hsw1, hsw2⟩ := stdDeg4_contract_stdTh r₀ s₀
        rw [hs11, hs12, hs21, hs22, hsw1, hsw2]
        dsimp [κ0, k₁, k₂]
        rw [stdTh1R_stdBasis8, stdTh2R_stdBasis8]
        push_cast; ring
      rw [← form2Vec_pullback hκ0_lin B] at hmv
      intro i j
      exact congrFun hmv (i, j)
    refine isIntegralOn_mkPureDeg4_of_deg2 L (2 * g_F * k_F) y_G (fun f => ?_)
    refine ⟨L_Z (f 0, f 1) * K_Z (f 2, f 3) -
            L_Z (f 0, f 2) * K_Z (f 1, f 3) +
            L_Z (f 0, f 3) * K_Z (f 1, f 2) +
            L_Z (f 2, f 3) * K_Z (f 0, f 1) -
            L_Z (f 1, f 3) * K_Z (f 0, f 2) +
            L_Z (f 1, f 2) * K_Z (f 0, f 3), ?_⟩
    rw [hdeg2_bB, map_mul, map_mul, map_ofNat, map_mul, map_mul, map_ofNat,
      hgF_1, hgF_2, hkF_1, hkF_2, hyG_cast,
      extPow2_two_alt isAltForm_stdTh1R, extPow2_two_alt isAltForm_stdTh2R,
      extWedge_two_two_alt isAltForm_stdTh1R isAltForm_stdTh2R]
    push_cast
    simp only [← hLZ_cast, ← hKZ_cast, hL_bB, hK_bB]
    dsimp [κ0]; ring
  -- Step 5: Assemble `quartic_determinant_polar_identity` inside `deg4ValueSubgroup L`
  refine ⟨hchi_even, ?_⟩
  let P_combo : HermitianModelClass F := G + zsmulHerm (-z_Z) E₀ + zsmulHerm (-r_Z) E₁
  have hCpure_pure : C_pure.IsPureDegreeFour := isPureDegreeFour_mkPureDeg4 L a_F b_q
  have hE0_pure : E₀.IsPureDegreeFour := isPureDegreeFour_mkPureDeg4 L _ _
  have hE1_pure : E₁.IsPureDegreeFour := isPureDegreeFour_mkPureDeg4 L _ _
  have hG_pure : G.IsPureDegreeFour := isPureDegreeFour_mkPureDeg4 L _ _
  have hP_pure : P_combo.IsPureDegreeFour :=
    isPureDegreeFour_add (isPureDegreeFour_add hG_pure (isPureDegreeFour_zsmulHerm _ hE0_pure))
      (isPureDegreeFour_zsmulHerm _ hE1_pure)
  have hP_int : P_combo.IsIntegralOn L :=
    isIntegralOn_add L (isIntegralOn_add L hG_int (isIntegralOn_zsmulHerm L (-z_Z) hE0_int))
      (isIntegralOn_zsmulHerm L (-r_Z) hE1_int)
  obtain ⟨m_C, hmC_Z, hmC_eq⟩ := deg4_mem_valueSubgroup L hCpure_pure hCpure_int
  obtain ⟨m_P, hmP_Z, hmP_eq⟩ := deg4_mem_valueSubgroup L hP_pure hP_int
  obtain ⟨m_CP, hmCP_Z, hmCP_eq⟩ :=
    deg4_mem_valueSubgroup L (isPureDegreeFour_add hCpure_pure hP_pure)
      (isIntegralOn_add L hCpure_int hP_int)
  obtain ⟨m_E0, hmE0_Z, hmE0_eq⟩ := deg4_mem_valueSubgroup L hE0_pure hE0_int
  obtain ⟨m_E1, hmE1_Z, hmE1_eq⟩ := deg4_mem_valueSubgroup L hE1_pure hE1_int
  obtain ⟨m_E01, hmE01_Z, hmE01_eq⟩ :=
    deg4_mem_valueSubgroup L (isPureDegreeFour_add hE0_pure hE1_pure)
      (isIntegralOn_add L hE0_int hE1_int)
  let c_Z : ℤ := r_Z * z_Z - lam_Z - intLU_Z
  let m_tot : ℤ := c_Z * m_C + (m_CP - m_C - m_P) + (m_E01 - m_E0 - m_E1)
  have hm_tot_Z : m_tot ∈ deg4ValueSubgroup L := by
    dsimp [m_tot]
    refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_
    · simpa [zsmul_eq_mul] using AddSubgroup.zsmul_mem (deg4ValueSubgroup L) hmC_Z c_Z
    · exact AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ hmCP_Z hmC_Z) hmP_Z
    · exact AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ hmE01_Z hmE0_Z) hmE1_Z
  refine ⟨m_tot, hm_tot_Z, ?_⟩
  have hpol := quartic_determinant_polar_identity W r z a₁ a₂ b g₁ g₂ h₁ h₂ hW_ne
  have hPi_eq : c.quarticInvariant L =
      ((4 * W) ^ 2 / 4) * Matrix.det (c.surfaceSymmetricMatrix L * HermitianModelClass.surfacePairingMatrix) := by
    dsimp [HermitianModelClass.quarticInvariant, HermitianModelClass.surfaceEndomorphism, W]
    have : L.varpi = 4 * (L.varpi / 4) := by ring
    conv_lhs => rw [this]
  rw [hPi_eq, hS_eq, hpol]
  have hmk_coords : ∀ (x : F) (y : ℚ),
      2 * L.σ₁ ((mkPureDeg4 L x y).mat 2 0) = L.σ₁ x ∧
      2 * L.σ₁ ((mkPureDeg4 L x y).mat 0 2) = L.σ₂ x ∧
      L.σ₁ ((mkPureDeg4 L x y).mat 1 1) = (y : ℝ) := by
    intro x y
    dsimp [mkPureDeg4]
    simp [map_div₀, map_ofNat, ← L.σ₂_eq_conj x]
    exact ⟨by ring, by ring⟩
  have hC_coords : 2 * L.σ₁ (C_pure.mat 2 0) = a₁ ∧
      2 * L.σ₁ (C_pure.mat 0 2) = a₂ ∧ L.σ₁ (C_pure.mat 1 1) = b := by
    obtain ⟨h1, h2, h3⟩ := hmk_coords a_F b_q
    exact ⟨h1.trans haF_1, h2.trans haF_2, h3.trans hb_rat.symm⟩
  have hE0_coords : 2 * L.σ₁ (E₀.mat 2 0) = g₁ ^ 2 ∧
      2 * L.σ₁ (E₀.mat 0 2) = g₂ ^ 2 ∧ L.σ₁ (E₀.mat 1 1) = g₁ * g₂ := by
    obtain ⟨h1, h2, h3⟩ := hmk_coords (g_F ^ 2) (qNorm g_F)
    rw [h1, h2, h3, map_pow, map_pow,
      qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj g_F, hgF_1, hgF_2]
    exact ⟨rfl, rfl, rfl⟩
  have hE1_coords : 2 * L.σ₁ (E₁.mat 2 0) = h₁ ^ 2 / W ∧
      2 * L.σ₁ (E₁.mat 0 2) = h₂ ^ 2 / W ∧ L.σ₁ (E₁.mat 1 1) = h₁ * h₂ / W := by
    obtain ⟨h1, h2, h3⟩ := hmk_coords (h_F ^ 2 / algebraMap ℚ F W_q) (qNorm h_F / W_q)
    rw [h1, h2, h3, map_div₀, map_div₀, map_pow, map_pow, map_algebraMap_rat, map_algebraMap_rat,
      Rat.cast_div, qNorm_cast_real L.finrank_eq_two L.σ₁ L.σ₂ L.σ₂_eq_conj h_F,
      hhF_1, hhF_2, ← hW_eq]
    exact ⟨rfl, rfl, rfl⟩
  have hG_coords : 2 * L.σ₁ (G.mat 2 0) = 2 * g₁ * k₁ ∧
      2 * L.σ₁ (G.mat 0 2) = 2 * g₂ * k₂ ∧ L.σ₁ (G.mat 1 1) = g₁ * k₂ + g₂ * k₁ := by
    obtain ⟨h1, h2, h3⟩ := hmk_coords (2 * g_F * k_F) y_G
    rw [h1, h2, h3, hyG_cast, map_mul, map_mul, map_ofNat, map_mul, map_mul, map_ofNat,
      hgF_1, hgF_2, hkF_1, hkF_2]
    exact ⟨rfl, rfl, rfl⟩
  have hP_mat : ∀ i j : Fin 3,
      P_combo.mat i j = G.mat i j + ((-z_Z : ℤ) : F) * E₀.mat i j + ((-r_Z : ℤ) : F) * E₁.mat i j :=
    fun _ _ => rfl
  have hP_coords :
      2 * L.σ₁ (P_combo.mat 2 0) = 2 * g₁ * k₁ - z * g₁ ^ 2 - r * (h₁ ^ 2 / W) ∧
      2 * L.σ₁ (P_combo.mat 0 2) = 2 * g₂ * k₂ - z * g₂ ^ 2 - r * (h₂ ^ 2 / W) ∧
      L.σ₁ (P_combo.mat 1 1) = (g₁ * k₂ + g₂ * k₁) - z * (g₁ * g₂) - r * (h₁ * h₂ / W) := by
    simp only [hP_mat, map_add, map_mul, Int.cast_neg, map_neg, map_intCast]
    rw [← hr_Z, ← hz_Z]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination hG_coords.1 - z * hE0_coords.1 - r * hE1_coords.1
    · linear_combination hG_coords.2.1 - z * hE0_coords.2.1 - r * hE1_coords.2.1
    · linear_combination hG_coords.2.2 - z * hE0_coords.2.2 - r * hE1_coords.2.2
  have hp1 := deg4_add_polar L C_pure P_combo
  rw [hC_coords.1, hC_coords.2.1, hC_coords.2.2,
      hP_coords.1, hP_coords.2.1, hP_coords.2.2,
      hmCP_eq, hmC_eq, hmP_eq] at hp1
  have hp2 := deg4_add_polar L E₀ E₁
  rw [hE0_coords.1, hE0_coords.2.1, hE0_coords.2.2,
      hE1_coords.1, hE1_coords.2.1, hE1_coords.2.2,
      hmE01_eq, hmE0_eq, hmE1_eq] at hp2
  have hC_quad : quadD W a₁ a₂ b = (m_C : ℝ) := by
    rw [← hmC_eq, mkPureDeg4_deg4Invariant, haF_1, haF_2, ← hb_rat]
  change _ = 4 * (m_tot : ℝ)
  dsimp [m_tot, c_Z, W, k₁, k₂] at hp1 hp2 hC_quad ⊢
  rw [← hp1, ← hp2, hC_quad, hr_Z, hz_Z, hlam_Z, hintLU_eq]
  push_cast
  ring

/-- Even integrality of `χ(c)`: for every `c ∈ L_R(Λ)` on every full `ℤ`-lattice
`Λ ⊂ F⁴`, `c.mukaiSelfPairing L ∈ 2ℤ`. -/
theorem mukaiSelfPairing_even_int_of_isIntegralOn {F : Type*} [Field F] [NumberField F]
    (L : RMFourfoldLattice F) (c : HermitianModelClass F) (hint : c.IsIntegralOn L) :
    ∃ m : ℤ, c.mukaiSelfPairing L = (2 * m : ℝ) :=
  (poincare_dual_bridge_core L c hint).1

end ValueSubgroupBridge

end TruthMines.Results.RMQuarticDivisibility
