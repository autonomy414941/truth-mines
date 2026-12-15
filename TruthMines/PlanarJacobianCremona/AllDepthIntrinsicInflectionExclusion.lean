import TruthMines.PlanarJacobianCremona.AllDepthTangentPencilMultiplicity

/-!
# Intrinsic Wronskian-Factor Higher-Inflection Contact Laws and Multi-Factor Double-Pole Exclusions

Building on `AllDepthTangentPencilMultiplicity.lean`, this module removes manual Taylor-expansion
hypotheses by proving the **intrinsic Wronskian contact theorem** and establishing base-field
`[Field K] [CharZero K]` all-depth exclusions that hold even when the curve has **zero rational or
real inflection points over `K`** and `Ψ⁻¹` has **multiple poles (`¬ Squarefree M`) and multiple
distinct squared `numJac` prime factors (`s ≥ 2`, `¬ Squarefree numJac`)**:

1. **Intrinsic Wronskian Contact-Order Theorem (`immersed_wronskian_pow_dvd_tangent_taylor`)**:
   Over any `[Field L] [CharZero L]`, at any point `c ∈ L` of `(p(w), q(w))` with `p'(c) ≠ 0` and
   `(X - C c) ^ r ∣ (p' q'' - q' p'')` (`r : ℕ`), the shifted curve coordinates satisfy
   `(p - C (p(c))).comp (X + C c) = X ^ 1 * P_t` (`P_t.coeff 0 = p'(c) ≠ 0`) and
   `(C (p'(c)) * (q - C (q(c))) - C (q'(c)) * (p - C (p(c)))).comp (X + C c) = X ^ (r + 2) * Q_t`
   (contact excess `r + 1`), proved cleanly from the Wronskian identity
   `P₀' G₀'' - G₀' P₀'' = C (p'(c)) * W_pq(X + C c)`.

2. **Base-Field Pure-Power Detection & Master Intrinsic Wronskian-Factor All-Depth Exclusion**
   (`exists_two_distinct_roots_algClosed_of_not_eq_C_mul_sub_pow`,
    `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_intrinsic_wronskian_factor`,
    `not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_graphCurve_intrinsic`):
   Over any `[Field K] [CharZero K]`, if `g ∈ K[X]` (`1 ≤ g.natDegree`) satisfies
   `∀ c : K, g ≠ C g.leadingCoeff * (X - C c) ^ g.natDegree`, `IsRelPrime p.derivative g`, and
   `g ^ r ∣ (p' q'' - q' p'')` (`1 ≤ r`), then `g` splits at `≥ 2` distinct points in
   `AlgebraicClosure K` of contact excess `≥ r + 1`, unconditionally excluding **100%** of
   arbitrary-depth `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose primitive inverse `(R₁/M, R₂/M)` satisfies
   `∀ P ∈ K[u₁, u₂], Irreducible P → ¬ P ^ (r + 1) ∣ numJac M R₁ R₂` (with **zero** hypothesis on
   `M`, `L_c`, or the number `s` of prime factors of `numJac`).

3. **Zero-Real-Inflection Sextic Curve `(w, w⁶ + 5 w⁴ + 15 w²)` & 3-Stage Two-Factor Double-Pole
   Separation Witness (`twoFactorDoublePoleCremona`)**:
   On `q(w) = w⁶ + 5 w⁴ + 15 w²` (`q''(w) = 30 (w² + 1)²`, `g = w² + 1`, `r = 2`, zero real or
   rational inflection points over `ℚ`), excludes **all** primitive `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` with
   `¬ P ^ 3 ∣ numJac M R₁ R₂`, concretely instantiated on the 3-stage `monomial ∘ shift ∘ monomial`
   map `twoFactorDoublePoleCremona K` (`M = (u₁ + 1)² u₂`, `R₁ = (u₁ + 1) u₂`, `R₂ = u₂ + 1`,
   `numJac = u₂ (u₁ + 1)²`, simultaneously having `¬ Squarefree M`, `¬ Squarefree numJac`, and
   `s = 2` distinct prime factors in `numJac`).
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial Polynomial TruthMines.JacobianConjecture

noncomputable section

/-! ### Section 1: Intrinsic Wronskian Contact-Order Theorem -/

private lemma coeff_zero_eq_eval_zero_poly {R : Type*} [CommRing R] (f : Polynomial R) :
    f.coeff 0 = f.eval 0 :=
  Polynomial.coeff_zero_eq_eval_zero f

private lemma pow_X_dvd_of_coeff_zero {R : Type*} [CommRing R] :
    ∀ (k : ℕ) {f : Polynomial R}, (∀ j < k, f.coeff j = 0) → Polynomial.X ^ k ∣ f
  | 0, f, _ => by rw [pow_zero]; exact one_dvd f
  | k + 1, f, h0 => by
    have hc0 : f.coeff 0 = 0 := h0 0 (Nat.zero_lt_succ k)
    have hf_eq : f = Polynomial.X * f.divX := by
      have h := Polynomial.X_mul_divX_add f
      rw [hc0, map_zero, add_zero] at h
      exact h.symm
    have hdiv : ∀ j < k, f.divX.coeff j = 0 := by
      intro j hj
      rw [Polynomial.coeff_divX]
      exact h0 (j + 1) (Nat.succ_lt_succ hj)
    rw [hf_eq, pow_succ']
    exact mul_dvd_mul_left Polynomial.X (pow_X_dvd_of_coeff_zero k hdiv)

private lemma coeff_X_pow_mul_self {R : Type*} [CommRing R]
    (A : Polynomial R) : ∀ (m : ℕ), (Polynomial.X ^ m * A).coeff m = A.coeff 0
  | 0 => by simp
  | m + 1 => by
    have hrew : Polynomial.X ^ (m + 1) * A = Polynomial.X * (Polynomial.X ^ m * A) := by
      rw [pow_succ', mul_assoc]
    rw [hrew, Polynomial.coeff_X_mul]
    exact coeff_X_pow_mul_self A m

private lemma coeff_X_pow_mul_lt {R : Type*} [CommRing R]
    (A : Polynomial R) : ∀ {k m : ℕ}, m < k → (Polynomial.X ^ k * A).coeff m = 0
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, 0, _ => by
    have hrew : Polynomial.X ^ (k + 1) * A = Polynomial.X * (Polynomial.X ^ k * A) := by
      rw [pow_succ', mul_assoc]
    rw [hrew, Polynomial.coeff_X_mul_zero]
  | k + 1, m + 1, hm => by
    have hrew : Polynomial.X ^ (k + 1) * A = Polynomial.X * (Polynomial.X ^ k * A) := by
      rw [pow_succ', mul_assoc]
    rw [hrew, Polynomial.coeff_X_mul]
    exact coeff_X_pow_mul_lt A (Nat.lt_of_succ_lt_succ hm)

private lemma comp_X_add_C_derivative {R : Type*} [CommRing R]
    (f : Polynomial R) (c : R) :
    (f.comp (Polynomial.X + Polynomial.C c)).derivative =
      f.derivative.comp (Polynomial.X + Polynomial.C c) := by
  rw [Polynomial.derivative_comp, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, add_zero, one_mul]

/-- **Intrinsic Wronskian Contact-Order Theorem**:
over any `[Field L] [CharZero L]`, if `p'(c) ≠ 0` and `(X - C c) ^ r ∣ (p' q'' - q' p'')`, then the
shifted coordinate `p - p(c)` vanishes to exact order `1` and the shifted tangent form
`p'(c) (q - q(c)) - q'(c) (p - p(c))` vanishes to order `≥ r + 2` at `w = c`. -/
theorem immersed_wronskian_pow_dvd_tangent_taylor
    {L : Type*} [Field L] [CharZero L]
    (p q : Polynomial L) (c : L) (r : ℕ)
    (hp' : p.derivative.eval c ≠ 0)
    (hW : (Polynomial.X - Polynomial.C c) ^ r ∣
      (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative)) :
    ∃ P_t Q_t : Polynomial L,
      (p - Polynomial.C (p.eval c)).comp (Polynomial.X + Polynomial.C c) =
        Polynomial.X ^ 1 * P_t ∧
      P_t.coeff 0 ≠ 0 ∧
      (Polynomial.C (p.derivative.eval c) * (q - Polynomial.C (q.eval c)) -
        Polynomial.C (q.derivative.eval c) * (p - Polynomial.C (p.eval c))).comp
          (Polynomial.X + Polynomial.C c) =
        Polynomial.X ^ (r + 2) * Q_t := by
  set α := p.derivative.eval c
  set β := q.derivative.eval c
  set P₀ := (p - Polynomial.C (p.eval c)).comp (Polynomial.X + Polynomial.C c)
  set G₀ := (Polynomial.C α * (q - Polynomial.C (q.eval c)) -
    Polynomial.C β * (p - Polynomial.C (p.eval c))).comp (Polynomial.X + Polynomial.C c)
  have hP₀_c0 : P₀.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero_poly]
    simp [P₀, Polynomial.eval_comp]
  have hP₀_eq : P₀ = Polynomial.X * P₀.divX := by
    have h := Polynomial.X_mul_divX_add P₀
    rw [hP₀_c0, map_zero, add_zero] at h
    exact h.symm
  have hP₀'_ev : P₀.derivative.eval 0 = α := by
    dsimp only [P₀]
    rw [comp_X_add_C_derivative, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.eval_comp]
    simp [α]
  have hPt_nz : P₀.divX.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero_poly]
    have hd := congrArg (fun f => Polynomial.eval 0 (Polynomial.derivative f)) hP₀_eq
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero] at hd
    rw [← hd, hP₀'_ev]
    exact hp'
  have hW_id : P₀.derivative * G₀.derivative.derivative -
      G₀.derivative * P₀.derivative.derivative =
      Polynomial.C α * ((p.derivative * q.derivative.derivative -
        q.derivative * p.derivative.derivative).comp (Polynomial.X + Polynomial.C c)) := by
    have hG₀' : G₀.derivative =
        (Polynomial.C α * q.derivative - Polynomial.C β * p.derivative).comp
          (Polynomial.X + Polynomial.C c) := by
      dsimp only [G₀]
      rw [comp_X_add_C_derivative]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, sub_zero]
    have hG₀'' : G₀.derivative.derivative =
        (Polynomial.C α * q.derivative.derivative - Polynomial.C β * p.derivative.derivative).comp
          (Polynomial.X + Polynomial.C c) := by
      rw [hG₀', comp_X_add_C_derivative]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add]
    have hP₀' : P₀.derivative = p.derivative.comp (Polynomial.X + Polynomial.C c) := by
      dsimp only [P₀]; rw [comp_X_add_C_derivative, Polynomial.derivative_sub,
        Polynomial.derivative_C, sub_zero]
    have hP₀'' : P₀.derivative.derivative =
        p.derivative.derivative.comp (Polynomial.X + Polynomial.C c) := by
      rw [hP₀', comp_X_add_C_derivative]
    have hRHS : Polynomial.C α * ((p.derivative * q.derivative.derivative -
        q.derivative * p.derivative.derivative).comp (Polynomial.X + Polynomial.C c)) =
        (Polynomial.C α * (p.derivative * q.derivative.derivative -
          q.derivative * p.derivative.derivative)).comp (Polynomial.X + Polynomial.C c) := by
      rw [Polynomial.mul_comp, Polynomial.C_comp]
    rw [hRHS, hP₀'', hG₀'', hP₀', hG₀', ← Polynomial.mul_comp, ← Polynomial.mul_comp,
      ← Polynomial.sub_comp]
    congr 1
    ring
  rcases hW with ⟨H_W, hHW⟩
  have hXr_W : Polynomial.X ^ r ∣
      (P₀.derivative * G₀.derivative.derivative - G₀.derivative * P₀.derivative.derivative) := by
    rw [hW_id, hHW, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    exact ⟨Polynomial.C α * H_W.comp (Polynomial.X + Polynomial.C c), by ring⟩
  have hG_coeff : ∀ j < r + 2, G₀.coeff j = 0 := by
    intro j
    refine Nat.strongRecOn j ?_
    intro j ih hj
    rcases j with _ | _ | m
    · rw [coeff_zero_eq_eval_zero_poly]
      simp [G₀, Polynomial.eval_comp]
    · have hd0 : G₀.derivative.coeff 0 = 0 := by
        rw [coeff_zero_eq_eval_zero_poly]
        dsimp only [G₀]
        rw [comp_X_add_C_derivative]
        simp [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.eval_comp, α, β]
        ring
      have hdc := Polynomial.coeff_derivative G₀ 0
      simpa using (hdc.symm.trans hd0)
    · have hm_lt : m < r := by omega
      have hG'_dvd : Polynomial.X ^ (m + 1) ∣ G₀.derivative := by
        refine pow_X_dvd_of_coeff_zero (m + 1) (fun i hi => ?_)
        rw [Polynomial.coeff_derivative, ih (i + 1) (by omega) (by omega), zero_mul]
      have hG''_dvd : Polynomial.X ^ m ∣ G₀.derivative.derivative := by
        refine pow_X_dvd_of_coeff_zero m (fun i hi => ?_)
        rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative,
          ih (i + 2) (by omega) (by omega), zero_mul, zero_mul]
      rcases hG'_dvd with ⟨A₁, hA₁⟩
      rcases hG''_dvd with ⟨A₂, hA₂⟩
      rcases hXr_W with ⟨B_W, hBW⟩
      have hBW_m : (P₀.derivative * G₀.derivative.derivative -
          G₀.derivative * P₀.derivative.derivative).coeff m = 0 := by
        rw [hBW]; exact coeff_X_pow_mul_lt B_W hm_lt
      have hterm2 : (G₀.derivative * P₀.derivative.derivative).coeff m = 0 := by
        rw [hA₁, mul_assoc]
        exact coeff_X_pow_mul_lt (A₁ * P₀.derivative.derivative) (Nat.lt_succ_self m)
      have hA₂_c0 : A₂.coeff 0 = G₀.derivative.derivative.coeff m := by
        rw [hA₂, coeff_X_pow_mul_self]
      have hterm1 : (P₀.derivative * G₀.derivative.derivative).coeff m =
          α * G₀.derivative.derivative.coeff m := by
        have hrew : P₀.derivative * G₀.derivative.derivative =
            Polynomial.X ^ m * (P₀.derivative * A₂) := by rw [hA₂]; ring
        rw [hrew, coeff_X_pow_mul_self, coeff_zero_eq_eval_zero_poly,
          Polynomial.eval_mul, hP₀'_ev, ← coeff_zero_eq_eval_zero_poly, hA₂_c0]
      rw [Polynomial.coeff_sub, hterm1, hterm2, sub_zero] at hBW_m
      have hG''_m : G₀.derivative.derivative.coeff m = 0 :=
        (mul_eq_zero.mp hBW_m).resolve_left hp'
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hG''_m
      have h1 : (m + 1 : L) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
      have h2 : (((m + 1 : ℕ) : L) + 1) ≠ 0 := by
        exact_mod_cast (by omega : (m + 1) + 1 ≠ 0)
      have h3 : G₀.coeff (m + 1 + 1) * (((m + 1 : ℕ) : L) + 1) = 0 :=
        (mul_eq_zero.mp hG''_m).resolve_right h1
      exact (mul_eq_zero.mp h3).resolve_right h2
  rcases pow_X_dvd_of_coeff_zero (r + 2) hG_coeff with ⟨Q_t, hQt⟩
  exact ⟨P₀.divX, Q_t, by simpa only [pow_one] using hP₀_eq, hPt_nz, hQt⟩

/-! ### Section 2: Base-Field Pure-Power Detection & Master Intrinsic Wronskian-Factor Exclusion -/

private lemma natDegree_X_sub_C_pow_eq {R : Type*} [CommRing R] [Nontrivial R]
    (c : R) : ∀ (k : ℕ), ((Polynomial.X - Polynomial.C c) ^ k).natDegree = k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, ((Polynomial.monic_X_sub_C c).pow k).natDegree_mul (Polynomial.monic_X_sub_C c),
      natDegree_X_sub_C_pow_eq c k, Polynomial.natDegree_X_sub_C]

private lemma coeff_X_sub_C_pow_pred {R : Type*} [CommRing R] [Nontrivial R]
    (c : R) : ∀ (n : ℕ),
      ((Polynomial.X - Polynomial.C c) ^ (n + 1)).coeff n = - ((n + 1 : ℕ) : R) * c
  | 0 => by simp
  | n + 1 => by
    have hsplit : (Polynomial.X - Polynomial.C c) ^ (n + 2) =
        (Polynomial.X - Polynomial.C c) ^ (n + 1) * Polynomial.X -
          (Polynomial.X - Polynomial.C c) ^ (n + 1) * Polynomial.C c := by
      rw [pow_succ]; ring
    have hmon : ((Polynomial.X - Polynomial.C c) ^ (n + 1)).Monic :=
      (Polynomial.monic_X_sub_C c).pow (n + 1)
    have htop : ((Polynomial.X - Polynomial.C c) ^ (n + 1)).coeff (n + 1) = 1 := by
      have h1 := hmon.leadingCoeff
      rw [Polynomial.leadingCoeff, natDegree_X_sub_C_pow_eq c (n + 1)] at h1
      exact h1
    rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      coeff_X_sub_C_pow_pred c n, htop]
    push_cast
    ring

private lemma exists_max_linear_pow_factor {L : Type*} [Field L]
    (c : L) : ∀ (k : ℕ) {g : Polynomial L}, ¬ (Polynomial.X - Polynomial.C c) ^ k ∣ g →
      ∃ e < k, ∃ H : Polynomial L, g = (Polynomial.X - Polynomial.C c) ^ e * H ∧
        ¬ (Polynomial.X - Polynomial.C c) ∣ H
  | 0, g, hn => absurd (by rw [pow_zero]; exact one_dvd g) hn
  | k + 1, g, hn => by
    by_cases hd : (Polynomial.X - Polynomial.C c) ∣ g
    · rcases hd with ⟨g', rfl⟩
      have hn' : ¬ (Polynomial.X - Polynomial.C c) ^ k ∣ g' := by
        intro h; apply hn; rw [pow_succ']; exact mul_dvd_mul_left _ h
      obtain ⟨e, he_lt, H, rfl, hnotH⟩ := exists_max_linear_pow_factor c k hn'
      exact ⟨e + 1, Nat.succ_lt_succ he_lt, H, by rw [pow_succ', mul_assoc], hnotH⟩
    · exact ⟨0, Nat.zero_lt_succ k, g, by simp, hd⟩

/-- **Base-Field Pure-Power Detection**:
over `[Field K] [CharZero K]`, any polynomial `g ∈ K[X]` (`1 ≤ g.natDegree`) satisfying
`∀ c : K, g ≠ C g.leadingCoeff * (X - C c) ^ g.natDegree` has at least **two distinct roots** in
`AlgebraicClosure K`. -/
theorem exists_two_distinct_roots_algClosed_of_not_eq_C_mul_sub_pow
    {K : Type*} [Field K] [CharZero K]
    (g : Polynomial K) (hg_deg : 1 ≤ g.natDegree)
    (hnot_pow : ∀ c : K, g ≠ Polynomial.C g.leadingCoeff * (Polynomial.X - Polynomial.C c) ^ g.natDegree) :
    let L := AlgebraicClosure K
    let iKL := algebraMap K L
    ∃ c₁ c₂ : L, c₁ ≠ c₂ ∧ (g.map iKL).eval c₁ = 0 ∧ (g.map iKL).eval c₂ = 0 := by
  intro L iKL
  set m := g.natDegree
  set gL := g.map iKL
  have hgL_deg : gL.natDegree = m := Polynomial.natDegree_map_eq_of_injective iKL.injective g
  have hg_ne : g ≠ 0 := by
    intro h0
    have hm0 : m = 0 := by simp [m, h0]
    omega
  have hgL_ne : gL ≠ 0 :=
    fun h0 => hg_ne (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  have hgL_deg_ne : gL.degree ≠ 0 := by
    intro hd0
    have h0 : gL.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0)
    omega
  obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_root gL hgL_deg_ne
  have hc₁_ev : gL.eval c₁ = 0 := hc₁
  have hnot_m1 : ¬ (Polynomial.X - Polynomial.C c₁) ^ (m + 1) ∣ gL := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hgL_ne
    rw [natDegree_X_sub_C_pow_eq c₁ (m + 1), hgL_deg] at hle
    omega
  obtain ⟨e, he_lt, H, hgL_eq, hnot_dvd_H⟩ := exists_max_linear_pow_factor c₁ (m + 1) hnot_m1
  have hH_ne : H ≠ 0 := right_ne_zero_of_mul (hgL_eq ▸ hgL_ne)
  have hH_ev_c₁ : H.eval c₁ ≠ 0 :=
    fun h0 => hnot_dvd_H (Polynomial.dvd_iff_isRoot.mpr h0)
  by_cases hH_pos : 1 ≤ H.natDegree
  · have hH_deg_ne : H.degree ≠ 0 := by
      intro hd0
      have h0 : H.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0)
      omega
    obtain ⟨c₂, hc₂⟩ := IsAlgClosed.exists_root H hH_deg_ne
    have hc₂_ev : H.eval c₂ = 0 := hc₂
    have hc₁₂ : c₁ ≠ c₂ := fun h => hH_ev_c₁ (h ▸ hc₂_ev)
    have hgL_c₂ : gL.eval c₂ = 0 := by
      rw [hgL_eq, Polynomial.eval_mul, hc₂_ev, mul_zero]
    exact ⟨c₁, c₂, hc₁₂, hc₁_ev, hgL_c₂⟩
  · exfalso
    have hH_deg0 : H.natDegree = 0 := by omega
    have he_eq : e = m := by
      have hd := congrArg Polynomial.natDegree hgL_eq
      rw [hgL_deg, ((Polynomial.monic_X_sub_C c₁).pow e).natDegree_mul' hH_ne,
        natDegree_X_sub_C_pow_eq c₁ e, hH_deg0, add_zero] at hd
      exact hd.symm
    subst he_eq
    have hH_C : H = Polynomial.C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hH_deg0
    have hlc_gL : gL.leadingCoeff = iKL g.leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hgL_deg, Polynomial.coeff_map]
    have hH_c0 : H.coeff 0 = iKL g.leadingCoeff := by
      have hlc := congrArg Polynomial.leadingCoeff hgL_eq
      rw [hlc_gL, Polynomial.leadingCoeff_mul, ((Polynomial.monic_X_sub_C c₁).pow m).leadingCoeff,
        one_mul, hH_C, Polynomial.leadingCoeff_C] at hlc
      exact hlc.symm
    have hgL_pow : gL = Polynomial.C (iKL g.leadingCoeff) * (Polynomial.X - Polynomial.C c₁) ^ m := by
      rw [hgL_eq, hH_C, hH_c0, mul_comm]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hcoeff := congrArg (fun f => Polynomial.coeff f n) hgL_pow
    have hLHS : gL.coeff n = iKL (g.coeff n) := Polynomial.coeff_map iKL n
    rw [hLHS, hn, Polynomial.coeff_C_mul, coeff_X_sub_C_pow_pred c₁ n] at hcoeff
    have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    have hmK_ne : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    have hlcL_ne : iKL g.leadingCoeff ≠ 0 :=
      fun h0 => hlc_ne (iKL.injective (h0.trans (map_zero iKL).symm))
    have hmL_ne : ((n + 1 : ℕ) : L) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    let cK : K := - g.coeff n / (((n + 1 : ℕ) : K) * g.leadingCoeff)
    have hcK_map : iKL cK = c₁ := by
      dsimp only [cK]
      rw [map_div₀, map_neg, map_mul, map_natCast]
      have hdenom : ((n + 1 : ℕ) : L) * iKL g.leadingCoeff ≠ 0 := mul_ne_zero hmL_ne hlcL_ne
      rw [div_eq_iff hdenom]
      linear_combination -hcoeff
    apply hnot_pow cK
    apply Polynomial.map_injective iKL iKL.injective
    change gL = _
    rw [hgL_pow, hn]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X, hcK_map]

/-- **Master Intrinsic Wronskian-Factor All-Depth Exclusion Theorem**:
over **any** `[Field K] [CharZero K]`, for **any** non-collinear polynomial curve `(p(w), q(w))` and
velocity `(u(w), v(w))` (`p' v = q' u`, `u ≠ 0`), if there exist `g ∈ K[X]` (`1 ≤ g.natDegree`,
`∀ c : K, g ≠ C g.leadingCoeff * (X - C c) ^ g.natDegree`) and `r ≥ 1` with
`IsRelPrime p.derivative g` and `g ^ r ∣ (p' q'' - q' p'')`, then **every** two-sided arbitrary-depth
`(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose primitive inverse `(R₁/M, R₂/M)` (`M ≠ 0`) satisfies
`∀ P ∈ K[u₁, u₂], Irreducible P → ¬ P ^ (r + 1) ∣ numJac M R₁ R₂` is unconditionally excluded
(with zero manual Taylor expansions and zero hypothesis on `M`, `L_c`, or the number of prime
factors of `numJac`). -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_intrinsic_wronskian_factor
    {K : Type*} [Field K] [CharZero K]
    {p q u v g : Polynomial K} {r : ℕ}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (hr : 1 ≤ r) (hg_deg : 1 ≤ g.natDegree)
    (hg_npow : ∀ c : K, g ≠ Polynomial.C g.leadingCoeff * (Polynomial.X - Polynomial.C c) ^ g.natDegree)
    (hrel_pg : IsRelPrime p.derivative g)
    (hg_dvd : g ^ r ∣ (p.derivative * q.derivative.derivative - q.derivative * p.derivative.derivative))
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hnoJ : ∀ P : MvPolynomial (Fin 2) K, Irreducible P → ¬ P ^ (r + 1) ∣ numJac M R₁ R₂)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let L := AlgebraicClosure K
  let iKL := algebraMap K L
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  obtain ⟨hwrL, u₀, v₀, _, _, hpar₀, hu₀, _, φL', hFL₁, hFL₂, hKL⟩ :=
    twoSided_cremona_algClosed_transfer hwr hpar hu φ Ψ hF₁.symm hF₂.symm hK
  let pL := p.map iKL
  let qL := q.map iKL
  let gL := g.map iKL
  let ΨL := baseChangeCremona iKL Ψ
  let ML := MvPolynomial.map iKL M
  let R₁L := MvPolynomial.map iKL R₁
  let R₂L := MvPolynomial.map iKL R₂
  have hML : ML ≠ 0 :=
    fun h0 => hM (MvPolynomial.map_injective iKL iKL.injective (h0.trans (map_zero _).symm))
  have hprimL := isPrimTriple_mvPoly_map iKL hM hprim
  have hΨL_inv : ∀ (j : Fin 2) (R : MvPolynomial (Fin 2) K),
      Ψ.symm (amK (X j)) = amK R / amK M →
      ΨL.symm (amL (X j)) = amL (MvPolynomial.map iKL R) / amL ML := by
    intro j R hinv
    have h1 : amL (X j) = baseChangeFracHom iKL (amK (X j)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [h1, baseChangeCremona_symm_fracHom, hinv, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hnoJL : ∀ Q : MvPolynomial (Fin 2) L, Irreducible Q →
      ¬ Q ^ (r + 1) ∣ numJac ML R₁L R₂L := by
    rw [numJac_map_ringHom]
    exact not_pow_dvd_mvPoly_map_of_not_pow_dvd_charZero iKL (by omega) hnoJ
  obtain ⟨c₁, c₂, hc₁₂, hc₁_ev, hc₂_ev⟩ :=
    exists_two_distinct_roots_algClosed_of_not_eq_C_mul_sub_pow g hg_deg hg_npow
  have hbez_pg : ∃ A B : Polynomial K, A * p.derivative + B * g = 1 := by
    classical
    have hd_u : IsUnit (EuclideanDomain.gcd p.derivative g) :=
      hrel_pg (EuclideanDomain.gcd_dvd_left p.derivative g)
        (EuclideanDomain.gcd_dvd_right p.derivative g)
    obtain ⟨u_g, hu_g⟩ := isUnit_iff_exists_inv'.mp hd_u
    refine ⟨u_g * EuclideanDomain.gcdA p.derivative g,
      u_g * EuclideanDomain.gcdB p.derivative g, ?_⟩
    have hab := EuclideanDomain.gcd_eq_gcd_ab p.derivative g
    linear_combination hu_g - u_g * hab
  obtain ⟨Ap, Bg, hAB_eq⟩ := hbez_pg
  have hpL'_nz : ∀ {c : L}, gL.eval c = 0 → pL.derivative.eval c ≠ 0 := by
    intro c hgc hp0
    have hm := congrArg (fun f => Polynomial.eval c (Polynomial.map iKL f)) hAB_eq
    have hp'_map : (p.derivative).map iKL = pL.derivative := (Polynomial.derivative_map p iKL).symm
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, hp'_map,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hm
    change (Ap.map iKL).eval c * pL.derivative.eval c + (Bg.map iKL).eval c * gL.eval c = 1 at hm
    rw [hgc, hp0, mul_zero, mul_zero, add_zero] at hm
    exact zero_ne_one hm
  have hgL_dvd_W : gL ^ r ∣
      (pL.derivative * qL.derivative.derivative - qL.derivative * pL.derivative.derivative) := by
    have hm := map_dvd (Polynomial.mapRingHom iKL) hg_dvd
    simpa only [Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.derivative_map, pL, qL, gL] using hm
  have hWr_c₁ : (Polynomial.X - Polynomial.C c₁) ^ r ∣
      (pL.derivative * qL.derivative.derivative - qL.derivative * pL.derivative.derivative) :=
    dvd_trans (pow_dvd_pow_of_dvd (Polynomial.dvd_iff_isRoot.mpr hc₁_ev) r) hgL_dvd_W
  have hWr_c₂ : (Polynomial.X - Polynomial.C c₂) ^ r ∣
      (pL.derivative * qL.derivative.derivative - qL.derivative * pL.derivative.derivative) :=
    dvd_trans (pow_dvd_pow_of_dvd (Polynomial.dvd_iff_isRoot.mpr hc₂_ev) r) hgL_dvd_W
  have hα₁ : pL.derivative.eval c₁ ≠ 0 := hpL'_nz hc₁_ev
  have hα₂ : pL.derivative.eval c₂ ≠ 0 := hpL'_nz hc₂_ev
  obtain ⟨P₁, Q₁, hP₁_fac, hP₁_nz, hQ₁_fac⟩ :=
    immersed_wronskian_pow_dvd_tangent_taylor pL qL c₁ r hα₁ hWr_c₁
  obtain ⟨P₂, Q₂, hP₂_fac, hP₂_nz, hQ₂_fac⟩ :=
    immersed_wronskian_pow_dvd_tangent_taylor pL qL c₂ r hα₂ hWr_c₂
  have hno_line : ∀ (c : L), pL.derivative.eval c ≠ 0 →
      ∀ Q : MvPolynomial (Fin 2) L, Irreducible Q →
      ¬ Q ^ (r + 2 - 1) ∣
        MvPolynomial.C (pL.derivative.eval c) * (R₂L - MvPolynomial.C (qL.eval c) * ML) -
          MvPolynomial.C (qL.derivative.eval c) * (R₁L - MvPolynomial.C (pL.eval c) * ML) := by
    intro c hαc Q hQ hQk
    have hexp : r + 2 - 1 = r + 1 := by omega
    rw [hexp] at hQk
    have hrew :
        MvPolynomial.C (pL.derivative.eval c) * (R₂L - MvPolynomial.C (qL.eval c) * ML) -
          MvPolynomial.C (qL.derivative.eval c) * (R₁L - MvPolynomial.C (pL.eval c) * ML) =
        MvPolynomial.C (-pL.derivative.eval c * qL.eval c + qL.derivative.eval c * pL.eval c) * ML +
          MvPolynomial.C (-qL.derivative.eval c) * R₁L +
          MvPolynomial.C (pL.derivative.eval c) * R₂L := by
      simp only [map_add, map_neg, map_mul]; ring
    rw [hrew] at hQk
    have hQ_nprim : ¬ (Q ∣ ML ∧ Q ∣ R₁L ∧ Q ∣ R₂L) :=
      fun ⟨h1, h2, h3⟩ => hQ.not_isUnit (hprimL Q h1 h2 h3)
    have hQk_J := (cremona_pow_dvd_numJac_and_contraction_of_pow_dvd_linear_comb ΨL hML hQ hQ_nprim
      (hΨL_inv 0 R₁ hΨ0) (hΨL_inv 1 R₂ hΨ1) (Or.inr (Or.inr hαc)) (by omega) hQk).1
    exact hnoJL Q hQ hQk_J
  exact not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_generalCurve_twoPoints
    hwrL hpar₀ hu₀ c₁ c₂ (pL.derivative.eval c₁) (qL.derivative.eval c₁)
    (pL.derivative.eval c₂) (qL.derivative.eval c₂) hc₁₂ hα₁ hα₂
    (le_refl 1) (by omega) (le_refl 1) (by omega)
    hP₁_fac hP₁_nz hQ₁_fac hP₂_fac hP₂_nz hQ₂_fac
    φL' ΨL hML (hΨL_inv 0 R₁ hΨ0) (hΨL_inv 1 R₂ hΨ1)
    (hno_line c₁ hα₁) (hno_line c₂ hα₂)
    hFL₁.symm hFL₂.symm hKL

/-- **Intrinsic Graph-Curve All-Depth Exclusion Corollary (`p(w) = w`)**:
for any polynomial `q ∈ K[X]` over `[Field K] [CharZero K]` (`q'' ≠ 0`), if `g ^ r ∣ q''` (`1 ≤ r`,
`1 ≤ g.natDegree`, `∀ c : K, g ≠ C g.leadingCoeff * (X - C c) ^ g.natDegree`), then **every**
arbitrary-depth `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose primitive inverse `(R₁/M, R₂/M)` (`M ≠ 0`)
satisfies `∀ P ∈ K[u₁, u₂], Irreducible P → ¬ P ^ (r + 1) ∣ numJac M R₁ R₂` is unconditionally
excluded. -/
theorem not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_graphCurve_intrinsic
    {K : Type*} [Field K] [CharZero K]
    {q u v g : Polynomial K} {r : ℕ}
    (hwr : (Polynomial.X : Polynomial K).derivative * q.derivative.derivative ≠
      q.derivative * (Polynomial.X : Polynomial K).derivative.derivative)
    (hpar : (Polynomial.X : Polynomial K).derivative * v = q.derivative * u) (hu : u ≠ 0)
    (hr : 1 ≤ r) (hg_deg : 1 ≤ g.natDegree)
    (hg_npow : ∀ c : K, g ≠ Polynomial.C g.leadingCoeff * (Polynomial.X - Polynomial.C c) ^ g.natDegree)
    (hg_dvd : g ^ r ∣ q.derivative.derivative)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hnoJ : ∀ P : MvPolynomial (Fin 2) K, Irreducible P → ¬ P ^ (r + 1) ∣ numJac M R₁ R₂)
    (hF₁ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁)
    (hF₂ : φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  have hrel1 : IsRelPrime (Polynomial.X : Polynomial K).derivative g := by
    rw [Polynomial.derivative_X]
    exact fun _ hd _ => isUnit_of_dvd_one hd
  have hg_dvd' : g ^ r ∣
      ((Polynomial.X : Polynomial K).derivative * q.derivative.derivative -
        q.derivative * (Polynomial.X : Polynomial K).derivative.derivative) := by
    rw [Polynomial.derivative_X, Polynomial.derivative_one, one_mul, mul_zero, sub_zero]
    exact hg_dvd
  exact not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_intrinsic_wronskian_factor
    hwr hpar hu hr hg_deg hg_npow hrel1 hg_dvd' φ Ψ hM hprim hΨ0 hΨ1 hnoJ hF₁ hF₂

/-! ### Section 3: Zero-Real-Inflection Sextic Curve `(w, w⁶ + 5 w⁴ + 15 w²)` & Two-Factor Double-Pole Witness -/

/-- Sextic polynomial `q(w) = w⁶ + 5 w⁴ + 15 w²` with `q''(w) = 30 (w² + 1)²` (having zero rational
or real inflection points over `ℚ` / `ℝ`, and two distinct double inflection points `±i ∈ K̄` of
contact excess `3`). -/
def doubleInflectionSexticQ (K : Type*) [CommRing K] : Polynomial K :=
  Polynomial.X ^ 6 + Polynomial.C 5 * Polynomial.X ^ 4 + Polynomial.C 15 * Polynomial.X ^ 2

/-- Derivative `q'(w) = 6 w⁵ + 20 w³ + 30 w` of `doubleInflectionSexticQ K`. -/
def doubleInflectionSexticV (K : Type*) [CommRing K] : Polynomial K :=
  Polynomial.C 6 * Polynomial.X ^ 5 + Polynomial.C 20 * Polynomial.X ^ 3 +
    Polynomial.C 30 * Polynomial.X

private lemma doubleInflectionSexticQ_deriv {K : Type*} [CommRing K] :
    (doubleInflectionSexticQ K).derivative = doubleInflectionSexticV K := by
  unfold doubleInflectionSexticQ doubleInflectionSexticV
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_pow]
  simp only [Polynomial.C_eq_natCast, map_ofNat]
  norm_num
  ring

private lemma doubleInflectionSexticQ_deriv2 {K : Type*} [CommRing K] :
    (doubleInflectionSexticQ K).derivative.derivative =
      Polynomial.C 30 * (Polynomial.X ^ 2 + 1) ^ 2 := by
  rw [doubleInflectionSexticQ_deriv]
  unfold doubleInflectionSexticV
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_X]
  simp only [Polynomial.C_eq_natCast, map_ofNat]
  norm_num
  ring

theorem doubleInflectionSextic_parallel {K : Type*} [CommRing K] :
    (Polynomial.X : Polynomial K).derivative * doubleInflectionSexticV K =
      (doubleInflectionSexticQ K).derivative * 1 := by
  rw [Polynomial.derivative_X, one_mul, mul_one, doubleInflectionSexticQ_deriv]

theorem doubleInflectionSextic_wronskian_ne {K : Type*} [Field K] [CharZero K] :
    (Polynomial.X : Polynomial K).derivative * (doubleInflectionSexticQ K).derivative.derivative ≠
      (doubleInflectionSexticQ K).derivative * (Polynomial.X : Polynomial K).derivative.derivative := by
  rw [Polynomial.derivative_X, Polynomial.derivative_one, one_mul, mul_zero,
    doubleInflectionSexticQ_deriv2]
  intro h0
  have hc := congrArg (fun f => Polynomial.eval 0 f) h0
  simp at hc

/-- **All-Depth Exclusion of ALL Cube-Free-`numJac` Cremona Maps (`¬ P³ ∣ numJac`) on the
Zero-Real-Inflection Sextic Curve `(w, w⁶ + 5 w⁴ + 15 w²)`**:
over any `[Field K] [CharZero K]`, excludes **100%** of `(φ, Ψ) ∈ Cr₂(K) × Cr₂(K)` whose primitive
inverse `(R₁/M, R₂/M)` satisfies `∀ P ∈ K[u₁, u₂], Irreducible P → ¬ P ^ 3 ∣ numJac M R₁ R₂`
(allowing double poles `M = P₁² ⋯ P_s²` and arbitrarily many distinct squared prime factors in
`numJac`). -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_doubleInflectionSextic_noCubeNumJac
    {K : Type*} [Field K] [CharZero K]
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {R₁ R₂ M F₁ F₂ : MvPolynomial (Fin 2) K}
    (hM : M ≠ 0)
    (hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d)
    (hΨ0 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hΨ1 : Ψ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) R₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) M)
    (hnoJ : ∀ P : MvPolynomial (Fin 2) K, Irreducible P → ¬ P ^ 3 ∣ numJac M R₁ R₂)
    (hF₁ : φ (sweepFieldEmbedding (p := Polynomial.X) (q := doubleInflectionSexticQ K)
        (u := (1 : Polynomial K)) (v := doubleInflectionSexticV K)
        (doubleInflectionSextic_wronskian_ne (K := K))
        (doubleInflectionSextic_parallel (K := K)) one_ne_zero
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁)
    (hF₂ : φ (sweepFieldEmbedding (p := Polynomial.X) (q := doubleInflectionSexticQ K)
        (u := (1 : Polynomial K)) (v := doubleInflectionSexticV K)
        (doubleInflectionSextic_wronskian_ne (K := K))
        (doubleInflectionSextic_parallel (K := K)) one_ne_zero
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  set g : Polynomial K := Polynomial.X ^ 2 + 1
  have hg_mon : g.Monic := by
    have hm : (Polynomial.X ^ 2 + Polynomial.C (1 : K)).Monic := Polynomial.monic_X_pow_add_C 1 two_ne_zero
    simpa [g] using hm
  have hg_deg : g.natDegree = 2 := by simp [g]
  have hg_npow : ∀ c : K, g ≠ Polynomial.C g.leadingCoeff * (Polynomial.X - Polynomial.C c) ^ g.natDegree := by
    intro c hpow
    rw [hg_mon.leadingCoeff, map_one, one_mul, hg_deg] at hpow
    have h1 := congrArg (fun f => Polynomial.coeff f 1) hpow
    have h0 := congrArg (fun f => Polynomial.coeff f 0) hpow
    have hsq : (Polynomial.X - Polynomial.C c) ^ 2 =
        Polynomial.X ^ 2 - Polynomial.C (2 * c) * Polynomial.X + Polynomial.C (c ^ 2) := by
      simp only [map_mul, map_ofNat, map_pow]; ring
    rw [hsq] at h1 h0
    dsimp only [g] at h1 h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C] at h1 h0
    norm_num at h1 h0
    rw [h1] at h0
    norm_num at h0
  have hg_dvd : g ^ 2 ∣ (doubleInflectionSexticQ K).derivative.derivative := by
    rw [doubleInflectionSexticQ_deriv2]
    exact ⟨Polynomial.C 30, by dsimp only [g]; ring⟩
  exact not_isPlanarKellerPair_of_arbitrary_twoSided_cremona_graphCurve_intrinsic
    (r := 2) (g := g)
    (doubleInflectionSextic_wronskian_ne (K := K))
    (doubleInflectionSextic_parallel (K := K)) one_ne_zero
    (by omega) (by rw [hg_deg]; omega) hg_npow hg_dvd
    φ Ψ hM hprim hΨ0 hΨ1 hnoJ hF₁ hF₂

private lemma irreducible_of_totalDegree_eq_one {K : Type*} [Field K]
    {Q : MvPolynomial (Fin 2) K} (hQ_ne : Q ≠ 0) (htd : Q.totalDegree = 1) :
    Irreducible Q := by
  have hnu : ¬ IsUnit Q := by
    intro hU
    obtain ⟨c, _, hc⟩ := exists_eq_C_of_isUnit_mvPoly hU
    have h0 : Q.totalDegree = 0 := by rw [hc]; exact MvPolynomial.totalDegree_C c
    rw [htd] at h0; exact one_ne_zero h0
  refine ⟨hnu, fun a b hab => ?_⟩
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hQ_ne)
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hQ_ne)
  have hsum : a.totalDegree + b.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain ha_ne hb_ne, ← hab, htd]
  have hunit_of_td0 : ∀ {q : MvPolynomial (Fin 2) K}, q ≠ 0 → q.totalDegree = 0 → IsUnit q := by
    intro q hq_ne hq0
    have hqC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq0
    have hc_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hqC, h0, map_zero])
    rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C
  rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha0 | hb0
  · exact Or.inl (hunit_of_td0 ha_ne ha0)
  · exact Or.inr (hunit_of_td0 hb_ne hb0)

private lemma totalDegree_Xi_add_one {K : Type*} [Field K] (i : Fin 2) :
    ((X i : MvPolynomial (Fin 2) K) + 1).totalDegree = 1 := by
  have hle : ((X i : MvPolynomial (Fin 2) K) + 1).totalDegree ≤ 1 := by
    have h1 : (1 : MvPolynomial (Fin 2) K) = MvPolynomial.C 1 := rfl
    calc
      ((X i : MvPolynomial (Fin 2) K) + 1).totalDegree ≤
          max (X i : MvPolynomial (Fin 2) K).totalDegree (MvPolynomial.C (1 : K)).totalDegree :=
        MvPolynomial.totalDegree_add _ _
      _ = 1 := by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]; simp
  have hpos : 0 < ((X i : MvPolynomial (Fin 2) K) + 1).totalDegree := by
    by_contra h0
    have htd0 : ((X i : MvPolynomial (Fin 2) K) + 1).totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
    have hev0 := congrArg (MvPolynomial.eval (fun _ => (0 : K))) hC
    have hev1 := congrArg (MvPolynomial.eval (fun _ => (-1 : K))) hC
    simp at hev0 hev1
  omega

private def shiftXY1Aut (K : Type*) [Field K] : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 + 1, X 1 + 1])
    (MvPolynomial.aeval ![X 0 - 1, X 1 - 1])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

/-- Three-stage `monomial ∘ translation ∘ monomial` plane Cremona transformation
`twoFactorDoublePoleCremona K` with primitive inverse
`Ψ⁻¹(u₁, u₂) = ((u₁ + 1) u₂ / ((u₁ + 1)² u₂), (u₂ + 1) / ((u₁ + 1)² u₂))`:
simultaneously exhibits a double pole (`M = (u₁ + 1)² u₂`, `¬ Squarefree M`), a non-squarefree
Jacobian numerator (`numJac M R₁ R₂ = u₂ (u₁ + 1)²`, `¬ Squarefree numJac`), **two** non-associated
irreducible factors `u₂` and `u₁ + 1` in `numJac` (`s = 2`), and `¬ P ^ 3 ∣ numJac M R₁ R₂`. -/
def twoFactorDoublePoleCremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  ((laurentMonomialCremona K (-1) 0 (-2) 1 (Or.inr (by norm_num))).trans
    ((cremonaOfPolyAut (shiftXY1Aut K)).trans
      (laurentMonomialCremona K 1 0 0 (-1) (Or.inr (by norm_num))))).symm

/-- Separation witness for `twoFactorDoublePoleCremona K`. -/
theorem twoFactorDoublePoleCremona_witness {K : Type*} [Field K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let Ψ := twoFactorDoublePoleCremona K
    let M : MvPolynomial (Fin 2) K := (X 0 + 1) ^ 2 * X 1
    let R₁ : MvPolynomial (Fin 2) K := (X 0 + 1) * X 1
    let R₂ : MvPolynomial (Fin 2) K := X 1 + 1
    M ≠ 0 ∧
    (∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d) ∧
    ¬ Squarefree M ∧
    numJac M R₁ R₂ = X 1 * (X 0 + 1) ^ 2 ∧
    ¬ Squarefree (numJac M R₁ R₂) ∧
    Irreducible (X 1 : MvPolynomial (Fin 2) K) ∧
    Irreducible (X 0 + 1 : MvPolynomial (Fin 2) K) ∧
    ¬ Associated (X 1 : MvPolynomial (Fin 2) K) (X 0 + 1) ∧
    (∀ P : MvPolynomial (Fin 2) K, Irreducible P → ¬ P ^ 3 ∣ numJac M R₁ R₂) ∧
    Ψ.symm (am (X 0)) = am R₁ / am M ∧
    Ψ.symm (am (X 1)) = am R₂ / am M := by
  intro am Ψ M R₁ R₂
  have hX1_ne : (X 1 : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hX01_ne : (X 0 + 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
    intro h0; have h1 := congrArg (MvPolynomial.eval ![(0 : K), 0]) h0; simp at h1
  have hX1_irr : Irreducible (X 1 : MvPolynomial (Fin 2) K) :=
    irreducible_of_totalDegree_eq_one hX1_ne (MvPolynomial.totalDegree_X 1)
  have hX01_irr : Irreducible (X 0 + 1 : MvPolynomial (Fin 2) K) :=
    irreducible_of_totalDegree_eq_one hX01_ne (totalDegree_Xi_add_one 0)
  have hM_ne : M ≠ 0 := mul_ne_zero (pow_ne_zero 2 hX01_ne) hX1_ne
  have hn_X1_R₂ : ¬ (X 1 : MvPolynomial (Fin 2) K) ∣ R₂ := by
    rintro ⟨Q, hQ⟩
    have h1 := congrArg (MvPolynomial.eval ![(0 : K), 0]) hQ
    simp [R₂] at h1
  have hn_X01_R₂ : ¬ (X 0 + 1 : MvPolynomial (Fin 2) K) ∣ R₂ := by
    rintro ⟨Q, hQ⟩
    have h1 := congrArg (MvPolynomial.eval ![(-1 : K), 0]) hQ
    simp [R₂] at h1
  have hn_X1_X01 : ¬ (X 1 : MvPolynomial (Fin 2) K) ∣ (X 0 + 1) := by
    rintro ⟨Q, hQ⟩
    have h1 := congrArg (MvPolynomial.eval ![(0 : K), 0]) hQ
    simp at h1
  have hnassoc : ¬ Associated (X 1 : MvPolynomial (Fin 2) K) (X 0 + 1) :=
    fun hassoc => hn_X1_X01 hassoc.dvd
  have hrel_MR₂ : IsRelPrime M R₂ := by
    dsimp only [M]
    exact IsRelPrime.mul_left
      (((Irreducible.isRelPrime_iff_not_dvd hX01_irr).mpr hn_X01_R₂).pow_left)
      ((Irreducible.isRelPrime_iff_not_dvd hX1_irr).mpr hn_X1_R₂)
  have hprim : ∀ d : MvPolynomial (Fin 2) K, d ∣ M → d ∣ R₁ → d ∣ R₂ → IsUnit d :=
    fun _ hdM _ hdR₂ => hrel_MR₂ hdM hdR₂
  have hnsfM : ¬ Squarefree M := fun hsf =>
    hX01_irr.not_isUnit (hsf (X 0 + 1) ⟨X 1, by dsimp [M]; ring⟩)
  have hJ : numJac M R₁ R₂ = X 1 * (X 0 + 1) ^ 2 := by
    dsimp only [M, R₁, R₂]
    have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
    have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
    have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
    have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
    have hsq : ((X 0 : MvPolynomial (Fin 2) K) + 1) ^ 2 = (X 0 + 1) * (X 0 + 1) := sq _
    rw [hsq]
    unfold numJac jacobianBracket
    simp only [Derivation.leibniz, map_add, pderiv_one, hp00, hp11, hp01, hp10, smul_eq_mul]
    ring
  have hnsfJ : ¬ Squarefree (numJac M R₁ R₂) := by
    rw [hJ]
    exact fun hsf => hX01_irr.not_isUnit (hsf (X 0 + 1) ⟨X 1, by ring⟩)
  have hnoCube : ∀ P : MvPolynomial (Fin 2) K, Irreducible P → ¬ P ^ 3 ∣ numJac M R₁ R₂ := by
    rw [hJ]
    intro P hP hP3
    have hP_td : 1 ≤ P.totalDegree := by
      by_contra h0
      have htd0 : P.totalDegree = 0 := by omega
      have hPC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc_ne : P.coeff 0 ≠ 0 := fun h => hP.ne_zero (by rw [hPC, h, map_zero])
      exact hP.not_isUnit (hPC ▸ (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C)
    have hP3_td : 3 ≤ (P ^ 3).totalDegree := by
      have h3eq : P ^ 3 = P * (P * P) := by ring
      rw [h3eq, MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero (mul_ne_zero hP.ne_zero hP.ne_zero),
        MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero hP.ne_zero]
      omega
    have hrel_factors : IsRelPrime (X 1 : MvPolynomial (Fin 2) K) ((X 0 + 1) ^ 2) :=
      ((Irreducible.isRelPrime_iff_not_dvd hX1_irr).mpr hn_X1_X01).pow_right
    have hP_prod : P ∣ X 1 * (X 0 + 1) ^ 2 :=
      dvd_trans ⟨P ^ 2, by ring⟩ hP3
    have hcop_cancel : ∀ {A B : MvPolynomial (Fin 2) K}, ¬ P ∣ A → P ^ 3 ∣ A * B → P ^ 3 ∣ B := by
      intro A B hnA hd
      have hstep : ∀ (m : ℕ) {C : MvPolynomial (Fin 2) K}, P ^ m ∣ A * C → P ^ m ∣ C := by
        intro m
        induction m with
        | zero => intro C _; rw [pow_zero]; exact one_dvd C
        | succ m ih =>
          intro C hm_dvd
          have hPC : P ∣ C :=
            (hP.prime.dvd_or_dvd
              (dvd_trans (by rw [pow_succ']; exact dvd_mul_right P (P ^ m)) hm_dvd)).resolve_left hnA
          rcases hPC with ⟨C', rfl⟩
          rcases hm_dvd with ⟨T, hT⟩
          have hm' : P ^ m ∣ A * C' := by
            refine ⟨T, mul_left_cancel₀ hP.ne_zero ?_⟩
            calc
              P * (A * C') = A * (P * C') := by ring
              _ = P ^ (m + 1) * T := hT
              _ = P * (P ^ m * T) := by rw [pow_succ']; ring
          rw [pow_succ']
          exact mul_dvd_mul_left P (ih hm')
      exact hstep 3 hd
    rcases hP.prime.dvd_or_dvd hP_prod with hPX1 | hPX01
    · have hnPX01 : ¬ P ∣ (X 0 + 1) ^ 2 := fun h => hP.not_isUnit (hrel_factors hPX1 h)
      rw [mul_comm] at hP3
      rcases hcop_cancel hnPX01 hP3 with ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hX1_ne)
      have htd := congrArg MvPolynomial.totalDegree hQ
      rw [MvPolynomial.totalDegree_X,
        MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero 3 hP.ne_zero) hQ_ne] at htd
      omega
    · have hnPX1 : ¬ P ∣ (X 1 : MvPolynomial (Fin 2) K) :=
        fun h => hP.not_isUnit (hrel_factors h hPX01)
      rcases hcop_cancel hnPX1 hP3 with ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ pow_ne_zero 2 hX01_ne)
      have htd := congrArg MvPolynomial.totalDegree hQ
      have hsq_td : ((X 0 + 1 : MvPolynomial (Fin 2) K) ^ 2).totalDegree = 2 := by
        rw [sq, MvPolynomial.totalDegree_mul_of_isDomain hX01_ne hX01_ne, totalDegree_Xi_add_one]
      rw [hsq_td, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero 3 hP.ne_zero) hQ_ne] at htd
      omega
  have hinj : Function.Injective am := IsFractionRing.injective _ _
  have hX1_am : am (X 1) ≠ 0 := fun h0 => hX1_ne (hinj (h0.trans (map_zero am).symm))
  have hX01_am : am (X 0) + 1 ≠ 0 := by
    have h1 : am (X 0) + 1 = am (X 0 + 1) := by rw [map_add, map_one]
    rw [h1]; exact fun h0 => hX01_ne (hinj (h0.trans (map_zero am).symm))
  have hΨ0 : Ψ.symm (am (X 0)) = am R₁ / am M := by
    dsimp only [Ψ, twoFactorDoublePoleCremona, R₁, M]
    rw [AlgEquiv.symm_symm, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    have h0 := laurentMonomialCremona_X_zero K (-1) 0 (-2) 1 (Or.inr (by norm_num))
    dsimp only at h0
    have hs0 := laurentMonomialCremona_X_zero K 1 0 0 (-1) (Or.inr (by norm_num))
    dsimp only at hs0
    rw [h0, zpow_neg_one, zpow_zero, mul_one, map_inv₀, cremonaOfPolyAut_algebraMap]
    simp only [shiftXY1Aut, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, map_add, map_one, map_inv₀]
    rw [hs0, zpow_one, zpow_zero, mul_one]
    simp only [map_mul, map_pow, map_add, map_one]
    dsimp only [am] at hX01_am hX1_am ⊢
    field_simp [hX01_am, hX1_am]
  have hΨ1 : Ψ.symm (am (X 1)) = am R₂ / am M := by
    dsimp only [Ψ, twoFactorDoublePoleCremona, R₂, M]
    rw [AlgEquiv.symm_symm, AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    have h1 := laurentMonomialCremona_X_one K (-1) 0 (-2) 1 (Or.inr (by norm_num))
    dsimp only at h1
    have hs0 := laurentMonomialCremona_X_zero K 1 0 0 (-1) (Or.inr (by norm_num))
    dsimp only at hs0
    have hs1 := laurentMonomialCremona_X_one K 1 0 0 (-1) (Or.inr (by norm_num))
    dsimp only at hs1
    rw [h1, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, zpow_one,
      map_mul, map_inv₀, map_pow, cremonaOfPolyAut_algebraMap, cremonaOfPolyAut_algebraMap]
    simp only [shiftXY1Aut, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_inv₀, map_pow, map_add, map_one]
    rw [hs0, hs1]
    simp only [zpow_one, zpow_zero, zpow_neg_one, one_mul, mul_one]
    dsimp only [am] at hX01_am hX1_am ⊢
    field_simp [hX01_am, hX1_am]
    ring
  exact ⟨hM_ne, hprim, hnsfM, hJ, hnsfJ, hX1_irr, hX01_irr, hnassoc, hnoCube, hΨ0, hΨ1⟩

/-- Unconditional all-pre-Cremona exclusion of the two-factor double-pole 3-stage map
`twoFactorDoublePoleCremona K` on the zero-real-inflection sextic curve
`(w, w⁶ + 5 w⁴ + 15 w²)`. -/
theorem not_isPlanarKellerPair_of_arbitrary_preCremona_twoFactorDoublePolePost_doubleInflectionSextic
    {K : Type*} [Field K] [CharZero K]
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : φ (sweepFieldEmbedding (p := Polynomial.X) (q := doubleInflectionSexticQ K)
        (u := (1 : Polynomial K)) (v := doubleInflectionSexticV K)
        (doubleInflectionSextic_wronskian_ne (K := K))
        (doubleInflectionSextic_parallel (K := K)) one_ne_zero
        (twoFactorDoublePoleCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁)
    (hF₂ : φ (sweepFieldEmbedding (p := Polynomial.X) (q := doubleInflectionSexticQ K)
        (u := (1 : Polynomial K)) (v := doubleInflectionSexticV K)
        (doubleInflectionSextic_wronskian_ne (K := K))
        (doubleInflectionSextic_parallel (K := K)) one_ne_zero
        (twoFactorDoublePoleCremona K
          (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  obtain ⟨hM_ne, hprim, _, _, _, _, _, _, hnoCube, hΨ0, hΨ1⟩ :=
    twoFactorDoublePoleCremona_witness (K := K)
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_doubleInflectionSextic_noCubeNumJac
    φ (twoFactorDoublePoleCremona K) hM_ne hprim hΨ0 hΨ1 hnoCube hF₁ hF₂

end

end TruthMines.PlanarJacobianCremona
