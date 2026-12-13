import TruthMines.MixedAbelianGroupDeterminants.CyclicPowerExtensionTransfer

/-!
# Universal Mixed-Quotient Fourier Determinant Reduction (`ℤ_{p^t} × ℤ_p → ℤ_p × ℤ_p`)

For any prime `p`, any exponent `t ≥ 1`, and any rank-2 base profile `F : ZMod p × ZMod p → ℤ`
on the elementary abelian quotient `ℤ_p × ℤ_p` of `ℤ_{p^t} × ℤ_p` under `(x, y) ↦ (x mod p, y)`,
this module defines:
* `mixedPullbackVec p t F : ZMod (p ^ t) × ZMod p → ℤ` representing `(1 - X) + π^*(F)`, and
* `mixedCompanionRank2Vec p t F : ZMod p × ZMod p → ℤ` representing `(1 - X) + p^{t - 1} F`,

and proves the exact integer determinant reduction identity (`groupDet_mixedPullbackVec_eq`):
`groupDet (mixedPullbackVec p t F) = (p : ℤ) ^ ((t - 1) * p) * groupDet (mixedCompanionRank2Vec p t F)`
together with exact augmentation matching
`∑ u, mixedPullbackVec p t F u = p^{t - 1} * ∑ w, F w` (`sum_mixedPullbackVec`).

In contrast to Theorem 3.2(i) of Michael J. Mossinghoff and Christopher Pinner (*The integer group
determinants for `ℤ_p^n`*, `arXiv:2609.21224v1`, September 2026, p. 11), which perturbs `X - 1`
only on the trivial character of `ℤ_{p^t}` via `∏_{j=1}^t Φ_{p^j}(X)` (paying `2 t p` from `X - 1`
alone), pulling `F` back from the `ℤ_p × ℤ_p` quotient leaves all `(p^t - p) p` characters of order
`≥ p^2` at `1 - ω^α` (contributing `p^{(t - 1) p}`) while simultaneously coupling all `p^2`
characters of order dividing `p` into `mixedCompanionRank2Vec p t F`.
-/

set_option autoImplicit false

namespace TruthMines.MixedAbelianGroupDeterminants

open scoped BigOperators
open Finset Matrix Polynomial TruthMines.VandiverBernoulliGroupDeterminants

/-! ## General Cyclotomic Root Identities for Arbitrary Order `N ≥ 1` -/

/-- Existence of a characteristic-zero field extension of `ℚ` containing a primitive `N`-th root
of unity for any `N > 0`. -/
theorem exists_charZero_primitiveRoot_pos (N : ℕ) (hN : 0 < N) :
    ∃ ω : (Polynomial.cyclotomic N ℚ).SplittingField, IsPrimitiveRoot ω N := by
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (N : (Polynomial.cyclotomic N ℚ).SplittingField) :=
    ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  have hdeg_ne : (Polynomial.cyclotomic N ℚ).degree ≠ 0 :=
    (Polynomial.degree_cyclotomic_pos N ℚ hN).ne'
  obtain ⟨ω, hω⟩ := Polynomial.Splits.exists_eval_eq_zero
    (Polynomial.SplittingField.splits (Polynomial.cyclotomic N ℚ))
    (by rwa [Polynomial.degree_map])
  rw [Polynomial.eval_map, ← Polynomial.eval_map, ← Polynomial.IsRoot.def,
    Polynomial.map_cyclotomic, Polynomial.isRoot_cyclotomic_iff] at hω
  exact ⟨ω, hω⟩

/-- For any `N > 0` and any primitive `N`-th root of unity `ω` in a field `K`,
`∏_{j ∈ (range N).erase 0} (1 - ω^j) = N`. -/
theorem prod_one_sub_pow_isPrimitiveRoot {K : Type*} [Field K] {N : ℕ} (hN : 0 < N)
    {ω : K} (hω : IsPrimitiveRoot ω N) :
    (∏ j ∈ (Finset.range N).erase 0, (1 - ω ^ j)) = (N : K) := by
  classical
  let P₁ : K[X] := X ^ N - 1
  let P₂ : K[X] := ∏ c ∈ Finset.range N, (X - C (ω ^ c))
  have hmon₁ : P₁.Monic := by
    simpa [P₁] using Polynomial.monic_X_pow_sub_C (1 : K) hN.ne'
  have hdeg₁ : P₁.natDegree = N := by
    simpa [P₁] using Polynomial.natDegree_X_pow_sub_C (n := N) (r := (1 : K))
  have hmon₂ : P₂.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C (ω ^ c)
  have hdeg₂ : P₂.natDegree = N := by
    dsimp only [P₂]
    rw [Polynomial.natDegree_prod_of_monic (h := fun c _ => Polynomial.monic_X_sub_C (ω ^ c))]
    have hterm : ∀ c ∈ Finset.range N, (X - C (ω ^ c)).natDegree = 1 :=
      fun c _ => Polynomial.natDegree_X_sub_C (ω ^ c)
    rw [Finset.sum_congr rfl hterm]
    simp
  have hP_eq : P₁ = P₂ := by
    by_contra hne
    have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (P₁ - P₂).natDegree < N := by
      refine (Polynomial.natDegree_lt_iff_degree_lt hsub_ne).mpr ?_
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.coeff_sub, sub_eq_zero]
      rcases lt_or_eq_of_le hm with hgt | rfl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · have hc1 : P₁.coeff N = P₁.leadingCoeff := by rw [← hdeg₁]; rfl
        have hc2 : P₂.coeff N = P₂.leadingCoeff := by rw [← hdeg₂]; rfl
        rw [hc1, hc2, hmon₁.leadingCoeff, hmon₂.leadingCoeff]
    let S : Finset K := (Finset.range N).image (fun c => ω ^ c)
    have hS_card : S.card = N := by
      dsimp only [S]
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range N
      · intro a ha b hb hab
        exact hω.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
    have hS_roots : S.val ≤ (P₁ - P₂).roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro z hz
      have hz_mem : z ∈ S := hz
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
      rcases Finset.mem_image.mp hz_mem with ⟨c, hc, rfl⟩
      have hev₁ : P₁.eval (ω ^ c) = 0 := by
        simp only [P₁, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        rw [← pow_mul, mul_comm c N, pow_mul, hω.pow_eq_one, one_pow, sub_self]
      have hev₂ : P₂.eval (ω ^ c) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hc (by simp)
      rw [hev₁, hev₂]
    have hcard_le : S.card ≤ (P₁ - P₂).natDegree :=
      le_trans (Multiset.card_le_card hS_roots) (Polynomial.card_roots' _)
    omega
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
  have hP₂_split : P₂ = (X - 1) * ∏ c ∈ (Finset.range N).erase 0, (X - C (ω ^ c)) := by
    dsimp only [P₂]
    rw [← Finset.mul_prod_erase _ _ h0_mem]
    simp
  have hP₁_split : P₁ = (X - 1) * (∑ j ∈ Finset.range N, X ^ j) := by
    dsimp only [P₁]
    rw [mul_comm, geom_sum_mul]
  have hXm1_ne : (X - 1 : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hquot : (∏ c ∈ (Finset.range N).erase 0, (X - C (ω ^ c))) =
      ∑ j ∈ Finset.range N, X ^ j := by
    apply mul_left_cancel₀ hXm1_ne
    rw [← hP₂_split, ← hP₁_split, hP_eq]
  have heval := congrArg (Polynomial.eval (1 : K)) hquot
  rw [Polynomial.eval_prod, Polynomial.eval_finsetSum] at heval
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
    one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at heval
  exact heval

/-- 1D character orthogonality on `ZMod N` for any `N > 0` and primitive `N`-th root `ω`. -/
theorem sum_zmod_pow_isPrimitiveRoot {K : Type*} [Field K] {N : ℕ} [NeZero N]
    {ω : K} (hω : IsPrimitiveRoot ω N) (δ : ZMod N) :
    (∑ x : ZMod N, ω ^ (δ * x).val) = if δ = 0 then (N : K) else 0 := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hpow_mod : ∀ n : ℕ, ω ^ (n % N) = ω ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  by_cases hδ : δ = 0
  · subst hδ
    simp [ZMod.card]
  · simp only [hδ, ↓reduceIte]
    let ξ : K := ω ^ δ.val
    have hξ_ne : ξ - 1 ≠ 0 := by
      intro h0
      have h1 : ω ^ δ.val = 1 := sub_eq_zero.mp h0
      have hdvd : N ∣ δ.val := (hω.pow_eq_one_iff_dvd δ.val).mp h1
      have hpos : 0 < δ.val := Nat.pos_of_ne_zero fun hz => hδ ((ZMod.val_eq_zero δ).mp hz)
      have := Nat.le_of_dvd hpos hdvd
      have := ZMod.val_lt δ
      omega
    have hξ_pow : ξ ^ N = 1 := by
      dsimp only [ξ]
      rw [← pow_mul, mul_comm δ.val N, pow_mul, hω.pow_eq_one, one_pow]
    have hbij : (∑ x : ZMod N, ω ^ (δ * x).val) = ∑ j ∈ Finset.range N, ξ ^ j := by
      refine Finset.sum_bij (fun (x : ZMod N) _ => x.val) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
      · intro x₁ _ x₂ _ h; exact ZMod.val_injective N h
      · intro j hj
        exact ⟨(j : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
      · intro x _
        dsimp only [ξ]
        rw [ZMod.val_mul, hpow_mod, pow_mul]
    rw [hbij]
    apply mul_right_cancel₀ hξ_ne
    rw [geom_sum_mul, hξ_pow, sub_self, zero_mul]

/-- 2D Fourier determinant diagonalization on `ZMod N × ZMod M` over any characteristic-zero field
containing primitive `N`-th and `M`-th roots of unity `ω` and `ζ`. -/
theorem groupDet_prod_zmod_eq_prod_fourier {K : Type*} [Field K] [CharZero K]
    {N M : ℕ} [NeZero N] [NeZero M] {ω ζ : K}
    (hω : IsPrimitiveRoot ω N) (hζ : IsPrimitiveRoot ζ M)
    (v : ZMod N × ZMod M → ℤ) :
    ((groupDet v : ℤ) : K) =
      ∏ χ : ZMod N × ZMod M,
        ∑ g : ZMod N × ZMod M,
          (v g : K) * ω ^ (χ.1 * g.1).val * ζ ^ (χ.2 * g.2).val := by
  classical
  have hω_mod : ∀ n : ℕ, ω ^ (n % N) = ω ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hζ_mod : ∀ n : ℕ, ζ ^ (n % M) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n M, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hω_add : ∀ a b : ZMod N, ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
    intro a b; rw [ZMod.val_add, hω_mod, pow_add]
  have hζ_add : ∀ a b : ZMod M, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
    intro a b; rw [ZMod.val_add, hζ_mod, pow_add]
  let M_K : Matrix (ZMod N × ZMod M) (ZMod N × ZMod M) K :=
    (groupMatrix v).map (Int.castRingHom K)
  have hM_det : M_K.det = ((groupDet v : ℤ) : K) := by
    simpa [M_K, groupDet] using (RingHom.map_det (Int.castRingHom K) (groupMatrix v)).symm
  let F_neg : Matrix (ZMod N × ZMod M) (ZMod N × ZMod M) K :=
    Matrix.of fun g χ => ω ^ (-(χ.1 * g.1)).val * ζ ^ (-(χ.2 * g.2)).val
  let F_pos : Matrix (ZMod N × ZMod M) (ZMod N × ZMod M) K :=
    Matrix.of fun χ g => ω ^ (χ.1 * g.1).val * ζ ^ (χ.2 * g.2).val
  have hF_prod : F_pos * F_neg =
      ((N : K) * (M : K)) • (1 : Matrix (ZMod N × ZMod M) (ZMod N × ZMod M) K) := by
    ext χ₁ χ₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hsplit : ∀ x : ZMod N, ∀ y : ZMod M,
        F_pos χ₁ (x, y) * F_neg (x, y) χ₂ =
          ω ^ ((χ₁.1 - χ₂.1) * x).val * ζ ^ ((χ₁.2 - χ₂.2) * y).val := by
      intro x y
      dsimp only [F_pos, F_neg, Matrix.of_apply]
      have h1 : ω ^ (χ₁.1 * x).val * ω ^ (-(χ₂.1 * x)).val = ω ^ ((χ₁.1 - χ₂.1) * x).val := by
        rw [← hω_add]; congr 2; ring
      have h2 : ζ ^ (χ₁.2 * y).val * ζ ^ (-(χ₂.2 * y)).val = ζ ^ ((χ₁.2 - χ₂.2) * y).val := by
        rw [← hζ_add]; congr 2; ring
      calc
        (ω ^ (χ₁.1 * x).val * ζ ^ (χ₁.2 * y).val) *
            (ω ^ (-(χ₂.1 * x)).val * ζ ^ (-(χ₂.2 * y)).val)
          = (ω ^ (χ₁.1 * x).val * ω ^ (-(χ₂.1 * x)).val) *
              (ζ ^ (χ₁.2 * y).val * ζ ^ (-(χ₂.2 * y)).val) := by ring
        _ = ω ^ ((χ₁.1 - χ₂.1) * x).val * ζ ^ ((χ₁.2 - χ₂.2) * y).val := by rw [h1, h2]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_zmod_pow_isPrimitiveRoot hω (χ₁.1 - χ₂.1),
      sum_zmod_pow_isPrimitiveRoot hζ (χ₁.2 - χ₂.2)]
    by_cases h1 : χ₁.1 = χ₂.1 <;> by_cases h2 : χ₁.2 = χ₂.2
    · have heq : χ₁ = χ₂ := Prod.ext h1 h2
      subst heq; simp [sub_self]
    · have hne : χ₁ ≠ χ₂ := fun h => h2 (congrArg Prod.snd h)
      have hs2 : χ₁.2 - χ₂.2 ≠ 0 := sub_ne_zero.mpr h2
      simp [hs2, Matrix.one_apply_ne hne]
    · have hne : χ₁ ≠ χ₂ := fun h => h1 (congrArg Prod.fst h)
      have hs1 : χ₁.1 - χ₂.1 ≠ 0 := sub_ne_zero.mpr h1
      simp [hs1, Matrix.one_apply_ne hne]
    · have hne : χ₁ ≠ χ₂ := fun h => h1 (congrArg Prod.fst h)
      have hs1 : χ₁.1 - χ₂.1 ≠ 0 := sub_ne_zero.mpr h1
      simp [hs1, Matrix.one_apply_ne hne]
  have hF_det_ne : F_neg.det ≠ 0 := by
    intro h0
    have hm := congrArg Matrix.det hF_prod
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hm
    have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hM_ne : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    exact pow_ne_zero _ (mul_ne_zero hN_ne hM_ne) hm.symm
  let χ_val : ZMod N × ZMod M → K := fun χ =>
    ∑ g : ZMod N × ZMod M, (v g : K) * ω ^ (χ.1 * g.1).val * ζ ^ (χ.2 * g.2).val
  have hintertwine : M_K * F_neg = F_neg * Matrix.diagonal χ_val := by
    ext u χ
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    dsimp only [M_K, groupMatrix, Matrix.map_apply, F_neg, Matrix.of_apply, χ_val]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft u)
      (fun w => ((Int.castRingHom K) (v (u - w))) *
        (ω ^ (-(χ.1 * w.1)).val * ζ ^ (-(χ.2 * w.2)).val))
      (fun d => (ω ^ (-(χ.1 * u.1)).val * ζ ^ (-(χ.2 * u.2)).val) *
        ((v d : K) * ω ^ (χ.1 * d.1).val * ζ ^ (χ.2 * d.2).val))
      fun w => ?_
    simp only [Equiv.subLeft_apply, eq_intCast]
    have h1 : ω ^ (-(χ.1 * u.1)).val * ω ^ (χ.1 * (u - w).1).val = ω ^ (-(χ.1 * w.1)).val := by
      rw [← hω_add]; congr 2; change -(χ.1 * u.1) + χ.1 * (u.1 - w.1) = -(χ.1 * w.1); ring
    have h2 : ζ ^ (-(χ.2 * u.2)).val * ζ ^ (χ.2 * (u - w).2).val = ζ ^ (-(χ.2 * w.2)).val := by
      rw [← hζ_add]; congr 2; change -(χ.2 * u.2) + χ.2 * (u.2 - w.2) = -(χ.2 * w.2); ring
    calc
      (v (u - w) : K) * (ω ^ (-(χ.1 * w.1)).val * ζ ^ (-(χ.2 * w.2)).val)
        = (v (u - w) : K) *
            ((ω ^ (-(χ.1 * u.1)).val * ω ^ (χ.1 * (u - w).1).val) *
              (ζ ^ (-(χ.2 * u.2)).val * ζ ^ (χ.2 * (u - w).2).val)) := by rw [h1, h2]
      _ = (ω ^ (-(χ.1 * u.1)).val * ζ ^ (-(χ.2 * u.2)).val) *
            ((v (u - w) : K) * ω ^ (χ.1 * (u - w).1).val * ζ ^ (χ.2 * (u - w).2).val) := by ring
  rw [← hM_det]
  apply mul_right_cancel₀ hF_det_ne
  have hd := congrArg Matrix.det hintertwine
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hd
  simpa [mul_comm] using hd

/-! ## Mixed Pullback Ansatz and Exact Rank-2 Companion Reduction -/

/-- Mixed pullback perturbation `(1 - X) + π^*(F)` on `ZMod (p ^ t) × ZMod p` associated to a
rank-2 profile `F : ZMod p × ZMod p → ℤ`. -/
def mixedPullbackVec (p t : ℕ) [NeZero p] (F : ZMod p × ZMod p → ℤ) :
    ZMod (p ^ t) × ZMod p → ℤ :=
  fun u =>
    (if u.1 = 0 ∧ u.2 = 0 then 1 else 0) -
      (if u.1 = 1 ∧ u.2 = 0 then 1 else 0) +
      F ((u.1.val : ZMod p), u.2)

/-- Companion rank-2 vector `(1 - X) + p^{t - 1} F` on `ZMod p × ZMod p` capturing the `p^2`
characters of `ZMod (p ^ t) × ZMod p` of order dividing `p`. -/
def mixedCompanionRank2Vec (p t : ℕ) [NeZero p] (F : ZMod p × ZMod p → ℤ) :
    ZMod p × ZMod p → ℤ :=
  fun u =>
    (if u.1 = 0 ∧ u.2 = 0 then 1 else 0) -
      (if u.1 = 1 ∧ u.2 = 0 then 1 else 0) +
      (p : ℤ) ^ (t - 1) * F u

/-- Fiber decomposition `(u, a) ↦ p * u.val + a.val` of `ZMod (p ^ t)` when `t ≥ 1`. -/
private def zmodFiberEquiv (p : ℕ) [NeZero p] {t : ℕ} (ht : 1 ≤ t) :
    ZMod (p ^ (t - 1)) × ZMod p ≃ ZMod (p ^ t) where
  toFun ua := ((p * ua.1.val + ua.2.val : ℕ) : ZMod (p ^ t))
  invFun x := (((x.val / p : ℕ) : ZMod (p ^ (t - 1))), ((x.val % p : ℕ) : ZMod p))
  left_inv := by
    rintro ⟨u, a⟩
    have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hu_lt : u.val < p ^ (t - 1) := ZMod.val_lt u
    have ha_lt : a.val < p := ZMod.val_lt a
    have hsum_lt : p * u.val + a.val < p ^ t := by
      have hle : u.val + 1 ≤ p ^ (t - 1) := Nat.succ_le_of_lt hu_lt
      have hpow : p * p ^ (t - 1) = p ^ t := by
        rw [← pow_succ', Nat.sub_add_cancel ht]
      calc
        p * u.val + a.val < p * u.val + p := Nat.add_lt_add_left ha_lt _
        _ = p * (u.val + 1) := by ring
        _ ≤ p * p ^ (t - 1) := Nat.mul_le_mul_left p hle
        _ = p ^ t := hpow
    have hval := ZMod.val_natCast_of_lt hsum_lt
    have hdiv : (p * u.val + a.val) / p = u.val := by
      rw [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt ha_lt, add_zero]
    have hmod : (p * u.val + a.val) % p = a.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt]
    ext <;> dsimp only
    · rw [hval, hdiv, ZMod.natCast_zmod_val]
    · rw [hval, hmod, ZMod.natCast_zmod_val]
  right_inv x := by
    have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hx_lt : x.val < p ^ t := ZMod.val_lt x
    have hq_lt : x.val / p < p ^ (t - 1) := by
      rw [Nat.div_lt_iff_lt_mul hp_pos, mul_comm, ← pow_succ', Nat.sub_add_cancel ht]
      exact hx_lt
    have hr_lt : x.val % p < p := Nat.mod_lt x.val hp_pos
    dsimp only
    rw [ZMod.val_natCast_of_lt hq_lt, ZMod.val_natCast_of_lt hr_lt,
      Nat.div_add_mod, ZMod.natCast_zmod_val]

private theorem zmodFiberEquiv_val (p : ℕ) [NeZero p] {t : ℕ} (ht : 1 ≤ t)
    (u : ZMod (p ^ (t - 1))) (a : ZMod p) :
    (zmodFiberEquiv p ht (u, a)).val = p * u.val + a.val := by
  have hu_lt : u.val < p ^ (t - 1) := ZMod.val_lt u
  have ha_lt : a.val < p := ZMod.val_lt a
  have hsum_lt : p * u.val + a.val < p ^ t := by
    have hle : u.val + 1 ≤ p ^ (t - 1) := Nat.succ_le_of_lt hu_lt
    calc
      p * u.val + a.val < p * u.val + p := Nat.add_lt_add_left ha_lt _
      _ = p * (u.val + 1) := by ring
      _ ≤ p * p ^ (t - 1) := Nat.mul_le_mul_left p hle
      _ = p ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
  exact ZMod.val_natCast_of_lt hsum_lt

/-- Exact total sum of `mixedPullbackVec p t F`. -/
theorem sum_mixedPullbackVec {p t : ℕ} [NeZero p] (hp : 2 ≤ p) (ht : 1 ≤ t)
    (F : ZMod p × ZMod p → ℤ) :
    ∑ u : ZMod (p ^ t) × ZMod p, mixedPullbackVec p t F u =
      (p : ℤ) ^ (t - 1) * ∑ w : ZMod p × ZMod p, F w := by
  have h1_lt : 1 < p ^ t := by
    calc
      1 < 2 := by decide
      _ ≤ p ^ 1 := by simpa using hp
      _ ≤ p ^ t := Nat.pow_le_pow_right (by omega) ht
  have h01 : (0 : ZMod (p ^ t)) ≠ (1 : ZMod (p ^ t)) := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1_lt] at hv
    omega
  unfold mixedPullbackVec
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hd0 : (∑ u : ZMod (p ^ t) × ZMod p,
      if u.1 = 0 ∧ u.2 = 0 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single ((0, 0) : ZMod (p ^ t) × ZMod p)]
    · simp
    · rintro ⟨x, y⟩ _ hne
      have hnot : ¬ (x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
      simp [hnot]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hd1 : (∑ u : ZMod (p ^ t) × ZMod p,
      if u.1 = 1 ∧ u.2 = 0 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single ((1, 0) : ZMod (p ^ t) × ZMod p)]
    · simp
    · rintro ⟨x, y⟩ _ hne
      have hnot : ¬ (x = 1 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
      simp [hnot]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hd0, hd1, sub_self, zero_add, Fintype.sum_prod_type]
  have hfiber : ∀ x : ZMod (p ^ t),
      (∑ y : ZMod p, F ((x.val : ZMod p), y)) =
        ∑ y : ZMod p, F ((x.val : ZMod p), y) := fun _ => rfl
  rw [← Equiv.sum_comp (zmodFiberEquiv p ht)
    (fun x : ZMod (p ^ t) => ∑ y : ZMod p, F ((x.val : ZMod p), y)),
    Fintype.sum_prod_type]
  have hmod : ∀ (u : ZMod (p ^ (t - 1))) (a : ZMod p),
      (((zmodFiberEquiv p ht (u, a)).val : ℕ) : ZMod p) = a := by
    intro u a
    rw [zmodFiberEquiv_val p ht u a, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, zero_add, ZMod.natCast_zmod_val]
  simp_rw [hmod]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_pow,
    Fintype.sum_prod_type]

/-- Exact total sum of `mixedCompanionRank2Vec p t F`. -/
theorem sum_mixedCompanionRank2Vec {p t : ℕ} [NeZero p]
    (F : ZMod p × ZMod p → ℤ) :
    ∑ u : ZMod p × ZMod p, mixedCompanionRank2Vec p t F u =
      (p : ℤ) ^ (t - 1) * ∑ w : ZMod p × ZMod p, F w := by
  unfold mixedCompanionRank2Vec
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hd0 : (∑ u : ZMod p × ZMod p, if u.1 = 0 ∧ u.2 = 0 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single ((0, 0) : ZMod p × ZMod p)]
    · simp
    · rintro ⟨x, y⟩ _ hne
      have hnot : ¬ (x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
      simp [hnot]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hd1 : (∑ u : ZMod p × ZMod p, if u.1 = 1 ∧ u.2 = 0 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single ((1, 0) : ZMod p × ZMod p)]
    · simp
    · rintro ⟨x, y⟩ _ hne
      have hnot : ¬ (x = 1 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
      simp [hnot]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hd0, hd1, sub_self, zero_add]

/-- **Universal Mixed-Quotient Group Determinant Reduction Theorem**:
For every prime `p`, every `t ≥ 1`, and every `F : ZMod p × ZMod p → ℤ`,
`groupDet (mixedPullbackVec p t F) = p^{(t - 1) * p} * groupDet (mixedCompanionRank2Vec p t F)`. -/
theorem groupDet_mixedPullbackVec_eq {p : ℕ} [NeZero p] (hp : p.Prime)
    {t : ℕ} (ht : 1 ≤ t) (F : ZMod p × ZMod p → ℤ) :
    groupDet (mixedPullbackVec p t F) =
      (p : ℤ) ^ ((t - 1) * p) * groupDet (mixedCompanionRank2Vec p t F) := by
  classical
  have hpt_pos : 0 < p ^ t := pow_pos hp.pos t
  have hpt1_pos : 0 < p ^ (t - 1) := pow_pos hp.pos (t - 1)
  obtain ⟨ω, hω⟩ := exists_charZero_primitiveRoot_pos (p ^ t) hpt_pos
  let K := (Polynomial.cyclotomic (p ^ t) ℚ).SplittingField
  let ζ : K := ω ^ (p ^ (t - 1))
  have hpt_split : p ^ t = p ^ (t - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel ht]
  have hζ : IsPrimitiveRoot ζ p := by
    dsimp only [ζ]
    exact hω.pow hpt_pos hpt_split
  have hω_mod : ∀ n : ℕ, ω ^ (n % p ^ t) = ω ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n (p ^ t), pow_add, pow_mul, hω.pow_eq_one,
      one_pow, one_mul]
  have hζ_mod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ.pow_eq_one,
      one_pow, one_mul]
  let emb : ZMod p → ZMod (p ^ t) := fun c => ((p ^ (t - 1) * c.val : ℕ) : ZMod (p ^ t))
  have hemb_val : ∀ c : ZMod p, (emb c).val = p ^ (t - 1) * c.val := by
    intro c
    have hlt : p ^ (t - 1) * c.val < p ^ t := by
      rw [hpt_split]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) hpt1_pos
    exact ZMod.val_natCast_of_lt hlt
  have hemb_inj : Function.Injective emb := by
    intro c₁ c₂ h
    have hv := congrArg ZMod.val h
    rw [hemb_val, hemb_val] at hv
    exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hpt1_pos hv)
  let S_low : Finset (ZMod (p ^ t)) := Finset.univ.image emb
  have hmem_low : ∀ α : ZMod (p ^ t), α ∈ S_low ↔ p ^ (t - 1) ∣ α.val := by
    intro α
    simp only [S_low, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c.val, hemb_val c⟩
    · rintro ⟨q, hq⟩
      have hq_lt : q < p := by
        have hlt : p ^ (t - 1) * q < p ^ (t - 1) * p := by
          rw [← hq, ← hpt_split]
          exact ZMod.val_lt α
        exact (Nat.mul_lt_mul_left hpt1_pos).mp hlt
      refine ⟨(q : ZMod p), ?_⟩
      dsimp only [emb]
      rw [ZMod.val_natCast_of_lt hq_lt, ← hq, ZMod.natCast_zmod_val]
  let χ_pull : ZMod (p ^ t) × ZMod p → K := fun χ =>
    ∑ g : ZMod (p ^ t) × ZMod p,
      (mixedPullbackVec p t F g : K) * ω ^ (χ.1 * g.1).val * ζ ^ (χ.2 * g.2).val
  let χ_comp : ZMod p × ZMod p → K := fun χ =>
    ∑ g : ZMod p × ZMod p,
      (mixedCompanionRank2Vec p t F g : K) * ζ ^ (χ.1 * g.1).val * ζ ^ (χ.2 * g.2).val
  have hχ_eval : ∀ (α : ZMod (p ^ t)) (β : ZMod p),
      χ_pull (α, β) =
        (1 - ω ^ α.val) +
          (∑ u : ZMod (p ^ (t - 1)), (ω ^ (p * α.val)) ^ u.val) *
            (∑ a : ZMod p, ∑ y : ZMod p,
              (F (a, y) : K) * ω ^ (α.val * a.val) * ζ ^ (β * y).val) := by
    intro α β
    dsimp only [χ_pull, mixedPullbackVec]
    simp_rw [Int.cast_add, Int.cast_sub, add_mul, sub_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hd0 : (∑ g : ZMod (p ^ t) × ZMod p,
        ((if g.1 = 0 ∧ g.2 = 0 then (1 : ℤ) else 0 : ℤ) : K) *
          ω ^ (α * g.1).val * ζ ^ (β * g.2).val) = 1 := by
      rw [Finset.sum_eq_single ((0, 0) : ZMod (p ^ t) × ZMod p)]
      · simp
      · rintro ⟨x, y⟩ _ hne
        have hnot : ¬ (x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
        simp [hnot]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hd1 : (∑ g : ZMod (p ^ t) × ZMod p,
        ((if g.1 = 1 ∧ g.2 = 0 then (1 : ℤ) else 0 : ℤ) : K) *
          ω ^ (α * g.1).val * ζ ^ (β * g.2).val) = ω ^ α.val := by
      rw [Finset.sum_eq_single ((1, 0) : ZMod (p ^ t) × ZMod p)]
      · simp
      · rintro ⟨x, y⟩ _ hne
        have hnot : ¬ (x = 1 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
        simp [hnot]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hd0, hd1]
    congr 1
    rw [Fintype.sum_prod_type,
      ← Equiv.sum_comp (zmodFiberEquiv p ht)
        (fun x : ZMod (p ^ t) =>
          ∑ y : ZMod p, (F ((x.val : ZMod p), y) : K) *
            ω ^ (α * x).val * ζ ^ (β * y).val),
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmod_a : (((zmodFiberEquiv p ht (u, a)).val : ℕ) : ZMod p) = a := by
      rw [zmodFiberEquiv_val p ht u a, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, zero_add, ZMod.natCast_zmod_val]
    have hexp_ω : ω ^ (α * zmodFiberEquiv p ht (u, a)).val =
        (ω ^ (p * α.val)) ^ u.val * ω ^ (α.val * a.val) := by
      rw [ZMod.val_mul, hω_mod, zmodFiberEquiv_val p ht u a,
        show α.val * (p * u.val + a.val) = (p * α.val) * u.val + α.val * a.val by ring,
        pow_add, pow_mul]
    rw [hmod_a, hexp_ω]
    ring
  have hχ_low : ∀ (c β : ZMod p), χ_pull (emb c, β) = χ_comp (c, β) := by
    intro c β
    rw [hχ_eval (emb c) β]
    have hω_emb1 : ω ^ (emb c).val = ζ ^ c.val := by
      rw [hemb_val c, pow_mul]
    have hω_p : ω ^ (p * (emb c).val) = 1 := by
      rw [hemb_val c,
        show p * (p ^ (t - 1) * c.val) = p ^ t * c.val by
          rw [hpt_split]; ring,
        pow_mul, hω.pow_eq_one, one_pow]
    have hsum_u : (∑ u : ZMod (p ^ (t - 1)), (ω ^ (p * (emb c).val)) ^ u.val) =
        ((p : K) ^ (t - 1)) := by
      simp [hω_p, ZMod.card]
    have hω_ca : ∀ a : ZMod p, ω ^ ((emb c).val * a.val) = ζ ^ (c * a).val := by
      intro a
      rw [hemb_val c, show p ^ (t - 1) * c.val * a.val = p ^ (t - 1) * (c.val * a.val) by ring,
        pow_mul, ← hζ_mod (c.val * a.val), ← ZMod.val_mul]
    rw [hω_emb1, hsum_u]
    dsimp only [χ_comp, mixedCompanionRank2Vec]
    simp_rw [Int.cast_add, Int.cast_sub, add_mul, sub_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc0 : (∑ g : ZMod p × ZMod p,
        ((if g.1 = 0 ∧ g.2 = 0 then (1 : ℤ) else 0 : ℤ) : K) *
          ζ ^ (c * g.1).val * ζ ^ (β * g.2).val) = 1 := by
      rw [Finset.sum_eq_single ((0, 0) : ZMod p × ZMod p)]
      · simp
      · rintro ⟨x, y⟩ _ hne
        have hnot : ¬ (x = 0 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
        simp [hnot]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hc1 : (∑ g : ZMod p × ZMod p,
        ((if g.1 = 1 ∧ g.2 = 0 then (1 : ℤ) else 0 : ℤ) : K) *
          ζ ^ (c * g.1).val * ζ ^ (β * g.2).val) = ζ ^ c.val := by
      rw [Finset.sum_eq_single ((1, 0) : ZMod p × ZMod p)]
      · simp
      · rintro ⟨x, y⟩ _ hne
        have hnot : ¬ (x = 1 ∧ y = 0) := fun ⟨hx, hy⟩ => hne (Prod.ext hx hy)
        simp [hnot]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hc0, hc1]
    congr 1
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hω_ca a, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ac_rfl
  have hχ_high : ∀ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low, ∀ β : ZMod p,
      χ_pull (α, β) = 1 - ω ^ α.val := by
    intro α hα β
    have hnot_dvd : ¬ (p ^ (t - 1) ∣ α.val) := by
      rw [← hmem_low α]
      exact (Finset.mem_sdiff.mp hα).2
    rw [hχ_eval α β]
    let ξ : K := ω ^ (p * α.val)
    have hξ_ne : ξ - 1 ≠ 0 := by
      intro h0
      have h1 : ω ^ (p * α.val) = 1 := sub_eq_zero.mp h0
      have hdvd : p ^ t ∣ p * α.val := (hω.pow_eq_one_iff_dvd _).mp h1
      have hdvd' : p * p ^ (t - 1) ∣ p * α.val := by
        rwa [mul_comm, ← hpt_split]
      exact hnot_dvd ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd')
    have hξ_pow : ξ ^ (p ^ (t - 1)) = 1 := by
      have hmul_exp : ∀ n : ℕ, p * n * p ^ (t - 1) = p ^ t * n := fun n => by
        calc
          p * n * p ^ (t - 1) = (p ^ (t - 1) * p) * n := by ring
          _ = p ^ t * n := by rw [← hpt_split]
      dsimp only [ξ]
      rw [← pow_mul, hmul_exp α.val, pow_mul, hω.pow_eq_one, one_pow]
    have hsum_zero : (∑ u : ZMod (p ^ (t - 1)), ξ ^ u.val) = 0 := by
      have hbij : (∑ u : ZMod (p ^ (t - 1)), ξ ^ u.val) =
          ∑ j ∈ Finset.range (p ^ (t - 1)), ξ ^ j := by
        refine Finset.sum_bij (fun (u : ZMod (p ^ (t - 1))) _ => u.val) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_range.mpr (ZMod.val_lt u)
        · intro u₁ _ u₂ _ h; exact ZMod.val_injective _ h
        · intro j hj
          exact ⟨(j : ZMod (p ^ (t - 1))), Finset.mem_univ _,
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
        · intro _ _; rfl
      rw [hbij]
      apply mul_right_cancel₀ hξ_ne
      rw [geom_sum_mul, hξ_pow, sub_self, zero_mul]
    rw [hsum_zero, zero_mul, add_zero]
  have hprod_high_1d :
      (∏ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low, (1 - ω ^ α.val)) =
        (p : K) ^ (t - 1) := by
    have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    apply mul_left_cancel₀ hp_ne
    have hprod_ζ : (∏ c ∈ Finset.univ.erase (0 : ZMod p), (1 - ζ ^ c.val)) = (p : K) :=
      prod_one_sub_pow_primitiveRoot hp hζ
    have hprod_ω : (∏ α ∈ Finset.univ.erase (0 : ZMod (p ^ t)), (1 - ω ^ α.val)) =
        ((p ^ t : ℕ) : K) := by
      rw [← prod_one_sub_pow_isPrimitiveRoot hpt_pos hω]
      refine Finset.prod_bij (fun (α : ZMod (p ^ t)) _ => α.val) ?_ ?_ ?_ ?_
      · intro α hα
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (ZMod.val_lt α)⟩
        intro hv0; exact (Finset.mem_erase.mp hα).1 ((ZMod.val_eq_zero α).mp hv0)
      · intro α₁ _ α₂ _ h; exact ZMod.val_injective _ h
      · intro j hj
        have hj0 := (Finset.mem_erase.mp hj).1
        have hjlt := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        refine ⟨(j : ZMod (p ^ t)), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
          ZMod.val_natCast_of_lt hjlt⟩
        intro hz
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast_of_lt hjlt, ZMod.val_zero] at hv
        exact hj0 hv
      · intro _ _; rfl
    have hlow_erase :
        (∏ α ∈ S_low.erase 0, (1 - ω ^ α.val)) = (p : K) := by
      rw [← hprod_ζ]
      symm
      refine Finset.prod_bij (fun (c : ZMod p) _ => emb c) ?_ ?_ ?_ ?_
      · intro c hc
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem emb (Finset.mem_univ c)⟩
        intro he0
        have hc0 : emb 0 = 0 := by simp [emb]
        exact (Finset.mem_erase.mp hc).1 (hemb_inj (he0.trans hc0.symm))
      · intro c₁ _ c₂ _ h; exact hemb_inj h
      · intro α hα
        have hα0 := (Finset.mem_erase.mp hα).1
        rcases Finset.mem_image.mp (Finset.mem_erase.mp hα).2 with ⟨c, _, rfl⟩
        refine ⟨c, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ c⟩, rfl⟩
        intro hc0; subst hc0; exact hα0 (by simp [emb])
      · intro c _
        rw [hemb_val c, pow_mul]
    have h0_in_low : (0 : ZMod (p ^ t)) ∈ S_low := by
      rw [hmem_low]
      simp
    have hdisj : Disjoint (S_low.erase 0) ((Finset.univ : Finset (ZMod (p ^ t))) \ S_low) := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_of_mem_erase h1)
    have hunion : (S_low.erase 0) ∪ ((Finset.univ : Finset (ZMod (p ^ t))) \ S_low) =
        Finset.univ.erase (0 : ZMod (p ^ t)) := by
      ext α
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      by_cases hα : α ∈ S_low
      · simp [hα]
      · have hne0 : α ≠ 0 := fun h0 => hα (h0 ▸ h0_in_low)
        simp [hα, hne0]
    have hcast_pt : ((p ^ t : ℕ) : K) = (p : K) * (p : K) ^ (t - 1) := by
      have h1 : p ^ t = p * p ^ (t - 1) := by rw [hpt_split, mul_comm]
      exact (congrArg (Nat.cast : ℕ → K) h1).trans (by rw [Nat.cast_mul, Nat.cast_pow])
    calc
      (p : K) * ∏ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low, (1 - ω ^ α.val)
        = (∏ α ∈ S_low.erase 0, (1 - ω ^ α.val)) *
            ∏ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low, (1 - ω ^ α.val) := by
            rw [hlow_erase]
      _ = ∏ α ∈ Finset.univ.erase (0 : ZMod (p ^ t)), (1 - ω ^ α.val) := by
            rw [← Finset.prod_union hdisj, hunion]
      _ = ((p ^ t : ℕ) : K) := hprod_ω
      _ = (p : K) * (p : K) ^ (t - 1) := hcast_pt
  have hcast_eq :
      ((groupDet (mixedPullbackVec p t F) : ℤ) : K) =
        (((p : ℤ) ^ ((t - 1) * p) * groupDet (mixedCompanionRank2Vec p t F) : ℤ) : K) := by
    rw [groupDet_prod_zmod_eq_prod_fourier hω hζ (mixedPullbackVec p t F)]
    change (∏ χ : ZMod (p ^ t) × ZMod p, χ_pull χ) = _
    rw [Fintype.prod_prod_type]
    have huniv_split : (Finset.univ : Finset (ZMod (p ^ t))) =
        S_low ∪ ((Finset.univ : Finset (ZMod (p ^ t))) \ S_low) := by
      ext α; simp
    have hdisj_low : Disjoint S_low ((Finset.univ : Finset (ZMod (p ^ t))) \ S_low) :=
      Finset.disjoint_sdiff
    conv_lhs =>
      rw [huniv_split, Finset.prod_union hdisj_low]
    have hpart_low :
        (∏ α ∈ S_low, ∏ β : ZMod p, χ_pull (α, β)) =
          ((groupDet (mixedCompanionRank2Vec p t F) : ℤ) : K) := by
      dsimp only [S_low]
      rw [Finset.prod_image (fun c₁ _ c₂ _ h => hemb_inj h)]
      simp_rw [hχ_low]
      rw [← Fintype.prod_prod_type]
      exact (groupDet_prod_zmod_eq_prod_fourier hζ hζ (mixedCompanionRank2Vec p t F)).symm
    have hpart_high :
        (∏ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low, ∏ β : ZMod p, χ_pull (α, β)) =
          (p : K) ^ ((t - 1) * p) := by
      have hinner : ∀ α ∈ (Finset.univ : Finset (ZMod (p ^ t))) \ S_low,
          (∏ β : ZMod p, χ_pull (α, β)) = (1 - ω ^ α.val) ^ p := by
        intro α hα
        rw [Finset.prod_congr rfl (fun β _ => hχ_high α hα β), Finset.prod_const,
          Finset.card_univ, ZMod.card]
      rw [Finset.prod_congr rfl hinner, Finset.prod_pow, hprod_high_1d, ← pow_mul]
    rw [hpart_low, hpart_high, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_comm]
  exact Int.cast_injective hcast_eq

end TruthMines.MixedAbelianGroupDeterminants
