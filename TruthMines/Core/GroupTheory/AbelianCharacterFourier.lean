module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Finite Abelian Group Fourier Diagonalization and Rank-1 Shift Determinant Identities

Reusable pure-kernel foundations for finite abelian group determinants and character-theoretic
Fourier diagonalization over arbitrary commutative rings, built directly on Mathlib's
`Matrix.circulant`:

* `circulant_row_sum`, `det_circulant_comp_addEquiv`: row sums and `AddEquiv` determinant
  invariance for group circulant matrices `(Matrix.circulant v)_{g, h} = v (g - h)` on any finite
  `AddGroup G` over any `CommRing R`,
* `mul_det_add_const_of_row_sum` & `det_add_const_of_row_sum_eq_card`: universal rank-1
  constant-shift determinant identity `s * det(M + c • J) = (s + |G| * c) * det M` for any matrix
  with constant row sum `s`,
* `exists_charZero_primitiveRoot_pos`, `prod_one_sub_pow_isPrimitiveRoot`,
  `sum_zmod_pow_isPrimitiveRoot`: general `N > 0` cyclotomic primitive-root existence, norm
  product `∏_{j=1}^{N-1} (1 - ω^j) = N`, and 1D character orthogonality,
* `OrthogonalCharacterPairing G R`: abstract orthogonal character pairing closed under cyclic
  primitive roots (`ofZModPrimitiveRoot`) and binary products (`prod`), yielding the
  **fraction-free Dedekind–Frobenius determinant formulas** `det_circulant_eq_prod_fourier`
  (over domains) and `det_circulant_eq_of_retraction` (over arbitrary commutative rings with
  an integer retraction).
-/

@[expose] public section

namespace TruthMines.Core.GroupTheory

open scoped BigOperators
open Finset Matrix Polynomial

/-! ## Group Circulant Matrices (`Matrix.circulant`) and `AddEquiv` Determinant Invariance -/

theorem circulant_row_sum {G R : Type*} [AddGroup G] [Fintype G] [AddCommMonoid R]
    (v : G → R) (g : G) :
    ∑ h : G, Matrix.circulant v g h = ∑ x : G, v x :=
  Fintype.sum_equiv (Equiv.subLeft g) (fun h => v (g - h)) v (fun _ => rfl)

private theorem circulant_reindex_addEquiv {G H R : Type*} [AddGroup G] [AddGroup H]
    (e : G ≃+ H) (v : H → R) :
    Matrix.circulant (v ∘ e) = Matrix.reindex e.toEquiv.symm e.toEquiv.symm (Matrix.circulant v) := by
  ext g h
  simp [Matrix.circulant_apply, Function.comp_apply, map_sub]

theorem det_circulant_comp_addEquiv {G H R : Type*}
    [AddGroup G] [Fintype G] [DecidableEq G]
    [AddGroup H] [Fintype H] [DecidableEq H] [CommRing R]
    (e : G ≃+ H) (v : H → R) :
    (Matrix.circulant (v ∘ e)).det = (Matrix.circulant v).det := by
  rw [circulant_reindex_addEquiv, Matrix.det_reindex_self]

/-! ## Rank-1 Constant-Shift Determinant Identity for Constant-Row-Sum Matrices -/

section ConstantRowSumShift

private def zeroComplEquiv (G : Type*) [Zero G] [DecidableEq G] :
    Unit ⊕ {g : G // g ≠ 0} ≃ G where
  toFun
    | Sum.inl () => 0
    | Sum.inr g => g.1
  invFun g := if h : g = 0 then Sum.inl () else Sum.inr ⟨g, h⟩
  left_inv
    | Sum.inl () => by simp
    | Sum.inr ⟨g, hg⟩ => by simp [hg]
  right_inv g := by by_cases h : g = 0 <;> simp [h]

/-- Adding a uniform constant `c` to every entry of a `|G| × |G|` matrix `M` with constant row
sum `s` scales its determinant according to `s * det(M + c • J) = (s + |G| * c) * det M`. -/
theorem mul_det_add_const_of_row_sum {G R : Type*} [Zero G] [Fintype G] [DecidableEq G]
    [CommRing R] (M : Matrix G G R) (s c : R)
    (hrow : ∀ g : G, ∑ h : G, M g h = s) :
    s * (Matrix.of (fun g h : G => M g h + c)).det =
      (s + (Fintype.card G : R) * c) * M.det := by
  let e := zeroComplEquiv G
  let P : Matrix G G R := Matrix.of fun g h =>
    if h = 0 then 1 else if g = h then 1 else 0
  let Q : Matrix G G R := Matrix.of fun g x =>
    if g = 0 then (if x = 0 then 1 else 0)
    else (if x = g then 1 else if x = 0 then -1 else 0)
  have hP_det : P.det = 1 := by
    rw [← Matrix.det_reindex_self e.symm P]
    have hblk : Matrix.reindex e.symm e.symm P =
        Matrix.fromBlocks (1 : Matrix Unit Unit R) (0 : Matrix Unit {g : G // g ≠ 0} R)
          (Matrix.of fun (_ : {g : G // g ≠ 0}) (_ : Unit) => (1 : R))
          (1 : Matrix {g : G // g ≠ 0} {g : G // g ≠ 0} R) := by
      ext i j
      cases i with
      | inl u =>
        cases u; cases j with
        | inl v => cases v; simp [P, e, zeroComplEquiv]
        | inr h =>
          have h0h : (0 : G) ≠ h.1 := Ne.symm h.2
          simp [P, e, zeroComplEquiv, h.2, h0h]
      | inr g =>
        cases j with
        | inl v => cases v; simp [P, e, zeroComplEquiv]
        | inr h =>
          by_cases hgh : g.1 = h.1
          · have hsub : g = h := Subtype.ext hgh
            subst hsub; simp [P, e, zeroComplEquiv, g.2]
          · have hsub : g ≠ h := fun heq => hgh (congrArg Subtype.val heq)
            simp [P, e, zeroComplEquiv, h.2, hgh, Matrix.one_apply_ne hsub]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hQ_det : Q.det = 1 := by
    rw [← Matrix.det_reindex_self e.symm Q]
    have hblk : Matrix.reindex e.symm e.symm Q =
        Matrix.fromBlocks (1 : Matrix Unit Unit R) (0 : Matrix Unit {g : G // g ≠ 0} R)
          (Matrix.of fun (_ : {g : G // g ≠ 0}) (_ : Unit) => (-1 : R))
          (1 : Matrix {g : G // g ≠ 0} {g : G // g ≠ 0} R) := by
      ext i j
      cases i with
      | inl u =>
        cases u; cases j with
        | inl v => cases v; simp [Q, e, zeroComplEquiv]
        | inr h => simp [Q, e, zeroComplEquiv, h.2]
      | inr g =>
        cases j with
        | inl v =>
          cases v
          have h0g : (0 : G) ≠ g.1 := Ne.symm g.2
          simp [Q, e, zeroComplEquiv, g.2, h0g]
        | inr h =>
          by_cases hgh : g.1 = h.1
          · have hsub : g = h := Subtype.ext hgh
            subst hsub; simp [Q, e, zeroComplEquiv, g.2]
          · have hsub : g ≠ h := fun heq => hgh (congrArg Subtype.val heq)
            have hhg : h.1 ≠ g.1 := Ne.symm hgh
            simp [Q, e, zeroComplEquiv, g.2, h.2, hhg, Matrix.one_apply_ne hsub]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let Ac : R → Matrix G G R := fun b => Matrix.of fun g h => M g h + b
  have hAc_row : ∀ (b : R) (g : G), ∑ h : G, Ac b g h = s + (Fintype.card G : R) * b := by
    intro b g
    simp [Ac, Finset.sum_add_distrib, hrow g]
  have hAcP : ∀ (b : R) (g h : G),
      (Ac b * P) g h = if h = 0 then s + (Fintype.card G : R) * b else M g h + b := by
    intro b g h
    rw [Matrix.mul_apply]
    by_cases hh : h = 0
    · subst hh
      simp [P, hAc_row b g]
    · simp only [hh, ↓reduceIte, P, Matrix.of_apply]
      rw [Finset.sum_eq_single h]
      · simp [Ac]
      · intro x _ hxh; simp [hxh]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ h))
  have hQAcP : ∀ (b : R) (g h : G),
      (Q * (Ac b * P)) g h =
        if g = 0 then (if h = 0 then s + (Fintype.card G : R) * b else M 0 h + b)
        else (if h = 0 then 0 else M g h - M 0 h) := by
    intro b g h
    rw [Matrix.mul_apply]
    by_cases hg : g = 0
    · subst hg
      rw [Finset.sum_eq_single 0]
      · simp [Q, hAcP b 0 h]
      · intro x _ hx0; simp [Q, hx0]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
    · simp only [hg, ↓reduceIte]
      have hsp1 := Finset.add_sum_erase (Finset.univ : Finset G)
        (fun x => Q g x * (Ac b * P) x h) (Finset.mem_univ (0 : G))
      have hsp2 := Finset.add_sum_erase ((Finset.univ : Finset G).erase 0)
        (fun x => Q g x * (Ac b * P) x h) (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)
      have hsplit : ∑ x : G, Q g x * (Ac b * P) x h =
          Q g 0 * (Ac b * P) 0 h + Q g g * (Ac b * P) g h +
            ∑ x ∈ (Finset.univ.erase 0).erase g, Q g x * (Ac b * P) x h := by
        rw [← hsp1, ← hsp2, add_assoc]
      rw [hsplit]
      have hrest : ∑ x ∈ (Finset.univ.erase 0).erase g, Q g x * (Ac b * P) x h = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxg : x ≠ g := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [Q, hg, hxg, hx0]
      rw [hrest, add_zero]
      have hQ0 : Q g 0 = -1 := by
        have h0g : (0 : G) ≠ g := Ne.symm hg
        simp [Q, hg, h0g]
      have hQg : Q g g = 1 := by simp [Q, hg]
      rw [hQ0, hQg, hAcP b 0 h, hAcP b g h]
      by_cases hh : h = 0
      · simp [hh]
      · simp [hh]; ring
  let Dsub : Matrix {g : G // g ≠ 0} {g : G // g ≠ 0} R :=
    Matrix.of fun g h => M g.1 h.1 - M 0 h.1
  have hdet_formula : ∀ b : R, (Ac b).det = (s + (Fintype.card G : R) * b) * Dsub.det := by
    intro b
    have hmul : (Q * (Ac b * P)).det = (Ac b).det := by
      rw [Matrix.det_mul, Matrix.det_mul, hQ_det, hP_det, one_mul, mul_one]
    rw [← hmul, ← Matrix.det_reindex_self e.symm (Q * (Ac b * P))]
    have hblk : Matrix.reindex e.symm e.symm (Q * (Ac b * P)) =
        Matrix.fromBlocks
          (Matrix.of fun (_ _ : Unit) => s + (Fintype.card G : R) * b)
          (Matrix.of fun (_ : Unit) (h : {g : G // g ≠ 0}) => M 0 h.1 + b)
          (0 : Matrix {g : G // g ≠ 0} Unit R)
          Dsub := by
      ext i j
      cases i with
      | inl u =>
        cases u; cases j with
        | inl v => cases v; simp [e, zeroComplEquiv, hQAcP b 0 0]
        | inr h => simp [e, zeroComplEquiv, hQAcP b 0 h.1, h.2]
      | inr g =>
        cases j with
        | inl v => cases v; simp [e, zeroComplEquiv, hQAcP b g.1 0, g.2]
        | inr h => simp [e, zeroComplEquiv, Dsub, hQAcP b g.1 h.1, g.2, h.2]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]
    rfl
  have h0 : Ac 0 = M := by ext g h; simp [Ac]
  have hdet_M : M.det = s * Dsub.det := by
    have h := hdet_formula 0
    rw [h0, mul_zero, add_zero] at h
    exact h
  rw [show (Matrix.of fun g h : G => M g h + c) = Ac c from rfl, hdet_formula c, hdet_M]
  ring

/-- When every row of `M : Matrix G G K` over an integral domain of characteristic zero sums to
`|G|`, shifting every entry by `c` scales the determinant by `1 + c`. -/
theorem det_add_const_of_row_sum_eq_card {G K : Type*} [Zero G] [Fintype G] [DecidableEq G]
    [CommRing K] [IsDomain K] [CharZero K] (M : Matrix G G K) (c : K)
    (hrow : ∀ g : G, ∑ h : G, M g h = (Fintype.card G : K)) :
    (Matrix.of (fun g h : G => M g h + c)).det = (1 + c) * M.det := by
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard_ne : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  apply mul_left_cancel₀ hcard_ne
  have h := mul_det_add_const_of_row_sum M (Fintype.card G : K) c hrow
  calc
    (Fintype.card G : K) * (Matrix.of (fun g h : G => M g h + c)).det
      = ((Fintype.card G : K) + (Fintype.card G : K) * c) * M.det := h
    _ = (Fintype.card G : K) * ((1 + c) * M.det) := by ring

end ConstantRowSumShift

/-! ## General Cyclotomic Primitive-Root Identities (`N > 0`) -/

/-- Existence of a characteristic-zero field extension of `ℚ` containing a primitive `N`-th root
of unity for any `N > 0`. -/
theorem exists_charZero_primitiveRoot_pos (N : ℕ) (hN : 0 < N) :
    ∃ ω : (Polynomial.cyclotomic N ℚ).SplittingField, IsPrimitiveRoot ω N := by
  have : NeZero N := ⟨hN.ne'⟩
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

/-! ## General `OrthogonalCharacterPairing` and Dedekind–Frobenius Diagonalization -/

/-- A bicharacter orthogonal pairing `χ : G → G → R` on a finite additive abelian group `G`
with values in a commutative ring `R`, closed under binary products. -/
structure OrthogonalCharacterPairing (G R : Type*)
    [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing R] where
  chi : G → G → R
  chi_zero_left : ∀ ψ : G, chi 0 ψ = 1
  chi_zero_right : ∀ g : G, chi g 0 = 1
  chi_add_left : ∀ g₁ g₂ ψ : G, chi (g₁ + g₂) ψ = chi g₁ ψ * chi g₂ ψ
  chi_add_right : ∀ g ψ₁ ψ₂ : G, chi g (ψ₁ + ψ₂) = chi g ψ₁ * chi g ψ₂
  orth : ∀ δ : G, (∑ g : G, chi g δ) = if δ = 0 then (Fintype.card G : R) else 0

namespace OrthogonalCharacterPairing

section Basic

variable {G R : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [CommRing R]
variable (P : OrthogonalCharacterPairing G R)

private theorem chi_neg_mul_chi_left (g ψ : G) : P.chi (-g) ψ * P.chi g ψ = 1 := by
  rw [← P.chi_add_left, neg_add_cancel, P.chi_zero_left]

private theorem chi_mul_chi_neg_right (g ψ : G) : P.chi g ψ * P.chi g (-ψ) = 1 := by
  rw [← P.chi_add_right, add_neg_cancel, P.chi_zero_right]

private theorem chi_neg_eq_chi_neg (g ψ : G) : P.chi (-g) ψ = P.chi g (-ψ) := by
  calc
    P.chi (-g) ψ = P.chi (-g) ψ * (P.chi g ψ * P.chi g (-ψ)) := by
      rw [P.chi_mul_chi_neg_right, mul_one]
    _ = (P.chi (-g) ψ * P.chi g ψ) * P.chi g (-ψ) := by ring
    _ = P.chi g (-ψ) := by rw [P.chi_neg_mul_chi_left, one_mul]

private theorem chi_sub_left (g₁ g₂ ψ : G) : P.chi (g₁ - g₂) ψ = P.chi g₁ ψ * P.chi (-g₂) ψ := by
  rw [sub_eq_add_neg, P.chi_add_left]

private theorem chi_sub_right (g ψ₁ ψ₂ : G) : P.chi g (ψ₁ - ψ₂) = P.chi g ψ₁ * P.chi g (-ψ₂) := by
  rw [sub_eq_add_neg, P.chi_add_right]

private theorem orth_sub_right (ψ χ : G) :
    (∑ g : G, P.chi (-g) ψ * P.chi g χ) = if ψ = χ then (Fintype.card G : R) else 0 := by
  have hstep : ∀ g : G, P.chi (-g) ψ * P.chi g χ = P.chi g (χ - ψ) := by
    intro g
    rw [P.chi_neg_eq_chi_neg, P.chi_sub_right, mul_comm]
  simp_rw [hstep, P.orth (χ - ψ)]
  by_cases h : ψ = χ
  · subst h; simp
  · have hne : χ - ψ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hne]

/-- The Fourier evaluation `v̂(ψ) = ∑ g : G, v g * P.chi g ψ`. -/
def fourierEval (v : G → R) (ψ : G) : R :=
  ∑ g : G, v g * P.chi g ψ

/-! ### Character Matrices and Fraction-Free Dedekind–Frobenius Diagonalization -/

private def charMatrix : Matrix G G R :=
  Matrix.of fun h ψ => P.chi h ψ

private def conjCharMatrix : Matrix G G R :=
  Matrix.of fun ψ g => P.chi (-g) ψ

private theorem conjCharMatrix_mul_charMatrix :
    P.conjCharMatrix * P.charMatrix = (Fintype.card G : R) • (1 : Matrix G G R) := by
  ext ψ χ
  simp only [Matrix.mul_apply, conjCharMatrix, charMatrix, Matrix.of_apply, P.orth_sub_right ψ χ]
  by_cases h : ψ = χ
  · subst h; simp
  · simp [h]

private theorem circulant_mul_charMatrix (v : G → R) :
    Matrix.circulant v * P.charMatrix =
      P.charMatrix * Matrix.diagonal (fun ψ => P.fourierEval v (-ψ)) := by
  ext g ψ
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.circulant_apply, charMatrix, Matrix.of_apply]
  have hsum : (∑ h : G, v (g - h) * P.chi h ψ) =
      ∑ u : G, v u * P.chi (g - u) ψ := by
    refine Fintype.sum_equiv (Equiv.subLeft g)
      (fun h => v (g - h) * P.chi h ψ) (fun u => v u * P.chi (g - u) ψ) ?_
    intro h
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [hsum]
  have hfactor : ∀ u : G, v u * P.chi (g - u) ψ =
      P.chi g ψ * (v u * P.chi u (-ψ)) := by
    intro u
    rw [P.chi_sub_left, P.chi_neg_eq_chi_neg]
    ring
  simp_rw [hfactor, ← Finset.mul_sum]
  rfl

private theorem conjCharMatrix_mul_circulant_mul_charMatrix (v : G → R) :
    P.conjCharMatrix * Matrix.circulant v * P.charMatrix =
      Matrix.diagonal (fun ψ => (Fintype.card G : R) * P.fourierEval v (-ψ)) := by
  calc
    P.conjCharMatrix * Matrix.circulant v * P.charMatrix
        = P.conjCharMatrix * (Matrix.circulant v * P.charMatrix) := Matrix.mul_assoc _ _ _
    _ = P.conjCharMatrix * (P.charMatrix * Matrix.diagonal (fun ψ => P.fourierEval v (-ψ))) := by
        rw [P.circulant_mul_charMatrix]
    _ = (P.conjCharMatrix * P.charMatrix) * Matrix.diagonal (fun ψ => P.fourierEval v (-ψ)) :=
        (Matrix.mul_assoc _ _ _).symm
    _ = ((Fintype.card G : R) • (1 : Matrix G G R)) *
          Matrix.diagonal (fun ψ => P.fourierEval v (-ψ)) := by
        rw [P.conjCharMatrix_mul_charMatrix]
    _ = Matrix.diagonal (fun ψ => (Fintype.card G : R) * P.fourierEval v (-ψ)) := by
        ext ψ χ
        rw [Matrix.mul_diagonal]
        by_cases h : ψ = χ
        · subst h; simp
        · simp [h, Matrix.diagonal]

private theorem pow_card_mul_det_circulant (v : G → R) :
    (Fintype.card G : R) ^ Fintype.card G * (Matrix.circulant v).det =
      (Fintype.card G : R) ^ Fintype.card G * ∏ ψ : G, P.fourierEval v ψ := by
  have hFull := congrArg Matrix.det (P.conjCharMatrix_mul_circulant_mul_charMatrix v)
  have hdet_lhs :
      (P.conjCharMatrix * Matrix.circulant v * P.charMatrix).det =
        (Fintype.card G : R) ^ Fintype.card G * (Matrix.circulant v).det := by
    calc
      (P.conjCharMatrix * Matrix.circulant v * P.charMatrix).det
          = P.conjCharMatrix.det * (Matrix.circulant v).det * P.charMatrix.det := by
            rw [Matrix.det_mul, Matrix.det_mul]
      _ = (P.conjCharMatrix.det * P.charMatrix.det) * (Matrix.circulant v).det := by ring
      _ = (P.conjCharMatrix * P.charMatrix).det * (Matrix.circulant v).det := by
            rw [Matrix.det_mul]
      _ = ((Fintype.card G : R) • (1 : Matrix G G R)).det * (Matrix.circulant v).det := by
            rw [P.conjCharMatrix_mul_charMatrix]
      _ = (Fintype.card G : R) ^ Fintype.card G * (Matrix.circulant v).det := by
            rw [Matrix.det_smul, Fintype.card_eq_nat_card]
            simp
  have hdet_rhs :
      (Matrix.diagonal (fun ψ => (Fintype.card G : R) * P.fourierEval v (-ψ))).det =
        (Fintype.card G : R) ^ Fintype.card G * ∏ ψ : G, P.fourierEval v ψ := by
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    exact Equiv.prod_comp (Equiv.neg G) (fun ψ => P.fourierEval v ψ)
  rw [← hdet_lhs, hFull, hdet_rhs]

/-- Dedekind–Frobenius determinant formula for `Matrix.circulant v` over a domain `R` where
`(|G| : R) ≠ 0`. -/
theorem det_circulant_eq_prod_fourier [NoZeroDivisors R]
    (hcard : (Fintype.card G : R) ≠ 0) (v : G → R) :
    (Matrix.circulant v).det = ∏ ψ : G, P.fourierEval v ψ := by
  have hpow : (Fintype.card G : R) ^ Fintype.card G ≠ 0 := pow_ne_zero _ hcard
  exact mul_left_cancel₀ hpow (P.pow_card_mul_det_circulant v)

/-- Integer-retraction Dedekind–Frobenius determinant formula for `Matrix.circulant v` over
commutative rings `R` equipped with an additive retraction `π : R →+ ℤ` satisfying
`π (|G|^{|G|} * x) = |G|^{|G|} * π x` and `π (d : R) = d` (recovering integer group determinants
when `R` has zero divisors). -/
theorem det_circulant_eq_of_retraction
    (π : R →+ ℤ)
    (hπ_int : ∀ z : ℤ, π (z : R) = z)
    (hπ_pow_mul : ∀ x : R,
      π ((Fintype.card G : R) ^ Fintype.card G * x) =
        (Fintype.card G : ℤ) ^ Fintype.card G * π x)
    (v : G → ℤ) :
    (Matrix.circulant v).det =
      π (∏ ψ : G, P.fourierEval (fun g => (v g : R)) ψ) := by
  have hmap : ((Matrix.circulant v).det : R) =
      (Matrix.circulant (fun g => (v g : R))).det := by
    change (Int.castRingHom R) (Matrix.circulant v).det = _
    rw [RingHom.map_det]
    rfl
  have heq := P.pow_card_mul_det_circulant (fun g => (v g : R))
  rw [← hmap] at heq
  have hretract := congrArg π heq
  rw [hπ_pow_mul, hπ_pow_mul, hπ_int] at hretract
  have hcard_ne : (Fintype.card G : ℤ) ^ Fintype.card G ≠ 0 := by
    cases Fintype.card G with
    | zero => simp
    | succ k => positivity
  exact mul_left_cancel₀ hcard_ne hretract

end Basic

/-! ### Constructors: `ZMod N` and Binary Products -/

/-- Orthogonal character pairing on `ZMod N` from any primitive `N`-th root of unity `ω`
in a field `K`. -/
def ofZModPrimitiveRoot {K : Type*} [Field K] {N : ℕ} [NeZero N]
    {ω : K} (hω : IsPrimitiveRoot ω N) :
    OrthogonalCharacterPairing (ZMod N) K where
  chi x y := ω ^ (x * y).val
  chi_zero_left y := by simp
  chi_zero_right x := by simp
  chi_add_left x₁ x₂ y := by
    have hpow : ∀ n : ℕ, ω ^ (n % N) = ω ^ n := by
      intro n
      conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
    rw [add_mul, ZMod.val_add, hpow, pow_add]
  chi_add_right x y₁ y₂ := by
    have hpow : ∀ n : ℕ, ω ^ (n % N) = ω ^ n := by
      intro n
      conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
    rw [mul_add, ZMod.val_add, hpow, pow_add]
  orth δ := by
    have hsum : (∑ x : ZMod N, ω ^ (x * δ).val) = ∑ x : ZMod N, ω ^ (δ * x).val := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm]
    rw [hsum, sum_zmod_pow_isPrimitiveRoot hω δ, ZMod.card]

/-- Binary product of orthogonal character pairings on `G₁ × G₂`. -/
def prod {G₁ G₂ R : Type*}
    [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    [CommRing R]
    (P₁ : OrthogonalCharacterPairing G₁ R)
    (P₂ : OrthogonalCharacterPairing G₂ R) :
    OrthogonalCharacterPairing (G₁ × G₂) R where
  chi g ψ := P₁.chi g.1 ψ.1 * P₂.chi g.2 ψ.2
  chi_zero_left ψ := by simp [P₁.chi_zero_left, P₂.chi_zero_left]
  chi_zero_right g := by simp [P₁.chi_zero_right, P₂.chi_zero_right]
  chi_add_left g₁ g₂ ψ := by
    simp only [Prod.fst_add, Prod.snd_add, P₁.chi_add_left, P₂.chi_add_left]
    ring
  chi_add_right g ψ₁ ψ₂ := by
    simp only [Prod.fst_add, Prod.snd_add, P₁.chi_add_right, P₂.chi_add_right]
    ring
  orth δ := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ g₁ : G₁, (∑ g₂ : G₂, P₁.chi g₁ δ.1 * P₂.chi g₂ δ.2) =
        P₁.chi g₁ δ.1 * (if δ.2 = 0 then (Fintype.card G₂ : R) else 0) := by
      intro g₁
      rw [← Finset.mul_sum, P₂.orth δ.2]
    simp_rw [h1, ← Finset.sum_mul, P₁.orth δ.1]
    by_cases h10 : δ.1 = 0 <;> by_cases h20 : δ.2 = 0 <;>
      simp [Prod.ext_iff, h10, h20, Fintype.card_prod, Nat.cast_mul]

end OrthogonalCharacterPairing

end TruthMines.Core.GroupTheory
