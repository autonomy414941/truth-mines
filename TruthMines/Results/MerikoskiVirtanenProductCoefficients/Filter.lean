module

public import TruthMines.Results.MerikoskiVirtanenProductCoefficients.Statement
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Root-of-Unity Spectator Filter and Arbitrary-Core Coefficient Extraction

Proves that appending two copies of every non-identity `m`-th root of unity isolates the single
`m`-th elementary coefficient `elemCoeff m Y` of an arbitrary (not necessarily normal)
`(m + 1) × (m + 1)` complex core perturbation `1 + t • Y`, up to the universal real constant
`-2 * (-1)^m`.
-/

@[expose] public section

namespace TruthMines.Results.MerikoskiVirtanenProductCoefficients

open Matrix Polynomial

/-- For any diagonal matrix of order at least `m`, `elemCoeff m (diagonal x)` agrees with the
literal `m`-th elementary symmetric polynomial `esymm m x`. -/
theorem elemCoeff_diagonal_eq_esymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : m ≤ Fintype.card ι) (x : ι → ℂ) :
    elemCoeff m (Matrix.diagonal x) = esymm m x := by
  unfold elemCoeff esymm
  have hneg : -Matrix.diagonal x = Matrix.diagonal (fun i => -x i) :=
    Matrix.diagonal_neg x
  have hpoly : (Matrix.diagonal (fun i => -x i)).charpoly =
      ∏ i ∈ (Finset.univ : Finset ι), (X + C (x i)) := by
    rw [Matrix.charpoly_diagonal]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [sub_neg_eq_add]
  rw [hneg, hpoly, Finset.prod_X_add_C_coeff Finset.univ x (Nat.sub_le (Fintype.card ι) m)]
  have hsub : (Finset.univ : Finset ι).card - (Fintype.card ι - m) = m := by
    rw [Finset.card_univ]
    omega
  rw [hsub]

/-- Reindexing a matrix by an equivalence preserves `elemCoeff m`. -/
theorem elemCoeff_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (m : ℕ) (M : Matrix ι ι ℂ) :
    elemCoeff m (Matrix.reindex e e M) = elemCoeff m M := by
  unfold elemCoeff
  have hneg : -Matrix.reindex e e M = Matrix.reindex e e (-M) := by
    ext i j
    rfl
  rw [hneg, Matrix.charpoly_reindex, Fintype.card_congr e]

/-- Reindexing a vector by an equivalence preserves `esymm m`. -/
theorem esymm_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (m : ℕ) (x : ι → ℂ) :
    esymm m (fun k => x (e k)) = esymm m x := by
  classical
  have hm_or : m ≤ Fintype.card κ ∨ Fintype.card κ < m := le_or_gt m (Fintype.card κ)
  rcases hm_or with hm | hm
  · have hm' : m ≤ Fintype.card ι := hm.trans_eq (Fintype.card_congr e)
    rw [← elemCoeff_diagonal_eq_esymm hm, ← elemCoeff_diagonal_eq_esymm hm']
    have hdiag : Matrix.diagonal (fun k => x (e k)) =
        Matrix.reindex e.symm e.symm (Matrix.diagonal x) := by
      ext i j
      simp [Matrix.diagonal]
    rw [hdiag, elemCoeff_reindex]
  · unfold esymm
    have h1 : ((Finset.univ : Finset κ).powersetCard m) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hm)
    have h2 : ((Finset.univ : Finset ι).powersetCard m) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa [← Fintype.card_congr e] using hm)
    simp [h1, h2]

/-- Shifting a matrix by the identity translates `(-M).charpoly` by `X + 1`. -/
theorem charpoly_neg_one_add {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (-(1 + M)).charpoly = (-M).charpoly.comp (X + C 1) := by
  let φ : ℂ[X] →+* ℂ[X] := eval₂RingHom C (X + C 1)
  have hcomp : (-M).charpoly.comp (X + C 1) = φ (-M).charpoly := rfl
  rw [hcomp, Matrix.charpoly, Matrix.charpoly, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    simp [φ, Matrix.charmatrix, Matrix.scalar, Matrix.diagonal]
    ring
  · simp [φ, Matrix.charmatrix, Matrix.scalar, Matrix.diagonal, hij]

private theorem coeff_comp_C_mul_X (P : ℂ[X]) (a : ℂ) (k : ℕ) :
    (P.comp (C a * X)).coeff k = P.coeff k * a ^ k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, coeff_add, coeff_add, hp, hq, add_mul]
  | monomial n c =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      C_mul_X_pow_eq_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp

/-- `elemCoeff m` is homogeneous of degree `m` for arbitrary (possibly non-normal) matrices. -/
theorem elemCoeff_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ Fintype.card ι) (t : ℂ) (M : Matrix ι ι ℂ) :
    elemCoeff m (t • M) = t ^ m * elemCoeff m M := by
  by_cases ht : t = 0
  · subst ht
    unfold elemCoeff
    have h0 : (-((0 : ℂ) • M)).charpoly = X ^ Fintype.card ι := by
      have hz : -((0 : ℂ) • M) = Matrix.diagonal (fun _ : ι => (0 : ℂ)) := by
        ext i j; simp [Matrix.diagonal]
      rw [hz, Matrix.charpoly_diagonal]
      simp
    rw [h0, zero_pow (by omega), zero_mul, coeff_X_pow, ite_eq_right (by omega)]
  · unfold elemCoeff
    let N := Fintype.card ι
    let φ : ℂ[X] →+* ℂ[X] := eval₂RingHom C (C t⁻¹ * X)
    have hmat : Matrix.charmatrix (-(t • M)) =
        (C t) • (Matrix.charmatrix (-M)).map φ := by
      refine Matrix.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply_eq, Matrix.map_apply, RingHom.mapMatrix_apply,
          Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, φ,
          coe_eval₂RingHom, eval₂_sub, eval₂_X, eval₂_C]
        rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ht, C_1, one_mul]
        simp [map_neg, map_mul]
      · simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply_ne _ hij, Matrix.map_apply, RingHom.mapMatrix_apply,
          Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, φ,
          zero_sub, coe_eval₂RingHom, eval₂_neg, eval₂_C]
        simp [map_neg, map_mul]
    have hdet : (-(t • M)).charpoly = C (t ^ N) * ((-M).charpoly.comp (C t⁻¹ * X)) := by
      rw [Matrix.charpoly, hmat, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simp [N, Matrix.charpoly, φ, Polynomial.comp]
    rw [show (-(t • M)).charpoly.coeff (N - m) =
        (C (t ^ N) * ((-M).charpoly.comp (C t⁻¹ * X))).coeff (N - m) by rw [hdet],
      coeff_C_mul, coeff_comp_C_mul_X]
    have hpow : t ^ N * (t⁻¹ ^ (N - m)) = t ^ m := by
      have hsplit : N = m + (N - m) := (Nat.add_sub_of_le hm).symm
      calc
        t ^ N * t⁻¹ ^ (N - m) = (t ^ m * t ^ (N - m)) * t⁻¹ ^ (N - m) := by
          rw [← pow_add, ← hsplit]
        _ = t ^ m * (t * t⁻¹) ^ (N - m) := by rw [mul_assoc, ← mul_pow]
        _ = t ^ m := by rw [mul_inv_cancel₀ ht, one_pow, mul_one]
    calc
      t ^ N * ((-M).charpoly.coeff (N - m) * t⁻¹ ^ (N - m))
          = (t ^ N * t⁻¹ ^ (N - m)) * (-M).charpoly.coeff (N - m) := by ring
      _ = t ^ m * (-M).charpoly.coeff (N - m) := by rw [hpow]

/-- Translating a monic core polynomial of degree `m + 1` and multiplying by two copies of a
degree-`(m - 1)` monic polynomial `Q` satisfying `(X + 1) Q = X^m - c` extracts `P.coeff 1 - 2c`. -/
theorem coefficient_filter (m : ℕ) (hm : 2 ≤ m) (P Q : ℂ[X]) (c : ℂ)
    (hP : P.Monic) (hPdeg : P.natDegree = m + 1)
    (hQ : Q.Monic) (hQdeg : Q.natDegree = m - 1)
    (hfac : (X + C 1) * Q = X ^ m - C c) :
    ((P.comp (X + C 1)) * Q ^ 2).coeff (2 * m - 1) = P.coeff 1 - 2 * c := by
  let L : ℂ[X] := X + C 1
  let H := P.divX.divX
  let G := H.comp L
  let d := 2 * m - 1
  have hL : L.Monic := monic_X_add_C _
  have hLdeg : L.natDegree = 1 := natDegree_X_add_C _
  have hHdeg : H.natDegree = m - 1 := by
    dsimp [H]
    rw [natDegree_divX_eq_natDegree_tsub_one, natDegree_divX_eq_natDegree_tsub_one, hPdeg]
    omega
  have hH : H.Monic := by
    change H.coeff H.natDegree = 1
    rw [hHdeg]
    simp only [H, coeff_divX]
    rw [show m - 1 + 1 + 1 = m + 1 by omega, ← hPdeg]
    exact hP.coeff_natDegree
  have hGdeg : G.natDegree = m - 1 := by
    change (H.comp L).natDegree = _
    rw [natDegree_comp, hLdeg, hHdeg, mul_one]
  have hG : G.Monic := hH.comp hL (by rw [hLdeg]; decide)
  have hGtop : G.coeff (m - 1) = 1 := hGdeg ▸ hG.coeff_natDegree
  have hGzero : G.coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by dsimp [d]; omega)
  have hQzero : (Q ^ 2).coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by
    rw [hQ.natDegree_pow, hQdeg]; dsimp [d]; omega)
  have hLQdeg : (L * Q ^ 2).natDegree = d := by
    rw [hL.natDegree_mul (hQ.pow 2), hLdeg, hQ.natDegree_pow, hQdeg]
    dsimp [d]; omega
  have hLQtop : (L * Q ^ 2).coeff d = 1 := hLQdeg ▸ (hL.mul (hQ.pow 2)).coeff_natDegree
  have quad : G * (X ^ m - C c) ^ 2 =
      G * X ^ (2 * m) - C (2 * c) * (G * X ^ m) + C (c ^ 2) * G := by
    rw [show 2 * m = m + m by omega, pow_add]
    simp only [map_mul, map_ofNat, map_pow]
    ring
  have hquad : (G * (X ^ m - C c) ^ 2).coeff d = -(2 * c) := by
    rw [quad]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_mul_X_pow']
    rw [ite_eq_right (show ¬ 2 * m ≤ d by dsimp [d]; omega),
      ite_eq_left (show m ≤ d by dsimp [d]; omega),
      show d - m = m - 1 by dsimp [d]; omega, hGtop, hGzero]
    ring
  have hx : H * X + C (P.coeff 1) = P.divX := by
    simpa only [H, coeff_divX, zero_add] using divX_mul_X_add P.divX
  have hsplit : P = (H * X + C (P.coeff 1)) * X + C (P.coeff 0) := by
    rw [hx, divX_mul_X_add]
  have heq : P.comp L * Q ^ 2 =
      G * (X ^ m - C c) ^ 2 + C (P.coeff 1) * (L * Q ^ 2) + C (P.coeff 0) * Q ^ 2 := by
    calc
      _ = ((H.comp L * L + C (P.coeff 1)) * L + C (P.coeff 0)) * Q ^ 2 := by
        conv_lhs => rw [hsplit]
        simp only [add_comp, mul_comp, X_comp, C_comp]
      _ = G * (L * Q) ^ 2 + C (P.coeff 1) * (L * Q ^ 2) + C (P.coeff 0) * Q ^ 2 := by
        dsimp only [G]
        ring
      _ = _ := by rw [show L * Q = _ from hfac]
  change (P.comp L * Q ^ 2).coeff d = _
  rw [heq, coeff_add, coeff_add, hquad, coeff_C_mul, coeff_C_mul, hQzero, hLQtop]
  ring

/-- Canonical primitive `m`-th root of unity `exp(2πi / m)`. -/
noncomputable def primRoot (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

/-- The `m - 1` non-identity `m`-th roots of unity `ζ^{r + 1}` (`0 ≤ r < m - 1`). -/
noncomputable def spectRoot (m : ℕ) (r : Fin (m - 1)) : ℂ :=
  primRoot m ^ (r.1 + 1)

/-- Two spectator copies of each non-identity `m`-th root of unity. -/
noncomputable def spectVec (m : ℕ) (p : Fin 2 × Fin (m - 1)) : ℂ :=
  spectRoot m p.2

/-- The spectator polynomial `Q(X) = ∏_{r=0}^{m-2} (X + ζ^{r+1})`. -/
noncomputable def spectPoly (m : ℕ) : ℂ[X] :=
  ∏ r : Fin (m - 1), (X + C (spectRoot m r))

theorem isPrimitiveRoot_primRoot {m : ℕ} (hm : 1 ≤ m) :
    IsPrimitiveRoot (primRoot m) m :=
  Complex.isPrimitiveRoot_exp m (by omega)

theorem spectRoot_pow_eq_one {m : ℕ} (hm : 1 ≤ m) (r : Fin (m - 1)) :
    spectRoot m r ^ m = 1 := by
  unfold spectRoot
  rw [← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_primRoot hm).pow_eq_one, one_pow]

theorem spectRoot_ne_one {m : ℕ} (hm : 2 ≤ m) (r : Fin (m - 1)) :
    spectRoot m r ≠ 1 := by
  intro h
  have hprim := isPrimitiveRoot_primRoot (by omega : 1 ≤ m)
  have hinj := hprim.pow_inj (show r.1 + 1 < m by omega) (show 0 < m by omega)
    (by simpa [spectRoot] using h)
  omega

theorem spectPoly_monic (m : ℕ) : (spectPoly m).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

theorem spectPoly_natDegree (m : ℕ) : (spectPoly m).natDegree = m - 1 := by
  unfold spectPoly
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _,
    Finset.sum_congr rfl fun r _ => natDegree_X_add_C (spectRoot m r)]
  simp

/-- Exact root-of-unity factorization `(X + 1) * spectPoly m = X^m - (-1)^m`. -/
theorem mul_spectPoly {m : ℕ} (hm : 2 ≤ m) :
    (X + C 1) * spectPoly m = X ^ m - C ((-1 : ℂ) ^ m) := by
  let ζ := primRoot m
  have hprim : IsPrimitiveRoot ζ m := isPrimitiveRoot_primRoot (by omega)
  let L : ℂ[X] := ∏ k ∈ Finset.range m, (X + C (ζ ^ k))
  let R : ℂ[X] := X ^ m - C ((-1 : ℂ) ^ m)
  have hL_eq : (X + C 1) * spectPoly m = L := by
    have hsplit : L = (∏ k ∈ Finset.range (m - 1), (X + C (ζ ^ (k + 1)))) * (X + C (ζ ^ 0)) := by
      dsimp [L]
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      exact Finset.prod_range_succ' (fun k => X + C (ζ ^ k)) (m - 1)
    rw [hsplit, pow_zero, mul_comm]
    congr 1
    dsimp [spectPoly, spectRoot, ζ]
    exact Fin.prod_univ_eq_prod_range (fun k => X + C (primRoot m ^ (k + 1))) (m - 1)
  rw [hL_eq]
  have hL_monic : L.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have hL_deg : L.natDegree = m := by
    dsimp [L]
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _,
      Finset.sum_congr rfl fun k _ => natDegree_X_add_C (ζ ^ k)]
    simp
  have hR_monic : R.Monic := monic_X_pow_sub_C _ (by omega)
  have hR_deg : R.natDegree = m := natDegree_X_pow_sub_C
  by_contra hne
  have hD_ne : L - R ≠ 0 := sub_ne_zero.mpr hne
  have hD_deg : (L - R).natDegree ≤ m - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have hjm : m ≤ j := by omega
    rw [coeff_sub]
    rcases eq_or_lt_of_le hjm with rfl | hgt
    · have h1 : L.coeff L.natDegree = 1 := hL_monic.coeff_natDegree
      have h2 : R.coeff R.natDegree = 1 := hR_monic.coeff_natDegree
      rw [hL_deg] at h1
      rw [hR_deg] at h2
      rw [h1, h2, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
  let z : ℕ → ℂ := fun k => -(ζ ^ k)
  let S : Finset ℂ := (Finset.range m).image z
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have hpow : ζ ^ a = ζ ^ b := neg_inj.mp hab
    exact hprim.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hpow
  have hS_sub : S ⊆ (L - R).roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hD_ne, IsRoot.def, eval_sub]
    have hL_eval : L.eval (z k) = 0 := by
      rw [eval_prod]
      refine Finset.prod_eq_zero hk ?_
      simp [z]
    have hR_eval : R.eval (z k) = 0 := by
      dsimp [R, z]
      simp only [eval_sub, eval_pow, eval_X, eval_C]
      have hzk : (-(ζ ^ k)) ^ m = (-1 : ℂ) ^ m := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm k m, pow_mul,
          hprim.pow_eq_one, one_pow, mul_one]
      rw [hzk, sub_self]
    rw [hL_eval, hR_eval, sub_self]
  have hcard1 : S.card ≤ (L - R).roots.toFinset.card := Finset.card_le_card hS_sub
  have hcard2 : (L - R).roots.toFinset.card ≤ (L - R).roots.card := Multiset.toFinset_card_le _
  have hcard3 : (L - R).roots.card ≤ (L - R).natDegree := card_roots' _
  omega

/-- Characteristic polynomial of `-(Matrix.diagonal (spectVec m))` is `(spectPoly m)^2`. -/
theorem charpoly_neg_diagonal_spectVec (m : ℕ) :
    (-Matrix.diagonal (spectVec m)).charpoly = spectPoly m ^ 2 := by
  have hneg : -Matrix.diagonal (spectVec m) = Matrix.diagonal (fun p => -spectVec m p) :=
    Matrix.diagonal_neg _
  rw [hneg, Matrix.charpoly_diagonal]
  have hprod : (∏ p : Fin 2 × Fin (m - 1), (X - C (-spectVec m p))) =
      ∏ i : Fin 2, ∏ r : Fin (m - 1), (X + C (spectRoot m r)) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun r _ => ?_
    simp [spectVec, sub_neg_eq_add]
  rw [hprod, Fin.prod_univ_two]
  dsimp [spectPoly]
  ring

/-- Appending two copies of the non-identity `m`-th roots of unity to `1 + M` on an `(m + 1)`-core
extracts `elemCoeff m M - 2 * (-1)^m` for arbitrary (including non-normal) core matrices `M`. -/
theorem elemCoeff_blockLift {Core : Type*} [Fintype Core] [DecidableEq Core]
    {m : ℕ} (hm : 2 ≤ m) (hCore : Fintype.card Core = m + 1)
    (M : Matrix Core Core ℂ) :
    elemCoeff m (Matrix.fromBlocks (1 + M) 0 0 (Matrix.diagonal (spectVec m))) =
      elemCoeff m M - 2 * (-1 : ℂ) ^ m := by
  unfold elemCoeff
  have hcard : Fintype.card (Core ⊕ (Fin 2 × Fin (m - 1))) - m = 2 * m - 1 := by
    simp [Fintype.card_sum, Fintype.card_prod, hCore]
    omega
  have hcard_core : Fintype.card Core - m = 1 := by omega
  have hneg : -Matrix.fromBlocks (1 + M) 0 0 (Matrix.diagonal (spectVec m)) =
      Matrix.fromBlocks (-(1 + M)) 0 0 (-Matrix.diagonal (spectVec m)) := by
    ext (i | p) (j | q) <;> simp [Matrix.fromBlocks, Matrix.diagonal]
  rw [hcard, hcard_core, hneg, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_neg_one_add, charpoly_neg_diagonal_spectVec]
  exact coefficient_filter m hm (-M).charpoly (spectPoly m) ((-1 : ℂ) ^ m)
    (-M).charpoly_monic (by rw [Matrix.charpoly_natDegree_eq_dim, hCore])
    (spectPoly_monic m) (spectPoly_natDegree m) (mul_spectPoly hm)

/-- Scaled arbitrary-core extraction: `1 + t • Y` on the `(m + 1)`-core yields
`t^m * elemCoeff m Y - 2 * (-1)^m`. -/
theorem elemCoeff_blockLift_smul {Core : Type*} [Fintype Core] [DecidableEq Core]
    {m : ℕ} (hm : 2 ≤ m) (hCore : Fintype.card Core = m + 1)
    (t : ℂ) (Y : Matrix Core Core ℂ) :
    elemCoeff m (Matrix.fromBlocks (1 + t • Y) 0 0 (Matrix.diagonal (spectVec m))) =
      t ^ m * elemCoeff m Y - 2 * (-1 : ℂ) ^ m := by
  rw [elemCoeff_blockLift hm hCore (t • Y),
    elemCoeff_smul (by omega) (by omega) t Y]

end TruthMines.Results.MerikoskiVirtanenProductCoefficients
