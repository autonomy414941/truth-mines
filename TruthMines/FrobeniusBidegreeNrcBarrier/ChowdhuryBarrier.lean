import TruthMines.FrobeniusBidegreeNrcBarrier.RootBounds
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Chowdhury Weight-One Barrier for Odd-Characteristic NRC Subarcs

We formalize the exact raw matrix `M_G^{↑e}` from Chowdhury's odd-characteristic MDS
weight-one linear program evaluated on an `m`-point normal rational curve (NRC) arc
`G = {v(x_i, y_i)}_{i < m} ⊂ F^k` (`k = b + 1 ≥ 2`), and prove:

1. **Universal homogeneous NRC Vandermonde determinant** (`det_nrcMatrix`):
   `det [x_{a_j}^{b - r} y_{a_j}^r]_{r, j} = ∏_{i < j} (x_{a_i} y_{a_j} - x_{a_j} y_{a_i})`
   over any commutative ring `R`, with no assumptions on `x` or `y`.
2. **Zero-sign entry factorization** (`chowdhuryMatrix_entry_factor`):
   on row `C` (`|C| = b`) and column `(U, S)` (`|U| = e`, `|S| = b - 1`, `Disjoint U S`),
   whenever `C = insert i S` with `i ∉ U ∪ S`,
   `(M_G^{↑e})_{C, (U, S)} = Δ(C)^e · (∏_{u ∈ U, s ∈ S} [P_u, P_s]) · (∏_{u ∈ U} [P_u, P_i])`.
3. **Explicit Frobenius-socle left kernel** (`leftKernelVec_mul_chowdhuryMatrix_eq_zero`):
   for every `T ⊆ Fin m`, the row vector `w_T(C) = (mulMonomial T Σ)(univ \ C) / Δ(C)^e`
   satisfies `∑ C, w_T(C) * (M_G^{↑e})_{C, col} = 0` for every column `col`.
4. **Weight-one exclusion criterion** (`not_unit_in_colSpace_of_exists_nonzero_cauchyCoeff`):
   if `univ \ C₀` contains an `(p - 1)(e + 1)`-subset `E` with `cauchyCoeff p e x y E ≠ 0`,
   then `Pi.single C₀ 1` is NOT in the column space of `M_G^{↑e}`.
5. **General-field, finite-field Frobenius-twist, and complete `char = 3` barriers**:
   - `no_unit_in_colSpace_general`: any field of odd prime char `p`, `(p - 1)(e + 1) + e ≤ m - b`.
   - `no_unit_in_colSpace_frobeniusTwist`: finite field `|F| = p^h` (`h ≥ 2`), `e < p^(h - 1)`,
     `(p - 2) * p^(h - 1) + e + 1 ≤ m - b`.
   - `no_unit_in_colSpace_char_three_all_open`: for `p = 3`, EVERY `h ≥ 2`, EVERY open dimension
     `k ≥ 3^(h - 1) + 3`, and EVERY `m = 2k - 3 + e` NRC arc in `PG(1, 3^h)`, no standard unit
     vector lies in the column space of `M_G^{↑e}`.
-/

namespace TruthMines.FrobeniusBidegreeNrcBarrier

open scoped BigOperators
open Matrix

section HomogeneousVandermonde

variable {R : Type*} [CommRing R]

/-- Homogeneous 2×2 projective bracket `[P_i, P_j] = x_i y_j - x_j y_i`. -/
def bracket {m : ℕ} (x y : Fin m → R) (i j : Fin m) : R :=
  x i * y j - x j * y i

theorem bracket_self {m : ℕ} (x y : Fin m → R) (i : Fin m) :
    bracket x y i i = 0 := by
  simp [bracket]

theorem bracket_ne_zero_of_projDistinct {F : Type*} [Field F] {m : ℕ}
    {x y : Fin m → F} {D : Finset (Fin m)} (hD : ProjDistinct x y D)
    {i j : Fin m} (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j) :
    bracket x y i j ≠ 0 := by
  have h := hD j hj i hi hij.symm
  exact h

/-- Homogeneous NRC column vector `v_i(r) = x_i^(b - r) * y_i^r` in `R^(b + 1)`. -/
def nrcVector {m : ℕ} (b : ℕ) (x y : Fin m → R) (i : Fin m) (r : Fin (b + 1)) : R :=
  x i ^ (b - r.val) * y i ^ r.val

/-- `(b + 1) × (b + 1)` matrix with columns `v_{a_0}, ..., v_{a_b}`. -/
def nrcMatrix {m : ℕ} (b : ℕ) (x y : Fin m → R) (a : Fin (b + 1) → Fin m) :
    Matrix (Fin (b + 1)) (Fin (b + 1)) R :=
  Matrix.of fun r j => nrcVector b x y (a j) r

/-- **Universal homogeneous NRC Vandermonde determinant** over any commutative ring `R`:
`det [x_{a_j}^{b - r} y_{a_j}^r] = ∏_{i < j} (x_{a_i} y_{a_j} - x_{a_j} y_{a_i})`. -/
theorem det_nrcMatrix {m : ℕ} (b : ℕ) (x y : Fin m → R) (a : Fin (b + 1) → Fin m) :
    (nrcMatrix b x y a).det =
      ∏ i : Fin (b + 1), ∏ j ∈ Finset.Ioi i, bracket x y (a i) (a j) := by
  let P := MvPolynomial (Fin (b + 1) ⊕ Fin (b + 1)) ℤ
  let Xv : Fin (b + 1) → P := fun i => MvPolynomial.X (Sum.inl i)
  let Yv : Fin (b + 1) → P := fun i => MvPolynomial.X (Sum.inr i)
  -- Step 1: prove the universal polynomial identity in `P = ℤ[X_0..X_b, Y_0..Y_b]`.
  have huniv : (nrcMatrix b Xv Yv id).det =
      ∏ i : Fin (b + 1), ∏ j ∈ Finset.Ioi i, bracket Xv Yv i j := by
    let K := FractionRing P
    let ι : P →+* K := algebraMap P K
    have hι_inj : Function.Injective ι := IsFractionRing.injective P K
    apply hι_inj
    have hXv_ne : ∀ j : Fin (b + 1), ι (Xv j) ≠ 0 := by
      intro j h0
      have hX0 : Xv j = 0 := hι_inj (by simpa [map_zero] using h0)
      have h1 := congrArg (MvPolynomial.eval (fun _ => (1 : ℤ))) hX0
      simp [Xv] at h1
    let u : Fin (b + 1) → K := fun j => ι (Yv j) / ι (Xv j)
    -- Column scaling: `ι (nrcMatrix b Xv Yv id r j) = ι (Xv j)^b * (vandermonde u)ᵀ r j`.
    have hmat_eq : (nrcMatrix b Xv Yv id).map ι =
        Matrix.of fun r j => (Matrix.vandermonde u)ᵀ r j * ι (Xv j) ^ b := by
      ext r j
      simp only [Matrix.map_apply, nrcMatrix, nrcVector, Matrix.of_apply, id_eq,
        Matrix.transpose_apply, Matrix.vandermonde_apply, map_mul, map_pow, u, div_pow]
      have hle : r.val ≤ b := Nat.lt_succ_iff.mp r.isLt
      have hsplit : ι (Xv j) ^ b = ι (Xv j) ^ (b - r.val) * ι (Xv j) ^ r.val := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hsplit, mul_comm (ι (Xv j) ^ (b - r.val)) (ι (Xv j) ^ r.val), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero r.val (hXv_ne j)), mul_comm]
    -- Factor column scalars `ι (Xv j)^b` out of the determinant.
    have hdet_lhs : ι (nrcMatrix b Xv Yv id).det =
        (∏ j : Fin (b + 1), ι (Xv j) ^ b) * (Matrix.vandermonde u).det := by
      rw [RingHom.map_det ι, RingHom.mapMatrix_apply, hmat_eq]
      have hcol : (Matrix.of fun r j => (Matrix.vandermonde u)ᵀ r j * ι (Xv j) ^ b) =
          Matrix.of fun r j => ι (Xv j) ^ b * (Matrix.vandermonde u)ᵀ r j := by
        ext r j
        simp only [Matrix.of_apply]
        exact mul_comm _ _
      rw [hcol, Matrix.det_mul_row (fun j => ι (Xv j) ^ b) (Matrix.vandermonde u)ᵀ,
        Matrix.det_transpose]
    -- Double-count each index `k` in `∏_{i < j} (ι (Xv i) * ι (Xv j)) = ∏_k ι (Xv k)^b`.
    have hpair_prod :
        ∏ i : Fin (b + 1), ∏ j ∈ Finset.Ioi i, (ι (Xv i) * ι (Xv j)) =
          ∏ k : Fin (b + 1), ι (Xv k) ^ b := by
      have hsplit :
          ∏ i : Fin (b + 1), ∏ j ∈ Finset.Ioi i, (ι (Xv i) * ι (Xv j)) =
          (∏ i : Fin (b + 1), ∏ _j ∈ Finset.Ioi i, ι (Xv i)) *
          (∏ i : Fin (b + 1), ∏ j ∈ Finset.Ioi i, ι (Xv j)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_mul_distrib
      rw [hsplit]
      have hswap :
          ∏ i : Fin (b + 1), ∏ j ∈ Finset.Ioi i, ι (Xv j) =
          ∏ j : Fin (b + 1), ∏ _i ∈ Finset.Iio j, ι (Xv j) := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
            true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ h
          have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
          have h2 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
          exact Sigma.ext h2 (heq_of_eq h1)
        · intro q hq
          refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
            true_and] at hq ⊢
          exact hq
        · intro _ _; rfl
      rw [hswap, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Finset.prod_const, Finset.prod_const, ← pow_add]
      congr 1
      have hdisj : Disjoint (Finset.Ioi k) (Finset.Iio k) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
      have hunion : Finset.Ioi k ∪ Finset.Iio k = Finset.univ.erase k := by
        ext j
        simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
          Finset.mem_univ, and_true]
        exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => lt_or_gt_of_ne h.symm⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [hdet_lhs, Matrix.det_vandermonde, ← hpair_prod, ← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [u, bracket, map_sub, map_mul]
    have hi := hXv_ne i
    have hj := hXv_ne j
    rw [mul_sub, mul_assoc (ι (Xv i)), mul_div_cancel₀ _ hj,
      mul_comm (ι (Xv i)) (ι (Xv j)), mul_assoc (ι (Xv j)), mul_div_cancel₀ _ hi]
  -- Step 2: specialize `huniv` to `(x ∘ a, y ∘ a)` over `R`.
  let evalR : MvPolynomial (Fin (b + 1) ⊕ Fin (b + 1)) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (x ∘ a) (y ∘ a))
  have hevalX : ∀ i : Fin (b + 1), evalR (Xv i) = x (a i) := fun i => by simp [evalR, Xv]
  have hevalY : ∀ i : Fin (b + 1), evalR (Yv i) = y (a i) := fun i => by simp [evalR, Yv]
  have hspec := congrArg evalR huniv
  have hLHS : evalR (nrcMatrix b Xv Yv id).det = (nrcMatrix b x y a).det := by
    rw [RingHom.map_det evalR]
    congr 1
    ext r j
    simp [nrcMatrix, nrcVector, hevalX, hevalY]
  have hRHS : evalR (∏ i : Fin (b + 1), ∏ j ∈ Finset.Ioi i, bracket Xv Yv i j) =
      ∏ i : Fin (b + 1), ∏ j ∈ Finset.Ioi i, bracket x y (a i) (a j) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [bracket, hevalX, hevalY]
  rw [hLHS, hRHS] at hspec
  exact hspec

/-- Ordered Vandermonde product `Δ(C) = ∏_{a ∈ C} ∏_{c ∈ C, a < c} [P_a, P_c]`. -/
def subsetDelta {m : ℕ} (x y : Fin m → R) (C : Finset (Fin m)) : R :=
  ∏ a ∈ C, ∏ c ∈ C.filter (a < ·), bracket x y a c

theorem subsetDelta_ne_zero {F : Type*} [Field F] {m : ℕ}
    {x y : Fin m → F} {D : Finset (Fin m)} (hD : ProjDistinct x y D)
    {C : Finset (Fin m)} (hCD : C ⊆ D) :
    subsetDelta x y C ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun a ha => Finset.prod_ne_zero_iff.mpr fun c hc => ?_
  have hc' := Finset.mem_filter.mp hc
  exact bracket_ne_zero_of_projDistinct hD (hCD ha) (hCD hc'.1) (ne_of_lt hc'.2)

/-- Rewriting the `orderEmbOfFin` pair product on `C` as `subsetDelta x y C`. -/
theorem prod_Ioi_orderEmb {m b : ℕ} (x y : Fin m → R)
    (C : Finset (Fin m)) (hC : C.card = b) :
    ∏ i : Fin b, ∏ j ∈ Finset.Ioi i,
      bracket x y (C.orderEmbOfFin hC i) (C.orderEmbOfFin hC j) = subsetDelta x y C := by
  let emb := C.orderEmbOfFin hC
  have himg : Finset.univ.image emb = C := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact C.orderEmbOfFin_mem hC i
    · rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin, hC]
  unfold subsetDelta
  conv_rhs => rw [← himg]
  rw [Finset.prod_image (fun i _ j _ h => emb.injective h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have himg_lt : (Finset.Ioi i).image emb = C.filter (emb i < ·) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_Ioi, Finset.mem_filter]
    constructor
    · rintro ⟨j, hij, rfl⟩
      exact ⟨C.orderEmbOfFin_mem hC j, emb.strictMono hij⟩
    · rintro ⟨hcC, hlt⟩
      have hc' : c ∈ Finset.univ.image emb := by rwa [himg]
      rcases Finset.mem_image.mp hc' with ⟨j, _, rfl⟩
      exact ⟨j, emb.lt_iff_lt.mp hlt, rfl⟩
  rw [himg, ← himg_lt, Finset.prod_image (fun j₁ _ j₂ _ h => emb.injective h)]

/-- **Zero-sign determinant factorization** when prepending `u` to the sorted elements of `C`:
`det(v_u, v_{C_0}, ..., v_{C_{b-1}}) = (∏_{c ∈ C} [P_u, P_c]) * Δ(C)`. -/
theorem det_nrcMatrix_cons_orderEmb {m b : ℕ} (x y : Fin m → R)
    (C : Finset (Fin m)) (hC : C.card = b) (u : Fin m) :
    (nrcMatrix b x y (Fin.cons u (C.orderEmbOfFin hC))).det =
      (∏ c ∈ C, bracket x y u c) * subsetDelta x y C := by
  let emb := C.orderEmbOfFin hC
  have himg : Finset.univ.image emb = C := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact C.orderEmbOfFin_mem hC i
    · rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin, hC]
  rw [det_nrcMatrix, Fin.prod_univ_succ]
  congr 1
  · -- First factor (`i = 0`): `j ∈ Ioi 0` ranges over `Fin.succ j'` for `j' : Fin b`.
    have hIoi0 : (Finset.Ioi (0 : Fin (b + 1))) = Finset.univ.image Fin.succ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and]
      cases j using Fin.cases with
      | zero => simp
      | succ j' => exact ⟨fun _ => ⟨j', rfl⟩, fun _ => Fin.succ_pos j'⟩
    rw [hIoi0, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun i _ j _ h => emb.injective h)]
    refine Finset.prod_congr rfl fun j' _ => by simp [emb]
  · -- Remaining factors (`i = i'.succ`): `j ∈ Ioi i'.succ` ranges over `Fin.succ j'` for `j' ∈ Ioi i'`.
    rw [← prod_Ioi_orderEmb x y C hC]
    refine Finset.prod_congr rfl fun i' _ => ?_
    have hIoi_succ : Finset.Ioi i'.succ = (Finset.Ioi i').image Fin.succ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_image]
      cases j using Fin.cases with
      | zero => simp
      | succ j' =>
        simp only [Fin.succ_lt_succ_iff]
        exact ⟨fun h => ⟨j', h, rfl⟩, fun ⟨k, hk, hEq⟩ => by
          have := Fin.succ_injective _ hEq; subst this; exact hk⟩
    rw [hIoi_succ, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
    refine Finset.prod_congr rfl fun j' _ => by simp

end HomogeneousVandermonde

section BracketExpansion

variable {R : Type*} [CommRing R]

/-- Expanding `∏ u ∈ U, (x u * y i - x i * y u)` in the homogeneous degree-`|U|` basis
`{x_i^r * y_i^(|U| - r)}_{r ≤ |U|}`. -/
theorem exists_coeffs_prod_bracket {m : ℕ} (x y : Fin m → R) (U : Finset (Fin m)) :
    ∃ a : Fin (U.card + 1) → R, ∀ i : Fin m,
      ∏ u ∈ U, bracket x y u i =
        ∑ r : Fin (U.card + 1), a r * (x i ^ r.val * y i ^ (U.card - r.val)) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun i => ?_⟩
    rw [Finset.prod_empty]
    change (1 : R) = ∑ r : Fin 1, (1 : R) * (x i ^ r.val * y i ^ (0 - r.val))
    rw [Fin.sum_univ_one]
    simp
  | insert u U hu ih =>
    rcases ih with ⟨a, ha⟩
    have hcard : (insert u U).card = U.card + 1 := Finset.card_insert_of_notMem hu
    -- Build coefficients on `Fin (U.card + 2)` first, then cast along `hcard`.
    let a' : Fin (U.card + 2) → R := fun r =>
      (if h : r.val ≤ U.card then x u * a ⟨r.val, by omega⟩ else 0) +
      (if h : 0 < r.val then -(y u * a ⟨r.val - 1, by omega⟩) else 0)
    have hstep : ∀ i : Fin m,
        ∏ v ∈ insert u U, bracket x y v i =
          ∑ r : Fin (U.card + 2), a' r * (x i ^ r.val * y i ^ (U.card + 1 - r.val)) := by
      intro i
      rw [Finset.prod_insert hu, ha i]
      simp_rw [a', add_mul]
      rw [Finset.sum_add_distrib]
      have h1 :
          ∑ r : Fin (U.card + 2),
              (if h : r.val ≤ U.card then x u * a ⟨r.val, by omega⟩ else 0) *
                (x i ^ r.val * y i ^ (U.card + 1 - r.val)) =
          x u * y i * ∑ r : Fin (U.card + 1), a r * (x i ^ r.val * y i ^ (U.card - r.val)) := by
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ (Fin.last (U.card + 1)).val ≤ U.card := by simp
        simp only [hlast, ↓reduceDIte, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hrle : r.castSucc.val ≤ U.card := by
          have := r.isLt; simp only [Fin.val_castSucc]; omega
        split_ifs with h
        · simp only [Fin.val_castSucc]
          have hpow : y i ^ (U.card + 1 - r.val) = y i * y i ^ (U.card - r.val) := by
            have hsub : U.card + 1 - r.val = (U.card - r.val) + 1 := by omega
            rw [hsub, pow_succ']
          rw [hpow]
          ring
        · exact False.elim (h hrle)
      have h2 :
          ∑ r : Fin (U.card + 2),
              (if h : 0 < r.val then -(y u * a ⟨r.val - 1, by omega⟩) else 0) *
                (x i ^ r.val * y i ^ (U.card + 1 - r.val)) =
          -(x i * y u) * ∑ r : Fin (U.card + 1), a r * (x i ^ r.val * y i ^ (U.card - r.val)) := by
        rw [Fin.sum_univ_succ]
        have hfirst : ¬ 0 < (0 : Fin (U.card + 2)).val := by simp
        simp only [hfirst, ↓reduceDIte, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hrpos : 0 < r.succ.val := Fin.succ_pos r
        split_ifs with h
        · simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.add_sub_add_right]
          rw [pow_succ']
          ring
        · exact False.elim (h hrpos)
      rw [h1, h2]
      unfold bracket
      ring
    refine ⟨fun r => a' (Fin.cast (by omega) r), fun i => ?_⟩
    rw [hstep i]
    let eqv : Fin ((insert u U).card + 1) ≃ Fin (U.card + 2) := finCongr (by omega)
    rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [eqv, hcard]

/-- Any product of `e` homogeneous brackets `i ↦ ∏ u ∈ U, [P_u, P_i]` (`|U| = e`) annihilates
`frobeniusSocle p e (fun r i => x i ^ r * y i ^ (e - r))`. -/
theorem mulLin_prod_bracket_frobeniusSocle_eq_zero {m : ℕ}
    (p : ℕ) [CharP R p] (hp : p ≠ 0) (e : ℕ) (x y : Fin m → R)
    (U : Finset (Fin m)) (hU : U.card = e) :
    mulLin (fun i => ∏ u ∈ U, bracket x y u i)
      (frobeniusSocle p e (fun r i => x i ^ r.val * y i ^ (e - r.val))) = 0 := by
  let L : Fin (e + 1) → Fin m → R := fun r i => x i ^ r.val * y i ^ (e - r.val)
  rcases exists_coeffs_prod_bracket x y U with ⟨a, ha⟩
  let a' : Fin (e + 1) → R := fun r => a (Fin.cast (by omega) r)
  have hfun : (fun i => ∏ u ∈ U, bracket x y u i) =
      (fun i => ∑ r : Fin (e + 1), (a' r • L r) i) := by
    funext i
    rw [ha i]
    let eqv : Fin (e + 1) ≃ Fin (U.card + 1) := finCongr (by omega)
    rw [← Equiv.sum_comp eqv]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [a', L, eqv, hU]
  rw [hfun, mulLin_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [mulLin_smul, mulLin_frobeniusSocle_eq_zero p hp e L r, smul_zero]

end BracketExpansion

section ChowdhuryMatrix

variable {F : Type*} [Field F]

/-- Row index of Chowdhury's matrix `M_G^{↑e}`: a `b`-subset `C` of `Fin m` (`b = k - 1`). -/
abbrev ChowdhuryRow (m b : ℕ) := {C : Finset (Fin m) // C.card = b}

/-- Column index of Chowdhury's matrix `M_G^{↑e}`: a disjoint pair `(U, S)` with `|U| = e`
and `|S| = b - 1`. -/
abbrev ChowdhuryCol (m b e : ℕ) :=
  {p : Finset (Fin m) × Finset (Fin m) // p.1.card = e ∧ p.2.card = b - 1 ∧ Disjoint p.1 p.2}

/-- Chowdhury's raw lifted incidence matrix `M_G^{↑e}` on the NRC arc `{(x_i : y_i)}_{i < m}`. -/
noncomputable def chowdhuryMatrix {m : ℕ} (b e : ℕ) (x y : Fin m → F) :
    Matrix (ChowdhuryRow m b) (ChowdhuryCol m b e) F :=
  Matrix.of fun row col =>
    let C := row.1
    let U := col.1.1
    let S := col.1.2
    if S ⊆ C ∧ Disjoint U C then
      ∏ u ∈ U, (nrcMatrix b x y (Fin.cons u (C.orderEmbOfFin row.2))).det
    else 0

/-- Exact factorization of every nonzero entry of `chowdhuryMatrix` when `C = insert i S`. -/
theorem chowdhuryMatrix_entry_factor {m : ℕ} (b e : ℕ) (x y : Fin m → F)
    (row : ChowdhuryRow m b) (col : ChowdhuryCol m b e)
    (i : Fin m) (hiS : i ∉ col.1.2) (hC : row.1 = insert i col.1.2) :
    chowdhuryMatrix b e x y row col =
      (subsetDelta x y row.1) ^ e *
        (∏ u ∈ col.1.1, ∏ s ∈ col.1.2, bracket x y u s) *
        (∏ u ∈ col.1.1, bracket x y u i) := by
  let C := row.1
  let U := col.1.1
  let S := col.1.2
  have hU : U.card = e := col.2.1
  have hUS : Disjoint U S := col.2.2.2
  have hSC : S ⊆ C := by rw [show C = insert i S from hC]; exact Finset.subset_insert i S
  simp only [chowdhuryMatrix, Matrix.of_apply]
  by_cases hiU : i ∈ U
  · -- If `i ∈ U`, both sides are `0`: `¬ Disjoint U C` on LHS and `bracket x y i i = 0` on RHS.
    have hnot : ¬ (S ⊆ row.1 ∧ Disjoint U row.1) := by
      rintro ⟨_, hdisj⟩
      have hiC : i ∈ row.1 := by rw [hC]; exact Finset.mem_insert_self i S
      exact Finset.disjoint_left.mp hdisj hiU hiC
    split_ifs with hcond
    · exact False.elim (hnot hcond)
    · have hzero : ∏ u ∈ U, bracket x y u i = 0 :=
        Finset.prod_eq_zero hiU (bracket_self x y i)
      rw [hzero, mul_zero]
  · -- If `i ∉ U`, `Disjoint U C` holds and the determinant factors cleanly without signs.
    have hdisj : Disjoint U row.1 := by
      rw [hC, Finset.disjoint_insert_right]
      exact ⟨hiU, hUS⟩
    split_ifs with hcond
    · have hprod_det :
          ∏ u ∈ U, (nrcMatrix b x y (Fin.cons u (row.1.orderEmbOfFin row.2))).det =
          ∏ u ∈ U, ((∏ c ∈ row.1, bracket x y u c) * subsetDelta x y row.1) :=
        Finset.prod_congr rfl fun u _ => det_nrcMatrix_cons_orderEmb x y row.1 row.2 u
      rw [hprod_det, Finset.prod_mul_distrib, Finset.prod_const, hU]
      have hsplit :
          ∏ u ∈ U, ∏ c ∈ row.1, bracket x y u c =
          (∏ u ∈ U, ∏ s ∈ S, bracket x y u s) * (∏ u ∈ U, bracket x y u i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun u _ => ?_
        rw [hC, Finset.prod_insert hiS, mul_comm]
      rw [hsplit]
      ring
    · exact False.elim (hcond ⟨hSC, hdisj⟩)

/-- Explicit Frobenius-socle left-kernel row vector `w_T(C) = (X_T · Σ)(univ \ C) / Δ(C)^e`. -/
noncomputable def leftKernelVec {m : ℕ} (p b e : ℕ) (x y : Fin m → F)
    (T : Finset (Fin m)) (row : ChowdhuryRow m b) : F :=
  mulMonomial T (frobeniusSocle p e (fun r i => x i ^ r.val * y i ^ (e - r.val)))
      (Finset.univ \ row.1) /
    (subsetDelta x y row.1) ^ e

/-- **Frobenius-socle left-kernel theorem**: for every subset `T ⊆ Fin m`, `leftKernelVec`
annihilates every column of `chowdhuryMatrix b e x y`. -/
theorem leftKernelVec_mul_chowdhuryMatrix_eq_zero {m : ℕ}
    (p b e : ℕ) [CharP F p] (hp : p ≠ 0) (hb : 1 ≤ b)
    (x y : Fin m → F) (hPD : ProjDistinct x y Finset.univ)
    (T : Finset (Fin m)) (col : ChowdhuryCol m b e) :
    ∑ row : ChowdhuryRow m b,
      leftKernelVec p b e x y T row * chowdhuryMatrix b e x y row col = 0 := by
  classical
  let U := col.1.1
  let S := col.1.2
  have hU : U.card = e := col.2.1
  have hS : S.card = b - 1 := col.2.2.1
  let Fsoc := frobeniusSocle p e (fun r i => x i ^ r.val * y i ^ (e - r.val))
  let Q := mulMonomial T Fsoc
  -- Restrict the row sum to rows `row` with `S ⊆ row.1`.
  have hfilter :
      ∑ row : ChowdhuryRow m b,
          leftKernelVec p b e x y T row * chowdhuryMatrix b e x y row col =
      ∑ row ∈ Finset.univ.filter (fun row : ChowdhuryRow m b => S ⊆ row.1),
          leftKernelVec p b e x y T row * chowdhuryMatrix b e x y row col := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun row _ => ?_
    split_ifs with hsub
    · rfl
    · simp only [chowdhuryMatrix, Matrix.of_apply]
      split_ifs with h
      · exact False.elim (hsub h.1)
      · simp
  rw [hfilter]
  -- Biject `{row | S ⊆ row.1}` with `i ∈ Finset.univ \ S` via `i ↦ ⟨insert i S, _⟩`.
  have hbij :
      ∑ row ∈ Finset.univ.filter (fun row : ChowdhuryRow m b => S ⊆ row.1),
          leftKernelVec p b e x y T row * chowdhuryMatrix b e x y row col =
      ∑ i ∈ Finset.univ \ S,
          (∏ u ∈ U, ∏ s ∈ S, bracket x y u s) *
            ((∏ u ∈ U, bracket x y u i) * Q ((Finset.univ \ S).erase i)) := by
    refine Finset.sum_bij'
      (fun row hrow =>
        let hsub : S ⊆ row.1 := (Finset.mem_filter.mp hrow).2
        have hne : (row.1 \ S).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, row.2, hS]; omega
        hne.choose)
      (fun i hi =>
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        ⟨insert i S, by rw [Finset.card_insert_of_notMem hiS, hS]; omega⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro row hrow
      have hsub : S ⊆ row.1 := (Finset.mem_filter.mp hrow).2
      have hne : (row.1 \ S).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, row.2, hS]; omega
      have hmem := hne.choose_spec
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hmem).2⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.subset_insert i S
    · intro row hrow
      have hsub : S ⊆ row.1 := (Finset.mem_filter.mp hrow).2
      have hne : (row.1 \ S).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, row.2, hS]; omega
      have hmem := hne.choose_spec
      have hiC : hne.choose ∈ row.1 := (Finset.mem_sdiff.mp hmem).1
      have hiS : hne.choose ∉ S := (Finset.mem_sdiff.mp hmem).2
      apply Subtype.ext
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hiC hsub) ?_
      rw [Finset.card_insert_of_notMem hiS, row.2, hS]; omega
    · intro i hi
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hne : (insert i S \ S).Nonempty :=
        ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self i S, hiS⟩⟩
      have hmem : hne.choose ∈ insert i S \ S := hne.choose_spec
      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hmem).1 with hEq | hxS
      · exact hEq
      · exact False.elim ((Finset.mem_sdiff.mp hmem).2 hxS)
    · intro row hrow
      have hsub : S ⊆ row.1 := (Finset.mem_filter.mp hrow).2
      have hne : (row.1 \ S).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, row.2, hS]; omega
      let i := hne.choose
      have hmem : i ∈ row.1 \ S := hne.choose_spec
      have hiC : i ∈ row.1 := (Finset.mem_sdiff.mp hmem).1
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hmem).2
      have hrow_eq : row.1 = insert i S := by
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hiC hsub) ?_
        rw [Finset.card_insert_of_notMem hiS, row.2, hS]; omega
      have hcomp_eq : Finset.univ \ row.1 = (Finset.univ \ S).erase i := by
        ext x
        simp only [hrow_eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
          true_and, not_or]
      have hΔne : (subsetDelta x y row.1) ^ e ≠ 0 :=
        pow_ne_zero e (subsetDelta_ne_zero hPD (Finset.subset_univ row.1))
      rw [chowdhuryMatrix_entry_factor b e x y row col i hiS hrow_eq]
      dsimp only [leftKernelVec, Q, Fsoc]
      rw [hcomp_eq]
      have hcancel :
          (mulMonomial T (frobeniusSocle p e fun r i => x i ^ r.val * y i ^ (e - r.val))
              ((Finset.univ \ S).erase i) / (subsetDelta x y row.1) ^ e) *
            ((subsetDelta x y row.1) ^ e *
              (∏ u ∈ U, ∏ s ∈ S, bracket x y u s) * (∏ u ∈ U, bracket x y u i)) =
          (∏ u ∈ U, ∏ s ∈ S, bracket x y u s) *
            ((∏ u ∈ U, bracket x y u i) *
              mulMonomial T (frobeniusSocle p e fun r i => x i ^ r.val * y i ^ (e - r.val))
                ((Finset.univ \ S).erase i)) := by
        have h1 :
            (mulMonomial T (frobeniusSocle p e fun r i => x i ^ r.val * y i ^ (e - r.val))
                ((Finset.univ \ S).erase i) / (subsetDelta x y row.1) ^ e) *
              (subsetDelta x y row.1) ^ e =
            mulMonomial T (frobeniusSocle p e fun r i => x i ^ r.val * y i ^ (e - r.val))
              ((Finset.univ \ S).erase i) := div_mul_cancel₀ _ hΔne
        calc
          _ = ((mulMonomial T (frobeniusSocle p e fun r i => x i ^ r.val * y i ^ (e - r.val))
                ((Finset.univ \ S).erase i) / (subsetDelta x y row.1) ^ e) *
                (subsetDelta x y row.1) ^ e) *
              ((∏ u ∈ U, ∏ s ∈ S, bracket x y u s) * (∏ u ∈ U, bracket x y u i)) := by ring
          _ = _ := by rw [h1]; ring
      exact hcancel
  rw [hbij, ← Finset.mul_sum]
  have hmulLin_zero : mulLin (fun i => ∏ u ∈ U, bracket x y u i) Q = 0 := by
    dsimp only [Q, Fsoc]
    rw [mulLin_mulMonomial, mulLin_prod_bracket_frobeniusSocle_eq_zero p hp e x y U hU]
    ext A; simp [mulMonomial]
  have hsum_zero :
      ∑ i ∈ Finset.univ \ S, (∏ u ∈ U, bracket x y u i) * Q ((Finset.univ \ S).erase i) = 0 := by
    have h0 := congrFun hmulLin_zero (Finset.univ \ S)
    simpa [mulLin] using h0
  rw [hsum_zero, mul_zero]

/-- **Weight-one exclusion criterion**: if `univ \ C₀` contains an `(p - 1)(e + 1)`-subset `E`
with `cauchyCoeff p e x y E ≠ 0`, then the standard unit vector `Pi.single C₀ 1` does NOT lie
in the column space of `chowdhuryMatrix b e x y`. -/
theorem not_unit_in_colSpace_of_exists_nonzero_cauchyCoeff {m : ℕ}
    (p b e : ℕ) [CharP F p] (hp : p ≠ 0) (hb : 1 ≤ b)
    (x y : Fin m → F) (hPD : ProjDistinct x y Finset.univ)
    (C₀ : ChowdhuryRow m b)
    (hE : ∃ E ⊆ Finset.univ \ C₀.1, E.card = (p - 1) * (e + 1) ∧ cauchyCoeff p e x y E ≠ 0) :
    ¬ ∃ α : ChowdhuryCol m b e → F,
      chowdhuryMatrix b e x y *ᵥ α = Pi.single C₀ 1 := by
  classical
  rintro ⟨α, hα⟩
  rcases hE with ⟨E, hED, _, hcne⟩
  let D₀ : Finset (Fin m) := Finset.univ \ C₀.1
  let T : Finset (Fin m) := D₀ \ E
  -- Dot the left-kernel vector `w_T` against `M *ᵥ α = Pi.single C₀ 1`.
  have hdot_lhs :
      ∑ row : ChowdhuryRow m b,
        leftKernelVec p b e x y T row * (chowdhuryMatrix b e x y *ᵥ α) row = 0 := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun col _ => ?_
    have hfactor :
        ∑ row : ChowdhuryRow m b,
          leftKernelVec p b e x y T row * (chowdhuryMatrix b e x y row col * α col) =
        (∑ row : ChowdhuryRow m b,
          leftKernelVec p b e x y T row * chowdhuryMatrix b e x y row col) * α col := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun row _ => by ring
    rw [hfactor, leftKernelVec_mul_chowdhuryMatrix_eq_zero p b e hp hb x y hPD T col, zero_mul]
  have hdot_rhs :
      ∑ row : ChowdhuryRow m b,
        leftKernelVec p b e x y T row * (Pi.single C₀ (1 : F) : ChowdhuryRow m b → F) row =
      leftKernelVec p b e x y T C₀ := by
    rw [Finset.sum_eq_single C₀]
    · simp
    · intro row _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact False.elim (h (Finset.mem_univ C₀))
  rw [hα, hdot_rhs] at hdot_lhs
  have hTD₀ : T ⊆ D₀ := Finset.sdiff_subset
  have hD₀_sdiff_T : D₀ \ T = E := Finset.sdiff_sdiff_eq_self hED
  have hwC₀ : leftKernelVec p b e x y T C₀ = cauchyCoeff p e x y E / (subsetDelta x y C₀.1) ^ e := by
    unfold leftKernelVec cauchyCoeff
    change mulMonomial T _ D₀ / (subsetDelta x y C₀.1) ^ e = _
    simp only [mulMonomial, hTD₀, ↓reduceIte, hD₀_sdiff_T]
  rw [hwC₀] at hdot_lhs
  have hΔne : (subsetDelta x y C₀.1) ^ e ≠ 0 :=
    pow_ne_zero e (subsetDelta_ne_zero hPD (Finset.subset_univ C₀.1))
  exact div_ne_zero hcne hΔne hdot_lhs

/-- **General-field Chowdhury weight-one barrier**: over any field `F` of odd prime characteristic
`p`, if `(p - 1)(e + 1) + e ≤ m - b` (`b ≥ 1`), then NO standard unit vector lies in the column
space of `M_G^{↑e}` for any `m`-point NRC arc `G`. -/
theorem no_unit_in_colSpace_general {m : ℕ}
    (p b e : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (hb : 1 ≤ b)
    (hm : (p - 1) * (e + 1) + e ≤ m - b)
    (x y : Fin m → F) (hPD : ProjDistinct x y Finset.univ)
    (C₀ : ChowdhuryRow m b) :
    ¬ ∃ α : ChowdhuryCol m b e → F,
      chowdhuryMatrix b e x y *ᵥ α = Pi.single C₀ 1 := by
  have hp : p.Prime := Fact.out
  have hDcard : (Finset.univ \ C₀.1).card = m - b := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C₀.1), Finset.card_univ,
      Fintype.card_fin, C₀.2]
  have hE := exists_nonzero_cauchyCoeff_of_card_ge_general p e hp2 x y (Finset.univ \ C₀.1)
    (projDistinct_mono (Finset.subset_univ _) hPD) (by omega)
  exact not_unit_in_colSpace_of_exists_nonzero_cauchyCoeff p b e hp.ne_zero hb x y hPD C₀ hE

/-- **Finite-field Frobenius-twist Chowdhury weight-one barrier**: over `F` with `|F| = p^h`
(`h ≥ 2`, `p` an odd prime), for `e < p^(h - 1)` and `(p - 2) * p^(h - 1) + e + 1 ≤ m - b`
(`b ≥ 1`), NO standard unit vector lies in the column space of `M_G^{↑e}` for any `m`-point
NRC arc `G`. -/
theorem no_unit_in_colSpace_frobeniusTwist {m : ℕ} [Fintype F]
    (p h b e : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    (hq : Fintype.card F = p ^ h) (hh : 2 ≤ h) (hb : 1 ≤ b)
    (he : e < p ^ (h - 1)) (hm : (p - 2) * p ^ (h - 1) + e + 1 ≤ m - b)
    (x y : Fin m → F) (hPD : ProjDistinct x y Finset.univ)
    (C₀ : ChowdhuryRow m b) :
    ¬ ∃ α : ChowdhuryCol m b e → F,
      chowdhuryMatrix b e x y *ᵥ α = Pi.single C₀ 1 := by
  have hp : p.Prime := Fact.out
  have hDcard : (Finset.univ \ C₀.1).card = m - b := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C₀.1), Finset.card_univ,
      Fintype.card_fin, C₀.2]
  have hE := exists_nonzero_cauchyCoeff_of_card_ge_frobeniusTwist p h e hp2 hq hh he x y
    (Finset.univ \ C₀.1) (projDistinct_mono (Finset.subset_univ _) hPD) (by omega)
  exact not_unit_in_colSpace_of_exists_nonzero_cauchyCoeff p b e hp.ne_zero hb x y hPD C₀ hE

/-- Helper: any `m` projectively distinct points in `PG(1, F)` satisfy `m ≤ |F| + 1`. -/
theorem card_le_card_add_one_of_projDistinct {m : ℕ} [Fintype F]
    {x y : Fin m → F} (hPD : ProjDistinct x y Finset.univ) :
    m ≤ Fintype.card F + 1 := by
  classical
  let D_fin := (Finset.univ : Finset (Fin m)).filter (fun i => y i ≠ 0)
  let D_inf := (Finset.univ : Finset (Fin m)).filter (fun i => y i = 0)
  have hdisj : Disjoint D_fin D_inf := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h1 h2
  have hunion : D_fin ∪ D_inf = Finset.univ := by
    ext i; simp only [D_fin, D_inf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsplit : m = D_fin.card + D_inf.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hfin_le : D_fin.card ≤ Fintype.card F := by
    calc
      D_fin.card = (D_fin.image (fun i => x i / y i)).card :=
        (Finset.card_image_of_injOn (projDistinct_fin_injOn hPD)).symm
      _ ≤ (Finset.univ : Finset F).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card F := Finset.card_univ
  have hinf_le : D_inf.card ≤ 1 := projDistinct_inf_card_le_one hPD
  omega

/-- **Complete characteristic-3 elimination of Chowdhury's subarc-`W(G)` route**:
over EVERY finite field `F` of size `3^h` (`h ≥ 2`), for EVERY open dimension above Ball's
bound (`3^(h - 1) + 3 ≤ k`) and EVERY `m`-point NRC arc `G` with `m = 2k - 3 + e` in `PG(1, F)`,
NO standard unit vector lies in the column space of `chowdhuryMatrix (k - 1) e x y`. -/
theorem no_unit_in_colSpace_char_three_all_open {m : ℕ} [Fintype F] [CharP F 3]
    (h k e : ℕ) (hq : Fintype.card F = 3 ^ h) (hh : 2 ≤ h)
    (hk : 3 ^ (h - 1) + 3 ≤ k) (hm : m = 2 * k - 3 + e)
    (x y : Fin m → F) (hPD : ProjDistinct x y Finset.univ)
    (C₀ : ChowdhuryRow m (k - 1)) :
    ¬ ∃ α : ChowdhuryCol m (k - 1) e → F,
      chowdhuryMatrix (k - 1) e x y *ᵥ α = Pi.single C₀ 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hN_ge3 : 3 ≤ 3 ^ (h - 1) := by
    calc
      3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ (h - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3h : 3 ^ h = 3 * 3 ^ (h - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ h)]
  have hm_le : m ≤ 3 ^ h + 1 := by
    have := card_le_card_add_one_of_projDistinct hPD
    omega
  have hb : 1 ≤ k - 1 := by omega
  have he : e < 3 ^ (h - 1) := by omega
  have hcard : (3 - 2) * 3 ^ (h - 1) + e + 1 ≤ m - (k - 1) := by omega
  exact no_unit_in_colSpace_frobeniusTwist 3 h (k - 1) e (by decide) hq hh hb he hcard x y hPD C₀

end ChowdhuryMatrix

end TruthMines.FrobeniusBidegreeNrcBarrier
