import TruthMines.Core.ArcMatrix
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Catalecticant Cubic First-Order Hasse-Jet Nullspaces and Projective Arc Invariance

Core definitions and invariance theorems for first-order Hasse-jet (singularity) nullspaces of
homogeneous cubics on projective `m`-arcs in `PG(k - 1, F)`:
- Every `3 × 3` minor of the Catalecticant matrix vanishes together with all first partial
  derivatives along the homogeneous rational normal curve over any commutative ring
  (`catalecticantCubicMinor_eval_normalRational_eq_zero`,
  `pderiv_catalecticantCubicMinor_eval_normalRational_eq_zero`), with rank-cap identity
  `C(k + 2, 3) - C(k - 2, 3) = 2(k - 1)^2 + 2` (`catalecticant_cubic_nrc_rank_cap_identity`).
- `IsProjectiveArc` (bridged to `TruthMines.ArcMatrix.IsArc` via `isProjectiveArc_iff_isArc`),
  `LiesOnProjectiveNRC`, and `CubicHasseJetNullspace`.
- `GL(k, F)` and point-scaling invariance of `IsProjectiveArc`, `LiesOnProjectiveNRC`, and
  `Module.finrank F (CubicHasseJetNullspace v)` (`cubicHasseJetEquiv`,
  `cubicHasseJetNullspace_finrank_projTransform`).
-/

namespace TruthMines.CatalecticantCubicArcRigidity

open MvPolynomial
open scoped Matrix

section CatalecticantCubicMinors

/-- Homogeneous point `(s^{n-1-i} * t^i)` of the projective rational normal curve in `R^n`. -/
def normalRationalHomPoint {R : Type*} [CommRing R] (n : ℕ) (s t : R) (i : Fin n) : R :=
  s ^ (n - 1 - i.1) * t ^ i.1

/-- `3 × 3` Catalecticant / Hankel cubic minor on columns `(a, b, c)` in `MvPolynomial (Fin n) R`. -/
noncomputable def catalecticantCubicMinor {R : Type*} [CommRing R] {n : ℕ}
    (a b c : ℕ) (ha : a + 2 < n) (hb : b + 2 < n) (hc : c + 2 < n) :
    MvPolynomial (Fin n) R :=
  let x00 : MvPolynomial (Fin n) R := X ⟨a, by omega⟩
  let x01 : MvPolynomial (Fin n) R := X ⟨b, by omega⟩
  let x02 : MvPolynomial (Fin n) R := X ⟨c, by omega⟩
  let x10 : MvPolynomial (Fin n) R := X ⟨a + 1, by omega⟩
  let x11 : MvPolynomial (Fin n) R := X ⟨b + 1, by omega⟩
  let x12 : MvPolynomial (Fin n) R := X ⟨c + 1, by omega⟩
  let x20 : MvPolynomial (Fin n) R := X ⟨a + 2, ha⟩
  let x21 : MvPolynomial (Fin n) R := X ⟨b + 2, hb⟩
  let x22 : MvPolynomial (Fin n) R := X ⟨c + 2, hc⟩
  x00 * (x11 * x22 - x12 * x21) -
  x01 * (x10 * x22 - x12 * x20) +
  x02 * (x10 * x21 - x11 * x20)

private lemma normalRationalHom_base {R : Type*} [CommRing R] {n : ℕ} (m : ℕ) (hm : m + 2 < n) (s t : R) :
    normalRationalHomPoint n s t ⟨m, by omega⟩ = s ^ 2 * (s ^ (n - 1 - (m + 2)) * t ^ m) := by
  unfold normalRationalHomPoint
  have h1 : n - 1 - m = (n - 1 - (m + 2)) + 2 := by omega
  rw [h1, pow_add]
  ring

private lemma normalRationalHom_succ {R : Type*} [CommRing R] {n : ℕ} (m : ℕ) (hm : m + 2 < n) (s t : R) :
    normalRationalHomPoint n s t ⟨m + 1, by omega⟩ = s * t * (s ^ (n - 1 - (m + 2)) * t ^ m) := by
  unfold normalRationalHomPoint
  have h1 : n - 1 - (m + 1) = (n - 1 - (m + 2)) + 1 := by omega
  rw [h1, pow_add, pow_succ]
  ring

private lemma normalRationalHom_succ_succ {R : Type*} [CommRing R] {n : ℕ} (m : ℕ) (hm : m + 2 < n) (s t : R) :
    normalRationalHomPoint n s t ⟨m + 2, hm⟩ = t ^ 2 * (s ^ (n - 1 - (m + 2)) * t ^ m) := by
  unfold normalRationalHomPoint
  dsimp only
  rw [pow_add]
  ring

/-- Every `3 × 3` Catalecticant cubic minor vanishes identically at every
homogeneous point `(s, t)` of the rational normal curve, over any commutative ring `R`. -/
theorem catalecticantCubicMinor_eval_normalRational_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (a b c : ℕ) (ha : a + 2 < n) (hb : b + 2 < n) (hc : c + 2 < n) (s t : R) :
    eval (normalRationalHomPoint n s t) (catalecticantCubicMinor a b c ha hb hc) = 0 := by
  unfold catalecticantCubicMinor
  simp only [map_add, map_sub, map_mul, eval_X]
  rw [normalRationalHom_base a ha s t, normalRationalHom_succ a ha s t, normalRationalHom_succ_succ a ha s t]
  rw [normalRationalHom_base b hb s t, normalRationalHom_succ b hb s t, normalRationalHom_succ_succ b hb s t]
  rw [normalRationalHom_base c hc s t, normalRationalHom_succ c hc s t, normalRationalHom_succ_succ c hc s t]
  ring

/-- Every first partial derivative of every `3 × 3` Catalecticant cubic minor
vanishes at every homogeneous point `(s, t)` of the rational normal curve over any `CommRing R`
(characteristic-free, proving Hasse-multiplicity `r ≥ 2` vanishing even in char `2` and `3`). -/
theorem pderiv_catalecticantCubicMinor_eval_normalRational_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (a b c : ℕ) (ha : a + 2 < n) (hb : b + 2 < n) (hc : c + 2 < n)
    (j : Fin n) (s t : R) :
    eval (normalRationalHomPoint n s t) (pderiv j (catalecticantCubicMinor a b c ha hb hc)) = 0 := by
  unfold catalecticantCubicMinor
  simp only [map_add, map_sub, (pderiv j).leibniz, smul_eq_mul, map_mul, eval_X]
  rw [normalRationalHom_base a ha s t, normalRationalHom_succ a ha s t, normalRationalHom_succ_succ a ha s t]
  rw [normalRationalHom_base b hb s t, normalRationalHom_succ b hb s t, normalRationalHom_succ_succ b hb s t]
  rw [normalRationalHom_base c hc s t, normalRationalHom_succ c hc s t, normalRationalHom_succ_succ c hc s t]
  ring

private lemma choose_two_mul_two (m : ℕ) :
    2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
      have hstep : Nat.choose ((k + 2) + 1) 2 = Nat.choose (k + 2) 1 + Nat.choose (k + 2) 2 :=
        Nat.choose_succ_succ (k + 2) 1
      have hk : k + 1 + 2 = (k + 2) + 1 := by omega
      rw [hk, hstep, Nat.choose_one_right, mul_add, ih]
      ring

private lemma choose_three_mul_six_shifted (m : ℕ) :
    6 * Nat.choose (m + 2) 3 = (m + 2) * (m + 1) * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
      have hstep : Nat.choose ((k + 2) + 1) 3 = Nat.choose (k + 2) 2 + Nat.choose (k + 2) 3 :=
        Nat.choose_succ_succ (k + 2) 2
      have hk : k + 1 + 2 = (k + 2) + 1 := by omega
      have h2 := choose_two_mul_two k
      have h6 : 6 * Nat.choose (k + 2) 2 = 3 * (2 * Nat.choose (k + 2) 2) := by ring
      rw [hk, hstep, mul_add, h6, h2, ih]
      ring

/-- Exact NRC pure-cubic Hasse-2 rank cap identity:
`C(k + 2, 3) - C(k - 2, 3) = 2 * (k - 1)^2 + 2` for every dimension `k ≥ 4`. -/
theorem catalecticant_cubic_nrc_rank_cap_identity (k : ℕ) (hk : 4 ≤ k) :
    Nat.choose (k + 2) 3 - Nat.choose (k - 2) 3 = 2 * (k - 1) ^ 2 + 2 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 4 := ⟨k - 4, by omega⟩
  simp only [show d + 4 - 2 = d + 2 by omega,
             show d + 4 - 1 = d + 3 by omega]
  have h1 := choose_three_mul_six_shifted (d + 4)
  have h2 := choose_three_mul_six_shifted d
  have hpoly : 6 * Nat.choose (d + 2) 3 + 6 * (2 * (d + 3) ^ 2 + 2) =
      6 * Nat.choose ((d + 4) + 2) 3 := by
    rw [h1, h2]
    ring
  have hmul : 6 * (Nat.choose (d + 2) 3 + (2 * (d + 3) ^ 2 + 2)) =
      6 * Nat.choose ((d + 4) + 2) 3 := by
    linarith
  have hsum : Nat.choose (d + 2) 3 + (2 * (d + 3) ^ 2 + 2) =
      Nat.choose ((d + 4) + 2) 3 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) hmul
  omega

end CatalecticantCubicMinors

/-- An `m`-tuple of vectors `v : Fin m → Fin k → F` is a projective arc in `PG(k - 1, F)` if
every `k`-element injection `ι : Fin k ↪ Fin m` yields a nonsingular `k × k` matrix. -/
def IsProjectiveArc {F : Type*} [CommRing F] {m k : ℕ} (v : Fin m → Fin k → F) : Prop :=
  ∀ ι : Fin k ↪ Fin m, IsUnit (Matrix.det (fun r c : Fin k => v (ι r) c))

/-- `v : Fin m → Fin k → F` lies projectively on a normal rational curve in `PG(k - 1, F)` if
there exist `g ∈ GL(k, F)`, nonzero scalars `c_i ∈ Fˣ`, and homogeneous parameters `(s_i, t_i)`
not both zero such that `v_i = c_i • g (normalRationalHomPoint k s_i t_i)`. -/
def LiesOnProjectiveNRC {F : Type*} [Field F] {m k : ℕ} (v : Fin m → Fin k → F) : Prop :=
  ∃ (g : Matrix.GeneralLinearGroup (Fin k) F) (c : Fin m → Fˣ) (s t : Fin m → F),
    (∀ i : Fin m, s i ≠ 0 ∨ t i ≠ 0) ∧
    ∀ i : Fin m, v i = (c i : F) • Matrix.mulVec g.1 (normalRationalHomPoint k (s i) (t i))

/-- Submodule of homogeneous cubic polynomials `P ∈ F[X_0, …, X_{k-1}]_3` vanishing together with
all first partial derivatives at every point of `v : Fin m → Fin k → F` (Hasse jet order `r = 2`). -/
noncomputable def CubicHasseJetNullspace {F : Type*} [Field F] {m k : ℕ}
    (v : Fin m → Fin k → F) : Submodule F (MvPolynomial (Fin k) F) where
  carrier := {P | P ∈ homogeneousSubmodule (Fin k) F 3 ∧
    ∀ i : Fin m, eval (v i) P = 0 ∧ ∀ j : Fin k, eval (v i) (pderiv j P) = 0}
  add_mem' := by
    intro P Q hP hQ
    refine ⟨(homogeneousSubmodule (Fin k) F 3).add_mem hP.1 hQ.1, fun i => ⟨?_, fun j => ?_⟩⟩
    · simp [(hP.2 i).1, (hQ.2 i).1]
    · simp [(hP.2 i).2 j, (hQ.2 i).2 j]
  zero_mem' := by
    refine ⟨(homogeneousSubmodule (Fin k) F 3).zero_mem, fun _ => ⟨by simp, fun _ => by simp⟩⟩
  smul_mem' := by
    intro c P hP
    refine ⟨(homogeneousSubmodule (Fin k) F 3).smul_mem c hP.1, fun i => ⟨?_, fun j => ?_⟩⟩
    · rw [smul_eq_C_mul, map_mul, eval_C, (hP.2 i).1, mul_zero]
    · rw [smul_eq_C_mul, (pderiv j).leibniz (C c) P, smul_eq_mul, smul_eq_mul,
          pderiv_C, mul_zero, add_zero, map_mul, eval_C, (hP.2 i).2 j, mul_zero]

section ArcMatrixBridge

/-- Homogeneous normal rational curve coordinates agree with `Matrix.rectVandermonde` after
swapping the homogeneous parameter order. -/
theorem normalRationalHomPoint_eq_rectVandermonde {R : Type*} [CommRing R] {m n : ℕ}
    (s t : Fin m → R) (i : Fin m) (j : Fin n) :
    normalRationalHomPoint n (s i) (t i) j = Matrix.rectVandermonde t s n i j := by
  simp only [normalRationalHomPoint, Matrix.rectVandermonde_apply, Fin.val_rev]
  rw [show n - 1 - (j : ℕ) = n - ((j : ℕ) + 1) by omega, mul_comm]

/-- Equivalence between `IsProjectiveArc` over a field and `TruthMines.ArcMatrix.IsArc` when
`k ≤ m`. -/
theorem isProjectiveArc_iff_isArc {F : Type*} [Field F] {m k : ℕ} (hk : k ≤ m)
    (v : Matrix (Fin m) (Fin k) F) :
    IsProjectiveArc v ↔ TruthMines.ArcMatrix.IsArc v := by
  constructor
  · intro hv
    exact ⟨hk, fun ι => (hv ι).ne_zero⟩
  · rintro ⟨_, hv⟩ ι
    exact (isUnit_iff_ne_zero).mpr (hv ι)

end ArcMatrixBridge

lemma finrank_le_of_injective_finite {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Module.Finite K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) :
    Module.finrank K V ≤ Module.finrank K W :=
  LinearMap.finrank_le_finrank_of_injective hf

open scoped Matrix

lemma pi_single_one_ne {F : Type*} [Zero F] [One F] {k : ℕ} {i j : Fin k} (h : j ≠ i) :
    (Pi.single i (1 : F) : Fin k → F) j = 0 := by
  simp [h]

lemma pi_single_one_same {F : Type*} [Zero F] [One F] {k : ℕ} (i : Fin k) :
    (Pi.single i (1 : F) : Fin k → F) i = 1 := by
  simp

lemma matrix_det_eq_zero_iff_exists_mulVec {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    M.det = 0 ↔ ∃ x : Fin n → F, x ≠ 0 ∧ Matrix.mulVec M x = 0 := by
  classical
  constructor
  · intro hdet0
    by_contra hno
    have hinj : Function.Injective (Matrix.mulVecLin M) := by
      intro x y hxy
      have hsub : Matrix.mulVec M (x - y) = 0 := by
        have := congrArg (fun v => v) (sub_eq_zero.mpr hxy)
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub] using this
      by_contra hne
      exact hno ⟨x - y, sub_ne_zero.mpr hne, hsub⟩
    have hrange_eq : Module.finrank F (LinearMap.range (Matrix.mulVecLin M)) =
        Module.finrank F (Fin n → F) := LinearMap.finrank_range_of_inj hinj
    have htop : LinearMap.range (Matrix.mulVecLin M) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hrange_eq
    have hsurj : Function.Surjective (Matrix.mulVecLin M) := by
      intro b
      have hb : b ∈ LinearMap.range (Matrix.mulVecLin M) := htop ▸ Submodule.mem_top
      exact LinearMap.mem_range.mp hb
    let B : Matrix (Fin n) (Fin n) F := fun i j => (hsurj (Pi.single j 1)).choose i
    have hMB : M * B = 1 := by
      ext i j
      have hj := congrFun (hsurj (Pi.single j 1)).choose_spec i
      change Matrix.mulVec M (fun r => B r j) i = (1 : Matrix (Fin n) (Fin n) F) i j
      rw [show (fun r => B r j) = (hsurj (Pi.single j 1)).choose from rfl]
      change (Matrix.mulVecLin M (hsurj (Pi.single j 1)).choose) i = _
      rw [hj]
      by_cases hij : i = j
      · subst hij; simp
      · rw [pi_single_one_ne hij, Matrix.one_apply_ne hij]
    have hdet1 : (M * B).det = 1 := by rw [hMB, Matrix.det_one]
    rw [Matrix.det_mul, hdet0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  · rintro ⟨x, hx_nz, hMx⟩
    by_contra hdet_nz
    have hunit : IsUnit M.det := (isUnit_iff_ne_zero).mpr hdet_nz
    let g : Matrix.GeneralLinearGroup (Fin n) F := ((Matrix.isUnit_iff_isUnit_det M).mpr hunit).unit
    have hgx : Matrix.mulVec (g⁻¹).1 (Matrix.mulVec g.1 x) = 0 := by
      change Matrix.mulVec (g⁻¹).1 (Matrix.mulVec M x) = 0
      rw [hMx, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec] at hgx
    have hginv : (g⁻¹).1 * g.1 = 1 := by simp
    rw [hginv, Matrix.one_mulVec] at hgx
    exact hx_nz hgx


/-- Linear change of polynomial variables `X_j ↦ ∑ l, A_{j,l} X_l`. -/
noncomputable def polyLinearMap {F : Type*} [CommRing F] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) F) : MvPolynomial (Fin k) F →ₐ[F] MvPolynomial (Fin k) F :=
  aeval (fun j : Fin k => ∑ l : Fin k, C (A j l) * X l)

lemma polyLinearMap_X {F : Type*} [CommRing F] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) F) (j : Fin k) :
    polyLinearMap A (X j) = ∑ l : Fin k, C (A j l) * X l := by
  simp [polyLinearMap]

lemma polyLinearMap_C {F : Type*} [CommRing F] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) F) (a : F) :
    polyLinearMap A (C a) = C a := by
  simp [polyLinearMap]

lemma polyLinearMap_comp {F : Type*} [CommRing F] {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) F) (P : MvPolynomial (Fin k) F) :
    polyLinearMap B (polyLinearMap A P) = polyLinearMap (A * B) P := by
  revert P
  suffices h : (polyLinearMap B).comp (polyLinearMap A) = polyLinearMap (A * B) from
    fun P => AlgHom.congr_fun h P
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, polyLinearMap_X, map_sum, map_mul, polyLinearMap_C, Matrix.mul_apply]
  simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, ← map_sum]

lemma polyLinearMap_one {F : Type*} [CommRing F] {k : ℕ} (P : MvPolynomial (Fin k) F) :
    polyLinearMap (1 : Matrix (Fin k) (Fin k) F) P = P := by
  revert P
  suffices h : polyLinearMap (1 : Matrix (Fin k) (Fin k) F) = AlgHom.id F _ from
    fun P => AlgHom.congr_fun h P
  apply MvPolynomial.algHom_ext
  intro j
  simp [polyLinearMap_X, Matrix.one_apply]

lemma eval_polyLinearMap {F : Type*} [CommRing F] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) F) (w : Fin k → F) (P : MvPolynomial (Fin k) F) :
    eval w (polyLinearMap A P) = eval (Matrix.mulVec A w) P := by
  change (aeval w) (polyLinearMap A P) = (aeval (Matrix.mulVec A w)) P
  revert P
  suffices h : (aeval w).comp (polyLinearMap A) = aeval (Matrix.mulVec A w) from
    fun P => AlgHom.congr_fun h P
  apply MvPolynomial.algHom_ext
  intro j
  simp [polyLinearMap_X, Matrix.mulVec, dotProduct]

lemma pderiv_polyLinearMap {F : Type*} [CommRing F] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) F) (l : Fin k) (P : MvPolynomial (Fin k) F) :
    pderiv l (polyLinearMap A P) = ∑ j : Fin k, C (A j l) * polyLinearMap A (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q ihP ihQ =>
      simp only [map_add, ihP, ihQ, ← Finset.sum_add_distrib, mul_add]
  | mul_X P m ih =>
      rw [map_mul, (pderiv l).leibniz (polyLinearMap A P) (polyLinearMap A (X m)),
          smul_eq_mul, smul_eq_mul, ih]
      have hXm : pderiv l (polyLinearMap A (X m)) = C (A m l) := by
        rw [polyLinearMap_X, map_sum]
        have hterm : ∀ u : Fin k, pderiv l (C (A m u) * X u) = if u = l then C (A m l) else 0 := by
          intro u
          rw [(pderiv l).leibniz (C (A m u)) (X u), smul_eq_mul, smul_eq_mul,
              pderiv_C, mul_zero, add_zero, pderiv_X]
          by_cases hul : u = l
          · subst hul; simp
          · simp [hul]
        simp_rw [hterm]; simp
      rw [hXm]
      have rhs_eq : ∀ j : Fin k,
          C (A j l) * polyLinearMap A (pderiv j (P * X m)) =
          polyLinearMap A (X m) * (C (A j l) * polyLinearMap A (pderiv j P)) +
          (if m = j then polyLinearMap A P * C (A m l) else 0) := by
        intro j
        rw [(pderiv j).leibniz P (X m), smul_eq_mul, smul_eq_mul, pderiv_X,
            map_add, map_mul]
        by_cases hmj : m = j
        · subst hmj; simp; ring
        · simp [hmj]; ring
      simp_rw [rhs_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [add_comm]

lemma isHomogeneous_linearForm {F : Type*} [CommRing F] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) F) (j : Fin k) :
    (∑ l : Fin k, C (A j l) * X l).IsHomogeneous 1 := by
  rw [← mem_homogeneousSubmodule]
  apply Submodule.sum_mem
  intro l _
  rw [mem_homogeneousSubmodule]
  simpa using (isHomogeneous_C (Fin k) (A j l)).mul (isHomogeneous_X F l)

lemma isHomogeneous_polyLinearMap {F : Type*} [CommRing F] {k n : ℕ}
    (A : Matrix (Fin k) (Fin k) F) {P : MvPolynomial (Fin k) F} (hP : P.IsHomogeneous n) :
    (polyLinearMap A P).IsHomogeneous n := by
  rw [P.as_sum, map_sum, ← mem_homogeneousSubmodule]
  apply Submodule.sum_mem
  intro d hd
  rw [mem_homogeneousSubmodule]
  have hdeg : ∑ i : Fin k, d i = n := by
    have hd' := hP (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd'
  have hmon : polyLinearMap A (monomial d (P.coeff d)) =
      C (P.coeff d) * ∏ i : Fin k, (∑ l : Fin k, C (A i l) * X l) ^ (d i) := by
    simp [polyLinearMap, aeval_monomial, Finsupp.prod_fintype]
  rw [hmon, ← hdeg, ← zero_add (∑ i : Fin k, d i)]
  refine (isHomogeneous_C _ _).mul ?_
  have hprod : ∀ s : Finset (Fin k),
      (∏ i ∈ s, (∑ l : Fin k, C (A i l) * X l) ^ (d i)).IsHomogeneous (∑ i ∈ s, d i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using isHomogeneous_one (Fin k) F
    | cons a s has ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        have hpow : ((∑ l : Fin k, C (A a l) * X l) ^ (d a)).IsHomogeneous (1 * d a) :=
          (isHomogeneous_linearForm A a).pow (d a)
        rw [one_mul] at hpow
        exact hpow.mul ih
  exact hprod Finset.univ

lemma eval_smul_of_isHomogeneous {F : Type*} [CommRing F] {k n : ℕ}
    {P : MvPolynomial (Fin k) F} (hP : P.IsHomogeneous n) (c : F) (w : Fin k → F) :
    eval (c • w) P = c ^ n * eval w P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin k, d i = n := by
    have hd' := hP (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd'
  rw [eval_monomial, eval_monomial]
  have hp1 : (d.prod fun i e => (c • w) i ^ e) = ∏ i : Fin k, (c ^ (d i) * w i ^ (d i)) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_pow]
  have hp2 : (d.prod fun i e => w i ^ e) = ∏ i : Fin k, w i ^ (d i) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hp1, hp2, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

lemma isHomogeneous_pderiv_of_succ {F : Type*} [CommRing F] {k n : ℕ}
    {P : MvPolynomial (Fin k) F} (hP : P.IsHomogeneous (n + 1)) (j : Fin k) :
    (pderiv j P).IsHomogeneous n := by
  intro d hd
  rw [coeff_pderiv] at hd
  have hne : P.coeff (d + Finsupp.single j 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hd; exact hd rfl
  have hsum := hP hne
  rw [map_add] at hsum
  have hs1 : Finsupp.weight (1 : Fin k → ℕ) (Finsupp.single j 1) = 1 := by
    simp [Finsupp.weight_apply]
  rw [hs1] at hsum; omega

/-- Pointwise projective transformation `v' i = c_i • (g * v_i)`. -/
def projTransform {F : Type*} [Field F] {m k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin k) F) (c : Fin m → Fˣ)
    (v : Fin m → Fin k → F) : Fin m → Fin k → F :=
  fun i => (c i : F) • Matrix.mulVec g.1 (v i)

lemma projTransform_inv {F : Type*} [Field F] {m k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin k) F) (c : Fin m → Fˣ)
    (v : Fin m → Fin k → F) :
    projTransform g⁻¹ (fun i => (c i)⁻¹) (projTransform g c v) = v := by
  funext i j
  simp only [projTransform]
  have hmv : Matrix.mulVec (g⁻¹).1 ((c i : F) • Matrix.mulVec g.1 (v i)) =
      (c i : F) • Matrix.mulVec ((g⁻¹).1 * g.1) (v i) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [hmv]
  have hg : (g⁻¹).1 * g.1 = 1 := by exact Matrix.GeneralLinearGroup.coe_mul (g⁻¹) g ▸ by simp
  rw [hg, Matrix.one_mulVec, smul_smul]; simp

theorem isProjectiveArc_projTransform {F : Type*} [Field F] {m k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin k) F) (c : Fin m → Fˣ)
    {v : Fin m → Fin k → F} (hv : IsProjectiveArc v) :
    IsProjectiveArc (projTransform g c v) := by
  intro ι
  let A : Matrix (Fin k) (Fin k) F := g.1
  let M : Matrix (Fin k) (Fin k) F := fun r s => v (ι r) s
  let M' : Matrix (Fin k) (Fin k) F := fun r s => projTransform g c v (ι r) s
  have hmat : M' = Matrix.diagonal (fun r => (c (ι r) : F)) * M * Aᵀ := by
    ext r s
    change (c (ι r) : F) * (∑ l : Fin k, A s l * v (ι r) l) =
      ∑ u : Fin k, (∑ b : Fin k, Matrix.diagonal (fun r => (c (ι r) : F)) r b * M b u) * A s u
    have hdiag : ∀ u : Fin k,
        (∑ b : Fin k, Matrix.diagonal (fun r => (c (ι r) : F)) r b * M b u) =
        (c (ι r) : F) * v (ι r) u := by
      intro u
      rw [Finset.sum_eq_single r]
      · simp [M]
      · intro b _ hbr; rw [Matrix.diagonal_apply_ne _ hbr.symm, zero_mul]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    simp_rw [hdiag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  change IsUnit M'.det
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  refine IsUnit.mul (IsUnit.mul ?_ (hv ι)) ?_
  · rw [isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => Units.ne_zero (c (ι r))
  · exact (Matrix.isUnit_iff_isUnit_det A).mp g.isUnit

theorem liesOnProjectiveNRC_projTransform {F : Type*} [Field F] {m k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin k) F) (c : Fin m → Fˣ)
    {v : Fin m → Fin k → F} (hv : LiesOnProjectiveNRC v) :
    LiesOnProjectiveNRC (projTransform g c v) := by
  rcases hv with ⟨g₀, c₀, s, t, hst, heq⟩
  refine ⟨g * g₀, fun i => c i * c₀ i, s, t, hst, fun i => ?_⟩
  rw [projTransform, heq i, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul, Units.val_mul]
  rfl

theorem liesOnProjectiveNRC_iff_projTransform {F : Type*} [Field F] {m k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin k) F) (c : Fin m → Fˣ)
    (v : Fin m → Fin k → F) :
    LiesOnProjectiveNRC (projTransform g c v) ↔ LiesOnProjectiveNRC v := by
  constructor
  · intro h
    have := liesOnProjectiveNRC_projTransform g⁻¹ (fun i => (c i)⁻¹) h
    simpa only [projTransform_inv] using this
  · exact liesOnProjectiveNRC_projTransform g c

lemma mem_cubicHasseJet_polyLinearMap {F : Type*} [Field F] {m k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin k) F) (c : Fin m → Fˣ)
    (v : Fin m → Fin k → F) {P : MvPolynomial (Fin k) F}
    (hP : P ∈ CubicHasseJetNullspace (projTransform g c v)) :
    polyLinearMap g.1 P ∈ CubicHasseJetNullspace v := by
  have hPhom : P.IsHomogeneous 3 := (mem_homogeneousSubmodule 3 P).mp hP.1
  refine ⟨(mem_homogeneousSubmodule 3 _).mpr (isHomogeneous_polyLinearMap g.1 hPhom), fun i => ?_⟩
  have hval := (hP.2 i).1
  rw [projTransform, eval_smul_of_isHomogeneous hPhom] at hval
  have hc3 : (c i : F) ^ 3 ≠ 0 := pow_ne_zero 3 (Units.ne_zero (c i))
  have hev0 : eval (Matrix.mulVec g.1 (v i)) P = 0 :=
    (mul_eq_zero.mp hval).resolve_left hc3
  refine ⟨by rw [eval_polyLinearMap, hev0], fun l => ?_⟩
  rw [pderiv_polyLinearMap, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_mul, eval_C, eval_polyLinearMap]
  have hpj_hom : (pderiv j P).IsHomogeneous 2 := isHomogeneous_pderiv_of_succ hPhom j
  have hdval := (hP.2 i).2 j
  rw [projTransform, eval_smul_of_isHomogeneous hpj_hom] at hdval
  have hc2 : (c i : F) ^ 2 ≠ 0 := pow_ne_zero 2 (Units.ne_zero (c i))
  have hdj0 : eval (Matrix.mulVec g.1 (v i)) (pderiv j P) = 0 :=
    (mul_eq_zero.mp hdval).resolve_left hc2
  rw [hdj0, mul_zero]

/-- `GL(k, F)` and point-scaling linear equivalence of `CubicHasseJetNullspace`. -/
noncomputable def cubicHasseJetEquiv {F : Type*} [Field F] {m k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin k) F) (c : Fin m → Fˣ)
    (v : Fin m → Fin k → F) :
    CubicHasseJetNullspace (projTransform g c v) ≃ₗ[F] CubicHasseJetNullspace v where
  toFun P := ⟨polyLinearMap g.1 P.1, mem_cubicHasseJet_polyLinearMap g c v P.2⟩
  map_add' P Q := by ext; simp
  map_smul' r P := by ext; simp
  invFun Q := ⟨polyLinearMap (g⁻¹).1 Q.1, by
    have hQ' : Q.1 ∈ CubicHasseJetNullspace
        (projTransform g⁻¹ (fun i => (c i)⁻¹) (projTransform g c v)) := by
      simpa only [projTransform_inv] using Q.2
    exact mem_cubicHasseJet_polyLinearMap g⁻¹ (fun i => (c i)⁻¹) (projTransform g c v) hQ'⟩
  left_inv P := by
    ext1; dsimp; rw [polyLinearMap_comp]
    have hg : g.1 * (g⁻¹).1 = 1 := by simp
    rw [hg, polyLinearMap_one]
  right_inv Q := by
    ext1; dsimp; rw [polyLinearMap_comp]
    have hg : (g⁻¹).1 * g.1 = 1 := by simp
    rw [hg, polyLinearMap_one]

theorem cubicHasseJetNullspace_finrank_projTransform {F : Type*} [Field F] {m k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin k) F) (c : Fin m → Fˣ)
    (v : Fin m → Fin k → F) :
    Module.finrank F (CubicHasseJetNullspace (projTransform g c v)) =
    Module.finrank F (CubicHasseJetNullspace v) :=
  (cubicHasseJetEquiv g c v).finrank_eq

end TruthMines.CatalecticantCubicArcRigidity
