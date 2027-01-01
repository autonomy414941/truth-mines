/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.Basic
public import TruthMines.Core.LinearAlgebra.HermitianVariational.InterlacingWeyl
public import TruthMines.Core.LinearAlgebra.HermitianVariational.KyFan
public import TruthMines.Core.LinearAlgebra.Majorization.SchurHorn

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ky Fan Majorization, Lidskii–Wielandt Theorem, and Hoffman–Wielandt Inequality

This module establishes the central eigenvalue majorization and perturbation inequalities for
symmetric linear operators on finite-dimensional inner product spaces over `𝕜 ∈ {ℝ, ℂ}`
(`[RCLike 𝕜]`), Hermitian matrices, and normal complex matrices:

* **Ky Fan Majorization** (`kyFan_majorization`, `matrix_kyFan_majorization`):
  `λ(A + B) ≺ λ(A) + λ(B)` (with eigenvalues aligned in the same order), derived from
  `HermitianVariational.kyFan_sum_top_subadditive` and
  `HermitianVariational.trace_eq_sum_sortedEigenvalues`.
* **Lidskii–Wielandt Eigenvalue Majorization Theorem** (`lidskii_wielandt_subset_sum`,
  `lidskii_majorization`, `lidskii_sub_majorization`, and matrix versions):
  for any subset `I` of `k` eigenvalue indices,
  `∑ i ∈ I, (λ_i(A + B) - λ_i(A)) ≤ ∑_{j < k} λ_{n - 1 - j}(B)`,
  so `λ(A + B) - λ(A) ≺ λ(B)` and `λ(A) - λ(B) ≺ λ(A - B)`.
  Proved via Bhatia's spectral positive/negative split of `B - λ_{n - k}(B) • I` combined with
  `HermitianVariational.weyl_monotone`, `HermitianVariational.sortedEigenvalues_add_smul_id`, and
  `HermitianVariational.trace_eq_sum_sortedEigenvalues`.
* **Symmetric Convex and Schatten `p`-Norm Perturbation Bounds** (`lidskii_convex_perturbation_le`,
  `schatten_p_perturbation_le`, and matrix versions):
  by Karamata's inequality (`sum_convex_le_of_isMajorizedBy`),
  `∑ i, f (λ_i(A) - λ_i(B)) ≤ ∑ i, f (λ_i(A - B))` for every convex `f : ℝ → ℝ`, and
  `∑ i, |λ_i(A) - λ_i(B)| ^ p ≤ ∑ i, |λ_i(A - B)| ^ p` for every `1 ≤ p`.
* **Hermitian Hoffman–Wielandt Inequality** (`hoffman_wielandt_hermitian`,
  `matrix_hoffman_wielandt_hermitian`):
  `∑ i, (λ_i(A) - λ_i(B)) ^ 2 ≤ ∑ i, (λ_i(A - B)) ^ 2 = ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2`.
* **Normal Spectral Theorem over `ℂ` and Normal Hoffman–Wielandt Theorem**
  (`normal_exists_unitary_diagonalization`, `hoffman_wielandt_unitarily_diagonalizable`,
  `hoffman_wielandt_normal`):
  every normal matrix `A : Matrix n n ℂ` is unitarily diagonalizable, and for any two normal
  matrices `A, B : Matrix n n ℂ` with eigenvalues `α, β : n → ℂ`, there exists a permutation
  `σ : Equiv.Perm n` such that
  `∑ i, ‖α i - β (σ i)‖ ^ 2 ≤ ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2` (proved via Birkhoff–von Neumann
  `exists_eq_sum_perm_of_mem_doublyStochastic` applied to `unitaryStochastic (star U * V)`).

## References

* V. B. Lidskii, "The proper values of the sum and product of symmetric matrices",
  *Dokl. Akad. Nauk SSSR* **75** (1950), 769–772.
* H. Wielandt, "An extremum property of sums of eigenvalues",
  *Proc. Amer. Math. Soc.* **6** (1955), 106–110.
* A. J. Hoffman and H. W. Wielandt, "The variation of the spectrum of a normal matrix",
  *Duke Math. J.* **20** (1953), 37–39.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  Theorems III.4.1, III.4.4, and VI.4.1.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  Theorems 4.3.47 and 6.3.5.
-/

set_option autoImplicit false

open Finset Matrix
open scoped InnerProductSpace Matrix

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.Majorization

open TruthMines.Core.LinearAlgebra.HermitianVariational

section OperatorLidskii

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Helper: sum of `sortedEigenvalues hT` equals `RCLike.re (LinearMap.trace 𝕜 E T)`. -/
private lemma sum_sortedEigenvalues_eq_re_trace {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    ∑ i, sortedEigenvalues hT i = RCLike.re (LinearMap.trace 𝕜 E T) := by
  have h := congrArg RCLike.re (trace_eq_sum_sortedEigenvalues hT)
  rw [map_sum] at h
  simpa using h.symm

/-- **Ky Fan Majorization for Symmetric Operators** (Ky Fan 1949; Bhatia §III.4;
Horn–Johnson §4.3):
`λ(A + B) ≺ λ(A) + λ(B)`, with eigenvalues listed in nondecreasing order. -/
theorem kyFan_majorization {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    IsMajorizedBy (sortedEigenvalues (hA.add hB))
      (sortedEigenvalues hA + sortedEigenvalues hB) := by
  have hmono_AB : Monotone (sortedEigenvalues (hA.add hB)) := sortedEigenvalues_monotone (hA.add hB)
  have hmono_sum : Monotone (sortedEigenvalues hA + sortedEigenvalues hB) :=
    (sortedEigenvalues_monotone hA).add (sortedEigenvalues_monotone hB)
  constructor
  · intro k hk
    have hk' : k ≤ Module.finrank 𝕜 E := by simpa using hk
    have htop := kyFan_sum_top_subadditive hA hB hk'
    have hLHS :
        ∑ i : Fin k, sortDesc (sortedEigenvalues (hA.add hB)) ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
          ∑ i : Fin k, sortedEigenvalues (hA.add hB)
            ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sortDesc_eq_rev_of_monotone hmono_AB]
      congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
    have hRHS :
        ∑ i : Fin k, sortDesc (sortedEigenvalues hA + sortedEigenvalues hB)
            ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
          (∑ i : Fin k, sortedEigenvalues hA
              ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩) +
            ∑ i : Fin k, sortedEigenvalues hB
              ⟨Module.finrank 𝕜 E - 1 - i.val, by have := i.isLt; omega⟩ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sortDesc_eq_rev_of_monotone hmono_sum]
      simp only [Pi.add_apply]
      congr 2 <;> (apply Fin.ext; simp [Fin.val_rev]; omega)
    rw [hLHS, hRHS]
    exact htop
  · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_sortedEigenvalues_eq_re_trace,
      map_add]

/-- Spectral diagonal operator `x ↦ ∑ r, f (λ_r(T)) • ⟪b_r, x⟫ b_r` associated to a symmetric
operator `T` and real function `f : ℝ → ℝ`. -/
private noncomputable def spectralFuncOp {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (f : ℝ → ℝ) :
    E →ₗ[𝕜] E where
  toFun x :=
    ∑ r : Fin (Module.finrank 𝕜 E),
      ((f (sortedEigenvalues hT r) : ℝ) : 𝕜) •
        ((sortedEigenvectorBasis hT).repr x r • sortedEigenvectorBasis hT r)
  map_add' x y := by
    simp only [map_add, PiLp.add_apply, add_smul, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    ring

private lemma spectralFuncOp_apply {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (f : ℝ → ℝ) (x : E) :
    spectralFuncOp hT f x =
      ∑ r : Fin (Module.finrank 𝕜 E),
        ((f (sortedEigenvalues hT r) : ℝ) : 𝕜) •
          ((sortedEigenvectorBasis hT).repr x r • sortedEigenvectorBasis hT r) :=
  rfl

private lemma spectralFuncOp_basis {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (f : ℝ → ℝ)
    (j : Fin (Module.finrank 𝕜 E)) :
    spectralFuncOp hT f (sortedEigenvectorBasis hT j) =
      ((f (sortedEigenvalues hT j) : ℝ) : 𝕜) • sortedEigenvectorBasis hT j := by
  rw [spectralFuncOp_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hrj
    simp [hrj]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma spectralFuncOp_isSymmetric {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (f : ℝ → ℝ) :
    (spectralFuncOp hT f).IsSymmetric := by
  let b := sortedEigenvectorBasis hT
  intro x y
  rw [← b.sum_repr' x, ← b.sum_repr' y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spectralFuncOp_basis hT f j, spectralFuncOp_basis hT f i, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_ofReal]
  by_cases hij : j = i
  · subst hij; ring
  · rw [b.orthonormal.2 hij]; simp

private lemma spectralFuncOp_psd {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {f : ℝ → ℝ}
    (hf : ∀ u, 0 ≤ f u) (x : E) :
    0 ≤ RCLike.re ⟪x, spectralFuncOp hT f x⟫_𝕜 := by
  let b := sortedEigenvectorBasis hT
  have hinner :
      ⟪x, spectralFuncOp hT f x⟫_𝕜 =
        ∑ r, ((f (sortedEigenvalues hT r) : ℝ) : 𝕜) *
          (starRingEnd 𝕜 (b.repr x r) * b.repr x r) := by
    rw [spectralFuncOp_apply, inner_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_smul_right, inner_smul_right]
    have hconj : ⟪x, b r⟫_𝕜 = starRingEnd 𝕜 (b.repr x r) := by
      rw [← inner_conj_symm, b.repr_apply_apply]
    change _ * ((b.repr x r) * ⟪x, b r⟫_𝕜) = _
    rw [hconj]
    ring
  rw [hinner, map_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  have hconj : starRingEnd 𝕜 (b.repr x r) * b.repr x r = ((‖b.repr x r‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.conj_mul]
    norm_cast
  rw [hconj, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  exact mul_nonneg (hf _) (sq_nonneg _)

/-- **Lidskii–Wielandt Subset-Sum Inequality for Symmetric Operators**
(Lidskii 1950; Wielandt 1955; Bhatia Theorem III.4.1 & §III.4; Horn–Johnson Theorem 4.3.47):
for any subset `I` of eigenvalue indices, the sum of eigenvalue increments `λ_i(A + B) - λ_i(A)`
over `i ∈ I` is at most the sum of the `I.card` largest eigenvalues of `B`. -/
theorem lidskii_wielandt_subset_sum {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (I : Finset (Fin (Module.finrank 𝕜 E))) :
    ∑ i ∈ I, (sortedEigenvalues (hA.add hB) i - sortedEigenvalues hA i) ≤
      ∑ j : Fin I.card, sortedEigenvalues hB
        ⟨Module.finrank 𝕜 E - 1 - j.val, by
          have := j.isLt
          have hcard : I.card ≤ Module.finrank 𝕜 E := by simpa using Finset.card_le_univ I
          omega⟩ := by
  let n := Module.finrank 𝕜 E
  have hI_le : I.card ≤ n := by simpa using Finset.card_le_univ I
  rcases Nat.eq_zero_or_pos I.card with hcard0 | hcard_pos
  · have hI_empty : I = ∅ := Finset.card_eq_zero.mp hcard0
    subst hI_empty
    rw [Finset.sum_empty, Finset.sum_eq_zero]
    intro j _
    exact (Nat.not_lt_zero j.val (by simpa using j.isLt)).elim
  let μ : ℝ := sortedEigenvalues hB ⟨n - I.card, by omega⟩
  let B' : E →ₗ[𝕜] E := B + ((-μ : ℝ) : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E)
  have hB' : B'.IsSymmetric := by
    refine hB.add ?_
    intro x y
    simp [inner_smul_left, inner_smul_right]
  have hB'_eig : ∀ r : Fin n, sortedEigenvalues hB' r = sortedEigenvalues hB r - μ := by
    intro r
    have h := sortedEigenvalues_add_smul_id hB (-μ) r
    linarith
  have hAB'_eq : A + B' = (A + B) + ((-μ : ℝ) : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E) := by
    ext x; simp [B', add_assoc]
  have hAB'_eig : ∀ r : Fin n,
      sortedEigenvalues (hA.add hB') r = sortedEigenvalues (hA.add hB) r - μ := by
    intro r
    have hshift :
        ((A + B) + ((-μ : ℝ) : 𝕜) • (LinearMap.id : E →ₗ[𝕜] E)).IsSymmetric := by
      refine (hA.add hB).add ?_
      intro x y
      simp [inner_smul_left, inner_smul_right]
    have hchar : sortedEigenvalues (hA.add hB') r = sortedEigenvalues hshift r :=
      sortedEigenvalues_eq_of_charpoly_eq hshift (hA.add hB') rfl (by rw [hAB'_eq]) r
    rw [hchar]
    have h := sortedEigenvalues_add_smul_id (hA.add hB) (-μ) r
    linarith
  let Bpos : E →ₗ[𝕜] E := spectralFuncOp hB' (fun u => max u 0)
  let Bneg : E →ₗ[𝕜] E := spectralFuncOp hB' (fun u => max (-u) 0)
  have hBpos_sym : Bpos.IsSymmetric := spectralFuncOp_isSymmetric hB' _
  have hBneg_sym : Bneg.IsSymmetric := spectralFuncOp_isSymmetric hB' _
  have hBpos_psd : ∀ x, 0 ≤ RCLike.re ⟪x, Bpos x⟫_𝕜 :=
    spectralFuncOp_psd hB' (fun _ => le_max_right _ _)
  have hBneg_psd : ∀ x, 0 ≤ RCLike.re ⟪x, Bneg x⟫_𝕜 :=
    spectralFuncOp_psd hB' (fun _ => le_max_right _ _)
  have hsplit : B' + Bneg = Bpos := by
    let b := sortedEigenvectorBasis hB'
    refine b.toBasis.ext fun r => ?_
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.add_apply]
    rw [apply_sortedEigenvectorBasis hB' r, spectralFuncOp_basis hB' _ r,
      spectralFuncOp_basis hB' _ r, ← add_smul]
    congr 1
    rw [← RCLike.ofReal_add]
    congr 1
    rcases le_total 0 (sortedEigenvalues hB' r) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  have hABpos_eq : (A + B') + Bneg = A + Bpos := by
    rw [add_assoc, hsplit]
  have hle1 : ∀ i : Fin n,
      sortedEigenvalues (hA.add hB') i ≤ sortedEigenvalues (hA.add hBpos_sym) i := by
    intro i
    have hw := weyl_monotone (hA.add hB') hBneg_sym hBneg_psd i
    have hchar :
        sortedEigenvalues ((hA.add hB').add hBneg_sym) i =
          sortedEigenvalues (hA.add hBpos_sym) i :=
      sortedEigenvalues_eq_of_charpoly_eq (hA.add hBpos_sym) ((hA.add hB').add hBneg_sym)
        rfl (by rw [hABpos_eq]) i
    linarith
  have hle2 : ∀ i : Fin n,
      0 ≤ sortedEigenvalues (hA.add hBpos_sym) i - sortedEigenvalues hA i := by
    intro i
    linarith [weyl_monotone hA hBpos_sym hBpos_psd i]
  have hBpos_eig : sortedEigenvalues hBpos_sym = fun r => max (sortedEigenvalues hB' r) 0 := by
    refine sortedEigenvalues_eq_of_orthonormalBasis hBpos_sym (sortedEigenvectorBasis hB')
      (fun r => max (sortedEigenvalues hB' r) 0) ?_ ?_
    · intro a b hab
      exact max_le_max_right 0 (sortedEigenvalues_monotone hB' hab)
    · intro r
      exact spectralFuncOp_basis hB' (fun u => max u 0) r
  have htr_Bpos : RCLike.re (LinearMap.trace 𝕜 E Bpos) =
      (∑ j : Fin I.card, sortedEigenvalues hB ⟨n - 1 - j.val, by have := j.isLt; omega⟩) -
        (I.card : ℝ) * μ := by
    rw [← sum_sortedEigenvalues_eq_re_trace hBpos_sym, hBpos_eig]
    let g : Fin I.card ↪ Fin n :=
      ⟨fun j => ⟨n - 1 - j.val, by have := j.isLt; omega⟩, by
        intro a b hab
        have hval : n - 1 - a.val = n - 1 - b.val := Fin.mk.inj hab
        have := a.isLt; have := b.isLt
        exact Fin.ext (by omega)⟩
    have hsum_eq :
        ∑ r : Fin n, max (sortedEigenvalues hB' r) 0 =
          ∑ j : Fin I.card, (sortedEigenvalues hB ⟨n - 1 - j.val, by have := j.isLt; omega⟩ - μ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map g))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB'_eig]
        have hge : μ ≤ sortedEigenvalues hB (g j) :=
          sortedEigenvalues_monotone hB (show n - I.card ≤ n - 1 - j.val by have := j.isLt; omega)
        exact max_eq_left (sub_nonneg.mpr hge)
      · intro r _ hr
        rw [hB'_eig]
        have hlt : r.val < n - I.card := by
          by_contra hge
          push Not at hge
          apply hr
          refine Finset.mem_map.mpr ⟨⟨n - 1 - r.val, by have := r.isLt; omega⟩,
            Finset.mem_univ _, ?_⟩
          apply Fin.ext
          change n - 1 - (n - 1 - r.val) = r.val
          have := r.isLt
          omega
        have hle : sortedEigenvalues hB r ≤ μ :=
          sortedEigenvalues_monotone hB (show r.val ≤ n - I.card by omega)
        exact max_eq_right (sub_nonpos.mpr hle)
    rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hshift_sum :
      (∑ i ∈ I, (sortedEigenvalues (hA.add hB) i - sortedEigenvalues hA i)) - (I.card : ℝ) * μ =
        ∑ i ∈ I, (sortedEigenvalues (hA.add hB') i - sortedEigenvalues hA i) := by
    calc
      (∑ i ∈ I, (sortedEigenvalues (hA.add hB) i - sortedEigenvalues hA i)) - (I.card : ℝ) * μ
          = (∑ i ∈ I, (sortedEigenvalues (hA.add hB) i - sortedEigenvalues hA i)) - ∑ _i ∈ I, μ := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ I, ((sortedEigenvalues (hA.add hB) i - sortedEigenvalues hA i) - μ) :=
            (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i ∈ I, (sortedEigenvalues (hA.add hB') i - sortedEigenvalues hA i) :=
            Finset.sum_congr rfl fun i _ => by rw [hAB'_eig i]; ring
  have hmain :
      (∑ i ∈ I, (sortedEigenvalues (hA.add hB) i - sortedEigenvalues hA i)) - (I.card : ℝ) * μ ≤
        (∑ j : Fin I.card, sortedEigenvalues hB ⟨n - 1 - j.val, by have := j.isLt; omega⟩) -
          (I.card : ℝ) * μ := by
    calc
      (∑ i ∈ I, (sortedEigenvalues (hA.add hB) i - sortedEigenvalues hA i)) - (I.card : ℝ) * μ
          = ∑ i ∈ I, (sortedEigenvalues (hA.add hB') i - sortedEigenvalues hA i) := hshift_sum
      _ ≤ ∑ i ∈ I, (sortedEigenvalues (hA.add hBpos_sym) i - sortedEigenvalues hA i) :=
            Finset.sum_le_sum fun i _ => sub_le_sub_right (hle1 i) _
      _ ≤ ∑ i : Fin n, (sortedEigenvalues (hA.add hBpos_sym) i - sortedEigenvalues hA i) :=
            Finset.sum_le_univ_sum_of_nonneg hle2
      _ = RCLike.re (LinearMap.trace 𝕜 E Bpos) := by
            rw [Finset.sum_sub_distrib, sum_sortedEigenvalues_eq_re_trace (hA.add hBpos_sym),
              sum_sortedEigenvalues_eq_re_trace hA, map_add, map_add]
            ring
      _ = (∑ j : Fin I.card, sortedEigenvalues hB ⟨n - 1 - j.val, by have := j.isLt; omega⟩) -
            (I.card : ℝ) * μ := htr_Bpos
  linarith

/-- **Lidskii–Wielandt Eigenvalue Majorization Theorem (Additive Form)**
(Lidskii 1950; Wielandt 1955; Bhatia Theorem III.4.1; Horn–Johnson Theorem 4.3.47):
for symmetric operators `A, B : E →ₗ[𝕜] E`, `λ(A + B) - λ(A) ≺ λ(B)`. -/
theorem lidskii_majorization {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    IsMajorizedBy (sortedEigenvalues (hA.add hB) - sortedEigenvalues hA) (sortedEigenvalues hB) := by
  rw [isMajorizedBy_iff_forall_subset_le]
  constructor
  · intro I
    have h := lidskii_wielandt_subset_sum hA hB I
    refine h.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [sortDesc_eq_rev_of_monotone (sortedEigenvalues_monotone hB)]
    congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_sortedEigenvalues_eq_re_trace,
      map_add]
    ring

/-- **Lidskii–Wielandt Eigenvalue Majorization Theorem (Difference Form)**
(Lidskii 1950; Bhatia Theorem III.4.1; Horn–Johnson Theorem 4.3.47):
for symmetric operators `A, B : E →ₗ[𝕜] E`, `λ(A) - λ(B) ≺ λ(A - B)`. -/
theorem lidskii_sub_majorization {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    IsMajorizedBy (sortedEigenvalues hA - sortedEigenvalues hB)
      (sortedEigenvalues (hA.sub hB)) := by
  have h := lidskii_majorization hB (hA.sub hB)
  have hA_eq : sortedEigenvalues (hB.add (hA.sub hB)) = sortedEigenvalues hA := by
    ext i
    exact sortedEigenvalues_eq_of_charpoly_eq hA (hB.add (hA.sub hB)) rfl
      (by congr 1; ext x; simp) i
  rwa [hA_eq] at h

/-- **Symmetric Convex Perturbation Inequality for Symmetric Operators** (Bhatia Ch. III):
for every convex function `f : ℝ → ℝ`,
`∑ i, f (λ_i(A) - λ_i(B)) ≤ ∑ i, f (λ_i(A - B))`. -/
theorem lidskii_convex_perturbation_le {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∑ i, f (sortedEigenvalues hA i - sortedEigenvalues hB i) ≤
      ∑ i, f (sortedEigenvalues (hA.sub hB) i) :=
  sum_convex_le_of_isMajorizedBy (lidskii_sub_majorization hA hB) hf

/-- `fun x : ℝ => |x| ^ p` is convex on `ℝ` for every `1 ≤ p`. -/
private lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmono : |a * x + b * y| ^ p ≤ (a * |x| + b * |y|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr (abs_nonneg x))
    (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hmono.trans hconv

/-- **Schatten `p`-Norm Perturbation Inequality for Symmetric Operators** (`1 ≤ p`, Bhatia Ch. IV):
`∑ i, |λ_i(A) - λ_i(B)| ^ p ≤ ∑ i, |λ_i(A - B)| ^ p`. -/
theorem schatten_p_perturbation_le {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {p : ℝ} (hp : 1 ≤ p) :
    ∑ i, |sortedEigenvalues hA i - sortedEigenvalues hB i| ^ p ≤
      ∑ i, |sortedEigenvalues (hA.sub hB) i| ^ p :=
  lidskii_convex_perturbation_le hA hB (convexOn_abs_rpow hp)

/-- **Hermitian Hoffman–Wielandt Inequality for Symmetric Operators**
(Hoffman–Wielandt 1953; Bhatia Theorem III.4.4 & Theorem VI.4.1):
`∑ i, (λ_i(A) - λ_i(B)) ^ 2 ≤ ∑ i, (λ_i(A - B)) ^ 2`. -/
theorem hoffman_wielandt_hermitian {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    ∑ i, (sortedEigenvalues hA i - sortedEigenvalues hB i) ^ 2 ≤
      ∑ i, (sortedEigenvalues (hA.sub hB) i) ^ 2 := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := by
    have h := convexOn_abs_rpow (p := (2 : ℝ)) (by norm_num)
    have hfun : (fun x : ℝ => |x| ^ (2 : ℝ)) = (fun x : ℝ => x ^ 2) := by
      ext x
      rw [Real.rpow_two, sq_abs]
    rwa [hfun] at h
  exact lidskii_convex_perturbation_le hA hB hconv

end OperatorLidskii

section MatrixLidskii

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Ky Fan Majorization for Hermitian Matrices**:
`λ(A + B) ≺ λ(A) + λ(B)` for `matrixSortedEigenvalues`. -/
theorem matrix_kyFan_majorization {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsMajorizedBy (matrixSortedEigenvalues (hA.add hB))
      (matrixSortedEigenvalues hA + matrixSortedEigenvalues hB) := by
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have h := kyFan_majorization hsymA hsymB
  let e : Fin (Fintype.card n) ≃ Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) :=
    finCongr finrank_euclideanSpace.symm
  rw [← isMajorizedBy_comp_equiv_iff e] at h
  have hL : sortedEigenvalues (hsymA.add hsymB) ∘ e = matrixSortedEigenvalues (hA.add hB) := by
    ext i
    rw [Function.comp_apply, matrixSortedEigenvalues_eq_sortedEigenvalues (hA.add hB)]
    exact sortedEigenvalues_eq_of_charpoly_eq
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)) (hsymA.add hsymB) rfl
      (by rw [map_add]) (e i)
  have hR : (sortedEigenvalues hsymA + sortedEigenvalues hsymB) ∘ e =
      matrixSortedEigenvalues hA + matrixSortedEigenvalues hB := by
    ext i
    simp [Function.comp_apply, Pi.add_apply, matrixSortedEigenvalues_eq_sortedEigenvalues, e]
  rwa [hL, hR] at h

/-- **Lidskii–Wielandt Subset-Sum Inequality for Hermitian Matrices**. -/
theorem matrix_lidskii_wielandt_subset_sum {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (I : Finset (Fin (Fintype.card n))) :
    ∑ i ∈ I, (matrixSortedEigenvalues (hA.add hB) i - matrixSortedEigenvalues hA i) ≤
      ∑ j : Fin I.card, matrixSortedEigenvalues hB
        ⟨Fintype.card n - 1 - j.val, by
          have := j.isLt
          have hcard : I.card ≤ Fintype.card n := by simpa using Finset.card_le_univ I
          omega⟩ := by
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let e : Fin (Fintype.card n) ≃ Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) :=
    finCongr finrank_euclideanSpace.symm
  let I' : Finset (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) := I.map e.toEmbedding
  have h := lidskii_wielandt_subset_sum hsymA hsymB I'
  have hLHS :
      ∑ i ∈ I', (sortedEigenvalues (hsymA.add hsymB) i - sortedEigenvalues hsymA i) =
        ∑ i ∈ I, (matrixSortedEigenvalues (hA.add hB) i - matrixSortedEigenvalues hA i) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Equiv.coe_toEmbedding]
    have h1 : sortedEigenvalues (hsymA.add hsymB) (e i) = matrixSortedEigenvalues (hA.add hB) i := by
      rw [matrixSortedEigenvalues_eq_sortedEigenvalues (hA.add hB)]
      exact sortedEigenvalues_eq_of_charpoly_eq
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)) (hsymA.add hsymB) rfl
        (by rw [map_add]) (e i)
    have h2 : sortedEigenvalues hsymA (e i) = matrixSortedEigenvalues hA i := by
      rw [matrixSortedEigenvalues_eq_sortedEigenvalues hA]
      rfl
    rw [h1, h2]
  have hcard : I'.card = I.card := Finset.card_map _
  have hRHS :
      (∑ j : Fin I'.card, sortedEigenvalues hsymB
          ⟨Module.finrank 𝕜 (EuclideanSpace 𝕜 n) - 1 - j.val, by
            have := j.isLt
            have hc : I'.card ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
              simpa using Finset.card_le_univ I'
            omega⟩) =
        ∑ j : Fin I.card, matrixSortedEigenvalues hB
          ⟨Fintype.card n - 1 - j.val, by
            have := j.isLt
            have hc : I.card ≤ Fintype.card n := by simpa using Finset.card_le_univ I
            omega⟩ := by
    refine Fintype.sum_equiv (finCongr hcard) _ _ fun j => ?_
    rw [sortedEigenvalues_toEuclideanLin_eq hB]
    congr 1; apply Fin.ext; simp [finrank_euclideanSpace]
  rw [hLHS, hRHS] at h
  exact h

/-- **Lidskii–Wielandt Eigenvalue Majorization for Hermitian Matrices (Additive Form)**. -/
theorem matrix_lidskii_majorization {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsMajorizedBy (matrixSortedEigenvalues (hA.add hB) - matrixSortedEigenvalues hA)
      (matrixSortedEigenvalues hB) := by
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have h := lidskii_majorization hsymA hsymB
  let e : Fin (Fintype.card n) ≃ Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) :=
    finCongr finrank_euclideanSpace.symm
  rw [← isMajorizedBy_comp_equiv_iff e] at h
  have hL : (sortedEigenvalues (hsymA.add hsymB) - sortedEigenvalues hsymA) ∘ e =
      matrixSortedEigenvalues (hA.add hB) - matrixSortedEigenvalues hA := by
    ext i
    simp only [Function.comp_apply, Pi.sub_apply]
    have h1 : sortedEigenvalues (hsymA.add hsymB) (e i) = matrixSortedEigenvalues (hA.add hB) i := by
      rw [matrixSortedEigenvalues_eq_sortedEigenvalues (hA.add hB)]
      exact sortedEigenvalues_eq_of_charpoly_eq
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB)) (hsymA.add hsymB) rfl
        (by rw [map_add]) (e i)
    have h2 : sortedEigenvalues hsymA (e i) = matrixSortedEigenvalues hA i := by
      rw [matrixSortedEigenvalues_eq_sortedEigenvalues hA]
      rfl
    rw [h1, h2]
  have hR : sortedEigenvalues hsymB ∘ e = matrixSortedEigenvalues hB := by
    ext i
    rw [Function.comp_apply, matrixSortedEigenvalues_eq_sortedEigenvalues hB]
    rfl
  rwa [hL, hR] at h

/-- **Lidskii–Wielandt Eigenvalue Majorization for Hermitian Matrices (Difference Form)**. -/
theorem matrix_lidskii_sub_majorization {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsMajorizedBy (matrixSortedEigenvalues hA - matrixSortedEigenvalues hB)
      (matrixSortedEigenvalues (hA.sub hB)) := by
  have h := matrix_lidskii_majorization hB (hA.sub hB)
  have hA_eq : matrixSortedEigenvalues (hB.add (hA.sub hB)) = matrixSortedEigenvalues hA := by
    ext i
    simp only [matrixSortedEigenvalues_eq_eigenvalues₀_rev]
    have hBA : B + (A - B) = A := add_sub_cancel B A
    have heq : (hB.add (hA.sub hB)).eigenvalues = hA.eigenvalues :=
      (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (by rw [hBA])
    have := congrArg sortDesc heq
    rw [sortDesc_eigenvalues_eq_eigenvalues₀, sortDesc_eigenvalues_eq_eigenvalues₀] at this
    exact congrFun this i.rev
  rwa [hA_eq] at h

/-- **Symmetric Convex Perturbation Inequality for Hermitian Matrices**. -/
theorem matrix_lidskii_convex_perturbation_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∑ i, f (matrixSortedEigenvalues hA i - matrixSortedEigenvalues hB i) ≤
      ∑ i, f (matrixSortedEigenvalues (hA.sub hB) i) :=
  sum_convex_le_of_isMajorizedBy (matrix_lidskii_sub_majorization hA hB) hf

/-- **Schatten `p`-Norm Perturbation Inequality for Hermitian Matrices** (`1 ≤ p`). -/
theorem matrix_schatten_p_perturbation_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i, |matrixSortedEigenvalues hA i - matrixSortedEigenvalues hB i| ^ p ≤
      ∑ i, |matrixSortedEigenvalues (hA.sub hB) i| ^ p :=
  matrix_lidskii_convex_perturbation_le hA hB (convexOn_abs_rpow hp)

omit [DecidableEq n] in
/-- Squared Frobenius norm equals `RCLike.re (Cᴴ * C).trace`. -/
theorem frobenius_sq_eq_re_trace_conjTranspose_mul (C : Matrix n n 𝕜) :
    ∑ i, ∑ j, ‖C i j‖ ^ 2 = RCLike.re (Cᴴ * C).trace := by
  rw [Matrix.trace, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnorm : star (C i j) * C i j = ((‖C i j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_mul]
    norm_cast
  rw [hnorm, RCLike.ofReal_re]

/-- Unitary invariance of the squared Frobenius norm: `‖U * C * V‖_F^2 = ‖C‖_F^2`. -/
theorem frobenius_sq_unitary_invariant (U V : Matrix.unitaryGroup n 𝕜) (C : Matrix n n 𝕜) :
    ∑ i, ∑ j, ‖((U : Matrix n n 𝕜) * C * (V : Matrix n n 𝕜)) i j‖ ^ 2 =
      ∑ i, ∑ j, ‖C i j‖ ^ 2 := by
  rw [frobenius_sq_eq_re_trace_conjTranspose_mul, frobenius_sq_eq_re_trace_conjTranspose_mul]
  congr 1
  have hmul : ((U : Matrix n n 𝕜) * C * (V : Matrix n n 𝕜))ᴴ *
      ((U : Matrix n n 𝕜) * C * (V : Matrix n n 𝕜)) =
      star (V : Matrix n n 𝕜) * (Cᴴ * C) * (V : Matrix n n 𝕜) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    change star (V : Matrix n n 𝕜) * (Cᴴ * star (U : Matrix n n 𝕜)) *
      ((U : Matrix n n 𝕜) * C * (V : Matrix n n 𝕜)) = _
    calc
      star (V : Matrix n n 𝕜) * (Cᴴ * star (U : Matrix n n 𝕜)) *
          ((U : Matrix n n 𝕜) * C * (V : Matrix n n 𝕜))
          = star (V : Matrix n n 𝕜) * Cᴴ * (star (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)) *
              C * (V : Matrix n n 𝕜) := by simp only [Matrix.mul_assoc]
      _ = star (V : Matrix n n 𝕜) * Cᴴ * 1 * C * (V : Matrix n n 𝕜) := by
            rw [Matrix.mem_unitaryGroup_iff'.mp U.2]
      _ = star (V : Matrix n n 𝕜) * (Cᴴ * C) * (V : Matrix n n 𝕜) := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp V.2,
    Matrix.one_mul]

/-- For a Hermitian matrix `C`, the sum of squared eigenvalues equals the squared Frobenius norm. -/
theorem sum_sq_matrixSortedEigenvalues_eq_frobenius_sq {C : Matrix n n 𝕜} (hC : C.IsHermitian) :
    ∑ i, (matrixSortedEigenvalues hC i) ^ 2 = ∑ i, ∑ j, ‖C i j‖ ^ 2 := by
  have hspec := hC.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hfrob :
      ∑ i, ∑ j, ‖C i j‖ ^ 2 =
        ∑ i, ∑ j, ‖Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues : n → 𝕜) i j‖ ^ 2 := by
    conv_lhs => rw [hspec]
    exact frobenius_sq_unitary_invariant hC.eigenvectorUnitary (star hC.eigenvectorUnitary)
      (Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues))
  rw [hfrob]
  have hdiag :
      ∑ i, ∑ j, ‖Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues : n → 𝕜) i j‖ ^ 2 =
        ∑ i, (hC.eigenvalues i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiag]
  have hreidx :
      ∑ i : Fin (Fintype.card n), (matrixSortedEigenvalues hC i) ^ 2 =
        ∑ i : Fin (Fintype.card n), (hC.eigenvalues₀ i) ^ 2 := by
    simp only [matrixSortedEigenvalues_eq_eigenvalues₀_rev]
    exact Equiv.sum_comp Fin.revPerm (fun i => (hC.eigenvalues₀ i) ^ 2)
  rw [hreidx]
  rw [← sortDesc_eigenvalues_eq_eigenvalues₀ hC]
  exact sum_comp_sortDesc (fun u => u ^ 2) hC.eigenvalues

/-- **Hermitian Hoffman–Wielandt Inequality (Frobenius Norm Form)**
(Hoffman–Wielandt 1953; Bhatia Theorem III.4.4 & Theorem VI.4.1; Horn–Johnson Theorem 6.3.5):
for any two Hermitian matrices `A, B : Matrix n n 𝕜`,
`∑ i, (λ_i(A) - λ_i(B)) ^ 2 ≤ ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2`. -/
theorem matrix_hoffman_wielandt_hermitian {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i, (matrixSortedEigenvalues hA i - matrixSortedEigenvalues hB i) ^ 2 ≤
      ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 := by
  rw [← sum_sq_matrixSortedEigenvalues_eq_frobenius_sq (hA.sub hB)]
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := by
    have h := convexOn_abs_rpow (p := (2 : ℝ)) (by norm_num)
    have hfun : (fun x : ℝ => |x| ^ (2 : ℝ)) = (fun x : ℝ => x ^ 2) := by
      ext x; rw [Real.rpow_two, sq_abs]
    rwa [hfun] at h
  exact matrix_lidskii_convex_perturbation_le hA hB hconv

end MatrixLidskii

section NormalHoffmanWielandt

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Hoffman–Wielandt Inequality for Unitarily Diagonalizable Matrices** (over `𝕜 ∈ {ℝ, ℂ}`):
if `A = U * diagonal α * star U` and `B = V * diagonal β * star V` with `U, V` unitary, then
there exists a permutation `σ : Equiv.Perm n` such that
`∑ i, ‖α i - β (σ i)‖ ^ 2 ≤ ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2`.
Proved via Birkhoff–von Neumann (`exists_eq_sum_perm_of_mem_doublyStochastic`) applied to
`unitaryStochastic (star U * V)`. -/
theorem hoffman_wielandt_unitarily_diagonalizable
    (U V : Matrix.unitaryGroup n 𝕜) (α β : n → 𝕜) :
    let A : Matrix n n 𝕜 := (U : Matrix n n 𝕜) * Matrix.diagonal α * star (U : Matrix n n 𝕜)
    let B : Matrix n n 𝕜 := (V : Matrix n n 𝕜) * Matrix.diagonal β * star (V : Matrix n n 𝕜)
    ∃ σ : Equiv.Perm n, ∑ i, ‖α i - β (σ i)‖ ^ 2 ≤ ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 := by
  intro A B
  let W : Matrix.unitaryGroup n 𝕜 := star U * V
  have hconj :
      star (U : Matrix n n 𝕜) * (A - B) * (V : Matrix n n 𝕜) =
        Matrix.diagonal α * (W : Matrix n n 𝕜) - (W : Matrix n n 𝕜) * Matrix.diagonal β := by
    dsimp only [A, B, W]
    have hU : star (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    have hV : star (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V.2
    have hW : (↑(star U * V) : Matrix n n 𝕜) = star (U : Matrix n n 𝕜) * (V : Matrix n n 𝕜) := rfl
    rw [hW, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc
        star (U : Matrix n n 𝕜) * ((U : Matrix n n 𝕜) * Matrix.diagonal α *
            star (U : Matrix n n 𝕜)) * (V : Matrix n n 𝕜)
            = (star (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)) * Matrix.diagonal α *
                (star (U : Matrix n n 𝕜) * (V : Matrix n n 𝕜)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal α * (star (U : Matrix n n 𝕜) * (V : Matrix n n 𝕜)) := by
              rw [hU, Matrix.one_mul]
    · calc
        star (U : Matrix n n 𝕜) * ((V : Matrix n n 𝕜) * Matrix.diagonal β *
            star (V : Matrix n n 𝕜)) * (V : Matrix n n 𝕜)
            = (star (U : Matrix n n 𝕜) * (V : Matrix n n 𝕜)) * Matrix.diagonal β *
                (star (V : Matrix n n 𝕜) * (V : Matrix n n 𝕜)) := by simp only [Matrix.mul_assoc]
        _ = (star (U : Matrix n n 𝕜) * (V : Matrix n n 𝕜)) * Matrix.diagonal β := by
              rw [hV, Matrix.mul_one]
  have hfrob :
      ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 =
        ∑ i, ∑ j, ‖α i - β j‖ ^ 2 * (unitaryStochastic W) i j := by
    rw [← frobenius_sq_unitary_invariant (star U) V (A - B)]
    have hstarU : ((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = star (U : Matrix n n 𝕜) := rfl
    rw [hstarU, hconj]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, unitaryStochastic,
      Matrix.of_apply]
    have hfac : α i * (W : Matrix n n 𝕜) i j - (W : Matrix n n 𝕜) i j * β j =
        (α i - β j) * (W : Matrix n n 𝕜) i j := by ring
    rw [hfac, norm_mul, mul_pow]
  obtain ⟨w, hw0, hwsum, hwM⟩ :=
    exists_eq_sum_perm_of_mem_doublyStochastic (unitaryStochastic_mem_doublyStochastic W)
  have hconv :
      ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 =
        ∑ σ : Equiv.Perm n, w σ * ∑ i, ‖α i - β (σ i)‖ ^ 2 := by
    rw [hfrob]
    have hentry : ∀ i j, (unitaryStochastic W) i j =
        ∑ σ : Equiv.Perm n, w σ * (σ.permMatrix ℝ) i j := by
      intro i j
      rw [← hwM]
      simp [Matrix.sum_apply, Matrix.smul_apply]
    calc
      ∑ i, ∑ j, ‖α i - β j‖ ^ 2 * unitaryStochastic W i j
          = ∑ i, ∑ j, ∑ σ : Equiv.Perm n, ‖α i - β j‖ ^ 2 * (w σ * (σ.permMatrix ℝ) i j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hentry i j, Finset.mul_sum]
      _ = ∑ i, ∑ σ : Equiv.Perm n, ∑ j, ‖α i - β j‖ ^ 2 * (w σ * (σ.permMatrix ℝ) i j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ σ : Equiv.Perm n, ∑ i, ∑ j, ‖α i - β j‖ ^ 2 * (w σ * (σ.permMatrix ℝ) i j) :=
            Finset.sum_comm
      _ = ∑ σ : Equiv.Perm n, w σ * ∑ i, ‖α i - β (σ i)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single (σ i)]
            · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, mul_comm]
            · intro j _ hj
              simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
                Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨σ₀, _, hσ₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm n))
    (fun σ => ∑ i, ‖α i - β (σ i)‖ ^ 2) ⟨1, Finset.mem_univ 1⟩
  refine ⟨σ₀, ?_⟩
  rw [hconv]
  calc
    ∑ i, ‖α i - β (σ₀ i)‖ ^ 2
        = (∑ σ : Equiv.Perm n, w σ) * ∑ i, ‖α i - β (σ₀ i)‖ ^ 2 := by rw [hwsum, one_mul]
    _ = ∑ σ : Equiv.Perm n, w σ * ∑ i, ‖α i - β (σ₀ i)‖ ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ σ : Equiv.Perm n, w σ * ∑ i, ‖α i - β (σ i)‖ ^ 2 :=
          Finset.sum_le_sum fun σ _ =>
            mul_le_mul_of_nonneg_left (hσ₀_min σ (Finset.mem_univ σ)) (hw0 σ)

end NormalHoffmanWielandt

section ComplexNormalSpectral

/-- Finite-dimensional spectral theorem for normal operators on complex inner product spaces:
every normal linear operator `T : E →ₗ[ℂ] E` admits an orthonormal eigenbasis. -/
private theorem normal_exists_orthonormalEigenbasis :
    ∀ (m : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = m →
      ∀ (T : E →ₗ[ℂ] E), IsStarNormal T.toContinuousLinearMap →
        ∃ (b : OrthonormalBasis (Fin m) ℂ E) (α : Fin m → ℂ),
          ∀ i, T (b i) = α i • b i := by
  intro m
  induction m with
  | zero =>
    intro E _ _ _ hdim T _
    let b : OrthonormalBasis (Fin 0) ℂ E :=
      (stdOrthonormalBasis ℂ E).reindex (finCongr hdim)
    exact ⟨b, Fin.elim0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro E _ _ _ hdim T hT
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ E)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv_eq : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have hnorm_pos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : E := ((‖v‖ : ℂ)⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hnorm_pos)]
      exact inv_mul_cancel₀ (ne_of_gt hnorm_pos)
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hu_eig : T u = μ • u := by
      dsimp [u]
      rw [map_smul, hv_eq, smul_comm]
    -- Show Tc := T - μ • 1 is normal, so adjoint T u = star μ • u.
    let Tc : E →L[ℂ] E := T.toContinuousLinearMap - μ • (1 : E →L[ℂ] E)
    have hTc_normal : IsStarNormal Tc := by
      rw [isStarNormal_iff, Commute, SemiconjBy]
      have hcomm : star T.toContinuousLinearMap * T.toContinuousLinearMap =
          T.toContinuousLinearMap * star T.toContinuousLinearMap := hT.star_comm_self
      have hstar_Tc : star Tc = star T.toContinuousLinearMap - (star μ) • (1 : E →L[ℂ] E) := by
        simp [Tc]
      rw [hstar_Tc]
      simp only [Tc, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm,
        smul_sub, smul_smul, mul_comm (star μ) μ]
      abel
    have hTc_zero : Tc u = 0 := by
      change T u - μ • u = 0
      rw [hu_eig, sub_self]
    have hadj_Tc_zero : ContinuousLinearMap.adjoint Tc u = 0 :=
      (ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff hTc_normal u).mpr hTc_zero
    have hadj_u : LinearMap.adjoint T u = star μ • u := by
      have h1 : ContinuousLinearMap.adjoint Tc u =
          ContinuousLinearMap.adjoint T.toContinuousLinearMap u - star μ • u := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
        have hstar : star Tc = star T.toContinuousLinearMap - star μ • (1 : E →L[ℂ] E) := by
          simp [Tc]
        rw [hstar]
        rfl
      rw [h1, sub_eq_zero] at hadj_Tc_zero
      have heq : LinearMap.adjoint T u = ContinuousLinearMap.adjoint T.toContinuousLinearMap u := by
        refine ext_inner_left ℂ fun w => ?_
        rw [LinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
        rfl
      rw [heq, hadj_Tc_zero]
    -- Restrict T to W := (ℂ ∙ u)ᗮ.
    let W : Submodule ℂ E := (ℂ ∙ u)ᗮ
    have hW_dim : Module.finrank ℂ W = m := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ u)
      have hspan : Module.finrank ℂ (ℂ ∙ u) = 1 := finrank_span_singleton hu_ne
      change Module.finrank ℂ (ℂ ∙ u)ᗮ = m
      omega
    have hW_inv : ∀ w ∈ W, T w ∈ W := by
      intro w hw
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw ⊢
      have h1 : ⟪T w, u⟫_ℂ = ⟪w, LinearMap.adjoint T u⟫_ℂ :=
        (LinearMap.adjoint_inner_right T w u).symm
      rw [h1, hadj_u, inner_smul_right, hw, mul_zero]
    have hW_adj_inv : ∀ w ∈ W, LinearMap.adjoint T w ∈ W := by
      intro w hw
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw ⊢
      have h1 : ⟪LinearMap.adjoint T w, u⟫_ℂ = ⟪w, T u⟫_ℂ :=
        LinearMap.adjoint_inner_left T u w
      rw [h1, hu_eig, inner_smul_right, hw, mul_zero]
    let TW : W →ₗ[ℂ] W := T.restrict hW_inv
    let TadjW : W →ₗ[ℂ] W := (LinearMap.adjoint T).restrict hW_adj_inv
    have hTW_adj : LinearMap.adjoint TW = TadjW := by
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      refine ext_inner_left ℂ fun ⟨y, hy⟩ => ?_
      rw [LinearMap.adjoint_inner_right]
      change ⟪T y, x⟫_ℂ = ⟪y, LinearMap.adjoint T x⟫_ℂ
      exact (LinearMap.adjoint_inner_right T y x).symm
    have hTW_normal : IsStarNormal TW.toContinuousLinearMap := by
      rw [ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint]
      rintro ⟨x, hx⟩
      have h1 : ContinuousLinearMap.adjoint TW.toContinuousLinearMap ⟨x, hx⟩ = TadjW ⟨x, hx⟩ := by
        rw [← hTW_adj]
        refine ext_inner_left ℂ fun y => ?_
        rw [ContinuousLinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
        rfl
      rw [h1]
      change ‖T x‖ = ‖LinearMap.adjoint T x‖
      have hnorm := (ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hT) x
      have heq : LinearMap.adjoint T x = ContinuousLinearMap.adjoint T.toContinuousLinearMap x := by
        refine ext_inner_left ℂ fun w => ?_
        rw [LinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
        rfl
      rw [heq]
      exact hnorm
    obtain ⟨bW, αW, hαW⟩ := ih hW_dim TW hTW_normal
    let vfam : Fin (m + 1) → E := Fin.cons u (fun i => (bW i : E))
    let α : Fin (m + 1) → ℂ := Fin.cons μ αW
    have hv_orth : Orthonormal ℂ vfam := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [vfam, inner_self_eq_norm_sq_to_K, hu_norm]
      · simp only [vfam, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        have hmem : (bW j' : E) ∈ W := (bW j').property
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
        exact hmem
      · simp only [vfam, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero i', ↓reduceIte]
        have hmem : (bW i' : E) ∈ W := (bW i').property
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
        exact hmem
      · simp only [vfam, Fin.cons_succ, Fin.succ_inj]
        exact (orthonormal_iff_ite.mp bW.orthonormal) i' j'
    have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range vfam) := by
      let hbas := basisOfOrthonormalOfCardEqFinrank hv_orth (by simp [hdim])
      have hsp := hbas.span_eq
      rw [coe_basisOfOrthonormalOfCardEqFinrank hv_orth (by simp [hdim])] at hsp
      exact le_of_eq hsp.symm
    let b : OrthonormalBasis (Fin (m + 1)) ℂ E := OrthonormalBasis.mk hv_orth hv_span
    refine ⟨b, α, fun i => ?_⟩
    have hbi : b i = vfam i := by
      simp [b]
    rw [hbi]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [vfam, α] using hu_eig
    · have hi' := congrArg Subtype.val (hαW i')
      simpa [vfam, α, TW] using hi'

/-- **Finite-Dimensional Spectral Theorem for Normal Complex Matrices**:
every normal matrix `A : Matrix n n ℂ` (`IsStarNormal A`) is unitarily diagonalizable:
`∃ U ∈ Matrix.unitaryGroup n ℂ, ∃ α : n → ℂ, A = U * Matrix.diagonal α * star U`. -/
theorem normal_exists_unitary_diagonalization {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsStarNormal A) :
    ∃ (U : Matrix.unitaryGroup n ℂ) (α : n → ℂ),
      A = (U : Matrix n n ℂ) * Matrix.diagonal α * star (U : Matrix n n ℂ) := by
  have hT_normal : IsStarNormal A.toEuclideanLin.toContinuousLinearMap := by
    rw [isStarNormal_iff, Commute, SemiconjBy]
    have hcomm : Aᴴ * A = A * Aᴴ := hA.star_comm_self
    apply ContinuousLinearMap.ext
    intro x
    have hadj : ∀ y : EuclideanSpace ℂ n,
        (star A.toEuclideanLin.toContinuousLinearMap) y = Aᴴ.toEuclideanLin y := by
      intro y
      rw [ContinuousLinearMap.star_eq_adjoint]
      refine ext_inner_left ℂ fun w => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪A.toEuclideanLin w, y⟫_ℂ = ⟪w, Aᴴ.toEuclideanLin y⟫_ℂ
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    change (star A.toEuclideanLin.toContinuousLinearMap) (A.toEuclideanLin x) =
      A.toEuclideanLin ((star A.toEuclideanLin.toContinuousLinearMap) x)
    rw [hadj, hadj]
    have h1 : Aᴴ.toEuclideanLin (A.toEuclideanLin x) = (Aᴴ * A).toEuclideanLin x := by
      apply WithLp.ofLp_injective
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have h2 : A.toEuclideanLin (Aᴴ.toEuclideanLin x) = (A * Aᴴ).toEuclideanLin x := by
      apply WithLp.ofLp_injective
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [h1, h2, hcomm]
  obtain ⟨b₀, α₀, hα₀⟩ := normal_exists_orthonormalEigenbasis (Fintype.card n)
    finrank_euclideanSpace A.toEuclideanLin hT_normal
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n) := b₀.reindex e
  let α : n → ℂ := α₀ ∘ e.symm
  have hmulVec : ∀ j : n, A *ᵥ (b j).ofLp = α j • (b j).ofLp := by
    intro j
    have h := congrArg WithLp.ofLp (hα₀ (e.symm j))
    simpa [b, α, Matrix.toLpLin_apply] using h
  let U : Matrix.unitaryGroup n ℂ :=
    ⟨(EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have hU_apply : ∀ i j : n, (U : Matrix n n ℂ) i j = (b j).ofLp i := by
    intro i j
    simp [U, Module.Basis.toMatrix_apply]
  have hU_col : ∀ j : n, (U : Matrix n n ℂ) *ᵥ Pi.single j 1 = (b j).ofLp := by
    intro j
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, hU_apply]
  have hAU : A * (U : Matrix n n ℂ) = (U : Matrix n n ℂ) * Matrix.diagonal α := by
    ext i j
    have h1 := congrFun (hmulVec j) i
    rw [← hU_col j, Matrix.mulVec_mulVec] at h1
    have hL : (A * (U : Matrix n n ℂ)) i j = ((A * (U : Matrix n n ℂ)) *ᵥ Pi.single j 1) i := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    have hR : ((U : Matrix n n ℂ) * Matrix.diagonal α) i j = α j * (b j).ofLp i := by
      rw [Matrix.mul_diagonal, hU_apply, mul_comm]
    rw [hL, hR]
    simpa [Pi.smul_apply, smul_eq_mul, hU_col] using h1
  refine ⟨U, α, ?_⟩
  calc
    A = A * 1 := (Matrix.mul_one A).symm
    _ = A * ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) := by
          rw [Matrix.mem_unitaryGroup_iff.mp U.2]
    _ = (A * (U : Matrix n n ℂ)) * star (U : Matrix n n ℂ) := (Matrix.mul_assoc _ _ _).symm
    _ = (U : Matrix n n ℂ) * Matrix.diagonal α * star (U : Matrix n n ℂ) := by rw [hAU]

/-- Two tuples with equal image multisets on `Finset.univ` differ by a permutation. -/
private lemma exists_perm_of_multiset_map_eq {n α : Type*} [Fintype n] [DecidableEq α]
    {f g : n → α} (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ τ : Equiv.Perm n, f = g ∘ τ := by
  have hcard_eq : ∀ (hfun : n → α) (c : α),
      Fintype.card {i : n // hfun i = c} = (Multiset.map hfun Finset.univ.val).count c := by
    intro hfun c
    rw [Fintype.card_subtype, Finset.card_def, Finset.filter_val, Multiset.count_eq_card_filter_eq,
      Multiset.filter_map, Multiset.card_map]
    congr 1
    exact Multiset.filter_congr fun x _ => by simp [eq_comm]
  have hcard : ∀ c : α, Fintype.card {i : n // f i = c} = Fintype.card {i : n // g i = c} := by
    intro c
    rw [hcard_eq f c, hcard_eq g c, h]
  let e_fib : (c : α) → {i : n // f i = c} ≃ {i : n // g i = c} :=
    fun c => Fintype.equivOfCardEq (hcard c)
  let τ : Equiv.Perm n :=
    (Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight e_fib).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨τ, ?_⟩
  ext i
  have hprop : g (τ i) = f i := (e_fib (f i) ⟨i, rfl⟩).property
  exact hprop.symm

/-- **Hoffman–Wielandt Theorem for Normal Complex Matrices**
(Hoffman–Wielandt 1953, Theorem 1; Horn–Johnson Theorem 6.3.5; Bhatia Theorem VI.4.1):
for any two normal matrices `A, B : Matrix n n ℂ` and any enumerations `α, β : n → ℂ` of their
eigenvalues (counted with algebraic multiplicity via `charpoly`), there exists a permutation
`σ : Equiv.Perm n` such that
`∑ i, ‖α i - β (σ i)‖ ^ 2 ≤ ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2`. -/
theorem hoffman_wielandt_normal {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : IsStarNormal A) (hB : IsStarNormal B)
    {α β : n → ℂ}
    (hα : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (α i)))
    (hβ : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (β i))) :
    ∃ σ : Equiv.Perm n, ∑ i, ‖α i - β (σ i)‖ ^ 2 ≤ ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 := by
  obtain ⟨U, α', hAU⟩ := normal_exists_unitary_diagonalization hA
  obtain ⟨V, β', hBV⟩ := normal_exists_unitary_diagonalization hB
  have hchar_eq : ∀ (M : Matrix n n ℂ) (W : Matrix.unitaryGroup n ℂ) (γ γ' : n → ℂ),
      M = (W : Matrix n n ℂ) * Matrix.diagonal γ' * star (W : Matrix n n ℂ) →
      M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (γ i)) →
      ∃ τ : Equiv.Perm n, γ = γ' ∘ τ := by
    intro M W γ γ' hMW hγ
    have hchar' : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (γ' i)) := by
      rw [hMW, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        Matrix.mem_unitaryGroup_iff'.mp W.2, Matrix.one_mul, Matrix.charpoly_diagonal]
    have hroots : Multiset.map γ Finset.univ.val = Multiset.map γ' Finset.univ.val := by
      have h1 := congrArg Polynomial.roots (hγ.symm.trans hchar')
      rw [Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]),
        Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])] at h1
      simpa using h1
    exact exists_perm_of_multiset_map_eq hroots
  obtain ⟨τA, hτA⟩ := hchar_eq A U α α' hAU hα
  obtain ⟨τB, hτB⟩ := hchar_eq B V β β' hBV hβ
  obtain ⟨σ', hσ'⟩ := hoffman_wielandt_unitarily_diagonalizable U V α' β'
  rw [← hAU, ← hBV] at hσ'
  refine ⟨τA.trans (σ'.trans τB.symm), ?_⟩
  have hsum : ∑ i, ‖α i - β ((τA.trans (σ'.trans τB.symm)) i)‖ ^ 2 =
      ∑ i, ‖α' i - β' (σ' i)‖ ^ 2 := by
    rw [hτA, hτB]
    simpa [Function.comp_apply] using Equiv.sum_comp τA (fun j => ‖α' j - β' (σ' j)‖ ^ 2)
  rw [hsum]
  exact hσ'

end ComplexNormalSpectral

end TruthMines.Core.LinearAlgebra.Majorization
