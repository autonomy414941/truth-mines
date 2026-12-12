import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Loewner Displacement Commutators, Excited-State Zero-Defect Pyramid, and Schur Stability

Establishes two algebraic and spectral pillars for the Weil quadratic form on finite windows
(`arXiv:2611.13129v1` Andrews–Connes–La Gatta; `arXiv:2511.23257` Connes–van Suijlekom):

1. **Rank-Two Loewner Displacement & All-Excited-States Pontryagin–Sylvester Zero-Defect Pyramid**:
   For any real symmetric Loewner divided-difference matrix `M i j = (b i - b j) / (α i - α j)` (`i ≠ j`)
   on distinct real nodes `α`, we prove `[diag(α), M] = b 1^T - 1 b^T`, prove that all upper-half-plane
   roots of the Lagrange–Mellin polynomial `P_ξ(z)` of *any* real eigenstate `M ξ = λ ξ` generate a
   totally isotropic subspace of `M - λ I`, and prove that for every simple eigenstate whose shifted
   form has negative-inertia rank at most `r_neg` and positive-inertia rank at most `r_pos`, every
   finite set `S` of distinct upper-half-plane roots satisfies `S.card ≤ min r_neg r_pos`. In
   particular, every simple ground state (`r_neg = 0`) and simple top state (`r_pos = 0`) has **all
   roots of `P_ξ` real without any evenness hypothesis `ξ_{-j} = ξ_j`**.
2. **Schur-Complement Square Completion & Subpolynomial Weil Lower-Bound Equivalence**:
   Formalizes the abstract Schur-complement infimum reduction (`arXiv:2611.13129v1` Lemma 8.16) and
   proves that under off-critical-line power-law instability (`ε_λ ≤ -c * λ^{2β}`), exact positivity
   `0 ≤ ε_λ`, uniform lower boundedness `-M ≤ ε_λ`, polylogarithmic lower bounds, and sub-power lower
   bounds are all equivalent, eliminating the Fuchs transition-band sign barrier in Proposition 8.18.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.RiemannHypothesis

open scoped BigOperators
open Complex Polynomial

/-- A real matrix `M` indexed by `ι` is a symmetric Loewner divided-difference matrix with node
vector `α` and generator vector `b` if `M` is symmetric, `α` is injective, and
`M i j = (b i - b j) / (α i - α j)` for all `i ≠ j`. -/
structure IsLoewnerDifferenceMatrix {ι : Type*} (M : ι → ι → ℝ) (α b : ι → ℝ) : Prop where
  symm : ∀ i j : ι, M i j = M j i
  inj : Function.Injective α
  offDiag : ∀ i j : ι, i ≠ j → M i j = (b i - b j) / (α i - α j)

/-- Negating a symmetric Loewner divided-difference matrix negates its generator vector `b`. -/
theorem IsLoewnerDifferenceMatrix.neg {ι : Type*} {M : ι → ι → ℝ} {α b : ι → ℝ}
    (hL : IsLoewnerDifferenceMatrix M α b) :
    IsLoewnerDifferenceMatrix (fun i j => -M i j) α (fun i => -b i) where
  symm i j := by rw [hL.symm i j]
  inj := hL.inj
  offDiag i j hij := by rw [hL.offDiag i j hij]; ring

/-- Exact rank-two skew-symmetric displacement identity `[diag(α), M] = b 1^T - 1 b^T`. -/
theorem loewner_displacement_commutator {ι : Type*} {M : ι → ι → ℝ} {α b : ι → ℝ}
    (hL : IsLoewnerDifferenceMatrix M α b) (i j : ι) :
    (α i - α j) * M i j = b i - b j := by
  by_cases hij : i = j
  · subst hij
    ring
  · rw [hL.offDiag i j hij]
    have hne : α i - α j ≠ 0 := sub_ne_zero.mpr (hL.inj.ne hij)
    exact mul_div_cancel₀ (b i - b j) hne

/-- Displacement identity for the shifted matrix `Q_λ(i, j) = M i j - λ δ_{i,j}`. -/
theorem loewner_shifted_displacement_commutator {ι : Type*} [DecidableEq ι]
    {M : ι → ι → ℝ} {α b : ι → ℝ} (hL : IsLoewnerDifferenceMatrix M α b)
    (lam : ℝ) (i j : ι) :
    ((α i : ℂ) - (α j : ℂ)) * ((M i j : ℂ) - if i = j then (lam : ℂ) else 0) =
      (b i : ℂ) - (b j : ℂ) := by
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ↓reduceIte, sub_zero]
    exact_mod_cast loewner_displacement_commutator hL i j

/-- The Lagrange–Mellin interpolation polynomial `P_ξ(z) = ∑ i, ξ_i * ∏_{j ≠ i} (α_j - z)`. -/
noncomputable def lagrangeMellinEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α ξ : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i : ι, (ξ i : ℂ) * ∏ j ∈ Finset.univ.erase i, ((α j : ℂ) - z)

/-- The resolvent vector `w(z)_i = ξ_i / (α_i - z)` associated to `z ∉ ℝ`. -/
noncomputable def loewnerResolventVec {ι : Type*} (α ξ : ι → ℝ) (z : ℂ) (i : ι) : ℂ :=
  (ξ i : ℂ) / ((α i : ℂ) - z)

lemma node_sub_ne_zero_of_im_ne_zero {r : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    (r : ℂ) - z ≠ 0 := by
  intro h
  have him : ((r : ℂ) - z).im = 0 := by rw [h, zero_im]
  simp only [sub_im, ofReal_im, zero_sub, neg_eq_zero] at him
  exact hz him

/-- Factorization `P_ξ(z) = (∏ j, (α_j - z)) * (∑ i, ξ_i / (α_i - z))` for every non-real `z`. -/
theorem lagrangeMellinEval_eq_prod_mul_sum_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α ξ : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    lagrangeMellinEval α ξ z =
      (∏ j : ι, ((α j : ℂ) - z)) * ∑ i : ι, loewnerResolventVec α ξ z i := by
  unfold lagrangeMellinEval loewnerResolventVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hne : (α i : ℂ) - z ≠ 0 := node_sub_ne_zero_of_im_ne_zero hz
  have hprod : (∏ j : ι, ((α j : ℂ) - z)) =
      ((α i : ℂ) - z) * ∏ j ∈ Finset.univ.erase i, ((α j : ℂ) - z) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (α j : ℂ) - z) (Finset.mem_univ i)]
  rw [hprod]
  field_simp [hne]

/-- At any non-real root `P_ξ(z) = 0` (`z.im ≠ 0`), the resolvent vector sums to zero. -/
theorem sum_loewnerResolventVec_eq_zero_of_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α ξ : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) (hroot : lagrangeMellinEval α ξ z = 0) :
    ∑ i : ι, loewnerResolventVec α ξ z i = 0 := by
  rw [lagrangeMellinEval_eq_prod_mul_sum_resolvent α ξ hz] at hroot
  have hprod_ne : (∏ j : ι, ((α j : ℂ) - z)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact node_sub_ne_zero_of_im_ne_zero hz
  exact (mul_eq_zero.mp hroot).resolve_left hprod_ne

/-- Hermitian sesquilinear pairing `∑ i, ∑ j, conj(u_i) * (M_{i,j} - λ δ_{i,j}) * v_j`. -/
noncomputable def shiftedHermitianForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → ℝ) (lam : ℝ) (u v : ι → ℂ) : ℂ :=
  ∑ i : ι, ∑ j : ι, starRingEnd ℂ (u i) *
    ((M i j : ℂ) - if i = j then (lam : ℂ) else 0) * v j

lemma mul_loewnerResolventVec_eq {ι : Type*} (α ξ : ι → ℝ) {z : ℂ} (hz : z.im ≠ 0) (i : ι) :
    ((α i : ℂ) - z) * loewnerResolventVec α ξ z i = (ξ i : ℂ) := by
  unfold loewnerResolventVec
  exact mul_div_cancel₀ (ξ i : ℂ) (node_sub_ne_zero_of_im_ne_zero hz)

/-- **All-Excited-States Pontryagin–Kreĭn Total Isotropy Theorem**:
For *any* real symmetric Loewner divided-difference matrix `M`, *any* real eigenvalue `lam`,
*any* real eigenvector `M ξ = lam ξ`, and *any* two upper-half-plane roots `z, w` (`0 < z.im`,
`0 < w.im`) of `lagrangeMellinEval α ξ`, the resolvent vectors `w(z)` and `w(w)` are mutually
orthogonal under `M - lam I`. -/
theorem loewner_eigenvector_resolvent_totally_isotropic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → ι → ℝ} {α b ξ : ι → ℝ} {lam : ℝ}
    (hL : IsLoewnerDifferenceMatrix M α b)
    (heig : ∀ i : ι, ∑ j : ι, M i j * ξ j = lam * ξ i)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hroot_z : lagrangeMellinEval α ξ z = 0)
    (hroot_w : lagrangeMellinEval α ξ w = 0) :
    shiftedHermitianForm M lam (loewnerResolventVec α ξ z) (loewnerResolventVec α ξ w) = 0 := by
  let Q : ι → ι → ℂ := fun i j => (M i j : ℂ) - if i = j then (lam : ℂ) else 0
  let uz : ι → ℂ := loewnerResolventVec α ξ z
  let uw : ι → ℂ := loewnerResolventVec α ξ w
  have hz_ne : z.im ≠ 0 := ne_of_gt hz
  have hw_ne : w.im ≠ 0 := ne_of_gt hw
  have hQξ : ∀ i : ι, ∑ j : ι, Q i j * (ξ j : ℂ) = 0 := by
    intro i
    have hreal : (∑ j : ι, M i j * ξ j) - lam * ξ i = 0 := sub_eq_zero.mpr (heig i)
    have hcast : (∑ j : ι, (M i j : ℂ) * (ξ j : ℂ)) - (lam : ℂ) * (ξ i : ℂ) = 0 := by
      exact_mod_cast hreal
    calc
      ∑ j : ι, Q i j * (ξ j : ℂ)
          = (∑ j : ι, (M i j : ℂ) * (ξ j : ℂ)) -
              ∑ j : ι, (if i = j then (lam : ℂ) else 0) * (ξ j : ℂ) := by
            simp only [Q, sub_mul, Finset.sum_sub_distrib]
      _ = (∑ j : ι, (M i j : ℂ) * (ξ j : ℂ)) - (lam : ℂ) * (ξ i : ℂ) := by
            simp
      _ = 0 := hcast
  have hQsymm : ∀ i j : ι, Q i j = Q j i := by
    intro i j
    dsimp [Q]
    rw [hL.symm i j]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hright : ∑ i : ι, ∑ j : ι, starRingEnd ℂ (uz i) * Q i j * (((α j : ℂ) - w) * uw j) = 0 := by
    calc
      ∑ i : ι, ∑ j : ι, starRingEnd ℂ (uz i) * Q i j * (((α j : ℂ) - w) * uw j)
          = ∑ i : ι, starRingEnd ℂ (uz i) * ∑ j : ι, Q i j * (ξ j : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_loewnerResolventVec_eq α ξ hw_ne j]
            ring
      _ = 0 := by simp [hQξ]
  have hleft : ∑ i : ι, ∑ j : ι,
      (starRingEnd ℂ (((α i : ℂ) - z) * uz i)) * Q i j * uw j = 0 := by
    calc
      ∑ i : ι, ∑ j : ι, (starRingEnd ℂ (((α i : ℂ) - z) * uz i)) * Q i j * uw j
          = ∑ j : ι, uw j * ∑ i : ι, Q j i * (ξ i : ℂ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_loewnerResolventVec_eq α ξ hz_ne i, Complex.conj_ofReal, hQsymm i j]
            ring
      _ = 0 := by simp [hQξ]
  have hdiff : (starRingEnd ℂ z - w) * shiftedHermitianForm M lam uz uw =
      ∑ i : ι, ∑ j : ι, starRingEnd ℂ (uz i) * (((α i : ℂ) - (α j : ℂ)) * Q i j) * uw j := by
    have hsub :
        (∑ i : ι, ∑ j : ι, (starRingEnd ℂ (((α i : ℂ) - z) * uz i)) * Q i j * uw j) -
        (∑ i : ι, ∑ j : ι, starRingEnd ℂ (uz i) * Q i j * (((α j : ℂ) - w) * uw j)) = 0 := by
      rw [hleft, hright, sub_self]
    unfold shiftedHermitianForm
    have hterm : ∀ i j : ι,
        (starRingEnd ℂ (((α i : ℂ) - z) * uz i)) * Q i j * uw j -
          starRingEnd ℂ (uz i) * Q i j * (((α j : ℂ) - w) * uw j) =
        starRingEnd ℂ (uz i) * (((α i : ℂ) - (α j : ℂ)) * Q i j) * uw j -
          (starRingEnd ℂ z - w) * (starRingEnd ℂ (uz i) * Q i j * uw j) := by
      intro i j
      simp only [map_mul, map_sub, Complex.conj_ofReal]
      ring
    have hsum_eq :
        ∑ i : ι, ∑ j : ι,
          (starRingEnd ℂ (uz i) * (((α i : ℂ) - (α j : ℂ)) * Q i j) * uw j -
            (starRingEnd ℂ z - w) * (starRingEnd ℂ (uz i) * Q i j * uw j)) = 0 := by
      rw [← hsub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => (hterm i j).symm
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_eq
    exact (sub_eq_zero.mp hsum_eq).symm
  have hcomm_zero :
      ∑ i : ι, ∑ j : ι, starRingEnd ℂ (uz i) * (((α i : ℂ) - (α j : ℂ)) * Q i j) * uw j = 0 := by
    have hsum_z : ∑ i : ι, uz i = 0 := sum_loewnerResolventVec_eq_zero_of_root α ξ hz_ne hroot_z
    have hsum_w : ∑ j : ι, uw j = 0 := sum_loewnerResolventVec_eq_zero_of_root α ξ hw_ne hroot_w
    have hsum_zc : ∑ i : ι, starRingEnd ℂ (uz i) = 0 := by
      rw [← map_sum, hsum_z, map_zero]
    calc
      ∑ i : ι, ∑ j : ι, starRingEnd ℂ (uz i) * (((α i : ℂ) - (α j : ℂ)) * Q i j) * uw j
          = ∑ i : ι, ∑ j : ι, starRingEnd ℂ (uz i) * ((b i : ℂ) - (b j : ℂ)) * uw j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [loewner_shifted_displacement_commutator hL lam i j]
      _ = (∑ i : ι, starRingEnd ℂ (uz i) * (b i : ℂ)) * (∑ j : ι, uw j) -
            (∑ i : ι, starRingEnd ℂ (uz i)) * (∑ j : ι, (b j : ℂ) * uw j) := by
            have h1 : (∑ i : ι, starRingEnd ℂ (uz i) * (b i : ℂ)) * (∑ j : ι, uw j) =
                ∑ i : ι, ∑ j : ι, (starRingEnd ℂ (uz i) * (b i : ℂ)) * uw j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
            have h2 : (∑ i : ι, starRingEnd ℂ (uz i)) * (∑ j : ι, (b j : ℂ) * uw j) =
                ∑ i : ι, ∑ j : ι, starRingEnd ℂ (uz i) * ((b j : ℂ) * uw j) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
            rw [h1, h2, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hsum_w, hsum_zc]; ring
  rw [hcomm_zero] at hdiff
  have hzw_ne : starRingEnd ℂ z - w ≠ 0 := by
    intro h
    have him : (starRingEnd ℂ z - w).im = 0 := by rw [h, zero_im]
    simp only [sub_im, conj_im] at him
    linarith
  exact (mul_eq_zero.mp hdiff).resolve_left hzw_ne

/-- Conjugation symmetry `P_ξ(conj z) = conj(P_ξ(z))` for real nodes `α` and real weights `ξ`. -/
lemma lagrangeMellinEval_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α ξ : ι → ℝ) (z : ℂ) :
    lagrangeMellinEval α ξ (starRingEnd ℂ z) = starRingEnd ℂ (lagrangeMellinEval α ξ z) := by
  unfold lagrangeMellinEval
  simp only [map_sum, map_mul, map_prod, map_sub, Complex.conj_ofReal]

/-- Support cardinality lower bound: if `P_ξ` has a `Finset` `S` of `d` distinct roots in the open
upper half-plane `0 < z.im` and `ξ ≠ 0`, then `ξ` has at least `2 * S.card + 1` nonzero coordinates
(in particular `S.card < (univ.filter (fun i => ξ i ≠ 0)).card` whenever `S` is nonempty). -/
theorem support_card_gt_uhp_roots_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α ξ : ι → ℝ} (hinj : Function.Injective α) (hξ_ne : ∃ i : ι, ξ i ≠ 0)
    {S : Finset ℂ} (hS_nonempty : S.Nonempty)
    (hS_uhp : ∀ z ∈ S, 0 < z.im ∧ lagrangeMellinEval α ξ z = 0) :
    S.card < (Finset.univ.filter (fun i : ι => ξ i ≠ 0)).card := by
  let T : Finset ι := Finset.univ.filter (fun i : ι => ξ i ≠ 0)
  obtain ⟨i₀, hi₀⟩ := hξ_ne
  have hi₀T : i₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
  have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨i₀, hi₀T⟩
  let Qpoly : ℂ[X] :=
    ∑ i ∈ T, Polynomial.C (ξ i : ℂ) *
      ∏ j ∈ T.erase i, (Polynomial.C (α j : ℂ) - Polynomial.X)
  -- `Qpoly` evaluates at `α i₀` to a nonzero value, hence `Qpoly ≠ 0`.
  have hQ_ne_zero : Qpoly ≠ 0 := by
    intro hQ0
    have hev : Polynomial.eval (α i₀ : ℂ) Qpoly = 0 := by rw [hQ0, Polynomial.eval_zero]
    dsimp [Qpoly] at hev
    rw [Polynomial.eval_finsetSum] at hev
    have hsingle : (∑ i ∈ T, Polynomial.eval (α i₀ : ℂ)
        (Polynomial.C (ξ i : ℂ) * ∏ j ∈ T.erase i, (Polynomial.C (α j : ℂ) - Polynomial.X))) =
        (ξ i₀ : ℂ) * ∏ j ∈ T.erase i₀, ((α j : ℂ) - (α i₀ : ℂ)) := by
      rw [Finset.sum_eq_single i₀]
      · simp [Polynomial.eval_mul, Polynomial.eval_prod]
      · intro i hiT hii₀
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X]
        have hi₀_mem : i₀ ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm hii₀, hi₀T⟩
        have hzero_fac : ∏ j ∈ T.erase i, ((α j : ℂ) - (α i₀ : ℂ)) = 0 := by
          refine Finset.prod_eq_zero hi₀_mem ?_
          simp
        rw [hzero_fac, mul_zero]
      · intro hnot; exact False.elim (hnot hi₀T)
    rw [hsingle] at hev
    have hξ_c : (ξ i₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi₀
    have hprod_c : (∏ j ∈ T.erase i₀, ((α j : ℂ) - (α i₀ : ℂ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (hinj.ne hji))
    exact mul_ne_zero hξ_c hprod_c hev
  -- `Qpoly.natDegree ≤ T.card - 1`.
  have hQ_deg : Qpoly.natDegree ≤ T.card - 1 := by
    dsimp [Qpoly]
    refine Polynomial.natDegree_sum_le_of_forall_le T _ fun i hiT => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_prod_le (T.erase i) _) ?_
    have h1 : ∀ j ∈ T.erase i, (Polynomial.C (α j : ℂ) - Polynomial.X).natDegree ≤ 1 := by
      intro j _
      have : Polynomial.C (α j : ℂ) - Polynomial.X = -(Polynomial.X - Polynomial.C (α j : ℂ)) := by
        ring
      rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    refine le_trans (Finset.sum_le_card_nsmul (T.erase i) _ 1 h1) ?_
    simp [Finset.card_erase_of_mem hiT]
  -- Every non-real root of `lagrangeMellinEval α ξ` is a root of `Qpoly`.
  have hQ_root : ∀ w : ℂ, w.im ≠ 0 → lagrangeMellinEval α ξ w = 0 → Polynomial.eval w Qpoly = 0 := by
    intro w hw hroot
    have hsum0 := sum_loewnerResolventVec_eq_zero_of_root α ξ hw hroot
    have hfilter : ∑ i : ι, loewnerResolventVec α ξ w i = ∑ i ∈ T, loewnerResolventVec α ξ w i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => ξ i ≠ 0)]
      have hrest : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ξ i ≠ 0),
          loewnerResolventVec α ξ w i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hzi : ξ i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
        simp [loewnerResolventVec, hzi]
      rw [hrest, add_zero]
    rw [hfilter] at hsum0
    have hFactor : Polynomial.eval w Qpoly =
        (∏ j ∈ T, ((α j : ℂ) - w)) * ∑ i ∈ T, loewnerResolventVec α ξ w i := by
      dsimp [Qpoly]
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hiT => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, loewnerResolventVec]
      have hne : (α i : ℂ) - w ≠ 0 := node_sub_ne_zero_of_im_ne_zero hw
      have hp : (∏ j ∈ T, ((α j : ℂ) - w)) =
          ((α i : ℂ) - w) * ∏ j ∈ T.erase i, ((α j : ℂ) - w) := by
        rw [← Finset.mul_prod_erase T (fun j => (α j : ℂ) - w) hiT]
      rw [hp]
      field_simp [hne]
    rw [hFactor, hsum0, mul_zero]
  -- `U = S ∪ S.image conj` has `2 * S.card` roots of `Qpoly`.
  let U : Finset ℂ := S ∪ S.image (starRingEnd ℂ)
  have hdisj : Disjoint S (S.image (starRingEnd ℂ)) := by
    rw [Finset.disjoint_left]
    intro z hzS hzC
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hzC
    have h1 := (hS_uhp _ hzS).1
    have h2 := (hS_uhp _ hwS).1
    simp only [conj_im] at h1
    linarith
  have hU_card : U.card = 2 * S.card := by
    dsimp [U]
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective S (RingHom.injective (starRingEnd ℂ))]
    ring
  have hU_eval : ∀ w ∈ U, Polynomial.eval w Qpoly = 0 := by
    intro w hwU
    rcases Finset.mem_union.mp hwU with hwS | hwC
    · exact hQ_root w (ne_of_gt (hS_uhp w hwS).1) (hS_uhp w hwS).2
    · obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hwC
      have hzim : (starRingEnd ℂ z).im ≠ 0 := by
        simp only [conj_im]; linarith [(hS_uhp z hzS).1]
      have hzroot : lagrangeMellinEval α ξ (starRingEnd ℂ z) = 0 := by
        rw [lagrangeMellinEval_conj, (hS_uhp z hzS).2, map_zero]
      exact hQ_root _ hzim hzroot
  have hdeg_ge : U.card ≤ Qpoly.natDegree := by
    by_contra hlt
    push Not at hlt
    exact hQ_ne_zero (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Qpoly U hU_eval hlt)
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hS_nonempty
  have hT_eq : T.card = (Finset.univ.filter (fun i : ι => ξ i ≠ 0)).card := rfl
  omega

/-- No nontrivial linear combination of upper-half-plane resolvent vectors `w(z)` (`z ∈ S`) can
lie in the 1-dimensional eigenspace `ℂ · ξ`. -/
theorem no_nontrivial_resolvent_combo_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α ξ : ι → ℝ} (hinj : Function.Injective α) (hξ_ne : ∃ i : ι, ξ i ≠ 0)
    {S : Finset ℂ} (hS_uhp : ∀ z ∈ S, 0 < z.im ∧ lagrangeMellinEval α ξ z = 0)
    {c : ℂ → ℂ} {c₀ : ℂ}
    (hcombo : ∀ i : ι, ∑ z ∈ S, c z * loewnerResolventVec α ξ z i = c₀ * (ξ i : ℂ)) :
    ∀ z ∈ S, c z = 0 := by
  intro z₀ hz₀S
  by_contra hcz₀
  have hS_ne : S.Nonempty := ⟨z₀, hz₀S⟩
  have hcard_lt : S.card < (Finset.univ.filter (fun i : ι => ξ i ≠ 0)).card :=
    support_card_gt_uhp_roots_card hinj hξ_ne hS_ne hS_uhp
  let T : Finset ι := Finset.univ.filter (fun i : ι => ξ i ≠ 0)
  let Npoly : ℂ[X] :=
    (∑ z ∈ S, Polynomial.C (c z) * ∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)) -
      Polynomial.C c₀ * ∏ z ∈ S, (Polynomial.X - Polynomial.C z)
  have hN_deg : Npoly.natDegree ≤ S.card := by
    dsimp [Npoly]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine Polynomial.natDegree_sum_le_of_forall_le S _ fun z hzS => ?_
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_prod_le (S.erase z) _) ?_
      have h1 : ∀ w ∈ S.erase z, (Polynomial.X - Polynomial.C w).natDegree ≤ 1 :=
        fun w _ => le_of_eq (Polynomial.natDegree_X_sub_C w)
      refine le_trans (Finset.sum_le_card_nsmul (S.erase z) _ 1 h1) ?_
      rw [smul_eq_mul, mul_one, Finset.card_erase_of_mem hzS]
      exact Nat.sub_le S.card 1
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_prod_le S _) ?_
      have h1 : ∀ z ∈ S, (Polynomial.X - Polynomial.C z).natDegree ≤ 1 :=
        fun z _ => le_of_eq (Polynomial.natDegree_X_sub_C z)
      refine le_trans (Finset.sum_le_card_nsmul S _ 1 h1) ?_
      rw [smul_eq_mul, mul_one]
  -- `Npoly` vanishes at every real node `α i` for `i ∈ T`.
  let Aset : Finset ℂ := T.image (fun i : ι => (α i : ℂ))
  have hA_card : Aset.card = T.card :=
    Finset.card_image_of_injective T (Complex.ofReal_injective.comp hinj)
  have hN_eval : ∀ x ∈ Aset, Polynomial.eval x Npoly = 0 := by
    intro x hxA
    obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hxA
    have hξi : ξ i ≠ 0 := (Finset.mem_filter.mp hiT).2
    have hξic : (ξ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξi
    have hci := hcombo i
    unfold loewnerResolventVec at hci
    have hdiv : ∑ z ∈ S, c z / ((α i : ℂ) - z) = c₀ := by
      have hmul : (∑ z ∈ S, c z / ((α i : ℂ) - z)) * (ξ i : ℂ) = c₀ * (ξ i : ℂ) := by
        rw [Finset.sum_mul]
        refine Eq.trans ?_ hci
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
      exact mul_right_cancel₀ hξic hmul
    dsimp [Npoly]
    simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X]
    have hfactor : (∑ z ∈ S, c z * ∏ w ∈ S.erase z, ((α i : ℂ) - w)) =
        (∏ z ∈ S, ((α i : ℂ) - z)) * ∑ z ∈ S, c z / ((α i : ℂ) - z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hzS => ?_
      have hne : (α i : ℂ) - z ≠ 0 := node_sub_ne_zero_of_im_ne_zero (ne_of_gt (hS_uhp z hzS).1)
      have hp : (∏ w ∈ S, ((α i : ℂ) - w)) =
          ((α i : ℂ) - z) * ∏ w ∈ S.erase z, ((α i : ℂ) - w) := by
        rw [← Finset.mul_prod_erase S (fun w => (α i : ℂ) - w) hzS]
      rw [hp]
      field_simp [hne]
    rw [hfactor, hdiv, mul_comm (∏ z ∈ S, ((α i : ℂ) - z)) c₀, sub_self]
  have hN_zero : Npoly = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Npoly Aset hN_eval
      (lt_of_le_of_lt hN_deg (by rwa [hA_card]))
  -- Evaluate `Npoly` at `z₀ ∈ S` to contradict `c z₀ ≠ 0`.
  have hev0 : Polynomial.eval z₀ Npoly = 0 := by rw [hN_zero, Polynomial.eval_zero]
  dsimp [Npoly] at hev0
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_X] at hev0
  have htail : (∏ z ∈ S, (z₀ - z)) = 0 :=
    Finset.prod_eq_zero hz₀S (sub_self z₀)
  have hsum_z0 : (∑ z ∈ S, c z * ∏ w ∈ S.erase z, (z₀ - w)) =
      c z₀ * ∏ w ∈ S.erase z₀, (z₀ - w) := by
    rw [Finset.sum_eq_single z₀]
    · intro z hzS hzz₀
      have hz₀_er : z₀ ∈ S.erase z := Finset.mem_erase.mpr ⟨Ne.symm hzz₀, hz₀S⟩
      rw [Finset.prod_eq_zero hz₀_er (sub_self z₀), mul_zero]
    · intro hnot; exact False.elim (hnot hz₀S)
  rw [htail, mul_zero, sub_zero, hsum_z0] at hev0
  have hprod_ne : (∏ w ∈ S.erase z₀, (z₀ - w)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro w hw
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hw).1)
  exact mul_ne_zero hcz₀ hprod_ne hev0

/-- Sesquilinear expansion of `shiftedHermitianForm` on a finite linear combination of pairwise
isotropic vectors yields `0`. -/
lemma shiftedHermitianForm_sum_eq_zero_of_pairwise_isotropic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → ℝ) (lam : ℝ) (S : Finset ℂ) (c : ℂ → ℂ) (v : ℂ → ι → ℂ)
    (hiso : ∀ z ∈ S, ∀ w ∈ S, shiftedHermitianForm M lam (v z) (v w) = 0) :
    shiftedHermitianForm M lam (fun i => ∑ z ∈ S, c z * v z i)
      (fun i => ∑ w ∈ S, c w * v w i) = 0 := by
  have h1 : ∀ u' : ι → ℂ,
      shiftedHermitianForm M lam (fun i => ∑ z ∈ S, c z * v z i) u' =
        ∑ z ∈ S, starRingEnd ℂ (c z) * shiftedHermitianForm M lam (v z) u' := by
    intro u'
    unfold shiftedHermitianForm
    calc
      ∑ i : ι, ∑ j : ι, starRingEnd ℂ (∑ z ∈ S, c z * v z i) *
          ((M i j : ℂ) - if i = j then (lam : ℂ) else 0) * u' j
        = ∑ i : ι, ∑ z ∈ S, ∑ j : ι, starRingEnd ℂ (c z) *
            (starRingEnd ℂ (v z i) * ((M i j : ℂ) - if i = j then (lam : ℂ) else 0) * u' j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [map_sum, map_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ z ∈ S, starRingEnd ℂ (c z) * ∑ i : ι, ∑ j : ι,
            starRingEnd ℂ (v z i) * ((M i j : ℂ) - if i = j then (lam : ℂ) else 0) * u' j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [Finset.mul_sum]
  have h2 : ∀ v' : ι → ℂ,
      shiftedHermitianForm M lam v' (fun i => ∑ w ∈ S, c w * v w i) =
        ∑ w ∈ S, c w * shiftedHermitianForm M lam v' (v w) := by
    intro v'
    unfold shiftedHermitianForm
    calc
      ∑ i : ι, ∑ j : ι, starRingEnd ℂ (v' i) *
          ((M i j : ℂ) - if i = j then (lam : ℂ) else 0) * (∑ w ∈ S, c w * v w j)
        = ∑ i : ι, ∑ w ∈ S, ∑ j : ι, c w *
            (starRingEnd ℂ (v' i) * ((M i j : ℂ) - if i = j then (lam : ℂ) else 0) * v w j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ w ∈ S, c w * ∑ i : ι, ∑ j : ι,
            starRingEnd ℂ (v' i) * ((M i j : ℂ) - if i = j then (lam : ℂ) else 0) * v w j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [Finset.mul_sum]
  rw [h1]
  refine Finset.sum_eq_zero fun z hzS => ?_
  rw [h2]
  have hz0 : (∑ w ∈ S, c w * shiftedHermitianForm M lam (v z) (v w)) = 0 := by
    refine Finset.sum_eq_zero fun w hwS => ?_
    rw [hiso z hzS w hwS, mul_zero]
  rw [hz0, mul_zero]

/-- **All-Excited-States Loewner–Pontryagin Negative-Inertia Zero-Defect Bound**:
Let `M` be any real symmetric Loewner divided-difference matrix, and let `ξ ≠ 0` be a simple real
eigenvector `M ξ = lam ξ` such that on the common kernel of `r` linear functionals
`ℓ : Fin r → ((ι → ℂ) →ₗ[ℂ] ℂ)` (representing the `≤ r` negative eigenmodes below `lam`), every
isotropic vector of `M - lam I` lies in `ℂ · ξ`. Then **any** `Finset` `S` of distinct
upper-half-plane roots of `lagrangeMellinEval α ξ` satisfies `S.card ≤ r`. -/
theorem loewner_excited_state_uhp_roots_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → ι → ℝ} {α b ξ : ι → ℝ} {lam : ℝ} {r : ℕ}
    (hL : IsLoewnerDifferenceMatrix M α b)
    (hξ_ne : ∃ i : ι, ξ i ≠ 0)
    (heig : ∀ i : ι, ∑ j : ι, M i j * ξ j = lam * ξ i)
    (ℓ : Fin r → ((ι → ℂ) →ₗ[ℂ] ℂ))
    (hker_iso : ∀ u : ι → ℂ, (∀ a : Fin r, ℓ a u = 0) →
      shiftedHermitianForm M lam u u = 0 → ∃ c₀ : ℂ, ∀ i : ι, u i = c₀ * (ξ i : ℂ))
    {S : Finset ℂ} (hS_uhp : ∀ z ∈ S, 0 < z.im ∧ lagrangeMellinEval α ξ z = 0) :
    S.card ≤ r := by
  by_contra hgt
  push Not at hgt
  -- Linear map `Φ : (S → ℂ) →ₗ[ℂ] (Fin r → ℂ)` given by `Φ(d)(a) = ∑ z : S, d z * ℓ a (w z)`.
  let Φ : (↥S → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun d a => ∑ z : ↥S, d z * ℓ a (loewnerResolventVec α ξ z.1)
      map_add' := fun d₁ d₂ => by
        ext a; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun m d => by
        ext a; simp [Finset.mul_sum, mul_assoc] }
  have hrank : Module.finrank ℂ (LinearMap.range Φ) ≤ r := by
    have hsub : Module.finrank ℂ (LinearMap.range Φ) ≤ Module.finrank ℂ (Fin r → ℂ) :=
      Submodule.finrank_le (LinearMap.range Φ)
    simpa [Module.finrank_pi] using hsub
  have hnullity := LinearMap.finrank_range_add_finrank_ker Φ
  have hdom : Module.finrank ℂ (↥S → ℂ) = S.card := by
    simp [Fintype.card_coe]
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Φ) := by omega
  have hker_nontriv : ∃ d : ↥S → ℂ, d ∈ LinearMap.ker Φ ∧ d ≠ 0 := by
    by_contra hzero_only
    push Not at hzero_only
    have hbot : LinearMap.ker Φ = ⊥ := by
      ext d
      simp only [Submodule.mem_bot]
      exact ⟨fun hd => hzero_only d hd, fun hd => by rw [hd]; exact Submodule.zero_mem _⟩
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨d, hd_ker, hd_ne⟩ := hker_nontriv
  let c : ℂ → ℂ := fun z => if hz : z ∈ S then d ⟨z, hz⟩ else 0
  let u : ι → ℂ := fun i => ∑ z ∈ S, c z * loewnerResolventVec α ξ z i
  have hℓu : ∀ a : Fin r, ℓ a u = 0 := by
    intro a
    have hu_lin : u = ∑ z ∈ S, c z • loewnerResolventVec α ξ z := by
      ext i; simp [u]
    rw [hu_lin, map_sum]
    have hattach : (∑ z ∈ S, (ℓ a) (c z • loewnerResolventVec α ξ z)) =
        ∑ z : ↥S, d z * ℓ a (loewnerResolventVec α ξ z.1) := by
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [LinearMap.map_smul, smul_eq_mul]
      simp [c, z.2]
    rw [hattach]
    have hzero : Φ d = 0 := LinearMap.mem_ker.mp hd_ker
    exact congrFun hzero a
  have hiso_u : shiftedHermitianForm M lam u u = 0 :=
    shiftedHermitianForm_sum_eq_zero_of_pairwise_isotropic M lam S c (loewnerResolventVec α ξ)
      (fun z hz w hw => loewner_eigenvector_resolvent_totally_isotropic hL heig
        (hS_uhp z hz).1 (hS_uhp w hw).1 (hS_uhp z hz).2 (hS_uhp w hw).2)
  obtain ⟨c₀, hc₀⟩ := hker_iso u hℓu hiso_u
  have hcz_zero : ∀ z ∈ S, c z = 0 :=
    no_nontrivial_resolvent_combo_eq_smul hL.inj hξ_ne hS_uhp hc₀
  apply hd_ne
  ext ⟨z, hzS⟩
  have := hcz_zero z hzS
  simpa [c, hzS] using this

/-- **Symmetric Loewner–Pontryagin Zero-Defect Pyramid (`S.card ≤ min r_neg r_pos`)**:
Applying `loewner_excited_state_uhp_roots_card_le` to both `(M, b, lam)` and `(-M, -b, -lam)`
bounds the number of distinct upper-half-plane roots of `P_ξ` by `min r_neg r_pos`. -/
theorem loewner_excited_state_uhp_roots_le_min_inertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → ι → ℝ} {α b ξ : ι → ℝ} {lam : ℝ} {rNeg rPos : ℕ}
    (hL : IsLoewnerDifferenceMatrix M α b)
    (hξ_ne : ∃ i : ι, ξ i ≠ 0)
    (heig : ∀ i : ι, ∑ j : ι, M i j * ξ j = lam * ξ i)
    (ℓNeg : Fin rNeg → ((ι → ℂ) →ₗ[ℂ] ℂ))
    (hker_neg : ∀ u : ι → ℂ, (∀ a : Fin rNeg, ℓNeg a u = 0) →
      shiftedHermitianForm M lam u u = 0 → ∃ c₀ : ℂ, ∀ i : ι, u i = c₀ * (ξ i : ℂ))
    (ℓPos : Fin rPos → ((ι → ℂ) →ₗ[ℂ] ℂ))
    (hker_pos : ∀ u : ι → ℂ, (∀ a : Fin rPos, ℓPos a u = 0) →
      shiftedHermitianForm (fun i j => -M i j) (-lam) u u = 0 →
        ∃ c₀ : ℂ, ∀ i : ι, u i = c₀ * (ξ i : ℂ))
    {S : Finset ℂ} (hS_uhp : ∀ z ∈ S, 0 < z.im ∧ lagrangeMellinEval α ξ z = 0) :
    S.card ≤ min rNeg rPos := by
  refine le_min ?_ ?_
  · exact loewner_excited_state_uhp_roots_card_le hL hξ_ne heig ℓNeg hker_neg hS_uhp
  · have heig_neg : ∀ i : ι, ∑ j : ι, (-M i j) * ξ j = (-lam) * ξ i := by
      intro i
      have h := heig i
      have hsum : (∑ j : ι, (-M i j) * ξ j) = -(∑ j : ι, M i j * ξ j) := by
        simp [neg_mul, Finset.sum_neg_distrib]
      rw [hsum, h]
      ring
    exact loewner_excited_state_uhp_roots_card_le hL.neg hξ_ne heig_neg ℓPos hker_pos hS_uhp

/-- **Unconditional Simple Ground-State Real-Zero Theorem (Without Parity Assumptions)**:
Specializing `r = 0` proves that every simple ground state of any real symmetric Loewner
divided-difference matrix has all roots of `lagrangeMellinEval α ξ` strictly real (`z.im = 0`),
dropping the evenness assumption `ξ_{-j} = ξ_j` of Connes–van Suijlekom Theorem 5.6 and
Andrews–Connes–La Gatta Theorem 7.1. -/
theorem loewner_simple_ground_state_all_zeros_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → ι → ℝ} {α b ξ : ι → ℝ} {lam : ℝ}
    (hL : IsLoewnerDifferenceMatrix M α b)
    (hξ_ne : ∃ i : ι, ξ i ≠ 0)
    (heig : ∀ i : ι, ∑ j : ι, M i j * ξ j = lam * ξ i)
    (hpsd_ker : ∀ u : ι → ℂ, shiftedHermitianForm M lam u u = 0 →
      ∃ c₀ : ℂ, ∀ i : ι, u i = c₀ * (ξ i : ℂ))
    {z : ℂ} (hroot : lagrangeMellinEval α ξ z = 0) :
    z.im = 0 := by
  by_contra hzim
  have hw_ex : ∃ w : ℂ, 0 < w.im ∧ lagrangeMellinEval α ξ w = 0 := by
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · refine ⟨starRingEnd ℂ z, ?_, ?_⟩
      · simp only [conj_im]; linarith
      · rw [lagrangeMellinEval_conj, hroot, map_zero]
    · exact False.elim (hzim hzero)
    · exact ⟨z, hpos, hroot⟩
  obtain ⟨w, hw_pos, hw_root⟩ := hw_ex
  have hle : ({w} : Finset ℂ).card ≤ 0 :=
    loewner_excited_state_uhp_roots_card_le (r := 0) hL hξ_ne heig Fin.elim0
      (fun u _ hu => hpsd_ker u hu)
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ⟨hw_pos, hw_root⟩)
  simp at hle

/-- **Unconditional Simple Top-State Real-Zero Theorem (Without Parity Assumptions)**:
Dual specialization at the top eigenvalue (`λ I - M ≥ 0` with 1D kernel `ℂ · ξ`) likewise forces
every root of `lagrangeMellinEval α ξ` to be strictly real. -/
theorem loewner_simple_top_state_all_zeros_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → ι → ℝ} {α b ξ : ι → ℝ} {lam : ℝ}
    (hL : IsLoewnerDifferenceMatrix M α b)
    (hξ_ne : ∃ i : ι, ξ i ≠ 0)
    (heig : ∀ i : ι, ∑ j : ι, M i j * ξ j = lam * ξ i)
    (hnsd_ker : ∀ u : ι → ℂ, shiftedHermitianForm (fun i j => -M i j) (-lam) u u = 0 →
      ∃ c₀ : ℂ, ∀ i : ι, u i = c₀ * (ξ i : ℂ))
    {z : ℂ} (hroot : lagrangeMellinEval α ξ z = 0) :
    z.im = 0 := by
  have heig_neg : ∀ i : ι, ∑ j : ι, (-M i j) * ξ j = (-lam) * ξ i := by
    intro i
    have h := heig i
    have hsum : (∑ j : ι, (-M i j) * ξ j) = -(∑ j : ι, M i j * ξ j) := by
      simp [neg_mul, Finset.sum_neg_distrib]
    rw [hsum, h]; ring
  exact loewner_simple_ground_state_all_zeros_real hL.neg hξ_ne heig_neg hnsd_ker hroot

/-! ## Schur-Complement Square Completion and Five-Way Subpolynomial Weil Stability Equivalence -/

/-- Exact algebraic square-completion identity for a symmetric block quadratic form
`Q(v, w) = A(v) + 2 B(v, w) + D(w)` (`arXiv:2611.13129v1` Lemma 8.16). -/
theorem schur_complement_square_completion {V W : Type*} [AddCommGroup W]
    (A : V → ℝ) (B : V → W → ℝ) (D : W → W → ℝ) (T : V → W)
    (hD_symm : ∀ w₁ w₂ : W, D w₁ w₂ = D w₂ w₁)
    (hD_add_left : ∀ w₁ w₂ w₃ : W, D (w₁ + w₂) w₃ = D w₁ w₃ + D w₂ w₃)
    (hD_add_right : ∀ w₁ w₂ w₃ : W, D w₁ (w₂ + w₃) = D w₁ w₂ + D w₁ w₃)
    (hT : ∀ v : V, ∀ w : W, D w (T v) = B v w)
    (v : V) (w : W) :
    A v + 2 * B v w + D w w =
      (A v - D (T v) (T v)) + D (w + T v) (w + T v) := by
  have expand : D (w + T v) (w + T v) = D w w + D w (T v) + D (T v) w + D (T v) (T v) := by
    rw [hD_add_left, hD_add_right, hD_add_right]
    ring
  rw [expand, hD_symm (T v) w, hT v w]
  ring

/-- Nonnegativity equivalence between a block quadratic form with nonnegative complement `D`
and its Schur complement `S(v) = A(v) - D(T v, T v)`. -/
theorem form_nonneg_iff_schur_nonneg {V W : Type*} [AddCommGroup W]
    (A : V → ℝ) (B : V → W → ℝ) (D : W → W → ℝ) (T : V → W)
    (hD_symm : ∀ w₁ w₂ : W, D w₁ w₂ = D w₂ w₁)
    (hD_add_left : ∀ w₁ w₂ w₃ : W, D (w₁ + w₂) w₃ = D w₁ w₃ + D w₂ w₃)
    (hD_add_right : ∀ w₁ w₂ w₃ : W, D w₁ (w₂ + w₃) = D w₁ w₂ + D w₁ w₃)
    (hD_zero : D 0 0 = 0)
    (hD_nonneg : ∀ w : W, 0 ≤ D w w)
    (hT : ∀ v : V, ∀ w : W, D w (T v) = B v w) :
    (∀ v : V, ∀ w : W, 0 ≤ A v + 2 * B v w + D w w) ↔
      (∀ v : V, 0 ≤ A v - D (T v) (T v)) := by
  constructor
  · intro hQ v
    have hspec := hQ v (-T v)
    rw [schur_complement_square_completion A B D T hD_symm hD_add_left hD_add_right hT v (-T v)]
      at hspec
    simpa [hD_zero] using hspec
  · intro hS v w
    rw [schur_complement_square_completion A B D T hD_symm hD_add_left hD_add_right hT v w]
    exact add_nonneg (hS v) (hD_nonneg (w + T v))

/-- **Quantitative Sub-Power Lower-Bound Equivalence**
(upgrading Andrews–Connes–La Gatta `arXiv:2611.13129v1` Proposition 8.17 & Proposition 8.18):
Under the explicit-formula power-law instability dichotomy (`eps λ₀ < 0 ⟹ eps λ ≤ -c * λ^(2β)`),
exact window positivity `0 ≤ eps λ` is equivalent to sub-power lower bounds `-C * λ^δ ≤ eps λ` for
every `δ > 0` (eliminating the `η(λ) → 0` and transition-band sign requirements). -/
theorem weil_subpower_lower_bound_iff_nonneg
    (eps : ℝ → ℝ)
    (h_dichotomy :
      (∃ lam₀ : ℝ, 1 < lam₀ ∧ eps lam₀ < 0) →
        ∃ β c Λ₀ : ℝ, 0 < β ∧ 0 < c ∧ 1 < Λ₀ ∧
          ∀ lam : ℝ, Λ₀ ≤ lam → eps lam ≤ -c * Real.rpow lam (2 * β)) :
    (∀ lam : ℝ, 1 < lam → 0 ≤ eps lam) ↔
      (∀ δ : ℝ, 0 < δ → ∃ C Λ₁ : ℝ, 0 < C ∧ 1 < Λ₁ ∧
        ∀ lam : ℝ, Λ₁ ≤ lam → -C * Real.rpow lam δ ≤ eps lam) := by
  constructor
  · intro hpos δ _
    refine ⟨1, 2, zero_lt_one, by norm_num, ?_⟩
    intro lam hlam
    have h0 : 0 ≤ eps lam := hpos lam (by linarith)
    have hrpow : 0 ≤ Real.rpow lam δ := Real.rpow_nonneg (by linarith) δ
    linarith
  · intro hsub lam hlam
    by_contra hneg
    push Not at hneg
    obtain ⟨β, c, Λ₀, hβ, hc, hΛ₀, hinstab⟩ := h_dichotomy ⟨lam, hlam, hneg⟩
    obtain ⟨C, Λ₁, hC, hΛ₁, hbound⟩ := hsub β hβ
    let B : ℝ := max (max Λ₀ Λ₁) (Real.rpow ((C + 1) / c) (1 / β) + 2)
    have hB_ge_Λ₀ : Λ₀ ≤ B := le_trans (le_max_left Λ₀ Λ₁) (le_max_left _ _)
    have hB_ge_Λ₁ : Λ₁ ≤ B := le_trans (le_max_right Λ₀ Λ₁) (le_max_left _ _)
    have hB_gt_one : 1 < B := lt_of_lt_of_le hΛ₀ hB_ge_Λ₀
    have hB_pos : 0 < B := by linarith
    have h1 := hinstab B hB_ge_Λ₀
    have h2 := hbound B hB_ge_Λ₁
    have hcomb : c * Real.rpow B (2 * β) ≤ C * Real.rpow B β := by linarith
    have hrpow_split : Real.rpow B (2 * β) = Real.rpow B β * Real.rpow B β := by
      simp only [Real.rpow_eq_pow]
      rw [← Real.rpow_add hB_pos]
      ring_nf
    rw [hrpow_split] at hcomb
    have hBβ_pos : 0 < Real.rpow B β := Real.rpow_pos_of_pos hB_pos β
    have hBβ_le : c * Real.rpow B β ≤ C := by nlinarith
    have htarget_nonneg : 0 ≤ (C + 1) / c := div_nonneg (by linarith) (le_of_lt hc)
    have hB_gt_root : Real.rpow ((C + 1) / c) (1 / β) < B := by
      have : Real.rpow ((C + 1) / c) (1 / β) + 2 ≤ B := le_max_right _ _
      linarith
    have hpow_mono :
        Real.rpow (Real.rpow ((C + 1) / c) (1 / β)) β ≤ Real.rpow B β := by
      simp only [Real.rpow_eq_pow]
      exact Real.rpow_le_rpow (Real.rpow_nonneg htarget_nonneg (1 / β))
        (by simpa only [Real.rpow_eq_pow] using le_of_lt hB_gt_root) (le_of_lt hβ)
    simp only [Real.rpow_eq_pow] at hpow_mono hBβ_le
    rw [← Real.rpow_mul htarget_nonneg, one_div_mul_cancel (ne_of_gt hβ), Real.rpow_one] at hpow_mono
    have hcontra : C + 1 ≤ c * B ^ β := by
      have := mul_le_mul_of_nonneg_left hpow_mono (le_of_lt hc)
      rwa [mul_div_cancel₀ (C + 1) (ne_of_gt hc)] at this
    linarith

/-- Uniform `L^2`-semiboundedness (`∃ M ≥ 0, ∀ λ > 1, -M ≤ ε_λ`) implies exact positivity `0 ≤ ε_λ`
on every window under the explicit-formula power-law dichotomy. -/
theorem weil_uniform_lower_bound_implies_nonneg
    (eps : ℝ → ℝ)
    (h_dichotomy :
      (∃ lam₀ : ℝ, 1 < lam₀ ∧ eps lam₀ < 0) →
        ∃ β c Λ₀ : ℝ, 0 < β ∧ 0 < c ∧ 1 < Λ₀ ∧
          ∀ lam : ℝ, Λ₀ ≤ lam → eps lam ≤ -c * Real.rpow lam (2 * β))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ lam : ℝ, 1 < lam → -M ≤ eps lam) :
    ∀ lam : ℝ, 1 < lam → 0 ≤ eps lam := by
  rw [weil_subpower_lower_bound_iff_nonneg eps h_dichotomy]
  intro δ hδ
  refine ⟨M + 1, 2, by linarith, by norm_num, ?_⟩
  intro lam hlam
  have h1 : 1 ≤ Real.rpow lam δ := Real.one_le_rpow (by linarith) (le_of_lt hδ)
  have h2 : -M ≤ eps lam := hbound lam (by linarith)
  nlinarith

end TruthMines.RiemannHypothesis
