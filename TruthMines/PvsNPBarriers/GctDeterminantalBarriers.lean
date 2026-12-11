import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# GCT Orbit-Closure Blindness and All-Characteristic Kernel-Degree Determinantal Complexity Bounds

This module formalizes three interlocking results on Geometric Complexity Theory (GCT) and exact
versus border determinantal complexity (`VP` vs. `VNP` and `VP̄` vs. `VNP`):

1. **All-Characteristic Kernel-Degree Determinantal Complexity Bound and Sharpness**:
   Generalizing Karthik Sheshadri (*Determinant boundaries and gaps in determinantal complexity*,
   `arXiv:2611.03554v1`, Theorem 3.1, Corollary 3.2, and §3.1–3.2) from `ℂ` to arbitrary integral
   domains `K` of **arbitrary characteristic** `p ≥ 0`:
   - Using a derivative-free `Matrix.det_adjugate` cancellation argument (`det(adj M) = f^{m - 1}`
     versus `det(f • Q) = f^m det Q`), we eliminate Sheshadri's characteristic-zero partial-
     derivative step (`∂f/∂x_i ≠ 0`), so the theorem holds even in positive characteristic.
   - For every prime homogeneous polynomial `f ∈ MvPolynomial σ K` of degree `d ≥ 1` and every
     `m × m` polynomial matrix `M` with `det M = f`, entry degrees `≤ e` (`1 ≤ e`), and free
     rank-one cokernel `(R^ι ⧸ im(M mod f)) ≃ₗ[R] R` over `R = K[X]/(f)`, we prove
     `2 * d ≤ (m + 1) * e` (and `2 * d - 1 ≤ m` for affine-linear matrices `e = 1`, `d ≥ 2`).
   - We prove sharpness for every `d = k + 2 ≥ 2` via the `(2d - 1) × (2d - 1)` two-path algebraic
     branching program (ABP) matrix `twoPathAbpMatrix`, proving both `det M_d = ∏ x_i + ∏ y_i` and
     `HasFreeRankOneCokernel (twoPathPolynomial x y) (twoPathAbpMatrix x y)` over every commutative
     ring, as well as Sheshadri's §3.1 `3 × 3` origin-regular non-free-cokernel cubic witness.

2. **Landsberg–Manivel–Ressayre / Sheshadri Odd-Skew Border Limit and General `(k + 7) × (k + 7)`
   Padded Affine Determinantal Representation** (`arXiv:2611.03554v1`, §2 Eq. (2) & §6.2):
   - Over every commutative ring `R`, the `3 × 3` odd-skew pencil `oddSkewMatrix x + t • S` has
     `adj(oddSkewMatrix x) = x xᵀ` and exact determinant `t * (xᵀ S x) + t^3 * det S`, witnessing
     border determinantal complexity `dc_border(Q_{3,0}) ≤ 3` despite `dc_ℂ(Q_{3,0}) = 7`.
   - For every padding dimension `k : ℕ` and every (even singular) `k × k` matrix `Z`, the explicit
     `(k + 7) × (k + 7)` affine block matrix `paddedOddSkewMatrix x S U V Z` has determinant
     `(det Z) * (xᵀ S x) - xᵀ U adj(Z) V x`, witnessing `dc(Q_{3, n - 3}) ≤ n + 4`.

3. **GCT Homogeneous Orbit-Closure Invariant Blindness** (Mulmuley–Sohoni, *SIAM J. Comput.* 2001;
   Bürgisser–Ikenmeyer–Panova, *J. Amer. Math. Soc.* 2019, `arXiv:1604.06431`):
   - Over every commutative ring `R`, any homogeneous polynomial invariant `I ∈ MvPolynomial ι R`
     that vanishes along a shifted polynomial degeneration pencil `X^k • Q(X)` in `Polynomial R`
     must vanish identically on the border limit `f = Q(0)` (cancelling monic `X^{k δ}` without
     needing domain hypotheses).
   - Instantiated with the `3 × 3` odd-skew border pencil, every homogeneous invariant vanishing on
     `3 × 3` determinants over `Polynomial R` vanishes on `Q_{3,0}(x, S)`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.PvsNPBarriers

/-! ## Section 1: All-Characteristic Kernel-Degree Determinantal Complexity Bound -/

/-- Free rank-one cokernel condition `coker_{S/(f)}(M mod f) ≃_{S/(f)} S/(f)` for a square matrix
`M` over a commutative ring `S` modulo the principal ideal `(f)`. -/
abbrev HasFreeRankOneCokernel {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
    (f : S) (M : Matrix ι ι S) : Prop :=
  let I := Ideal.span ({f} : Set S)
  Nonempty
    (((ι → (S ⧸ I)) ⧸ LinearMap.range ((Ideal.Quotient.mk I).mapMatrix M).mulVecLin) ≃ₗ[S ⧸ I]
      (S ⧸ I))

/-- Every entry of `det M` has total degree at most `card ι * e` when all entries of `M` have
total degree at most `e`. -/
lemma totalDegree_det_le {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ R)) (e : ℕ)
    (hdeg : ∀ i j : ι, (M i j).totalDegree ≤ e) :
    M.det.totalDegree ≤ Fintype.card ι * e := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun π _ => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i : ι, (M (π i) i).totalDegree ≤ ∑ _i : ι, e :=
      Finset.sum_le_sum fun i _ => hdeg (π i) i
    _ = Fintype.card ι * e := by
      simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Every cofactor entry `(M.adjugate i j)` of an `m × m` polynomial matrix `M` with entry degrees
at most `e` has total degree at most `(m - 1) * e`. -/
lemma totalDegree_adjugate_entry_le {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ R)) (e : ℕ)
    (hdeg : ∀ a b : ι, (M a b).totalDegree ≤ e) (i j : ι) :
    (M.adjugate i j).totalDegree ≤ (Fintype.card ι - 1) * e := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun π _ => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hsum :
      ∑ k : ι, (M.updateRow j (Pi.single i 1) (π k) k).totalDegree ≤
        ∑ k ∈ Finset.univ.erase (π.symm j), e := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (π.symm j))]
    have hzero :
        (M.updateRow j (Pi.single i 1) (π (π.symm j)) (π.symm j)).totalDegree = 0 := by
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
      by_cases hki : π.symm j = i
      · subst hki
        simp
      · simp [Pi.single_eq_of_ne hki]
    rw [hzero, zero_add]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_ne : π k ≠ j := by
      intro hEq
      have : k = π.symm j := by simpa [hEq] using (π.symm_apply_apply k).symm
      exact (Finset.ne_of_mem_erase hk) this
    rw [Matrix.updateRow_ne hk_ne]
    exact hdeg (π k) k
  refine hsum.trans ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    smul_eq_mul]

/-- **Derivative-free nonvanishing of `adj(M) mod f` in arbitrary characteristic**:
over any integral domain `K`, if `M` is an `m × m` matrix (`m ≥ 1`) over `MvPolynomial σ K` with
`M.det = f` and `1 ≤ f.totalDegree`, then `f` cannot divide every entry of `M.adjugate`. -/
lemma exists_adjugate_entry_not_dvd {K σ ι : Type*} [CommRing K] [IsDomain K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι (MvPolynomial σ K)) (f : MvPolynomial σ K)
    (hdet : M.det = f) (hdf : 1 ≤ f.totalDegree) :
    ∃ i j : ι, ¬ (f ∣ M.adjugate i j) := by
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, MvPolynomial.totalDegree_zero] at hdf
    omega
  by_contra hAll
  push Not at hAll
  choose Q hQ using fun p : ι × ι => hAll p.1 p.2
  let QMat : Matrix ι ι (MvPolynomial σ K) := fun i j => Q (i, j)
  have hadj : M.adjugate = f • QMat := by
    funext i j
    exact hQ (i, j)
  have hm_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hdet_adj : M.adjugate.det = f ^ (Fintype.card ι - 1) := by
    rw [Matrix.det_adjugate, hdet]
  have hdet_smul : (f • QMat).det = f ^ (Fintype.card ι - 1) * (f * QMat.det) := by
    rw [Matrix.det_smul]
    have hpow : f ^ Fintype.card ι = f ^ (Fintype.card ι - 1) * f := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    rw [hpow, mul_assoc]
  have hEq : f ^ (Fintype.card ι - 1) * 1 = f ^ (Fintype.card ι - 1) * (f * QMat.det) := by
    calc
      f ^ (Fintype.card ι - 1) * 1 = M.adjugate.det := by rw [mul_one, hdet_adj]
      _ = (f • QMat).det := by rw [hadj]
      _ = f ^ (Fintype.card ι - 1) * (f * QMat.det) := hdet_smul
  have hUnit : (1 : MvPolynomial σ K) = f * QMat.det :=
    mul_left_cancel₀ (pow_ne_zero _ hf_ne) hEq
  have hdvd_one : f ∣ (1 : MvPolynomial σ K) := ⟨QMat.det, hUnit⟩
  have hle_zero : f.totalDegree ≤ (1 : MvPolynomial σ K).totalDegree :=
    MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd_one one_ne_zero
  rw [MvPolynomial.totalDegree_one] at hle_zero
  omega

/-- Top homogeneous component of a product of multivariate polynomials. -/
lemma homogeneousComponent_mul_top {R σ : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      MvPolynomial.homogeneousComponent p.totalDegree p *
        MvPolynomial.homogeneousComponent q.totalDegree q := by
  let α := p.totalDegree
  let β := q.totalDegree
  have hp : (∑ i ∈ Finset.range (α + 1), MvPolynomial.homogeneousComponent i p) = p :=
    MvPolynomial.sum_homogeneousComponent p
  have hq : (∑ j ∈ Finset.range (β + 1), MvPolynomial.homogeneousComponent j q) = q :=
    MvPolynomial.sum_homogeneousComponent q
  conv_lhs => arg 2; rw [← hp, ← hq]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  have hterm :
      ∀ i ∈ Finset.range (α + 1), ∀ j ∈ Finset.range (β + 1),
        MvPolynomial.homogeneousComponent (α + β)
            (MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q) =
          if i = α ∧ j = β then
            MvPolynomial.homogeneousComponent α p * MvPolynomial.homogeneousComponent β q
          else 0 := by
    intro i hi j hj
    have hmem :
        MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q ∈
          MvPolynomial.homogeneousSubmodule σ R (i + j) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous i p).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j q)
    rw [MvPolynomial.homogeneousComponent_of_mem hmem]
    have hi_le : i ≤ α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : j ≤ β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hij : i = α ∧ j = β
    · rcases hij with ⟨rfl, rfl⟩
      simp
    · have hne : α + β ≠ i + j := by omega
      simp [hij, hne]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj]
  have hinner :
      ∀ i ∈ Finset.range (α + 1),
        (∑ j ∈ Finset.range (β + 1),
          if i = α ∧ j = β then
            MvPolynomial.homogeneousComponent α p * MvPolynomial.homogeneousComponent β q
          else 0) =
          if i = α then
            MvPolynomial.homogeneousComponent α p * MvPolynomial.homogeneousComponent β q
          else 0 := by
    intro i _hi
    by_cases hiα : i = α
    · subst hiα
      simp [Finset.mem_range]
    · simp [hiα]
  rw [Finset.sum_congr rfl hinner]
  simp [Finset.mem_range]
  rfl

/-- Every homogeneous component of `g * f` is divisible by `f` whenever `f` is homogeneous. -/
lemma dvd_homogeneousComponent_mul_of_isHomogeneous {R σ : Type*} [CommSemiring R]
    {d : ℕ} {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) (g : MvPolynomial σ R) (n : ℕ) :
    f ∣ MvPolynomial.homogeneousComponent n (g * f) := by
  have hg :
      (∑ i ∈ Finset.range (g.totalDegree + 1), MvPolynomial.homogeneousComponent i g) = g :=
    MvPolynomial.sum_homogeneousComponent g
  conv_rhs => rw [← hg]
  rw [Finset.sum_mul, map_sum]
  refine Finset.dvd_sum fun i _hi => ?_
  have hmem :
      MvPolynomial.homogeneousComponent i g * f ∈
        MvPolynomial.homogeneousSubmodule σ R (i + d) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous i g).mul hf
  rw [MvPolynomial.homogeneousComponent_of_mem hmem]
  split_ifs
  · exact dvd_mul_left f _
  · exact dvd_zero f

/-- The top homogeneous component of a nonzero polynomial is nonzero. -/
lemma totalDegree_homogeneousComponent_ne_zero {R σ : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} (hp : p ≠ 0) :
    MvPolynomial.homogeneousComponent p.totalDegree p ≠ 0 := by
  intro hzero
  by_cases hdeg : p.totalDegree = 0
  · have hpC : p = MvPolynomial.C (p.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
    have hcz : MvPolynomial.C (p.coeff 0) = (0 : MvPolynomial σ R) := by
      simpa [hdeg, MvPolynomial.homogeneousComponent_zero] using hzero
    exact hp (hpC.trans hcz)
  · have hsupp_nonempty : p.support.Nonempty := by
      rwa [MvPolynomial.support_nonempty]
    obtain ⟨c, hc_mem, hc_max⟩ := p.support.exists_mem_eq_sup hsupp_nonempty Finsupp.degree
    have hc_deg : c.degree = p.totalDegree := hc_max.symm
    have hcoeff : (MvPolynomial.homogeneousComponent p.totalDegree p).coeff c = p.coeff c := by
      simp [MvPolynomial.coeff_homogeneousComponent, hc_deg]
    simp [hzero] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hc_mem) hcoeff.symm

/-- Subtracting the top homogeneous component strictly lowers `totalDegree` whenever
`1 ≤ p.totalDegree`. -/
lemma totalDegree_sub_top_lt {R σ : Type*} [CommRing R]
    {p : MvPolynomial σ R} (hpos : 1 ≤ p.totalDegree) :
    (p - MvPolynomial.homogeneousComponent p.totalDegree p).totalDegree < p.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine (Finset.sup_le fun c hc => ?_).trans_lt (Nat.sub_lt hpos Nat.zero_lt_one)
  have hcoeff_ne : (p - MvPolynomial.homogeneousComponent p.totalDegree p).coeff c ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hc
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent] at hcoeff_ne
  have hc_ne : c.degree ≠ p.totalDegree := by
    intro hEq
    simp [hEq] at hcoeff_ne
  simp only [hc_ne, ↓reduceIte, sub_zero] at hcoeff_ne
  have hc_le : c.degree ≤ p.totalDegree :=
    Finset.le_sup (f := Finsupp.degree) (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
  change c.degree ≤ p.totalDegree - 1
  omega

/-- Minimal-degree coset representatives modulo a prime homogeneous polynomial `f` satisfy
additivity of minimal coset degrees under multiplication. -/
lemma minDegreeRep_mul_le {K σ : Type*} [CommRing K] [IsDomain K]
    {d : ℕ} {f : MvPolynomial σ K} (hf_hom : f.IsHomogeneous d) (hd : 1 ≤ d)
    (hf_prime : Prime f) {p q r : MvPolynomial σ K}
    (hp_ndvd : ¬ (f ∣ p))
    (hp_min : ∀ p' : MvPolynomial σ K, f ∣ (p - p') → p.totalDegree ≤ p'.totalDegree)
    (hq_ndvd : ¬ (f ∣ q))
    (hq_min : ∀ q' : MvPolynomial σ K, f ∣ (q - q') → q.totalDegree ≤ q'.totalDegree)
    (hr_mod : f ∣ (r - p * q)) :
    p.totalDegree + q.totalDegree ≤ r.totalDegree := by
  have hf_deg : f.totalDegree = d := hf_hom.totalDegree hf_prime.ne_zero
  have hp_ne : p ≠ 0 := fun h0 => hp_ndvd (h0 ▸ dvd_zero f)
  have hq_ne : q ≠ 0 := fun h0 => hq_ndvd (h0 ▸ dvd_zero f)
  let pTop := MvPolynomial.homogeneousComponent p.totalDegree p
  let qTop := MvPolynomial.homogeneousComponent q.totalDegree q
  have hpTop_ne : pTop ≠ 0 := totalDegree_homogeneousComponent_ne_zero hp_ne
  have hqTop_ne : qTop ≠ 0 := totalDegree_homogeneousComponent_ne_zero hq_ne
  have hpTop_ndvd : ¬ (f ∣ pTop) := by
    intro hdvd
    have hdeg_le : f.totalDegree ≤ pTop.totalDegree :=
      MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hpTop_ne
    have hpTop_deg : pTop.totalDegree = p.totalDegree :=
      (MvPolynomial.homogeneousComponent_isHomogeneous p.totalDegree p).totalDegree hpTop_ne
    have hp_pos : 1 ≤ p.totalDegree := by omega
    have hlt : (p - pTop).totalDegree < p.totalDegree := totalDegree_sub_top_lt hp_pos
    have hdvd' : f ∣ (p - (p - pTop)) := by
      rw [sub_sub_cancel]
      exact hdvd
    have hmin := hp_min (p - pTop) hdvd'
    omega
  have hqTop_ndvd : ¬ (f ∣ qTop) := by
    intro hdvd
    have hdeg_le : f.totalDegree ≤ qTop.totalDegree :=
      MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hqTop_ne
    have hqTop_deg : qTop.totalDegree = q.totalDegree :=
      (MvPolynomial.homogeneousComponent_isHomogeneous q.totalDegree q).totalDegree hqTop_ne
    have hq_pos : 1 ≤ q.totalDegree := by omega
    have hlt : (q - qTop).totalDegree < q.totalDegree := totalDegree_sub_top_lt hq_pos
    have hdvd' : f ∣ (q - (q - qTop)) := by
      rw [sub_sub_cancel]
      exact hdvd
    have hmin := hq_min (q - qTop) hdvd'
    omega
  have hprod_ndvd : ¬ (f ∣ pTop * qTop) := hf_prime.not_dvd_mul hpTop_ndvd hqTop_ndvd
  by_contra hlt
  push Not at hlt
  rcases hr_mod with ⟨g, hg⟩
  have hr_eq : r = p * q + g * f := by
    calc
      r = p * q + (r - p * q) := (add_sub_cancel (p * q) r).symm
      _ = p * q + f * g := by rw [hg]
      _ = p * q + g * f := by rw [mul_comm f g]
  have hcomp_r : MvPolynomial.homogeneousComponent (p.totalDegree + q.totalDegree) r = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero _ _ hlt
  rw [hr_eq, map_add, homogeneousComponent_mul_top] at hcomp_r
  have hdvd_gf :
      f ∣ MvPolynomial.homogeneousComponent (p.totalDegree + q.totalDegree) (g * f) :=
    dvd_homogeneousComponent_mul_of_isHomogeneous hf_hom g _
  have hpq_eq :
      pTop * qTop =
        - MvPolynomial.homogeneousComponent (p.totalDegree + q.totalDegree) (g * f) :=
    eq_neg_of_add_eq_zero_left hcomp_r
  exact hprod_ndvd (hpq_eq ▸ hdvd_gf.neg_right)

/-- Module-theoretic rank-one adjugate factorization over `R = S ⧸ (f)`:
if `M.det = f` and `HasFreeRankOneCokernel f M`, then modulo `(f)` the adjugate factors as
`(M.adjugate mod f) i j = u i * v j` with `M_R *ᵥ u = 0` and `M_Rᵀ *ᵥ v = 0`. -/
lemma adjugate_mod_factorization_of_freeRankOneCokernel {S ι : Type*} [CommRing S]
    [Fintype ι] [DecidableEq ι] (f : S) (M : Matrix ι ι S)
    (hdet : M.det = f) (hcoker : HasFreeRankOneCokernel f M) :
    let I := Ideal.span ({f} : Set S)
    let qmk := Ideal.Quotient.mk I
    let MR := qmk.mapMatrix M
    ∃ u v : ι → (S ⧸ I),
      MR *ᵥ u = 0 ∧
      MRᵀ *ᵥ v = 0 ∧
      ∀ i j : ι, qmk (M.adjugate i j) = u i * v j := by
  intro I qmk MR
  rcases hcoker with ⟨Φ⟩
  let L := LinearMap.range MR.mulVecLin
  let qMap : (ι → (S ⧸ I)) →ₗ[S ⧸ I] ((ι → (S ⧸ I)) ⧸ L) := Submodule.mkQ L
  let π : (ι → (S ⧸ I)) →ₗ[S ⧸ I] (S ⧸ I) := Φ.toLinearMap.comp qMap
  have hmk_f : qmk f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hπ_ker : ∀ z : ι → (S ⧸ I), π z = 0 ↔ z ∈ L := by
    intro z
    change Φ (Submodule.Quotient.mk z) = 0 ↔ z ∈ L
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  obtain ⟨zBase, hzBase⟩ := Submodule.Quotient.mk_surjective L (Φ.symm 1)
  have hzBase_pi : π zBase = 1 := by
    change Φ (Submodule.Quotient.mk zBase) = 1
    rw [hzBase, LinearEquiv.apply_symm_apply]
  let adjR : Matrix ι ι (S ⧸ I) := qmk.mapMatrix M.adjugate
  have h_mul_adj : MR * adjR = 0 := by
    have h1 : qmk.mapMatrix (M * M.adjugate) = MR * adjR := map_mul qmk.mapMatrix M M.adjugate
    rw [← h1, Matrix.mul_adjugate, hdet]
    ext i j
    simp [Matrix.smul_apply, hmk_f]
  have h_adj_mul : adjR * MR = 0 := by
    have h1 : qmk.mapMatrix (M.adjugate * M) = adjR * MR := map_mul qmk.mapMatrix M.adjugate M
    rw [← h1, Matrix.adjugate_mul, hdet]
    ext i j
    simp [Matrix.smul_apply, hmk_f]
  let u : ι → (S ⧸ I) := adjR *ᵥ zBase
  let v : ι → (S ⧸ I) := fun j => π (Pi.single j 1)
  refine ⟨u, v, ?_, ?_, ?_⟩
  · dsimp [u]
    rw [Matrix.mulVec_mulVec, h_mul_adj, Matrix.zero_mulVec]
  · ext k
    simp only [Matrix.mulVec, Matrix.transpose_apply, Pi.zero_apply, dotProduct]
    have hcol : (fun j => MR j k) = ∑ j : ι, MR j k • Pi.single j (1 : S ⧸ I) := by
      ext j
      simp [Pi.single_apply]
    have hmemL : (fun j => MR j k) ∈ L := by
      refine ⟨Pi.single k 1, ?_⟩
      ext j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hπ_col : π (fun j => MR j k) = 0 := (hπ_ker _).mpr hmemL
    rw [hcol, map_sum] at hπ_col
    simpa [v, map_smul, smul_eq_mul] using hπ_col
  · intro i j
    have hdiff_ker : Pi.single j (1 : S ⧸ I) - v j • zBase ∈ L := by
      apply (hπ_ker _).mp
      simp [v, map_sub, map_smul, hzBase_pi]
    rcases hdiff_ker with ⟨y, hy⟩
    have hy_eq : MR *ᵥ y = Pi.single j (1 : S ⧸ I) - v j • zBase := hy
    have hrow : ∑ r : ι, adjR i r * (MR *ᵥ y) r = 0 := by
      calc
        ∑ r : ι, adjR i r * (MR *ᵥ y) r = ((adjR * MR) *ᵥ y) i := by
          simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct, Finset.mul_sum, Finset.sum_mul,
            mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by rw [h_adj_mul, Matrix.zero_mulVec, Pi.zero_apply]
    rw [hy_eq] at hrow
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hrow
    have hsub_zero := sub_eq_zero.mp hrow
    have hrhs : (∑ r : ι, adjR i r * (v j * zBase r)) = u i * v j := by
      calc
        (∑ r : ι, adjR i r * (v j * zBase r)) = (∑ r : ι, adjR i r * zBase r) * v j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
        _ = u i * v j := rfl
    rw [hrhs] at hsub_zero
    simpa [adjR] using hsub_zero

/-- **All-Characteristic Kernel-Degree Bound** (generalizing Sheshadri `arXiv:2611.03554v1`,
Theorem 3.1 & Corollary 3.2, from `ℂ` to arbitrary integral domains `K` of arbitrary
characteristic):
for every prime homogeneous polynomial `f ∈ MvPolynomial σ K` of degree `d ≥ 1` and every `m × m`
matrix `M` with entry degrees `≤ e` (`1 ≤ e`), `M.det = f`, and free rank-one cokernel
`HasFreeRankOneCokernel f M`, we have `2 * d ≤ (m + 1) * e`. -/
theorem all_char_kernel_degree_entry_bound {K σ ι : Type*} [CommRing K] [IsDomain K]
    [Fintype ι] [DecidableEq ι] {d e : ℕ} (hd : 1 ≤ d)
    (f : MvPolynomial σ K) (hf_hom : f.IsHomogeneous d) (hf_prime : Prime f)
    (M : Matrix ι ι (MvPolynomial σ K)) (hdeg : ∀ i j : ι, (M i j).totalDegree ≤ e)
    (hdet : M.det = f) (hcoker : HasFreeRankOneCokernel f M) :
    2 * d ≤ (Fintype.card ι + 1) * e := by
  classical
  have hf_deg : f.totalDegree = d := hf_hom.totalDegree hf_prime.ne_zero
  by_cases hEmpty : IsEmpty ι
  · have hdet_one : M.det = 1 := Matrix.det_isEmpty
    rw [hdet] at hdet_one
    rw [hdet_one, MvPolynomial.totalDegree_one] at hf_deg
    omega
  have : Nonempty ι := not_isEmpty_iff.mp hEmpty
  by_cases hd_le_e : d ≤ e
  · have hm_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
    nlinarith
  push Not at hd_le_e
  let I := Ideal.span ({f} : Set (MvPolynomial σ K))
  let qmk := Ideal.Quotient.mk I
  have : I.IsPrime := (Ideal.span_singleton_prime hf_prime.ne_zero).mpr hf_prime
  have : IsDomain (MvPolynomial σ K ⧸ I) := Ideal.Quotient.isDomain I
  obtain ⟨u, v, hu_ker, hv_ker, hadj_uv⟩ :=
    adjugate_mod_factorization_of_freeRankOneCokernel f M hdet hcoker
  obtain ⟨iWitness, jWitness, hndvd_ij⟩ :=
    exists_adjugate_entry_not_dvd M f hdet (hf_deg ▸ hd)
  have hadj_ne : qmk (M.adjugate iWitness jWitness) ≠ 0 := by
    intro h0
    exact hndvd_ij (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  have hu_witness_ne : u iWitness ≠ 0 := by
    intro hu0
    apply hadj_ne
    rw [hadj_uv iWitness jWitness, hu0, zero_mul]
  have hv_witness_ne : v jWitness ≠ 0 := by
    intro hv0
    apply hadj_ne
    rw [hadj_uv iWitness jWitness, hv0, mul_zero]
  have hRepEx :
      ∀ r : MvPolynomial σ K ⧸ I,
        ∃ n : ℕ, ∃ p : MvPolynomial σ K, qmk p = r ∧ p.totalDegree = n := by
    intro r
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨p.totalDegree, p, hp, rfl⟩
  let minRep : (MvPolynomial σ K ⧸ I) → MvPolynomial σ K :=
    fun r => Classical.choose (Nat.find_spec (hRepEx r))
  have hminRep_mk : ∀ r, qmk (minRep r) = r :=
    fun r => (Classical.choose_spec (Nat.find_spec (hRepEx r))).1
  have hminRep_min :
      ∀ (r : MvPolynomial σ K ⧸ I) (p' : MvPolynomial σ K),
        qmk p' = r → (minRep r).totalDegree ≤ p'.totalDegree := by
    intro r p' hp'
    rw [(Classical.choose_spec (Nat.find_spec (hRepEx r))).2]
    exact Nat.find_min' (hRepEx r) ⟨p', hp', rfl⟩
  let uLift : ι → MvPolynomial σ K := fun i => minRep (u i)
  let vLift : ι → MvPolynomial σ K := fun j => minRep (v j)
  let Su := Finset.univ.filter (fun i : ι => u i ≠ 0)
  have hSu_ne : Su.Nonempty := ⟨iWitness, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_witness_ne⟩⟩
  obtain ⟨iMax, hiMax_mem, hiMax_sup⟩ :=
    Su.exists_max_image (fun i => (uLift i).totalDegree) hSu_ne
  have huiMax_ne : u iMax ≠ 0 := (Finset.mem_filter.mp hiMax_mem).2
  have huLift_le : ∀ i : ι, (uLift i).totalDegree ≤ (uLift iMax).totalDegree := by
    intro i
    by_cases hi : u i = 0
    · have h0 : (uLift i).totalDegree ≤ (0 : MvPolynomial σ K).totalDegree :=
        hminRep_min (u i) 0 (by simp [qmk, hi])
      rw [MvPolynomial.totalDegree_zero] at h0
      omega
    · exact hiMax_sup i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  let Sv := Finset.univ.filter (fun j : ι => v j ≠ 0)
  have hSv_ne : Sv.Nonempty := ⟨jWitness, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_witness_ne⟩⟩
  obtain ⟨jMax, hjMax_mem, hjMax_sup⟩ :=
    Sv.exists_max_image (fun j => (vLift j).totalDegree) hSv_ne
  have hvjMax_ne : v jMax ≠ 0 := (Finset.mem_filter.mp hjMax_mem).2
  have hvLift_le : ∀ j : ι, (vLift j).totalDegree ≤ (vLift jMax).totalDegree := by
    intro j
    by_cases hj : v j = 0
    · have h0 : (vLift j).totalDegree ≤ (0 : MvPolynomial σ K).totalDegree :=
        hminRep_min (v j) 0 (by simp [qmk, hj])
      rw [MvPolynomial.totalDegree_zero] at h0
      omega
    · exact hjMax_sup j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hu_deg_lb : d ≤ (uLift iMax).totalDegree + e := by
    by_contra hlt
    push Not at hlt
    have hMulZero : M *ᵥ uLift = 0 := by
      funext r
      have hmod : qmk ((M *ᵥ uLift) r) = 0 := by
        have h1 : qmk ((M *ᵥ uLift) r) = ((qmk.mapMatrix M) *ᵥ u) r := by
          simp [Matrix.mulVec, dotProduct, uLift, hminRep_mk]
        rw [h1, hu_ker, Pi.zero_apply]
      have hdvd : f ∣ (M *ᵥ uLift) r :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmod)
      have hdeg_r : ((M *ᵥ uLift) r).totalDegree < d := by
        have hle : ((M *ᵥ uLift) r).totalDegree ≤ (uLift iMax).totalDegree + e := by
          simp only [Matrix.mulVec, dotProduct]
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
          refine Finset.sup_le fun i _ => ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 := hdeg r i
          have h2 := huLift_le i
          omega
        omega
      by_contra hr_ne
      have hle_d := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hr_ne
      omega
    have hadj_u : (M.adjugate * M) *ᵥ uLift = 0 := by
      rw [← Matrix.mulVec_mulVec, hMulZero, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, hdet] at hadj_u
    have hfi : f * uLift iMax = 0 := by
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using congr_fun hadj_u iMax
    rcases mul_eq_zero.mp hfi with hf0 | hu0
    · exact hf_prime.ne_zero hf0
    · apply huiMax_ne
      rw [← hminRep_mk (u iMax)]
      change qmk (uLift iMax) = 0
      rw [hu0, map_zero]
  have hv_deg_lb : d ≤ (vLift jMax).totalDegree + e := by
    by_contra hlt
    push Not at hlt
    have hMulZero : Mᵀ *ᵥ vLift = 0 := by
      funext r
      have hmod : qmk ((Mᵀ *ᵥ vLift) r) = 0 := by
        have h1 : qmk ((Mᵀ *ᵥ vLift) r) = ((qmk.mapMatrix M)ᵀ *ᵥ v) r := by
          simp [Matrix.mulVec, dotProduct, vLift, hminRep_mk]
        rw [h1, hv_ker, Pi.zero_apply]
      have hdvd : f ∣ (Mᵀ *ᵥ vLift) r :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmod)
      have hdeg_r : ((Mᵀ *ᵥ vLift) r).totalDegree < d := by
        have hle : ((Mᵀ *ᵥ vLift) r).totalDegree ≤ (vLift jMax).totalDegree + e := by
          simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
          refine Finset.sup_le fun j _ => ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 := hdeg j r
          have h2 := hvLift_le j
          omega
        omega
      by_contra hr_ne
      have hle_d := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hr_ne
      omega
    have hadj_v : (Mᵀ.adjugate * Mᵀ) *ᵥ vLift = 0 := by
      rw [← Matrix.mulVec_mulVec, hMulZero, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.det_transpose, hdet] at hadj_v
    have hfj : f * vLift jMax = 0 := by
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using congr_fun hadj_v jMax
    rcases mul_eq_zero.mp hfj with hf0 | hv0
    · exact hf_prime.ne_zero hf0
    · apply hvjMax_ne
      rw [← hminRep_mk (v jMax)]
      change qmk (vLift jMax) = 0
      rw [hv0, map_zero]
  have hu_ndvd : ¬ (f ∣ uLift iMax) := by
    intro hdvd
    apply huiMax_ne
    rw [← hminRep_mk (u iMax)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
  have hv_ndvd : ¬ (f ∣ vLift jMax) := by
    intro hdvd
    apply hvjMax_ne
    rw [← hminRep_mk (v jMax)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
  have hu_min_dvd :
      ∀ p' : MvPolynomial σ K, f ∣ (uLift iMax - p') → (uLift iMax).totalDegree ≤ p'.totalDegree := by
    intro p' hdvd
    apply hminRep_min (u iMax) p'
    have hsub0 : qmk (uLift iMax - p') = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [map_sub, sub_eq_zero] at hsub0
    exact hsub0.symm.trans (hminRep_mk (u iMax))
  have hv_min_dvd :
      ∀ q' : MvPolynomial σ K, f ∣ (vLift jMax - q') → (vLift jMax).totalDegree ≤ q'.totalDegree := by
    intro q' hdvd
    apply hminRep_min (v jMax) q'
    have hsub0 : qmk (vLift jMax - q') = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [map_sub, sub_eq_zero] at hsub0
    exact hsub0.symm.trans (hminRep_mk (v jMax))
  have hadj_mod_dvd : f ∣ (M.adjugate iMax jMax - uLift iMax * vLift jMax) := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_mul]
    change qmk (M.adjugate iMax jMax) - qmk (uLift iMax) * qmk (vLift jMax) = 0
    rw [hminRep_mk, hminRep_mk, hadj_uv iMax jMax, sub_self]
  have hsum_le_adj :
      (uLift iMax).totalDegree + (vLift jMax).totalDegree ≤
        (M.adjugate iMax jMax).totalDegree :=
    minDegreeRep_mul_le hf_hom hd hf_prime hu_ndvd hu_min_dvd hv_ndvd hv_min_dvd hadj_mod_dvd
  have hadj_ub : (M.adjugate iMax jMax).totalDegree ≤ (Fintype.card ι - 1) * e :=
    totalDegree_adjugate_entry_le M e hdeg iMax jMax
  have hm_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hcard_mul : (Fintype.card ι - 1) * e + 2 * e = (Fintype.card ι + 1) * e := by
    calc
      (Fintype.card ι - 1) * e + 2 * e = ((Fintype.card ι - 1) + 2) * e := (add_mul _ _ _).symm
      _ = (Fintype.card ι + 1) * e := by
        congr 1
        omega
  omega

/-- **All-Characteristic Affine-Linear Kernel-Degree Bound** (`e = 1`, generalizing Sheshadri
`arXiv:2611.03554v1`, Theorem 3.1, to arbitrary integral domains `K` of arbitrary characteristic):
every `m × m` affine-linear determinantal representation (`totalDegree ≤ 1`) of a prime
homogeneous degree-`d` polynomial `f` (`d ≥ 2`) with free rank-one cokernel satisfies
`2 * d - 1 ≤ m`. -/
theorem all_char_affine_kernel_degree_bound {K σ ι : Type*} [CommRing K] [IsDomain K]
    [Fintype ι] [DecidableEq ι] {d : ℕ} (hd : 2 ≤ d)
    (f : MvPolynomial σ K) (hf_hom : f.IsHomogeneous d) (hf_prime : Prime f)
    (M : Matrix ι ι (MvPolynomial σ K)) (hdeg : ∀ i j : ι, (M i j).totalDegree ≤ 1)
    (hdet : M.det = f) (hcoker : HasFreeRankOneCokernel f M) :
    2 * d - 1 ≤ Fintype.card ι := by
  have hbound :=
    all_char_kernel_degree_entry_bound (by omega : 1 ≤ d) f hf_hom hf_prime M hdeg hdet
      hcoker
  omega

/-- Index set of size `2 * (k + 2) - 1 = 2 * k + 3` for the degree-`d = k + 2` two-path ABP
determinantal sharpness matrix (`arXiv:2611.03554v1`, §3.2 Eq. (4)). -/
abbrev TwoPathIndex (k : ℕ) : Type :=
  Unit ⊕ (Fin (k + 1) ⊕ Fin (k + 1))

/-- Cardinality of `TwoPathIndex k` equals `2 * (k + 2) - 1`. -/
lemma card_twoPathIndex (k : ℕ) :
    Fintype.card (TwoPathIndex k) = 2 * (k + 2) - 1 := by
  simp only [TwoPathIndex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Upper-bidiagonal `(k + 1) × (k + 1)` path matrix `H_z` with `1`s on the diagonal and
`-z_{i + 1}` on the superdiagonal. -/
def chainUpperMatrix {S : Type*} [CommRing S] {k : ℕ}
    (z : Fin (k + 2) → S) : Matrix (Fin (k + 1)) (Fin (k + 1)) S :=
  fun i j =>
    if i = j then 1
    else if i.val + 1 = j.val then - z i.succ
    else 0

/-- Explicit polynomial inverse of `chainUpperMatrix z`, whose `(i, j)` entry for `i ≤ j` is the
path product `∏_{i ≤ t < j} z_{t + 1}`. -/
def chainUpperInverse {S : Type*} [CommRing S] {k : ℕ}
    (z : Fin (k + 2) → S) : Matrix (Fin (k + 1)) (Fin (k + 1)) S :=
  fun i j =>
    if i.val ≤ j.val then
      (Finset.univ.filter (fun t : Fin (k + 1) => i.val ≤ t.val ∧ t.val < j.val)).prod
        (fun t => z t.succ)
    else 0

/-- Right-inverse identity `chainUpperMatrix z * chainUpperInverse z = 1` over any `CommRing`. -/
lemma chainUpperMatrix_mul_inverse {S : Type*} [CommRing S] {k : ℕ}
    (z : Fin (k + 2) → S) :
    chainUpperMatrix z * chainUpperInverse z = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hlast : i.val + 1 < k + 1
  · let iNext : Fin (k + 1) := ⟨i.val + 1, hlast⟩
    have hi_ne : iNext ≠ i := by
      intro hEq
      have := congr_arg Fin.val hEq
      dsimp [iNext] at this
      omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ iNext⟩)]
    have hrest :
        ∑ t ∈ (Finset.univ.erase i).erase iNext,
          chainUpperMatrix z i t * chainUpperInverse z t j = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht_ne_next : t ≠ iNext := (Finset.mem_erase.mp ht).1
      have ht_ne_i : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have hval_ne : i.val + 1 ≠ t.val := by
        intro hEq
        apply ht_ne_next
        ext
        exact hEq.symm
      simp [chainUpperMatrix, ht_ne_i.symm, hval_ne]
    rw [hrest, add_zero]
    have hterm_i : chainUpperMatrix z i i * chainUpperInverse z i j = chainUpperInverse z i j := by
      simp [chainUpperMatrix]
    have hterm_next :
        chainUpperMatrix z i iNext * chainUpperInverse z iNext j =
          - z i.succ * chainUpperInverse z iNext j := by
      have hi_ne_symm : i ≠ iNext := hi_ne.symm
      simp [chainUpperMatrix, hi_ne_symm, iNext]
    rw [hterm_i, hterm_next]
    rcases lt_trichotomy j.val i.val with hlt | hEq | hgt
    · have h1 : ¬ (i.val ≤ j.val) := by omega
      have h2 : ¬ (iNext.val ≤ j.val) := by dsimp [iNext]; omega
      have hij : i ≠ j := by intro h; subst h; omega
      simp [chainUpperInverse, h1, h2, hij]
    · have hij : i = j := Fin.ext hEq.symm
      subst hij
      have h2 : ¬ (iNext.val ≤ i.val) := by dsimp [iNext]; omega
      simp only [chainUpperInverse, le_refl, ↓reduceIte, h2, mul_zero, add_zero]
      exact Finset.prod_eq_one fun t ht =>
        absurd (Finset.mem_filter.mp ht).2.2 (not_lt_of_ge (Finset.mem_filter.mp ht).2.1)
    · have h1 : i.val ≤ j.val := by omega
      have h2 : iNext.val ≤ j.val := by dsimp [iNext]; omega
      have hij : i ≠ j := by intro h; subst h; omega
      have hset :
          Finset.univ.filter (fun t : Fin (k + 1) => i.val ≤ t.val ∧ t.val < j.val) =
            insert i
              (Finset.univ.filter (fun t : Fin (k + 1) => iNext.val ≤ t.val ∧ t.val < j.val)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, iNext]
        constructor
        · intro ht
          by_cases hti : t.val = i.val
          · left; exact Fin.ext hti
          · right; omega
        · rintro (rfl | ht)
          · exact ⟨le_refl _, hgt⟩
          · omega
      have hi_not_mem :
          i ∉ Finset.univ.filter (fun t : Fin (k + 1) => iNext.val ≤ t.val ∧ t.val < j.val) := by
        simp [iNext]
      simp only [chainUpperInverse, h1, h2, ↓reduceIte, hij]
      rw [hset, Finset.prod_insert hi_not_mem]
      ring
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest :
        ∑ t ∈ Finset.univ.erase i, chainUpperMatrix z i t * chainUpperInverse z t j = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht_ne : t ≠ i := (Finset.mem_erase.mp ht).1
      have hval_ne : i.val + 1 ≠ t.val := by
        have := t.isLt
        omega
      simp [chainUpperMatrix, ht_ne.symm, hval_ne]
    rw [hrest, add_zero]
    have hterm_i : chainUpperMatrix z i i * chainUpperInverse z i j = chainUpperInverse z i j := by
      simp [chainUpperMatrix]
    rw [hterm_i]
    have hi_top : i.val = k := by
      have := i.isLt
      omega
    by_cases hij : i = j
    · subst hij
      simp only [chainUpperInverse, le_refl, ↓reduceIte]
      exact Finset.prod_eq_one fun t ht =>
        absurd (Finset.mem_filter.mp ht).2.2 (not_lt_of_ge (Finset.mem_filter.mp ht).2.1)
    · have hj_lt : j.val < i.val := by
        have hj_bound := j.isLt
        have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      have h1 : ¬ (i.val ≤ j.val) := by omega
      simp [chainUpperInverse, h1, hij]

/-- Left-inverse identity `chainUpperInverse z * chainUpperMatrix z = 1` over any `CommRing`. -/
lemma chainUpperInverse_mul_matrix {S : Type*} [CommRing S] {k : ℕ}
    (z : Fin (k + 2) → S) :
    chainUpperInverse z * chainUpperMatrix z = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hzero : 0 < j.val
  · let jPrev : Fin (k + 1) := ⟨j.val - 1, by omega⟩
    have hj_ne : jPrev ≠ j := by
      intro hEq
      have := congr_arg Fin.val hEq
      dsimp [jPrev] at this
      omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    rw [← Finset.add_sum_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ jPrev⟩)]
    have hrest :
        ∑ t ∈ (Finset.univ.erase j).erase jPrev,
          chainUpperInverse z i t * chainUpperMatrix z t j = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht_ne_prev : t ≠ jPrev := (Finset.mem_erase.mp ht).1
      have ht_ne_j : t ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have hval_ne : t.val + 1 ≠ j.val := by
        intro hEq
        apply ht_ne_prev
        ext
        dsimp [jPrev]
        omega
      simp [chainUpperMatrix, ht_ne_j, hval_ne]
    rw [hrest, add_zero]
    have hterm_j : chainUpperInverse z i j * chainUpperMatrix z j j = chainUpperInverse z i j := by
      simp [chainUpperMatrix]
    have hprev_succ : jPrev.val + 1 = j.val := by dsimp [jPrev]; omega
    have hterm_prev :
        chainUpperInverse z i jPrev * chainUpperMatrix z jPrev j =
          chainUpperInverse z i jPrev * (- z jPrev.succ) := by
      simp [chainUpperMatrix, hj_ne, hprev_succ]
    rw [hterm_j, hterm_prev]
    rcases lt_trichotomy i.val j.val with hlt | hEq | hgt
    · have h1 : i.val ≤ j.val := by omega
      have h2 : i.val ≤ jPrev.val := by dsimp [jPrev]; omega
      have hij : i ≠ j := by intro h; subst h; omega
      have hset :
          Finset.univ.filter (fun t : Fin (k + 1) => i.val ≤ t.val ∧ t.val < j.val) =
            insert jPrev
              (Finset.univ.filter (fun t : Fin (k + 1) => i.val ≤ t.val ∧ t.val < jPrev.val)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jPrev]
        constructor
        · intro ht
          by_cases htj : t.val = j.val - 1
          · left; exact Fin.ext htj
          · right; omega
        · rintro (rfl | ht)
          · dsimp; omega
          · omega
      have hj_not_mem :
          jPrev ∉
            Finset.univ.filter (fun t : Fin (k + 1) => i.val ≤ t.val ∧ t.val < jPrev.val) := by
        simp [jPrev]
      simp only [chainUpperInverse, h1, h2, ↓reduceIte, hij]
      rw [hset, Finset.prod_insert hj_not_mem]
      ring
    · have hij : i = j := Fin.ext hEq
      subst hij
      have h2 : ¬ (i.val ≤ jPrev.val) := by dsimp [jPrev]; omega
      simp only [chainUpperInverse, le_refl, ↓reduceIte, h2, zero_mul, add_zero]
      exact Finset.prod_eq_one fun t ht =>
        absurd (Finset.mem_filter.mp ht).2.2 (not_lt_of_ge (Finset.mem_filter.mp ht).2.1)
    · have h1 : ¬ (i.val ≤ j.val) := by omega
      have h2 : ¬ (i.val ≤ jPrev.val) := by dsimp [jPrev]; omega
      have hij : i ≠ j := by intro h; subst h; omega
      simp [chainUpperInverse, h1, h2, hij]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hj_bot : j.val = 0 := by omega
    have hrest :
        ∑ t ∈ Finset.univ.erase j, chainUpperInverse z i t * chainUpperMatrix z t j = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht_ne : t ≠ j := (Finset.mem_erase.mp ht).1
      have hval_ne : t.val + 1 ≠ j.val := by omega
      simp [chainUpperMatrix, ht_ne, hval_ne]
    rw [hrest, add_zero]
    have hterm_j : chainUpperInverse z i j * chainUpperMatrix z j j = chainUpperInverse z i j := by
      simp [chainUpperMatrix]
    rw [hterm_j]
    by_cases hij : i = j
    · subst hij
      simp only [chainUpperInverse, le_refl, ↓reduceIte]
      exact Finset.prod_eq_one fun t ht =>
        absurd (Finset.mem_filter.mp ht).2.2 (not_lt_of_ge (Finset.mem_filter.mp ht).2.1)
    · have hi_gt : j.val < i.val := by
        have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      have h1 : ¬ (i.val ≤ j.val) := by omega
      simp [chainUpperInverse, h1, hij]

/-- `det(chainUpperMatrix z) = 1` because `chainUpperMatrix z` is unit upper triangular. -/
lemma det_chainUpperMatrix {S : Type*} [CommRing S] {k : ℕ}
    (z : Fin (k + 2) → S) :
    (chainUpperMatrix z).det = 1 := by
  have hTri : (chainUpperMatrix z).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hval : j.val < i.val := hij
    have hsucc : i.val + 1 ≠ j.val := by omega
    simp [chainUpperMatrix, hne, hsucc]
  rw [Matrix.det_of_isUpperTriangular hTri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [chainUpperMatrix]

/-- The top-right corner `(0, Fin.last k)` of `chainUpperInverse z` times `z 0` and `z (last)`
equals the full product `∏_{i : Fin (k + 2)} z i`. -/
lemma chainUpperInverse_top_right {S : Type*} [CommRing S] {k : ℕ}
    (z : Fin (k + 2) → S) :
    z 0 * chainUpperInverse z 0 (Fin.last k) * z (Fin.last (k + 1)) =
      ∏ i : Fin (k + 2), z i := by
  have hle : (0 : Fin (k + 1)).val ≤ (Fin.last k).val := Nat.zero_le k
  have hfilter :
      Finset.univ.filter
          (fun t : Fin (k + 1) => (0 : Fin (k + 1)).val ≤ t.val ∧ t.val < (Fin.last k).val) =
        Finset.univ.erase (Fin.last k) := by
    apply Finset.ext
    intro t
    rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨_, _, hlt⟩
      refine ⟨?_, Finset.mem_univ t⟩
      intro hEq
      rw [hEq] at hlt
      exact lt_irrefl _ hlt
    · rintro ⟨hne, _⟩
      refine ⟨Finset.mem_univ t, Nat.zero_le _, ?_⟩
      have hlt := t.isLt
      have hval_ne : t.val ≠ k := fun h => hne (Fin.ext h)
      dsimp [Fin.last]
      omega
  simp only [chainUpperInverse, hle, ↓reduceIte, hfilter]
  have hlast_succ : (Fin.last k).succ = Fin.last (k + 1) := by
    ext
    simp [Fin.val_last]
  calc
    z 0 * (∏ t ∈ Finset.univ.erase (Fin.last k), z t.succ) * z (Fin.last (k + 1)) =
        z 0 * ((∏ t ∈ Finset.univ.erase (Fin.last k), z t.succ) * z (Fin.last k).succ) := by
      rw [hlast_succ, mul_assoc]
    _ = z 0 * (∏ t : Fin (k + 1), z t.succ) := by
      rw [mul_comm (∏ t ∈ Finset.univ.erase (Fin.last k), z t.succ) (z (Fin.last k).succ),
        Finset.mul_prod_erase Finset.univ (fun t : Fin (k + 1) => z t.succ)
          (Finset.mem_univ (Fin.last k))]
    _ = ∏ i : Fin (k + 2), z i := (Fin.prod_univ_succ z).symm

/-- Block-diagonal `(2k + 2) × (2k + 2)` matrix `H = diag(H_x, H_y)`. -/
def twoPathBlockH {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) S :=
  Matrix.fromBlocks (chainUpperMatrix x) 0 0 (chainUpperMatrix y)

/-- Explicit polynomial inverse `H⁻¹ = diag(H_x⁻¹, H_y⁻¹)`. -/
def twoPathBlockHInv {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) S :=
  Matrix.fromBlocks (chainUpperInverse x) 0 0 (chainUpperInverse y)

lemma twoPathBlockH_mul_inv {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    twoPathBlockH x y * twoPathBlockHInv x y = 1 := by
  simp [twoPathBlockH, twoPathBlockHInv, Matrix.fromBlocks_multiply,
    chainUpperMatrix_mul_inverse, Matrix.fromBlocks_one]

lemma twoPathBlockHInv_mul_self {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    twoPathBlockHInv x y * twoPathBlockH x y = 1 := by
  simp [twoPathBlockH, twoPathBlockHInv, Matrix.fromBlocks_multiply,
    chainUpperInverse_mul_matrix, Matrix.fromBlocks_one]

lemma det_twoPathBlockH {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    (twoPathBlockH x y).det = 1 := by
  rw [twoPathBlockH, Matrix.det_fromBlocks_zero₂₁, det_chainUpperMatrix, det_chainUpperMatrix,
    mul_one]

/-- Top border row `aᵀ = (x_0 e_0ᵀ, y_0 e_0ᵀ)` of the two-path ABP matrix. -/
def twoPathRowA {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    Matrix Unit (Fin (k + 1) ⊕ Fin (k + 1)) S :=
  fun _ idx =>
    match idx with
    | Sum.inl j => if j = 0 then x 0 else 0
    | Sum.inr j => if j = 0 then y 0 else 0

/-- Left border column `b = (x_{k + 1} e_k, y_{k + 1} e_k)ᵀ` of the two-path ABP matrix. -/
def twoPathColB {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) Unit S :=
  fun idx _ =>
    match idx with
    | Sum.inl i => if i = Fin.last k then x (Fin.last (k + 1)) else 0
    | Sum.inr i => if i = Fin.last k then y (Fin.last (k + 1)) else 0

/-- The `(2d - 1) × (2d - 1)` (`d = k + 2`) two-path ABP sharpness matrix `M_d`
(`arXiv:2611.03554v1`, §3.2 Eq. (4)). -/
def twoPathAbpMatrix {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) : Matrix (TwoPathIndex k) (TwoPathIndex k) S :=
  Matrix.fromBlocks (0 : Matrix Unit Unit S) (twoPathRowA x y) (- twoPathColB x y)
    (twoPathBlockH x y)

/-- The degree-`d = k + 2` two-path polynomial `g_d = ∏ x_i + ∏ y_i`. -/
def twoPathPolynomial {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) : S :=
  (∏ i : Fin (k + 2), x i) + (∏ i : Fin (k + 2), y i)

/-- `aᵀ H⁻¹ b = g_d` over any commutative ring `S`. -/
lemma twoPathRowA_mul_inv_mul_colB {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    twoPathRowA x y * twoPathBlockHInv x y * twoPathColB x y =
      Matrix.of (fun (_ _ : Unit) => twoPathPolynomial x y) := by
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply, Fintype.sum_sum_type, twoPathRowA, twoPathColB, twoPathBlockHInv]
  rw [chainUpperInverse_top_right x, chainUpperInverse_top_right y, twoPathPolynomial]

/-- **Sharpness of the `(2d - 1)` Kernel-Degree Bound** (`arXiv:2611.03554v1`, §3.2 Eq. (4)):
over every commutative ring `S` and every `d = k + 2 ≥ 2`, the `(2d - 1) × (2d - 1)` affine-linear
matrix `twoPathAbpMatrix x y` has determinant `∏ x_i + ∏ y_i`. -/
theorem det_twoPathAbpMatrix {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    (twoPathAbpMatrix x y).det = twoPathPolynomial x y := by
  let _ : Invertible (twoPathBlockH x y) :=
    ⟨twoPathBlockHInv x y, twoPathBlockHInv_mul_self x y, twoPathBlockH_mul_inv x y⟩
  rw [twoPathAbpMatrix, Matrix.det_fromBlocks₂₂, det_twoPathBlockH, one_mul]
  change (0 - twoPathRowA x y * twoPathBlockHInv x y * (- twoPathColB x y)).det =
    twoPathPolynomial x y
  rw [Matrix.mul_neg, sub_neg_eq_add, zero_add, twoPathRowA_mul_inv_mul_colB, Matrix.det_unique,
    Matrix.of_apply]

/-- **Free Rank-One Cokernel of the Two-Path ABP Matrix** (`arXiv:2611.03554v1`, §3.2):
over every commutative ring `S` and every `d = k + 2 ≥ 2`, `twoPathAbpMatrix x y` satisfies
`HasFreeRankOneCokernel (twoPathPolynomial x y) (twoPathAbpMatrix x y)`. -/
theorem twoPathAbpMatrix_hasFreeRankOneCokernel {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    HasFreeRankOneCokernel (twoPathPolynomial x y) (twoPathAbpMatrix x y) := by
  let g := twoPathPolynomial x y
  let I := Ideal.span ({g} : Set S)
  let qmk := Ideal.Quotient.mk I
  let aRow := twoPathRowA x y
  let bCol := twoPathColB x y
  let H := twoPathBlockH x y
  let HInv := twoPathBlockHInv x y
  let LMat : Matrix (TwoPathIndex k) (TwoPathIndex k) S :=
    Matrix.fromBlocks 1 (- (aRow * HInv)) 0 1
  let LInv : Matrix (TwoPathIndex k) (TwoPathIndex k) S :=
    Matrix.fromBlocks 1 (aRow * HInv) 0 1
  let UMat : Matrix (TwoPathIndex k) (TwoPathIndex k) S :=
    Matrix.fromBlocks 1 0 (HInv * bCol) HInv
  let UInv : Matrix (TwoPathIndex k) (TwoPathIndex k) S :=
    Matrix.fromBlocks 1 0 (- bCol) H
  have hLL : LMat * LInv = 1 := by
    simp [LMat, LInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hLInvL : LInv * LMat = 1 := by
    simp [LMat, LInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hUU : UMat * UInv = 1 := by
    simp [UMat, UInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, H, HInv,
      twoPathBlockHInv_mul_self]
  have hDiag :
      LMat * twoPathAbpMatrix x y * UMat =
        Matrix.fromBlocks (Matrix.of (fun (_ _ : Unit) => g)) 0 0
          (1 : Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) S) := by
    have h1 :
        LMat * twoPathAbpMatrix x y =
          Matrix.fromBlocks (aRow * HInv * bCol) 0 (- bCol) H := by
      have haH : aRow + - (aRow * HInv * H) = 0 := by
        rw [Matrix.mul_assoc, twoPathBlockHInv_mul_self, Matrix.mul_one, add_neg_cancel]
      have hab : - (aRow * HInv) * (- bCol) = aRow * HInv * bCol := by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      simp [LMat, twoPathAbpMatrix, aRow, bCol, H, HInv, Matrix.fromBlocks_multiply,
        Matrix.neg_mul, haH, hab]
    rw [h1]
    have hbH : - bCol + H * (HInv * bCol) = 0 := by
      rw [← Matrix.mul_assoc, twoPathBlockH_mul_inv, Matrix.one_mul, neg_add_cancel]
    simp [UMat, aRow, bCol, H, HInv, g, Matrix.fromBlocks_multiply, twoPathBlockH_mul_inv, hbH,
      twoPathRowA_mul_inv_mul_colB]
  let MR := qmk.mapMatrix (twoPathAbpMatrix x y)
  let LR := qmk.mapMatrix LMat
  let LInvR := qmk.mapMatrix LInv
  let UR := qmk.mapMatrix UMat
  let UInvR := qmk.mapMatrix UInv
  let DR : Matrix (TwoPathIndex k) (TwoPathIndex k) (S ⧸ I) :=
    Matrix.fromBlocks (0 : Matrix Unit Unit (S ⧸ I)) 0 0 1
  have hmk_g : qmk g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hLR_LInvR : LR * LInvR = 1 := by
    rw [← map_mul qmk.mapMatrix, hLL, map_one qmk.mapMatrix]
  have hLInvR_LR : LInvR * LR = 1 := by
    rw [← map_mul qmk.mapMatrix, hLInvL, map_one qmk.mapMatrix]
  have hUR_UInvR : UR * UInvR = 1 := by
    rw [← map_mul qmk.mapMatrix, hUU, map_one qmk.mapMatrix]
  have hDiagR : LR * MR * UR = DR := by
    have hmap : qmk.mapMatrix (LMat * twoPathAbpMatrix x y * UMat) = LR * MR * UR := by
      simp only [LR, MR, UR, map_mul]
    rw [← hmap, hDiag]
    ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [DR, Matrix.fromBlocks, hmk_g, Matrix.one_apply, apply_ite qmk]
  let projTop : (TwoPathIndex k → (S ⧸ I)) →ₗ[S ⧸ I] (S ⧸ I) :=
    LinearMap.proj (Sum.inl ())
  let π : (TwoPathIndex k → (S ⧸ I)) →ₗ[S ⧸ I] (S ⧸ I) :=
    projTop.comp LR.mulVecLin
  have hsurj : Function.Surjective π := by
    intro r
    refine ⟨LInvR *ᵥ Pi.single (Sum.inl ()) r, ?_⟩
    change (LR *ᵥ (LInvR *ᵥ Pi.single (Sum.inl ()) r)) (Sum.inl ()) = r
    rw [Matrix.mulVec_mulVec, hLR_LInvR, Matrix.one_mulVec, Pi.single_eq_same]
  have hrange_eq_ker : LinearMap.range MR.mulVecLin = LinearMap.ker π := by
    ext z
    simp only [LinearMap.mem_range, LinearMap.mem_ker, π, projTop, LinearMap.comp_apply,
      LinearMap.proj_apply, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, rfl⟩
      have hw : w = UR *ᵥ (UInvR *ᵥ w) := by
        rw [Matrix.mulVec_mulVec, hUR_UInvR, Matrix.one_mulVec]
      rw [hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hDiagR]
      simp [DR, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · intro hz0
      let yVec := LR *ᵥ z
      have hy0 : yVec (Sum.inl ()) = 0 := hz0
      have hDR_y : DR *ᵥ yVec = yVec := by
        ext (⟨⟩ | idx)
        · simp [DR, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hy0]
        · simp [DR, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      refine ⟨UR *ᵥ yVec, ?_⟩
      calc
        MR *ᵥ (UR *ᵥ yVec) = (LInvR * LR) *ᵥ (MR *ᵥ (UR *ᵥ yVec)) := by
          rw [hLInvR_LR, Matrix.one_mulVec]
        _ = LInvR *ᵥ ((LR * MR * UR) *ᵥ yVec) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = LInvR *ᵥ yVec := by rw [hDiagR, hDR_y]
        _ = z := by
          dsimp [yVec]
          rw [Matrix.mulVec_mulVec, hLInvR_LR, Matrix.one_mulVec]
  exact ⟨hrange_eq_ker ▸ π.quotKerEquivOfSurjective hsurj⟩

/-- Sheshadri's §3.1 `3 × 3` origin-regular non-free-cokernel witness matrix
(`arXiv:2611.03554v1`, §3.1): represents the cubic `b x^2 + (d - a) x y - c y^2` (when `a, b, c, d`
are linear forms) at size `3 < 2 * 3 - 1 = 5`, demonstrating that global cokernel freeness cannot
be weakened to origin regularity (`corank(M(0)) = 1`). -/
def nonfreeCokernelCubicMatrix {R : Type*} [CommRing R]
    (x y a b c d : R) : Matrix (Fin 3) (Fin 3) R :=
  ![![0, x, y], ![-y, 1 + a, b], ![x, c, 1 + d]]

/-- Exact determinant `b x^2 + (d - a) x y - c y^2` of `nonfreeCokernelCubicMatrix`. -/
theorem det_nonfreeCokernelCubicMatrix {R : Type*} [CommRing R]
    (x y a b c d : R) :
    (nonfreeCokernelCubicMatrix x y a b c d).det =
      b * x ^ 2 + (d - a) * x * y - c * y ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [nonfreeCokernelCubicMatrix]
  ring

/-- At the origin `(x, y, a, b, c, d) = 0`, `nonfreeCokernelCubicMatrix` equals `diag(0, 1, 1)`
(corank one at the origin). -/
theorem nonfreeCokernelCubicMatrix_at_origin {R : Type*} [CommRing R] :
    nonfreeCokernelCubicMatrix (0 : R) 0 0 0 0 0 =
      Matrix.diagonal ![0, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nonfreeCokernelCubicMatrix, Matrix.diagonal]

/-! ## Section 2: Odd-Skew Border Limit and General `(k + 7) × (k + 7)` Padded Representation -/

/-- Generic `3 × 3` skew-symmetric matrix `A(x)` with Pfaffian vector `x = (x_0, x_1, x_2)`. -/
def oddSkewMatrix {R : Type*} [CommRing R] (x : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  ![![0, -x 2, x 1], ![x 2, 0, -x 0], ![-x 1, x 0, 0]]

/-- The nine-variable boundary cubic form `Q_{3,0}(x, S) = xᵀ S x = ∑_{i, j} x_i S_{i, j} x_j`
(`arXiv:2611.03554v1`, §2 & Theorem 1.1). -/
def oddSkewCubicForm {R : Type*} [CommRing R]
    (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R) : R :=
  ∑ i : Fin 3, ∑ j : Fin 3, x i * S i j * x j

/-- `adj(A(x)) = x xᵀ` for the `3 × 3` skew-symmetric matrix `oddSkewMatrix x`. -/
theorem adjugate_oddSkewMatrix {R : Type*} [CommRing R] (x : Fin 3 → R) :
    (oddSkewMatrix x).adjugate = Matrix.vecMulVec x x := by
  ext i j
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp [oddSkewMatrix, Matrix.vecMulVec_apply] <;> ring

/-- Every `3 × 3` skew-symmetric matrix has determinant `0` over any commutative ring. -/
theorem det_oddSkewMatrix {R : Type*} [CommRing R] (x : Fin 3 → R) :
    (oddSkewMatrix x).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [oddSkewMatrix]
  ring

/-- Subleading `t^2` coefficient in `det(oddSkewMatrix x + t • S)` for arbitrary (not necessarily
symmetric) `3 × 3` matrices `S`, vanishing identically whenever `S.IsSymm`. -/
def oddSkewSubleadingCoeff {R : Type*} [CommRing R]
    (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R) : R :=
  x 0 * (S 0 0 * (S 2 1 - S 1 2) + S 1 0 * S 0 2 - S 0 1 * S 2 0) +
  x 1 * (S 1 1 * (S 0 2 - S 2 0) + S 2 1 * S 1 0 - S 1 2 * S 0 1) +
  x 2 * (S 2 2 * (S 1 0 - S 0 1) + S 0 2 * S 2 1 - S 2 0 * S 1 2)

/-- General `3 × 3` odd-skew border pencil identity for arbitrary `S : Matrix (Fin 3) (Fin 3) R`. -/
theorem det_oddSkewBorderPencil_general {R : Type*} [CommRing R]
    (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R) (t : R) :
    (oddSkewMatrix x + t • S).det =
      t * oddSkewCubicForm x S + t ^ 2 * oddSkewSubleadingCoeff x S + t ^ 3 * S.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three, oddSkewCubicForm, oddSkewSubleadingCoeff]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  simp [oddSkewMatrix]
  ring

/-- **Landsberg–Manivel–Ressayre / Sheshadri `3 × 3` Odd-Skew Border Limit Identity**
(`arXiv:2611.03554v1`, §2 Eq. (2) & §7.2):
over every commutative ring `R` and every symmetric `3 × 3` matrix `S` (`S.IsSymm`),
`det(A(x) + t • S) = t * (xᵀ S x) + t^3 * det(S)`. -/
theorem det_oddSkewBorderPencil {R : Type*} [CommRing R]
    (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R) (hS : S.IsSymm) (t : R) :
    (oddSkewMatrix x + t • S).det = t * oddSkewCubicForm x S + t ^ 3 * S.det := by
  have h10 : S 1 0 = S 0 1 := congr_fun (congr_fun hS 0) 1
  have h20 : S 2 0 = S 0 2 := congr_fun (congr_fun hS 0) 2
  have h21 : S 2 1 = S 1 2 := congr_fun (congr_fun hS 1) 2
  rw [det_oddSkewBorderPencil_general, oddSkewSubleadingCoeff, h10, h20, h21]
  ring

/-- Universal bordered determinant identity over any commutative ring `R` (without invertibility
or domain assumptions on `Z`):
`det [[α, -wᵀ], [-y, Z]] = α * det(Z) - ∑_{p, q} w_p adj(Z)_{p, q} y_q`. -/
lemma det_borderedBlock_adjugate {R : Type*} [CommRing R] :
    ∀ {k : ℕ} (α : R) (w y : Fin k → R) (Z : Matrix (Fin k) (Fin k) R),
      (Matrix.fromBlocks
        (Matrix.of (fun (_ _ : Unit) => α))
        (- Matrix.of (fun (_ : Unit) (q : Fin k) => w q))
        (- Matrix.of (fun (p : Fin k) (_ : Unit) => y p))
        Z).det =
      α * Z.det - ∑ p : Fin k, ∑ q : Fin k, w p * Z.adjugate p q * y q
  | 0, α, w, y, Z => by
      have hZ : Z.det = 1 := Matrix.det_isEmpty
      have hsum : (∑ p : Fin 0, ∑ q : Fin 0, w p * Z.adjugate p q * y q) = 0 := by simp
      rw [hZ, mul_one, hsum, sub_zero]
      let e : Unit ≃ (Unit ⊕ Fin 0) :=
        { toFun := Sum.inl
          invFun := fun s => match s with | Sum.inl u => u | Sum.inr i => Fin.elim0 i
          left_inv := fun _ => rfl
          right_inv := fun s => by cases s with | inl u => rfl | inr i => exact Fin.elim0 i }
      rw [← Matrix.det_submatrix_equiv_self e]
      simp [e, Matrix.det_unique]
  | k + 1, α, w, y, Z => by
      let CMap : R →+* Polynomial R := Polynomial.C
      let ZX : Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial R) := Matrix.charmatrix (-Z)
      let αMatX : Matrix Unit Unit (Polynomial R) := Matrix.of (fun (_ _ : Unit) => CMap α)
      let dMatX : Matrix Unit Unit (Polynomial R) := Matrix.of (fun (_ _ : Unit) => ZX.det)
      let wRowX : Matrix Unit (Fin (k + 1)) (Polynomial R) :=
        Matrix.of (fun (_ : Unit) (q : Fin (k + 1)) => CMap (w q))
      let yColX : Matrix (Fin (k + 1)) Unit (Polynomial R) :=
        Matrix.of (fun (p : Fin (k + 1)) (_ : Unit) => CMap (y p))
      let MX : Matrix (Unit ⊕ Fin (k + 1)) (Unit ⊕ Fin (k + 1)) (Polynomial R) :=
        Matrix.fromBlocks αMatX (- wRowX) (- yColX) ZX
      let EX : Matrix (Unit ⊕ Fin (k + 1)) (Unit ⊕ Fin (k + 1)) (Polynomial R) :=
        Matrix.fromBlocks dMatX 0 (ZX.adjugate * yColX) ZX.adjugate
      let topProdX : Matrix Unit Unit (Polynomial R) :=
        αMatX * dMatX - wRowX * (ZX.adjugate * yColX)
      have hProd :
          MX * EX =
            Matrix.fromBlocks
              topProdX
              (- wRowX * ZX.adjugate)
              0
              (ZX.det • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial R))) := by
        have hbl : - (yColX * dMatX) + ZX * (ZX.adjugate * yColX) = 0 := by
          rw [← Matrix.mul_assoc, Matrix.mul_adjugate]
          funext p u
          cases u
          simp [dMatX, Matrix.mul_apply]
          ring
        have htl : αMatX * dMatX + - (wRowX * (ZX.adjugate * yColX)) = topProdX := by
          simp [topProdX, sub_eq_add_neg]
        dsimp [MX, EX]
        rw [Matrix.fromBlocks_multiply]
        simp [Matrix.mul_adjugate, hbl, htl]
      have hDetEX : EX.det = ZX.det ^ (k + 1) := by
        have htrans : EX.det = dMatX.det * ZX.adjugate.det := by
          rw [← Matrix.det_transpose]
          dsimp [EX]
          rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.det_fromBlocks_zero₂₁,
            Matrix.det_transpose, Matrix.det_transpose]
        rw [htrans, Matrix.det_unique, Matrix.det_adjugate, Fintype.card_fin]
        dsimp [dMatX]
        simp [pow_succ, mul_comm]
      have hTopEntry :
          topProdX () () = CMap α * ZX.det - (wRowX * (ZX.adjugate * yColX)) () () := by
        simp [topProdX, αMatX, dMatX, Matrix.mul_apply]
      have hDetMul :
          MX.det * ZX.det ^ (k + 1) =
            (CMap α * ZX.det - (wRowX * (ZX.adjugate * yColX)) () ()) * ZX.det ^ (k + 1) := by
        calc
          MX.det * ZX.det ^ (k + 1) = (MX * EX).det := by rw [Matrix.det_mul, hDetEX]
          _ = topProdX.det *
                (ZX.det • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial R))).det := by
            rw [hProd, Matrix.det_fromBlocks_zero₂₁]
          _ = (CMap α * ZX.det - (wRowX * (ZX.adjugate * yColX)) () ()) * ZX.det ^ (k + 1) := by
            rw [Matrix.det_unique, hTopEntry, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
              mul_one]
      have hMonic : (ZX.det ^ (k + 1)).Monic := (Matrix.charpoly_monic (-Z)).pow (k + 1)
      have hPolyEq :
          MX.det = CMap α * ZX.det - (wRowX * (ZX.adjugate * yColX)) () () :=
        hMonic.isRegular.right hDetMul
      let ev0 : Polynomial R →+* R := Polynomial.evalRingHom 0
      have hev_C : ∀ r : R, ev0 (CMap r) = r := fun _ => Polynomial.eval_C
      have hev_ZX : ev0.mapMatrix ZX = Z := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [ZX, ev0, Matrix.charmatrix, Matrix.scalar_apply]
        · simp [ZX, ev0, Matrix.charmatrix, Matrix.scalar_apply, hij]
      have hev_MX :
          ev0.mapMatrix MX =
            Matrix.fromBlocks
              (Matrix.of (fun (_ _ : Unit) => α))
              (- Matrix.of (fun (_ : Unit) (q : Fin (k + 1)) => w q))
              (- Matrix.of (fun (p : Fin (k + 1)) (_ : Unit) => y p))
              Z := by
        ext (⟨⟩ | i) (⟨⟩ | j)
        · change Polynomial.eval 0 (CMap α) = α
          exact Polynomial.eval_C
        · change Polynomial.eval 0 (- CMap (w j)) = - w j
          simp [CMap]
        · change Polynomial.eval 0 (- CMap (y i)) = - y i
          simp [CMap]
        · exact congr_fun (congr_fun hev_ZX i) j
      have hev_detMX :
          ev0 MX.det =
            (Matrix.fromBlocks
              (Matrix.of (fun (_ _ : Unit) => α))
              (- Matrix.of (fun (_ : Unit) (q : Fin (k + 1)) => w q))
              (- Matrix.of (fun (p : Fin (k + 1)) (_ : Unit) => y p))
              Z).det := by
        rw [RingHom.map_det, hev_MX]
      have hev_detZX : ev0 ZX.det = Z.det := by
        rw [RingHom.map_det, hev_ZX]
      have hev_adjZX : ev0.mapMatrix ZX.adjugate = Z.adjugate := by
        rw [RingHom.map_adjugate, hev_ZX]
      have hev_rhs := congr_arg ev0 hPolyEq
      rw [hev_detMX, map_sub, map_mul, hev_C, hev_detZX] at hev_rhs
      rw [hev_rhs]
      congr 1
      have hQuadX :
          (wRowX * (ZX.adjugate * yColX)) () () =
            ∑ p : Fin (k + 1), ∑ q : Fin (k + 1), CMap (w p) * ZX.adjugate p q * CMap (y q) := by
        simp only [Matrix.mul_apply, wRowX, yColX, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hQuadX, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hadj_pq : ev0 (ZX.adjugate p q) = Z.adjugate p q :=
        congr_fun (congr_fun hev_adjZX p) q
      rw [map_mul, map_mul, hev_C, hev_C, hadj_pq]

/-- Index type of size `k + 7` for Sheshadri's padded odd-skew affine representation
(`arXiv:2611.03554v1`, §6.2). -/
abbrev PaddedOddSkewIndex (k : ℕ) : Type :=
  Unit ⊕ ((Fin 3 ⊕ Fin 3) ⊕ Fin k)

/-- Cardinality of `PaddedOddSkewIndex k` equals `k + 7`. -/
lemma card_paddedOddSkewIndex (k : ℕ) :
    Fintype.card (PaddedOddSkewIndex k) = k + 7 := by
  simp only [PaddedOddSkewIndex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- The `(k + 7) × (k + 7)` padded odd-skew affine matrix
`[[0, xᵀ, 0, 0], [0, I_3, S, U], [x, 0, I_3, 0], [0, 0, V, Z]]`
(`arXiv:2611.03554v1`, §6.2). -/
def paddedOddSkewMatrix {R : Type*} [CommRing R] {k : ℕ}
    (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R)
    (U : Matrix (Fin 3) (Fin k) R) (V : Matrix (Fin k) (Fin 3) R)
    (Z : Matrix (Fin k) (Fin k) R) :
    Matrix (PaddedOddSkewIndex k) (PaddedOddSkewIndex k) R :=
  Matrix.fromBlocks
    (0 : Matrix Unit Unit R)
    (fun (_ : Unit) (idx : (Fin 3 ⊕ Fin 3) ⊕ Fin k) =>
      match idx with
      | Sum.inl (Sum.inl j) => x j
      | _ => 0)
    (fun (idx : (Fin 3 ⊕ Fin 3) ⊕ Fin k) (_ : Unit) =>
      match idx with
      | Sum.inl (Sum.inr i) => x i
      | _ => 0)
    (Matrix.fromBlocks
      (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) R) S 0 1)
      (fun (ab : Fin 3 ⊕ Fin 3) (q : Fin k) =>
        match ab with
        | Sum.inl i => U i q
        | Sum.inr _ => 0)
      (fun (p : Fin k) (ab : Fin 3 ⊕ Fin 3) =>
        match ab with
        | Sum.inl _ => 0
        | Sum.inr j => V p j)
      Z)

/-- The padded odd-skew boundary form `Q_{3, k}(x, S, U, V, Z) = (det Z)(xᵀ S x) - xᵀ U adj(Z) V x`
(`arXiv:2611.03554v1`, §6.2 & §7). -/
def paddedOddSkewForm {R : Type*} [CommRing R] {k : ℕ}
    (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R)
    (U : Matrix (Fin 3) (Fin k) R) (V : Matrix (Fin k) (Fin 3) R)
    (Z : Matrix (Fin k) (Fin k) R) : R :=
  Z.det * oddSkewCubicForm x S -
    ∑ a : Fin 3, ∑ p : Fin k, ∑ q : Fin k, ∑ b : Fin 3,
      x a * U a p * Z.adjugate p q * V q b * x b

/-- **General `(k + 7) × (k + 7)` Affine Determinantal Representation of Padded Odd-Skew Forms**
(`arXiv:2611.03554v1`, §6.2):
over every commutative ring `R`, every padding dimension `k : ℕ`, and every (possibly singular)
`k × k` matrix `Z`, `det(paddedOddSkewMatrix x S U V Z) = paddedOddSkewForm x S U V Z`. -/
theorem det_paddedOddSkewMatrix {R : Type*} [CommRing R] {k : ℕ}
    (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R)
    (U : Matrix (Fin 3) (Fin k) R) (V : Matrix (Fin k) (Fin 3) R)
    (Z : Matrix (Fin k) (Fin k) R) :
    (paddedOddSkewMatrix x S U V Z).det = paddedOddSkewForm x S U V Z := by
  let eSwap : ((Fin 3 ⊕ Fin 3) ⊕ (Unit ⊕ Fin k)) ≃ PaddedOddSkewIndex k :=
    { toFun := fun idx =>
        match idx with
        | Sum.inl ab => Sum.inr (Sum.inl ab)
        | Sum.inr (Sum.inl u) => Sum.inl u
        | Sum.inr (Sum.inr p) => Sum.inr (Sum.inr p)
      invFun := fun idx =>
        match idx with
        | Sum.inl u => Sum.inr (Sum.inl u)
        | Sum.inr (Sum.inl ab) => Sum.inl ab
        | Sum.inr (Sum.inr p) => Sum.inr (Sum.inr p)
      left_inv := fun idx => by rcases idx with ab | (u | p) <;> rfl
      right_inv := fun idx => by rcases idx with u | (ab | p) <;> rfl }
  let A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R :=
    Matrix.fromBlocks 1 S 0 1
  let AInv : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) R :=
    Matrix.fromBlocks 1 (-S) 0 1
  let xCol : Matrix (Fin 3) Unit R := Matrix.of (fun i _ => x i)
  let xRow : Matrix Unit (Fin 3) R := Matrix.of (fun _ j => x j)
  let B : Matrix (Fin 3 ⊕ Fin 3) (Unit ⊕ Fin k) R :=
    Matrix.fromBlocks 0 U xCol 0
  let C : Matrix (Unit ⊕ Fin k) (Fin 3 ⊕ Fin 3) R :=
    Matrix.fromBlocks xRow 0 0 V
  let D : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) R :=
    Matrix.fromBlocks 0 0 0 Z
  have hSub :
      (paddedOddSkewMatrix x S U V Z).submatrix eSwap eSwap =
        Matrix.fromBlocks A B C D := by
    ext (a | b) (c | d)
    · rcases a with a1 | a2 <;> rcases c with c1 | c2 <;> rfl
    · rcases a with a1 | a2 <;> rcases d with ⟨⟩ | d2 <;> rfl
    · rcases b with ⟨⟩ | b2 <;> rcases c with c1 | c2 <;> rfl
    · rcases b with ⟨⟩ | b2 <;> rcases d with ⟨⟩ | d2 <;> rfl
  rw [← Matrix.det_submatrix_equiv_self eSwap, hSub]
  have hAAInv : A * AInv = 1 := by
    simp [A, AInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hAInvA : AInv * A = 1 := by
    simp [A, AInv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hdetA : A.det = 1 := by
    simp [A]
  let _ : Invertible A := ⟨AInv, hAInvA, hAAInv⟩
  rw [Matrix.det_fromBlocks₁₁, hdetA, one_mul]
  let wVec : Fin k → R := fun p => ∑ a : Fin 3, x a * U a p
  let yVec : Fin k → R := fun q => ∑ b : Fin 3, V q b * x b
  have hSchur :
      D - C * ⅟A * B =
        Matrix.fromBlocks
          (Matrix.of (fun (_ _ : Unit) => oddSkewCubicForm x S))
          (- Matrix.of (fun (_ : Unit) (p : Fin k) => wVec p))
          (- Matrix.of (fun (q : Fin k) (_ : Unit) => yVec q))
          Z := by
    change D - C * AInv * B = _
    have hCA : C * AInv = Matrix.fromBlocks xRow (- (xRow * S)) 0 V := by
      simp [C, AInv, Matrix.fromBlocks_multiply]
    have hCAInvB :
        C * AInv * B =
          Matrix.fromBlocks
            (Matrix.of (fun (_ _ : Unit) => - oddSkewCubicForm x S))
            (Matrix.of (fun (_ : Unit) (p : Fin k) => wVec p))
            (Matrix.of (fun (q : Fin k) (_ : Unit) => yVec q))
            0 := by
      rw [hCA]
      dsimp [B]
      rw [Matrix.fromBlocks_multiply]
      ext (⟨⟩ | q) (⟨⟩ | p)
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_zero, zero_add, Matrix.neg_mul,
          Matrix.neg_apply, Matrix.of_apply, oddSkewCubicForm]
        congr 1
        simp only [Matrix.mul_apply, xRow, xCol, Matrix.of_apply, Finset.sum_mul]
        exact Finset.sum_comm
      · simp [xRow, wVec, Matrix.mul_apply]
      · simp [xCol, yVec, Matrix.mul_apply]
      · simp
    rw [hCAInvB]
    ext (⟨⟩ | q) (⟨⟩ | p) <;> simp [D]
  rw [hSchur, det_borderedBlock_adjugate, paddedOddSkewForm]
  rw [mul_comm (oddSkewCubicForm x S) Z.det]
  congr 1
  have hexpand :
      (∑ p : Fin k, ∑ q : Fin k, wVec p * Z.adjugate p q * yVec q) =
        ∑ p : Fin k, ∑ q : Fin k, ∑ a : Fin 3, ∑ b : Fin 3,
          x a * U a p * Z.adjugate p q * V q b * x b := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    dsimp [wVec, yVec]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hexpand]
  conv_lhs =>
    arg 2
    ext p
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-! ## Section 3: GCT Homogeneous Orbit-Closure Invariant Vanishing on Border Limits -/

/-- Homogeneous scaling identity `aeval (s • Q) I = s ^ δ * aeval Q I` for any `δ`-homogeneous
multivariate polynomial `I` over any `R`-algebra `A`. -/
lemma aeval_smul_of_isHomogeneous {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {δ : ℕ} {I : MvPolynomial ι R} (hI : I.IsHomogeneous δ) (s : A) (Q : ι → A) :
    MvPolynomial.aeval (fun i => s * Q i) I = s ^ δ * MvPolynomial.aeval Q I := by
  conv_lhs => rw [← MvPolynomial.homogeneousComponent_eq_self hI]
  conv_rhs => rw [← MvPolynomial.homogeneousComponent_eq_self hI]
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d.degree = δ := (Finset.mem_filter.mp hd).2
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod]
  have hpow :
      (∏ i ∈ d.support, (s * Q i) ^ d i) =
        s ^ δ * (∏ i ∈ d.support, Q i ^ d i) := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i ∈ d.support, d i = δ := hdeg
    rw [hsum]
  rw [hpow, ← mul_assoc, mul_comm (algebraMap R A (I.coeff d)) (s ^ δ), mul_assoc]

/-- **GCT Homogeneous Orbit-Closure Invariant Vanishing on Algebraic Border Limits**
(Mulmuley–Sohoni 2001; Bürgisser–Ikenmeyer–Panova 2019, `arXiv:1604.06431`):
over every commutative ring `R`, if a target coordinate vector `f : ι → R` is the `t = 0` limit of
a polynomial degeneration family `Q : ι → Polynomial R` (`∀ i, (Q i).eval 0 = f i`) such that a
`δ`-homogeneous invariant `I ∈ MvPolynomial ι R` vanishes on the shifted pencil `X^k • Q` in
`Polynomial R`, then `I` vanishes identically at `f`. -/
theorem homogeneous_invariant_vanishes_on_border_limit {R ι : Type*} [CommRing R]
    {δ : ℕ} (I : MvPolynomial ι R) (hI : I.IsHomogeneous δ)
    (f : ι → R) (Q : ι → Polynomial R) (hlim : ∀ i : ι, (Q i).eval 0 = f i)
    (k : ℕ) (hvanish : MvPolynomial.aeval (fun i => Polynomial.X ^ k * Q i) I = 0) :
    MvPolynomial.eval f I = 0 := by
  have hscale :
      MvPolynomial.aeval (fun i => Polynomial.X ^ k * Q i) I =
        (Polynomial.X ^ k) ^ δ * MvPolynomial.aeval Q I :=
    aeval_smul_of_isHomogeneous hI (Polynomial.X ^ k) Q
  rw [hscale, ← pow_mul] at hvanish
  have hMonic : ((Polynomial.X : Polynomial R) ^ (k * δ)).Monic :=
    Polynomial.monic_X_pow (k * δ)
  have hQ_zero : MvPolynomial.aeval Q I = 0 :=
    (hMonic.mul_right_eq_zero_iff).mp hvanish
  have hev0 := congr_arg (Polynomial.eval 0) hQ_zero
  simp only [Polynomial.eval_zero] at hev0
  have hcomp :
      (Polynomial.evalRingHom (0 : R)).comp (MvPolynomial.aeval Q).toRingHom =
        MvPolynomial.eval f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simpa using hlim i
  have hlhs :
      Polynomial.eval 0 (MvPolynomial.aeval Q I) =
        ((Polynomial.evalRingHom (0 : R)).comp (MvPolynomial.aeval Q).toRingHom) I := rfl
  rw [hlhs, hcomp] at hev0
  exact hev0

/-- Exponents of degree-three monomials in variables `σ`, indexing the coordinate space
`Sym³(V*)` of homogeneous cubic forms in `MvPolynomial σ A`. -/
abbrev CubicMonomial (σ : Type*) : Type _ :=
  { μ : σ →₀ ℕ // μ.degree = 3 }

/-- Coordinate vector in `Sym³(V*)` of a polynomial `F : MvPolynomial σ A`, extracting the
coefficient of every cubic monomial `μ : CubicMonomial σ`. -/
def cubicCoeffVec {A σ : Type*} [CommSemiring A] (F : MvPolynomial σ A) :
    CubicMonomial σ → A :=
  fun μ => F.coeff μ.1

/-- A matrix over `MvPolynomial σ A` is a matrix of linear forms if every entry is homogeneous
of degree one in the variables `σ`. -/
def IsLinearFormMatrix {A σ m n : Type*} [CommSemiring A]
    (M : Matrix m n (MvPolynomial σ A)) : Prop :=
  ∀ i : m, ∀ j : n, (M i j).IsHomogeneous 1

/-- Mapping coefficients of a homogeneous multivariate polynomial along a ring homomorphism
preserves homogeneity of the same total degree. -/
lemma isHomogeneous_map_of_isHomogeneous {R A σ : Type*} [CommSemiring R] [CommSemiring A]
    (φ : R →+* A) {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) :
    (MvPolynomial.map φ p).IsHomogeneous n := by
  intro d hd
  rw [MvPolynomial.coeff_map] at hd
  have hne : p.coeff d ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hd
    exact hd rfl
  exact hp hne

/-- Multiplying a degree-`n` homogeneous multivariate polynomial by a scalar `C a` preserves
homogeneity of degree `n`. -/
lemma isHomogeneous_C_mul {A σ : Type*} [CommSemiring A]
    (a : A) {n : ℕ} {p : MvPolynomial σ A} (hp : p.IsHomogeneous n) :
    (MvPolynomial.C a * p).IsHomogeneous n := by
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C σ a).mul hp

/-- Every entry of `oddSkewMatrix y` is a linear form whenever each `y a` is a linear form. -/
lemma isLinearFormMatrix_oddSkewMatrix {A σ : Type*} [CommRing A]
    {y : Fin 3 → MvPolynomial σ A} (hy : ∀ a : Fin 3, (y a).IsHomogeneous 1) :
    IsLinearFormMatrix (oddSkewMatrix y) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [oddSkewMatrix]
  · exact MvPolynomial.isHomogeneous_zero σ A 1
  · exact (hy 2).neg
  · exact hy 1
  · exact hy 2
  · exact MvPolynomial.isHomogeneous_zero σ A 1
  · exact (hy 0).neg
  · exact (hy 1).neg
  · exact hy 0
  · exact MvPolynomial.isHomogeneous_zero σ A 1

/-- **GCT `3 × 3` Determinant Orbit-Closure Invariant Blindness to `Q_{3,0}`**:
over every commutative ring `R` and variable set `σ`, if `x : Fin 3 → MvPolynomial σ R` is a
triple of linear forms and `S : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)` is a `3 × 3` matrix of
linear forms, then every `δ`-homogeneous polynomial invariant
`I ∈ MvPolynomial (CubicMonomial σ) R` on `Sym³(V*)` that vanishes on the cubic-monomial
coefficient tuple `cubicCoeffVec M.det` of **one** determinant `M.det` for every `3 × 3` matrix of
linear forms `M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ (Polynomial R))` vanishes at the
cubic-monomial coefficient tuple `cubicCoeffVec (oddSkewCubicForm x S)` — proving that `3 × 3`
determinant orbit-closure invariants cannot separate `Q_{3,0}` from the `3 × 3` determinant orbit
even though exact determinantal complexity satisfies `dc_ℂ(Q_{3,0}) = 7 > 3`. -/
theorem gct_invariant_blind_to_oddSkewCubicForm {R σ : Type*} [CommRing R]
    {δ : ℕ} (I : MvPolynomial (CubicMonomial σ) R) (hI : I.IsHomogeneous δ)
    (x : Fin 3 → MvPolynomial σ R) (hx : ∀ a : Fin 3, (x a).IsHomogeneous 1)
    (S : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)) (hS : IsLinearFormMatrix S)
    (hDetVanish :
      ∀ M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ (Polynomial R)),
        IsLinearFormMatrix M →
        MvPolynomial.aeval (cubicCoeffVec M.det) I = 0) :
    MvPolynomial.eval (cubicCoeffVec (oddSkewCubicForm x S)) I = 0 := by
  let liftC : MvPolynomial σ R →+* MvPolynomial σ (Polynomial R) :=
    MvPolynomial.map Polynomial.C
  let xLift : Fin 3 → MvPolynomial σ (Polynomial R) := fun a => liftC (x a)
  let SLift : Matrix (Fin 3) (Fin 3) (MvPolynomial σ (Polynomial R)) := liftC.mapMatrix S
  let tPoly : MvPolynomial σ (Polynomial R) := MvPolynomial.C Polynomial.X
  let M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ (Polynomial R)) :=
    oddSkewMatrix xLift + tPoly • SLift
  have hxLift : ∀ a : Fin 3, (xLift a).IsHomogeneous 1 := fun a =>
    isHomogeneous_map_of_isHomogeneous Polynomial.C (hx a)
  have hM_lin : IsLinearFormMatrix M := by
    intro i j
    have hSkew : (oddSkewMatrix xLift i j).IsHomogeneous 1 :=
      isLinearFormMatrix_oddSkewMatrix hxLift i j
    have hSym : (tPoly * SLift i j).IsHomogeneous 1 :=
      isHomogeneous_C_mul Polynomial.X
        (isHomogeneous_map_of_isHomogeneous Polynomial.C (hS i j))
    simpa [M, smul_eq_mul] using hSkew.add hSym
  let Q : CubicMonomial σ → Polynomial R :=
    fun μ =>
      Polynomial.C ((oddSkewCubicForm x S).coeff μ.1) +
      Polynomial.X * Polynomial.C ((oddSkewSubleadingCoeff x S).coeff μ.1) +
      Polynomial.X ^ 2 * Polynomial.C (S.det.coeff μ.1)
  have hlim : ∀ μ : CubicMonomial σ, (Q μ).eval 0 = cubicCoeffVec (oddSkewCubicForm x S) μ := by
    intro μ
    simp [Q, cubicCoeffVec]
  have hM_det :
      M.det =
        MvPolynomial.C Polynomial.X * liftC (oddSkewCubicForm x S) +
        MvPolynomial.C (Polynomial.X ^ 2) * liftC (oddSkewSubleadingCoeff x S) +
        MvPolynomial.C (Polynomial.X ^ 3) * liftC S.det := by
    dsimp [M]
    rw [det_oddSkewBorderPencil_general]
    have hCubic :
        oddSkewCubicForm xLift SLift = liftC (oddSkewCubicForm x S) := by
      simp [xLift, SLift, oddSkewCubicForm, map_sum, map_mul]
    have hSublead :
        oddSkewSubleadingCoeff xLift SLift = liftC (oddSkewSubleadingCoeff x S) := by
      simp [xLift, SLift, oddSkewSubleadingCoeff]
    have hSdet : SLift.det = liftC S.det :=
      (RingHom.map_det liftC S).symm
    rw [hCubic, hSublead, hSdet]
    simp [tPoly, map_pow]
  have hM_coeff :
      cubicCoeffVec M.det = fun μ : CubicMonomial σ => Polynomial.X ^ 1 * Q μ := by
    funext μ
    change MvPolynomial.lcoeff (Polynomial R) μ.1 M.det = Polynomial.X ^ 1 * Q μ
    rw [hM_det, map_add, map_add]
    change
      (MvPolynomial.C Polynomial.X * liftC (oddSkewCubicForm x S)).coeff μ.1 +
        (MvPolynomial.C (Polynomial.X ^ 2) * liftC (oddSkewSubleadingCoeff x S)).coeff μ.1 +
        (MvPolynomial.C (Polynomial.X ^ 3) * liftC S.det).coeff μ.1 =
      Polynomial.X ^ 1 * Q μ
    simp only [MvPolynomial.coeff_C_mul, liftC, MvPolynomial.coeff_map, Q]
    ring
  have hvanish : MvPolynomial.aeval (fun μ => Polynomial.X ^ 1 * Q μ) I = 0 := by
    rw [← hM_coeff]
    exact hDetVanish M hM_lin
  exact homogeneous_invariant_vanishes_on_border_limit I hI
    (cubicCoeffVec (oddSkewCubicForm x S)) Q hlim 1 hvanish

/-- Canonical nine-variable index type for Sheshadri's universal boundary cubic `Q_{3,0}(x, S)`:
three Pfaffian variables `Sum.inl i` (`i : Fin 3`) and six upper-triangular symmetric matrix
variables `Sum.inr p` (`p : { q : Fin 3 × Fin 3 // q.1 ≤ q.2 }`). -/
abbrev OddSkewVar : Type :=
  Fin 3 ⊕ { q : Fin 3 × Fin 3 // q.1 ≤ q.2 }

/-- Universal Pfaffian linear-form vector `x = (X₀, X₁, X₂)` over `OddSkewVar`. -/
noncomputable def universalOddSkewVec (R : Type*) [CommRing R] :
    Fin 3 → MvPolynomial OddSkewVar R :=
  fun i => MvPolynomial.X (Sum.inl i)

/-- Universal symmetric `3 × 3` matrix of linear forms `S_{i, j} = S_{j, i}` over `OddSkewVar`. -/
noncomputable def universalOddSkewSymmMatrix (R : Type*) [CommRing R] :
    Matrix (Fin 3) (Fin 3) (MvPolynomial OddSkewVar R) :=
  fun i j =>
    if h : i ≤ j then
      MvPolynomial.X (Sum.inr ⟨(i, j), h⟩)
    else
      MvPolynomial.X (Sum.inr ⟨(j, i), le_of_not_ge h⟩)

/-- Universal nine-variable cubic form `Q_{3,0} = xᵀ S x ∈ MvPolynomial OddSkewVar R`. -/
noncomputable def universalOddSkewCubicForm (R : Type*) [CommRing R] :
    MvPolynomial OddSkewVar R :=
  oddSkewCubicForm (universalOddSkewVec R) (universalOddSkewSymmMatrix R)

/-- Symmetry of `universalOddSkewSymmMatrix R`. -/
lemma isSymm_universalOddSkewSymmMatrix (R : Type*) [CommRing R] :
    (universalOddSkewSymmMatrix R).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, universalOddSkewSymmMatrix]
  by_cases hij : j ≤ i
  · by_cases hji : i ≤ j
    · have hEq : i = j := le_antisymm hji hij
      subst hEq
      simp
    · simp [hij, hji]
  · have hji : i ≤ j := le_of_not_ge hij
    simp [hij, hji]

/-- Every entry of `universalOddSkewVec R` is homogeneous of degree one. -/
lemma isHomogeneous_universalOddSkewVec (R : Type*) [CommRing R] (a : Fin 3) :
    (universalOddSkewVec R a).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X R (Sum.inl a)

/-- `universalOddSkewSymmMatrix R` is a `3 × 3` matrix of linear forms. -/
lemma isLinearFormMatrix_universalOddSkewSymmMatrix (R : Type*) [CommRing R] :
    IsLinearFormMatrix (universalOddSkewSymmMatrix R) := by
  intro i j
  dsimp [universalOddSkewSymmMatrix]
  split_ifs with h
  · exact MvPolynomial.isHomogeneous_X R _
  · exact MvPolynomial.isHomogeneous_X R _

/-- `universalOddSkewCubicForm R` is homogeneous of degree three in `OddSkewVar`. -/
lemma isHomogeneous_universalOddSkewCubicForm (R : Type*) [CommRing R] :
    (universalOddSkewCubicForm R).IsHomogeneous 3 := by
  unfold universalOddSkewCubicForm oddSkewCubicForm
  refine Finset.sum_induction _ (fun p : MvPolynomial OddSkewVar R => p.IsHomogeneous 3)
    (fun _ _ ha hb => ha.add hb) (MvPolynomial.isHomogeneous_zero _ _ 3) fun i _ => ?_
  refine Finset.sum_induction _ (fun p : MvPolynomial OddSkewVar R => p.IsHomogeneous 3)
    (fun _ _ ha hb => ha.add hb) (MvPolynomial.isHomogeneous_zero _ _ 3) fun j _ => ?_
  have h1 : (universalOddSkewVec R i * universalOddSkewSymmMatrix R i j).IsHomogeneous 2 :=
    (isHomogeneous_universalOddSkewVec R i).mul (isLinearFormMatrix_universalOddSkewSymmMatrix R i j)
  simpa using h1.mul (isHomogeneous_universalOddSkewVec R j)

/-- Non-triviality witness: `cubicCoeffVec (universalOddSkewCubicForm R)` is nonzero over every
nontrivial commutative ring `R` (specializing `X₀ = 1, S₀₀ = 1` and all other variables to `0`
yields `1 ≠ 0`). -/
lemma cubicCoeffVec_universalOddSkewCubicForm_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    cubicCoeffVec (universalOddSkewCubicForm R) ≠ 0 := by
  intro hZero
  have hPolyZero : universalOddSkewCubicForm R = 0 := by
    ext d
    change (universalOddSkewCubicForm R).coeff d = 0
    by_contra hne
    have hw : (Finsupp.weight 1) d = 3 := isHomogeneous_universalOddSkewCubicForm R hne
    have hdeg : d.degree = 3 := by
      rw [Finsupp.degree_apply]
      simpa [Finsupp.weight_apply, Finsupp.sum] using hw
    exact hne (congr_fun hZero ⟨d, hdeg⟩)
  let φ : OddSkewVar → R := fun v =>
    match v with
    | Sum.inl i => if i = 0 then 1 else 0
    | Sum.inr p => if p.1 = (0, 0) then 1 else 0
  have hev0 : MvPolynomial.eval φ (universalOddSkewCubicForm R) = 0 := by
    rw [hPolyZero, map_zero]
  unfold universalOddSkewCubicForm oddSkewCubicForm at hev0
  simp only [Fin.sum_univ_three, universalOddSkewVec, universalOddSkewSymmMatrix] at hev0
  simp [φ] at hev0

end TruthMines.PvsNPBarriers
