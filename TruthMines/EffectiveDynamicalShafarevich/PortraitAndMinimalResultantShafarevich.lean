import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TruthMines.EffectiveDynamicalShafarevich.HigherDimDynamicalShafarevich

/-!
# Effective Portrait & Differential Good Reduction Shafarevich and Minimal Dynamical Resultant on $\mathbb{P}^1_K$

This module specializes and strengthens the higher-dimensional effective Dynamical Shafarevich
machinery on $\mathbb{P}^1_K$ ($N = 1$, $d \ge 2$) for rational maps with portrait good reduction
(Silverman, *Pacific J. Math.* **295**(1), 2018, Theorem 1(a); Szpiro–West, *J. Number Theory*
**170**, 2017, Theorem 1.8) or critical+branch good reduction (Szpiro–Tucker, *Pure Appl. Math. Q.*
**4**(3), 2008, §6.1 & §6.4):

1. **Homogeneous Sylvester Resultant & $\mathrm{PGL}_2$-Invariance (`homogResultant`)**:
   Defines the degree-$(d, d)$ Sylvester matrix `homogSylvesterMatrix F` and resultant
   `homogResultant F` of a binary homogeneous endomorphism $F = (F_0, F_1)$ of $\mathbb{P}^1$,
   proves the algebraic non-vanishing criterion over `AlgebraicClosure K` (no nontrivial common
   homogeneous root), and establishes $\mathrm{PGL}_2(K)$-conjugacy invariance of
   `homogResultant F ≠ 0`.
2. **Silverman's Minimal Dynamical Resultant (`dynamicalLogMinResultant`)**:
   Defines the local minimal resultant valuation `localMinResultantOrd v F` over $\mathcal{O}_{K,v}$-integral
   $\mathrm{PGL}_2(K)$-conjugate models at every finite place $v$, the finite ordinary bad-reduction
   support `dynamicalBadPlaces F`, and the degree-normalized logarithmic minimal resultant
   `dynamicalLogMinResultant F = (1 / [K : ℚ]) ∑_v ord_v(ℜ_F) log N(v)` (Silverman, *The Arithmetic
   of Dynamical Systems*, 2007, §4.11), proving $\mathrm{PGL}_2(K)$-conjugacy invariance,
   nonnegativity, and comparison with the Weil height of any global $\mathcal{O}_K$-integral model.
   (As shown by Szpiro–Tepper–Williams, *Publ. Mat.* **58**(2), 2014, Example 5.11, bounding
   `dynamicalLogMinResultant` requires portrait or critical-locus reduction data outside $S$ rather
   than ordinary good reduction outside `dynamicalBadPlaces F` alone.)
3. **Ramified Multiplicity Rigidity on $\mathbb{P}^1$ (`p1_ramified_jet_corank_one`)**:
   Constructs the ring-theoretic directional jet evaluation matrix `ramifiedJetMatrix` encoding
   local ramification multiplicities $(Q_{\mathrm{src}(a),1} X_0 - Q_{\mathrm{src}(a),0} X_1)^{e_a}
   \mid (Q_{\mathrm{tgt}(a),1} F_0 - Q_{\mathrm{tgt}(a),0} F_1)$, and proves that whenever
   $\sum_a e_a \ge 2d + 1$ and $\mathrm{homogResultant}(F) \ne 0$, the jet linear system has
   corank $1$. By Riemann–Hurwitz ($\sum_{c \in \mathrm{Crit}(F)} (e_F(c) - 1) = 2d - 2$), this
   holds both for any $(2d + 1)$-point portrait ($e_a = 1$) and for critical+branch configurations
   with $|\mathrm{Crit}(F)| \ge 3$ ($\sum_{c \in \mathrm{Crit}(F)} e_F(c) \ge 2d + 1$).
4. **Effective Portrait & Critical+Branch Shafarevich and Minimal Resultant Bounds**:
   Establishes explicit class-number-free and regulator-free polynomial bounds on both the
   $\mathcal{O}_K$-integral $\mathrm{PGL}_2(K)$-conjugate model height and
   `dynamicalLogMinResultant F` in $|\mathrm{discr}(K)|$ and $\prod_{v \in S} N(v)$ whenever
   $2 \mid d$ or an odd-cardinality Galois-stable sub-configuration exists, deduces Northcott
   finiteness of $\mathrm{PGL}_2(K)$-conjugacy classes, and proves an unconditional (all-$d \ge 2$)
   Galois-field bound over $L = E^{\ker \mathrm{galPermHom}}$ ($[L : K] \le n!$).
-/

set_option autoImplicit false

namespace TruthMines.EffectiveDynamicalShafarevich

open scoped Classical BigOperators Matrix NumberField
open NumberField MvPolynomial
open TruthMines.Core
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential
open TruthMines.SzpiroAndEffectiveShafarevich

/-! ## Section 1: Binary Homogeneous Forms, Dehomogenization & Homogeneous Sylvester Resultant -/

/-- The `k`-th degree-`d` binary monomial index `X_0^k X_1^{d - k} ∈ MonomIdx 1 d`
for `k : Fin (d + 1)`. -/
noncomputable def binaryMonom (d : ℕ) (k : Fin (d + 1)) : MonomIdx 1 d :=
  ⟨Finsupp.single (0 : Fin 2) k.1 + Finsupp.single (1 : Fin 2) (d - k.1), by
    have hk : k.1 ≤ d := Nat.lt_succ_iff.mp k.isLt
    rw [Finsupp.degree_eq_weight_one, map_add, Finsupp.weight_single, Finsupp.weight_single]
    simp [hk]⟩

@[simp]
lemma binaryMonom_apply_zero (d : ℕ) (k : Fin (d + 1)) :
    (binaryMonom d k).1 0 = k.1 := by
  simp [binaryMonom]

@[simp]
lemma binaryMonom_apply_one (d : ℕ) (k : Fin (d + 1)) :
    (binaryMonom d k).1 1 = d - k.1 := by
  simp [binaryMonom]

/-- Exact equivalence `Fin (d + 1) ≃ MonomIdx 1 d` enumerating degree-`d` binary monomials. -/
noncomputable def binaryMonomEquiv (d : ℕ) : Fin (d + 1) ≃ MonomIdx 1 d where
  toFun := binaryMonom d
  invFun e := ⟨e.1 0, by
    have hdeg : e.1 0 + e.1 1 = d := by
      have hsub : e.1.support ⊆ Finset.univ := Finset.subset_univ _
      have h1 : e.1.degree = ∑ i : Fin 2, e.1 i :=
        Finset.sum_subset hsub fun i _ hi => Finsupp.notMem_support_iff.mp hi
      rw [Fin.sum_univ_two] at h1
      exact h1.symm.trans e.2
    omega⟩
  left_inv k := by ext; simp
  right_inv e := by
    apply Subtype.ext
    have hdeg : e.1 0 + e.1 1 = d := by
      have hsub : e.1.support ⊆ Finset.univ := Finset.subset_univ _
      have h1 : e.1.degree = ∑ i : Fin 2, e.1 i :=
        Finset.sum_subset hsub fun i _ hi => Finsupp.notMem_support_iff.mp hi
      rw [Fin.sum_univ_two] at h1
      exact h1.symm.trans e.2
    ext i
    fin_cases i
    · simp
    · simp; omega

/-- Dehomogenization ring homomorphism `R[X_0, X_1] →+* R[X]` sending `X_0 ↦ X` and `X_1 ↦ 1`. -/
noncomputable def dehomogHom (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]

@[simp]
lemma dehomogHom_C {R : Type*} [CommRing R] (c : R) :
    dehomogHom R (MvPolynomial.C c) = Polynomial.C c := by
  simp [dehomogHom]

@[simp]
lemma dehomogHom_X_zero {R : Type*} [CommRing R] :
    dehomogHom R (MvPolynomial.X 0) = Polynomial.X := by
  simp [dehomogHom]

@[simp]
lemma dehomogHom_X_one {R : Type*} [CommRing R] :
    dehomogHom R (MvPolynomial.X 1) = 1 := by
  simp [dehomogHom]

lemma dehomogHom_monomial {R : Type*} [CommRing R] (s : Fin 2 →₀ ℕ) (c : R) :
    dehomogHom R (MvPolynomial.monomial s c) = Polynomial.C c * Polynomial.X ^ (s 0) := by
  simp only [dehomogHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  congr 1
  have hsub : s.support ⊆ Finset.univ := Finset.subset_univ _
  rw [Finsupp.prod_of_support_subset s hsub _ (fun i _ => by simp), Fin.prod_univ_two]
  simp

lemma dehomogHom_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : MvPolynomial (Fin 2) R) :
    Polynomial.map φ (dehomogHom R p) = dehomogHom S (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      fin_cases i <;> simp [map_mul, hp]

lemma eval_dehomogHom {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) R) (z : R) :
    (dehomogHom R p).eval z = MvPolynomial.eval ![z, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      fin_cases i <;> simp [map_mul, hp]

lemma dehomogHom_eq_sum_binaryMonom {R : Type*} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous d) :
    dehomogHom R p =
      ∑ k : Fin (d + 1), Polynomial.C (p.coeff (binaryMonom d k).1) * Polynomial.X ^ k.1 := by
  have hp_sum : p = ∑ e : MonomIdx 1 d, MvPolynomial.monomial e.1 (p.coeff e.1) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    symm
    refine Finset.sum_bij_ne_zero (fun e _ _ => e.1)
      (fun e _ hne => MvPolynomial.mem_support_iff.mpr fun hc => hne (by simp [hc]))
      (fun e₁ _ _ e₂ _ _ h => Subtype.ext h)
      (fun s hs hne =>
        ⟨⟨s, (DFunLike.congr_fun Finsupp.degree_eq_weight_one s).trans (hp (MvPolynomial.mem_support_iff.mp hs))⟩,
          Finset.mem_univ _, hne, rfl⟩)
      (fun _ _ _ => rfl)
  conv_lhs => rw [hp_sum]
  rw [map_sum, ← (binaryMonomEquiv d).sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [binaryMonomEquiv, dehomogHom_monomial]

lemma natDegree_dehomogHom_le {R : Type*} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous d) :
    (dehomogHom R p).natDegree ≤ d := by
  rw [dehomogHom_eq_sum_binaryMonom hp]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun k _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)

lemma coeff_dehomogHom {R : Type*} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous d) (j : ℕ) :
    (dehomogHom R p).coeff j =
      if hj : j ≤ d then p.coeff (binaryMonom d ⟨j, Nat.lt_succ_of_le hj⟩).1 else 0 := by
  rw [dehomogHom_eq_sum_binaryMonom hp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ d
  · simp only [hj, ↓reduceDIte]
    let k₀ : Fin (d + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀]
    · intro k _ hk
      have hval : j ≠ k.1 := fun h => hk (Fin.ext h.symm)
      simp [hval]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k₀))
  · simp only [hj, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hval : j ≠ k.1 := by have := k.isLt; omega
    simp [hval]

lemma eq_of_isHomogeneous_of_dehomogHom_eq {R : Type*} [CommRing R] {d : ℕ}
    {p q : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d)
    (h : dehomogHom R p = dehomogHom R q) : p = q := by
  ext s
  by_cases hs : s.degree = d
  · let e : MonomIdx 1 d := ⟨s, hs⟩
    let k : Fin (d + 1) := (binaryMonomEquiv d).symm e
    have hk_eq : (binaryMonom d k).1 = s := by
      change ((binaryMonomEquiv d) k).1 = e.1
      rw [(binaryMonomEquiv d).apply_symm_apply]
    have hcj := congrArg (fun P : Polynomial R => P.coeff k.1) h
    have hk_le : k.1 ≤ d := Nat.lt_succ_iff.mp k.isLt
    rw [coeff_dehomogHom hp k.1, coeff_dehomogHom hq k.1] at hcj
    simp only [hk_le, ↓reduceDIte] at hcj
    have hfin : (⟨k.1, Nat.lt_succ_of_le hk_le⟩ : Fin (d + 1)) = k := Fin.ext rfl
    rw [hfin, hk_eq] at hcj
    exact hcj
  · have hp0 : p.coeff s = 0 := by
      by_contra hne
      exact hs ((DFunLike.congr_fun Finsupp.degree_eq_weight_one s).trans (hp hne))
    have hq0 : q.coeff s = 0 := by
      by_contra hne
      exact hs ((DFunLike.congr_fun Finsupp.degree_eq_weight_one s).trans (hq hne))
    rw [hp0, hq0]

private lemma isHomogeneous_eval_smul {R : Type*} [CommRing R] {d : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous d) (x : Fin 2 → R) (c : R) :
    MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : s 0 + s 1 = d := by
    have hsub : s.support ⊆ Finset.univ := Finset.subset_univ _
    have h1 : s.degree = ∑ i : Fin 2, s i :=
      Finset.sum_subset hsub fun i _ hi => Finsupp.notMem_support_iff.mp hi
    rw [Fin.sum_univ_two] at h1
    exact h1.symm.trans ((DFunLike.congr_fun Finsupp.degree_eq_weight_one s).trans
      (hp (MvPolynomial.mem_support_iff.mp hs)))
  have hsub : s.support ⊆ Finset.univ := Finset.subset_univ _
  simp only [MvPolynomial.eval_monomial]
  rw [Finsupp.prod_of_support_subset s hsub _ (fun i _ => by simp),
    Finsupp.prod_of_support_subset s hsub _ (fun i _ => by simp),
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  calc
    p.coeff s * (c ^ s 0 * x 0 ^ s 0 * (c ^ s 1 * x 1 ^ s 1))
      = (c ^ s 0 * c ^ s 1) * (p.coeff s * (x 0 ^ s 0 * x 1 ^ s 1)) := by ring
    _ = c ^ d * (p.coeff s * (x 0 ^ s 0 * x 1 ^ s 1)) := by rw [← pow_add, hdeg]

lemma eval_eq_pow_mul_eval_dehomogHom {F_fld : Type*} [Field F_fld] {d : ℕ}
    {p : MvPolynomial (Fin 2) F_fld} (hp : p.IsHomogeneous d)
    (v : Fin 2 → F_fld) (hv : v 1 ≠ 0) :
    MvPolynomial.eval v p = (v 1) ^ d * (dehomogHom F_fld p).eval (v 0 / v 1) := by
  rw [eval_dehomogHom]
  have hv_eq : v = (v 1) • ![v 0 / v 1, 1] := by
    ext i
    fin_cases i
    · simp [mul_div_cancel₀ _ hv]
    · simp
  conv_lhs => rw [hv_eq]
  exact isHomogeneous_eval_smul hp ![v 0 / v 1, 1] (v 1)

lemma eval_one_zero_eq_coeff_dehomogHom {R : Type*} [CommRing R] {d : ℕ} (_hd : 1 ≤ d)
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous d) :
    MvPolynomial.eval ![1, 0] p = (dehomogHom R p).coeff d := by
  rw [coeff_dehomogHom hp d]
  simp only [le_rfl, ↓reduceDIte]
  have hbm : (binaryMonom d ⟨d, Nat.lt_succ_self d⟩).1 = Finsupp.single (0 : Fin 2) d := by
    ext i; fin_cases i <;> simp [binaryMonom]
  rw [hbm]
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, Finset.sum_eq_single (Finsupp.single (0 : Fin 2) d)]
  · simp [MvPolynomial.eval_monomial]
  · intro s hs hne
    have hdeg : s 0 + s 1 = d := by
      have hsub : s.support ⊆ Finset.univ := Finset.subset_univ _
      have h1 : s.degree = ∑ i : Fin 2, s i :=
        Finset.sum_subset hsub fun i _ hi => Finsupp.notMem_support_iff.mp hi
      rw [Fin.sum_univ_two] at h1
      exact h1.symm.trans ((DFunLike.congr_fun Finsupp.degree_eq_weight_one s).trans
        (hp (MvPolynomial.mem_support_iff.mp hs)))
    have hs1_pos : 1 ≤ s 1 := by
      by_contra h0
      have hs1 : s 1 = 0 := by omega
      have hs0 : s 0 = d := by omega
      apply hne
      ext i; fin_cases i <;> simp [hs0, hs1]
    rw [MvPolynomial.eval_monomial]
    have hsub : s.support ⊆ Finset.univ := Finset.subset_univ _
    rw [Finsupp.prod_of_support_subset s hsub _ (fun i _ => by simp), Fin.prod_univ_two]
    simp [zero_pow (by omega : s 1 ≠ 0)]
  · intro hnot
    simp [MvPolynomial.notMem_support_iff.mp hnot]

lemma eval_vec_zero_one_zero {F_fld : Type*} [Field F_fld] {d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial (Fin 2) F_fld} (hp : p.IsHomogeneous d)
    (v : Fin 2 → F_fld) (hv1 : v 1 = 0) :
    MvPolynomial.eval v p = (v 0) ^ d * (dehomogHom F_fld p).coeff d := by
  have hv_eq : v = (v 0) • ![(1 : F_fld), 0] := by
    ext i; fin_cases i <;> simp [hv1]
  conv_lhs => rw [hv_eq]
  rw [← eval_one_zero_eq_coeff_dehomogHom hd hp]
  exact isHomogeneous_eval_smul hp ![(1 : F_fld), 0] (v 0)

/-- The `(d + d) × (d + d)` homogeneous Sylvester matrix of a binary degree-`d` homogeneous
endomorphism `F = (F_0, F_1)` of `ℙ^1`. -/
noncomputable def homogSylvesterMatrix {R : Type*} [CommRing R] {d : ℕ}
    (F : HomogEndo R 1 d) : Matrix (Fin (d + d)) (Fin (d + d)) R :=
  Polynomial.sylvester (dehomogHom R (F.coords 0)) (dehomogHom R (F.coords 1)) d d

/-- The degree-`(d, d)` homogeneous resultant `Res(F_0, F_1)` of a binary degree-`d` homogeneous
endomorphism `F = (F_0, F_1)` of `ℙ^1`. -/
noncomputable def homogResultant {R : Type*} [CommRing R] {d : ℕ}
    (F : HomogEndo R 1 d) : R :=
  Polynomial.resultant (dehomogHom R (F.coords 0)) (dehomogHom R (F.coords 1)) d d

lemma homogResultant_eq_det_sylvester {R : Type*} [CommRing R] {d : ℕ}
    (F : HomogEndo R 1 d) :
    homogResultant F = (homogSylvesterMatrix F).det :=
  rfl

@[simp]
lemma homogResultant_map {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) (F : HomogEndo R 1 d) :
    homogResultant (F.map φ) = φ (homogResultant F) := by
  dsimp only [homogResultant, HomogEndo.map]
  rw [← dehomogHom_map, ← dehomogHom_map, Polynomial.resultant_map_map]

lemma homogResultant_smul {R : Type*} [CommRing R] {d : ℕ}
    (c : R) (F : HomogEndo R 1 d) :
    homogResultant (F.smul c) = c ^ (2 * d) * homogResultant F := by
  dsimp only [homogResultant, HomogEndo.smul]
  rw [map_mul, map_mul, dehomogHom_C, Polynomial.resultant_C_mul_left,
    Polynomial.resultant_C_mul_right, ← mul_assoc, ← pow_add, two_mul]

/-- **Algebraic Common-Root Criterion for `homogResultant`**:
For `d ≥ 1` over any field `K`, `homogResultant F ≠ 0` if and only if the base change of `F` to
`AlgebraicClosure K` has no nonzero common homogeneous zero in `(AlgebraicClosure K)^2`. -/
theorem homogResultant_ne_zero_iff_no_common_root {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    (F : HomogEndo K 1 d) :
    homogResultant F ≠ 0 ↔
      ∀ v : Fin 2 → AlgebraicClosure K,
        (F.map (algebraMap K (AlgebraicClosure K))).eval v = 0 → v = 0 := by
  let Kbar := AlgebraicClosure K
  let Fb : HomogEndo Kbar 1 d := F.map (algebraMap K Kbar)
  have hres_iff : homogResultant F ≠ 0 ↔ homogResultant Fb ≠ 0 := by
    dsimp only [Fb]
    rw [homogResultant_map]
    exact ⟨(map_ne_zero (algebraMap K Kbar)).mpr, fun h h0 => h (by rw [h0, map_zero])⟩
  rw [hres_iff]
  let f₀ : Polynomial Kbar := dehomogHom Kbar (Fb.coords 0)
  let f₁ : Polynomial Kbar := dehomogHom Kbar (Fb.coords 1)
  have hf₀_deg : f₀.natDegree ≤ d := natDegree_dehomogHom_le (Fb.isHomog 0)
  have hf₁_deg : f₁.natDegree ≤ d := natDegree_dehomogHom_le (Fb.isHomog 1)
  have hd_ne : d ≠ 0 := by omega
  constructor
  · intro hres v hv
    by_cases hv1 : v 1 = 0
    · by_contra hv_ne
      have hv0_ne : v 0 ≠ 0 := by
        intro hv0; apply hv_ne; ext i; fin_cases i <;> simp [hv0, hv1]
      have he0 := congrFun hv 0
      have he1 := congrFun hv 1
      simp only [HomogEndo.eval, Pi.zero_apply] at he0 he1
      rw [eval_vec_zero_one_zero hd (Fb.isHomog 0) v hv1] at he0
      rw [eval_vec_zero_one_zero hd (Fb.isHomog 1) v hv1] at he1
      have hc0 : f₀.coeff d = 0 := (mul_eq_zero.mp he0).resolve_left (pow_ne_zero d hv0_ne)
      have hc1 : f₁.coeff d = 0 := (mul_eq_zero.mp he1).resolve_left (pow_ne_zero d hv0_ne)
      have hlt0 : f₀.natDegree < d := by
        by_contra hge
        have heq : f₀.natDegree = d := by omega
        by_cases hf0_z : f₀ = 0
        · rw [hf0_z, Polynomial.natDegree_zero] at heq; omega
        · exact Polynomial.leadingCoeff_ne_zero.mpr hf0_z (by rw [Polynomial.leadingCoeff, heq, hc0])
      have hlt1 : f₁.natDegree < d := by
        by_contra hge
        have heq : f₁.natDegree = d := by omega
        by_cases hf1_z : f₁ = 0
        · rw [hf1_z, Polynomial.natDegree_zero] at heq; omega
        · exact Polynomial.leadingCoeff_ne_zero.mpr hf1_z (by rw [Polynomial.leadingCoeff, heq, hc1])
      exact hres (Polynomial.resultant_eq_zero_of_lt_lt f₀ f₁ d d hlt0 hlt1)
    · obtain ⟨p, q, _, _, hpq⟩ :=
        Polynomial.exists_mul_add_mul_eq_C_resultant f₀ f₁ hf₀_deg hf₁_deg (Or.inl hd_ne)
      have he0 := congrFun hv 0
      have he1 := congrFun hv 1
      simp only [HomogEndo.eval, Pi.zero_apply] at he0 he1
      rw [eval_eq_pow_mul_eval_dehomogHom (Fb.isHomog 0) v hv1] at he0
      rw [eval_eq_pow_mul_eval_dehomogHom (Fb.isHomog 1) v hv1] at he1
      have hz0 : f₀.eval (v 0 / v 1) = 0 :=
        (mul_eq_zero.mp he0).resolve_left (pow_ne_zero d hv1)
      have hz1 : f₁.eval (v 0 / v 1) = 0 :=
        (mul_eq_zero.mp he1).resolve_left (pow_ne_zero d hv1)
      have hev := congrArg (Polynomial.eval (v 0 / v 1)) hpq
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        hz0, hz1, zero_mul, add_zero] at hev
      exact False.elim (hres hev.symm)
  · intro hno
    -- First, `(f₀.coeff d, f₁.coeff d) ≠ (0, 0)` by evaluating at `![1, 0]`
    have hlead : f₀.coeff d ≠ 0 ∨ f₁.coeff d ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hev : Fb.eval ![(1 : Kbar), 0] = 0 := by
        ext i; fin_cases i
        · change MvPolynomial.eval ![(1 : Kbar), 0] (Fb.coords 0) = 0
          rw [eval_one_zero_eq_coeff_dehomogHom hd (Fb.isHomog 0)]; exact hboth.1
        · change MvPolynomial.eval ![(1 : Kbar), 0] (Fb.coords 1) = 0
          rw [eval_one_zero_eq_coeff_dehomogHom hd (Fb.isHomog 1)]; exact hboth.2
      have h10 : (![(1 : Kbar), 0] : Fin 2 → Kbar) = 0 := hno ![(1 : Kbar), 0] hev
      exact one_ne_zero (congrFun h10 0)
    -- Second, `IsCoprime f₀ f₁` in `Kbar[X]` since any non-unit common divisor has a root in `Kbar`
    have hcop : IsCoprime f₀ f₁ := by
      refine EuclideanDomain.isCoprime_of_dvd ?_ ?_
      · rintro ⟨h0, h1⟩
        rcases hlead with hc0 | hc1
        · exact hc0 (by simp [h0])
        · exact hc1 (by simp [h1])
      · intro g hg_nu hg_ne hg0 hg1
        have hdeg_pos : 0 < g.degree :=
          Polynomial.degree_pos_of_ne_zero_of_nonunit hg_ne hg_nu
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g hdeg_pos.ne'
        rcases hg0 with ⟨a, ha⟩
        rcases hg1 with ⟨b, hb⟩
        have hzeq : g.eval z = 0 := hz
        have hz0 : f₀.eval z = 0 := by rw [ha, Polynomial.eval_mul, hzeq, zero_mul]
        have hz1 : f₁.eval z = 0 := by rw [hb, Polynomial.eval_mul, hzeq, zero_mul]
        have hev : Fb.eval ![z, 1] = 0 := by
          ext i; fin_cases i
          · change MvPolynomial.eval ![z, 1] (Fb.coords 0) = 0
            rw [← eval_dehomogHom]; exact hz0
          · change MvPolynomial.eval ![z, 1] (Fb.coords 1) = 0
            rw [← eval_dehomogHom]; exact hz1
        have hz1_vec := hno ![z, 1] hev
        exact one_ne_zero (congrFun hz1_vec 1)
    have hres_nat : Polynomial.resultant f₀ f₁ f₀.natDegree f₁.natDegree ≠ 0 :=
      Polynomial.resultant_ne_zero f₀ f₁ hcop
    change Polynomial.resultant f₀ f₁ d d ≠ 0
    rcases hlead with hc0 | hc1
    · have hdeg0 : f₀.natDegree = d :=
        le_antisymm hf₀_deg (Polynomial.le_natDegree_of_ne_zero hc0)
      have hpad :
          Polynomial.resultant f₀ f₁ f₀.natDegree (f₁.natDegree + (d - f₁.natDegree)) =
            (f₀.coeff f₀.natDegree) ^ (d - f₁.natDegree) *
              Polynomial.resultant f₀ f₁ f₀.natDegree f₁.natDegree :=
        Polynomial.resultant_add_right_deg f₀ f₁ f₀.natDegree f₁.natDegree
          (d - f₁.natDegree) le_rfl
      have hgoal_eq :
          Polynomial.resultant f₀ f₁ d d =
            Polynomial.resultant f₀ f₁ f₀.natDegree (f₁.natDegree + (d - f₁.natDegree)) := by
        congr 1
        · exact hdeg0.symm
        · exact (Nat.add_sub_of_le hf₁_deg).symm
      have hcoeff0 : f₀.coeff f₀.natDegree = f₀.coeff d := by rw [hdeg0]
      rw [hgoal_eq, hpad, hcoeff0]
      exact mul_ne_zero (pow_ne_zero _ hc0) hres_nat
    · have hdeg1 : f₁.natDegree = d :=
        le_antisymm hf₁_deg (Polynomial.le_natDegree_of_ne_zero hc1)
      have hpad :
          Polynomial.resultant f₀ f₁ (f₀.natDegree + (d - f₀.natDegree)) f₁.natDegree =
            (-1) ^ (f₁.natDegree * (d - f₀.natDegree)) *
              (f₁.coeff f₁.natDegree) ^ (d - f₀.natDegree) *
              Polynomial.resultant f₀ f₁ f₀.natDegree f₁.natDegree :=
        Polynomial.resultant_add_left_deg f₀ f₁ f₀.natDegree f₁.natDegree
          (d - f₀.natDegree) le_rfl
      have hgoal_eq :
          Polynomial.resultant f₀ f₁ d d =
            Polynomial.resultant f₀ f₁ (f₀.natDegree + (d - f₀.natDegree)) f₁.natDegree := by
        congr 1
        · exact (Nat.add_sub_of_le hf₀_deg).symm
        · exact hdeg1.symm
      have hcoeff1 : f₁.coeff f₁.natDegree = f₁.coeff d := by rw [hdeg1]
      rw [hgoal_eq, hpad, hcoeff1]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hc1)) hres_nat

lemma homogResultant_ne_zero_imp_eval_ne_zero {K E : Type*} [Field K] [Field E] [Algebra K E]
    {d : ℕ} (hd : 1 ≤ d) {F : HomogEndo K 1 d} (hF : homogResultant F ≠ 0)
    {v : Fin 2 → E} (hv : v ≠ 0) :
    (F.map (algebraMap K E)).eval v ≠ 0 := by
  intro hev0
  have hFE_res : homogResultant (F.map (algebraMap K E)) ≠ 0 := by
    rw [homogResultant_map]
    exact (map_ne_zero (algebraMap K E)).mpr hF
  let Ebar := AlgebraicClosure E
  have hev_bar :
      ((F.map (algebraMap K E)).map (algebraMap E Ebar)).eval
        (fun i => algebraMap E Ebar (v i)) = 0 := by
    rw [HomogEndo.eval_map, hev0]
    ext i; simp
  have hv_bar0 :=
    (homogResultant_ne_zero_iff_no_common_root hd (F.map (algebraMap K E))).mp hFE_res
      (fun i => algebraMap E Ebar (v i)) hev_bar
  apply hv
  ext i
  exact (algebraMap E Ebar).injective ((congrFun hv_bar0 i).trans (map_zero _).symm)

theorem homogResultant_conj_ne_zero_iff {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    (F : HomogEndo K 1 d) (A : Matrix (Fin 2) (Fin 2) K) (hA : IsUnit A.det) :
    homogResultant (F.conj A hA) ≠ 0 ↔ homogResultant F ≠ 0 := by
  rw [homogResultant_ne_zero_iff_no_common_root hd,
    homogResultant_ne_zero_iff_no_common_root hd]
  let Kbar := AlgebraicClosure K
  let Ab : Matrix (Fin 2) (Fin 2) Kbar := (algebraMap K Kbar).mapMatrix A
  have hAb : IsUnit Ab.det := by
    dsimp only [Ab]; rw [← RingHom.map_det]; exact hA.map (algebraMap K Kbar)
  have hAb_inv : IsUnit (Ab⁻¹).det := by
    have hm : (Ab⁻¹ * Ab).det = 1 := by rw [Matrix.nonsing_inv_mul _ hAb, Matrix.det_one]
    rw [Matrix.det_mul] at hm; exact IsUnit.of_mul_eq_one _ hm
  constructor
  · intro hno w hw
    have hw' :
        ((F.conj A hA).map (algebraMap K Kbar)).eval (Ab⁻¹ *ᵥ w) = 0 := by
      rw [HomogEndo.map_conj, HomogEndo.eval_conj]
      change Ab⁻¹ *ᵥ (F.map (algebraMap K Kbar)).eval (Ab *ᵥ (Ab⁻¹ *ᵥ w)) = 0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAb, Matrix.one_mulVec,
        hw, Matrix.mulVec_zero]
    have h0 := hno (Ab⁻¹ *ᵥ w) hw'
    have h1 := congrArg (Ab *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAb, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1
  · intro hno v hv
    rw [HomogEndo.map_conj, HomogEndo.eval_conj] at hv
    change Ab⁻¹ *ᵥ (F.map (algebraMap K Kbar)).eval (Ab *ᵥ v) = 0 at hv
    have h1 : (F.map (algebraMap K Kbar)).eval (Ab *ᵥ v) = 0 := by
      have hm := congrArg (Ab *ᵥ ·) hv
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAb, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hm
      exact hm
    have h2 := hno (Ab *ᵥ v) h1
    have h3 := congrArg (Ab⁻¹ *ᵥ ·) h2
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAb, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h3
    exact h3

lemma homogResultant_pglConjEquiv_ne_zero_iff {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {F₁ F₂ : HomogEndo K 1 d} (h : HomogEndo.PGLConjEquiv F₁ F₂) :
    homogResultant F₁ ≠ 0 ↔ homogResultant F₂ ≠ 0 := by
  rcases h with ⟨A, hA, u, hu⟩
  have h2 : F₂ = (F₁.conj A hA).smul u.1 := by
    apply HomogEndo.ext; intro i; exact hu i
  rw [h2, homogResultant_smul]
  have hu_pow : u.1 ^ (2 * d) ≠ 0 := pow_ne_zero _ u.ne_zero
  constructor
  · intro h1
    exact mul_ne_zero hu_pow ((homogResultant_conj_ne_zero_iff hd F₁ A hA).mpr h1)
  · intro h2_ne
    exact (homogResultant_conj_ne_zero_iff hd F₁ A hA).mp
      (fun h0 => h2_ne (by rw [h0, mul_zero]))

lemma coeffVec_ne_zero_of_homogResultant_ne_zero {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    {F : HomogEndo K 1 d} (hF : homogResultant F ≠ 0) :
    F.coeffVec ≠ 0 := by
  intro h0
  have hcoords : ∀ i : Fin 2, F.coords i = 0 := by
    intro i
    rw [← F.ofCoeffVec_coeffVec, h0]
    simp [HomogEndo.ofCoeffVec]
  have hev : (F.map (algebraMap K (AlgebraicClosure K))).eval ![(1 : AlgebraicClosure K), 0] = 0 := by
    ext i; simp [HomogEndo.eval, HomogEndo.map, hcoords i]
  have h10 := (homogResultant_ne_zero_iff_no_common_root hd F).mp hF
    ![(1 : AlgebraicClosure K), 0] hev
  exact one_ne_zero (congrFun h10 0)

/-! ## Section 2: Silverman's Minimal Dynamical Resultant -/

lemma homogSylvesterMatrix_entry_eq_zero_or_coeffVec {R : Type*} [CommRing R] {d : ℕ}
    (F : HomogEndo R 1 d) (i j : Fin (d + d)) :
    homogSylvesterMatrix F i j = 0 ∨
      ∃ p : Fin 2 × MonomIdx 1 d, homogSylvesterMatrix F i j = F.coeffVec p := by
  dsimp only [homogSylvesterMatrix, Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs with h
      · rw [coeff_dehomogHom (F.isHomog 1)]
        split_ifs with hle
        · exact Or.inr ⟨(1, binaryMonom d ⟨i.1 - j₁.1, Nat.lt_succ_of_le hle⟩), rfl⟩
        · exact Or.inl rfl
      · exact Or.inl rfl
  | right j₁ =>
      simp only [Fin.addCases_right]
      split_ifs with h
      · rw [coeff_dehomogHom (F.isHomog 0)]
        split_ifs with hle
        · exact Or.inr ⟨(0, binaryMonom d ⟨i.1 - j₁.1, Nat.lt_succ_of_le hle⟩), rfl⟩
        · exact Or.inl rfl
      · exact Or.inl rfl

lemma finitePlace_homogResultant_le_one {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (v : FinitePlace K) (F : HomogEndo K 1 d)
    (hint : ∀ p : Fin 2 × MonomIdx 1 d, v (F.coeffVec p) ≤ 1) :
    v (homogResultant F) ≤ 1 := by
  rw [homogResultant_eq_det_sylvester, Matrix.det_apply']
  have hentry : ∀ i j : Fin (d + d), v (homogSylvesterMatrix F i j) ≤ 1 := by
    intro i j
    rcases homogSylvesterMatrix_entry_eq_zero_or_coeffVec F i j with h0 | ⟨p, hp⟩
    · rw [h0, map_zero]; exact zero_le_one
    · rw [hp]; exact hint p
  have hterm : ∀ σ : Equiv.Perm (Fin (d + d)),
      v (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin (d + d), homogSylvesterMatrix F (σ i) i) ≤ 1 := by
    intro σ
    have hsign :
        v (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : Fin (d + d), homogSylvesterMatrix F (σ i) i) =
          v (∏ i : Fin (d + d), homogSylvesterMatrix F (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign]
    have hprod_le : ∀ (s : Finset (Fin (d + d))),
        v (∏ i ∈ s, homogSylvesterMatrix F (σ i) i) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hnot ih =>
          rw [Finset.prod_insert hnot, map_mul]
          calc
            v (homogSylvesterMatrix F (σ i) i) * v (∏ j ∈ s, homogSylvesterMatrix F (σ j) j)
              ≤ v (homogSylvesterMatrix F (σ i) i) * 1 :=
                mul_le_mul_of_nonneg_left ih (apply_nonneg v _)
            _ ≤ 1 := by rw [mul_one]; exact hentry (σ i) i
    exact hprod_le Finset.univ
  -- Ultrametric triangle inequality over `Finset.univ`
  have hsum_ultra : ∀ (s : Finset (Equiv.Perm (Fin (d + d)))),
      v (∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : K) *
          ∏ i : Fin (d + d), homogSylvesterMatrix F (σ i) i) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert σ s hnot ih =>
        rw [Finset.sum_insert hnot]
        exact (FinitePlace.add_le v _ _).trans (max_le (hterm σ) ih)
  exact hsum_ultra Finset.univ

lemma absoluteLogHeight_homogResultant_le {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (F : HomogEndo K 1 d) {H : ℝ} (hH : 0 ≤ H)
    (hht : ∀ p : Fin 2 × MonomIdx 1 d, absoluteLogHeight (F.coeffVec p) ≤ H) :
    absoluteLogHeight (homogResultant F) ≤
      ((2 * d).factorial : ℝ) * ((2 * d : ℕ) : ℝ) * H + Real.log ((2 * d).factorial : ℝ) := by
  rw [homogResultant_eq_det_sylvester]
  have hentry : ∀ i j : Fin (d + d),
      absoluteLogHeight (homogSylvesterMatrix F i j) ≤ H := by
    intro i j
    rcases homogSylvesterMatrix_entry_eq_zero_or_coeffVec F i j with h0 | ⟨p, hp⟩
    · rw [h0, absoluteLogHeight_zero]; exact hH
    · rw [hp]; exact hht p
  have hdet := absoluteLogHeight_det_le (homogSylvesterMatrix F) hH hentry
  have h2d : d + d = 2 * d := (two_mul d).symm
  simpa [h2d] using hdet

lemma exists_global_integral_pglModel {K : Type*} [Field K] [NumberField K] {d : ℕ} (hd : 1 ≤ d)
    (F : HomogEndo K 1 d) (hF : homogResultant F ≠ 0) :
    ∃ F_int : HomogEndo K 1 d,
      HomogEndo.PGLConjEquiv F F_int ∧
      homogResultant F_int ≠ 0 ∧
      (∀ p : Fin 2 × MonomIdx 1 d, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) := by
  have : Nonempty (Fin 2 × MonomIdx 1 d) :=
    ⟨(0, ⟨Finsupp.single 0 d, by simp [Finsupp.degree_single]⟩)⟩
  obtain ⟨lam, hlam_ne, hlam_int, _⟩ :=
    exists_integral_projective_scale_height_le F.coeffVec
  let F_int : HomogEndo K 1 d := F.smul lam
  have hconj1 : F.conj (1 : Matrix (Fin 2) (Fin 2) K) (by simp) = F := by
    apply HomogEndo.ext; intro i
    dsimp only [HomogEndo.conj]
    have hlin1 :
        (fun k : Fin 2 =>
          ∑ l : Fin 2, MvPolynomial.C ((1 : Matrix (Fin 2) (Fin 2) K) k l) * MvPolynomial.X l) =
          MvPolynomial.X := by
      ext k; simp [Matrix.one_apply]
    have hinv1 : (1 : Matrix (Fin 2) (Fin 2) K)⁻¹ = 1 := by simp
    simp_rw [hinv1, hlin1, MvPolynomial.bind₁_X_left, AlgHom.id_apply, Matrix.one_apply,
      apply_ite MvPolynomial.C, MvPolynomial.C_1, MvPolynomial.C_0, ite_mul, one_mul, zero_mul]
    simp
  have hpgl : HomogEndo.PGLConjEquiv F F_int :=
    ⟨1, by simp, Units.mk0 lam hlam_ne, fun i => by rw [hconj1]; rfl⟩
  refine ⟨F_int, hpgl, (homogResultant_pglConjEquiv_ne_zero_iff hd hpgl).mp hF, ?_⟩
  intro p v
  dsimp only [F_int]
  rw [HomogEndo.coeffVec_smul, Pi.smul_apply, smul_eq_mul]
  exact hlam_int p v

/-- Local minimal resultant valuation `ord_v(ℜ_F) ∈ ℕ` of a binary degree-`d` homogeneous
endomorphism `F` at a finite place `v` of `K`, defined as the minimum of
`(ordPlace v (homogResultant F_v)).toNat` over all `v`-integral `PGL_2(K)`-conjugate models
`F_v` of `F` with `homogResultant F_v ≠ 0` (Silverman, *The Arithmetic of Dynamical Systems*,
§4.11). -/
noncomputable def localMinResultantOrd {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (v : FinitePlace K) (F : HomogEndo K 1 d) : ℕ :=
  sInf { k : ℕ | ∃ F_v : HomogEndo K 1 d,
    HomogEndo.PGLConjEquiv F F_v ∧
    homogResultant F_v ≠ 0 ∧
    (∀ p : Fin 2 × MonomIdx 1 d, v (F_v.coeffVec p) ≤ 1) ∧
    (ordPlace v (homogResultant F_v)).toNat = k }

lemma pglConjEquiv_symm {K : Type*} [Field K] {N d : ℕ}
    {F₁ F₂ : HomogEndo K N d} (h : HomogEndo.PGLConjEquiv F₁ F₂) :
    HomogEndo.PGLConjEquiv F₂ F₁ := by
  rcases h with ⟨A, hA, u, hu⟩
  have hA_inv : IsUnit (A⁻¹).det := by
    have hm : (A⁻¹ * A).det = 1 := by rw [Matrix.nonsing_inv_mul _ hA, Matrix.det_one]
    rw [Matrix.det_mul] at hm; exact IsUnit.of_mul_eq_one _ hm
  have hF₂ : F₂ = (F₁.conj A hA).smul u.1 := by
    apply HomogEndo.ext; intro i; exact hu i
  refine ⟨A⁻¹, hA_inv, u⁻¹, fun i => ?_⟩
  have hconj1 : ∀ H : HomogEndo K N d,
      H.conj (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) (by simp) = H := by
    intro H; apply HomogEndo.ext; intro j
    dsimp only [HomogEndo.conj]
    have hlin1 :
        (fun k : Fin (N + 1) =>
          ∑ l : Fin (N + 1),
            MvPolynomial.C ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) k l) *
              MvPolynomial.X l) = MvPolynomial.X := by
      ext k; simp [Matrix.one_apply]
    have hinv1 : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K)⁻¹ = 1 := by simp
    simp_rw [hinv1, hlin1, MvPolynomial.bind₁_X_left, AlgHom.id_apply, Matrix.one_apply,
      apply_ite MvPolynomial.C, MvPolynomial.C_1, MvPolynomial.C_0, ite_mul, one_mul, zero_mul]
    simp
  have hback : F₂.conj A⁻¹ hA_inv = F₁.smul u.1 := by
    rw [hF₂, HomogEndo.smul_conj, HomogEndo.conj_conj]
    have hcongr :
        F₁.conj (A * A⁻¹) (by rw [Matrix.det_mul]; exact hA.mul hA_inv) =
          F₁.conj 1 (by simp) := by
      have hm : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hA
      exact (show ∀ (M₁ M₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) K)
        (h₁ : IsUnit M₁.det) (h₂ : IsUnit M₂.det),
        M₁ = M₂ → F₁.conj M₁ h₁ = F₁.conj M₂ h₂ from by
          rintro _ _ _ _ rfl; rfl) _ _ _ _ hm
    rw [hcongr, hconj1]
  rw [hback]
  dsimp only [HomogEndo.smul]
  rw [← mul_assoc, ← MvPolynomial.C_mul, Units.inv_mul, MvPolynomial.C_1, one_mul]

lemma pglConjEquiv_trans {K : Type*} [Field K] {N d : ℕ}
    {F₁ F₂ F₃ : HomogEndo K N d}
    (h12 : HomogEndo.PGLConjEquiv F₁ F₂) (h23 : HomogEndo.PGLConjEquiv F₂ F₃) :
    HomogEndo.PGLConjEquiv F₁ F₃ := by
  rcases h12 with ⟨A, hA, u, hu⟩
  rcases h23 with ⟨B, hB, w, hw⟩
  have hF₂ : F₂ = (F₁.conj A hA).smul u.1 := by
    apply HomogEndo.ext; intro i; exact hu i
  refine ⟨A * B, by rw [Matrix.det_mul]; exact hA.mul hB, w * u, fun i => ?_⟩
  have h1 := hw i
  rw [hF₂, HomogEndo.smul_conj, HomogEndo.conj_conj] at h1
  rw [h1]
  dsimp only [HomogEndo.smul]
  rw [← mul_assoc, ← MvPolynomial.C_mul]; rfl

lemma localMinResultantOrd_pglConjEquiv {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (v : FinitePlace K) {F₁ F₂ : HomogEndo K 1 d} (h : HomogEndo.PGLConjEquiv F₁ F₂) :
    localMinResultantOrd v F₁ = localMinResultantOrd v F₂ := by
  unfold localMinResultantOrd
  have hset :
      { k : ℕ | ∃ F_v : HomogEndo K 1 d,
        HomogEndo.PGLConjEquiv F₁ F_v ∧
        homogResultant F_v ≠ 0 ∧
        (∀ p : Fin 2 × MonomIdx 1 d, v (F_v.coeffVec p) ≤ 1) ∧
        (ordPlace v (homogResultant F_v)).toNat = k } =
      { k : ℕ | ∃ F_v : HomogEndo K 1 d,
        HomogEndo.PGLConjEquiv F₂ F_v ∧
        homogResultant F_v ≠ 0 ∧
        (∀ p : Fin 2 × MonomIdx 1 d, v (F_v.coeffVec p) ≤ 1) ∧
        (ordPlace v (homogResultant F_v)).toNat = k } := by
    ext k
    constructor
    · rintro ⟨Fv, hpgl, hres, hint, hk⟩
      exact ⟨Fv, pglConjEquiv_trans (pglConjEquiv_symm h) hpgl, hres, hint, hk⟩
    · rintro ⟨Fv, hpgl, hres, hint, hk⟩
      exact ⟨Fv, pglConjEquiv_trans h hpgl, hres, hint, hk⟩
  rw [hset]

lemma localMinResultantOrd_le_ordPlace_of_integral {K : Type*} [Field K] [NumberField K]
    {d : ℕ} (v : FinitePlace K) {F F_v : HomogEndo K 1 d}
    (hpgl : HomogEndo.PGLConjEquiv F F_v) (hres : homogResultant F_v ≠ 0)
    (hint : ∀ p : Fin 2 × MonomIdx 1 d, v (F_v.coeffVec p) ≤ 1) :
    (localMinResultantOrd v F : ℤ) ≤ ordPlace v (homogResultant F_v) := by
  have hv_res : v (homogResultant F_v) ≤ 1 := finitePlace_homogResultant_le_one v F_v hint
  have hord_nn : 0 ≤ ordPlace v (homogResultant F_v) :=
    (finitePlace_le_one_iff_ordPlace_nonneg v hres).mp hv_res
  have hle : localMinResultantOrd v F ≤ (ordPlace v (homogResultant F_v)).toNat :=
    Nat.sInf_le ⟨F_v, hpgl, hres, hint, rfl⟩
  have hcast : ((ordPlace v (homogResultant F_v)).toNat : ℤ) = ordPlace v (homogResultant F_v) :=
    Int.toNat_of_nonneg hord_nn
  exact (Int.ofNat_le.mpr hle).trans_eq hcast

/-- Finite set of places of potential bad dynamical reduction of `F / K`, i.e., places `v` where
`0 < localMinResultantOrd v F`. -/
noncomputable def dynamicalBadPlaces {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (hd : 1 ≤ d) (F : HomogEndo K 1 d) (hF : homogResultant F ≠ 0) :
    Finset (FinitePlace K) :=
  let hspec := (exists_global_integral_pglModel hd F hF).choose_spec
  (sUnitSupport (homogResultant (exists_global_integral_pglModel hd F hF).choose) hspec.2.1).filter
    (fun v => 0 < localMinResultantOrd v F)

lemma mem_dynamicalBadPlaces_iff {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (hd : 1 ≤ d) (F : HomogEndo K 1 d) (hF : homogResultant F ≠ 0) (v : FinitePlace K) :
    v ∈ dynamicalBadPlaces hd F hF ↔ 0 < localMinResultantOrd v F := by
  dsimp only [dynamicalBadPlaces]
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hpos => ⟨?_, hpos⟩⟩
  by_contra hnot
  have hspec := (exists_global_integral_pglModel hd F hF).choose_spec
  have hord0 : ordPlace v (homogResultant (exists_global_integral_pglModel hd F hF).choose) = 0 :=
    ordPlace_eq_zero_of_notMem_sUnitSupport hspec.2.1 hnot
  have hle := localMinResultantOrd_le_ordPlace_of_integral v hspec.1 hspec.2.1
    (fun p => hspec.2.2 p v)
  omega

/-- **Silverman's Logarithmic Minimal Dynamical Resultant**:
`dynamicalLogMinResultant hd F hF = (1 / [K : ℚ]) * ∑_{v ∈ dynamicalBadPlaces} ord_v(ℜ_F) * log N(v)`
(Silverman, *The Arithmetic of Dynamical Systems*, 2007, §4.11). -/
noncomputable def dynamicalLogMinResultant {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (hd : 1 ≤ d) (F : HomogEndo K 1 d) (hF : homogResultant F ≠ 0) : ℝ :=
  (∑ v ∈ dynamicalBadPlaces hd F hF,
    (localMinResultantOrd v F : ℝ) *
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) /
    (Module.finrank ℚ K : ℝ)

lemma dynamicalLogMinResultant_nonneg {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (hd : 1 ≤ d) (F : HomogEndo K 1 d) (hF : homogResultant F ≠ 0) :
    0 ≤ dynamicalLogMinResultant hd F hF := by
  unfold dynamicalLogMinResultant
  refine div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) ?_)
    (finrank_rat_cast_pos K).le
  exact Real.log_nonneg
    (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)

lemma dynamicalLogMinResultant_pglConjEquiv {K : Type*} [Field K] [NumberField K] {d : ℕ}
    (hd : 1 ≤ d) {F₁ F₂ : HomogEndo K 1 d}
    (hF₁ : homogResultant F₁ ≠ 0) (hF₂ : homogResultant F₂ ≠ 0)
    (hpgl : HomogEndo.PGLConjEquiv F₁ F₂) :
    dynamicalLogMinResultant hd F₁ hF₁ = dynamicalLogMinResultant hd F₂ hF₂ := by
  unfold dynamicalLogMinResultant
  have hbad : dynamicalBadPlaces hd F₁ hF₁ = dynamicalBadPlaces hd F₂ hF₂ := by
    ext v
    rw [mem_dynamicalBadPlaces_iff, mem_dynamicalBadPlaces_iff,
      localMinResultantOrd_pglConjEquiv v hpgl]
  have hsum :
      (∑ v ∈ dynamicalBadPlaces hd F₁ hF₁,
        (localMinResultantOrd v F₁ : ℝ) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
      ∑ v ∈ dynamicalBadPlaces hd F₂ hF₂,
        (localMinResultantOrd v F₂ : ℝ) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    rw [hbad]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [localMinResultantOrd_pglConjEquiv v hpgl]
  rw [hsum]

/-- Universal product-formula inequality bounding any weighted sum of `ordPlace v x * log N(v)` for
a nonzero `𝓞 K`-integral element `x ∈ K` by `[K : ℚ] * absoluteLogHeight x`. -/
lemma sum_ordPlace_mul_log_absNorm_le_finrank_mul_absoluteLogHeight
    {K : Type*} [Field K] [NumberField K] (T : Finset (FinitePlace K))
    {x : K} (hx : x ≠ 0) (hint : ∀ v ∈ T, v x ≤ 1) :
    (∑ v ∈ T, (ordPlace v x : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      (Module.finrank ℚ K : ℝ) * absoluteLogHeight x := by
  have hterm : ∀ v ∈ T,
      (ordPlace v x : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
        Real.posLog (v (x⁻¹)) := by
    intro v hv
    have hord_nn : 0 ≤ ordPlace v x :=
      (finitePlace_le_one_iff_ordPlace_nonneg v hx).mp (hint v hv)
    have hvinv : v (x⁻¹) = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (ordPlace v x) := by
      rw [map_inv₀, finitePlace_eq_absNorm_zpow_neg_ordPlace v hx, zpow_neg, inv_inv]
    have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hge1 : 1 ≤ v (x⁻¹) := by
      rw [hvinv]; exact one_le_zpow₀ hN_gt1.le hord_nn
    have hposLog : Real.posLog (v (x⁻¹)) = Real.log (v (x⁻¹)) := by
      simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
      exact max_eq_right (Real.log_nonneg hge1)
    rw [hposLog, hvinv, Real.log_zpow]
  calc
    (∑ v ∈ T, (ordPlace v x : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      = ∑ v ∈ T, Real.posLog (v (x⁻¹)) := Finset.sum_congr rfl hterm
    _ ≤ Height.logHeight₁ (x⁻¹) := sum_posLog_finitePlace_le_logHeight₁ T (x⁻¹)
    _ = Height.logHeight₁ x := Height.logHeight₁_inv x
    _ = (Module.finrank ℚ K : ℝ) * absoluteLogHeight x :=
        logHeight₁_eq_finrank_mul_absoluteLogHeight x

/-- For any global `𝓞 K`-integral `PGL_2(K)`-conjugate model `F_int` of `F`,
`dynamicalLogMinResultant hd F hF ≤ absoluteLogHeight (homogResultant F_int)`. -/
theorem dynamicalLogMinResultant_le_absoluteLogHeight_homogResultant
    {K : Type*} [Field K] [NumberField K] {d : ℕ} (hd : 1 ≤ d)
    {F F_int : HomogEndo K 1 d} (hF : homogResultant F ≠ 0)
    (hpgl : HomogEndo.PGLConjEquiv F F_int)
    (hint : ∀ p : Fin 2 × MonomIdx 1 d, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) :
    dynamicalLogMinResultant hd F hF ≤ absoluteLogHeight (homogResultant F_int) := by
  have hres_int : homogResultant F_int ≠ 0 :=
    (homogResultant_pglConjEquiv_ne_zero_iff hd hpgl).mp hF
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
  unfold dynamicalLogMinResultant
  rw [div_le_iff₀ hn_pos, mul_comm (absoluteLogHeight _)]
  have hsum_le :
      (∑ v ∈ dynamicalBadPlaces hd F hF,
        (localMinResultantOrd v F : ℝ) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
      ∑ v ∈ dynamicalBadPlaces hd F hF,
        (ordPlace v (homogResultant F_int) : ℝ) *
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Real.log_nonneg
        (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    have hord_le : (localMinResultantOrd v F : ℝ) ≤ (ordPlace v (homogResultant F_int) : ℝ) := by
      exact_mod_cast localMinResultantOrd_le_ordPlace_of_integral v hpgl hres_int (fun p => hint p v)
    exact mul_le_mul_of_nonneg_right hord_le hlog_nn
  exact hsum_le.trans
    (sum_ordPlace_mul_log_absNorm_le_finrank_mul_absoluteLogHeight
      (dynamicalBadPlaces hd F hF) hres_int
      (fun v _ => finitePlace_homogResultant_le_one v F_int (fun p => hint p v)))

/-! ## Section 3: Ramified Multiplicity Rigidity & Directional Jet Matrix on $\mathbb{P}^1$ -/

/-- The homogeneous linear binary form `q_1 X_0 - q_0 X_1` vanishing along `q = (q_0, q_1) ∈ ℙ^1`. -/
noncomputable def pointLinForm {R : Type*} [CommRing R] (q : Fin 2 → R) :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.C (q 1) * MvPolynomial.X 0 - MvPolynomial.C (q 0) * MvPolynomial.X 1

/-- The homogeneous degree-`d` pullback binary form `w_1 H_0(X_0, X_1) - w_0 H_1(X_0, X_1)`
measuring projective collinearity of `H(X)` with `w = (w_0, w_1) ∈ ℙ^1`. -/
noncomputable def pullbackLinForm {R : Type*} [CommRing R] {d : ℕ}
    (H : HomogEndo R 1 d) (w : Fin 2 → R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.C (w 1) * H.coords 0 - MvPolynomial.C (w 0) * H.coords 1

lemma isHomogeneous_pullbackLinForm {R : Type*} [CommRing R] {d : ℕ}
    (H : HomogEndo R 1 d) (w : Fin 2 → R) :
    (pullbackLinForm H w).IsHomogeneous d := by
  dsimp only [pullbackLinForm]
  have h0 : (MvPolynomial.C (w 1) * H.coords 0).IsHomogeneous d := by
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (w 1)).mul (H.isHomog 0)
  have h1 : (MvPolynomial.C (w 0) * H.coords 1).IsHomogeneous d := by
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (w 0)).mul (H.isHomog 1)
  exact h0.sub h1

/-- `HasLocalMultiplicityAt H q w e` asserts that the homogeneous endomorphism `H` of `ℙ^1` maps
the point `q` to `w` with local multiplicity at least `e`, i.e.,
`(q_1 X_0 - q_0 X_1)^e ∣ (w_1 H_0 - w_0 H_1)` in `R[X_0, X_1]`. -/
def HasLocalMultiplicityAt {R : Type*} [CommRing R] {d : ℕ}
    (H : HomogEndo R 1 d) (q w : Fin 2 → R) (e : ℕ) : Prop :=
  (pointLinForm q) ^ e ∣ pullbackLinForm H w

lemma pointLinForm_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : Fin 2 → R) :
    MvPolynomial.map φ (pointLinForm q) = pointLinForm (fun i => φ (q i)) := by
  simp [pointLinForm]

lemma pullbackLinForm_map {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) (H : HomogEndo R 1 d) (w : Fin 2 → R) :
    MvPolynomial.map φ (pullbackLinForm H w) =
      pullbackLinForm (H.map φ) (fun i => φ (w i)) := by
  simp [pullbackLinForm, HomogEndo.map]

lemma hasLocalMultiplicityAt_map {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) {H : HomogEndo R 1 d} {q w : Fin 2 → R} {e : ℕ}
    (h : HasLocalMultiplicityAt H q w e) :
    HasLocalMultiplicityAt (H.map φ) (fun i => φ (q i)) (fun i => φ (w i)) e := by
  rcases h with ⟨g, hg⟩
  refine ⟨MvPolynomial.map φ g, ?_⟩
  rw [← pullbackLinForm_map, hg, map_mul, map_pow, pointLinForm_map]

lemma pointLinForm_smul {R : Type*} [CommRing R] (c : R) (q : Fin 2 → R) :
    pointLinForm (c • q) = MvPolynomial.C c * pointLinForm q := by
  dsimp only [pointLinForm]
  simp only [Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul]
  ring

lemma pullbackLinForm_smul_pt {R : Type*} [CommRing R] {d : ℕ}
    (H : HomogEndo R 1 d) (c : R) (w : Fin 2 → R) :
    pullbackLinForm H (c • w) = MvPolynomial.C c * pullbackLinForm H w := by
  dsimp only [pullbackLinForm]
  simp only [Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul]
  ring

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

lemma hasLocalMultiplicityAt_congr_projEquiv {F_fld : Type*} [Field F_fld] {d : ℕ}
    {H : HomogEndo F_fld 1 d} {q₁ q₂ w₁ w₂ : Fin 2 → F_fld} {e : ℕ}
    (hq : ProjEquiv q₁ q₂) (hw : ProjEquiv w₁ w₂) :
    HasLocalMultiplicityAt H q₁ w₁ e ↔ HasLocalMultiplicityAt H q₂ w₂ e := by
  rcases hq with ⟨cq, rfl⟩
  rcases hw with ⟨cw, rfl⟩
  unfold HasLocalMultiplicityAt
  rw [pointLinForm_smul, pullbackLinForm_smul_pt, mul_pow, ← MvPolynomial.C_pow]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨MvPolynomial.C (cw.1 * (cq.1 ^ e)⁻¹) * g, ?_⟩
    rw [hg]
    have hinv : (MvPolynomial.C (cw.1 * (cq.1 ^ e)⁻¹) : MvPolynomial (Fin 2) F_fld) =
        MvPolynomial.C cw.1 * MvPolynomial.C ((cq.1 ^ e)⁻¹) := by
      rw [MvPolynomial.C_mul]
    rw [hinv]
    have hunit :
        (MvPolynomial.C (cq.1 ^ e) : MvPolynomial (Fin 2) F_fld) *
          MvPolynomial.C ((cq.1 ^ e)⁻¹) = 1 := by
      rw [← MvPolynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero e cq.ne_zero), MvPolynomial.C_1]
    calc
      MvPolynomial.C cw.1 * (pointLinForm q₁ ^ e * g)
        = (MvPolynomial.C (cq.1 ^ e) * MvPolynomial.C ((cq.1 ^ e)⁻¹)) *
            (MvPolynomial.C cw.1 * (pointLinForm q₁ ^ e * g)) := by rw [hunit, one_mul]
      _ = (MvPolynomial.C (cq.1 ^ e) * pointLinForm q₁ ^ e) *
            (MvPolynomial.C cw.1 * MvPolynomial.C ((cq.1 ^ e)⁻¹) * g) := by ring
  · rintro ⟨g, hg⟩
    refine ⟨MvPolynomial.C (cw⁻¹.1 * cq.1 ^ e) * g, ?_⟩
    have hcw :
        (MvPolynomial.C cw⁻¹.1 : MvPolynomial (Fin 2) F_fld) * MvPolynomial.C cw.1 = 1 := by
      rw [← MvPolynomial.C_mul, Units.inv_mul, MvPolynomial.C_1]
    calc
      pullbackLinForm H w₁
        = (MvPolynomial.C cw⁻¹.1 * MvPolynomial.C cw.1) * pullbackLinForm H w₁ := by
            rw [hcw, one_mul]
      _ = MvPolynomial.C cw⁻¹.1 * (MvPolynomial.C cw.1 * pullbackLinForm H w₁) := by ring
      _ = MvPolynomial.C cw⁻¹.1 *
            ((MvPolynomial.C (cq.1 ^ e) * pointLinForm q₁ ^ e) * g) := by rw [hg]
      _ = pointLinForm q₁ ^ e * (MvPolynomial.C (cw⁻¹.1 * cq.1 ^ e) * g) := by
            rw [MvPolynomial.C_mul]; ring

/-- Directional jet evaluation homomorphism `R[X_0, X_1] →+* R[X]` centered at `q`:
- for `b = 0`: `X_0 ↦ C (q 0) + X`, `X_1 ↦ C (q 1)`,
- for `b = 1`: `X_0 ↦ C (q 0)`, `X_1 ↦ C (q 1) - X`. -/
noncomputable def jetEvalHom {R : Type*} [CommRing R] (q : Fin 2 → R) (b : Fin 2) :
    MvPolynomial (Fin 2) R →+* Polynomial R :=
  if b = 0 then
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C (q 0) + Polynomial.X, Polynomial.C (q 1)]
  else
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C (q 0), Polynomial.C (q 1) - Polynomial.X]

lemma jetEvalHom_pointLinForm {R : Type*} [CommRing R] (q : Fin 2 → R) (b : Fin 2) :
    jetEvalHom q b (pointLinForm q) =
      Polynomial.C (if b = 0 then q 1 else q 0) * Polynomial.X := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases fin2_cases b with rfl | rfl
  · simp only [jetEvalHom, ↓reduceIte, pointLinForm, map_sub, map_mul,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [jetEvalHom, h10, ↓reduceIte, pointLinForm, map_sub, map_mul,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

lemma jetEvalHom_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (q : Fin 2 → R) (b : Fin 2) (g : MvPolynomial (Fin 2) R) :
    Polynomial.map φ (jetEvalHom q b g) =
      jetEvalHom (fun i => φ (q i)) b (MvPolynomial.map φ g) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  induction g using MvPolynomial.induction_on with
  | C a =>
      rcases fin2_cases b with rfl | rfl <;> simp [jetEvalHom, h10]
  | add p₁ p₂ hp₁ hp₂ =>
      simp [map_add, hp₁, hp₂]
  | mul_X p i hp =>
      rw [map_mul, Polynomial.map_mul, hp, map_mul, map_mul]
      congr 1
      rcases fin2_cases b with rfl | rfl <;>
        rcases fin2_cases i with rfl | rfl <;>
        simp [jetEvalHom, h10]

private lemma isHomogeneous_bind₁_lin2 {R : Type*} [CommRing R] {d : ℕ}
    (lin : Fin 2 → MvPolynomial (Fin 2) R) (hlin : ∀ i, (lin i).IsHomogeneous 1)
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous d) :
    (MvPolynomial.bind₁ lin p).IsHomogeneous d := by
  have hmon : ∀ (s : Fin 2 →₀ ℕ) (r : R),
      (MvPolynomial.bind₁ lin (MvPolynomial.monomial s r)).IsHomogeneous
        ((Finsupp.weight (1 : Fin 2 → ℕ)) s) := by
    intro s
    induction s using Finsupp.induction with
    | zero =>
        intro r
        have hz : MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) r = MvPolynomial.C r := rfl
        rw [hz, MvPolynomial.bind₁_C_right, map_zero]
        exact MvPolynomial.isHomogeneous_C (Fin 2) r
    | single_add a b f ha hb ih =>
        intro r
        have hsp :
            MvPolynomial.monomial (Finsupp.single a b + f) r =
              MvPolynomial.X a ^ b * MvPolynomial.monomial f r := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        have hdg :
            (Finsupp.weight (1 : Fin 2 → ℕ)) (Finsupp.single a b + f) =
              1 * b + (Finsupp.weight (1 : Fin 2 → ℕ)) f := by
          rw [map_add]; simp [Finsupp.weight_apply, Finsupp.sum_single_index]
        rw [hsp, map_mul, map_pow, MvPolynomial.bind₁_X_right, hdg]
        exact ((hlin a).pow b).mul (ih r)
  rw [MvPolynomial.as_sum p, map_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  rw [← hp (MvPolynomial.mem_support_iff.mp hs)]
  exact hmon s (p.coeff s)

/-- Exact ring-theoretic homogenization expansion of any degree-`d` homogeneous binary form `g`
along `pointLinForm q` in both coordinate directions `b = 0` and `b = 1`. -/
lemma homog_expansion_along_pointLinForm {R : Type*} [CommRing R] {d : ℕ}
    (q : Fin 2 → R) {g : MvPolynomial (Fin 2) R} (hg : g.IsHomogeneous d) :
    (MvPolynomial.C ((q 1) ^ d) * g =
      ∑ k : Fin (d + 1),
        MvPolynomial.C ((jetEvalHom q 0 g).coeff k.1) *
          (pointLinForm q) ^ k.1 * (MvPolynomial.X 1) ^ (d - k.1)) ∧
    (MvPolynomial.C ((q 0) ^ d) * g =
      ∑ k : Fin (d + 1),
        MvPolynomial.C ((jetEvalHom q 1 g).coeff k.1) *
          (pointLinForm q) ^ k.1 * (MvPolynomial.X 0) ^ (d - k.1)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h_reconstruct : ∀ {P : MvPolynomial (Fin 2) R}, P.IsHomogeneous d →
      P = ∑ k : Fin (d + 1),
        MvPolynomial.C ((dehomogHom R P).coeff k.1) *
          (MvPolynomial.X 0) ^ k.1 * (MvPolynomial.X 1) ^ (d - k.1) := by
    intro P hP
    apply eq_of_isHomogeneous_of_dehomogHom_eq hP
    · apply MvPolynomial.IsHomogeneous.sum
      intro k _
      have hk : k.1 ≤ d := Nat.lt_succ_iff.mp k.isLt
      have hX0 : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ k.1).IsHomogeneous k.1 := by
        simpa only [one_mul] using (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow k.1
      have hX1 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ (d - k.1)).IsHomogeneous (d - k.1) := by
        simpa only [one_mul] using (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow (d - k.1)
      have h1 :
          (MvPolynomial.C ((dehomogHom R P).coeff k.1) *
            (MvPolynomial.X (0 : Fin 2)) ^ k.1).IsHomogeneous k.1 := by
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin 2) ((dehomogHom R P).coeff k.1)).mul hX0
      have h2 :
          (MvPolynomial.C ((dehomogHom R P).coeff k.1) *
            (MvPolynomial.X (0 : Fin 2)) ^ k.1 *
            (MvPolynomial.X (1 : Fin 2)) ^ (d - k.1)).IsHomogeneous (k.1 + (d - k.1)) :=
        h1.mul hX1
      rwa [Nat.add_sub_of_le hk] at h2
    · conv_lhs => rw [dehomogHom_eq_sum_binaryMonom hP]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.1 ≤ d := Nat.lt_succ_iff.mp k.isLt
      have hk_fin : (⟨k.1, Nat.lt_succ_of_le hk⟩ : Fin (d + 1)) = k := Fin.ext rfl
      rw [map_mul, map_mul, map_pow, map_pow, dehomogHom_C, dehomogHom_X_zero,
        dehomogHom_X_one, one_pow, mul_one, coeff_dehomogHom hP k.1]
      simp only [hk, ↓reduceDIte, hk_fin]
  constructor
  · -- Direction `b = 0`: `P₀ := bind₁ ![C (q 0) * X 1 + X 0, C (q 1) * X 1] g`
    let f₀ : Fin 2 → MvPolynomial (Fin 2) R :=
      ![MvPolynomial.C (q 0) * MvPolynomial.X 1 + MvPolynomial.X 0,
        MvPolynomial.C (q 1) * MvPolynomial.X 1]
    have hf₀_hom : ∀ i : Fin 2, (f₀ i).IsHomogeneous 1 := by
      intro i; rcases fin2_cases i with rfl | rfl
      · dsimp only [f₀, Matrix.cons_val_zero]
        have h1 : (MvPolynomial.C (q 0) * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 := by
          simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (q 0)).mul
            (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
        exact h1.add (MvPolynomial.isHomogeneous_X R (0 : Fin 2))
      · dsimp only [f₀, Matrix.cons_val_one, Matrix.head_cons]
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (q 1)).mul
          (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
    have hdehom₀_all : ∀ p : MvPolynomial (Fin 2) R,
        dehomogHom R (MvPolynomial.bind₁ f₀ p) = jetEvalHom q 0 p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [jetEvalHom]
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
      | mul_X p i hp =>
          rw [map_mul, map_mul, map_mul, hp]
          congr 1
          rcases fin2_cases i with rfl | rfl <;> simp [f₀, jetEvalHom]
    let P₀ : MvPolynomial (Fin 2) R := MvPolynomial.bind₁ f₀ g
    have hP₀_hom : P₀.IsHomogeneous d := isHomogeneous_bind₁_lin2 f₀ hf₀_hom hg
    have hdehom₀ : dehomogHom R P₀ = jetEvalHom q 0 g := hdehom₀_all g
    have hP₀_eq := h_reconstruct hP₀_hom
    rw [hdehom₀] at hP₀_eq
    have hsub := congrArg (MvPolynomial.bind₁ ![pointLinForm q, MvPolynomial.X 1]) hP₀_eq
    have hlhs :
        MvPolynomial.bind₁ ![pointLinForm q, MvPolynomial.X 1] P₀ =
          MvPolynomial.C ((q 1) ^ d) * g := by
      dsimp only [P₀]
      rw [MvPolynomial.bind₁_bind₁]
      have hcomp :
          (fun i : Fin 2 => MvPolynomial.bind₁ ![pointLinForm q, MvPolynomial.X 1] (f₀ i)) =
            fun i : Fin 2 => MvPolynomial.C (q 1) * MvPolynomial.X i := by
        ext i; rcases fin2_cases i with rfl | rfl
        · dsimp only [f₀, pointLinForm]
          simp only [Matrix.cons_val_zero, map_add, map_mul,
            MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
            Matrix.cons_val_one]
          abel_nf
        · simp [f₀]
      rw [hcomp]
      have hmon : ∀ (s : Fin 2 →₀ ℕ) (r : R),
          MvPolynomial.bind₁ (fun i : Fin 2 => MvPolynomial.C (q 1) * MvPolynomial.X i)
              (MvPolynomial.monomial s r) =
            MvPolynomial.C ((q 1) ^ (Finsupp.weight (1 : Fin 2 → ℕ) s)) *
              MvPolynomial.monomial s r := by
        intro s
        induction s using Finsupp.induction with
        | zero =>
            intro r
            have hz : MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) r = MvPolynomial.C r := rfl
            simp [hz]
        | single_add a b f ha hb ih =>
            intro r
            have hsp :
                MvPolynomial.monomial (Finsupp.single a b + f) r =
                  MvPolynomial.X a ^ b * MvPolynomial.monomial f r := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
            have hdg :
                (Finsupp.weight (1 : Fin 2 → ℕ)) (Finsupp.single a b + f) =
                  b + (Finsupp.weight (1 : Fin 2 → ℕ)) f := by
              rw [map_add]; simp [Finsupp.weight_apply, Finsupp.sum_single_index]
            simp only [hsp, map_mul, map_pow, MvPolynomial.bind₁_X_right]
            rw [mul_pow, ih r, hdg, pow_add, map_pow]
            ring
      conv_lhs => rw [MvPolynomial.as_sum g]
      conv_rhs => rw [MvPolynomial.as_sum g]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hmon s (g.coeff s), hg (MvPolynomial.mem_support_iff.mp hs)]
    rw [hlhs, map_sum] at hsub
    exact hsub.trans (Finset.sum_congr rfl fun k _ => by simp)
  · -- Direction `b = 1`: `P₁ := bind₁ ![C (q 0) * X 1, C (q 1) * X 1 - X 0] g`
    let f₁ : Fin 2 → MvPolynomial (Fin 2) R :=
      ![MvPolynomial.C (q 0) * MvPolynomial.X 1,
        MvPolynomial.C (q 1) * MvPolynomial.X 1 - MvPolynomial.X 0]
    have hf₁_hom : ∀ i : Fin 2, (f₁ i).IsHomogeneous 1 := by
      intro i; rcases fin2_cases i with rfl | rfl
      · dsimp only [f₁, Matrix.cons_val_zero]
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (q 0)).mul
          (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
      · dsimp only [f₁, Matrix.cons_val_one, Matrix.head_cons]
        have h1 : (MvPolynomial.C (q 1) * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 := by
          simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (q 1)).mul
            (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
        exact h1.sub (MvPolynomial.isHomogeneous_X R (0 : Fin 2))
    have hdehom₁_all : ∀ p : MvPolynomial (Fin 2) R,
        dehomogHom R (MvPolynomial.bind₁ f₁ p) = jetEvalHom q 1 p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [jetEvalHom, h10]
      | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
      | mul_X p i hp =>
          rw [map_mul, map_mul, map_mul, hp]
          congr 1
          rcases fin2_cases i with rfl | rfl <;> simp [f₁, jetEvalHom, h10]
    let P₁ : MvPolynomial (Fin 2) R := MvPolynomial.bind₁ f₁ g
    have hP₁_hom : P₁.IsHomogeneous d := isHomogeneous_bind₁_lin2 f₁ hf₁_hom hg
    have hdehom₁ : dehomogHom R P₁ = jetEvalHom q 1 g := hdehom₁_all g
    have hP₁_eq := h_reconstruct hP₁_hom
    rw [hdehom₁] at hP₁_eq
    have hsub := congrArg (MvPolynomial.bind₁ ![pointLinForm q, MvPolynomial.X 0]) hP₁_eq
    have hlhs :
        MvPolynomial.bind₁ ![pointLinForm q, MvPolynomial.X 0] P₁ =
          MvPolynomial.C ((q 0) ^ d) * g := by
      dsimp only [P₁]
      rw [MvPolynomial.bind₁_bind₁]
      have hcomp :
          (fun i : Fin 2 => MvPolynomial.bind₁ ![pointLinForm q, MvPolynomial.X 0] (f₁ i)) =
            fun i : Fin 2 => MvPolynomial.C (q 0) * MvPolynomial.X i := by
        ext i; rcases fin2_cases i with rfl | rfl
        · simp [f₁]
        · dsimp only [f₁, pointLinForm]
          simp only [Matrix.cons_val_one, map_sub, map_mul,
            MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
            Matrix.cons_val_zero]
          abel_nf
      rw [hcomp]
      have hmon : ∀ (s : Fin 2 →₀ ℕ) (r : R),
          MvPolynomial.bind₁ (fun i : Fin 2 => MvPolynomial.C (q 0) * MvPolynomial.X i)
              (MvPolynomial.monomial s r) =
            MvPolynomial.C ((q 0) ^ (Finsupp.weight (1 : Fin 2 → ℕ) s)) *
              MvPolynomial.monomial s r := by
        intro s
        induction s using Finsupp.induction with
        | zero =>
            intro r
            have hz : MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) r = MvPolynomial.C r := rfl
            simp [hz]
        | single_add a b f ha hb ih =>
            intro r
            have hsp :
                MvPolynomial.monomial (Finsupp.single a b + f) r =
                  MvPolynomial.X a ^ b * MvPolynomial.monomial f r := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
            have hdg :
                (Finsupp.weight (1 : Fin 2 → ℕ)) (Finsupp.single a b + f) =
                  b + (Finsupp.weight (1 : Fin 2 → ℕ)) f := by
              rw [map_add]; simp [Finsupp.weight_apply, Finsupp.sum_single_index]
            simp only [hsp, map_mul, map_pow, MvPolynomial.bind₁_X_right]
            rw [mul_pow, ih r, hdg, pow_add, map_pow]
            ring
      conv_lhs => rw [MvPolynomial.as_sum g]
      conv_rhs => rw [MvPolynomial.as_sum g]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hmon s (g.coeff s), hg (MvPolynomial.mem_support_iff.mp hs)]
    rw [hlhs, map_sum] at hsub
    exact hsub.trans (Finset.sum_congr rfl fun k _ => by simp)

/-- **Exact Linear Characterization of Local Ramification Multiplicity**:
For any nonzero point `q ≠ 0` over a field `F_fld` and any degree-`d` homogeneous binary form `g`,
`(pointLinForm q)^e ∣ g` if and only if `(jetEvalHom q b g).coeff j = 0` for all `b : Fin 2` and
all `j < min e (d + 1)`. -/
theorem pointLinForm_pow_dvd_iff_jetEvalHom_coeff_eq_zero {F_fld : Type*} [Field F_fld] {d : ℕ}
    {q : Fin 2 → F_fld} (hq : q ≠ 0) {g : MvPolynomial (Fin 2) F_fld} (hg : g.IsHomogeneous d)
    (e : ℕ) :
    (pointLinForm q) ^ e ∣ g ↔
      ∀ (b : Fin 2) (j : ℕ), j < min e (d + 1) → (jetEvalHom q b g).coeff j = 0 := by
  constructor
  · rintro ⟨h, rfl⟩ b j hj
    have hj_lt_e : j < e := lt_of_lt_of_le hj (Nat.min_le_left e (d + 1))
    rw [map_mul, map_pow, jetEvalHom_pointLinForm, mul_pow, ← Polynomial.C_pow]
    have hassoc :
        Polynomial.C ((if b = 0 then q 1 else q 0) ^ e) * Polynomial.X ^ e * jetEvalHom q b h =
          Polynomial.X ^ e * (Polynomial.C ((if b = 0 then q 1 else q 0) ^ e) * jetEvalHom q b h) := by
      ring
    have hnot_le : ¬ e ≤ j := by omega
    rw [hassoc, mul_comm (Polynomial.X ^ e), Polynomial.coeff_mul_X_pow']
    simp [hnot_le]
  · intro hvan
    obtain ⟨hexp₀, hexp₁⟩ := homog_expansion_along_pointLinForm q hg
    have hq_nz : q 1 ≠ 0 ∨ q 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hq; ext i; fin_cases i <;> simp [hall.1, hall.2]
    rcases hq_nz with hq1 | hq0
    · -- Use direction `b = 0` (`q 1 ≠ 0`)
      have hdvd_sum :
          (pointLinForm q) ^ e ∣
            ∑ k : Fin (d + 1),
              MvPolynomial.C ((jetEvalHom q 0 g).coeff k.1) *
                (pointLinForm q) ^ k.1 * (MvPolynomial.X 1) ^ (d - k.1) := by
        refine Finset.dvd_sum fun k _ => ?_
        by_cases hk : k.1 < e
        · have hk_min : k.1 < min e (d + 1) := lt_min hk k.isLt
          rw [hvan 0 k.1 hk_min, MvPolynomial.C_0, zero_mul, zero_mul]
          exact dvd_zero _
        · have hge : e ≤ k.1 := le_of_not_gt hk
          refine ⟨MvPolynomial.C ((jetEvalHom q 0 g).coeff k.1) *
            (pointLinForm q) ^ (k.1 - e) * (MvPolynomial.X 1) ^ (d - k.1), ?_⟩
          have hpow : (pointLinForm q) ^ k.1 = (pointLinForm q) ^ e * (pointLinForm q) ^ (k.1 - e) := by
            rw [← pow_add, Nat.add_sub_of_le hge]
          rw [hpow]; ring
      rcases hdvd_sum with ⟨P, hP⟩
      rw [← hexp₀] at hP
      refine ⟨MvPolynomial.C (((q 1) ^ d)⁻¹) * P, ?_⟩
      have hinv :
          (MvPolynomial.C (((q 1) ^ d)⁻¹) : MvPolynomial (Fin 2) F_fld) *
            MvPolynomial.C ((q 1) ^ d) = 1 := by
        rw [← MvPolynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero d hq1), MvPolynomial.C_1]
      calc
        g = (MvPolynomial.C (((q 1) ^ d)⁻¹) * MvPolynomial.C ((q 1) ^ d)) * g := by
              rw [hinv, one_mul]
        _ = MvPolynomial.C (((q 1) ^ d)⁻¹) * (MvPolynomial.C ((q 1) ^ d) * g) := by ring
        _ = MvPolynomial.C (((q 1) ^ d)⁻¹) * ((pointLinForm q) ^ e * P) := by rw [hP]
        _ = (pointLinForm q) ^ e * (MvPolynomial.C (((q 1) ^ d)⁻¹) * P) := by ring
    · -- Use direction `b = 1` (`q 0 ≠ 0`)
      have hdvd_sum :
          (pointLinForm q) ^ e ∣
            ∑ k : Fin (d + 1),
              MvPolynomial.C ((jetEvalHom q 1 g).coeff k.1) *
                (pointLinForm q) ^ k.1 * (MvPolynomial.X 0) ^ (d - k.1) := by
        refine Finset.dvd_sum fun k _ => ?_
        by_cases hk : k.1 < e
        · have hk_min : k.1 < min e (d + 1) := lt_min hk k.isLt
          rw [hvan 1 k.1 hk_min, MvPolynomial.C_0, zero_mul, zero_mul]
          exact dvd_zero _
        · have hge : e ≤ k.1 := le_of_not_gt hk
          refine ⟨MvPolynomial.C ((jetEvalHom q 1 g).coeff k.1) *
            (pointLinForm q) ^ (k.1 - e) * (MvPolynomial.X 0) ^ (d - k.1), ?_⟩
          have hpow : (pointLinForm q) ^ k.1 = (pointLinForm q) ^ e * (pointLinForm q) ^ (k.1 - e) := by
            rw [← pow_add, Nat.add_sub_of_le hge]
          rw [hpow]; ring
      rcases hdvd_sum with ⟨P, hP⟩
      rw [← hexp₁] at hP
      refine ⟨MvPolynomial.C (((q 0) ^ d)⁻¹) * P, ?_⟩
      have hinv :
          (MvPolynomial.C (((q 0) ^ d)⁻¹) : MvPolynomial (Fin 2) F_fld) *
            MvPolynomial.C ((q 0) ^ d) = 1 := by
        rw [← MvPolynomial.C_mul, inv_mul_cancel₀ (pow_ne_zero d hq0), MvPolynomial.C_1]
      calc
        g = (MvPolynomial.C (((q 0) ^ d)⁻¹) * MvPolynomial.C ((q 0) ^ d)) * g := by
              rw [hinv, one_mul]
        _ = MvPolynomial.C (((q 0) ^ d)⁻¹) * (MvPolynomial.C ((q 0) ^ d) * g) := by ring
        _ = MvPolynomial.C (((q 0) ^ d)⁻¹) * ((pointLinForm q) ^ e * P) := by rw [hP]
        _ = (pointLinForm q) ^ e * (MvPolynomial.C (((q 0) ^ d)⁻¹) * P) := by ring

/-- Equivalence between `ProjEquiv (H.eval q) w` and `HasLocalMultiplicityAt H q w 1` whenever
`q ≠ 0`, `w ≠ 0`, and `H.eval q ≠ 0`. -/
lemma projEquiv_eval_iff_hasLocalMultiplicityAt_one {F_fld : Type*} [Field F_fld] {d : ℕ}
    (H : HomogEndo F_fld 1 d) {q w : Fin 2 → F_fld}
    (hq : q ≠ 0) (hw : w ≠ 0) (hHev : H.eval q ≠ 0) :
    ProjEquiv (H.eval q) w ↔ HasLocalMultiplicityAt H q w 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hev_jet : ∀ b : Fin 2,
      (jetEvalHom q b (pullbackLinForm H w)).coeff 0 =
        w 1 * H.eval q 0 - w 0 * H.eval q 1 := by
    intro b
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hcomp : ∀ p : MvPolynomial (Fin 2) F_fld,
        (jetEvalHom q b p).eval 0 = MvPolynomial.eval q p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
          rcases fin2_cases b with rfl | rfl <;> simp [jetEvalHom, h10]
      | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
      | mul_X p i hp =>
          rw [map_mul, Polynomial.eval_mul, hp, map_mul]
          congr 1
          rcases fin2_cases b with rfl | rfl <;>
            rcases fin2_cases i with rfl | rfl <;>
            simp [jetEvalHom, h10]
    rw [hcomp]
    simp [pullbackLinForm, HomogEndo.eval]
  rw [HasLocalMultiplicityAt,
    pointLinForm_pow_dvd_iff_jetEvalHom_coeff_eq_zero hq (isHomogeneous_pullbackLinForm H w) 1]
  have hmin : min 1 (d + 1) = 1 := Nat.min_eq_left (by omega)
  rw [hmin]
  constructor
  · rintro ⟨c, hc⟩ b j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [hev_jet b, hc]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro hvan
    have h0 := hvan 0 0 Nat.zero_lt_one
    rw [hev_jet 0] at h0
    have hHev_nz : H.eval q 0 ≠ 0 ∨ H.eval q 1 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hHev; ext i; rcases fin2_cases i with rfl | rfl <;> simp [hall.1, hall.2]
    rcases hHev_nz with he0 | he1
    · have hc_ne : w 0 / H.eval q 0 ≠ 0 := by
        intro hc0
        have hw0 : w 0 = 0 := (div_eq_zero_iff.mp hc0).resolve_right he0
        have hw1 : w 1 = 0 := by
          rw [hw0, zero_mul, sub_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_right he0
        apply hw; ext i; rcases fin2_cases i with rfl | rfl <;> simp [hw0, hw1]
      refine ⟨Units.mk0 (w 0 / H.eval q 0) hc_ne, ?_⟩
      ext i; rcases fin2_cases i with rfl | rfl
      · simp [div_mul_cancel₀ _ he0]
      · simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0]
        rw [div_mul_eq_mul_div, eq_div_iff he0]
        linear_combination h0
    · have hc_ne : w 1 / H.eval q 1 ≠ 0 := by
        intro hc0
        have hw1 : w 1 = 0 := (div_eq_zero_iff.mp hc0).resolve_right he1
        have hw0 : w 0 = 0 := by
          rw [hw1, zero_mul, zero_sub, neg_eq_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_right he1
        apply hw; ext i; rcases fin2_cases i with rfl | rfl <;> simp [hw0, hw1]
      refine ⟨Units.mk0 (w 1 / H.eval q 1) hc_ne, ?_⟩
      ext i; rcases fin2_cases i with rfl | rfl
      · simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0]
        rw [div_mul_eq_mul_div, eq_div_iff he1]
        linear_combination -h0
      · simp [div_mul_cancel₀ _ he1]

/-- $\mathrm{GL}_2$-conjugation invariance of `HasLocalMultiplicityAt`. -/
lemma hasLocalMultiplicityAt_conj_iff {F_fld : Type*} [Field F_fld] {d : ℕ}
    (H : HomogEndo F_fld 1 d) (A : Matrix (Fin 2) (Fin 2) F_fld) (hA : IsUnit A.det)
    (q w : Fin 2 → F_fld) (e : ℕ) :
    HasLocalMultiplicityAt (H.conj A hA) q w e ↔
      HasLocalMultiplicityAt H (A *ᵥ q) (A *ᵥ w) e := by
  let linA : Fin 2 → MvPolynomial (Fin 2) F_fld :=
    fun k => ∑ l : Fin 2, MvPolynomial.C (A k l) * MvPolynomial.X l
  let linAinv : Fin 2 → MvPolynomial (Fin 2) F_fld :=
    fun k => ∑ l : Fin 2, MvPolynomial.C (A⁻¹ k l) * MvPolynomial.X l
  have hcomp_inv : ∀ p : MvPolynomial (Fin 2) F_fld,
      MvPolynomial.bind₁ linAinv (MvPolynomial.bind₁ linA p) = p := by
    intro p
    rw [MvPolynomial.bind₁_bind₁]
    have hX : (fun k : Fin 2 => MvPolynomial.bind₁ linAinv (linA k)) = MvPolynomial.X := by
      ext k
      dsimp only [linA, linAinv]
      simp only [map_sum, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right,
        Finset.mul_sum]
      simp only [← mul_assoc, ← MvPolynomial.C_mul]
      rw [Finset.sum_comm]
      have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
      have hsum_l : ∀ m : Fin 2,
          (∑ l : Fin 2, MvPolynomial.C (A k l * A⁻¹ l m) * MvPolynomial.X m) =
            MvPolynomial.C ((A * A⁻¹) k m) * MvPolynomial.X m := by
        intro m
        rw [← Finset.sum_mul, Matrix.mul_apply, map_sum]
      simp_rw [hsum_l, hmul, Matrix.one_apply, apply_ite MvPolynomial.C,
        MvPolynomial.C_1, MvPolynomial.C_0, ite_mul, one_mul, zero_mul]
      simp
    rw [hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  have hpt :
      MvPolynomial.bind₁ linA (pointLinForm (A *ᵥ q)) =
        MvPolynomial.C A.det * pointLinForm q := by
    dsimp only [pointLinForm, linA]
    simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      map_sub, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
    simp only [Matrix.det_fin_two, MvPolynomial.C_add, MvPolynomial.C_sub, MvPolynomial.C_mul]
    ring
  have hpb :
      MvPolynomial.C A.det * pullbackLinForm (H.conj A hA) w =
        MvPolynomial.bind₁ linA (pullbackLinForm H (A *ᵥ w)) := by
    have hAinv_eq : A⁻¹ = (A.det)⁻¹ • A.adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have ha00 : A⁻¹ 0 0 = (A.det)⁻¹ * A 1 1 := by
      rw [hAinv_eq, Matrix.adjugate_fin_two]; simp
    have ha01 : A⁻¹ 0 1 = (A.det)⁻¹ * (-A 0 1) := by
      rw [hAinv_eq, Matrix.adjugate_fin_two]; simp
    have ha10 : A⁻¹ 1 0 = (A.det)⁻¹ * (-A 1 0) := by
      rw [hAinv_eq, Matrix.adjugate_fin_two]; simp
    have ha11 : A⁻¹ 1 1 = (A.det)⁻¹ * A 0 0 := by
      rw [hAinv_eq, Matrix.adjugate_fin_two]; simp
    have hc0 :
        (H.conj A hA).coords 0 =
          MvPolynomial.C (A⁻¹ 0 0) * MvPolynomial.bind₁ linA (H.coords 0) +
            MvPolynomial.C (A⁻¹ 0 1) * MvPolynomial.bind₁ linA (H.coords 1) :=
      Fin.sum_univ_two fun j : Fin 2 =>
        MvPolynomial.C (A⁻¹ 0 j) * MvPolynomial.bind₁ linA (H.coords j)
    have hc1 :
        (H.conj A hA).coords 1 =
          MvPolynomial.C (A⁻¹ 1 0) * MvPolynomial.bind₁ linA (H.coords 0) +
            MvPolynomial.C (A⁻¹ 1 1) * MvPolynomial.bind₁ linA (H.coords 1) :=
      Fin.sum_univ_two fun j : Fin 2 =>
        MvPolynomial.C (A⁻¹ 1 j) * MvPolynomial.bind₁ linA (H.coords j)
    have haw0 : (A *ᵥ w) 0 = A 0 0 * w 0 + A 0 1 * w 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have haw1 : (A *ᵥ w) 1 = A 1 0 * w 0 + A 1 1 * w 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hrhs_pb :
        MvPolynomial.bind₁ linA (pullbackLinForm H (A *ᵥ w)) =
          MvPolynomial.C ((A *ᵥ w) 1) * MvPolynomial.bind₁ linA (H.coords 0) -
            MvPolynomial.C ((A *ᵥ w) 0) * MvPolynomial.bind₁ linA (H.coords 1) := by
      dsimp only [pullbackLinForm]
      simp only [map_sub, map_mul, MvPolynomial.bind₁_C_right]
    rw [hrhs_pb, haw0, haw1]
    dsimp only [pullbackLinForm]
    rw [hc0, hc1, ha00, ha01, ha10, ha11]
    simp only [MvPolynomial.C_add, MvPolynomial.C_mul, MvPolynomial.C_neg]
    have hdet_inv :
        (MvPolynomial.C A.det : MvPolynomial (Fin 2) F_fld) * MvPolynomial.C (A.det)⁻¹ = 1 := by
      rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hA.ne_zero, MvPolynomial.C_1]
    calc
      MvPolynomial.C A.det * _
        = (MvPolynomial.C A.det * MvPolynomial.C (A.det)⁻¹) *
            (MvPolynomial.C (w 1) *
                (MvPolynomial.C (A 1 1) * (MvPolynomial.bind₁ linA) (H.coords 0) -
                  MvPolynomial.C (A 0 1) * (MvPolynomial.bind₁ linA) (H.coords 1)) -
              MvPolynomial.C (w 0) *
                (-MvPolynomial.C (A 1 0) * (MvPolynomial.bind₁ linA) (H.coords 0) +
                  MvPolynomial.C (A 0 0) * (MvPolynomial.bind₁ linA) (H.coords 1))) := by ring
      _ = _ := by rw [hdet_inv, one_mul]; ring
  have hdet_ne : A.det ≠ 0 := hA.ne_zero
  unfold HasLocalMultiplicityAt
  constructor
  · rintro ⟨g, hg⟩
    have h1 :
        MvPolynomial.bind₁ linA (pullbackLinForm H (A *ᵥ w)) =
          (MvPolynomial.bind₁ linA (pointLinForm (A *ᵥ q))) ^ e *
            (MvPolynomial.C (A.det * (A.det ^ e)⁻¹) * g) := by
      rw [← hpb, hg, hpt, mul_pow, ← MvPolynomial.C_pow, MvPolynomial.C_mul]
      have hpow_inv :
          (MvPolynomial.C (A.det ^ e) : MvPolynomial (Fin 2) F_fld) *
            MvPolynomial.C ((A.det ^ e)⁻¹) = 1 := by
        rw [← MvPolynomial.C_mul, mul_inv_cancel₀ (pow_ne_zero e hdet_ne), MvPolynomial.C_1]
      calc
        MvPolynomial.C A.det * (pointLinForm q ^ e * g)
          = (MvPolynomial.C (A.det ^ e) * MvPolynomial.C ((A.det ^ e)⁻¹)) *
              (MvPolynomial.C A.det * (pointLinForm q ^ e * g)) := by rw [hpow_inv, one_mul]
        _ = (MvPolynomial.C (A.det ^ e) * pointLinForm q ^ e) *
              (MvPolynomial.C A.det * MvPolynomial.C ((A.det ^ e)⁻¹) * g) := by ring
    refine ⟨MvPolynomial.bind₁ linAinv (MvPolynomial.C (A.det * (A.det ^ e)⁻¹) * g), ?_⟩
    have h2 := congrArg (MvPolynomial.bind₁ linAinv) h1
    rw [hcomp_inv, map_mul, map_pow, hcomp_inv] at h2
    exact h2
  · rintro ⟨g, hg⟩
    have h1 := congrArg (MvPolynomial.bind₁ linA) hg
    rw [← hpb, map_mul, map_pow, hpt, mul_pow, ← MvPolynomial.C_pow] at h1
    refine ⟨MvPolynomial.C ((A.det)⁻¹ * A.det ^ e) * MvPolynomial.bind₁ linA g, ?_⟩
    have hdet_c :
        (MvPolynomial.C (A.det)⁻¹ : MvPolynomial (Fin 2) F_fld) * MvPolynomial.C A.det = 1 := by
      rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hdet_ne, MvPolynomial.C_1]
    calc
      pullbackLinForm (H.conj A hA) w
        = (MvPolynomial.C (A.det)⁻¹ * MvPolynomial.C A.det) * pullbackLinForm (H.conj A hA) w := by
            rw [hdet_c, one_mul]
      _ = MvPolynomial.C (A.det)⁻¹ * (MvPolynomial.C A.det * pullbackLinForm (H.conj A hA) w) := by
            ring
      _ = MvPolynomial.C (A.det)⁻¹ *
            ((MvPolynomial.C (A.det ^ e) * pointLinForm q ^ e) * MvPolynomial.bind₁ linA g) := by
            rw [h1]
      _ = pointLinForm q ^ e *
            (MvPolynomial.C ((A.det)⁻¹ * A.det ^ e) * MvPolynomial.bind₁ linA g) := by
            rw [MvPolynomial.C_mul]; ring

/-- **Explicit Directional Jet Matrix on $\mathbb{P}^1$**:
Rows are indexed by `(a, b, j) : Fin m × Fin 2 × Fin (d + 1)`, and columns by
`(i, e) : Fin 2 × MonomIdx 1 d`. For `j.1 < mult a`, row `(a, b, j)` computes the `j`-th Taylor
coefficient of `jetEvalHom (P (src a)) b (pullbackLinForm H (P (tgt a)))`; for `j.1 ≥ mult a`, the
row is zero. -/
noncomputable def ramifiedJetMatrix {R : Type*} [CommRing R] {d n m : ℕ}
    (P : Fin n → Fin 2 → R) (src : Fin m ↪ Fin n) (tgt : Fin m → Fin n) (mult : Fin m → ℕ) :
    Matrix (Fin m × Fin 2 × Fin (d + 1)) (Fin 2 × MonomIdx 1 d) R :=
  Matrix.of fun ⟨a, b, j⟩ ⟨i, e⟩ =>
    if j.1 < mult a then
      (if i = 0 then P (tgt a) 1 else -P (tgt a) 0) *
        (jetEvalHom (P (src a)) b (MvPolynomial.monomial e.1 (1 : R))).coeff j.1
    else 0

lemma ramifiedJetMatrix_mulVec_coeffVec_apply {R : Type*} [CommRing R] {d n m : ℕ}
    (P : Fin n → Fin 2 → R) (src : Fin m ↪ Fin n) (tgt : Fin m → Fin n) (mult : Fin m → ℕ)
    (H : HomogEndo R 1 d) (a : Fin m) (b : Fin 2) (j : Fin (d + 1)) :
    (ramifiedJetMatrix P src tgt mult *ᵥ H.coeffVec) (a, b, j) =
      if j.1 < mult a then
        (jetEvalHom (P (src a)) b (pullbackLinForm H (P (tgt a)))).coeff j.1
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, ramifiedJetMatrix, Matrix.of_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  by_cases hj : j.1 < mult a
  · simp only [hj, ↓reduceIte]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [↓reduceIte, h10]
    have hexp : ∀ i : Fin 2,
        (jetEvalHom (P (src a)) b (H.coords i)).coeff j.1 =
          ∑ e : MonomIdx 1 d,
            H.coeffVec (i, e) *
              (jetEvalHom (P (src a)) b (MvPolynomial.monomial e.1 (1 : R))).coeff j.1 := by
      intro i
      conv_lhs => rw [H.coords_eq_sum_coeffVec i]
      rw [map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hm : MvPolynomial.monomial e.1 (H.coeffVec (i, e)) =
          MvPolynomial.C (H.coeffVec (i, e)) * MvPolynomial.monomial e.1 (1 : R) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      have hC_jet :
          jetEvalHom (P (src a)) b (MvPolynomial.C (H.coeffVec (i, e))) =
            Polynomial.C (H.coeffVec (i, e)) := by
        rcases fin2_cases b with rfl | rfl <;> simp [jetEvalHom, h10]
      rw [hm, map_mul, hC_jet, Polynomial.coeff_C_mul]
    dsimp only [pullbackLinForm]
    have hC_w1 :
        jetEvalHom (P (src a)) b (MvPolynomial.C (P (tgt a) 1)) =
          Polynomial.C (P (tgt a) 1) := by
      rcases fin2_cases b with rfl | rfl <;> simp [jetEvalHom, h10]
    have hC_w0 :
        jetEvalHom (P (src a)) b (MvPolynomial.C (P (tgt a) 0)) =
          Polynomial.C (P (tgt a) 0) := by
      rcases fin2_cases b with rfl | rfl <;> simp [jetEvalHom, h10]
    rw [map_sub, map_mul, map_mul, hC_w1, hC_w0, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hexp 0, hexp 1,
      Finset.mul_sum, Finset.mul_sum]
    have h0 :
        (∑ x : MonomIdx 1 d,
          P (tgt a) 1 *
            (jetEvalHom (P (src a)) b ((MvPolynomial.monomial x.1) 1)).coeff j.1 *
            H.coeffVec (0, x)) =
        ∑ x : MonomIdx 1 d,
          P (tgt a) 1 *
            (H.coeffVec (0, x) *
              (jetEvalHom (P (src a)) b ((MvPolynomial.monomial x.1) 1)).coeff j.1) :=
      Finset.sum_congr rfl fun x _ => by ring
    have h1 :
        (∑ x : MonomIdx 1 d,
          -P (tgt a) 0 *
            (jetEvalHom (P (src a)) b ((MvPolynomial.monomial x.1) 1)).coeff j.1 *
            H.coeffVec (1, x)) =
        -(∑ x : MonomIdx 1 d,
          P (tgt a) 0 *
            (H.coeffVec (1, x) *
              (jetEvalHom (P (src a)) b ((MvPolynomial.monomial x.1) 1)).coeff j.1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h0, h1, sub_eq_add_neg]
  · simp [hj]

/-- Over a field `F_fld`, `ramifiedJetMatrix P src tgt mult *ᵥ w = 0` if and only if
`HomogEndo.ofCoeffVec w` has local multiplicity at least `mult a` from `P (src a)` to `P (tgt a)`
for every `a : Fin m` (assuming `P (src a) ≠ 0`). -/
lemma ramifiedJetMatrix_mulVec_eq_zero_iff {F_fld : Type*} [Field F_fld] {d n m : ℕ}
    (P : Fin n → Fin 2 → F_fld) (src : Fin m ↪ Fin n) (tgt : Fin m → Fin n) (mult : Fin m → ℕ)
    (hP_src : ∀ a : Fin m, P (src a) ≠ 0) (w : Fin 2 × MonomIdx 1 d → F_fld) :
    ramifiedJetMatrix P src tgt mult *ᵥ w = 0 ↔
      ∀ a : Fin m,
        HasLocalMultiplicityAt (HomogEndo.ofCoeffVec w) (P (src a)) (P (tgt a)) (mult a) := by
  let H : HomogEndo F_fld 1 d := HomogEndo.ofCoeffVec w
  have hw_eq : w = H.coeffVec := (HomogEndo.coeffVec_ofCoeffVec w).symm
  conv_lhs => rw [hw_eq]
  constructor
  · intro h0 a
    rw [HasLocalMultiplicityAt,
      pointLinForm_pow_dvd_iff_jetEvalHom_coeff_eq_zero (hP_src a)
        (isHomogeneous_pullbackLinForm H (P (tgt a))) (mult a)]
    intro b j hj
    have hj_d : j < d + 1 := lt_of_lt_of_le hj (Nat.min_le_right _ _)
    have hj_m : j < mult a := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have hrow := congrFun h0 (a, b, ⟨j, hj_d⟩)
    rw [ramifiedJetMatrix_mulVec_coeffVec_apply, Pi.zero_apply] at hrow
    simpa [hj_m] using hrow
  · intro hall
    ext ⟨a, b, j⟩
    rw [ramifiedJetMatrix_mulVec_coeffVec_apply, Pi.zero_apply]
    split_ifs with hj
    · have hvan :=
        (pointLinForm_pow_dvd_iff_jetEvalHom_coeff_eq_zero (hP_src a)
          (isHomogeneous_pullbackLinForm H (P (tgt a))) (mult a)).mp (hall a)
      exact hvan b j.1 (lt_min hj j.isLt)
    · rfl

private lemma coeff_C_add_X_pow {R : Type*} [CommRing R] (c : R) (k j : ℕ) :
    ((Polynomial.C c + Polynomial.X) ^ k).coeff j =
      if j ≤ k then (k.choose j : R) * c ^ (k - j) else 0 := by
  rw [add_comm (Polynomial.C c), add_pow, Polynomial.finsetSum_coeff]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc,
        ← Polynomial.C_mul, mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_self, mul_one, mul_comm]
    · intro m _ hm
      have hjm : j ≠ m := Ne.symm hm
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc,
        ← Polynomial.C_mul, mul_comm (Polynomial.X ^ m), Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      simp [hjm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · refine Finset.sum_eq_zero fun m hm => ?_
    have hne : j ≠ m := by
      have hm_lt : m < k + 1 := Finset.mem_range.mp hm
      omega
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc,
      ← Polynomial.C_mul, mul_comm (Polynomial.X ^ m), Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    simp [hne]

private lemma coeff_C_sub_X_pow {R : Type*} [CommRing R] (c : R) (k j : ℕ) :
    ((Polynomial.C c - Polynomial.X) ^ k).coeff j =
      if j ≤ k then (-1 : R) ^ j * (k.choose j : R) * c ^ (k - j) else 0 := by
  have hsub : Polynomial.C c - Polynomial.X = Polynomial.C (-1 : R) * Polynomial.X + Polynomial.C c := by
    simp; ring
  rw [hsub, add_pow, Polynomial.finsetSum_coeff]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
        mul_comm (Polynomial.C ((-1 : R) ^ j)), mul_assoc, mul_assoc,
        ← Polynomial.C_mul, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ j),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      ring
    · intro m _ hm
      have hjm : j ≠ m := Ne.symm hm
      rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
        mul_comm (Polynomial.C ((-1 : R) ^ m)), mul_assoc, mul_assoc,
        ← Polynomial.C_mul, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ m),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [hjm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  · refine Finset.sum_eq_zero fun m hm => ?_
    have hne : j ≠ m := by
      have hm_lt : m < k + 1 := Finset.mem_range.mp hm
      omega
    rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
      mul_comm (Polynomial.C ((-1 : R) ^ m)), mul_assoc, mul_assoc,
      ← Polynomial.C_mul, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ m),
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [hne]

/-- Explicit Weil height bound on every entry of `ramifiedJetMatrix P src tgt mult`. -/
lemma absoluteLogHeight_ramifiedJetMatrix_le {L : Type*} [Field L] [NumberField L]
    {d n m : ℕ} (P : Fin n → Fin 2 → L) (src : Fin m ↪ Fin n)
    (tgt : Fin m → Fin n) (mult : Fin m → ℕ)
    {H_P : ℝ} (hHP : 0 ≤ H_P) (hP_ht : ∀ r i, absoluteLogHeight (P r i) ≤ H_P) :
    ∀ (row : Fin m × Fin 2 × Fin (d + 1)) (col : Fin 2 × MonomIdx 1 d),
      absoluteLogHeight (ramifiedJetMatrix P src tgt mult row col) ≤
        ((d : ℝ) + 1) * H_P + (d : ℝ) * Real.log 2 := by
  rintro ⟨a, b, j⟩ ⟨i, e⟩
  dsimp only [ramifiedJetMatrix, Matrix.of_apply]
  have hlog2_nn : 0 ≤ (d : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hbound_nn : 0 ≤ ((d : ℝ) + 1) * H_P + (d : ℝ) * Real.log 2 :=
    add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg d) zero_le_one) hHP) hlog2_nn
  by_cases hj : j.1 < mult a
  · simp only [hj, ↓reduceIte]
    have hw_ht :
        absoluteLogHeight (if i = 0 then P (tgt a) 1 else -P (tgt a) 0) ≤ H_P := by
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; exact hP_ht (tgt a) 1
      · simp only [hi, ↓reduceIte, absoluteLogHeight_neg]; exact hP_ht (tgt a) 0
    have hdeg_e : e.1 0 + e.1 1 = d := by
      have hsub : e.1.support ⊆ Finset.univ := Finset.subset_univ _
      have h1 : e.1.degree = ∑ l : Fin 2, e.1 l :=
        Finset.sum_subset hsub fun l _ hl => Finsupp.notMem_support_iff.mp hl
      rw [Fin.sum_univ_two] at h1
      exact h1.symm.trans e.2
    have hjet_ht :
        absoluteLogHeight ((jetEvalHom (P (src a)) b (MvPolynomial.monomial e.1 (1 : L))).coeff j.1) ≤
          (d : ℝ) * H_P + (d : ℝ) * Real.log 2 := by
      have hsub : e.1.support ⊆ Finset.univ := Finset.subset_univ _
      rcases fin2_cases b with rfl | rfl
      · have heval0 :
            jetEvalHom (P (src a)) 0 (MvPolynomial.monomial e.1 (1 : L)) =
              Polynomial.C ((P (src a) 1) ^ (e.1 1)) *
                (Polynomial.C (P (src a) 0) + Polynomial.X) ^ (e.1 0) := by
          simp only [jetEvalHom, ↓reduceIte, MvPolynomial.coe_eval₂Hom,
            MvPolynomial.eval₂_monomial, map_one, one_mul]
          rw [Finsupp.prod_of_support_subset e.1 hsub _ (fun l _ => by simp), Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Polynomial.C_pow, mul_comm]
        rw [heval0, Polynomial.coeff_C_mul, coeff_C_add_X_pow]
        split_ifs with hjk
        · have hexp_le : ((e.1 1 : ℝ) + ((e.1 0 - j.1 : ℕ) : ℝ)) ≤ (d : ℝ) := by
            exact_mod_cast (by omega : e.1 1 + (e.1 0 - j.1) ≤ d)
          have hchoose_ht :
              absoluteLogHeight (((e.1 0).choose j.1 : ℕ) : L) ≤ (d : ℝ) * Real.log 2 := by
            by_cases hc0 : (e.1 0).choose j.1 = 0
            · rw [hc0, Nat.cast_zero, absoluteLogHeight_zero]; exact hlog2_nn
            · have hpos : 1 ≤ (e.1 0).choose j.1 := Nat.pos_of_ne_zero hc0
              have hle2 : (e.1 0).choose j.1 ≤ 2 ^ d :=
                (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
              calc
                absoluteLogHeight (((e.1 0).choose j.1 : ℕ) : L)
                  ≤ Real.log (((e.1 0).choose j.1 : ℕ) : ℝ) := absoluteLogHeight_natCast_le _
                _ ≤ Real.log ((2 : ℝ) ^ d) :=
                    Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle2)
                _ = (d : ℝ) * Real.log 2 := Real.log_pow 2 d
          have hm1 := absoluteLogHeight_mul_le ((P (src a) 1) ^ (e.1 1))
            (((e.1 0).choose j.1 : L) * (P (src a) 0) ^ (e.1 0 - j.1))
          have hm2 := absoluteLogHeight_mul_le (((e.1 0).choose j.1 : ℕ) : L)
            ((P (src a) 0) ^ (e.1 0 - j.1))
          have hp1 : absoluteLogHeight ((P (src a) 1) ^ (e.1 1)) ≤ (e.1 1 : ℝ) * H_P := by
            rw [absoluteLogHeight_pow]
            exact mul_le_mul_of_nonneg_left (hP_ht (src a) 1) (Nat.cast_nonneg _)
          have hp0 : absoluteLogHeight ((P (src a) 0) ^ (e.1 0 - j.1)) ≤
              ((e.1 0 - j.1 : ℕ) : ℝ) * H_P := by
            rw [absoluteLogHeight_pow]
            exact mul_le_mul_of_nonneg_left (hP_ht (src a) 0) (Nat.cast_nonneg _)
          have hsum_exp :
              (e.1 1 : ℝ) * H_P + ((e.1 0 - j.1 : ℕ) : ℝ) * H_P ≤ (d : ℝ) * H_P := by
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_right hexp_le hHP
          linarith only [hm1, hm2, hp1, hp0, hchoose_ht, hsum_exp]
        · rw [mul_zero, absoluteLogHeight_zero]
          exact add_nonneg (mul_nonneg (Nat.cast_nonneg d) hHP) hlog2_nn
      · have heval1 :
            jetEvalHom (P (src a)) 1 (MvPolynomial.monomial e.1 (1 : L)) =
              Polynomial.C ((P (src a) 0) ^ (e.1 0)) *
                (Polynomial.C (P (src a) 1) - Polynomial.X) ^ (e.1 1) := by
          simp only [jetEvalHom, h10, ↓reduceIte, MvPolynomial.coe_eval₂Hom,
            MvPolynomial.eval₂_monomial, map_one, one_mul]
          rw [Finsupp.prod_of_support_subset e.1 hsub _ (fun l _ => by simp), Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Polynomial.C_pow]
        rw [heval1, Polynomial.coeff_C_mul, coeff_C_sub_X_pow]
        split_ifs with hjk
        · have hexp_le : ((e.1 0 : ℝ) + ((e.1 1 - j.1 : ℕ) : ℝ)) ≤ (d : ℝ) := by
            exact_mod_cast (by omega : e.1 0 + (e.1 1 - j.1) ≤ d)
          have hsign_eq :
              absoluteLogHeight ((-1 : L) ^ j.1 * ((e.1 1).choose j.1 : L)) =
                absoluteLogHeight (((e.1 1).choose j.1 : ℕ) : L) := by
            rcases Nat.even_or_odd' j.1 with ⟨t, ht | ht⟩
            · rw [ht, pow_mul, neg_one_sq, one_pow, one_mul]
            · rw [ht, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
                neg_one_mul, absoluteLogHeight_neg]
          have hchoose_ht :
              absoluteLogHeight (((e.1 1).choose j.1 : ℕ) : L) ≤ (d : ℝ) * Real.log 2 := by
            by_cases hc0 : (e.1 1).choose j.1 = 0
            · rw [hc0, Nat.cast_zero, absoluteLogHeight_zero]; exact hlog2_nn
            · have hpos : 1 ≤ (e.1 1).choose j.1 := Nat.pos_of_ne_zero hc0
              have hle2 : (e.1 1).choose j.1 ≤ 2 ^ d :=
                (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
              calc
                absoluteLogHeight (((e.1 1).choose j.1 : ℕ) : L)
                  ≤ Real.log (((e.1 1).choose j.1 : ℕ) : ℝ) := absoluteLogHeight_natCast_le _
                _ ≤ Real.log ((2 : ℝ) ^ d) :=
                    Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle2)
                _ = (d : ℝ) * Real.log 2 := Real.log_pow 2 d
          have hm1 := absoluteLogHeight_mul_le ((P (src a) 0) ^ (e.1 0))
            ((-1 : L) ^ j.1 * ((e.1 1).choose j.1 : L) * (P (src a) 1) ^ (e.1 1 - j.1))
          have hm2 := absoluteLogHeight_mul_le ((-1 : L) ^ j.1 * ((e.1 1).choose j.1 : L))
            ((P (src a) 1) ^ (e.1 1 - j.1))
          rw [hsign_eq] at hm2
          have hp0 : absoluteLogHeight ((P (src a) 0) ^ (e.1 0)) ≤ (e.1 0 : ℝ) * H_P := by
            rw [absoluteLogHeight_pow]
            exact mul_le_mul_of_nonneg_left (hP_ht (src a) 0) (Nat.cast_nonneg _)
          have hp1 : absoluteLogHeight ((P (src a) 1) ^ (e.1 1 - j.1)) ≤
              ((e.1 1 - j.1 : ℕ) : ℝ) * H_P := by
            rw [absoluteLogHeight_pow]
            exact mul_le_mul_of_nonneg_left (hP_ht (src a) 1) (Nat.cast_nonneg _)
          have hsum_exp :
              (e.1 0 : ℝ) * H_P + ((e.1 1 - j.1 : ℕ) : ℝ) * H_P ≤ (d : ℝ) * H_P := by
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_right hexp_le hHP
          linarith only [hm1, hm2, hp0, hp1, hchoose_ht, hsum_exp]
        · rw [mul_zero, absoluteLogHeight_zero]
          exact add_nonneg (mul_nonneg (Nat.cast_nonneg d) hHP) hlog2_nn
    have hm_top := absoluteLogHeight_mul_le
      (if i = 0 then P (tgt a) 1 else -P (tgt a) 0)
      ((jetEvalHom (P (src a)) b (MvPolynomial.monomial e.1 (1 : L))).coeff j.1)
    linarith only [hm_top, hw_ht, hjet_ht]
  · simp only [hj, ↓reduceIte, absoluteLogHeight_zero]
    exact hbound_nn

/-- **Unconditional Ramified Multiplicity Rigidity on $\mathbb{P}^1$**:
Let $d \ge 1$, $n \ge 2$, and let $Q : \mathrm{Fin}\, n \to \mathrm{Fin}\, 2 \to E$ be a family of
points in general linear position on $\mathbb{P}^1_E$ over a field $E$ of characteristic zero. If
$F_E \in \mathrm{HomogEndo}\; E\; 1\; d$ has $\mathrm{homogResultant}(F_E) \ne 0$ and maps
$Q_{\mathrm{src}(a)}$ to $Q_{\mathrm{tgt}(a)}$ with local multiplicity at least $\mathrm{mult}(a)$
for $a : \mathrm{Fin}\, m$, and $\sum_{a : \mathrm{Fin}\, m} \mathrm{mult}(a) \ge 2d + 1$, then
the kernel of `ramifiedJetMatrix Q src tgt mult` is $1$-dimensional and spanned by
`F_E.coeffVec`. -/
theorem p1_ramified_jet_corank_one {E : Type*} [Field E] [CharZero E]
    {d n m : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (F_E : HomogEndo E 1 d) (hF_res : homogResultant F_E ≠ 0)
    (Q : Fin n → Fin 2 → E) (hQ_glp : FamilyInGeneralLinearPosition Q)
    (src : Fin m ↪ Fin n) (tgt : Fin m → Fin n) (mult : Fin m → ℕ)
    (hmult_sum : 2 * d + 1 ≤ ∑ a : Fin m, mult a)
    (hF_mult : ∀ a : Fin m, HasLocalMultiplicityAt F_E (Q (src a)) (Q (tgt a)) (mult a)) :
    ∀ w : Fin 2 × MonomIdx 1 d → E,
      ramifiedJetMatrix Q src tgt mult *ᵥ w = 0 → ∃ c : E, w = c • F_E.coeffVec := by
  intro w hw
  have hQ_ne : ∀ r : Fin n, Q r ≠ 0 :=
    ne_zero_of_generalLinearPosition (by omega : 1 + 1 ≤ n) hQ_glp
  let H : HomogEndo E 1 d := HomogEndo.ofCoeffVec w
  have hw_H : w = H.coeffVec := (HomogEndo.coeffVec_ofCoeffVec w).symm
  have hH_mult : ∀ a : Fin m, HasLocalMultiplicityAt H (Q (src a)) (Q (tgt a)) (mult a) :=
    (ramifiedJetMatrix_mulVec_eq_zero_iff Q src tgt mult (fun a => hQ_ne (src a)) w).mp hw
  -- Step 1: Choose a lower-triangular shear `S = !![1, 0; t₀, 1]` moving all `Q (src a)` off `(1, 0)`
  have hex_t0 : ∃ t₀ : ℕ, ∀ a : Fin m, -(t₀ : E) * Q (src a) 0 + Q (src a) 1 ≠ 0 := by
    let p_of (a : Fin m) : Polynomial E :=
      Polynomial.C (-Q (src a) 0) * Polynomial.X + Polynomial.C (Q (src a) 1)
    have hp_eval : ∀ (a : Fin m) (x : E),
        (p_of a).eval x = -x * Q (src a) 0 + Q (src a) 1 := by
      intro a x; simp [p_of]; ring
    have hp_ne : ∀ a : Fin m, p_of a ≠ 0 := by
      intro a h0
      have hc1 := congrArg (fun q : Polynomial E => q.coeff 1) h0
      have hc0 := congrArg (fun q : Polynomial E => q.coeff 0) h0
      simp [p_of] at hc1 hc0
      apply hQ_ne (src a)
      ext i; rcases fin2_cases i with rfl | rfl <;> simp [hc1, hc0]
    have hp_deg : ∀ a : Fin m, (p_of a).natDegree ≤ 1 := by
      intro a
      dsimp only [p_of]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simpa using Polynomial.natDegree_C_mul_X_pow_le (-Q (src a) 0) 1
      · simp
    let P_prod : Polynomial E := ∏ a : Fin m, p_of a
    have hP_ne : P_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hp_ne a
    have hP_deg : P_prod.natDegree ≤ m := by
      refine (Polynomial.natDegree_prod_le Finset.univ p_of).trans ?_
      calc
        ∑ a : Fin m, (p_of a).natDegree ≤ ∑ _a : Fin m, 1 := Finset.sum_le_sum fun a _ => hp_deg a
        _ = m := by simp
    have hex : ∃ t₀ ∈ Finset.range (m + 1), P_prod.eval (t₀ : E) ≠ 0 := by
      by_contra hall; push Not at hall
      have hsub : (Finset.range (m + 1)).image (fun k : ℕ => (k : E)) ⊆ P_prod.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        exact hall k hk
      have hcard_img : ((Finset.range (m + 1)).image (fun k : ℕ => (k : E))).card = m + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have hcard_roots : P_prod.roots.toFinset.card ≤ P_prod.natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P_prod)
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨t₀, _, ht₀⟩ := hex
    refine ⟨t₀, fun a h0 => ht₀ ?_⟩
    dsimp only [P_prod]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hp_eval, h0])
  obtain ⟨t₀, ht₀⟩ := hex_t0
  let S : Matrix (Fin 2) (Fin 2) E := !![1, 0; (t₀ : E), 1]
  let S_inv : Matrix (Fin 2) (Fin 2) E := !![1, 0; -(t₀ : E), 1]
  have hS_det : S.det = 1 := by simp [S, Matrix.det_fin_two]
  have hS : IsUnit S.det := by rw [hS_det]; exact isUnit_one
  have hS_inv_det : S_inv.det = 1 := by simp [S_inv, Matrix.det_fin_two]
  have hS_inv_unit : IsUnit S_inv.det := by rw [hS_inv_det]; exact isUnit_one
  have hSSinv : S * S_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, S_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hSinvS : S_inv * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, S_inv, Matrix.mul_apply, Fin.sum_univ_two]
  let Q' : Fin n → Fin 2 → E := fun r => S_inv *ᵥ Q r
  have hSQ' : ∀ r : Fin n, S *ᵥ Q' r = Q r := by
    intro r; dsimp only [Q']; rw [Matrix.mulVec_mulVec, hSSinv, Matrix.one_mulVec]
  have hQ'_ne : ∀ r : Fin n, Q' r ≠ 0 := by
    intro r h0
    have h1 := congrArg (S *ᵥ ·) h0
    rw [hSQ' r, Matrix.mulVec_zero] at h1
    exact hQ_ne r h1
  have hQ'_src1 : ∀ a : Fin m, Q' (src a) 1 ≠ 0 := by
    intro a
    have hval : Q' (src a) 1 = -(t₀ : E) * Q (src a) 0 + Q (src a) 1 := by
      simp [Q', S_inv, dotProduct, Fin.sum_univ_two]
    rw [hval]; exact ht₀ a
  -- Pairwise distinctness of affine ratios `z a = Q' (src a) 0 / Q' (src a) 1`
  let z (a : Fin m) : E := Q' (src a) 0 / Q' (src a) 1
  have hz_inj : Function.Injective z := by
    intro a₁ a₂ hza
    by_contra hne
    have hsrc_ne : src a₁ ≠ src a₂ := fun hs => hne (src.injective hs)
    let emb : Fin 2 ↪ Fin n :=
      ⟨![src a₁, src a₂], by
        intro i₁ i₂ hi
        fin_cases i₁ <;> fin_cases i₂
        · rfl
        · exact False.elim (hsrc_ne hi)
        · exact False.elim (hsrc_ne hi.symm)
        · rfl⟩
    have hdetQ_ne : (tupleColMatrix Q emb).det ≠ 0 := (hQ_glp emb).ne_zero
    have hmul_Sinv : S_inv * tupleColMatrix Q emb = tupleColMatrix Q' emb := by
      ext i j
      simp [tupleColMatrix, Q', Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hdetQ'_ne : (tupleColMatrix Q' emb).det ≠ 0 := by
      rw [← hmul_Sinv, Matrix.det_mul, hS_inv_det, one_mul]; exact hdetQ_ne
    have hdetQ'_val :
        (tupleColMatrix Q' emb).det =
          Q' (src a₁) 0 * Q' (src a₂) 1 - Q' (src a₂) 0 * Q' (src a₁) 1 := by
      have hemb0 : emb 0 = src a₁ := rfl
      have hemb1 : emb 1 = src a₂ := rfl
      have hd2 := Matrix.det_fin_two (tupleColMatrix Q' emb : Matrix (Fin 2) (Fin 2) E)
      simpa only [tupleColMatrix, Matrix.of_apply, hemb0, hemb1] using hd2
    have hcross0 : Q' (src a₁) 0 * Q' (src a₂) 1 - Q' (src a₂) 0 * Q' (src a₁) 1 = 0 := by
      dsimp only [z] at hza
      have h1 := hQ'_src1 a₁
      have h2 := hQ'_src1 a₂
      have hm := (div_eq_div_iff h1 h2).mp hza
      linear_combination hm
    exact hdetQ'_ne (hdetQ'_val.trans hcross0)
  -- Step 2: Conjugate `F_E` and `H` by `S` and show `W' = F'_0 H'_1 - F'_1 H'_0 = 0`
  let F' : HomogEndo E 1 d := F_E.conj S hS
  let H' : HomogEndo E 1 d := H.conj S hS
  have hF'_res : homogResultant F' ≠ 0 :=
    (homogResultant_conj_ne_zero_iff hd F_E S hS).mpr hF_res
  have hF'_mult : ∀ a : Fin m, HasLocalMultiplicityAt F' (Q' (src a)) (Q' (tgt a)) (mult a) := by
    intro a
    rw [hasLocalMultiplicityAt_conj_iff, hSQ', hSQ']
    exact hF_mult a
  have hH'_mult : ∀ a : Fin m, HasLocalMultiplicityAt H' (Q' (src a)) (Q' (tgt a)) (mult a) := by
    intro a
    rw [hasLocalMultiplicityAt_conj_iff, hSQ', hSQ']
    exact hH_mult a
  let W' : MvPolynomial (Fin 2) E := F'.coords 0 * H'.coords 1 - F'.coords 1 * H'.coords 0
  have hW'_hom : W'.IsHomogeneous (2 * d) := by
    dsimp only [W']
    have h01 : (F'.coords 0 * H'.coords 1).IsHomogeneous (2 * d) := by
      simpa only [two_mul] using (F'.isHomog 0).mul (H'.isHomog 1)
    have h10 : (F'.coords 1 * H'.coords 0).IsHomogeneous (2 * d) := by
      simpa only [two_mul] using (F'.isHomog 1).mul (H'.isHomog 0)
    exact h01.sub h10
  have hW'_dvd : ∀ a : Fin m, (pointLinForm (Q' (src a))) ^ (mult a) ∣ W' := by
    intro a
    have h1 := hF'_mult a
    have h2 := hH'_mult a
    unfold HasLocalMultiplicityAt at h1 h2
    have hqt_nz : Q' (tgt a) 1 ≠ 0 ∨ Q' (tgt a) 0 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hQ'_ne (tgt a); ext i; fin_cases i <;> simp [hall.1, hall.2]
    rcases hqt_nz with hq1 | hq0
    · have hid :
          MvPolynomial.C (Q' (tgt a) 1) * W' =
            pullbackLinForm F' (Q' (tgt a)) * H'.coords 1 -
              pullbackLinForm H' (Q' (tgt a)) * F'.coords 1 := by
        dsimp only [W', pullbackLinForm]; ring
      have hdvd_c : (pointLinForm (Q' (src a))) ^ (mult a) ∣ MvPolynomial.C (Q' (tgt a) 1) * W' := by
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
      rcases hdvd_c with ⟨P, hP⟩
      refine ⟨MvPolynomial.C ((Q' (tgt a) 1)⁻¹) * P, ?_⟩
      have hinv :
          (MvPolynomial.C ((Q' (tgt a) 1)⁻¹) : MvPolynomial (Fin 2) E) *
            MvPolynomial.C (Q' (tgt a) 1) = 1 := by
        rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hq1, MvPolynomial.C_1]
      calc
        W' = (MvPolynomial.C ((Q' (tgt a) 1)⁻¹) * MvPolynomial.C (Q' (tgt a) 1)) * W' := by
              rw [hinv, one_mul]
        _ = MvPolynomial.C ((Q' (tgt a) 1)⁻¹) * (MvPolynomial.C (Q' (tgt a) 1) * W') := by ring
        _ = MvPolynomial.C ((Q' (tgt a) 1)⁻¹) * ((pointLinForm (Q' (src a))) ^ (mult a) * P) := by
              rw [hP]
        _ = (pointLinForm (Q' (src a))) ^ (mult a) * (MvPolynomial.C ((Q' (tgt a) 1)⁻¹) * P) := by
              ring
    · have hid :
          MvPolynomial.C (Q' (tgt a) 0) * W' =
            pullbackLinForm F' (Q' (tgt a)) * H'.coords 0 -
              pullbackLinForm H' (Q' (tgt a)) * F'.coords 0 := by
        dsimp only [W', pullbackLinForm]
        ring
      have hdvd_c :
          (pointLinForm (Q' (src a))) ^ (mult a) ∣ MvPolynomial.C (Q' (tgt a) 0) * W' := by
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
      rcases hdvd_c with ⟨P, hP⟩
      refine ⟨MvPolynomial.C ((Q' (tgt a) 0)⁻¹) * P, ?_⟩
      have hinv :
          (MvPolynomial.C ((Q' (tgt a) 0)⁻¹) : MvPolynomial (Fin 2) E) *
            MvPolynomial.C (Q' (tgt a) 0) = 1 := by
        rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hq0, MvPolynomial.C_1]
      calc
        W' = (MvPolynomial.C ((Q' (tgt a) 0)⁻¹) * MvPolynomial.C (Q' (tgt a) 0)) * W' := by
              rw [hinv, one_mul]
        _ = MvPolynomial.C ((Q' (tgt a) 0)⁻¹) * (MvPolynomial.C (Q' (tgt a) 0) * W') := by ring
        _ = MvPolynomial.C ((Q' (tgt a) 0)⁻¹) * ((pointLinForm (Q' (src a))) ^ (mult a) * P) := by
              rw [hP]
        _ = (pointLinForm (Q' (src a))) ^ (mult a) *
              (MvPolynomial.C ((Q' (tgt a) 0)⁻¹) * P) := by ring
  -- Dehomogenize `W'` and deduce `dehomogHom E W' = 0` from degree `2d < ∑ mult a`
  have hdehom_W' : dehomogHom E W' = 0 := by
    have hfactor_dvd : ∀ a : Fin m,
        (Polynomial.X - Polynomial.C (z a)) ^ (mult a) ∣ dehomogHom E W' := by
      intro a
      rcases hW'_dvd a with ⟨P, hP⟩
      have hm := congrArg (dehomogHom E) hP
      rw [map_mul, map_pow] at hm
      have hlin :
          dehomogHom E (pointLinForm (Q' (src a))) =
            Polynomial.C (Q' (src a) 1) * (Polynomial.X - Polynomial.C (z a)) := by
        dsimp only [pointLinForm, z]
        simp only [map_sub, map_mul, dehomogHom_C, dehomogHom_X_zero, dehomogHom_X_one, mul_one]
        rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ _ (hQ'_src1 a)]
      rw [hlin, mul_pow, ← Polynomial.C_pow] at hm
      exact ⟨Polynomial.C (Q' (src a) 1 ^ (mult a)) * dehomogHom E P,
        hm.trans (by ring)⟩
    have hcop_pair :
        Set.Pairwise (↑(Finset.univ : Finset (Fin m))) fun a₁ a₂ =>
          IsCoprime ((Polynomial.X - Polynomial.C (z a₁)) ^ (mult a₁))
            ((Polynomial.X - Polynomial.C (z a₂)) ^ (mult a₂)) := by
      intro a₁ _ a₂ _ hne
      have hz_sub : z a₁ - z a₂ ≠ 0 := sub_ne_zero.mpr fun h => hne (hz_inj h)
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit hz_sub)).pow
    have hprod_dvd :
        (∏ a : Fin m, (Polynomial.X - Polynomial.C (z a)) ^ (mult a)) ∣ dehomogHom E W' :=
      Finset.prod_dvd_of_coprime hcop_pair fun a _ => hfactor_dvd a
    have hmonic :
        (∏ a : Fin m, (Polynomial.X - Polynomial.C (z a)) ^ (mult a)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun a _ =>
        (Polynomial.monic_X_sub_C (z a)).pow (mult a)
    have hdeg_prod :
        (∏ a : Fin m, (Polynomial.X - Polynomial.C (z a)) ^ (mult a)).natDegree =
          ∑ a : Fin m, mult a := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ =>
        (Polynomial.monic_X_sub_C (z a)).pow (mult a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    by_contra hne0
    have hle1 := Polynomial.natDegree_le_of_dvd hprod_dvd hne0
    have hle2 := natDegree_dehomogHom_le hW'_hom
    omega
  -- Step 3: Deduce `H' = F'.smul c` from `dehomogHom E W' = 0` and `homogResultant F' ≠ 0`
  let f'₀ : Polynomial E := dehomogHom E (F'.coords 0)
  let f'₁ : Polynomial E := dehomogHom E (F'.coords 1)
  let h'₀ : Polynomial E := dehomogHom E (H'.coords 0)
  let h'₁ : Polynomial E := dehomogHom E (H'.coords 1)
  have hf'₀_deg : f'₀.natDegree ≤ d := natDegree_dehomogHom_le (F'.isHomog 0)
  have hf'₁_deg : f'₁.natDegree ≤ d := natDegree_dehomogHom_le (F'.isHomog 1)
  have hh'₀_deg : h'₀.natDegree ≤ d := natDegree_dehomogHom_le (H'.isHomog 0)
  have hh'₁_deg : h'₁.natDegree ≤ d := natDegree_dehomogHom_le (H'.isHomog 1)
  have hcross_eq : f'₀ * h'₁ = f'₁ * h'₀ := by
    dsimp only [W'] at hdehom_W'
    rw [map_sub, map_mul, map_mul] at hdehom_W'
    exact sub_eq_zero.mp hdehom_W'
  have hlead' : f'₀.coeff d ≠ 0 ∨ f'₁.coeff d ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hlt0 : f'₀.natDegree < d := by
      by_contra hge
      have heq : f'₀.natDegree = d := by omega
      by_cases hfz : f'₀ = 0
      · rw [hfz, Polynomial.natDegree_zero] at heq; omega
      · exact Polynomial.leadingCoeff_ne_zero.mpr hfz
          (by rw [Polynomial.leadingCoeff, heq, hboth.1])
    have hlt1 : f'₁.natDegree < d := by
      by_contra hge
      have heq : f'₁.natDegree = d := by omega
      by_cases hfz : f'₁ = 0
      · rw [hfz, Polynomial.natDegree_zero] at heq; omega
      · exact Polynomial.leadingCoeff_ne_zero.mpr hfz
          (by rw [Polynomial.leadingCoeff, heq, hboth.2])
    exact hF'_res (Polynomial.resultant_eq_zero_of_lt_lt f'₀ f'₁ d d hlt0 hlt1)
  have hcop' : IsCoprime f'₀ f'₁ := by
    by_contra hncop
    have hnz : f'₀ ≠ 0 ∨ f'₁ ≠ 0 := by
      rcases hlead' with hc0 | hc1
      · exact Or.inl fun h0 => hc0 (by simp [h0])
      · exact Or.inr fun h0 => hc1 (by simp [h0])
    have hres0 : Polynomial.resultant f'₀ f'₁ f'₀.natDegree f'₁.natDegree = 0 :=
      Polynomial.resultant_eq_zero_iff.mpr ⟨hnz, hncop⟩
    have hres_dd : Polynomial.resultant f'₀ f'₁ d d = 0 := by
      have hmid : Polynomial.resultant f'₀ f'₁ f'₀.natDegree d = 0 := by
        have h1 :
            Polynomial.resultant f'₀ f'₁ f'₀.natDegree d =
              Polynomial.resultant f'₀ f'₁ f'₀.natDegree
                (f'₁.natDegree + (d - f'₁.natDegree)) := by
          congr 1; exact (Nat.add_sub_of_le hf'₁_deg).symm
        rw [h1, Polynomial.resultant_add_right_deg f'₀ f'₁ f'₀.natDegree f'₁.natDegree
          (d - f'₁.natDegree) le_rfl, hres0, mul_zero]
      have h2 :
          Polynomial.resultant f'₀ f'₁ d d =
            Polynomial.resultant f'₀ f'₁ (f'₀.natDegree + (d - f'₀.natDegree)) d := by
        have hk0 : d = f'₀.natDegree + (d - f'₀.natDegree) := (Nat.add_sub_of_le hf'₀_deg).symm
        nth_rw 1 [hk0]
      rw [h2, Polynomial.resultant_add_left_deg f'₀ f'₁ f'₀.natDegree d
        (d - f'₀.natDegree) le_rfl, hmid, mul_zero]
    exact hF'_res hres_dd
  have hex_c : ∃ c : E, h'₀ = Polynomial.C c * f'₀ ∧ h'₁ = Polynomial.C c * f'₁ := by
    rcases hlead' with hc0 | hc1
    · have hf'₀_ne : f'₀ ≠ 0 := fun h0 => hc0 (by simp [h0])
      have hdeg0 : f'₀.natDegree = d :=
        le_antisymm hf'₀_deg (Polynomial.le_natDegree_of_ne_zero hc0)
      have hdvd0 : f'₀ ∣ h'₀ :=
        hcop'.dvd_of_dvd_mul_left ⟨h'₁, hcross_eq.symm⟩
      rcases hdvd0 with ⟨q_p, hqp⟩
      by_cases hqz : q_p = 0
      · subst hqz; rw [mul_zero] at hqp
        rw [hqp, mul_zero] at hcross_eq
        have hh1z : h'₁ = 0 := (mul_eq_zero.mp hcross_eq).resolve_left hf'₀_ne
        exact ⟨0, by simp [hqp], by simp [hh1z]⟩
      · have hq_deg0 : q_p.natDegree = 0 := by
          have h1 : f'₀.natDegree + q_p.natDegree ≤ d := by
            rw [← Polynomial.natDegree_mul hf'₀_ne hqz, ← hqp]
            exact hh'₀_deg
          rw [hdeg0] at h1
          omega
        let c₀ : E := q_p.coeff 0
        have hq_C : q_p = Polynomial.C c₀ :=
          Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
        refine ⟨c₀, by rw [hqp, hq_C, mul_comm], ?_⟩
        apply mul_left_cancel₀ hf'₀_ne
        rw [hcross_eq, hqp, hq_C]; ring
    · have hf'₁_ne : f'₁ ≠ 0 := fun h0 => hc1 (by simp [h0])
      have hdeg1 : f'₁.natDegree = d :=
        le_antisymm hf'₁_deg (Polynomial.le_natDegree_of_ne_zero hc1)
      have hdvd1 : f'₁ ∣ h'₁ :=
        hcop'.symm.dvd_of_dvd_mul_left ⟨h'₀, hcross_eq⟩
      rcases hdvd1 with ⟨q_p, hqp⟩
      by_cases hqz : q_p = 0
      · subst hqz; rw [mul_zero] at hqp
        rw [hqp, mul_zero] at hcross_eq
        have hh0z : h'₀ = 0 := (mul_eq_zero.mp hcross_eq.symm).resolve_left hf'₁_ne
        exact ⟨0, by simp [hh0z], by simp [hqp]⟩
      · have hq_deg0 : q_p.natDegree = 0 := by
          have h1 : f'₁.natDegree + q_p.natDegree ≤ d := by
            rw [← Polynomial.natDegree_mul hf'₁_ne hqz, ← hqp]
            exact hh'₁_deg
          rw [hdeg1] at h1
          omega
        let c₀ : E := q_p.coeff 0
        have hq_C : q_p = Polynomial.C c₀ :=
          Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
        refine ⟨c₀, ?_, by rw [hqp, hq_C, mul_comm]⟩
        apply mul_left_cancel₀ hf'₁_ne
        rw [← hcross_eq, hqp, hq_C]; ring
  obtain ⟨c, hc0, hc1⟩ := hex_c
  have hH'_eq : H' = F'.smul c := by
    apply HomogEndo.ext; intro i; fin_cases i
    · apply eq_of_isHomogeneous_of_dehomogHom_eq (H'.isHomog 0) ((F'.smul c).isHomog 0)
      simpa [HomogEndo.smul] using hc0
    · apply eq_of_isHomogeneous_of_dehomogHom_eq (H'.isHomog 1) ((F'.smul c).isHomog 1)
      simpa [HomogEndo.smul] using hc1
  -- Conjugate back by `S_inv`
  have hconj1 : ∀ G_e : HomogEndo E 1 d,
      G_e.conj (1 : Matrix (Fin 2) (Fin 2) E) (by simp) = G_e := by
    intro G_e; apply HomogEndo.ext; intro i
    dsimp only [HomogEndo.conj]
    have hlin1 :
        (fun k : Fin 2 =>
          ∑ l : Fin 2, MvPolynomial.C ((1 : Matrix (Fin 2) (Fin 2) E) k l) * MvPolynomial.X l) =
          MvPolynomial.X := by
      ext k; simp [Matrix.one_apply]
    have hinv1 : (1 : Matrix (Fin 2) (Fin 2) E)⁻¹ = 1 := by simp
    simp_rw [hinv1, hlin1, MvPolynomial.bind₁_X_left, AlgHom.id_apply, Matrix.one_apply,
      apply_ite MvPolynomial.C, MvPolynomial.C_1, MvPolynomial.C_0, ite_mul, one_mul, zero_mul]
    simp
  have hH_back : H = F_E.smul c := by
    have h1 : H'.conj S_inv hS_inv_unit = (F'.smul c).conj S_inv hS_inv_unit := by rw [hH'_eq]
    dsimp only [H', F'] at h1
    rw [HomogEndo.smul_conj, HomogEndo.conj_conj, HomogEndo.conj_conj] at h1
    have hcH : H.conj (S * S_inv) (by rw [Matrix.det_mul]; exact hS.mul hS_inv_unit) =
        H.conj 1 (by simp) := by congr 1
    have hcF : F_E.conj (S * S_inv) (by rw [Matrix.det_mul]; exact hS.mul hS_inv_unit) =
        F_E.conj 1 (by simp) := by congr 1
    rw [hcH, hcF, hconj1, hconj1] at h1
    exact h1
  refine ⟨c, ?_⟩
  rw [hw_H, hH_back, HomogEndo.coeffVec_smul]

/-- **Unramified $(2d + 1)$-Point Portrait Corank-1 Rigidity on $\mathbb{P}^1$**:
Any genuine degree-$d$ rational map $F_E$ (`homogResultant F_E ≠ 0`, $d \ge 1$) mapping $n \ge 2d + 1$
points $Q_0, \dots, Q_{n-1} \in \mathbb{P}^1(E)$ in general linear position according to
$F_E(Q_r) \sim Q_{\pi(r)}$ has a $1$-dimensional collinearity kernel spanned by `F_E.coeffVec`. -/
theorem p1_portrait_collinMatrix_corank_one {E : Type*} [Field E] [CharZero E]
    {d n : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 1 ≤ n)
    (F_E : HomogEndo E 1 d) (hF_res : homogResultant F_E ≠ 0)
    (Q : Fin n → Fin 2 → E) (π : Fin n → Fin n)
    (hQ_glp : FamilyInGeneralLinearPosition Q)
    (hF_map : ∀ r : Fin n, ProjEquiv (F_E.eval (Q r)) (Q (π r))) :
    ∀ w : Fin 2 × MonomIdx 1 d → E,
      collinMatrix Q (fun r => Q (π r)) *ᵥ w = 0 → ∃ c : E, w = c • F_E.coeffVec := by
  have hn2 : 2 ≤ n := by omega
  have hQ_ne : ∀ r : Fin n, Q r ≠ 0 :=
    ne_zero_of_generalLinearPosition (by omega : 1 + 1 ≤ n) hQ_glp
  have hF_ev_ne : ∀ r : Fin n, F_E.eval (Q r) ≠ 0 := by
    intro r
    have h1 := homogResultant_ne_zero_imp_eval_ne_zero (E := E) hd hF_res (hQ_ne r)
    have hmap_id : F_E.map (algebraMap E E) = F_E := by
      apply HomogEndo.ext; intro i
      change MvPolynomial.map (RingHom.id E) (F_E.coords i) = F_E.coords i
      exact MvPolynomial.map_id (F_E.coords i)
    rwa [hmap_id] at h1
  have hF_mult : ∀ r : Fin n,
      HasLocalMultiplicityAt F_E (Q r) (Q (π r)) 1 := fun r =>
    (projEquiv_eval_iff_hasLocalMultiplicityAt_one F_E (hQ_ne r) (hQ_ne (π r)) (hF_ev_ne r)).mp
      (hF_map r)
  intro w hw
  have hjet_z :
      ramifiedJetMatrix Q (Function.Embedding.refl (Fin n)) π (fun _ => 1) *ᵥ w = 0 := by
    let H : HomogEndo E 1 d := HomogEndo.ofCoeffVec w
    have hw_H : w = H.coeffVec := (HomogEndo.coeffVec_ofCoeffVec w).symm
    rw [hw_H]
    ext ⟨r, b, j⟩
    rw [ramifiedJetMatrix_mulVec_coeffVec_apply, Pi.zero_apply]
    split_ifs with hj
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hj0 : j.1 = 0 := by omega
      rw [hj0, Polynomial.coeff_zero_eq_eval_zero]
      have hcomp : ∀ p : MvPolynomial (Fin 2) E,
          (jetEvalHom (Q r) b p).eval 0 = MvPolynomial.eval (Q r) p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a => rcases fin2_cases b with rfl | rfl <;> simp [jetEvalHom, h10]
        | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
        | mul_X p i hp =>
            rw [map_mul, Polynomial.eval_mul, hp, map_mul]
            congr 1
            rcases fin2_cases b with rfl | rfl <;>
              rcases fin2_cases i with rfl | rfl <;>
              simp [jetEvalHom, h10]
      change (jetEvalHom (Q r) b (pullbackLinForm H (Q (π r)))).eval 0 = 0
      rw [hcomp]
      simp only [pullbackLinForm, map_sub, map_mul, MvPolynomial.eval_C]
      have hrow := congrFun hw (r, 0, 1)
      rw [hw_H] at hrow
      have heval : ∀ i : Fin 2,
          ∑ e : MonomIdx 1 d, H.coeffVec (i, e) * (∏ l : Fin 2, (Q r l) ^ (e.1 l)) =
            H.eval (Q r) i := by
        intro i
        dsimp only [HomogEndo.eval]
        conv_rhs => rw [H.coords_eq_sum_coeffVec i]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => by
          rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
      simp only [Matrix.mulVec, dotProduct, collinMatrix, Matrix.of_apply, Pi.zero_apply,
        Fintype.sum_prod_type] at hrow
      rw [Fin.sum_univ_two] at hrow
      simp only [↓reduceIte, h10, zero_ne_one, sub_zero, zero_sub, neg_mul,
        Finset.sum_neg_distrib] at hrow
      have hm0 :
          (∑ x : MonomIdx 1 d, Q (π r) 1 * (∏ l : Fin 2, Q r l ^ x.1 l) * H.coeffVec (0, x)) =
            Q (π r) 1 * ∑ x : MonomIdx 1 d, H.coeffVec (0, x) * ∏ l : Fin 2, Q r l ^ x.1 l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      have hm1 :
          (∑ x : MonomIdx 1 d, Q (π r) 0 * (∏ l : Fin 2, Q r l ^ x.1 l) * H.coeffVec (1, x)) =
            Q (π r) 0 * ∑ x : MonomIdx 1 d, H.coeffVec (1, x) * ∏ l : Fin 2, Q r l ^ x.1 l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hm0, hm1, heval 0, heval 1] at hrow
      dsimp only [HomogEndo.eval] at hrow
      linear_combination hrow
    · rfl
  exact p1_ramified_jet_corank_one hd hn2 F_E hF_res Q hQ_glp
    (Function.Embedding.refl (Fin n)) π (fun _ => 1)
    (by simpa using hn) hF_mult w hjet_z

/-! ## Section 4: Effective Portrait & Differential Good Reduction Shafarevich and Minimal Dynamical Resultant Bound -/

/-- **Riemann–Hurwitz Multiplicity Threshold for Differential Good Reduction**:
If a degree-$d$ rational map ($d \ge 2$) on $\mathbb{P}^1$ has $m \ge 3$ distinct critical points
with ramification indices $\mathrm{mult}(a) \ge 1$ satisfying the Riemann–Hurwitz identity
$\sum_{a : \mathrm{Fin}\, m} (\mathrm{mult}(a) - 1) = 2d - 2$, then
$\sum_{a : \mathrm{Fin}\, m} \mathrm{mult}(a) \ge 2d + 1$. -/
lemma differential_good_reduction_riemann_hurwitz_sum_ge
    {d m : ℕ} (hd : 2 ≤ d) (hm : 3 ≤ m) (mult : Fin m → ℕ)
    (hpos : ∀ a : Fin m, 1 ≤ mult a)
    (hrh : ∑ a : Fin m, (mult a - 1) = 2 * d - 2) :
    2 * d + 1 ≤ ∑ a : Fin m, mult a := by
  have hadd : (∑ a : Fin m, (mult a - 1)) + m = ∑ a : Fin m, mult a := by
    calc
      (∑ a : Fin m, (mult a - 1)) + m
        = (∑ a : Fin m, (mult a - 1)) + ∑ _a : Fin m, 1 := by simp
      _ = ∑ a : Fin m, (mult a - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ a : Fin m, mult a :=
          Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hpos a)
  omega

lemma card_fin_two_prod_monomIdx_one (d : ℕ) :
    Fintype.card (Fin 2 × MonomIdx 1 d) = 2 * d + 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, ← Fintype.card_congr (binaryMonomEquiv d),
    Fintype.card_fin]
  ring

/-- Abstract Galois-field Cramer reconstruction of `G₀ = ((F.map (K → L)).conj Ψ).smul μ` over `L`
from the ramified jet linear system on `ℙ^1`, isolated from `IntermediateField.fixedField` for fast
kernel verification. -/
lemma p1_ramified_jet_cramer_over_L
    {K L E : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field E] [NumberField E] [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    {d n m : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (F : HomogEndo K 1 d) (hF_res : homogResultant F ≠ 0)
    (Q : Fin n → Fin 2 → E) (_hQ_glp : FamilyInGeneralLinearPosition Q)
    (Ψ : Matrix (Fin 2) (Fin 2) L) (hΨ_unit : IsUnit Ψ.det)
    (P_norm : Fin n → Fin 2 → L) (hP_glp : FamilyInGeneralLinearPosition P_norm)
    (hP_proj_E : ∀ r : Fin n, ProjEquiv (Q r) (fun j => algebraMap L E ((Ψ *ᵥ P_norm r) j)))
    {H_P : ℝ} (hHP_nn : 0 ≤ H_P)
    (hP_ht : ∀ r i, absoluteLogHeight (P_norm r i) ≤ H_P)
    (src : Fin m ↪ Fin n) (tgt : Fin m → Fin n) (mult : Fin m → ℕ)
    (hmult_sum : 2 * d + 1 ≤ ∑ a : Fin m, mult a)
    (hF_mult : ∀ a : Fin m,
      HasLocalMultiplicityAt (F.map (algebraMap K E)) (Q (src a)) (Q (tgt a)) (mult a)) :
    ∃ (G₀ : HomogEndo L 1 d) (μ : L),
      G₀.coeffVec ≠ 0 ∧ μ ≠ 0 ∧
      G₀ = ((F.map (algebraMap K L)).conj Ψ hΨ_unit).smul μ ∧
      (∀ p : Fin 2 × MonomIdx 1 d,
        absoluteLogHeight (G₀.coeffVec p) ≤
          (((2 * d + 1).factorial : ℝ) * ((2 * d + 1 : ℕ) : ℝ)) *
            (((d : ℝ) + 1) * H_P + (d : ℝ) * Real.log 2) +
          Real.log ((2 * d + 1).factorial : ℝ)) := by
  let F_L : HomogEndo L 1 d := F.map (algebraMap K L)
  let G : HomogEndo L 1 d := F_L.conj Ψ hΨ_unit
  have hG_res : homogResultant G ≠ 0 := by
    dsimp only [G, F_L]
    refine (homogResultant_conj_ne_zero_iff hd _ Ψ hΨ_unit).mpr ?_
    rw [homogResultant_map]
    exact (map_ne_zero (algebraMap K L)).mpr hF_res
  have hG_ne : G.coeffVec ≠ 0 := coeffVec_ne_zero_of_homogResultant_ne_zero hd hG_res
  have hcomp_KLE : (algebraMap L E).comp (algebraMap K L) = algebraMap K E :=
    (IsScalarTower.algebraMap_eq K L E).symm
  have hΨE_unit : IsUnit ((algebraMap L E).mapMatrix Ψ).det := by
    rw [← RingHom.map_det]; exact hΨ_unit.map (algebraMap L E)
  have hG_mapE :
      G.map (algebraMap L E) =
        (F.map (algebraMap K E)).conj ((algebraMap L E).mapMatrix Ψ) hΨE_unit := by
    dsimp only [G, F_L]
    rw [HomogEndo.map_conj, HomogEndo.map_map, hcomp_KLE]
  let P_E : Fin n → Fin 2 → E := fun r i => algebraMap L E (P_norm r i)
  have hPE_glp : FamilyInGeneralLinearPosition P_E := by
    intro emb
    have hmap : tupleColMatrix P_E emb = (algebraMap L E).mapMatrix (tupleColMatrix P_norm emb) := by
      ext i j; rfl
    rw [hmap, ← RingHom.map_det]
    exact (hP_glp emb).map (algebraMap L E)
  have hG_E_mult : ∀ a : Fin m,
      HasLocalMultiplicityAt (G.map (algebraMap L E)) (P_E (src a)) (P_E (tgt a)) (mult a) := by
    intro a
    rw [hG_mapE, hasLocalMultiplicityAt_conj_iff]
    have hmul_s : ((algebraMap L E).mapMatrix Ψ) *ᵥ P_E (src a) =
        fun j => algebraMap L E ((Ψ *ᵥ P_norm (src a)) j) := by
      ext j; simp [P_E, Matrix.mulVec, dotProduct, map_mul]
    have hmul_t : ((algebraMap L E).mapMatrix Ψ) *ᵥ P_E (tgt a) =
        fun j => algebraMap L E ((Ψ *ᵥ P_norm (tgt a)) j) := by
      ext j; simp [P_E, Matrix.mulVec, dotProduct, map_mul]
    rw [hmul_s, hmul_t]
    exact (hasLocalMultiplicityAt_congr_projEquiv
      (hP_proj_E (src a)) (hP_proj_E (tgt a))).mp (hF_mult a)
  have hP_ne : ∀ r : Fin n, P_norm r ≠ 0 :=
    ne_zero_of_generalLinearPosition (by omega : 1 + 1 ≤ n) hP_glp
  have hPE_ne : ∀ r : Fin n, P_E r ≠ 0 :=
    ne_zero_of_generalLinearPosition (by omega : 1 + 1 ≤ n) hPE_glp
  -- Map property of `ramifiedJetMatrix` under `algebraMap L E`
  have hjet_map :
      (ramifiedJetMatrix (d := d) P_norm src tgt mult).map (algebraMap L E) =
        ramifiedJetMatrix (d := d) P_E src tgt mult := by
    ext ⟨a, b, j⟩ ⟨i, e⟩
    dsimp only [Matrix.map_apply, ramifiedJetMatrix, Matrix.of_apply]
    by_cases hj : j.1 < mult a
    · simp only [hj, ↓reduceIte, map_mul]
      congr 1
      · by_cases hi : i = 0 <;> simp [hi, P_E]
      · have hmon_map :
            MvPolynomial.map (algebraMap L E) (MvPolynomial.monomial e.1 (1 : L)) =
              MvPolynomial.monomial e.1 (1 : E) := by
          simp
        rw [← Polynomial.coeff_map, jetEvalHom_map, hmon_map]
    · simp only [hj, ↓reduceIte, map_zero]
  have hG_ker : ramifiedJetMatrix P_norm src tgt mult *ᵥ G.coeffVec = 0 := by
    have hkerE :
        ramifiedJetMatrix P_E src tgt mult *ᵥ (G.map (algebraMap L E)).coeffVec = 0 := by
      have h1 := (ramifiedJetMatrix_mulVec_eq_zero_iff P_E src tgt mult
        (fun a => hPE_ne (src a)) (G.map (algebraMap L E)).coeffVec).mpr
      rw [HomogEndo.ofCoeffVec_coeffVec] at h1
      exact h1 hG_E_mult
    ext row
    apply (algebraMap L E).injective
    have hrow := congrFun hkerE row
    rw [← hjet_map] at hrow
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
      HomogEndo.coeffVec_map, Pi.zero_apply] at hrow ⊢
    rw [map_sum, map_zero]
    exact (Finset.sum_congr rfl fun col _ => map_mul _ _ _).trans hrow
  have hG_corank : ∀ w : Fin 2 × MonomIdx 1 d → L,
      ramifiedJetMatrix P_norm src tgt mult *ᵥ w = 0 → ∃ c : L, w = c • G.coeffVec := by
    intro w hw
    have hwE :
        ramifiedJetMatrix P_E src tgt mult *ᵥ (fun p => algebraMap L E (w p)) = 0 := by
      rw [← hjet_map]
      ext row
      have hrow := congrFun hw row
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
        Pi.zero_apply] at hrow ⊢
      have hsum :
          (∑ col, (algebraMap L E) (ramifiedJetMatrix P_norm src tgt mult row col) *
              (algebraMap L E) (w col)) =
            (algebraMap L E) (∑ col, ramifiedJetMatrix P_norm src tgt mult row col * w col) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun col _ => (map_mul (algebraMap L E) _ _).symm
      rw [hsum, hrow, map_zero]
    have hGE_res : homogResultant (G.map (algebraMap L E)) ≠ 0 := by
      rw [homogResultant_map]; exact (map_ne_zero (algebraMap L E)).mpr hG_res
    obtain ⟨cE, hcE⟩ := p1_ramified_jet_corank_one hd hn (G.map (algebraMap L E)) hGE_res
      P_E hPE_glp src tgt mult hmult_sum hG_E_mult _ hwE
    have hex_p0 : ∃ p₀, G.coeffVec p₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hG_ne (funext hall)
    obtain ⟨p₀, hp₀⟩ := hex_p0
    let cL : L := w p₀ / G.coeffVec p₀
    have hcL_map : algebraMap L E cL = cE := by
      dsimp only [cL]; rw [map_div₀]
      have hp := congrFun hcE p₀
      simp only [HomogEndo.coeffVec_map, Pi.smul_apply, smul_eq_mul] at hp
      have hm_ne : algebraMap L E (G.coeffVec p₀) ≠ 0 :=
        (map_ne_zero (algebraMap L E)).mpr hp₀
      rw [hp, mul_div_cancel_right₀ _ hm_ne]
    refine ⟨cL, ?_⟩
    ext p
    apply (algebraMap L E).injective
    have hp := congrFun hcE p
    simp only [HomogEndo.coeffVec_map, Pi.smul_apply, smul_eq_mul, ← hcL_map] at hp
    simpa [map_mul] using hp
  let H_jet : ℝ := ((d : ℝ) + 1) * H_P + (d : ℝ) * Real.log 2
  have hHjet_nn : 0 ≤ H_jet :=
    add_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg d) zero_le_one) hHP_nn)
      (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num)))
  have hjet_ht := absoluteLogHeight_ramifiedJetMatrix_le (d := d) P_norm src tgt mult hHP_nn hP_ht
  obtain ⟨w₀, hw₀_ne, ⟨μ, hμ_ne, hw₀_eq⟩, hw₀_ht⟩ :=
    exists_cramer_rep_of_corank_one (ramifiedJetMatrix P_norm src tgt mult)
      G.coeffVec hG_ne hG_ker hG_corank hHjet_nn hjet_ht
  let G₀ : HomogEndo L 1 d := HomogEndo.ofCoeffVec w₀
  have hG₀_eq : G₀ = G.smul μ := by
    dsimp only [G₀]; rw [hw₀_eq, HomogEndo.ofCoeffVec_smul, HomogEndo.ofCoeffVec_coeffVec]
  have hG₀_coeff : G₀.coeffVec = w₀ := HomogEndo.coeffVec_ofCoeffVec w₀
  have hcard_sub : Fintype.card (Fin 2 × MonomIdx 1 d) - 1 = 2 * d + 1 := by
    rw [card_fin_two_prod_monomIdx_one d]; omega
  refine ⟨G₀, μ, ?_, hμ_ne, hG₀_eq, ?_⟩
  · rwa [hG₀_coeff]
  · intro p
    rw [hG₀_coeff]
    have hp := hw₀_ht p
    rwa [hcard_sub] at hp

private lemma exists_nat_linForm_p1_ne_zero {L : Type*} [Field L] [CharZero L]
    {n : ℕ} (O : Finset (Fin n)) (V : Fin n → Fin 2 → L)
    (hV : ∀ r ∈ O, V r ≠ 0) :
    ∃ t₀ : ℕ, ∀ r ∈ O, V r 0 + (t₀ : L) * V r 1 ≠ 0 := by
  let p_of (r : Fin n) : Polynomial L :=
    Polynomial.C (V r 1) * Polynomial.X + Polynomial.C (V r 0)
  have hp_eval : ∀ (r : Fin n) (x : L), (p_of r).eval x = V r 0 + x * V r 1 := by
    intro r x; simp [p_of]; ring
  have hp_ne : ∀ r ∈ O, p_of r ≠ 0 := by
    intro r hr h0
    have hc1 := congrArg (fun q : Polynomial L => q.coeff 1) h0
    have hc0 := congrArg (fun q : Polynomial L => q.coeff 0) h0
    simp [p_of] at hc1 hc0
    apply hV r hr
    ext i; rcases fin2_cases i with rfl | rfl <;> simp [hc0, hc1]
  have hp_deg : ∀ r : Fin n, (p_of r).natDegree ≤ 1 := by
    intro r; dsimp only [p_of]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simpa using Polynomial.natDegree_C_mul_X_pow_le (V r 1) 1
    · simp
  let P_prod : Polynomial L := ∏ r ∈ O, p_of r
  have hP_ne : P_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr hp_ne
  have hP_deg : P_prod.natDegree ≤ O.card := by
    refine (Polynomial.natDegree_prod_le O p_of).trans ?_
    calc
      ∑ r ∈ O, (p_of r).natDegree ≤ ∑ _r ∈ O, 1 := Finset.sum_le_sum fun r _ => hp_deg r
      _ = O.card := by simp
  have hex : ∃ t₀ ∈ Finset.range (O.card + 1), P_prod.eval (t₀ : L) ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : (Finset.range (O.card + 1)).image (fun k : ℕ => (k : L)) ⊆
        P_prod.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      exact hall k hk
    have hcard_img : ((Finset.range (O.card + 1)).image (fun k : ℕ => (k : L))).card =
        O.card + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hcard_roots : P_prod.roots.toFinset.card ≤ P_prod.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P_prod)
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨t₀, _, ht₀⟩ := hex
  refine ⟨t₀, fun r hr h0 => ht₀ ?_⟩
  dsimp only [P_prod]
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hr (by rw [hp_eval, h0])

set_option maxHeartbeats 800000 in
/-- Abstract Galois-field Bézout + $\mathrm{GL}_2$ Hilbert 90 descent from $L$ to $K$ on $\mathbb{P}^1$,
isolated over an abstract type `L` so no `IntermediateField.fixedField` unfolding occurs. -/
lemma p1_ramified_jet_galois_descent
    {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε)
    {C_frame : ℝ} (hC_frame_pos : 0 < C_frame) :
    ∃ C_res : ℝ, 0 < C_res ∧
      ∀ {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
        [Algebra K L] [IsGalois K L],
        Module.finrank ℚ K ≤ d_max →
        Module.finrank K L ≤ n.factorial →
        ∀ {D_K N_S : ℝ} (_hDK_ge1 : 1 ≤ D_K) (_hNS_ge1 : 1 ≤ N_S)
          (_hDK_eq : D_K = |(NumberField.discr K : ℝ)|)
          (_hdiscr_L :
            |(NumberField.discr L : ℝ)| ≤
              (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) *
                D_K ^ (Module.finrank K L) * N_S ^ (Module.finrank K L - 1))
          (F : HomogEndo K 1 d) (hF_res : homogResultant F ≠ 0)
          (Ψ : Matrix (Fin 2) (Fin 2) L) (hΨ_unit : IsUnit Ψ.det)
          (P_norm : Fin n → Fin 2 → L) (_hP_glp : FamilyInGeneralLinearPosition P_norm)
          (_hP_frame : ∀ k : Fin 3, P_norm (Fin.castLEEmb hn k) = standardFrameVec L 1 k)
          (ρ : Gal(L/K) → Equiv.Perm (Fin n))
          (_hρ_proj : ∀ (σ : Gal(L/K)) (r : Fin n),
            ProjEquiv (fun j => σ ((Ψ *ᵥ P_norm r) j)) (Ψ *ᵥ P_norm (ρ σ r)))
          (_hP_ht : ∀ r i,
            absoluteLogHeight (P_norm r i) ≤
              C_frame * (D_K ^ ((n.factorial : ℝ) + ε) *
                N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)))
          (G₀ : HomogEndo L 1 d) (μ : L)
          (_hG₀_ne : G₀.coeffVec ≠ 0) (_hμ_ne : μ ≠ 0)
          (_hG₀_eq : G₀ = ((F.map (algebraMap K L)).conj Ψ hΨ_unit).smul μ)
          (_hG₀_ht : ∀ p : Fin 2 × MonomIdx 1 d,
            absoluteLogHeight (G₀.coeffVec p) ≤
              (((2 * d + 1).factorial : ℝ) * ((2 * d + 1 : ℕ) : ℝ)) *
                (((d : ℝ) + 1) *
                  (C_frame * (D_K ^ ((n.factorial : ℝ) + ε) *
                    N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε))) +
                  (d : ℝ) * Real.log 2) +
              Real.log ((2 * d + 1).factorial : ℝ))
          (_h_bezout : Nat.Coprime (d - 1) 2 ∨
            ∃ O : Finset (Fin n),
              (∀ σ : Gal(L/K), ∀ r ∈ O, ρ σ r ∈ O) ∧
              Nat.Coprime O.card 2),
          ∃ (A_K : Matrix (Fin 2) (Fin 2) K) (hAK : IsUnit A_K.det)
            (F_int : HomogEndo K 1 d),
            homogResultant F_int ≠ 0 ∧
            HomogEndo.ProjEquiv (F.conj A_K hAK) F_int ∧
            (∀ p : Fin 2 × MonomIdx 1 d, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) ∧
            (∀ p : Fin 2 × MonomIdx 1 d,
              absoluteLogHeight (F_int.coeffVec p) ≤
                C_res * (D_K ^ ((n.factorial : ℝ) + ε) *
                  N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε))) ∧
            dynamicalLogMinResultant (by omega) F hF_res ≤
              C_res * (D_K ^ ((n.factorial : ℝ) + ε) *
                N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)) := by
  let nL_max : ℕ := n.factorial * max d_max 1
  have hnL_max_pos : 1 ≤ nL_max :=
    Nat.mul_pos (Nat.factorial_pos n) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  let M_dim : ℕ := 2 * d + 2
  let K_bez : ℝ :=
    1 + ∑ k ∈ Finset.range (max d n + 1),
      (((Nat.gcdA k 2).natAbs : ℝ) + ((Nat.gcdB k 2).natAbs : ℝ))
  have hK_bez_pos : 0 < K_bez := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (max d n + 1),
        (((Nat.gcdA k 2).natAbs : ℝ) + ((Nat.gcdB k 2).natAbs : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    dsimp only [K_bez]; linarith
  let A_M : ℝ := ((2).factorial : ℝ) * (2 : ℝ) + 1
  let B_M : ℝ := Real.log ((2).factorial : ℝ)
  let C_M : ℝ := A_M * C_frame + B_M
  let A_G : ℝ := ((2 * d + 1).factorial : ℝ) * ((2 * d + 1 : ℕ) : ℝ)
  let C_G : ℝ := A_G * (((d : ℝ) + 1) * C_frame + (d : ℝ) * Real.log 2) +
    Real.log ((2 * d + 1).factorial : ℝ)
  let K_conj1 : ℝ := (2 : ℝ) * ((d : ℝ) + 1) ^ 2
  let K_conjB : ℝ := 2 * ((2).factorial : ℝ) * (2 : ℝ) + (4 : ℝ) ^ d
  let K_conj0 : ℝ :=
    K_conj1 * (2 * Real.log ((2).factorial : ℝ) + (4 : ℝ) ^ d * Real.log 2) +
    2 * Real.log (((d : ℝ) + 1) ^ 2) + Real.log 2
  let C_β1 : ℝ := K_conj1 * (C_G + K_conjB * C_M) + K_conj0 + 2 * (nL_max : ℝ) * C_G
  let C_β2 : ℝ :=
    (n : ℝ) * (Real.log 2 + 2 * (C_M + 2 * (nL_max : ℝ) * C_frame) + C_frame)
  let C_β : ℝ := C_β1 + C_β2
  let C_Hc : ℝ :=
    K_bez * C_β + K_bez * (((2).factorial : ℝ) * (2 : ℝ) * C_M + B_M) + C_M
  let P_serre_log : ℝ :=
    Real.log (4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max + 4) +
    ((n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) +
      (n.factorial : ℝ) + (n.factorial : ℝ))
  let C_B : ℝ :=
    (nL_max : ℝ) ^ 3 * P_serre_log + (nL_max : ℝ) * C_Hc +
    (nL_max : ℝ) ^ 2 * Real.log 3 +
    ((nL_max : ℝ) + 1) * Real.log (nL_max : ℝ) + 2
  let C_Hconj : ℝ := K_conj1 * (C_G + K_conjB * C_B) + K_conj0
  let C_coeff : ℝ := Real.log 3 + 1 + 8 * (M_dim : ℝ) * (nL_max : ℝ) * C_Hconj + 1
  let C_res : ℝ :=
    C_coeff + (((2 * d).factorial : ℝ) * ((2 * d : ℕ) : ℝ) * C_coeff +
      Real.log ((2 * d).factorial : ℝ)) + 1
  have hBM_nn : 0 ≤ B_M := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos 2)
  have hCM_nn : 0 ≤ C_M := by dsimp only [C_M, A_M]; positivity
  have hCG_nn : 0 ≤ C_G := by
    dsimp only [C_G, A_G]
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log ((2 * d + 1).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    positivity
  have hKconj0_nn : 0 ≤ K_conj0 := by
    dsimp only [K_conj0, K_conj1]
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (((d : ℝ) + 1) ^ 2) :=
      Real.log_nonneg (one_le_pow₀ (by linarith))
    positivity
  have hCβ1_nn : 0 ≤ C_β1 := by dsimp only [C_β1, K_conj1, K_conjB]; positivity
  have hCβ2_nn : 0 ≤ C_β2 := by
    dsimp only [C_β2]
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hCβ_nn : 0 ≤ C_β := add_nonneg hCβ1_nn hCβ2_nn
  have hCB_nn : 0 ≤ C_B := by
    dsimp only [C_B, C_Hc, P_serre_log]
    have h1 : 0 ≤ Real.log (4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max + 4) :=
      Real.log_nonneg (by
        have h0 : 0 ≤ 4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max := by positivity
        linarith)
    have h2 : 0 ≤ Real.log (n.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log (nL_max : ℝ) := Real.log_nonneg (by exact_mod_cast hnL_max_pos)
    positivity
  have hCHconj_nn : 0 ≤ C_Hconj := by dsimp only [C_Hconj, K_conj1, K_conjB]; positivity
  have hCcoeff_pos : 0 < C_coeff := by
    dsimp only [C_coeff]
    have h1 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hCres_pos : 0 < C_res := by
    dsimp only [C_res]
    have h1 : 0 ≤ Real.log ((2 * d).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    positivity
  refine ⟨C_res, hCres_pos, ?_⟩
  intro K L _ _ _ _ _ _ hdeg_K hdeg_KL D_K N_S hDK_ge1 hNS_ge1 hDK_eq hdiscr_L
    F hF_res Ψ hΨ_unit P_norm hP_glp hP_frame ρ hρ_proj hP_ht
    G₀ μ hG₀_ne hμ_ne hG₀_eq hG₀_ht h_bezout
  have hd1 : 1 ≤ d := by omega
  have hn2 : 2 ≤ n := by omega
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  have hNS_pos : 0 < N_S := zero_lt_one.trans_le hNS_ge1
  let X_bnd : ℝ := D_K ^ ((n.factorial : ℝ) + ε) * N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)
  have hX_ge1 : 1 ≤ X_bnd :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (by positivity))
      (Real.one_le_rpow hNS_ge1 (by positivity))
  have hX_pos : 0 < X_bnd := zero_lt_one.trans_le hX_ge1
  have hnL_le : Module.finrank ℚ L ≤ nL_max := by
    rw [← Module.finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul hdeg_KL (hdeg_K.trans (le_max_left _ _))
  have hnL_cast_le : (Module.finrank ℚ L : ℝ) ≤ (nL_max : ℝ) := by exact_mod_cast hnL_le
  -- Step 1: Frame matrices `M σ = α σ • (Ψ⁻¹ * σ(Ψ))`
  let f₀ : Fin 3 ↪ Fin n := Fin.castLEEmb hn
  let M (σ : Gal(L/K)) : Matrix (Fin 2) (Fin 2) L :=
    frameMatrix P_norm (f₀.trans (ρ σ).toEmbedding)
  let C_raw (σ : Gal(L/K)) : Matrix (Fin 2) (Fin 2) L :=
    Ψ⁻¹ * σ.toRingHom.mapMatrix Ψ
  have hΨ_inv_unit : IsUnit (Ψ⁻¹).det := by
    have hmul : (Ψ⁻¹ * Ψ).det = 1 := by rw [Matrix.nonsing_inv_mul _ hΨ_unit, Matrix.det_one]
    rw [Matrix.det_mul] at hmul; exact IsUnit.of_mul_eq_one _ hmul
  have hCraw_unit : ∀ σ : Gal(L/K), IsUnit (C_raw σ).det := by
    intro σ; dsimp only [C_raw]; rw [Matrix.det_mul, ← RingHom.map_det]
    exact hΨ_inv_unit.mul (hΨ_unit.map σ.toRingHom)
  have hα_exists : ∀ σ : Gal(L/K), ∃ u : Lˣ, M σ = u.1 • C_raw σ := by
    intro σ
    have hM_std : ∀ k : Fin 3,
        ProjEquiv (M σ *ᵥ standardFrameVec L 1 k) (P_norm (ρ σ (f₀ k))) :=
      fun k => (projEquiv_frameMatrix_mulVec_standardFrameVec hP_glp
        (f₀.trans (ρ σ).toEmbedding) k).symm
    have hCraw_std : ∀ k : Fin 3,
        ProjEquiv (C_raw σ *ᵥ standardFrameVec L 1 k) (P_norm (ρ σ (f₀ k))) := by
      intro k
      have hfix_std : (fun j => σ (standardFrameVec L 1 k j)) = standardFrameVec L 1 k := by
        ext j; unfold standardFrameVec
        split_ifs with h1
        · by_cases h2 : j = ⟨k.1, h1⟩ <;> simp [h2]
        · simp
      have hmul_σ :
          (σ.toRingHom.mapMatrix Ψ) *ᵥ standardFrameVec L 1 k =
            fun j => σ ((Ψ *ᵥ P_norm (f₀ k)) j) := by
        have hstd_eq : standardFrameVec L 1 k = fun l => σ (P_norm (f₀ k) l) := by
          rw [hP_frame k]; exact hfix_std.symm
        rw [hstd_eq]; ext j; simp [Matrix.mulVec, dotProduct, map_mul]
      have h1 : C_raw σ *ᵥ standardFrameVec L 1 k =
          Ψ⁻¹ *ᵥ (fun j => σ ((Ψ *ᵥ P_norm (f₀ k)) j)) := by
        dsimp only [C_raw]; rw [← Matrix.mulVec_mulVec, hmul_σ]
      rw [h1]
      have h2 := ProjEquiv.mulVec Ψ⁻¹ (hρ_proj σ (f₀ k))
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΨ_unit, Matrix.one_mulVec] at h2
    have hboth : ∀ k : Fin 3,
        ProjEquiv (C_raw σ *ᵥ standardFrameVec L 1 k) (M σ *ᵥ standardFrameVec L 1 k) :=
      fun k => (hCraw_std k).trans (hM_std k).symm
    exact eq_smul_of_mulVec_standardFrameVec_projEquiv (hCraw_unit σ) hboth
  let α (σ : Gal(L/K)) : L := (hα_exists σ).choose.1
  have hα_ne : ∀ σ : Gal(L/K), α σ ≠ 0 := fun σ => (hα_exists σ).choose.ne_zero
  have hM_eq : ∀ σ : Gal(L/K), M σ = (α σ) • (Ψ⁻¹ * σ.toRingHom.mapMatrix Ψ) :=
    fun σ => (hα_exists σ).choose_spec
  let H_P : ℝ := C_frame * X_bnd
  have hHP_nn : 0 ≤ H_P := by dsimp only [H_P]; positivity
  let H_M : ℝ := A_M * H_P + B_M
  have hHM_nn : 0 ≤ H_M := by dsimp only [H_M, A_M]; positivity
  have hM_ht : ∀ σ i j, absoluteLogHeight (M σ i j) ≤ H_M :=
    fun σ => absoluteLogHeight_frameMatrix_le P_norm _ hHP_nn hP_ht
  have hHM_le : H_M ≤ C_M * X_bnd := by
    have hBM_X := le_mul_of_one_le_right hBM_nn hX_ge1
    dsimp only [H_M, C_M, H_P]
    linarith only [hBM_X]
  let H_G₀ : ℝ := C_G * X_bnd
  have hHG₀_nn : 0 ≤ H_G₀ := mul_nonneg hCG_nn hX_pos.le
  have hG₀_ht' : ∀ p, absoluteLogHeight (G₀.coeffVec p) ≤ H_G₀ := by
    intro p
    have hp := hG₀_ht p
    have hlog2_nn : 0 ≤ (d : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
    have hlogG_nn : 0 ≤ Real.log ((2 * d + 1).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    have hAG_nn : 0 ≤ A_G := by dsimp only [A_G]; positivity
    have h1 := le_mul_of_one_le_right (mul_nonneg hAG_nn hlog2_nn) hX_ge1
    have h2 := le_mul_of_one_le_right hlogG_nn hX_ge1
    change absoluteLogHeight (G₀.coeffVec p) ≤
      A_G * (((d : ℝ) + 1) * (C_frame * X_bnd) + (d : ℝ) * Real.log 2) +
        Real.log ((2 * d + 1).factorial : ℝ) at hp
    dsimp only [H_G₀, C_G]
    linarith only [hp, h1, h2]
  let G : HomogEndo L 1 d := (F.map (algebraMap K L)).conj Ψ hΨ_unit
  -- Step 2: Unified Bézout 1-cocycle normalization (`d - 1` odd or odd `|O|`)
  have hbezout_data :
      ∃ (k₀ : ℕ) (hk_cop : Nat.Coprime k₀ 2) (hk_le : k₀ ≤ max d n)
        (β : Gal(L/K) → L) (Δ : L),
        (∀ σ, β σ ≠ 0) ∧ Δ ≠ 0 ∧
        (∀ σ, absoluteLogHeight (β σ) ≤ C_β * X_bnd) ∧
        (∀ σ, β σ = (α σ) ^ k₀ * (σ Δ / Δ)) := by
    rcases h_bezout with hcop1 | ⟨O, hO_gal, hcop2⟩
    · have hex_p0 : ∃ p₀, G₀.coeffVec p₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hG₀_ne (funext hall)
      obtain ⟨p₀, hp₀⟩ := hex_p0
      have hM_unit : ∀ σ : Gal(L/K), IsUnit (M σ).det :=
        fun σ => isUnit_det_frameMatrix hP_glp _
      let β₁ (σ : Gal(L/K)) : L :=
        (G₀.conj (M σ) (hM_unit σ)).coeffVec p₀ / σ (G₀.coeffVec p₀)
      let Δ₁ : L := μ⁻¹
      have hΔ₁_ne : Δ₁ ≠ 0 := inv_ne_zero hμ_ne
      have hconj_eq_of_mat :
          ∀ (H₀ : HomogEndo L 1 d) (A₁ A₂ : Matrix (Fin 2) (Fin 2) L)
            (h₁ : IsUnit A₁.det) (h₂ : IsUnit A₂.det),
            A₁ = A₂ → H₀.conj A₁ h₁ = H₀.conj A₂ h₂ := by
        rintro H₀ A₁ _ h₁ h₂ rfl; rfl
      have hG_map_σ : ∀ σ : Gal(L/K),
          G.map σ.toRingHom = G.conj (C_raw σ) (hCraw_unit σ) := by
        intro σ; dsimp only [G, C_raw]
        rw [HomogEndo.map_conj, HomogEndo.map_map]
        have hcomp_K : σ.toRingHom.comp (algebraMap K L) = algebraMap K L := by
          apply RingHom.ext; intro x; exact σ.commutes x
        rw [hcomp_K, HomogEndo.conj_conj]
        apply hconj_eq_of_mat
        rw [← mul_assoc, Matrix.mul_nonsing_inv _ hΨ_unit, one_mul]
      have hβ₁_eq : ∀ σ : Gal(L/K), β₁ σ = (α σ) ^ (d - 1) * (σ Δ₁ / Δ₁) := by
        intro σ
        have hconj_M :
            G₀.conj (M σ) (hM_unit σ) =
              (G.conj (C_raw σ) (hCraw_unit σ)).smul (μ * (α σ) ^ (d - 1)) := by
          have hcongr :
              G₀.conj (M σ) (hM_unit σ) =
                G₀.conj ((α σ) • C_raw σ) (by
                  rw [Matrix.det_smul, Fintype.card_fin]
                  exact (IsUnit.pow _ (Ne.isUnit (hα_ne σ))).mul (hCraw_unit σ)) :=
            hconj_eq_of_mat G₀ _ _ _ _ (hM_eq σ)
          rw [hcongr, HomogEndo.conj_smul_matrix (hα_ne σ) (C_raw σ) (hCraw_unit σ) hd1,
            hG₀_eq, HomogEndo.smul_conj]
          apply HomogEndo.ext; intro i
          dsimp only [G, HomogEndo.smul]
          simp only [MvPolynomial.C_mul, mul_assoc, mul_comm μ]
        have hmap_G₀ :
            σ (G₀.coeffVec p₀) =
              (σ μ) * (G.conj (C_raw σ) (hCraw_unit σ)).coeffVec p₀ := by
          have h1 : σ (G₀.coeffVec p₀) = (G₀.map σ.toRingHom).coeffVec p₀ := rfl
          have h2 : G₀.map σ.toRingHom = (G.map σ.toRingHom).smul (σ μ) := by
            rw [hG₀_eq]; apply HomogEndo.ext; intro i
            simp [G, HomogEndo.map, HomogEndo.smul, map_mul, MvPolynomial.map_C]
          rw [h1, h2, hG_map_σ σ, HomogEndo.coeffVec_smul]; rfl
        have hσ_p0_ne : σ (G₀.coeffVec p₀) ≠ 0 := (map_ne_zero σ.toRingHom).mpr hp₀
        have hGc_ne : (G.conj (C_raw σ) (hCraw_unit σ)).coeffVec p₀ ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hmap_G₀; exact hσ_p0_ne hmap_G₀
        have hσμ_ne : σ μ ≠ 0 := (map_ne_zero σ.toRingHom).mpr hμ_ne
        dsimp only [β₁, Δ₁]
        rw [hconj_M, HomogEndo.coeffVec_smul, Pi.smul_apply, smul_eq_mul, hmap_G₀, map_inv₀]
        field_simp [hGc_ne, hμ_ne, hσμ_ne]
      have hβ₁_ne : ∀ σ : Gal(L/K), β₁ σ ≠ 0 := fun σ => by
        rw [hβ₁_eq σ]
        exact mul_ne_zero (pow_ne_zero _ (hα_ne σ))
          (div_ne_zero ((map_ne_zero σ.toRingHom).mpr hΔ₁_ne) hΔ₁_ne)
      have hβ₁_ht : ∀ σ : Gal(L/K), absoluteLogHeight (β₁ σ) ≤ C_β * X_bnd := by
        intro σ; dsimp only [β₁]
        have h1 := absoluteLogHeight_div_le
          ((G₀.conj (M σ) (hM_unit σ)).coeffVec p₀) (σ (G₀.coeffVec p₀))
        have h2 := absoluteLogHeight_conj_coeffVec_le G₀ hHG₀_nn hG₀_ht'
          (M σ) (hM_unit σ) hHM_nn (hM_ht σ) p₀
        have h3 : absoluteLogHeight (σ (G₀.coeffVec p₀)) ≤ 2 * (nL_max : ℝ) * H_G₀ := by
          have ha : absoluteLogHeight (σ (G₀.coeffVec p₀)) ≤
              2 * (Module.finrank ℚ L : ℝ) * absoluteLogHeight (G₀.coeffVec p₀) :=
            absoluteLogHeight_ringHom_self_le σ.toRingHom (G₀.coeffVec p₀)
          have hb := hG₀_ht' p₀
          have hc : 2 * (Module.finrank ℚ L : ℝ) ≤ 2 * (nL_max : ℝ) := by
            linarith only [hnL_cast_le]
          exact ha.trans (mul_le_mul hc hb (absoluteLogHeight_nonneg _) (by positivity))
        have h2' :
            absoluteLogHeight ((G₀.conj (M σ) (hM_unit σ)).coeffVec p₀) ≤
              K_conj1 * (H_G₀ + K_conjB * H_M) + K_conj0 := by
          refine h2.trans_eq ?_
          dsimp only [K_conj1, K_conjB, K_conj0]; push_cast; norm_num; ring
        have hKB_HM : K_conjB * H_M ≤ K_conjB * (C_M * X_bnd) :=
          mul_le_mul_of_nonneg_left hHM_le (by dsimp only [K_conjB]; positivity)
        have hK1_HM :
            K_conj1 * (H_G₀ + K_conjB * H_M) ≤
              K_conj1 * (C_G * X_bnd + K_conjB * (C_M * X_bnd)) :=
          mul_le_mul_of_nonneg_left (by dsimp only [H_G₀]; linarith only [hKB_HM])
            (by dsimp only [K_conj1]; positivity)
        have hK0_X := le_mul_of_one_le_right hKconj0_nn hX_ge1
        have hβ2_nn : 0 ≤ C_β2 * X_bnd := mul_nonneg hCβ2_nn hX_pos.le
        dsimp only [C_β, C_β1, H_G₀] at *
        linarith only [h1, h2', h3, hK1_HM, hK0_X, hβ2_nn]
      exact ⟨d - 1, hcop1, (Nat.sub_le d 1).trans (le_max_left d n),
        β₁, Δ₁, hβ₁_ne, hΔ₁_ne, hβ₁_ht, hβ₁_eq⟩
    · have hΨP_ne : ∀ r ∈ O, Ψ *ᵥ P_norm r ≠ 0 := by
        intro r _ h0
        have hP0 : P_norm r = 0 := by
          have h1 := congrArg (Ψ⁻¹ *ᵥ ·) h0
          simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΨ_unit] using h1
        exact ne_zero_of_generalLinearPosition hn2 hP_glp r hP0
      obtain ⟨t₀, ht₀⟩ := exists_nat_linForm_p1_ne_zero O (fun r => Ψ *ᵥ P_norm r) hΨP_ne
      let ℓ (r : Fin n) : L := (Ψ *ᵥ P_norm r) 0 + (t₀ : L) * (Ψ *ᵥ P_norm r) 1
      have hℓ_ne : ∀ r ∈ O, ℓ r ≠ 0 := ht₀
      have hj_exists : ∀ s : Fin n, ∃ j : Fin 2, P_norm s j ≠ 0 := by
        intro s
        have hs_ne := ne_zero_of_generalLinearPosition hn2 hP_glp s
        by_contra hall; push Not at hall; exact hs_ne (funext hall)
      let j_idx (s : Fin n) : Fin 2 := (hj_exists s).choose
      have hj_ne : ∀ s : Fin n, P_norm s (j_idx s) ≠ 0 := fun s => (hj_exists s).choose_spec
      let β_O (σ : Gal(L/K)) : L :=
        ∏ r ∈ O,
          ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) /
            (P_norm (ρ σ r) (j_idx (ρ σ r)))
      let Δ_O : L := ∏ r ∈ O, ℓ r
      have hΔO_ne : Δ_O ≠ 0 := Finset.prod_ne_zero_iff.mpr hℓ_ne
      have hβO_eq : ∀ σ : Gal(L/K), β_O σ = (α σ) ^ O.card * (σ Δ_O / Δ_O) := by
        intro σ
        have hterm_eq : ∀ r ∈ O,
            ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) /
              (P_norm (ρ σ r) (j_idx (ρ σ r))) =
              α σ * (σ (ℓ r) / ℓ (ρ σ r)) := by
          intro r hr
          rcases hρ_proj σ r with ⟨cr, hcr⟩
          have hℓ_ρ : ℓ (ρ σ r) = cr.1 * σ (ℓ r) := by
            dsimp only [ℓ]
            have h0 := congrFun hcr 0
            have h1 := congrFun hcr 1
            simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
            rw [h0, h1, map_add, map_mul, map_natCast]; ring
          have hσℓ_ne : σ (ℓ r) ≠ 0 := (map_ne_zero σ.toRingHom).mpr (hℓ_ne r hr)
          have hmul_vec :
              M σ *ᵥ (fun l => σ (P_norm r l)) = (α σ * cr⁻¹.1) • P_norm (ρ σ r) := by
            rw [hM_eq σ, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
            have h1 :
                (σ.toRingHom.mapMatrix Ψ) *ᵥ (fun l => σ (P_norm r l)) =
                  fun j => σ ((Ψ *ᵥ P_norm r) j) := by
              ext j; simp [Matrix.mulVec, dotProduct, map_mul]
            have h2 : (fun j => σ ((Ψ *ᵥ P_norm r) j)) = cr⁻¹.1 • (Ψ *ᵥ P_norm (ρ σ r)) := by
              rw [hcr, smul_smul, Units.inv_mul, one_smul]
            rw [h1, h2, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ hΨ_unit, Matrix.one_mulVec, smul_smul]
          rw [hmul_vec]
          simp only [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val]
          rw [mul_div_cancel_right₀ _ (hj_ne (ρ σ r)), hℓ_ρ]
          field_simp [cr.ne_zero, hσℓ_ne]
        dsimp only [β_O, Δ_O]
        rw [Finset.prod_congr rfl hterm_eq, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_div_distrib, ← map_prod]
        have hperm_prod : (∏ r ∈ O, ℓ (ρ σ r)) = ∏ r ∈ O, ℓ r := by
          refine Finset.prod_bij (fun r _ => ρ σ r)
            (fun r hr => hO_gal σ r hr)
            (fun a _ b _ hab => (ρ σ).injective hab) ?_ (fun _ _ => rfl)
          intro b hb
          have hfin_bij : Finset.image (ρ σ) O = O := by
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
              exact hO_gal σ r hr
            · rw [Finset.card_image_of_injective O (ρ σ).injective]
          have hb_img : b ∈ Finset.image (ρ σ) O := by rwa [hfin_bij]
          rcases Finset.mem_image.mp hb_img with ⟨a, ha, rfl⟩
          exact ⟨a, ha, rfl⟩
        rw [hperm_prod]
      have hβO_ne : ∀ σ : Gal(L/K), β_O σ ≠ 0 := fun σ => by
        rw [hβO_eq σ]
        exact mul_ne_zero (pow_ne_zero _ (hα_ne σ))
          (div_ne_zero ((map_ne_zero σ.toRingHom).mpr hΔO_ne) hΔO_ne)
      have hβO_ht : ∀ σ : Gal(L/K), absoluteLogHeight (β_O σ) ≤ C_β * X_bnd := by
        intro σ; dsimp only [β_O]
        have hprod := absoluteLogHeight_finset_prod_le O
          (fun r => ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) /
            (P_norm (ρ σ r) (j_idx (ρ σ r))))
        have hfactor_le : ∀ r ∈ O,
            absoluteLogHeight
                (((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) /
                  (P_norm (ρ σ r) (j_idx (ρ σ r)))) ≤
              Real.log 2 + 2 * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P := by
          intro r _
          have hd1_le := absoluteLogHeight_div_le
            ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r)))
            (P_norm (ρ σ r) (j_idx (ρ σ r)))
          have hden_le : absoluteLogHeight (P_norm (ρ σ r) (j_idx (ρ σ r))) ≤ H_P :=
            hP_ht (ρ σ r) (j_idx (ρ σ r))
          have hnum_le :
              absoluteLogHeight ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) ≤
                Real.log 2 + 2 * (H_M + 2 * (nL_max : ℝ) * H_P) := by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            have hs := absoluteLogHeight_add_le
              (M σ (j_idx (ρ σ r)) 0 * σ (P_norm r 0))
              (M σ (j_idx (ρ σ r)) 1 * σ (P_norm r 1))
            have hl_le : ∀ l : Fin 2,
                absoluteLogHeight (M σ (j_idx (ρ σ r)) l * σ (P_norm r l)) ≤
                  H_M + 2 * (nL_max : ℝ) * H_P := by
              intro l
              have hm1 := absoluteLogHeight_mul_le (M σ (j_idx (ρ σ r)) l) (σ (P_norm r l))
              have hm2 := hM_ht σ (j_idx (ρ σ r)) l
              have ha : absoluteLogHeight (σ (P_norm r l)) ≤
                  2 * (Module.finrank ℚ L : ℝ) * absoluteLogHeight (P_norm r l) :=
                absoluteLogHeight_ringHom_self_le σ.toRingHom (P_norm r l)
              have hb : absoluteLogHeight (P_norm r l) ≤ H_P := hP_ht r l
              have hc : 2 * (Module.finrank ℚ L : ℝ) ≤ 2 * (nL_max : ℝ) := by
                linarith only [hnL_cast_le]
              have hm3 : absoluteLogHeight (σ (P_norm r l)) ≤ 2 * (nL_max : ℝ) * H_P :=
                ha.trans (mul_le_mul hc hb (absoluteLogHeight_nonneg _) (by positivity))
              linarith only [hm1, hm2, hm3]
            have h0 := hl_le 0
            have h1 := hl_le 1
            linarith only [hs, h0, h1]
          linarith only [hd1_le, hden_le, hnum_le]
        have hO_card_le : (O.card : ℝ) ≤ (n : ℝ) := by
          have h1 : O.card ≤ Fintype.card (Fin n) := Finset.card_le_univ O
          rw [Fintype.card_fin] at h1; exact_mod_cast h1
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hsum_O :
            absoluteLogHeight (∏ r ∈ O,
              ((M σ *ᵥ (fun l => σ (P_norm r l))) (j_idx (ρ σ r))) /
                (P_norm (ρ σ r) (j_idx (ρ σ r)))) ≤
              (n : ℝ) * (Real.log 2 + 2 * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P) := by
          calc
            absoluteLogHeight _
              ≤ ∑ _r ∈ O, (Real.log 2 + 2 * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P) :=
                hprod.trans (Finset.sum_le_sum hfactor_le)
            _ = (O.card : ℝ) * (Real.log 2 + 2 * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) * (Real.log 2 + 2 * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P) :=
                mul_le_mul_of_nonneg_right hO_card_le (by positivity)
        have h1 : 2 * H_M ≤ 2 * (C_M * X_bnd) :=
          mul_le_mul_of_nonneg_left hHM_le (by norm_num)
        have hlog2_X := le_mul_of_one_le_right hlog2_nn hX_ge1
        have h2 :
            Real.log 2 + 2 * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P ≤
              (Real.log 2 + 2 * (C_M + 2 * (nL_max : ℝ) * C_frame) + C_frame) * X_bnd := by
          have hr :
              (Real.log 2 + 2 * (C_M + 2 * (nL_max : ℝ) * C_frame) + C_frame) * X_bnd -
                (Real.log 2 + 2 * (H_M + 2 * (nL_max : ℝ) * H_P) + H_P) =
              (Real.log 2 * X_bnd - Real.log 2) + (2 * (C_M * X_bnd) - 2 * H_M) := by
            dsimp only [H_P]; ring
          linarith only [hr, h1, hlog2_X]
        have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
        have hβ1_nn : 0 ≤ C_β1 * X_bnd := mul_nonneg hCβ1_nn hX_pos.le
        dsimp only [C_β, C_β2]
        linarith only [hsum_O, h3, hβ1_nn]
      have hO_le : O.card ≤ max d n := by
        have h1 : O.card ≤ Fintype.card (Fin n) := Finset.card_le_univ O
        rw [Fintype.card_fin] at h1; exact h1.trans (le_max_right d n)
      exact ⟨O.card, hcop2, hO_le, β_O, Δ_O, hβO_ne, hΔO_ne, hβO_ht, hβO_eq⟩
  obtain ⟨k₀, hk_cop, hk_le, β, Δ, hβ_ne, hΔ_ne, hβ_ht, hβ_eq⟩ := hbezout_data
  -- Step 3: `bezout_hilbert90_gl_descent` + height bound on `B`
  have hHβ_nn : 0 ≤ C_β * X_bnd := mul_nonneg hCβ_nn hX_pos.le
  obtain ⟨A_K, B, Λ_inv, hAK_unit, hB_unit, hΛ_inv_ne, hAK_map, hB_ht_raw⟩ :=
    bezout_hilbert90_gl_descent (N := 1) K L hk_cop Ψ hΨ_unit M α hα_ne hM_eq hHM_nn hM_ht
      β hβ_ne hHβ_nn hβ_ht Δ hΔ_ne hβ_eq
  have hB_ht : ∀ i j, absoluteLogHeight (B i j) ≤ C_B * X_bnd := by
    intro i j
    have hraw := hB_ht_raw i j
    have hk_mem : k₀ ∈ Finset.range (max d n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
    have hgcd_le :
        ((Nat.gcdA k₀ 2).natAbs : ℝ) + ((Nat.gcdB k₀ 2).natAbs : ℝ) ≤ K_bez := by
      have hs := Finset.single_le_sum
        (f := fun k => ((Nat.gcdA k 2).natAbs : ℝ) + ((Nat.gcdB k 2).natAbs : ℝ))
        (fun _ _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hk_mem
      dsimp only [K_bez]; linarith only [hs]
    have hu_nn : 0 ≤ ((Nat.gcdA k₀ 2).natAbs : ℝ) := Nat.cast_nonneg _
    have hv_nn : 0 ≤ ((Nat.gcdB k₀ 2).natAbs : ℝ) := Nat.cast_nonneg _
    have hu_le : ((Nat.gcdA k₀ 2).natAbs : ℝ) ≤ K_bez := by linarith only [hgcd_le, hv_nn]
    have hv_le : ((Nat.gcdB k₀ 2).natAbs : ℝ) ≤ K_bez := by linarith only [hgcd_le, hu_nn]
    have hHc_le :
        ((Nat.gcdA k₀ 2).natAbs : ℝ) * (C_β * X_bnd) +
          ((Nat.gcdB k₀ 2).natAbs : ℝ) *
            (((1 + 1).factorial : ℝ) * ((1 + 1 : ℕ) : ℝ) * H_M +
              Real.log ((1 + 1).factorial : ℝ)) + H_M ≤
          C_Hc * X_bnd := by
      have h1 : ((Nat.gcdA k₀ 2).natAbs : ℝ) * (C_β * X_bnd) ≤ K_bez * (C_β * X_bnd) :=
        mul_le_mul_of_nonneg_right hu_le hHβ_nn
      have hBM_X := le_mul_of_one_le_right hBM_nn hX_ge1
      have hdetM_le :
          ((2).factorial : ℝ) * (2 : ℝ) * H_M + B_M ≤
            (((2).factorial : ℝ) * (2 : ℝ) * C_M + B_M) * X_bnd := by
        have hm := mul_le_mul_of_nonneg_left hHM_le
          (by positivity : 0 ≤ ((2).factorial : ℝ) * (2 : ℝ))
        linarith only [hm, hBM_X]
      have h2 := mul_le_mul hv_le hdetM_le (by positivity) hK_bez_pos.le
      have hlhs_eq :
          ((Nat.gcdA k₀ 2).natAbs : ℝ) * (C_β * X_bnd) +
            ((Nat.gcdB k₀ 2).natAbs : ℝ) *
              (((1 + 1).factorial : ℝ) * ((1 + 1 : ℕ) : ℝ) * H_M +
                Real.log ((1 + 1).factorial : ℝ)) + H_M =
          ((Nat.gcdA k₀ 2).natAbs : ℝ) * (C_β * X_bnd) +
            ((Nat.gcdB k₀ 2).natAbs : ℝ) *
              (((2).factorial : ℝ) * (2 : ℝ) * H_M + B_M) + H_M := by
        dsimp only [B_M]; push_cast; norm_num
      have hrhs_eq :
          C_Hc * X_bnd =
            K_bez * (C_β * X_bnd) +
              K_bez * ((((2).factorial : ℝ) * (2 : ℝ) * C_M + B_M) * X_bnd) +
              C_M * X_bnd := by
        dsimp only [C_Hc]; ring
      rw [hlhs_eq, hrhs_eq]
      linarith only [h1, h2, hHM_le]
    have hDL_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
      rw [← Int.cast_abs]; exact_mod_cast h1
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt |(NumberField.discr L : ℝ)| :=
      Real.one_le_sqrt.mpr hDL_ge1
    have hsqrt_pos : 0 < Real.sqrt |(NumberField.discr L : ℝ)| := zero_lt_one.trans_le hsqrt_ge1
    have harg_le :
        4 * ((Module.finrank ℚ L : ℝ) + 2) *
            (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4 ≤
          (4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max + 4) *
            Real.sqrt |(NumberField.discr L : ℝ)| := by
      have h1 :
          4 * ((Module.finrank ℚ L : ℝ) + 2) * (6 : ℝ) ^ (Module.finrank ℚ L) ≤
            4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max :=
        mul_le_mul (by linarith only [hnL_cast_le]) (pow_le_pow_right₀ (by norm_num) hnL_le)
          (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
      have h4 := le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 4) hsqrt_ge1
      linarith only [h2, h4]
    have hlog_sqrt_le :
        Real.log (Real.sqrt |(NumberField.discr L : ℝ)|) ≤
          ((n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) +
            (n.factorial : ℝ) + (n.factorial : ℝ)) * X_bnd := by
      have hDL_bound :
          |(NumberField.discr L : ℝ)| ≤
            (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) *
              D_K ^ n.factorial * N_S ^ (n.factorial - 1) := by
        have h1 :
            (Module.finrank K L : ℝ) ^ (Module.finrank K L * (Module.finrank ℚ L) ^ 2) ≤
              (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdeg_KL) _).trans
            (pow_le_pow_right₀ (by exact_mod_cast Nat.factorial_pos n)
              (Nat.mul_le_mul hdeg_KL (Nat.pow_le_pow_left hnL_le 2)))
        have h2 : D_K ^ (Module.finrank K L) ≤ D_K ^ n.factorial :=
          pow_le_pow_right₀ hDK_ge1 hdeg_KL
        have h3 : N_S ^ (Module.finrank K L - 1) ≤ N_S ^ (n.factorial - 1) :=
          pow_le_pow_right₀ hNS_ge1 (Nat.sub_le_sub_right hdeg_KL 1)
        exact hdiscr_L.trans
          (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
            (by positivity) (by positivity))
      have hlog_DL :
          Real.log |(NumberField.discr L : ℝ)| ≤
            (n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) +
              (n.factorial : ℝ) * Real.log D_K +
              ((n.factorial - 1 : ℕ) : ℝ) * Real.log N_S := by
        have hle := Real.log_le_log (zero_lt_one.trans_le hDL_ge1) hDL_bound
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow] at hle
        push_cast at hle; linarith only [hle]
      have hlog_DK_le : Real.log D_K ≤ X_bnd := by
        have h1 : Real.log D_K ≤ D_K := by
          have hs := Real.log_le_sub_one_of_pos hDK_pos; linarith only [hs]
        have h2 : D_K ≤ D_K ^ ((n.factorial : ℝ) + ε) := by
          conv_lhs => rw [← Real.rpow_one D_K]
          refine Real.rpow_le_rpow_of_exponent_le hDK_ge1 ?_
          have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
          linarith only [hf, hε]
        have h3 : D_K ^ ((n.factorial : ℝ) + ε) ≤ X_bnd :=
          le_mul_of_one_le_right (Real.rpow_nonneg hDK_pos.le _)
            (Real.one_le_rpow hNS_ge1 (by positivity))
        linarith only [h1, h2, h3]
      have hlog_NS_le : Real.log N_S ≤ X_bnd := by
        have h1 : Real.log N_S ≤ N_S := by
          have hs := Real.log_le_sub_one_of_pos hNS_pos; linarith only [hs]
        have h2 : N_S ≤ N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) := by
          conv_lhs => rw [← Real.rpow_one N_S]
          refine Real.rpow_le_rpow_of_exponent_le hNS_ge1 ?_
          have hnfac6 : 6 ≤ n.factorial := by
            calc 6 = (3).factorial := by decide
              _ ≤ n.factorial := Nat.factorial_le hn
          have hsub : (1 : ℝ) ≤ ((n.factorial - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ n.factorial - 1)
          linarith only [hsub, hε]
        have h3 : N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) ≤ X_bnd :=
          le_mul_of_one_le_left (Real.rpow_nonneg hNS_pos.le _)
            (Real.one_le_rpow hDK_ge1 (by positivity))
        linarith only [h1, h2, h3]
      have hsqrt_log :
          Real.log (Real.sqrt |(NumberField.discr L : ℝ)|) ≤
            Real.log |(NumberField.discr L : ℝ)| := by
        have hDL_nn : (0 : ℝ) ≤ |(NumberField.discr L : ℝ)| := zero_le_one.trans hDL_ge1
        have hsq : Real.sqrt |(NumberField.discr L : ℝ)| ≤ |(NumberField.discr L : ℝ)| := by
          conv_rhs => rw [← Real.sqrt_sq hDL_nn]
          exact Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_right hDL_nn hDL_ge1)
        exact Real.log_le_log hsqrt_pos hsq
      have hsub_le : ((n.factorial - 1 : ℕ) : ℝ) ≤ (n.factorial : ℝ) := by
        exact_mod_cast Nat.sub_le n.factorial 1
      have hns_term :
          ((n.factorial - 1 : ℕ) : ℝ) * Real.log N_S ≤ (n.factorial : ℝ) * X_bnd :=
        (mul_le_mul_of_nonneg_right hsub_le (Real.log_nonneg hNS_ge1)).trans
          (mul_le_mul_of_nonneg_left hlog_NS_le (Nat.cast_nonneg _))
      have hdk_term : (n.factorial : ℝ) * Real.log D_K ≤ (n.factorial : ℝ) * X_bnd :=
        mul_le_mul_of_nonneg_left hlog_DK_le (Nat.cast_nonneg _)
      have hconst_nn :
          0 ≤ (n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) := by
        have : 0 ≤ Real.log (n.factorial : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
        positivity
      have hconst_X := le_mul_of_one_le_right hconst_nn hX_ge1
      linarith only [hsqrt_log, hlog_DL, hdk_term, hns_term, hconst_X]
    have hlog_full :
        Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
          (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) ≤
          P_serre_log * X_bnd := by
      have hle1 := Real.log_le_log (by positivity) harg_le
      rw [Real.log_mul (by positivity) hsqrt_pos.ne'] at hle1
      have hc_nn : 0 ≤ Real.log (4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max + 4) :=
        Real.log_nonneg (by
          have h0 : 0 ≤ 4 * ((nL_max : ℝ) + 2) * (6 : ℝ) ^ nL_max := by positivity
          linarith only [h0])
      have hc_X := le_mul_of_one_le_right hc_nn hX_ge1
      dsimp only [P_serre_log]
      linarith only [hle1, hlog_sqrt_le, hc_X]
    have hnL_pos : 1 ≤ Module.finrank ℚ L := finrank_rat_pos L
    have hlog_nL_le : Real.log (Module.finrank ℚ L : ℝ) ≤ Real.log (nL_max : ℝ) :=
      Real.log_le_log (by exact_mod_cast hnL_pos) hnL_cast_le
    have hterm1 :
        (Module.finrank ℚ L : ℝ) ^ 3 *
          Real.log (4 * ((Module.finrank ℚ L : ℝ) + 2) *
            (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| + 4) ≤
          (nL_max : ℝ) ^ 3 * (P_serre_log * X_bnd) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnL_cast_le 3) hlog_full
        (Real.log_nonneg (by
          have h0 : 0 ≤ 4 * ((Module.finrank ℚ L : ℝ) + 2) *
              (6 : ℝ) ^ (Module.finrank ℚ L) * Real.sqrt |(NumberField.discr L : ℝ)| := by
            positivity
          linarith only [h0])) (by positivity)
    have hterm2 := mul_le_mul hnL_cast_le hHc_le (by positivity) (by positivity)
    have hterm3 :
        (Module.finrank ℚ L : ℝ) ^ 2 * Real.log (((1 : ℕ) : ℝ) + 2) ≤
          (nL_max : ℝ) ^ 2 * Real.log 3 := by
      have h12 : (((1 : ℕ) : ℝ) + 2) = 3 := by norm_num
      rw [h12]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hnL_cast_le 2)
        (Real.log_nonneg (by norm_num))
    have hterm4 :
        ((Module.finrank ℚ L : ℝ) + 1) * Real.log (Module.finrank ℚ L : ℝ) ≤
          ((nL_max : ℝ) + 1) * Real.log (nL_max : ℝ) :=
      mul_le_mul (by linarith only [hnL_cast_le]) hlog_nL_le
        (Real.log_nonneg (by exact_mod_cast hnL_pos)) (by positivity)
    have htail_nn :
        0 ≤ (nL_max : ℝ) ^ 2 * Real.log 3 +
          ((nL_max : ℝ) + 1) * Real.log (nL_max : ℝ) + 2 := by
      have : 0 ≤ Real.log (nL_max : ℝ) := Real.log_nonneg (by exact_mod_cast hnL_max_pos)
      have : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
      positivity
    have htail_X := le_mul_of_one_le_right htail_nn hX_ge1
    have hCB_eq :
        C_B * X_bnd =
          (nL_max : ℝ) ^ 3 * (P_serre_log * X_bnd) +
            (nL_max : ℝ) * (C_Hc * X_bnd) +
            ((nL_max : ℝ) ^ 2 * Real.log 3 +
              ((nL_max : ℝ) + 1) * Real.log (nL_max : ℝ) + 2) * X_bnd := by
      dsimp only [C_B]; ring
    rw [hCB_eq]
    linarith only [hraw, hterm1, hterm2, hterm3, hterm4, htail_X]
  -- Step 4: Descend ratios of `F_K' := F.conj A_K` vs `H_conj := G₀.conj B` and Minkowski-scale
  let F_K' : HomogEndo K 1 d := F.conj A_K hAK_unit
  let H_conj : HomogEndo L 1 d := G₀.conj B hB_unit
  have hFK'_map :
      F_K'.map (algebraMap K L) = H_conj.smul (Λ_inv ^ (d - 1) * μ⁻¹) := by
    dsimp only [F_K', H_conj]
    have hΨΛ_unit : IsUnit (Λ_inv • Ψ).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact (IsUnit.pow _ (Ne.isUnit hΛ_inv_ne)).mul hΨ_unit
    have hcongr_AK :
        (F.map (algebraMap K L)).conj ((algebraMap K L).mapMatrix A_K)
          (by rw [← RingHom.map_det]; exact hAK_unit.map (algebraMap K L)) =
        (F.map (algebraMap K L)).conj ((Λ_inv • Ψ) * B)
          (by rw [Matrix.det_mul]; exact hΨΛ_unit.mul hB_unit) := by
      exact (show ∀ (M₁ M₂ : Matrix (Fin 2) (Fin 2) L) (h₁ : IsUnit M₁.det) (h₂ : IsUnit M₂.det),
        M₁ = M₂ → (F.map (algebraMap K L)).conj M₁ h₁ = (F.map (algebraMap K L)).conj M₂ h₂ from by
          rintro _ _ _ _ rfl; rfl) _ _ _ _ hAK_map
    rw [HomogEndo.map_conj, hcongr_AK, ← HomogEndo.conj_conj (Λ_inv • Ψ) B hΨΛ_unit hB_unit,
      HomogEndo.conj_smul_matrix hΛ_inv_ne Ψ hΨ_unit hd1, HomogEndo.smul_conj,
      hG₀_eq, HomogEndo.smul_conj]
    change ((G.conj B hB_unit).smul (Λ_inv ^ (d - 1))) =
      ((G.conj B hB_unit).smul μ).smul (Λ_inv ^ (d - 1) * μ⁻¹)
    apply HomogEndo.ext; intro i
    simp only [HomogEndo.smul, ← mul_assoc, ← MvPolynomial.C_mul]
    congr 2; field_simp [hμ_ne]
  have hscale_ne : Λ_inv ^ (d - 1) * μ⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hΛ_inv_ne) (inv_ne_zero hμ_ne)
  have hFK'_res : homogResultant F_K' ≠ 0 :=
    (homogResultant_conj_ne_zero_iff hd1 F A_K hAK_unit).mpr hF_res
  have hFK'_ne : F_K'.coeffVec ≠ 0 :=
    coeffVec_ne_zero_of_homogResultant_ne_zero hd1 hFK'_res
  have hex_q0 : ∃ q₀ : Fin 2 × MonomIdx 1 d, F_K'.coeffVec q₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hFK'_ne (funext hall)
  obtain ⟨q₀, hq₀⟩ := hex_q0
  have hHconj_ht : ∀ p, absoluteLogHeight (H_conj.coeffVec p) ≤ C_Hconj * X_bnd := by
    intro p
    have hCB_X_nn : 0 ≤ C_B * X_bnd := mul_nonneg hCB_nn hX_pos.le
    have h1 := absoluteLogHeight_conj_coeffVec_le G₀ hHG₀_nn hG₀_ht' B hB_unit hCB_X_nn hB_ht p
    have h1' :
        absoluteLogHeight (H_conj.coeffVec p) ≤
          K_conj1 * (C_G + K_conjB * C_B) * X_bnd + K_conj0 := by
      refine h1.trans_eq ?_
      dsimp only [H_G₀, K_conj1, K_conjB, K_conj0]; push_cast; norm_num; ring
    have hK0_X := le_mul_of_one_le_right hKconj0_nn hX_ge1
    have hr : C_Hconj * X_bnd = K_conj1 * (C_G + K_conjB * C_B) * X_bnd + K_conj0 * X_bnd := by
      dsimp only [C_Hconj]; ring
    rw [hr]
    linarith only [h1', hK0_X]
  let x_rat : Fin 2 × MonomIdx 1 d → K := fun p => F_K'.coeffVec p / F_K'.coeffVec q₀
  have hx_rat_ht : ∀ p,
      absoluteLogHeight (x_rat p) ≤ 4 * (nL_max : ℝ) * (C_Hconj * X_bnd) := by
    intro p
    have hbc := absoluteLogHeight_le_baseChange (L := L) (x_rat p)
    have hmap_rat :
        algebraMap K L (x_rat p) = H_conj.coeffVec p / H_conj.coeffVec q₀ := by
      dsimp only [x_rat]; rw [map_div₀]
      have hp := congrFun (congrArg HomogEndo.coeffVec hFK'_map) p
      have hq := congrFun (congrArg HomogEndo.coeffVec hFK'_map) q₀
      simp only [HomogEndo.coeffVec_map, HomogEndo.coeffVec_smul, Pi.smul_apply,
        smul_eq_mul] at hp hq
      have hHc_q0_ne : H_conj.coeffVec q₀ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq
        exact hq₀ ((algebraMap K L).injective (hq.trans (map_zero _).symm))
      rw [hp, hq]; field_simp [hscale_ne, hHc_q0_ne]
    rw [hmap_rat] at hbc
    have hdiv := absoluteLogHeight_div_le (H_conj.coeffVec p) (H_conj.coeffVec q₀)
    have hp1 := hHconj_ht p
    have hq1 := hHconj_ht q₀
    have hsum2 : absoluteLogHeight (H_conj.coeffVec p / H_conj.coeffVec q₀) ≤
        2 * (C_Hconj * X_bnd) := by linarith only [hdiv, hp1, hq1]
    calc
      absoluteLogHeight (x_rat p)
        ≤ 2 * (Module.finrank ℚ L : ℝ) *
            absoluteLogHeight (H_conj.coeffVec p / H_conj.coeffVec q₀) := hbc
      _ ≤ (2 * (nL_max : ℝ)) * (2 * (C_Hconj * X_bnd)) :=
          mul_le_mul (by linarith only [hnL_cast_le]) hsum2 (absoluteLogHeight_nonneg _)
            (by positivity)
      _ = 4 * (nL_max : ℝ) * (C_Hconj * X_bnd) := by ring
  have : Nonempty (Fin 2 × MonomIdx 1 d) :=
    ⟨(0, ⟨Finsupp.single 0 d, by simp [Finsupp.degree_single]⟩)⟩
  obtain ⟨lam, hlam_ne, hlam_int, hlam_ht⟩ :=
    exists_integral_projective_scale_height_le x_rat
  let s_scale : K := lam / F_K'.coeffVec q₀
  have hs_ne : s_scale ≠ 0 := div_ne_zero hlam_ne hq₀
  let F_int : HomogEndo K 1 d := F_K'.smul s_scale
  have hFint_coeff : ∀ p, F_int.coeffVec p = lam * x_rat p := by
    intro p; dsimp only [F_int, s_scale, x_rat]
    rw [HomogEndo.coeffVec_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hproj : HomogEndo.ProjEquiv (F.conj A_K hAK_unit) F_int :=
    ⟨Units.mk0 s_scale hs_ne, fun _ => rfl⟩
  have hpgl : HomogEndo.PGLConjEquiv F F_int := ⟨A_K, hAK_unit, hproj⟩
  have hFint_res : homogResultant F_int ≠ 0 :=
    (homogResultant_pglConjEquiv_ne_zero_iff hd1 hpgl).mp hF_res
  have hint_all : ∀ p : Fin 2 × MonomIdx 1 d, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1 := by
    intro p v; rw [hFint_coeff p]; exact hlam_int p v
  have hcoeff_ht : ∀ p : Fin 2 × MonomIdx 1 d,
      absoluteLogHeight (F_int.coeffVec p) ≤ C_coeff * X_bnd := by
    intro p
    rw [hFint_coeff p]
    have h1 := hlam_ht p
    rw [← hDK_eq] at h1
    have hnK_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast finrank_rat_pos K
    have hlogDK_div : Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ X_bnd := by
      have ha : Real.log D_K / (2 * (Module.finrank ℚ K : ℝ)) ≤ Real.log D_K :=
        div_le_self (Real.log_nonneg hDK_ge1) (by linarith only [hnK_ge1])
      have hb : Real.log D_K ≤ D_K := by
        have hs := Real.log_le_sub_one_of_pos hDK_pos; linarith only [hs]
      have hc : D_K ≤ D_K ^ ((n.factorial : ℝ) + ε) := by
        conv_lhs => rw [← Real.rpow_one D_K]
        refine Real.rpow_le_rpow_of_exponent_le hDK_ge1 ?_
        have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        linarith only [hf, hε]
      have hd_x : D_K ^ ((n.factorial : ℝ) + ε) ≤ X_bnd :=
        le_mul_of_one_le_right (Real.rpow_nonneg hDK_pos.le _)
          (Real.one_le_rpow hNS_ge1 (by positivity))
      linarith only [ha, hb, hc, hd_x]
    have hcard_eq : (Fintype.card (Fin 2 × MonomIdx 1 d) : ℝ) = (M_dim : ℝ) := by
      rw [card_fin_two_prod_monomIdx_one d]
    have hsum_rat :
        (∑ j : Fin 2 × MonomIdx 1 d, absoluteLogHeight (x_rat j)) ≤
          (M_dim : ℝ) * (4 * (nL_max : ℝ) * (C_Hconj * X_bnd)) := by
      calc
        (∑ j : Fin 2 × MonomIdx 1 d, absoluteLogHeight (x_rat j))
          ≤ ∑ _j : Fin 2 × MonomIdx 1 d, (4 * (nL_max : ℝ) * (C_Hconj * X_bnd)) :=
            Finset.sum_le_sum fun j _ => hx_rat_ht j
        _ = (Fintype.card (Fin 2 × MonomIdx 1 d) : ℝ) *
              (4 * (nL_max : ℝ) * (C_Hconj * X_bnd)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (M_dim : ℝ) * (4 * (nL_max : ℝ) * (C_Hconj * X_bnd)) := by rw [hcard_eq]
    have hlog3_X := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)) hX_ge1
    have hstep1 :
        absoluteLogHeight (lam * x_rat p) ≤
          Real.log 3 + X_bnd +
            2 * ((M_dim : ℝ) * (4 * (nL_max : ℝ) * (C_Hconj * X_bnd))) :=
      h1.trans (add_le_add (add_le_add le_rfl hlogDK_div)
        (mul_le_mul_of_nonneg_left hsum_rat (by norm_num)))
    have hring :
        C_coeff * X_bnd =
          Real.log 3 * X_bnd + X_bnd +
            2 * ((M_dim : ℝ) * (4 * (nL_max : ℝ) * (C_Hconj * X_bnd))) + X_bnd := by
      dsimp only [C_coeff]; ring
    refine hstep1.trans ?_
    rw [hring]
    exact le_add_of_le_of_nonneg
      (add_le_add (add_le_add hlog3_X le_rfl) le_rfl) hX_pos.le
  have hCcoeff_X_nn : 0 ≤ C_coeff * X_bnd := mul_nonneg hCcoeff_pos.le hX_pos.le
  have hCres_ge_coeff : C_coeff * X_bnd ≤ C_res * X_bnd := by
    have hlog_2d_nn : 0 ≤ Real.log ((2 * d).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    have hprod_nn : 0 ≤ ((2 * d).factorial : ℝ) * ((2 * d : ℕ) : ℝ) * C_coeff :=
      mul_nonneg (by positivity) hCcoeff_pos.le
    refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
    change C_coeff ≤
      C_coeff + (((2 * d).factorial : ℝ) * ((2 * d : ℕ) : ℝ) * C_coeff +
        Real.log ((2 * d).factorial : ℝ)) + 1
    linarith only [hlog_2d_nn, hprod_nn]
  have hmin_res_le :
      dynamicalLogMinResultant hd1 F hF_res ≤ C_res * X_bnd := by
    have h1 := dynamicalLogMinResultant_le_absoluteLogHeight_homogResultant
      hd1 hF_res hpgl hint_all
    have h2 := absoluteLogHeight_homogResultant_le F_int hCcoeff_X_nn hcoeff_ht
    have hlog_2d_nn : 0 ≤ Real.log ((2 * d).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    have hlog_X := le_mul_of_one_le_right hlog_2d_nn hX_ge1
    have hring :
        C_res * X_bnd -
          (((2 * d).factorial : ℝ) * ((2 * d : ℕ) : ℝ) * (C_coeff * X_bnd) +
            Real.log ((2 * d).factorial : ℝ)) =
        C_coeff * X_bnd +
          (Real.log ((2 * d).factorial : ℝ) * X_bnd - Real.log ((2 * d).factorial : ℝ)) +
          X_bnd := by
      dsimp only [C_res]; ring
    linarith only [h1, h2, hring, hCcoeff_X_nn, hlog_X, hX_pos]
  exact ⟨A_K, hAK_unit, F_int, hFint_res, hproj, hint_all,
    fun p => (hcoeff_ht p).trans hCres_ge_coeff, hmin_res_le⟩

/-- **Effective Portrait & Differential Good Reduction Shafarevich and Minimal Dynamical Resultant Bound on $\mathbb{P}^1_K$**:
Let $d \ge 2$, $n \ge 3$, $d_{\max} \ge 0$, and $\varepsilon > 0$. There exists an explicit
positive constant $C_{\mathrm{res}}(d, n, d_{\max}, \varepsilon) > 0$, independent of the class
number, regulator, and auxiliary ramified source count $m$, such that for every number field $K$
of degree $[K : \mathbb{Q}] \le d_{\max}$, every finite set of places $S$ of $K$, every finite
Galois extension $E / K$, every genuine degree-$d$ rational map $F$ on $\mathbb{P}^1_K$
(`homogResultant F ≠ 0`), and every Galois-invariant configuration
$Q : \mathrm{Fin}\, n \to \mathrm{Fin}\, 2 \to E$ in general linear position with linear good
reduction outside $S$:
- if $F$ maps $Q_{\mathrm{src}(a)}$ to $Q_{\mathrm{tgt}(a)}$ with local multiplicity at least
  $\mathrm{mult}(a)$ for $a : \mathrm{Fin}\, m$ and $\sum_{a : \mathrm{Fin}\, m} \mathrm{mult}(a) \ge 2d + 1$
  (which holds automatically both for any $(2d + 1)$-point portrait with $\mathrm{mult}(a) = 1$
  and for Differential Good Reduction outside $S$ with $m = |\mathrm{Crit}(F)| \ge 3$ and
  $n = |\mathcal{R}(F)| \le 4d - 4$ by Riemann–Hurwitz), and
- either $2 \mid d$ (`Nat.Coprime (d - 1) 2`) or $Q$ admits an odd-cardinality Galois-stable
  sub-configuration $O$ (`Nat.Coprime O.card 2`),

then there exist $A_K \in \mathrm{GL}_2(K)$ and an $\mathcal{O}_K$-integral model $F_{\mathrm{int}}$
projectively equivalent to $A_K^{-1} \circ F \circ A_K$ with `homogResultant F_int ≠ 0` such that
both every coefficient height $h(F_{\mathrm{int}, p})$ and Silverman's logarithmic minimal
dynamical resultant `dynamicalLogMinResultant` satisfy
$$\max\!\big(h(F_{\mathrm{int}, p}),\; \mathrm{dynamicalLogMinResultant}(F)\big) \le
  C_{\mathrm{res}} \cdot |\mathrm{discr}(K)|^{n! + \varepsilon}
    \cdot \left(\prod_{v \in S} N(v)\right)^{n! - 1 + \varepsilon}.$$ -/
theorem portrait_and_differential_good_reduction_effective_shafarevich_and_minimal_resultant
    {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_res : ℝ, 0 < C_res ∧
      ∀ {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
        [Algebra K E] [IsGalois K E],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (F : HomogEndo K 1 d)
          (hF_res : homogResultant F ≠ 0)
          (Q : Fin n → Fin 2 → E)
          (hQ_glp : FamilyInGeneralLinearPosition Q)
          (hQ_gal : IsGaloisInvariantProjectiveFamily K Q)
          (_hQ_good : HasLinearGoodReductionOutside K S Q)
          {m : ℕ} (src : Fin m ↪ Fin n) (tgt : Fin m → Fin n) (mult : Fin m → ℕ)
          (_hmult_sum : 2 * d + 1 ≤ ∑ a : Fin m, mult a)
          (_hF_mult : ∀ a : Fin m,
            HasLocalMultiplicityAt (F.map (algebraMap K E)) (Q (src a)) (Q (tgt a)) (mult a))
          (_h_bezout : Nat.Coprime (d - 1) 2 ∨
            ∃ O : Finset (Fin n),
              (∀ σ_E : Gal(E/K), ∀ r ∈ O,
                galPermHom le_rfl (by omega) hQ_glp hQ_gal σ_E r ∈ O) ∧
              Nat.Coprime O.card 2),
          ∃ (A_K : Matrix (Fin 2) (Fin 2) K) (hAK : IsUnit A_K.det)
            (F_int : HomogEndo K 1 d),
            homogResultant F_int ≠ 0 ∧
            HomogEndo.ProjEquiv (F.conj A_K hAK) F_int ∧
            (∀ p : Fin 2 × MonomIdx 1 d, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) ∧
            (∀ p : Fin 2 × MonomIdx 1 d,
              absoluteLogHeight (F_int.coeffVec p) ≤
                C_res * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                    (((n.factorial - 1 : ℕ) : ℝ) + ε)) ∧
            dynamicalLogMinResultant (by omega) F hF_res ≤
              C_res * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                  (((n.factorial - 1 : ℕ) : ℝ) + ε) := by
  obtain ⟨C_frame, hC_frame_pos, hframe⟩ :=
    exists_galois_field_of_definition_and_normalized_frame_bound (N := 1) le_rfl hn d_max hε
  obtain ⟨C_res, hCres_pos, hdescent⟩ :=
    p1_ramified_jet_galois_descent hd hn d_max hε hC_frame_pos
  refine ⟨C_res, hCres_pos, ?_⟩
  intro K E _ _ _ _ _ _ hdeg_K S F hF_res Q hQ_glp hQ_gal hQ_good
    m src tgt mult hmult_sum hF_mult h_bezout
  let φ_perm := galPermHom le_rfl (by omega : 1 + 1 ≤ n) hQ_glp hQ_gal
  let H : Subgroup Gal(E/K) := φ_perm.ker
  let L := IntermediateField.fixedField H
  let _ : IsGalois K L := IsGalois.of_fixedField_normal_subgroup H
  obtain ⟨hdeg_KL, hdiscr_L, Ψ, P_norm, hΨ_unit, hP_glp, hP_frame, hP_proj_E, hP_galL, hP_ht⟩ :=
    hframe hdeg_K S Q hQ_glp hQ_gal hQ_good
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : 1 ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : 1 ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hcast : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hcast
  let X_bnd : ℝ := D_K ^ ((n.factorial : ℝ) + ε) * N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)
  have hHP_nn : 0 ≤ C_frame * X_bnd :=
    mul_nonneg hC_frame_pos.le
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
        (Real.rpow_nonneg (zero_le_one.trans hNS_ge1) _))
  have hP_ht' : ∀ r i, absoluteLogHeight (P_norm r i) ≤ C_frame * X_bnd := by
    intro r i; simpa only [X_bnd, D_K, N_S, mul_assoc] using hP_ht r i
  obtain ⟨G₀, μ, hG₀_ne, hμ_ne, hG₀_eq, hG₀_ht⟩ :=
    p1_ramified_jet_cramer_over_L (L := L) (by omega) (by omega) F hF_res Q hQ_glp
      Ψ hΨ_unit P_norm hP_glp hP_proj_E hHP_nn hP_ht' src tgt mult hmult_sum hF_mult
  let ρ (σ : Gal(L/K)) : Equiv.Perm (Fin n) := φ_perm (hP_galL σ).choose
  have hρ_proj : ∀ (σ : Gal(L/K)) (r : Fin n),
      ProjEquiv (fun j => σ ((Ψ *ᵥ P_norm r) j)) (Ψ *ᵥ P_norm (ρ σ r)) :=
    fun σ r => (hP_galL σ).choose_spec.2 r
  have h_bezout_L :
      Nat.Coprime (d - 1) 2 ∨
        ∃ O : Finset (Fin n),
          (∀ σ : Gal(L/K), ∀ r ∈ O, ρ σ r ∈ O) ∧ Nat.Coprime O.card 2 := by
    rcases h_bezout with h1 | ⟨O, hO, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨O, fun σ r hr => hO (hP_galL σ).choose r hr, h2⟩
  obtain ⟨A_K, hAK, F_int, hres_int, hproj, hint, hht, hmin_res⟩ :=
    hdescent (L := L) hdeg_K hdeg_KL hDK_ge1 hNS_ge1 rfl hdiscr_L
      F hF_res Ψ hΨ_unit P_norm hP_glp hP_frame ρ hρ_proj hP_ht'
      G₀ μ hG₀_ne hμ_ne hG₀_eq hG₀_ht h_bezout_L
  refine ⟨A_K, hAK, F_int, hres_int, hproj, hint, ?_, ?_⟩
  · intro p; simpa only [X_bnd, D_K, N_S, mul_assoc] using hht p
  · simpa only [X_bnd, D_K, N_S, mul_assoc] using hmin_res

/-- **Northcott Finiteness of $\mathrm{PGL}_2(K)$-Conjugacy Classes for Portrait & Differential Good Reduction**:
For every fixed number field $K$ (`[K : ℚ] ≤ d_max`) and finite set of places $S$ of $K$, there
exists a finite set `RepSet : Finset (HomogEndo K 1 d)` of $\mathcal{O}_K$-integral models with
non-vanishing resultant such that every genuine degree-$d$ rational map $F$ satisfying the
hypotheses of `portrait_and_differential_good_reduction_effective_shafarevich_and_minimal_resultant`
is $\mathrm{PGL}_2(K)$-conjugate to an element of `RepSet`. -/
theorem finite_pgl2_conjugacy_classes_portrait_and_differential_good_reduction
    {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε)
    (K : Type*) [Field K] [NumberField K] (hdeg_K : Module.finrank ℚ K ≤ d_max)
    (S : Finset (FinitePlace K)) :
    ∃ RepSet : Finset (HomogEndo K 1 d),
      (∀ F_int ∈ RepSet,
        homogResultant F_int ≠ 0 ∧
        ∀ p : Fin 2 × MonomIdx 1 d, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) ∧
      ∀ {E : Type*} [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
        (F : HomogEndo K 1 d) (_hF_res : homogResultant F ≠ 0)
        (Q : Fin n → Fin 2 → E)
        (hQ_glp : FamilyInGeneralLinearPosition Q)
        (hQ_gal : IsGaloisInvariantProjectiveFamily K Q)
        (_hQ_good : HasLinearGoodReductionOutside K S Q)
        {m : ℕ} (src : Fin m ↪ Fin n) (tgt : Fin m → Fin n) (mult : Fin m → ℕ)
        (_hmult_sum : 2 * d + 1 ≤ ∑ a : Fin m, mult a)
        (_hF_mult : ∀ a : Fin m,
          HasLocalMultiplicityAt (F.map (algebraMap K E)) (Q (src a)) (Q (tgt a)) (mult a))
        (_h_bezout : Nat.Coprime (d - 1) 2 ∨
          ∃ O : Finset (Fin n),
            (∀ σ_E : Gal(E/K), ∀ r ∈ O,
              galPermHom le_rfl (by omega) hQ_glp hQ_gal σ_E r ∈ O) ∧
            Nat.Coprime O.card 2),
        ∃ F_int ∈ RepSet, HomogEndo.PGLConjEquiv F F_int := by
  obtain ⟨C_res, _, hthm⟩ :=
    portrait_and_differential_good_reduction_effective_shafarevich_and_minimal_resultant
      hd hn d_max hε
  let B_ht : ℝ :=
    C_res * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
      (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
        (((n.factorial - 1 : ℕ) : ℝ) + ε)
  have hS_coord : { x : K | absoluteLogHeight x ≤ B_ht }.Finite := by
    have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
    have hsub : { x : K | absoluteLogHeight x ≤ B_ht } ⊆
        { x : K | Height.logHeight₁ x ≤ B_ht * (Module.finrank ℚ K : ℝ) } := by
      intro x hx
      unfold absoluteLogHeight at hx
      exact (div_le_iff₀ hnK_pos).mp hx
    exact (NumberField.finite_setOfPred_logHeight₁_le K
      (B_ht * (Module.finrank ℚ K : ℝ))).subset hsub
  have hS_vec :
      { v : Fin 2 × MonomIdx 1 d → K | ∀ p, absoluteLogHeight (v p) ≤ B_ht }.Finite := by
    have heq :
        { v : Fin 2 × MonomIdx 1 d → K | ∀ p, absoluteLogHeight (v p) ≤ B_ht } =
          Set.pi Set.univ (fun _ => { x : K | absoluteLogHeight x ≤ B_ht }) := by
      ext v; simp
    rw [heq]
    exact Set.Finite.pi fun _ => hS_coord
  have hS_endo :
      { F_int : HomogEndo K 1 d |
        homogResultant F_int ≠ 0 ∧
        (∀ p : Fin 2 × MonomIdx 1 d, ∀ v : FinitePlace K, v (F_int.coeffVec p) ≤ 1) ∧
        (∀ p : Fin 2 × MonomIdx 1 d, absoluteLogHeight (F_int.coeffVec p) ≤ B_ht) }.Finite := by
    refine (hS_vec.image HomogEndo.ofCoeffVec).subset ?_
    intro F_int hF
    exact ⟨F_int.coeffVec, hF.2.2, F_int.ofCoeffVec_coeffVec⟩
  refine ⟨hS_endo.toFinset, ?_, ?_⟩
  · intro F_int hmem
    have h := hS_endo.mem_toFinset.mp hmem
    exact ⟨h.1, h.2.1⟩
  · intro E _ _ _ _ F hF_res Q hQ_glp hQ_gal hQ_good m src tgt mult hmult hF_mult h_bezout
    obtain ⟨A_K, hAK, F_int, hres_int, hproj, hint, hht, _⟩ :=
      hthm hdeg_K S F hF_res Q hQ_glp hQ_gal hQ_good src tgt mult hmult hF_mult h_bezout
    exact ⟨F_int, hS_endo.mem_toFinset.mpr ⟨hres_int, hint, hht⟩, ⟨A_K, hAK, hproj⟩⟩

private lemma p1_minkowski_scale_over_L
    {K L₀ : Type*} [Field K] [NumberField K] [Field L₀] [NumberField L₀] [Algebra K L₀]
    {d n d_max : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) {ε C_frame : ℝ} (hε : 0 < ε)
    (hC_frame_pos : 0 < C_frame)
    (hdeg_K : Module.finrank ℚ K ≤ d_max) (hdeg_KL : Module.finrank K L₀ ≤ n.factorial)
    {D_K N_S : ℝ} (hDK_ge1 : 1 ≤ D_K) (hNS_ge1 : 1 ≤ N_S)
    (hdiscr_L :
      |(NumberField.discr L₀ : ℝ)| ≤
        (Module.finrank K L₀ : ℝ) ^ (Module.finrank K L₀ * (Module.finrank ℚ L₀) ^ 2) *
          D_K ^ (Module.finrank K L₀) * N_S ^ (Module.finrank K L₀ - 1))
    (F : HomogEndo K 1 d) (hF_res : homogResultant F ≠ 0)
    (Ψ : Matrix (Fin 2) (Fin 2) L₀) (hΨ_unit : IsUnit Ψ.det)
    (G₀ : HomogEndo L₀ 1 d) (μ : L₀)
    (_hG₀_ne : G₀.coeffVec ≠ 0) (hμ_ne : μ ≠ 0)
    (hG₀_eq : G₀ = ((F.map (algebraMap K L₀)).conj Ψ hΨ_unit).smul μ)
    (hG₀_ht : ∀ p : Fin 2 × MonomIdx 1 d,
      absoluteLogHeight (G₀.coeffVec p) ≤
        (((2 * d + 1).factorial : ℝ) * ((2 * d + 1 : ℕ) : ℝ)) *
          (((d : ℝ) + 1) *
            (C_frame * (D_K ^ ((n.factorial : ℝ) + ε) *
              N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε))) + (d : ℝ) * Real.log 2) +
        Real.log ((2 * d + 1).factorial : ℝ)) :
    let nL_max : ℕ := n.factorial * max d_max 1
    let A_G : ℝ := ((2 * d + 1).factorial : ℝ) * ((2 * d + 1 : ℕ) : ℝ)
    let C_G : ℝ := A_G * (((d : ℝ) + 1) * C_frame + (d : ℝ) * Real.log 2) +
      Real.log ((2 * d + 1).factorial : ℝ)
    let C_DL : ℝ :=
      (n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) +
      (n.factorial : ℝ) + (n.factorial : ℝ)
    let C_coeff : ℝ := Real.log 3 + C_DL + 2 * ((2 * d + 2 : ℕ) : ℝ) * C_G + 1
    let C_mod : ℝ :=
      C_coeff + (((2 * d).factorial : ℝ) * ((2 * d : ℕ) : ℝ) * C_coeff +
        Real.log ((2 * d).factorial : ℝ)) + 1
    ∃ F_L_int : HomogEndo L₀ 1 d,
      homogResultant F_L_int ≠ 0 ∧
      HomogEndo.ProjEquiv ((F.map (algebraMap K L₀)).conj Ψ hΨ_unit) F_L_int ∧
      (∀ p : Fin 2 × MonomIdx 1 d, ∀ v : FinitePlace L₀, v (F_L_int.coeffVec p) ≤ 1) ∧
      (∀ p : Fin 2 × MonomIdx 1 d,
        absoluteLogHeight (F_L_int.coeffVec p) ≤
          C_mod * (D_K ^ ((n.factorial : ℝ) + ε) *
            N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε))) ∧
      dynamicalLogMinResultant (by omega) (F.map (algebraMap K L₀))
        (by rw [homogResultant_map]; exact (map_ne_zero (algebraMap K L₀)).mpr hF_res) ≤
        C_mod * (D_K ^ ((n.factorial : ℝ) + ε) *
          N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)) := by
  intro nL_max A_G C_G C_DL C_coeff C_mod
  have hd1 : 1 ≤ d := by omega
  have hDK_pos : 0 < D_K := zero_lt_one.trans_le hDK_ge1
  have hNS_pos : 0 < N_S := zero_lt_one.trans_le hNS_ge1
  have hCG_nn : 0 ≤ C_G := by
    dsimp only [C_G, A_G]
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log ((2 * d + 1).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    positivity
  have hCDL_nn : 0 ≤ C_DL := by
    dsimp only [C_DL]
    have h1 : 0 ≤ Real.log (n.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
    positivity
  have hCcoeff_pos : 0 < C_coeff := by
    dsimp only [C_coeff]
    have h1 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  let X_bnd : ℝ := D_K ^ ((n.factorial : ℝ) + ε) * N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)
  have hX_ge1 : 1 ≤ X_bnd :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hDK_ge1 (by positivity))
      (Real.one_le_rpow hNS_ge1 (by positivity))
  have hX_pos : 0 < X_bnd := zero_lt_one.trans_le hX_ge1
  have hnL_le : Module.finrank ℚ L₀ ≤ nL_max := by
    rw [← Module.finrank_mul_finrank ℚ K L₀, mul_comm]
    exact Nat.mul_le_mul hdeg_KL (hdeg_K.trans (le_max_left _ _))
  have hG₀_ht' : ∀ p, absoluteLogHeight (G₀.coeffVec p) ≤ C_G * X_bnd := by
    intro p
    have hp := hG₀_ht p
    have hlog2_nn : 0 ≤ (d : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
    have hlogG_nn : 0 ≤ Real.log ((2 * d + 1).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    have hAG_nn : 0 ≤ A_G := by dsimp only [A_G]; positivity
    have h1 := le_mul_of_one_le_right (mul_nonneg hAG_nn hlog2_nn) hX_ge1
    have h2 := le_mul_of_one_le_right hlogG_nn hX_ge1
    change absoluteLogHeight (G₀.coeffVec p) ≤
      A_G * (((d : ℝ) + 1) * (C_frame * X_bnd) + (d : ℝ) * Real.log 2) +
        Real.log ((2 * d + 1).factorial : ℝ) at hp
    dsimp only [C_G]
    linarith only [hp, h1, h2]
  have : Nonempty (Fin 2 × MonomIdx 1 d) :=
    ⟨(0, ⟨Finsupp.single 0 d, by simp [Finsupp.degree_single]⟩)⟩
  obtain ⟨lam, hlam_ne, hlam_int, hlam_ht⟩ :=
    exists_integral_projective_scale_height_le G₀.coeffVec
  let F_L_int : HomogEndo L₀ 1 d := G₀.smul lam
  have hFL_coeff : ∀ p, F_L_int.coeffVec p = lam * G₀.coeffVec p := by
    intro p; dsimp only [F_L_int]; rw [HomogEndo.coeffVec_smul]; rfl
  have hproj : HomogEndo.ProjEquiv ((F.map (algebraMap K L₀)).conj Ψ hΨ_unit) F_L_int := by
    refine ⟨Units.mk0 (lam * μ) (mul_ne_zero hlam_ne hμ_ne), fun i => ?_⟩
    dsimp only [F_L_int]
    rw [hG₀_eq]
    dsimp only [HomogEndo.smul]
    rw [← mul_assoc, ← MvPolynomial.C_mul]; rfl
  have hFL_res0 : homogResultant (F.map (algebraMap K L₀)) ≠ 0 := by
    rw [homogResultant_map]; exact (map_ne_zero (algebraMap K L₀)).mpr hF_res
  have hpgl : HomogEndo.PGLConjEquiv (F.map (algebraMap K L₀)) F_L_int := ⟨Ψ, hΨ_unit, hproj⟩
  have hFLint_res : homogResultant F_L_int ≠ 0 :=
    (homogResultant_pglConjEquiv_ne_zero_iff hd1 hpgl).mp hFL_res0
  have hint_all : ∀ p, ∀ v : FinitePlace L₀, v (F_L_int.coeffVec p) ≤ 1 := by
    intro p v; rw [hFL_coeff p]; exact hlam_int p v
  have hDL_ge1 : (1 : ℝ) ≤ |(NumberField.discr L₀ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L₀| := Int.one_le_abs (NumberField.discr_ne_zero L₀)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hlogDL_div :
      Real.log |(NumberField.discr L₀ : ℝ)| / (2 * (Module.finrank ℚ L₀ : ℝ)) ≤ C_DL * X_bnd := by
    have hnL_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ L₀ : ℝ) := by exact_mod_cast finrank_rat_pos L₀
    have ha : Real.log |(NumberField.discr L₀ : ℝ)| / (2 * (Module.finrank ℚ L₀ : ℝ)) ≤
        Real.log |(NumberField.discr L₀ : ℝ)| :=
      div_le_self (Real.log_nonneg hDL_ge1) (by linarith only [hnL_ge1])
    have hDL_bound :
        |(NumberField.discr L₀ : ℝ)| ≤
          (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) *
            D_K ^ n.factorial * N_S ^ (n.factorial - 1) := by
      have h1 :
          (Module.finrank K L₀ : ℝ) ^ (Module.finrank K L₀ * (Module.finrank ℚ L₀) ^ 2) ≤
            (n.factorial : ℝ) ^ (n.factorial * nL_max ^ 2) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdeg_KL) _).trans
          (pow_le_pow_right₀ (by exact_mod_cast Nat.factorial_pos n)
            (Nat.mul_le_mul hdeg_KL (Nat.pow_le_pow_left hnL_le 2)))
      have h2 : D_K ^ (Module.finrank K L₀) ≤ D_K ^ n.factorial :=
        pow_le_pow_right₀ hDK_ge1 hdeg_KL
      have h3 : N_S ^ (Module.finrank K L₀ - 1) ≤ N_S ^ (n.factorial - 1) :=
        pow_le_pow_right₀ hNS_ge1 (Nat.sub_le_sub_right hdeg_KL 1)
      exact hdiscr_L.trans
        (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (by positivity) (by positivity))
    have hle := Real.log_le_log (zero_lt_one.trans_le hDL_ge1) hDL_bound
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hle
    push_cast at hle
    have hlog_DK_le : Real.log D_K ≤ X_bnd := by
      have h1 : Real.log D_K ≤ D_K := by
        have hs := Real.log_le_sub_one_of_pos hDK_pos; linarith only [hs]
      have h2 : D_K ≤ D_K ^ ((n.factorial : ℝ) + ε) := by
        conv_lhs => rw [← Real.rpow_one D_K]
        refine Real.rpow_le_rpow_of_exponent_le hDK_ge1 ?_
        have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        linarith only [hf, hε]
      have h3 : D_K ^ ((n.factorial : ℝ) + ε) ≤ X_bnd :=
        le_mul_of_one_le_right (Real.rpow_nonneg hDK_pos.le _)
          (Real.one_le_rpow hNS_ge1 (by positivity))
      linarith only [h1, h2, h3]
    have hlog_NS_le : Real.log N_S ≤ X_bnd := by
      have h1 : Real.log N_S ≤ N_S := by
        have hs := Real.log_le_sub_one_of_pos hNS_pos; linarith only [hs]
      have h2 : N_S ≤ N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) := by
        conv_lhs => rw [← Real.rpow_one N_S]
        refine Real.rpow_le_rpow_of_exponent_le hNS_ge1 ?_
        have hnfac6 : 6 ≤ n.factorial := by
          calc 6 = (3).factorial := by decide
            _ ≤ n.factorial := Nat.factorial_le hn
        have hsub : (1 : ℝ) ≤ ((n.factorial - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ n.factorial - 1)
        linarith only [hsub, hε]
      have h3 : N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε) ≤ X_bnd :=
        le_mul_of_one_le_left (Real.rpow_nonneg hNS_pos.le _)
          (Real.one_le_rpow hDK_ge1 (by positivity))
      linarith only [h1, h2, h3]
    have hsub_le : ((n.factorial - 1 : ℕ) : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.sub_le n.factorial 1
    have hns_term :
        ((n.factorial - 1 : ℕ) : ℝ) * Real.log N_S ≤ (n.factorial : ℝ) * X_bnd :=
      (mul_le_mul_of_nonneg_right hsub_le (Real.log_nonneg hNS_ge1)).trans
        (mul_le_mul_of_nonneg_left hlog_NS_le (Nat.cast_nonneg _))
    have hdk_term : (n.factorial : ℝ) * Real.log D_K ≤ (n.factorial : ℝ) * X_bnd :=
      mul_le_mul_of_nonneg_left hlog_DK_le (Nat.cast_nonneg _)
    have hconst_nn :
        0 ≤ (n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) := by
      have : 0 ≤ Real.log (n.factorial : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
      positivity
    have hconst_X := le_mul_of_one_le_right hconst_nn hX_ge1
    dsimp only [C_DL]
    linarith only [ha, hle, hdk_term, hns_term, hconst_X]
  have hcoeff_ht : ∀ p, absoluteLogHeight (F_L_int.coeffVec p) ≤ C_coeff * X_bnd := by
    intro p
    rw [hFL_coeff p]
    have h1 := hlam_ht p
    have hcard_eq : (Fintype.card (Fin 2 × MonomIdx 1 d) : ℝ) = ((2 * d + 2 : ℕ) : ℝ) := by
      rw [card_fin_two_prod_monomIdx_one d]
    have hsum_G :
        (∑ j : Fin 2 × MonomIdx 1 d, absoluteLogHeight (G₀.coeffVec j)) ≤
          ((2 * d + 2 : ℕ) : ℝ) * (C_G * X_bnd) := by
      calc
        (∑ j : Fin 2 × MonomIdx 1 d, absoluteLogHeight (G₀.coeffVec j))
          ≤ ∑ _j : Fin 2 × MonomIdx 1 d, (C_G * X_bnd) :=
            Finset.sum_le_sum fun j _ => hG₀_ht' j
        _ = (Fintype.card (Fin 2 × MonomIdx 1 d) : ℝ) * (C_G * X_bnd) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((2 * d + 2 : ℕ) : ℝ) * (C_G * X_bnd) := by rw [hcard_eq]
    have hlog3_X := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)) hX_ge1
    have hring :
        C_coeff * X_bnd -
          (Real.log 3 + C_DL * X_bnd + 2 * (((2 * d + 2 : ℕ) : ℝ) * (C_G * X_bnd))) =
        (Real.log 3 * X_bnd - Real.log 3) + X_bnd := by
      dsimp only [C_coeff]; ring
    linarith only [h1, hlogDL_div, hsum_G, hring, hlog3_X, hX_pos]
  have hCcoeff_X_nn : 0 ≤ C_coeff * X_bnd := mul_nonneg hCcoeff_pos.le hX_pos.le
  have hCmod_ge : C_coeff * X_bnd ≤ C_mod * X_bnd := by
    have hlog_2d_nn : 0 ≤ Real.log ((2 * d).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    have hprod_nn : 0 ≤ ((2 * d).factorial : ℝ) * ((2 * d : ℕ) : ℝ) * C_coeff :=
      mul_nonneg (by positivity) hCcoeff_pos.le
    refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
    change C_coeff ≤
      C_coeff + (((2 * d).factorial : ℝ) * ((2 * d : ℕ) : ℝ) * C_coeff +
        Real.log ((2 * d).factorial : ℝ)) + 1
    linarith only [hlog_2d_nn, hprod_nn]
  have hmin_res :
      dynamicalLogMinResultant hd1 (F.map (algebraMap K L₀)) hFL_res0 ≤ C_mod * X_bnd := by
    have h1 := dynamicalLogMinResultant_le_absoluteLogHeight_homogResultant
      hd1 hFL_res0 hpgl hint_all
    have h2 := absoluteLogHeight_homogResultant_le F_L_int hCcoeff_X_nn hcoeff_ht
    have hlog_2d_nn : 0 ≤ Real.log ((2 * d).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    have hlog_X := le_mul_of_one_le_right hlog_2d_nn hX_ge1
    have hring :
        C_mod * X_bnd -
          (((2 * d).factorial : ℝ) * ((2 * d : ℕ) : ℝ) * (C_coeff * X_bnd) +
            Real.log ((2 * d).factorial : ℝ)) =
        C_coeff * X_bnd +
          (Real.log ((2 * d).factorial : ℝ) * X_bnd - Real.log ((2 * d).factorial : ℝ)) +
          X_bnd := by
      dsimp only [C_mod]; ring
    linarith only [h1, h2, hring, hCcoeff_X_nn, hlog_X, hX_pos]
  exact ⟨F_L_int, hFLint_res, hproj, hint_all,
    fun p => (hcoeff_ht p).trans hCmod_ge, hmin_res⟩

/-- **Unconditional Parity-Free Galois-Field Shafarevich & Minimal Dynamical Resultant Bound (All Degrees $d \ge 2$)**:
Without *any* parity restriction on $d$ or odd-orbit assumption (covering twists of odd-degree maps
obstructed in $\mathrm{Br}_2(K)$), over the minimal Galois portrait field
$L = E^{\ker \mathrm{galPermHom}}$ ($[L : K] \le n!$, unramified outside $S$), $F$ is
$\mathrm{PGL}_2(L)$-conjugate to an $\mathcal{O}_L$-integral model $F_{L,\mathrm{int}}$ whose
coefficient heights and minimal dynamical resultant over $L$ satisfy the same polynomial bound
$\le C_{\mathrm{mod}} |\mathrm{discr}(K)|^{n! + \varepsilon} (\prod_{v \in S} N(v))^{n! - 1 + \varepsilon}$. -/
theorem unconditional_galois_field_portrait_and_differential_shafarevich
    {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (d_max : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_mod : ℝ, 0 < C_mod ∧
      ∀ {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
        [Algebra K E] [IsGalois K E],
        Module.finrank ℚ K ≤ d_max →
        ∀ (S : Finset (FinitePlace K)) (F : HomogEndo K 1 d)
          (hF_res : homogResultant F ≠ 0)
          (Q : Fin n → Fin 2 → E)
          (hQ_glp : FamilyInGeneralLinearPosition Q)
          (hQ_gal : IsGaloisInvariantProjectiveFamily K Q)
          (_hQ_good : HasLinearGoodReductionOutside K S Q)
          {m : ℕ} (src : Fin m ↪ Fin n) (tgt : Fin m → Fin n) (mult : Fin m → ℕ)
          (_hmult_sum : 2 * d + 1 ≤ ∑ a : Fin m, mult a)
          (_hF_mult : ∀ a : Fin m,
            HasLocalMultiplicityAt (F.map (algebraMap K E)) (Q (src a)) (Q (tgt a)) (mult a)),
          let L := IntermediateField.fixedField
            (galPermHom le_rfl (by omega : 1 + 1 ≤ n) hQ_glp hQ_gal).ker
          Module.finrank K L ≤ n.factorial ∧
          ∃ (Ψ : Matrix (Fin 2) (Fin 2) L) (hΨ : IsUnit Ψ.det)
            (F_L_int : HomogEndo L 1 d),
            homogResultant F_L_int ≠ 0 ∧
            HomogEndo.ProjEquiv ((F.map (algebraMap K L)).conj Ψ hΨ) F_L_int ∧
            (∀ p : Fin 2 × MonomIdx 1 d, ∀ v : FinitePlace L, v (F_L_int.coeffVec p) ≤ 1) ∧
            (∀ p : Fin 2 × MonomIdx 1 d,
              absoluteLogHeight (F_L_int.coeffVec p) ≤
                C_mod * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                  (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                    (((n.factorial - 1 : ℕ) : ℝ) + ε)) ∧
            dynamicalLogMinResultant (by omega) (F.map (algebraMap K L))
              (by rw [homogResultant_map]; exact (map_ne_zero (algebraMap K L)).mpr hF_res) ≤
              C_mod * |(NumberField.discr K : ℝ)| ^ ((n.factorial : ℝ) + ε) *
                (∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^
                  (((n.factorial - 1 : ℕ) : ℝ) + ε) := by
  obtain ⟨C_frame, hC_frame_pos, hframe⟩ :=
    exists_galois_field_of_definition_and_normalized_frame_bound (N := 1) le_rfl hn d_max hε
  let nL_max : ℕ := n.factorial * max d_max 1
  let A_G : ℝ := ((2 * d + 1).factorial : ℝ) * ((2 * d + 1 : ℕ) : ℝ)
  let C_G : ℝ := A_G * (((d : ℝ) + 1) * C_frame + (d : ℝ) * Real.log 2) +
    Real.log ((2 * d + 1).factorial : ℝ)
  let C_DL : ℝ :=
    (n.factorial : ℝ) * (nL_max : ℝ) ^ 2 * Real.log (n.factorial : ℝ) +
    (n.factorial : ℝ) + (n.factorial : ℝ)
  let C_coeff : ℝ := Real.log 3 + C_DL + 2 * ((2 * d + 2 : ℕ) : ℝ) * C_G + 1
  let C_mod : ℝ :=
    C_coeff + (((2 * d).factorial : ℝ) * ((2 * d : ℕ) : ℝ) * C_coeff +
      Real.log ((2 * d).factorial : ℝ)) + 1
  have hCG_nn : 0 ≤ C_G := by
    dsimp only [C_G, A_G]
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log ((2 * d + 1).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    positivity
  have hCDL_nn : 0 ≤ C_DL := by
    dsimp only [C_DL]
    have h1 : 0 ≤ Real.log (n.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
    positivity
  have hCcoeff_pos : 0 < C_coeff := by
    dsimp only [C_coeff]
    have h1 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hCmod_pos : 0 < C_mod := by
    dsimp only [C_mod]
    have h1 : 0 ≤ Real.log ((2 * d).factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    positivity
  refine ⟨C_mod, hCmod_pos, ?_⟩
  intro K E _ _ _ _ _ _ hdeg_K S F hF_res Q hQ_glp hQ_gal hQ_good
    m src tgt mult hmult_sum hF_mult L
  obtain ⟨hdeg_KL, hdiscr_L, Ψ, P_norm, hΨ_unit, hP_glp, _, hP_proj_E, _, hP_ht⟩ :=
    hframe hdeg_K S Q hQ_glp hQ_gal hQ_good
  let D_K : ℝ := |(NumberField.discr K : ℝ)|
  have hDK_ge1 : 1 ≤ D_K := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    dsimp only [D_K]; rw [← Int.cast_abs]; exact_mod_cast h1
  let N_S : ℝ := ∏ v ∈ S, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have hNS_ge1 : 1 ≤ N_S := by
    have hnat : 1 ≤ ∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal :=
      Finset.one_le_prod fun v _ =>
        (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    have hcast : ((1 : ℕ) : ℝ) ≤ ((∏ v ∈ S, Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [N_S, Nat.cast_prod] using hcast
  let X_bnd : ℝ := D_K ^ ((n.factorial : ℝ) + ε) * N_S ^ (((n.factorial - 1 : ℕ) : ℝ) + ε)
  have hHP_nn : 0 ≤ C_frame * X_bnd :=
    mul_nonneg hC_frame_pos.le
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hDK_ge1) _)
        (Real.rpow_nonneg (zero_le_one.trans hNS_ge1) _))
  have hP_ht' : ∀ r i, absoluteLogHeight (P_norm r i) ≤ C_frame * X_bnd := by
    intro r i; simpa only [X_bnd, D_K, N_S, mul_assoc] using hP_ht r i
  obtain ⟨G₀, μ, hG₀_ne, hμ_ne, hG₀_eq, hG₀_ht⟩ :=
    p1_ramified_jet_cramer_over_L (L := L) (by omega) (by omega) F hF_res Q hQ_glp
      Ψ hΨ_unit P_norm hP_glp hP_proj_E hHP_nn hP_ht' src tgt mult hmult_sum hF_mult
  obtain ⟨F_L_int, hFLint_res, hproj, hint, hht, hmin_res⟩ :=
    p1_minkowski_scale_over_L (L₀ := L) hd hn hε hC_frame_pos hdeg_K hdeg_KL
      hDK_ge1 hNS_ge1 hdiscr_L F hF_res Ψ hΨ_unit G₀ μ hG₀_ne hμ_ne hG₀_eq hG₀_ht
  refine ⟨hdeg_KL, Ψ, hΨ_unit, F_L_int, hFLint_res, hproj, hint, ?_, ?_⟩
  · intro p
    simpa only [C_mod, C_coeff, C_DL, C_G, A_G, nL_max, X_bnd, D_K, N_S, mul_assoc] using hht p
  · simpa only [C_mod, C_coeff, C_DL, C_G, A_G, nL_max, X_bnd, D_K, N_S, mul_assoc] using hmin_res

end TruthMines.EffectiveDynamicalShafarevich
