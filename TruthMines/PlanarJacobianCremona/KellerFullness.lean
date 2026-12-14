import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TruthMines.JacobianConjecture.Defs

/-!
# Planar Keller Algebraic Fullness, Coprimality Preservation, and Keller's Birational Theorem

For a planar Keller pair `(F₁, F₂)` in `MvPolynomial (Fin 2) K` over a characteristic-zero field `K`
(`jacobianBracket F₁ F₂ = C κ` with `κ : Kˣ`), we prove:

1. **Bivariate Jacobian Chain Rule & Algebraic Independence**
   (`jacobianBracket_aeval`, `aeval_injective_of_isPlanarKellerPair`):
   `[P(F₁, F₂), Q(F₁, F₂)] = [P, Q](F₁, F₂) * [F₁, F₂]`, and `aeval ![F₁, F₂]` is injective.
2. **Coprimality & Squarefreeness Preservation**
   (`isRelPrime_aeval_of_isPlanarKellerPair`, `squarefree_aeval_of_irreducible`):
   coprime bivariate polynomials remain coprime upon composition with `(F₁, F₂)`, and irreducible
   bivariate polynomials remain squarefree and non-units upon composition with `(F₁, F₂)`.
3. **Planar Keller Algebraic Fullness & Keller's 1939 Birational `JC(2)` Theorem**
   (`planar_keller_algebraic_fullness`, `keller_birational_theorem_1939`):
   `K(F₁, F₂) ∩ K[x, y] = K[F₁, F₂]`; in particular, every birational planar Keller map is a
   polynomial automorphism (`Algebra.adjoin K {F₁, F₂} = ⊤`).
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial IsLocalization TruthMines.JacobianConjecture
open scoped nonZeroDivisors

section ChainRule

variable {R : Type*} [CommRing R]

/-- Partial derivative chain rule for bivariate `MvPolynomial` evaluation. -/
theorem pderiv_aeval_fin2 (f : Fin 2 → MvPolynomial (Fin 2) R) (i : Fin 2)
    (P : MvPolynomial (Fin 2) R) :
    pderiv i (MvPolynomial.aeval f P) =
      MvPolynomial.aeval f (pderiv 0 P) * pderiv i (f 0) +
        MvPolynomial.aeval f (pderiv 1 P) * pderiv i (f 1) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p j hp =>
    fin_cases j
    · simp only [Fin.zero_eta, Derivation.leibniz, pderiv_X_self,
        show pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 0 by
          rw [pderiv_X]; simp,
        smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X, map_one, map_zero, hp]
      ring
    · simp only [Fin.mk_one, Derivation.leibniz, pderiv_X_self,
        show pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) R) = 0 by
          rw [pderiv_X]; simp,
        smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X, map_one, map_zero, hp]
      ring

/-- Bivariate Jacobian determinant chain rule:
`[P(F₁, F₂), Q(F₁, F₂)] = [P, Q](F₁, F₂) * [F₁, F₂]`. -/
theorem jacobianBracket_aeval (F₁ F₂ P Q : MvPolynomial (Fin 2) R) :
    jacobianBracket (MvPolynomial.aeval ![F₁, F₂] P) (MvPolynomial.aeval ![F₁, F₂] Q) =
      MvPolynomial.aeval ![F₁, F₂] (jacobianBracket P Q) * jacobianBracket F₁ F₂ := by
  unfold jacobianBracket
  rw [pderiv_aeval_fin2, pderiv_aeval_fin2, pderiv_aeval_fin2, pderiv_aeval_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul]
  ring

theorem jacobianBracket_X_right (F₁ F₂ P : MvPolynomial (Fin 2) R) :
    jacobianBracket (MvPolynomial.aeval ![F₁, F₂] P) F₂ =
      MvPolynomial.aeval ![F₁, F₂] (pderiv 0 P) * jacobianBracket F₁ F₂ := by
  have h := jacobianBracket_aeval F₁ F₂ P (X 1)
  have hjb : jacobianBracket P (X (1 : Fin 2)) = pderiv 0 P := by
    unfold jacobianBracket
    rw [pderiv_X_self, show pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) R) = 0 by
      rw [pderiv_X]; simp]
    ring
  simpa [hjb] using h

theorem jacobianBracket_X_left (F₁ F₂ P : MvPolynomial (Fin 2) R) :
    jacobianBracket F₁ (MvPolynomial.aeval ![F₁, F₂] P) =
      MvPolynomial.aeval ![F₁, F₂] (pderiv 1 P) * jacobianBracket F₁ F₂ := by
  have h := jacobianBracket_aeval F₁ F₂ (X 0) P
  have hjb : jacobianBracket (X (0 : Fin 2)) P = pderiv 1 P := by
    unfold jacobianBracket
    rw [pderiv_X_self, show pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 0 by
      rw [pderiv_X]; simp]
    ring
  simpa [hjb] using h

theorem jacobianBracket_mul_left (A B Q : MvPolynomial (Fin 2) R) :
    jacobianBracket (A * B) Q = A * jacobianBracket B Q + B * jacobianBracket A Q := by
  unfold jacobianBracket
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

theorem jacobianBracket_mul_right (P A B : MvPolynomial (Fin 2) R) :
    jacobianBracket P (A * B) = A * jacobianBracket P B + B * jacobianBracket P A := by
  unfold jacobianBracket
  simp only [Derivation.leibniz, smul_eq_mul]
  ring

/-- If `π` divides both `F₁ - C α` and `F₂ - C β`, then `π` divides `[F₁, F₂]`. -/
theorem dvd_jacobianBracket_of_dvd_sub_C {π F₁ F₂ : MvPolynomial (Fin 2) R} {α β : R}
    (h1 : π ∣ F₁ - MvPolynomial.C α) (h2 : π ∣ F₂ - MvPolynomial.C β) :
    π ∣ jacobianBracket F₁ F₂ := by
  rcases h1 with ⟨G₁, hG₁⟩
  rcases h2 with ⟨G₂, hG₂⟩
  have hF₁ : F₁ = π * G₁ + MvPolynomial.C α := by linear_combination hG₁
  have hF₂ : F₂ = π * G₂ + MvPolynomial.C β := by linear_combination hG₂
  rw [hF₁, hF₂, jacobianBracket_add_left, jacobianBracket_C_left, add_zero,
    jacobianBracket_add_right, jacobianBracket_C_right, add_zero,
    jacobianBracket_mul_left, jacobianBracket_mul_right, jacobianBracket_mul_right,
    jacobianBracket_self]
  refine ⟨π * jacobianBracket G₁ G₂ + G₂ * jacobianBracket G₁ π + G₁ * jacobianBracket π G₂, ?_⟩
  ring

end ChainRule

section AlgebraicIndependence

theorem totalDegree_pderiv_lt_of_ne_zero {K : Type*} [Field K] {P : MvPolynomial (Fin 2) K}
    {i : Fin 2} (hderiv : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have hpos : 0 < P.totalDegree := by
    by_contra h0
    have htd : P.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd] at hderiv
    simp at hderiv
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_lt_iff hpos |>.mpr
  intro m hm
  have hm_coeff : (pderiv i P).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hm_coeff
  have hpm : P.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hm_coeff
  have hmem : m + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hpm
  have hle : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
  have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

variable {K : Type*} [Field K] [CharZero K]

theorem exists_pderiv_ne_zero_of_totalDegree_pos {P : MvPolynomial (Fin 2) K}
    (hpos : 0 < P.totalDegree) :
    pderiv (0 : Fin 2) P ≠ 0 ∨ pderiv (1 : Fin 2) P ≠ 0 := by
  obtain ⟨d, hd_mem, hd_pos⟩ : ∃ d ∈ P.support, 0 < d.sum (fun _ e => e) := by
    by_contra h_all
    have hle : P.totalDegree ≤ 0 := Finset.sup_le fun d hd => by
      by_contra hgt
      exact h_all ⟨d, hd, Nat.pos_of_ne_zero (by omega)⟩
    omega
  have hd_sum : d.sum (fun _ e => e) = d 0 + d 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have hcoeff : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd_mem
  by_cases hd0 : 0 < d 0
  · left
    intro hzero
    let m : Fin 2 →₀ ℕ := d - Finsupp.single 0 1
    have hc : (pderiv (0 : Fin 2) P).coeff m = 0 := by simp [hzero]
    rw [MvPolynomial.coeff_pderiv] at hc
    have hsub : m + Finsupp.single (0 : Fin 2) 1 = d := by
      ext j
      fin_cases j
      · simp [m]; omega
      · simp [m]
    rw [hsub] at hc
    have hnat : ((m 0 : K) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (m 0)
    exact mul_ne_zero hcoeff hnat hc
  · right
    have hd1 : 0 < d 1 := by omega
    intro hzero
    let m : Fin 2 →₀ ℕ := d - Finsupp.single 1 1
    have hc : (pderiv (1 : Fin 2) P).coeff m = 0 := by simp [hzero]
    rw [MvPolynomial.coeff_pderiv] at hc
    have hsub : m + Finsupp.single (1 : Fin 2) 1 = d := by
      ext j
      fin_cases j
      · simp [m]
      · simp [m]; omega
    rw [hsub] at hc
    have hnat : ((m 1 : K) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (m 1)
    exact mul_ne_zero hcoeff hnat hc

/-- **Algebraic Independence of Planar Keller Pairs**: over any characteristic-zero field `K`,
if `(F₁, F₂)` is a planar Keller pair, then `aeval ![F₁, F₂]` is injective. -/
theorem aeval_injective_of_isPlanarKellerPair {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hKeller : IsPlanarKellerPair F₁ F₂) :
    Function.Injective
      (MvPolynomial.aeval ![F₁, F₂] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K) := by
  rcases hKeller with ⟨κ, hκ⟩
  rw [injective_iff_map_eq_zero]
  intro P hP
  induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hP0 : P = 0
    · exact hP0
    · exfalso
      by_cases hn0 : n = 0
      · have htd : P.totalDegree = 0 := hn.trans hn0
        have hPC : P = MvPolynomial.C (P.coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
        rw [hPC, MvPolynomial.aeval_C] at hP
        have hc0 : P.coeff 0 = 0 :=
          (RingHom.injective (algebraMap K (MvPolynomial (Fin 2) K))) (hP.trans (map_zero _).symm)
        exact hP0 (by rw [hPC, hc0, map_zero])
      · have hpos : 0 < P.totalDegree := by omega
        rcases exists_pderiv_ne_zero_of_totalDegree_pos hpos with hd0 | hd1
        · have hjb := jacobianBracket_X_right F₁ F₂ P
          rw [hP, show jacobianBracket 0 F₂ = 0 by unfold jacobianBracket; simp, hκ] at hjb
          have hκ_ne : (MvPolynomial.C (κ : K) : MvPolynomial (Fin 2) K) ≠ 0 :=
            MvPolynomial.C_ne_zero.mpr κ.ne_zero
          have hev0 : MvPolynomial.aeval ![F₁, F₂] (pderiv 0 P) = 0 :=
            (mul_eq_zero.mp hjb.symm).resolve_right hκ_ne
          have hlt : (pderiv 0 P).totalDegree < n := hn ▸ totalDegree_pderiv_lt_of_ne_zero hd0
          exact hd0 (ih _ hlt (pderiv 0 P) hev0 rfl)
        · have hjb := jacobianBracket_X_left F₁ F₂ P
          rw [hP, show jacobianBracket F₁ 0 = 0 by unfold jacobianBracket; simp, hκ] at hjb
          have hκ_ne : (MvPolynomial.C (κ : K) : MvPolynomial (Fin 2) K) ≠ 0 :=
            MvPolynomial.C_ne_zero.mpr κ.ne_zero
          have hev1 : MvPolynomial.aeval ![F₁, F₂] (pderiv 1 P) = 0 :=
            (mul_eq_zero.mp hjb.symm).resolve_right hκ_ne
          have hlt : (pderiv 1 P).totalDegree < n := hn ▸ totalDegree_pderiv_lt_of_ne_zero hd1
          exact hd1 (ih _ hlt (pderiv 1 P) hev1 rfl)

end AlgebraicIndependence

section BezoutElimination

/-- Gauss-lemma Bézout elimination over a `NormalizedGCDMonoid` integral domain `R`:
coprime polynomials `p, q ∈ R[X]` admit `A, B ∈ R[X]` and `r ≠ 0` in `R` with
`A * p + B * q = C r`. -/
theorem exists_bezout_C_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] {p q : Polynomial R} (h : IsRelPrime p q) :
    ∃ A B : Polynomial R, ∃ r : R, r ≠ 0 ∧ A * p + B * q = Polynomial.C r := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    rcases (isRelPrime_zero_left.mp h) with ⟨u, rfl⟩
    refine ⟨0, ↑u⁻¹, 1, one_ne_zero, ?_⟩
    simp
  by_cases hq0 : q = 0
  · subst hq0
    rcases (isRelPrime_zero_right.mp h) with ⟨u, rfl⟩
    refine ⟨↑u⁻¹, 0, 1, one_ne_zero, ?_⟩
    simp
  let F := FractionRing R
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  let pF : Polynomial F := p.map (algebraMap R F)
  let qF : Polynomial F := q.map (algebraMap R F)
  have hpF : pF ≠ 0 := fun h0 => hp0 (Polynomial.map_injective _ hinj (by simpa using h0))
  let g : Polynomial F := EuclideanDomain.gcd pF qF
  have hg_ne : g ≠ 0 := fun hg0 => hpF ((EuclideanDomain.gcd_eq_zero_iff.mp hg0).1)
  let g_int : Polynomial R := integerNormalization R⁰ g
  have hg_int_ne : g_int ≠ 0 := fun h0 =>
    hg_ne ((IsFractionRing.integerNormalization_eq_zero_iff).mp h0)
  let g₀ : Polynomial R := g_int.primPart
  have hg₀_prim : g₀.IsPrimitive := Polynomial.isPrimitive_primPart g_int
  obtain ⟨d, hd_mem, hd_spec⟩ := integerNormalization_spec R⁰ g
  have hd_ne : (d : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd_mem
  have hg_rel : Polynomial.C (algebraMap R F g_int.content) * g₀.map (algebraMap R F) =
      Polynomial.C (algebraMap R F d) * g := by
    have h1 := congrArg (Polynomial.map (algebraMap R F)) g_int.eq_C_content_mul_primPart
    simp only [Polynomial.map_mul, Polynomial.map_C] at h1
    rw [← h1, hd_spec, Algebra.smul_def, Polynomial.algebraMap_apply]
  have hdF_ne : algebraMap R F d ≠ 0 := fun h0 => hd_ne (hinj (by simpa using h0))
  have hg₀_dvd_g : g₀.map (algebraMap R F) ∣ g := by
    refine ⟨Polynomial.C ((algebraMap R F d)⁻¹ * algebraMap R F g_int.content), ?_⟩
    calc g = Polynomial.C (algebraMap R F d)⁻¹ * (Polynomial.C (algebraMap R F d) * g) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hdF_ne, Polynomial.C_1, one_mul]
      _ = Polynomial.C (algebraMap R F d)⁻¹ *
            (Polynomial.C (algebraMap R F g_int.content) * g₀.map (algebraMap R F)) := by
          rw [← hg_rel]
      _ = g₀.map (algebraMap R F) *
            Polynomial.C ((algebraMap R F d)⁻¹ * algebraMap R F g_int.content) := by
          rw [← mul_assoc, ← Polynomial.C_mul]
          ring
  have hg₀_dvd_p : g₀ ∣ p :=
    hg₀_prim.dvd_of_fraction_map_dvd_fraction_map (hg₀_dvd_g.trans (EuclideanDomain.gcd_dvd_left pF qF))
  have hg₀_dvd_q : g₀ ∣ q :=
    hg₀_prim.dvd_of_fraction_map_dvd_fraction_map (hg₀_dvd_g.trans (EuclideanDomain.gcd_dvd_right pF qF))
  have hg₀_unit : IsUnit g₀ := h hg₀_dvd_p hg₀_dvd_q
  have hg_unit : IsUnit g :=
    Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hg_ne hg₀_unit
  have hg_eq_C : g = Polynomial.C (g.coeff 0) :=
    Polynomial.eq_C_of_degree_eq_zero (Polynomial.degree_eq_zero_of_isUnit hg_unit)
  have hg0_ne : g.coeff 0 ≠ 0 := fun h0 => hg_ne (by rw [hg_eq_C, h0, Polynomial.C_0])
  obtain ⟨c_num, c_den, hc_den_mem, hc_div⟩ := IsFractionRing.div_surjective (A := R) (g.coeff 0)
  have hc_den_ne : c_den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc_den_mem
  have hc_denF_ne : algebraMap R F c_den ≠ 0 := fun h0 => hc_den_ne (hinj (by simpa using h0))
  have hc_num_ne : c_num ≠ 0 := by
    intro h0
    apply hg0_ne
    rw [← hc_div, h0, map_zero, zero_div]
  let aF := EuclideanDomain.gcdA pF qF
  let bF := EuclideanDomain.gcdB pF qF
  let a_int := integerNormalization R⁰ aF
  let b_int := integerNormalization R⁰ bF
  obtain ⟨da, hda_mem, hda_spec⟩ := integerNormalization_spec R⁰ aF
  obtain ⟨db, hdb_mem, hdb_spec⟩ := integerNormalization_spec R⁰ bF
  have hda_ne : (da : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hda_mem
  have hdb_ne : (db : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hdb_mem
  refine ⟨Polynomial.C ((db : R) * c_den) * a_int,
    Polynomial.C ((da : R) * c_den) * b_int,
    (da : R) * (db : R) * c_num,
    mul_ne_zero (mul_ne_zero hda_ne hdb_ne) hc_num_ne, ?_⟩
  apply Polynomial.map_injective (algebraMap R F) hinj
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  rw [hda_spec, hdb_spec, Algebra.smul_def, Algebra.smul_def,
    Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
  have hab : pF * aF + qF * bF = Polynomial.C (g.coeff 0) := by
    rw [← hg_eq_C]; exact (EuclideanDomain.gcd_eq_gcd_ab pF qF).symm
  have hc_eq : algebraMap R F c_den * g.coeff 0 = algebraMap R F c_num := by
    rw [← hc_div, mul_div_cancel₀ _ hc_denF_ne]
  calc Polynomial.C (algebraMap R F ((db : R) * c_den)) * (Polynomial.C (algebraMap R F da) * aF) * pF +
        Polynomial.C (algebraMap R F ((da : R) * c_den)) * (Polynomial.C (algebraMap R F db) * bF) * qF
      = Polynomial.C (algebraMap R F da * algebraMap R F db * algebraMap R F c_den) *
          (pF * aF + qF * bF) := by
        simp only [map_mul]; ring
    _ = Polynomial.C (algebraMap R F da * algebraMap R F db * (algebraMap R F c_den * g.coeff 0)) := by
        rw [hab, ← Polynomial.C_mul, mul_assoc]
    _ = Polynomial.C (algebraMap R F ((da : R) * (db : R) * c_num)) := by
        rw [hc_eq]
        simp only [map_mul]

/-- Canonical `K`-algebra equivalence `MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K)`
treating `X 0` as the outer indeterminate and `X 1` as the coefficient-ring indeterminate. -/
noncomputable def bivToPolyPoly (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial (Polynomial K) :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv
      (R := K) (A := MvPolynomial (Fin 1) K) (B := Polynomial K)
      ((MvPolynomial.finSuccEquiv K 0).trans
        (Polynomial.mapAlgEquiv
          (R := K) (A := MvPolynomial (Fin 0) K) (B := K)
          (MvPolynomial.isEmptyAlgEquiv K (Fin 0)))))

theorem bivToPolyPoly_X_one (K : Type*) [CommSemiring K] :
    bivToPolyPoly K (X 1) = Polynomial.C Polynomial.X := by
  let e₀ : MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K :=
    (MvPolynomial.finSuccEquiv K 0).trans
      (Polynomial.mapAlgEquiv (R := K) (MvPolynomial.isEmptyAlgEquiv K (Fin 0)))
  change Polynomial.mapAlgEquiv (R := K) e₀ ((MvPolynomial.finSuccEquiv K 1) (X (0 : Fin 1).succ)) =
    Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ]
  change (Polynomial.C (X (0 : Fin 1))).map e₀.toAlgHom.toRingHom = Polynomial.C Polynomial.X
  rw [Polynomial.map_C]
  congr 1
  change e₀ (X 0) = Polynomial.X
  dsimp [e₀]
  rw [MvPolynomial.finSuccEquiv_X_zero]
  change Polynomial.X.map (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toAlgHom.toRingHom = Polynomial.X
  simp

theorem bivToPolyPoly_symm_C (K : Type*) [CommSemiring K] (r : Polynomial K) :
    (bivToPolyPoly K).symm (Polynomial.C r) = Polynomial.aeval (X (1 : Fin 2)) r := by
  let φ₁ : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
    (bivToPolyPoly K).symm.toAlgHom.comp (Polynomial.CAlgHom)
  let φ₂ : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K :=
    Polynomial.aeval (X (1 : Fin 2))
  have hφ : φ₁ = φ₂ := by
    apply Polynomial.algHom_ext
    change (bivToPolyPoly K).symm (Polynomial.C Polynomial.X) =
      Polynomial.aeval (X (1 : Fin 2)) Polynomial.X
    rw [Polynomial.aeval_X, ← bivToPolyPoly_X_one K]
    exact (bivToPolyPoly K).symm_apply_apply (X 1)
  exact congrArg (fun f : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K => f r) hφ

/-- Elimination of `X 0` and `X 1` separately for coprime bivariate polynomials over a field `K`. -/
theorem exists_univariate_eliminants_of_isRelPrime {K : Type*} [Field K]
    {P Q : MvPolynomial (Fin 2) K} (hPQ : IsRelPrime P Q) :
    (∃ A₁ B₁ : MvPolynomial (Fin 2) K, ∃ R₁ : Polynomial K,
      R₁ ≠ 0 ∧ A₁ * P + B₁ * Q = Polynomial.aeval (X (0 : Fin 2)) R₁) ∧
    (∃ A₂ B₂ : MvPolynomial (Fin 2) K, ∃ R₂ : Polynomial K,
      R₂ ≠ 0 ∧ A₂ * P + B₂ * Q = Polynomial.aeval (X (1 : Fin 2)) R₂) := by
  classical
  have h_elim_X1 : ∀ {P' Q' : MvPolynomial (Fin 2) K}, IsRelPrime P' Q' →
      ∃ A B : MvPolynomial (Fin 2) K, ∃ R : Polynomial K,
        R ≠ 0 ∧ A * P' + B * Q' = Polynomial.aeval (X (1 : Fin 2)) R := by
    intro P' Q' h'
    let e := bivToPolyPoly K
    have he_rel : IsRelPrime (e P') (e Q') := by
      intro d hdP hdQ
      have hd : e.symm d ∣ P' ∧ e.symm d ∣ Q' := by
        constructor
        · rcases hdP with ⟨c, hc⟩
          exact ⟨e.symm c, by rw [← map_mul, ← hc, e.symm_apply_apply]⟩
        · rcases hdQ with ⟨c, hc⟩
          exact ⟨e.symm c, by rw [← map_mul, ← hc, e.symm_apply_apply]⟩
      have hu : IsUnit (e.symm d) := h' hd.1 hd.2
      simpa using hu.map e.toAlgHom.toRingHom.toMonoidHom
    obtain ⟨A, B, R, hR_ne, hAB⟩ := exists_bezout_C_of_isRelPrime he_rel
    refine ⟨e.symm A, e.symm B, R, hR_ne, ?_⟩
    have hsymm := congrArg e.symm hAB
    simp only [map_add, map_mul, AlgEquiv.symm_apply_apply] at hsymm
    rwa [bivToPolyPoly_symm_C] at hsymm
  refine ⟨?_, h_elim_X1 hPQ⟩
  let sw : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  have hsw_invol : ∀ G : MvPolynomial (Fin 2) K, sw (sw G) = G := by
    intro G
    dsimp [sw]
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_rename]
    have hswap : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by
      ext i; simp
    rw [hswap, MvPolynomial.rename_id_apply]
  have hsw_rel : IsRelPrime (sw P) (sw Q) := by
    intro d hdP hdQ
    have hd1 : sw d ∣ P := by
      rcases hdP with ⟨c, hc⟩
      exact ⟨sw c, by rw [← map_mul, ← hc, hsw_invol]⟩
    have hd2 : sw d ∣ Q := by
      rcases hdQ with ⟨c, hc⟩
      exact ⟨sw c, by rw [← map_mul, ← hc, hsw_invol]⟩
    have hu : IsUnit (sw d) := hPQ hd1 hd2
    simpa [hsw_invol d] using hu.map sw.toAlgHom.toRingHom.toMonoidHom
  obtain ⟨A, B, R₁, hR₁_ne, hAB⟩ := h_elim_X1 hsw_rel
  refine ⟨sw A, sw B, R₁, hR₁_ne, ?_⟩
  have h := congrArg sw hAB
  simp only [map_add, map_mul, hsw_invol] at h
  have haev : sw (Polynomial.aeval (X (1 : Fin 2)) R₁) = Polynomial.aeval (X (0 : Fin 2)) R₁ := by
    have hcomp : sw.toAlgHom.comp (Polynomial.aeval (X (1 : Fin 2))) =
        Polynomial.aeval (X (0 : Fin 2)) := by
      apply Polynomial.algHom_ext
      simp [sw]
    exact congrArg (fun f : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K => f R₁) hcomp
  rwa [haev] at h

end BezoutElimination

section CoprimalityAndFullness

/-- Over an algebraically closed field `L`, a prime polynomial `π ∈ L[x, y]` dividing `R(F)` for a
nonzero univariate polynomial `R ∈ L[T]` divides `F - C α` for some `α ∈ L`. -/
theorem exists_dvd_sub_C_of_prime_dvd_aeval {L : Type*} [Field L] [IsAlgClosed L]
    {π F : MvPolynomial (Fin 2) L} (hπ : Prime π) {R : Polynomial L} (hR : R ≠ 0)
    (hdvd : π ∣ Polynomial.aeval F R) :
    ∃ α : L, π ∣ F - MvPolynomial.C α := by
  induction hn : R.natDegree using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases hdeg0 : R.degree = 0
    · exfalso
      have hRC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hdeg0
      have hc0 : R.coeff 0 ≠ 0 := fun h0 => hR (by rw [hRC, h0, Polynomial.C_0])
      rw [hRC, Polynomial.aeval_C] at hdvd
      have hu : IsUnit ((algebraMap L (MvPolynomial (Fin 2) L)) (R.coeff 0)) :=
        (Ne.isUnit hc0).map (algebraMap L (MvPolynomial (Fin 2) L))
      exact hπ.not_isUnit (isUnit_of_dvd_unit hdvd hu)
    · obtain ⟨α, hα⟩ := IsAlgClosed.exists_root R hdeg0
      obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hα
      have hQ_ne : Q ≠ 0 := fun h0 => hR (by simp [hQ, h0])
      have hfactor : Polynomial.aeval F R = (F - MvPolynomial.C α) * Polynomial.aeval F Q := by
        rw [hQ, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        rfl
      rw [hfactor] at hdvd
      rcases hπ.dvd_or_dvd hdvd with h1 | h2
      · exact ⟨α, h1⟩
      · have hX_ne : (Polynomial.X - Polynomial.C α : Polynomial L) ≠ 0 :=
          Polynomial.X_sub_C_ne_zero α
        have hnd : R.natDegree = 1 + Q.natDegree := by
          rw [hQ, Polynomial.natDegree_mul hX_ne hQ_ne, Polynomial.natDegree_X_sub_C]
        exact ih Q.natDegree (by omega) hQ_ne h2 rfl

/-- **Coprimality Preservation for Planar Keller Pairs**: over any characteristic-zero field `K`,
if `(F₁, F₂)` is a planar Keller pair and `IsRelPrime P Q` in `K[u₁, u₂]`, then
`IsRelPrime (P(F₁, F₂)) (Q(F₁, F₂))` in `K[x, y]`. -/
theorem isRelPrime_aeval_of_isPlanarKellerPair {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ P Q : MvPolynomial (Fin 2) K} (hKeller : IsPlanarKellerPair F₁ F₂)
    (hPQ : IsRelPrime P Q) :
    IsRelPrime (MvPolynomial.aeval ![F₁, F₂] P) (MvPolynomial.aeval ![F₁, F₂] Q) := by
  obtain ⟨⟨A₁, B₁, R₁, hR₁_ne, hEq₁⟩, ⟨A₂, B₂, R₂, hR₂_ne, hEq₂⟩⟩ :=
    exists_univariate_eliminants_of_isRelPrime hPQ
  rcases hKeller with ⟨κ, hκ⟩
  intro d hdP hdQ
  by_contra hd_nonunit
  have hd_ne : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hdP hdQ
    have hinj := aeval_injective_of_isPlanarKellerPair ⟨κ, hκ⟩
    have hP0 : P = 0 := hinj (by simpa using hdP)
    have hQ0 : Q = 0 := hinj (by simpa using hdQ)
    subst hP0 hQ0
    exact not_isUnit_zero (hPQ dvd_rfl dvd_rfl)
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  let mapL : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) L := MvPolynomial.map ι
  have hmapL_inj : Function.Injective mapL := MvPolynomial.map_injective ι ι.injective
  have hdL_ne : mapL d ≠ 0 := fun h0 => hd_ne (hmapL_inj (by simpa using h0))
  have hdL_nonunit : ¬ IsUnit (mapL d) := by
    intro hu
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
    rcases hu with ⟨cL, hcL_unit, hcL_eq⟩
    have hd_eq_C : d = MvPolynomial.C (MvPolynomial.constantCoeff d) := by
      apply hmapL_inj
      change mapL d = MvPolynomial.map ι (MvPolynomial.C (MvPolynomial.constantCoeff d))
      rw [hcL_eq, MvPolynomial.map_C]
      have h0 := congrArg MvPolynomial.constantCoeff hcL_eq
      have hmap_cc : MvPolynomial.constantCoeff (mapL d) = ι (MvPolynomial.constantCoeff d) := by
        simp [mapL, MvPolynomial.constantCoeff_map]
      have hcc_C : MvPolynomial.constantCoeff (MvPolynomial.C cL : MvPolynomial (Fin 2) L) = cL := by
        simp
      rw [hmap_cc, hcc_C] at h0
      rw [← h0]
    have hc0 : MvPolynomial.constantCoeff d ≠ 0 :=
      fun h0 => hd_ne (by rw [hd_eq_C, h0, map_zero])
    exact hd_nonunit (hd_eq_C ▸ (Ne.isUnit hc0).map MvPolynomial.C)
  obtain ⟨π, hπ_irr, hπ_dvd_d⟩ := WfDvdMonoid.exists_irreducible_factor hdL_nonunit hdL_ne
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  have hev₁ := congrArg (MvPolynomial.aeval (R := K) ![F₁, F₂]) hEq₁
  have hev₂ := congrArg (MvPolynomial.aeval (R := K) ![F₁, F₂]) hEq₂
  have haev_R₁ : MvPolynomial.aeval ![F₁, F₂]
      (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) R₁) =
      Polynomial.aeval F₁ R₁ := by
    have hcomp : (MvPolynomial.aeval ![F₁, F₂]).comp
        (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K)) =
        Polynomial.aeval F₁ := by
      apply Polynomial.algHom_ext
      simp
    exact congrArg (fun f : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K => f R₁) hcomp
  have haev_R₂ : MvPolynomial.aeval ![F₁, F₂]
      (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) R₂) =
      Polynomial.aeval F₂ R₂ := by
    have hcomp : (MvPolynomial.aeval ![F₁, F₂]).comp
        (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)) =
        Polynomial.aeval F₂ := by
      apply Polynomial.algHom_ext
      simp
    exact congrArg (fun f : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K => f R₂) hcomp
  simp only [map_add, map_mul, haev_R₁] at hev₁
  simp only [map_add, map_mul, haev_R₂] at hev₂
  have hd_dvd_R₁ : d ∣ Polynomial.aeval F₁ R₁ := by
    rw [← hev₁]
    exact dvd_add (dvd_mul_of_dvd_right hdP _) (dvd_mul_of_dvd_right hdQ _)
  have hd_dvd_R₂ : d ∣ Polynomial.aeval F₂ R₂ := by
    rw [← hev₂]
    exact dvd_add (dvd_mul_of_dvd_right hdP _) (dvd_mul_of_dvd_right hdQ _)
  have hmap_poly : ∀ (F : MvPolynomial (Fin 2) K) (R : Polynomial K),
      mapL (Polynomial.aeval F R) = Polynomial.aeval (mapL F) (R.map ι) := by
    intro F R
    induction R using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      simp [mapL, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hπ_dvd_R₁ : π ∣ Polynomial.aeval (mapL F₁) (R₁.map ι) := by
    rw [← hmap_poly]
    exact hπ_dvd_d.trans (map_dvd mapL hd_dvd_R₁)
  have hπ_dvd_R₂ : π ∣ Polynomial.aeval (mapL F₂) (R₂.map ι) := by
    rw [← hmap_poly]
    exact hπ_dvd_d.trans (map_dvd mapL hd_dvd_R₂)
  have hR₁L_ne : R₁.map ι ≠ 0 := fun h0 =>
    hR₁_ne (Polynomial.map_injective ι ι.injective (by simpa using h0))
  have hR₂L_ne : R₂.map ι ≠ 0 := fun h0 =>
    hR₂_ne (Polynomial.map_injective ι ι.injective (by simpa using h0))
  obtain ⟨α, hα⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ_prime hR₁L_ne hπ_dvd_R₁
  obtain ⟨β, hβ⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ_prime hR₂L_ne hπ_dvd_R₂
  have hπ_jb : π ∣ jacobianBracket (mapL F₁) (mapL F₂) :=
    dvd_jacobianBracket_of_dvd_sub_C hα hβ
  have hmap_pderiv : ∀ (i : Fin 2) (G : MvPolynomial (Fin 2) K),
      pderiv i (mapL G) = mapL (pderiv i G) := by
    intro i G
    induction G using MvPolynomial.induction_on with
    | C a => simp [mapL]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp]
      by_cases hij : j = i
      · subst hij; simp [mapL]
      · simp [mapL, pderiv_X, hij]
  have hjb_map : jacobianBracket (mapL F₁) (mapL F₂) = MvPolynomial.C (ι κ) := by
    unfold jacobianBracket
    rw [hmap_pderiv, hmap_pderiv, hmap_pderiv, hmap_pderiv]
    have := congrArg mapL hκ
    unfold jacobianBracket at this
    simpa [mapL, map_sub, map_mul] using this
  rw [hjb_map] at hπ_jb
  have hκL_unit : IsUnit (MvPolynomial.C (ι κ) : MvPolynomial (Fin 2) L) :=
    ((Ne.isUnit κ.ne_zero).map ι).map MvPolynomial.C
  exact hπ_prime.not_isUnit (isUnit_of_dvd_unit hπ_jb hκL_unit)

/-- Non-unit polynomials remain non-units upon composition with a planar Keller pair. -/
theorem not_isUnit_aeval_of_not_isUnit {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ M : MvPolynomial (Fin 2) K} (hKeller : IsPlanarKellerPair F₁ F₂)
    (hM : ¬ IsUnit M) :
    ¬ IsUnit (MvPolynomial.aeval ![F₁, F₂] M) := by
  intro hu
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
  rcases hu with ⟨c, hc_unit, hc_eq⟩
  have hMc : M = MvPolynomial.C c :=
    aeval_injective_of_isPlanarKellerPair hKeller (by simpa using hc_eq)
  exact hM (hMc ▸ hc_unit.map MvPolynomial.C)

/-- **Squarefreeness Preservation for Planar Keller Pairs**: over any characteristic-zero field `K`,
if `(F₁, F₂)` is a planar Keller pair and `M ∈ K[u₁, u₂]` is irreducible, then `M(F₁, F₂)` is
squarefree and not a unit in `K[x, y]`. -/
theorem squarefree_aeval_of_irreducible {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ M : MvPolynomial (Fin 2) K} (hKeller : IsPlanarKellerPair F₁ F₂)
    (hM : Irreducible M) :
    Squarefree (MvPolynomial.aeval ![F₁, F₂] M) ∧
      ¬ IsUnit (MvPolynomial.aeval ![F₁, F₂] M) := by
  refine ⟨?_, not_isUnit_aeval_of_not_isUnit hKeller hM.not_isUnit⟩
  intro d hd
  by_contra hd_nonunit
  have hM_td : 0 < M.totalDegree := by
    by_contra hle
    have htd0 : M.totalDegree = 0 := Nat.eq_zero_of_not_pos hle
    have hMc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
    have hc : M.coeff 0 ≠ 0 := fun h0 => hM.ne_zero (by rw [hMc, h0, map_zero])
    exact hM.not_isUnit (hMc ▸ (Ne.isUnit hc).map MvPolynomial.C)
  have hcop_deriv : ∀ {i : Fin 2}, pderiv i M ≠ 0 → IsRelPrime M (pderiv i M) := by
    intro i hdi
    refine (Irreducible.isRelPrime_iff_not_dvd hM).mpr ?_
    intro hdvd
    have hlt := totalDegree_pderiv_lt_of_ne_zero hdi
    rcases hdvd with ⟨Q, hQ⟩
    have hQ_ne : Q ≠ 0 := fun h0 => hdi (by simp [hQ, h0])
    have htd_mul := MvPolynomial.totalDegree_mul_of_isDomain hM.ne_zero hQ_ne
    rw [← hQ] at htd_mul
    omega
  rcases hKeller with ⟨κ, hκ⟩
  have hκ_unit : IsUnit (MvPolynomial.C (κ : K) : MvPolynomial (Fin 2) K) :=
    (Ne.isUnit κ.ne_zero).map MvPolynomial.C
  rcases hd with ⟨H, hH⟩
  rcases exists_pderiv_ne_zero_of_totalDegree_pos hM_td with hd0 | hd1
  · have hrel := isRelPrime_aeval_of_isPlanarKellerPair ⟨κ, hκ⟩ (hcop_deriv hd0)
    have hd_M : d ∣ MvPolynomial.aeval ![F₁, F₂] M := ⟨d * H, by linear_combination hH⟩
    have hjb := jacobianBracket_X_right F₁ F₂ M
    rw [hH, hκ, jacobianBracket_mul_left, jacobianBracket_mul_left] at hjb
    have hd_rhs : d ∣ MvPolynomial.aeval ![F₁, F₂] (pderiv 0 M) * MvPolynomial.C (κ : K) := by
      rw [← hjb]
      exact ⟨d * jacobianBracket H F₂ + H * jacobianBracket d F₂ + H * jacobianBracket d F₂, by ring⟩
    rcases hκ_unit with ⟨u, hu⟩
    have hd_deriv : d ∣ MvPolynomial.aeval ![F₁, F₂] (pderiv 0 M) := by
      rcases hd_rhs with ⟨W, hW⟩
      refine ⟨W * ↑u⁻¹, ?_⟩
      calc MvPolynomial.aeval ![F₁, F₂] (pderiv 0 M)
          = MvPolynomial.aeval ![F₁, F₂] (pderiv 0 M) * (↑u * ↑u⁻¹) := by simp
        _ = (MvPolynomial.aeval ![F₁, F₂] (pderiv 0 M) * MvPolynomial.C (κ : K)) * ↑u⁻¹ := by
          rw [← hu, mul_assoc]
        _ = d * (W * ↑u⁻¹) := by rw [hW, mul_assoc]
    exact hd_nonunit (hrel hd_M hd_deriv)
  · have hrel := isRelPrime_aeval_of_isPlanarKellerPair ⟨κ, hκ⟩ (hcop_deriv hd1)
    have hd_M : d ∣ MvPolynomial.aeval ![F₁, F₂] M := ⟨d * H, by linear_combination hH⟩
    have hjb := jacobianBracket_X_left F₁ F₂ M
    rw [hH, hκ, jacobianBracket_mul_right, jacobianBracket_mul_right] at hjb
    have hd_rhs : d ∣ MvPolynomial.aeval ![F₁, F₂] (pderiv 1 M) * MvPolynomial.C (κ : K) := by
      rw [← hjb]
      exact ⟨d * jacobianBracket F₁ H + H * jacobianBracket F₁ d + H * jacobianBracket F₁ d, by ring⟩
    rcases hκ_unit with ⟨u, hu⟩
    have hd_deriv : d ∣ MvPolynomial.aeval ![F₁, F₂] (pderiv 1 M) := by
      rcases hd_rhs with ⟨W, hW⟩
      refine ⟨W * ↑u⁻¹, ?_⟩
      calc MvPolynomial.aeval ![F₁, F₂] (pderiv 1 M)
          = MvPolynomial.aeval ![F₁, F₂] (pderiv 1 M) * (↑u * ↑u⁻¹) := by simp
        _ = (MvPolynomial.aeval ![F₁, F₂] (pderiv 1 M) * MvPolynomial.C (κ : K)) * ↑u⁻¹ := by
          rw [← hu, mul_assoc]
        _ = d * (W * ↑u⁻¹) := by rw [hW, mul_assoc]
    exact hd_nonunit (hrel hd_M hd_deriv)

/-- **Planar Keller Algebraic Fullness (`K(F₁, F₂) ∩ K[x, y] = K[F₁, F₂]`)**:
over any characteristic-zero field `K`, if `(F₁, F₂)` is a planar Keller pair and a polynomial
`G ∈ K[x, y]` satisfies `Q(F₁, F₂) * G = P(F₁, F₂)` with `Q ≠ 0`, then `G ∈ K[F₁, F₂]`. -/
theorem planar_keller_algebraic_fullness {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ P Q G : MvPolynomial (Fin 2) K} (hKeller : IsPlanarKellerPair F₁ F₂)
    (hQ : Q ≠ 0) (hEq : MvPolynomial.aeval ![F₁, F₂] Q * G = MvPolynomial.aeval ![F₁, F₂] P) :
    ∃ R : MvPolynomial (Fin 2) K, G = MvPolynomial.aeval ![F₁, F₂] R := by
  induction hn : Q.totalDegree using Nat.strong_induction_on generalizing P Q with
  | h n ih =>
    by_cases hrel : IsRelPrime P Q
    · have hrel_ev := isRelPrime_aeval_of_isPlanarKellerPair hKeller hrel
      have hQ_ev_unit : IsUnit (MvPolynomial.aeval ![F₁, F₂] Q) :=
        hrel_ev ⟨G, hEq.symm⟩ dvd_rfl
      have hQ_unit : IsUnit Q := by
        by_contra hnu
        exact not_isUnit_aeval_of_not_isUnit hKeller hnu hQ_ev_unit
      rcases hQ_unit with ⟨u, rfl⟩
      refine ⟨↑u⁻¹ * P, ?_⟩
      rw [map_mul]
      have hu_ev : MvPolynomial.aeval ![F₁, F₂] (↑u : MvPolynomial (Fin 2) K) *
          MvPolynomial.aeval ![F₁, F₂] (↑u⁻¹ : MvPolynomial (Fin 2) K) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      calc G = (MvPolynomial.aeval ![F₁, F₂] (↑u⁻¹ : MvPolynomial (Fin 2) K) *
            MvPolynomial.aeval ![F₁, F₂] (↑u : MvPolynomial (Fin 2) K)) * G := by
            rw [mul_comm (MvPolynomial.aeval _ _), hu_ev, one_mul]
        _ = MvPolynomial.aeval ![F₁, F₂] (↑u⁻¹ : MvPolynomial (Fin 2) K) *
              (MvPolynomial.aeval ![F₁, F₂] (↑u : MvPolynomial (Fin 2) K) * G) := by ring
        _ = MvPolynomial.aeval ![F₁, F₂] (↑u⁻¹ : MvPolynomial (Fin 2) K) *
              MvPolynomial.aeval ![F₁, F₂] P := by rw [hEq]
    · unfold IsRelPrime at hrel
      push Not at hrel
      rcases hrel with ⟨d, hdP, hdQ, hd_nonunit⟩
      rcases hdP with ⟨P₁, rfl⟩
      rcases hdQ with ⟨Q₁, rfl⟩
      have hd_ne : d ≠ 0 := fun h0 => hQ (by simp [h0])
      have hQ₁_ne : Q₁ ≠ 0 := fun h0 => hQ (by simp [h0])
      have hd_td_pos : 0 < d.totalDegree := by
        by_contra hle
        have htd0 : d.totalDegree = 0 := Nat.eq_zero_of_not_pos hle
        have hdc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
        have hc : d.coeff 0 ≠ 0 := fun h0 => hd_ne (by rw [hdc, h0, map_zero])
        exact hd_nonunit (hdc ▸ (Ne.isUnit hc).map MvPolynomial.C)
      have htd_mul : (d * Q₁).totalDegree = d.totalDegree + Q₁.totalDegree :=
        MvPolynomial.totalDegree_mul_of_isDomain hd_ne hQ₁_ne
      have hdev_ne : MvPolynomial.aeval ![F₁, F₂] d ≠ 0 := fun h0 =>
        hd_ne (aeval_injective_of_isPlanarKellerPair hKeller (by simpa using h0))
      have hEq₁ : MvPolynomial.aeval ![F₁, F₂] Q₁ * G = MvPolynomial.aeval ![F₁, F₂] P₁ := by
        apply mul_left_cancel₀ hdev_ne
        calc MvPolynomial.aeval ![F₁, F₂] d * (MvPolynomial.aeval ![F₁, F₂] Q₁ * G)
            = MvPolynomial.aeval ![F₁, F₂] (d * Q₁) * G := by rw [map_mul, mul_assoc]
          _ = MvPolynomial.aeval ![F₁, F₂] (d * P₁) := hEq
          _ = MvPolynomial.aeval ![F₁, F₂] d * MvPolynomial.aeval ![F₁, F₂] P₁ := by rw [map_mul]
      exact ih Q₁.totalDegree (by omega) hQ₁_ne hEq₁ rfl

/-- **Keller's Birational Jacobian Theorem (1939)**: over any characteristic-zero field `K`, if
`(F₁, F₂)` is a planar Keller pair whose rational function field `K(F₁, F₂)` contains `x = X 0` and
`y = X 1`, then `K[F₁, F₂] = K[x, y]` (`Algebra.adjoin K {F₁, F₂} = ⊤`), so `(F₁, F₂)` has a
polynomial inverse. -/
theorem keller_birational_theorem_1939 {K : Type*} [Field K] [CharZero K]
    {F₁ F₂ : MvPolynomial (Fin 2) K} (hKeller : IsPlanarKellerPair F₁ F₂)
    (hx : ∃ P₀ Q₀ : MvPolynomial (Fin 2) K,
      Q₀ ≠ 0 ∧ MvPolynomial.aeval ![F₁, F₂] Q₀ * X 0 = MvPolynomial.aeval ![F₁, F₂] P₀)
    (hy : ∃ P₁ Q₁ : MvPolynomial (Fin 2) K,
      Q₁ ≠ 0 ∧ MvPolynomial.aeval ![F₁, F₂] Q₁ * X 1 = MvPolynomial.aeval ![F₁, F₂] P₁) :
    Algebra.adjoin K ({F₁, F₂} : Set (MvPolynomial (Fin 2) K)) = ⊤ := by
  rcases hx with ⟨P₀, Q₀, hQ₀, hxEq⟩
  rcases hy with ⟨P₁, Q₁, hQ₁, hyEq⟩
  obtain ⟨R₀, hR₀⟩ := planar_keller_algebraic_fullness hKeller hQ₀ hxEq
  obtain ⟨R₁, hR₁⟩ := planar_keller_algebraic_fullness hKeller hQ₁ hyEq
  rw [eq_top_iff]
  intro G _
  have hmem_range : ∀ R : MvPolynomial (Fin 2) K,
      MvPolynomial.aeval ![F₁, F₂] R ∈
        Algebra.adjoin K ({F₁, F₂} : Set (MvPolynomial (Fin 2) K)) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine mul_mem hp ?_
      fin_cases i
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
  have hG : G = MvPolynomial.aeval ![F₁, F₂] (MvPolynomial.aeval ![R₀, R₁] G) := by
    have hcomp : (MvPolynomial.aeval ![F₁, F₂]).comp (MvPolynomial.aeval ![R₀, R₁]) =
        AlgHom.id K (MvPolynomial (Fin 2) K) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [← hR₀]
      · simp [← hR₁]
    exact (congrArg (fun f => f G) hcomp).symm
  rw [hG]
  exact hmem_range _

end CoprimalityAndFullness

end TruthMines.PlanarJacobianCremona
