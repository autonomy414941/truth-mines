/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.OddVeluCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ComplexSurjectivity
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.RealUniformization
public import TruthMines.Results.AllRationalCmBsdRegulator.VeluCmEndomorphism
public import TruthMines.Results.AllRationalCmBsdRegulator.CmOrbitBasisAndBashmakovSah

/-!
# Analytic Weierstrass ODE Identification of Vélu CM Endomorphisms and Quadratic-Twist Transport

Completes the bridge from `cert : OddVeluKernelCert` to `RationalModelCmEndoData L A B`:

1. **Complex Cyclic Kernel Subgroup & Kohel `Y`-Derivative (`exists_cert_complex_kernel_subgroup`,
   `veluX_hasDerivAt`, `veluY_eq_kohelYNum_div`)**:
   Constructs the order-`q_norm` cyclic subgroup `G_C ⊂ E₀(ℂ)` from `cert.hPointOrderAndOrbit` and
   `cert.hgen_cover`, proves `veluDenPoly (veluXCoordSet G_C) = cert.hPoly s_C`, and equates
   `veluY` with `y · (kohelYNum cert s_C).eval x / (cert.hPoly s_C).eval x ^ 3`.
2. **Second-Order Weierstrass ODE Uniqueness & Global Uniformization Identity
   (`weierstrass_uniqueness_of_ode_and_pole`, `certComplexPointFun_ellipticParamPoint`)**:
   Identifies the normalized Kohel–Vélu map globally on all of `ℂ` (including `Λ` and `ker([α])`)
   with `z ↦ ellipticParamPoint (α * z)`, deducing group additivity and
   `φ² - cert.t_tr • φ + cert.q_norm • id = 0` over every field `F` embedding into `ℂ`.
3. **Direct Quadratic-Twist Transport (`exists_galois_closure_and_rationalModelCmEndoData_of_cert`)**:
   Transports `certEndoHom` via `shortHomothetyEquiv` onto any rational short integral model
   `shortWeierstrassCurve A B` with `j = cert.j_num` over a Galois closure `L ⊇ K` (covering both
   positive and negative rational quadratic twists without period comparisons).
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace TruthMines.Results.AllRationalCmBsdRegulator

open Complex Polynomial Filter Topology Metric WeierstrassCurve WeierstrassCurve.Affine
open NumberField TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Results.MultiplicativeBsdRegulator
open TruthMines.Results.UniversalBsdRegulatorAndPeriods
open TruthMines.Results.NumberFieldBsdRegulatorAndPeriods
open scoped BigOperators Polynomial Topology

/-! ## Section 1: Complex Cyclic Kernel Subgroup and Kohel Derivative Formula -/

section ComplexKernelSubgroupAndKohelY

private lemma monic_prod_X_sub_C_dvd_of_roots (S : Finset ℂ) {P : Polynomial ℂ}
    (hroots : ∀ a ∈ S, P.eval a = 0) :
    veluDenPoly S ∣ P := by
  induction S using Finset.induction_on with
  | empty =>
    unfold veluDenPoly; simp
  | @insert a₀ S' ha₀ ih =>
    obtain ⟨Q, hPQ⟩ := ih (fun a ha ↦ hroots a (Finset.mem_insert_of_mem ha))
    have ha₀_eval : P.eval a₀ = 0 := hroots a₀ (Finset.mem_insert_self a₀ S')
    rw [hPQ, eval_mul] at ha₀_eval
    have hden_ne : (veluDenPoly S').eval a₀ ≠ 0 := veluDenPoly_eval_ne_zero ha₀
    have hQ0 : Q.eval a₀ = 0 := (mul_eq_zero.mp ha₀_eval).resolve_left hden_ne
    obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
    refine ⟨R, ?_⟩
    unfold veluDenPoly at hPQ ⊢
    rw [Finset.prod_insert ha₀, hPQ, hQR]
    ring

private lemma monic_eq_of_dvd_of_natDegree_eq {P Q : Polynomial ℂ}
    (hP : P.Monic) (hQ : Q.Monic) (hdvd : P ∣ Q) (hdeg : P.natDegree = Q.natDegree) :
    P = Q := by
  obtain ⟨R, hQR⟩ := hdvd
  have hR_ne0 : R ≠ 0 := by
    rintro rfl; rw [mul_zero] at hQR; exact hQ.ne_zero hQR
  have hsum : Q.natDegree = P.natDegree + R.natDegree := by
    rw [hQR]; exact Polynomial.natDegree_mul hP.ne_zero hR_ne0
  have hR_deg : R.natDegree = 0 := by omega
  have hR_eq : R = C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
  have hR_lc : R.leadingCoeff = 1 := by
    have h1 : Q.leadingCoeff = 1 := hQ.leadingCoeff
    rw [hQR, Polynomial.leadingCoeff_mul, hP.leadingCoeff, one_mul] at h1
    exact h1
  rw [Polynomial.leadingCoeff, hR_deg] at hR_lc
  rw [hQR, hR_eq, hR_lc, C_1, mul_one]

private lemma shortPointX_neg_eq {F : Type} [Field F] {A B : F}
    (Q : (shortWeierstrassCurve A B).toAffine.Point) :
    shortPointX (-Q) = shortPointX Q := by
  cases Q with
  | zero => rfl
  | some x y hns => rw [Affine.Point.neg_some]; rfl

theorem exists_cert_complex_kernel_subgroup (cert : OddVeluKernelCert)
    {s_C : ℂ} (hs_C : s_C ^ 2 = (cert.d_sq : ℂ)) :
    ∃ G_C : Finset (shortWeierstrassCurve (cert.A₀ : ℂ) (cert.B₀ : ℂ)).toAffine.Point,
      IsOddOrderFiniteSubgroup G_C ∧
      (∀ Q ∈ G_C, cert.q_norm • Q = 0) ∧
      (veluXCoordSet G_C).card = cert.m ∧
      veluDenPoly (veluXCoordSet G_C) = cert.hPoly s_C ∧
      (∀ {x y : ℂ} (_hns : (shortWeierstrassCurve (cert.A₀ : ℂ) (cert.B₀ : ℂ)).toAffine.Nonsingular x y),
        x ∈ veluXCoordSet G_C → y ≠ 0) := by
  classical
  let E_C := shortWeierstrassCurve (cert.A₀ : ℂ) (cert.B₀ : ℂ)
  let _ : (shortWeierstrassCurve (cert.A₀ : ℚ) (cert.B₀ : ℚ)).IsElliptic := cert.hEll
  let _ : E_C.IsElliptic := shortCharZero_isElliptic_of_rat cert.A₀ cert.B₀
  have hH_deg : (cert.hPoly s_C).degree ≠ 0 := by
    have hm : Polynomial.Monic (cert.hPoly s_C) := cert.hPoly_monic s_C
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hm), cert.hPoly_deg s_C]
    exact Nat.cast_ne_zero.mpr cert.hm_pos.ne'
  obtain ⟨a₀, ha₀_root⟩ := IsAlgClosed.exists_root (cert.hPoly s_C) hH_deg
  have ha₀_eval : (cert.hPoly s_C).eval a₀ = 0 := ha₀_root
  let rhs₀ : ℂ := a₀ ^ 3 + (cert.A₀ : ℂ) * a₀ + (cert.B₀ : ℂ)
  obtain ⟨b₀, hb₀_sq⟩ := IsAlgClosed.isSquare rhs₀
  have hb₀_pow : b₀ ^ 2 = rhs₀ := by rw [sq]; exact hb₀_sq.symm
  have hns₀ : E_C.toAffine.Nonsingular a₀ b₀ := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    dsimp [E_C, shortWeierstrassCurve]
    linear_combination hb₀_pow
  let Q₀ : E_C.toAffine.Point := Point.some a₀ b₀ hns₀
  have hQ₀_ne0 : Q₀ ≠ 0 := fun h ↦ nomatch h
  have hQ₀_ord : cert.q_norm • Q₀ = 0 := (cert.hPointOrderAndOrbit hs_C ha₀_eval hns₀).2.1
  have horbit : ∀ r : ℕ, ∃ (x_r y_r : ℂ) (hns_r : E_C.toAffine.Nonsingular x_r y_r),
      (cert.gen_g ^ r) • Q₀ = Point.some x_r y_r hns_r ∧
      (cert.hPoly s_C).eval x_r = 0 := by
    intro r
    induction r with
    | zero =>
      exact ⟨a₀, b₀, hns₀, by simp [Q₀], ha₀_eval⟩
    | succ r ih =>
      obtain ⟨x_r, y_r, hns_r, hr_eq, hr_eval⟩ := ih
      obtain ⟨_, _, x_g, y_g, hns_g, hg_eq, hg_eval⟩ :=
        cert.hPointOrderAndOrbit hs_C hr_eval hns_r
      refine ⟨x_g, y_g, hns_g, ?_, hg_eval⟩
      rw [pow_succ', mul_nsmul', hr_eq, hg_eq]
  have hprim : ∀ {k : ℕ}, 1 ≤ k → k < cert.q_norm → k • Q₀ ≠ 0 := by
    intro k hk1 hk_lt hk0
    have hcop_nat : Nat.Coprime k cert.q_norm :=
      (cert.hq_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
        not_le_of_gt hk_lt (Nat.le_of_dvd (by omega) hdvd)).symm
    obtain ⟨u, v, huv⟩ := hcop_nat.isCoprime
    have h1 : (1 : ℤ) • Q₀ = u • ((k : ℤ) • Q₀) + v • ((cert.q_norm : ℤ) • Q₀) := by
      rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, huv]
    rw [one_zsmul, natCast_zsmul, hk0, zsmul_zero, natCast_zsmul, hQ₀_ord, zsmul_zero,
      add_zero] at h1
    exact hQ₀_ne0 h1
  let φ : ℕ → E_C.toAffine.Point := fun k ↦ k • Q₀
  have hφ0 : φ 0 = 0 := zero_nsmul Q₀
  have hφ_add : ∀ a b : ℕ, φ (a + b) = φ a + φ b := fun a b ↦ add_nsmul Q₀ a b
  have hφ_mul_q : ∀ d : ℕ, φ (cert.q_norm * d) = 0 := by
    intro d
    dsimp [φ]
    rw [mul_comm, mul_nsmul', hQ₀_ord, nsmul_zero]
  have hφ_mod : ∀ n : ℕ, φ n = φ (n % cert.q_norm) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n cert.q_norm]
    rw [hφ_add, hφ_mul_q, zero_add]
  have hφ_inj : Set.InjOn φ (Finset.range cert.q_norm) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : φ (j - i) = 0 := by
        have h1 : φ i + φ (j - i) = φ i + 0 := by
          rw [← hφ_add, Nat.add_sub_of_le hlt.le, add_zero, hij]
        exact add_left_cancel h1
      exact hprim (by omega) (by omega) hsub
    · have hsub : φ (i - j) = 0 := by
        have h1 : φ j + φ (i - j) = φ j + 0 := by
          rw [← hφ_add, Nat.add_sub_of_le hgt.le, add_zero, hij.symm]
        exact add_left_cancel h1
      exact hprim (by omega) (by omega) hsub
  let G_C : Finset E_C.toAffine.Point := (Finset.range cert.q_norm).image φ
  have hG_card : G_C.card = cert.q_norm := by
    dsimp [G_C]; rw [Finset.card_image_of_injOn hφ_inj, Finset.card_range]
  have hq_odd : 2 < cert.q_norm := by
    have := cert.hq_eq; have := cert.hm_pos; omega
  have hG_sub : IsOddOrderFiniteSubgroup G_C := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hφ0]
      exact Finset.mem_image_of_mem φ (Finset.mem_range.mpr cert.hq_prime.pos)
    · intro P hP
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hP
      have hk_lt : k < cert.q_norm := Finset.mem_range.mp hk
      by_cases hk0 : k = 0
      · rw [hk0, hφ0, neg_zero, ← hφ0]
        exact Finset.mem_image_of_mem φ (Finset.mem_range.mpr cert.hq_prime.pos)
      · have hneg : -φ k = φ (cert.q_norm - k) := by
          apply add_left_cancel (a := φ k)
          rw [add_neg_cancel, ← hφ_add, Nat.add_sub_of_le hk_lt.le]
          simpa using (hφ_mul_q 1).symm
        rw [hneg]
        exact Finset.mem_image_of_mem φ (Finset.mem_range.mpr (by omega))
    · intro P Q hP hQ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hQ
      rw [← hφ_add, hφ_mod]
      exact Finset.mem_image_of_mem φ
        (Finset.mem_range.mpr (Nat.mod_lt _ cert.hq_prime.pos))
    · intro Q hQ hQ0 hneg
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
      have hk_lt : k < cert.q_norm := Finset.mem_range.mp hk
      have hk_pos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        exact hQ0 (hk0 ▸ hφ0)
      have h2k : φ ((2 * k) % cert.q_norm) = 0 := by
        rw [← hφ_mod, two_mul, hφ_add]
        exact add_eq_zero_iff_eq_neg.mpr hneg
      have hmod_ne0 : (2 * k) % cert.q_norm ≠ 0 := by
        intro hdiv
        rcases cert.hq_prime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hdiv) with h2 | hk_dvd
        · exact not_le_of_gt hq_odd (Nat.le_of_dvd (by omega) h2)
        · exact not_le_of_gt hk_lt (Nat.le_of_dvd (by omega) hk_dvd)
      exact hprim (by omega) (Nat.mod_lt _ cert.hq_prime.pos) h2k
  have hS_card : (veluXCoordSet G_C).card = cert.m := by
    have h2 := veluXCoordSet_card_mul_two_add_one hG_sub
    have hq_eq := cert.hq_eq
    omega
  have hS_roots : ∀ a ∈ veluXCoordSet G_C, (cert.hPoly s_C).eval a = 0 := by
    intro a ha
    obtain ⟨Q, hQ_er, rfl⟩ := Finset.mem_image.mp ha
    have hQ_ne0 : Q ≠ 0 := (Finset.mem_erase.mp hQ_er).1
    obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hQ_er).2
    have hk_lt : k < cert.q_norm := Finset.mem_range.mp hk_mem
    have hk_ge1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      exact hQ_ne0 (hk0 ▸ hφ0)
    let k' : ℕ := if k ≤ cert.m then k else cert.q_norm - k
    have hk'_ge1 : 1 ≤ k' := by dsimp [k']; split_ifs <;> omega
    have hk'_le : k' ≤ cert.m := by
      have := cert.hq_eq; dsimp [k']; split_ifs <;> omega
    have hX_k' : shortPointX (φ k) = shortPointX (φ k') := by
      dsimp [k']
      split_ifs with hle
      · rfl
      · have hneg : φ (cert.q_norm - k) = -φ k := by
          apply add_left_cancel (a := φ k)
          rw [← hφ_add, Nat.add_sub_of_le hk_lt.le, add_neg_cancel]
          simpa using hφ_mul_q 1
        rw [hneg, shortPointX_neg_eq]
    obtain ⟨r, _, hr_cov⟩ := cert.hgen_cover k' hk'_ge1 hk'_le
    obtain ⟨x_r, y_r, hns_r, hr_pt, hr_eval⟩ := horbit r
    have hX_r : shortPointX (φ k') = x_r := by
      rcases hr_cov with hmod1 | hmod2
      · have heq : φ (cert.gen_g ^ r) = φ k' := by rw [hφ_mod, hmod1]
        have h1 : φ (cert.gen_g ^ r) = Point.some x_r y_r hns_r := hr_pt
        rw [← heq, h1]; rfl
      · have hsum0 : φ (cert.gen_g ^ r) + φ k' = 0 := by
          rw [← hφ_add, hφ_mod, hmod2, hφ0]
        have hneg : φ k' = -φ (cert.gen_g ^ r) := eq_neg_of_add_eq_zero_right hsum0
        have h1 : φ (cert.gen_g ^ r) = Point.some x_r y_r hns_r := hr_pt
        rw [hneg, shortPointX_neg_eq, h1]; rfl
    rw [hX_k', hX_r]
    exact hr_eval
  have hden_eq : veluDenPoly (veluXCoordSet G_C) = cert.hPoly s_C :=
    monic_eq_of_dvd_of_natDegree_eq
      (veluDenPoly_monic _)
      (cert.hPoly_monic s_C)
      (monic_prod_X_sub_C_dvd_of_roots _ hS_roots)
      ((veluDenPoly_natDegree _).trans (hS_card.trans (cert.hPoly_deg s_C).symm))
  refine ⟨G_C, hG_sub, ?_, hS_card, hden_eq, ?_⟩
  · intro Q hQ
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hQ
    dsimp [φ]
    rw [← mul_nsmul', mul_comm, mul_nsmul', hQ₀_ord, nsmul_zero]
  · intro x y hns hx
    exact (cert.hPointOrderAndOrbit hs_C (hS_roots x hx) hns).1

theorem veluX_hasDerivAt (S : Finset ℂ) (A B : ℂ) {x : ℂ} (hx : x ∉ S) :
    HasDerivAt (veluX S A B) (veluXDeriv S A B x) x := by
  unfold veluX veluXDeriv
  have hid_x : HasDerivAt (fun w : ℂ ↦ w) (1 : ℂ) x := hasDerivAt_id' x
  have hsum : HasDerivAt
      (fun w : ℂ ↦ ∑ a ∈ S, (veluVx A a / (w - a) + veluUx A B a / (w - a) ^ 2))
      (∑ a ∈ S, (-(veluVx A a / (x - a) ^ 2) - 2 * veluUx A B a / (x - a) ^ 3)) x := by
    refine HasDerivAt.fun_sum fun a ha ↦ ?_
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ ha)
    have hsub : HasDerivAt (fun w : ℂ ↦ w - a) (1 : ℂ) x := hid_x.sub_const a
    have h1 : HasDerivAt (fun w : ℂ ↦ veluVx A a / (w - a))
        (-(veluVx A a / (x - a) ^ 2)) x := by
      have hd := (hasDerivAt_const x (veluVx A a)).div hsub hxa
      convert hd using 1
      field_simp [hxa]; ring
    have h2 : HasDerivAt (fun w : ℂ ↦ veluUx A B a / (w - a) ^ 2)
        (-(2 * veluUx A B a / (x - a) ^ 3)) x := by
      have hd := (hasDerivAt_const x (veluUx A B a)).div (hsub.pow 2) (pow_ne_zero 2 hxa)
      convert hd using 1
      norm_num
      field_simp [hxa]
    convert h1.add h2 using 1
  have htot := hid_x.add hsum
  convert htot using 1
  simp [Finset.sum_add_distrib, sub_eq_add_neg]; abel

theorem veluY_eq_kohelYNum_div (cert : OddVeluKernelCert)
    {s_C : ℂ} (hs_C : s_C ^ 2 = (cert.d_sq : ℂ))
    {S : Finset ℂ} (hcard : S.card = cert.m) (hden : veluDenPoly S = cert.hPoly s_C)
    {x : ℂ} (hx : x ∉ S) (y : ℂ) :
    veluY S (cert.A₀ : ℂ) (cert.B₀ : ℂ) x y =
      y * (kohelYNum cert s_C).eval x / ((cert.hPoly s_C).eval x) ^ 3 := by
  have hH_ne : (cert.hPoly s_C).eval x ≠ 0 := by
    rw [← hden]; exact veluDenPoly_eval_ne_zero hx
  have hveluX_eq : ∀ {w : ℂ}, w ∉ S →
      veluX S (cert.A₀ : ℂ) (cert.B₀ : ℂ) w =
        (kohelXNum cert s_C).eval w / ((cert.hPoly s_C).eval w) ^ 2 :=
    (velu_identities_of_veluDenPoly_eq cert hs_C hcard hden).2.2
  have hopen : IsOpen (S : Set ℂ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
  have hev : veluX S (cert.A₀ : ℂ) (cert.B₀ : ℂ) =ᶠ[𝓝 x]
      (fun w : ℂ ↦ (kohelXNum cert s_C).eval w / ((cert.hPoly s_C).eval w) ^ 2) := by
    filter_upwards [hopen.mem_nhds hx] with w hw
    exact hveluX_eq hw
  have hd_lhs : HasDerivAt (veluX S (cert.A₀ : ℂ) (cert.B₀ : ℂ))
      (veluXDeriv S (cert.A₀ : ℂ) (cert.B₀ : ℂ) x) x :=
    veluX_hasDerivAt S (cert.A₀ : ℂ) (cert.B₀ : ℂ) hx
  have hd_rhs : HasDerivAt
      (fun w : ℂ ↦ (kohelXNum cert s_C).eval w / ((cert.hPoly s_C).eval w) ^ 2)
      ((kohelYNum cert s_C).eval x / ((cert.hPoly s_C).eval x) ^ 3) x := by
    have hdN := (kohelXNum cert s_C).hasDerivAt x
    have hdH := (cert.hPoly s_C).hasDerivAt x
    have hd := hdN.div (hdH.pow 2) (pow_ne_zero 2 hH_ne)
    convert hd using 1
    unfold kohelYNum
    simp only [Pi.pow_apply, eval_sub, eval_mul, eval_C]
    field_simp [hH_ne]; ring
  have hder_eq : veluXDeriv S (cert.A₀ : ℂ) (cert.B₀ : ℂ) x =
      (kohelYNum cert s_C).eval x / ((cert.hPoly s_C).eval x) ^ 3 :=
    (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  unfold veluY
  rw [hder_eq, mul_div_assoc]

end ComplexKernelSubgroupAndKohelY

/-! ## Section 2: Second-Order Weierstrass ODE Uniqueness and Global Uniformization Identity -/

section WeierstrassOdeUniqueness

private lemma reciprocal_weierstrass_second_order_ode
    {A' B' : ℂ} {R : ℝ} (hR : 0 < R) {W : ℂ → ℂ}
    (hdW : DifferentiableOn ℂ W (Metric.ball 0 R \ {0}))
    (hpole : Tendsto (fun z : ℂ ↦ z ^ 2 * W z) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hode : ∀ z ∈ Metric.ball 0 R \ {0},
      (deriv W z) ^ 2 = 4 * (W z ^ 3 + A' * W z + B')) :
    let u : ℂ → ℂ := fun z ↦ if z = 0 then 0 else (W z)⁻¹
    ∃ r > 0, r ≤ R ∧
      (∀ z ∈ Metric.ball 0 r \ {0}, W z ≠ 0) ∧
      DifferentiableOn ℂ u (Metric.ball 0 r) ∧
      u 0 = 0 ∧
      deriv u 0 = 0 ∧
      (∀ z ∈ Metric.ball 0 r,
        deriv (deriv u) z = 2 + 6 * A' * (u z) ^ 2 + 8 * B' * (u z) ^ 3) := by
  intro u
  have hev_ne0 : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), W z ≠ 0 := by
    filter_upwards [hpole.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))] with z hz h0
    rw [h0, mul_zero] at hz; exact hz rfl
  rw [eventually_nhdsWithin_iff] at hev_ne0
  obtain ⟨r₁', hr₁'_pos, hr₁'_spec⟩ := Metric.eventually_nhds_iff.mp hev_ne0
  let r₁ : ℝ := min R r₁'
  have hr₁_pos : 0 < r₁ := lt_min hR hr₁'_pos
  have hr₁_le : r₁ ≤ R := min_le_left _ _
  have hW_ne0 : ∀ z ∈ Metric.ball 0 r₁ \ {0}, W z ≠ 0 := fun z ⟨hz_b, hz_ne⟩ ↦
    hr₁'_spec ((Metric.mem_ball.mp hz_b).trans_le (min_le_right R r₁')) hz_ne
  have hu_diff_punc : DifferentiableOn ℂ u (Metric.ball 0 r₁ \ {0}) := by
    have hinv : DifferentiableOn ℂ (fun z ↦ (W z)⁻¹) (Metric.ball 0 r₁ \ {0}) :=
      (hdW.mono (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hr₁_le))).inv
        (fun z hz ↦ hW_ne0 z hz)
    refine hinv.congr fun z ⟨_, hz_ne⟩ ↦ ?_
    have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz_ne
    simp only [u, hzne, ↓reduceIte]
  have hid0 : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu_div_z2 : Tendsto (fun z : ℂ ↦ u z / z ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hinv1 : Tendsto (fun z : ℂ ↦ (z ^ 2 * W z)⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using hpole.inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)
    refine hinv1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz_ne
    have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz_ne
    simp only [u, hzne, ↓reduceIte]
    field_simp [hzne]
  have hu_slope0 : Tendsto (fun z : ℂ ↦ z⁻¹ * (u z - u 0)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hprod : Tendsto (fun z : ℂ ↦ z * (u z / z ^ 2)) (𝓝[≠] (0 : ℂ)) (𝓝 (0 * 1)) :=
      hid0.mul hu_div_z2
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz_ne
    have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz_ne
    have hu0 : u 0 = 0 := by simp [u]
    rw [hu0, sub_zero]
    field_simp [hzne]
  have hu_hasDeriv0 : HasDerivAt u 0 0 :=
    hasDerivAt_iff_tendsto_slope_zero.mpr
      (hu_slope0.congr fun z ↦ by simp [smul_eq_mul])
  have hu_cont0 : ContinuousAt u 0 := hu_hasDeriv0.continuousAt
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 r₁) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds 0 hr₁_pos)).mp ⟨hu_diff_punc, hu_cont0⟩
  have hdu_diff : DifferentiableOn ℂ (deriv u) (Metric.ball 0 r₁) :=
    hu_diff.deriv Metric.isOpen_ball
  have hd2u_diff : DifferentiableOn ℂ (deriv (deriv u)) (Metric.ball 0 r₁) :=
    hdu_diff.deriv Metric.isOpen_ball
  have hu_ode1 : ∀ z ∈ Metric.ball 0 r₁ \ {0},
      (deriv u z) ^ 2 = 4 * u z + 4 * A' * (u z) ^ 3 + 4 * B' * (u z) ^ 4 := by
    intro z hz
    have hopen_p : IsOpen (Metric.ball (0 : ℂ) r₁ \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hW_at : DifferentiableAt ℂ W z :=
      (hdW.mono (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hr₁_le))).differentiableAt
        (hopen_p.mem_nhds hz)
    have hWz_ne : W z ≠ 0 := hW_ne0 z hz
    have hev_u : u =ᶠ[𝓝 z] (fun w ↦ (W w)⁻¹) := by
      filter_upwards [hopen_p.mem_nhds hz] with w ⟨_, hw_ne⟩
      have hwne : w ≠ 0 := Set.mem_compl_singleton_iff.mp hw_ne
      simp only [u, hwne, ↓reduceIte]
    have hdu_z : deriv u z = -deriv W z / (W z) ^ 2 := by
      have hd_inv : HasDerivAt (fun w ↦ (W w)⁻¹) (-deriv W z / (W z) ^ 2) z :=
        hW_at.hasDerivAt.inv hWz_ne
      exact (hd_inv.congr_of_eventuallyEq hev_u).deriv
    have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz.2
    have huz : u z = (W z)⁻¹ := by simp only [u, hzne, ↓reduceIte]
    have hode_z := hode z ⟨Metric.ball_subset_ball hr₁_le hz.1, hz.2⟩
    rw [hdu_z, huz, div_pow, neg_sq, hode_z]
    field_simp [hWz_ne]
  have hdu_ne0_nhds : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), deriv u z ≠ 0 := by
    have hu_t0 : Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have h0 : u 0 = 0 := by simp [u]
      simpa [h0] using hu_cont0.tendsto.mono_left nhdsWithin_le_nhds
    have hfac_lim : Tendsto
        (fun z : ℂ ↦ 4 * (u z / z ^ 2) * (1 + A' * (u z) ^ 2 + B' * (u z) ^ 3))
        (𝓝[≠] (0 : ℂ)) (𝓝 (4 * 1 * (1 + A' * 0 ^ 2 + B' * 0 ^ 3))) :=
      ((hu_div_z2.const_mul 4).mul
        ((tendsto_const_nhds.add ((hu_t0.pow 2).const_mul A')).add ((hu_t0.pow 3).const_mul B')))
    have h4_ne0 : (4 * 1 * (1 + A' * 0 ^ 2 + B' * 0 ^ 3) : ℂ) ≠ 0 := by norm_num
    have hp_mem : Metric.ball (0 : ℂ) r₁ \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr₁_pos) {0}
    filter_upwards [hp_mem, hfac_lim.eventually (isOpen_ne.mem_nhds h4_ne0)] with z hz hne hdu0
    apply hne
    have h1 := hu_ode1 z hz
    rw [hdu0, zero_pow two_ne_zero] at h1
    have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz.2
    have h2 : 4 * (u z / z ^ 2) * (1 + A' * (u z) ^ 2 + B' * (u z) ^ 3) =
        (4 * u z + 4 * A' * (u z) ^ 3 + 4 * B' * (u z) ^ 4) / z ^ 2 := by
      field_simp [hzne]
    rw [h2, ← h1, zero_div]
  rw [eventually_nhdsWithin_iff] at hdu_ne0_nhds
  obtain ⟨r₂', hr₂'_pos, hr₂'_spec⟩ := Metric.eventually_nhds_iff.mp hdu_ne0_nhds
  let r₂ : ℝ := min r₁ r₂'
  have hr₂_pos : 0 < r₂ := lt_min hr₁_pos hr₂'_pos
  have hr₂_le1 : r₂ ≤ r₁ := min_le_left _ _
  have hode2_punc : ∀ z ∈ Metric.ball 0 r₂ \ {0},
      deriv (deriv u) z = 2 + 6 * A' * (u z) ^ 2 + 8 * B' * (u z) ^ 3 := by
    intro z ⟨hz_b2, hz_ne⟩
    have hz_b1 : z ∈ Metric.ball (0 : ℂ) r₁ := Metric.ball_subset_ball hr₂_le1 hz_b2
    have hopen_p : IsOpen (Metric.ball (0 : ℂ) r₁ \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hu_at : HasDerivAt u (deriv u z) z :=
      (hu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_b1)).hasDerivAt
    have hdu_at : HasDerivAt (deriv u) (deriv (deriv u) z) z :=
      (hdu_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_b1)).hasDerivAt
    have hlhs : HasDerivAt (fun w ↦ (deriv u w) ^ 2)
        (2 * deriv u z * deriv (deriv u) z) z := by
      convert hdu_at.pow 2 using 1
      norm_num
    have hrhs : HasDerivAt
        (fun w ↦ 4 * u w + 4 * A' * (u w) ^ 3 + 4 * B' * (u w) ^ 4)
        ((4 + 12 * A' * (u z) ^ 2 + 16 * B' * (u z) ^ 3) * deriv u z) z := by
      have h1 := hu_at.const_mul 4
      have h2 := ((hu_at.pow 3).const_mul (4 * A'))
      have h3 := ((hu_at.pow 4).const_mul (4 * B'))
      convert (h1.add h2).add h3 using 1
      norm_num; ring
    have hev_eq : (fun w ↦ (deriv u w) ^ 2) =ᶠ[𝓝 z]
        (fun w ↦ 4 * u w + 4 * A' * (u w) ^ 3 + 4 * B' * (u w) ^ 4) := by
      filter_upwards [hopen_p.mem_nhds ⟨hz_b1, hz_ne⟩] with w hw
      exact hu_ode1 w hw
    have hder_eq : 2 * deriv u z * deriv (deriv u) z =
        (4 + 12 * A' * (u z) ^ 2 + 16 * B' * (u z) ^ 3) * deriv u z :=
      (hlhs.congr_of_eventuallyEq hev_eq.symm).unique hrhs
    have hdu_ne : deriv u z ≠ 0 :=
      hr₂'_spec ((Metric.mem_ball.mp hz_b2).trans_le (min_le_right r₁ r₂')) hz_ne
    have h2du_ne : 2 * deriv u z ≠ 0 := mul_ne_zero two_ne_zero hdu_ne
    apply mul_left_cancel₀ h2du_ne
    linear_combination hder_eq
  have hode2_zero : deriv (deriv u) 0 = 2 + 6 * A' * (u 0) ^ 2 + 8 * B' * (u 0) ^ 3 := by
    have h0_mem1 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := Metric.mem_ball_self hr₁_pos
    have hc_lhs : ContinuousAt (deriv (deriv u)) 0 :=
      (hd2u_diff.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem1)).continuousAt
    have hc_rhs : ContinuousAt (fun w ↦ 2 + 6 * A' * (u w) ^ 2 + 8 * B' * (u w) ^ 3) 0 :=
      ((continuousAt_const.add ((hu_cont0.pow 2).const_mul (6 * A'))).add
        ((hu_cont0.pow 3).const_mul (8 * B')))
    have ht_lhs : Tendsto (deriv (deriv u)) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv (deriv u) 0)) :=
      hc_lhs.tendsto.mono_left nhdsWithin_le_nhds
    have ht_rhs : Tendsto (fun w ↦ 2 + 6 * A' * (u w) ^ 2 + 8 * B' * (u w) ^ 3)
        (𝓝[≠] (0 : ℂ)) (𝓝 (2 + 6 * A' * (u 0) ^ 2 + 8 * B' * (u 0) ^ 3)) :=
      hc_rhs.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (deriv (deriv u)) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun w ↦ 2 + 6 * A' * (u w) ^ 2 + 8 * B' * (u w) ^ 3) := by
      filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hr₂_pos) {0}] with w hw
      exact hode2_punc w hw
    exact tendsto_nhds_unique (ht_lhs.congr' hev) ht_rhs
  refine ⟨r₂, hr₂_pos, hr₂_le1.trans hr₁_le,
    fun z ⟨hz_b, hz_ne⟩ ↦ hW_ne0 z ⟨Metric.ball_subset_ball hr₂_le1 hz_b, hz_ne⟩,
    hu_diff.mono (Metric.ball_subset_ball hr₂_le1),
    by simp [u], hu_hasDeriv0.deriv, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; exact hode2_zero
  · exact hode2_punc z ⟨hz, Set.mem_compl_singleton_iff.mpr hz0⟩

/-- Local Weierstrass ODE uniqueness: two punctured-disk holomorphic functions with leading double
pole `z² W(z) → 1` and `(W')² = 4 (W³ + A' W + B')` coincide near `0`. -/
theorem weierstrass_uniqueness_of_ode_and_pole
    {A' B' : ℂ} {R : ℝ} (hR : 0 < R) {W₁ W₂ : ℂ → ℂ}
    (hd₁ : DifferentiableOn ℂ W₁ (Metric.ball 0 R \ {0}))
    (hd₂ : DifferentiableOn ℂ W₂ (Metric.ball 0 R \ {0}))
    (hp₁ : Tendsto (fun z : ℂ ↦ z ^ 2 * W₁ z) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hp₂ : Tendsto (fun z : ℂ ↦ z ^ 2 * W₂ z) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hode₁ : ∀ z ∈ Metric.ball 0 R \ {0},
      (deriv W₁ z) ^ 2 = 4 * (W₁ z ^ 3 + A' * W₁ z + B'))
    (hode₂ : ∀ z ∈ Metric.ball 0 R \ {0},
      (deriv W₂ z) ^ 2 = 4 * (W₂ z ^ 3 + A' * W₂ z + B')) :
    ∃ r₀ > 0, r₀ ≤ R ∧ ∀ z ∈ Metric.ball 0 r₀ \ {0}, W₁ z = W₂ z := by
  let u₁ : ℂ → ℂ := fun z ↦ if z = 0 then 0 else (W₁ z)⁻¹
  let u₂ : ℂ → ℂ := fun z ↦ if z = 0 then 0 else (W₂ z)⁻¹
  obtain ⟨r₁, hr₁_pos, hr₁_le, hW₁_ne, hu₁_diff, hu₁_0, hdu₁_0, hode2_1⟩ :=
    reciprocal_weierstrass_second_order_ode hR hd₁ hp₁ hode₁
  obtain ⟨r₂, hr₂_pos, hr₂_le, hW₂_ne, hu₂_diff, hu₂_0, hdu₂_0, hode2_2⟩ :=
    reciprocal_weierstrass_second_order_ode hR hd₂ hp₂ hode₂
  have hu₁_cont0 : ContinuousAt u₁ 0 :=
    (hu₁_diff.differentiableAt (Metric.ball_mem_nhds 0 hr₁_pos)).continuousAt
  have hu₂_cont0 : ContinuousAt u₂ 0 :=
    (hu₂_diff.differentiableAt (Metric.ball_mem_nhds 0 hr₂_pos)).continuousAt
  have hu₁_0' : u₁ 0 = 0 := hu₁_0
  have hu₂_0' : u₂ 0 = 0 := hu₂_0
  have hdu₁_0' : deriv u₁ 0 = 0 := hdu₁_0
  have hdu₂_0' : deriv u₂ 0 = 0 := hdu₂_0
  have hev1 : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), ‖u₁ z‖ < 1 := by
    have h0 : ‖u₁ 0‖ = 0 := by rw [hu₁_0', norm_zero]
    have ht : Tendsto (fun z ↦ ‖u₁ z‖) (𝓝 0) (𝓝 0) := by
      rw [← h0]
      exact hu₁_cont0.norm.tendsto
    exact ht.eventually (Iio_mem_nhds zero_lt_one)
  have hev2 : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), ‖u₂ z‖ < 1 := by
    have h0 : ‖u₂ 0‖ = 0 := by rw [hu₂_0', norm_zero]
    have ht : Tendsto (fun z ↦ ‖u₂ z‖) (𝓝 0) (𝓝 0) := by
      rw [← h0]
      exact hu₂_cont0.norm.tendsto
    exact ht.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ_b, hδ_b_pos, hδ_b_spec⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  let L_lip : ℝ := 12 * ‖A'‖ + 24 * ‖B'‖ + 1
  have hL_pos : 0 < L_lip := by dsimp [L_lip]; positivity
  let r_cap : ℝ := min (min r₁ r₂) (min δ_b (1 / (2 * (L_lip + 1))))
  have hr_cap_pos : 0 < r_cap :=
    lt_min (lt_min hr₁_pos hr₂_pos) (lt_min hδ_b_pos (by positivity))
  let r₀ : ℝ := r_cap / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_cap_pos
  have hr₀_lt_cap : r₀ < r_cap := half_lt_self hr_cap_pos
  have hr₀_lt1 : r₀ < r₁ := hr₀_lt_cap.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr₀_lt2 : r₀ < r₂ := hr₀_lt_cap.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr₀_lt_δ : r₀ < δ_b := hr₀_lt_cap.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀_le_L : r₀ ≤ 1 / (2 * (L_lip + 1)) :=
    (hr₀_lt_cap.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hr₀_le1_num : r₀ ≤ 1 := by
    have hden : (2 : ℝ) ≤ 2 * (L_lip + 1) := by linarith
    have hfrac : 1 / (2 * (L_lip + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos hden
    linarith
  have hL_r0_sq : L_lip * r₀ ^ 2 ≤ 1 / 2 := by
    have hr0_mul : (2 * (L_lip + 1)) * r₀ ≤ 1 :=
      (le_div_iff₀' (by positivity)).mp hr₀_le_L
    have hLr0 : L_lip * r₀ ≤ 1 / 2 := by nlinarith
    calc L_lip * r₀ ^ 2 = (L_lip * r₀) * r₀ := by ring
      _ ≤ (1 / 2) * 1 := mul_le_mul hLr0 hr₀_le1_num hr₀_pos.le (by norm_num)
      _ = 1 / 2 := mul_one _
  let K_ball : Set ℂ := Metric.closedBall 0 r₀
  have hK_sub1 : K_ball ⊆ Metric.ball 0 r₁ := Metric.closedBall_subset_ball hr₀_lt1
  have hK_sub2 : K_ball ⊆ Metric.ball 0 r₂ := Metric.closedBall_subset_ball hr₀_lt2
  have hK_sub_δ : K_ball ⊆ Metric.ball 0 δ_b := Metric.closedBall_subset_ball hr₀_lt_δ
  let D : ℂ → ℂ := u₁ - u₂
  have hD_0 : D 0 = 0 := by dsimp [D]; rw [hu₁_0', hu₂_0', sub_self]
  have hd_u₁_at : ∀ z ∈ K_ball, DifferentiableAt ℂ u₁ z := fun z hz ↦
    hu₁_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hK_sub1 hz))
  have hd_u₂_at : ∀ z ∈ K_ball, DifferentiableAt ℂ u₂ z := fun z hz ↦
    hu₂_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hK_sub2 hz))
  have hd_D_at : ∀ z ∈ K_ball, DifferentiableAt ℂ D z := fun z hz ↦
    (hd_u₁_at z hz).sub (hd_u₂_at z hz)
  have hdu₁_diff : DifferentiableOn ℂ (deriv u₁) (Metric.ball 0 r₁) :=
    hu₁_diff.deriv Metric.isOpen_ball
  have hdu₂_diff : DifferentiableOn ℂ (deriv u₂) (Metric.ball 0 r₂) :=
    hu₂_diff.deriv Metric.isOpen_ball
  have hd_du_at : ∀ z ∈ K_ball, DifferentiableAt ℂ (deriv D) z := by
    intro z hz
    have hev : (deriv u₁ - deriv u₂) =ᶠ[𝓝 z] deriv D := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hK_sub1 hz),
        Metric.isOpen_ball.mem_nhds (hK_sub2 hz)] with w hw1 hw2
      exact (deriv_sub (hu₁_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw1))
        (hu₂_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw2))).symm
    exact ((hdu₁_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hK_sub1 hz))).sub
      (hdu₂_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hK_sub2 hz)))).congr_of_eventuallyEq
      hev.symm
  have hdD_0 : deriv D 0 = 0 := by
    have h0K : (0 : ℂ) ∈ K_ball := Metric.mem_closedBall_self hr₀_pos.le
    dsimp [D]
    rw [deriv_sub (hd_u₁_at 0 h0K) (hd_u₂_at 0 h0K), hdu₁_0', hdu₂_0', sub_self]
  have hd2D_eq : ∀ z ∈ K_ball, deriv (deriv D) z = deriv (deriv u₁) z - deriv (deriv u₂) z := by
    intro z hz
    have hev : deriv D =ᶠ[𝓝 z] (deriv u₁ - deriv u₂) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hK_sub1 hz),
        Metric.isOpen_ball.mem_nhds (hK_sub2 hz)] with w hw1 hw2
      exact deriv_sub (hu₁_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw1))
        (hu₂_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw2))
    rw [Filter.EventuallyEq.deriv_eq hev]
    exact deriv_sub (hdu₁_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hK_sub1 hz)))
      (hdu₂_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hK_sub2 hz)))
  have hD_cont0 : ContinuousOn D K_ball :=
    fun z hz ↦ (hd_D_at z hz).continuousAt.continuousWithinAt
  have hD_cont : ContinuousOn (fun z ↦ ‖D z‖) K_ball := hD_cont0.norm
  obtain ⟨z_max, hz_max_mem, hz_max_spec⟩ :=
    (isCompact_closedBall (0 : ℂ) r₀).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hr₀_pos.le⟩ hD_cont
  let M : ℝ := ‖D z_max‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hM_bound : ∀ z ∈ K_ball, ‖D z‖ ≤ M := fun z hz ↦ hz_max_spec hz
  have hd2D_bound : ∀ z ∈ K_ball, ‖deriv (deriv D) z‖ ≤ L_lip * M := by
    intro z hz
    have hb_norm := hδ_b_spec (Metric.mem_ball.mp (hK_sub_δ hz))
    have ha1 : ‖u₁ z‖ ≤ 1 := hb_norm.1.le
    have ha2 : ‖u₂ z‖ ≤ 1 := hb_norm.2.le
    have hode1_z : deriv (deriv u₁) z = 2 + 6 * A' * (u₁ z) ^ 2 + 8 * B' * (u₁ z) ^ 3 :=
      hode2_1 z (hK_sub1 hz)
    have hode2_z : deriv (deriv u₂) z = 2 + 6 * A' * (u₂ z) ^ 2 + 8 * B' * (u₂ z) ^ 3 :=
      hode2_2 z (hK_sub2 hz)
    rw [hd2D_eq z hz, hode1_z, hode2_z]
    have hfac :
        (2 + 6 * A' * (u₁ z) ^ 2 + 8 * B' * (u₁ z) ^ 3) -
          (2 + 6 * A' * (u₂ z) ^ 2 + 8 * B' * (u₂ z) ^ 3) =
        (6 * A' * (u₁ z + u₂ z) +
          8 * B' * ((u₁ z) ^ 2 + u₁ z * u₂ z + (u₂ z) ^ 2)) * D z := by
      dsimp [D]; ring
    rw [hfac, norm_mul]
    have hcoef : ‖6 * A' * (u₁ z + u₂ z) +
        8 * B' * ((u₁ z) ^ 2 + u₁ z * u₂ z + (u₂ z) ^ 2)‖ ≤ L_lip := by
      have h1 : ‖6 * A' * (u₁ z + u₂ z)‖ ≤ 12 * ‖A'‖ := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        have h12 : ‖u₁ z + u₂ z‖ ≤ 2 := by
          have ht := norm_add_le (u₁ z) (u₂ z); linarith
        nlinarith [norm_nonneg A']
      have h2 : ‖8 * B' * ((u₁ z) ^ 2 + u₁ z * u₂ z + (u₂ z) ^ 2)‖ ≤ 24 * ‖B'‖ := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        have hsq1 : ‖(u₁ z) ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg (u₁ z)]
        have hsq2 : ‖(u₂ z) ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg (u₂ z)]
        have hmul : ‖u₁ z * u₂ z‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg (u₁ z)]
        have h3 : ‖(u₁ z) ^ 2 + u₁ z * u₂ z + (u₂ z) ^ 2‖ ≤ 3 := by
          have ht1 := norm_add_le ((u₁ z) ^ 2 + u₁ z * u₂ z) ((u₂ z) ^ 2)
          have ht2 := norm_add_le ((u₁ z) ^ 2) (u₁ z * u₂ z)
          linarith
        nlinarith [norm_nonneg B']
      have hsum := norm_add_le (6 * A' * (u₁ z + u₂ z))
        (8 * B' * ((u₁ z) ^ 2 + u₁ z * u₂ z + (u₂ z) ^ 2))
      dsimp [L_lip]; linarith
    exact mul_le_mul hcoef (hM_bound z hz) (norm_nonneg _) hL_pos.le
  have h0K : (0 : ℂ) ∈ K_ball := Metric.mem_closedBall_self hr₀_pos.le
  have hdD_bound : ∀ z ∈ K_ball, ‖deriv D z‖ ≤ (L_lip * M) * r₀ := by
    intro z hz
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      hd_du_at hd2D_bound (convex_closedBall 0 r₀) h0K hz
    rw [hdD_0, sub_zero, sub_zero] at hmvt
    have hzr : ‖z‖ ≤ r₀ := mem_closedBall_zero_iff.mp hz
    exact hmvt.trans (mul_le_mul_of_nonneg_left hzr (mul_nonneg hL_pos.le hM_nonneg))
  have hD_max_bound : M ≤ ((L_lip * M) * r₀) * r₀ := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      hd_D_at hdD_bound (convex_closedBall 0 r₀) h0K hz_max_mem
    rw [hD_0, sub_zero, sub_zero] at hmvt
    have hzr : ‖z_max‖ ≤ r₀ := mem_closedBall_zero_iff.mp hz_max_mem
    exact hmvt.trans
      (mul_le_mul_of_nonneg_left hzr (mul_nonneg (mul_nonneg hL_pos.le hM_nonneg) hr₀_pos.le))
  have hM_half : M ≤ (1 / 2) * M := by
    have hrew : ((L_lip * M) * r₀) * r₀ = (L_lip * r₀ ^ 2) * M := by ring
    rw [hrew] at hD_max_bound
    exact hD_max_bound.trans (mul_le_mul_of_nonneg_right hL_r0_sq hM_nonneg)
  have hM0 : M = 0 := by linarith
  refine ⟨r₀, hr₀_pos, hr₀_lt1.le.trans hr₁_le, ?_⟩
  intro z ⟨hz_b, hz_ne⟩
  have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz_ne
  have hzK : z ∈ K_ball := Metric.ball_subset_closedBall hz_b
  have hDz0 : D z = 0 := norm_le_zero_iff.mp (hM0 ▸ hM_bound z hzK)
  have hu_eq : u₁ z = u₂ z := sub_eq_zero.mp hDz0
  simp only [u₁, u₂, hzne, ↓reduceIte] at hu_eq
  exact inv_injective hu_eq

end WeierstrassOdeUniqueness

/-! ## Section 3: Global Complex Uniformization Identity and Field-Polymorphic `certEndoHom` -/

section GlobalUniformizationIdentity

/-- Normalized Kohel `x`-coordinate `(N_X(x) / H(x)²) / α²`. -/
def certKohelX (cert : OddVeluKernelCert) {F : Type} [Field F] (s x : F) : F :=
  ((kohelXNum cert s).eval x / ((cert.hPoly s).eval x) ^ 2) / (certAlpha cert s) ^ 2

/-- Normalized Kohel `y`-coordinate `(y · N_Y(x) / H(x)³) / α³`. -/
def certKohelY (cert : OddVeluKernelCert) {F : Type} [Field F] (s x y : F) : F :=
  (y * (kohelYNum cert s).eval x / ((cert.hPoly s).eval x) ^ 3) / (certAlpha cert s) ^ 3

theorem map_certKohelX (cert : OddVeluKernelCert) {F₁ F₂ : Type} [Field F₁] [Field F₂]
    (f : F₁ →+* F₂) (s x : F₁) :
    f (certKohelX cert s x) = certKohelX cert (f s) (f x) := by
  have hev : ∀ P : Polynomial F₁, f (P.eval x) = (P.map f).eval (f x) := fun P ↦ by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  unfold certKohelX
  rw [map_div₀, map_div₀, map_pow, map_pow, map_certAlpha,
    hev, kohelXNum_map, hev, cert.hPoly_map]

theorem map_certKohelY (cert : OddVeluKernelCert) {F₁ F₂ : Type} [Field F₁] [Field F₂]
    (f : F₁ →+* F₂) (s x y : F₁) :
    f (certKohelY cert s x y) = certKohelY cert (f s) (f x) (f y) := by
  have hev : ∀ P : Polynomial F₁, f (P.eval x) = (P.map f).eval (f x) := fun P ↦ by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  unfold certKohelY
  rw [map_div₀, map_div₀, map_mul, map_pow, map_pow, map_certAlpha,
    hev, kohelYNum_map, hev, cert.hPoly_map]

set_option maxHeartbeats 1200000 in
/-- Global analytic-algebraic identification over `ℂ`: for any `s_C : ℂ` with `s_C² = cert.d_sq`
and any Tate uniformization `(ω₁, τ)` of `shortWeierstrassCurve cert.A₀ cert.B₀`:
1. `z ∈ Λ ⟹ α_C * z ∈ Λ`;
2. for `z ∉ Λ`, `(cert.hPoly s_C).eval (XE z) = 0 ↔ α_C * z ∈ Λ`;
3. for `z ∉ Λ` with `(cert.hPoly s_C).eval (XE z) ≠ 0`,
   `certKohelX cert s_C (XE z) = XE (α_C * z)` and
   `certKohelY cert s_C (XE z) (YE z) = YE (α_C * z)`. -/
theorem cert_complex_uniformization_identities (cert : OddVeluKernelCert)
    {s_C : ℂ} (hs_C : s_C ^ 2 = (cert.d_sq : ℂ))
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (cert.A₀ : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (cert.B₀ : ℂ)) :
    let q := cexp (2 * Real.pi * I * (τ : ℂ))
    let Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
    let α_C := certAlpha cert s_C
    (∀ w ∈ Λ, α_C * w ∈ Λ) ∧
    (∀ {z : ℂ}, z ∉ Λ → ((cert.hPoly s_C).eval (XE ω₁ q z) = 0 ↔ α_C * z ∈ Λ)) ∧
    (∀ {z : ℂ}, z ∉ Λ → (cert.hPoly s_C).eval (XE ω₁ q z) ≠ 0 →
      certKohelX cert s_C (XE ω₁ q z) = XE ω₁ q (α_C * z) ∧
      certKohelY cert s_C (XE ω₁ q z) (YE ω₁ q z) = YE ω₁ q (α_C * z)) := by
  classical
  dsimp only
  set q := cexp (2 * Real.pi * I * (τ : ℂ))
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  set α_C := certAlpha cert s_C
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  let _ : (shortWeierstrassCurve (cert.A₀ : ℚ) (cert.B₀ : ℚ)).IsElliptic := cert.hEll
  let _ : (shortWeierstrassCurve (cert.A₀ : ℂ) (cert.B₀ : ℂ)).IsElliptic :=
    shortCharZero_isElliptic_of_rat cert.A₀ cert.B₀
  obtain ⟨hα_quad, hα_ne⟩ := certAlpha_quad_and_ne_zero cert hs_C
  have hq_norm_ne : (cert.q_norm : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr cert.hq_prime.ne_zero
  obtain ⟨G_C, hG_sub, hG_ord, hS_card, hden_eq, hS_y_ne⟩ :=
    exists_cert_complex_kernel_subgroup cert hs_C
  set S_C := veluXCoordSet G_C
  obtain ⟨hvA, hvB, hvX_kohel⟩ := velu_identities_of_veluDenPoly_eq cert hs_C hS_card hden_eq
  have hH_zero_iff : ∀ x : ℂ, (cert.hPoly s_C).eval x = 0 ↔ x ∈ S_C := by
    intro x
    rw [← hden_eq]
    constructor
    · intro h0
      by_contra hx
      exact veluDenPoly_eval_ne_zero hx h0
    · intro hx
      rw [veluDenPoly_eval]
      exact Finset.prod_eq_zero hx (sub_self x)
  have hS_q_mem_Λ : ∀ {z : ℂ}, z ∉ Λ → XE ω₁ q z ∈ S_C → (cert.q_norm : ℂ) * z ∈ Λ := by
    intro z hz hxS
    obtain ⟨hns_z, hpt_z⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz
    obtain ⟨b_a, hns_a, _, hfib⟩ := oddOrderSubgroup_fiber_eq_pair hG_sub hxS
    have hY_sq : (YE ω₁ q z) ^ 2 = b_a ^ 2 := by
      rw [YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hz, shortCurve_eq_of_affine hns_a.1]
    have hmem_G : Point.some (XE ω₁ q z) (YE ω₁ q z) hns_z ∈ G_C := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hY_sq with hY | hYneg
      · have h1 : Point.some (XE ω₁ q z) (YE ω₁ q z) hns_z =
            Point.some (XE ω₁ q z) b_a hns_a := by simp [hY]
        rw [h1]
        have hm : Point.some (XE ω₁ q z) b_a hns_a ∈
            {R ∈ G_C.erase 0 | shortPointX R = XE ω₁ q z} := by
          rw [hfib]; exact Finset.mem_insert_self _ _
        exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1
      · have hneg_pt : -Point.some (XE ω₁ q z) b_a hns_a =
            Point.some (XE ω₁ q z) (YE ω₁ q z) hns_z := by
          rw [Affine.Point.neg_some, Point.some.injEq]
          exact ⟨rfl, by dsimp [Affine.negY, shortWeierstrassCurve]; linear_combination -hYneg⟩
        rw [← hneg_pt]
        have hm : -Point.some (XE ω₁ q z) b_a hns_a ∈
            {R ∈ G_C.erase 0 | shortPointX R = XE ω₁ q z} := by
          rw [hfib]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1
    refine (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ ((cert.q_norm : ℂ) * z)).mp ?_
    rw [ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ cert.q_norm z, hpt_z]
    exact hG_ord _ hmem_G
  -- Open preconnected domain `U = {z | z ∉ Λ ∧ α_C * z ∉ Λ ∧ XE z ∉ S_C}`:
  let U₀ : Set ℂ := Λᶜ ∩ ((fun z : ℂ ↦ α_C * z) ⁻¹' Λ)ᶜ
  have hU₀_open : IsOpen U₀ :=
    (isClosed_periodLattice hω₁ τ).isOpen_compl.inter
      ((isClosed_periodLattice hω₁ τ).preimage (continuous_const.mul continuous_id)).isOpen_compl
  let U : Set ℂ := {z ∈ U₀ | XE ω₁ q z ∈ (S_C : Set ℂ)ᶜ}
  have hU_open : IsOpen U := by
    have hcX : ContinuousOn (XE ω₁ q) U₀ :=
      (differentiableOn_XE hω₁ τ).continuousOn.mono Set.inter_subset_left
    exact hcX.isOpen_inter_preimage hU₀_open S_C.finite_toSet.isClosed.isOpen_compl
  have hU_mem : ∀ {z : ℂ}, z ∈ U ↔ z ∉ Λ ∧ α_C * z ∉ Λ ∧ XE ω₁ q z ∉ S_C := by
    intro z; simp [U, U₀, and_assoc]
  have hU_pre : IsPreconnected U := by
    have hΛ_cnt : Λ.Countable := TruthMines.Core.Geometry.Hodge.countable_pairPeriodLattice (ω₁ : ℂ) ((ω₁ : ℂ) * (τ : ℂ))
    have hα_cnt : ((fun z : ℂ ↦ α_C * z) ⁻¹' Λ).Countable := by
      refine (hΛ_cnt.image (fun w ↦ α_C⁻¹ * w)).mono fun z hz ↦ ?_
      exact ⟨α_C * z, hz, inv_mul_cancel_left₀ hα_ne z⟩
    have hq_cnt : ((fun z : ℂ ↦ (cert.q_norm : ℂ) * z) ⁻¹' Λ).Countable := by
      refine (hΛ_cnt.image (fun w ↦ (cert.q_norm : ℂ)⁻¹ * w)).mono fun z hz ↦ ?_
      exact ⟨(cert.q_norm : ℂ) * z, hz, inv_mul_cancel_left₀ hq_norm_ne z⟩
    have hUc_cnt : Uᶜ.Countable := by
      refine ((hΛ_cnt.union hα_cnt).union hq_cnt).mono fun z hz ↦ ?_
      rw [Set.mem_compl_iff, hU_mem] at hz
      by_cases hz1 : z ∈ Λ
      · exact Or.inl (Or.inl hz1)
      · by_cases hz2 : α_C * z ∈ Λ
        · exact Or.inl (Or.inr hz2)
        · have hxS : XE ω₁ q z ∈ S_C := by tauto
          exact Or.inr (hS_q_mem_Λ hz1 hxS)
    simpa only [compl_compl] using ((hUc_cnt).isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hmul_nhdsNE0 : ∀ {c : ℂ}, c ≠ 0 →
      Tendsto (fun z : ℂ ↦ c * z) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    intro c hc
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun z : ℂ ↦ c * z) := continuous_const.mul continuous_id
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero hc hz
  have hU_nhdsNE0 : U ∈ 𝓝[≠] (0 : ℂ) := by
    have hev1 := eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ
    have hev2 := (hmul_nhdsNE0 hα_ne).eventually hev1
    let B_max : ℝ := (∑ a ∈ S_C, ‖a‖) + 1
    have hB_lt : ∀ a ∈ S_C, ‖a‖ < B_max := by
      intro a ha
      have hle : ‖a‖ ≤ ∑ b ∈ S_C, ‖b‖ :=
        Finset.single_le_sum (fun b _ ↦ norm_nonneg b) ha
      dsimp [B_max]; linarith
    have ht_Xnorm : Tendsto (fun z : ℂ ↦ ‖z ^ 2 * XE ω₁ q z‖) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (tendsto_sq_mul_XE_zero hω₁ hq1).norm
    have hev_gt : ∀ᶠ z : ℂ in 𝓝[≠] 0, (1 / 2 : ℝ) < ‖z ^ 2 * XE ω₁ q z‖ :=
      ht_Xnorm.eventually (Ioi_mem_nhds (by norm_num))
    have hev_sm : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ ^ 2 * B_max < 1 / 2 := by
      have hc : Continuous (fun z : ℂ ↦ ‖z‖ ^ 2 * B_max) :=
        (continuous_norm.pow 2).mul continuous_const
      have ht0 : Tendsto (fun z : ℂ ↦ ‖z‖ ^ 2 * B_max) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ht0.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hev1, hev2, hev_gt, hev_sm] with z hz_ne hz1 hz2 hgt hsm
    refine hU_mem.mpr ⟨hz1, hz2, fun hxS ↦ ?_⟩
    have ha_lt := hB_lt _ hxS
    have hprod : ‖z ^ 2 * XE ω₁ q z‖ < ‖z‖ ^ 2 * B_max := by
      rw [norm_mul, norm_pow]
      exact mul_lt_mul_of_pos_left ha_lt (pow_pos (norm_pos_iff.mpr hz_ne) 2)
    linarith
  have hU_ev_nhds0 : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ≠ 0 → z ∈ U :=
    eventually_nhdsWithin_iff.mp hU_nhdsNE0
  obtain ⟨R, hR_pos, hR_spec⟩ := Metric.eventually_nhds_iff.mp hU_ev_nhds0
  have hball_sub_U : Metric.ball (0 : ℂ) R \ {0} ⊆ U := fun z ⟨hzb, hzne⟩ ↦
    hR_spec (by simpa using hzb) hzne
  -- Compare `W₁(z) = veluX S_C A₀ B₀ (XE z)` and `W₂(z) = α_C² · XE(α_C z)` on `U`:
  let W₁ : ℂ → ℂ := fun z ↦ veluX S_C (cert.A₀ : ℂ) (cert.B₀ : ℂ) (XE ω₁ q z)
  let W₂ : ℂ → ℂ := fun z ↦ α_C ^ 2 * XE ω₁ q (α_C * z)
  have hW₁_hasDeriv : ∀ {z : ℂ}, z ∈ U →
      HasDerivAt W₁ (2 * veluY S_C (cert.A₀ : ℂ) (cert.B₀ : ℂ) (XE ω₁ q z) (YE ω₁ q z)) z := by
    intro z hzU
    obtain ⟨hz1, _, hxS⟩ := hU_mem.mp hzU
    have hd := (veluX_hasDerivAt S_C (cert.A₀ : ℂ) (cert.B₀ : ℂ) hxS).comp z
      (hasDerivAt_ZE_and_XE hω₁ τ hz1).2
    convert hd using 1
    · rfl
    · unfold veluY; dsimp [q]; ring
  have hW₂_hasDeriv : ∀ {z : ℂ}, z ∈ U →
      HasDerivAt W₂ (2 * α_C ^ 3 * YE ω₁ q (α_C * z)) z := by
    intro z hzU
    obtain ⟨_, hz2, _⟩ := hU_mem.mp hzU
    have hd_in : HasDerivAt (fun w : ℂ ↦ α_C * w) α_C z := by
      simpa using (hasDerivAt_id' (z : ℂ)).const_mul α_C
    have hd := ((hasDerivAt_ZE_and_XE hω₁ τ hz2).2.comp z hd_in).const_mul (α_C ^ 2)
    convert hd using 1
    · rfl
    · dsimp [q]; ring
  have hW₁_diff_U : DifferentiableOn ℂ W₁ U := fun _ hz ↦
    (hW₁_hasDeriv hz).differentiableAt.differentiableWithinAt
  have hW₂_diff_U : DifferentiableOn ℂ W₂ U := fun _ hz ↦
    (hW₂_hasDeriv hz).differentiableAt.differentiableWithinAt
  have hid0 : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hW₁_pole : Tendsto (fun z : ℂ ↦ z ^ 2 * W₁ z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hX := tendsto_sq_mul_XE_zero hω₁ hq1
    have hsum0 : Tendsto
        (fun z : ℂ ↦ ∑ a ∈ S_C,
          (veluVx (cert.A₀ : ℂ) a * (z ^ 2 / (XE ω₁ q z - a)) +
            veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a * (z ^ 2 / (XE ω₁ q z - a) ^ 2)))
        (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hterm : ∀ a ∈ S_C, Tendsto
          (fun z : ℂ ↦ veluVx (cert.A₀ : ℂ) a * (z ^ 2 / (XE ω₁ q z - a)) +
            veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a * (z ^ 2 / (XE ω₁ q z - a) ^ 2))
          (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        intro a _
        have hden : Tendsto (fun z : ℂ ↦ z ^ 2 * XE ω₁ q z - a * z ^ 2) (𝓝[≠] 0) (𝓝 1) := by
          have ha0 : Tendsto (fun z : ℂ ↦ a * z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
            simpa using (hid0.pow 2).const_mul a
          simpa using hX.sub ha0
        have ht1 : Tendsto (fun z : ℂ ↦ z ^ 2 / (XE ω₁ q z - a)) (𝓝[≠] 0) (𝓝 0) := by
          have hd := (hid0.pow 4).div hden one_ne_zero
          have hq_lim : Tendsto (fun z : ℂ ↦ z ^ 4 / (z ^ 2 * XE ω₁ q z - a * z ^ 2))
              (𝓝[≠] 0) (𝓝 0) := by
            simpa [Pi.div_def] using hd
          refine hq_lim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz_ne
          have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz_ne
          have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hzne
          have hrew : z ^ 4 / (z ^ 2 * XE ω₁ q z - a * z ^ 2) =
              (z ^ 2 * z ^ 2) / (z ^ 2 * (XE ω₁ q z - a)) := by ring_nf
          rw [hrew, mul_div_mul_left _ _ hz2]
        have ht2 : Tendsto (fun z : ℂ ↦ z ^ 2 / (XE ω₁ q z - a) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
          have hd := (hid0.pow 6).div (hden.pow 2) (by norm_num)
          have hq_lim : Tendsto (fun z : ℂ ↦ z ^ 6 / (z ^ 2 * XE ω₁ q z - a * z ^ 2) ^ 2)
              (𝓝[≠] 0) (𝓝 0) := by
            simpa [Pi.div_def] using hd
          refine hq_lim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz_ne
          have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz_ne
          have hz4 : z ^ 4 ≠ 0 := pow_ne_zero 4 hzne
          have hrew : z ^ 6 / (z ^ 2 * XE ω₁ q z - a * z ^ 2) ^ 2 =
              (z ^ 4 * z ^ 2) / (z ^ 4 * (XE ω₁ q z - a) ^ 2) := by ring_nf
          rw [hrew, mul_div_mul_left _ _ hz4]
        simpa using (ht1.const_mul (veluVx (cert.A₀ : ℂ) a)).add
          (ht2.const_mul (veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a))
      simpa using tendsto_finsetSum S_C hterm
    have htot := hX.add hsum0
    rw [add_zero] at htot
    refine htot.congr fun z ↦ ?_
    dsimp [W₁, veluX]
    rw [mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hW₂_pole : Tendsto (fun z : ℂ ↦ z ^ 2 * W₂ z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hc := (tendsto_sq_mul_XE_zero hω₁ hq1).comp (hmul_nhdsNE0 hα_ne)
    refine hc.congr fun z ↦ ?_
    dsimp [W₂, Function.comp_def]; ring
  let A' : ℂ := α_C ^ 4 * (cert.A₀ : ℂ)
  let B' : ℂ := α_C ^ 6 * (cert.B₀ : ℂ)
  have hW₁_ode : ∀ z ∈ Metric.ball 0 R \ {0},
      (deriv W₁ z) ^ 2 = 4 * (W₁ z ^ 3 + A' * W₁ z + B') := by
    intro z hz
    have hzU := hball_sub_U hz
    obtain ⟨hz1, _, hxS⟩ := hU_mem.mp hzU
    rw [(hW₁_hasDeriv hzU).deriv]
    obtain ⟨hns_z, _⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz1
    have hcub := velu_point_curve_equation_of_isAlgClosed hG_sub hns_z hxS
    dsimp only at hcub
    rw [hvA, hvB] at hcub
    dsimp [W₁, A', B']
    linear_combination 4 * hcub
  have hW₂_ode : ∀ z ∈ Metric.ball 0 R \ {0},
      (deriv W₂ z) ^ 2 = 4 * (W₂ z ^ 3 + A' * W₂ z + B') := by
    intro z hz
    have hzU := hball_sub_U hz
    obtain ⟨_, hz2, _⟩ := hU_mem.mp hzU
    rw [(hW₂_hasDeriv hzU).deriv]
    have hcub := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hz2
    dsimp [W₂, A', B']
    linear_combination 4 * α_C ^ 6 * hcub
  obtain ⟨r₀, hr₀_pos, _, hloc_eq⟩ :=
    weierstrass_uniqueness_of_ode_and_pole hR_pos
      (hW₁_diff_U.mono hball_sub_U) (hW₂_diff_U.mono hball_sub_U)
      hW₁_pole hW₂_pole hW₁_ode hW₂_ode
  let z₀ : ℂ := ((r₀ / 2 : ℝ) : ℂ)
  have hz₀_punc : z₀ ∈ Metric.ball 0 r₀ \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hr₀_pos
    · exact Complex.ofReal_ne_zero.mpr (half_pos hr₀_pos).ne'
  have hz₀_U : z₀ ∈ U := hball_sub_U ⟨Metric.ball_subset_ball (by assumption) hz₀_punc.1, hz₀_punc.2⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, W₁ z = W₂ z := by
    have hopen_p : IsOpen (Metric.ball (0 : ℂ) r₀ \ {0}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hev : ∀ᶠ z in 𝓝[≠] z₀, W₁ z = W₂ z := by
      filter_upwards [(hopen_p.mem_nhds hz₀_punc) |> fun h ↦ mem_nhdsWithin_of_mem_nhds h] with z hz
      exact hloc_eq z hz
    exact hev.frequently
  have hW_eq_U : ∀ z ∈ U, W₁ z = W₂ z := fun z hz ↦
    (hW₁_diff_U.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
      (hW₂_diff_U.analyticOnNhd hU_open) hU_pre hz₀_U hfreq hz
  have hY_eq_U : ∀ z ∈ U,
      veluY S_C (cert.A₀ : ℂ) (cert.B₀ : ℂ) (XE ω₁ q z) (YE ω₁ q z) =
        α_C ^ 3 * YE ω₁ q (α_C * z) := by
    intro z hzU
    have hev : W₁ =ᶠ[𝓝 z] W₂ := by
      filter_upwards [hU_open.mem_nhds hzU] with w hw
      exact hW_eq_U w hw
    have hder := ((hW₁_hasDeriv hzU).congr_of_eventuallyEq hev.symm).unique (hW₂_hasDeriv hzU)
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    linear_combination hder
  -- Boundary 1: `w ∈ Λ ⟹ α_C * w ∈ Λ`:
  have hΛ_stab : ∀ w ∈ Λ, α_C * w ∈ Λ := by
    intro w hw
    by_contra hnot
    have hev_zw : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z + w ∈ U := by
      have hev1 := eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ
      have hev_q := (hmul_nhdsNE0 hq_norm_ne).eventually hev1
      have hc_add : Continuous (fun z : ℂ ↦ α_C * (z + w)) :=
        continuous_const.mul (continuous_id.add continuous_const)
      have hev_α : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), α_C * (z + w) ∉ Λ := by
        have hopen_Λc : IsOpen Λᶜ := (isClosed_periodLattice hω₁ τ).isOpen_compl
        have hm0 : α_C * ((0 : ℂ) + w) ∈ Λᶜ := by simpa using hnot
        exact ((hc_add.tendsto 0).eventually (hopen_Λc.mem_nhds hm0)).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [hev1, hev_q, hev_α] with z hz1 hzq hzα
      have hzw_not_Λ : z + w ∉ Λ := fun hm ↦
        hz1 (by
          change z ∈ Λ
          simpa using sub_mem_periodLattice hm hw)
      have hzw_not_S : XE ω₁ q (z + w) ∉ S_C := by
        intro hxS
        have hqw := hS_q_mem_Λ hzw_not_Λ hxS
        have hqw_Λ : (cert.q_norm : ℂ) * w ∈ Λ := by
          refine (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ ((cert.q_norm : ℂ) * w)).mp ?_
          rw [ellipticParamPoint_nsmul hω₁ τ hA_τ hB_τ cert.q_norm w,
            (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ w).mpr hw, nsmul_zero]
        apply hzq
        have hsub := sub_mem_periodLattice hqw hqw_Λ
        change (cert.q_norm : ℂ) * z ∈ Λ
        simpa [mul_add] using hsub
      exact hU_mem.mpr ⟨hzw_not_Λ, hzα, hzw_not_S⟩
    have hlhs0 : Tendsto (fun z : ℂ ↦ z ^ 2 * W₂ (z + w)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hc_α : ContinuousAt (fun z : ℂ ↦ α_C ^ 2 * XE ω₁ q (α_C * (z + w))) 0 := by
        have hcont_in : Continuous (fun z : ℂ ↦ α_C * (z + w)) :=
          continuous_const.mul (continuous_id.add continuous_const)
        have hX_at : ContinuousAt (XE ω₁ q) ((fun z : ℂ ↦ α_C * (z + w)) 0) := by
          refine ((differentiableOn_XE hω₁ τ).differentiableAt ?_).continuousAt
          exact (isClosed_periodLattice hω₁ τ).isOpen_compl.mem_nhds (by simpa using hnot)
        exact continuousAt_const.mul
          (ContinuousAt.comp (f := fun z : ℂ ↦ α_C * (z + w)) hX_at hcont_in.continuousAt)
      have ht := (hid0.pow 2).mul (hc_α.tendsto.mono_left nhdsWithin_le_nhds)
      simpa [W₂] using ht
    have hev_eq : (fun z : ℂ ↦ z ^ 2 * W₁ z) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun z : ℂ ↦ z ^ 2 * W₂ (z + w)) := by
      filter_upwards [hev_zw] with z hzwU
      rw [← hW_eq_U (z + w) hzwU]
      dsimp [W₁]
      rw [XE_add_period hω₁ τ z hw]
    exact one_ne_zero (tendsto_nhds_unique (hW₁_pole.congr' hev_eq) hlhs0)
  -- Boundary 2: for `z₁ ∉ Λ`, `XE z₁ ∈ S_C ↔ α_C * z₁ ∈ Λ`:
  have hker_iff : ∀ {z₁ : ℂ}, z₁ ∉ Λ → (XE ω₁ q z₁ ∈ S_C ↔ α_C * z₁ ∈ Λ) := by
    intro z₁ hz₁
    constructor
    · intro haS
      by_contra hnot_α
      set a := XE ω₁ q z₁
      obtain ⟨hns₁, _⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz₁
      have hb_ne0 : YE ω₁ q z₁ ≠ 0 := hS_y_ne hns₁ haS
      have hua_ne0 : veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a ≠ 0 := by
        unfold veluUx
        rw [← shortCurve_eq_of_affine hns₁.1]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hb_ne0)
      have hqz₁_Λ : (cert.q_norm : ℂ) * z₁ ∈ Λ := hS_q_mem_Λ hz₁ haS
      have hev_U : ∀ᶠ z : ℂ in 𝓝[≠] z₁, z ∈ U := by
        have hopen1 : IsOpen Λᶜ := (isClosed_periodLattice hω₁ τ).isOpen_compl
        have hopen2 : IsOpen ((fun z : ℂ ↦ α_C * z) ⁻¹' Λ)ᶜ :=
          ((isClosed_periodLattice hω₁ τ).preimage (continuous_const.mul continuous_id)).isOpen_compl
        have hshift_map : Tendsto (fun z : ℂ ↦ (cert.q_norm : ℂ) * (z - z₁))
            (𝓝[≠] z₁) (𝓝[≠] (0 : ℂ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have hc : Continuous (fun z : ℂ ↦ (cert.q_norm : ℂ) * (z - z₁)) :=
              continuous_const.mul (continuous_id.sub continuous_const)
            simpa using (hc.tendsto z₁).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz_ne
            exact mul_ne_zero hq_norm_ne (sub_ne_zero.mpr hz_ne)
        have hev_q := hshift_map.eventually (eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen1.mem_nhds hz₁),
          mem_nhdsWithin_of_mem_nhds (hopen2.mem_nhds hnot_α), hev_q] with z hz_not hα_not hq_not
        refine hU_mem.mpr ⟨hz_not, hα_not, fun hxS ↦ hq_not ?_⟩
        have hqz := hS_q_mem_Λ hz_not hxS
        have hsub := sub_mem_periodLattice hqz hqz₁_Λ
        change (cert.q_norm : ℂ) * (z - z₁) ∈ Λ
        simpa [mul_sub] using hsub
      have hX_cont₁ : ContinuousAt (XE ω₁ q) z₁ :=
        ((differentiableOn_XE hω₁ τ).differentiableAt
          ((isClosed_periodLattice hω₁ τ).isOpen_compl.mem_nhds hz₁)).continuousAt
      have hXα_cont₁ : ContinuousAt (fun z : ℂ ↦ α_C ^ 2 * XE ω₁ q (α_C * z)) z₁ := by
        have hc_in : Continuous (fun z : ℂ ↦ α_C * z) := continuous_const.mul continuous_id
        have hX_at : ContinuousAt (XE ω₁ q) (α_C * z₁) :=
          ((differentiableOn_XE hω₁ τ).differentiableAt
            ((isClosed_periodLattice hω₁ τ).isOpen_compl.mem_nhds hnot_α)).continuousAt
        exact continuousAt_const.mul (hX_at.comp hc_in.continuousAt)
      have hrhs0 : Tendsto (fun z : ℂ ↦ (XE ω₁ q z - a) ^ 2 * W₂ z) (𝓝[≠] z₁) (𝓝 0) := by
        have hc : ContinuousAt (fun z : ℂ ↦ (XE ω₁ q z - a) ^ 2 * W₂ z) z₁ :=
          ((hX_cont₁.sub (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ a) z₁)).pow 2).mul
            hXα_cont₁
        have ht : Tendsto (fun z : ℂ ↦ (XE ω₁ q z - a) ^ 2 * W₂ z) (𝓝[≠] z₁)
            (𝓝 ((XE ω₁ q z₁ - a) ^ 2 * W₂ z₁)) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa [a] using ht
      have hlhs_ua : Tendsto (fun z : ℂ ↦ (XE ω₁ q z - a) ^ 2 * W₁ z) (𝓝[≠] z₁)
          (𝓝 (veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a)) := by
        let restFn : ℂ → ℂ := fun z ↦
          XE ω₁ q z + ∑ a' ∈ S_C.erase a,
            (veluVx (cert.A₀ : ℂ) a' / (XE ω₁ q z - a') +
              veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a' / (XE ω₁ q z - a') ^ 2)
        have hrest_cont : ContinuousAt restFn z₁ := by
          have hsum_cont : ContinuousAt
              (fun z : ℂ ↦ ∑ a' ∈ S_C.erase a,
                (veluVx (cert.A₀ : ℂ) a' / (XE ω₁ q z - a') +
                  veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a' / (XE ω₁ q z - a') ^ 2)) z₁ :=
            tendsto_finsetSum (S_C.erase a) fun a' ha' ↦ by
              have ha_ne : a - a' ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase ha').symm
              have hsub_c : ContinuousAt (fun z ↦ XE ω₁ q z - a') z₁ :=
                hX_cont₁.sub continuousAt_const
              exact (continuousAt_const.div hsub_c ha_ne).add
                (continuousAt_const.div (hsub_c.pow 2) (pow_ne_zero 2 ha_ne))
          exact hX_cont₁.add hsum_cont
        have ht_full : Tendsto
            (fun z : ℂ ↦ (XE ω₁ q z - a) ^ 2 * restFn z +
              veluVx (cert.A₀ : ℂ) a * (XE ω₁ q z - a) +
              veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a)
            (𝓝[≠] z₁) (𝓝 (veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a)) := by
          have hc_full : ContinuousAt
              (fun z : ℂ ↦ (XE ω₁ q z - a) ^ 2 * restFn z +
                veluVx (cert.A₀ : ℂ) a * (XE ω₁ q z - a) +
                veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a) z₁ :=
            ((((hX_cont₁.sub continuousAt_const).pow 2).mul hrest_cont).add
              (continuousAt_const.mul (hX_cont₁.sub continuousAt_const))).add continuousAt_const
          have ht0 : Tendsto
              (fun z : ℂ ↦ (XE ω₁ q z - a) ^ 2 * restFn z +
                veluVx (cert.A₀ : ℂ) a * (XE ω₁ q z - a) +
                veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a)
              (𝓝[≠] z₁)
              (𝓝 ((XE ω₁ q z₁ - a) ^ 2 * restFn z₁ +
                veluVx (cert.A₀ : ℂ) a * (XE ω₁ q z₁ - a) +
                veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a)) :=
            hc_full.tendsto.mono_left nhdsWithin_le_nhds
          simpa [a] using ht0
        refine ht_full.congr' ?_
        filter_upwards [hev_U] with z hzU
        have hx_not_S : XE ω₁ q z ∉ S_C := (hU_mem.mp hzU).2.2
        have hxa_ne : XE ω₁ q z - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx_not_S (h ▸ haS)
        have hsplit_S :
            ∑ a' ∈ S_C,
              (veluVx (cert.A₀ : ℂ) a' / (XE ω₁ q z - a') +
                veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a' / (XE ω₁ q z - a') ^ 2) =
            (veluVx (cert.A₀ : ℂ) a / (XE ω₁ q z - a) +
              veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a / (XE ω₁ q z - a) ^ 2) +
            ∑ a' ∈ S_C.erase a,
              (veluVx (cert.A₀ : ℂ) a' / (XE ω₁ q z - a') +
                veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a' / (XE ω₁ q z - a') ^ 2) := by
          conv_lhs => rw [← Finset.insert_erase haS]
          rw [Finset.sum_insert (Finset.notMem_erase a S_C)]
        dsimp only [W₁, veluX]
        rw [hsplit_S]
        dsimp only [restFn]
        field_simp [hxa_ne]; ring
      have hev_eq : (fun z : ℂ ↦ (XE ω₁ q z - a) ^ 2 * W₁ z) =ᶠ[𝓝[≠] z₁]
          (fun z : ℂ ↦ (XE ω₁ q z - a) ^ 2 * W₂ z) := by
        filter_upwards [hev_U] with z hzU
        rw [hW_eq_U z hzU]
      exact hua_ne0 (tendsto_nhds_unique hlhs_ua (hrhs0.congr' hev_eq.symm))
    · intro hα_Λ
      by_contra hx_not_S
      have hX_cont₁ : ContinuousAt (XE ω₁ q) z₁ :=
        ((differentiableOn_XE hω₁ τ).differentiableAt
          ((isClosed_periodLattice hω₁ τ).isOpen_compl.mem_nhds hz₁)).continuousAt
      have hshift_map : Tendsto (fun z : ℂ ↦ α_C * (z - z₁))
          (𝓝[≠] z₁) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun z : ℂ ↦ α_C * (z - z₁)) :=
            continuous_const.mul (continuous_id.sub continuous_const)
          simpa using (hc.tendsto z₁).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz_ne
          exact mul_ne_zero hα_ne (sub_ne_zero.mpr hz_ne)
      have hev_U : ∀ᶠ z : ℂ in 𝓝[≠] z₁, z ∈ U := by
        have hopen1 : IsOpen Λᶜ := (isClosed_periodLattice hω₁ τ).isOpen_compl
        have hopenS : IsOpen (S_C : Set ℂ)ᶜ := S_C.finite_toSet.isClosed.isOpen_compl
        have hev_S : ∀ᶠ z : ℂ in 𝓝[≠] z₁, XE ω₁ q z ∉ S_C :=
          (hX_cont₁.tendsto.eventually (hopenS.mem_nhds hx_not_S)).filter_mono
            nhdsWithin_le_nhds
        have hev_α := hshift_map.eventually (eventually_not_mem_periodLattice_nhdsNE_zero hω₁ τ)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen1.mem_nhds hz₁), hev_S, hev_α] with
          z hz_not hxS_not hα_diff_not
        refine hU_mem.mpr ⟨hz_not, fun hαz_Λ ↦ hα_diff_not ?_, hxS_not⟩
        have hsub := sub_mem_periodLattice hαz_Λ hα_Λ
        change α_C * (z - z₁) ∈ Λ
        simpa [mul_sub] using hsub
      have hW₁_cont : ContinuousAt W₁ z₁ := by
        have hsum_cont : ContinuousAt
            (fun z : ℂ ↦ ∑ a ∈ S_C,
              (veluVx (cert.A₀ : ℂ) a / (XE ω₁ q z - a) +
                veluUx (cert.A₀ : ℂ) (cert.B₀ : ℂ) a / (XE ω₁ q z - a) ^ 2)) z₁ :=
          tendsto_finsetSum S_C fun a ha ↦ by
            have hxa : XE ω₁ q z₁ - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx_not_S (h ▸ ha)
            have hsub_c : ContinuousAt (fun z ↦ XE ω₁ q z - a) z₁ :=
              hX_cont₁.sub continuousAt_const
            exact (continuousAt_const.div hsub_c hxa).add
              (continuousAt_const.div (hsub_c.pow 2) (pow_ne_zero 2 hxa))
        exact hX_cont₁.add hsum_cont
      have hlhs0 : Tendsto (fun z : ℂ ↦ (α_C * (z - z₁)) ^ 2 * W₁ z) (𝓝[≠] z₁) (𝓝 0) := by
        have hc : ContinuousAt (fun z : ℂ ↦ (α_C * (z - z₁)) ^ 2 * W₁ z) z₁ :=
          (((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.pow 2).mul
            hW₁_cont)
        have ht0 : Tendsto (fun z : ℂ ↦ (α_C * (z - z₁)) ^ 2 * W₁ z) (𝓝[≠] z₁)
            (𝓝 ((α_C * (z₁ - z₁)) ^ 2 * W₁ z₁)) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ht0
      have hrhs_α : Tendsto (fun z : ℂ ↦ (α_C * (z - z₁)) ^ 2 * W₂ z) (𝓝[≠] z₁)
          (𝓝 (α_C ^ 2)) := by
        have hcomp := ((tendsto_sq_mul_XE_zero hω₁ hq1).comp hshift_map).const_mul (α_C ^ 2)
        rw [mul_one] at hcomp
        refine hcomp.congr fun z ↦ ?_
        dsimp [W₂, Function.comp_def]
        have hsplit : α_C * z = α_C * (z - z₁) + α_C * z₁ := by ring
        rw [hsplit, XE_add_period hω₁ τ (α_C * (z - z₁)) hα_Λ]
        ring
      have hev_eq : (fun z : ℂ ↦ (α_C * (z - z₁)) ^ 2 * W₁ z) =ᶠ[𝓝[≠] z₁]
          (fun z : ℂ ↦ (α_C * (z - z₁)) ^ 2 * W₂ z) := by
        filter_upwards [hev_U] with z hzU
        rw [hW_eq_U z hzU]
      exact (pow_ne_zero 2 hα_ne) (tendsto_nhds_unique hrhs_α (hlhs0.congr' hev_eq))
  refine ⟨hΛ_stab, fun {z} hz ↦ (hH_zero_iff (XE ω₁ q z)).trans (hker_iff hz), ?_⟩
  intro z hz hH_ne
  have hx_not_S : XE ω₁ q z ∉ S_C := fun hxS ↦ hH_ne ((hH_zero_iff _).mpr hxS)
  have hα_not_Λ : α_C * z ∉ Λ := fun hα ↦ hx_not_S ((hker_iff hz).mpr hα)
  have hzU : z ∈ U := hU_mem.mpr ⟨hz, hα_not_Λ, hx_not_S⟩
  refine ⟨?_, ?_⟩
  · unfold certKohelX
    rw [← hvX_kohel hx_not_S]
    have h1 := hW_eq_U z hzU
    dsimp [W₁, W₂] at h1
    rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hα_ne)]
  · unfold certKohelY
    rw [← veluY_eq_kohelYNum_div cert hs_C hS_card hden_eq hx_not_S (YE ω₁ q z),
      hY_eq_U z hzU, mul_div_cancel_left₀ _ (pow_ne_zero 3 hα_ne)]

private lemma cert_delta_ne_zero (cert : OddVeluKernelCert) :
    4 * cert.A₀ ^ 3 + 27 * cert.B₀ ^ 2 ≠ 0 := by
  let _ := cert.hEll
  intro h0
  have hq0 : (4 * (cert.A₀ : ℚ) ^ 3 + 27 * (cert.B₀ : ℚ) ^ 2 : ℚ) = 0 := by exact_mod_cast h0
  apply (shortWeierstrassCurve (cert.A₀ : ℚ) (cert.B₀ : ℚ)).isUnit_Δ.ne_zero
  dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination -16 * hq0

theorem certKohel_nonsingular (cert : OddVeluKernelCert)
    {F : Type} [Field F] [CharZero F]
    (hF_emb : Nonempty (F →+* ℂ))
    {s : F} (hs : s ^ 2 = (cert.d_sq : F))
    {x y : F} (hns : (shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)).toAffine.Nonsingular x y)
    (hH : (cert.hPoly s).eval x ≠ 0) :
    (shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)).toAffine.Nonsingular
      (certKohelX cert s x) (certKohelY cert s x y) := by
  obtain ⟨f⟩ := hF_emb
  let _ : (shortWeierstrassCurve (cert.A₀ : ℚ) (cert.B₀ : ℚ)).IsElliptic := cert.hEll
  let _ : (shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)).IsElliptic :=
    shortCharZero_isElliptic_of_rat cert.A₀ cert.B₀
  let _ : (shortWeierstrassCurve (cert.A₀ : ℂ) (cert.B₀ : ℂ)).IsElliptic :=
    shortCharZero_isElliptic_of_rat cert.A₀ cert.B₀
  have hs_C : (f s) ^ 2 = (cert.d_sq : ℂ) := by
    have h := congrArg f hs; simpa using h
  obtain ⟨τ, q_r, ω₁, _, _, hω₁, hq_eq, hA_qr, hB_qr⟩ :=
    exists_real_tate_uniformization_params_all cert.A₀ cert.B₀ (cert_delta_ne_zero cert)
  have hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (cert.A₀ : ℂ) := by
    unfold scaleLam; rw [hq_eq]; exact hA_qr
  have hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (cert.B₀ : ℂ) := by
    unfold scaleLam; rw [hq_eq]; exact hB_qr
  obtain ⟨_, hker_iff, hkohel_eq⟩ :=
    cert_complex_uniformization_identities cert hs_C hω₁ τ hA_τ hB_τ
  have hns_C : (shortWeierstrassCurve (cert.A₀ : ℂ) (cert.B₀ : ℂ)).toAffine.Nonsingular
      (f x) (f y) := shortNonsingular_map f hns
  obtain ⟨z, hz_pt⟩ :=
    ellipticParamPoint_surjective hω₁ τ hA_τ hB_τ (Point.some (f x) (f y) hns_C)
  have hz_not_Λ : z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) := by
    intro hmem
    have h0 := (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ z).mpr hmem
    rw [hz_pt] at h0; exact nomatch h0
  obtain ⟨_, hpt_some⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz_not_Λ
  obtain ⟨hXE_eq, hYE_eq⟩ := Point.some.inj (hpt_some.symm.trans hz_pt)
  have hHC_ne : (cert.hPoly (f s)).eval (f x) ≠ 0 := by
    have hev : (cert.hPoly (f s)).eval (f x) = f ((cert.hPoly s).eval x) := by
      rw [← cert.hPoly_map f s, Polynomial.eval_map, Polynomial.eval₂_hom]
    rw [hev]
    exact fun h0 ↦ hH (f.injective (h0.trans (map_zero f).symm))
  rw [← hXE_eq] at hHC_ne
  obtain ⟨hkX, hkY⟩ := hkohel_eq hz_not_Λ hHC_ne
  have hαz_not_Λ : certAlpha cert (f s) * z ∉ periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ)) :=
    fun hm ↦ hHC_ne ((hker_iff hz_not_Λ).mpr hm)
  have hcub_C := YE_sq_eq_cubic hω₁ τ hA_τ hB_τ hαz_not_Λ
  rw [← hkX, ← hkY, hXE_eq, hYE_eq, ← map_certKohelX, ← map_certKohelY] at hcub_C
  have hcub_F : (certKohelY cert s x y) ^ 2 =
      (certKohelX cert s x) ^ 3 + (cert.A₀ : F) * certKohelX cert s x + (cert.B₀ : F) := by
    apply f.injective
    simpa only [map_pow, map_add, map_mul, map_intCast] using hcub_C
  let _ : (shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)).IsElliptic :=
    shortCharZero_isElliptic_of_rat cert.A₀ cert.B₀
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  dsimp [shortWeierstrassCurve]
  linear_combination hcub_F

/-- Field-polymorphic normalized Kohel–Vélu point map on `shortWeierstrassCurve cert.A₀ cert.B₀`. -/
def certPointFun (cert : OddVeluKernelCert)
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (hF_emb : Nonempty (F →+* ℂ))
    {s : F} (hs : s ^ 2 = (cert.d_sq : F))
    (P : (shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)).toAffine.Point) :
    (shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)).toAffine.Point :=
  match P with
  | 0 => 0
  | Point.some x y hns =>
    if hH : (cert.hPoly s).eval x = 0 then 0
    else Point.some (certKohelX cert s x) (certKohelY cert s x y)
      (certKohel_nonsingular cert hF_emb hs hns hH)

theorem mapShortPointRingHom_certPointFun (cert : OddVeluKernelCert)
    {F₁ F₂ : Type} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂]
    (hF₁ : Nonempty (F₁ →+* ℂ)) (hF₂ : Nonempty (F₂ →+* ℂ))
    (g : F₁ →+* F₂) {s₁ : F₁} {s₂ : F₂}
    (hs₁ : s₁ ^ 2 = (cert.d_sq : F₁)) (hs₂ : s₂ ^ 2 = (cert.d_sq : F₂))
    (hgs : g s₁ = s₂)
    (P : (shortWeierstrassCurve (cert.A₀ : F₁) (cert.B₀ : F₁)).toAffine.Point) :
    mapShortPointRingHom cert.A₀ cert.B₀ g (certPointFun cert hF₁ hs₁ P) =
      certPointFun cert hF₂ hs₂ (mapShortPointRingHom cert.A₀ cert.B₀ g P) := by
  cases P with
  | zero =>
    change mapShortPointRingHom cert.A₀ cert.B₀ g 0 =
      certPointFun cert hF₂ hs₂ (mapShortPointRingHom cert.A₀ cert.B₀ g 0)
    rw [mapShortPointRingHom_zero]; rfl
  | some x y hns =>
    rw [mapShortPointRingHom_some]
    dsimp only [certPointFun]
    have hH_eval : (cert.hPoly s₂).eval (g x) = g ((cert.hPoly s₁).eval x) := by
      rw [← hgs, ← cert.hPoly_map g s₁, Polynomial.eval_map, Polynomial.eval₂_hom]
    have hH_iff : (cert.hPoly s₂).eval (g x) = 0 ↔ (cert.hPoly s₁).eval x = 0 := by
      rw [hH_eval]
      exact ⟨fun h0 ↦ g.injective (h0.trans (map_zero g).symm), fun h0 ↦ by rw [h0, map_zero]⟩
    by_cases hH₁ : (cert.hPoly s₁).eval x = 0
    · have hH₂ : (cert.hPoly s₂).eval (g x) = 0 := hH_iff.mpr hH₁
      simp only [hH₁, hH₂, ↓reduceDIte, mapShortPointRingHom_zero]
    · have hH₂ : (cert.hPoly s₂).eval (g x) ≠ 0 := mt hH_iff.mp hH₁
      simp only [hH₁, hH₂, ↓reduceDIte, mapShortPointRingHom_some,
        map_certKohelX, map_certKohelY, hgs]

theorem certPointFun_complex_ellipticParamPoint (cert : OddVeluKernelCert)
    {s_C : ℂ} (hs_C : s_C ^ 2 = (cert.d_sq : ℂ))
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (cert.A₀ : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (cert.B₀ : ℂ))
    (z : ℂ) :
    certPointFun cert ⟨RingHom.id ℂ⟩ hs_C (ellipticParamPoint hω₁ τ hA_τ hB_τ z) =
      ellipticParamPoint hω₁ τ hA_τ hB_τ (certAlpha cert s_C * z) := by
  let _ : (shortWeierstrassCurve (cert.A₀ : ℚ) (cert.B₀ : ℚ)).IsElliptic := cert.hEll
  let _ : (shortWeierstrassCurve (cert.A₀ : ℂ) (cert.B₀ : ℂ)).IsElliptic :=
    shortCharZero_isElliptic_of_rat cert.A₀ cert.B₀
  obtain ⟨hΛ_stab, hker_iff, hkohel_eq⟩ :=
    cert_complex_uniformization_identities cert hs_C hω₁ τ hA_τ hB_τ
  set Λ := periodLattice ω₁ ((ω₁ : ℂ) * (τ : ℂ))
  by_cases hz : z ∈ Λ
  · rw [(ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ z).mpr hz,
      (ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ _).mpr (hΛ_stab z hz)]
    rfl
  · obtain ⟨hns_z, hpt_z⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hz
    rw [hpt_z]
    dsimp only [certPointFun]
    by_cases hH : (cert.hPoly s_C).eval (XE ω₁ (cexp (2 * Real.pi * I * (τ : ℂ))) z) = 0
    · simp only [hH, ↓reduceDIte]
      exact ((ellipticParamPoint_eq_zero_iff hω₁ τ hA_τ hB_τ _).mpr ((hker_iff hz).mp hH)).symm
    · simp only [hH, ↓reduceDIte]
      have hα_not_Λ : certAlpha cert s_C * z ∉ Λ := mt (hker_iff hz).mpr hH
      obtain ⟨_, hpt_α⟩ := ellipticParamPoint_of_not_mem hω₁ τ hA_τ hB_τ hα_not_Λ
      rw [hpt_α, Point.some.injEq]
      exact hkohel_eq hz hH

/-- Field-polymorphic Kohel–Vélu CM endomorphism `AddMonoidHom` on
`shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)`. -/
def certEndoHom (cert : OddVeluKernelCert)
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (hF_emb : Nonempty (F →+* ℂ))
    {s : F} (hs : s ^ 2 = (cert.d_sq : F)) :
    (shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)).toAffine.Point →+
      (shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)).toAffine.Point where
  toFun := certPointFun cert hF_emb hs
  map_zero' := rfl
  map_add' := fun P₁ P₂ ↦ by
    obtain ⟨f⟩ := id hF_emb
    let _ : (shortWeierstrassCurve (cert.A₀ : ℚ) (cert.B₀ : ℚ)).IsElliptic := cert.hEll
    let _ : (shortWeierstrassCurve (cert.A₀ : ℂ) (cert.B₀ : ℂ)).IsElliptic :=
      shortCharZero_isElliptic_of_rat cert.A₀ cert.B₀
    have hs_C : (f s) ^ 2 = (cert.d_sq : ℂ) := by
      have h := congrArg f hs; simpa using h
    obtain ⟨τ, q_r, ω₁, _, _, hω₁, hq_eq, hA_qr, hB_qr⟩ :=
      exists_real_tate_uniformization_params_all cert.A₀ cert.B₀ (cert_delta_ne_zero cert)
    have hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (cert.A₀ : ℂ) := by
      unfold scaleLam; rw [hq_eq]; exact hA_qr
    have hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (cert.B₀ : ℂ) := by
      unfold scaleLam; rw [hq_eq]; exact hB_qr
    apply mapShortPointRingHom_injective cert.A₀ cert.B₀ f
    rw [map_add,
      mapShortPointRingHom_certPointFun cert hF_emb ⟨RingHom.id ℂ⟩ f hs hs_C rfl,
      mapShortPointRingHom_certPointFun cert hF_emb ⟨RingHom.id ℂ⟩ f hs hs_C rfl,
      mapShortPointRingHom_certPointFun cert hF_emb ⟨RingHom.id ℂ⟩ f hs hs_C rfl,
      map_add]
    obtain ⟨z₁, hz₁⟩ := ellipticParamPoint_surjective hω₁ τ hA_τ hB_τ
      (mapShortPointRingHom cert.A₀ cert.B₀ f P₁)
    obtain ⟨z₂, hz₂⟩ := ellipticParamPoint_surjective hω₁ τ hA_τ hB_τ
      (mapShortPointRingHom cert.A₀ cert.B₀ f P₂)
    rw [← hz₁, ← hz₂, ← ellipticParamPoint_add,
      certPointFun_complex_ellipticParamPoint cert hs_C hω₁ τ hA_τ hB_τ,
      certPointFun_complex_ellipticParamPoint cert hs_C hω₁ τ hA_τ hB_τ,
      certPointFun_complex_ellipticParamPoint cert hs_C hω₁ τ hA_τ hB_τ,
      mul_add, ellipticParamPoint_add]

theorem certEndoHom_quad (cert : OddVeluKernelCert)
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (hF_emb : Nonempty (F →+* ℂ))
    {s : F} (hs : s ^ 2 = (cert.d_sq : F))
    (P : (shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)).toAffine.Point) :
    let φ := certEndoHom cert hF_emb hs
    φ (φ P) - cert.t_tr • φ P + (cert.q_norm : ℤ) • P = 0 := by
  intro φ
  obtain ⟨f⟩ := id hF_emb
  let _ : (shortWeierstrassCurve (cert.A₀ : ℚ) (cert.B₀ : ℚ)).IsElliptic := cert.hEll
  let _ : (shortWeierstrassCurve (cert.A₀ : ℂ) (cert.B₀ : ℂ)).IsElliptic :=
    shortCharZero_isElliptic_of_rat cert.A₀ cert.B₀
  have hs_C : (f s) ^ 2 = (cert.d_sq : ℂ) := by
    have h := congrArg f hs; simpa using h
  obtain ⟨τ, q_r, ω₁, _, _, hω₁, hq_eq, hA_qr, hB_qr⟩ :=
    exists_real_tate_uniformization_params_all cert.A₀ cert.B₀ (cert_delta_ne_zero cert)
  have hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (cert.A₀ : ℂ) := by
    unfold scaleLam; rw [hq_eq]; exact hA_qr
  have hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (cert.B₀ : ℂ) := by
    unfold scaleLam; rw [hq_eq]; exact hB_qr
  apply mapShortPointRingHom_injective cert.A₀ cert.B₀ f
  rw [map_add, map_sub, map_zsmul, map_zsmul, map_zero]
  change mapShortPointRingHom cert.A₀ cert.B₀ f
      (certPointFun cert hF_emb hs (certPointFun cert hF_emb hs P)) -
    cert.t_tr • mapShortPointRingHom cert.A₀ cert.B₀ f (certPointFun cert hF_emb hs P) +
    (cert.q_norm : ℤ) • mapShortPointRingHom cert.A₀ cert.B₀ f P = 0
  rw [mapShortPointRingHom_certPointFun cert hF_emb ⟨RingHom.id ℂ⟩ f hs hs_C rfl,
    mapShortPointRingHom_certPointFun cert hF_emb ⟨RingHom.id ℂ⟩ f hs hs_C rfl]
  obtain ⟨z, hz⟩ := ellipticParamPoint_surjective hω₁ τ hA_τ hB_τ
    (mapShortPointRingHom cert.A₀ cert.B₀ f P)
  rw [← hz,
    certPointFun_complex_ellipticParamPoint cert hs_C hω₁ τ hA_τ hB_τ,
    certPointFun_complex_ellipticParamPoint cert hs_C hω₁ τ hA_τ hB_τ]
  let E_hom := ellipticParamAddHom hω₁ τ hA_τ hB_τ
  have h_zsmul : ∀ (m : ℤ) (w : ℂ),
      m • ellipticParamPoint hω₁ τ hA_τ hB_τ w =
        ellipticParamPoint hω₁ τ hA_τ hB_τ ((m : ℂ) * w) := by
    intro m w
    have hm : m • E_hom w = E_hom (m • w) := (map_zsmul E_hom m w).symm
    simpa [E_hom, ellipticParamAddHom, zsmul_eq_mul] using hm
  rw [h_zsmul, h_zsmul]
  change E_hom (certAlpha cert (f s) * (certAlpha cert (f s) * z)) -
    E_hom ((cert.t_tr : ℂ) * (certAlpha cert (f s) * z)) +
    E_hom (((cert.q_norm : ℤ) : ℂ) * z) = 0
  rw [← map_sub, ← map_add]
  obtain ⟨hα_q, _⟩ := certAlpha_quad_and_ne_zero cert hs_C
  have harg0 : certAlpha cert (f s) * (certAlpha cert (f s) * z) -
      (cert.t_tr : ℂ) * (certAlpha cert (f s) * z) + ((cert.q_norm : ℤ) : ℂ) * z = 0 := by
    push_cast
    linear_combination z * hα_q
  rw [harg0, map_zero]

end GlobalUniformizationIdentity

/-! ## Section 4: Quadratic-Twist Transport onto Arbitrary Rational Short Integral Models -/

section QuadraticTwistTransport

private lemma mapShortPointRingHom_shortHomothetyEquiv
    {F₁ F₂ : Type} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂]
    (A₀ B₀ A B : ℤ) (g : F₁ →+* F₂) (u₁ : F₁ˣ) (u₂ : F₂ˣ)
    (hgu : g (u₁ : F₁) = (u₂ : F₂))
    (hA₁ : (A : F₁) = (u₁ : F₁) ^ 4 * (A₀ : F₁))
    (hB₁ : (B : F₁) = (u₁ : F₁) ^ 6 * (B₀ : F₁))
    (hA₂ : (A : F₂) = (u₂ : F₂) ^ 4 * (A₀ : F₂))
    (hB₂ : (B : F₂) = (u₂ : F₂) ^ 6 * (B₀ : F₂))
    (P : (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.Point) :
    mapShortPointRingHom A₀ B₀ g (shortHomothetyEquiv u₁ hA₁ hB₁ P) =
      shortHomothetyEquiv u₂ hA₂ hB₂ (mapShortPointRingHom A B g P) := by
  cases P with
  | zero =>
    change mapShortPointRingHom A₀ B₀ g (shortHomothetyEquiv u₁ hA₁ hB₁ 0) =
      shortHomothetyEquiv u₂ hA₂ hB₂ (mapShortPointRingHom A B g 0)
    rw [map_zero, mapShortPointRingHom_zero, mapShortPointRingHom_zero, map_zero]
  | some x y hns =>
    rw [mapShortPointRingHom_some]
    dsimp only [shortHomothetyEquiv, AddEquiv.trans_apply, affineCurveEqPointEquiv,
      variableChangePointEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, variableChangePointFun]
    rw [mapShortPointRingHom_some, Point.some.injEq]
    simp [variableChangeX, variableChangeY, Units.val_inv_eq_inv_val, map_inv₀, hgu]

private lemma mapShortPointRingHom_shortHomothetyEquiv_symm
    {F₁ F₂ : Type} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂]
    (A₀ B₀ A B : ℤ) (g : F₁ →+* F₂) (u₁ : F₁ˣ) (u₂ : F₂ˣ)
    (hgu : g (u₁ : F₁) = (u₂ : F₂))
    (hA₁ : (A : F₁) = (u₁ : F₁) ^ 4 * (A₀ : F₁))
    (hB₁ : (B : F₁) = (u₁ : F₁) ^ 6 * (B₀ : F₁))
    (hA₂ : (A : F₂) = (u₂ : F₂) ^ 4 * (A₀ : F₂))
    (hB₂ : (B : F₂) = (u₂ : F₂) ^ 6 * (B₀ : F₂))
    (Q : (shortWeierstrassCurve (A₀ : F₁) (B₀ : F₁)).toAffine.Point) :
    mapShortPointRingHom A B g ((shortHomothetyEquiv u₁ hA₁ hB₁).symm Q) =
      (shortHomothetyEquiv u₂ hA₂ hB₂).symm (mapShortPointRingHom A₀ B₀ g Q) := by
  apply (shortHomothetyEquiv u₂ hA₂ hB₂).injective
  rw [(shortHomothetyEquiv u₂ hA₂ hB₂).apply_symm_apply,
    ← mapShortPointRingHom_shortHomothetyEquiv A₀ B₀ A B g u₁ u₂ hgu hA₁ hB₁ hA₂ hB₂,
    (shortHomothetyEquiv u₁ hA₁ hB₁).apply_symm_apply]

private lemma j_mul_Δ_eq_c4_cubed_velu {F : Type} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] : W.j * W.Δ = W.c₄ ^ 3 := by
  rw [WeierstrassCurve.j, mul_comm, ← mul_assoc]
  have hinv : W.Δ * (↑(W.Δ'⁻¹) : F) = 1 := by
    rw [← WeierstrassCurve.coe_Δ', Units.val_inv_eq_inv_val]
    exact mul_inv_cancel₀ W.isUnit_Δ.ne_zero
  rw [hinv, one_mul]

private lemma exists_numberField_adjoin_rat_sq (K : Type) [Field K] [NumberField K] (r : ℚ) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K'),
      (∃ x : K', x ^ 2 = (r : K')) ∧ Nonempty (K →ₐ[ℚ] K') := by
  obtain ⟨σ_K⟩ : Nonempty (K →+* ℂ) := NumberField.Embeddings.instNonemptyRingHom K ℂ
  let φ_K : K →ₐ[ℚ] ℂ := σ_K.toRatAlgHom
  let e_K : K ≃ₐ[ℚ] φ_K.fieldRange := AlgEquiv.ofInjectiveField φ_K
  have _ : FiniteDimensional ℚ φ_K.fieldRange := e_K.toLinearEquiv.finiteDimensional
  obtain ⟨x_qb, hx_qb⟩ := IsAlgClosed.isSquare (r : qbar)
  have hx_sq_C : (x_qb : ℂ) ^ 2 = (r : ℂ) := by
    rw [sq]; exact (congrArg Subtype.val hx_qb).symm
  have hx_int : IsIntegral ℚ (x_qb : ℂ) := (mem_algebraicClosure_iff.mp x_qb.2).isIntegral
  let F_x : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({(x_qb : ℂ)} : Set ℂ)
  have _ : FiniteDimensional ℚ F_x := IntermediateField.adjoin.finiteDimensional hx_int
  let K' : IntermediateField ℚ ℂ := φ_K.fieldRange ⊔ F_x
  have hK'_nf : NumberField K' := ⟨⟩
  have hx_mem : (x_qb : ℂ) ∈ K' :=
    (@le_sup_right (IntermediateField ℚ ℂ) _ φ_K.fieldRange F_x)
      (IntermediateField.mem_adjoin_simple_self ℚ (x_qb : ℂ))
  let x_K' : K' := ⟨(x_qb : ℂ), hx_mem⟩
  have hx_sq_K' : x_K' ^ 2 = (r : K') := Subtype.ext (by simpa [x_K'] using hx_sq_C)
  let ι : K →ₐ[ℚ] K' :=
    (IntermediateField.inclusion
      (@le_sup_left (IntermediateField ℚ ℂ) _ φ_K.fieldRange F_x)).comp e_K.toAlgHom
  exact ⟨K', hK'_nf, ⟨x_K', hx_sq_K'⟩, ⟨ι⟩⟩

private lemma exists_galois_closure_with_I_and_two_sq
    (K : Type) [Field K] [NumberField K] (d : ℤ) (r : ℚ) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : IsGalois ℚ L),
      I ∈ L ∧ (∃ s : L, s ^ 2 = (d : L)) ∧ (∃ u : L, u ^ 2 = (r : L)) ∧
        Nonempty (K →ₐ[ℚ] L) := by
  obtain ⟨K₁, hK₁_nf, ⟨s₁, hs₁⟩, ⟨ι₁⟩⟩ := exists_numberField_adjoin_rat_sq K (d : ℚ)
  let _ : NumberField K₁ := hK₁_nf
  obtain ⟨K₂, hK₂_nf, ⟨u₂, hu₂⟩, ⟨ι₂⟩⟩ := exists_numberField_adjoin_rat_sq K₁ r
  let _ : NumberField K₂ := hK₂_nf
  obtain ⟨L, hL_nf, hL_gal, hI_L, ⟨ι₃⟩⟩ := exists_galois_closure_with_I K₂
  let s_L : L := ι₃ (ι₂ s₁)
  let u_L : L := ι₃ u₂
  have hs_L : s_L ^ 2 = (d : L) := by
    dsimp [s_L]; rw [← map_pow, ← map_pow, hs₁, map_ratCast, map_ratCast]; simp
  have hu_L : u_L ^ 2 = (r : L) := by
    dsimp [u_L]; rw [← map_pow, hu₂, map_ratCast]
  exact ⟨L, hL_nf, hL_gal, hI_L, ⟨s_L, hs_L⟩, ⟨u_L, hu_L⟩, ⟨ι₃.comp (ι₂.comp ι₁)⟩⟩

set_option maxHeartbeats 400000 in
/-- Embeds any algebraic number field `K` (`[Field K] [NumberField K]`) into a finite Galois
extension `L : IntermediateField ℚ ℂ` (`[NumberField L] [IsGalois ℚ L]`, `I ∈ L`) equipped with a
complete `RationalModelCmEndoData L A B` for any rational short integral model
`shortWeierstrassCurve A B` having `j = cert.j_num`. -/
theorem exists_galois_closure_and_rationalModelCmEndoData_of_cert
    (K : Type) [Field K] [NumberField K]
    (cert : OddVeluKernelCert)
    (A B : ℤ) [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hj : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).j = (cert.j_num : ℚ)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (_ : IsGalois ℚ L),
      I ∈ L ∧ Nonempty (K →ₐ[ℚ] L) ∧ Nonempty (RationalModelCmEndoData L A B) := by
  let E_Q := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let W_Q := shortWeierstrassCurve (cert.A₀ : ℚ) (cert.B₀ : ℚ)
  let _ : W_Q.IsElliptic := cert.hEll
  have hj_eq : E_Q.j = W_Q.j := hj.trans cert.hj.symm
  have hA₀_q_ne : (cert.A₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr cert.hA_ne
  have hB₀_q_ne : (cert.B₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr cert.hB_ne
  have hE_c₄ : E_Q.c₄ = -48 * (A : ℚ) := by
    dsimp [E_Q, shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
    ring
  have hE_Δ : E_Q.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    dsimp [E_Q, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hW_c₄ : W_Q.c₄ = -48 * (cert.A₀ : ℚ) := by
    dsimp [W_Q, shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
    ring
  have hW_Δ : W_Q.Δ = -16 * (4 * (cert.A₀ : ℚ) ^ 3 + 27 * (cert.B₀ : ℚ) ^ 2) := by
    dsimp [W_Q, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc4_rel : E_Q.c₄ ^ 3 * W_Q.Δ = W_Q.c₄ ^ 3 * E_Q.Δ := by
    rw [← j_mul_Δ_eq_c4_cubed_velu E_Q, ← j_mul_Δ_eq_c4_cubed_velu W_Q, hj_eq]; ring
  have hcross : (cert.A₀ : ℚ) ^ 3 * (B : ℚ) ^ 2 = (A : ℚ) ^ 3 * (cert.B₀ : ℚ) ^ 2 := by
    have h1 := hc4_rel
    rw [hE_c₄, hE_Δ, hW_c₄, hW_Δ] at h1
    linear_combination -h1 / 47775744
  have hA_q_ne : (A : ℚ) ≠ 0 := by
    intro h0
    have hlhs0 : E_Q.c₄ ^ 3 * W_Q.Δ = 0 := by rw [hE_c₄, h0]; ring
    rw [hlhs0, hW_c₄] at hc4_rel
    have hrhs_ne : (-48 * (cert.A₀ : ℚ)) ^ 3 * E_Q.Δ ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (by norm_num) hA₀_q_ne)) E_Q.isUnit_Δ.ne_zero
    exact hrhs_ne hc4_rel.symm
  have hB_q_ne : (B : ℚ) ≠ 0 := by
    intro h0
    have h0' : (A : ℚ) ^ 3 * (cert.B₀ : ℚ) ^ 2 = 0 := by rw [← hcross, h0]; ring
    exact mul_ne_zero (pow_ne_zero 3 hA_q_ne) (pow_ne_zero 2 hB₀_q_ne) h0'
  let d_tw : ℚ := ((B : ℚ) * (cert.A₀ : ℚ)) / ((cert.B₀ : ℚ) * (A : ℚ))
  have hd_tw_ne : d_tw ≠ 0 :=
    div_ne_zero (mul_ne_zero hB_q_ne hA₀_q_ne) (mul_ne_zero hB₀_q_ne hA_q_ne)
  have hd_tw_A : d_tw ^ 2 * (cert.A₀ : ℚ) = (A : ℚ) := by
    dsimp [d_tw]; field_simp [hA₀_q_ne, hB₀_q_ne, hA_q_ne, hB_q_ne]
    linear_combination hcross
  have hd_tw_B : d_tw ^ 3 * (cert.B₀ : ℚ) = (B : ℚ) := by
    have h1 : d_tw ^ 3 * (cert.B₀ : ℚ) = d_tw * (d_tw ^ 2 * (cert.A₀ : ℚ)) * (cert.B₀ : ℚ) /
        (cert.A₀ : ℚ) := by field_simp [hA₀_q_ne]
    rw [h1, hd_tw_A]; dsimp [d_tw]; field_simp [hA₀_q_ne, hB₀_q_ne, hA_q_ne]
  -- Adjoin `s_L` (`s_L² = cert.d_sq`) and `u_L` (`u_L² = d_tw`) over `K` inside a Galois closure `L`:
  obtain ⟨L, hL_nf, hL_gal, hI_L, ⟨s_L, hs_L_sq⟩, ⟨u_L, hu_L_sq⟩, ⟨ι_KL⟩⟩ :=
    exists_galois_closure_with_I_and_two_sq K cert.d_sq d_tw
  let _ : NumberField L := hL_nf
  let _ : IsGalois ℚ L := hL_gal
  have hu_L_ne : u_L ≠ 0 := by
    intro h0
    have h1 : (d_tw : L) = 0 := by rw [← hu_L_sq, h0, zero_pow two_ne_zero]
    exact hd_tw_ne (Rat.cast_eq_zero.mp h1)
  let s_qb : qbar := inclQbar L s_L
  let u_qb : qbar := inclQbar L u_L
  have hs_qb_sq : s_qb ^ 2 = (cert.d_sq : qbar) := by
    dsimp [s_qb]; rw [← map_pow, hs_L_sq, map_intCast]
  have hu_qb_sq : u_qb ^ 2 = (d_tw : qbar) := by
    dsimp [u_qb]; rw [← map_pow, hu_L_sq, map_ratCast]
  have hu_qb_ne : u_qb ≠ 0 := fun h0 ↦
    hu_L_ne ((inclQbar L).injective (h0.trans (map_zero _).symm))
  let uU_L : Lˣ := Units.mk0 u_L hu_L_ne
  let uU_qb : qbarˣ := Units.mk0 u_qb hu_qb_ne
  have hA_uL : (A : L) = (uU_L : L) ^ 4 * (cert.A₀ : L) := by
    have h4 : (uU_L : L) ^ 4 = (d_tw : L) ^ 2 := by
      change u_L ^ 4 = _; calc u_L ^ 4 = (u_L ^ 2) ^ 2 := by ring
        _ = (d_tw : L) ^ 2 := by rw [hu_L_sq]
    rw [h4]; exact_mod_cast hd_tw_A.symm
  have hB_uL : (B : L) = (uU_L : L) ^ 6 * (cert.B₀ : L) := by
    have h6 : (uU_L : L) ^ 6 = (d_tw : L) ^ 3 := by
      change u_L ^ 6 = _; calc u_L ^ 6 = (u_L ^ 2) ^ 3 := by ring
        _ = (d_tw : L) ^ 3 := by rw [hu_L_sq]
    rw [h6]; exact_mod_cast hd_tw_B.symm
  have hA_uqb : (A : qbar) = (uU_qb : qbar) ^ 4 * (cert.A₀ : qbar) := by
    have h4 : (uU_qb : qbar) ^ 4 = (d_tw : qbar) ^ 2 := by
      change u_qb ^ 4 = _; calc u_qb ^ 4 = (u_qb ^ 2) ^ 2 := by ring
        _ = (d_tw : qbar) ^ 2 := by rw [hu_qb_sq]
    rw [h4]; exact_mod_cast hd_tw_A.symm
  have hB_uqb : (B : qbar) = (uU_qb : qbar) ^ 6 * (cert.B₀ : qbar) := by
    have h6 : (uU_qb : qbar) ^ 6 = (d_tw : qbar) ^ 3 := by
      change u_qb ^ 6 = _; calc u_qb ^ 6 = (u_qb ^ 2) ^ 3 := by ring
        _ = (d_tw : qbar) ^ 3 := by rw [hu_qb_sq]
    rw [h6]; exact_mod_cast hd_tw_B.symm
  let hL_emb : Nonempty (L →+* ℂ) := ⟨algebraMap L ℂ⟩
  let hqb_emb : Nonempty (qbar →+* ℂ) := ⟨algebraMap qbar ℂ⟩
  let ψ_L := shortHomothetyEquiv uU_L hA_uL hB_uL
  let ψ_qb := shortHomothetyEquiv uU_qb hA_uqb hB_uqb
  let φ₀_L := certEndoHom cert hL_emb hs_L_sq
  let φ₀_qb := certEndoHom cert hqb_emb hs_qb_sq
  have h_bc_qbar : Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar =
      (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine := by
    ext <;> simp [Affine.baseChange, shortWeierstrassCurve]
  let eqv_qb := affineCurveEqPointEquiv h_bc_qbar
  let φ_L : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point →+
      (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point :=
    ψ_L.symm.toAddMonoidHom.comp (φ₀_L.comp ψ_L.toAddMonoidHom)
  let φ_qb_short : (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine.Point →+
      (shortWeierstrassCurve (A : qbar) (B : qbar)).toAffine.Point :=
    ψ_qb.symm.toAddMonoidHom.comp (φ₀_qb.comp ψ_qb.toAddMonoidHom)
  let φ_qb : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point →+
      (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point :=
    eqv_qb.symm.toAddMonoidHom.comp (φ_qb_short.comp eqv_qb.toAddMonoidHom)
  have hquad_L : ∀ P, φ_L (φ_L P) - cert.t_tr • φ_L P + (cert.q_norm : ℤ) • P = 0 := by
    intro P
    have h1 : φ_L (φ_L P) = ψ_L.symm (φ₀_L (φ₀_L (ψ_L P))) := by
      dsimp only [φ_L, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [ψ_L.apply_symm_apply]
    have h2 : φ_L P = ψ_L.symm (φ₀_L (ψ_L P)) := rfl
    have h3 : P = ψ_L.symm (ψ_L P) := (ψ_L.symm_apply_apply P).symm
    rw [h1, h2]
    conv_lhs => enter [2, 2]; rw [h3]
    rw [← map_zsmul ψ_L.symm, ← map_zsmul ψ_L.symm, ← map_sub ψ_L.symm, ← map_add ψ_L.symm,
      certEndoHom_quad cert hL_emb hs_L_sq (ψ_L P), map_zero]
  have hquad_qb_short : ∀ Q,
      φ_qb_short (φ_qb_short Q) - cert.t_tr • φ_qb_short Q + (cert.q_norm : ℤ) • Q = 0 := by
    intro Q
    have h1 : φ_qb_short (φ_qb_short Q) = ψ_qb.symm (φ₀_qb (φ₀_qb (ψ_qb Q))) := by
      dsimp only [φ_qb_short, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [ψ_qb.apply_symm_apply]
    have h2 : φ_qb_short Q = ψ_qb.symm (φ₀_qb (ψ_qb Q)) := rfl
    have h3 : Q = ψ_qb.symm (ψ_qb Q) := (ψ_qb.symm_apply_apply Q).symm
    rw [h1, h2]
    conv_lhs => enter [2, 2]; rw [h3]
    rw [← map_zsmul ψ_qb.symm, ← map_zsmul ψ_qb.symm, ← map_sub ψ_qb.symm, ← map_add ψ_qb.symm,
      certEndoHom_quad cert hqb_emb hs_qb_sq (ψ_qb Q), map_zero]
  have hquad_qb : ∀ Q, φ_qb (φ_qb Q) - cert.t_tr • φ_qb Q + (cert.q_norm : ℤ) • Q = 0 := by
    intro Q
    have h1 : φ_qb (φ_qb Q) = eqv_qb.symm (φ_qb_short (φ_qb_short (eqv_qb Q))) := by
      dsimp only [φ_qb, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [eqv_qb.apply_symm_apply]
    have h2 : φ_qb Q = eqv_qb.symm (φ_qb_short (eqv_qb Q)) := rfl
    have h3 : Q = eqv_qb.symm (eqv_qb Q) := (eqv_qb.symm_apply_apply Q).symm
    rw [h1, h2]
    conv_lhs => enter [2, 2]; rw [h3]
    rw [← map_zsmul eqv_qb.symm, ← map_zsmul eqv_qb.symm, ← map_sub eqv_qb.symm,
      ← map_add eqv_qb.symm, hquad_qb_short (eqv_qb Q), map_zero]
  have h_aff_some_ex : ∀ {F : Type} [Field F] [DecidableEq F] {W₁ W₂ : Affine F} (h : W₁ = W₂)
      {x y : F} (hns₁ : W₁.Nonsingular x y),
      ∃ hns₂ : W₂.Nonsingular x y,
        affineCurveEqPointEquiv h (Point.some x y hns₁) = Point.some x y hns₂ := by
    intro F _ _ W₁ W₂ h x y hns₁; subst h; exact ⟨hns₁, rfl⟩
  have h_aff_symm_some_ex : ∀ {F : Type} [Field F] [DecidableEq F] {W₁ W₂ : Affine F} (h : W₁ = W₂)
      {x y : F} (hns₂ : W₂.Nonsingular x y),
      ∃ hns₁ : W₁.Nonsingular x y,
        (affineCurveEqPointEquiv h).symm (Point.some x y hns₂) = Point.some x y hns₁ := by
    intro F _ _ W₁ W₂ h x y hns₂; subst h; exact ⟨hns₂, rfl⟩
  have heqv_toQbar : ∀ [NumberField L] (P : (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point),
      eqv_qb (toQbarPointNF L A B P) =
        mapShortPointRingHom A B (inclQbar L).toRingHom P := by
    intro _ P
    cases P with
    | zero =>
      change eqv_qb (toQbarPointNF L A B 0) = mapShortPointRingHom A B (inclQbar L).toRingHom 0
      rw [map_zero, map_zero, mapShortPointRingHom_zero]
    | some x y hns =>
      rw [mapShortPointRingHom_some]
      dsimp only [toQbarPointNF, eqv_qb, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      obtain ⟨hns_bcL, h1⟩ := h_aff_symm_some_ex
        (by ext <;> simp [Affine.baseChange, shortWeierstrassCurve] :
          Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine L =
            (shortWeierstrassCurve (A : L) (B : L)).toAffine) hns
      change affineCurveEqPointEquiv h_bc_qbar
          (Point.map (inclQbar L) ((affineCurveEqPointEquiv _).symm (Point.some x y hns))) = _
      rw [h1, Point.map_some]
      obtain ⟨_, h3⟩ := h_aff_some_ex h_bc_qbar _
      rw [h3, Point.some.injEq]
      exact ⟨rfl, rfl⟩
  have heqv_gal : ∀ (g : GK L)
      (Q : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point),
      eqv_qb (Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
        (g : GQ).toAlgHom Q) =
        mapShortPointRingHom A B (g : GQ).toAlgHom.toRingHom (eqv_qb Q) := by
    intro g Q
    cases Q with
    | zero =>
      change eqv_qb (Point.map (g : GQ).toAlgHom 0) =
        mapShortPointRingHom A B (g : GQ).toAlgHom.toRingHom (eqv_qb 0)
      rw [Point.map_zero, map_zero, mapShortPointRingHom_zero]
    | some x y hns =>
      rw [Point.map_some]
      dsimp only [eqv_qb]
      obtain ⟨_, h1⟩ := h_aff_some_ex h_bc_qbar hns
      obtain ⟨_, h2⟩ := h_aff_some_ex h_bc_qbar _
      rw [h1, mapShortPointRingHom_some, h2, Point.some.injEq]
      exact ⟨rfl, rfl⟩
  have hcert_apply : ∀ {F : Type} [Field F] [CharZero F] [DecidableEq F]
      (hemb : Nonempty (F →+* ℂ)) {s : F} (hs : s ^ 2 = (cert.d_sq : F))
      (Q : (shortWeierstrassCurve (cert.A₀ : F) (cert.B₀ : F)).toAffine.Point),
      certEndoHom cert hemb hs Q = certPointFun cert hemb hs Q := by
    intro F _ _ _ hemb s hs Q; rfl
  have htoQbar : ∀ [NumberField L] (P),
      toQbarPointNF L A B (φ_L P) = φ_qb (toQbarPointNF L A B P) := by
    intro _ P
    apply eqv_qb.injective
    rw [heqv_toQbar]
    dsimp only [φ_qb, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [eqv_qb.apply_symm_apply, heqv_toQbar]
    dsimp only [φ_L, φ_qb_short, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      ψ_L, ψ_qb, φ₀_L, φ₀_qb]
    rw [hcert_apply, hcert_apply,
      mapShortPointRingHom_shortHomothetyEquiv_symm cert.A₀ cert.B₀ A B
        (inclQbar L).toRingHom uU_L uU_qb rfl hA_uL hB_uL hA_uqb hB_uqb,
      mapShortPointRingHom_certPointFun cert hL_emb hqb_emb (inclQbar L).toRingHom
        hs_L_sq hs_qb_sq rfl,
      mapShortPointRingHom_shortHomothetyEquiv cert.A₀ cert.B₀ A B
        (inclQbar L).toRingHom uU_L uU_qb rfl hA_uL hB_uL hA_uqb hB_uqb]
  have hgal_qb : ∀ (g : GK L) (Q),
      Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine) (g : GQ).toAlgHom
          (φ_qb Q) =
        φ_qb
          (Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine) (g : GQ).toAlgHom
            Q) := by
    intro g Q
    have hfix_s : (g : GQ).toAlgHom.toRingHom s_qb = s_qb := apply_inclQbar L g s_L
    have hfix_u : (g : GQ).toAlgHom.toRingHom (uU_qb : qbar) = (uU_qb : qbar) :=
      apply_inclQbar L g u_L
    apply eqv_qb.injective
    rw [heqv_gal]
    dsimp only [φ_qb, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [eqv_qb.apply_symm_apply, eqv_qb.apply_symm_apply, heqv_gal]
    dsimp only [φ_qb_short, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, ψ_qb, φ₀_qb]
    rw [hcert_apply, hcert_apply,
      mapShortPointRingHom_shortHomothetyEquiv_symm cert.A₀ cert.B₀ A B
        (g : GQ).toAlgHom.toRingHom uU_qb uU_qb hfix_u hA_uqb hB_uqb hA_uqb hB_uqb,
      mapShortPointRingHom_certPointFun cert hqb_emb hqb_emb (g : GQ).toAlgHom.toRingHom
        hs_qb_sq hs_qb_sq hfix_s,
      mapShortPointRingHom_shortHomothetyEquiv cert.A₀ cert.B₀ A B
        (g : GQ).toAlgHom.toRingHom uU_qb uU_qb hfix_u hA_uqb hB_uqb hA_uqb hB_uqb]
  refine ⟨L, hL_nf, hL_gal, hI_L, ⟨ι_KL⟩, ⟨{
    t_tr := cert.t_tr
    q_norm := cert.q_norm
    hq_pos := cert.hq_prime.pos
    hΔ_neg := cert.hΔ_neg
    φ_L := φ_L
    φ_qb := φ_qb
    hquad_L := hquad_L
    hquad_qb := hquad_qb
    htoQbar := htoQbar
    hgal_qb := hgal_qb
  }⟩⟩

end QuadraticTwistTransport

end TruthMines.Results.AllRationalCmBsdRegulator
