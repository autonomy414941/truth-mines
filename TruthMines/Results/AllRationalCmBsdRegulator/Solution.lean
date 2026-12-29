/- SPDX-License-Identifier: MIT -/
module

import TruthMines.Core.LinearAlgebra.Matrix.QuadraticCentralizer
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ShortRationalDenominators
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.AdicTorsionCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.FiniteLevelLifting
public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisTorsionCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ComplexUniformization
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.RealUniformization
public import TruthMines.Results.AllRationalCmBsdRegulator.Statement
import TruthMines.Results.AllRationalCmBsdRegulator.VeluAnalyticIdentification
import TruthMines.Results.AllRationalCmBsdRegulator.CmOrbitBasisAndBashmakovSah
import TruthMines.Results.CmNumberFieldBsdRegulator.Main
import TruthMines.Results.CmNumberFieldBsdRegulator.Solution
import TruthMines.Results.UniversalBsdRegulatorAndPeriods.RealGaugeComparison
import TruthMines.Core.NumberTheory.Transcendence.Drive.Closure

/-!
# Solution: Multi-Place BSD Regulator Independence and Canonical-Height Transcendence Across All 13 Rational CM `j`-Invariants

Proves `Claim.rationalCmPeriodPiRegulatorAlgebraicIndependence` and
`Claim.rationalCmCanonicalHeightAndRegulatorTranscendence` across all 13 Baker–Heegner–Stark
rational CM `j`-invariants over arbitrary algebraic number fields `K`:

* Dispatches the extra-automorphism locus `j ∈ {0, 1728}` directly to
  `TruthMines.Results.CmNumberFieldBsdRegulator`.
* For each of the 11 `Aut = {±1}` integral rational CM invariants (`nonAutRationalCmJFinset`,
  spanning the 7 additional imaginary quadratic CM fields `Δ ∈ {-7, -8, -11, -19, -43, -67, -163}`
  together with the 3 non-fundamental orders `Δ ∈ {-12, -16, -27}`), transports the certified
  odd-prime-degree Kohel–Vélu CM endomorphism from `VeluCmEndomorphism` directly onto any rational
  short integral model via quadratic-twist conjugation over a Galois extension `L ⊇ K`, applies
  general-norm `(t_tr, q_norm)` orbit-basis extraction and inert-prime Cartan Bashmakov–Sah
  isolation from `CmOrbitBasisAndBashmakovSah`, and executes positive-definite Hermitian
  outer-product polarization on the combined 1-motive period matrix.
-/

noncomputable section

open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

namespace TruthMines.Results.AllRationalCmBsdRegulator

open Complex Matrix MvPolynomial WeierstrassCurve WeierstrassCurve.Affine NumberField
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.Curves
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Results.MultiplicativeBsdRegulator
open TruthMines.Results.UniversalBsdRegulatorAndPeriods
open TruthMines.Results.NumberFieldBsdRegulatorAndPeriods
open TruthMines.Results.CmNumberFieldBsdRegulator
open scoped Matrix BigOperators Polynomial

private theorem mapShortPointRingHom_id_gen
    {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (A B : ℤ) (P : (shortWeierstrassCurve (A : F) (B : F)).toAffine.Point) :
    mapShortPointRingHom A B (RingHom.id F) P = P := by
  cases P with
  | zero => exact mapShortPointRingHom_zero A B _
  | @some x y hns => exact mapShortPointRingHom_some A B (RingHom.id F) x y hns

private theorem mapShortPointRingHom_comp_gen
    {F₁ F₂ F₃ : Type*} [Field F₁] [CharZero F₁] [DecidableEq F₁]
    [Field F₂] [CharZero F₂] [DecidableEq F₂] [Field F₃] [CharZero F₃] [DecidableEq F₃]
    (A B : ℤ) (f : F₁ →+* F₂) (g : F₂ →+* F₃)
    (P : (shortWeierstrassCurve (A : F₁) (B : F₁)).toAffine.Point) :
    mapShortPointRingHom A B (g.comp f) P =
      mapShortPointRingHom A B g (mapShortPointRingHom A B f P) := by
  cases P with
  | zero =>
    exact (map_zero (mapShortPointRingHom A B (g.comp f))).trans
      ((congrArg (mapShortPointRingHom A B g) (map_zero (mapShortPointRingHom A B f))).trans
        (map_zero (mapShortPointRingHom A B g))).symm
  | @some x y hns =>
    rw [mapShortPointRingHom_some, mapShortPointRingHom_some, mapShortPointRingHom_some]
    rfl

set_option maxHeartbeats 1600000 in
private theorem algebraicIndependent_gen_cm_shortIntegral_periods_and_regulator
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    (hI_L : I ∈ L)
    (A B : ℤ) [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (C_cm : RationalModelCmEndoData L A B)
    {r : ℕ} (hr : 0 < r)
    {P₀ : Fin r → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point}
    (hP₀ : LinearIndependent ℤ P₀) :
    AlgebraicIndependent ℚ
      ![realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)),
        Real.pi,
        numberFieldBsdRegulator (shortWeierstrassCurve (A : L) (B : L)) P₀] := by
  classical
  have _ : Drive.Closure := Drive.assemblyStepClosure
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let E_L := shortWeierstrassCurve (A : L) (B : L)
  have hEL_eq : E.baseChange L = E_L := by ext <;> simp [E, E_L, shortWeierstrassCurve]
  let _ : E_L.IsElliptic := hEL_eq ▸ inferInstanceAs (E.baseChange L).IsElliptic
  let σ₀_emb : L →+* ℂ := algebraMap L ℂ
  have hgalAut_id : (galAutOfEmb L σ₀_emb).toRingHom = RingHom.id L := by
    refine RingHom.ext fun x ↦ ?_
    exact (algebraMap L ℂ).injective (algebraMap_galAutOfEmb L σ₀_emb x)
  have hAI_2 : AlgebraicIndependent ℚ ![realPeriod E, Real.pi] :=
    algebraicIndependent_realPeriod_pi E
  have hΔ_ne0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have hq0 : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 : ℚ) = 0 := by exact_mod_cast h0
    apply hEll.1.ne_zero
    dsimp [E, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination -16 * hq0
  obtain ⟨τ, q_r, ω₁, hq0_abs, hq1, hω₁, hq_eq, hA_qr, hB_qr⟩ :=
    exists_real_tate_uniformization_params_all A B hΔ_ne0
  have hq0 : q_r ≠ 0 := abs_pos.mp hq0_abs
  have hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ) := by
    unfold scaleLam; rw [hq_eq]; exact hA_qr
  have hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ) := by
    unfold scaleLam; rw [hq_eq]; exact hB_qr
  obtain ⟨b_τ, hb_τ, _⟩ := exists_two_mul_re_eq_int_of_cexp_eq_ofReal hq0 hq_eq
  let c_real : ℚ := if 4 * A ^ 3 + 27 * B ^ 2 < 0 then 2 else 1
  have hreal_per_c : realPeriod E = (c_real : ℝ) * ω₁ := by
    rw [realPeriod_shortIntegral_eq_mul_omega1 A B hq0_abs hq1 hω₁ hq_eq hA_qr hB_qr]
    dsimp [c_real]; split_ifs <;> norm_num
  obtain ⟨M_clear, hM_ge1, hQ_indep, hQ_bad, R_CM, hR_pos, B_pts, cCoeff, dCoeff,
      hB_double, hc00_ne0, hd00_eq0, hQ_decomp⟩ :=
    exists_gen_cm_galois_orbit_free_basis_and_bad_clearing L C_cm hr hP₀
  let Q : Fin r → E_L.toAffine.Point := fun i ↦ M_clear • P₀ i
  have hB_inf : ∀ a : Fin R_CM, ¬ IsOfFinAddOrder (B_pts a) := by
    intro a hfin
    obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    let g_a : Fin R_CM ⊕ Fin R_CM → ℤ := Pi.single (.inl a) (k : ℤ)
    have hsum : ∑ s : Fin R_CM ⊕ Fin R_CM, g_a s • (Sum.elim B_pts (C_cm.φ_L ∘ B_pts)) s = 0 := by
      rw [Finset.sum_eq_single (.inl a)
        (fun s _ hsa ↦ by simp [g_a, Pi.single_eq_of_ne hsa])
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simpa [g_a, Function.comp_apply, natCast_zsmul] using hk0
    have ha0 := Fintype.linearIndependent_iff.mp hB_double g_a hsum (.inl a)
    simp [g_a] at ha0; omega
  have hB_ne0 : ∀ a : Fin R_CM, B_pts a ≠ 0 := fun a h0 ↦
    hB_inf a (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, by simpa using h0⟩)
  choose z_basis _ hz_basis_param using fun a : Fin R_CM ↦
    exists_conjugate_symmetric_uniformizers L hI_L hq0 hq1 hq_eq hω₁ hA_τ hB_τ (hB_ne0 a)
  choose D_basis _ using fun a : Fin R_CM ↦
    exists_analyticPointDataNF L hω₁ τ hA_τ hB_τ (hB_inf a) (hz_basis_param a σ₀_emb)
  let a₀ : Fin R_CM := ⟨0, hR_pos⟩
  let D₀ := D_basis a₀
  obtain ⟨EF₀, -⟩ : ∃ EF : EllipticPeriodFrameNF D₀, True :=
    ⟨D₀.exists_periodFrame.some, trivial⟩
  obtain ⟨ℓ, hℓ_fact, hℓ_ne, hℓ7, Ψ_an, J_mat, hΨ_hom0, hJ_spec, hJ_tr_det,
      g₁, g₀, σ₁, τ₁, τ₀, γ_heis, hτ₁, hτ₀, hγ, hfix, hfix_ne0, hshift0⟩ :=
    exists_gen_cm_bashmakov_sah_heisenberg_elements_nf L C_cm hω₁ τ hA_τ hB_τ
      hR_pos hB_double D_basis
  have _ : Fact ℓ.Prime := hℓ_fact
  have _ : NeZero ℓ := hℓ_ne
  let p_ℓ : Nat.Primes := ⟨ℓ, hℓ_fact.out⟩
  let e_ℓ := stdEmbInt ℓ
  let V₀ : Drive.Vertex L (Word EF₀.α 1) := EF₀.frame.vertex 1
  have hV₀_ready : V₀.Ready False := EF₀.ready_qual hI_L
  have hV₀_cont : Continuous V₀.gal := EF₀.continuous_gal
  have hIsq : (I : ℂ) * I = -1 := by rw [← sq, Complex.I_sq]
  have hD₀_00 : D₀.periodMat 0 0 = (ω₁ : ℂ) := D₀.hγ₁_inv
  have hD₀_01 : D₀.periodMat 0 1 = (ω₁ : ℂ) * (τ : ℂ) := D₀.hγ₂_inv
  have hD₀_22 : D₀.periodMat 2 2 = 2 * (Real.pi : ℂ) * I := by
    simpa using periodMatNF_col_two D₀ 2
  let PairIdx := {ij : Fin r × Fin r // ij.1 < ij.2}
  let Idx := Fin r ⊕ PairIdx
  let ptOf : Idx → E_L.toAffine.Point
    | .inl i => Q i
    | .inr ij => Q ij.1.1 + Q ij.1.2
  let c_s : Idx → (L →+* ℂ) → Fin R_CM → ℤ
    | .inl i, σ, a => cCoeff σ i a
    | .inr ij, σ, a => cCoeff σ ij.1.1 a + cCoeff σ ij.1.2 a
  let d_s : Idx → (L →+* ℂ) → Fin R_CM → ℤ
    | .inl i, σ, a => dCoeff σ i a
    | .inr ij, σ, a => dCoeff σ ij.1.1 a + dCoeff σ ij.1.2 a
  have hpt_decomp : ∀ (s : Idx) (σ : L →+* ℂ),
      mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (ptOf s) =
        ∑ a : Fin R_CM, (c_s s σ a • B_pts a + d_s s σ a • C_cm.φ_L (B_pts a)) := by
    rintro (i | ij) σ
    · exact hQ_decomp σ i
    · have h1 := hQ_decomp σ ij.1.1
      have h2 := hQ_decomp σ ij.1.2
      change mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q ij.1.1 + Q ij.1.2) = _
      rw [map_add, h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [c_s, d_s]; rw [add_zsmul, add_zsmul]; abel
  have hpt_inf : ∀ s : Idx, ¬ IsOfFinAddOrder (ptOf s) := by
    rintro (i | ij) hfin
    · obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
      let c_i : Fin r → ℤ := Pi.single i (k : ℤ)
      have hsum : ∑ j : Fin r, c_i j • Q j = 0 := by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [c_i, Pi.single_eq_of_ne hji])
          (fun hnot ↦ (hnot (Finset.mem_univ i)).elim)]
        simpa [c_i, natCast_zsmul] using hk0
      have hi0 := Fintype.linearIndependent_iff.mp hQ_indep c_i hsum i
      simp [c_i] at hi0; omega
    · obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
      dsimp [ptOf] at hk0
      rw [nsmul_add] at hk0
      let c₁ : Fin r → ℤ := Pi.single ij.1.1 (k : ℤ)
      let c₂ : Fin r → ℤ := Pi.single ij.1.2 (k : ℤ)
      let c_vec : Fin r → ℤ := c₁ + c₂
      have hsum : ∑ j : Fin r, c_vec j • Q j = 0 := by
        have hsplit : (∑ j : Fin r, c_vec j • Q j) =
            (∑ j : Fin r, c₁ j • Q j) + (∑ j : Fin r, c₂ j • Q j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ add_smul _ _ _
        rw [hsplit,
          Finset.sum_eq_single ij.1.1 (fun j _ hji ↦ by simp [c₁, Pi.single_eq_of_ne hji])
            (fun hnot ↦ (hnot (Finset.mem_univ _)).elim),
          Finset.sum_eq_single ij.1.2 (fun j _ hji ↦ by simp [c₂, Pi.single_eq_of_ne hji])
            (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
        simpa [c₁, c₂, natCast_zsmul] using hk0
      have hi0 := Fintype.linearIndependent_iff.mp hQ_indep c_vec hsum ij.1.1
      have hne : ij.1.1 ≠ ij.1.2 := ij.2.ne
      dsimp [c_vec, c₁, c₂] at hi0
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero] at hi0
      omega
  have hpt_ne0 : ∀ s : Idx, ptOf s ≠ 0 := fun s h0 ↦
    hpt_inf s (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, by simpa using h0⟩)
  have hpt_bad : ∀ (s : Idx) (v : FinitePlace L),
      v ((2 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : L) < 1 →
      ptOf s ∈ finitePlaceFormalDiskSubgroup A B v := by
    intro s v hv
    have h1 : ∀ i : Fin r, Q i ∈ finitePlaceFormalDiskSubgroup A B v := by
      intro i
      have h := hQ_bad σ₀_emb i v hv
      rwa [hgalAut_id, mapShortPointRingHom_id_gen] at h
    cases s with
    | inl i => exact h1 i
    | inr ij => exact (finitePlaceFormalDiskSubgroup A B v).add_mem (h1 ij.1.1) (h1 ij.1.2)
  choose z_s hz_s_conj hz_s_param using fun s : Idx ↦
    exists_conjugate_symmetric_uniformizers L hI_L hq0 hq1 hq_eq hω₁ hA_τ hB_τ (hpt_ne0 s)
  have hpt_gal_inf : ∀ (s : Idx) (σ : L →+* ℂ),
      ¬ IsOfFinAddOrder (mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (ptOf s)) := by
    intro s σ hfin
    obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    rw [← map_nsmul] at hk0
    have h0 := mapShortPointRingHom_injective A B (galAutOfEmb L σ).toRingHom
      (hk0.trans (mapShortPointRingHom_zero A B _).symm)
    exact hpt_inf s (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk_pos, h0⟩)
  have hz_s_gal_param : ∀ (s : Idx) (σ : L →+* ℂ),
      ellipticParamPoint hω₁ τ hA_τ hB_τ (z_s s σ) =
        mapShortPointRingHom A B (algebraMap L ℂ)
          (mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (ptOf s)) := by
    intro s σ
    rw [hz_s_param s σ]
    conv_lhs => rw [← ringHom_comp_galAutOfEmb L σ]
    exact mapShortPointRingHom_comp_gen A B (galAutOfEmb L σ).toRingHom (algebraMap L ℂ) (ptOf s)
  choose D_s hD_s_z using fun (s : Idx) (σ : L →+* ℂ) ↦
    exists_analyticPointDataNF L hω₁ τ hA_τ hB_τ (hpt_gal_inf s σ) (hz_s_gal_param s σ)
  obtain ⟨EF_s, -⟩ : ∃ EF : ∀ (s : Idx) (σ : L →+* ℂ), EllipticPeriodFrameNF (D_s s σ), True :=
    ⟨fun s σ ↦ (D_s s σ).exists_periodFrame.some, trivial⟩
  have hheight_id := fun s : Idx ↦
    numberField_cleared_period_height_identity L hq1 hq_eq hb_τ hω₁ hA_τ hB_τ
      (hpt_inf s) (hpt_bad s) (z_s s) (hz_s_conj s) (hz_s_param s) (D_s s) (hD_s_z s)
  choose r_S_fn k_S_fn hr_S_pos hheight_s_eq using fun s : Idx ↦ (hheight_id s).2.2
  choose V_gm hV_gm_ready hV_gm_cont hV_gm_log _ _ hV_gm_comm using fun s : Idx ↦
    exists_gm_log_vertex_nf L hI_L (r_S_fn s) (hr_S_pos s)
  have hΨ_hom_s : ∀ (s : Idx) (σ : L →+* ℂ) (n : ℕ),
      (Ψ_an n).toAddMonoidHom = (D_s s σ).torsionHom (ellLvl ℓ n) :=
    fun s σ n ↦ (hΨ_hom0 n).trans (D₀.torsionHom_eq (D_s s σ) (ellLvl ℓ n))
  have hkum_cm_mod : ∀ (τ_g : GK L),
      (∀ n : ℕ, galoisTorsionRep (Ψ_an n) (τ_g : GQ) = 1) →
      (∀ (n : ℕ) (a : Fin R_CM), a.1 ≠ 0 →
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D_basis a).divPt (ellLvl ℓ n)) =
          (D_basis a).divPt (ellLvl ℓ n)) →
      ∀ (s : Idx) (σ : L →+* ℂ) (n : ℕ),
        let K_n : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ n)) :=
          (c_s s σ a₀ : ZMod (ellLvl ℓ n)) • 1 + (d_s s σ a₀ : ZMod (ellLvl ℓ n)) • J_mat n
        let w_g : Fin 2 → ZMod (ellLvl ℓ n) :=
          ![toZModEllLvl ℓ n (EF₀.GHom hI_L ℓ τ_g 0 3),
            toZModEllLvl ℓ n (EF₀.GHom hI_L ℓ τ_g 1 3)]
        toZModEllLvl ℓ n ((EF_s s σ).GHom hI_L ℓ τ_g 0 3) = K_n.mulVec w_g 0 ∧
        toZModEllLvl ℓ n ((EF_s s σ).GHom hI_L ℓ τ_g 1 3) = K_n.mulVec w_g 1 := by
    intro τ_g hfix_g hfix_ne s σ n
    let M_n := ellLvl ℓ n
    have _ : NeZero M_n := ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩
    have hfix_tors : ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) M_n,
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom T = T := by
      intro T hT
      obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
      rw [← hv1]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an n) (τ_g : GQ) v v).mp
      rw [hfix_g n, Units.val_one, Matrix.one_mulVec]
    let T_0 := Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n) - D₀.divPt M_n
    have hT0_mem : T_0 ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) M_n := by
      change M_n • T_0 = 0
      have h1 : M_n • Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n) =
          M_n • D₀.divPt M_n := by
        rw [← map_nsmul, D₀.nsmul_divPt (m := M_n), point_map_toQbarPointNF L A B τ_g (B_pts a₀)]
      have hsp : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n) =
          T_0 + D₀.divPt M_n := by dsimp [T_0]; abel
      have h2 := congrArg (fun X ↦ M_n • X) hsp
      rw [nsmul_add, h1] at h2
      exact add_right_cancel (h2.symm.trans (zero_add _).symm)
    let u_0 : Fin 2 → ZMod M_n := (Ψ_an n).symm ⟨T_0, hT0_mem⟩
    have hu0_shift : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n) =
        D₀.divPt M_n + (Ψ_an n u_0).1 := by
      have hΨ : (Ψ_an n u_0).1 = T_0 :=
        congrArg Subtype.val ((Ψ_an n).apply_symm_apply ⟨T_0, hT0_mem⟩)
      rw [hΨ]; dsimp [T_0]; abel
    have h0_kum := (EF₀.GHom_eq_heisenberg4_of_fix_torsion hI_L ℓ Ψ_an hΨ_hom0 τ_g hfix_g).2
      n u_0 hu0_shift
    let T_lin := (D_s s σ).divPt M_n -
      ∑ a : Fin R_CM,
        (c_s s σ a • (D_basis a).divPt M_n + d_s s σ a • C_cm.φ_qb ((D_basis a).divPt M_n))
    have hT_lin_mem : T_lin ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) M_n := by
      change M_n • T_lin = 0
      have h1 : M_n • (D_s s σ).divPt M_n =
          M_n • ∑ a : Fin R_CM,
            (c_s s σ a • (D_basis a).divPt M_n + d_s s σ a • C_cm.φ_qb ((D_basis a).divPt M_n)) := by
        rw [(D_s s σ).nsmul_divPt (m := M_n), hpt_decomp s σ, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_add, nsmul_add, map_zsmul, map_zsmul,
          ← (D_basis a).nsmul_divPt (m := M_n), smul_comm M_n (c_s s σ a),
          C_cm.htoQbar (B_pts a),
          ← (D_basis a).nsmul_divPt (m := M_n), map_nsmul C_cm.φ_qb, smul_comm M_n (d_s s σ a)]
      have hsp : (D_s s σ).divPt M_n = T_lin +
          ∑ a : Fin R_CM,
            (c_s s σ a • (D_basis a).divPt M_n + d_s s σ a • C_cm.φ_qb ((D_basis a).divPt M_n)) := by
        dsimp [T_lin]; abel
      have h2 := congrArg (fun X ↦ M_n • X) hsp
      rw [nsmul_add, h1] at h2
      exact add_right_cancel (h2.symm.trans (zero_add _).symm)
    have hT_lin_fix : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom T_lin = T_lin :=
      hfix_tors T_lin hT_lin_mem
    let K_n : Matrix (Fin 2) (Fin 2) (ZMod M_n) :=
      (c_s s σ a₀ : ZMod M_n) • 1 + (d_s s σ a₀ : ZMod M_n) • J_mat n
    have hKn_pt :
        (Ψ_an n (K_n.mulVec u_0)).1 =
          c_s s σ a₀ • (Ψ_an n u_0).1 + d_s s σ a₀ • C_cm.φ_qb (Ψ_an n u_0).1 := by
      have hvec : K_n.mulVec u_0 = c_s s σ a₀ • u_0 + d_s s σ a₀ • (J_mat n).mulVec u_0 := by
        ext b
        fin_cases b <;>
          simp [K_n, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul,
            zsmul_eq_mul] <;>
          ring
      rw [hvec, map_add, AddSubgroup.coe_add, map_zsmul, AddSubgroup.coe_zsmul,
        map_zsmul, AddSubgroup.coe_zsmul, hJ_spec n u_0]
    have hsum_shift :
        Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
            (∑ a : Fin R_CM,
              (c_s s σ a • (D_basis a).divPt M_n +
                d_s s σ a • C_cm.φ_qb ((D_basis a).divPt M_n))) =
          (∑ a : Fin R_CM,
            (c_s s σ a • (D_basis a).divPt M_n +
              d_s s σ a • C_cm.φ_qb ((D_basis a).divPt M_n))) +
            (Ψ_an n (K_n.mulVec u_0)).1 := by
      rw [map_sum, hKn_pt]
      have hterm : ∀ a : Fin R_CM,
          Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
              (c_s s σ a • (D_basis a).divPt M_n +
                d_s s σ a • C_cm.φ_qb ((D_basis a).divPt M_n)) =
            (c_s s σ a • (D_basis a).divPt M_n +
              d_s s σ a • C_cm.φ_qb ((D_basis a).divPt M_n)) +
              if a = a₀ then
                c_s s σ a₀ • (Ψ_an n u_0).1 + d_s s σ a₀ • C_cm.φ_qb (Ψ_an n u_0).1
              else 0 := by
        intro a
        rw [map_add, map_zsmul, map_zsmul, C_cm.hgal_qb τ_g]
        by_cases ha : a = a₀
        · subst ha
          change c_s s σ a₀ • Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n) +
            d_s s σ a₀ • C_cm.φ_qb
              (Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n)) = _
          rw [hu0_shift, map_add C_cm.φ_qb, smul_add, smul_add, ite_eq_left rfl]
          abel
        · have ha_val : a.1 ≠ 0 := fun h0 ↦ ha (Fin.ext h0)
          rw [hfix_ne n a ha_val, ite_eq_right ha, add_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a₀]
      simp
    have hs_decomp : (D_s s σ).divPt M_n =
        (∑ a : Fin R_CM,
          (c_s s σ a • (D_basis a).divPt M_n +
            d_s s σ a • C_cm.φ_qb ((D_basis a).divPt M_n))) + T_lin := by
      dsimp [T_lin]; abel
    have hs_shift : Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom ((D_s s σ).divPt M_n) =
        (D_s s σ).divPt M_n + (Ψ_an n (K_n.mulVec u_0)).1 := by
      conv_lhs => rw [hs_decomp]
      rw [map_add, hsum_shift, hT_lin_fix, hs_decomp]
      abel
    have hs_kum := ((EF_s s σ).GHom_eq_heisenberg4_of_fix_torsion
      hI_L ℓ Ψ_an (hΨ_hom_s s σ) τ_g hfix_g).2 n (K_n.mulVec u_0) hs_shift
    have hw_eq : (![toZModEllLvl ℓ n (EF₀.GHom hI_L ℓ τ_g 0 3),
        toZModEllLvl ℓ n (EF₀.GHom hI_L ℓ τ_g 1 3)] : Fin 2 → ZMod M_n) = u_0 := by
      ext b; fin_cases b
      · exact h0_kum.1
      · exact h0_kum.2
    dsimp only; rw [hw_eq]; exact hs_kum
  let Δ_base : ℤ_[ℓ] :=
    EF₀.GHom hI_L ℓ τ₁ 0 3 * EF₀.GHom hI_L ℓ τ₀ 1 3 -
      EF₀.GHom hI_L ℓ τ₁ 1 3 * EF₀.GHom hI_L ℓ τ₀ 0 3
  have hΔ_base_ne0 : Δ_base ≠ 0 := by
    have h1 := (EF₀.GHom_eq_heisenberg4_of_fix_torsion
      hI_L ℓ Ψ_an hΨ_hom0 τ₁ (fun n ↦ (hfix n).1)).2 0 ![(2 : ZMod ℓ), 0] hshift0.1
    have h0 := (EF₀.GHom_eq_heisenberg4_of_fix_torsion
      hI_L ℓ Ψ_an hΨ_hom0 τ₀ (fun n ↦ (hfix n).2)).2 0 ![0, (2 : ZMod ℓ)] hshift0.2
    have hmod4 : toZModEllLvl ℓ 0 Δ_base = (4 : ZMod ℓ) := by
      dsimp -zeta only [Δ_base]
      rw [map_sub, map_mul, map_mul, h1.1, h1.2, h0.1, h0.2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    have h4_ne0 : (4 : ZMod ℓ) ≠ 0 := by
      intro hz
      have hnat : ((4 : ℕ) : ZMod ℓ) = 0 := by simpa using hz
      have hdvd : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 ℓ).mp hnat
      have hle : ℓ ≤ 4 := Nat.le_of_dvd (by omega) hdvd
      omega
    intro hzero; rw [hzero, map_zero] at hmod4; exact h4_ne0 hmod4.symm
  let cmNorm (u v : ℤ) : ℤ :=
    (⟨u, v⟩ : QuadraticAlgebra ℤ (-(C_cm.q_norm : ℤ)) C_cm.t_tr).norm
  have hcmNorm (u v : ℤ) :
      cmNorm u v = u ^ 2 + C_cm.t_tr * u * v + (C_cm.q_norm : ℤ) * v ^ 2 := by
    change (⟨u, v⟩ : QuadraticAlgebra ℤ (-(C_cm.q_norm : ℤ)) C_cm.t_tr).norm = _
    rw [QuadraticAlgebra.norm_def]
    ring
  let Δ_heis (s : Idx) (σ : L →+* ℂ) : ℤ_[ℓ] :=
    (EF_s s σ).GHom hI_L ℓ τ₁ 0 3 * (EF_s s σ).GHom hI_L ℓ τ₀ 1 3 -
      (EF_s s σ).GHom hI_L ℓ τ₁ 1 3 * (EF_s s σ).GHom hI_L ℓ τ₀ 0 3
  have hΔ_heis_eq : ∀ (s : Idx) (σ : L →+* ℂ),
      Δ_heis s σ = (cmNorm (c_s s σ a₀) (d_s s σ a₀) : ℤ_[ℓ]) * Δ_base := by
    intro s σ
    refine padicInt_ext_of_toZModEllLvl fun n ↦ ?_
    obtain ⟨hu1, hv1⟩ :=
      hkum_cm_mod τ₁ (fun m ↦ (hfix m).1) (fun m a ha ↦ (hfix_ne0 m a ha).1) s σ n
    obtain ⟨hu0, hv0⟩ :=
      hkum_cm_mod τ₀ (fun m ↦ (hfix m).2) (fun m a ha ↦ (hfix_ne0 m a ha).2) s σ n
    dsimp -zeta only [Δ_heis, Δ_base]
    rw [hcmNorm]
    rw [map_sub, map_mul, map_mul, hu1, hv1, hu0, hv0,
      TruthMines.Core.LinearAlgebra.QuadraticCentralizer.det_mulVec_pair,
      TruthMines.Core.LinearAlgebra.QuadraticCentralizer.det_smul_one_add_smul_of_trace_det
        (hJ_tr_det n).1 (hJ_tr_det n).2,
      map_mul, map_sub, map_mul, map_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_intCast]
    push_cast; rfl
  let Comp := Unit ⊕ (Idx × (L →+* ℂ)) ⊕ Idx
  let δ : Comp → Type
    | .inl () => Word EF₀.α 1
    | .inr (.inl p) => Word (EF_s p.1 p.2).α 1
    | .inr (.inr _) => Word Unit 1
  let _ : ∀ k : Comp, Fintype (δ k) := fun k ↦ by
    rcases k with ⟨⟩ | (p | s) <;> dsimp [δ] <;> infer_instance
  let _ : ∀ k : Comp, DecidableEq (δ k) := fun k ↦ by
    rcases k with ⟨⟩ | (p | s) <;> dsimp [δ] <;> infer_instance
  let V_comp : ∀ k : Comp, Drive.Vertex L (δ k)
    | .inl () => V₀
    | .inr (.inl p) => (EF_s p.1 p.2).frame.vertex 1
    | .inr (.inr s) => V_gm s
  let ι_tot := Σ k : Comp, δ k
  obtain ⟨V_tot, hV_tot_def⟩ : ∃ V : Drive.Vertex L ι_tot, V = Drive.Vertex.sigma V_comp :=
    ⟨_, rfl⟩
  have hV_tot_ready : V_tot.Ready False := by
    rw [hV_tot_def]
    exact Drive.Vertex.Ready.sigma fun k ↦ by
      rcases k with ⟨⟩ | (p | s)
      · exact hV₀_ready
      · exact (EF_s p.1 p.2).ready_qual hI_L
      · exact hV_gm_ready s
  have hV_tot_cont : Continuous V_tot.gal := by
    rw [hV_tot_def]
    exact Drive.Vertex.continuous_gal_sigma fun k ↦ by
      rcases k with ⟨⟩ | (p | s)
      · exact hV₀_cont
      · exact (EF_s p.1 p.2).continuous_gal
      · exact hV_gm_cont s
  let φ_ℓ : ZHat →+* ℂ := e_ℓ.comp (ZHat.proj p_ℓ)
  let evalP : ι_tot × ι_tot → ℂ := fun ij ↦ V_tot.P.val ij.1 ij.2
  let evalGal (m : ℕ) : ι_tot × ι_tot → ℂ := fun ij ↦
    (V_tot.P * GeneralLinearGroup.map φ_ℓ (V_tot.gal (γ_heis ^ m))).val ij.1 ij.2
  let liftComp (k : Comp) (f : MvPolynomial (δ k × δ k) L) :
      MvPolynomial (ι_tot × ι_tot) L :=
    MvPolynomial.rename (fun uv : δ k × δ k ↦ ((⟨k, uv.1⟩ : ι_tot), (⟨k, uv.2⟩ : ι_tot))) f
  have haeval_lift_P : ∀ (k : Comp) (f : MvPolynomial (δ k × δ k) L),
      aeval evalP (liftComp k f) = aeval (fun uv : δ k × δ k ↦ (V_comp k).P.val uv.1 uv.2) f := by
    intro k f
    dsimp only [liftComp]
    rw [MvPolynomial.aeval_rename]
    refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun uv ↦ ?_)) f
    simp only [aeval_X, Function.comp_apply]
    change V_tot.P.val ⟨k, uv.1⟩ ⟨k, uv.2⟩ = _
    rw [hV_tot_def, Drive.Vertex.sigma_P, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]
  have haeval_lift_gal : ∀ (m : ℕ) (k : Comp) (f : MvPolynomial (δ k × δ k) L),
      aeval (evalGal m) (liftComp k f) =
        aeval (fun uv : δ k × δ k ↦
          ((V_comp k).P * GeneralLinearGroup.map φ_ℓ ((V_comp k).gal (γ_heis ^ m))).val
            uv.1 uv.2) f := by
    intro m k f
    dsimp only [liftComp]
    rw [MvPolynomial.aeval_rename]
    refine congrFun (congrArg DFunLike.coe (MvPolynomial.algHom_ext fun uv ↦ ?_)) f
    simp only [aeval_X, Function.comp_apply]
    change (V_tot.P * GeneralLinearGroup.map φ_ℓ (V_tot.gal (γ_heis ^ m))).val ⟨k, uv.1⟩ ⟨k, uv.2⟩ = _
    rw [hV_tot_def, Drive.Vertex.sigma_P, Drive.Vertex.sigma_gal, Groups.map_glBlock,
      ← map_mul Groups.glBlock, Groups.glBlock_val, Matrix.blockDiagonal'_apply_eq]; rfl
  let Y₀ (a b : Fin 4) : MvPolynomial (ι_tot × ι_tot) L :=
    liftComp (.inl ()) (EF₀.YPoly a b)
  let Y_ell (s : Idx) (σ : L →+* ℂ) (a b : Fin 4) : MvPolynomial (ι_tot × ι_tot) L :=
    liftComp (.inr (.inl (s, σ))) ((EF_s s σ).YPoly a b)
  let L_log (s : Idx) : MvPolynomial (ι_tot × ι_tot) L :=
    liftComp (.inr (.inr s)) (X (GM.letter, GM.empty))
  have hY₀_P : ∀ a b : Fin 4, aeval evalP (Y₀ a b) = D₀.periodMat a b :=
    fun a b ↦ (haeval_lift_P (.inl ()) (EF₀.YPoly a b)).trans (EF₀.aeval_YPoly_P a b)
  have hY₀_gal : ∀ (m : ℕ) (a b : Fin 4),
      ¬ (a = 2 ∧ b = 3) → aeval (evalGal m) (Y₀ a b) = D₀.periodMat a b := by
    intro m a b hnot
    rw [haeval_lift_gal m (.inl ()) (EF₀.YPoly a b)]
    change aeval (fun uv ↦ (((EF₀.frame.vertex 1).P *
        GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
          (((EF₀.frame.vertex 1).gal (γ_heis ^ m)))).val uv.1 uv.2))
      (EF₀.YPoly a b) = _
    rw [EF₀.aeval_YPoly_gal hI_L ℓ (γ_heis ^ m) a b]
    have hpow := EF₀.GHom_heisenberg_pow hI_L ℓ Ψ_an hΨ_hom0 hγ
      (fun n ↦ (hfix n).1) (fun n ↦ (hfix n).2) m
    change EF₀.GHom hI_L ℓ (γ_heis ^ m) = heisenberg4 0 0 (4 * (m : ℤ_[ℓ]) * Δ_base) at hpow
    rw [hpow, periodMatNF_mul_heisenberg4_center D₀ e_ℓ, ite_eq_right hnot, add_zero]
  have hY_ell_P : ∀ (s : Idx) (σ : L →+* ℂ) (a b : Fin 4),
      aeval evalP (Y_ell s σ a b) = (D_s s σ).periodMat a b :=
    fun s σ a b ↦ (haeval_lift_P (.inr (.inl (s, σ))) ((EF_s s σ).YPoly a b)).trans
      ((EF_s s σ).aeval_YPoly_P a b)
  have hY_ell_gal : ∀ (m : ℕ) (s : Idx) (σ : L →+* ℂ) (a b : Fin 4),
      aeval (evalGal m) (Y_ell s σ a b) =
        (D_s s σ).periodMat a b +
          if a = 2 ∧ b = 3 then
            (2 * Real.pi * I) * e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s σ)
          else 0 := by
    intro m s σ a b
    rw [haeval_lift_gal m (.inr (.inl (s, σ))) ((EF_s s σ).YPoly a b)]
    change aeval (fun uv ↦ ((((EF_s s σ).frame.vertex 1).P *
        GeneralLinearGroup.map (e_ℓ.comp (ZHat.proj p_ℓ))
          (((EF_s s σ).frame.vertex 1).gal (γ_heis ^ m))).val uv.1 uv.2))
      ((EF_s s σ).YPoly a b) = _
    rw [(EF_s s σ).aeval_YPoly_gal hI_L ℓ (γ_heis ^ m) a b]
    have hpow := (EF_s s σ).GHom_heisenberg_pow hI_L ℓ Ψ_an (hΨ_hom_s s σ) hγ
      (fun n ↦ (hfix n).1) (fun n ↦ (hfix n).2) m
    change (EF_s s σ).GHom hI_L ℓ (γ_heis ^ m) =
      heisenberg4 0 0 (4 * (m : ℤ_[ℓ]) * Δ_heis s σ) at hpow
    rw [hpow, periodMatNF_mul_heisenberg4_center (D_s s σ) e_ℓ]
  have hY_ell_gal_23 : ∀ (m : ℕ) (s : Idx) (σ : L →+* ℂ),
      aeval (evalGal m) (Y_ell s σ 2 3) =
        (D_s s σ).periodMat 2 3 +
          (2 * Real.pi * I) * e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s σ) := by
    intro m s σ; rw [hY_ell_gal m s σ 2 3, ite_eq_left ⟨rfl, rfl⟩]
  have hY_ell_gal_ne : ∀ (m : ℕ) (s : Idx) (σ : L →+* ℂ) (a b : Fin 4),
      ¬ (a = 2 ∧ b = 3) →
      aeval (evalGal m) (Y_ell s σ a b) = (D_s s σ).periodMat a b := by
    intro m s σ a b hnot; rw [hY_ell_gal m s σ a b, ite_eq_right hnot, add_zero]
  have hL_log_P : ∀ s : Idx, aeval evalP (L_log s) = (Real.log (r_S_fn s : ℝ) : ℂ) := by
    intro s
    rw [haeval_lift_P (.inr (.inr s)) (X (GM.letter, GM.empty)), aeval_X]
    exact hV_gm_log s
  have hL_log_gal : ∀ (m : ℕ) (s : Idx),
      aeval (evalGal m) (L_log s) = (Real.log (r_S_fn s : ℝ) : ℂ) := by
    intro m s
    rw [haeval_lift_gal m (.inr (.inr s)) (X (GM.letter, GM.empty)), aeval_X]
    change ((V_gm s).P * GeneralLinearGroup.map φ_ℓ ((V_gm s).gal (γ_heis ^ m))).val
      GM.letter GM.empty = _
    rw [hV_gm_comm s hτ₁ hτ₀ hγ m, map_one, mul_one]
    exact hV_gm_log s
  let Ω_im_poly : MvPolynomial (ι_tot × ι_tot) L :=
    C (2 : L) * Y₀ 0 1 - C (b_τ : L) * Y₀ 0 0
  let Ω_NF_poly : MvPolynomial (ι_tot × ι_tot) L :=
    C (8 : L) * Ω_im_poly * Y₀ 0 0
  let Ω_im_val : ℂ := 2 * D₀.periodMat 0 1 - (b_τ : ℂ) * D₀.periodMat 0 0
  let Ω_NF : ℂ := 8 * Ω_im_val * D₀.periodMat 0 0
  have hΩ_NF_ne : Ω_NF ≠ 0 := by
    have h0 : Ω_im_val = 2 * I * (ω₁ : ℂ) * (τ.im : ℂ) := by
      dsimp [Ω_im_val]; rw [hD₀_01, hD₀_00]; exact two_mul_omega2_sub_eq_two_I_im hb_τ
    dsimp [Ω_NF]; rw [h0, hD₀_00]
    exact mul_ne_zero
      (mul_ne_zero (by norm_num)
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
            (Complex.ofReal_ne_zero.mpr hω₁.ne'))
          (Complex.ofReal_ne_zero.mpr τ.im_pos.ne')))
      (Complex.ofReal_ne_zero.mpr hω₁.ne')
  have hΩ_im_P : aeval evalP Ω_im_poly = Ω_im_val := by
    dsimp only [Ω_im_poly, Ω_im_val]
    rw [map_sub, map_mul, map_mul, aeval_C, aeval_C, map_ofNat, map_intCast, hY₀_P 0 1, hY₀_P 0 0]
  have hΩ_im_gal : ∀ m : ℕ, aeval (evalGal m) Ω_im_poly = Ω_im_val := by
    intro m
    dsimp only [Ω_im_poly, Ω_im_val]
    rw [map_sub, map_mul, map_mul, aeval_C, aeval_C, map_ofNat, map_intCast,
      hY₀_gal m 0 1 (by decide), hY₀_gal m 0 0 (by decide)]
  have hΩ_NF_P : aeval evalP Ω_NF_poly = Ω_NF := by
    dsimp only [Ω_NF_poly, Ω_NF]; rw [map_mul, map_mul, aeval_C, map_ofNat, hΩ_im_P, hY₀_P 0 0]
  have hΩ_NF_gal : ∀ m : ℕ, aeval (evalGal m) Ω_NF_poly = Ω_NF := by
    intro m
    dsimp only [Ω_NF_poly, Ω_NF]
    rw [map_mul, map_mul, aeval_C, map_ofNat, hΩ_im_gal m, hY₀_gal m 0 0 (by decide)]
  obtain ⟨HPolyNF, hHPolyNF_def⟩ :
      ∃ H : Idx → MvPolynomial (ι_tot × ι_tot) L,
        ∀ s : Idx, H s =
          Ω_im_poly *
            ((∑ σ : L →+* ℂ,
                (C (2 : L) * Y_ell s σ 0 0 * Y_ell s σ 2 3 +
                  C (4 : L) * Y_ell s σ 0 0 * Y_ell s σ 1 3 * Y_ell s σ 0 3 -
                  C (4 : L) * Y_ell s σ 1 0 * (Y_ell s σ 0 3) ^ 2 +
                  C (4 * (D_s s σ).lam_S : L) * Y_ell s σ 0 0 * Y_ell s σ 0 3)) -
              C (k_S_fn s : L) * Y₀ 0 0 * Y₀ 2 2 +
              C (2 : L) * Y₀ 0 0 * L_log s) +
          ∑ σ : L →+* ℂ,
            C (-2 : L) * Y₀ 2 2 * (Y_ell s σ 0 3 - Y_ell s (conjEmb σ) 0 3) ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hH_P : ∀ s : Idx,
      aeval evalP (HPolyNF s) = Ω_NF * (numberFieldNeronTateHeight E_L (ptOf s) : ℂ) := by
    intro s
    have hDs_00 : (D_s s σ₀_emb).periodMat 0 0 = D₀.periodMat 0 0 :=
      (D_s s σ₀_emb).hγ₁_inv.trans hD₀_00.symm
    have hDs_01 : (D_s s σ₀_emb).periodMat 0 1 = D₀.periodMat 0 1 :=
      (D_s s σ₀_emb).hγ₂_inv.trans hD₀_01.symm
    have hDs_22 : (D_s s σ₀_emb).periodMat 2 2 = D₀.periodMat 2 2 :=
      (periodMatNF_col_two (D_s s σ₀_emb) 2).trans (periodMatNF_col_two D₀ 2).symm
    have hid := hheight_s_eq s
    rw [hDs_00, hDs_01, hDs_22] at hid
    rw [hHPolyNF_def s]
    simp only [map_add, map_sub, map_mul, map_pow, map_sum, aeval_C, map_neg, map_ofNat,
      map_intCast, hΩ_im_P, hY_ell_P, hY₀_P, hL_log_P]
    exact hid.symm
  have hH_gal : ∀ (m : ℕ) (s : Idx),
      aeval (evalGal m) (HPolyNF s) =
        aeval evalP (HPolyNF s) +
          Ω_NF * ((m : ℂ) * ((2 * Real.pi * I) * e_ℓ Δ_base) *
            ∑ σ : L →+* ℂ, ((cmNorm (c_s s σ a₀) (d_s s σ a₀) : ℤ) : ℂ)) := by
    intro m s
    have hdiff : aeval (evalGal m) (HPolyNF s) - aeval evalP (HPolyNF s) =
        Ω_im_val * ∑ σ : L →+* ℂ,
          (2 * (D_s s σ).periodMat 0 0 *
            ((2 * Real.pi * I) * e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s σ))) := by
      have h00 : ¬ ((0 : Fin 4) = 2 ∧ (0 : Fin 4) = 3) := by decide
      have h13 : ¬ ((1 : Fin 4) = 2 ∧ (3 : Fin 4) = 3) := by decide
      have h03 : ¬ ((0 : Fin 4) = 2 ∧ (3 : Fin 4) = 3) := by decide
      have h10 : ¬ ((1 : Fin 4) = 2 ∧ (0 : Fin 4) = 3) := by decide
      have hg00 : ∀ σ, aeval (evalGal m) (Y_ell s σ 0 0) = (D_s s σ).periodMat 0 0 :=
        fun σ ↦ hY_ell_gal_ne m s σ 0 0 h00
      have hg13 : ∀ σ, aeval (evalGal m) (Y_ell s σ 1 3) = (D_s s σ).periodMat 1 3 :=
        fun σ ↦ hY_ell_gal_ne m s σ 1 3 h13
      have hg03 : ∀ σ, aeval (evalGal m) (Y_ell s σ 0 3) = (D_s s σ).periodMat 0 3 :=
        fun σ ↦ hY_ell_gal_ne m s σ 0 3 h03
      have hg10 : ∀ σ, aeval (evalGal m) (Y_ell s σ 1 0) = (D_s s σ).periodMat 1 0 :=
        fun σ ↦ hY_ell_gal_ne m s σ 1 0 h10
      have hsub_outer : ∀ (a₁ a₀_sum c_k c_l r_riem : ℂ),
          (Ω_im_val * (a₁ - c_k + c_l) + r_riem) -
            (Ω_im_val * (a₀_sum - c_k + c_l) + r_riem) =
          Ω_im_val * (a₁ - a₀_sum) := fun _ _ _ _ _ ↦ by ring
      rw [hHPolyNF_def s]
      simp only [map_add, map_sub, map_mul, map_pow, map_sum, aeval_C, map_neg, map_ofNat,
        map_intCast, hΩ_im_gal m, hΩ_im_P, hY_ell_gal_23 m, hg00, hg13, hg03, hg10, hY_ell_P,
        hY₀_gal m 0 0 h00, hY₀_gal m 2 2 (by decide), hY₀_P, hL_log_gal m, hL_log_P]
      rw [hsub_outer, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs :
        Ω_im_val * ∑ σ : L →+* ℂ,
          (2 * (D_s s σ).periodMat 0 0 *
            ((2 * Real.pi * I) * e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s σ))) =
        Ω_NF * ((m : ℂ) * ((2 * Real.pi * I) * e_ℓ Δ_base) *
          ∑ σ : L →+* ℂ, ((cmNorm (c_s s σ a₀) (d_s s σ a₀) : ℤ) : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have h00_σ : (D_s s σ).periodMat 0 0 = D₀.periodMat 0 0 :=
        (D_s s σ).hγ₁_inv.trans hD₀_00.symm
      rw [h00_σ, hΔ_heis_eq s σ]
      have he_map : e_ℓ (4 * (m : ℤ_[ℓ]) *
          ((cmNorm (c_s s σ a₀) (d_s s σ a₀) : ℤ_[ℓ]) * Δ_base)) =
          4 * (m : ℂ) * (((cmNorm (c_s s σ a₀) (d_s s σ a₀) : ℤ) : ℂ) * e_ℓ Δ_base) := by
        simp only [map_mul, map_ofNat, map_natCast, map_intCast]
      rw [he_map]; dsimp [Ω_NF]; ring
    rw [hrhs] at hdiff
    exact eq_add_of_sub_eq' hdiff
  obtain ⟨M_poly, hM_poly_def⟩ :
      ∃ M : Matrix (Fin r) (Fin r) (MvPolynomial (ι_tot × ι_tot) L),
        ∀ i j : Fin r, M i j =
          if hlt : i < j then
            HPolyNF (.inr ⟨(i, j), hlt⟩) - HPolyNF (.inl i) - HPolyNF (.inl j)
          else if hgt : j < i then
            HPolyNF (.inr ⟨(j, i), hgt⟩) - HPolyNF (.inl j) - HPolyNF (.inl i)
          else
            C (2 : L) * HPolyNF (.inl i) :=
    ⟨Matrix.of fun i j ↦
      if hlt : i < j then
        HPolyNF (.inr ⟨(i, j), hlt⟩) - HPolyNF (.inl i) - HPolyNF (.inl j)
      else if hgt : j < i then
        HPolyNF (.inr ⟨(j, i), hgt⟩) - HPolyNF (.inl j) - HPolyNF (.inl i)
      else
        C (2 : L) * HPolyNF (.inl i),
      fun _ _ ↦ rfl⟩
  let D_pos : ℝ := ((4 * (C_cm.q_norm : ℤ) - C_cm.t_tr ^ 2 : ℤ) : ℝ)
  have hD_pos_nonneg : 0 ≤ D_pos := by
    dsimp [D_pos]
    have hz : (0 : ℤ) ≤ 4 * (C_cm.q_norm : ℤ) - C_cm.t_tr ^ 2 := by have := C_cm.hΔ_neg; omega
    exact_mod_cast hz
  have hsD_sq_C : ((Real.sqrt D_pos : ℝ) : ℂ) ^ 2 =
      4 * (C_cm.q_norm : ℂ) - (C_cm.t_tr : ℂ) ^ 2 := by
    have hr : (Real.sqrt D_pos) ^ 2 = D_pos := Real.sq_sqrt hD_pos_nonneg
    have hC : ((Real.sqrt D_pos : ℝ) : ℂ) ^ 2 = (D_pos : ℂ) := by exact_mod_cast hr
    rw [hC]; dsimp [D_pos]; push_cast; ring
  let w_cm (p : (L →+* ℂ) × Bool) (i : Fin r) : ℝ :=
    if p.2 then (Real.sqrt D_pos / 2) * (dCoeff p.1 i a₀ : ℝ)
    else (cCoeff p.1 i a₀ : ℝ) + ((C_cm.t_tr : ℝ) / 2) * (dCoeff p.1 i a₀ : ℝ)
  let B_outer : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j ↦
      ∑ p ∈ (Finset.univ : Finset ((L →+* ℂ) × Bool)), w_cm p i * w_cm p j
  have hB_outer_sum_eq : ∀ i j : Fin r,
      (B_outer i j : ℂ) =
        ∑ σ : L →+* ℂ,
          ((w_cm (σ, false) i : ℂ) * (w_cm (σ, false) j : ℂ) +
            (w_cm (σ, true) i : ℂ) * (w_cm (σ, true) j : ℂ)) := by
    intro i j
    dsimp only [B_outer, Matrix.of_apply]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hbool : ∀ f : Bool → ℂ, (∑ b : Bool, f b) = f false + f true := by
      intro f
      have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
      rw [hu, Finset.sum_pair (by decide)]
    exact hbool _
  have hw_polar : ∀ (σ : L →+* ℂ) (i j : Fin r),
      ((cmNorm (cCoeff σ i a₀ + cCoeff σ j a₀) (dCoeff σ i a₀ + dCoeff σ j a₀) : ℤ) : ℂ) -
        ((cmNorm (cCoeff σ i a₀) (dCoeff σ i a₀) : ℤ) : ℂ) -
        ((cmNorm (cCoeff σ j a₀) (dCoeff σ j a₀) : ℤ) : ℂ) =
      2 * ((w_cm (σ, false) i : ℂ) * (w_cm (σ, false) j : ℂ) +
        (w_cm (σ, true) i : ℂ) * (w_cm (σ, true) j : ℂ)) := by
    intro σ i j
    simp only [hcmNorm]
    dsimp [w_cm]
    push_cast
    linear_combination -(1 / 2 : ℂ) * (dCoeff σ i a₀ : ℂ) * (dCoeff σ j a₀ : ℂ) * hsD_sq_C
  have hw_self : ∀ (σ : L →+* ℂ) (i : Fin r),
      ((cmNorm (cCoeff σ i a₀) (dCoeff σ i a₀) : ℤ) : ℂ) =
        (w_cm (σ, false) i : ℂ) * (w_cm (σ, false) i : ℂ) +
          (w_cm (σ, true) i : ℂ) * (w_cm (σ, true) i : ℂ) := by
    intro σ i
    simp only [hcmNorm]
    dsimp [w_cm]
    push_cast
    linear_combination -(1 / 4 : ℂ) * (dCoeff σ i a₀ : ℂ) ^ 2 * hsD_sq_C
  let κ_slope : ℂ := 2 * (2 * Real.pi * I) * e_ℓ Δ_base
  have hκ_slope_ne : κ_slope ≠ 0 := by
    have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heΔ_ne : e_ℓ Δ_base ≠ 0 := by
      intro h0; apply hΔ_base_ne0; apply stdEmbInt_injective ℓ; rw [h0, map_zero]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h2pi_ne) heΔ_ne
  have hM_P_entry : ∀ i j : Fin r,
      aeval evalP (M_poly i j) = Ω_NF * (numberFieldBsdHeightMatrix E_L Q i j : ℂ) := by
    intro i j
    rw [hM_poly_def i j]
    change aeval evalP _ = Ω_NF * (numberFieldNeronTatePairing E_L (Q i) (Q j) : ℂ)
    split_ifs with hlt hgt
    · rw [map_sub, map_sub, hH_P (.inr ⟨(i, j), hlt⟩), hH_P (.inl i), hH_P (.inl j)]
      dsimp [ptOf]; unfold numberFieldNeronTatePairing; push_cast; ring
    · rw [map_sub, map_sub, hH_P (.inr ⟨(j, i), hgt⟩), hH_P (.inl j), hH_P (.inl i),
        numberFieldNeronTatePairing_comm E_L (Q i) (Q j)]
      dsimp [ptOf]; unfold numberFieldNeronTatePairing; push_cast; ring
    · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hij
      rw [map_mul, aeval_C, map_ofNat, hH_P (.inl i), numberFieldNeronTatePairing_self]
      push_cast; ring
  have hM_gal_entry : ∀ (m : ℕ) (i j : Fin r),
      aeval (evalGal m) (M_poly i j) =
        Ω_NF * ((numberFieldBsdHeightMatrix E_L Q i j : ℂ) +
          ((m : ℂ) * κ_slope) * (B_outer i j : ℂ)) := by
    intro m i j
    have hP_ij := hM_P_entry i j
    rw [hM_poly_def i j] at hP_ij ⊢
    split_ifs with hlt hgt
    · rw [dite_eq_left hlt] at hP_ij
      rw [map_sub, map_sub,
        hH_gal m (.inr ⟨(i, j), hlt⟩), hH_gal m (.inl i), hH_gal m (.inl j)]
      rw [map_sub, map_sub] at hP_ij
      have hsq_diff :
          (∑ σ : L →+* ℂ, ((cmNorm (c_s (.inr ⟨(i, j), hlt⟩) σ a₀)
              (d_s (.inr ⟨(i, j), hlt⟩) σ a₀) : ℤ) : ℂ)) -
            (∑ σ : L →+* ℂ, ((cmNorm (c_s (.inl i) σ a₀) (d_s (.inl i) σ a₀) : ℤ) : ℂ)) -
            (∑ σ : L →+* ℂ, ((cmNorm (c_s (.inl j) σ a₀) (d_s (.inl j) σ a₀) : ℤ) : ℂ)) =
          2 * (B_outer i j : ℂ) := by
        rw [hB_outer_sum_eq i j, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ hw_polar σ i j
      dsimp only [κ_slope]
      linear_combination hP_ij + Ω_NF * ((m : ℂ) * ((2 * Real.pi * I) * e_ℓ Δ_base)) * hsq_diff
    · rw [dite_eq_right hlt, dite_eq_left hgt] at hP_ij
      rw [map_sub, map_sub,
        hH_gal m (.inr ⟨(j, i), hgt⟩), hH_gal m (.inl j), hH_gal m (.inl i)]
      rw [map_sub, map_sub] at hP_ij
      have hsq_diff :
          (∑ σ : L →+* ℂ, ((cmNorm (c_s (.inr ⟨(j, i), hgt⟩) σ a₀)
              (d_s (.inr ⟨(j, i), hgt⟩) σ a₀) : ℤ) : ℂ)) -
            (∑ σ : L →+* ℂ, ((cmNorm (c_s (.inl j) σ a₀) (d_s (.inl j) σ a₀) : ℤ) : ℂ)) -
            (∑ σ : L →+* ℂ, ((cmNorm (c_s (.inl i) σ a₀) (d_s (.inl i) σ a₀) : ℤ) : ℂ)) =
          2 * (B_outer i j : ℂ) := by
        rw [hB_outer_sum_eq i j, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ (hw_polar σ j i).trans (by ring)
      dsimp only [κ_slope]
      linear_combination hP_ij + Ω_NF * ((m : ℂ) * ((2 * Real.pi * I) * e_ℓ Δ_base)) * hsq_diff
    · rw [dite_eq_right hlt, dite_eq_right hgt] at hP_ij
      have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hij
      rw [map_mul, aeval_C, map_ofNat, hH_gal m (.inl i)]
      rw [map_mul, aeval_C, map_ofNat] at hP_ij
      have hsq_self :
          (∑ σ : L →+* ℂ, ((cmNorm (c_s (.inl i) σ a₀) (d_s (.inl i) σ a₀) : ℤ) : ℂ)) =
            (B_outer i i : ℂ) := by
        rw [hB_outer_sum_eq i i]
        exact Finset.sum_congr rfl fun σ _ ↦ hw_self σ i
      dsimp only [κ_slope]
      linear_combination hP_ij +
        2 * Ω_NF * ((m : ℂ) * ((2 * Real.pi * I) * e_ℓ Δ_base)) * hsq_self
  have hex_p_ne : ∃ p ∈ (Finset.univ : Finset ((L →+* ℂ) × Bool)),
      (fun i : Fin r ↦ w_cm p i) ≠ 0 := by
    refine ⟨(σ₀_emb, false), Finset.mem_univ _, fun h0 ↦ hc00_ne0 ?_⟩
    have h1 : w_cm (σ₀_emb, false) ⟨0, hr⟩ = 0 := congrFun h0 ⟨0, hr⟩
    dsimp [w_cm, σ₀_emb, a₀] at h1
    rw [hd00_eq0] at h1
    simp at h1
    exact h1
  have hP_det_pos :=
    coeff_one_ne_zero_and_pos_natDegree_det_add_outerSum
      (numberFieldBsdHeightMatrix E_L Q)
      (numberFieldBsdHeightMatrix_posDef E_L hQ_indep)
      one_ne_zero (Finset.univ : Finset ((L →+* ℂ) × Bool))
      w_cm hex_p_ne
  let P_mat : Matrix (Fin r) (Fin r) (Polynomial ℝ) :=
    (numberFieldBsdHeightMatrix E_L Q).map Polynomial.C +
      Matrix.of (fun i j ↦ Polynomial.C ((1 : ℝ) * B_outer i j) * Polynomial.X)
  let P_det : Polynomial ℝ := P_mat.det
  let P_det_C : Polynomial ℂ := P_det.map Complex.ofRealHom
  have hP_det_C_deg : 1 ≤ P_det_C.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_map]
    exact Complex.ofReal_ne_zero.mpr hP_det_pos.1
  have hdet_P : aeval evalP M_poly.det =
      (Ω_NF ^ r) * (numberFieldBsdRegulator E_L Q : ℂ) := by
    rw [AlgHom.map_det]
    have hmat : (aeval evalP).mapMatrix M_poly =
        Ω_NF • ((numberFieldBsdHeightMatrix E_L Q).map Complex.ofRealHom) := by
      ext i j; exact hM_P_entry i j
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    congr 1
    exact (RingHom.map_det Complex.ofRealHom (numberFieldBsdHeightMatrix E_L Q)).symm
  have hdet_gal : ∀ m : ℕ,
      aeval (evalGal m) M_poly.det =
        (Ω_NF ^ r) * P_det_C.eval ((m : ℂ) * κ_slope) := by
    intro m
    rw [AlgHom.map_det]
    let evZ : Polynomial ℝ →+* ℂ :=
      (Polynomial.evalRingHom ((m : ℂ) * κ_slope)).comp
        (Polynomial.mapRingHom Complex.ofRealHom)
    have hmat : (aeval (evalGal m)).mapMatrix M_poly = Ω_NF • (P_mat.map evZ) := by
      ext i j
      rw [AlgHom.mapMatrix_apply, Matrix.map_apply, hM_gal_entry m i j,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      congr 1; dsimp [P_mat, evZ]; simp [one_mul, mul_comm ((m : ℂ) * κ_slope)]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    congr 1
    exact (RingHom.map_det evZ P_mat).symm
  let P_real_tot : MvPolynomial (ι_tot × ι_tot) L := C (c_real : L) * Y₀ 0 0
  let P_pi_tot : MvPolynomial (ι_tot × ι_tot) L := C (-(2⁻¹ : L) * ⟨I, hI_L⟩) * Y₀ 2 2
  obtain ⟨S_tot, hS_tot_0, hS_tot_1⟩ :
      ∃ S : Fin 2 → MvPolynomial (ι_tot × ι_tot) L,
        S 0 = P_real_tot ∧ S 1 = P_pi_tot :=
    ⟨fun j ↦ if j = 0 then P_real_tot else P_pi_tot, rfl, rfl⟩
  have heval_real : ∀ ev : ι_tot × ι_tot → ℂ,
      aeval ev (Y₀ 0 0) = D₀.periodMat 0 0 →
      aeval ev P_real_tot = (realPeriod E : ℂ) := by
    intro ev h00
    dsimp only [P_real_tot]
    rw [map_mul, aeval_C, h00, hD₀_00, hreal_per_c]; push_cast; simp
  have heval_pi : ∀ ev : ι_tot × ι_tot → ℂ,
      aeval ev (Y₀ 2 2) = D₀.periodMat 2 2 →
      aeval ev P_pi_tot = (Real.pi : ℂ) := by
    intro ev h22
    dsimp only [P_pi_tot]
    rw [map_mul, aeval_C, h22, hD₀_22]
    change (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I) = (Real.pi : ℂ)
    calc (-(2⁻¹ : ℂ) * I) * (2 * (Real.pi : ℂ) * I)
        = -(I * I) * (Real.pi : ℂ) * ((2⁻¹ : ℂ) * 2) := by ring
      _ = (Real.pi : ℂ) := by rw [hIsq]; norm_num
  have hS_tot_P : ∀ j : Fin 2,
      aeval evalP (S_tot j) = (![realPeriod E, Real.pi] j : ℂ) := by
    rintro ⟨_ | _ | k, hk⟩
    · have hj : (⟨0, hk⟩ : Fin 2) = 0 := rfl
      rw [hj, hS_tot_0]; exact heval_real evalP (hY₀_P 0 0)
    · have hj : (⟨1, hk⟩ : Fin 2) = 1 := rfl
      rw [hj, hS_tot_1]; exact heval_pi evalP (hY₀_P 2 2)
    · omega
  have hS_tot_gal : ∀ (m : ℕ) (j : Fin 2),
      aeval (evalGal m) (S_tot j) = (![realPeriod E, Real.pi] j : ℂ) := by
    rintro m ⟨_ | _ | k, hk⟩
    · have hj : (⟨0, hk⟩ : Fin 2) = 0 := rfl
      rw [hj, hS_tot_0]; exact heval_real (evalGal m) (hY₀_gal m 0 0 (by decide))
    · have hj : (⟨1, hk⟩ : Fin 2) = 1 := rfl
      rw [hj, hS_tot_1]; exact heval_pi (evalGal m) (hY₀_gal m 2 2 (by decide))
    · omega
  have hAI_3 : AlgebraicIndependent ℚ
      ![numberFieldBsdRegulator E_L Q, realPeriod E, Real.pi] := by
    have hcons := algebraicIndependent_cons_of_motivic_orbit
      V_tot hV_tot_ready hV_tot_cont hAI_2 (numberFieldBsdRegulator E_L Q)
      S_tot (Ω_NF_poly ^ r) M_poly.det (Ω_NF ^ r) (pow_ne_zero r hΩ_NF_ne)
      p_ℓ (fun m ↦ γ_heis ^ m)
      (fun m ↦ P_det_C.eval ((m : ℂ) * κ_slope))
      (infinite_range_poly_eval_nat_mul hP_det_C_deg hκ_slope_ne)
      hS_tot_P hS_tot_gal
      (by rw [map_pow, hΩ_NF_P])
      (fun m ↦ by rw [map_pow, hΩ_NF_gal m])
      hdet_P hdet_gal
    have heq :
        (Fin.cons (numberFieldBsdRegulator E_L Q) ![realPeriod E, Real.pi] : Fin 3 → ℝ) =
        ![numberFieldBsdRegulator E_L Q, realPeriod E, Real.pi] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcons
  let e_perm : Fin 3 ≃ Fin 3 :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hAI_perm : AlgebraicIndependent ℚ
      ![realPeriod E, Real.pi, numberFieldBsdRegulator E_L Q] := by
    have hcomp := (algebraicIndependent_equiv e_perm).mpr hAI_3
    have heq : (![numberFieldBsdRegulator E_L Q, realPeriod E, Real.pi] ∘ e_perm) =
        ![realPeriod E, Real.pi, numberFieldBsdRegulator E_L Q] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at hcomp
  have hreg_Q_scale :
      numberFieldBsdRegulator E_L Q =
        ((M_clear : ℝ) ^ (2 * r)) * numberFieldBsdRegulator E_L P₀ := by
    have hmat_Q : numberFieldBsdHeightMatrix E_L Q =
        ((M_clear : ℝ) ^ 2) • numberFieldBsdHeightMatrix E_L P₀ := by
      ext i j
      dsimp [numberFieldBsdHeightMatrix, Q]
      rw [numberFieldNeronTatePairing_nsmul_left,
        numberFieldNeronTatePairing_comm E_L (P₀ i),
        numberFieldNeronTatePairing_nsmul_left,
        numberFieldNeronTatePairing_comm E_L (P₀ j)]
      ring
    dsimp [numberFieldBsdRegulator]
    rw [hmat_Q, Matrix.det_smul, Fintype.card_fin, ← pow_mul]
  let q_inv : ℚ := (((M_clear ^ (2 * r) : ℕ) : ℚ))⁻¹
  have hq_inv_ne : q_inv ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero (2 * r) (by omega)))
  let c_vec : Fin 3 → ℚ := ![1, 1, q_inv]
  have hc_vec_ne : ∀ i : Fin 3, c_vec i ≠ 0 := by
    intro i; fin_cases i <;> simp [c_vec, hq_inv_ne]
  have hscaled := algebraicIndependent_scale_rat hAI_perm c_vec hc_vec_ne
  have htarget_eq :
      (fun i : Fin 3 ↦ (c_vec i : ℝ) *
        ![realPeriod E, Real.pi, numberFieldBsdRegulator E_L Q] i) =
      ![realPeriod E, Real.pi, numberFieldBsdRegulator E_L P₀] := by
    ext i; fin_cases i
    · simp [c_vec]
    · simp [c_vec]
    · dsimp [c_vec, q_inv]
      rw [hreg_Q_scale]
      have hM_ne : ((M_clear : ℝ) ^ (2 * r)) ≠ 0 :=
        pow_ne_zero (2 * r) (Nat.cast_ne_zero.mpr (by omega))
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]
  rwa [htarget_eq] at hscaled

private def pointEquivOfCurveEqAllCM {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

private theorem numberFieldBsdRegulator_of_curveEqAllCM
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} [h₁ : W₁.IsElliptic] [h₂ : W₂.IsElliptic]
    (h : W₁ = W₂) {r : ℕ} (Q : Fin r → W₁.toAffine.Point) :
    numberFieldBsdRegulator W₁ Q =
      numberFieldBsdRegulator W₂ (fun i ↦ pointEquivOfCurveEqAllCM h (Q i)) := by
  subst h
  obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
  rfl

private theorem linearIndependent_comp_addEquivAllCM
    {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] {ι : Type*} [Fintype ι]
    (φ : G₁ ≃+ G₂) {v : ι → G₁} (hv : LinearIndependent ℤ v) :
    LinearIndependent ℤ (fun i ↦ φ (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  refine Fintype.linearIndependent_iff.mp hv c ?_ i
  apply φ.injective
  rw [map_sum, map_zero]
  simpa only [map_zsmul] using hc

private theorem linearIndependent_comp_inj_homAllCM
    {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] {ι : Type*} [Fintype ι]
    (φ : G₁ →+ G₂) (hφ : Function.Injective φ) {v : ι → G₁} (hv : LinearIndependent ℤ v) :
    LinearIndependent ℤ (fun i ↦ φ (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  refine Fintype.linearIndependent_iff.mp hv c ?_ i
  apply hφ
  rw [map_sum, map_zero]
  simpa only [map_zsmul] using hc

private theorem j_mul_Δ_eq_c4_cubed_allCM {F : Type*} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] : W.j * W.Δ = W.c₄ ^ 3 := by
  rw [WeierstrassCurve.j, mul_comm, ← mul_assoc]
  have hinv : W.Δ * (↑(W.Δ'⁻¹) : F) = 1 := by
    rw [← WeierstrassCurve.coe_Δ', Units.val_inv_eq_inv_val]
    exact mul_inv_cancel₀ W.isUnit_Δ.ne_zero
  rw [hinv, one_mul]

private theorem j_of_curveEqAllCM {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}
    [h₁ : W₁.IsElliptic] [h₂ : W₂.IsElliptic] (h : W₁ = W₂) :
    W₁.j = W₂.j := by
  subst h
  obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
  rfl

private def shortModelChangeFieldAllCM {F : Type*} [Field F] [CharZero F]
    (E : WeierstrassCurve F) : VariableChange F where
  u := Units.mk0 (6⁻¹ : F) (inv_ne_zero (by norm_num))
  r := -E.b₂ / 12
  s := -E.a₁ / 2
  t := (E.a₁ * E.b₂ / 12 - E.a₃) / 2

private theorem shortModelChangeFieldAllCM_smul_eq {F : Type*} [Field F] [CharZero F]
    (E : WeierstrassCurve F) :
    shortModelChangeFieldAllCM E • E = shortWeierstrassCurve (-27 * E.c₄) (-54 * E.c₆) := by
  set C := shortModelChangeFieldAllCM E
  have hu_inv : (↑(C.u⁻¹) : F) = 6 := by
    rw [Units.val_inv_eq_inv_val]; dsimp [C, shortModelChangeFieldAllCM]; exact inv_inv _
  ext
  · rw [variableChange_a₁, hu_inv]; dsimp [C, shortModelChangeFieldAllCM, shortWeierstrassCurve]; ring
  · rw [variableChange_a₂, hu_inv]
    dsimp [C, shortModelChangeFieldAllCM, shortWeierstrassCurve, WeierstrassCurve.b₂]; ring
  · rw [variableChange_a₃, hu_inv]
    dsimp [C, shortModelChangeFieldAllCM, shortWeierstrassCurve, WeierstrassCurve.b₂]; ring
  · rw [variableChange_a₄, hu_inv]
    dsimp [C, shortModelChangeFieldAllCM, shortWeierstrassCurve, WeierstrassCurve.c₄,
      WeierstrassCurve.b₄, WeierstrassCurve.b₂]; ring
  · rw [variableChange_a₆, hu_inv]
    dsimp [C, shortModelChangeFieldAllCM, shortWeierstrassCurve, WeierstrassCurve.c₆,
      WeierstrassCurve.b₆, WeierstrassCurve.b₄, WeierstrassCurve.b₂]; ring

private theorem transcendental_of_ai_allCM {ι : Type*} {v : ι → ℝ}
    (hv : AlgebraicIndependent ℚ v) (i : ι) : Transcendental ℚ (v i) := by
  rintro ⟨P, hP_ne0, hP_eval⟩
  have hmv_eval :
      MvPolynomial.aeval v (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ) P) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    exact hP_eval
  have hmv0 : Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ) P = 0 :=
    algebraicIndependent_iff.mp hv _ hmv_eval
  apply hP_ne0
  have hback := congrArg (MvPolynomial.aeval (fun _ : ι ↦ (Polynomial.X : Polynomial ℚ))) hmv0
  simpa [← Polynomial.aeval_algHom_apply] using hback

private theorem transcendental_of_rat_mul_allCM {q : ℚ} {x : ℝ}
    (hx : Transcendental ℚ ((q : ℝ) * x)) : Transcendental ℚ x := by
  intro halg
  exact hx ((isAlgebraic_algebraMap q).mul halg)

public theorem rationalCmPeriodPiRegulatorAlgebraicIndependence :
    Claim.rationalCmPeriodPiRegulatorAlgebraicIndependence := by
  intro W _ hWj K _ _ _ C r hr P hP
  rw [← realPeriod_eq_realGaugeMeasure_univ_toReal W]
  simp only [rationalCmJFinset, Finset.mem_insert] at hWj
  rcases hWj with h0 | h1728 | hj_nonAut
  · exact algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange
      W (Or.inl h0) K C hr hP
  · exact algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange
      W (Or.inr h1728) K C hr hP
  · obtain ⟨cert, hcert_j⟩ := exists_oddVeluKernelCert_of_mem_nonAutCmJ hj_nonAut
    let P_WK : Fin r → (W.baseChange K).toAffine.Point :=
      fun i ↦ variableChangePointEquiv C (W.baseChange K) (P i)
    have hP_WK_indep : LinearIndependent ℤ P_WK :=
      linearIndependent_comp_addEquivAllCM (variableChangePointEquiv C (W.baseChange K)) hP
    have hreg_C : numberFieldBsdRegulator (W.baseChange K) P_WK =
        numberFieldBsdRegulator (C • (W.baseChange K)) P :=
      numberFieldBsdRegulator_variableChange C (W.baseChange K) P
    let C₀ : VariableChange ℚ := shortIntegralChange W
    let A : ℤ := shortIntegralA W
    let B : ℤ := shortIntegralB W
    let E₀ : WeierstrassCurve ℚ := shortWeierstrassCurve (A : ℚ) (B : ℚ)
    have hEq₀ : C₀ • W = E₀ := shortIntegralChange_smul_eq W
    let _ : E₀.IsElliptic := shortIntegralModel_isElliptic W
    have hE₀_j : E₀.j = (cert.j_num : ℚ) := (shortIntegralModel_j W).trans hcert_j.symm
    let C₀_K : VariableChange K := C₀.map (algebraMap ℚ K)
    have hEq₀_K : C₀_K • (W.baseChange K) = E₀.baseChange K := by
      rw [← hEq₀]
      ext <;> simp [C₀_K, WeierstrassCurve.baseChange, WeierstrassCurve.map, VariableChange.map,
        WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        WeierstrassCurve.variableChange_a₆]
    let P_C₀K : Fin r → (C₀_K • (W.baseChange K)).toAffine.Point :=
      fun i ↦ (variableChangePointEquiv C₀_K (W.baseChange K)).symm (P_WK i)
    let φ_EK : (W.baseChange K).toAffine.Point ≃+ (E₀.baseChange K).toAffine.Point :=
      (variableChangePointEquiv C₀_K (W.baseChange K)).symm.trans (pointEquivOfCurveEqAllCM hEq₀_K)
    let P_EK : Fin r → (E₀.baseChange K).toAffine.Point := fun i ↦ φ_EK (P_WK i)
    have hP_EK_indep : LinearIndependent ℤ P_EK :=
      linearIndependent_comp_addEquivAllCM φ_EK hP_WK_indep
    have hreg_E₀K : numberFieldBsdRegulator (E₀.baseChange K) P_EK =
        numberFieldBsdRegulator (W.baseChange K) P_WK := by
      have hback : (fun i ↦ variableChangePointEquiv C₀_K (W.baseChange K) (P_C₀K i)) = P_WK := by
        ext i; exact (variableChangePointEquiv C₀_K (W.baseChange K)).apply_symm_apply (P_WK i)
      calc numberFieldBsdRegulator (E₀.baseChange K) P_EK
          = numberFieldBsdRegulator (C₀_K • (W.baseChange K)) P_C₀K :=
              (numberFieldBsdRegulator_of_curveEqAllCM hEq₀_K P_C₀K).symm
        _ = numberFieldBsdRegulator (W.baseChange K)
              (fun i ↦ variableChangePointEquiv C₀_K (W.baseChange K) (P_C₀K i)) :=
              (numberFieldBsdRegulator_variableChange C₀_K (W.baseChange K) P_C₀K).symm
        _ = numberFieldBsdRegulator (W.baseChange K) P_WK := by rw [hback]
    obtain ⟨L, hL_nf, hL_gal, hI_L, ⟨ι_KL⟩, ⟨C_cm⟩⟩ :=
      exists_galois_closure_and_rationalModelCmEndoData_of_cert K cert A B hE₀_j
    let _ : NumberField L := hL_nf
    let _ : IsGalois ℚ L := hL_gal
    let _ : Algebra K L := ι_KL.toRingHom.toAlgebra
    let P_EKL : Fin r → ((E₀.baseChange K).baseChange L).toAffine.Point :=
      fun i ↦ baseChangePointHom L (E₀.baseChange K) (P_EK i)
    have hP_EKL_indep : LinearIndependent ℤ P_EKL :=
      linearIndependent_comp_inj_homAllCM
        (baseChangePointHom L (E₀.baseChange K))
        (baseChangePointHom_injective L (E₀.baseChange K)) hP_EK_indep
    have hreg_base : numberFieldBsdRegulator ((E₀.baseChange K).baseChange L) P_EKL =
        ((Module.finrank K L : ℝ) ^ r) * numberFieldBsdRegulator (E₀.baseChange K) P_EK :=
      numberFieldBsdRegulator_baseChange (E₀.baseChange K) P_EK
    let E_L : WeierstrassCurve L := shortWeierstrassCurve (A : L) (B : L)
    have hEq_EL : (E₀.baseChange K).baseChange L = E_L := by
      ext <;> simp [E₀, E_L, shortWeierstrassCurve]
    let _ : E_L.IsElliptic := hEq_EL ▸ inferInstanceAs ((E₀.baseChange K).baseChange L).IsElliptic
    let P_EL : Fin r → E_L.toAffine.Point := fun i ↦ pointEquivOfCurveEqAllCM hEq_EL (P_EKL i)
    have hP_EL_indep : LinearIndependent ℤ P_EL :=
      linearIndependent_comp_addEquivAllCM (pointEquivOfCurveEqAllCM hEq_EL) hP_EKL_indep
    have hreg_EL : numberFieldBsdRegulator E_L P_EL =
        ((Module.finrank K L : ℝ) ^ r) * numberFieldBsdRegulator (C • (W.baseChange K)) P := by
      rw [← numberFieldBsdRegulator_of_curveEqAllCM hEq_EL P_EKL, hreg_base, hreg_E₀K, hreg_C]
    have hAI_short :=
      algebraicIndependent_gen_cm_shortIntegral_periods_and_regulator
        L hI_L A B C_cm hr hP_EL_indep
    have hreal_scale : realPeriod E₀ = |((C₀.u : ℚ) : ℝ)| * realPeriod W := by
      rw [← hEq₀, realPeriod_variableChange]
    have hu_ne : (C₀.u : ℚ) ≠ 0 := Units.ne_zero C₀.u
    have hd_pos : 0 < (Module.finrank K L : ℝ) ^ r := by
      have hL_pos : 0 < numberFieldBsdRegulator E_L P_EL :=
        numberFieldBsdRegulator_pos E_L hP_EL_indep
      have hK_pos : 0 < numberFieldBsdRegulator (C • (W.baseChange K)) P :=
        numberFieldBsdRegulator_pos (C • (W.baseChange K)) hP
      rw [hreg_EL] at hL_pos
      exact pos_of_mul_pos_left hL_pos hK_pos.le
    have hd_nat_ne : (Module.finrank K L ^ r : ℕ) ≠ 0 := by
      intro h0
      have hr0 : ((Module.finrank K L : ℝ) ^ r) = 0 := by exact_mod_cast h0
      linarith
    let c_vec : Fin 3 → ℚ :=
      ![|(C₀.u : ℚ)|⁻¹, 1, ((Module.finrank K L ^ r : ℕ) : ℚ)⁻¹]
    have hc_vec : ∀ i : Fin 3, c_vec i ≠ 0 := by
      intro i; fin_cases i
      · exact inv_ne_zero (abs_ne_zero.mpr hu_ne)
      · exact one_ne_zero
      · exact inv_ne_zero (Nat.cast_ne_zero.mpr hd_nat_ne)
    have hscaled := algebraicIndependent_scale_rat hAI_short c_vec hc_vec
    have htarget :
        (fun i : Fin 3 ↦ (c_vec i : ℝ) *
          ![realPeriod E₀, Real.pi, numberFieldBsdRegulator E_L P_EL] i) =
        ![realPeriod W, Real.pi, numberFieldBsdRegulator (C • (W.baseChange K)) P] := by
      ext i; fin_cases i
      · dsimp [c_vec]
        rw [hreal_scale, Rat.cast_inv, Rat.cast_abs, ← mul_assoc,
          inv_mul_cancel₀ (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr hu_ne)), one_mul]
      · simp [c_vec]
      · dsimp [c_vec]
        rw [hreg_EL, Rat.cast_inv, Rat.cast_natCast, Nat.cast_pow, ← mul_assoc,
          inv_mul_cancel₀ hd_pos.ne', one_mul]
    rwa [htarget] at hscaled

private theorem transcendental_numberFieldBsdRegulator_of_rationalCmJ
    {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    {j₀ : ℚ} (hj₀ : j₀ ∈ rationalCmJFinset) (hEj : E.j = algebraMap ℚ K j₀)
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → E.toAffine.Point} (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (numberFieldBsdRegulator E P) := by
  classical
  have hj₀_mem : j₀ ∈ rationalCmJFinset := hj₀
  simp only [rationalCmJFinset, Finset.mem_insert] at hj₀
  rcases hj₀ with rfl | rfl | hj_nonAut
  · refine transcendental_numberFieldBsdRegulator_of_j_zero_or_1728 E (Or.inl ?_) hr hP
    simpa using hEj
  · refine transcendental_numberFieldBsdRegulator_of_j_zero_or_1728 E (Or.inr ?_) hr hP
    have h1728 : algebraMap ℚ K 1728 = (1728 : K) := by norm_num
    exact hEj.trans h1728
  · obtain ⟨cert, hcert_j⟩ := exists_oddVeluKernelCert_of_mem_nonAutCmJ hj_nonAut
    let W₀ : WeierstrassCurve ℚ := shortWeierstrassCurve (cert.A₀ : ℚ) (cert.B₀ : ℚ)
    let _ : W₀.IsElliptic := cert.hEll
    have hW₀_j : W₀.j = j₀ := cert.hj.trans hcert_j
    have hW₀_j_mem : W₀.j ∈ rationalCmJFinset := hW₀_j ▸ hj₀_mem
    let C_E : VariableChange K := shortModelChangeFieldAllCM E
    let A₁ : K := -27 * E.c₄
    let B₁ : K := -54 * E.c₆
    let E₁ : WeierstrassCurve K := shortWeierstrassCurve A₁ B₁
    have hCE : C_E • E = E₁ := shortModelChangeFieldAllCM_smul_eq E
    let _ : E₁.IsElliptic := hCE ▸ inferInstanceAs (C_E • E).IsElliptic
    let A₀_Q : ℚ := (cert.A₀ : ℚ)
    let B₀_Q : ℚ := (cert.B₀ : ℚ)
    let A₀ : K := algebraMap ℚ K A₀_Q
    let B₀ : K := algebraMap ℚ K B₀_Q
    have hA₀_ne : A₀ ≠ 0 := by
      have hQ : A₀_Q ≠ 0 := Int.cast_ne_zero.mpr cert.hA_ne
      exact fun h0 ↦ hQ ((algebraMap ℚ K).injective (h0.trans (map_zero _).symm))
    have hB₀_ne : B₀ ≠ 0 := by
      have hQ : B₀_Q ≠ 0 := Int.cast_ne_zero.mpr cert.hB_ne
      exact fun h0 ↦ hQ ((algebraMap ℚ K).injective (h0.trans (map_zero _).symm))
    have hE₁_j_rat : E₁.j = algebraMap ℚ K j₀ := by
      rw [← j_of_curveEqAllCM hCE, WeierstrassCurve.variableChange_j, hEj]
    have hW₀K_j_rat : (W₀.baseChange K).j = algebraMap ℚ K j₀ := by
      change (W₀.map (algebraMap ℚ K)).j = algebraMap ℚ K j₀
      rw [WeierstrassCurve.map_j, hW₀_j]
    have hE₁_j : E₁.j = (W₀.baseChange K).j := hE₁_j_rat.trans hW₀K_j_rat.symm
    have hE₁_c₄_eq : E₁.c₄ = -48 * A₁ := by
      dsimp [E₁, shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄]
      ring
    have hE₁_Δ_eq : E₁.Δ = -16 * (4 * A₁ ^ 3 + 27 * B₁ ^ 2) := by
      dsimp [E₁, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hW₀K_eq : W₀.baseChange K = shortWeierstrassCurve A₀ B₀ := by
      ext <;> simp [W₀, shortWeierstrassCurve, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, A₀, B₀, A₀_Q, B₀_Q]
    have hW₀K_c₄_eq : (W₀.baseChange K).c₄ = -48 * A₀ := by
      rw [hW₀K_eq]
      dsimp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    have hW₀K_Δ_eq : (W₀.baseChange K).Δ = -16 * (4 * A₀ ^ 3 + 27 * B₀ ^ 2) := by
      rw [hW₀K_eq]
      dsimp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hc4_rel : E₁.c₄ ^ 3 * (W₀.baseChange K).Δ = (W₀.baseChange K).c₄ ^ 3 * E₁.Δ := by
      rw [← j_mul_Δ_eq_c4_cubed_allCM E₁, ← j_mul_Δ_eq_c4_cubed_allCM (W₀.baseChange K), hE₁_j]
      ring
    have hcross : A₀ ^ 3 * B₁ ^ 2 = A₁ ^ 3 * B₀ ^ 2 := by
      have h1 := hc4_rel
      rw [hE₁_c₄_eq, hE₁_Δ_eq, hW₀K_c₄_eq, hW₀K_Δ_eq] at h1
      linear_combination -h1 / 47775744
    have hA₁_ne : A₁ ≠ 0 := by
      intro h0
      have hlhs0 : E₁.c₄ ^ 3 * (W₀.baseChange K).Δ = 0 := by rw [hE₁_c₄_eq, h0]; ring
      rw [hlhs0, hW₀K_c₄_eq] at hc4_rel
      have hrhs_ne : (-48 * A₀) ^ 3 * E₁.Δ ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (by norm_num) hA₀_ne)) E₁.isUnit_Δ.ne_zero
      exact hrhs_ne hc4_rel.symm
    have hB₁_ne : B₁ ≠ 0 := by
      intro h0
      have h0' : A₁ ^ 3 * B₀ ^ 2 = 0 := by rw [← hcross, h0]; ring
      exact mul_ne_zero (pow_ne_zero 3 hA₁_ne) (pow_ne_zero 2 hB₀_ne) h0'
    let d : K := (B₁ * A₀) / (B₀ * A₁)
    have hd_ne : d ≠ 0 :=
      div_ne_zero (mul_ne_zero hB₁_ne hA₀_ne) (mul_ne_zero hB₀_ne hA₁_ne)
    have hd_A : d ^ 2 * A₀ = A₁ := by
      change ((B₁ * A₀) / (B₀ * A₁)) ^ 2 * A₀ = A₁
      field_simp [hA₀_ne, hB₀_ne, hA₁_ne, hB₁_ne]
      linear_combination hcross
    have hd_B : d ^ 3 * B₀ = B₁ := by
      have hstep1 : d ^ 3 * B₀ = d * (d ^ 2 * A₀) * B₀ / A₀ := by field_simp [hA₀_ne]
      rw [hstep1, hd_A]
      change ((B₁ * A₀) / (B₀ * A₁)) * A₁ * B₀ / A₀ = B₁
      field_simp [hA₀_ne, hB₀_ne, hA₁_ne]
    obtain ⟨σ_K⟩ : Nonempty (K →+* ℂ) := NumberField.Embeddings.instNonemptyRingHom K ℂ
    let φ_K : K →ₐ[ℚ] ℂ := σ_K.toRatAlgHom
    let e_K : K ≃ₐ[ℚ] φ_K.fieldRange := AlgEquiv.ofInjectiveField φ_K
    let _ : FiniteDimensional ℚ φ_K.fieldRange := e_K.toLinearEquiv.finiteDimensional
    have hd_alg : IsAlgebraic ℚ (φ_K d) :=
      (Algebra.IsAlgebraic.isAlgebraic d).algHom φ_K
    let d_qb : qbar := ⟨φ_K d, mem_algebraicClosure_iff.mpr hd_alg⟩
    obtain ⟨u_qb, hu_qb⟩ := IsAlgClosed.isSquare d_qb
    have hu_int : IsIntegral ℚ (u_qb : ℂ) :=
      (mem_algebraicClosure_iff.mp u_qb.2).isIntegral
    let F_u : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({(u_qb : ℂ)} : Set ℂ)
    let _ : FiniteDimensional ℚ F_u := IntermediateField.adjoin.finiteDimensional hu_int
    let L_ext : IntermediateField ℚ ℂ := φ_K.fieldRange ⊔ F_u
    let _ : NumberField L_ext := ⟨⟩
    let ι_KL : K →ₐ[ℚ] L_ext :=
      (IntermediateField.inclusion le_sup_left).comp e_K.toAlgHom
    let _ : Algebra K L_ext := ι_KL.toRingHom.toAlgebra
    have hu_mem_L : (u_qb : ℂ) ∈ L_ext :=
      (@le_sup_right (IntermediateField ℚ ℂ) _ φ_K.fieldRange F_u)
        (IntermediateField.mem_adjoin_simple_self ℚ (u_qb : ℂ))
    let u_L : L_ext := ⟨(u_qb : ℂ), hu_mem_L⟩
    have hu_sq : u_L ^ 2 = algebraMap K L_ext d := by
      apply Subtype.ext
      change (u_qb : ℂ) ^ 2 = φ_K d
      rw [sq]; exact (congrArg Subtype.val hu_qb).symm
    have hu_ne : u_L ≠ 0 := by
      intro h0
      have h1 : algebraMap K L_ext d = 0 := by rw [← hu_sq, h0, zero_pow two_ne_zero]
      exact hd_ne ((algebraMap K L_ext).injective (h1.trans (map_zero _).symm))
    let C_tw : VariableChange L_ext := ⟨Units.mk0 u_L⁻¹ (inv_ne_zero hu_ne), 0, 0, 0⟩
    have hC_tw : C_tw • (W₀.baseChange L_ext) = E₁.baseChange L_ext := by
      have hu_inv_val : (↑(C_tw.u⁻¹) : L_ext) = u_L := by
        rw [Units.val_inv_eq_inv_val]; dsimp [C_tw]; exact inv_inv u_L
      have hu4 : u_L ^ 4 * algebraMap ℚ L_ext A₀_Q = algebraMap K L_ext A₁ := by
        have h1 : u_L ^ 4 = (algebraMap K L_ext d) ^ 2 := by
          calc u_L ^ 4 = (u_L ^ 2) ^ 2 := by ring
            _ = (algebraMap K L_ext d) ^ 2 := by rw [hu_sq]
        have hA₀_map : algebraMap ℚ L_ext A₀_Q = algebraMap K L_ext A₀ :=
          (ι_KL.commutes A₀_Q).symm
        rw [h1, hA₀_map, ← map_pow, ← map_mul, hd_A]
      have hu6 : u_L ^ 6 * algebraMap ℚ L_ext B₀_Q = algebraMap K L_ext B₁ := by
        have h1 : u_L ^ 6 = (algebraMap K L_ext d) ^ 3 := by
          calc u_L ^ 6 = (u_L ^ 2) ^ 3 := by ring
            _ = (algebraMap K L_ext d) ^ 3 := by rw [hu_sq]
        have hB₀_map : algebraMap ℚ L_ext B₀_Q = algebraMap K L_ext B₀ :=
          (ι_KL.commutes B₀_Q).symm
        rw [h1, hB₀_map, ← map_pow, ← map_mul, hd_B]
      have hW₀_def : W₀ = shortWeierstrassCurve A₀_Q B₀_Q := rfl
      have hE₁_def : E₁ = shortWeierstrassCurve A₁ B₁ := rfl
      rw [hW₀_def, hE₁_def]
      refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
      · rw [variableChange_a₁, hu_inv_val]
        simp [C_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      · rw [variableChange_a₂, hu_inv_val]
        simp [C_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      · rw [variableChange_a₃, hu_inv_val]
        simp [C_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      · rw [variableChange_a₄, hu_inv_val]
        dsimp [C_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄]
        simp only [map_zero, mul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
        exact hu4
      · rw [variableChange_a₆, hu_inv_val]
        dsimp [C_tw, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
        simp only [map_zero, mul_zero, zero_mul, add_zero, sub_zero,
          zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0)]
        exact hu6
    let P_CE : Fin r → (C_E • E).toAffine.Point :=
      fun i ↦ (variableChangePointEquiv C_E E).symm (P i)
    let φ₁ : E.toAffine.Point ≃+ E₁.toAffine.Point :=
      (variableChangePointEquiv C_E E).symm.trans (pointEquivOfCurveEqAllCM hCE)
    let P₁ : Fin r → E₁.toAffine.Point := fun i ↦ φ₁ (P i)
    have hP₁_indep : LinearIndependent ℤ P₁ := linearIndependent_comp_addEquivAllCM φ₁ hP
    have hreg_E₁ : numberFieldBsdRegulator E₁ P₁ = numberFieldBsdRegulator E P := by
      have hback : (fun i ↦ variableChangePointEquiv C_E E (P_CE i)) = P := by
        ext i; exact (variableChangePointEquiv C_E E).apply_symm_apply (P i)
      calc numberFieldBsdRegulator E₁ P₁
          = numberFieldBsdRegulator (C_E • E) P_CE :=
              (numberFieldBsdRegulator_of_curveEqAllCM hCE P_CE).symm
        _ = numberFieldBsdRegulator E (fun i ↦ variableChangePointEquiv C_E E (P_CE i)) :=
              (numberFieldBsdRegulator_variableChange C_E E P_CE).symm
        _ = numberFieldBsdRegulator E P := by rw [hback]
    let P₁_L : Fin r → (E₁.baseChange L_ext).toAffine.Point :=
      fun i ↦ baseChangePointHom L_ext E₁ (P₁ i)
    have hP₁_L_indep : LinearIndependent ℤ P₁_L :=
      linearIndependent_comp_inj_homAllCM
        (baseChangePointHom L_ext E₁) (baseChangePointHom_injective L_ext E₁) hP₁_indep
    let P_tw : Fin r → (C_tw • (W₀.baseChange L_ext)).toAffine.Point :=
      fun i ↦ pointEquivOfCurveEqAllCM hC_tw.symm (P₁_L i)
    have hP_tw_indep : LinearIndependent ℤ P_tw :=
      linearIndependent_comp_addEquivAllCM (pointEquivOfCurveEqAllCM hC_tw.symm) hP₁_L_indep
    have hAI :=
      rationalCmPeriodPiRegulatorAlgebraicIndependence W₀ hW₀_j_mem (L_ext : Type) C_tw hr
        hP_tw_indep
    have htrans_tw :
        Transcendental ℚ (numberFieldBsdRegulator (C_tw • (W₀.baseChange L_ext)) P_tw) :=
      transcendental_of_ai_allCM hAI 2
    have hreg_tw :
        numberFieldBsdRegulator (C_tw • (W₀.baseChange L_ext)) P_tw =
          (((Module.finrank K L_ext ^ r : ℕ) : ℚ) : ℝ) * numberFieldBsdRegulator E P := by
      rw [← numberFieldBsdRegulator_of_curveEqAllCM hC_tw.symm P₁_L,
        numberFieldBsdRegulator_baseChange E₁ P₁, hreg_E₁]
      push_cast; rfl
    rw [hreg_tw] at htrans_tw
    exact transcendental_of_rat_mul_allCM htrans_tw

public theorem rationalCmCanonicalHeightAndRegulatorTranscendence :
    Claim.rationalCmCanonicalHeightAndRegulatorTranscendence := by
  intro K _ _ _ E _ ⟨j₀, hj₀, hEj⟩
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    have h1 : LinearIndependent ℤ (![P] : Fin 1 → E.toAffine.Point) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i; fin_cases i
      simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero] at hg ⊢
      by_contra hg0
      have hnsmul : (g 0).natAbs • P = 0 := by
        rcases Int.natAbs_eq (g 0) with hpos | hneg
        · have h' : ((g 0).natAbs : ℤ) • P = 0 := hpos ▸ hg
          simpa [natCast_zsmul] using h'
        · have h' : -(((g 0).natAbs : ℤ) • P) = 0 := by rw [← neg_smul, ← hneg]; exact hg
          simpa [natCast_zsmul] using neg_eq_zero.mp h'
      exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨(g 0).natAbs, Int.natAbs_pos.mpr hg0, hnsmul⟩)
    have htr :=
      transcendental_numberFieldBsdRegulator_of_rationalCmJ E hj₀ hEj Nat.one_pos h1
    have hreg1 : numberFieldBsdRegulator E (![P] : Fin 1 → E.toAffine.Point) =
        ((2 : ℚ) : ℝ) * numberFieldNeronTateHeight E P := by
      simp [numberFieldBsdRegulator, numberFieldBsdHeightMatrix, numberFieldNeronTatePairing_self]
    exact transcendental_of_rat_mul_allCM (hreg1 ▸ htr)
  · intro r hr P hP
    exact transcendental_numberFieldBsdRegulator_of_rationalCmJ E hj₀ hEj hr hP
  · intro hrk
    exact transcendental_numberFieldBsdRegulator_of_rationalCmJ E hj₀ hEj hrk
      (exists_basis_modTorsion E).choose_spec.1

/-! ## Private Non-Vacuity Witness on `Aut = {±1}` Rational CM Locus (`j = -3375`, `Δ = -7`)

Verifies non-vacuity of both exported theorems on the explicit `Aut_{K̄}(E) = {±1}` CM curve
`E₋₇,₋₂ : y² = x³ - 140 x + 784` (`j = -3375 ∈ nonAutRationalCmJFinset`, CM by `ℤ[(1 + √-7)/2]`)
over the non-Galois mixed-signature cubic number field `ℚ(∛2)` (`CubicFieldQCbrt2`, signature
`(r₁, r₂) = (1, 1)`), using the non-torsion point `P = (25/4, -99/8)` (`shortDen = 2`). Kept
`private` so `Solution.lean` exports exclusively the two `public theorem` declarations above. -/

private def curveNeg7Twist : WeierstrassCurve ℚ :=
  shortWeierstrassCurve ((-140 : ℤ) : ℚ) ((784 : ℤ) : ℚ)

private instance curveNeg7Twist_isElliptic : curveNeg7Twist.IsElliptic := by
  constructor
  norm_num [curveNeg7Twist, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private theorem curveNeg7Twist_j_mem_nonAut :
    curveNeg7Twist.j ∈ nonAutRationalCmJFinset := by
  have hj : curveNeg7Twist.j = -3375 := by
    norm_num [curveNeg7Twist, shortWeierstrassCurve, WeierstrassCurve.j, WeierstrassCurve.c₄,
      WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
  rw [hj]
  decide

private def curveNeg7TwistRatPt : curveNeg7Twist.toAffine.Point :=
  Point.some (25 / 4) (-99 / 8)
    ((curveNeg7Twist.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, curveNeg7Twist, shortWeierstrassCurve]))

private theorem curveNeg7TwistRatPt_not_isOfFinAddOrder :
    ¬ IsOfFinAddOrder curveNeg7TwistRatPt := by
  let _ : (shortWeierstrassCurve ((-140 : ℤ) : ℚ) ((784 : ℤ) : ℚ)).IsElliptic :=
    curveNeg7Twist_isElliptic
  exact not_isOfFinAddOrder_of_two_dvd_shortDen (-140) 784 curveNeg7TwistRatPt (by
    have hd : shortDen (-140) 784 curveNeg7TwistRatPt = 2 := by
      dsimp [shortDen, curveNeg7TwistRatPt]; norm_num
    rw [hd])

private def curveNeg7TwistCubicPt :
    (curveNeg7Twist.baseChange CubicFieldQCbrt2).toAffine.Point :=
  baseChangePointHom CubicFieldQCbrt2 curveNeg7Twist curveNeg7TwistRatPt

private theorem curveNeg7TwistCubicPt_not_isOfFinAddOrder :
    ¬ IsOfFinAddOrder curveNeg7TwistCubicPt := by
  intro hfin
  obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  refine curveNeg7TwistRatPt_not_isOfFinAddOrder
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
  apply baseChangePointHom_injective CubicFieldQCbrt2 curveNeg7Twist
  rw [map_nsmul]
  exact hn0.trans (map_zero _).symm

private theorem nonvacuity_aut_pm1_neg7_cubicField :
    (∃ (P_tup : Fin 1 → ((1 : VariableChange CubicFieldQCbrt2) •
        (curveNeg7Twist.baseChange CubicFieldQCbrt2)).toAffine.Point),
      LinearIndependent ℤ P_tup ∧
      AlgebraicIndependent ℚ
        ![(realGaugeMeasure (curveNeg7Twist.map (algebraMap ℚ ℝ)) Set.univ).toReal,
          Real.pi,
          numberFieldBsdRegulator
            ((1 : VariableChange CubicFieldQCbrt2) •
              (curveNeg7Twist.baseChange CubicFieldQCbrt2)) P_tup]) ∧
    Transcendental ℚ
      (numberFieldNeronTateHeight (curveNeg7Twist.baseChange CubicFieldQCbrt2)
        curveNeg7TwistCubicPt) ∧
    Transcendental ℚ
      (mordellWeilRegulator (curveNeg7Twist.baseChange CubicFieldQCbrt2)) := by
  have hj_mem : curveNeg7Twist.j ∈ rationalCmJFinset :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem curveNeg7Twist_j_mem_nonAut)
  let eqv1 := variableChangePointEquiv (1 : VariableChange CubicFieldQCbrt2)
    (curveNeg7Twist.baseChange CubicFieldQCbrt2)
  let Q₀ := eqv1.symm curveNeg7TwistCubicPt
  have hQ₀_inf : ¬ IsOfFinAddOrder Q₀ := by
    intro hfin
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    refine curveNeg7TwistCubicPt_not_isOfFinAddOrder
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
    have hmap := congrArg eqv1 hn0
    rw [map_nsmul, eqv1.apply_symm_apply, map_zero] at hmap
    exact hmap
  have hQ₀_li : LinearIndependent ℤ (![Q₀] : Fin 1 → _) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i; fin_cases i
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero] at hg ⊢
    by_contra hg0
    have hnsmul : (g 0).natAbs • Q₀ = 0 := by
      rcases Int.natAbs_eq (g 0) with hpos | hneg
      · have h' : ((g 0).natAbs : ℤ) • Q₀ = 0 := hpos ▸ hg
        simpa [natCast_zsmul] using h'
      · have h' : -(((g 0).natAbs : ℤ) • Q₀) = 0 := by rw [← neg_smul, ← hneg]; exact hg
        simpa [natCast_zsmul] using neg_eq_zero.mp h'
    exact hQ₀_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨(g 0).natAbs, Int.natAbs_pos.mpr hg0, hnsmul⟩)
  have hE_j : ∃ j₀ ∈ rationalCmJFinset,
      (curveNeg7Twist.baseChange CubicFieldQCbrt2).j = algebraMap ℚ CubicFieldQCbrt2 j₀ := by
    refine ⟨curveNeg7Twist.j, hj_mem, ?_⟩
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_j]
  have hcl := rationalCmCanonicalHeightAndRegulatorTranscendence
    CubicFieldQCbrt2 (curveNeg7Twist.baseChange CubicFieldQCbrt2) hE_j
  exact ⟨⟨![Q₀], hQ₀_li,
      rationalCmPeriodPiRegulatorAlgebraicIndependence curveNeg7Twist hj_mem
        CubicFieldQCbrt2 (1 : VariableChange CubicFieldQCbrt2) Nat.one_pos hQ₀_li⟩,
    hcl.1 curveNeg7TwistCubicPt curveNeg7TwistCubicPt_not_isOfFinAddOrder,
    hcl.2.2 (finrank_point_pos_of_not_isOfFinAddOrder _
      curveNeg7TwistCubicPt_not_isOfFinAddOrder)⟩

end TruthMines.Results.AllRationalCmBsdRegulator
