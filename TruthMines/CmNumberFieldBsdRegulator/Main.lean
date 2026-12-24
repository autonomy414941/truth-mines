module

public import TruthMines.CmNumberFieldBsdRegulator.CmOrbitBasisAndBashmakovSah
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.NumberField.ProductFormula
import TruthMines.Core.NumberTheory.Transcendence.Drive.Closure

/-!
# Multi-Place Period–Regulator Algebraic Independence and Canonical Height Transcendence for `j ∈ {0, 1728}` CM Curves Over Number Fields

Establishes unconditional 3-tuple period–regulator algebraic independence and canonical-height /
BSD-regulator transcendence across arbitrary algebraic number fields `K` (`[Field K] [NumberField K]`,
arbitrary signature `(r₁, r₂)`) on the complete `Aut_{K̄}(E) ≠ {±1}` CM locus `j ∈ {0, 1728}`
(all sextic-twist Mordell curves `y² = x³ + d` and all quartic-twist Gauss/congruent-number curves
`y² = x³ + d x`):

1. **3-Tuple Multi-Place CM Period–Regulator Algebraic Independence
   (`algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange`,
   `algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm`,
   `algebraicIndependent_realPeriod_pi_mordellWeilRegulator_cm`)**:
   For every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) with
   `W.j = 0 ∨ W.j = 1728`, every number field `K`, every `K`-rational coordinate change
   `C : VariableChange K`, and every `ℤ`-linearly independent `r`-tuple
   `P : Fin r → (C • (W.baseChange K)).toAffine.Point` (`0 < r`),
   `AlgebraicIndependent ℚ ![realPeriod W, Real.pi, numberFieldBsdRegulator (C • (W.baseChange K)) P]`
   (and hence also `![realPeriod W, Real.pi, mordellWeilRegulator (C • (W.baseChange K))]` whenever
   `0 < Module.finrank ℤ (C • (W.baseChange K)).toAffine.Point`). Informally, since `τ` lies in
   `ℚ(√-3)` or `ℚ(i)` on these CM curves, `(complexPeriod W)²` is a rational multiple of
   `(realPeriod W)⁴`, so 3-tuple independence cannot be enlarged by `complexPeriod W`.
2. **Canonical Height and BSD Regulator Transcendence on `j(E) ∈ {0, 1728}` Over Arbitrary Number
   Fields (`transcendental_numberFieldBsdRegulator_of_j_zero_or_1728`,
   `transcendental_mordellWeilRegulator_of_j_zero_or_1728`,
   `transcendental_numberFieldNeronTateHeight_of_j_zero_or_1728`)**:
   Resolves J. H. Silverman's canonical-height transcendence conjecture (MathOverflow #56331, 2011
   discussion / December 2013 conjecture) and the elliptic-regulator transcendence question posed on
   MathOverflow #291723 (`user19475`, 2018) on the `j ∈ {0, 1728}` locus across all number fields:
   for every number field `K` and every `K`-curve `E : WeierstrassCurve K` (`[E.IsElliptic]`) with
   `E.j = 0 ∨ E.j = 1728` (including intrinsic `K`-sextic and `K`-quartic twists that do not descend
   to quadratic twists of any rational curve), `numberFieldBsdRegulator E P` is transcendental over
   `ℚ` for every nonempty `ℤ`-linearly independent tuple `P : Fin r → E.toAffine.Point` (`0 < r`),
   `mordellWeilRegulator E` is transcendental over `ℚ` whenever
   `0 < Module.finrank ℤ E.toAffine.Point`, and `numberFieldNeronTateHeight E P` is transcendental
   over `ℚ` for every non-torsion point `P : E.toAffine.Point` (`¬ IsOfFinAddOrder P`).
-/

@[expose] public section

noncomputable section

open Complex Matrix MvPolynomial WeierstrassCurve WeierstrassCurve.Affine NumberField
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Transcendence.Curves
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods
open TruthMines.NumberFieldBsdRegulatorAndPeriods
open scoped Matrix BigOperators Polynomial

namespace TruthMines.CmNumberFieldBsdRegulator

/-! ## Section 1: 3-Tuple Multi-Place CM Period–Regulator Independence on Short Integral Models -/

section ThreeTupleCmShortIntegral

private theorem mapShortPointRingHom_id_cm
    {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (A B : ℤ) (P : (shortWeierstrassCurve (A : F) (B : F)).toAffine.Point) :
    mapShortPointRingHom A B (RingHom.id F) P = P := by
  cases P with
  | zero => exact mapShortPointRingHom_zero A B _
  | @some x y hns => exact mapShortPointRingHom_some A B (RingHom.id F) x y hns

private theorem mapShortPointRingHom_comp_cm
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
/-- **3-Tuple Multi-Place Period–Regulator Algebraic Independence on Short Integral CM Models**:
For any Galois number field `L : IntermediateField ℚ ℂ` containing `I` and `ω₃`, any short integral
CM Weierstrass curve `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` (`A = 0` for `j = 0`, `B = 0` for
`j = 1728`), and any `ℤ`-linearly independent `r`-tuple `P₀ : Fin r → E_L.toAffine.Point` (`0 < r`),
`![realPeriod E, Real.pi, numberFieldBsdRegulator E_L P₀]` is algebraically independent over `ℚ`. -/
theorem algebraicIndependent_cm_shortIntegral_periods_and_regulator
    (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    (hI_L : I ∈ L) {ω₃ : L} (hω₃ : ω₃ ^ 2 + ω₃ + 1 = 0)
    (isJ0 : Bool) (A B : ℤ) [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hAB : cmShortCond isJ0 A B)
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
  let φ_L := cmEndoEquiv isJ0 hAB (cmZeta_quad isJ0 hI_L hω₃)
  let φ_qb := cmQbarEndo isJ0 hI_L hω₃ hAB
  let σ₀_emb : L →+* ℂ := algebraMap L ℂ
  have hgalAut_id : (galAutOfEmb L σ₀_emb).toRingHom = RingHom.id L := by
    refine RingHom.ext fun x ↦ ?_
    exact (algebraMap L ℂ).injective (algebraMap_galAutOfEmb L σ₀_emb x)
  -- Step 1: Base 2-tuple independence `![realPeriod E, π]` and real-`q` Tate uniformization:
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
  -- Step 2: `F_CM`-orbit greedy basis `B_pts` and Cartan-field Bashmakov–Sah isolation:
  obtain ⟨M_clear, hM_ge1, hQ_indep, hQ_bad, R_CM, hR_pos, B_pts, cCoeff, dCoeff,
      hB_double, hc00_ne0, hd00_eq0, hQ_decomp⟩ :=
    exists_cm_galois_orbit_free_basis_and_bad_clearing L hI_L hω₃ isJ0 hAB hr hP₀
  let Q : Fin r → E_L.toAffine.Point := fun i ↦ M_clear • P₀ i
  have hB_inf : ∀ a : Fin R_CM, ¬ IsOfFinAddOrder (B_pts a) := by
    intro a hfin
    obtain ⟨k, hk_pos, hk0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    let g_a : Fin R_CM ⊕ Fin R_CM → ℤ := Pi.single (.inl a) (k : ℤ)
    have hsum : ∑ s : Fin R_CM ⊕ Fin R_CM, g_a s • cmDouble φ_L B_pts s = 0 := by
      rw [Finset.sum_eq_single (.inl a)
        (fun s _ hsa ↦ by simp [g_a, Pi.single_eq_of_ne hsa])
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simpa [g_a, cmDouble, natCast_zsmul] using hk0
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
    exists_cm_bashmakov_sah_heisenberg_elements_nf L hI_L hω₃ isJ0 hAB hω₁ τ hA_τ hB_τ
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
  -- Step 3: Multi-embedding Heisenberg commutator `γ_heis ^ m` and Hermitian outer-product determinant:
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
        ∑ a : Fin R_CM, (c_s s σ a • B_pts a + d_s s σ a • φ_L (B_pts a)) := by
    rintro (i | ij) σ
    · exact hQ_decomp σ i
    · have h1 := hQ_decomp σ ij.1.1
      have h2 := hQ_decomp σ ij.1.2
      change mapShortPointRingHom A B (galAutOfEmb L σ).toRingHom (Q ij.1.1 + Q ij.1.2) = _
      rw [map_add, h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [c_s, d_s]
      rw [add_zsmul, add_zsmul]
      abel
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
      rwa [hgalAut_id, mapShortPointRingHom_id_cm] at h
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
    exact mapShortPointRingHom_comp_cm A B (galAutOfEmb L σ).toRingHom (algebraMap L ℂ) (ptOf s)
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
  -- Levelwise CM Kummer action and symplectic norm scaling:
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
        (c_s s σ a • (D_basis a).divPt M_n + d_s s σ a • φ_qb ((D_basis a).divPt M_n))
    have hT_lin_mem : T_lin ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) M_n := by
      change M_n • T_lin = 0
      have h1 : M_n • (D_s s σ).divPt M_n =
          M_n • ∑ a : Fin R_CM,
            (c_s s σ a • (D_basis a).divPt M_n + d_s s σ a • φ_qb ((D_basis a).divPt M_n)) := by
        rw [(D_s s σ).nsmul_divPt (m := M_n), hpt_decomp s σ, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_add, nsmul_add, map_zsmul, map_zsmul,
          ← (D_basis a).nsmul_divPt (m := M_n), smul_comm M_n (c_s s σ a),
          toQbarPointNF_cmEndoEquiv isJ0 hI_L hω₃ hAB (B_pts a),
          ← (D_basis a).nsmul_divPt (m := M_n), map_nsmul φ_qb, smul_comm M_n (d_s s σ a)]
      have hsp : (D_s s σ).divPt M_n = T_lin +
          ∑ a : Fin R_CM,
            (c_s s σ a • (D_basis a).divPt M_n + d_s s σ a • φ_qb ((D_basis a).divPt M_n)) := by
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
          c_s s σ a₀ • (Ψ_an n u_0).1 + d_s s σ a₀ • φ_qb (Ψ_an n u_0).1 := by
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
              (c_s s σ a • (D_basis a).divPt M_n + d_s s σ a • φ_qb ((D_basis a).divPt M_n))) =
          (∑ a : Fin R_CM,
            (c_s s σ a • (D_basis a).divPt M_n + d_s s σ a • φ_qb ((D_basis a).divPt M_n))) +
            (Ψ_an n (K_n.mulVec u_0)).1 := by
      rw [map_sum, hKn_pt]
      have hterm : ∀ a : Fin R_CM,
          Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom
              (c_s s σ a • (D_basis a).divPt M_n + d_s s σ a • φ_qb ((D_basis a).divPt M_n)) =
            (c_s s σ a • (D_basis a).divPt M_n + d_s s σ a • φ_qb ((D_basis a).divPt M_n)) +
              if a = a₀ then
                c_s s σ a₀ • (Ψ_an n u_0).1 + d_s s σ a₀ • φ_qb (Ψ_an n u_0).1
              else 0 := by
        intro a
        rw [map_add, map_zsmul, map_zsmul, point_map_cmQbarEndo isJ0 hI_L hω₃ hAB τ_g]
        by_cases ha : a = a₀
        · subst ha
          change c_s s σ a₀ • Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n) +
            d_s s σ a₀ • φ_qb (Point.map (W' := E.toAffine) (τ_g : GQ).toAlgHom (D₀.divPt M_n)) = _
          rw [hu0_shift, map_add φ_qb, smul_add, smul_add, ite_eq_left rfl]
          abel
        · have ha_val : a.1 ≠ 0 := fun h0 ↦ ha (Fin.ext h0)
          rw [hfix_ne n a ha_val, ite_eq_right ha, add_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a₀]
      simp
    have hs_decomp : (D_s s σ).divPt M_n =
        (∑ a : Fin R_CM,
          (c_s s σ a • (D_basis a).divPt M_n + d_s s σ a • φ_qb ((D_basis a).divPt M_n))) +
          T_lin := by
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
    dsimp only
    rw [hw_eq]
    exact hs_kum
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
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have h4_ne0 : (4 : ZMod ℓ) ≠ 0 := by
      intro hz
      have hnat : ((4 : ℕ) : ZMod ℓ) = 0 := by simpa using hz
      have hdvd : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 ℓ).mp hnat
      have hle : ℓ ≤ 4 := Nat.le_of_dvd (by omega) hdvd
      omega
    intro hzero
    rw [hzero, map_zero] at hmod4
    exact h4_ne0 hmod4.symm
  let cmNormZ (u v : ℤ) : ℤ := u ^ 2 + cmTrace isJ0 * u * v + v ^ 2
  let Δ_heis (s : Idx) (σ : L →+* ℂ) : ℤ_[ℓ] :=
    (EF_s s σ).GHom hI_L ℓ τ₁ 0 3 * (EF_s s σ).GHom hI_L ℓ τ₀ 1 3 -
      (EF_s s σ).GHom hI_L ℓ τ₁ 1 3 * (EF_s s σ).GHom hI_L ℓ τ₀ 0 3
  have hΔ_heis_eq : ∀ (s : Idx) (σ : L →+* ℂ),
      Δ_heis s σ = (cmNormZ (c_s s σ a₀) (d_s s σ a₀) : ℤ_[ℓ]) * Δ_base := by
    intro s σ
    refine padicInt_ext_of_toZModEllLvl fun n ↦ ?_
    obtain ⟨hu1, hv1⟩ :=
      hkum_cm_mod τ₁ (fun m ↦ (hfix m).1) (fun m a ha ↦ (hfix_ne0 m a ha).1) s σ n
    obtain ⟨hu0, hv0⟩ :=
      hkum_cm_mod τ₀ (fun m ↦ (hfix m).2) (fun m a ha ↦ (hfix_ne0 m a ha).2) s σ n
    dsimp -zeta only [Δ_heis, Δ_base, cmNormZ]
    rw [map_sub, map_mul, map_mul, hu1, hv1, hu0, hv0,
      mat2_symp_det_mulVec,
      cmMat_det_of_trace_det (cmTrace isJ0) (hJ_tr_det n).1 (hJ_tr_det n).2,
      map_mul, map_sub, map_mul, map_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_intCast]
    push_cast
    rfl
  -- Combined `Drive.Vertex.sigma` across `V₀`, `(EF_s s σ)`, and `V_gm s`:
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
    intro m s σ
    rw [hY_ell_gal m s σ 2 3, ite_eq_left ⟨rfl, rfl⟩]
  have hY_ell_gal_ne : ∀ (m : ℕ) (s : Idx) (σ : L →+* ℂ) (a b : Fin 4),
      ¬ (a = 2 ∧ b = 3) →
      aeval (evalGal m) (Y_ell s σ a b) = (D_s s σ).periodMat a b := by
    intro m s σ a b hnot
    rw [hY_ell_gal m s σ a b, ite_eq_right hnot, add_zero]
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
    dsimp only [Ω_NF_poly, Ω_NF]
    rw [map_mul, map_mul, aeval_C, map_ofNat, hΩ_im_P, hY₀_P 0 0]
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
            ∑ σ : L →+* ℂ, ((cmNormZ (c_s s σ a₀) (d_s s σ a₀) : ℤ) : ℂ)) := by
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
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      ring
    have hrhs :
        Ω_im_val * ∑ σ : L →+* ℂ,
          (2 * (D_s s σ).periodMat 0 0 *
            ((2 * Real.pi * I) * e_ℓ (4 * (m : ℤ_[ℓ]) * Δ_heis s σ))) =
        Ω_NF * ((m : ℂ) * ((2 * Real.pi * I) * e_ℓ Δ_base) *
          ∑ σ : L →+* ℂ, ((cmNormZ (c_s s σ a₀) (d_s s σ a₀) : ℤ) : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have h00_σ : (D_s s σ).periodMat 0 0 = D₀.periodMat 0 0 :=
        (D_s s σ).hγ₁_inv.trans hD₀_00.symm
      rw [h00_σ, hΔ_heis_eq s σ]
      have he_map : e_ℓ (4 * (m : ℤ_[ℓ]) *
          ((cmNormZ (c_s s σ a₀) (d_s s σ a₀) : ℤ_[ℓ]) * Δ_base)) =
          4 * (m : ℂ) * (((cmNormZ (c_s s σ a₀) (d_s s σ a₀) : ℤ) : ℂ) * e_ℓ Δ_base) := by
        simp only [map_mul, map_ofNat, map_natCast, map_intCast]
      rw [he_map]
      dsimp [Ω_NF]; ring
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
  -- Real Hermitian trace outer-product sum `B_outer` over `(L →+* ℂ) × Bool`:
  let w_cm (p : (L →+* ℂ) × Bool) (i : Fin r) : ℝ :=
    if isJ0 then
      if p.2 then (Real.sqrt 3 / 2) * (dCoeff p.1 i a₀ : ℝ)
      else (cCoeff p.1 i a₀ : ℝ) - (1 / 2 : ℝ) * (dCoeff p.1 i a₀ : ℝ)
    else
      if p.2 then (dCoeff p.1 i a₀ : ℝ)
      else (cCoeff p.1 i a₀ : ℝ)
  let B_outer : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i j ↦
      ∑ p ∈ (Finset.univ : Finset ((L →+* ℂ) × Bool)), w_cm p i * w_cm p j
  have hs3_sq_C : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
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
      ((cmNormZ (cCoeff σ i a₀ + cCoeff σ j a₀) (dCoeff σ i a₀ + dCoeff σ j a₀) : ℤ) : ℂ) -
        ((cmNormZ (cCoeff σ i a₀) (dCoeff σ i a₀) : ℤ) : ℂ) -
        ((cmNormZ (cCoeff σ j a₀) (dCoeff σ j a₀) : ℤ) : ℂ) =
      2 * ((w_cm (σ, false) i : ℂ) * (w_cm (σ, false) j : ℂ) +
        (w_cm (σ, true) i : ℂ) * (w_cm (σ, true) j : ℂ)) := by
    intro σ i j
    cases isJ0
    · dsimp [cmNormZ, cmTrace, w_cm]
      push_cast; ring
    · dsimp [cmNormZ, cmTrace, w_cm]
      push_cast
      linear_combination -(1 / 2 : ℂ) * (dCoeff σ i a₀ : ℂ) * (dCoeff σ j a₀ : ℂ) * hs3_sq_C
  have hw_self : ∀ (σ : L →+* ℂ) (i : Fin r),
      ((cmNormZ (cCoeff σ i a₀) (dCoeff σ i a₀) : ℤ) : ℂ) =
        (w_cm (σ, false) i : ℂ) * (w_cm (σ, false) i : ℂ) +
          (w_cm (σ, true) i : ℂ) * (w_cm (σ, true) i : ℂ) := by
    intro σ i
    cases isJ0
    · dsimp [cmNormZ, cmTrace, w_cm]
      push_cast; ring
    · dsimp [cmNormZ, cmTrace, w_cm]
      push_cast
      linear_combination -(1 / 4 : ℂ) * (dCoeff σ i a₀ : ℂ) ^ 2 * hs3_sq_C
  let κ_slope : ℂ := 2 * (2 * Real.pi * I) * e_ℓ Δ_base
  have hκ_slope_ne : κ_slope ≠ 0 := by
    have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heΔ_ne : e_ℓ Δ_base ≠ 0 := by
      intro h0
      apply hΔ_base_ne0
      apply stdEmbInt_injective ℓ
      rw [h0, map_zero]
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
          (∑ σ : L →+* ℂ, ((cmNormZ (c_s (.inr ⟨(i, j), hlt⟩) σ a₀)
              (d_s (.inr ⟨(i, j), hlt⟩) σ a₀) : ℤ) : ℂ)) -
            (∑ σ : L →+* ℂ, ((cmNormZ (c_s (.inl i) σ a₀) (d_s (.inl i) σ a₀) : ℤ) : ℂ)) -
            (∑ σ : L →+* ℂ, ((cmNormZ (c_s (.inl j) σ a₀) (d_s (.inl j) σ a₀) : ℤ) : ℂ)) =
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
          (∑ σ : L →+* ℂ, ((cmNormZ (c_s (.inr ⟨(j, i), hgt⟩) σ a₀)
              (d_s (.inr ⟨(j, i), hgt⟩) σ a₀) : ℤ) : ℂ)) -
            (∑ σ : L →+* ℂ, ((cmNormZ (c_s (.inl j) σ a₀) (d_s (.inl j) σ a₀) : ℤ) : ℂ)) -
            (∑ σ : L →+* ℂ, ((cmNormZ (c_s (.inl i) σ a₀) (d_s (.inl i) σ a₀) : ℤ) : ℂ)) =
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
          (∑ σ : L →+* ℂ, ((cmNormZ (c_s (.inl i) σ a₀) (d_s (.inl i) σ a₀) : ℤ) : ℂ)) =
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
    cases isJ0
    · dsimp [w_cm, σ₀_emb, a₀] at h1
      exact Int.cast_eq_zero.mp h1
    · dsimp [w_cm, σ₀_emb, a₀] at h1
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
      congr 1
      dsimp [P_mat, evZ]
      simp [one_mul, mul_comm ((m : ℂ) * κ_slope)]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    congr 1
    exact (RingHom.map_det evZ P_mat).symm
  let P_real_tot : MvPolynomial (ι_tot × ι_tot) L :=
    C (c_real : L) * Y₀ 0 0
  let P_pi_tot : MvPolynomial (ι_tot × ι_tot) L :=
    C (-(2⁻¹ : L) * ⟨I, hI_L⟩) * Y₀ 2 2
  obtain ⟨S_tot, hS_tot_0, hS_tot_1⟩ :
      ∃ S : Fin 2 → MvPolynomial (ι_tot × ι_tot) L,
        S 0 = P_real_tot ∧ S 1 = P_pi_tot :=
    ⟨fun j ↦ if j = 0 then P_real_tot else P_pi_tot, rfl, rfl⟩
  have heval_real : ∀ ev : ι_tot × ι_tot → ℂ,
      aeval ev (Y₀ 0 0) = D₀.periodMat 0 0 →
      aeval ev P_real_tot = (realPeriod E : ℂ) := by
    intro ev h00
    dsimp only [P_real_tot]
    rw [map_mul, aeval_C, h00, hD₀_00, hreal_per_c]
    push_cast; simp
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
    ext i
    fin_cases i
    · simp [c_vec]
    · simp [c_vec]
    · dsimp [c_vec, q_inv]
      rw [hreg_Q_scale]
      have hM_ne : ((M_clear : ℝ) ^ (2 * r)) ≠ 0 :=
        pow_ne_zero (2 * r) (Nat.cast_ne_zero.mpr (by omega))
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]
  rwa [htarget_eq] at hscaled

end ThreeTupleCmShortIntegral

/-! ## Section 2: General `K`-Rational Models, Mordell–Weil Regulator, and Silverman's Height Transcendence -/

section GeneralModelsAndSilvermanTranscendence

private def pointEquivOfCurveEqCM {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

private theorem numberFieldBsdRegulator_of_curveEqCM
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} [h₁ : W₁.IsElliptic] [h₂ : W₂.IsElliptic]
    (h : W₁ = W₂) {r : ℕ} (Q : Fin r → W₁.toAffine.Point) :
    numberFieldBsdRegulator W₁ Q =
      numberFieldBsdRegulator W₂ (fun i ↦ pointEquivOfCurveEqCM h (Q i)) := by
  subst h
  obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
  rfl

private theorem linearIndependent_comp_addEquivCM
    {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] {ι : Type*} [Fintype ι]
    (φ : G₁ ≃+ G₂) {v : ι → G₁} (hv : LinearIndependent ℤ v) :
    LinearIndependent ℤ (fun i ↦ φ (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  refine Fintype.linearIndependent_iff.mp hv c ?_ i
  apply φ.injective
  rw [map_sum, map_zero]
  simpa only [map_zsmul] using hc

private theorem linearIndependent_comp_inj_homCM
    {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] {ι : Type*} [Fintype ι]
    (φ : G₁ →+ G₂) (hφ : Function.Injective φ) {v : ι → G₁} (hv : LinearIndependent ℤ v) :
    LinearIndependent ℤ (fun i ↦ φ (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  refine Fintype.linearIndependent_iff.mp hv c ?_ i
  apply hφ
  rw [map_sum, map_zero]
  simpa only [map_zsmul] using hc

private theorem j_mul_Δ_eq_c4_cubed {F : Type*} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] : W.j * W.Δ = W.c₄ ^ 3 := by
  rw [WeierstrassCurve.j, mul_comm, ← mul_assoc]
  have hinv : W.Δ * (↑(W.Δ'⁻¹) : F) = 1 := by
    rw [← WeierstrassCurve.coe_Δ', Units.val_inv_eq_inv_val]
    exact mul_inv_cancel₀ W.isUnit_Δ.ne_zero
  rw [hinv, one_mul]

private theorem j_of_curveEqCM {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}
    [h₁ : W₁.IsElliptic] [h₂ : W₂.IsElliptic] (h : W₁ = W₂) :
    W₁.j = W₂.j := by
  subst h
  obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
  rfl

private theorem shortWeierstrass_A_or_B_eq_zero_of_j {F : Type*} [Field F] [CharZero F]
    {A B : F} [hEll : (shortWeierstrassCurve A B).IsElliptic] :
    ((shortWeierstrassCurve A B).j = 0 → A = 0) ∧
    ((shortWeierstrassCurve A B).j = 1728 → B = 0) := by
  let W := shortWeierstrassCurve A B
  have hc4 : W.c₄ = -48 * A := by
    dsimp [W, shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hΔ : W.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    dsimp [W, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hjΔ := j_mul_Δ_eq_c4_cubed W
  refine ⟨?_, ?_⟩
  · intro hj0
    rw [hj0, zero_mul, hc4] at hjΔ
    have hc0 : -48 * A = 0 := eq_zero_of_pow_eq_zero hjΔ.symm
    exact (mul_eq_zero.mp hc0).resolve_left (by norm_num)
  · intro hj1728
    rw [hj1728, hΔ, hc4] at hjΔ
    have hB2 : (-746496 : F) * B ^ 2 = 0 := by linear_combination hjΔ
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hB2).resolve_left (by norm_num))

/-- **3-Tuple Multi-Place Period–Regulator Algebraic Independence Across Arbitrary Number Fields
and Arbitrary `K`-Rational Models on `j(W) ∈ {0, 1728}`**:

For every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) with
`W.j = 0 ∨ W.j = 1728`, every algebraic number field `K` (`[Field K] [NumberField K]`, arbitrary
signature `(r₁, r₂)`), every `K`-rational coordinate change `C : VariableChange K`, and every
`ℤ`-linearly independent `r`-tuple `P : Fin r → (C • (W.baseChange K)).toAffine.Point` (`0 < r`),
`![realPeriod W, Real.pi, numberFieldBsdRegulator (C • (W.baseChange K)) P]` is algebraically
independent over `ℚ`. -/
theorem algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hWj : W.j = 0 ∨ W.j = 1728)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    (C : VariableChange K)
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → (C • (W.baseChange K)).toAffine.Point}
    (hP : LinearIndependent ℤ P) :
    AlgebraicIndependent ℚ
      ![realPeriod W,
        Real.pi,
        numberFieldBsdRegulator (C • (W.baseChange K)) P] := by
  let P_WK : Fin r → (W.baseChange K).toAffine.Point :=
    fun i ↦ variableChangePointEquiv C (W.baseChange K) (P i)
  have hP_WK_indep : LinearIndependent ℤ P_WK :=
    linearIndependent_comp_addEquivCM (variableChangePointEquiv C (W.baseChange K)) hP
  have hreg_C : numberFieldBsdRegulator (W.baseChange K) P_WK =
      numberFieldBsdRegulator (C • (W.baseChange K)) P :=
    numberFieldBsdRegulator_variableChange C (W.baseChange K) P
  let C₀ : VariableChange ℚ := shortIntegralChange W
  let A : ℤ := shortIntegralA W
  let B : ℤ := shortIntegralB W
  let E₀ : WeierstrassCurve ℚ := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq₀ : C₀ • W = E₀ := shortIntegralChange_smul_eq W
  let _ : E₀.IsElliptic := shortIntegralModel_isElliptic W
  have hE₀_j : E₀.j = W.j := shortIntegralModel_j W
  obtain ⟨isJ0, hAB⟩ : ∃ isJ0 : Bool, cmShortCond isJ0 A B := by
    rcases hWj with hj0 | hj1728
    · refine ⟨true, ?_⟩
      have hA_q : (A : ℚ) = 0 := (shortWeierstrass_A_or_B_eq_zero_of_j).1 (hE₀_j.trans hj0)
      exact Int.cast_eq_zero.mp hA_q
    · refine ⟨false, ?_⟩
      have hB_q : (B : ℚ) = 0 := (shortWeierstrass_A_or_B_eq_zero_of_j).2 (hE₀_j.trans hj1728)
      exact Int.cast_eq_zero.mp hB_q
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
    (variableChangePointEquiv C₀_K (W.baseChange K)).symm.trans (pointEquivOfCurveEqCM hEq₀_K)
  let P_EK : Fin r → (E₀.baseChange K).toAffine.Point := fun i ↦ φ_EK (P_WK i)
  have hP_EK_indep : LinearIndependent ℤ P_EK :=
    linearIndependent_comp_addEquivCM φ_EK hP_WK_indep
  have hreg_E₀K : numberFieldBsdRegulator (E₀.baseChange K) P_EK =
      numberFieldBsdRegulator (W.baseChange K) P_WK := by
    have hback : (fun i ↦ variableChangePointEquiv C₀_K (W.baseChange K) (P_C₀K i)) = P_WK := by
      ext i; exact (variableChangePointEquiv C₀_K (W.baseChange K)).apply_symm_apply (P_WK i)
    calc numberFieldBsdRegulator (E₀.baseChange K) P_EK
        = numberFieldBsdRegulator (C₀_K • (W.baseChange K)) P_C₀K :=
            (numberFieldBsdRegulator_of_curveEqCM hEq₀_K P_C₀K).symm
      _ = numberFieldBsdRegulator (W.baseChange K)
            (fun i ↦ variableChangePointEquiv C₀_K (W.baseChange K) (P_C₀K i)) :=
            (numberFieldBsdRegulator_variableChange C₀_K (W.baseChange K) P_C₀K).symm
      _ = numberFieldBsdRegulator (W.baseChange K) P_WK := by rw [hback]
  obtain ⟨L, hL_nf, hL_gal, hI_L, ⟨ω₃, hω₃⟩, ⟨ι_KL⟩⟩ :=
    exists_galois_closure_with_I_and_omega3 K
  let _ : NumberField L := hL_nf
  let _ : IsGalois ℚ L := hL_gal
  let _ : Algebra K L := ι_KL.toRingHom.toAlgebra
  let P_EKL : Fin r → ((E₀.baseChange K).baseChange L).toAffine.Point :=
    fun i ↦ baseChangePointHom L (E₀.baseChange K) (P_EK i)
  have hP_EKL_indep : LinearIndependent ℤ P_EKL :=
    linearIndependent_comp_inj_homCM
      (baseChangePointHom L (E₀.baseChange K))
      (baseChangePointHom_injective L (E₀.baseChange K)) hP_EK_indep
  have hreg_base : numberFieldBsdRegulator ((E₀.baseChange K).baseChange L) P_EKL =
      ((Module.finrank K L : ℝ) ^ r) * numberFieldBsdRegulator (E₀.baseChange K) P_EK :=
    numberFieldBsdRegulator_baseChange (E₀.baseChange K) P_EK
  let E_L : WeierstrassCurve L := shortWeierstrassCurve (A : L) (B : L)
  have hEq_EL : (E₀.baseChange K).baseChange L = E_L := by
    ext <;> simp [E₀, E_L, shortWeierstrassCurve]
  let _ : E_L.IsElliptic := hEq_EL ▸ inferInstanceAs ((E₀.baseChange K).baseChange L).IsElliptic
  let P_EL : Fin r → E_L.toAffine.Point := fun i ↦ pointEquivOfCurveEqCM hEq_EL (P_EKL i)
  have hP_EL_indep : LinearIndependent ℤ P_EL :=
    linearIndependent_comp_addEquivCM (pointEquivOfCurveEqCM hEq_EL) hP_EKL_indep
  have hreg_EL : numberFieldBsdRegulator E_L P_EL =
      ((Module.finrank K L : ℝ) ^ r) * numberFieldBsdRegulator (C • (W.baseChange K)) P := by
    rw [← numberFieldBsdRegulator_of_curveEqCM hEq_EL P_EKL, hreg_base, hreg_E₀K, hreg_C]
  have hAI_short :=
    algebraicIndependent_cm_shortIntegral_periods_and_regulator
      L hI_L hω₃ isJ0 A B hAB hr hP_EL_indep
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

/-- **3-Tuple Multi-Place CM Period–Regulator Algebraic Independence on `W.baseChange K`**:
Specialization of `algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange`
to `C = 1`. -/
theorem algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hWj : W.j = 0 ∨ W.j = 1728)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → (W.baseChange K).toAffine.Point}
    (hP : LinearIndependent ℤ P) :
    AlgebraicIndependent ℚ
      ![realPeriod W, Real.pi, numberFieldBsdRegulator (W.baseChange K) P] := by
  have h1 : (1 : VariableChange K) • (W.baseChange K) = W.baseChange K := one_smul _ _
  let P₁ : Fin r → ((1 : VariableChange K) • (W.baseChange K)).toAffine.Point :=
    fun i ↦ pointEquivOfCurveEqCM h1.symm (P i)
  have hP₁ : LinearIndependent ℤ P₁ :=
    linearIndependent_comp_addEquivCM (pointEquivOfCurveEqCM h1.symm) hP
  have hreg : numberFieldBsdRegulator ((1 : VariableChange K) • (W.baseChange K)) P₁ =
      numberFieldBsdRegulator (W.baseChange K) P :=
    (numberFieldBsdRegulator_of_curveEqCM h1.symm P).symm
  rw [← hreg]
  exact algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange
    W hWj K 1 hr hP₁

/-- **3-Tuple Multi-Place CM Period–Regulator Algebraic Independence for the Full Basis-Independent
Mordell–Weil BSD Regulator `mordellWeilRegulator`**:
Whenever `0 < Module.finrank ℤ (C • (W.baseChange K)).toAffine.Point`, the canonical basis-independent
Néron–Tate BSD regulator `mordellWeilRegulator (C • (W.baseChange K))` is jointly algebraically
independent over `ℚ` with `realPeriod W` and `Real.pi`. -/
theorem algebraicIndependent_realPeriod_pi_mordellWeilRegulator_cm
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hWj : W.j = 0 ∨ W.j = 1728)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    (C : VariableChange K)
    (hrk : 0 < Module.finrank ℤ (C • (W.baseChange K)).toAffine.Point) :
    AlgebraicIndependent ℚ
      ![realPeriod W, Real.pi, mordellWeilRegulator (C • (W.baseChange K))] :=
  algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange
    W hWj K C hrk (exists_basis_modTorsion (C • (W.baseChange K))).choose_spec.1

/-- Base-change form of `algebraicIndependent_realPeriod_pi_mordellWeilRegulator_cm` (`C = 1`). -/
theorem algebraicIndependent_realPeriod_pi_mordellWeilRegulator_baseChange_cm
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hWj : W.j = 0 ∨ W.j = 1728)
    (K : Type*) [Field K] [NumberField K] [DecidableEq K]
    (hrk : 0 < Module.finrank ℤ (W.baseChange K).toAffine.Point) :
    AlgebraicIndependent ℚ
      ![realPeriod W, Real.pi, mordellWeilRegulator (W.baseChange K)] :=
  algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm
    W hWj K hrk (exists_basis_modTorsion (W.baseChange K)).choose_spec.1

private theorem transcendental_of_ai_cm {ι : Type*} {v : ι → ℝ}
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

private theorem transcendental_of_rat_mul_cm {q : ℚ} {x : ℝ}
    (hx : Transcendental ℚ ((q : ℝ) * x)) : Transcendental ℚ x := by
  intro halg
  exact hx ((isAlgebraic_algebraMap q).mul halg)

private def shortModelChangeFieldCM {F : Type*} [Field F] [CharZero F]
    (E : WeierstrassCurve F) : VariableChange F where
  u := Units.mk0 (6⁻¹ : F) (inv_ne_zero (by norm_num))
  r := -E.b₂ / 12
  s := -E.a₁ / 2
  t := (E.a₁ * E.b₂ / 12 - E.a₃) / 2

private theorem shortModelChangeFieldCM_smul_eq {F : Type*} [Field F] [CharZero F]
    (E : WeierstrassCurve F) :
    shortModelChangeFieldCM E • E = shortWeierstrassCurve (-27 * E.c₄) (-54 * E.c₆) := by
  set C := shortModelChangeFieldCM E
  have hu_inv : (↑(C.u⁻¹) : F) = 6 := by
    rw [Units.val_inv_eq_inv_val]; dsimp [C, shortModelChangeFieldCM]; exact inv_inv _
  ext
  · rw [variableChange_a₁, hu_inv]; dsimp [C, shortModelChangeFieldCM, shortWeierstrassCurve]; ring
  · rw [variableChange_a₂, hu_inv]
    dsimp [C, shortModelChangeFieldCM, shortWeierstrassCurve, WeierstrassCurve.b₂]; ring
  · rw [variableChange_a₃, hu_inv]
    dsimp [C, shortModelChangeFieldCM, shortWeierstrassCurve, WeierstrassCurve.b₂]; ring
  · rw [variableChange_a₄, hu_inv]
    dsimp [C, shortModelChangeFieldCM, shortWeierstrassCurve, WeierstrassCurve.c₄,
      WeierstrassCurve.b₄, WeierstrassCurve.b₂]; ring
  · rw [variableChange_a₆, hu_inv]
    dsimp [C, shortModelChangeFieldCM, shortWeierstrassCurve, WeierstrassCurve.c₆,
      WeierstrassCurve.b₆, WeierstrassCurve.b₄, WeierstrassCurve.b₂]; ring

private theorem exists_pow_root_extension
    {K : Type*} [Field K] [NumberField K] {d : K} (hd : d ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∃ (L_ext : IntermediateField ℚ ℂ) (_ : NumberField L_ext) (ι_KL : K →ₐ[ℚ] L_ext) (u_L : L_ext),
      u_L ≠ 0 ∧ u_L ^ m = ι_KL d := by
  obtain ⟨σ_K⟩ : Nonempty (K →+* ℂ) := NumberField.Embeddings.instNonemptyRingHom K ℂ
  let φ_K : K →ₐ[ℚ] ℂ := σ_K.toRatAlgHom
  let e_K : K ≃ₐ[ℚ] φ_K.fieldRange := AlgEquiv.ofInjectiveField φ_K
  let _ : FiniteDimensional ℚ φ_K.fieldRange := e_K.toLinearEquiv.finiteDimensional
  have hd_alg : IsAlgebraic ℚ (φ_K d) :=
    (Algebra.IsAlgebraic.isAlgebraic d).algHom φ_K
  let d_qb : qbar := ⟨φ_K d, mem_algebraicClosure_iff.mpr hd_alg⟩
  have hdeg : (Polynomial.X ^ m - Polynomial.C d_qb).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hm d_qb]
    exact Nat.cast_ne_zero.mpr hm.ne'
  obtain ⟨u_qb, hu_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ m - Polynomial.C d_qb) hdeg
  have hu_pow_qb : u_qb ^ m = d_qb := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hu_root
    exact sub_eq_zero.mp hu_root
  have hu_int : IsIntegral ℚ (u_qb : ℂ) :=
    (mem_algebraicClosure_iff.mp u_qb.2).isIntegral
  let F_u : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({(u_qb : ℂ)} : Set ℂ)
  let _ : FiniteDimensional ℚ F_u := IntermediateField.adjoin.finiteDimensional hu_int
  let L_ext : IntermediateField ℚ ℂ := φ_K.fieldRange ⊔ F_u
  let _ : NumberField L_ext := ⟨⟩
  let ι_KL : K →ₐ[ℚ] L_ext :=
    (IntermediateField.inclusion le_sup_left).comp e_K.toAlgHom
  have hu_mem_L : (u_qb : ℂ) ∈ L_ext :=
    (@le_sup_right (IntermediateField ℚ ℂ) _ φ_K.fieldRange F_u)
      (IntermediateField.mem_adjoin_simple_self ℚ (u_qb : ℂ))
  let u_L : L_ext := ⟨(u_qb : ℂ), hu_mem_L⟩
  have hu_pow : u_L ^ m = ι_KL d := by
    apply Subtype.ext
    change (u_qb : ℂ) ^ m = φ_K d
    exact congrArg Subtype.val hu_pow_qb
  have hu_ne : u_L ≠ 0 := by
    intro h0
    have h1 : ι_KL d = 0 := by rw [← hu_pow, h0, zero_pow hm.ne']
    exact hd (ι_KL.injective (h1.trans (map_zero _).symm))
  exact ⟨L_ext, inferInstance, ι_KL, u_L, hu_ne, hu_pow⟩

/-- **Transcendence of the Arbitrary-Rank Number-Field Regulator for All `j ∈ {0, 1728}` Curves
Over Arbitrary Number Fields `K`** (answering the elliptic-regulator transcendence question of
MathOverflow #291723, `user19475`, 2018, on the complete `Aut_{K̄}(E) ≠ {±1}` sextic/quartic twist
locus across all number fields):

For every algebraic number field `K`, every elliptic curve `E : WeierstrassCurve K` (`[E.IsElliptic]`)
with `E.j = 0 ∨ E.j = 1728`, and every `ℤ`-linearly independent `r`-tuple
`P : Fin r → E.toAffine.Point` (`0 < r`), `numberFieldBsdRegulator E P` (and hence also
`[K : ℚ]⁻ʳ * numberFieldBsdRegulator E P`) is transcendental over `ℚ`. -/
theorem transcendental_numberFieldBsdRegulator_of_j_zero_or_1728
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (hj : E.j = 0 ∨ E.j = 1728)
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → E.toAffine.Point} (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (numberFieldBsdRegulator E P) := by
  classical
  let C_E : VariableChange K := shortModelChangeFieldCM E
  let A₁ : K := -27 * E.c₄
  let B₁ : K := -54 * E.c₆
  let E₁ : WeierstrassCurve K := shortWeierstrassCurve A₁ B₁
  have hCE : C_E • E = E₁ := shortModelChangeFieldCM_smul_eq E
  let _ : E₁.IsElliptic := hCE ▸ inferInstanceAs (C_E • E).IsElliptic
  have hE₁_j : E₁.j = E.j := (j_of_curveEqCM hCE).symm.trans (WeierstrassCurve.variableChange_j E C_E)
  have hE₁_Δ_eq : E₁.Δ = -16 * (4 * A₁ ^ 3 + 27 * B₁ ^ 2) := by
    dsimp [E₁, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  let P_CE : Fin r → (C_E • E).toAffine.Point :=
    fun i ↦ (variableChangePointEquiv C_E E).symm (P i)
  let φ₁ : E.toAffine.Point ≃+ E₁.toAffine.Point :=
    (variableChangePointEquiv C_E E).symm.trans (pointEquivOfCurveEqCM hCE)
  let P₁ : Fin r → E₁.toAffine.Point := fun i ↦ φ₁ (P i)
  have hP₁_indep : LinearIndependent ℤ P₁ := linearIndependent_comp_addEquivCM φ₁ hP
  have hreg_E₁ : numberFieldBsdRegulator E₁ P₁ = numberFieldBsdRegulator E P := by
    have hback : (fun i ↦ variableChangePointEquiv C_E E (P_CE i)) = P := by
      ext i; exact (variableChangePointEquiv C_E E).apply_symm_apply (P i)
    calc numberFieldBsdRegulator E₁ P₁
        = numberFieldBsdRegulator (C_E • E) P_CE :=
            (numberFieldBsdRegulator_of_curveEqCM hCE P_CE).symm
      _ = numberFieldBsdRegulator E (fun i ↦ variableChangePointEquiv C_E E (P_CE i)) :=
            (numberFieldBsdRegulator_variableChange C_E E P_CE).symm
      _ = numberFieldBsdRegulator E P := by rw [hback]
  rcases hj with hj0 | hj1728
  · -- Sextic-twist case `E.j = 0` (`A₁ = 0`, `B₁ ≠ 0`, `W₀ : y² = x³ + 1`, `u_L ^ 6 = B₁`):
    have hA₁_0 : A₁ = 0 := (shortWeierstrass_A_or_B_eq_zero_of_j).1 (hE₁_j.trans hj0)
    have hB₁_ne : B₁ ≠ 0 := by
      intro hB0
      apply E₁.isUnit_Δ.ne_zero
      rw [hE₁_Δ_eq, hA₁_0, hB0]; ring
    let W₀ : WeierstrassCurve ℚ := shortWeierstrassCurve 0 1
    let _ : W₀.IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff]
      refine IsUnit.mk0 _ ?_
      norm_num [W₀, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have hW₀_j : W₀.j = 0 := by
      norm_num [W₀, shortWeierstrassCurve, WeierstrassCurve.j, WeierstrassCurve.c₄,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    obtain ⟨L_ext, hL_nf, ι_KL, u_L, hu_ne, hu_pow6⟩ :=
      exists_pow_root_extension hB₁_ne (by decide : 0 < 6)
    let _ : NumberField L_ext := hL_nf
    let _ : Algebra K L_ext := ι_KL.toRingHom.toAlgebra
    let C_tw : VariableChange L_ext := ⟨Units.mk0 u_L⁻¹ (inv_ne_zero hu_ne), 0, 0, 0⟩
    have hC_tw : C_tw • (W₀.baseChange L_ext) = E₁.baseChange L_ext := by
      have hu_inv_val : (↑(C_tw.u⁻¹) : L_ext) = u_L := by
        rw [Units.val_inv_eq_inv_val]; dsimp [C_tw]; exact inv_inv u_L
      have hE₁_def : E₁ = shortWeierstrassCurve A₁ B₁ := rfl
      rw [hE₁_def]
      refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
      · rw [variableChange_a₁, hu_inv_val]
        simp [C_tw, W₀, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      · rw [variableChange_a₂, hu_inv_val]
        simp [C_tw, W₀, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      · rw [variableChange_a₃, hu_inv_val]
        simp [C_tw, W₀, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      · rw [variableChange_a₄, hu_inv_val]
        simp [C_tw, W₀, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
          hA₁_0]
      · rw [variableChange_a₆, hu_inv_val]
        dsimp [C_tw, W₀, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
        simp only [map_zero, map_one, mul_zero, mul_one, add_zero, sub_zero,
          zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0)]
        exact hu_pow6
    let P₁_L : Fin r → (E₁.baseChange L_ext).toAffine.Point :=
      fun i ↦ baseChangePointHom L_ext E₁ (P₁ i)
    have hP₁_L_indep : LinearIndependent ℤ P₁_L :=
      linearIndependent_comp_inj_homCM
        (baseChangePointHom L_ext E₁) (baseChangePointHom_injective L_ext E₁) hP₁_indep
    let P_tw : Fin r → (C_tw • (W₀.baseChange L_ext)).toAffine.Point :=
      fun i ↦ pointEquivOfCurveEqCM hC_tw.symm (P₁_L i)
    have hP_tw_indep : LinearIndependent ℤ P_tw :=
      linearIndependent_comp_addEquivCM (pointEquivOfCurveEqCM hC_tw.symm) hP₁_L_indep
    have hAI :=
      algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange
        W₀ (Or.inl hW₀_j) L_ext C_tw hr hP_tw_indep
    have htrans_tw : Transcendental ℚ (numberFieldBsdRegulator (C_tw • (W₀.baseChange L_ext)) P_tw) :=
      transcendental_of_ai_cm hAI 2
    have hreg_tw :
        numberFieldBsdRegulator (C_tw • (W₀.baseChange L_ext)) P_tw =
          (((Module.finrank K L_ext ^ r : ℕ) : ℚ) : ℝ) * numberFieldBsdRegulator E P := by
      rw [← numberFieldBsdRegulator_of_curveEqCM hC_tw.symm P₁_L,
        numberFieldBsdRegulator_baseChange E₁ P₁, hreg_E₁]
      push_cast; rfl
    rw [hreg_tw] at htrans_tw
    exact transcendental_of_rat_mul_cm htrans_tw
  · -- Quartic-twist case `E.j = 1728` (`B₁ = 0`, `A₁ ≠ 0`, `W₀ : y² = x³ + x`, `u_L ^ 4 = A₁`):
    have hB₁_0 : B₁ = 0 := (shortWeierstrass_A_or_B_eq_zero_of_j).2 (hE₁_j.trans hj1728)
    have hA₁_ne : A₁ ≠ 0 := by
      intro hA0
      apply E₁.isUnit_Δ.ne_zero
      rw [hE₁_Δ_eq, hA0, hB₁_0]; ring
    let W₀ : WeierstrassCurve ℚ := shortWeierstrassCurve 1 0
    let _ : W₀.IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff]
      refine IsUnit.mk0 _ ?_
      norm_num [W₀, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have hW₀_j : W₀.j = 1728 := by
      rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, WeierstrassCurve.coe_Δ']
      norm_num [W₀, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.c₄,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    obtain ⟨L_ext, hL_nf, ι_KL, u_L, hu_ne, hu_pow4⟩ :=
      exists_pow_root_extension hA₁_ne (by decide : 0 < 4)
    let _ : NumberField L_ext := hL_nf
    let _ : Algebra K L_ext := ι_KL.toRingHom.toAlgebra
    let C_tw : VariableChange L_ext := ⟨Units.mk0 u_L⁻¹ (inv_ne_zero hu_ne), 0, 0, 0⟩
    have hC_tw : C_tw • (W₀.baseChange L_ext) = E₁.baseChange L_ext := by
      have hu_inv_val : (↑(C_tw.u⁻¹) : L_ext) = u_L := by
        rw [Units.val_inv_eq_inv_val]; dsimp [C_tw]; exact inv_inv u_L
      have hE₁_def : E₁ = shortWeierstrassCurve A₁ B₁ := rfl
      rw [hE₁_def]
      refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
      · rw [variableChange_a₁, hu_inv_val]
        simp [C_tw, W₀, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      · rw [variableChange_a₂, hu_inv_val]
        simp [C_tw, W₀, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      · rw [variableChange_a₃, hu_inv_val]
        simp [C_tw, W₀, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      · rw [variableChange_a₄, hu_inv_val]
        dsimp [C_tw, W₀, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄]
        simp only [map_zero, map_one, mul_zero, mul_one, add_zero, sub_zero,
          zero_pow (by decide : 2 ≠ 0)]
        exact hu_pow4
      · rw [variableChange_a₆, hu_inv_val]
        simp [C_tw, W₀, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
          hB₁_0]
    let P₁_L : Fin r → (E₁.baseChange L_ext).toAffine.Point :=
      fun i ↦ baseChangePointHom L_ext E₁ (P₁ i)
    have hP₁_L_indep : LinearIndependent ℤ P₁_L :=
      linearIndependent_comp_inj_homCM
        (baseChangePointHom L_ext E₁) (baseChangePointHom_injective L_ext E₁) hP₁_indep
    let P_tw : Fin r → (C_tw • (W₀.baseChange L_ext)).toAffine.Point :=
      fun i ↦ pointEquivOfCurveEqCM hC_tw.symm (P₁_L i)
    have hP_tw_indep : LinearIndependent ℤ P_tw :=
      linearIndependent_comp_addEquivCM (pointEquivOfCurveEqCM hC_tw.symm) hP₁_L_indep
    have hAI :=
      algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange
        W₀ (Or.inr hW₀_j) L_ext C_tw hr hP_tw_indep
    have htrans_tw : Transcendental ℚ (numberFieldBsdRegulator (C_tw • (W₀.baseChange L_ext)) P_tw) :=
      transcendental_of_ai_cm hAI 2
    have hreg_tw :
        numberFieldBsdRegulator (C_tw • (W₀.baseChange L_ext)) P_tw =
          (((Module.finrank K L_ext ^ r : ℕ) : ℚ) : ℝ) * numberFieldBsdRegulator E P := by
      rw [← numberFieldBsdRegulator_of_curveEqCM hC_tw.symm P₁_L,
        numberFieldBsdRegulator_baseChange E₁ P₁, hreg_E₁]
      push_cast; rfl
    rw [hreg_tw] at htrans_tw
    exact transcendental_of_rat_mul_cm htrans_tw

/-- **Transcendence of the Full Basis-Independent Mordell–Weil BSD Regulator `mordellWeilRegulator`
for All Positive-Rank `j ∈ {0, 1728}` Curves Over Arbitrary Number Fields `K`**:
Whenever `0 < Module.finrank ℤ E.toAffine.Point` and `E.j = 0 ∨ E.j = 1728`, `mordellWeilRegulator E`
is transcendental over `ℚ`. -/
theorem transcendental_mordellWeilRegulator_of_j_zero_or_1728
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (hj : E.j = 0 ∨ E.j = 1728)
    (hrk : 0 < Module.finrank ℤ E.toAffine.Point) :
    Transcendental ℚ (mordellWeilRegulator E) :=
  transcendental_numberFieldBsdRegulator_of_j_zero_or_1728
    E hj hrk (exists_basis_modTorsion E).choose_spec.1

/-- **Silverman's Height-Transcendence Conjecture for the Canonical Néron–Tate Height
`numberFieldNeronTateHeight` on All `j ∈ {0, 1728}` Curves Over Arbitrary Number Fields `K`**
(J. H. Silverman, MathOverflow #56331, 2011 discussion / December 2013 conjecture; cf. MathOverflow
#291723, 2018):

For every number field `K`, every elliptic curve `E : WeierstrassCurve K` (`[E.IsElliptic]`) with
`E.j = 0 ∨ E.j = 1728`, and every non-torsion `K`-rational point `P : E.toAffine.Point`
(`¬ IsOfFinAddOrder P`), `numberFieldNeronTateHeight E P` (and hence also the degree-normalized
height `numberFieldNeronTateHeight E P / [K : ℚ]`) is transcendental over `ℚ`. -/
theorem transcendental_numberFieldNeronTateHeight_of_j_zero_or_1728
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (hj : E.j = 0 ∨ E.j = 1728)
    {P : E.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    Transcendental ℚ (numberFieldNeronTateHeight E P) := by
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
  have htr := transcendental_numberFieldBsdRegulator_of_j_zero_or_1728 E hj Nat.one_pos h1
  have hreg1 : numberFieldBsdRegulator E (![P] : Fin 1 → E.toAffine.Point) =
      ((2 : ℚ) : ℝ) * numberFieldNeronTateHeight E P := by
    simp [numberFieldBsdRegulator, numberFieldBsdHeightMatrix, numberFieldNeronTatePairing_self]
  exact transcendental_of_rat_mul_cm (hreg1 ▸ htr)

/-- Any non-torsion `K`-rational point `P` on `E` witnesses `0 < Module.finrank ℤ E.toAffine.Point`. -/
theorem finrank_point_pos_of_not_isOfFinAddOrder
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    {P : E.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    0 < Module.finrank ℤ E.toAffine.Point := by
  obtain ⟨e⟩ := nonempty_addEquiv_prod_torsion E
  by_contra! h0
  have hzero : Module.finrank ℤ E.toAffine.Point = 0 := Nat.eq_zero_of_le_zero h0
  have hsub : Subsingleton (Fin (Module.finrank ℤ E.toAffine.Point) → ℤ) := by
    rw [hzero]; infer_instance
  obtain ⟨n, hn_pos, hn_tors⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (e P).2.2
  have hn_eP : n • e P = 0 := by
    refine Prod.ext (Subsingleton.elim _ _) (Subtype.ext ?_)
    simpa using hn_tors
  have hn_P : n • P = 0 := e.injective ((map_nsmul e n P).trans (hn_eP.trans (map_zero e).symm))
  exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, hn_P⟩)

end GeneralModelsAndSilvermanTranscendence

/-! ## Section 3: Hypothesis-Satisfiability and Non-Vacuity Checks -/

section NonVacuityChecks

/-- Defining polynomial `X² + 1 ∈ ℚ[X]` for the Gaussian field `ℚ(i)`. -/
def gaussPoly : ℚ[X] :=
  Polynomial.X ^ 2 + Polynomial.C 1

/-- The Gaussian field `ℚ(i) = AdjoinRoot (X² + 1 : ℚ[X])`. -/
abbrev GaussFieldQI : Type :=
  AdjoinRoot gaussPoly

private theorem gaussPoly_natDegree : gaussPoly.natDegree = 2 := by
  dsimp [gaussPoly]
  compute_degree!

private theorem gaussPoly_irreducible : Irreducible gaussPoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [gaussPoly_natDegree]; decide) ?_
  intro q hroot
  simp only [gaussPoly, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  nlinarith [sq_nonneg q]

instance gaussPoly_fact_irreducible : Fact (Irreducible gaussPoly) :=
  ⟨gaussPoly_irreducible⟩

private theorem gaussRoot_sq :
    (AdjoinRoot.root gaussPoly : GaussFieldQI) ^ 2 = -1 := by
  have h0 : Polynomial.eval₂ (algebraMap ℚ GaussFieldQI)
      (AdjoinRoot.root gaussPoly) (Polynomial.X ^ 2 + Polynomial.C 1) = 0 :=
    AdjoinRoot.eval₂_root gaussPoly
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_one] at h0
  linear_combination h0

/-- The CM elliptic curve `E₁₇₂₈ : y² = x³ - 2 x` over `ℚ` (`j = 1728`, good or additive reduction
at all primes). -/
def curve1728Neg2 : WeierstrassCurve ℚ :=
  shortWeierstrassCurve ((-2 : ℤ) : ℚ) ((0 : ℤ) : ℚ)

instance curve1728Neg2_isElliptic : curve1728Neg2.IsElliptic := by
  constructor
  norm_num [curve1728Neg2, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem curve1728Neg2_j : curve1728Neg2.j = 1728 := by
  norm_num [curve1728Neg2, shortWeierstrassCurve, WeierstrassCurve.j, WeierstrassCurve.c₄,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

private theorem point1728Rat_not_isOfFinAddOrder :
    let hns : curve1728Neg2.toAffine.Nonsingular 2 2 :=
      (curve1728Neg2.toAffine.equation_iff_nonsingular).mp
        (by norm_num [WeierstrassCurve.Affine.equation_iff, curve1728Neg2, shortWeierstrassCurve])
    ¬ IsOfFinAddOrder (Point.some 2 2 hns) := by
  intro hns
  let P₁ : curve1728Neg2.toAffine.Point := Point.some 2 2 hns
  let P₂ : curve1728Neg2.toAffine.Point :=
    Point.some (9 / 4) (-21 / 8) ((curve1728Neg2.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, curve1728Neg2, shortWeierstrassCurve]))
  have h2P₁ : (2 : ℕ) • P₁ = P₂ := by
    rw [two_nsmul]
    dsimp [P₁, P₂]
    rw [Point.add_self_of_Y_ne
      (by norm_num [WeierstrassCurve.Affine.negY, curve1728Neg2, shortWeierstrassCurve])]
    congr 1
    · rw [WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, curve1728Neg2, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, curve1728Neg2, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, curve1728Neg2, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, curve1728Neg2, shortWeierstrassCurve]
  let _ : (shortWeierstrassCurve ((-2 : ℤ) : ℚ) ((0 : ℤ) : ℚ)).IsElliptic :=
    curve1728Neg2_isElliptic
  have hP₂_inf : ¬ IsOfFinAddOrder P₂ :=
    not_isOfFinAddOrder_of_two_dvd_shortDen (-2) 0 P₂ (by
      have hd : shortDen (-2) 0 P₂ = 2 := by dsimp [shortDen, P₂]; norm_num
      rw [hd])
  intro hfin
  obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  refine hP₂_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
  rw [← h2P₁, ← mul_nsmul, mul_comm, mul_nsmul, hn0, nsmul_zero]

/-- Base-changed generator `P₁ = (2, 2)` on `curve1728Neg2(ℚ(i))`. -/
def gaussCmPt1 : (curve1728Neg2.baseChange GaussFieldQI).toAffine.Point :=
  Point.some 2 2 (((curve1728Neg2.baseChange GaussFieldQI).toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curve1728Neg2, shortWeierstrassCurve,
      WeierstrassCurve.baseChange, WeierstrassCurve.map]))

/-- CM image `P₂ = [i] P₁ = (-2, 2 i)` on `curve1728Neg2(ℚ(i))` (`ℤ[i]`-dependent with `P₁`,
`ℤ`-linearly independent). -/
def gaussCmPt2 : (curve1728Neg2.baseChange GaussFieldQI).toAffine.Point :=
  Point.some (-2) (2 * AdjoinRoot.root gaussPoly)
    (((curve1728Neg2.baseChange GaussFieldQI).toAffine.equation_iff_nonsingular).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [curve1728Neg2, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      simp only [map_zero, map_neg, map_ofNat]
      linear_combination (4 : GaussFieldQI) * gaussRoot_sq))

/-- `ℤ[i]`-dependent, `ℤ`-linearly independent rank-`2` tuple `![(2, 2), (-2, 2 i)]` on
`curve1728Neg2(ℚ(i))`. -/
def gaussCmRank2Pair :
    Fin 2 → (curve1728Neg2.baseChange GaussFieldQI).toAffine.Point :=
  ![gaussCmPt1, gaussCmPt2]

private theorem gaussCmPt1_not_isOfFinAddOrder :
    ¬ IsOfFinAddOrder gaussCmPt1 := by
  have hns : curve1728Neg2.toAffine.Nonsingular 2 2 :=
    (curve1728Neg2.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, curve1728Neg2, shortWeierstrassCurve])
  obtain ⟨_, hbc⟩ := baseChangePointHom_some GaussFieldQI curve1728Neg2 hns
  have hpt : baseChangePointHom GaussFieldQI curve1728Neg2 (Point.some 2 2 hns) = gaussCmPt1 := by
    rw [hbc]; dsimp [gaussCmPt1]; congr 1
  intro hfin
  obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  refine point1728Rat_not_isOfFinAddOrder (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
  apply baseChangePointHom_injective GaussFieldQI curve1728Neg2
  rw [map_nsmul, hpt, hn0, map_zero]

private theorem gaussCmPt2_not_isOfFinAddOrder :
    ¬ IsOfFinAddOrder gaussCmPt2 := by
  have hcurve_eq : curve1728Neg2.baseChange GaussFieldQI =
      shortWeierstrassCurve ((-2 : ℤ) : GaussFieldQI) ((0 : ℤ) : GaussFieldQI) := by
    ext <;> simp [curve1728Neg2, shortWeierstrassCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map]
  have hi_quad :
      (AdjoinRoot.root gaussPoly : GaussFieldQI) ^ 2 -
        (cmTrace false : GaussFieldQI) * AdjoinRoot.root gaussPoly + 1 = 0 := by
    dsimp [cmTrace]; linear_combination gaussRoot_sq
  let eqv := pointEquivOfEqCurve hcurve_eq
  let φ_i := cmEndoEquiv false (A := -2) (B := 0) (rfl : (0 : ℤ) = 0) hi_quad
  let ψ := eqv.trans (φ_i.trans (pointEquivOfEqCurve hcurve_eq.symm))
  have hψ_P1 : ψ gaussCmPt1 = gaussCmPt2 := by
    have hns_s :
        (shortWeierstrassCurve ((-2 : ℤ) : GaussFieldQI) ((0 : ℤ) : GaussFieldQI)).toAffine.Nonsingular
          2 2 := by
      have h := (((curve1728Neg2.baseChange GaussFieldQI).toAffine.equation_iff_nonsingular).mp
        (by norm_num [WeierstrassCurve.Affine.equation_iff, curve1728Neg2, shortWeierstrassCurve,
          WeierstrassCurve.baseChange, WeierstrassCurve.map]) :
        (curve1728Neg2.toAffine.baseChange GaussFieldQI).Nonsingular 2 2)
      exact hcurve_eq ▸ h
    obtain ⟨hns_s', hφ⟩ := cmEndoEquiv_some_x_y false (A := -2) (B := 0)
      (rfl : (0 : ℤ) = 0) hi_quad 2 2 hns_s
    dsimp [ψ, eqv, gaussCmPt1, gaussCmPt2]
    rw [pointEquivOfEqCurve_some hcurve_eq 2 2 _ hns_s, hφ,
      pointEquivOfEqCurve_some hcurve_eq.symm _ _ hns_s' (hcurve_eq.symm ▸ hns_s')]
    congr 1; dsimp; ring
  intro hfin
  obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  refine gaussCmPt1_not_isOfFinAddOrder (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
  apply ψ.injective
  rw [map_nsmul, hψ_P1, hn0, map_zero]

private theorem zsmul_eq_zero_of_not_finOrder_cm {G : Type*} [AddCommGroup G]
    {P : G} (hP : ¬ IsOfFinAddOrder P) {m : ℤ} (hm : m • P = 0) : m = 0 := by
  by_contra hm0
  have hnsmul : m.natAbs • P = 0 := by
    rcases Int.natAbs_eq m with hpos | hneg
    · have h1 : (m.natAbs : ℤ) • P = 0 := hpos ▸ hm
      simpa [natCast_zsmul] using h1
    · have h1 : -((m.natAbs : ℤ) • P) = 0 := by rw [← neg_smul, ← hneg]; exact hm
      simpa [natCast_zsmul] using neg_eq_zero.mp h1
  exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m.natAbs, Int.natAbs_pos.mpr hm0, hnsmul⟩)

private theorem zsmul_neg_addCommGroup_cm {G : Type*} [AddCommGroup G] (m : ℤ) (x : G) :
    m • (-x) = -(m • x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← smul_add, neg_add_cancel, smul_zero]

theorem gaussCmRank2Pair_linearIndependent :
    LinearIndependent ℤ gaussCmRank2Pair := by
  set i_g : GaussFieldQI := AdjoinRoot.root gaussPoly
  let τ : GaussFieldQI →ₐ[ℚ] GaussFieldQI :=
    AdjoinRoot.liftAlgHom gaussPoly (Algebra.ofId ℚ GaussFieldQI) (-i_g) (by
      change Polynomial.eval₂ (algebraMap ℚ GaussFieldQI) (-i_g)
        (Polynomial.X ^ 2 + Polynomial.C 1) = 0
      rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        map_one]
      linear_combination gaussRoot_sq)
  have hτ_i : τ i_g = -i_g := AdjoinRoot.liftAlgHom_root _ _ _ _
  let σ_pt : (curve1728Neg2.baseChange GaussFieldQI).toAffine.Point →+
      (curve1728Neg2.baseChange GaussFieldQI).toAffine.Point :=
    Point.map (W' := curve1728Neg2.toAffine) τ
  have hns₁ : (curve1728Neg2.toAffine.baseChange GaussFieldQI).Nonsingular 2 2 :=
    ((curve1728Neg2.baseChange GaussFieldQI).toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, curve1728Neg2, shortWeierstrassCurve,
        WeierstrassCurve.baseChange, WeierstrassCurve.map])
  have hns₂ : (curve1728Neg2.toAffine.baseChange GaussFieldQI).Nonsingular (-2) (2 * i_g) :=
    ((curve1728Neg2.baseChange GaussFieldQI).toAffine.equation_iff_nonsingular).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [curve1728Neg2, shortWeierstrassCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      simp only [map_zero, map_neg, map_ofNat]
      linear_combination (4 : GaussFieldQI) * gaussRoot_sq)
  have hσ_P₁ : σ_pt gaussCmPt1 = gaussCmPt1 := by
    have hm := Point.map_some (W' := curve1728Neg2.toAffine) (f := τ) hns₁
    have hpt : gaussCmPt1 = Point.some 2 2 hns₁ := rfl
    rw [hpt]; refine hm.trans ?_; congr 1 <;> exact map_ofNat τ 2
  have hσ_P₂ : σ_pt gaussCmPt2 = -gaussCmPt2 := by
    have hm := Point.map_some (W' := curve1728Neg2.toAffine) (f := τ) hns₂
    have hpt : gaussCmPt2 = Point.some (-2) (2 * i_g) hns₂ := rfl
    have hneg := Point.neg_some hns₂
    rw [hpt, hneg]; refine hm.trans ?_
    congr 1
    · rw [map_neg, map_ofNat]
    · have ha₁ : (curve1728Neg2.toAffine.baseChange GaussFieldQI).a₁ = 0 := map_zero _
      have ha₃ : (curve1728Neg2.toAffine.baseChange GaussFieldQI).a₃ = 0 := map_zero _
      dsimp [WeierstrassCurve.Affine.negY]
      rw [ha₁, ha₃, map_mul, map_ofNat, hτ_i]
      ring
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  simp only [Fin.sum_univ_two, Fin.isValue, gaussCmRank2Pair,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hconj : c 0 • gaussCmPt1 - c 1 • gaussCmPt2 = 0 := by
    have hmap := congrArg σ_pt hc
    rw [map_add, map_zsmul, map_zsmul, hσ_P₁, hσ_P₂,
      zsmul_neg_addCommGroup_cm (c 1) gaussCmPt2, map_zero] at hmap
    simpa only [sub_eq_add_neg] using hmap
  have h2c0 : (2 * c 0) • gaussCmPt1 = 0 := by
    have hab : (2 * c 0) • gaussCmPt1 =
        (c 0 • gaussCmPt1 + c 1 • gaussCmPt2) + (c 0 • gaussCmPt1 - c 1 • gaussCmPt2) := by
      rw [two_mul, add_zsmul]; abel
    rw [hab, hc, hconj]
    exact add_zero (0 : (curve1728Neg2.baseChange GaussFieldQI).toAffine.Point)
  have hc0 : c 0 = 0 := by
    have h2 : 2 * c 0 = 0 :=
      zsmul_eq_zero_of_not_finOrder_cm gaussCmPt1_not_isOfFinAddOrder h2c0
    omega
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_zsmul, zero_add] at hc
    exact zsmul_eq_zero_of_not_finOrder_cm gaussCmPt2_not_isOfFinAddOrder hc
  fin_cases idx
  · exact hc0
  · exact hc1

/-- Non-vacuity check 1: 3-tuple period–regulator algebraic independence for BOTH the
`ℤ[i]`-dependent rank-`2` pair `![(2, 2), (-2, 2 i)]` (`R_CM = 1 < r = 2`) and the full
basis-independent Mordell–Weil regulator `mordellWeilRegulator` on `y² = x³ - 2 x` (`j = 1728`)
over `ℚ(i)`. -/
theorem curve1728Neg2_gaussQI_periods_and_regulator_independent :
    AlgebraicIndependent ℚ
      ![realPeriod curve1728Neg2, Real.pi,
        numberFieldBsdRegulator (curve1728Neg2.baseChange GaussFieldQI) gaussCmRank2Pair] ∧
    AlgebraicIndependent ℚ
      ![realPeriod curve1728Neg2, Real.pi,
        mordellWeilRegulator (curve1728Neg2.baseChange GaussFieldQI)] :=
  ⟨algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm
      curve1728Neg2 (Or.inr curve1728Neg2_j) GaussFieldQI (by decide : 0 < 2)
      gaussCmRank2Pair_linearIndependent,
   algebraicIndependent_realPeriod_pi_mordellWeilRegulator_baseChange_cm
      curve1728Neg2 (Or.inr curve1728Neg2_j) GaussFieldQI
      (finrank_point_pos_of_not_isOfFinAddOrder _ gaussCmPt1_not_isOfFinAddOrder)⟩

/-- Defining polynomial `X³ - 2 ∈ ℚ[X]` for the non-Galois mixed-signature cubic field `ℚ(∛2)`. -/
def cubicPoly2 : ℚ[X] :=
  Polynomial.X ^ 3 - Polynomial.C 2

/-- The non-Galois cubic number field `ℚ(∛2) = AdjoinRoot (X³ - 2 : ℚ[X])`
(signature `(r₁, r₂) = (1, 1)`). -/
abbrev CubicFieldQCbrt2 : Type :=
  AdjoinRoot cubicPoly2

private theorem cubicPoly2_natDegree : cubicPoly2.natDegree = 3 := by
  dsimp [cubicPoly2]
  compute_degree!

private theorem rat_cube_ne_two_mul_odd_sq {n : ℤ} (hn_odd : Odd n) (q : ℚ) (e : Bool) :
    q ^ 3 ≠ (if e then 4 else 2) * (n : ℚ) ^ 2 := by
  intro hq
  obtain ⟨u, hu⟩ := hn_odd
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hfrac : (q.num : ℚ) / (q.den : ℚ) = q := q.num_div_den
  have hcross_q : (q.num : ℚ) ^ 3 =
      ((if e then (4 : ℤ) else 2) : ℚ) * (n : ℚ) ^ 2 * (q.den : ℚ) ^ 3 := by
    have h1 := hq
    rw [← hfrac, div_pow] at h1
    have h2 := (div_eq_iff (pow_ne_zero 3 hden_ne)).mp h1
    cases e <;> (dsimp at h2 ⊢; linear_combination h2)
  have hcross : q.num ^ 3 = (if e then 4 else 2) * n ^ 2 * (q.den : ℤ) ^ 3 := by
    exact_mod_cast hcross_q
  have hnum_even : ∃ k : ℤ, q.num = 2 * k := by
    rcases Int.even_or_odd q.num with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by omega⟩
    · exfalso
      rw [hk] at hcross
      have hlhs : (2 * k + 1) ^ 3 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k) + 1 := by ring
      have hrhs : ∃ t : ℤ, (if e then (4 : ℤ) else 2) * n ^ 2 * (q.den : ℤ) ^ 3 = 2 * t := by
        cases e
        · exact ⟨n ^ 2 * (q.den : ℤ) ^ 3, by dsimp; ring⟩
        · exact ⟨2 * n ^ 2 * (q.den : ℤ) ^ 3, by dsimp; ring⟩
      obtain ⟨t, ht⟩ := hrhs
      rw [hlhs, ht] at hcross
      omega
  obtain ⟨k, hk⟩ := hnum_even
  rw [hk] at hcross
  have hden_even : ∃ m : ℕ, q.den = 2 * m := by
    rcases Nat.even_or_odd q.den with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, by omega⟩
    · exfalso
      cases e
      · dsimp at hcross
        have hred : 4 * k ^ 3 = (2 * u + 1) ^ 2 * ((2 * m + 1 : ℕ) : ℤ) ^ 3 := by
          rw [hu, hm] at hcross; linarith
        push_cast at hred
        have hrhs : (2 * u + 1) ^ 2 * (2 * (m : ℤ) + 1) ^ 3 =
            2 * ((2 * u ^ 2 + 2 * u) * (2 * (m : ℤ) + 1) ^ 3 +
              4 * (m : ℤ) ^ 3 + 6 * (m : ℤ) ^ 2 + 3 * (m : ℤ)) + 1 := by ring
        rw [hrhs] at hred; omega
      · dsimp at hcross
        have hred : 2 * k ^ 3 = (2 * u + 1) ^ 2 * ((2 * m + 1 : ℕ) : ℤ) ^ 3 := by
          rw [hu, hm] at hcross; linarith
        push_cast at hred
        have hrhs : (2 * u + 1) ^ 2 * (2 * (m : ℤ) + 1) ^ 3 =
            2 * ((2 * u ^ 2 + 2 * u) * (2 * (m : ℤ) + 1) ^ 3 +
              4 * (m : ℤ) ^ 3 + 6 * (m : ℤ) ^ 2 + 3 * (m : ℤ)) + 1 := by ring
        rw [hrhs] at hred; omega
  obtain ⟨m, hm⟩ := hden_even
  have h2_num : 2 ∣ q.num.natAbs := ⟨k.natAbs, by rw [hk, Int.natAbs_mul]; rfl⟩
  have h2_den : 2 ∣ q.den := ⟨m, hm⟩
  have h2_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h2_num h2_den
  rw [q.reduced] at h2_gcd
  omega

private theorem cubicPoly2_irreducible : Irreducible cubicPoly2 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [cubicPoly2_natDegree]; decide) ?_
  intro q hroot
  simp only [cubicPoly2, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hroot
  have hq3 : q ^ 3 = (if false then 4 else 2) * ((1 : ℤ) : ℚ) ^ 2 := by
    dsimp; norm_num; linear_combination hroot
  exact rat_cube_ne_two_mul_odd_sq ⟨0, by ring⟩ q false hq3

instance cubicPoly2_fact_irreducible : Fact (Irreducible cubicPoly2) :=
  ⟨cubicPoly2_irreducible⟩

private theorem cubicRoot_cube :
    (AdjoinRoot.root cubicPoly2 : CubicFieldQCbrt2) ^ 3 = 2 := by
  have h0 : Polynomial.eval₂ (algebraMap ℚ CubicFieldQCbrt2)
      (AdjoinRoot.root cubicPoly2) (Polynomial.X ^ 3 - Polynomial.C 2) = 0 :=
    AdjoinRoot.eval₂_root cubicPoly2
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_ofNat] at h0
  linear_combination h0

private theorem cubicField_finrank : Module.finrank ℚ CubicFieldQCbrt2 = 3 :=
  (AdjoinRoot.powerBasis cubicPoly2_irreducible.ne_zero).finrank.trans cubicPoly2_natDegree

/-- Intrinsic `j = 0` sextic-twist parameter `B_K = θ + 16 θ² ∈ ℚ(∛2)`. -/
def cubicSexticParam : CubicFieldQCbrt2 :=
  let θ : CubicFieldQCbrt2 := AdjoinRoot.root cubicPoly2
  θ + 16 * θ ^ 2

private theorem cubicSexticFactor_mul_inv :
    let θ : CubicFieldQCbrt2 := AdjoinRoot.root cubicPoly2
    (1 + 16 * θ) * (1 - 16 * θ + 256 * θ ^ 2) = 8193 := by
  intro θ
  linear_combination (4096 : CubicFieldQCbrt2) * cubicRoot_cube

private theorem cubicSexticParam_ne_zero : cubicSexticParam ≠ 0 := by
  intro h0
  let θ : CubicFieldQCbrt2 := AdjoinRoot.root cubicPoly2
  have hθ_ne : θ ≠ 0 := by
    intro hθ0
    have hc := cubicRoot_cube
    change θ ^ 3 = 2 at hc
    rw [hθ0] at hc; norm_num at hc
  have hfac_ne : 1 + 16 * θ ≠ 0 := by
    intro hf0
    have hm := cubicSexticFactor_mul_inv
    change (1 + 16 * θ) * (1 - 16 * θ + 256 * θ ^ 2) = 8193 at hm
    rw [hf0, zero_mul] at hm; norm_num at hm
  have hprod : θ * (1 + 16 * θ) = cubicSexticParam := by
    dsimp [cubicSexticParam, θ]; ring
  exact mul_ne_zero hθ_ne hfac_ne (hprod.trans h0)

/-- Intrinsic `j = 0` sextic twist `E_sextic : y² = x³ + (θ + 16 θ²)` over `K = ℚ(∛2)`. -/
def cubicSexticTwistCurve : WeierstrassCurve CubicFieldQCbrt2 :=
  shortWeierstrassCurve 0 cubicSexticParam

instance cubicSexticTwistCurve_isElliptic : cubicSexticTwistCurve.IsElliptic := by
  constructor
  have hΔ : cubicSexticTwistCurve.Δ = -432 * cubicSexticParam ^ 2 := by
    dsimp [cubicSexticTwistCurve, shortWeierstrassCurve, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  refine (Units.mk0 cubicSexticTwistCurve.Δ ?_).isUnit
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 cubicSexticParam_ne_zero)

theorem cubicSexticTwistCurve_j : cubicSexticTwistCurve.j = 0 := by
  dsimp [cubicSexticTwistCurve, shortWeierstrassCurve, WeierstrassCurve.j,
    WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

/-- **Machine-Checked Non-Descent Theorem**: `cubicSexticTwistCurve` (`y² = x³ + (θ + 16 θ²)`,
`j = 0`) is NOT `ℚ(∛2)`-isomorphic to the base change `W.baseChange CubicFieldQCbrt2` of *any*
rational elliptic curve `W : WeierstrassCurve ℚ`. -/
theorem cubicSexticTwistCurve_not_variableChange_baseChange
    (W : WeierstrassCurve ℚ) (C : VariableChange CubicFieldQCbrt2) :
    C • (W.baseChange CubicFieldQCbrt2) ≠ cubicSexticTwistCurve := by
  intro heq
  let θ : CubicFieldQCbrt2 := AdjoinRoot.root cubicPoly2
  have hθ_int : IsIntegral ℤ θ := by
    refine ⟨Polynomial.X ^ 3 - Polynomial.C 2, ?_, ?_⟩
    · refine Polynomial.monic_X_pow_sub_C 2 (by decide)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      change θ ^ 3 - 2 = 0
      linear_combination cubicRoot_cube
  let θ_O : 𝓞 CubicFieldQCbrt2 := ⟨θ, hθ_int⟩
  let u₁ : 𝓞 CubicFieldQCbrt2 := 1 + 16 * θ_O
  let u₂ : 𝓞 CubicFieldQCbrt2 := 1 - 16 * θ_O + 256 * θ_O ^ 2
  have hu₁_val : (u₁ : CubicFieldQCbrt2) = 1 + 16 * θ := by
    dsimp [u₁, θ_O]; push_cast; rfl
  have hu₂_val : (u₂ : CubicFieldQCbrt2) = 1 - 16 * θ + 256 * θ ^ 2 := by
    dsimp [u₂, θ_O]; push_cast; rfl
  have hu_mul : (u₁ : CubicFieldQCbrt2) * (u₂ : CubicFieldQCbrt2) = 8193 := by
    rw [hu₁_val, hu₂_val]; exact cubicSexticFactor_mul_inv
  let n₁ : ℤ := Algebra.norm ℤ u₁
  let n₂ : ℤ := Algebra.norm ℤ u₂
  have hn₁_cast : (n₁ : ℚ) = Algebra.norm ℚ (u₁ : CubicFieldQCbrt2) :=
    @Algebra.coe_norm_int CubicFieldQCbrt2 _ _ u₁
  have hn₂_cast : (n₂ : ℚ) = Algebra.norm ℚ (u₂ : CubicFieldQCbrt2) :=
    @Algebra.coe_norm_int CubicFieldQCbrt2 _ _ u₂
  have hn_prod_q : (n₁ : ℚ) * (n₂ : ℚ) = 8193 ^ 3 := by
    rw [hn₁_cast, hn₂_cast, ← map_mul, hu_mul]
    have h8 : (8193 : CubicFieldQCbrt2) = algebraMap ℚ CubicFieldQCbrt2 8193 := by simp
    rw [h8, Algebra.norm_algebraMap, cubicField_finrank]
  have hn_prod : n₁ * n₂ = 8193 ^ 3 := by exact_mod_cast hn_prod_q
  have hn₁_odd : Odd n₁ := by
    rcases Int.even_or_odd n₁ with ⟨k, hk⟩ | hodd
    · exfalso
      have h2 : 2 * (k * n₂) = 8193 ^ 3 := by
        calc 2 * (k * n₂) = (k + k) * n₂ := by ring
          _ = 8193 ^ 3 := by rw [← hk, hn_prod]
      omega
    · exact hodd
  have hnorm_θ : Algebra.norm ℚ θ = 2 := by
    have hcube : (Algebra.norm ℚ θ) ^ 3 = 8 := by
      rw [← map_pow, cubicRoot_cube]
      have h2 : (2 : CubicFieldQCbrt2) = algebraMap ℚ CubicFieldQCbrt2 2 := by simp
      rw [h2, Algebra.norm_algebraMap, cubicField_finrank]; norm_num
    have hfac : (Algebra.norm ℚ θ - 2) * ((Algebra.norm ℚ θ + 1) ^ 2 + 3) = 0 := by
      linear_combination hcube
    have hpos : (Algebra.norm ℚ θ + 1) ^ 2 + 3 ≠ 0 := by
      nlinarith [sq_nonneg (Algebra.norm ℚ θ + 1)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos)
  have hnorm_B : Algebra.norm ℚ cubicSexticParam = 2 * (n₁ : ℚ) := by
    have hB_eq : cubicSexticParam = θ * (u₁ : CubicFieldQCbrt2) := by
      rw [hu₁_val]; dsimp [cubicSexticParam, θ]; ring
    rw [hB_eq, map_mul, hnorm_θ, ← hn₁_cast]
  have hΔ_eq : (↑(C.u⁻¹) : CubicFieldQCbrt2) ^ 12 * algebraMap ℚ CubicFieldQCbrt2 W.Δ =
      (-432 : CubicFieldQCbrt2) * cubicSexticParam ^ 2 := by
    have h1 := congrArg WeierstrassCurve.Δ heq
    rw [WeierstrassCurve.variableChange_Δ] at h1
    have hbc_Δ : (W.baseChange CubicFieldQCbrt2).Δ = algebraMap ℚ CubicFieldQCbrt2 W.Δ := by
      dsimp [WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      simp
    rw [hbc_Δ] at h1
    have h2 : cubicSexticTwistCurve.Δ = (-432 : CubicFieldQCbrt2) * cubicSexticParam ^ 2 := by
      dsimp [cubicSexticTwistCurve, shortWeierstrassCurve, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    exact h1.trans h2
  have hnorm_Δ := congrArg (Algebra.norm ℚ) hΔ_eq
  have hlhs : Algebra.norm ℚ ((↑(C.u⁻¹) : CubicFieldQCbrt2) ^ 12 *
      algebraMap ℚ CubicFieldQCbrt2 W.Δ) =
      ((Algebra.norm ℚ (↑(C.u⁻¹) : CubicFieldQCbrt2)) ^ 4 * W.Δ) ^ 3 := by
    rw [map_mul, map_pow, Algebra.norm_algebraMap, cubicField_finrank]
    ring
  have hrhs : Algebra.norm ℚ ((-432 : CubicFieldQCbrt2) * cubicSexticParam ^ 2) =
      (-432 : ℚ) ^ 3 * (4 * (n₁ : ℚ) ^ 2) := by
    have hm432 : (-432 : CubicFieldQCbrt2) = algebraMap ℚ CubicFieldQCbrt2 (-432) := by simp
    rw [map_mul, hm432, Algebra.norm_algebraMap, cubicField_finrank, map_pow, hnorm_B]
    ring
  rw [hlhs, hrhs] at hnorm_Δ
  let q_rat : ℚ := ((Algebra.norm ℚ (↑(C.u⁻¹) : CubicFieldQCbrt2)) ^ 4 * W.Δ) / (-432)
  have hq_cube : q_rat ^ 3 = (if true then 4 else 2) * (n₁ : ℚ) ^ 2 := by
    dsimp [q_rat]; rw [div_pow]
    apply (div_eq_iff (by norm_num : (-432 : ℚ) ^ 3 ≠ 0)).mpr
    linear_combination hnorm_Δ
  exact rat_cube_ne_two_mul_odd_sq hn₁_odd q_rat true hq_cube

/-- Explicit `ℚ(∛2)`-rational point `P_K = (1 / 4, (1 + 32 θ) / 8)` on `cubicSexticTwistCurve`. -/
def cubicSexticTwistPoint : cubicSexticTwistCurve.toAffine.Point :=
  Point.some (1 / 4) ((1 + 32 * AdjoinRoot.root cubicPoly2) / 8)
    ((cubicSexticTwistCurve.toAffine.equation_iff_nonsingular).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [cubicSexticTwistCurve, shortWeierstrassCurve, cubicSexticParam]
      ring))

private theorem exists_dyadic_finitePlace_cubic :
    ∃ v₀ : FinitePlace CubicFieldQCbrt2,
      (1 / 8 : ℝ) ≤ v₀ (2 : CubicFieldQCbrt2) ∧ v₀ (2 : CubicFieldQCbrt2) < 1 := by
  classical
  have h2_ne : (2 : CubicFieldQCbrt2) ≠ 0 := by norm_num
  have hprod := FinitePlace.prod_eq_inv_abs_norm h2_ne
  have hnorm2 : Algebra.norm ℚ (2 : CubicFieldQCbrt2) = 8 := by
    have h2 : (2 : CubicFieldQCbrt2) = algebraMap ℚ CubicFieldQCbrt2 2 := by simp
    rw [h2, Algebra.norm_algebraMap, cubicField_finrank]; norm_num
  rw [hnorm2] at hprod
  have hprod_val : (∏ᶠ v : FinitePlace CubicFieldQCbrt2, v (2 : CubicFieldQCbrt2)) = 1 / 8 := by
    simpa [Rat.cast_ofNat] using hprod
  have hfin_supp := FinitePlace.hasFiniteMulSupport h2_ne
  let S : Finset (FinitePlace CubicFieldQCbrt2) := hfin_supp.toFinset
  have hprod_fin :
      (∏ᶠ v : FinitePlace CubicFieldQCbrt2, v (2 : CubicFieldQCbrt2)) =
        ∏ v ∈ S, v (2 : CubicFieldQCbrt2) :=
    finprod_eq_prod_of_mulSupport_subset _ (by intro v hv; exact hfin_supp.mem_toFinset.mpr hv)
  rw [hprod_fin] at hprod_val
  have hv_le1 : ∀ v : FinitePlace CubicFieldQCbrt2, v (2 : CubicFieldQCbrt2) ≤ 1 := fun v ↦ by
    simpa using finitePlace_intCast_le_one v 2
  have hv_pos : ∀ v : FinitePlace CubicFieldQCbrt2, 0 < v (2 : CubicFieldQCbrt2) := fun v ↦
    FinitePlace.pos_iff.mpr h2_ne
  have hex_lt : ∃ v₀ ∈ S, v₀ (2 : CubicFieldQCbrt2) < 1 := by
    by_contra! hall
    have h1 : (∏ v ∈ S, v (2 : CubicFieldQCbrt2)) = 1 :=
      Finset.prod_eq_one fun v hv ↦ le_antisymm (hv_le1 v) (hall v hv)
    linarith
  obtain ⟨v₀, hv₀_mem, hv₀_lt⟩ := hex_lt
  refine ⟨v₀, ?_, hv₀_lt⟩
  have hsplit :
      (∏ v ∈ S, v (2 : CubicFieldQCbrt2)) =
        (∏ v ∈ S.erase v₀, v (2 : CubicFieldQCbrt2)) * v₀ (2 : CubicFieldQCbrt2) :=
    (Finset.prod_erase_mul S (fun v ↦ v (2 : CubicFieldQCbrt2)) hv₀_mem).symm
  have herase_le1 : (∏ v ∈ S.erase v₀, v (2 : CubicFieldQCbrt2)) ≤ 1 := by
    have hfin_le : ∀ T : Finset (FinitePlace CubicFieldQCbrt2),
        (0 : ℝ) ≤ ∏ v ∈ T, v (2 : CubicFieldQCbrt2) ∧
          (∏ v ∈ T, v (2 : CubicFieldQCbrt2)) ≤ 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert w T' hw ih =>
        rw [Finset.prod_insert hw]
        refine ⟨mul_nonneg (hv_pos w).le ih.1, ?_⟩
        nlinarith [hv_pos w, hv_le1 w, ih.1, ih.2]
    exact (hfin_le (S.erase v₀)).2
  have hle : (∏ v ∈ S, v (2 : CubicFieldQCbrt2)) ≤ v₀ (2 : CubicFieldQCbrt2) := by
    rw [hsplit]
    calc (∏ v ∈ S.erase v₀, v (2 : CubicFieldQCbrt2)) * v₀ (2 : CubicFieldQCbrt2)
        ≤ 1 * v₀ (2 : CubicFieldQCbrt2) :=
          mul_le_mul_of_nonneg_right herase_le1 (hv_pos v₀).le
      _ = v₀ (2 : CubicFieldQCbrt2) := one_mul _
  linarith

theorem cubicSexticTwistPoint_not_isOfFinAddOrder :
    ¬ IsOfFinAddOrder cubicSexticTwistPoint := by
  classical
  obtain ⟨v₀, hv₀_ge, hv₀_lt⟩ := exists_dyadic_finitePlace_cubic
  let Lv := v₀.maximalIdeal.adicCompletion CubicFieldQCbrt2
  let emb : CubicFieldQCbrt2 →+* Lv := FinitePlace.embedding v₀.maximalIdeal
  have _ : CharZero Lv := charZero_of_injective_ringHom emb.injective
  have hnorm_eq : ∀ x : CubicFieldQCbrt2, ‖emb x‖ = v₀ x := FinitePlace.norm_embedding_eq v₀
  let θ : CubicFieldQCbrt2 := AdjoinRoot.root cubicPoly2
  have hv₀_θ_le1 : v₀ θ ≤ 1 := by
    by_contra! hgt
    have hpow : 1 < (v₀ θ) ^ 3 := one_lt_pow₀ hgt (by decide : 3 ≠ 0)
    have hcube : (v₀ θ) ^ 3 = v₀ (2 : CubicFieldQCbrt2) := by
      rw [← map_pow, cubicRoot_cube]
    linarith
  let A_v : Lv := emb 0
  let B_v : Lv := emb cubicSexticParam
  have hA_v : ‖A_v‖ ≤ 1 := by simp [A_v]
  have hB_v : ‖B_v‖ ≤ 1 := by
    dsimp [B_v, cubicSexticParam]
    rw [hnorm_eq]
    refine (FinitePlace.add_le v₀ θ (16 * θ ^ 2)).trans (max_le hv₀_θ_le1 ?_)
    rw [map_mul, map_pow]
    have h16 : v₀ (16 : CubicFieldQCbrt2) ≤ 1 := by simpa using finitePlace_intCast_le_one v₀ 16
    have hθ2 : (v₀ θ) ^ 2 ≤ 1 := pow_le_one₀ (apply_nonneg v₀ θ) hv₀_θ_le1
    nlinarith [apply_nonneg v₀ (16 : CubicFieldQCbrt2), sq_nonneg (v₀ θ)]
  have hprime_lb : ∀ q : ℕ, q.Prime → (1 / 8 : ℝ) ≤ ‖(q : Lv)‖ := by
    intro q hqp
    have hq_norm : ‖(q : Lv)‖ = v₀ (q : CubicFieldQCbrt2) := by
      rw [← map_natCast emb q, hnorm_eq]
    rw [hq_norm]
    by_cases hq2 : q = 2
    · subst hq2; simpa using hv₀_ge
    · have hcop : IsCoprime (2 : ℤ) (q : ℤ) :=
        (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp Nat.prime_two)).mpr fun hdvd ↦ by
          have hd_nat : 2 ∣ q := Int.ofNat_dvd.mp hdvd
          rcases (Nat.dvd_prime hqp).mp hd_nat with h1 | h2
          · omega
          · exact hq2 h2.symm
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : (1 : ℝ) ≤ max (v₀ ((a : CubicFieldQCbrt2) * 2))
          (v₀ ((b : CubicFieldQCbrt2) * q)) := by
        have hab_K : (a : CubicFieldQCbrt2) * 2 + (b : CubicFieldQCbrt2) * q = 1 := by
          exact_mod_cast hab
        have hmap1 : v₀ (1 : CubicFieldQCbrt2) = 1 := map_one v₀
        rw [← hmap1, ← hab_K]
        exact FinitePlace.add_le v₀ _ _
      have ha2_lt : v₀ ((a : CubicFieldQCbrt2) * 2) < 1 := by
        rw [map_mul]
        have ha : v₀ (a : CubicFieldQCbrt2) ≤ 1 := finitePlace_intCast_le_one v₀ a
        nlinarith [apply_nonneg v₀ (a : CubicFieldQCbrt2), apply_nonneg v₀ (2 : CubicFieldQCbrt2)]
      have hbq_ge1 : (1 : ℝ) ≤ v₀ ((b : CubicFieldQCbrt2) * q) := by
        rcases le_max_iff.mp h1 with h2 | hq'
        · linarith
        · exact hq'
      rw [map_mul] at hbq_ge1
      have hb : v₀ (b : CubicFieldQCbrt2) ≤ 1 := finitePlace_intCast_le_one v₀ b
      have hq_ge1 : (1 : ℝ) ≤ v₀ (q : CubicFieldQCbrt2) := by
        nlinarith [apply_nonneg v₀ (q : CubicFieldQCbrt2)]
      linarith
  have hnsmul_ne0 : ∀ (n : ℕ), 1 ≤ n →
      ∀ {Q : (shortWeierstrassCurve A_v B_v).toAffine.Point},
        (∃ x y hns, Q = Point.some x y hns ∧ 4 ≤ ‖x‖) → n • Q ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn_ge1 Q ⟨x, y, hns, hQ, hx4⟩
      by_cases hn1 : n = 1
      · subst hn1; rw [one_nsmul, hQ]; exact fun h0 ↦ nomatch h0
      · let q := n.minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqdvd : q ∣ n := Nat.minFac_dvd n
        let m := n / q
        have hqm : q * m = n := Nat.mul_div_cancel' hqdvd
        have hm_lt : m < n := Nat.div_lt_self (by omega) hqp.one_lt
        have hm_ge1 : 1 ≤ m := by
          refine Nat.one_le_iff_ne_zero.mpr fun hm_z ↦ ?_
          have hn_z : n = 0 := by rw [← hqm, hm_z, mul_zero]
          omega
        have hmQ_ne0 : m • Q ≠ 0 := ih m hm_lt hm_ge1 ⟨x, y, hns, hQ, hx4⟩
        have hx1 : 1 < ‖x‖ := by linarith
        obtain ⟨_, _, _, hz_sq, hz_pos, hz_lt, _⟩ :=
          ultrametric_norm_y_sq_eq_cube_of_one_lt hA_v hB_v hns.1 hx1
        let r : ℝ := ‖-x / y‖
        have hr_pos : 0 < r := hz_pos
        have hr_lt : r < 1 := hz_lt
        have hQ_disk : inUltrametricFormalDisk A_v B_v r Q :=
          Or.inr ⟨x, y, hns, hQ, hx1, le_of_eq (by rw [hQ]; rfl)⟩
        have hm_disk := (ultrametricFormalDisk_nsmul hA_v hB_v hr_pos.le hr_lt hQ_disk m).1
        rcases hm_disk with hm0 | ⟨x', y', hns', hm_pt, hx'1, hz'_le⟩
        · exact (hmQ_ne0 hm0).elim
        · intro hn0
          have hq_mQ : q • Point.some x' y' hns' = 0 := by
            rw [← hm_pt, ← mul_nsmul', hqm]; exact hn0
          obtain ⟨_, _, _, hz'_sq, _, _, _⟩ :=
            ultrametric_norm_y_sq_eq_cube_of_one_lt hA_v hB_v hns'.1 hx'1
          have hz'_eq : shortPointZ (m • Q) = -x' / y' := by rw [hm_pt]; rfl
          rw [hz'_eq] at hz'_le
          have hinv_le : ‖x'‖⁻¹ ≤ ‖x‖⁻¹ := by
            rw [← hz'_sq, ← hz_sq]
            nlinarith [norm_nonneg (-x' / y')]
          have hx_pos : 0 < ‖x‖ := by linarith
          have hx'_pos : 0 < ‖x'‖ := zero_lt_one.trans hx'1
          have hx'_ge4 : 4 ≤ ‖x'‖ :=
            hx4.trans ((inv_le_inv₀ hx'_pos hx_pos).mp hinv_le)
          have htors :=
            ultrametric_torsion_norm_sq_mul_natCast_le_one hA_v hB_v hns' hx'1 hq_mQ
          have hq_lb : (1 / 8 : ℝ) ≤ ‖(q : Lv)‖ := hprime_lb q hqp
          have hx'2_ge : (16 : ℝ) ≤ ‖x'‖ ^ 2 := by nlinarith
          have hgt1 : (1 : ℝ) < ‖x'‖ ^ 2 * ‖(q : Lv)‖ := by
            nlinarith
          linarith
  -- Transfer `cubicSexticTwistPoint` to `shortWeierstrassCurve A_v B_v` via `emb.toAlgebra`:
  let _ : Algebra CubicFieldQCbrt2 Lv := emb.toAlgebra
  have hbc_K : cubicSexticTwistCurve.toAffine.baseChange CubicFieldQCbrt2 =
      cubicSexticTwistCurve.toAffine := by
    ext <;> simp [Affine.baseChange]
  have hbc_Lv : cubicSexticTwistCurve.toAffine.baseChange Lv =
      (shortWeierstrassCurve A_v B_v).toAffine := by
    have halg : ∀ z : CubicFieldQCbrt2, algebraMap CubicFieldQCbrt2 Lv z = emb z := fun _ ↦ rfl
    ext <;> simp [Affine.baseChange, cubicSexticTwistCurve, shortWeierstrassCurve, A_v, B_v, halg]
  let φ_v : cubicSexticTwistCurve.toAffine.Point →+
      (shortWeierstrassCurve A_v B_v).toAffine.Point :=
    (affineCurveEqPointEquiv hbc_Lv).toAddMonoidHom.comp
      ((Point.map (W' := cubicSexticTwistCurve.toAffine)
        (Algebra.ofId CubicFieldQCbrt2 Lv)).comp
        (affineCurveEqPointEquiv hbc_K).symm.toAddMonoidHom)
  have hns_K : cubicSexticTwistCurve.toAffine.Nonsingular
      (1 / 4) ((1 + 32 * θ) / 8) :=
    (cubicSexticTwistCurve.toAffine.equation_iff_nonsingular).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [cubicSexticTwistCurve, shortWeierstrassCurve, cubicSexticParam, θ]
      ring)
  let _ : (shortWeierstrassCurve A_v B_v).IsElliptic := by
    constructor
    have hΔ_eq : (shortWeierstrassCurve A_v B_v).Δ = emb cubicSexticTwistCurve.Δ := by
      dsimp [shortWeierstrassCurve, cubicSexticTwistCurve, A_v, B_v, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      simp [map_ofNat]
    refine (Units.mk0 (shortWeierstrassCurve A_v B_v).Δ ?_).isUnit
    rw [hΔ_eq]
    exact fun h0 ↦ cubicSexticTwistCurve_isElliptic.1.ne_zero
      (emb.injective (h0.trans (map_zero emb).symm))
  have hns_v : (shortWeierstrassCurve A_v B_v).toAffine.Nonsingular
      (emb (1 / 4)) (emb ((1 + 32 * θ) / 8)) :=
    ((shortWeierstrassCurve A_v B_v).toAffine.equation_iff_nonsingular).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      dsimp [shortWeierstrassCurve, A_v, B_v, cubicSexticParam]
      simp only [map_zero, map_one, map_add, map_mul, map_div₀, map_pow, map_ofNat]
      ring)
  have hEqv_some : ∀ {F : Type} [Field F] [DecidableEq F]
      {C₁ C₂ : WeierstrassCurve.Affine F} (hC : C₁ = C₂) (x' y' : F)
      (h₁ : C₁.Nonsingular x' y') (h₂ : C₂.Nonsingular x' y'),
      affineCurveEqPointEquiv hC (Point.some x' y' h₁) = Point.some x' y' h₂ := by
    intro F _ _ C₁ C₂ hC x' y' h₁ h₂; subst hC; rfl
  have hEqv_symm_some : ∀ {F : Type} [Field F] [DecidableEq F]
      {C₁ C₂ : WeierstrassCurve.Affine F} (hC : C₁ = C₂) (x' y' : F)
      (h₂ : C₂.Nonsingular x' y') (h₁ : C₁.Nonsingular x' y'),
      (affineCurveEqPointEquiv hC).symm (Point.some x' y' h₂) = Point.some x' y' h₁ := by
    intro F _ _ C₁ C₂ hC x' y' h₂ h₁; subst hC; rfl
  have hφ_eq : φ_v cubicSexticTwistPoint =
      Point.some (emb (1 / 4)) (emb ((1 + 32 * θ) / 8)) hns_v := by
    have hns_bcK : (cubicSexticTwistCurve.toAffine.baseChange CubicFieldQCbrt2).Nonsingular
        (1 / 4) ((1 + 32 * θ) / 8) := hbc_K.symm ▸ hns_K
    have h1 : (affineCurveEqPointEquiv hbc_K).symm cubicSexticTwistPoint =
        Point.some (1 / 4) ((1 + 32 * θ) / 8) hns_bcK :=
      hEqv_symm_some hbc_K (1 / 4 : CubicFieldQCbrt2) ((1 + 32 * θ) / 8) _ hns_bcK
    dsimp [φ_v]
    rw [h1, Point.map_some]
    exact hEqv_some hbc_Lv _ _ _ hns_v
  have hx_ge4 : 4 ≤ ‖emb (1 / 4)‖ := by
    have h2inv_gt1 : 1 < ‖emb ((2 : CubicFieldQCbrt2)⁻¹)‖ := by
      rw [hnorm_eq, map_inv₀]
      have hpos : 0 < v₀ (2 : CubicFieldQCbrt2) := by linarith
      exact (one_lt_inv₀ hpos).mpr hv₀_lt
    have h2inv_ge2 : 2 ≤ ‖emb ((2 : CubicFieldQCbrt2)⁻¹)‖ :=
      FinitePlace.two_le_norm_of_one_lt_norm CubicFieldQCbrt2 _ h2inv_gt1
    have hquarter : (1 / 4 : CubicFieldQCbrt2) = ((2 : CubicFieldQCbrt2)⁻¹) ^ 2 := by norm_num
    rw [hquarter, map_pow, norm_pow]
    nlinarith
  intro hfin
  obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  have hn_v : n • φ_v cubicSexticTwistPoint = 0 := by
    rw [← map_nsmul, hn0, map_zero]
  exact hnsmul_ne0 n hn_pos ⟨_, _, hns_v, hφ_eq, hx_ge4⟩ hn_v

/-- Non-vacuity check 2: canonical-height and full Mordell–Weil BSD regulator transcendence on the
intrinsic non-rational `j = 0` sextic twist `y² = x³ + (θ + 16 θ²)` over `K = ℚ(∛2)`. -/
theorem cubicSexticTwist_height_and_regulator_transcendental :
    (∀ (W : WeierstrassCurve ℚ) (C : VariableChange CubicFieldQCbrt2),
      C • (W.baseChange CubicFieldQCbrt2) ≠ cubicSexticTwistCurve) ∧
    Transcendental ℚ
      (numberFieldNeronTateHeight cubicSexticTwistCurve cubicSexticTwistPoint) ∧
    Transcendental ℚ (mordellWeilRegulator cubicSexticTwistCurve) :=
  ⟨cubicSexticTwistCurve_not_variableChange_baseChange,
   transcendental_numberFieldNeronTateHeight_of_j_zero_or_1728
      cubicSexticTwistCurve (Or.inl cubicSexticTwistCurve_j)
      cubicSexticTwistPoint_not_isOfFinAddOrder,
   transcendental_mordellWeilRegulator_of_j_zero_or_1728
      cubicSexticTwistCurve (Or.inl cubicSexticTwistCurve_j)
      (finrank_point_pos_of_not_isOfFinAddOrder _ cubicSexticTwistPoint_not_isOfFinAddOrder)⟩

end NonVacuityChecks

end TruthMines.CmNumberFieldBsdRegulator

end
