/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.TwoPiSqFloor
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Bases
public import Mathlib.Tactic.NoncommRing

/-!
# Unconditional Global Stationary Action Gap and Attainment of Minimal Non-Trivial Stationary Action on `ℤ⁴` (Clauses 4 and 5)

Combines Clauses 1, 2, and 3 with the converse 6-plaquette `SU(2)` Euler–Lagrange characterization
(`isStationaryWilsonZ4_of_eulerLagrange`), `ℤ⁴` translation invariance, and sequential compactness
of `LinkField (SUN 2)` (`SUN 2` compact second-countable from `TruthMines.Core`, `LinkZ4` countable)
to remove all small-plaquette-defect hypotheses globally on `ℤ⁴`:
- **Clause 4** (`global_stationary_action_gap_su2`):
  Every non-pure-gauge stationary `SU(2)` link configuration `U` on `ℤ⁴` (with no plaquette-defect
  or chirality hypothesis) satisfies `1 / 180000 < wilsonDefectActionZ4 U`.
- **Clause 5** (`exists_minimal_stationary_not_pureGauge_su2`):
  There exists a non-pure-gauge stationary `SU(2)` link configuration `U_min` on `ℤ⁴` attaining the
  global infimum of `wilsonDefectActionZ4` over all non-pure-gauge stationary `SU(2)` configurations,
  with `1 / 180000 < wilsonDefectActionZ4 U_min ∧ wilsonDefectActionZ4 U_min ≤ 12`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open Set Filter Topology Matrix
open scoped BigOperators Matrix

/-! ### 1. Unconditional Global Stationary Action Gap on `ℤ⁴` (Clause 4) -/

/-- **Clause 4**: Unconditional global stationary action gap on `ℤ⁴` (removing all plaquette-defect
and chirality hypotheses). -/
theorem global_stationary_action_gap_su2 (U : LinkField (SUN 2))
    (hstat : IsStationaryWilsonZ4 U) (hnp : ¬ IsPureGaugeZ4 U) :
    (1 / 180000 : ℝ) < wilsonDefectActionZ4 U := by
  by_contra hle
  rw [not_lt] at hle
  have hδ : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ 1 / 180000 := fun p => by
    have hp := Summable.le_tsum hstat.1 p fun q _ => plaquetteDefectZ4_nonneg (by decide) U q
    exact le_trans hp hle
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hS_pi : wilsonDefectActionZ4 U ≤ 12 * Real.pi ^ 2 / 11 := by
    have h9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    linarith
  exact hnp (small_curvature_vacuum_isolation_twelve_pi_sq_div_eleven U hstat hδ hS_pi)

/-! ### 2. Converse 6-Plaquette `SU(2)` Euler–Lagrange Characterization -/

/-- Linearized first variation of `plaquetteHolonomyZ4` at `U` along tangent field `A`. -/
noncomputable def plaqDerivMat (U : LinkField (SUN 2))
    (A : LinkZ4 → Matrix (Fin 2) (Fin 2) ℂ) (p : PlaquetteZ4) : Matrix (Fin 2) (Fin 2) ℂ :=
  let e₁ : LinkZ4 := (p.1.1, p.1.2.1)
  let e₂ : LinkZ4 := (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)
  let e₃ : LinkZ4 := (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)
  let e₄ : LinkZ4 := (p.1.1, p.1.2.2)
  A e₁ * (U e₂).1 * ((U e₃).1)ᴴ * ((U e₄).1)ᴴ +
    (U e₁).1 * A e₂ * ((U e₃).1)ᴴ * ((U e₄).1)ᴴ +
    (U e₁).1 * (U e₂).1 * (A e₃)ᴴ * ((U e₄).1)ᴴ +
    (U e₁).1 * (U e₂).1 * ((U e₃).1)ᴴ * (A e₄)ᴴ

/-- Linearized first variation of `plaquetteDefectZ4` at `U` along tangent field `A`. -/
noncomputable def plaqDefectDeriv (U : LinkField (SUN 2))
    (A : LinkZ4 → Matrix (Fin 2) (Fin 2) ℂ) (p : PlaquetteZ4) : ℝ :=
  -(plaqDerivMat U A p).trace.re / 2

private theorem sun2_inv_coe (M : SUN 2) : (M⁻¹).1 = (M.1)ᴴ := rfl

private theorem hasDerivAt_mat2_mul {M N : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {M' N' : Matrix (Fin 2) (Fin 2) ℂ} {t₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀)
    (hN : ∀ i j, HasDerivAt (fun t => N t i j) (N' i j) t₀) :
    ∀ i j, HasDerivAt (fun t => (M t * N t) i j) ((M' * N t₀ + M t₀ * N') i j) t₀ := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hM i k).mul (hN k j)

private theorem hasDerivAt_mat2_conjTranspose {M : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {M' : Matrix (Fin 2) (Fin 2) ℂ} {t₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    ∀ i j, HasDerivAt (fun t => (M t)ᴴ i j) ((M')ᴴ i j) t₀ := by
  intro i j
  simp only [Matrix.conjTranspose_apply]
  exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t₀ (hM j i)

theorem hasDerivAt_plaquetteDefectZ4_of_tangent (U : LinkField (SUN 2))
    {γ : ℝ → LinkField (SUN 2)} (hγ0 : γ 0 = U)
    {A : LinkZ4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ (e : LinkZ4) (i j : Fin 2), HasDerivAt (fun t : ℝ => (γ t e).1 i j) (A e i j) 0)
    (p : PlaquetteZ4) :
    HasDerivAt (fun t : ℝ => plaquetteDefectZ4 (γ t) p) (plaqDefectDeriv U A p) 0 := by
  let e₁ : LinkZ4 := (p.1.1, p.1.2.1)
  let e₂ : LinkZ4 := (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)
  let e₃ : LinkZ4 := (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)
  let e₄ : LinkZ4 := (p.1.1, p.1.2.2)
  have hd12 := hasDerivAt_mat2_mul (hA e₁) (hA e₂)
  have hd123 := hasDerivAt_mat2_mul hd12 (hasDerivAt_mat2_conjTranspose (hA e₃))
  have hd1234 := hasDerivAt_mat2_mul hd123 (hasDerivAt_mat2_conjTranspose (hA e₄))
  have hhol_eq : ∀ t : ℝ, (plaquetteHolonomyZ4 (γ t) p).1 =
      ((γ t e₁).1 * (γ t e₂).1) * ((γ t e₃).1)ᴴ * ((γ t e₄).1)ᴴ := fun t => by
    unfold plaquetteHolonomyZ4
    simp only [Submonoid.coe_mul, sun2_inv_coe, e₁, e₂, e₃, e₄]
  have hderiv_mat : ((((A e₁ * (γ 0 e₂).1 + (γ 0 e₁).1 * A e₂) * ((γ 0 e₃).1)ᴴ +
        ((γ 0 e₁).1 * (γ 0 e₂).1) * (A e₃)ᴴ) * ((γ 0 e₄).1)ᴴ +
      (((γ 0 e₁).1 * (γ 0 e₂).1) * ((γ 0 e₃).1)ᴴ) * (A e₄)ᴴ)) = plaqDerivMat U A p := by
    rw [hγ0]
    unfold plaqDerivMat
    dsimp only [e₁, e₂, e₃, e₄]
    noncomm_ring
  have hd00 := hd1234 0 0
  have hd11 := hd1234 1 1
  rw [hderiv_mat] at hd00 hd11
  have htr : HasDerivAt (fun t : ℝ => (plaquetteHolonomyZ4 (γ t) p).1.trace.re)
      (plaqDerivMat U A p).trace.re 0 := by
    have hfun : (fun t : ℝ => (plaquetteHolonomyZ4 (γ t) p).1.trace.re) =
        fun t : ℝ => ((((γ t e₁).1 * (γ t e₂).1) * ((γ t e₃).1)ᴴ * ((γ t e₄).1)ᴴ) 0 0 +
          (((γ t e₁).1 * (γ t e₂).1) * ((γ t e₃).1)ᴴ * ((γ t e₄).1)ᴴ) 1 1).re := by
      funext t; rw [hhol_eq t]; simp [Matrix.trace, Fin.sum_univ_two]
    rw [hfun]
    have hdc := hd00.add hd11
    have hdr : HasDerivAt
        (fun t : ℝ => ((((γ t e₁).1 * (γ t e₂).1) * ((γ t e₃).1)ᴴ * ((γ t e₄).1)ᴴ) 0 0 +
          (((γ t e₁).1 * (γ t e₂).1) * ((γ t e₃).1)ᴴ * ((γ t e₄).1)ᴴ) 1 1).re)
        ((plaqDerivMat U A p 0 0 + plaqDerivMat U A p 1 1).re) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdc
    have htr_val : (plaqDerivMat U A p 0 0 + plaqDerivMat U A p 1 1).re =
        (plaqDerivMat U A p).trace.re := by
      simp [Matrix.trace, Fin.sum_univ_two]
    rwa [htr_val] at hdr
  unfold plaquetteDefectZ4 plaqDefectDeriv
  have hdiv := htr.div_const (2 : ℝ)
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hdiv using 1
  simp [neg_div]

theorem plaqDefectDeriv_zero (U : LinkField (SUN 2)) (p : PlaquetteZ4) :
    plaqDefectDeriv U 0 p = 0 := by
  unfold plaqDefectDeriv plaqDerivMat
  simp

theorem plaqDefectDeriv_add (U : LinkField (SUN 2))
    (A₁ A₂ : LinkZ4 → Matrix (Fin 2) (Fin 2) ℂ) (p : PlaquetteZ4) :
    plaqDefectDeriv U (A₁ + A₂) p = plaqDefectDeriv U A₁ p + plaqDefectDeriv U A₂ p := by
  unfold plaqDefectDeriv
  have hm : plaqDerivMat U (A₁ + A₂) p = plaqDerivMat U A₁ p + plaqDerivMat U A₂ p := by
    unfold plaqDerivMat
    simp only [Pi.add_apply, Matrix.conjTranspose_add]
    noncomm_ring
  rw [hm, Matrix.trace_add, Complex.add_re]
  ring

theorem plaqDefectDeriv_real_smul (U : LinkField (SUN 2)) (r : ℝ)
    (A : LinkZ4 → Matrix (Fin 2) (Fin 2) ℂ) (p : PlaquetteZ4) :
    plaqDefectDeriv U (fun e => (r : ℂ) • A e) p = r * plaqDefectDeriv U A p := by
  unfold plaqDefectDeriv
  have hm : plaqDerivMat U (fun e => (r : ℂ) • A e) p = (r : ℂ) • plaqDerivMat U A p := by
    unfold plaqDerivMat
    have hr_star : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    simp only [Matrix.conjTranspose_smul, hr_star, Matrix.smul_mul, Matrix.mul_smul, smul_add]
  rw [hm, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
  ring

theorem plaqDefectDeriv_finset_sum {ι : Type*} (s : Finset ι) (U : LinkField (SUN 2))
    (A : ι → LinkZ4 → Matrix (Fin 2) (Fin 2) ℂ) (p : PlaquetteZ4) :
    plaqDefectDeriv U (fun e => ∑ k ∈ s, A k e) p = ∑ k ∈ s, plaqDefectDeriv U (A k) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun _ : LinkZ4 => (0 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := rfl
      simp [h0, plaqDefectDeriv_zero]
  | @insert a s ha ih =>
      have hfun : (fun e : LinkZ4 => ∑ k ∈ insert a s, A k e) =
          A a + fun e => ∑ k ∈ s, A k e := by
        funext e; simp [Finset.sum_insert ha]
      rw [hfun, plaqDefectDeriv_add, ih, Finset.sum_insert ha]

/-- Single-link basis tangent field `e ↦ (if e = e₀ then su2Gen c * U(e₀) else 0)`. -/
def basisTangent (U : LinkField (SUN 2)) (e₀ : LinkZ4) (c : Fin 3) :
    LinkZ4 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun e => if e = e₀ then su2Gen c * (U e₀).1 else 0

private theorem hasDerivAt_singleLinkCurve_entry (U : LinkField (SUN 2)) (e₀ : LinkZ4) (c : Fin 3)
    (e : LinkZ4) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (singleLinkCurve U e₀ c t e).1 i j)
      (basisTangent U e₀ c e i j) 0 := by
  by_cases h : e = e₀
  · subst h
    have hc : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (0 : ℂ) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) ((-Real.sin 0 : ℝ) : ℂ) 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_cos 0)
      rwa [Real.sin_zero, neg_zero, Complex.ofReal_zero] at h1
    have hs : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Real.cos 0 : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_sin 0)
    rw [Real.cos_zero, Complex.ofReal_one] at hs
    have hrot : ∀ p q : Fin 2,
        HasDerivAt (fun t : ℝ => su2RotMat c t p q) (su2Gen c p q) 0 := fun p q => by
      have heq : (fun t : ℝ => su2RotMat c t p q) =
          fun t : ℝ => (Real.cos t : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) p q +
            (Real.sin t : ℂ) * su2Gen c p q := by
        funext t; simp [su2RotMat]
      rw [heq]
      convert (hc.mul_const _).add (hs.mul_const _) using 1
      ring
    have heq : (fun t : ℝ => (singleLinkCurve U e c t e).1 i j) =
        fun t : ℝ => ∑ k : Fin 2, su2RotMat c t i k * (U e).1 k j := by
      funext t; simp [singleLinkCurve, su2RotSUN, Matrix.mul_apply]
    rw [heq]
    have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun k _ =>
      (hrot i k).mul_const ((U e).1 k j)
    have hval : (∑ k : Fin 2, su2Gen c i k * (U e).1 k j) = basisTangent U e c e i j := by
      simp [basisTangent, Matrix.mul_apply]
    rwa [hval] at hd
  · have heq : (fun t : ℝ => (singleLinkCurve U e₀ c t e).1 i j) = fun _ => (U e).1 i j := by
      funext t; simp [singleLinkCurve, h]
    rw [heq]
    simpa [basisTangent, h] using hasDerivAt_const (0 : ℝ) ((U e).1 i j)

private theorem plaqDefectDeriv_basisTangent_eq_zero_of_notMem (U : LinkField (SUN 2))
    (e₀ : LinkZ4) (c : Fin 3) {p : PlaquetteZ4} (hp : p ∉ incidentPlaquettesZ4 e₀) :
    plaqDefectDeriv U (basisTangent U e₀ c) p = 0 := by
  have h1 : (p.1.1, p.1.2.1) ≠ e₀ := fun h => hp (h ▸ mem_incidentPlaquettesZ4_of_link1 p)
  have h2 : (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) ≠ e₀ :=
    fun h => hp (h ▸ mem_incidentPlaquettesZ4_of_link2 p)
  have h3 : (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) ≠ e₀ :=
    fun h => hp (h ▸ mem_incidentPlaquettesZ4_of_link3 p)
  have h4 : (p.1.1, p.1.2.2) ≠ e₀ := fun h => hp (h ▸ mem_incidentPlaquettesZ4_of_link4 p)
  unfold plaqDefectDeriv plaqDerivMat basisTangent
  simp [h1, h2, h3, h4]

/-- Direct evaluation of the single-link variation of `wilsonDefectActionZ4` along `singleLinkCurve`:
`∑_{p ∈ incidentPlaquettesZ4 (x₀, μ₀)} plaqDefectDeriv U (basisTangent U (x₀, μ₀) c) p` equals the
6-plaquette `su2Im` star sum. -/
theorem sum_plaqDefectDeriv_basisTangent_eq (U : LinkField (SUN 2))
    (x₀ : SiteZ4) (μ₀ : Fin 4) (c : Fin 3) :
    (∑ p ∈ incidentPlaquettesZ4 (x₀, μ₀),
      plaqDefectDeriv U (basisTangent U (x₀, μ₀) c) p) =
    ∑ ν ∈ Finset.univ.erase μ₀,
      (su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν) +
        su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν)) := by
  -- Evaluate `plaqDefectDeriv U (basisTangent U (x₀, μ₀) c)` on the 6 incident plaquettes:
  let fwdPlaq (ν : Fin 4) (h : ν ≠ μ₀) : PlaquetteZ4 :=
    if hlt : μ₀ < ν then mkPlaq x₀ μ₀ ν hlt
    else mkPlaq x₀ ν μ₀ (lt_of_le_of_ne (not_lt.mp hlt) h)
  let bwdPlaq (ν : Fin 4) (h : ν ≠ μ₀) : PlaquetteZ4 :=
    if hlt : μ₀ < ν then mkPlaq (unShiftSiteZ4 x₀ ν) μ₀ ν hlt
    else mkPlaq (unShiftSiteZ4 x₀ ν) ν μ₀ (lt_of_le_of_ne (not_lt.mp hlt) h)
  let S_star : Finset PlaquetteZ4 :=
    ((Finset.univ.erase μ₀).attach.image fun ν => fwdPlaq ν.1 (Finset.mem_erase.mp ν.2).1) ∪
    ((Finset.univ.erase μ₀).attach.image fun ν => bwdPlaq ν.1 (Finset.mem_erase.mp ν.2).1)
  have hsub : S_star ⊆ incidentPlaquettesZ4 (x₀, μ₀) := by
    intro p hp
    simp only [S_star, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hp
    rcases hp with ⟨ν, hν, rfl⟩ | ⟨ν, hν, rfl⟩
    · dsimp only [fwdPlaq]
      split_ifs with hlt
      · exact mem_incidentPlaquettesZ4_of_link1 (mkPlaq x₀ μ₀ ν hlt)
      · exact mem_incidentPlaquettesZ4_of_link4 (mkPlaq x₀ ν μ₀ _)
    · dsimp only [bwdPlaq]
      split_ifs with hlt
      · have hm := mem_incidentPlaquettesZ4_of_link3 (mkPlaq (unShiftSiteZ4 x₀ ν) μ₀ ν hlt)
        dsimp only [mkPlaq] at hm
        rwa [shiftSiteZ4_unShiftSiteZ4] at hm
      · have hm := mem_incidentPlaquettesZ4_of_link2
          (mkPlaq (unShiftSiteZ4 x₀ ν) ν μ₀ (lt_of_le_of_ne (not_lt.mp hlt) (Finset.mem_erase.mp hν).1))
        dsimp only [mkPlaq] at hm
        rwa [shiftSiteZ4_unShiftSiteZ4] at hm
  have hzero_outside : ∀ p ∉ S_star,
      plaqDefectDeriv U (basisTangent U (x₀, μ₀) c) p = 0 := fun p hp => by
    rcases p with ⟨⟨x, α, β⟩, hlt⟩
    have hne : α ≠ β := ne_of_lt hlt
    have hl1 : (x, α) ≠ (x₀, μ₀) := by
      rintro he; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      apply hp; simp only [S_star, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists]
      exact Or.inl ⟨β, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, by simp [fwdPlaq, hlt, mkPlaq]⟩
    have hl4 : (x, β) ≠ (x₀, μ₀) := by
      rintro he; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      apply hp; simp only [S_star, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists]
      have hnot : ¬ β < α := not_lt.mpr (le_of_lt hlt)
      exact Or.inl ⟨α, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, by simp [fwdPlaq, hnot, mkPlaq]⟩
    have hl3 : (shiftSiteZ4 x β, α) ≠ (x₀, μ₀) := by
      rintro he; rcases Prod.mk.inj he with ⟨hx, rfl⟩
      have hx' : x = unShiftSiteZ4 x₀ β := by rw [← hx, unShiftSiteZ4_shiftSiteZ4]
      subst hx'
      apply hp; simp only [S_star, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists]
      exact Or.inr ⟨β, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, by simp [bwdPlaq, hlt, mkPlaq]⟩
    have hl2 : (shiftSiteZ4 x α, β) ≠ (x₀, μ₀) := by
      rintro he; rcases Prod.mk.inj he with ⟨hx, rfl⟩
      have hx' : x = unShiftSiteZ4 x₀ α := by rw [← hx, unShiftSiteZ4_shiftSiteZ4]
      subst hx'
      apply hp; simp only [S_star, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists]
      have hnot : ¬ β < α := not_lt.mpr (le_of_lt hlt)
      exact Or.inr ⟨α, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, by simp [bwdPlaq, hnot, mkPlaq]⟩
    unfold plaqDefectDeriv plaqDerivMat basisTangent
    dsimp only; simp [hl1, hl2, hl3, hl4]
  rw [← Finset.sum_subset hsub (fun p _ hp => hzero_outside p hp)]
  have hdisj : Disjoint
      ((Finset.univ.erase μ₀).attach.image fun ν => fwdPlaq ν.1 (Finset.mem_erase.mp ν.2).1)
      ((Finset.univ.erase μ₀).attach.image fun ν => bwdPlaq ν.1 (Finset.mem_erase.mp ν.2).1) := by
    rw [Finset.disjoint_left]
    intro p hpf hpb
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hpf hpb
    rcases hpf with ⟨ν₁, _, h1⟩; rcases hpb with ⟨ν₂, _, h2⟩
    have hs1 : p.1.1 = x₀ := by rw [← h1]; dsimp only [fwdPlaq]; split_ifs <;> rfl
    have hs2 : p.1.1 = unShiftSiteZ4 x₀ ν₂ := by rw [← h2]; dsimp only [bwdPlaq]; split_ifs <;> rfl
    have hcon := congrFun (hs1.symm.trans hs2) ν₂
    simp [unShiftSiteZ4] at hcon; omega
  have hinj_f : ∀ a b : { ν : Fin 4 // ν ∈ Finset.univ.erase μ₀ },
      fwdPlaq a.1 (Finset.mem_erase.mp a.2).1 = fwdPlaq b.1 (Finset.mem_erase.mp b.2).1 → a = b := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    apply Subtype.ext; dsimp only at heq ⊢
    have ha_ne : a ≠ μ₀ := (Finset.mem_erase.mp ha).1
    have hb_ne : b ≠ μ₀ := (Finset.mem_erase.mp hb).1
    dsimp only [fwdPlaq] at heq
    split_ifs at heq with h1 h2 h2
    · exact (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).2
    · exfalso; exact ha_ne (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).2
    · exfalso; exact hb_ne (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).2.symm
    · exact (Prod.mk.inj (Prod.mk.inj (Subtype.mk.inj heq)).2).1
  have hinj_b : ∀ a b : { ν : Fin 4 // ν ∈ Finset.univ.erase μ₀ },
      bwdPlaq a.1 (Finset.mem_erase.mp a.2).1 = bwdPlaq b.1 (Finset.mem_erase.mp b.2).1 → a = b := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    apply Subtype.ext; dsimp only at heq ⊢
    have hsite : unShiftSiteZ4 x₀ a = unShiftSiteZ4 x₀ b := by
      have hs1 : (bwdPlaq a (Finset.mem_erase.mp ha).1).1.1 = unShiftSiteZ4 x₀ a := by
        dsimp only [bwdPlaq]; split_ifs <;> rfl
      have hs2 : (bwdPlaq b (Finset.mem_erase.mp hb).1).1.1 = unShiftSiteZ4 x₀ b := by
        dsimp only [bwdPlaq]; split_ifs <;> rfl
      rw [← hs1, heq, hs2]
    by_contra hab
    have hcon := congrFun hsite a
    simp [unShiftSiteZ4, Function.update_of_ne hab] at hcon
  dsimp only [S_star]
  rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => hinj_f a b h),
      Finset.sum_image (fun a _ b _ h => hinj_b a b h),
      ← Finset.sum_add_distrib,
      ← Finset.sum_attach (Finset.univ.erase μ₀)
        (fun ν => su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν) +
          su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν))]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hne : ν.1 ≠ μ₀ := (Finset.mem_erase.mp ν.2).1
  have htr_conj_re : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (Mᴴ).trace.re = M.trace.re := fun M => by
    simp [Matrix.trace, Fin.sum_univ_two]
  -- Forward star plaquette:
  have hfwd_val : plaqDefectDeriv U (basisTangent U (x₀, μ₀) c) (fwdPlaq ν.1 hne) =
      su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν.1) := by
    dsimp only [fwdPlaq]
    split_ifs with hlt
    · -- `μ₀ < ν.1`: `e₁ = (x₀, μ₀)`
      have h2 : (shiftSiteZ4 x₀ μ₀, ν.1) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      have h3 : (shiftSiteZ4 x₀ ν.1, μ₀) ≠ (x₀, μ₀) := fun h => by
        have hc1 := congrFun (Prod.mk.inj h).1 ν.1; simp [shiftSiteZ4] at hc1
      have h4 : (x₀, ν.1) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      unfold plaqDefectDeriv plaqDerivMat basisTangent su2Im orientedPlaquetteZ4 mkPlaq
      dsimp only
      simp only [↓reduceIte, h2, h3, h4, Matrix.conjTranspose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, Submonoid.coe_mul, sun2_inv_coe,
        Matrix.mul_assoc]
    · -- `ν.1 < μ₀`: `e₄ = (x₀, μ₀)`
      have h1 : (x₀, ν.1) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      have h2 : (shiftSiteZ4 x₀ ν.1, μ₀) ≠ (x₀, μ₀) := fun h => by
        have hc1 := congrFun (Prod.mk.inj h).1 ν.1; simp [shiftSiteZ4] at hc1
      have h3 : (shiftSiteZ4 x₀ μ₀, ν.1) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      unfold plaqDefectDeriv plaqDerivMat basisTangent su2Im orientedPlaquetteZ4 mkPlaq
      dsimp only
      simp only [↓reduceIte, h1, h2, h3, Matrix.conjTranspose_zero,
        Matrix.mul_zero, Matrix.zero_mul, zero_add, Submonoid.coe_mul, sun2_inv_coe]
      rw [Matrix.conjTranspose_mul, su2Gen_conjTranspose]
      have hconj : ((su2Gen c * ((U (x₀, μ₀)).1 * ((U (shiftSiteZ4 x₀ μ₀, ν.1)).1 *
            (((U (shiftSiteZ4 x₀ ν.1, μ₀)).1)ᴴ * ((U (x₀, ν.1)).1)ᴴ))))).trace.re =
          (((U (x₀, ν.1)).1 * (U (shiftSiteZ4 x₀ ν.1, μ₀)).1 *
              ((U (shiftSiteZ4 x₀ μ₀, ν.1)).1)ᴴ * (((U (x₀, μ₀)).1)ᴴ * (-su2Gen c)))).trace.re := by
        rw [← htr_conj_re (su2Gen c * _)]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          su2Gen_conjTranspose]
        have hassoc : (((U (x₀, ν.1)).1 * (U (shiftSiteZ4 x₀ ν.1, μ₀)).1 *
              ((U (shiftSiteZ4 x₀ μ₀, ν.1)).1)ᴴ * ((U (x₀, μ₀)).1)ᴴ) * -su2Gen c) =
            ((U (x₀, ν.1)).1 * (U (shiftSiteZ4 x₀ ν.1, μ₀)).1 *
              ((U (shiftSiteZ4 x₀ μ₀, ν.1)).1)ᴴ * (((U (x₀, μ₀)).1)ᴴ * -su2Gen c)) := by
          noncomm_ring
        rw [hassoc]
      simp only [Matrix.mul_assoc] at hconj ⊢
      rw [hconj]
  -- Backward star plaquette:
  have hbwd_val : plaqDefectDeriv U (basisTangent U (x₀, μ₀) c) (bwdPlaq ν.1 hne) =
      su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν.1) := by
    have hsy : shiftSiteZ4 (unShiftSiteZ4 x₀ ν.1) ν.1 = x₀ := shiftSiteZ4_unShiftSiteZ4 x₀ ν.1
    dsimp only [bwdPlaq]
    split_ifs with hlt
    · -- `μ₀ < ν.1`: `e₃ = (shiftSiteZ4 y ν.1, μ₀) = (x₀, μ₀)`
      have h1 : (unShiftSiteZ4 x₀ ν.1, μ₀) ≠ (x₀, μ₀) := fun h => by
        have hc1 := congrFun (Prod.mk.inj h).1 ν.1; simp [unShiftSiteZ4] at hc1
      have h2 : (shiftSiteZ4 (unShiftSiteZ4 x₀ ν.1) μ₀, ν.1) ≠ (x₀, μ₀) :=
        fun h => hne (Prod.mk.inj h).2
      have h4 : (unShiftSiteZ4 x₀ ν.1, ν.1) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      unfold plaqDefectDeriv plaqDerivMat basisTangent su2Im backwardPlaquetteZ4 mkPlaq
      dsimp only
      change -(_ : Matrix (Fin 2) (Fin 2) ℂ).trace.re / 2 = _
      simp only [hsy, ↓reduceIte, h1, h2, h4, Matrix.conjTranspose_zero,
        Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Submonoid.coe_mul, sun2_inv_coe]
      rw [Matrix.conjTranspose_mul, su2Gen_conjTranspose]
      let y := unShiftSiteZ4 x₀ ν.1
      have htr_eq : (((U (y, μ₀)).1 * (U (shiftSiteZ4 y μ₀, ν.1)).1 *
            (((U (x₀, μ₀)).1)ᴴ * -su2Gen c) * ((U (y, ν.1)).1)ᴴ)).trace.re =
          (su2Gen c * ((U (x₀, μ₀)).1 * ((U (shiftSiteZ4 y μ₀, ν.1)).1)ᴴ *
            ((U (y, μ₀)).1)ᴴ * (U (y, ν.1)).1)).trace.re := by
        rw [← htr_conj_re (su2Gen c * _)]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          su2Gen_conjTranspose]
        have hcyc := Matrix.trace_mul_comm ((U (y, ν.1)).1)ᴴ
          ((U (y, μ₀)).1 * (U (shiftSiteZ4 y μ₀, ν.1)).1 * (((U (x₀, μ₀)).1)ᴴ * -su2Gen c))
        have hassoc1 : (((U (y, ν.1)).1)ᴴ *
            ((U (y, μ₀)).1 * ((U (shiftSiteZ4 y μ₀, ν.1)).1 * ((U (x₀, μ₀)).1)ᴴ)) * -su2Gen c) =
            ((U (y, ν.1)).1)ᴴ *
              ((U (y, μ₀)).1 * (U (shiftSiteZ4 y μ₀, ν.1)).1 * (((U (x₀, μ₀)).1)ᴴ * -su2Gen c)) := by
          noncomm_ring
        rw [hassoc1, hcyc]
      dsimp only [y] at htr_eq
      rw [htr_eq]
    · -- `ν.1 < μ₀`: `e₂ = (shiftSiteZ4 y ν.1, μ₀) = (x₀, μ₀)`
      have h1 : (unShiftSiteZ4 x₀ ν.1, ν.1) ≠ (x₀, μ₀) := fun h => hne (Prod.mk.inj h).2
      have h3 : (shiftSiteZ4 (unShiftSiteZ4 x₀ ν.1) μ₀, ν.1) ≠ (x₀, μ₀) :=
        fun h => hne (Prod.mk.inj h).2
      have h4 : (unShiftSiteZ4 x₀ ν.1, μ₀) ≠ (x₀, μ₀) := fun h => by
        have hc1 := congrFun (Prod.mk.inj h).1 ν.1; simp [unShiftSiteZ4] at hc1
      unfold plaqDefectDeriv plaqDerivMat basisTangent su2Im backwardPlaquetteZ4 mkPlaq
      dsimp only
      simp only [hsy, ↓reduceIte, h1, h3, h4, Matrix.conjTranspose_zero,
        Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Submonoid.coe_mul, sun2_inv_coe]
      let y := unShiftSiteZ4 x₀ ν.1
      have hcyc := Matrix.trace_mul_comm (U (y, ν.1)).1
        ((su2Gen c * (U (x₀, μ₀)).1) * ((U (shiftSiteZ4 y μ₀, ν.1)).1)ᴴ * ((U (y, μ₀)).1)ᴴ)
      have hassoc1 : (((U (y, ν.1)).1 * ((su2Gen c * (U (x₀, μ₀)).1))) *
          ((U (shiftSiteZ4 y μ₀, ν.1)).1)ᴴ * ((U (y, μ₀)).1)ᴴ) =
          (U (y, ν.1)).1 *
            ((su2Gen c * (U (x₀, μ₀)).1) * ((U (shiftSiteZ4 y μ₀, ν.1)).1)ᴴ * ((U (y, μ₀)).1)ᴴ) := by
        noncomm_ring
      have hassoc2 : (((su2Gen c * (U (x₀, μ₀)).1) * ((U (shiftSiteZ4 y μ₀, ν.1)).1)ᴴ *
          ((U (y, μ₀)).1)ᴴ) * (U (y, ν.1)).1) =
          su2Gen c * ((U (x₀, μ₀)).1 * ((U (shiftSiteZ4 y μ₀, ν.1)).1)ᴴ *
            ((U (y, μ₀)).1)ᴴ * (U (y, ν.1)).1) := by
        noncomm_ring
      dsimp only [y] at hassoc1 hcyc hassoc2
      rw [hassoc1, hcyc, hassoc2]
  rw [hfwd_val, hbwd_val]

/-- **Converse 6-Plaquette `SU(2)` Lattice Yang–Mills Euler–Lagrange Theorem**:
Any finite-action `SU(2)` link configuration `U` on `ℤ⁴` satisfying the 6-plaquette `su2Im`
balance equation at every link is stationary (`IsStationaryWilsonZ4 U`). -/
theorem isStationaryWilsonZ4_of_eulerLagrange {U : LinkField (SUN 2)}
    (hfin : HasFiniteWilsonActionZ4 U)
    (hel : ∀ (x₀ : SiteZ4) (μ₀ : Fin 4) (c : Fin 3),
      ∑ ν ∈ Finset.univ.erase μ₀,
        (su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν) +
          su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν)) = 0) :
    IsStationaryWilsonZ4 U := by
  refine ⟨hfin, fun γ hγ0 hsupp hdiff => ?_⟩
  rcases hsupp with ⟨S, hS⟩
  let P : Finset PlaquetteZ4 := S.biUnion incidentPlaquettesZ4
  let A (e : LinkZ4) : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j => deriv (fun t : ℝ => (γ t e).1 i j) 0
  have hA_deriv : ∀ (e : LinkZ4) (i j : Fin 2),
      HasDerivAt (fun t : ℝ => (γ t e).1 i j) (A e i j) 0 :=
    fun e i j => (hdiff e i j).hasDerivAt
  have hA_supp : ∀ e ∉ S, A e = 0 := fun e he => by
    ext i j
    have hconst : (fun t : ℝ => (γ t e).1 i j) = fun _ => (U e).1 i j := by
      funext t; rw [hS t e he]
    dsimp only [A, Matrix.of_apply]
    rw [hconst, deriv_const]
    rfl
  -- Right-invariant tangent vector `X e := A e * (U e).1ᴴ ∈ su(2)` (`(X e)ᴴ = -X e`, `tr (X e) = 0`):
  let X (e : LinkZ4) : Matrix (Fin 2) (Fin 2) ℂ := A e * ((U e).1)ᴴ
  have hX_skew : ∀ e : LinkZ4, (X e)ᴴ = -X e := fun e => by
    have hunit : ∀ t : ℝ, (γ t e).1 * ((γ t e).1)ᴴ = 1 := fun t => by
      have hm := (Matrix.mem_specialUnitaryGroup_iff.mp (γ t e).2).1
      rwa [Matrix.mem_unitaryGroup_iff] at hm
    have hd_unit := hasDerivAt_mat2_mul (hA_deriv e) (hasDerivAt_mat2_conjTranspose (hA_deriv e))
    ext i j
    have hd0 : HasDerivAt (fun t : ℝ => ((γ t e).1 * ((γ t e).1)ᴴ) i j) 0 0 := by
      have hfun : (fun t : ℝ => ((γ t e).1 * ((γ t e).1)ᴴ) i j) =
          fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by funext t; rw [hunit t]
      rw [hfun]; exact hasDerivAt_const 0 _
    have huniq := (hd_unit i j).unique hd0
    rw [hγ0] at huniq
    have hxh : (X e + (X e)ᴴ) i j = 0 := by
      dsimp only [X]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      exact huniq
    have hneg : (X e)ᴴ i j = -(X e i j) := by
      rw [Matrix.add_apply] at hxh
      exact eq_neg_of_add_eq_zero_right hxh
    simpa only [Matrix.neg_apply] using hneg
  have hX_tr : ∀ e : LinkZ4, X e 0 0 + X e 1 1 = 0 := fun e => by
    have hdet : ∀ t : ℝ, (γ t e).1 0 0 * (γ t e).1 1 1 - (γ t e).1 0 1 * (γ t e).1 1 0 = 1 :=
      fun t => by
        have hd := (Matrix.mem_specialUnitaryGroup_iff.mp (γ t e).2).2
        rwa [Matrix.det_fin_two] at hd
    have hd_det : HasDerivAt
        (fun t : ℝ => (γ t e).1 0 0 * (γ t e).1 1 1 - (γ t e).1 0 1 * (γ t e).1 1 0)
        ((A e 0 0 * (U e).1 1 1 + (U e).1 0 0 * A e 1 1) -
          (A e 0 1 * (U e).1 1 0 + (U e).1 0 1 * A e 1 0)) 0 := by
      have h1 := (hA_deriv e 0 0).mul (hA_deriv e 1 1)
      have h2 := (hA_deriv e 0 1).mul (hA_deriv e 1 0)
      rw [hγ0] at h1 h2
      exact h1.sub h2
    have hd0 : HasDerivAt
        (fun t : ℝ => (γ t e).1 0 0 * (γ t e).1 1 1 - (γ t e).1 0 1 * (γ t e).1 1 0) 0 0 := by
      have hfun : (fun t : ℝ => (γ t e).1 0 0 * (γ t e).1 1 1 - (γ t e).1 0 1 * (γ t e).1 1 0) =
          fun _ => (1 : ℂ) := funext hdet
      rw [hfun]; exact hasDerivAt_const 0 _
    have huniq := hd_det.unique hd0
    -- Use `isQuatMat_sun2 (U e)` (`star (U 0 0) = U 1 1`, `star (U 1 0) = -U 0 1`):
    obtain ⟨hq1, hq2⟩ := isQuatMat_sun2 (U e)
    rw [hq1, hq2] at huniq
    dsimp only [X]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hq1, hq2, star_neg, star_star]
    linear_combination huniq
  -- Decompose `A` into a real linear combination of `basisTangent U e₀ c` over `e₀ ∈ S`, `c : Fin 3`:
  let ξ (e : LinkZ4) : Fin 3 → ℝ
    | 0 => (X e 0 0).im
    | 1 => (X e 0 1).re
    | 2 => (X e 0 1).im
  have hX_decomp : ∀ e : LinkZ4,
      X e = ∑ c : Fin 3, (ξ e c : ℂ) • su2Gen c := fun e => by
    have h00_skew : star (X e 0 0) = -X e 0 0 := by
      have h := congrFun (congrFun (hX_skew e) 0) 0
      simpa [Matrix.conjTranspose_apply] using h
    have h10_skew : star (X e 0 1) = -X e 1 0 := by
      have h := congrFun (congrFun (hX_skew e) 1) 0
      simpa [Matrix.conjTranspose_apply] using h
    have h00_re : (X e 0 0).re = 0 := by
      have h := congrArg Complex.re h00_skew
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
      linarith
    have h11_eq : X e 1 1 = -X e 0 0 := eq_neg_of_add_eq_zero_right (hX_tr e)
    have h10_eq : X e 1 0 = -star (X e 0 1) :=
      neg_eq_iff_eq_neg.mp h10_skew.symm
    ext i j
    fin_cases i <;> fin_cases j
    · change X e 0 0 = (∑ c : Fin 3, (ξ e c : ℂ) • su2Gen c) 0 0
      rw [Fin.sum_univ_three]
      dsimp only [ξ, su2Gen]
      apply Complex.ext <;> simp [h00_re]
    · change X e 0 1 = (∑ c : Fin 3, (ξ e c : ℂ) • su2Gen c) 0 1
      rw [Fin.sum_univ_three]
      dsimp only [ξ, su2Gen]
      apply Complex.ext <;> simp
    · change X e 1 0 = (∑ c : Fin 3, (ξ e c : ℂ) • su2Gen c) 1 0
      rw [Fin.sum_univ_three, h10_eq]
      dsimp only [ξ, su2Gen]
      apply Complex.ext <;> simp
    · change X e 1 1 = (∑ c : Fin 3, (ξ e c : ℂ) • su2Gen c) 1 1
      rw [Fin.sum_univ_three, h11_eq]
      dsimp only [ξ, su2Gen]
      apply Complex.ext <;> simp [h00_re]
  have hA_decomp : A = fun e : LinkZ4 =>
      ∑ e₀ ∈ S, ∑ c : Fin 3, (ξ e₀ c : ℂ) • basisTangent U e₀ c e := by
    funext e
    have hU_unit : ((U e).1)ᴴ * (U e).1 = 1 := by
      have hm := (Matrix.mem_specialUnitaryGroup_iff.mp (U e).2).1
      exact (Matrix.mem_unitaryGroup_iff'.mp hm)
    have hAX : A e = X e * (U e).1 := by
      dsimp only [X]; rw [Matrix.mul_assoc, hU_unit, Matrix.mul_one]
    by_cases heS : e ∈ S
    · rw [hAX, hX_decomp e, Matrix.sum_mul]
      symm
      rw [Finset.sum_eq_single e]
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp [basisTangent]
      · intro e₀ _ hne
        simp [basisTangent, Ne.symm hne]
      · intro hnot; exact absurd heS hnot
    · rw [hA_supp e heS]
      symm
      refine Finset.sum_eq_zero fun e₀ he₀ => ?_
      have hne : e ≠ e₀ := fun h => heS (h ▸ he₀)
      simp [basisTangent, hne]
  -- Differentiate `wilsonDefectActionZ4 (γ t)` at `t = 0`:
  have haction_fun : (fun t : ℝ => wilsonDefectActionZ4 (γ t)) =
      fun t : ℝ => wilsonDefectActionZ4 U +
        ∑ p ∈ P, (plaquetteDefectZ4 (γ t) p - plaquetteDefectZ4 U p) := by
    funext t
    exact (wilsonDefectActionZ4_eq_add_sum_of_support hfin (hS t)).2
  rw [haction_fun]
  have hd_sum : HasDerivAt
      (fun t : ℝ => wilsonDefectActionZ4 U +
        ∑ p ∈ P, (plaquetteDefectZ4 (γ t) p - plaquetteDefectZ4 U p))
      (∑ p ∈ P, plaqDefectDeriv U A p) 0 := by
    have hd_each : ∀ p ∈ P,
        HasDerivAt (fun t : ℝ => plaquetteDefectZ4 (γ t) p - plaquetteDefectZ4 U p)
          (plaqDefectDeriv U A p) 0 := fun p _ =>
      (hasDerivAt_plaquetteDefectZ4_of_tangent U hγ0 hA_deriv p).sub_const _
    convert (HasDerivAt.fun_sum hd_each).const_add (wilsonDefectActionZ4 U) using 1
  suffices hzero : (∑ p ∈ P, plaqDefectDeriv U A p) = 0 by
    rwa [hzero] at hd_sum
  -- Evaluate `∑ p ∈ P, plaqDefectDeriv U A p = 0` by ℝ-linearity and `hel`:
  have hlin : (∑ p ∈ P, plaqDefectDeriv U A p) =
      ∑ e₀ ∈ S, ∑ c : Fin 3, ξ e₀ c *
        (∑ p ∈ P, plaqDefectDeriv U (basisTangent U e₀ c) p) := by
    conv_lhs => rw [hA_decomp]
    simp_rw [plaqDefectDeriv_finset_sum S, plaqDefectDeriv_finset_sum Finset.univ,
      plaqDefectDeriv_real_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₀ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
  rw [hlin]
  refine Finset.sum_eq_zero fun e₀ he₀ => Finset.sum_eq_zero fun c _ => ?_
  have hinc_sub : incidentPlaquettesZ4 e₀ ⊆ P :=
    Finset.subset_biUnion_of_mem incidentPlaquettesZ4 he₀
  have hP_eq : (∑ p ∈ P, plaqDefectDeriv U (basisTangent U e₀ c) p) =
      ∑ p ∈ incidentPlaquettesZ4 e₀, plaqDefectDeriv U (basisTangent U e₀ c) p :=
    (Finset.sum_subset hinc_sub fun p _ hp =>
      plaqDefectDeriv_basisTangent_eq_zero_of_notMem U e₀ c hp).symm
  rcases e₀ with ⟨x₀, μ₀⟩
  rw [hP_eq, sum_plaqDefectDeriv_basisTangent_eq U x₀ μ₀ c, hel x₀ μ₀ c, mul_zero]

/-! ### 3. `ℤ⁴` Lattice Translation Invariance and Sequential Compactness Attainment (Clause 5) -/

/-- Full 4D lattice translation `(translateZ4 v U)(x, μ) := U(x + v, μ)` on `ℤ⁴`. -/
def translateZ4 {G : Type*} (v : SiteZ4) (U : LinkField G) : LinkField G :=
  fun e => U (e.1 + v, e.2)

theorem shiftSiteZ4_add (x v : SiteZ4) (μ : Fin 4) :
    shiftSiteZ4 x μ + v = shiftSiteZ4 (x + v) μ := by
  ext i
  by_cases h : i = μ
  · subst h; simp [shiftSiteZ4]; ring
  · simp [shiftSiteZ4, Function.update_of_ne h]

theorem unShiftSiteZ4_add (x v : SiteZ4) (μ : Fin 4) :
    unShiftSiteZ4 x μ + v = unShiftSiteZ4 (x + v) μ := by
  ext i
  by_cases h : i = μ
  · subst h; simp [unShiftSiteZ4]; ring
  · simp [unShiftSiteZ4, Function.update_of_ne h]

/-- Plaquette bijection induced by lattice translation `+ v` on `ℤ⁴`. -/
def translatePlaqEquiv (v : SiteZ4) : PlaquetteZ4 ≃ PlaquetteZ4 where
  toFun p := ⟨(p.1.1 + v, p.1.2.1, p.1.2.2), p.2⟩
  invFun p := ⟨(p.1.1 - v, p.1.2.1, p.1.2.2), p.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, μ, ν⟩, h⟩
    apply Subtype.ext; simp
  right_inv p := by
    rcases p with ⟨⟨x, μ, ν⟩, h⟩
    apply Subtype.ext; simp

theorem plaquetteHolonomyZ4_translateZ4 {G : Type*} [Group G]
    (v : SiteZ4) (U : LinkField G) (p : PlaquetteZ4) :
    plaquetteHolonomyZ4 (translateZ4 v U) p =
      plaquetteHolonomyZ4 U (translatePlaqEquiv v p) := by
  rcases p with ⟨⟨x, μ, ν⟩, h⟩
  simp only [plaquetteHolonomyZ4, translateZ4, translatePlaqEquiv, Equiv.coe_fn_mk,
    shiftSiteZ4_add]

theorem plaquetteDefectZ4_translateZ4 {N : ℕ}
    (v : SiteZ4) (U : LinkField (SUN N)) (p : PlaquetteZ4) :
    plaquetteDefectZ4 (translateZ4 v U) p =
      plaquetteDefectZ4 U (translatePlaqEquiv v p) := by
  unfold plaquetteDefectZ4
  rw [plaquetteHolonomyZ4_translateZ4]

theorem hasFiniteWilsonActionZ4_translateZ4 {N : ℕ}
    (v : SiteZ4) {U : LinkField (SUN N)} (hfin : HasFiniteWilsonActionZ4 U) :
    HasFiniteWilsonActionZ4 (translateZ4 v U) := by
  unfold HasFiniteWilsonActionZ4
  have heq : plaquetteDefectZ4 (translateZ4 v U) =
      plaquetteDefectZ4 U ∘ translatePlaqEquiv v :=
    funext (plaquetteDefectZ4_translateZ4 v U)
  rw [heq]
  exact (translatePlaqEquiv v).summable_iff.mpr hfin

theorem wilsonDefectActionZ4_translateZ4 {N : ℕ}
    (v : SiteZ4) (U : LinkField (SUN N)) :
    wilsonDefectActionZ4 (translateZ4 v U) = wilsonDefectActionZ4 U := by
  unfold wilsonDefectActionZ4
  simp_rw [plaquetteDefectZ4_translateZ4]
  exact (translatePlaqEquiv v).tsum_eq (plaquetteDefectZ4 U)

theorem isPureGaugeZ4_translateZ4_iff {N : ℕ} (hN : 1 ≤ N)
    (v : SiteZ4) (U : LinkField (SUN N)) :
    IsPureGaugeZ4 (translateZ4 v U) ↔ IsPureGaugeZ4 U := by
  rw [isPureGaugeZ4_iff_plaquetteDefectZ4_eq_zero hN,
      isPureGaugeZ4_iff_plaquetteDefectZ4_eq_zero hN]
  simp_rw [plaquetteDefectZ4_translateZ4]
  exact ⟨fun h p => by simpa using h ((translatePlaqEquiv v).symm p), fun h p => h _⟩

theorem isStationaryWilsonZ4_translateZ4 (v : SiteZ4) {U : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 U) :
    IsStationaryWilsonZ4 (translateZ4 v U) := by
  refine isStationaryWilsonZ4_of_eulerLagrange
    (hasFiniteWilsonActionZ4_translateZ4 v hstat.1) fun x₀ μ₀ c => ?_
  have hor : ∀ ν : Fin 4,
      orientedPlaquetteZ4 (translateZ4 v U) x₀ μ₀ ν =
        orientedPlaquetteZ4 U (x₀ + v) μ₀ ν := fun ν => by
    unfold orientedPlaquetteZ4 translateZ4
    dsimp only
    rw [shiftSiteZ4_add, shiftSiteZ4_add]
  have hbw : ∀ ν : Fin 4,
      backwardPlaquetteZ4 (translateZ4 v U) x₀ μ₀ ν =
        backwardPlaquetteZ4 U (x₀ + v) μ₀ ν := fun ν => by
    unfold backwardPlaquetteZ4 translateZ4
    dsimp only
    rw [shiftSiteZ4_add, unShiftSiteZ4_add]
  simp_rw [hor, hbw]
  exact sum_star_su2Im_eq_zero hstat (x₀ + v) μ₀ c

theorem continuous_plaquetteHolonomyZ4 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (p : PlaquetteZ4) :
    Continuous (fun U : LinkField G => plaquetteHolonomyZ4 U p) := by
  unfold plaquetteHolonomyZ4
  exact (((continuous_apply (p.1.1, p.1.2.1)).mul
    (continuous_apply (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2))).mul
    (continuous_apply (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)).inv).mul
    (continuous_apply (p.1.1, p.1.2.2)).inv

private theorem continuous_sun_entry {N : ℕ} (i k : Fin N) :
    Continuous (fun M : ↥(SUN N) => M.1 i k) := by
  have hm : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A i k) :=
    (continuous_apply k).comp (continuous_apply i)
  exact hm.comp continuous_subtype_val

theorem continuous_plaquetteDefectZ4 {N : ℕ} (p : PlaquetteZ4) :
    Continuous (fun U : LinkField (SUN N) => plaquetteDefectZ4 U p) := by
  unfold plaquetteDefectZ4
  have htr : Continuous (fun M : ↥(SUN N) => M.1.trace.re) := by
    have heq : (fun M : ↥(SUN N) => M.1.trace.re) =
        fun M : ↥(SUN N) => (∑ i : Fin N, M.1 i i).re := by
      funext M; rfl
    rw [heq]
    exact Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun i _ => continuous_sun_entry i i)
  exact continuous_const.sub ((htr.comp (continuous_plaquetteHolonomyZ4 p)).div_const (N : ℝ))

theorem continuous_su2Im (c : Fin 3) : Continuous (su2Im c) := by
  unfold su2Im
  have htr : Continuous (fun M : ↥(SUN 2) => (su2Gen c * M.1).trace.re) := by
    have heq : (fun M : ↥(SUN 2) => (su2Gen c * M.1).trace.re) =
        fun M : ↥(SUN 2) => (∑ i : Fin 2, ∑ k : Fin 2, su2Gen c i k * M.1 k i).re := by
      funext M; simp [Matrix.trace, Matrix.mul_apply]
    rw [heq]
    exact Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun k _ =>
          continuous_const.mul (continuous_sun_entry k i))
  exact htr.neg.div_const 2

/-- **Clause 5 (Unconditional Global Attainment of Minimal Non-Trivial Stationary Action on `ℤ⁴`)**:
There exists a non-pure-gauge stationary `SU(2)` link configuration `U_min` on `ℤ⁴` attaining the
global infimum of `wilsonDefectActionZ4` over all non-pure-gauge stationary `SU(2)` configurations,
with `1 / 180000 < wilsonDefectActionZ4 U_min ∧ wilsonDefectActionZ4 U_min ≤ 12`. -/
theorem exists_minimal_stationary_not_pureGauge_su2 :
    ∃ U_min : LinkField (SUN 2),
      IsStationaryWilsonZ4 U_min ∧
      ¬ IsPureGaugeZ4 U_min ∧
      (1 / 180000 : ℝ) < wilsonDefectActionZ4 U_min ∧
      wilsonDefectActionZ4 U_min ≤ 12 ∧
      ∀ U : LinkField (SUN 2),
        IsStationaryWilsonZ4 U → ¬ IsPureGaugeZ4 U →
        wilsonDefectActionZ4 U_min ≤ wilsonDefectActionZ4 U := by
  let Adm : Set ℝ :=
    { S : ℝ | ∃ U : LinkField (SUN 2),
        IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U ∧ wilsonDefectActionZ4 U = S }
  obtain ⟨U₁₂, hstat₁₂, hnp₁₂, hS₁₂⟩ := exists_stationary_not_pureGauge_action_twelve
  have hAdm_ne : Adm.Nonempty := ⟨12, U₁₂, hstat₁₂, hnp₁₂, hS₁₂⟩
  have hAdm_bdd : BddBelow Adm := by
    refine ⟨1 / 180000, ?_⟩
    rintro S ⟨U, hstat, hnp, rfl⟩
    exact le_of_lt (global_stationary_action_gap_su2 U hstat hnp)
  let I : ℝ := sInf Adm
  have hI_le_12 : I ≤ 12 := csInf_le hAdm_bdd ⟨U₁₂, hstat₁₂, hnp₁₂, hS₁₂⟩
  -- Choose Clause 3 threshold `δ₀ > 0` for `ε = 1` (`2 * π² - 1 > 13`):
  obtain ⟨δ₀, hδ₀_pos, hfloor⟩ := small_curvature_stationary_action_floor_two_pi_sq 1 zero_lt_one
  have h2pi_gt_13 : (13 : ℝ) < 2 * Real.pi ^ 2 - 1 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  -- Extract a minimizing sequence `U₀ : ℕ → LinkField (SUN 2)`:
  have hex_seq : ∀ n : ℕ, ∃ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U ∧
        wilsonDefectActionZ4 U < I + ((n : ℝ) + 1)⁻¹ := fun n => by
    have hlt : I < I + ((n : ℝ) + 1)⁻¹ := lt_add_of_pos_right I (by positivity)
    obtain ⟨S, ⟨U, hstat, hnp, rfl⟩, hS_lt⟩ := exists_lt_of_csInf_lt hAdm_ne hlt
    exact ⟨U, hstat, hnp, hS_lt⟩
  choose U₀ hstat₀ hnp₀ hS₀_lt using hex_seq
  -- Every `U₀ n` has `wilsonDefectActionZ4 (U₀ n) < 13`, so some plaquette `p_n` has defect `> δ₀`:
  have hex_plaq : ∀ n : ℕ, ∃ p : PlaquetteZ4, δ₀ < plaquetteDefectZ4 (U₀ n) p := fun n => by
    by_contra hnot
    push Not at hnot
    have hf := hfloor (U₀ n) (hstat₀ n) (hnp₀ n) hnot
    have hinv_le1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hSn := hS₀_lt n
    linarith
  choose p_seq hp_gt using hex_plaq
  -- Translate each `U₀ n` by `v_n := (p_seq n).1.1` so the `> δ₀` plaquette sits at `originSiteZ4`:
  let U₁ (n : ℕ) : LinkField (SUN 2) := translateZ4 (p_seq n).1.1 (U₀ n)
  let a_seq (n : ℕ) : AxisPair4 := ⟨((p_seq n).1.2.1, (p_seq n).1.2.2), (p_seq n).2⟩
  have hstat₁ : ∀ n, IsStationaryWilsonZ4 (U₁ n) :=
    fun n => isStationaryWilsonZ4_translateZ4 _ (hstat₀ n)
  have hS₁_eq : ∀ n, wilsonDefectActionZ4 (U₁ n) = wilsonDefectActionZ4 (U₀ n) :=
    fun n => wilsonDefectActionZ4_translateZ4 _ (U₀ n)
  have horig_gt : ∀ n : ℕ,
      δ₀ < plaquetteDefectZ4 (U₁ n) ⟨(originSiteZ4, (a_seq n).1.1, (a_seq n).1.2), (a_seq n).2⟩ :=
    fun n => by
      dsimp only [U₁, a_seq]
      rw [plaquetteDefectZ4_translateZ4]
      have hp_eq : translatePlaqEquiv (p_seq n).1.1
          ⟨(originSiteZ4, (p_seq n).1.2.1, (p_seq n).1.2.2), (p_seq n).2⟩ = p_seq n := by
        rcases h : p_seq n with ⟨⟨x, μ, ν⟩, hlt⟩
        apply Subtype.ext
        dsimp only [translatePlaqEquiv]
        have horig_add : originSiteZ4 + x = x := by
          ext k; change (0 : ℤ) + x k = x k; ring
        simp [horig_add]
      rw [hp_eq]
      exact hp_gt n
  -- Extract a pointwise convergent subsequence `U₁ ∘ φ → U_min` on `LinkField (SUN 2)`:
  obtain ⟨U_min, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq U₁
  -- 1) Finite Wilson defect action and `wilsonDefectActionZ4 U_min ≤ I`:
  have hfin_sum_le : ∀ F : Finset PlaquetteZ4,
      ∑ p ∈ F, plaquetteDefectZ4 U_min p ≤ I := fun F => by
    have hlim_F : Tendsto
        (fun k : ℕ => ∑ p ∈ F, plaquetteDefectZ4 (U₁ (φ k)) p) atTop
        (𝓝 (∑ p ∈ F, plaquetteDefectZ4 U_min p)) :=
      tendsto_finsetSum F fun p _ =>
        (continuous_plaquetteDefectZ4 p).continuousAt.tendsto.comp hφ_lim
    have hlim_rhs : Tendsto (fun k : ℕ => I + (((φ k : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 I) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add (hinv.comp hφ_mono.tendsto_atTop)
    refine le_of_tendsto_of_tendsto hlim_F hlim_rhs (Filter.Eventually.of_forall fun k => ?_)
    have hle1 : ∑ p ∈ F, plaquetteDefectZ4 (U₁ (φ k)) p ≤ wilsonDefectActionZ4 (U₁ (φ k)) :=
      Summable.sum_le_tsum F (fun p _ => plaquetteDefectZ4_nonneg (by decide) _ p)
        (hstat₁ (φ k)).1
    rw [hS₁_eq (φ k)] at hle1
    exact le_trans hle1 (le_of_lt (hS₀_lt (φ k)))
  have hfin_min : HasFiniteWilsonActionZ4 U_min :=
    summable_of_sum_le (fun p => plaquetteDefectZ4_nonneg (by decide) U_min p) hfin_sum_le
  have hS_min_le_I : wilsonDefectActionZ4 U_min ≤ I :=
    hfin_min.tsum_le_of_sum_le hfin_sum_le
  -- 2) Stationarity of `U_min` via preservation of the 6-plaquette `SU(2)` Euler–Lagrange equation:
  have hcont_or : ∀ (x₀ : SiteZ4) (μ₀ ν : Fin 4),
      Continuous (fun U : LinkField (SUN 2) => orientedPlaquetteZ4 U x₀ μ₀ ν) := fun x₀ μ₀ ν => by
    unfold orientedPlaquetteZ4
    exact (((continuous_apply (x₀, μ₀)).mul
      (continuous_apply (shiftSiteZ4 x₀ μ₀, ν))).mul
      (continuous_apply (shiftSiteZ4 x₀ ν, μ₀)).inv).mul
      (continuous_apply (x₀, ν)).inv
  have hcont_bw : ∀ (x₀ : SiteZ4) (μ₀ ν : Fin 4),
      Continuous (fun U : LinkField (SUN 2) => backwardPlaquetteZ4 U x₀ μ₀ ν) := fun x₀ μ₀ ν => by
    unfold backwardPlaquetteZ4
    dsimp only
    exact (((continuous_apply (x₀, μ₀)).mul
      (continuous_apply (shiftSiteZ4 (unShiftSiteZ4 x₀ ν) μ₀, ν)).inv).mul
      (continuous_apply (unShiftSiteZ4 x₀ ν, μ₀)).inv).mul
      (continuous_apply (unShiftSiteZ4 x₀ ν, ν))
  have hstat_min : IsStationaryWilsonZ4 U_min := by
    refine isStationaryWilsonZ4_of_eulerLagrange hfin_min fun x₀ μ₀ c => ?_
    have hcont_star : Continuous (fun U : LinkField (SUN 2) =>
        ∑ ν ∈ Finset.univ.erase μ₀,
          (su2Im c (orientedPlaquetteZ4 U x₀ μ₀ ν) +
            su2Im c (backwardPlaquetteZ4 U x₀ μ₀ ν))) :=
      continuous_finsetSum _ fun ν _ =>
        ((continuous_su2Im c).comp (hcont_or x₀ μ₀ ν)).add
          ((continuous_su2Im c).comp (hcont_bw x₀ μ₀ ν))
    have hlim_el : Tendsto
        (fun k : ℕ => ∑ ν ∈ Finset.univ.erase μ₀,
          (su2Im c (orientedPlaquetteZ4 (U₁ (φ k)) x₀ μ₀ ν) +
            su2Im c (backwardPlaquetteZ4 (U₁ (φ k)) x₀ μ₀ ν)))
        atTop
        (𝓝 (∑ ν ∈ Finset.univ.erase μ₀,
          (su2Im c (orientedPlaquetteZ4 U_min x₀ μ₀ ν) +
            su2Im c (backwardPlaquetteZ4 U_min x₀ μ₀ ν)))) :=
      hcont_star.continuousAt.tendsto.comp hφ_lim
    have hzero_seq : (fun k : ℕ => ∑ ν ∈ Finset.univ.erase μ₀,
        (su2Im c (orientedPlaquetteZ4 (U₁ (φ k)) x₀ μ₀ ν) +
          su2Im c (backwardPlaquetteZ4 (U₁ (φ k)) x₀ μ₀ ν))) = fun _ => (0 : ℝ) :=
      funext fun k => sum_star_su2Im_eq_zero (hstat₁ (φ k)) x₀ μ₀ c
    rw [hzero_seq] at hlim_el
    exact tendsto_nhds_unique hlim_el tendsto_const_nhds
  -- 3) Non-triviality `¬ IsPureGaugeZ4 U_min` from the 6 origin plaquettes having sum `≥ δ₀ > 0`:
  have hnp_min : ¬ IsPureGaugeZ4 U_min := by
    let origPlaq (a : AxisPair4) : PlaquetteZ4 := ⟨(originSiteZ4, a.1.1, a.1.2), a.2⟩
    have hlim_orig : Tendsto
        (fun k : ℕ => ∑ a : AxisPair4, plaquetteDefectZ4 (U₁ (φ k)) (origPlaq a)) atTop
        (𝓝 (∑ a : AxisPair4, plaquetteDefectZ4 U_min (origPlaq a))) :=
      tendsto_finsetSum Finset.univ fun a _ =>
        (continuous_plaquetteDefectZ4 (origPlaq a)).continuousAt.tendsto.comp hφ_lim
    have horig_sum_ge : δ₀ ≤ ∑ a : AxisPair4, plaquetteDefectZ4 U_min (origPlaq a) :=
      ge_of_tendsto hlim_orig (Filter.Eventually.of_forall fun k => by
        have hsingle : plaquetteDefectZ4 (U₁ (φ k)) (origPlaq (a_seq (φ k))) ≤
            ∑ a : AxisPair4, plaquetteDefectZ4 (U₁ (φ k)) (origPlaq a) :=
          Finset.single_le_sum (fun a _ => plaquetteDefectZ4_nonneg (by decide) _ (origPlaq a))
            (Finset.mem_univ (a_seq (φ k)))
        exact le_trans (le_of_lt (horig_gt (φ k))) hsingle)
    intro hpg
    have hzero_all : ∀ a : AxisPair4, plaquetteDefectZ4 U_min (origPlaq a) = 0 := fun a =>
      (isPureGaugeZ4_iff_plaquetteDefectZ4_eq_zero (by decide) U_min).mp hpg (origPlaq a)
    simp only [hzero_all, Finset.sum_const_zero] at horig_sum_ge
    linarith
  -- 4) Global minimality and action bounds:
  have hI_le_min : I ≤ wilsonDefectActionZ4 U_min :=
    csInf_le hAdm_bdd ⟨U_min, hstat_min, hnp_min, rfl⟩
  have hS_min_eq_I : wilsonDefectActionZ4 U_min = I :=
    le_antisymm hS_min_le_I hI_le_min
  refine ⟨U_min, hstat_min, hnp_min,
    global_stationary_action_gap_su2 U_min hstat_min hnp_min,
    by rw [hS_min_eq_I]; exact hI_le_12,
    fun U hstat hnp => ?_⟩
  rw [hS_min_eq_I]
  exact csInf_le hAdm_bdd ⟨U, hstat, hnp, rfl⟩

end TruthMines.Results.YangMills4DStationaryGap
