/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.Basic
public import TruthMines.Results.YangMills4DStationaryGap.Basic

/-!
# Finite Plaquette Incidence and the `S_def = 12` Center-Flip Stationary Dislocation Witness on `ℤ⁴`

Proves:
1. Finite link-to-plaquette incidence `incidentPlaquettesZ4` and the exact finite-sum difference
   identity `wilsonDefectActionZ4_eq_add_sum_of_support` for finite-link perturbations of
   summable configurations;
2. Entrywise differentiability of `plaquetteDefectZ4 (γ t) p` along entrywise differentiable
   `SUN N` curves;
3. Complete Lean 4 proof of Conjunct 1 of `Claim.smallCurvatureStationaryActionGapSU2`:
   `exists_stationary_not_pureGauge_action_twelve`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Matrix

/-- Backward unit lattice shift `x - e_μ` on `ℤ⁴`. -/
def unShiftSiteZ4 (x : SiteZ4) (μ : Fin 4) : SiteZ4 :=
  Function.update x μ (x μ - 1)

@[simp] theorem shiftSiteZ4_unShiftSiteZ4 (x : SiteZ4) (μ : Fin 4) :
    shiftSiteZ4 (unShiftSiteZ4 x μ) μ = x := by
  ext i
  by_cases h : i = μ
  · subst h; simp [shiftSiteZ4, unShiftSiteZ4]
  · simp [shiftSiteZ4, unShiftSiteZ4, h]

@[simp] theorem unShiftSiteZ4_shiftSiteZ4 (x : SiteZ4) (μ : Fin 4) :
    unShiftSiteZ4 (shiftSiteZ4 x μ) μ = x := by
  ext i
  by_cases h : i = μ
  · subst h; simp [shiftSiteZ4, unShiftSiteZ4]
  · simp [shiftSiteZ4, unShiftSiteZ4, h]

def mkPlaq (x : SiteZ4) (μ ν : Fin 4) (h : μ < ν) : PlaquetteZ4 :=
  ⟨(x, μ, ν), h⟩

/-- Finite plaquette neighborhood on `ℤ⁴` covering every elementary plaquette whose boundary
contains the link `e`. -/
def incidentPlaquettesZ4 (e : LinkZ4) : Finset PlaquetteZ4 :=
  let planes : Finset { q : Fin 4 × Fin 4 // q.1 < q.2 } := Finset.univ
  (planes.image fun q => mkPlaq e.1 q.1.1 q.1.2 q.2) ∪
  (planes.image fun q => mkPlaq (unShiftSiteZ4 e.1 q.1.1) q.1.1 q.1.2 q.2) ∪
  (planes.image fun q => mkPlaq (unShiftSiteZ4 e.1 q.1.2) q.1.1 q.1.2 q.2)

theorem mem_incidentPlaquettesZ4_of_link1 (p : PlaquetteZ4) :
    p ∈ incidentPlaquettesZ4 (p.1.1, p.1.2.1) := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  have hlt : μ < ν := hμν
  unfold incidentPlaquettesZ4
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  left; left
  exact ⟨⟨(μ, ν), hlt⟩, rfl⟩

theorem mem_incidentPlaquettesZ4_of_link2 (p : PlaquetteZ4) :
    p ∈ incidentPlaquettesZ4 (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  have hlt : μ < ν := hμν
  unfold incidentPlaquettesZ4
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  left; right
  refine ⟨⟨(μ, ν), hlt⟩, ?_⟩
  ext : 1; simp [mkPlaq]

theorem mem_incidentPlaquettesZ4_of_link3 (p : PlaquetteZ4) :
    p ∈ incidentPlaquettesZ4 (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1) := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  have hlt : μ < ν := hμν
  unfold incidentPlaquettesZ4
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  right
  refine ⟨⟨(μ, ν), hlt⟩, ?_⟩
  ext : 1; simp [mkPlaq]

theorem mem_incidentPlaquettesZ4_of_link4 (p : PlaquetteZ4) :
    p ∈ incidentPlaquettesZ4 (p.1.1, p.1.2.2) := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  have hlt : μ < ν := hμν
  unfold incidentPlaquettesZ4
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  left; left
  exact ⟨⟨(μ, ν), hlt⟩, rfl⟩

theorem plaquetteHolonomyZ4_eq_of_not_mem_biUnion {G : Type*} [Group G]
    {U' U : LinkField G} {S : Finset LinkZ4}
    (hS : ∀ e : LinkZ4, e ∉ S → U' e = U e)
    {p : PlaquetteZ4} (hp : p ∉ S.biUnion incidentPlaquettesZ4) :
    plaquetteHolonomyZ4 U' p = plaquetteHolonomyZ4 U p := by
  have hnot : ∀ e : LinkZ4, p ∈ incidentPlaquettesZ4 e → e ∉ S := by
    intro e he hes
    exact hp (Finset.mem_biUnion.mpr ⟨e, hes, he⟩)
  unfold plaquetteHolonomyZ4
  rw [hS _ (hnot _ (mem_incidentPlaquettesZ4_of_link1 p)),
      hS _ (hnot _ (mem_incidentPlaquettesZ4_of_link2 p)),
      hS _ (hnot _ (mem_incidentPlaquettesZ4_of_link3 p)),
      hS _ (hnot _ (mem_incidentPlaquettesZ4_of_link4 p))]

theorem plaquetteDefectZ4_eq_of_not_mem_biUnion {N : ℕ}
    {U' U : LinkField (SUN N)} {S : Finset LinkZ4}
    (hS : ∀ e : LinkZ4, e ∉ S → U' e = U e)
    {p : PlaquetteZ4} (hp : p ∉ S.biUnion incidentPlaquettesZ4) :
    plaquetteDefectZ4 U' p = plaquetteDefectZ4 U p := by
  unfold plaquetteDefectZ4
  rw [plaquetteHolonomyZ4_eq_of_not_mem_biUnion hS hp]

theorem wilsonDefectActionZ4_eq_add_sum_of_support {N : ℕ}
    {U' U : LinkField (SUN N)} (hU : HasFiniteWilsonActionZ4 U)
    {S : Finset LinkZ4} (hS : ∀ e : LinkZ4, e ∉ S → U' e = U e) :
    HasFiniteWilsonActionZ4 U' ∧
      wilsonDefectActionZ4 U' =
        wilsonDefectActionZ4 U +
          ∑ p ∈ S.biUnion incidentPlaquettesZ4,
            (plaquetteDefectZ4 U' p - plaquetteDefectZ4 U p) := by
  let P := S.biUnion incidentPlaquettesZ4
  let δ : PlaquetteZ4 → ℝ := fun p => plaquetteDefectZ4 U' p - plaquetteDefectZ4 U p
  have hδ_zero : ∀ p ∉ P, δ p = 0 := by
    intro p hp
    simp [δ, plaquetteDefectZ4_eq_of_not_mem_biUnion hS hp]
  have hδ_sum : Summable δ := summable_of_ne_finset_zero hδ_zero
  have heq : plaquetteDefectZ4 U' = fun p => plaquetteDefectZ4 U p + δ p := by
    funext p; simp [δ]
  have hU' : HasFiniteWilsonActionZ4 U' := by
    rw [HasFiniteWilsonActionZ4, heq]
    exact hU.add hδ_sum
  refine ⟨hU', ?_⟩
  calc wilsonDefectActionZ4 U'
      = ∑' p : PlaquetteZ4, (plaquetteDefectZ4 U p + δ p) := by
          unfold wilsonDefectActionZ4; rw [heq]
    _ = wilsonDefectActionZ4 U + ∑' p : PlaquetteZ4, δ p :=
          Summable.tsum_add hU hδ_sum
    _ = wilsonDefectActionZ4 U + ∑ p ∈ P, δ p := by
          rw [tsum_eq_sum hδ_zero]

/-! ## Entrywise Differentiability of Plaquette Defects Along Curves in `SUN N` -/

private theorem differentiableAt_matrix_mul_entry {N : ℕ}
    {A B : ℝ → Matrix (Fin N) (Fin N) ℂ} {t₀ : ℝ}
    (hA : ∀ i j : Fin N, DifferentiableAt ℝ (fun t => A t i j) t₀)
    (hB : ∀ i j : Fin N, DifferentiableAt ℝ (fun t => B t i j) t₀)
    (i j : Fin N) :
    DifferentiableAt ℝ (fun t => (A t * B t) i j) t₀ := by
  have heq : (fun t => (A t * B t) i j) = fun t => ∑ k : Fin N, A t i k * B t k j := by
    funext t; simp [Matrix.mul_apply]
  rw [heq]
  exact DifferentiableAt.fun_sum fun k _ => (hA i k).mul (hB k j)

private theorem differentiableAt_conjTranspose_entry {N : ℕ}
    {A : ℝ → Matrix (Fin N) (Fin N) ℂ} {t₀ : ℝ}
    (hA : ∀ i j : Fin N, DifferentiableAt ℝ (fun t => A t i j) t₀)
    (i j : Fin N) :
    DifferentiableAt ℝ (fun t => (A t)ᴴ i j) t₀ := by
  have heq : (fun t => (A t)ᴴ i j) = fun t => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (A t j i) := by
    funext t; rfl
  rw [heq]
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp t₀ (hA j i)

theorem differentiableAt_plaquetteDefectZ4 {N : ℕ}
    {γ : ℝ → LinkField (SUN N)} {t₀ : ℝ}
    (hdiff : ∀ (e : LinkZ4) (i j : Fin N), DifferentiableAt ℝ (fun t : ℝ => (γ t e).1 i j) t₀)
    (p : PlaquetteZ4) :
    DifferentiableAt ℝ (fun t : ℝ => plaquetteDefectZ4 (γ t) p) t₀ := by
  have h1 : ∀ i j, DifferentiableAt ℝ (fun t => (γ t (p.1.1, p.1.2.1)).1 i j) t₀ :=
    hdiff (p.1.1, p.1.2.1)
  have h2 : ∀ i j, DifferentiableAt ℝ
      (fun t => (γ t (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)).1 i j) t₀ :=
    hdiff (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)
  have h3 : ∀ i j, DifferentiableAt ℝ
      (fun t => ((γ t (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1))⁻¹).1 i j) t₀ :=
    differentiableAt_conjTranspose_entry (hdiff (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1))
  have h4 : ∀ i j, DifferentiableAt ℝ
      (fun t => ((γ t (p.1.1, p.1.2.2))⁻¹).1 i j) t₀ :=
    differentiableAt_conjTranspose_entry (hdiff (p.1.1, p.1.2.2))
  have h12 := differentiableAt_matrix_mul_entry h1 h2
  have h123 := differentiableAt_matrix_mul_entry h12 h3
  have h1234 := differentiableAt_matrix_mul_entry h123 h4
  have htr : DifferentiableAt ℝ (fun t => (plaquetteHolonomyZ4 (γ t) p).1.trace.re) t₀ := by
    have heq : (fun t => (plaquetteHolonomyZ4 (γ t) p).1.trace.re) =
        fun t => ∑ i : Fin N, Complex.reCLM ((plaquetteHolonomyZ4 (γ t) p).1 i i) := by
      funext t
      change Complex.reAddGroupHom (∑ i : Fin N, (plaquetteHolonomyZ4 (γ t) p).1 i i) = _
      exact map_sum Complex.reAddGroupHom _ _
    rw [heq]
    refine DifferentiableAt.fun_sum fun i _ => ?_
    exact Complex.reCLM.differentiableAt.comp t₀ (h1234 i i)
  unfold plaquetteDefectZ4
  exact (differentiableAt_const (1 : ℝ)).sub (htr.div_const (N : ℝ))

/-! ## The `S_def = 12` Single-Link Center-Flip Dislocation Witness on `ℤ⁴` -/

/-- The origin site `(0, 0, 0, 0) ∈ ℤ⁴`. -/
def originSiteZ4 : SiteZ4 := fun _ => 0

/-- The distinguished directed link `((0, 0, 0, 0), 0) ∈ E(ℤ⁴)`. -/
def originLinkZ4 : LinkZ4 := (originSiteZ4, 0)

/-- The non-trivial center element `-I₂ ∈ SU(2)`. -/
def negOneSU2 : SUN 2 :=
  ⟨-1, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨by rw [Matrix.mem_unitaryGroup_iff]; simp,
     by simp [Matrix.det_neg, Fintype.card_fin]⟩⟩

private theorem negOneSU2_inv : negOneSU2⁻¹ = negOneSU2 := by
  ext i j
  change ((-1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) i j = (-1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  fin_cases i <;> fin_cases j <;> simp

private theorem negOneSU2_trace_re : negOneSU2.1.trace.re = -2 := by
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re = -2
  norm_num [Matrix.trace_neg, Matrix.trace_one]

/-- Single-link center-flip gauge configuration `U_cf` on `ℤ⁴`: `-I₂` on `originLinkZ4`,
and `I₂` on every other link. -/
def centerFlipConfig : LinkField (SUN 2) :=
  fun e => if e = originLinkZ4 then negOneSU2 else 1

private def pFwd1 : PlaquetteZ4 := mkPlaq originSiteZ4 0 1 (by decide)
private def pFwd2 : PlaquetteZ4 := mkPlaq originSiteZ4 0 2 (by decide)
private def pFwd3 : PlaquetteZ4 := mkPlaq originSiteZ4 0 3 (by decide)
private def pBwd1 : PlaquetteZ4 := mkPlaq (unShiftSiteZ4 originSiteZ4 1) 0 1 (by decide)
private def pBwd2 : PlaquetteZ4 := mkPlaq (unShiftSiteZ4 originSiteZ4 2) 0 2 (by decide)
private def pBwd3 : PlaquetteZ4 := mkPlaq (unShiftSiteZ4 originSiteZ4 3) 0 3 (by decide)

private def sixOriginPlaquettes : Finset PlaquetteZ4 :=
  {pFwd1, pFwd2, pFwd3, pBwd1, pBwd2, pBwd3}

private theorem card_sixOriginPlaquettes : sixOriginPlaquettes.card = 6 := by
  have hne_site : ∀ (i : Fin 4), originSiteZ4 ≠ unShiftSiteZ4 originSiteZ4 i := by
    intro i h
    have hi := congrFun h i
    simp [originSiteZ4, unShiftSiteZ4] at hi
  have h23 : pBwd2 ≠ pBwd3 := fun h => by
    have h2 : pBwd2.1.2.2 = pBwd3.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  have h12 : pBwd1 ≠ pBwd2 := fun h => by
    have h2 : pBwd1.1.2.2 = pBwd2.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  have h13 : pBwd1 ≠ pBwd3 := fun h => by
    have h2 : pBwd1.1.2.2 = pBwd3.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  have hf3b1 : pFwd3 ≠ pBwd1 := fun h => by
    have h2 : pFwd3.1.2.2 = pBwd1.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  have hf3b2 : pFwd3 ≠ pBwd2 := fun h => by
    have h2 : pFwd3.1.2.2 = pBwd2.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  have hf3b3 : pFwd3 ≠ pBwd3 := fun h =>
    hne_site 3 (congrArg (fun q => q.1.1) h)
  have hf2f3 : pFwd2 ≠ pFwd3 := fun h => by
    have h2 : pFwd2.1.2.2 = pFwd3.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  have hf2b1 : pFwd2 ≠ pBwd1 := fun h => by
    have h2 : pFwd2.1.2.2 = pBwd1.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  have hf2b2 : pFwd2 ≠ pBwd2 := fun h =>
    hne_site 2 (congrArg (fun q => q.1.1) h)
  have hf2b3 : pFwd2 ≠ pBwd3 := fun h => by
    have h2 : pFwd2.1.2.2 = pBwd3.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  have hf1f2 : pFwd1 ≠ pFwd2 := fun h => by
    have h2 : pFwd1.1.2.2 = pFwd2.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  have hf1f3 : pFwd1 ≠ pFwd3 := fun h => by
    have h2 : pFwd1.1.2.2 = pFwd3.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  have hf1b1 : pFwd1 ≠ pBwd1 := fun h =>
    hne_site 1 (congrArg (fun q => q.1.1) h)
  have hf1b2 : pFwd1 ≠ pBwd2 := fun h => by
    have h2 : pFwd1.1.2.2 = pBwd2.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  have hf1b3 : pFwd1 ≠ pBwd3 := fun h => by
    have h2 : pFwd1.1.2.2 = pBwd3.1.2.2 := congrArg (fun q => q.1.2.2) h
    exact absurd h2 (by decide)
  unfold sixOriginPlaquettes
  simp [hf1f2, hf1f3, hf1b1, hf1b2, hf1b3, hf2f3, hf2b1, hf2b2, hf2b3,
    hf3b1, hf3b2, hf3b3, h12, h13, h23]

private theorem plaquetteDefectZ4_mkPlaq_fwd {ν : Fin 4} (h : (0 : Fin 4) < ν) :
    plaquetteDefectZ4 centerFlipConfig (mkPlaq originSiteZ4 0 ν h) = 2 := by
  have hν0 : ν ≠ 0 := ne_of_gt h
  have hl2 : (shiftSiteZ4 originSiteZ4 0, ν) ≠ originLinkZ4 := fun he => hν0 (Prod.mk.inj he).2
  have hl4 : (originSiteZ4, ν) ≠ originLinkZ4 := fun he => hν0 (Prod.mk.inj he).2
  have hl3 : (shiftSiteZ4 originSiteZ4 ν, (0 : Fin 4)) ≠ originLinkZ4 := by
    intro he
    have hv := congrFun (Prod.mk.inj he).1 ν
    simp [shiftSiteZ4, originSiteZ4] at hv
  have hhol : plaquetteHolonomyZ4 centerFlipConfig (mkPlaq originSiteZ4 0 ν h) = negOneSU2 := by
    unfold plaquetteHolonomyZ4 mkPlaq
    dsimp only
    have hl1 : (originSiteZ4, (0 : Fin 4)) = originLinkZ4 := rfl
    simp [centerFlipConfig, hl1, hl2, hl3, hl4]
  unfold plaquetteDefectZ4
  rw [hhol, negOneSU2_trace_re]
  norm_num

private theorem plaquetteDefectZ4_mkPlaq_bwd {ν : Fin 4} (h : (0 : Fin 4) < ν) :
    plaquetteDefectZ4 centerFlipConfig (mkPlaq (unShiftSiteZ4 originSiteZ4 ν) 0 ν h) = 2 := by
  have hν0 : ν ≠ 0 := ne_of_gt h
  have hl2 : (shiftSiteZ4 (unShiftSiteZ4 originSiteZ4 ν) 0, ν) ≠ originLinkZ4 :=
    fun he => hν0 (Prod.mk.inj he).2
  have hl4 : (unShiftSiteZ4 originSiteZ4 ν, ν) ≠ originLinkZ4 :=
    fun he => hν0 (Prod.mk.inj he).2
  have hl1 : (unShiftSiteZ4 originSiteZ4 ν, (0 : Fin 4)) ≠ originLinkZ4 := by
    intro he
    have hv := congrFun (Prod.mk.inj he).1 ν
    simp [unShiftSiteZ4, originSiteZ4] at hv
  have hl0 : (originSiteZ4, (0 : Fin 4)) = originLinkZ4 := rfl
  have hhol : plaquetteHolonomyZ4 centerFlipConfig
      (mkPlaq (unShiftSiteZ4 originSiteZ4 ν) 0 ν h) = negOneSU2 := by
    unfold plaquetteHolonomyZ4 mkPlaq
    dsimp only
    simp [centerFlipConfig, hl1, hl2, hl0, hl4, negOneSU2_inv]
  unfold plaquetteDefectZ4
  rw [hhol, negOneSU2_trace_re]
  norm_num

private theorem plaquetteDefectZ4_centerFlipConfig_of_mem
    {p : PlaquetteZ4} (hp : p ∈ sixOriginPlaquettes) :
    plaquetteDefectZ4 centerFlipConfig p = 2 := by
  unfold sixOriginPlaquettes at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact plaquetteDefectZ4_mkPlaq_fwd (by decide)
  · exact plaquetteDefectZ4_mkPlaq_fwd (by decide)
  · exact plaquetteDefectZ4_mkPlaq_fwd (by decide)
  · exact plaquetteDefectZ4_mkPlaq_bwd (by decide)
  · exact plaquetteDefectZ4_mkPlaq_bwd (by decide)
  · exact plaquetteDefectZ4_mkPlaq_bwd (by decide)

private theorem plaquetteDefectZ4_centerFlipConfig_of_notMem
    {p : PlaquetteZ4} (hp : p ∉ sixOriginPlaquettes) :
    plaquetteDefectZ4 centerFlipConfig p = 0 := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  have hlt : μ < ν := hμν
  have hν0 : ν ≠ 0 := ne_of_gt (Nat.zero_le μ.1 |>.trans_lt hlt)
  have hl2 : (shiftSiteZ4 x μ, ν) ≠ originLinkZ4 := fun he => hν0 (Prod.mk.inj he).2
  have hl4 : (x, ν) ≠ originLinkZ4 := fun he => hν0 (Prod.mk.inj he).2
  have hl1 : (x, μ) ≠ originLinkZ4 := by
    rintro he
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    apply hp
    unfold sixOriginPlaquettes
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases ν
    · exact absurd hlt (by decide)
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
  have hl3 : (shiftSiteZ4 x ν, μ) ≠ originLinkZ4 := by
    rintro he
    rcases Prod.mk.inj he with ⟨hx, rfl⟩
    have hx' : x = unShiftSiteZ4 originSiteZ4 ν := by
      rw [← hx, unShiftSiteZ4_shiftSiteZ4]
    subst hx'
    apply hp
    unfold sixOriginPlaquettes
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases ν
    · exact absurd hlt (by decide)
    · right; right; right; left; rfl
    · right; right; right; right; left; rfl
    · right; right; right; right; right; rfl
  refine (plaquetteDefectZ4_eq_zero_iff (by decide) centerFlipConfig ⟨(x, μ, ν), hμν⟩).mpr ?_
  unfold plaquetteHolonomyZ4
  dsimp only
  simp [centerFlipConfig, hl1, hl2, hl3, hl4]

theorem hasFiniteWilsonActionZ4_centerFlipConfig :
    HasFiniteWilsonActionZ4 centerFlipConfig :=
  summable_of_ne_finset_zero fun _ hp => plaquetteDefectZ4_centerFlipConfig_of_notMem hp

theorem wilsonDefectActionZ4_centerFlipConfig :
    wilsonDefectActionZ4 centerFlipConfig = 12 := by
  unfold wilsonDefectActionZ4
  rw [tsum_eq_sum fun _ hp => plaquetteDefectZ4_centerFlipConfig_of_notMem hp]
  have hsum : ∑ p ∈ sixOriginPlaquettes, plaquetteDefectZ4 centerFlipConfig p =
      ∑ _p ∈ sixOriginPlaquettes, (2 : ℝ) :=
    Finset.sum_congr rfl fun p hp => plaquetteDefectZ4_centerFlipConfig_of_mem hp
  rw [hsum, Finset.sum_const, card_sixOriginPlaquettes]
  norm_num

theorem not_isPureGaugeZ4_centerFlipConfig :
    ¬ IsPureGaugeZ4 centerFlipConfig := by
  intro hpg
  have p0_mem : pFwd1 ∈ sixOriginPlaquettes := by
    simp [sixOriginPlaquettes]
  have h2 := plaquetteDefectZ4_centerFlipConfig_of_mem p0_mem
  have h0 := plaquetteDefectZ4_eq_zero_of_isPureGaugeZ4 (by decide) hpg pFwd1
  linarith

theorem isStationaryWilsonZ4_centerFlipConfig :
    IsStationaryWilsonZ4 centerFlipConfig := by
  refine ⟨hasFiniteWilsonActionZ4_centerFlipConfig, ?_⟩
  intro γ hγ0 hsupp hdiff
  rcases hsupp with ⟨S, hS⟩
  let P := S.biUnion incidentPlaquettesZ4
  have hfun : (fun t : ℝ => wilsonDefectActionZ4 (γ t)) =
      fun t : ℝ => wilsonDefectActionZ4 centerFlipConfig +
        ∑ p ∈ P, (plaquetteDefectZ4 (γ t) p - plaquetteDefectZ4 centerFlipConfig p) := by
    funext t
    exact (wilsonDefectActionZ4_eq_add_sum_of_support hasFiniteWilsonActionZ4_centerFlipConfig
      (hS t)).2
  rw [hfun]
  have hterm : ∀ p ∈ P,
      HasDerivAt (fun t : ℝ => plaquetteDefectZ4 (γ t) p - plaquetteDefectZ4 centerFlipConfig p)
        0 0 := by
    intro p _
    have hdp : DifferentiableAt ℝ (fun t : ℝ => plaquetteDefectZ4 (γ t) p) 0 :=
      differentiableAt_plaquetteDefectZ4 hdiff p
    have hderiv0 : deriv (fun t : ℝ => plaquetteDefectZ4 (γ t) p) 0 = 0 := by
      by_cases hp : p ∈ sixOriginPlaquettes
      · have hmax : IsLocalMax (fun t : ℝ => plaquetteDefectZ4 (γ t) p) 0 := by
          refine Filter.Eventually.of_forall fun t => ?_
          change plaquetteDefectZ4 (γ t) p ≤ plaquetteDefectZ4 (γ 0) p
          rw [hγ0, plaquetteDefectZ4_centerFlipConfig_of_mem hp]
          exact plaquetteDefectZ4_le_two (by decide) (γ t) p
        exact hmax.deriv_eq_zero
      · have hmin : IsLocalMin (fun t : ℝ => plaquetteDefectZ4 (γ t) p) 0 := by
          refine Filter.Eventually.of_forall fun t => ?_
          change plaquetteDefectZ4 (γ 0) p ≤ plaquetteDefectZ4 (γ t) p
          rw [hγ0, plaquetteDefectZ4_centerFlipConfig_of_notMem hp]
          exact plaquetteDefectZ4_nonneg (by decide) (γ t) p
        exact hmin.deriv_eq_zero
    have hd1 : HasDerivAt (fun t : ℝ => plaquetteDefectZ4 (γ t) p)
        (deriv (fun t : ℝ => plaquetteDefectZ4 (γ t) p) 0) 0 := hdp.hasDerivAt
    rw [hderiv0] at hd1
    simpa using hd1.sub_const (plaquetteDefectZ4 centerFlipConfig p)
  have hsum_deriv : HasDerivAt
      (fun t : ℝ => ∑ p ∈ P, (plaquetteDefectZ4 (γ t) p - plaquetteDefectZ4 centerFlipConfig p))
      (∑ _p ∈ P, (0 : ℝ)) 0 :=
    HasDerivAt.fun_sum hterm
  simp only [Finset.sum_const_zero] at hsum_deriv
  simpa using hsum_deriv.const_add (wilsonDefectActionZ4 centerFlipConfig)

/-- Complete proof of Conjunct 1 of `Claim.smallCurvatureStationaryActionGapSU2`. -/
theorem exists_stationary_not_pureGauge_action_twelve :
    ∃ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U ∧ wilsonDefectActionZ4 U = 12 :=
  ⟨centerFlipConfig,
   isStationaryWilsonZ4_centerFlipConfig,
   not_isPureGaugeZ4_centerFlipConfig,
   wilsonDefectActionZ4_centerFlipConfig⟩

end TruthMines.Results.YangMills4DStationaryGap
