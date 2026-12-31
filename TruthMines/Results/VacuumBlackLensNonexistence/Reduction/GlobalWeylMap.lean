module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.Interfaces
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.CanonicalPattern
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seam C2: Global Weyl Map, Harmonic Conjugate, Chart Regularity & Canonical Orientation

Constructs `GlobalWeylMapData S c1` and identifies every ordinary axis corner
with a site of the normalized Weyl pattern, using the modular components under `Reduction/GlobalWeylMap/`:
- `GlobalDiffeo.exists_rawGlobalWeylDiffeo` & `transformed_weyl_package`: global `C^∞` Weyl
  diffeomorphism `c1.B_reg ≃ₘ^∞ ℍ₊`, chart-consistent `hodge_on_chart`, interior smoothness,
  and all 25 coordinate vacuum Ricci equations.
- `AxisBoundary` & `HorizonBoundary.exists_rawHorizonBoundaryData`: continuous boundary extension
  `orbitMapRaw`, orbit injectivity `orbitMapRaw_fiber_eq`, properness at infinity
  `orbitMapRaw_proper_end`, degenerate (`S.κ = 0`) and nondegenerate (`0 < S.κ`) horizon limits,
  open-horizon rod factorization, and horizon-pole Gram pullback.
- `CanonicalPattern.mkCanonicalWeyl_chart` & `unreflPattern_props`: Hestenes `C¹`-extended
  `Weyl.Chart e.endpoints`, sign-normalized primitive rod chains, and equivariant horizon
  homeomorphisms.
- `WeylMap.orientation_dichotomy`: selects either the unreflected (`τ = 1, basis = 1`) or
  reflected (`τ = -1, basis = Bridges.angularSwapMat`) orientation so that the canonical
  orientation inequality holds unconditionally.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction

open Filter Finset Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix Real
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Bridges
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

noncomputable section

/-! ## 1. Symmetrization and Basis Algebra Helpers -/

/-- Symmetrized part `(1/2) • (M + Mᵀ)` of a `3 × 3` matrix.
Preserves every symmetric matrix identically while ensuring `hsym : ∀ q, 0 ≤ q.1 → (G q)ᵀ = G q`
even at degenerate horizon punctures where `limUnder` has no limit. -/
private def symPart (M : Mat) : Mat :=
  (1 / 2 : ℝ) • (M + Mᵀ)

private lemma symPart_transpose (M : Mat) : (symPart M)ᵀ = symPart M := by
  unfold symPart
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

private lemma symPart_of_symm {M : Mat} (h : Mᵀ = M) : symPart M = M := by
  ext i j
  have hij : Mᵀ i j = M i j := congrFun (congrFun h i) j
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hij]
  ring

private lemma symPart_zero_zero (M : Mat) : symPart M 0 0 = M 0 0 := by
  simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

private lemma rodFactorization_symPart {G : Plane → Mat} {n : Vec} {x₀ : ℝ}
    (h : WeylMap.RodFactorization G n x₀) :
    WeylMap.RodFactorization (fun p => symPart (G p)) n x₀ := by
  obtain ⟨B, hB_cd, hB_det, hB_fac⟩ := h.exists_factor
  exact
    { nonzero := h.nonzero
      symm := Eventually.of_forall fun p => symPart_transpose (G p)
      exists_factor := ⟨B, hB_cd, hB_det,
        (h.symm.and hB_fac).mono fun p ⟨hs, hf⟩ => by rw [symPart_of_symm hs, hf]⟩ }

private lemma killingBasisMatrix_det_ne {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : B = 1 ∨ B = Bridges.angularSwapMat) :
    (killingBasisMatrix 1 B).det ≠ 0 := fun h0 => by
  have h1 := killingBasisMatrix_det_sq_one hB
  rw [h0] at h1
  norm_num at h1

private lemma killingBasisMatrix_zero_zero {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : B = 1 ∨ B = Bridges.angularSwapMat) (M : Mat) :
    ((killingBasisMatrix 1 B)ᵀ * M * killingBasisMatrix 1 B) 0 0 = M 0 0 := by
  rcases hB with rfl | rfl <;>
    simp [killingBasisMatrix, Bridges.angularSwapMat, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three]

private lemma killingBasisMatrix_one_eq : killingBasisMatrix 1 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [killingBasisMatrix]

private lemma killingBasisMatrix_swap_sq :
    killingBasisMatrix 1 Bridges.angularSwapMat * killingBasisMatrix 1 Bridges.angularSwapMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [killingBasisMatrix, Bridges.angularSwapMat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma killingBasisMatrix_swap_inv :
    (killingBasisMatrix 1 Bridges.angularSwapMat)⁻¹ = killingBasisMatrix 1 Bridges.angularSwapMat :=
  Matrix.inv_eq_right_inv killingBasisMatrix_swap_sq

private lemma killingBasisMatrix_swap_mulVec_rotation (v : ℤ × ℤ) :
    killingBasisMatrix 1 Bridges.angularSwapMat *ᵥ rotation v =
      rotation (applyMat2Z Bridges.angularSwapMat v) := by
  ext i; fin_cases i <;>
    simp [killingBasisMatrix, Bridges.angularSwapMat, rotation, applyMat2Z,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma killingBasisMatrix_swap_mulVec_gen (a b : ℝ) :
    killingBasisMatrix 1 Bridges.angularSwapMat *ᵥ ![1, a, b] = ![1, b, a] := by
  ext i; fin_cases i <;>
    simp [killingBasisMatrix, Bridges.angularSwapMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma applyMat2Z_swap_eq (v : ℤ × ℤ) :
    applyMat2Z Bridges.angularSwapMat v = (v.2, v.1) := by
  ext <;> simp [applyMat2Z, Bridges.angularSwapMat]

private lemma applyMat2Z_swap_prim {v : ℤ × ℤ} (hv : PrimitiveLatticeVec v) :
    PrimitiveLatticeVec (applyMat2Z Bridges.angularSwapMat v) := by
  rw [applyMat2Z_swap_eq]; unfold PrimitiveLatticeVec; rw [Int.gcd_comm]; exact hv

private lemma weylJacobian_id (z : Plane) :
    WeylMap.weylJacobian (fun u : Plane => u.1) (fun u : Plane => u.2) z = 1 := by
  have hf0 : WeylMap.partialP 0 (fun u : Plane => u.1) z = 1 := by
    unfold WeylMap.partialP
    rw [(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).fderiv]; rfl
  have hf1 : WeylMap.partialP 1 (fun u : Plane => u.1) z = 0 := by
    unfold WeylMap.partialP
    rw [(hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).fderiv]; rfl
  have hs0 : WeylMap.partialP 0 (fun u : Plane => u.2) z = 0 := by
    unfold WeylMap.partialP
    rw [(hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).fderiv]; rfl
  have hs1 : WeylMap.partialP 1 (fun u : Plane => u.2) z = 1 := by
    unfold WeylMap.partialP
    rw [(hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).fderiv]; rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [WeylMap.weylJacobian, hf0, hf1, hs0, hs1]

private lemma rad_affine_ge {τ x₀ : ℝ} (hτ : τ = 1 ∨ τ = -1) (p : Plane) :
    rad 0 p ≤ rad 0 (p.1, τ * p.2 + x₀) + |x₀| := by
  have hτ_sq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  set a : ℝ := rad 0 (p.1, τ * p.2 + x₀)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = p.1 ^ 2 + (τ * p.2 + x₀) ^ 2 := by
    dsimp only [a, rad]; rw [sub_zero, Real.sq_sqrt (by positivity)]
  have h2_le : (τ * p.2 + x₀) ^ 2 ≤ a ^ 2 := by rw [ha_sq]; linarith [sq_nonneg p.1]
  have habs_le : |τ * p.2 + x₀| ≤ a := by
    have h1 : |τ * p.2 + x₀| ^ 2 ≤ a ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (τ * p.2 + x₀), ha_nn]
  have hcross : -(2 * (τ * p.2 + x₀) * x₀) ≤ 2 * a * |x₀| := by
    have h1 : -(2 * (τ * p.2 + x₀) * x₀) ≤ 2 * |τ * p.2 + x₀| * |x₀| := by
      have h := neg_le_abs ((τ * p.2 + x₀) * x₀)
      rw [abs_mul] at h
      linarith
    have h2 : 2 * |τ * p.2 + x₀| * |x₀| ≤ 2 * a * |x₀| := by
      nlinarith [habs_le, abs_nonneg x₀]
    linarith
  have hsq_le : p.1 ^ 2 + (p.2 - 0) ^ 2 ≤ (a + |x₀|) ^ 2 := by
    have htz : (τ * p.2) ^ 2 = p.2 ^ 2 := by
      calc (τ * p.2) ^ 2 = (τ * τ) * p.2 ^ 2 := by ring
        _ = p.2 ^ 2 := by rw [hτ_sq, one_mul]
    have hexp : p.1 ^ 2 + (p.2 - 0) ^ 2 =
        p.1 ^ 2 + (τ * p.2 + x₀) ^ 2 + x₀ ^ 2 - 2 * (τ * p.2 + x₀) * x₀ := by
      rw [sub_zero, ← htz]; ring
    rw [hexp, ← ha_sq, ← sq_abs x₀]
    nlinarith [hcross]
  calc rad 0 p = Real.sqrt (p.1 ^ 2 + (p.2 - 0) ^ 2) := rfl
    _ ≤ Real.sqrt ((a + |x₀|) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = a + |x₀| := Real.sqrt_sq (by positivity)

/-! ## 2. Unified Gauge Builder for `GlobalWeylMapData S c1` -/

private def buildGlobalWeylMapData {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) (bd : RawHorizonBoundaryData raw)
    {τ x₀ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (basis : Matrix (Fin 2) (Fin 2) ℤ) (hB : basis = 1 ∨ basis = Bridges.angularSwapMat)
    (e : Pattern)
    (he_h : e.h = bd.x_max - bd.x_min)
    (he_time : e.generator 0 = 1)
    (he_angles : ∀ d : End, e.angles d = Angles.smooth)
    (hgen : killingBasisMatrix 1 basis *ᵥ e.generator = ![1, S.Ω₁, S.Ω₂])
    (hopenRods : ∀ x : ℝ, x ∉ e.endpoints →
      WeylMap.RodFactorization
        (fun p => symPart ((killingBasisMatrix 1 basis)ᵀ *
          gramRaw raw (p.1, τ * (p.2 - x₀)) * killingBasisMatrix 1 basis))
        (e.n x) x)
    (hH : S.H ≃ₜ TorusGluedSpace (e.left.rod e.h) (e.right.rod e.h))
    (hH_equiv : ∀ (ψ₁ ψ₂ : ℝ) (q : S.H),
      S.horizonEmb (hH.symm
        (torusGluedAct (e.left.rod e.h) (e.right.rod e.h) ψ₁ ψ₂ (hH q))) =
      S.axialFlow ((basis 0 0 : ℝ) * ψ₁ + (basis 0 1 : ℝ) * ψ₂)
        ((basis 1 0 : ℝ) * ψ₁ + (basis 1 1 : ℝ) * ψ₂) (S.horizonEmb q))
    (h_start : ∀ d : End, e.h ∈ (e.chain d).sites)
    (h_last : ∀ d : End, (e.chain d).tip ∈ (e.chain d).sites)
    (h_bounds : ∀ d : End, ∀ i ∈ (e.chain d).sites, e.h ≤ i ∧ i ≤ (e.chain d).tip)
    (h_far : ∀ d : End, (e.chain d).rod (e.chain d).tip = d.standard)
    (h_prim : ∀ d : End, ∀ i ∈ (e.chain d).sites,
      let u := (e.chain d).rod i
      Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2))
    (h_basis : ∀ d : End, ∀ i ∈ (e.chain d).sites, ∀ j ∈ (e.chain d).sites,
      adjacent (e.chain d).sites i j → index ((e.chain d).rod i) ((e.chain d).rod j) = 1)
    (h_orient : e.h < e.right.tip → e.h < e.left.tip ∧
      lapse (mkCanonicalWeyl fun p => symPart ((killingBasisMatrix 1 basis)ᵀ *
        gramRaw raw (p.1, τ * (p.2 - x₀)) * killingBasisMatrix 1 basis)) e.right.tip ≤
      lapse (mkCanonicalWeyl fun p => symPart ((killingBasisMatrix 1 basis)ᵀ *
        gramRaw raw (p.1, τ * (p.2 - x₀)) * killingBasisMatrix 1 basis)) (e.h - e.left.tip))
    (h_corners : ∀ d : End, ∀ i ∈ (e.chain d).sites.erase e.h,
      ∃ p₀ ∈ axisCorners S, (orbitMapRaw raw p₀).1 = 0 ∧
        τ * (orbitMapRaw raw p₀).2 + x₀ = d.height e.h i)
    (h_hor_Icc : ∀ x ∈ Icc bd.x_min bd.x_max, τ * x + x₀ ∈ Icc 0 e.h)
    (h_poles :
      let orbitMap : S.M → Plane := fun p => ((orbitMapRaw raw p).1, τ * (orbitMapRaw raw p).2 + x₀)
      ((∀ q : S.H, c1.horizonMeridian.s q = 0 →
          Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior) (nhds (0, 0))) ∧
       (∀ q : S.H, c1.horizonMeridian.s q = c1.horizonMeridian.L_H →
          Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior) (nhds (0, e.h))) ∧
       Tendsto (fun ρ => (orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0))).2)
         (𝓝[>] 0) (End.left.germ 0) ∧
       Tendsto (fun ρ => (orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H))).2)
         (𝓝[>] 0) (End.right.germ e.h)) ∨
      ((∀ q : S.H, c1.horizonMeridian.s q = 0 →
          Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior) (nhds (0, e.h))) ∧
       (∀ q : S.H, c1.horizonMeridian.s q = c1.horizonMeridian.L_H →
          Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior) (nhds (0, 0))) ∧
       Tendsto (fun ρ => (orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0))).2)
         (𝓝[>] 0) (End.right.germ e.h) ∧
       Tendsto (fun ρ => (orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H))).2)
         (𝓝[>] 0) (End.left.germ 0))) :
    GlobalWeylMapData S c1 := by
  have hτ_sq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hτ_inv : ∀ x : ℝ, τ * (τ * x + x₀ - x₀) = x := fun x => by
    calc τ * (τ * x + x₀ - x₀) = (τ * τ) * x := by ring
      _ = x := by rw [hτ_sq, one_mul]
  have hτ_inv' : ∀ x : ℝ, τ * (τ * (x - x₀)) + x₀ = x := fun x => by
    calc τ * (τ * (x - x₀)) + x₀ = (τ * τ) * (x - x₀) + x₀ := by ring
      _ = x := by rw [hτ_sq]; ring
  let K : Mat := killingBasisMatrix 1 basis
  let T : Plane → Plane := fun q => (q.1, τ * q.2 + x₀)
  have hT_sm : ContDiff ℝ ∞ T :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
  let orbitMap : S.M → Plane := fun p => T (orbitMapRaw raw p)
  let G_final : Plane → Mat := fun q => symPart (Kᵀ * gramRaw raw (q.1, τ * (q.2 - x₀)) * K)
  let w : Weyl := mkCanonicalWeyl G_final
  let weylOnB : c1.B_reg → Plane := fun b => (yB S c1 b, τ * raw.nhc.xB b + x₀)
  let weylInv : Plane → c1.B_reg := fun q => raw.weylInv (q.1, τ * (q.2 - x₀))
  let A : Plane → ℝ := fun q => raw.A (q.1, τ * (q.2 - x₀))
  let G_weyl : Plane → Mat := fun q => Kᵀ * c1.gramOnB (weylInv q) * K
  obtain ⟨hleft, hright, hinv_sm, hA_sm, hA_pos, hG_sm, hG_symm, hG_det, hG_ang,
    hhodge_chart, hric_weyl⟩ := transformed_weyl_package raw hτ hB
  have hG_final_pos : ∀ q : Plane, 0 < q.1 → G_final q = G_weyl q := fun q hq => by
    have hraw : gramRaw raw (q.1, τ * (q.2 - x₀)) = c1.gramOnB (weylInv q) :=
      gramRaw_pos raw hq
    show symPart (Kᵀ * gramRaw raw (q.1, τ * (q.2 - x₀)) * K) = G_weyl q
    rw [hraw]
    exact symPart_of_symm (hG_symm q hq)
  have hG_final_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun q => G_final q i j) {q : Plane | 0 < q.1} :=
    fun i j => (hG_sm i j).congr fun q hq => congrFun (congrFun (hG_final_pos q hq) i) j
  have hG_final_det : ∀ q : Plane, 0 < q.1 → (G_final q).det = -q.1 ^ 2 / 4 := fun q hq => by
    rw [hG_final_pos q hq]; exact hG_det q hq
  have hchart : w.Chart e.endpoints :=
    mkCanonicalWeyl_chart (fun q _ => symPart_transpose _) hG_final_det hG_final_sm
      (fun x hx => ⟨e.n x, hopenRods x hx⟩)
  have horb_reg_set : {p ∈ S.exterior | 0 < (orbitMap p).1} = regularExterior S := by
    ext p; constructor
    · rintro ⟨hp, hpos⟩; exact (orbitMapRaw_pos_iff raw hp).mp hpos
    · intro hreg; exact ⟨hreg.1, (orbitMapRaw_pos_iff raw hreg.1).mpr hreg⟩
  have hgram_poles : 0 < S.κ → ∀ q : S.H, ∀ x_H : ℝ,
      (c1.horizonMeridian.s q = 0 ∨ c1.horizonMeridian.s q = c1.horizonMeridian.L_H) →
      Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior) (nhds (0, x_H)) →
      w.g (0, x_H) = Kᵀ * S.killingGram (S.horizonEmb q) * K := by
    intro hκ q x_H hs hlim
    have hmem_cl : S.horizonEmb q ∈ closure S.exterior := by
      have h1 : S.horizonEmb q ∈ Set.range S.horizonEmb := ⟨q, rfl⟩
      rw [S.horizonEmb_range] at h1
      exact frontier_subset_closure h1.2
    have : (nhdsWithin (S.horizonEmb q) S.exterior).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    obtain ⟨θ₁, θ₂, horb_q⟩ := c1.horizonMeridian.orbit_surj q
    have hgram_q : S.killingGram (S.horizonEmb q) =
        S.killingGram (S.horizonEmb (c1.horizonMeridian.γ (c1.horizonMeridian.s q))) := by
      rw [← horb_q, killingGram_axial]
    have hsym_q : (Kᵀ * S.killingGram (S.horizonEmb q) * K)ᵀ =
        Kᵀ * S.killingGram (S.horizonEmb q) * K := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        killingGram_symm, Matrix.mul_assoc]
    rcases bd.poles_branch with
      ⟨hL0, hRL, _, _, hGmin, hGmax, _⟩ | ⟨hL0, hRL, _, _, hGmax, hGmin, _⟩
    · rcases hs with hs0 | hsL
      · have hlim' : Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior)
            (𝓝 (0, τ * bd.x_min + x₀)) :=
          hT_sm.continuous.continuousAt.tendsto.comp (hL0 q hs0)
        have hxH : x_H = τ * bd.x_min + x₀ := congrArg Prod.snd (tendsto_nhds_unique hlim hlim')
        show symPart (Kᵀ * gramRaw raw (0, τ * (x_H - x₀)) * K) = _
        rw [hxH, hτ_inv, hGmin hκ, ← hs0, ← hgram_q, symPart_of_symm hsym_q]
      · have hlim' : Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior)
            (𝓝 (0, τ * bd.x_max + x₀)) :=
          hT_sm.continuous.continuousAt.tendsto.comp (hRL q hsL)
        have hxH : x_H = τ * bd.x_max + x₀ := congrArg Prod.snd (tendsto_nhds_unique hlim hlim')
        show symPart (Kᵀ * gramRaw raw (0, τ * (x_H - x₀)) * K) = _
        rw [hxH, hτ_inv, hGmax hκ, ← hsL, ← hgram_q, symPart_of_symm hsym_q]
    · rcases hs with hs0 | hsL
      · have hlim' : Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior)
            (𝓝 (0, τ * bd.x_max + x₀)) :=
          hT_sm.continuous.continuousAt.tendsto.comp (hL0 q hs0)
        have hxH : x_H = τ * bd.x_max + x₀ := congrArg Prod.snd (tendsto_nhds_unique hlim hlim')
        show symPart (Kᵀ * gramRaw raw (0, τ * (x_H - x₀)) * K) = _
        rw [hxH, hτ_inv, hGmax hκ, ← hs0, ← hgram_q, symPart_of_symm hsym_q]
      · have hlim' : Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior)
            (𝓝 (0, τ * bd.x_min + x₀)) :=
          hT_sm.continuous.continuousAt.tendsto.comp (hRL q hsL)
        have hxH : x_H = τ * bd.x_min + x₀ := congrArg Prod.snd (tendsto_nhds_unique hlim hlim')
        show symPart (Kᵀ * gramRaw raw (0, τ * (x_H - x₀)) * K) = _
        rw [hxH, hτ_inv, hGmin hκ, ← hsL, ← hgram_q, symPart_of_symm hsym_q]
  exact
    { w := w
      e := e
      degenerate_iff := by rw [he_h, sub_eq_zero, eq_comm]; exact bd.degenerate_iff
      length := by rw [he_h]; exact sub_nonneg.mpr bd.x_min_le
      time := he_time
      angles_smooth := he_angles
      basis := basis
      basis_std_or_swap := hB
      orbitMap := orbitMap
      orbitMap_continuous := hT_sm.continuous.comp_continuousOn (orbitMapRaw_continuousOn raw)
      orbitMap_smooth_regular := by
        rw [horb_reg_set]
        exact hT_sm.contMDiff.comp_contMDiffOn (orbitMapRaw_smooth_regular raw)
      orbitMap_station := fun s p hp => by
        show T (orbitMapRaw raw (S.stationFlow s p)) = T (orbitMapRaw raw p)
        rw [orbitMapRaw_station raw s hp]
      orbitMap_axial := fun θ₁ θ₂ p hp => by
        show T (orbitMapRaw raw (S.axialFlow θ₁ θ₂ p)) = T (orbitMapRaw raw p)
        rw [orbitMapRaw_axial raw θ₁ θ₂ hp]
      orbitMap_nonneg := fun p hp => orbitMapRaw_nonneg raw hp
      orbitMap_pos_iff := fun p hp =>
        (orbitMapRaw_pos_iff raw hp).trans ⟨And.right, fun h => ⟨hp, h⟩⟩
      orbitMap_surj_open := fun q hq => by
        obtain ⟨p, hp, hpeq⟩ := orbitMapRaw_surj_open raw (q := (q.1, τ * (q.2 - x₀))) hq
        refine ⟨p, hp, ?_⟩
        show ((orbitMapRaw raw p).1, τ * (orbitMapRaw raw p).2 + x₀) = q
        rw [hpeq]; exact Prod.ext rfl (hτ_inv' q.2)
      gram_pullback := fun p hp => by
        show symPart (Kᵀ * gramRaw raw ((orbitMapRaw raw p).1,
            τ * (τ * (orbitMapRaw raw p).2 + x₀ - x₀)) * K) = Kᵀ * S.killingGram p * K
        rw [hτ_inv, show ((orbitMapRaw raw p).1, (orbitMapRaw raw p).2) = orbitMapRaw raw p from rfl,
          gramRaw_eq_killingGram_exterior raw hp]
        exact symPart_of_symm (by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            killingGram_symm, Matrix.mul_assoc])
      gram_pullback_horizon_poles := hgram_poles
      generator_eq := hgen
      weylOnB := weylOnB
      weylOnB_eq := fun p hp => by
        show ((orbitMapRaw raw p).1, τ * (orbitMapRaw raw p).2 + x₀) = weylOnB (c1.proj p)
        rw [orbitMapRaw_eq_on_regular raw hp]; rfl
      weylInv := weylInv
      weylOnB_left_inv := hleft
      weylOnB_right_inv := hright
      weylInv_smooth := hinv_sm
      A := A
      A_smooth := hA_sm
      A_pos := hA_pos
      hodge_on_chart := hhodge_chart
      chart := hchart
      pullback :=
        ⟨{p : Plane | 0 < p.1}, fun p => A p • (1 : WeylMap.BaseMat), G_weyl, id, A,
          isOpen_lt continuous_const continuous_fst,
          contDiffOn_id, mapsTo_id _, by simp,
          fun a b => by
            by_cases hab : a = b
            · subst hab; simpa [Matrix.one_apply] using hA_sm
            · simpa [Matrix.one_apply, hab] using (contDiffOn_const (c := (0 : ℝ)))
          , fun z hz =>
            ⟨by simp [Matrix.transpose_smul],
             by simpa [Matrix.one_apply] using hA_pos z hz,
             by rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
                exact sq_pos_of_pos (hA_pos z hz)⟩
          , hG_sm
          , fun z hz => by
              change 0 < z.1 at hz
              rw [hG_det z hz, neg_div]
              have hpos : 0 < z.1 ^ 2 / 4 := by positivity
              linarith
          , hA_sm, hA_pos, hG_final_sm
          , fun z _ => by simp [weylJacobian_id]
          , fun z hz => hG_final_pos z hz
          , fun z hz i j => hric_weyl z hz i j⟩
      openRods := hopenRods
      angularPos := fun p hp => by
        change 0 < G_final p 1 1 ∧ 0 < WeylMap.angularDet (G_final p)
        rw [hG_final_pos p hp]
        exact hG_ang p hp
      horizonHomeo := hH
      horizon_equivariant := hH_equiv
      ends_start := h_start
      ends_last := h_last
      ends_bounds := h_bounds
      ends_far := h_far
      ends_primitive := h_prim
      ends_basis := h_basis
      orientation := h_orient
      corners_correspondence := fun d i hi => by
        obtain ⟨p₀, hp₀, h1, h2⟩ := h_corners d i hi
        exact ⟨p₀, hp₀, Prod.ext h1 h2⟩
      orbitMap_fiber_eq := fun p hp p' hp' => by
        rw [← orbitMapRaw_fiber_eq raw hp hp']
        constructor
        · intro heq
          have h1 : (orbitMapRaw raw p).1 = (orbitMapRaw raw p').1 := by
            simpa [orbitMap, T] using congrArg Prod.fst heq
          have h2 : τ * (orbitMapRaw raw p).2 + x₀ = τ * (orbitMapRaw raw p').2 + x₀ := by
            simpa [orbitMap, T] using congrArg Prod.snd heq
          have h2' : (orbitMapRaw raw p).2 = (orbitMapRaw raw p').2 := by
            have := congrArg (fun t => τ * (t - x₀)) h2
            simpa only [hτ_inv] using this
          exact Prod.ext h1 h2'
        · intro heq; exact congrArg T heq
      orbitMap_proper_end := fun R_W => by
        obtain ⟨R_e, hRe_ge, hRe⟩ := orbitMapRaw_proper_end raw (R_W + |x₀|)
        refine ⟨R_e, hRe_ge, fun x hx => ?_⟩
        have h1 := hRe x hx
        have h2 := rad_affine_ge (x₀ := x₀) hτ (orbitMapRaw raw (S.endChart x))
        change R_W < rad 0 ((orbitMapRaw raw (S.endChart x)).1,
          τ * (orbitMapRaw raw (S.endChart x)).2 + x₀)
        linarith
      horizon_limit := fun q => by
        obtain ⟨x_H, hxH, hlim⟩ := bd.horizon_limit q
        exact ⟨τ * x_H + x₀, h_hor_Icc x_H hxH, hT_sm.continuous.continuousAt.tendsto.comp hlim⟩
      horizon_poles := h_poles }

/-! ## 3. Reflected Pattern (`τ = -1, x₀ = bd.x_max, basis = Bridges.angularSwapMat`) -/

private def reflChain (C : Chain) : Chain where
  sites := C.sites
  rod := fun i => canonPrim (applyMat2Z Bridges.angularSwapMat (C.rod i))
  tip := C.tip

private def reflPattern {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw) : Pattern where
  h := bd.x_max - bd.x_min
  left := reflChain (unreflPattern bd).right
  right := reflChain (unreflPattern bd).left
  generator := ![1, S.Ω₂, S.Ω₁]
  angles := fun _ => Angles.smooth

private lemma mem_reflPattern_endpoints_iff {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {raw : RawGlobalWeylDiffeo S c1}
    (bd : RawHorizonBoundaryData raw) (x : ℝ) :
    x ∈ (reflPattern bd).endpoints ↔ (bd.x_max - bd.x_min) - x ∈ (unreflPattern bd).endpoints := by
  set h := bd.x_max - bd.x_min
  simp only [Pattern.endpoints, reflPattern, reflChain, unreflPattern, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro (hL | ⟨i, hi, rfl⟩)
    · exact Or.inr ⟨x, hL, rfl⟩
    · exact Or.inl (by rw [show h - (bd.x_max - bd.x_min - i) = i by dsimp only [h]; ring]; exact hi)
  · rintro (hR | ⟨i, hi, heq⟩)
    · exact Or.inr ⟨h - x, hR, by ring⟩
    · have : i = x := by linarith
      exact Or.inl (this ▸ hi)

private lemma tendsto_sub_germ_left (a c : ℝ) :
    Tendsto (fun x : ℝ => c - x) (End.left.germ a) (End.right.germ (c - a)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact ((continuous_const.sub continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
    change c - a < c - x; linarith

private lemma tendsto_sub_germ_right (a c : ℝ) :
    Tendsto (fun x : ℝ => c - x) (End.right.germ a) (End.left.germ (c - a)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact ((continuous_const.sub continuous_id).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
    change c - x < c - a; linarith

private lemma tendsto_sub_const_germ_left (a c : ℝ) :
    Tendsto (fun x : ℝ => x - c) (End.left.germ a) (End.left.germ (a - c)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < a)
    change x - c < a - c; linarith

private lemma tendsto_sub_const_germ_right (a c : ℝ) :
    Tendsto (fun x : ℝ => x - c) (End.right.germ a) (End.right.germ (a - c)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
    change a - c < x - c; linarith

private def torusGlued_reflect_canon (vL vR : ℤ × ℤ) :
    TorusGluedSpace vL vR ≃ₜ
      TorusGluedSpace (canonPrim (applyMat2Z Bridges.angularSwapMat vR))
        (canonPrim (applyMat2Z Bridges.angularSwapMat vL)) :=
  ((torusGlued_reflect_weyl vL vR).trans
    (torusGlued_canon_left (applyMat2Z Bridges.angularSwapMat vR)
      (applyMat2Z Bridges.angularSwapMat vL))).trans
    (torusGlued_canon_right (canonPrim (applyMat2Z Bridges.angularSwapMat vR))
      (applyMat2Z Bridges.angularSwapMat vL))

private lemma torusGlued_reflect_canon_symm_act (vL vR : ℤ × ℤ) (ψ₁ ψ₂ : ℝ)
    (x : TorusGluedSpace vL vR) :
    (torusGlued_reflect_canon vL vR).symm
      (torusGluedAct (canonPrim (applyMat2Z Bridges.angularSwapMat vR))
        (canonPrim (applyMat2Z Bridges.angularSwapMat vL)) ψ₁ ψ₂
        (torusGlued_reflect_canon vL vR x)) =
    torusGluedAct vL vR ψ₂ ψ₁ x := by
  simp only [torusGlued_reflect_canon, Homeomorph.trans_apply, Homeomorph.symm_trans_apply]
  rw [torusGlued_canon_right_symm_act, torusGlued_canon_left_symm_act,
    torusGlued_reflect_weyl_symm_act]

/-! ## 4. Main Exported Theorem: `globalWeylMapData_exists` -/

private theorem rawCorner_mem_unreflSites {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} {raw : RawGlobalWeylDiffeo S c1}
    (bd : RawHorizonBoundaryData raw) {p : S.M} (hp : p ∈ axisCorners S) :
    let e := unreflPattern bd
    ∃ d : End, ∃ i ∈ (e.chain d).sites.erase e.h,
      (orbitMapRaw raw p).2 - bd.x_min = d.height e.h i := by
  intro e
  let x := (orbitMapRaw raw p).2
  have hx : x ∈ rawAllCorners raw :=
    (mem_rawAllCorners_iff raw x).mpr ⟨p, hp, Prod.ext (axisCorner_orbitMapRaw_fst raw hp) rfl⟩
  rcases rawAllCorners_disjoint_horizon bd hx with hleft | hright
  · refine ⟨.left, bd.x_max - x, Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
    · change bd.x_max - x ≠ bd.x_max - bd.x_min
      linarith
    · change bd.x_max - x ∈ unreflLeftSites bd
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, hleft⟩, rfl⟩)
    · change x - bd.x_min = bd.x_max - bd.x_min - (bd.x_max - x)
      ring
  · refine ⟨.right, x - bd.x_min, Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
    · change x - bd.x_min ≠ bd.x_max - bd.x_min
      linarith
    · change x - bd.x_min ∈ unreflRightSites bd
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, hright⟩, rfl⟩)

/-- **Seam C2 Master Theorem**:
Every smooth 5D vacuum black hole exterior `S` equipped with `OrbitManifoldData S` admits a
canonical orientation-normalized `GlobalWeylMapData S c1`, in which every slice torus fixed
point is represented by an ordinary axis site. -/
theorem globalWeylMapData_exists (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) :
    ∃ c2 : GlobalWeylMapData S c1, ∀ p ∈ axisCorners S,
      ∃ d : End, ∃ i ∈ (c2.e.chain d).sites.erase c2.e.h,
        c2.orbitMap p = (0, d.height c2.e.h i) := by
  obtain ⟨raw⟩ := exists_rawGlobalWeylDiffeo S c1
  obtain ⟨bd⟩ := exists_rawHorizonBoundaryData raw
  set e₀ : Pattern := unreflPattern bd
  set h : ℝ := bd.x_max - bd.x_min
  have hh_nn : 0 ≤ h := sub_nonneg.mpr bd.x_min_le
  obtain ⟨h_start₀, h_last₀, h_bounds₀, h_far₀, h_prim₀, h_basis₀, h_corners₀, h_openRods₀,
    ⟨hH₀, hH₀_equiv⟩⟩ := unreflPattern_props bd
  let lLapse : ℝ := Real.sqrt (-gramRaw raw (0, bd.x_max - e₀.left.tip) 0 0)
  let rLapse : ℝ := Real.sqrt (-gramRaw raw (0, e₀.right.tip + bd.x_min) 0 0)
  rcases WeylMap.orientation_dichotomy h e₀.left.tip e₀.right.tip lLapse rLapse with
    horient_unrefl | horient_refl
  · -- **Case 1 (Unreflected)**: `τ = 1`, `x₀ = -bd.x_min`, `basis = 1`, `e = e₀`
    refine ⟨buildGlobalWeylMapData raw bd (τ := 1) (x₀ := -bd.x_min) (Or.inl rfl)
      1 (Or.inl rfl) e₀ rfl rfl (fun _ => rfl) ?_ ?_ hH₀ ?_
      h_start₀ h_last₀ h_bounds₀ h_far₀ h_prim₀ h_basis₀ ?_ ?_ ?_ ?_, ?_⟩
    · -- `generator_eq`
      rw [killingBasisMatrix_one_eq, Matrix.one_mulVec]; rfl
    · -- `openRods`
      intro x hx
      have hraw := h_openRods₀ x hx
      have htr := rodFactorization_transform hraw (τ := 1) (x₀ := -bd.x_min) (c := 1)
        (K := killingBasisMatrix 1 1) (Or.inl rfl) one_ne_zero
        (killingBasisMatrix_det_ne (Or.inl rfl))
      have hx' : (1 : ℝ) * (x + bd.x_min) + -bd.x_min = x := by ring
      have hn' : (1 : ℝ) • ((killingBasisMatrix 1 1)⁻¹ *ᵥ e₀.n x) = e₀.n x := by
        have hinv1 : (1 : Mat)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one (1 : Mat))
        rw [killingBasisMatrix_one_eq, hinv1, Matrix.one_mulVec, one_smul]
      rw [hx', hn'] at htr
      exact rodFactorization_symPart htr
    · -- `horizon_equivariant`
      intro ψ₁ ψ₂ q
      simpa using hH₀_equiv ψ₁ ψ₂ q
    · -- `orientation`
      intro hlt
      have ⟨hL, hle⟩ := horient_unrefl hlt
      refine ⟨hL, ?_⟩
      have h1 : lapse (mkCanonicalWeyl fun p => symPart ((killingBasisMatrix 1 1)ᵀ *
          gramRaw raw (p.1, 1 * (p.2 - -bd.x_min)) * killingBasisMatrix 1 1)) e₀.right.tip = rLapse := by
        unfold lapse mkCanonicalWeyl rLapse
        dsimp only
        rw [symPart_zero_zero, killingBasisMatrix_zero_zero (Or.inl rfl),
          show (1 : ℝ) * (e₀.right.tip - -bd.x_min) = e₀.right.tip + bd.x_min by ring]
      have h2 : lapse (mkCanonicalWeyl fun p => symPart ((killingBasisMatrix 1 1)ᵀ *
          gramRaw raw (p.1, 1 * (p.2 - -bd.x_min)) * killingBasisMatrix 1 1)) (e₀.h - e₀.left.tip) = lLapse := by
        unfold lapse mkCanonicalWeyl lLapse
        dsimp only [e₀, unreflPattern]
        rw [symPart_zero_zero, killingBasisMatrix_zero_zero (Or.inl rfl),
          show (1 : ℝ) * (bd.x_max - bd.x_min - (unreflLeftChain bd).tip - -bd.x_min) =
            bd.x_max - (unreflLeftChain bd).tip by ring]
      rw [h1, h2]; exact hle
    · -- `corners_correspondence`
      intro d i hi
      obtain ⟨p₀, hp₀, horb⟩ := h_corners₀ d i hi
      exact ⟨p₀, hp₀, congrArg Prod.fst horb, by rw [congrArg Prod.snd horb]; ring⟩
    · -- `h_hor_Icc`
      intro x hx; exact ⟨by linarith [hx.1], by dsimp only [e₀, unreflPattern]; linarith [hx.2]⟩
    · -- `horizon_poles`
      let T : Plane → Plane := fun q => (q.1, 1 * q.2 + -bd.x_min)
      have hT_cont : Continuous T :=
        continuous_fst.prodMk ((continuous_const.mul continuous_snd).add continuous_const)
      have hT_min : T (0, bd.x_min) = (0, 0) := Prod.ext rfl (by dsimp only [T]; ring)
      have hT_max : T (0, bd.x_max) = (0, e₀.h) := Prod.ext rfl (by dsimp only [T, e₀, unreflPattern]; ring)
      rcases bd.poles_branch with ⟨hL0, hRL, hgl, hgr, _, _, _⟩ | ⟨hL0, hRL, hgl, hgr, _, _, _⟩
      · left
        refine ⟨fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩
        · have hc := hT_cont.continuousAt.tendsto.comp (hL0 q hq)
          rw [hT_min] at hc; exact hc
        · have hc := hT_cont.continuousAt.tendsto.comp (hRL q hq)
          rw [hT_max] at hc; exact hc
        · have h1 := (tendsto_sub_const_germ_left bd.x_min bd.x_min).comp hgl
          rw [sub_self] at h1
          exact h1.congr fun ρ => by dsimp only [Function.comp_def]; ring
        · have h1 := (tendsto_sub_const_germ_right bd.x_max bd.x_min).comp hgr
          exact h1.congr fun ρ => by dsimp only [Function.comp_def]; ring
      · right
        refine ⟨fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩
        · have hc := hT_cont.continuousAt.tendsto.comp (hL0 q hq)
          rw [hT_max] at hc; exact hc
        · have hc := hT_cont.continuousAt.tendsto.comp (hRL q hq)
          rw [hT_min] at hc; exact hc
        · have h1 := (tendsto_sub_const_germ_right bd.x_max bd.x_min).comp hgl
          exact h1.congr fun ρ => by dsimp only [Function.comp_def]; ring
        · have h1 := (tendsto_sub_const_germ_left bd.x_min bd.x_min).comp hgr
          rw [sub_self] at h1
          exact h1.congr fun ρ => by dsimp only [Function.comp_def]; ring
    · intro p hp
      obtain ⟨d, i, hi, heq⟩ := rawCorner_mem_unreflSites bd hp
      refine ⟨d, i, hi, Prod.ext (axisCorner_orbitMapRaw_fst raw hp) ?_⟩
      change (1 : ℝ) * (orbitMapRaw raw p).2 + -bd.x_min = d.height e₀.h i
      linarith
  · -- **Case 2 (Reflected)**: `τ = -1`, `x₀ = bd.x_max`, `basis = Bridges.angularSwapMat`, `e = reflPattern bd`
    set e₁ : Pattern := reflPattern bd
    let hH₁ :=
      hH₀.trans (torusGlued_reflect_canon ((unreflPattern bd).left.rod (unreflPattern bd).h)
        ((unreflPattern bd).right.rod (unreflPattern bd).h))
    have hH₁_equiv : ∀ (ψ₁ ψ₂ : ℝ) (q : S.H),
        S.horizonEmb (hH₁.symm
          (torusGluedAct (canonPrim (applyMat2Z Bridges.angularSwapMat
              ((unreflPattern bd).right.rod (unreflPattern bd).h)))
            (canonPrim (applyMat2Z Bridges.angularSwapMat
              ((unreflPattern bd).left.rod (unreflPattern bd).h))) ψ₁ ψ₂ (hH₁ q))) =
        S.axialFlow ψ₂ ψ₁ (S.horizonEmb q) := fun ψ₁ ψ₂ q => by
      simp only [hH₁, Homeomorph.trans_apply, Homeomorph.symm_trans_apply]
      rw [torusGlued_reflect_canon_symm_act]
      exact hH₀_equiv ψ₂ ψ₁ q
    refine ⟨buildGlobalWeylMapData raw bd (τ := -1) (x₀ := bd.x_max) (Or.inr rfl)
      Bridges.angularSwapMat (Or.inr rfl) e₁ rfl rfl (fun _ => rfl) ?_ ?_ hH₁ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
    · -- `generator_eq`
      exact killingBasisMatrix_swap_mulVec_gen S.Ω₂ S.Ω₁
    · -- `openRods`
      intro x hx
      have hx' : h - x ∉ e₀.endpoints := fun hmem => hx ((mem_reflPattern_endpoints_iff bd x).mpr hmem)
      have hraw := h_openRods₀ (h - x) hx'
      have hex_c : ∃ c : ℝ, c ≠ 0 ∧
          e₁.n x = c • ((killingBasisMatrix 1 Bridges.angularSwapMat)⁻¹ *ᵥ e₀.n (h - x)) := by
        rw [killingBasisMatrix_swap_inv]
        have he₁h : e₁.h = h := rfl
        have he₀h : e₀.h = h := rfl
        rcases lt_or_ge x 0 with hxlt | hxge
        · -- `x < 0` so `h < h - x`
          have h1 : ¬ (h - x < 0) := by linarith
          have h2 : h < h - x := by linarith
          have hn1 : e₁.n x = e₁.left.direction h (h - x) := by
            simp only [Pattern.n, he₁h, hxlt, ↓reduceIte]
          have hn0 : e₀.n (h - x) = e₀.right.direction h (h - x) := by
            simp only [Pattern.n, he₀h, h1, h2, ↓reduceIte]
          rw [hn1, hn0]
          change ∃ c : ℝ, c ≠ 0 ∧
            rotation (canonPrim (applyMat2Z Bridges.angularSwapMat
              (e₀.right.rod (e₀.right.previous h (h - x))))) =
            c • (killingBasisMatrix 1 Bridges.angularSwapMat *ᵥ
              rotation (e₀.right.rod (e₀.right.previous h (h - x))))
          obtain ⟨c, hc, hrot⟩ := rotation_canonPrim_eq_smul
            (applyMat2Z Bridges.angularSwapMat (e₀.right.rod (e₀.right.previous h (h - x))))
          refine ⟨c, by rcases hc with rfl | rfl <;> norm_num, ?_⟩
          rw [killingBasisMatrix_swap_mulVec_rotation, hrot]
        · rcases lt_or_ge h x with hxgt | hxle
          · -- `h < x` so `h - x < 0`
            have h0 : ¬ (x < 0) := not_lt.mpr hxge
            have h1 : h - x < 0 := by linarith
            have hn1 : e₁.n x = e₁.right.direction h x := by
              simp only [Pattern.n, he₁h, h0, hxgt, ↓reduceIte]
            have hn0 : e₀.n (h - x) = e₀.left.direction h x := by
              simp only [Pattern.n, he₀h, h1, ↓reduceIte, show h - (h - x) = x by ring]
            rw [hn1, hn0]
            change ∃ c : ℝ, c ≠ 0 ∧
              rotation (canonPrim (applyMat2Z Bridges.angularSwapMat
                (e₀.left.rod (e₀.left.previous h x)))) =
              c • (killingBasisMatrix 1 Bridges.angularSwapMat *ᵥ
                rotation (e₀.left.rod (e₀.left.previous h x)))
            obtain ⟨c, hc, hrot⟩ := rotation_canonPrim_eq_smul
              (applyMat2Z Bridges.angularSwapMat (e₀.left.rod (e₀.left.previous h x)))
            refine ⟨c, by rcases hc with rfl | rfl <;> norm_num, ?_⟩
            rw [killingBasisMatrix_swap_mulVec_rotation, hrot]
          · -- `0 ≤ x ≤ h`
            have h0 : ¬ (x < 0) := not_lt.mpr hxge
            have h0' : ¬ (h < x) := not_lt.mpr hxle
            have h1 : ¬ (h - x < 0) := by linarith
            have h2 : ¬ (h < h - x) := by linarith
            have hn1 : e₁.n x = e₁.generator := by
              simp only [Pattern.n, he₁h, h0, h0', ↓reduceIte]
            have hn0 : e₀.n (h - x) = e₀.generator := by
              simp only [Pattern.n, he₀h, h1, h2, ↓reduceIte]
            rw [hn1, hn0]
            refine ⟨1, one_ne_zero, ?_⟩
            rw [one_smul]
            exact (killingBasisMatrix_swap_mulVec_gen S.Ω₁ S.Ω₂).symm
      obtain ⟨c, hc_ne, hn_eq⟩ := hex_c
      have htr := rodFactorization_transform hraw (τ := -1) (x₀ := bd.x_max) (c := c)
        (K := killingBasisMatrix 1 Bridges.angularSwapMat) (Or.inr rfl) hc_ne
        (killingBasisMatrix_det_ne (Or.inr rfl))
      have hx_eq : (-1 : ℝ) * ((h - x) + bd.x_min) + bd.x_max = x := by dsimp only [h]; ring
      rw [hx_eq, ← hn_eq] at htr
      exact rodFactorization_symPart htr
    · -- `horizon_equivariant`
      intro ψ₁ ψ₂ q
      have h1 : ((Bridges.angularSwapMat 0 0 : ℤ) : ℝ) * ψ₁ +
          ((Bridges.angularSwapMat 0 1 : ℤ) : ℝ) * ψ₂ = ψ₂ := by
        simp [Bridges.angularSwapMat]
      have h2 : ((Bridges.angularSwapMat 1 0 : ℤ) : ℝ) * ψ₁ +
          ((Bridges.angularSwapMat 1 1 : ℤ) : ℝ) * ψ₂ = ψ₁ := by
        simp [Bridges.angularSwapMat]
      rw [h1, h2]
      exact hH₁_equiv ψ₁ ψ₂ q
    · -- `ends_start`
      intro d; cases d
      · exact h_start₀ .right
      · exact h_start₀ .left
    · -- `ends_last`
      intro d; cases d
      · exact h_last₀ .right
      · exact h_last₀ .left
    · -- `ends_bounds`
      intro d i hi; cases d
      · exact h_bounds₀ .right i hi
      · exact h_bounds₀ .left i hi
    · -- `ends_far`
      intro d; cases d
      · change canonPrim (applyMat2Z Bridges.angularSwapMat (e₀.right.rod e₀.right.tip)) = (0, 1)
        rw [show e₀.right.rod e₀.right.tip = (1, 0) from h_far₀ .right]; decide
      · change canonPrim (applyMat2Z Bridges.angularSwapMat (e₀.left.rod e₀.left.tip)) = (1, 0)
        rw [show e₀.left.rod e₀.left.tip = (0, 1) from h_far₀ .left]; decide
    · -- `ends_primitive`
      intro d i hi; cases d
      · exact canonPrim_spec (applyMat2Z_swap_prim (h_prim₀ .right i hi).1)
      · exact canonPrim_spec (applyMat2Z_swap_prim (h_prim₀ .left i hi).1)
    · -- `ends_basis`
      intro d i hi j hj hadj; cases d
      · change index (canonPrim (applyMat2Z Bridges.angularSwapMat (e₀.right.rod i)))
          (canonPrim (applyMat2Z Bridges.angularSwapMat (e₀.right.rod j))) = 1
        rw [index_canonPrim, index_swap]; exact h_basis₀ .right i hi j hj hadj
      · change index (canonPrim (applyMat2Z Bridges.angularSwapMat (e₀.left.rod i)))
          (canonPrim (applyMat2Z Bridges.angularSwapMat (e₀.left.rod j))) = 1
        rw [index_canonPrim, index_swap]; exact h_basis₀ .left i hi j hj hadj
    · -- `orientation`
      intro hlt
      have ⟨hR, hle⟩ := horient_refl hlt
      refine ⟨hR, ?_⟩
      have h1 : lapse (mkCanonicalWeyl fun p => symPart ((killingBasisMatrix 1 Bridges.angularSwapMat)ᵀ *
          gramRaw raw (p.1, -1 * (p.2 - bd.x_max)) * killingBasisMatrix 1 Bridges.angularSwapMat)) e₁.right.tip = lLapse := by
        unfold lapse mkCanonicalWeyl lLapse
        dsimp only [e₁, reflPattern, reflChain]
        rw [symPart_zero_zero, killingBasisMatrix_zero_zero (Or.inr rfl),
          show (-1 : ℝ) * (e₀.left.tip - bd.x_max) = bd.x_max - e₀.left.tip by ring]
      have h2 : lapse (mkCanonicalWeyl fun p => symPart ((killingBasisMatrix 1 Bridges.angularSwapMat)ᵀ *
          gramRaw raw (p.1, -1 * (p.2 - bd.x_max)) * killingBasisMatrix 1 Bridges.angularSwapMat)) (e₁.h - e₁.left.tip) = rLapse := by
        unfold lapse mkCanonicalWeyl rLapse
        dsimp only [e₁, reflPattern, reflChain]
        rw [symPart_zero_zero, killingBasisMatrix_zero_zero (Or.inr rfl),
          show (-1 : ℝ) * (bd.x_max - bd.x_min - e₀.right.tip - bd.x_max) =
            e₀.right.tip + bd.x_min by ring]
      rw [h1, h2]; exact hle
    · -- `corners_correspondence`
      intro d i hi; cases d
      · obtain ⟨p₀, hp₀, horb⟩ := h_corners₀ .right i hi
        exact ⟨p₀, hp₀, congrArg Prod.fst horb, by
          rw [congrArg Prod.snd horb]
          change (-1 : ℝ) * (i + bd.x_min) + bd.x_max = h - i
          dsimp only [h]; ring⟩
      · obtain ⟨p₀, hp₀, horb⟩ := h_corners₀ .left i hi
        exact ⟨p₀, hp₀, congrArg Prod.fst horb, by
          rw [congrArg Prod.snd horb]
          change (-1 : ℝ) * ((h - i) + bd.x_min) + bd.x_max = i
          dsimp only [h]; ring⟩
    · -- `h_hor_Icc`
      intro x hx; exact ⟨by linarith [hx.2], by dsimp only [e₁, reflPattern]; linarith [hx.1]⟩
    · -- `horizon_poles`
      let T : Plane → Plane := fun q => (q.1, -1 * q.2 + bd.x_max)
      have hT_cont : Continuous T :=
        continuous_fst.prodMk ((continuous_const.mul continuous_snd).add continuous_const)
      have hT_min : T (0, bd.x_min) = (0, e₁.h) := Prod.ext rfl (by dsimp only [T, e₁, reflPattern]; ring)
      have hT_max : T (0, bd.x_max) = (0, 0) := Prod.ext rfl (by dsimp only [T]; ring)
      rcases bd.poles_branch with ⟨hL0, hRL, hgl, hgr, _, _, _⟩ | ⟨hL0, hRL, hgl, hgr, _, _, _⟩
      · right
        refine ⟨fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩
        · have hc := hT_cont.continuousAt.tendsto.comp (hL0 q hq)
          rw [hT_min] at hc; exact hc
        · have hc := hT_cont.continuousAt.tendsto.comp (hRL q hq)
          rw [hT_max] at hc; exact hc
        · have h1 := (tendsto_sub_germ_left bd.x_min bd.x_max).comp hgl
          exact h1.congr fun ρ => by dsimp only [Function.comp_def]; ring
        · have h1 := (tendsto_sub_germ_right bd.x_max bd.x_max).comp hgr
          rw [sub_self] at h1
          exact h1.congr fun ρ => by dsimp only [Function.comp_def]; ring
      · left
        refine ⟨fun q hq => ?_, fun q hq => ?_, ?_, ?_⟩
        · have hc := hT_cont.continuousAt.tendsto.comp (hL0 q hq)
          rw [hT_max] at hc; exact hc
        · have hc := hT_cont.continuousAt.tendsto.comp (hRL q hq)
          rw [hT_min] at hc; exact hc
        · have h1 := (tendsto_sub_germ_right bd.x_max bd.x_max).comp hgl
          rw [sub_self] at h1
          exact h1.congr fun ρ => by dsimp only [Function.comp_def]; ring
        · have h1 := (tendsto_sub_germ_left bd.x_min bd.x_max).comp hgr
          exact h1.congr fun ρ => by dsimp only [Function.comp_def]; ring
    · intro p hp
      obtain ⟨d, i, hi, heq⟩ := rawCorner_mem_unreflSites bd hp
      cases d with
      | left =>
        refine ⟨.right, i, hi, Prod.ext (axisCorner_orbitMapRaw_fst raw hp) ?_⟩
        change (-1 : ℝ) * (orbitMapRaw raw p).2 + bd.x_max = i
        change (orbitMapRaw raw p).2 - bd.x_min = h - i at heq
        dsimp only [h] at heq
        linarith
      | right =>
        refine ⟨.left, i, hi, Prod.ext (axisCorner_orbitMapRaw_fst raw hp) ?_⟩
        change (-1 : ℝ) * (orbitMapRaw raw p).2 + bd.x_max = h - i
        change (orbitMapRaw raw p).2 - bd.x_min = i at heq
        dsimp only [h]
        linarith

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction
