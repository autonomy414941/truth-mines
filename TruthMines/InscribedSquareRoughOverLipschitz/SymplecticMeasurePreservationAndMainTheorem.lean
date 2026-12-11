import TruthMines.InscribedSquareRoughOverLipschitz.RectangleHomeomorphismAndEpigraph
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Measure-Preserving Corner Transport and the Rough-Over-Lipschitz Peg Theorem

This module proves that the bi-Lipschitz corner-transport homeomorphism
`𝒯 = cornerTransportHomeomorph κ L fExt hκ hf hKL` preserves two-dimensional Lebesgue measure on
`ℝ × ℝ`, and combines exact area preservation with an ambient planar connectedness dichotomy to
prove the Semigraphical (Rough-Over-Lipschitz) Rectangular and Square Peg Theorems:

1. **Rademacher–Jacobian Area Preservation**: By Rademacher's theorem, `fExt` is differentiable
   outside a one-dimensional Lebesgue null set. At every pair `(t, u)` where `fExt` has derivatives
   `p, q`, both `sourceCornerMap κ fExt` and `targetCornerMap κ fExt` are Fréchet differentiable
   with **identical** Jacobian determinant `κ * (1 + κ * (p - q) + p * q)`. Because both maps and
   their inverses are globally Lipschitz, they send planar null sets to planar null sets, and
   Mathlib's change-of-variables formula (`lintegral_abs_det_fderiv_eq_addHaar_image`) yields
   `volume (𝒯 '' E) = volume E` for every measurable set `E ⊆ ℝ × ℝ`.
2. **Ambient Connectedness + Finite-Volume Dichotomy**: On the bounded connected open subgraph
   region `Ω° = {p | fExt p.1 < p.2 ∧ p.2 < gExt p.1}`, nonvanishing of the vertical discrepancy
   `Φ s = gExt (𝒯 (s, gExt s)).1 - (𝒯 (s, gExt s)).2` on `(a, b)` forces either `𝒯 '' Ω° ⊆ Ω°`
   missing a nonempty open subset of `Ω°`, or `Ω° ⊆ 𝒯 '' Ω°` with a nonempty open excess in
   `{p | gExt p.1 < p.2}`, contradicting `volume (𝒯 '' Ω°) = volume Ω° < ∞`.
3. **Opposite-Arc Placement under One-Sided Lipschitz Slope Bounds**: While ordinary existence of
   inscribed rectangles of every aspect ratio `κ > 0` on any continuous two-graph Jordan curve
   already follows from Asano–Ike Theorem 1.6(ii) and Corollary 1.8 (`arXiv:2609.11598v3`, since
   each graph arc has monotone horizontal coordinate and continuous vertical coordinate) without
   specifying vertex locations, the one-sided lower-branch slope bound `L < √(1 + κ²) - κ`
   (`L < √2 - 1` for squares) with arbitrary `C⁰` upper branch `g > f` guarantees separated
   opposite-side open-arc placement: `pBase, pRight ∈ OpenGraphArc a b f` and
   `pTop, pLeft ∈ OpenGraphArc a b g` (specializing at `f = 0` to chord-versus-open-arc placement
   for all `κ > 0` on chord-closed continuous curves).
-/

noncomputable section

open scoped NNReal ENNReal Topology Pointwise

namespace TruthMines.InscribedSquareRoughOverLipschitz

/-! ## Explicit Two-by-Two Planar Linear Maps and Equal Jacobian Determinants -/

/-- Continuous linear functional `(dx, dy) ↦ α * dx + β * dy` on `ℝ × ℝ`. -/
def planarLinearRow (α β : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Continuous linear endomorphism `(dx, dy) ↦ (α * dx + β * dy, γ * dx + δ * dy)` on `ℝ × ℝ`. -/
def planarLinearMap (α β γ δ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (planarLinearRow α β).prod (planarLinearRow γ δ)

@[simp]
theorem planarLinearRow_apply (α β : ℝ) (v : ℝ × ℝ) :
    planarLinearRow α β v = α * v.1 + β * v.2 := by
  simp [planarLinearRow]

@[simp]
theorem planarLinearMap_apply (α β γ δ : ℝ) (v : ℝ × ℝ) :
    planarLinearMap α β γ δ v = (α * v.1 + β * v.2, γ * v.1 + δ * v.2) := by
  ext <;> simp [planarLinearMap]

/-- Linear equivalence `(ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)` identifying `(x, y)` with `![x, y]`. -/
def planarStdEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun v := (v 0, v 1)
  map_add' p q := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  map_smul' c p := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  left_inv p := by
    ext <;> simp
  right_inv v := by
    ext i
    rcases i with ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · omega

/-- Standard ordered basis `((1, 0), (0, 1))` of `ℝ × ℝ`. -/
def planarStdBasis : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  Module.Basis.ofEquivFun planarStdEquiv

theorem planarStdBasis_zero : planarStdBasis 0 = (1, 0) := by
  rw [planarStdBasis, Module.Basis.coe_ofEquivFun]
  ext <;> simp [planarStdEquiv]

theorem planarStdBasis_one : planarStdBasis 1 = (0, 1) := by
  rw [planarStdBasis, Module.Basis.coe_ofEquivFun]
  ext <;> simp [planarStdEquiv]

theorem det_planarLinearMap (α β γ δ : ℝ) :
    (planarLinearMap α β γ δ).det = α * δ - β * γ := by
  change LinearMap.det (planarLinearMap α β γ δ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = α * δ - β * γ
  rw [← LinearMap.det_toMatrix planarStdBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, planarStdBasis_zero, planarStdBasis_one]
  simp [planarStdBasis, Module.Basis.ofEquivFun_repr_apply, planarStdEquiv]

theorem det_zero_planar : ((0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))).det = 0 := by
  have hzero : (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = planarLinearMap 0 0 0 0 := by
    ext <;> simp
  rw [hzero, det_planarLinearMap]
  ring

/-- Fréchet derivative of `sourceCornerMap κ fExt` at `(t, u)` when `fExt' t = p` and `fExt' u = q`. -/
def sourceCornerJac (κ p q : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  planarLinearMap (1 + κ * p) (-κ * q) (p - κ) κ

/-- Fréchet derivative of `targetCornerMap κ fExt` at `(t, u)` when `fExt' t = p` and `fExt' u = q`. -/
def targetCornerJac (κ p q : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  planarLinearMap (κ * p) (1 - κ * q) (-κ) (q + κ)

theorem det_sourceCornerJac (κ p q : ℝ) :
    (sourceCornerJac κ p q).det = κ * (1 + κ * (p - q) + p * q) := by
  dsimp [sourceCornerJac]
  rw [det_planarLinearMap]
  ring

theorem det_targetCornerJac (κ p q : ℝ) :
    (targetCornerJac κ p q).det = κ * (1 + κ * (p - q) + p * q) := by
  dsimp [targetCornerJac]
  rw [det_planarLinearMap]
  ring

/-- Symplectic Jacobian identity: at every pair `(t, u)` where `fExt` is differentiable,
`sourceCornerMap` and `targetCornerMap` have the exact same Jacobian determinant. -/
theorem det_sourceCornerJac_eq_det_targetCornerJac (κ p q : ℝ) :
    (sourceCornerJac κ p q).det = (targetCornerJac κ p q).det := by
  rw [det_sourceCornerJac, det_targetCornerJac]

theorem hasFDerivAt_comp_fst {fExt : ℝ → ℝ} {p : ℝ} {tu : ℝ × ℝ}
    (hp : HasDerivAt fExt p tu.1) :
    HasFDerivAt (fun z : ℝ × ℝ => fExt z.1) (p • ContinuousLinearMap.fst ℝ ℝ ℝ) tu := by
  have hcomp := hp.hasFDerivAt.comp tu hasFDerivAt_fst
  refine hcomp.congr_fderiv ?_
  ext <;> simp [mul_comm]

theorem hasFDerivAt_comp_snd {fExt : ℝ → ℝ} {q : ℝ} {tu : ℝ × ℝ}
    (hq : HasDerivAt fExt q tu.2) :
    HasFDerivAt (fun z : ℝ × ℝ => fExt z.2) (q • ContinuousLinearMap.snd ℝ ℝ ℝ) tu := by
  have hcomp := hq.hasFDerivAt.comp tu hasFDerivAt_snd
  refine hcomp.congr_fderiv ?_
  ext <;> simp [mul_comm]

theorem hasFDerivAt_sourceCornerMap (κ : ℝ) {fExt : ℝ → ℝ} {p q : ℝ} {tu : ℝ × ℝ}
    (hp : HasDerivAt fExt p tu.1) (hq : HasDerivAt fExt q tu.2) :
    HasFDerivAt (sourceCornerMap κ fExt) (sourceCornerJac κ p q) tu := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) tu := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) tu := hasFDerivAt_snd
  have hft := hasFDerivAt_comp_fst hp
  have hfu := hasFDerivAt_comp_snd hq
  have h1 := hfst.sub ((hfu.sub hft).const_smul κ)
  have h2 := hft.add ((hsnd.sub hfst).const_smul κ)
  refine (h1.prodMk h2).congr_fderiv ?_
  ext <;> simp [sourceCornerJac]; ring

theorem hasFDerivAt_targetCornerMap (κ : ℝ) {fExt : ℝ → ℝ} {p q : ℝ} {tu : ℝ × ℝ}
    (hp : HasDerivAt fExt p tu.1) (hq : HasDerivAt fExt q tu.2) :
    HasFDerivAt (targetCornerMap κ fExt) (targetCornerJac κ p q) tu := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) tu := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) tu := hasFDerivAt_snd
  have hft := hasFDerivAt_comp_fst hp
  have hfu := hasFDerivAt_comp_snd hq
  have h1 := hsnd.sub ((hfu.sub hft).const_smul κ)
  have h2 := hfu.add ((hsnd.sub hfst).const_smul κ)
  refine (h1.prodMk h2).congr_fderiv ?_
  ext <;> simp [targetCornerJac]

/-! ## Rademacher–Jacobian Exact Planar Lebesgue Measure Preservation -/

instance instIsAddHaarMeasureVolumePlanar :
    (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  infer_instance

/-- Every globally Lipschitz endomorphism of `ℝ × ℝ` maps two-dimensional Lebesgue null sets to
two-dimensional Lebesgue null sets. -/
theorem volume_image_eq_zero_of_lipschitzWith {C : ℝ≥0} {φ : (ℝ × ℝ) → (ℝ × ℝ)}
    (hφ : LipschitzWith C φ) {N : Set (ℝ × ℝ)} (hN : MeasureTheory.volume N = 0) :
    MeasureTheory.volume (φ '' N) = 0 := by
  have hm : ENNReal.ofReal |((0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))).det| < (1 : ℝ≥0) := by
    rw [det_zero_planar]
    simp
  rcases ((MeasureTheory.addHaar_image_le_mul_of_det_lt MeasureTheory.volume
      (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) hm).and self_mem_nhdsWithin).exists with ⟨δ, hδ_bound, hδ_pos⟩
  have hδ_real_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ_pos
  have hC_nn : 0 ≤ (C : ℝ) := NNReal.coe_nonneg C
  have hdenom : 0 < (C : ℝ) + 1 := by linarith
  set r : ℝ := (δ : ℝ) / ((C : ℝ) + 1)
  have hr_pos : 0 < r := div_pos hδ_real_pos hdenom
  have hr_eq : r * ((C : ℝ) + 1) = (δ : ℝ) := div_mul_cancel₀ (δ : ℝ) (ne_of_gt hdenom)
  have hrC_le : r * (C : ℝ) ≤ (δ : ℝ) := by nlinarith
  have happrox : ApproximatesLinearOn (fun x => r • φ x) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) N δ := by
    intro x _ y _
    simp only [zero_apply, sub_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr_pos, ← dist_eq_norm]
    calc
      r * dist (φ x) (φ y) ≤ r * ((C : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hφ.dist_le_mul x y) (le_of_lt hr_pos)
      _ = (r * (C : ℝ)) * dist x y := by ring
      _ ≤ (δ : ℝ) * dist x y := mul_le_mul_of_nonneg_right hrC_le dist_nonneg
  have hg_zero : MeasureTheory.volume ((fun x => r • φ x) '' N) = 0 := by
    have hle := hδ_bound N (fun x => r • φ x) happrox
    rw [hN, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  have himg : (fun x => r • φ x) '' N = r • (φ '' N) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨φ x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg,
    MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume (le_of_lt hr_pos) (φ '' N)]
    at hg_zero
  have hpow_pos : 0 < r ^ Module.finrank ℝ (ℝ × ℝ) := pow_pos hr_pos _
  have hfac_ne : ENNReal.ofReal (r ^ Module.finrank ℝ (ℝ × ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpow_pos).ne'
  exact (mul_eq_zero.mp hg_zero).resolve_left hfac_ne

/-- **Exact Two-Dimensional Lebesgue Measure Preservation**: For every measurable planar set
`E ⊆ ℝ × ℝ`, the bi-Lipschitz corner-transport homeomorphism `𝒯 = cornerTransportHomeomorph`
satisfies `volume (𝒯 '' E) = volume E`. -/
theorem volume_cornerTransport_image_eq {κ : ℝ} {L : ℝ≥0} {fExt : ℝ → ℝ}
    (hκ : 0 < κ) (hf : LipschitzWith L fExt) (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    MeasureTheory.volume (cornerTransportHomeomorph κ L fExt hκ hf hKL '' E) =
      MeasureTheory.volume E := by
  set D : Set ℝ := {x : ℝ | DifferentiableAt ℝ fExt x}
  have hD_ae : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ∈ D :=
    hf.ae_differentiableAt
  have hDc_null : MeasureTheory.volume Dᶜ = 0 := MeasureTheory.ae_iff.mp hD_ae
  set N₀ : Set ℝ := MeasureTheory.toMeasurable MeasureTheory.volume Dᶜ
  have hN₀_meas : MeasurableSet N₀ := MeasureTheory.measurableSet_toMeasurable _ _
  have hN₀_sub : Dᶜ ⊆ N₀ := MeasureTheory.subset_toMeasurable _ _
  have hN₀_null : MeasureTheory.volume N₀ = 0 := by
    dsimp [N₀]
    rw [MeasureTheory.measure_toMeasurable]
    exact hDc_null
  set G : Set (ℝ × ℝ) := N₀ᶜ ×ˢ N₀ᶜ
  have hG_meas : MeasurableSet G := hN₀_meas.compl.prod hN₀_meas.compl
  have hG_diff : ∀ tu ∈ G, DifferentiableAt ℝ fExt tu.1 ∧ DifferentiableAt ℝ fExt tu.2 := by
    intro tu htu
    have h1 : tu.1 ∉ Dᶜ := fun hc => htu.1 (hN₀_sub hc)
    have h2 : tu.2 ∉ Dᶜ := fun hc => htu.2 (hN₀_sub hc)
    exact ⟨not_not.mp h1, not_not.mp h2⟩
  have hGc_sub : Gᶜ ⊆ (N₀ ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ N₀) := by
    intro p hp
    dsimp [G] at hp
    by_cases hp1 : p.1 ∈ N₀
    · exact Or.inl ⟨hp1, trivial⟩
    · refine Or.inr ⟨trivial, ?_⟩
      by_contra hp2
      exact hp ⟨hp1, hp2⟩
  have hGc_null : MeasureTheory.volume Gᶜ = 0 := by
    have hleft : MeasureTheory.volume (N₀ ×ˢ (Set.univ : Set ℝ)) = 0 := by
      rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.prod_prod,
        hN₀_null, zero_mul]
    have hright : MeasureTheory.volume ((Set.univ : Set ℝ) ×ˢ N₀) = 0 := by
      rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.prod_prod,
        hN₀_null, mul_zero]
    have hunion :
        MeasureTheory.volume ((N₀ ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ N₀)) = 0 := by
      rw [← nonpos_iff_eq_zero]
      calc
        MeasureTheory.volume ((N₀ ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ N₀))
            ≤ MeasureTheory.volume (N₀ ×ˢ (Set.univ : Set ℝ)) +
                MeasureTheory.volume ((Set.univ : Set ℝ) ×ˢ N₀) :=
          MeasureTheory.measure_union_le _ _
        _ = 0 := by rw [hleft, hright, add_zero]
    exact MeasureTheory.measure_mono_null hGc_sub hunion
  set srcH := sourceCornerHomeomorph κ L fExt hκ hf hKL
  set tgtH := targetCornerHomeomorph κ L fExt hκ hf hKL
  set W : Set (ℝ × ℝ) := srcH.symm '' E
  have hW_meas : MeasurableSet W := srcH.symm.measurableEmbedding.measurableSet_image.mpr hE
  have hWG_meas : MeasurableSet (W ∩ G) := hW_meas.inter hG_meas
  have hWdiff_null : MeasureTheory.volume (W \ G) = 0 := by
    refine MeasureTheory.measure_mono_null ?_ hGc_null
    intro p hp
    exact hp.2
  have hsrc_diff_null : MeasureTheory.volume (sourceCornerMap κ fExt '' (W \ G)) = 0 :=
    volume_image_eq_zero_of_lipschitzWith (lipschitzWith_sourceCornerMap hκ hf) hWdiff_null
  have htgt_diff_null : MeasureTheory.volume (targetCornerMap κ fExt '' (W \ G)) = 0 :=
    volume_image_eq_zero_of_lipschitzWith (lipschitzWith_targetCornerMap hκ hf) hWdiff_null
  have hW_split : W = (W ∩ G) ∪ (W \ G) := (Set.inter_union_sdiff W G).symm
  have hsrc_vol_eq :
      MeasureTheory.volume (sourceCornerMap κ fExt '' W) =
        MeasureTheory.volume (sourceCornerMap κ fExt '' (W ∩ G)) := by
    conv_lhs => rw [hW_split, Set.image_union]
    exact le_antisymm
      (le_trans (MeasureTheory.measure_union_le _ _) (by rw [hsrc_diff_null, add_zero]))
      (MeasureTheory.measure_mono Set.subset_union_left)
  have htgt_vol_eq :
      MeasureTheory.volume (targetCornerMap κ fExt '' W) =
        MeasureTheory.volume (targetCornerMap κ fExt '' (W ∩ G)) := by
    conv_lhs => rw [hW_split, Set.image_union]
    exact le_antisymm
      (le_trans (MeasureTheory.measure_union_le _ _) (by rw [htgt_diff_null, add_zero]))
      (MeasureTheory.measure_mono Set.subset_union_left)
  have hsrc_fderiv : ∀ tu ∈ W ∩ G,
      HasFDerivWithinAt (sourceCornerMap κ fExt)
        (sourceCornerJac κ (deriv fExt tu.1) (deriv fExt tu.2)) (W ∩ G) tu := by
    intro tu htu
    rcases hG_diff tu htu.2 with ⟨hd1, hd2⟩
    exact (hasFDerivAt_sourceCornerMap κ hd1.hasDerivAt hd2.hasDerivAt).hasFDerivWithinAt
  have htgt_fderiv : ∀ tu ∈ W ∩ G,
      HasFDerivWithinAt (targetCornerMap κ fExt)
        (targetCornerJac κ (deriv fExt tu.1) (deriv fExt tu.2)) (W ∩ G) tu := by
    intro tu htu
    rcases hG_diff tu htu.2 with ⟨hd1, hd2⟩
    exact (hasFDerivAt_targetCornerMap κ hd1.hasDerivAt hd2.hasDerivAt).hasFDerivWithinAt
  have hsrc_jac :=
    MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image MeasureTheory.volume
      hWG_meas hsrc_fderiv srcH.injective.injOn
  have htgt_jac :=
    MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image MeasureTheory.volume
      hWG_meas htgt_fderiv tgtH.injective.injOn
  have hWG_eq :
      MeasureTheory.volume (sourceCornerMap κ fExt '' (W ∩ G)) =
        MeasureTheory.volume (targetCornerMap κ fExt '' (W ∩ G)) := by
    rw [← hsrc_jac, ← htgt_jac]
    congr 1
    ext tu
    rw [det_sourceCornerJac_eq_det_targetCornerJac]
  have hsrc_W : sourceCornerMap κ fExt '' W = E := by
    dsimp [W]
    rw [← Set.image_comp]
    have hcomp : (sourceCornerMap κ fExt) ∘ srcH.symm = id :=
      funext (fun p => srcH.apply_symm_apply p)
    rw [hcomp, Set.image_id]
  have htgt_W :
      targetCornerMap κ fExt '' W = cornerTransportHomeomorph κ L fExt hκ hf hKL '' E := by
    dsimp [W]
    rw [← Set.image_comp]
    rfl
  rw [← htgt_W, htgt_vol_eq, ← hWG_eq, ← hsrc_vol_eq, hsrc_W]

/-! ## Ambient Planar Connectedness and Finite-Volume Dichotomy -/

/-- Bounded open planar region strictly between the extended lower graph `fExt` and upper graph `gExt`. -/
def openSubgraphRegion (fExt gExt : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | fExt p.1 < p.2 ∧ p.2 < gExt p.1}

/-- Compact planar box enclosing `openSubgraphRegion fExt gExt` over `[a, b]`. -/
def closedSubgraphBox (a b : ℝ) (fExt gExt : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ fExt p.1 ≤ p.2 ∧ p.2 ≤ gExt p.1}

/-- Unbounded open planar region strictly above the extended upper graph `gExt`. -/
def strictSupergraphRegion (gExt : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | gExt p.1 < p.2}

theorem isOpen_openSubgraphRegion {fExt gExt : ℝ → ℝ}
    (hf : Continuous fExt) (hg : Continuous gExt) :
    IsOpen (openSubgraphRegion fExt gExt) :=
  (isOpen_lt (hf.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd (hg.comp continuous_fst))

theorem isOpen_strictSupergraphRegion {gExt : ℝ → ℝ} (hg : Continuous gExt) :
    IsOpen (strictSupergraphRegion gExt) :=
  isOpen_lt (hg.comp continuous_fst) continuous_snd

theorem isClosed_closedSubgraphBox (a b : ℝ) {fExt gExt : ℝ → ℝ}
    (hf : Continuous fExt) (hg : Continuous gExt) :
    IsClosed (closedSubgraphBox a b fExt gExt) :=
  (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le (hf.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hg.comp continuous_fst)))

theorem openSubgraphRegion_fst_mem_Ioo {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hfa : f a = 0) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 0)
    {p : ℝ × ℝ} (hp : p ∈ openSubgraphRegion (zeroExtend a b f) (zeroExtend a b g)) :
    p.1 ∈ Set.Ioo a b := by
  have hlt : zeroExtend a b f p.1 < zeroExtend a b g p.1 := lt_trans hp.1 hp.2
  constructor
  · by_contra hnot
    have hle : p.1 ≤ a := le_of_not_gt hnot
    rw [zeroExtend_of_le_left (le_of_lt hab) hfa hle,
      zeroExtend_of_le_left (le_of_lt hab) hga hle] at hlt
    exact lt_irrefl 0 hlt
  · by_contra hnot
    have hge : b ≤ p.1 := le_of_not_gt hnot
    rw [zeroExtend_of_right_le (le_of_lt hab) hfb hge,
      zeroExtend_of_right_le (le_of_lt hab) hgb hge] at hlt
    exact lt_irrefl 0 hlt

theorem openSubgraphRegion_subset_closedSubgraphBox {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hfa : f a = 0) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 0) :
    openSubgraphRegion (zeroExtend a b f) (zeroExtend a b g) ⊆
      closedSubgraphBox a b (zeroExtend a b f) (zeroExtend a b g) := by
  intro p hp
  have hioo := openSubgraphRegion_fst_mem_Ioo hab hfa hfb hga hgb hp
  exact ⟨Set.Ioo_subset_Icc_self hioo, le_of_lt hp.1, le_of_lt hp.2⟩

theorem isCompact_closedSubgraphBox_and_volume_lt_top (a b : ℝ) {fExt gExt : ℝ → ℝ}
    (hf_cont : Continuous fExt) (hg_cont : Continuous gExt)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ fExt x) :
    IsCompact (closedSubgraphBox a b fExt gExt) ∧
      MeasureTheory.volume (closedSubgraphBox a b fExt gExt) < ⊤ := by
  rcases (isCompact_Icc.image hg_cont).bddAbove with ⟨M, hM⟩
  set Mhi : ℝ := max 0 M
  have hsub : closedSubgraphBox a b fExt gExt ⊆ Set.Icc a b ×ˢ Set.Icc 0 Mhi := by
    intro p hp
    refine ⟨hp.1, ?_, ?_⟩
    · exact (hf_nonneg p.1).trans hp.2.1
    · have hgM : gExt p.1 ≤ M := hM ⟨p.1, hp.1, rfl⟩
      exact hp.2.2.trans (hgM.trans (le_max_right 0 M))
  have hbox_compact : IsCompact (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) Mhi) :=
    isCompact_Icc.prod isCompact_Icc
  have hcomp : IsCompact (closedSubgraphBox a b fExt gExt) :=
    hbox_compact.of_isClosed_subset (isClosed_closedSubgraphBox a b hf_cont hg_cont) hsub
  have hvol : MeasureTheory.volume (closedSubgraphBox a b fExt gExt) < ⊤ := by
    refine lt_of_le_of_lt (MeasureTheory.measure_mono hsub) ?_
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ, MeasureTheory.Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, lt_top_iff_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  exact ⟨hcomp, hvol⟩

theorem isPreconnected_openSubgraphRegion {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hfa : f a = 0) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 0)
    (hf_cont : Continuous (zeroExtend a b f)) (hg_cont : Continuous (zeroExtend a b g))
    (hfg : ∀ x ∈ Set.Ioo a b, f x < g x) :
    IsPreconnected (openSubgraphRegion (zeroExtend a b f) (zeroExtend a b g)) := by
  set fExt := zeroExtend a b f
  set gExt := zeroExtend a b g
  set Q : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo (0 : ℝ) 1
  have hQ_pre : IsPreconnected Q := ((convex_Ioo a b).prod (convex_Ioo (0 : ℝ) 1)).isPreconnected
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, (1 - q.2) * fExt q.1 + q.2 * gExt q.1)
  have hψ_cont : Continuous ψ :=
    continuous_fst.prodMk
      (((continuous_const.sub continuous_snd).mul (hf_cont.comp continuous_fst)).add
        (continuous_snd.mul (hg_cont.comp continuous_fst)))
  have himg : ψ '' Q = openSubgraphRegion fExt gExt := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have hfg_q : fExt q.1 < gExt q.1 := by
        have hq_icc : q.1 ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hq1
        simpa only [fExt, gExt, zeroExtend_eq_self f hq_icc, zeroExtend_eq_self g hq_icc] using
          hfg q.1 hq1
      dsimp [ψ, openSubgraphRegion]
      constructor <;> nlinarith [hq2.1, hq2.2]
    · intro hp
      have hp1 : p.1 ∈ Set.Ioo a b := openSubgraphRegion_fst_mem_Ioo hab hfa hfb hga hgb hp
      have hdiff_pos : 0 < gExt p.1 - fExt p.1 := by linarith [hp.1, hp.2]
      have hdiff_ne : gExt p.1 - fExt p.1 ≠ 0 := ne_of_gt hdiff_pos
      set θ : ℝ := (p.2 - fExt p.1) / (gExt p.1 - fExt p.1)
      have hθ0 : 0 < θ := div_pos (by linarith [hp.1]) hdiff_pos
      have hθ1 : θ < 1 := by
        have hnum : p.2 - fExt p.1 < gExt p.1 - fExt p.1 := by linarith [hp.2]
        have hmul : θ * (gExt p.1 - fExt p.1) = p.2 - fExt p.1 :=
          div_mul_cancel₀ (p.2 - fExt p.1) hdiff_ne
        nlinarith
      refine ⟨(p.1, θ), ⟨hp1, ⟨hθ0, hθ1⟩⟩, ?_⟩
      ext
      · rfl
      · dsimp [ψ, θ]
        field_simp [hdiff_ne]
        ring
  rw [← himg]
  exact hQ_pre.image ψ hψ_cont.continuousOn

theorem isPreconnected_strictSupergraphRegion {gExt : ℝ → ℝ} (hg_cont : Continuous gExt) :
    IsPreconnected (strictSupergraphRegion gExt) := by
  set P : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)
  have hP_pre : IsPreconnected P := (convex_univ.prod (convex_Ioi (0 : ℝ))).isPreconnected
  let ξ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, gExt q.1 + q.2)
  have hξ_cont : Continuous ξ :=
    continuous_fst.prodMk ((hg_cont.comp continuous_fst).add continuous_snd)
  have himg : ξ '' P = strictSupergraphRegion gExt := by
    ext p
    constructor
    · rintro ⟨q, ⟨_, hq2⟩, rfl⟩
      dsimp [ξ, strictSupergraphRegion]
      have hq2' : 0 < q.2 := hq2
      linarith
    · intro hp
      refine ⟨(p.1, p.2 - gExt p.1), ⟨trivial, ?_⟩, ?_⟩
      · change 0 < p.2 - gExt p.1
        have hp' : gExt p.1 < p.2 := hp
        linarith
      · ext
        · rfl
        · dsimp [ξ]
          ring
  rw [← himg]
  exact hP_pre.image ξ hξ_cont.continuousOn

/-- **Root-Existence Theorem via Measure Preservation and Planar Connectedness**: Under the
rough-over-Lipschitz hypotheses, there exists an interior abscissa `s ∈ (a, b)` at which the
transported upper-left corner `𝒯(s, g s)` lands directly on the extended upper graph `y = gExt x`. -/
theorem exists_transport_match_on_Ioo
    {a b κ : ℝ} {L : ℝ≥0} {f g : ℝ → ℝ}
    (hab : a < b) (hκ : 0 < κ)
    (hf_lip : LipschitzOnWith L f (Set.Icc a b))
    (hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1)
    (hfa : f a = 0) (hfb : f b = 0)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hga : g a = 0) (hgb : g b = 0)
    (hfg : ∀ x ∈ Set.Ioo a b, f x < g x) :
    ∃ s ∈ Set.Ioo a b,
      zeroExtend a b g
          (cornerTransportHomeomorph κ L (zeroExtend a b f) hκ
            (lipschitzWith_zeroExtend (le_of_lt hab) hf_lip) hKL (s, g s)).1 =
        (cornerTransportHomeomorph κ L (zeroExtend a b f) hκ
          (lipschitzWith_zeroExtend (le_of_lt hab) hf_lip) hKL (s, g s)).2 := by
  set fExt := zeroExtend a b f
  set gExt := zeroExtend a b g
  have hfExt_lip : LipschitzWith L fExt := lipschitzWith_zeroExtend (le_of_lt hab) hf_lip
  have hfExt_cont : Continuous fExt := hfExt_lip.continuous
  have hgExt_cont : Continuous gExt := continuous_zeroExtend (le_of_lt hab) hg_cont
  have hfExt_nonneg : ∀ x : ℝ, 0 ≤ fExt x := zeroExtend_nonneg (le_of_lt hab) hf_nonneg
  have hfle_icc : ∀ x ∈ Set.Icc a b, f x ≤ g x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hxa | hxa
    · rw [← hxa, hfa, hga]
    · rcases eq_or_lt_of_le hx.2 with hxb | hxb
      · rw [hxb, hfb, hgb]
      · exact le_of_lt (hfg x ⟨hxa, hxb⟩)
  have hfle : ∀ x : ℝ, fExt x ≤ gExt x := zeroExtend_le_zeroExtend (le_of_lt hab) hfle_icc
  set 𝒯 := cornerTransportHomeomorph κ L fExt hκ hfExt_lip hKL
  let Φ : ℝ → ℝ := fun s => gExt (𝒯 (s, gExt s)).1 - (𝒯 (s, gExt s)).2
  have hΦ_cont : Continuous Φ := by
    have hcurve : Continuous (fun s : ℝ => 𝒯 (s, gExt s)) :=
      𝒯.continuous.comp (continuous_id.prodMk hgExt_cont)
    exact (hgExt_cont.comp (continuous_fst.comp hcurve)).sub (continuous_snd.comp hcurve)
  by_contra hno_root
  have hno : ∀ s ∈ Set.Ioo a b, Φ s ≠ 0 := by
    intro s hs hzero
    apply hno_root
    refine ⟨s, hs, ?_⟩
    have hs_icc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
    have hgs : gExt s = g s := zeroExtend_eq_self g hs_icc
    have heq : gExt (𝒯 (s, gExt s)).1 = (𝒯 (s, gExt s)).2 := sub_eq_zero.mp hzero
    simpa only [hgs] using heq
  set sMid : ℝ := (a + b) / 2
  have hsMid : sMid ∈ Set.Ioo a b := ⟨by dsimp [sMid]; linarith, by dsimp [sMid]; linarith⟩
  have hfg_mid : fExt sMid < gExt sMid := by
    have hmid_icc : sMid ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hsMid
    simpa only [fExt, gExt, zeroExtend_eq_self f hmid_icc, zeroExtend_eq_self g hmid_icc] using
      hfg sMid hsMid
  have hsign : (∀ s ∈ Set.Ioo a b, 0 < Φ s) ∨ (∀ s ∈ Set.Ioo a b, Φ s < 0) := by
    have hioo_pre : IsPreconnected (Set.Ioo a b) := (convex_Ioo a b).isPreconnected
    set Upos : Set ℝ := Φ ⁻¹' Set.Ioi 0
    set Uneg : Set ℝ := Φ ⁻¹' Set.Iio 0
    have hUpos_open : IsOpen Upos := isOpen_Ioi.preimage hΦ_cont
    have hUneg_open : IsOpen Uneg := isOpen_Iio.preimage hΦ_cont
    have hcov : Set.Ioo a b ⊆ Upos ∪ Uneg := by
      intro s hs
      rcases lt_trichotomy (Φ s) 0 with hlt | heq | hgt
      · exact Or.inr hlt
      · exact False.elim (hno s hs heq)
      · exact Or.inl hgt
    rcases lt_trichotomy (Φ sMid) 0 with hmid_neg | hmid_zero | hmid_pos
    · refine Or.inr (fun s hs => ?_)
      by_contra hnot_neg
      have hs_pos : 0 < Φ s :=
        lt_of_le_of_ne (le_of_not_gt hnot_neg) (Ne.symm (hno s hs))
      rcases hioo_pre Upos Uneg hUpos_open hUneg_open hcov
          ⟨s, hs, hs_pos⟩ ⟨sMid, hsMid, hmid_neg⟩ with ⟨z, _, hz_pos, hz_neg⟩
      change 0 < Φ z at hz_pos
      change Φ z < 0 at hz_neg
      exact lt_asymm hz_pos hz_neg
    · exact False.elim (hno sMid hsMid hmid_zero)
    · refine Or.inl (fun s hs => ?_)
      by_contra hnot_pos
      have hs_neg : Φ s < 0 :=
        lt_of_le_of_ne (le_of_not_gt hnot_pos) (hno s hs)
      rcases hioo_pre Upos Uneg hUpos_open hUneg_open hcov
          ⟨sMid, hsMid, hmid_pos⟩ ⟨s, hs, hs_neg⟩ with ⟨z, _, hz_pos, hz_neg⟩
      change 0 < Φ z at hz_pos
      change Φ z < 0 at hz_neg
      exact lt_asymm hz_pos hz_neg
  set Ω : Set (ℝ × ℝ) := openSubgraphRegion fExt gExt
  set K : Set (ℝ × ℝ) := closedSubgraphBox a b fExt gExt
  set Uout : Set (ℝ × ℝ) := strictSupergraphRegion gExt
  set V : Set (ℝ × ℝ) := 𝒯 '' Ω
  have hΩ_open : IsOpen Ω := isOpen_openSubgraphRegion hfExt_cont hgExt_cont
  have hUout_open : IsOpen Uout := isOpen_strictSupergraphRegion hgExt_cont
  have hV_open : IsOpen V := 𝒯.isOpenMap Ω hΩ_open
  have hΩ_sub_K : Ω ⊆ K := openSubgraphRegion_subset_closedSubgraphBox hab hfa hfb hga hgb
  have hclΩ_sub_K : closure Ω ⊆ K :=
    (isClosed_closedSubgraphBox a b hfExt_cont hgExt_cont).closure_subset_iff.mpr hΩ_sub_K
  rcases isCompact_closedSubgraphBox_and_volume_lt_top a b hfExt_cont hgExt_cont hfExt_nonneg
    with ⟨hK_compact, hK_vol_fin⟩
  have hΩ_vol_fin : MeasureTheory.volume Ω < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono hΩ_sub_K) hK_vol_fin
  have hV_vol : MeasureTheory.volume V = MeasureTheory.volume Ω :=
    volume_cornerTransport_image_eq hκ hfExt_lip hKL hΩ_open.measurableSet
  have hclV_sub : closure V ⊆ 𝒯 '' closure Ω := by
    intro w hw
    refine ⟨𝒯.symm w, ?_, 𝒯.apply_symm_apply w⟩
    have hsymmV : 𝒯.symm '' V = Ω := by
      dsimp [V]
      rw [← Set.image_comp]
      have hcomp : 𝒯.symm ∘ 𝒯 = id := funext 𝒯.symm_apply_apply
      rw [hcomp, Set.image_id]
    rw [← hsymmV]
    exact image_closure_subset_closure_image 𝒯.symm.continuous ⟨w, hw, rfl⟩
  have himg_clΩ_sub : 𝒯 '' closure Ω ⊆ closure V :=
    image_closure_subset_closure_image 𝒯.continuous
  have hbdry_cases : ∀ w ∈ closure V \ V,
      (∃ x ∈ Set.Icc a b, w = (x, fExt x)) ∨ (∃ s ∈ Set.Ioo a b, w = 𝒯 (s, gExt s)) := by
    intro w ⟨hw_cl, hw_notV⟩
    rcases hclV_sub hw_cl with ⟨p, hp_cl, rfl⟩
    have hp_notΩ : p ∉ Ω := fun hpΩ => hw_notV ⟨p, hpΩ, rfl⟩
    have hpK : p ∈ K := hclΩ_sub_K hp_cl
    rcases eq_or_lt_of_le hpK.2.1 with heq_f | hlt_f
    · refine Or.inl ⟨p.1, hpK.1, ?_⟩
      have hp_eq : p = (p.1, fExt p.1) := by
        ext
        · rfl
        · exact heq_f.symm
      rw [hp_eq]
      exact cornerTransport_fixes_graph hκ hfExt_lip hKL p.1
    · rcases eq_or_lt_of_le hpK.2.2 with heq_g | hlt_g
      · have hp_eq : p = (p.1, gExt p.1) := by
          ext
          · rfl
          · exact heq_g
        rcases eq_or_lt_of_le hpK.1.1 with hpa | hpa
        · refine Or.inl ⟨a, ⟨le_refl a, le_of_lt hab⟩, ?_⟩
          have hga0 : gExt a = fExt a := by
            dsimp [fExt, gExt]
            rw [zeroExtend_of_le_left (le_of_lt hab) hga (le_refl a),
              zeroExtend_of_le_left (le_of_lt hab) hfa (le_refl a)]
          rw [hp_eq, ← hpa, hga0]
          exact cornerTransport_fixes_graph hκ hfExt_lip hKL a
        · rcases eq_or_lt_of_le hpK.1.2 with hpb | hpb
          · refine Or.inl ⟨b, ⟨le_of_lt hab, le_refl b⟩, ?_⟩
            have hgb0 : gExt b = fExt b := by
              dsimp [fExt, gExt]
              rw [zeroExtend_of_right_le (le_of_lt hab) hgb (le_refl b),
                zeroExtend_of_right_le (le_of_lt hab) hfb (le_refl b)]
            rw [hp_eq, hpb, hgb0]
            exact cornerTransport_fixes_graph hκ hfExt_lip hKL b
          · exact Or.inr ⟨p.1, ⟨hpa, hpb⟩, congrArg 𝒯 hp_eq⟩
      · exact False.elim (hp_notΩ ⟨hlt_f, hlt_g⟩)
  rcases hsign with hpos | hneg
  · -- Case A: `0 < Φ s` on `(a, b)`, forcing `V ⊆ Ω` while missing an open piece of `Ω`.
    have hUout_cov : Uout ⊆ V ∪ (closure V)ᶜ := by
      intro w hw
      by_cases hwV : w ∈ V
      · exact Or.inl hwV
      · refine Or.inr (fun hw_cl => ?_)
        have hw_out : gExt w.1 < w.2 := hw
        rcases hbdry_cases w ⟨hw_cl, hwV⟩ with ⟨x, _, rfl⟩ | ⟨s, hs, rfl⟩
        · linarith [hfle x]
        · have hΦs : 0 < gExt (𝒯 (s, gExt s)).1 - (𝒯 (s, gExt s)).2 := hpos s hs
          linarith
    have hUout_far : (Uout ∩ (closure V)ᶜ).Nonempty := by
      have hTK_compact : IsCompact (𝒯 '' K) := hK_compact.image 𝒯.continuous
      rcases hTK_compact.isBounded.subset_closedBall (0 : ℝ × ℝ) with ⟨R, hR⟩
      set yFar : ℝ := max (gExt 0 + 1) (max R 0 + 1)
      refine ⟨(0, yFar), ?_, ?_⟩
      · change gExt 0 < yFar
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · intro hw_cl
        have hw_TK : ((0 : ℝ), yFar) ∈ 𝒯 '' K := by
          rcases hclV_sub hw_cl with ⟨p, hp_cl, hp_eq⟩
          exact ⟨p, hclΩ_sub_K hp_cl, hp_eq⟩
        have hball : dist ((0 : ℝ), yFar) (0 : ℝ × ℝ) ≤ R := hR hw_TK
        have hy_pos : 0 < yFar :=
          lt_of_lt_of_le (by positivity) (le_max_right (gExt 0 + 1) (max R 0 + 1))
        have hdist : dist ((0 : ℝ), yFar) (0 : ℝ × ℝ) = yFar := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp
          rw [sub_zero, sub_zero, abs_zero, abs_of_pos hy_pos, max_eq_right (le_of_lt hy_pos)]
        have hy_gt : R < yFar :=
          lt_of_le_of_lt (le_max_left R 0)
            (lt_of_lt_of_le (by linarith) (le_max_right (gExt 0 + 1) (max R 0 + 1)))
        linarith
    have hUout_disj : ∀ w ∈ V, w ∉ Uout := by
      intro w hwV hwU
      have hpre := isPreconnected_strictSupergraphRegion hgExt_cont
      rcases hpre V (closure V)ᶜ hV_open isClosed_closure.isOpen_compl hUout_cov
          ⟨w, hwU, hwV⟩ hUout_far with ⟨z, _, hzV, hz_not_cl⟩
      exact hz_not_cl (subset_closure hzV)
    have hV_sub_Ω : V ⊆ Ω := by
      rintro w ⟨p, hpΩ, rfl⟩
      have hfw : fExt (𝒯 p).1 < (𝒯 p).2 :=
        (cornerTransport_above_graph_iff hκ hfExt_lip hKL p).mpr hpΩ.1
      refine ⟨hfw, ?_⟩
      have hnot_out : 𝒯 p ∉ Uout := hUout_disj (𝒯 p) ⟨p, hpΩ, rfl⟩
      have hle_g : (𝒯 p).2 ≤ gExt (𝒯 p).1 := le_of_not_gt hnot_out
      refine lt_of_le_of_ne hle_g (fun heq => ?_)
      rcases Metric.isOpen_iff.mp hV_open (𝒯 p) ⟨p, hpΩ, rfl⟩ with ⟨ε, hε_pos, hball⟩
      set wUp : ℝ × ℝ := ((𝒯 p).1, (𝒯 p).2 + ε / 2)
      have hwUp_ball : wUp ∈ Metric.ball (𝒯 p) ε := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp [wUp]
        rw [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos (half_pos hε_pos),
          max_eq_right (le_of_lt (half_pos hε_pos))]
        linarith
      have hwUp_out : wUp ∈ Uout := by
        change gExt (𝒯 p).1 < (𝒯 p).2 + ε / 2
        linarith
      exact hUout_disj wUp (hball hwUp_ball) hwUp_out
    have hmid_not_clV : (sMid, gExt sMid) ∉ closure V := by
      intro hcl
      by_cases hmemV : (sMid, gExt sMid) ∈ V
      · have hmemΩ : (sMid, gExt sMid) ∈ Ω := hV_sub_Ω hmemV
        exact lt_irrefl (gExt sMid) hmemΩ.2
      · rcases hbdry_cases (sMid, gExt sMid) ⟨hcl, hmemV⟩ with ⟨x, _, hx_eq⟩ | ⟨s, hs, hs_eq⟩
        · have hx1 : sMid = x := congrArg Prod.fst hx_eq
          have hx2 : gExt sMid = fExt x := congrArg Prod.snd hx_eq
          rw [← hx1] at hx2
          linarith [hfg_mid]
        · have hΦs : 0 < gExt (𝒯 (s, gExt s)).1 - (𝒯 (s, gExt s)).2 := hpos s hs
          rw [← hs_eq] at hΦs
          dsimp at hΦs
          linarith
    rcases Metric.isOpen_iff.mp isClosed_closure.isOpen_compl (sMid, gExt sMid) hmid_not_clV
      with ⟨δ, hδ_pos, hδ_ball⟩
    set ε : ℝ := min (δ / 2) ((gExt sMid - fExt sMid) / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (by linarith [hfg_mid]))
    set pGap : ℝ × ℝ := (sMid, gExt sMid - ε)
    have hpGap_Ω : pGap ∈ Ω := by
      have hε_le : ε ≤ (gExt sMid - fExt sMid) / 2 := min_le_right _ _
      refine ⟨?_, ?_⟩ <;> dsimp [pGap] <;> linarith [hfg_mid]
    have hpGap_not_clV : pGap ∉ closure V := by
      apply hδ_ball
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp [pGap]
      have hε_le : ε ≤ δ / 2 := min_le_left _ _
      rw [sub_self, abs_zero]
      have hsub : |gExt sMid - ε - gExt sMid| = ε := by
        have : gExt sMid - ε - gExt sMid = -ε := by ring
        rw [this, abs_neg, abs_of_pos hε_pos]
      rw [hsub, max_eq_right (le_of_lt hε_pos)]
      linarith
    set Wgap : Set (ℝ × ℝ) := Ω \ closure V
    have hWgap_open : IsOpen Wgap := hΩ_open.sdiff isClosed_closure
    have hWgap_ne : Wgap.Nonempty := ⟨pGap, hpGap_Ω, hpGap_not_clV⟩
    have hWgap_pos : 0 < MeasureTheory.volume Wgap :=
      hWgap_open.measure_pos MeasureTheory.volume hWgap_ne
    have hdisj : Disjoint V Wgap :=
      Set.disjoint_left.mpr (fun _ hzV hzW => hzW.2 (subset_closure hzV))
    have hunion_sub : V ∪ Wgap ⊆ Ω :=
      Set.union_subset hV_sub_Ω Set.sdiff_subset
    have hvol_le :
        MeasureTheory.volume Ω + MeasureTheory.volume Wgap ≤ MeasureTheory.volume Ω := by
      calc
        MeasureTheory.volume Ω + MeasureTheory.volume Wgap
            = MeasureTheory.volume V + MeasureTheory.volume Wgap := by rw [hV_vol]
        _ = MeasureTheory.volume (V ∪ Wgap) :=
          (MeasureTheory.measure_union hdisj hWgap_open.measurableSet).symm
        _ ≤ MeasureTheory.volume Ω := MeasureTheory.measure_mono hunion_sub
    have hvol_lt :
        MeasureTheory.volume Ω < MeasureTheory.volume Ω + MeasureTheory.volume Wgap :=
      ENNReal.lt_add_right hΩ_vol_fin.ne hWgap_pos.ne'
    exact lt_irrefl _ (lt_of_lt_of_le hvol_lt hvol_le)
  · -- Case B: `Φ s < 0` on `(a, b)`, forcing `Ω ⊆ V` with a nonempty open excess in `Uout ∩ V`.
    have hΩ_cov : Ω ⊆ V ∪ (closure V)ᶜ := by
      intro w hwΩ
      by_cases hwV : w ∈ V
      · exact Or.inl hwV
      · refine Or.inr (fun hw_cl => ?_)
        rcases hbdry_cases w ⟨hw_cl, hwV⟩ with ⟨x, _, rfl⟩ | ⟨s, hs, rfl⟩
        · exact lt_irrefl (fExt x) hwΩ.1
        · have hΦs : gExt (𝒯 (s, gExt s)).1 - (𝒯 (s, gExt s)).2 < 0 := hneg s hs
          linarith [hwΩ.2]
    have hΩV_ne : (Ω ∩ V).Nonempty := by
      set q₀ : ℝ × ℝ := (sMid, fExt sMid)
      have hTq₀ : 𝒯 q₀ = q₀ := cornerTransport_fixes_graph hκ hfExt_lip hKL sMid
      set Ubelow : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.2 < gExt w.1}
      have hUbelow_open : IsOpen Ubelow :=
        isOpen_lt continuous_snd (hgExt_cont.comp continuous_fst)
      have hq₀_pre : q₀ ∈ 𝒯 ⁻¹' Ubelow := by
        change (𝒯 q₀).2 < gExt (𝒯 q₀).1
        rw [hTq₀]
        exact hfg_mid
      rcases Metric.isOpen_iff.mp (hUbelow_open.preimage 𝒯.continuous) q₀ hq₀_pre
        with ⟨δ, hδ_pos, hδ_ball⟩
      set ε : ℝ := min (δ / 2) ((gExt sMid - fExt sMid) / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (by linarith [hfg_mid]))
      set qε : ℝ × ℝ := (sMid, fExt sMid + ε)
      have hqε_Ω : qε ∈ Ω := by
        have hε_le : ε ≤ (gExt sMid - fExt sMid) / 2 := min_le_right _ _
        refine ⟨?_, ?_⟩ <;> dsimp [qε] <;> linarith [hfg_mid]
      have hqε_ball : qε ∈ Metric.ball q₀ δ := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp [qε, q₀]
        have hε_le : ε ≤ δ / 2 := min_le_left _ _
        rw [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hε_pos,
          max_eq_right (le_of_lt hε_pos)]
        linarith
      have hTqε_below : (𝒯 qε).2 < gExt (𝒯 qε).1 := hδ_ball hqε_ball
      have hTqε_above : fExt (𝒯 qε).1 < (𝒯 qε).2 :=
        (cornerTransport_above_graph_iff hκ hfExt_lip hKL qε).mpr hqε_Ω.1
      exact ⟨𝒯 qε, ⟨hTqε_above, hTqε_below⟩, ⟨qε, hqε_Ω, rfl⟩⟩
    have hΩ_sub_V : Ω ⊆ V := by
      intro w hwΩ
      by_contra hw_notV
      have hw_not_cl : w ∈ (closure V)ᶜ := by
        rcases hΩ_cov hwΩ with hwV | hw_compl
        · exact False.elim (hw_notV hwV)
        · exact hw_compl
      have hpre := isPreconnected_openSubgraphRegion hab hfa hfb hga hgb hfExt_cont hgExt_cont hfg
      rcases hpre V (closure V)ᶜ hV_open isClosed_closure.isOpen_compl hΩ_cov
          hΩV_ne ⟨w, hwΩ, hw_not_cl⟩ with ⟨z, _, hzV, hz_not_cl⟩
      exact hz_not_cl (subset_closure hzV)
    have hmid_clΩ : (sMid, gExt sMid) ∈ closure Ω := by
      rw [Metric.mem_closure_iff]
      intro r hr_pos
      set ε : ℝ := min (r / 2) ((gExt sMid - fExt sMid) / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (half_pos (by linarith [hfg_mid]))
      refine ⟨(sMid, gExt sMid - ε), ?_, ?_⟩
      · have hε_le : ε ≤ (gExt sMid - fExt sMid) / 2 := min_le_right _ _
        refine ⟨?_, ?_⟩ <;> dsimp <;> linarith [hfg_mid]
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp
        have hε_le : ε ≤ r / 2 := min_le_left _ _
        rw [sub_self, abs_zero]
        have hsub : |gExt sMid - gExt sMid + ε| = ε := by
          rw [sub_self, zero_add, abs_of_pos hε_pos]
        have hrew : gExt sMid - (gExt sMid - ε) = gExt sMid - gExt sMid + ε := by ring
        rw [hrew, hsub, max_eq_right (le_of_lt hε_pos)]
        linarith
    set pOut : ℝ × ℝ := 𝒯 (sMid, gExt sMid)
    have hpOut_clV : pOut ∈ closure V := himg_clΩ_sub ⟨(sMid, gExt sMid), hmid_clΩ, rfl⟩
    have hpOut_Uout : pOut ∈ Uout := by
      change gExt pOut.1 < pOut.2
      have hΦmid : gExt pOut.1 - pOut.2 < 0 := hneg sMid hsMid
      linarith
    rcases Metric.isOpen_iff.mp hUout_open pOut hpOut_Uout with ⟨r, hr_pos, hr_ball⟩
    rcases Metric.mem_closure_iff.mp hpOut_clV r hr_pos with ⟨wEx, hwEx_V, hwEx_dist⟩
    have hwEx_ball : wEx ∈ Metric.ball pOut r := by
      rw [Metric.mem_ball, dist_comm]
      exact hwEx_dist
    set Wexc : Set (ℝ × ℝ) := Uout ∩ V
    have hWexc_open : IsOpen Wexc := hUout_open.inter hV_open
    have hWexc_ne : Wexc.Nonempty := ⟨wEx, hr_ball hwEx_ball, hwEx_V⟩
    have hWexc_pos : 0 < MeasureTheory.volume Wexc :=
      hWexc_open.measure_pos MeasureTheory.volume hWexc_ne
    have hdisj : Disjoint Ω Wexc :=
      Set.disjoint_left.mpr (fun _ hzΩ hzW => lt_asymm hzΩ.2 hzW.1)
    have hunion_sub : Ω ∪ Wexc ⊆ V :=
      Set.union_subset hΩ_sub_V Set.inter_subset_right
    have hvol_le :
        MeasureTheory.volume Ω + MeasureTheory.volume Wexc ≤ MeasureTheory.volume Ω := by
      calc
        MeasureTheory.volume Ω + MeasureTheory.volume Wexc
            = MeasureTheory.volume (Ω ∪ Wexc) :=
          (MeasureTheory.measure_union hdisj hWexc_open.measurableSet).symm
        _ ≤ MeasureTheory.volume V := MeasureTheory.measure_mono hunion_sub
        _ = MeasureTheory.volume Ω := hV_vol
    have hvol_lt :
        MeasureTheory.volume Ω < MeasureTheory.volume Ω + MeasureTheory.volume Wexc :=
      ENNReal.lt_add_right hΩ_vol_fin.ne hWexc_pos.ne'
    exact lt_irrefl _ (lt_of_lt_of_le hvol_lt hvol_le)

/-! ## Main Semigraphical Rectangular and Square Peg Theorems -/

/-- **Semigraphical (Rough-Over-Lipschitz) Rectangular Peg Theorem**: Let `a < b` and `κ > 0`.
Suppose `f : ℝ → ℝ` satisfies `f a = f b = 0`, `0 ≤ f x` on `[a, b]`, and is `L`-Lipschitz on
`[a, b]` with `L < √(1 + κ²) - κ`, while `g : ℝ → ℝ` is **any continuous function** on `[a, b]`
with `g a = g b = 0` and `f x < g x` on `(a, b)` (with zero Lipschitz or derivative
assumption on `g`; whereas Asano–Ike Corollary 1.8 gives unrestricted `κ`-rectangle existence on
continuous two-graph curves without vertex localization). Then the two-graph Jordan curve inscribes
a nondegenerate positively oriented Euclidean `κ`-rectangle whose base side has both endpoints in
`OpenGraphArc a b f` and whose opposite top side has both endpoints in `OpenGraphArc a b g`. -/
theorem rough_over_lipschitz_inscribes_aspect_rectangle
    {a b κ : ℝ} {L : ℝ≥0} {f g : ℝ → ℝ}
    (hab : a < b) (hκ : 0 < κ)
    (hf_lip : LipschitzOnWith L f (Set.Icc a b))
    (hL_lt : (L : ℝ) < Real.sqrt (1 + κ ^ 2) - κ)
    (hfa : f a = 0) (hfb : f b = 0)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hga : g a = 0) (hgb : g b = 0)
    (hfg : ∀ x ∈ Set.Ioo a b, f x < g x) :
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ OpenGraphArc a b f ∧
      pRight ∈ OpenGraphArc a b f ∧
      pTop ∈ OpenGraphArc a b g ∧
      pLeft ∈ OpenGraphArc a b g ∧
      IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft := by
  have hKL : 2 * κ * (L : ℝ) + (L : ℝ) ^ 2 < 1 :=
    (lipschitz_threshold_iff_contraction hκ (NNReal.coe_nonneg L)).mp hL_lt
  rcases exists_transport_match_on_Ioo hab hκ hf_lip hKL hfa hfb hf_nonneg hg_cont hga hgb hfg
    with ⟨s, hs, hmatch⟩
  exact all_corners_strictly_interior_of_transport_match hab hκ hf_lip hKL hfa hfb hf_nonneg
    hga hgb hs (hfg s hs) hmatch

/-- **Semigraphical (Rough-Over-Lipschitz) Toeplitz Square Peg Theorem**: Let `a < b`. Suppose
`f : ℝ → ℝ` satisfies `f a = f b = 0`, `0 ≤ f x` on `[a, b]`, and is `L`-Lipschitz on `[a, b]`
with `L < √2 - 1`, while `g : ℝ → ℝ` is **any continuous function** on `[a, b]` with
`g a = g b = 0` and `f x < g x` on `(a, b)`. Then `TwoGraphJordanCurve a b f g` inscribes a
nondegenerate positively oriented Euclidean square with two base vertices in `OpenGraphArc a b f`
and two top vertices in `OpenGraphArc a b g`. -/
theorem rough_over_lipschitz_inscribes_square
    {a b : ℝ} {L : ℝ≥0} {f g : ℝ → ℝ}
    (hab : a < b)
    (hf_lip : LipschitzOnWith L f (Set.Icc a b))
    (hL_lt : (L : ℝ) < Real.sqrt 2 - 1)
    (hfa : f a = 0) (hfb : f b = 0)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hga : g a = 0) (hgb : g b = 0)
    (hfg : ∀ x ∈ Set.Ioo a b, f x < g x) :
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ OpenGraphArc a b f ∧
      pRight ∈ OpenGraphArc a b f ∧
      pTop ∈ OpenGraphArc a b g ∧
      pLeft ∈ OpenGraphArc a b g ∧
      pBase ∈ TwoGraphJordanCurve a b f g ∧
      pRight ∈ TwoGraphJordanCurve a b f g ∧
      pTop ∈ TwoGraphJordanCurve a b f g ∧
      pLeft ∈ TwoGraphJordanCurve a b f g ∧
      IsNondegeneratePositiveSquare pBase pRight pTop pLeft := by
  have hL_one : (L : ℝ) < Real.sqrt (1 + (1 : ℝ) ^ 2) - 1 := by
    have htwo : (1 : ℝ) + (1 : ℝ) ^ 2 = 2 := by norm_num
    rw [htwo]
    exact hL_lt
  rcases rough_over_lipschitz_inscribes_aspect_rectangle hab zero_lt_one hf_lip hL_one
      hfa hfb hf_nonneg hg_cont hga hgb hfg with
    ⟨pBase, pRight, pTop, pLeft, hB, hR, hT, hL, hsq⟩
  refine ⟨pBase, pRight, pTop, pLeft, hB, hR, hT, hL, ?_, ?_, ?_, ?_, hsq⟩
  · exact Or.inl (openGraphArc_subset_closedGraphArc a b f hB)
  · exact Or.inl (openGraphArc_subset_closedGraphArc a b f hR)
  · exact Or.inr (openGraphArc_subset_closedGraphArc a b g hT)
  · exact Or.inr (openGraphArc_subset_closedGraphArc a b g hL)

/-- **Chord-Closed Continuous Rectangular Peg Theorem**: Every chord-closed continuous Jordan curve
`([a, b] × {0}) ∪ Graph_g([a, b])` with `g` continuous on `[a, b]`, `g a = g b = 0`, and `0 < g x`
for all `x ∈ (a, b)` simultaneously inscribes nondegenerate positively oriented Euclidean
rectangles of **every** aspect ratio `κ > 0` (with zero regularity beyond `C⁰` continuity on `g`). -/
theorem chord_closed_continuous_curve_inscribes_all_rectangles
    {a b : ℝ} {g : ℝ → ℝ}
    (hab : a < b)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hga : g a = 0) (hgb : g b = 0)
    (hg_pos : ∀ x ∈ Set.Ioo a b, 0 < g x)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ OpenGraphArc a b (fun _ => 0) ∧
      pRight ∈ OpenGraphArc a b (fun _ => 0) ∧
      pTop ∈ OpenGraphArc a b g ∧
      pLeft ∈ OpenGraphArc a b g ∧
      IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft := by
  have hzero_lip : LipschitzOnWith 0 (fun _ : ℝ => (0 : ℝ)) (Set.Icc a b) := by
    intro x _ y _
    simp
  have hzero_lt : ((0 : ℝ≥0) : ℝ) < Real.sqrt (1 + κ ^ 2) - κ := by
    have hsq : κ ^ 2 < 1 + κ ^ 2 := by linarith
    have hsqrt_gt : κ < Real.sqrt (1 + κ ^ 2) := by
      calc
        κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq (le_of_lt hκ)).symm
        _ < Real.sqrt (1 + κ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg κ) hsq
    simp only [NNReal.coe_zero]
    linarith
  exact rough_over_lipschitz_inscribes_aspect_rectangle hab hκ hzero_lip hzero_lt
    rfl rfl (fun _ _ => le_refl 0) hg_cont hga hgb hg_pos

/-- Positively oriented Euclidean similarity mapping `[0, 1] × {0}` onto an arbitrary planar chord
`[A, B]` (`A ≠ B`) and the upper half-plane onto the positively oriented side of `AB`. -/
def chordSimilarityMap (A B : ℝ × ℝ) (xy : ℝ × ℝ) : ℝ × ℝ :=
  (A.1 + xy.1 * (B.1 - A.1) - xy.2 * (B.2 - A.2),
   A.2 + xy.1 * (B.2 - A.2) + xy.2 * (B.1 - A.1))

theorem chordSimilarityMap_preserves_positive_rectangle
    {A B : ℝ × ℝ} (hAB : A ≠ B) {κ : ℝ} {pBase pRight pTop pLeft : ℝ × ℝ}
    (hrect : IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft) :
    IsNondegeneratePositiveRectangle κ
      (chordSimilarityMap A B pBase)
      (chordSimilarityMap A B pRight)
      (chordSimilarityMap A B pTop)
      (chordSimilarityMap A B pLeft) := by
  rcases hrect with ⟨hκ, hne, hL1, hL2, hT1, hT2⟩
  refine ⟨hκ, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hAB_sq : 0 < (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 := by
      by_contra hnot
      have hle : (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 ≤ 0 := le_of_not_gt hnot
      have h1 : B.1 - A.1 = 0 := by nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)]
      have h2 : B.2 - A.2 = 0 := by nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)]
      apply hAB
      ext <;> linarith
    have heq1 : (pRight.1 - pBase.1) * (B.1 - A.1) - (pRight.2 - pBase.2) * (B.2 - A.2) = 0 := by
      have hfst := congrArg Prod.fst heq
      dsimp [chordSimilarityMap] at hfst
      linarith
    have heq2 : (pRight.1 - pBase.1) * (B.2 - A.2) + (pRight.2 - pBase.2) * (B.1 - A.1) = 0 := by
      have hsnd := congrArg Prod.snd heq
      dsimp [chordSimilarityMap] at hsnd
      linarith
    have hprod_zero :
        ((pRight.1 - pBase.1) ^ 2 + (pRight.2 - pBase.2) ^ 2) *
          ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2) = 0 := by
      calc
        ((pRight.1 - pBase.1) ^ 2 + (pRight.2 - pBase.2) ^ 2) *
            ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2)
            = ((pRight.1 - pBase.1) * (B.1 - A.1) - (pRight.2 - pBase.2) * (B.2 - A.2)) ^ 2 +
                ((pRight.1 - pBase.1) * (B.2 - A.2) + (pRight.2 - pBase.2) * (B.1 - A.1)) ^ 2 := by
          ring
        _ = 0 := by rw [heq1, heq2]; ring
    have hbase_zero : (pRight.1 - pBase.1) ^ 2 + (pRight.2 - pBase.2) ^ 2 = 0 :=
      (mul_eq_zero.mp hprod_zero).resolve_right (ne_of_gt hAB_sq)
    have hp1 : pRight.1 - pBase.1 = 0 := by
      nlinarith [sq_nonneg (pRight.1 - pBase.1), sq_nonneg (pRight.2 - pBase.2)]
    have hp2 : pRight.2 - pBase.2 = 0 := by
      nlinarith [sq_nonneg (pRight.1 - pBase.1), sq_nonneg (pRight.2 - pBase.2)]
    apply hne
    ext <;> linarith
  · dsimp [chordSimilarityMap]
    linear_combination (B.1 - A.1) * hL1 - (B.2 - A.2) * hL2
  · dsimp [chordSimilarityMap]
    linear_combination (B.2 - A.2) * hL1 + (B.1 - A.1) * hL2
  · dsimp [chordSimilarityMap]
    linear_combination (B.1 - A.1) * hT1 - (B.2 - A.2) * hT2
  · dsimp [chordSimilarityMap]
    linear_combination (B.2 - A.2) * hT1 + (B.1 - A.1) * hT2

/-- **Arbitrary-Chord Continuous Rectangular Peg Corollary**: Over any nondegenerate planar chord
`[A, B]` (`A ≠ B`), every continuous curve parameterized in the chord frame `(0, 1) → (0, ∞)` with
vanishing endpoints simultaneously inscribes nondegenerate positively oriented rectangles of every
aspect ratio `κ > 0`. -/
theorem arbitrary_chord_closed_curve_inscribes_all_rectangles
    {A B : ℝ × ℝ} (hAB : A ≠ B) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hg_pos : ∀ x ∈ Set.Ioo 0 1, 0 < g x)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ pBase pRight pTop pLeft : ℝ × ℝ,
      pBase ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 (fun _ => 0) ∧
      pRight ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 (fun _ => 0) ∧
      pTop ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 g ∧
      pLeft ∈ chordSimilarityMap A B '' OpenGraphArc 0 1 g ∧
      IsNondegeneratePositiveRectangle κ pBase pRight pTop pLeft := by
  rcases chord_closed_continuous_curve_inscribes_all_rectangles zero_lt_one
      hg_cont hg0 hg1 hg_pos κ hκ with
    ⟨qB, qR, qT, qL, hB, hR, hT, hL, hrect⟩
  exact ⟨chordSimilarityMap A B qB, chordSimilarityMap A B qR,
    chordSimilarityMap A B qT, chordSimilarityMap A B qL,
    ⟨qB, hB, rfl⟩, ⟨qR, hR, rfl⟩, ⟨qT, hT, rfl⟩, ⟨qL, hL, rfl⟩,
    chordSimilarityMap_preserves_positive_rectangle hAB hrect⟩

end TruthMines.InscribedSquareRoughOverLipschitz

end
