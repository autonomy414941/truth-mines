module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.VacuumCircularityBase
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.RegularOrbitGram
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Bundle Filter Matrix Set Topology
open scoped Classical ContDiff Manifold BigOperators Matrix

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace
open TruthMines.Results.VacuumBlackLensNonexistence.Bridges
open TruthMines.Results.VacuumBlackLensNonexistence.WeylMap
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-- Pullback Lorentzian signature criterion: if a `5×5` block metric `twistedMetric q G conn`
is the pullback of a Lorentzian metric `S.g` by an invertible linear map and `G.det < 0` with
positive-definite `2×2` axial block, then the Schur complement `q` is strictly positive definite
(`WeylMap.IsPosDef2 q`). -/
theorem isPosDef2_of_lorentzian_twisted
    (S : SmoothVacuumBlackHoleExterior) {p : S.M} (hp : p ∈ regularExterior S)
    (L : (Slot → ℝ) →L[ℝ] TangentSpace IC₅ p) (hL_bij : Function.Bijective L)
    (q : BaseMat) (conn : Matrix (Fin 3) (Fin 2) ℝ)
    (hq_sym : qᵀ = q)
    (hpull : ∀ u v : Slot → ℝ,
      S.g.form p (L u) (L v) = twistedBilinear (fun _ => q) (fun _ => S.killingGram p) (fun _ => conn) 0 u v) :
    WeylMap.IsPosDef2 q := by
  -- 1. Extract a timelike vector `t ∈ span {L(slotBasis (.inr r))}` from `S.regular_orbit_gram`
  obtain ⟨hAxPos, hGdet⟩ := S.regular_orbit_gram p hp.1 hp.2
  let G := S.killingGram p
  have hGsym : G.IsSymm := by
    ext i j; simp only [G, Matrix.transpose_apply, SmoothVacuumBlackHoleExterior.killingGram,
      Matrix.of_apply]; exact S.g.symmetric p _ _
  have hAxDetPos : 0 < (OrbitSpace.axialBlock G).det := by
    have h1 : 0 < G 1 1 := by
      have := hAxPos ![1, 0] (fun h => one_ne_zero (congrFun h 0))
      simpa [G, SmoothVacuumBlackHoleExterior.killingGram] using this
    have hdet : (OrbitSpace.axialBlock G).det = G 1 1 * G 2 2 - G 1 2 * G 2 1 :=
      Matrix.det_fin_two _
    have h21 : G 2 1 = G 1 2 := congrFun (congrFun hGsym 1) 2
    by_contra hle; push Not at hle
    have hquad := hAxPos ![-G 1 2, G 1 1] (fun h => h1.ne' (congrFun h 1))
    have hexp : S.g.form p ((-G 1 2) • S.Φ₁ p + G 1 1 • S.Φ₂ p) ((-G 1 2) • S.Φ₁ p + G 1 1 • S.Φ₂ p) =
        G 1 1 * (OrbitSpace.axialBlock G).det := by
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hdet, h21]
      have hg11 : S.g.form p (S.Φ₁ p) (S.Φ₁ p) = G 1 1 := rfl
      have hg12 : S.g.form p (S.Φ₁ p) (S.Φ₂ p) = G 1 2 := rfl
      have hg21 : S.g.form p (S.Φ₂ p) (S.Φ₁ p) = G 1 2 := by rw [S.g.symmetric]; rfl
      have hg22 : S.g.form p (S.Φ₂ p) (S.Φ₂ p) = G 2 2 := rfl
      rw [hg11, hg12, hg21, hg22]; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hquad
    rw [hexp] at hquad
    nlinarith
  have hN_neg : OrbitSpace.orthNormSq G < 0 := by
    have hdet_eq := OrbitSpace.det_gram_eq_mul G hGsym hAxDetPos.ne'
    have : OrbitSpace.orthNormSq G * (OrbitSpace.axialBlock G).det < 0 := by
      rw [← hdet_eq]; exact hGdet
    nlinarith
  let c_tl : Fin 3 → ℝ := OrbitSpace.orthVec G
  let u_tl : Slot → ℝ := ∑ r : Fin 3, c_tl r • Bridges.slotBasis (.inr r)
  have htb_bilin : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
      (a : ι₁ → ℝ) (x : ι₁ → Slot → ℝ) (b : ι₂ → ℝ) (y : ι₂ → Slot → ℝ),
      twistedBilinear (fun _ => q) (fun _ => G) (fun _ => conn) 0
        (∑ i : ι₁, a i • x i) (∑ j : ι₂, b j • y j) =
      ∑ i : ι₁, ∑ j : ι₂, a i * b j *
        twistedBilinear (fun _ => q) (fun _ => G) (fun _ => conn) 0 (x i) (y j) := by
    intro ι₁ ι₂ _ _ a x b y
    unfold twistedBilinear
    have h1 : ∀ s t : Slot,
        twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t *
          (∑ i : ι₁, a i • x i) s * (∑ j : ι₂, b j • y j) t =
        ∑ i : ι₁, ∑ j : ι₂, a i * b j *
          (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t) := by
      intro s t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    calc ∑ s : Slot, ∑ t : Slot, ∑ i : ι₁, ∑ j : ι₂,
            a i * b j * (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t)
        = ∑ s : Slot, ∑ i : ι₁, ∑ t : Slot, ∑ j : ι₂,
            a i * b j * (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : ι₁, ∑ s : Slot, ∑ t : Slot, ∑ j : ι₂,
            a i * b j * (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t) :=
          Finset.sum_comm
      _ = ∑ i : ι₁, ∑ s : Slot, ∑ j : ι₂, ∑ t : Slot,
            a i * b j * (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : ι₁, ∑ j : ι₂, ∑ s : Slot, ∑ t : Slot,
            a i * b j * (twistedMetric (fun _ => q) (fun _ => G) (fun _ => conn) 0 s t * x i s * y j t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
  have hu_tl_neg : S.g.form p (L u_tl) (L u_tl) < 0 := by
    rw [hpull]
    have hbasis_rr : ∀ r s : Fin 3,
        twistedBilinear (fun _ => q) (fun _ => G) (fun _ => conn) 0
          (Bridges.slotBasis (.inr r)) (Bridges.slotBasis (.inr s)) = G r s := fun r s => by
      unfold twistedBilinear
      rw [Finset.sum_eq_single (Sum.inr r)]
      · rw [Finset.sum_eq_single (Sum.inr s)]
        · simp [Bridges.slotBasis, twistedMetric]
        · intro b _ hbs; simp [Bridges.slotBasis, Pi.single_eq_of_ne hbs]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ har
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [Bridges.slotBasis, Pi.single_eq_of_ne har]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hquad : twistedBilinear (fun _ => q) (fun _ => G) (fun _ => conn) 0 u_tl u_tl =
        c_tl ⬝ᵥ (G *ᵥ c_tl) := by
      dsimp only [u_tl]
      rw [htb_bilin]
      simp_rw [hbasis_rr]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hquad, (OrbitSpace.orthVec_properties G hGsym hAxDetPos.ne').2.2]
    exact hN_neg
  -- 2. Every nonzero horizontal vector `v = ∑ α, w α • horizontalLift conn α` is orthogonal to `L u_tl`,
  --    hence has strictly positive squared norm `wᵀ q w > 0`!
  have hq_pos : ∀ w : Fin 2 → ℝ, w ≠ 0 → 0 < ∑ α : Fin 2, ∑ β : Fin 2, q α β * w α * w β := by
    intro w hw
    let v : Slot → ℝ := ∑ α : Fin 2, w α • horizontalLift (fun _ => conn) α 0
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hw; funext α
      have h := congrFun hv0 (.inl α)
      simp only [v, horizontalLift, Bridges.slotBasis, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
        Pi.zero_apply, smul_eq_mul] at h
      have hsum0 : ∀ β : Fin 2,
          ∑ r : Fin 3, conn r β * (Pi.single (Sum.inr r : Slot) (1 : ℝ) : Slot → ℝ) (.inl α) = 0 :=
        fun β => Finset.sum_eq_zero fun r _ => by rw [Pi.single_eq_of_ne (by simp), mul_zero]
      simp_rw [hsum0, sub_zero] at h
      rw [Finset.sum_eq_single α] at h
      · simpa using h
      · intro β _ hβα; simp [Sum.inl.injEq, Ne.symm hβα]
      · intro h'; exact absurd (Finset.mem_univ α) h'
    have hLv_ne : L v ≠ 0 := fun h => hv_ne (hL_bij.1 (h.trans (map_zero L).symm))
    have horth : S.g.form p (L u_tl) (L v) = 0 := by
      rw [hpull]
      dsimp only [u_tl, v]
      rw [htb_bilin]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun α _ => by
        rw [twistedBilinear_killing_horizontal, mul_zero]
    have hpos_v : 0 < S.g.form p (L v) (L v) :=
      ObserverFrame.positive_perpendicular S.g hu_tl_neg hLv_ne horth
    -- Compute `S.g.form p (L v) (L v) = ∑ α β, q α β * w α * w β`
    have hv_norm : S.g.form p (L v) (L v) = ∑ α : Fin 2, ∑ β : Fin 2, q α β * w α * w β := by
      rw [hpull]
      let u : Fin 3 → ℝ := fun r => ∑ α : Fin 2, conn r α * w α
      have h_inl : ∀ α : Fin 2, v (.inl α) = w α := fun α => by
        simp only [v, horizontalLift, Bridges.slotBasis, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have h0 : ∀ β : Fin 2, ∑ r : Fin 3, conn r β * (Pi.single (.inr r : Slot) (1 : ℝ) : Slot → ℝ) (.inl α) = 0 :=
          fun _ => Finset.sum_eq_zero fun _ _ => by rw [Pi.single_eq_of_ne (by simp), mul_zero]
        simp_rw [h0, sub_zero]
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβα
          have hne : (Sum.inl α : Slot) ≠ Sum.inl β := fun h => hβα (Sum.inl.inj h).symm
          simp only [Pi.single_eq_of_ne hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ α) h
      have h_inr : ∀ r : Fin 3, v (.inr r) = -u r := fun r => by
        simp only [v, u, horizontalLift, Bridges.slotBasis, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        have h0 : (Pi.single (.inl α : Slot) (1 : ℝ) : Slot → ℝ) (.inr r) = 0 :=
          Pi.single_eq_of_ne (M := fun _ : Slot => ℝ) (by simp) (1 : ℝ)
        rw [h0, zero_sub, Finset.sum_eq_single r]
        · simp; ring
        · intro s _ hsr
          have hne : (Sum.inr r : Slot) ≠ Sum.inr s := fun h => hsr (Sum.inr.inj h).symm
          simp only [Pi.single_eq_of_ne hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      let Sterm : ℝ := ∑ r : Fin 3, ∑ s : Fin 3, G r s * u r * u s
      have h11 : ∑ α : Fin 2, ∑ β : Fin 2, (q + connᵀ * G * conn) α β * w α * w β =
          (∑ α : Fin 2, ∑ β : Fin 2, q α β * w α * w β) + Sterm := by
        simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        congr 1
        have hC : ∀ α β : Fin 2, (connᵀ * G * conn) α β * w α * w β =
            ∑ r : Fin 3, ∑ s : Fin 3, G r s * (conn r α * w α) * (conn s β * w β) := fun α β => by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        simp_rw [hC]
        calc ∑ α : Fin 2, ∑ β : Fin 2, ∑ r : Fin 3, ∑ s : Fin 3, G r s * (conn r α * w α) * (conn s β * w β)
            = ∑ α : Fin 2, ∑ r : Fin 3, ∑ β : Fin 2, ∑ s : Fin 3, G r s * (conn r α * w α) * (conn s β * w β) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Fin 3, ∑ α : Fin 2, ∑ β : Fin 2, ∑ s : Fin 3, G r s * (conn r α * w α) * (conn s β * w β) :=
              Finset.sum_comm
          _ = ∑ r : Fin 3, ∑ α : Fin 2, ∑ s : Fin 3, ∑ β : Fin 2, G r s * (conn r α * w α) * (conn s β * w β) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Fin 3, ∑ s : Fin 3, ∑ α : Fin 2, ∑ β : Fin 2, G r s * (conn r α * w α) * (conn s β * w β) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = Sterm := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
              simp only [u, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
      have h12 : ∑ α : Fin 2, ∑ s : Fin 3, (connᵀ * G) α s * w α * (-u s) = -Sterm := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        calc ∑ α : Fin 2, ∑ s : Fin 3, ∑ r : Fin 3, conn r α * G r s * w α * (-u s)
            = ∑ α : Fin 2, ∑ r : Fin 3, ∑ s : Fin 3, conn r α * G r s * w α * (-u s) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Fin 3, ∑ α : Fin 2, ∑ s : Fin 3, conn r α * G r s * w α * (-u s) :=
              Finset.sum_comm
          _ = ∑ r : Fin 3, ∑ s : Fin 3, ∑ α : Fin 2, conn r α * G r s * w α * (-u s) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = -Sterm := by
              simp only [Sterm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
              have hstep : ∑ α : Fin 2, conn r α * G r s * w α * (-u s) =
                  (∑ α : Fin 2, conn r α * w α) * -(G r s * u s) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun α _ => by ring
              rw [hstep]
              change u r * -(G r s * u s) = -(G r s * u r * u s)
              ring
      have h21 : ∑ r : Fin 3, ∑ β : Fin 2, (G * conn) r β * (-u r) * w β = -Sterm := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        calc ∑ r : Fin 3, ∑ β : Fin 2, ∑ s : Fin 3, G r s * conn s β * (-u r) * w β
            = ∑ r : Fin 3, ∑ s : Fin 3, ∑ β : Fin 2, G r s * conn s β * (-u r) * w β :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = -Sterm := by
              simp only [Sterm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
              have hstep : ∑ β : Fin 2, G r s * conn s β * (-u r) * w β =
                  -(G r s * u r) * (∑ β : Fin 2, conn s β * w β) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun β _ => by ring
              rw [hstep]
              change -(G r s * u r) * u s = -(G r s * u r * u s)
              ring
      have h22 : ∑ r : Fin 3, ∑ s : Fin 3, G r s * (-u r) * (-u s) = Sterm :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      unfold twistedBilinear
      simp only [Fintype.sum_sum_type, twistedMetric, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        h_inl, h_inr, Finset.sum_add_distrib]
      change (∑ α : Fin 2, ∑ β : Fin 2, (q + connᵀ * G * conn) α β * w α * w β) +
          (∑ r : Fin 3, ∑ β : Fin 2, (G * conn) r β * (-u r) * w β) +
        ((∑ α : Fin 2, ∑ s : Fin 3, (connᵀ * G) α s * w α * (-u s)) +
          (∑ r : Fin 3, ∑ s : Fin 3, G r s * (-u r) * (-u s))) = _
      rw [h11, h12, h21, h22]; ring
    rwa [← hv_norm]
  refine ⟨hq_sym, ?_, ?_⟩
  · have h := hq_pos ![1, 0] (fun h => one_ne_zero (congrFun h 0))
    simpa [Fin.sum_univ_two] using h
  · have h00 : 0 < q 0 0 := by
      have h := hq_pos ![1, 0] (fun h => one_ne_zero (congrFun h 0))
      simpa [Fin.sum_univ_two] using h
    have h10 : q 1 0 = q 0 1 := congrFun (congrFun hq_sym 0) 1
    have hquad := hq_pos ![-q 0 1, q 0 0] (fun h => h00.ne' (congrFun h 1))
    have hexp : ∑ α : Fin 2, ∑ β : Fin 2, q α β * ![-q 0 1, q 0 0] α * ![-q 0 1, q 0 0] β =
        q 0 0 * q.det := by
      rw [Matrix.det_fin_two]
      simp only [Fin.sum_univ_two, h10, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hexp] at hquad
    nlinarith

/-- **Core Circularity Pullback Theorem:**
Given an open set `U ⊆ Plane` and a smooth section `σ : Plane → S.M` into `regularExterior S`
such that `invMap S σ` is a local diffeomorphism (`Bijective (mfderiv (invMap S σ) (planeToSlot z))`)
at every `z ∈ U`, let `G z = S.killingGram (σ z)`, `mix z r α = g(K_r, dσ(dir α))`,
`conn z = (G z)⁻¹ * mix z`, and `q z = h_base z - (mix z)ᵀ * (G z)⁻¹ * mix z`.
Then:
1. `q z` is smooth and strictly positive definite (`IsPosDef2 (q z)`).
2. `conn` is smooth and **flat**: `∂₀ (conn · r 1) z = ∂₁ (conn · r 0) z` on `U`!
3. Whenever `U` is simply connected, there exists a smooth fiber shift `Φ : Plane → Fin 3 → ℝ`
   such that the gauge-shifted section `sec z := S.stationFlow (Φ z 0) (S.axialFlow (Φ z 1) (Φ z 2) (σ z))`
   is smooth on `U` and satisfies exact block-diagonal circularity (`blockMetric q G`)! -/
theorem circularity_flat_connection_of_regular_section
    (S : SmoothVacuumBlackHoleExterior) {U : Set Plane} {σ : Plane → S.M}
    (hU : IsOpen U) (hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U)
    (hσ_reg : ∀ z ∈ U, σ z ∈ regularExterior S)
    (hσ_bij : ∀ z ∈ U,
      Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z))) :
    let G : Plane → Matrix (Fin 3) (Fin 3) ℝ := fun z => S.killingGram (σ z)
    let mix : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun z =>
      Matrix.of fun r α => S.g.form (σ z) (killingFieldM S r (σ z))
        (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir α))
    let h_base : Plane → BaseMat := fun z =>
      Matrix.of fun α β => S.g.form (σ z)
        (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir α))
        (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir β))
    let conn : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun z => (G z)⁻¹ * mix z
    let q : Plane → BaseMat := fun z => h_base z - (mix z)ᵀ * (G z)⁻¹ * mix z
    (∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U) ∧
    (∀ r α, ContDiffOn ℝ ∞ (fun z => conn z r α) U) ∧
    (∀ α β, ContDiffOn ℝ ∞ (fun z => q z α β) U) ∧
    (∀ z ∈ U, WeylMap.IsPosDef2 (q z)) ∧
    (∀ z ∈ U, ∀ u v : Slot → ℝ,
      S.g.form (σ z)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) u)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) =
      twistedBilinear q G conn z u v) ∧
    (∀ z ∈ U, ∀ r : Fin 3,
      partialP 0 (fun w => conn w r 1) z = partialP 1 (fun w => conn w r 0) z) := by
  intro G mix h_base conn q
  -- 1. Smoothness of `G`, `mix`, `h_base`, `conn`, `q` on `U`
  have hG_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun z => G z i j) U := by
    intro i j z hz
    have hpair : ContMDiffAt IC₅ 𝓘(ℝ, ℝ) ∞
        (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (killingFieldM S j)) (σ z) :=
      (Bundle.contMDiffAt_section (σ z)).mp
        ((S.g.smooth_form (σ z)).clm_bundle_apply₂
          (killingFieldM_smooth S i (σ z)) (killingFieldM_smooth S j (σ z)))
    have hcomp := hpair.comp z (hσ_sm.contMDiffAt (hU.mem_nhds hz))
    have heq : (fun w => G w i j) =
        S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (killingFieldM S j) ∘ σ := by
      funext w; fin_cases i <;> fin_cases j <;> rfl
    rw [heq]
    exact (contMDiffAt_iff_contDiffAt.mp hcomp).contDiffWithinAt
  have hσ_vel_sm : ∀ α : Fin 2, ContMDiffOn 𝓘(ℝ, Plane) IC₅.tangent ∞
      (fun z => TotalSpace.mk' Coord5 (σ z) (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir α))) U := by
    intro α z hz
    have hAt : ContMDiffAt 𝓘(ℝ, Plane) IC₅ ∞ σ z := hσ_sm.contMDiffAt (hU.mem_nhds hz)
    have ht : ContMDiffAt (𝓘(ℝ, Plane)).tangent IC₅.tangent ∞
        (tangentMap 𝓘(ℝ, Plane) IC₅ σ) (TotalSpace.mk' Plane z (WeylBlackLens.dir α)) :=
      hAt.contMDiffAt_tangentMap (X := TotalSpace.mk' Plane z (WeylBlackLens.dir α)) (by simp)
    have hsec : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Plane)).tangent ∞
        (fun w : Plane => (TotalSpace.mk' Plane w (WeylBlackLens.dir α : TangentSpace 𝓘(ℝ, Plane) w) :
          TangentBundle 𝓘(ℝ, Plane) Plane)) z := by
      rw [Bundle.contMDiffAt_section]
      have htriv : (fun x : Plane => (trivializationAt Plane (TangentSpace 𝓘(ℝ, Plane)) z
          (TotalSpace.mk' Plane x (WeylBlackLens.dir α : TangentSpace 𝓘(ℝ, Plane) x) :
            TangentBundle 𝓘(ℝ, Plane) Plane)).2) = fun _ => WeylBlackLens.dir α := by
        funext x; simp
      rw [htriv]; exact contMDiffAt_const
    exact (ht.comp z hsec).contMDiffWithinAt
  have hmix_sm : ∀ r α, ContDiffOn ℝ ∞ (fun z => mix z r α) U := by
    intro r α z hz
    have hK_comp : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5).tangent ∞
        (fun w => TotalSpace.mk' Coord5 (σ w) (killingFieldM S r (σ w))) z :=
      (killingFieldM_smooth S r (σ z)).comp z (hσ_sm.contMDiffAt (hU.mem_nhds hz))
    have hV_comp : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5).tangent ∞
        (fun w => TotalSpace.mk' Coord5 (σ w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ w (WeylBlackLens.dir α))) z :=
      (hσ_vel_sm α).contMDiffAt (hU.mem_nhds hz)
    have hform_comp : ContMDiffAt 𝓘(ℝ, Plane)
        (𝓘(ℝ, Coord5).prod 𝓘(ℝ, Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)) ∞
        (fun w => TotalSpace.mk' (Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)
          (E := fun x : S.M => TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] ℝ)
          (σ w) (S.g.form (σ w))) z :=
      (S.g.smooth_form (σ z)).comp z (hσ_sm.contMDiffAt (hU.mem_nhds hz))
    have htot := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : S.M => ℝ)
      hform_comp hK_comp hV_comp
    have hsc : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun w => mix w r α) z :=
      (contMDiffAt_totalSpace.mp htot).2
    exact (contMDiffAt_iff_contDiffAt.mp hsc).contDiffWithinAt
  have hbase_sm : ∀ α β, ContDiffOn ℝ ∞ (fun z => h_base z α β) U := by
    intro α β z hz
    have hV1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5).tangent ∞
        (fun w => TotalSpace.mk' Coord5 (σ w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ w (WeylBlackLens.dir α))) z :=
      (hσ_vel_sm α).contMDiffAt (hU.mem_nhds hz)
    have hV2 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5).tangent ∞
        (fun w => TotalSpace.mk' Coord5 (σ w) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ w (WeylBlackLens.dir β))) z :=
      (hσ_vel_sm β).contMDiffAt (hU.mem_nhds hz)
    have hform_comp : ContMDiffAt 𝓘(ℝ, Plane)
        (𝓘(ℝ, Coord5).prod 𝓘(ℝ, Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)) ∞
        (fun w => TotalSpace.mk' (Coord5 →L[ℝ] Coord5 →L[ℝ] ℝ)
          (E := fun x : S.M => TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) x →L[ℝ] ℝ)
          (σ w) (S.g.form (σ w))) z :=
      (S.g.smooth_form (σ z)).comp z (hσ_sm.contMDiffAt (hU.mem_nhds hz))
    have htot := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : S.M => ℝ)
      hform_comp hV1 hV2
    have hsc : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun w => h_base w α β) z :=
      (contMDiffAt_totalSpace.mp htot).2
    exact (contMDiffAt_iff_contDiffAt.mp hsc).contDiffWithinAt
  have hG_det_neg : ∀ z ∈ U, (G z).det < 0 := fun z hz =>
    (S.regular_orbit_gram (σ z) (hσ_reg z hz).1 (hσ_reg z hz).2).2
  have hG_sym : ∀ z ∈ U, (G z)ᵀ = G z := fun z _ => by
    ext i j; simp only [G, Matrix.transpose_apply, SmoothVacuumBlackHoleExterior.killingGram,
      Matrix.of_apply]; exact S.g.symmetric (σ z) _ _
  have hprod_sm : ∀ {ι : Type} (s : Finset ι) (f : ι → Plane → ℝ),
      (∀ k ∈ s, ContDiffOn ℝ ∞ (f k) U) → ContDiffOn ℝ ∞ (fun z => ∏ k ∈ s, f k z) U := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Plane => (1 : ℝ)) U)
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
  have hG_inv_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ i j) U := by
    intro i j
    have hdet_sm : ContDiffOn ℝ ∞ (fun z => (G z).det) U := by
      have heq : (fun z => (G z).det) =
          fun z => ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℝ) * ∏ k : Fin 3, G z (τ k) k := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine ContDiffOn.sum fun τ _ =>
        contDiffOn_const.mul (hprod_sm Finset.univ (fun k z => G z (τ k) k) (fun k _ => hG_sm (τ k) k))
    have hadj_sm : ContDiffOn ℝ ∞ (fun z => (G z).adjugate i j) U := by
      have heq : (fun z => (G z).adjugate i j) =
          fun z => ∑ τ : Equiv.Perm (Fin 3), (Equiv.Perm.sign τ : ℝ) *
            ∏ k : Fin 3, (Matrix.updateRow (G z) j (Pi.single i (1 : ℝ))) (τ k) k := by
        funext z
        rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      refine ContDiffOn.sum fun τ _ =>
        contDiffOn_const.mul (hprod_sm Finset.univ
          (fun k z => (Matrix.updateRow (G z) j (Pi.single i (1 : ℝ))) (τ k) k) fun k _ => ?_)
      by_cases hkj : τ k = j
      · simp only [hkj, Matrix.updateRow_self]; exact contDiffOn_const
      · simp only [Matrix.updateRow_ne hkj]; exact hG_sm (τ k) k
    have heq_inv : (fun z => (G z)⁻¹ i j) = fun z => (G z).adjugate i j / (G z).det := by
      funext z
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]
    rw [heq_inv]
    exact hadj_sm.div hdet_sm (fun z hz => (hG_det_neg z hz).ne)
  have hconn_sm : ∀ r α, ContDiffOn ℝ ∞ (fun z => conn z r α) U := fun r α => by
    have heq : (fun z => conn z r α) = fun z => ∑ s : Fin 3, (G z)⁻¹ r s * mix z s α := by
      funext z; simp [conn, Matrix.mul_apply]
    rw [heq]
    exact ContDiffOn.sum fun s _ => (hG_inv_sm r s).mul (hmix_sm s α)
  have hq_sm : ∀ α β, ContDiffOn ℝ ∞ (fun z => q z α β) U := fun α β => by
    have heq : (fun z => q z α β) =
        fun z => h_base z α β - ∑ s : Fin 3, mix z s α * conn z s β := by
      funext z
      simp only [q, conn, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [heq]
    exact (hbase_sm α β).sub (ContDiffOn.sum fun s _ => (hmix_sm s α).mul (hconn_sm s β))
  have hq_sym : ∀ z ∈ U, (q z)ᵀ = q z := fun z hz => by
    have hb_sym : (h_base z)ᵀ = h_base z := by
      ext α β; simp [h_base, Matrix.transpose_apply]; exact S.g.symmetric _ _ _
    have hGinv_sym : ((G z)⁻¹)ᵀ = (G z)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hG_sym z hz]
    simp only [q, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      hb_sym, hGinv_sym, Matrix.mul_assoc]
  -- 2. Pullback bilinear identity at `planeToSlot z`
  have hpull : ∀ z ∈ U, ∀ u v : Slot → ℝ,
      S.g.form (σ z)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) u)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) =
      twistedBilinear q G conn z u v := by
    intro z hz u v
    have hG_inv_mul : G z * conn z = mix z := by
      simp only [conn, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hG_det_neg z hz).ne), Matrix.one_mul]
    have hq_add : q z + (conn z)ᵀ * G z * conn z = h_base z := by
      have h1 : (conn z)ᵀ * G z * conn z = (mix z)ᵀ * (G z)⁻¹ * mix z := by
        have hGinv_sym : ((G z)⁻¹)ᵀ = (G z)⁻¹ := by
          rw [Matrix.transpose_nonsing_inv, hG_sym z hz]
        calc (conn z)ᵀ * G z * conn z
            = (mix z)ᵀ * ((G z)⁻¹)ᵀ * (G z * conn z) := by
                simp only [conn, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (mix z)ᵀ * (G z)⁻¹ * mix z := by rw [hGinv_sym, hG_inv_mul]
      rw [h1]; simp [q]
    have hu_exp : u = ∑ a : Slot, u a • Bridges.slotBasis a := by
      funext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Bridges.slotBasis]
      rw [Finset.sum_eq_single s]
      · simp
      · intro a _ has; simp [Ne.symm has]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hv_exp : v = ∑ b : Slot, v b • Bridges.slotBasis b := by
      funext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Bridges.slotBasis]
      rw [Finset.sum_eq_single s]
      · simp
      · intro b _ hbs; simp [Ne.symm hbs]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hbasis : ∀ a b : Slot,
        S.g.form (σ z)
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) (Bridges.slotBasis a))
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) (Bridges.slotBasis b)) =
        twistedMetric q G conn z a b := by
      intro a b
      have hmem0 : (planeToSlot z (.inl 0), planeToSlot z (.inl 1)) ∈ U := by
        simpa [planeToSlot] using hz
      rcases a with α | r <;> rcases b with β | s
      · rw [mfderiv_invMap_inl_zero S hU hσ_sm hz α, mfderiv_invMap_inl_zero S hU hσ_sm hz β]
        simp only [twistedMetric, Matrix.fromBlocks_apply₁₁, hq_add, h_base, Matrix.of_apply]
      · rw [mfderiv_invMap_inl_zero S hU hσ_sm hz α,
            mfderiv_invMap_inr S hU hσ_sm hmem0 s, invMap_planeToSlot, S.g.symmetric]
        have htr : ((conn z)ᵀ * G z) α s = (G z * conn z) s α := by
          have := congrFun (congrFun (show ((conn z)ᵀ * G z)ᵀ = G z * conn z by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, hG_sym z hz]) s) α
          simpa [Matrix.transpose_apply] using this
        simp only [twistedMetric, Matrix.fromBlocks_apply₁₂, htr, hG_inv_mul, mix, Matrix.of_apply]
      · rw [mfderiv_invMap_inl_zero S hU hσ_sm hz β,
            mfderiv_invMap_inr S hU hσ_sm hmem0 r, invMap_planeToSlot]
        simp only [twistedMetric, Matrix.fromBlocks_apply₂₁, hG_inv_mul, mix, Matrix.of_apply]
      · rw [mfderiv_invMap_inr S hU hσ_sm hmem0 r, mfderiv_invMap_inr S hU hσ_sm hmem0 s,
            invMap_planeToSlot]
        fin_cases r <;> fin_cases s <;> rfl
    have hlin_u : S.g.form (σ z)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) u)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) =
        ∑ a : Slot, u a * S.g.form (σ z)
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) (Bridges.slotBasis a))
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) := by
      conv_lhs => rw [hu_exp]
      rw [map_sum, map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
    rw [hlin_u]
    unfold twistedBilinear
    refine Finset.sum_congr rfl fun a _ => ?_
    have hlin_v : S.g.form (σ z)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) (Bridges.slotBasis a))
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z) v) =
        ∑ b : Slot, v b * twistedMetric q G conn z a b := by
      conv_lhs => rw [hv_exp]
      rw [map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, hbasis a]
    rw [hlin_v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  -- 3. `IsPosDef2 (q z)` from Lorentzian signature
  have hq_pd : ∀ z ∈ U, WeylMap.IsPosDef2 (q z) := fun z hz =>
    isPosDef2_of_lorentzian_twisted S (hσ_reg z hz)
      (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (planeToSlot z)) (hσ_bij z hz)
      (q z) (conn z) (hq_sym z hz) (hpull z hz)
  -- 4. Flatness of `conn` via `exterior_circularity_fiveForm_zero` + `flat_connection_of_circularity_involutivity`
  have hflat : ∀ z ∈ U, ∀ r : Fin 3,
      partialP 0 (fun w => conn w r 1) z = partialP 1 (fun w => conn w r 0) z := by
    obtain ⟨D_M, hcM, htM, _, _⟩ := S.vacuum
    refine flat_connection_of_circularity_involutivity hU hq_sym
      (fun i j => (hG_sm i j).of_le (by simp)) hG_sym
      (fun z hz => (hG_det_neg z hz).ne)
      (fun r α => (hconn_sm r α).of_le (by simp)) ?_
    intro z hz i
    -- Locally invert `F := invMap S σ` around `x₀ := planeToSlot z` to relate `killingExtDeriv` to `2 * g(D_M K_i u, v)`
    let x₀ : Slot → ℝ := planeToSlot z
    have hΩo : IsOpen {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} :=
      hU.preimage ((continuous_apply (Sum.inl 0 : Slot)).prodMk (continuous_apply (Sum.inl 1 : Slot)))
    have hx₀Ω : x₀ ∈ {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} := by
      simpa [x₀, planeToSlot] using hz
    let cM := chartAt Coord5 (σ z)
    have hcM_mem : cM ∈ IsManifold.maximalAtlas IC₅ ∞ S.M := IsManifold.chart_mem_maximalAtlas (σ z)
    have hσc : σ z ∈ cM.source := mem_chart_source Coord5 (σ z)
    let fChart : (Slot → ℝ) → Coord5 := cM ∘ invMap S σ
    have hfChart_sm : ContDiffAt ℝ ∞ fChart x₀ := by
      have h1 := (invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)
      have h2 : ContMDiffAt IC₅ IC₅ ∞ (cM : S.M → Coord5) (invMap S σ x₀) := by
        rw [invMap_planeToSlot]; exact contMDiffAt_of_mem_maximalAtlas hcM_mem hσc
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp x₀ h1)
    have hfChart_bij : Function.Bijective (fderiv ℝ fChart x₀) := by
      have h1 := ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt IC₅ IC₅ (cM : S.M → Coord5) (invMap S σ x₀) := by
        rw [invMap_planeToSlot]
        exact (contMDiffAt_of_mem_maximalAtlas hcM_mem hσc).mdifferentiableAt (by simp)
      have hcm := mfderiv_comp x₀ h2 h1
      have hfd_eq : (fderiv ℝ fChart x₀ : (Slot → ℝ) → Coord5) =
          mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ fChart x₀ := by
        funext w; rw [mfderiv_eq_fderiv]; rfl
      rw [hfd_eq, hcm]
      have hc_bij : Function.Bijective (mfderiv IC₅ IC₅ (cM : S.M → Coord5) (invMap S σ x₀)) := by
        rw [invMap_planeToSlot]
        obtain ⟨J, hJ⟩ := AtlasConnection.mvfderiv_chart_isInvertible cM hcM_mem hσc
        have : mfderiv IC₅ IC₅ (cM : S.M → Coord5) (σ z) = J.toContinuousLinearMap := hJ.symm
        rw [this]; exact J.bijective
      exact hc_bij.comp (hσ_bij z hz)
    let Leq : (Slot → ℝ) ≃L[ℝ] Coord5 :=
      (LinearEquiv.ofBijective (fderiv ℝ fChart x₀).toLinearMap hfChart_bij).toContinuousLinearEquiv
    have hstr := hfChart_sm.hasStrictFDerivAt (by simp)
    have hstr' : HasStrictFDerivAt fChart (Leq : (Slot → ℝ) →L[ℝ] Coord5) x₀ := hstr
    let eLoc := hstr'.toOpenPartialHomeomorph fChart
    have hx₀e : x₀ ∈ eLoc.source := hstr'.mem_toOpenPartialHomeomorph_source
    have hfx₀ : fChart x₀ = cM (σ z) := by simp [fChart, x₀, invMap_planeToSlot]
    have he_inv_sm : ContDiffAt ℝ ∞ eLoc.symm (fChart x₀) := by
      have hsym_x₀ : eLoc.symm (fChart x₀) = x₀ := eLoc.left_inv hx₀e
      exact eLoc.contDiffAt_symm (hstr'.image_mem_toOpenPartialHomeomorph_target)
        (by rw [hsym_x₀]; exact hstr'.hasFDerivAt)
        (by rw [hsym_x₀]; exact hfChart_sm)
    -- Build smooth coordinate vector fields `U_a` on `S.M` around `σ z` via `cM` and `eLoc.symm`
    let invM : S.M → (Slot → ℝ) := eLoc.symm ∘ cM
    have hinvM_at : invM (σ z) = x₀ := by
      change eLoc.symm (cM (σ z)) = x₀
      rw [← hfx₀]; exact eLoc.left_inv hx₀e
    have hinvM_sm : ContMDiffAt IC₅ 𝓘(ℝ, Slot → ℝ) ∞ invM (σ z) := by
      have hc_at : ContMDiffAt IC₅ IC₅ ∞ (cM : S.M → Coord5) (σ z) :=
        contMDiffAt_of_mem_maximalAtlas hcM_mem hσc
      have he_at : ContMDiffAt IC₅ 𝓘(ℝ, Slot → ℝ) ∞ eLoc.symm (cM (σ z)) := by
        rw [← hfx₀]; exact contMDiffAt_iff_contDiffAt.mpr he_inv_sm
      exact he_at.comp (σ z) hc_at
    have hinvM_left : (invM ∘ invMap S σ) =ᶠ[𝓝 x₀] id := by
      filter_upwards [eLoc.open_source.mem_nhds hx₀e] with y hy
      exact eLoc.left_inv hy
    have hinvM_right : (invMap S σ ∘ invM) =ᶠ[𝓝 (σ z)] id := by
      have hc_cont : ContinuousAt (cM : S.M → Coord5) (σ z) :=
        cM.continuousOn.continuousAt (cM.open_source.mem_nhds hσc)
      have hpre1 : (cM : S.M → Coord5) ⁻¹' eLoc.target ∈ 𝓝 (σ z) :=
        hc_cont.preimage_mem_nhds (eLoc.open_target.mem_nhds (by
          rw [← hfx₀]; exact hstr'.image_mem_toOpenPartialHomeomorph_target))
      have hpre2 : (invMap S σ ∘ invM) ⁻¹' cM.source ∈ 𝓝 (σ z) := by
        have h1 : ContinuousAt (invMap S σ) x₀ :=
          ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)).continuousAt
        have h2 : ContinuousAt invM (σ z) := hinvM_sm.continuousAt
        have hcomp_c : ContinuousAt (invMap S σ ∘ invM) (σ z) := by
          rw [← hinvM_at] at h1; exact h1.comp h2
        apply hcomp_c.preimage_mem_nhds
        change cM.source ∈ 𝓝 (invMap S σ (invM (σ z)))
        rw [hinvM_at, invMap_planeToSlot]
        exact cM.open_source.mem_nhds hσc
      filter_upwards [cM.open_source.mem_nhds hσc, hpre1, hpre2] with p hpc hpt hpin
      have hce : cM (invMap S σ (invM p)) = cM p := eLoc.right_inv hpt
      exact cM.injOn hpin hpc hce
    have hinvM_deriv_inv : (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (σ z)).IsInvertible := by
      have hF_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ :=
        ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)).mdifferentiableAt (by simp)
      have hmk_inv : ∀ (p₁ : S.M) (hp₁ : invMap S σ x₀ = p₁)
          (hL_ev : (invM ∘ invMap S σ) =ᶠ[𝓝 x₀] id)
          (hR_ev : (invMap S σ ∘ invM) =ᶠ[𝓝 p₁] id)
          (hinv_md : MDifferentiableAt IC₅ 𝓘(ℝ, Slot → ℝ) invM p₁)
          (hinv_p₁ : invM p₁ = x₀),
          (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM p₁).IsInvertible := by
        intro p₁ hp₁ hL_ev hR_ev hinv_md hinv_p₁
        subst hp₁
        have hcomp1 : (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀)).comp
            (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀) =
            ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Slot → ℝ) x₀) := by
          rw [← mfderiv_comp x₀ hinv_md hF_md, Filter.EventuallyEq.mfderiv_eq hL_ev]; exact mfderiv_id
        have hcomp2 : ∀ (y₁ : Slot → ℝ) (hy₁ : invM (invMap S σ x₀) = y₁),
            (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y₁).comp
              (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀)) =
              ContinuousLinearMap.id ℝ (TangentSpace IC₅ (invMap S σ x₀)) := by
          intro y₁ hy₁
          subst hy₁
          have hF_md' : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ x₀)) := by
            rw [hinv_p₁]; exact hF_md
          rw [← mfderiv_comp (invMap S σ x₀) hF_md' hinv_md, Filter.EventuallyEq.mfderiv_eq hR_ev]
          exact mfderiv_id
        have hcomp2' := hcomp2 (invM (invMap S σ x₀)) rfl
        have hF_eq : ∀ (y₁ : Slot → ℝ) (hy₁ : invM (invMap S σ x₀) = y₁) (w : Slot → ℝ),
            mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y₁ w =
              mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ x₀)) w := by
          rintro _ rfl _; rfl
        refine ⟨{
          toFun := mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀)
          invFun := fun v => mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ v
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun w => by
            have h := congrArg (fun T => T w) hcomp2'
            simp only [ContinuousLinearMap.comp_apply] at h
            have h' : mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀
                (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀) w) =
                mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ x₀))
                  (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀) w) :=
              hF_eq x₀ hinv_p₁ _
            exact h'.trans h
          right_inv := fun w => by
            have h := congrArg (fun T => T w) hcomp1
            exact h
          continuous_toFun := (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ x₀)).continuous
          continuous_invFun := (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀).continuous }, rfl⟩
      exact hmk_inv (σ z) (invMap_planeToSlot S σ z) hinvM_left hinvM_right
        (hinvM_sm.mdifferentiableAt (by simp)) hinvM_at
    let Uf : (Slot → ℝ) → PseudoRiemannianMetric.TangentField IC₅ S.M := fun a =>
      VectorField.mpullback IC₅ 𝓘(ℝ, Slot → ℝ) invM (fun _ => a)
    have hUf_const_sm : ∀ a : Slot → ℝ,
        ContMDiffAt 𝓘(ℝ, Slot → ℝ) (𝓘(ℝ, Slot → ℝ)).tangent ∞
          (fun y : Slot → ℝ => (TotalSpace.mk' (Slot → ℝ) y (a : TangentSpace 𝓘(ℝ, Slot → ℝ) y) :
            TangentBundle 𝓘(ℝ, Slot → ℝ) (Slot → ℝ))) (invM (σ z)) := fun a => by
      rw [Bundle.contMDiffAt_section]
      have htriv : (fun y : Slot → ℝ => (trivializationAt (Slot → ℝ) (TangentSpace 𝓘(ℝ, Slot → ℝ))
          (invM (σ z)) (TotalSpace.mk' (Slot → ℝ) y (a : TangentSpace 𝓘(ℝ, Slot → ℝ) y) :
            TangentBundle 𝓘(ℝ, Slot → ℝ) (Slot → ℝ))).2) = fun _ => a := by
        funext y; simp
      rw [htriv]; exact contMDiffAt_const
    have hUf_md : ∀ a : Slot → ℝ, MDifferentiableAt IC₅ IC₅.tangent (T% (Uf a)) (σ z) := fun a =>
      (hUf_const_sm a).mdifferentiableAt (by simp)
        |>.mpullback_vectorField hinvM_sm hinvM_deriv_inv (by simp)
    have hUf_val : ∀ a : Slot → ℝ, ∀ᶠ y in 𝓝 x₀,
        Uf a (invMap S σ y) = mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y a := by
      intro a
      have hF_cont : ContinuousAt (invMap S σ) x₀ :=
        ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)).continuousAt
      have hpre_open : invMap S σ ⁻¹' (cM.source ∩ (cM : S.M → Coord5) ⁻¹' eLoc.target) ∈ 𝓝 x₀ := by
        apply hF_cont.preimage_mem_nhds
        have hc_cont : ContinuousAt (cM : S.M → Coord5) (σ z) :=
          cM.continuousOn.continuousAt (cM.open_source.mem_nhds hσc)
        rw [invMap_planeToSlot]
        exact inter_mem (cM.open_source.mem_nhds hσc)
          (hc_cont.preimage_mem_nhds (eLoc.open_target.mem_nhds (hfx₀ ▸ eLoc.map_source hx₀e)))
      have he_ev : ∀ᶠ w in 𝓝 (fChart x₀), ContDiffAt ℝ 1 eLoc.symm w :=
        (he_inv_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
      have hdiff_e_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ eLoc.symm (cM (invMap S σ y)) :=
        (hfChart_sm.continuousAt.eventually he_ev).mono fun y hy => hy.differentiableAt one_ne_zero
      filter_upwards [hΩo.mem_nhds hx₀Ω, eLoc.open_source.mem_nhds hx₀e, hpre_open, hdiff_e_ev] with
        y hyΩ hye ⟨hyc, hyt⟩ hy_e_diff
      have hinv_eq : (invM ∘ invMap S σ) =ᶠ[𝓝 y] id := by
        filter_upwards [eLoc.open_source.mem_nhds hye] with w hw
        exact eLoc.left_inv hw
      have hinv_y : invM (invMap S σ y) = y := eLoc.left_inv hye
      have hright_eq : (invMap S σ ∘ invM) =ᶠ[𝓝 (invMap S σ y)] id := by
        have hc_cont : ContinuousAt (cM : S.M → Coord5) (invMap S σ y) :=
          cM.continuousOn.continuousAt (cM.open_source.mem_nhds hyc)
        have hF_cont_y : ContinuousAt (invMap S σ) y :=
          ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hyΩ)).continuousAt
        have he_cont_y : ContinuousAt eLoc.symm (cM (invMap S σ y)) :=
          eLoc.continuousOn_invFun.continuousAt (eLoc.open_target.mem_nhds hyt)
        have hcomp_c : ContinuousAt (invMap S σ ∘ invM) (invMap S σ y) := by
          change ContinuousAt (invMap S σ ∘ (eLoc.symm ∘ cM)) (invMap S σ y)
          have h1 : ContinuousAt (eLoc.symm ∘ cM) (invMap S σ y) := he_cont_y.comp hc_cont
          rw [← hinv_y] at hF_cont_y; exact hF_cont_y.comp h1
        have hpre_cM : (invMap S σ ∘ invM) ⁻¹' cM.source ∈ 𝓝 (invMap S σ y) := by
          apply hcomp_c.preimage_mem_nhds
          change cM.source ∈ 𝓝 (invMap S σ (invM (invMap S σ y)))
          rw [hinv_y]; exact cM.open_source.mem_nhds hyc
        filter_upwards [cM.open_source.mem_nhds hyc,
          hc_cont.preimage_mem_nhds (eLoc.open_target.mem_nhds hyt), hpre_cM] with q hqc hqt hqin
        exact cM.injOn hqin hqc (eLoc.right_inv hqt)
      have hinv_md_y : MDifferentiableAt IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y) := by
        have hce : MDifferentiableAt IC₅ IC₅ (cM : S.M → Coord5) (invMap S σ y) :=
          (contMDiffAt_of_mem_maximalAtlas hcM_mem hyc).mdifferentiableAt (by simp)
        exact hy_e_diff.mdifferentiableAt.comp (invMap S σ y) hce
      have hF_md_y : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y :=
        ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hyΩ)).mdifferentiableAt (by simp)
      have hcomp1 : (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)).comp
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Slot → ℝ) y) := by
        rw [← mfderiv_comp y hinv_md_y hF_md_y, Filter.EventuallyEq.mfderiv_eq hinv_eq]; exact mfderiv_id
      have hcomp2' : (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ y))).comp
          (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)) =
          ContinuousLinearMap.id ℝ (TangentSpace IC₅ (invMap S σ y)) := by
        have hF_md' : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ y)) := by
          rw [hinv_y]; exact hF_md_y
        rw [← mfderiv_comp (invMap S σ y) hF_md' hinv_md_y, Filter.EventuallyEq.mfderiv_eq hright_eq]
        exact mfderiv_id
      have hF_eq_y : ∀ (y₁ : Slot → ℝ) (hy₁ : invM (invMap S σ y) = y₁) (w : Slot → ℝ),
          mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y₁ w =
            mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (invM (invMap S σ y)) w := by
        rintro _ rfl _; rfl
      have hA_inv : (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)).IsInvertible :=
        ⟨{ toFun := mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)
           invFun := fun v => mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y v
           map_add' := map_add _
           map_smul' := map_smul _
           left_inv := fun w => by
             have h := congrArg (fun T => T w) hcomp2'
             simp only [ContinuousLinearMap.comp_apply] at h
             exact (hF_eq_y y hinv_y _).trans h
           right_inv := fun w => by
             have h := congrArg (fun T => T w) hcomp1
             simp only [ContinuousLinearMap.comp_apply] at h
             exact h
           continuous_toFun := (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)).continuous
           continuous_invFun := (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y).continuous }, rfl⟩
      calc Uf a (invMap S σ y)
          = (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y)
              ((mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (invMap S σ y)) (Uf a (invMap S σ y))) := by
              have h := congrArg (fun T => T (Uf a (invMap S σ y))) hcomp2'
              simp only [ContinuousLinearMap.comp_apply] at h
              exact ((hF_eq_y y hinv_y _).trans h).symm
        _ = mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) y a := by
              congr 1; exact hA_inv.self_apply_inverse a
    -- Compare `killingExtDeriv G conn i z u v` with `2 * S.g.form (σ z) (D_M (K_i) (σ z) (dF u)) (dF v)`
    have hKext : ∀ u v : Slot → ℝ,
        killingExtDeriv G conn i z u v =
          2 * S.g.form (σ z)
            (D_M (killingFieldM S i) (σ z) (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ u))
            (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ v) := by
      intro u v
      have hUf_at : ∀ a : Slot → ℝ,
          Uf a (σ z) = mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ a := fun a => by
        have hself := (hUf_val a).self_of_nhds
        rwa [invMap_planeToSlot] at hself
      -- 1. `[Uf u, Uf v] (σ z) = 0` by pullback of constant vector fields along `invM`
      have hbr0 : VectorField.mlieBracket IC₅ (Uf u) (Uf v) (σ z) = 0 := by
        let _ : IsManifold IC₅ (minSmoothness ℝ 2) S.M := by
          simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold IC₅ 2 S.M)
        let _ : IsManifold 𝓘(ℝ, Slot → ℝ) (minSmoothness ℝ 2) (Slot → ℝ) := by
          simpa only [minSmoothness_of_isRCLikeNormedField] using
            (inferInstance : IsManifold 𝓘(ℝ, Slot → ℝ) 2 (Slot → ℝ))
        have hmd_c : ∀ a : Slot → ℝ,
            MDifferentiableAt 𝓘(ℝ, Slot → ℝ) (𝓘(ℝ, Slot → ℝ)).tangent
              (fun y : Slot → ℝ => (TotalSpace.mk' (Slot → ℝ) y (a : TangentSpace 𝓘(ℝ, Slot → ℝ) y) :
                TangentBundle 𝓘(ℝ, Slot → ℝ) (Slot → ℝ))) (invM (σ z)) := fun a =>
          (hUf_const_sm a).mdifferentiableAt (by simp)
        have hpb := VectorField.mpullback_mlieBracket (I := IC₅) (I' := 𝓘(ℝ, Slot → ℝ))
          (hmd_c u) (hmd_c v) hinvM_sm (by simp)
        have hconst_br : VectorField.mlieBracket 𝓘(ℝ, Slot → ℝ)
            (fun _ : Slot → ℝ => u) (fun _ : Slot → ℝ => v) (invM (σ z)) = 0 := by
          rw [← VectorField.mlieBracketWithin_univ,
              VectorField.mlieBracketWithin_eq_lieBracketWithin,
              VectorField.lieBracketWithin_univ]
          simp [VectorField.lieBracket]
        rw [← hpb]
        change (mfderiv IC₅ 𝓘(ℝ, Slot → ℝ) invM (σ z)).inverse
          (VectorField.mlieBracket 𝓘(ℝ, Slot → ℝ) (fun _ : Slot → ℝ => u) (fun _ : Slot → ℝ => v) (invM (σ z))) = 0
        rw [hconst_br, map_zero]
      -- 2. Torsion-free symmetry + Killing skew-symmetry
      have hD_comm : D_M (Uf v) (σ z) (Uf u (σ z)) = D_M (Uf u) (σ z) (Uf v (σ z)) := by
        have ht := D_M.torsion_eq_zero_iff.mp htM (hUf_md u) (hUf_md v)
        rw [hbr0] at ht
        exact sub_eq_zero.mp ht
      have hK_skew :
          S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf v (σ z))) (Uf u (σ z)) =
            - S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf u (σ z))) (Uf v (σ z)) := by
        have hmdK : ∀ q ∈ (Set.univ : Set S.M),
            MDifferentiableAt IC₅ IC₅.tangent (T% (killingFieldM S i)) q := fun q _ =>
          (killingFieldM_smooth S i q).mdifferentiableAt (by simp)
        have hdef := (S.g.toPseudoRiemannianMetric.isIntrinsicKillingOn_iff_deformation D_M hcM htM
          (killingFieldM S i) Set.univ hmdK).mp (killingFieldM_killing S i) (σ z) trivial
        have h0 := DFunLike.congr_fun (DFunLike.congr_fun hdef (Uf u (σ z))) (Uf v (σ z))
        change S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf u (σ z))) (Uf v (σ z)) +
          S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf v (σ z))) (Uf u (σ z)) = 0 at h0
        linarith
      -- 3. Metric compatibility relates `2 * g(D_M K_i (dF u), dF v)` to difference of directional derivatives
      have hmdKi : MDifferentiableAt IC₅ IC₅.tangent (T% (killingFieldM S i)) (σ z) :=
        (killingFieldM_smooth S i (σ z)).mdifferentiableAt (by simp)
      let rate (a b : Slot → ℝ) : ℝ :=
        mfderiv IC₅ 𝓘(ℝ, ℝ) (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b)) (σ z) (Uf a (σ z))
      have hc1 : rate u v =
          S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf u (σ z))) (Uf v (σ z)) +
          S.g.form (σ z) (D_M (Uf v) (σ z) (Uf u (σ z))) (killingFieldM S i (σ z)) :=
        hcM (σ z) (killingFieldM S i) (Uf v) hmdKi (hUf_md v) (Uf u (σ z))
      have hc2 : rate v u =
          S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf v (σ z))) (Uf u (σ z)) +
          S.g.form (σ z) (D_M (Uf u) (σ z) (Uf v (σ z))) (killingFieldM S i (σ z)) :=
        hcM (σ z) (killingFieldM S i) (Uf u) hmdKi (hUf_md u) (Uf v (σ z))
      have hdiff_rate : rate u v - rate v u =
          2 * S.g.form (σ z) (D_M (killingFieldM S i) (σ z) (Uf u (σ z))) (Uf v (σ z)) := by
        rw [hc1, hc2, hD_comm, hK_skew]; ring
      -- 4. Compute each directional derivative by pulling back along `invMap S σ` at `x₀`
      have hrate_eval : ∀ a b : Slot → ℝ, rate a b =
          (∑ α : Fin 2, ∑ β : Fin 2, partialP α (fun w => (G w * conn w) i β) z * a (.inl α) * b (.inl β)) +
          (∑ α : Fin 2, ∑ r : Fin 3, partialP α (fun w => G w i r) z * a (.inl α) * b (.inr r)) := by
        intro a b
        let fb : (Slot → ℝ) → ℝ := fun y => killingOneForm G conn i (y (.inl 0), y (.inl 1)) b
        have hev : (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b) ∘ invMap S σ) =ᶠ[𝓝 x₀] fb := by
          filter_upwards [hΩo.mem_nhds hx₀Ω, hUf_val b] with y hyΩ hyU
          simp only [Function.comp_apply, PseudoRiemannianMetric.pairField, hyU]
          rw [← mfderiv_invMap_inr S hU hσ_sm hyΩ i, invMap_metric_invariant S hU hσ_sm hyΩ,
              hpull (y (.inl 0), y (.inl 1)) hyΩ, twistedBilinear_killing_eq_oneForm]
        have hF_md0 : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ :=
          ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hx₀Ω)).mdifferentiableAt (by simp)
        have hpair_md : MDifferentiableAt IC₅ 𝓘(ℝ, ℝ)
            (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b)) (σ z) :=
          S.g.toPseudoRiemannianMetric.pairField_mdifferentiableAt (killingFieldM S i) (Uf b) (σ z) hmdKi (hUf_md b)
        have hcomp_mf :
            fderiv ℝ (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b) ∘ invMap S σ) x₀ a =
            rate a b := by
          have h := mfderiv_comp_apply (I := 𝓘(ℝ, Slot → ℝ)) (I' := IC₅) (I'' := 𝓘(ℝ, ℝ))
            (g := S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b))
            (f := invMap S σ) x₀ (by rw [invMap_planeToSlot]; exact hpair_md) hF_md0 a
          rw [mfderiv_eq_fderiv] at h
          have h1 : mfderiv IC₅ 𝓘(ℝ, ℝ)
              (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b)) (invMap S σ x₀)
              (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ a) =
            mfderiv IC₅ 𝓘(ℝ, ℝ)
              (S.g.toPseudoRiemannianMetric.pairField (killingFieldM S i) (Uf b)) (σ z)
              (Uf a (σ z)) := by
            have heq : invMap S σ x₀ = σ z := invMap_planeToSlot S σ z
            have hval : (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ a : Coord5) = (Uf a (σ z) : Coord5) :=
              (hUf_at a).symm
            generalize (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ a : Coord5) = v1 at hval ⊢
            generalize (Uf a (σ z) : Coord5) = v2 at hval ⊢
            subst hval
            rw [heq]
          exact h.trans h1
        rw [← hcomp_mf, hev.fderiv_eq]
        -- Compute `fderiv ℝ fb x₀ a` using the continuous linear projection `projP : (Slot → ℝ) →L[ℝ] Plane`
        let projP : (Slot → ℝ) →L[ℝ] Plane :=
          (ContinuousLinearMap.proj (R := ℝ) (.inl 0 : Slot)).prod
            (ContinuousLinearMap.proj (R := ℝ) (.inl 1 : Slot))
        have hproj_x₀ : projP x₀ = z := rfl
        have hproj_a : projP a = a (.inl 0) • WeylBlackLens.dir 0 + a (.inl 1) • WeylBlackLens.dir 1 := by
          ext <;> simp [projP, WeylBlackLens.dir]
        have hGC_diff : ∀ β : Fin 2, DifferentiableAt ℝ (fun w => (G w * conn w) i β) z := fun β => by
          have heq : (fun w => (G w * conn w) i β) = fun w => ∑ s : Fin 3, G w i s * conn w s β := by
            funext w; simp [Matrix.mul_apply]
          rw [heq]
          exact ((ContDiffOn.sum fun s _ => (hG_sm i s).mul (hconn_sm s β)).contDiffAt
            (hU.mem_nhds hz)).differentiableAt (by simp)
        have hG_diff : ∀ r : Fin 3, DifferentiableAt ℝ (fun w => G w i r) z := fun r =>
          ((hG_sm i r).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
        have hfd1 : HasFDerivAt
            (fun y : Slot → ℝ => ∑ β : Fin 2, (G (projP y) * conn (projP y)) i β * b (.inl β))
            (∑ β : Fin 2, (b (.inl β)) • ((fderiv ℝ (fun w => (G w * conn w) i β) z).comp projP)) x₀ := by
          refine HasFDerivAt.fun_sum fun β _ => ?_
          have hcomp1 : HasFDerivAt (fun w => (G w * conn w) i β)
              (fderiv ℝ (fun w => (G w * conn w) i β) z) (projP x₀) := by
            rw [hproj_x₀]; exact (hGC_diff β).hasFDerivAt
          have h1 := (hcomp1.comp x₀ projP.hasFDerivAt).mul_const (b (.inl β))
          simpa [smul_eq_mul, mul_comm] using h1
        have hfd2 : HasFDerivAt
            (fun y : Slot → ℝ => ∑ r : Fin 3, G (projP y) i r * b (.inr r))
            (∑ r : Fin 3, (b (.inr r)) • ((fderiv ℝ (fun w => G w i r) z).comp projP)) x₀ := by
          refine HasFDerivAt.fun_sum fun r _ => ?_
          have hcomp2 : HasFDerivAt (fun w => G w i r)
              (fderiv ℝ (fun w => G w i r) z) (projP x₀) := by
            rw [hproj_x₀]; exact (hG_diff r).hasFDerivAt
          have h1 := (hcomp2.comp x₀ projP.hasFDerivAt).mul_const (b (.inr r))
          simpa [smul_eq_mul, mul_comm] using h1
        have hfd_fb : HasFDerivAt fb
            ((∑ β : Fin 2, (b (.inl β)) • ((fderiv ℝ (fun w => (G w * conn w) i β) z).comp projP)) +
             (∑ r : Fin 3, (b (.inr r)) • ((fderiv ℝ (fun w => G w i r) z).comp projP))) x₀ :=
          hfd1.add hfd2
        rw [hfd_fb.fderiv]
        simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul, hproj_a, map_add, map_smul]
        simp only [Fin.sum_univ_two, Fin.sum_univ_three, partialP]
        ring
      rw [← hUf_at u, ← hUf_at v, ← hdiff_rate, hrate_eval u v, hrate_eval v u]
      unfold killingExtDeriv
      simp only [Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    -- Plug into `exterior_circularity_fiveForm_zero`!
    let w5 : Fin 5 → Slot → ℝ :=
      ![Bridges.slotBasis (.inr 0), Bridges.slotBasis (.inr 1), Bridges.slotBasis (.inr 2),
        horizontalLift conn 0 z, horizontalLift conn 1 z]
    have h5 := exterior_circularity_fiveForm_zero S D_M hcM htM i (hσ_reg z hz).1
      (fun k => mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ (w5 k))
    have hmatch :
        OrbitSpace.wedge5
          (fun x => twistedBilinear q G conn z (Bridges.slotBasis (.inr 0)) x)
          (fun x => twistedBilinear q G conn z (Bridges.slotBasis (.inr 1)) x)
          (fun x => twistedBilinear q G conn z (Bridges.slotBasis (.inr 2)) x)
          (killingExtDeriv G conn i z) w5 =
        2 * OrbitSpace.wedge5
          (fun u => S.g.form (σ z) (S.T (σ z)) u)
          (fun u => S.g.form (σ z) (S.Φ₁ (σ z)) u)
          (fun u => S.g.form (σ z) (S.Φ₂ (σ z)) u)
          (fun u w => S.g.form (σ z) (D_M (killingFieldM S i) (σ z) u) w)
          (fun k => mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ (w5 k)) := by
      unfold OrbitSpace.wedge5
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hKpair : ∀ r : Fin 3, ∀ v : Slot → ℝ,
          twistedBilinear q G conn z (Bridges.slotBasis (.inr r)) v =
            S.g.form (σ z) (killingFieldM S r (σ z))
              (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) x₀ v) := fun r v => by
        rw [← hpull z hz (Bridges.slotBasis (.inr r)) v,
            mfderiv_invMap_inr S hU hσ_sm hx₀Ω r, invMap_planeToSlot]
      dsimp only
      rw [hKpair 0, hKpair 1, hKpair 2, hKext]
      change _ = 2 * ((Equiv.Perm.sign τ : ℝ) *
        S.g.form (σ z) (killingFieldM S 0 (σ z)) _ *
        S.g.form (σ z) (killingFieldM S 1 (σ z)) _ *
        S.g.form (σ z) (killingFieldM S 2 (σ z)) _ *
        S.g.form (σ z) (D_M (killingFieldM S i) (σ z) _) _)
      ring
    rw [hmatch, h5, mul_zero]
  exact ⟨hG_sm, hconn_sm, hq_sm, hq_pd, hpull, hflat⟩

/-- `S.stationFlow s` pushes each Killing vector field `killingFieldM S r` forward to itself. -/
theorem killingFieldM_pushforward_station (S : SmoothVacuumBlackHoleExterior) (s : ℝ)
    (r : Fin 3) (p : S.M) :
    mfderiv IC₅ IC₅ (S.stationFlow s) p (killingFieldM S r p) =
      killingFieldM S r (S.stationFlow s p) := by
  let orb : ℝ → S.M → S.M :=
    match r with
    | 0 => fun u q => S.stationFlow u q
    | 1 => fun u q => S.axialFlow u 0 q
    | 2 => fun u q => S.axialFlow 0 u q
  have horb_sm : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun u => orb u q) (0 : ℝ) := fun q => by
    fin_cases r
    · exact (S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
    · exact (S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).mdifferentiable (by simp) _
    · exact (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).mdifferentiable (by simp) _
  have horb0 : orb 0 p = p := by
    fin_cases r
    · exact S.station_zero p
    · exact S.axial_zero p
    · exact S.axial_zero p
  have hcomm : S.stationFlow s ∘ (fun u => orb u p) = fun u => orb u (S.stationFlow s p) := by
    funext u; fin_cases r
    · simp only [Function.comp_apply, orb, ← S.station_add, add_comm]
    · simp only [Function.comp_apply, orb, S.flow_comm]
    · simp only [Function.comp_apply, orb, S.flow_comm]
  have hgen : ∀ q, mfderiv 𝓘(ℝ, ℝ) IC₅ (fun u => orb u q) (0 : ℝ) (1 : ℝ) = killingFieldM S r q := fun q => by
    fin_cases r
    · exact (S.T_gen q).symm
    · exact (S.Φ₁_gen q).symm
    · exact (S.Φ₂_gen q).symm
  have hcomp := mfderiv_comp_apply (g := S.stationFlow s) (f := fun u => orb u p) (0 : ℝ)
    ((stationFlow_contMDiff S s).mdifferentiable (by simp) _) (horb_sm p) (1 : ℝ)
  rw [hcomm, hgen (S.stationFlow s p)] at hcomp
  have haux : ∀ {q : S.M} (hq : q = p) (v : TangentSpace IC₅ q),
      HEq v (killingFieldM S r p) →
      mfderiv IC₅ IC₅ (S.stationFlow s) q v = killingFieldM S r (S.stationFlow s p) →
      mfderiv IC₅ IC₅ (S.stationFlow s) p (killingFieldM S r p) =
        killingFieldM S r (S.stationFlow s p) := by
    rintro _ rfl _ hv h; rw [← eq_of_heq hv]; exact h
  exact haux horb0 _ (heq_of_eq (hgen p)) hcomp.symm

/-- `S.axialFlow θ₁ θ₂` pushes each Killing vector field `killingFieldM S r` forward to itself. -/
theorem killingFieldM_pushforward_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ)
    (r : Fin 3) (p : S.M) :
    mfderiv IC₅ IC₅ (S.axialFlow θ₁ θ₂) p (killingFieldM S r p) =
      killingFieldM S r (S.axialFlow θ₁ θ₂ p) := by
  let orb : ℝ → S.M → S.M :=
    match r with
    | 0 => fun u q => S.stationFlow u q
    | 1 => fun u q => S.axialFlow u 0 q
    | 2 => fun u q => S.axialFlow 0 u q
  have horb_sm : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ) IC₅ (fun u => orb u q) (0 : ℝ) := fun q => by
    fin_cases r
    · exact (S.station_smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) _
    · exact (S.axial_smooth.comp ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)).mdifferentiable (by simp) _
    · exact (S.axial_smooth.comp ((contMDiff_const.prodMk contMDiff_id).prodMk contMDiff_const)).mdifferentiable (by simp) _
  have horb0 : orb 0 p = p := by
    fin_cases r
    · exact S.station_zero p
    · exact S.axial_zero p
    · exact S.axial_zero p
  have hcomm : S.axialFlow θ₁ θ₂ ∘ (fun u => orb u p) = fun u => orb u (S.axialFlow θ₁ θ₂ p) := by
    funext u; fin_cases r
    · simp only [Function.comp_apply, orb, ← S.flow_comm]
    · simp only [Function.comp_apply, orb, ← S.axial_add]; congr 1 <;> ring
    · simp only [Function.comp_apply, orb, ← S.axial_add]; congr 1 <;> ring
  have hgen : ∀ q, mfderiv 𝓘(ℝ, ℝ) IC₅ (fun u => orb u q) (0 : ℝ) (1 : ℝ) = killingFieldM S r q := fun q => by
    fin_cases r
    · exact (S.T_gen q).symm
    · exact (S.Φ₁_gen q).symm
    · exact (S.Φ₂_gen q).symm
  have hcomp := mfderiv_comp_apply (g := S.axialFlow θ₁ θ₂) (f := fun u => orb u p) (0 : ℝ)
    ((axialFlow_contMDiff S θ₁ θ₂).mdifferentiable (by simp) _) (horb_sm p) (1 : ℝ)
  rw [hcomm, hgen (S.axialFlow θ₁ θ₂ p)] at hcomp
  have haux : ∀ {q : S.M} (hq : q = p) (v : TangentSpace IC₅ q),
      HEq v (killingFieldM S r p) →
      mfderiv IC₅ IC₅ (S.axialFlow θ₁ θ₂) q v = killingFieldM S r (S.axialFlow θ₁ θ₂ p) →
      mfderiv IC₅ IC₅ (S.axialFlow θ₁ θ₂) p (killingFieldM S r p) =
        killingFieldM S r (S.axialFlow θ₁ θ₂ p) := by
    rintro _ rfl _ hv h; rw [← eq_of_heq hv]; exact h
  exact haux horb0 _ (heq_of_eq (hgen p)) hcomp.symm

/-- The `3×3` Killing Gram matrix `S.killingGram` is invariant under `S.stationFlow` and `S.axialFlow`. -/
theorem killingGram_station_axial (S : SmoothVacuumBlackHoleExterior) (s θ₁ θ₂ : ℝ) (p : S.M) :
    S.killingGram (S.stationFlow s (S.axialFlow θ₁ θ₂ p)) = S.killingGram p := by
  ext i j
  have hkm : ∀ (q : S.M) (r : Fin 3),
      ![S.T q, S.Φ₁ q, S.Φ₂ q] r = killingFieldM S r q := fun q r => by fin_cases r <;> rfl
  simp only [SmoothVacuumBlackHoleExterior.killingGram, Matrix.of_apply, hkm]
  rw [← killingFieldM_pushforward_station S s i, ← killingFieldM_pushforward_station S s j,
      S.station_isom,
      ← killingFieldM_pushforward_axial S θ₁ θ₂ i, ← killingFieldM_pushforward_axial S θ₁ θ₂ j,
      S.axial_isom]

/-- **Local Circular Block-Diagonal Splitting Theorem (Seam C1):**
On any open simply connected planar domain `U ⊆ Plane`, a smooth section `σ : Plane → S.M`
into `regularExterior S` whose orbit map `circularChartMap S σ` is a local diffeomorphism along
`planeToSlot z` (`z ∈ U`) can be gauge-shifted by a smooth `Φ : Plane → Fin 3 → ℝ` into a
smooth circular section `sec z = S.stationFlow (Φ z 0) (S.axialFlow (Φ z 1) (Φ z 2) (σ z))`
pulling back `S.g` along `circularChartMap S sec` directly to
`WeylMap.blockMetric q (fun w => S.killingGram (sec w))` with smooth positive-definite `q`. -/
theorem local_circular_splitting
    (S : SmoothVacuumBlackHoleExterior) {U : Set Plane} {σ : Plane → S.M}
    (hU : IsOpen U) (hSC : SimplyConnectedSpace U)
    (hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ σ U)
    (hσ_reg : ∀ z ∈ U, σ z ∈ regularExterior S)
    (hσ_bij : ∀ z ∈ U,
      Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (planeToSlot z))) :
    ∃ (Φ : Plane → Fin 3 → ℝ) (q : Plane → WeylMap.BaseMat),
      let sec : Plane → S.M := fun z =>
        S.stationFlow (Φ z 0) (S.axialFlow (Φ z 1) (Φ z 2) (σ z))
      (∀ r : Fin 3, ContDiffOn ℝ ∞ (fun z => Φ z r) U) ∧
      ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞ sec U ∧
      (∀ z ∈ U, sec z ∈ regularExterior S) ∧
      (∀ a b : Fin 2, ContDiffOn ℝ ∞ (fun z => q z a b) U) ∧
      (∀ z ∈ U, WeylMap.IsPosDef2 (q z)) ∧
      (∀ z ∈ U, ∀ (t θ₁ θ₂ : ℝ) (i j : Slot),
        let v : Slot → ℝ := fun s => match s with
          | .inl 0 => z.1 | .inl 1 => z.2 | .inr 0 => t | .inr 1 => θ₁ | .inr 2 => θ₂
        S.g.form (circularChartMap S sec v)
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v (Pi.single j 1)) =
        WeylMap.blockMetric q (fun w => S.killingGram (sec w)) z i j) ∧
      (∀ z ∈ U, ∀ (t θ₁ θ₂ : ℝ),
        let v : Slot → ℝ := fun s => match s with
          | .inl 0 => z.1 | .inl 1 => z.2 | .inr 0 => t | .inr 1 => θ₁ | .inr 2 => θ₂
        Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v)) := by
  let G : Plane → Matrix (Fin 3) (Fin 3) ℝ := fun z => S.killingGram (σ z)
  let mix : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun z =>
    Matrix.of fun r α => S.g.form (σ z) (killingFieldM S r (σ z))
      (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir α))
  let h_base : Plane → BaseMat := fun z =>
    Matrix.of fun α β => S.g.form (σ z)
      (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir α))
      (mfderiv 𝓘(ℝ, Plane) IC₅ σ z (WeylBlackLens.dir β))
  let conn : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun z => (G z)⁻¹ * mix z
  let q : Plane → BaseMat := fun z => h_base z - (mix z)ᵀ * (G z)⁻¹ * mix z
  obtain ⟨_, hconn_sm, hq_sm, hq_pd, hpull, hflat⟩ :=
    circularity_flat_connection_of_regular_section S hU hσ_sm hσ_reg hσ_bij
  obtain ⟨Φ, hΦ_sm, hΦ_d, hΦ_blk⟩ :=
    exists_orthogonal_splitting_gauge_simplyConnected_smooth q G conn hU hSC hconn_sm hflat
  -- Shared gauge diffeomorphism facts for `sec`
  let sec : Plane → S.M := fun w => S.stationFlow (Φ w 0) (S.axialFlow (Φ w 1) (Φ w 2) (σ w))
  let gauge : (Slot → ℝ) → (Slot → ℝ) := fun y s =>
    match s with | .inl α => y (.inl α) | .inr r => y (.inr r) + Φ (y (.inl 0), y (.inl 1)) r
  have hcomp_eq : circularChartMap S sec = circularChartMap S σ ∘ gauge := by
    funext y
    simp only [Function.comp_apply, circularChartMap, sec, gauge]
    rw [← S.flow_comm, ← S.station_add, ← S.axial_add]
  have hΩo : IsOpen {y : Slot → ℝ | (y (.inl 0), y (.inl 1)) ∈ U} :=
    hU.preimage ((continuous_apply (Sum.inl 0 : Slot)).prodMk (continuous_apply (Sum.inl 1 : Slot)))
  have hgauge_fd : ∀ {z : Plane} (hz : z ∈ U) (t θ₁ θ₂ : ℝ),
      let v : Slot → ℝ := fun s => match s with
        | .inl 0 => z.1 | .inl 1 => z.2 | .inr 0 => t | .inr 1 => θ₁ | .inr 2 => θ₂
      let D : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun r a => partialP a (fun w => Φ w r) z
      HasFDerivAt gauge (Matrix.mulVecLin (orthogonalGauge D)).toContinuousLinearMap v := by
    intro z hz t θ₁ θ₂ v D
    let L_gauge : (Slot → ℝ) →L[ℝ] (Slot → ℝ) :=
      (Matrix.mulVecLin (orthogonalGauge D)).toContinuousLinearMap
    have hL_pi : L_gauge =
        ContinuousLinearMap.pi (fun s => (ContinuousLinearMap.proj (R := ℝ) s).comp L_gauge) := by
      ext w s; rfl
    change HasFDerivAt gauge L_gauge v
    rw [hL_pi, hasFDerivAt_pi]
    intro s
    rcases s with α | r
    · have h1 := (ContinuousLinearMap.proj (R := ℝ) (Sum.inl α : Slot)).hasFDerivAt (x := v)
      have heq_clm : (ContinuousLinearMap.proj (R := ℝ) (Sum.inl α : Slot)).comp L_gauge =
          ContinuousLinearMap.proj (R := ℝ) (Sum.inl α : Slot) := by
        ext w
        simp only [L_gauge, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, orthogonalGauge, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply, Matrix.zero_apply,
          zero_mul, Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [heq_clm]
      exact h1
    · let projP : (Slot → ℝ) →L[ℝ] Plane :=
        (ContinuousLinearMap.proj (R := ℝ) (Sum.inl 0 : Slot)).prod
          (ContinuousLinearMap.proj (R := ℝ) (Sum.inl 1 : Slot))
      have hproj_v : projP v = z := rfl
      have hΦ_diff : DifferentiableAt ℝ (fun w => Φ w r) (projP v) := by
        rw [hproj_v]
        exact ((hΦ_sm r).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have h1 := (ContinuousLinearMap.proj (R := ℝ) (Sum.inr r : Slot)).hasFDerivAt (x := v)
      have h2 := hΦ_diff.hasFDerivAt.comp v projP.hasFDerivAt
      have heq_clm : (ContinuousLinearMap.proj (R := ℝ) (Sum.inr r : Slot)).comp L_gauge =
          ContinuousLinearMap.proj (R := ℝ) (Sum.inr r : Slot) +
            (fderiv ℝ (fun w => Φ w r) (projP v)).comp projP := by
        ext w
        have hpw : projP w = w (.inl 0) • WeylBlackLens.dir 0 + w (.inl 1) • WeylBlackLens.dir 1 := by
          ext <;> simp [projP, WeylBlackLens.dir]
        simp only [L_gauge, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, orthogonalGauge, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          _root_.add_apply, hpw, hproj_v, map_add, map_smul, smul_eq_mul,
          Fin.sum_univ_two, D, Matrix.of_apply, partialP]
        ring
      rw [heq_clm]
      exact h1.add h2
  refine ⟨Φ, q, hΦ_sm, ?_, ?_, hq_sm, hq_pd, ?_, ?_⟩
  · -- Smoothness of `sec` on `U`
    have hΦm : ∀ r : Fin 3, ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun z => Φ z r) U := fun r =>
      contMDiffOn_iff_contDiffOn.mpr (hΦ_sm r)
    have hax : ContMDiffOn 𝓘(ℝ, Plane) IC₅ ∞
        (fun z => S.axialFlow (Φ z 1) (Φ z 2) (σ z)) U :=
      S.axial_smooth.comp_contMDiffOn (((hΦm 1).prodMk (hΦm 2)).prodMk hσ_sm)
    exact S.station_smooth.comp_contMDiffOn ((hΦm 0).prodMk hax)
  · -- `sec z ∈ regularExterior S`
    intro z hz
    exact stationFlow_mem_regularExterior S (Φ z 0)
      (axialFlow_mem_regularExterior S (Φ z 1) (Φ z 2) (hσ_reg z hz))
  · -- Pullback metric equals `blockMetric q (S.killingGram ∘ sec)`
    intro z hz t θ₁ θ₂ i j v
    let D : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun r a => partialP a (fun w => Φ w r) z
    let L_gauge : (Slot → ℝ) →L[ℝ] (Slot → ℝ) :=
      (Matrix.mulVecLin (orthogonalGauge D)).toContinuousLinearMap
    have hfd : HasFDerivAt gauge L_gauge v := hgauge_fd hz t θ₁ θ₂
    have hgv_mem : (gauge v (.inl 0), gauge v (.inl 1)) ∈ U := by simpa [gauge, v] using hz
    have hF_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (gauge v) :=
      ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hgv_mem)).mdifferentiableAt (by simp)
    have hpush : ∀ k : Slot,
        mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v (Pi.single k 1) =
          mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (gauge v) (L_gauge (Bridges.slotBasis k)) := by
      intro k
      rw [hcomp_eq, mfderiv_comp_apply v hF_md hfd.differentiableAt.mdifferentiableAt]
      rw [mfderiv_eq_fderiv, hfd.fderiv]; rfl
    change S.g.form (circularChartMap S sec v)
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v (Pi.single j 1)) = _
    rw [hpush i, hpush j, hcomp_eq, Function.comp_apply]
    change S.g.form (invMap S σ (gauge v))
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (gauge v) (L_gauge (Bridges.slotBasis i)))
        (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (invMap S σ) (gauge v) (L_gauge (Bridges.slotBasis j))) = _
    rw [invMap_metric_invariant S hU hσ_sm hgv_mem]
    have hgv_z : (gauge v (.inl 0), gauge v (.inl 1)) = z := rfl
    rw [hgv_z, hpull z hz]
    have hG_eq : (fun w => S.killingGram (sec w)) = G := by
      funext w; exact killingGram_station_axial S (Φ w 0) (Φ w 1) (Φ w 2) (σ w)
    rw [hG_eq, ← hΦ_blk z hz]
    -- Expand `twistedBilinear q G conn z (M *ᵥ e_i) (M *ᵥ e_j) = (Mᵀ * T * M) i j`
    have hcol : ∀ k a : Slot, L_gauge (Bridges.slotBasis k) a = orthogonalGauge D a k := fun k a => by
      simp only [L_gauge, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Bridges.slotBasis, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold twistedBilinear
    simp_rw [hcol]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · -- Local diffeomorphism (`Bijective (mfderiv (circularChartMap S sec) v)`)
    intro z hz t θ₁ θ₂ v
    let D : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun r a => partialP a (fun w => Φ w r) z
    let L_gauge : (Slot → ℝ) →L[ℝ] (Slot → ℝ) :=
      (Matrix.mulVecLin (orthogonalGauge D)).toContinuousLinearMap
    have hfd : HasFDerivAt gauge L_gauge v := hgauge_fd hz t θ₁ θ₂
    have hL_bij : Function.Bijective L_gauge := by
      have hinv : orthogonalGauge (-D) * orthogonalGauge D = 1 := by
        unfold orthogonalGauge; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      have hinv2 : orthogonalGauge D * orthogonalGauge (-D) = 1 := by
        unfold orthogonalGauge; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
      refine ⟨fun x y hxy => ?_, fun y => ⟨orthogonalGauge (-D) *ᵥ y, ?_⟩⟩
      · calc x = (1 : Matrix Slot Slot ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
          _ = (orthogonalGauge (-D) * orthogonalGauge D) *ᵥ x := by rw [hinv]
          _ = orthogonalGauge (-D) *ᵥ (L_gauge x) := by rw [← Matrix.mulVec_mulVec]; rfl
          _ = orthogonalGauge (-D) *ᵥ (L_gauge y) := by rw [hxy]
          _ = (orthogonalGauge (-D) * orthogonalGauge D) *ᵥ y := by
                change orthogonalGauge (-D) *ᵥ (orthogonalGauge D *ᵥ y) = _
                rw [Matrix.mulVec_mulVec]
          _ = (1 : Matrix Slot Slot ℝ) *ᵥ y := by rw [hinv]
          _ = y := Matrix.one_mulVec y
      · change orthogonalGauge D *ᵥ (orthogonalGauge (-D) *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, hinv2, Matrix.one_mulVec]
    -- `mfderiv (circularChartMap S σ) (gauge v)` is bijective by translation equivariance
    have hgv_mem : (gauge v (.inl 0), gauge v (.inl 1)) ∈ U := by simpa [gauge, v] using hz
    have hF_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (gauge v) :=
      ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds hgv_mem)).mdifferentiableAt (by simp)
    have hF_bij : Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (gauge v)) := by
      let Φ_fl : S.M → S.M := fun p => S.stationFlow (gauge v (.inr 0)) (S.axialFlow (gauge v (.inr 1)) (gauge v (.inr 2)) p)
      let Φ_inv : S.M → S.M := fun p => S.axialFlow (-gauge v (.inr 1)) (-gauge v (.inr 2)) (S.stationFlow (-gauge v (.inr 0)) p)
      have hΦ_sm : ContMDiff IC₅ IC₅ ∞ Φ_fl :=
        (stationFlow_contMDiff S _).comp (axialFlow_contMDiff S _ _)
      have hΦi_sm : ContMDiff IC₅ IC₅ ∞ Φ_inv :=
        (axialFlow_contMDiff S _ _).comp (stationFlow_contMDiff S _)
      have hΦ_li : Φ_inv ∘ Φ_fl = id := by
        funext p; simp only [Function.comp_apply, id_eq, Φ_inv, Φ_fl, ← S.station_add,
          neg_add_cancel, S.station_zero, ← S.axial_add, S.axial_zero]
      have hΦ_ri : Φ_fl ∘ Φ_inv = id := by
        funext p; simp only [Function.comp_apply, id_eq, Φ_inv, Φ_fl, S.flow_comm,
          ← S.station_add, add_neg_cancel, S.station_zero, ← S.axial_add, S.axial_zero]
      have hΦ_bij : ∀ p, Function.Bijective (mfderiv IC₅ IC₅ Φ_fl p) := fun p => by
        have h1 := mfderiv_comp p (hΦi_sm.mdifferentiable (by simp) _) (hΦ_sm.mdifferentiable (by simp) _)
        rw [hΦ_li, mfderiv_id] at h1
        have hinj : Function.Injective (mfderiv IC₅ IC₅ Φ_fl p) := fun u₁ u₂ hu => by
          have hu1 : u₁ = mfderiv IC₅ IC₅ Φ_inv (Φ_fl p) (mfderiv IC₅ IC₅ Φ_fl p u₁) :=
            congrArg (fun T => T u₁) h1
          have hu2 : u₂ = mfderiv IC₅ IC₅ Φ_inv (Φ_fl p) (mfderiv IC₅ IC₅ Φ_fl p u₂) :=
            congrArg (fun T => T u₂) h1
          rw [hu1, hu2, hu]
        have hsurj : Function.Surjective (mfderiv IC₅ IC₅ Φ_fl p) :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (f := (mfderiv IC₅ IC₅ Φ_fl p).toLinearMap) rfl).mp hinj
        exact ⟨hinj, hsurj⟩
      let shift : (Slot → ℝ) → (Slot → ℝ) := fun y s =>
        match s with | .inl α => y (.inl α) | .inr r => y (.inr r) + gauge v (.inr r)
      have hshift_fd : HasFDerivAt shift (ContinuousLinearMap.id ℝ (Slot → ℝ)) (planeToSlot z) := by
        have heq : shift = fun y => y + fun s => match s with | .inl _ => 0 | .inr r => gauge v (.inr r) := by
          funext y s; rcases s with α | r <;> simp [shift]
        rw [heq]; exact (hasFDerivAt_id (planeToSlot z)).add_const _
      have hshift0 : shift (planeToSlot z) = gauge v := by
        funext s; rcases s with α | r
        · fin_cases α <;> rfl
        · simp [shift, planeToSlot]
      have hsh_comm : circularChartMap S σ ∘ shift = Φ_fl ∘ circularChartMap S σ := by
        funext y; simp only [Function.comp_apply, circularChartMap, shift, Φ_fl]
        rw [← S.flow_comm, ← S.station_add, ← S.axial_add, add_comm (y (.inr 0)),
            add_comm (y (.inr 1)), add_comm (y (.inr 2))]
      have hF0_md : MDifferentiableAt 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (planeToSlot z) :=
        ((invMap_contMDiffOn S hσ_sm).contMDiffAt (hΩo.mem_nhds (by simpa [planeToSlot] using hz))).mdifferentiableAt (by simp)
      have h12 : (fun w : Slot → ℝ =>
          mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (shift (planeToSlot z)) w) =
          (fun w : Slot → ℝ =>
            mfderiv IC₅ IC₅ Φ_fl (circularChartMap S σ (planeToSlot z))
              (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (planeToSlot z) w)) := by
        funext w
        have h1 := mfderiv_comp_apply (g := circularChartMap S σ) (f := shift) (planeToSlot z)
          (by rwa [hshift0]) hshift_fd.differentiableAt.mdifferentiableAt w
        have h2 := mfderiv_comp_apply (g := Φ_fl) (f := circularChartMap S σ) (planeToSlot z)
          (hΦ_sm.mdifferentiable (by simp) _) hF0_md w
        have hshw : mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Slot → ℝ) shift (planeToSlot z) w = w := by
          rw [mfderiv_eq_fderiv, hshift_fd.fderiv]; rfl
        rw [hshw] at h1
        rw [← h1, hsh_comm, h2]
      have haux : ∀ {y : Slot → ℝ} (hy : y = gauge v),
          Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) y) →
          Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (gauge v)) := by
        rintro _ rfl h; exact h
      apply haux hshift0
      change Function.Bijective (fun w : Slot → ℝ =>
        mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S σ) (shift (planeToSlot z)) w)
      rw [h12]
      exact (hΦ_bij _).comp (hσ_bij z hz)
    change Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) IC₅ (circularChartMap S sec) v)
    rw [hcomp_eq, mfderiv_comp v hF_md hfd.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hfd.fderiv]
    exact hF_bij.comp hL_bij

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
