/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportOrdinary5

@[expose] public noncomputable section

open Finset Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive IKTransportExpr5

/-- Smoothness of the six actual IK unknowns, before and after the
scalar radial weights. -/
theorem nativeIKTransportUnknown_smooth5 {n : ℕ} (q : IKTransportEquation5 n)
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z L : VecField5} {A : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (hA : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A z μ ν) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0) (r : Vec5→ℝ) (hr : ContDiffOn ℝ ∞ r U)
    (k : Fin 5) (i : Fin n→Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>scaleIKTransportData5 (r z) (nativeIKTransportData5 g Z L A z) q.tag k i) U := by
  have hZc := smoothComponent5 hZ
  have hΓ := contDiffOn_christoffel5 hOpen hg hdet
  have hπ (p q : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric5 Z g z p q) U := by
    unfold lieDerivMetric5
    exact ((ContDiffOn.sum fun s _ => (hZc s).mul (contDiffOn_pderiv5_of_isOpen hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZc s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZc s) q))
  have hB (s d : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformB5 g Z A z s d) U := by
    unfold ikDeformB5
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (contDiffOn_matrix5_inv hg hdet s τ).mul ((hπ d τ).add (hA d τ)))
  have hcovSym2 : ∀ {S : Sym2Field5},
      (∀ p q : Fin 5, ContDiffOn ℝ ∞ (fun z => S z p q) U) →
      ∀ a p q : Fin 5, ContDiffOn ℝ ∞ (fun z => covDerivSym2_5 g S z a p q) U := by
    intro S hS a p q
    unfold covDerivSym2_5
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hS p q) a).sub
      (ContDiffOn.sum fun lam _ => (hΓ lam a p).mul (hS lam q))).sub
      (ContDiffOn.sum fun lam _ => (hΓ lam a q).mul (hS p lam))
  have hP (s d a : Fin 5) : ContDiffOn ℝ ∞ (fun z=>ikCurlP5 g Z A z s d a) U := by
    unfold ikCurlP5
    exact ContDiffOn.sum fun τ _ => (contDiffOn_matrix5_inv hg hdet s τ).mul
      (((hcovSym2 hπ d τ a).sub (hcovSym2 hπ τ d a)).sub (hcovSym2 hA a d τ))
  have hdB (a s d : Fin 5) : ContDiffOn ℝ ∞ (fun z=>covDeriv11_5 g (ikDeformB5 g Z A) z a s d) U := by
    unfold covDeriv11_5
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hB s d) a).add
      (ContDiffOn.sum fun lam _=> (hΓ s a lam).mul (hB lam d))).sub
      (ContDiffOn.sum fun lam _=> (hΓ lam a d).mul (hB s lam))
  have hdP (a s d b : Fin 5) : ContDiffOn ℝ ∞ (fun z=>covDeriv12_5 g (ikCurlP5 g Z A) z a s d b) U := by
    unfold covDeriv12_5
    exact (((contDiffOn_pderiv5_of_isOpen hOpen (hP s d b) a).add
      (ContDiffOn.sum fun lam _=> (hΓ s a lam).mul (hP lam d b))).sub
      (ContDiffOn.sum fun lam _=> (hΓ lam a d).mul (hP s lam b))).sub
      (ContDiffOn.sum fun lam _=> (hΓ lam a b).mul (hP s d lam))
  obtain ⟨hBd,hdBd⟩ := nativeIKTransport_weighted_smooth5 hOpen hg hZ hL hA hdet
  change ContDiffOn ℝ ∞ (fun z=>(r z)^(ikTransportFieldWeight5 q.tag) *
    nativeIKTransportData5 g Z L A z q.tag k i) U
  apply (hr.pow _).mul
  cases q with
  | B => exact hB k (i 0)
  | Bd => exact hBd k i
  | P => exact hP k (i 0) (i 1)
  | dB => exact hdB (i 0) k (i 1)
  | dBd => exact hdBd k i
  | dP => exact hdP (i 0) k (i 1) (i 2)

/-- The ordinary directional derivative of each actual weighted
IK frame component, with the exact connection correction removed. -/
theorem nativeIKTransport_ordinary_eq5
    {n : ℕ} (q : IKTransportEquation5 n) {F : Sym2Field5} (r : Vec5→ℝ)
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z L : VecField5} {A : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (hA : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL_geod : ∀ z ∈ U, covDerivVec5 g L L z = 0)
    (hL_gauge : ∀ z ∈ U, ∀ β : Fin 5, ∑ μ : Fin 5, L z μ * lieDerivMetric5 Z g z μ β = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 5,
      ∑ μ : Fin 5, L z μ * covDerivSym2_5 g A z μ ν τ =
        (∑ μ : Fin 5, covDerivVec10_5 g L z τ μ * lieDerivMetric5 Z g z ν μ) -
        (∑ μ : Fin 5, covDerivVec10_5 g L z ν μ * lieDerivMetric5 Z g z τ μ))
    {x : Vec5} (hx : x ∈ U)
    (hr : ContDiffOn ℝ ∞ r U)
    (hF : ∀ a b,ContDiffOn ℝ ∞ (fun z=>F z a b) U)
    (hdF : ∀ z∈U,(F z).det≠0) (k : Fin 5) (i : Fin n→Fin 5) :
    nativeIKOrdinaryDerivative5 q g Z L A F r x k i =
      ikTransportOrdinaryRHS5 q
        (scaleIKTransportData5 (r x) (transformIKTransportData5 (F x)
          (nativeIKTransportData5 g Z L A x))) (nativeIKRadialRate5 L r x)
        (movingFrameConnection5 g F x) k i := by
  have hEq := nativeIKTransport_frame_eq5 q (F x) (hdF x hx) r hOpen
    hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode hx
    ((hr.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)) k i
  have hMove := nativeIKMovingTransport_eq5 hOpen g L r hF hdF
    (nativeIKTransportUnknown_smooth5 q hOpen hg hZ hL hA hdet r hr) hx k i
  rw [hEq] at hMove
  let d : IKTransportData5 := scaleIKTransportData5 (r x) (transformIKTransportData5 (F x) (nativeIKTransportData5 g Z L A x))
  change eval d (q.rhs (nativeIKRadialRate5 L r x)) k i =
    nativeIKOrdinaryDerivative5 q g Z L A F r x k i +
      ∑ a : Fin 5,nativeIKMovingDirection5 F L r x a *
        frameSlotAction5 (movingFrameConnection5 g F x a) (nativeIKFrameUnknown5 q g Z L A F r x) k i at hMove
  have hY : nativeIKFrameUnknown5 q g Z L A F r x=d q.tag := by
    funext k i
    exact nativeIKFrameUnknown_eq_data5 q g Z L A F r x k i
  simp only [hY,nativeIKMovingDirection_eq_data5 F g Z L A r x] at hMove
  change _ = ikTransportOrdinaryRHS5 q d _ _ _ _
  unfold ikTransportOrdinaryRHS5
  linarith only [hMove]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
