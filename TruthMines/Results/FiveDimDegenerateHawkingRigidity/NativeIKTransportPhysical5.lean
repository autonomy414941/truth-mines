/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportSource5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportWeighted5

@[expose] public noncomputable section

open Finset Matrix Set
open scoped BigOperators ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive IKTransportExpr5

/-- Genuine derivative of a scalar multiple of a mixed tensor, with
one additional lower derivative slot. -/
theorem nativeIKTensorDerivative_mulScalar5 {n : ℕ} (g : Sym2Field5)
    (r : Vec5 → ℝ) (T : Vec5 → IKTensor5 n) (x : Vec5)
    (hr : DifferentiableAt ℝ r x)
    (hT : ∀ k i, DifferentiableAt ℝ (fun z => T z k i) x)
    (k : Fin 5) (i : Fin (n+1) → Fin 5) :
    nativeTensorDerivative5 g (fun z s j => r z * T z s j) x k i =
      pderiv5 (i 0) r x * T x k (Fin.tail i) +
        r x * nativeTensorDerivative5 g T x k i := by
  unfold nativeTensorDerivative5 coordinateCovariant covariantSlot
  rw [← show pderiv5 = Coordinate.partialAlong basisVec5 from rfl]
  dsimp only
  rw [pderiv5_mul hr (hT k (Fin.tail i))]
  have hUpper :
      (∑ s : Fin 5, Coordinate.christoffel pderiv5 g x k (i 0) s *
        (r x * T x s (Fin.tail i))) =
        r x * ∑ s : Fin 5, Coordinate.christoffel pderiv5 g x k (i 0) s *
          T x s (Fin.tail i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hLower :
      (∑ t : Fin n, ∑ s : Fin 5,
        Coordinate.christoffel pderiv5 g x s (i 0) (Fin.tail i t) *
          (r x * T x k (Function.update (Fin.tail i) t s))) =
        r x * ∑ t : Fin n, ∑ s : Fin 5,
          Coordinate.christoffel pderiv5 g x s (i 0) (Fin.tail i t) *
            T x k (Function.update (Fin.tail i) t s) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hUpper,hLower]
  ring

/-- L(r) in the true chart, not an introduced free radial coefficient. -/
def nativeIKRadialRate5 (L : VecField5) (r : Vec5 → ℝ) (x : Vec5) : ℝ :=
  ∑ a : Fin 5, L x a * pderiv5 a r x

theorem nativeIKTransportDerivative_mulScalar5 {n : ℕ} (g : Sym2Field5)
    (L : VecField5) (r : Vec5 → ℝ) (T : Vec5 → IKTensor5 n) (x : Vec5)
    (hr : DifferentiableAt ℝ r x)
    (hT : ∀ k i, DifferentiableAt ℝ (fun z => T z k i) x)
    (k : Fin 5) (i : Fin n → Fin 5) :
    nativeIKTransportDerivative5 g L x n (fun z s j => r z*T z s j) k i =
      nativeIKRadialRate5 L r x * T x k i +
      r x * nativeIKTransportDerivative5 g L x n T k i := by
  unfold nativeIKTransportDerivative5 nativeIKRadialRate5
  calc
    _ = ∑ a : Fin 5, ((L x a*pderiv5 a r x)*T x k i +
           r x*(L x a*nativeTensorDerivative5 g T x k (Fin.cons a i))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [nativeIKTensorDerivative_mulScalar5 g r T x hr hT]
      simp only [Fin.cons_zero, Fin.tail_cons]
      ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

/-- The two radially weighted fields are actually smooth as a
consequence of smooth metric and IK data. -/
theorem nativeIKTransport_weighted_smooth5
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z L : VecField5} {A : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L U)
    (hA : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A z μ ν) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0) :
    (∀ k i, ContDiffOn ℝ (⊤ : ℕ∞) (fun z =>
      nativeIKTransportData5 g Z L A z .Bd k i) U) ∧
    (∀ k i, ContDiffOn ℝ (⊤ : ℕ∞) (fun z =>
      nativeIKTransportData5 g Z L A z .dBd k i) U) := by
  have hZc := smoothComponent5 hZ
  have hLc := smoothComponent5 hL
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
  have hderiv (T : Vec5 → Fin 5 → Fin 5 → ℝ)
      (hT : ∀ s d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>T z s d) U)
      (a s d : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>covDeriv11_5 g T z a s d) U := by
    unfold covDeriv11_5
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hT s d) a).add
      (ContDiffOn.sum fun lam _ => (hΓ s a lam).mul (hT lam d))).sub
      (ContDiffOn.sum fun lam _ => (hΓ lam a d).mul (hT s lam))
  have hBd (s d : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z=>ikDeformBdot5 g Z L A z s d) U :=
    ContDiffOn.sum fun μ _ => (hLc μ).mul (hderiv _ hB μ s d)
  exact ⟨fun k i=>hBd k (i 0),fun k i=>hderiv _ hBd (i 0) k (i 1)⟩

/-- Actual scaled six-equation IK transport system in every invertible
moving frame. This is the physical covariant equation for the weighted
fields (B,rBdot,P,∇B,r∇Bdot,∇P), not just a bound on a formal RHS. -/
theorem nativeIKTransport_frame_eq5
    {n : ℕ} (q : IKTransportEquation5 n)
    (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (r : Vec5 → ℝ)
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
    (hr : DifferentiableAt ℝ r x) (k : Fin 5) (i : Fin n → Fin 5) :
    frameTensor F (fun s j => r x * nativeIKTransportDerivative5 g L x n
      (fun z => scaleIKTransportData5 (r z) (nativeIKTransportData5 g Z L A z) q.tag) s j) k i =
      eval (scaleIKTransportData5 (r x) (transformIKTransportData5 F
        (nativeIKTransportData5 g Z L A x))) (q.rhs (nativeIKRadialRate5 L r x)) k i := by
  have he : nativeIKTransportDerivative5 g L x n
      (fun z => nativeIKTransportData5 g Z L A z q.tag) =
      eval (nativeIKTransportData5 g Z L A x) q.core := by
    cases q with
    | B => exact nativeIKTransport_B_eq5 g Z L A x
    | Bd => exact nativeIKTransport_Bd_eq5 hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode hx
    | P => exact nativeIKTransport_P_eq5 hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode hx
    | dB => exact nativeIKTransport_dB_eq5 hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode hx
    | dBd => exact nativeIKTransport_dBd_eq5 hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode hx
    | dP => exact nativeIKTransport_dP_eq5 hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode hx
  have hw : ikTransportFieldWeight5 q.tag = 0 ∨ ikTransportFieldWeight5 q.tag = 1 := by
    cases q <;> simp [IKTransportEquation5.tag, ikTransportFieldWeight5]
  have hf : (fun s j => r x * nativeIKTransportDerivative5 g L x n
      (fun z => scaleIKTransportData5 (r z) (nativeIKTransportData5 g Z L A z) q.tag) s j) =
      (fun s j => (r x)^(ikTransportFieldWeight5 q.tag+1) *
        eval (nativeIKTransportData5 g Z L A x) q.core s j +
        if ikTransportFieldWeight5 q.tag=1 then nativeIKRadialRate5 L r x * r x *
          nativeIKTransportData5 g Z L A x q.tag s j else 0) := by
    funext s j
    rcases hw with hw | hw
    · have hT : (fun z => scaleIKTransportData5 (r z) (nativeIKTransportData5 g Z L A z) q.tag) =
          fun z => nativeIKTransportData5 g Z L A z q.tag := by
        funext z s j
        simp [scaleIKTransportData5,hw]
      rw [hT,he]
      simp [hw]
    · obtain ⟨hBd,hdBd⟩ := nativeIKTransport_weighted_smooth5 hOpen hg hZ hL hA hdet
      have hs : ∀ s j, DifferentiableAt ℝ
          (fun z => nativeIKTransportData5 g Z L A z q.tag s j) x := by
        cases q with
        | Bd => exact fun k i=>((hBd k i).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
        | dBd => exact fun k i=>((hdBd k i).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
        | B | P | dB | dP => simp [IKTransportEquation5.tag,ikTransportFieldWeight5] at hw
      have hT : (fun z => scaleIKTransportData5 (r z) (nativeIKTransportData5 g Z L A z) q.tag) =
          fun z s j => r z * nativeIKTransportData5 g Z L A z q.tag s j := by
        funext z s j
        simp [scaleIKTransportData5,hw]
      rw [hT,nativeIKTransportDerivative_mulScalar5 g L r _ x hr hs, he]
      simp only [hw,ite_true]
      ring
  rw [hf]
  exact q.rhs_frame (r x) (nativeIKRadialRate5 L r x) F hF _ k i

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
