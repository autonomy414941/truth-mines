/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportFormulas5

@[expose] public noncomputable section

open Finset Matrix Set
open TruthMines.Core.Geometry.Lorentzian
open scoped BigOperators ContDiff

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive IKTransportExpr5

/-- Unweighted radial directional covariant derivative on the actual field
represented by a tag of the IK transport hierarchy. -/
def nativeIKTransportDerivative5 (g : Sym2Field5) (L : VecField5)
    (x : Vec5) (n : ℕ) (T : Vec5 → IKTensor5 n) : IKTensor5 n :=
  fun k i => ∑ a : Fin 5, L x a * nativeTensorDerivative5 g T x k (Fin.cons a i)

private theorem nativeIKDerivative11_eq5 (g : Sym2Field5)
    (T : Vec5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (k : Fin 5) (i : Fin 2 → Fin 5) :
    nativeTensorDerivative5 g (fun z s j => T z s (j 0)) x k i =
      covDeriv11_5 g T x (i 0) k (i 1) := by
  unfold nativeTensorDerivative5 coordinateCovariant covariantSlot covDeriv11_5
  rw [Fin.sum_univ_one]
  simp [Fin.tail, Function.update, pderiv5, christoffel5]
  rw [show pderiv5 = Coordinate.partialAlong basisVec5 from rfl]

private theorem nativeIKDerivative12_eq5 (g : Sym2Field5)
    (T : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (k : Fin 5) (i : Fin 3 → Fin 5) :
    nativeTensorDerivative5 g (fun z s j => T z s (j 0) (j 1)) x k i =
      covDeriv12_5 g T x (i 0) k (i 1) (i 2) := by
  unfold nativeTensorDerivative5 coordinateCovariant covariantSlot covDeriv12_5
  rw [Fin.sum_univ_two]
  simp [Fin.tail, Function.update, pderiv5, christoffel5]
  rw [show pderiv5 = Coordinate.partialAlong basisVec5 from rfl]
  ring

private theorem nativeIKDerivative13_eq5 (g : Sym2Field5)
    (T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (k : Fin 5) (i : Fin 4 → Fin 5) :
    nativeTensorDerivative5 g (fun z s j => T z s (j 0) (j 1) (j 2)) x k i =
      covDeriv13_5 g T x (i 0) k (i 1) (i 2) (i 3) := by
  unfold nativeTensorDerivative5 coordinateCovariant covariantSlot covDeriv13_5
  rw [Fin.sum_univ_three]
  simp [Fin.tail, Function.update, pderiv5, christoffel5]
  rw [show pderiv5 = Coordinate.partialAlong basisVec5 from rfl]
  ring

private theorem tr_cons1_5 {a : Fin 5} (i : Fin 1 → Fin 5) : @Fin.cons 1 (fun _ => Fin 5) a i 1 = i 0 := rfl
private theorem tr_cons12_5 {a : Fin 5} (i : Fin 2 → Fin 5) : @Fin.cons 2 (fun _ => Fin 5) a i 1 = i 0 := rfl
private theorem tr_cons22_5 {a : Fin 5} (i : Fin 2 → Fin 5) : @Fin.cons 2 (fun _ => Fin 5) a i 2 = i 1 := rfl
private theorem tr_cons13_5 {a : Fin 5} (i : Fin 3 → Fin 5) : @Fin.cons 3 (fun _ => Fin 5) a i 1 = i 0 := rfl
private theorem tr_cons23_5 {a : Fin 5} (i : Fin 3 → Fin 5) : @Fin.cons 3 (fun _ => Fin 5) a i 2 = i 1 := rfl
private theorem tr_cons33_5 {a : Fin 5} (i : Fin 3 → Fin 5) : @Fin.cons 3 (fun _ => Fin 5) a i 3 = i 2 := rfl

private theorem tr_deriv2_11_5 (g : Sym2Field5) (T : Vec5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (k : Fin 5) (i : Fin 3 → Fin 5) :
    nativeTensorDerivative5 g (fun z s j => covDeriv11_5 g T z (j 0) s (j 1)) x k i =
      covDeriv2_11_5 g T x (i 0) (i 1) k (i 2) :=
  nativeIKDerivative12_eq5 g (fun z s a b => covDeriv11_5 g T z a s b) x k i

private theorem tr_deriv2_12_5 (g : Sym2Field5) (T : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (k : Fin 5) (i : Fin 4 → Fin 5) :
    nativeTensorDerivative5 g (fun z s j => covDeriv12_5 g T z (j 0) s (j 1) (j 2)) x k i =
      covDeriv2_12_5 g T x (i 0) (i 1) k (i 2) (i 3) :=
  nativeIKDerivative13_eq5 g (fun z s a b c => covDeriv12_5 g T z a s b c) x k i

private theorem tr_sum_mul_inner5 (f : Fin 5 → ℝ) (g : Fin 5 → Fin 5 → ℝ) :
    (∑ a, f a * (∑ b, g a b)) = ∑ a, ∑ b, f a * g a b := by
  simp only [Finset.mul_sum]

/-- The authentic covariant transport equation for the B component. -/
theorem nativeIKTransport_B_eq5
    (g : Sym2Field5) (Z L : VecField5) (A : Sym2Field5) (x : Vec5) :
    nativeIKTransportDerivative5 g L x 1 (fun z => nativeIKTransportData5 g Z L A z .B) =
      eval (nativeIKTransportData5 g Z L A x) ikTrCoreB5 := by
  funext k i
  simp only [nativeIKTransportDerivative5, nativeIKTransportData5,
    nativeIKDerivative11_eq5, Fin.cons_zero, ikTrCoreB5, eval, ikDeformBdot5]
  rfl

/-- The authentic covariant transport equation for the Bd component. -/
theorem nativeIKTransport_Bd_eq5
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
    {x : Vec5} (hx : x ∈ U) :
    nativeIKTransportDerivative5 g L x 1 (fun z => nativeIKTransportData5 g Z L A z .Bd) =
      eval (nativeIKTransportData5 g Z L A x) ikTrCoreBd5 := by
  obtain ⟨_, _, hBd, hP⟩ := ionescu_klainerman_transport_equations hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode
  funext k i
  have h := hBd x hx k (i 0)
  dsimp only at h
  simp only [nativeIKTransportDerivative5, nativeIKTransportData5, nativeIKDerivative11_eq5,
    Fin.cons_zero,
    ikTrCoreBd5, ikTrEffR5, ikTrEndoR5, ikTrLayout1_5_eval, ikTrLayout2_5_eval, ikTrLayout3_5_eval,
    ikTrLayout4_5_eval, ikTrLayout18_5_eval, ikTrLayout19_5_eval, ikTrLayout20_5_eval, eval,
    nativeRiemannTensor5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [endomorphAct13_5] at h
  try simp only [tr_cons1_5]
  simp only [tr_sum_mul_inner5, mul_assoc] at h ⊢
  linarith only [h]

/-- The authentic covariant transport equation for the P component. -/
theorem nativeIKTransport_P_eq5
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
    {x : Vec5} (hx : x ∈ U) :
    nativeIKTransportDerivative5 g L x 2 (fun z => nativeIKTransportData5 g Z L A z .P) =
      eval (nativeIKTransportData5 g Z L A x) ikTrCoreP5 := by
  obtain ⟨_, _, hBd, hP⟩ := ionescu_klainerman_transport_equations hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode
  funext k i
  have h := hP x hx k (i 0) (i 1)
  dsimp only at h
  simp only [nativeIKTransportDerivative5, nativeIKTransportData5, nativeIKDerivative12_eq5,
    Fin.cons_zero,
    ikTrCoreP5, ikTrPR5, ikTrLayout3_5_eval, ikTrLayout4_5_eval, ikTrLayout21_5_eval,
    ikTrLayout22_5_eval, eval, nativeRiemannTensor5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  try simp only [tr_cons12_5, tr_cons22_5]
  simp only [Finset.sum_add_distrib, tr_sum_mul_inner5, mul_add] at h ⊢
  linarith only [h]

/-- The authentic covariant transport equation for the dB component. -/
theorem nativeIKTransport_dB_eq5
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
    {x : Vec5} (hx : x ∈ U) :
    nativeIKTransportDerivative5 g L x 2 (fun z => nativeIKTransportData5 g Z L A z .dB) =
      eval (nativeIKTransportData5 g Z L A x) ikTrCoredB5 := by
  obtain ⟨hdB, hdBd, hdP⟩ := ionescu_klainerman_first_deriv_transport_equations hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode hx
  funext k i
  have h := hdB (i 0) k (i 1)
  dsimp only at h
  simp only [nativeIKTransportDerivative5, nativeIKTransportData5, tr_deriv2_11_5,
    Fin.cons_zero,
    ikTrCoredB5, ikTrCommB5, ikTrLayout13_5_eval, ikTrLayout14_5_eval, ikTrLayout18_5_eval,
    ikTrLayout23_5_eval, eval, nativeRiemannTensor5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  try simp only [tr_cons12_5, tr_cons22_5]
  -- The commutator terms have identical ordered slots.
  linarith only [h]

/-- The authentic covariant transport equation for the dBd component. -/
theorem nativeIKTransport_dBd_eq5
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
    {x : Vec5} (hx : x ∈ U) :
    nativeIKTransportDerivative5 g L x 2 (fun z => nativeIKTransportData5 g Z L A z .dBd) =
      eval (nativeIKTransportData5 g Z L A x) ikTrCoredBd5 := by
  obtain ⟨hdB, hdBd, hdP⟩ := ionescu_klainerman_first_deriv_transport_equations hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode hx
  funext k i
  have h := hdBd (i 0) k (i 1)
  dsimp only at h
  simp only [nativeIKTransportDerivative5, nativeIKTransportData5, tr_deriv2_11_5,
    Fin.cons_zero,
    ikTrCoredBd5, ikTrEffR5, ikTrEndoR5, ikTrEffdR5, ikTrDEndoR5, ikTrEndoDR5, ikTrCommBd5,
    ikTrLayout1_5_eval, ikTrLayout2_5_eval, ikTrLayout3_5_eval, ikTrLayout4_5_eval,
    ikTrLayout5_5_eval, ikTrLayout6_5_eval, ikTrLayout7_5_eval, ikTrLayout8_5_eval,
    ikTrLayout9_5_eval, ikTrLayout10_5_eval, ikTrLayout11_5_eval, ikTrLayout12_5_eval,
    ikTrLayout13_5_eval, ikTrLayout14_5_eval, ikTrLayout18_5_eval, ikTrLayout21_5_eval,
    ikTrLayout22_5_eval, ikTrLayout23_5_eval, ikTrLayout24_5_eval, ikTrLayout25_5_eval,
    ikTrLayout26_5_eval, eval, nativeRiemannTensor5, nativeRiemannDerivTensor5,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [endomorphAct13_5] at h
  try simp only [tr_cons12_5, tr_cons22_5]
  simp only [Finset.sum_add_distrib, tr_sum_mul_inner5, mul_add, mul_assoc] at h ⊢
  linarith only [h]

/-- The authentic covariant transport equation for the dP component. -/
theorem nativeIKTransport_dP_eq5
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
    {x : Vec5} (hx : x ∈ U) :
    nativeIKTransportDerivative5 g L x 3 (fun z => nativeIKTransportData5 g Z L A z .dP) =
      eval (nativeIKTransportData5 g Z L A x) ikTrCoredP5 := by
  obtain ⟨hdB, hdBd, hdP⟩ := ionescu_klainerman_first_deriv_transport_equations hOpen hg hZ hL hA hSymm hdet hL_geod hL_gauge hA_ode hx
  funext k i
  have h := hdP (i 0) k (i 1) (i 2)
  dsimp only at h
  simp only [nativeIKTransportDerivative5, nativeIKTransportData5, tr_deriv2_12_5,
    Fin.cons_zero,
    ikTrCoredP5, ikTrPR5, ikTrDPR5, ikTrCommP5, ikTrLayout2_5_eval, ikTrLayout3_5_eval,
    ikTrLayout4_5_eval, ikTrLayout7_5_eval, ikTrLayout8_5_eval, ikTrLayout11_5_eval,
    ikTrLayout12_5_eval, ikTrLayout15_5_eval, ikTrLayout16_5_eval, ikTrLayout17_5_eval,
    ikTrLayout27_5_eval, ikTrLayout28_5_eval, ikTrLayout29_5_eval, ikTrLayout30_5_eval, eval,
    nativeRiemannTensor5, nativeRiemannDerivTensor5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  try simp only [tr_cons13_5, tr_cons23_5, tr_cons33_5]
  simp only [Finset.sum_add_distrib, tr_sum_mul_inner5, mul_add] at h ⊢
  linarith only [h]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
