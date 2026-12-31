/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicHelicalFrameTensor
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingTensorWave5

/-!
# Differentiation of the actual mixed-slot transport identity

Differentiating the finite upper/lower-slot intertwiner at the identity
has the positive upper and negative lower slot actions. This is the
ordinary derivative of the actual tensor components, not a restriction
to scalar components or invariant frames.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

/-- Differentiate the real mixed-slot tensor intertwiner along a local
one-parameter action. At the identity the derivative is exactly the
usual frame-slot action, including *every* lower slot. -/
theorem helical_intertwiner_derivative {n : ℕ}
    {J : ℝ → Matrix I I ℝ} {K : Matrix I I ℝ}
    {T V : I → (Fin n → I) → ℝ} {U : ℝ → I → (Fin n → I) → ℝ}
    (hJ0 : J 0 = 1) (hU0 : U 0 = T)
    (hJ : ∀ a b : I, HasDerivAt (fun s => J s a b) (K a b) 0)
    (hU : ∀ k i, HasDerivAt (fun s => U s k i) (V k i) 0)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ),
      vectorPush (fun a b => J s a b) T = lowerPull (fun a b => J s a b) (U s))
    (k : I) (i : Fin n → I) :
    V k i = frameSlotAction5 K T k i := by
  classical
  let b : I → ℝ := fun _ => 1
  have hdJ (a j : I) : Coordinate.partialAlong b 0 (fun s => J s a j) 0 = K a j := by
    unfold Coordinate.partialAlong b
    rw [fderiv_apply_one_eq_deriv]
    exact (hJ a j).deriv
  have hdU (a : I) (j : Fin n → I) :
      Coordinate.partialAlong b 0 (fun s => U s a j) 0 = V a j := by
    unfold Coordinate.partialAlong b
    rw [fderiv_apply_one_eq_deriv]
    exact (hU a j).deriv
  have hL := partialAlong_vectorPush b
    (J := fun s a j => J s a j) (T := fun _ : ℝ => T)
    (fun a j => (hJ a j).differentiableAt)
    (fun _ _ => differentiableAt_const _) 0 k i
  simp only [hdJ, Coordinate.partialAlong_const, mul_zero, add_zero] at hL
  have hR := partialAlong_lowerPull b
    (J := fun s a j => J s a j) (T := U)
    (fun a j => (hJ a j).differentiableAt)
    (fun a j => (hU a j).differentiableAt) 0 k i
  have hJ0' : (fun a j => J 0 a j) = fun a j => (1 : Matrix I I ℝ) a j :=
    congrArg (fun M : Matrix I I ℝ => fun a j => M a j) hJ0
  rw [hJ0', hU0] at hR
  simp only [hdJ, hdU] at hR
  let M : I → I → ℝ := fun a j => (1 : Matrix I I ℝ) a j
  have hbase : (∑ j : Fin n → I, lowerWeight M i j * V k j) = V k i := by
    exact congrFun (congrFun (lowerPull_one V) k) i
  have hslot (t : Fin n) :
      (∑ j : Fin n → I, omitWeight M i j t * K (j t) (i t) * T k j) =
        ∑ j : I, K j (i t) * T k (Function.update i t j) := by
    have hh := lowerWeight_slot_source M i (T k) (fun a j => K a j) t
    have hleft (j : Fin n → I) :
        (∑ l : I, omitWeight M i j t * M (j t) l * K l (i t) * T k j) =
          omitWeight M i j t * K (j t) (i t) * T k j := by
      have hM (l : I) : M (j t) l = if j t = l then 1 else 0 := Matrix.one_apply
      simp_rw [hM, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      simp
    have hright (l : I) :
        (∑ j : Fin n → I, lowerWeight M (Function.update i t l) j * T k j) =
          T k (Function.update i t l) :=
      congrFun (congrFun (lowerPull_one T) k) _
    simp_rw [hleft, hright] at hh
    exact hh
  change Coordinate.partialAlong b 0 (fun s => lowerPull (fun a j => J s a j) (U s) k i) 0 =
    (∑ j : Fin n → I, lowerWeight M i j * V k j) +
      ∑ t : Fin n, ∑ j : Fin n → I, omitWeight M i j t * K (j t) (i t) * T k j at hR
  rw [hbase] at hR
  simp_rw [hslot] at hR
  have he' : (fun s => vectorPush (fun a j => J s a j) T k i) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => lowerPull (fun a j => J s a j) (U s) k i) := by
    filter_upwards [he] with s hs
    exact congrFun (congrFun hs k) i
  have hEq : fderiv ℝ (fun s => vectorPush (fun a j => J s a j) T k i) 0 =
      fderiv ℝ (fun s => lowerPull (fun a j => J s a j) (U s) k i) 0 := he'.fderiv_eq
  have hD := DFunLike.congr_fun hEq (b 0)
  change Coordinate.partialAlong b 0 (fun s => vectorPush (fun a j => J s a j) T k i) 0 =
    Coordinate.partialAlong b 0 (fun s => lowerPull (fun a j => J s a j) (U s) k i) 0 at hD
  rw [hL, hR] at hD
  unfold frameSlotAction5
  linarith

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
