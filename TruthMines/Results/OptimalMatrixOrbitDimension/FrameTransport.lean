module

public import TruthMines.Results.OptimalMatrixOrbitDimension.BasisCenterTransport
public import TruthMines.Results.OptimalMatrixOrbitDimension.DifferenceFrame
public import TruthMines.Results.OptimalMatrixOrbitDimension.TraceFreeSampling

/-! # From a full real Hermitian frame to small translations of the shell center -/

@[expose] public section

open scoped BigOperators InnerProductSpace
namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {J : Type*} [Fintype J]
    {F : RowSpace 𝕜 (n+1) → Coordinates m}

theorem RowBounds.frame_center_step {t r s : ℝ} (h : RowBounds F ((t^6)^3))
    (ht : 0<t) (ht' : t≤1/16) (ht6 : t^6≤1/16) (hr : 0≤r) (hs : s≤1)
    (hstep : s-r=t^2) (b : RowBasis 𝕜 (n+1)) (k : OrthonormalBasis J ℝ 𝕜)
    (hdim : m≤Fintype.card (TraceAtom n J)) (hs0 : 0<s)
    (hsmall : 1024*(Fintype.card (TraceAtom n J):ℝ)*t^6 ≤ 1) :
    s^2*‖basisCenter F b s-basisCenter F b r‖^2 ≤
      4*(Fintype.card (TraceAtom n J):ℝ)*(1600*t^3)^2 := by
  classical
  let U := posDirection (n:=n) k
  let V := negDirection (n:=n) k
  let E := fun i => atRadius F s (U i)-atRadius F s (V i)
  let z := basisCenter F b s-basisCenter F b r
  let D : ℝ := Fintype.card (TraceAtom n J)
  have hu i : ‖U i‖=1 := (trace_directions_unit k i).1
  have hv i : ‖V i‖=1 := (trace_directions_unit k i).2
  have hsamp (x : TraceAtom n J → ℝ) : (s^2/4)*(∑ i, x i^2) ≤ ‖∑ i, x i • E i‖^2 := by
    let A := ∑ i, (x i)^2
    let L := ∑ i, |x i|
    have hc : L^2≤D*A := by
      have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |x i|) (fun _ => (1:ℝ))
      simpa [L,D,A,mul_comm] using hh
    have hA : 0≤A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hh := h.difference_energy ht ht6 hs0.le U V hu hv x
    change s^2*‖∑ i, x i • modelAtom k i‖^2≤2*‖∑ i, x i • E i‖^2+512*s^2*t^6*L^2 at hh
    have hk := mul_le_mul_of_nonneg_left (model_frame k x) (sq_nonneg s)
    have ha : 512*s^2*t^6*L^2≤s^2*A/2 := calc
      _ ≤ 512*s^2*t^6*(D*A) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (1024*D*t^6)*(s^2*A/2) := by ring
      _ ≤ 1*(s^2*A/2) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
    change s^2*A≤ _ at hk
    change s^2/4*A ≤ _
    linarith only [hh,hk,ha]
  have hdot (i) : |⟪E i,z⟫_ℝ|≤1600*t^3 := by
    let c := basisCenter F b s
    have he : E i=(atRadius F s (U i)-c)-(atRadius F s (V i)-c) := by dsimp only [E]; abel
    rw [he,real_inner_comm,inner_sub_right]
    exact (abs_sub _ _).trans ((add_le_add
      (h.center_any_direction ht ht' ht6 hr hs hstep b (U i) (hu i))
      (h.center_any_direction ht ht' ht6 hr hs hstep b (V i) (hv i))).trans (le_of_eq (by ring)))
  have he := frame_recovers E (by positivity : 0<s^2/4) (by positivity : 0≤1600*t^3)
    (by simpa [Coordinates,finrank_euclideanSpace] using hdim) hsamp z hdot
  change s^2*‖z‖^2≤ _
  linarith only [he]

end TruthMines.Results.OptimalMatrixOrbitDimension
