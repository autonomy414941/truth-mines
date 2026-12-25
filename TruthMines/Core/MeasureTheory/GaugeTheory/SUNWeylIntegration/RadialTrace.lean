module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.TorusCasimir
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.RadialWeight
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.PairSums

/-! # The exact radial divergence identity for signed trace powers

The actual Lie algebra Casimir restricts to the weighted divergence on
the maximal torus. The positive-root drifts give the cut-and-join part;
the centered flat derivatives supply its determinant-one correction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Matrix Finset MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

variable {N : ℕ}

private theorem restrict_nat_apply (n : ℕ) (t : Torus N) :
    torusRestrict N (tracePower (n : ℤ)) t = ∑ i, coord t i ^ n := by
  rw [torusRestrict_tracePower]
  simp only [ContinuousMap.sum_apply, coordPower_apply, zpow_natCast]

private theorem pair_drift_sum (t : Torus N) {i j : Fin N}
    (hne : coord t i ≠ coord t j) (n : ℕ) :
    (∑ a : Fin N, rootDrift a i j t * torusPrime a (n+1 : ℕ) t) =
      -((n+1 : ℕ) : ℂ) *
        ((coord t i + coord t j) *
          ((coord t i^(n+1)-coord t j^(n+1))/(coord t i-coord t j))) := by
  let p := torusRestrict N (tracePower (n+1 : ℕ)) t
  let k := ((n+1 : ℕ) : ℂ)
  let R := (coord t j+coord t i)/(coord t j-coord t i)
  have hcenter :
      (∑ a : Fin N, ((angleDirection a j : ℂ)-(angleDirection a i : ℂ)) *
          (coord t a^(n+1)-(N:ℂ)⁻¹*p)) = coord t j^(n+1)-coord t i^(n+1) := by
    have hh (a : Fin N) : ((angleDirection a j : ℂ)-(angleDirection a i : ℂ)) *
        (coord t a^(n+1)-(N:ℂ)⁻¹*p) =
        (if j=a then (coord t a^(n+1)-(N:ℂ)⁻¹*p) else 0) -
          (if i=a then (coord t a^(n+1)-(N:ℂ)⁻¹*p) else 0) := by
      rw [angleDirection_complex,angleDirection_complex]
      split_ifs <;> ring
    simp_rw [hh]
    simp [Finset.sum_sub_distrib]
  calc
    _ = (-k*R) * ∑ a : Fin N, ((angleDirection a j : ℂ)-(angleDirection a i : ℂ)) *
          (coord t a^(n+1)-(N:ℂ)⁻¹*p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [rootDrift,torusPrime_apply,Int.cast_natCast,zpow_natCast]
      change (Complex.I * ((angleDirection a j : ℂ)-(angleDirection a i : ℂ)) * R) *
          (Complex.I * k * (coord t a^(n+1)-(N:ℂ)⁻¹*p)) =
          -k*R*(((angleDirection a j : ℂ)-(angleDirection a i : ℂ)) *
            (coord t a^(n+1)-(N:ℂ)⁻¹*p))
      linear_combination (((angleDirection a j : ℂ)-(angleDirection a i : ℂ)) *
        R*k*(coord t a^(n+1)-(N:ℂ)⁻¹*p)) * Complex.I_mul_I
    _ = _ := by
      rw [hcenter]
      dsimp [k,R]
      field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]
      ring

private theorem sum_logDrift_prime_nat (t : Torus N) (ht : t ∈ regularSet N) (n : ℕ) :
    (∑ a : Fin N, logDrift a t * torusPrime a (n+1 : ℕ) t) =
      -((n+1 : ℕ) : ℂ) * (((N:ℂ)-((n+1 : ℕ):ℂ)) *
        torusRestrict N (tracePower (n+1 : ℕ)) t +
          ∑ r ∈ Finset.range n, torusRestrict N (tracePower (r+1 : ℕ)) t *
            torusRestrict N (tracePower (n-r : ℕ)) t) := by
  have hinj : Function.Injective (coord t) := ht
  calc
    _ = ∑ i : Fin N, ∑ j ∈ Ioi i, ∑ a : Fin N,
        rootDrift a i j t * torusPrime a (n+1 : ℕ) t := by
      simp only [logDrift, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = -(↑(n+1):ℂ) * ∑ i : Fin N, ∑ j ∈ Ioi i,
        (coord t i+coord t j)*((coord t i^(n+1)-coord t j^(n+1))/(coord t i-coord t j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact pair_drift_sum t (fun he => ne_of_lt (Finset.mem_Ioi.mp hj) (hinj he)) n
    _ = _ := by
      simp_rw [restrict_nat_apply]
      rw [sum_pair_power_ratio (coord t) hinj n]

private theorem radial_nat_regular (hN : 0 < N) (k : ℕ) (t : Torus N) (ht : t ∈ regularSet N) :
    weylWeight N t * torusRestrict N (traceLaplaceNat N k) t =
      ∑ a : Fin N, (weightPrime a t * torusPrime a (k:ℤ) t +
        weylWeight N t * torusSecond a (k:ℤ) t) := by
  cases k with
  | zero => simp [traceLaplaceNat,torusPrime,torusSecond,angleCoeff]
  | succ n =>
    let p (m : ℕ) := torusRestrict N (tracePower (m:ℤ)) t
    have hs := congrArg (fun f : C(Torus N,ℂ) => f t) (sum_torusSecond hN (n+1 : ℕ))
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply,smul_eq_mul,Int.cast_natCast] at hs
    have hsum : (∑ a : Fin N, (weightPrime a t * torusPrime a (n+1 : ℕ) t +
        weylWeight N t * torusSecond a (n+1 : ℕ) t)) =
        weylWeight N t * ((∑ a : Fin N, logDrift a t * torusPrime a (n+1 : ℕ) t) +
          ∑ a : Fin N, torusSecond a (n+1 : ℕ) t) := by
      simp only [weightPrime_apply_regular hN t ht,Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, ← mul_add]
    rw [hsum,sum_logDrift_prime_nat t ht,hs]
    simp only [traceLaplaceNat,map_sub,map_smul,map_sum,map_mul,ContinuousMap.sub_apply,
      ContinuousMap.smul_apply,ContinuousMap.sum_apply,ContinuousMap.mul_apply,smul_eq_mul]
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,Nat.cast_zero,tracePower_zero,torusRestrict_apply,
      ContinuousMap.const_apply]
    ring

/-- Global radial identity for each nonnegative trace power; continuity
extends the identity across all eigenvalue collisions. -/
theorem radial_nat (hN : 0 < N) (k : ℕ) :
    weylWeight N * torusRestrict N (traceLaplaceNat N k) =
      ∑ a : Fin N, (weightPrime a * torusPrime a (k:ℤ) + weylWeight N * torusSecond a (k:ℤ)) := by
  let lhs := weylWeight N * torusRestrict N (traceLaplaceNat N k)
  let rhs := ∑ a : Fin N, (weightPrime a * torusPrime a (k:ℤ) + weylWeight N * torusSecond a (k:ℤ))
  have he : Set.EqOn (fun t => lhs t) (fun t => rhs t) (regularSet N) := by
    intro t ht
    simp only [lhs,rhs,ContinuousMap.mul_apply,ContinuousMap.sum_apply,ContinuousMap.add_apply]
    exact radial_nat_regular hN k t ht
  exact ContinuousMap.ext (congrFun (Continuous.ext_on (dense_regularSet hN) lhs.continuous rhs.continuous he))

/-- The exact global radial divergence identity, for every integer
trace power, including the determinant-one correction. -/
theorem radial_trace (hN : 0 < N) (m : ℤ) :
    weylWeight N * torusRestrict N (traceLaplace N m) =
      ∑ a : Fin N, (weightPrime a * torusPrime a m + weylWeight N * torusSecond a m) := by
  cases m with
  | ofNat k => exact radial_nat hN k
  | negSucc n =>
    change weylWeight N * torusRestrict N (star (traceLaplaceNat N (n+1))) =
      ∑ a : Fin N, (weightPrime a * torusPrime a (-(↑(n+1):ℤ)) +
        weylWeight N * torusSecond a (-(↑(n+1):ℤ)))
    have h := congrArg star (radial_nat (N := N) hN (n+1))
    rw [torusRestrict_star]
    simp only [torusPrime_neg,torusSecond_neg]
    simpa only [star_mul,star_add,star_sum,star_weylWeight,
      star_weightPrime hN, mul_comm] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
