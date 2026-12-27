module

public import TruthMines.Results.GenericCayleyOrderTwo.IntegralLift
import Mathlib.RingTheory.Nilpotent.Basic

/-! Residue rings of arbitrary binary precision and integral graph realizations. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo
open scoped Classical BigOperators
open AddMonoidAlgebra

def redPowerCoeff (n : ℕ) : Residue n →+* ZMod 2 :=
  ZMod.castHom (by rw [pow_succ]; exact dvd_mul_left 2 (2^n)) _

def redPower (n : ℕ) {d : ℕ} : BRing (Residue n) d →+* BRing (ZMod 2) d :=
  AddMonoidAlgebra.mapRingHom _ (redPowerCoeff n)

@[simp] theorem redPower_reduceInt (n : ℕ) {d : ℕ} (a : BRing ℤ d) :
    redPower n (reduceInt (n+1) a)=reduceInt 1 a := by
  ext v
  rw [redPower,AddMonoidAlgebra.coeff_mapRingHom,reduceInt_coeff,reduceInt_coeff,map_intCast]

@[simp] theorem redPower_laplacian (n : ℕ) {d : ℕ} (w : Vertex d → ℕ) :
    redPower n (ringLaplacian (Residue n) w)=ringLaplacian (ZMod 2) w :=
  ringLaplacian_map _ w

theorem reduceInt_surjective (n : ℕ) (d : ℕ) : Function.Surjective (reduceInt (n+1) (d := d)) := by
  intro a
  refine ⟨coeffCoordinates.symm fun v => ((a.coeff v).val : ℤ),?_⟩
  ext v
  rw [reduceInt_coeff,coeffCoordinates_symm_apply,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem redPower_eq_zero_iff (n : ℕ) {d : ℕ} (a : BRing (Residue n) d) :
    redPower n a=0 ↔ ∃ b : BRing (Residue n) d, a=2*b := by
  constructor
  · intro h
    obtain ⟨A,rfl⟩ := reduceInt_surjective n d a
    rw [redPower_reduceInt] at h
    obtain ⟨B,hB⟩ := (reduceInt_eq_zero_iff 1 A).mp h
    refine ⟨reduceInt (n+1) B,?_⟩
    rw [hB,pow_one,map_mul,map_ofNat]
  · rintro ⟨b,rfl⟩
    rw [map_mul,map_ofNat,two_zero_bring (by decide : (2:ZMod 2)=0),zero_mul]

theorem residue_two_pow_zero (n d : ℕ) : (2:BRing (Residue n) d)^(n+1)=0 := by
  have h := power_reduceInt_zero (n+1) d
  rw [map_pow,map_ofNat] at h
  exact h

theorem unit_of_redPower_augment_one (n : ℕ) {d : ℕ} (v : BRing (Residue n) d)
    (h : augment (redPower n v)=1) : IsUnit v := by
  have h0 : redPower n (v^2-1)=0 := by
    rw [map_sub,map_pow,pow_two,binary_square_eq_one _ h,map_one,sub_self]
  obtain ⟨t,ht⟩ := (redPower_eq_zero_iff _ _).mp h0
  have hv : v^2=1+2*t := sub_eq_iff_eq_add'.mp ht
  have hn : IsNilpotent ((2:BRing (Residue n) d)*t) := by
    refine ⟨n+1,?_⟩
    rw [mul_pow,residue_two_pow_zero,zero_mul]
  have hu : IsUnit (v^2) := by
    rw [hv]
    exact hn.isUnit_one_add
  simpa using hu

def weightsOfResidue (n : ℕ) {d : ℕ} (a : BRing (Residue n) d) (v : Vertex d) : ℕ :=
  if v=0 then 0 else
    if (-a.coeff v).val=0 then 2^(n+1) else (-a.coeff v).val

theorem weightsOfResidue_zero (n : ℕ) {d : ℕ} (a : BRing (Residue n) d) :
    weightsOfResidue n a 0=0 := by simp [weightsOfResidue]

theorem weightsOfResidue_bound (n : ℕ) {d : ℕ} (a : BRing (Residue n) d)
    (v : Vertex d) (hv : v≠0) : 0<weightsOfResidue n a v ∧ weightsOfResidue n a v≤2^(n+1) := by
  rw [weightsOfResidue,if_neg hv]
  split
  · exact ⟨by positivity,le_rfl⟩
  · rename_i h
    exact ⟨Nat.pos_of_ne_zero h,le_of_lt (ZMod.val_lt _)⟩

theorem weightsOfResidue_cast (n : ℕ) {d : ℕ} (a : BRing (Residue n) d)
    (v : Vertex d) (hv : v≠0) : (weightsOfResidue n a v : Residue n)=-a.coeff v := by
  rw [weightsOfResidue,if_neg hv]
  split
  · rename_i h
    have he := ZMod.natCast_zmod_val (-a.coeff v)
    rw [h,Nat.cast_zero] at he
    rw [← he]
    exact ZMod.natCast_self _
  · exact ZMod.natCast_zmod_val _

theorem weightsOfResidue_connected (n : ℕ) {d : ℕ} (a : BRing (Residue n) d) :
    connected (weightsOfResidue n a) := by
  apply top_unique
  intro v _
  by_cases hv : v=0
  · rw [hv]
    exact Submodule.zero_mem _
  · apply Submodule.subset_span
    change weightsOfResidue n a v ≠ 0
    exact (Nat.ne_of_gt (weightsOfResidue_bound n a v hv).1)

theorem ringLap_weightsOfResidue (n : ℕ) {d : ℕ} (a : BRing (Residue n) d)
    (ha : augment a=0) : ringLaplacian (Residue n) (weightsOfResidue n a)=a := by
  unfold ringLaplacian
  calc
    _ = ∑ v : Vertex d, (single 0 (-a.coeff v)-single v (-a.coeff v)) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v=0
      · simp [hv]
      · rw [weightsOfResidue_cast n a v hv]
    _ = single 0 (∑ v, -a.coeff v) - ∑ v, single v (-a.coeff v) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      exact (map_sum (AddMonoidAlgebra.singleAddHom (R := Residue n) (0 : Vertex d)) _ _).symm
    _ = a := by
      rw [Finset.sum_neg_distrib,← augment_sum,ha,neg_zero,AddMonoidAlgebra.single_zero,zero_sub]
      simp only [AddMonoidAlgebra.single_neg,Finset.sum_neg_distrib,neg_neg,← sum_coeff_single]

theorem weightsOfResidue_nongeneric (n : ℕ) {d : ℕ} (a : BRing (Residue n) d)
    (ha : augment a=0) (hq : quadratic _ d (redPower n a)) :
    ¬generic (weightsOfResidue n a) := by
  rw [← quadratic_ringLap_iff,← redPower_laplacian n,ringLap_weightsOfResidue n a ha]
  exact hq

theorem halfSquare_red_quadratic {d : ℕ} (a : BRing ℤ d) (ha : augment a=0)
    (hq : quadratic _ d (reduceInt 1 a)) : quadratic _ d (reduceInt 1 (halfSquare a)) := by
  have h := reduceInt_FInt a ha
  rw [FInt,map_add,add_right_inj] at h
  rw [h]
  exact gamma_quadratic d _ hq

end TruthMines.Results.GenericCayleyOrderTwo
