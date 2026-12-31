/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.TensorPower
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.DeterminantSector
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.WeingartenFunction
import TruthMines.Core.LinearAlgebra.Unitary
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Full special-unitary mixed matrix moments and invariant tensors

The primitive center forces the net degree difference to be a multiple
of the rank. All remaining determinant sectors have the exact genuine
Gram formula and the full invariant span of contractions and alternating
determinant tensors, using conjugate interchange for negative sectors.
This is the compact mixed-tensor first fundamental theorem together
with the full SU(N) polynomial Haar integral (cf. Traves, Invariant
Theory and Differential Operators, Theorem 6.2, and Borisenko–Voloshyn–
Chelnokov, SU(N) polynomial integrals, 2020, section 2).
-/

@[expose] public noncomputable section
set_option autoImplicit false

open BigOperators Matrix Finset Classical MeasureTheory
open scoped Matrix InnerProductSpace
open TruthMines.Core.LinearAlgebra.TensorPower
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

open TruthMines.Core
open TruthMines.Core.LinearAlgebra
open CompactGraph
open TruthMines.Core.NumberTheory.Transcendence.TPower
open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox
variable {N : ℕ}

/-- A genuine primitive central scalar acts nontrivially precisely outside the allowed degree sectors. -/
theorem center_scalar_sector (hN : 0<N) (r s : ℕ)
    (hneq : ¬ (N:ℤ) ∣ (r:ℤ)-(s:ℤ)) :
    ∃ g : SUN N, ∃ c : ℂ, c≠1 ∧
      (mixedRep N r s g).val = c • (1 : Matrix (MixedIndex N r s) (MixedIndex N r s) ℂ) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (N:ℂ))
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hzNorm : ‖z‖=1 := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hN.ne'
  have hz0 : z≠0 := by intro h; rw [h,norm_zero] at hzNorm; norm_num at hzNorm
  have hzstar : star z=z⁻¹ := by
    apply ((mul_eq_one_iff_inv_eq₀ hz0).mp ?_).symm
    rw [complex_mul_star_eq_norm_sq,hzNorm]; norm_num
  let g : SUN N := ⟨z • (1 : Matrix (Fin N) (Fin N) ℂ), by
    apply Matrix.mem_specialUnitaryGroup_iff.mpr
    constructor
    · rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,
        complex_mul_star_eq_norm_sq,hzNorm]
      norm_num
    · rw [Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one,hz.pow_eq_one]⟩
  let c := z^r*star (z^s)
  have hcEq : c = z^((r:ℤ)-(s:ℤ)) := by
    change z^r*(starRingEnd ℂ) (z^s)=_
    rw [map_pow,show (starRingEnd ℂ) z=z⁻¹ from hzstar,inv_pow,zpow_sub₀ hz0,zpow_natCast,zpow_natCast,div_eq_mul_inv]
  have hc : c≠1 := by
    rw [hcEq]
    exact fun h => hneq ((hz.zpow_eq_one_iff_dvd _).mp h)
  refine ⟨g,c,hc,?_⟩
  ext i j
  rw [mixedRep_entry,show g.val=z • (1 : Matrix (Fin N) (Fin N) ℂ) from rfl,tmat_smul,tmat_smul,
    tmat_one,tmat_one,Fintype.card_fin,Fintype.card_fin]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,star_mul]
  have he : i=j ↔ i.1=j.1 ∧ i.2=j.2 := ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩
  by_cases hij:i=j
  · subst j
    simp only [ite_true, mul_one,star_one,one_mul,c]
  · rw [ite_eq_right hij,mul_zero]
    by_cases h1:i.1=j.1
    · have h2 : i.2≠j.2 := fun h => hij (Prod.ext h1 h)
      rw [ite_eq_right h2,star_zero,zero_mul,mul_zero]
    · rw [ite_eq_right h1,mul_zero,zero_mul]

/-- Unbalanced degree difference not divisible by N forces the entire invariant space to vanish. -/
theorem mixed_invariants_zero (hN : 0<N) (r s : ℕ) (hneq : ¬ (N:ℤ) ∣ (r:ℤ)-(s:ℤ)) :
    (euclideanMatrixRep (mixedRep N r s)).invariants=⊥ := by
  obtain ⟨g,c,hc,hg⟩ := center_scalar_sector hN r s hneq
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have he := (Representation.mem_invariants _ _).mp hx g
  apply PiLp.ext
  intro i
  have hh := congrArg (fun z : EuclideanSpace ℂ (MixedIndex N r s) => z i) he
  change (((mixedRep N r s g).val) *ᵥ fun j => x j) i=x i at hh
  rw [hg,Matrix.smul_mulVec,Matrix.one_mulVec] at hh
  change c*x i=x i at hh
  have h0 : (c-1)*x i=0 := by rw [sub_mul,one_mul,hh,sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hc)

/-- Actual mixed matrix-entry monomial integral over normalized special-unitary Haar. -/
def mixedMoment {r s : ℕ} (i j : MixedIndex N r s) : ℂ :=
  ∫ g : SUN N,(∏ t : Fin r,g.val (i.1 t) (j.1 t)) *
    star (∏ t : Fin s,g.val (i.2 t) (j.2 t)) ∂sunHaar N

theorem mixedMoment_entry {r s : ℕ} (i j : MixedIndex N r s) :
    mixedMoment i j = ∫ g : SUN N,(mixedRep N r s g).val i j ∂sunHaar N := by
  simp only [mixedMoment,mixedRep_entry,tmat_apply]

/-- Exact all-degree positive determinant-sector Haar moment from the ordinary balanced Gram inverse. -/
theorem positive_sector_mixedMoment {s q : ℕ} (hN : 0<N) (i j : MixedIndex N (s+q*N) s) :
    mixedMoment i j =
      (((N.factorial:ℂ)^q)⁻¹ • (chargedSynthesis N s q * weingartenMatrix N (s+q*N) *
        (chargedSynthesis N s q)ᴴ)) i j := by
  let R := euclideanMatrixRep (mixedRep N (s+q*N) s)
  let B := stdOrthonormalBasis ℂ R.invariants
  let e := EuclideanSpace.basisFun (MixedIndex N (s+q*N) s) ℂ j
  have h := integral_matrixEntry_eq_intertwiners (mixedRep N (s+q*N) s)
    (continuous_mixedRep N _ _) (sunHaar N) B i j
  rw [mixedMoment_entry,h,← projectionEntry_eq_basis R.invariants B,positive_sector_projection_gram hN]
  simp only [Matrix.ofLp_toLpLin,Matrix.toLin'_apply]
  simp only [Matrix.mulVec,dotProduct,EuclideanSpace.basisFun_apply,PiLp.single_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem mixedMoment_zero (hN : 0<N) {r s : ℕ} (hneq : ¬ (N:ℤ) ∣ (r:ℤ)-(s:ℤ))
    (i j : MixedIndex N r s) : mixedMoment i j=0 := by
  let R := euclideanMatrixRep (mixedRep N r s)
  let B := stdOrthonormalBasis ℂ R.invariants
  let e := EuclideanSpace.basisFun (MixedIndex N r s) ℂ j
  have h := integral_matrixEntry_eq_intertwiners (mixedRep N r s)
    (continuous_mixedRep N r s) (sunHaar N) B i j
  rw [mixedMoment_entry,h,← projectionEntry_eq_basis R.invariants B]
  change ((euclideanMatrixRep (mixedRep N r s)).invariants.starProjection
    ((EuclideanSpace.basisFun (MixedIndex N r s) ℂ) j)) i=0
  rw [mixed_invariants_zero hN r s hneq]
  simp

theorem mixedMoment_swap {r s : ℕ} (i j : MixedIndex N r s) :
    mixedMoment i j = star (mixedMoment (i.2,i.1) (j.2,j.1)) := by
  rw [mixedMoment,mixedMoment]
  change _ = (starRingEnd ℂ) (∫ g : SUN N, (∏ t : Fin s,g.val (i.2 t) (j.2 t)) *
      star (∏ t : Fin r,g.val (i.1 t) (j.1 t)) ∂sunHaar N)
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with g
  change _ = star _
  simp [star_mul]

theorem negative_sector_mixedMoment {r q : ℕ} (hN : 0<N) (i j : MixedIndex N r (r+q*N)) :
    mixedMoment i j =
      star ((((N.factorial:ℂ)^q)⁻¹ • (chargedSynthesis N r q * weingartenMatrix N (r+q*N) *
        (chargedSynthesis N r q)ᴴ)) (i.2,i.1) (j.2,j.1)) := by
  rw [mixedMoment_swap,positive_sector_mixedMoment hN]


def swapConj {r s : ℕ} (x : EuclideanSpace ℂ (MixedIndex N r s)) :
    EuclideanSpace ℂ (MixedIndex N s r) :=
  WithLp.toLp 2 (fun p => star (x (p.2,p.1)))

theorem swapConj_involutive {r s : ℕ} (x : EuclideanSpace ℂ (MixedIndex N r s)) :
    swapConj (swapConj x)=x := by
  apply PiLp.ext
  intro i
  exact star_star (x i)

theorem swapConj_action {r s : ℕ} (g : SUN N) (x : EuclideanSpace ℂ (MixedIndex N r s)) :
    swapConj (euclideanMatrixRep (mixedRep N r s) g x) =
      euclideanMatrixRep (mixedRep N s r) g (swapConj x) := by
  apply PiLp.ext
  intro p
  change star (((mixedRep N r s g).val *ᵥ fun i => x i) (p.2,p.1)) =
    ((mixedRep N s r g).val *ᵥ fun i => star (x (i.2,i.1))) p
  rw [Matrix.mulVec,dotProduct,Matrix.mulVec,dotProduct]
  change (starRingEnd ℂ) _ = _
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.prodComm (MultiIndex N r) (MultiIndex N s))
  intro i
  change star ((mixedRep N r s g).val (p.2,p.1) i*x i)=
    (mixedRep N s r g).val p (i.2,i.1)*star (x (i.1,i.2))
  rw [star_mul,mixedRep_entry,mixedRep_entry,star_mul,star_star]
  ring

theorem swapConj_invariants {r s : ℕ} (x : EuclideanSpace ℂ (MixedIndex N r s)) :
    swapConj x ∈ (euclideanMatrixRep (mixedRep N s r)).invariants ↔
      x ∈ (euclideanMatrixRep (mixedRep N r s)).invariants := by
  rw [Representation.mem_invariants,Representation.mem_invariants]
  constructor
  · intro hx g
    have hh := congrArg swapConj (hx g)
    rw [← swapConj_action,swapConj_involutive,swapConj_involutive] at hh
    exact hh
  · intro hx g
    rw [← swapConj_action,hx g]

/-- Full mixed-tensor invariant span in the negative determinant sector by conjugate interchange. -/
theorem negative_sector_invariants {r q : ℕ} (hN : 0<N)
    (x : EuclideanSpace ℂ (MixedIndex N r (r+q*N))) :
    x ∈ (euclideanMatrixRep (mixedRep N r (r+q*N))).invariants ↔
      ∃ c : Equiv.Perm (Fin (r+q*N)) → ℂ,
        WithLp.toLp 2 (chargedSynthesis N r q *ᵥ c)=swapConj x := by
  rw [← swapConj_invariants x,positive_sector_invariants hN]

/-- The three stated sectors exhaust every pair of tensor degrees. -/
theorem mixed_sector_cases (N r s : ℕ) :
    (¬ (N:ℤ) ∣ (r:ℤ)-(s:ℤ)) ∨ (∃ q, r=s+q*N) ∨ (∃ q,s=r+q*N) := by
  by_cases h : (N:ℤ) ∣ (r:ℤ)-(s:ℤ)
  · right
    by_cases hr:s≤r
    · left
      have h' : (N:ℤ) ∣ ((r-s:ℕ):ℤ) := by simpa [Int.ofNat_sub hr] using h
      have h'' : N∣r-s := by exact_mod_cast h'
      obtain ⟨q,hq⟩ := h''
      refine ⟨q,?_⟩
      rw [Nat.mul_comm N q] at hq
      omega
    · right
      have hs:r≤s := by omega
      have h' : (N:ℤ) ∣ ((s-r:ℕ):ℤ) := by
        rw [Int.ofNat_sub hs,← Int.neg_sub]
        exact dvd_neg.mpr h
      have h'' : N∣s-r := by exact_mod_cast h'
      obtain ⟨q,hq⟩ := h''
      refine ⟨q,?_⟩
      rw [Nat.mul_comm N q] at hq
      omega
  · exact Or.inl h


/-- The explicit ordinary Weingarten scalar sum with delta and epsilon coefficients. -/
theorem positive_sector_mixedMoment_function {s q : ℕ} (hN : 0<N)
    (i j : MixedIndex N (s+q*N) s) :
    mixedMoment i j =
      ((N.factorial:ℂ)^q)⁻¹ * ∑ σ : Equiv.Perm (Fin (s+q*N)), ∑ τ : Equiv.Perm (Fin (s+q*N)),
        chargedSynthesis N s q i σ * weingarten N (s+q*N) (σ⁻¹*τ) *
          star (chargedSynthesis N s q j τ) := by
  rw [positive_sector_mixedMoment hN,Matrix.smul_apply,smul_eq_mul]
  congr 1
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul,weingartenMatrix_eq_function]
  rw [Finset.sum_comm]



/-- The corresponding scalar formula in the negative determinant sector. -/
theorem negative_sector_mixedMoment_function {r q : ℕ} (hN : 0<N)
    (i j : MixedIndex N r (r+q*N)) :
    mixedMoment i j =
      star (((N.factorial:ℂ)^q)⁻¹ * ∑ σ : Equiv.Perm (Fin (r+q*N)), ∑ τ : Equiv.Perm (Fin (r+q*N)),
        chargedSynthesis N r q (i.2,i.1) σ * weingarten N (r+q*N) (σ⁻¹*τ) *
          star (chargedSynthesis N r q (j.2,j.1) τ)) := by
  rw [mixedMoment_swap,positive_sector_mixedMoment_function hN]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
