/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.Clifford
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Binary linear permutation Cliffords

The coordinate identification of computational basis strings with binary vectors, permutation matrices of genuine invertible linear maps, their symplectic action through the inverse transpose, and their actual Clifford property.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.InformationTheory.Quantum

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open TruthMines.Core
open TruthMines.Core.LinearAlgebra

/-- Bijection between `Bool` and `ZMod 2`. -/
def bitEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by
    by_cases hz : z = 1
    · subst hz; rfl
    · have hz0 : z = 0 := by fin_cases z <;> first | rfl | exact (hz rfl).elim
      subst hz0
      decide

/-- Coordinatewise bijection between `QubitBasis M` and `Fin M → ZMod 2`. -/
def qubitEquivZMod2 (M : ℕ) : QubitBasis M ≃ (Fin M → ZMod 2) where
  toFun x i := bitEquivZMod2 (x i)
  invFun v i := bitEquivZMod2.symm (v i)
  left_inv x := funext fun i => bitEquivZMod2.left_inv (x i)
  right_inv v := funext fun i => bitEquivZMod2.right_inv (v i)

/-- `X`-component vector `(x_0, ..., x_{M-1}) ∈ Fin M → ZMod 2` of a Pauli index string `p`. -/
def pauliXVec {M : ℕ} (p : Fin M → Fin 4) : Fin M → ZMod 2 :=
  fun i => (pauliSympPair (p i)).1

/-- `Z`-component vector `(z_0, ..., z_{M-1}) ∈ Fin M → ZMod 2` of a Pauli index string `p`. -/
def pauliZVec {M : ℕ} (p : Fin M → Fin 4) : Fin M → ZMod 2 :=
  fun i => (pauliSympPair (p i)).2

theorem pauliMatrix_entry_zmod2 (a : Fin 4) (b₁ b₂ : Bool) :
    pauliMatrix a (bitToFin2 b₁) (bitToFin2 b₂) =
      (if bitEquivZMod2 b₁ = bitEquivZMod2 b₂ + (pauliSympPair a).1 then (1 : ℂ) else 0) *
      (if (pauliSympPair a).1 = 1 ∧ (pauliSympPair a).2 = 1 then Complex.I else 1) *
      (if (pauliSympPair a).2 * bitEquivZMod2 b₂ = 1 then (-1 : ℂ) else 1) := by
  fin_cases a <;> cases b₁ <;> cases b₂ <;>
    simp only [pauliMatrix, pauliSympPair, bitToFin2, bitEquivZMod2, Equiv.coe_fn_mk] <;>
    norm_num [show ((0 : ZMod 2) = 1) ↔ False by decide,
      show ((1 : ZMod 2) + 1 = 0) by decide,
      show ((0 : ZMod 2) + 1 = 1) by decide,
      show ((1 : ZMod 2) + 0 = 1) by decide,
      show ((0 : ZMod 2) + 0 = 0) by decide,
      show ((1 : ZMod 2) = 0) ↔ False by decide]

theorem pauliString_entry_zmod2 {M : ℕ} (p : Fin M → Fin 4) (x y : QubitBasis M) :
    pauliString p x y =
      (if qubitEquivZMod2 M x = qubitEquivZMod2 M y + pauliXVec p then (1 : ℂ) else 0) *
      (∏ i : Fin M, if pauliXVec p i = 1 ∧ pauliZVec p i = 1 then Complex.I else 1) *
      (if (∑ i : Fin M, pauliZVec p i * qubitEquivZMod2 M y i) = 1 then (-1 : ℂ) else 1) := by
  rw [pauliString_apply]
  simp_rw [pauliMatrix_entry_zmod2, Finset.prod_mul_distrib]
  congr 2
  · by_cases hxy : qubitEquivZMod2 M x = qubitEquivZMod2 M y + pauliXVec p
    · simp only [hxy, ↓reduceIte]
      refine Finset.prod_eq_one fun i _ => ?_
      have hi := congr_fun hxy i
      simp [qubitEquivZMod2, pauliXVec] at hi
      simp [hi]
    · simp only [hxy, ↓reduceIte]
      have hne : ∃ i : Fin M,
          bitEquivZMod2 (x i) ≠ bitEquivZMod2 (y i) + (pauliSympPair (p i)).1 := by
        by_contra h
        push Not at h
        exact hxy (funext h)
      rcases hne with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  · rw [← zmod2_neg_one_pow_sum]
    rfl

/-- Computational-basis permutation unitary `W_L |y⟩ = |L y⟩` induced by an invertible `𝔽₂`-linear
map `L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)`. -/
def linearPermUnitary {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  Matrix.of fun x y =>
    if qubitEquivZMod2 M x = L (qubitEquivZMod2 M y) then 1 else 0

/-- The permutation of computational basis vectors induced by the binary linear map. -/
private def basisPermutation {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) : Equiv.Perm (QubitBasis M) :=
  ((qubitEquivZMod2 M).trans L.toEquiv).trans (qubitEquivZMod2 M).symm

private theorem linearPermUnitary_eq_permMatrix {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    linearPermUnitary L = Matrix.permMatrixHom (R := ℂ) (basisPermutation L) := by
  ext x y
  change (if qubitEquivZMod2 M x = L (qubitEquivZMod2 M y) then (1 : ℂ) else 0) =
    (basisPermutation L).symm.toPEquiv.toMatrix x y
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
  have hp : qubitEquivZMod2 M x = L (qubitEquivZMod2 M y) ↔
      y = (basisPermutation L).symm x := by
    constructor
    · intro h
      apply (basisPermutation L).injective
      rw [Equiv.apply_symm_apply]
      apply (qubitEquivZMod2 M).injective
      simpa [basisPermutation] using h.symm
    · intro h
      have he := congr_arg (basisPermutation L) h
      rw [Equiv.apply_symm_apply] at he
      have he' := congr_arg (qubitEquivZMod2 M) he.symm
      simpa [basisPermutation] using he'
  simp [hp]

private theorem basisPermutation_inv {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    (basisPermutation L)⁻¹ = basisPermutation L.symm := rfl

private theorem basisPermutation_mul {M : ℕ}
    (L₁ L₂ : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    basisPermutation L₁ * basisPermutation L₂ = basisPermutation (L₂.trans L₁) := by
  ext x
  simp [basisPermutation, Equiv.Perm.mul_apply]

theorem linearPermUnitary_conjTranspose {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    (linearPermUnitary L)ᴴ = linearPermUnitary L.symm := by
  simp only [linearPermUnitary_eq_permMatrix, Matrix.permMatrixHom_apply,
    Matrix.conjTranspose_permMatrix, inv_inv, ← basisPermutation_inv]

theorem linearPermUnitary_mul {M : ℕ}
    (L₁ L₂ : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    linearPermUnitary L₁ * linearPermUnitary L₂ = linearPermUnitary (L₂.trans L₁) := by
  simp only [linearPermUnitary_eq_permMatrix, ← map_mul, basisPermutation_mul]

theorem linearPermUnitary_refl (M : ℕ) :
    linearPermUnitary (LinearEquiv.refl (ZMod 2) (Fin M → ZMod 2)) = 1 := by
  rw [linearPermUnitary_eq_permMatrix]
  have hp : basisPermutation (LinearEquiv.refl (ZMod 2) (Fin M → ZMod 2)) = 1 := by
    ext x
    simp [basisPermutation]
  rw [hp, map_one]

theorem linearPermUnitary_mem_unitaryGroup {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    linearPermUnitary L ∈ Matrix.unitaryGroup (QubitBasis M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, linearPermUnitary_conjTranspose,
    linearPermUnitary_mul, LinearEquiv.symm_trans_self, linearPermUnitary_refl]

theorem linearPermUnitary_conj_apply {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2))
    (A : Matrix (QubitBasis M) (QubitBasis M) ℂ) (x y : QubitBasis M) :
    (linearPermUnitary L * A * (linearPermUnitary L)ᴴ) x y =
      A ((qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M x)))
        ((qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M y))) := by
  rw [linearPermUnitary_conjTranspose]
  simp only [Matrix.mul_apply, linearPermUnitary, Matrix.of_apply]
  set x' : QubitBasis M := (qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M x))
  set y' : QubitBasis M := (qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M y))
  rw [Finset.sum_eq_single y']
  · have hy' : qubitEquivZMod2 M y' = L.symm (qubitEquivZMod2 M y) :=
      (qubitEquivZMod2 M).apply_symm_apply _
    simp only [hy', ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single x']
    · have hx' : qubitEquivZMod2 M x = L (qubitEquivZMod2 M x') := by
        dsimp only [x']
        rw [(qubitEquivZMod2 M).apply_symm_apply, LinearEquiv.apply_symm_apply]
      have h1 : (if qubitEquivZMod2 M x = L (qubitEquivZMod2 M x') then (1 : ℂ) else 0) = 1 := by simp [hx']
      rw [h1, one_mul]
    · intro u _ hu
      have hne : qubitEquivZMod2 M x ≠ L (qubitEquivZMod2 M u) := by
        intro hc
        apply hu
        apply (qubitEquivZMod2 M).injective
        rw [show qubitEquivZMod2 M x' = L.symm (qubitEquivZMod2 M x) from
          (qubitEquivZMod2 M).apply_symm_apply _, hc, LinearEquiv.symm_apply_apply]
      simp [hne]
    · intro h; exact (h (Finset.mem_univ x')).elim
  · intro v _ hv
    have hne : qubitEquivZMod2 M v ≠ L.symm (qubitEquivZMod2 M y) := by
      intro hc
      apply hv
      apply (qubitEquivZMod2 M).injective
      simpa [y'] using hc
    simp [hne]
  · intro h; exact (h (Finset.mem_univ y')).elim

theorem isDiagonalUnitary_conj_linearPermUnitary {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2))
    {Φ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hΦ : IsDiagonalUnitary M Φ) :
    IsDiagonalUnitary M (linearPermUnitary L * Φ * (linearPermUnitary L)ᴴ) := by
  rcases hΦ with ⟨θ, rfl⟩
  refine ⟨fun x => θ ((qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M x))), ?_⟩
  ext x y
  rw [linearPermUnitary_conj_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : (qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M x)) ≠
        (qubitEquivZMod2 M).symm (L.symm (qubitEquivZMod2 M y)) := by
      intro hc
      apply hxy
      exact (qubitEquivZMod2 M).injective (L.symm.injective ((qubitEquivZMod2 M).symm.injective hc))
    simp [hxy, hne]

/-- Dual inverse `L⁻ᵀ` of `L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)`. -/
def dualInvZMod2 {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2))
    (c : Fin M → ZMod 2) : Fin M → ZMod 2 :=
  fun i => ∑ j : Fin M, c j * L.symm (Pi.single i 1) j

theorem dualInvZMod2_dot {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2))
    (c y : Fin M → ZMod 2) :
    (∑ i : Fin M, dualInvZMod2 L c i * y i) = ∑ j : Fin M, c j * L.symm y j := by
  unfold dualInvZMod2
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy : y = ∑ i : Fin M, y i • Pi.single i (1 : ZMod 2) := by
    ext k
    simp [Pi.single_apply]
  have hLy : L.symm y j = ∑ i : Fin M, y i * L.symm (Pi.single i 1) j := by
    conv_lhs => rw [hy]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hLy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem prod_I_if_eq_pow {M : ℕ} (a c : Fin M → ZMod 2) :
    (∏ i : Fin M, if a i = 1 ∧ c i = 1 then Complex.I else 1) =
      Complex.I ^ ((Finset.univ.filter (fun i : Fin M => a i = 1 ∧ c i = 1)).card) := by
  rw [← Finset.prod_filter]
  simp

private theorem card_filter_and_mod2 {M : ℕ} (a c : Fin M → ZMod 2) :
    (((Finset.univ.filter (fun i : Fin M => a i = 1 ∧ c i = 1)).card : ℕ) : ZMod 2) =
      ∑ i : Fin M, a i * c i := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize a i = hai
  generalize c i = hci
  by_cases h1 : hai = 1
  · subst h1
    by_cases h2 : hci = 1
    · subst h2; norm_num
    · have h20 : hci = 0 := by fin_cases hci <;> first | rfl | exact (h2 rfl).elim
      subst h20; simp
  · have h10 : hai = 0 := by fin_cases hai <;> first | rfl | exact (h1 rfl).elim
    subst h10; simp [h1]

private theorem I_pow_eq_sign_mul_of_zmod2_eq {k₁ k₂ : ℕ}
    (h : (k₁ : ZMod 2) = (k₂ : ZMod 2)) :
    ∃ s : Bool, Complex.I ^ k₁ = (if s then (-1 : ℂ) else 1) * Complex.I ^ k₂ := by
  have hmod : k₁ % 2 = k₂ % 2 := by
    have hval := congr_arg ZMod.val h
    simpa [ZMod.val_natCast] using hval
  have hdecomp : ∀ k : ℕ, Complex.I ^ k = ((-1 : ℂ) ^ (k / 2)) * Complex.I ^ (k % 2) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 2]
    rw [pow_add, pow_mul, Complex.I_sq]
  rw [hdecomp k₁, hdecomp k₂, hmod]
  rcases Int.even_or_odd ((k₁ / 2 : ℕ) + (k₂ / 2 : ℕ) : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have hpow : (-1 : ℂ) ^ (k₁ / 2) = (-1 : ℂ) ^ (k₂ / 2) := by
      have h1 : (-1 : ℂ) ^ (k₁ / 2) * (-1 : ℂ) ^ (k₂ / 2) = 1 := by
        rw [← pow_add]
        have hev : Even (k₁ / 2 + k₂ / 2) := by
          refine ⟨m.toNat, ?_⟩
          omega
        exact Even.neg_one_pow hev
      have h2 : (-1 : ℂ) ^ (k₂ / 2) * (-1 : ℂ) ^ (k₂ / 2) = 1 := by
        rw [← pow_add]
        exact Even.neg_one_pow ⟨k₂ / 2, rfl⟩
      exact mul_right_cancel₀ (fun hc => by
        rw [hc, zero_mul] at h2; norm_num at h2) (h1.trans h2.symm)
    rw [hpow]
  · refine ⟨true, ?_⟩
    simp only [↓reduceIte]
    have hpow : (-1 : ℂ) ^ (k₁ / 2) = -((-1 : ℂ) ^ (k₂ / 2)) := by
      have h1 : (-1 : ℂ) ^ (k₁ / 2) * (-1 : ℂ) ^ (k₂ / 2) = -1 := by
        rw [← pow_add]
        have hodd : Odd (k₁ / 2 + k₂ / 2) := by
          refine ⟨m.toNat, ?_⟩
          omega
        exact Odd.neg_one_pow hodd
      have h2 : (-((-1 : ℂ) ^ (k₂ / 2))) * (-1 : ℂ) ^ (k₂ / 2) = -1 := by
        rw [neg_mul, ← pow_add, Even.neg_one_pow ⟨k₂ / 2, rfl⟩]
      exact mul_right_cancel₀ (fun hc => by
        rw [hc, mul_zero] at h2; norm_num at h2) (h1.trans h2.symm)
    rw [hpow]; ring

theorem linearPermUnitary_conj_pauliString {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2))
    (p : Fin M → Fin 4) :
    ∃ s : Bool,
      linearPermUnitary L * pauliString p * (linearPermUnitary L)ᴴ =
        (if s then (-1 : ℂ) else 1) •
          pauliString (fun i => sympPairToPauli (L (pauliXVec p) i, dualInvZMod2 L (pauliZVec p) i)) := by
  set q : Fin M → Fin 4 :=
    fun i => sympPairToPauli (L (pauliXVec p) i, dualInvZMod2 L (pauliZVec p) i)
  have hqX : pauliXVec q = L (pauliXVec p) := by
    funext i
    simp [pauliXVec, q, sympPairToPauli_right_inv]
  have hqZ : pauliZVec q = dualInvZMod2 L (pauliZVec p) := by
    funext i
    simp [pauliZVec, q, sympPairToPauli_right_inv]
  have hmod :
      (((Finset.univ.filter (fun i : Fin M => pauliXVec p i = 1 ∧ pauliZVec p i = 1)).card : ℕ) :
        ZMod 2) =
      (((Finset.univ.filter (fun i : Fin M => pauliXVec q i = 1 ∧ pauliZVec q i = 1)).card : ℕ) :
        ZMod 2) := by
    rw [card_filter_and_mod2, card_filter_and_mod2, hqX, hqZ]
    calc (∑ i : Fin M, pauliXVec p i * pauliZVec p i)
        = ∑ i : Fin M, pauliZVec p i * L.symm (L (pauliXVec p)) i := by
            simp [mul_comm]
      _ = ∑ i : Fin M, dualInvZMod2 L (pauliZVec p) i * L (pauliXVec p) i :=
            (dualInvZMod2_dot L (pauliZVec p) (L (pauliXVec p))).symm
      _ = ∑ i : Fin M, L (pauliXVec p) i * dualInvZMod2 L (pauliZVec p) i := by
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rcases I_pow_eq_sign_mul_of_zmod2_eq hmod with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  ext x y
  rw [linearPermUnitary_conj_apply, pauliString_entry_zmod2, Matrix.smul_apply, smul_eq_mul,
    pauliString_entry_zmod2]
  simp only [Equiv.apply_symm_apply]
  have hcond : (L.symm (qubitEquivZMod2 M x) = L.symm (qubitEquivZMod2 M y) + pauliXVec p) ↔
      (qubitEquivZMod2 M x = qubitEquivZMod2 M y + pauliXVec q) := by
    rw [hqX]
    constructor
    · intro h
      have h' := congr_arg L h
      simpa [map_add] using h'
    · intro h
      have h' := congr_arg L.symm h
      simpa [map_add] using h'
  have hdot : (∑ i : Fin M, pauliZVec p i * L.symm (qubitEquivZMod2 M y) i) =
      ∑ i : Fin M, pauliZVec q i * qubitEquivZMod2 M y i := by
    rw [hqZ, dualInvZMod2_dot]
  rw [prod_I_if_eq_pow (pauliXVec p) (pauliZVec p),
    prod_I_if_eq_pow (pauliXVec q) (pauliZVec q), hs, hdot]
  by_cases hc : qubitEquivZMod2 M x = qubitEquivZMod2 M y + pauliXVec q
  · have hc' : L.symm (qubitEquivZMod2 M x) = L.symm (qubitEquivZMod2 M y) + pauliXVec p :=
      hcond.mpr hc
    have hL1 : (if L.symm (qubitEquivZMod2 M x) = L.symm (qubitEquivZMod2 M y) + pauliXVec p
        then (1 : ℂ) else 0) = 1 := by simp [hc']
    have hR1 : (if qubitEquivZMod2 M x = qubitEquivZMod2 M y + pauliXVec q
        then (1 : ℂ) else 0) = 1 := by simp [hc]
    rw [hL1, hR1]
    ring
  · have hc' : ¬ (L.symm (qubitEquivZMod2 M x) = L.symm (qubitEquivZMod2 M y) + pauliXVec p) :=
      fun h => hc (hcond.mp h)
    simp [hc, hc']

theorem isCliffordUnitary_linearPermUnitary {M : ℕ}
    (L : (Fin M → ZMod 2) ≃ₗ[ZMod 2] (Fin M → ZMod 2)) :
    IsCliffordUnitary M (linearPermUnitary L) :=
  ⟨linearPermUnitary_mem_unitaryGroup L, fun p =>
    let ⟨s, hs⟩ := linearPermUnitary_conj_pauliString L p
    ⟨s, _, hs⟩⟩

end TruthMines.Core.InformationTheory.Quantum
