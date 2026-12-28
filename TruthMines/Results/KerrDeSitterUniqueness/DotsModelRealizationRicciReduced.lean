/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationMatrixJets
import Mathlib.Tactic

/-! # Reduced actual Ricci for a conformal circular base.

These algebraic identities express the full coordinate Ricci
contractions in terms of the two-dimensional base Ricci, the
matrix Hessian of the Killing Gram block and its first derivatives.
They are identities in the block jets, not Einstein assumptions. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open ScalarJet

def conformalQJet (s : ScalarJet) (kx ky : ℝ) : JetMatrix :=
  jetSym (mul (const (kx^2)) s) (const 0) (mul (const (ky^2)) s)
def conformalInv (s kx ky : ℝ) : OrbitMatrix := sym2 ((kx^2*s)⁻¹) 0 ((ky^2*s)⁻¹)

def conformalBaseRicci (s : ScalarJet) (kx ky : ℝ) : OrbitMatrix :=
  let lxx := s.dd 0 0/s.v - (s.d 0/s.v)^2
  let lyy := s.dd 1 1/s.v - (s.d 1/s.v)^2
  sym2 (-(lxx+(kx/ky)^2*lyy)/2) 0 (-(lyy+(ky/kx)^2*lxx)/2)

def reducedHorizontal (s : ScalarJet) (kx ky : ℝ) (ig : OrbitMatrix)
    (G : JetMatrix) (i j : OrbitSlot) : ℝ :=
  let iq := conformalInv s.v kx ky
  let dq := jetFirst (conformalQJet s kx ky)
  let dG := jetFirst G
  let ddG := jetSecond G
  conformalBaseRicci s kx ky i j -
    (ig * covHess iq dq dG ddG j i).trace/2 +
    (ig*dG j*ig*dG i).trace/4

def reducedCyclic (s : ScalarJet) (kx ky : ℝ) (ig : OrbitMatrix)
    (G : JetMatrix) (i j : OrbitSlot) : ℝ :=
  let iq := conformalInv s.v kx ky
  let dG := jetFirst G
  let ddG := jetSecond G
  ∑ k : OrbitSlot, iq k k * (-(ddG k k i j)/2 -
    (ig*dG k).trace*dG k i j/4+(dG k*ig*dG k) i j/2)

theorem ricci_mixed_left (iq ig : OrbitMatrix) (dq dG : OrbitSlot→OrbitMatrix)
    (ddQ ddG : OrbitSlot→OrbitSlot→OrbitMatrix) (i j : OrbitSlot) :
    ricciJet iq ig dq dG ddQ ddG (.inl i) (.inr j)=0 := by
  simp [ricciJet,blockRate,blockSymbol,Fintype.sum_sum_type]

theorem ricci_mixed_right (iq ig : OrbitMatrix) (dq dG : OrbitSlot→OrbitMatrix)
    (ddQ ddG : OrbitSlot→OrbitSlot→OrbitMatrix) (i j : OrbitSlot) :
    ricciJet iq ig dq dG ddQ ddG (.inr i) (.inl j)=0 := by
  simp [ricciJet,blockRate,blockSymbol,Fintype.sum_sum_type]

set_option maxHeartbeats 600000 in
private theorem conformal_horizontal_00
    (s g₀ g₁ g₂ : ScalarJet) (kx ky i₀ i₁ i₂ : ℝ)
    (hs : s.v≠0) (hx : kx≠0) (hy : ky≠0) (hdd : s.dd 0 1=s.dd 1 0) :
    let Q := conformalQJet s kx ky
    let G := jetSym g₀ g₁ g₂
    let ig := sym2 i₀ i₁ i₂
    ricciJet (conformalInv s.v kx ky) ig (jetFirst Q) (jetFirst G) (jetSecond Q) (jetSecond G) (.inl 0) (.inl 0) =
      reducedHorizontal s kx ky ig G 0 0 := by
  dsimp only
  simp [ricciJet,blockRate,blockSymbol,reducedHorizontal,conformalBaseRicci,covHess,baseΓ,
    conformalQJet,conformalInv,jetFirst,jetSecond,jetSym,ScalarJet.mul,ScalarJet.const,
    Matrix.trace,Matrix.neg_apply,
    Fintype.sum_sum_type,Fin.sum_univ_two,sym2,hdd,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul]
  field_simp [hs,hx,hy]
  ring_nf

set_option maxHeartbeats 600000 in
private theorem conformal_horizontal_01
    (s g₀ g₁ g₂ : ScalarJet) (kx ky i₀ i₁ i₂ : ℝ)
    (hs : s.v≠0) (hx : kx≠0) (hy : ky≠0) (hdd : s.dd 0 1=s.dd 1 0) :
    let Q := conformalQJet s kx ky
    let G := jetSym g₀ g₁ g₂
    let ig := sym2 i₀ i₁ i₂
    ricciJet (conformalInv s.v kx ky) ig (jetFirst Q) (jetFirst G) (jetSecond Q) (jetSecond G) (.inl 0) (.inl 1) =
      reducedHorizontal s kx ky ig G 0 1 := by
  dsimp only
  simp [ricciJet,blockRate,blockSymbol,reducedHorizontal,conformalBaseRicci,covHess,baseΓ,
    conformalQJet,conformalInv,jetFirst,jetSecond,jetSym,ScalarJet.mul,ScalarJet.const,
    Matrix.trace,Matrix.neg_apply,
    Fintype.sum_sum_type,Fin.sum_univ_two,sym2,hdd,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul]
  field_simp [hs,hx,hy]
  ring_nf

set_option maxHeartbeats 600000 in
private theorem conformal_horizontal_10
    (s g₀ g₁ g₂ : ScalarJet) (kx ky i₀ i₁ i₂ : ℝ)
    (hs : s.v≠0) (hx : kx≠0) (hy : ky≠0) (hdd : s.dd 0 1=s.dd 1 0) :
    let Q := conformalQJet s kx ky
    let G := jetSym g₀ g₁ g₂
    let ig := sym2 i₀ i₁ i₂
    ricciJet (conformalInv s.v kx ky) ig (jetFirst Q) (jetFirst G) (jetSecond Q) (jetSecond G) (.inl 1) (.inl 0) =
      reducedHorizontal s kx ky ig G 1 0 := by
  dsimp only
  simp [ricciJet,blockRate,blockSymbol,reducedHorizontal,conformalBaseRicci,covHess,baseΓ,
    conformalQJet,conformalInv,jetFirst,jetSecond,jetSym,ScalarJet.mul,ScalarJet.const,
    Matrix.trace,Matrix.neg_apply,
    Fintype.sum_sum_type,Fin.sum_univ_two,sym2,hdd,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul]
  field_simp [hs,hx,hy]
  ring_nf

set_option maxHeartbeats 600000 in
private theorem conformal_horizontal_11
    (s g₀ g₁ g₂ : ScalarJet) (kx ky i₀ i₁ i₂ : ℝ)
    (hs : s.v≠0) (hx : kx≠0) (hy : ky≠0) (hdd : s.dd 0 1=s.dd 1 0) :
    let Q := conformalQJet s kx ky
    let G := jetSym g₀ g₁ g₂
    let ig := sym2 i₀ i₁ i₂
    ricciJet (conformalInv s.v kx ky) ig (jetFirst Q) (jetFirst G) (jetSecond Q) (jetSecond G) (.inl 1) (.inl 1) =
      reducedHorizontal s kx ky ig G 1 1 := by
  dsimp only
  simp [ricciJet,blockRate,blockSymbol,reducedHorizontal,conformalBaseRicci,covHess,baseΓ,
    conformalQJet,conformalInv,jetFirst,jetSecond,jetSym,ScalarJet.mul,ScalarJet.const,
    Matrix.trace,Matrix.neg_apply,
    Fintype.sum_sum_type,Fin.sum_univ_two,sym2,hdd,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul]
  field_simp [hs,hx,hy]
  ring_nf

theorem ricci_conformal_horizontal (s g₀ g₁ g₂ : ScalarJet) (kx ky i₀ i₁ i₂ : ℝ)
    (hs : s.v≠0) (hx : kx≠0) (hy : ky≠0) (hdd : s.dd 0 1=s.dd 1 0) (i j : OrbitSlot) :
    let Q := conformalQJet s kx ky
    let G := jetSym g₀ g₁ g₂
    let ig := sym2 i₀ i₁ i₂
    ricciJet (conformalInv s.v kx ky) ig (jetFirst Q) (jetFirst G) (jetSecond Q) (jetSecond G) (.inl i) (.inl j) =
      reducedHorizontal s kx ky ig G i j := by
  fin_cases i <;> fin_cases j
  · exact conformal_horizontal_00 s g₀ g₁ g₂ kx ky i₀ i₁ i₂ hs hx hy hdd
  · exact conformal_horizontal_01 s g₀ g₁ g₂ kx ky i₀ i₁ i₂ hs hx hy hdd
  · exact conformal_horizontal_10 s g₀ g₁ g₂ kx ky i₀ i₁ i₂ hs hx hy hdd
  · exact conformal_horizontal_11 s g₀ g₁ g₂ kx ky i₀ i₁ i₂ hs hx hy hdd

set_option maxHeartbeats 600000 in
private theorem conformal_cyclic_00
    (s g₀ g₁ g₂ : ScalarJet) (kx ky i₀ i₁ i₂ : ℝ)
    (hs : s.v≠0) (hx : kx≠0) (hy : ky≠0)  :
    let Q := conformalQJet s kx ky
    let G := jetSym g₀ g₁ g₂
    let ig := sym2 i₀ i₁ i₂
    ricciJet (conformalInv s.v kx ky) ig (jetFirst Q) (jetFirst G) (jetSecond Q) (jetSecond G) (.inr 0) (.inr 0) =
      reducedCyclic s kx ky ig G 0 0 := by
  dsimp only
  simp [ricciJet,blockRate,blockSymbol,reducedCyclic,
    conformalQJet,conformalInv,jetFirst,jetSecond,jetSym,ScalarJet.mul,ScalarJet.const,
    Matrix.mul_apply,Matrix.trace,Matrix.neg_apply,
    Fintype.sum_sum_type,Fin.sum_univ_two,sym2,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul]
  field_simp [hs,hx,hy]
  ring_nf

set_option maxHeartbeats 600000 in
private theorem conformal_cyclic_01
    (s g₀ g₁ g₂ : ScalarJet) (kx ky i₀ i₁ i₂ : ℝ)
    (hs : s.v≠0) (hx : kx≠0) (hy : ky≠0)  :
    let Q := conformalQJet s kx ky
    let G := jetSym g₀ g₁ g₂
    let ig := sym2 i₀ i₁ i₂
    ricciJet (conformalInv s.v kx ky) ig (jetFirst Q) (jetFirst G) (jetSecond Q) (jetSecond G) (.inr 0) (.inr 1) =
      reducedCyclic s kx ky ig G 0 1 := by
  dsimp only
  simp [ricciJet,blockRate,blockSymbol,reducedCyclic,
    conformalQJet,conformalInv,jetFirst,jetSecond,jetSym,ScalarJet.mul,ScalarJet.const,
    Matrix.mul_apply,Matrix.trace,Matrix.neg_apply,
    Fintype.sum_sum_type,Fin.sum_univ_two,sym2,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul]
  field_simp [hs,hx,hy]
  ring_nf

set_option maxHeartbeats 600000 in
private theorem conformal_cyclic_10
    (s g₀ g₁ g₂ : ScalarJet) (kx ky i₀ i₁ i₂ : ℝ)
    (hs : s.v≠0) (hx : kx≠0) (hy : ky≠0)  :
    let Q := conformalQJet s kx ky
    let G := jetSym g₀ g₁ g₂
    let ig := sym2 i₀ i₁ i₂
    ricciJet (conformalInv s.v kx ky) ig (jetFirst Q) (jetFirst G) (jetSecond Q) (jetSecond G) (.inr 1) (.inr 0) =
      reducedCyclic s kx ky ig G 1 0 := by
  dsimp only
  simp [ricciJet,blockRate,blockSymbol,reducedCyclic,
    conformalQJet,conformalInv,jetFirst,jetSecond,jetSym,ScalarJet.mul,ScalarJet.const,
    Matrix.mul_apply,Matrix.trace,Matrix.neg_apply,
    Fintype.sum_sum_type,Fin.sum_univ_two,sym2,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul]
  field_simp [hs,hx,hy]
  ring_nf

set_option maxHeartbeats 600000 in
private theorem conformal_cyclic_11
    (s g₀ g₁ g₂ : ScalarJet) (kx ky i₀ i₁ i₂ : ℝ)
    (hs : s.v≠0) (hx : kx≠0) (hy : ky≠0)  :
    let Q := conformalQJet s kx ky
    let G := jetSym g₀ g₁ g₂
    let ig := sym2 i₀ i₁ i₂
    ricciJet (conformalInv s.v kx ky) ig (jetFirst Q) (jetFirst G) (jetSecond Q) (jetSecond G) (.inr 1) (.inr 1) =
      reducedCyclic s kx ky ig G 1 1 := by
  dsimp only
  simp [ricciJet,blockRate,blockSymbol,reducedCyclic,
    conformalQJet,conformalInv,jetFirst,jetSecond,jetSym,ScalarJet.mul,ScalarJet.const,
    Matrix.mul_apply,Matrix.trace,Matrix.neg_apply,
    Fintype.sum_sum_type,Fin.sum_univ_two,sym2,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,smul_eq_mul]
  field_simp [hs,hx,hy]
  ring_nf

theorem ricci_conformal_cyclic (s g₀ g₁ g₂ : ScalarJet) (kx ky i₀ i₁ i₂ : ℝ)
    (hs : s.v≠0) (hx : kx≠0) (hy : ky≠0)  (i j : OrbitSlot) :
    let Q := conformalQJet s kx ky
    let G := jetSym g₀ g₁ g₂
    let ig := sym2 i₀ i₁ i₂
    ricciJet (conformalInv s.v kx ky) ig (jetFirst Q) (jetFirst G) (jetSecond Q) (jetSecond G) (.inr i) (.inr j) =
      reducedCyclic s kx ky ig G i j := by
  fin_cases i <;> fin_cases j
  · exact conformal_cyclic_00 s g₀ g₁ g₂ kx ky i₀ i₁ i₂ hs hx hy
  · exact conformal_cyclic_01 s g₀ g₁ g₂ kx ky i₀ i₁ i₂ hs hx hy
  · exact conformal_cyclic_10 s g₀ g₁ g₂ kx ky i₀ i₁ i₂ hs hx hy
  · exact conformal_cyclic_11 s g₀ g₁ g₂ kx ky i₀ i₁ i₂ hs hx hy

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
