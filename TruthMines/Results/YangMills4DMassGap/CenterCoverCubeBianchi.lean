/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverPartition
public import Mathlib.Tactic.Group

/-! # Nonabelian cube Bianchi with central plaquette lifts

The six actual faces form the Bianchi word obtained by cycling through
the six permutations of three link directions. The signed monopole
cochain measures exactly the central remainder after removing the
chosen lift on each face. No probabilistic reflection claim enters here.
-/

@[expose] public section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner (PlaneAxes plaquette planeAxesSet)
open scoped BigOperators

variable {L : Fin 4 → ℕ} {H : Type} [Group H]
variable {A : Type*} [AddCommGroup A]

/-- The six positively oriented faces at the two positions of each plane. -/
def cubeFace (x : Site4D L) (i j : Fin 4) (h : i < j) : Plaquette4D L :=
  plaquette x ⟨(i,j),h⟩

/-- A based product of six faces, parallel transporting the three
opposite faces to the base vertex. Signs are the actual oriented ones. -/
def cubeFaceWord (U : Link4D L → H) (F : Plaquette4D L → H)
    (x : Site4D L) {i j k : Fin 4} (hij : i < j) (hjk : j < k) : H :=
  F (cubeFace x i j hij) *
    (U (x,j) * F (cubeFace (shiftSite x j) i k (hij.trans hjk)) * (U (x,j))⁻¹) *
    F (cubeFace x j k hjk) *
    (U (x,k) * (F (cubeFace (shiftSite x k) i j hij))⁻¹ * (U (x,k))⁻¹) *
    (F (cubeFace x i k (hij.trans hjk)))⁻¹ *
    (U (x,i) * (F (cubeFace (shiftSite x i) j k hjk))⁻¹ * (U (x,i))⁻¹)

/-- Exact path-word telescoping on the actual Wilson cube. -/
theorem cubeFaceWord_holonomy (U : Link4D L → H)
    (x : Site4D L) {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    cubeFaceWord U (plaquetteHolonomyG U) x hij hjk = 1 := by
  unfold cubeFaceWord cubeFace plaquette plaquetteHolonomyG
  dsimp only
  rw [shiftSite_comm x j i,shiftSite_comm x k i,shiftSite_comm x k j]
  group

/-- The coefficient of δσ on the positively oriented cube, computed
by the literal signed torus cochain differential. -/
def cubeCharge (σ : Plaquette4D L → A) (x : Site4D L) (i j k : Fin 4) : A :=
  monopoleHom σ {i,j,k} x

private theorem incidence_triple : ∀ i j k : Fin 4, i < j → j < k →
    incidence i {i,j,k} = 1 ∧ incidence j {i,j,k} = -1 ∧ incidence k {i,j,k} = 1 := by
  decide

theorem cubeCharge_formula (σ : Plaquette4D L → A)
    (x : Site4D L) {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    cubeCharge σ x i j k =
      (σ (cubeFace (shiftSite x i) j k hjk) - σ (cubeFace x j k hjk)) -
      (σ (cubeFace (shiftSite x j) i k (hij.trans hjk)) -
        σ (cubeFace x i k (hij.trans hjk))) +
      (σ (cubeFace (shiftSite x k) i j hij) - σ (cubeFace x i j hij)) := by
  have hik := hij.trans hjk
  have hi : i ∉ ({j,k} : Finset (Fin 4)) := by simp [hij.ne,hik.ne]
  have hj : j ∉ ({k} : Finset (Fin 4)) := by simp [hjk.ne]
  unfold cubeCharge monopoleHom
  change delta (faceForm σ) {i,j,k} x = _
  unfold delta
  rw [Finset.sum_insert hi,Finset.sum_insert hj,Finset.sum_singleton,Finset.erase_insert hi]
  have heJ : ({i,j,k} : Finset (Fin 4)).erase j = {i,k} := by ext a; simp; aesop
  have heK : ({i,j,k} : Finset (Fin 4)).erase k = {i,j} := by ext a; simp; aesop
  rw [heJ,heK,(incidence_triple i j k hij hjk).1,
    (incidence_triple i j k hij hjk).2.1,(incidence_triple i j k hij hjk).2.2]
  unfold axisDiff
  simp only [show ({j,k} : Finset (Fin 4)) = planeAxesSet (⟨(j,k),hjk⟩ : PlaneAxes) from rfl,
    show ({i,k} : Finset (Fin 4)) = planeAxesSet (⟨(i,k),hik⟩ : PlaneAxes) from rfl,
    show ({i,j} : Finset (Fin 4)) = planeAxesSet (⟨(i,j),hij⟩ : PlaneAxes) from rfl,
    faceForm_plane,one_smul,neg_one_zsmul,cubeFace]
  abel

private theorem act_conj (j : Multiplicative A →* H)
    (hc : ∀ a : A, ∀ g : H, g * j (Multiplicative.ofAdd a) = j (Multiplicative.ofAdd a) * g)
    (a : A) (g h : H) :
    h * centralAct j a g * h⁻¹ = centralAct j a (h*g*h⁻¹) := by
  unfold centralAct
  rw [← mul_assoc, hc a h]
  simp [mul_assoc]

/-- Bianchi in the chosen lifted faces: the remaining word equals the
actual central charge, including for non-binary coefficients. -/
theorem cubeFaceWord_canonicalLift (z : Multiplicative A →* H)
    (hc : ∀ a : A, ∀ g : H, g * z (Multiplicative.ofAdd a) = z (Multiplicative.ofAdd a) * g)
    (U : Link4D L → H) (σ : Plaquette4D L → A)
    (x : Site4D L) {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    cubeFaceWord U (fun p => centralAct z (-σ p) (plaquetteHolonomyG U p)) x hij hjk =
      z (Multiplicative.ofAdd (cubeCharge σ x i j k)) := by
  have hw := cubeFaceWord_holonomy U x hij hjk
  unfold cubeFaceWord at hw ⊢
  simp only [centralAct_inv z hc,act_conj z hc,centralAct_mul z hc,neg_neg]
  rw [hw,cubeCharge_formula σ x hij hjk]
  unfold centralAct
  rw [mul_one]
  congr 2
  abel

end TruthMines.Results.YangMills4DMassGap.CenterCover
