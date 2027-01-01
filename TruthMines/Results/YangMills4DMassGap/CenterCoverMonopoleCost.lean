/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverCubeBianchi
public import Mathlib.Topology.MetricSpace.Basic

/-! # Local action cost of a nontrivial central monopole

The true six-face Bianchi word bounds the distance of the charge by the
sum of the six canonical distances, for a bi-invariant metric. This is
the deterministic part of the chessboard--Peierls argument, independent
of measurability of a choice of Dirichlet-cell lift.
-/

@[expose] public section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators

variable {L : Fin 4 → ℕ} {H : Type} [Group H]
variable {A : Type*} [AddCommGroup A]

/-- All six actual faces of the cube, each with positive orientation. -/
def cubeFaces (x : Site4D L) {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    Fin 6 → Plaquette4D L :=
  ![cubeFace x i j hij, cubeFace (shiftSite x j) i k (hij.trans hjk),
    cubeFace x j k hjk, cubeFace (shiftSite x k) i j hij,
    cubeFace x i k (hij.trans hjk), cubeFace (shiftSite x i) j k hjk]

section Metric

variable [PseudoMetricSpace H]
variable (hleft : ∀ g a b : H, dist (g*a) (g*b) = dist a b)
variable (hright : ∀ g a b : H, dist (a*g) (b*g) = dist a b)

include hleft

private theorem dist_mul_one_le (a b : H) : dist 1 (a*b) ≤ dist 1 a + dist 1 b := by
  have he : dist a (a*b) = dist 1 b := by simpa only [mul_one] using hleft a 1 b
  exact (dist_triangle 1 a (a*b)).trans_eq (by rw [he])

private theorem dist_inv_one (a : H) : dist 1 a⁻¹ = dist 1 a := by
  have he := hleft a 1 a⁻¹
  simpa [dist_comm] using he.symm

include hright

private theorem dist_conj_one (a b : H) : dist 1 (a*b*a⁻¹) = dist 1 b := by
  have he := hright a⁻¹ a (a*b)
  rw [mul_inv_cancel] at he
  exact he.trans (by simpa only [mul_one] using hleft a 1 b)

/-- The actual based Bianchi product has length no more than the six
face lengths. -/
theorem cubeFaceWord_dist_le (U : Link4D L → H) (F : Plaquette4D L → H)
    (x : Site4D L) {i j k : Fin 4} (hij : i < j) (hjk : j < k) :
    dist 1 (cubeFaceWord U F x hij hjk) ≤ ∑ a : Fin 6, dist 1 (F (cubeFaces x hij hjk a)) := by
  let P := cubeFaces x hij hjk
  let a := F (P 0)
  let b := U (x,j) * F (P 1) * (U (x,j))⁻¹
  let c := F (P 2)
  let d := U (x,k) * (F (P 3))⁻¹ * (U (x,k))⁻¹
  let e := (F (P 4))⁻¹
  let f := U (x,i) * (F (P 5))⁻¹ * (U (x,i))⁻¹
  change dist 1 (a*b*c*d*e*f) ≤ _
  have hab := dist_mul_one_le hleft a b
  have hc := dist_mul_one_le hleft (a*b) c
  have hd := dist_mul_one_le hleft (a*b*c) d
  have he := dist_mul_one_le hleft (a*b*c*d) e
  have hf := dist_mul_one_le hleft (a*b*c*d*e) f
  calc
    _ ≤ dist 1 a + dist 1 b + dist 1 c + dist 1 d + dist 1 e + dist 1 f := by linarith
    _ = _ := by
      dsimp only [a,b,c,d,e,f]
      rw [dist_conj_one hleft hright,dist_conj_one hleft hright,
        dist_inv_one hleft,dist_inv_one hleft,dist_conj_one hleft hright,dist_inv_one hleft]
      simp [Fin.sum_univ_succ,P]
      ring

/-- Every nonzero actual charge forces a face at distance at least D/6
from identity after the central lift is removed. The separation D applies
to the actual nontrivial central elements, not to the whole group. -/
theorem monopole_exists_large_face (z : Multiplicative A →* H)
    (hc : ∀ a : A, ∀ g : H, g * z (Multiplicative.ofAdd a) = z (Multiplicative.ofAdd a) * g)
    {D : ℝ} (hD : ∀ a : A, a ≠ 0 → D ≤ dist 1 (z (Multiplicative.ofAdd a)))
    (U : Link4D L → H) (σ : Plaquette4D L → A)
    (x : Site4D L) {i j k : Fin 4} (hij : i < j) (hjk : j < k)
    (hm : cubeCharge σ x i j k ≠ 0) :
    ∃ a : Fin 6, D/6 ≤ dist 1
      (centralAct z (-σ (cubeFaces x hij hjk a)) (plaquetteHolonomyG U (cubeFaces x hij hjk a))) := by
  have h := cubeFaceWord_dist_le hleft hright U
    (fun p => centralAct z (-σ p) (plaquetteHolonomyG U p)) x hij hjk
  rw [cubeFaceWord_canonicalLift z hc] at h
  have hh := (hD _ hm).trans h
  by_contra! hn
  have hlt := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
    (fun a _ => hn a)
  simp at hlt
  linarith

/-- A local monopole costs at least κ in the sum of the six actual face
actions, assuming the genuine action cost at the indicated distance.
For canonical Dirichlet lifts this hypothesis is the compactness
minimum of the faithful quotient Wilson action. -/
theorem monopole_cube_action_floor (z : Multiplicative A →* H)
    (hc : ∀ a : A, ∀ g : H, g * z (Multiplicative.ofAdd a) = z (Multiplicative.ofAdd a) * g)
    {D κ : ℝ} (hD : ∀ a : A, a ≠ 0 → D ≤ dist 1 (z (Multiplicative.ofAdd a)))
    (U : Link4D L → H) (σ : Plaquette4D L → A) (E : Plaquette4D L → ℝ)
    (hE : ∀ p, 0 ≤ E p)
    (hcost : ∀ p, D/6 ≤ dist 1 (centralAct z (-σ p) (plaquetteHolonomyG U p)) → κ ≤ E p)
    (x : Site4D L) {i j k : Fin 4} (hij : i < j) (hjk : j < k)
    (hm : cubeCharge σ x i j k ≠ 0) :
    κ ≤ ∑ a : Fin 6, E (cubeFaces x hij hjk a) := by
  obtain ⟨a,ha⟩ := monopole_exists_large_face hleft hright z hc hD U σ x hij hjk hm
  exact (hcost _ ha).trans (Finset.single_le_sum (fun q _ => hE _) (Finset.mem_univ a))

end Metric

end TruthMines.Results.YangMills4DMassGap.CenterCover
