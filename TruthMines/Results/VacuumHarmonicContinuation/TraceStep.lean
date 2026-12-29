module

public import TruthMines.Results.VacuumHarmonicContinuation.Transposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Differentiating the wave operator and the crossed contraction -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

def tr (A : Arr (r+2)) : Arr r := fun I =>
  ∑ a, sign a * A (Fin.cons a (Fin.cons a I))

def crossTr (A : Arr (r+3)) : Arr (r+1) := fun I =>
  ∑ a, sign a * A (Fin.cons a (Fin.cons (I 0) (Fin.cons a (Fin.tail I))))

theorem crossTr_head (A : Arr (r+3)) (b : Idx) (I : Fin r → Idx) :
    crossTr A (Fin.cons b I) = ∑ a, sign a * A (Fin.cons a (Fin.cons b (Fin.cons a I))) := by
  simp only [crossTr,Fin.cons_zero,Fin.tail_cons]

theorem tr_slots {G : Axes} (hs : skew G) (A : Arr (r+2)) :
    tr (slots G A) = slots G (tr A) := by
  funext I
  have hx : tr A = fun K => ∑ j, sign j * row (row A j) j K := rfl
  conv_rhs => rw [hx,slots_fin G (fun j => row (row A j) j) sign]
  unfold tr
  simp_rw [slots_two_heads,← add_assoc,mul_add (sign _),Finset.sum_add_distrib]
  have hz := hs.signed_sum (fun a b => row (row A a) b I)
  simp only [mul_add,Finset.sum_add_distrib] at hz
  linarith only [hz]

theorem cross_slots {G : Axes} (hs : skew G) (A : Arr (r+3)) :
    crossTr (slots G A) = slots G (crossTr A) := by
  funext M
  suffices ∀ (b : Idx) (I : Fin r → Idx),
      crossTr (slots G A) (Fin.cons b I) = slots G (crossTr A) (Fin.cons b I) by
    simpa only [Fin.cons_self_tail] using this (M 0) (Fin.tail M)
  intro b I
  let P (i j k : Idx) := row (row (row A i) j) k
  have hh : row (crossTr A) b = fun K => ∑ j, sign j * P j b j K :=
    funext (crossTr_head A b)
  have hc : (∑ k, G b k * ∑ a, sign a * P a k a I) =
      ∑ a, sign a * ∑ k, G b k * P a k a I := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [crossTr_head,slots_cons,hh,slots_fin G (fun j => P j b j) sign]
  simp_rw [crossTr_head,slots_two_heads,slots_cons]
  have hz := hs.signed_sum (fun a k => P a b k I)
  dsimp only [P,row] at hc hz ⊢
  simp only [mul_add (sign _),Finset.sum_add_distrib] at hz ⊢
  linarith only [hz,hc]

theorem Step.contract {A : Field (r+2)} {B : Arr (r+2)} (ha : Step g p d A B)
    (hs : skew (gamma g p d)) : Step g p d (fun q => tr (A q)) (tr B) := by
  intro I
  rw [← tr_slots hs]
  unfold tr
  simp only [← Finset.sum_add_distrib,← mul_add]
  exact Rate.sum fun a => (ha (Fin.cons a (Fin.cons a I))).scale (sign a)

theorem Step.cross {A : Field (r+3)} {B : Arr (r+3)} (ha : Step g p d A B)
    (hs : skew (gamma g p d)) : Step g p d (fun q => crossTr (A q)) (crossTr B) := by
  intro I
  rw [← cross_slots hs]
  unfold crossTr
  simp only [← Finset.sum_add_distrib,← mul_add]
  exact Rate.sum fun a => (ha (Fin.cons a (Fin.cons (I 0) (Fin.cons a (Fin.tail I))))).scale (sign a)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
