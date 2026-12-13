module

public import TruthMines.FourierTail.Cells
public import TruthMines.CriticalFourierDisk.Mixture
public import TruthMines.FourierTail.Nearest

/-!
# Transport a matched grid inside a cell
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

open CriticalFourierDisk.Examples FourierTransport.Sharp SlicingSharpness

variable {d : ℕ} {a b k : ℝ} {M : Budget a b}
  {t g : ℕ → ℝ} {c : ℕ → Space d} {L v : ℕ → ℝ}

structure Match (d : ℕ) (v : ℝ) where
  U : Pair d
  placed : Placed U v
  small : v ≤ 1
  plan : Measure (Space d × Space d)
  prob : IsProbabilityMeasure plan
  left : plan.fst = U.l.μ
  right : plan.snd = U.r.μ
  dist_eq : ∀ᵐ z ∂plan, dist z.1 z.2 = v

attribute [instance] Match.prob

lemma exists_match (d n : ℕ) [NeZero d] {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    ∃ V : Match d (Sharp.spacing d n * r),
      ∀ ξ, ‖V.U.diff ξ‖ ≤ 4 * r^loss d * min 1 ((r*‖ξ‖)^(n+1)) := by
  obtain ⟨U,⟨γ,hγ,hl,hr',he⟩,hp,hf⟩ := matched_mesh d n hr hu
  have hs : Sharp.spacing d n ≤ 1 :=
    Sharp.spacing_le d n
  exact ⟨⟨U,hp,(mul_le_of_le_one_left hr.le hs).trans hu,γ,hγ,hl,hr',he⟩,hf⟩

namespace Match

variable {s : ℝ} (V : Match d s) (w : Space d) (R : ℝ)

def push (w : Space d) (R : ℝ) (z : Space d × Space d) :=
  (place w R z.1, place w R z.2)

@[fun_prop] lemma measurable_push : Measurable (push w R) := by
  unfold push
  fun_prop

def joint := V.plan.map (push w R)

instance joint_prob : IsProbabilityMeasure (V.joint w R) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_push w R).aemeasurable).mpr inferInstance

lemma fst : (V.joint w R).fst = copy w R V.U.l := by
  rw [copy,← V.left,Measure.fst,Measure.fst,joint,
    Measure.map_map measurable_fst (measurable_push ..),
    Measure.map_map (measurable_place ..) measurable_fst]
  rfl

lemma snd : (V.joint w R).snd = copy w R V.U.r := by
  rw [copy,← V.right,Measure.snd,Measure.snd,joint,
    Measure.map_map measurable_snd (measurable_push ..),
    Measure.map_map (measurable_place ..) measurable_snd]
  rfl

lemma step (hR : 0 < R) : ∀ᵐ z ∂V.joint w R, dist z.1 z.2 = R * s := by
  apply (ae_map_iff (measurable_push w R).aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)).mpr
  filter_upwards [V.dist_eq] with z hz
  simp only [push,placed_dist w hR,hz]

end Match

end TruthMines.FourierTail
