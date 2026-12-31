module

public import TruthMines.Results.SobolevTransport.Signal
public import TruthMines.Results.SobolevTransport.Signs

/-!
# Swapping the sides of each layer realizes arbitrary signs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness
open TruthMines.WeightedFourier

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

namespace Examples

variable {d N : ℕ} [NeZero d] {h p a c : ℝ} {e r t : ℕ → ℝ} {U : ℕ → Pair d}

def orient (U : Pair d) (c : ℝ) : Pair d := if c = 1 then U else ⟨U.r,U.l⟩

omit [NeZero d] in
lemma orient_placed {V : Pair d} (H : Placed V a) (c : ℝ) : Placed (orient V c) a := by
  unfold orient
  split
  · exact H
  refine ⟨H.right,H.left,fun x hx y hy => ?_⟩
  rw [dist_comm]
  exact H.apart y hy x hx

omit [NeZero d] in
lemma orient_norm (V : Pair d) (c : ℝ) (ξ : Space d) :
    ‖(orient V c).diff ξ‖ = ‖V.diff ξ‖ := by
  unfold orient
  split
  · rfl
  exact norm_sub_rev _ _

omit [NeZero d] in
lemma orient_pattern (H : Pattern U a r N) (e : ℕ → ℝ) :
    Pattern (fun i => orient (U i) (e i)) a r N := by
  refine ⟨H.hp,H.pos,H.bound,H.grow,fun i hi => orient_placed (H.placed i hi) _,?_⟩
  intro i hi ξ
  rw [orient_norm]
  exact H.fourier i hi ξ

lemma orient_signal (V : Pair d) (h a : ℝ) (i : ℕ) (hc : c = 1 ∨ c = -1) (ξ : Space d) :
    signal h a i (orient V c) ξ = c • signal h a i V ξ := by
  rcases hc with rfl|rfl
  · simp [orient]
  simp only [signal,orient,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1),neg_smul,one_smul,
    ← smul_neg,neg_sub]

lemma orient_density (U : ℕ → Pair d) (N : ℕ) (h : ℝ) (hp : 0 < p)
    (ht : ∀ i, t i ∈ Icc (0:ℝ) 1) (he : ∀ i, e i = 1 ∨ e i = -1) :
    density (law (fun i => (orient (U i) (e i)).l) p t N)
        (law (fun i => (orient (U i) (e i)).r) p t N) h =
      fun ξ => ‖signed (fun i => signal h (mass p i * t i) i (U i)) e N ξ‖^2 := by
  funext ξ
  unfold density TruthMines.Core.Analysis.FourierTransport.residual error law shrink
  rw [charFun_map_smul,charFun_map_smul,smul_smul,base_diff _ _ _ hp ht,← factor_sq,
    Finset.smul_sum,signed]
  congr 2
  exact sum_congr rfl fun i _ => orient_signal (U i) h _ i (he i) ξ

end Examples

end TruthMines.SobolevTransport
