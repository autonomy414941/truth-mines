module

public import TruthMines.Results.EvenSlicing.Approximation

/-!
# Products of local averages with two adjacent factors omitted
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos scale_step)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.EvenSlicing.Slice

variable {d m : ℕ} {P : Gauge} (A : Averages d)

/-- Local averaging does not increase the Lipschitz constant. -/
def Stable : Prop := ∀ {i : ℕ} {f : Test d} {L : ℝ},
    (∀ x y, |f x - f y| ≤ L * dist x y) →
    ∀ x y, |A.smooth (scale i) f x - A.smooth (scale i) f y| ≤ L * dist x y

def chain (a : ℕ) : ℕ → Test d → Test d
  | 0, f => f
  | k+1, f => A.smooth (scale a) (chain (a+1) k f)

lemma chain_mem {k a : ℕ} {f : Test d} {x : Space d} {s t : ℝ}
    (h : ∀ z, ‖z‖ ≤ 2 * scale a → f (x+z) ∈ Icc s t) :
    chain A a k f x ∈ Icc s t := by
  induction k generalizing a x with
  | zero =>
    simpa [chain] using h 0 (by rw [norm_zero]; linarith [scale_pos a])
  | succ k ih =>
    rw [chain]
    apply A.smooth_mem (scale_pos _)
    intro z hz
    refine ih fun w hw => ?_
    rw [add_assoc]
    exact h _ ((norm_add_le ..).trans (by linarith [scale_step a, scale_pos (a+1)]))

lemma chain_vanishes {f : Test d} {B : ℝ} (hf : vanishes f B) (a k : ℕ) :
    vanishes (chain A a k f) (B + 2 * scale a) := by
  intro x hx
  have e := chain_mem A (k := k) (a := a) (x := x) (s := 0) (t := 0) (f := f)
    (fun z hz => by
      rw [Icc_self, mem_singleton_iff]
      have e := norm_sub_le (x+z) z
      rw [add_sub_cancel_right] at e
      exact hf _ (by linarith))
  exact e.2.antisymm e.1

lemma chain_move {f : Test d} {B : ℝ} (hf : vanishes f B) (a k i : ℕ) :
    A.smooth (scale i) (chain A a k f) = chain A a k (A.smooth (scale i) f) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [chain, A.smooth_comm (scale_pos _) (scale_pos _)
      (chain_vanishes A hf (a+1) k), ih, chain]

lemma chain_lip (hA : Stable A) {f : Test d} {L : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * dist x y) (a k : ℕ) (x y : Space d) :
    |chain A a k f x - chain A a k f y| ≤ L * dist x y := by
  induction k generalizing a x y with
  | zero => exact hf x y
  | succ k ih => exact hA (ih (a+1)) x y

def tent (d : ℕ) : Test d := ⟨fun x => max 0 (1/2 - ‖x‖), by fun_prop⟩

lemma tent_vanishes : vanishes (tent d) (1/2) := by
  intro x hx
  exact max_eq_left (by linarith : 1/2 - ‖x‖ ≤ 0)

lemma tent_lip (x y : Space d) : |tent d x - tent d y| ≤ 1 * dist x y := by
  change |max 0 (1/2 - ‖x‖) - max 0 (1/2 - ‖y‖)| ≤ _
  rw [one_mul, dist_eq_norm]
  have e := abs_le.mp (abs_norm_sub_norm_le x y)
  cases max_choice (0:ℝ) (1/2-‖x‖) <;> cases max_choice (0:ℝ) (1/2-‖y‖) <;>
    rw [abs_le] <;> constructor <;> linarith [le_max_left (0:ℝ) (1/2-‖x‖),
      le_max_left (0:ℝ) (1/2-‖y‖),le_max_right (0:ℝ) (1/2-‖x‖),
      le_max_right (0:ℝ) (1/2-‖y‖), norm_nonneg (x-y)]

/-- At stage i ≥ 1 omit radii i and i+1. -/
def veil (N i : ℕ) : Test d :=
  chain A 1 (i-1) (chain A (i+2) (N+1-i) (tent d))

lemma veil_step {N i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ N) :
    A.smooth (scale i) (veil A N i) =
      A.smooth (scale (i+2)) (veil A N (i+1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
  let f := chain A (k+4) (N+1-(k+2)) (tent d)
  have hf := chain_vanishes A tent_vanishes (k+4) (N+1-(k+2))
  have pull (a b : ℕ) (g : Test d) :
      chain A a (b+1) g = chain A a b (A.smooth (scale (a+b)) g) := by
    induction b generalizing a with
    | zero => simp [chain]
    | succ b ih =>
      rw [chain, ih (a+1), show a+1+b = a+(b+1) by omega]
      rfl
  simp only [veil, Nat.add_sub_cancel]
  rw [show N+1-(k+1) = (N+1-(k+2))+1 by omega]
  change A.smooth (scale (k+1)) (chain A 1 k (A.smooth (scale (k+3)) f)) =
    A.smooth (scale (k+3)) (chain A 1 (k+1) f)
  rw [← chain_move A hf, A.smooth_comm (scale_pos _) (scale_pos _)
    (chain_vanishes A hf _ _), chain_move A hf, pull, Nat.add_comm 1 k]

lemma veil_bounds (N i : ℕ) (x : Space d) : veil A N i x ∈ Icc (0:ℝ) 1 := by
  apply chain_mem A
  intro z _
  apply chain_mem A
  intro w _
  exact ⟨le_max_left .., max_le zero_le_one (by linarith [norm_nonneg (x+z+w)])⟩

lemma veil_vanishes (N i : ℕ) : vanishes (veil A N i) (3/4) := by
  intro x hx
  have h : scale 1 = 1/256 := by norm_num [scale]
  exact chain_vanishes A (chain_vanishes A tent_vanishes (i+2) (N+1-i)) 1 (i-1) x
    (by linarith [scale_anti (show 1 ≤ i+2 by omega)])

lemma veil_lip (hA : Stable A) (N i : ℕ) (x y : Space d) :
    |veil A N i x - veil A N i y| ≤ dist x y := by
  simpa only [one_mul, veil] using chain_lip A hA
    (chain_lip A hA tent_lip (i+2) (N+1-i)) 1 (i-1) x y

lemma veil_core (N i : ℕ) {x : Space d} (hx : ‖x‖ ≤ 1/5) :
    veil A N i x ∈ Icc (1/4:ℝ) 1 := by
  have h : scale 1 = 1/256 := by norm_num [scale]
  apply chain_mem A
  intro z hz
  apply chain_mem A
  intro w hw
  change max 0 (1/2 - ‖x+z+w‖) ∈ _
  have h1 := scale_anti (show 1 ≤ i+2 by omega)
  exact ⟨le_max_of_le_right (by linarith [norm_add_le x z, norm_add_le (x+z) w]),
    max_le zero_le_one (by linarith [norm_nonneg (x+z+w)])⟩

end TruthMines.SphericalCoupling
