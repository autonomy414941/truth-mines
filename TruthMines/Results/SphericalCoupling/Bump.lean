module

public import TruthMines.Results.SphericalCoupling.Chain

/-!
# A positive spatial cutoff compatible with both reconstruction operators
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.EvenSlicing.Slice

variable {d m : ℕ} {P : Gauge} (A : Averages d) (E : Envelope d m P)

def restrictedGate (N i : ℕ) := veil A N i * gate E N i

def block (N i : ℕ) : Test d :=
  A.smooth (scale (i+2)) (restrictedGate A E N (i+1)) -
    A.smooth (scale i) (restrictedGate A E N i)

def bump (N : ℕ) : Test d := A.smooth (scale 1) (A.smooth (scale 2) (veil A N 1))

lemma bump_bounds (N : ℕ) (x : Space d) : bump A N x ∈ Icc (0:ℝ) 1 :=
  A.smooth_mem (scale_pos _) fun _ _ =>
    A.smooth_mem (scale_pos _) fun _ _ => veil_bounds A N 1 _

lemma bump_core (N : ℕ) {x : Space d} (hx : ‖x‖ ≤ 1/8) : 1/4 ≤ bump A N x := by
  suffices bump A N x ∈ Icc (1/4:ℝ) 1 from this.1
  apply A.smooth_mem (scale_pos _)
  intro z hz
  apply A.smooth_mem (scale_pos _)
  intro w hw
  apply veil_core
  norm_num [scale] at hz hw
  linarith [norm_add_le x z,norm_add_le (x+z) w]

lemma restricted_vanishes (N i : ℕ) : vanishes (restrictedGate A E N i) (3/4) := by
  intro x hx
  rw [restrictedGate, ContinuousMap.mul_apply, veil_vanishes A N i x hx, zero_mul]

theorem telescope (N : ℕ) (T : ℕ → Operator d)
    (hT : ∀ i, ∀ {f : Test d}, vanishes f (3/4) →
      T i (A.smooth (scale (i+1)) f) = T (i+1) (A.smooth (scale i) f)) :
    ∑ i ∈ Finset.range (N+1), T (i+1) (block A E N i) =
      T 1 (A.smooth (scale 2) (veil A N 1)) := by
  let f i := T i (A.smooth (scale (i+1)) (restrictedGate A E N i))
  have h (i : ℕ) : T (i+1) (block A E N i) = f (i+1) - f i := by
    rw [block, map_sub, ← hT i (restricted_vanishes A E N i)]
  have he (k : ℕ) (hk : k ≤ N) :
      T (k+1) (A.smooth (scale (k+2)) (veil A N (k+1))) =
        T 1 (A.smooth (scale 2) (veil A N 1)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← veil_step A (show 1 ≤ k+1 by omega) hk, ← hT _ (veil_vanishes A N (k+1))]
      exact ih (by omega)
  simp only [h, Finset.sum_range_sub]
  simp only [f, restrictedGate,gate_end,gate_start,mul_zero,mul_one,map_zero,sub_zero]
  exact he N le_rfl

theorem partition (N : ℕ) :
    ∑ i ∈ Finset.range (N+1), A.smooth (scale (i+1)) (block A E N i) = bump A N :=
  telescope A E N (fun i => A.smooth (scale i)) fun _ _ hf =>
    A.smooth_comm (scale_pos _) (scale_pos _) hf

lemma gate_values (N i : ℕ) (x : Space d) : gate E N i x ∈ Icc (0:ℝ) 1 := by
  unfold gate
  split
  · exact E.cut_bounds _ _
  · exact ⟨zero_le_one, le_rfl⟩

private lemma gate_compare (N i k : ℕ) (x : Space d) :
    let a := A.smooth (scale k) (restrictedGate A E N i) x
    let b := A.smooth (scale k) (gate E N i) x
    let c := A.smooth (scale k) (veil A N i) x
    0 ≤ a ∧ a ≤ b ∧ a ≤ c ∧ c - a ≤ 1 - b := by
  have hv := veil_bounds A N i
  have hg := gate_values E N i
  have h (y : Space d) := And.intro (hv y) (hg y)
  have he := A.smooth_mono (scale_pos k) (f := veil A N i - restrictedGate A E N i)
    (k := 1 - gate E N i) (x := x) fun z _ => by
      simp only [restrictedGate,ContinuousMap.sub_apply,ContinuousMap.one_apply,
        ContinuousMap.mul_apply]
      have a := (h (x+z)).1.2
      have b := (h (x+z)).2.2
      nlinarith
  rw [map_sub,map_sub,A.smooth_one (scale_pos _),ContinuousMap.sub_apply,
    ContinuousMap.sub_apply, ContinuousMap.one_apply] at he
  refine ⟨?_,?_,?_,he⟩
  · rw [← ContinuousMap.zero_apply (α := Space d) (β := ℝ) x, ← map_zero (A.smooth (scale k))]
    apply A.smooth_mono (scale_pos _)
    intro z _
    exact mul_nonneg (hv _).1 (hg _).1
  · apply A.smooth_mono (scale_pos _)
    intro z _
    exact mul_le_of_le_one_left (hg _).1 (hv _).2
  · apply A.smooth_mono (scale_pos _)
    intro z _
    exact mul_le_of_le_one_right (hv _).1 (hg _).2

lemma block_bounds {N i : ℕ} (hi : i ≤ N) (x : Space d) :
    block A E N i x ∈ Icc (0:ℝ) (A.weight E N i x) := by
  have a := gate_compare A E N i i x
  have b := gate_compare A E N (i+1) (i+2) x
  simp only at a b
  rw [block, Averages.weight,ContinuousMap.sub_apply,ContinuousMap.sub_apply,mem_Icc]
  by_cases h : A.smooth (scale i) (gate E N i) x = 0
  · constructor <;> linarith [a.1,a.2.1,b.1,b.2.1]
  have hi' : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp [gate_start] at h)
  have e := (A.weight_cases E hi x).resolve_left h
  rw [← veil_step A hi' hi] at b
  constructor <;> linarith [a.2.2.1,a.2.2.2,b.2.2.1,b.2.2.2]

end TruthMines.SphericalCoupling
