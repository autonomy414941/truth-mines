module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Divergence lifts for a planar blocking filter

On the square there is an explicit small current with a given divergence
and zero outward flux. A divergence-free remainder has a bounded scalar
stream function vanishing on the boundary. The cell side N in these two
constructions may grow through all dyadic scales.
-/

@[expose] public section
namespace PlanarStream
open Finset
noncomputable section

abbrev Field := ℕ → ℕ → ℝ

def div (v w : Field) (i j : ℕ) : ℝ :=
  (v (i+1) j - v i j) + (w i (j+1) - w i j)

def wall (N : ℕ) (v w : Field) : Prop :=
  (∀ j < N, v 0 j = 0 ∧ v N j = 0) ∧ (∀ i < N, w i 0 = 0 ∧ w i N = 0)

theorem prefix_bound (a : ℕ → ℝ) (k N : ℕ) (h : k ≤ N) (b : ℝ)
    (hb : 0 ≤ b) (ha : ∀ i < N, |a i| ≤ b) :
    |∑ i ∈ range k, a i| ≤ N*b := by
  calc
    _ ≤ ∑ i ∈ range k, |a i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range k, b :=
      sum_le_sum fun i hi => ha i ((mem_range.mp hi).trans_le h)
    _ = (k : ℝ)*b := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hb

def avg (N : ℕ) (f : Field) (j : ℕ) : ℝ :=
  (∑ i ∈ range N, f i j) / N

def along (N : ℕ) (f : Field) (i j : ℕ) : ℝ :=
  ∑ r ∈ range i, (f r j - avg N f j)

def across (N : ℕ) (f : Field) (_i j : ℕ) : ℝ :=
  ∑ s ∈ range j, avg N f s

theorem solve (N : ℕ) (f : Field) (i j : ℕ) :
    div (along N f) (across N f) i j = f i j := by
  simp only [div, along, across, sum_range_succ]
  ring

theorem zero_flux {N : ℕ} (hn : 0 < N) (f : Field)
    (hf : ∑ j ∈ range N, ∑ i ∈ range N, f i j = 0) :
    wall N (along N f) (across N f) := by
  have h : (N : ℝ) ≠ 0 := by positivity
  constructor
  · intro j _
    refine ⟨by simp [along], ?_⟩
    rw [along, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, avg,
      mul_div_cancel₀ _ h, sub_self]
  · intro i _
    simp [across, avg, ← sum_div, hf]

theorem avg_le {N : ℕ} (hn : 0 < N) (f : Field) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i < N, ∀ j < N, |f i j| ≤ b) {j : ℕ} (hj : j < N) :
    |avg N f j| ≤ b := by
  have hN : (0 : ℝ) < N := by positivity
  rw [avg, abs_div, abs_of_pos hN, div_le_iff₀ hN, mul_comm]
  exact prefix_bound (fun i => f i j) _ N le_rfl b hb fun i hi => h i hi j hj

theorem cost {N : ℕ} (hn : 0 < N) (f : Field) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i < N, ∀ j < N, |f i j| ≤ b) :
    (∀ i ≤ N, ∀ j < N, |along N f i j| ≤ N*(2*b)) ∧
    (∀ i < N, ∀ j ≤ N, |across N f i j| ≤ N*b) := by
  constructor
  · intro i hi j hj
    refine prefix_bound (fun r => f r j - avg N f j) _ N hi _ (by positivity) ?_
    intro r hr
    exact (abs_sub _ _).trans (by linarith only [h r hr j hj, avg_le hn f hb h hj])
  · intro i _ j hj
    exact prefix_bound (avg N f) _ N hj b hb fun _ hs => avg_le hn f hb h hs

def stream (v : Field) (i j : ℕ) : ℝ := ∑ r ∈ range j, v i r

theorem horizontal (v : Field) (i j : ℕ) :
    stream v i (j+1) - stream v i j = v i j := by
  simp [stream, sum_range_succ]

theorem vertical {N : ℕ} {v w : Field} (hw : wall N v w)
    (hz : ∀ i < N, ∀ j < N, div v w i j = 0) {i j : ℕ}
    (hi : i < N) (hj : j ≤ N) :
    stream v i j - stream v (i+1) j = w i j := by
  unfold stream
  rw [← sum_sub_distrib]
  calc
    _ = ∑ r ∈ range j, (w i (r+1) - w i r) := by
      refine sum_congr rfl fun r hr => ?_
      have a := hz i hi r ((mem_range.mp hr).trans_le hj)
      unfold div at a
      linarith
    _ = _ := by rw [sum_range_sub, (hw.2 i hi).1, sub_zero]

theorem stream_wall {N : ℕ} {v w : Field} (hw : wall N v w)
    (hz : ∀ i < N, ∀ j < N, div v w i j = 0) :
    (∀ i ≤ N, stream v i 0 = 0 ∧ stream v i N = 0) ∧
    (∀ j ≤ N, stream v 0 j = 0 ∧ stream v N j = 0) := by
  have h : ∀ j ≤ N, stream v 0 j = 0 ∧ stream v N j = 0 := by
    intro j hj
    exact ⟨sum_eq_zero fun i hi => (hw.1 i ((mem_range.mp hi).trans_le hj)).1,
      sum_eq_zero fun i hi => (hw.1 i ((mem_range.mp hi).trans_le hj)).2⟩
  refine ⟨?_, h⟩
  intro i hi
  refine ⟨by simp [stream], ?_⟩
  induction i with
  | zero => exact (h N le_rfl).1
  | succ i ih =>
    have eq := vertical hw hz (i := i) (by omega) (le_refl N)
    rw [(hw.2 i (by omega)).2, ih (by omega)] at eq
    linarith

theorem stream_bound (v : Field) (i j N : ℕ) (hj : j ≤ N)
    (b : ℝ) (hb : 0 ≤ b) (hv : ∀ k < N, |v i k| ≤ b) :
    |stream v i j| ≤ N*b := prefix_bound (v i) j N hj b hb hv

end
end PlanarStream

