module

public import TruthMines.Results.NikodymNeighborhoods.Prefixes
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Approximating every base point by finitely many lines

A stage has a budget A for the next slope change. Its lines pass
just to the left of the base points. Grouping by height gives a
common sweep for each group that starts at least 1/(k+1) above it.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

open scoped Classical

def bucket (k : ℕ) (p : Plane) := ⌊((k:ℝ)+1)*p.2⌋₊

def anchor (k i : ℕ) := ((i:ℝ)+2)/(k+1)

def start (k : ℕ) (p : Plane) := anchor k (bucket k p)

lemma start_measurable (k : ℕ) : Measurable (start k) := by
  unfold start anchor bucket
  fun_prop

variable {p : Plane}

lemma bucket_lt (k : ℕ) (hp : p ∈ square) : bucket k p < k+2 := by
  apply Nat.lt_succ_of_le
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_of_le_one_right (by positivity) hp.2.2

lemma start_bounds (k : ℕ) (hp : p ∈ square) :
    1/((k:ℝ)+1) ≤ start k p - p.2 ∧ start k p - p.2 ≤ 2/((k:ℝ)+1) := by
  have h0 := hp.2.1
  have hl := Nat.floor_le (show 0 ≤ ((k:ℝ)+1)*p.2 by positivity)
  have hu := Nat.lt_floor_add_one (((k:ℝ)+1)*p.2)
  unfold start anchor bucket
  generalize ⌊((k:ℝ)+1)*p.2⌋₊ = i at *
  constructor <;> field_simp <;> linarith

structure Stage (k : ℕ) where
  A : ℝ
  pos : 0 < A
  le : A ≤ 1
  f : Plane → Plane
  meas : Measurable f
  S : Finset Plane
  mem : ∀ p ∈ square, f p ∈ S
  fits : ∀ p ∈ square, 0 ≤ p.1 - eval (f p) p.2 ∧ p.1 - eval (f p) p.2 ≤ A/(k+1)

namespace Stage

def initial : Stage 0 where
  A := 1
  pos := one_pos
  le := le_rfl
  f := fun _ => 0
  meas := measurable_const
  S := {0}
  mem := by simp
  fits := by
    intro p hp
    simpa [eval] using hp.1

variable {k n : ℕ} (s : Stage k)

def velocity (p : Plane) := (s.f p).2

structure Good (n : ℕ) : Prop where
  pos : 0 < n
  drop : dyad (2*n) ≤ s.A/2
  bits : 5*((k:ℝ)+2) ≤ (2:ℝ)^n
  fine : dyad (2*n) ≤ 1/((k:ℝ)+1)
  mesh : dyad (2*n) ≤ dyad n / n

def refineLine (n : ℕ) (p : Plane) := sweep s.A (start k p) n p (s.f p) (3*n)

theorem refineLine_fits (hn : s.Good n) (hp : p ∈ square) :
    0 ≤ p.1 - eval (s.refineLine n p) p.2 ∧
    p.1 - eval (s.refineLine n p) p.2 ≤ dyad (2*n) / ((k+1:ℕ)+1 : ℝ) := by
  have hA := s.pos
  have h := start_bounds k hp
  have h0 : (0:ℝ) < 1 / (k+1:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := s.fits p hp
  have hfit : p.1 - eval (s.f p) p.2 ≤ s.A * (start k p - p.2) := by
    apply hu.trans
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left h.1 hA.le
  obtain ⟨hl',hu'⟩ := sweep_approx (n := n) hA (by linarith [h.1]) ⟨hl,hfit⟩ (3*n)
  refine ⟨hl', hu'.trans ?_⟩
  have hn0 := hn.pos
  have hmeet : meet (start k p) n (3*n) - p.2 ≤ 5 := by
    unfold meet
    have hu₂ : 2 / ((k:ℝ)+1) ≤ 2 := by field_simp; linarith
    have h₃ : ((3*n:ℕ):ℝ)/n = 3 := by push_cast; field_simp
    linarith [h.2]
  have hd := dyad_pos (3*n)
  apply (mul_le_mul_of_nonneg_left hmeet (show 0 ≤ s.A * dyad (3*n) by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hd.le s.le)
    (show (0:ℝ) ≤ 5 by norm_num)).trans
  rw [show 3*n = 2*n+n by omega, dyad_add, show dyad n = ((2:ℝ)^n)⁻¹ from rfl]
  push_cast
  have hd' := dyad_pos (2*n)
  field_simp
  linarith [hn.bits]

def advance (hn : s.Good n) : Stage (k+1) where
  A := dyad (2*n)
  pos := dyad_pos _
  le := dyad_one _
  f := s.refineLine n
  meas := sweep_measurable s.A (start_measurable k) s.meas n _
  S := (Finset.range (k+2)).biUnion fun i => prefixes s.S s.A (anchor k i) n (3*n)
  mem p hp := Finset.mem_biUnion.mpr ⟨bucket k p, Finset.mem_range.mpr (bucket_lt k hp),
    sweep_mem (s.mem p hp) _ _ _ p _⟩
  fits _ hp := s.refineLine_fits hn hp

lemma velocity_step (hn : s.Good n) (p : Plane) :
    |(s.advance hn).velocity p - s.velocity p| ≤ s.A := by
  exact (sweep_slope s.pos (start k p) n p (s.f p) (3*n)).trans
    (mul_le_of_le_one_right s.pos.le (sub_le_self _ (dyad_pos _).le))

end Stage

end TruthMines.Results.NikodymNeighborhoods
