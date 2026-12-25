module

public import TruthMines.Results.PairedTrees.Components
public import TruthMines.Results.PairedTrees.Transport

/-! A port pair without a finite completion must propagate to another
such pair at every possible pair of endpoints. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

variable {T A : Type} {P : T → Type} [Fintype T] [Fintype A] [∀ t, Fintype (P t)]
variable {B : Type} {S : T → Type} [Fintype B] [∀ t, Fintype (S t)]
variable {M : Type} [AddCommMonoid M]
variable (a : Model A P) (b : Model B S) (f : A → B → M)

def gap (s : Letter T) (i : P s.2) (j : S s.2) : ℝ :=
  if ∃ z, Branch a b f s i j z then 0 else 1

theorem gap_nonneg (s : Letter T) (i : P s.2) (j : S s.2) :
    0 ≤ gap a b f s i j := by unfold gap; split <;> simp

/-- Look at the gap on incoming or outgoing ports, at fixed endpoints. -/
def exposed (s : Letter T) (x : A) (y : B) : ℝ :=
  pull (fun v => a.sees v s) (fun v => b.sees v s) (gap a b f s) x y

theorem exposed_nonneg (s : Letter T) (x : A) (y : B) :
    0 ≤ exposed a b f s x y := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · exact gap_nonneg ..
  · exact le_rfl

theorem propagates (s : Letter T) (i : P s.2) (j : S s.2)
    (x : A) (y : B) (hx : a.sees x (rev s) i) (hy : b.sees y (rev s) j) :
    gap a b f s i j ≤ ∑ u ∈ univ.erase (rev s), exposed a b f u x y := by
  by_cases h : ∀ u : Letter T, ∀ k l, ∃ z, u ≠ rev s → a.sees x u k → b.sees y u l →
      Branch a b f u k l z
  · choose c hc using h
    have hg : ∃ z, Branch a b f s i j z :=
      ⟨_, .grow s i j x y hx hy (fun u => Matrix.of (c u)) fun u hn k l => hc u k l hn⟩
    rw [gap, ite_eq_left hg]
    exact sum_nonneg fun u _ => exposed_nonneg ..
  · push Not at h
    obtain ⟨u, k, l, hu⟩ := h
    obtain ⟨hne, hk, hl, _⟩ := hu 0
    have hg : ¬ ∃ z, Branch a b f u k l z := by
      rintro ⟨z, hz⟩
      exact (hu z).2.2.2 hz
    refine le_trans ?_ (single_le_sum (f := fun v => exposed a b f v x y)
      (fun _ _ => exposed_nonneg ..) (mem_erase.mpr ⟨hne, mem_univ u⟩))
    unfold exposed pull
    have hn (i' : P u.2) (j' : S u.2) : 0 ≤
        if a.sees x u i' ∧ b.sees y u j' then gap a b f u i' j' else 0 :=
      ite_nonneg (gap_nonneg ..) le_rfl
    refine le_trans ?_ (single_le_sum (fun i' _ => sum_nonneg (fun j' _ => hn i' j'))
      (mem_univ k))
    refine le_trans ?_ (single_le_sum (fun j' _ => hn k j') (mem_univ l))
    simp [hk, hl, gap, hg]
    split <;> simp

theorem local_bound (s : Letter T) (x : A) (y : B) :
    pull (fun v => a.sees v (rev s)) (fun v => b.sees v (rev s))
      (gap a b f s) x y ≤ ∑ u ∈ univ.erase (rev s), exposed a b f u x y := by
  unfold pull
  by_cases h : ∃ i j, a.sees x (rev s) i ∧ b.sees y (rev s) j
  · obtain ⟨i, j, hi, hj⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [hi, hj, and_self, ite_true]
        exact propagates a b f s i j x y hi hj
      · intro l _ hl
        have hn : ¬ b.sees y (rev s) l := fun h => hl (b.thin y _ l j h hj)
        simp [hn]
      · simp
    · intro k _ hk
      have hn : ¬ a.sees x (rev s) k := fun h => hk (a.thin x _ k i h hi)
      simp [hn]
    · simp
  · refine le_trans (le_of_eq (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_))
      (sum_nonneg fun _ _ => exposed_nonneg ..)
    exact ite_eq_right fun h' => h ⟨i, j, h'⟩

def missing (s : Letter T) (r : P s.2 → ℝ) (z : S s.2 → ℝ) : ℝ :=
  averagePair (fun i => r i * a.width s.2 i) (fun j => z j * b.width s.2 j)
    (gap a b f s)

theorem propagate_mass (s : Letter T) (r : P s.2 → ℝ) (z : S s.2 → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hz : ∀ j, 0 ≤ z j) :
    missing a b f s r z ≤ ∑ u ∈ univ.erase (rev s),
      missing a b f u (a.advance s u r) (b.advance s u z) := by
  simp only [missing, a.push_advance, b.push_advance, a.push_back s r,
    b.push_back s z, transport]
  simp only [averagePair]
  conv_rhs =>
    rw [Finset.sum_comm]
    enter [2, x]
    rw [Finset.sum_comm]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (local_bound a b f s x y)
    (mul_nonneg (a.arrive_nonneg s hr x) (b.arrive_nonneg s hz y))

end TruthMines.Results.PairedTrees
