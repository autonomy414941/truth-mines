module

public import TruthMines.Results.MultidegreeKernels.Statement


/-! Uniform stabilization in two decreasing indices and descent for bounded sums. -/

public section

namespace TruthMines.Results.MultidegreeKernels

open Function Finset

variable {β : Type*} [PartialOrder β]


theorem AddBound.multiple {f : ℕ → β} (hf : AddBound f) (x : ℕ)
    {r : ℕ} (hr : 0 < r) : f (x * r) ≤ f x := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.mul_succ]
      exact hf _ _ _ (ih (Nat.succ_pos _)) le_rfl

variable [WellFoundedLT β]

/-- A common positive input minimizing every row sufficiently far down a chain. -/
theorem joint_minimum {g : ℕ → ℕ → β} (hg : Antitone g)
    (hb : ∀ j, AddBound (g j)) :
    ∃ i d : ℕ, 0 < d ∧ ∀ j, i ≤ j → ∀ a, 0 < a → g j d ≤ g j a := by
  let s : Set β := {z | ∃ j a : ℕ, 0 < a ∧ g j a = z}
  have hs : s.Nonempty := ⟨g 0 1, 0, 1, by decide, rfl⟩
  obtain ⟨z, ⟨i, d, hd, rfl⟩, hz⟩ := wellFounded_lt.has_min s hs
  refine ⟨i, d, hd, ?_⟩
  intro j hij a ha
  have h : g j (d*a) ≤ g i d := ((hb j).multiple d ha).trans (hg hij d)
  have he : g j (d*a) = g i d := by
    by_contra hne
    exact hz _ ⟨j, d*a, Nat.mul_pos hd ha, rfl⟩ (lt_of_le_of_ne h hne)
  calc
    g j d ≤ g i d := hg hij d
    _ = g j (a*d) := by rw [Nat.mul_comm a, he]
    _ ≤ g j a := (hb j).multiple a hd

/-- Once both indices are antitone, entire rows eventually agree. -/
theorem stabilize_rows {g : ℕ → ℕ → β} (hg : Antitone g)
    (hr : ∀ j, Antitone (g j)) : ∃ i, ∀ j, i ≤ j → g i = g j := by
  have hd : Antitone (fun j => g j j) :=
    fun a b hab => (hr b hab).trans (hg hab a)
  obtain ⟨k, hk⟩ := WellFoundedLT.antitone_chain_condition hd
  have he (i j : ℕ) (hi : k ≤ i) (hj : k ≤ j) : g i j = g k k := by
    apply le_antisymm
    · exact (hr i hj).trans (hg hi k)
    · calc
        g k k = g (i+j) (i+j) := hk (i+j) (by omega)
        _ ≤ g i (i+j) := hg (show i ≤ i+j by omega) (i+j)
        _ ≤ g i j := hr i (by omega)
  have hu (r : ℕ) : Antitone (fun i => g i r) := fun _ _ h => hg h r
  choose m hm using fun r => WellFoundedLT.antitone_chain_condition (hu r)
  let i := k + (range k).sup m
  refine ⟨i, ?_⟩
  intro j hj
  funext r
  have hi : k ≤ i := Nat.le_add_right _ _
  by_cases h : k ≤ r
  · rw [he i r hi h, he j r (hi.trans hj) h]
  · have hr' : m r ≤ i :=
      (le_sup (f := m) (mem_range.mpr (show r < k by omega))).trans (Nat.le_add_left _ _)
    exact (hm r i hr').symm.trans (hm r j (hr'.trans hj))

/-- Stabilization on all positive arguments, by a fixed progression per residue. -/
theorem stabilize_additive {g : ℕ → ℕ → β} (hg : Antitone g)
    (hb : ∀ j, AddBound (g j)) : ∃ i, ∀ j, i ≤ j → g i = g j := by
  obtain ⟨i, d, hd, hmin⟩ := joint_minimum hg hb
  let rows (r j t : ℕ) := g (i+j) (r + d*t + 1)
  have ha (r : ℕ) : Antitone (rows r) :=
    fun _ _ h _ => hg (Nat.add_le_add_left h i) _
  have hr (r j : ℕ) : Antitone (rows r j) := by
    apply antitone_nat_of_succ_le
    intro t
    dsimp [rows]
    rw [Nat.mul_succ, show r + (d*t+d) + 1 = (r+d*t+1)+d by omega]
    exact hb _ _ _ _ le_rfl (hmin (i+j) (by omega) _ (Nat.succ_pos _))
  choose m hm using fun r => stabilize_rows (ha r) (hr r)
  have h0 : Antitone (fun j => g (i+j) 0) :=
    fun _ _ h => hg (Nat.add_le_add_left h i) 0
  obtain ⟨k, hk⟩ := WellFoundedLT.antitone_chain_condition h0
  let b := k + (range d).sup m
  refine ⟨i+b, ?_⟩
  intro j hj
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  have hbp : b ≤ p := by omega
  funext x
  cases x with
  | zero =>
    have hk' : k ≤ b := Nat.le_add_right _ _
    exact (hk b hk').symm.trans (hk p (hk'.trans hbp))
  | succ x =>
    have hr' : m (x%d) ≤ b :=
      (le_sup (f := m) (mem_range.mpr (Nat.mod_lt x hd))).trans (Nat.le_add_left _ _)
    have he := congrFun ((hm _ b hr').symm.trans (hm _ p (hr'.trans hbp))) (x/d)
    simpa only [rows, Nat.mod_add_div] using he

/-- The one-variable function space inherits well-founded strict descent. -/
theorem bounded_functions_wf : WellFoundedLT {f : ℕ → β // AddBound f} := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  refine ⟨?_⟩
  rintro ⟨g, hg⟩
  have ha : Antitone g := antitone_nat_of_succ_le fun i => (hg i).le
  have hv : Antitone (fun i => (g i).val) := fun _ _ h => ha h
  obtain ⟨i, hi⟩ := stabilize_additive hv fun j => (g j).property
  exact (hg i).ne (Subtype.ext (hi (i+1) (by omega)).symm)


end TruthMines.Results.MultidegreeKernels
