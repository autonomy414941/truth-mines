import TruthMines.FewDistances.Scales
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Choose

/-!
# Centers shared by all sufficiently close points

Of k+1 consecutive intervals of equal length at least one contains
none of the k distances. The ball up to the start of this interval
is unchanged by moving its center one interval length within the set.
-/

namespace TruthMines.FewDistances
open Finset
noncomputable section

/-- All positive distances in the configuration. -/
def distances {E : Type*} [MetricSpace E] (S : Finset E) : Finset ℝ :=
  ((S ×ˢ S).image fun p => dist p.1 p.2).erase 0

variable {E : Type*} [NormedAddCommGroup E] {S : Finset E} {D : Finset ℝ}
  {x y : E} {K : ℝ} {k : ℕ}

theorem distance_mem (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : dist x y ∈ distances S :=
  mem_erase.mpr ⟨dist_ne_zero.mpr hne, mem_image.mpr
    ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩

theorem distances_pos (u : ℝ) (hu : u ∈ distances S) : 0 < u := by
  obtain ⟨hn, hu⟩ := mem_erase.mp hu
  obtain ⟨⟨x, y⟩, _, rfl⟩ := mem_image.mp hu
  exact lt_of_le_of_ne dist_nonneg (Ne.symm hn)

private theorem free_interval (hD : #D ≤ k) (r : ℝ) (hr : 0 < r) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ (k : ℝ) * r ∧ ∀ u ∈ D, u ≤ b + r → u ≤ b := by
  by_contra! h
  have he (i : ℕ) (hi : i ∈ range (k+1)) :
      ∃ u ∈ D, u ≤ i * r + r ∧ i * r < u := by
    have hik := Nat.le_of_lt_succ (mem_range.mp hi)
    exact h (i * r) (by positivity) (by gcongr)
  choose! f hf e using he
  have inj (i : ℕ) (hi : i ∈ range (k+1)) (j : ℕ) (hj : j ∈ range (k+1))
      (hij : i < j) : f i < f j := by
    calc
      f i ≤ i * r + r := (e i hi).1
      _ = ((i+1 : ℕ) : ℝ) * r := by push_cast; ring
      _ ≤ j * r := by gcongr; omega
      _ < f j := (e j hj).2
  have hc : #(range (k+1)) ≤ #D := by
    apply card_le_card_of_injOn f (fun i hi => hf i hi)
    intro i hi j hj eq
    exact le_antisymm (not_lt.mp fun l => (inj j hj i hi l).ne eq.symm)
      (not_lt.mp fun l => (inj i hi j hj l).ne eq)
  rw [card_range] at hc
  omega

private def pick (A : Finset E) : E :=
  if h : A.Nonempty then h.choose else 0

private theorem pick_mem {A : Finset E} (h : A.Nonempty) : pick A ∈ A := by
  rw [pick, dite_eq_left h]
  exact h.choose_spec

structure Centers (K : ℝ) (S : Finset E) (t : ℝ) (c : E → E) : Prop where
  mem : ∀ x ∈ S, c x ∈ S
  close : ∀ x ∈ S, dist x (c x) ≤ K * base K * t
  shared : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ base K * t → c x = c y

theorem centers_exist (hD : #(distances S) ≤ k) (hK : K = k + (1 : ℝ))
    (t : ℝ) (ht : 0 < t) : ∃ c : E → E, Centers K S t c := by
  let r := base K * t
  have hr : 0 < r := by unfold r base; rw [hK]; positivity
  obtain ⟨b, hb, hbk, hu⟩ := free_interval hD r hr
  let nearX (x : E) := S.filter fun z => dist x z ≤ b
  have body (x : E) (hx : x ∈ S) : pick (nearX x) ∈ S ∧ dist x (pick (nearX x)) ≤ b := by
    exact mem_filter.mp (pick_mem (show (nearX x).Nonempty from
      ⟨x, mem_filter.mpr ⟨hx, by simpa using hb⟩⟩))
  have sub (x : E) (hx : x ∈ S) (y : E) (h : dist x y ≤ r) : nearX y ⊆ nearX x := by
    intro z hz
    obtain ⟨hz', hyz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hz', ?_⟩
    by_cases he : x = z
    · simpa [he] using hb
    exact hu _ (distance_mem hx hz' he) (by linarith [dist_triangle x y z])
  refine ⟨fun x => pick (nearX x), fun x hx => (body x hx).1, ?_, ?_⟩
  · intro x hx
    apply (body x hx).2.trans
    have hk : (k : ℝ) ≤ K := by linarith
    rw [mul_assoc]
    exact hbk.trans (mul_le_mul_of_nonneg_right hk hr.le)
  · intro x hx y hy h
    exact congrArg pick (Subset.antisymm (sub y hy x (by rwa [dist_comm])) (sub x hx y h))

end
end TruthMines.FewDistances
