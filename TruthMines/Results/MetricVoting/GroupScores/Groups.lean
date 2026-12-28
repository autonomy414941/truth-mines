module

public import TruthMines.Results.MetricVoting.GroupScores.Certificate
import TruthMines.Results.MetricVoting.GroupScores.Packing
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Group scores on a ballot

Zero-mass candidates participate in the ordinal comparisons. The estimates
hold with such names either inside or outside the groups.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

variable {C : Type} [Fintype C]

/-- Candidates strictly worse than every member. -/
def below (P : C → ℕ) (S : Finset C) : Finset C :=
  univ.filter fun j => ∀ i ∈ S, P i < P j

/-- Candidates strictly better than every outsider. -/
def above (P : C → ℕ) (S : Finset C) : Finset C :=
  univ.filter fun j => ∀ i ∉ S, P j < P i

def left (p : C → ℝ) (P : C → ℕ) (S : Finset C) : ℝ := mass p (below P S)
def right (p : C → ℝ) (P : C → ℕ) (S : Finset C) : ℝ := 1 - mass p (above P S)
def rest (P : C → ℕ) (S : Finset C) : Finset C := S \ above P S

/-- Equation (1). -/
def Tables.score (f : Tables) (p : C → ℝ) (P : C → ℕ) (S : Finset C) : ℝ :=
  f.A (left p P S) + f.L - f.T (right p P S) - f.Q 1 + value f.Q p P S

variable {P : C → ℕ} {S T : Finset C} {i j : C} {f : Tables}

@[simp] theorem mem_below : j ∈ below P S ↔ ∀ i ∈ S, P i < P j := by simp [below]

@[simp] theorem mem_above : j ∈ above P S ↔ ∀ i ∉ S, P j < P i := by simp [above]

theorem below_initial : Initial P (below P S) := by
  intro i hi j hij
  exact mem_below.mpr fun k hk => lt_trans (mem_below.mp hi k hk) hij

theorem above_compl_initial : Initial P (above P S)ᶜ := by
  intro i hi j hij
  exact mem_compl.mpr fun hj => mem_compl.mp hi
    (mem_above.mpr fun k hk => lt_trans hij (mem_above.mp hj k hk))

theorem below_disjoint : Disjoint (below P S) S :=
  disjoint_left.mpr fun i hi hi' => (lt_irrefl _) (mem_below.mp hi i hi')

theorem above_subset : above P S ⊆ S := by
  intro i hi
  exact by_contra fun hn => (lt_irrefl _) (mem_above.mp hi i hn)

theorem left_nonneg (p : Lottery C) (P : C → ℕ) (S : Finset C) :
    0 ≤ left p.prob P S := mass_nonneg p.nonneg _

theorem left_le (p : Lottery C) (P : C → ℕ) (S : Finset C) :
    left p.prob P S ≤ 1 - mass p.prob S :=
  le_sub_iff_add_le.mpr (mass_add_le_one p below_disjoint)

theorem le_right (p : Lottery C) (P : C → ℕ) (S : Finset C) :
    1 - mass p.prob S ≤ right p.prob P S :=
  sub_le_sub_left (mass_mono p.nonneg above_subset) _

theorem right_le_one (p : Lottery C) (P : C → ℕ) (S : Finset C) :
    right p.prob P S ≤ 1 := sub_le_self _ (mass_nonneg p.nonneg _)

theorem left_le_rank (p : Lottery C) (P : C → ℕ) (hi : i ∈ S) :
    left p.prob P S ≤ rank p.prob P i :=
  mass_mono p.nonneg fun _ hj => mem_prior.mpr ⟨mem_univ _, mem_below.mp hj i hi⟩

theorem left_singleton (p : C → ℝ) (P : C → ℕ) (i : C) :
    left p P {i} = rank p P i := by
  have he : below P {i} = prior P univ i := by ext j; simp
  rw [left, he]
  rfl

theorem rest_mass (p : Lottery C) (P : C → ℕ) (S : Finset C) :
    mass p.prob (rest P S) = mass p.prob S + right p.prob P S - 1 := by
  have hs : mass p.prob (rest P S) + mass p.prob (above P S) = mass p.prob S :=
    sum_sdiff above_subset
  unfold right
  linarith

theorem rest_value (p : Lottery C) (hP : Function.Injective P) (F : ℝ → ℝ)
    (S : Finset C) :
    value F p.prob P S = value F p.prob P (rest P S) + F 1 - F (right p.prob P S) := by
  have h : value F p.prob P (rest P S) + value F p.prob P (above P S) =
      value F p.prob P S := sum_sdiff above_subset
  have hc := value_compl hP F p (above P S)
  rw [initial_value hP F p.prob above_compl_initial, mass_compl] at hc
  unfold right
  linarith

theorem rest_lower (p : Lottery C) (hP : Function.Injective P) {F : ℝ → ℝ}
    (hF : IncreasingInc F) (S : Finset C) :
    inc F (left p.prob P S) (mass p.prob S + right p.prob P S - 1) ≤
      value F p.prob P (rest P S) := by
  rw [← rest_mass]
  exact pack p hP hF (left_nonneg p P S) fun _ hi =>
    left_le_rank p P (mem_sdiff.mp hi).1

theorem packed_le (p : Lottery C) (hP : Function.Injective P) (hf : f.Checks) (S : Finset C) :
    f.packed (left p.prob P S) (1 - mass p.prob S) (right p.prob P S) ≤
      f.score p.prob P S := by
  unfold Tables.packed Tables.score
  rw [rest_value p hP f.Q S]
  have h := rest_lower p hP hf.inc_Q S
  unfold inc at h
  rw [show left p.prob P S + right p.prob P S - (1 - mass p.prob S) =
    left p.prob P S + (mass p.prob S + right p.prob P S - 1) by ring]
  linarith

theorem first_le (p : Lottery C) (hP : Function.Injective P) (hf : f.Checks) (S : Finset C) :
    f.packed (left p.prob P S) (1 - mass p.prob S) 1 ≤ f.score p.prob P S := by
  have h := pack p hP hf.inc_Q (left_nonneg p P S) (fun _ hi => left_le_rank p P hi)
  unfold Tables.packed Tables.score
  unfold inc at h
  rw [show left p.prob P S + 1 - (1 - mass p.prob S) =
    left p.prob P S + mass p.prob S by ring]
  linarith [hf.monoT (right_le_one p P S)]

theorem singleton_le (p : Lottery C) (P : C → ℕ) (hf : f.Checks) (i : C) :
    (1+(52/5)*p.prob i) * f.A (rank p.prob P i) ≤ f.score p.prob P {i} := by
  have h := hf.Q_lower _ _ (rank_nonneg p P i) (p.nonneg i) (rank_add_le p P i)
  rw [Tables.score, left_singleton, value, sum_singleton]
  linarith [hf.monoT (right_le_one p P {i}), hf.T1]

omit [Fintype C] in
theorem continuous_mass (S : Finset C) : Continuous fun p : C → ℝ => mass p S :=
  continuous_finsetSum _ fun _ _ => continuous_apply _

theorem continuous_score (hf : f.Checks) (P : C → ℕ) (S : Finset C) :
    Continuous fun p => f.score p P S := by
  have hr (j : C) : Continuous fun p => rank p P j := continuous_mass _
  refine Continuous.add (Continuous.sub (Continuous.sub
    ((hf.contA.comp (continuous_mass (below P S))).add continuous_const)
    (hf.contT.comp (continuous_const.sub (continuous_mass (above P S))))) continuous_const) ?_
  exact continuous_finsetSum S fun j _ =>
    (hf.contQ.comp ((hr j).add (continuous_apply j))).sub (hf.contQ.comp (hr j))

end TruthMines.MetricVoting.GroupScores
