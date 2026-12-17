module

public import TruthMines.DiffusionSingularity.Kinetics

@[expose] public noncomputable section

namespace TruthMines.DiffusionSingularity

variable {J : Type} [DecidableEq J]

/-- Equality of complexes means equality of all multiplicities. -/
def counts (l : List J) : J → ℕ := fun i => l.count i

namespace Exchange

variable [Fintype J]

def outgoing (r : Exchange J) (e : J → ℝ) (y : J → ℕ) :=
  (if counts r.src = y then r.forward * mono e r.src else 0) +
  (if counts r.dst = y then r.reverse * mono e r.dst else 0)

def incoming (r : Exchange J) (e : J → ℝ) (y : J → ℕ) :=
  (if counts r.src = y then r.reverse * mono e r.dst else 0) +
  (if counts r.dst = y then r.forward * mono e r.src else 0)

end Exchange

variable [Fintype J]

def ComplexBalanced (L : List (Exchange J)) (e : J → ℝ) : Prop :=
  (∀ i, 0 < e i) ∧ ∀ y : J → ℕ,
    (L.map fun r => r.outgoing e y).sum = (L.map fun r => r.incoming e y).sum

lemma Detailed.complex {L : List (Exchange J)} {e : J → ℝ} (h : Detailed L e) :
    ComplexBalanced L e := by
  refine ⟨h.1,fun y => congrArg List.sum ?_⟩
  apply List.map_congr_left
  intro r hr
  simp only [Exchange.incoming, Exchange.outgoing, (h.2 r hr).2.2]

/-- Delete any exchange with zero stoichiometric vector. -/
def effective (L : List (Exchange J)) :=
  L.filter fun r => decide (counts r.src ≠ counts r.dst)

lemma mem_effective {L : List (Exchange J)} {r : Exchange J} :
    r ∈ effective L ↔ r ∈ L ∧ counts r.src ≠ counts r.dst := by
  simp [effective]

lemma effective_field (L : List (Exchange J)) (v : J → ℝ) (i : J) :
    field (effective L) v i = field L v i := by
  induction L with
  | nil => simp [effective,field]
  | cons r rs ih =>
    by_cases h : counts r.src = counts r.dst
    · have he : r.src.count i = r.dst.count i := congrFun h i
      have hz : r.force v i = 0 := by simp [Exchange.force,he]
      rw [show effective (r :: rs) = effective rs by simp [effective,h],ih]
      simp [field,hz]
    · rw [show effective (r :: rs) = r :: effective rs by simp [effective,h]]
      simp only [field,List.map_cons,List.sum_cons] at *
      rw [ih]

end TruthMines.DiffusionSingularity
