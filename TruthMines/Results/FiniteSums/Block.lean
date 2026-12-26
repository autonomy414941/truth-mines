module

public import TruthMines.Results.FiniteSums.Gain
public import TruthMines.Results.FiniteSums.Mask

/-!
# One fair bit for each possible value of a summand
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

/-- A uniformly random subset. -/
def subsets (s : Finset G) : Law (Finset G) where
  s := s.powerset
  p t := if t ⊆ s then ((2:ℝ)^s.card)⁻¹ else 0
  nn _ := by split <;> positivity
  mem t := by
    rw [mem_powerset]
    split <;> simp_all
  total := by
    rw [sum_congr rfl (g := fun _ ↦ ((2:ℝ)^s.card)⁻¹)
        (fun _ ht ↦ ite_eq_left (mem_powerset.mp ht))]
    simp [nsmul_eq_mul]

omit [AddCommGroup G] in
theorem E_subset (s : Finset G) (f : Finset G → ℝ) :
    (subsets s).E f = ((2:ℝ)^s.card)⁻¹ * ∑ t ∈ s.powerset, f t := by
  rw [E, mul_sum]
  exact sum_congr rfl fun t ht ↦ by
    simp only [subsets, ite_eq_left (mem_powerset.mp ht)]

omit [AddCommGroup G] in
theorem E_insert {s : Finset G} {b : G} (hb : b ∉ s) (f : Finset G → ℝ) :
    (subsets (insert b s)).E f =
      ((subsets s).E f + (subsets s).E (fun t ↦ f (insert b t))) / 2 := by
  rw [E_subset, E_subset, E_subset, sum_powerset_insert hb, card_insert_of_notMem hb, pow_succ]
  rw [mul_inv]
  ring

def value (a : G) (t : Finset G) := ∑ b ∈ t, (b-a)

def block (s : Finset G) (a : G) :=
  image (subsets s).s (subsets s).p (fun _ ↦ (subsets s).pos) (subsets s).total (value a)

theorem E_block (s : Finset G) (a : G) (f : G → ℝ) :
    (block s a).E f = (subsets s).E (fun t ↦ f (value a t)) := E_image _ _

theorem mem_block (a : G) {s t : Finset G} (h : t ⊆ s) :
    value a t ∈ (block s a).s := mem_image.mpr ⟨t,mem_powerset.mpr h,rfl⟩

@[simp] theorem block_empty (a : G) : block ∅ a = unit := by
  ext f
  simp [E_block,E_subset,value]

theorem block_insert {s : Finset G} {b : G} (hb : b ∉ s) (a : G) :
    block (insert b s) a = (coin (b-a)).plus (block s a) := by
  ext f
  rw [E_step,E_block,E_block,E_block,E_insert hb]
  congr 2
  apply (subsets s).congr
  intro t ht
  have hn : b ∉ t := fun h ↦ hb (mem_powerset.mp ht h)
  simp [value,sum_insert hn]

theorem fair_block (s : Finset G) (a : G) : (block s a).Fair := by
  induction s using Finset.induction_on with
  | empty => rw [block_empty]; exact .start
  | @insert b s hb ih => rw [block_insert hb]; exact .step _ ih

theorem block_cost (s : Finset G) (a : G) (q : Law G) :
    ((block s a).plus q).H - q.H ≤ ∑ b ∈ s, q.gain (b-a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [block_insert hb,assoc,sum_insert hb]
    have h := diminish (block s a) q (b-a)
    unfold gain at *
    linarith

end Law

end TruthMines.Results.FiniteSums
