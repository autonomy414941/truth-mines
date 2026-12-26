module

public import TruthMines.Results.CliqueFreeLists.Exponential

/-!
# The change in uncovered predecessor weight for one list color
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeLists

variable {V : Type*}

open CliqueFreeFractional

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r m : ℕ} {a b s : ℝ} {f : V → ℕ}

variable {L : Law (Independent G S)} {w : V → ℝ}

variable {K : Type*} {H : V → Finset K} {R D : Finset K} {i : K} {t : ℝ}

open Real

/-- Remaining weight at a vertex when the unprocessed colors are R. -/
def factor (H : V → Finset K) (d : ℕ) (b : ℝ) (R : Finset K) (x : V) :=
  (1-b/d)^#(H x ∩ R)

def eligible (H : V → Finset K) (U : Finset V) (i : K) :=
  U.filter fun x => i ∈ H x

/-- Still uncolored after the independent set I is offered color i. -/
def left (H : V → Finset K) (U : Finset V) (i : K) (I : Finset V) :=
  U.filter fun x => ¬(i ∈ H x ∧ x ∈ I)

theorem left_sub (H : V → Finset K) (U : Finset V) (i : K) (I : Finset V) :
    left H U i I ⊆ U := filter_subset _ _

theorem Rates.factor_range (h : Rates d m b s) (H : V → Finset K) (R : Finset K)
    (U : Finset V) : Bounded U (factor H d b R) := by
  intro x _
  have nn := sub_nonneg.mpr ((div_le_one (by exact_mod_cast h.pos)).mpr h.cap)
  have ub : 1-b/d ≤ 1 := sub_le_self _ (div_nonneg (by linarith [h.gain]) (by positivity))
  exact ⟨pow_nonneg nn _,pow_le_one₀ nn ub⟩

theorem factor_step (fresh : i ∉ R) (H : V → Finset K) (d : ℕ) (b : ℝ) (x : V) :
    factor H d b (insert i R) x =
      factor H d b R x - b/d * (if i ∈ H x then factor H d b R x else 0) := by
  by_cases e : i ∈ H x
  · have eq : H x ∩ insert i R = insert i (H x ∩ R) := by ext; simp; grind
    rw [ite_eq_left e]
    unfold factor
    rw [eq,card_insert_of_notMem (by simp [fresh]),pow_succ]
    ring
  have eq : H x ∩ insert i R = H x ∩ R := by ext; simp; grind
  simp [factor,eq,e]

theorem before (fresh : i ∉ R) (H : V → Finset K) (d : ℕ) (b : ℝ) (U : Finset V) :
    ∑ x ∈ U, factor H d b (insert i R) x =
      (∑ x ∈ U, factor H d b R x) - b/d * ∑ x ∈ eligible H U i, factor H d b R x := by
  simp only [factor_step fresh, eligible, sum_sub_distrib, ← mul_sum,sum_filter]

theorem after (H : V → Finset K) (w : V → ℝ) (i : K) (I : Finset V)
    (G : SimpleGraph V) (f : V → ℕ) (U : Finset V) (y : V) :
    ∑ x ∈ back G f (left H U i I) y, w x =
      (∑ x ∈ back G f U y, w x) - draw (eligible H (back G f U y) i) w I := by
  have eq : back G f (left H U i I) y = left H (back G f U y) i I := by
    ext x
    simp only [mem_back,left,mem_filter]
    grind
  rw [eq,left,draw,eligible,sum_filter,sum_filter,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by
    by_cases h : i ∈ H x <;> by_cases k : x ∈ I <;> simp [hit,h,k]

/-- At threshold t the terminal value detects a residual predecessor
set of size at least t. -/
def exposure (G : SimpleGraph V) (f : V → ℕ) (H : V → Finset K) (d : ℕ)
    (b s t : ℝ) (R : Finset K) (U : Finset V) (y : V) :=
  exp (s * ((∑ x ∈ back G f U y, factor H d b R x) - t))

theorem exposure_avg (law : Spread S d m b L) (h : Rates d m b s)
    (bound : Bound G f S d) (sub : U ⊆ S) (fresh : i ∉ R) (hy : y ∈ S)
    (H : V → Finset K) (t : ℝ) :
    (exposure G f H d b s t R U y +
      L.E (fun I => exposure G f H d b s t R (left H U i I) y)) / 2 ≤
        exposure G f H d b s t (insert i R) U y := by
  let A := eligible H (back G f U y) i
  let w := factor H d b R
  let value := exposure G f H d b s t R U y
  have a : A ⊆ back G f S y := (filter_subset _ _).trans (back_mono G f sub y)
  have le := law.discount h (a.trans (filter_subset _ _))
    ((card_le_card a).trans (bound _ hy)) (h.factor_range H R A)
  have sold (I : Finset V) : exposure G f H d b s t R (left H U i I) y =
      value * exp (-(s * draw A w I)) := by
    unfold value exposure A w
    rw [after, ← exp_add]
    congr 1
    ring
  have old : exposure G f H d b s t (insert i R) U y =
      value * exp (-(s*(b/d)*∑ x ∈ A, w x)) := by
    unfold value exposure A w
    rw [before fresh, ← exp_add]
    congr 1
    ring
  simp only [sold,L.mul,old]
  apply le_trans _ (mul_le_mul_of_nonneg_left le (show 0 ≤ value from (exp_pos _).le))
  change (value + _)/2 ≤ _
  exact le_of_eq (by ring)

end TruthMines.Results.CliqueFreeLists
