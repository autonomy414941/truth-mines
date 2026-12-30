module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.Cycle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The losses of the conditional laws sum to at most the information
cost of restricting to a rectangle. A coordinate with small loss
must contribute many new pairs. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon Real
namespace TruthMines.Results.StrictCircle

abbrev Scores (n : ℕ) := Vec n → Fin n → ℝ

variable {n : ℕ}

def event (s t : Finset (Vec n)) (x y : Vec n) := bit s x * bit t y

def table (s t : Finset (Vec (n+1))) (i : Fin (n+1)) (v : (Fin n → View)) (a b : Site) :=
  av (draw (event (slice s i a) (slice t i b)) v)

def charge (s t : Finset (Vec (n+1))) (i : Fin (n+1)) :=
  av fun v => gap (table s t i v)

theorem table_marginal (s t : Finset (Vec (n+1))) (i : Fin (n+1)) (v : (Fin n → View)) (w : View) :
    expose (table s t i v) w = marginal (draw (event s t) (ins i w v)) i := by
  funext r
  apply av_congr
  intro u
  rw [draw_ins]
  simp only [draw,event,bit_slice]

theorem charge_eq (s t : Finset (Vec (n+1))) (i : Fin (n+1)) :
    charge s t i = av (fun v => ent (marginal (draw (event s t) v) i)) := by
  rw [av_ins i (fun v => ent (marginal (draw (event s t) v) i))]
  unfold charge gap
  simp_rw [table_marginal]

theorem event_nonneg (s t : Finset (Vec n)) (x y : Vec n) : 0 ≤ event s t x y :=
  mul_nonneg (bit_nonneg s x) (bit_nonneg t y)

theorem charge_nonneg (s t : Finset (Vec (n+1))) (i : Fin (n+1)) : 0 ≤ charge s t i :=
  av_nonneg fun _ => gap_nonneg fun _ _ => av_nonneg fun _ => event_nonneg _ _ _ _

theorem charges (s t : Finset (Vec (n+1))) :
    (∑ i, charge s t i) ≤ -(joint s t * log (joint s t)) := by
  let f := draw (event s t)
  have nn (v : (Fin (n+1) → View)) (u : (Fin (n+1) → Hidden)) : 0 ≤ f v u := event_nonneg _ _ _ _
  have e (v : (Fin (n+1) → View)) (u : (Fin (n+1) → Hidden)) : f v u * log (f v u) = 0 := by
    unfold f draw event bit
    split_ifs <;> simp
  simp_rw [charge_eq]
  rw [← av_sum (fun i v => ent (marginal (f v) i))]
  have b := av_le fun v => ent_marginals (nn v)
  have h := ent_nonneg (f := fun v => av (f v)) (fun v => av_nonneg (nn v))
  refine b.trans ?_
  change _ ≤ -(av (fun v => av (f v)) * log (av fun v => av (f v)))
  unfold ent at *
  simp_rw [e,av_const,av_sub]
  rw [av_const]
  linarith

def score (f : Scores (n+1)) (i : Fin (n+1)) (a : Site) (x : Vec n) := f (ins i a x) i

def hit (s t : Finset (Vec (n+1))) (f g : Scores (n+1)) (i : Fin (n+1))
    (a b : Site) (x y : Vec n) :=
  event (slice s i a) (slice t i b) x y * flag (Miss a b (score f i a x) (score g i b y))

def extra (s t : Finset (Vec (n+1))) (f g : Scores (n+1)) (i : Fin (n+1)) :=
  ∑ a, ∑ b, law (hit s t f g i a b)

private def reach (d : View → Step → Site) (v : (Fin n → View)) (x : (Fin n → Step)) : Vec n :=
  fun i => d (v i) (x i)

private def restrict (d : View → Step → Site) (v : (Fin n → View)) (s : Finset (Vec n)) :=
  univ.filter fun x => reach d v x ∈ s

private theorem bit_restrict (d : View → Step → Site) (v : (Fin n → View))
    (s : Finset (Vec n)) (x : (Fin n → Step)) :
    bit (restrict d v s) x = bit s (reach d v x) := by simp [bit,restrict]

private theorem table_product (s t : Finset (Vec (n+1))) (i : Fin (n+1))
    (v : (Fin n → View)) (a b : Site) :
    table s t i v a b =
      mass (restrict left v (slice s i a)) * mass (restrict right v (slice t i b)) := by
  rw [table,av_word_pair,mass_av,mass_av,← av_mul]
  apply av_congr
  intro x
  rw [← mul_av,bit_restrict]
  apply av_congr
  intro y
  rw [bit_restrict]
  rfl

private theorem fiber_bound (s t : Finset (Vec (n+1))) (f g : Scores (n+1)) (i : Fin (n+1))
    (v : (Fin n → View)) : walk (table s t i v) ≤ 1000000 * gap (table s t i v) +
      240 * ∑ a, ∑ b, av (draw (hit s t f g i a b) v) := by
  have p := cycle_bound (fun a => restrict left v (slice s i a))
    (fun b => restrict right v (slice t i b)) (fun a x => score f i a (reach left v x))
    (fun b y => score g i b (reach right v y))
  simp_rw [← table_product] at p
  refine p.trans (le_of_eq ?_)
  congr 2
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [av_word_pair]
  unfold hits
  simp_rw [bit_restrict]
  rfl

private theorem av_table (s t : Finset (Vec (n+1))) (i : Fin (n+1)) :
    av (fun v => walk (table s t i v)) = joint s t := by
  rw [joint_ins s t i]
  unfold walk outMean
  rw [av_swap]
  exact av_congr fun _ => av_swap _

theorem extra_bound (s t : Finset (Vec (n+1))) (f g : Scores (n+1)) (i : Fin (n+1)) :
    joint s t ≤ 1000000 * charge s t i + 240 * extra s t f g i := by
  have p := av_le (fiber_bound s t f g i)
  rw [av_table,av_add,mul_av,mul_av] at p
  simp_rw [av_sum (fun a v => ∑ b, av (draw (hit s t f g i a b) v)),
    av_sum (fun b v => av (draw (hit s t f g i _ b) v))] at p
  exact p

end TruthMines.Results.StrictCircle
