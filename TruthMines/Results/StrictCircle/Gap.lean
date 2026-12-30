module

public import Mathlib.Analysis.Real.Sqrt
public import TruthMines.Results.StrictCircle.Entropy
public import TruthMines.Results.StrictCircle.Edges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two uses of the same entropy loss. Along a row or column of the
close-pair relation, the square roots of the entries are close if
little entropy remains after revealing the endpoint. Any two entries
can be linked by three such steps. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon Real
namespace TruthMines.Results.StrictCircle

def gap (h : Site → Site → ℝ) := Finset.expect univ fun v => ent (expose h v)
def information (h : Site → Site → ℝ) := walk (fun a b => h a b * log (h a b)) - walk h * log (walk h)

variable {h : Site → Site → ℝ}

theorem gap_identity (h : Site → Site → ℝ) :
    gap h = information h - (ent (outMean h) + ent (outMean (fun x y => h y x))) / 2 := by
  unfold gap ent
  rw [Finset.expect_sub_distrib]
  have e : Finset.expect univ (fun v => Finset.expect univ fun u => expose h v u * log (expose h v u)) =
      walk fun a b => h a b * log (h a b) := walk_expose (fun a b => h a b * log (h a b))
  rw [e,av_view (fun v => Finset.expect univ (expose h v) * log (Finset.expect univ (expose h v)))]
  simp_rw [expose_false,expose_true]
  have t : Finset.expect univ (outMean (fun x y => h y x)) = Finset.expect univ (outMean h) := (walk_swap h).symm
  rw [t]
  unfold information walk
  ring

theorem gap_nonneg (hh : ∀ a b, 0 ≤ h a b) : 0 ≤ gap h :=
  Finset.expect_nonneg (s := univ) fun _ _ => ent_nonneg fun _ => hh _ _

private theorem within (hh : ∀ a b, 0 ≤ h a b) (v : View) (u : Hidden) :
    (√(expose h v u) - √(Finset.expect univ (expose h v)))^2 ≤ 90 * gap h := by
  have p := av_single (f := fun t => (√(expose h v t) - √(Finset.expect univ (expose h v)))^2)
    (fun _ => sq_nonneg _) u
  have q := ent_hellinger (f := expose h v) fun _ => hh _ _
  have s := av_single (f := fun w => ent (expose h w))
    (fun _ => ent_nonneg fun _ => hh _ _) v
  norm_num [View,Hidden,Step,Site] at p s
  unfold gap
  linarith only [p,q,s]

private theorem same_view (hh : ∀ a b, 0 ≤ h a b) (v : View) (u t : Hidden) :
    (√(expose h v u) - √(expose h v t))^2 ≤ 360 * gap h := by
  nlinarith only [within hh v u, within hh v t,
    sq_nonneg (√(expose h v u) + √(expose h v t) - 2*√(Finset.expect univ (expose h v)))]

private theorem same_row (hh : ∀ a b, 0 ≤ h a b) {a b c : Site} (e : Close a b) (g : Close a c) :
    (√(h a b) - √(h a c))^2 ≤ 360 * gap h := by
  obtain ⟨i,rfl⟩ := move_close _ _ e
  obtain ⟨j,rfl⟩ := move_close _ _ g
  exact same_view hh (false,a) (0,i) (0,j)

private theorem same_col (hh : ∀ a b, 0 ≤ h a b) {a b c : Site} (e : Close a c) (g : Close b c) :
    (√(h a c) - √(h b c))^2 ≤ 360 * gap h := by
  obtain ⟨i,rfl⟩ := move_close _ _ (close_symm _ _ e)
  obtain ⟨j,rfl⟩ := move_close _ _ (close_symm _ _ g)
  exact same_view hh (true,c) (i,0) (j,0)

private theorem three_steps {x y z w d : ℝ} (a : (x-y)^2 ≤ d) (b : (y-z)^2 ≤ d)
    (c : (z-w)^2 ≤ d) : (x-w)^2 ≤ 9*d := by
  nlinarith only [a,b,c,sq_nonneg (x-y-(y-z)),sq_nonneg (y-z-(z-w)),sq_nonneg (x-y-(z-w))]

theorem spread (hh : ∀ a b, 0 ≤ h a b) {a b c d : Site} (e : Close a b) (f : Close c d) :
    (h a b - h c d)^2 ≤ 194400 * walk h * gap h := by
  obtain ⟨z,ha,hc⟩ := common a c
  have p := three_steps (same_row hh e ha) (same_col hh ha hc) (same_row hh hc f)
  have q : (√(h a b) + √(h c d))^2 ≤ 60 * walk h := by
    nlinarith only [sq_nonneg (√(h a b) - √(h c d)),sq_sqrt (hh a b),sq_sqrt (hh c d),
      walk_single hh e,walk_single hh f]
  have u := mul_le_mul_of_nonneg p q (sq_nonneg _) ((sq_nonneg _).trans q)
  rw [← mul_pow, mul_comm (_ - _) (_ + _), ← sq_sub_sq, sq_sqrt (hh _ _), sq_sqrt (hh _ _)] at u
  linarith

theorem deviation (hh : ∀ a b, 0 ≤ h a b) {a b : Site} (e : Close a b) :
    (h a b - walk h)^2 ≤ 194400 * walk h * gap h := by
  have p := walk_le (fun c d f => spread hh e (c := c) (d := d) f)
  rw [walk_const] at p
  refine le_trans ?_ p
  have q := walk_nonneg (h := fun c d => (h c d - walk h)^2) (fun _ _ _ => sq_nonneg _)
  simp_rw [sub_sq,walk_add,walk_sub,mul_walk,walk_mul,walk_const] at q ⊢
  rw [mul_walk] at q
  linarith

theorem gap_control (hh : ∀ a b, 0 ≤ h a b) (p : 0 < walk h) :
    information h ≤ 194400 * gap h := by
  have t := walk_le (h := fun a b => walk h * loss (h a b) (walk h))
    (fun a b e => (loss_upper (hh a b) p).trans (deviation hh e))
  rw [walk_const,mul_walk] at t
  unfold loss at t
  rw [walk_add,walk_sub,walk_sub,walk_const,walk_mul] at t
  apply (mul_le_mul_iff_right₀ p).mp
  unfold information
  linarith

theorem balanced (hh : ∀ a b, 0 ≤ h a b) (g : 1000000 * gap h ≤ walk h)
    {a b : Site} (e : Close a b) : walk h ≤ 2 * h a b := by
  have p := walk_nonneg (h := h) fun _ _ _ => hh _ _
  by_contra! h'
  nlinarith only [deviation hh e, mul_le_mul_of_nonneg_left g p,
    mul_pos (sub_pos.mpr h') (show 0 < 3*walk h-2*h a b by linarith [hh a b]),sq_nonneg (walk h)]

end TruthMines.Results.StrictCircle
