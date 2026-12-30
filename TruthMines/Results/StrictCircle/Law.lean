module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.Edges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Product of the uniform close-pair laws. The description by
exposed and hidden letters will be used to charge imbalances to
the entropy of the hidden letters. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon
namespace TruthMines.Results.StrictCircle

abbrev Vec (n : ℕ) := (Fin n → Site)

variable {n : ℕ}

def fstW (v : (Fin n → View)) (u : (Fin n → Hidden)) : Vec n := fun i => left (v i) (u i).1
def sndW (v : (Fin n → View)) (u : (Fin n → Hidden)) : Vec n := fun i => right (v i) (u i).2

def draw (f : Vec n → Vec n → ℝ) (v : (Fin n → View)) (u : (Fin n → Hidden)) :=
  f (fstW v u) (sndW v u)

def law (f : Vec n → Vec n → ℝ) := Finset.expect univ fun v => Finset.expect univ (draw f v)

def slice (s : Finset (Vec (n+1))) (i : Fin (n+1)) (a : Site) :=
  univ.filter fun x => ins i a x ∈ s

theorem bit_slice (s : Finset (Vec (n+1))) (i : Fin (n+1)) (a : Site) (x : Vec n) :
    bit s (ins i a x) = bit (slice s i a) x := by simp [bit,slice]

theorem mass_slice (s : Finset (Vec (n+1))) (i : Fin (n+1)) : Finset.expect univ (mass ∘ slice s i) = mass s := by
  simp only [Function.comp_def,mass_av]
  rw [av_ins' i (bit s)]
  simp_rw [bit_slice]

theorem draw_ins (f : Vec (n+1) → Vec (n+1) → ℝ) (i : Fin (n+1))
    (v : (Fin n → View)) (u : (Fin n → Hidden)) (w : View) (t : Hidden) :
    draw f (ins i w v) (ins i t u) =
      f (ins i (left w t.1) (fstW v u)) (ins i (right w t.2) (sndW v u)) := by
  unfold draw fstW sndW
  rw [ins_map (fun v (u : Hidden) => left v u.1), ins_map (fun v (u : Hidden) => right v u.2)]

theorem law_ins (f : Vec (n+1) → Vec (n+1) → ℝ) (i : Fin (n+1)) :
    law f = walk (fun a b => law fun x y => f (ins i a x) (ins i b y)) := by
  rw [← walk_expose,law,av_ins' i]
  apply Finset.expect_congr rfl
  intro w _
  unfold expose law
  rw [Finset.expect_comm _ _ (fun (t : Hidden) v => Finset.expect univ (draw (fun x y => f (ins i (left w t.1) x)
    (ins i (right w t.2) y)) v))]
  apply Finset.expect_congr rfl
  intro v _
  rw [av_ins' i]
  exact Finset.expect_congr rfl fun t _ => Finset.expect_congr rfl fun u _ => draw_ins f i v u w t

theorem law_zero (f : Vec 0 → Vec 0 → ℝ) : law f = f Fin.elim0 Fin.elim0 := by
  rw [law,av_zero_word,av_zero_word,draw,Subsingleton.elim (fstW _ _) Fin.elim0,
    Subsingleton.elim (sndW _ _) Fin.elim0]

theorem law_le {f g : Vec n → Vec n → ℝ} (p : ∀ x y, f x y ≤ g x y) : law f ≤ law g :=
  Finset.expect_le_expect (s := univ) fun _ _ => Finset.expect_le_expect (s := univ) fun _ _ => p _ _

theorem law_nonneg {f : Vec n → Vec n → ℝ} (p : ∀ x y, 0 ≤ f x y) : 0 ≤ law f :=
  Finset.expect_nonneg (s := univ) fun _ _ => Finset.expect_nonneg (s := univ) fun _ _ => p _ _

theorem law_add (f g : Vec n → Vec n → ℝ) :
    law (fun x y => f x y + g x y) = law f + law g := by
  unfold law draw
  simp only [Finset.expect_add_distrib]

theorem law_first (f : Vec n → ℝ) : law (fun x _ => f x) = Finset.expect univ f := by
  induction n with
  | zero => rw [law_zero,av_zero_word]
  | succ n ih =>
    rw [law_ins _ 0,av_ins' 0]
    simp_rw [ih]
    unfold walk outMean
    simp only [Fintype.expect_const]

theorem law_second (f : Vec n → ℝ) : law (fun _ y => f y) = Finset.expect univ f := by
  induction n with
  | zero => rw [law_zero,av_zero_word]
  | succ n ih =>
    rw [law_ins _ 0,av_ins' 0,walk_swap]
    simp_rw [ih]
    unfold walk outMean
    simp only [Fintype.expect_const]

def joint (s t : Finset (Vec n)) := law fun x y => bit s x * bit t y

theorem joint_ins (s t : Finset (Vec (n+1))) (i : Fin (n+1)) :
    joint s t = walk (fun a b => joint (slice s i a) (slice t i b)) := by
  unfold joint
  rw [law_ins _ i]
  simp_rw [bit_slice]

theorem joint_nonneg (s t : Finset (Vec n)) : 0 ≤ joint s t :=
  law_nonneg fun x y => mul_nonneg (bit_nonneg s x) (bit_nonneg t y)

theorem joint_left (s t : Finset (Vec n)) : joint s t ≤ mass s := by
  rw [mass_av,← law_first]
  exact law_le fun x y => mul_le_of_le_one_right (bit_nonneg s x) (bit_le_one t y)

theorem joint_right (s t : Finset (Vec n)) : joint s t ≤ mass t := by
  rw [mass_av,← law_second]
  exact law_le fun x y => mul_le_of_le_one_left (bit_nonneg t y) (bit_le_one s x)

def pool (s t : Finset (Vec n)) := (mass s + mass t)/2

theorem pool_nonneg (s t : Finset (Vec n)) : 0 ≤ pool s t :=
  div_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (by norm_num)

theorem joint_pool (s t : Finset (Vec n)) : joint s t ≤ pool s t := by
  unfold pool
  linarith [joint_left s t,joint_right s t]

end TruthMines.Results.StrictCircle
