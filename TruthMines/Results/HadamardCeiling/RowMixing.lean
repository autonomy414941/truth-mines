module

public import TruthMines.Results.HadamardCeiling.Fibres
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-!
Real-valued functions on binary matrices contract in variance by at
least a factor of two in one full rank-one step. Split off the first
row. The residual has mean zero in that row. A random toggle in the
row gives a factor of two on the residual independently of all the
lower-row translations, and induction handles the row mean.
-/

variable {A B U I : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype I]

theorem sq_mean (g : I → ℝ) : (𝔼 x, g x)^2 ≤ 𝔼 x, g x ^ 2 := by
  cases isEmpty_or_nonempty I with
  | inl _ => simp
  | inr _ =>
    simpa only [one_mul, one_pow, Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ (fun _ => 1) g

theorem mean_dev [Nonempty I] (g : I → ℝ) (c : ℝ) :
    (𝔼 x, (g x - c)^2) = (𝔼 x, g x^2) - 2 * (𝔼 x, g x) * c + c^2 := by
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect,
    Fintype.expect_const]

theorem two_bits (g : ZMod 2 → ℝ) : (𝔼 a, g a) = (g 0 + g 1) / 2 := by
  rw [expect_eq_sum_div_card, show (univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp

variable [AddCommGroup A] [AddCommGroup B] [Nonempty U]

def walk (G : U → A) (g : A → ℝ) (x : A) : ℝ := 𝔼 u, g (x+G u)

theorem walk_mean (G : U → A) (g : A → ℝ) :
    (𝔼 x, walk G g x) = 𝔼 x, g x := by
  unfold walk
  rw [expect_comm]
  simp only [shift_right _ g, Fintype.expect_const]

def Mixes (G : U → A) : Prop :=
  ∀ g : A → ℝ, (𝔼 x, walk G g x ^ 2) ≤ ((𝔼 x, g x ^ 2) + (𝔼 x, g x)^2)/2

private def splitMean (g : B × A → ℝ) (y : A) := 𝔼 x : B, g (x,y)

private def res (g : B × A → ℝ) (z : B × A) := g z - splitMean g z.2

omit [Fintype A] [AddCommGroup A] in
private theorem res_zero (g : B × A → ℝ) (y : A) : (𝔼 x, res g (x,y)) = 0 := by
  simp only [res, splitMean, expect_sub_distrib, Fintype.expect_const, sub_self]

omit [AddCommGroup A] in
private theorem res_mean (g : B × A → ℝ) :
    (𝔼 z, res g z ^ 2) = (𝔼 z, g z ^ 2) - 𝔼 y, splitMean g y ^ 2 := by
  rw [mean_prod, mean_prod, expect_comm, expect_comm (f := fun x y => g (x,y)^2),
    ← expect_sub_distrib]
  refine mean_eq _ _ fun y => ?_
  change (𝔼 x, (g (x,y) - splitMean g y)^2) = _
  rw [mean_dev]
  unfold splitMean
  ring

private theorem bit_variance (g : B → ℝ) (h : (𝔼 x, g x) = 0) :
    (𝔼 b, 𝔼 x, ((g x + g (x+b))/2)^2) = (𝔼 x, g x^2)/2 := by
  have p (x : B) :
      (𝔼 b, ((g x + g (x+b))/2)^2) = (g x ^ 2 + (𝔼 u, g u ^ 2)) * (1/4) := by
    rw [shift_mean x (fun z => ((g x + g z)/2)^2)]
    have j (z : B) : ((g x + g z)/2)^2 =
        (g x^2 + 2*g x*g z + g z^2)*(1/4) := by ring
    simp only [j, ← expect_mul, expect_add_distrib, Fintype.expect_const,
      ← mul_expect, h, mul_zero, add_zero]
  rw [expect_comm]
  simp only [p, ← expect_mul, expect_add_distrib, Fintype.expect_const]
  ring

variable {n : ℕ}

/-- Add a top row, using a fresh mask bit but the same row vector. -/
def extend (G : Word n × U → A) (w : Word n × (ZMod 2 × U)) : Word n × A :=
  (w.2.1 • w.1, G (w.1,w.2.2))

omit [Fintype A] [Nonempty U] in
private theorem first_mean (G : Word n × U → A) (g : Word n × A → ℝ) :
    splitMean (walk (extend G) g) = walk G (splitMean g) := by
  funext y
  unfold splitMean walk
  rw [expect_comm, mean_prod, mean_prod]
  refine mean_eq _ _ fun b => ?_
  rw [mean_prod]
  have h (a : ZMod 2) (u : U) :
      (𝔼 x, g ((x,y)+extend G (b,a,u))) = 𝔼 x, g (x, y+G (b,u)) :=
    shift_right (a • b) (fun x => g (x, y+G (b,u)))
  simp only [h, Fintype.expect_const]

omit [Fintype A] [Nonempty U] in
private theorem walk_res (G : Word n × U → A) (g : Word n × A → ℝ) :
    res (walk (extend G) g) = walk (extend G) (res g) := by
  funext z
  simp only [res, first_mean, walk, expect_sub_distrib]
  congr 1
  rw [mean_prod, mean_prod]
  simp only [mean_prod, extend, Prod.snd_add, Fintype.expect_const]

private def flipAvg (g : Word n × A → ℝ) (w : Word n × U) (v : A) (z : Word n × A) :=
  (g (z.1,z.2+v) + g (z.1+w.1,z.2+v))/2

omit [Fintype A] [Nonempty U] in
private theorem extend_avg (G : Word n × U → A) (g : Word n × A → ℝ)
    (z : Word n × A) :
    walk (extend G) g z = 𝔼 w, flipAvg g w (G w) z := by
  unfold walk
  rw [mean_prod, mean_prod]
  refine mean_eq _ _ fun b => ?_
  rw [mean_prod, expect_comm]
  refine mean_eq _ _ fun u => ?_
  rw [two_bits]
  obtain ⟨r,s⟩ := z
  simp only [extend, zero_smul, one_smul, flipAvg, Prod.mk_add_mk, add_zero]

omit [Fintype U] [Nonempty U] in
private theorem flip_shift (g : Word n × A → ℝ) (w : Word n × U) (v : A) :
    (𝔼 z, flipAvg g w v z ^ 2) = 𝔼 y, 𝔼 x, ((g (x,y) + g (x+w.1,y))/2)^2 := by
  rw [mean_prod]
  conv_rhs => rw [expect_comm]
  exact mean_eq _ _ fun x =>
    shift_right v (fun y => ((g (x,y)+g (x+w.1,y))/2)^2)

private theorem res_bound (G : Word n × U → A) (g : Word n × A → ℝ) :
    (𝔼 z, walk (extend G) (res g) z ^ 2) ≤ (𝔼 z, res g z ^ 2)/2 := by
  simp_rw [extend_avg]
  refine (mean_le fun z => sq_mean (fun w => flipAvg (res g) w (G w) z)).trans ?_
  rw [expect_comm]
  simp_rw [flip_shift]
  simp only [mean_prod, Fintype.expect_const]
  rw [expect_comm, expect_comm (f := fun x y => res g (x,y)^2)]
  have h (y : A) := bit_variance (fun x => res g (x,y)) (res_zero g y)
  simp_rw [h]
  simp only [div_eq_mul_inv, ← expect_mul, le_refl]

theorem extend_mixes {G : Word n × U → A} (h : Mixes G) : Mixes (extend G) := by
  intro g
  have h1 := res_bound G g
  rw [← walk_res, res_mean, res_mean, first_mean] at h1
  have h2 := h (splitMean g)
  have h3 : (𝔼 y, splitMean g y) = 𝔼 z, g z := by
    rw [mean_prod, expect_comm]
    rfl
  rw [h3] at h2
  linarith

variable {D V : Type} [Fintype D] [Fintype V] [AddCommGroup D] [Nonempty V]

omit [Nonempty V] [Nonempty U] in
private theorem mixes_equiv (a : A ≃ D) (b : U ≃ V) (G : U → A)
    (H : V → D) (h : Mixes G) (ha : ∀ x u, a (x + G u) = a x + H (b u)) :
    Mixes H := by
  intro g
  have h1 (x : A) : walk G (g ∘ a) x = walk H g (a x) := by
    unfold walk
    rw [← change_mean b (fun v => g (a x+H v))]
    exact mean_eq _ _ fun u => by simp only [Function.comp_apply, ha]
  have t := h (g ∘ a)
  simp only [h1, Function.comp_apply, change_mean a g, change_mean a (fun x => g x^2),
    change_mean a (fun x => walk H g x ^ 2)] at t
  exact t

def tensor (m n : ℕ) (w : Word n × Word m) : Rows m n :=
  fun i => w.2 i • w.1

theorem tensor_mixes (m n : ℕ) : Mixes (tensor m n) := by
  induction m with
  | zero =>
    intro g
    have c (x : Rows 0 n) : g x = g 0 := congrArg g (Subsingleton.elim x _)
    simp only [walk, c, Fintype.expect_const]
    linarith
  | succ m ih =>
    let a : Board m n ≃ Rows (m+1) n := Fin.consEquiv (fun _ => Word n)
    let b : ZMod 2 × Word m ≃ Word (m+1) := Fin.consEquiv (fun _ => ZMod 2)
    refine mixes_equiv a (Equiv.prodCongr (Equiv.refl (Word n)) b)
      (extend (tensor m n)) _ (extend_mixes ih) ?_
    intro x u
    obtain ⟨v,s⟩ := u
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [a, b, Fin.consEquiv_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.refl_apply,
        Fin.cons_zero, Fin.cons_succ, extend, tensor, Prod.fst_add, Prod.snd_add, Pi.add_apply]

abbrev Test (m n : ℕ) := Word n × (ZMod 2 × Word m)

def full (m n : ℕ) : Test m n → Board m n := extend (tensor m n)

theorem full_mixes (m n : ℕ) : Mixes (full m n) := extend_mixes (tensor_mixes m n)

end TruthMines.Results.HadamardCeiling
