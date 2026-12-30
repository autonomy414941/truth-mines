module

public import TruthMines.Core.Combinatorics.PentagonKernel
public import TruthMines.Results.StrictCircle.Boxes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count confusable preimages with the input distance weight.
If an output fiber varies in a position, each neighbor must be
close to both input letters there. This saves enough to pay for
the size of the fiber after taking a fourth power. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel TruthMines.Results.FractionalSpectrum
namespace TruthMines.Results.StrictCircle

variable {n : ℕ} {I : Type}

private def allowed (s : Finset Site) := univ.filter fun b => ∀ a ∈ s, Close a b

private def price (s : Finset Site) (a b : Site) :=
  if b ∈ allowed s then (if a=b then (1:ℝ) else beta) else 0

private theorem price_nonneg (s : Finset Site) (a b : Site) : 0 ≤ price s a b :=
  ite_nonneg (ite_nonneg zero_le_one beta_pos.le) le_rfl

private theorem price_sum (s : Finset Site) (a : Site) :
    ∑ b, price s a b ≤ 1 - beta + #(allowed s) * beta := by
  have p (b : Site) : price s a b ≤ (if a = b then 1-beta else 0) +
      (if b ∈ allowed s then beta else 0) := by
    unfold price
    split_ifs <;> linarith [beta_ub,beta_pos]
  have h := sum_le_sum (s := univ) (fun b _ => p b)
  rw [sum_add_distrib, sum_ite_eq_of_mem _ a _ (mem_univ _), ← sum_filter] at h
  simpa only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] using h

private theorem common_two :
    ∀ a b : Site, a ≠ b → #(univ.filter fun c => Close a c ∧ Close b c) ≤ 2 := by decide

private theorem price_local {s : Finset Site} {a : Site} (ha : a ∈ s) (h : #s ≤ 2) :
    (#s : ℝ) * (∑ b, price s a b)^4 ≤ rowWeight beta ^ 4 := by
  have p := price_sum s a
  have nn := sum_nonneg (s := univ) (fun b _ => price_nonneg s a b)
  rcases le_or_gt #s 1 with q|q
  · have u : allowed s ⊆ univ.filter (Close a) := fun b hb =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2 a ha⟩
    have e : (#(allowed s) : ℝ) ≤ 3 := by exact_mod_cast (card_le_card u).trans_eq (close_card a)
    refine (mul_le_of_le_one_left (by positivity) (show (#s : ℝ) ≤ 1 by exact_mod_cast q)).trans ?_
    apply pow_le_pow_left₀ nn
    unfold rowWeight
    linarith [mul_le_mul_of_nonneg_right e beta_pos.le]
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp q
  have u : allowed s ⊆ univ.filter (fun b => Close x b ∧ Close y b) := fun b hb =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2 x hx,(mem_filter.mp hb).2 y hy⟩
  have e : (#(allowed s) : ℝ) ≤ 2 := by exact_mod_cast (card_le_card u).trans (common_two x y ne)
  have f : (∑ b, price s a b) ≤ 13/8 := by
    linarith [mul_le_mul_of_nonneg_right e beta_pos.le,beta_ub]
  have g : (11:ℝ)/5 ≤ rowWeight beta := by unfold rowWeight; linarith [beta_lb]
  exact (mul_le_mul (show (#s : ℝ) ≤ 2 by exact_mod_cast h) (pow_le_pow_left₀ nn f 4)
    (by positivity) (by norm_num)).trans ((show (2:ℝ)*(13/8)^4 ≤ (11/5)^4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) g 4))

namespace Block

variable [Fintype I] (B : Block I n)

def fiber (x : I) := univ.filter fun y => B.dst y = B.dst x
def window (x : I) (i : Fin n) := (B.fiber x).image fun y => B.src y i
private def fee (x : I) (i : Fin n) := price (B.window x i) (B.src x i)

theorem own (x : I) : x ∈ B.fiber x := by simp [fiber]

theorem same (x : I) (y) (hy : y ∈ B.fiber x) (z) (hz : z ∈ B.fiber x) :
    linked (B.dst y) (B.dst z) := by
  rw [(mem_filter.mp hy).2,(mem_filter.mp hz).2]
  exact fun _ => .inl rfl

theorem fiber_bound (x : I) : #(B.fiber x) ≤ ∏ i, #(B.window x i) :=
  size_product (B.inject_neighbors x (s := B.fiber x)
    fun _ hy => (B.ordinary (B.same x x (B.own x) _ hy)).1)

private theorem charge_row {x y : I} (h : linked (B.dst x) (B.dst y)) :
    tilt beta (B.src x) (B.src y) = ∏ i, B.fee x i (B.src y i) := by
  apply prod_congr rfl
  intro i _
  have e : B.src y i ∈ allowed (B.window x i) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    exact (B.ordinary (x := u) (y := y) (by rwa [(mem_filter.mp hu).2])).2 i
  exact (ite_eq_left e).symm

private theorem Z_row (x : I) :
    ∑ y, B.Z x y ≤ ∏ i, ∑ b, B.fee x i b := by
  let s := univ.filter fun y => linked (B.dst x) (B.dst y)
  have h := B.inject_neighbors x (s := s) fun _ hy => (B.ordinary (mem_filter.mp hy).2).1
  simp only [Z,Matrix.of_apply,← sum_filter]
  rw [Fintype.prod_sum (κ := fun _ => Site)]
  refine sum_le_sum_of_injOn B.src h (subset_univ _)
    (fun y hy => (B.charge_row (mem_filter.mp hy).2).le) ?_
  exact fun _ _ _ => prod_nonneg fun _ _ => price_nonneg _ _ _

theorem Z_row_fourth (x : I) :
    (#(B.fiber x) : ℝ) * (∑ y, B.Z x y)^4 ≤ (rowWeight beta ^ n)^4 := by
  have h : (#(B.fiber x) : ℝ) ≤ ∏ i, (#(B.window x i) : ℝ) := by exact_mod_cast B.fiber_bound x
  have p := sum_nonneg (s := univ) (fun y _ => B.Z_nn x y)
  refine (mul_le_mul h (pow_le_pow_left₀ p (B.Z_row x) 4)
    (by positivity) (by positivity)).trans ?_
  rw [← prod_pow,← prod_mul_distrib,pow_right_comm (rowWeight beta),
    show (rowWeight beta ^ 4)^n = ∏ _i : Fin n, rowWeight beta ^ 4 by simp]
  exact prod_le_prod₀ (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (sum_nonneg fun _ _ => price_nonneg _ _ _) _))
    (fun i _ => price_local (mem_image_of_mem _ (B.own x)) (B.projection_size (B.same x) i))

end Block

namespace Block

variable [Fintype I] (B : Block I n)

private theorem fiber_sum (d : Vec n) (hd : d ∈ B.outputs) :
    ∑ x ∈ univ.filter (fun y => B.dst y = d), (∑ y, B.Z x y)^4 ≤ (rowWeight beta ^ n)^4 := by
  obtain ⟨x,rfl⟩ := (B.mem_outputs d).mp hd
  have p : (0:ℝ) < #(B.fiber x) := Nat.cast_pos.mpr (card_pos.mpr (show (B.fiber x).Nonempty from
    ⟨x,B.own x⟩))
  have e (y : I) (hy : y ∈ B.fiber x) :
      (∑ z, B.Z y z)^4 ≤ (rowWeight beta ^ n)^4 / #(B.fiber x) := by
    have q : B.fiber y = B.fiber x := by unfold fiber; rw [(mem_filter.mp hy).2]
    rw [le_div_iff₀ p,mul_comm,← q]
    exact B.Z_row_fourth y
  refine (sum_le_sum e).trans (le_of_eq ?_)
  rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ p.ne']

theorem Z_upper :
    total B.Z ^ 4 ≤ (Fintype.card I : ℝ)^3 * (#B.outputs * (rowWeight beta ^ n)^4) := by
  let f (x : I) := ∑ y, B.Z x y
  have e : (∑ x, f x ^ 4) ≤ #B.outputs * (rowWeight beta ^ n)^4 := by
    have hd : ∀ i ∈ (univ : Finset I), B.dst i ∈ B.outputs := fun i hi => mem_image_of_mem _ hi
    rw [← sum_fiberwise_of_maps_to hd]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul B.outputs _ _ B.fiber_sum
  have p (g : I → ℝ) : (∑ x, g x)^2 ≤ (Fintype.card I : ℝ) * ∑ x, g x ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => 1) g
  have q := p (fun x => f x ^ 2)
  simp_rw [← pow_mul,show 2*2=4 by decide] at q
  have h := q.trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))
  have a := pow_le_pow_left₀ (sq_nonneg _) (p f) 2
  rw [mul_pow,← pow_mul,show 2*2=4 by decide] at a
  refine a.trans ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (le_of_eq ?_))
  ring

end Block

end TruthMines.Results.StrictCircle
