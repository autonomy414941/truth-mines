module

public import TruthMines.Results.ExponentialSubspace.Statement
public import TruthMines.Results.ExponentialSubspace.Jets
public import Mathlib.Analysis.Normed.Group.Rat
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Positivity

/-! # Lattices and bounds for iterated differential operators -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Module Finset
open scoped Nat

lemma integers_iff {a : ℚ} : a ∈ integers ↔ ∃ z : ℤ, (z : ℚ) = a := RingHom.mem_range

lemma clear_den {ι : Type} [Fintype ι] (a : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, (d : ℚ) * a i ∈ integers := by
  refine ⟨∏ i, (a i).den, prod_pos (fun i _ => (a i).den_pos), fun i => ?_⟩
  obtain ⟨m, hm⟩ := dvd_prod_of_mem (fun j => (a j).den) (mem_univ i)
  rw [hm, Nat.cast_mul, mul_comm, ← mul_assoc, mul_comm (a i), Rat.den_mul_eq_num]
  exact integers.mul_mem (intCast_mem integers _) (natCast_mem integers _)

lemma integer_small {a : ℚ} (ha : a ∈ integers) (h : ‖a‖ < 1) : a = 0 := by
  obtain ⟨z, rfl⟩ := integers_iff.mp ha
  rw [Int.norm_cast_rat, Int.norm_eq_abs] at h
  have hz : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h)
  simp [hz]

variable {V I J : Type} [AddCommGroup V] [Module ℚ V] [Fintype I]

def Lattice (e : Basis I ℚ V) (x : V) : Prop := ∀ i, e.coord i x ∈ integers

def Box (e : Basis I ℚ V) (L : ℝ) (x : V) : Prop := ∀ i, ‖e.coord i x‖ ≤ L

lemma expand (e : Basis I ℚ V) (g : Dual ℚ V) (x : V) :
    g x = ∑ i, e.coord i x * g (e i) := by
  simpa only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply] using
    (congrArg g (e.sum_repr x)).symm

lemma Lattice.map {e : Basis I ℚ V} {x : V} (hx : Lattice e x)
    {g : Dual ℚ V} (hg : ∀ i, g (e i) ∈ integers) : g x ∈ integers := by
  rw [expand e]
  exact integers.sum_mem fun i _ => integers.mul_mem (hx i) (hg i)

lemma Box.map {e : Basis I ℚ V} {x : V} {L M : ℝ} (hx : Box e L x)
    {g : Dual ℚ V} (hg : ∀ i, ‖g (e i)‖ ≤ M) :
    ‖g x‖ ≤ (Fintype.card I : ℝ) * M * L := by
  rw [expand e, mul_assoc, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply norm_sum_le_of_le
  intro i _
  rw [norm_mul, mul_comm]
  exact mul_le_mul (hg i) (hx i) (norm_nonneg _) ((norm_nonneg _).trans (hg i))

/-- Uniform arithmetic data for a finite set of rows and an endomorphism. -/
structure Control (e : Basis I ℚ V) (A : End ℚ V) (f : J → Dual ℚ V) (d : ℕ) (H : ℝ) : Prop where
  pos : 0 < d
  one : 1 ≤ H
  grow : ∀ {L x}, Box e L x → Box e ((H-1)*L) (A x)
  row : ∀ {L x}, 0 ≤ L → Box e L x → ∀ j, ‖f j x‖ ≤ H*L
  act : ∀ {x}, Lattice e x → Lattice e ((d : ℚ) • A x)
  integral : ∀ {x}, Lattice e x → ∀ j, (d : ℚ) * f j x ∈ integers

variable {e : Basis I ℚ V} {A : End ℚ V} {f : J → Dual ℚ V} {d : ℕ} {H L : ℝ}

lemma control [Fintype J] (e : Basis I ℚ V) (A : End ℚ V) (f : J → Dual ℚ V) :
    ∃ d H, Control e A f d H := by
  let g : I ⊕ J → Dual ℚ V := Sum.elim (fun i => (e.coord i).comp A) f
  obtain ⟨d, hd, he⟩ := clear_den (fun p : (I ⊕ J) × I => g p.1 (e p.2))
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : (I ⊕ J) × I => ‖g p.1 (e p.2)‖
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hn {x L} (hx : Box e L x) (j : I ⊕ J) :
      ‖g j x‖ ≤ (Fintype.card I : ℝ) * B * L :=
    hx.map fun i => (hM (j, i)).trans (le_max_left _ _)
  have hc {x} (hx : Lattice e x) (j : I ⊕ J) : (d : ℚ) * g j x ∈ integers :=
    hx.map (g := (d : ℚ) • g j) fun i => he (j, i)
  refine ⟨d, (Fintype.card I : ℝ) * B + 1, hd, le_add_of_nonneg_left (by positivity), ?_, ?_, ?_, ?_⟩
  · intro L x hx i
    rw [add_sub_cancel_right]
    exact hn hx (.inl i)
  · intro L x hL hx j
    exact (hn hx (.inr j)).trans (mul_le_mul_of_nonneg_right (by linarith) hL)
  · intro x hx i
    rw [map_smul, smul_eq_mul]
    exact hc hx (.inl i)
  · exact fun hx j => hc hx (.inr j)

variable {p : ℕ → V}
omit [Fintype I]

lemma Control.pow_box (hc : Control e A f d H) (hp : ∀ n, Box e L (p n))
    (k n : ℕ) : Box e (H^k * L) ((D A ^ k) p n) := by
  induction k generalizing n with
  | zero => simpa using hp n
  | succ k ih =>
    rw [pow_succ' (D A), End.mul_apply, D_apply]
    intro i
    rw [map_add]
    refine (norm_add_le _ _).trans ((add_le_add (ih _ i) (hc.grow (ih n) i)).trans ?_)
    exact le_of_eq (by ring)

lemma Control.jet (hc : Control e A f d H) (hL : 0 ≤ L) (hp : ∀ n, Box e L (p n))
    (j : J) (k : ℕ) : ‖f j ((D A ^ k) p 0)‖ ≤ H^(k+1) * L := by
  have hH := zero_le_one.trans hc.one
  rw [pow_succ', mul_assoc]
  exact hc.row (by positivity) (hc.pow_box hp k 0) j

lemma Lattice.smul {x : V} (hx : Lattice e x) {a : ℚ} (ha : a ∈ integers) :
    Lattice e (a • x) := fun i => by
  rw [map_smul, smul_eq_mul]
  exact integers.mul_mem ha (hx i)

lemma Lattice.add {x y : V} (hx : Lattice e x) (hy : Lattice e y) :
    Lattice e (x + y) := fun i => by
  rw [map_add]
  exact integers.add_mem (hx i) (hy i)

lemma Control.pow_lattice (hc : Control e A f d H) (hp : ∀ n, Lattice e (p n))
    (k n : ℕ) : Lattice e ((d : ℚ)^k • (D A ^ k) p n) := by
  induction k generalizing n with
  | zero => simpa using hp n
  | succ k ih =>
    have hu := ((ih (n+1)).smul (natCast_mem integers d)).add (hc.act (ih n))
    rw [map_smul, smul_smul, smul_smul, ← smul_add, ← pow_succ'] at hu
    rw [pow_succ' (D A), End.mul_apply, D_apply]
    exact hu

lemma Control.jet_integral (hc : Control e A f d H) (hp : ∀ n, Lattice e (p n))
    (j : J) (k : ℕ) : (d : ℚ)^(k+1) * f j ((D A ^ k) p 0) ∈ integers := by
  have hh := hc.integral (hc.pow_lattice hp k 0) j
  rwa [map_smul, smul_eq_mul, ← mul_assoc, ← pow_succ'] at hh

/-- At one, a common denominator for all derivatives through order k. -/
lemma Control.value_lattice (hc : Control e A f d H) (hp : ∀ n, Lattice e (p n))
    (N k : ℕ) : Lattice e (((N ! : ℚ) * (d : ℚ)^k) • value N 1 ((D A ^ k) p)) := by
  rw [value_apply, smul_sum]
  intro i
  rw [map_sum]
  apply integers.sum_mem
  intro m hm
  have he : (N ! : ℚ) / m ! ∈ integers := by
    rw [← Nat.cast_div (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (mem_range.mp hm)))
      (by exact_mod_cast Nat.factorial_ne_zero m)]
    exact natCast_mem integers _
  have hu := (hc.pow_lattice hp k m).smul he i
  rw [smul_smul] at hu
  rw [smul_smul, one_pow, show (N ! : ℚ) * (d : ℚ)^k * (1 / (m ! : ℚ)) =
    (N ! : ℚ) / m ! * d^k by ring]
  exact hu

end TruthMines.ExponentialSubspace
