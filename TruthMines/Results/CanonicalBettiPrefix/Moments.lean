module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace TruthMines.Results.CanonicalBettiPrefix

def copies (a : ℕ) (v : List ℕ) : List ℕ :=
  (List.replicate a v).flatten

def shift (d : ℕ) (v : List ℕ) : List ℕ := v.map (· + d)

/-- Signed coefficient lists for X(X-1)^2 times the successive
reciprocal quadratic factors. The entries are exponents, not coefficients. -/
def exponents : ℕ → List ℕ × List ℕ
  | 0 => ([1,3], [2,2])
  | n+1 =>
    let (p,q) := exponents n
    let a := 2^(n+1)
    (copies a (p ++ shift 2 p) ++ copies (a*a+1) (shift 1 q),
      copies a (q ++ shift 2 q) ++ copies (a*a+1) (shift 1 p))

private theorem copies_length (a : ℕ) (v : List ℕ) :
    (copies a v).length = a*v.length := by
  induction a with
  | zero => simp [copies]
  | succ a ih =>
    rw [show copies (a+1) v = v++copies a v from by simp [copies,List.replicate_succ]]
    simp [ih,Nat.add_mul,Nat.add_comm]

private theorem copies_sum (a : ℕ) (v : List ℕ) :
    (copies a v).sum = a*v.sum := by
  induction a with
  | zero => simp [copies]
  | succ a ih =>
    rw [show copies (a+1) v = v++copies a v from by simp [copies,List.replicate_succ]]
    simp [ih,Nat.add_mul,Nat.add_comm]

private theorem shift_sum (d : ℕ) (v : List ℕ) :
    (shift d v).sum = v.sum + d*v.length := by
  induction v with
  | nil => simp [shift]
  | cons i v ih =>
    change (i+d)+(shift d v).sum = i+v.sum+d*(v.length+1)
    rw [ih,Nat.mul_add,Nat.mul_one]
    omega

private theorem pos_copies {a : ℕ} {v : List ℕ} (h : ∀ i ∈ v, 0 < i) :
    ∀ i ∈ copies a v, 0 < i := by
  intro i hi
  simp [copies] at hi
  exact h i hi.2

private theorem pos_shift {d : ℕ} {v : List ℕ} (h : ∀ i ∈ v, 0 < i) :
    ∀ i ∈ shift d v, 0 < i := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact Nat.lt_of_lt_of_le (h j hj) (Nat.le_add_right _ _)

/-- Equal cardinality and equal exponent sum ensure equal, nontrivial
constant Betti coefficients after assigning factor dimensions 2^i. -/
theorem exponents_invariants (n : ℕ) :
    (exponents n).1.length = (exponents n).2.length ∧
    (exponents n).1.sum = (exponents n).2.sum ∧
    0 < (exponents n).1.length ∧
    (∀ i ∈ (exponents n).1, 0 < i) ∧
    (∀ i ∈ (exponents n).2, 0 < i) := by
  induction n with
  | zero => simp [exponents]
  | succ n ih =>
    obtain ⟨lc,sc,lp,hp,hq⟩ := ih
    let p := (exponents n).1
    let q := (exponents n).2
    let a : ℕ := 2^(n+1)
    change p.length = q.length at lc
    change p.sum = q.sum at sc
    change 0 < p.length at lp
    change ∀ i ∈ p, 0 < i at hp
    change ∀ i ∈ q, 0 < i at hq
    change (copies a (p ++ shift 2 p) ++ copies (a*a+1) (shift 1 q)).length =
      (copies a (q ++ shift 2 q) ++ copies (a*a+1) (shift 1 p)).length ∧
      (copies a (p ++ shift 2 p) ++ copies (a*a+1) (shift 1 q)).sum =
      (copies a (q ++ shift 2 q) ++ copies (a*a+1) (shift 1 p)).sum ∧
      0 < (copies a (p ++ shift 2 p) ++ copies (a*a+1) (shift 1 q)).length ∧
      (∀ i ∈ copies a (p ++ shift 2 p) ++ copies (a*a+1) (shift 1 q), 0 < i) ∧
      (∀ i ∈ copies a (q ++ shift 2 q) ++ copies (a*a+1) (shift 1 p), 0 < i)
    have ha : 0 < a := by dsimp [a]; positivity
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [List.length_append, copies_length, shift, lc]
    · simp only [List.sum_append, copies_sum, shift_sum]; simp [lc,sc]
    · simp only [List.length_append,copies_length,shift,List.length_map]
      positivity
    · intro i hi
      rcases List.mem_append.mp hi with hi|hi
      · exact pos_copies (fun j hj => (List.mem_append.mp hj).elim (hp j) (pos_shift hp j)) i hi
      · exact pos_copies (pos_shift hq) i hi
    · intro i hi
      rcases List.mem_append.mp hi with hi|hi
      · exact pos_copies (fun j hj => (List.mem_append.mp hj).elim (hq j) (pos_shift hq j)) i hi
      · exact pos_copies (pos_shift hp) i hi

/-- Evaluation of the unsigned polynomial associated with a list. -/
def moments (v : List ℕ) (x : ℚ) : ℚ := (v.map (fun i => x^i)).sum

private theorem moments_append (v w : List ℕ) (x : ℚ) :
    moments (v++w) x = moments v x + moments w x := by simp [moments]

private theorem moments_shift (d : ℕ) (v : List ℕ) (x : ℚ) :
    moments (shift d v) x = x^d * moments v x := by
  induction v with
  | nil => simp [shift,moments]
  | cons i v ih =>
    simp only [shift,List.map_cons,moments,List.sum_cons] at ih ⊢
    simp only [List.map_map,Function.comp_apply] at ih ⊢
    rw [pow_add, ih]
    ring

private theorem moments_copies (a : ℕ) (v : List ℕ) (x : ℚ) :
    moments (copies a v) x = (a:ℚ)*moments v x := by
  induction a with
  | zero => simp [copies,moments]
  | succ a ih =>
    rw [show copies (a+1) v = v++copies a v from by simp [copies,List.replicate_succ],
      moments_append,ih,Nat.cast_succ]
    ring

/-- Difference of the two signed-coefficient polynomials. -/
def delta (n : ℕ) (x : ℚ) : ℚ :=
  moments (exponents n).1 x - moments (exponents n).2 x

theorem delta_zero (x : ℚ) : delta 0 x = x*(x-1)^2 := by
  simp [delta,exponents,moments]; ring

theorem delta_succ (n : ℕ) (x : ℚ) :
    delta (n+1) x = (x-2^(n+1))*(2^(n+1)*x-1)*delta n x := by
  simp only [delta,exponents,moments_append,moments_copies,moments_shift,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem delta_vanish (n m : ℕ) (hm : 0 < m) (h : m ≤ n) :
    delta n (2^m) = 0 ∧ delta n ((2:ℚ)^m)⁻¹ = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : m ≤ n
    · obtain ⟨a,b⟩ := ih hn
      simp [delta_succ,a,b]
    · have he : m=n+1 := by omega
      subst m
      constructor
      · simp [delta_succ]
      · rw [delta_succ]
        have hx : (2:ℚ)^(n+1) ≠ 0 := by positivity
        rw [mul_inv_cancel₀ hx,sub_self,mul_zero,zero_mul]

theorem delta_positive (n : ℕ) (x : ℚ) (hx : (2:ℚ)^n < x) : 0 < delta n x := by
  induction n with
  | zero =>
    rw [delta_zero]
    have hx' : 1 < x := by simpa using hx
    positivity
  | succ n ih =>
    rw [delta_succ]
    have hpow : (2:ℚ)^n < (2:ℚ)^(n+1) := by
      rw [pow_succ]
      have h : 0 < (2:ℚ)^n := by positivity
      linarith
    have hd := ih (hpow.trans hx)
    have ha : 1 ≤ (2:ℚ)^(n+1) := one_le_pow₀ (by norm_num)
    have hx1 : 1 < x := ha.trans_lt hx
    have hb : 1 < (2:ℚ)^(n+1)*x := hx1.trans_le (by
      simpa using mul_le_mul_of_nonneg_right ha (le_trans zero_le_one hx1.le))
    positivity

/-- Reciprocal identity; no appeal to an analytic logarithm is needed. -/
theorem delta_reciprocal (n : ℕ) (x : ℚ) (hx : x ≠ 0) :
    x^(2*n+4) * delta n x⁻¹ = delta n x := by
  induction n with
  | zero =>
    simp only [delta_zero,Nat.mul_zero,zero_add]
    field_simp; ring
  | succ n ih =>
    rw [delta_succ,delta_succ,show 2*(n+1)+4=2+(2*n+4) by omega,pow_add]
    have he : x^2*((x⁻¹-(2:ℚ)^(n+1))*((2:ℚ)^(n+1)*x⁻¹-1)) =
        (x-(2:ℚ)^(n+1))*((2:ℚ)^(n+1)*x-1) := by field_simp; ring
    calc
      _ = (x^2*((x⁻¹-(2:ℚ)^(n+1))*((2:ℚ)^(n+1)*x⁻¹-1))) *
          (x^(2*n+4)*delta n x⁻¹) := by ring
      _ = _ := by rw [he,ih]

theorem delta_separates (n : ℕ) :
    delta n (2^(n+1)) ≠ delta n ((2:ℚ)^(n+1))⁻¹ := by
  let x : ℚ := 2^(n+1)
  have hx : (2:ℚ)^n < x := by
    dsimp [x]; rw [pow_succ]
    have h : 0 < (2:ℚ)^n := by positivity
    linarith
  have hpos := delta_positive n x hx
  have hx1 : 1 < x := by
    have : 1 ≤ (2:ℚ)^n := one_le_pow₀ (by norm_num)
    exact this.trans_lt hx
  have hpow : 1 < x^(2*n+4) := one_lt_pow₀ hx1 (by omega)
  have hrec := delta_reciprocal n x (by positivity)
  intro h
  change delta n x = delta n x⁻¹ at h
  rw [← h] at hrec
  nlinarith

end TruthMines.Results.CanonicalBettiPrefix
