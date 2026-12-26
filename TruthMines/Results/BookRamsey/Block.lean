module

public import TruthMines.Results.BookRamsey.Projection
public import Mathlib.Tactic.LinearCombination

/-!
# The exceptional block cannot be nonempty

We first bound the number of independent columns of D by a trace. The
column sums then force a basis of disjoint indicator vectors.
-/

@[expose] public section

namespace TruthMines.Results.BookRamsey
open Matrix Finset

structure DefectBlock (B : Type*) [Fintype B] where
  q : ℤ
  qp : 0 < q
  M : B → B → ℤ
  D : B → B → ℤ
  ms : ∀ i j, M i j = M j i
  md : ∀ i, M i i = 2
  sign : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1
  mr : ∀ i, ∑ j, M i j = 1-q
  ds : ∀ i j, D i j = D j i
  dn : ∀ i j, 0 ≤ D i j
  dz : ∀ i, D i i = 0
  dr : ∀ i, ∑ j, D i j = q
  square : ∀ i j, ∑ k, M i k * (∑ l, M k l * D j l) =
    (Fintype.card B * q + (q+1)^2) * D j i - 4*(∑ l, D i l * D j l) - q^2

namespace DefectBlock
variable {B R : Type*} [Fintype B] [Fintype R] (b : DefectBlock B)

def E : Matrix B B ℚ := Matrix.of fun i j => b.D i j
def X (a : R → B) : Matrix B R ℚ := Matrix.of fun i j => b.D i (a j)
abbrev L := Fintype.card B * b.q + (b.q+1)^2

theorem dc (j : B) : ∑ i, b.D i j = b.q := by simpa only [b.ds j] using b.dr j

set_option maxHeartbeats 600000 in
private theorem bound [DecidableEq R] (a : R → B) (ind : LinearIndependent ℚ (b.X a).col)
    (sp : Submodule.span ℚ (Set.range (b.X a).col) = Submodule.span ℚ (Set.range b.E.col)) :
    b.L * Fintype.card R - b.q * Fintype.card B ≤
      (Fintype.card B : ℤ)*(Fintype.card B + 3) ∧
    ((∀ i j, (∑ k, b.D k (a i) * b.D k (a j)) =
        if i = j then b.q else 0) →
      ∑ j, ∑ i, (∑ k, b.M i k * b.D k (a j))^2 =
        b.q * (b.L * Fintype.card R - b.q * Fintype.card B)) := by
  classical
  let M : Matrix B B ℚ := Matrix.of fun i j => b.M i j
  let J : Matrix B B ℚ := Matrix.of fun _ _ => 1
  have ms : Mᵀ = M := by ext i j; simp [M, b.ms i j]
  have td : b.E.trace = 0 := by simp [E, Matrix.trace, b.dz]
  have dj : b.E * J = (b.q : ℚ) • J := by
    ext i j
    simp [Matrix.mul_apply, E, J, ← Int.cast_sum, b.dr]
  have tj : J.trace = Fintype.card B := by simp [J, Matrix.trace]
  have tm : (M*M).trace = (Fintype.card B : ℚ)*(Fintype.card B + 3) := by
    have e (i j : B) : M i j * M j i = 1 + if j = i then 3 else 0 := by
      by_cases h : j = i
      · subst j; norm_num [M, b.md]
      rcases b.sign i j (Ne.symm h) with t|t <;> norm_num [M, h, ← b.ms i j, t]
    simp [Matrix.trace, Matrix.mul_apply, e, sum_add_distrib]
    ring
  have eq : (M*M + (4 : ℚ) • b.E + (b.q : ℚ) • J) * b.X a =
      (b.L : ℚ) • b.X a := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, M, X, E, J, of_apply,
      smul_eq_mul, one_mul, ← Int.cast_mul, ← Int.cast_sum]
    have h := b.square i (a j)
    simp_rw [← b.ds (a j)] -- orient the selected column as a row
    rw [h, b.dr]
    unfold L
    push_cast; ring
  have h := projection_bound M b.E J (b.X a) b.q b.L
    (by exact_mod_cast b.qp.ne') ms td dj ind sp eq
  rw [tj, tm] at h
  refine ⟨by exact_mod_cast h.1, fun hxx => ?_⟩
  have xx : (b.X a)ᵀ * (b.X a) = (b.q : ℚ) • (1 : Matrix R R ℚ) := by
    ext i j
    simp only [X, Matrix.mul_apply, transpose_apply, of_apply, ← Int.cast_mul,
      ← Int.cast_sum, hxx, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split <;> simp
  have t := h.2 xx
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, M, X, of_apply,
    ← Int.cast_mul, ← Int.cast_sum, ← sq] at t
  exact_mod_cast t

private theorem covers (a : R → B)
    (sp : Submodule.span ℚ (Set.range (b.X a).col) = Submodule.span ℚ (Set.range b.E.col))
    (i : B) : 1 ≤ ∑ j, b.D i (a j) := by
  have nn (j : R) := b.dn i (a j)
  by_contra! h
  have z : ∑ j, b.D i (a j) = 0 := by
    have := sum_nonneg (s := univ) (fun j _ => nn j)
    omega
  have hz (j : R) := (sum_eq_zero_iff_of_nonneg fun j _ => nn j).mp z j (mem_univ j)
  obtain ⟨C,hc⟩ := factor_columns _ _ sp
  have ee (k : B) : b.E i k = 0 := by rw [hc]; simp [Matrix.mul_apply, X, hz]
  have ez (k : B) : b.D i k = 0 := by simpa [E] using ee k
  have := b.dr i
  simp_rw [ez, sum_const_zero] at this
  exact b.qp.ne this

private theorem partition [DecidableEq R] (a : R → B)
    (ind : LinearIndependent ℚ (b.X a).col)
    (sp : Submodule.span ℚ (Set.range (b.X a).col) = Submodule.span ℚ (Set.range b.E.col)) :
    (Fintype.card B : ℤ) = b.q * Fintype.card R ∧
    (∀ i, ∑ j, b.D i (a j) = 1) ∧
    ∑ j, ∑ i, (∑ k, b.M i k * b.D k (a j))^2 =
        b.q * (b.L * Fintype.card R - b.q * Fintype.card B) := by
  have h := b.bound a ind sp
  have e : ∑ i, (∑ j, b.D i (a j) - 1) = b.q * Fintype.card R - Fintype.card B := by
    rw [sum_sub_distrib, sum_comm]
    simp [b.dc, mul_comm]
  have nn (i : B) := sub_nonneg.mpr (b.covers a sp i)
  have he : (Fintype.card B : ℤ) = b.q * Fintype.card R := by
    have le := sum_nonneg (s := univ) fun i _ => nn i
    rw [e] at le
    by_contra ne
    have diff : 1 ≤ b.q * Fintype.card R - Fintype.card B := by omega
    have u := h.1
    unfold L at u
    have hp := b.qp
    have v := mul_le_mul_of_nonneg_left diff (Int.natCast_nonneg (Fintype.card B))
    have w := mul_le_mul_of_nonneg_left diff hp.le
    nlinarith [Int.natCast_nonneg (Fintype.card R)]
  rw [← he, sub_self] at e
  have one (i : B) := sub_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun i _ => nn i).mp e i (mem_univ i))
  refine ⟨he, one, h.2 ?_⟩
  intro i j
  have prod (k : B) : b.D k (a i) * b.D k (a j) =
      if i = j then b.D k (a i) else 0 := by
    have hi := b.dn k (a i)
    by_cases hz : b.D k (a i) = 0
    · simp [hz]
    have le := single_le_sum (f := fun r => b.D k (a r))
      (fun r _ => b.dn k (a r)) (mem_univ i)
    rw [one] at le
    have p : b.D k (a i) = 1 := by omega
    by_cases hij : i = j
    · subst j; simp [p]
    have q := sum_erase_eq_sub (f := fun r => b.D k (a r)) (mem_univ i)
    rw [one, p, sub_self] at q
    have z := (sum_eq_zero_iff_of_nonneg fun r _ => b.dn k (a r)).mp q j
      (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
    simp [z,hij]
  simp_rw [prod]
  split <;> simp_all only [ite_true, ite_false, b.dc, sum_const_zero]

/-- The selected principal submatrix has zero diagonal and row sums one. -/
private theorem even_columns (a : R → B) (one : ∀ i, ∑ j, b.D i (a j) = 1) :
    ∃ t : ℤ, (Fintype.card R : ℤ) = 2*t := by
  let e := Fintype.equivFin R
  let u := fun i j => if e i < e j then b.D (a i) (a j) else 0
  have pair (i j : R) : b.D (a i) (a j) = u i j + u j i := by
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · simp [u, h, h.not_gt]
    · have := e.injective h
      subst j
      simp [u,b.dz]
    · simp [u, h, h.not_gt, b.ds (a i) (a j)]
  refine ⟨∑ i, ∑ j, u i j, ?_⟩
  have s : ∑ i, ∑ j, b.D (a i) (a j) = (Fintype.card R : ℤ) := by simp [one]
  simp only [pair, sum_add_distrib] at s
  rw [sum_comm (f := fun i j => u j i), ← two_mul] at s
  exact s.symm

def z (a : R → B) (i : B) (j : R) := ∑ k, b.M i k * b.D k (a j)

omit [Fintype R] in
private theorem interval (a : R → B) (i : B) (j : R) :
    b.D i (a j) - b.q ≤ b.z a i j ∧ b.z a i j ≤ b.D i (a j) + b.q := by
  classical
  let c (k : B) := if k = i then b.D i (a j) else 0
  have step (k : B) : c k - b.D k (a j) ≤ b.M i k * b.D k (a j) ∧
      b.M i k * b.D k (a j) ≤ c k + b.D k (a j) := by
    have := b.dn k (a j)
    by_cases h : k = i
    · subst k; simp [c, b.md]; omega
    rcases b.sign i k (Ne.symm h) with t|t <;> simp [c, h, t] <;> omega
  have l := sum_le_sum (s := univ) fun k _ => (step k).1
  have r := sum_le_sum (s := univ) fun k _ => (step k).2
  simpa [sum_add_distrib, sum_sub_distrib, c, b.dc, z] using And.intro l r

private theorem saturated (a : R → B)
    (card : (Fintype.card B : ℤ) = b.q * Fintype.card R)
    (one : ∀ i, ∑ j, b.D i (a j) = 1)
    (energy : ∑ j, ∑ i, b.z a i j ^ 2 = b.q * (b.L * Fintype.card R - b.q * Fintype.card B))
    (i : B) (j : R) :
    b.z a i j - b.D i (a j) = b.q ∨ b.z a i j - b.D i (a j) = -b.q := by
  have val (k : B) (r : R) : (b.D k (a r) + b.q)^2 =
      (1+2*b.q)*b.D k (a r) + b.q^2 := by
    have hi := b.dn k (a r)
    have le := single_le_sum (f := fun t => b.D k (a t))
      (fun t _ => b.dn k (a t)) (mem_univ r)
    rw [one] at le
    have h : b.D k (a r) = 0 ∨ b.D k (a r) = 1 := by omega
    rcases h with e|e <;> rw [e] <;> ring
  let gap (r : R) (k : B) := (b.D k (a r) + b.q)^2 - b.z a k r ^ 2
  have tot : ∑ r, ∑ k, gap r k = 0 := by
    simp only [gap, sum_sub_distrib, energy, val, sum_add_distrib,
      ← mul_sum, b.dc, sum_const, card_univ, nsmul_eq_mul, L, card]
    ring
  have nn (r : R) (k : B) : 0 ≤ gap r k := by
    unfold gap
    rw [sq_sub_sq]
    have := b.interval a k r
    have := b.dn k (a r)
    exact mul_nonneg (by omega) (by omega)
  have ss := (sum_eq_zero_iff_of_nonneg fun r _ =>
    sum_nonneg fun k _ => nn r k).mp tot j (mem_univ j)
  have g := (sum_eq_zero_iff_of_nonneg fun k _ => nn j k).mp ss i (mem_univ i)
  unfold gap at g
  rw [sq_sub_sq, mul_eq_zero] at g
  have := b.interval a i j
  have := b.dn i (a j)
  omega

/-- Saturation forces an odd number of columns, contradicting symmetry. -/
theorem empty (b : DefectBlock B) : Fintype.card B = 0 := by
  classical
  by_contra h
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
  obtain ⟨R,a,inj,sp,ind⟩ := exists_linearIndependent' ℚ b.E.col
  let _ : Fintype R := Fintype.ofInjective a inj
  obtain ⟨card,one,energy⟩ := b.partition a ind sp
  obtain ⟨t,even⟩ := b.even_columns a one
  let p (j : R) : ℤ := if b.z a i j - b.D i (a j) = b.q then 1 else 0
  have pm (j : R) : b.z a i j - b.D i (a j) = b.q * (2*p j-1) := by
    rcases b.saturated a card one energy i j with u|u
    · simp [p, u]
    have hn : b.z a i j - b.D i (a j) ≠ b.q := by have := b.qp; omega
    unfold p; rw [ite_eq_right hn, u]; ring
  have total : ∑ j, b.z a i j = 1-b.q := by
    unfold z
    rw [sum_comm]
    simp [← mul_sum, one, b.mr]
  have odd : b.q * (2*(∑ j, p j) - Fintype.card R) = b.q * (-1) := by
    have e := sum_congr (s₁ := univ) rfl (fun j _ => pm j)
    simp only [sum_sub_distrib, total, one, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
      mul_one] at e
    linarith
  have := mul_left_cancel₀ b.qp.ne' odd
  omega

end DefectBlock
end TruthMines.Results.BookRamsey
