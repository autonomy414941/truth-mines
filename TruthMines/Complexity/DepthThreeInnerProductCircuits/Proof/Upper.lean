module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Complexity.DepthThreeInnerProductCircuits.Statement

/-!
# Explicit `Σ_3^3` Upper Bound for Inner Product

Proves `innerProduct_sigma3_three_upper`: for every `n ≥ 1`, `IP_n` is computed by an
explicit `Σ_3^3` circuit of top fan-in at most `(n + 1)^3 · 2^{⌊n / 2⌋}` in which every
`3`-CNF has at most `2n` clauses.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Complexity.DepthThreeInnerProductCircuits

section BinomialBound

private lemma add_one_mul_choose (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
  Nat.add_one_mul_choose_eq n k

private lemma choose_mul_sub_eq (n k : ℕ) :
    (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
  have h1 := Nat.choose_succ_right_eq (n + 1) k
  have h2 := Nat.add_one_mul_choose_eq n k
  have hpos : 0 < k + 1 := by omega
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (n + 1).choose k * (n + 1 - k) * (k + 1)
        = ((n + 1).choose k * (n + 1 - k)) * (k + 1) := by ring
    _ = ((n + 1).choose (k + 1) * (k + 1)) * (k + 1) := by rw [h1]
    _ = ((n + 1) * n.choose k) * (k + 1) := by rw [← h2]

private lemma choose_step_identity (a j : ℕ) (hj : j + 1 ≤ a) :
    (2 * a).choose (2 * j + 2) * a.choose j * (2 * j + 1) =
      (2 * a).choose (2 * j) * a.choose (j + 1) * (2 * a - 2 * j - 1) := by
  have h1 : (2 * a).choose (2 * j + 1) * (2 * j + 1) =
      (2 * a).choose (2 * j) * (2 * a - 2 * j) := by
    have := Nat.choose_succ_right_eq (2 * a) (2 * j)
    omega
  have h2 : (2 * a).choose (2 * j + 2) * (2 * j + 2) =
      (2 * a).choose (2 * j + 1) * (2 * a - 2 * j - 1) := by
    have := Nat.choose_succ_right_eq (2 * a) (2 * j + 1)
    omega
  have h3 : a.choose (j + 1) * (j + 1) = a.choose j * (a - j) := by
    have := Nat.choose_succ_right_eq a j
    omega
  have hsub : 2 * a - 2 * j = 2 * (a - j) := by omega
  have hmul :
      (2 * a).choose (2 * j + 2) * (2 * j + 2) * a.choose j * (2 * j + 1) =
        (2 * a).choose (2 * j) * a.choose (j + 1) * (2 * a - 2 * j - 1) * (2 * j + 2) := by
    calc
      (2 * a).choose (2 * j + 2) * (2 * j + 2) * a.choose j * (2 * j + 1)
          = (2 * a).choose (2 * j + 1) * (2 * a - 2 * j - 1) * a.choose j * (2 * j + 1) := by
              rw [h2]
      _ = ((2 * a).choose (2 * j + 1) * (2 * j + 1)) * a.choose j * (2 * a - 2 * j - 1) := by
              ring
      _ = (2 * a).choose (2 * j) * (2 * (a - j)) * a.choose j * (2 * a - 2 * j - 1) := by
              rw [h1, hsub]
      _ = (2 * a).choose (2 * j) * (2 * (a.choose j * (a - j))) * (2 * a - 2 * j - 1) := by
              ring
      _ = (2 * a).choose (2 * j) * (2 * (a.choose (j + 1) * (j + 1))) * (2 * a - 2 * j - 1) := by
              rw [← h3]
      _ = (2 * a).choose (2 * j) * a.choose (j + 1) * (2 * a - 2 * j - 1) * (2 * j + 2) := by
              ring
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * j + 2) (by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul)

private lemma choose_ratio_le_mid_left (a j : ℕ) :
    ∀ d : ℕ, j + d ≤ a / 2 →
      (2 * a).choose (2 * j) * a.choose (j + d) ≤
        (2 * a).choose (2 * (j + d)) * a.choose j := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hjd
    have hd : j + d ≤ a / 2 := by omega
    have hj1 : j + d + 1 ≤ a := by omega
    have step_le :
        (2 * a).choose (2 * (j + d)) * a.choose (j + d + 1) ≤
          (2 * a).choose (2 * (j + d) + 2) * a.choose (j + d) := by
      have hid := choose_step_identity a (j + d) hj1
      have hineq : 2 * (j + d) + 1 ≤ 2 * a - 2 * (j + d) - 1 := by omega
      have hmul :
          (2 * a).choose (2 * (j + d)) * a.choose (j + d + 1) * (2 * (j + d) + 1) ≤
            (2 * a).choose (2 * (j + d) + 2) * a.choose (j + d) * (2 * (j + d) + 1) := by
        calc
          (2 * a).choose (2 * (j + d)) * a.choose (j + d + 1) * (2 * (j + d) + 1)
              ≤ (2 * a).choose (2 * (j + d)) * a.choose (j + d + 1) *
                  (2 * a - 2 * (j + d) - 1) := Nat.mul_le_mul_left _ hineq
          _ = (2 * a).choose (2 * (j + d) + 2) * a.choose (j + d) * (2 * (j + d) + 1) :=
                hid.symm
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hpos : 0 < a.choose (j + d) := Nat.choose_pos (by omega)
    have hcomb :
        (2 * a).choose (2 * j) * a.choose (j + d + 1) * a.choose (j + d) ≤
          (2 * a).choose (2 * (j + d + 1)) * a.choose j * a.choose (j + d) := by
      calc
        (2 * a).choose (2 * j) * a.choose (j + d + 1) * a.choose (j + d)
            = ((2 * a).choose (2 * j) * a.choose (j + d)) * a.choose (j + d + 1) := by ring
        _ ≤ ((2 * a).choose (2 * (j + d)) * a.choose j) * a.choose (j + d + 1) :=
              Nat.mul_le_mul_right _ (ih hd)
        _ = ((2 * a).choose (2 * (j + d)) * a.choose (j + d + 1)) * a.choose j := by ring
        _ ≤ ((2 * a).choose (2 * (j + d) + 2) * a.choose (j + d)) * a.choose j :=
              Nat.mul_le_mul_right _ step_le
        _ = (2 * a).choose (2 * (j + d + 1)) * a.choose j * a.choose (j + d) := by
              have : 2 * (j + d) + 2 = 2 * (j + d + 1) := by omega
              rw [this]; ring
    exact Nat.le_of_mul_le_mul_right hcomb hpos

private lemma choose_ratio_le_mid_right (a : ℕ) :
    ∀ d : ℕ, a / 2 + d ≤ a →
      (2 * a).choose (2 * (a / 2 + d)) * a.choose (a / 2) ≤
        (2 * a).choose (2 * (a / 2)) * a.choose (a / 2 + d) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd1
    have hd : a / 2 + d ≤ a := by omega
    have step_le :
        (2 * a).choose (2 * (a / 2 + d) + 2) * a.choose (a / 2 + d) ≤
          (2 * a).choose (2 * (a / 2 + d)) * a.choose (a / 2 + d + 1) := by
      have hid := choose_step_identity a (a / 2 + d) hd1
      have hineq : 2 * a - 2 * (a / 2 + d) - 1 ≤ 2 * (a / 2 + d) + 1 := by omega
      have hmul :
          (2 * a).choose (2 * (a / 2 + d) + 2) * a.choose (a / 2 + d) * (2 * (a / 2 + d) + 1) ≤
            (2 * a).choose (2 * (a / 2 + d)) * a.choose (a / 2 + d + 1) *
              (2 * (a / 2 + d) + 1) := by
        rw [hid]
        exact Nat.mul_le_mul_left _ hineq
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hpos : 0 < a.choose (a / 2 + d) := Nat.choose_pos hd
    have hcomb :
        (2 * a).choose (2 * (a / 2 + d + 1)) * a.choose (a / 2) * a.choose (a / 2 + d) ≤
          (2 * a).choose (2 * (a / 2)) * a.choose (a / 2 + d + 1) * a.choose (a / 2 + d) := by
      calc
        (2 * a).choose (2 * (a / 2 + d + 1)) * a.choose (a / 2) * a.choose (a / 2 + d)
            = ((2 * a).choose (2 * (a / 2 + d) + 2) * a.choose (a / 2 + d)) * a.choose (a / 2) := by
                have : 2 * (a / 2 + d + 1) = 2 * (a / 2 + d) + 2 := by omega
                rw [this]; ring
        _ ≤ ((2 * a).choose (2 * (a / 2 + d)) * a.choose (a / 2 + d + 1)) * a.choose (a / 2) :=
              Nat.mul_le_mul_right _ step_le
        _ = ((2 * a).choose (2 * (a / 2 + d)) * a.choose (a / 2)) * a.choose (a / 2 + d + 1) := by
              ring
        _ ≤ ((2 * a).choose (2 * (a / 2)) * a.choose (a / 2 + d)) * a.choose (a / 2 + d + 1) :=
              Nat.mul_le_mul_right _ (ih hd)
        _ = (2 * a).choose (2 * (a / 2)) * a.choose (a / 2 + d + 1) * a.choose (a / 2 + d) := by
              ring
    exact Nat.le_of_mul_le_mul_right hcomb hpos

private lemma central_choose_even_bound :
    ∀ m : ℕ, (4 * m).choose (2 * m) ≤ 2 ^ (2 * m) * (2 * m).choose m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have s1 : (4 * m + 4).choose (2 * m + 2) * (2 * m + 2) =
        (4 * m + 4) * (4 * m + 3).choose (2 * m + 1) := by
      simpa [Nat.add_assoc] using (add_one_mul_choose (4 * m + 3) (2 * m + 1)).symm
    have u1 : (4 * m + 3).choose (2 * m + 1) * (2 * m + 2) =
        (4 * m + 3) * (4 * m + 2).choose (2 * m + 1) := by
      have := choose_mul_sub_eq (4 * m + 2) (2 * m + 1)
      have hsub : 4 * m + 3 - (2 * m + 1) = 2 * m + 2 := by omega
      simpa [hsub] using this
    have s2 : (4 * m + 2).choose (2 * m + 1) * (2 * m + 1) =
        (4 * m + 2) * (4 * m + 1).choose (2 * m) := by
      simpa [Nat.add_assoc] using (add_one_mul_choose (4 * m + 1) (2 * m)).symm
    have u2 : (4 * m + 1).choose (2 * m) * (2 * m + 1) =
        (4 * m + 1) * (4 * m).choose (2 * m) := by
      have := choose_mul_sub_eq (4 * m) (2 * m)
      have hsub : 4 * m + 1 - 2 * m = 2 * m + 1 := by omega
      simpa [hsub] using this
    have v1 : (2 * m + 2).choose (m + 1) * (m + 1) = (2 * m + 2) * (2 * m + 1).choose m := by
      simpa [Nat.add_assoc] using (add_one_mul_choose (2 * m + 1) m).symm
    have v2 : (2 * m + 1).choose m * (m + 1) = (2 * m + 1) * (2 * m).choose m := by
      have := choose_mul_sub_eq (2 * m) m
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      simpa [hsub] using this
    have h4 :
        (4 * m + 4).choose (2 * m + 2) * (2 * m + 2) * (2 * m + 2) * (2 * m + 1) * (2 * m + 1) =
          (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).choose (2 * m) := by
      calc
        (4 * m + 4).choose (2 * m + 2) * (2 * m + 2) * (2 * m + 2) * (2 * m + 1) * (2 * m + 1)
            = ((4 * m + 4).choose (2 * m + 2) * (2 * m + 2)) * (2 * m + 2) *
                (2 * m + 1) * (2 * m + 1) := by ring
        _ = (4 * m + 4) * ((4 * m + 3).choose (2 * m + 1) * (2 * m + 2)) *
                (2 * m + 1) * (2 * m + 1) := by rw [s1]; ring
        _ = (4 * m + 4) * (4 * m + 3) * ((4 * m + 2).choose (2 * m + 1) * (2 * m + 1)) *
                (2 * m + 1) := by rw [u1]; ring
        _ = (4 * m + 4) * (4 * m + 3) * (4 * m + 2) *
                ((4 * m + 1).choose (2 * m) * (2 * m + 1)) := by rw [s2]; ring
        _ = (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).choose (2 * m) := by
              rw [u2]; ring
    have h2 :
        (2 * m + 2).choose (m + 1) * (2 * m + 2) * (2 * m + 2) =
          4 * (2 * m + 2) * (2 * m + 1) * (2 * m).choose m := by
      calc
        (2 * m + 2).choose (m + 1) * (2 * m + 2) * (2 * m + 2)
            = 4 * ((2 * m + 2).choose (m + 1) * (m + 1) * (m + 1)) := by ring
        _ = 4 * ((2 * m + 2) * ((2 * m + 1).choose m * (m + 1))) := by rw [v1]; ring
        _ = 4 * (2 * m + 2) * (2 * m + 1) * (2 * m).choose m := by rw [v2]; ring
    have hpoly :
        (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) ≤
          16 * (2 * m + 2) * (2 * m + 1) * (2 * m + 1) * (2 * m + 1) := by
      have hid :
          16 * (2 * m + 2) * (2 * m + 1) * (2 * m + 1) * (2 * m + 1) =
            (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) +
              4 * (2 * m + 2) * (2 * m + 1) := by ring
      omega
    have hpow : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by
      rw [pow_add]; ring
    have hD : 0 < (2 * m + 2) * (2 * m + 2) * (2 * m + 1) * (2 * m + 1) := by positivity
    have hfinal :
        (4 * (m + 1)).choose (2 * (m + 1)) *
            ((2 * m + 2) * (2 * m + 2) * (2 * m + 1) * (2 * m + 1)) ≤
          2 ^ (2 * (m + 1)) * (2 * (m + 1)).choose (m + 1) *
            ((2 * m + 2) * (2 * m + 2) * (2 * m + 1) * (2 * m + 1)) := by
      have eqL : 4 * (m + 1) = 4 * m + 4 := by omega
      have eqM : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [eqL, eqM, hpow]
      calc
        (4 * m + 4).choose (2 * m + 2) *
            ((2 * m + 2) * (2 * m + 2) * (2 * m + 1) * (2 * m + 1))
            = (4 * m + 4).choose (2 * m + 2) * (2 * m + 2) * (2 * m + 2) *
                (2 * m + 1) * (2 * m + 1) := by ring
        _ = (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) *
              (4 * m).choose (2 * m) := h4
        _ ≤ (16 * (2 * m + 2) * (2 * m + 1) * (2 * m + 1) * (2 * m + 1)) *
              (2 ^ (2 * m) * (2 * m).choose m) := Nat.mul_le_mul hpoly ih
        _ = 4 * 2 ^ (2 * m) * (4 * (2 * m + 2) * (2 * m + 1) * (2 * m).choose m) *
              (2 * m + 1) * (2 * m + 1) := by ring
        _ = 4 * 2 ^ (2 * m) * ((2 * m + 2).choose (m + 1) * (2 * m + 2) * (2 * m + 2)) *
              (2 * m + 1) * (2 * m + 1) := by rw [← h2]
        _ = 4 * 2 ^ (2 * m) * (2 * m + 2).choose (m + 1) *
              ((2 * m + 2) * (2 * m + 2) * (2 * m + 1) * (2 * m + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hfinal hD

private lemma central_choose_bound (a : ℕ) :
    (2 * a).choose (2 * (a / 2)) ≤ 2 ^ a * a.choose (a / 2) := by
  rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
  · have hm1 : 2 * m / 2 = m := by omega
    have hm2 : 2 * (2 * m) = 4 * m := by omega
    rw [hm1, hm2]
    exact central_choose_even_bound m
  · have hm1 : (2 * m + 1) / 2 = m := by omega
    rw [hm1]
    have even_ih := central_choose_even_bound m
    have p1 : (4 * m + 2).choose (2 * m) * (2 * m + 2) =
        (4 * m + 2) * (4 * m + 1).choose (2 * m) := by
      have := choose_mul_sub_eq (4 * m + 1) (2 * m)
      have hsub : 4 * m + 2 - 2 * m = 2 * m + 2 := by omega
      simpa [hsub] using this
    have p2 : (4 * m + 1).choose (2 * m) * (2 * m + 1) =
        (4 * m + 1) * (4 * m).choose (2 * m) := by
      have := choose_mul_sub_eq (4 * m) (2 * m)
      have hsub : 4 * m + 1 - 2 * m = 2 * m + 1 := by omega
      simpa [hsub] using this
    have e1 : (4 * m + 2).choose (2 * m) * (2 * m + 2) * (2 * m + 1) =
        (4 * m + 2) * (4 * m + 1) * (4 * m).choose (2 * m) := by
      calc
        (4 * m + 2).choose (2 * m) * (2 * m + 2) * (2 * m + 1)
            = (4 * m + 2) * ((4 * m + 1).choose (2 * m) * (2 * m + 1)) := by rw [p1]; ring
        _ = (4 * m + 2) * (4 * m + 1) * (4 * m).choose (2 * m) := by rw [p2]; ring
    have e2 : (2 * m + 1).choose m * (m + 1) = (2 * m + 1) * (2 * m).choose m := by
      have := choose_mul_sub_eq (2 * m) m
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      simpa [hsub] using this
    have hD : 0 < (2 * m + 2) * (2 * m + 1) * (2 * m + 1) := by positivity
    have hmul :
        (2 * (2 * m + 1)).choose (2 * m) * ((2 * m + 2) * (2 * m + 1) * (2 * m + 1)) ≤
          2 ^ (2 * m + 1) * (2 * m + 1).choose m * ((2 * m + 2) * (2 * m + 1) * (2 * m + 1)) := by
      have eqL : 2 * (2 * m + 1) = 4 * m + 2 := by omega
      rw [eqL, pow_succ]
      have hpoly :
          (4 * m + 2) * (4 * m + 1) * (m + 1) ≤
            2 * ((2 * m + 2) * (2 * m + 1) * (2 * m + 1)) := by
        have hid :
            2 * ((2 * m + 2) * (2 * m + 1) * (2 * m + 1)) =
              (4 * m + 2) * (4 * m + 1) * (m + 1) +
                (4 * m ^ 2 + 6 * m + 2) := by ring
        omega
      calc
        (4 * m + 2).choose (2 * m) * ((2 * m + 2) * (2 * m + 1) * (2 * m + 1))
            = ((4 * m + 2).choose (2 * m) * (2 * m + 2) * (2 * m + 1)) * (2 * m + 1) := by ring
        _ = (4 * m + 2) * (4 * m + 1) * (4 * m).choose (2 * m) * (2 * m + 1) := by rw [e1]
        _ ≤ (4 * m + 2) * (4 * m + 1) * (2 ^ (2 * m) * (2 * m).choose m) * (2 * m + 1) := by
              have := Nat.mul_le_mul_left ((4 * m + 2) * (4 * m + 1)) even_ih
              exact Nat.mul_le_mul_right (2 * m + 1) this
        _ = 2 ^ (2 * m) * (4 * m + 2) * (4 * m + 1) *
              ((2 * m + 1) * (2 * m).choose m) := by ring
        _ = 2 ^ (2 * m) * (4 * m + 2) * (4 * m + 1) *
              ((2 * m + 1).choose m * (m + 1)) := by rw [← e2]
        _ = 2 ^ (2 * m) * (2 * m + 1).choose m *
              ((4 * m + 2) * (4 * m + 1) * (m + 1)) := by ring
        _ ≤ 2 ^ (2 * m) * (2 * m + 1).choose m *
              (2 * ((2 * m + 2) * (2 * m + 1) * (2 * m + 1))) :=
              Nat.mul_le_mul_left _ hpoly
        _ = 2 ^ (2 * m) * 2 * (2 * m + 1).choose m *
              ((2 * m + 2) * (2 * m + 1) * (2 * m + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hD

/-- Key elementary binomial inequality: `binom(2a, 2j) ≤ 2^a · binom(a, j)` for all `j ≤ a`. -/
private lemma choose_two_mul_le (a j : ℕ) (hj : j ≤ a) :
    (2 * a).choose (2 * j) ≤ 2 ^ a * a.choose j := by
  have hmid_pos : 0 < a.choose (a / 2) := Nat.choose_pos (Nat.div_le_self a 2)
  have hratio :
      (2 * a).choose (2 * j) * a.choose (a / 2) ≤
        (2 * a).choose (2 * (a / 2)) * a.choose j := by
    by_cases hle : j ≤ a / 2
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have h := choose_ratio_le_mid_left a j d (by omega)
      simpa [← hd] using h
    · have hge : a / 2 ≤ j := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
      have h := choose_ratio_le_mid_right a d (by omega)
      simpa [← hd] using h
  have hcomb :
      (2 * a).choose (2 * j) * a.choose (a / 2) ≤
        (2 ^ a * a.choose j) * a.choose (a / 2) := by
    calc
      (2 * a).choose (2 * j) * a.choose (a / 2)
          ≤ (2 * a).choose (2 * (a / 2)) * a.choose j := hratio
      _ ≤ (2 ^ a * a.choose (a / 2)) * a.choose j :=
            Nat.mul_le_mul_right _ (central_choose_bound a)
      _ = (2 ^ a * a.choose j) * a.choose (a / 2) := by ring
  exact Nat.le_of_mul_le_mul_right hcomb hmid_pos

end BinomialBound

section GreedySetCover

private lemma bernoulli_pow_step (m : ℕ) :
    ∀ k : ℕ, m ^ (k + 1) + (k + 1) * m ^ k ≤ (m + 1) ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (m ^ (k + 1) + (k + 1) * m ^ k) * (m + 1) ≤ (m + 1) ^ (k + 2) := by
      have : (m + 1) ^ (k + 2) = (m + 1) ^ (k + 1) * (m + 1) := by rw [pow_succ]
      rw [this]
      exact Nat.mul_le_mul_right (m + 1) ih
    have hexp :
        m ^ (k + 2) + (k + 2) * m ^ (k + 1) ≤
          (m ^ (k + 1) + (k + 1) * m ^ k) * (m + 1) := by
      have hid :
          (m ^ (k + 1) + (k + 1) * m ^ k) * (m + 1) =
            m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k := by
        rw [pow_succ m (k + 1), pow_succ m k]
        ring
      omega
    exact le_trans hexp hmul

private lemma two_mul_pred_pow_le (M : ℕ) (hM : 2 ≤ M) :
    2 * (M - 1) ^ M ≤ M ^ M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have h := bernoulli_pow_step m m
  have hle : m ^ (m + 1) ≤ (m + 1) * m ^ m := by
    rw [pow_succ]
    calc
      m ^ m * m ≤ m ^ m * (m + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (m + 1) * m ^ m := by ring
  have : 2 * m ^ (m + 1) ≤ m ^ (m + 1) + (m + 1) * m ^ m := by omega
  simpa using le_trans this h

private lemma exists_greedy_step {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset β) (hG : G.Nonempty) (A : β → Finset α) (M : ℕ) (hM : 1 ≤ M)
    (R : Finset α)
    (hcov : ∀ u ∈ R, G.card ≤ M * (G.filter (fun g => u ∈ A g)).card) :
    ∃ g ∈ G, M * (R \ A g).card ≤ (M - 1) * R.card := by
  have hsum :
      R.card * G.card ≤ M * ∑ g ∈ G, (R ∩ A g).card := by
    have hswap :
        ∑ u ∈ R, (G.filter (fun g => u ∈ A g)).card =
          ∑ g ∈ G, (R ∩ A g).card := by
      calc
        ∑ u ∈ R, (G.filter (fun g => u ∈ A g)).card
            = ∑ u ∈ R, ∑ g ∈ G, (if u ∈ A g then 1 else 0) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.card_filter]
        _ = ∑ g ∈ G, ∑ u ∈ R, (if u ∈ A g then 1 else 0) := Finset.sum_comm
        _ = ∑ g ∈ G, (R ∩ A g).card := by
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    calc
      R.card * G.card = ∑ _u ∈ R, G.card := by simp
      _ ≤ ∑ u ∈ R, M * (G.filter (fun g => u ∈ A g)).card := Finset.sum_le_sum hcov
      _ = M * ∑ u ∈ R, (G.filter (fun g => u ∈ A g)).card := by rw [← Finset.mul_sum]
      _ = M * ∑ g ∈ G, (R ∩ A g).card := by rw [hswap]
  have hex : ∃ g ∈ G, R.card ≤ M * (R ∩ A g).card := by
    by_contra! hlt
    have hstrict : ∑ g ∈ G, (M * (R ∩ A g).card) < ∑ _g ∈ G, R.card :=
      Finset.sum_lt_sum_of_nonempty hG hlt
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hstrict
    have hmulc : G.card * R.card = R.card * G.card := mul_comm _ _
    omega
  obtain ⟨g, hg, hgcov⟩ := hex
  refine ⟨g, hg, ?_⟩
  have hpart : (R \ A g).card + (R ∩ A g).card = R.card :=
    Finset.card_sdiff_add_card_inter R (A g)
  have h1 : M * (R \ A g).card + M * (R ∩ A g).card = M * R.card := by
    rw [← mul_add, hpart]
  have h2 : (M - 1) * R.card + R.card = M * R.card := by
    cases M with
    | zero => omega
    | succ m => simp [Nat.succ_mul]
  omega

private lemma greedy_steps_iter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset β) (hG : G.Nonempty) (A : β → Finset α) (M : ℕ) (hM : 1 ≤ M)
    (U : Finset α)
    (hcov : ∀ u ∈ U, G.card ≤ M * (G.filter (fun g => u ∈ A g)).card) :
    ∀ t : ℕ, ∀ R ⊆ U,
      ∃ L : List β, (∀ g ∈ L, g ∈ G) ∧ L.length = t ∧
        M ^ t * (L.foldl (fun acc g => acc \ A g) R).card ≤ (M - 1) ^ t * R.card := by
  intro t
  induction t with
  | zero =>
    intro R _
    exact ⟨[], by simp, rfl, by simp⟩
  | succ t ih =>
    intro R hRU
    have hcovR : ∀ u ∈ R, G.card ≤ M * (G.filter (fun g => u ∈ A g)).card :=
      fun u hu => hcov u (hRU hu)
    obtain ⟨g, hg, hstep⟩ := exists_greedy_step G hG A M hM R hcovR
    have hsub : R \ A g ⊆ U := Finset.Subset.trans Finset.sdiff_subset hRU
    obtain ⟨L, hLG, hlen, hrem⟩ := ih (R \ A g) hsub
    refine ⟨g :: L, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxL
      · exact hg
      · exact hLG x hxL
    · simp [hlen]
    · simp only [List.foldl_cons]
      calc
        M ^ (t + 1) * (L.foldl (fun acc x => acc \ A x) (R \ A g)).card
            = M * (M ^ t * (L.foldl (fun acc x => acc \ A x) (R \ A g)).card) := by
                rw [pow_succ]; ring
        _ ≤ M * ((M - 1) ^ t * (R \ A g).card) := Nat.mul_le_mul_left M hrem
        _ = (M - 1) ^ t * (M * (R \ A g).card) := by ring
        _ ≤ (M - 1) ^ t * ((M - 1) * R.card) := Nat.mul_le_mul_left _ hstep
        _ = (M - 1) ^ (t + 1) * R.card := by rw [pow_succ]; ring

private lemma greedy_cover_of_card_lt_two_pow {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset β) (hG : G.Nonempty) (A : β → Finset α) (M K : ℕ) (hM : 1 ≤ M)
    (U : Finset α) (hU : U.card < 2 ^ K)
    (hcov : ∀ u ∈ U, G.card ≤ M * (G.filter (fun g => u ∈ A g)).card) :
    ∃ L : List β, (∀ g ∈ L, g ∈ G) ∧ L.length ≤ K * M ∧
      ∀ u ∈ U, ∃ g ∈ L, u ∈ A g := by
  have hhalve :
      ∀ k : ℕ, ∀ R ⊆ U,
        ∃ L : List β, (∀ g ∈ L, g ∈ G) ∧ L.length = k * M ∧
          2 ^ k * (L.foldl (fun acc g => acc \ A g) R).card ≤ R.card := by
    intro k
    induction k with
    | zero =>
      intro R _
      exact ⟨[], by simp, by simp, by simp⟩
    | succ k ih =>
      intro R hRU
      obtain ⟨L₁, hL₁G, hlen₁, hrem₁⟩ := greedy_steps_iter G hG A M hM U hcov M R hRU
      set R₁ := L₁.foldl (fun acc g => acc \ A g) R
      have hR₁U : R₁ ⊆ U := by
        have hsub : ∀ (ls : List β) (S : Finset α), ls.foldl (fun acc g => acc \ A g) S ⊆ S := by
          intro ls
          induction ls with
          | nil => intro S; exact Finset.Subset.refl S
          | cons x xs ihs =>
            intro S
            exact Finset.Subset.trans (ihs (S \ A x)) Finset.sdiff_subset
        exact Finset.Subset.trans (hsub L₁ R) hRU
      have hR₁_half : 2 * R₁.card ≤ R.card := by
        by_cases hM1 : M = 1
        · subst hM1
          have : R₁.card ≤ 0 := by simpa using hrem₁
          have : R₁.card = 0 := by omega
          omega
        · have hM2 : 2 ≤ M := by omega
          have hpow := two_mul_pred_pow_le M hM2
          have hpos : 0 < M ^ M := by positivity
          have hcomb : (2 * R₁.card) * M ^ M ≤ R.card * M ^ M := by
            calc
              (2 * R₁.card) * M ^ M = 2 * (M ^ M * R₁.card) := by ring
              _ ≤ 2 * ((M - 1) ^ M * R.card) := Nat.mul_le_mul_left 2 hrem₁
              _ = (2 * (M - 1) ^ M) * R.card := by ring
              _ ≤ M ^ M * R.card := Nat.mul_le_mul_right R.card hpow
              _ = R.card * M ^ M := by ring
          exact Nat.le_of_mul_le_mul_right hcomb hpos
      obtain ⟨L₂, hL₂G, hlen₂, hrem₂⟩ := ih R₁ hR₁U
      refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · exact hL₁G g h1
        · exact hL₂G g h2
      · rw [List.length_append, hlen₁, hlen₂]; ring
      · rw [List.foldl_append]
        calc
          2 ^ (k + 1) * (L₂.foldl (fun acc g => acc \ A g) R₁).card
              = 2 * (2 ^ k * (L₂.foldl (fun acc g => acc \ A g) R₁).card) := by
                  rw [pow_succ]; ring
          _ ≤ 2 * R₁.card := Nat.mul_le_mul_left 2 hrem₂
          _ ≤ R.card := hR₁_half
  obtain ⟨L, hLG, hlen, hrem⟩ := hhalve K U (Finset.Subset.refl U)
  have hempty : (L.foldl (fun acc g => acc \ A g) U).card = 0 := by
    by_contra hne
    have hge : 1 ≤ (L.foldl (fun acc g => acc \ A g) U).card := by omega
    have : 2 ^ K ≤ U.card := by
      calc
        2 ^ K = 2 ^ K * 1 := by ring
        _ ≤ 2 ^ K * (L.foldl (fun acc g => acc \ A g) U).card := Nat.mul_le_mul_left _ hge
        _ ≤ U.card := hrem
    omega
  refine ⟨L, hLG, le_of_eq hlen, ?_⟩
  have hfold_empty : L.foldl (fun acc g => acc \ A g) U = ∅ := Finset.card_eq_zero.mp hempty
  have hmem_fold :
      ∀ (ls : List β) (S : Finset α) (u : α),
        u ∈ ls.foldl (fun acc g => acc \ A g) S ↔ u ∈ S ∧ ∀ g ∈ ls, u ∉ A g := by
    intro ls
    induction ls with
    | nil => simp
    | cons x xs ihs =>
      intro S u
      rw [List.foldl_cons, ihs]
      simp only [Finset.mem_sdiff, List.mem_cons]
      constructor
      · rintro ⟨⟨huS, hux⟩, hxs⟩
        refine ⟨huS, fun g hg => ?_⟩
        rcases hg with rfl | hgxs
        · exact hux
        · exact hxs g hgxs
      · rintro ⟨huS, hall⟩
        exact ⟨⟨huS, hall x (Or.inl rfl)⟩, fun g hg => hall g (Or.inr hg)⟩
  intro u hu
  by_contra! hnot
  have : u ∈ L.foldl (fun acc g => acc \ A g) U := (hmem_fold L U u).mpr ⟨hu, hnot⟩
  rw [hfold_empty] at this
  exact Finset.notMem_empty u this

end GreedySetCover


section CircuitConstruction

/-- Set of coordinate indices `i` where `x_i ∧ y_i = true`. -/
private def prodSet {n : ℕ} (z : Assign n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => (z (i, false) && z (i, true)) = true)

private lemma innerProduct_eq_true_iff {n : ℕ} (z : Assign n) :
    innerProduct n z = true ↔ (prodSet z).card % 2 = 1 := by
  simp [innerProduct, prodSet]

private lemma clause_eval_eq_true {n : ℕ} (c : Clause n) (z : Assign n) :
    Clause.eval c z = true ↔ ∃ lit ∈ c, z lit.1 = lit.2 := by
  unfold Clause.eval Literal.eval
  rw [bne_iff_ne, Finset.card_ne_zero]
  constructor
  · rintro ⟨lit, hlit⟩
    rcases Finset.mem_filter.mp hlit with ⟨hmem, heq⟩
    exact ⟨lit, hmem, beq_iff_eq.mp heq⟩
  · rintro ⟨lit, hmem, heq⟩
    exact ⟨lit, Finset.mem_filter.mpr ⟨hmem, beq_iff_eq.mpr heq⟩⟩

private lemma cnf_eval_eq_true {n : ℕ} (F : CNF n) (z : Assign n) :
    CNF.eval F z = true ↔ ∀ c ∈ F, Clause.eval c z = true := by
  unfold CNF.eval
  rw [beq_iff_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h c hc
    have hne := h hc
    cases hval : Clause.eval c z
    · exact False.elim (hne hval)
    · rfl
  · intro h c hc hfalse
    have htrue := h c hc
    rw [htrue] at hfalse
    cases hfalse

private lemma cnf_eval_union {n : ℕ} (F₁ F₂ : CNF n) (z : Assign n) :
    CNF.eval (F₁ ∪ F₂) z = true ↔ CNF.eval F₁ z = true ∧ CNF.eval F₂ z = true := by
  simp only [cnf_eval_eq_true, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc)
    · exact h1 c hc
    · exact h2 c hc

private lemma cnf_eval_biUnion {n : ℕ} {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → CNF n) (z : Assign n) :
    CNF.eval (s.biUnion g) z = true ↔ ∀ a ∈ s, CNF.eval (g a) z = true := by
  simp only [cnf_eval_eq_true, Finset.mem_biUnion]
  constructor
  · intro h a ha c hc
    exact h c ⟨a, ha, hc⟩
  · intro h c ⟨a, ha, hc⟩
    exact h a ha c hc

private lemma cnf_isKCNF_union {n k : ℕ} {F₁ F₂ : CNF n}
    (h1 : CNF.IsKCNF k F₁) (h2 : CNF.IsKCNF k F₂) : CNF.IsKCNF k (F₁ ∪ F₂) := by
  intro c hc
  rcases Finset.mem_union.mp hc with h | h
  · exact h1 c h
  · exact h2 c h

private lemma cnf_isKCNF_biUnion {n k : ℕ} {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → CNF n) (hg : ∀ a ∈ s, CNF.IsKCNF k (g a)) :
    CNF.IsKCNF k (s.biUnion g) := by
  intro c hc
  rcases Finset.mem_biUnion.mp hc with ⟨a, ha, hca⟩
  exact hg a ha c hca

/-- `2`-clause `1`-CNF enforcing `x_i ∧ y_i = true`. -/
private def id2CNF {n : ℕ} (i : Fin n) : CNF n :=
  { {((i, false), true)}, {((i, true), true)} }

/-- `1`-clause `2`-CNF enforcing `¬(x_i ∧ y_i = true)`. -/
private def nandCNF {n : ℕ} (i : Fin n) : CNF n :=
  { {((i, false), false), ((i, true), false)} }

/-- `4`-clause `3`-CNF enforcing `(x_u ∧ y_u) = (x_v ∧ y_v)`. -/
private def eqPairCNF {n : ℕ} (u v : Fin n) : CNF n :=
  { {((u, false), false), ((u, true), false), ((v, false), true)},
    {((u, false), false), ((u, true), false), ((v, true), true)},
    {((v, false), false), ((v, true), false), ((u, false), true)},
    {((v, false), false), ((v, true), false), ((u, true), true)} }

private lemma card_triple_le_three {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 := by
  calc
    ({a, b, c} : Finset α).card ≤ ({b, c} : Finset α).card + 1 := Finset.card_insert_le a _
    _ ≤ ({c} : Finset α).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le b _) 1
    _ = 3 := by simp

private lemma id2CNF_props {n : ℕ} (i : Fin n) :
    (id2CNF i).IsKCNF 3 ∧ (id2CNF i).card ≤ 2 ∧
      ∀ z : Assign n, CNF.eval (id2CNF i) z = true ↔ i ∈ prodSet z := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [id2CNF, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> simp
  · unfold id2CNF
    calc
      ({ {((i, false), true)}, {((i, true), true)} } : CNF n).card
          ≤ ({ {((i, true), true)} } : CNF n).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  · intro z
    simp only [id2CNF, cnf_eval_eq_true, Finset.mem_insert, Finset.mem_singleton,
      clause_eval_eq_true, prodSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hx : z (i, false) <;> cases hy : z (i, true) <;> simp [hx, hy]

private lemma nandCNF_props {n : ℕ} (i : Fin n) :
    (nandCNF i).IsKCNF 3 ∧ (nandCNF i).card ≤ 1 ∧
      ∀ z : Assign n, CNF.eval (nandCNF i) z = true ↔ i ∉ prodSet z := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [nandCNF, Finset.mem_singleton] at hc
    subst hc
    calc
      ({((i, false), false), ((i, true), false)} : Clause n).card
          ≤ ({((i, true), false)} : Clause n).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
      _ ≤ 3 := by omega
  · simp [nandCNF]
  · intro z
    rw [nandCNF, cnf_eval_eq_true]
    simp only [Finset.mem_singleton, forall_eq, clause_eval_eq_true, Finset.mem_insert,
      prodSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨lit, rfl | rfl, hlit⟩
      · dsimp at hlit; simp [hlit]
      · dsimp at hlit; simp [hlit]
    · intro hnot
      cases hx : z (i, false)
      · exact ⟨((i, false), false), Or.inl rfl, hx⟩
      · cases hy : z (i, true)
        · exact ⟨((i, true), false), Or.inr rfl, hy⟩
        · exfalso; apply hnot; simp [hx, hy]

private lemma eqPairCNF_props {n : ℕ} (u v : Fin n) :
    (eqPairCNF u v).IsKCNF 3 ∧ (eqPairCNF u v).card ≤ 4 ∧
      ∀ z : Assign n, CNF.eval (eqPairCNF u v) z = true ↔
        (u ∈ prodSet z ↔ v ∈ prodSet z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp only [eqPairCNF, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact card_triple_le_three _ _ _
  · unfold eqPairCNF
    calc
      _ ≤ _ + 1 := Finset.card_insert_le _ _
      _ ≤ _ + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ _ + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  · intro z
    simp only [eqPairCNF, cnf_eval_eq_true, Finset.mem_insert, Finset.mem_singleton,
      clause_eval_eq_true, prodSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h1 := h _ (Or.inl rfl)
      have h2 := h _ (Or.inr (Or.inl rfl))
      have h3 := h _ (Or.inr (Or.inr (Or.inl rfl)))
      have h4 := h _ (Or.inr (Or.inr (Or.inr rfl)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
      cases ux : z (u, false) <;> cases uy : z (u, true) <;>
        cases vx : z (v, false) <;> cases vy : z (v, true) <;>
        simp_all
    · intro hiff c hc
      cases ux : z (u, false) <;> cases uy : z (u, true) <;>
        cases vx : z (v, false) <;> cases vy : z (v, true)
      all_goals
        simp [ux, uy, vx, vy] at hiff
      all_goals
        rcases hc with rfl | rfl | rfl | rfl
        all_goals
          simp [Finset.mem_insert, Finset.mem_singleton, ux, uy, vx, vy]

private def pairOffset (n : ℕ) : ℕ := if n % 2 = 1 then 1 else 2

private lemma pairOffset_add_lt {n : ℕ} (hn : 1 ≤ n) (t : Fin ((n - 1) / 2)) :
    pairOffset n + 2 * t.1 + 1 < n := by
  unfold pairOffset
  have ht := t.2
  split_ifs with hodd <;> omega

/-- Base subset acceptance predicate (before coordinate permutation). -/
private def BaseAccepts (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) : Prop :=
  ⟨0, hn⟩ ∈ S ∧
  (∀ h : n % 2 = 0, ⟨1, by omega⟩ ∉ S) ∧
  ∀ t : Fin ((n - 1) / 2),
    (⟨pairOffset n + 2 * t.1, by have := pairOffset_add_lt hn t; omega⟩ ∈ S ↔
      ⟨pairOffset n + 2 * t.1 + 1, pairOffset_add_lt hn t⟩ ∈ S)

private instance instDecidableBaseAccepts (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin n)) :
    Decidable (BaseAccepts n hn S) := by
  unfold BaseAccepts
  infer_instance

/-- Permuted `3`-CNF template on `n` coordinate pairs. -/
private def templateCNF (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : CNF n :=
  let head : CNF n :=
    if h : n % 2 = 1 then id2CNF (σ ⟨0, hn⟩)
    else id2CNF (σ ⟨0, hn⟩) ∪ nandCNF (σ ⟨1, by omega⟩)
  let pairs : CNF n :=
    (Finset.univ : Finset (Fin ((n - 1) / 2))).biUnion fun t =>
      eqPairCNF
        (σ ⟨pairOffset n + 2 * t.1, by have := pairOffset_add_lt hn t; omega⟩)
        (σ ⟨pairOffset n + 2 * t.1 + 1, pairOffset_add_lt hn t⟩)
  head ∪ pairs

private lemma templateCNF_isKCNF (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (templateCNF n hn σ).IsKCNF 3 := by
  unfold templateCNF
  apply cnf_isKCNF_union
  · split_ifs
    · exact (id2CNF_props _).1
    · exact cnf_isKCNF_union (id2CNF_props _).1 (nandCNF_props _).1
  · apply cnf_isKCNF_biUnion
    intro t _
    exact (eqPairCNF_props _ _).1

private lemma templateCNF_card_le (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (templateCNF n hn σ).card ≤ 2 * n := by
  unfold templateCNF
  have hpairs :
      ((Finset.univ : Finset (Fin ((n - 1) / 2))).biUnion fun t =>
        eqPairCNF
          (σ ⟨pairOffset n + 2 * t.1, by have := pairOffset_add_lt hn t; omega⟩)
          (σ ⟨pairOffset n + 2 * t.1 + 1, pairOffset_add_lt hn t⟩)).card ≤
        4 * ((n - 1) / 2) := by
    calc
      _ ≤ ∑ _t ∈ (Finset.univ : Finset (Fin ((n - 1) / 2))), 4 := by
            refine le_trans (Finset.card_biUnion_le) ?_
            refine Finset.sum_le_sum fun t _ => (eqPairCNF_props _ _).2.1
      _ = 4 * ((n - 1) / 2) := by
            simp [Finset.sum_const, mul_comm]
  split_ifs with hodd
  · calc
      _ ≤ (id2CNF (σ ⟨0, hn⟩)).card + _ := Finset.card_union_le _ _
      _ ≤ 2 + 4 * ((n - 1) / 2) := Nat.add_le_add (id2CNF_props _).2.1 hpairs
      _ ≤ 2 * n := by omega
  · calc
      _ ≤ (id2CNF (σ ⟨0, hn⟩) ∪ nandCNF (σ ⟨1, by omega⟩)).card + _ := Finset.card_union_le _ _
      _ ≤ ((id2CNF (σ ⟨0, hn⟩)).card + (nandCNF (σ ⟨1, by omega⟩)).card) + 4 * ((n - 1) / 2) :=
            Nat.add_le_add (Finset.card_union_le _ _) hpairs
      _ ≤ (2 + 1) + 4 * ((n - 1) / 2) :=
            Nat.add_le_add_right (Nat.add_le_add (id2CNF_props _).2.1 (nandCNF_props _).2.1) _
      _ ≤ 2 * n := by omega

private lemma mem_map_symm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    σ x ∈ S ↔ x ∈ S.map σ.symm.toEmbedding := by
  rw [Finset.mem_map]
  constructor
  · intro hx
    exact ⟨σ x, hx, by simp⟩
  · rintro ⟨y, hy, heq⟩
    have : σ x = y := by
      simpa using congrArg σ heq.symm
    rwa [this]

private lemma templateCNF_eval_iff (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (z : Assign n) :
    CNF.eval (templateCNF n hn σ) z = true ↔
      BaseAccepts n hn ((prodSet z).map σ.symm.toEmbedding) := by
  unfold templateCNF BaseAccepts
  rw [cnf_eval_union, cnf_eval_biUnion]
  split_ifs with hodd
  · rw [(id2CNF_props _).2.2]
    have hnot_even : ¬ (n % 2 = 0) := by omega
    constructor
    · rintro ⟨h0, hp⟩
      refine ⟨(mem_map_symm_iff σ _ _).mp h0, fun he => False.elim (hnot_even he), fun t => ?_⟩
      have ht := ((eqPairCNF_props _ _).2.2 z).mp (hp t (Finset.mem_univ t))
      simpa only [mem_map_symm_iff σ] using ht
    · rintro ⟨h0, _, hp⟩
      refine ⟨(mem_map_symm_iff σ _ _).mpr h0, fun t _ => ?_⟩
      rw [(eqPairCNF_props _ _).2.2]
      simpa only [mem_map_symm_iff σ] using hp t
  · have heven : n % 2 = 0 := by omega
    rw [cnf_eval_union, (id2CNF_props _).2.2, (nandCNF_props _).2.2]
    constructor
    · rintro ⟨⟨h0, h1⟩, hp⟩
      refine ⟨(mem_map_symm_iff σ _ _).mp h0,
        fun _ => fun hc => h1 ((mem_map_symm_iff σ _ _).mpr hc), fun t => ?_⟩
      have ht := ((eqPairCNF_props _ _).2.2 z).mp (hp t (Finset.mem_univ t))
      simpa only [mem_map_symm_iff σ] using ht
    · rintro ⟨h0, h1, hp⟩
      refine ⟨⟨(mem_map_symm_iff σ _ _).mpr h0,
        fun hc => h1 heven ((mem_map_symm_iff σ _ _).mp hc)⟩, fun t _ => ?_⟩
      rw [(eqPairCNF_props _ _).2.2]
      simpa only [mem_map_symm_iff σ] using hp t

private lemma baseAccepts_card_odd {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n)}
    (hS : BaseAccepts n hn S) : S.card % 2 = 1 := by
  rcases hS with ⟨h0, h1, hp⟩
  have hpref : ∀ k ≤ (n - 1) / 2,
      (S.filter (fun x : Fin n => x.1 < pairOffset n + 2 * k)).card % 2 = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.add_zero]
      by_cases hodd : n % 2 = 1
      · have hoff : pairOffset n = 1 := by unfold pairOffset; simp [hodd]
        rw [hoff]
        have heq : S.filter (fun x : Fin n => x.1 < 1) = {⟨0, hn⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hx⟩
            ext; dsimp; omega
          · rintro rfl
            exact ⟨h0, by dsimp; omega⟩
        rw [heq]; simp
      · have heven : n % 2 = 0 := by omega
        have hoff : pairOffset n = 2 := by unfold pairOffset; simp [hodd]
        rw [hoff]
        have heq : S.filter (fun x : Fin n => x.1 < 2) = {⟨0, hn⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxS, hxlt⟩
            by_cases hx0 : x.1 = 0
            · ext; dsimp; exact hx0
            · have hx1 : x = ⟨1, by omega⟩ := by ext; dsimp; omega
              exact False.elim (h1 heven (hx1 ▸ hxS))
          · rintro rfl
            exact ⟨h0, by dsimp; omega⟩
        rw [heq]; simp
    | succ k ih =>
      intro hk1
      have hk : k ≤ (n - 1) / 2 := by omega
      set A := S.filter (fun x : Fin n => x.1 < pairOffset n + 2 * k)
      set B := S.filter (fun x : Fin n =>
        x.1 = pairOffset n + 2 * k ∨ x.1 = pairOffset n + 2 * k + 1)
      have hunion :
          S.filter (fun x : Fin n => x.1 < pairOffset n + 2 * (k + 1)) = A ∪ B := by
        ext x
        simp only [A, B, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hxS, hxlt⟩
          by_cases hlt : x.1 < pairOffset n + 2 * k
          · exact Or.inl ⟨hxS, hlt⟩
          · exact Or.inr ⟨hxS, by omega⟩
        · rintro (⟨hxS, hlt⟩ | ⟨hxS, heq⟩) <;> refine ⟨hxS, by omega⟩
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp only [A, B, Finset.mem_filter] at hxA hxB
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      let tk : Fin ((n - 1) / 2) := ⟨k, hk1⟩
      let u : Fin n := ⟨pairOffset n + 2 * tk.1, by have := pairOffset_add_lt hn tk; omega⟩
      let v : Fin n := ⟨pairOffset n + 2 * tk.1 + 1, pairOffset_add_lt hn tk⟩
      have huv_iff := hp tk
      have hBeven : B.card = 0 ∨ B.card = 2 := by
        by_cases hu : u ∈ S
        · right
          have hv : v ∈ S := huv_iff.mp hu
          have hBeq : B = {u, v} := by
            ext x
            simp only [B, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, h1 | h2⟩
              · left; ext; exact h1
              · right; ext; exact h2
            · rintro (rfl | rfl)
              · exact ⟨hu, Or.inl rfl⟩
              · exact ⟨hv, Or.inr rfl⟩
          have huv_ne : u ≠ v := by
            intro h
            have := congrArg Fin.val h
            dsimp [u, v] at this
            omega
          rw [hBeq, Finset.card_pair huv_ne]
        · left
          have hv : v ∉ S := fun h => hu (huv_iff.mpr h)
          have hBeq : B = ∅ := by
            ext x
            simp only [B, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hxS hcases
            rcases hcases with h1 | h2
            · have : x = u := by ext; exact h1
              subst this; exact hu hxS
            · have : x = v := by ext; exact h2
              subst this; exact hv hxS
          rw [hBeq]; simp
      have hih := ih hk
      rcases hBeven with hB0 | hB2 <;> omega
  have hfull := hpref ((n - 1) / 2) (le_refl _)
  have hall : S.filter (fun x : Fin n => x.1 < pairOffset n + 2 * ((n - 1) / 2)) = S := by
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    have hx := x.2
    unfold pairOffset
    split_ifs <;> omega
  rwa [hall] at hfull

private lemma templateCNF_consistent (n : ℕ) (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (z : Assign n) (heval : CNF.eval (templateCNF n hn σ) z = true) :
    innerProduct n z = true := by
  rw [innerProduct_eq_true_iff]
  have hacc := (templateCNF_eval_iff n hn σ z).mp heval
  have hodd := baseAccepts_card_odd hn hacc
  rwa [Finset.card_map] at hodd

/-- Lower bound on the number of subsets of odd size `2 * j + 1` accepted by the identity template. -/
private lemma card_baseAccepted_ge (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : 2 * j + 1 ≤ n) :
    ((n - 1) / 2).choose j ≤
      (((Finset.univ : Finset (Fin n)).powersetCard (2 * j + 1)).filter
        (fun S => BaseAccepts n hn S)).card := by
  set a := (n - 1) / 2
  have hja : j ≤ a := by omega
  let pairSet (t : Fin a) : Finset (Fin n) :=
    {⟨pairOffset n + 2 * t.1, by have := pairOffset_add_lt hn t; omega⟩,
     ⟨pairOffset n + 2 * t.1 + 1, pairOffset_add_lt hn t⟩}
  let embed (T : Finset (Fin a)) : Finset (Fin n) :=
    insert ⟨0, hn⟩ (T.biUnion pairSet)
  have hoff_pos : 1 ≤ pairOffset n := by
    unfold pairOffset; split_ifs <;> omega
  have hmem_biUnion : ∀ (T : Finset (Fin a)) (t : Fin a),
      (⟨pairOffset n + 2 * t.1, by have := pairOffset_add_lt hn t; omega⟩ : Fin n) ∈ embed T ↔
        t ∈ T := by
    intro T t
    simp only [embed, pairSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro (h0 | ⟨s, hsT, h1 | h2⟩)
      · have hv := congrArg Fin.val h0; dsimp at hv; omega
      · have hv := congrArg Fin.val h1; dsimp at hv
        have hst : t = s := by ext; omega
        rwa [hst]
      · have hv := congrArg Fin.val h2; dsimp at hv; omega
    · intro ht
      exact Or.inr ⟨t, ht, Or.inl rfl⟩
  have hmem_biUnion2 : ∀ (T : Finset (Fin a)) (t : Fin a),
      (⟨pairOffset n + 2 * t.1 + 1, pairOffset_add_lt hn t⟩ : Fin n) ∈ embed T ↔
        t ∈ T := by
    intro T t
    simp only [embed, pairSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro (h0 | ⟨s, hsT, h1 | h2⟩)
      · have hv := congrArg Fin.val h0; dsimp at hv; omega
      · have hv := congrArg Fin.val h1; dsimp at hv; omega
      · have hv := congrArg Fin.val h2; dsimp at hv
        have hst : t = s := by ext; omega
        rwa [hst]
    · intro ht
      exact Or.inr ⟨t, ht, Or.inr rfl⟩
  have hembed_card : ∀ T : Finset (Fin a), (embed T).card = 2 * T.card + 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [embed]
    | @insert t T htnot ih =>
      have hnot0 : ⟨0, hn⟩ ∉ T.biUnion pairSet := by
        simp only [pairSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, not_exists]
        rintro s ⟨_, h1 | h2⟩
        · have hv := congrArg Fin.val h1; dsimp at hv; omega
        · have hv := congrArg Fin.val h2; dsimp at hv; omega
      have hnot0_ins : ⟨0, hn⟩ ∉ (insert t T).biUnion pairSet := by
        simp only [pairSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, not_exists]
        rintro s ⟨_, h1 | h2⟩
        · have hv := congrArg Fin.val h1; dsimp at hv; omega
        · have hv := congrArg Fin.val h2; dsimp at hv; omega
      have hdisj : Disjoint (pairSet t) (T.biUnion pairSet) := by
        rw [Finset.disjoint_left]
        intro x hxt hxT
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hxt
        simp only [pairSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with ⟨s, hsT, hs1 | hs2⟩
        · rcases hxt with rfl | rfl
          · have hv := congrArg Fin.val hs1; dsimp at hv
            have hts : t = s := by ext; omega
            exact htnot (hts ▸ hsT)
          · have hv := congrArg Fin.val hs1; dsimp at hv; omega
        · rcases hxt with rfl | rfl
          · have hv := congrArg Fin.val hs2; dsimp at hv; omega
          · have hv := congrArg Fin.val hs2; dsimp at hv
            have hts : t = s := by ext; omega
            exact htnot (hts ▸ hsT)
      have hpair_card : (pairSet t).card = 2 := by
        dsimp [pairSet]
        rw [Finset.card_pair]
        intro h
        have hv := congrArg Fin.val h; dsimp at hv; omega
      dsimp [embed] at ih ⊢
      rw [Finset.card_insert_of_notMem hnot0_ins, Finset.biUnion_insert,
        Finset.card_union_of_disjoint hdisj, hpair_card, Finset.card_insert_of_notMem htnot]
      rw [Finset.card_insert_of_notMem hnot0] at ih
      omega
  have hinj : Set.InjOn embed ↑((Finset.univ : Finset (Fin a)).powersetCard j) := by
    intro T₁ _ T₂ _ heq
    ext t
    rw [← hmem_biUnion T₁ t, heq, hmem_biUnion T₂ t]
  have hmaps :
      Set.MapsTo embed
        ↑((Finset.univ : Finset (Fin a)).powersetCard j)
        ↑(((Finset.univ : Finset (Fin n)).powersetCard (2 * j + 1)).filter
          (fun S => BaseAccepts n hn S)) := by
    intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    refine ⟨by rw [hembed_card, hT], ?_⟩
    refine ⟨Finset.mem_insert_self _ _, ?_, fun t => ?_⟩
    · intro heven h1
      simp only [embed, pairSet, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_singleton] at h1
      have hoff : pairOffset n = 2 := by unfold pairOffset; simp [show ¬(n % 2 = 1) by omega]
      rcases h1 with h0 | ⟨s, _, hs1 | hs2⟩
      · have hv := congrArg Fin.val h0; dsimp at hv; omega
      · have hv := congrArg Fin.val hs1; dsimp at hv; omega
      · have hv := congrArg Fin.val hs2; dsimp at hv; omega
    · rw [hmem_biUnion T t, hmem_biUnion2 T t]
  have hcard_dom :
      ((Finset.univ : Finset (Fin a)).powersetCard j).card = a.choose j := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_dom]
  exact Finset.card_le_card_of_injOn embed hmaps hinj

/-- Transitivity of `Equiv.Perm (Fin n)` on subsets of equal cardinality. -/
private lemma exists_perm_map_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hcard : S₁.card = S₂.card) :
    ∃ τ : Equiv.Perm (Fin n), S₁.map τ.toEmbedding = S₂ := by
  have hc1 : Fintype.card {x : Fin n // x ∈ S₁} = Fintype.card {x : Fin n // x ∈ S₂} := by
    simp [Fintype.card_coe, hcard]
  have hc2 : Fintype.card {x : Fin n // x ∉ S₁} = Fintype.card {x : Fin n // x ∉ S₂} := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin n => x ∈ S₁)
    have h2 := Fintype.card_subtype_compl (fun x : Fin n => x ∈ S₂)
    simp only [Fintype.card_coe, Fintype.card_fin] at h1 h2 ⊢
    omega
  let e₁ := Fintype.equivOfCardEq hc1
  let e₂ := Fintype.equivOfCardEq hc2
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨τ, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    change τ x ∈ S₂
    dsimp [τ]
    have hsum : (Equiv.sumCompl (· ∈ S₁)).symm x = Sum.inl ⟨x, hx⟩ := by
      apply (Equiv.sumCompl (· ∈ S₁)).injective
      simp
    rw [hsum]
    exact (e₁ ⟨x, hx⟩).2
  · rw [Finset.card_map, hcard]

/-- Fiber double-counting: every subset `S` of odd cardinality `d = 2 * j + 1` is accepted by
at least a `1 / ((n + 1) · 2^{⌊n / 2⌋})` fraction of permuted template `3`-CNFs. -/
private lemma perm_hit_fraction (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : 2 * j + 1 ≤ n) :
    let U := (Finset.univ : Finset (Fin n)).powersetCard (2 * j + 1)
    let G := (Finset.univ : Finset (Equiv.Perm (Fin n)))
    let A : Equiv.Perm (Fin n) → Finset (Finset (Fin n)) :=
      fun σ => U.filter (fun S => BaseAccepts n hn (S.map σ.symm.toEmbedding))
    ∀ S ∈ U, G.card ≤ ((n + 1) * 2 ^ (n / 2)) * (G.filter (fun σ => S ∈ A σ)).card := by
  intro U G A S hSU
  let B₀ := U.filter (fun T => BaseAccepts n hn T)
  -- First show `(A σ).card = B₀.card` for every `σ`:
  have hA_card : ∀ σ : Equiv.Perm (Fin n), (A σ).card = B₀.card := by
    intro σ
    let f : Finset (Fin n) → Finset (Fin n) := fun T => T.map σ.toEmbedding
    have hinj : Set.InjOn f ↑B₀ := by
      intro T₁ _ T₂ _ heq
      ext x
      have : σ x ∈ f T₁ ↔ σ x ∈ f T₂ := by rw [heq]
      simpa [f] using this
    have hmaps : Set.MapsTo f ↑B₀ ↑(A σ) := by
      intro T hT
      simp only [B₀, Finset.mem_coe, Finset.mem_filter, U, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hT
      simp only [A, Finset.mem_coe, Finset.mem_filter, U, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, f, Finset.card_map]
      refine ⟨hT.1, ?_⟩
      have hmap_id : (T.map σ.toEmbedding).map σ.symm.toEmbedding = T := by
        ext x
        simp
      rw [hmap_id]; exact hT.2
    have hle1 : B₀.card ≤ (A σ).card := Finset.card_le_card_of_injOn f hmaps hinj
    let g : Finset (Fin n) → Finset (Fin n) := fun T => T.map σ.symm.toEmbedding
    have hinj2 : Set.InjOn g ↑(A σ) := by
      intro T₁ _ T₂ _ heq
      ext x
      have : σ.symm x ∈ g T₁ ↔ σ.symm x ∈ g T₂ := by rw [heq]
      simpa [g] using this
    have hmaps2 : Set.MapsTo g ↑(A σ) ↑B₀ := by
      intro T hT
      simp only [A, Finset.mem_coe, Finset.mem_filter, U, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hT
      simp only [B₀, Finset.mem_coe, Finset.mem_filter, U, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, g, Finset.card_map]
      exact hT
    have hle2 : (A σ).card ≤ B₀.card := Finset.card_le_card_of_injOn g hmaps2 hinj2
    omega
  -- Next show `(G.filter (fun σ => T ∈ A σ)).card = (G.filter (fun σ => S ∈ A σ)).card` for all `T ∈ U`:
  have hfiber_eq : ∀ T ∈ U,
      (G.filter (fun σ => T ∈ A σ)).card = (G.filter (fun σ => S ∈ A σ)).card := by
    intro T hTU
    have hScard : S.card = 2 * j + 1 := (Finset.mem_powersetCard.mp hSU).2
    have hTcard : T.card = 2 * j + 1 := (Finset.mem_powersetCard.mp hTU).2
    obtain ⟨τ, hτ⟩ := exists_perm_map_eq (hScard.trans hTcard.symm)
    -- `τ` maps `S` to `T`; check `σ ↦ τ * σ` maps `{σ | S ∈ A σ}` to `{σ | T ∈ A σ}`!
    have hiff : ∀ σ : Equiv.Perm (Fin n), S ∈ A σ ↔ T ∈ A (τ * σ) := by
      intro σ
      simp only [A, Finset.mem_filter, hSU, hTU, true_and]
      have hmap_eq : T.map (τ * σ).symm.toEmbedding = S.map σ.symm.toEmbedding := by
        rw [← hτ]
        ext x
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨y, ⟨z, hzS, rfl⟩, hy⟩
          refine ⟨z, hzS, ?_⟩
          have : (τ * σ).symm (τ z) = σ.symm z := by simp [Equiv.Perm.mul_def]
          rwa [← this]
        · rintro ⟨z, hzS, rfl⟩
          refine ⟨τ z, ⟨z, hzS, rfl⟩, ?_⟩
          simp [Equiv.Perm.mul_def]
      rw [hmap_eq]
    calc
      (G.filter (fun σ => T ∈ A σ)).card
          = (G.filter (fun σ => S ∈ A (τ⁻¹ * σ))).card := by
              congr 1; ext σ
              simp only [Finset.mem_filter, G, Finset.mem_univ, true_and]
              have := hiff (τ⁻¹ * σ)
              simp only [mul_inv_cancel_left] at this
              exact this.symm
      _ = (G.filter (fun σ => S ∈ A σ)).card := by
              refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
              · intro σ hσ
                simp only [Finset.mem_filter, G, Finset.mem_univ, true_and] at hσ ⊢
                exact hσ
              · intro σ₁ _ σ₂ _ heq
                exact mul_left_cancel heq
              · intro σ hσ
                refine ⟨τ * σ, ?_, by simp⟩
                simp only [Finset.mem_filter, G, Finset.mem_univ, true_and] at hσ ⊢
                simpa using hσ
  -- Double-count `∑ T ∈ U, |{σ | T ∈ A σ}| = ∑ σ ∈ G, |A σ|`:
  have hdouble : U.card * (G.filter (fun σ => S ∈ A σ)).card = G.card * B₀.card := by
    calc
      U.card * (G.filter (fun σ => S ∈ A σ)).card
          = ∑ _T ∈ U, (G.filter (fun σ => S ∈ A σ)).card := by simp
      _ = ∑ T ∈ U, (G.filter (fun σ => T ∈ A σ)).card := by
            refine Finset.sum_congr rfl fun T hT => (hfiber_eq T hT).symm
      _ = ∑ T ∈ U, ∑ σ ∈ G, (if T ∈ A σ then 1 else 0) := by
            refine Finset.sum_congr rfl fun T _ => by rw [Finset.card_filter]
      _ = ∑ σ ∈ G, ∑ T ∈ U, (if T ∈ A σ then 1 else 0) := Finset.sum_comm
      _ = ∑ σ ∈ G, (A σ).card := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hsub : A σ ⊆ U := Finset.filter_subset _ _
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      _ = ∑ _σ ∈ G, B₀.card := Finset.sum_congr rfl fun σ _ => hA_card σ
      _ = G.card * B₀.card := by simp
  -- Bound `U.card = n.choose (2 * j + 1) ≤ (n + 1) * 2 ^ (n / 2) * B₀.card`:
  have hU_card : U.card = n.choose (2 * j + 1) := by
    simp [U, Finset.card_powersetCard]
  have hB₀_ge : ((n - 1) / 2).choose j ≤ B₀.card := card_baseAccepted_ge n hn j hj
  have hratio_bound : U.card ≤ ((n + 1) * 2 ^ (n / 2)) * B₀.card := by
    rw [hU_card]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · -- Even `n = 2 * m` (`m ≥ 1` since `n ≥ 1`):
      have hm1 : 1 ≤ m := by omega
      obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
      have ha_eq : (2 * (a + 1) - 1) / 2 = a := by omega
      have hn2_eq : 2 * (a + 1) / 2 = a + 1 := by omega
      rw [ha_eq] at hB₀_ge
      rw [hn2_eq]
      have hja : j ≤ a := by omega
      -- Relate `(2a + 2).choose (2j + 1)` to `(2a).choose (2j)`:
      have hstep1 : (2 * (a + 1)).choose (2 * j + 1) * (2 * j + 1) =
          (2 * (a + 1)) * (2 * a + 1).choose (2 * j) := by
        simpa [Nat.mul_add, Nat.add_assoc] using
          (add_one_mul_choose (2 * a + 1) (2 * j)).symm
      have hstep2 : (2 * a + 1).choose (2 * j) * (2 * a + 1 - 2 * j) =
          (2 * a + 1) * (2 * a).choose (2 * j) :=
        choose_mul_sub_eq (2 * a) (2 * j)
      have hdenom_ge : 2 * a + 1 ≤ (2 * j + 1) * (2 * a + 1 - 2 * j) := by
        have hsub : 2 * a + 1 - 2 * j = (2 * a - 2 * j) + 1 := by omega
        rw [hsub]
        have : (2 * j + 1) * ((2 * a - 2 * j) + 1) =
            2 * j * (2 * a - 2 * j) + (2 * j + (2 * a - 2 * j) + 1) := by ring
        omega
      have hchoose_le : (2 * (a + 1)).choose (2 * j + 1) ≤ (2 * (a + 1)) * (2 * a).choose (2 * j) := by
        have hpos : 0 < (2 * j + 1) * (2 * a + 1 - 2 * j) := by omega
        apply Nat.le_of_mul_le_mul_right _ hpos
        calc
          (2 * (a + 1)).choose (2 * j + 1) * ((2 * j + 1) * (2 * a + 1 - 2 * j))
              = ((2 * (a + 1)).choose (2 * j + 1) * (2 * j + 1)) * (2 * a + 1 - 2 * j) := by ring
          _ = (2 * (a + 1)) * ((2 * a + 1).choose (2 * j) * (2 * a + 1 - 2 * j)) := by
                rw [hstep1]; ring
          _ = (2 * (a + 1)) * (2 * a).choose (2 * j) * (2 * a + 1) := by rw [hstep2]; ring
          _ ≤ (2 * (a + 1)) * (2 * a).choose (2 * j) * ((2 * j + 1) * (2 * a + 1 - 2 * j)) :=
                Nat.mul_le_mul_left _ hdenom_ge
      calc
        (2 * (a + 1)).choose (2 * j + 1)
            ≤ (2 * (a + 1)) * (2 * a).choose (2 * j) := hchoose_le
        _ ≤ (2 * (a + 1)) * (2 ^ a * a.choose j) :=
              Nat.mul_le_mul_left _ (choose_two_mul_le a j hja)
        _ ≤ (2 * (a + 1) + 1) * (2 ^ (a + 1) * B₀.card) := by
              apply Nat.mul_le_mul (by omega)
              calc
                2 ^ a * a.choose j ≤ 2 ^ (a + 1) * a.choose j :=
                  Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)
                _ ≤ 2 ^ (a + 1) * B₀.card := Nat.mul_le_mul_left _ hB₀_ge
        _ = ((2 * (a + 1) + 1) * 2 ^ (a + 1)) * B₀.card := by ring
    · -- Odd `n = 2 * m + 1`:
      have ha_eq : (2 * m + 1 - 1) / 2 = m := by omega
      have hn2_eq : (2 * m + 1) / 2 = m := by omega
      rw [ha_eq] at hB₀_ge
      rw [hn2_eq]
      have hjm : j ≤ m := by omega
      have hstep1 : (2 * m + 1).choose (2 * j + 1) * (2 * j + 1) =
          (2 * m + 1) * (2 * m).choose (2 * j) := by
        simpa [Nat.add_assoc] using (add_one_mul_choose (2 * m) (2 * j)).symm
      have hchoose_le : (2 * m + 1).choose (2 * j + 1) ≤ (2 * m + 1) * (2 * m).choose (2 * j) := by
        calc
          (2 * m + 1).choose (2 * j + 1)
              ≤ (2 * m + 1).choose (2 * j + 1) * (2 * j + 1) :=
                Nat.le_mul_of_pos_right _ (by omega)
          _ = (2 * m + 1) * (2 * m).choose (2 * j) := hstep1
      calc
        (2 * m + 1).choose (2 * j + 1)
            ≤ (2 * m + 1) * (2 * m).choose (2 * j) := hchoose_le
        _ ≤ (2 * m + 1) * (2 ^ m * m.choose j) :=
              Nat.mul_le_mul_left _ (choose_two_mul_le m j hjm)
        _ ≤ (2 * m + 1 + 1) * (2 ^ m * B₀.card) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hB₀_ge)
        _ = ((2 * m + 1 + 1) * 2 ^ m) * B₀.card := by ring
  have hU_pos : 0 < U.card := by
    rw [hU_card]
    exact Nat.choose_pos hj
  have hmul :
      G.card * U.card ≤ (((n + 1) * 2 ^ (n / 2)) * (G.filter (fun σ => S ∈ A σ)).card) * U.card := by
    have hB₀_pos : 0 < B₀.card := by
      have : 0 < ((n - 1) / 2).choose j := Nat.choose_pos (by omega)
      omega
    -- From `U.card * fiber = G.card * B₀.card` and `U.card ≤ M * B₀.card`, multiply by `B₀.card`:
    apply Nat.le_of_mul_le_mul_right _ hB₀_pos
    calc
      G.card * U.card * B₀.card
          = (G.card * B₀.card) * U.card := by ring
      _ = (U.card * (G.filter (fun σ => S ∈ A σ)).card) * U.card := by rw [← hdouble]
      _ ≤ (((n + 1) * 2 ^ (n / 2)) * B₀.card) * ((G.filter (fun σ => S ∈ A σ)).card * U.card) := by
            have : (U.card * (G.filter (fun σ => S ∈ A σ)).card) * U.card =
                U.card * ((G.filter (fun σ => S ∈ A σ)).card * U.card) := by ring
            rw [this]
            exact Nat.mul_le_mul_right _ hratio_bound
      _ = (((n + 1) * 2 ^ (n / 2)) * (G.filter (fun σ => S ∈ A σ)).card) * U.card * B₀.card := by
            ring
  exact Nat.le_of_mul_le_mul_right hmul hU_pos

/-- Complete proof of the `Σ_3^3` upper bound: top fan-in `≤ (n + 1)^3 · 2^{⌊n / 2⌋}`,
with at most `2n` clauses per `3`-CNF. -/
theorem innerProduct_sigma3_three_upper_proof (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : Sigma3Circuit n,
      C.IsSigma3K 3 ∧ C.ComputesIP n ∧ (∀ F ∈ C, F.card ≤ 2 * n) ∧
      C.length ≤ (n + 1) ^ 3 * 2 ^ (n / 2) := by
  let G : Finset (Equiv.Perm (Fin n)) := Finset.univ
  have hG : G.Nonempty := ⟨1, Finset.mem_univ 1⟩
  let M := (n + 1) * 2 ^ (n / 2)
  have hM : 1 ≤ M := by
    dsimp [M]
    have : 1 ≤ 2 ^ (n / 2) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  -- For each `j ≤ (n - 1) / 2`, cover `U_j = powersetCard (2 * j + 1) univ`:
  have hslice : ∀ j : Fin ((n - 1) / 2 + 1),
      ∃ L : List (Equiv.Perm (Fin n)),
        L.length ≤ (n + 1) * M ∧
        ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * j.1 + 1),
          ∃ σ ∈ L, BaseAccepts n hn (S.map σ.symm.toEmbedding) := by
    intro j
    have hj : 2 * j.1 + 1 ≤ n := by have := j.2; omega
    let U := (Finset.univ : Finset (Fin n)).powersetCard (2 * j.1 + 1)
    let A : Equiv.Perm (Fin n) → Finset (Finset (Fin n)) :=
      fun σ => U.filter (fun S => BaseAccepts n hn (S.map σ.symm.toEmbedding))
    have hU_lt : U.card < 2 ^ (n + 1) := by
      have hsub : U ⊆ (Finset.univ : Finset (Fin n)).powerset := by
        intro S hS
        exact Finset.mem_powerset.mpr (Finset.subset_univ S)
      calc
        U.card ≤ ((Finset.univ : Finset (Fin n)).powerset).card := Finset.card_le_card hsub
        _ = 2 ^ n := by simp
        _ < 2 ^ (n + 1) := by
              have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
              rw [pow_succ]; omega
    obtain ⟨L, _, hlen, hcov⟩ :=
      greedy_cover_of_card_lt_two_pow G hG A M (n + 1) hM U hU_lt
        (perm_hit_fraction n hn j.1 hj)
    refine ⟨L, hlen, fun S hS => ?_⟩
    obtain ⟨σ, hσL, hSA⟩ := hcov S hS
    exact ⟨σ, hσL, (Finset.mem_filter.mp hSA).2⟩
  choose Lf hLf_len hLf_cov using hslice
  let allPerms : List (Equiv.Perm (Fin n)) :=
    (List.finRange ((n - 1) / 2 + 1)).flatMap Lf
  let C : Sigma3Circuit n := allPerms.map (templateCNF n hn)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro F hF
    rcases List.mem_map.mp hF with ⟨σ, _, rfl⟩
    exact templateCNF_isKCNF n hn σ
  · intro z
    unfold Sigma3Circuit.eval
    cases hip : innerProduct n z
    · -- `innerProduct n z = false`: every `F ∈ C` evaluates to `false` by consistency!
      rw [Bool.eq_false_iff]
      intro hany
      rcases List.any_eq_true.mp hany with ⟨F, hFC, heval⟩
      rcases List.mem_map.mp hFC with ⟨σ, _, rfl⟩
      have htrue := templateCNF_consistent n hn σ z heval
      rw [hip] at htrue
      cases htrue
    · -- `innerProduct n z = true`: `(prodSet z).card` is odd, say `2 * j + 1 ≤ n`:
      have hodd : (prodSet z).card % 2 = 1 := (innerProduct_eq_true_iff z).mp hip
      have hle_n : (prodSet z).card ≤ n := by
        calc
          (prodSet z).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      let j_val := (prodSet z).card / 2
      have hcard_eq : (prodSet z).card = 2 * j_val + 1 := by dsimp [j_val]; omega
      let j : Fin ((n - 1) / 2 + 1) := ⟨j_val, by omega⟩
      have hmemU : prodSet z ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * j.1 + 1) := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, hcard_eq⟩
      obtain ⟨σ, hσL, hacc⟩ := hLf_cov j (prodSet z) hmemU
      rw [List.any_eq_true]
      refine ⟨templateCNF n hn σ, ?_, (templateCNF_eval_iff n hn σ z).mpr hacc⟩
      apply List.mem_map.mpr
      refine ⟨σ, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hσL⟩, rfl⟩
  · intro F hF
    rcases List.mem_map.mp hF with ⟨σ, _, rfl⟩
    exact templateCNF_card_le n hn σ
  · dsimp [C, allPerms]
    rw [List.length_map, List.length_flatMap]
    have hmap_sum : ∀ (ls : List (Fin ((n - 1) / 2 + 1)))
        (f : Fin ((n - 1) / 2 + 1) → ℕ) (B : ℕ),
        (∀ x ∈ ls, f x ≤ B) → (ls.map f).sum ≤ ls.length * B := by
      intro ls f B
      induction ls with
      | nil => intro _; simp
      | cons x xs ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hx : f x ≤ B := h x List.mem_cons_self
        have hxs : (xs.map f).sum ≤ xs.length * B := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
        omega
    have hsum_le :
        ((List.finRange ((n - 1) / 2 + 1)).map (fun j => (Lf j).length)).sum ≤
          ((n - 1) / 2 + 1) * ((n + 1) * M) := by
      have := hmap_sum (List.finRange ((n - 1) / 2 + 1)) (fun j => (Lf j).length) ((n + 1) * M)
        (fun j _ => hLf_len j)
      simpa [List.length_finRange] using this
    have hslots : (n - 1) / 2 + 1 ≤ n + 1 := by omega
    calc
      ((List.finRange ((n - 1) / 2 + 1)).map (fun j => (Lf j).length)).sum
          ≤ ((n - 1) / 2 + 1) * ((n + 1) * M) := hsum_le
      _ ≤ (n + 1) * ((n + 1) * M) := Nat.mul_le_mul_right _ hslots
      _ = (n + 1) ^ 3 * 2 ^ (n / 2) := by dsimp [M]; ring

end CircuitConstruction

end TruthMines.Complexity.DepthThreeInnerProductCircuits
