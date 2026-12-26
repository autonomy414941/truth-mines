module

public import TruthMines.Results.BicyclicCoinvariants.Columns

/-!
# Integral matrix iteration at finite precision
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

/-- A sufficient rectangular precision condition. -/
private def Prec (d : ℕ) (Z : Mat p s) : Prop :=
  ∀ m n : ℕ, m+n ≤ d → ∃ A B : Mat p s, Z = Y p s ^ m * A + (p : Mat p s)^n * B

private theorem prec_zero (Z : Mat p s) : Prec 0 Z := by
  intro m n h
  have : m = 0 := by omega
  exact ⟨Z, 0, by simp [this]⟩

private theorem Prec.add {k : ℕ} {A B : Mat p s} (h : Prec k A) (h' : Prec k B) :
    Prec k (A+B) := by
  intro m n hm
  obtain ⟨U, V, hu⟩ := h m n hm
  obtain ⟨W, X, hw⟩ := h' m n hm
  exact ⟨U+W, V+X, by rw [hu, hw, mul_add, mul_add]; abel⟩

private theorem Prec.left {k : ℕ} {A : Mat p s} (h : Prec k A) (Z : Mat p s) :
    Prec k (Z*A) := by
  intro m n hm
  obtain ⟨U, V, hu⟩ := h m n hm
  have hy : Commute (Y p s) Z := Algebra.commutes _ _
  refine ⟨Z * U, Z * V, ?_⟩
  rw [hu, mul_add, ← mul_assoc, ← (hy.pow_left m).eq, ← mul_assoc Z,
    ← ((Nat.cast_commute p Z).pow_left n).eq, mul_assoc, mul_assoc]

private theorem Prec.right {k : ℕ} {A : Mat p s} (h : Prec k A) (Z : Mat p s) :
    Prec k (A*Z) := by
  intro m n hm
  obtain ⟨U, V, hu⟩ := h m n hm
  exact ⟨U*Z, V*Z, by rw [hu, add_mul, mul_assoc, mul_assoc]⟩

private theorem Prec.byY {k : ℕ} {A : Mat p s} (h : Prec k A) :
    Prec (k+1) (Y p s*A) := by
  intro m n hm
  cases m with
  | zero => exact ⟨Y p s * A, 0, by simp⟩
  | succ m =>
    obtain ⟨U,V,hu⟩ := h m n (by omega)
    refine ⟨U,Y p s*V, ?_⟩
    rw [hu, mul_add, ← mul_assoc, ← pow_succ', ← mul_assoc (Y p s) _ V,
      ← ((Nat.cast_commute p (Y p s)).pow_left n).eq, mul_assoc]

private theorem Prec.byP {k : ℕ} {A : Mat p s} (h : Prec k A) :
    Prec (k+1) ((p : Mat p s)*A) := by
  intro m n hm
  cases n with
  | zero => exact ⟨0, (p : Mat p s)*A, by simp⟩
  | succ n =>
    obtain ⟨U,V,hu⟩ := h m n (by omega)
    refine ⟨(p : Mat p s)*U,V, ?_⟩
    rw [hu, mul_add, ← mul_assoc, Nat.cast_comm, mul_assoc, ← mul_assoc (p : Mat p s) _ V,
      ← pow_succ']

/-- A small matrix is a left multiple of the given constant term. -/
private def Small (T A : Mat p s) : Prop := ∃ U : Mat p s, A = U*T

private theorem Prec.gain {k : ℕ} {A B H C : Mat p s} (h : Prec k A)
    (hB : Small (Y p s * H + (p : Mat p s)*C) B) : Prec (k+1) (B*A) := by
  obtain ⟨U, rfl⟩ := hB
  rw [mul_assoc, add_mul, mul_assoc, mul_assoc]
  exact (((h.left H).byY).add (h.left C).byP).left U

private theorem Prec.gain' {k : ℕ} {A B H C : Mat p s} (h : Prec k A)
    (hB : Small (Y p s * H + (p : Mat p s)*C) B) : Prec (k+1) (A*B) := by
  obtain ⟨U, rfl⟩ := hB
  have hy : Commute (Y p s) (A*U) := Algebra.commutes _ _
  rw [← mul_assoc, mul_add, ← mul_assoc, ← hy.eq, mul_assoc, ← mul_assoc (A*U) _ C,
    ← Nat.cast_comm p (A*U), mul_assoc (p : Mat p s) (A*U) C]
  exact (((h.right U).right H).byY).add (((h.right U).right C).byP)

private theorem Prec.decrease {k : ℕ} {A : Mat p s} (h : Prec (k+1) A) :
    Prec k A := fun m n hm ↦ h m n (by omega)

private theorem pow_gain {k : ℕ} {A B H C : Mat p s} (h : Prec k (A-B))
    (hA : Small (Y p s * H + (p : Mat p s)*C) A)
    (hB : Small (Y p s * H + (p : Mat p s)*C) B) (i : ℕ) :
    Prec (k+1) (A^(i+2) - B^(i+2)) := by
  have aux (j : ℕ) (hj : Prec k (A^(j+1) - B^(j+1))) :
      Prec (k+1) (A^(j+2) - B^(j+2)) := by
    have ht : Small (Y p s * H + (p : Mat p s)*C) (B^(j+1)) := by
      obtain ⟨U, hu⟩ := hB
      exact ⟨B^j * U, by rw [pow_succ, mul_assoc, ← hu]⟩
    have eq : A^(j+2) - B^(j+2) = A*(A^(j+1)-B^(j+1)) + (A-B)*B^(j+1) := by
      rw [pow_succ', pow_succ' B (j+1), mul_sub, sub_mul]
      abel
    rw [eq]
    exact (hj.gain hA).add (h.gain' ht)
  induction i with
  | zero => exact aux 0 (by simpa using h)
  | succ i ih => exact aux (i+1) ih.decrease

variable {d : ℕ}

/-- The strict part of the divided difference at a right root. -/
def correction (E : Fin d → Mat p s) (F : Mat p s) : Mat p s :=
  ∑ i, E i * F^(i.val+1)

theorem correction_zero (E : Fin d → Mat p s) {F : Mat p s} (h : residue F = 0) :
    residue (correction E F) = 0 := by
  simp [correction, h]

private def iterate (T : Mat p s) (E : Fin d → Mat p s) : ℕ → Mat p s
  | 0 => 0
  | k+1 => T + correction E (iterate T E k) * iterate T E k

private theorem it_small (T : Mat p s) (E : Fin d → Mat p s) (k : ℕ) :
    Small T (iterate T E k) := by
  induction k with
  | zero => exact ⟨0, by simp [iterate]⟩
  | succ k ih =>
    obtain ⟨U,hu⟩ := ih
    refine ⟨1 + correction E (iterate T E k) * U, ?_⟩
    rw [iterate, add_mul, one_mul, mul_assoc, ← hu]

private theorem it_prec (H C : Mat p s) (E : Fin d → Mat p s) (k : ℕ) :
    let T := Y p s * H + (p : Mat p s)*C
    Prec k (iterate T E (k+1) - iterate T E k) := by
  intro T
  induction k with
  | zero => exact prec_zero _
  | succ k ih =>
    let A := iterate T E (k+1)
    let B := iterate T E k
    have hx : iterate T E (k+1+1) - iterate T E (k+1) =
        ∑ i, E i * (A^(i.val+2)-B^(i.val+2)) := by
      change T + correction E A * A - (T + correction E B * B) = _
      rw [add_sub_add_left_eq_sub, correction, correction, sum_mul, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [mul_assoc, mul_assoc, ← pow_succ, ← pow_succ, ← mul_sub]
    rw [hx]
    suffices e : ∀ t : Finset (Fin d), Prec (k+1)
        (∑ i ∈ t, E i * (A^(i.val+2)-B^(i.val+2))) from e _
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun m n _ ↦ ⟨0, 0, by simp⟩
    | @insert i t hit ht =>
      rw [sum_insert hit]
      exact ((pow_gain ih (it_small T E _) (it_small T E _) i.val).left (E i)).add ht

/-- Obtain a right root in the finite coefficient ring by integral
iteration. It is a left multiple of T by a matrix congruent to I. -/
theorem root_at (H C : Mat p s) (E : Fin d → Mat p s) (b n : ℕ) :
    let T := Y p s * H + (p : Mat p s)*C
    ∃ U : Mat p s, residue U = 1 ∧
      act b n ((1 - correction E (U*T)) * (U*T)) = act b n T := by
  intro T
  let k := p^b*n+n
  let B := iterate T E k
  let A := iterate T E (k+1)
  obtain ⟨V, hV⟩ := it_small T E k
  let U := 1 + correction E B * V
  have hU : residue U = 1 := by
    have hb : residue B = 0 := by
      unfold B
      rw [hV]
      simp [T]
    simp [U, correction_zero E hb]
  have hu : U*T=A := by
    unfold U A
    rw [add_mul, one_mul, mul_assoc, ← hV]
    rfl
  obtain ⟨L, R, hR⟩ := it_prec H C E (k+1) (p^b*n) n (Nat.le_succ k)
  have he : act b n (iterate T E (k+1+1) - A) = 0 := by
    unfold A T
    rw [hR, map_add, map_mul, map_mul, killed_Y, killed_p, zero_mul, zero_mul]
    exact add_zero (0 : AddMonoid.End (Short p s b n))
  change act b n (T + correction E A * A - A) = 0 at he
  refine ⟨U, hU, ?_⟩
  rw [hu, sub_mul, one_mul]
  rw [map_sub, map_add, sub_eq_zero] at he
  rw [map_sub, ← he]
  exact add_sub_cancel_right (act b n T) (act b n (correction E A * A))

end TruthMines.Results.BicyclicCoinvariants
