module

public import TruthMines.Results.CrossPolytopePacking.Codes

/-!
# Counting translates in a box

Round the scaled centers down coordinatewise and add an integer word.
A large fiber of the resulting map would contain two words so close
that even the error of at most one per coordinate leaves the centers
at distance strictly less than two.
-/

@[expose] public noncomputable section

open Finset Real
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {α β ι X : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype X]
  {s L a : ℝ} {F : X → ι → ℕ}

lemma Good.collide (h : Good s F) (f : α → X) (c : α → β)
    (hc : Fintype.card β * exp (0.10250 * Fintype.card ι) < Fintype.card α) :
    ∃ x y, x ≠ y ∧ c x = c y ∧
      ∑ i, |(F (f x) i : ℝ) - F (f y) i| ≤ 2 * 0.85172 * s * Fintype.card ι := by
  let C (b : β) := univ.filter (fun x => c x = b)
  have he : ∑ b, (#(C b) : ℝ) = Fintype.card α := by
    simpa [C] using sum_fiberwise univ c (fun _ => (1 : ℝ))
  have hl : ∃ b, exp (0.10250 * Fintype.card ι) < (#(C b) : ℝ) := by
    by_contra! h'
    have hh := sum_le_sum (s := univ) (fun b _ => h' b)
    rw [he, sum_const, card_univ, nsmul_eq_mul] at hh
    exact hc.not_ge hh
  obtain ⟨b, hb⟩ := hl
  obtain ⟨x, y, hxy, hd⟩ := h.close (fun x : C b => f x.val) (by rwa [Fintype.card_coe])
  exact ⟨x, y, fun e => hxy (Subtype.ext e),
    (mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm, hd⟩

private lemma rounded {u v : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {i j : ℕ} (h : ⌊a*u⌋₊ + i = ⌊a*v⌋₊ + j) : a * |u-v| ≤ |(i : ℝ)-j| + 1 := by
  have he : (⌊a*u⌋₊ : ℝ) + i = (⌊a*v⌋₊ : ℝ) + j := by exact_mod_cast h
  rw [← abs_of_pos ha, ← abs_mul]
  apply abs_le.mpr
  constructor
  · linarith only [he, Nat.lt_floor_add_one (a*v),
      Nat.floor_le (mul_nonneg ha.le hu), le_abs_self ((i : ℝ)-j)]
  · linarith only [he, Nat.lt_floor_add_one (a*u),
      Nat.floor_le (mul_nonneg ha.le hv), neg_le_abs ((i : ℝ)-j)]

private lemma translate (h : Good s F) (hs : 0 < s) (hn : (0 : ℝ) < Fintype.card ι)
    (C : Finset (ι → ℝ)) (hC : ∀ p ∈ C, ∀ i, 0 ≤ p i ∧ p i ≤ L)
    (hd : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 2 ≤ ∑ i, |p i - q i|)
    (ha : a = (0.85172*s+1) * Fintype.card ι) :
    (#C : ℝ) * Fintype.card X ≤
      ((⌊a*L⌋₊ : ℝ) + ⌊s^2⌋₊ + 1)^(Fintype.card ι) * exp (0.10250 * Fintype.card ι) := by
  have ha' : 0 < a := ha.symm ▸ (by positivity : 0 < (0.85172*s+1) * Fintype.card ι)
  let m := ⌊a*L⌋₊ + ⌊s^2⌋₊ + 1
  let c (z : C × X) (i : ι) : Fin m :=
    ⟨⌊a * z.1.val i⌋₊ + F z.2 i, Nat.lt_succ_of_le (Nat.add_le_add
      (Nat.floor_mono (mul_le_mul_of_nonneg_left (hC _ z.1.property i).2 ha'.le))
      (Nat.le_floor (h.bounded _ _)))⟩
  by_contra! hc
  obtain ⟨⟨p, x⟩, ⟨q, y⟩, hpq, he, hd'⟩ := h.collide Prod.snd c (by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe,
      m, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul]
    exact hc)
  have eq (i : ι) : ⌊a*p.val i⌋₊ + F x i = ⌊a*q.val i⌋₊ + F y i :=
    congrArg Fin.val (congrFun he i)
  have hne : p.val ≠ q.val := by
    intro e
    have ep : p = q := Subtype.ext e
    subst q
    exact hpq (congrArg (Prod.mk p) (h.inj (funext fun i => Nat.add_left_cancel (eq i))))
  have hb : a * 2 ≤ 2 * 0.85172 * s * Fintype.card ι + Fintype.card ι := by
    refine le_trans (mul_le_mul_of_nonneg_left (hd _ p.property _ q.property hne) ha'.le) ?_
    rw [mul_sum]
    refine le_trans (sum_le_sum (fun i _ =>
      rounded ha' (hC _ p.property i).1 (hC _ q.property i).1 (eq i))) ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact add_le_add_left hd' _
  rw [ha] at hb
  linarith

lemma box_count (h : Good s F) (hs : 0 < s) (hn : (0 : ℝ) < Fintype.card ι) (hL : 0 ≤ L)
    (C : Finset (ι → ℝ)) (hC : ∀ p ∈ C, ∀ i, 0 ≤ p i ∧ p i ≤ L)
    (hd : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 2 ≤ ∑ i, |p i - q i|) :
    (#C : ℝ) * exp (Fintype.card ι * (log s + 1.99762)) ≤
      ((0.85172*s+1) * Fintype.card ι * L + s^2 + 1)^(Fintype.card ι) *
        exp (0.10250 * Fintype.card ι) := by
  refine (mul_le_mul_of_nonneg_left h.many (by positivity : 0 ≤ (#C : ℝ))).trans
    ((translate h hs hn C hC hd rfl).trans ?_)
  gcongr <;> exact Nat.floor_le (by positivity)

end TruthMines.Results.CrossPolytopePacking
