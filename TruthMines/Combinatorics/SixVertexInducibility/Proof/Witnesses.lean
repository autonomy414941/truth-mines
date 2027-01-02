module

public import TruthMines.Combinatorics.SixVertexInducibility.Statement
import TruthMines.Combinatorics.SixVertexInducibility.Proof.GraphonSampling
public import Mathlib.Tactic.NormNum

/-!
# Explicit Rational Step-Graphon Witness for Six-Vertex Graph `F_{33}` (`graph33`)

Constructs and certifies in pure-kernel Lean 4 a 9-part rational step-graphon witness
(one-level unrolling of a 4-part twin-bipartite + clique + fractional-pendant core with
proportions `[1877, 1877, 2458, 3054, 138, 138, 181, 225, 52] / 10000` and rational pendant
density `60 / 109`) for the 6-vertex graph `graph33` (`F_{33}`, edges
`{0/1, 0/2, 0/4, 0/5, 1/2, 1/5}` with isolated vertex `3`), proving:

`5155751507298798888562965585388193007 / 67871664982572168406250000000000000000 ≤ inducibility graph33`

(`≈ 0.075963238983789`), strictly improving both the lower bound `0.0688329004` of
Bodnár, Gao, León, Liu, Pikhurko, and Sun (`arXiv:2606.00290v4`, Table 3, Nov 2026) and
the lower bound `0.0757017270` of Bo Zhang (`hexagon:2612.00672v2`, Table 1, Dec 2026),
within `1.89 × 10⁻⁶` of the numerical `N = 8` flag-algebra SDP upper bound `0.0759651323`.
-/


set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Combinatorics.SixVertexInducibility

/-- Fast O(1) lookup function on `Fin 6`. -/
def fun6 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) (i : Fin 6) : α :=
  match i.val with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | _ => x5

def checkInv6 (g f : Fin 6 → Fin 6) : Bool :=
  g (f 0) == 0 && g (f 1) == 1 && g (f 2) == 2 &&
  g (f 3) == 3 && g (f 4) == 4 && g (f 5) == 5

lemma leftInv_of_checkInv6 {f g : Fin 6 → Fin 6} (h : checkInv6 g f = true) :
    Function.LeftInverse g f := by
  simp only [checkInv6, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  intro i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5

/-- Builds an `Equiv.Perm (Fin 6)` with flat O(1) forward evaluation and `rfl`-checked inverses. -/
def mkPerm6 (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Fin 6)
    (hl : checkInv6 (fun6 b0 b1 b2 b3 b4 b5) (fun6 a0 a1 a2 a3 a4 a5) = true)
    (hr : checkInv6 (fun6 a0 a1 a2 a3 a4 a5) (fun6 b0 b1 b2 b3 b4 b5) = true) :
    Equiv.Perm (Fin 6) where
  toFun := fun6 a0 a1 a2 a3 a4 a5
  invFun := fun6 b0 b1 b2 b3 b4 b5
  left_inv := leftInv_of_checkInv6 hl
  right_inv := leftInv_of_checkInv6 hr

private def isMono6 {m : ℕ} (f : Fin 6 → Fin m) : Bool :=
  decide (f 0 ≤ f 1 ∧ f 1 ≤ f 2 ∧ f 2 ≤ f 3 ∧ f 3 ≤ f 4 ∧ f 4 ≤ f 5)

private lemma monotone_of_isMono6 {m : ℕ} {f : Fin 6 → Fin m} (h : isMono6 f = true) :
    Monotone f := by
  simp only [isMono6, decide_eq_true_eq] at h
  rcases h with ⟨h01, h12, h23, h34, h45⟩
  have step : ∀ k : ℕ, (hk : k + 1 < 6) → f ⟨k, by omega⟩ ≤ f ⟨k + 1, hk⟩ := by
    intro k hk
    match k with
    | 0 => exact h01
    | 1 => exact h12
    | 2 => exact h23
    | 3 => exact h34
    | 4 => exact h45
  intro i j hij
  have hij' : i.val ≤ j.val := Fin.le_def.mp hij
  have hi : i.val < 6 := i.isLt
  have hj : j.val < 6 := j.isLt
  have hval : ∀ d : ℕ, ∀ a : ℕ, (had : a + d < 6) → f ⟨a, by omega⟩ ≤ f ⟨a + d, had⟩ := by
    intro d
    induction d with
    | zero => intro a had; exact le_rfl
    | succ d ih =>
      intro a had
      exact (ih a (by omega)).trans (step (a + d) (by omega))
  have h1 := hval (j.val - i.val) i.val (by omega)
  have heq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 6) = j := Fin.ext (by dsimp only; omega)
  have h2 : f ⟨i.val, by omega⟩ ≤ f j := heq ▸ h1
  have heq0 : (⟨i.val, by omega⟩ : Fin 6) = i := Fin.ext rfl
  rwa [heq0] at h2

private def isStrictMonoNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictMonoNat (y :: rest)

private lemma forall_gt_of_isStrictMonoNat :
    ∀ {x : ℕ} {xs : List ℕ}, isStrictMonoNat (x :: xs) = true → ∀ z ∈ xs, x < z
  | _, [], _, z, hz => by cases hz
  | x, y :: rest, h, z, hz => by
    simp only [isStrictMonoNat, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hz with rfl | hrest
    · exact h.1
    · exact lt_trans h.1 (forall_gt_of_isStrictMonoNat h.2 z hrest)

private lemma nodup_of_isStrictMonoNat :
    ∀ {l : List ℕ}, isStrictMonoNat l = true → l.Nodup
  | [], _ => List.Pairwise.nil
  | [x], _ => List.nodup_singleton x
  | x :: y :: rest, h => by
    have hall := forall_gt_of_isStrictMonoNat h
    simp only [isStrictMonoNat, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.nodup_cons]
    refine ⟨fun hmem => lt_irrefl x (hall x hmem), nodup_of_isStrictMonoNat h.2⟩

private def packPart6 {m : ℕ} (f : Fin 6 → Fin m) : ℕ :=
  (((((f 0).val * 10 + (f 1).val) * 10 + (f 2).val) * 10 + (f 3).val) * 10 + (f 4).val) * 10 +
    (f 5).val

private def packBits (l : List Bool) : ℕ :=
  l.foldl (fun acc b => acc * 2 + if b then 1 else 0) 0

private lemma prod_fin6 (g : Fin 6 → ℕ) :
    ∏ j : Fin 6, g j = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
  change g 0 * (g 1 * (g 2 * (g 3 * (g 4 * g 5)))) = g 0 * g 1 * g 2 * g 3 * g 4 * g 5
  ring

private lemma prod_fin9 (g : Fin 9 → ℕ) :
    ∏ j : Fin 9, g j = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 8 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_one]
  change g 0 * (g 1 * (g 2 * (g 3 * (g 4 * (g 5 * (g 6 * (g 7 * g 8))))))) =
    g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 8
  ring

private lemma sum_fin9 (g : Fin 9 → ℕ) :
    ∑ j : Fin 9, g j = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + g 8))))))) =
    g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8
  omega

private def countEq6 {m : ℕ} (f : Fin 6 → Fin m) (c : Fin m) : ℕ :=
  (if f 0 == c then 1 else 0) + (if f 1 == c then 1 else 0) + (if f 2 == c then 1 else 0) +
  (if f 3 == c then 1 else 0) + (if f 4 == c then 1 else 0) + (if f 5 == c then 1 else 0)

private lemma card_filter_eq_countEq6 {m : ℕ} (f : Fin 6 → Fin m) (c : Fin m) :
    (Finset.univ.filter (fun x : Fin 6 => f x = c)).card = countEq6 f c := by
  rw [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change (if f 0 = c then 1 else 0) + ((if f 1 = c then 1 else 0) +
    ((if f 2 = c then 1 else 0) + ((if f 3 = c then 1 else 0) +
    ((if f 4 = c then 1 else 0) + (if f 5 = c then 1 else 0))))) = countEq6 f c
  unfold countEq6
  have h : ∀ (x : Fin 6), (if (f x == c) = true then 1 else 0) = if f x = c then 1 else 0 := by
    intro x; by_cases hx : f x = c <;> simp [hx]
  simp only [h]
  omega

private def fastStabUpper9 (f : Fin 6 → Fin 9) : ℕ :=
  let g (c : Fin 9) := Nat.factorial (countEq6 f c)
  g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 * g 7 * g 8

private lemma stabUpper_eq_fastStabUpper9 (f : Fin 6 → Fin 9) :
    stabUpper f = fastStabUpper9 f := by
  unfold stabUpper fastStabUpper9
  rw [prod_fin9]
  simp only [card_filter_eq_countEq6]

private def fastWitnessWeightSum9 (a : Fin 9 → ℕ) (p : Fin 9 → Fin 9 → ℕ) (Q : ℕ)
    (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (blocks : List ((Fin 6 → Fin 9) × List (Equiv.Perm (Fin 6)))) : ℕ :=
  (blocks.map (fun b =>
    (720 / fastStabUpper9 b.1) *
      (a (b.1 0) * a (b.1 1) * a (b.1 2) * a (b.1 3) * a (b.1 4) * a (b.1 5)) *
      (b.2.map (fun σ => edgeWtList p Q H σ b.1)).sum)).sum

private lemma witnessWeightSum_eq_fast9 (a : Fin 9 → ℕ) (p : Fin 9 → Fin 9 → ℕ) (Q : ℕ)
    (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (blocks : List ((Fin 6 → Fin 9) × List (Equiv.Perm (Fin 6)))) :
    witnessWeightSum a p Q H blocks = fastWitnessWeightSum9 a p Q H blocks := by
  unfold witnessWeightSum fastWitnessWeightSum9 multCoeff
  congr 1
  refine List.map_congr_left (fun b _ => ?_)
  rw [stabUpper_eq_fastStabUpper9, prod_fin6]

/-- Nine-part rational vertex weights `[1877, 1877, 2458, 3054, 138, 138, 181, 225, 52]`
(total `10,000`) for `graph33` (`F_{33}`). -/
def a33 (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 1877
  | 1 => 1877
  | 2 => 2458
  | 3 => 3054
  | 4 => 138
  | 5 => 138
  | 6 => 181
  | 7 => 225
  | _ => 52

/-- Symmetric rational edge-density numerator matrix `p33` over denominator `Q = 109`
for `graph33` (`F_{33}`). -/
def p33 (i j : Fin 9) : ℕ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 | 2, 2 => 109
  | 2, 3 | 3, 2 => 60
  | 4, 5 | 5, 4 | 4, 6 | 6, 4 | 5, 6 | 6, 5 | 6, 6 => 109
  | 6, 7 | 7, 6 => 60
  | _, _ => 0

def perm33_0 : Equiv.Perm (Fin 6) := mkPerm6 2 5 1 0 3 4 3 2 0 4 5 1 rfl rfl
def perm33_1 : Equiv.Perm (Fin 6) := mkPerm6 2 5 1 0 4 3 3 2 0 5 4 1 rfl rfl
def perm33_2 : Equiv.Perm (Fin 6) := mkPerm6 2 5 0 1 3 4 2 3 0 4 5 1 rfl rfl
def perm33_3 : Equiv.Perm (Fin 6) := mkPerm6 2 5 0 1 4 3 2 3 0 5 4 1 rfl rfl
def perm33_4 : Equiv.Perm (Fin 6) := mkPerm6 1 2 5 0 3 4 3 0 1 4 5 2 rfl rfl
def perm33_5 : Equiv.Perm (Fin 6) := mkPerm6 1 2 5 0 4 3 3 0 1 5 4 2 rfl rfl
def perm33_6 : Equiv.Perm (Fin 6) := mkPerm6 2 1 0 3 4 5 2 1 0 3 4 5 rfl rfl
def perm33_7 : Equiv.Perm (Fin 6) := mkPerm6 2 1 0 4 3 5 2 1 0 4 3 5 rfl rfl
def perm33_8 : Equiv.Perm (Fin 6) := mkPerm6 2 1 0 3 5 4 2 1 0 3 5 4 rfl rfl
def perm33_9 : Equiv.Perm (Fin 6) := mkPerm6 2 1 0 4 5 3 2 1 0 5 3 4 rfl rfl
def perm33_10 : Equiv.Perm (Fin 6) := mkPerm6 2 0 1 3 4 5 1 2 0 3 4 5 rfl rfl
def perm33_11 : Equiv.Perm (Fin 6) := mkPerm6 2 0 1 3 5 4 1 2 0 3 5 4 rfl rfl
def perm33_12 : Equiv.Perm (Fin 6) := mkPerm6 2 1 0 5 3 4 2 1 0 4 5 3 rfl rfl
def perm33_13 : Equiv.Perm (Fin 6) := mkPerm6 2 1 0 5 4 3 2 1 0 5 4 3 rfl rfl
def perm33_14 : Equiv.Perm (Fin 6) := mkPerm6 2 0 1 4 3 5 1 2 0 4 3 5 rfl rfl
def perm33_15 : Equiv.Perm (Fin 6) := mkPerm6 2 0 1 5 3 4 1 2 0 4 5 3 rfl rfl
def perm33_16 : Equiv.Perm (Fin 6) := mkPerm6 2 0 1 4 5 3 1 2 0 5 3 4 rfl rfl
def perm33_17 : Equiv.Perm (Fin 6) := mkPerm6 2 0 1 5 4 3 1 2 0 5 4 3 rfl rfl
def perm33_18 : Equiv.Perm (Fin 6) := mkPerm6 3 2 5 1 0 4 4 3 1 0 5 2 rfl rfl
def perm33_19 : Equiv.Perm (Fin 6) := mkPerm6 3 2 5 0 1 4 3 4 1 0 5 2 rfl rfl
def perm33_20 : Equiv.Perm (Fin 6) := mkPerm6 3 1 2 5 0 4 4 1 2 0 5 3 rfl rfl
def perm33_21 : Equiv.Perm (Fin 6) := mkPerm6 3 2 1 0 4 5 3 2 1 0 4 5 rfl rfl
def perm33_22 : Equiv.Perm (Fin 6) := mkPerm6 3 2 1 0 5 4 3 2 1 0 5 4 rfl rfl
def perm33_23 : Equiv.Perm (Fin 6) := mkPerm6 3 2 0 1 4 5 2 3 1 0 4 5 rfl rfl
def perm33_24 : Equiv.Perm (Fin 6) := mkPerm6 3 2 0 1 5 4 2 3 1 0 5 4 rfl rfl
def perm33_25 : Equiv.Perm (Fin 6) := mkPerm6 3 1 2 0 4 5 3 1 2 0 4 5 rfl rfl
def perm33_26 : Equiv.Perm (Fin 6) := mkPerm6 3 1 0 2 4 5 2 1 3 0 4 5 rfl rfl
def perm33_27 : Equiv.Perm (Fin 6) := mkPerm6 3 1 2 0 5 4 3 1 2 0 5 4 rfl rfl
def perm33_28 : Equiv.Perm (Fin 6) := mkPerm6 3 1 0 2 5 4 2 1 3 0 5 4 rfl rfl
def perm33_29 : Equiv.Perm (Fin 6) := mkPerm6 3 0 2 1 4 5 1 3 2 0 4 5 rfl rfl
def perm33_30 : Equiv.Perm (Fin 6) := mkPerm6 3 0 2 1 5 4 1 3 2 0 5 4 rfl rfl
def perm33_31 : Equiv.Perm (Fin 6) := mkPerm6 3 0 1 2 4 5 1 2 3 0 4 5 rfl rfl
def perm33_32 : Equiv.Perm (Fin 6) := mkPerm6 3 0 1 2 5 4 1 2 3 0 5 4 rfl rfl
def perm33_33 : Equiv.Perm (Fin 6) := mkPerm6 3 1 0 4 2 5 2 1 4 0 3 5 rfl rfl
def perm33_34 : Equiv.Perm (Fin 6) := mkPerm6 3 0 1 4 2 5 1 2 4 0 3 5 rfl rfl
def perm33_35 : Equiv.Perm (Fin 6) := mkPerm6 1 2 0 3 4 5 2 0 1 3 4 5 rfl rfl
def perm33_36 : Equiv.Perm (Fin 6) := mkPerm6 1 2 0 4 3 5 2 0 1 4 3 5 rfl rfl
def perm33_37 : Equiv.Perm (Fin 6) := mkPerm6 1 0 2 3 4 5 1 0 2 3 4 5 rfl rfl
def perm33_38 : Equiv.Perm (Fin 6) := mkPerm6 1 0 2 4 3 5 1 0 2 4 3 5 rfl rfl
def perm33_39 : Equiv.Perm (Fin 6) := mkPerm6 1 2 0 3 5 4 2 0 1 3 5 4 rfl rfl
def perm33_40 : Equiv.Perm (Fin 6) := mkPerm6 1 2 0 4 5 3 2 0 1 5 3 4 rfl rfl
def perm33_41 : Equiv.Perm (Fin 6) := mkPerm6 1 0 2 3 5 4 1 0 2 3 5 4 rfl rfl
def perm33_42 : Equiv.Perm (Fin 6) := mkPerm6 1 0 2 4 5 3 1 0 2 5 3 4 rfl rfl
def perm33_43 : Equiv.Perm (Fin 6) := mkPerm6 0 2 1 3 4 5 0 2 1 3 4 5 rfl rfl
def perm33_44 : Equiv.Perm (Fin 6) := mkPerm6 0 2 1 3 5 4 0 2 1 3 5 4 rfl rfl
def perm33_45 : Equiv.Perm (Fin 6) := mkPerm6 0 1 2 3 4 5 0 1 2 3 4 5 rfl rfl
def perm33_46 : Equiv.Perm (Fin 6) := mkPerm6 0 1 2 3 5 4 0 1 2 3 5 4 rfl rfl
def perm33_47 : Equiv.Perm (Fin 6) := mkPerm6 1 2 0 5 3 4 2 0 1 4 5 3 rfl rfl
def perm33_48 : Equiv.Perm (Fin 6) := mkPerm6 1 2 0 5 4 3 2 0 1 5 4 3 rfl rfl
def perm33_49 : Equiv.Perm (Fin 6) := mkPerm6 1 0 2 5 3 4 1 0 2 4 5 3 rfl rfl
def perm33_50 : Equiv.Perm (Fin 6) := mkPerm6 1 0 2 5 4 3 1 0 2 5 4 3 rfl rfl
def perm33_51 : Equiv.Perm (Fin 6) := mkPerm6 0 2 1 4 3 5 0 2 1 4 3 5 rfl rfl
def perm33_52 : Equiv.Perm (Fin 6) := mkPerm6 0 2 1 5 3 4 0 2 1 4 5 3 rfl rfl
def perm33_53 : Equiv.Perm (Fin 6) := mkPerm6 0 1 2 4 3 5 0 1 2 4 3 5 rfl rfl
def perm33_54 : Equiv.Perm (Fin 6) := mkPerm6 0 1 2 5 3 4 0 1 2 4 5 3 rfl rfl
def perm33_55 : Equiv.Perm (Fin 6) := mkPerm6 0 2 1 4 5 3 0 2 1 5 3 4 rfl rfl
def perm33_56 : Equiv.Perm (Fin 6) := mkPerm6 0 2 1 5 4 3 0 2 1 5 4 3 rfl rfl
def perm33_57 : Equiv.Perm (Fin 6) := mkPerm6 0 1 2 4 5 3 0 1 2 5 3 4 rfl rfl
def perm33_58 : Equiv.Perm (Fin 6) := mkPerm6 0 1 2 5 4 3 0 1 2 5 4 3 rfl rfl
def perm33_59 : Equiv.Perm (Fin 6) := mkPerm6 1 0 3 4 2 5 1 0 4 2 3 5 rfl rfl
def perm33_60 : Equiv.Perm (Fin 6) := mkPerm6 1 0 4 3 2 5 1 0 4 3 2 5 rfl rfl
def perm33_61 : Equiv.Perm (Fin 6) := mkPerm6 1 0 3 2 4 5 1 0 3 2 4 5 rfl rfl
def perm33_62 : Equiv.Perm (Fin 6) := mkPerm6 1 0 4 2 3 5 1 0 3 4 2 5 rfl rfl
def perm33_63 : Equiv.Perm (Fin 6) := mkPerm6 1 0 3 2 5 4 1 0 3 2 5 4 rfl rfl
def perm33_64 : Equiv.Perm (Fin 6) := mkPerm6 1 0 4 2 5 3 1 0 3 5 2 4 rfl rfl
def perm33_65 : Equiv.Perm (Fin 6) := mkPerm6 0 1 3 4 2 5 0 1 4 2 3 5 rfl rfl
def perm33_66 : Equiv.Perm (Fin 6) := mkPerm6 0 1 3 2 4 5 0 1 3 2 4 5 rfl rfl
def perm33_67 : Equiv.Perm (Fin 6) := mkPerm6 0 1 3 2 5 4 0 1 3 2 5 4 rfl rfl
def perm33_68 : Equiv.Perm (Fin 6) := mkPerm6 0 1 4 3 2 5 0 1 4 3 2 5 rfl rfl
def perm33_69 : Equiv.Perm (Fin 6) := mkPerm6 0 1 4 2 3 5 0 1 3 4 2 5 rfl rfl
def perm33_70 : Equiv.Perm (Fin 6) := mkPerm6 0 1 4 2 5 3 0 1 3 5 2 4 rfl rfl

/-- Sparse 96-block monotone witness table (512 permutation entries) for `graph33` (`F_{33}`). -/
def blocks33_0 : List ((Fin 6 → Fin 9) × List (Equiv.Perm (Fin 6))) := [
  (fun6 0 0 1 2 3 3, [perm33_0, perm33_1]),
  (fun6 0 0 1 2 3 4, [perm33_1]),
  (fun6 0 0 1 2 3 5, [perm33_1]),
  (fun6 0 0 1 2 3 6, [perm33_1]),
  (fun6 0 0 1 2 3 7, [perm33_1]),
  (fun6 0 0 1 2 3 8, [perm33_1]),
  (fun6 0 0 2 2 3 3, [perm33_0, perm33_1, perm33_2, perm33_3]),
  (fun6 0 0 2 2 3 4, [perm33_1, perm33_3]),
  (fun6 0 0 2 2 3 5, [perm33_1, perm33_3]),
  (fun6 0 0 2 2 3 6, [perm33_1, perm33_3]),
  (fun6 0 0 2 2 3 7, [perm33_1, perm33_3]),
  (fun6 0 0 2 2 3 8, [perm33_1, perm33_3]),
  (fun6 0 1 1 2 3 3, [perm33_4, perm33_5]),
  (fun6 0 1 1 2 3 4, [perm33_5]),
  (fun6 0 1 1 2 3 5, [perm33_5]),
  (fun6 0 1 1 2 3 6, [perm33_5]),
  (fun6 0 1 1 2 3 7, [perm33_5]),
  (fun6 0 1 1 2 3 8, [perm33_5]),
  (fun6 0 2 2 3 3 3, [perm33_6, perm33_7, perm33_8, perm33_9, perm33_10, perm33_11, perm33_12, perm33_13, perm33_14, perm33_15, perm33_16, perm33_17]),
  (fun6 0 2 2 3 3 4, [perm33_9, perm33_13, perm33_16, perm33_17]),
  (fun6 0 2 2 3 3 5, [perm33_9, perm33_13, perm33_16, perm33_17]),
  (fun6 0 2 2 3 3 6, [perm33_9, perm33_13, perm33_16, perm33_17]),
  (fun6 0 2 2 3 3 7, [perm33_9, perm33_13, perm33_16, perm33_17]),
  (fun6 0 2 2 3 3 8, [perm33_9, perm33_13, perm33_16, perm33_17])
]

def blocks33_1 : List ((Fin 6 → Fin 9) × List (Equiv.Perm (Fin 6))) := [
  (fun6 0 4 4 5 6 7, [perm33_18]),
  (fun6 0 4 4 6 6 7, [perm33_18, perm33_19]),
  (fun6 0 4 5 5 6 7, [perm33_20]),
  (fun6 0 4 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24]),
  (fun6 0 5 5 6 6 7, [perm33_18, perm33_19]),
  (fun6 0 5 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24]),
  (fun6 0 6 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24, perm33_25, perm33_26, perm33_27, perm33_28, perm33_29, perm33_30, perm33_31, perm33_32]),
  (fun6 0 6 6 7 7 7, [perm33_33, perm33_26, perm33_28, perm33_34, perm33_31, perm33_32]),
  (fun6 1 1 2 2 3 3, [perm33_0, perm33_1, perm33_2, perm33_3]),
  (fun6 1 1 2 2 3 4, [perm33_1, perm33_3]),
  (fun6 1 1 2 2 3 5, [perm33_1, perm33_3]),
  (fun6 1 1 2 2 3 6, [perm33_1, perm33_3]),
  (fun6 1 1 2 2 3 7, [perm33_1, perm33_3]),
  (fun6 1 1 2 2 3 8, [perm33_1, perm33_3]),
  (fun6 1 2 2 3 3 3, [perm33_6, perm33_7, perm33_8, perm33_9, perm33_10, perm33_11, perm33_12, perm33_13, perm33_14, perm33_15, perm33_16, perm33_17]),
  (fun6 1 2 2 3 3 4, [perm33_9, perm33_13, perm33_16, perm33_17]),
  (fun6 1 2 2 3 3 5, [perm33_9, perm33_13, perm33_16, perm33_17]),
  (fun6 1 2 2 3 3 6, [perm33_9, perm33_13, perm33_16, perm33_17]),
  (fun6 1 2 2 3 3 7, [perm33_9, perm33_13, perm33_16, perm33_17]),
  (fun6 1 2 2 3 3 8, [perm33_9, perm33_13, perm33_16, perm33_17]),
  (fun6 1 4 4 5 6 7, [perm33_18]),
  (fun6 1 4 4 6 6 7, [perm33_18, perm33_19]),
  (fun6 1 4 5 5 6 7, [perm33_20]),
  (fun6 1 4 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24])
]

def blocks33_2 : List ((Fin 6 → Fin 9) × List (Equiv.Perm (Fin 6))) := [
  (fun6 1 5 5 6 6 7, [perm33_18, perm33_19]),
  (fun6 1 5 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24]),
  (fun6 1 6 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24, perm33_25, perm33_26, perm33_27, perm33_28, perm33_29, perm33_30, perm33_31, perm33_32]),
  (fun6 1 6 6 7 7 7, [perm33_33, perm33_26, perm33_28, perm33_34, perm33_31, perm33_32]),
  (fun6 2 2 2 3 3 3, [perm33_6, perm33_7, perm33_8, perm33_9, perm33_10, perm33_11, perm33_12, perm33_13, perm33_14, perm33_15, perm33_16, perm33_17, perm33_35, perm33_36, perm33_37, perm33_38, perm33_39, perm33_40, perm33_41, perm33_42, perm33_43, perm33_44, perm33_45, perm33_46, perm33_47, perm33_48, perm33_49, perm33_50, perm33_51, perm33_52, perm33_53, perm33_54, perm33_55, perm33_56, perm33_57, perm33_58]),
  (fun6 2 2 2 3 3 4, [perm33_9, perm33_13, perm33_16, perm33_17, perm33_40, perm33_42, perm33_48, perm33_50, perm33_55, perm33_56, perm33_57, perm33_58]),
  (fun6 2 2 2 3 3 5, [perm33_9, perm33_13, perm33_16, perm33_17, perm33_40, perm33_42, perm33_48, perm33_50, perm33_55, perm33_56, perm33_57, perm33_58]),
  (fun6 2 2 2 3 3 6, [perm33_9, perm33_13, perm33_16, perm33_17, perm33_40, perm33_42, perm33_48, perm33_50, perm33_55, perm33_56, perm33_57, perm33_58]),
  (fun6 2 2 2 3 3 7, [perm33_9, perm33_13, perm33_16, perm33_17, perm33_40, perm33_42, perm33_48, perm33_50, perm33_55, perm33_56, perm33_57, perm33_58]),
  (fun6 2 2 2 3 3 8, [perm33_9, perm33_13, perm33_16, perm33_17, perm33_40, perm33_42, perm33_48, perm33_50, perm33_55, perm33_56, perm33_57, perm33_58]),
  (fun6 2 2 3 3 3 3, [perm33_59, perm33_60, perm33_61, perm33_62, perm33_63, perm33_64, perm33_65, perm33_66, perm33_67, perm33_37, perm33_38, perm33_41, perm33_42, perm33_68, perm33_45, perm33_46, perm33_49, perm33_50, perm33_69, perm33_53, perm33_54, perm33_70, perm33_57, perm33_58]),
  (fun6 2 2 3 3 3 4, [perm33_64, perm33_42, perm33_50, perm33_70, perm33_57, perm33_58]),
  (fun6 2 2 3 3 3 5, [perm33_64, perm33_42, perm33_50, perm33_70, perm33_57, perm33_58]),
  (fun6 2 2 3 3 3 6, [perm33_64, perm33_42, perm33_50, perm33_70, perm33_57, perm33_58]),
  (fun6 2 2 3 3 3 7, [perm33_64, perm33_42, perm33_50, perm33_70, perm33_57, perm33_58]),
  (fun6 2 2 3 3 3 8, [perm33_64, perm33_42, perm33_50, perm33_70, perm33_57, perm33_58]),
  (fun6 2 4 4 5 6 7, [perm33_18]),
  (fun6 2 4 4 6 6 7, [perm33_18, perm33_19]),
  (fun6 2 4 5 5 6 7, [perm33_20]),
  (fun6 2 4 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24]),
  (fun6 2 5 5 6 6 7, [perm33_18, perm33_19]),
  (fun6 2 5 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24]),
  (fun6 2 6 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24, perm33_25, perm33_26, perm33_27, perm33_28, perm33_29, perm33_30, perm33_31, perm33_32]),
  (fun6 2 6 6 7 7 7, [perm33_33, perm33_26, perm33_28, perm33_34, perm33_31, perm33_32])
]

def blocks33_3 : List ((Fin 6 → Fin 9) × List (Equiv.Perm (Fin 6))) := [
  (fun6 3 4 4 5 6 7, [perm33_18]),
  (fun6 3 4 4 6 6 7, [perm33_18, perm33_19]),
  (fun6 3 4 5 5 6 7, [perm33_20]),
  (fun6 3 4 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24]),
  (fun6 3 5 5 6 6 7, [perm33_18, perm33_19]),
  (fun6 3 5 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24]),
  (fun6 3 6 6 6 7 7, [perm33_21, perm33_22, perm33_23, perm33_24, perm33_25, perm33_26, perm33_27, perm33_28, perm33_29, perm33_30, perm33_31, perm33_32]),
  (fun6 3 6 6 7 7 7, [perm33_33, perm33_26, perm33_28, perm33_34, perm33_31, perm33_32]),
  (fun6 4 4 5 6 7 7, [perm33_0, perm33_1]),
  (fun6 4 4 5 6 7 8, [perm33_1]),
  (fun6 4 4 6 6 7 7, [perm33_0, perm33_1, perm33_2, perm33_3]),
  (fun6 4 4 6 6 7 8, [perm33_1, perm33_3]),
  (fun6 4 5 5 6 7 7, [perm33_4, perm33_5]),
  (fun6 4 5 5 6 7 8, [perm33_5]),
  (fun6 4 6 6 7 7 7, [perm33_6, perm33_7, perm33_8, perm33_9, perm33_10, perm33_11, perm33_12, perm33_13, perm33_14, perm33_15, perm33_16, perm33_17]),
  (fun6 4 6 6 7 7 8, [perm33_9, perm33_13, perm33_16, perm33_17]),
  (fun6 5 5 6 6 7 7, [perm33_0, perm33_1, perm33_2, perm33_3]),
  (fun6 5 5 6 6 7 8, [perm33_1, perm33_3]),
  (fun6 5 6 6 7 7 7, [perm33_6, perm33_7, perm33_8, perm33_9, perm33_10, perm33_11, perm33_12, perm33_13, perm33_14, perm33_15, perm33_16, perm33_17]),
  (fun6 5 6 6 7 7 8, [perm33_9, perm33_13, perm33_16, perm33_17]),
  (fun6 6 6 6 7 7 7, [perm33_6, perm33_7, perm33_8, perm33_9, perm33_10, perm33_11, perm33_12, perm33_13, perm33_14, perm33_15, perm33_16, perm33_17, perm33_35, perm33_36, perm33_37, perm33_38, perm33_39, perm33_40, perm33_41, perm33_42, perm33_43, perm33_44, perm33_45, perm33_46, perm33_47, perm33_48, perm33_49, perm33_50, perm33_51, perm33_52, perm33_53, perm33_54, perm33_55, perm33_56, perm33_57, perm33_58]),
  (fun6 6 6 6 7 7 8, [perm33_9, perm33_13, perm33_16, perm33_17, perm33_40, perm33_42, perm33_48, perm33_50, perm33_55, perm33_56, perm33_57, perm33_58]),
  (fun6 6 6 7 7 7 7, [perm33_59, perm33_60, perm33_61, perm33_62, perm33_63, perm33_64, perm33_65, perm33_66, perm33_67, perm33_37, perm33_38, perm33_41, perm33_42, perm33_68, perm33_45, perm33_46, perm33_49, perm33_50, perm33_69, perm33_53, perm33_54, perm33_70, perm33_57, perm33_58]),
  (fun6 6 6 7 7 7 8, [perm33_64, perm33_42, perm33_50, perm33_70, perm33_57, perm33_58])
]

def blocks33 : List ((Fin 6 → Fin 9) × List (Equiv.Perm (Fin 6))) :=
  blocks33_0 ++ blocks33_1 ++ blocks33_2 ++ blocks33_3

instance instDecidableRelGraph33 : DecidableRel graph33.Adj :=
  fun u v => inferInstanceAs (Decidable (graph33Adj u v = true))

private lemma p33_sym : ∀ i j : Fin 9, p33 i j = p33 j i := by decide

private lemma p33_le : ∀ i j : Fin 9, p33 i j ≤ 109 := by decide

private lemma blocks33_mono : ∀ b ∈ blocks33, Monotone b.1 := by
  have hall : (blocks33.all (fun b => isMono6 b.1)) = true := by decide
  intro b hb
  exact monotone_of_isMono6 (List.all_eq_true.mp hall b hb)

private lemma blocks33_fnodup : (blocks33.map Prod.fst).Nodup := by
  have hsort : isStrictMonoNat ((blocks33.map Prod.fst).map packPart6) = true := by decide
  exact List.Nodup.of_map packPart6 (nodup_of_isStrictMonoNat hsort)

private lemma blocks33_bnodup : ∀ b ∈ blocks33, (b.2.map (relabelBits graph33)).Nodup := by
  have hall : (blocks33.all (fun b =>
      isStrictMonoNat ((b.2.map (relabelBits graph33)).map packBits))) = true := by decide
  intro b hb
  exact List.Nodup.of_map packBits (nodup_of_isStrictMonoNat (List.all_eq_true.mp hall b hb))

private lemma sum_a33 : (∑ i : Fin 9, a33 i) = 10000 := by
  rw [sum_fin9]
  rfl

private lemma fastWitnessWeightSum9_append (l₁ l₂ : List ((Fin 6 → Fin 9) × List (Equiv.Perm (Fin 6)))) :
    fastWitnessWeightSum9 a33 p33 109 graph33 (l₁ ++ l₂) =
      fastWitnessWeightSum9 a33 p33 109 graph33 l₁ +
      fastWitnessWeightSum9 a33 p33 109 graph33 l₂ := by
  simp [fastWitnessWeightSum9, List.map_append, List.sum_append]

private lemma fastWitnessWeightSum_c0 :
    fastWitnessWeightSum9 a33 p33 109 graph33 blocks33_0 = 207592297200871484703032046999457783601753463054028800 := by decide

private lemma fastWitnessWeightSum_c1 :
    fastWitnessWeightSum9 a33 p33 109 graph33 blocks33_1 = 56605517781311888452820149340883558998244210067075200 := by decide

private lemma fastWitnessWeightSum_c2 :
    fastWitnessWeightSum9 a33 p33 109 graph33 blocks33_2 = 12495811958713783145216868256845680106550189610160000 := by decide

private lemma fastWitnessWeightSum_c3 :
    fastWitnessWeightSum9 a33 p33 109 graph33 blocks33_3 = 1138638605833667414685497603599439128972113120000 := by decide

private lemma fastWitnessWeightSum_blocks33 :
    fastWitnessWeightSum9 a33 p33 109 graph33 blocks33 =
      276694765579502989968483750094790622145676834844384000 := by
  unfold blocks33
  rw [fastWitnessWeightSum9_append, fastWitnessWeightSum9_append, fastWitnessWeightSum9_append,
    fastWitnessWeightSum_c0, fastWitnessWeightSum_c1, fastWitnessWeightSum_c2,
    fastWitnessWeightSum_c3]

/-- **New Pure-Kernel Lower Bound on the Inducibility of `F_{33}` (`graph33`)**:
`5155751507298798888562965585388193007 / 67871664982572168406250000000000000000 ≤ λ_{F_{33}}`
(`≈ 0.075963238983789`), strictly exceeding `0.0688329004` (Bodnár et al., `arXiv:2606.00290v4`)
and `0.0757017270` (Bo Zhang, `hexagon:2612.00672v2`). -/
public theorem graph33_inducibility_lower_bound_proof :
    (5155751507298798888562965585388193007 : ℝ) /
      67871664982572168406250000000000000000 ≤ inducibility graph33 := by
  have hmain := graphon_witness_le_inducibility graph33 (by decide : 0 < 9) a33 p33
    p33_sym 109 (by decide) p33_le blocks33 blocks33_mono blocks33_fnodup blocks33_bnodup
  rw [witnessWeightSum_eq_fast9, fastWitnessWeightSum_blocks33, sum_a33] at hmain
  refine le_trans ?_ hmain
  norm_num

/-- Explicit strict improvement over Bo Zhang's lower bound `757017271 / 10000000000`
(`> 0.0757017270`, `hexagon:2612.00672v2`, Table 1) and Bodnár et al.'s lower bound
`688329004 / 10000000000` (`arXiv:2606.00290v4`, Table 3). -/
public theorem graph33_strictly_improves_prior_bounds_proof :
    (688329004 : ℝ) / 10000000000 < (757017271 : ℝ) / 10000000000 ∧
    (757017271 : ℝ) / 10000000000 <
      (5155751507298798888562965585388193007 : ℝ) /
        67871664982572168406250000000000000000 ∧
    (757017271 : ℝ) / 10000000000 < inducibility graph33 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact lt_of_lt_of_le (by norm_num) graph33_inducibility_lower_bound_proof

end TruthMines.Combinatorics.SixVertexInducibility
