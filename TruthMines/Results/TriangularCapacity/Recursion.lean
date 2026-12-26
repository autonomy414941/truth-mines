module

public import TruthMines.Results.TriangularCapacity.Blocks
public import TruthMines.Results.TriangularCapacity.Balance
public import TruthMines.Results.TriangularCapacity.Estimate
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An inverse-linear additive error for every width

Take the largest binary vector space fitting twice, plus one letter.
For the remaining sum labels, invoke the induction hypothesis. Pad
the unused part of the original alphabet by disjoint pairs.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularCapacity

def Target (n : ℕ) : Prop :=
  ∃ r : ℝ, Full (Fin n) r ∧ (n : ℝ)/2 - 128/n ≤ r

private theorem recurse {G : Type} [Fintype G] (c : Fin 16 ↪ G)
    (large : 64 ≤ Fintype.card G)
    (ih : ∀ j ≤ Fintype.card G, Target j) (b : Fin 16 → Bool) :
    Full ↥(available c b) ((#(available c b) : ℝ)/2 - 192 / Fintype.card G) := by
  let m := #(available c b)
  have both := available_card c b
  have loss : #{i | b i = false} ≤ 16 := (card_filter_le _ _).trans_eq (by simp)
  have le : m ≤ Fintype.card G := by unfold m; omega
  have lower : (3 : ℝ) * Fintype.card G ≤ 4 * (m : ℝ) := by
    exact_mod_cast (show 3 * Fintype.card G ≤ 4 * m by unfold m; omega)
  have lg : (64 : ℝ) ≤ Fintype.card G := by exact_mod_cast large
  have qp : (0 : ℝ) < Fintype.card G := by linarith
  have mp : (0 : ℝ) < m := by linarith
  obtain ⟨r, hr, good⟩ := ih m le
  have extend : Full ↥(available c b) r := hr.equiv (Fintype.equivFinOfCardEq
    (Fintype.card_coe (available c b))).symm
  have e : (128 : ℝ) / m ≤ 192 / Fintype.card G :=
    (div_le_div_iff₀ mp qp).mpr (by linarith)
  have e' : (192 : ℝ) / Fintype.card G ≤ 3 := (div_le_iff₀ qp).mpr (by linarith)
  exact Rate.weaken extend (by change 0 ≤ (m : ℝ)/2 - _; linarith)
    ((sub_le_sub_left e _).trans good)

private theorem main_block {G : Type} [AddCommGroup G] [Fintype G]
    (char : ∀ a : G, a+a = 0) (large : 64 ≤ Fintype.card G)
    (even : 2 * (Fintype.card G / 2) = Fintype.card G)
    (ih : ∀ j ≤ Fintype.card G, Target j) :
    Full (Alpha G) ((Fintype.card G : ℝ) + 1/2 - 32 / Fintype.card G) := by
  obtain ⟨c⟩ : Nonempty (Fin 16 ↪ G) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; omega)
  have h := summed_rate (k := 15) char c even (192 / Fintype.card G) (recurse c large ih)
  have lg : (64 : ℝ) ≤ Fintype.card G := by exact_mod_cast large
  have p : 0 < (Fintype.card G : ℝ) := by linarith
  have one : 1 ≤ (Fintype.card G : ℝ) + 1/2 - 32 / Fintype.card G := by
    have := (div_le_iff₀ p).mpr (by linarith : 32 ≤ (1 : ℝ) * Fintype.card G)
    linarith
  have adj : ((↑(15 : ℕ) : ℝ)+1)/2 = 8 := by norm_num
  rw [adj] at h
  refine ungroup (A := Fin 16) (by simp) one (fun b => some (0,b))
    (by intro a b e; simpa using e) ?_
  rw [Fintype.card_fin]
  exact h.weaken (pow_nonneg (zero_le_one.trans one) _) (estimate lg)

private theorem simple (n : ℕ) : Full (Fin n) ((n / 2 : ℕ) : ℝ) := by
  have le : Fintype.card (Fin (n/2) × Bool) ≤ Fintype.card (Fin n) := by simp; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  have t : Full (Fin n) (Fintype.card (Fin (n/2))) :=
    Rate.map paired f f.injective (fun _ _ => trivial)
  simpa using t

private theorem small_or_even {n : ℕ} (h : n ≤ 256 ∨ n%2 = 0) : Target n := by
  refine ⟨_, simple n, ?_⟩
  rcases h with l|e
  · by_cases eq : n = 0
    · simp [eq]
    have p : (0 : ℝ) < n := by positivity
    have c : (n : ℝ) ≤ 2 * ((n/2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    have z : (n : ℝ) ≤ 256 := by exact_mod_cast l
    have a := (le_div_iff₀ p).mpr (by linarith : (1 : ℝ)/2 * n ≤ 128)
    linarith
  · have c : (n : ℝ) = 2 * ((n/2 : ℕ) : ℝ) := by exact_mod_cast (show n = 2*(n/2) by omega)
    linarith [show (0 : ℝ) ≤ 128 / n by positivity]

theorem rate_lower (n : ℕ) : Target n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 256 ∨ n%2 = 0
    · exact small_or_even small
    let t := Nat.log 2 (n/2)
    let G := Fin t → ZMod 2
    let q := Fintype.card G
    have cq : q = 2 ^ t := by simp [q,G,ZMod.card]
    have qle : q ≤ n/2 := cq.le.trans (Nat.pow_log_le_self 2 (by omega))
    have nle : n ≤ 4*q := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n/2)
      change n/2 < 2^(t+1) at h
      rw [pow_succ, ← cq] at h
      omega
    have char : ∀ a : G, a+a = 0 := by
      intro a
      funext i
      exact (by decide : ∀ x : ZMod 2, x+x = 0) (a i)
    have even : 2 * (q/2) = q := by
      have ht : 0 < t := by by_contra! h; rw [show t = 0 by omega, pow_zero] at cq; omega
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      rw [hu, pow_succ] at cq
      omega
    have lg : 64 ≤ q := by omega
    have h := main_block char lg even (fun j hj => ih j (lt_of_le_of_lt hj (by omega : q < n)))
    let m := (n - (2*q+1)) / 2
    have size : 2*q+1+2*m = n := by unfold m; omega
    have pad := h.add (paired (I := Fin m))
    have e : Fintype.card (Alpha G ⊕ Fin m × Bool) = n := by
      simp only [Fintype.card_sum, Alpha, Fintype.card_option, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin]
      change q*2 + 1 + m*2 = n
      omega
    refine ⟨_, pad.equiv (Fintype.equivFinOfCardEq e), ?_⟩
    rw [Fintype.card_fin]
    have total : (2 : ℝ)*q+1+2*m = n := by exact_mod_cast size
    have nq : (n : ℝ) ≤ 4*q := by exact_mod_cast nle
    have qp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have d : (32 : ℝ)/q ≤ 128/n := (div_le_div_iff₀ qp np).mpr (by linarith)
    change (n : ℝ)/2 - 128/n ≤ (q : ℝ)+1/2-32/q + m
    linarith

end TruthMines.Results.TriangularCapacity
