module

public import TruthMines.Results.GraphCompleteness.Tails
public import TruthMines.Results.GraphCompleteness.Local
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform tail bound and separation of two spectral evaluations

Removing the kth component costs at most the difference of two
consecutive error bounds. Finite images use only boundedly many
components. By contrast, every finite palette on the whole tail must
pay for three colours, since otherwise it colours all remaining shift
graphs from the same finite set of profiles.
-/

@[expose] public noncomputable section

open TruthMines.Core.Combinatorics.GraphSpectrum Finset
open scoped Classical

namespace TruthMines.Results.GraphCompleteness

def err (n : ℕ) : ℝ := 3 / (n+1 : ℝ)

variable {m n : ℕ} {F : Graph → ℝ}

theorem err_pos (n : ℕ) : 0 < err n := by unfold err; positivity

theorem err_anti (mn : m ≤ n) : err n ≤ err m :=
  div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add_left (Nat.cast_le.mpr mn) _)

theorem err_small {ε : ℝ} (p : 0 < ε) : ∃ n, err n < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / ε)
  exact ⟨n, (div_lt_iff₀ (by positivity : (0 : ℝ) < n+1)).mpr
    (by linarith [(div_lt_iff₀ p).mp hn])⟩

private theorem err_step (k : ℕ) {z : ℝ} (h : z ≤ 3) :
    ((blocks k + 1 : ℝ) / blocks k) * z ≤ z + err k - err (k+1) := by
  have p := Nat.cast_pos (α := ℝ) |>.mpr (blocks_pos k)
  have e : err k - err (k+1) = 3 / blocks k := by
    unfold err blocks
    push_cast
    rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
    field_simp
    ring
  rw [add_sub_assoc, e, add_div, div_self p.ne', add_mul, one_mul, one_div, inv_mul_eq_div]
  exact add_le_add_right (div_le_div_of_nonneg_right h p.le) _

/-- All indices below n have been removed. The predicate R permits
additional deletions, in particular truncation to a finite interval. -/
theorem telescope (s : Spectral Graph.Eligible F) (R : ℕ → Prop) (mn : m ≤ n) :
    F (pieces fun i => m ≤ i ∧ R i) ≤ F (pieces fun i => n ≤ i ∧ R i) + err m - err n := by
  induction n, mn using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    let P (i : ℕ) := k ≤ i ∧ R i
    let Q (i : ℕ) := k+1 ≤ i ∧ R i
    have sub : ∀ i, P i → i ≠ k → Q i :=
      fun i hi e => ⟨lt_of_le_of_ne hi.1 (Ne.symm e), hi.2⟩
    have step := (remove_piece s sub).trans (err_step k (eval_bounds s Q).2)
    unfold P Q at step
    linarith

theorem tail_gap (s : Spectral Graph.Eligible F) (mn : m ≤ n) :
    |F (tail m) - F (tail n)| ≤ err m := by
  have mono : F (tail n) ≤ F (tail m) :=
    s.mono (tail_eligible n) (tail_eligible m) (pieces_mono fun _ e => mn.trans e)
  rw [abs_of_nonneg (sub_nonneg.mpr mono)]
  have up : F (tail m) ≤ F (tail n) + err m - err n := by
    simpa [tail] using telescope s (fun _ => True) mn
  linarith [err_pos n]

private def index : V → ℕ
  | .inl _ => 0
  | .inr ⟨i,_⟩ => i

private theorem truncate_arc {u v : V} (e : Arc (fun i => m ≤ i) u v) (hu : index u < n) :
    Arc (fun i => m ≤ i ∧ i < n) u v := by
  cases e with
  | base diff => exact .base diff
  | step on diff step => exact .step ⟨on, hu⟩ diff step

/-- Every finite source mapping to a tail also maps to some truncation. -/
theorem truncate {T : Graph} (t : T.Small) (p : T.Maps (tail m)) :
    ∃ n, m ≤ n ∧ T.Maps (pieces fun i => m ≤ i ∧ i < n) := by
  have : Finite T.V := t
  let : Fintype T.V := Fintype.ofFinite T.V
  obtain ⟨f, hf⟩ := p
  let n := m + univ.sup (fun x => index (f x)) + 1
  have low (x : T.V) : index (f x) < n := by
    have a := le_sup (f := fun x => index (f x)) (mem_univ x)
    unfold n
    omega
  refine ⟨n, by unfold n; omega, f, ?_⟩
  intro x y e
  exact Or.imp (fun a => truncate_arc a (low x)) (fun a => truncate_arc a (low y)) (hf e)

private theorem end_map (n : ℕ) :
    (pieces fun i => n ≤ i ∧ i < n).Maps (.clique 2) := by
  let c : V → Fin 2 := Sum.elim id (fun _ => 0)
  have aux {x y : V} (a : Arc (fun i => n ≤ i ∧ i < n) x y) : c x ≠ c y := by
    cases a with
    | base e => exact e
    | step on _ _ => exact False.elim (on.2.not_ge on.1)
  exact ⟨c, fun _ _ e => Or.elim e aux (fun u => (aux u).symm)⟩

theorem local_tail (m : ℕ) : localCost (tail m) ≤ 2 + err m := by
  apply localCost_le
  intro T t p
  obtain ⟨n, mn, q⟩ := truncate t p
  have s := spectrum_maximum.1
  have a := s.mono t.eligible (eligible _) q
  rw [finite_spectral.upper_eq t] at a
  have b := s.mono (eligible _) (Graph.small_clique 2).eligible (end_map n)
  rw [s.norm] at b
  have c := telescope s (fun i => i < n) mn
  exact (a.trans c).trans <| (sub_le_self _ (err_pos n).le).trans
    (add_le_add_left (by simpa using b) _)

/-- A finite palette induces a profile on every shift graph. Two
consecutive windows with identical profiles force three pairwise
disjoint sets, each of size at least the multiplicity. -/
theorem palette_three (P : Palette (tail m)) : (3 : ℝ) ≤ P.cost := by
  let C := Fin 3 → ↥P.S.powerset
  let k := max m (Fintype.card C)
  let c : Words k → C := fun x i => ⟨P.p (label k i x), mem_powerset.mpr (P.sub _)⟩
  obtain ⟨x, y, e, eq⟩ := equal_on_shift (le_max_right m (Fintype.card C)) c
  let L (i : Fin 3) := P.p (label k i x)
  have d : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint L := by
    intro i _ j _ diff
    have same : P.p (label k j x) = P.p (label k j y) :=
      congrArg Subtype.val (congrFun eq j)
    change Disjoint (P.p (label k i x)) (P.p (label k j x))
    rw [same]
    exact P.sep (Or.inl (.step (le_max_left m _) diff e))
  have sub : univ.biUnion L ⊆ P.S := biUnion_subset.mpr fun _ _ => P.sub _
  have bound : 3 * P.b ≤ #P.S := calc
    _ = ∑ _ : Fin 3, P.b := by simp
    _ ≤ ∑ i : Fin 3, #(L i) := sum_le_sum fun _ _ => P.many _
    _ = #(univ.biUnion L) := (card_biUnion d).symm
    _ ≤ _ := card_le_card sub
  apply (le_div_iff₀ (Nat.cast_pos.mpr P.pos)).mpr
  exact_mod_cast bound

theorem global_tail (m : ℕ) : upper frac (tail m) = 3 := by
  have h := (eval_bounds spectrum_maximum.1 (fun i => m ≤ i)).2
  apply le_antisymm h
  change 3 ≤ upper frac (tail m)
  rw [upper_frac_eq (tail_eligible m)]
  let P : Palette (tail m) := ⟨Fin 3, univ, 1, Nat.zero_lt_one, fun x => {tag x},
    fun _ => subset_univ _, fun _ => (card_singleton _).ge, fun _ _ e =>
      disjoint_singleton.mpr (Or.elim e Arc.tags (fun a => a.tags.symm))⟩
  apply le_csInf (show (costs (tail m)).Nonempty from ⟨_, P, rfl⟩)
  rintro _ ⟨Q, rfl⟩
  exact palette_three Q

end TruthMines.Results.GraphCompleteness
