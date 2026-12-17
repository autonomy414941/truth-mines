import TruthMines.CernyCubicResetBound.AutomataAndCorank
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Modular and Padded Binary Automata with a Letter of Prescribed Small Rank

For `0 < r < n`, `modular n r` is the binary complete deterministic finite automaton on
`Fin n` whose letter `false` reduces states modulo `r` (`x ↦ x mod r`, of image rank `r`)
and whose letter `true` is the `n`-cycle `x ↦ (x + 1) mod n`.

For `0 < r < m ≤ n`, `padded n r m` embeds `modular m r` on `{0, …, m - 1}` and sends the
remaining `n - m` states into `0` under both letters, preserving the letter-`false` image
rank `r` and (for synchronizing instances) the exact reset threshold of `modular m r`.
-/

namespace TruthMines.SmallRankReset

open Finset TruthMines.CernyCubicResetBound

/-- Binary circular automaton on `Fin n` with `false` acting as `x ↦ x mod r` (rank `r`)
and `true` acting as `x ↦ (x + 1) mod n`. -/
def modular (n r : ℕ) (hr : 0 < r) (hrn : r < n) : Automaton (Fin n) Bool where
  step x b :=
    if b then
      ⟨(x.val + 1) % n, Nat.mod_lt _ (Nat.lt_trans hr hrn)⟩
    else
      ⟨x.val % r, Nat.lt_trans (Nat.mod_lt _ hr) hrn⟩

section ModularBasic

variable {n r : ℕ} (hr : 0 < r) (hrn : r < n)

@[simp]
lemma modular_step_false (x : Fin n) :
    ((modular n r hr hrn).step x false).val = x.val % r := rfl

@[simp]
lemma modular_step_true (x : Fin n) :
    ((modular n r hr hrn).step x true).val = (x.val + 1) % n := rfl

lemma modular_eval_replicate_true (x : Fin n) (t : ℕ) :
    ((modular n r hr hrn).eval x (List.replicate t true)).val = (x.val + t) % n := by
  induction t generalizing x with
  | zero =>
    have hx : x.val < n := x.isLt
    simp [Nat.mod_eq_of_lt hx]
  | succ t ih =>
    simp only [List.replicate_succ, Automaton.eval_cons]
    rw [ih]
    simp only [modular_step_true]
    have hmod : ((x.val + 1) % n + t) % n = (x.val + 1 + t) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    congr 1
    omega

lemma modular_step_true_injective :
    Function.Injective (fun x : Fin n => (modular n r hr hrn).step x true) := by
  intro x y hxy
  have hval : (x.val + 1) % n = (y.val + 1) % n := congrArg Fin.val hxy
  have hx : x.val < n := x.isLt
  have hy : y.val < n := y.isLt
  apply Fin.ext
  by_cases hxn : x.val + 1 = n <;> by_cases hyn : y.val + 1 = n
  · omega
  · have h1 : (x.val + 1) % n = 0 := by rw [hxn, Nat.mod_self]
    have h2 : (y.val + 1) % n = y.val + 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (x.val + 1) % n = x.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (y.val + 1) % n = 0 := by rw [hyn, Nat.mod_self]
    omega
  · have h1 : (x.val + 1) % n = x.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (y.val + 1) % n = y.val + 1 := Nat.mod_eq_of_lt (by omega)
    omega

lemma modular_step_true_surjective :
    Function.Surjective (fun x : Fin n => (modular n r hr hrn).step x true) := by
  intro y
  have hn : 0 < n := Nat.lt_trans hr hrn
  by_cases hy0 : y.val = 0
  · refine ⟨⟨n - 1, by omega⟩, Fin.ext ?_⟩
    simp only [modular_step_true]
    rw [show n - 1 + 1 = n by omega, Nat.mod_self, hy0]
  · refine ⟨⟨y.val - 1, by omega⟩, Fin.ext ?_⟩
    simp only [modular_step_true]
    rw [show y.val - 1 + 1 = y.val by omega, Nat.mod_eq_of_lt y.isLt]

theorem modular_stronglyConnected :
    (modular n r hr hrn).IsStronglyConnected := by
  intro src dst
  let t : ℕ := (dst.val + n - src.val) % n
  refine ⟨List.replicate t true, Fin.ext ?_⟩
  rw [modular_eval_replicate_true]
  have hsrc : src.val < n := src.isLt
  have hdst : dst.val < n := dst.isLt
  have hmod : (src.val + (dst.val + n - src.val) % n) % n =
      (src.val + (dst.val + n - src.val)) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  dsimp [t]
  rw [hmod, show src.val + (dst.val + n - src.val) = dst.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hdst]

lemma filter_lt_card_eq {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter (fun x : Fin N => x.val < k)).card = k := by
  have hbij : (Finset.univ : Finset (Fin k)).card =
      (Finset.univ.filter (fun x : Fin N => x.val < k)).card := by
    refine Finset.card_bij (fun (i : Fin k) _ => (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin N))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun i _ j _ hij => Fin.ext (by simpa using congrArg (fun z : Fin N => z.val) hij))
      (fun x hx => ?_)
    have hlt : x.val < k := (Finset.mem_filter.mp hx).2
    exact ⟨⟨x.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← hbij, Finset.card_fin]

lemma modular_image_false_eq :
    (modular n r hr hrn).image Finset.univ [false] =
      Finset.univ.filter (fun x : Fin n => x.val < r) := by
  ext y
  simp only [Automaton.mem_image, Finset.mem_univ, true_and, Automaton.eval_singleton,
    Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩
    exact Nat.mod_lt x.val hr
  · intro hy
    refine ⟨y, Fin.ext ?_⟩
    simp [Nat.mod_eq_of_lt hy]

/-- Letter `false` of `modular n r` has exact image cardinality `r`. -/
theorem modular_rank_false :
    ((modular n r hr hrn).image Finset.univ [false]).card = r := by
  rw [modular_image_false_eq, filter_lt_card_eq (Nat.le_of_lt hrn)]

end ModularBasic

/-- Extension of `modular m r` to `Fin n` (`m ≤ n`) mapping states `≥ m` to `0` under both letters. -/
def padded (n r m : ℕ) (hr : 0 < r) (hrm : r < m) (hmn : m ≤ n) : Automaton (Fin n) Bool where
  step x b :=
    if x.val < m then
      if b then
        ⟨(x.val + 1) % m, lt_of_lt_of_le (Nat.mod_lt _ (Nat.lt_trans hr hrm)) hmn⟩
      else
        ⟨x.val % r, lt_of_lt_of_le (Nat.lt_trans (Nat.mod_lt _ hr) hrm) hmn⟩
    else
      ⟨0, lt_of_lt_of_le (Nat.lt_trans hr hrm) hmn⟩

section PaddedBasic

variable {n r m : ℕ} (hr : 0 < r) (hrm : r < m) (hmn : m ≤ n)

/-- Inclusion of the `m`-state core `Fin m` into `Fin n`. -/
def embedCore (hmn : m ≤ n) (x : Fin m) : Fin n :=
  ⟨x.val, lt_of_lt_of_le x.isLt hmn⟩

lemma embedCore_injective : Function.Injective (embedCore hmn) := by
  intro x y hxy
  exact Fin.ext (by simpa [embedCore] using congrArg Fin.val hxy)

lemma padded_step_embed (x : Fin m) (b : Bool) :
    (padded n r m hr hrm hmn).step (embedCore hmn x) b =
      embedCore hmn ((modular m r hr hrm).step x b) := by
  have hx : x.val < m := x.isLt
  cases b <;> simp [padded, modular, embedCore, hx]

lemma padded_eval_embed (x : Fin m) (w : List Bool) :
    (padded n r m hr hrm hmn).eval (embedCore hmn x) w =
      embedCore hmn ((modular m r hr hrm).eval x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons b rest ih =>
    simp only [Automaton.eval_cons, padded_step_embed, ih]

lemma padded_step_false_in_core (q : Fin n) :
    ∃ x : Fin m, (padded n r m hr hrm hmn).step q false = embedCore hmn x := by
  by_cases hq : q.val < m
  · refine ⟨⟨q.val % r, Nat.lt_trans (Nat.mod_lt _ hr) hrm⟩, ?_⟩
    simp [padded, embedCore, hq]
  · refine ⟨⟨0, Nat.lt_trans hr hrm⟩, ?_⟩
    simp [padded, embedCore, hq]

lemma padded_image_false_eq :
    (padded n r m hr hrm hmn).image Finset.univ [false] =
      Finset.univ.filter (fun x : Fin n => x.val < r) := by
  ext y
  simp only [Automaton.mem_image, Finset.mem_univ, true_and, Automaton.eval_singleton,
    Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x.val < m
    · simp [padded, hx, Nat.mod_lt _ hr]
    · simp [padded, hx, hr]
  · intro hy
    have hym : y.val < m := Nat.lt_trans hy hrm
    refine ⟨y, Fin.ext ?_⟩
    simp [padded, hym, Nat.mod_eq_of_lt hy]

/-- Letter `false` of `padded n r m` has exact image cardinality `r`. -/
theorem padded_rank_false :
    ((padded n r m hr hrm hmn).image Finset.univ [false]).card = r := by
  rw [padded_image_false_eq, filter_lt_card_eq (le_trans (Nat.le_of_lt hrm) hmn)]

lemma modular_resetWord_of_padded {w : List Bool}
    (hw : (padded n r m hr hrm hmn).IsResetWord w) :
    (modular m r hr hrm).IsResetWord w := by
  rcases hw with ⟨target, hTarget⟩
  have h0 : Fin m := ⟨0, Nat.lt_trans hr hrm⟩
  refine ⟨(modular m r hr hrm).eval h0 w, fun x => ?_⟩
  apply embedCore_injective hmn
  rw [← padded_eval_embed hr hrm hmn x w, ← padded_eval_embed hr hrm hmn h0 w]
  rw [hTarget (embedCore hmn x), hTarget (embedCore hmn h0)]

lemma padded_resetWord_of_modular_cons_false {w : List Bool}
    (hw : (modular m r hr hrm).IsResetWord (false :: w)) :
    (padded n r m hr hrm hmn).IsResetWord (false :: w) := by
  rcases hw with ⟨target, hTarget⟩
  refine ⟨embedCore hmn target, fun q => ?_⟩
  rcases padded_step_false_in_core hr hrm hmn q with ⟨x, hx⟩
  simp only [Automaton.eval_cons, hx, padded_eval_embed]
  have hx' : (modular m r hr hrm).eval x w = target := by
    have hstep : (modular m r hr hrm).step x false = x := by
      apply Fin.ext
      simp only [modular_step_false]
      by_cases hq : q.val < m
      · have hval : x.val = q.val % r := by
          have := congrArg Fin.val hx
          simpa [padded, embedCore, hq] using this.symm
        rw [hval, Nat.mod_eq_of_lt (Nat.mod_lt _ hr)]
      · have hval : x.val = 0 := by
          have := congrArg Fin.val hx
          simpa [padded, embedCore, hq] using this.symm
        rw [hval, Nat.zero_mod]
    have h1 := hTarget x
    simpa [Automaton.eval_cons, hstep] using h1
  rw [hx']

end PaddedBasic

end TruthMines.SmallRankReset
