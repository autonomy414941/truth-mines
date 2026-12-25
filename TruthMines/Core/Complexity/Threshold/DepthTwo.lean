module

public import TruthMines.Core.Complexity.Threshold.SelfReduction
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Depth-two threshold circuits do not evaluate balanced formulas

The criterion `TC0_ne_NC1_iff_no_small_treeCkt` asks, for every depth `d`, for a lower bound on
the size of threshold circuits of depth `(t + 1) * d` for complete `NAND` trees.  This file proves
the instances `d ≤ 2` (`no_small_treeCkt_of_le_two`), which are classical: a threshold circuit of
depth two with `s` gates and wires for the tree of height `6 * r + 2` satisfies
`2 ^ 2 ^ (r - 1) ≤ 2 * (s + 2) ^ 2` (`TreeCkt.two_pow_le`), so its size exceeds every polynomial
in the number `2 ^ (6 * r + 2)` of leaves (`not_treeCkt_two`, `nandTreeLang_not_depth_two`).
Depth three is the first instance that is open.

The proof is the discriminator method of Hajnal, Maass, Pudlák, Szegedy and Turán (*J. Comput.
System Sci.* 46 (1993), 129–154) with Lindsey's lemma for the inner product modulo two.

* `Lvl s d f`: the Boolean function `f` is computed with at most `d` nested threshold gates of
  fan-in at most `s`, negations and constants being free.  Circuits give such functions
  (`Circuit.lvl`), and the class is closed under substituting literals and constants for the
  variables (`Lvl.subst`).
* `corr g f`: the sum of the signs `(-1) ^ g z` over the inputs `z` accepted by `f`.  Suppose it
  is at most `L` in absolute value on all combinatorial rectangles (`RectBound g L`).  A threshold
  gate on `k` literals is a sum of `k + 1` rectangles, so a function of depth one has correlation
  at most `(s + 2) * L` (`RectBound.lvl_one`).  If a function of depth two equals `g` or its
  negation, some gate below its top gate has correlation at least `1 / (2 * k + 1)` with `g`, which
  forces `2 ^ (number of variables) ≤ 2 * (s + 2) ^ 2 * L` (`Lvl.card_le`).
* Lindsey's lemma (`corr_ip_rect_sq_le`, `rectBound_ip`): for the inner product modulo two on
  `2 * q` pairs of variables, `L = 2 ^ (3 * q)` works, against `2 ^ (4 * q)` inputs.
* The inner product on `2 ^ r` pairs has a formula of depth `3 * r + 1` (`ipForm`), hence is a
  substitution instance of the `NAND` tree of height `6 * r + 2` (`ipTree`, `eval_ipTree`).
* For depth three only the first step is available (`Lvl.exists_wcorr`,
  `TreeCkt.exists_depth_two_wcorr`): for every weighting of the inputs, a circuit of depth three
  for the tree yields a function of depth two that correlates with the tree.  A lower bound would
  need a weighting under which no small function of depth two does; none is known.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.Threshold

/-! ### Functions of bounded threshold depth -/

/-- `Lvl s d f`: the function `f` of the variables `ι` is computed with at most `d` nested
threshold gates of fan-in at most `s`; negations and constants are free. -/
inductive Lvl {ι : Type} (s : ℕ) : ℕ → ((ι → Bool) → Bool) → Prop
  | const (b : Bool) : Lvl s 0 fun _ => b
  | var (i : ι) : Lvl s 0 fun x => x i
  | not {d : ℕ} {f : (ι → Bool) → Bool} : Lvl s d f → Lvl s d fun x => !f x
  | thr {d : ℕ} (t k : ℕ) (hk : k ≤ s) (gs : Fin k → (ι → Bool) → Bool) :
      (∀ j, Lvl s d (gs j)) →
      Lvl s (d + 1) fun x => decide (t ≤ (Finset.univ.filter fun j => gs j x = true).card)
  | up {d : ℕ} {f : (ι → Bool) → Bool} : Lvl s d f → Lvl s (d + 1) f

namespace Lvl

variable {ι κ : Type} {s s' d d' : ℕ} {f : (ι → Bool) → Bool}

lemma mono_depth (h : Lvl s d f) (hd : d ≤ d') : Lvl s d' f := by
  induction hd with
  | refl => exact h
  | step _ ih => exact ih.up

lemma mono_size (h : Lvl s d f) (hs : s ≤ s') : Lvl s' d f := by
  induction h with
  | const b => exact .const b
  | var i => exact .var i
  | not _ ih => exact ih.not
  | thr t k hk gs _ ih => exact .thr t k (hk.trans hs) gs ih
  | up _ ih => exact ih.up

/-- Substituting functions of depth zero (literals and constants) for the variables. -/
lemma subst {ρ : ι → (κ → Bool) → Bool} (hρ : ∀ i, Lvl s 0 (ρ i)) (h : Lvl s d f) :
    Lvl s d fun x => f fun i => ρ i x := by
  induction h with
  | const b => exact .const b
  | var i => exact hρ i
  | not _ ih => exact ih.not
  | thr t k hk gs _ ih => exact .thr t k hk (fun j x => gs j fun i => ρ i x) ih
  | up _ ih => exact ih.up

end Lvl

variable {n : ℕ}

lemma Dag.lvl_wire {s : ℕ} (D : Dag n s)
    (ih : ∀ i : Fin s, Lvl D.fanIn (D.depth i) fun x => D.eval x i) (w : Wire n s) :
    Lvl D.fanIn (Sum.elim (fun _ => 0) D.depth w) fun x => Sum.elim x (D.eval x) w := by
  cases w with
  | inl i => exact .var i
  | inr j => exact ih j

/-- Every gate of a gate DAG computes a function of its depth. -/
lemma Dag.lvl {s : ℕ} (D : Dag n s) (i : Fin s) :
    Lvl D.fanIn (D.depth i) fun x => D.eval x i := by
  induction D with
  | nil => exact i.elim0
  | snoc prev g ih =>
    induction i using Fin.lastCases with
    | cast j =>
      simp only [Dag.eval, Dag.depth, Dag.run_snoc_castSucc]
      exact (ih j).mono_size (le_max_left _ _)
    | last =>
      simp only [Dag.eval, Dag.depth, Dag.run_snoc_last]
      cases g with
      | not w =>
        exact ((prev.lvl_wire ih w).mono_size (le_max_left _ _)).not
      | thr t k ws =>
        exact .thr t k (le_max_right _ _) (fun j x => Sum.elim x (prev.eval x) (ws j)) fun j =>
          ((prev.lvl_wire ih (ws j)).mono_size (le_max_left _ _)).mono_depth
            (Finset.le_sup (f := fun j => Sum.elim (fun _ => 0) prev.depth (ws j))
              (Finset.mem_univ j))

/-- A circuit computes a function of its depth, with fan-in bounded by its number of wires. -/
lemma Circuit.lvl (C : Circuit n) : Lvl C.wires C.depth C.eval := by
  obtain ⟨size, dag, out⟩ := C
  cases out with
  | inl i => exact .var i
  | inr j => exact (dag.lvl j).mono_size dag.fanIn_le_wires

/-! ### Correlation with a function whose sign is small on rectangles -/

section Corr

variable {α β : Type} {g f : (α ⊕ β → Bool) → Bool} {L : ℤ}

/-- A function of the variables of one side only. -/
def OneSided (f : (α ⊕ β → Bool) → Bool) : Prop :=
  (∃ a : (α → Bool) → Bool, f = fun z => a fun i => z (.inl i)) ∨
    ∃ b : (β → Bool) → Bool, f = fun z => b fun j => z (.inr j)

lemma OneSided.not (h : OneSided f) : OneSided fun z => !f z := by
  rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact .inl ⟨fun x => !a x, rfl⟩
  · exact .inr ⟨fun y => !b y, rfl⟩

lemma Lvl.oneSided {s d : ℕ} (h : Lvl s d f) (hd : d = 0) : OneSided f := by
  induction h with
  | const b => exact .inl ⟨fun _ => b, rfl⟩
  | var i =>
    cases i with
    | inl i => exact .inl ⟨fun x => x i, rfl⟩
    | inr j => exact .inr ⟨fun y => y j, rfl⟩
  | not _ ih => exact (ih hd).not
  | thr t k hk gs _ _ => omega
  | up _ _ => omega

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The sign `(-1) ^ g z`. -/
def sgn (g : (α ⊕ β → Bool) → Bool) (z : α ⊕ β → Bool) : ℤ :=
  if g z then -1 else 1

/-- The sum of the signs of `g` over the inputs accepted by `f`. -/
def corr (g f : (α ⊕ β → Bool) → Bool) : ℤ :=
  ∑ z, if f z then sgn g z else 0

/-- The sign of `g` sums to at most `L` in absolute value over every combinatorial rectangle. -/
def RectBound (g : (α ⊕ β → Bool) → Bool) (L : ℤ) : Prop :=
  ∀ (a : (α → Bool) → Bool) (b : (β → Bool) → Bool),
    |corr g fun z => a (fun i => z (.inl i)) && b (fun j => z (.inr j))| ≤ L

lemma corr_not (g f : (α ⊕ β → Bool) → Bool) :
    corr g (fun z => !f z) = corr g (fun _ => true) - corr g f := by
  unfold corr
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : f z = true <;> simp [h]

lemma card_eq_corr (g : (α ⊕ β → Bool) → Bool) :
    (Fintype.card (α ⊕ β → Bool) : ℤ) = corr g (fun _ => true) - 2 * corr g g := by
  unfold corr
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.card_univ, Finset.card_eq_sum_ones]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold sgn
  by_cases h : g z = true <;> simp [h]

namespace RectBound

lemma nonneg (hg : RectBound g L) : 0 ≤ L :=
  (abs_nonneg _).trans (hg (fun _ => true) fun _ => true)

lemma corr_true_le (hg : RectBound g L) : |corr g fun _ => true| ≤ L := by
  simpa using hg (fun _ => true) fun _ => true

lemma oneSided (hg : RectBound g L) (h : OneSided f) : |corr g f| ≤ L := by
  rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · simpa using hg a fun _ => true
  · simpa using hg (fun _ => true) b

/-- A threshold gate on `k` one-sided functions is a sum of `k + 1` rectangles: the count on the
left side takes one of the values `0, …, k`. -/
lemma thr_le (hg : RectBound g L) (t k : ℕ) (gs : Fin k → (α ⊕ β → Bool) → Bool)
    (h : ∀ j, OneSided (gs j)) :
    |corr g fun z => decide (t ≤ (Finset.univ.filter fun j => gs j z = true).card)| ≤
      (k + 1) * L := by
  classical
  have h' : ∀ j, ∃ (a : (α → Bool) → Bool) (b : (β → Bool) → Bool),
      gs j = (fun z => a fun i => z (.inl i)) ∨ gs j = fun z => b fun i => z (.inr i) := by
    intro j
    rcases h j with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact ⟨a, fun _ => false, .inl ha⟩
    · exact ⟨fun _ => false, b, .inr hb⟩
  choose a b hab using h'
  let p : Fin k → Prop := fun j => gs j = fun z => a j fun i => z (.inl i)
  let cL : (α → Bool) → ℕ := fun x => (Finset.univ.filter fun j => p j ∧ a j x = true).card
  let cR : (β → Bool) → ℕ := fun y => (Finset.univ.filter fun j => ¬p j ∧ b j y = true).card
  have hc : ∀ z : α ⊕ β → Bool, (Finset.univ.filter fun j => gs j z = true).card =
      cL (fun i => z (.inl i)) + cR fun i => z (.inr i) := by
    intro z
    rw [← Finset.card_filter_add_card_filter_not (p := p), Finset.filter_filter,
      Finset.filter_filter]
    congr 2
    · refine Finset.filter_congr fun j _ => ?_
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, by rw [← h1]; exact (congrFun h2 z).symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← h2]; exact congrFun h1 z, h1⟩
    · refine Finset.filter_congr fun j _ => ?_
      have hb : ¬p j → gs j = fun z => b j fun i => z (.inr i) := fun hp =>
        (hab j).resolve_left hp
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, by rw [← h1]; exact (congrFun (hb h2) z).symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← h2]; exact congrFun (hb h1) z, h1⟩
  have hcL : ∀ x, cL x ≤ k := fun x =>
    (Finset.card_le_univ _).trans (by simp)
  have hind : ∀ z : α ⊕ β → Bool,
      (if decide (t ≤ (Finset.univ.filter fun j => gs j z = true).card) = true then sgn g z
        else 0) =
      ∑ v ∈ Finset.range (k + 1),
        if (decide (cL (fun i => z (.inl i)) = v) &&
          decide (t ≤ v + cR fun i => z (.inr i))) = true then sgn g z else 0 := by
    intro z
    rw [hc z, Finset.sum_eq_single (cL fun i => z (.inl i))]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · intro hv
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hcL _))) hv
  calc |corr g fun z => decide (t ≤ (Finset.univ.filter fun j => gs j z = true).card)|
      = |∑ v ∈ Finset.range (k + 1), corr g fun z =>
          decide (cL (fun i => z (.inl i)) = v) &&
            decide (t ≤ v + cR fun i => z (.inr i))| := by
        congr 1
        unfold corr
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => hind z
    _ ≤ ∑ v ∈ Finset.range (k + 1), |corr g fun z =>
          decide (cL (fun i => z (.inl i)) = v) &&
            decide (t ≤ v + cR fun i => z (.inr i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ Finset.range (k + 1), L :=
        Finset.sum_le_sum fun v _ => hg (fun x => decide (cL x = v)) fun y => decide (t ≤ v + cR y)
    _ = (k + 1) * L := by simp

/-- Functions of depth at most one have small correlation with `g`. -/
lemma lvl_one (hg : RectBound g L) {s d : ℕ} (h : Lvl s d f) (hd : d ≤ 1) :
    |corr g f| ≤ (s + 2) * L ∧ |corr g fun z => !f z| ≤ (s + 2) * L := by
  have hL := hg.nonneg
  have hs : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  have hone : ∀ {f : (α ⊕ β → Bool) → Bool}, OneSided f →
      |corr g f| ≤ (s + 2) * L ∧ |corr g fun z => !f z| ≤ (s + 2) * L := fun hf =>
    ⟨(hg.oneSided hf).trans (by nlinarith), (hg.oneSided hf.not).trans (by nlinarith)⟩
  induction h with
  | const b => exact hone (.inl ⟨fun _ => b, rfl⟩)
  | var i => exact hone ((Lvl.var (s := s) i).oneSided rfl)
  | not _ ih =>
    obtain ⟨h1, h2⟩ := ih hd
    exact ⟨h2, by simpa using h1⟩
  | @thr d t k hk gs hgs _ =>
    obtain rfl : d = 0 := by omega
    have h1 := hg.thr_le t k gs fun j => (hgs j).oneSided rfl
    have hk' : (k : ℤ) ≤ s := by exact_mod_cast hk
    refine ⟨h1.trans (by nlinarith), ?_⟩
    rw [corr_not]
    have h2 := hg.corr_true_le
    have h3 := abs_sub (corr g fun _ => true)
      (corr g fun z => decide (t ≤ (Finset.univ.filter fun j => gs j z = true).card))
    nlinarith
  | up _ ih => exact ih (by omega)

end RectBound

/-- A function of depth at most one is neither `g` nor its negation unless the number of inputs is
small. -/
lemma Lvl.card_le_of_le_one (hg : RectBound g L) {s d : ℕ} (h : Lvl s d f) (hd : d ≤ 1)
    (hfg : f = g ∨ f = fun z => !g z) :
    (Fintype.card (α ⊕ β → Bool) : ℤ) ≤ (2 * s + 5) * L := by
  obtain ⟨h1, h2⟩ := hg.lvl_one h hd
  have h3 := hg.corr_true_le
  have h4 : |corr g g| ≤ (s + 2) * L := by
    rcases hfg with rfl | rfl
    · exact h1
    · simpa using h2
  rw [card_eq_corr g]
  have h5 := abs_le.1 h3
  have h6 := abs_le.1 h4
  linarith [h5.2, h6.1]

/-- **Discriminator bound.**  If the sign of `g` is at most `L` on rectangles and a function of
depth at most two with fan-in at most `s` equals `g` or its negation, then the number of inputs is
at most `2 * (s + 2) ^ 2 * L`. -/
theorem Lvl.card_le (hg : RectBound g L) {s d : ℕ} (h : Lvl s d f) (hd : d ≤ 2)
    (hfg : f = g ∨ f = fun z => !g z) :
    (Fintype.card (α ⊕ β → Bool) : ℤ) ≤ 2 * (s + 2) ^ 2 * L := by
  have hL := hg.nonneg
  have hs : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  have hlow : ∀ {f : (α ⊕ β → Bool) → Bool}, Lvl s 0 f → (f = g ∨ f = fun z => !g z) →
      (Fintype.card (α ⊕ β → Bool) : ℤ) ≤ 2 * (s + 2) ^ 2 * L := fun hf hfg =>
    (Lvl.card_le_of_le_one hg hf (by omega) hfg).trans (by
      have h0 : (0 : ℤ) ≤ 2 * (s : ℤ) ^ 2 + 6 * s + 3 := by positivity
      nlinarith [mul_nonneg h0 hL])
  induction h with
  | const b => exact hlow (.const b) hfg
  | var i => exact hlow (.var i) hfg
  | @not d f _ ih =>
    refine ih hd ?_
    rcases hfg with h | h
    · refine .inr (funext fun z => ?_)
      rw [← congrFun h z, Bool.not_not]
    · exact .inl (funext fun z => Bool.not_inj (congrFun h z))
  | up _ ih => exact ih (by omega) hfg
  | @thr d t k hk gs hgs _ =>
    have hk' : (k : ℤ) ≤ s := by exact_mod_cast hk
    have hS : ∀ j, |corr g (gs j)| ≤ (s + 2) * L := fun j =>
      (hg.lvl_one (hgs j) (by omega)).1
    have hE := hg.corr_true_le
    set c : (α ⊕ β → Bool) → ℕ := fun z => (Finset.univ.filter fun j => gs j z = true).card
      with hc
    have hck : ∀ z, c z ≤ k := fun z => (Finset.card_le_univ _).trans (by simp)
    have hT : (Fintype.card (α ⊕ β → Bool) : ℤ) = ∑ _z : α ⊕ β → Bool, (1 : ℤ) := by simp
    by_cases htk : t ≤ k
    · -- the weighted sum of signs
      have hW : ∑ z, sgn g z * (2 * (c z : ℤ) - 2 * t + 1) =
          2 * ∑ j, corr g (gs j) - (2 * t - 1) * corr g (fun _ => true) := by
        unfold corr
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        have : (c z : ℤ) = ∑ j, if gs j z = true then (1 : ℤ) else 0 := by
          rw [hc]
          simp only [Finset.card_filter]
          push_cast
          rfl
        rw [this]
        simp only [↓reduceIte]
        have h2 : ∑ j, (if gs j z = true then sgn g z else 0) =
            sgn g z * ∑ j, if gs j z = true then (1 : ℤ) else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        rw [h2]
        ring
      have hWabs : |∑ z, sgn g z * (2 * (c z : ℤ) - 2 * t + 1)| ≤
          2 * (k * ((s + 2) * L)) + (2 * k + 1) * L := by
        rw [hW]
        have h1 : |∑ j, corr g (gs j)| ≤ k * ((s + 2) * L) :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun j _ => hS j).trans (by simp))
        have ht1 : |(2 * (t : ℤ) - 1)| ≤ 2 * k + 1 := by
          have : (t : ℤ) ≤ k := by exact_mod_cast htk
          have h0 : (0 : ℤ) ≤ t := Int.natCast_nonneg t
          rw [abs_le]
          constructor <;> linarith
        have h2 : |(2 * (t : ℤ) - 1) * corr g (fun _ => true)| ≤ (2 * k + 1) * L := by
          rw [abs_mul]
          exact mul_le_mul ht1 hE (abs_nonneg _) (by positivity)
        have h3 := abs_sub (2 * ∑ j, corr g (gs j)) ((2 * (t : ℤ) - 1) * corr g (fun _ => true))
        have h4 : |2 * ∑ j, corr g (gs j)| = 2 * |∑ j, corr g (gs j)| := by
          rw [abs_mul]; norm_num
        linarith
      have hmain : (Fintype.card (α ⊕ β → Bool) : ℤ) ≤
          |∑ z, sgn g z * (2 * (c z : ℤ) - 2 * t + 1)| := by
        rcases hfg with h | h
        · have hz : ∀ z, sgn g z * (2 * (c z : ℤ) - 2 * t + 1) ≤ -1 := by
            intro z
            have hgz : g z = decide (t ≤ c z) := (congrFun h z).symm
            by_cases hcz : t ≤ c z
            · have : (t : ℤ) ≤ c z := by exact_mod_cast hcz
              have hsg : sgn g z = -1 := by simp [sgn, hgz, hcz]
              rw [hsg]
              linarith
            · have : (c z : ℤ) + 1 ≤ t := by exact_mod_cast Nat.lt_of_not_le hcz
              have hsg : sgn g z = 1 := by simp [sgn, hgz, hcz]
              rw [hsg]
              linarith
          have h1 : ∑ z, sgn g z * (2 * (c z : ℤ) - 2 * t + 1) ≤ ∑ _z : α ⊕ β → Bool, (-1 : ℤ) :=
            Finset.sum_le_sum fun z _ => hz z
          rw [Finset.sum_neg_distrib, ← hT] at h1
          exact (by linarith : _ ≤ -∑ z, sgn g z * (2 * (c z : ℤ) - 2 * t + 1)).trans
            (neg_le_abs _)
        · have hz : ∀ z, 1 ≤ sgn g z * (2 * (c z : ℤ) - 2 * t + 1) := by
            intro z
            have hgz : (!g z) = decide (t ≤ c z) := (congrFun h z).symm
            by_cases hcz : t ≤ c z
            · have : (t : ℤ) ≤ c z := by exact_mod_cast hcz
              have hg0 : g z = false := by simpa [hcz] using hgz
              have hsg : sgn g z = 1 := by simp [sgn, hg0]
              rw [hsg]
              linarith
            · have : (c z : ℤ) + 1 ≤ t := by exact_mod_cast Nat.lt_of_not_le hcz
              have hg1 : g z = true := by simpa [hcz] using hgz
              have hsg : sgn g z = -1 := by simp [sgn, hg1]
              rw [hsg]
              linarith
          have h1 : ∑ _z : α ⊕ β → Bool, (1 : ℤ) ≤ ∑ z, sgn g z * (2 * (c z : ℤ) - 2 * t + 1) :=
            Finset.sum_le_sum fun z _ => hz z
          rw [← hT] at h1
          exact h1.trans (le_abs_self _)
      have hkn : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      calc (Fintype.card (α ⊕ β → Bool) : ℤ) ≤ 2 * (k * ((s + 2) * L)) + (2 * k + 1) * L :=
            hmain.trans hWabs
        _ ≤ 2 * (s + 2) ^ 2 * L := by nlinarith [mul_nonneg hkn hL, mul_nonneg hs hL,
            mul_le_mul_of_nonneg_right hk' (mul_nonneg (by linarith : (0 : ℤ) ≤ s + 2) hL)]
    · -- the gate is constantly false, so `g` is constant and its sign sums to `± card`
      have hf : ∀ z, decide (t ≤ c z) = false := fun z =>
        decide_eq_false (by have := hck z; omega)
      have hcard : (Fintype.card (α ⊕ β → Bool) : ℤ) ≤ |corr g fun _ => true| := by
        unfold corr
        simp only [↓reduceIte]
        rcases hfg with h | h
        · have hz : ∀ z, sgn g z = 1 := fun z => by
            unfold sgn
            rw [← congrFun h z, hf z]
            rfl
          rw [Finset.sum_congr rfl fun z _ => hz z, ← hT]
          exact le_abs_self _
        · have hz : ∀ z, sgn g z = -1 := fun z => by
            have : (!g z) = false := (congrFun h z).symm.trans (hf z)
            have hg1 : g z = true := by simpa using this
            simp [sgn, hg1]
          rw [Finset.sum_congr rfl fun z _ => hz z, Finset.sum_neg_distrib, ← hT]
          exact (le_abs_self _).trans (abs_neg _).ge
      exact (hcard.trans hE).trans (by
        have h0 : (0 : ℤ) ≤ 2 * (s : ℤ) ^ 2 + 8 * s + 7 := by positivity
        nlinarith [mul_nonneg h0 hL])

end Corr

/-! ### Lindsey's lemma for the inner product modulo two -/

section InnerProduct

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The sign `(-1) ^ ⟨x, y⟩` of the inner product modulo two. -/
def ipSign (x y : κ → Bool) : ℤ :=
  ∏ i, if (x i && y i) = true then -1 else 1

/-- The inner product modulo two of the two halves of the input. -/
def ip (z : κ ⊕ κ → Bool) : Bool :=
  decide (ipSign (fun i => z (.inl i)) (fun i => z (.inr i)) = -1)

omit [DecidableEq κ] in
lemma ipSign_eq (x y : κ → Bool) : ipSign x y = 1 ∨ ipSign x y = -1 := by
  unfold ipSign
  refine Finset.prod_induction _ (fun a : ℤ => a = 1 ∨ a = -1) ?_ (.inl rfl) ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · intro i _
    split_ifs <;> simp

omit [DecidableEq κ] in
lemma sgn_ip (z : κ ⊕ κ → Bool) :
    sgn ip z = ipSign (fun i => z (.inl i)) fun i => z (.inr i) := by
  unfold sgn ip
  rcases ipSign_eq (fun i => z (.inl i)) fun i => z (.inr i) with h | h <;> simp [h]

/-- The rows of the sign matrix of the inner product are orthogonal. -/
lemma sum_ipSign_mul (x x' : κ → Bool) :
    ∑ y : κ → Bool, ipSign x y * ipSign x' y = if x = x' then 2 ^ Fintype.card κ else 0 := by
  unfold ipSign
  simp only [← Finset.prod_mul_distrib]
  have key := Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset Bool))
    fun i b => (if (x i && b) = true then (-1 : ℤ) else 1) * if (x' i && b) = true then -1 else 1
  rw [Fintype.piFinset_univ] at key
  rw [← key]
  have h1 : ∀ i, ∑ b : Bool, ((if (x i && b) = true then (-1 : ℤ) else 1) *
      if (x' i && b) = true then -1 else 1) = if x i = x' i then 2 else 0 := by
    intro i
    cases x i <;> cases x' i <;> simp
  simp only [h1]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma sum_sumArrow (F : (κ ⊕ κ → Bool) → ℤ) :
    ∑ z, F z = ∑ x : κ → Bool, ∑ y : κ → Bool, F (Sum.elim x y) := by
  rw [← Fintype.sum_prod_type fun p : (κ → Bool) × (κ → Bool) => F (Sum.elim p.1 p.2)]
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow κ κ Bool) _ _ fun z => ?_
  congr 1
  funext i
  cases i <;> rfl

/-- **Lindsey's lemma.**  The sign of the inner product sums to at most `2 ^ (3 m / 2)` in
absolute value over a rectangle, where `m` is the number of coordinates. -/
theorem corr_ip_rect_sq_le (a b : (κ → Bool) → Bool) :
    (corr ip fun z : κ ⊕ κ → Bool => a (fun i => z (.inl i)) && b (fun j => z (.inr j))) ^ 2 ≤
      ((2 : ℤ) ^ Fintype.card κ) ^ 3 := by
  have hcard : ∑ _x : κ → Bool, (1 : ℤ) = 2 ^ Fintype.card κ := by simp
  have hS : (corr ip fun z : κ ⊕ κ → Bool => a (fun i => z (.inl i)) && b (fun j => z (.inr j))) =
      ∑ y : κ → Bool, (if b y = true then (1 : ℤ) else 0) *
        ∑ x : κ → Bool, if a x = true then ipSign x y else 0 := by
    unfold corr
    rw [sum_sumArrow, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sgn_ip]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases ha : a x = true <;> by_cases hb : b y = true <;> simp [ha, hb]
  have h1 : ∑ y : κ → Bool, (if b y = true then (1 : ℤ) else 0) ^ 2 ≤ 2 ^ Fintype.card κ := by
    rw [← hcard]
    exact Finset.sum_le_sum fun y _ => by split_ifs <;> simp
  have h2 : ∑ y : κ → Bool, (∑ x : κ → Bool, if a x = true then ipSign x y else 0) ^ 2 ≤
      2 ^ Fintype.card κ * 2 ^ Fintype.card κ := by
    have h3 : ∑ y : κ → Bool, (∑ x : κ → Bool, if a x = true then ipSign x y else 0) ^ 2 =
        ∑ x : κ → Bool, if a x = true then (2 : ℤ) ^ Fintype.card κ else 0 := by
      simp only [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      by_cases ha : a x = true
      · rw [Finset.sum_eq_single x]
        · simp only [ha, ↓reduceIte]
          rw [sum_ipSign_mul]
          simp
        · intro x' _ hx'
          by_cases ha' : a x' = true
          · simp only [ha, ha', ↓reduceIte]
            rw [sum_ipSign_mul]
            simp [Ne.symm hx']
          · simp [ha']
        · simp
      · simp [ha]
    rw [h3, ← hcard, Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => by split_ifs <;> simp [hcard]
  rw [hS]
  calc (∑ y : κ → Bool, (if b y = true then (1 : ℤ) else 0) *
        ∑ x : κ → Bool, if a x = true then ipSign x y else 0) ^ 2
      ≤ (∑ y : κ → Bool, (if b y = true then (1 : ℤ) else 0) ^ 2) *
        ∑ y : κ → Bool, (∑ x : κ → Bool, if a x = true then ipSign x y else 0) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 2 ^ Fintype.card κ * (2 ^ Fintype.card κ * 2 ^ Fintype.card κ) :=
        mul_le_mul h1 h2 (Finset.sum_nonneg fun y _ => sq_nonneg _) (by positivity)
    _ = ((2 : ℤ) ^ Fintype.card κ) ^ 3 := by ring

/-- Lindsey's lemma as a rectangle bound, for an even number `2 * q` of coordinates. -/
theorem rectBound_ip {q : ℕ} (hκ : Fintype.card κ = 2 * q) :
    RectBound (ip : (κ ⊕ κ → Bool) → Bool) (2 ^ (3 * q)) := by
  intro a b
  have h := corr_ip_rect_sq_le a b
  rw [hκ] at h
  have h' : ((2 : ℤ) ^ (2 * q)) ^ 3 = (2 ^ (3 * q)) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [h'] at h
  exact abs_le.2 (abs_le_of_sq_le_sq' h (by positivity))

/-- The inner product on `2 * q` pairs of variables is not computed in depth two with fan-in `s`
unless `2 ^ q ≤ 2 * (s + 2) ^ 2`. -/
theorem Lvl.two_pow_le_of_ip {q s d : ℕ} (hκ : Fintype.card κ = 2 * q)
    {f : (κ ⊕ κ → Bool) → Bool} (h : Lvl s d f) (hd : d ≤ 2)
    (hf : f = ip ∨ f = fun z => !ip z) : 2 ^ q ≤ 2 * (s + 2) ^ 2 := by
  have h1 := Lvl.card_le (rectBound_ip hκ) h hd hf
  have h2 : (Fintype.card (κ ⊕ κ → Bool) : ℤ) = 2 ^ q * 2 ^ (3 * q) := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_bool, hκ, ← pow_add]
    push_cast
    congr 1
    ring
  rw [h2] at h1
  have h3 : ((2 : ℤ) ^ q) ≤ 2 * ((s : ℤ) + 2) ^ 2 :=
    le_of_mul_le_mul_right h1 (by positivity)
  exact_mod_cast h3

end InnerProduct

/-! ### The inner product as a balanced formula -/

lemma BForm.eval_xor (f g : BForm n) (x : Fin n → Bool) :
    (f.xor g).eval x = (f.eval x != g.eval x) := by
  simp only [BForm.xor, BForm.eval]
  cases f.eval x <;> cases g.eval x <;> rfl

lemma BForm.depth_xor (f g : BForm n) : (f.xor g).depth = max f.depth g.depth + 3 := by
  simp only [BForm.xor, BForm.depth]
  omega

/-- The inner product modulo two of `u` and `v` on the `2 ^ r` positions from `lo` on, as a
balanced tree of exclusive ors. -/
def ipN (u v : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => u lo && v lo
  | r + 1, lo => ipN u v r lo != ipN u v r (lo + 2 ^ r)

lemma ipN_sign (u v : ℕ → Bool) (r lo : ℕ) :
    (if ipN u v r lo = true then (-1 : ℤ) else 1) =
      ∏ i ∈ Finset.range (2 ^ r), if (u (lo + i) && v (lo + i)) = true then -1 else 1 := by
  induction r generalizing lo with
  | zero => simp [ipN]
  | succ r ih =>
    rw [pow_succ, mul_two, Finset.prod_range_add, ← ih lo]
    simp only [← add_assoc]
    rw [← ih (lo + 2 ^ r), ipN]
    cases ipN u v r lo <;> cases ipN u v r (lo + 2 ^ r) <;> simp

/-- The formula of depth `3 * r + 1` for the inner product of the variables `vx lo, …` and
`vy lo, …` on `2 ^ r` positions. -/
def ipForm (vx vy : ℕ → Fin n) : ℕ → ℕ → BForm n
  | 0, lo => .and (.var (vx lo)) (.var (vy lo))
  | r + 1, lo => (ipForm vx vy r lo).xor (ipForm vx vy r (lo + 2 ^ r))

lemma eval_ipForm (vx vy : ℕ → Fin n) (r lo : ℕ) (x : Fin n → Bool) :
    (ipForm vx vy r lo).eval x = ipN (fun i => x (vx i)) (fun i => x (vy i)) r lo := by
  induction r generalizing lo with
  | zero => rfl
  | succ r ih => rw [ipForm, BForm.eval_xor, ih, ih, ipN]

lemma depth_ipForm (vx vy : ℕ → Fin n) (r lo : ℕ) : (ipForm vx vy r lo).depth = 3 * r + 1 := by
  induction r generalizing lo with
  | zero => simp [ipForm, BForm.depth]
  | succ r ih =>
    rw [ipForm, BForm.depth_xor, ih, ih]
    omega

/-- Variable `i mod m` of the left half of `m + m` variables. -/
def ipVarL (m : ℕ) (hm : 0 < m) (i : ℕ) : Fin (m + m) :=
  Fin.castAdd m ⟨i % m, Nat.mod_lt i hm⟩

/-- Variable `i mod m` of the right half of `m + m` variables. -/
def ipVarR (m : ℕ) (hm : 0 < m) (i : ℕ) : Fin (m + m) :=
  Fin.natAdd m ⟨i % m, Nat.mod_lt i hm⟩

lemma ipN_eq_ip (r : ℕ) (z : Fin (2 ^ r) ⊕ Fin (2 ^ r) → Bool) :
    ipN (fun i => z (.inl ⟨i % 2 ^ r, Nat.mod_lt i (Nat.two_pow_pos r)⟩))
      (fun i => z (.inr ⟨i % 2 ^ r, Nat.mod_lt i (Nat.two_pow_pos r)⟩)) r 0 = ip z := by
  have h := ipN_sign (fun i => z (.inl ⟨i % 2 ^ r, Nat.mod_lt i (Nat.two_pow_pos r)⟩))
    (fun i => z (.inr ⟨i % 2 ^ r, Nat.mod_lt i (Nat.two_pow_pos r)⟩)) r 0
  simp only [zero_add] at h
  have h2 : ipSign (fun i => z (.inl i)) (fun i => z (.inr i)) =
      ∏ i ∈ Finset.range (2 ^ r),
        if (z (.inl ⟨i % 2 ^ r, Nat.mod_lt i (Nat.two_pow_pos r)⟩) &&
          z (.inr ⟨i % 2 ^ r, Nat.mod_lt i (Nat.two_pow_pos r)⟩)) = true then (-1 : ℤ) else 1 := by
    rw [← Fin.prod_univ_eq_prod_range (fun i =>
      if (z (.inl ⟨i % 2 ^ r, Nat.mod_lt i (Nat.two_pow_pos r)⟩) &&
        z (.inr ⟨i % 2 ^ r, Nat.mod_lt i (Nat.two_pow_pos r)⟩)) = true then (-1 : ℤ) else 1)]
    unfold ipSign
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk : (⟨(k : ℕ) % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩ : Fin (2 ^ r)) = k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rw [hk]
  unfold ip
  rw [h2, ← h]
  generalize ipN _ _ r 0 = bb
  cases bb <;> simp

/-- The complete `NAND` tree of height `6 * r + 2` whose leaves are labelled so that it computes
the inner product on `2 ^ r` pairs of variables. -/
def ipTree (r : ℕ) : PTree (2 ^ r + 2 ^ r) (6 * r + 2) :=
  embed (ipForm (ipVarL (2 ^ r) (Nat.two_pow_pos r)) (ipVarR (2 ^ r) (Nat.two_pow_pos r)) r 0)
    false (6 * r + 2)

lemma eval_ipTree (r : ℕ) (z : Fin (2 ^ r) ⊕ Fin (2 ^ r) → Bool) :
    (ipTree r).eval (fun i => z (finSumFinEquiv.symm i)) = ip z := by
  rw [ipTree, eval_embed _ _ _ (by rw [depth_ipForm]; omega), eval_ipForm]
  simp only [Bool.bne_false, ipVarL, ipVarR, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  exact ipN_eq_ip r z

lemma Lit.lvl {m : ℕ} (s : ℕ) (l : Lit (m + m)) :
    Lvl s 0 fun z : Fin m ⊕ Fin m → Bool => l.eval fun i => z (finSumFinEquiv.symm i) := by
  cases l with
  | pos i => exact .var (finSumFinEquiv.symm i)
  | neg i => exact (Lvl.var (finSumFinEquiv.symm i)).not
  | const b => exact .const b

/-! ### Depth two -/

lemma TreeCkt.mono {H d d' s s' : ℕ} (h : TreeCkt H d s) (hd : d ≤ d') (hs : s ≤ s') :
    TreeCkt H d' s' := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1.trans hd, h2.trans hs, h3⟩

/-- **Depth-two lower bound.**  A threshold circuit of depth two for the complete `NAND` tree of
height `6 * r + 2` with `s` gates and wires satisfies `2 ^ 2 ^ (r - 1) ≤ 2 * (s + 2) ^ 2`: its size
is exponential in a power of the number `2 ^ (6 * r + 2)` of leaves. -/
theorem TreeCkt.two_pow_le {r s : ℕ} (hr : 1 ≤ r) (h : TreeCkt (6 * r + 2) 2 s) :
    2 ^ 2 ^ (r - 1) ≤ 2 * (s + 2) ^ 2 := by
  obtain ⟨C, hd, hs, hC⟩ := h
  have h1 : Lvl s 2 fun z : Fin (2 ^ r) ⊕ Fin (2 ^ r) → Bool =>
      C.eval fun j => ((ipTree r).label j).eval fun i => z (finSumFinEquiv.symm i) :=
    Lvl.subst (fun j => Lit.lvl s ((ipTree r).label j))
      ((C.lvl.mono_size (by omega)).mono_depth hd)
  have h2 : (fun z : Fin (2 ^ r) ⊕ Fin (2 ^ r) → Bool =>
      C.eval fun j => ((ipTree r).label j).eval fun i => z (finSumFinEquiv.symm i)) = ip := by
    funext z
    rw [hC, PTree.nandTree_eq_eval (ipTree r) (fun i => z (finSumFinEquiv.symm i)) _ 0
      (fun i hi => by rw [zero_add, leaves, dite_eq_left hi]), eval_ipTree]
  rw [h2] at h1
  have hcard : Fintype.card (Fin (2 ^ r)) = 2 * 2 ^ (r - 1) := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Fintype.card_fin, Nat.add_sub_cancel, pow_succ, mul_comm]
  exact Lvl.two_pow_le_of_ip hcard h1 le_rfl (.inl rfl)

lemma exists_lin_lt_two_pow (b c : ℕ) : ∃ m, c + b * (m + 1) < 2 ^ m := by
  refine ⟨2 * (3 * b + c + 1), ?_⟩
  have h1 : 3 * b + c + 1 < 2 ^ (3 * b + c + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * (3 * b + c + 1)) = 2 ^ (3 * b + c + 1) * 2 ^ (3 * b + c + 1) := by
    rw [two_mul, pow_add]
  have h3 : (3 * b + c + 2) * (3 * b + c + 2) ≤ 2 ^ (3 * b + c + 1) * 2 ^ (3 * b + c + 1) :=
    Nat.mul_le_mul h1 h1
  rw [h2]
  nlinarith [Nat.zero_le (b * b), Nat.zero_le (b * c), Nat.zero_le (c * c)]

/-- Complete `NAND` trees have no threshold circuits of depth two and polynomial size. -/
theorem not_treeCkt_two (A k : ℕ) : ∃ H, ¬TreeCkt H 2 (A * 2 ^ ((k + 1) * H)) := by
  obtain ⟨m, hm⟩ := exists_lin_lt_two_pow (12 * (k + 1)) (2 * (A + 2) + 4 * k + 5)
  refine ⟨6 * (m + 1) + 2, fun h => ?_⟩
  have h1 := TreeCkt.two_pow_le (r := m + 1) (by omega) h
  rw [Nat.add_sub_cancel] at h1
  generalize hK : (k + 1) * (6 * (m + 1) + 2) = K at h1
  have h2 : A * 2 ^ K + 2 ≤ 2 ^ (A + 2 + K) := by
    have hA : A + 2 ≤ 2 ^ (A + 2) := Nat.lt_two_pow_self.le
    have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    calc A * 2 ^ K + 2 ≤ (A + 2) * 2 ^ K := by nlinarith
      _ ≤ 2 ^ (A + 2) * 2 ^ K := Nat.mul_le_mul_right _ hA
      _ = 2 ^ (A + 2 + K) := (pow_add 2 (A + 2) K).symm
  have h3 : 2 * (A * 2 ^ K + 2) ^ 2 ≤ 2 ^ (1 + 2 * (A + 2 + K)) := by
    calc 2 * (A * 2 ^ K + 2) ^ 2 ≤ 2 * (2 ^ (A + 2 + K)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
      _ = 2 ^ (1 + 2 * (A + 2 + K)) := by
          rw [← pow_mul, pow_add, pow_one, mul_comm (A + 2 + K) 2]
  have h4 : 1 + 2 * (A + 2 + K) < 2 ^ m := by
    calc 1 + 2 * (A + 2 + K)
        = (2 * (A + 2) + 4 * k + 5) + 12 * (k + 1) * (m + 1) := by rw [← hK]; ring
      _ < 2 ^ m := hm
  have h5 : 2 ^ (1 + 2 * (A + 2 + K)) < 2 ^ 2 ^ m := Nat.pow_lt_pow_right (by norm_num) h4
  exact absurd (h1.trans h3) (not_le.2 h5)

/-- The instances `d ≤ 2` of the lower bounds asked for by `TC0_ne_NC1_iff_no_small_treeCkt`.
The first open instance is `d = 3`. -/
theorem no_small_treeCkt_of_le_two {d : ℕ} (hd : d ≤ 2) (A k : ℕ) :
    ∃ t h₀, ¬TreeCkt (((k + 1) ^ (t + 1) - k ^ (t + 1)) * h₀) ((t + 1) * d)
      ((t + 1) * A * 2 ^ ((k + 1) ^ (t + 1) * h₀)) := by
  obtain ⟨H, hH⟩ := not_treeCkt_two A k
  refine ⟨0, H, fun h => hH ?_⟩
  have e1 : ((k + 1) ^ (0 + 1) - k ^ (0 + 1)) * H = H := by simp
  rw [e1] at h
  exact h.mono (by omega) (by simp)

lemma treeCkt_of_decides {H : ℕ} (C : Circuit (2 ^ H)) (hdec : C.Decides NandTreeLang) :
    TreeCkt H C.depth (C.size + C.wires) := by
  refine ⟨C, le_rfl, le_rfl, fun x => ?_⟩
  rw [Bool.eq_iff_iff, hdec x]
  change nandTree (fun i => (List.ofFn x).getD i false) (Nat.log 2 (List.ofFn x).length) 0 =
    true ↔ _
  rw [List.length_ofFn, Nat.log_pow (by norm_num),
    nandTree_congr _ (leaves x) H 0 0 fun j hj => by
      rw [zero_add, getD_ofFn x j hj, leaves, dite_eq_left hj]]

/-- Balanced formula evaluation has no threshold circuits of depth two and polynomial size:
the depth-two level of `TC⁰` does not contain `NC¹`. -/
theorem nandTreeLang_not_depth_two :
    ¬∃ c : ℕ, ∀ m : ℕ, ∃ C : Circuit m,
      C.depth ≤ 2 ∧ C.size + C.wires ≤ m ^ c + c ∧ C.Decides NandTreeLang := by
  rintro ⟨c, hT⟩
  obtain ⟨H, hH⟩ := not_treeCkt_two (c + 1) c
  obtain ⟨C, hd, hs, hdec⟩ := hT (2 ^ H)
  refine hH ((treeCkt_of_decides C hdec).mono hd (hs.trans ?_))
  have h1 : (2 ^ H) ^ c ≤ 2 ^ ((c + 1) * H) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h2 : 1 ≤ 2 ^ ((c + 1) * H) := Nat.one_le_two_pow
  nlinarith

/-! ### Depth three: the discriminator lemma with weights

The first open instance of the criterion is depth three.  One level of the argument above works at
every depth and for every weighting `μ` of the inputs: below the top gate of a circuit of depth
`d + 1` for `g` there is a function of depth `d` whose `μ`-correlation with `g` is at least a
`1 / (4 * s + 3)` fraction of the total weight (`Lvl.exists_wcorr`).  So a polynomial lower bound
for depth three follows from a weighting under which every small function of depth two has
correlation below that fraction with the `NAND` tree (`TreeCkt.exists_depth_two_wcorr`).  No such
weighting is known. -/

section Discriminator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The weighted sum of the signs `(-1) ^ g z` over the inputs `z` accepted by `f`. -/
def wcorr (μ : (ι → Bool) → ℤ) (g f : (ι → Bool) → Bool) : ℤ :=
  ∑ z, if f z then (if g z then -μ z else μ z) else 0

lemma sum_eq_wcorr (μ : (ι → Bool) → ℤ) (g : (ι → Bool) → Bool) :
    ∑ z, μ z = wcorr μ g (fun _ => true) - 2 * wcorr μ g g := by
  unfold wcorr
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : g z = true <;> simp [h]
  ring

lemma sum_eq_wcorr_not (μ : (ι → Bool) → ℤ) (g : (ι → Bool) → Bool) :
    ∑ z, μ z = 2 * wcorr μ g (fun z => !g z) - wcorr μ g fun _ => true := by
  unfold wcorr
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : g z = true <;> simp [h]
  ring

/-- **Discriminator lemma.**  If a function of depth `d + 1` with fan-in at most `s` equals `g` or
its negation, then for every weighting `μ ≥ 0` of the inputs some function of depth `d` has
`μ`-correlation with `g` at least a `1 / (4 * s + 3)` fraction of the total weight. -/
theorem Lvl.exists_wcorr (μ : (ι → Bool) → ℤ) (hμ : ∀ z, 0 ≤ μ z) {s e d : ℕ}
    {f g : (ι → Bool) → Bool} (h : Lvl s e f) (he : e = d + 1)
    (hfg : f = g ∨ f = fun z => !g z) :
    ∃ h' : (ι → Bool) → Bool, Lvl s d h' ∧ ∑ z, μ z ≤ (4 * s + 3) * |wcorr μ g h'| := by
  have hs : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  have hsum : 0 ≤ ∑ z, μ z := Finset.sum_nonneg fun z _ => hμ z
  have htrue : Lvl s d (fun _ : ι → Bool => true) := (Lvl.const true).mono_depth (Nat.zero_le d)
  induction h with
  | const b => omega
  | var i => omega
  | @not d' f _ ih =>
    refine ih he ?_
    rcases hfg with h | h
    · refine .inr (funext fun z => ?_)
      rw [← congrFun h z, Bool.not_not]
    · exact .inl (funext fun z => Bool.not_inj (congrFun h z))
  | @up d' f hf _ =>
    obtain rfl : d' = d := by omega
    by_contra hcon
    push Not at hcon
    have h1 := hcon _ htrue
    have h2 := hcon _ hf
    have h3 : ∑ z, μ z ≤ |wcorr μ g fun _ => true| + 2 * |wcorr μ g f| := by
      rcases hfg with rfl | rfl
      · rw [sum_eq_wcorr μ f]
        have a1 := le_abs_self (wcorr μ f fun _ => true)
        have a2 := neg_abs_le (wcorr μ f f)
        linarith
      · rw [sum_eq_wcorr_not μ g]
        have a1 := neg_abs_le (wcorr μ g fun _ => true)
        have a2 := le_abs_self (wcorr μ g fun z => !g z)
        linarith
    nlinarith [abs_nonneg (wcorr μ g fun _ => true), abs_nonneg (wcorr μ g f)]
  | @thr d' t k hk gs hgs _ =>
    obtain rfl : d' = d := by omega
    by_contra hcon
    push Not at hcon
    have hE := hcon _ htrue
    have hS : ∀ j, (4 * (s : ℤ) + 3) * |wcorr μ g (gs j)| ≤ ∑ z, μ z := fun j =>
      (hcon _ (hgs j)).le
    have hk' : (k : ℤ) ≤ s := by exact_mod_cast hk
    have hkn : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    set c : (ι → Bool) → ℕ := fun z => (Finset.univ.filter fun j => gs j z = true).card with hc
    have hck : ∀ z, c z ≤ k := fun z => (Finset.card_le_univ _).trans (by simp)
    by_cases htk : t ≤ k
    · have hW : ∑ z, (if g z = true then -μ z else μ z) * (2 * (c z : ℤ) - 2 * t + 1) =
          2 * ∑ j, wcorr μ g (gs j) - (2 * t - 1) * wcorr μ g (fun _ => true) := by
        unfold wcorr
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hcz : (c z : ℤ) = ∑ j, if gs j z = true then (1 : ℤ) else 0 := by
          rw [hc]
          simp only [Finset.card_filter]
          push_cast
          rfl
        rw [hcz]
        simp only [↓reduceIte]
        have h2 : ∑ j, (if gs j z = true then (if g z = true then -μ z else μ z) else 0) =
            (if g z = true then -μ z else μ z) * ∑ j, if gs j z = true then (1 : ℤ) else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        rw [h2]
        ring
      have hmain : ∑ z, μ z ≤
          |∑ z, (if g z = true then -μ z else μ z) * (2 * (c z : ℤ) - 2 * t + 1)| := by
        rcases hfg with h | h
        · have hz : ∀ z, (if g z = true then -μ z else μ z) * (2 * (c z : ℤ) - 2 * t + 1) ≤
              -μ z := by
            intro z
            have hgz : g z = decide (t ≤ c z) := (congrFun h z).symm
            have hμz := hμ z
            by_cases hcz : t ≤ c z
            · have : (t : ℤ) ≤ c z := by exact_mod_cast hcz
              have hg1 : g z = true := by simp [hgz, hcz]
              rw [ite_eq_left hg1]
              nlinarith
            · have : (c z : ℤ) + 1 ≤ t := by exact_mod_cast Nat.lt_of_not_le hcz
              have hg0 : ¬g z = true := by simp [hgz, hcz]
              rw [ite_eq_right hg0]
              nlinarith
          have h1 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hz z
          rw [Finset.sum_neg_distrib] at h1
          exact (by linarith : ∑ z, μ z ≤
            -∑ z, (if g z = true then -μ z else μ z) * (2 * (c z : ℤ) - 2 * t + 1)).trans
            (neg_le_abs _)
        · have hz : ∀ z, μ z ≤
              (if g z = true then -μ z else μ z) * (2 * (c z : ℤ) - 2 * t + 1) := by
            intro z
            have hgz : (!g z) = decide (t ≤ c z) := (congrFun h z).symm
            have hμz := hμ z
            by_cases hcz : t ≤ c z
            · have : (t : ℤ) ≤ c z := by exact_mod_cast hcz
              have hg0 : ¬g z = true := by
                have : g z = false := by simpa [hcz] using hgz
                simp [this]
              rw [ite_eq_right hg0]
              nlinarith
            · have : (c z : ℤ) + 1 ≤ t := by exact_mod_cast Nat.lt_of_not_le hcz
              have hg1 : g z = true := by simpa [hcz] using hgz
              rw [ite_eq_left hg1]
              nlinarith
          exact (Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hz z).trans (le_abs_self _)
      rw [hW] at hmain
      have h1 : ∑ j, (4 * (s : ℤ) + 3) * |wcorr μ g (gs j)| ≤ k * ∑ z, μ z :=
        (Finset.sum_le_sum fun j _ => hS j).trans (by simp)
      have h2 : |∑ j, wcorr μ g (gs j)| ≤ ∑ j, |wcorr μ g (gs j)| :=
        Finset.abs_sum_le_sum_abs _ _
      have ht1 : |(2 * (t : ℤ) - 1)| ≤ 2 * k + 1 := by
        have : (t : ℤ) ≤ k := by exact_mod_cast htk
        have h0 : (0 : ℤ) ≤ t := Int.natCast_nonneg t
        rw [abs_le]
        constructor <;> linarith
      have h3 : |(2 * (t : ℤ) - 1) * wcorr μ g (fun _ => true)| ≤
          (2 * k + 1) * |wcorr μ g fun _ => true| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
      have h4 := abs_sub (2 * ∑ j, wcorr μ g (gs j))
        ((2 * (t : ℤ) - 1) * wcorr μ g (fun _ => true))
      have h5 : |2 * ∑ j, wcorr μ g (gs j)| = 2 * |∑ j, wcorr μ g (gs j)| := by
        rw [abs_mul]; norm_num
      rw [← Finset.mul_sum] at h1
      have hE0 := abs_nonneg (wcorr μ g fun _ => true)
      nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℤ) ≤ 4 * s + 3),
        mul_nonneg hkn hsum, mul_nonneg hkn hE0, mul_nonneg hs hE0,
        mul_le_mul_of_nonneg_right hk' hsum]
    · have hf : ∀ z, decide (t ≤ c z) = false := fun z =>
        decide_eq_false (by have := hck z; omega)
      have hcard : ∑ z, μ z ≤ |wcorr μ g fun _ => true| := by
        unfold wcorr
        simp only [↓reduceIte]
        rcases hfg with h | h
        · have hz : ∀ z, (if g z = true then -μ z else μ z) = μ z := fun z => by
            have : g z = false := by rw [← congrFun h z]; exact hf z
            simp [this]
          rw [Finset.sum_congr rfl fun z _ => hz z]
          exact le_abs_self _
        · have hz : ∀ z, (if g z = true then -μ z else μ z) = -μ z := fun z => by
            have : (!g z) = false := (congrFun h z).symm.trans (hf z)
            have hg1 : g z = true := by simpa using this
            simp [hg1]
          rw [Finset.sum_congr rfl fun z _ => hz z, Finset.sum_neg_distrib]
          exact (le_abs_self _).trans (abs_neg _).ge
      nlinarith [abs_nonneg (wcorr μ g fun _ => true)]

end Discriminator

/-- The depth-three instance as a correlation statement: a threshold circuit of depth three with
`s` gates and wires for the complete `NAND` tree of height `H` yields, for every weighting `μ ≥ 0`
of the inputs, a function of depth two with fan-in at most `s` whose `μ`-correlation with the tree
is at least a `1 / (4 * s + 3)` fraction of the total weight. -/
theorem TreeCkt.exists_depth_two_wcorr {H s : ℕ} (h : TreeCkt H 3 s)
    (μ : (Fin (2 ^ H) → Bool) → ℤ) (hμ : ∀ z, 0 ≤ μ z) :
    ∃ h' : (Fin (2 ^ H) → Bool) → Bool, Lvl s 2 h' ∧
      ∑ z, μ z ≤ (4 * s + 3) * |wcorr μ (fun x => nandTree (leaves x) H 0) h'| := by
  obtain ⟨C, hd, hs, hC⟩ := h
  exact Lvl.exists_wcorr μ hμ ((C.lvl.mono_size (by omega)).mono_depth hd) rfl
    (.inl (funext hC))

end TruthMines.Core.Complexity.Threshold
