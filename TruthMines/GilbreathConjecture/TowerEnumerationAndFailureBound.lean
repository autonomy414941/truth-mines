import TruthMines.GilbreathConjecture.Core
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Tower Enumeration and Sharpened Probabilistic Failure Bounds

In Section 3.3 and Section 4 of *Gilbreath's conjecture: a Cramér random model and a deterministic
analysis* (`arXiv:2607.08712v1`, July 9, 2026), Zachary Chase, Zach Hunter, and Terence Tao prove
that any `{0, ..., D}`-bounded Gilbreath array whose apex `(n - 1, 0)` exceeds `1` attains a
*tower* of `{0, d_s}`-valued downward triangles (`2 ≤ d_1 < ... < d_k ≤ D`), each attained with
probability at most `(∏_{i=1}^n ρ_i)^{1/2}`. In Lemma 4.4, they discard the right-position
monotonicity `j_r(I_1) ≥ ... ≥ j_r(I_k)` and the base anchor `j_l(I_1) = 1`, obtaining the upper
bound `C(D - 1, k) * C(n - 1, k - 1) * C(n + k - 1, k - 1)` on height-`k` towers.

This module formalizes Chase–Hunter–Tao's block, parentage, tower-attainment, and large-shadow
machinery (Lemmas 3.8, 3.13, 3.14, 4.3) and proves **new sharper combinatorial and probabilistic
bounds**:

1. **Constructive Stars-and-Bars Tower Injections (`spatialTowers_card_le_choose_two_mul`,
   `spatialTowers_card_le_pow_two_mul_choose`)**: keeping both `j_l(I_0) = 0` and the parent
   containment `j_s ≤ j_{s+1} ≤ j_s + l_s` yields
   `|spatialTowers n k| ≤ C(n + 2k - 3, 2k - 2)` (first branch) and
   `|spatialTowers n k| ≤ 2^{k - 1} * C(n + k - 2, 2k - 2)` (second branch). Put `m = k - 1`
   (so `m = D - 2` at top height `k = D - 1`): as `n → ∞` at fixed `m`, the first branch divided by
   Chase–Hunter–Tao's `C(n - 1, m) * C(n + m, m)` tends to `1 / C(2m, m)` (asymptotic to
   `√(π m) / 4^m` as `m → ∞`, giving a base-`4` saving in that iterated limit), whereas the second
   branch tends to `2^m / C(2m, m) ~ √(π m) / 2^m`.
2. **Universal Strict Finite Improvement over Chase–Hunter–Tao Lemma 4.4
   (`spatialTowers_card_lt_chase_hunter_tao`)**: for **every** `2 ≤ k ≤ n`, the second branch gives
   `|spatialTowers n k| ≤ 2^{k - 1} * C(n + k - 2, 2k - 2) < C(n - 1, k - 1) * C(n + k - 1, k - 1)`
   (yielding strict finite dominance for all `2 ≤ k ≤ n`, while `improvedTowerPrefactor` takes the
   minimum of both branches).
3. **Sharpened Probabilistic Failure Inequality (`gilbreath_failure_prob_sq_le_improved`)**:
   combines `Fin.consEquiv` / `Fin.revPerm` triangular conditioning with `improvedTowerPrefactor`
   to strictly improve Chase–Hunter–Tao Proposition 4.1 for all `3 ≤ D` and `2 ≤ n`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.GilbreathConjecture

/-! ## Blocks, downward triangles, and Chase–Hunter–Tao Lemma 3.8 (Parentage) -/

/-- A horizontal block `(depth, left) + [len]` in a Gilbreath array (0-based coordinates). -/
structure GilbreathBlock where
  depth : ℕ
  left : ℕ
  len : ℕ
  deriving DecidableEq

/-- Points `(r, c)` inside the downward equilateral triangle `∇^B` with top edge `B` and bottom
vertex `(B.depth + B.len - 1, B.left)`. -/
def GilbreathBlock.InTriangle (B : GilbreathBlock) (r c : ℕ) : Prop :=
  B.depth ≤ r ∧ r < B.depth + B.len ∧ B.left ≤ c ∧ c + (r - B.depth) < B.left + B.len

/-- `{0, d}`-inheritance from the top edge of `B` to all points of `∇^B` (Lemma 3.7(iii)). -/
theorem GilbreathBlock.triangle_zero_d_of_top {a : ℕ → ℕ} {B : GilbreathBlock} {d : ℕ}
    (htop : ∀ h : ℕ, h < B.len →
      gilbreathEntry a B.depth (B.left + h) = 0 ∨ gilbreathEntry a B.depth (B.left + h) = d)
    {r c : ℕ} (hrc : B.InTriangle r c) :
    gilbreathEntry a r c = 0 ∨ gilbreathEntry a r c = d := by
  rcases hrc with ⟨hr1, hr2, hc1, hc2⟩
  have hr_eq : r = B.depth + (r - B.depth) := by omega
  rw [hr_eq, gilbreathEntry_add]
  refine gilbreathEntry_mem_zero_d (fun k hk1 hk2 => ?_)
  have hk_eq : k = B.left + (k - B.left) := by omega
  rw [hk_eq]
  exact htop (k - B.left) (by omega)

/-- **Chase–Hunter–Tao Parentage Dichotomy (Lemma 3.8)**: if a positive-depth block `B` is
`{0, d}`-valued (`1 ≤ d`) and attains `d` at least once, then either its parent row
`(B.depth - 1, B.left) + [B.len + 1]` is also `{0, d}`-valued, or else that parent block attains
a strictly larger value `d' > d`. -/
theorem gilbreath_block_parentage_dichotomy {a : ℕ → ℕ} {B : GilbreathBlock} {d : ℕ}
    (hdepth : 1 ≤ B.depth) (hd : 1 ≤ d)
    (hzd : ∀ h : ℕ, h < B.len →
      gilbreathEntry a B.depth (B.left + h) = 0 ∨ gilbreathEntry a B.depth (B.left + h) = d)
    (hatt : ∃ h : ℕ, h < B.len ∧ gilbreathEntry a B.depth (B.left + h) = d) :
    (∀ h : ℕ, h < B.len + 1 →
      gilbreathEntry a (B.depth - 1) (B.left + h) = 0 ∨
      gilbreathEntry a (B.depth - 1) (B.left + h) = d) ∨
    (∃ h : ℕ, h < B.len + 1 ∧ d < gilbreathEntry a (B.depth - 1) (B.left + h)) := by
  by_cases hall : ∀ h : ℕ, h < B.len + 1 →
      gilbreathEntry a (B.depth - 1) (B.left + h) = 0 ∨
      gilbreathEntry a (B.depth - 1) (B.left + h) = d
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨h₀, hh₀_lt, hne0, hned⟩ := hall
    have hstep_mod : ∀ h : ℕ, h < B.len →
        gilbreathEntry a (B.depth - 1) (B.left + h) % d =
        gilbreathEntry a (B.depth - 1) (B.left + (h + 1)) % d := by
      intro h hh
      have hchild : gilbreathEntry a B.depth (B.left + h) =
          absDiff (gilbreathEntry a (B.depth - 1) (B.left + h))
                  (gilbreathEntry a (B.depth - 1) (B.left + (h + 1))) := by
        have hd_eq : B.depth = (B.depth - 1) + 1 := by omega
        conv_lhs => rw [hd_eq, gilbreathEntry_succ]
        have hidx : B.left + h + 1 = B.left + (h + 1) := by omega
        rw [hidx]
      set u := gilbreathEntry a (B.depth - 1) (B.left + h)
      set v := gilbreathEntry a (B.depth - 1) (B.left + (h + 1))
      rcases hzd h hh with hc0 | hcd
      · have heq : u = v := by rw [hchild] at hc0; dsimp [absDiff] at hc0; omega
        rw [heq]
      · rw [hchild] at hcd
        rcases le_total u v with huv | hvu
        · have hv : v = u + d := by dsimp [absDiff] at hcd; omega
          rw [hv, Nat.add_mod_right]
        · have hu : u = v + d := by dsimp [absDiff] at hcd; omega
          rw [hu, Nat.add_mod_right]
    have hconst_mod : ∀ h : ℕ, h < B.len + 1 →
        gilbreathEntry a (B.depth - 1) (B.left + h) % d =
        gilbreathEntry a (B.depth - 1) B.left % d := by
      intro h hh
      induction h with
      | zero => simp
      | succ h ih =>
        rw [← hstep_mod h (by omega)]
        exact ih (by omega)
    set rem := gilbreathEntry a (B.depth - 1) B.left % d
    rcases Nat.eq_zero_or_pos rem with hrem0 | hrem_pos
    · refine ⟨h₀, hh₀_lt, ?_⟩
      have hmod0 : gilbreathEntry a (B.depth - 1) (B.left + h₀) % d = 0 := by
        rw [hconst_mod h₀ hh₀_lt]; exact hrem0
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod0
      rcases q with _ | _ | q
      · simp at hq; exact absurd hq hne0
      · simp at hq; exact absurd hq hned
      · have hge : d * 2 ≤ d * (q + 1 + 1) := Nat.mul_le_mul_left d (by omega)
        rw [hq]; omega
    · by_contra hno_gt
      push Not at hno_gt
      have hall_eq_rem : ∀ h : ℕ, h < B.len + 1 →
          gilbreathEntry a (B.depth - 1) (B.left + h) = rem := by
        intro h hh
        have hle : gilbreathEntry a (B.depth - 1) (B.left + h) ≤ d := hno_gt h hh
        have hmod : gilbreathEntry a (B.depth - 1) (B.left + h) % d = rem :=
          hconst_mod h hh
        rcases Nat.lt_or_eq_of_le hle with hlt | heqd
        · rw [← hmod, Nat.mod_eq_of_lt hlt]
        · rw [heqd, Nat.mod_self] at hmod
          omega
      obtain ⟨h₁, hh₁, hval_d⟩ := hatt
      have hchild : gilbreathEntry a B.depth (B.left + h₁) =
          absDiff (gilbreathEntry a (B.depth - 1) (B.left + h₁))
                  (gilbreathEntry a (B.depth - 1) (B.left + (h₁ + 1))) := by
        have hd_eq : B.depth = (B.depth - 1) + 1 := by omega
        conv_lhs => rw [hd_eq, gilbreathEntry_succ]
        have hidx : B.left + h₁ + 1 = B.left + (h₁ + 1) := by omega
        rw [hidx]
      rw [hchild, hall_eq_rem h₁ (by omega), hall_eq_rem (h₁ + 1) (by omega), absDiff_self] at hval_d
      omega

/-- Upward `{0, d}`-triangle extraction from any location `(r₀, c₀)` attaining `d ≥ 1`. -/
theorem extract_zero_d_triangle {a : ℕ → ℕ} {r₀ c₀ d : ℕ}
    (hd : 1 ≤ d) (hatt₀ : gilbreathEntry a r₀ c₀ = d) :
    ∃ B : GilbreathBlock,
      1 ≤ B.len ∧
      B.depth + B.len - 1 = r₀ ∧
      B.left = c₀ ∧
      (∀ r c : ℕ, B.InTriangle r c → gilbreathEntry a r c = 0 ∨ gilbreathEntry a r c = d) ∧
      (B.depth = 0 ∨
        (1 ≤ B.depth ∧ ∃ h : ℕ, h < B.len + 1 ∧
          d < gilbreathEntry a (B.depth - 1) (B.left + h))) := by
  suffices hstep : ∀ t : ℕ, t ≤ r₀ →
      (∀ h : ℕ, h < t + 1 →
        gilbreathEntry a (r₀ - t) (c₀ + h) = 0 ∨ gilbreathEntry a (r₀ - t) (c₀ + h) = d) →
      (∃ h : ℕ, h < t + 1 ∧ gilbreathEntry a (r₀ - t) (c₀ + h) = d) →
      ∃ B : GilbreathBlock,
        1 ≤ B.len ∧ B.depth + B.len - 1 = r₀ ∧ B.left = c₀ ∧
        (∀ r c : ℕ, B.InTriangle r c → gilbreathEntry a r c = 0 ∨ gilbreathEntry a r c = d) ∧
        (B.depth = 0 ∨
          (1 ≤ B.depth ∧ ∃ h : ℕ, h < B.len + 1 ∧
            d < gilbreathEntry a (B.depth - 1) (B.left + h))) by
    refine hstep 0 (Nat.zero_le r₀) ?_ ⟨0, by omega, by simpa using hatt₀⟩
    intro h hh
    have h0 : h = 0 := by omega
    subst h0; exact Or.inr (by simpa using hatt₀)
  intro t
  induction hrem : r₀ - t using Nat.strong_induction_on generalizing t with
  | h rem ih =>
    intro htle htop hatt
    let Bcur : GilbreathBlock := ⟨r₀ - t, c₀, t + 1⟩
    have htop' : ∀ h : ℕ, h < Bcur.len →
        gilbreathEntry a Bcur.depth (Bcur.left + h) = 0 ∨
        gilbreathEntry a Bcur.depth (Bcur.left + h) = d := by
      intro h hh; simpa [Bcur, hrem] using htop h hh
    have hatt' : ∃ h : ℕ, h < Bcur.len ∧ gilbreathEntry a Bcur.depth (Bcur.left + h) = d := by
      obtain ⟨h, hh, hv⟩ := hatt
      exact ⟨h, hh, by simpa [Bcur, hrem] using hv⟩
    have htri : ∀ r c : ℕ, Bcur.InTriangle r c →
        gilbreathEntry a r c = 0 ∨ gilbreathEntry a r c = d :=
      fun _ _ hrc => Bcur.triangle_zero_d_of_top htop' hrc
    rcases Nat.eq_zero_or_pos rem with hrem0 | hrem_pos
    · refine ⟨Bcur, by dsimp [Bcur]; omega, by dsimp [Bcur]; omega, rfl, htri,
        Or.inl (by dsimp [Bcur]; omega)⟩
    · have hdepth1 : 1 ≤ Bcur.depth := by dsimp [Bcur]; omega
      rcases gilbreath_block_parentage_dichotomy hdepth1 hd htop' hatt' with hparent | hlarger
      · have ht1_le : t + 1 ≤ r₀ := by omega
        have hsub_eq : r₀ - t - 1 = r₀ - (t + 1) := by omega
        have htop_next : ∀ h : ℕ, h < (t + 1) + 1 →
            gilbreathEntry a (r₀ - (t + 1)) (c₀ + h) = 0 ∨
            gilbreathEntry a (r₀ - (t + 1)) (c₀ + h) = d := by
          intro h hh
          simpa [Bcur, hsub_eq] using hparent h hh
        have hatt_next : ∃ h : ℕ, h < (t + 1) + 1 ∧
            gilbreathEntry a (r₀ - (t + 1)) (c₀ + h) = d := by
          by_contra hno
          push Not at hno
          have hall0 : ∀ h : ℕ, h < (t + 1) + 1 →
              gilbreathEntry a (r₀ - (t + 1)) (c₀ + h) = 0 := by
            intro h hh
            rcases htop_next h hh with h0 | hd'
            · exact h0
            · exact absurd hd' (hno h hh)
          obtain ⟨h₁, hh₁, hd₁⟩ := hatt
          have hchild0 : gilbreathEntry a (r₀ - t) (c₀ + h₁) = 0 := by
            have heq : r₀ - t = (r₀ - (t + 1)) + 1 := by omega
            rw [heq, gilbreathEntry_succ]
            have hidx : c₀ + h₁ + 1 = c₀ + (h₁ + 1) := by omega
            rw [hidx, hall0 h₁ (by omega), hall0 (h₁ + 1) (by omega), absDiff_self]
          rw [hrem] at hchild0
          omega
        exact ih (r₀ - (t + 1)) (by omega) (t + 1) rfl ht1_le htop_next hatt_next
      · exact ⟨Bcur, by dsimp [Bcur]; omega, by dsimp [Bcur]; omega, rfl, htri,
          Or.inr ⟨hdepth1, hlarger⟩⟩

/-! ## Spatial towers in `∇_{(n - 1, 0)}`, Lemma 3.13 (Attainment), and Lemma 3.14 (Shadow) -/

/-- Bounded representation `(depth, left, len) ∈ Fin n × Fin n × Fin (n + 1)` of a block inside
`∇_{(n - 1, 0)}`. -/
abbrev BoundedBlock (n : ℕ) := Fin n × Fin n × Fin (n + 1)

/-- Coercion from `BoundedBlock n` to `GilbreathBlock`. -/
def BoundedBlock.toBlock {n : ℕ} (b : BoundedBlock n) : GilbreathBlock :=
  ⟨b.1.1, b.2.1.1, b.2.2.1⟩

/-- Validity predicate for a height-`k` spatial tower `B : Fin k → BoundedBlock n` in
`∇_{(n - 1, 0)}` (Chase–Hunter–Tao Definition 3.12, spatial axioms (i)–(iii)). -/
def IsValidSpatialTowerVec (n k : ℕ) (B : Fin k → BoundedBlock n) : Prop :=
  1 ≤ k ∧
  (∀ s : Fin k, 1 ≤ (B s).2.2.1) ∧
  (∀ h0 : 0 < k,
    (B ⟨0, h0⟩).1.1 + (B ⟨0, h0⟩).2.2.1 = n ∧ (B ⟨0, h0⟩).2.1.1 = 0) ∧
  (∀ s : ℕ, ∀ hs : s + 1 < k,
    (B ⟨s + 1, hs⟩).1.1 + (B ⟨s + 1, hs⟩).2.2.1 = (B ⟨s, Nat.lt_of_succ_lt hs⟩).1.1 ∧
    (B ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1 ≤ (B ⟨s + 1, hs⟩).2.1.1 ∧
    (B ⟨s + 1, hs⟩).2.1.1 ≤
      (B ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1 + (B ⟨s, Nat.lt_of_succ_lt hs⟩).2.2.1) ∧
  (∀ hk : 0 < k,
    (B ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).1.1 = 0 ∧
    (B ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).2.1.1 +
      (B ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩).2.2.1 ≤ n)

noncomputable instance instDecidableIsValidSpatialTowerVec (n k : ℕ) :
    DecidablePred (IsValidSpatialTowerVec n k) :=
  Classical.decPred _

/-- Finite set of all height-`k` spatial towers in `∇_{(n - 1, 0)}`. -/
noncomputable def spatialTowers (n k : ℕ) : Finset (Fin k → BoundedBlock n) :=
  Finset.univ.filter (IsValidSpatialTowerVec n k)

theorem mem_spatialTowers_iff (n k : ℕ) (B : Fin k → BoundedBlock n) :
    B ∈ spatialTowers n k ↔ IsValidSpatialTowerVec n k B := by
  simp [spatialTowers]

/-- Telescoping length sum of a valid spatial tower: `∑_{s=0}^{k-1} l_s = n`. -/
theorem spatialTower_sum_len {n k : ℕ} {B : Fin k → BoundedBlock n}
    (hB : IsValidSpatialTowerVec n k B) :
    ∑ s : Fin k, (B s).2.2.1 = n := by
  rcases hB with ⟨hk1, _, hbase, hstep, htop⟩
  have hk_pos : 0 < k := by omega
  have hpartial : ∀ m : ℕ, ∀ hm : m < k,
      (∑ s ∈ Finset.univ.filter (fun s : Fin k => s.1 ≤ m), (B s).2.2.1) +
        (B ⟨m, hm⟩).1.1 = n := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hfilt : Finset.univ.filter (fun s : Fin k => s.1 ≤ 0) = {⟨0, hm⟩} := by
        ext s; simp [Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton, add_comm]
      exact (hbase hk_pos).1
    | succ m ih =>
      intro hm
      have hsplit :
          Finset.univ.filter (fun s : Fin k => s.1 ≤ m + 1) =
            insert (⟨m + 1, hm⟩ : Fin k)
              (Finset.univ.filter (fun s : Fin k => s.1 ≤ m)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨m + 1, hm⟩ : Fin k) ∉
          Finset.univ.filter (fun s : Fin k => s.1 ≤ m) := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hprev := ih (Nat.lt_of_succ_lt hm)
      have htr := (hstep m hm).1
      omega
  have hlast := hpartial (k - 1) (Nat.sub_lt hk_pos Nat.one_pos)
  have hfilt_all :
      Finset.univ.filter (fun s : Fin k => s.1 ≤ k - 1) = Finset.univ := by
    ext s; simp; omega
  rw [hfilt_all, (htop hk_pos).1, Nat.add_zero] at hlast
  exact hlast

/-- **Chase–Hunter–Tao Large-Shadow Lemma (Lemma 3.14)**: for every valid spatial tower `B` in
`∇_{(n - 1, 0)}` and every column `m < n`, some triangle `∇^{B_s}` contains a point `(r, c)` with
left position `c = m` or right position `r + c = m`. -/
theorem spatialTower_shadow_cover {n k : ℕ} {B : Fin k → BoundedBlock n}
    (hB : IsValidSpatialTowerVec n k B) (m : ℕ) (hm : m < n) :
    (∃ (s : Fin k) (r : ℕ), (B s).toBlock.InTriangle r m) ∨
    (∃ (s : Fin k) (r c : ℕ), (B s).toBlock.InTriangle r c ∧ r + c = m) := by
  rcases hB with ⟨hk1, hlen, hbase, hstep, htop⟩
  have hk_pos : 0 < k := by omega
  have hinv : ∀ t : ℕ, ∀ ht : t < k,
      (∃ (s : Fin k) (r : ℕ), (B s).toBlock.InTriangle r m) ∨
      (∃ (s : Fin k) (r c : ℕ), (B s).toBlock.InTriangle r c ∧ r + c = m) ∨
      ((B ⟨t, ht⟩).2.1.1 ≤ m ∧
        m < (B ⟨t, ht⟩).1.1 + (B ⟨t, ht⟩).2.1.1 + (B ⟨t, ht⟩).2.2.1) := by
    intro t
    induction t with
    | zero =>
      intro ht
      right; right
      have hb := hbase hk_pos
      omega
    | succ t ih =>
      intro ht
      have ht_prev : t < k := Nat.lt_of_succ_lt ht
      rcases ih ht_prev with hL | hR | ⟨hlo, hhi⟩
      · exact Or.inl hL
      · exact Or.inr (Or.inl hR)
      · have htr := hstep t ht
        have hl_pos := hlen ⟨t, ht_prev⟩
        by_cases hmL : m < (B ⟨t, ht_prev⟩).2.1.1 + (B ⟨t, ht_prev⟩).2.2.1
        · left
          refine ⟨⟨t, ht_prev⟩, (B ⟨t, ht_prev⟩).1.1, ?_⟩
          dsimp [BoundedBlock.toBlock, GilbreathBlock.InTriangle]
          omega
        · by_cases hmR : (B ⟨t, ht_prev⟩).1.1 + (B ⟨t, ht_prev⟩).2.1.1 ≤ m
          · right; left
            refine ⟨⟨t, ht_prev⟩, (B ⟨t, ht_prev⟩).1.1, m - (B ⟨t, ht_prev⟩).1.1, ?_, by omega⟩
            dsimp [BoundedBlock.toBlock, GilbreathBlock.InTriangle]
            omega
          · right; right
            omega
  let slast : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
  rcases hinv (k - 1) slast.2 with hL | hR | ⟨hlo, hhi⟩
  · exact Or.inl hL
  · exact Or.inr hR
  · left
    have hd0 : (B slast).1.1 = 0 := (htop hk_pos).1
    have hl_pos : 1 ≤ (B slast).2.2.1 := hlen slast
    change ∃ (s : Fin k) (r : ℕ), (B s).toBlock.InTriangle r m
    refine ⟨slast, 0, ?_⟩
    dsimp [BoundedBlock.toBlock, GilbreathBlock.InTriangle]
    have hhi' : m < (B slast).1.1 + (B slast).2.1.1 + (B slast).2.2.1 := hhi
    have hlo' : (B slast).2.1.1 ≤ m := hlo
    omega

/-- **Chase–Hunter–Tao Attained-Tower Lemma (Lemma 3.13)**: if `a_0, ..., a_{n-1} ≤ D` (`1 ≤ n`)
and `2 ≤ gilbreathEntry a (n - 1) 0`, then `a` attains a valid spatial tower of height `k`
(`1 ≤ k ≤ D - 1`) with a `k`-element subset `V ⊆ {2, ..., D}` of strictly increasing values. -/
theorem attained_tower_of_apex_gt_one {a : ℕ → ℕ} {n D : ℕ}
    (hn : 1 ≤ n)
    (hD : ∀ j : ℕ, j < n → a j ≤ D)
    (hapex : 2 ≤ gilbreathEntry a (n - 1) 0) :
    ∃ (k : ℕ) (B : Fin k → BoundedBlock n)
      (V : Finset ℕ) (hV : V.card = k),
      B ∈ spatialTowers n k ∧
      V ⊆ Finset.Icc 2 D ∧
      ∀ (s : Fin k) (r c : ℕ), (B s).toBlock.InTriangle r c →
        gilbreathEntry a r c = 0 ∨
        gilbreathEntry a r c = (V.orderEmbOfFin hV s) := by
  have hall_le_D : ∀ r c : ℕ, r + c < n → gilbreathEntry a r c ≤ D := by
    intro r c _
    exact gilbreathEntry_le_of_le (fun j _ hj2 => hD j (by omega))
  have hchain : ∀ (r₀ c₀ d : ℕ), r₀ + c₀ < n → 2 ≤ d → d ≤ D →
      gilbreathEntry a r₀ c₀ = d →
      ∃ L : List (GilbreathBlock × ℕ),
        1 ≤ L.length ∧
        (∀ idx : ℕ, ∀ hidx : idx < L.length,
          1 ≤ (L[idx]).1.len ∧ (L[idx]).1.depth < n ∧ (L[idx]).1.left < n ∧ (L[idx]).1.len ≤ n ∧
          2 ≤ (L[idx]).2 ∧ (L[idx]).2 ≤ D ∧
          (∀ r c : ℕ, (L[idx]).1.InTriangle r c →
            gilbreathEntry a r c = 0 ∨ gilbreathEntry a r c = (L[idx]).2)) ∧
        (∀ h0 : 0 < L.length,
          (L[0]).1.depth + (L[0]).1.len = r₀ + 1 ∧ (L[0]).1.left = c₀ ∧ (L[0]).2 = d) ∧
        (∀ idx : ℕ, ∀ hidx : idx + 1 < L.length,
          (L[idx + 1]).1.depth + (L[idx + 1]).1.len = (L[idx]).1.depth ∧
          (L[idx]).1.left ≤ (L[idx + 1]).1.left ∧
          (L[idx + 1]).1.left ≤ (L[idx]).1.left + (L[idx]).1.len ∧
          (L[idx]).2 < (L[idx + 1]).2) ∧
        (∀ hlast : L.length - 1 < L.length,
          (L[L.length - 1]).1.depth = 0 ∧
          (L[L.length - 1]).1.left + (L[L.length - 1]).1.len ≤ n) := by
    intro r₀ c₀ d
    induction hbudget : D - d using Nat.strong_induction_on generalizing r₀ c₀ d with
    | h budget ih =>
      intro hrc hd2 hdD hatt
      obtain ⟨B₀, hlen₀, hbot₀, hleft₀, htri₀, hstop⟩ :=
        extract_zero_d_triangle (a := a) (r₀ := r₀) (c₀ := c₀) (d := d) (by omega) hatt
      have hB₀_depth : B₀.depth < n := by omega
      have hB₀_left : B₀.left < n := by omega
      have hB₀_len : B₀.len ≤ n := by omega
      rcases hstop with hdepth0 | ⟨hdepth1, h₁, hh₁_lt, hgt_d⟩
      · refine ⟨[(B₀, d)], by simp, ?_, ?_, ?_, ?_⟩
        · intro idx hidx
          have h0 : idx = 0 := by simp at hidx; omega
          subst h0
          exact ⟨hlen₀, hB₀_depth, hB₀_left, hB₀_len, hd2, hdD, htri₀⟩
        · intro _
          exact ⟨by simp; omega, hleft₀, rfl⟩
        · intro idx hidx; simp at hidx
        · intro _
          simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero]
          exact ⟨hdepth0, by omega⟩
      · set r₁ := B₀.depth - 1
        set c₁ := B₀.left + h₁
        set d₁ := gilbreathEntry a r₁ c₁
        have hrc₁ : r₁ + c₁ < n := by omega
        have hd₁_le : d₁ ≤ D := hall_le_D r₁ c₁ hrc₁
        obtain ⟨L₁, hL₁_len, hL₁_mem, hL₁_head, hL₁_step, hL₁_last⟩ :=
          ih (D - d₁) (by omega) r₁ c₁ d₁ rfl hrc₁ (by omega) hd₁_le rfl
        refine ⟨(B₀, d) :: L₁, by simp, ?_, ?_, ?_, ?_⟩
        · intro idx hidx
          rcases idx with _ | idx
          · simp only [List.getElem_cons_zero]
            exact ⟨hlen₀, hB₀_depth, hB₀_left, hB₀_len, hd2, hdD, htri₀⟩
          · simp only [List.length_cons] at hidx
            simp only [List.getElem_cons_succ]
            exact hL₁_mem idx (by omega)
        · intro _
          exact ⟨by simp; omega, hleft₀, rfl⟩
        · intro idx hidx
          simp only [List.length_cons] at hidx
          rcases idx with _ | idx
          · simp only [Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ]
            have hh := hL₁_head (by omega)
            refine ⟨?_, ?_, ?_, ?_⟩
            · have : r₁ + 1 = B₀.depth := by omega
              omega
            · omega
            · omega
            · omega
          · simp only [List.getElem_cons_succ]
            exact hL₁_step idx (by omega)
        · intro _
          have hlen_cons : ((B₀, d) :: L₁).length - 1 = (L₁.length - 1) + 1 := by
            simp; omega
          simp only [hlen_cons, List.getElem_cons_succ]
          exact hL₁_last (by omega)
  set d₀ := gilbreathEntry a (n - 1) 0
  have hd₀_le : d₀ ≤ D := hall_le_D (n - 1) 0 (by omega)
  obtain ⟨L, hL_len, hL_mem, hL_head, hL_step, hL_last⟩ :=
    hchain (n - 1) 0 d₀ (by omega) hapex hd₀_le rfl
  let k := L.length
  have hk_pos : 0 < k := by dsimp [k]; omega
  let B : Fin k → BoundedBlock n := fun s =>
    let hp := hL_mem s.1 s.2
    (⟨(L[s.1]).1.depth, hp.2.1⟩, ⟨(L[s.1]).1.left, hp.2.2.1⟩,
     ⟨(L[s.1]).1.len, Nat.lt_succ_of_le hp.2.2.2.1⟩)
  have hvals_strict : StrictMono (fun s : Fin k => (L[s.1]).2) := by
    have hstep_val : ∀ m : ℕ, ∀ hm : m + 1 < k, (L[m]).2 < (L[m + 1]).2 :=
      fun m hm => (hL_step m hm).2.2.2
    intro s₁ s₂ hs
    have hlt_nat : ∀ a₀ b₀ : ℕ, (hab : a₀ < b₀) → ∀ hb : b₀ < k,
        (L[a₀]'(lt_trans hab hb)).2 < (L[b₀]'hb).2 := by
      intro a₀ b₀ hab
      induction b₀ with
      | zero => omega
      | succ b₀ ihb =>
        intro hb
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
        · exact lt_trans (ihb hlt (Nat.lt_of_succ_lt hb)) (hstep_val b₀ hb)
        · exact hstep_val a₀ hb
    exact hlt_nat s₁.1 s₂.1 hs s₂.2
  let V : Finset ℕ := Finset.univ.image (fun s : Fin k => (L[s.1]).2)
  have hV_card : V.card = k := by
    rw [Finset.card_image_of_injective _ hvals_strict.injective, Finset.card_fin]
  have hV_sub : V ⊆ Finset.Icc 2 D := by
    intro v hv
    simp only [V, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨s, rfl⟩ := hv
    have hp := hL_mem s.1 s.2
    exact Finset.mem_Icc.mpr ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
  have hV_emb : ∀ s : Fin k, V.orderEmbOfFin hV_card s = (L[s.1]).2 := by
    have hEq : (fun s : Fin k => (V.orderEmbOfFin hV_card s : ℕ)) =
        (fun s : Fin k => (L[s.1]).2) := by
      rw [← StrictMono.range_inj_of_wellFoundedLT
        (V.orderEmbOfFin hV_card).strictMono hvals_strict]
      rw [Finset.range_orderEmbOfFin]
      ext v; simp [V]
    intro s; exact congrFun hEq s
  have hB_valid : IsValidSpatialTowerVec n k B := by
    refine ⟨hL_len, fun s => (hL_mem s.1 s.2).1, ?_, ?_, ?_⟩
    · intro h0
      have hh := hL_head hk_pos
      exact ⟨by dsimp [B]; omega, hh.2.1⟩
    · intro s hs
      have hrel := hL_step s hs
      exact ⟨hrel.1, hrel.2.1, hrel.2.2.1⟩
    · intro _
      exact hL_last (by omega)
  refine ⟨k, B, V, hV_card, (mem_spatialTowers_iff n k B).mpr hB_valid, hV_sub, ?_⟩
  intro s r c hrc
  rw [hV_emb s]
  exact (hL_mem s.1 s.2).2.2.2.2.2.2 r c hrc

/-! ## Constructive stars-and-bars tower injections and sharpened tower-count bounds -/

/-- General stars-and-bars injection: any finite family of tuples `u : α → Fin (m + 1) → ℕ`
whose coordinates sum to `S` and distinguish elements of `F : Finset α` has cardinality at most
`(S + m).choose m`. -/
theorem card_le_choose_of_sum_eq {α : Type*} [DecidableEq α]
    (F : Finset α) (m S : ℕ) (u : α → Fin (m + 1) → ℕ)
    (hsum : ∀ x ∈ F, ∑ t : Fin (m + 1), u x t = S)
    (hinj : Set.InjOn u (F : Set α)) :
    F.card ≤ (S + m).choose m := by
  let bar : α → Fin m → ℕ := fun x j =>
    (∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => t.1 ≤ j.1), u x t) + j.1
  have hbar_lt : ∀ x ∈ F, ∀ j : Fin m, bar x j < S + m := by
    intro x hx j
    have hsub :
        ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => t.1 ≤ j.1), u x t ≤
          ∑ t : Fin (m + 1), u x t :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [hsum x hx] at hsub
    have hj : j.1 < m := j.2
    dsimp [bar]; omega
  let barFin : (x : α) → x ∈ F → Fin m → Fin (S + m) :=
    fun x hx j => ⟨bar x j, hbar_lt x hx j⟩
  have hbar_strict : ∀ (x : α) (hx : x ∈ F), StrictMono (barFin x hx) := by
    intro x hx j₁ j₂ hj
    change bar x j₁ < bar x j₂
    have hsub :
        ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => t.1 ≤ j₁.1), u x t ≤
          ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => t.1 ≤ j₂.1), u x t := by
      refine Finset.sum_le_sum_of_subset (fun t ht => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have : j₁.1 < j₂.1 := hj
      omega
    have : j₁.1 < j₂.1 := hj
    dsimp [bar]; omega
  let enc : α → Finset (Fin (S + m)) := fun x =>
    if hx : x ∈ F then Finset.univ.image (barFin x hx) else ∅
  have henc_mem : ∀ x ∈ F, enc x ∈ Finset.powersetCard m (Finset.univ : Finset (Fin (S + m))) := by
    intro x hx
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have henc_eq : enc x = Finset.univ.image (barFin x hx) :=
      dite_eq_left_of_eq_true (eq_true hx)
    rw [henc_eq, Finset.card_image_of_injective _ (hbar_strict x hx).injective, Finset.card_fin]
  have henc_inj : Set.InjOn enc (F : Set α) := by
    intro x hx y hy hEq
    have hx_eq : enc x = Finset.univ.image (barFin x hx) :=
      dite_eq_left_of_eq_true (eq_true hx)
    have hy_eq : enc y = Finset.univ.image (barFin y hy) :=
      dite_eq_left_of_eq_true (eq_true hy)
    rw [hx_eq, hy_eq] at hEq
    have hrange : Set.range (barFin x hx) = Set.range (barFin y hy) := by
      ext z; simpa using Finset.ext_iff.mp hEq z
    have hfun : barFin x hx = barFin y hy :=
      (StrictMono.range_inj_of_wellFoundedLT (hbar_strict x hx) (hbar_strict y hy)).mp hrange
    have hpart : ∀ r : ℕ, r ≤ m →
        ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => t.1 ≤ r), u x t =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => t.1 ≤ r), u y t := by
      intro r hr
      rcases Nat.lt_or_eq_of_le hr with hlt | heq
      · have hv := congrArg Fin.val (congrFun hfun ⟨r, hlt⟩)
        dsimp [barFin, bar] at hv; omega
      · rw [heq]
        have hfull : Finset.univ.filter (fun t : Fin (m + 1) => t.1 ≤ m) = Finset.univ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Nat.le_of_lt_succ t.2
        rw [hfull, hsum x hx, hsum y hy]
    have hu_eq : u x = u y := by
      funext t
      rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
      · have hp0 := hpart 0 (Nat.zero_le m)
        have hf0 : Finset.univ.filter (fun s : Fin (m + 1) => s.1 ≤ 0) =
            {⟨0, Nat.zero_lt_succ m⟩} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hf0, Finset.sum_singleton, Finset.sum_singleton] at hp0
        have ht_eq : t = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext ht0
        rw [ht_eq]; exact hp0
      · have hp1 := hpart t.1 (Nat.le_of_lt_succ t.2)
        have hp2 := hpart (t.1 - 1) (by omega)
        have hsplit :
            Finset.univ.filter (fun s : Fin (m + 1) => s.1 ≤ t.1) =
              insert t (Finset.univ.filter (fun s : Fin (m + 1) => s.1 ≤ t.1 - 1)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : t ∉ Finset.univ.filter (fun s : Fin (m + 1) => s.1 ≤ t.1 - 1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot, hp2] at hp1
        omega
    exact hinj hx hy hu_eq
  calc
    F.card ≤ (Finset.powersetCard m (Finset.univ : Finset (Fin (S + m)))).card :=
      Finset.card_le_card_of_injOn enc henc_mem henc_inj
    _ = (S + m).choose m := by simp

/-- Valid spatial towers are uniquely determined by their length tuple `l_s = (B s).2.2.1` and
horizontal shifts `Δ_s = (B (s + 1)).2.1.1 - (B s).2.1.1`. -/
private theorem spatialTower_eq_of_len_and_shift {n k : ℕ}
    {B₁ B₂ : Fin k → BoundedBlock n}
    (hB₁ : IsValidSpatialTowerVec n k B₁) (hB₂ : IsValidSpatialTowerVec n k B₂)
    (hlen : ∀ s : Fin k, (B₁ s).2.2.1 = (B₂ s).2.2.1)
    (hshift : ∀ (s : ℕ) (hs : s + 1 < k),
      (B₁ ⟨s + 1, hs⟩).2.1.1 - (B₁ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1 =
      (B₂ ⟨s + 1, hs⟩).2.1.1 - (B₂ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1) :
    B₁ = B₂ := by
  have hleft : ∀ (s : ℕ) (hs : s < k), (B₁ ⟨s, hs⟩).2.1.1 = (B₂ ⟨s, hs⟩).2.1.1 := by
    intro s
    induction s with
    | zero =>
      intro hs
      rw [(hB₁.2.2.1 hs).2, (hB₂.2.2.1 hs).2]
    | succ s ih =>
      intro hs
      have hprev := ih (Nat.lt_of_succ_lt hs)
      have hle₁ := (hB₁.2.2.2.1 s hs).2.1
      have hle₂ := (hB₂.2.2.2.1 s hs).2.1
      have hsh := hshift s hs
      omega
  have hdepth : ∀ (s : ℕ) (hs : s < k), (B₁ ⟨s, hs⟩).1.1 = (B₂ ⟨s, hs⟩).1.1 := by
    intro s
    induction s with
    | zero =>
      intro hs
      have hb₁ := (hB₁.2.2.1 hs).1
      have hb₂ := (hB₂.2.2.1 hs).1
      have hl0 := hlen ⟨0, hs⟩
      omega
    | succ s ih =>
      intro hs
      have hprev := ih (Nat.lt_of_succ_lt hs)
      have htr₁ := (hB₁.2.2.2.1 s hs).1
      have htr₂ := (hB₂.2.2.2.1 s hs).1
      have hls := hlen ⟨s + 1, hs⟩
      omega
  funext s
  refine Prod.ext (Fin.ext (hdepth s.1 s.2)) (Prod.ext (Fin.ext (hleft s.1 s.2)) (Fin.ext (hlen s)))

/-- Non-dependent encoding vector for `spatialTowers_card_le_choose_two_mul`. -/
private def towerCode1 {n k : ℕ} (hk : 1 ≤ k) (B : Fin k → BoundedBlock n)
    (t : Fin (2 * k - 2 + 1)) : ℕ :=
  let s := t.1 / 2
  if hs1 : s + 1 < k then
    let Δ := (B ⟨s + 1, hs1⟩).2.1.1 - (B ⟨s, Nat.lt_of_succ_lt hs1⟩).2.1.1
    if t.1 % 2 = 0 then Δ else (B ⟨s, Nat.lt_of_succ_lt hs1⟩).2.2.1 - Δ
  else
    (B ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).2.2.1 - 1

private theorem towerCode1_even {n k : ℕ} (hk : 1 ≤ k) (B : Fin k → BoundedBlock n)
    (r : ℕ) (hr : r + 1 < k) :
    towerCode1 hk B ⟨2 * r, by omega⟩ =
      (B ⟨r + 1, hr⟩).2.1.1 - (B ⟨r, Nat.lt_of_succ_lt hr⟩).2.1.1 := by
  dsimp [towerCode1]
  have hdiv : (2 * r) / 2 = r := by omega
  have hmod : (2 * r) % 2 = 0 := by omega
  simp only [hdiv, hr, ↓reduceDIte, hmod, ↓reduceIte]

private theorem towerCode1_odd {n k : ℕ} (hk : 1 ≤ k) (B : Fin k → BoundedBlock n)
    (r : ℕ) (hr : r + 1 < k) :
    towerCode1 hk B ⟨2 * r + 1, by omega⟩ =
      (B ⟨r, Nat.lt_of_succ_lt hr⟩).2.2.1 -
        ((B ⟨r + 1, hr⟩).2.1.1 - (B ⟨r, Nat.lt_of_succ_lt hr⟩).2.1.1) := by
  dsimp [towerCode1]
  have hdiv : (2 * r + 1) / 2 = r := by omega
  have hmod : ¬ ((2 * r + 1) % 2 = 0) := by omega
  simp only [hdiv, hr, ↓reduceDIte, hmod, ↓reduceIte]

private theorem towerCode1_last {n k : ℕ} (hk : 1 ≤ k) (B : Fin k → BoundedBlock n) :
    towerCode1 hk B ⟨2 * (k - 1), by omega⟩ =
      (B ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).2.2.1 - 1 := by
  dsimp [towerCode1]
  have hdiv : (2 * (k - 1)) / 2 = k - 1 := by omega
  have hnot : ¬ ((k - 1) + 1 < k) := by omega
  simp only [hdiv, hnot, ↓reduceDIte]

/-- **First Sharpened Spatial-Tower Upper Bound**: for `1 ≤ k` and `1 ≤ n`,
`(spatialTowers n k).card ≤ (n + 2 * k - 3).choose (2 * k - 2)`. -/
theorem spatialTowers_card_le_choose_two_mul {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (spatialTowers n k).card ≤ (n + 2 * k - 3).choose (2 * k - 2) := by
  let m := 2 * k - 2
  have hsum : ∀ B ∈ spatialTowers n k, ∑ t : Fin (m + 1), towerCode1 hk B t = n - 1 := by
    intro B hB
    have hBv := (mem_spatialTowers_iff n k B).mp hB
    have hlen_sum := spatialTower_sum_len hBv
    have hsplit_pair : ∀ r : ℕ, r ≤ k - 1 →
        ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * r), towerCode1 hk B t =
          ∑ s ∈ Finset.univ.filter (fun s : Fin k => s.1 < r), (B s).2.2.1 := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hr_lt : r + 1 < k := by omega
        have hr0 : r < k := Nat.lt_of_succ_lt hr_lt
        let t0 : Fin (m + 1) := ⟨2 * r, by dsimp [m]; omega⟩
        let t1 : Fin (m + 1) := ⟨2 * r + 1, by dsimp [m]; omega⟩
        have hfiltL :
            Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * (r + 1)) =
              insert t1 (insert t0 (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * r))) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, t0, t1]; omega
        have hn1 : t1 ∉ insert t0 (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * r)) := by
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.ext_iff, t0, t1]; omega
        have hn0 : t0 ∉ Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * r) := by
          simp [t0]
        rw [hfiltL, Finset.sum_insert hn1, Finset.sum_insert hn0, ih (by omega)]
        have hfiltR :
            Finset.univ.filter (fun s : Fin k => s.1 < r + 1) =
              insert (⟨r, hr0⟩ : Fin k) (Finset.univ.filter (fun s : Fin k => s.1 < r)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnr : (⟨r, hr0⟩ : Fin k) ∉ Finset.univ.filter (fun s : Fin k => s.1 < r) := by simp
        rw [hfiltR, Finset.sum_insert hnr]
        have htr := hBv.2.2.2.1 r hr_lt
        rw [towerCode1_even hk B r hr_lt, towerCode1_odd hk B r hr_lt]
        omega
    let tlast : Fin (m + 1) := ⟨2 * (k - 1), by dsimp [m]; omega⟩
    have hunivL : (Finset.univ : Finset (Fin (m + 1))) =
        insert tlast (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * (k - 1))) := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        true_iff, Fin.ext_iff]
      have := t.2; dsimp [tlast, m] at *; omega
    have hnotL : tlast ∉ Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * (k - 1)) := by
      simp [tlast]
    rw [hunivL, Finset.sum_insert hnotL, hsplit_pair (k - 1) (le_refl _)]
    let slast : Fin k := ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
    have hunivR : (Finset.univ : Finset (Fin k)) =
        insert slast (Finset.univ.filter (fun s : Fin k => s.1 < k - 1)) := by
      ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        true_iff, Fin.ext_iff]
      have := s.2; dsimp [slast] at *; omega
    have hnotR : slast ∉ Finset.univ.filter (fun s : Fin k => s.1 < k - 1) := by simp [slast]
    have hsplitR :
        ∑ s : Fin k, (B s).2.2.1 =
          (B slast).2.2.1 +
            ∑ s ∈ Finset.univ.filter (fun s : Fin k => s.1 < k - 1), (B s).2.2.1 := by
      conv_lhs => rw [hunivR, Finset.sum_insert hnotR]
    have hl_pos : 1 ≤ (B slast).2.2.1 := hBv.2.1 slast
    have hlast_val : towerCode1 hk B tlast = (B slast).2.2.1 - 1 := towerCode1_last hk B
    rw [hlast_val]
    set S_rest := ∑ s ∈ Finset.univ.filter (fun s : Fin k => s.1 < k - 1), (B s).2.2.1
    omega
  have hinj : Set.InjOn (towerCode1 hk) (spatialTowers n k : Set (Fin k → BoundedBlock n)) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    have hv₁ := (mem_spatialTowers_iff n k B₁).mp hB₁
    have hv₂ := (mem_spatialTowers_iff n k B₂).mp hB₂
    have hshift : ∀ (s : ℕ) (hs : s + 1 < k),
        (B₁ ⟨s + 1, hs⟩).2.1.1 - (B₁ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1 =
        (B₂ ⟨s + 1, hs⟩).2.1.1 - (B₂ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1 := by
      intro s hs
      have he0 := congrFun hEq ⟨2 * s, by omega⟩
      rwa [towerCode1_even hk B₁ s hs, towerCode1_even hk B₂ s hs] at he0
    refine spatialTower_eq_of_len_and_shift hv₁ hv₂ (fun s => ?_) hshift
    rcases s with ⟨sval, hslt⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hslt) with hlt | heq
    · have hs1 : sval + 1 < k := by omega
      have he0 := hshift sval hs1
      have he1 := congrFun hEq ⟨2 * sval + 1, by omega⟩
      rw [towerCode1_odd hk B₁ sval hs1, towerCode1_odd hk B₂ sval hs1] at he1
      have htr₁ := (hv₁.2.2.2.1 sval hs1).2.2
      have htr₂ := (hv₂.2.2.2.1 sval hs1).2.2
      change (B₁ ⟨sval, Nat.lt_of_succ_lt hs1⟩).2.2.1 = (B₂ ⟨sval, Nat.lt_of_succ_lt hs1⟩).2.2.1
      omega
    · subst heq
      have hel := congrFun hEq ⟨2 * (k - 1), by omega⟩
      rw [towerCode1_last hk B₁, towerCode1_last hk B₂] at hel
      have hl₁ := hv₁.2.1 ⟨k - 1, hslt⟩
      have hl₂ := hv₂.2.1 ⟨k - 1, hslt⟩
      change (B₁ ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).2.2.1 =
        (B₂ ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).2.2.1
      change 1 ≤ (B₁ ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).2.2.1 at hl₁
      change 1 ≤ (B₂ ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).2.2.1 at hl₂
      omega
  have hbound := card_le_choose_of_sum_eq (spatialTowers n k) m (n - 1) (towerCode1 hk) hsum hinj
  have hidx : n - 1 + m = n + 2 * k - 3 := by dsimp [m]; omega
  rw [hidx] at hbound
  exact hbound

/-- Sign-reduced encoding vector for `spatialTowers_card_le_pow_two_mul_choose`. -/
private def towerCode2 {n k : ℕ} (hk : 1 ≤ k) (B : Fin k → BoundedBlock n)
    (t : Fin (2 * k - 2 + 1)) : ℕ :=
  let s := t.1 / 2
  if hs1 : s + 1 < k then
    let Δ := (B ⟨s + 1, hs1⟩).2.1.1 - (B ⟨s, Nat.lt_of_succ_lt hs1⟩).2.1.1
    if 1 ≤ Δ then
      if t.1 % 2 = 0 then Δ - 1 else (B ⟨s, Nat.lt_of_succ_lt hs1⟩).2.2.1 - Δ
    else
      if t.1 % 2 = 0 then 0 else (B ⟨s, Nat.lt_of_succ_lt hs1⟩).2.2.1 - 1
  else
    (B ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).2.2.1 - 1

private theorem towerCode2_even {n k : ℕ} (hk : 1 ≤ k) (B : Fin k → BoundedBlock n)
    (r : ℕ) (hr : r + 1 < k) :
    towerCode2 hk B ⟨2 * r, by omega⟩ =
      let Δ := (B ⟨r + 1, hr⟩).2.1.1 - (B ⟨r, Nat.lt_of_succ_lt hr⟩).2.1.1
      if 1 ≤ Δ then Δ - 1 else 0 := by
  dsimp [towerCode2]
  have hdiv : (2 * r) / 2 = r := by omega
  have hmod : (2 * r) % 2 = 0 := by omega
  simp only [hdiv, hr, ↓reduceDIte, hmod, ↓reduceIte]

private theorem towerCode2_odd {n k : ℕ} (hk : 1 ≤ k) (B : Fin k → BoundedBlock n)
    (r : ℕ) (hr : r + 1 < k) :
    towerCode2 hk B ⟨2 * r + 1, by omega⟩ =
      let Δ := (B ⟨r + 1, hr⟩).2.1.1 - (B ⟨r, Nat.lt_of_succ_lt hr⟩).2.1.1
      if 1 ≤ Δ then (B ⟨r, Nat.lt_of_succ_lt hr⟩).2.2.1 - Δ
      else (B ⟨r, Nat.lt_of_succ_lt hr⟩).2.2.1 - 1 := by
  dsimp [towerCode2]
  have hdiv : (2 * r + 1) / 2 = r := by omega
  have hmod : ¬ ((2 * r + 1) % 2 = 0) := by omega
  simp only [hdiv, hr, ↓reduceDIte, hmod, ↓reduceIte]

private theorem towerCode2_last {n k : ℕ} (hk : 1 ≤ k) (B : Fin k → BoundedBlock n) :
    towerCode2 hk B ⟨2 * (k - 1), by omega⟩ =
      (B ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).2.2.1 - 1 := by
  dsimp [towerCode2]
  have hdiv : (2 * (k - 1)) / 2 = k - 1 := by omega
  have hnot : ¬ ((k - 1) + 1 < k) := by omega
  simp only [hdiv, hnot, ↓reduceDIte]

/-- **Second Sharpened Spatial-Tower Upper Bound**: for `1 ≤ k ≤ n`,
`(spatialTowers n k).card ≤ 2 ^ (k - 1) * (n + k - 2).choose (2 * k - 2)`. -/
theorem spatialTowers_card_le_pow_two_mul_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (spatialTowers n k).card ≤ 2 ^ (k - 1) * (n + k - 2).choose (2 * k - 2) := by
  let signMap : (Fin k → BoundedBlock n) → (Fin (k - 1) → Bool) := fun B s =>
    decide (1 ≤ (B ⟨s.1 + 1, by omega⟩).2.1.1 - (B ⟨s.1, by omega⟩).2.1.1)
  have hpart :
      (spatialTowers n k).card =
        ∑ ε : Fin (k - 1) → Bool,
          ((spatialTowers n k).filter (fun B => signMap B = ε)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext B; simp
    · intro ε₁ _ ε₂ _ hne
      exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2))
  rw [hpart]
  have hfiber : ∀ ε : Fin (k - 1) → Bool,
      ((spatialTowers n k).filter (fun B => signMap B = ε)).card ≤
        (n + k - 2).choose (2 * k - 2) := by
    intro ε
    let F := (spatialTowers n k).filter (fun B => signMap B = ε)
    let m := 2 * k - 2
    have hsum : ∀ B ∈ F, ∑ t : Fin (m + 1), towerCode2 hk B t = n - k := by
      intro B hBF
      have hBv := (mem_spatialTowers_iff n k B).mp (Finset.mem_filter.mp hBF).1
      have hlen_sum := spatialTower_sum_len hBv
      have hsplit_pair : ∀ r : ℕ, r ≤ k - 1 →
          ∑ t ∈ Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * r), towerCode2 hk B t =
            ∑ s ∈ Finset.univ.filter (fun s : Fin k => s.1 < r), ((B s).2.2.1 - 1) := by
        intro r hr
        induction r with
        | zero => simp
        | succ r ih =>
          have hr_lt : r + 1 < k := by omega
          have hr0 : r < k := Nat.lt_of_succ_lt hr_lt
          let t0 : Fin (m + 1) := ⟨2 * r, by dsimp [m]; omega⟩
          let t1 : Fin (m + 1) := ⟨2 * r + 1, by dsimp [m]; omega⟩
          have hfiltL :
              Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * (r + 1)) =
                insert t1 (insert t0 (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * r))) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, t0, t1]; omega
          have hn1 : t1 ∉ insert t0 (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * r)) := by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff, t0, t1]; omega
          have hn0 : t0 ∉ Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * r) := by
            simp [t0]
          rw [hfiltL, Finset.sum_insert hn1, Finset.sum_insert hn0, ih (by omega)]
          have hfiltR :
              Finset.univ.filter (fun s : Fin k => s.1 < r + 1) =
                insert (⟨r, hr0⟩ : Fin k) (Finset.univ.filter (fun s : Fin k => s.1 < r)) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnr : (⟨r, hr0⟩ : Fin k) ∉ Finset.univ.filter (fun s : Fin k => s.1 < r) := by simp
          rw [hfiltR, Finset.sum_insert hnr]
          have htr := (hBv.2.2.2.1 r hr_lt).2.2
          have hlr := hBv.2.1 ⟨r, hr0⟩
          rw [towerCode2_even hk B r hr_lt, towerCode2_odd hk B r hr_lt]
          dsimp only
          split_ifs <;> omega
      let tlast : Fin (m + 1) := ⟨2 * (k - 1), by dsimp [m]; omega⟩
      have hunivL : (Finset.univ : Finset (Fin (m + 1))) =
          insert tlast (Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * (k - 1))) := by
        ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          true_iff, Fin.ext_iff]
        have := t.2; dsimp [tlast, m] at *; omega
      have hnotL : tlast ∉ Finset.univ.filter (fun t : Fin (m + 1) => t.1 < 2 * (k - 1)) := by
        simp [tlast]
      rw [hunivL, Finset.sum_insert hnotL, hsplit_pair (k - 1) (le_refl _)]
      let slast : Fin k := ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
      have hunivR : (Finset.univ : Finset (Fin k)) =
          insert slast (Finset.univ.filter (fun s : Fin k => s.1 < k - 1)) := by
        ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          true_iff, Fin.ext_iff]
        have := s.2; dsimp [slast] at *; omega
      have hnotR : slast ∉ Finset.univ.filter (fun s : Fin k => s.1 < k - 1) := by simp [slast]
      have hsum_sub1 :
          (∑ s : Fin k, ((B s).2.2.1 - 1)) + k = ∑ s : Fin k, (B s).2.2.1 := by
        have hpt : ∑ s : Fin k, ((B s).2.2.1 - 1 + 1) = ∑ s : Fin k, (B s).2.2.1 := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          have := hBv.2.1 s; omega
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at hpt
        exact hpt
      have hrewR :
          ∑ s : Fin k, ((B s).2.2.1 - 1) =
            ((B slast).2.2.1 - 1) +
              ∑ s ∈ Finset.univ.filter (fun s : Fin k => s.1 < k - 1), ((B s).2.2.1 - 1) := by
        conv_lhs => rw [hunivR, Finset.sum_insert hnotR]
      have hlast_val : towerCode2 hk B tlast = (B slast).2.2.1 - 1 := towerCode2_last hk B
      rw [hlast_val, ← hrewR]
      set S_all := ∑ s : Fin k, ((B s).2.2.1 - 1)
      omega
    have hinj : Set.InjOn (towerCode2 hk) (F : Set (Fin k → BoundedBlock n)) := by
      intro B₁ hB₁ B₂ hB₂ hEq
      have hf₁ := Finset.mem_filter.mp hB₁
      have hf₂ := Finset.mem_filter.mp hB₂
      have hv₁ := (mem_spatialTowers_iff n k B₁).mp hf₁.1
      have hv₂ := (mem_spatialTowers_iff n k B₂).mp hf₂.1
      have hsign_eq : ∀ (s : ℕ) (hs : s + 1 < k),
          (1 ≤ (B₁ ⟨s + 1, hs⟩).2.1.1 - (B₁ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1) ↔
          (1 ≤ (B₂ ⟨s + 1, hs⟩).2.1.1 - (B₂ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1) := by
        intro s hs
        have hs' := congrFun (hf₁.2.trans hf₂.2.symm) ⟨s, by omega⟩
        simpa [signMap] using hs'
      have hshift : ∀ (s : ℕ) (hs : s + 1 < k),
          (B₁ ⟨s + 1, hs⟩).2.1.1 - (B₁ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1 =
          (B₂ ⟨s + 1, hs⟩).2.1.1 - (B₂ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1 := by
        intro s hs
        have he0 := congrFun hEq ⟨2 * s, by omega⟩
        rw [towerCode2_even hk B₁ s hs, towerCode2_even hk B₂ s hs] at he0
        dsimp only at he0
        have hiff := hsign_eq s hs
        by_cases hΔ₁ : 1 ≤ (B₁ ⟨s + 1, hs⟩).2.1.1 - (B₁ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1
        · have hΔ₂ := hiff.mp hΔ₁
          simp only [hΔ₁, hΔ₂, ↓reduceIte] at he0
          omega
        · have hΔ₂ : ¬ (1 ≤ (B₂ ⟨s + 1, hs⟩).2.1.1 - (B₂ ⟨s, Nat.lt_of_succ_lt hs⟩).2.1.1) :=
            fun h => hΔ₁ (hiff.mpr h)
          omega
      refine spatialTower_eq_of_len_and_shift hv₁ hv₂ (fun s => ?_) hshift
      rcases s with ⟨sval, hslt⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hslt) with hlt | heq
      · have hs1 : sval + 1 < k := by omega
        have hsh := hshift sval hs1
        have he1 := congrFun hEq ⟨2 * sval + 1, by omega⟩
        rw [towerCode2_odd hk B₁ sval hs1, towerCode2_odd hk B₂ sval hs1] at he1
        dsimp only at he1
        have htr₁ := (hv₁.2.2.2.1 sval hs1).2.2
        have htr₂ := (hv₂.2.2.2.1 sval hs1).2.2
        have hl₁ : 1 ≤ (B₁ ⟨sval, Nat.lt_of_succ_lt hs1⟩).2.2.1 := hv₁.2.1 ⟨sval, _⟩
        have hl₂ : 1 ≤ (B₂ ⟨sval, Nat.lt_of_succ_lt hs1⟩).2.2.1 := hv₂.2.1 ⟨sval, _⟩
        change (B₁ ⟨sval, Nat.lt_of_succ_lt hs1⟩).2.2.1 = (B₂ ⟨sval, Nat.lt_of_succ_lt hs1⟩).2.2.1
        rw [hsh] at he1
        split_ifs at he1 <;> omega
      · subst heq
        have hel := congrFun hEq ⟨2 * (k - 1), by omega⟩
        rw [towerCode2_last hk B₁, towerCode2_last hk B₂] at hel
        have hl₁ := hv₁.2.1 ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
        have hl₂ := hv₂.2.1 ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
        change (B₁ ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).2.2.1 =
          (B₂ ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).2.2.1
        omega
    have hbound := card_le_choose_of_sum_eq F m (n - k) (towerCode2 hk) hsum hinj
    have hidx : n - k + m = n + k - 2 := by dsimp [m]; omega
    rw [hidx] at hbound
    exact hbound
  calc
    ∑ ε : Fin (k - 1) → Bool,
        ((spatialTowers n k).filter (fun B => signMap B = ε)).card
      ≤ ∑ _ε : Fin (k - 1) → Bool, (n + k - 2).choose (2 * k - 2) :=
        Finset.sum_le_sum (fun ε _ => hfiber ε)
    _ = 2 ^ (k - 1) * (n + k - 2).choose (2 * k - 2) := by simp

/-- Central binomial lower bound `2 ^ m ≤ (2 * m).choose m` via double Pascal expansion. -/
theorem two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ (2 * m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2m, Nat.choose_succ_succ]
    have hleft : (2 * m).choose m ≤ (2 * m + 1).choose m :=
      Nat.choose_le_succ (2 * m) m
    have hright : (2 * m).choose m ≤ (2 * m + 1).choose m.succ := by
      change (2 * m).choose m ≤ ((2 * m) + 1).choose (m + 1)
      rw [Nat.choose_succ_succ]
      omega
    rw [Nat.pow_succ]
    omega

/-- **Universal Strict Improvement over Chase–Hunter–Tao Lemma 4.4**:
For **every** `2 ≤ k ≤ n`,
`(spatialTowers n k).card ≤ 2 ^ (k - 1) * (n + k - 2).choose (2 * k - 2) <
  (n - 1).choose (k - 1) * (n + k - 1).choose (k - 1)`. -/
theorem spatialTowers_card_lt_chase_hunter_tao {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    (spatialTowers n k).card ≤ 2 ^ (k - 1) * (n + k - 2).choose (2 * k - 2) ∧
    2 ^ (k - 1) * (n + k - 2).choose (2 * k - 2) <
      (n - 1).choose (k - 1) * (n + k - 1).choose (k - 1) := by
  refine ⟨spatialTowers_card_le_pow_two_mul_choose (by omega) hkn, ?_⟩
  set m := k - 1
  have hm1 : 1 ≤ m := by omega
  have h2k : 2 * k - 2 = 2 * m := by omega
  have hnk2 : n + k - 2 = n + m - 1 := by omega
  have hnk1 : n + k - 1 = (n + m - 1) + 1 := by omega
  rw [h2k, hnk2, hnk1]
  have hle_pow : 2 ^ m * (n + m - 1).choose (2 * m) ≤
      (n + m - 1).choose (2 * m) * (2 * m).choose m := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (two_pow_le_centralBinom m)
  have hchoose_mul :
      (n + m - 1).choose (2 * m) * (2 * m).choose m =
        (n + m - 1).choose m * (n - 1).choose m := by
    have hcm := Nat.choose_mul (n := n + m - 1) (k := 2 * m) (s := m) (by omega)
    have hsub1 : n + m - 1 - m = n - 1 := by omega
    have hsub2 : 2 * m - m = m := by omega
    rw [hsub1, hsub2] at hcm
    exact hcm
  have hpos1 : 0 < (n - 1).choose m := Nat.choose_pos (by omega)
  set N := n + m - 1
  have hpos2 : 0 < N.choose (m - 1) := Nat.choose_pos (by omega)
  have hlt_factor : N.choose m < (N + 1).choose m := by
    obtain ⟨m', hm'_eq⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
    have hpos2' : 0 < N.choose m' := by simpa [hm'_eq] using hpos2
    have hsucc : (N + 1).choose (m' + 1) = N.choose m' + N.choose (m' + 1) :=
      Nat.choose_succ_succ N m'
    rw [hm'_eq, hsucc]
    omega
  calc
    2 ^ m * (n + m - 1).choose (2 * m)
      ≤ (n + m - 1).choose (2 * m) * (2 * m).choose m := hle_pow
    _ = (n - 1).choose m * (n + m - 1).choose m := by rw [hchoose_mul, Nat.mul_comm]
    _ < (n - 1).choose m * ((n + m - 1) + 1).choose m :=
      Nat.mul_lt_mul_of_pos_left hlt_factor hpos1

/-! ## Triangular product-measure conditioning and sharpened Proposition 4.1 -/

section ProbabilityBounds

open scoped Classical

private theorem finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs hga

/-- Discrete product probability of an event `E` under independent distributions
`p : Fin n → Fin (D + 1) → ℝ`. -/
noncomputable def prodEventProb {n D : ℕ} (p : Fin n → Fin (D + 1) → ℝ)
    (E : (Fin n → Fin (D + 1)) → Prop) : ℝ :=
  ∑ a : Fin n → Fin (D + 1), if E a then ∏ i : Fin n, p i (a i) else 0

theorem prodEventProb_mono {n D : ℕ} {p : Fin n → Fin (D + 1) → ℝ}
    (hp_nonneg : ∀ i x, 0 ≤ p i x)
    {E₁ E₂ : (Fin n → Fin (D + 1)) → Prop}
    (himp : ∀ a, E₁ a → E₂ a) :
    prodEventProb p E₁ ≤ prodEventProb p E₂ := by
  dsimp [prodEventProb]
  refine Finset.sum_le_sum (fun a _ => ?_)
  by_cases h1 : E₁ a
  · have h2 : E₂ a := himp a h1
    simp only [h1, h2, ↓reduceIte, le_refl]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact Finset.prod_nonneg (fun i _ => hp_nonneg i (a i))
    · exact le_refl 0

theorem prodEventProb_nonneg {n D : ℕ} {p : Fin n → Fin (D + 1) → ℝ}
    (hp_nonneg : ∀ i x, 0 ≤ p i x) (E : (Fin n → Fin (D + 1)) → Prop) :
    0 ≤ prodEventProb p E := by
  dsimp [prodEventProb]
  refine Finset.sum_nonneg (fun a _ => ?_)
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => hp_nonneg i (a i))
  · exact le_refl 0

theorem prodEventProb_biUnion_le {α : Type*} [DecidableEq α] {n D : ℕ}
    {p : Fin n → Fin (D + 1) → ℝ} (hp_nonneg : ∀ i x, 0 ≤ p i x)
    (S : Finset α) (E : α → (Fin n → Fin (D + 1)) → Prop) :
    prodEventProb p (fun a => ∃ x ∈ S, E x a) ≤ ∑ x ∈ S, prodEventProb p (E x) := by
  dsimp [prodEventProb]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun a _ => ?_)
  have hprod_nn : 0 ≤ ∏ i : Fin n, p i (a i) :=
    Finset.prod_nonneg (fun i _ => hp_nonneg i (a i))
  let term : α → ℝ := fun x => if E x a then ∏ i : Fin n, p i (a i) else 0
  have hterm_nn : ∀ x ∈ S, 0 ≤ term x := by
    intro x _; dsimp [term]; split_ifs <;> [exact hprod_nn; exact le_refl 0]
  by_cases hex : ∃ x ∈ S, E x a
  · simp only [hex, ↓reduceIte]
    obtain ⟨x₀, hx₀S, hx₀E⟩ := hex
    have hx₀_eq : term x₀ = ∏ i : Fin n, p i (a i) := by
      dsimp [term]; simp only [hx₀E, ↓reduceIte]
    calc
      ∏ i : Fin n, p i (a i) = term x₀ := hx₀_eq.symm
      _ ≤ ∑ x ∈ S, term x := Finset.single_le_sum hterm_nn hx₀S
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg hterm_nn

private def finConsVec {n D : ℕ} (x : Fin (D + 1)) (a' : Fin n → Fin (D + 1)) :
    Fin (n + 1) → Fin (D + 1) :=
  @Fin.cons n (fun _ => Fin (D + 1)) x a'

@[simp]
private theorem finConsVec_zero {n D : ℕ} (x : Fin (D + 1)) (a' : Fin n → Fin (D + 1)) :
    finConsVec x a' 0 = x := rfl

@[simp]
private theorem finConsVec_succ {n D : ℕ} (x : Fin (D + 1)) (a' : Fin n → Fin (D + 1))
    (j : Fin n) : finConsVec x a' j.succ = a' j := rfl

/-- Suffix-triangular conditioning inequality (via `Fin.consEquiv`). -/
theorem prodEventProb_suffix_le {n D : ℕ}
    (p : Fin n → Fin (D + 1) → ℝ)
    (hp_nonneg : ∀ i x, 0 ≤ p i x)
    (Q : Fin n → (Fin n → Fin (D + 1)) → Prop)
    (w : Fin n → ℝ) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hsuffix : ∀ (m : Fin n) (a b : Fin n → Fin (D + 1)),
      (∀ j : Fin n, m.1 ≤ j.1 → a j = b j) → (Q m a ↔ Q m b))
    (hcond : ∀ (m : Fin n) (a : Fin n → Fin (D + 1)),
      (∑ x : Fin (D + 1), if Q m (Function.update a m x) then p m x else 0) ≤ w m) :
    prodEventProb p (fun a => ∀ m : Fin n, Q m a) ≤ ∏ m : Fin n, w m := by
  induction n with
  | zero =>
    dsimp [prodEventProb]; simp
  | succ n ih =>
    dsimp [prodEventProb]
    let eCons : (Fin (D + 1) × (Fin n → Fin (D + 1))) ≃ (Fin (n + 1) → Fin (D + 1)) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => Fin (D + 1))
    rw [← eCons.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    let x₀ : Fin (D + 1) := ⟨0, Nat.zero_lt_succ D⟩
    let Q' : Fin n → (Fin n → Fin (D + 1)) → Prop := fun j a' => Q j.succ (finConsVec x₀ a')
    have hQ'_indep : ∀ (j : Fin n) (x : Fin (D + 1)) (a' : Fin n → Fin (D + 1)),
        Q j.succ (finConsVec x a') ↔ Q' j a' := by
      intro j x a'
      refine hsuffix j.succ (finConsVec x a') (finConsVec x₀ a') (fun k hk => ?_)
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · simp at hk
      · simp
    have hinner : ∀ a' : Fin n → Fin (D + 1),
        (∑ x : Fin (D + 1),
          if (∀ m : Fin (n + 1), Q m (eCons (x, a')))
          then ∏ i : Fin (n + 1), p i (eCons (x, a') i) else 0) ≤
        w 0 * (if (∀ j : Fin n, Q' j a') then ∏ j : Fin n, p j.succ (a' j) else 0) := by
      intro a'
      have hprod_tail_nn : 0 ≤ ∏ j : Fin n, p j.succ (a' j) :=
        Finset.prod_nonneg (fun j _ => hp_nonneg j.succ (a' j))
      split_ifs with htail
      · have hrew :
            (∑ x : Fin (D + 1),
              if (∀ m : Fin (n + 1), Q m (eCons (x, a')))
              then ∏ i : Fin (n + 1), p i (eCons (x, a') i) else 0) =
            (∑ x : Fin (D + 1),
              if Q 0 (Function.update (finConsVec x₀ a') 0 x) then p 0 x else 0) *
              (∏ j : Fin n, p j.succ (a' j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have hcons_eq : eCons (x, a') = finConsVec x a' := rfl
          rw [hcons_eq]
          have hall_iff : (∀ m : Fin (n + 1), Q m (finConsVec x a')) ↔
              Q 0 (Function.update (finConsVec x₀ a') 0 x) := by
            have hupd : Function.update (finConsVec x₀ a') 0 x = finConsVec x a' := by
              funext m
              rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨k', rfl⟩ <;> simp
            rw [hupd]
            constructor
            · intro h; exact h 0
            · intro h0 m
              rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨j, rfl⟩
              · exact h0
              · exact (hQ'_indep j x a').mpr (htail j)
          have hprod_eq : (∏ i : Fin (n + 1), p i (finConsVec x a' i)) =
              p 0 x * ∏ j : Fin n, p j.succ (a' j) := by
            rw [Fin.prod_univ_succ]; simp
          split_ifs with h1 h2 h3
          · exact hprod_eq
          · exact absurd (hall_iff.mp h1) h2
          · exact absurd (hall_iff.mpr h3) h1
          · simp
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ hprod_tail_nn
        refine le_of_eq_of_le ?_ (hcond 0 (finConsVec x₀ a'))
        refine Finset.sum_congr rfl (fun x _ => ?_)
        split_ifs <;> rfl
      · rw [mul_zero]
        refine le_of_eq (Finset.sum_eq_zero (fun x _ => ?_))
        have hnot : ¬ (∀ m : Fin (n + 1), Q m (eCons (x, a'))) := by
          intro hall
          refine htail (fun j => (hQ'_indep j x a').mp (hall j.succ))
        split_ifs
        rfl
    have hstart :
        (∑ a' : Fin n → Fin (D + 1), ∑ x : Fin (D + 1),
          @ite ℝ ((fun a => ∀ m : Fin (n + 1), Q m a) (eCons (x, a')))
            (Classical.propDecidable _) (∏ i : Fin (n + 1), p i (eCons (x, a') i)) 0) =
        ∑ a' : Fin n → Fin (D + 1), ∑ x : Fin (D + 1),
          (if (∀ m : Fin (n + 1), Q m (eCons (x, a')))
           then ∏ i : Fin (n + 1), p i (eCons (x, a') i) else 0) := by
      refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun x _ => ?_))
      dsimp only
      split_ifs <;> rfl
    rw [hstart]
    calc
      ∑ a' : Fin n → Fin (D + 1), ∑ x : Fin (D + 1),
          (if (∀ m : Fin (n + 1), Q m (eCons (x, a')))
           then ∏ i : Fin (n + 1), p i (eCons (x, a') i) else 0)
        ≤ ∑ a' : Fin n → Fin (D + 1),
            w 0 * (if (∀ j : Fin n, Q' j a') then ∏ j : Fin n, p j.succ (a' j) else 0) :=
          Finset.sum_le_sum (fun a' _ => hinner a')
      _ = w 0 * prodEventProb (fun j => p j.succ) (fun a' => ∀ j : Fin n, Q' j a') := by
          dsimp [prodEventProb]
          rw [← Finset.mul_sum]
          refine congrArg (w 0 * ·) (Finset.sum_congr rfl (fun a' _ => ?_))
          split_ifs <;> rfl
      _ ≤ w 0 * ∏ j : Fin n, w j.succ := by
          refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg 0)
          refine ih (fun j => p j.succ) (fun j x => hp_nonneg j.succ x) Q' (fun j => w j.succ)
            (fun j => hw_nonneg j.succ) (fun j a' b' h => ?_) (fun j a' => ?_)
          · refine hsuffix j.succ (finConsVec x₀ a') (finConsVec x₀ b') (fun k hk => ?_)
            rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
            · simp at hk
            · exact h k' (Nat.succ_le_succ_iff.mp hk)
          · have hupd_eq : ∀ x : Fin (D + 1),
                finConsVec x₀ (Function.update a' j x) =
                  Function.update (finConsVec x₀ a') j.succ x := by
              intro x; funext k
              rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
              · rw [finConsVec_zero, Function.update_of_ne (Fin.succ_ne_zero j).symm,
                  finConsVec_zero]
              · by_cases hkj : k' = j
                · subst hkj; simp
                · have hne : k'.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
                  simp [hkj, hne]
            refine le_of_eq_of_le ?_ (hcond j.succ (finConsVec x₀ a'))
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have hQiff : Q' j (Function.update a' j x) ↔
                Q j.succ (Function.update (finConsVec x₀ a') j.succ x) := by
              dsimp [Q']; rw [hupd_eq x]
            split_ifs with h1 h2 h3
            · rfl
            · exact absurd (hQiff.mp h1) h2
            · exact absurd (hQiff.mpr h3) h1
            · rfl
      _ = ∏ m : Fin (n + 1), w m := (Fin.prod_univ_succ w).symm

/-- Prefix-triangular conditioning inequality via coordinate reversal `Fin.rev`. -/
theorem prodEventProb_prefix_le {n D : ℕ}
    (p : Fin n → Fin (D + 1) → ℝ)
    (hp_nonneg : ∀ i x, 0 ≤ p i x)
    (Q : Fin n → (Fin n → Fin (D + 1)) → Prop)
    (w : Fin n → ℝ) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hprefix : ∀ (m : Fin n) (a b : Fin n → Fin (D + 1)),
      (∀ j : Fin n, j.1 ≤ m.1 → a j = b j) → (Q m a ↔ Q m b))
    (hcond : ∀ (m : Fin n) (a : Fin n → Fin (D + 1)),
      (∑ x : Fin (D + 1), if Q m (Function.update a m x) then p m x else 0) ≤ w m) :
    prodEventProb p (fun a => ∀ m : Fin n, Q m a) ≤ ∏ m : Fin n, w m := by
  let p' : Fin n → Fin (D + 1) → ℝ := fun i => p i.rev
  let w' : Fin n → ℝ := fun i => w i.rev
  let Q' : Fin n → (Fin n → Fin (D + 1)) → Prop := fun m b => Q m.rev (fun i => b i.rev)
  have hprob_eq : prodEventProb p (fun a => ∀ m : Fin n, Q m a) =
      prodEventProb p' (fun b => ∀ m : Fin n, Q' m b) := by
    dsimp [prodEventProb]
    let e : (Fin n → Fin (D + 1)) ≃ (Fin n → Fin (D + 1)) :=
      { toFun := fun b i => b i.rev
        invFun := fun a i => a i.rev
        left_inv := fun b => by funext i; simp
        right_inv := fun a => by funext i; simp }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hiff : (∀ m : Fin n, Q m (e b)) ↔ (∀ m : Fin n, Q' m b) := by
      constructor
      · intro h m; exact h m.rev
      · intro h m; have := h m.rev; simpa [Q', e] using this
    have hprod : (∏ i : Fin n, p i (e b i)) = ∏ i : Fin n, p' i (b i) :=
      Fintype.prod_equiv Fin.revPerm (fun i => p i (e b i)) (fun i => p' i (b i))
        (fun i => by simp [p', e])
    split_ifs with h1 h2 h3
    · exact hprod
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl
  have hw_prod : (∏ m : Fin n, w' m) = ∏ m : Fin n, w m :=
    Fintype.prod_equiv Fin.revPerm w' w (fun i => by simp [w'])
  rw [hprob_eq, ← hw_prod]
  refine prodEventProb_suffix_le p' (fun i x => hp_nonneg i.rev x) Q' w'
    (fun i => hw_nonneg i.rev) (fun m b₁ b₂ hb => ?_) (fun m b => ?_)
  · refine hprefix m.rev (fun i => b₁ i.rev) (fun i => b₂ i.rev) (fun j hj => ?_)
    refine hb j.rev ?_
    have hm_lt := m.2
    have hj_lt := j.2
    have hmr : (m.rev : ℕ) = n - (m.1 + 1) := Fin.val_rev m
    have hjr : (j.rev : ℕ) = n - (j.1 + 1) := Fin.val_rev j
    omega
  · have hupd : ∀ x : Fin (D + 1),
        (fun i : Fin n => Function.update b m x i.rev) =
          Function.update (fun i : Fin n => b i.rev) m.rev x := by
      intro x; funext i
      by_cases hi : i.rev = m
      · have hi' : i = m.rev := by rw [← hi, Fin.rev_rev]
        subst hi'; simp
      · have hi' : i ≠ m.rev := fun h => hi (by rw [h, Fin.rev_rev])
        simp [hi, hi']
    refine le_of_eq_of_le ?_ (hcond m.rev (fun i => b i.rev))
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hQiff : Q' m (Function.update b m x) ↔
        Q m.rev (Function.update (fun i : Fin n => b i.rev) m.rev x) := by
      dsimp [Q']; rw [hupd x]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hQiff.mp h1) h2
    · exact absurd (hQiff.mpr h3) h1
    · rfl

/-- Extension of a finite assignment `a : Fin n → Fin (D + 1)` to `ℕ → ℕ`. -/
def extendBoundedAssign {n D : ℕ} (a : Fin n → Fin (D + 1)) (j : ℕ) : ℕ :=
  if hj : j < n then (a ⟨j, hj⟩).1 else 0

@[simp]
theorem extendBoundedAssign_of_lt {n D : ℕ} (a : Fin n → Fin (D + 1)) {j : ℕ} (hj : j < n) :
    extendBoundedAssign a j = (a ⟨j, hj⟩).1 := by
  dsimp [extendBoundedAssign]; simp only [hj, ↓reduceDIte]

/-- Event that a finite assignment `a` attains a spatial tower `B` with value set `V`. -/
def IsTowerAttained {n D k : ℕ} (B : Fin k → BoundedBlock n) (V : Finset ℕ) (hV : V.card = k)
    (a : Fin n → Fin (D + 1)) : Prop :=
  ∀ (s : Fin k) (r c : ℕ), (B s).toBlock.InTriangle r c →
    gilbreathEntry (extendBoundedAssign a) r c = 0 ∨
    gilbreathEntry (extendBoundedAssign a) r c = (V.orderEmbOfFin hV s)

/-- `{0, d}` is `2`-separated whenever `2 ≤ d`. -/
theorem isTwoSeparated_zero_pair {d : ℕ} (hd : 2 ≤ d) :
    IsTwoSeparated ({0, d} : Set ℕ) := by
  intro x hx y hy hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · dsimp [absDiff]; omega
  · dsimp [absDiff]; omega
  · exact absurd rfl hne

/-- Every point `(r, c)` inside a valid spatial tower `B` in `∇_{(n - 1, 0)}` satisfies
`r + c < n`. -/
private theorem spatialTower_inTriangle_add_lt {n k : ℕ} {B : Fin k → BoundedBlock n}
    (hB : IsValidSpatialTowerVec n k B) (s : Fin k) {r c : ℕ}
    (hrc : (B s).toBlock.InTriangle r c) : r + c < n := by
  rcases hB with ⟨hk1, _, hbase, hstep, _⟩
  have hk_pos : 0 < k := by omega
  have hupper : ∀ (t : ℕ) (ht : t < k),
      (B ⟨t, ht⟩).1.1 + (B ⟨t, ht⟩).2.1.1 + (B ⟨t, ht⟩).2.2.1 ≤ n := by
    intro t
    induction t with
    | zero =>
      intro ht; have hb := hbase hk_pos; omega
    | succ t ih =>
      intro ht
      have hprev := ih (Nat.lt_of_succ_lt ht)
      have htr := hstep t ht
      omega
  have hBs : (B s).1.1 + (B s).2.1.1 + (B s).2.2.1 ≤ n := hupper s.1 s.2
  dsimp [BoundedBlock.toBlock, GilbreathBlock.InTriangle] at hrc
  omega

/-- **Chase–Hunter–Tao Unlikely-Attainment Lemma (Lemma 4.3, squared form)**:
For every valid spatial tower `B ∈ spatialTowers n k` and `V ⊆ {2, ..., D}` (`V.card = k`),
`(prodEventProb p (IsTowerAttained B V hV)) ^ 2 ≤ ∏ i : Fin n, ρ i`. -/
theorem tower_attained_prob_sq_le {n D k : ℕ}
    (p : Fin n → Fin (D + 1) → ℝ)
    (hp_nonneg : ∀ i x, 0 ≤ p i x)
    (hp_sum : ∀ i, ∑ x : Fin (D + 1), p i x = 1)
    (ρ : Fin n → ℝ)
    (hρ_nonneg : ∀ i, 0 ≤ ρ i) (hρ_le_one : ∀ i, ρ i ≤ 1)
    (hρ_sep : ∀ (i : Fin n) (A : Set ℕ), IsTwoSeparated A →
      (∑ x : Fin (D + 1), if x.1 ∈ A then p i x else 0) ≤ ρ i)
    {B : Fin k → BoundedBlock n} (hB : B ∈ spatialTowers n k)
    {V : Finset ℕ} (hV_sub : V ⊆ Finset.Icc 2 D) (hV : V.card = k) :
    (prodEventProb p (IsTowerAttained B V hV)) ^ (2 : ℕ) ≤ ∏ i : Fin n, ρ i := by
  have hBv := (mem_spatialTowers_iff n k B).mp hB
  let L : Finset (Fin n) :=
    Finset.univ.filter (fun m : Fin n => ∃ (s : Fin k) (r : ℕ), (B s).toBlock.InTriangle r m.1)
  let R : Finset (Fin n) :=
    Finset.univ.filter (fun m : Fin n =>
      ∃ (s : Fin k) (r c : ℕ), (B s).toBlock.InTriangle r c ∧ r + c = m.1)
  have hcover : ∀ m : Fin n, m ∈ L ∨ m ∈ R := by
    intro m
    rcases spatialTower_shadow_cover hBv m.1 m.2 with hL | hR
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hL⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hR⟩)
  have hprob_L : prodEventProb p (IsTowerAttained B V hV) ≤ ∏ m ∈ L, ρ m := by
    let Q_L : Fin n → (Fin n → Fin (D + 1)) → Prop := fun m a =>
      if hm : m ∈ L then
        let hex := (Finset.mem_filter.mp hm).2
        let s := Classical.choose hex
        let r := Classical.choose (Classical.choose_spec hex)
        gilbreathEntry (extendBoundedAssign a) r m.1 ∈ ({0, (V.orderEmbOfFin hV s : ℕ)} : Set ℕ)
      else True
    let w_L : Fin n → ℝ := fun m => if m ∈ L then ρ m else 1
    have himp : ∀ a, IsTowerAttained B V hV a → ∀ m : Fin n, Q_L m a := by
      intro a hatt m
      dsimp [Q_L]
      split_ifs with hm
      exact hatt _ _ m.1 (Classical.choose_spec (Classical.choose_spec (Finset.mem_filter.mp hm).2))
    have hprod_w : (∏ m : Fin n, w_L m) = ∏ m ∈ L, ρ m := by
      dsimp [w_L]; rw [← Finset.prod_filter]; congr 1; ext m; simp
    calc
      prodEventProb p (IsTowerAttained B V hV)
        ≤ prodEventProb p (fun a => ∀ m : Fin n, Q_L m a) := prodEventProb_mono hp_nonneg himp
      _ ≤ ∏ m : Fin n, w_L m := by
        refine prodEventProb_suffix_le p hp_nonneg Q_L w_L
          (fun m => by dsimp [w_L]; split_ifs <;> [exact hρ_nonneg m; norm_num])
          (fun m a b hab => ?_) (fun m a => ?_)
        · by_cases hm : m ∈ L
          · simp only [Q_L, hm, ↓reduceDIte]
            set hex := (Finset.mem_filter.mp hm).2
            set s := Classical.choose hex
            set r := Classical.choose (Classical.choose_spec hex)
            have hrc : (B s).toBlock.InTriangle r m.1 :=
              Classical.choose_spec (Classical.choose_spec hex)
            have hlt : r + m.1 < n := spatialTower_inTriangle_add_lt hBv s hrc
            have heq : gilbreathEntry (extendBoundedAssign a) r m.1 =
                gilbreathEntry (extendBoundedAssign b) r m.1 := by
              refine gilbreathEntry_congr (fun j hj1 hj2 => ?_)
              have hjn : j < n := by omega
              rw [extendBoundedAssign_of_lt a hjn, extendBoundedAssign_of_lt b hjn]
              exact congrArg Fin.val (hab ⟨j, hjn⟩ hj1)
            rw [heq]
          · simp only [Q_L, hm, ↓reduceDIte]
        · by_cases hm : m ∈ L
          · simp only [Q_L, w_L, hm, ↓reduceDIte, ↓reduceIte]
            set hex := (Finset.mem_filter.mp hm).2
            set s := Classical.choose hex
            set r := Classical.choose (Classical.choose_spec hex)
            have hrc : (B s).toBlock.InTriangle r m.1 :=
              Classical.choose_spec (Classical.choose_spec hex)
            have hlt : r + m.1 < n := spatialTower_inTriangle_add_lt hBv s hrc
            let d : ℕ := V.orderEmbOfFin hV s
            have hd_mem : d ∈ V := Finset.orderEmbOfFin_mem V hV s
            have hd2 : 2 ≤ d := (Finset.mem_Icc.mp (hV_sub hd_mem)).1
            let A : Set ℕ :=
              {x : ℕ | gilbreathEntry (Function.update (extendBoundedAssign a) m.1 x) r m.1 ∈
                ({0, d} : Set ℕ)}
            have hA_sep : IsTwoSeparated A :=
              isTwoSeparated_preimage_left (extendBoundedAssign a) r m.1 (isTwoSeparated_zero_pair hd2)
            have hrew : ∀ x : Fin (D + 1),
                gilbreathEntry (extendBoundedAssign (Function.update a m x)) r m.1 =
                gilbreathEntry (Function.update (extendBoundedAssign a) m.1 x.1) r m.1 := by
              intro x
              refine gilbreathEntry_congr (fun j hj1 hj2 => ?_)
              have hjn : j < n := by omega
              rw [extendBoundedAssign_of_lt _ hjn]
              by_cases hjm : j = m.1
              · subst hjm
                have hfin : (⟨m.1, hjn⟩ : Fin n) = m := Fin.ext rfl
                simp [hfin]
              · have hfin : (⟨j, hjn⟩ : Fin n) ≠ m := fun h => hjm (congrArg Fin.val h)
                simp [hjm, hfin, extendBoundedAssign_of_lt a hjn]
            refine le_of_eq_of_le ?_ (hρ_sep m A hA_sep)
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have hiff : (gilbreathEntry (extendBoundedAssign (Function.update a m x)) r m.1 ∈
                ({0, d} : Set ℕ)) ↔ x.1 ∈ A := by
              dsimp [A]; rw [hrew x]
            split_ifs with h1 h2 h3
            · rfl
            · exact absurd (hiff.mp h1) h2
            · exact absurd (hiff.mpr h3) h1
            · rfl
          · simp only [Q_L, w_L, hm, ↓reduceDIte, ↓reduceIte]
            simp [hp_sum m]
      _ = ∏ m ∈ L, ρ m := hprod_w
  have hprob_R : prodEventProb p (IsTowerAttained B V hV) ≤ ∏ m ∈ R, ρ m := by
    let Q_R : Fin n → (Fin n → Fin (D + 1)) → Prop := fun m a =>
      if hm : m ∈ R then
        let hex := (Finset.mem_filter.mp hm).2
        let s := Classical.choose hex
        let hex2 := Classical.choose_spec hex
        let r := Classical.choose hex2
        let hex3 := Classical.choose_spec hex2
        let c := Classical.choose hex3
        gilbreathEntry (extendBoundedAssign a) r c ∈ ({0, (V.orderEmbOfFin hV s : ℕ)} : Set ℕ)
      else True
    let w_R : Fin n → ℝ := fun m => if m ∈ R then ρ m else 1
    have himp : ∀ a, IsTowerAttained B V hV a → ∀ m : Fin n, Q_R m a := by
      intro a hatt m
      dsimp [Q_R]
      split_ifs with hm
      set hex := (Finset.mem_filter.mp hm).2
      set hex2 := Classical.choose_spec hex
      set hex3 := Classical.choose_spec hex2
      exact hatt _ _ _ (Classical.choose_spec hex3).1
    have hprod_w : (∏ m : Fin n, w_R m) = ∏ m ∈ R, ρ m := by
      dsimp [w_R]; rw [← Finset.prod_filter]; congr 1; ext m; simp
    calc
      prodEventProb p (IsTowerAttained B V hV)
        ≤ prodEventProb p (fun a => ∀ m : Fin n, Q_R m a) := prodEventProb_mono hp_nonneg himp
      _ ≤ ∏ m : Fin n, w_R m := by
        refine prodEventProb_prefix_le p hp_nonneg Q_R w_R
          (fun m => by dsimp [w_R]; split_ifs <;> [exact hρ_nonneg m; norm_num])
          (fun m a b hab => ?_) (fun m a => ?_)
        · by_cases hm : m ∈ R
          · simp only [Q_R, hm, ↓reduceDIte]
            set hex := (Finset.mem_filter.mp hm).2
            set s := Classical.choose hex
            set hex2 := Classical.choose_spec hex
            set r := Classical.choose hex2
            set hex3 := Classical.choose_spec hex2
            set c := Classical.choose hex3
            have hspec := Classical.choose_spec hex3
            have heq_m : r + c = m.1 := hspec.2
            have heq : gilbreathEntry (extendBoundedAssign a) r c =
                gilbreathEntry (extendBoundedAssign b) r c := by
              refine gilbreathEntry_congr (fun j hj1 hj2 => ?_)
              have hjm : j ≤ m.1 := by omega
              have hjn : j < n := Nat.lt_of_le_of_lt hjm m.2
              rw [extendBoundedAssign_of_lt a hjn, extendBoundedAssign_of_lt b hjn]
              exact congrArg Fin.val (hab ⟨j, hjn⟩ hjm)
            rw [heq]
          · simp only [Q_R, hm, ↓reduceDIte]
        · by_cases hm : m ∈ R
          · simp only [Q_R, w_R, hm, ↓reduceDIte, ↓reduceIte]
            set hex := (Finset.mem_filter.mp hm).2
            set s := Classical.choose hex
            set hex2 := Classical.choose_spec hex
            set r := Classical.choose hex2
            set hex3 := Classical.choose_spec hex2
            set c := Classical.choose hex3
            have hspec := Classical.choose_spec hex3
            have heq_m : c + r = m.1 := by omega
            let d : ℕ := V.orderEmbOfFin hV s
            have hd_mem : d ∈ V := Finset.orderEmbOfFin_mem V hV s
            have hd2 : 2 ≤ d := (Finset.mem_Icc.mp (hV_sub hd_mem)).1
            let A : Set ℕ :=
              {x : ℕ | gilbreathEntry (Function.update (extendBoundedAssign a) (c + r) x) r c ∈
                ({0, d} : Set ℕ)}
            have hA_sep : IsTwoSeparated A :=
              isTwoSeparated_preimage_right (extendBoundedAssign a) r c (isTwoSeparated_zero_pair hd2)
            have hrew : ∀ x : Fin (D + 1),
                gilbreathEntry (extendBoundedAssign (Function.update a m x)) r c =
                gilbreathEntry (Function.update (extendBoundedAssign a) (c + r) x.1) r c := by
              intro x
              rw [heq_m]
              refine gilbreathEntry_congr (fun j hj1 hj2 => ?_)
              have hjn : j < n := by have := m.2; omega
              rw [extendBoundedAssign_of_lt _ hjn]
              by_cases hjm : j = m.1
              · subst hjm
                have hfin : (⟨m.1, hjn⟩ : Fin n) = m := Fin.ext rfl
                simp [hfin]
              · have hfin : (⟨j, hjn⟩ : Fin n) ≠ m := fun h => hjm (congrArg Fin.val h)
                simp [hjm, hfin, extendBoundedAssign_of_lt a hjn]
            refine le_of_eq_of_le ?_ (hρ_sep m A hA_sep)
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have hiff : (gilbreathEntry (extendBoundedAssign (Function.update a m x)) r c ∈
                ({0, d} : Set ℕ)) ↔ x.1 ∈ A := by
              dsimp [A]; rw [hrew x]
            split_ifs with h1 h2 h3
            · rfl
            · exact absurd (hiff.mp h1) h2
            · exact absurd (hiff.mpr h3) h1
            · rfl
          · simp only [Q_R, w_R, hm, ↓reduceDIte, ↓reduceIte]
            simp [hp_sum m]
      _ = ∏ m ∈ R, ρ m := hprod_w
  have hprob_nn := prodEventProb_nonneg hp_nonneg (IsTowerAttained B V hV)
  have hmul_LR : (∏ m ∈ L, ρ m) * (∏ m ∈ R, ρ m) ≤ ∏ m : Fin n, ρ m := by
    have hrewrite :
        (∏ m ∈ L, ρ m) * (∏ m ∈ R, ρ m) =
          ∏ m : Fin n, ((if m ∈ L then ρ m else 1) * (if m ∈ R then ρ m else 1)) := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
      have hL_eq : Finset.univ.filter (· ∈ L) = L := by ext m; simp
      have hR_eq : Finset.univ.filter (· ∈ R) = R := by ext m; simp
      rw [hL_eq, hR_eq]
    rw [hrewrite]
    refine finset_prod_le_prod_real Finset.univ _ _ (fun m _ => ?_) (fun m _ => ?_)
    · exact mul_nonneg
        (by split_ifs <;> [exact hρ_nonneg m; norm_num])
        (by split_ifs <;> [exact hρ_nonneg m; norm_num])
    · rcases hcover m with hmL | hmR
      · simp only [hmL, ↓reduceIte]
        split_ifs
        · exact mul_le_of_le_one_right (hρ_nonneg m) (hρ_le_one m)
        · simp
      · simp only [hmR, ↓reduceIte]
        split_ifs
        · exact mul_le_of_le_one_left (hρ_nonneg m) (hρ_le_one m)
        · simp
  calc
    (prodEventProb p (IsTowerAttained B V hV)) ^ (2 : ℕ)
      = prodEventProb p (IsTowerAttained B V hV) * prodEventProb p (IsTowerAttained B V hV) := sq _
    _ ≤ (∏ m ∈ L, ρ m) * (∏ m ∈ R, ρ m) :=
      mul_le_mul hprob_L hprob_R hprob_nn (Finset.prod_nonneg (fun m _ => hρ_nonneg m))
    _ ≤ ∏ i : Fin n, ρ i := hmul_LR

/-- Sharpened combinatorial tower-count prefactor replacing Chase–Hunter–Tao's
`∑_{k=1}^{D-1} C(D - 1, k) C(n - 1, k - 1) C(n + k - 1, k - 1)`. -/
def improvedTowerPrefactor (n D : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 (D - 1),
    (D - 1).choose k *
      min ((n + 2 * k - 3).choose (2 * k - 2))
          (2 ^ (k - 1) * (n + k - 2).choose (2 * k - 2))

/-- Chase–Hunter–Tao's Lemma 4.4 tower-count prefactor (`arXiv:2607.08712v1`, §4). -/
def chaseHunterTaoTowerPrefactor (n D : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 (D - 1),
    (D - 1).choose k * ((n - 1).choose (k - 1) * (n + k - 1).choose (k - 1))

/-- **Strict Combinatorial Dominance over Chase–Hunter–Tao's Prefactor**:
`improvedTowerPrefactor n D < chaseHunterTaoTowerPrefactor n D` for all `3 ≤ D` and `2 ≤ n`. -/
theorem improvedTowerPrefactor_lt_chaseHunterTao {n D : ℕ} (hn2 : 2 ≤ n) (hD3 : 3 ≤ D) :
    improvedTowerPrefactor n D < chaseHunterTaoTowerPrefactor n D := by
  dsimp [improvedTowerPrefactor, chaseHunterTaoTowerPrefactor]
  refine Finset.sum_lt_sum (fun k hk => ?_) ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    refine Nat.mul_le_mul_left _ ?_
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · simp
    · rcases le_or_gt k n with hkn | hgt
      · exact le_trans (min_le_right _ _) (le_of_lt (spatialTowers_card_lt_chase_hunter_tao hk2 hkn).2)
      · have h0 : (n + k - 2).choose (2 * k - 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
  · have hpos : 0 < (D - 1).choose 2 := Nat.choose_pos (by omega)
    refine Nat.mul_lt_mul_of_pos_left ?_ hpos
    exact lt_of_le_of_lt (min_le_right _ _)
      (spatialTowers_card_lt_chase_hunter_tao (le_refl 2) hn2).2

/-- **Sharpened Probabilistic Failure Inequality (improving Chase–Hunter–Tao Proposition 4.1)**:
For any `n ≥ 1`, `D : ℕ`, and independent distributions `p : Fin n → Fin (D + 1) → ℝ` with
`2`-separated concentration parameters `ρ : Fin n → ℝ`,
`(prodEventProb p (fun a => 2 ≤ gilbreathEntry (extendBoundedAssign a) (n - 1) 0)) ^ 2 ≤
  (improvedTowerPrefactor n D : ℝ) ^ 2 * ∏ i : Fin n, ρ i`. -/
theorem gilbreath_failure_prob_sq_le_improved {n D : ℕ} (hn : 1 ≤ n)
    (p : Fin n → Fin (D + 1) → ℝ)
    (hp_nonneg : ∀ i x, 0 ≤ p i x)
    (hp_sum : ∀ i, ∑ x : Fin (D + 1), p i x = 1)
    (ρ : Fin n → ℝ)
    (hρ_nonneg : ∀ i, 0 ≤ ρ i) (hρ_le_one : ∀ i, ρ i ≤ 1)
    (hρ_sep : ∀ (i : Fin n) (A : Set ℕ), IsTwoSeparated A →
      (∑ x : Fin (D + 1), if x.1 ∈ A then p i x else 0) ≤ ρ i) :
    (prodEventProb p (fun a => 2 ≤ gilbreathEntry (extendBoundedAssign a) (n - 1) 0)) ^ (2 : ℕ) ≤
      (improvedTowerPrefactor n D : ℝ) ^ (2 : ℕ) * ∏ i : Fin n, ρ i := by
  have hcs_general : ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → ℝ) (Pbound : ℝ),
      0 ≤ Pbound → (∀ i ∈ S, (q i) ^ (2 : ℕ) ≤ Pbound) →
      (∑ i ∈ S, q i) ^ (2 : ℕ) ≤ (S.card : ℝ) ^ (2 : ℕ) * Pbound := by
    intro ι _ S q Pbound _ hq_sq
    have hcs : ∀ (T : Finset ι), (∑ i ∈ T, q i) ^ (2 : ℕ) ≤ (T.card : ℝ) * ∑ i ∈ T, (q i) ^ (2 : ℕ) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
          Nat.cast_add, Nat.cast_one]
        rcases s.eq_empty_or_nonempty with rfl | hne
        · simp
        · have hk_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
          set A : ℝ := q a
          set B : ℝ := ∑ i ∈ s, q i
          set Q2 : ℝ := ∑ i ∈ s, (q i) ^ (2 : ℕ)
          set kR : ℝ := (s.card : ℝ)
          have hid :
              kR * ((kR + 1) * (A ^ (2 : ℕ) + Q2) - (A + B) ^ (2 : ℕ)) =
                (kR * A - B) ^ (2 : ℕ) + (kR + 1) * (kR * Q2 - B ^ (2 : ℕ)) := by ring
          have hnonneg : 0 ≤ kR * ((kR + 1) * (A ^ (2 : ℕ) + Q2) - (A + B) ^ (2 : ℕ)) := by
            rw [hid]
            nlinarith [sq_nonneg (kR * A - B), ih]
          nlinarith
    calc
      (∑ i ∈ S, q i) ^ (2 : ℕ)
        ≤ (S.card : ℝ) * ∑ i ∈ S, (q i) ^ (2 : ℕ) := hcs S
      _ ≤ (S.card : ℝ) * ∑ _i ∈ S, Pbound :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi => hq_sq i hi)) (Nat.cast_nonneg _)
      _ = (S.card : ℝ) ^ (2 : ℕ) * Pbound := by simp [sq]; ring
  let Kset : Finset ℕ := Finset.Icc 1 (D - 1)
  let Tset : Finset (Σ k : ℕ, Finset ℕ × (Fin k → BoundedBlock n)) :=
    Kset.sigma (fun k => (Finset.powersetCard k (Finset.Icc 2 D)).product (spatialTowers n k))
  let q : (Σ k : ℕ, Finset ℕ × (Fin k → BoundedBlock n)) → ℝ := fun x =>
    if hV : x.2.1.card = x.1 then prodEventProb p (IsTowerAttained x.2.2 x.2.1 hV) else 0
  have hP_le_T :
      prodEventProb p (fun a => 2 ≤ gilbreathEntry (extendBoundedAssign a) (n - 1) 0) ≤
        ∑ x ∈ Tset, q x := by
    refine le_trans (prodEventProb_mono hp_nonneg (fun a hapex => ?_))
      ((prodEventProb_biUnion_le hp_nonneg Tset (fun x a =>
        ∃ hV : x.2.1.card = x.1, IsTowerAttained x.2.2 x.2.1 hV a)).trans ?_)
    · have hD_bound : ∀ j : ℕ, j < n → extendBoundedAssign a j ≤ D := by
        intro j hj
        rw [extendBoundedAssign_of_lt a hj]; exact Nat.le_of_lt_succ (a ⟨j, hj⟩).2
      obtain ⟨k, B, V, hV_card, hB, hV_sub, hatt⟩ :=
        attained_tower_of_apex_gt_one hn hD_bound hapex
      have hk_pos : 1 ≤ k := ((mem_spatialTowers_iff n k B).mp hB).1
      have hk_le : k ≤ D - 1 := by
        have hcard_le := Finset.card_le_card hV_sub
        rw [hV_card, Nat.card_Icc] at hcard_le
        omega
      refine ⟨⟨k, (V, B)⟩, ?_, hV_card, hatt⟩
      simp [Tset, Kset, Finset.mem_Icc, hk_pos, hk_le, Finset.mem_powersetCard, hV_sub, hV_card, hB]
    · refine Finset.sum_le_sum (fun x hx => ?_)
      rcases Finset.mem_sigma.mp hx with ⟨_, hx_prod⟩
      rcases Finset.mem_product.mp hx_prod with ⟨hxV, _⟩
      have hV : x.2.1.card = x.1 := (Finset.mem_powersetCard.mp hxV).2
      have hq_eq : q x = prodEventProb p (IsTowerAttained x.2.2 x.2.1 hV) :=
        dite_eq_left_of_eq_true (eq_true hV)
      rw [hq_eq]
      exact prodEventProb_mono hp_nonneg (fun _ ⟨_, ha⟩ => ha)
  have hT_card : Tset.card ≤ improvedTowerPrefactor n D := by
    dsimp [Tset, Kset, improvedTowerPrefactor]
    rw [Finset.card_sigma]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [Finset.card_product, Finset.card_powersetCard, Nat.card_Icc]
    have hD_sub : D + 1 - 2 = D - 1 := by omega
    rw [hD_sub]
    refine Nat.mul_le_mul_left _ (le_min ?_ ?_)
    · exact spatialTowers_card_le_choose_two_mul hn (Finset.mem_Icc.mp hk).1
    · rcases le_or_gt k n with hkn | hgt
      · exact spatialTowers_card_le_pow_two_mul_choose (Finset.mem_Icc.mp hk).1 hkn
      · have hemp : spatialTowers n k = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr (fun B hB => ?_)
          have hBv := (mem_spatialTowers_iff n k B).mp hB
          have hsum := spatialTower_sum_len hBv
          have hge : k ≤ ∑ s : Fin k, (B s).2.2.1 := by
            calc k = ∑ _s : Fin k, 1 := by simp
              _ ≤ ∑ s : Fin k, (B s).2.2.1 := Finset.sum_le_sum (fun s _ => hBv.2.1 s)
          omega
        simp [hemp]
  have hPbound_nn : 0 ≤ ∏ i : Fin n, ρ i := Finset.prod_nonneg (fun i _ => hρ_nonneg i)
  have hP_nn := prodEventProb_nonneg hp_nonneg
    (fun a => 2 ≤ gilbreathEntry (extendBoundedAssign a) (n - 1) 0)
  calc
    (prodEventProb p (fun a => 2 ≤ gilbreathEntry (extendBoundedAssign a) (n - 1) 0)) ^ (2 : ℕ)
      ≤ (∑ x ∈ Tset, q x) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hP_nn hP_le_T 2
    _ ≤ (Tset.card : ℝ) ^ (2 : ℕ) * ∏ i : Fin n, ρ i := by
        refine hcs_general Tset q (∏ i : Fin n, ρ i) hPbound_nn (fun x hx => ?_)
        rcases Finset.mem_sigma.mp hx with ⟨_, hx_prod⟩
        rcases Finset.mem_product.mp hx_prod with ⟨hxV, hxB⟩
        have hV_sub : x.2.1 ⊆ Finset.Icc 2 D := (Finset.mem_powersetCard.mp hxV).1
        have hV : x.2.1.card = x.1 := (Finset.mem_powersetCard.mp hxV).2
        have hq_eq : q x = prodEventProb p (IsTowerAttained x.2.2 x.2.1 hV) :=
          dite_eq_left_of_eq_true (eq_true hV)
        rw [hq_eq]
        exact tower_attained_prob_sq_le p hp_nonneg hp_sum ρ hρ_nonneg hρ_le_one hρ_sep
          hxB hV_sub hV
    _ ≤ (improvedTowerPrefactor n D : ℝ) ^ (2 : ℕ) * ∏ i : Fin n, ρ i := by
        refine mul_le_mul_of_nonneg_right ?_ hPbound_nn
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hT_card) 2

end ProbabilityBounds

end TruthMines.GilbreathConjecture
