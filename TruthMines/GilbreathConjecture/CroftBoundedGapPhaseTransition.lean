import TruthMines.GilbreathConjecture.Core
import Mathlib.Tactic.NormNum.Prime

/-!
# Sharp `G = 6` vs. `G = 8` Phase Transition for Croft's Bounded-Gap Gilbreath Problem

Hallard Croft (reported in M. Gardner, *Sci. Amer.* 243(6), 1980, 18–28; R. K. Guy, *Unsolved
Problems in Number Theory*, §A10) asked whether Gilbreath's left-diagonal `1`-property holds for
general strictly increasing sequences starting with `2` followed by odd integers with small
consecutive gaps. D. Eppstein (2011; cited in Chase, Hunter, and Tao, `arXiv:2607.08712v1`, §1.1)
constructed counterexamples for arbitrary *unbounded* (`g(n) → ∞`) gap growth rates.

This module establishes the **exact constant-gap phase transition `G = 6` vs. `G = 8`** for
continuations of the prime prefix `(2, 3, 5, 7, 11, ...)`:

1. **Incremental Right-Diagonal Automaton (`stepRightDiag`, `rightDiag`)**: proves that appending a
   new term `a_n` updates the right diagonal `[a_{(0, n-1)}, a_{(1, n-2)}, ..., a_{(n-1, 0)}]` by
   the single-pass recurrence `stepRightDiag`, whose final entry is the apex `gilbreathEntry a n 0`.
2. **Unconditional `G = 6` Absorbing-Wall Theorem (`croft_gap_six_absorbing_wall`,
   `croft_gap_six_from_first_five_primes`)**: proves that every right diagonal of the form
   `E ++ (1 :: B)` with `E ∈ {0, 2}*` and `B ∈ {0, 1}*` (`HasAbsorbingOneWall`) is preserved under
   appending *any* normalized gap `x ∈ {0, 1, 2}` (raw odd gap `2x + 2 ∈ {2, 4, 6}`). Consequently,
   every strictly increasing odd continuation of `(2, 3, 5, ...)` with gaps `≤ 6` in which at least
   one gap of `4` precedes any gap of `6` — in particular, **every** infinite gap-`≤ 6`
   continuation of the first five primes `(2, 3, 5, 7, 11)` — satisfies
   `gilbreathEntry p r 0 = 1` for **all** `r ≥ 1`.
3. **Sharp `G = 8` Eventual-Gap-`2` Periodic Counterexample
   (`croft_gap_eight_eventual_two_counterexample`)**: exhibits `croftGapEightSeq`, which agrees with
   the first five primes `(2, 3, 5, 7, 11)`, takes a single gap of `8` to `19`, and thereafter has
   constant minimal even gap `2` forever (`19, 21, 23, 25, ...`), proving that row `8` equals row
   `4` identically (`[1, 0, 0, 4, 6, 0, 0, ...]`) and hence
   `gilbreathEntry croftGapEightSeq (4 * m + 7) 0 = 3 ≠ 1` for **every** `m : ℕ`.
-/

set_option autoImplicit false

namespace TruthMines.GilbreathConjecture

/-! ## Incremental right-diagonal transition operator -/

/-- One-step update of the right Gilbreath diagonal `R` upon appending a new rightmost initial entry
`x`. -/
def stepRightDiag : List ℕ → ℕ → List ℕ
  | [], x => [x]
  | r :: rs, x => x :: stepRightDiag rs (absDiff r x)

@[simp]
theorem stepRightDiag_nil (x : ℕ) : stepRightDiag [] x = [x] := rfl

@[simp]
theorem stepRightDiag_cons (r : ℕ) (rs : List ℕ) (x : ℕ) :
    stepRightDiag (r :: rs) x = x :: stepRightDiag rs (absDiff r x) := rfl

theorem stepRightDiag_length (R : List ℕ) (x : ℕ) :
    (stepRightDiag R x).length = R.length + 1 := by
  induction R generalizing x with
  | nil => rfl
  | cons r rs ih => simp [ih]

theorem stepRightDiag_ne_nil (R : List ℕ) (x : ℕ) : stepRightDiag R x ≠ [] := by
  cases R <;> simp

/-- Right diagonal `[a_{(0, n-1)}, a_{(1, n-2)}, ..., a_{(n-1, 0)}]` of the Gilbreath triangle on
`(a_0, ..., a_{n-1})`. -/
def rightDiag (a : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => stepRightDiag (rightDiag a n) (a n)

@[simp]
theorem rightDiag_zero (a : ℕ → ℕ) : rightDiag a 0 = [] := rfl

@[simp]
theorem rightDiag_succ (a : ℕ → ℕ) (n : ℕ) :
    rightDiag a (n + 1) = stepRightDiag (rightDiag a n) (a n) := rfl

theorem rightDiag_length (a : ℕ → ℕ) (n : ℕ) : (rightDiag a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stepRightDiag_length, ih]

/-- Shifted exact representation of `stepRightDiag` on Gilbreath right diagonals. -/
private theorem stepRightDiag_ofFn_gilbreath (a : ℕ → ℕ) (n : ℕ) :
    ∀ s : ℕ,
      stepRightDiag
        (List.ofFn (fun k : Fin n => gilbreathEntry a (s + k.1) (n - 1 - k.1)))
        (gilbreathEntry a s n) =
      List.ofFn (fun k : Fin (n + 1) => gilbreathEntry a (s + k.1) (n - k.1)) := by
  induction n with
  | zero =>
    intro s
    simp
  | succ n ih =>
    intro s
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [Fin.val_zero, Nat.add_zero, Nat.sub_zero, Fin.val_succ, stepRightDiag_cons]
    congr 1
    have hfirst : n + 1 - 1 = n := by omega
    rw [hfirst]
    have hdiff : absDiff (gilbreathEntry a s n) (gilbreathEntry a s (n + 1)) =
        gilbreathEntry a (s + 1) n := rfl
    rw [hdiff]
    have htail1 :
        (fun i : Fin n => gilbreathEntry a (s + (i.1 + 1)) (n - (i.1 + 1))) =
          (fun i : Fin n => gilbreathEntry a ((s + 1) + i.1) (n - 1 - i.1)) := by
      funext i
      have h1 : s + (i.1 + 1) = (s + 1) + i.1 := by omega
      have h2 : n - (i.1 + 1) = n - 1 - i.1 := by omega
      rw [h1, h2]
    have htail2 :
        (fun i : Fin (n + 1) => gilbreathEntry a (s + (i.1 + 1)) (n + 1 - (i.1 + 1))) =
          (fun i : Fin (n + 1) => gilbreathEntry a ((s + 1) + i.1) (n - i.1)) := by
      funext i
      have h1 : s + (i.1 + 1) = (s + 1) + i.1 := by omega
      have h2 : n + 1 - (i.1 + 1) = n - i.1 := by omega
      rw [h1, h2]
    rw [htail1, htail2]
    exact ih (s + 1)

/-- Exact entrywise formula for `rightDiag a n`. -/
theorem rightDiag_eq_ofFn (a : ℕ → ℕ) (n : ℕ) :
    rightDiag a n = List.ofFn (fun k : Fin n => gilbreathEntry a k.1 (n - 1 - k.1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rightDiag_succ, ih]
    simpa using stepRightDiag_ofFn_gilbreath a n 0

/-- The last element of `rightDiag a (n + 1)` is the bottom-left apex `gilbreathEntry a n 0`. -/
theorem rightDiag_succ_getLast (a : ℕ → ℕ) (n : ℕ) (hne : rightDiag a (n + 1) ≠ []) :
    (rightDiag a (n + 1)).getLast hne = gilbreathEntry a n 0 := by
  have hne' : List.ofFn (fun k : Fin (n + 1) => gilbreathEntry a k.1 (n + 1 - 1 - k.1)) ≠ [] := by
    simp
  have hcongr :
      (rightDiag a (n + 1)).getLast hne =
        (List.ofFn (fun k : Fin (n + 1) => gilbreathEntry a k.1 (n + 1 - 1 - k.1))).getLast hne' := by
    congr 1
    exact rightDiag_eq_ofFn a (n + 1)
  rw [hcongr, List.getLast_eq_getElem]
  simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn, Nat.sub_self]

/-! ## Absorbing-one-wall invariant and unconditional `G = 6` theorem -/

/-- `stepRightDiag` preserves `{0, 1}`-boundedness. -/
theorem stepRightDiag_le_one {B : List ℕ} (hB : ∀ b ∈ B, b ≤ 1) {y : ℕ} (hy : y ≤ 1) :
    ∀ z ∈ stepRightDiag B y, z ≤ 1 := by
  induction B generalizing y with
  | nil =>
    intro z hz
    simp only [stepRightDiag_nil, List.mem_singleton] at hz
    omega
  | cons b bs ih =>
    intro z hz
    simp only [stepRightDiag_cons, List.mem_cons] at hz
    rcases hz with rfl | htail
    · exact hy
    · have hb : b ≤ 1 := hB b (by simp)
      have hdiff : absDiff b y ≤ 1 := by dsimp [absDiff]; omega
      exact ih (fun u hu => hB u (by simp [hu])) hdiff z htail

/-- Right-diagonal absorbing-wall decomposition: `R = E ++ (1 :: B)` with `E ∈ {0, 2}*` and
`B ∈ {0, 1}*`. -/
def HasAbsorbingOneWall (R : List ℕ) : Prop :=
  ∃ E B : List ℕ,
    R = E ++ (1 :: B) ∧
    (∀ e ∈ E, e = 0 ∨ e = 2) ∧
    (∀ b ∈ B, b ≤ 1)

/-- Feeding `x = 1` into `E ++ (1 :: B)` (`E ∈ {0, 2}*`, `B ∈ {0, 1}*`) collapses the `{0, 2}`
prefix to `1`s and produces `1 :: B'` with `B' ∈ {0, 1}*`. -/
private theorem stepRightDiag_wall_at_one :
    ∀ (E B : List ℕ),
      (∀ e ∈ E, e = 0 ∨ e = 2) →
      (∀ b ∈ B, b ≤ 1) →
      ∃ B' : List ℕ, stepRightDiag (E ++ (1 :: B)) 1 = 1 :: B' ∧ ∀ b' ∈ B', b' ≤ 1
  | [], B, _, hB => by
    refine ⟨stepRightDiag B 0, ?_, ?_⟩
    · simp [absDiff]
    · exact stepRightDiag_le_one hB (by omega)
  | e :: es, B, hE, hB => by
    have he : e = 0 ∨ e = 2 := hE e (by simp)
    have hdiff : absDiff e 1 = 1 := by
      rcases he with rfl | rfl <;> rfl
    obtain ⟨B', hB'_eq, hB'_le⟩ :=
      stepRightDiag_wall_at_one es B (fun u hu => hE u (by simp [hu])) hB
    refine ⟨1 :: B', ?_, ?_⟩
    · simp [List.cons_append, hdiff, hB'_eq]
    · intro b' hb'
      simp only [List.mem_cons] at hb'
      rcases hb' with rfl | hmem
      · omega
      · exact hB'_le b' hmem

/-- Feeding `x ∈ {0, 2}` into `E ++ (1 :: B)` preserves `HasAbsorbingOneWall` by advancing the
`1`-wall one step down the right diagonal. -/
private theorem stepRightDiag_wall_at_zero_two :
    ∀ (E B : List ℕ) {x : ℕ},
      (∀ e ∈ E, e = 0 ∨ e = 2) →
      (∀ b ∈ B, b ≤ 1) →
      (x = 0 ∨ x = 2) →
      HasAbsorbingOneWall (stepRightDiag (E ++ (1 :: B)) x)
  | [], B, x, _, hB, hx => by
    have hdiff : absDiff 1 x = 1 := by
      rcases hx with rfl | rfl <;> rfl
    cases B with
    | nil =>
      refine ⟨[x], [], ?_, ?_, ?_⟩
      · simp [hdiff]
      · intro e he; simpa using (List.mem_singleton.mp he ▸ hx)
      · intro _ hb; simp at hb
    | cons b bs =>
      have hb1 : b ≤ 1 := hB b (by simp)
      have hbs : ∀ u ∈ bs, u ≤ 1 := fun u hu => hB u (by simp [hu])
      have hdb : absDiff b 1 ≤ 1 := by dsimp [absDiff]; omega
      refine ⟨[x], stepRightDiag bs (absDiff b 1), ?_, ?_, ?_⟩
      · simp [hdiff]
      · intro e he; simpa using (List.mem_singleton.mp he ▸ hx)
      · exact stepRightDiag_le_one hbs hdb
  | e :: es, B, x, hE, hB, hx => by
    have he : e = 0 ∨ e = 2 := hE e (by simp)
    have hdx : absDiff e x = 0 ∨ absDiff e x = 2 := by
      rcases he with rfl | rfl <;> rcases hx with rfl | rfl <;> simp [absDiff]
    obtain ⟨E', B', hEq, hE', hB'⟩ :=
      stepRightDiag_wall_at_zero_two es B
        (fun u hu => hE u (by simp [hu])) hB hdx
    refine ⟨x :: E', B', ?_, ?_, hB'⟩
    · simp [List.cons_append, hEq]
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hmem
      · exact hx
      · exact hE' u hmem

/-- **Absorbing-Wall Step Theorem**: `HasAbsorbingOneWall` is closed under `stepRightDiag · x`
for every `x ≤ 2` (`x ∈ {0, 1, 2}`). -/
theorem hasAbsorbingOneWall_step {R : List ℕ} {x : ℕ}
    (hR : HasAbsorbingOneWall R) (hx : x ≤ 2) :
    HasAbsorbingOneWall (stepRightDiag R x) := by
  obtain ⟨E, B, rfl, hE, hB⟩ := hR
  have hcases : x = 1 ∨ (x = 0 ∨ x = 2) := by omega
  rcases hcases with rfl | hx02
  · obtain ⟨B', hEq, hB'⟩ := stepRightDiag_wall_at_one E B hE hB
    exact ⟨[], B', by simpa using hEq, fun _ h => by simp at h, hB'⟩
  · exact stepRightDiag_wall_at_zero_two E B hE hB hx02

/-- Every right diagonal satisfying `HasAbsorbingOneWall` ends in `{0, 1}`. -/
theorem hasAbsorbingOneWall_getLast_le_one {R : List ℕ}
    (hR : HasAbsorbingOneWall R) (hne : R ≠ []) :
    R.getLast hne ≤ 1 := by
  obtain ⟨E, B, rfl, _, hB⟩ := hR
  rw [List.getLast_append_of_ne_nil _ (by simp)]
  cases B with
  | nil => simp
  | cons b bs =>
    have hmem : (1 :: b :: bs).getLast (by simp) ∈ (b :: bs) := by
      rw [List.getLast_cons (by simp)]
      exact List.getLast_mem (by simp)
    exact hB _ hmem

/-- Normalized-gap `G = 6` theorem: if `g : ℕ → ℕ` takes values in `{0, 1, 2}` and hits `1` at
some index `k₀` before any `2` occurs, then every left-diagonal entry `gilbreathEntry g i 0` lies
in `{0, 1}`. -/
theorem normalized_gaps_le_two_gilbreath_le_one {g : ℕ → ℕ}
    (hbound : ∀ k : ℕ, g k ≤ 2)
    (hwall : ∃ k₀ : ℕ, g k₀ = 1 ∧ ∀ j : ℕ, j < k₀ → g j ≤ 1) :
    ∀ i : ℕ, gilbreathEntry g i 0 ≤ 1 := by
  obtain ⟨k₀, hgk₀, hpre⟩ := hwall
  have hpre_diag : ∀ n : ℕ, n ≤ k₀ → ∀ z ∈ rightDiag g n, z ≤ 1 := by
    intro n hn
    induction n with
    | zero => intro _ hz; simp at hz
    | succ n ih =>
      rw [rightDiag_succ]
      exact stepRightDiag_le_one (ih (by omega)) (hpre n (by omega))
  have hpost_wall : ∀ m : ℕ, HasAbsorbingOneWall (rightDiag g (k₀ + 1 + m)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, rightDiag_succ, hgk₀]
      have hRk₀ := hpre_diag k₀ (le_refl k₀)
      cases heq : rightDiag g k₀ with
      | nil =>
        exact ⟨[], [], rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
      | cons r rs =>
        have hr : r ≤ 1 := hRk₀ r (by simp [heq])
        have hrs : ∀ u ∈ rs, u ≤ 1 := fun u hu => hRk₀ u (by simp [heq, hu])
        have hdr : absDiff r 1 ≤ 1 := by dsimp [absDiff]; omega
        exact ⟨[], stepRightDiag rs (absDiff r 1), rfl,
          fun _ h => by simp at h, stepRightDiag_le_one hrs hdr⟩
    | succ m ih =>
      have hidx : k₀ + 1 + (m + 1) = (k₀ + 1 + m) + 1 := by omega
      rw [hidx, rightDiag_succ]
      exact hasAbsorbingOneWall_step ih (hbound (k₀ + 1 + m))
  intro i
  rcases Nat.lt_or_ge i k₀ with hlt | hge
  · exact gilbreathEntry_le_of_le (fun k _ hk2 => hpre k (by omega))
  · have hne : rightDiag g (i + 1) ≠ [] := by
      rw [rightDiag_succ]; exact stepRightDiag_ne_nil _ _
    rw [← rightDiag_succ_getLast g i hne]
    have hidx : k₀ + 1 + (i - k₀) = i + 1 := by omega
    have hwall_i : HasAbsorbingOneWall (rightDiag g (i + 1)) := hidx ▸ hpost_wall (i - k₀)
    exact hasAbsorbingOneWall_getLast_le_one hwall_i hne

/-- **Unconditional `G = 6` Bounded-Gap Theorem for Croft's Gilbreath Problem**:
Let `p : ℕ → ℕ` be a strictly increasing sequence starting with `p 0 = 2, p 1 = 3, p 2 = 5` whose
subsequent terms are odd integers with consecutive gaps `p (k + 2) - p (k + 1) ∈ {2, 4, 6}`, and
suppose at least one gap of `4` precedes any gap of `6`. Then `gilbreathEntry p r 0 = 1` for
**every** row `r ≥ 1`. -/
theorem croft_gap_six_absorbing_wall {p : ℕ → ℕ}
    (hp0 : p 0 = 2) (hp1 : p 1 = 3) (hp2 : p 2 = 5)
    (hodd_inc : ∀ k : ℕ,
      p (k + 2) = p (k + 1) + 2 ∨ p (k + 2) = p (k + 1) + 4 ∨ p (k + 2) = p (k + 1) + 6)
    (hfour_before_six : ∃ k₀ : ℕ,
      p (k₀ + 2) = p (k₀ + 1) + 4 ∧
      ∀ j : ℕ, j < k₀ → p (j + 2) ≤ p (j + 1) + 4) :
    ∀ r : ℕ, 1 ≤ r → gilbreathEntry p r 0 = 1 := by
  let g : ℕ → ℕ := fun k => (p (k + 2) - p (k + 1)) / 2 - 1
  have hgap : ∀ k : ℕ, p (k + 2) = p (k + 1) + 2 * g k + 2 := by
    intro k
    dsimp [g]
    rcases hodd_inc k with h2 | h4 | h6 <;> omega
  have hg_le : ∀ k : ℕ, g k ≤ 2 := by
    intro k
    dsimp [g]
    rcases hodd_inc k with h2 | h4 | h6 <;> omega
  have hg0 : g 0 = 0 := by
    dsimp [g]; omega
  obtain ⟨k₀, hk₀, hpre⟩ := hfour_before_six
  have hwall : ∃ k₀ : ℕ, g k₀ = 1 ∧ ∀ j : ℕ, j < k₀ → g j ≤ 1 := by
    refine ⟨k₀, ?_, ?_⟩
    · dsimp [g]; omega
    · intro j hj
      have hinc := hodd_inc j
      have hle := hpre j hj
      dsimp [g]; omega
  rw [gilbreath_odd_seq_iff_normalized_gaps hp0 hp1 hgap]
  exact ⟨hg0, normalized_gaps_le_two_gilbreath_le_one hg_le hwall⟩

/-- **Corollary for Continuations of the First Five Primes `(2, 3, 5, 7, 11)`**:
Every infinite strictly increasing odd continuation of `(2, 3, 5, 7, 11)` with consecutive gaps at
most `6` (`p (k + 1) - p k ∈ {2, 4, 6}` for all `k ≥ 1`) satisfies Gilbreath's Conjecture
`gilbreathEntry p r 0 = 1` for all `r ≥ 1`. -/
theorem croft_gap_six_from_first_five_primes {p : ℕ → ℕ}
    (hp0 : p 0 = 2) (hp1 : p 1 = 3) (hp2 : p 2 = 5) (hp3 : p 3 = 7) (hp4 : p 4 = 11)
    (hodd_le_six : ∀ k : ℕ,
      p (k + 2) = p (k + 1) + 2 ∨ p (k + 2) = p (k + 1) + 4 ∨ p (k + 2) = p (k + 1) + 6) :
    ∀ r : ℕ, 1 ≤ r → gilbreathEntry p r 0 = 1 := by
  refine croft_gap_six_absorbing_wall hp0 hp1 hp2 hodd_le_six ⟨2, by simp [hp3, hp4], ?_⟩
  intro j hj
  rcases j with _ | _ | j
  · simp [hp1, hp2]
  · simp [hp2, hp3]
  · omega

/-! ## Sharp `G = 8` eventual-gap-`2` periodic counterexample -/

/-- Explicit strictly increasing odd sequence starting with the first five primes
`2, 3, 5, 7, 11`, taking a single gap of `8` to `19`, and continuing with constant minimal even
gap `2` (`19, 21, 23, 25, ...`). -/
def croftGapEightSeq : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 11
  | k + 5 => 19 + 2 * k

theorem croftGapEightSeq_first_five_primes :
    croftGapEightSeq 0 = 2 ∧ (croftGapEightSeq 0).Prime ∧
    croftGapEightSeq 1 = 3 ∧ (croftGapEightSeq 1).Prime ∧
    croftGapEightSeq 2 = 5 ∧ (croftGapEightSeq 2).Prime ∧
    croftGapEightSeq 3 = 7 ∧ (croftGapEightSeq 3).Prime ∧
    croftGapEightSeq 4 = 11 ∧ (croftGapEightSeq 4).Prime := by
  dsimp [croftGapEightSeq]
  norm_num

theorem croftGapEightSeq_strictMono_and_gaps :
    StrictMono croftGapEightSeq ∧
    (∀ k : ℕ, 1 ≤ k → croftGapEightSeq k % 2 = 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      croftGapEightSeq (k + 1) - croftGapEightSeq k ∈ ({2, 4, 8} : Set ℕ)) ∧
    (∀ k : ℕ, 5 ≤ k → croftGapEightSeq (k + 1) - croftGapEightSeq k = 2) := by
  refine ⟨strictMono_nat_of_lt_succ (fun k => ?_), fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rcases k with _ | _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · simp [croftGapEightSeq]
    · simp [croftGapEightSeq]
  · rcases k with _ | _ | _ | _ | _ | k
    · omega
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [croftGapEightSeq]
  · rcases k with _ | _ | _ | _ | _ | k
    · omega
    · simp [croftGapEightSeq]
    · simp [croftGapEightSeq]
    · simp [croftGapEightSeq]
    · simp [croftGapEightSeq]
    · simp [croftGapEightSeq]; omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 5 := ⟨k - 5, by omega⟩
    simp [croftGapEightSeq]; omega

/-- Explicit row-`4` closed form `[1, 0, 0, 4, 6, 0, 0, ...]` of `croftGapEightSeq`. -/
private def rowFourPattern : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 4
  | 4 => 6
  | _ + 5 => 0

private theorem croftGapEightSeq_row_two (j : ℕ) :
    gilbreathEntry croftGapEightSeq 2 j =
      match j with
      | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 6 | _ + 5 => 0 := by
  have hrow1 : ∀ m : ℕ, gilbreathEntry croftGapEightSeq 1 m =
      match m with
      | 0 => 1 | 1 => 2 | 2 | 5 => 2 | 3 => 4 | 4 => 8 | _ + 6 => 2 := by
    intro m
    rcases m with _ | _ | _ | _ | _ | m
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rcases m with _ | m
      · rfl
      · change absDiff (19 + 2 * (m + 1)) (19 + 2 * (m + 2)) = 2
        dsimp [absDiff]; omega
  have hrow1' : ∀ m : ℕ, gilbreathEntry croftGapEightSeq 1 m =
      match m with
      | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 4 | 4 => 8 | _ + 5 => 2 := by
    intro m
    rcases m with _ | _ | _ | _ | _ | _ | m <;> simpa using hrow1 _
  rcases j with _ | _ | _ | _ | _ | j
  · change absDiff (gilbreathEntry croftGapEightSeq 1 0) (gilbreathEntry croftGapEightSeq 1 1) = 1
    rw [hrow1' 0, hrow1' 1]; rfl
  · change absDiff (gilbreathEntry croftGapEightSeq 1 1) (gilbreathEntry croftGapEightSeq 1 2) = 0
    rw [hrow1' 1, hrow1' 2]; rfl
  · change absDiff (gilbreathEntry croftGapEightSeq 1 2) (gilbreathEntry croftGapEightSeq 1 3) = 2
    rw [hrow1' 2, hrow1' 3]; rfl
  · change absDiff (gilbreathEntry croftGapEightSeq 1 3) (gilbreathEntry croftGapEightSeq 1 4) = 4
    rw [hrow1' 3, hrow1' 4]; rfl
  · change absDiff (gilbreathEntry croftGapEightSeq 1 4) (gilbreathEntry croftGapEightSeq 1 5) = 6
    rw [hrow1' 4, hrow1' 5]; rfl
  · change absDiff (gilbreathEntry croftGapEightSeq 1 (j + 5))
      (gilbreathEntry croftGapEightSeq 1 (j + 6)) = 0
    rw [hrow1' (j + 5), hrow1' (j + 1 + 5)]; rfl

private theorem croftGapEightSeq_row_four (j : ℕ) :
    gilbreathEntry croftGapEightSeq 4 j = rowFourPattern j := by
  have hrow3 : ∀ m : ℕ, gilbreathEntry croftGapEightSeq 3 m =
      match m with
      | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 6 | _ + 5 => 0 := by
    intro m
    rcases m with _ | _ | _ | _ | _ | m <;>
      change absDiff (gilbreathEntry croftGapEightSeq 2 _)
        (gilbreathEntry croftGapEightSeq 2 _) = _ <;>
      simp only [croftGapEightSeq_row_two] <;> rfl
  rcases j with _ | _ | _ | _ | _ | j <;>
    change absDiff (gilbreathEntry croftGapEightSeq 3 _)
      (gilbreathEntry croftGapEightSeq 3 _) = _ <;>
    simp only [hrow3, rowFourPattern] <;> rfl

private theorem rowFourPattern_period_four (j : ℕ) :
    gilbreathEntry rowFourPattern 4 j = rowFourPattern j := by
  have h1 : ∀ m : ℕ, gilbreathEntry rowFourPattern 1 m =
      match m with
      | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 2 | 4 => 6 | _ + 5 => 0 := by
    intro m
    rcases m with _ | _ | _ | _ | _ | m <;> rfl
  have h2 : ∀ m : ℕ, gilbreathEntry rowFourPattern 2 m =
      match m with
      | 0 => 1 | 1 => 4 | 2 => 2 | 3 => 4 | 4 => 6 | _ + 5 => 0 := by
    intro m
    rcases m with _ | _ | _ | _ | _ | m <;>
      change absDiff (gilbreathEntry rowFourPattern 1 _)
        (gilbreathEntry rowFourPattern 1 _) = _ <;>
      simp only [h1] <;> rfl
  have h3 : ∀ m : ℕ, gilbreathEntry rowFourPattern 3 m =
      match m with
      | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 2 | 4 => 6 | _ + 5 => 0 := by
    intro m
    rcases m with _ | _ | _ | _ | _ | m <;>
      change absDiff (gilbreathEntry rowFourPattern 2 _)
        (gilbreathEntry rowFourPattern 2 _) = _ <;>
      simp only [h2] <;> rfl
  rcases j with _ | _ | _ | _ | _ | j <;>
    change absDiff (gilbreathEntry rowFourPattern 3 _)
      (gilbreathEntry rowFourPattern 3 _) = _ <;>
    simp only [h3, rowFourPattern] <;> rfl

/-- **Sharp `G = 8` Counterexample Theorem**: `croftGapEightSeq` begins with the first five primes
`(2, 3, 5, 7, 11)`, is strictly increasing with odd terms, has maximum gap `8` and eventual constant
gap `2`, yet satisfies `gilbreathEntry croftGapEightSeq (4 * m + 7) 0 = 3 ≠ 1` for **every** `m : ℕ`. -/
theorem croft_gap_eight_eventual_two_counterexample :
    (∀ m : ℕ, gilbreathEntry croftGapEightSeq (4 * m + 7) 0 = 3) ∧
    (∀ N : ℕ, ∃ r ≥ N, gilbreathEntry croftGapEightSeq r 0 ≠ 1) := by
  have hrow_period : ∀ (m j : ℕ),
      gilbreathEntry croftGapEightSeq (4 * m + 4) j = rowFourPattern j := by
    intro m
    induction m with
    | zero => exact croftGapEightSeq_row_four
    | succ m ih =>
      intro j
      have hidx : 4 * (m + 1) + 4 = (4 * m + 4) + 4 := by omega
      rw [hidx, gilbreathEntry_add]
      have hcongr : gilbreathEntry (gilbreathEntry croftGapEightSeq (4 * m + 4)) 4 j =
          gilbreathEntry rowFourPattern 4 j :=
        gilbreathEntry_congr (fun k _ _ => ih k)
      rw [hcongr, rowFourPattern_period_four]
  have hval3 : gilbreathEntry rowFourPattern 3 0 = 3 := rfl
  have hmain : ∀ m : ℕ, gilbreathEntry croftGapEightSeq (4 * m + 7) 0 = 3 := by
    intro m
    have hidx : 4 * m + 7 = (4 * m + 4) + 3 := by omega
    rw [hidx, gilbreathEntry_add]
    have hcongr : gilbreathEntry (gilbreathEntry croftGapEightSeq (4 * m + 4)) 3 0 =
        gilbreathEntry rowFourPattern 3 0 :=
      gilbreathEntry_congr (fun k _ _ => hrow_period m k)
    rw [hcongr, hval3]
  refine ⟨hmain, fun N => ⟨4 * N + 7, by omega, ?_⟩⟩
  rw [hmain N]; decide

end TruthMines.GilbreathConjecture
