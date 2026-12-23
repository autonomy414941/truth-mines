module

public import TruthMines.FregeLowerBounds.Game
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Log

/-!
# From Frege proofs to Prover strategies

The lower-bound direction of the Pudlák–Buss characterization: a Frege proof of `τ` with `m` lines
gives the Prover a strategy that convicts an Adversary claiming `¬τ` within `O(log m)` queries.
The Prover binary-searches, in a balanced conjunction of the proof lines, for the first line
labelled false, certifies the premises of its inference as true by descending in true blocks, and
finally asks the instances of the subformulas of the violated rule.

* `Forces.of_lines`: the strategy for a justified sequence of lines;
* `FregeSystem.forces_of_proves`: every `F`-proof `π` of `τ` yields
  `Forces (|G| ^ K * proofSize π) (1 + K (|G| + 3) + W + W K (|G| + 2)) [(τ, false)]` with
  `K = ⌈log₂ |π|⌉`, `W` the total size of the rules and `G` a formula for conjunction.

Contrapositively, an Adversary strategy surviving `d` queries of size `s` rules out all proofs
with the corresponding parameters; this reduces Frege lower bounds to a combinatorial statement
about locally consistent labellings of formulas.
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {B : Basis}

/-- A formula `G(p₀, p₁)` computing the conjunction of its first two variables. -/
structure ConjGadget (B : Basis) where
  /-- The formula. -/
  G : Formula B
  /-- It computes conjunction. -/
  eval_G : ∀ v : ℕ → Bool, G.eval v = (v 0 && v 1)

/-- The substitution `p₀ ↦ A`, `pₙ ↦ C` for `n ≥ 1`. -/
def pairSub (A C : Formula B) : ℕ → Formula B := fun n => if n = 0 then A else C

namespace ConjGadget

variable (g : ConjGadget B)

/-- The conjunction of two formulas built with the gadget. -/
def conj (A C : Formula B) : Formula B := g.G.subst (pairSub A C)

/-- The queries that open a conjunction: both conjuncts and the instances of all subformulas of
the gadget. -/
def internals (A C : Formula B) : List (Formula B) :=
  A :: C :: g.G.subs.map fun D => D.subst (pairSub A C)

theorem internals_length (A C : Formula B) : (g.internals A C).length = g.G.size + 2 := by
  simp [internals, Formula.subs_length]

theorem size_internals_le {A C : Formula B} {s : ℕ} (hA : A.size ≤ s) (hC : C.size ≤ s)
    (hAC : (g.conj A C).size ≤ s) : ∀ D ∈ g.internals A C, D.size ≤ s := by
  intro D hD
  simp only [internals, List.mem_cons, List.mem_map] at hD
  rcases hD with rfl | rfl | ⟨E, hE, rfl⟩
  · exact hA
  · exact hC
  · exact le_trans (Formula.size_subst_le_of_mem_subs _ hE) hAC

/-- In a record without simple contradiction in which a conjunction has been opened, the label
of the conjunction is the conjunction of the labels of the conjuncts. -/
theorem conj_label {ρ : Record B} (hρ : ¬ Contradictory ρ) {A C : Formula B}
    (hlab : ∀ D ∈ g.internals A C, ∃ b, (D, b) ∈ ρ) {a c : Bool} (hA : (A, a) ∈ ρ)
    (hC : (C, c) ∈ ρ) : (g.conj A C, a && c) ∈ ρ := by
  have h := eval_mem_of_labelled hρ (pairSub A C) (fun n => if n = 0 then a else c) g.G
    (fun D hD => hlab _ (by
      simp only [internals, List.mem_cons, List.mem_map]
      exact Or.inr (Or.inr ⟨D, hD, rfl⟩)))
    (fun n _ => by
      by_cases hn : n = 0
      · simpa [pairSub, hn] using hA
      · simpa [pairSub, hn] using hC)
  rw [g.eval_G] at h
  simpa [conj] using h

theorem size_conj_le (A C : Formula B) {M : ℕ} (hM : 1 ≤ M) (hA : A.size ≤ M)
    (hC : C.size ≤ M) : (g.conj A C).size ≤ g.G.size * M := by
  refine Formula.size_subst_le hM (fun v => ?_) g.G
  by_cases hv : v = 0
  · simpa [pairSub, hv] using hA
  · simpa [pairSub, hv] using hC

/-- The balanced conjunction of the `2 ^ k` lines `line a, …, line (a + 2 ^ k - 1)`. -/
def blk (line : ℕ → Formula B) : ℕ → ℕ → Formula B
  | 0, a => line a
  | k + 1, a => g.conj (blk line k a) (blk line k (a + 2 ^ k))

theorem size_blk_le (line : ℕ → Formula B) {M : ℕ} (hM : 1 ≤ M) (hline : ∀ i, (line i).size ≤ M)
    (k a : ℕ) : (g.blk line k a).size ≤ g.G.size ^ k * M := by
  induction k generalizing a with
  | zero => simpa [blk] using hline a
  | succ k ih =>
    have hG : 1 ≤ g.G.size := g.G.size_pos
    have h1 : 1 ≤ g.G.size ^ k * M := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity)
      (by omega))
    calc (g.blk line (k + 1) a).size ≤ g.G.size * (g.G.size ^ k * M) :=
          g.size_conj_le _ _ h1 (ih a) (ih _)
      _ = g.G.size ^ (k + 1) * M := by ring

end ConjGadget

section Strategy

variable (g : ConjGadget B) (line : ℕ → Formula B) {s K : ℕ}

/-- Every line before `a` lies in a block that is labelled true. -/
def Cov (K : ℕ) (ρ : Record B) (a : ℕ) : Prop :=
  ∀ j < a, ∃ k ≤ K, ∃ a', a' ≤ j ∧ j < a' + 2 ^ k ∧ (g.blk line k a', true) ∈ ρ

theorem Cov.mono {g : ConjGadget B} {line : ℕ → Formula B} {K : ℕ} {ρ ρ' : Record B} {a : ℕ}
    (h : Cov g line K ρ a) (hsub : ρ ⊆ ρ') : Cov g line K ρ' a := fun j hj => by
  obtain ⟨k, hk, a', h1, h2, h3⟩ := h j hj
  exact ⟨k, hk, a', h1, h2, hsub h3⟩

/-- Descending from a block labelled true to one of its lines. -/
theorem Forces.descend (hblk : ∀ k ≤ K, ∀ a, (g.blk line k a).size ≤ s) :
    ∀ k ≤ K, ∀ (a j : ℕ) (ρ : Record B) (d : ℕ), (g.blk line k a, true) ∈ ρ → a ≤ j →
      j < a + 2 ^ k →
      (∀ ρ' : Record B, ρ ⊆ ρ' → (line j, true) ∈ ρ' → Forces s d ρ') →
      Forces s (d + k * (g.G.size + 2)) ρ := by
  intro k
  induction k with
  | zero =>
    intro _ a j ρ d hmem haj hj hcont
    have : j = a := by simpa using Nat.le_antisymm (Nat.lt_succ_iff.1 (by simpa using hj)) haj
    subst this
    simpa using hcont ρ (List.Subset.refl _) hmem
  | succ k ih =>
    intro hk a j ρ d hmem haj hj hcont
    have hk' : k ≤ K := Nat.le_of_succ_le hk
    have hsz := g.size_internals_le (hblk k hk' a) (hblk k hk' (a + 2 ^ k)) (hblk (k + 1) hk a)
    have key := Forces.ask_list (d := d + k * (g.G.size + 2)) _ hsz ρ fun ρ' hsub hlab => by
      by_cases hcon : Contradictory ρ'
      · exact .done hcon
      · obtain ⟨x, hx⟩ := hlab (g.blk line k a) (by simp [ConjGadget.internals])
        obtain ⟨y, hy⟩ := hlab (g.blk line k (a + 2 ^ k)) (by simp [ConjGadget.internals])
        have hxy := label_unique hcon (g.conj_label hcon hlab hx hy) (hsub hmem)
        have hx1 : x = true := by cases x <;> simp_all
        have hy1 : y = true := by cases y <;> simp_all
        subst hx1 hy1
        by_cases hlt : j < a + 2 ^ k
        · exact ih hk' a j ρ' d hx haj hlt fun ρ'' hsub' hj' =>
            hcont ρ'' (fun z hz => hsub' (hsub hz)) hj'
        · refine ih hk' (a + 2 ^ k) j ρ' d hy (Nat.le_of_not_lt hlt) ?_ fun ρ'' hsub' hj' =>
            hcont ρ'' (fun z hz => hsub' (hsub hz)) hj'
          rw [pow_succ] at hj
          omega
    rw [g.internals_length] at key
    refine key.mono_depth ?_
    rw [Nat.succ_mul]
    omega

/-- Certifying all premises of an inference as true. -/
theorem Forces.premises (hblk : ∀ k ≤ K, ∀ a, (g.blk line k a).size ≤ s)
    (θ : ℕ → Formula B) (a : ℕ) :
    ∀ (ps : List (Formula B)) (ρ : Record B) (d : ℕ), Cov g line K ρ a →
      (∀ P ∈ ps, ∃ j < a, P.subst θ = line j) →
      (∀ ρ' : Record B, ρ ⊆ ρ' → (∀ P ∈ ps, (P.subst θ, true) ∈ ρ') → Forces s d ρ') →
      Forces s (d + ps.length * (K * (g.G.size + 2))) ρ := by
  intro ps
  induction ps with
  | nil =>
    intro ρ d _ _ hcont
    simpa using hcont ρ (List.Subset.refl _) (by simp)
  | cons P ps ih =>
    intro ρ d hcov hps hcont
    obtain ⟨j, hja, hj⟩ := hps P List.mem_cons_self
    obtain ⟨k, hk, a', h1, h2, h3⟩ := hcov j hja
    have h := Forces.descend g line hblk k hk a' j ρ (d + ps.length * (K * (g.G.size + 2))) h3 h1
      h2 fun ρ' hsub hj' =>
        ih ρ' d (hcov.mono hsub) (fun Q hQ => hps Q (List.mem_cons_of_mem _ hQ))
          fun ρ'' hsub' hall => hcont ρ'' (fun z hz => hsub' (hsub hz)) fun Q hQ => by
            rcases List.mem_cons.1 hQ with rfl | hQ
            · rw [hj]
              exact hsub' hj'
            · exact hall Q hQ
    refine h.mono_depth ?_
    rw [List.length_cons, Nat.succ_mul]
    have : k * (g.G.size + 2) ≤ K * (g.G.size + 2) := Nat.mul_le_mul_right _ hk
    omega

variable (R : List (Rule B))

/-- The lines form a hypothesis-free derivation: each is inferred from earlier lines. -/
def Justified (R : List (Rule B)) (line : ℕ → Formula B) : Prop :=
  ∀ i, ∃ r ∈ R, ∃ θ : ℕ → Formula B, r.concl.subst θ = line i ∧
    ∀ P ∈ r.prems, ∃ j < i, P.subst θ = line j

private theorem length_le_weight (r : Rule B) : r.prems.length ≤ r.weight := by
  have h : ∀ l : List (Formula B), l.length ≤ (l.map Formula.size).sum := by
    intro l
    induction l with
    | nil => simp
    | cons X l ih =>
      have := X.size_pos
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have := h r.prems
  simp only [Rule.weight, List.map_cons, List.sum_cons]
  omega

private theorem weight_le_ruleWeight {r : Rule B} (hr : r ∈ R) : r.weight ≤ ruleWeight R := by
  unfold ruleWeight
  induction R with
  | nil => simp at hr
  | cons r' R ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hr with rfl | hr
    · exact Nat.le_add_right _ _
    · exact le_trans (ih hr) (Nat.le_add_left _ _)

/-- A line labelled false, all of whose predecessors are covered by true blocks, is refuted. -/
theorem Forces.line_step (hR : ∀ r ∈ R, r.Sound) (hjust : Justified R line)
    (hblk : ∀ k ≤ K, ∀ a, (g.blk line k a).size ≤ s) (a : ℕ) (ρ : Record B)
    (hfalse : (line a, false) ∈ ρ) (hcov : Cov g line K ρ a) :
    Forces s (ruleWeight R + ruleWeight R * (K * (g.G.size + 2))) ρ := by
  obtain ⟨r, hr, θ, hθ, hprems⟩ := hjust a
  have hline : ∀ i, (line i).size ≤ s := fun i => hblk 0 (Nat.zero_le _) i
  have h := Forces.premises g line hblk θ a r.prems ρ r.weight hcov hprems fun ρ' hsub hall => by
    refine Forces.of_rule (hR r hr) θ ρ' ?_ hall ?_
    · intro X hX
      rcases List.mem_cons.1 hX with rfl | hX
      · rw [hθ]
        exact hline a
      · obtain ⟨j, -, hj⟩ := hprems X hX
        rw [hj]
        exact hline j
    · rw [hθ]
      exact hsub hfalse
  refine h.mono_depth ?_
  have h1 := weight_le_ruleWeight R hr
  have h2 := length_le_weight r
  have h3 : r.prems.length * (K * (g.G.size + 2)) ≤ ruleWeight R * (K * (g.G.size + 2)) :=
    Nat.mul_le_mul_right _ (le_trans h2 h1)
  omega

/-- Searching a block labelled false for its first false line. -/
theorem Forces.search (hR : ∀ r ∈ R, r.Sound) (hjust : Justified R line)
    (hblk : ∀ k ≤ K, ∀ a, (g.blk line k a).size ≤ s) :
    ∀ k ≤ K, ∀ (a : ℕ) (ρ : Record B), (g.blk line k a, false) ∈ ρ → Cov g line K ρ a →
      Forces s (k * (g.G.size + 3) +
        (ruleWeight R + ruleWeight R * (K * (g.G.size + 2)))) ρ := by
  intro k
  induction k with
  | zero =>
    intro _ a ρ hfalse hcov
    simpa using Forces.line_step g line R hR hjust hblk a ρ hfalse hcov
  | succ k ih =>
    intro hk a ρ hfalse hcov
    have hk' : k ≤ K := Nat.le_of_succ_le hk
    set c₂ := ruleWeight R + ruleWeight R * (K * (g.G.size + 2)) with hc₂
    have hsz := g.size_internals_le (hblk k hk' a) (hblk k hk' (a + 2 ^ k)) (hblk (k + 1) hk a)
    -- first branch: the left half is labelled false
    have hleft : Forces s (k * (g.G.size + 3) + c₂ + (g.G.size + 2))
        ((g.blk line k a, false) :: ρ) :=
      (ih hk' a _ List.mem_cons_self (hcov.mono (List.subset_cons_self _ _))).mono_depth
        (Nat.le_add_right _ _)
    -- second branch: the left half is labelled true
    have hright : Forces s (k * (g.G.size + 3) + c₂ + (g.G.size + 2))
        ((g.blk line k a, true) :: ρ) := by
      have key := Forces.ask_list (d := k * (g.G.size + 3) + c₂) _ hsz
        ((g.blk line k a, true) :: ρ) fun ρ' hsub hlab => by
          by_cases hcon : Contradictory ρ'
          · exact .done hcon
          · obtain ⟨y, hy⟩ := hlab (g.blk line k (a + 2 ^ k)) (by simp [ConjGadget.internals])
            have hx : (g.blk line k a, true) ∈ ρ' := hsub List.mem_cons_self
            have hxy := label_unique hcon (g.conj_label hcon hlab hx hy)
              (hsub (List.mem_cons_of_mem _ hfalse))
            have hy0 : y = false := by cases y <;> simp_all
            subst hy0
            refine ih hk' (a + 2 ^ k) ρ' hy fun j hj => ?_
            by_cases hja : j < a
            · exact (hcov.mono fun z hz => hsub (List.mem_cons_of_mem _ hz)) j hja
            · exact ⟨k, hk', a, Nat.le_of_not_lt hja, hj, hx⟩
      rw [g.internals_length] at key
      exact key
    have := Forces.ask (g.blk line k a) (hblk k hk' a) hright hleft
    refine this.mono_depth ?_
    rw [Nat.succ_mul]
    omega

/-- **The Prover's strategy from a derivation.** If the lines `line 0, line 1, …` form a
hypothesis-free derivation by sound rules and `t < 2 ^ K`, then an Adversary claiming that
`line t` is false is convicted within `1 + K (|G| + 3) + W + W K (|G| + 2)` queries, each a block
of the balanced conjunction of the lines, a formula opening such a block, or an instance of a
subformula of a rule. -/
theorem Forces.of_lines (hR : ∀ r ∈ R, r.Sound) (hjust : Justified R line)
    (hblk : ∀ k ≤ K, ∀ a, (g.blk line k a).size ≤ s) (t : ℕ) (ht : t < 2 ^ K) :
    Forces s (1 + K * (g.G.size + 3) +
      (ruleWeight R + ruleWeight R * (K * (g.G.size + 2)))) [(line t, false)] := by
  set c₂ := ruleWeight R + ruleWeight R * (K * (g.G.size + 2)) with hc₂
  have htrue : Forces s (K * (g.G.size + 3) + c₂) [(g.blk line K 0, true), (line t, false)] := by
    have h := Forces.descend g line hblk K le_rfl 0 t
      [(g.blk line K 0, true), (line t, false)] 0 List.mem_cons_self (Nat.zero_le _)
      (by simpa using ht) fun ρ' hsub ht' =>
        .done (Or.inl ⟨line t, ht', hsub (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    refine h.mono_depth ?_
    have : K * (g.G.size + 2) ≤ K * (g.G.size + 3) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hfalse : Forces s (K * (g.G.size + 3) + c₂)
      [(g.blk line K 0, false), (line t, false)] :=
    Forces.search g line R hR hjust hblk K le_rfl 0 _ List.mem_cons_self
      fun j hj => absurd hj (Nat.not_lt_zero j)
  have := Forces.ask (g.blk line K 0) (hblk K le_rfl 0) htrue hfalse
  refine this.mono_depth ?_
  omega

end Strategy

end TruthMines.FregeLowerBounds
