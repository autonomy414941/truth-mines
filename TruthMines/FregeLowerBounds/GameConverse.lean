module

public import TruthMines.FregeLowerBounds.GameProof

/-!
# Prover strategies give Frege proofs: the game criterion is an equivalence

The converse of `FregeSystem.forces_of_proves` (Pudlák–Buss, CSL 1994; Krajíček, *Proof
Complexity*, CUP 2019, Lemma 2.2.3). A Prover strategy convicting an Adversary who claims `¬τ`
within `d` queries of size at most `s` is unfolded into a tree-like proof of `τ`: at a position with
record `ρ` the proof contains the line `⋀ρ → ⊥`, a leaf is closed by projecting the conjunction
`⋀ρ` to the two or three answers forming the simple contradiction, and a query `A` is a cut on `A`.

* `Forces.exists_proof`: the proof, in the auxiliary Frege system `gameSystem` (the Hilbert
  calculus with nine derived rules), has at most `2 ^ d * (2 * d + 6) + 1` lines, each of size at
  most `2 * (|τ| + 7 + d * (s + 4)) + 5`.
* `exists_hilbert_proof_of_forces`: the same for the Hilbert calculus, up to the constant of the
  Cook–Reckhow simulation.
* `FregeSystem.polynomiallyBounded_iff_forces`: a Frege system over `{→, ¬}` is polynomially
  bounded **iff** for some `k` the Prover wins the game for every tautology `τ` within
  `k ⌈log₂ |τ|⌉ + k` queries of size at most `|τ| ^ k + k`.
* `forall_not_polynomiallyBounded_iff_adversary`: the open problem over `{→, ¬}` is **equivalent**
  to the existence, for every `k`, of a tautology on which the Adversary survives that long.

* `not_forces_of_large_arg`: the bound on the size of the queries cannot be lowered below the size
  of the tautology. If an immediate subformula of `τ` is larger than the bound, the Prover never
  wins, whatever the number of queries.

This is a reformulation of the open problem, not progress on it: no Adversary strategy beyond
`O(log n)` rounds is known for any family of tautologies.
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {B : Basis}

/-! ## General lemmas on derivations -/

theorem Derivation.mono_rules {R R' : List (Rule B)} {Γ : Set (Formula B)} {π : List (Formula B)}
    (hsub : ∀ r ∈ R, r ∈ R') (h : Derivation R Γ π) : Derivation R' Γ π := by
  induction h with
  | nil => exact .nil
  | hyp _ hA ih => exact .hyp ih hA
  | rule r θ _ hr hp ih => exact .rule r θ ih (hsub r hr) hp

/-- One inference, with the instance of the rule computed beforehand. -/
theorem Derivation.step {R : List (Rule B)} {Γ : Set (Formula B)} {π : List (Formula B)}
    (h : Derivation R Γ π) {r : Rule B} (hr : r ∈ R) (θ : ℕ → Formula B)
    {prems : List (Formula B)} {concl : Formula B}
    (hprems : r.prems.map (fun P => P.subst θ) = prems) (hconcl : r.concl.subst θ = concl)
    (hp : ∀ P ∈ prems, P ∈ π) : Derivation R Γ (concl :: π) := by
  subst hprems hconcl
  exact .rule r θ h hr fun P hP => hp _ (List.mem_map_of_mem hP)

theorem proofSize_le_length_mul {π : List (Formula B)} {M : ℕ} (h : ∀ A ∈ π, A.size ≤ M) :
    proofSize π ≤ π.length * M := by
  induction π with
  | nil => simp [proofSize]
  | cons A π ih =>
    have h1 := ih fun C hC => h C (List.mem_cons_of_mem _ hC)
    have h2 := h A List.mem_cons_self
    rw [proofSize_cons, List.length_cons, Nat.succ_mul]
    omega

/-! ## Conjunctions of answers -/

/-- Conjunction over `{→, ¬}`: `¬(A → ¬C)`. -/
def cnj (A C : PF) : PF := neg (imp A (neg C))

theorem eval_cnj (A C : PF) (v : ℕ → Bool) : (cnj A C).eval v = (A.eval v && C.eval v) := by
  simp only [cnj, eval_neg, eval_imp]
  cases A.eval v <;> cases C.eval v <;> rfl

theorem subst_cnj (θ : ℕ → PF) (A C : PF) :
    (cnj A C).subst θ = cnj (A.subst θ) (C.subst θ) := by
  simp only [cnj, subst_neg, subst_imp]

theorem size_cnj (A C : PF) : (cnj A C).size = A.size + C.size + 3 := by
  simp only [cnj, size_neg, size_imp]
  omega

/-- The formula asserted by an answer: `A` for "true", `¬A` for "false". -/
def recLit : PF × Bool → PF
  | (A, true) => A
  | (A, false) => neg A

/-- The conjunction of all answers of a record. -/
def recConj : Record inBasis → PF
  | [] => idTaut
  | x :: ρ => cnj (recConj ρ) (recLit x)

/-- A refutable formula: `¬(p₀ → p₀)`. -/
def fls : PF := neg idTaut

theorem size_idTaut : idTaut.size = 3 := by
  simp [idTaut, size_imp, Formula.size]

theorem size_fls : fls.size = 4 := by
  rw [fls, size_neg, size_idTaut]

theorem size_recLit_le (x : PF × Bool) : (recLit x).size ≤ x.1.size + 1 := by
  obtain ⟨A, b⟩ := x
  cases b
  · exact le_of_eq (size_neg A)
  · exact Nat.le_succ _

theorem app_imp_eq (args : Fin (inBasis.arity INOp.imp) → PF) :
    Formula.app (B := inBasis) INOp.imp args = imp (args (0 : Fin 2)) (args (1 : Fin 2)) := by
  unfold imp
  congr 1
  funext (i : Fin 2)
  fin_cases i <;> rfl

theorem app_neg_eq (args : Fin (inBasis.arity INOp.neg) → PF) :
    Formula.app (B := inBasis) INOp.neg args = neg (args (0 : Fin 1)) := by
  unfold neg Formula.un
  congr 1
  funext (i : Fin 1)
  fin_cases i
  rfl

/-! ## The auxiliary Frege system -/

/-- `u → u`. -/
def ruleId : Rule inBasis := ⟨[], imp (.var 0) (.var 0)⟩

/-- From `u → a ∧ c` infer `u → a`. -/
def rulePL : Rule inBasis := ⟨[imp (.var 0) (cnj (.var 1) (.var 2))], imp (.var 0) (.var 1)⟩

/-- From `u → a ∧ c` infer `u → c`. -/
def rulePR : Rule inBasis := ⟨[imp (.var 0) (cnj (.var 1) (.var 2))], imp (.var 0) (.var 2)⟩

/-- Cut: from `u ∧ a → w` and `u ∧ ¬a → w` infer `u → w`. -/
def ruleCase : Rule inBasis :=
  ⟨[imp (cnj (.var 0) (.var 1)) (.var 2), imp (cnj (.var 0) (neg (.var 1))) (.var 2)],
    imp (.var 0) (.var 2)⟩

/-- From `u → a` and `u → ¬a` infer `u → w`. -/
def ruleC1 : Rule inBasis :=
  ⟨[imp (.var 0) (.var 1), imp (.var 0) (neg (.var 1))], imp (.var 0) (.var 3)⟩

/-- From `u → c` and `u → ¬(a → c)` infer `u → w`. -/
def ruleC2 : Rule inBasis :=
  ⟨[imp (.var 0) (.var 2), imp (.var 0) (neg (imp (.var 1) (.var 2)))], imp (.var 0) (.var 3)⟩

/-- From `u → a`, `u → ¬c` and `u → (a → c)` infer `u → w`. -/
def ruleC3 : Rule inBasis :=
  ⟨[imp (.var 0) (.var 1), imp (.var 0) (neg (.var 2)), imp (.var 0) (imp (.var 1) (.var 2))],
    imp (.var 0) (.var 3)⟩

/-- From `u → ¬a` and `u → ¬(a → c)` infer `u → w`. -/
def ruleC4 : Rule inBasis :=
  ⟨[imp (.var 0) (neg (.var 1)), imp (.var 0) (neg (imp (.var 1) (.var 2)))],
    imp (.var 0) (.var 3)⟩

/-- From `t ∧ ¬a → ¬t` and `t` infer `a`. -/
def ruleFin : Rule inBasis :=
  ⟨[imp (cnj (.var 0) (neg (.var 1))) (neg (.var 0)), .var 0], .var 1⟩

/-- The derived rules used to unfold a Prover strategy. -/
def extraRules : List (Rule inBasis) :=
  [ruleId, rulePL, rulePR, ruleCase, ruleC1, ruleC2, ruleC3, ruleC4, ruleFin]

/-- The rules of the auxiliary system: the Hilbert calculus and the derived rules. -/
def gameRules : List (Rule inBasis) := hilbertRules ++ extraRules

theorem extraRules_sound : ∀ r ∈ extraRules, r.Sound := by
  intro r hr v hv
  simp only [extraRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [ruleId, eval_imp, Formula.eval]
    cases v 0 <;> rfl
  · have h := hv _ List.mem_cons_self
    simp only [rulePL, eval_imp, eval_cnj, Formula.eval] at h ⊢
    revert h
    cases v 0 <;> cases v 1 <;> cases v 2 <;> simp
  · have h := hv _ List.mem_cons_self
    simp only [rulePR, eval_imp, eval_cnj, Formula.eval] at h ⊢
    revert h
    cases v 0 <;> cases v 1 <;> cases v 2 <;> simp
  · have h1 := hv _ List.mem_cons_self
    have h2 := hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ruleCase, eval_imp, eval_cnj, eval_neg, Formula.eval] at h1 h2 ⊢
    revert h1 h2
    cases v 0 <;> cases v 1 <;> cases v 2 <;> simp
  · have h1 := hv _ List.mem_cons_self
    have h2 := hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ruleC1, eval_imp, eval_neg, Formula.eval] at h1 h2 ⊢
    revert h1 h2
    cases v 0 <;> cases v 1 <;> cases v 3 <;> simp
  · have h1 := hv _ List.mem_cons_self
    have h2 := hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ruleC2, eval_imp, eval_neg, Formula.eval] at h1 h2 ⊢
    revert h1 h2
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> simp
  · have h1 := hv _ List.mem_cons_self
    have h2 := hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 := hv _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [ruleC3, eval_imp, eval_neg, Formula.eval] at h1 h2 h3 ⊢
    revert h1 h2 h3
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> simp
  · have h1 := hv _ List.mem_cons_self
    have h2 := hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ruleC4, eval_imp, eval_neg, Formula.eval] at h1 h2 ⊢
    revert h1 h2
    cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> simp
  · have h1 := hv _ List.mem_cons_self
    have h2 := hv _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [ruleFin, eval_imp, eval_cnj, eval_neg, Formula.eval] at h1 h2 ⊢
    revert h1 h2
    cases v 0 <;> cases v 1 <;> simp

/-- The auxiliary Frege system: the Hilbert calculus with nine derived rules. -/
def gameSystem : FregeSystem inBasis where
  rules := gameRules
  sound r hr := by
    rcases List.mem_append.1 hr with hr | hr
    · exact hilbertRules_sound r hr
    · exact extraRules_sound r hr
  complete Γ A h := by
    obtain ⟨π, hπ, hA⟩ := hilbert.complete Γ A h
    exact ⟨π, hπ.mono_rules fun r hr => List.mem_append_left _ hr, hA⟩

/-- The substitution `p₀ ↦ A, p₁ ↦ C, p₂ ↦ D, pₙ ↦ E` for `n ≥ 3`. -/
def sub4 (A C D E : PF) : ℕ → PF
  | 0 => A
  | 1 => C
  | 2 => D
  | _ => E

theorem mem_gameRules {r : Rule inBasis} (h : r ∈ extraRules) : r ∈ gameRules :=
  List.mem_append_right _ h

variable {π : List PF}

theorem gd_id (h : Derivation gameRules ∅ π) (U : PF) :
    Derivation gameRules ∅ (imp U U :: π) :=
  h.step (r := ruleId) (mem_gameRules (by simp [extraRules])) (sub4 U U U U) (prems := [])
    (by simp [ruleId]) (by simp [ruleId, subst_imp, Formula.subst, sub4]) (by simp)

theorem gd_pl (h : Derivation gameRules ∅ π) {U A C : PF} (h1 : imp U (cnj A C) ∈ π) :
    Derivation gameRules ∅ (imp U A :: π) :=
  h.step (r := rulePL) (mem_gameRules (by simp [extraRules])) (sub4 U A C C)
    (prems := [imp U (cnj A C)])
    (by simp [rulePL, subst_imp, subst_cnj, Formula.subst, sub4])
    (by simp [rulePL, subst_imp, Formula.subst, sub4]) (by simpa using h1)

theorem gd_pr (h : Derivation gameRules ∅ π) {U A C : PF} (h1 : imp U (cnj A C) ∈ π) :
    Derivation gameRules ∅ (imp U C :: π) :=
  h.step (r := rulePR) (mem_gameRules (by simp [extraRules])) (sub4 U A C C)
    (prems := [imp U (cnj A C)])
    (by simp [rulePR, subst_imp, subst_cnj, Formula.subst, sub4])
    (by simp [rulePR, subst_imp, Formula.subst, sub4]) (by simpa using h1)

theorem gd_case (h : Derivation gameRules ∅ π) {U A W : PF} (h1 : imp (cnj U A) W ∈ π)
    (h2 : imp (cnj U (neg A)) W ∈ π) : Derivation gameRules ∅ (imp U W :: π) :=
  h.step (r := ruleCase) (mem_gameRules (by simp [extraRules])) (sub4 U A W W)
    (prems := [imp (cnj U A) W, imp (cnj U (neg A)) W])
    (by simp [ruleCase, subst_imp, subst_cnj, subst_neg, Formula.subst, sub4])
    (by simp [ruleCase, subst_imp, Formula.subst, sub4]) (by simp [h1, h2])

theorem gd_c1 (h : Derivation gameRules ∅ π) {U A W : PF} (h1 : imp U A ∈ π)
    (h2 : imp U (neg A) ∈ π) : Derivation gameRules ∅ (imp U W :: π) :=
  h.step (r := ruleC1) (mem_gameRules (by simp [extraRules])) (sub4 U A A W)
    (prems := [imp U A, imp U (neg A)])
    (by simp [ruleC1, subst_imp, subst_neg, Formula.subst, sub4])
    (by simp [ruleC1, subst_imp, Formula.subst, sub4]) (by simp [h1, h2])

theorem gd_c2 (h : Derivation gameRules ∅ π) {U A C W : PF} (h1 : imp U C ∈ π)
    (h2 : imp U (neg (imp A C)) ∈ π) : Derivation gameRules ∅ (imp U W :: π) :=
  h.step (r := ruleC2) (mem_gameRules (by simp [extraRules])) (sub4 U A C W)
    (prems := [imp U C, imp U (neg (imp A C))])
    (by simp [ruleC2, subst_imp, subst_neg, Formula.subst, sub4])
    (by simp [ruleC2, subst_imp, Formula.subst, sub4]) (by simp [h1, h2])

theorem gd_c3 (h : Derivation gameRules ∅ π) {U A C W : PF} (h1 : imp U A ∈ π)
    (h2 : imp U (neg C) ∈ π) (h3 : imp U (imp A C) ∈ π) :
    Derivation gameRules ∅ (imp U W :: π) :=
  h.step (r := ruleC3) (mem_gameRules (by simp [extraRules])) (sub4 U A C W)
    (prems := [imp U A, imp U (neg C), imp U (imp A C)])
    (by simp [ruleC3, subst_imp, subst_neg, Formula.subst, sub4])
    (by simp [ruleC3, subst_imp, Formula.subst, sub4]) (by simp [h1, h2, h3])

theorem gd_c4 (h : Derivation gameRules ∅ π) {U A C W : PF} (h1 : imp U (neg A) ∈ π)
    (h2 : imp U (neg (imp A C)) ∈ π) : Derivation gameRules ∅ (imp U W :: π) :=
  h.step (r := ruleC4) (mem_gameRules (by simp [extraRules])) (sub4 U A C W)
    (prems := [imp U (neg A), imp U (neg (imp A C))])
    (by simp [ruleC4, subst_imp, subst_neg, Formula.subst, sub4])
    (by simp [ruleC4, subst_imp, Formula.subst, sub4]) (by simp [h1, h2])

theorem gd_fin (h : Derivation gameRules ∅ π) {T A : PF}
    (h1 : imp (cnj T (neg A)) (neg T) ∈ π) (h2 : T ∈ π) : Derivation gameRules ∅ (A :: π) :=
  h.step (r := ruleFin) (mem_gameRules (by simp [extraRules])) (sub4 T A A A)
    (prems := [imp (cnj T (neg A)) (neg T), T])
    (by simp [ruleFin, subst_imp, subst_cnj, subst_neg, Formula.subst, sub4])
    (by simp [ruleFin, Formula.subst, sub4]) (by simp [h1, h2])

/-! ## Unfolding a strategy -/

/-- From `U → ⋀ρ` all the lines `U → L`, `L` an answer of `ρ`, follow in `2 |ρ|` steps. -/
theorem proj_lines (U : PF) (ρ : Record inBasis) : ∀ {π : List PF},
    Derivation gameRules ∅ π → imp U (recConj ρ) ∈ π →
    ∃ π', Derivation gameRules ∅ π' ∧ (∀ A ∈ π, A ∈ π') ∧
      (∀ x ∈ ρ, imp U (recLit x) ∈ π') ∧ π'.length = π.length + 2 * ρ.length ∧
      ∀ A ∈ π', A ∈ π ∨ A.size ≤ U.size + (recConj ρ).size + 1 := by
  induction ρ with
  | nil =>
    intro π hπ _
    exact ⟨π, hπ, fun _ h => h, by simp, by simp, fun A hA => Or.inl hA⟩
  | cons x ρ ih =>
    intro π hπ hU
    have hU' : imp U (cnj (recConj ρ) (recLit x)) ∈ π := hU
    have h1 : Derivation gameRules ∅ (imp U (recConj ρ) :: π) := gd_pl hπ hU'
    have h2 : Derivation gameRules ∅ (imp U (recLit x) :: imp U (recConj ρ) :: π) :=
      gd_pr h1 (List.mem_cons_of_mem _ hU')
    obtain ⟨π', hπ', hsub, hlit, hlen, hsz⟩ :=
      ih h2 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hsize : (recConj (x :: ρ)).size = (recConj ρ).size + (recLit x).size + 3 :=
      size_cnj _ _
    refine ⟨π', hπ',
      fun A hA => hsub A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA)), ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hsub _ List.mem_cons_self
      · exact hlit y hy
    · rw [hlen]
      simp only [List.length_cons]
      omega
    · intro A hA
      rcases hsz A hA with hA | hA
      · rcases List.mem_cons.1 hA with rfl | hA
        · right
          rw [size_imp, hsize]
          omega
        · rcases List.mem_cons.1 hA with rfl | hA
          · right
            rw [size_imp, hsize]
            omega
          · exact Or.inl hA
      · right
        rw [hsize]
        omega

/-- **A Prover strategy is a tree-like refutation of the record.** -/
theorem Forces.exists_refutation {s d : ℕ} {ρ : Record inBasis} (h : Forces s d ρ) :
    ∃ π : List PF, Derivation gameRules ∅ π ∧ imp (recConj ρ) fls ∈ π ∧
      π.length + 1 ≤ 2 ^ d * (2 * ρ.length + 2 * d + 4) ∧
      ∀ A ∈ π, A.size ≤ 2 * ((recConj ρ).size + d * (s + 4)) + 5 := by
  induction h with
  | @done d ρ hc =>
    obtain ⟨U, hU⟩ : ∃ U, U = recConj ρ := ⟨_, rfl⟩
    rw [← hU]
    have h0 : Derivation gameRules ∅ [imp U U] := gd_id .nil U
    obtain ⟨π₁, hπ₁, -, hlit, hlen, hsz⟩ :=
      proj_lines U ρ h0 (by rw [← hU]; exact List.mem_cons_self)
    rw [← hU] at hsz
    have hfin : Derivation gameRules ∅ (imp U fls :: π₁) := by
      rcases hc with ⟨A, h1, h0⟩ | ⟨o, args, b, hargs, hnode⟩
      · exact gd_c1 hπ₁ (hlit _ h1) (hlit _ h0)
      · cases o with
        | imp =>
          rw [app_imp_eq] at hnode
          have hA := hargs (0 : Fin 2)
          have hC := hargs (1 : Fin 2)
          have hi : inBasis.interp INOp.imp b = (!(b (0 : Fin 2)) || b (1 : Fin 2)) := rfl
          rw [hi] at hnode
          obtain ⟨a, ha⟩ : ∃ a, b (0 : Fin 2) = a := ⟨_, rfl⟩
          obtain ⟨c, hc'⟩ : ∃ c, b (1 : Fin 2) = c := ⟨_, rfl⟩
          rw [ha] at hA hnode
          rw [hc'] at hC hnode
          cases a <;> cases c
          · exact gd_c4 hπ₁ (hlit _ hA) (hlit _ hnode)
          · exact gd_c2 hπ₁ (hlit _ hC) (hlit _ hnode)
          · exact gd_c3 hπ₁ (hlit _ hA) (hlit _ hC) (hlit _ hnode)
          · exact gd_c2 hπ₁ (hlit _ hC) (hlit _ hnode)
        | neg =>
          rw [app_neg_eq] at hnode
          have hA := hargs (0 : Fin 1)
          have hi : inBasis.interp INOp.neg b = !(b (0 : Fin 1)) := rfl
          rw [hi] at hnode
          obtain ⟨a, ha⟩ : ∃ a, b (0 : Fin 1) = a := ⟨_, rfl⟩
          rw [ha] at hA hnode
          cases a
          · exact gd_c1 hπ₁ (hlit _ hA) (hlit _ hnode)
          · exact gd_c1 hπ₁ (hlit _ hA) (hlit _ hnode)
    refine ⟨imp U fls :: π₁, hfin, List.mem_cons_self, ?_, ?_⟩
    · rw [List.length_cons, hlen]
      simp only [List.length_cons, List.length_nil]
      have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      calc 0 + 1 + 2 * ρ.length + 1 + 1 ≤ 1 * (2 * ρ.length + 2 * d + 4) := by omega
        _ ≤ 2 ^ d * (2 * ρ.length + 2 * d + 4) := Nat.mul_le_mul_right _ h2
    · intro A hA
      have hX : 0 ≤ d * (s + 4) := Nat.zero_le _
      rcases List.mem_cons.1 hA with rfl | hA
      · rw [size_imp, size_fls]
        omega
      · rcases hsz A hA with hA0 | hA1
        · rw [List.mem_singleton] at hA0
          rw [hA0, size_imp]
          omega
        · omega
  | @ask d ρ A hA h₁ h₀ ih₁ ih₀ =>
    obtain ⟨π₁, hπ₁, hm₁, hl₁, hs₁⟩ := ih₁
    obtain ⟨π₀, hπ₀, hm₀, hl₀, hs₀⟩ := ih₀
    have hm₁' : imp (cnj (recConj ρ) A) fls ∈ π₁ := hm₁
    have hm₀' : imp (cnj (recConj ρ) (neg A)) fls ∈ π₀ := hm₀
    have hder : Derivation gameRules ∅ (imp (recConj ρ) fls :: (π₁ ++ π₀)) :=
      gd_case (hπ₁.append hπ₀) (List.mem_append_left _ hm₁') (List.mem_append_right _ hm₀')
    have e1 : (recConj ((A, true) :: ρ)).size = (recConj ρ).size + A.size + 3 :=
      size_cnj _ _
    have e0 : (recConj ((A, false) :: ρ)).size = (recConj ρ).size + A.size + 4 := by
      change (cnj (recConj ρ) (neg A)).size = _
      rw [size_cnj, size_neg]
      omega
    have hmul : (d + 1) * (s + 4) = d * (s + 4) + (s + 4) := by ring
    refine ⟨_, hder, List.mem_cons_self, ?_, ?_⟩
    · simp only [List.length_cons, List.length_append] at hl₁ hl₀ ⊢
      rw [pow_succ]
      nlinarith [hl₁, hl₀]
    · intro C hC
      rcases List.mem_cons.1 hC with rfl | hC
      · rw [size_imp, size_fls, hmul]
        omega
      · rcases List.mem_append.1 hC with hC | hC
        · have := hs₁ C hC
          rw [e1] at this
          rw [hmul]
          omega
        · have := hs₀ C hC
          rw [e0] at this
          rw [hmul]
          omega

/-- **Prover strategies give Frege proofs** (the converse of `FregeSystem.forces_of_proves`). A
strategy convicting the Adversary who claims `¬τ` within `d` queries of size at most `s` yields a
proof of `τ` in the auxiliary system with at most `2 ^ d * (2 * d + 6) + 1` lines, each of size
at most `2 * (|τ| + 7 + d * (s + 4)) + 5`. -/
theorem Forces.exists_proof {s d : ℕ} {τ : PF} (h : Forces s d [(τ, false)]) :
    ∃ π : List PF, gameSystem.Proves π τ ∧ π.length ≤ 2 ^ d * (2 * d + 6) + 1 ∧
      ∀ A ∈ π, A.size ≤ 2 * (τ.size + 7 + d * (s + 4)) + 5 := by
  obtain ⟨π, hπ, hmem, hlen, hsz⟩ := h.exists_refutation
  have hmem' : imp (cnj idTaut (neg τ)) (neg idTaut) ∈ π := hmem
  have h1 : Derivation gameRules ∅ (idTaut :: π) := gd_id hπ (.var 0)
  have h2 : Derivation gameRules ∅ (τ :: idTaut :: π) :=
    gd_fin h1 (List.mem_cons_of_mem _ hmem') List.mem_cons_self
  have hsize : (recConj [(τ, false)]).size = τ.size + 7 := by
    change (cnj idTaut (neg τ)).size = _
    rw [size_cnj, size_neg, size_idTaut]
    omega
  rw [hsize] at hsz
  refine ⟨τ :: idTaut :: π, ⟨h2, List.mem_cons_self⟩, ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hlen ⊢
    have e : 2 * (0 + 1) + 2 * d + 4 = 2 * d + 6 := by ring
    rw [e] at hlen
    omega
  · intro A hA
    have hX : 0 ≤ d * (s + 4) := Nat.zero_le _
    rcases List.mem_cons.1 hA with rfl | hA
    · omega
    · rcases List.mem_cons.1 hA with rfl | hA
      · rw [size_idTaut]
        omega
      · exact hsz A hA

/-- The converse for the Hilbert calculus, with the constant `K` of the Cook–Reckhow simulation
of the auxiliary system. -/
theorem exists_hilbert_proof_of_forces :
    ∃ K : ℕ, ∀ (s d : ℕ) (τ : PF), Forces s d [(τ, false)] →
      ∃ π : List PF, hilbert.Proves π τ ∧
        proofSize π ≤ K * (2 ^ d * (2 * d + 6) + 1) ^ 2 * (2 * (τ.size + 7 + d * (s + 4)) + 5) := by
  obtain ⟨K, hK⟩ := gameSystem.simulation hilbert
  refine ⟨K, fun s d τ h => ?_⟩
  obtain ⟨π, ⟨hπ, hτ⟩, hlen, hsz⟩ := h.exists_proof
  obtain ⟨π', hπ', hsub, -, hsize⟩ := hK π hπ
  refine ⟨π', ⟨hπ', hsub τ hτ⟩, ?_⟩
  have h1 : proofSize π ≤ π.length * (2 * (τ.size + 7 + d * (s + 4)) + 5) :=
    proofSize_le_length_mul hsz
  calc proofSize π' ≤ K * π.length * proofSize π := hsize
    _ ≤ K * (2 ^ d * (2 * d + 6) + 1) *
        ((2 ^ d * (2 * d + 6) + 1) * (2 * (τ.size + 7 + d * (s + 4)) + 5)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hlen)
        (le_trans h1 (Nat.mul_le_mul_right _ hlen))
    _ = K * (2 ^ d * (2 * d + 6) + 1) ^ 2 * (2 * (τ.size + 7 + d * (s + 4)) + 5) := by ring

/-! ## The equivalence -/

/-- If for some `k` the Prover wins the game for every tautology `τ` within `k ⌈log₂ |τ|⌉ + k`
queries of size at most `|τ| ^ k + k`, the auxiliary system is polynomially bounded. -/
theorem gameSystem_polynomiallyBounded_of_forces
    (h : ∃ k : ℕ, ∀ τ : PF, τ.Tautology →
      Forces (τ.size ^ k + k) (k * Nat.clog 2 τ.size + k) [(τ, false)]) :
    gameSystem.PolynomiallyBounded := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 4 ^ k * (4 * k + 6) + 1 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = 4 * k * (k + 5) + 21 := ⟨_, rfl⟩
  refine ⟨2 * k + 2 + c₁ * c₂, fun τ hτ => ?_⟩
  obtain ⟨π, hπ, hlen, hsz⟩ := (hk τ hτ).exists_proof
  refine ⟨π, hπ, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = τ.size := ⟨_, rfl⟩
  rw [← hn] at hlen hsz ⊢
  have hn1 : 1 ≤ n := hn ▸ τ.size_pos
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.clog 2 n := ⟨_, rfl⟩
  rw [← hL] at hlen hsz
  have hLn : L ≤ n := by
    rw [hL]
    exact Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  have h2L : 2 ^ L ≤ 2 * n := hL ▸ two_pow_clog_le n hn1
  obtain ⟨P, hP⟩ : ∃ P, P = n ^ k := ⟨_, rfl⟩
  rw [← hP] at hsz
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_pow _ _ hn1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = n * P := ⟨_, rfl⟩
  have hnQ : n ≤ Q := by
    rw [hQ]
    exact Nat.le_mul_of_pos_right _ hP1
  have hQ1 : 1 ≤ Q := le_trans hn1 hnQ
  have h2d : 2 ^ (k * L + k) ≤ 4 ^ k * P := by
    calc 2 ^ (k * L + k) = (2 ^ L) ^ k * 2 ^ k := by rw [pow_add, mul_comm k L, pow_mul]
      _ ≤ (2 * n) ^ k * 2 ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2L k)
      _ = 4 ^ k * P := by
        rw [hP, mul_pow, show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
        ring
  obtain ⟨d, hd⟩ : ∃ d, d = k * L + k := ⟨_, rfl⟩
  rw [← hd] at hlen hsz h2d
  have hkn : k * L ≤ k * n := Nat.mul_le_mul_left k hLn
  have hk1 : k ≤ k * n := Nat.le_mul_of_pos_right _ hn1
  have hdn : d ≤ 2 * (k * n) := by
    rw [hd]
    omega
  have hlen' : π.length ≤ c₁ * Q := by
    calc π.length ≤ 2 ^ d * (2 * d + 6) + 1 := hlen
      _ ≤ 4 ^ k * P * (2 * (2 * (k * n)) + 6 * n) + Q := by
        apply Nat.add_le_add _ hQ1
        apply Nat.mul_le_mul h2d
        omega
      _ = c₁ * Q := by
        rw [hc₁, hQ]
        ring
  have hΛ : 2 * (n + 7 + d * (P + k + 4)) + 5 ≤ c₂ * Q := by
    have hkP : k ≤ k * P := Nat.le_mul_of_pos_right _ hP1
    have h1 : d * (P + k + 4) ≤ 2 * (k * n) * ((k + 5) * P) := by
      apply Nat.mul_le_mul hdn
      have e : (k + 5) * P = k * P + 5 * P := by ring
      omega
    calc 2 * (n + 7 + d * (P + k + 4)) + 5
        ≤ 2 * (Q + 7 * Q + 2 * (k * n) * ((k + 5) * P)) + 5 * Q := by omega
      _ = c₂ * Q := by
        rw [hc₂, hQ]
        ring
  calc proofSize π ≤ π.length * (2 * (n + 7 + d * (P + k + 4)) + 5) :=
      proofSize_le_length_mul hsz
    _ ≤ c₁ * Q * (c₂ * Q) := Nat.mul_le_mul hlen' hΛ
    _ = c₁ * c₂ * n ^ (2 * k + 2) := by
      rw [hQ, hP]
      ring
    _ ≤ n ^ (2 * k + 2 + c₁ * c₂) + (2 * k + 2 + c₁ * c₂) := poly_absorb _ _ _ hn1

/-- **The Pudlák–Buss characterization.** A Frege system over `{→, ¬}` is polynomially bounded if
and only if for some `k` the Prover convicts, for every tautology `τ`, an Adversary claiming `¬τ`
within `k ⌈log₂ |τ|⌉ + k` queries of size at most `|τ| ^ k + k`. -/
theorem FregeSystem.polynomiallyBounded_iff_forces (F : FregeSystem inBasis) :
    F.PolynomiallyBounded ↔ ∃ k : ℕ, ∀ τ : PF, τ.Tautology →
      Forces (τ.size ^ k + k) (k * Nat.clog 2 τ.size + k) [(τ, false)] := by
  constructor
  · intro hF
    by_contra hne
    refine F.not_polynomiallyBounded_of_adversary hilbertConj (fun k => ?_) hF
    by_contra hk
    exact hne ⟨k, fun τ hτ => by
      by_contra hforce
      exact hk ⟨τ, hτ, hforce⟩⟩
  · intro h
    exact (gameSystem_polynomiallyBounded_of_forces h).transfer F

/-- **The open problem over `{→, ¬}` as a statement about the game.** No Frege system over
`{→, ¬}` is polynomially bounded if and only if for every `k` there is a tautology `τ` on which
the Adversary survives `k ⌈log₂ |τ|⌉ + k` queries of size at most `|τ| ^ k + k`. This is an
equivalent form of the open problem; neither side is proved here. -/
theorem forall_not_polynomiallyBounded_iff_adversary :
    (∀ F : FregeSystem inBasis, ¬ F.PolynomiallyBounded) ↔
      ∀ k : ℕ, ∃ τ : PF, τ.Tautology ∧
        ¬ Forces (τ.size ^ k + k) (k * Nat.clog 2 τ.size + k) [(τ, false)] := by
  constructor
  · intro h k
    by_contra hk
    refine h hilbert ((hilbert.polynomiallyBounded_iff_forces).2 ⟨k, fun τ hτ => ?_⟩)
    by_contra hforce
    exact hk ⟨τ, hτ, hforce⟩
  · exact forall_not_polynomiallyBounded_of_adversary

/-! ## Queries smaller than the tautology are useless -/

theorem Formula.size_arg_lt (o : B.Op) (args : Fin (B.arity o) → Formula B)
    (i : Fin (B.arity o)) : (args i).size < (Formula.app o args).size := by
  have h : (args i).size ≤ ∑ j, (args j).size :=
    Finset.single_le_sum (f := fun j => (args j).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  simp only [Formula.size]
  omega

/-- **The bound on the size of the queries must reach the size of the tautology.** If some
immediate subformula of `τ` is larger than the bound `s`, the Prover never wins from the record
`[(τ, b)]`, whatever the number of queries: an Adversary who answers every query by its value under
a fixed assignment is never convicted, because the label of `τ` is never compared with labels of
all its immediate subformulas. Hence the game is informative only for `s ≥ |τ| - 1` when `τ` is a
negation, and the first regime of interest is that of queries of size linear in `|τ|`. -/
theorem not_forces_of_large_arg {s d : ℕ} {o : B.Op} {args : Fin (B.arity o) → Formula B}
    {i : Fin (B.arity o)} (hi : s < (args i).size) (b : Bool) :
    ¬ Forces s d [(Formula.app o args, b)] := by
  have key : ∀ {d : ℕ} {ρ : Record B}, Forces s d ρ →
      (∀ x ∈ ρ, x = (Formula.app o args, b) ∨
        (x.1.size ≤ s ∧ x.1.eval (fun _ => true) = x.2)) → False := by
    intro d ρ h
    induction h with
    | done hc =>
      intro hρ
      have hτ : s < (Formula.app o args).size := lt_trans hi (Formula.size_arg_lt o args i)
      rcases hc with ⟨A, h1, h0⟩ | ⟨o', args', b', hargs, hnode⟩
      · rcases hρ _ h1 with e1 | ⟨hs1, e1⟩
        · rcases hρ _ h0 with e0 | ⟨hs0, -⟩
          · have h1' : true = b := (Prod.mk.inj e1).2
            have h0' : false = b := (Prod.mk.inj e0).2
            rw [← h1'] at h0'
            exact Bool.noConfusion h0'
          · have hs0' : A.size ≤ s := hs0
            rw [(Prod.mk.inj e1).1] at hs0'
            omega
        · have hs1' : A.size ≤ s := hs1
          have e1' : A.eval (fun _ => true) = true := e1
          rcases hρ _ h0 with e0 | ⟨-, e0⟩
          · rw [(Prod.mk.inj e0).1] at hs1'
            omega
          · have e0' : A.eval (fun _ => true) = false := e0
            rw [e1'] at e0'
            exact Bool.noConfusion e0'
      · rcases hρ _ hnode with e | ⟨hs, e⟩
        · have e' : Formula.app o' args' = Formula.app o args := (Prod.mk.inj e).1
          cases e'
          rcases hρ _ (hargs i) with ea | ⟨hsa, -⟩
          · have h1 : args i = Formula.app o args := (Prod.mk.inj ea).1
            have h2 := Formula.size_arg_lt o args i
            rw [h1] at h2
            exact lt_irrefl _ h2
          · have hsa' : (args i).size ≤ s := hsa
            omega
        · have hs' : (Formula.app o' args').size ≤ s := hs
          have e' : (Formula.app o' args').eval (fun _ => true) = !B.interp o' b' := e
          have hb : (fun j => (args' j).eval (fun _ => true)) = b' := by
            funext j
            rcases hρ _ (hargs j) with ea | ⟨-, ea⟩
            · have h1 : args' j = Formula.app o args := (Prod.mk.inj ea).1
              have h2 := Formula.size_arg_lt o' args' j
              rw [h1] at h2
              omega
            · exact ea
          simp only [Formula.eval, hb] at e'
          cases hi' : B.interp o' b' <;> rw [hi'] at e' <;> exact Bool.noConfusion e'
    | @ask d ρ A hA _ _ ih₁ ih₀ =>
      intro hρ
      cases hv : A.eval (fun _ => true) with
      | true =>
        refine ih₁ fun x hx => ?_
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr ⟨hA, hv⟩
        · exact hρ x hx
      | false =>
        refine ih₀ fun x hx => ?_
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inr ⟨hA, hv⟩
        · exact hρ x hx
  exact fun h => key h fun x hx => Or.inl (List.mem_singleton.1 hx)

end TruthMines.FregeLowerBounds
