module

public import TruthMines.FregeLowerBounds.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.List.Perm.Subperm

/-!
# The active-subformula lower bound for Frege proofs

The best known unconditional lower bounds for unrestricted Frege systems are linear in the number
of lines and quadratic in the number of symbols. They rest on one syntactic observation
(Krajíček; Buss, *Some remarks on lengths of propositional proofs*, Arch. Math. Logic 34 (1995)):
if a formula `σ` is never matched against a non-variable position of a rule scheme in a proof `π`
of `τ`, then replacing `σ` by a fresh variable throughout `π` yields a proof of the result of that
replacement in `τ`. Hence every subformula `σ` of `τ` whose abstraction destroys tautologyhood
must be *active* in every proof of `τ`.

Main statements:

* `Derivation.map_repl`: the replacement of an inactive formula maps proofs to proofs;
* `FregeSystem.exists_touches_of_not_tautology`: essential formulas are active;
* `FregeSystem.essential_bound`: for every Frege system `F` and every proof `π` of `τ`, any
  duplicate-free list `E` of essential formulas satisfies
  `E.length ≤ c_F * π.length` and `∑_{σ ∈ E} |σ| ≤ c_F * proofSize π`, where `c_F` is the total
  symbol size of the rules of `F`.

Since a formula with `n` symbols has at most `n` subformulas, each of size at most `n`, this method
cannot give more than a quadratic size bound.
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {B : Basis}

/-! ## Soundness -/

/-- Every line of a derivation from `Γ` by sound rules holds under every assignment satisfying
`Γ`. -/
theorem Derivation.eval_eq_true {R : List (Rule B)} (hR : ∀ r ∈ R, r.Sound)
    {Γ : Set (Formula B)} {π : List (Formula B)} (h : Derivation R Γ π) (v : ℕ → Bool)
    (hv : ∀ P ∈ Γ, P.eval v = true) : ∀ A ∈ π, A.eval v = true := by
  induction h with
  | nil => simp
  | hyp _ hA ih =>
    intro A hA'
    rcases List.mem_cons.1 hA' with rfl | hA'
    · exact hv _ hA
    · exact ih A hA'
  | rule r θ _ hr hprems ih =>
    intro A hA'
    rcases List.mem_cons.1 hA' with rfl | hA'
    · rw [Formula.eval_subst]
      exact hR r hr _ fun P hP => by rw [← Formula.eval_subst]; exact ih _ (hprems P hP)
    · exact ih A hA'

/-- Frege proofs prove only tautologies. -/
theorem FregeSystem.Proves.tautology {F : FregeSystem B} {π : List (Formula B)} {τ : Formula B}
    (h : F.Proves π τ) : τ.Tautology := fun v =>
  h.1.eval_eq_true F.sound v (fun _ hP => absurd hP (Set.notMem_empty _)) τ h.2

/-! ## Replacing a formula by a variable -/

open Classical in
/-- Replace every (outermost) occurrence of the formula `σ` by the variable `q`. -/
noncomputable def Formula.repl : Formula B → Formula B → ℕ → Formula B
  | .var n, σ, q => if .var n = σ then .var q else .var n
  | .app o args, σ, q => if .app o args = σ then .var q else .app o fun i => (args i).repl σ q

theorem Formula.repl_self (σ : Formula B) (q : ℕ) : σ.repl σ q = .var q := by
  cases σ <;> simp [Formula.repl]

theorem Formula.repl_app_of_ne {σ : Formula B} (q : ℕ) {o : B.Op}
    {args : Fin (B.arity o) → Formula B} (h : Formula.app o args ≠ σ) :
    (Formula.app o args).repl σ q = .app o fun i => (args i).repl σ q := by
  simp [Formula.repl, h]

/-- Replacement commutes with a rule instance in which `σ` is not active. -/
theorem Formula.repl_subst (σ : Formula B) (q : ℕ) (θ : ℕ → Formula B) (C : Formula B)
    (h : ∀ D ∈ C.nvSub, D.subst θ ≠ σ) :
    (C.subst θ).repl σ q = C.subst fun n => (θ n).repl σ q := by
  induction C with
  | var n => rfl
  | app o args ih =>
    have h0 : Formula.app o (fun i => (args i).subst θ) ≠ σ :=
      h _ (Formula.mem_nvSub_app.2 (Or.inl rfl))
    simp only [Formula.subst]
    rw [Formula.repl_app_of_ne q h0]
    congr 1
    funext i
    exact ih i fun D hD => h D (Formula.mem_nvSub_app.2 (Or.inr ⟨i, hD⟩))

/-- `Touches R L σ`: when the line `L` is matched against a premise or conclusion scheme `P` of a
rule of `R`, the formula `σ` is the instance of a non-variable subformula of `P`. -/
def Touches (R : List (Rule B)) (L σ : Formula B) : Prop :=
  ∃ r ∈ R, ∃ P ∈ r.concl :: r.prems, ∃ θ : ℕ → Formula B, P.subst θ = L ∧
    ∃ C ∈ P.nvSub, C.subst θ = σ

/-- If `σ` is not active anywhere in a hypothesis-free derivation, replacing `σ` by a variable
throughout yields a derivation. -/
theorem Derivation.map_repl {R : List (Rule B)} {π : List (Formula B)}
    (h : Derivation R ∅ π) (σ : Formula B) (q : ℕ) (hσ : ∀ L ∈ π, ¬ Touches R L σ) :
    Derivation R ∅ (π.map fun A => A.repl σ q) := by
  induction h with
  | nil => exact .nil
  | hyp _ hA => exact absurd hA (Set.notMem_empty _)
  | @rule π r θ _ hr hprems ih =>
    have key : ∀ P ∈ r.concl :: r.prems, P.subst θ ∈ r.concl.subst θ :: π →
        (P.subst θ).repl σ q = P.subst fun n => (θ n).repl σ q := by
      intro P hP hL
      refine Formula.repl_subst σ q θ P fun D hD hEq => ?_
      exact hσ _ hL ⟨r, hr, P, hP, θ, rfl, D, hD, hEq⟩
    rw [List.map_cons, key r.concl List.mem_cons_self List.mem_cons_self]
    refine .rule r _ (ih fun L hL => hσ L (List.mem_cons_of_mem _ hL)) hr fun P hP => ?_
    rw [← key P (List.mem_cons_of_mem _ hP) (List.mem_cons_of_mem _ (hprems P hP))]
    exact List.mem_map_of_mem (f := fun A => A.repl σ q) (hprems P hP)

/-- **Essential formulas are active.** If abstracting `σ` to a variable in `τ` does not give a
tautology, then in every proof of `τ` some line is matched against a rule scheme with `σ` at a
non-variable position. -/
theorem FregeSystem.exists_touches_of_not_tautology (F : FregeSystem B) {π : List (Formula B)}
    {τ : Formula B} (h : F.Proves π τ) (σ : Formula B) (q : ℕ)
    (hσ : ¬ (τ.repl σ q).Tautology) : ∃ L ∈ π, Touches F.rules L σ := by
  by_contra hcon
  push Not at hcon
  have hd : Derivation F.rules ∅ (π.map fun A => A.repl σ q) := h.1.map_repl σ q hcon
  exact hσ (FregeSystem.Proves.tautology (F := F)
    ⟨hd, List.mem_map_of_mem (f := fun A => A.repl σ q) h.2⟩)

/-! ## Counting active formulas -/

/-- The total symbol size of a rule. -/
def Rule.weight (r : Rule B) : ℕ := ((r.concl :: r.prems).map Formula.size).sum

/-- The total symbol size of a list of rules: the constant `c_F` of the lower bound. -/
def ruleWeight (R : List (Rule B)) : ℕ := (R.map Rule.weight).sum

open Classical in
/-- A list containing every formula that can be active when the line `L` is matched against a
scheme of `R`. -/
noncomputable def touchList (R : List (Rule B)) (L : Formula B) : List (Formula B) :=
  R.flatMap fun r => (r.concl :: r.prems).flatMap fun P =>
    if h : ∃ θ : ℕ → Formula B, P.subst θ = L then P.nvSub.map fun C => C.subst h.choose else []

theorem mem_touchList {R : List (Rule B)} {L σ : Formula B} (h : Touches R L σ) :
    σ ∈ touchList R L := by
  obtain ⟨r, hr, P, hP, θ, hθ, C, hC, rfl⟩ := h
  have hex : ∃ θ : ℕ → Formula B, P.subst θ = L := ⟨θ, hθ⟩
  refine List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨P, hP, ?_⟩⟩
  simp only [hex, ↓reduceDIte]
  refine List.mem_map.2 ⟨C, hC, ?_⟩
  exact Formula.subst_eq_of_mem_nvSub (hex.choose_spec.trans hθ.symm) hC

theorem size_le_of_mem_touchList {R : List (Rule B)} {L σ : Formula B}
    (h : σ ∈ touchList R L) : σ.size ≤ L.size := by
  obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 h
  obtain ⟨P, -, hP⟩ := List.mem_flatMap.1 hr
  split_ifs at hP with hex
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hP
    calc (C.subst hex.choose).size ≤ (P.subst hex.choose).size :=
          Formula.size_subst_le_of_mem_nvSub _ hC
      _ = L.size := by rw [hex.choose_spec]
  · simp at hP

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (g : α → ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ g a) : (l.flatMap f).length ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem touchList_length_le (R : List (Rule B)) (L : Formula B) :
    (touchList R L).length ≤ ruleWeight R := by
  refine length_flatMap_le _ _ _ fun r _ => ?_
  refine length_flatMap_le _ _ _ fun P _ => ?_
  split_ifs
  · simpa using Formula.nvSub_length_le P
  · simp

private theorem sum_map_le_of_nodup_subset {α : Type} (f : α → ℕ) {E l : List α}
    (hE : E.Nodup) (h : E ⊆ l) : (E.map f).sum ≤ (l.map f).sum := by
  obtain ⟨l', hp, hs⟩ := hE.subperm h
  calc (E.map f).sum = (l'.map f).sum := ((hp.map f).sum_eq).symm
    _ ≤ (l.map f).sum := (hs.map f).sum_le_sum fun _ _ => Nat.zero_le _

private theorem sum_size_flatMap_le (c : ℕ) (π : List (Formula B))
    (g : Formula B → List (Formula B)) (hlen : ∀ L, (g L).length ≤ c)
    (hsize : ∀ L, ∀ σ ∈ g L, σ.size ≤ L.size) :
    ((π.flatMap g).map Formula.size).sum ≤ c * proofSize π := by
  induction π with
  | nil => simp [proofSize]
  | cons L π ih =>
    have h1 : ((g L).map Formula.size).sum ≤ c * L.size := by
      calc ((g L).map Formula.size).sum ≤ ((g L).map fun _ => L.size).sum :=
            List.sum_le_sum fun σ hσ => hsize L σ hσ
        _ = (g L).length * L.size := by simp
        _ ≤ c * L.size := Nat.mul_le_mul_right _ (hlen L)
    simp only [List.flatMap_cons, List.map_append, List.sum_append, proofSize, List.map_cons,
      List.sum_cons, Nat.mul_add] at ih ⊢
    exact Nat.add_le_add h1 ih

/-- **The active-subformula bound** (Krajíček; Buss). Let `π` be a proof of `τ` in a Frege system
`F` and let `E` be a duplicate-free list of formulas whose abstraction to a variable `q` turns `τ`
into a non-tautology. Then, with `c_F = ruleWeight F.rules` the total symbol size of the rules,

* `E.length ≤ c_F * π.length`, and
* `∑_{σ ∈ E} |σ| ≤ c_F * proofSize π`.

Only the soundness of `F` is used. -/
theorem FregeSystem.essential_bound (F : FregeSystem B) {π : List (Formula B)} {τ : Formula B}
    (h : F.Proves π τ) (q : ℕ) (E : List (Formula B)) (hE : E.Nodup)
    (hess : ∀ σ ∈ E, ¬ (τ.repl σ q).Tautology) :
    E.length ≤ ruleWeight F.rules * π.length ∧
      (E.map Formula.size).sum ≤ ruleWeight F.rules * proofSize π := by
  have hsub : E ⊆ π.flatMap (touchList F.rules) := by
    intro σ hσ
    obtain ⟨L, hL, hT⟩ := F.exists_touches_of_not_tautology h σ q (hess σ hσ)
    exact List.mem_flatMap.2 ⟨L, hL, mem_touchList hT⟩
  constructor
  · calc E.length ≤ (π.flatMap (touchList F.rules)).length := (hE.subperm hsub).length_le
      _ ≤ (π.map fun _ => ruleWeight F.rules).sum :=
        length_flatMap_le _ _ _ fun L _ => touchList_length_le F.rules L
      _ = ruleWeight F.rules * π.length := by simp [Nat.mul_comm]
  · calc (E.map Formula.size).sum
        ≤ ((π.flatMap (touchList F.rules)).map Formula.size).sum :=
          sum_map_le_of_nodup_subset _ hE hsub
      _ ≤ ruleWeight F.rules * proofSize π :=
        sum_size_flatMap_le _ _ _ (touchList_length_le F.rules)
          fun L σ hσ => size_le_of_mem_touchList hσ

end TruthMines.FregeLowerBounds
