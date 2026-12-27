module

public import TruthMines.Core.Complexity.SubexponentialSAT.SparsificationSearch
public import TruthMines.Core.Complexity.SubexponentialSAT.NativeCNF

/-! A complete finite count/evaluation plan for each sparse leaf of the
native CNF, including the small-instance fallback. The cost in this
module counts explicitly indexed terms; it is not yet a bit-machine
running time. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Classical
open Finset CookLevin Sparsification

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The variable set of a sparse branch; variables not occurring there
can be assigned freely. -/
def familyVars (G : ClauseFamily (V × Bool)) : Finset V :=
  G.biUnion (fun c => c.image Prod.fst)

omit [Fintype V] in
lemma familyVars_mem {G : ClauseFamily (V × Bool)} {c : Finset (V × Bool)}
    (hc : c ∈ G) {l : V × Bool} (hl : l ∈ c) : l.1 ∈ familyVars G :=
  mem_biUnion.mpr ⟨c, hc, mem_image_of_mem _ hl⟩

omit [Fintype V] in
lemma familyVars_card_le_incidence (G : ClauseFamily (V × Bool)) :
    (familyVars G).card ≤ Fintype.card (LiteralIndex G) := by
  classical
  unfold familyVars
  calc
    _ ≤ ∑ c ∈ G, (c.image Prod.fst).card := card_biUnion_le
    _ ≤ ∑ c ∈ G, c.card := sum_le_sum fun c _ => card_image_le
    _ = _ := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_coe]
      exact (sum_attach G Finset.card).symm

def extendFamily (G : ClauseFamily (V × Bool)) (x : ↥(familyVars G) → Bool) (v : V) : Bool :=
  if hv : v ∈ familyVars G then x ⟨v, hv⟩ else false

/-- Direct enumeration over only the variables which actually occur.
Used for bounded-size incidence fallback. -/
noncomputable def directDecision (G : ClauseFamily (V × Bool)) : Bool :=
  decide (∃ x : ↥(familyVars G) → Bool, Covers G (trueLiterals (extendFamily G x)))

theorem directDecision_correct (G : ClauseFamily (V × Bool)) :
    directDecision G = true ↔ ∃ x : V → Bool, Covers G (trueLiterals x) := by
  classical
  simp only [directDecision, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun v => x v.1, fun c hc => ?_⟩
    obtain ⟨l, hl, hxl⟩ := hx c hc
    refine ⟨l, hl, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have he := (mem_filter.mp hxl).2
    simpa [extendFamily, familyVars_mem hc hl] using he

/-- Every separated plan contains the actual incidence layout and
sufficiently long interpolation data. -/
inductive CountPlan (G : ClauseFamily (V × Bool)) (s u : ℕ) : Type
  | direct
  | grouped (B J : ℕ)
      (L : IncidenceLayout (familyIncidences G).variableOf (familyIncidences G).clauseOf
        (u ^ 4) B (Fin (2 ^ s)))
      (hJ : 0 < J)
      (hdeg : Fintype.card (LiteralIndex G) * (2 * u ^ 3) < u ^ 4 * J)

noncomputable def CountPlan.decideSAT {G : ClauseFamily (V × Bool)} {s u : ℕ} :
    CountPlan G s u → Bool
  | .direct => directDecision G
  | .grouped _ J L _ _ =>
    decide (separatedCount (familyIncidences G) L (u ^ 3) J ≠ 0)

noncomputable def CountPlan.enumerationCost {G : ClauseFamily (V × Bool)} {s u : ℕ} :
    CountPlan G s u → ℕ
  | .direct => 2 ^ (familyVars G).card
  | .grouped _ J L _ _ =>
      ∑ t : Fin (u ^ 4), ∑ j ∈ range J, separatedEnumerationCount L (u ^ 3) t j

theorem CountPlan.correct {G : ClauseFamily (V × Bool)} {s u : ℕ} (P : CountPlan G s u) :
    P.decideSAT = true ↔ ∃ x : V → Bool, Covers G (trueLiterals x) := by
  cases P with
  | direct => exact directDecision_correct G
  | grouped B J L hJ hdeg =>
      simp only [CountPlan.decideSAT, decide_eq_true_eq]
      rw [separatedCount_eq _ L _ J hJ hdeg]
      norm_cast
      unfold countAssignments
      simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff, familyIncidences_satisfied]


/-- An arbitrary small uniform term-count rate for every
bounded-occurrence family, with explicit constant-sized fallback for
small variable or incidence sets. -/
theorem exists_sparse_plan (k C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ s u A : ℕ, 2 ≤ u ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], ∀ G : ClauseFamily (V × Bool),
        (∀ c ∈ G, c.card ≤ k) →
        (∀ l : V × Bool, (G.filter fun c => l ∈ c).card ≤ C) →
        ∃ P : CountPlan G s u, (P.enumerationCost : ℝ) ≤
          (A : ℝ) * (Fintype.card V + 1) * Real.exp (ε * Fintype.card V) := by
  obtain ⟨s, u, C₁, C₂, hu, h⟩ :=
    exact_counting_small_enumerations (2 * C) k (2 * C) ε hε
  let A := 2 ^ (max C₁ C₂) + u ^ 4 * (2 * C * (2 * u ^ 3) + 1) * 2 ^ s
  refine ⟨s, u, A, hu, ?_⟩
  intro V _ _ G hw hC
  let n := Fintype.card V
  let m := Fintype.card (LiteralIndex G)
  have hm : m ≤ 2 * C * n := familyIncidences_card G C hC
  have hA0 : (2 : ℝ) ^ (max C₁ C₂) ≤ A := by
    exact_mod_cast (show 2 ^ (max C₁ C₂) ≤ A by unfold A; exact Nat.le_add_right _ _)
  by_cases hsmall : m < C₁ ∨ n < C₂
  · refine ⟨.direct, ?_⟩
    have hvars : (familyVars G).card ≤ max C₁ C₂ := by
      rcases hsmall with hsmall | hsmall
      · exact (familyVars_card_le_incidence G).trans (hsmall.le.trans (le_max_left _ _))
      · exact (card_le_univ _).trans (hsmall.le.trans (le_max_right _ _))
    change ((2 ^ (familyVars G).card : ℕ) : ℝ) ≤ _
    push_cast
    calc
      _ ≤ (2 : ℝ) ^ (max C₁ C₂) := pow_le_pow_right₀ (by norm_num) hvars
      _ ≤ (A : ℝ) := hA0
      _ ≤ _ := by
        have hn : (1 : ℝ) ≤ Fintype.card V + 1 := by linarith [show 0 ≤ (Fintype.card V : ℝ) by positivity]
        have he : 1 ≤ Real.exp (ε * Fintype.card V) := Real.one_le_exp (by positivity)
        calc
          _ ≤ (A : ℝ) * (Fintype.card V + 1) := by
            simpa using mul_le_mul_of_nonneg_left hn (show 0 ≤ (A : ℝ) by positivity)
          _ ≤ _ := by
            simpa using mul_le_mul_of_nonneg_left he
              (show 0 ≤ (A : ℝ) * (Fintype.card V + 1) by positivity)
  · have hh : C₁ ≤ m ∧ C₂ ≤ n := by omega
    obtain ⟨B, J, L, hJle, hJ, hdeg, hcorrect, hcost⟩ :=
      h V (ClauseIndex G) (LiteralIndex G) (familyIncidences G)
        (familyIncidences_variable_card G C hC)
        (fun e => (familyIncidences_factor_card G e).trans_le (hw e.1 e.2))
        hm hh.1 hh.2
    refine ⟨.grouped B J L hJ hdeg, ?_⟩
    simp only [CountPlan.enumerationCost, Nat.cast_sum]
    have hJ' : (J : ℝ) ≤ (2 * C * (2 * (u : ℝ)^3) + 1) * (n + 1) := by
      have hj : J ≤ (2 * C * n) * (2 * u ^ 3) + 1 :=
        hJle.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _)
      have hj' : (J : ℝ) ≤ (2 * (C : ℝ) * n) * (2 * (u : ℝ)^3) + 1 := by exact_mod_cast hj
      calc
        _ ≤ _ := hj'
        _ ≤ _ := by
          have hh : 0 ≤ 2 * (C : ℝ) * (2 * (u : ℝ)^3) := by positivity
          nlinarith
    have hA1 : (u : ℝ)^4 * (2 * C * (2 * (u : ℝ)^3) + 1) * (2 : ℝ)^s ≤ A := by
      exact_mod_cast (show u ^ 4 * (2 * C * (2 * u ^ 3) + 1) * 2 ^ s ≤ A by unfold A; exact Nat.le_add_left _ _)
    calc
      _ ≤ ∑ _ : Fin (u ^ 4), ∑ _ ∈ range J,
          (2 : ℝ)^s * Real.exp (ε * n) := by
        apply sum_le_sum
        intro t ht
        apply sum_le_sum
        intro j hj
        exact hcost t j (mem_range.mp hj)
      _ = (u : ℝ)^4 * J * (2 : ℝ)^s * Real.exp (ε * n) := by simp [mul_assoc]
      _ ≤ _ := by
        change _ ≤ (A : ℝ) * (n + 1) * Real.exp (ε * n)
        calc
          _ ≤ (u : ℝ)^4 * ((2 * C * (2 * (u : ℝ)^3) + 1) * (n + 1)) *
              (2 : ℝ)^s * Real.exp (ε * n) := by gcongr
          _ = ((u : ℝ)^4 * (2 * C * (2 * (u : ℝ)^3) + 1) * (2 : ℝ)^s) *
              (n + 1) * Real.exp (ε * n) := by ring
          _ ≤ _ := by gcongr

end TruthMines.Core.Complexity.SubexponentialSAT

