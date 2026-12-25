module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Complexity.ProofComplexity.Resolution

/-!
# Ben-Sasson–Wigderson Size–Width Trade-off Theorems

Formalization of the Ben-Sasson–Wigderson (2001) size–width trade-offs for both tree-like and
general DAG-like propositional Resolution:

1. **Tree-like Resolution (`bsw_tree_width_bound`, `bsw_tree_leafCount_lower_bound`,
   `bsw_tree_size_lower_bound`):**
   Every tree-like Resolution refutation `d` of `F` satisfies
   `2 ^ (minResWidth F - cnfWidth F) ≤ d.leafCount ≤ d.size`.
2. **General DAG-like Resolution (`bsw_width_reduction`, `bsw_dag_size_lower_bound`,
   `bsw_dag_size_lower_bound_of_gap`):**
   For any unsatisfiable `F : ResCNF` on at most `n ≥ 1` variables and any DAG-like Resolution
   refutation `π` of `F`,
   - `(π.size : ℝ) ≥ Real.exp (((minResWidth F - cnfWidth F - 1 : ℕ) : ℝ) ^ 2 / (8 * n))`, and
   - if `cnfWidth F + 2 ≤ minResWidth F`, then
     `(π.size : ℝ) ≥ Real.exp (((minResWidth F - cnfWidth F : ℕ) : ℝ) ^ 2 / (10 * n))`.

## References

- E. Ben-Sasson and A. Wigderson, *Short proofs are narrow — resolution made simple*,
  Journal of the ACM 48(2) (2001), 149–169.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.ProofComplexity

open TruthMines.Core.Complexity.CookLevin

/-! ### Tree-like Resolution Size–Width Trade-off -/

private lemma tree_strip_empty {F : ResCNF} :
    (d : TreeResDerivation F ∅) →
      (∅ : ResClause) ∈ F ∨
      ∃ (v : ℕ) (d₁ : TreeResDerivation F {⟨v, true⟩}) (d₂ : TreeResDerivation F {⟨v, false⟩}),
        d₁.leafCount + d₂.leafCount = d.leafCount := by
  intro d
  generalize hC : (∅ : ResClause) = C at d
  induction d with
  | ax h =>
      subst hC
      exact Or.inl h
  | weaken hsub d ih =>
      subst hC
      have hC₁ : _ = (∅ : ResClause) := Finset.subset_empty.mp hsub
      subst hC₁
      exact ih rfl
  | @resolve C₁ C₂ v h₁ h₂ d₁ d₂ _ _ =>
      have hunion : C₁.erase ⟨v, true⟩ ∪ C₂.erase ⟨v, false⟩ = ∅ := hC.symm
      have he₁ : C₁.erase ⟨v, true⟩ = ∅ := (Finset.union_eq_empty.mp hunion).1
      have he₂ : C₂.erase ⟨v, false⟩ = ∅ := (Finset.union_eq_empty.mp hunion).2
      have hC₁ : C₁ = {⟨v, true⟩} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hne
          have : x ∈ C₁.erase ⟨v, true⟩ := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [he₁] at this
          exact Finset.notMem_empty x this
        · rintro rfl; exact h₁
      have hC₂ : C₂ = {⟨v, false⟩} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hne
          have : x ∈ C₂.erase ⟨v, false⟩ := Finset.mem_erase.mpr ⟨hne, hx⟩
          rw [he₂] at this
          exact Finset.notMem_empty x this
        · rintro rfl; exact h₂
      refine Or.inr ⟨v, hC₁ ▸ d₁, hC₂ ▸ d₂, ?_⟩
      rw [TreeResDerivation.leafCount_cast, TreeResDerivation.leafCount_cast]
      rfl

/-- Ben-Sasson–Wigderson (2001, Theorem 3.2) width upper bound for tree-like Resolution:
if `F` has a tree-like Resolution refutation with fewer than `2 ^ (b + 1)` leaves, then
`minResWidth F ≤ cnfWidth F + b`. -/
theorem bsw_tree_width_bound (b : ℕ) {F : ResCNF} (d : TreeResDerivation F ∅)
    (hleaf : d.leafCount < 2 ^ (b + 1)) :
    minResWidth F ≤ cnfWidth F + b := by
  have hmain : ∀ (b s : ℕ) (F : ResCNF) (d : TreeResDerivation F ∅),
      d.leafCount ≤ s → d.leafCount < 2 ^ (b + 1) → minResWidth F ≤ cnfWidth F + b := by
    intro b
    induction b with
    | zero =>
        intro s F d _ hlt
        rcases tree_strip_empty d with hax | ⟨v, d₁, d₂, hsum⟩
        · let π : ResRefutation F :=
            { (ResDerivation.empty F).snoc ∅ (Or.inl hax) with
              hasEmpty := ⟨Fin.last 0,
                Fin.snoc_last (α := fun _ => ResClause) ∅ (ResDerivation.empty F).clause⟩ }
          have hw : π.width = 0 := by
            rw [show π.width = max (ResDerivation.empty F).width (clauseWidth ∅) from
              ResDerivation.snoc_width (ResDerivation.empty F) ∅ (Or.inl hax)]
            simp [ResDerivation.empty, ResDerivation.width, clauseWidth]
          exact le_trans (minResWidth_le π) (by omega)
        · have h1 := d₁.leafCount_pos
          have h2 := d₂.leafCount_pos
          omega
    | succ b ihb =>
        intro s
        induction s using Nat.strong_induction_on with
        | h s ihs =>
            intro F d hle hlt
            rcases tree_strip_empty d with hax | ⟨v, d₁, d₂, hsum⟩
            · let π : ResRefutation F :=
                { (ResDerivation.empty F).snoc ∅ (Or.inl hax) with
                  hasEmpty := ⟨Fin.last 0,
                    Fin.snoc_last (α := fun _ => ResClause) ∅ (ResDerivation.empty F).clause⟩ }
              have hw : π.width = 0 := by
                rw [show π.width = max (ResDerivation.empty F).width (clauseWidth ∅) from
                  ResDerivation.snoc_width (ResDerivation.empty F) ∅ (Or.inl hax)]
                simp [ResDerivation.empty, ResDerivation.width, clauseWidth]
              exact le_trans (minResWidth_le π) (by omega)
            · have hpos₁ : 1 ≤ d₁.leafCount := d₁.leafCount_pos
              have hpos₂ : 1 ≤ d₂.leafCount := d₂.leafCount_pos
              have hpow : 2 ^ (b + 1 + 1) = 2 ^ (b + 1) + 2 ^ (b + 1) := by ring
              have hcases : d₁.leafCount < 2 ^ (b + 1) ∨ d₂.leafCount < 2 ^ (b + 1) := by omega
              rcases hcases with h1lt | h2lt
              · have hnot1 : (⟨v, false⟩ : Lit) ∉ ({⟨v, true⟩} : ResClause) := by simp
                have her1 : ({⟨v, true⟩} : ResClause).erase (negLit ⟨v, false⟩) = ∅ := by
                  simp [negLit]
                let ⟨d₁r, hle₁⟩ := d₁.restrict ⟨v, false⟩ hnot1
                let d₁' : TreeResDerivation (restrictCNF ⟨v, false⟩ F) ∅ := her1 ▸ d₁r
                have hlc₁' : d₁'.leafCount ≤ d₁.leafCount := by
                  rw [show d₁'.leafCount = d₁r.leafCount from TreeResDerivation.leafCount_cast ..]
                  exact hle₁
                have hw₁ : minResWidth (restrictCNF ⟨v, false⟩ F) ≤
                    cnfWidth (restrictCNF ⟨v, false⟩ F) + b :=
                  ihb d₁'.leafCount (restrictCNF ⟨v, false⟩ F) d₁' le_rfl (lt_of_le_of_lt hlc₁' h1lt)
                have hnot2 : (⟨v, true⟩ : Lit) ∉ ({⟨v, false⟩} : ResClause) := by simp
                have her2 : ({⟨v, false⟩} : ResClause).erase (negLit ⟨v, true⟩) = ∅ := by
                  simp [negLit]
                let ⟨d₂r, hle₂⟩ := d₂.restrict ⟨v, true⟩ hnot2
                let d₂' : TreeResDerivation (restrictCNF ⟨v, true⟩ F) ∅ := her2 ▸ d₂r
                have hlc₂' : d₂'.leafCount ≤ d₂.leafCount := by
                  rw [show d₂'.leafCount = d₂r.leafCount from TreeResDerivation.leafCount_cast ..]
                  exact hle₂
                have hs₂ : d₂'.leafCount < s := by omega
                have hw₂ : minResWidth (restrictCNF ⟨v, true⟩ F) ≤
                    cnfWidth (restrictCNF ⟨v, true⟩ F) + (b + 1) :=
                  ihs d₂'.leafCount hs₂ (restrictCNF ⟨v, true⟩ F) d₂' le_rfl (by omega)
                rcases exists_refutation_of_minResWidth d₁'.unsatisfiable with ⟨π₁, hπ₁⟩
                rcases exists_refutation_of_minResWidth d₂'.unsatisfiable with ⟨π₂, hπ₂⟩
                have hneg_eq : negLit ⟨v, false⟩ = ⟨v, true⟩ := rfl
                rcases combine_restricted_refutations ⟨v, false⟩ π₁ (hneg_eq.symm ▸ π₂) with
                  ⟨π, hπw⟩
                have hπ₂w : (hneg_eq.symm ▸ π₂ : ResRefutation (restrictCNF (negLit ⟨v, false⟩) F)).width =
                    π₂.width := by
                  cases hneg_eq; rfl
                rw [hπ₂w, hπ₁, hπ₂] at hπw
                have hfw₁ := restrictCNF_width_le ⟨v, false⟩ F
                have hfw₂ := restrictCNF_width_le ⟨v, true⟩ F
                exact le_trans (minResWidth_le π) (by omega)
              · have hnot2 : (⟨v, true⟩ : Lit) ∉ ({⟨v, false⟩} : ResClause) := by simp
                have her2 : ({⟨v, false⟩} : ResClause).erase (negLit ⟨v, true⟩) = ∅ := by
                  simp [negLit]
                let ⟨d₂r, hle₂⟩ := d₂.restrict ⟨v, true⟩ hnot2
                let d₂' : TreeResDerivation (restrictCNF ⟨v, true⟩ F) ∅ := her2 ▸ d₂r
                have hlc₂' : d₂'.leafCount ≤ d₂.leafCount := by
                  rw [show d₂'.leafCount = d₂r.leafCount from TreeResDerivation.leafCount_cast ..]
                  exact hle₂
                have hw₂ : minResWidth (restrictCNF ⟨v, true⟩ F) ≤
                    cnfWidth (restrictCNF ⟨v, true⟩ F) + b :=
                  ihb d₂'.leafCount (restrictCNF ⟨v, true⟩ F) d₂' le_rfl (lt_of_le_of_lt hlc₂' h2lt)
                have hnot1 : (⟨v, false⟩ : Lit) ∉ ({⟨v, true⟩} : ResClause) := by simp
                have her1 : ({⟨v, true⟩} : ResClause).erase (negLit ⟨v, false⟩) = ∅ := by
                  simp [negLit]
                let ⟨d₁r, hle₁⟩ := d₁.restrict ⟨v, false⟩ hnot1
                let d₁' : TreeResDerivation (restrictCNF ⟨v, false⟩ F) ∅ := her1 ▸ d₁r
                have hlc₁' : d₁'.leafCount ≤ d₁.leafCount := by
                  rw [show d₁'.leafCount = d₁r.leafCount from TreeResDerivation.leafCount_cast ..]
                  exact hle₁
                have hs₁ : d₁'.leafCount < s := by omega
                have hw₁ : minResWidth (restrictCNF ⟨v, false⟩ F) ≤
                    cnfWidth (restrictCNF ⟨v, false⟩ F) + (b + 1) :=
                  ihs d₁'.leafCount hs₁ (restrictCNF ⟨v, false⟩ F) d₁' le_rfl (by omega)
                rcases exists_refutation_of_minResWidth d₂'.unsatisfiable with ⟨π₂, hπ₂⟩
                rcases exists_refutation_of_minResWidth d₁'.unsatisfiable with ⟨π₁, hπ₁⟩
                have hneg_eq : negLit ⟨v, true⟩ = ⟨v, false⟩ := rfl
                rcases combine_restricted_refutations ⟨v, true⟩ π₂ (hneg_eq.symm ▸ π₁) with
                  ⟨π, hπw⟩
                have hπ₁w : (hneg_eq.symm ▸ π₁ : ResRefutation (restrictCNF (negLit ⟨v, true⟩) F)).width =
                    π₁.width := by
                  cases hneg_eq; rfl
                rw [hπ₁w, hπ₁, hπ₂] at hπw
                have hfw₁ := restrictCNF_width_le ⟨v, false⟩ F
                have hfw₂ := restrictCNF_width_le ⟨v, true⟩ F
                exact le_trans (minResWidth_le π) (by omega)
  exact hmain b d.leafCount F d le_rfl hleaf

/-- Exact Ben-Sasson–Wigderson (2001) tree-like Resolution leaf-count lower bound:
`2 ^ (w(F ⊢ ⊥) - w(F)) ≤ d.leafCount`. -/
theorem bsw_tree_leafCount_lower_bound {F : ResCNF} (d : TreeResDerivation F ∅) :
    2 ^ (minResWidth F - cnfWidth F) ≤ d.leafCount := by
  by_cases h0 : minResWidth F - cnfWidth F = 0
  · rw [h0, pow_zero]
    exact d.leafCount_pos
  · by_contra hlt
    push Not at hlt
    have hk : minResWidth F - cnfWidth F = (minResWidth F - cnfWidth F - 1) + 1 := by omega
    have hlt' : d.leafCount < 2 ^ ((minResWidth F - cnfWidth F - 1) + 1) := by rwa [← hk]
    have hw := bsw_tree_width_bound (minResWidth F - cnfWidth F - 1) d hlt'
    omega

/-- Exact Ben-Sasson–Wigderson (2001) tree-like Resolution size lower bound:
`2 ^ (w(F ⊢ ⊥) - w(F)) ≤ d.size`. -/
theorem bsw_tree_size_lower_bound {F : ResCNF} (d : TreeResDerivation F ∅) :
    2 ^ (minResWidth F - cnfWidth F) ≤ d.size :=
  le_trans (bsw_tree_leafCount_lower_bound d) d.leafCount_le_size

/-! ### General DAG-like Resolution Size–Width Trade-off -/

/-- Eliminate variables outside `cnfVars F` from a DAG-like Resolution refutation without
increasing size or width. -/
theorem ResRefutation.pruneToVars {F : ResCNF} (π : ResRefutation F) :
    ∃ π' : ResRefutation F, π'.size ≤ π.size ∧ π'.width ≤ π.width ∧ π'.vars ⊆ cnfVars F := by
  have hmain : ∀ (k : ℕ) (π : ResRefutation F),
      (π.vars \ cnfVars F).card ≤ k →
      ∃ π' : ResRefutation F, π'.size ≤ π.size ∧ π'.width ≤ π.width ∧ π'.vars ⊆ cnfVars F := by
    intro k
    induction k with
    | zero =>
        intro π hk
        have hemp : π.vars \ cnfVars F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
        exact ⟨π, le_rfl, le_rfl, Finset.sdiff_eq_empty_iff_subset.mp hemp⟩
    | succ k ih =>
        intro π hk
        by_cases hsub : π.vars ⊆ cnfVars F
        · exact ⟨π, le_rfl, le_rfl, hsub⟩
        · have hne : (π.vars \ cnfVars F).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr (fun h => hsub (Finset.sdiff_eq_empty_iff_subset.mp h))
          rcases hne with ⟨v, hv⟩
          have hvF : v ∉ cnfVars F := (Finset.mem_sdiff.mp hv).2
          have hFeq : restrictCNF ⟨v, false⟩ F = F := restrictCNF_of_notMem_vars hvF
          let π₁ : ResRefutation F := (π.restrict ⟨v, false⟩).castCNF hFeq
          have hsz : π₁.size ≤ π.size := by
            rw [ResRefutation.castCNF_size]
            exact π.toResDerivation.restrict_size_le ⟨v, false⟩
          have hw : π₁.width ≤ π.width := by
            rw [ResRefutation.castCNF_width]
            exact π.toResDerivation.restrict_width_le ⟨v, false⟩
          have hvars : π₁.vars ⊆ π.vars.erase v := by
            rw [ResRefutation.castCNF_vars]
            exact π.toResDerivation.restrict_vars_subset ⟨v, false⟩
          have hdiff : π₁.vars \ cnfVars F ⊆ (π.vars \ cnfVars F).erase v := by
            intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
            rcases Finset.mem_erase.mp (hvars hx1) with ⟨hne, hxπ⟩
            exact Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨hxπ, hx2⟩⟩
          have hcard : (π₁.vars \ cnfVars F).card ≤ k := by
            have h1 := Finset.card_le_card hdiff
            rw [Finset.card_erase_of_mem hv] at h1
            omega
          rcases ih π₁ hcard with ⟨π', hsz', hw', hsub'⟩
          exact ⟨π', le_trans hsz' hsz, le_trans hw' hw, hsub'⟩
  exact hmain (π.vars \ cnfVars F).card π le_rfl

/-- Number of lines in `π` with clause width strictly greater than `d` (i.e. `≥ d + 1`). -/
def wideCount {F : ResCNF} (π : ResRefutation F) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin π.size => d + 1 ≤ clauseWidth (π.clause i))).card

lemma wideCount_le_size {F : ResCNF} (π : ResRefutation F) (d : ℕ) :
    wideCount π d ≤ π.size := by
  simpa [wideCount] using
    (Finset.card_le_univ (Finset.univ.filter (fun i : Fin π.size => d + 1 ≤ clauseWidth (π.clause i))))

/-- Double counting on wide clauses: if `π` has at least one clause of width `≥ d + 1` and all
variables of `π` lie in `V`, then some literal over `V` appears in at least
`((d + 1) / (2 * |V|)) * wideCount π d` wide clauses. -/
private lemma exists_frequent_literal {F : ResCNF} (π : ResRefutation F)
    {V : Finset ℕ} (hV : π.vars ⊆ V) (d : ℕ) (hpos : 0 < wideCount π d) :
    ∃ ℓ : Lit, ℓ.var ∈ V ∧
      (d + 1) * wideCount π d ≤
        2 * V.card * (Finset.univ.filter (fun i : Fin π.size =>
          d + 1 ≤ clauseWidth (π.clause i) ∧ ℓ ∈ π.clause i)).card := by
  let W : Finset (Fin π.size) :=
    Finset.univ.filter (fun i : Fin π.size => d + 1 ≤ clauseWidth (π.clause i))
  have hWne : W.Nonempty := Finset.card_pos.mp hpos
  let Lits : Finset Lit :=
    V.image (fun v => ⟨v, true⟩) ∪ V.image (fun v => ⟨v, false⟩)
  have hLits_card : Lits.card ≤ 2 * V.card := by
    dsimp only [Lits]
    have h1 := Finset.card_union_le (V.image (fun v => (⟨v, true⟩ : Lit)))
      (V.image (fun v => (⟨v, false⟩ : Lit)))
    have h2 : (V.image (fun v => (⟨v, true⟩ : Lit))).card ≤ V.card := Finset.card_image_le
    have h3 : (V.image (fun v => (⟨v, false⟩ : Lit))).card ≤ V.card := Finset.card_image_le
    omega
  have hmem_Lits : ∀ (i : Fin π.size) (l : Lit), l ∈ π.clause i → l ∈ Lits := by
    intro i l hl
    have hv : l.var ∈ V := hV (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩)
    cases l with | mk lv lp =>
    cases lp with
    | true => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨lv, hv, rfl⟩)
    | false => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨lv, hv, rfl⟩)
  have hLits_ne : Lits.Nonempty := by
    rcases hWne with ⟨i₀, hi₀⟩
    have hw0 : 1 ≤ (π.clause i₀).card := by
      have := (Finset.mem_filter.mp hi₀).2
      unfold clauseWidth at this
      omega
    rcases Finset.card_pos.mp hw0 with ⟨l₀, hl₀⟩
    exact ⟨l₀, hmem_Lits i₀ l₀ hl₀⟩
  have hsum_eq :
      ∑ i ∈ W, clauseWidth (π.clause i) =
        ∑ ℓ ∈ Lits, (W.filter (fun i => ℓ ∈ π.clause i)).card := by
    calc
      ∑ i ∈ W, clauseWidth (π.clause i)
          = ∑ i ∈ W, ∑ ℓ ∈ Lits, if ℓ ∈ π.clause i then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              unfold clauseWidth
              congr 1
              ext l
              simp only [Finset.mem_filter]
              exact ⟨fun hl => ⟨hmem_Lits i l hl, hl⟩, fun h => h.2⟩
      _ = ∑ ℓ ∈ Lits, ∑ i ∈ W, if ℓ ∈ π.clause i then 1 else 0 := Finset.sum_comm
      _ = ∑ ℓ ∈ Lits, (W.filter (fun i => ℓ ∈ π.clause i)).card := by
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
  have hsum_ge : (d + 1) * W.card ≤ ∑ i ∈ W, clauseWidth (π.clause i) := by
    calc
      (d + 1) * W.card = ∑ _i ∈ W, (d + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ W, clauseWidth (π.clause i) :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
  rcases Finset.exists_max_image Lits (fun ℓ => (W.filter (fun i => ℓ ∈ π.clause i)).card)
      hLits_ne with ⟨ℓ, hℓ_mem, hℓ_max⟩
  have hℓ_var : ℓ.var ∈ V := by
    rcases Finset.mem_union.mp hℓ_mem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩; exact hv
    · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩; exact hv
  have hsum_le : ∑ ℓ' ∈ Lits, (W.filter (fun i => ℓ' ∈ π.clause i)).card ≤
      Lits.card * (W.filter (fun i => ℓ ∈ π.clause i)).card := by
    calc
      ∑ ℓ' ∈ Lits, (W.filter (fun i => ℓ' ∈ π.clause i)).card
          ≤ ∑ _ℓ' ∈ Lits, (W.filter (fun i => ℓ ∈ π.clause i)).card :=
              Finset.sum_le_sum fun ℓ' hℓ' => hℓ_max ℓ' hℓ'
      _ = Lits.card * (W.filter (fun i => ℓ ∈ π.clause i)).card := by
              rw [Finset.sum_const, smul_eq_mul]
  have hfilter_eq :
      W.filter (fun i => ℓ ∈ π.clause i) =
        Finset.univ.filter (fun i : Fin π.size =>
          d + 1 ≤ clauseWidth (π.clause i) ∧ ℓ ∈ π.clause i) := by
    ext i
    simp [W]
  refine ⟨ℓ, hℓ_var, ?_⟩
  rw [← hfilter_eq]
  change (d + 1) * W.card ≤ 2 * V.card * (W.filter (fun i => ℓ ∈ π.clause i)).card
  exact le_trans hsum_ge (le_trans (le_of_eq hsum_eq)
    (le_trans hsum_le (Nat.mul_le_mul_right _ hLits_card)))

/-- Ben-Sasson–Wigderson (2001, Lemma 3.4 / Theorem 3.5) iterative restriction width-reduction
lemma: if `π` is a DAG-like Resolution refutation of `F` (with `(cnfVars F).card ≤ n`, `n ≥ 1`),
`d + 1 ≤ 2 * n`, and `(wideCount π d : ℝ) * (1 - ((d + 1 : ℕ) : ℝ) / (2 * n)) ^ b < 1`,
then `minResWidth F ≤ cnfWidth F + d + b`. -/
theorem bsw_width_reduction {n d b : ℕ} (hn : 1 ≤ n) (hd : d + 1 ≤ 2 * n)
    {F : ResCNF} (hvars : (cnfVars F).card ≤ n) (π : ResRefutation F)
    (hsmall : (wideCount π d : ℝ) * (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ b < 1) :
    minResWidth F ≤ cnfWidth F + d + b := by
  have hmain : ∀ (b k : ℕ) (V : Finset ℕ) (F : ResCNF) (π : ResRefutation F),
      V.card ≤ k → V.card ≤ n → cnfVars F ⊆ V → π.vars ⊆ V →
      (wideCount π d : ℝ) * (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ b < 1 →
      minResWidth F ≤ cnfWidth F + d + b := by
    intro b
    induction b with
    | zero =>
        intro k V F π _ _ _ _ hlt
        simp only [pow_zero, mul_one] at hlt
        have hw0 : wideCount π d = 0 := by
          have : (wideCount π d : ℝ) < (1 : ℕ) := by simpa using hlt
          exact Nat.lt_one_iff.mp (Nat.cast_lt.mp this)
        have hπw : π.width ≤ d := by
          refine Finset.sup_le fun i _ => ?_
          by_contra hgt
          push Not at hgt
          have hi : i ∈ Finset.univ.filter (fun j : Fin π.size => d + 1 ≤ clauseWidth (π.clause j)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
          have hpos : 0 < wideCount π d := Finset.card_pos.mpr ⟨i, hi⟩
          omega
        exact le_trans (minResWidth_le π) (by omega)
    | succ b ihb =>
        intro k
        induction k with
        | zero =>
            intro V F π hk _ _ hπV _
            have hVemp : V = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
            have hπw : π.width = 0 := by
              refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => ?_)
              by_contra hpos
              push Not at hpos
              rcases Finset.card_pos.mp hpos with ⟨l, hl⟩
              have hv : l.var ∈ V := hπV (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩)
              rw [hVemp] at hv
              exact Finset.notMem_empty _ hv
            exact le_trans (minResWidth_le π) (by omega)
        | succ k ihk =>
            intro V F π hk hVn hFV hπV hlt
            by_cases hw0 : wideCount π d = 0
            · have hπw : π.width ≤ d := by
                refine Finset.sup_le fun i _ => ?_
                by_contra hgt
                push Not at hgt
                have hi : i ∈ Finset.univ.filter (fun j : Fin π.size => d + 1 ≤ clauseWidth (π.clause j)) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
                have hpos : 0 < wideCount π d := Finset.card_pos.mpr ⟨i, hi⟩
                omega
              exact le_trans (minResWidth_le π) (by omega)
            · have hpos : 0 < wideCount π d := Nat.pos_of_ne_zero hw0
              rcases exists_frequent_literal π hπV d hpos with ⟨ℓ, hℓV, hfreq⟩
              let V' := V.erase ℓ.var
              have hV'k : V'.card ≤ k := by
                rw [Finset.card_erase_of_mem hℓV]; omega
              have hV'n : V'.card ≤ n := le_trans (Finset.card_erase_le) hVn
              let π₁ := π.restrict ℓ
              have hF₁V : cnfVars (restrictCNF ℓ F) ⊆ V' :=
                le_trans (restrictCNF_vars_subset ℓ F) (Finset.erase_subset_erase _ hFV)
              have hπ₁V : π₁.vars ⊆ V' :=
                le_trans (π.toResDerivation.restrict_vars_subset ℓ) (Finset.erase_subset_erase _ hπV)
              have hwide₁_nat : wideCount π₁ d +
                  (Finset.univ.filter (fun i : Fin π.size =>
                    d + 1 ≤ clauseWidth (π.clause i) ∧ ℓ ∈ π.clause i)).card ≤ wideCount π d := by
                have h1 := π.restrict_wide_card_le ℓ (d + 1)
                have hsplit :
                    (Finset.univ.filter (fun i : Fin π.size =>
                        d + 1 ≤ clauseWidth (π.clause i) ∧ ℓ ∉ π.clause i)).card +
                      (Finset.univ.filter (fun i : Fin π.size =>
                        d + 1 ≤ clauseWidth (π.clause i) ∧ ℓ ∈ π.clause i)).card =
                    wideCount π d := by
                  unfold wideCount
                  rw [← Finset.card_union_of_disjoint]
                  · congr 1
                    ext i
                    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                    tauto
                  · rw [Finset.disjoint_filter]
                    intro i _ h1 h2
                    exact h1.2 h2.2
                change (Finset.univ.filter (fun idx : Fin (π.restrict ℓ).size =>
                    d + 1 ≤ clauseWidth ((π.restrict ℓ).clause idx))).card + _ ≤ wideCount π d
                omega
              have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
              have hfac_nonneg : 0 ≤ 1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
                have hdR : ((d + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hd
                rw [sub_nonneg, div_le_one hn_pos]
                exact hdR
              have hwide₁_real :
                  (wideCount π₁ d : ℝ) ≤
                    (wideCount π d : ℝ) * (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) := by
                have hfreq_n : (d + 1) * wideCount π d ≤
                    2 * n * (Finset.univ.filter (fun i : Fin π.size =>
                      d + 1 ≤ clauseWidth (π.clause i) ∧ ℓ ∈ π.clause i)).card :=
                  le_trans hfreq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hVn))
                have hfreqR : ((d + 1 : ℕ) : ℝ) * (wideCount π d : ℝ) ≤
                    (2 * (n : ℝ)) * ((Finset.univ.filter (fun i : Fin π.size =>
                      d + 1 ≤ clauseWidth (π.clause i) ∧ ℓ ∈ π.clause i)).card : ℝ) := by
                  exact_mod_cast hfreq_n
                have hhit : ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) * (wideCount π d : ℝ) ≤
                    ((Finset.univ.filter (fun i : Fin π.size =>
                      d + 1 ≤ clauseWidth (π.clause i) ∧ ℓ ∈ π.clause i)).card : ℝ) := by
                  rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
                  linarith
                have hsubR : (wideCount π₁ d : ℝ) +
                    ((Finset.univ.filter (fun i : Fin π.size =>
                      d + 1 ≤ clauseWidth (π.clause i) ∧ ℓ ∈ π.clause i)).card : ℝ) ≤
                    (wideCount π d : ℝ) := by exact_mod_cast hwide₁_nat
                nlinarith
              have hlt₁ : (wideCount π₁ d : ℝ) *
                  (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ b < 1 := by
                have hpow_nonneg : 0 ≤ (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ b :=
                  pow_nonneg hfac_nonneg b
                calc
                  (wideCount π₁ d : ℝ) * (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ b
                      ≤ ((wideCount π d : ℝ) * (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ)))) *
                          (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ b :=
                        mul_le_mul_of_nonneg_right hwide₁_real hpow_nonneg
                  _ = (wideCount π d : ℝ) * (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ (b + 1) := by
                        rw [pow_succ']; ring
                  _ < 1 := hlt
              have hw₁ : minResWidth (restrictCNF ℓ F) ≤ cnfWidth (restrictCNF ℓ F) + d + b :=
                ihb k V' (restrictCNF ℓ F) π₁ hV'k hV'n hF₁V hπ₁V hlt₁
              let π₂ := π.restrict (negLit ℓ)
              have hF₂V : cnfVars (restrictCNF (negLit ℓ) F) ⊆ V' :=
                le_trans (restrictCNF_vars_subset (negLit ℓ) F) (Finset.erase_subset_erase _ hFV)
              have hπ₂V : π₂.vars ⊆ V' :=
                le_trans (π.toResDerivation.restrict_vars_subset (negLit ℓ))
                  (Finset.erase_subset_erase _ hπV)
              have hwide₂_le : wideCount π₂ d ≤ wideCount π d := by
                have h1 := π.restrict_wide_card_le (negLit ℓ) (d + 1)
                have h2 : (Finset.univ.filter (fun i : Fin π.size =>
                    d + 1 ≤ clauseWidth (π.clause i) ∧ negLit ℓ ∉ π.clause i)).card ≤
                    wideCount π d := by
                  refine Finset.card_le_card fun i hi => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                  exact hi.1
                exact le_trans h1 h2
              have hlt₂ : (wideCount π₂ d : ℝ) *
                  (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ (b + 1) < 1 := by
                have hpow_nonneg : 0 ≤ (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ (b + 1) :=
                  pow_nonneg hfac_nonneg (b + 1)
                have hw₂R : (wideCount π₂ d : ℝ) ≤ (wideCount π d : ℝ) := by exact_mod_cast hwide₂_le
                exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw₂R hpow_nonneg) hlt
              have hw₂ : minResWidth (restrictCNF (negLit ℓ) F) ≤
                  cnfWidth (restrictCNF (negLit ℓ) F) + d + (b + 1) :=
                ihk V' (restrictCNF (negLit ℓ) F) π₂ hV'k hV'n hF₂V hπ₂V hlt₂
              rcases exists_refutation_of_minResWidth π₁.unsatisfiable with ⟨R₁, hR₁⟩
              rcases exists_refutation_of_minResWidth π₂.unsatisfiable with ⟨R₂, hR₂⟩
              rcases combine_restricted_refutations ℓ R₁ R₂ with ⟨R, hRw⟩
              rw [hR₁, hR₂] at hRw
              have hfw₁ := restrictCNF_width_le ℓ F
              have hfw₂ := restrictCNF_width_le (negLit ℓ) F
              exact le_trans (minResWidth_le R) (by omega)
  have hprune : ∃ π' : ResRefutation F, wideCount π' d ≤ wideCount π d ∧ π'.vars ⊆ cnfVars F := by
    have hloop : ∀ (k : ℕ) (π : ResRefutation F),
        (π.vars \ cnfVars F).card ≤ k →
        ∃ π' : ResRefutation F, wideCount π' d ≤ wideCount π d ∧ π'.vars ⊆ cnfVars F := by
      intro k
      induction k with
      | zero =>
          intro π hk
          have hemp : π.vars \ cnfVars F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
          exact ⟨π, le_rfl, Finset.sdiff_eq_empty_iff_subset.mp hemp⟩
      | succ k ih =>
          intro π hk
          by_cases hsub : π.vars ⊆ cnfVars F
          · exact ⟨π, le_rfl, hsub⟩
          · have hne : (π.vars \ cnfVars F).Nonempty :=
              Finset.nonempty_iff_ne_empty.mpr (fun h => hsub (Finset.sdiff_eq_empty_iff_subset.mp h))
            rcases hne with ⟨v, hv⟩
            have hvF : v ∉ cnfVars F := (Finset.mem_sdiff.mp hv).2
            have hFeq : restrictCNF ⟨v, false⟩ F = F := restrictCNF_of_notMem_vars hvF
            let π₁ : ResRefutation F := (π.restrict ⟨v, false⟩).castCNF hFeq
            have hw₁ : wideCount π₁ d ≤ wideCount π d := by
              have h1 := π.restrict_wide_card_le ⟨v, false⟩ (d + 1)
              have h2 : (Finset.univ.filter (fun i : Fin π.size =>
                  d + 1 ≤ clauseWidth (π.clause i) ∧ (⟨v, false⟩ : Lit) ∉ π.clause i)).card ≤
                  wideCount π d := by
                refine Finset.card_le_card fun i hi => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact hi.1
              have heq : wideCount π₁ d = wideCount (π.restrict ⟨v, false⟩) d := by
                have hcast : ∀ {F₁ F₂ : ResCNF} (h : F₁ = F₂) (π₀ : ResRefutation F₁),
                    wideCount (π₀.castCNF h) d = wideCount π₀ d := by
                  intro F₁ F₂ h π₀; subst h; rfl
                exact hcast hFeq (π.restrict ⟨v, false⟩)
              rw [heq]
              exact le_trans h1 h2
            have hvars₁ : π₁.vars ⊆ π.vars.erase v := by
              rw [ResRefutation.castCNF_vars]
              exact π.toResDerivation.restrict_vars_subset ⟨v, false⟩
            have hdiff : π₁.vars \ cnfVars F ⊆ (π.vars \ cnfVars F).erase v := by
              intro x hx
              rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
              rcases Finset.mem_erase.mp (hvars₁ hx1) with ⟨hne, hxπ⟩
              exact Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨hxπ, hx2⟩⟩
            have hcard : (π₁.vars \ cnfVars F).card ≤ k := by
              have h1 := Finset.card_le_card hdiff
              rw [Finset.card_erase_of_mem hv] at h1
              omega
            rcases ih π₁ hcard with ⟨π', hw', hsub'⟩
            exact ⟨π', le_trans hw' hw₁, hsub'⟩
    exact hloop (π.vars \ cnfVars F).card π le_rfl
  rcases hprune with ⟨π', hwide', hπ'V⟩
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hfac_nonneg : 0 ≤ 1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
    have hdR : ((d + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hd
    rw [sub_nonneg, div_le_one hn_pos]
    exact hdR
  have hsmall' : (wideCount π' d : ℝ) * (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ b < 1 := by
    have hwR : (wideCount π' d : ℝ) ≤ (wideCount π d : ℝ) := by exact_mod_cast hwide'
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hwR (pow_nonneg hfac_nonneg b)) hsmall
  exact hmain b (cnfVars F).card (cnfVars F) F π' le_rfl hvars Finset.Subset.rfl hπ'V hsmall'

/-- Exponential-form size lower bound from a single choice of parameters `(d, b)` with
`cnfWidth F + d + b < minResWidth F`. -/
theorem bsw_dag_size_lower_bound_param {n d b : ℕ} (hn : 1 ≤ n) (hd : d + 1 ≤ 2 * n)
    {F : ResCNF} (hvars : (cnfVars F).card ≤ n) (π : ResRefutation F)
    (hgap : cnfWidth F + d + b < minResWidth F) :
    Real.exp ((((d + 1) * b : ℕ) : ℝ) / (2 * (n : ℝ))) ≤ (π.size : ℝ) := by
  have hge1 : 1 ≤ (wideCount π d : ℝ) * (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ b := by
    by_contra hlt
    push Not at hlt
    have hw := bsw_width_reduction hn hd hvars π hlt
    omega
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hfac_nonneg : 0 ≤ 1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
    have hdR : ((d + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hd
    rw [sub_nonneg, div_le_one hn_pos]
    exact hdR
  have hfac_le_exp : 1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) ≤
      Real.exp (- (((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ)))) := by
    linarith [Real.add_one_le_exp (- (((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))))]
  have hpow_le : (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ b ≤
      Real.exp (- ((((d + 1) * b : ℕ) : ℝ) / (2 * (n : ℝ)))) := by
    calc
      (1 - ((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) ^ b
          ≤ (Real.exp (- (((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))))) ^ b :=
            pow_le_pow_left₀ hfac_nonneg hfac_le_exp b
      _ = Real.exp ((b : ℝ) * (- (((d + 1 : ℕ) : ℝ) / (2 * (n : ℝ))))) := by
            rw [← Real.exp_nat_mul]
      _ = Real.exp (- ((((d + 1) * b : ℕ) : ℝ) / (2 * (n : ℝ)))) := by
            congr 1; push_cast; ring
  have hw_le_S : (wideCount π d : ℝ) ≤ (π.size : ℝ) := by exact_mod_cast wideCount_le_size π d
  have h1 : 1 ≤ (π.size : ℝ) * Real.exp (- ((((d + 1) * b : ℕ) : ℝ) / (2 * (n : ℝ)))) :=
    le_trans hge1 (mul_le_mul hw_le_S hpow_le (pow_nonneg hfac_nonneg b) (by positivity))
  have hexp_pos : 0 < Real.exp ((((d + 1) * b : ℕ) : ℝ) / (2 * (n : ℝ))) := Real.exp_pos _
  calc
    Real.exp ((((d + 1) * b : ℕ) : ℝ) / (2 * (n : ℝ)))
        = 1 * Real.exp ((((d + 1) * b : ℕ) : ℝ) / (2 * (n : ℝ))) := by ring
    _ ≤ ((π.size : ℝ) * Real.exp (- ((((d + 1) * b : ℕ) : ℝ) / (2 * (n : ℝ))))) *
          Real.exp ((((d + 1) * b : ℕ) : ℝ) / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
    _ = (π.size : ℝ) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Ben-Sasson–Wigderson (2001, Corollary 3.6) general DAG-like Resolution size–width trade-off:
for any `F : ResCNF` on at most `n ≥ 1` variables and any DAG-like Resolution refutation `π` of `F`,
`S(π) ≥ exp(((w(F ⊢ ⊥) - w(F) - 1)²) / (8n))`. -/
theorem bsw_dag_size_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {F : ResCNF} (hvars : (cnfVars F).card ≤ n) (π : ResRefutation F) :
    Real.exp ((((minResWidth F - cnfWidth F - 1 : ℕ) : ℝ) ^ 2) / (8 * (n : ℝ))) ≤ (π.size : ℝ) := by
  set Δw := minResWidth F - cnfWidth F
  by_cases hΔ : Δw ≤ 1
  · have hzero : Δw - 1 = 0 := by omega
    rw [hzero]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero]
    have hpos : 1 ≤ π.size := π.size_pos
    exact_mod_cast hpos
  · push Not at hΔ
    have hw_le_n : minResWidth F ≤ n := le_trans (minResWidth_le_vars_card π.unsatisfiable) hvars
    set d := (Δw - 1) / 2
    set b := Δw - 1 - d
    have hd_bound : d + 1 ≤ 2 * n := by omega
    have hgap : cnfWidth F + d + b < minResWidth F := by omega
    have hparam := bsw_dag_size_lower_bound_param hn hd_bound hvars π hgap
    refine le_trans (Real.exp_le_exp.mpr ?_) hparam
    have hprod : (Δw - 1) ^ 2 ≤ 4 * ((d + 1) * b) := by
      have hq : Δw - 1 = 2 * d + (Δw - 1) % 2 := (Nat.div_add_mod (Δw - 1) 2).symm
      have hmod : (Δw - 1) % 2 = 0 ∨ (Δw - 1) % 2 = 1 := by omega
      rcases hmod with hm0 | hm1
      · have h1 : Δw - 1 = 2 * d := by omega
        have hb : b = d := by omega
        rw [h1, hb]; nlinarith
      · have h1 : Δw - 1 = 2 * d + 1 := by omega
        have hb : b = d + 1 := by omega
        rw [h1, hb]; nlinarith
    have hprodR : (((Δw - 1 : ℕ) : ℝ) ^ 2) ≤ 4 * ((((d + 1) * b : ℕ) : ℝ)) := by
      exact_mod_cast hprod
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Ben-Sasson–Wigderson (2001) DAG-like Resolution size–width trade-off in clean `(w - w₀)² / (10n)`
form whenever `cnfWidth F + 2 ≤ minResWidth F`. -/
theorem bsw_dag_size_lower_bound_of_gap {n : ℕ} (hn : 1 ≤ n)
    {F : ResCNF} (hvars : (cnfVars F).card ≤ n) (π : ResRefutation F)
    (hgap2 : cnfWidth F + 2 ≤ minResWidth F) :
    Real.exp ((((minResWidth F - cnfWidth F : ℕ) : ℝ) ^ 2) / (10 * (n : ℝ))) ≤ (π.size : ℝ) := by
  set Δw := minResWidth F - cnfWidth F
  have hΔ : 2 ≤ Δw := by omega
  have hw_le_n : minResWidth F ≤ n := le_trans (minResWidth_le_vars_card π.unsatisfiable) hvars
  set d := (Δw - 1) / 2
  set b := Δw - 1 - d
  have hd_bound : d + 1 ≤ 2 * n := by omega
  have hgap : cnfWidth F + d + b < minResWidth F := by omega
  have hparam := bsw_dag_size_lower_bound_param hn hd_bound hvars π hgap
  refine le_trans (Real.exp_le_exp.mpr ?_) hparam
  have hprod : Δw ^ 2 ≤ 5 * ((d + 1) * b) := by
    have hq : Δw - 1 = 2 * d + (Δw - 1) % 2 := (Nat.div_add_mod (Δw - 1) 2).symm
    have hmod : (Δw - 1) % 2 = 0 ∨ (Δw - 1) % 2 = 1 := by omega
    rcases hmod with hm0 | hm1
    · have h1 : Δw = 2 * d + 1 := by omega
      have hb : b = d := by omega
      have hd1 : 1 ≤ d := by omega
      rw [h1, hb]; nlinarith
    · have h1 : Δw = 2 * d + 2 := by omega
      have hb : b = d + 1 := by omega
      rw [h1, hb]; nlinarith
  have hprodR : ((Δw : ℝ) ^ 2) ≤ 5 * ((((d + 1) * b : ℕ) : ℝ)) := by
    exact_mod_cast hprod
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end TruthMines.Core.Complexity.ProofComplexity
