module

public import TruthMines.Core.Complexity.SubexponentialSAT.CountPlan

/-! Exact fixed-width CNF evaluation at an arbitrarily small
exponential term-count rate. All types are linked to the native
Cook--Levin formula and literal semantics. This is the full
mathematical enumeration bound, not a claim about bit-machine cost. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Classical
open Finset CookLevin Sparsification

abbrev NativeLeafPlan (φ : CNF) (s u : ℕ) :=
  Σ G : ClauseFamily (NativeVariables φ × Bool), CountPlan G s u

/-- Uniform constants for all inputs and all possible sparse leaves,
without restricting width, variable names or clause multiplicities.
Each leaf uses a correctly decoded actual count or the bounded-size
direct fallback. -/
theorem nativeSAT_small_enumeration_plan (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ s u A : ℕ, 2 ≤ u ∧ ∀ φ : CNF,
      (∀ c ∈ φ, c.length ≤ k) →
      ∃ plans : List (NativeLeafPlan φ s u),
        ((plans.map (fun p => p.2.enumerationCost)).sum : ℝ) ≤
          (A : ℝ) * ((usedVariables φ).card + 1) *
            Real.exp (ε * (usedVariables φ).card) ∧
        (φ.Satisfiable ↔ ∃ p ∈ plans, p.2.decideSAT = true) := by
  obtain ⟨C, hs⟩ := sparsification k (ε / 4) (by positivity)
  obtain ⟨s, u, A, hu, hp⟩ := exists_sparse_plan k C (ε / 2) (by positivity)
  refine ⟨s, u, A, hu, fun φ hw => ?_⟩
  let V := NativeVariables φ
  let F := nativeClauseFamily φ
  by_cases hne : ∀ c ∈ F, c.Nonempty
  · obtain ⟨L, hlen, hspec, hcover⟩ := hs (V × Bool) F (nativeClauseFamily_width φ k hw) hne
    let plan (g : {g : ClauseFamily (V × Bool) // g ∈ L}) :
        CountPlan g.1 s u := Classical.choose (hp V g.1 (hspec g.1 g.2).1 (hspec g.1 g.2).2)
    let plans : List (NativeLeafPlan φ s u) := L.attach.map (fun g => ⟨g.1, plan g⟩)
    refine ⟨plans, ?_, ?_⟩
    · have hcost (p : NativeLeafPlan φ s u) (h : p ∈ plans) :
          (p.2.enumerationCost : ℝ) ≤ (A : ℝ) * ((usedVariables φ).card + 1) *
            Real.exp (ε / 2 * (usedVariables φ).card) := by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
        have he := Classical.choose_spec (hp V g.1 (hspec g.1 g.2).1 (hspec g.1 g.2).2)
        simpa [plan, V] using he
      let N : ℝ := (usedVariables φ).card
      let Z : ℝ := A * (N + 1) * Real.exp (ε / 2 * N)
      have hsum (P : List (NativeLeafPlan φ s u)) (hP : ∀ p ∈ P, p ∈ plans) :
          ((P.map fun p => p.2.enumerationCost).sum : ℝ) ≤ (P.length : ℝ) * Z := by
        induction P with
        | nil => simp
        | cons p ps ih =>
            have hh := ih (fun p' hp' => hP p' (List.mem_cons_of_mem _ hp'))
            have hpc := hcost p (hP p List.mem_cons_self)
            change (p.2.enumerationCost : ℝ) ≤ Z at hpc
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one,
              add_mul, one_mul]
            linarith
      have hlen' : (plans.length : ℝ) ≤ Real.exp (ε / 2 * N) := by
        simp only [plans, List.length_map, List.length_attach]
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, V, Nat.cast_mul,
          Nat.cast_ofNat] at hlen
        exact hlen.trans_eq (by congr 1; unfold N; ring)
      calc
        _ ≤ (plans.length : ℝ) * Z := hsum plans (fun _ h => h)
        _ ≤ Real.exp (ε / 2 * N) * Z := mul_le_mul_of_nonneg_right hlen' (by unfold Z N; positivity)
        _ = _ := by
          dsimp [Z, N]
          rw [show ∀ x y : ℝ, x * (A * ((usedVariables φ).card + 1) * y) =
              A * ((usedVariables φ).card + 1) * (x * y) from fun _ _ => by ring,
            ← Real.exp_add]
          congr 1
          congr 1
          ring
    · rw [native_satisfiable_iff]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨g, hg, hc⟩ := (hcover (trueLiterals x)).mp hx
        let g' : {g : ClauseFamily (V × Bool) // g ∈ L} := ⟨g, hg⟩
        exact ⟨⟨g, plan g'⟩, List.mem_map.mpr ⟨g', List.mem_attach _ _, rfl⟩,
          (plan g').correct.mpr ⟨x, hc⟩⟩
      · rintro ⟨p, hp, hc⟩
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
        obtain ⟨x, hx⟩ := (plan g).correct.mp hc
        exact ⟨x, (hcover (trueLiterals x)).mpr ⟨g.1, g.2, hx⟩⟩
  · refine ⟨[], by simp; positivity, ?_⟩
    push Not at hne
    obtain ⟨c, hc, hempty⟩ := hne
    simp only [List.not_mem_nil, false_and, exists_false, iff_false]
    rw [native_satisfiable_iff]
    rintro ⟨x, hx⟩
    obtain ⟨l, hl, _⟩ := hx c hc
    rw [hempty] at hl
    simp at hl

end TruthMines.Core.Complexity.SubexponentialSAT

