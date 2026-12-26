module

public import TruthMines.Results.B2AffineCorrelation26n.NormCircuit

@[expose] public section

/-!
# Splitting Primitives for Normalized Unrestricted-Fan-Out `B₂`-DAGs

This module builds the reusable structural and quantitative primitives underlying `Lemma 3AN.2`:
1. Certified normalized state space `NormState n` and `SplitPlan` template builders (`t ∈ {1, 2, 3}`
   for 2-way, 3-way, 4-way, 6-way, and 8-way pure-affine splittings).
2. Structural rigidity invariants of canonically normalized `B₂`-DAGs (`C.normStep = none`).
3. Bottom-up multi-consumer constant-input folding (`foldConstSet`) with exact 1-variable tracking.
4. Exclusive `1-XOR` subtree affine substitution (`substExclTree`).
-/

namespace TruthMines.Results.B2AffineCorrelation26n

open Classical

/-- Space of canonically normalized `B₂`-DAGs (`C.WF ∧ C.normStep = none`). -/
def NormState (n : ℕ) : Type :=
  { C : B2Dag n // C.WF ∧ C.normStep = none }

namespace NormState

def evalS {n : ℕ} (S : NormState n) : (Fin n → ZMod 2) → ZMod 2 :=
  S.1.eval

def varsS {n : ℕ} (S : NormState n) : Finset (Fin n) :=
  S.1.usedVars

def nontrivialS {n : ℕ} (S : NormState n) : Bool :=
  S.1.isNontrivial

noncomputable def muS {n : ℕ} (S : NormState n) : ℝ :=
  S.1.mu

/-- Normalize any well-formed intermediate `B2Dag n` into a certified `NormState n`. -/
noncomputable def ofDag {n : ℕ} (C : B2Dag n) (hWF : C.WF) : NormState n :=
  ⟨C.normalize, (C.normalize_spec hWF).1, (C.normalize_spec hWF).2.1⟩

lemma ofDag_eval {n : ℕ} (C : B2Dag n) (hWF : C.WF) (x : Fin n → ZMod 2) :
    (ofDag C hWF).evalS x = C.eval x :=
  (C.normalize_spec hWF).2.2.2.1 x

lemma ofDag_vars_subset {n : ℕ} (C : B2Dag n) (hWF : C.WF) :
    (ofDag C hWF).varsS ⊆ C.usedVars :=
  (C.normalize_spec hWF).2.2.2.2.1

lemma ofDag_mu_le {n : ℕ} (C : B2Dag n) (hWF : C.WF) :
    (ofDag C hWF).muS ≤ C.mu :=
  (C.normalize_spec hWF).2.2.2.2.2.1

lemma ofDag_nontrivial_imp {n : ℕ} (C : B2Dag n) (hWF : C.WF)
    (hnt : (ofDag C hWF).nontrivialS = true) :
    C.isNontrivial = true ∧ ∃ gid : ℕ, C.out.reads (.gate gid) = 1 := by
  have hne : C.gates ≠ [] := by
    intro hnil
    have hlen := (C.normalize_spec hWF).2.2.1
    rw [hnil, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hlen
    have hf : (ofDag C hWF).nontrivialS = false := by
      dsimp [ofDag, nontrivialS, B2Dag.isNontrivial]
      simp [hlen]
    rw [hnt] at hf
    cases hf
  have hC_nt : C.isNontrivial = true := (C.isNontrivial_iff).mpr hne
  refine ⟨hC_nt, ?_⟩
  by_contra hno
  have hall : ∀ gid : ℕ, C.out.reads (.gate gid) = 0 := by
    intro gid
    have hle := Wire.reads_le_one (.gate gid) C.out
    have hne1 : C.out.reads (.gate gid) ≠ 1 := fun h1 => hno ⟨gid, h1⟩
    omega
  have hfalse := C.normalize_isNontrivial_false_of_out_no_gate hWF hall
  change C.normalize.isNontrivial = true at hnt
  rw [hfalse] at hnt
  cases hnt

/-- Constant zero-gate `NormState n` (`gates = []`, `out = .const c`). -/
def constState (n : ℕ) (c : ZMod 2) : NormState n :=
  ⟨{ gates := [], out := .const c },
    ⟨trivial, trivial⟩,
    by
      rw [B2Dag.normStep_none_iff]
      refine ⟨rfl, rfl, rfl, rfl⟩⟩

@[simp]
lemma constState_eval (n : ℕ) (c : ZMod 2) (x : Fin n → ZMod 2) :
    (constState n c).evalS x = c := rfl

@[simp]
lemma constState_vars (n : ℕ) (c : ZMod 2) :
    (constState n c).varsS = ∅ := by
  ext v
  simp [constState, varsS, B2Dag.usedVars, B2Dag.varDeg, B2Dag.outdeg, Wire.reads]

@[simp]
lemma constState_nontrivial (n : ℕ) (c : ZMod 2) :
    (constState n c).nontrivialS = false := rfl

end NormState

/-! ### Reusable `SplitPlan` Template Builders (`t ∈ {1, 2, 3}`) -/

lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Depth-1 binary `SplitPlan` (`lhs ← ⊕_{j ∈ rhs} x_j ⊕ b`, `b ∈ {0, 1}`) assigning target gain
`a_hi` to branch `b = b_hi` and `a_lo` to branch `b ≠ b_hi`. -/
noncomputable def mkPlan1_ordered {n : ℕ} (lhs : Fin n) (rhs : Finset (Fin n)) (b_hi : ZMod 2)
    (Sbranch : ZMod 2 → NormState n) (a_hi a_lo : ℝ) : SplitPlan n (NormState n) :=
  .branch lhs rhs
    (.leaf (Sbranch 0) (if (0 : ZMod 2) = b_hi then a_hi else a_lo))
    (.leaf (Sbranch 1) (if (1 : ZMod 2) = b_hi then a_hi else a_lo))

lemma mkPlan1_ordered_valid {n : ℕ} (S : NormState n)
    (lhs : Fin n) (rhs : Finset (Fin n)) (b_hi : ZMod 2)
    (Sbranch : ZMod 2 → NormState n) (a_hi a_lo : ℝ)
    (hlhs : lhs ∈ S.varsS)
    (hrhs : rhs ⊆ S.varsS \ {lhs})
    (hvars : ∀ b : ZMod 2, (Sbranch b).varsS ⊆ S.varsS \ {lhs})
    (heval : ∀ (b : ZMod 2) (x : Fin n → ZMod 2),
      (AffineEq.mk lhs rhs b).Sat x → (Sbranch b).evalS x = S.evalS x)
    (hhi_bounds : -(23 : ℝ) / 5 ≤ (43 : ℝ) / 5 - a_hi ∧ (43 : ℝ) / 5 - a_hi ≤ 2)
    (hlo_bounds : -(23 : ℝ) / 5 ≤ (43 : ℝ) / 5 - a_lo ∧ (43 : ℝ) / 5 - a_lo ≤ 2)
    (havg : (86 : ℝ) / 5 ≤ a_hi + a_lo)
    (hdrop_hi : (Sbranch b_hi).nontrivialS = true → a_hi ≤ S.muS - (Sbranch b_hi).muS)
    (hdrop_lo : ∀ b : ZMod 2, b ≠ b_hi →
      (Sbranch b).nontrivialS = true → a_lo ≤ S.muS - (Sbranch b).muS) :
    (mkPlan1_ordered lhs rhs b_hi Sbranch a_hi a_lo).LocalValid
        NormState.evalS NormState.varsS S [] ∧
      (mkPlan1_ordered lhs rhs b_hi Sbranch a_hi a_lo).QuantValid
        (fun T => T.nontrivialS = true) NormState.muS S := by
  have hb0 : boundVars ([] : List (AffineEq n)) = ∅ := rfl
  have hb1 : ∀ b : ZMod 2, boundVars ([⟨lhs, rhs, b⟩] : List (AffineEq n)) = {lhs} := by
    intro b; ext v; simp [boundVars]
  refine ⟨?_, ?_⟩
  · dsimp only [mkPlan1_ordered, SplitPlan.LocalValid, List.nil_append]
    rw [hb0, Finset.sdiff_empty, hb1 0, hb1 1]
    refine ⟨hlhs, hrhs, ⟨hvars 0, ?_⟩, ⟨hvars 1, ?_⟩⟩
    · intro x hx; exact heval 0 x (hx _ (by simp))
    · intro x hx; exact heval 1 x (hx _ (by simp))
  · dsimp only [mkPlan1_ordered, SplitPlan.QuantValid, SplitPlan.exec,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    have hc1 : (43 : ℝ) / 5 * ((1 : ℕ) : ℝ) = (43 : ℝ) / 5 := by norm_num
    refine ⟨?_, ?_⟩
    · intro L hL
      rcases List.mem_cons.mp hL with rfl | hL1
      · dsimp only
        rw [hc1]
        by_cases h0 : (0 : ZMod 2) = b_hi
        · rw [ite_pos_eq h0]
          refine ⟨le_rfl, by norm_num, hhi_bounds.1, hhi_bounds.2, ?_⟩
          subst h0; exact hdrop_hi
        · rw [ite_neg_eq h0]
          exact ⟨le_rfl, by norm_num, hlo_bounds.1, hlo_bounds.2, hdrop_lo 0 h0⟩
      · rcases List.mem_singleton.mp hL1 with rfl
        dsimp only
        rw [hc1]
        by_cases h1 : (1 : ZMod 2) = b_hi
        · rw [ite_pos_eq h1]
          refine ⟨le_rfl, by norm_num, hhi_bounds.1, hhi_bounds.2, ?_⟩
          subst h1; exact hdrop_hi
        · rw [ite_neg_eq h1]
          exact ⟨le_rfl, by norm_num, hlo_bounds.1, hlo_bounds.2, hdrop_lo 1 h1⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hc1, pow_one]
      rcases zmod2_cases b_hi with rfl | rfl
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [ite_true, h10, ite_false]
        linarith
      · have h01 : (0 : ZMod 2) ≠ 1 := by decide
        simp only [h01, ite_false, ite_true]
        linarith

/-- Depth-2 4-way bit-fixing `SplitPlan` (`(x_i, x_j) ∈ {0, 1}²`) for `Case 5.2.2(c)`, assigning
`109 / 5` (`21.8`) to the target trivializing pair `(b₁_hi, b₂_hi)` and `79 / 5` (`15.8`) to the
other three branches. -/
noncomputable def mkPlan2_4way_ordered {n : ℕ} (xi xj : Fin n) (b₁_hi b₂_hi : ZMod 2)
    (Sbranch : ZMod 2 → ZMod 2 → NormState n) : SplitPlan n (NormState n) :=
  let mkSub (b₁ : ZMod 2) : SplitPlan n (NormState n) :=
    .branch xj ∅
      (.leaf (Sbranch b₁ 0)
        (if b₁ = b₁_hi ∧ (0 : ZMod 2) = b₂_hi then (109 : ℝ) / 5 else (79 : ℝ) / 5))
      (.leaf (Sbranch b₁ 1)
        (if b₁ = b₁_hi ∧ (1 : ZMod 2) = b₂_hi then (109 : ℝ) / 5 else (79 : ℝ) / 5))
  .branch xi ∅ (mkSub 0) (mkSub 1)

lemma mkPlan2_4way_ordered_valid {n : ℕ} (S : NormState n)
    (xi xj : Fin n) (hne : xi ≠ xj) (b₁_hi b₂_hi : ZMod 2)
    (Sbranch : ZMod 2 → ZMod 2 → NormState n)
    (hxi : xi ∈ S.varsS) (hxj : xj ∈ S.varsS)
    (hvars : ∀ b₁ b₂ : ZMod 2, (Sbranch b₁ b₂).varsS ⊆ S.varsS \ ({xi, xj} : Finset (Fin n)))
    (heval : ∀ (b₁ b₂ : ZMod 2) (x : Fin n → ZMod 2),
      (AffineEq.mk xi ∅ b₁).Sat x → (AffineEq.mk xj ∅ b₂).Sat x →
      (Sbranch b₁ b₂).evalS x = S.evalS x)
    (hdrop_hi : (Sbranch b₁_hi b₂_hi).nontrivialS = true →
      (109 : ℝ) / 5 ≤ S.muS - (Sbranch b₁_hi b₂_hi).muS)
    (hdrop_lo : ∀ b₁ b₂ : ZMod 2, ¬ (b₁ = b₁_hi ∧ b₂ = b₂_hi) →
      (Sbranch b₁ b₂).nontrivialS = true →
      (79 : ℝ) / 5 ≤ S.muS - (Sbranch b₁ b₂).muS) :
    (mkPlan2_4way_ordered xi xj b₁_hi b₂_hi Sbranch).LocalValid
        NormState.evalS NormState.varsS S [] ∧
      (mkPlan2_4way_ordered xi xj b₁_hi b₂_hi Sbranch).QuantValid
        (fun T => T.nontrivialS = true) NormState.muS S := by
  have hb0 : boundVars ([] : List (AffineEq n)) = ∅ := rfl
  have hb1 : ∀ b₁ : ZMod 2, boundVars ([⟨xi, ∅, b₁⟩] : List (AffineEq n)) = {xi} := by
    intro b₁; ext v; simp [boundVars]
  have hb2 : ∀ b₁ b₂ : ZMod 2,
      boundVars ([⟨xi, ∅, b₁⟩, ⟨xj, ∅, b₂⟩] : List (AffineEq n)) = {xi, xj} := by
    intro b₁ b₂; ext v; simp [boundVars]
  have hxj_mem : xj ∈ S.varsS \ ({xi} : Finset (Fin n)) :=
    Finset.mem_sdiff.mpr ⟨hxj, Finset.notMem_singleton.mpr hne.symm⟩
  refine ⟨?_, ?_⟩
  · dsimp only [mkPlan2_4way_ordered, SplitPlan.LocalValid, List.nil_append, List.cons_append]
    rw [hb0, Finset.sdiff_empty, hb1 0, hb1 1, hb2 0 0, hb2 0 1, hb2 1 0, hb2 1 1]
    refine ⟨hxi, Finset.empty_subset _,
      ⟨hxj_mem, Finset.empty_subset _,
        ⟨hvars 0 0, fun x hx => heval 0 0 x (hx _ (by simp)) (hx _ (by simp))⟩,
        ⟨hvars 0 1, fun x hx => heval 0 1 x (hx _ (by simp)) (hx _ (by simp))⟩⟩,
      ⟨hxj_mem, Finset.empty_subset _,
        ⟨hvars 1 0, fun x hx => heval 1 0 x (hx _ (by simp)) (hx _ (by simp))⟩,
        ⟨hvars 1 1, fun x hx => heval 1 1 x (hx _ (by simp)) (hx _ (by simp))⟩⟩⟩
  · dsimp only [mkPlan2_4way_ordered, SplitPlan.QuantValid, SplitPlan.exec,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    have hleaf : ∀ (b₁ b₂ : ZMod 2),
        let a := if b₁ = b₁_hi ∧ b₂ = b₂_hi then (109 : ℝ) / 5 else (79 : ℝ) / 5
        1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 3 ∧
        -(23 : ℝ) / 5 ≤ (43 : ℝ) / 5 * ((2 : ℕ) : ℝ) - a ∧
        (43 : ℝ) / 5 * ((2 : ℕ) : ℝ) - a ≤ 2 ∧
        ((Sbranch b₁ b₂).nontrivialS = true → a ≤ S.muS - (Sbranch b₁ b₂).muS) := by
      intro b₁ b₂
      dsimp only
      by_cases h : b₁ = b₁_hi ∧ b₂ = b₂_hi
      · rw [ite_pos_eq h]
        rcases h with ⟨rfl, rfl⟩
        exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_hi⟩
      · rw [ite_neg_eq h]
        exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_lo b₁ b₂ h⟩
    refine ⟨?_, ?_⟩
    · intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl
      · exact hleaf 0 0
      · exact hleaf 0 1
      · exact hleaf 1 0
      · exact hleaf 1 1
    · rcases zmod2_cases b₁_hi with rfl | rfl <;>
        rcases zmod2_cases b₂_hi with rfl | rfl
      all_goals
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [h01, h10, and_self, and_false, false_and, ite_true, ite_false]
        norm_num

/-- Depth-3 8-way affine `SplitPlan` (`y_r ← x_i ⊕ b_r` for `r = 1, 2, 3`) for `Case 2.2`,
assigning `132 / 5` (`26.4`) to all `8` leaves. -/
noncomputable def mkPlan3_8way {n : ℕ} (xi y₁ y₂ y₃ : Fin n)
    (Sbranch : ZMod 2 → ZMod 2 → ZMod 2 → NormState n) : SplitPlan n (NormState n) :=
  let mkSub2 (b₁ b₂ : ZMod 2) : SplitPlan n (NormState n) :=
    .branch y₃ {xi}
      (.leaf (Sbranch b₁ b₂ 0) ((132 : ℝ) / 5))
      (.leaf (Sbranch b₁ b₂ 1) ((132 : ℝ) / 5))
  let mkSub1 (b₁ : ZMod 2) : SplitPlan n (NormState n) :=
    .branch y₂ {xi} (mkSub2 b₁ 0) (mkSub2 b₁ 1)
  .branch y₁ {xi} (mkSub1 0) (mkSub1 1)

lemma mkPlan3_8way_valid {n : ℕ} (S : NormState n)
    (xi y₁ y₂ y₃ : Fin n)
    (hy1i : y₁ ≠ xi) (hy2i : y₂ ≠ xi) (hy3i : y₃ ≠ xi)
    (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃)
    (Sbranch : ZMod 2 → ZMod 2 → ZMod 2 → NormState n)
    (hxi : xi ∈ S.varsS) (hy₁ : y₁ ∈ S.varsS) (hy₂ : y₂ ∈ S.varsS) (hy₃ : y₃ ∈ S.varsS)
    (hvars : ∀ b₁ b₂ b₃ : ZMod 2,
      (Sbranch b₁ b₂ b₃).varsS ⊆ S.varsS \ ({y₁, y₂, y₃} : Finset (Fin n)))
    (heval : ∀ (b₁ b₂ b₃ : ZMod 2) (x : Fin n → ZMod 2),
      (AffineEq.mk y₁ {xi} b₁).Sat x →
      (AffineEq.mk y₂ {xi} b₂).Sat x →
      (AffineEq.mk y₃ {xi} b₃).Sat x →
      (Sbranch b₁ b₂ b₃).evalS x = S.evalS x)
    (hdrop : ∀ b₁ b₂ b₃ : ZMod 2,
      (Sbranch b₁ b₂ b₃).nontrivialS = true →
      (132 : ℝ) / 5 ≤ S.muS - (Sbranch b₁ b₂ b₃).muS) :
    (mkPlan3_8way xi y₁ y₂ y₃ Sbranch).LocalValid
        NormState.evalS NormState.varsS S [] ∧
      (mkPlan3_8way xi y₁ y₂ y₃ Sbranch).QuantValid
        (fun T => T.nontrivialS = true) NormState.muS S := by
  have hb0 : boundVars ([] : List (AffineEq n)) = ∅ := rfl
  have hb1 : ∀ b₁ : ZMod 2, boundVars ([⟨y₁, {xi}, b₁⟩] : List (AffineEq n)) = {y₁} := by
    intro b₁; ext v; simp [boundVars]
  have hb2 : ∀ b₁ b₂ : ZMod 2,
      boundVars ([⟨y₁, {xi}, b₁⟩, ⟨y₂, {xi}, b₂⟩] : List (AffineEq n)) = {y₁, y₂} := by
    intro b₁ b₂; ext v; simp [boundVars]
  have hb3 : ∀ b₁ b₂ b₃ : ZMod 2,
      boundVars ([⟨y₁, {xi}, b₁⟩, ⟨y₂, {xi}, b₂⟩, ⟨y₃, {xi}, b₃⟩] : List (AffineEq n)) =
        {y₁, y₂, y₃} := by
    intro b₁ b₂ b₃; ext v; simp [boundVars]
  have hsub0 : ({xi} : Finset (Fin n)) ⊆ S.varsS \ {y₁} := by
    intro v hv
    rcases Finset.mem_singleton.mp hv with rfl
    exact Finset.mem_sdiff.mpr ⟨hxi, Finset.notMem_singleton.mpr hy1i.symm⟩
  have hy2_mem : y₂ ∈ S.varsS \ ({y₁} : Finset (Fin n)) :=
    Finset.mem_sdiff.mpr ⟨hy₂, Finset.notMem_singleton.mpr hy12.symm⟩
  have hsub1 : ({xi} : Finset (Fin n)) ⊆ (S.varsS \ {y₁}) \ {y₂} := by
    intro v hv
    rcases Finset.mem_singleton.mp hv with rfl
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hxi, Finset.notMem_singleton.mpr hy1i.symm⟩,
       Finset.notMem_singleton.mpr hy2i.symm⟩
  have hy3_mem : y₃ ∈ S.varsS \ ({y₁, y₂} : Finset (Fin n)) := by
    refine Finset.mem_sdiff.mpr ⟨hy₃, ?_⟩
    simp [hy13.symm, hy23.symm]
  have hsub2 : ({xi} : Finset (Fin n)) ⊆ (S.varsS \ {y₁, y₂}) \ {y₃} := by
    intro v hv
    rcases Finset.mem_singleton.mp hv with rfl
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxi, ?_⟩,
      Finset.notMem_singleton.mpr hy3i.symm⟩
    simp [hy1i.symm, hy2i.symm]
  refine ⟨?_, ?_⟩
  · dsimp only [mkPlan3_8way, SplitPlan.LocalValid, List.nil_append, List.cons_append]
    rw [hb0, Finset.sdiff_empty, hb1 0, hb1 1,
      hb2 0 0, hb2 0 1, hb2 1 0, hb2 1 1,
      hb3 0 0 0, hb3 0 0 1, hb3 0 1 0, hb3 0 1 1,
      hb3 1 0 0, hb3 1 0 1, hb3 1 1 0, hb3 1 1 1]
    have hleaf_lv : ∀ b₁ b₂ b₃ : ZMod 2,
        (Sbranch b₁ b₂ b₃).varsS ⊆ S.varsS \ {y₁, y₂, y₃} ∧
        ∀ x : Fin n → ZMod 2,
          (∀ eq ∈ ([⟨y₁, {xi}, b₁⟩, ⟨y₂, {xi}, b₂⟩, ⟨y₃, {xi}, b₃⟩] : List (AffineEq n)),
            eq.Sat x) →
          (Sbranch b₁ b₂ b₃).evalS x = S.evalS x := by
      intro b₁ b₂ b₃
      exact ⟨hvars b₁ b₂ b₃, fun x hx =>
        heval b₁ b₂ b₃ x (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))⟩
    exact ⟨hy₁, hsub0,
      ⟨hy2_mem, hsub1,
        ⟨hy3_mem, hsub2, hleaf_lv 0 0 0, hleaf_lv 0 0 1⟩,
        ⟨hy3_mem, hsub2, hleaf_lv 0 1 0, hleaf_lv 0 1 1⟩⟩,
      ⟨hy2_mem, hsub1,
        ⟨hy3_mem, hsub2, hleaf_lv 1 0 0, hleaf_lv 1 0 1⟩,
        ⟨hy3_mem, hsub2, hleaf_lv 1 1 0, hleaf_lv 1 1 1⟩⟩⟩
  · dsimp only [mkPlan3_8way, SplitPlan.QuantValid, SplitPlan.exec,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    refine ⟨?_, ?_⟩
    · intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        dsimp only
        exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop _ _ _⟩
    · norm_num

/-- Asymmetric 3-way `SplitPlan` for `Case 5.2.2(d-ii)`: branch `xi ← b_a` terminates at depth `1`
with gain `a_a = 9`, while branch `xi ← b_a + 1` expands `xk ← xj ⊕ c` (`c ∈ {0, 1}`) at depth `2`
with ordered gains `(a_b_hi, a_b_lo)` around target bit `c_hi`. -/
noncomputable def mkPlan_3way_ordered {n : ℕ} (xi xk xj : Fin n) (b_a c_hi : ZMod 2)
    (Sa : NormState n) (Sb : ZMod 2 → NormState n) (a_b_hi a_b_lo : ℝ) :
    SplitPlan n (NormState n) :=
  let sub_a : SplitPlan n (NormState n) := .leaf Sa 9
  let sub_b : SplitPlan n (NormState n) :=
    .branch xk {xj}
      (.leaf (Sb 0) (if (0 : ZMod 2) = c_hi then a_b_hi else a_b_lo))
      (.leaf (Sb 1) (if (1 : ZMod 2) = c_hi then a_b_hi else a_b_lo))
  if b_a = 0 then .branch xi ∅ sub_a sub_b else .branch xi ∅ sub_b sub_a

lemma mkPlan_3way_ordered_valid {n : ℕ} (S : NormState n)
    (xi xk xj : Fin n) (hik : xi ≠ xk) (hij : xi ≠ xj) (hkj : xk ≠ xj)
    (b_a c_hi : ZMod 2)
    (Sa : NormState n) (Sb : ZMod 2 → NormState n) (a_b_hi a_b_lo : ℝ)
    (hxi : xi ∈ S.varsS) (hxk : xk ∈ S.varsS) (hxj : xj ∈ S.varsS)
    (hvars_a : Sa.varsS ⊆ S.varsS \ {xi})
    (heval_a : ∀ x : Fin n → ZMod 2, (AffineEq.mk xi ∅ b_a).Sat x → Sa.evalS x = S.evalS x)
    (hvars_b : ∀ c : ZMod 2, (Sb c).varsS ⊆ S.varsS \ ({xi, xk} : Finset (Fin n)))
    (heval_b : ∀ (c : ZMod 2) (x : Fin n → ZMod 2),
      (AffineEq.mk xi ∅ (b_a + 1)).Sat x → (AffineEq.mk xk {xj} c).Sat x →
      (Sb c).evalS x = S.evalS x)
    (hhi_bounds : -(23 : ℝ) / 5 ≤ (86 : ℝ) / 5 - a_b_hi ∧ (86 : ℝ) / 5 - a_b_hi ≤ 2)
    (hlo_bounds : -(23 : ℝ) / 5 ≤ (86 : ℝ) / 5 - a_b_lo ∧ (86 : ℝ) / 5 - a_b_lo ≤ 2)
    (havg : (168 : ℝ) / 5 ≤ a_b_hi + a_b_lo)
    (hdrop_a : Sa.nontrivialS = true → (9 : ℝ) ≤ S.muS - Sa.muS)
    (hdrop_b_hi : (Sb c_hi).nontrivialS = true → a_b_hi ≤ S.muS - (Sb c_hi).muS)
    (hdrop_b_lo : ∀ c : ZMod 2, c ≠ c_hi →
      (Sb c).nontrivialS = true → a_b_lo ≤ S.muS - (Sb c).muS) :
    (mkPlan_3way_ordered xi xk xj b_a c_hi Sa Sb a_b_hi a_b_lo).LocalValid
        NormState.evalS NormState.varsS S [] ∧
      (mkPlan_3way_ordered xi xk xj b_a c_hi Sa Sb a_b_hi a_b_lo).QuantValid
        (fun T => T.nontrivialS = true) NormState.muS S := by
  have hb0 : boundVars ([] : List (AffineEq n)) = ∅ := rfl
  have hb1 : ∀ b : ZMod 2, boundVars ([⟨xi, ∅, b⟩] : List (AffineEq n)) = {xi} := by
    intro b; ext v; simp [boundVars]
  have hb2 : ∀ b c : ZMod 2,
      boundVars ([⟨xi, ∅, b⟩, ⟨xk, {xj}, c⟩] : List (AffineEq n)) = {xi, xk} := by
    intro b c; ext v; simp [boundVars]
  have hxk_mem : xk ∈ S.varsS \ ({xi} : Finset (Fin n)) :=
    Finset.mem_sdiff.mpr ⟨hxk, Finset.notMem_singleton.mpr hik.symm⟩
  have hxj_sub : ({xj} : Finset (Fin n)) ⊆ (S.varsS \ {xi}) \ {xk} := by
    intro v hv
    rcases Finset.mem_singleton.mp hv with rfl
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hxj, Finset.notMem_singleton.mpr hij.symm⟩,
       Finset.notMem_singleton.mpr hkj.symm⟩
  have hc86 : (43 : ℝ) / 5 * ((2 : ℕ) : ℝ) = (86 : ℝ) / 5 := by norm_num
  have hleaf_b : ∀ c : ZMod 2,
      let a := if c = c_hi then a_b_hi else a_b_lo
      1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 3 ∧
      -(23 : ℝ) / 5 ≤ (43 : ℝ) / 5 * ((2 : ℕ) : ℝ) - a ∧
      (43 : ℝ) / 5 * ((2 : ℕ) : ℝ) - a ≤ 2 ∧
      ((Sb c).nontrivialS = true → a ≤ S.muS - (Sb c).muS) := by
    intro c
    dsimp only
    rw [hc86]
    by_cases hc : c = c_hi
    · rw [ite_pos_eq hc]; subst hc
      exact ⟨by omega, by omega, hhi_bounds.1, hhi_bounds.2, hdrop_b_hi⟩
    · rw [ite_neg_eq hc]
      exact ⟨by omega, by omega, hlo_bounds.1, hlo_bounds.2, hdrop_b_lo c hc⟩
  rcases zmod2_cases b_a with rfl | rfl
  · unfold mkPlan_3way_ordered
    simp only [ite_true]
    refine ⟨?_, ?_⟩
    · dsimp only [SplitPlan.LocalValid, List.nil_append, List.cons_append]
      rw [hb0, Finset.sdiff_empty, hb1 0, hb1 1, hb2 1 0, hb2 1 1]
      have h01_add : (0 : ZMod 2) + 1 = 1 := by decide
      refine ⟨hxi, Finset.empty_subset _,
        ⟨hvars_a, fun x hx => heval_a x (hx _ (by simp))⟩,
        hxk_mem, hxj_sub,
        ⟨hvars_b 0, fun x hx =>
          heval_b 0 x (by rw [h01_add]; exact hx _ (by simp)) (hx _ (by simp))⟩,
        ⟨hvars_b 1, fun x hx =>
          heval_b 1 x (by rw [h01_add]; exact hx _ (by simp)) (hx _ (by simp))⟩⟩
    · dsimp only [SplitPlan.QuantValid, SplitPlan.exec,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      refine ⟨?_, ?_⟩
      · intro L hL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_a⟩
        · exact hleaf_b 0
        · exact hleaf_b 1
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hc86]
        rcases zmod2_cases c_hi with rfl | rfl
        · have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp only [h10, ite_true, ite_false]
          linarith
        · have h01 : (0 : ZMod 2) ≠ 1 := by decide
          simp only [h01, ite_true, ite_false]
          linarith
  · unfold mkPlan_3way_ordered
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hadd11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [h10, ite_false]
    refine ⟨?_, ?_⟩
    · dsimp only [SplitPlan.LocalValid, List.nil_append, List.cons_append]
      rw [hb0, Finset.sdiff_empty, hb1 0, hb1 1, hb2 0 0, hb2 0 1]
      refine ⟨hxi, Finset.empty_subset _,
        ⟨hxk_mem, hxj_sub,
          ⟨hvars_b 0, fun x hx =>
            heval_b 0 x (by rw [hadd11]; exact hx _ (by simp)) (hx _ (by simp))⟩,
          ⟨hvars_b 1, fun x hx =>
            heval_b 1 x (by rw [hadd11]; exact hx _ (by simp)) (hx _ (by simp))⟩⟩,
        ⟨hvars_a, fun x hx => heval_a x (hx _ (by simp))⟩⟩
    · dsimp only [SplitPlan.QuantValid, SplitPlan.exec,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      refine ⟨?_, ?_⟩
      · intro L hL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl
        · exact hleaf_b 0
        · exact hleaf_b 1
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_a⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [hc86]
        rcases zmod2_cases c_hi with rfl | rfl
        · simp only [h10, ite_true, ite_false]
          linarith
        · have h01 : (0 : ZMod 2) ≠ 1 := by decide
          simp only [h01, ite_true, ite_false]
          linarith

/-- Mixed-depth 6-way `SplitPlan` for `Case 5.2.2(d-ii)` (`m = 2, q = 2`):
branch `xi ← b_a` expands `z₁ ← xk ⊕ b₁, z₂ ← xk ⊕ b₂` into `4` depth-`3` leaves with gain
`143 / 5` (`28.6`), while branch `xi ← b_a + 1` expands `xk ← xj ⊕ c` into `2` depth-`2` leaves
with gain `83 / 5` (`16.6`). -/
noncomputable def mkPlan_6way_ordered {n : ℕ} (xi xk xj z₁ z₂ : Fin n) (b_a : ZMod 2)
    (Sa : ZMod 2 → ZMod 2 → NormState n) (Sb : ZMod 2 → NormState n) :
    SplitPlan n (NormState n) :=
  let sub_a : SplitPlan n (NormState n) :=
    .branch z₁ {xk}
      (.branch z₂ {xk}
        (.leaf (Sa 0 0) ((143 : ℝ) / 5))
        (.leaf (Sa 0 1) ((143 : ℝ) / 5)))
      (.branch z₂ {xk}
        (.leaf (Sa 1 0) ((143 : ℝ) / 5))
        (.leaf (Sa 1 1) ((143 : ℝ) / 5)))
  let sub_b : SplitPlan n (NormState n) :=
    .branch xk {xj}
      (.leaf (Sb 0) ((83 : ℝ) / 5))
      (.leaf (Sb 1) ((83 : ℝ) / 5))
  if b_a = 0 then .branch xi ∅ sub_a sub_b else .branch xi ∅ sub_b sub_a

lemma mkPlan_6way_ordered_valid {n : ℕ} (S : NormState n)
    (xi xk xj z₁ z₂ : Fin n)
    (hik : xi ≠ xk) (hij : xi ≠ xj) (hkj : xk ≠ xj)
    (hiz1 : xi ≠ z₁) (hiz2 : xi ≠ z₂)
    (hz1k : z₁ ≠ xk) (hz2k : z₂ ≠ xk) (hz12 : z₁ ≠ z₂)
    (b_a : ZMod 2)
    (Sa : ZMod 2 → ZMod 2 → NormState n) (Sb : ZMod 2 → NormState n)
    (hxi : xi ∈ S.varsS) (hxk : xk ∈ S.varsS) (hxj : xj ∈ S.varsS)
    (hz₁ : z₁ ∈ S.varsS) (hz₂ : z₂ ∈ S.varsS)
    (hvars_a : ∀ b₁ b₂ : ZMod 2,
      (Sa b₁ b₂).varsS ⊆ S.varsS \ ({xi, z₁, z₂} : Finset (Fin n)))
    (heval_a : ∀ (b₁ b₂ : ZMod 2) (x : Fin n → ZMod 2),
      (AffineEq.mk xi ∅ b_a).Sat x →
      (AffineEq.mk z₁ {xk} b₁).Sat x →
      (AffineEq.mk z₂ {xk} b₂).Sat x →
      (Sa b₁ b₂).evalS x = S.evalS x)
    (hvars_b : ∀ c : ZMod 2, (Sb c).varsS ⊆ S.varsS \ ({xi, xk} : Finset (Fin n)))
    (heval_b : ∀ (c : ZMod 2) (x : Fin n → ZMod 2),
      (AffineEq.mk xi ∅ (b_a + 1)).Sat x → (AffineEq.mk xk {xj} c).Sat x →
      (Sb c).evalS x = S.evalS x)
    (hdrop_a : ∀ b₁ b₂ : ZMod 2,
      (Sa b₁ b₂).nontrivialS = true → (143 : ℝ) / 5 ≤ S.muS - (Sa b₁ b₂).muS)
    (hdrop_b : ∀ c : ZMod 2,
      (Sb c).nontrivialS = true → (83 : ℝ) / 5 ≤ S.muS - (Sb c).muS) :
    (mkPlan_6way_ordered xi xk xj z₁ z₂ b_a Sa Sb).LocalValid
        NormState.evalS NormState.varsS S [] ∧
      (mkPlan_6way_ordered xi xk xj z₁ z₂ b_a Sa Sb).QuantValid
        (fun T => T.nontrivialS = true) NormState.muS S := by
  have hb0 : boundVars ([] : List (AffineEq n)) = ∅ := rfl
  have hb1 : ∀ b : ZMod 2, boundVars ([⟨xi, ∅, b⟩] : List (AffineEq n)) = {xi} := by
    intro b; ext v; simp [boundVars]
  have hb_b : ∀ b c : ZMod 2,
      boundVars ([⟨xi, ∅, b⟩, ⟨xk, {xj}, c⟩] : List (AffineEq n)) = {xi, xk} := by
    intro b c; ext v; simp [boundVars]
  have hb_a1 : ∀ b b₁ : ZMod 2,
      boundVars ([⟨xi, ∅, b⟩, ⟨z₁, {xk}, b₁⟩] : List (AffineEq n)) = {xi, z₁} := by
    intro b b₁; ext v; simp [boundVars]
  have hb_a2 : ∀ b b₁ b₂ : ZMod 2,
      boundVars ([⟨xi, ∅, b⟩, ⟨z₁, {xk}, b₁⟩, ⟨z₂, {xk}, b₂⟩] : List (AffineEq n)) =
        {xi, z₁, z₂} := by
    intro b b₁ b₂; ext v; simp [boundVars]
  have hxk_mem : xk ∈ S.varsS \ ({xi} : Finset (Fin n)) :=
    Finset.mem_sdiff.mpr ⟨hxk, Finset.notMem_singleton.mpr hik.symm⟩
  have hxj_sub : ({xj} : Finset (Fin n)) ⊆ (S.varsS \ {xi}) \ {xk} := by
    intro v hv
    rcases Finset.mem_singleton.mp hv with rfl
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hxj, Finset.notMem_singleton.mpr hij.symm⟩,
       Finset.notMem_singleton.mpr hkj.symm⟩
  have hz1_mem : z₁ ∈ S.varsS \ ({xi} : Finset (Fin n)) :=
    Finset.mem_sdiff.mpr ⟨hz₁, Finset.notMem_singleton.mpr hiz1.symm⟩
  have hxk_sub1 : ({xk} : Finset (Fin n)) ⊆ (S.varsS \ {xi}) \ {z₁} := by
    intro v hv
    rcases Finset.mem_singleton.mp hv with rfl
    exact Finset.mem_sdiff.mpr ⟨hxk_mem, Finset.notMem_singleton.mpr hz1k.symm⟩
  have hz2_mem : z₂ ∈ S.varsS \ ({xi, z₁} : Finset (Fin n)) := by
    refine Finset.mem_sdiff.mpr ⟨hz₂, ?_⟩
    simp [hiz2.symm, hz12.symm]
  have hxk_sub2 : ({xk} : Finset (Fin n)) ⊆ (S.varsS \ {xi, z₁}) \ {z₂} := by
    intro v hv
    rcases Finset.mem_singleton.mp hv with rfl
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxk, ?_⟩,
      Finset.notMem_singleton.mpr hz2k.symm⟩
    simp [hik.symm, hz1k.symm]
  rcases zmod2_cases b_a with rfl | rfl
  · unfold mkPlan_6way_ordered
    simp only [ite_true]
    have h01_add : (0 : ZMod 2) + 1 = 1 := by decide
    refine ⟨?_, ?_⟩
    · dsimp only [SplitPlan.LocalValid, List.nil_append, List.cons_append]
      rw [hb0, Finset.sdiff_empty, hb1 0, hb1 1, hb_b 1 0, hb_b 1 1, hb_a1 0 0, hb_a1 0 1,
        hb_a2 0 0 0, hb_a2 0 0 1, hb_a2 0 1 0, hb_a2 0 1 1]
      refine ⟨hxi, Finset.empty_subset _,
        ⟨hz1_mem, hxk_sub1,
          ⟨hz2_mem, hxk_sub2,
            ⟨hvars_a 0 0, fun x hx =>
              heval_a 0 0 x (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))⟩,
            ⟨hvars_a 0 1, fun x hx =>
              heval_a 0 1 x (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))⟩⟩,
          ⟨hz2_mem, hxk_sub2,
            ⟨hvars_a 1 0, fun x hx =>
              heval_a 1 0 x (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))⟩,
            ⟨hvars_a 1 1, fun x hx =>
              heval_a 1 1 x (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))⟩⟩⟩,
        ⟨hxk_mem, hxj_sub,
          ⟨hvars_b 0, fun x hx =>
            heval_b 0 x (by rw [h01_add]; exact hx _ (by simp)) (hx _ (by simp))⟩,
          ⟨hvars_b 1, fun x hx =>
            heval_b 1 x (by rw [h01_add]; exact hx _ (by simp)) (hx _ (by simp))⟩⟩⟩
    · dsimp only [SplitPlan.QuantValid, SplitPlan.exec,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      refine ⟨?_, ?_⟩
      · intro L hL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_a 0 0⟩
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_a 0 1⟩
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_a 1 0⟩
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_a 1 1⟩
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_b 0⟩
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_b 1⟩
      · norm_num
  · unfold mkPlan_6way_ordered
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hadd11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [h10, ite_false]
    refine ⟨?_, ?_⟩
    · dsimp only [SplitPlan.LocalValid, List.nil_append, List.cons_append]
      rw [hb0, Finset.sdiff_empty, hb1 0, hb1 1, hb_b 0 0, hb_b 0 1, hb_a1 1 0, hb_a1 1 1,
        hb_a2 1 0 0, hb_a2 1 0 1, hb_a2 1 1 0, hb_a2 1 1 1]
      refine ⟨hxi, Finset.empty_subset _,
        ⟨hxk_mem, hxj_sub,
          ⟨hvars_b 0, fun x hx =>
            heval_b 0 x (by rw [hadd11]; exact hx _ (by simp)) (hx _ (by simp))⟩,
          ⟨hvars_b 1, fun x hx =>
            heval_b 1 x (by rw [hadd11]; exact hx _ (by simp)) (hx _ (by simp))⟩⟩,
        ⟨hz1_mem, hxk_sub1,
          ⟨hz2_mem, hxk_sub2,
            ⟨hvars_a 0 0, fun x hx =>
              heval_a 0 0 x (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))⟩,
            ⟨hvars_a 0 1, fun x hx =>
              heval_a 0 1 x (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))⟩⟩,
          ⟨hz2_mem, hxk_sub2,
            ⟨hvars_a 1 0, fun x hx =>
              heval_a 1 0 x (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))⟩,
            ⟨hvars_a 1 1, fun x hx =>
              heval_a 1 1 x (hx _ (by simp)) (hx _ (by simp)) (hx _ (by simp))⟩⟩⟩⟩
    · dsimp only [SplitPlan.QuantValid, SplitPlan.exec,
        List.nil_append, List.cons_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
      refine ⟨?_, ?_⟩
      · intro L hL
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_b 0⟩
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_b 1⟩
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_a 0 0⟩
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_a 0 1⟩
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_a 1 0⟩
        · dsimp only; exact ⟨by omega, by omega, by norm_num, by norm_num, hdrop_a 1 1⟩
      · norm_num

/-! ### Section 2: Structural Rigidity of Canonically Normalized `B₂`-DAGs (`normStep = none`) -/

namespace B2Dag

lemma mem_usedVars_of_pos_varDeg {n : ℕ} (C : B2Dag n) {v : Fin n} (h : 1 ≤ C.varDeg v) :
    v ∈ C.usedVars := by
  simp only [usedVars, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma out_lit_gate_of_norm {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (hnt : C.isNontrivial = true) :
    (∀ v : Fin n, C.out.reads (.var v) = 0) ∧
    ∃ (outId : ℕ) (c_out : ZMod 2),
      C.out = .lit (.gate outId) c_out ∧ outId ∈ gateIds C.gates := by
  have hne : C.gates ≠ [] := (C.isNontrivial_iff).mp hnt
  cases hout : C.out with
  | const b =>
      exfalso
      refine hne (C.gates_nil_of_normStep_none_of_out_no_gate hWF hnorm ?_)
      intro gid
      rw [hout]; rfl
  | lit src neg =>
      cases src with
      | var u =>
          exfalso
          refine hne (C.gates_nil_of_normStep_none_of_out_no_gate hWF hnorm ?_)
          intro gid
          rw [hout]; rfl
      | gate outId =>
          refine ⟨fun _ => rfl, outId, neg, rfl, ?_⟩
          have hv := hWF.2
          rw [hout] at hv
          exact hv

lemma mem_usedVars_iff_pos_varDeg_of_norm {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (hnt : C.isNontrivial = true) {v : Fin n} :
    v ∈ C.usedVars ↔ 1 ≤ C.varDeg v := by
  have h0 := (C.out_lit_gate_of_norm hWF hnorm hnt).1 v
  simp only [usedVars, Finset.mem_filter, Finset.mem_univ, true_and, h0, add_zero]

lemma gate_alive_of_norm {n : ℕ} {C : B2Dag n} (hnorm : C.normStep = none)
    {g : GateNode n} (hg : g ∈ C.gates) :
    1 ≤ C.out.reads (.gate g.id) + C.outdeg (.gate g.id) := by
  have hn1 : C.stepN1 = none := (C.normStep_none_iff.mp hnorm).1
  unfold stepN1 at hn1
  cases hf : C.gates.find?
      (fun h => decide (C.out.reads (.gate h.id) = 0 ∧ C.outdeg (.gate h.id) = 0)) with
  | some h =>
      rw [hf] at hn1
      cases hn1
  | none =>
      have hfalse := (List.find?_eq_none.mp hf) g hg
      simp only [decide_eq_true_eq] at hfalse
      omega

lemma pos_outdeg_of_out_reads_zero_of_norm {n : ℕ} {C : B2Dag n} (hnorm : C.normStep = none)
    {g : GateNode n} (hg : g ∈ C.gates) (hout0 : C.out.reads (.gate g.id) = 0) :
    1 ≤ C.outdeg (.gate g.id) := by
  have ha := C.gate_alive_of_norm hnorm hg
  omega

private lemma stepN2_go_none {n : ℕ} (C : B2Dag n) :
    ∀ (gs : List (GateNode n)),
      stepN2.go C gs = none →
      ∀ g ∈ gs, ∀ w : Wire n, classifyGate g ≠ .collapsible w
  | [], _, _, hg, _ => by nomatch hg
  | g :: rest, hgo, h, hh, w => by
      simp only [stepN2.go] at hgo
      cases hcl : classifyGate g with
      | collapsible w' =>
          rw [hcl] at hgo
          cases hgo
      | xor2 r₁ r₂ c =>
          rw [hcl] at hgo
          rcases List.mem_cons.mp hh with rfl | hrest
          · rw [hcl]; intro hc; cases hc
          · exact stepN2_go_none C rest hgo h hrest w
      | and2 r₁ r₂ a b c =>
          rw [hcl] at hgo
          rcases List.mem_cons.mp hh with rfl | hrest
          · rw [hcl]; intro hc; cases hc
          · exact stepN2_go_none C rest hgo h hrest w

lemma gate_noncollapsible_of_norm {n : ℕ} {C : B2Dag n} (hnorm : C.normStep = none)
    {g : GateNode n} (hg : g ∈ C.gates) (w : Wire n) :
    classifyGate g ≠ .collapsible w := by
  have hn2 : C.stepN2 = none := (C.normStep_none_iff.mp hnorm).2.1
  exact stepN2_go_none C C.gates hn2 g hg w

lemma gate_xor2_or_and2_of_norm {n : ℕ} {C : B2Dag n} (hnorm : C.normStep = none)
    {g : GateNode n} (hg : g ∈ C.gates) :
    (∃ r₁ r₂ c, classifyGate g = .xor2 r₁ r₂ c) ∨
    (∃ r₁ r₂ a b c, classifyGate g = .and2 r₁ r₂ a b c) := by
  cases hcl : classifyGate g with
  | collapsible w =>
      exact False.elim (C.gate_noncollapsible_of_norm hnorm hg w hcl)
  | xor2 r₁ r₂ c =>
      exact Or.inl ⟨r₁, r₂, c, rfl⟩
  | and2 r₁ r₂ a b c =>
      exact Or.inr ⟨r₁, r₂, a, b, c, rfl⟩

lemma gate_lit_inputs_of_norm {n : ℕ} {C : B2Dag n} (hnorm : C.normStep = none)
    {g : GateNode n} (hg : g ∈ C.gates) :
    ∃ (r₁ : BaseRef n) (n₁ : ZMod 2) (r₂ : BaseRef n) (n₂ : ZMod 2),
      g.in1 = .lit r₁ n₁ ∧ g.in2 = .lit r₂ n₂ ∧ r₁ ≠ r₂ ∧
      ∀ r : BaseRef n, g.reads r = (if r₁ = r then 1 else 0) + (if r₂ = r then 1 else 0) := by
  have hnc := C.gate_noncollapsible_of_norm hnorm hg
  cases h1 : g.in1 with
  | const b₁ =>
      exfalso
      cases h2 : g.in2 with
      | const b₂ =>
          exact hnc (.const (g.op b₁ b₂)) (by simp [classifyGate, h1, h2])
      | lit r₂ n₂ =>
          by_cases heq : g.op b₁ n₂ = g.op b₁ (1 + n₂)
          · exact hnc (.const (g.op b₁ n₂)) (by simp [classifyGate, h1, h2, heq])
          · exact hnc (.lit r₂ (g.op b₁ n₂)) (by simp [classifyGate, h1, h2, heq])
  | lit r₁ n₁ =>
      cases h2 : g.in2 with
      | const b₂ =>
          exfalso
          by_cases heq : g.op n₁ b₂ = g.op (1 + n₁) b₂
          · exact hnc (.const (g.op n₁ b₂)) (by simp [classifyGate, h1, h2, heq])
          · exact hnc (.lit r₁ (g.op n₁ b₂)) (by simp [classifyGate, h1, h2, heq])
      | lit r₂ n₂ =>
          by_cases hr : r₁ = r₂
          · exfalso
            by_cases heq : g.op n₁ n₂ = g.op (1 + n₁) (1 + n₂)
            · exact hnc (.const (g.op n₁ n₂)) (by simp [classifyGate, h1, h2, hr, heq])
            · exact hnc (.lit r₁ (g.op n₁ n₂)) (by simp [classifyGate, h1, h2, hr, heq])
          · refine ⟨r₁, n₁, r₂, n₂, rfl, rfl, hr, fun r => ?_⟩
            simp [GateNode.reads, h1, h2, Wire.reads]

lemma reads_le_one_of_norm {n : ℕ} {C : B2Dag n} (hnorm : C.normStep = none)
    {g : GateNode n} (hg : g ∈ C.gates) (r : BaseRef n) :
    g.reads r ≤ 1 := by
  obtain ⟨r₁, _, r₂, _, _, _, hne, hreads⟩ := C.gate_lit_inputs_of_norm hnorm hg
  rw [hreads r]
  by_cases h1 : r₁ = r
  · subst h1
    have h2 : r₂ ≠ r₁ := hne.symm
    simp [h2]
  · by_cases h2 : r₂ = r <;> simp [h1, h2]

/-- Finset of gate IDs in `C.gates` that read `r : BaseRef n` at least once. -/
def readersOf {n : ℕ} (C : B2Dag n) (r : BaseRef n) : Finset ℕ :=
  ((C.gates.filter fun g => decide (1 ≤ g.reads r)).map GateNode.id).toFinset

lemma readersOf_subset_gateIds {n : ℕ} (C : B2Dag n) (r : BaseRef n) :
    C.readersOf r ⊆ gateIds C.gates := by
  intro gid hgid
  simp only [readersOf, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hgid
  obtain ⟨g, ⟨hg, _⟩, rfl⟩ := hgid
  exact mem_gateIds_iff.mpr ⟨g, hg, rfl⟩

lemma mem_readersOf_iff {n : ℕ} (C : B2Dag n) (r : BaseRef n) {gid : ℕ} :
    gid ∈ C.readersOf r ↔ ∃ g ∈ C.gates, g.id = gid ∧ 1 ≤ g.reads r := by
  simp only [readersOf, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨g, ⟨hg, hr⟩, rfl⟩
    exact ⟨g, hg, rfl, hr⟩
  · rintro ⟨g, hg, rfl, hr⟩
    exact ⟨g, ⟨hg, hr⟩, rfl⟩

private lemma filter_reads_sum_eq_length {n : ℕ} (r : BaseRef n) :
    ∀ (gs : List (GateNode n)),
      (∀ g ∈ gs, g.reads r ≤ 1) →
      (gs.map (GateNode.reads r)).sum =
        (gs.filter fun g => decide (1 ≤ g.reads r)).length
  | [], _ => rfl
  | g :: rest, hle => by
      have hg1 : g.reads r ≤ 1 := hle g (List.mem_cons_self ..)
      have ih := filter_reads_sum_eq_length r rest fun h hh => hle h (List.mem_cons_of_mem _ hh)
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases hpos : 1 ≤ g.reads r
      · have heq1 : g.reads r = 1 := by omega
        have hd : (decide (1 ≤ g.reads r) = true) := decide_eq_true hpos
        rw [List.filter_cons, ite_pos_eq hd, List.length_cons, heq1, Nat.add_comm]
      · have heq0 : g.reads r = 0 := by omega
        have hd : ¬ (decide (1 ≤ g.reads r) = true) := by simp [hpos]
        rw [List.filter_cons, ite_neg_eq hd, heq0, zero_add]

lemma card_readersOf_eq_outdeg_of_norm {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (r : BaseRef n) :
    (C.readersOf r).card = C.outdeg r := by
  have hnodup_all : (C.gates.map GateNode.id).Nodup := nodup_map_id_of_wf hWF.1
  have hsub : (C.gates.filter fun g => decide (1 ≤ g.reads r)).Sublist C.gates :=
    List.filter_sublist
  have hnodup_filt :
      ((C.gates.filter fun g => decide (1 ≤ g.reads r)).map GateNode.id).Nodup :=
    (hsub.map GateNode.id).nodup hnodup_all
  dsimp [readersOf, outdeg]
  rw [List.toFinset_card_of_nodup hnodup_filt, List.length_map]
  exact (filter_reads_sum_eq_length r C.gates fun g hg =>
    C.reads_le_one_of_norm hnorm hg r).symm

/-- Prefix-suffix split produced by `findGateSuffix` on a well-formed gate list. -/
lemma eq_append_cons_of_findGateSuffix {n : ℕ} {targetId : ℕ} {gs : List (GateNode n)}
    {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId gs = some (g₀, rest₀)) :
    ∃ pref : List (GateNode n), gs = pref ++ g₀ :: rest₀ := by
  induction gs with
  | nil => simp [findGateSuffix] at hf
  | cons g rest ih =>
      simp only [findGateSuffix] at hf
      by_cases h : g.id = targetId
      · rw [ite_pos_eq h] at hf
        cases hf
        exact ⟨[], rfl⟩
      · rw [ite_neg_eq h] at hf
        obtain ⟨pref, rfl⟩ := ih hf
        exact ⟨g :: pref, rfl⟩

private lemma stepN3_findD_none {n : ℕ} (C : B2Dag n) (E : GateNode n) :
    ∀ (gs : List (GateNode n)),
      stepN3.findD C E gs = none →
      ∀ D ∈ gs,
        C.out.reads (.gate D.id) = 0 →
        C.outdeg (.gate D.id) = 1 →
        rewireUselessConsumer? D E = none
  | [], _, _, hD, _, _ => by nomatch hD
  | D :: restD, hfd, H, hH, hout0, hout1 => by
      simp only [stepN3.findD] at hfd
      rcases List.mem_cons.mp hH with rfl | hrest
      · rw [ite_pos_eq ⟨hout0, hout1⟩] at hfd
        cases hrw : rewireUselessConsumer? H E with
        | none => rfl
        | some E' => rw [hrw] at hfd; cases hfd
      · by_cases hc : C.out.reads (.gate D.id) = 0 ∧ C.outdeg (.gate D.id) = 1
        · rw [ite_pos_eq hc] at hfd
          cases hrw : rewireUselessConsumer? D E with
          | none =>
              rw [hrw] at hfd
              exact stepN3_findD_none C E restD hfd H hrest hout0 hout1
          | some E' => rw [hrw] at hfd; cases hfd
        · rw [ite_neg_eq hc] at hfd
          exact stepN3_findD_none C E restD hfd H hrest hout0 hout1

private lemma stepN3_scanE_none {n : ℕ} (C : B2Dag n) :
    ∀ (gs : List (GateNode n)),
      stepN3.scanE C gs = none →
      ∀ (pref : List (GateNode n)) (E : GateNode n) (restE : List (GateNode n)),
        gs = pref ++ E :: restE →
        ∀ D ∈ restE,
          C.out.reads (.gate D.id) = 0 →
          C.outdeg (.gate D.id) = 1 →
          rewireUselessConsumer? D E = none
  | [], _, pref, _, _, heq => by
      cases pref <;> simp at heq
  | g :: rest, hsc, pref, E, restE, heq => by
      simp only [stepN3.scanE] at hsc
      cases hfd : stepN3.findD C g rest with
      | some C' => rw [hfd] at hsc; cases hsc
      | none =>
          rw [hfd] at hsc
          cases pref with
          | nil =>
              simp only [List.nil_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              exact stepN3_findD_none C g rest hfd
          | cons p pref' =>
              simp only [List.cons_append, List.cons.injEq] at heq
              rcases heq with ⟨_, htail⟩
              exact stepN3_scanE_none C rest hsc pref' E restE htail

/-- Absence of `(N3)`: in a normalized `B2Dag n`, if `D ∈ C.gates` has `isExclGate D.id = true`
(`out.reads = 0 ∧ outdeg = 1`) and `E ∈ C.gates` reads `.gate D.id`, then `D` and `E` share no
common input `r : BaseRef n`. -/
lemma no_shared_input_of_isExclGate {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none)
    {D E : GateNode n} (hD : D ∈ C.gates) (hE : E ∈ C.gates)
    (hexD : C.isExclGate D.id = true)
    (hED : 1 ≤ E.reads (.gate D.id))
    {r : BaseRef n} (hDr : 1 ≤ D.reads r) :
    E.reads r = 0 := by
  by_contra hEr_ne
  have hEr : 1 ≤ E.reads r := by omega
  obtain ⟨restE, hfE⟩ := findGateSuffix_of_mem_wf hWF.1 hE
  obtain ⟨_, _, _, hvalE, _, hnotE, _⟩ := findGateSuffix_some_props hWF.1 hfE
  obtain ⟨prefE, hsplitE⟩ := eq_append_cons_of_findGateSuffix hfE
  obtain ⟨restD, hfD⟩ := findGateSuffix_of_mem_wf hWF.1 hD
  obtain ⟨_, _, _, hvalD, _, hnotD, _⟩ := findGateSuffix_some_props hWF.1 hfD
  have hD_in_ids_restE : D.id ∈ gateIds restE := by
    by_contra hnot
    have h0 := GateNode.reads_gate_zero_of_valid hnot hvalE
    omega
  obtain ⟨D', hD'_mem, hD'_id⟩ := mem_gateIds_iff.mp hD_in_ids_restE
  have hD'_in_C : D' ∈ C.gates := mem_of_findGateSuffix_rest hfE hD'_mem
  have hD_eq : D' = D := eq_of_mem_of_id_eq hWF.1 hD'_in_C hD hD'_id
  rw [hD_eq] at hD'_mem
  obtain ⟨r₁, dn₁, r₂, dn₂, hd1, hd2, hr12, hreadsD⟩ := C.gate_lit_inputs_of_norm hnorm hD
  obtain ⟨e₁, en₁, e₂, en₂, he1, he2, he12, hreadsE⟩ := C.gate_lit_inputs_of_norm hnorm hE
  have hr1_ne_D : r₁ ≠ .gate D.id := by
    intro hc
    have hv1 := hvalD.1
    rw [hd1, hc] at hv1
    exact hnotD hv1
  have hr2_ne_D : r₂ ≠ .gate D.id := by
    intro hc
    have hv2 := hvalD.2
    rw [hd2, hc] at hv2
    exact hnotD hv2
  have hr_mem : r = r₁ ∨ r = r₂ := by
    rw [hreadsD r] at hDr
    by_cases h1 : r₁ = r
    · exact Or.inl h1.symm
    · by_cases h2 : r₂ = r
      · exact Or.inr h2.symm
      · simp [h1, h2] at hDr
  have hr_ne_D : r ≠ .gate D.id := by
    rcases hr_mem with rfl | rfl
    · exact hr1_ne_D
    · exact hr2_ne_D
  have heD_mem : e₁ = .gate D.id ∨ e₂ = .gate D.id := by
    rw [hreadsE (.gate D.id)] at hED
    by_cases h1 : e₁ = .gate D.id
    · exact Or.inl h1
    · by_cases h2 : e₂ = .gate D.id
      · exact Or.inr h2
      · simp [h1, h2] at hED
  have her_mem : e₁ = r ∨ e₂ = r := by
    rw [hreadsE r] at hEr
    by_cases h1 : e₁ = r
    · exact Or.inl h1
    · by_cases h2 : e₂ = r
      · exact Or.inr h2
      · simp [h1, h2] at hEr
  have hrw_some : ∃ E' : GateNode n, rewireUselessConsumer? D E = some E' := by
    unfold rewireUselessConsumer?
    rw [hd1, hd2, he1, he2]
    dsimp only
    have hbad : ¬ (r₁ = r₂ ∨ r₁ = .gate D.id ∨ r₂ = .gate D.id) := by
      rintro (h | h | h)
      · exact hr12 h
      · exact hr1_ne_D h
      · exact hr2_ne_D h
    rw [ite_neg_eq hbad]
    rcases heD_mem with hD1 | hD2
    · have he2_r : e₂ = r := by
        rcases her_mem with hr1' | hr2'
        · exfalso; exact hr_ne_D (hr1'.symm.trans hD1)
        · exact hr2'
      rcases hr_mem with rfl | rfl
      · rw [ite_pos_eq ⟨hD1, he2_r⟩]; exact ⟨_, rfl⟩
      · have hno1 : ¬ (e₁ = .gate D.id ∧ e₂ = r₁) := fun ⟨_, h⟩ => hr12 (he2_r.symm.trans h).symm
        rw [ite_neg_eq hno1, ite_pos_eq ⟨hD1, he2_r⟩]
        exact ⟨_, rfl⟩
    · have he1_r : e₁ = r := by
        rcases her_mem with hr1' | hr2'
        · exact hr1'
        · exfalso; exact hr_ne_D (hr2'.symm.trans hD2)
      have hno1 : ¬ (e₁ = .gate D.id ∧ e₂ = r₁) := fun ⟨h, _⟩ => he12 (h.trans hD2.symm)
      have hno2 : ¬ (e₁ = .gate D.id ∧ e₂ = r₂) := fun ⟨h, _⟩ => he12 (h.trans hD2.symm)
      rw [ite_neg_eq hno1, ite_neg_eq hno2]
      rcases hr_mem with rfl | rfl
      · rw [ite_pos_eq ⟨hD2, he1_r⟩]; exact ⟨_, rfl⟩
      · have hno3 : ¬ (e₂ = .gate D.id ∧ e₁ = r₁) := fun ⟨_, h⟩ => hr12 (he1_r.symm.trans h).symm
        rw [ite_neg_eq hno3, ite_pos_eq ⟨hD2, he1_r⟩]
        exact ⟨_, rfl⟩
  have hn3 : C.stepN3 = none := (C.normStep_none_iff.mp hnorm).2.2.1
  have hex_pair : C.out.reads (.gate D.id) = 0 ∧ C.outdeg (.gate D.id) = 1 := by
    simpa [isExclGate] using hexD
  have hrw_none := stepN3_scanE_none C C.gates hn3 prefE E restE hsplitE D hD'_mem
    hex_pair.1 hex_pair.2
  obtain ⟨E', hsome⟩ := hrw_some
  rw [hrw_none] at hsome
  cases hsome

/-- `exclTreeOfRef` is invariant under prepending top-level gates when `r` is valid in `suf`. -/
lemma exclTreeOfRef_append_of_valid {n : ℕ} (isExcl : ℕ → Bool)
    {pref suf : List (GateNode n)} (hwf : GatesWF (pref ++ suf))
    {r : BaseRef n} (hval : (Wire.lit r 0).Valid (gateIds suf)) :
    exclTreeOfRef isExcl (pref ++ suf) r = exclTreeOfRef isExcl suf r := by
  induction pref with
  | nil => rfl
  | cons g pref' ih =>
      simp only [List.cons_append, GatesWF] at hwf
      obtain ⟨hg_not, _, hwf_rest⟩ := hwf
      cases r with
      | var i => simp [exclTreeOfRef]
      | gate gid =>
          have hgid_suf : gid ∈ gateIds suf := hval
          have hgid_rest : gid ∈ gateIds (pref' ++ suf) := by
            rw [gateIds_append]
            exact Finset.mem_union_right _ hgid_suf
          have hne : gid ≠ g.id := fun hc => hg_not (hc ▸ hgid_rest)
          simp only [exclTreeOfRef, List.cons_append, ite_neg_eq hne]
          exact ih hwf_rest

lemma exclTreeOfRef_eq_global_of_findGateSuffix {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {G : GateNode n} {restG : List (GateNode n)}
    (hf : findGateSuffix G.id C.gates = some (G, restG))
    {r : BaseRef n} (hval : (Wire.lit r 0).Valid (gateIds restG)) :
    exclTreeOfRef C.isExclGate restG r = exclTreeOfRef C.isExclGate C.gates r := by
  obtain ⟨pref, hsplit⟩ := eq_append_cons_of_findGateSuffix hf
  have hsplit' : C.gates = (pref ++ [G]) ++ restG := by simp [hsplit]
  have hwf' : GatesWF ((pref ++ [G]) ++ restG) := hsplit' ▸ hWF.1
  rw [hsplit', exclTreeOfRef_append_of_valid C.isExclGate hwf' hval]

private lemma stepN4_scan_none {n : ℕ} (C : B2Dag n)
    (gs : List (GateNode n)) (hsc : stepN4.scan C gs = none)
    (pref : List (GateNode n)) (R : GateNode n) (restR : List (GateNode n))
    (heq : gs = pref ++ R :: restR)
    {r₁ r₂ : BaseRef n} {cg : ZMod 2}
    {ids₁ ids₂ : Finset ℕ} {lvs₁ lvs₂ : List (Fin n)} {c₁ c₂ : ZMod 2}
    (hclR : classifyGate R = .xor2 r₁ r₂ cg)
    (ht1R : exclTreeOfRef C.isExclGate restR r₁ = some (ids₁, lvs₁, c₁))
    (ht2R : exclTreeOfRef C.isExclGate restR r₂ = some (ids₂, lvs₂, c₂))
    (hdisjR : Disjoint ids₁ ids₂) :
    (lvs₁ ++ lvs₂).Nodup := by
  induction gs generalizing pref with
  | nil => cases pref <;> simp at heq
  | cons g rest ih =>
      have hrec : stepN4.scan C rest = none := by
        simp only [stepN4.scan] at hsc
        cases hcl : classifyGate g with
        | xor2 r₁' r₂' cg' =>
            rw [hcl] at hsc
            dsimp only at hsc
            cases ht1 : exclTreeOfRef C.isExclGate rest r₁' with
            | none => rw [ht1] at hsc; exact hsc
            | some p1 =>
                rcases p1 with ⟨i1, l1, d1⟩
                rw [ht1] at hsc
                cases ht2 : exclTreeOfRef C.isExclGate rest r₂' with
                | none => rw [ht2] at hsc; exact hsc
                | some p2 =>
                    rcases p2 with ⟨i2, l2, d2⟩
                    rw [ht2] at hsc
                    dsimp only at hsc
                    by_cases hc : Disjoint i1 i2 ∧ ¬ (l1 ++ l2).Nodup
                    · rw [ite_pos_eq hc] at hsc; cases hsc
                    · rw [ite_neg_eq hc] at hsc; exact hsc
        | collapsible _ => rw [hcl] at hsc; exact hsc
        | and2 _ _ _ _ _ => rw [hcl] at hsc; exact hsc
      cases pref with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          simp only [stepN4.scan, hclR] at hsc
          change (match exclTreeOfRef C.isExclGate rest r₁, exclTreeOfRef C.isExclGate rest r₂ with
            | some (ids₁, lvs₁, c₁), some (ids₂, lvs₂, c₂) => _
            | _, _ => _) = none at hsc
          rw [ht1R, ht2R] at hsc
          dsimp only at hsc
          by_contra hnot
          have hcond : Disjoint ids₁ ids₂ ∧ ¬ (lvs₁ ++ lvs₂).Nodup := ⟨hdisjR, hnot⟩
          rw [ite_pos_eq hcond] at hsc
          cases hsc
      | cons p pref' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨_, htail⟩
          exact ih hrec pref' htail

/-- Absence of `(N4)`: in a normalized `B2Dag n`, every `XOR`-gate `R ∈ C.gates` whose two inputs
admit exclusive `1-XOR` trees `(ids₁, lvs₁, c₁)` and `(ids₂, lvs₂, c₂)` has `(lvs₁ ++ lvs₂).Nodup`
(and automatically `Disjoint ids₁ ids₂`). -/
lemma xor_exclTrees_nodup_of_norm {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none)
    {R : GateNode n} {restR : List (GateNode n)}
    (hfR : findGateSuffix R.id C.gates = some (R, restR))
    {r₁ r₂ : BaseRef n} {cg : ZMod 2}
    (hcl : classifyGate R = .xor2 r₁ r₂ cg)
    {ids₁ ids₂ : Finset ℕ} {lvs₁ lvs₂ : List (Fin n)} {c₁ c₂ : ZMod 2}
    (ht1 : exclTreeOfRef C.isExclGate restR r₁ = some (ids₁, lvs₁, c₁))
    (ht2 : exclTreeOfRef C.isExclGate restR r₂ = some (ids₂, lvs₂, c₂)) :
    Disjoint ids₁ ids₂ ∧ (lvs₁ ++ lvs₂).Nodup := by
  have hreadsR := (classifyGate_xor2_spec hcl).2.2
  have hdisj : Disjoint ids₁ ids₂ :=
    C.disjoint_exclTreeOfRef hWF hfR (fun d => hreadsR (.gate d)) ht1 ht2
  obtain ⟨prefR, hsplitR⟩ := eq_append_cons_of_findGateSuffix hfR
  have hn4 : C.stepN4 = none := (C.normStep_none_iff.mp hnorm).2.2.2
  exact ⟨hdisj, stepN4_scan_none C C.gates hn4 prefR R restR hsplitR hcl ht1 ht2 hdisj⟩

/-- Every global exclusive `1-XOR` tree `exclTreeOfRef C.isExclGate C.gates r = some (ids, lvs, c)`
in a normalized `B2Dag n` has duplicate-free leaves `lvs.Nodup`, `lvs ≠ []`, and
`lvs.toFinset.card = ids.card + 1`. -/
lemma exclTreeOfRef_nodup_of_norm {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none)
    {r : BaseRef n} (hval : (Wire.lit r 0).Valid (gateIds C.gates))
    {ids : Finset ℕ} {lvs : List (Fin n)} {c : ZMod 2}
    (ht : exclTreeOfRef C.isExclGate C.gates r = some (ids, lvs, c)) :
    lvs.Nodup ∧ lvs ≠ [] ∧ lvs.toFinset.card = ids.card + 1 := by
  obtain ⟨_, _, hlen, _, _, _⟩ := exclTreeOfRef_props C.isExclGate hWF.1 hval ht
  have hne : lvs ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    omega
  have hnodup : lvs.Nodup := by
    cases r with
    | var i =>
        cases hgates : C.gates with
        | nil =>
            rw [hgates] at ht
            simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht
            rcases ht with ⟨_, rfl, _⟩
            exact List.nodup_singleton i
        | cons g rest =>
            rw [hgates] at ht
            simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht
            rcases ht with ⟨_, rfl, _⟩
            exact List.nodup_singleton i
    | gate gid =>
        obtain ⟨R, hR_mem, hR_id⟩ := mem_gateIds_iff.mp hval
        subst hR_id
        obtain ⟨restR, hfR⟩ := findGateSuffix_of_mem_wf hWF.1 hR_mem
        obtain ⟨prefR, hsplitR⟩ := eq_append_cons_of_findGateSuffix hfR
        have hwf_tail : GatesWF (R :: restR) := by
          have haux : ∀ l : List (GateNode n), GatesWF (l ++ R :: restR) → GatesWF (R :: restR) := by
            intro l hl
            induction l with
            | nil => exact hl
            | cons _ _ ih => exact ih hl.2.2
          exact haux prefR (hsplitR ▸ hWF.1)
        have hval_tail : (Wire.lit (.gate R.id : BaseRef n) 0).Valid (gateIds (R :: restR)) := by
          dsimp [Wire.Valid]
          rw [gateIds_cons]
          exact Finset.mem_insert_self _ _
        have ht_tail : exclTreeOfRef C.isExclGate (R :: restR) (.gate R.id) = some (ids, lvs, c) := by
          rw [← exclTreeOfRef_append_of_valid C.isExclGate (hsplitR ▸ hWF.1) hval_tail, ← hsplitR]
          exact ht
        simp only [exclTreeOfRef, ite_true] at ht_tail
        by_cases hex : C.isExclGate R.id = true
        · rw [ite_pos_eq hex] at ht_tail
          cases hcl : classifyGate R with
          | collapsible _ => rw [hcl] at ht_tail; simp at ht_tail
          | and2 _ _ _ _ _ => rw [hcl] at ht_tail; simp at ht_tail
          | xor2 r₁ r₂ cg =>
              rw [hcl] at ht_tail
              dsimp only at ht_tail
              cases ht1 : exclTreeOfRef C.isExclGate restR r₁ with
              | none => rw [ht1] at ht_tail; simp at ht_tail
              | some p1 =>
                  rcases p1 with ⟨ids₁, lvs₁, c₁⟩
                  rw [ht1] at ht_tail
                  cases ht2 : exclTreeOfRef C.isExclGate restR r₂ with
                  | none => rw [ht2] at ht_tail; simp at ht_tail
                  | some p2 =>
                      rcases p2 with ⟨ids₂, lvs₂, c₂⟩
                      rw [ht2] at ht_tail
                      dsimp only at ht_tail
                      obtain ⟨hdisj, hnd⟩ := C.xor_exclTrees_nodup_of_norm hWF hnorm hfR hcl ht1 ht2
                      rw [ite_pos_eq hdisj] at ht_tail
                      simp only [Option.some.injEq, Prod.mk.injEq] at ht_tail
                      rcases ht_tail with ⟨_, rfl, _⟩
                      exact hnd
        · rw [ite_neg_eq hex] at ht_tail
          cases ht_tail
  refine ⟨hnodup, hne, ?_⟩
  rw [List.toFinset_card_of_nodup hnodup, hlen]

end B2Dag

/-! ### Section 3: Bottom-Up Multi-Consumer Constant-Input Folding (`foldConstSet`) -/

/-- Whether at least one of the two input wires of `g` is already a `.const` wire. -/
def hasConstInput {n : ℕ} (g : GateNode n) : Prop :=
  (∃ b : ZMod 2, g.in1 = .const b) ∨ (∃ b : ZMod 2, g.in2 = .const b)

/-- Extract the collapsed output wire of a collapsible gate `g`. -/
def collapseConstWire {n : ℕ} (g : GateNode n) : Wire n :=
  match classifyGate g with
  | .collapsible w => w
  | _ => .const 0

lemma hasConstInput_collapsible {n : ℕ} {g : GateNode n} (h : hasConstInput g) :
    classifyGate g = .collapsible (collapseConstWire g) := by
  unfold collapseConstWire
  rcases h with ⟨b₁, h1⟩ | ⟨b₂, h2⟩
  · unfold classifyGate
    rw [h1]
    cases h2 : g.in2 with
    | const b₂ => simp
    | lit r₂ n₂ =>
        dsimp only
        by_cases heq : g.op b₁ n₂ = g.op b₁ (1 + n₂)
        · rw [ite_pos_eq heq]
        · rw [ite_neg_eq heq]
  · unfold classifyGate
    rw [h2]
    cases h1 : g.in1 with
    | const b₁ => simp
    | lit r₁ n₁ =>
        dsimp only
        by_cases heq : g.op n₁ b₂ = g.op (1 + n₁) b₂
        · rw [ite_pos_eq heq]
        · rw [ite_neg_eq heq]

lemma collapseConstWire_spec {n : ℕ} {g : GateNode n} (h : hasConstInput g) :
    (∀ env : BaseRef n → ZMod 2, g.evalEnv env = (collapseConstWire g).evalEnv env) ∧
    (∀ {defined : Finset ℕ}, g.InputsValid defined → (collapseConstWire g).Valid defined) ∧
    (∀ r : BaseRef n, 1 ≤ (collapseConstWire g).reads r → 1 ≤ g.reads r) :=
  classifyGate_collapsible_spec (hasConstInput_collapsible h)

lemma hasConstInput_substGate {n : ℕ} {g : GateNode n} (targetId : ℕ) (w : Wire n)
    (h : hasConstInput g) :
    hasConstInput (g.substGate targetId w) := by
  rcases h with ⟨b₁, h1⟩ | ⟨b₂, h2⟩
  · exact Or.inl ⟨b₁, by simp [GateNode.substGate, h1, Wire.substGate]⟩
  · exact Or.inr ⟨b₂, by simp [GateNode.substGate, h2, Wire.substGate]⟩

lemma GateNode.substGate_eq_self_of_valid {n : ℕ} {defined : Finset ℕ} {targetId : ℕ}
    (hnot : targetId ∉ defined) (w : Wire n) {g : GateNode n} (hv : g.InputsValid defined) :
    g.substGate targetId w = g := by
  rcases g with ⟨gid, op, in1, in2⟩
  dsimp [GateNode.InputsValid] at hv
  simp [GateNode.substGate, Wire.substGate_eq_self_of_valid hnot w hv.1,
    Wire.substGate_eq_self_of_valid hnot w hv.2]

lemma substGate_eq_self_of_hasConstInput_reads_var {n : ℕ} {g : GateNode n}
    (hconst : hasConstInput g) {v : Fin n} (hv : 1 ≤ g.reads (.var v))
    (targetId : ℕ) (w : Wire n) :
    g.substGate targetId w = g := by
  rcases g with ⟨gid, op, in1, in2⟩
  rcases hconst with ⟨b₁, h1⟩ | ⟨b₂, h2⟩
  · dsimp at h1; subst h1
    cases in2 with
    | const b₂ => simp [GateNode.reads, Wire.reads] at hv
    | lit src neg =>
        cases src with
        | var u => rfl
        | gate d => simp [GateNode.reads, Wire.reads] at hv
  · dsimp at h2; subst h2
    cases in1 with
    | const b₁ => simp [GateNode.reads, Wire.reads] at hv
    | lit src neg =>
        cases src with
        | var u => rfl
        | gate d => simp [GateNode.reads, Wire.reads] at hv

lemma wire_eq_const_of_evalEnv {n : ℕ} {w : Wire n} {c : ZMod 2}
    (hev : ∀ env : BaseRef n → ZMod 2, w.evalEnv env = c) :
    w = .const c := by
  cases w with
  | const b =>
      have h0 := hev (fun _ => 0)
      dsimp [Wire.evalEnv] at h0
      rw [h0]
  | lit src neg =>
      exfalso
      have h0 := hev (fun _ => 0)
      have h1 := hev (fun _ => 1)
      dsimp [Wire.evalEnv] at h0 h1
      have h01 : (0 : ZMod 2) + neg = 1 + neg := h0.trans h1.symm
      have hz : (0 : ZMod 2) = 1 := add_right_cancel h01
      exact absurd hz (by decide)

lemma wire_eq_lit_of_evalEnv {n : ℕ} {w : Wire n} {r₀ : BaseRef n} {d : ZMod 2}
    (hev : ∀ env : BaseRef n → ZMod 2, w.evalEnv env = env r₀ + d) :
    w = .lit r₀ d := by
  cases w with
  | const b =>
      exfalso
      have h0 := hev (fun _ => 0)
      have h1 := hev (fun _ => 1)
      dsimp [Wire.evalEnv] at h0 h1
      have h01 : (0 : ZMod 2) + d = 1 + d := h0.symm.trans h1
      have hz : (0 : ZMod 2) = 1 := add_right_cancel h01
      exact absurd hz (by decide)
  | lit src neg =>
      have h0 := hev (fun _ => 0)
      dsimp [Wire.evalEnv] at h0
      rw [zero_add, zero_add] at h0
      subst h0
      by_cases hsr : src = r₀
      · rw [hsr]
      · exfalso
        have hdiff := hev (fun r => if r = r₀ then 1 else 0)
        dsimp [Wire.evalEnv] at hdiff
        simp [hsr] at hdiff

lemma wire_reads_var_unique {n : ℕ} {w : Wire n} {v₁ v₂ : Fin n}
    (h1 : 1 ≤ w.reads (.var v₁)) (h2 : 1 ≤ w.reads (.var v₂)) :
    v₁ = v₂ := by
  cases w with
  | const _ => simp [Wire.reads] at h1
  | lit src _ =>
      cases src with
      | gate _ => simp [Wire.reads] at h1
      | var u =>
          dsimp [Wire.reads] at h1 h2
          by_cases hu1 : BaseRef.var u = BaseRef.var v₁
          · injection hu1 with hu1'
            by_cases hu2 : BaseRef.var u = BaseRef.var v₂
            · injection hu2 with hu2'
              exact hu1'.symm.trans hu2'
            · simp [hu2] at h2
          · simp [hu1] at h1

/-- Find the bottom-most gate in `gs` (`[top, ..., bottom]`) whose `id` belongs to `K`. -/
def bottomGateInSet? {n : ℕ} (K : Finset ℕ) : List (GateNode n) → Option (GateNode n)
  | [] => none
  | g :: rest =>
      match bottomGateInSet? K rest with
      | some e => some e
      | none => if g.id ∈ K then some g else none

lemma bottomGateInSet?_none_iff {n : ℕ} (K : Finset ℕ) :
    ∀ (gs : List (GateNode n)),
      bottomGateInSet? K gs = none ↔ ∀ g ∈ gs, g.id ∉ K
  | [] => by simp [bottomGateInSet?]
  | g :: rest => by
      simp only [bottomGateInSet?]
      cases hb : bottomGateInSet? K rest with
      | some e =>
          simp only [reduceCtorEq, false_iff]
          intro hall
          have hnone := (bottomGateInSet?_none_iff K rest).mpr fun h hh =>
            hall h (List.mem_cons_of_mem _ hh)
          rw [hb] at hnone
          cases hnone
      | none =>
          have hrest := (bottomGateInSet?_none_iff K rest).mp hb
          by_cases hgk : g.id ∈ K
          · rw [ite_pos_eq hgk]
            simp only [reduceCtorEq, false_iff]
            intro hall
            exact hall g (List.mem_cons_self ..) hgk
          · rw [ite_neg_eq hgk]
            simp only [true_iff]
            intro h hh
            rcases List.mem_cons.mp hh with rfl | hr
            · exact hgk
            · exact hrest h hr

lemma bottomGateInSet?_some_props {n : ℕ} {K : Finset ℕ} {gs : List (GateNode n)}
    (hwf : GatesWF gs) {e : GateNode n} (hb : bottomGateInSet? K gs = some e) :
    e ∈ gs ∧ e.id ∈ K ∧
    ∃ rest_e : List (GateNode n),
      findGateSuffix e.id gs = some (e, rest_e) ∧
      ∀ h ∈ rest_e, h.id ∉ K := by
  induction gs with
  | nil => simp [bottomGateInSet?] at hb
  | cons g rest ih =>
      obtain ⟨hg_not, _, hwf_rest⟩ := hwf
      simp only [bottomGateInSet?] at hb
      cases hbr : bottomGateInSet? K rest with
      | some e' =>
          rw [hbr] at hb
          simp only [Option.some.injEq] at hb
          subst hb
          obtain ⟨he_mem, he_K, rest_e, hfe, hno⟩ := ih hwf_rest hbr
          have hne_id : g.id ≠ e'.id := fun hc =>
            hg_not (hc ▸ mem_gateIds_iff.mpr ⟨e', he_mem, rfl⟩)
          refine ⟨List.mem_cons_of_mem _ he_mem, he_K, rest_e, ?_, hno⟩
          simp only [findGateSuffix, ite_neg_eq hne_id, hfe]
      | none =>
          rw [hbr] at hb
          by_cases hgk : g.id ∈ K
          · rw [ite_pos_eq hgk] at hb
            simp only [Option.some.injEq] at hb
            subst hb
            refine ⟨List.mem_cons_self .., hgk, rest, ?_,
              (bottomGateInSet?_none_iff K rest).mp hbr⟩
            simp [findGateSuffix]
          · rw [ite_neg_eq hgk] at hb
            cases hb

lemma mem_foldGateList_of_ne {n : ℕ} {targetId : ℕ} (w : Wire n)
    {gs : List (GateNode n)} (hwf : GatesWF gs)
    {g : GateNode n} (hg : g ∈ gs) (hne : g.id ≠ targetId) :
    g.substGate targetId w ∈ foldGateList targetId w gs := by
  induction gs with
  | nil => nomatch hg
  | cons h rest ih =>
      obtain ⟨hh_not, _, hwf_rest⟩ := hwf
      simp only [foldGateList]
      rcases List.mem_cons.mp hg with rfl | hrest
      · rw [ite_neg_eq hne]
        exact List.mem_cons_self ..
      · by_cases hh : h.id = targetId
        · rw [ite_pos_eq hh]
          have hval := B2Dag.inputsValid_of_mem_wf hwf_rest hrest
          rw [GateNode.substGate_eq_self_of_valid (hh ▸ hh_not) w hval]
          exact hrest
        · rw [ite_neg_eq hh]
          exact List.mem_cons_of_mem _ (ih hwf_rest hrest)

lemma mem_foldGateList_inv {n : ℕ} {targetId : ℕ} {w : Wire n}
    {gs : List (GateNode n)} (hwf : GatesWF gs) {g' : GateNode n}
    (hmem : g' ∈ foldGateList targetId w gs) :
    ∃ g ∈ gs, g.id ≠ targetId ∧ g' = g.substGate targetId w := by
  induction gs with
  | nil => simp [foldGateList] at hmem
  | cons h rest ih =>
      obtain ⟨hh_not, _, hwf_rest⟩ := hwf
      simp only [foldGateList] at hmem
      by_cases hh : h.id = targetId
      · rw [ite_pos_eq hh] at hmem
        have hval := B2Dag.inputsValid_of_mem_wf hwf_rest hmem
        have hne : g'.id ≠ targetId := fun hc =>
          (hh ▸ hh_not) (hc ▸ mem_gateIds_iff.mpr ⟨g', hmem, rfl⟩)
        exact ⟨g', List.mem_cons_of_mem _ hmem, hne,
          (GateNode.substGate_eq_self_of_valid (hh ▸ hh_not) w hval).symm⟩
      · rw [ite_neg_eq hh] at hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact ⟨h, List.mem_cons_self .., hh, rfl⟩
        · obtain ⟨g, hg_mem, hg_ne, hgeq⟩ := ih hwf_rest hrest
          exact ⟨g, List.mem_cons_of_mem _ hg_mem, hg_ne, hgeq⟩

/-- Iterative bottom-up constant-input gate folder with explicit fuel. -/
noncomputable def foldConstSetAux {n : ℕ} : ℕ → Finset ℕ → B2Dag n → B2Dag n
  | 0, _, D => D
  | fuel + 1, K, D =>
      match bottomGateInSet? K D.gates with
      | none => D
      | some e =>
          foldConstSetAux fuel (K.erase e.id) (D.foldGate e.id (collapseConstWire e))

/-- Fold all gates with IDs in `K` (each having at least one `.const` wire) in bottom-up order. -/
noncomputable def foldConstSet {n : ℕ} (K : Finset ℕ) (D : B2Dag n) : B2Dag n :=
  foldConstSetAux K.card K D

/-- Variable-safety invariant preserved across bottom-up steps of `foldConstSet`:
`D.varDeg v = 0`, or `D.varDeg v = 1` with no non-exclusive gate in `K` collapsing onto `.var v`. -/
def SafeLeOne {n : ℕ} (K : Finset ℕ) (D : B2Dag n) (v : Fin n) : Prop :=
  D.varDeg v = 0 ∨
  (D.varDeg v = 1 ∧
    ∀ g ∈ D.gates, g.id ∈ K → 1 ≤ (collapseConstWire g).reads (.var v) →
      D.isExclGate g.id = true)

/-- Subset of gates in `K` that are non-exclusive (`isExclGate = false`) and collapse onto a
1-variable of `D`. -/
noncomputable def unsafeConstGates {n : ℕ} (K : Finset ℕ) (D : B2Dag n) : Finset ℕ :=
  K.filter fun gid =>
    ¬ (D.isExclGate gid = true) ∧
    ∃ g ∈ D.gates, g.id = gid ∧
      ∃ v : Fin n, D.varDeg v = 1 ∧ 1 ≤ (collapseConstWire g).reads (.var v)

lemma unsafeConstGates_subset {n : ℕ} (K : Finset ℕ) (D : B2Dag n) :
    unsafeConstGates K D ⊆ K :=
  Finset.filter_subset _ _

private lemma foldConstSetAux_spec {n : ℕ} :
    ∀ (fuel : ℕ) (K : Finset ℕ) (D : B2Dag n),
      D.WF →
      K.card = fuel →
      K ⊆ gateIds D.gates →
      (∀ g ∈ D.gates, g.id ∈ K → hasConstInput g) →
      (∀ g ∈ D.gates, g.id ∈ K → D.isExclGate g.id = true →
        ∀ z ∈ D.gates, z.id ∈ K → z.reads (.gate g.id) = 0) →
      let D' := foldConstSetAux fuel K D
      D'.WF ∧
      (∀ x : Fin n → ZMod 2, D'.eval x = D.eval x) ∧
      D'.usedVars ⊆ D.usedVars ∧
      D'.gates.length + K.card = D.gates.length ∧
      (∀ v : Fin n, D.varDeg v = 0 → D'.varDeg v = 0) ∧
      (∀ v : Fin n, SafeLeOne K D v → D'.varDeg v ≤ 1) ∧
      (∀ u : Fin n, D.varDeg u = 1 →
        (∃ g ∈ D.gates, g.id ∈ K ∧ 1 ≤ g.reads (.var u) ∧
          (collapseConstWire g).reads (.var u) = 0) →
        D'.varDeg u = 0)
  | 0, K, D, hWF, hcard, _, _, _ => by
      have hK : K = ∅ := Finset.card_eq_zero.mp hcard
      subst hK
      dsimp [foldConstSetAux]
      refine ⟨hWF, fun _ => rfl, Finset.Subset.refl _, by simp, fun _ h => h, ?_, ?_⟩
      · intro v hv
        rcases hv with h0 | ⟨h1, _⟩ <;> omega
      · intro u _ ⟨g, _, hmem, _⟩
        simp at hmem
  | fuel + 1, K, D, hWF, hcard, hsub, hconst, hnoChain => by
      have hne_K : K.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨gid₀, hgid₀⟩ := hne_K
      obtain ⟨g₀, hg₀_mem, hg₀_id⟩ := mem_gateIds_iff.mp (hsub hgid₀)
      cases hb : bottomGateInSet? K D.gates with
      | none =>
          exfalso
          exact (bottomGateInSet?_none_iff K D.gates).mp hb g₀ hg₀_mem (hg₀_id ▸ hgid₀)
      | some e =>
          obtain ⟨he_mem, he_K, rest_e, hfe, hno_rest⟩ := bottomGateInSet?_some_props hWF.1 hb
          obtain ⟨_, _, _, hval_e, _, _, _⟩ := findGateSuffix_some_props hWF.1 hfe
          have hce : hasConstInput e := hconst e he_mem he_K
          obtain ⟨hev_e, hval_we, hreads_we⟩ := collapseConstWire_spec hce
          let w_e := collapseConstWire e
          let D₁ := D.foldGate e.id w_e
          let K₁ := K.erase e.id
          have hw_valid : w_e.Valid (gateIds rest_e) := hval_we hval_e
          have hWF₁ : D₁.WF := D.foldGate_wf hWF hfe hw_valid
          have heval₁ : ∀ x : Fin n → ZMod 2, D₁.eval x = D.eval x :=
            D.foldGate_eval hWF hfe hw_valid fun x => (hev_e (B2Dag.evalBase x rest_e)).symm
          have hused₁ : D₁.usedVars ⊆ D.usedVars :=
            D.foldGate_usedVars_subset hWF hfe fun v hv => hreads_we (.var v) hv
          have hlen₁ : D₁.gates.length + 1 = D.gates.length :=
            D.foldGate_gates_length hWF w_e hfe
          have hcard_erase : K₁.card + 1 = K.card := Finset.card_erase_add_one he_K
          have hcard₁ : K₁.card = fuel := by omega
          have hsub₁ : K₁ ⊆ gateIds D₁.gates := by
            change K.erase e.id ⊆ gateIds (foldGateList e.id w_e D.gates)
            rw [gateIds_foldGateList e.id w_e hWF.1]
            exact Finset.erase_subset_erase e.id hsub
          have hconst₁ : ∀ g₁ ∈ D₁.gates, g₁.id ∈ K₁ → hasConstInput g₁ := by
            intro g₁ hg₁ hK₁
            obtain ⟨g, hg_mem, _, rfl⟩ := mem_foldGateList_inv hWF.1 hg₁
            have hgK : g.id ∈ K := Finset.mem_of_mem_erase hK₁
            exact hasConstInput_substGate e.id w_e (hconst g hg_mem hgK)
          have hnot_rest_e : ∀ gid ∈ K₁, gid ∉ gateIds rest_e := by
            intro gid hgid hmem_id
            obtain ⟨h, hh_mem, rfl⟩ := mem_gateIds_iff.mp hmem_id
            exact hno_rest h hh_mem (Finset.mem_of_mem_erase hgid)
          have he_reads_K₁_zero : ∀ gid ∈ K₁,
              e.reads (.gate gid) = 0 ∧ w_e.reads (.gate gid) = 0 := by
            intro gid hgid
            have hnot := hnot_rest_e gid hgid
            exact ⟨GateNode.reads_gate_zero_of_valid hnot hval_e,
              Wire.reads_gate_zero_of_valid hnot hw_valid⟩
          have hexcl_eq : ∀ gid ∈ K₁, D₁.isExclGate gid = D.isExclGate gid := by
            intro gid hgid
            have hne_gid : (BaseRef.gate gid : BaseRef n) ≠ .gate e.id := by
              intro hc
              injection hc with hc'
              exact (Finset.mem_erase.mp hgid).1 hc'
            obtain ⟨her0, hwr0⟩ := he_reads_K₁_zero gid hgid
            have houtdeg_eq : D₁.outdeg (.gate gid) = D.outdeg (.gate gid) := by
              have ho := D.foldGate_outdeg hWF w_e hfe hne_gid
              rw [her0, hwr0, Nat.mul_zero, add_zero, add_zero] at ho
              exact ho
            have hout_eq : D₁.out.reads (.gate gid) = D.out.reads (.gate gid) := by
              dsimp [D₁, B2Dag.foldGate]
              rw [Wire.reads_substGate e.id w_e D.out hne_gid, hwr0, Nat.mul_zero, add_zero]
            simp only [B2Dag.isExclGate, hout_eq, houtdeg_eq]
          have hnoChain₁ : ∀ g₁ ∈ D₁.gates, g₁.id ∈ K₁ → D₁.isExclGate g₁.id = true →
              ∀ z₁ ∈ D₁.gates, z₁.id ∈ K₁ → z₁.reads (.gate g₁.id) = 0 := by
            intro g₁ hg₁ hg₁K hex₁ z₁ hz₁ hz₁K
            obtain ⟨g, hg_mem, _, rfl⟩ := mem_foldGateList_inv hWF.1 hg₁
            obtain ⟨z, hz_mem, _, rfl⟩ := mem_foldGateList_inv hWF.1 hz₁
            have hgid : (g.substGate e.id w_e).id = g.id := rfl
            have hzid : (z.substGate e.id w_e).id = z.id := rfl
            rw [hgid] at hg₁K hex₁ ⊢
            rw [hzid] at hz₁K
            have hexD : D.isExclGate g.id = true := by rwa [← hexcl_eq g.id hg₁K]
            have hne_ge : (BaseRef.gate g.id : BaseRef n) ≠ .gate e.id := by
              intro hc; injection hc with hc'
              exact (Finset.mem_erase.mp hg₁K).1 hc'
            rw [GateNode.reads_substGate z e.id w_e hne_ge,
              hnoChain g hg_mem (Finset.mem_of_mem_erase hg₁K) hexD z hz_mem
                (Finset.mem_of_mem_erase hz₁K),
              (he_reads_K₁_zero g.id hg₁K).2, Nat.mul_zero]
          have hdeg_step : ∀ v : Fin n,
              D₁.varDeg v + e.reads (.var v) =
                D.varDeg v + D.outdeg (.gate e.id) * w_e.reads (.var v) := by
            intro v
            exact D.foldGate_outdeg hWF w_e hfe (by intro hc; cases hc)
          have hzero₁ : ∀ v : Fin n, D.varDeg v = 0 → D₁.varDeg v = 0 := by
            intro v hv0
            have her : e.reads (.var v) = 0 := by
              have hle : e.reads (.var v) ≤ D.varDeg v :=
                List.le_sum_of_mem (List.mem_map_of_mem he_mem)
              omega
            have hwr : w_e.reads (.var v) = 0 := by
              by_contra hne
              have h1 : 1 ≤ e.reads (.var v) := hreads_we (.var v) (Nat.pos_of_ne_zero hne)
              omega
            have hd := hdeg_step v
            rw [her, hwr, Nat.mul_zero, add_zero, add_zero] at hd
            exact hd.trans hv0
          have hsafe₁ : ∀ v : Fin n, SafeLeOne K D v → SafeLeOne K₁ D₁ v := by
            intro v hv
            rcases hv with hv0 | ⟨hv1, hall⟩
            · exact Or.inl (hzero₁ v hv0)
            · by_cases her : 1 ≤ e.reads (.var v)
              · have he1 : e.reads (.var v) = 1 := by
                  have hle : e.reads (.var v) ≤ D.varDeg v :=
                    List.le_sum_of_mem (List.mem_map_of_mem he_mem)
                  omega
                by_cases hwr : 1 ≤ w_e.reads (.var v)
                · have hw1 : w_e.reads (.var v) = 1 := by
                    have hle := Wire.reads_le_one (.var v) w_e
                    omega
                  have hex_e : D.isExclGate e.id = true := hall e he_mem he_K hwr
                  have hout1 : D.outdeg (.gate e.id) = 1 := by
                    have hp : D.out.reads (.gate e.id) = 0 ∧ D.outdeg (.gate e.id) = 1 := by
                      simpa [B2Dag.isExclGate] using hex_e
                    exact hp.2
                  have hd1 : D₁.varDeg v = 1 := by
                    have hd := hdeg_step v
                    rw [he1, hout1, hw1, hv1] at hd
                    omega
                  refine Or.inr ⟨hd1, ?_⟩
                  intro g₁ hg₁ hg₁K hwg₁
                  exfalso
                  obtain ⟨g, hg_mem, hg_ne, rfl⟩ := mem_foldGateList_inv hWF.1 hg₁
                  have hcg₁ := hasConstInput_substGate e.id w_e
                    (hconst g hg_mem (Finset.mem_of_mem_erase hg₁K))
                  have hrg₁ : 1 ≤ (g.substGate e.id w_e).reads (.var v) :=
                    (collapseConstWire_spec hcg₁).2.2 (.var v) hwg₁
                  rw [GateNode.reads_substGate g e.id w_e (by intro hc; cases hc)] at hrg₁
                  have hze : g.reads (.gate e.id) = 0 :=
                    hnoChain e he_mem he_K hex_e g hg_mem (Finset.mem_of_mem_erase hg₁K)
                  rw [hze, zero_mul, add_zero] at hrg₁
                  -- Both `e` and `g` (`g.id ≠ e.id`) are in `D.gates` with `reads (.var v) ≥ 1`,
                  -- contradicting `D.varDeg v = 1`!
                  obtain ⟨pref_e, hsplit_e⟩ := B2Dag.eq_append_cons_of_findGateSuffix hfe
                  have hsum_gt : 2 ≤ D.varDeg v := by
                    dsimp [B2Dag.varDeg, B2Dag.outdeg]
                    rw [hsplit_e, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
                    have hg_other : g ∈ pref_e ∨ g ∈ rest_e := by
                      rw [hsplit_e] at hg_mem
                      rcases List.mem_append.mp hg_mem with hp | hcr
                      · exact Or.inl hp
                      · rcases List.mem_cons.mp hcr with rfl | hr
                        · exact False.elim (hg_ne rfl)
                        · exact Or.inr hr
                    rcases hg_other with hp | hr
                    · have hle_p : g.reads (.var v) ≤ (pref_e.map (GateNode.reads (.var v))).sum :=
                        List.le_sum_of_mem (List.mem_map_of_mem hp)
                      omega
                    · have hle_r : g.reads (.var v) ≤ (rest_e.map (GateNode.reads (.var v))).sum :=
                        List.le_sum_of_mem (List.mem_map_of_mem hr)
                      omega
                  omega
                · have hw0 : w_e.reads (.var v) = 0 := by omega
                  have hd0 : D₁.varDeg v = 0 := by
                    have hd := hdeg_step v
                    rw [he1, hw0, Nat.mul_zero, add_zero, hv1] at hd
                    omega
                  exact Or.inl hd0
              · have he0 : e.reads (.var v) = 0 := by omega
                have hw0 : w_e.reads (.var v) = 0 := by
                  by_contra hne
                  exact her (hreads_we (.var v) (Nat.pos_of_ne_zero hne))
                have hd1 : D₁.varDeg v = 1 := by
                  have hd := hdeg_step v
                  rw [he0, hw0, Nat.mul_zero, add_zero, add_zero] at hd
                  exact hd.trans hv1
                refine Or.inr ⟨hd1, ?_⟩
                intro g₁ hg₁ hg₁K hwg₁
                obtain ⟨g, hg_mem, _, rfl⟩ := mem_foldGateList_inv hWF.1 hg₁
                have hgK : g.id ∈ K := Finset.mem_of_mem_erase hg₁K
                have hcg : hasConstInput g := hconst g hg_mem hgK
                have hcg₁ := hasConstInput_substGate e.id w_e hcg
                have hrg₁ : 1 ≤ (g.substGate e.id w_e).reads (.var v) :=
                  (collapseConstWire_spec hcg₁).2.2 (.var v) hwg₁
                rw [GateNode.reads_substGate g e.id w_e (by intro hc; cases hc),
                  hw0, Nat.mul_zero, add_zero] at hrg₁
                have hself := substGate_eq_self_of_hasConstInput_reads_var hcg hrg₁ e.id w_e
                rw [hself] at hwg₁ hg₁K ⊢
                rw [hexcl_eq g.id hg₁K]
                exact hall g hg_mem hgK hwg₁
          have ih := foldConstSetAux_spec fuel K₁ D₁ hWF₁ hcard₁ hsub₁ hconst₁ hnoChain₁
          simp only [foldConstSetAux, hb]
          refine ⟨ih.1, fun x => (ih.2.1 x).trans (heval₁ x),
            Finset.Subset.trans ih.2.2.1 hused₁, ?_,
            fun v hv0 => ih.2.2.2.2.1 v (hzero₁ v hv0),
            fun v hv => ih.2.2.2.2.2.1 v (hsafe₁ v hv), ?_⟩
          · change (foldConstSetAux fuel K₁ D₁).gates.length + K.card = D.gates.length
            have hl := ih.2.2.2.1
            omega
          · intro u hu1 ⟨g, hg_mem, hgK, hgu, hwgu⟩
            by_cases hge : g.id = e.id
            · have hgeq : g = e := eq_of_mem_of_id_eq hWF.1 hg_mem he_mem hge
              subst hgeq
              have he1 : g.reads (.var u) = 1 := by
                have hle : g.reads (.var u) ≤ D.varDeg u :=
                  List.le_sum_of_mem (List.mem_map_of_mem hg_mem)
                omega
              have hd0 : D₁.varDeg u = 0 := by
                have hd := hdeg_step u
                change D₁.varDeg u + g.reads (.var u) =
                  D.varDeg u + D.outdeg (.gate g.id) * (collapseConstWire g).reads (.var u) at hd
                rw [he1, hwgu, Nat.mul_zero, add_zero, hu1] at hd
                omega
              exact ih.2.2.2.2.1 u hd0
            · have hgK₁ : g.id ∈ K₁ := Finset.mem_erase.mpr ⟨hge, hgK⟩
              -- Since `D.varDeg u = 1` and `g ≠ e` has `1 ≤ g.reads (.var u)`, `e.reads (.var u) = 0`!
              have he0 : e.reads (.var u) = 0 := by
                by_contra hpos
                obtain ⟨pref_e, hsplit_e⟩ := B2Dag.eq_append_cons_of_findGateSuffix hfe
                have hsum_gt : 2 ≤ D.varDeg u := by
                  dsimp [B2Dag.varDeg, B2Dag.outdeg]
                  rw [hsplit_e, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
                  have hg_other : g ∈ pref_e ∨ g ∈ rest_e := by
                    rw [hsplit_e] at hg_mem
                    rcases List.mem_append.mp hg_mem with hp | hcr
                    · exact Or.inl hp
                    · rcases List.mem_cons.mp hcr with rfl | hr
                      · exact False.elim (hge rfl)
                      · exact Or.inr hr
                  rcases hg_other with hp | hr
                  · have hle_p : g.reads (.var u) ≤ (pref_e.map (GateNode.reads (.var u))).sum :=
                      List.le_sum_of_mem (List.mem_map_of_mem hp)
                    omega
                  · have hle_r : g.reads (.var u) ≤ (rest_e.map (GateNode.reads (.var u))).sum :=
                      List.le_sum_of_mem (List.mem_map_of_mem hr)
                    omega
                omega
              have hw0 : w_e.reads (.var u) = 0 := by
                by_contra hne
                have h1 := hreads_we (.var u) (Nat.pos_of_ne_zero hne)
                omega
              have hd1 : D₁.varDeg u = 1 := by
                have hd := hdeg_step u
                rw [he0, hw0, Nat.mul_zero, add_zero, add_zero] at hd
                exact hd.trans hu1
              have hcg : hasConstInput g := hconst g hg_mem hgK
              have hself := substGate_eq_self_of_hasConstInput_reads_var hcg hgu e.id w_e
              have hg_in_D₁ : g ∈ D₁.gates := by
                have hm := mem_foldGateList_of_ne w_e hWF.1 hg_mem hge
                rwa [hself] at hm
              exact ih.2.2.2.2.2.2 u hd1 ⟨g, hg_in_D₁, hgK₁, hgu, hwgu⟩

/-- Master structural and quantitative theorem for `foldConstSet K D`. -/
theorem foldConstSet_spec {n : ℕ} (K : Finset ℕ) (D : B2Dag n)
    (hWF : D.WF)
    (hsub : K ⊆ gateIds D.gates)
    (hconst : ∀ g ∈ D.gates, g.id ∈ K → hasConstInput g)
    (hnoChain : ∀ g ∈ D.gates, g.id ∈ K → D.isExclGate g.id = true →
      ∀ z ∈ D.gates, z.id ∈ K → z.reads (.gate g.id) = 0) :
    let D' := foldConstSet K D
    D'.WF ∧
    (∀ x : Fin n → ZMod 2, D'.eval x = D.eval x) ∧
    D'.usedVars ⊆ D.usedVars ∧
    D'.gates.length + K.card = D.gates.length ∧
    (∀ v : Fin n, D.varDeg v = 0 → D'.varDeg v = 0) ∧
    (∀ v : Fin n, SafeLeOne K D v → D'.varDeg v ≤ 1) ∧
    (∀ u : Fin n, D.varDeg u = 1 →
      (∃ g ∈ D.gates, g.id ∈ K ∧ 1 ≤ g.reads (.var u) ∧
        (collapseConstWire g).reads (.var u) = 0) →
      D'.varDeg u = 0) :=
  foldConstSetAux_spec K.card K D hWF rfl hsub hconst hnoChain

/-- Finset of 1-variables of `D` that are not protected by `SafeLeOne K D`. -/
noncomputable def unsafeOneVars {n : ℕ} (K : Finset ℕ) (D : B2Dag n) : Finset (Fin n) :=
  Finset.univ.filter fun v =>
    D.varDeg v = 1 ∧
    ∃ g ∈ D.gates, g.id ∈ K ∧ ¬ (D.isExclGate g.id = true) ∧
      1 ≤ (collapseConstWire g).reads (.var v)

lemma card_unsafeOneVars_le_unsafeConstGates {n : ℕ} (K : Finset ℕ) (D : B2Dag n)
    (hWF : D.WF) :
    (unsafeOneVars K D).card ≤ (unsafeConstGates K D).card := by
  have hex_gid : ∀ v ∈ unsafeOneVars K D,
      ∃ gid ∈ unsafeConstGates K D,
        ∃ g ∈ D.gates, g.id = gid ∧ 1 ≤ (collapseConstWire g).reads (.var v) := by
    intro v hv
    simp only [unsafeOneVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hv1, g, hg_mem, hgK, hnot_ex, hwg⟩ := hv
    refine ⟨g.id, ?_, g, hg_mem, rfl, hwg⟩
    simp only [unsafeConstGates, Finset.mem_filter]
    exact ⟨hgK, hnot_ex, g, hg_mem, rfl, v, hv1, hwg⟩
  let f : Fin n → ℕ := fun v =>
    if hv : v ∈ unsafeOneVars K D then (hex_gid v hv).choose else 0
  refine Finset.card_le_card_of_injOn f (fun v hv => ?_) (fun v₁ hv₁ v₂ hv₂ hfeq => ?_)
  · have hv' : v ∈ unsafeOneVars K D := hv
    dsimp [f]
    rw [dite_pos_eq hv']
    exact (hex_gid v hv').choose_spec.1
  · have hv₁' : v₁ ∈ unsafeOneVars K D := hv₁
    have hv₂' : v₂ ∈ unsafeOneVars K D := hv₂
    dsimp [f] at hfeq
    rw [dite_pos_eq hv₁', dite_pos_eq hv₂'] at hfeq
    obtain ⟨_, g₁, hg₁_mem, hg₁_id, hwg₁⟩ := (hex_gid v₁ hv₁').choose_spec
    obtain ⟨_, g₂, hg₂_mem, hg₂_id, hwg₂⟩ := (hex_gid v₂ hv₂').choose_spec
    have hg_eq : g₁ = g₂ :=
      eq_of_mem_of_id_eq hWF.1 hg₁_mem hg₂_mem (hg₁_id.trans (hfeq.trans hg₂_id.symm))
    subst hg_eq
    exact wire_reads_var_unique hwg₁ hwg₂

lemma pointwise_varWeight_drop_of_foldConstSet {n : ℕ} (K : Finset ℕ) (D : B2Dag n)
    (hWF : D.WF)
    (hsub : K ⊆ gateIds D.gates)
    (hconst : ∀ g ∈ D.gates, g.id ∈ K → hasConstInput g)
    (hnoChain : ∀ g ∈ D.gates, g.id ∈ K → D.isExclGate g.id = true →
      ∀ z ∈ D.gates, z.id ∈ K → z.reads (.gate g.id) = 0)
    (v : Fin n) :
    (if v ∈ unsafeOneVars K D then -(1 : ℝ) / 5 else 0) ≤
      B2Dag.varWeight (D.varDeg v) - B2Dag.varWeight ((foldConstSet K D).varDeg v) := by
  have hsp := foldConstSet_spec K D hWF hsub hconst hnoChain
  by_cases huns : v ∈ unsafeOneVars K D
  · rw [ite_pos_eq huns]
    have hv1 : D.varDeg v = 1 := by
      simp only [unsafeOneVars, Finset.mem_filter, Finset.mem_univ, true_and] at huns
      exact huns.1
    exact B2Dag.varWeight_pos_drop_ge (by omega)
  · rw [ite_neg_eq huns]
    by_cases hd0 : D.varDeg v = 0
    · have hd0' := hsp.2.2.2.2.1 v hd0
      rw [hd0, hd0']
      norm_num
    · by_cases hd1 : D.varDeg v = 1
      · have hsafe : SafeLeOne K D v := by
          refine Or.inr ⟨hd1, ?_⟩
          intro g hg_mem hgK hwg
          by_contra hnot_ex
          refine huns ?_
          simp only [unsafeOneVars, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hd1, g, hg_mem, hgK, hnot_ex, hwg⟩
        have hle1 := hsp.2.2.2.2.2.1 v hsafe
        have hmono := B2Dag.varWeight_mono hle1
        rw [hd1]
        linarith
      · have hd2 : 2 ≤ D.varDeg v := by omega
        have hw6 : B2Dag.varWeight (D.varDeg v) = 6 := by
          have heq := B2Dag.varWeight_two_le_same hd2 (le_refl 2)
          simpa [B2Dag.varWeight] using heq
        have hw_le6 : B2Dag.varWeight ((foldConstSet K D).varDeg v) ≤ 6 := by
          cases hd' : (foldConstSet K D).varDeg v with
          | zero => simp [B2Dag.varWeight]
          | succ m =>
              cases m with
              | zero => simp [B2Dag.varWeight]; norm_num
              | succ _ => simp [B2Dag.varWeight]
        linarith

/-- Total `varWeight` sum drop across `foldConstSet K D`: at most `(1 / 5) * |unsafeConstGates|`
is lost across all `n` input variables. -/
theorem foldConstSet_weight_drop {n : ℕ} (K : Finset ℕ) (D : B2Dag n)
    (hWF : D.WF)
    (hsub : K ⊆ gateIds D.gates)
    (hconst : ∀ g ∈ D.gates, g.id ∈ K → hasConstInput g)
    (hnoChain : ∀ g ∈ D.gates, g.id ∈ K → D.isExclGate g.id = true →
      ∀ z ∈ D.gates, z.id ∈ K → z.reads (.gate g.id) = 0) :
    -(1 : ℝ) / 5 * ((unsafeConstGates K D).card : ℝ) ≤
      (Finset.univ.sum fun v => B2Dag.varWeight (D.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight ((foldConstSet K D).varDeg v)) := by
  rw [← Finset.sum_sub_distrib]
  have hsum := Finset.sum_le_sum fun (v : Fin n) (_ : v ∈ Finset.univ) =>
    pointwise_varWeight_drop_of_foldConstSet K D hWF hsub hconst hnoChain v
  have hlhs :
      (Finset.univ.sum fun v : Fin n => if v ∈ unsafeOneVars K D then -(1 : ℝ) / 5 else 0) =
        -(1 : ℝ) / 5 * ((unsafeOneVars K D).card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : ((unsafeOneVars K D).card : ℝ) ≤ ((unsafeConstGates K D).card : ℝ) :=
    Nat.cast_le.mpr (card_unsafeOneVars_le_unsafeConstGates K D hWF)
  linarith

/-- Refined `varWeight` sum drop across `foldConstSet K D` when in addition some 1-variable `u`
of `D` is disconnected by a constant-collapsing gate in `K` (`+29 / 5` bonus!). -/
theorem foldConstSet_weight_drop_with_disconnect {n : ℕ} (K : Finset ℕ) (D : B2Dag n)
    (hWF : D.WF)
    (hsub : K ⊆ gateIds D.gates)
    (hconst : ∀ g ∈ D.gates, g.id ∈ K → hasConstInput g)
    (hnoChain : ∀ g ∈ D.gates, g.id ∈ K → D.isExclGate g.id = true →
      ∀ z ∈ D.gates, z.id ∈ K → z.reads (.gate g.id) = 0)
    {u : Fin n} (hu1 : D.varDeg u = 1)
    (hdisc : ∃ g ∈ D.gates, g.id ∈ K ∧ 1 ≤ g.reads (.var u) ∧
      (collapseConstWire g).reads (.var u) = 0) :
    (29 : ℝ) / 5 - (1 : ℝ) / 5 * ((unsafeConstGates K D).card : ℝ) ≤
      (Finset.univ.sum fun v => B2Dag.varWeight (D.varDeg v)) -
        (Finset.univ.sum fun v => B2Dag.varWeight ((foldConstSet K D).varDeg v)) := by
  have hsp := foldConstSet_spec K D hWF hsub hconst hnoChain
  have hu0 : (foldConstSet K D).varDeg u = 0 := hsp.2.2.2.2.2.2 u hu1 hdisc
  have hu_not_uns : u ∉ unsafeOneVars K D := by
    intro hmem
    simp only [unsafeOneVars, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨_, g₂, hg₂_mem, _, _, hwg₂⟩ := hmem
    obtain ⟨g₁, hg₁_mem, _, hrg₁, hwg₁⟩ := hdisc
    have hrg₂ : 1 ≤ g₂.reads (.var u) :=
      (collapseConstWire_spec (hconst g₂ hg₂_mem ‹_›)).2.2 (.var u) hwg₂
    -- Since `D.varDeg u = 1`, `g₁ = g₂`!
    have hge : g₁ = g₂ := by
      by_contra hne
      have hne_id : g₁.id ≠ g₂.id := fun hid =>
        hne (eq_of_mem_of_id_eq hWF.1 hg₁_mem hg₂_mem hid)
      obtain ⟨rest₁, hf₁⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hg₁_mem
      obtain ⟨pref₁, hsplit₁⟩ := B2Dag.eq_append_cons_of_findGateSuffix hf₁
      have h2 : 2 ≤ D.varDeg u := by
        dsimp [B2Dag.varDeg, B2Dag.outdeg]
        rw [hsplit₁, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have hother : g₂ ∈ pref₁ ∨ g₂ ∈ rest₁ := by
          rw [hsplit₁] at hg₂_mem
          rcases List.mem_append.mp hg₂_mem with hp | hcr
          · exact Or.inl hp
          · rcases List.mem_cons.mp hcr with rfl | hr
            · exact False.elim (hne rfl)
            · exact Or.inr hr
        rcases hother with hp | hr
        · have hle_p : g₂.reads (.var u) ≤ (pref₁.map (GateNode.reads (.var u))).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hp)
          omega
        · have hle_r : g₂.reads (.var u) ≤ (rest₁.map (GateNode.reads (.var u))).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hr)
          omega
      omega
    subst hge
    omega
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  have hu_term :
      B2Dag.varWeight (D.varDeg u) - B2Dag.varWeight ((foldConstSet K D).varDeg u) =
        (29 : ℝ) / 5 := by
    rw [hu1, hu0]
    simp [B2Dag.varWeight]
  have herase_le :
      ((Finset.univ.erase u).sum fun v : Fin n =>
          if v ∈ unsafeOneVars K D then -(1 : ℝ) / 5 else 0) ≤
        ((Finset.univ.erase u).sum fun v : Fin n =>
          B2Dag.varWeight (D.varDeg v) - B2Dag.varWeight ((foldConstSet K D).varDeg v)) :=
    Finset.sum_le_sum fun v _ =>
      pointwise_varWeight_drop_of_foldConstSet K D hWF hsub hconst hnoChain v
  have hlhs_eq :
      ((Finset.univ.erase u).sum fun v : Fin n =>
          if v ∈ unsafeOneVars K D then -(1 : ℝ) / 5 else 0) =
        -(1 : ℝ) / 5 * ((unsafeOneVars K D).card : ℝ) := by
    have hfull :
        (Finset.univ.sum fun v : Fin n =>
            if v ∈ unsafeOneVars K D then -(1 : ℝ) / 5 else 0) =
          (if u ∈ unsafeOneVars K D then -(1 : ℝ) / 5 else 0) +
            ((Finset.univ.erase u).sum fun v : Fin n =>
              if v ∈ unsafeOneVars K D then -(1 : ℝ) / 5 else 0) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)).symm
    rw [ite_neg_eq hu_not_uns, zero_add] at hfull
    rw [← hfull, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : ((unsafeOneVars K D).card : ℝ) ≤ ((unsafeConstGates K D).card : ℝ) :=
    Nat.cast_le.mpr (card_unsafeOneVars_le_unsafeConstGates K D hWF)
  linarith

/-! ### Section 4: Pointwise Constant `foldGate` & Exclusive `1-XOR` Subtree Substitution -/

lemma zmod2_add_cancel_self (a b : ZMod 2) : a + a + b = b := by
  rcases zmod2_cases a with rfl | rfl <;>
    rcases zmod2_cases b with rfl | rfl <;> decide

lemma zmod2_list_sum_eq_finset_sum {n : ℕ} {l : List (Fin n)} (hnd : l.Nodup)
    (x : Fin n → ZMod 2) :
    (l.map x).sum = l.toFinset.sum (fun v => x v) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      obtain ⟨ha_not, hnd_rest⟩ := List.nodup_cons.mp hnd
      have ha_not_fs : a ∉ rest.toFinset := by simpa using ha_not
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert ha_not_fs, ih hnd_rest]

private lemma sum_reads_foldGate_const_prune_erase {n : ℕ}
    {D : B2Dag n} (hWF : D.WF) {rootId : ℕ} {ids : Finset ℕ}
    (hroot_ids : rootId ∈ ids) (hsub_ids : ids ⊆ gateIds D.gates)
    (c : ZMod 2) (v : Fin n) :
    (((D.foldGate rootId (.const c)).pruneDeadSet (ids.erase rootId)).varDeg v) +
      ((D.gates.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.var v))).sum =
      D.varDeg v := by
  let D₁ := D.foldGate rootId (.const c)
  obtain ⟨g₀, hg₀_mem, hgid₀⟩ := mem_gateIds_iff.mp (hsub_ids hroot_ids)
  subst hgid₀
  obtain ⟨rest₀, hf₀⟩ := B2Dag.findGateSuffix_of_mem_wf hWF.1 hg₀_mem
  have hdeg₁ : D₁.varDeg v + g₀.reads (.var v) = D.varDeg v := by
    have ho := D.foldGate_outdeg hWF (.const c) hf₀ (r := .var v) (by intro hc; cases hc)
    have hwr0 : (Wire.const c : Wire n).reads (.var v) = 0 := rfl
    rw [hwr0, Nat.mul_zero, add_zero] at ho
    exact ho
  have hpr := sum_reads_pruneGates (ids.erase g₀.id) (.var v) D₁.gates
  change ((D₁.pruneDeadSet (ids.erase g₀.id)).varDeg v) +
    ((D₁.gates.filter fun h => decide (h.id ∈ ids.erase g₀.id)).map
      (GateNode.reads (.var v))).sum = D₁.varDeg v at hpr
  suffices hfilt_eq :
      ((D₁.gates.filter fun h => decide (h.id ∈ ids.erase g₀.id)).map
        (GateNode.reads (.var v))).sum + g₀.reads (.var v) =
      ((D.gates.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.var v))).sum by
    dsimp [D₁] at hpr hdeg₁ hfilt_eq
    omega
  -- Prove by structural induction on `gs` with `GatesWF gs` and `g₀ ∈ gs`!
  have haux : ∀ (gs : List (GateNode n)),
      GatesWF gs → g₀ ∈ gs →
      (((foldGateList g₀.id (.const c) gs).filter fun h => decide (h.id ∈ ids.erase g₀.id)).map
        (GateNode.reads (.var v))).sum + g₀.reads (.var v) =
      ((gs.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.var v))).sum := by
    intro gs hwf_gs hmem_gs
    induction gs with
    | nil => nomatch hmem_gs
    | cons h rest ih =>
        obtain ⟨hh_not, _, hwf_rest⟩ := hwf_gs
        simp only [foldGateList]
        rcases List.mem_cons.mp hmem_gs with rfl | hrest
        · simp only [ite_true]
          have hd_true : (decide (g₀.id ∈ ids) = true) := decide_eq_true hroot_ids
          rw [List.filter_cons, ite_pos_eq hd_true, List.map_cons, List.sum_cons]
          have hfilt_same :
              (rest.filter fun x => decide (x.id ∈ ids.erase g₀.id)) =
                (rest.filter fun x => decide (x.id ∈ ids)) := by
            refine List.filter_congr fun x hx => ?_
            have hx_ne : x.id ≠ g₀.id := fun hc =>
              hh_not (hc ▸ mem_gateIds_iff.mpr ⟨x, hx, rfl⟩)
            simp [Finset.mem_erase, hx_ne]
          rw [hfilt_same, Nat.add_comm]
        · have hh_ne : h.id ≠ g₀.id := fun hc =>
            hh_not (hc ▸ mem_gateIds_iff.mpr ⟨g₀, hrest, rfl⟩)
          rw [ite_neg_eq hh_ne]
          have hrv : (h.substGate g₀.id (.const c)).reads (.var v) = h.reads (.var v) := by
            rw [GateNode.reads_substGate h g₀.id (.const c) (by intro hc; cases hc)]
            rfl
          have hid_eq : (h.substGate g₀.id (.const c)).id = h.id := rfl
          by_cases hhid : h.id ∈ ids
          · have hher : h.id ∈ ids.erase g₀.id := Finset.mem_erase.mpr ⟨hh_ne, hhid⟩
            have hd1 : (decide ((h.substGate g₀.id (.const c)).id ∈ ids.erase g₀.id) = true) := by
              rw [hid_eq]; exact decide_eq_true hher
            have hd2 : (decide (h.id ∈ ids) = true) := decide_eq_true hhid
            rw [List.filter_cons, ite_pos_eq hd1, List.filter_cons, ite_pos_eq hd2,
              List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hrv,
              Nat.add_assoc, ih hwf_rest hrest]
          · have hher : ¬ (h.id ∈ ids.erase g₀.id) := fun hm => hhid (Finset.mem_of_mem_erase hm)
            have hd1 : ¬ (decide ((h.substGate g₀.id (.const c)).id ∈ ids.erase g₀.id) = true) := by
              rw [hid_eq]; simp [hher]
            have hd2 : ¬ (decide (h.id ∈ ids) = true) := by simp [hhid]
            rw [List.filter_cons, ite_neg_eq hd1, List.filter_cons, ite_neg_eq hd2]
            exact ih hwf_rest hrest
  exact haux D.gates hWF.1 hg₀_mem

namespace B2Dag

lemma evalBase_append_suffix {n : ℕ} (x : Fin n → ZMod 2)
    {pref suf : List (GateNode n)} (hwf : GatesWF (pref ++ suf))
    {r : BaseRef n} (hval : (Wire.lit r 0).Valid (gateIds suf)) :
    evalBase x (pref ++ suf) r = evalBase x suf r := by
  induction pref with
  | nil => rfl
  | cons g pref' ih =>
      obtain ⟨hg_not, _, hwf_rest⟩ := hwf
      cases r with
      | var i => simp [evalBase_var]
      | gate gid =>
          have hgid_suf : gid ∈ gateIds suf := hval
          have hgid_rest : gid ∈ gateIds (pref' ++ suf) := by
            rw [gateIds_append]
            exact Finset.mem_union_right _ hgid_suf
          have hne : (BaseRef.gate gid : BaseRef n) ≠ .gate g.id := by
            intro hc; injection hc with hc'
            exact hg_not (hc' ▸ hgid_rest)
          simp only [List.cons_append, evalBase, ite_neg_eq hne]
          exact ih hwf_rest

lemma foldGate_eval_at {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {targetId : ℕ} {w : Wire n} {g₀ : GateNode n} {rest₀ : List (GateNode n)}
    (hf : findGateSuffix targetId C.gates = some (g₀, rest₀))
    (hw : w.Valid (gateIds rest₀))
    {x : Fin n → ZMod 2}
    (heq₀ : w.evalEnv (evalBase x rest₀) = g₀.evalEnv (evalBase x rest₀)) :
    (C.foldGate targetId w).eval x = C.eval x := by
  obtain ⟨hother, htarget⟩ := evalBase_foldGateList x hWF.1 hf hw heq₀
  unfold eval foldGate
  dsimp
  exact Wire.evalEnv_substGate _ _ targetId w C.out hother htarget

lemma foldGate_const_wf_and_eval_at {n : ℕ} {D : B2Dag n} (hWF : D.WF)
    {targetId : ℕ} (htarget : targetId ∈ gateIds D.gates) (c : ZMod 2) :
    (D.foldGate targetId (.const c)).WF ∧
    (D.foldGate targetId (.const c)).gates.length + 1 = D.gates.length ∧
    ∀ {x : Fin n → ZMod 2},
      evalBase x D.gates (.gate targetId) = c →
      (D.foldGate targetId (.const c)).eval x = D.eval x := by
  obtain ⟨g₀, hg₀_mem, rfl⟩ := mem_gateIds_iff.mp htarget
  obtain ⟨rest₀, hf₀⟩ := findGateSuffix_of_mem_wf hWF.1 hg₀_mem
  obtain ⟨_, _, _, hval₀, _, _, _⟩ := findGateSuffix_some_props hWF.1 hf₀
  obtain ⟨pref₀, hsplit₀⟩ := eq_append_cons_of_findGateSuffix hf₀
  have hsplit' : D.gates = (pref₀ ++ [g₀]) ++ rest₀ := by simp [hsplit₀]
  have hwf' : GatesWF ((pref₀ ++ [g₀]) ++ rest₀) := hsplit' ▸ hWF.1
  refine ⟨D.foldGate_wf hWF hf₀ trivial, D.foldGate_gates_length hWF (.const c) hf₀, ?_⟩
  intro x hval_x
  refine D.foldGate_eval_at (w := .const c) hWF hf₀ trivial ?_
  dsimp [Wire.evalEnv]
  have h1 := evalBase_eq_of_mem x hWF.1 hg₀_mem
  rw [hval_x] at h1
  rw [h1]
  dsimp [GateNode.evalEnv]
  have hin1 : g₀.in1.evalEnv (evalBase x rest₀) = g₀.in1.evalEnv (evalBase x D.gates) := by
    refine Wire.evalEnv_congr hval₀.1 (fun v => by simp [evalBase_var]) fun gid hgid => ?_
    rw [hsplit']
    exact (evalBase_append_suffix (r := .gate gid) x hwf' hgid).symm
  have hin2 : g₀.in2.evalEnv (evalBase x rest₀) = g₀.in2.evalEnv (evalBase x D.gates) := by
    refine Wire.evalEnv_congr hval₀.2 (fun v => by simp [evalBase_var]) fun gid hgid => ?_
    rw [hsplit']
    exact (evalBase_append_suffix (r := .gate gid) x hwf' hgid).symm
  rw [hin1, hin2]

/-- Substitute `x(i) ← (∑_{v ∈ I \ {i}} x(v)) + b` on an exclusive `1-XOR` subtree `(ids, lvs, c_T)`
at reference `r_T : BaseRef n` (`i ∈ lvs.toFinset`), folding/pruning `ids` so `r_T` is replaced by
`Wire.const (b + c_T)` across all surviving gates of `C`. -/
noncomputable def substExclTree {n : ℕ} (C : B2Dag n)
    (r_T : BaseRef n) (ids : Finset ℕ) (lvs : List (Fin n)) (c_T : ZMod 2)
    (i : Fin n) (b : ZMod 2) : B2Dag n :=
  let eq : AffineEq n := ⟨i, lvs.toFinset.erase i, b⟩
  match r_T with
  | .var _ => C.substAffine eq
  | .gate rootId =>
      if C.varDeg i = 1 then
        (C.foldGate rootId (.const (b + c_T))).pruneDeadSet (ids.erase rootId)
      else
        ((C.substAffine eq).foldGate rootId (.const (b + c_T))).pruneDeadSet (ids.erase rootId)

private lemma exclTree_closed_outside_ids {n : ℕ} {C : B2Dag n} (hWF : C.WF)
    {rootId : ℕ} (hroot_mem : rootId ∈ gateIds C.gates)
    {ids : Finset ℕ} {lvs : List (Fin n)} {c_T : ZMod 2}
    (ht : exclTreeOfRef C.isExclGate C.gates (.gate rootId) = some (ids, lvs, c_T)) :
    rootId ∈ ids ∧
    (∀ gid ∈ ids, C.out.reads (.gate gid) = 0 ∧ C.outdeg (.gate gid) = 1) ∧
    (∀ g ∈ C.gates, g.id ∉ ids → ∀ gid ∈ ids.erase rootId, g.reads (.gate gid) = 0) := by
  have hval : (Wire.lit (.gate rootId : BaseRef n) 0).Valid (gateIds C.gates) := hroot_mem
  obtain ⟨_, hex, _, _, _, hg_in⟩ := exclTreeOfRef_props C.isExclGate hWF.1 hval ht
  have hroot_in_ids : rootId ∈ ids := by
    obtain ⟨R, hR_mem, hR_id⟩ := mem_gateIds_iff.mp hroot_mem
    subst hR_id
    obtain ⟨restR, hfR⟩ := findGateSuffix_of_mem_wf hWF.1 hR_mem
    obtain ⟨prefR, hsplitR⟩ := eq_append_cons_of_findGateSuffix hfR
    have hval_tail : (Wire.lit (.gate R.id : BaseRef n) 0).Valid (gateIds (R :: restR)) := by
      dsimp [Wire.Valid]; rw [gateIds_cons]; exact Finset.mem_insert_self _ _
    have ht_tail : exclTreeOfRef C.isExclGate (R :: restR) (.gate R.id) = some (ids, lvs, c_T) := by
      rw [← exclTreeOfRef_append_of_valid C.isExclGate (hsplitR ▸ hWF.1) hval_tail, ← hsplitR]
      exact ht
    simp only [exclTreeOfRef, ite_true] at ht_tail
    by_cases hexR : C.isExclGate R.id = true
    · rw [ite_pos_eq hexR] at ht_tail
      cases hcl : classifyGate R with
      | collapsible _ => rw [hcl] at ht_tail; simp at ht_tail
      | and2 _ _ _ _ _ => rw [hcl] at ht_tail; simp at ht_tail
      | xor2 r₁ r₂ cg =>
          rw [hcl] at ht_tail; dsimp only at ht_tail
          cases ht1 : exclTreeOfRef C.isExclGate restR r₁ with
          | none => rw [ht1] at ht_tail; simp at ht_tail
          | some p1 =>
              rcases p1 with ⟨i1, l1, d1⟩; rw [ht1] at ht_tail
              cases ht2 : exclTreeOfRef C.isExclGate restR r₂ with
              | none => rw [ht2] at ht_tail; simp at ht_tail
              | some p2 =>
                  rcases p2 with ⟨i2, l2, d2⟩; rw [ht2] at ht_tail; dsimp only at ht_tail
                  by_cases hd : Disjoint i1 i2
                  · rw [ite_pos_eq hd] at ht_tail
                    simp only [Option.some.injEq, Prod.mk.injEq] at ht_tail
                    rcases ht_tail with ⟨rfl, _, _⟩
                    exact Finset.mem_insert_self _ _
                  · rw [ite_neg_eq hd] at ht_tail; simp at ht_tail
    · rw [ite_neg_eq hexR] at ht_tail; simp at ht_tail
  have hex_pair : ∀ gid ∈ ids, C.out.reads (.gate gid) = 0 ∧ C.outdeg (.gate gid) = 1 := by
    intro gid hgid
    have h1 := hex gid hgid
    simpa [isExclGate] using h1
  refine ⟨hroot_in_ids, hex_pair, ?_⟩
  intro g hg_mem hg_not gid hgid_er
  obtain ⟨hgid_ne, hgid_ids⟩ := Finset.mem_erase.mp hgid_er
  have hout1 := (hex_pair gid hgid_ids).2
  have hin1 := hg_in gid hgid_ids
  have hwr0 : (Wire.lit (.gate rootId : BaseRef n) 0).reads (.gate gid) = 0 := by
    have hne : (BaseRef.gate rootId : BaseRef n) ≠ .gate gid := by
      intro hc; injection hc with hc'; exact hgid_ne hc'.symm
    simp [Wire.reads, hne]
  rw [hwr0, add_zero] at hin1
  have hpart := sum_reads_pruneGates ids (.gate gid) C.gates
  change ((pruneGates ids C.gates).map (GateNode.reads (.gate gid))).sum +
    ((C.gates.filter fun h => decide (h.id ∈ ids)).map (GateNode.reads (.gate gid))).sum =
      C.outdeg (.gate gid) at hpart
  have hpr_sum0 : ((pruneGates ids C.gates).map (GateNode.reads (.gate gid))).sum = 0 := by omega
  have hg_in_pr : g ∈ pruneGates ids C.gates :=
    List.mem_filter.mpr ⟨hg_mem, decide_eq_true hg_not⟩
  have hle : g.reads (.gate gid) ≤
      ((pruneGates ids C.gates).map (GateNode.reads (.gate gid))).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hg_in_pr)
  omega

/-- Master structural and degree-accounting specification for `substExclTree`. -/
theorem substExclTree_spec {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none) (hnt : C.isNontrivial = true)
    {r_T : BaseRef n} (hval_r : (Wire.lit r_T 0).Valid (gateIds C.gates))
    {ids : Finset ℕ} {lvs : List (Fin n)} {c_T : ZMod 2}
    (ht : exclTreeOfRef C.isExclGate C.gates r_T = some (ids, lvs, c_T))
    {i : Fin n} (hi : i ∈ lvs.toFinset) (hi_pos : 1 ≤ C.varDeg i) (b : ZMod 2) :
    let J := lvs.toFinset.erase i
    let eq : AffineEq n := ⟨i, J, b⟩
    let C_T := C.substExclTree r_T ids lvs c_T i b
    C_T.WF ∧
    i ∈ C.usedVars ∧
    J ⊆ C.usedVars \ {i} ∧
    C_T.usedVars ⊆ C.usedVars \ {i} ∧
    (∀ x : Fin n → ZMod 2, eq.Sat x → C_T.eval x = C.eval x) ∧
    C_T.varDeg i = 0 ∧
    (r_T = .var i →
      ids = ∅ ∧ J = ∅ ∧ c_T = 0 ∧
      C_T = C.substAffine ⟨i, ∅, b⟩ ∧
      C_T.gates.length = C.gates.length ∧
      ∀ v : Fin n, v ≠ i → C_T.varDeg v = C.varDeg v) ∧
    ((∃ rootId : ℕ, r_T = .gate rootId) →
      1 ≤ ids.card ∧
      C_T.gates.length + 1 ≤ C.gates.length ∧
      (C.varDeg i = 1 →
        C_T.gates.length + ids.card = C.gates.length ∧
        (∀ v ∈ J, C_T.varDeg v + 1 = C.varDeg v) ∧
        (∀ v : Fin n, v ∉ lvs.toFinset → C_T.varDeg v = C.varDeg v)) ∧
      (2 ≤ C.varDeg i →
        C_T.gates.length + 1 = C.gates.length ∧
        (∀ v : Fin n, v ≠ i →
          (2 ≤ J.card ∨ v ∉ J) → C_T.varDeg v = C.varDeg v) ∧
        (∀ v ∈ J, J.card = 1 → C_T.varDeg v + 2 = C.varDeg v + C.varDeg i))) := by
  intro J eq C_T
  obtain ⟨hout_var0, _, _, _, _⟩ := C.out_lit_gate_of_norm hWF hnorm hnt
  obtain ⟨hnodup, _, hcard_I⟩ := C.exclTreeOfRef_nodup_of_norm hWF hnorm hval_r ht
  obtain ⟨hsub_ids, _, _, hev_T, hv_T, _⟩ :=
    exclTreeOfRef_props C.isExclGate hWF.1 hval_r ht
  have hi_used : i ∈ C.usedVars := C.mem_usedVars_of_pos_varDeg hi_pos
  have hcount_I : ∀ v : Fin n, lvs.count v = if v ∈ lvs.toFinset then 1 else 0 := by
    intro v
    by_cases hmem : v ∈ lvs.toFinset
    · rw [ite_pos_eq hmem]
      exact List.count_eq_one_of_mem hnodup (List.mem_toFinset.mp hmem)
    · rw [ite_neg_eq hmem]
      exact List.count_eq_zero.mpr fun hm => hmem (List.mem_toFinset.mpr hm)
  cases r_T with
  | var j =>
      have hht : ids = ∅ ∧ lvs = [j] ∧ c_T = 0 := by
        cases hgs : C.gates with
        | nil =>
            rw [hgs] at ht
            simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht
            exact ⟨ht.1.symm, ht.2.1.symm, ht.2.2.symm⟩
        | cons g rest =>
            rw [hgs] at ht
            simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht
            exact ⟨ht.1.symm, ht.2.1.symm, ht.2.2.symm⟩
      rcases hht with ⟨rfl, rfl, rfl⟩
      have hij : i = j := by simpa using hi
      subst hij
      have hJ : J = ∅ := by simp [J]
      have heq_def : eq = ⟨i, ∅, b⟩ := by simp [eq, hJ]
      have hCT_def : C_T = C.substAffine ⟨i, ∅, b⟩ := by
        dsimp [C_T, substExclTree]
        simp
      refine ⟨?_, hi_used, by rw [hJ]; exact Finset.empty_subset _, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hCT_def]; exact C.substAffine_wf hWF ⟨i, ∅, b⟩
      · rw [hCT_def]
        have hsub := C.substAffine_usedVars_subset (eq := ⟨i, ∅, b⟩) (Finset.notMem_empty i)
        simpa using hsub
      · intro x hsat
        rw [hCT_def]
        rw [heq_def] at hsat
        exact C.substAffine_eval hWF ⟨i, ∅, b⟩ hsat
      · rw [hCT_def]
        exact (C.substAffine_varDeg_lhs (eq := ⟨i, ∅, b⟩) (Finset.notMem_empty i)).1
      · intro _
        refine ⟨rfl, hJ, rfl, hCT_def, ?_, ?_⟩
        · rw [hCT_def, C.substAffine_gates_length]
          simp
        · intro v hvne
          rw [hCT_def, C.substAffine_varDeg_other ⟨i, ∅, b⟩ hvne]
          simp
      · rintro ⟨rootId, hc⟩
        cases hc
  | gate rootId =>
      have hroot_mem : rootId ∈ gateIds C.gates := hval_r
      obtain ⟨hroot_ids, hex_pair, hclosed_C⟩ :=
        exclTree_closed_outside_ids hWF hroot_mem ht
      have hids_pos : 1 ≤ ids.card := Finset.card_pos.mpr ⟨rootId, hroot_ids⟩
      have hJ_card : J.card = ids.card := by
        have h1 := Finset.card_erase_add_one hi
        dsimp [J]
        omega
      have hfilt_var : ∀ v : Fin n,
          ((C.gates.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.var v))).sum =
            if v ∈ lvs.toFinset then 1 else 0 := by
        intro v
        have h := hv_T v
        have hwr0 : (Wire.lit (.gate rootId : BaseRef n) 0).reads (.var v) = 0 := rfl
        rw [hwr0, add_zero, hcount_I v] at h
        exact h
      have hI_used : lvs.toFinset ⊆ C.usedVars := by
        intro v hv
        refine C.mem_usedVars_of_pos_varDeg ?_
        have hpart := sum_reads_pruneGates ids (.var v) C.gates
        change ((pruneGates ids C.gates).map (GateNode.reads (.var v))).sum +
          ((C.gates.filter fun g => decide (g.id ∈ ids)).map (GateNode.reads (.var v))).sum =
            C.varDeg v at hpart
        rw [hfilt_var v, ite_pos_eq hv] at hpart
        omega
      have hJ_sub : J ⊆ C.usedVars \ {i} := by
        intro v hv
        obtain ⟨hv_ne, hv_I⟩ := Finset.mem_erase.mp hv
        exact Finset.mem_sdiff.mpr ⟨hI_used hv_I, Finset.notMem_singleton.mpr hv_ne⟩
      have hroot_eval_at : ∀ {x : Fin n → ZMod 2},
          eq.Sat x → evalBase x C.gates (.gate rootId) = b + c_T := by
        intro x hsat
        rw [hev_T x, zmod2_list_sum_eq_finset_sum hnodup x,
          ← Finset.add_sum_erase lvs.toFinset (fun v => x v) hi]
        have hs : x i = (lvs.toFinset.erase i).sum (fun v => x v) + b := hsat
        rw [hs]
        have hcan : ∀ u v d : ZMod 2, (u + v) + u + d = v + d := by
          intro u v d
          rcases zmod2_cases u with rfl | rfl <;>
            rcases zmod2_cases v with rfl | rfl <;>
            rcases zmod2_cases d with rfl | rfl <;> decide
        exact hcan _ b c_T
      by_cases hdeg1 : C.varDeg i = 1
      · have hCT_def :
            C_T = (C.foldGate rootId (.const (b + c_T))).pruneDeadSet (ids.erase rootId) := by
          dsimp [C_T, substExclTree]
          rw [ite_pos_eq hdeg1]
        let C₁ := C.foldGate rootId (.const (b + c_T))
        obtain ⟨hWF₁, hlen₁, heval₁_at⟩ :=
          foldGate_const_wf_and_eval_at hWF hroot_mem (b + c_T)
        have hclosed₁ : ∀ g₁ ∈ C₁.gates, g₁.id ∉ ids.erase rootId →
            ∀ gid ∈ ids.erase rootId, g₁.reads (.gate gid) = 0 := by
          intro g₁ hg₁ hg₁_not gid hgid_er
          obtain ⟨g, hg_mem, hg_ne_root, rfl⟩ := mem_foldGateList_inv hWF.1 hg₁
          have hg_not_ids : g.id ∉ ids := fun hm =>
            hg₁_not (Finset.mem_erase.mpr ⟨hg_ne_root, hm⟩)
          have hgid_ne_root : (BaseRef.gate gid : BaseRef n) ≠ .gate rootId := by
            intro hc; injection hc with hc'
            exact (Finset.mem_erase.mp hgid_er).1 hc'
          rw [GateNode.reads_substGate g rootId (.const (b + c_T)) hgid_ne_root,
            hclosed_C g hg_mem hg_not_ids gid hgid_er]
          rfl
        have hout₁ : ∀ gid ∈ ids.erase rootId, C₁.out.reads (.gate gid) = 0 := by
          intro gid hgid_er
          have hgid_ne_root : (BaseRef.gate gid : BaseRef n) ≠ .gate rootId := by
            intro hc; injection hc with hc'
            exact (Finset.mem_erase.mp hgid_er).1 hc'
          dsimp [C₁, foldGate]
          rw [Wire.reads_substGate rootId (.const (b + c_T)) C.out hgid_ne_root,
            (hex_pair gid (Finset.mem_of_mem_erase hgid_er)).1]
          rfl
        have hsub_er_C₁ : ids.erase rootId ⊆ gateIds C₁.gates := by
          change ids.erase rootId ⊆ gateIds (foldGateList rootId (.const (b + c_T)) C.gates)
          rw [gateIds_foldGateList rootId (.const (b + c_T)) hWF.1]
          exact Finset.erase_subset_erase rootId hsub_ids
        have hWF_CT : C_T.WF := by
          rw [hCT_def]; exact C₁.pruneDeadSet_wf hWF₁ hclosed₁ hout₁
        have hlen_CT : C_T.gates.length + ids.card = C.gates.length := by
          rw [hCT_def]
          have hpr := C₁.pruneDeadSet_length hWF₁ hsub_er_C₁
          dsimp [C₁] at hpr
          have her := Finset.card_erase_add_one hroot_ids
          omega
        have hdeg_CT : ∀ v : Fin n,
            C_T.varDeg v + (if v ∈ lvs.toFinset then 1 else 0) = C.varDeg v := by
          intro v
          rw [hCT_def, ← hfilt_var v]
          exact sum_reads_foldGate_const_prune_erase hWF hroot_ids hsub_ids (b + c_T) v
        have hCT_i0 : C_T.varDeg i = 0 := by
          have h := hdeg_CT i
          rw [ite_pos_eq hi, hdeg1] at h
          omega
        have hout_CT_i0 : C_T.out.reads (.var i) = 0 := by
          rw [hCT_def]
          dsimp [pruneDeadSet, C₁, foldGate]
          rw [Wire.reads_substGate rootId (.const (b + c_T)) C.out (by intro hc; cases hc),
            hout_var0 i]
          rfl
        have hused_CT : C_T.usedVars ⊆ C.usedVars \ {i} := by
          have hsub1 : C_T.usedVars ⊆ C₁.usedVars := by
            rw [hCT_def]; exact C₁.pruneDeadSet_usedVars_subset (ids.erase rootId)
          obtain ⟨g₀, hg₀_mem, hgid₀⟩ := mem_gateIds_iff.mp hroot_mem
          obtain ⟨rest₀, hf₀⟩ := findGateSuffix_of_mem_wf hWF.1 hg₀_mem
          rw [hgid₀] at hf₀
          have hsub2 : C₁.usedVars ⊆ C.usedVars :=
            C.foldGate_usedVars_subset hWF hf₀ fun v hv => by
              simp [Wire.reads] at hv
          intro v hv
          refine Finset.mem_sdiff.mpr ⟨hsub2 (hsub1 hv), ?_⟩
          rw [Finset.mem_singleton]
          rintro rfl
          simp only [usedVars, Finset.mem_filter, Finset.mem_univ, true_and,
            hCT_i0, hout_CT_i0] at hv
          omega
        refine ⟨hWF_CT, hi_used, hJ_sub, hused_CT, ?_, hCT_i0, ?_, ?_⟩
        · intro x hsat
          rw [hCT_def, C₁.pruneDeadSet_eval hWF₁ hclosed₁ hout₁ x]
          exact heval₁_at (hroot_eval_at hsat)
        · intro hc; cases hc
        · intro _
          refine ⟨hids_pos, by omega, ?_, fun h2 => by omega⟩
          intro _
          refine ⟨hlen_CT, ?_, ?_⟩
          · intro v hvJ
            have hvI : v ∈ lvs.toFinset := Finset.mem_of_mem_erase hvJ
            have h := hdeg_CT v
            rwa [ite_pos_eq hvI] at h
          · intro v hvNot
            have h := hdeg_CT v
            rw [ite_neg_eq hvNot, add_zero] at h
            exact h
      · have hdeg2 : 2 ≤ C.varDeg i := by omega
        have hCT_def :
            C_T = ((C.substAffine eq).foldGate rootId (.const (b + c_T))).pruneDeadSet
              (ids.erase rootId) := by
          dsimp [C_T, substExclTree]
          rw [ite_neg_eq hdeg1]
        let C₀ := C.substAffine eq
        let C₁ := C₀.foldGate rootId (.const (b + c_T))
        have hWF₀ : C₀.WF := C.substAffine_wf hWF eq
        let vs := eq.rhs.toList
        let sub := buildXorChain C.freshGateId vs
        let wRep := sub.2.addConst eq.cst
        obtain ⟨hwf_ch, hval_ch⟩ := buildXorChain_wf C.freshGateId vs
        have hwRep_val : wRep.Valid (gateIds sub.1) := Wire.valid_addConst eq.cst hval_ch
        have hdisj_ch : Disjoint (gateIds C.gates) (gateIds sub.1) := by
          rw [Finset.disjoint_left]
          intro gid hgid1 hgid2
          have h1 := C.lt_freshGateId hgid1
          have h2 := (buildXorChain_gateIds_bounds C.freshGateId vs hgid2).1
          omega
        have hids_C₀ : gateIds C₀.gates = gateIds C.gates ∪ gateIds sub.1 := by
          change gateIds ((C.gates.map fun g => g.substVar eq.lhs wRep) ++ sub.1) = _
          rw [gateIds_append, gateIds_map_substVar]
        have hsub_ids_C₀ : ids ⊆ gateIds C₀.gates := by
          rw [hids_C₀]
          exact Finset.Subset.trans hsub_ids Finset.subset_union_left
        have hroot_C₀ : rootId ∈ gateIds C₀.gates := hsub_ids_C₀ hroot_ids
        obtain ⟨hWF₁, hlen₁, heval₁_at⟩ :=
          foldGate_const_wf_and_eval_at hWF₀ hroot_C₀ (b + c_T)
        have hwRep_reads_ids0 : ∀ gid ∈ ids, wRep.reads (.gate gid) = 0 := by
          intro gid hgid
          have hnot : gid ∉ gateIds sub.1 :=
            Finset.disjoint_left.mp hdisj_ch (hsub_ids hgid)
          exact Wire.reads_gate_zero_of_valid hnot hwRep_val
        have hclosed₀ : ∀ g₀ ∈ C₀.gates, g₀.id ∉ ids →
            ∀ gid ∈ ids.erase rootId, g₀.reads (.gate gid) = 0 := by
          intro g₀ hg₀ hg₀_not gid hgid_er
          have hgid_ids : gid ∈ ids := Finset.mem_of_mem_erase hgid_er
          rcases List.mem_append.mp hg₀ with hmap | hch
          · obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hmap
            have hg_not : g.id ∉ ids := hg₀_not
            rw [GateNode.reads_substVar g eq.lhs wRep (by intro hc; cases hc),
              hclosed_C g hg_mem hg_not gid hgid_er, hwRep_reads_ids0 gid hgid_ids,
              Nat.mul_zero]
          · have hlt : gid < C.freshGateId := C.lt_freshGateId (hsub_ids hgid_ids)
            have h0 : (sub.1.map (GateNode.reads (.gate gid))).sum = 0 :=
              (buildXorChain_reads_lt_gate hlt vs).1
            have hle : g₀.reads (.gate gid) ≤
                (sub.1.map (GateNode.reads (.gate gid))).sum :=
              List.le_sum_of_mem (List.mem_map_of_mem hch)
            omega
        have hout₀ : ∀ gid ∈ ids, C₀.out.reads (.gate gid) = 0 := by
          intro gid hgid
          change (C.out.substVar eq.lhs wRep).reads (.gate gid) = 0
          rw [Wire.reads_substVar C.out eq.lhs wRep (by intro hc; cases hc),
            (hex_pair gid hgid).1, hwRep_reads_ids0 gid hgid, Nat.mul_zero]
        have hclosed₁ : ∀ g₁ ∈ C₁.gates, g₁.id ∉ ids.erase rootId →
            ∀ gid ∈ ids.erase rootId, g₁.reads (.gate gid) = 0 := by
          intro g₁ hg₁ hg₁_not gid hgid_er
          obtain ⟨g₀, hg₀_mem, hg₀_ne_root, rfl⟩ := mem_foldGateList_inv hWF₀.1 hg₁
          have hg₀_not_ids : g₀.id ∉ ids := fun hm =>
            hg₁_not (Finset.mem_erase.mpr ⟨hg₀_ne_root, hm⟩)
          have hgid_ne_root : (BaseRef.gate gid : BaseRef n) ≠ .gate rootId := by
            intro hc; injection hc with hc'
            exact (Finset.mem_erase.mp hgid_er).1 hc'
          rw [GateNode.reads_substGate g₀ rootId (.const (b + c_T)) hgid_ne_root,
            hclosed₀ g₀ hg₀_mem hg₀_not_ids gid hgid_er]
          rfl
        have hout₁ : ∀ gid ∈ ids.erase rootId, C₁.out.reads (.gate gid) = 0 := by
          intro gid hgid_er
          have hgid_ne_root : (BaseRef.gate gid : BaseRef n) ≠ .gate rootId := by
            intro hc; injection hc with hc'
            exact (Finset.mem_erase.mp hgid_er).1 hc'
          dsimp [C₁, foldGate]
          rw [Wire.reads_substGate rootId (.const (b + c_T)) C₀.out hgid_ne_root,
            hout₀ gid (Finset.mem_of_mem_erase hgid_er)]
          rfl
        have hsub_er_C₁ : ids.erase rootId ⊆ gateIds C₁.gates := by
          change ids.erase rootId ⊆ gateIds (foldGateList rootId (.const (b + c_T)) C₀.gates)
          rw [gateIds_foldGateList rootId (.const (b + c_T)) hWF₀.1]
          exact Finset.erase_subset_erase rootId hsub_ids_C₀
        have hWF_CT : C_T.WF := by
          rw [hCT_def]; exact C₁.pruneDeadSet_wf hWF₁ hclosed₁ hout₁
        have hself_not : eq.lhs ∉ eq.rhs := Finset.notMem_erase i lvs.toFinset
        have hused_CT : C_T.usedVars ⊆ C.usedVars \ {i} := by
          have h1 : C_T.usedVars ⊆ C₁.usedVars := by
            rw [hCT_def]; exact C₁.pruneDeadSet_usedVars_subset (ids.erase rootId)
          obtain ⟨g₀, hg₀_mem, hgid₀⟩ := mem_gateIds_iff.mp hroot_C₀
          obtain ⟨rest₀, hf₀⟩ := findGateSuffix_of_mem_wf hWF₀.1 hg₀_mem
          rw [hgid₀] at hf₀
          have h2 : C₁.usedVars ⊆ C₀.usedVars :=
            C₀.foldGate_usedVars_subset hWF₀ hf₀ fun v hv => by
              simp [Wire.reads] at hv
          have h3 : C₀.usedVars ⊆ (C.usedVars \ {i}) ∪ J :=
            C.substAffine_usedVars_subset hself_not
          refine Finset.Subset.trans h1 (Finset.Subset.trans h2 (Finset.Subset.trans h3 ?_))
          exact Finset.union_subset (Finset.Subset.refl _) hJ_sub
        have hlen_CT : C_T.gates.length + 1 = C.gates.length := by
          rw [hCT_def]
          have hpr := C₁.pruneDeadSet_length hWF₁ hsub_er_C₁
          dsimp [C₁, C₀] at hpr hlen₁
          have her := Finset.card_erase_add_one hroot_ids
          have hlen₀ : (C.substAffine eq).gates.length = C.gates.length + (J.card - 1) :=
            C.substAffine_gates_length eq
          omega
        have hdeg_CT_sum : ∀ v : Fin n,
            C_T.varDeg v +
              ((C₀.gates.filter fun g => decide (g.id ∈ ids)).map
                (GateNode.reads (.var v))).sum = C₀.varDeg v := by
          intro v
          rw [hCT_def]
          exact sum_reads_foldGate_const_prune_erase hWF₀ hroot_ids hsub_ids_C₀ (b + c_T) v
        have hCT_i0 : C_T.varDeg i = 0 := by
          have h := hdeg_CT_sum i
          have h0 : C₀.varDeg i = 0 := (C.substAffine_varDeg_lhs hself_not).1
          omega
        -- Filter of `C₀.gates` by `ids` equals `(C.gates.filter (∈ ids)).map (substVar i wRep)`
        have hfilt_C₀ :
            (C₀.gates.filter fun g => decide (g.id ∈ ids)) =
              (C.gates.filter fun g => decide (g.id ∈ ids)).map
                (fun g => g.substVar i wRep) := by
          change (((C.gates.map fun g => g.substVar i wRep) ++ sub.1).filter
            fun g => decide (g.id ∈ ids)) = _
          rw [List.filter_append]
          have hsub_nil : (sub.1.filter fun g => decide (g.id ∈ ids)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro g hg
            simp only [decide_eq_true_eq]
            intro hgid
            exact Finset.disjoint_left.mp hdisj_ch (hsub_ids hgid)
              (mem_gateIds_iff.mpr ⟨g, hg, rfl⟩)
          rw [hsub_nil, List.append_nil, List.filter_map]
          rfl
        have hfilt_C₀_sum : ∀ v : Fin n, v ≠ i →
            ((C₀.gates.filter fun g => decide (g.id ∈ ids)).map
              (GateNode.reads (.var v))).sum =
            (if v ∈ lvs.toFinset then 1 else 0) + wRep.reads (.var v) := by
          intro v hvne
          rw [hfilt_C₀]
          have hne_ref : (BaseRef.var v : BaseRef n) ≠ .var i := by
            intro hc; injection hc with hc'; exact hvne hc'
          have haux : ∀ l : List (GateNode n),
              ((l.map (fun g => g.substVar i wRep)).map (GateNode.reads (.var v))).sum =
                (l.map (GateNode.reads (.var v))).sum +
                  (l.map (GateNode.reads (.var i))).sum * wRep.reads (.var v) := by
            intro l
            induction l with
            | nil => simp
            | cons g rest ih =>
                simp only [List.map_cons, List.sum_cons,
                  GateNode.reads_substVar g i wRep hne_ref, ih]
                ring
          rw [haux, hfilt_var v, hfilt_var i, ite_pos_eq hi, one_mul]
        have hwRep_reads_var : ∀ v : Fin n,
            (J.card = 1 → wRep.reads (.var v) = if v ∈ J then 1 else 0) ∧
            (2 ≤ J.card → wRep.reads (.var v) = 0) := by
          intro v
          dsimp [wRep]
          rw [Wire.reads_addConst]
          have hlen_vs : vs.length = J.card := Finset.length_toList J
          have hbr := buildXorChain_reads_var C.freshGateId v vs
          have hcnt_vs : vs.count v = if v ∈ J then 1 else 0 := by
            by_cases hvJ : v ∈ J
            · rw [ite_pos_eq hvJ]
              exact List.count_eq_one_of_mem (Finset.nodup_toList J)
                (Finset.mem_toList.mpr hvJ)
            · rw [ite_neg_eq hvJ]
              exact List.count_eq_zero.mpr fun hm => hvJ (Finset.mem_toList.mp hm)
          refine ⟨fun h1 => ?_, fun h2 => (hbr.2 (by omega)).2⟩
          rw [(hbr.1 (by omega)).2, hcnt_vs]
        refine ⟨hWF_CT, hi_used, hJ_sub, hused_CT, ?_, hCT_i0, ?_, ?_⟩
        · intro x hsat
          rw [hCT_def, C₁.pruneDeadSet_eval hWF₁ hclosed₁ hout₁ x]
          have hC₀_ev : C₀.eval x = C.eval x := C.substAffine_eval hWF eq hsat
          rw [← hC₀_ev]
          refine heval₁_at ?_
          have hwRep_ev : wRep.evalEnv (evalBase x sub.1) = x i := by
            dsimp [wRep]
            rw [Wire.evalEnv_addConst, buildXorChain_eval]
            have hsum : (vs.map x).sum = J.sum (fun v => x v) := by
              dsimp [vs, eq]
              rw [zmod2_list_sum_eq_finset_sum (Finset.nodup_toList J), Finset.toList_toFinset]
            rw [hsum]
            exact hsat.symm
          change evalBase x ((C.gates.map fun g => g.substVar i wRep) ++ sub.1) (.gate rootId) =
            b + c_T
          rw [evalBase_map_substVar_append x i hWF.1 hdisj_ch hwRep_val hwRep_ev
            rootId hroot_mem]
          exact hroot_eval_at hsat
        · intro hc; cases hc
        · intro _
          refine ⟨hids_pos, by omega, fun h1 => by omega, ?_⟩
          intro _
          refine ⟨hlen_CT, ?_, ?_⟩
          · intro v hvne hcond
            have hsum_v := hdeg_CT_sum v
            rw [hfilt_C₀_sum v hvne] at hsum_v
            have hdeg₀ := C.substAffine_varDeg_other eq hvne
            change C₀.varDeg v = C.varDeg v +
              (if J.card ≤ 1 then C.varDeg i * (if v ∈ J then 1 else 0)
               else if v ∈ J then 1 else 0) at hdeg₀
            rcases hcond with hJ2 | hvNotJ
            · have hnot1 : ¬ (J.card ≤ 1) := by omega
              rw [ite_neg_eq hnot1] at hdeg₀
              rw [(hwRep_reads_var v).2 hJ2, add_zero] at hsum_v
              by_cases hvJ : v ∈ J
              · have hvI : v ∈ lvs.toFinset := Finset.mem_of_mem_erase hvJ
                rw [ite_pos_eq hvI] at hsum_v
                rw [ite_pos_eq hvJ] at hdeg₀
                omega
              · have hvNotI : v ∉ lvs.toFinset := fun hm =>
                  hvJ (Finset.mem_erase.mpr ⟨hvne, hm⟩)
                rw [ite_neg_eq hvNotI, add_zero] at hsum_v
                rw [ite_neg_eq hvJ, add_zero] at hdeg₀
                omega
            · have hvNotI : v ∉ lvs.toFinset := fun hm =>
                hvNotJ (Finset.mem_erase.mpr ⟨hvne, hm⟩)
              rw [ite_neg_eq hvNotI, zero_add] at hsum_v
              have hw0 : wRep.reads (.var v) = 0 := by
                by_cases hJ1 : J.card = 1
                · rw [(hwRep_reads_var v).1 hJ1, ite_neg_eq hvNotJ]
                · have hJ2 : 2 ≤ J.card := by omega
                  exact (hwRep_reads_var v).2 hJ2
              rw [hw0, add_zero] at hsum_v
              rw [ite_neg_eq hvNotJ, Nat.mul_zero, ite_self, add_zero] at hdeg₀
              omega
          · intro v hvJ hJ1
            have hvne : v ≠ i := (Finset.mem_erase.mp hvJ).1
            have hvI : v ∈ lvs.toFinset := Finset.mem_of_mem_erase hvJ
            have hsum_v := hdeg_CT_sum v
            rw [hfilt_C₀_sum v hvne, ite_pos_eq hvI,
              (hwRep_reads_var v).1 hJ1, ite_pos_eq hvJ] at hsum_v
            have hdeg₀ := C.substAffine_varDeg_other eq hvne
            change C₀.varDeg v = C.varDeg v +
              (if J.card ≤ 1 then C.varDeg i * (if v ∈ J then 1 else 0)
               else if v ∈ J then 1 else 0) at hdeg₀
            have hle1 : J.card ≤ 1 := by omega
            rw [ite_pos_eq hle1, ite_pos_eq hvJ, Nat.mul_one] at hdeg₀
            omega

/-- Track how any surviving gate `g ∈ C.gates` (`g.id ∉ ids`) transforms inside
`C_T := C.substExclTree r_T ids lvs c_T i b`. -/
lemma substExclTree_surviving_gate {n : ℕ} {C : B2Dag n}
    (hWF : C.WF) (hnorm : C.normStep = none)
    {r_T : BaseRef n} (hval_r : (Wire.lit r_T 0).Valid (gateIds C.gates))
    {ids : Finset ℕ} {lvs : List (Fin n)} {c_T : ZMod 2}
    (ht : exclTreeOfRef C.isExclGate C.gates r_T = some (ids, lvs, c_T))
    {i : Fin n} (hi : i ∈ lvs.toFinset) (b : ZMod 2)
    {g : GateNode n} (hg_mem : g ∈ C.gates) (hg_not_ids : g.id ∉ ids) :
    let C_T := C.substExclTree r_T ids lvs c_T i b
    ∃ g' ∈ C_T.gates,
      g'.id = g.id ∧
      g'.op = g.op ∧
      (1 ≤ g.reads r_T → hasConstInput g') ∧
      (∀ (r₁ r₂ : BaseRef n) (n₁ n₂ : ZMod 2),
        g.in1 = .lit r₁ n₁ → g.in2 = .lit r₂ n₂ →
        (r₁ = r_T → g'.in1 = .const (b + c_T + n₁)) ∧
        (r₂ = r_T → g'.in2 = .const (b + c_T + n₂)) ∧
        (r₁ ≠ r_T → (r₁ ≠ .var i ∨ C.varDeg i = 1) → g'.in1 = .lit r₁ n₁) ∧
        (r₂ ≠ r_T → (r₂ ≠ .var i ∨ C.varDeg i = 1) → g'.in2 = .lit r₂ n₂)) := by
  intro C_T
  obtain ⟨r₁₀, n₁₀, r₂₀, n₂₀, hin1₀, hin2₀, _, hreads₀⟩ := C.gate_lit_inputs_of_norm hnorm hg_mem
  cases r_T with
  | var j =>
      have hht : ids = ∅ ∧ lvs = [j] ∧ c_T = 0 := by
        cases hgs : C.gates with
        | nil => rw [hgs] at hg_mem; cases hg_mem
        | cons _ _ =>
            rw [hgs] at ht
            simp only [exclTreeOfRef, Option.some.injEq, Prod.mk.injEq] at ht
            exact ⟨ht.1.symm, ht.2.1.symm, ht.2.2.symm⟩
      rcases hht with ⟨rfl, rfl, rfl⟩
      have hij : i = j := by simpa using hi
      subst hij
      have hCT_def : C_T = C.substAffine ⟨i, ∅, b⟩ := by
        dsimp [C_T, substExclTree]
        simp
      let g' := g.substVar i (.const b)
      have hg'_mem : g' ∈ C_T.gates := by
        rw [hCT_def]
        dsimp [substAffine]
        simp only [Finset.toList_empty, buildXorChain, Wire.addConst, zero_add, List.append_nil]
        exact List.mem_map_of_mem hg_mem
      refine ⟨g', hg'_mem, rfl, rfl, ?_, ?_⟩
      · intro hrg
        rw [hreads₀ (.var i)] at hrg
        by_cases h1 : r₁₀ = .var i
        · subst h1
          exact Or.inl ⟨b + n₁₀, by simp [g', GateNode.substVar, hin1₀, Wire.substVar, Wire.addConst]⟩
        · have h2 : r₂₀ = .var i := by
            by_cases h2' : r₂₀ = .var i
            · exact h2'
            · simp [h1, h2'] at hrg
          subst h2
          exact Or.inr ⟨b + n₂₀, by simp [g', GateNode.substVar, hin2₀, Wire.substVar, Wire.addConst]⟩
      · intro r₁ r₂ n₁ n₂ h1 h2
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro rfl
          simp [g', GateNode.substVar, h1, Wire.substVar, Wire.addConst]
        · rintro rfl
          simp [g', GateNode.substVar, h2, Wire.substVar, Wire.addConst]
        · intro hr1 _
          cases r₁ with
          | gate gid => simp [g', GateNode.substVar, h1, Wire.substVar]
          | var u =>
              have hui : u ≠ i := fun hc => hr1 (hc ▸ rfl)
              simp [g', GateNode.substVar, h1, Wire.substVar, hui]
        · intro hr2 _
          cases r₂ with
          | gate gid => simp [g', GateNode.substVar, h2, Wire.substVar]
          | var u =>
              have hui : u ≠ i := fun hc => hr2 (hc ▸ rfl)
              simp [g', GateNode.substVar, h2, Wire.substVar, hui]
  | gate rootId =>
      have hroot_mem : rootId ∈ gateIds C.gates := hval_r
      obtain ⟨hroot_ids, _, _⟩ := exclTree_closed_outside_ids hWF hroot_mem ht
      have hg_ne_root : g.id ≠ rootId := fun hc => hg_not_ids (hc ▸ hroot_ids)
      obtain ⟨_, _, hcard_I⟩ := C.exclTreeOfRef_nodup_of_norm hWF hnorm hval_r ht
      obtain ⟨_, _, _, _, hv_T, _⟩ := exclTreeOfRef_props C.isExclGate hWF.1 hval_r ht
      by_cases hdeg1 : C.varDeg i = 1
      · -- Since `C.varDeg i = 1` and `ids` reads `.var i` once, `g ∉ ids` has `g.reads (.var i) = 0`!
        have hg_reads_i0 : g.reads (.var i) = 0 := by
          obtain ⟨hnodup, _, _⟩ := C.exclTreeOfRef_nodup_of_norm hWF hnorm hval_r ht
          have hvi := hv_T i
          have hwr0 : (Wire.lit (.gate rootId : BaseRef n) 0).reads (.var i) = 0 := rfl
          have hcnt1 : lvs.count i = 1 :=
            List.count_eq_one_of_mem hnodup (List.mem_toFinset.mp hi)
          rw [hwr0, add_zero, hcnt1] at hvi
          have hpart := sum_reads_pruneGates ids (.var i) C.gates
          change ((pruneGates ids C.gates).map (GateNode.reads (.var i))).sum +
            ((C.gates.filter fun h => decide (h.id ∈ ids)).map (GateNode.reads (.var i))).sum =
              C.varDeg i at hpart
          have hpr0 : ((pruneGates ids C.gates).map (GateNode.reads (.var i))).sum = 0 := by omega
          have hg_pr : g ∈ pruneGates ids C.gates :=
            List.mem_filter.mpr ⟨hg_mem, decide_eq_true hg_not_ids⟩
          have hle : g.reads (.var i) ≤
              ((pruneGates ids C.gates).map (GateNode.reads (.var i))).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hg_pr)
          omega
        let g' := g.substGate rootId (.const (b + c_T))
        have hg'_mem : g' ∈ C_T.gates := by
          dsimp [C_T, substExclTree]
          rw [ite_pos_eq hdeg1]
          refine List.mem_filter.mpr ⟨mem_foldGateList_of_ne _ hWF.1 hg_mem hg_ne_root, ?_⟩
          have hid : g'.id = g.id := rfl
          rw [hid]
          exact decide_eq_true fun hm => hg_not_ids (Finset.mem_of_mem_erase hm)
        refine ⟨g', hg'_mem, rfl, rfl, ?_, ?_⟩
        · intro hrg
          rw [hreads₀ (.gate rootId)] at hrg
          by_cases h1 : r₁₀ = .gate rootId
          · subst h1
            exact Or.inl ⟨b + c_T + n₁₀,
              by simp [g', GateNode.substGate, hin1₀, Wire.substGate, Wire.addConst]⟩
          · have h2 : r₂₀ = .gate rootId := by
              by_cases h2' : r₂₀ = .gate rootId
              · exact h2'
              · simp [h1, h2'] at hrg
            subst h2
            exact Or.inr ⟨b + c_T + n₂₀,
              by simp [g', GateNode.substGate, hin2₀, Wire.substGate, Wire.addConst]⟩
        · intro r₁ r₂ n₁ n₂ h1 h2
          refine ⟨?_, ?_, ?_, ?_⟩
          · rintro rfl
            simp [g', GateNode.substGate, h1, Wire.substGate, Wire.addConst]
          · rintro rfl
            simp [g', GateNode.substGate, h2, Wire.substGate, Wire.addConst]
          · intro hr1 _
            cases r₁ with
            | var u => simp [g', GateNode.substGate, h1, Wire.substGate]
            | gate gid =>
                have hne : gid ≠ rootId := fun hc => hr1 (hc ▸ rfl)
                simp [g', GateNode.substGate, h1, Wire.substGate, hne]
          · intro hr2 _
            cases r₂ with
            | var u => simp [g', GateNode.substGate, h2, Wire.substGate]
            | gate gid =>
                have hne : gid ≠ rootId := fun hc => hr2 (hc ▸ rfl)
                simp [g', GateNode.substGate, h2, Wire.substGate, hne]
      · let eq : AffineEq n := ⟨i, lvs.toFinset.erase i, b⟩
        let C₀ := C.substAffine eq
        have hWF₀ : C₀.WF := C.substAffine_wf hWF eq
        let wRep := (buildXorChain C.freshGateId eq.rhs.toList).2.addConst eq.cst
        let g₀ := g.substVar i wRep
        have hg₀_mem : g₀ ∈ C₀.gates :=
          List.mem_append_left _ (List.mem_map_of_mem hg_mem)
        let g' := g₀.substGate rootId (.const (b + c_T))
        have hg'_mem : g' ∈ C_T.gates := by
          dsimp [C_T, substExclTree]
          rw [ite_neg_eq hdeg1]
          refine List.mem_filter.mpr ⟨mem_foldGateList_of_ne _ hWF₀.1 hg₀_mem hg_ne_root, ?_⟩
          have hid : g'.id = g.id := rfl
          rw [hid]
          exact decide_eq_true fun hm => hg_not_ids (Finset.mem_of_mem_erase hm)
        refine ⟨g', hg'_mem, rfl, rfl, ?_, ?_⟩
        · intro hrg
          rw [hreads₀ (.gate rootId)] at hrg
          by_cases h1 : r₁₀ = .gate rootId
          · subst h1
            exact Or.inl ⟨b + c_T + n₁₀,
              by simp [g', g₀, GateNode.substVar, GateNode.substGate, hin1₀,
                Wire.substVar, Wire.substGate, Wire.addConst]⟩
          · have h2 : r₂₀ = .gate rootId := by
              by_cases h2' : r₂₀ = .gate rootId
              · exact h2'
              · simp [h1, h2'] at hrg
            subst h2
            exact Or.inr ⟨b + c_T + n₂₀,
              by simp [g', g₀, GateNode.substVar, GateNode.substGate, hin2₀,
                Wire.substVar, Wire.substGate, Wire.addConst]⟩
        · intro r₁ r₂ n₁ n₂ h1 h2
          refine ⟨?_, ?_, ?_, ?_⟩
          · rintro rfl
            simp [g', g₀, GateNode.substVar, GateNode.substGate, h1,
              Wire.substVar, Wire.substGate, Wire.addConst]
          · rintro rfl
            simp [g', g₀, GateNode.substVar, GateNode.substGate, h2,
              Wire.substVar, Wire.substGate, Wire.addConst]
          · intro hr1 hor1
            have hne_i : r₁ ≠ .var i := by
              rcases hor1 with h | h
              · exact h
              · exact False.elim (hdeg1 h)
            cases r₁ with
            | var u =>
                have hui : u ≠ i := fun hc => hne_i (hc ▸ rfl)
                simp [g', g₀, GateNode.substVar, GateNode.substGate, h1,
                  Wire.substVar, Wire.substGate, hui]
            | gate gid =>
                have hne : gid ≠ rootId := fun hc => hr1 (hc ▸ rfl)
                simp [g', g₀, GateNode.substVar, GateNode.substGate, h1,
                  Wire.substVar, Wire.substGate, hne]
          · intro hr2 hor2
            have hne_i : r₂ ≠ .var i := by
              rcases hor2 with h | h
              · exact h
              · exact False.elim (hdeg1 h)
            cases r₂ with
            | var u =>
                have hui : u ≠ i := fun hc => hne_i (hc ▸ rfl)
                simp [g', g₀, GateNode.substVar, GateNode.substGate, h2,
                  Wire.substVar, Wire.substGate, hui]
            | gate gid =>
                have hne : gid ≠ rootId := fun hc => hr2 (hc ▸ rfl)
                simp [g', g₀, GateNode.substVar, GateNode.substGate, h2,
                  Wire.substVar, Wire.substGate, hne]

end B2Dag

end TruthMines.Results.B2AffineCorrelation26n
