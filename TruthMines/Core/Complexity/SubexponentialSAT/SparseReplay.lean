module

public import TruthMines.Core.Complexity.Sparsification.Theorem
public import TruthMines.Core.Complexity.SubexponentialSAT.RateBounds
public import Mathlib.Data.List.OfFn

/-! Sparse replay of the IPZ reduction tree. Instead of materializing
an exponentially large leaf list, enumerate rare-choice positions in a
fixed linear-length branch word, padded with ordinary heart choices.
Each word can be replayed from the root using only one current family. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Classical
open Finset Sparsification

/-- A branch word specified by its rare petal-choice positions. -/
def wordOfMask {D : ℕ} (H : Finset (Fin D)) : List FlowerBranch :=
  List.ofFn fun i => if i ∈ H then .petals else .heart

private theorem rareCount_ofFn_sum {D : ℕ} (f : Fin D → FlowerBranch) :
    rareCount (List.ofFn f) = ∑ i : Fin D, if f i = .petals then 1 else 0 := by
  induction D with
  | zero => simp [rareCount]
  | succ D ih =>
      rw [List.ofFn_succ, rareCount_cons, Fin.sum_univ_succ, ih]
      cases f 0 <;> simp [Nat.add_comm]

/-- Padding a word with ordinary choices produces an equally sparse
mask of the target fixed length. -/
theorem exists_mask_of_path (p : List FlowerBranch) (D : ℕ) (hD : p.length ≤ D) :
    ∃ H : Finset (Fin D), H.card = rareCount p ∧
      wordOfMask H = p ++ List.replicate (D-p.length) FlowerBranch.heart := by
  let q := p ++ List.replicate (D-p.length) FlowerBranch.heart
  have hq : q.length = D := by simp [q]; omega
  let f : Fin D → FlowerBranch := fun i => q[i.val]'(by rw [hq]; exact i.isLt)
  have hof : List.ofFn f = q := by
    apply List.ext_getElem
    · simp [hq]
    · intro i hi hi'
      simp [f]
  let H : Finset (Fin D) := univ.filter (fun i => f i = .petals)
  refine ⟨H, ?_, ?_⟩
  · have hc : H.card = ∑ i : Fin D, if f i = .petals then 1 else 0 := by
      simp [H, Finset.sum_boole]
    rw [hc, ← rareCount_ofFn_sum, hof]
    simp [q, rareCount]
  · change _ = q
    unfold wordOfMask
    rw [← hof]
    congr 1
    funext i
    cases he : f i <;> simp [H, he]

/-- The masks searched during the actual replay. -/
def replayMasks (D R : ℕ) : Finset (Finset (Fin D)) :=
  univ.filter (fun H => H.card ≤ R)

theorem replayMasks_card_le_pairs (D R : ℕ) :
    (replayMasks D R).card ≤ smallSupportPairs (Fin D) R := by
  unfold smallSupportPairs replayMasks
  calc
    _ = ∑ H ∈ (univ : Finset (Finset (Fin D))).filter (fun H => H.card ≤ R), 1 := by simp
    _ ≤ _ := sum_le_sum fun H hH => by
      have : 0 < (2:ℕ)^H.card := by positivity
      omega

/-- Choose one pair of constants, uniformly for all input sizes,
so sparse replay words have arbitrarily small exponential count. -/
theorem exists_replay_rate (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℕ, 1 < a ∧ ∀ n : ℕ,
      ((replayMasks (introBudget a k*n) (k*n/a)).card : ℝ) ≤ Real.exp (ε*n) := by
  obtain ⟨a, ha, z, hz, hz1, hr⟩ := exists_small_sparsification_rate k ε hε
  refine ⟨a, ha, fun n => ?_⟩
  let D := introBudget a k*n
  let R := k*n/a
  have hcnt := smallSupportPairs_le_exp (V := Fin D) R z hz hz1
  rw [Fintype.card_fin] at hcnt
  have hR : (R : ℝ) ≤ (k : ℝ)*n/a := by
    apply (le_div_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt ha)).mpr
    exact_mod_cast (Nat.div_mul_le_self (k*n) a)
  have hlog : 0 ≤ -Real.log z := by linarith [Real.log_nonpos hz.le hz1]
  calc
    _ ≤ (smallSupportPairs (Fin D) R : ℝ) := by exact_mod_cast replayMasks_card_le_pairs D R
    _ ≤ Real.exp (2*z*D+(R:ℝ)*(-Real.log z)) := hcnt
    _ ≤ Real.exp (ε*n) := by
      apply Real.exp_le_exp.mpr
      have hb := mul_le_mul_of_nonneg_right hR hlog
      calc
        _ ≤ 2*z*D + ((k:ℝ)*n/a)*(-Real.log z) := add_le_add (le_refl _) hb
        _ = (2*z*introBudget a k+(k:ℝ)/a*(-Real.log z))*n := by dsimp [D]; push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr.le (by positivity)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Follow only one branch at each step. Once a leaf is reached,
extra padded choices are ignored. An exhausted word at an internal
node is detected rather than treated as a completed reduction. -/
noncomputable def treeReplay {threshold : ℕ → ℕ} {F : ClauseFamily X} :
    Tree threshold F → List FlowerBranch → Option (ClauseFamily X)
  | .leaf f _, _ => some f
  | .branch _ _ heart petals, b::bs =>
      match b with
      | .heart => treeReplay heart bs
      | .petals => treeReplay petals bs
  | .branch _ _ _ _, [] => none

omit [Fintype X] in
theorem treeReplay_leaf_path {threshold : ℕ → ℕ} {F : ClauseFamily X}
    (T : Tree threshold F) {l : List FlowerBranch × ClauseFamily X}
    (hl : l ∈ T.leaves) (tail : List FlowerBranch) :
    treeReplay T (l.1 ++ tail) = some l.2 := by
  induction T generalizing l with
  | leaf f h =>
      simp [Tree.leaves] at hl
      subst l
      rfl
  | branch w hw heart petals ihh ihp =>
      simp only [Tree.leaves, List.mem_append, List.mem_map] at hl
      rcases hl with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
      · simpa [treeReplay] using ihh hp
      · simpa [treeReplay] using ihp hp

omit [Fintype X] in
theorem treeReplay_some_leaf {threshold : ℕ → ℕ} {F G : ClauseFamily X}
    (T : Tree threshold F) (w : List FlowerBranch) (h : treeReplay T w = some G) :
    ∃ l ∈ T.leaves, l.2 = G := by
  induction T generalizing w with
  | leaf f hn =>
      simp [treeReplay] at h
      exact ⟨([], f), by simp [Tree.leaves], h⟩
  | branch v hv heart petals ihh ihp =>
      cases w with
      | nil => simp [treeReplay] at h
      | cons b bs =>
          cases b with
          | heart =>
              obtain ⟨l,hl,he⟩ := ihh bs h
              exact ⟨(.heart::l.1,l.2), by simp [Tree.leaves, List.mem_map, hl],he⟩
          | petals =>
              obtain ⟨l,hl,he⟩ := ihp bs h
              exact ⟨(.petals::l.1,l.2), by simp [Tree.leaves, List.mem_map, hl],he⟩

/-- Every initial cover survives some sparse replay word, and every
successful replay returns a genuine bounded-occurrence leaf.
The statement applies to any tree with the chosen priority, so the
algorithm is free to use a concrete deterministic tie-breaking order. -/
theorem replay_covers {a k : ℕ} (ha : 1 < a) (F : ClauseFamily X)
    (hw : ∀ p ∈ F, p.card ≤ k) (hn : ∀ p ∈ F, p.Nonempty)
    (T : Tree (thresholdFor a) (prune F)) (s : Finset X) :
    Covers F s ↔
      ∃ H ∈ replayMasks (introBudget a k*Fintype.card X) (k*Fintype.card X/a),
        ∃ G, treeReplay T (wordOfMask H) = some G ∧ Covers G s := by
  constructor
  · intro hs
    obtain ⟨l,hl,hc⟩ := (T.covers_leaf_iff s).mp ((covers_prune_iff F s).mpr hs)
    obtain ⟨hd,hr⟩ := T.initial_leaf_budget ha F hw hn l hl
    obtain ⟨H,hH,hword⟩ := exists_mask_of_path l.1 _ hd
    have hr' : rareCount l.1 ≤ k*Fintype.card X/a := by
      apply (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt ha)).mpr
      have hm := (le_div_iff₀ (show (0:ℝ)<a by exact_mod_cast Nat.zero_lt_of_lt ha)).mp hr
      exact_mod_cast hm
    refine ⟨H,mem_filter.mpr ⟨mem_univ _,hH.trans_le hr'⟩,l.2,?_ ,hc⟩
    rw [hword]
    exact treeReplay_leaf_path T hl _
  · rintro ⟨H,hH,G,hG,hc⟩
    obtain ⟨l,hl,he⟩ := treeReplay_some_leaf T _ hG
    exact (covers_prune_iff F s).mp ((T.covers_leaf_iff s).mpr ⟨l,hl,he.symm ▸ hc⟩)

/-- A successful replay has exactly the width and literal-occurrence
bounds required by the grouped-counting algorithm. -/
theorem replay_leaf_bounds {a k : ℕ} (ha : 1 < a) (F : ClauseFamily X)
    (hw : ∀ p ∈ F, p.card ≤ k) (hn : ∀ p ∈ F, p.Nonempty)
    (T : Tree (thresholdFor a) (prune F)) (w : List FlowerBranch) (G : ClauseFamily X)
    (hG : treeReplay T w = some G) :
    (∀ p ∈ G, p.card ≤ k) ∧ ∀ x : X,
      (G.filter fun p => x ∈ p).card ≤ ∑ l ∈ Icc 1 k, thresholdFor a (l-1) := by
  obtain ⟨l,hl,rfl⟩ := treeReplay_some_leaf T _ hG
  obtain ⟨A,hA,hNF⟩ := T.history_of_leaf ha (history_initial _ F k hw hn) hl
  exact ⟨hA.width,leaf_occurrence_bound ha _ hA.width hA.noEmpty hNF⟩

end TruthMines.Core.Complexity.SubexponentialSAT
