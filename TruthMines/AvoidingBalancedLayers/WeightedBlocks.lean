import TruthMines.AvoidingBalancedLayers.BlockBalanced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Positive letter weights with block-balanced mean

If inverse images never shrink, each letter and each supported set have
nonnegative cardinality excess. A balanced joint average forces every
excess to be zero, even when individual letters do not balance the blocks.
-/

namespace TruthMines.AvoidingBalancedLayers
open Finset
variable {Q G α : Type*} [Fintype Q] [DecidableEq Q]
variable [Group G] [Fintype G] [MulAction G Q] [Fintype α]

def weightBalanced (b : α → Q → Q) (μ : α → ℚ) : Prop :=
  ∀ z : Q → ℚ, groupInvariant (G := G) z →
    (∑ a, μ a * ∑ x, z (b a x)) = (∑ a, μ a) * ∑ x, z x

omit [Fintype G] in
lemma card_exact_weighted (E : Finset (Finset Q)) (c : Finset Q → ℚ)
    (hc : ∀ S ∈ E, 0 ≤ c S) (k : ℕ) (sizes : ∀ S ∈ E, S.card = k)
    (b : α → Q → Q) (μ : α → ℚ) (hμ : ∀ a, 0 < μ a)
    (balance : weightBalanced (G := G) b μ)
    (inv : groupInvariant (G := G) (marginal E c))
    (no_shrink : ∀ S ∈ E, ∀ a, k ≤ (pull (b a) S).card) :
    ∀ S ∈ E, 0 < c S → ∀ a, (pull (b a) S).card = k := by
  intro S hS hp a
  by_contra h
  have hlt : k < (pull (b a) S).card := lt_of_le_of_ne (no_shrink S hS a) (Ne.symm h)
  let K : ℚ := ∑ U ∈ E, c U * k
  have hid : K = ∑ x, marginal E c x := by
    change K = ∑ x, marginal E c (id x)
    rw [← pull_mass E c id]
    unfold K
    apply sum_congr rfl
    intro U hU
    have hi : pull id U = U := by ext; simp
    rw [hi,sizes U hU]
  have le (v : α) : K ≤ ∑ x, marginal E c (b v x) := by
    rw [← pull_mass E c (b v)]
    apply sum_le_sum
    intro U hU
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast no_shrink U hU v) (hc U hU)
  have lt : K < ∑ x, marginal E c (b a x) := by
    rw [← pull_mass E c (b a)]
    apply sum_lt_sum
    · intro U hU
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast no_shrink U hU a) (hc U hU)
    · exact ⟨S,hS,mul_lt_mul_of_pos_left (by exact_mod_cast hlt) hp⟩
  have strict : (∑ v, μ v * K) < ∑ v, μ v * ∑ x, marginal E c (b v x) := by
    apply sum_lt_sum
    · exact fun v _ => mul_le_mul_of_nonneg_left (le v) (hμ v).le
    · exact ⟨a,mem_univ _,mul_lt_mul_of_pos_left lt (hμ a)⟩
  rw [← sum_mul, hid, balance _ inv] at strict
  exact (lt_irrefl _ strict)

theorem weight_positive_invariant (E : Finset (Finset Q)) (k : ℕ)
    (b : α → Q → Q) (μ : α → ℚ) (hμ : ∀ a, 0 < μ a)
    (balance : weightBalanced (G := G) b μ)
    (sizes : ∀ S ∈ E, S.card = k)
    (no_shrink : ∀ (S : Finset Q), S ∈ E → ∀ a, k ≤ (pull (b a) S).card)
    (closed : ∀ (S : Finset Q), S ∈ E → ∀ a, (pull (b a) S).card = k → pull (b a) S ∈ E)
    (stable : ∀ (S : Finset Q), S ∈ E → ∀ g : G, pull (fun x => g • x) S ∈ E)
    (c : Finset Q → ℚ) (hc : ∀ S ∈ E, 0 ≤ c S)
    (inv : groupInvariant (G := G) (marginal E c))
    (S : Finset Q) (hS : S ∈ E) (hp : 0 < c S) (w : List α) : walk b S w ∈ E := by
  induction w generalizing S c with
  | nil => exact hS
  | cons a w ih =>
    have maps (U : Finset Q) (hU : U ∈ E) (hpos : 0 < c U) : pull (b a) U ∈ E :=
      closed U hU a (card_exact_weighted E c hc k sizes b μ hμ balance inv no_shrink U hU hpos a)
    have cpos (T : Finset Q) (_ : T ∈ E) : 0 ≤ push E c (b a) T :=
      push_nonneg E c (b a) hc T
    exact ih (gAverage (G := G) E (push E c (b a)))
      (fun T _ => gAverage_nonneg E _ cpos T)
      (gAverage_invariant E _ cpos stable) (pull (b a) S) (maps S hS hp)
      (gAverage_pos E _ cpos _ (maps S hS hp) (push_pos E c (b a) hc S hS hp)) 

theorem weighted_block_shrink (b : α → Q → Q) (S : Finset Q) (k : ℕ) (hS : S.card = k)
    (μ : α → ℚ) (hμ : ∀ a, 0 < μ a)
    (balance : weightBalanced (G := G) b μ)
    (stable : ∀ T ∈ layerReach b k S, ∀ g : G, pull (fun x => g • x) T ∈ layerReach b k S)
    (exit : ∃ w : List α, (walk b S w).card ≠ k) :
    ∃ w : List α, w.length ≤ (Fintype.card Q).choose k ∧ (walk b S w).card < k := by
  classical
  let E := layerReach b k S
  let c (T : Finset Q) : ℚ := if T = S then 1 else 0
  have hc (T : Finset Q) (_ : T ∈ E) : 0 ≤ c T := by unfold c; split <;> norm_num
  have hm : S ∈ E := (mem_layerReach b k).mpr ⟨hS,[],trivial,rfl⟩
  by_cases hs : ∃ T ∈ E, ∃ a : α, (pull (b a) T).card < k
  · obtain ⟨T,hT,a,ha⟩ := hs
    obtain ⟨w,_,hT',hw⟩ := layerReach_short b k hS hT
    exact ⟨w ++ [a],by simpa using hw,by simpa [hT'] using ha⟩
  · push Not at hs
    obtain ⟨w,hw⟩ := exit
    have hh := weight_positive_invariant E k b μ hμ balance
      (fun T hT => ((mem_layerReach b k).mp hT).1) hs
      (fun T hT => layerReach_closed b k hT) stable
      (gAverage (G := G) E c) (fun T _ => gAverage_nonneg E c hc T)
      (gAverage_invariant E c hc stable) S hm
      (gAverage_pos E c hc S hm (by simp [c])) w
    exact False.elim (hw ((mem_layerReach b k).mp hh).1)

omit [DecidableEq Q] [Fintype G] in
theorem weightBalanced_of_counts {B : Type*} [Fintype B] [DecidableEq B]
    (block : Q → B)
    (same : ∀ x y : Q, block x = block y → ∃ g : G, g • x = y)
    (b : α → Q → Q) (μ : α → ℚ)
    (counts : ∀ i : B, (∑ a, μ a *
      (((univ : Finset Q).filter fun x => block (b a x) = i).card : ℚ)) =
      (∑ a, μ a) * (((univ : Finset Q).filter fun x => block x = i).card : ℚ)) :
    weightBalanced (G := G) b μ := by
  classical
  intro z hz
  let avg (i : B) := if h : ∃ x : Q, block x = i then z h.choose else 0
  have same_val (x y : Q) (h : block x = block y) : z x = z y := by
    obtain ⟨g,hg⟩ := same x y h
    simpa [hg] using (hz g x).symm
  have repr (x : Q) : z x = avg (block x) := by
    have hex : ∃ y : Q, block y = block x := ⟨x,rfl⟩
    simp only [avg,dite_eq_left hex]
    exact same_val x _ hex.choose_spec.symm
  have by_block (f : Q → B) :
      (∑ x, avg (f x)) = ∑ i, (((univ : Finset Q).filter fun x => f x = i).card : ℚ) * avg i := by
    rw [← sum_fiberwise_of_maps_to
      (s := (univ : Finset Q)) (t := (univ : Finset B)) (g := f) (by simp) (fun x => avg (f x))]
    apply sum_congr rfl
    intro i _
    have hi : (∑ x ∈ (univ : Finset Q) with f x = i, avg (f x)) =
        ∑ x ∈ (univ : Finset Q) with f x = i, avg i := by
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    rw [hi,sum_const,nsmul_eq_mul]
  simp_rw [repr,by_block]
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,counts i]

theorem avoid_pair_weighted_blocks {β B : Type*} [Fintype B] [DecidableEq B]
    (b : α → Q → Q) (p : β → Q ≃ Q) (inj : β → α)
    (hp : ∀ a x, b (inj a) x = p a x)
    (realizes : ∀ g : G, ∃ w : List β, ∀ x : Q, forward p x w = g • x)
    (block : Q → B)
    (same : ∀ x y : Q, block x = block y → ∃ g : G, g • x = y)
    (μ : α → ℚ) (hμ : ∀ a, 0 < μ a)
    (counts : ∀ i : B, (∑ a, μ a *
      (((univ : Finset Q).filter fun x => block (b a x) = i).card : ℚ)) =
      (∑ a, μ a) * (((univ : Finset Q).filter fun x => block x = i).card : ℚ))
    (strong : ∀ x y : Q, ∃ w : List α, run b x w = y)
    (S : Finset Q) (hS : S.card = 2)
    (hav : ∃ w : List α, ∀ x, run b x w ∉ S) :
    ∃ w : List α, w.length ≤ (Fintype.card Q).choose 2 + Fintype.card Q ∧
      ∀ x, run b x w ∉ S := by
  classical
  have balance : weightBalanced (G := G) b μ :=
    weightBalanced_of_counts block same b μ counts
  have stable (T : Finset Q) (k : ℕ) :=
    stable_of_group_realization b T k p inj hp realizes
  have hv : ∃ w : List α, walk b S w = ∅ := by
    obtain ⟨w,hw⟩ := hav
    refine ⟨w.reverse,eq_empty_iff_forall_notMem.mpr fun x hx => hw x ?_⟩
    simpa [mem_walk] using hx
  obtain ⟨a,m,hm⟩ := some_hole b S (card_pos.mp (by omega)) hv
  obtain ⟨u,hu,hs⟩ := weighted_block_shrink b S 2 hS μ hμ balance (stable S 2)
    (hv.imp fun w hw => by simp [hw])
  by_cases he0 : walk b S u = ∅
  · refine ⟨u.reverse,by simpa using
      (show u.length ≤ (Fintype.card Q).choose 2 + Fintype.card Q from by omega), ?_⟩
    intro x hx
    have hm' := (mem_walk b S u x).mpr hx
    simp [he0] at hm'
  have hc0 := card_pos.mpr (nonempty_iff_ne_empty.mpr he0)
  obtain ⟨z,hz⟩ := card_eq_one.mp (by omega : (walk b S u).card = 1)
  have hzExit : ∃ v : List α, (walk b {z} v).card ≠ 1 := by
    obtain ⟨r,hr⟩ := strong m z
    by_cases hcard : (walk b {z} r.reverse).card = 1
    · have hm' : m ∈ walk b {z} r.reverse := by simp [mem_walk,hr]
      have hsing : walk b {z} r.reverse = {m} := eq_singleton_iff_unique_mem.mpr
        ⟨hm', fun x hx => card_le_one.mp hcard.le x hx m hm'⟩
      refine ⟨r.reverse ++ [a],?_⟩
      have hemp : pull (b a) {m} = ∅ := by ext x; simp [hm]
      simp [hsing,hemp]
    · exact ⟨r.reverse,hcard⟩
  obtain ⟨v,hv,hvc⟩ := weighted_block_shrink b {z} 1 (by simp) μ hμ balance (stable {z} 1) hzExit
  have empty : walk b S (u ++ v) = ∅ := by
    rw [walk_append,hz]
    exact card_eq_zero.mp (by omega)
  refine ⟨(u ++ v).reverse,by simp at hv ⊢; omega,?_⟩
  intro x hx
  have hm' := (mem_walk b S (u ++ v) x).mpr hx
  simp [empty] at hm'

#print axioms avoid_pair_weighted_blocks
end TruthMines.AvoidingBalancedLayers
