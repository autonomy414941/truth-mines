import TruthMines.AvoidingBalancedLayers.Main
import Mathlib.Algebra.Group.Action.Basic

/-!
# Avoidance with block-balanced letters

After each inverse step, average over the finite permutation group to restore
block-constant marginals without losing the actual inverse image from support.
-/

open Finset

namespace TruthMines.AvoidingBalancedLayers
variable {Q : Type*} [Fintype Q] [DecidableEq Q]


variable {G : Type*} [Group G] [Fintype G] [MulAction G Q]

def marginal (E : Finset (Finset Q)) (c : Finset Q → ℚ) (x : Q) : ℚ :=
  ∑ S ∈ E with x ∈ S, c S

def groupInvariant (w : Q → ℚ) : Prop := ∀ (g : G) (x : Q), w (g • x) = w x

lemma pull_mass (E : Finset (Finset Q)) (c : Finset Q → ℚ) (b : Q → Q) :
    ∑ S ∈ E, c S * (pull b S).card = ∑ x, marginal E c (b x) := by
  classical
  have hcard (S : Finset Q) : ((pull b S).card : ℚ) =
      ∑ x : Q, if b x ∈ S then (1 : ℚ) else 0 := by rw [← sum_filter]; simp [pull]
  simp only [hcard,mul_sum,marginal]
  rw [sum_comm]
  apply sum_congr rfl fun x _ => ?_
  simp only [mul_ite,mul_one,mul_zero,sum_filter]

lemma pull_card_exact_mass (E : Finset (Finset Q)) (c : Finset Q → ℚ)
    (hc : ∀ S ∈ E, 0 ≤ c S) (k : ℕ)
    (hsize : ∀ S ∈ E, S.card = k) (b : Q → Q)
    (hbal : (∑ x, marginal E c (b x)) = ∑ x, marginal E c x)
    (hg : ∀ S ∈ E, k ≤ (pull b S).card) :
    ∀ S ∈ E, 0 < c S → (pull b S).card = k := by
  intro S hS hp
  by_contra ne
  have hv : k < (pull b S).card := lt_of_le_of_ne (hg S hS) (Ne.symm ne)
  have ht : (∑ U ∈ E, c U * (pull id U).card) < ∑ U ∈ E, c U * (pull b U).card := by
    apply sum_lt_sum
    · intro U hU
      have hi : pull id U = U := by ext; simp [pull]
      rw [hi,hsize U hU]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hg U hU) (hc U hU)
    · refine ⟨S,hS,?_⟩
      have hi : pull id S = S := by ext; simp [pull]
      rw [hi,hsize S hS]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hv) hp
  rw [pull_mass E c id, pull_mass E c b, hbal] at ht
  exact lt_irrefl _ ht

lemma push_marginal (E : Finset (Finset Q)) (c : Finset Q → ℚ) (b : Q → Q)
    (hc : ∀ S ∈ E, 0 ≤ c S)
    (maps : ∀ S ∈ E, 0 < c S → pull b S ∈ E) (x : Q) :
    marginal E (push E c b) x = marginal E c (b x) := by
  change ∑ T ∈ E with x ∈ T, ∑ S ∈ E with pull b S = T, c S = _
  simp only [sum_filter]
  calc
    _ = ∑ T ∈ E, ∑ S ∈ E, if x ∈ T then (if pull b S = T then c S else 0) else 0 := by
      apply sum_congr rfl
      intro T _
      by_cases hx : x ∈ T <;> simp [hx]
    _ = ∑ S ∈ E, ∑ T ∈ E, if x ∈ T then (if pull b S = T then c S else 0) else 0 :=
      sum_comm
    _ = _ := by
      unfold marginal
      rw [sum_filter]
      apply sum_congr rfl
      intro S hS
      by_cases hp : 0 < c S
      · have hts (T : Finset Q) :
            (if x ∈ T then (if pull b S = T then c S else 0) else 0) =
            (if T = pull b S then (if x ∈ pull b S then c S else 0) else 0) := by
          by_cases e : T = pull b S <;> simp [e, eq_comm]
        simp_rw [hts]
        rw [sum_ite_eq', ite_eq_left (maps S hS hp)]
        simp [pull]
      · have hz : c S = 0 := le_antisymm (le_of_not_gt hp) (hc S hS)
        simp [hz]

def gAverage (E : Finset (Finset Q)) (c : Finset Q → ℚ) (S : Finset Q) : ℚ :=
  ∑ g : G, push E c (fun x => g • x) S

lemma gAverage_nonneg (E : Finset (Finset Q)) (c : Finset Q → ℚ)
    (hc : ∀ S ∈ E, 0 ≤ c S) (T : Finset Q) : 0 ≤ gAverage (G := G) E c T :=
  sum_nonneg fun g _ => push_nonneg E c (fun x => g • x) hc T

lemma gAverage_pos (E : Finset (Finset Q)) (c : Finset Q → ℚ)
    (hc : ∀ S ∈ E, 0 ≤ c S) (T : Finset Q) (hT : T ∈ E) (hp : 0 < c T) :
    0 < gAverage (G := G) E c T := by
  have h := push_pos E c (fun x : Q => (1 : G) • x) hc T hT hp
  have hid : pull (fun x : Q => (1 : G) • x) T = T := by ext; simp
  rw [hid] at h
  exact h.trans_le (single_le_sum
    (fun g _ => push_nonneg E c (fun x => g • x) hc T) (mem_univ (1 : G)))

lemma gAverage_marginal (E : Finset (Finset Q)) (c : Finset Q → ℚ)
    (hc : ∀ S ∈ E, 0 ≤ c S)
    (stable : ∀ (S : Finset Q), S ∈ E → ∀ g : G, pull (fun x => g • x) S ∈ E)
    (x : Q) : marginal E (gAverage (G := G) E c) x = ∑ g : G, marginal E c (g • x) := by
  change (∑ T ∈ E with x ∈ T, gAverage (G := G) E c T) = _
  simp only [gAverage]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  exact push_marginal E c _ hc (fun S hS _ => stable S hS g) x

lemma gAverage_invariant (E : Finset (Finset Q)) (c : Finset Q → ℚ)
    (hc : ∀ S ∈ E, 0 ≤ c S)
    (stable : ∀ (S : Finset Q), S ∈ E → ∀ g : G, pull (fun x => g • x) S ∈ E) :
    groupInvariant (G := G) (marginal E (gAverage (G := G) E c)) := by
  intro g x
  rw [gAverage_marginal E c hc stable, gAverage_marginal E c hc stable]
  simp_rw [← mul_smul]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun t => marginal E c (t • x))


def blockMassPreserving (b : Q → Q) : Prop :=
  ∀ z : Q → ℚ, groupInvariant (G := G) z → (∑ x, z (b x)) = ∑ x, z x

theorem block_positive_invariant {α : Type*} (E : Finset (Finset Q)) (k : ℕ)
    (b : α → Q → Q) (balance : ∀ a, blockMassPreserving (G := G) (b a))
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
      closed U hU a (pull_card_exact_mass E c hc k sizes (b a)
        (balance a (marginal E c) inv) (fun T hT => no_shrink T hT a) U hU hpos)
    have cpos (T : Finset Q) (_ : T ∈ E) : 0 ≤ push E c (b a) T := push_nonneg E c (b a) hc T
    have ht := maps S hS hp
    have pushp := push_pos E c (b a) hc S hS hp
    exact ih (gAverage (G := G) E (push E c (b a)))
      (fun T _ => gAverage_nonneg E _ cpos T)
      (gAverage_invariant E _ cpos stable) (pull (b a) S) ht
      (gAverage_pos E _ cpos _ ht pushp)

theorem block_shrink {α : Type*} (b : α → Q → Q) (S : Finset Q) (k : ℕ) (hS : S.card = k)
    (balance : ∀ a, blockMassPreserving (G := G) (b a))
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
    have hh := block_positive_invariant E k b balance
      (fun T hT => ((mem_layerReach b k).mp hT).1) hs
      (fun T hT => layerReach_closed b k hT) stable
      (gAverage (G := G) E c) (fun T _ => gAverage_nonneg E c hc T)
      (gAverage_invariant E c hc stable) S hm
      (gAverage_pos E c hc S hm (by simp [c])) w
    exact False.elim (hw ((mem_layerReach b k).mp hh).1)

omit [Fintype G] in
lemma stable_of_group_realization {α β : Type*} (b : α → Q → Q) (S : Finset Q) (k : ℕ)
    (p : β → Q ≃ Q) (inj : β → α) (hp : ∀ a x, b (inj a) x = p a x)
    (realizes : ∀ g : G, ∃ w : List β, ∀ x, forward p x w = g • x) :
    ∀ U ∈ layerReach b k S, ∀ g : G, pull (fun x => g • x) U ∈ layerReach b k S := by
  intro U hU g
  obtain ⟨w,hw⟩ := realizes g
  have ida (a : β) (V : Finset Q) : pull (b (inj a)) V = pull (p a) V := by
    ext x
    simp [hp]
  have hlocal (V : Finset Q) (hV : V ∈ layerReach b k S) (z : List β) :
      walk b V (z.map inj) ∈ layerReach b k S := by
    induction z generalizing V with
    | nil => exact hV
    | cons a z ih =>
      have hcard := ((mem_layerReach b k).mp hV).1
      have hP : (pull (b (inj a)) V).card = k := by rw [ida, pull_card,hcard]
      exact ih _ (layerReach_closed b k hV (inj a) hP)
  have ident : pull (fun x => g • x) U = walk b U (w.map inj).reverse := by
    ext x
    simp [mem_walk, run_map b p inj hp,hw]
  rw [ident, ← List.map_reverse]
  exact hlocal U hU w.reverse


omit [DecidableEq Q] [Fintype G] in
theorem blockMassPreserving_of_counts {B : Type*} [Fintype B] [DecidableEq B]
    (block : Q → B)
    (same : ∀ x y : Q, block x = block y → ∃ g : G, g • x = y)
    (b : Q → Q)
    (counts : ∀ i : B, ((univ : Finset Q).filter fun x => block (b x) = i).card =
      ((univ : Finset Q).filter fun x => block x = i).card) :
    blockMassPreserving (G := G) b := by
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
  calc
    (∑ x, z (b x)) = ∑ x, avg (block (b x)) := sum_congr rfl fun x _ => repr (b x)
    _ = ∑ i, (((univ : Finset Q).filter fun x => block (b x) = i).card : ℚ) * avg i :=
      by_block (fun x => block (b x))
    _ = ∑ i, (((univ : Finset Q).filter fun x => block x = i).card : ℚ) * avg i :=
      sum_congr rfl fun i _ => by rw [counts i]
    _ = ∑ x, avg (block x) := (by_block block).symm
    _ = ∑ x, z x := sum_congr rfl fun x _ => (repr x).symm

theorem avoid_pair_block_balanced {α β B : Type*} [Fintype B] [DecidableEq B]
    (b : α → Q → Q) (p : β → Q ≃ Q) (inj : β → α)
    (hp : ∀ a x, b (inj a) x = p a x)
    (realizes : ∀ g : G, ∃ w : List β, ∀ x : Q, forward p x w = g • x)
    (block : Q → B)
    (same : ∀ x y : Q, block x = block y → ∃ g : G, g • x = y)
    (counts : ∀ (a : α) (i : B), ((univ : Finset Q).filter fun x => block (b a x) = i).card =
      ((univ : Finset Q).filter fun x => block x = i).card)
    (strong : ∀ x y : Q, ∃ w : List α, run b x w = y)
    (S : Finset Q) (hS : S.card = 2)
    (hav : ∃ w : List α, ∀ x, run b x w ∉ S) :
    ∃ w : List α, w.length ≤ (Fintype.card Q).choose 2 + Fintype.card Q ∧
      ∀ x, run b x w ∉ S := by
  classical
  have balance (a : α) : blockMassPreserving (G := G) (b a) :=
    blockMassPreserving_of_counts block same (b a) (counts a)
  have stable (T : Finset Q) (k : ℕ) :=
    stable_of_group_realization b T k p inj hp realizes
  have hv : ∃ w : List α, walk b S w = ∅ := by
    obtain ⟨w,hw⟩ := hav
    refine ⟨w.reverse,eq_empty_iff_forall_notMem.mpr fun x hx => hw x ?_⟩
    simpa [mem_walk] using hx
  obtain ⟨a,m,hm⟩ := some_hole b S (card_pos.mp (by omega)) hv
  obtain ⟨u,hu,hs⟩ := block_shrink b S 2 hS balance (stable S 2)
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
  obtain ⟨v,hv,hvc⟩ := block_shrink b {z} 1 (by simp) balance (stable {z} 1) hzExit
  have empty : walk b S (u ++ v) = ∅ := by
    rw [walk_append,hz]
    exact card_eq_zero.mp (by omega)
  refine ⟨(u ++ v).reverse,by simp at hv ⊢; omega,?_⟩
  intro x hx
  have hm' := (mem_walk b S (u ++ v) x).mpr hx
  simp [empty] at hm'

#print axioms avoid_pair_block_balanced
end TruthMines.AvoidingBalancedLayers
