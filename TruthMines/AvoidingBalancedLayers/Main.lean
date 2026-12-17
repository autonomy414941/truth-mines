import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Balanced inverse-image layers and avoiding words

An incidence measure with uniform state marginals cannot leave a fixed
cardinality layer by growth alone. Transitive permutation orbits supply such
a measure, yielding quadratic pair avoidance without a rank hypothesis.
-/

namespace TruthMines.AvoidingBalancedLayers
open Finset
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

def pull (b : Q → Q) (S : Finset Q) : Finset Q := univ.filter fun x => b x ∈ S

def cover (E : Finset (Finset Q)) (c : Finset Q → ℚ) : Prop :=
  ∀ x : Q, ∑ S ∈ E with x ∈ S, c S = 1

lemma balanced_sum (E : Finset (Finset Q)) (c : Finset Q → ℚ) (h : cover E c)
    (b : Q → Q) : ∑ S ∈ E, c S * (pull b S).card = Fintype.card Q := by
  classical
  have hcard (S : Finset Q) : ((pull b S).card : ℚ) =
      ∑ x : Q, if b x ∈ S then (1 : ℚ) else 0 := by
    rw [← sum_filter]
    simp [pull]
  simp only [hcard,mul_sum]
  rw [sum_comm]
  apply Eq.trans (sum_congr rfl fun x _ => ?_) (by simp : (∑ _x : Q, (1 : ℚ)) = _)
  simp only [mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  exact h (b x)

lemma balanced_pulls_exact (E : Finset (Finset Q)) (c : Finset Q → ℚ)
    (hc : ∀ S ∈ E, 0 ≤ c S) (h : cover E c) (k : ℕ)
    (hsize : ∀ S ∈ E, S.card = k) (b : Q → Q)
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
  rw [balanced_sum E c h, balanced_sum E c h] at ht
  exact lt_irrefl _ ht


def push (E : Finset (Finset Q)) (c : Finset Q → ℚ) (b : Q → Q) (T : Finset Q) : ℚ :=
  ∑ S ∈ E with pull b S = T, c S

lemma push_nonneg (E : Finset (Finset Q)) (c : Finset Q → ℚ) (b : Q → Q)
    (hc : ∀ S ∈ E, 0 ≤ c S) (T : Finset Q) : 0 ≤ push E c b T := by
  apply sum_nonneg
  intro S hS
  exact hc S (mem_filter.mp hS).1

lemma push_pos (E : Finset (Finset Q)) (c : Finset Q → ℚ) (b : Q → Q)
    (hc : ∀ S ∈ E, 0 ≤ c S) (S : Finset Q) (hS : S ∈ E) (hp : 0 < c S) :
    0 < push E c b (pull b S) := by
  apply lt_of_lt_of_le hp
  exact single_le_sum (fun U hU => hc U (mem_filter.mp hU).1)
    (mem_filter.mpr ⟨hS, rfl⟩)

lemma push_cover (E : Finset (Finset Q)) (c : Finset Q → ℚ) (b : Q → Q)
    (hc : ∀ S ∈ E, 0 ≤ c S) (h : cover E c)
    (maps : ∀ S ∈ E, 0 < c S → pull b S ∈ E) : cover E (push E c b) := by
  intro x
  change ∑ T ∈ E with x ∈ T, ∑ S ∈ E with pull b S = T, c S = 1
  simp only [sum_filter]
  calc
    _ = ∑ T ∈ E, ∑ S ∈ E, if x ∈ T then (if pull b S = T then c S else 0) else 0 := by
      apply sum_congr rfl
      intro T _
      by_cases hx : x ∈ T <;> simp [hx]
    _ = ∑ S ∈ E, ∑ T ∈ E, if x ∈ T then (if pull b S = T then c S else 0) else 0 :=
      sum_comm
    _ = 1 := by
      rw [← h (b x), sum_filter]
      apply sum_congr rfl
      intro S hS
      by_cases hp : 0 < c S
      · have heq (T : Finset Q) :
            (if x ∈ T then (if pull b S = T then c S else 0) else 0) =
            (if pull b S = T then (if x ∈ pull b S then c S else 0) else 0) := by
          by_cases eq : pull b S = T <;> simp [eq]
        simp_rw [heq]
        have es (T : Finset Q) : pull b S = T ↔ T = pull b S := eq_comm
        simp_rw [es]
        rw [sum_ite_eq', ite_eq_left (maps S hS hp)]
        simp [pull]
      · have hz : c S = 0 := le_antisymm (le_of_not_gt hp) (hc S hS)
        simp [hz]

def walk {α : Type*} (b : α → Q → Q) (S : Finset Q) (w : List α) : Finset Q :=
  w.foldl (fun T a => pull (b a) T) S

lemma balanced_positive_invariant {α : Type*} (E : Finset (Finset Q)) (k : ℕ)
    (b : α → Q → Q)
    (sizes : ∀ S ∈ E, S.card = k)
    (no_shrink : ∀ (S : Finset Q), S ∈ E → ∀ a, k ≤ (pull (b a) S).card)
    (closed : ∀ (S : Finset Q), S ∈ E → ∀ a, (pull (b a) S).card = k → pull (b a) S ∈ E)
    (c : Finset Q → ℚ) (hc : ∀ S ∈ E, 0 ≤ c S) (he : cover E c)
    (S : Finset Q) (hS : S ∈ E) (hp : 0 < c S) (w : List α) :
    walk b S w ∈ E := by
  induction w generalizing S c with
  | nil => exact hS
  | cons a w ih =>
    have maps (U : Finset Q) (hU : U ∈ E) (hpos : 0 < c U) : pull (b a) U ∈ E :=
      closed U hU a (balanced_pulls_exact E c hc he k sizes (b a)
        (fun T hT => no_shrink T hT a) U hU hpos)
    exact ih (push E c (b a)) (fun T _ => push_nonneg E c (b a) hc T)
      (push_cover E c (b a) hc he maps) (pull (b a) S) (maps S hS hp)
      (push_pos E c (b a) hc S hS hp)


@[simp] lemma mem_pull {b : Q → Q} {S : Finset Q} {x : Q} :
    x ∈ pull b S ↔ b x ∈ S := by simp [pull]

lemma pull_injective (e : Q ≃ Q) : Function.Injective (pull e) := by
  intro S T h
  ext x
  have h' : e.symm x ∈ pull e S ↔ e.symm x ∈ pull e T := by rw [h]
  simpa using h'

lemma pull_card (e : Q ≃ Q) (S : Finset Q) : (pull e S).card = S.card := by
  have id : (pull e S).image e = S := by
    ext x
    simp only [mem_image,mem_pull]
    constructor
    · rintro ⟨y,h,rfl⟩
      exact h
    · intro h
      exact ⟨e.symm x, by simpa, e.apply_symm_apply x⟩
  calc
    (pull e S).card = ((pull e S).image e).card := (card_image_of_injective _ e.injective).symm
    _ = S.card := congrArg Finset.card id

@[simp] lemma walk_nil {α : Type*} (b : α → Q → Q) (S : Finset Q) :
    walk b S [] = S := rfl

@[simp] lemma walk_cons {α : Type*} (b : α → Q → Q) (S : Finset Q) (a : α) (w : List α) :
    walk b S (a :: w) = walk b (pull (b a) S) w := rfl

@[simp] lemma walk_append {α : Type*} (b : α → Q → Q) (S : Finset Q) (u v : List α) :
    walk b S (u ++ v) = walk b (walk b S u) v := by simp [walk,List.foldl_append]

noncomputable def orbit {α : Type*} (p : α → Q ≃ Q) (S : Finset Q) :
    Finset (Finset Q) :=
  open Classical in univ.filter fun T => ∃ w : List α, walk (fun a => (p a : Q → Q)) S w = T

@[simp] lemma mem_orbit {α : Type*} {p : α → Q ≃ Q} {S T : Finset Q} :
    T ∈ orbit p S ↔ ∃ w : List α, walk (fun a => (p a : Q → Q)) S w = T := by
  classical
  simp [orbit]

lemma orbit_closed {α : Type*} (p : α → Q ≃ Q) (S T : Finset Q) (hT : T ∈ orbit p S)
    (a : α) : pull (p a) T ∈ orbit p S := by
  obtain ⟨w,hw⟩ := mem_orbit.mp hT
  exact mem_orbit.mpr ⟨w ++ [a], by simp [hw]⟩

lemma orbit_image {α : Type*} (p : α → Q ≃ Q) (S : Finset Q) (a : α) :
    (orbit p S).image (pull (p a)) = orbit p S := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro T t
    obtain ⟨U,hU,rfl⟩ := mem_image.mp t
    exact orbit_closed p S U hU a
  · rw [card_image_of_injective _ (pull_injective (p a))]

def countAt (E : Finset (Finset Q)) (x : Q) : ℕ := (E.filter fun T => x ∈ T).card

lemma orbit_count_step {α : Type*} (p : α → Q ≃ Q) (S : Finset Q) (a : α) (x : Q) :
    countAt (orbit p S) (p a x) = countAt (orbit p S) x := by
  let X := (orbit p S).filter fun T => p a x ∈ T
  let Y := (orbit p S).filter fun T => x ∈ T
  have he : X.image (pull (p a)) = Y := by
    ext T
    constructor
    · intro h
      obtain ⟨U,hU,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨orbit_closed p S U (mem_filter.mp hU).1 a,
        mem_pull.mpr (mem_filter.mp hU).2⟩
    · intro h
      have hh : T ∈ (orbit p S).image (pull (p a)) := by
        rw [orbit_image]
        exact (mem_filter.mp h).1
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hh
      exact mem_image.mpr ⟨U,mem_filter.mpr ⟨hU,mem_pull.mp (mem_filter.mp h).2⟩,rfl⟩
  change X.card = Y.card
  rw [← he,card_image_of_injective _ (pull_injective (p a))]

def forward {α : Type*} (p : α → Q ≃ Q) (x : Q) (w : List α) : Q :=
  w.foldl (fun z a => p a z) x

omit [Fintype Q] [DecidableEq Q] in
lemma forward_injective {α : Type*} (p : α → Q ≃ Q) (w : List α) :
    Function.Injective fun x => forward p x w := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons a w ih =>
    intro x y h
    exact (p a).injective (ih h)

lemma orbit_count_word {α : Type*} (p : α → Q ≃ Q) (S : Finset Q) (x : Q) (w : List α) :
    countAt (orbit p S) (forward p x w) = countAt (orbit p S) x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change countAt (orbit p S) (forward p (p a x) w) = _
    rw [ih,orbit_count_step]

theorem orbit_cover {α : Type*} (p : α → Q ≃ Q) (S : Finset Q) (x : Q) (hx : x ∈ S)
    (trans : ∀ u v : Q, ∃ w : List α, forward p u w = v) :
    ∃ c : ℚ, 0 < c ∧ cover (orbit p S) (fun _ => c) := by
  let d := countAt (orbit p S) x
  have hd : 0 < d := card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_orbit.mpr ⟨[],rfl⟩,hx⟩⟩
  refine ⟨1 / (d : ℚ),by positivity,?_⟩
  intro y
  obtain ⟨w,hw⟩ := trans x y
  have he : ((orbit p S).filter (fun T => y ∈ T)).card = d := by
    have H := orbit_count_word p S x w
    rw [hw] at H
    exact H
  rw [sum_const,he,nsmul_eq_mul]
  field_simp


section SizeLayer
variable {α : Type*} (b : α → Q → Q) (k : ℕ)

def stays (S : Finset Q) : List α → Prop
  | [] => True
  | a :: w => (pull (b a) S).card = k ∧ stays (pull (b a) S) w

@[simp] lemma stays_nil (S : Finset Q) : stays b k S [] := trivial
@[simp] lemma stays_cons (S : Finset Q) (a : α) (w : List α) :
    stays b k S (a :: w) ↔ (pull (b a) S).card = k ∧ stays b k (pull (b a) S) w := Iff.rfl

lemma stays_append (S : Finset Q) (u v : List α) :
    stays b k S (u ++ v) ↔ stays b k S u ∧ stays b k (walk b S u) v := by
  induction u generalizing S with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append,stays_cons,walk_cons,ih, and_assoc]

lemma stays_card (S : Finset Q) (hS : S.card = k) (w : List α) (h : stays b k S w) :
    (walk b S w).card = k := by
  induction w generalizing S with
  | nil => simpa
  | cons a w ih => exact ih _ ((stays_cons b k S a w).mp h).1 ((stays_cons b k S a w).mp h).2

theorem steer_layer (T : Finset Q) (X : Finset (Finset Q))
    (hX : X ⊆ (univ : Finset Q).powersetCard k)
    (h : ∃ S ∈ X, ∃ w : List α, stays b k S w ∧ walk b S w = T) :
    ∃ S ∈ X, ∃ w : List α, stays b k S w ∧ walk b S w = T ∧
      w.length + X.card ≤ ((univ : Finset Q).powersetCard k).card := by
  by_cases ht : T ∈ X
  · exact ⟨T,ht,[],trivial,rfl,by simpa using card_le_card hX⟩
  have edge : ∃ S ∈ X, ∃ a : α, (pull (b a) S).card = k ∧ pull (b a) S ∉ X := by
    by_contra! no
    obtain ⟨S,hS,w,hst,rfl⟩ := h
    apply ht
    induction w generalizing S with
    | nil => exact hS
    | cons a w ih =>
      have hc : pull (b a) S ∈ X := no S hS a ((stays_cons b k S a w).mp hst).1
      exact ih _ hc ((stays_cons b k S a w).mp hst).2 (by simpa using ht)
  obtain ⟨S,hS,a,ha,hna⟩ := edge
  have he : (insert (pull (b a) S) X).card = X.card + 1 :=
    card_insert_of_notMem hna
  have hsub : X ⊆ insert (pull (b a) S) X := subset_insert _ _
  have hsub' : insert (pull (b a) S) X ⊆ (univ : Finset Q).powersetCard k := by
    intro U hU
    rcases mem_insert.mp hU with rfl | hU
    · simp [ha]
    · exact hX hU
  obtain ⟨U,hU,w,hw,hT,hl⟩ :=
    steer_layer T (insert (pull (b a) S) X) hsub' (h.imp fun V hV => ⟨hsub hV.1,hV.2⟩)
  rw [he] at hl
  rcases mem_insert.mp hU with rfl | hU
  · exact ⟨S,hS,a :: w,⟨ha,hw⟩,hT,by rw [List.length_cons]; omega⟩
  · exact ⟨U,hU,w,hw,hT,by omega⟩
termination_by ((univ : Finset Q).powersetCard k).card - X.card
decreasing_by
  have := card_le_card hsub'
  omega

noncomputable def layerReach (S : Finset Q) : Finset (Finset Q) :=
  open Classical in ((univ : Finset Q).powersetCard k).filter fun T =>
    ∃ w : List α, stays b k S w ∧ walk b S w = T

@[simp] lemma mem_layerReach {S T : Finset Q} :
    T ∈ layerReach b k S ↔ T.card = k ∧ ∃ w : List α, stays b k S w ∧ walk b S w = T := by
  classical
  simp [layerReach]

lemma layerReach_short {S T : Finset Q} (hS : S.card = k) (hT : T ∈ layerReach b k S) :
    ∃ w : List α, stays b k S w ∧ walk b S w = T ∧
      w.length + 1 ≤ (Fintype.card Q).choose k := by
  have hsub : ({S} : Finset (Finset Q)) ⊆ (univ : Finset Q).powersetCard k := by simp [hS]
  obtain ⟨U,hU,w,hw,he,hl⟩ := steer_layer b k T {S} hsub
    ⟨S,mem_singleton_self _, (mem_layerReach b k).mp hT |>.2⟩
  obtain rfl := mem_singleton.mp hU
  exact ⟨w,hw,he,by simpa using hl⟩

lemma layerReach_closed {S T : Finset Q} (hT : T ∈ layerReach b k S) (a : α)
    (ha : (pull (b a) T).card = k) : pull (b a) T ∈ layerReach b k S := by
  obtain ⟨_, w, hw, rfl⟩ := (mem_layerReach b k).mp hT
  exact (mem_layerReach b k).mpr ⟨ha,w ++ [a], (stays_append b k S w [a]).mpr
    ⟨hw,⟨ha,trivial⟩⟩,by simp⟩

end SizeLayer

section Shrink
variable {α : Type*} (b : α → Q → Q) (S : Finset Q) (k : ℕ)

theorem shrink_if_balanced (hS : S.card = k) (hk : k ≠ 0)
    (c : Finset Q → ℚ) (hc : ∀ T ∈ layerReach b k S, 0 ≤ c T)
    (hcov : cover (layerReach b k S) c) (hp : 0 < c S)
    (hav : ∃ w : List α, walk b S w = ∅) :
    ∃ w : List α, w.length ≤ (Fintype.card Q).choose k ∧ (walk b S w).card < k := by
  classical
  have hs : S ∈ layerReach b k S := (mem_layerReach b k).mpr ⟨hS,[],trivial,rfl⟩
  by_cases hex : ∃ T ∈ layerReach b k S, ∃ a : α, (pull (b a) T).card < k
  · obtain ⟨T,hT,a,ha⟩ := hex
    obtain ⟨w,_,hw,hLen⟩ := layerReach_short b k hS hT
    exact ⟨w ++ [a],by simpa using hLen,by simpa [hw] using ha⟩
  · push Not at hex
    obtain ⟨w,hw⟩ := hav
    have hh := balanced_positive_invariant (layerReach b k S) k b
      (fun T hT => ((mem_layerReach b k).mp hT).1) hex
      (fun T hT => layerReach_closed b k hT) c hc hcov S hs hp w
    have h0 := ((mem_layerReach b k).mp hh).1
    simp [hw] at h0
    exact False.elim (hk h0.symm)

theorem perm_orbit_subset_layer {β : Type*} (p : β → Q ≃ Q) (inj : β → α)
    (he : ∀ a x, b (inj a) x = p a x) (hS : S.card = k) :
    orbit p S ⊆ layerReach b k S := by
  classical
  intro T hT
  obtain ⟨w,hw⟩ := mem_orbit.mp hT
  have he' (a : β) (U : Finset Q) : pull (b (inj a)) U = pull (p a) U := by
    ext x
    simp [he]
  have walk_eq (U : Finset Q) (v : List β) :
      walk b U (v.map inj) = walk (fun a => (p a : Q → Q)) U v := by
    induction v generalizing U with
    | nil => rfl
    | cons a v ih => simp [ih,he']
  have hstay (U : Finset Q) (hU : U.card = k) (v : List β) :
      stays b k U (v.map inj) := by
    induction v generalizing U with
    | nil => trivial
    | cons a v ih =>
      have hcard : (pull (b (inj a)) U).card = k := by rw [he', pull_card, hU]
      exact ⟨hcard,ih _ hcard⟩
  have ht : walk b S (w.map inj) = T := (walk_eq S w).trans hw
  exact (mem_layerReach b k).mpr ⟨ht ▸ stays_card b k S hS (w.map inj) (hstay S hS w),
    w.map inj, hstay S hS w, ht⟩

theorem perm_shrink {β : Type*} (p : β → Q ≃ Q) (inj : β → α)
    (he : ∀ a x, b (inj a) x = p a x)
    (trans : ∀ x y : Q, ∃ w, forward p x w = y)
    (hS : S.card = k) (hk : k ≠ 0) (hav : ∃ w : List α, walk b S w = ∅) :
    ∃ w : List α, w.length ≤ (Fintype.card Q).choose k ∧ (walk b S w).card < k := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨c,hc,hcov⟩ := orbit_cover p S x hx trans
  let d (T : Finset Q) : ℚ := if T ∈ orbit p S then c else 0
  have hsub := perm_orbit_subset_layer b S k p inj he hS
  have hc' : cover (layerReach b k S) d := by
    intro y
    rw [← hcov y]
    have hsmall : ((orbit p S).filter fun T => y ∈ T) ⊆
        (layerReach b k S).filter (fun T => y ∈ T) := by
      intro T hT
      exact mem_filter.mpr ⟨hsub (mem_filter.mp hT).1,(mem_filter.mp hT).2⟩
    rw [← sum_subset hsmall (fun T hT hn => ?_)]
    · apply sum_congr rfl
      intro T hT
      change (if T ∈ orbit p S then c else 0) = c
      rw [ite_eq_left (mem_filter.mp hT).1]
    · have hn' : T ∉ orbit p S := fun hm => hn (mem_filter.mpr ⟨hm,(mem_filter.mp hT).2⟩)
      change (if T ∈ orbit p S then c else 0) = 0
      rw [ite_eq_right hn']
  exact shrink_if_balanced b S k hS hk d (fun T _ => by unfold d; split <;> linarith)
    hc' (by
      change 0 < (if S ∈ orbit p S then c else 0)
      have hsO : S ∈ orbit p S := mem_orbit.mpr ⟨[],rfl⟩
      rw [ite_eq_left hsO]
      exact hc) hav

end Shrink

def run {α : Type*} (b : α → Q → Q) (x : Q) (w : List α) : Q :=
  w.foldl (fun x a => b a x) x

omit [Fintype Q] [DecidableEq Q] in
@[simp] lemma run_nil {α : Type*} (b : α → Q → Q) (x : Q) : run b x [] = x := rfl
omit [Fintype Q] [DecidableEq Q] in
@[simp] lemma run_cons {α : Type*} (b : α → Q → Q) (x : Q) (a : α) (w : List α) :
    run b x (a :: w) = run b (b a x) w := rfl
omit [Fintype Q] [DecidableEq Q] in
@[simp] lemma run_append {α : Type*} (b : α → Q → Q) (x : Q) (u v : List α) :
    run b x (u ++ v) = run b (run b x u) v := by simp [run,List.foldl_append]

lemma mem_walk {α : Type*} (b : α → Q → Q) (S : Finset Q) (w : List α) (x : Q) :
    x ∈ walk b S w ↔ run b x w.reverse ∈ S := by
  induction w generalizing S with
  | nil => simp
  | cons a w ih => simp [ih, List.reverse_cons]

omit [Fintype Q] [DecidableEq Q] in
lemma run_map {α β : Type*} (b : α → Q → Q) (p : β → Q ≃ Q) (inj : β → α)
    (he : ∀ a x, b (inj a) x = p a x) (x : Q) (w : List β) :
    run b x (w.map inj) = forward p x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change run b (b (inj a) x) (w.map inj) = forward p (p a x) w
    rw [he,ih]

lemma some_hole {α : Type*} (b : α → Q → Q) (S : Finset Q) (hS : S.Nonempty)
    (hav : ∃ w : List α, walk b S w = ∅) : ∃ (a : α) (x : Q), ∀ u, b a u ≠ x := by
  classical
  by_contra! full
  have stay (T : Finset Q) (hT : T.Nonempty) (w : List α) : (walk b T w).Nonempty := by
    induction w generalizing T with
    | nil => exact hT
    | cons a w ih =>
      obtain ⟨x,hx⟩ := hT
      obtain ⟨y,hy⟩ := full a x
      exact ih _ ⟨y,mem_pull.mpr (by simpa [hy] using hx)⟩
  obtain ⟨w,hw⟩ := hav
  exact Finset.not_nonempty_empty (hw ▸ stay S hS w)

/-- The quadratic upper bound in the transitive-permutation subclass. -/
theorem avoid_pair_transitive {α β : Type*} (b : α → Q → Q) (p : β → Q ≃ Q)
    (inj : β → α) (he : ∀ a x, b (inj a) x = p a x)
    (trans : ∀ x y : Q, ∃ w, forward p x w = y)
    (S : Finset Q) (hS : S.card = 2)
    (hav : ∃ w : List α, ∀ x, run b x w ∉ S) :
    ∃ w : List α, w.length ≤ (Fintype.card Q).choose 2 + Fintype.card Q ∧
      ∀ x, run b x w ∉ S := by
  classical
  have hv : ∃ w : List α, walk b S w = ∅ := by
    obtain ⟨w,hw⟩ := hav
    refine ⟨w.reverse,eq_empty_iff_forall_notMem.mpr fun x hx => hw x ?_⟩
    simpa [mem_walk] using hx
  obtain ⟨a,m,hm⟩ := some_hole b S (card_pos.mp (by omega)) hv
  obtain ⟨u,hu,hs⟩ := perm_shrink b S 2 p inj he trans hS (by decide) hv
  by_cases he0 : walk b S u = ∅
  · refine ⟨u.reverse,by simpa using (show u.length ≤ (Fintype.card Q).choose 2 + Fintype.card Q from by omega), ?_⟩
    intro x hx
    have hm' := (mem_walk b S u x).mpr hx
    simp [he0] at hm'
  have hc0 := card_pos.mpr (nonempty_iff_ne_empty.mpr he0)
  obtain ⟨z,hz⟩ := card_eq_one.mp (by omega : (walk b S u).card = 1)
  have hzAvoid : ∃ v : List α, walk b {z} v = ∅ := by
    obtain ⟨r,hr⟩ := trans m z
    have hh : walk b {z} (r.map inj).reverse = {m} := by
      ext x
      simp only [mem_walk,List.reverse_reverse,run_map b p inj he,mem_singleton]
      rw [← hr]
      exact (forward_injective p r).eq_iff
    refine ⟨(r.map inj).reverse ++ [a], ?_⟩
    rw [walk_append,hh]
    ext x
    simp [hm]
  obtain ⟨v,hv,hvc⟩ := perm_shrink b {z} 1 p inj he trans (by simp) (by decide) hzAvoid
  have empty : walk b S (u ++ v) = ∅ := by
    rw [walk_append,hz]
    exact card_eq_zero.mp (by omega)
  refine ⟨(u ++ v).reverse,by simp at hv ⊢; omega,?_⟩
  intro x hx
  have hm' := (mem_walk b S (u ++ v) x).mpr hx
  simp [empty] at hm'


/-- Sum of the available cardinality layer sizes. -/
def budget (n k : ℕ) : ℕ := ∑ j ∈ range k, n.choose (j + 1)

lemma budget_step (n k : ℕ) : budget n (k + 1) = budget n k + n.choose (k + 1) :=
  sum_range_succ _ _

lemma budget_mono (n : ℕ) {u v : ℕ} (h : u ≤ v) : budget n u ≤ budget n v :=
  sum_le_sum_of_subset (range_mono h)

/-- If all smaller targets are avoidable, use each decreasing layer only
once. In particular this applies to proper targets of synchronizing
strongly connected automata with a transitive permutation subalphabet. -/
theorem avoid_all_smaller_layers {α β : Type*} (b : α → Q → Q) (p : β → Q ≃ Q)
    (inj : β → α) (he : ∀ a x, b (inj a) x = p a x)
    (trans : ∀ x y : Q, ∃ w, forward p x w = y)
    (S : Finset Q) (hav : ∀ T : Finset Q, T.card ≤ S.card → ∃ w : List α, walk b T w = ∅) :
    ∃ w : List α, w.length ≤ budget (Fintype.card Q) S.card ∧ ∀ x, run b x w ∉ S := by
  have H : ∀ k (T : Finset Q), T.card = k →
      (∀ U : Finset Q, U.card ≤ T.card → ∃ w : List α, walk b U w = ∅) →
      ∃ w : List α, w.length ≤ budget (Fintype.card Q) k ∧ walk b T w = ∅ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro T ht hT
      by_cases hzero : k = 0
      · exact ⟨[], by simp, by simpa using card_eq_zero.mp (ht.trans hzero)⟩
      obtain ⟨v, hv, hlt⟩ := perm_shrink b T k p inj he trans ht hzero (hT T le_rfl)
      let U := walk b T v
      have hU : U.card < k := hlt
      obtain ⟨w,hw,heq⟩ := ih U.card hU U rfl (fun V hV => hT V (by omega))
      have mon : budget (Fintype.card Q) U.card ≤ budget (Fintype.card Q) (k-1) :=
        budget_mono _ (by omega)
      have split : budget (Fintype.card Q) k =
          budget (Fintype.card Q) (k-1) + (Fintype.card Q).choose k := by
        have same : k-1+1 = k := by omega
        simpa only [same] using budget_step (Fintype.card Q) (k-1)
      exact ⟨v ++ w,by simp [split]; omega,by simpa [U] using heq⟩
  obtain ⟨w,hw,hempty⟩ := H S.card S rfl hav
  refine ⟨w.reverse,by simpa using hw,?_⟩
  intro x hx
  have hy := (mem_walk b S w x).mpr hx
  simp [hempty] at hy

#print axioms avoid_all_smaller_layers
end TruthMines.AvoidingBalancedLayers
