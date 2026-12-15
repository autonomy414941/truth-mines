import TruthMines.SubcubicSynchronization.Reduction

/-!
# Short representatives on orbits of commuting maps

Factor a word in commuting transformations into a short rank-decreasing
part and a part acting by permutations on the image. On each orbit of
ordered pairs in that image one can reproduce the action of the second
part in fewer steps than the size of the orbit.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

variable {Q β : Type*} {B : Automaton Q β}

/-- Pairwise commutation is required only of the maps used as blocks. -/
def Commutes (B : Automaton Q β) : Prop :=
  ∀ (x : Q) (a b : β), B.step (B.step x a) b = B.step (B.step x b) a

lemma Commutes.step (hc : Commutes B) (x : Q) (a : β) (w : List β) :
    B.eval (B.step x a) w = B.step (B.eval x w) a := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => rw [B.eval_cons, hc, ih, B.eval_cons]

lemma Commutes.words (hc : Commutes B) (x : Q) (v w : List β) :
    B.eval (B.eval x v) w = B.eval (B.eval x w) v := by
  induction v generalizing x with
  | nil => rfl
  | cons a v ih => rw [B.eval_cons, ih, hc.step, B.eval_cons]

/-- The subalphabet of blocks occurring in a specified product. -/
def blocks (A : Automaton Q β) (W : List (List β)) : Automaton Q {z // z ∈ W} :=
  ⟨fun x z => A.eval x z.val⟩

lemma blocks_eval (A : Automaton Q β) (W : List (List β)) (x : Q)
    (w : List {z // z ∈ W}) :
    (blocks A W).eval x w = A.eval x (w.map Subtype.val).flatten := by
  induction w generalizing x with
  | nil => rfl
  | cons z w ih =>
    rw [Automaton.eval_cons,ih,List.map_cons,List.flatten_cons,A.eval_append]
    rfl

lemma blocks_length {W : List (List β)} {b : ℕ} (hlen : ∀ z ∈ W, z.length ≤ b)
    (w : List {z // z ∈ W}) : (w.map Subtype.val).flatten.length ≤ b * w.length := by
  induction w with
  | nil => simp
  | cons z w ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ,
      Nat.add_comm _ b]
    exact Nat.add_le_add (hlen z.val z.property) ih

variable [Fintype Q] [DecidableEq Q]

private lemma shift_image (hc : Commutes B) (p : List β) (a : β) :
    B.image (B.image univ p) [a] ⊆ B.image univ p := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := B.mem_image.mp hy
  obtain ⟨x,_,rfl⟩ := B.mem_image.mp hz
  exact B.mem_image.mpr ⟨B.step x a,mem_univ _,hc.step x a p⟩

omit [Fintype Q] in
private lemma swap_image (hc : Commutes B) (R : Finset Q) (a b : β) :
    B.image (B.image R [a]) [b] = B.image (B.image R [b]) [a] := by
  rw [← B.image_append, ← B.image_append]
  ext x
  simp only [B.mem_image,B.eval_append,B.eval_singleton,hc _ a b]

/-- At most one letter of the first part is needed per lost state.
All other letters can be moved to the end and permute the image. -/
theorem Commutes.factor (hc : Commutes B) (w : List β) :
    ∃ p t : List β, (∀ x, B.eval x w = B.eval (B.eval x p) t) ∧
      p.length + #(B.image univ p) ≤ Fintype.card Q ∧
      ∀ a ∈ t, B.image (B.image univ p) [a] = B.image univ p := by
  induction w with
  | nil => exact ⟨[],[],fun _ => rfl,by simp,by simp⟩
  | cons a w ih =>
    obtain ⟨p,t,he,hp,ht⟩ := ih
    by_cases h : B.image (B.image univ p) [a] = B.image univ p
    · refine ⟨p,a :: t,fun x => ?_,hp,?_⟩
      · rw [B.eval_cons, he, hc.step, B.eval_cons]
      · simpa only [List.forall_mem_cons] using And.intro h ht
    · refine ⟨p ++ [a],t,fun x => ?_,?_,?_⟩
      · rw [B.eval_cons, he, hc.step, B.eval_append, B.eval_singleton]
      · have : #(B.image (B.image univ p) [a]) < #(B.image univ p) :=
          lt_of_not_ge fun hf => h (eq_of_subset_of_card_le (shift_image hc p a) hf)
        rw [B.image_append, List.length_append, List.length_singleton]
        omega
      · intro b hb
        rw [B.image_append, swap_image hc, ht b hb]

namespace Orbit

/-- All states reachable from `x` by the given block alphabet. -/
noncomputable def points (B : Automaton Q β) (x : Q) : Finset Q :=
  open Classical in univ.filter fun y => ∃ w, B.eval x w = y

omit [DecidableEq Q] in
@[simp] lemma mem {x y : Q} : y ∈ points B x ↔ ∃ w, B.eval x w = y := by
  classical
  simp [points]

omit [DecidableEq Q] in
lemma self (B : Automaton Q β) (x : Q) : x ∈ points B x := mem.mpr ⟨[],rfl⟩

omit [DecidableEq Q] in
lemma forward {x y : Q} (h : y ∈ points B x) (w : List β) :
    B.eval y w ∈ points B x := by
  obtain ⟨v,rfl⟩ := mem.mp h
  exact mem.mpr ⟨v ++ w,B.eval_append _ _ _⟩

omit [DecidableEq Q] in
lemma subset {x y : Q} (h : y ∈ points B x) : points B y ⊆ points B x := by
  intro z hz
  obtain ⟨w,rfl⟩ := mem.mp hz
  exact forward h _

variable {R : Finset Q}

omit [Fintype Q] in
lemma stable (h : ∀ a, B.image R [a] = R) (w : List β) : B.image R w = R := by
  induction w with
  | nil => exact B.image_nil _
  | cons a w ih =>
    rw [show a :: w = [a] ++ w from rfl, B.image_append, h, ih]

lemma inside (h : ∀ a, B.image R [a] = R) {x : Q} (hx : x ∈ R) :
    points B x ⊆ R := by
  intro y hy
  obtain ⟨w,rfl⟩ := mem.mp hy
  exact stable h w ▸ (B.mem_image.mpr ⟨x,hx,rfl⟩ : B.eval x w ∈ B.image R w)

/-- In the region where the letters are permutations, orbits partition the states. -/
lemma same (h : ∀ a, B.image R [a] = R) {x y : Q} (hx : x ∈ R)
    (hy : y ∈ points B x) : points B y = points B x := by
  refine Subset.antisymm (subset hy) (subset ?_)
  obtain ⟨w,rfl⟩ := mem.mp hy
  have hi : Set.InjOn (fun z => B.eval z w) ↑R :=
    card_image_iff.mp (congrArg Finset.card (stable h w))
  let T := points B (B.eval x w)
  have ht : T ⊆ R := (subset hy).trans (inside h hx)
  have he : B.image T w = T := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr (hi.mono ht)).ge
    intro z hz
    obtain ⟨v,hv,rfl⟩ := B.mem_image.mp hz
    exact forward hv _
  have hm : B.eval x w ∈ B.image T w := by rw [he]; exact self _ _
  obtain ⟨z,hz,heq⟩ := B.mem_image.mp hm
  have hzx : z = x := hi (ht hz) hx heq
  subst z
  exact hz

private def action (B : Automaton Q β) (x : Q) : Automaton ↥(points B x) β :=
  ⟨fun y a => ⟨B.step y a,forward y.property [a]⟩⟩

omit [DecidableEq Q] in
private lemma eval_action (x : Q) (y : ↥(points B x)) (w : List β) :
    ((action B x).eval y w).val = B.eval y.val w := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih => rw [Automaton.eval_cons, ih]; rfl

/-- One short word agrees with the prescribed word throughout an orbit. -/
lemma short (hc : Commutes B) (h : ∀ a, B.image R [a] = R) {x : Q} (hx : x ∈ R)
    (w : List β) : ∃ v : List β, v.length < #(points B x) ∧
      ∀ y ∈ points B x, B.eval y v = B.eval y w := by
  have hs : (action B x).IsStronglyConnected := by
    intro y z
    have hz : z.val ∈ points B y.val := (same h hx y.property).symm ▸ z.property
    obtain ⟨v,hv⟩ := mem.mp hz
    exact ⟨v,Subtype.ext ((eval_action _ _ _).trans hv)⟩
  obtain ⟨v,hv,he⟩ := (action B x).exists_word_le_pred_card hs
    ⟨x,self _ _⟩ ⟨B.eval x w,mem.mpr ⟨w,rfl⟩⟩
  have he' : B.eval x v = B.eval x w :=
    (eval_action _ _ _).symm.trans (congrArg Subtype.val he)
  rw [Fintype.card_coe] at hv
  have : 0 < #(points B x) := card_pos.mpr ⟨_,self _ _⟩
  refine ⟨v,by omega,?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := mem.mp hy
  rw [hc.words x z v, he', hc.words x w z]

end Orbit


/-- Suppose a set of tests costs `D` per success and a word costs the
fixed overhead `L` plus `C` per letter. A prescribed action of any length
can be reproduced separately on disjoint orbits. -/
lemma Orbit.charge {ι : Type*} (hc : Commutes B) {R : Finset Q}
    (h : ∀ a, B.image R [a] = R) (w : List β) (s : Finset ι) (g : ι → Q)
    (hg : ∀ i ∈ s, g i ∈ R) {D L C : ℕ}
    (hb : ∀ t ⊆ s, ∀ v : List β, (∀ i ∈ t, B.eval (g i) v = B.eval (g i) w) →
       D * #t ≤ L + C * v.length) :
    D * #s ≤ L * #s + C * #R := by
  classical
  let f (i : ι) := points B (g i)
  let U := s.image f
  have hd : (↑U : Set (Finset Q)).PairwiseDisjoint id := by
    intro X hX Y hY hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hY
    refine disjoint_left.mpr fun x hx hy => hne ?_
    exact (same h (hg i hi) hx).symm.trans (same h (hg j hj) hy)
  have hu : ∑ X ∈ U, #X ≤ #R := by
    change ∑ X ∈ U, #(id X) ≤ #R
    rw [← card_biUnion hd]
    refine card_le_card ?_
    intro x hx
    obtain ⟨X,hX,hx⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
    exact inside h (hg i hi) hx
  have hs : ∑ X ∈ U, #({i ∈ s | f i = X}) = #s := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
    exact fun i hi => mem_image_of_mem f hi
  calc
    D * #s = ∑ X ∈ U, D * #({i ∈ s | f i = X}) := by rw [← mul_sum, hs]
    _ ≤ ∑ X ∈ U, (L + C * #X) := by
      refine sum_le_sum ?_
      intro X hX
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hX
      obtain ⟨v,hv,he⟩ := short hc h (hg i hi) w
      refine (hb _ (filter_subset _ _) v ?_).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hv.le) _)
      intro j hj
      have hef := (mem_filter.mp hj).2
      have hm : g j ∈ f i := by rw [← hef]; exact self _ _
      exact he _ hm
    _ ≤ L * #s + C * #R := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, Nat.mul_comm #U]
      exact Nat.add_le_add (Nat.mul_le_mul_left L card_image_le) (Nat.mul_le_mul_left C hu)

end TruthMines.SubcubicSynchronization
