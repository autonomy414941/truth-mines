import TruthMines.SubcubicSynchronization.Commuting

/-!
# A uniform loss bound independent of the order of a transformation

In a set with a quadratic charge per loss, even a product of an arbitrary
number of commuting blocks of bounded length, with linear-length words
on either side, can remove only a bounded number of states. This applies
in particular to every power of a short word.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

variable {Q β : Type*} [DecidableEq Q]

/-- Assign one ordered pair to every redundant input, with a common
representative for all inputs with the same output. Reproducing any
subset of these collisions loses at least that many states. -/
private lemma redundant (S : Finset Q) (F : Q → Q) :
    ∃ (s : Finset Q) (g : Q → Q), #s = #S - #(S.image F) ∧ s ⊆ S ∧
      (∀ i ∈ s, F i = F (g i)) ∧
      ∀ t ⊆ s, ∀ G : Q → Q, (∀ i ∈ t, G i = G (g i)) → #t ≤ #S - #(S.image G) := by
  classical
  let r (y : Q) := if h : ∃ x ∈ S, F x = y then h.choose else y
  have hr (y : Q) (hy : y ∈ S.image F) : r y ∈ S ∧ F (r y) = y := by
    have h := mem_image.mp hy
    rw [show r y = h.choose by simp only [r, dite_eq_left h]]
    exact h.choose_spec
  let M := (S.image F).image r
  have hM : M ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (hr y hy).1
  have hc : #M = #(S.image F) := by
    refine card_image_iff.mpr fun x hx y hy he => ?_
    exact (hr x hx).2.symm.trans ((congrArg F he).trans (hr y hy).2)
  refine ⟨S \ M,fun x => r (F x),by rw [card_sdiff_of_subset hM, hc],
    sdiff_subset,fun i hi => (hr _ (mem_image_of_mem F (mem_sdiff.mp hi).1)).2.symm,?_⟩
  intro t ht G hg
  have hsub : t ⊆ S := ht.trans sdiff_subset
  have hG : S.image G ⊆ (S \ t).image G := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases h : x ∈ t
    · have hm : r (F x) ∈ M := mem_image_of_mem r (mem_image_of_mem F hx)
      exact mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hM hm,fun ha => (mem_sdiff.mp (ht ha)).2 hm⟩,
        (hg x h).symm⟩
    · exact mem_image_of_mem G (mem_sdiff.mpr ⟨hx,h⟩)
  have := (card_le_card hG).trans card_image_le
  rw [card_sdiff_of_subset hsub] at this
  have := card_le_card hsub
  omega

variable {B : Automaton Q β}

private def pairAction (B : Automaton Q β) : Automaton (Q × Q) β :=
  ⟨fun z a => (B.step z.1 a, B.step z.2 a)⟩

omit [DecidableEq Q] in
private lemma pairs_eval (B : Automaton Q β) (z : Q × Q) (w : List β) :
    (pairAction B).eval z w = (B.eval z.1 w, B.eval z.2 w) := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih => rw [Automaton.eval_cons,ih]; rfl

private lemma pairs_stable {R : Finset Q} (h : ∀ a, B.image R [a] = R) (a : β) :
    (pairAction B).image (R ×ˢ R) [a] = R ×ˢ R := by
  ext ⟨x,y⟩
  rw [Automaton.mem_image, mem_product, ← h a, B.mem_image, B.mem_image, h a]
  constructor
  · rintro ⟨⟨u,v⟩,huv,he⟩
    rw [pairs_eval,Prod.mk.injEq] at he
    exact ⟨⟨u,(mem_product.mp huv).1,he.1⟩,⟨v,(mem_product.mp huv).2,he.2⟩⟩
  · rintro ⟨⟨u,hu,hx⟩,⟨v,hv,hy⟩⟩
    exact ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,(pairs_eval B (u,v) [a]).trans (Prod.ext hx hy)⟩

variable [Fintype Q]

private lemma permutation_loss {S R : Finset Q} {D L C : ℕ}
    (hc : Commutes B) (h : ∀ a, B.image R [a] = R)
    (p q : Q → Q) (hp : ∀ x, p x ∈ R)
    (hb : ∀ v, D * (#S - #(S.image fun x => q (B.eval (p x) v))) ≤ L + C * v.length)
    (w : List β) :
    D * (#S - #(S.image fun x => q (B.eval (p x) w))) ≤ L * #S + C * (#R)^2 := by
  obtain ⟨s,g,hs,hsub,he,hg⟩ := redundant S fun x => q (B.eval (p x) w)
  have hcomm : Commutes (pairAction B) :=
    fun z a b => Prod.ext (hc z.1 a b) (hc z.2 a b)
  rw [← hs, sq, ← card_product]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left L (card_le_card hsub)) _)
  refine Orbit.charge hcomm (pairs_stable h) w s (fun x => (p x,p (g x)))
    (fun x _ => mem_product.mpr ⟨hp _,hp _⟩) ?_
  intro t ht v hv
  refine le_trans (Nat.mul_le_mul_left D (hg t ht _ ?_)) (hb v)
  intro x hx
  have hh := hv x hx
  rw [pairs_eval,pairs_eval,Prod.mk.injEq] at hh
  exact (congrArg q hh.1).trans ((he _ (ht hx)).trans (congrArg q hh.2).symm)


/-- If every product of commuting maps satisfies a linear loss budget,
one also has a uniform budget, even in a fixed context `p` and `q`. -/
theorem Commutes.loss {S : Finset Q} {D L C : ℕ} (hc : Commutes B)
    (p q : Q → Q)
    (hb : ∀ v, D * (#S - #(S.image fun x => q (B.eval (p x) v))) ≤ L + C * v.length)
    (w : List β) :
    D * (#S - #(S.image fun x => q (B.eval (p x) w))) ≤
      Fintype.card Q * (L + C * Fintype.card Q) := by
  obtain ⟨a,t,he,ha,ht⟩ := hc.factor w
  let R := B.image univ a
  let E : Automaton Q {b // b ∈ t} := ⟨fun x b => B.step x b.val⟩
  have hc' : Commutes E := fun x b c => hc x b.val c.val
  have h : ∀ b, E.image R [b] = R := fun b => ht b.val b.property
  have hE (x : Q) (v : List {b // b ∈ t}) :
      E.eval x v = B.eval x (v.map Subtype.val) := by
    induction v generalizing x with
    | nil => rfl
    | cons b v ih => rw [E.eval_cons,ih]; rfl
  let f (x : Q) := B.eval (p x) a
  have hf (x : Q) : f x ∈ R := B.mem_image.mpr ⟨p x,mem_univ _,rfl⟩
  have hb' (v : List {b // b ∈ t}) :
      D * (#S - #(S.image fun x => q (E.eval (f x) v))) ≤
        L + C * a.length + C * v.length := by
    simp only [hE,f,← B.eval_append]
    simpa only [List.length_append,List.length_map,Nat.mul_add,← Nat.add_assoc]
      using hb (a ++ v.map Subtype.val)
  have he' (x : Q) : B.eval (p x) w = E.eval (f x) t.attach := by
    rw [hE, List.attach_map_subtype_val, he]
  simp only [he']
  let n := Fintype.card Q
  calc
    _ ≤ (L + C * a.length) * #S + C * (#R)^2 := permutation_loss hc' h f q hf hb' t.attach
    _ ≤ (L + C * a.length) * n + C * (n * #R) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_univ _))
        (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul_right _ (card_le_univ _)))
    _ = n * (L + C * (a.length + #R)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left C ha) _)

variable {α : Type*} {A : Automaton Q α} {S : Finset Q} {k : ℕ}

/-- An arbitrarily long commuting section with blocks of length at most
`b` and context of length at most `l*n` loses at most `k*(l+b)` states. -/
theorem Slow.commuting (H : Slow A k S) (u v : List α) (W : List (List α)) {b : ℕ}
    (hlen : ∀ z ∈ W, z.length ≤ b)
    (hc : ∀ z ∈ W, ∀ t ∈ W, ∀ x, A.eval (A.eval x z) t = A.eval (A.eval x t) z) :
    Fintype.card Q * (#S - #(A.image S (u ++ W.flatten ++ v))) ≤
      k * (u.length + v.length + b * Fintype.card Q) := by
  let E : Automaton Q {z // z ∈ W} := ⟨fun x z => A.eval x z.val⟩
  have hc' : Commutes E := fun x z t => hc z.val z.property t.val t.property x
  have he (x : Q) (w : List {z // z ∈ W}) :
      E.eval x w = A.eval x (w.map Subtype.val).flatten := by
    induction w generalizing x with
    | nil => rfl
    | cons z w ih => rw [E.eval_cons, ih,List.map_cons,List.flatten_cons,A.eval_append]
  have hl (w : List {z // z ∈ W}) : (w.map Subtype.val).flatten.length ≤ b * w.length := by
    induction w with
    | nil => simp
    | cons z w ih =>
      rw [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ,
        Nat.add_comm _ b]
      exact Nat.add_le_add (hlen z.val z.property) ih
  let p x := A.eval x u
  let q x := A.eval x v
  let n := Fintype.card Q
  have h (w : List {z // z ∈ W}) :
      n^2 * (#S - #(S.image fun x => q (E.eval (p x) w))) ≤
        k * (u.length + v.length) + k * b * w.length := by
    simp only [p,q,he,← A.eval_append]
    refine le_trans (H _) ?_
    rw [List.length_append,List.length_append, Nat.mul_assoc k b, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by have := hl w; omega)
  rcases Nat.eq_zero_or_pos n with hz|hz
  · change n * _ ≤ _
    rw [hz,zero_mul]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ hz
  have hm := hc'.loss p q h W.attach
  simpa only [p,q,he,List.attach_map_subtype_val,← A.eval_append,Automaton.image,n,sq,Nat.mul_assoc,
    Nat.mul_add] using hm

/-- The order and transient depth of the repeated word do not occur in the bound. -/
theorem Slow.powers (H : Slow A k S) (u z v : List α) (m : ℕ) :
    Fintype.card Q * (#S - #(A.image S (u ++ (List.replicate m z).flatten ++ v))) ≤
      k * (u.length + v.length + z.length * Fintype.card Q) := by
  refine H.commuting u v _ ?_ ?_
  · intro y hy
    rw [(List.mem_replicate.mp hy).2]
  · intro y hy t ht x
    rw [(List.mem_replicate.mp hy).2,(List.mem_replicate.mp ht).2]

end TruthMines.SubcubicSynchronization
