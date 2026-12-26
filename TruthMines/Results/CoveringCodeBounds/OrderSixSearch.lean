module

public import TruthMines.Results.CoveringCodeBounds.OrderSixNormalization

/-!
# Kernel search for the order-six obstruction

Encode a permutation by the 36-bit mask of its graph. After normalization
we know the positions of symbol zero in both squares. For each remaining
symbol, generate permutations with the prescribed image of zero, disjoint
from the first graph of their own square and meeting the opposite first
graph once. Search for five disjoint choices on each side, requiring each
new graph on the second side to meet all five graphs on the first side.

Only completeness is needed. A valid array survives every test, whereas
the two closed Boolean searches both return false by kernel reduction.
-/

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds.OrderSix

private def bit (r c : ℕ) := (1 : ℕ) <<< (6*r+c)

private def segment (p : X → X) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if h : r < 6 then bit r (p ⟨r,h⟩) ||| segment p (r+1) k else 0

private def mask (p : X → X) := segment p 0 6

private theorem segment_bit (p : X → X) (r k n : ℕ) (h : r+k ≤ 6) :
    (segment p r k).testBit n = true ↔
      ∃ x : X, r ≤ x.val ∧ x.val < r+k ∧ 6*x.val+(p x).val = n := by
  induction k generalizing r with
  | zero =>
    simp only [segment,Nat.zero_testBit, Bool.false_eq_true, Nat.add_zero]
    exact iff_of_false id (fun ⟨_,h₁,h₂,_⟩ => h₂.not_ge h₁)
  | succ k ih =>
    have hr : r < 6 := by omega
    rw [segment, dite_eq_left hr, Nat.testBit_or, Bool.or_eq_true, bit, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_iff, ih _ (by omega)]
    constructor
    · rintro (e | ⟨x,hx,hx',e⟩)
      · exact ⟨⟨r,hr⟩,le_rfl,by simp,e⟩
      · exact ⟨x,by omega,by omega,e⟩
    · rintro ⟨x,hx,hx',e⟩
      rcases hx.eq_or_lt with he | hl
      · left
        rwa [show (⟨r,hr⟩ : X) = x from Fin.ext he, he]
      · exact .inr ⟨x,by omega,by omega,e⟩

private theorem mask_bit (p : X → X) (n : ℕ) :
    (mask p).testBit n = true ↔ ∃ x : X, 6*x.val+(p x).val = n := by
  rw [mask, segment_bit _ _ _ _ le_rfl]
  simp [X]

private theorem common (p q : X → X) (n : ℕ) :
    (mask p &&& mask q).testBit n = true ↔
      ∃ x : X, p x = q x ∧ 6*x.val+(p x).val = n := by
  rw [Nat.testBit_and, Bool.and_eq_true, mask_bit, mask_bit]
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have e : y = x := by apply Fin.ext; omega
    subst y
    exact ⟨x,by apply Fin.ext; omega,hx⟩
  · rintro ⟨x,h,e⟩
    exact ⟨⟨x,e⟩,⟨x,by rwa [← h]⟩⟩

private theorem disjoint {p q : X → X} (h : ∀ x, p x ≠ q x) : mask p &&& mask q = 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.zero_testBit, ← Bool.not_eq_true, common]
  exact fun ⟨x,e,_⟩ => h x e

private def meet (x y : ℕ) : Bool :=
  let v := x &&& y
  v != 0 && v &&& (v-1) == 0

private theorem single {p q : X → X} (h : ∃! x, p x = q x) :
    meet (mask p) (mask q) = true := by
  obtain ⟨x,hx,hu⟩ := h
  let v := 6*x.val+(p x).val
  have he : mask p &&& mask q = 2^v := by
    refine Nat.eq_of_testBit_eq fun n => Bool.eq_iff_iff.mpr ?_
    rw [common,Nat.testBit_two_pow,decide_eq_true_iff]
    exact ⟨fun ⟨y,hy,e⟩ => by rw [hu y hy] at e; exact e, fun e => ⟨x,hx,e⟩⟩
  simp [meet,he,Nat.and_two_pow_sub_one_eq_mod]

private def perms (r : ℕ) (cs : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k+1 => cs.flatMap fun c =>
    (perms (r+1) (cs.erase c) k).map fun x => bit r c ||| x

private def fixed (i : ℕ) :=
  (perms 1 ([0,1,2,3,4,5].erase i) 5).map fun x => bit 0 i ||| x

private theorem perms_complete {p : X → X} (hp : Function.Injective p)
    (r k : ℕ) (cs : List ℕ) (h : r+k ≤ 6) (hc : ∀ x : X, r ≤ x.val → (p x).val ∈ cs) :
    segment p r k ∈ perms r cs k := by
  induction k generalizing r cs with
  | zero => simp [segment,perms]
  | succ k ih =>
    have hr : r < 6 := by omega
    rw [segment, dite_eq_left hr, perms]
    refine List.mem_flatMap.mpr ⟨_, hc ⟨r,hr⟩ le_rfl,
      List.mem_map.mpr ⟨_, ih _ _ (by omega) ?_,rfl⟩⟩
    intro x hx
    have ne : (p x).val ≠ (p ⟨r,hr⟩).val := by
      intro e
      have : x.val = r := congrArg Fin.val (hp (Fin.ext e))
      omega
    exact (List.mem_erase_of_ne ne).mpr (hc x (by omega))

private theorem fixed_complete {p : X → X} (hp : Function.Injective p) :
    mask p ∈ fixed (p 0) := by
  rw [mask,segment,dite_eq_left (by decide : 0 < 6)]
  refine List.mem_map.mpr ⟨_, perms_complete hp 1 5 _ le_rfl ?_,rfl⟩
  intro x hx
  have ne : (p x).val ≠ (p 0).val := fun e => (show x.val ≠ 0 by omega) (congrArg Fin.val (hp (Fin.ext e)))
  exact (List.mem_erase_of_ne ne).mpr
    ((show ∀ y : X, y.val ∈ [0,1,2,3,4,5] by decide) (p x))

private def choices (s t : ℕ) (i : X) : List ℕ :=
  (fixed i).filter fun x => (x &&& s == 0) && meet x t

private def second (other : List ℕ) (used : ℕ) : List (List ℕ) → Bool
  | [] => true
  | vs :: tail => vs.any fun x => (x &&& used == 0) && (other.all fun y => x &&& y != 0) &&
      second other (x ||| used) tail

private def first (cols : List (List ℕ)) (xs : List ℕ) (used : ℕ) : List (List ℕ) → Bool
  | [] => second xs 0 cols
  | vs :: tail => vs.any fun x => (x &&& used == 0) && first cols (x::xs) (x ||| used) tail

private def rest : List X := [1,2,3,4,5]
private def search (s t : ℕ) :=
  first (rest.map (choices t s)) [] 0 (rest.map (choices s t))

private theorem update {u x y : ℕ} (h : x &&& u = 0) (e : x &&& y = 0) :
    x &&& (y ||| u) = 0 := by
  rw [Nat.and_or_distrib_left, e, h, Nat.or_zero]

private theorem second_complete (S : X → ℕ) (cs : X → List ℕ) (ys : List ℕ) (u : ℕ)
    (is : List X) (hn : is.Nodup)
    (hc : ∀ i ∈ is, S i ∈ cs i) (hd : ∀ i j, i ≠ j → S i &&& S j = 0)
    (hu : ∀ i ∈ is, S i &&& u = 0) (hm : ∀ i ∈ is, ∀ y ∈ ys, S i &&& y ≠ 0) :
    second ys u (is.map cs) = true := by
  induction is generalizing u with
  | nil => rfl
  | cons i is ih =>
    have ⟨hi,ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, second, List.any_eq_true]
    refine ⟨_, hc i (by simp),?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨by simp [hu i (by simp)], fun y hy => by simpa using hm i (by simp) y hy⟩,
      ih _ ht (fun j hj => hc j (by simp [hj])) ?_ (fun j hj => hm j (by simp [hj]))⟩
    exact fun j hj => update (hu j (by simp [hj])) (hd j i (by rintro rfl; contradiction))

private theorem first_complete (S : X → ℕ) (cs : X → List ℕ) (cols : List (List ℕ))
    (xs : List ℕ) (u : ℕ) (is : List X) (hn : is.Nodup) (hc : ∀ i ∈ is, S i ∈ cs i)
    (hd : ∀ i j, i ≠ j → S i &&& S j = 0) (hu : ∀ i ∈ is, S i &&& u = 0)
    (hx : ∀ x ∈ xs, ∃ i, S i = x)
    (finish : ∀ ys, (∀ y ∈ ys, ∃ i, S i = y) → second ys 0 cols = true) :
    first cols xs u (is.map cs) = true := by
  induction is generalizing xs u with
  | nil => exact finish xs hx
  | cons i is ih =>
    have ⟨hi,ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, first, List.any_eq_true]
    refine ⟨_,hc i (by simp),?_⟩
    rw [Bool.and_eq_true]
    refine ⟨by simp [hu i (by simp)], ih _ _ ht (fun j hj => hc j (by simp [hj])) ?_ ?_⟩
    · exact fun j hj => update (hu j (by simp [hj])) (hd j i (by rintro rfl; contradiction))
    · intro x h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨i,rfl⟩
      · exact hx _ h

private theorem search_complete {U V} (P : Pair U V) (hu : ∀ i, U i 0 = i)
    (hv : ∀ i, V i 0 = i) : search (mask (U 0)) (mask (V 0)) = true := by
  have left (i j) (ne : i ≠ j) : mask (U i) &&& mask (U j) = 0 :=
    disjoint fun x e => ne (P.sepLeft i j x e)
  have right (i j) (ne : i ≠ j) : mask (V i) &&& mask (V j) = 0 :=
    disjoint fun x e => ne (P.sepRight i j x e)
  have hm (i j) : meet (mask (V i)) (mask (U j)) = true := by
    rw [meet, Nat.and_comm]
    exact single (P.cross j i)
  have ne : ∀ i ∈ rest, i ≠ 0 := by decide
  refine first_complete (fun i => mask (U i)) _ _ _ _ rest (by decide) ?_ left
    (by simp) (by simp) ?_
  · intro i hi
    have := fixed_complete (P.left i)
    rw [hu] at this
    exact List.mem_filter.mpr ⟨this, by simp [left i 0 (ne i hi),single (P.cross i 0)]⟩
  · intro ys hy
    refine second_complete (fun i => mask (V i)) _ _ _ rest (by decide) ?_ right (by simp) ?_
    · intro i hi
      have := fixed_complete (P.right i)
      rw [hv] at this
      exact List.mem_filter.mpr ⟨this, by simp [right i 0 (ne i hi), hm i 0]⟩
    · intro i _ y h
      obtain ⟨j,rfl⟩ := hy y h
      intro e
      have := hm i j
      simp [meet,e] at this

set_option maxHeartbeats 8000000 in
private theorem no_split : search (mask splitCycles) (mask id) = false := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem no_cycle : search (mask fiveCycle) (mask id) = false := by decide +kernel

end TruthMines.Results.CoveringCodeBounds.OrderSix

namespace TruthMines.Results.CoveringCodeBounds

open OrderSix

/-- The order-six obstruction (Euler's 36 officers problem). -/
theorem no_order_six : ¬ HasOA 4 6 := by
  intro H
  obtain ⟨U,V,P,hu,hv,e,h⟩ := normalized H
  have ht := search_complete P hu hv
  rcases h with h | h
  · rw [e,h,no_split] at ht
    contradiction
  · rw [e,h,no_cycle] at ht
    contradiction

end TruthMines.Results.CoveringCodeBounds
