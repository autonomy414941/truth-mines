import TruthMines.SubcubicSynchronization.Projection
import TruthMines.SubcubicSynchronization.Antichain

/-!
# Opposite transfers on every short image

Let a product of commuting blocks induce an idempotent `h`. If a
balanced test loses a point under pullback by `h`, it has to gain a
different point, even when both sets are restricted to a short image.
The time charge depends on the maximum block length and the size of
the test, independently of the length of the product.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {W : List (List α)} {b : ℕ}

theorem Projects.detectBlocks (hproj : Projects A W.flatten)
    (hlen : ∀ z ∈ W, z.length ≤ b)
    (hcomm : ∀ z ∈ W, ∀ t ∈ W, ∀ x, A.eval (A.eval x z) t = A.eval (A.eval x t) z)
    (F : Finset Q) (p : Q → ℝ) (c ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ v : List α, v.length ≤ b * (#F * Fintype.card Q) →
      |loadAt A p v F - c| ≤ ε) :
    |loadAt A p [] F - loadAt A p W.flatten F| ≤ 2 ^ #F * ε := by
  let E := blocks A W
  have hc : Commutes E := fun x z t => hcomm z.val z.property t.val t.property x
  have he (x : Q) (w : List {z // z ∈ W}) :
      E.eval x w = A.eval x (w.map Subtype.val).flatten := blocks_eval A W x w
  have hl := blocks_length hlen
  have hp : Projects E W.attach := by
    intro x
    simpa only [he,List.attach_map_subtype_val] using
      (show A.eval (A.eval x W.flatten) W.flatten = A.eval x W.flatten from hproj x)
  have ht := hp.detect hc (fun a => List.mem_attach _ _) F p c ε hε (by
    intro v hv
    simpa only [loadAt,push,he] using h _ ((hl v).trans (Nat.mul_le_mul_left b hv)))
  simpa only [loadAt,push,he,List.attach_map_subtype_val,List.map_nil,List.flatten_nil] using ht

lemma loadAt_eq (A : Automaton Q α) (p : Q → ℝ) (v : List α) (F : Finset Q) :
    loadAt A p v F = ∑ x, if A.eval x v ∈ F then p x else 0 := by
  unfold loadAt push
  rw [sum_comm]
  simp

lemma loadAt_preimage (A : Automaton Q α) (p : Q → ℝ) (v t : List α) (j : Q) :
    loadAt A p v (A.preimage {j} t) = push A p (v ++ t) j := by
  simp [loadAt_eq,push]

variable {p : Q → ℝ} {w : List α} {J : Finset Q} {k L T : ℕ}

private lemma strong_balance (H : Balanced A k L p w J) (hk : 0 < k)
    (hproj : Projects A W.flatten) (hlen : ∀ z ∈ W, z.length ≤ b)
    (hcomm : ∀ z ∈ W, ∀ t ∈ W, ∀ x, A.eval (A.eval x z) t = A.eval (A.eval x t) z)
    {j : Q} (hj : j ∈ J) (u v : List α) (F : Finset Q)
    (hF : F = A.preimage {j} (v ++ w))
    (ht : u.length + b * (#F * Fintype.card Q) + v.length ≤ T) (hT : T ≤ L)
    (hscale : (20 * k * 2 ^ #F)^2 * variationBound k * (T+1) ≤ Fintype.card Q ^ 2) :
    (20 * (k:ℝ)) * |loadAt A p u F - loadAt A p (u ++ W.flatten) F| ≤ 1 := by
  let r := 20 * k * 2 ^ #F
  have hr : 0 < (r:ℝ) := by unfold r; positivity
  have hn : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨j⟩
  have hb (a : List α) (ha : a.length ≤ b * (#F * Fintype.card Q)) :
      |loadAt A (push A p u) a F - push A p w j| ≤ 1 / r := by
    have hl : (u ++ a ++ v).length ≤ T := by simp only [List.length_append]; omega
    have he := H.error hn hj _ (hl.trans hT) (r := r)
      (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hl 1)) hscale)
    rw [abs_mul,abs_of_pos hr,mul_comm (r:ℝ),← le_div_iff₀ hr] at he
    rw [hF,loadAt_preimage,← push_append]
    simpa only [List.append_assoc] using he
  have h := hproj.detectBlocks hlen hcomm F _ _ _ (by positivity) hb
  have he : |loadAt A p u F - loadAt A p (u ++ W.flatten) F| ≤ 2 ^ #F * (1 / (r:ℝ)) := by
    simpa only [loadAt,push_nil,push_append] using h
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 20 * (k:ℝ))).trans ?_
  unfold r
  push_cast
  apply le_of_eq
  field_simp


private lemma detect_strict (p : Q → ℝ) (hp : ∀ a, 0 ≤ p a)
    (F : Finset Q) (f g : Q → Q) {x : Q}
    (h : ∀ a, f a ∈ F → g a ∈ F) (hx : f x ∉ F) (hy : g x ∈ F) :
    p x ≤ (∑ a, if g a ∈ F then p a else 0) - (∑ a, if f a ∈ F then p a else 0) := by
  rw [← sum_sub_distrib]
  refine le_trans ?_ (single_le_sum (f := fun a => (if g a ∈ F then p a else 0) -
    (if f a ∈ F then p a else 0)) ?_ (mem_univ x))
  · simp [hx,hy]
  · intro a _
    by_cases ha : f a ∈ F
    · simp [ha,h a ha]
    · simp [ha]
      split <;> first | exact hp _ | exact le_rfl

/-- On every short image, the original test and its pullback by the
idempotent are equal or incomparable. Here `v` can be any additional
suffix, with the size bound applied to the resulting test. -/
theorem Balanced.transfers (H : Balanced A k L p w J) (hk : 0 < k)
    (hc : A.IsStronglyConnected)
    (hproj : Projects A W.flatten) (hlen : ∀ z ∈ W, z.length ≤ b)
    (hcomm : ∀ z ∈ W, ∀ t ∈ W, ∀ x, A.eval (A.eval x z) t = A.eval (A.eval x t) z)
    {j : Q} (hj : j ∈ J) (u v : List α) (F : Finset Q)
    (hF : F = A.preimage {j} (v ++ w))
    (ht : Fintype.card Q + u.length + b * (#F * Fintype.card Q) + v.length ≤ T) (hT : T ≤ L)
    (hscale : (20 * k * 2 ^ #F)^2 * variationBound k * (T+1) ≤ Fintype.card Q ^ 2)
    (hsub : (∀ y ∈ A.image univ u, y ∈ F → A.eval y W.flatten ∈ F) ∨
      (∀ y ∈ A.image univ u, A.eval y W.flatten ∈ F → y ∈ F)) :
    ∀ y ∈ A.image univ u, A.eval y W.flatten ∈ F ↔ y ∈ F := by
  obtain ⟨x,_,hx⟩ := H.atom hj
  intro y hy
  obtain ⟨a,_,he⟩ := A.mem_image.mp hy
  obtain ⟨z,hz,hz'⟩ := A.exists_word_le_pred_card hc x a
  let f (q : Q) := A.eval q (z ++ u)
  let g (q : Q) := A.eval (f q) W.flatten
  have hm (q : Q) : f q ∈ A.image univ u :=
    A.mem_image.mpr ⟨A.eval q z,mem_univ _,(A.eval_append _ _ _).symm⟩
  have hxy : f x = y := by unfold f; rw [A.eval_append,hz',he]
  have hb := strong_balance H hk hproj hlen hcomm hj (z ++ u) v F hF
    (by rw [List.length_append];omega) hT hscale
  have hlt : |loadAt A p (z ++ u) F - loadAt A p (z ++ u ++ W.flatten) F| < p x :=
    lt_of_mul_lt_mul_left (hb.trans_lt hx) (by positivity)
  rw [loadAt_eq,loadAt_eq] at hlt
  simp only [A.eval_append _ (z ++ u)] at hlt
  rw [← hxy]
  change g x ∈ F ↔ f x ∈ F
  rcases hsub with h|h
  · have hs : ∀ q, f q ∈ F → g q ∈ F := fun q => h _ (hm q)
    refine ⟨fun h₁ => ?_,hs x⟩
    by_contra h₀
    exact (detect_strict p H.nonneg F f g hs h₀ h₁).not_gt
      (lt_of_le_of_lt (by rw [← abs_sub_comm]; exact le_abs_self _) hlt)
  · have hs : ∀ q, g q ∈ F → f q ∈ F := fun q => h _ (hm q)
    refine ⟨hs x,fun h₁ => ?_⟩
    by_contra h₀
    exact (detect_strict p H.nonneg F g f hs h₀ h₁).not_gt
      (lt_of_le_of_lt (le_abs_self _) hlt)

end TruthMines.SubcubicSynchronization
