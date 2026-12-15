import TruthMines.SubcubicSynchronization.Commuting
import TruthMines.SubcubicSynchronization.Mass

/-!
# Detecting idempotents with tests of bounded support

An idempotent product of commuting blocks can have an extremely long
shortest representative. For a test with `d` target states, its effect
on the test can nevertheless be detected within `d * n` blocks.

First find, for each target separately, a short product that enters the
image of the idempotent and preserves the chosen coordinate there.
Then difference the signal against each such product. These differences
annihilate the part measured on the image, without affecting the gap
between the original signal and the one measured on the image.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

variable {Q β : Type*} [Fintype Q] [DecidableEq Q] {B : Automaton Q β}

/-- The transformation of a word is an idempotent. -/
def Projects (B : Automaton Q β) (w : List β) : Prop :=
  ∀ x, B.eval (B.eval x w) w = B.eval x w

namespace Projects

variable {w : List β}

/-- If all letters appear in the word, each permutes its image. -/
lemma stable (hw : Projects B w) (hc : Commutes B) (hall : ∀ a, a ∈ w) :
    ∀ a, B.image (B.image univ w) [a] = B.image univ w := by
  intro a
  refine Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := B.mem_image.mp hy
    obtain ⟨x,_,rfl⟩ := B.mem_image.mp hz
    exact B.mem_image.mpr ⟨B.eval x [a],mem_univ _,hc.words x [a] w⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := B.mem_image.mp hy
    obtain ⟨u,v,he⟩ := List.append_of_mem (hall a)
    refine B.mem_image.mpr ⟨B.eval (B.eval x (u ++ v)) w,
      B.mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
    rw [hc.words _ w [a], B.eval_append,hc.words _ v [a], ← B.eval_append _ u,
      ← B.eval_append _ (u ++ [a])]
    simpa [← he] using hw x

/-- A short product with the same image. -/
private lemma enter (hc : Commutes B) (w : List β) :
    ∃ p, B.image univ p = B.image univ w ∧ p.length + #(B.image univ w) ≤ Fintype.card Q := by
  obtain ⟨p,t,he,hp,ht⟩ := hc.factor w
  have hi : B.image univ w = B.image (B.image univ p) t := by
    rw [← B.image_append]
    ext x
    simp only [B.mem_image,he,B.eval_append]
  have hs : B.image (B.image univ p) t = B.image univ p := by
    clear he hi
    induction t with
    | nil => exact B.image_nil _
    | cons a t ih =>
      rw [show a :: t = [a] ++ t from rfl, B.image_append, ht a (by simp)]
      exact ih fun b hb => ht b (by simp [hb])
  exact ⟨p,(hi.trans hs).symm, by rwa [hi,hs]⟩

/-- Match one coordinate on the image, while entering the image from
everywhere. The same length bound works for every coordinate. -/
lemma coordinate (hw : Projects B w) (hc : Commutes B) (hall : ∀ a, a ∈ w) (x : Q) :
    ∃ z, z.length ≤ Fintype.card Q ∧
      (∀ y, B.eval (B.eval y z) w = B.eval y z) ∧
      ∀ y ∈ B.image univ w, (B.eval y z = x ↔ y = x) := by
  obtain ⟨p,hp,hl⟩ := enter hc w
  let R := B.image univ w
  have hs := hw.stable hc hall
  have hm (y : Q) : B.eval y p ∈ R := by
    unfold R
    rw [← hp]
    exact B.mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have hf (y : Q) (hy : y ∈ R) : B.eval y w = y := by
    obtain ⟨r,_,rfl⟩ := B.mem_image.mp hy
    exact hw r
  by_cases hx : x ∈ R
  · have hy : x ∈ Orbit.points B (B.eval x p) := by
      rw [Orbit.same hs hx (Orbit.mem.mpr ⟨p,rfl⟩)]
      exact Orbit.self _ _
    obtain ⟨t,ht⟩ := Orbit.mem.mp hy
    obtain ⟨v,hv,he⟩ := Orbit.short hc hs (hm x) t
    have hc' := card_le_card (Orbit.inside hs (hm x))
    have hz : B.eval x (p ++ v) = x := by
      rw [B.eval_append,he _ (Orbit.self _ _),ht]
    have hi : Set.InjOn (fun a => B.eval a (p ++ v)) ↑R :=
      card_image_iff.mp (congrArg Finset.card (Orbit.stable hs _))
    refine ⟨p ++ v,by rw [List.length_append]; omega,fun y => hf _ ?_,?_⟩
    · rw [B.eval_append]
      exact Orbit.inside hs (hm y) (Orbit.mem.mpr ⟨v,rfl⟩)
    · intro y hy
      exact ⟨fun h => hi hy hx (h.trans hz.symm),by rintro rfl; exact hz⟩
  · refine ⟨p, by omega,fun y => hf _ (hm y),?_⟩
    intro y hy
    exact iff_of_false (fun h => hx (h ▸ hm y)) (fun h => hx (h ▸ hy))

end Projects


/-- Measure the mass ending in a set. -/
noncomputable def loadAt (B : Automaton Q β) (p : Q → ℝ) (v : List β) (F : Finset Q) :=
  ∑ x ∈ F, push B p v x

namespace Projects

variable {w : List β}

private lemma push_difference (hc : Commutes B) (p : Q → ℝ) (z v : List β) (x : Q) :
    push B (p - push B p z) v x = push B p v x - push B p (v ++ z) x := by
  have he : push B p (v ++ z) x = push B p (z ++ v) x := by
    simp only [push,B.eval_append,hc.words _ v z]
  rw [he,push_append]
  simp [push,Pi.sub_apply,ite_sub_ite,← sum_sub_distrib]

private lemma shift_fixed (hw : Projects B w) (hc : Commutes B) (hall : ∀ a, a ∈ w)
    (p : Q → ℝ) {z : List β} {x : Q}
    (hfix : ∀ y ∈ B.image univ w, (B.eval y z = x ↔ y = x)) (v : List β) :
    push B p (w ++ v ++ z) x = push B p (w ++ v) x := by
  unfold push
  refine sum_congr rfl fun y _ => ?_
  have hy : B.eval y (w ++ v) ∈ B.image univ w := by
    rw [B.eval_append]
    exact Orbit.inside (hw.stable hc hall) (B.mem_image.mpr ⟨y,mem_univ _,rfl⟩)
      (Orbit.mem.mpr ⟨v,rfl⟩)
  simp only [B.eval_append _ (w ++ v),hfix _ hy]

private lemma difference (hw : Projects B w) (hc : Commutes B) (hall : ∀ a, a ∈ w)
    (F s : Finset Q) (p : Q → ℝ) (c ε : ℝ)
    (hz : ∀ x ∈ F, x ∉ s → ∀ v, push B p (w ++ v) x = 0)
    (hzero : s = ∅ → c = 0)
    (hne : ∀ v : List β, v.length ≤ #s * Fintype.card Q →
      |loadAt B p v F - c| ≤ ε) :
    |loadAt B p [] F - loadAt B p w F| ≤ 2 ^ #s * ε := by
  induction s using Finset.induction_on generalizing p c ε with
  | empty =>
    have he : loadAt B p w F = 0 := by
      exact sum_eq_zero fun x hx => by simpa using hz x hx (by simp) []
    simpa [he,hzero rfl] using hne [] (by simp)
  | @insert x s hx ih =>
    obtain ⟨z,hl,hr,hf⟩ := hw.coordinate hc hall x
    let q := p - push B p z
    have hq (v : List β) (y : Q) :
        push B q v y = push B p v y - push B p (v ++ z) y :=
      push_difference hc p z v y
    have hload (v : List β) :
        loadAt B q v F = loadAt B p v F - loadAt B p (v ++ z) F := by
      simp only [loadAt,hq,sum_sub_distrib]
    have hz' : ∀ y ∈ F, y ∉ s → ∀ v, push B q (w ++ v) y = 0 := by
      intro y hy hy' v
      rw [hq]
      by_cases he : y = x
      · subst y
        rw [hw.shift_fixed hc hall p hf v, sub_self]
      · have ht := hz y hy (by simp [he,hy'])
        rw [List.append_assoc,ht v, ht (v ++ z),sub_zero]
    rw [card_insert_of_notMem hx] at hne ⊢
    have hb (v : List β) (hv : v.length ≤ #s * Fintype.card Q) :
        |loadAt B q v F - 0| ≤ 2*ε := by
      rw [sub_zero,hload, show ∀ a b : ℝ, a-b = (a-c) - (b-c) from fun a b => by ring]
      have ht := hne v (by rw [Nat.succ_mul];omega)
      have hs := hne (v ++ z) (by rw [Nat.succ_mul,List.length_append];omega)
      exact (abs_sub _ _).trans (by linarith only [ht,hs])
    have he : loadAt B p (w ++ z) F = loadAt B p z F := by
      simp only [loadAt,push,B.eval_append,hc.words _ w z,hr]
    have h := ih q 0 (2*ε) hz' (fun _ => rfl) hb
    rw [hload,hload,List.nil_append,he,sub_sub_sub_cancel_right] at h
    rwa [pow_succ,mul_assoc]

/-- An idempotent of any word length is controlled on `F` by the
measurements on words of at most `#F * n` letters. -/
theorem detect (hw : Projects B w) (hc : Commutes B) (hall : ∀ a, a ∈ w)
    (F : Finset Q) (p : Q → ℝ) (c ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ v : List β, v.length ≤ #F * Fintype.card Q →
      |loadAt B p v F - c| ≤ ε) :
    |loadAt B p [] F - loadAt B p w F| ≤ 2 ^ #F * ε := by
  by_cases hF : F = ∅
  · simp [hF,loadAt,hε]
  exact hw.difference hc hall F F p c ε (fun _ hx hn => (hn hx).elim)
    (fun he => (hF he).elim) h

end Projects

end TruthMines.SubcubicSynchronization
