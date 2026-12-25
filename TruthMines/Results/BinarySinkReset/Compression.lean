module

public import TruthMines.Results.BinarySinkReset.Tail

@[expose] public section

/-!
# Removing completed path traversals

Follow one point at each position. Delete k consecutive B's whenever
available. Such a block restores all ordinary positions and can remove
at most one point. The word left over must still send every initial
ordinary point through the entrance to the path.
-/

open Finset Function TruthMines.Core.Automata

namespace TruthMines.Results.BinarySinkReset.Body

private lemma split_run (k : ℕ) (w : List Bool) :
    (∃ v, w = bs k ++ v) ∨ (∃ i < k, ∃ v, w = (bs i ++ [false]) ++ v) ∨
    (∃ i < k, w = bs i) := by
  induction k generalizing w with
  | zero => exact .inl ⟨w,rfl⟩
  | succ k ih =>
    cases w with
    | nil => exact .inr (.inr ⟨0,by omega,rfl⟩)
    | cons b w =>
      cases b
      · exact .inr (.inl ⟨0,by omega,w,rfl⟩)
      rcases ih w with ⟨v,rfl⟩|⟨i,hi,v,rfl⟩|⟨i,hi,rfl⟩
      · exact .inl ⟨v,rfl⟩
      · exact .inr (.inl ⟨i+1,by omega,v,rfl⟩)
      exact .inr (.inr ⟨i+1,by omega,rfl⟩)

variable {X : Type} [DecidableEq X] (G : Body X) {k : ℕ}

def update (S : Finset (Option X)) (b : Bool) :=
  (S.image fun x => G.step x b).erase none

def run (S : Finset (Option X)) (w : List Bool) := w.foldl G.update S

@[simp] lemma run_nil (S : Finset (Option X)) : G.run S [] = S := rfl
@[simp] lemma run_cons (S : Finset (Option X)) (b : Bool) (w : List Bool) :
    G.run S (b::w) = G.run (G.update S b) w := rfl

lemma run_append (S : Finset (Option X)) (w v : List Bool) :
    G.run S (w++v) = G.run (G.run S w) v := List.foldl_append

lemma clean (b : Bool) (S : Finset (Option X)) : none ∉ G.update S b := notMem_erase _ _

lemma run_clean {S : Finset (Option X)} (h : none ∉ S) (w : List Bool) :
    none ∉ G.run S w := by
  induction w generalizing S with
  | nil => exact h
  | cons b w ih => exact ih (G.clean b S)

lemma subset (S : Finset (Option X)) (w : List Bool) : G.run S w ⊆ G.image S w := by
  induction w generalizing S with
  | nil => simp
  | cons b w ih =>
    rw [show b::w = [b]++w from rfl,Automaton.image_append,run_append]
    exact (ih _).trans (G.image_subset_image (erase_subset _ _) _)

omit [DecidableEq X] in
private lemma survives (hk : 0 < k) {i : ℕ} (hi : i < k) (x : Option X) :
    (G.machine k).eval (home k x) (bs i) ≠ sink X k := by
  cases x with
  | none => rw [G.path i hi.le]; simp [level,sink,Fin.ext_iff,hi.ne]
  | some x =>
    rw [G.ordinary]
    cases G.eval (some x) (bs i) <;> simp [home,level,sink,Fin.ext_iff]
    omega

theorem compress (hk : 0 < k) (hd : 4 ∣ k) (w : List Bool) (S : Finset (Option X))
    (h : ∀ x ∈ S, (G.machine k).eval (home k x) w = sink X k) :
    ∃ u : List Bool, u.length + S.card*k ≤ w.length ∧
      ∀ T ⊆ S, none ∉ T → G.run T u = ∅ := by
  rcases split_run k w with ⟨v,rfl⟩|⟨i,hi,v,rfl⟩|⟨i,hi,rfl⟩
  · have hh (x : Option X) (hx : x ∈ S.erase none) :
        (G.machine k).eval (home k x) v = sink X k := by
      obtain ⟨hn,hs⟩ := mem_erase.mp hx
      specialize h x hs
      cases x with
      | none => exact (hn rfl).elim
      | some x =>
        rw [Automaton.eval_append,G.ordinary,G.fourth_power hd] at h
        exact h
    obtain ⟨u,hu,hr⟩ := compress hk hd v (S.erase none) hh
    refine ⟨u,?_,fun T ht hn => hr T (subset_erase.mpr ⟨ht,hn⟩) hn⟩
    have hc : S.card ≤ (S.erase none).card+1 := by rw [card_erase_eq_ite]; split <;> omega
    have hh' := Nat.mul_le_mul_right k hc
    rw [Nat.add_mul,one_mul] at hh'
    rw [List.length_append,bs_length]
    omega
  · let t := bs i ++ [false]
    have hh (x : Option X) (hx : x ∈ G.image S t) :
        (G.machine k).eval (home k x) v = sink X k := by
      obtain ⟨y,hy,rfl⟩ := G.mem_image.mp hx
      specialize h y hy
      rw [Automaton.eval_append,G.short y hi] at h
      exact h
    obtain ⟨u,hu,hr⟩ := compress hk hd v (G.image S t) hh
    refine ⟨t++u,?_,?_⟩
    · have he : (G.image S t).card = S.card := card_image_of_injective S (G.injective t)
      rw [he] at hu
      change _ ≤ (t++v).length
      simp only [List.length_append]
      omega
    intro T ht hn
    rw [G.run_append]
    exact hr _ ((G.subset T t).trans (G.image_subset_image ht t)) (G.run_clean hn t)
  have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => G.survives hk hi x (h x hx)
  subst S
  exact ⟨[],by simp,fun T ht _ => subset_empty.mp ht⟩
termination_by w.length
decreasing_by all_goals subst w; simp; omega

end TruthMines.Results.BinarySinkReset.Body
