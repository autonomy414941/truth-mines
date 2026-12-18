module

public import TruthMines.CycleLibrary.Transport

/-!
# The set agreement profile has only finitely many variable entries
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {P D E H : Type} {K : Kit} {S T : Set ℕ} {j k : ℕ}

def Width : Tree P K D → Prop
  | .done _ => True
  | .ask c f =>
      (∀ g, Tree.ask c f = .ask .read g → ∃ r : K.Key, ∀ a b, a r = b r → g a = g b) ∧
      ∀ a, Width (f a)

theorem Width.bind {t : Tree P K D} {f : D → Tree P K E}
    (h : Width t) (hf : ∀ a, Width (f a)) : Width (t.bind f) := by
  induction t with
  | done a => exact hf _
  | ask c g ih =>
    rw [Tree.bind_ask,Width]
    rw [Width] at h
    refine ⟨?_,fun a => ih _ (h.2 a)⟩
    intro k he
    cases he
    obtain ⟨r,hr⟩ := h.1 _ rfl
    exact ⟨r,fun a b e => congrArg (Tree.bind f) (hr a b e)⟩

theorem Width.run {x : Config P K D} (h : ∀ p, Width (x.pc p)) (l : List P) :
    ∀ p, Width ((x.run l).pc p) := by
  induction l generalizing x with
  | nil => exact h
  | cons p l ih =>
    apply ih
    intro q
    by_cases ne : q = p
    · subst q
      cases he : x.pc p with
      | done => rw [frozen he]; exact h _
      | ask c f =>
        have hh := h p
        rw [he,Width] at hh
        rw [moved he]; simp only [update_self]; exact hh.2 _
    · rw [other ne]; exact h _

theorem algorithm_single (P D : Type) [Fintype P] : Single (Reduce.algorithm P D) := by
  have hw (l : List (Reduce.Triple P)) (p : P) : Width (Reduce.reduce (D := D) l p) := by
    induction l generalizing p with
    | nil => exact trivial
    | cons g l ih =>
      rw [Reduce.reduce]
      apply Width.bind _ ih
      unfold Reduce.play
      split
      · simp [Reduce.test,Reduce.act,Width]
      · exact trivial
  have ht (p : P) (d : D) : Width (Reduce.run (Reduce.all P) p d) := by
    apply Width.bind (by simp [Reduce.put,Width])
    intro j
    apply Width.bind (hw _ _)
    intro q
    refine ⟨fun g he => ?_,fun _ => trivial⟩
    cases he
    exact ⟨q,fun a b e => congrArg (fun z : Option D => Tree.done (z.getD d)) e⟩
  intro u l p f he
  have h : Width ((Lift.config ((Reduce.algorithm P D).run u l)).pc p) := by
    unfold Reduce.algorithm
    rw [Lift.run]
    exact Width.run (fun j => ht j (u j)) l p
  change Width (((Reduce.algorithm P D).run u l).pc p) at h
  change Lift.next p (((Reduce.algorithm P D).run u l).pc p) = .ask .read f at he
  generalize ((Reduce.algorithm P D).run u l).pc p = w at he h
  cases w with
  | done => contradiction
  | ask c g =>
    simp only [Lift.next] at he
    cases he
    exact h.1 _ rfl

theorem permits_two (S : Set ℕ) (hj : 0 < j) (hk : 2 ≤ k) : Permits (library S) j k := by
  apply (pulse S).permits
  intro D
  have : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  have h := Reduce.solves (P := Fin j) (D := D)
  exact ⟨_,_,_,_,Reduce.algorithm _ _,h.ordinary,algorithm_single _ _,h.live,h.valid,
    (EqualPower.two hk _ h).2.2.2⟩

theorem small (h : Permits (library S) j 1) : j ≤ n := by
  by_contra! big
  obtain ⟨I,R,V,U,M,hm⟩ := h Bool
  apply no_consensus (S := S) (by rwa [Fintype.card_fin]) M
  refine ⟨hm.wait,hm.valid,?_⟩
  intro u l p q d e hd he
  obtain ⟨s,hk,h⟩ := hm.agree u l
  exact card_le_one.mp hk d (h _ _ hd) e (h _ _ he)

/-- Equality of solvability for all integer process counts and
all positive set agreement parameters. -/
def SameProfile (S T : Object) :=
  ∀ j k : ℕ, 0 < j → 0 < k → (Permits S j k ↔ Permits T j k)

def flags (S : Set ℕ) : Finset ℕ := (range (n+1)).filter (fun j => Permits (library S) j 1)

theorem flag_iff : j ∈ flags S ↔ Permits (library S) j 1 := by
  simp only [flags,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_iff.mpr (small h),h⟩⟩

theorem flags_mono (h : T ⊆ S) : flags T ⊆ flags S :=
  fun _ hj => flag_iff.mpr ((Include.simulation h).permits (flag_iff.mp hj))

theorem same_profile (h : flags S = flags T) : SameProfile (library S) (library T) := by
  intro j k hj hk
  by_cases e : k = 1
  · subst k; rw [← flag_iff,← flag_iff,h]
  · have hh : 2 ≤ k := by omega
    exact iff_of_true (permits_two S hj hh) (permits_two T hj hh)

end TruthMines.CycleLibrary
