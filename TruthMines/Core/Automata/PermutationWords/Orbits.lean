module

public import TruthMines.Core.Automata.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Orbits of subsets under permutation words

Words use the given letters and include the empty word. When every word
acts injectively on states, finiteness makes its induced action on a subset
orbit bijective, so every orbit member can be taken to every other member.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Core.Automata.PermutationWords

variable {Q α : Type*} {A : Automaton Q α}

/-- All finite words act injectively on states. -/
def Permutes (A : Automaton Q α) : Prop :=
  ∀ w : List α, Function.Injective (fun x => A.eval x w)

variable [Fintype Q] [DecidableEq Q] {I J : Finset Q}

/-- Forward-reachable images of the starting subset, including the empty word. -/
noncomputable def orbit (A : Automaton Q α) (I : Finset Q) : Finset (Finset Q) := by
  classical
  exact univ.powerset.filter fun J => ∃ w, A.image I w = J

@[simp] lemma mem_orbit : J ∈ orbit A I ↔ ∃ w, A.image I w = J := by
  classical
  simp [orbit]

lemma initial (A : Automaton Q α) (I : Finset Q) : I ∈ orbit A I :=
  mem_orbit.mpr ⟨[],A.image_nil _⟩

lemma advance (h : J ∈ orbit A I) (w : List α) : A.image J w ∈ orbit A I := by
  obtain ⟨v,rfl⟩ := mem_orbit.mp h
  exact mem_orbit.mpr ⟨v++w,A.image_append ..⟩

lemma singleton_le (A : Automaton Q α) (x : Q) :
    #(orbit A {x}) ≤ Fintype.card Q := by
  let f := fun y : Q => ({y} : Finset Q)
  have he : orbit A {x} ⊆ univ.image f := by
    intro I hI
    obtain ⟨w,rfl⟩ := mem_orbit.mp hI
    exact Finset.mem_image.mpr ⟨A.eval x w,mem_univ _,by simp [f,Automaton.image]⟩
  exact (card_le_card he).trans (card_image_le.trans (card_univ.le))

namespace Permutes

variable (G : Permutes A)
include G

omit [Fintype Q] in
lemma card (I : Finset Q) (w : List α) : #(A.image I w) = #I :=
  card_image_of_injective I (G w)

omit [Fintype Q] in
lemma injective (w : List α) : Function.Injective (fun I => A.image I w) := by
  intro I J h
  exact Finset.image_injective (G w) h

lemma perm (I : Finset Q) (w : List α) :
    (orbit A I).image (fun J => A.image J w) = orbit A I := by
  apply eq_of_subset_of_card_le
  · intro J h
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp h
    exact advance ht w
  rw [card_image_of_injective _ (G.injective w)]

lemma sum (I : Finset Q) (w : List α) {R : Type*} [AddCommMonoid R]
    (f : Finset Q → R) :
    ∑ J ∈ orbit A I, f (A.image J w) = ∑ J ∈ orbit A I, f J := by
  exact (sum_image (s := orbit A I) (f := f) (G.injective w).injOn).symm.trans
    (congrArg (fun s => ∑ J ∈ s, f J) (G.perm I w))

lemma connect {T : Finset Q} (hJ : J ∈ orbit A I) (hT : T ∈ orbit A I) :
    ∃ w, A.image J w = T := by
  obtain ⟨v,rfl⟩ := mem_orbit.mp hJ
  obtain ⟨w,rfl⟩ := mem_orbit.mp hT
  have h : A.image I v ∈ orbit A (A.image I v) := initial _ _
  have g : A.image I v ∈ (orbit A (A.image I v)).image (fun U => A.image U v) := by
    rw [G.perm]; exact h
  obtain ⟨U,hu,he⟩ := Finset.mem_image.mp g
  have : U = I := G.injective v he
  subst U
  obtain ⟨t,ht⟩ := mem_orbit.mp hu
  exact ⟨t++w,by rw [Automaton.image_append,ht]⟩


/-- Escape a smaller forbidden family in at most its cardinality many letters. -/
lemma escape (hJ : J ∈ orbit A I) (bad : Finset (Finset Q))
    (hbad : #bad < #(orbit A I)) :
    ∃ w, w.length ≤ #bad ∧ A.image J w ∉ bad := by
  classical
  have hex : ∃ w, A.image J w ∉ bad := by
    by_contra! h
    apply hbad.not_ge
    apply card_le_card
    intro T ht
    obtain ⟨w,rfl⟩ := G.connect hJ ht
    exact h w
  by_cases hj : J ∈ bad
  · let B : Automaton (Finset Q) α := ⟨fun S a => A.image S [a]⟩
    have hEval (S : Finset Q) (w : List α) : B.eval S w = A.image S w := by
      induction w generalizing S with
      | nil => simp
      | cons a w ih =>
          rw [Automaton.eval_cons, ih]
          exact (A.image_append S [a] w).symm
    obtain ⟨w,hw⟩ := hex
    have hev : ∃ T ∈ ({J} : Finset (Finset Q)), ∃ w, B.eval T w ∉ bad :=
      ⟨J,Finset.mem_singleton_self J,w,by rwa [hEval]⟩
    obtain ⟨v,hv,T,hT,hv'⟩ := B.exit_path {J} bad
      (Finset.singleton_subset_iff.mpr hj) hev
    have he : T = J := Finset.mem_singleton.mp hT
    subst T
    exact ⟨v,by simpa using hv,by simpa only [hEval] using hv'⟩
  · exact ⟨[],by simp,by simpa using hj⟩

lemma size (h : J ∈ orbit A I) : #J = #I := by
  obtain ⟨w,rfl⟩ := mem_orbit.mp h
  exact G.card I w

/-- Incidence counts on a subset orbit agree along any permutation word. -/
lemma incidence_eq_of_eval (I : Finset Q) {x y : Q} {w : List α} (hw : A.eval x w = y) :
    #((orbit A I).filter fun V => x ∈ V) = #((orbit A I).filter fun V => y ∈ V) := by
  have he := G.sum I w (fun V => if y ∈ V then (1:ℕ) else 0)
  have hm (V : Finset Q) : y ∈ A.image V w ↔ x ∈ V := by
    rw [← hw]
    constructor
    · intro hv
      obtain ⟨z,hz,hz'⟩ := A.mem_image.mp hv
      exact (show z = x from G w hz') ▸ hz
    exact fun hx => A.mem_image.mpr ⟨x,hx,rfl⟩
  simpa only [hm,← card_filter] using he

lemma incidence (hc : A.IsStronglyConnected) (I : Finset Q) (x : Q) :
    #(orbit A I) * #I = Fintype.card Q * #((orbit A I).filter (fun U => x ∈ U)) := by
  let c := fun y => #((orbit A I).filter (fun U => y ∈ U))
  have he (y) : c y = c x := by
    obtain ⟨v,hv⟩ := hc x y
    exact (G.incidence_eq_of_eval I hv).symm
  have h := show ∑ y, c y = #(orbit A I) * #I from by
    simp only [c,card_filter]
    rw [sum_comm]
    have hu (U) (_ : U ∈ orbit A I) :
        (∑ y, if y ∈ U then (1:ℕ) else 0) = #I := by
      rw [← card_filter,filter_mem_eq_inter,univ_inter]
      exact G.size ‹_›
    rw [sum_congr rfl hu,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [← h]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  rfl


/-- Overlap saves a factor of the state count when bounding the
number of positions of a union. -/
lemma overlap (hc : A.IsStronglyConnected) (h : (I ∩ J).Nonempty) :
    Fintype.card Q * #(orbit A (I ∪ J)) ≤
      #(orbit A I) * (#I * (#(orbit A J) * #J)) := by
  classical
  obtain ⟨x,hx⟩ := h
  let V := fun y => (orbit A J).filter (fun T => y ∈ T)
  let W := fun U : Finset Q => U.biUnion fun y => (V y).image (fun T => U ∪ T)
  have hsub : orbit A (I ∪ J) ⊆ (orbit A I).biUnion W := by
    intro T ht
    obtain ⟨w,rfl⟩ := mem_orbit.mp ht
    have hu := mem_inter.mp hx
    refine mem_biUnion.mpr ⟨A.image I w,mem_orbit.mpr ⟨w,rfl⟩,
      mem_biUnion.mpr ⟨A.eval x w,A.mem_image.mpr ⟨x,hu.1,rfl⟩,
      Finset.mem_image.mpr ⟨A.image J w,mem_filter.mpr
        ⟨mem_orbit.mpr ⟨w,rfl⟩,A.mem_image.mpr ⟨x,hu.2,rfl⟩⟩,?_⟩⟩⟩
    exact (Finset.image_union ..).symm
  have hw (U) (hu : U ∈ orbit A I) :
      Fintype.card Q * #(W U) ≤ #I * (#(orbit A J) * #J) := by
    have hl : #(W U) ≤ ∑ y ∈ U, #(V y) :=
      card_biUnion_le.trans (sum_le_sum (fun y _ => card_image_le))
    refine (Nat.mul_le_mul_left _ hl).trans ?_
    rw [mul_sum]
    change (∑ y ∈ U, Fintype.card Q * #((orbit A J).filter fun T => y ∈ T)) ≤ _
    simp_rw [← G.incidence hc J]
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,G.size hu]
  refine (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum hw

end Permutes
end TruthMines.Core.Automata.PermutationWords
