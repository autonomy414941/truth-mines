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

def Permutes (A : Automaton Q α) : Prop :=
  ∀ w : List α, Function.Injective (fun x => A.eval x w)

variable [Fintype Q] [DecidableEq Q] {I J : Finset Q}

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


/-- A shortest route avoiding a forbidden set has all its proper
prefixes at distinct forbidden positions. -/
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
  let L : Set ℕ := {l | ∃ w, w.length = l ∧ A.image J w ∉ bad}
  obtain ⟨u,hu⟩ := hex
  obtain ⟨w,hw,he⟩ := Nat.sInf_mem (show L.Nonempty from ⟨_,u,rfl,hu⟩)
  have short (v : List α) (hv : v.length < w.length) : A.image J v ∈ bad := by
    by_contra h
    exact hv.not_ge (hw.trans_le (Nat.sInf_le (show v.length ∈ L from ⟨v,rfl,h⟩)))
  let f := fun i : ℕ => A.image J (w.take i)
  have hsub : (range w.length).image f ⊆ bad := by
    intro T ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact short _ (by rw [List.length_take]; exact (min_le_left ..).trans_lt (mem_range.mp hi))
  have sp (i j) (hi : i < j) (hj : j < w.length) (e : f i = f j) : False := by
    apply he
    have hl := short (w.take i ++ w.drop j) (by
      rw [List.length_append,List.length_take,List.length_drop]; omega)
    unfold f at e
    rwa [Automaton.image_append,e,← Automaton.image_append,List.take_append_drop] at hl
  have hf : Set.InjOn f (↑(range w.length)) := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h|h|h
    · exact (sp i j h (mem_range.mp hj) hij).elim
    · exact h
    exact (sp j i h (mem_range.mp hi) hij.symm).elim
  have hl := card_le_card hsub
  rw [card_image_of_injOn hf,card_range] at hl
  exact ⟨w,hl,he⟩

lemma size (h : J ∈ orbit A I) : #J = #I := by
  obtain ⟨w,rfl⟩ := mem_orbit.mp h
  exact G.card I w

lemma incidence (hc : A.IsStronglyConnected) (I : Finset Q) (x : Q) :
    #(orbit A I) * #I = Fintype.card Q * #((orbit A I).filter (fun U => x ∈ U)) := by
  let c := fun y => #((orbit A I).filter (fun U => y ∈ U))
  have he (y) : c y = c x := by
    obtain ⟨v,hv⟩ := hc x y
    have hh := G.sum I v (fun U => if y ∈ U then (1:ℕ) else 0)
    have h (U : Finset Q) : y ∈ A.image U v ↔ x ∈ U := by
      rw [← hv]
      constructor
      · intro hh
        obtain ⟨z,hz,hz'⟩ := A.mem_image.mp hh
        exact (show z=x from G v hz') ▸ hz
      exact fun hx => A.mem_image.mpr ⟨_,hx,rfl⟩
    simp only [h,← card_filter] at hh
    exact hh.symm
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
