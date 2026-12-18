module
import TruthMines.KalaiCartesianFactors.Main
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

namespace CartesianDual
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]
variable {C : Finset (Finset V)} {n : ℕ}

structure ClosedSupport (C : Finset (Finset V)) (n : ℕ) : Prop where
  uniform : ∀ T ∈ C, T.card = n
  partner : ∀ T ∈ C, ∀ x ∈ T, ∃ U ∈ C, U ≠ T ∧ T.erase x ⊆ U

lemma ClosedSupport.exchange (H : ClosedSupport C n) {T U : Finset V}
    (hT : T ∈ C) (hU : U ∈ C) (hUT : U ≠ T) {x : V} (hx : x ∈ T)
    (hsub : T.erase x ⊆ U) : ∃ a ∉ T, U = insert a (T.erase x) := by
  have hnot : x ∉ U := by
    intro e
    have hs : T ⊆ U := by
      intro y hy
      by_cases h : y = x
      · simpa [h] using e
      · exact hsub (by simp [hy,h])
    exact hUT (Finset.eq_of_subset_of_card_le hs (by rw [H.uniform T hT,H.uniform U hU])).symm
  have hsd : (U \ T.erase x).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, H.uniform U hU, Finset.card_erase_of_mem hx,
      H.uniform T hT]
    have hn : 0 < n := by
      rw [← H.uniform T hT]
      exact Finset.card_pos.mpr ⟨x,hx⟩
    omega
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hsd
  have ham : a ∈ U ∧ a ∉ T.erase x :=
    Finset.mem_sdiff.mp (by rw [ha]; simp)
  have hat : a ∉ T := by
    intro h
    by_cases e : a = x
    · exact hnot (e ▸ ham.1)
    · exact ham.2 (by simp [e,h])
  refine ⟨a,hat,?_⟩
  ext y
  simp only [Finset.mem_insert]
  constructor
  · intro hy
    by_cases hh : y ∈ T.erase x
    · exact Or.inr hh
    · have hz : y ∈ U \ T.erase x := Finset.mem_sdiff.mpr ⟨hy,hh⟩
      rw [ha] at hz
      exact Or.inl (Finset.mem_singleton.mp hz)
  · rintro (rfl | hy)
    · exact ham.1
    · exact hsub hy

theorem ClosedSupport.simplex_boundary (H : ClosedSupport C n)
    (hc : C.card = n+1) (hn : 0 < n) {T : Finset V} (ht : T ∈ C) :
    ∃ a ∉ T, C = (insert a T).image (fun x => (insert a T).erase x) := by
  classical
  have hw (x : ↥T) : ∃ U ∈ C, ∃ a ∉ T, U = insert a (T.erase x.val) := by
    obtain ⟨U,hU,hne,hs⟩ := H.partner T ht x.val x.property
    obtain ⟨a,ha,he⟩ := H.exchange ht hU hne x.property hs
    exact ⟨U,hU,a,ha,he⟩
  choose U hU a ha hpres using hw
  have hdrop (x : ↥T) : x.val ∉ U x := by
    rw [hpres]
    have hn' : x.val ≠ a x := fun e => ha x (e ▸ x.property)
    simp [hn']
  have hind : Function.Injective U := by
    intro x y e
    by_contra hn'
    have hne : x.val ≠ y.val := fun eq => hn' (Subtype.ext eq)
    have hm : x.val ∈ U y := by rw [hpres]; simp [hne,x.property]
    exact hdrop x (e ▸ hm)
  have hne (x : ↥T) : U x ≠ T := by
    intro e
    exact hdrop x (e.symm ▸ x.property)
  let D := insert T (T.attach.image U)
  have hDsub : D ⊆ C := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | he
    · exact ht
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
      exact hU x
  have hTn : T ∉ T.attach.image U := by
    intro hh
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hh
    exact hne x he
  have hDc : D.card = n+1 := by
    change (insert T (T.attach.image U)).card = _
    rw [Finset.card_insert_of_notMem hTn,Finset.card_image_of_injective _ hind,
      Finset.card_attach,H.uniform T ht]
  have hCD : D = C := Finset.eq_of_subset_of_card_le hDsub (by rw [hc,hDc])
  have same (x y : ↥T) : a x = a y := by
    by_cases e : x = y
    · simp [e]
    have hxy : x.val ≠ y.val := fun ep => e (Subtype.ext ep)
    have hym : y.val ∈ U x := by rw [hpres]; simp [hxy.symm,y.property]
    obtain ⟨W,hW,hWx,hsub⟩ := H.partner (U x) (hU x) y.val hym
    have ham : a x ∈ W := by
      apply hsub
      have hue : a x ≠ y.val := fun h => ha x (h.symm ▸ y.property)
      have hua : a x ∈ U x := by rw [hpres]; simp
      exact Finset.mem_erase.mpr ⟨hue,hua⟩
    rw [← hCD] at hW
    rcases Finset.mem_insert.mp hW with rfl | hx
    · exact False.elim (ha x ham)
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      have hzx : z ≠ x := fun hz => hWx (congrArg U hz)
      have hzy : z = y := by
        by_contra he
        have hzx' : z.val ≠ x.val := fun hz => hzx (Subtype.ext hz)
        have hzy' : z.val ≠ y.val := fun hz => he (Subtype.ext hz)
        have hzU : z.val ∈ U x := by rw [hpres]; simp [hzx',z.property]
        exact hdrop z (hsub (Finset.mem_erase.mpr ⟨hzy',hzU⟩))
      subst z
      rw [hpres] at ham
      exact (Finset.mem_insert.mp ham).resolve_right (fun h => ha x (Finset.mem_erase.mp h).2)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card by rw [H.uniform T ht]; exact hn)
  let x₀ : ↥T := ⟨x,hx⟩
  have heSelf : (insert (a x₀) T).erase (a x₀) = T := by
    ext y
    simp only [Finset.mem_erase,Finset.mem_insert]
    have hx0 := ha x₀
    grind
  have heOther {v : V} (hv : v ≠ a x₀) :
      (insert (a x₀) T).erase v = insert (a x₀) (T.erase v) := by
    ext y
    simp only [Finset.mem_erase,Finset.mem_insert]
    grind
  refine ⟨a x₀,ha x₀,?_⟩
  rw [← hCD]
  ext W
  constructor
  · intro hW
    rcases Finset.mem_insert.mp hW with rfl | h
    · refine Finset.mem_image.mpr ⟨a x₀,by simp,?_⟩
      exact heSelf
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨z.val,Finset.mem_insert_of_mem z.property,?_⟩
      rw [hpres z,same z x₀]
      have hz : z.val ≠ a x₀ := fun e => ha x₀ (e ▸ z.property)
      exact heOther hz
  · intro hW
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hW
    rcases Finset.mem_insert.mp hv with rfl | hvt
    · rw [heSelf]
      exact Finset.mem_insert_self _ _
    · let z : ↥T := ⟨v,hvt⟩
      have hz : v ≠ a x₀ := fun e => ha x₀ (e ▸ hvt)
      apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨z,Finset.mem_attach _ _,?_⟩
      rw [hpres z,same z x₀]
      exact (heOther hz).symm


/-- Number of changes is odd precisely when the endpoint bits differ. -/
theorem path_crossing_parity (f : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ Finset.range n, if f i = f (i+1) then (0 : ℕ) else 1) % 2 =
      if f 0 = f n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    generalize h₀ : f 0 = a at *
    generalize h₁ : f n = b at *
    generalize h₂ : f (n+1) = c at *
    cases a <;> cases b <;> cases c <;> simp_all

theorem cyclic_crossing_parity (f : ℕ → Bool) (n : ℕ) (h : f n = f 0) :
    (∑ i ∈ Finset.range n, if f i = f (i+1) then (0 : ℕ) else 1) % 2 = 0 := by
  simp [path_crossing_parity,h]

/-- Local evenness of the incidence counts below a boundary implies closed support. -/
theorem ClosedSupport.of_even (hsize : ∀ T ∈ C, T.card = n)
    (heven : ∀ T ∈ C, ∀ x ∈ T, (C.filter (fun U => T.erase x ⊆ U)).card % 2 = 0) :
    ClosedSupport C n := by
  refine ⟨hsize,?_⟩
  intro T hT x hx
  have ht : T ∈ C.filter (fun U => T.erase x ⊆ U) :=
    Finset.mem_filter.mpr ⟨hT,Finset.erase_subset _ _⟩
  by_contra h
  have heq : C.filter (fun U => T.erase x ⊆ U) = {T} := by
    ext U
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hu,hs⟩
      by_contra hn
      exact h ⟨U,hu,hn,hs⟩
    · rintro rfl
      exact Finset.mem_filter.mp ht
  have he := heven T hT x hx
  rw [heq] at he
  simp at he


def Crossings (f : ℕ → Bool) (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun i => f i ≠ f (i+1))

lemma Crossings.card_even {f : ℕ → Bool} {m : ℕ} (h : f m = f 0) :
    (Crossings f m).card % 2 = 0 := by
  have he : (Crossings f m).card =
      ∑ i ∈ Finset.range m, if f i = f (i+1) then (0 : ℕ) else 1 := by
    have e := Finset.sum_filter (s := Finset.range m)
      (fun i => f i ≠ f (i+1)) (fun _ => (1 : ℕ))
    unfold Crossings
    simpa [ne_eq] using e
  rw [he]
  exact cyclic_crossing_parity f m h

/-- An abstract boundary chart: the support facets incident to a ridge are
exactly the side changes around a closed link traversal. -/
def CyclicBoundary (C : Finset (Finset V)) : Prop :=
  ∀ T ∈ C, ∀ x ∈ T, ∃ (f : ℕ → Bool) (m : ℕ), f m = f 0 ∧
    Nonempty (↥(C.filter (fun U => T.erase x ⊆ U)) ≃ ↥(Crossings f m))

theorem ClosedSupport.of_cyclicBoundary (hsize : ∀ T ∈ C, T.card = n)
    (hC : CyclicBoundary C) : ClosedSupport C n := by
  apply ClosedSupport.of_even hsize
  intro T ht x hx
  obtain ⟨f,m,he,⟨e⟩⟩ := hC T ht x hx
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  rw [hc]
  exact Crossings.card_even he

/-- A nonempty smallest-size boundary with cyclic link charts is a simplex boundary. -/
theorem cyclicBoundary_simplex (hsize : ∀ T ∈ C, T.card = n)
    (hC : CyclicBoundary C) (hc : C.card = n+1) (hn : 0 < n)
    {T : Finset V} (ht : T ∈ C) :
    ∃ a ∉ T, C = (insert a T).image (fun x => (insert a T).erase x) :=
  (ClosedSupport.of_cyclicBoundary hsize hC).simplex_boundary hc hn ht

#print axioms cyclicBoundary_simplex
#print axioms ClosedSupport.of_even
#print axioms cyclic_crossing_parity
#print axioms ClosedSupport.simplex_boundary
end CartesianDual
