module
import TruthMines.KalaiCartesianFactors.Main
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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


def Ridges (T : Finset V) : Finset (Finset V) :=
  T.image T.erase

lemma ridge_filter_eq (T K : Finset V) :
    (Ridges T).filter (fun U => K ⊆ U) =
      if K ⊆ T then (T \ K).image T.erase else ∅ := by
  classical
  by_cases hsub : K ⊆ T
  · simp only [hsub, ite_true]
    ext U
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h₁
      have hk : x ∉ K := fun h => (Finset.notMem_erase _ _) (h₂ h)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,hk⟩,rfl⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hxT,hxK⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hxT,rfl⟩,?_⟩
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun e => hxK (e ▸ hy),hsub hy⟩
  · simp only [hsub, ite_false]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro U h
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h₁
    exact hsub (h₂.trans (Finset.erase_subset _ _))

lemma card_middleRidges (T K : Finset V) (h : T.card = K.card + 2) :
    ((Ridges T).filter (fun U => K ⊆ U)).card = if K ⊆ T then 2 else 0 := by
  classical
  rw [ridge_filter_eq]
  split_ifs with hs
  · have hi : Set.InjOn T.erase (↑(T \ K) : Set V) := by
      intro x hx y hy he
      have hxt := (Finset.mem_sdiff.mp hx).1
      by_contra hne
      have hmem : x ∈ T.erase y := Finset.mem_erase.mpr ⟨hne,hxt⟩
      exact (Finset.notMem_erase _ _) (he.symm ▸ hmem)
    rw [Finset.card_image_of_injOn hi,Finset.card_sdiff_of_subset hs,h]
    omega
  · simp


def incidence (C : Finset (Finset V)) (U : Finset V) : ℕ :=
  (C.filter (fun T => U ∈ Ridges T)).card

def OddBoundary (C : Finset (Finset V)) : Finset (Finset V) :=
  (C.biUnion Ridges).filter (fun U => incidence C U % 2 = 1)

lemma sum_mod_two {A : Type*} [DecidableEq A] (L : Finset A) (f : A → ℕ) :
    (∑ x ∈ L, f x) % 2 = (∑ x ∈ L, f x % 2) % 2 := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert x t h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    calc
      _ = ((f x % 2) + (∑ a ∈ t, f a) % 2) % 2 := Nat.add_mod ..
      _ = ((f x % 2) + (∑ a ∈ t, f a % 2) % 2) % 2 := by rw [ih]
      _ = _ := by
        symm
        simpa only [Nat.mod_mod] using (Nat.add_mod (f x % 2) (∑ a ∈ t, f a % 2) 2)

lemma card_filter_as_sum {A : Type*} (L : Finset A) (q : A → Prop) [DecidablePred q] :
    (L.filter q).card = ∑ x ∈ L, if q x then (1 : ℕ) else 0 := by
  simpa using Finset.sum_filter (s := L) q (fun _ => (1 : ℕ))

theorem oddBoundary_even (hsize : ∀ A ∈ C, A.card = n+1)
    {K : Finset V} (hK : K.card + 1 = n) :
    ((OddBoundary C).filter (fun U => K ⊆ U)).card % 2 = 0 := by
  classical
  let L := (C.biUnion Ridges).filter (fun U => K ⊆ U)
  have hL : (OddBoundary C).filter (fun U => K ⊆ U) =
      L.filter (fun U => incidence C U % 2 = 1) := by
    ext U
    simp only [OddBoundary,L,Finset.mem_filter]
    tauto
  rw [hL,card_filter_as_sum]
  have hcount : (∑ U ∈ L, if incidence C U % 2 = 1 then (1 : ℕ) else 0) =
      ∑ U ∈ L, incidence C U % 2 := by
    apply Finset.sum_congr rfl
    intro U _
    split_ifs with h
    · exact h.symm
    · omega
  rw [hcount, ← sum_mod_two]
  have hdouble : (∑ U ∈ L, incidence C U) =
      ∑ A ∈ C, ((Ridges A).filter (fun U => K ⊆ U)).card := by
    simp only [incidence,card_filter_as_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro A hA
    have he : L.filter (fun U => U ∈ Ridges A) = (Ridges A).filter (fun U => K ⊆ U) := by
      ext U
      have hu : U ∈ Ridges A → U ∈ C.biUnion Ridges :=
        fun h => Finset.mem_biUnion.mpr ⟨A,hA,h⟩
      simp only [L,Finset.mem_filter]
      tauto
    exact (card_filter_as_sum L _).symm.trans ((congrArg Finset.card he).trans (card_filter_as_sum _ _))
  rw [hdouble,sum_mod_two]
  have hzero : (∑ A ∈ C, ((Ridges A).filter (fun U => K ⊆ U)).card % 2) = 0 := by
    apply Finset.sum_eq_zero
    intro A hA
    have ha : A.card = K.card+2 := by rw [hsize A hA]; omega
    rw [card_middleRidges A K ha]
    split_ifs <;> rfl
  simp [hzero]

theorem oddBoundary_closed (hsize : ∀ A ∈ C, A.card = n+1) (hn : 0 < n) :
    ClosedSupport (OddBoundary C) n := by
  have hi : ∀ T ∈ OddBoundary C, T.card = n := by
    intro T ht
    obtain ⟨A,hA,hT⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ht).1
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.card_erase_of_mem hx,hsize A hA]
    omega
  apply ClosedSupport.of_even hi
  intro T ht x hx
  apply oddBoundary_even hsize
  rw [Finset.card_erase_of_mem hx,hi T ht]
  omega

#print axioms oddBoundary_closed
#print axioms card_middleRidges
#print axioms cyclicBoundary_simplex
#print axioms ClosedSupport.of_even
#print axioms cyclic_crossing_parity
#print axioms ClosedSupport.simplex_boundary
end CartesianDual
