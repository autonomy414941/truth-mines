module
import TruthMines.KalaiCartesianFactors.Main
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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


lemma ridges_iff {P U : Finset V} : U ∈ Ridges P ↔ U ⊆ P ∧ P.card = U.card+1 := by
  constructor
  · intro hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨Finset.erase_subset _ _,?_⟩
    rw [Finset.card_erase_of_mem hx]
    have hp : 0 < P.card := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  · rintro ⟨hs,hc⟩
    have hd : (P \ U).card = 1 := by rw [Finset.card_sdiff_of_subset hs,hc]; omega
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hd
    have hxu : x ∈ P ∧ x ∉ U := Finset.mem_sdiff.mp (by rw [hx]; simp)
    refine Finset.mem_image.mpr ⟨x,hxu.1,?_⟩
    ext y
    simp only [Finset.mem_erase]
    have he : y ∈ P ∧ y ∉ U ↔ y = x := by
      rw [← Finset.mem_sdiff,hx,Finset.mem_singleton]
    constructor
    · rintro ⟨hy,hp⟩
      by_contra hn
      exact hy (he.mp ⟨hp,hn⟩)
    · intro hu
      exact ⟨fun hz => hxu.2 (hz ▸ hu),hs hu⟩

def Incident (A : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  A.filter (fun P => U ∈ Ridges P)

lemma model_twoRidges {A : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) {U : Finset V} (hu : U ∈ A.biUnion Ridges) :
    ∃ P Q : Finset V, P ≠ Q ∧ Incident A U = {P,Q} := by
  obtain ⟨P,hPa,hPr⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp hPr
  subst U
  let p : ↥A := ⟨P,hPa⟩
  have hd : P \ {x} = P.erase x := by ext y; simp [and_comm]
  obtain ⟨q,⟨hqp,hsub⟩,hun⟩ := M.closed p x hx
  change P \ {x} ⊆ q.val at hsub
  have he : q.val.card = P.card := M.pure q p
  have hc := (ridges_iff.mp hPr).2
  have hQr : P.erase x ∈ Ridges q.val :=
    ridges_iff.mpr ⟨hd ▸ hsub,he.trans hc⟩
  refine ⟨P,q.val,fun hh => hqp (Subtype.ext hh.symm),?_⟩
  ext W
  simp only [Incident,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hWA,hWr⟩
    by_cases h : W = P
    · exact Or.inl h
    · let w : ↥A := ⟨W,hWA⟩
      have hw : w ≠ p := fun e => h (congrArg Subtype.val e)
      have hs : P \ {x} ⊆ W := hd.symm ▸ (ridges_iff.mp hWr).1
      exact Or.inr (congrArg Subtype.val (hun w ⟨hw,hs⟩))
  · rintro (rfl | rfl)
    · exact ⟨hPa,hPr⟩
    · exact ⟨q.property,hQr⟩

noncomputable def CutArcs (A C : Finset (Finset V)) : Finset (Finset V × Finset V) := by
  classical
  exact (C ×ˢ (A \ C)).filter (fun p => Adj p.1 p.2)

lemma ridge_of_adj {P Q : Finset V} (h : Adj P Q) :
    P ∩ Q ∈ Ridges P ∧ P ∩ Q ∈ Ridges Q := by
  refine ⟨ridges_iff.mpr ⟨Finset.inter_subset_left,?_⟩,
    ridges_iff.mpr ⟨Finset.inter_subset_right,?_⟩⟩
  · have e := Finset.card_sdiff_add_card_inter P Q
    rw [h.1] at e
    omega
  · have e := Finset.card_sdiff_add_card_inter Q P
    rw [h.2,Finset.inter_comm] at e
    omega

lemma adj_of_ridges {U P Q : Finset V} (hp : U ∈ Ridges P) (hq : U ∈ Ridges Q)
    (hne : P ≠ Q) : Adj P Q ∧ P ∩ Q = U := by
  have hp' := ridges_iff.mp hp
  have hq' := ridges_iff.mp hq
  have hs : U ⊆ P ∩ Q := fun x hx => Finset.mem_inter.mpr ⟨hp'.1 hx,hq'.1 hx⟩
  have hcard : (P ∩ Q).card ≤ U.card := by
    by_contra! hh
    have he₁ : P ∩ Q = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have he₂ : P ∩ Q = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (he₁.symm.trans he₂)
  have hh := (Finset.eq_of_subset_of_card_le hs hcard).symm
  have h := Finset.card_sdiff_add_card_inter P Q
  have h' := Finset.card_sdiff_add_card_inter Q P
  rw [hh] at h
  rw [Finset.inter_comm,hh] at h'
  exact ⟨⟨by omega,by omega⟩,hh⟩


private lemma incident_filter {A C : Finset (Finset V)} {U : Finset V} (hCA : C ⊆ A) :
    Incident C U = (Incident A U).filter (fun P => P ∈ C) := by
  ext T
  have hh := @hCA T
  simp only [Incident,Finset.mem_filter]
  tauto

lemma incidence_two {A C : Finset (Finset V)} {U P Q : Finset V}
    (hCA : C ⊆ A) (hPQ : P ≠ Q) (hI : Incident A U = {P,Q}) :
    incidence C U % 2 = 1 ↔ (P ∈ C ∧ Q ∉ C) ∨ (Q ∈ C ∧ P ∉ C) := by
  change (Incident C U).card % 2 = 1 ↔ _
  rw [incident_filter hCA,hI]
  by_cases hp : P ∈ C <;> by_cases hq : Q ∈ C <;>
    simp [Finset.filter_insert,Finset.filter_singleton,hp,hq,hPQ,Finset.card_insert_of_notMem]

private lemma incident_pair {A : Finset (Finset V)} {U P Q : Finset V}
    (hI : Incident A U = {P,Q}) :
    (P ∈ A ∧ U ∈ Ridges P) ∧ (Q ∈ A ∧ U ∈ Ridges Q) := by
  constructor
  · have h : P ∈ Incident A U := by rw [hI]; simp
    exact Finset.mem_filter.mp h
  · have h : Q ∈ Incident A U := by rw [hI]; simp
    exact Finset.mem_filter.mp h

theorem cut_image {A C : Finset (Finset V)} (M : FacetModel (fun p : ↥A => p.val))
    (hCA : C ⊆ A) :
    OddBoundary C = (CutArcs A C).image (fun p => p.1 ∩ p.2) := by
  classical
  ext U
  constructor
  · intro h
    obtain ⟨hU,hodd⟩ := Finset.mem_filter.mp h
    obtain ⟨B,hB,hUB⟩ := Finset.mem_biUnion.mp hU
    have hUa : U ∈ A.biUnion Ridges := Finset.mem_biUnion.mpr ⟨B,hCA hB,hUB⟩
    obtain ⟨P,Q,hn,hI⟩ := model_twoRidges M hUa
    have hp := (incident_pair hI).1
    have hq := (incident_pair hI).2
    rcases (incidence_two hCA hn hI).mp hodd with ⟨hc,hd⟩ | ⟨hc,hd⟩
    · obtain ⟨ha,he⟩ := adj_of_ridges hp.2 hq.2 hn
      exact Finset.mem_image.mpr ⟨(P,Q),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hc,Finset.mem_sdiff.mpr ⟨hq.1,hd⟩⟩,ha⟩,he⟩
    · obtain ⟨ha,he⟩ := adj_of_ridges hq.2 hp.2 hn.symm
      exact Finset.mem_image.mpr ⟨(Q,P),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hc,Finset.mem_sdiff.mpr ⟨hp.1,hd⟩⟩,ha⟩,he⟩
  · intro h
    obtain ⟨⟨P,Q⟩,h,he⟩ := Finset.mem_image.mp h
    obtain ⟨hc,ha⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hc
    obtain ⟨hQa,hQc⟩ := Finset.mem_sdiff.mp hq
    have hR := ridge_of_adj ha
    have hPn : U ∈ Ridges P := he ▸ hR.1
    have hQn : U ∈ Ridges Q := he ▸ hR.2
    have hCu : U ∈ C.biUnion Ridges := Finset.mem_biUnion.mpr ⟨P,hp,hPn⟩
    have hAu : U ∈ A.biUnion Ridges := Finset.mem_biUnion.mpr ⟨P,hCA hp,hPn⟩
    obtain ⟨B,D,hBD,hI⟩ := model_twoRidges M hAu
    have hpI : P ∈ Incident A U := Finset.mem_filter.mpr ⟨hCA hp,hPn⟩
    have hqI : Q ∈ Incident A U := Finset.mem_filter.mpr ⟨hQa,hQn⟩
    rw [hI] at hpI hqI
    have hp' := Finset.mem_insert.mp hpI
    have hq' := Finset.mem_insert.mp hqI
    simp only [Finset.mem_singleton] at hp' hq'
    refine Finset.mem_filter.mpr ⟨hCu,(incidence_two hCA hBD hI).mpr ?_⟩
    rcases hp' with e | e <;> rcases hq' with f | f <;> grind


lemma cut_image_injective {A C : Finset (Finset V)} (M : FacetModel (fun p : ↥A => p.val))
    (hCA : C ⊆ A) :
    Set.InjOn (fun p : Finset V × Finset V => p.1 ∩ p.2) (↑(CutArcs A C) : Set _) := by
  classical
  rintro ⟨P,Q⟩ hp ⟨W,Z⟩ hq he
  change (P ∩ Q) = (W ∩ Z) at he
  obtain ⟨hpa,hpadj⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqa,hqadj⟩ := Finset.mem_filter.mp hq
  obtain ⟨hPC,hQ⟩ := Finset.mem_product.mp hpa
  obtain ⟨hWC,hZ⟩ := Finset.mem_product.mp hqa
  obtain ⟨hQA,hQC⟩ := Finset.mem_sdiff.mp hQ
  obtain ⟨hZA,hZC⟩ := Finset.mem_sdiff.mp hZ
  obtain ⟨hpR,hqR⟩ := ridge_of_adj hpadj
  obtain ⟨hwR,hzR⟩ := ridge_of_adj hqadj
  have hUa : P ∩ Q ∈ A.biUnion Ridges := Finset.mem_biUnion.mpr ⟨P,hCA hPC,hpR⟩
  obtain ⟨B,D,_,hI⟩ := model_twoRidges M hUa
  have hmP : P ∈ Incident A (P ∩ Q) := Finset.mem_filter.mpr ⟨hCA hPC,hpR⟩
  have hmQ : Q ∈ Incident A (P ∩ Q) := Finset.mem_filter.mpr ⟨hQA,hqR⟩
  have hmW : W ∈ Incident A (P ∩ Q) := Finset.mem_filter.mpr ⟨hCA hWC,he.symm ▸ hwR⟩
  have hmZ : Z ∈ Incident A (P ∩ Q) := Finset.mem_filter.mpr ⟨hZA,he.symm ▸ hzR⟩
  rw [hI] at hmP hmQ hmW hmZ
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmP hmQ hmW hmZ
  apply Prod.ext <;> grind

theorem minimum_dual_cut_is_simplex {A C : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A)
    (hsize : ∀ A' ∈ A, A'.card = n+1) (hn : 0 < n)
    (hmin : (CutArcs A C).card = n+1) :
    ∃ T : Finset V, T.card = n+1 ∧
      (CutArcs A C).image (fun p => p.1 ∩ p.2) = T.image T.erase := by
  have hc : (OddBoundary C).card = n+1 := by
    rw [cut_image M hCA,Finset.card_image_of_injOn (cut_image_injective M hCA),hmin]
  have hp : 0 < (OddBoundary C).card := by rw [hc]; omega
  obtain ⟨S,hS⟩ := Finset.card_pos.mp hp
  have H := oddBoundary_closed (fun A' h => hsize A' (hCA h)) hn
  obtain ⟨a,ha,he⟩ := H.simplex_boundary hc hn hS
  refine ⟨insert a S,?_,?_⟩
  · rw [Finset.card_insert_of_notMem ha,H.uniform S hS]
  · rw [← cut_image M hCA,he]


lemma incident_exact_pair {A : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val))
    {P Q U : Finset V} (hPA : P ∈ A) (hQA : Q ∈ A)
    (hPU : U ∈ Ridges P) (hQU : U ∈ Ridges Q) (hne : P ≠ Q) :
    Incident A U = {P,Q} := by
  have hU : U ∈ A.biUnion Ridges := Finset.mem_biUnion.mpr ⟨P,hPA,hPU⟩
  obtain ⟨B,D,hBD,hI⟩ := model_twoRidges M hU
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact Finset.mem_filter.mpr ⟨hPA,hPU⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨hQA,hQU⟩
  · rw [hI,Finset.card_insert_of_notMem (show B ∉ ({D} : Finset (Finset V)) by simpa using hBD),
      Finset.card_insert_of_notMem (show P ∉ ({Q} : Finset (Finset V)) by simpa using hne),
      Finset.card_singleton,Finset.card_singleton]

/-- If the cut boundary is an existing facet's boundary, every neighbor of that
facet lies on its opposite side. -/
theorem present_cap_neighbors_cross {A C : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A)
    {T W : Finset V} (hT : T ∈ A) (hW : W ∈ A) (ha : Adj T W)
    (hb : (CutArcs A C).image (fun p => p.1 ∩ p.2) = Ridges T) :
    T ∈ C ↔ W ∉ C := by
  classical
  have hne : T ≠ W := by
    intro he
    subst W
    simp [Adj] at ha
  obtain ⟨htU,hwU⟩ := ridge_of_adj ha
  have hodd : T ∩ W ∈ OddBoundary C := by rw [cut_image M hCA,hb]; exact htU
  have hI := incident_exact_pair M hT hW htU hwU hne
  have h := (incidence_two hCA hne hI).mp (Finset.mem_filter.mp hodd).2
  tauto

/-- Every cut edge whose ridge belongs to an existing cap facet touches that cap. -/
theorem present_cap_cut_incidence {A C : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A)
    {T P Q : Finset V} (hT : T ∈ A) (hArc : (P,Q) ∈ CutArcs A C)
    (hb : (CutArcs A C).image (fun p => p.1 ∩ p.2) = Ridges T) :
    P = T ∨ Q = T := by
  classical
  obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hArc
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hm
  have hQ := Finset.mem_sdiff.mp hq
  have hne : P ≠ Q := fun he => hQ.2 (he ▸ hp)
  obtain ⟨hpU,hqU⟩ := ridge_of_adj ha
  have htU : P ∩ Q ∈ Ridges T := by
    rw [← hb]
    exact Finset.mem_image.mpr ⟨(P,Q),hArc,rfl⟩
  have hI := incident_exact_pair M (hCA hp) hQ.1 hpU hqU hne
  have htI : T ∈ Incident A (P ∩ Q) := Finset.mem_filter.mpr ⟨hT,htU⟩
  rw [hI] at htI
  simp only [Finset.mem_insert,Finset.mem_singleton] at htI
  exact htI.imp Eq.symm Eq.symm


theorem present_cap_trivial_cut {A C : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A)
    {T : Finset V} (hT : T ∈ A)
    (hconn : ∀ W ∈ A, Relation.ReflTransGen
      (fun P Q => P ∈ A ∧ Q ∈ A ∧ Adj P Q) T W)
    (hb : (CutArcs A C).image (fun p => p.1 ∩ p.2) = Ridges T) :
    C = {T} ∨ A \ C = {T} := by
  classical
  have invariant {W : Finset V} (hW : Relation.ReflTransGen
      (fun P Q => P ∈ A ∧ Q ∈ A ∧ Adj P Q) T W) :
      W = T ∨ (W ∈ C ↔ T ∉ C) := by
    induction hW with
    | refl => exact Or.inl rfl
    | @tail P Q _ hstep ih =>
      obtain ⟨hPA,hQA,ha⟩ := hstep
      by_cases hQT : Q = T
      · exact Or.inl hQT
      right
      rcases ih with hPT | hOpp
      · subst P
        have hh := present_cap_neighbors_cross M hCA hT hQA ha hb
        tauto
      · have hpq : P ∈ C ↔ Q ∈ C := by
          by_cases hp : P ∈ C <;> by_cases hq : Q ∈ C
          · simp [hp,hq]
          · have hc : (P,Q) ∈ CutArcs A C := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hp,Finset.mem_sdiff.mpr ⟨hQA,hq⟩⟩,ha⟩
            rcases present_cap_cut_incidence M hCA hT hc hb with he | he
            · exact False.elim ((hOpp.mp hp) (he ▸ hp))
            · exact False.elim (hQT he)
          · have hc : (Q,P) ∈ CutArcs A C := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hq,Finset.mem_sdiff.mpr ⟨hPA,hp⟩⟩,⟨ha.2,ha.1⟩⟩
            rcases present_cap_cut_incidence M hCA hT hc hb with he | he
            · exact False.elim (hQT he)
            · exact False.elim (hp (hOpp.mpr (he ▸ hp)))
          · simp [hp,hq]
        exact hpq.symm.trans hOpp
  by_cases htC : T ∈ C
  · left
    ext W
    simp only [Finset.mem_singleton]
    constructor
    · intro hw
      rcases invariant (hconn W (hCA hw)) with e | e
      · exact e
      · exact False.elim ((e.mp hw) htC)
    · rintro rfl
      exact htC
  · right
    ext W
    simp only [Finset.mem_sdiff,Finset.mem_singleton]
    constructor
    · rintro ⟨hw,hwn⟩
      rcases invariant (hconn W hw) with e | e
      · exact e
      · exact False.elim (hwn (e.mpr htC))
    · rintro rfl
      exact ⟨hT,htC⟩


/-- In a connected closed simplicial pseudomanifold, a cut of facet-size
cardinality with neither side a singleton determines a missing facet. -/
theorem minimum_nontrivial_dual_cut_missing {A C : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A)
    (hsize : ∀ A' ∈ A, A'.card = n+1) (hn : 0 < n)
    (hmin : (CutArcs A C).card = n+1)
    (hconn : ∀ T ∈ A, ∀ W ∈ A, Relation.ReflTransGen
      (fun P Q => P ∈ A ∧ Q ∈ A ∧ Adj P Q) T W)
    (hL : ∀ T : Finset V, C ≠ {T}) (hR : ∀ T : Finset V, A \ C ≠ {T}) :
    ∃ T : Finset V, T.card = n+1 ∧ T ∉ A ∧
      (CutArcs A C).image (fun p => p.1 ∩ p.2) = Ridges T := by
  obtain ⟨T,hT,hb⟩ := minimum_dual_cut_is_simplex M hCA hsize hn hmin
  refine ⟨T,hT,?_,hb⟩
  intro hTA
  rcases present_cap_trivial_cut M hCA hTA (hconn T hTA) hb with h | h
  · exact hL T h
  · exact hR T h


/-- The graph of a capped side is the induced dual subgraph of that side with
a single additional vertex joined to the corresponding cut endpoints. -/
theorem cap_left_dual {A C : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A)
    {T P : Finset V} (hT : T ∉ A) (hp : P ∈ C)
    (hb : (CutArcs A C).image (fun p => p.1 ∩ p.2) = Ridges T) :
    Adj P T ↔ ∃ Q ∈ A \ C, Adj P Q := by
  classical
  constructor
  · intro ha
    obtain ⟨huP,huT⟩ := ridge_of_adj ha
    rw [← hb] at huT
    obtain ⟨⟨L,Q⟩,hm,he⟩ := Finset.mem_image.mp huT
    obtain ⟨hm',hadj⟩ := Finset.mem_filter.mp hm
    obtain ⟨hLC,hQr⟩ := Finset.mem_product.mp hm'
    obtain ⟨hQA,hQC⟩ := Finset.mem_sdiff.mp hQr
    obtain ⟨hLR,hQR⟩ := ridge_of_adj hadj
    have hn : L ≠ Q := fun e => hQC (e ▸ hLC)
    have hI := incident_exact_pair M (hCA hLC) hQA (he ▸ hLR) (he ▸ hQR) hn
    have hP : P ∈ Incident A (P ∩ T) := Finset.mem_filter.mpr ⟨hCA hp,huP⟩
    rw [hI] at hP
    have he' : P = L := (Finset.mem_insert.mp hP).resolve_right
      (fun h => hQC ((Finset.mem_singleton.mp h) ▸ hp))
    exact ⟨Q,hQr,he'.symm ▸ hadj⟩
  · rintro ⟨Q,hQr,ha⟩
    have hPm := ridge_of_adj ha
    have huT : P ∩ Q ∈ Ridges T := by
      rw [← hb]
      exact Finset.mem_image.mpr ⟨(P,Q),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp,hQr⟩,ha⟩,rfl⟩
    exact (adj_of_ridges hPm.1 huT (fun he => hT (he ▸ hCA hp))).1

theorem cap_right_dual {A C : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A)
    {T Q : Finset V} (hT : T ∉ A) (hq : Q ∈ A \ C)
    (hb : (CutArcs A C).image (fun p => p.1 ∩ p.2) = Ridges T) :
    Adj Q T ↔ ∃ P ∈ C, Adj Q P := by
  classical
  obtain ⟨hQA,hQC⟩ := Finset.mem_sdiff.mp hq
  constructor
  · intro ha
    obtain ⟨huQ,huT⟩ := ridge_of_adj ha
    rw [← hb] at huT
    obtain ⟨⟨P,L⟩,hm,he⟩ := Finset.mem_image.mp huT
    obtain ⟨hm',hadj⟩ := Finset.mem_filter.mp hm
    obtain ⟨hPC,hLr⟩ := Finset.mem_product.mp hm'
    obtain ⟨hLA,hLC⟩ := Finset.mem_sdiff.mp hLr
    obtain ⟨hPR,hLR⟩ := ridge_of_adj hadj
    have hn : P ≠ L := fun e => hLC (e ▸ hPC)
    have hI := incident_exact_pair M (hCA hPC) hLA (he ▸ hPR) (he ▸ hLR) hn
    have hQ : Q ∈ Incident A (Q ∩ T) := Finset.mem_filter.mpr ⟨hQA,huQ⟩
    rw [hI] at hQ
    have he' : Q = L := Finset.mem_singleton.mp ((Finset.mem_insert.mp hQ).resolve_left
      (fun h => hQC (h.symm ▸ hPC)))
    have hd : Adj Q P := he'.symm ▸ (show Adj L P from ⟨hadj.2,hadj.1⟩)
    exact ⟨P,hPC,hd⟩
  · rintro ⟨P,hPC,ha⟩
    have hPm := ridge_of_adj ha
    have huT : Q ∩ P ∈ Ridges T := by
      rw [Finset.inter_comm,← hb]
      exact Finset.mem_image.mpr ⟨(P,Q),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hPC,hq⟩,⟨ha.2,ha.1⟩⟩,rfl⟩
    exact (adj_of_ridges hPm.1 huT (fun he => hT (he ▸ hQA))).1


/-- Star connectivity prevents a vertex outside the interface from occurring
on both sides of the cut. -/
theorem cut_vertex_overlap {A C : Finset (Finset V)} {T : Finset V}
    (hb : (CutArcs A C).image (fun p => p.1 ∩ p.2) = Ridges T)
    {x : V} {P Q : Finset V} (hp : P ∈ C) (hq : Q ∉ C)
    (hpath : Relation.ReflTransGen (fun L R =>
      L ∈ A ∧ R ∈ A ∧ x ∈ L ∧ x ∈ R ∧ Adj L R) P Q) :
    x ∈ T := by
  classical
  by_contra hx
  have hi : ∀ {W : Finset V}, Relation.ReflTransGen (fun L R =>
      L ∈ A ∧ R ∈ A ∧ x ∈ L ∧ x ∈ R ∧ Adj L R) P W → W ∈ C := by
    intro W hw
    induction hw with
    | refl => exact hp
    | @tail L R _ hstep ih =>
      by_contra hn
      obtain ⟨_,hRA,hxL,hxR,ha⟩ := hstep
      have hm : (L,R) ∈ CutArcs A C := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ih,Finset.mem_sdiff.mpr ⟨hRA,hn⟩⟩,ha⟩
      have h : L ∩ R ∈ Ridges T := by
        rw [← hb]
        exact Finset.mem_image.mpr ⟨(L,R),hm,rfl⟩
      exact hx ((ridges_iff.mp h).1 (Finset.mem_inter.mpr ⟨hxL,hxR⟩))
  exact hq (hi hpath)

#print axioms cut_vertex_overlap
#print axioms cap_left_dual
#print axioms cap_right_dual

section Gluing

variable {W : Type*} {L R : Set V} {L' R' : Set W}

/-- Two compatible isomorphisms of the capped sides combine to an isomorphism
on their total support. The conditions on the intersection are on vertices,
not on orientations or topological realizations. -/
theorem glue_bijOn {f g : V → W}
    (hf : Set.BijOn f L L') (hg : Set.BijOn g R R')
    (hi : Set.BijOn f (L ∩ R) (L' ∩ R'))
    (he : Set.EqOn f g (L ∩ R)) :
    ∃ h : V → W, Set.BijOn h (L ∪ R) (L' ∪ R') ∧
      Set.EqOn h f L ∧ Set.EqOn h g R := by
  classical
  let h := fun x => if x ∈ L then f x else g x
  have hl : Set.EqOn h f L := by intro x hx; simp [h,hx]
  have hr : Set.EqOn h g R := by
    intro x hx
    by_cases hh : x ∈ L
    · simp [h,hh,he ⟨hh,hx⟩]
    · simp [h,hh]
  refine ⟨h,⟨?_,?_,?_⟩,hl,hr⟩
  · intro x hx
    rcases hx with hx | hx
    · exact Or.inl (hl hx ▸ hf.1 hx)
    · exact Or.inr (hr hx ▸ hg.1 hx)
  · intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hf.2.1 hx hy ((hl hx).symm.trans (hxy.trans (hl hy)))
    · have hEq : f x = g y := (hl hx).symm.trans (hxy.trans (hr hy))
      have hI : f x ∈ L' ∩ R' := ⟨hf.1 hx,hEq.symm ▸ hg.1 hy⟩
      obtain ⟨z,hz,hfz⟩ := hi.2.2 hI
      have hzx := hf.2.1 hz.1 hx hfz
      have hzy := hg.2.1 hz.2 hy ((he hz).symm.trans (hfz.trans hEq))
      exact hzx.symm.trans hzy
    · have hEq : f y = g x := (hl hy).symm.trans (hxy.symm.trans (hr hx))
      have hI : f y ∈ L' ∩ R' := ⟨hf.1 hy,hEq.symm ▸ hg.1 hx⟩
      obtain ⟨z,hz,hfz⟩ := hi.2.2 hI
      have hzy := hf.2.1 hz.1 hy hfz
      have hzx := hg.2.1 hz.2 hx ((he hz).symm.trans (hfz.trans hEq))
      exact hzx.symm.trans hzy
    · exact hg.2.1 hx hy ((hr hx).symm.trans (hxy.trans (hr hy)))
  · intro y hy
    rcases hy with hy | hy
    · obtain ⟨x,hx,he'⟩ := hf.2.2 hy
      exact ⟨x,Or.inl hx,(hl hx).trans he'⟩
    · obtain ⟨x,hx,he'⟩ := hg.2.2 hy
      exact ⟨x,Or.inr hx,(hr hx).trans he'⟩

variable [DecidableEq W]

/-- Agreement on paired opposite ridges yields agreement on cap vertices.
This is the combinatorial compatibility check when reconstruction maps of the
two capped dual graphs preserve the specified cut edges. -/
theorem cap_maps_agree {f g : V → W} {T : Finset V} {T' : Finset W}
    (hf : Set.MapsTo f (↑T : Set V) (↑T' : Set W))
    (hg : Set.MapsTo g (↑T : Set V) (↑T' : Set W))
    (hr : ∀ x ∈ T, ∃ y ∈ T', f x ∉ T'.erase y ∧ g x ∉ T'.erase y) :
    Set.EqOn f g (↑T : Set V) := by
  intro x hx
  obtain ⟨y,_,hf',hg'⟩ := hr x hx
  have hfy : f x = y := by
    by_contra h
    exact hf' (Finset.mem_erase.mpr ⟨h,hf hx⟩)
  have hgy : g x = y := by
    by_contra h
    exact hg' (Finset.mem_erase.mpr ⟨h,hg hx⟩)
  exact hfy.trans hgy.symm


theorem cap_agreement_of_arcs
    {A C : Finset (Finset V)} {A' C' : Finset (Finset W)}
    {T : Finset V} {T' : Finset W} {f g : V → W}
    (hCA : C ⊆ A) (hT : T ∉ A)
    (hb : (CutArcs A C).image (fun p => p.1 ∩ p.2) = Ridges T)
    (hb' : (CutArcs A' C').image (fun p => p.1 ∩ p.2) = Ridges T')
    (hf : Set.MapsTo f (↑T : Set V) (↑T' : Set W))
    (hg : Set.MapsTo g (↑T : Set V) (↑T' : Set W))
    (hmatch : ∀ P Q, (P,Q) ∈ CutArcs A C →
      ∃ P' Q', (P',Q') ∈ CutArcs A' C' ∧
        (∀ x ∈ T, f x ∈ P' ↔ x ∈ P) ∧ (∀ x ∈ T, g x ∈ Q' ↔ x ∈ Q)) :
    Set.EqOn f g (↑T : Set V) := by
  classical
  apply cap_maps_agree hf hg
  intro x hx
  have h : T.erase x ∈ Ridges T := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have h₀ := h
  rw [← hb] at h
  obtain ⟨⟨P,Q⟩,hpq,he⟩ := Finset.mem_image.mp h
  obtain ⟨hm,hadj⟩ := Finset.mem_filter.mp hpq
  obtain ⟨hPC,hQ⟩ := Finset.mem_product.mp hm
  have hQA := (Finset.mem_sdiff.mp hQ).1
  obtain ⟨hpR,hqR⟩ := ridge_of_adj hadj
  have hpE : P ∩ T = T.erase x :=
    (adj_of_ridges (he ▸ hpR) h₀ (fun hh => hT (hh ▸ hCA hPC))).2
  have hqE : Q ∩ T = T.erase x :=
    (adj_of_ridges (he ▸ hqR) h₀ (fun hh => hT (hh ▸ hQA))).2
  have hxp : x ∉ P := fun hxP => (Finset.notMem_erase _ _)
    (hpE ▸ Finset.mem_inter.mpr ⟨hxP,hx⟩)
  have hxq : x ∉ Q := fun hxQ => (Finset.notMem_erase _ _)
    (hqE ▸ Finset.mem_inter.mpr ⟨hxQ,hx⟩)
  obtain ⟨P',Q',hpq',hp',hq'⟩ := hmatch P Q hpq
  have h' : P' ∩ Q' ∈ Ridges T' := by
    rw [← hb']
    exact Finset.mem_image.mpr ⟨(P',Q'),hpq',rfl⟩
  obtain ⟨y,hy,hY⟩ := Finset.mem_image.mp h'
  refine ⟨y,hy,?_,?_⟩
  · intro hh
    exact hxp ((hp' x hx).mp ((Finset.mem_inter.mp (hY ▸ hh)).1))
  · intro hh
    exact hxq ((hq' x hx).mp ((Finset.mem_inter.mp (hY ▸ hh)).2))


/-- A common ordered cut pairing makes the two side reconstructions compatible.
The remaining hypotheses about supports are exactly what capping and star
connectivity provide: both supports meet on the cap, and every original
facet is contained in the support of its side. -/
theorem cut_reconstruction_glue
    {A C : Finset (Finset V)} {A' C' : Finset (Finset W)}
    {T : Finset V} {T' : Finset W} {f g : V → W}
    (hCA : C ⊆ A) (hT : T ∉ A)
    (hb : (CutArcs A C).image (fun p => p.1 ∩ p.2) = Ridges T)
    (hb' : (CutArcs A' C').image (fun p => p.1 ∩ p.2) = Ridges T')
    (hIntersect : L ∩ R = (↑T : Set V)) (hIntersect' : L' ∩ R' = (↑T' : Set W))
    (hf : Set.BijOn f L L') (hg : Set.BijOn g R R')
    (hfT : Set.BijOn f (↑T : Set V) (↑T' : Set W))
    (hgT : Set.MapsTo g (↑T : Set V) (↑T' : Set W))
    {I : Type*} (D : I → Prop) (P : I → Finset V) (P' : I → Finset W)
    (hLP : ∀ i, D i → (↑(P i) : Set V) ⊆ L)
    (hRP : ∀ i, ¬ D i → (↑(P i) : Set V) ⊆ R)
    (hLf : ∀ i, D i → f '' (↑(P i) : Set V) = ↑(P' i))
    (hRg : ∀ i, ¬ D i → g '' (↑(P i) : Set V) = ↑(P' i))
    (hmatch : ∀ P Q, (P,Q) ∈ CutArcs A C →
      ∃ P' Q', (P',Q') ∈ CutArcs A' C' ∧
        (∀ x ∈ T, f x ∈ P' ↔ x ∈ P) ∧ (∀ x ∈ T, g x ∈ Q' ↔ x ∈ Q)) :
    ∃ h : V → W, Set.BijOn h (L ∪ R) (L' ∪ R') ∧
      ∀ i, h '' (↑(P i) : Set V) = ↑(P' i) := by
  classical
  have hSame := cap_agreement_of_arcs hCA hT hb hb' hfT.1 hgT hmatch
  have hB : Set.BijOn f (L ∩ R) (L' ∩ R') := by rw [hIntersect,hIntersect']; exact hfT
  have hE : Set.EqOn f g (L ∩ R) := by rw [hIntersect]; exact hSame
  obtain ⟨h,hBij,hL,hR⟩ := glue_bijOn hf hg hB hE
  refine ⟨h,hBij,?_⟩
  intro i
  by_cases hi : D i
  · have eq : h '' (↑(P i) : Set V) = f '' (↑(P i) : Set V) :=
      (hL.mono (hLP i hi)).image_eq
    exact eq.trans (hLf i hi)
  · have eq : h '' (↑(P i) : Set V) = g '' (↑(P i) : Set V) :=
      (hR.mono (hRP i hi)).image_eq
    exact eq.trans (hRg i hi)

end Gluing


def VertexSupport (D : Finset (Finset V)) : Finset V := D.biUnion id

lemma mem_vertexSupport {D : Finset (Finset V)} {x : V} :
    x ∈ VertexSupport D ↔ ∃ U ∈ D, x ∈ U := Finset.mem_biUnion

lemma oddBoundary_support_subset (D : Finset (Finset V)) :
    VertexSupport (OddBoundary D) ⊆ VertexSupport D := by
  intro x hx
  obtain ⟨T,hT,hxT⟩ := mem_vertexSupport.mp hx
  obtain ⟨P,hP,hTP⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hT).1
  exact mem_vertexSupport.mpr ⟨P,hP,(ridges_iff.mp hTP).1 hxT⟩

lemma ridge_erase_of_notMem {T P : Finset V} {x : V} (hP : P ∈ Ridges T) (hx : x ∈ T)
    (hn : x ∉ P) : P = T.erase x := by
  have ⟨hs,hc⟩ := ridges_iff.mp hP
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hy),hs hy⟩
  · rw [Finset.card_erase_of_mem hx,hc]
    omega

lemma cap_pair_exact {T P Q : Finset V} (hP : P ∈ Ridges T) (hQ : Q ∈ Ridges T)
    (hne : P ≠ Q) : Incident (Ridges T) (P ∩ Q) = {P,Q} := by
  classical
  have hp := ridges_iff.mp hP
  have hq := ridges_iff.mp hQ
  have hPcard : P.card = Q.card := by omega
  have hCard : (P ∩ Q).card + 1 = P.card := by
    have hlt : (P ∩ Q).card < P.card := by
      by_contra! h
      have e1 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : P ∩ Q ⊆ P) h
      have e2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : P ∩ Q ⊆ Q)
        (by omega)
      exact hne (e1.symm.trans e2)
    obtain ⟨x,hx,hxP⟩ := Finset.mem_image.mp hP
    obtain ⟨y,hy,hyQ⟩ := Finset.mem_image.mp hQ
    have hXY : x ≠ y := fun e => hne (hxP.symm.trans (e.symm ▸ hyQ))
    have hxQ : x ∈ Q := by rw [← hyQ]; exact Finset.mem_erase.mpr ⟨hXY,hx⟩
    have hPsd : P \ Q = {y} := by
      rw [← hxP,← hyQ]
      ext z
      simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton]
      grind
    have h := Finset.card_sdiff_add_card_inter P Q
    rw [hPsd,Finset.card_singleton] at h
    omega
  have hKcard : T.card = (P ∩ Q).card + 2 := by omega
  have he : Incident (Ridges T) (P ∩ Q) =
      (Ridges T).filter (fun U => P ∩ Q ⊆ U) := by
    ext U
    simp only [Incident,Finset.mem_filter,ridges_iff]
    constructor
    · exact fun ⟨hu,hs,_⟩ => ⟨hu,hs⟩
    · rintro ⟨hu,hs⟩
      have hl := hu.2
      exact ⟨hu,hs,by omega⟩
  have hsub : P ∩ Q ⊆ T := Finset.inter_subset_left.trans hp.1
  have hcard : (Incident (Ridges T) (P ∩ Q)).card = 2 := by
    rw [he,card_middleRidges T (P ∩ Q) hKcard]
    simp [hsub]
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro U hU
    rw [he]
    rcases Finset.mem_insert.mp hU with rfl | hx
    · exact Finset.mem_filter.mpr ⟨hP,Finset.inter_subset_left⟩
    · obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.mem_filter.mpr ⟨hQ,Finset.inter_subset_right⟩
  · rw [hcard,Finset.card_insert_of_notMem (show P ∉ ({Q} : Finset (Finset V)) by simpa using hne),
      Finset.card_singleton]




theorem simplex_split_boundary_full {T : Finset V} {C D : Finset (Finset V)}
    (hC : C ⊆ Ridges T) (hD : D ⊆ Ridges T) (hd : Disjoint C D)
    (hc : 2 ≤ C.card) (hdc : 2 ≤ D.card) :
    T ⊆ VertexSupport (OddBoundary C) := by
  classical
  intro x hx
  have hxP : ∃ P ∈ C, x ∈ P := by
    by_contra hn
    have hs : C ⊆ {T.erase x} := by
      intro P hP
      by_cases h : x ∈ P
      · exact False.elim (hn ⟨P,hP,h⟩)
      · exact Finset.mem_singleton.mpr (ridge_erase_of_notMem (hC hP) hx h)
    have hh := Finset.card_le_card hs
    rw [Finset.card_singleton] at hh
    omega
  have hxQ : ∃ Q ∈ D, x ∈ Q := by
    by_contra hn
    have hs : D ⊆ {T.erase x} := by
      intro Q hQ
      by_cases h : x ∈ Q
      · exact False.elim (hn ⟨Q,hQ,h⟩)
      · exact Finset.mem_singleton.mpr (ridge_erase_of_notMem (hD hQ) hx h)
    have hh := Finset.card_le_card hs
    rw [Finset.card_singleton] at hh
    omega
  obtain ⟨P,hP,hPm⟩ := hxP
  obtain ⟨Q,hQ,hQm⟩ := hxQ
  have hnQ : Q ∉ C := fun hh => Finset.disjoint_left.mp hd hh hQ
  have hne : P ≠ Q := fun he => hnQ (he ▸ hP)
  have hpR := hC hP
  have hqR := hD hQ
  have hPair := cap_pair_exact hpR hqR hne
  have hpAdj := (adj_of_ridges (U := P ∩ Q) ?_ ?_ hne).1
  · have hr := (ridge_of_adj hpAdj).1
    have hp : P ∩ Q ∈ C.biUnion Ridges := Finset.mem_biUnion.mpr ⟨P,hP,hr⟩
    have hb : P ∩ Q ∈ OddBoundary C := Finset.mem_filter.mpr
      ⟨hp,(incidence_two hC hne hPair).mpr (Or.inl ⟨hP,hnQ⟩)⟩
    exact mem_vertexSupport.mpr ⟨P ∩ Q,hb,Finset.mem_inter.mpr ⟨hPm,hQm⟩⟩
  · have hp := Finset.mem_filter.mp (show P ∈ Incident (Ridges T) (P ∩ Q) by rw [hPair]; simp)
    exact hp.2
  · have hq := Finset.mem_filter.mp (show Q ∈ Incident (Ridges T) (P ∩ Q) by rw [hPair]; simp)
    exact hq.2


lemma cap_two_ridges_union {T P Q : Finset V} (hP : P ∈ Ridges T)
    (hQ : Q ∈ Ridges T) (hne : P ≠ Q) : P ∪ Q = T := by
  classical
  ext x
  simp only [Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact (ridges_iff.mp hP).1 h
    · exact (ridges_iff.mp hQ).1 h
  · intro hx
    by_contra! hn
    exact hne ((ridge_erase_of_notMem hP hx hn.1).trans
      (ridge_erase_of_notMem hQ hx hn.2).symm)

/-- Two different simplices cannot share two different ridges. -/
theorem cap_boundary_eq_of_common {T T' : Finset V} {C : Finset (Finset V)}
    (hC : C ⊆ Ridges T) (hC' : C ⊆ Ridges T') (hc : 2 ≤ C.card) : T = T' := by
  have hh : 1 < C.card := by omega
  obtain ⟨P,hP,Q,hQ,hne⟩ := Finset.one_lt_card.mp hh
  exact (cap_two_ridges_union (hC hP) (hC hQ) hne).symm.trans
    (cap_two_ridges_union (hC' hP) (hC' hQ) hne)

/-- The equality-case obstruction in minimum-cut uncrossing: two boundaries
cannot share a nontrivial common group while their nonempty other groups are
disjoint. -/
theorem no_overlapping_simplex_boundaries {T T' : Finset V} {C D E : Finset (Finset V)}
    (h₁ : C ∪ D = Ridges T) (h₂ : C ∪ E = Ridges T') (hc : 2 ≤ C.card)
    (hd : D.Nonempty) (hCD : Disjoint C D) (hDE : Disjoint D E) : False := by
  have hCT : C ⊆ Ridges T := fun x hx => h₁ ▸ Finset.mem_union_left _ hx
  have hCT' : C ⊆ Ridges T' := fun x hx => h₂ ▸ Finset.mem_union_left _ hx
  have he := cap_boundary_eq_of_common hCT hCT' hc
  obtain ⟨x,hx⟩ := hd
  have h : x ∈ C ∪ E := h₂.symm ▸ (he ▸ (h₁ ▸ Finset.mem_union_right _ hx))
  rcases Finset.mem_union.mp h with h | h
  · exact Finset.disjoint_left.mp hCD h hx
  · exact Finset.disjoint_left.mp hDE hx h


lemma oddBoundary_in_ambient {C : Finset (Finset V)} {U : Finset V} :
    U ∈ OddBoundary C ↔ incidence C U % 2 = 1 := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    have hf : 0 < (Incident C U).card := by
      change (Incident C U).card % 2 = 1 at h
      omega
    obtain ⟨T,hT⟩ := Finset.card_pos.mp hf
    obtain ⟨ht,hur⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨T,ht,hur⟩,h⟩

lemma oddBoundary_disjoint_union {C D : Finset (Finset V)} (h : Disjoint C D) :
    OddBoundary (C ∪ D) =
      (OddBoundary C \ OddBoundary D) ∪ (OddBoundary D \ OddBoundary C) := by
  classical
  ext U
  simp only [Finset.mem_union,Finset.mem_sdiff,oddBoundary_in_ambient]
  have hc : incidence (C ∪ D) U = incidence C U + incidence D U := by
    unfold incidence
    rw [Finset.filter_union]
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_left.mpr
    intro T hl hr
    exact Finset.disjoint_left.mp h (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hr).1
  rw [hc]
  omega

lemma symdiff_card_identity {X : Type*} [DecidableEq X] (P Q : Finset X) :
    ((P \ Q) ∪ (Q \ P)).card + 2 * (P ∩ Q).card = P.card + Q.card := by
  have hD : Disjoint (P \ Q) (Q \ P) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  rw [Finset.card_union_of_disjoint hD]
  have h₁ := Finset.card_sdiff_add_card_inter P Q
  have h₂ := Finset.card_sdiff_add_card_inter Q P
  rw [Finset.inter_comm] at h₂
  omega

/-- In dimension at least two, two disjoint facet sets cannot both determine
minimum cuts while their union determines another minimum cut. -/
theorem no_three_minimum_dual_cuts {A C D : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hC : C ⊆ A) (hD : D ⊆ A)
    (hCD : Disjoint C D) (hsize : ∀ T ∈ A, T.card = n+1) (hn : 2 ≤ n)
    (hc : (CutArcs A C).card = n+1) (hd : (CutArcs A D).card = n+1)
    (hu : (CutArcs A (C ∪ D)).card = n+1) : False := by
  have hcu : C ∪ D ⊆ A := Finset.union_subset hC hD
  have sizeBoundary {E : Finset (Finset V)} (hEA : E ⊆ A) : (OddBoundary E).card = (CutArcs A E).card := by
    rw [cut_image M hEA,Finset.card_image_of_injOn (cut_image_injective M hEA)]
  have cC := (sizeBoundary hC).trans hc
  have cD := (sizeBoundary hD).trans hd
  have cU := (sizeBoundary hcu).trans hu
  rw [oddBoundary_disjoint_union hCD] at cU
  have hcard := symdiff_card_identity (OddBoundary C) (OddBoundary D)
  rw [cU,cC,cD] at hcard
  have hlarge : 2 ≤ (OddBoundary C ∩ OddBoundary D).card := by omega
  obtain ⟨T,_,hT⟩ := minimum_dual_cut_is_simplex M hC hsize (by omega) hc
  obtain ⟨W,_,hW⟩ := minimum_dual_cut_is_simplex M hD hsize (by omega) hd
  rw [← cut_image M hC] at hT
  rw [← cut_image M hD] at hW
  change OddBoundary C = Ridges T at hT
  change OddBoundary D = Ridges W at hW
  have he := cap_boundary_eq_of_common
    (show OddBoundary C ∩ OddBoundary D ⊆ Ridges T by rw [← hT]; exact Finset.inter_subset_left)
    (show OddBoundary C ∩ OddBoundary D ⊆ Ridges W by rw [← hW]; exact Finset.inter_subset_right)
    hlarge
  have hEq : OddBoundary C = OddBoundary D := hT.trans (he ▸ hW.symm)
  rw [hEq] at cU
  simp at cU


lemma oddBoundary_ambient {A C : Finset (Finset V)} (hCA : C ⊆ A) :
    OddBoundary C = (A.biUnion Ridges).filter (fun U => incidence C U % 2 = 1) := by
  ext U
  constructor
  · intro h
    obtain ⟨ha,ho⟩ := Finset.mem_filter.mp h
    obtain ⟨T,ht,hr⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨T,hCA ht,hr⟩,ho⟩
  · intro h
    exact oddBoundary_in_ambient.mpr (Finset.mem_filter.mp h).2

theorem cut_uncross {A C D : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A) (hDA : D ⊆ A) :
    (CutArcs A (C ∩ D)).card + (CutArcs A (C ∪ D)).card ≤
      (CutArcs A C).card + (CutArcs A D).card := by
  classical
  have hi : C ∩ D ⊆ A := Finset.inter_subset_left.trans hCA
  have hu : C ∪ D ⊆ A := Finset.union_subset hCA hDA
  have sizeBoundary {E : Finset (Finset V)} (hEA : E ⊆ A) : (OddBoundary E).card = (CutArcs A E).card := by
    rw [cut_image M hEA,Finset.card_image_of_injOn (cut_image_injective M hEA)]
  rw [← sizeBoundary hi,← sizeBoundary hu,← sizeBoundary hCA,← sizeBoundary hDA,
    oddBoundary_ambient hi,oddBoundary_ambient hu,oddBoundary_ambient hCA,oddBoundary_ambient hDA]
  simp only [card_filter_as_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro U hU
  obtain ⟨P,Q,hne,hpair⟩ := model_twoRidges M hU
  simp only [incidence_two hi hne hpair,incidence_two hu hne hpair,
    incidence_two hCA hne hpair,incidence_two hDA hne hpair]
  by_cases hPC : P ∈ C <;> by_cases hQC : Q ∈ C <;> by_cases hPD : P ∈ D <;>
    by_cases hQD : Q ∈ D <;> simp [hPC,hQC,hPD,hQD]

theorem cut_complement_card {A C : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A) :
    (CutArcs A (A \ C)).card = (CutArcs A C).card := by
  classical
  have hs : A \ C ⊆ A := Finset.sdiff_subset
  have sizeBoundary {E : Finset (Finset V)} (hEA : E ⊆ A) : (OddBoundary E).card = (CutArcs A E).card := by
    rw [cut_image M hEA,Finset.card_image_of_injOn (cut_image_injective M hEA)]
  rw [← sizeBoundary hs,← sizeBoundary hCA,oddBoundary_ambient hs,oddBoundary_ambient hCA]
  congr 1
  ext U
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hU,h⟩ <;> refine ⟨hU,?_⟩
  all_goals
    obtain ⟨P,Q,hne,hp⟩ := model_twoRidges M hU
    have hPA := (incident_pair hp).1.1
    have hQA := (incident_pair hp).2.1
    rw [incidence_two hs hne hp] at *
    rw [incidence_two hCA hne hp] at *
    simp only [Finset.mem_sdiff,hPA,hQA,true_and] at *
    tauto


/-- Under the standard lower bound of one facet-size for every proper cut,
two facet-size cuts cannot cross when dimension is at least two. -/
theorem minimum_dual_cuts_noncrossing {A C D : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A) (hDA : D ⊆ A)
    (hsize : ∀ T ∈ A, T.card = n+1) (hn : 2 ≤ n)
    (mincut : ∀ E ⊆ A, E.Nonempty → (A \ E).Nonempty → n+1 ≤ (CutArcs A E).card)
    (hc : (CutArcs A C).card = n+1) (hd : (CutArcs A D).card = n+1)
    (h11 : (C ∩ D).Nonempty) (h10 : (C \ D).Nonempty)
    (h01 : (D \ C).Nonempty) (h00 : (A \ (C ∪ D)).Nonempty) : False := by
  classical
  have hCint : C ∩ D ⊆ A := Finset.inter_subset_left.trans hCA
  have hCun : C ∪ D ⊆ A := Finset.union_subset hCA hDA
  have h11' : (A \ (C ∩ D)).Nonempty := by
    obtain ⟨x,hx⟩ := h00
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hx
    exact ⟨x,Finset.mem_sdiff.mpr ⟨ha,fun hh => hn (Finset.mem_union_left _ (Finset.mem_inter.mp hh).1)⟩⟩
  have h11min := mincut (C ∩ D) hCint h11 h11'
  have hUnmin := mincut (C ∪ D) hCun (h11.mono (by intro x hx; exact Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)) h00
  have hle := cut_uncross M hCA hDA
  have hicut : (CutArcs A (C ∩ D)).card = n+1 := by omega
  have hs : A \ D ⊆ A := Finset.sdiff_subset
  have hEq : C ∩ (A \ D) = C \ D := by
    ext x
    have h : x ∈ C → x ∈ A := @hCA x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hle' := cut_uncross M hCA hs
  rw [hEq,cut_complement_card M hDA] at hle'
  have hUn' : (C ∪ (A \ D)).Nonempty := by
    obtain ⟨x,hx⟩ := h10
    exact ⟨x,Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1⟩
  have hUnC' : (A \ (C ∪ (A \ D))).Nonempty := by
    obtain ⟨x,hx⟩ := h01
    obtain ⟨hxd,hxc⟩ := Finset.mem_sdiff.mp hx
    exact ⟨x,Finset.mem_sdiff.mpr ⟨hDA hxd,fun hh =>
      (Finset.mem_union.mp hh).elim hxc (fun hd' => (Finset.mem_sdiff.mp hd').2 hxd)⟩⟩
  have h10' : (A \ (C \ D)).Nonempty := by
    obtain ⟨x,hx⟩ := h11
    obtain ⟨hxc,hxd⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_sdiff.mpr ⟨hCA hxc,fun hh => (Finset.mem_sdiff.mp hh).2 hxd⟩⟩
  have h10min := mincut (C \ D) (Finset.sdiff_subset.trans hCA) h10 h10'
  have hUnmin' := mincut (C ∪ (A \ D)) (Finset.union_subset hCA hs) hUn' hUnC'
  have hdcut : (CutArcs A (C \ D)).card = n+1 := by omega
  have hdj : Disjoint (C ∩ D) (C \ D) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    exact (Finset.mem_sdiff.mp h₂).2 (Finset.mem_inter.mp h₁).2
  have hUn : (C ∩ D) ∪ (C \ D) = C := by
    ext x
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  exact no_three_minimum_dual_cuts M hCint (Finset.sdiff_subset.trans hCA) hdj
    hsize hn hicut hdcut (hUn.symm ▸ hc)


lemma ClosedSupport.card_lower (H : ClosedSupport C n) (hc : C.Nonempty) : n+1 ≤ C.card := by
  classical
  obtain ⟨T,ht⟩ := hc
  have hw (x : ↥T) : ∃ U ∈ C, U ≠ T ∧ T.erase x.val ⊆ U :=
    H.partner T ht x.val x.property
  choose U hU hne hsub using hw
  have hdrop (x : ↥T) : x.val ∉ U x := by
    obtain ⟨a,ha,he⟩ := H.exchange ht (hU x) (hne x) x.property (hsub x)
    rw [he]
    have hh : x.val ≠ a := fun e => ha (e ▸ x.property)
    simp [hh]
  have hind : Function.Injective U := by
    intro x y e
    by_contra hh
    have hn : x.val ≠ y.val := fun he => hh (Subtype.ext he)
    have hm : x.val ∈ U y := hsub y (Finset.mem_erase.mpr ⟨hn,x.property⟩)
    exact hdrop x (e ▸ hm)
  have hTn : T ∉ T.attach.image U := by
    intro hh
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hh
    exact hne x he
  have hs : insert T (T.attach.image U) ⊆ C := by
    intro P hp
    rcases Finset.mem_insert.mp hp with rfl | ho
    · exact ht
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ho
      exact hU x
  have htcard := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hTn,Finset.card_image_of_injective _ hind,
    Finset.card_attach,H.uniform T ht] at htcard
  exact htcard

theorem dual_cut_lower {A C : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A)
    (hsize : ∀ T ∈ A, T.card = n+1) (hn : 0 < n)
    (hconn : ∀ T ∈ A, ∀ W ∈ A, Relation.ReflTransGen
      (fun P Q => P ∈ A ∧ Q ∈ A ∧ Adj P Q) T W)
    (hc : C.Nonempty) (hd : (A \ C).Nonempty) :
    n+1 ≤ (CutArcs A C).card := by
  classical
  obtain ⟨T,hT⟩ := hc
  obtain ⟨W,hW⟩ := hd
  obtain ⟨hWA,hWC⟩ := Finset.mem_sdiff.mp hW
  have hex : (CutArcs A C).Nonempty := by
    by_contra hne
    have hStay {Q : Finset V} (hP : Relation.ReflTransGen
        (fun P Q => P ∈ A ∧ Q ∈ A ∧ Adj P Q) T Q) : Q ∈ C := by
      induction hP with
      | refl => exact hT
      | @tail X Y _ hadj ih =>
        by_contra hh
        obtain ⟨_,hYA,ha⟩ := hadj
        have hArc : (X,Y) ∈ CutArcs A C := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ih,Finset.mem_sdiff.mpr ⟨hYA,hh⟩⟩,ha⟩
        exact hne ⟨(X,Y),hArc⟩
    exact hWC (hStay (hconn T (hCA hT) W hWA))
  have hB : (OddBoundary C).Nonempty := by
    rw [cut_image M hCA]
    exact hex.image _
  have hL := (oddBoundary_closed (fun U hU => hsize U (hCA hU)) hn).card_lower hB
  rwa [cut_image M hCA,Finset.card_image_of_injOn (cut_image_injective M hCA)] at hL

theorem connected_minimum_dual_cuts_noncrossing {A C D : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A) (hDA : D ⊆ A)
    (hsize : ∀ T ∈ A, T.card = n+1) (hn : 2 ≤ n)
    (hconn : ∀ T ∈ A, ∀ U ∈ A, Relation.ReflTransGen
      (fun P Q => P ∈ A ∧ Q ∈ A ∧ Adj P Q) T U)
    (hc : (CutArcs A C).card = n+1) (hd : (CutArcs A D).card = n+1)
    (h11 : (C ∩ D).Nonempty) (h10 : (C \ D).Nonempty)
    (h01 : (D \ C).Nonempty) (h00 : (A \ (C ∪ D)).Nonempty) : False :=
  minimum_dual_cuts_noncrossing M hCA hDA hsize hn
    (fun _ he => dual_cut_lower M he hsize (by omega) hconn) hc hd h11 h10 h01 h00


/-- Orienting all minimum cuts away from a fixed facet produces a laminar
family; neither a shelling nor any geometric embedding is needed. -/
theorem rooted_minimum_dual_cuts_laminar {A C D : Finset (Finset V)}
    (M : FacetModel (fun p : ↥A => p.val)) (hCA : C ⊆ A) (hDA : D ⊆ A)
    (hsize : ∀ T ∈ A, T.card = n+1) (hn : 2 ≤ n)
    (hconn : ∀ T ∈ A, ∀ U ∈ A, Relation.ReflTransGen
      (fun P Q => P ∈ A ∧ Q ∈ A ∧ Adj P Q) T U)
    (hc : (CutArcs A C).card = n+1) (hd : (CutArcs A D).card = n+1)
    {root : Finset V} (ha : root ∈ A) (hC : root ∉ C) (hD : root ∉ D) :
    Disjoint C D ∨ C ⊆ D ∨ D ⊆ C := by
  classical
  by_contra! h
  have h₁ : (C ∩ D).Nonempty := by
    by_contra! he
    exact h.1 (Finset.disjoint_left.mpr (fun _ hx hy => (Finset.notMem_empty _) (he ▸ Finset.mem_inter.mpr ⟨hx,hy⟩)))
  have h₂ : (C \ D).Nonempty := by
    by_contra! he
    exact h.2.1 (fun x hx => by by_contra hn'; exact (Finset.notMem_empty _) (he ▸ Finset.mem_sdiff.mpr ⟨hx,hn'⟩))
  have h₃ : (D \ C).Nonempty := by
    by_contra! he
    exact h.2.2 (fun x hx => by by_contra hn'; exact (Finset.notMem_empty _) (he ▸ Finset.mem_sdiff.mpr ⟨hx,hn'⟩))
  have h₄ : (A \ (C ∪ D)).Nonempty :=
    ⟨root,Finset.mem_sdiff.mpr ⟨ha,fun hr => (Finset.mem_union.mp hr).elim hC hD⟩⟩
  exact connected_minimum_dual_cuts_noncrossing M hCA hDA hsize hn hconn hc hd h₁ h₂ h₃ h₄

#print axioms rooted_minimum_dual_cuts_laminar
#print axioms connected_minimum_dual_cuts_noncrossing
#print axioms minimum_dual_cuts_noncrossing
#print axioms cut_uncross
#print axioms cut_complement_card
#print axioms no_three_minimum_dual_cuts
#print axioms no_overlapping_simplex_boundaries
#print axioms simplex_split_boundary_full
#print axioms cap_pair_exact
#print axioms cut_reconstruction_glue
#print axioms cap_agreement_of_arcs
#print axioms glue_bijOn
#print axioms cap_maps_agree
#print axioms minimum_nontrivial_dual_cut_missing
#print axioms present_cap_trivial_cut
#print axioms present_cap_neighbors_cross
#print axioms present_cap_cut_incidence
#print axioms minimum_dual_cut_is_simplex
#print axioms cut_image
#print axioms model_twoRidges
#print axioms adj_of_ridges
#print axioms oddBoundary_closed
#print axioms card_middleRidges
#print axioms cyclicBoundary_simplex
#print axioms ClosedSupport.of_even
#print axioms cyclic_crossing_parity
#print axioms ClosedSupport.simplex_boundary
end CartesianDual
