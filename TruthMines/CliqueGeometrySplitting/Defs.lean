module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Multiset.Sort

/-!
# Naive 1-Dimensional Color Refinement and Arbitrary-Rank Edge-Colored Configurations

Foundational definitions and structural lemmas for individualization and naive 1-dimensional
vertex color refinement (`1-WL`) on finite simple graphs and arbitrary-rank edge-colored
configurations:

* `Refines`, `IsVisible`, `IsSingleton`, `IsDiscrete`, and `IsGraphStable`: vertex colorings,
  visible vertex sets, and stability under 1-dimensional color refinement, together with exact
  fiber-count characterization (`isGraphStable_iff_fiber_card`) and visibility closure properties.
* `wlColor G pins`: canonical `ℕ`-valued stable 1-dimensional color refinement obtained after
  individualizing `pins : List V`, proved stable (`wlColor_stable`), pin-separating
  (`wlColor_isSingleton_of_mem`), and coarsest among all pin-separating stable colorings
  (`wlColor_minimal`).
* `EdgeConfig V C`, `ConfigAut`, and `IsConfigStable`: arbitrary-rank edge-colored configurations
  (including primitive and homogeneous coherent configurations) and transfer of stability to any
  symmetric union of non-diagonal edge colors (`isGraphStable_of_isConfigStable`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.CliqueGeometrySplitting

open scoped BigOperators

/-! ## Vertex Colorings, Visibility, and Naive Refinement Stability -/

/-- Coloring `χ'` refines coloring `χ` if every color class of `χ'` lies in a color class of `χ`. -/
def Refines {V α β : Type*} (χ' : V → α) (χ : V → β) : Prop :=
  ∀ u v : V, χ' u = χ' v → χ u = χ v

/-- A vertex subset `S` is visible in `χ` if it is a union of `χ`-color classes. -/
def IsVisible {V α : Type*} (χ : V → α) (S : Finset V) : Prop :=
  ∀ u v : V, χ u = χ v → (u ∈ S ↔ v ∈ S)

/-- Vertex `x₀` is a singleton of `χ` if no other vertex shares its color. -/
def IsSingleton {V α : Type*} (χ : V → α) (x₀ : V) : Prop :=
  ∀ v : V, χ v = χ x₀ → v = x₀

/-- A coloring `χ` is discrete if all vertices receive pairwise distinct colors. -/
def IsDiscrete {V α : Type*} (χ : V → α) : Prop :=
  Function.Injective χ

/-- A coloring `χ` is stable under 1-dimensional naive color refinement on `G` if vertices of equal
color have equally many neighbors in every `χ`-visible vertex set. -/
def IsGraphStable {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → α) : Prop :=
  ∀ u v : V, χ u = χ v → ∀ S : Finset V, IsVisible χ S →
    (G.neighborFinset u ∩ S).card = (G.neighborFinset v ∩ S).card

lemma refines_refl {V α : Type*} (χ : V → α) : Refines χ χ :=
  fun _ _ h => h

lemma refines_trans {V α β γ : Type*} {χ₁ : V → α} {χ₂ : V → β} {χ₃ : V → γ}
    (h₁₂ : Refines χ₁ χ₂) (h₂₃ : Refines χ₂ χ₃) : Refines χ₁ χ₃ :=
  fun u v h => h₂₃ u v (h₁₂ u v h)

lemma isSingleton_of_refines {V α β : Type*} {χ' : V → α} {χ : V → β} {x₀ : V}
    (href : Refines χ' χ) (hs : IsSingleton χ x₀) : IsSingleton χ' x₀ :=
  fun v hv => hs v (href v x₀ hv)

lemma isVisible_of_refines {V α β : Type*} {χ' : V → α} {χ : V → β} {S : Finset V}
    (href : Refines χ' χ) (hS : IsVisible χ S) : IsVisible χ' S :=
  fun u v huv => hS u v (href u v huv)

lemma isVisible_union {V α : Type*} [DecidableEq V] {χ : V → α} {S T : Finset V}
    (hS : IsVisible χ S) (hT : IsVisible χ T) : IsVisible χ (S ∪ T) := by
  intro u v huv
  simp only [Finset.mem_union, hS u v huv, hT u v huv]

lemma isVisible_inter {V α : Type*} [DecidableEq V] {χ : V → α} {S T : Finset V}
    (hS : IsVisible χ S) (hT : IsVisible χ T) : IsVisible χ (S ∩ T) := by
  intro u v huv
  simp only [Finset.mem_inter, hS u v huv, hT u v huv]

lemma isVisible_fiber {V α : Type*} [Fintype V] [DecidableEq α] (χ : V → α) (c : α) :
    IsVisible χ (Finset.univ.filter (fun w => χ w = c)) := by
  intro u v huv
  simp [huv]

lemma isVisible_singleton_of_isSingleton {V α : Type*} [DecidableEq V] {χ : V → α} {x₀ : V}
    (hx₀ : IsSingleton χ x₀) : IsVisible χ ({x₀} : Finset V) := by
  intro u v huv
  simp only [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact hx₀ v huv.symm
  · rintro rfl
    exact hx₀ u huv

/-- Equivalence between visible-set stability and color-fiber neighbor-count stability. -/
theorem isGraphStable_iff_fiber_card {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → α) :
    IsGraphStable G χ ↔
      ∀ u v : V, χ u = χ v → ∀ c : α,
        (G.neighborFinset u ∩ Finset.univ.filter (fun w => χ w = c)).card =
        (G.neighborFinset v ∩ Finset.univ.filter (fun w => χ w = c)).card := by
  constructor
  · intro hSt u v huv c
    exact hSt u v huv _ (isVisible_fiber χ c)
  · intro hFib u v huv S hS
    have hdecomp : ∀ x : V,
        (G.neighborFinset x ∩ S).card =
          ∑ c ∈ S.image χ,
            (G.neighborFinset x ∩ Finset.univ.filter (fun w => χ w = c)).card := by
      intro x
      rw [← Finset.card_biUnion]
      · congr 1
        ext w
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hwx, hwS⟩
          exact ⟨χ w, ⟨w, hwS, rfl⟩, hwx, rfl⟩
        · rintro ⟨c, ⟨z, hzS, rfl⟩, hwx, hwz⟩
          exact ⟨hwx, (hS w z hwz).2 hzS⟩
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        exact hne (hw₁.2.symm.trans hw₂.2)
    rw [hdecomp u, hdecomp v]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact hFib u v huv c

/-- Union of open neighborhoods of all vertices in `F`. -/
def neighborUnion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) : Finset V :=
  F.biUnion (fun u => G.neighborFinset u)

lemma mem_neighborUnion_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (v : V) :
    v ∈ neighborUnion G F ↔ 1 ≤ (G.neighborFinset v ∩ F).card := by
  rw [neighborUnion, Finset.mem_biUnion, Finset.one_le_card]
  constructor
  · rintro ⟨u, huF, huv⟩
    exact ⟨u, Finset.mem_inter.2 ⟨(G.mem_neighborFinset v u).2 (((G.mem_neighborFinset u v).1 huv).symm), huF⟩⟩
  · rintro ⟨u, hu⟩
    rcases Finset.mem_inter.1 hu with ⟨hvu, huF⟩
    exact ⟨u, huF, (G.mem_neighborFinset u v).2 (((G.mem_neighborFinset v u).1 hvu).symm)⟩

lemma isVisible_neighbor_card_ge {V α : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : V → α}
    (hSt : IsGraphStable G χ) {S : Finset V} (hS : IsVisible χ S) (k : ℕ) :
    IsVisible χ (Finset.univ.filter (fun v => k ≤ (G.neighborFinset v ∩ S).card)) := by
  intro u v huv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSt u v huv S hS]

lemma isVisible_neighborUnion {V α : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : V → α}
    (hSt : IsGraphStable G χ) {F : Finset V} (hF : IsVisible χ F) :
    IsVisible χ (neighborUnion G F) := by
  intro u v huv
  simp only [mem_neighborUnion_iff, hSt u v huv F hF]

lemma isVisible_neighborFinset_of_isSingleton {V α : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : V → α} {x₀ : V}
    (hSt : IsGraphStable G χ) (hx₀ : IsSingleton χ x₀) :
    IsVisible χ (G.neighborFinset x₀) := by
  have hEq : G.neighborFinset x₀ = neighborUnion G ({x₀} : Finset V) := by
    ext v
    simp [neighborUnion]
  rw [hEq]
  exact isVisible_neighborUnion hSt (isVisible_singleton_of_isSingleton hx₀)

/-! ## Canonical Iterated 1-Dimensional Color Refinement (`wlColor`) -/

/-- Initial coloring after individualizing `pins : List V`: each vertex in `pins` receives `1 + i`
where `i` is its first occurrence index in `pins`, and all unpinned vertices receive `0`. -/
def initColor {V : Type*} [DecidableEq V] (pins : List V) (u : V) : ℕ :=
  match pins.idxOf? u with
  | some i => i + 1
  | none => 0

lemma initColor_eq_zero_iff {V : Type*} [DecidableEq V] (pins : List V) (u : V) :
    initColor pins u = 0 ↔ u ∉ pins := by
  unfold initColor
  cases h : pins.idxOf? u with
  | none =>
    simp only [true_iff]
    exact List.idxOf?_eq_none_iff.1 h
  | some i =>
    simp only [Nat.add_one_ne_zero, false_iff]
    intro hnot
    have hnone := List.idxOf?_eq_none_iff.2 hnot
    rw [h] at hnone
    cases hnone

lemma initColor_isSingleton_of_mem {V : Type*} [DecidableEq V] {pins : List V} {p : V}
    (hp : p ∈ pins) : IsSingleton (initColor pins) p := by
  intro v hvp
  unfold initColor at hvp
  cases h1 : pins.idxOf? p with
  | none =>
    exact False.elim ((List.idxOf?_eq_none_iff.1 h1) hp)
  | some ip =>
    rw [h1] at hvp
    cases h2 : pins.idxOf? v with
    | none =>
      rw [h2] at hvp
      cases hvp
    | some iv =>
      rw [h2] at hvp
      have hipv : iv = ip := Nat.succ.inj hvp
      subst hipv
      rcases List.idxOf?_eq_some_iff.1 h1 with ⟨_, hp_eq, _⟩
      rcases List.idxOf?_eq_some_iff.1 h2 with ⟨_, hv_eq, _⟩
      exact hv_eq.symm.trans hp_eq

/-- 1-WL step signature of vertex `u` under coloring `c : V → ℕ`: current color followed by the
sorted multiset of neighbor colors. -/
def wlSig {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (u : V) : List ℕ :=
  c u :: ((G.neighborFinset u).val.map c).sort (· ≤ ·)

/-- Lexicographically sorted palette of all 1-WL signatures occurring in `G` under `c`. -/
def wlPalette {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) : List (List ℕ) :=
  ((Finset.univ : Finset V).image (wlSig G c)).sort (· ≤ ·)

/-- One round of canonical 1-dimensional naive color refinement. -/
def wlStepColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (u : V) : ℕ :=
  (wlPalette G c).idxOf (wlSig G c u)

/-- `k`-round canonical 1-dimensional naive color refinement after individualizing `pins`. -/
def wlIterColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pins : List V) (k : ℕ) : V → ℕ :=
  (wlStepColor G)^[k] (initColor pins)

/-- Stable canonical 1-dimensional naive color refinement after individualizing `pins`. -/
def wlColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pins : List V) : V → ℕ :=
  wlIterColor G pins (Fintype.card V)

lemma wlSig_mem_wlPalette {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (u : V) :
    wlSig G c u ∈ wlPalette G c := by
  rw [wlPalette, Finset.mem_sort]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ u)

lemma idxOf_eq_idxOf_of_mem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) :
    l.idxOf a = l.idxOf b ↔ a = b := by
  constructor
  · intro h
    have h1 : l[l.idxOf a]'(List.idxOf_lt_length_of_mem ha) = a :=
      List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
    have h2 : l[l.idxOf b]'(List.idxOf_lt_length_of_mem hb) = b :=
      List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
    rw [← h1, ← h2]
    simp [h]
  · rintro rfl
    rfl

lemma multiset_map_neighbor_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (u v : V) :
    (G.neighborFinset u).val.map c = (G.neighborFinset v).val.map c ↔
      ∀ col : ℕ,
        (G.neighborFinset u ∩ Finset.univ.filter (fun w => c w = col)).card =
        (G.neighborFinset v ∩ Finset.univ.filter (fun w => c w = col)).card := by
  rw [Multiset.ext]
  have hcount : ∀ (x : V) (col : ℕ),
      Multiset.count col ((G.neighborFinset x).val.map c) =
        (G.neighborFinset x ∩ Finset.univ.filter (fun w => c w = col)).card := by
    intro x col
    rw [Multiset.count_map]
    have hfs : (G.neighborFinset x).filter (fun w => col = c w) =
        G.neighborFinset x ∩ Finset.univ.filter (fun w => c w = col) := by
      ext w
      simp [eq_comm]
    rw [← congrArg Finset.card hfs]
    rfl
  simp [hcount]

lemma wlStepColor_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) (u v : V) :
    wlStepColor G c u = wlStepColor G c v ↔
      c u = c v ∧
        ∀ col : ℕ,
          (G.neighborFinset u ∩ Finset.univ.filter (fun w => c w = col)).card =
          (G.neighborFinset v ∩ Finset.univ.filter (fun w => c w = col)).card := by
  unfold wlStepColor
  rw [idxOf_eq_idxOf_of_mem (wlSig_mem_wlPalette G c u) (wlSig_mem_wlPalette G c v)]
  unfold wlSig
  rw [List.cons.injEq, ← multiset_map_neighbor_eq_iff]
  constructor
  · rintro ⟨hc, hsort⟩
    refine ⟨hc, ?_⟩
    have hcoe := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hsort
    simpa [Multiset.coe_sort] using hcoe
  · rintro ⟨hc, hm⟩
    exact ⟨hc, by rw [hm]⟩

lemma refines_wlStepColor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℕ) :
    Refines (wlStepColor G c) c :=
  fun u v h => ((wlStepColor_eq_iff G c u v).1 h).1

lemma refines_wlIterColor_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pins : List V) (k : ℕ) :
    Refines (wlIterColor G pins (k + 1)) (wlIterColor G pins k) := by
  simpa [wlIterColor, Function.iterate_succ_apply'] using
    refines_wlStepColor G (wlIterColor G pins k)

lemma refines_wlIterColor_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pins : List V) {j k : ℕ} (hjk : j ≤ k) :
    Refines (wlIterColor G pins k) (wlIterColor G pins j) := by
  induction k, hjk using Nat.le_induction with
  | base => exact refines_refl _
  | succ m _ ih => exact refines_trans (refines_wlIterColor_succ G pins m) ih

private def numClasses {V : Type*} [Fintype V] (c : V → ℕ) : ℕ :=
  ((Finset.univ : Finset V).image c).card

private lemma numClasses_le_card {V : Type*} [Fintype V] (c : V → ℕ) :
    numClasses c ≤ Fintype.card V :=
  Finset.card_image_le

private lemma numClasses_le_of_refines {V : Type*} [Fintype V] {c' c : V → ℕ}
    (href : Refines c' c) : numClasses c ≤ numClasses c' := by
  unfold numClasses
  have hsub : (Finset.univ : Finset V).image c ⊆
      ((Finset.univ : Finset V).image c').image
        (fun y => if h : ∃ u : V, c' u = y then c (Classical.choose h) else 0) := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨u, _, rfl⟩
    refine Finset.mem_image.2 ⟨c' u, Finset.mem_image_of_mem _ (Finset.mem_univ u), ?_⟩
    have hex : ∃ w : V, c' w = c' u := ⟨u, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact href _ u (Classical.choose_spec hex)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma refines_symm_of_numClasses_eq {V : Type*} [Fintype V] {c' c : V → ℕ}
    (href : Refines c' c) (heq : numClasses c = numClasses c') :
    Refines c c' := by
  classical
  intro u v hcuv
  by_contra hne
  let f : ℕ → ℕ := fun y => if h : ∃ w : V, c' w = y then c (Classical.choose h) else 0
  let S' : Finset ℕ := (Finset.univ : Finset V).image c'
  let S : Finset ℕ := (Finset.univ : Finset V).image c
  have hf_on : ∀ w : V, f (c' w) = c w := by
    intro w
    have hex : ∃ z : V, c' z = c' w := ⟨w, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    exact href _ w (Classical.choose_spec hex)
  have hsub : S ⊆ (S'.erase (c' v)).image f := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨w, _, rfl⟩
    by_cases hwv : c' w = c' v
    · refine Finset.mem_image.2 ⟨c' u, ?_, ?_⟩
      · exact Finset.mem_erase.2 ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
      · rw [hf_on u, hcuv, ← href w v hwv]
    · refine Finset.mem_image.2 ⟨c' w, ?_, hf_on w⟩
      exact Finset.mem_erase.2 ⟨hwv, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩
  have hv_mem : c' v ∈ S' := Finset.mem_image_of_mem _ (Finset.mem_univ v)
  have hcard_lt : S.card < S'.card := by
    calc
      S.card ≤ ((S'.erase (c' v)).image f).card := Finset.card_le_card hsub
      _ ≤ (S'.erase (c' v)).card := Finset.card_image_le
      _ < S'.card := Finset.card_erase_lt_of_mem hv_mem
  exact (ne_of_lt hcard_lt) heq

private lemma isGraphStable_of_refines_wlStepColor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → ℕ}
    (hrev : Refines c (wlStepColor G c)) : IsGraphStable G c := by
  rw [isGraphStable_iff_fiber_card]
  intro u v huv col
  exact ((wlStepColor_eq_iff G c u v).1 (hrev u v huv)).2 col

private lemma isGraphStable_of_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c c' : V → ℕ}
    (h1 : Refines c c') (h2 : Refines c' c) (hSt : IsGraphStable G c) :
    IsGraphStable G c' := by
  intro u v huv S hS
  exact hSt u v (h2 u v huv) S (isVisible_of_refines h1 hS)

private lemma wlStepColor_equiv_of_isGraphStable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → ℕ}
    (hSt : IsGraphStable G c) : Refines c (wlStepColor G c) := by
  intro u v huv
  rw [wlStepColor_eq_iff]
  refine ⟨huv, fun col => ?_⟩
  exact ((isGraphStable_iff_fiber_card G c).1 hSt) u v huv col

/-- `wlColor G pins` is always stable under 1-dimensional naive color refinement. -/
theorem wlColor_stable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pins : List V) :
    IsGraphStable G (wlColor G pins) := by
  by_cases hempty : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hempty
    intro u
    exact IsEmpty.elim this u
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hempty
    have hex : ∃ k < Fintype.card V,
        numClasses (wlIterColor G pins k) = numClasses (wlIterColor G pins (k + 1)) := by
      by_contra hno
      have hno' : ∀ k < Fintype.card V,
          numClasses (wlIterColor G pins k) ≠ numClasses (wlIterColor G pins (k + 1)) := by
        intro k hk hEq
        exact hno ⟨k, hk, hEq⟩
      have hgrow : ∀ k ≤ Fintype.card V, k + 1 ≤ numClasses (wlIterColor G pins k) := by
        intro k hk
        induction k with
        | zero =>
          rcases Fintype.card_pos_iff.1 hpos with ⟨u₀⟩
          exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ u₀)⟩
        | succ m ih =>
          have hm_lt : m < Fintype.card V := Nat.lt_of_succ_le hk
          have hm_le : numClasses (wlIterColor G pins m) ≤
              numClasses (wlIterColor G pins (m + 1)) :=
            numClasses_le_of_refines (refines_wlIterColor_succ G pins m)
          have hm_ne := hno' m hm_lt
          have hm_strict : numClasses (wlIterColor G pins m) <
              numClasses (wlIterColor G pins (m + 1)) :=
             lt_of_le_of_ne hm_le hm_ne
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (le_of_lt hm_lt)) hm_strict)
      have h1 := hgrow (Fintype.card V) le_rfl
      have h2 := numClasses_le_card (wlIterColor G pins (Fintype.card V))
      omega
    rcases hex with ⟨k, hk, heq⟩
    have hrev : Refines (wlIterColor G pins k) (wlIterColor G pins (k + 1)) :=
      refines_symm_of_numClasses_eq (refines_wlIterColor_succ G pins k) heq
    have hSt_k : IsGraphStable G (wlIterColor G pins k) :=
      isGraphStable_of_refines_wlStepColor (by simpa [wlIterColor, Function.iterate_succ_apply'] using hrev)
    have hSt_all : ∀ m : ℕ, IsGraphStable G (wlIterColor G pins (k + m)) := by
      intro m
      induction m with
      | zero => simpa using hSt_k
      | succ m ih =>
        have hstep : wlIterColor G pins (k + (m + 1)) =
            wlStepColor G (wlIterColor G pins (k + m)) := by
          simp [wlIterColor, ← Nat.add_assoc, Function.iterate_succ_apply']
        rw [hstep]
        exact isGraphStable_of_equiv
          (wlStepColor_equiv_of_isGraphStable ih)
          (refines_wlStepColor G _) ih
    have hk_eq : k + (Fintype.card V - k) = Fintype.card V := Nat.add_sub_of_le (le_of_lt hk)
    simpa [wlColor, hk_eq] using hSt_all (Fintype.card V - k)

/-- Every individualized vertex in `pins` is a singleton in `wlColor G pins`. -/
theorem wlColor_isSingleton_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {pins : List V} {p : V} (hp : p ∈ pins) :
    IsSingleton (wlColor G pins) p :=
  isSingleton_of_refines
    (refines_wlIterColor_le G pins (Nat.zero_le (Fintype.card V)))
    (initColor_isSingleton_of_mem hp)

/-- `wlColor G pins` is the coarsest stable coloring in which all vertices of `pins` are singletons. -/
theorem wlColor_minimal {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pins : List V) (χ' : V → α)
    (hSt : IsGraphStable G χ') (hPins : ∀ p ∈ pins, IsSingleton χ' p) :
    Refines χ' (wlColor G pins) := by
  suffices h : ∀ k : ℕ, Refines χ' (wlIterColor G pins k) from h (Fintype.card V)
  intro k
  induction k with
  | zero =>
    intro u v huv
    change initColor pins u = initColor pins v
    by_cases hu : u ∈ pins
    · have hvu : v = u := hPins u hu v huv.symm
      rw [hvu]
    · have hv : v ∉ pins := by
        intro hv_mem
        have huv_eq : u = v := hPins v hv_mem u huv
        exact hu (huv_eq ▸ hv_mem)
      rw [(initColor_eq_zero_iff pins u).2 hu, (initColor_eq_zero_iff pins v).2 hv]
  | succ m ih =>
    intro u v huv
    simp only [wlIterColor, Function.iterate_succ_apply'] at *
    rw [wlStepColor_eq_iff]
    refine ⟨ih u v huv, fun col => ?_⟩
    exact hSt u v huv _ (isVisible_of_refines ih (isVisible_fiber _ col))

/-- Appending additional individualized vertices refines `wlColor`. -/
theorem wlColor_append_refines {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (pins more : List V) :
    Refines (wlColor G (pins ++ more)) (wlColor G pins) :=
  wlColor_minimal G pins (wlColor G (pins ++ more))
    (wlColor_stable G (pins ++ more))
    (fun _ hp => wlColor_isSingleton_of_mem G (List.mem_append_left more hp))

/-! ## Isomorphism Equivariance, Automorphism Bases, and Combinatorial Canonical Forms -/

lemma initColor_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (pins : List V) (u : V) :
    initColor (pins.map e) (e u) = initColor pins u := by
  have hidx : (pins.map e).idxOf? (e u) = pins.idxOf? u := by
    induction pins with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.idxOf?_cons]
      have hbeq : (e a == e u) = (a == u) := by
        by_cases h : a = u
        · subst h; simp
        · have he : e a ≠ e u := fun h' => h (e.injective h')
          simp [h, he]
      rw [hbeq]
      cases a == u
      · exact congrArg (Option.map (· + 1)) ih
      · rfl
  simp [initColor, hidx]


/-! ## Edge-Colored Configurations and Naive Vertex Refinement -/

/-- An edge-colored configuration of arbitrary rank on vertex set `V` with color alphabet `C`,
satisfying the diagonal distinction axiom `c(v, v) ≠ c(u, w)` for `u ≠ w` and transpose closure. -/
structure EdgeConfig (V C : Type*) where
  color : V → V → C
  diagColor : C
  color_diag_iff : ∀ u v : V, color u v = diagColor ↔ u = v
  transpose : C → C
  color_symm : ∀ u v : V, color v u = transpose (color u v)

/-- Automorphism of an edge-colored configuration `cfg`: a bijection preserving all pair colors. -/
structure ConfigAut {V C : Type*} (cfg : EdgeConfig V C) extends V ≃ V where
  map_color' : ∀ u v : V, cfg.color (toFun u) (toFun v) = cfg.color u v

/-- Stability of a vertex coloring `χ : V → α` under naive vertex refinement on an edge-colored
configuration `cfg` (Sun–Wilmes, STOC 2015, §1.3). -/
def IsConfigStable {V C α : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (cfg : EdgeConfig V C) (χ : V → α) : Prop :=
  ∀ u v : V, χ u = χ v → ∀ (e : C) (S : Finset V), IsVisible χ S →
    (S.filter (fun w => cfg.color u w = e)).card =
    (S.filter (fun w => cfg.color v w = e)).card

/-- Simple graph formed by any transpose-symmetric set `J` of non-diagonal edge colors of `cfg`
(for example, the nondominant graph `G(𝔛)` of a primitive coherent configuration `𝔛`). -/
def EdgeConfig.colorUnionGraph {V C : Type*} [DecidableEq C]
    (cfg : EdgeConfig V C) (J : Finset C)
    (hNoDiag : cfg.diagColor ∉ J)
    (hSymm : ∀ e ∈ J, cfg.transpose e ∈ J) : SimpleGraph V where
  Adj u v := cfg.color u v ∈ J
  symm := ⟨fun u v h => by
    rw [cfg.color_symm u v]
    exact hSymm _ h⟩
  loopless := ⟨fun u h => by
    rw [(cfg.color_diag_iff u u).2 rfl] at h
    exact hNoDiag h⟩

/-- Every coloring stable under naive vertex refinement on `cfg` is automatically stable under
1-dimensional graph color refinement on `cfg.colorUnionGraph J`. -/
theorem isGraphStable_of_isConfigStable {V C α : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
    (cfg : EdgeConfig V C) (J : Finset C)
    (hNoDiag : cfg.diagColor ∉ J) (hSymm : ∀ e ∈ J, cfg.transpose e ∈ J)
    [DecidableRel (cfg.colorUnionGraph J hNoDiag hSymm).Adj]
    {χ : V → α} (hSt : IsConfigStable cfg χ) :
    IsGraphStable (cfg.colorUnionGraph J hNoDiag hSymm) χ := by
  let G := cfg.colorUnionGraph J hNoDiag hSymm
  intro u v huv S hS
  have hsum : ∀ x : V,
      (G.neighborFinset x ∩ S).card =
        ∑ e ∈ J, (S.filter (fun w => cfg.color x w = e)).card := by
    intro x
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, G.mem_neighborFinset]
      change (cfg.color x w ∈ J ∧ w ∈ S) ↔ ∃ a ∈ J, w ∈ S ∧ cfg.color x w = a
      aesop
    · intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter] at hw₁ hw₂
      exact hne (hw₁.2.symm.trans hw₂.2)
  rw [hsum u, hsum v]
  exact Finset.sum_congr rfl (fun e _ => hSt u v huv e S hS)

end TruthMines.CliqueGeometrySplitting
