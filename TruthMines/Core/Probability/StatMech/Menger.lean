module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Logic.Relation

/-!
# Menger's theorem

Let `E` be a finite set of directed edges without loops, and let `A` and `B` be finite sets of
vertices. `ReachesIn E S a b` says that a path from `a` to `b` has all its vertices in `S`.

* `menger`: there are `k` pairwise disjoint paths from `A` to `B` if and only if every set of
  vertices which meets all paths from `A` to `B` has at least `k` elements.

The proof is the one by Göring, by induction on the number of edges. Undirected graphs are the case
in which `E` contains both orientations of each edge.

References: K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927) 96–115; F. Göring,
*Short proof of Menger's theorem*, Discrete Math. 219 (2000) 295–296.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.Menger

open Relation

variable {V : Type*} {E E' : Finset (V × V)} {S T P : Set V} {a b c x y : V}

/-! ## Paths -/

/-- There is a path from `a` to `b` along the edges `E` with all vertices in `S`. -/
def ReachesIn (E : Finset (V × V)) (S : Set V) (a b : V) : Prop :=
  a ∈ S ∧ ReflTransGen (fun u v ↦ (u, v) ∈ E ∧ v ∈ S) a b

namespace ReachesIn

theorem refl (h : a ∈ S) : ReachesIn E S a a := ⟨h, .refl⟩

theorem left_mem (h : ReachesIn E S a b) : a ∈ S := h.1

theorem right_mem (h : ReachesIn E S a b) : b ∈ S := by
  rcases h.2.cases_tail with h' | ⟨_, _, h'⟩
  exacts [h' ▸ h.1, h'.2]

theorem trans (h : ReachesIn E S a b) (h' : ReachesIn E S b c) : ReachesIn E S a c :=
  ⟨h.1, h.2.trans h'.2⟩

theorem tail (h : ReachesIn E S a b) (hbc : (b, c) ∈ E) (hc : c ∈ S) : ReachesIn E S a c :=
  ⟨h.1, h.2.tail ⟨hbc, hc⟩⟩

theorem head (h : ReachesIn E S b c) (hab : (a, b) ∈ E) (ha : a ∈ S) : ReachesIn E S a c :=
  ⟨ha, h.2.head ⟨hab, h.1⟩⟩

theorem mono (h : ReachesIn E S a b) (hE : E ⊆ E') (hS : S ⊆ T) : ReachesIn E' T a b :=
  ⟨hS h.1, h.2.lift id fun _ _ h ↦ ⟨hE h.1, hS h.2⟩⟩

/-- A path from `a` which only uses edges of `E'` until it meets `P` either meets `P` for the first
time at a point `p`, or it avoids `P`. -/
theorem first_hit (hE : ∀ u v, (u, v) ∈ E → u ∉ P → (u, v) ∈ E') (h : ReachesIn E T a b) :
    (∃ p ∈ P, ReachesIn E' (T ∩ insert p {v | ReachesIn E' Pᶜ a v}) a p) ∨
      ReachesIn E' (T ∩ {v | ReachesIn E' Pᶜ a v}) a b := by
  obtain ⟨ha, h⟩ := h
  induction h with
  | refl =>
    by_cases hP : a ∈ P
    · exact .inl ⟨a, hP, .refl ⟨ha, .inl rfl⟩⟩
    · exact .inr (.refl ⟨ha, .refl hP⟩)
  | @tail u v _ huv ih =>
    rcases ih with ih | ih
    · exact .inl ih
    have hu : ReachesIn E' Pᶜ a u := ih.right_mem.2
    have huv' := hE u v huv.1 hu.right_mem
    by_cases hv : v ∈ P
    · exact .inl ⟨v, hv, (ih.mono subset_rfl (Set.inter_subset_inter_right _
        (Set.subset_insert _ _))).tail huv' ⟨huv.2, .inl rfl⟩⟩
    · exact .inr (ih.tail huv' ⟨huv.2, hu.tail huv' hv⟩)

/-- A path to `b` which only uses edges of `E'` after it leaves `P` either leaves `P` for the last
time at a point `p`, or it avoids `P`. -/
theorem last_hit (hE : ∀ u v, (u, v) ∈ E → v ∉ P → (u, v) ∈ E') (h : ReachesIn E T a b) :
    (∃ p ∈ P, ReachesIn E' (T ∩ insert p {v | ReachesIn E' Pᶜ v b}) p b) ∨
      ReachesIn E' (T ∩ {v | ReachesIn E' Pᶜ v b}) a b := by
  have hb := h.right_mem
  obtain ⟨ha, h⟩ := h
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    by_cases hP : b ∈ P
    · exact .inl ⟨b, hP, .refl ⟨hb, .inl rfl⟩⟩
    · exact .inr (.refl ⟨hb, .refl hP⟩)
  | @head u v huv _ ih =>
    rcases ih huv.2 with ih | ih
    · exact .inl ih
    have hv : ReachesIn E' Pᶜ v b := ih.left_mem.2
    have huv' := hE u v huv.1 hv.left_mem
    by_cases hu : u ∈ P
    · exact .inl ⟨u, hu, (ih.mono subset_rfl (Set.inter_subset_inter_right _
        (Set.subset_insert _ _))).head huv' ⟨ha, .inl rfl⟩⟩
    · exact .inr (ih.head huv' ⟨ha, hv.head huv' hu⟩)

end ReachesIn

/-- Every path from `A` to `B` has a vertex in `S`. -/
def Separates (E : Finset (V × V)) (A B S : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ ReachesIn E (↑S)ᶜ a b

/-! ## The theorem -/

/-- The nontrivial direction of Menger's theorem. -/
theorem exists_disjoint_of_separates {k : ℕ} (hE : ∀ v, (v, v) ∉ E) {A B : Finset V}
    (h : ∀ S, Separates E A B S → k ≤ S.card) :
    ∃ C : Fin k → Set V, Pairwise (Function.onFun Disjoint C) ∧
      ∀ i, ∃ a ∈ A, ∃ b ∈ B, ReachesIn E (C i) a b := by
  classical
  induction E using Finset.induction_on generalizing A B with
  | empty =>
    -- Without edges the paths are the points of `A ∩ B`.
    obtain ⟨T, hT, hk⟩ := Finset.exists_subset_card_eq <| h (A ∩ B) fun a ha b hb hab ↦ by
      rcases hab.2.cases_tail with rfl | ⟨_, _, h', _⟩
      · exact hab.1 (by simp [ha, hb])
      · simp at h'
    let e := T.equivFinOfCardEq hk
    refine ⟨fun i ↦ {(e.symm i).1}, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simpa [Function.onFun, Subtype.ext_iff] using hij
    · have := Finset.mem_inter.1 (hT (e.symm i).2)
      exact ⟨_, this.1, _, this.2, .refl rfl⟩
  | insert e E he ih =>
    obtain ⟨x, y⟩ := e
    have hE' (v : V) : (v, v) ∉ E := fun h ↦ hE v (Finset.mem_insert_of_mem h)
    have hxy : x ≠ y := by
      rintro rfl
      exact hE x (Finset.mem_insert_self _ _)
    by_cases hS : ∀ S, Separates E A B S → k ≤ S.card
    · obtain ⟨C, hC, h⟩ := ih hE' hS
      exact ⟨C, hC, fun i ↦ let ⟨a, ha, b, hb, h⟩ := h i
        ⟨a, ha, b, hb, h.mono (Finset.subset_insert _ _) subset_rfl⟩⟩
    push Not at hS
    obtain ⟨S, hS, hSk⟩ := hS
    -- Edges from outside `S ∪ {x}` or to outside `S ∪ {y}` belong to `E`.
    have hEx {S : Finset V} (u v : V) (huv : (u, v) ∈ insert (x, y) E)
        (hu : u ∉ (↑(insert x S) : Set V)) : (u, v) ∈ E :=
      (Finset.mem_insert.1 huv).resolve_left fun h ↦ hu (by simp [(Prod.mk.inj h).1])
    have hEy {S : Finset V} (u v : V) (huv : (u, v) ∈ insert (x, y) E)
        (hv : v ∉ (↑(insert y S) : Set V)) : (u, v) ∈ E :=
      (Finset.mem_insert.1 huv).resolve_left fun h ↦ hv (by simp [(Prod.mk.inj h).2])
    have hsub (z : V) : (↑(insert z S) : Set V)ᶜ ⊆ (↑S)ᶜ :=
      Set.compl_subset_compl.2 (by simp)
    have hPsep : Separates (insert (x, y) E) A B (insert x S) := fun a ha b hb hab ↦ by
      rcases hab.first_hit (P := ↑(insert x S)) hEx with ⟨p, hp, h⟩ | h
      · exact h.right_mem.1 hp
      · exact hS a ha b hb (h.mono subset_rfl (Set.inter_subset_left.trans (hsub x)))
    have hQsep : Separates (insert (x, y) E) A B (insert y S) := fun a ha b hb hab ↦ by
      rcases hab.last_hit (P := ↑(insert y S)) hEy with ⟨p, hp, h⟩ | h
      · exact h.left_mem.1 hp
      · exact hS a ha b hb (h.mono subset_rfl (Set.inter_subset_left.trans (hsub y)))
    have hxS : x ∉ S := fun hx ↦ by
      have := h _ hPsep
      rw [Finset.insert_eq_of_mem hx] at this
      omega
    have hyS : y ∉ S := fun hy ↦ by
      have := h _ hQsep
      rw [Finset.insert_eq_of_mem hy] at this
      omega
    have hPk : (insert x S).card = k := by
      have := h _ hPsep
      rw [Finset.card_insert_of_notMem hxS] at this ⊢
      omega
    have hQk : (insert y S).card = k := by
      rw [Finset.card_insert_of_notMem hyS, ← Finset.card_insert_of_notMem hxS, hPk]
    -- Disjoint paths from `A` to `S ∪ {x}`, and from `S ∪ {y}` to `B`.
    obtain ⟨C, hC, hC'⟩ := ih (A := A) (B := insert x S) hE' fun T hT ↦ h T fun a ha b hb hab ↦ by
      rcases hab.first_hit (P := ↑(insert x S)) hEx with ⟨p, hp, h⟩ | h
      · exact hT a ha p hp (h.mono subset_rfl Set.inter_subset_left)
      · exact hS a ha b hb ((h.right_mem.2 : ReachesIn _ _ _ _).mono subset_rfl (hsub x))
    obtain ⟨D, hD, hD'⟩ := ih (A := insert y S) (B := B) hE' fun T hT ↦ h T fun a ha b hb hab ↦ by
      rcases hab.last_hit (P := ↑(insert y S)) hEy with ⟨p, hp, h⟩ | h
      · exact hT p hp b hb (h.mono subset_rfl Set.inter_subset_left)
      · exact hS a ha b hb ((h.left_mem.2 : ReachesIn _ _ _ _).mono subset_rfl (hsub y))
    -- They can be shortened such that they meet `S ∪ {x}` and `S ∪ {y}` only at an end.
    have hC₁ (i : Fin k) : ∃ a ∈ A, ∃ p ∈ insert x S,
        ReachesIn E (C i ∩ insert p {v | ReachesIn E (↑(insert x S))ᶜ a v}) a p := by
      obtain ⟨a, ha, p, hp, h⟩ := hC' i
      rcases h.first_hit (P := ↑(insert x S)) fun _ _ h _ ↦ h with ⟨p, hp, h⟩ | h
      · exact ⟨a, ha, p, hp, h⟩
      · exact absurd hp (h.right_mem.2 : ReachesIn _ _ _ _).right_mem
    have hD₁ (i : Fin k) : ∃ b ∈ B, ∃ q ∈ insert y S,
        ReachesIn E (D i ∩ insert q {v | ReachesIn E (↑(insert y S))ᶜ v b}) q b := by
      obtain ⟨q, hq, b, hb, h⟩ := hD' i
      rcases h.last_hit (P := ↑(insert y S)) fun _ _ h _ ↦ h with ⟨q, hq, h⟩ | h
      · exact ⟨b, hb, q, hq, h⟩
      · exact absurd hq (h.left_mem.2 : ReachesIn _ _ _ _).left_mem
    choose a ha p hp hap using hC₁
    choose b hb q hq hqb using hD₁
    have hpC (i) : p i ∈ C i := (hap i).right_mem.1
    have hqD (i) : q i ∈ D i := (hqb i).left_mem.1
    have hinj {F : Fin k → Set V} (hF : Pairwise (Function.onFun Disjoint F)) {g : Fin k → V}
        (hg : ∀ i, g i ∈ F i) : Function.Injective g := fun i j hij ↦ by
      by_contra hne
      exact Set.disjoint_left.1 (hF hne) (hg i) (hij ▸ hg j)
    have hsurj {T : Finset V} (hT : T.card = k) {g : Fin k → V} (hg : Function.Injective g)
        (hgT : ∀ i, g i ∈ T) {z : V} (hz : z ∈ T) : ∃ i, g i = z := by
      have : Finset.univ.image g = T := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.2 fun i _ ↦ hgT i)
        (by simp [Finset.card_image_of_injective _ hg, hT])
      rw [← this] at hz
      simpa using hz
    have hpi := hinj hC hpC
    have hqi := hinj hD hqD
    -- No path leads from `A` around `S` to a vertex from which a path around `S` leads to `B`.
    have hno {a₀ b₀ v : V} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (h₁ : ReachesIn E (↑S)ᶜ a₀ v)
        (h₂ : ReachesIn E (↑S)ᶜ v b₀) : False := hS a₀ ha₀ b₀ hb₀ (h₁.trans h₂)
    have hpW (i j) : ¬ ReachesIn E (↑(insert y S))ᶜ (p i) (b j) := fun h ↦ by
      rcases Finset.mem_insert.1 (hp i) with hpx | hpS
      · refine hno (ha i) (hb j) ((hap i).mono subset_rfl ?_) (h.mono subset_rfl (hsub y))
        refine Set.inter_subset_right.trans (Set.insert_subset ?_ fun v hv ↦
          hsub x (hv : ReachesIn _ _ _ _).right_mem)
        simpa [hpx] using hxS
      · exact h.left_mem (by simp [hpS])
    have hqU (i j) : ¬ ReachesIn E (↑(insert x S))ᶜ (a i) (q j) := fun h ↦ by
      rcases Finset.mem_insert.1 (hq j) with hqy | hqS
      · refine hno (ha i) (hb j) (h.mono subset_rfl (hsub x)) ((hqb j).mono subset_rfl ?_)
        refine Set.inter_subset_right.trans (Set.insert_subset ?_ fun v hv ↦
          hsub y (hv : ReachesIn _ _ _ _).left_mem)
        simpa [hqy] using hyS
      · exact h.right_mem (by simp [hqS])
    let C₁ (i : Fin k) := C i ∩ insert (p i) {v | ReachesIn E (↑(insert x S))ᶜ (a i) v}
    let D₁ (i : Fin k) := D i ∩ insert (q i) {v | ReachesIn E (↑(insert y S))ᶜ v (b i)}
    have hCD {i j : Fin k} {v : V} (h₁ : v ∈ C₁ i) (h₂ : v ∈ D₁ j) : p i = q j := by
      rcases h₁.2 with rfl | h₁ <;> rcases h₂.2 with h₂ | h₂
      · exact h₂
      · exact absurd h₂ (hpW i j)
      · exact absurd (h₂ ▸ h₁) (hqU i j)
      · exact (hno (ha i) (hb j) (h₁.mono subset_rfl (hsub x))
          (h₂.mono subset_rfl (hsub y))).elim
    -- Join the paths at the points of `S`, and by the edge from `x` to `y`.
    have hσ (i : Fin k) : ∃ j, p i ∈ S ∧ q j = p i ∨ p i = x ∧ q j = y := by
      rcases Finset.mem_insert.1 (hp i) with hpx | hpS
      · obtain ⟨j, hj⟩ := hsurj hQk hqi hq (Finset.mem_insert_self y S)
        exact ⟨j, .inr ⟨hpx, hj⟩⟩
      · obtain ⟨j, hj⟩ := hsurj hQk hqi hq (Finset.mem_insert_of_mem hpS)
        exact ⟨j, .inl ⟨hpS, hj⟩⟩
    choose σ hσ using hσ
    have hσp {i j : Fin k} (h : p i = q (σ j)) : i = j := by
      rcases hσ j with ⟨-, h'⟩ | ⟨-, h'⟩
      · exact hpi (h.trans h')
      · rcases Finset.mem_insert.1 (h' ▸ h ▸ hp i) with h | h
        exacts [absurd h.symm hxy, absurd h hyS]
    have hσi : Function.Injective σ := fun i j hij ↦ by
      rcases hσ i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hσp (by rw [← hij, h₂])
      · rcases hσ j with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
        · rw [← hij, h₂] at h₄
          exact absurd (h₄ ▸ h₃) hyS
        · exact hpi (h₁.trans h₃.symm)
    refine ⟨fun i ↦ C₁ i ∪ D₁ (σ i), fun i j hij ↦ ?_, fun i ↦ ⟨a i, ha i, b (σ i), hb _, ?_⟩⟩
    · refine Set.disjoint_left.2 ?_
      rintro v (h₁ | h₁) (h₂ | h₂)
      · exact Set.disjoint_left.1 (hC hij) h₁.1 h₂.1
      · exact hij (hσp (hCD h₁ h₂))
      · exact hij (hσp (hCD h₂ h₁)).symm
      · exact Set.disjoint_left.1 (hD (hσi.ne hij)) h₁.1 h₂.1
    · have h₁ : ReachesIn (insert (x, y) E) (C₁ i ∪ D₁ (σ i)) (a i) (p i) :=
        (hap i).mono (Finset.subset_insert _ _) Set.subset_union_left
      have h₂ : ReachesIn (insert (x, y) E) (C₁ i ∪ D₁ (σ i)) (q (σ i)) (b (σ i)) :=
        (hqb (σ i)).mono (Finset.subset_insert _ _) Set.subset_union_right
      rcases hσ i with ⟨-, h⟩ | ⟨h, h'⟩
      · exact h₁.trans (h ▸ h₂)
      · refine h₁.trans (h₂.head ?_ h₁.right_mem)
        rw [h, h']
        exact Finset.mem_insert_self _ _

/-- **Menger's theorem.** There are `k` pairwise disjoint paths from `A` to `B` if and only if every
set of vertices which meets all paths from `A` to `B` has at least `k` elements. -/
theorem menger {k : ℕ} (hE : ∀ v, (v, v) ∉ E) {A B : Finset V} :
    (∃ C : Fin k → Set V, Pairwise (Function.onFun Disjoint C) ∧
      ∀ i, ∃ a ∈ A, ∃ b ∈ B, ReachesIn E (C i) a b) ↔ ∀ S, Separates E A B S → k ≤ S.card := by
  refine ⟨fun ⟨C, hC, h⟩ S hS ↦ ?_, exists_disjoint_of_separates hE⟩
  have key (i : Fin k) : ∃ v ∈ S, v ∈ C i := by
    obtain ⟨a, ha, b, hb, h⟩ := h i
    by_contra! hv
    exact hS a ha b hb (h.mono subset_rfl fun v hv' hvS ↦ hv v hvS hv')
  choose v hv hvC using key
  have hinj : Function.Injective v := fun i j hij ↦ by
    by_contra hne
    exact Set.disjoint_left.1 (hC hne) (hvC i) (hij ▸ hvC j)
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ) v (fun i _ ↦ hv i) hinj.injOn

end TruthMines.Core.Probability.StatMech.Menger
