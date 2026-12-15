import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import TruthMines.TutteFiveFlowConjecture.Defs

/-!
# Uniform `(k + 1)`-Subdivision Multigraphs and Exact Flow-Resistance Scaling Law

For any finite oriented multigraph `G : OrientedGraph V E` and `k : ℕ`, defines the uniform
`(k + 1)`-subdivision multigraph `subdivGraph G k` on vertex type `V ⊕ (E × Fin k)` and edge type
`E × Fin (k + 1)`, subdividing every edge `e : E` into a directed path of `k + 1` segments
`(e, 0) → (e, 1) → ⋯ → (e, k)` from `Sum.inl (G.src e)` to `Sum.inl (G.dst e)`. Proves:

1. `subdiv_circulation_eq_zero_seg` & `isCirculation_subdiv_proj`: every circulation `f` on
   `subdivGraph G k` is constant along each subdivided path (`f (e, i) = f (e, 0)`) and projects to
   a circulation `fun e => f (e, 0)` on `G`; conversely `subdivLift f₀ (e, _) := f₀ e` lifts any
   circulation on `G` to `subdivGraph G k`.
2. `flowResistance_subdivGraph_eq`: exact scaling law
   **`flowResistance (subdivGraph G k) = (k + 1) * flowResistance G`** for every `G` and `k : ℕ`.
3. `isLoopless_subdivGraph` & `isBridgeless_subdivGraph`: uniform subdivision preserves looplessness
   and bridgelessness.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Uniform `(k + 1)`-subdivision of `G : OrientedGraph V E`: each edge `e : E` is replaced by a
directed path of `k + 1` edges `(e, 0), ..., (e, k)` through `k` internal degree-`2` vertices
`Sum.inr (e, 0), ..., Sum.inr (e, k - 1)`. -/
def subdivGraph {V E : Type} (G : OrientedGraph V E) (k : ℕ) :
    OrientedGraph (V ⊕ (E × Fin k)) (E × Fin (k + 1)) where
  src p :=
    if h0 : p.2.1 = 0 then Sum.inl (G.src p.1)
    else Sum.inr (p.1, ⟨p.2.1 - 1, by omega⟩)
  dst p :=
    if hlt : p.2.1 < k then Sum.inr (p.1, ⟨p.2.1, hlt⟩)
    else Sum.inl (G.dst p.1)

/-- Lift an edge function `f₀ : E → A` constantly along each `(k + 1)`-subdivided path. -/
def subdivLift {E A : Type} (k : ℕ) (f₀ : E → A) (p : E × Fin (k + 1)) : A :=
  f₀ p.1

lemma isLoopless_subdivGraph {V E : Type} {G : OrientedGraph V E}
    (hloop : ∀ e : E, G.src e ≠ G.dst e) (k : ℕ) :
    ∀ p : E × Fin (k + 1), (subdivGraph G k).src p ≠ (subdivGraph G k).dst p := by
  intro ⟨e, ⟨i, hi⟩⟩
  dsimp [subdivGraph]
  by_cases h0 : i = 0
  · subst h0
    by_cases hlt : 0 < k
    · simp [hlt]
    · simp only [↓reduceDIte, hlt, Sum.inl.injEq]
      exact hloop e
  · by_cases hlt : i < k
    · simp only [h0, hlt, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      omega
    · simp [h0, hlt]

lemma filter_dst_subdiv_inr {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) (e : E) (j : Fin k) :
    Finset.univ.filter (fun p : E × Fin (k + 1) => (subdivGraph G k).dst p = Sum.inr (e, j)) =
      {(e, ⟨j.1, Nat.lt_succ_of_lt j.2⟩)} := by
  ext ⟨e', ⟨i, hi⟩⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, subdivGraph, Prod.mk.injEq, Fin.ext_iff]
  by_cases hlt : i < k
  · simp only [hlt, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
  · simp only [hlt, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨_, rfl⟩
    exact hlt j.2

lemma filter_src_subdiv_inr {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) (e : E) (j : Fin k) :
    Finset.univ.filter (fun p : E × Fin (k + 1) => (subdivGraph G k).src p = Sum.inr (e, j)) =
      {(e, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)} := by
  ext ⟨e', ⟨i, hi⟩⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, subdivGraph, Prod.mk.injEq, Fin.ext_iff]
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨_, h⟩; omega
  · simp only [h0, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
    exact and_congr_right fun _ => by omega

lemma filter_dst_subdiv_inl {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) (v : V) :
    Finset.univ.filter (fun p : E × Fin (k + 1) => (subdivGraph G k).dst p = Sum.inl v) =
      (Finset.univ.filter (fun e : E => G.dst e = v)).image
        (fun e => (e, ⟨k, Nat.lt_succ_self k⟩)) := by
  ext ⟨e', ⟨i, hi⟩⟩
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, subdivGraph, Finset.mem_filter, Prod.mk.injEq, Fin.ext_iff]
  by_cases hlt : i < k
  · simp only [hlt, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨_, _, _, hik⟩; omega
  · have hik : i = k := by omega
    subst hik
    simp only [lt_irrefl, ↓reduceDIte, Sum.inl.injEq, and_true]
    constructor
    · intro h; exact ⟨e', h, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ha

lemma filter_src_subdiv_inl {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) (v : V) :
    Finset.univ.filter (fun p : E × Fin (k + 1) => (subdivGraph G k).src p = Sum.inl v) =
      (Finset.univ.filter (fun e : E => G.src e = v)).image
        (fun e => (e, ⟨0, Nat.zero_lt_succ k⟩)) := by
  ext ⟨e', ⟨i, hi⟩⟩
  rw [Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, subdivGraph, Finset.mem_filter, Prod.mk.injEq, Fin.ext_iff]
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceDIte, Sum.inl.injEq, and_true]
    constructor
    · intro h; exact ⟨e', h, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ha
  · simp only [h0, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨_, _, _, hi0⟩; omega

/-- Every circulation on `subdivGraph G k` is constant along each subdivided edge path. -/
theorem subdiv_circulation_eq_zero_seg
    {V E A : Type} [Fintype E] [DecidableEq V] [DecidableEq E] [AddCommGroup A]
    {G : OrientedGraph V E} {k : ℕ} {f : E × Fin (k + 1) → A}
    (hf : IsCirculation (subdivGraph G k) f) (e : E) (i : Fin (k + 1)) :
    f (e, i) = f (e, ⟨0, Nat.zero_lt_succ k⟩) := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => rfl
  | succ j ih =>
    have hjk : j < k := by omega
    have hbal := hf (Sum.inr (e, ⟨j, hjk⟩))
    rw [filter_dst_subdiv_inr, filter_src_subdiv_inr,
      Finset.sum_singleton, Finset.sum_singleton] at hbal
    exact hbal.symm.trans (ih (Nat.lt_succ_of_lt hjk))

/-- Every circulation `f` on `subdivGraph G k` projects via `e ↦ f (e, 0)` to a circulation on `G`. -/
theorem isCirculation_subdiv_proj
    {V E A : Type} [Fintype E] [DecidableEq V] [DecidableEq E] [AddCommGroup A]
    {G : OrientedGraph V E} {k : ℕ} {f : E × Fin (k + 1) → A}
    (hf : IsCirculation (subdivGraph G k) f) :
    IsCirculation G (fun e => f (e, ⟨0, Nat.zero_lt_succ k⟩)) := by
  intro v
  have hbal := hf (Sum.inl v)
  rw [filter_dst_subdiv_inl, filter_src_subdiv_inl,
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1),
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)] at hbal
  have hlast : ∀ e : E, f (e, ⟨k, Nat.lt_succ_self k⟩) = f (e, ⟨0, Nat.zero_lt_succ k⟩) :=
    fun e => subdiv_circulation_eq_zero_seg hf e ⟨k, Nat.lt_succ_self k⟩
  simp_rw [hlast] at hbal
  exact hbal

/-- Conversely, `subdivLift k f₀` is a circulation on `subdivGraph G k` whenever `f₀` is a
circulation on `G`. -/
theorem isCirculation_subdivLift
    {V E A : Type} [Fintype E] [DecidableEq V] [DecidableEq E] [AddCommGroup A]
    {G : OrientedGraph V E} (k : ℕ) {f₀ : E → A} (hf₀ : IsCirculation G f₀) :
    IsCirculation (subdivGraph G k) (subdivLift k f₀) := by
  intro w
  cases w with
  | inl v =>
    rw [filter_dst_subdiv_inl, filter_src_subdiv_inl,
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1),
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    exact hf₀ v
  | inr ej =>
    rcases ej with ⟨e, j⟩
    rw [filter_dst_subdiv_inr, filter_src_subdiv_inr,
      Finset.sum_singleton, Finset.sum_singleton]
    rfl

lemma card_zeroEdges_subdivLift
    {E : Type} [Fintype E] [DecidableEq E] (k : ℕ) (f₀ : E → ℤ) :
    (zeroEdges (subdivLift k f₀)).card = (k + 1) * (zeroEdges f₀).card := by
  have heq : zeroEdges (subdivLift k f₀) = zeroEdges f₀ ×ˢ (Finset.univ : Finset (Fin (k + 1))) := by
    ext ⟨e, i⟩
    rw [Finset.mem_product, zeroEdges, zeroEdges, Finset.mem_filter, Finset.mem_filter]
    simp [subdivLift]
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- **Exact Flow-Resistance Scaling Law under Uniform `(k + 1)`-Subdivision**:
for every finite oriented multigraph `G` and every `k : ℕ`,
`flowResistance (subdivGraph G k) = (k + 1) * flowResistance G`. -/
theorem flowResistance_subdivGraph_eq
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) :
    flowResistance (subdivGraph G k) = (k + 1) * flowResistance G := by
  apply le_antisymm
  · rcases hasFlowResistanceLe_flowResistance G with ⟨f₀, hf₀, hcard₀⟩
    rw [flowResistance_le_iff]
    refine ⟨subdivLift k f₀, ⟨isCirculation_subdivLift k hf₀.1, fun p => hf₀.2 p.1⟩, ?_⟩
    rw [card_zeroEdges_subdivLift]
    exact Nat.mul_le_mul_left (k + 1) hcard₀
  · rcases hasFlowResistanceLe_flowResistance (subdivGraph G k) with ⟨f, hf, hcard⟩
    let f₀ : E → ℤ := fun e => f (e, ⟨0, Nat.zero_lt_succ k⟩)
    have hf₀ : IsIntFourFlow G f₀ :=
      ⟨isCirculation_subdiv_proj hf.1, fun e => hf.2 (e, ⟨0, Nat.zero_lt_succ k⟩)⟩
    have hf_eq : f = subdivLift k f₀ := by
      funext ⟨e, i⟩
      exact subdiv_circulation_eq_zero_seg hf.1 e i
    have hrf_le : flowResistance G ≤ (zeroEdges f₀).card :=
      (flowResistance_le_iff G _).mpr ⟨f₀, hf₀, le_rfl⟩
    rw [hf_eq, card_zeroEdges_subdivLift] at hcard
    exact (Nat.mul_le_mul_left (k + 1) hrf_le).trans hcard

/-- Uniform `(k + 1)`-subdivision preserves bridgelessness (`IsBridgeless`). -/
theorem isBridgeless_subdivGraph
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (k : ℕ) :
    IsBridgeless (subdivGraph G k) := by
  -- Use `isBridgeless_of_hasNowhereZeroGroupFlow` or direct path-crossing parity!
  -- Along any subdivided edge `e`, either an intermediate segment crosses `S` paired with another
  -- segment on `e` (if `G.src e ∈ S ↔ G.dst e ∈ S`), or `e` crosses `S₀` in `G`, so `hbr` yields
  -- a second distinct edge `e' ≠ e` of `G` whose subdivided path also crosses `S`!
  intro S p₀ hp₀
  rcases p₀ with ⟨e₀, i₀⟩
  let S₀ : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ S)
  -- Helper: if `Sum.inl (G.src e) ∈ S ↔ Sum.inl (G.dst e) ∉ S`, at least one segment `(e, j)` crosses `S`!
  have hex_cross_of_ends :
      ∀ e : E, CrossesCut G S₀ e → ∃ j : Fin (k + 1), CrossesCut (subdivGraph G k) S (e, j) := by
    intro e hcrG
    let vtx (m : ℕ) : V ⊕ (E × Fin k) :=
      if hm0 : m = 0 then Sum.inl (G.src e)
      else if hmk : m ≤ k then Sum.inr (e, ⟨m - 1, by omega⟩)
      else Sum.inl (G.dst e)
    have hv0 : vtx 0 = Sum.inl (G.src e) := by simp [vtx]
    have hvk1 : vtx (k + 1) = Sum.inl (G.dst e) := by
      have hnk : ¬ (k + 1 ≤ k) := by omega
      simp [vtx, hnk]
    have hseg : ∀ (j : ℕ) (hj : j < k + 1),
        (subdivGraph G k).src (e, ⟨j, hj⟩) = vtx j ∧
        (subdivGraph G k).dst (e, ⟨j, hj⟩) = vtx (j + 1) := by
      intro j hj
      dsimp [subdivGraph, vtx]
      constructor
      · by_cases h0 : j = 0
        · subst h0; simp
        · have hle : j ≤ k := by omega
          simp [h0, hle]
      · by_cases hlt : j < k
        · have hle : j + 1 ≤ k := by omega
          simp [hlt, hle]
        · have hnle : ¬ (j + 1 ≤ k) := by omega
          simp [hlt, hnle]
    by_contra hno
    push Not at hno
    have hsame : ∀ m ≤ k + 1, (vtx m ∈ S ↔ vtx 0 ∈ S) := by
      intro m hm
      induction m with
      | zero => exact Iff.rfl
      | succ j ih =>
        have hj : j < k + 1 := by omega
        have hnc := hno ⟨j, hj⟩
        rcases hseg j hj with ⟨hs, hd⟩
        dsimp [CrossesCut] at hnc
        rw [hs, hd] at hnc
        have hstep : vtx (j + 1) ∈ S ↔ vtx j ∈ S := by tauto
        exact hstep.trans (ih (by omega))
    have hends := hsame (k + 1) le_rfl
    rw [hv0, hvk1] at hends
    dsimp [CrossesCut, S₀] at hcrG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcrG
    tauto
  by_cases hcr₀ : CrossesCut G S₀ e₀
  · rcases hbr S₀ e₀ hcr₀ with ⟨e', hne_e, hcr'⟩
    rcases hex_cross_of_ends e' hcr' with ⟨j', hj'⟩
    exact ⟨(e', j'), fun h => hne_e (Prod.mk.inj h).1, hj'⟩
  · -- `G.src e₀` and `G.dst e₀` lie on the SAME side of `S`, so the walk `vtx 0 .. vtx (k + 1)`
    -- cannot change membership in `S` at `i₀` without changing back at some `j ≠ i₀`!
    let vtx (m : ℕ) : V ⊕ (E × Fin k) :=
      if hm0 : m = 0 then Sum.inl (G.src e₀)
      else if hmk : m ≤ k then Sum.inr (e₀, ⟨m - 1, by omega⟩)
      else Sum.inl (G.dst e₀)
    have hv0 : vtx 0 = Sum.inl (G.src e₀) := by simp [vtx]
    have hvk1 : vtx (k + 1) = Sum.inl (G.dst e₀) := by
      have hnk : ¬ (k + 1 ≤ k) := by omega
      simp [vtx, hnk]
    have hseg : ∀ (j : ℕ) (hj : j < k + 1),
        (subdivGraph G k).src (e₀, ⟨j, hj⟩) = vtx j ∧
        (subdivGraph G k).dst (e₀, ⟨j, hj⟩) = vtx (j + 1) := by
      intro j hj
      dsimp [subdivGraph, vtx]
      constructor
      · by_cases h0 : j = 0
        · subst h0; simp
        · have hle : j ≤ k := by omega
          simp [h0, hle]
      · by_cases hlt : j < k
        · have hle : j + 1 ≤ k := by omega
          simp [hlt, hle]
        · have hnle : ¬ (j + 1 ≤ k) := by omega
          simp [hlt, hnle]
    have hends_iff : vtx 0 ∈ S ↔ vtx (k + 1) ∈ S := by
      rw [hv0, hvk1]
      dsimp [CrossesCut, S₀] at hcr₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcr₀
      tauto
    by_contra hno_other
    push Not at hno_other
    have hpref : ∀ m ≤ i₀.1, (vtx m ∈ S ↔ vtx 0 ∈ S) := by
      intro m hm
      induction m with
      | zero => exact Iff.rfl
      | succ j ih =>
        have hj : j < k + 1 := by omega
        have hne : (⟨j, hj⟩ : Fin (k + 1)) ≠ i₀ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hnc := hno_other (e₀, ⟨j, hj⟩) (fun h => hne (Prod.mk.inj h).2)
        rcases hseg j hj with ⟨hs, hd⟩
        dsimp [CrossesCut] at hnc; rw [hs, hd] at hnc
        have hstep : vtx (j + 1) ∈ S ↔ vtx j ∈ S := by tauto
        exact hstep.trans (ih (by omega))
    have hsuff : ∀ d : ℕ, i₀.1 + 1 + d ≤ k + 1 → (vtx (i₀.1 + 1 + d) ∈ S ↔ vtx (i₀.1 + 1) ∈ S) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hj : i₀.1 + 1 + d < k + 1 := by omega
        have hne : (⟨i₀.1 + 1 + d, hj⟩ : Fin (k + 1)) ≠ i₀ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hnc := hno_other (e₀, ⟨i₀.1 + 1 + d, hj⟩) (fun h => hne (Prod.mk.inj h).2)
        rcases hseg (i₀.1 + 1 + d) hj with ⟨hs, hdst⟩
        dsimp [CrossesCut] at hnc
        have hplus : i₀.1 + 1 + (d + 1) = i₀.1 + 1 + d + 1 := by omega
        rw [hs, hdst] at hnc
        have hstep : vtx (i₀.1 + 1 + d + 1) ∈ S ↔ vtx (i₀.1 + 1 + d) ∈ S := by tauto
        rw [hplus]
        exact hstep.trans (ih (by omega))
    have h1 := hpref i₀.1 le_rfl
    have h2 := hsuff (k - i₀.1) (by omega)
    have hsum_idx : i₀.1 + 1 + (k - i₀.1) = k + 1 := by omega
    rw [hsum_idx] at h2
    rcases hseg i₀.1 i₀.2 with ⟨hs0, hd0⟩
    dsimp [CrossesCut] at hp₀
    have hi0_eq : (⟨i₀.1, i₀.2⟩ : Fin (k + 1)) = i₀ := Fin.ext rfl
    rw [hi0_eq] at hs0 hd0
    rw [hs0, hd0] at hp₀
    tauto

/-- If an edge `e : E` crosses the induced original-vertex cut `{v : V | Sum.inl v ∈ S}` in `G`,
then at least one of its `k + 1` segments `(e, j)` crosses `S` in `subdivGraph G k`. -/
lemma exists_subdiv_crossesCut_of_crossesCut
    {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) (S : Finset (V ⊕ (E × Fin k))) (e : E)
    (hcr : CrossesCut G (Finset.univ.filter (fun v : V => Sum.inl v ∈ S)) e) :
    ∃ j : Fin (k + 1), CrossesCut (subdivGraph G k) S (e, j) := by
  let vtx (m : ℕ) : V ⊕ (E × Fin k) :=
    if hm0 : m = 0 then Sum.inl (G.src e)
    else if hmk : m ≤ k then Sum.inr (e, ⟨m - 1, by omega⟩)
    else Sum.inl (G.dst e)
  have hv0 : vtx 0 = Sum.inl (G.src e) := by simp [vtx]
  have hvk1 : vtx (k + 1) = Sum.inl (G.dst e) := by
    have hnk : ¬ (k + 1 ≤ k) := by omega
    simp [vtx, hnk]
  have hseg : ∀ (j : ℕ) (hj : j < k + 1),
      (subdivGraph G k).src (e, ⟨j, hj⟩) = vtx j ∧
      (subdivGraph G k).dst (e, ⟨j, hj⟩) = vtx (j + 1) := by
    intro j hj
    dsimp [subdivGraph, vtx]
    constructor
    · by_cases h0 : j = 0
      · subst h0; simp
      · have hle : j ≤ k := by omega
        simp [h0, hle]
    · by_cases hlt : j < k
      · have hle : j + 1 ≤ k := by omega
        simp [hlt, hle]
      · have hnle : ¬ (j + 1 ≤ k) := by omega
        simp [hlt, hnle]
  by_contra hno
  push Not at hno
  have hsame : ∀ m ≤ k + 1, (vtx m ∈ S ↔ vtx 0 ∈ S) := by
    intro m hm
    induction m with
    | zero => exact Iff.rfl
    | succ j ih =>
      have hj : j < k + 1 := by omega
      have hnc := hno ⟨j, hj⟩
      rcases hseg j hj with ⟨hs, hd⟩
      dsimp [CrossesCut] at hnc
      rw [hs, hd] at hnc
      have hstep : vtx (j + 1) ∈ S ↔ vtx j ∈ S := by tauto
      exact hstep.trans (ih (by omega))
  have hends := hsame (k + 1) le_rfl
  rw [hv0, hvk1] at hends
  unfold CrossesCut at hcr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcr
  tauto

/-- Every internal degree-`2` subdivision vertex `Sum.inr (e₀, j)` has exact `2`-edge singleton cut
`{(e₀, j.castSucc), (e₀, j.succ)}`. -/
lemma cutEdges_subdivGraph_singleton_inr
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) (e₀ : E) (j : Fin k) :
    cutEdges (subdivGraph G k) ({Sum.inr (e₀, j)} : Finset (V ⊕ (E × Fin k))) =
      {(e₀, ⟨j.1, Nat.lt_succ_of_lt j.2⟩), (e₀, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)} := by
  ext p
  rw [mem_cutEdges_iff]
  dsimp [CrossesCut]
  simp only [Finset.mem_singleton, Finset.mem_insert]
  have hdst : (subdivGraph G k).dst p = Sum.inr (e₀, j) ↔
      p = (e₀, ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
    have h := Finset.ext_iff.mp (filter_dst_subdiv_inr G k e₀ j) p
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using h
  have hsrc : (subdivGraph G k).src p = Sum.inr (e₀, j) ↔
      p = (e₀, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
    have h := Finset.ext_iff.mp (filter_src_subdiv_inr G k e₀ j) p
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using h
  have hne : ((e₀, ⟨j.1, Nat.lt_succ_of_lt j.2⟩) : E × Fin (k + 1)) ≠
      (e₀, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
    intro heq
    have := congrArg (fun q : E × Fin (k + 1) => q.2.1) heq
    dsimp at this
    omega
  rw [hdst, hsrc]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact Or.inr ⟨hne, rfl⟩
    · exact Or.inl ⟨rfl, hne.symm⟩

end TruthMines.TutteFiveFlowConjecture
