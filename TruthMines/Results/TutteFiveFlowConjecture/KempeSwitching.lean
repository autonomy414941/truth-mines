module

public import TruthMines.Results.TutteFiveFlowConjecture.KleinCubicLocal

/-!
# Kempe Component Switching, Trail Degree Parity, and Even-Factor Cut Parity

Formalizes `(c, d)`-Kempe component colour-swapping on Klein-four circulations, open Kempe
trail degree-parity toggling, and `ZMod 2` cut-parity of even factors (`evenFactor_cut_card_zmod2_eq_zero`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-! ### Kempe Component Switching, Trail Degree Parity, and Even-Factor Cut Parity -/

/-- Apply `kleinSwap a b` on the connected component of `y` inside `kempeEdges φ a b`. -/
noncomputable def kempeSwapComponent {V E : Type} [Fintype V] [Fintype E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    (a b : ZMod 2 × ZMod 2) (y : V) : E → ZMod 2 × ZMod 2 := by
  classical
  exact fun e =>
    if e ∈ kempeEdges φ a b ∧ G.src e ∈ compOf G (kempeEdges φ a b) y then
      kleinSwap a b (φ e)
    else
      φ e

private lemma kempeSwapComponent_on_incident_mem {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    (a b : ZMod 2 × ZMod 2) (y : V)
    {v : V} (hv : v ∈ compOf G (kempeEdges φ a b) y)
    {e : E} (he : G.dst e = v ∨ G.src e = v) :
    kempeSwapComponent G φ a b y e = kleinSwap a b (φ e) := by
  classical
  dsimp [kempeSwapComponent]
  by_cases hke : e ∈ kempeEdges φ a b
  · have hsrc : G.src e ∈ compOf G (kempeEdges φ a b) y := by
      rcases he with rfl | rfl
      · rw [mem_compOf_iff] at hv ⊢
        exact hv.tail ⟨e, hke, Or.inr ⟨rfl, rfl⟩⟩
      · exact hv
    simp [hke, hsrc]
  · have hnot : ¬(φ e = a ∨ φ e = b) := by
      simpa [kempeEdges] using hke
    push Not at hnot
    simp [hke, kleinSwap_fix a b (φ e) hnot.1 hnot.2]

private lemma kempeSwapComponent_on_incident_notMem {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    (a b : ZMod 2 × ZMod 2) (y : V)
    {v : V} (hv : v ∉ compOf G (kempeEdges φ a b) y)
    {e : E} (he : G.dst e = v ∨ G.src e = v) :
    kempeSwapComponent G φ a b y e = φ e := by
  classical
  dsimp [kempeSwapComponent]
  have hnot : ¬(e ∈ kempeEdges φ a b ∧ G.src e ∈ compOf G (kempeEdges φ a b) y) := by
    rintro ⟨hke, hsrc⟩
    rcases he with rfl | rfl
    · apply hv
      rw [mem_compOf_iff] at hsrc ⊢
      exact hsrc.tail ⟨e, hke, Or.inl ⟨rfl, rfl⟩⟩
    · exact hv hsrc
  simp [hnot]

private lemma sum_kleinSwap {E : Type} [DecidableEq E]
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0)
    (S : Finset E) (f : E → ZMod 2 × ZMod 2) :
    ∑ e ∈ S, kleinSwap a b (f e) = kleinSwap a b (∑ e ∈ S, f e) := by
  induction S using Finset.induction_on with
  | empty => simp [kleinSwap_zero a b ha hb]
  | @insert e₀ S₀ hnot ih =>
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot, kleinSwap_add a b ha hb, ih]

lemma isCirculation_kempeSwapComponent {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (y : V) :
    IsCirculation G (kempeSwapComponent G φ a b y) := by
  intro v
  by_cases hv : v ∈ compOf G (kempeEdges φ a b) y
  · have hdst :
        ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), kempeSwapComponent G φ a b y e =
        ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), kleinSwap a b (φ e) := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact kempeSwapComponent_on_incident_mem G φ a b y hv (Or.inl (Finset.mem_filter.mp he).2)
    have hsrc :
        ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), kempeSwapComponent G φ a b y e =
        ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), kleinSwap a b (φ e) := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact kempeSwapComponent_on_incident_mem G φ a b y hv (Or.inr (Finset.mem_filter.mp he).2)
    rw [hdst, hsrc, sum_kleinSwap ha hb, sum_kleinSwap ha hb, hφ v]
  · have hdst :
        ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), kempeSwapComponent G φ a b y e =
        ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), φ e := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact kempeSwapComponent_on_incident_notMem G φ a b y hv (Or.inl (Finset.mem_filter.mp he).2)
    have hsrc :
        ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), kempeSwapComponent G φ a b y e =
        ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), φ e := by
      refine Finset.sum_congr rfl fun e he => ?_
      exact kempeSwapComponent_on_incident_notMem G φ a b y hv (Or.inr (Finset.mem_filter.mp he).2)
    rw [hdst, hsrc, hφ v]

lemma zeroEdges_kempeSwapComponent {V E : Type} [Fintype V] [Fintype E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (y : V) :
    zeroEdges (kempeSwapComponent G φ a b y) = zeroEdges φ := by
  ext e
  unfold zeroEdges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold kempeSwapComponent
  split_ifs
  · exact kleinSwap_eq_zero_iff a b ha hb (φ e)
  · rfl

/-- Partner-color predicate at a zero-incident vertex `v ∈ V(zeroEdges φ)`: `c ≠ 0` appears on two
edges incident to `v`. -/
def HasPartnerColor {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2) (v : V) (c : ZMod 2 × ZMod 2) : Prop :=
  c ≠ 0 ∧ (incidentEdges G v ∩ colorEdges φ c).card = 2

lemma card_colorEdges_zero_of_hasPartnerColor_ne {V E : Type}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hle2 : (zeroEdges φ).card ≤ 2)
    {v : V} (hv : v ∈ edgeEndpoints G (zeroEdges φ))
    {cv c : ZMod 2 × ZMod 2} (hcv : HasPartnerColor G φ v cv)
    (hc : c ≠ 0) (hne : c ≠ cv) :
    (incidentEdges G v ∩ colorEdges φ c).card = 0 := by
  rcases (exists_vertexColor_of_mem_zero_le_two hcubic hφ hle2 hv).2 with ⟨cv', _, h2', h0'⟩
  have heq : cv = cv' := by
    by_contra hdiff
    have hz := h0' cv hcv.1 hdiff
    rw [hcv.2] at hz
    cases hz
  subst heq
  exact h0' c hc hne

lemma hasPartnerColor_kempeSwapComponent_mem {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2}
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) {y v : V}
    (hv : v ∈ compOf G (kempeEdges φ a b) y)
    {cv : ZMod 2 × ZMod 2} (hcv : HasPartnerColor G φ v cv) :
    HasPartnerColor G (kempeSwapComponent G φ a b y) v (kleinSwap a b cv) := by
  refine ⟨fun h0 => hcv.1 ((kleinSwap_eq_zero_iff a b ha hb cv).mp h0), ?_⟩
  have hbij : ∀ a' b' x c : ZMod 2 × ZMod 2,
      a' ≠ 0 → b' ≠ 0 → (kleinSwap a' b' x = kleinSwap a' b' c ↔ x = c) := by decide
  have hset :
      incidentEdges G v ∩ colorEdges (kempeSwapComponent G φ a b y) (kleinSwap a b cv) =
      incidentEdges G v ∩ colorEdges φ cv := by
    ext e
    simp only [Finset.mem_inter, incidentEdges, colorEdges, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hinc, hcol⟩
      rw [kempeSwapComponent_on_incident_mem G φ a b y hv hinc] at hcol
      exact ⟨hinc, (hbij a b (φ e) cv ha hb).mp hcol⟩
    · rintro ⟨hinc, hcol⟩
      rw [kempeSwapComponent_on_incident_mem G φ a b y hv hinc, hcol]
      exact ⟨hinc, rfl⟩
  rw [hset]
  exact hcv.2

lemma hasPartnerColor_kempeSwapComponent_notMem {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2}
    (a b : ZMod 2 × ZMod 2) {y v : V}
    (hv : v ∉ compOf G (kempeEdges φ a b) y)
    {cv : ZMod 2 × ZMod 2} (hcv : HasPartnerColor G φ v cv) :
    HasPartnerColor G (kempeSwapComponent G φ a b y) v cv := by
  refine ⟨hcv.1, ?_⟩
  have hset :
      incidentEdges G v ∩ colorEdges (kempeSwapComponent G φ a b y) cv =
      incidentEdges G v ∩ colorEdges φ cv := by
    ext e
    simp only [Finset.mem_inter, incidentEdges, colorEdges, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hinc, hcol⟩
      rw [kempeSwapComponent_on_incident_notMem G φ a b y hv hinc] at hcol
      exact ⟨hinc, hcol⟩
    · rintro ⟨hinc, hcol⟩
      rw [kempeSwapComponent_on_incident_notMem G φ a b y hv hinc]
      exact ⟨hinc, hcol⟩
  rw [hset]
  exact hcv.2

/-- Degree parity in `ZMod 2` of an edge-simple `Trail` on a loopless edge subset `S`. -/
lemma card_incidentEdges_inter_trail_zmod2 {V E : Type}
    [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {S : Finset E} {u v : V} (T : Trail G S u v) (x : V) :
    (((incidentEdges G x ∩ T.edgeSet).card : ℕ) : ZMod 2) =
      (if u = x then 1 else 0) + (if v = x then 1 else 0) := by
  have hchar2 : ∀ a : ZMod 2, a + a = 0 := by decide
  induction T with
  | nil _ u =>
    simp only [Trail.edgeSet, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
    by_cases h : u = x
    · simp only [h, ↓reduceIte]; exact (hchar2 1).symm
    · simp [h]
  | @consFwd S₀ u w v e₀ _ hsrc hdst rest ih =>
    have hnot : e₀ ∉ rest.edgeSet :=
      fun hm => Finset.notMem_erase e₀ S₀ (rest.edgeSet_subset hm)
    have huw : u ≠ w := by rw [← hsrc, ← hdst]; exact hloop e₀
    simp only [Trail.edgeSet]
    by_cases hinc : e₀ ∈ incidentEdges G x
    · have hins :
          incidentEdges G x ∩ insert e₀ rest.edgeSet =
          insert e₀ (incidentEdges G x ∩ rest.edgeSet) := by
        ext e; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hr⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hi, hr⟩
        · rintro (rfl | ⟨hi, hr⟩)
          · exact ⟨hinc, Or.inl rfl⟩
          · exact ⟨hi, Or.inr hr⟩
      have hnot_i : e₀ ∉ incidentEdges G x ∩ rest.edgeSet :=
        fun hm => hnot (Finset.mem_inter.mp hm).2
      rw [hins, Finset.card_insert_of_notMem hnot_i, Nat.cast_add, Nat.cast_one, ih]
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, hsrc, hdst] at hinc
      rcases hinc with rfl | rfl
      · simp only [huw, ↓reduceIte, zero_add]
        have hring : ((1 : ZMod 2) + if v = w then 1 else 0) + 1 =
            ((1 : ZMod 2) + 1) + (if v = w then 1 else 0) := by ring
        rw [hring, hchar2, zero_add]
      · simp only [↓reduceIte, huw.symm, zero_add]; ring
    · have hins :
          incidentEdges G x ∩ insert e₀ rest.edgeSet =
          incidentEdges G x ∩ rest.edgeSet := by
        ext e; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hr⟩
          · exact False.elim (hinc hi)
          · exact ⟨hi, hr⟩
        · rintro ⟨hi, hr⟩; exact ⟨hi, Or.inr hr⟩
      rw [hins, ih]
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, hsrc, hdst] at hinc
      push Not at hinc
      simp [hinc.1, hinc.2]
  | @consBwd S₀ u w v e₀ _ hdst hsrc rest ih =>
    have hnot : e₀ ∉ rest.edgeSet :=
      fun hm => Finset.notMem_erase e₀ S₀ (rest.edgeSet_subset hm)
    have huw : u ≠ w := by rw [← hdst, ← hsrc]; exact (hloop e₀).symm
    simp only [Trail.edgeSet]
    by_cases hinc : e₀ ∈ incidentEdges G x
    · have hins :
          incidentEdges G x ∩ insert e₀ rest.edgeSet =
          insert e₀ (incidentEdges G x ∩ rest.edgeSet) := by
        ext e; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hr⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hi, hr⟩
        · rintro (rfl | ⟨hi, hr⟩)
          · exact ⟨hinc, Or.inl rfl⟩
          · exact ⟨hi, Or.inr hr⟩
      have hnot_i : e₀ ∉ incidentEdges G x ∩ rest.edgeSet :=
        fun hm => hnot (Finset.mem_inter.mp hm).2
      rw [hins, Finset.card_insert_of_notMem hnot_i, Nat.cast_add, Nat.cast_one, ih]
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, hsrc, hdst] at hinc
      rcases hinc with rfl | rfl
      · simp only [↓reduceIte, huw.symm, zero_add]; ring
      · simp only [huw, ↓reduceIte, zero_add]
        have hring : ((1 : ZMod 2) + if v = w then 1 else 0) + 1 =
            ((1 : ZMod 2) + 1) + (if v = w then 1 else 0) := by ring
        rw [hring, hchar2, zero_add]
    · have hins :
          incidentEdges G x ∩ insert e₀ rest.edgeSet =
          incidentEdges G x ∩ rest.edgeSet := by
        ext e; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, rfl | hr⟩
          · exact False.elim (hinc hi)
          · exact ⟨hi, hr⟩
        · rintro ⟨hi, hr⟩; exact ⟨hi, Or.inr hr⟩
      rw [hins, ih]
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and, hsrc, hdst] at hinc
      push Not at hinc
      simp [hinc.1, hinc.2]

/-- Even-factor cut parity: every nonempty edge cut of an even factor on a loopless graph has
cardinality at least `2`. -/
lemma two_le_card_cutEdges_inter_of_isEvenFactor {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {H : Finset E} (hEven : IsEvenFactor G H) {R : Finset V}
    (hne : (cutEdges G R ∩ H).Nonempty) :
    2 ≤ (cutEdges G R ∩ H).card := by
  have hsum_zero : ∑ w ∈ R, (((incidentEdges G w ∩ H).card : ℕ) : ZMod 2) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    rcases hEven w with h0 | h2
    · rw [h0]; rfl
    · rw [h2]; decide
  have hrew :
      ∀ w ∈ R,
        (((incidentEdges G w ∩ H).card : ℕ) : ZMod 2) =
        ∑ e ∈ H, (if G.dst e = w ∨ G.src e = w then (1 : ZMod 2) else 0) := by
    intro w _
    have hc :
        (incidentEdges G w ∩ H).card =
        (H.filter (fun e => G.dst e = w ∨ G.src e = w)).card := by
      congr 1; ext e; simp [incidentEdges, and_comm]
    rw [hc, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : G.dst e = w ∨ G.src e = w <;> simp [h]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm] at hsum_zero
  have hedge :
      ∀ e ∈ H,
        (∑ w ∈ R, (if G.dst e = w ∨ G.src e = w then (1 : ZMod 2) else 0)) =
        (if e ∈ cutEdges G R then (1 : ZMod 2) else 0) := by
    intro e _
    have hne_ep : G.src e ≠ G.dst e := hloop e
    rw [← Finset.sum_filter]
    by_cases hs : G.src e ∈ R <;> by_cases hd : G.dst e ∈ R
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e, G.dst e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩; exact Or.inr rfl; exact Or.inl rfl
        · rintro (rfl | rfl); exact ⟨hs, Or.inr rfl⟩; exact ⟨hd, Or.inl rfl⟩
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_pair hne_ep]
      simp only [hnc, ↓reduceIte]
      decide
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.src e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; exact False.elim (hd hw); rfl
        · rintro rfl; exact ⟨hs, Or.inr rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = {G.dst e} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hw, rfl | rfl⟩; rfl; exact False.elim (hs hw)
        · rintro rfl; exact ⟨hd, Or.inl rfl⟩
      have hc : e ∈ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_singleton]; simp [hc]
    · have hf : R.filter (fun w => G.dst e = w ∨ G.src e = w) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hw, rfl | rfl⟩; exact hd hw; exact hs hw
      have hnc : e ∉ cutEdges G R := by simp [mem_cutEdges_iff, CrossesCut, hs, hd]
      rw [hf, Finset.sum_empty]; simp [hnc]
  rw [Finset.sum_congr rfl hedge, ← Finset.sum_filter] at hsum_zero
  have hfilt_eq : H.filter (fun e => e ∈ cutEdges G R) = cutEdges G R ∩ H := by
    ext e; simp [and_comm]
  rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_zero
  have hpos : 0 < (cutEdges G R ∩ H).card := Finset.card_pos.mpr hne
  by_contra hlt2
  have h1 : (cutEdges G R ∩ H).card = 1 := by omega
  rw [h1] at hsum_zero
  exact one_ne_zero hsum_zero

end TruthMines.Results.TutteFiveFlowConjecture
