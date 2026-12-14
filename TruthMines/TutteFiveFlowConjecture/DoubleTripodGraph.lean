import Mathlib.Data.Fintype.Sum
import TruthMines.TutteFiveFlowConjecture.ThreeEdgeCutReduction

/-!
# Double-Tripod `4`-Cut Cubic Completion: Cubic, Bridgeless, and Unpaired-Flow Extraction

For any `4`-edge cut `cutEdges G S = {e₀, e₁, e₂, e₃}` of a finite oriented multigraph `G`, defines
the `(|S| + 2)`-vertex **double-tripod cubic completion** `doubleTripod G S e₀ e₁` obtained by
replacing `univ \ S` with two adjacent degree-`3` vertices `Sum.inr false` (receiving `e₀, e₁`) and
`Sum.inr true` (receiving `e₂, e₃`) joined by a bridge edge `Sum.inr ()`. Proves:

1. `card_doubleTripodVerts_lt`: `|S| + 2 < |V|` whenever `3 ≤ (univ \ S).card`.
2. `isLooplessCubic_doubleTripod`: `IsLooplessCubic (doubleTripod G S e₀ e₁)` whenever `G` is
   loopless cubic and `cutEdges G S = {e₀, e₁, e₂, e₃}` consists of 4 distinct edges.
3. `isBridgeless_doubleTripod`: `IsBridgeless (doubleTripod G S e₀ e₁)` whenever `G` is bridgeless,
   loopless cubic, and quasi-`4`-edge-connected.
4. `exists_unpaired_zmod5_flow_of_doubleTripod`: any nowhere-zero `5`-flow on
   `doubleTripod G S e₀ e₁` restricts to a nowhere-zero `(ZMod 5)`-circulation `φ` on
   `contractOutside G S` satisfying
   `outFromVertex (contractOutside G S) none φ e₀' + outFromVertex (contractOutside G S) none φ e₁' ≠ 0`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Assigns `e₀, e₁` to `false` (`w_L`) and all other edges to `true` (`w_R`). -/
def dtSide {E : Type} [DecidableEq E] (e₀ e₁ d : E) : Bool :=
  !(decide (d = e₀) || decide (d = e₁))

/-- Double-tripod completion of `S` across a `4`-edge cut, attaching `e₀, e₁` to `Sum.inr false`
and the remaining cut edges to `Sum.inr true`, joined by `Sum.inr () : Sum.inr false → Sum.inr true`. -/
def doubleTripod {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (e₀ e₁ : E) :
    OrientedGraph ({u : V // u ∈ S} ⊕ Bool) (ContractOutEdges G S ⊕ Unit) where
  src
    | Sum.inl d =>
      if h : G.src d.1 ∈ S then Sum.inl ⟨G.src d.1, h⟩ else Sum.inr (dtSide e₀ e₁ d.1)
    | Sum.inr () => Sum.inr false
  dst
    | Sum.inl d =>
      if h : G.dst d.1 ∈ S then Sum.inl ⟨G.dst d.1, h⟩ else Sum.inr (dtSide e₀ e₁ d.1)
    | Sum.inr () => Sum.inr true

lemma card_doubleTripodVerts_lt {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset V} (hcompl3 : 3 ≤ (Finset.univ \ S).card) :
    Fintype.card ({u : V // u ∈ S} ⊕ Bool) < Fintype.card V := by
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool]
  have hpart : (Finset.univ \ S).card + S.card = Fintype.card V :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  omega

/-- `doubleTripod G S e₀ e₁` is loopless cubic whenever `G` is loopless cubic and
`cutEdges G S = {e₀, e₁, e₂, e₃}` consists of four distinct edges. -/
theorem isLooplessCubic_doubleTripod
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) {S : Finset V}
    {e₀ e₁ e₂ e₃ : E}
    (hne01 : e₀ ≠ e₁) (hne02 : e₀ ≠ e₂) (hne03 : e₀ ≠ e₃)
    (hne12 : e₁ ≠ e₂) (hne13 : e₁ ≠ e₃) (hne23 : e₂ ≠ e₃)
    (hcut : cutEdges G S = {e₀, e₁, e₂, e₃}) :
    IsLooplessCubic (doubleTripod G S e₀ e₁) := by
  set H := doubleTripod G S e₀ e₁
  refine ⟨fun x => ?_, fun w => ?_⟩
  · cases x with
    | inr u0 => cases u0; simp [H, doubleTripod]
    | inl d =>
      dsimp [H, doubleTripod]
      by_cases hs : G.src d.1 ∈ S <;> by_cases hd : G.dst d.1 ∈ S
      · simp only [hs, hd, ↓reduceDIte, Sum.inl.injEq, Subtype.ext_iff]
        exact hcubic.1 d.1
      · simp [hs, hd]
      · simp [hs, hd]
      · exact False.elim (d.2.elim hs hd)
  · cases w with
    | inl u =>
      rcases hcubic.2 u.1 with ⟨a, b, c, hab, hac, hbc, hinc⟩
      have hmem_S : ∀ {d : E}, d ∈ ({a, b, c} : Finset E) → G.src d ∈ S ∨ G.dst d ∈ S := by
        intro d hd
        have hf : d ∈ Finset.univ.filter (fun d => G.dst d = u.1 ∨ G.src d = u.1) := hinc ▸ hd
        rcases (Finset.mem_filter.mp hf).2 with hdst | hsrc
        · exact Or.inr (hdst.symm ▸ u.2)
        · exact Or.inl (hsrc.symm ▸ u.2)
      let a' : ContractOutEdges G S ⊕ Unit := Sum.inl ⟨a, hmem_S (by simp)⟩
      let b' : ContractOutEdges G S ⊕ Unit := Sum.inl ⟨b, hmem_S (by simp)⟩
      let c' : ContractOutEdges G S ⊕ Unit := Sum.inl ⟨c, hmem_S (by simp)⟩
      refine ⟨a', b', c',
        fun h => hab (congrArg Subtype.val (Sum.inl.inj h)),
        fun h => hac (congrArg Subtype.val (Sum.inl.inj h)),
        fun h => hbc (congrArg Subtype.val (Sum.inl.inj h)), ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      cases x with
      | inr u0 => cases u0; simp [H, doubleTripod, a', b', c']
      | inl d =>
        have hiff_ep : ∀ ep : E → V,
            (if h : ep d.1 ∈ S then (Sum.inl ⟨ep d.1, h⟩ : {u : V // u ∈ S} ⊕ Bool)
             else Sum.inr (dtSide e₀ e₁ d.1)) = Sum.inl u ↔
            ep d.1 = u.1 := by
          intro ep
          by_cases hep : ep d.1 ∈ S
          · simp [hep, Subtype.ext_iff]
          · simp only [hep, ↓reduceDIte, reduceCtorEq, false_iff]
            intro heq; exact hep (heq ▸ u.2)
        dsimp [H, doubleTripod]
        rw [hiff_ep G.dst, hiff_ep G.src]
        have hmem_orig : (G.dst d.1 = u.1 ∨ G.src d.1 = u.1) ↔ d.1 ∈ ({a, b, c} : Finset E) := by
          rw [← hinc, Finset.mem_filter]; simp
        rw [hmem_orig]
        simp [a', b', c', Subtype.ext_iff]
    | inr side =>
      have he₀ : G.src e₀ ∈ S ∨ G.dst e₀ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
      have he₁ : G.src e₁ ∈ S ∨ G.dst e₁ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
      have he₂ : G.src e₂ ∈ S ∨ G.dst e₂ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
      have he₃ : G.src e₃ ∈ S ∨ G.dst e₃ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
      have hinc_side : ∀ (d : ContractOutEdges G S) (b : Bool),
          (H.dst (Sum.inl d) = Sum.inr b ∨ H.src (Sum.inl d) = Sum.inr b) ↔
            (d.1 ∈ cutEdges G S ∧ dtSide e₀ e₁ d.1 = b) := by
        intro d b
        rw [mem_cutEdges_iff]
        dsimp [H, doubleTripod, CrossesCut]
        by_cases hs : G.src d.1 ∈ S <;> by_cases hd : G.dst d.1 ∈ S
        · simp [hs, hd]
        · simp [hs, hd]
        · simp [hs, hd]
        · exact False.elim (d.2.elim hs hd)
      cases side
      · refine ⟨Sum.inl ⟨e₀, he₀⟩, Sum.inl ⟨e₁, he₁⟩, Sum.inr (),
          fun h => hne01 (congrArg Subtype.val (Sum.inl.inj h)),
          by simp, by simp, ?_⟩
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        cases x with
        | inr u0 => cases u0; simp [H, doubleTripod]
        | inl d =>
          rw [hinc_side d false, hcut]
          simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Subtype.ext_iff,
            reduceCtorEq, or_false]
          dsimp [dtSide]
          by_cases h0 : d.1 = e₀ <;> by_cases h1 : d.1 = e₁
          · subst h0; exact False.elim (hne01 h1)
          · subst h0; simp
          · subst h1; simp
          · simp [h0, h1]
      · refine ⟨Sum.inl ⟨e₂, he₂⟩, Sum.inl ⟨e₃, he₃⟩, Sum.inr (),
          fun h => hne23 (congrArg Subtype.val (Sum.inl.inj h)),
          by simp, by simp, ?_⟩
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        cases x with
        | inr u0 => cases u0; simp [H, doubleTripod]
        | inl d =>
          rw [hinc_side d true, hcut]
          simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Subtype.ext_iff,
            reduceCtorEq, or_false]
          dsimp [dtSide]
          rcases eq_or_ne d.1 e₀ with h0 | h0
          · simp [h0, hne02, hne03]
          · rcases eq_or_ne d.1 e₁ with h1 | h1
            · simp [h1, hne12, hne13]
            · simp [h0, h1]
private lemma cutEdges_card_ne_two_of_quasiFour_cubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hquasi4 : ∀ X : Finset V, (cutEdges G X).card ≤ 3 → X.card ≤ 1 ∨ (Finset.univ \ X).card ≤ 1)
    (X : Finset V) :
    (cutEdges G X).card ≠ 2 := by
  have hle1_ne2 : ∀ Y : Finset V, Y.card ≤ 1 → (cutEdges G Y).card ≠ 2 := by
    intro Y hY
    have h01 : Y.card = 0 ∨ Y.card = 1 := by omega
    rcases h01 with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0]
      have hemp : cutEdges G ∅ = ∅ := by
        ext e; simp [mem_cutEdges_iff, CrossesCut]
      rw [hemp]; simp
    · rcases Finset.card_eq_one.mp hc1 with ⟨y, rfl⟩
      have heq : cutEdges G {y} = incidentEdges G y := by
        ext e
        simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_singleton, incidentEdges,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hs, _⟩ | ⟨_, hd⟩)
          · exact Or.inr hs
          · exact Or.inl hd
        · rintro (hd | hs)
          · exact Or.inr ⟨fun hs => hcubic.1 e (hs.trans hd.symm), hd⟩
          · exact Or.inl ⟨hs, fun hd => hcubic.1 e (hs.trans hd.symm)⟩
      rw [heq, card_incidentEdges_of_isLooplessCubic hcubic y]
      decide
  intro h2
  rcases hquasi4 X (by omega) with hX | hXc
  · exact hle1_ne2 X hX h2
  · have hsym : cutEdges G (Finset.univ \ X) = cutEdges G X := by
      ext e
      simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    exact hle1_ne2 (Finset.univ \ X) hXc (hsym.symm ▸ h2)

/-- `doubleTripod G S e₀ e₁` is bridgeless whenever `G` is bridgeless, loopless cubic, and
quasi-`4`-edge-connected, and `cutEdges G S = {e₀, e₁, e₂, e₃}` consists of 4 distinct edges. -/
theorem isBridgeless_doubleTripod
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hquasi4 : ∀ X : Finset V, (cutEdges G X).card ≤ 3 → X.card ≤ 1 ∨ (Finset.univ \ X).card ≤ 1)
    {S : Finset V} {e₀ e₁ e₂ e₃ : E}
    (_hne01 : e₀ ≠ e₁) (hne02 : e₀ ≠ e₂) (hne03 : e₀ ≠ e₃)
    (hne12 : e₁ ≠ e₂) (hne13 : e₁ ≠ e₃) (hne23 : e₂ ≠ e₃)
    (hcut : cutEdges G S = {e₀, e₁, e₂, e₃}) :
    IsBridgeless (doubleTripod G S e₀ e₁) := by
  classical
  set H := doubleTripod G S e₀ e₁
  have hno_bridge_G : ∀ X : Finset V, (cutEdges G X).card ≠ 1 := by
    intro X h1
    rcases Finset.card_eq_one.mp h1 with ⟨d₀, hd₀⟩
    have hc₀ : CrossesCut G X d₀ := (mem_cutEdges_iff G X d₀).mp (hd₀ ▸ Finset.mem_singleton_self d₀)
    rcases hbr X d₀ hc₀ with ⟨d', hne, hc'⟩
    exact hne (Finset.mem_singleton.mp (hd₀ ▸ (mem_cutEdges_iff G X d').mpr hc'))
  have hno_one_false_out :
      ∀ A' : Finset ({u : V // u ∈ S} ⊕ Bool),
        Sum.inr false ∉ A' → (cutEdges H A').card ≠ 1 := by
    intro A' hL_out hcard1
    let R' : Finset {u : V // u ∈ S} := Finset.univ.filter (fun u => Sum.inl u ∈ A')
    let A : Finset V := R'.image Subtype.val
    have hA_sub : A ⊆ S := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩; exact u.2
    have hmem_A_S : ∀ {x : V} (hx : x ∈ S), x ∈ A ↔ Sum.inl ⟨x, hx⟩ ∈ A' := by
      intro x hx
      simp only [A, R', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu, heq⟩ => (show u = ⟨x, hx⟩ from Subtype.ext heq) ▸ hu,
        fun h => ⟨⟨x, hx⟩, h, rfl⟩⟩
    have hnot_A_of_not_S : ∀ {x : V}, x ∉ S → x ∉ A :=
      fun hx hA => hx (hA_sub hA)
    by_cases hR_in : Sum.inr true ∈ A'
    · -- Case 2: `Sum.inr false ∉ A'` and `Sum.inr true ∈ A'`: `Sum.inr ()` crosses `A'`!
      have hmid_mem : (Sum.inr () : ContractOutEdges G S ⊕ Unit) ∈ cutEdges H A' := by
        rw [mem_cutEdges_iff]
        exact Or.inr ⟨hL_out, hR_in⟩
      have hH_singleton : cutEdges H A' = {Sum.inr ()} := by
        rcases Finset.card_eq_one.mp hcard1 with ⟨y, hy⟩
        have hm : Sum.inr () ∈ ({y} : Finset (ContractOutEdges G S ⊕ Unit)) := hy ▸ hmid_mem
        have hy_eq : Sum.inr () = y := by simpa using hm
        rwa [← hy_eq] at hy
      have hinl_no_cross : ∀ d : ContractOutEdges G S, ¬ CrossesCut H A' (Sum.inl d) := by
        intro d hcr
        have hm : (Sum.inl d : ContractOutEdges G S ⊕ Unit) ∈ ({Sum.inr ()} : Finset _) :=
          hH_singleton ▸ (mem_cutEdges_iff H A' _).mpr hcr
        simp at hm
      -- Show `cutEdges G A = {e₂, e₃}`!
      have hGA_eq : cutEdges G A = {e₂, e₃} := by
        ext d
        simp only [mem_cutEdges_iff, Finset.mem_insert, Finset.mem_singleton]
        by_cases hsS : G.src d ∈ S <;> by_cases hdS : G.dst d ∈ S
        · -- Internal `S`-edge
          have hnc := hinl_no_cross ⟨d, Or.inl hsS⟩
          dsimp [CrossesCut, H, doubleTripod] at hnc ⊢
          simp only [hsS, hdS, ↓reduceDIte, ← hmem_A_S hsS, ← hmem_A_S hdS] at hnc
          have hne_23 : ¬ (d = e₂ ∨ d = e₃) := by
            rintro (hd | hd) <;> subst d
            · have hc2 : e₂ ∈ cutEdges G S := hcut ▸ by simp
              rcases (mem_cutEdges_iff G S e₂).mp hc2 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h hdS
              · exact h hsS
            · have hc3 : e₃ ∈ cutEdges G S := hcut ▸ by simp
              rcases (mem_cutEdges_iff G S e₃).mp hc3 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h hdS
              · exact h hsS
          exact ⟨fun h => False.elim (hnc h), fun h => False.elim (hne_23 h)⟩
        · -- `G.src d ∈ S ∧ G.dst d ∉ S`, so `d ∈ cutEdges G S`!
          have hd_cut : d ∈ ({e₀, e₁, e₂, e₃} : Finset E) :=
            hcut ▸ (mem_cutEdges_iff G S d).mpr (Or.inl ⟨hsS, hdS⟩)
          have hnc := hinl_no_cross ⟨d, Or.inl hsS⟩
          dsimp [CrossesCut, H, doubleTripod] at hnc ⊢
          simp only [hsS, hdS, ↓reduceDIte, ← hmem_A_S hsS] at hnc
          have hdst_notA : G.dst d ∉ A := hnot_A_of_not_S hdS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd_cut
          rcases hd_cut with hd | hd | hd | hd <;> subst d
          · have hside : dtSide e₀ e₁ e₀ = false := by simp [dtSide]
            rw [hside] at hnc
            have hsrc_notA : G.src e₀ ∉ A := fun h => hnc (Or.inl ⟨h, hL_out⟩)
            simp [hsrc_notA, hdst_notA, hne02, hne03]
          · have hside : dtSide e₀ e₁ e₁ = false := by simp [dtSide]
            rw [hside] at hnc
            have hsrc_notA : G.src e₁ ∉ A := fun h => hnc (Or.inl ⟨h, hL_out⟩)
            simp [hsrc_notA, hdst_notA, hne12, hne13]
          · have hside : dtSide e₀ e₁ e₂ = true := by
              simp [dtSide]; exact ⟨hne02.symm, hne12.symm⟩
            rw [hside] at hnc
            have hsrc_A : G.src e₂ ∈ A := by
              by_contra hnot; exact hnc (Or.inr ⟨hnot, hR_in⟩)
            simp [hsrc_A, hdst_notA]
          · have hside : dtSide e₀ e₁ e₃ = true := by
              simp [dtSide]; exact ⟨hne03.symm, hne13.symm⟩
            rw [hside] at hnc
            have hsrc_A : G.src e₃ ∈ A := by
              by_contra hnot; exact hnc (Or.inr ⟨hnot, hR_in⟩)
            simp [hsrc_A, hdst_notA]
        · -- `G.src d ∉ S ∧ G.dst d ∈ S`, so `d ∈ cutEdges G S`!
          have hd_cut : d ∈ ({e₀, e₁, e₂, e₃} : Finset E) :=
            hcut ▸ (mem_cutEdges_iff G S d).mpr (Or.inr ⟨hsS, hdS⟩)
          have hnc := hinl_no_cross ⟨d, Or.inr hdS⟩
          dsimp [CrossesCut, H, doubleTripod] at hnc ⊢
          simp only [hsS, hdS, ↓reduceDIte, ← hmem_A_S hdS] at hnc
          have hsrc_notA : G.src d ∉ A := hnot_A_of_not_S hsS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd_cut
          rcases hd_cut with hd | hd | hd | hd <;> subst d
          · have hside : dtSide e₀ e₁ e₀ = false := by simp [dtSide]
            rw [hside] at hnc
            have hdst_notA : G.dst e₀ ∉ A := fun h => hnc (Or.inr ⟨hL_out, h⟩)
            simp [hsrc_notA, hdst_notA, hne02, hne03]
          · have hside : dtSide e₀ e₁ e₁ = false := by simp [dtSide]
            rw [hside] at hnc
            have hdst_notA : G.dst e₁ ∉ A := fun h => hnc (Or.inr ⟨hL_out, h⟩)
            simp [hsrc_notA, hdst_notA, hne12, hne13]
          · have hside : dtSide e₀ e₁ e₂ = true := by
              simp [dtSide]; exact ⟨hne02.symm, hne12.symm⟩
            rw [hside] at hnc
            have hdst_A : G.dst e₂ ∈ A := by
              by_contra hnot; exact hnc (Or.inl ⟨hR_in, hnot⟩)
            simp [hsrc_notA, hdst_A]
          · have hside : dtSide e₀ e₁ e₃ = true := by
              simp [dtSide]; exact ⟨hne03.symm, hne13.symm⟩
            rw [hside] at hnc
            have hdst_A : G.dst e₃ ∈ A := by
              by_contra hnot; exact hnc (Or.inl ⟨hR_in, hnot⟩)
            simp [hsrc_notA, hdst_A]
        · -- Both endpoints `∉ S`
          have hsrc_notA : G.src d ∉ A := hnot_A_of_not_S hsS
          have hdst_notA : G.dst d ∉ A := hnot_A_of_not_S hdS
          have hne_23 : ¬ (d = e₂ ∨ d = e₃) := by
            rintro (hd | hd) <;> subst d
            · have hc2 : e₂ ∈ cutEdges G S := hcut ▸ by simp
              rcases (mem_cutEdges_iff G S e₂).mp hc2 with ⟨h, _⟩ | ⟨_, h⟩
              · exact hsS h
              · exact hdS h
            · have hc3 : e₃ ∈ cutEdges G S := hcut ▸ by simp
              rcases (mem_cutEdges_iff G S e₃).mp hc3 with ⟨h, _⟩ | ⟨_, h⟩
              · exact hsS h
              · exact hdS h
          dsimp [CrossesCut]
          simp [hsrc_notA, hdst_notA, hne_23]
      have hGA_card2 : (cutEdges G A).card = 2 := by
        rw [hGA_eq, Finset.card_pair hne23]
      exact cutEdges_card_ne_two_of_quasiFour_cubic hcubic hquasi4 A hGA_card2
    · -- Case 1: Both `Sum.inr false ∉ A'` and `Sum.inr true ∉ A'`, so `(cutEdges G A).card = 1`!
      have hinr_not : ∀ b : Bool, Sum.inr b ∉ A' := by
        intro b; cases b <;> assumption
      have hbij : (cutEdges G A).card = (cutEdges H A').card := by
        refine Finset.card_bij
          (fun (d : E) (hd : d ∈ cutEdges G A) =>
            (Sum.inl ⟨d, by
              rcases (mem_cutEdges_iff G A d).mp hd with ⟨hs, _⟩ | ⟨_, hdst⟩
              · exact Or.inl (hA_sub hs)
              · exact Or.inr (hA_sub hdst)⟩ : ContractOutEdges G S ⊕ Unit))
          (fun d hd => ?_)
          (fun d₁ _ d₂ _ h => congrArg Subtype.val (Sum.inl.inj h))
          (fun x hx => ?_)
        · rw [mem_cutEdges_iff] at hd ⊢
          dsimp [CrossesCut, H, doubleTripod] at hd ⊢
          by_cases hsS : G.src d ∈ S <;> by_cases hdS : G.dst d ∈ S
          · simp only [hsS, hdS, ↓reduceDIte, ← hmem_A_S hsS, ← hmem_A_S hdS]; exact hd
          · simp only [hsS, hdS, ↓reduceDIte, ← hmem_A_S hsS, hinr_not]
            rcases hd with ⟨hsA, _⟩ | ⟨_, hdA⟩
            · exact Or.inl ⟨hsA, not_false⟩
            · exact False.elim (hnot_A_of_not_S hdS hdA)
          · simp only [hsS, hdS, ↓reduceDIte, ← hmem_A_S hdS, hinr_not]
            rcases hd with ⟨hsA, _⟩ | ⟨_, hdA⟩
            · exact False.elim (hnot_A_of_not_S hsS hsA)
            · exact Or.inr ⟨not_false, hdA⟩
          · rcases hd with ⟨hs, _⟩ | ⟨_, hdst⟩
            · exact False.elim (hsS (hA_sub hs))
            · exact False.elim (hdS (hA_sub hdst))
        · cases x with
          | inr u0 =>
            cases u0
            have hcr := (mem_cutEdges_iff H A' _).mp hx
            dsimp [CrossesCut, H, doubleTripod] at hcr
            simp [hL_out, hR_in] at hcr
          | inl d =>
            refine ⟨d.1, ?_, rfl⟩
            have hcr := (mem_cutEdges_iff H A' _).mp hx
            rw [mem_cutEdges_iff]
            dsimp [CrossesCut, H, doubleTripod] at hcr ⊢
            by_cases hsS : G.src d.1 ∈ S <;> by_cases hdS : G.dst d.1 ∈ S
            · simp only [hsS, hdS, ↓reduceDIte, ← hmem_A_S hsS, ← hmem_A_S hdS] at hcr
              exact hcr
            · simp only [hsS, hdS, ↓reduceDIte, ← hmem_A_S hsS, hinr_not] at hcr
              rcases hcr with ⟨hsA, _⟩ | ⟨_, hfalse⟩
              · exact Or.inl ⟨hsA, hnot_A_of_not_S hdS⟩
              · exact False.elim hfalse
            · simp only [hsS, hdS, ↓reduceDIte, ← hmem_A_S hdS, hinr_not] at hcr
              rcases hcr with ⟨hfalse, _⟩ | ⟨_, hdA⟩
              · exact False.elim hfalse
              · exact Or.inr ⟨hnot_A_of_not_S hsS, hdA⟩
            · exact False.elim (d.2.elim hsS hdS)
      exact hno_bridge_G A (hbij.trans hcard1)
  suffices hno_one : ∀ A' : Finset ({u : V // u ∈ S} ⊕ Bool), (cutEdges H A').card ≠ 1 by
    intro A' x₀ hc₀
    have hx₀_mem : x₀ ∈ cutEdges H A' := (mem_cutEdges_iff H A' x₀).mpr hc₀
    have hge1 : 1 ≤ (cutEdges H A').card := Finset.card_pos.mpr ⟨x₀, hx₀_mem⟩
    have hne1 := hno_one A'
    rcases Finset.exists_mem_ne (show 1 < (cutEdges H A').card by omega) x₀ with ⟨x', hx', hne'⟩
    exact ⟨x', hne', (mem_cutEdges_iff H A' x').mp hx'⟩
  intro A'
  by_cases hL : Sum.inr false ∈ A'
  · have hsym : cutEdges H (Finset.univ \ A') = cutEdges H A' := by
      ext x
      simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← hsym]
    exact hno_one_false_out (Finset.univ \ A') (by simp [hL])
  · exact hno_one_false_out A' hL
/-- Restricts any nowhere-zero `5`-flow on `doubleTripod G S e₀ e₁` to a nowhere-zero
`(ZMod 5)`-circulation `φ` on `contractOutside G S` breaking the `(e₀, e₁)` boundary pairing:
`outFromVertex (contractOutside G S) none φ e₀' + outFromVertex (contractOutside G S) none φ e₁' ≠ 0`. -/
theorem exists_unpaired_zmod5_flow_of_doubleTripod
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset V} {e₀ e₁ e₂ e₃ : E}
    (hne01 : e₀ ≠ e₁) (hne02 : e₀ ≠ e₂) (hne03 : e₀ ≠ e₃)
    (hne12 : e₁ ≠ e₂) (hne13 : e₁ ≠ e₃) (_hne23 : e₂ ≠ e₃)
    (hcut : cutEdges G S = {e₀, e₁, e₂, e₃})
    (hflow : HasNowhereZeroIntFlow (doubleTripod G S e₀ e₁) 5) :
    let he₀ : G.src e₀ ∈ S ∨ G.dst e₀ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
    let he₁ : G.src e₁ ∈ S ∨ G.dst e₁ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
    ∃ φ : ContractOutEdges G S → ZMod 5,
      IsCirculation (contractOutside G S) φ ∧
      (∀ d : ContractOutEdges G S, φ d ≠ 0) ∧
      outFromVertex (contractOutside G S) none φ ⟨e₀, he₀⟩ +
        outFromVertex (contractOutside G S) none φ ⟨e₁, he₁⟩ ≠ 0 := by
  dsimp only
  set H := doubleTripod G S e₀ e₁
  set G' := contractOutside G S
  rw [hasNowhereZeroIntFlow_iff_zmod H (by norm_num : 2 ≤ 5)] at hflow
  rcases hflow with ⟨ψ, hψ_circ, hψ_nz⟩
  let φ : ContractOutEdges G S → ZMod 5 := fun d => ψ (Sum.inl d)
  have he₀ : G.src e₀ ∈ S ∨ G.dst e₀ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
  have he₁ : G.src e₁ ∈ S ∨ G.dst e₁ ∈ S := mem_S_or_of_mem_cutEdges (hcut ▸ by simp)
  refine ⟨φ, fun w => ?_, fun d => hψ_nz (Sum.inl d), ?_⟩
  · cases w with
    | some u =>
      have hbal :
          ∑ x : ContractOutEdges G S ⊕ Unit,
            ((if H.dst x = Sum.inl u then ψ x else 0) -
             (if H.src x = Sum.inl u then ψ x else 0)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          hψ_circ (Sum.inl u), sub_self]
      rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at hbal
      have hmid0 :
          (if H.dst (Sum.inr default) = Sum.inl u then ψ (Sum.inr default) else 0) -
          (if H.src (Sum.inr default) = Sum.inl u then ψ (Sum.inr default) else 0) = 0 := by
        simp [H, doubleTripod]
      rw [hmid0, add_zero] at hbal
      have hpt : ∀ d : ContractOutEdges G S,
          (if H.dst (Sum.inl d) = Sum.inl u then ψ (Sum.inl d) else 0) -
          (if H.src (Sum.inl d) = Sum.inl u then ψ (Sum.inl d) else 0) =
          (if G'.dst d = some u then φ d else 0) -
          (if G'.src d = some u then φ d else 0) := by
        intro d
        dsimp [H, G', doubleTripod, contractOutside, φ]
        by_cases hs : G.src d.1 ∈ S <;> by_cases hd : G.dst d.1 ∈ S <;> simp [hs, hd]
      rw [Finset.sum_congr rfl (fun d _ => hpt d),
        Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hbal
      exact sub_eq_zero.mp hbal
    | none =>
      have hbalL :
          ∑ x : ContractOutEdges G S ⊕ Unit,
            ((if H.dst x = Sum.inr false then ψ x else 0) -
             (if H.src x = Sum.inr false then ψ x else 0)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          hψ_circ (Sum.inr false), sub_self]
      have hbalR :
          ∑ x : ContractOutEdges G S ⊕ Unit,
            ((if H.dst x = Sum.inr true then ψ x else 0) -
             (if H.src x = Sum.inr true then ψ x else 0)) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          hψ_circ (Sum.inr true), sub_self]
      have hsumLR :
          ∑ x : ContractOutEdges G S ⊕ Unit,
            (((if H.dst x = Sum.inr false then ψ x else 0) -
              (if H.src x = Sum.inr false then ψ x else 0)) +
             ((if H.dst x = Sum.inr true then ψ x else 0) -
              (if H.src x = Sum.inr true then ψ x else 0))) = 0 := by
        rw [Finset.sum_add_distrib, hbalL, hbalR, add_zero]
      rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at hsumLR
      have hmid_cancel :
          ((if H.dst (Sum.inr default) = Sum.inr false then ψ (Sum.inr default) else 0) -
           (if H.src (Sum.inr default) = Sum.inr false then ψ (Sum.inr default) else 0)) +
          ((if H.dst (Sum.inr default) = Sum.inr true then ψ (Sum.inr default) else 0) -
           (if H.src (Sum.inr default) = Sum.inr true then ψ (Sum.inr default) else 0)) = 0 := by
        dsimp [H, doubleTripod]; simp
      rw [hmid_cancel, add_zero] at hsumLR
      have hpt : ∀ d : ContractOutEdges G S,
          ((if H.dst (Sum.inl d) = Sum.inr false then ψ (Sum.inl d) else 0) -
           (if H.src (Sum.inl d) = Sum.inr false then ψ (Sum.inl d) else 0)) +
          ((if H.dst (Sum.inl d) = Sum.inr true then ψ (Sum.inl d) else 0) -
           (if H.src (Sum.inl d) = Sum.inr true then ψ (Sum.inl d) else 0)) =
          (if G'.dst d = none then φ d else 0) -
          (if G'.src d = none then φ d else 0) := by
        intro d
        dsimp [H, G', doubleTripod, contractOutside, φ]
        by_cases hs : G.src d.1 ∈ S <;> by_cases hd : G.dst d.1 ∈ S <;>
        · simp only [hs, hd, ↓reduceDIte]
          cases hside : dtSide e₀ e₁ d.1 <;> simp
      rw [Finset.sum_congr rfl (fun d _ => hpt d),
        Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hsumLR
      exact sub_eq_zero.mp hsumLR
  · -- Conservation at `Sum.inr false` (`w_L`) forces `out(e₀') + out(e₁') = -ψ(Sum.inr ()) ≠ 0`!
    have hincL :
        incidentEdges H (Sum.inr false) =
          {Sum.inl ⟨e₀, he₀⟩, Sum.inl ⟨e₁, he₁⟩, Sum.inr ()} := by
      ext x
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      cases x with
      | inr u0 => cases u0; simp [H, doubleTripod]
      | inl d =>
        have hiff :
            (H.dst (Sum.inl d) = Sum.inr false ∨ H.src (Sum.inl d) = Sum.inr false) ↔
              (d.1 ∈ cutEdges G S ∧ dtSide e₀ e₁ d.1 = false) := by
          rw [mem_cutEdges_iff]
          dsimp [H, doubleTripod, CrossesCut]
          by_cases hs : G.src d.1 ∈ S <;> by_cases hd : G.dst d.1 ∈ S
          · simp [hs, hd]
          · simp [hs, hd]
          · simp [hs, hd]
          · exact False.elim (d.2.elim hs hd)
        rw [hiff, hcut]
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Subtype.ext_iff,
          reduceCtorEq, or_false]
        dsimp [dtSide]
        by_cases h0 : d.1 = e₀ <;> by_cases h1 : d.1 = e₁
        · subst h0; exact False.elim (hne01 h1)
        · subst h0; simp
        · subst h1; simp
        · simp [h0, h1]
    have hnl0 : H.src (Sum.inl ⟨e₀, he₀⟩) ≠ H.dst (Sum.inl ⟨e₀, he₀⟩) := by
      have hc : e₀ ∈ cutEdges G S := hcut ▸ by simp
      dsimp [H, doubleTripod]
      rcases (mem_cutEdges_iff G S e₀).mp hc with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd]
    have hnl1 : H.src (Sum.inl ⟨e₁, he₁⟩) ≠ H.dst (Sum.inl ⟨e₁, he₁⟩) := by
      have hc : e₁ ∈ cutEdges G S := hcut ▸ by simp
      dsimp [H, doubleTripod]
      rcases (mem_cutEdges_iff G S e₁).mp hc with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> simp [hs, hd]
    have hsumL := sum_outFromVertex_degreeThree_eq_zero
      (fun h => hne01 (congrArg Subtype.val (Sum.inl.inj h)))
      (by simp) (by simp) hincL hnl0 hnl1 (by simp [H, doubleTripod]) hψ_circ
    have hout0 :
        outFromVertex H (Sum.inr false) ψ (Sum.inl ⟨e₀, he₀⟩) =
          outFromVertex G' none φ ⟨e₀, he₀⟩ := by
      dsimp [outFromVertex, H, G', doubleTripod, contractOutside, dtSide, φ]
      by_cases hs : G.src e₀ ∈ S <;> simp [hs]
    have hout1 :
        outFromVertex H (Sum.inr false) ψ (Sum.inl ⟨e₁, he₁⟩) =
          outFromVertex G' none φ ⟨e₁, he₁⟩ := by
      dsimp [outFromVertex, H, G', doubleTripod, contractOutside, dtSide, φ]
      by_cases hs : G.src e₁ ∈ S <;> simp [hs]
    have hout_mid :
        outFromVertex H (Sum.inr false) ψ (Sum.inr ()) = ψ (Sum.inr ()) := by
      simp [outFromVertex, H, doubleTripod]
    rw [hout0, hout1, hout_mid] at hsumL
    intro hzero
    rw [hzero, zero_add] at hsumL
    exact hψ_nz (Sum.inr ()) hsumL

end TruthMines.TutteFiveFlowConjecture
