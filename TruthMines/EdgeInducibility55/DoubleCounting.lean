module

public import TruthMines.EdgeInducibility55.Defs
public import TruthMines.EdgeInducibility55.Canon8Soundness
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Sym.Sym2

/-!
# Double-Counting `5`-Edge Subsets Inside `8`-Vertex Subgraphs

Establishes the exact finite-`n` (`n ≥ 8`) double-counting bridge between
`edgeInducibilityCount 5 5 G` on `G : SimpleGraph (Fin n)` and the `5`-edge induced-subgraph
counts `maskCount55` on the `6,178` canonical `8`-vertex complement-orbits certified by
`Canon8Cert`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.EdgeInducibility55

/-! ## 1. Isomorphism and Complement Invariance of `(5, 5)`-Edge Counts -/

/-- Graph isomorphisms preserve `edgeFinset.card` regardless of `Fintype` instances. -/
theorem card_edgeFinset_of_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    {fG : Fintype G.edgeSet} {fH : Fintype H.edgeSet} (e : G ≃g H) :
    (@SimpleGraph.edgeFinset V G fG).card = (@SimpleGraph.edgeFinset W H fH).card := by
  rw [← @SimpleGraph.card_edgeSet V G fG, ← @SimpleGraph.card_edgeSet W H fH]
  exact @Fintype.card_congr _ _ fG fH e.mapEdgeSet

/-- Embedding `S : Finset V` along `f : V ↪ W` induces an isomorphic subgraph on `(G.comap f)`. -/
noncomputable def induceComapIso {V W : Type*} {f : V ↪ W} {G : SimpleGraph W} (S : Finset V) :
    (G.comap f).induce (S : Set V) ≃g G.induce ((S.map f) : Set W) where
  toEquiv :=
    { toFun := fun x => ⟨f x.1, Finset.mem_coe.mpr (Finset.mem_map_of_mem f x.2)⟩
      invFun := fun y =>
        ⟨(Finset.mem_map.mp (Finset.mem_coe.mp y.2)).choose,
         (Finset.mem_map.mp (Finset.mem_coe.mp y.2)).choose_spec.1⟩
      left_inv := fun x => by
        ext1
        exact f.injective (Finset.mem_map.mp (Finset.mem_coe.mp
          (Finset.mem_coe.mpr (Finset.mem_map_of_mem f x.2)))).choose_spec.2
      right_inv := fun y => by
        ext1
        exact (Finset.mem_map.mp (Finset.mem_coe.mp y.2)).choose_spec.2 }
  map_rel_iff' := by
    intro a b
    rfl

/-- Graph isomorphisms on `Fin r` preserve `edgeInducibilityCount κ ℓ`. -/
theorem edgeInducibilityCount_of_iso (κ ℓ : ℕ) {r : ℕ}
    {G H : SimpleGraph (Fin r)} (e : G ≃g H) :
    edgeInducibilityCount κ ℓ G = edgeInducibilityCount κ ℓ H := by
  classical
  unfold edgeInducibilityCount
  refine Finset.card_bij (fun S _ => S.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hS.1.2⟩, ?_⟩
    have hcomap : H.comap e.toEquiv.toEmbedding = G := by
      ext u v
      exact e.map_rel_iff
    have hiso : (G.induce (S : Set (Fin r))) ≃g
        (H.induce ((S.map e.toEquiv.toEmbedding) : Set (Fin r))) := by
      have h1 := induceComapIso (f := e.toEquiv.toEmbedding) (G := H) S
      rw [hcomap] at h1
      exact h1
    exact (card_edgeFinset_of_iso hiso).symm.trans hS.2
  · intro S₁ _ S₂ _ hEq
    exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    let S := T.map e.toEquiv.symm.toEmbedding
    have hmap : S.map e.toEquiv.toEmbedding = T := by
      ext x
      simp [S]
    refine ⟨S, ?_, hmap⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by dsimp [S]; rw [Finset.card_map]; exact hT.1.2⟩, ?_⟩
    have hcomap : H.comap e.toEquiv.toEmbedding = G := by
      ext u v
      exact e.map_rel_iff
    have hiso : (G.induce (S : Set (Fin r))) ≃g (H.induce (T : Set (Fin r))) := by
      have h1 := induceComapIso (f := e.toEquiv.toEmbedding) (G := H) S
      rw [hcomap, hmap] at h1
      exact h1
    exact (card_edgeFinset_of_iso hiso).trans hT.2

/-- On any `5`-vertex type `V`, the edge counts of `H` and `Hᶜ` sum to `C(5, 2) = 10`. -/
theorem card_edgeFinset_add_compl_five {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 5) (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] :
    H.edgeFinset.card + Hᶜ.edgeFinset.card = 10 := by
  classical
  have hdisj : Disjoint H.edgeFinset Hᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [SimpleGraph.mem_edgeFinset] at hz1 hz2
    induction z using Sym2.ind with
    | _ a b =>
      change H.Adj a b at hz1
      change (Hᶜ).Adj a b at hz2
      rw [SimpleGraph.compl_adj] at hz2
      exact hz2.2 hz1
  have hunion : H.edgeFinset ∪ Hᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext z
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
    induction z using Sym2.ind with
    | _ a b =>
      change H.Adj a b ∨ (Hᶜ).Adj a b ↔ (⊤ : SimpleGraph V).Adj a b
      rw [SimpleGraph.compl_adj, SimpleGraph.top_adj]
      by_cases hab : a = b
      · subst hab
        exact ⟨fun h => h.elim (fun ha => False.elim (H.ne_of_adj ha rfl)) (fun hc => hc.1),
               fun h => False.elim (h rfl)⟩
      · by_cases hadj : H.Adj a b
        · simp [hab, hadj]
        · simp [hab, hadj]
  have htop : (⊤ : SimpleGraph V).edgeFinset.card = 10 := by
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hV
    have hiso : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin 5)) :=
      { toEquiv := e
        map_rel_iff' := by intro a b; simp [e.injective.ne_iff] }
    exact (card_edgeFinset_of_iso (fH := inferInstance) hiso).trans (by decide)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, htop]

/-- `(5, 5)`-edge-inducibility count is invariant under taking graph complements (`10 - 5 = 5`). -/
theorem edgeInducibilityCount_55_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    edgeInducibilityCount 5 5 (Gᶜ) = edgeInducibilityCount 5 5 G := by
  classical
  unfold edgeInducibilityCount
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, and_congr_right_iff]
  intro hS
  have hcardS : Fintype.card (S : Set (Fin n)) = 5 := Fintype.card_coe S |>.trans hS.2
  have hsum := card_edgeFinset_add_compl_five hcardS (G.induce (S : Set (Fin n)))
  have hiso_ind : (Gᶜ).induce (S : Set (Fin n)) ≃g ((G.induce (S : Set (Fin n)))ᶜ) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        change (⟨a, ha⟩ ≠ (⟨b, hb⟩ : (S : Set (Fin n))) ∧ ¬ G.Adj a b) ↔
          (a ≠ b ∧ ¬ G.Adj a b)
        exact and_congr_left (fun _ => not_congr Subtype.ext_iff) }
  constructor
  · intro hL
    have hL' : ((G.induce (S : Set (Fin n)))ᶜ).edgeFinset.card = 5 :=
      (card_edgeFinset_of_iso hiso_ind).symm.trans hL
    have hR' : (G.induce (S : Set (Fin n))).edgeFinset.card = 5 := by omega
    exact (card_edgeFinset_of_iso SimpleGraph.Iso.refl).trans hR'
  · intro hR
    have hR' : (G.induce (S : Set (Fin n))).edgeFinset.card = 5 :=
      (card_edgeFinset_of_iso SimpleGraph.Iso.refl).symm.trans hR
    have hL' : ((G.induce (S : Set (Fin n)))ᶜ).edgeFinset.card = 5 := by omega
    exact (card_edgeFinset_of_iso hiso_ind).trans hL'

/-! ## 2. Pure-Kernel Computable `5`-Edge Subset Counter `maskCount55` on `Fin 8` -/

/-- Pure-kernel edge count of `maskGraph 8 m` restricted to `S : Finset (Fin 8)`. -/
def finsetEdgeCount8 (m : Nat) (S : Finset (Fin 8)) : Nat :=
  ((S ×ˢ S).filter (fun p => decide (p.1 < p.2) && maskAdj m p.1.val p.2.val)).card

/-- Pure-kernel count of `5`-element subsets of `Fin 8` inducing `5` edges in `maskGraph 8 m`. -/
def maskCount55 (m : Nat) : Nat :=
  ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 8))).filter
    (fun S => finsetEdgeCount8 m S == 5)).card

theorem finsetEdgeCount8_eq_card_edgeFinset (m : Nat) (S : Finset (Fin 8)) :
    finsetEdgeCount8 m S =
      open Classical in ((maskGraph 8 m).induce (S : Set (Fin 8))).edgeFinset.card := by
  classical
  unfold finsetEdgeCount8
  refine Finset.card_bij
    (fun p hp =>
      have hp' := Finset.mem_filter.mp hp
      have hpS := Finset.mem_product.mp hp'.1
      s(⟨p.1, Finset.mem_coe.mpr hpS.1⟩, ⟨p.2, Finset.mem_coe.mpr hpS.2⟩))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [SimpleGraph.mem_edgeFinset]
    exact hp.2.2
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp1 hp2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    · have h1' : p1.1 = p2.2 := congrArg Subtype.val h1
      have h2' : p1.2 = p2.1 := congrArg Subtype.val h2
      have hlt1 := hp1.2.1
      have hlt2 := hp2.2.1
      omega
  · intro z hz
    rw [SimpleGraph.mem_edgeFinset] at hz
    induction z using Sym2.ind with
    | _ u v =>
      change maskAdj m u.1.val v.1.val = true at hz
      have hne : u.1 ≠ v.1 := by
        intro h
        rw [h, maskAdj_irrefl] at hz
        exact Bool.false_ne_true hz
      rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
      · refine ⟨(u.1, v.1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨Finset.mem_coe.mp u.2, Finset.mem_coe.mp v.2⟩, hlt, hz⟩
        · rfl
      · exact False.elim (hne heq)
      · have hz' : maskAdj m v.1.val u.1.val = true := by
          rw [maskAdj_symm]; exact hz
        refine ⟨(v.1, u.1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨Finset.mem_coe.mp v.2, Finset.mem_coe.mp u.2⟩, hgt, hz'⟩
        · exact Sym2.eq_swap

theorem maskCount55_eq (m : Nat) :
    maskCount55 m = edgeInducibilityCount 5 5 (maskGraph 8 m) := by
  classical
  unfold maskCount55 edgeInducibilityCount
  congr 1
  ext S
  simp [finsetEdgeCount8_eq_card_edgeFinset, beq_iff_eq]

/-- If `maskGraph 8 m` is isomorphic to `H` or to `Hᶜ`, then `edgeInducibilityCount 5 5 H = maskCount55 m`. -/
theorem edgeInducibilityCount_55_eq_maskCount55_of_iso_or_compl {m : Nat}
    {H : SimpleGraph (Fin 8)}
    (h : Nonempty (maskGraph 8 m ≃g H) ∨ Nonempty (maskGraph 8 m ≃g Hᶜ)) :
    edgeInducibilityCount 5 5 H = maskCount55 m := by
  rw [maskCount55_eq]
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact (edgeInducibilityCount_of_iso 5 5 e).symm
  · rw [← edgeInducibilityCount_55_compl H]
    exact (edgeInducibilityCount_of_iso 5 5 e).symm

/-! ## 3. Finite-`n` Double Counting of `5`-Subsets Inside `8`-Subsets (`8 ≤ n`) -/

/-- Exact double-counting identity: every `5`-edge `5`-subset of `G : SimpleGraph (Fin n)` is
contained in `C(n - 5, 3)` `8`-vertex subsets `U ⊆ Fin n`. -/
theorem choose_sub_mul_edgeInducibilityCount_55 {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    Nat.choose (n - 5) 3 * edgeInducibilityCount 5 5 G =
      ∑ U ∈ Finset.powersetCard 8 (Finset.univ : Finset (Fin n)),
        if hU : U.card = 8 then
          edgeInducibilityCount 5 5 (G.comap (U.orderEmbOfFin hU).toEmbedding)
        else 0 := by
  classical
  let good5 (m : ℕ) (H : SimpleGraph (Fin m)) : Finset (Finset (Fin m)) :=
    (Finset.powersetCard 5 (Finset.univ : Finset (Fin m))).filter
      (fun S => (H.induce (S : Set (Fin m))).edgeFinset.card = 5)
  let U8 : Finset (Finset (Fin n)) := Finset.powersetCard 8 (Finset.univ : Finset (Fin n))
  let pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((good5 n G) ×ˢ U8).filter (fun p => p.1 ⊆ p.2)
  -- Count `pairs` by projecting onto the first coordinate `S ∈ good5 n G`
  have h_lhs : pairs.card = Nat.choose (n - 5) 3 * edgeInducibilityCount 5 5 G := by
    have hpart : pairs.card =
        ∑ S ∈ good5 n G, (U8.filter (fun U => S ⊆ U)).card := by
      dsimp [pairs]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [hpart]
    have hfiber : ∀ S ∈ good5 n G,
        (U8.filter (fun U => S ⊆ U)).card = Nat.choose (n - 5) 3 := by
      intro S hS
      have hS5 : S.card = 5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      have hcompl_card : ((Finset.univ : Finset (Fin n)) \ S).card = n - 5 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
          Finset.card_univ, Fintype.card_fin, hS5]
      have hbij : (U8.filter (fun U => S ⊆ U)).card =
          (Finset.powersetCard 3 ((Finset.univ : Finset (Fin n)) \ S)).card := by
        refine Finset.card_bij (fun U _ => U \ S) ?_ ?_ ?_
        · intro U hU
          simp only [Finset.mem_filter, U8, Finset.mem_powersetCard] at hU ⊢
          refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ U) subset_rfl, ?_⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU.2, hU.1.2, hS5]
        · intro U₁ hU₁ U₂ hU₂ heq
          simp only [Finset.mem_filter] at hU₁ hU₂
          rw [← Finset.union_sdiff_of_subset hU₁.2, ← Finset.union_sdiff_of_subset hU₂.2, heq]
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          have hdisj : Disjoint S T :=
            Finset.disjoint_of_subset_right hT.1 Finset.disjoint_sdiff
          refine ⟨S ∪ T, ?_, Finset.union_sdiff_cancel_left hdisj⟩
          simp only [Finset.mem_filter, U8, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
          rw [Finset.card_union_of_disjoint hdisj, hS5, hT.2]
      rw [hbij, Finset.card_powersetCard, hcompl_card]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  -- Count `pairs` by projecting onto the second coordinate `U ∈ U8`
  have h_rhs : pairs.card =
      ∑ U ∈ U8,
        if hU : U.card = 8 then
          edgeInducibilityCount 5 5 (G.comap (U.orderEmbOfFin hU).toEmbedding)
        else 0 := by
    have hpart : pairs.card =
        ∑ U ∈ U8, ((good5 n G).filter (fun S => S ⊆ U)).card := by
      dsimp [pairs]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl (fun U _ => ?_)
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [hpart]
    refine Finset.sum_congr rfl (fun U hU_mem => ?_)
    have hU : U.card = 8 := (Finset.mem_powersetCard.mp hU_mem).2
    rw [dite_eq_left_of_eq_true (eq_true hU)]
    let emb := (U.orderEmbOfFin hU).toEmbedding
    change ((good5 n G).filter (fun S => S ⊆ U)).card = (good5 8 (G.comap emb)).card
    refine (Finset.card_bij (fun S₀ _ => S₀.map emb) ?_ ?_ ?_).symm
    · intro S₀ hS₀
      simp only [good5, Finset.mem_filter, Finset.mem_powersetCard] at hS₀ ⊢
      refine ⟨⟨⟨Finset.subset_univ _, by rw [Finset.card_map]; exact hS₀.1.2⟩, ?_⟩, ?_⟩
      · exact (card_edgeFinset_of_iso (induceComapIso (f := emb) (G := G) S₀)).symm.trans hS₀.2
      · intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
        exact Finset.orderEmbOfFin_mem U hU x
    · intro S₁ _ S₂ _ hEq
      exact Finset.map_injective emb hEq
    · intro S hS
      simp only [good5, Finset.mem_filter, Finset.mem_powersetCard] at hS
      let S₀ : Finset (Fin 8) := Finset.univ.filter (fun i => emb i ∈ S)
      have hmap : S₀.map emb = S := by
        ext y
        simp only [S₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hy
          have hyU : y ∈ Set.range (U.orderEmbOfFin hU) := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_coe.mpr (hS.2 hy)
          obtain ⟨i, hi⟩ := hyU
          refine ⟨i, ?_, hi⟩
          change U.orderEmbOfFin hU i ∈ S
          rw [hi]
          exact hy
      refine ⟨S₀, ?_, hmap⟩
      simp only [good5, Finset.mem_filter, Finset.mem_powersetCard]
      have hcard₀ : S₀.card = 5 := by
        have hc := Finset.card_map emb (s := S₀)
        rw [hmap] at hc
        exact hc.symm.trans hS.1.1.2
      refine ⟨⟨Finset.subset_univ _, hcard₀⟩, ?_⟩
      have hiso_eq : G.induce ((S₀.map emb) : Set (Fin n)) ≃g G.induce (S : Set (Fin n)) :=
        { toEquiv :=
            { toFun := fun x =>
                let v : Fin n := x.1
                ⟨v, Finset.mem_coe.mpr (hmap ▸ Finset.mem_coe.mp x.2)⟩
              invFun := fun y =>
                let v : Fin n := y.1
                ⟨v, Finset.mem_coe.mpr (hmap.symm ▸ Finset.mem_coe.mp y.2)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          map_rel_iff' := by rintro ⟨_, _⟩ ⟨_, _⟩; rfl }
      exact (card_edgeFinset_of_iso ((induceComapIso (f := emb) (G := G) S₀).trans hiso_eq)).trans hS.1.2
  rw [← h_lhs, h_rhs]

/-- Binomial absorption identity `56 * C(n, 8) = C(n, 5) * C(n - 5, 3)`. -/
theorem fifty_six_mul_choose_eight (n : ℕ) :
    56 * Nat.choose n 8 = Nat.choose n 5 * Nat.choose (n - 5) 3 := by
  have h := Nat.choose_mul (n := n) (k := 8) (s := 5) (by decide : 5 ≤ 8)
  have h85 : Nat.choose 8 5 = 56 := by decide
  rw [h85] at h
  linarith

end TruthMines.EdgeInducibility55
