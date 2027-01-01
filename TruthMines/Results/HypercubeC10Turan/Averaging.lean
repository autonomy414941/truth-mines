module

public import Mathlib.Tactic.FieldSimp
public import TruthMines.Core.Combinatorics.Hypercube.Averaging
public import TruthMines.Core.Verification.KroneckerPackingSoundness
public import TruthMines.Results.HypercubeC10Turan.Sound
public import TruthMines.Results.HypercubeC10Turan.ZeroDensity

/-!
# Oriented-`Q₄` Double-Counting, Kronecker PSD Averaging, and Exact Finite-`n` `C₁₀` Density Bound

Averages `any_subcube_q4_psi_le` over all `n(n-1)(n-2)(n-3) · 2^{n-4}` oriented `Q₄`-subcubes of
`Qₙ` (`n ≥ 4`), applying `TruthMines.Core.Verification.KroneckerPacking.gram_quadForm_nonneg` to both the `Q₂ → Q₃` and
`Q₁ → Q₂` integer Gram matrices and `ZeroDensity.card_dirtyOrientedQ3_le` /
`ZeroDensity.card_b5DirtyOrientedQ4_le` to the `P₅`-in-`Q₃` and `B₅`-in-`Q₄` dirty penalties,
yielding the exact finite-`n` bound (`hypercube_c10_edge_density_exact`):

  `edgeDensity G ≤ 1698693 / 6291456 + 8 * 486807195 * n / (65536 * (n - 1) * (n - 2))`
  `                 + 2 * 486807195 / (3 * 65536 * (n - 3))`
  `                 + 3900509 / (65536 * (n - 2)) + 1122558 / (65536 * (n - 3))`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC10Turan

open TruthMines.Core.Verification.HypercubeMask

open TruthMines.Core.Combinatorics.Hypercube

lemma f2RowOfExt_comp {m n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E : OrientedSubcube m n) (F : OrientedSubcube 2 m) (c : Fin m) :
    f2RowOfExt G (E.comp F) (E.dirs c) = f2RowOfExt (E.pullback G) F c := by
  unfold f2RowOfExt
  congr 1
  · refine eq_of_bit_eq (show q2Mask ((E.comp F).pullback G) < 2 ^ 4 from q2Mask_lt _)
      (show q2Mask (F.pullback (E.pullback G)) < 2 ^ 4 from q2Mask_lt _) fun k hk => ?_
    rw [q2Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q2Edges.length from hk),
      q2Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q2Edges.length from hk)]
    exact if_congr (by simp only [OrientedSubcube.pullback, OrientedSubcube.comp_vertex, SimpleGraph.comap_adj]) rfl rfl
  · unfold extQ2Mask
    refine Finset.sum_congr rfl fun k _ => ?_
    exact if_congr (by simp only [OrientedSubcube.pullback, extendQ2ToQ3_comp, SimpleGraph.comap_adj]) rfl rfl

/-! ## Bijection for `Q₃`-Facets: `OrientedSubcube 4 n × Fin 8` -/

lemma facet_drop_not_mem {n : ℕ} (E : OrientedSubcube 4 n) (f : Fin 8) :
    E.dirs ⟨f.1 / 2, by omega⟩ ∉ Set.range (E.comp (facetSubcube f)).dirs := by
  rintro ⟨i, hi⟩
  have hinj := E.dirs.injective hi
  change rem3Of4 ⟨f.1 / 2, by omega⟩ i = ⟨f.1 / 2, by omega⟩ at hinj
  have hv := congrArg Fin.val hinj
  rw [rem3Of4_val] at hv; dsimp only at hv; split_ifs at hv <;> omega

def insertAxisDirs {n : ℕ} (E3 : OrientedSubcube 3 n) (pos : Fin 4)
    (j : {r : Fin n // r ∉ Set.range E3.dirs}) : Fin 4 ↪ Fin n :=
  ⟨fun k =>
    if hk : k = pos then j.1
    else if hlt : k.1 < pos.1 then E3.dirs ⟨k.1, by omega⟩
    else E3.dirs ⟨k.1 - 1, by omega⟩,
   by
    intro a b hab
    dsimp only at hab
    by_cases ha : a = pos <;> by_cases hb : b = pos
    · rw [ha, hb]
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact absurd ⟨_, hab.symm⟩ j.2
      · exact absurd ⟨_, hab.symm⟩ j.2
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact absurd ⟨_, hab⟩ j.2
      · exact absurd ⟨_, hab⟩ j.2
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hna : a.1 ≠ pos.1 := fun h => ha (Fin.ext h)
      have hnb : b.1 ≠ pos.1 := fun h => hb (Fin.ext h)
      split_ifs at hab
      · have := congrArg Fin.val (E3.dirs.injective hab); dsimp only at this; exact Fin.ext this
      · have := congrArg Fin.val (E3.dirs.injective hab); dsimp only at this; omega
      · have := congrArg Fin.val (E3.dirs.injective hab); dsimp only at this; omega
      · have := congrArg Fin.val (E3.dirs.injective hab); dsimp only at this; exact Fin.ext (by omega)⟩

@[simp] private lemma insertAxisDirs_apply {n : ℕ} (E3 : OrientedSubcube 3 n) (pos : Fin 4)
    (j : {r : Fin n // r ∉ Set.range E3.dirs}) (k : Fin 4) :
    insertAxisDirs E3 pos j k =
      if hk : k = pos then j.1
      else if hlt : k.1 < pos.1 then E3.dirs ⟨k.1, by omega⟩
      else E3.dirs ⟨k.1 - 1, by omega⟩ := rfl

noncomputable def compFacetTo {n : ℕ} (p : OrientedSubcube 4 n × Fin 8) :
    (E3 : OrientedSubcube 3 n) × (Fin 4 × {r : Fin n // r ∉ Set.range E3.dirs}) :=
  ⟨p.1.comp (facetSubcube p.2),
   (⟨p.2.1 / 2, by omega⟩, ⟨p.1.dirs ⟨p.2.1 / 2, by omega⟩, facet_drop_not_mem p.1 p.2⟩)⟩

noncomputable def compFacetInv {n : ℕ}
    (q : (E3 : OrientedSubcube 3 n) × (Fin 4 × {r : Fin n // r ∉ Set.range E3.dirs})) :
    OrientedSubcube 4 n × Fin 8 :=
  let E3 := q.1
  let pos := q.2.1
  let j := q.2.2
  let b := E3.base j.1
  let dirsE := insertAxisDirs E3 pos j
  let E : OrientedSubcube 4 n :=
    { dirs := dirsE
      base := fun r => if r = j.1 then false else E3.base r
      base_false := fun k => by
        dsimp only [dirsE]; rw [insertAxisDirs_apply]
        by_cases hk : k = pos
        · rw [dite_eq_left hk, ite_eq_left rfl]
        · rw [dite_eq_right hk]
          by_cases hlt : k.1 < pos.1
          · rw [dite_eq_left hlt]
            have hne : E3.dirs ⟨k.1, by omega⟩ ≠ j.1 := fun h => j.2 ⟨_, h⟩
            rw [ite_eq_right hne]; exact E3.base_false _
          · rw [dite_eq_right hlt]
            have hne : E3.dirs ⟨k.1 - 1, by omega⟩ ≠ j.1 := fun h => j.2 ⟨_, h⟩
            rw [ite_eq_right hne]; exact E3.base_false _ }
  let f : Fin 8 := ⟨2 * pos.1 + if b then 1 else 0, by cases b <;> simp <;> omega⟩
  (E, f)

lemma compFacet_left_inv {n : ℕ} (p : OrientedSubcube 4 n × Fin 8) :
    compFacetInv (compFacetTo p) = p := by
  rcases p with ⟨E, f⟩
  dsimp only [compFacetInv, compFacetTo]
  have hdirs : insertAxisDirs (E.comp (facetSubcube f)) ⟨f.1 / 2, by omega⟩
      ⟨E.dirs ⟨f.1 / 2, by omega⟩, facet_drop_not_mem E f⟩ = E.dirs := by
    refine Function.Embedding.ext fun k => ?_
    change (if hk : k = ⟨f.1 / 2, by omega⟩ then E.dirs ⟨f.1 / 2, by omega⟩
      else if hlt : k.1 < f.1 / 2 then E.dirs (rem3Of4 ⟨f.1 / 2, by omega⟩ ⟨k.1, by omega⟩)
      else E.dirs (rem3Of4 ⟨f.1 / 2, by omega⟩ ⟨k.1 - 1, by omega⟩)) = E.dirs k
    split_ifs with hk hlt
    · rw [hk]
    · congr 1; apply Fin.ext; rw [rem3Of4_val]; dsimp only; rw [ite_eq_left hlt]
    · congr 1; apply Fin.ext; rw [rem3Of4_val]; dsimp only
      have hnk : k.1 ≠ f.1 / 2 := fun h => hk (Fin.ext h)
      rw [ite_eq_right (by omega)]; omega
  have hb_eq : (E.comp (facetSubcube f)).base (E.dirs ⟨f.1 / 2, by omega⟩) = decide (f.1 % 2 = 1) := by
    change E.vertex (facetSubcube f).base (E.dirs ⟨f.1 / 2, by omega⟩) = _
    rw [E.vertex_dirs]
    simp [facetSubcube]
  refine Prod.ext (OrientedSubcube.ext hdirs ?_) (Fin.ext ?_)
  · ext r
    dsimp only
    by_cases hr : r = E.dirs ⟨f.1 / 2, by omega⟩
    · rw [ite_eq_left hr, hr, E.base_false]
    · rw [ite_eq_right hr]
      change E.vertex (facetSubcube f).base r = E.base r
      by_cases hmem : ∃ k : Fin 4, E.dirs k = r
      · rcases hmem with ⟨k, rfl⟩
        rw [E.vertex_dirs, E.base_false]
        have hkn : k ≠ ⟨f.1 / 2, by omega⟩ := fun h => hr (congrArg E.dirs h)
        have hkval : k.1 ≠ f.1 / 2 := fun h => hkn (Fin.ext h)
        simp [facetSubcube, hkval]
      · push Not at hmem
        exact E.vertex_other _ hmem
  · dsimp only
    rw [hb_eq]
    by_cases hm : f.1 % 2 = 1
    · simp only [hm, decide_true, ↓reduceIte]; omega
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

lemma compFacet_right_inv {n : ℕ}
    (q : (E3 : OrientedSubcube 3 n) × (Fin 4 × {r : Fin n // r ∉ Set.range E3.dirs})) :
    compFacetTo (compFacetInv q) = q := by
  rcases q with ⟨E3, pos, j⟩
  set E := (compFacetInv ⟨E3, (pos, j)⟩).1
  set f := (compFacetInv ⟨E3, (pos, j)⟩).2
  have hdiv_aux : ∀ b : Bool, (2 * pos.1 + if b then 1 else 0) / 2 = pos.1 := by
    intro b; cases b
    · rw [ite_eq_right (by decide)]; omega
    · rw [ite_eq_left rfl]; omega
  have hf_div : f.1 / 2 = pos.1 := hdiv_aux (E3.base j.1)
  have hmod_aux : ∀ b : Bool, decide ((2 * pos.1 + if b then 1 else 0) % 2 = 1) = b := by
    intro b; cases b
    · rw [ite_eq_right (by decide), decide_eq_false_iff_not]; omega
    · rw [ite_eq_left rfl, decide_eq_true_eq]; omega
  have hf_mod : decide (f.1 % 2 = 1) = E3.base j.1 := hmod_aux (E3.base j.1)
  have hpos_eq : (⟨f.1 / 2, by omega⟩ : Fin 4) = pos := Fin.ext hf_div
  have hE3 : E.comp (facetSubcube f) = E3 := by
    refine OrientedSubcube.ext ?_ ?_
    · refine Function.Embedding.ext fun i => ?_
      change insertAxisDirs E3 pos j (rem3Of4 ⟨f.1 / 2, by omega⟩ i) = E3.dirs i
      rw [hpos_eq]
      rw [insertAxisDirs_apply]
      have hne : rem3Of4 pos i ≠ pos := fun h => by
        have hv := congrArg Fin.val h; rw [rem3Of4_val] at hv; split_ifs at hv <;> omega
      rw [dite_eq_right hne]
      by_cases hi : i.1 < pos.1
      · have hlt : (rem3Of4 pos i).1 < pos.1 := by rw [rem3Of4_val, ite_eq_left hi]; exact hi
        rw [dite_eq_left hlt]
        congr 1; apply Fin.ext; dsimp only; rw [rem3Of4_val, ite_eq_left hi]
      · have hge : ¬ ((rem3Of4 pos i).1 < pos.1) := by rw [rem3Of4_val, ite_eq_right hi]; omega
        rw [dite_eq_right hge]
        congr 1; apply Fin.ext; dsimp only; rw [rem3Of4_val, ite_eq_right hi]; omega
    · ext r
      change E.vertex (facetSubcube f).base r = E3.base r
      by_cases hrj : r = j.1
      · subst hrj
        have hEj : E.dirs pos = j.1 := by
          change insertAxisDirs E3 pos j pos = j.1; rw [insertAxisDirs_apply]
          exact dite_eq_left rfl
        rw [← hEj, E.vertex_dirs, hEj]
        simp only [facetSubcube, hf_div, true_and, hf_mod]
      · by_cases hmem3 : ∃ i : Fin 3, E3.dirs i = r
        · rcases hmem3 with ⟨i, rfl⟩
          have hEd : E.dirs (rem3Of4 pos i) = E3.dirs i := by
            have := congrArg (fun d : Fin 3 ↪ Fin n => d i) (show (E.comp (facetSubcube f)).dirs = E3.dirs from by
              refine Function.Embedding.ext fun i' => ?_
              change insertAxisDirs E3 pos j (rem3Of4 ⟨f.1 / 2, by omega⟩ i') = E3.dirs i'
              rw [hpos_eq, insertAxisDirs_apply]
              have hne' : rem3Of4 pos i' ≠ pos := fun h => by
                have hv := congrArg Fin.val h; rw [rem3Of4_val] at hv; split_ifs at hv <;> omega
              rw [dite_eq_right hne']
              by_cases hi' : i'.1 < pos.1
              · have hlt' : (rem3Of4 pos i').1 < pos.1 := by rw [rem3Of4_val, ite_eq_left hi']; exact hi'
                rw [dite_eq_left hlt']; congr 1; apply Fin.ext; dsimp only; rw [rem3Of4_val, ite_eq_left hi']
              · have hge' : ¬ ((rem3Of4 pos i').1 < pos.1) := by rw [rem3Of4_val, ite_eq_right hi']; omega
                rw [dite_eq_right hge']; congr 1; apply Fin.ext; dsimp only; rw [rem3Of4_val, ite_eq_right hi']; omega)
            rw [← hpos_eq]; exact this
          rw [← hEd, E.vertex_dirs, hEd, E3.base_false]
          have hne_p : (rem3Of4 pos i).1 ≠ pos.1 := by
            intro h; have hv := h; rw [rem3Of4_val] at hv; split_ifs at hv <;> omega
          simp [facetSubcube, hf_div, hne_p]
        · push Not at hmem3
          have hnot4 : ∀ k : Fin 4, E.dirs k ≠ r := by
            intro k
            change insertAxisDirs E3 pos j k ≠ r; rw [insertAxisDirs_apply]
            by_cases hk : k = pos
            · rw [dite_eq_left hk]; exact Ne.symm hrj
            · rw [dite_eq_right hk]
              split_ifs <;> exact hmem3 _
          rw [E.vertex_other _ hnot4]
          dsimp only [E, compFacetInv]
          exact ite_eq_right hrj
  have hj_val : E.dirs ⟨f.1 / 2, by omega⟩ = j.1 := by
    rw [hpos_eq]
    change insertAxisDirs E3 pos j pos = j.1; rw [insertAxisDirs_apply]
    exact dite_eq_left rfl
  have hsig : ∀ {E3' : OrientedSubcube 3 n} {pos' : Fin 4}
      {j' : {r : Fin n // r ∉ Set.range E3'.dirs}}
      (he : E3' = E3) (hp : pos' = pos) (hjv : j'.1 = j.1),
      (⟨E3', (pos', j')⟩ : (t : OrientedSubcube 3 n) × (Fin 4 × {r : Fin n // r ∉ Set.range t.dirs})) =
      ⟨E3, (pos, j)⟩ := by
    intro E3' pos' j' he hp hjv
    subst he; subst hp
    exact congrArg
      (fun s : {r : Fin n // r ∉ Set.range E3'.dirs} =>
        (⟨E3', (pos', s)⟩ : (t : OrientedSubcube 3 n) × (Fin 4 × {r : Fin n // r ∉ Set.range t.dirs})))
      (Subtype.ext hjv)
  exact hsig hE3 hpos_eq hj_val

/-- Exact bijection decomposing `(E, f) : OrientedSubcube 4 n × Fin 8` into
`(E3 := E.comp (facetSubcube f), pos := f / 2, j := E.dirs pos)`. -/
noncomputable def compFacet3Equiv (n : ℕ) :
    (OrientedSubcube 4 n × Fin 8) ≃
      (E3 : OrientedSubcube 3 n) × (Fin 4 × {r : Fin n // r ∉ Set.range E3.dirs}) where
  toFun := compFacetTo
  invFun := compFacetInv
  left_inv := compFacet_left_inv
  right_inv := compFacet_right_inv

/-- Exact `P₅`-dirty `Q₃`-facet count sum over all oriented `Q₄`-subcubes:
`∑ E : OrientedSubcube 4 n, dirtyQ3Count4 (E.pullback G) = 4 * (n - 3) * (dirtyOrientedQ3 G).card`. -/
theorem sum_oriented4_dirtyQ3Count {n : ℕ} (G : SimpleGraph (QVert n)) :
    (∑ E : OrientedSubcube 4 n, dirtyQ3Count4 (E.pullback G)) =
      4 * (n - 3) * (dirtyOrientedQ3 G).card := by
  classical
  have heq_in : ∀ E : OrientedSubcube 4 n,
      dirtyQ3Count4 (E.pullback G) =
      ∑ f : Fin 8, if HasP5InQ3 ((E.comp (facetSubcube f)).pullback G) then 1 else 0 := by
    intro E
    unfold dirtyQ3Count4
    simp only [Finset.card_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [OrientedSubcube.comp_pullback]
  simp_rw [heq_in]
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv (compFacet3Equiv n)
    (fun p => if HasP5InQ3 ((p.1.comp (facetSubcube p.2)).pullback G) then 1 else 0)
    (fun q => if HasP5InQ3 (q.1.pullback G) then 1 else 0) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  have hcard_compl : ∀ E3 : OrientedSubcube 3 n,
      Fintype.card {r : Fin n // r ∉ Set.range E3.dirs} = n - 3 := by
    intro E3
    have hrange : (Finset.univ.image E3.dirs).card = 3 := by
      rw [Finset.card_image_of_injective _ E3.dirs.injective, Finset.card_fin]
    have hfilt : (Finset.univ.filter fun r : Fin n => r ∉ Set.range E3.dirs) =
        Finset.univ \ Finset.univ.image E3.dirs := by
      ext r; simp [Set.mem_range]
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hrange]
  have hfib : ∀ E3 : OrientedSubcube 3 n,
      (∑ _x : Fin 4 × {r : Fin n // r ∉ Set.range E3.dirs},
        if HasP5InQ3 (E3.pullback G) then (1 : ℕ) else 0) =
      4 * (n - 3) * (if HasP5InQ3 (E3.pullback G) then 1 else 0) := by
    intro E3
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      hcard_compl E3, smul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum, ← Finset.card_filter]
  rfl

/-- Exact `B₅`-dirty `Q₄` subcube count sum over all oriented `Q₄`-subcubes. -/
theorem sum_oriented4_b5DirtyCount {n : ℕ} (G : SimpleGraph (QVert n))
    [∀ E : OrientedSubcube 4 n, Decidable (HasB5InQ4 (E.pullback G))] :
    (∑ E : OrientedSubcube 4 n, (if HasB5InQ4 (E.pullback G) then (1 : ℕ) else 0)) =
      (b5DirtyOrientedQ4 G).card := by
  unfold b5DirtyOrientedQ4
  rw [← Finset.card_filter]
  congr 1
  ext E
  simp

/-- Exact `Q₂ → Q₃` Kronecker PSD lower bound over all oriented `Q₄`-subcubes:
`∑ E : OrientedSubcube 4 n, q4Q2Score (q4Mask (E.pullback G)) ≥ -6 * N₂ * (n - 2) * D2_INT`. -/
theorem sum_oriented4_q4Q2Score_ge {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] :
    -(6 * (Fintype.card (OrientedSubcube 2 n) : ℤ) * ((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ)) ≤
      ∑ E : OrientedSubcube 4 n, q4Q2Score (q4Mask (E.pullback G)) := by
  have heq_in : ∀ E : OrientedSubcube 4 n,
      q4Q2Score (q4Mask (E.pullback G)) =
      ∑ idx : Fin 24,
        M2 (f2RowOfExt G (E.comp (face2Subcube4 idx)) (E.dirs (face2FixedDirs idx).2))
           (f2RowOfExt G (E.comp (face2Subcube4 idx)) (E.dirs (face2FixedDirs idx).1)) := by
    intro E
    rw [q4Q2Score_eq_sum_face2]
    refine Finset.sum_congr rfl fun idx _ => by
      rw [f2RowOfExt_comp, f2RowOfExt_comp]
  simp_rw [heq_in]
  apply sum_squareFlags_ge (fun E c d => M2 (f2RowOfExt G E c) (f2RowOfExt G E d)) D2_INT
  · intro E
    rw [Finset.sum_comm]
    exact TruthMines.Core.Verification.KroneckerPacking.gram_sum_nonneg (fun a : {j : Fin n // j ∉ Set.range E.dirs} =>
      f2Row (f2RowOfExt G E a.1))
  · intro E c
    exact M2_diag_le_D2 _ (f2RowOfExt_lt G E c)

/-- Exact `Q₁ → Q₂` Kronecker PSD lower bound over all oriented `Q₄`-subcubes (`n ≥ 4`):
`∑ E, ∑ f, q1ScoreQ3(E|_f) ≥ -12 * (n - 3) * (n - 1) * N₁ * D1_INT`. -/
theorem sum_oriented4_q4Q1Score_ge {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] :
    -(12 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (Fintype.card (OrientedSubcube 1 n) : ℤ) * (D1_INT : ℤ)) ≤
      ∑ E : OrientedSubcube 4 n,
        ∑ f : Fin 8,
          q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f) := by
  have h2 :
      2 * (∑ E : OrientedSubcube 4 n, ∑ f : Fin 8,
          q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f)) =
      ∑ E : OrientedSubcube 4 n, ∑ F : OrientedSubcube 1 4,
        ∑ cA : Fin 4, ∑ cB : Fin 4,
          if cA ≠ F.dirs 0 ∧ cB ≠ F.dirs 0 ∧ cA ≠ cB then
            M1 (q1Bit G (E.comp F)) (extQ1Mask G (E.comp F) (E.dirs cA)) (extQ1Mask G (E.comp F) (E.dirs cB))
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [two_mul_q4Q1Score_eq_sum_oriented1]
    refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun cA _ =>
      Finset.sum_congr rfl fun cB _ => by
        split_ifs
        · rw [q1Bit_comp, extQ1Mask_comp, extQ1Mask_comp]
        · rfl
  have hbound := sum_edgeFlags_ge hn
    (fun E c d => M1 (q1Bit G E) (extQ1Mask G E c) (extQ1Mask G E d)) D1_INT
    (fun E => by
      let S := {j : Fin n // j ≠ E.dirs 0}
      have h (a b : S) :
          M1 (q1Bit G E) (extQ1Mask G E a.1) (extQ1Mask G E b.1) =
            ∑ k, f1Row (q1Bit G E) (extQ1Mask G E a.1) k *
              f1Row (q1Bit G E) (extQ1Mask G E b.1) k :=
        M1_eq_sum_f1Row (q1Bit_lt G E) (extQ1Mask_lt G E a.1) (extQ1Mask_lt G E b.1)
      simp_rw [h]
      exact TruthMines.Core.Verification.KroneckerPacking.gram_sum_nonneg (fun a : S => f1Row (q1Bit G E) (extQ1Mask G E a.1)))
    (fun E c => M1_diag_le_D1 (q1Bit_lt G E) (extQ1Mask_lt G E c))
  rw [← h2] at hbound
  linarith

/-! ## Master Finite-`n` Edge Density Inequality (`n ≥ 4`) -/

/-- Exact five-term finite-`n` edge density bound for every `C₁₀`-free subgraph `G ≤ Qₙ` (`n ≥ 4`):
`edgeDensity G ≤ 1698693 / 6291456 + 8 * 486807195 * n / (65536 * (n - 1) * (n - 2))`
`                 + 2 * 486807195 / (3 * 65536 * (n - 3))`
`                 + 3900509 / (65536 * (n - 2)) + 1122558 / (65536 * (n - 3))`. -/
theorem hypercube_c10_edge_density_exact {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC10Free G) :
    edgeDensity G ≤
      (TARGET_NUM : ℝ) / (DENOM : ℝ) +
      (8 * (G_DIRTY : ℝ) * (n : ℝ)) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) +
      (2 * (G_DIRTY : ℝ)) / (3 * (SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
      (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 2)) +
      (D2_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) := by
  classical
  have hsum_psi :
      (∑ E : OrientedSubcube 4 n, psiQ4 (q4Mask (E.pullback G))) ≤
      (Fintype.card (OrientedSubcube 4 n) : ℤ) * (TARGET_NUM : ℤ) +
      (G_DIRTY : ℤ) *
        (((∑ E : OrientedSubcube 4 n, dirtyQ3Count4 (E.pullback G) : ℕ) : ℤ) +
         ((∑ E : OrientedSubcube 4 n, if HasB5InQ4 (E.pullback G) then (1 : ℕ) else 0 : ℕ) : ℤ)) := by
    calc ∑ E : OrientedSubcube 4 n, psiQ4 (q4Mask (E.pullback G))
        ≤ ∑ E : OrientedSubcube 4 n,
            ((TARGET_NUM : ℤ) + (G_DIRTY : ℤ) *
              ((dirtyQ3Count4 (E.pullback G) : ℤ) + if HasB5InQ4 (E.pullback G) then 1 else 0)) :=
          Finset.sum_le_sum fun E _ => any_subcube_q4_psi_le (pullback_le_hypercube E hG.1)
      _ = _ := by
          have hite_cast : ∀ E : OrientedSubcube 4 n,
              (if HasB5InQ4 (E.pullback G) then (1 : ℤ) else 0) =
              ((if HasB5InQ4 (E.pullback G) then (1 : ℕ) else 0 : ℕ) : ℤ) := fun E => by
            by_cases h : HasB5InQ4 (E.pullback G) <;> simp [h]
          simp_rw [hite_cast]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
  have hsum_expand :
      (∑ E : OrientedSubcube 4 n, psiQ4 (q4Mask (E.pullback G))) =
      (SCALE_S2 : ℤ) * 3 * (4 * ((n - 1).descFactorial 3 : ℤ) * (edgeCount G : ℤ)) +
      (∑ E : OrientedSubcube 4 n, ∑ f : Fin 8,
        q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f)) +
      4 * (∑ E : OrientedSubcube 4 n, q4Q2Score (q4Mask (E.pullback G))) := by
    have hper : ∀ E : OrientedSubcube 4 n,
        psiQ4 (q4Mask (E.pullback G)) =
        (SCALE_S2 : ℤ) * 3 * (edgeCount (E.pullback G) : ℤ) +
        (∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f)) +
        4 * q4Q2Score (q4Mask (E.pullback G)) := by
      intro E
      unfold psiQ4 q3BaseInt
      simp only [Finset.sum_add_distrib, Int.ofNat_eq_natCast]
      have hedge :
          (∑ f : Fin 8, ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask (E.pullback G)) f)) : ℕ) : ℤ)) =
          (SCALE_S2 : ℤ) * 3 * (edgeCount (E.pullback G) : ℤ) := by
        have h1 : ∀ f : Fin 8,
            ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask (E.pullback G)) f)) : ℕ) : ℤ) =
            (SCALE_S2 : ℤ) * (popcountN 12 (facetMask (q4Mask (E.pullback G)) f) : ℤ) := fun f =>
          Nat.cast_mul SCALE_S2 _
        simp_rw [h1, ← Finset.mul_sum]
        rw [← Nat.cast_sum, sum_facet_popcount_eq_three,
          popcount_q4Mask_eq_edgeCount (pullback_le_hypercube E hG.1),
          Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hedge]
    simp_rw [hper, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [← Nat.cast_sum, sum_oriented4_edgeCount hG.1, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hd3_eq := sum_oriented4_dirtyQ3Count G
  have hdb5_eq := sum_oriented4_b5DirtyCount G
  have hq1_ge := sum_oriented4_q4Q1Score_ge hn G
  have hq2_ge := sum_oriented4_q4Q2Score_ge G
  have hint :
      (SCALE_S2 : ℤ) * 12 * ((n - 1).descFactorial 3 : ℤ) * (edgeCount G : ℤ) ≤
      (Fintype.card (OrientedSubcube 4 n) : ℤ) * (TARGET_NUM : ℤ) +
      (G_DIRTY : ℤ) * (4 * ((n - 3 : ℕ) : ℤ) * ((dirtyOrientedQ3 G).card : ℤ) +
                       ((b5DirtyOrientedQ4 G).card : ℤ)) +
      12 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (Fintype.card (OrientedSubcube 1 n) : ℤ) * (D1_INT : ℤ) +
      24 * (Fintype.card (OrientedSubcube 2 n) : ℤ) * ((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ) := by
    rw [hsum_expand, hd3_eq, hdb5_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hsum_psi
    linarith
  have hreal :
      (SCALE_S2 : ℝ) * 12 * (((n - 1).descFactorial 3 : ℕ) : ℝ) * (edgeCount G : ℝ) ≤
      (Fintype.card (OrientedSubcube 4 n) : ℝ) * (TARGET_NUM : ℝ) +
      (G_DIRTY : ℝ) * (4 * ((n - 3 : ℕ) : ℝ) * ((dirtyOrientedQ3 G).card : ℝ) +
                       ((b5DirtyOrientedQ4 G).card : ℝ)) +
      12 * ((n - 3 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) * (Fintype.card (OrientedSubcube 1 n) : ℝ) * (D1_INT : ℝ) +
      24 * (Fintype.card (OrientedSubcube 2 n) : ℝ) * ((n - 2 : ℕ) : ℝ) * (D2_INT : ℝ) := by
    exact_mod_cast hint
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hsub3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have hpow0 : (2 : ℝ) ^ n = 16 * (2 : ℝ) ^ (n - 4) := by
    have : n = (n - 4) + 4 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hpow1 : (2 : ℝ) ^ (n - 1) = 8 * (2 : ℝ) ^ (n - 4) := by
    have : n - 1 = (n - 4) + 3 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hpow2 : (2 : ℝ) ^ (n - 2) = 4 * (2 : ℝ) ^ (n - 4) := by
    have : n - 2 = (n - 4) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hpow3 : (2 : ℝ) ^ (n - 3) = 2 * (2 : ℝ) ^ (n - 4) := by
    have : n - 3 = (n - 4) + 1 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hdesc3 : (((n - 1).descFactorial 3 : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    have ha : n - 1 - 1 = n - 2 := by omega
    have hb : n - 1 - 2 = n - 3 := by omega
    rw [ha, hb]; push_cast; rw [hsub1, hsub2, hsub3]; ring
  have hndesc3 : ((n.descFactorial 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast; rw [hsub1, hsub2]; ring
  have hcard1 : (Fintype.card (OrientedSubcube 1 n) : ℝ) = (n : ℝ) * (8 * (2 : ℝ) ^ (n - 4)) := by
    rw [card_orientedSubcube, Nat.descFactorial_one]; push_cast; rw [hpow1]
  have hcard2 : (Fintype.card (OrientedSubcube 2 n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * (4 * (2 : ℝ) ^ (n - 4)) := by
    rw [card_orientedSubcube, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast; rw [hsub1, hpow2]; ring
  have hcard4 : (Fintype.card (OrientedSubcube 4 n) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) := by
    rw [card_orientedSubcube, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast; rw [hsub1, hsub2, hsub3]; ring
  have hd3_bound : ((dirtyOrientedQ3 G).card : ℝ) ≤ 192 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (n - 4) := by
    have h := card_dirtyOrientedQ3_le hG
    have hR : ((dirtyOrientedQ3 G).card : ℝ) ≤ 12 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by exact_mod_cast h
    rw [hpow0] at hR; linarith
  have hdb5_bound : ((b5DirtyOrientedQ4 G).card : ℝ) ≤
      64 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ (n - 4) := by
    have h := card_b5DirtyOrientedQ4_le hG
    have hR : ((b5DirtyOrientedQ4 G).card : ℝ) ≤
        32 * ((n.descFactorial 3 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 3) := by exact_mod_cast h
    rw [hndesc3, hpow3] at hR; linarith
  have hreal2 :
      (SCALE_S2 : ℝ) * 12 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * (edgeCount G : ℝ) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) * (TARGET_NUM : ℝ) +
      (G_DIRTY : ℝ) * (4 * ((n : ℝ) - 3) * (192 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (n - 4)) +
                       64 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ (n - 4)) +
      12 * ((n : ℝ) - 3) * ((n : ℝ) - 1) * ((n : ℝ) * (8 * (2 : ℝ) ^ (n - 4))) * (D1_INT : ℝ) +
      24 * ((n : ℝ) * ((n : ℝ) - 1) * (4 * (2 : ℝ) ^ (n - 4))) * ((n : ℝ) - 2) * (D2_INT : ℝ) := by
    rw [hdesc3, hcard4, hsub3, hsub1, hsub2, hcard1, hcard2] at hreal
    have hg_nonneg : (0 : ℝ) ≤ (G_DIRTY : ℝ) := by positivity
    have hcomb : 4 * ((n : ℝ) - 3) * ((dirtyOrientedQ3 G).card : ℝ) + ((b5DirtyOrientedQ4 G).card : ℝ) ≤
        4 * ((n : ℝ) - 3) * (192 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (n - 4)) +
        64 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ (n - 4) := by
      have h43_pos : (0 : ℝ) ≤ 4 * ((n : ℝ) - 3) := by linarith
      have hm1 := mul_le_mul_of_nonneg_left hd3_bound h43_pos
      linarith
    have hm2 := mul_le_mul_of_nonneg_left hcomb hg_nonneg
    linarith
  have hden_eq : (DENOM : ℝ) = 96 * (SCALE_S2 : ℝ) := by unfold DENOM SCALE_S2; norm_num
  have hS2_pos : (0 : ℝ) < (SCALE_S2 : ℝ) := by unfold SCALE_S2; norm_num
  have hpow4_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 4) := by positivity
  unfold edgeDensity
  rw [hpow1, hden_eq]
  have hcommon_pos :
      (0 : ℝ) < 96 * (SCALE_S2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) := by
    positivity
  rw [← mul_le_mul_iff_left₀ hcommon_pos]
  have hlhs_simp :
      (edgeCount G : ℝ) / ((n : ℝ) * (8 * (2 : ℝ) ^ (n - 4))) *
        (96 * (SCALE_S2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4)) =
      (SCALE_S2 : ℝ) * 12 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * (edgeCount G : ℝ) := by
    field_simp
    ring
  have hrhs_simp :
      ((TARGET_NUM : ℝ) / (96 * (SCALE_S2 : ℝ)) +
       (8 * (G_DIRTY : ℝ) * (n : ℝ)) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) +
       (2 * (G_DIRTY : ℝ)) / (3 * (SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
       (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 2)) +
       (D2_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3))) *
        (96 * (SCALE_S2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4)) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) * (TARGET_NUM : ℝ) +
      (G_DIRTY : ℝ) * (4 * ((n : ℝ) - 3) * (192 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (n - 4)) +
                       64 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ (n - 4)) +
      12 * ((n : ℝ) - 3) * ((n : ℝ) - 1) * ((n : ℝ) * (8 * (2 : ℝ) ^ (n - 4))) * (D1_INT : ℝ) +
      24 * ((n : ℝ) * ((n : ℝ) - 1) * (4 * (2 : ℝ) ^ (n - 4))) * ((n : ℝ) - 2) * (D2_INT : ℝ) := by
    field_simp
    ring
  rw [hlhs_simp, hrhs_simp]
  exact hreal2

end TruthMines.Results.HypercubeC10Turan
