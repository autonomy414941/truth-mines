module

public import TruthMines.Results.PlanarUnitDistanceFractionalBound.SmallOrderLowCert
public import TruthMines.Results.PlanarUnitDistanceFractionalBound.Order10LowDegCert
public import TruthMines.Results.PlanarUnitDistanceFractionalBound.Order10HighDegCert
public import TruthMines.Results.PlanarUnitDistanceFractionalBound.Order11Deg4SingleEdgeCert
public import TruthMines.Results.PlanarUnitDistanceFractionalBound.Order11Deg5SynthesisCert
public import TruthMines.Results.PlanarUnitDistanceFractionalBound.Order11Deg6Slice2Cert
public import TruthMines.Results.PlanarUnitDistanceFractionalBound.Order11HighDegCert


/-!
# Fractional Chromatic Number Bound `χ_f(G) ≤ 7 / 2` for Planar Unit-Distance Graphs of Order `≤ 11`

This module combines:
- degree-`≤ 2` inductive vertex deletion (`hasSevenTwoColoring_of_degree_le_two`),
- handshaking exclusion of odd-order `3`-regular graphs (`not_three_regular_bounds_of_odd`),
- maximum-degree star relabeling onto `Fin (n + 1)` (`exists_max_degree_star_equiv`), and
- pure-kernel (`Eq.refl true`, zero `native_decide`) `(7 : 2)`-colorability certificates for all
  remaining star-normalized configurations on `4 ≤ |V| ≤ 11` vertices,

to prove that every planar unit-distance graph in `ℝ × ℝ` on at most `11` vertices admits a
`(7 : 2)`-coloring and therefore a fractional coloring of total weight `7 / 2`. Consequently, the
minimum order `n*` of a planar unit-distance graph with `χ_f(G) > 7 / 2` satisfies `n* ≥ 12`
(improving the prior machine-checked bound `n* ≥ 10`, i.e. `|V| ≤ 9`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PlanarUnitDistanceFractionalBound

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    Fintype.card {v : V // v ≠ v₀} = Fintype.card V - 1 := by
  have hEq : Fintype.card {v : V // v ≠ v₀} = (Finset.univ.erase v₀).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x => ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩,
      fun y => ⟨y.val, (Finset.mem_erase.mp y.property).1⟩, ?_, ?_⟩
    · intro x; rfl
    · intro y; rfl
  rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]

private theorem starValidUDG_colorable_le_11 {n d : ℕ}
    (hn3 : 3 ≤ n) (hn10 : n ≤ 10) (hd3 : 3 ≤ d) (hdn : d ≤ n)
    (hodd3 : ¬ (d = 3 ∧ (n + 1) % 2 = 1))
    {G : SimpleGraph (Fin (n + 1))} (hG : StarValidUDG n d G) :
    ∃ col : Fin (n + 1) → Finset (Fin 7), HasSevenTwoColoring G col := by
  have hn_cases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- n = 3 (|V| = 4): d = 3
    have hd : d = 3 := by omega
    subst hd; exact starValidUDG_ord4_deg3_colorable hG
  · -- n = 4 (|V| = 5): d = 4 (d = 3 excluded by odd parity)
    have hd : d = 4 := by omega
    subst hd; exact starValidUDG_ord5_deg4_colorable hG
  · -- n = 5 (|V| = 6): d ∈ {3, 4, 5}
    have hd : d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases hd with rfl | rfl | rfl
    · exact starValidUDG_ord6_deg3_colorable hG
    · exact starValidUDG_ord6_deg4_colorable hG
    · exact starValidUDG_ord6_deg5_colorable hG
  · -- n = 6 (|V| = 7): d ∈ {4, 5, 6}
    have hd : d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases hd with rfl | rfl | rfl
    · exact starValidUDG_ord7_deg4_colorable hG
    · exact starValidUDG_ord7_deg5_colorable hG
    · exact starValidUDG_ord7_deg6_colorable hG
  · -- n = 7 (|V| = 8): d ∈ {3, 4, 5, 6, 7}
    have hd : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact starValidUDG_ord8_deg3_colorable hG
    · exact starValidUDG_ord8_deg4_colorable hG
    · exact starValidUDG_ord8_deg5_colorable hG
    · exact starValidUDG_ord8_deg6_colorable hG
    · exact starValidUDG_ord8_deg7_colorable hG
  · -- n = 8 (|V| = 9): d ∈ {4, 5, 6, 7, 8}
    have hd : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact starValidUDG_ord9_deg4_colorable hG
    · exact starValidUDG_ord9_deg5_colorable hG
    · exact starValidUDG_ord9_deg6_colorable hG
    · exact starValidUDG_ord9_deg7_colorable hG
    · exact starValidUDG_ord9_deg8_colorable hG
  · -- n = 9 (|V| = 10): d ∈ {3, 4, 5, 6, 7, 8, 9}
    have hd : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact starValidUDG_ord10_deg3_colorable hG
    · exact starValidUDG_ord10_deg4_colorable hG
    · exact starValidUDG_ord10_deg5_colorable hG
    · exact starValidUDG_ord10_deg6_colorable hG
    · exact starValidUDG_ord10_deg7_colorable hG
    · exact starValidUDG_ord10_deg8_colorable hG
    · exact starValidUDG_ord10_deg9_colorable hG
  · -- n = 10 (|V| = 11): d ∈ {4, 5, 6, 7, 8, 9, 10}
    have hd : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact starValidUDG_ord11_deg4_colorable hG
    · exact starValidUDG_ord11_deg5_colorable hG
    · exact starValidUDG_ord11_deg6_colorable hG
    · exact starValidUDG_ord11_deg7_colorable hG
    · exact starValidUDG_ord11_deg8_colorable hG
    · exact starValidUDG_ord11_deg9_colorable hG
    · exact starValidUDG_ord11_deg10_colorable hG

private theorem planar_udg_hasSevenTwoColoring_of_card_eq :
    ∀ (m : ℕ), m ≤ 11 →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (pts : V → ℝ × ℝ),
        IsUnitDistanceEmbedding G pts → Fintype.card V = m →
        ∃ col : V → Finset (Fin 7), HasSevenTwoColoring G col := by
  intro m
  refine Nat.strongRecOn m ?_
  intro m ih hm_le V _ G pts hUDG hcard
  by_cases hm3 : m ≤ 3
  · exact hasSevenTwoColoring_of_card_le_three G (by omega)
  · have : DecidableEq V := Classical.decEq V
    have : DecidableRel G.Adj := Classical.decRel G.Adj
    by_cases hlow : ∃ v₀ : V, G.degree v₀ ≤ 2
    · rcases hlow with ⟨v₀, hv₀⟩
      let G' : SimpleGraph {v : V // v ≠ v₀} := G.induce {v | v ≠ v₀}
      have hUDG' : IsUnitDistanceEmbedding G' (fun u => pts u.val) :=
        ⟨fun _ _ h => Subtype.ext (hUDG.1 h), fun {_ _} hadj => hUDG.2 hadj⟩
      have hcard' : Fintype.card {v : V // v ≠ v₀} = m - 1 := by
        rw [card_subtype_ne v₀, hcard]
      rcases ih (m - 1) (by omega) (by omega) G' (fun u => pts u.val) hUDG' hcard' with
        ⟨col', hcol'⟩
      exact hasSevenTwoColoring_of_degree_le_two G v₀ hv₀ hcol'
    · have hmin : ∀ v : V, 3 ≤ G.degree v := by
        intro v; by_contra hlt; exact hlow ⟨v, by omega⟩
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rcases exists_max_degree_star_equiv G hcard with ⟨e, d, hd_le, hmax_e, hd0, hstar⟩
      have hd3 : 3 ≤ d := by
        have := hmin (e 0); omega
      have hodd3 : ¬ (d = 3 ∧ (n + 1) % 2 = 1) := by
        rintro ⟨rfl, hodd⟩
        have hmax3 : ∀ v : V, G.degree v ≤ 3 := fun v => by
          rw [← e.apply_symm_apply v]
          exact hmax_e (e.symm v)
        exact not_three_regular_bounds_of_odd G (by omega) hmin hmax3
      let H : SimpleGraph (Fin (n + 1)) := G.comap e
      have : DecidableRel H.Adj := Classical.decRel H.Adj
      have hdeg_H : ∀ i : Fin (n + 1), H.degree i = G.degree (e i) := by
        intro i
        simp only [SimpleGraph.degree]
        have himg : (H.neighborFinset i).image e = G.neighborFinset (e i) := by
          ext y
          simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy; exact ⟨e.symm y, by simpa [H] using hy, e.apply_symm_apply y⟩
        rw [← himg, Finset.card_image_of_injective _ e.injective]
      have hH_valid : StarValidUDG n d H :=
        starValidUDG_of_decidable H
          ⟨fun i => pts (e i), hUDG.comap_equiv e (fun {_ _} h => h)⟩
          (fun i => by rw [hdeg_H]; exact hmin (e i))
          (fun i => by rw [hdeg_H]; exact hmax_e i)
          hstar
      rcases starValidUDG_colorable_le_11 (by omega) (by omega) hd3 hd_le hodd3 hH_valid with
        ⟨colH, hcolH⟩
      exact ⟨fun v => colH (e.symm v),
        hcolH.comap_equiv e.symm (fun {u v} hadj => by
          change G.Adj (e (e.symm u)) (e (e.symm v))
          rw [e.apply_symm_apply, e.apply_symm_apply]
          exact hadj)⟩

/-- **Main `(7 : 2)`-Colorability Theorem (`|V| ≤ 11`)**:
Every planar unit-distance graph in `ℝ × ℝ` on at most `11` vertices admits a `(7 : 2)`-coloring
(an assignment of `2`-element subsets of `Fin 7` with disjoint color pairs on adjacent vertices). -/
theorem planar_udg_hasSevenTwoColoring_of_card_le_11_proof
    {V : Type*} [Fintype V] (G : SimpleGraph V) (pts : V → ℝ × ℝ)
    (hUDG : IsUnitDistanceEmbedding G pts) (hcard : Fintype.card V ≤ 11) :
    ∃ col : V → Finset (Fin 7), HasSevenTwoColoring G col :=
  planar_udg_hasSevenTwoColoring_of_card_eq (Fintype.card V) hcard G pts hUDG rfl

/-- **Main Fractional Chromatic Bound (`|V| ≤ 11`, `n* ≥ 12`)**:
Every planar unit-distance graph in `ℝ × ℝ` on at most `11` vertices admits a valid fractional
coloring of total weight `7 / 2`. Consequently, any planar unit-distance graph with fractional
chromatic number strictly exceeding `7 / 2` must have at least `12` vertices (`n* ≥ 12`). -/
theorem planar_udg_chi_f_le_seven_halves_of_card_le_11_proof
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pts : V → ℝ × ℝ)
    (hUDG : IsUnitDistanceEmbedding G pts) (hcard : Fintype.card V ≤ 11) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 := by
  rcases planar_udg_hasSevenTwoColoring_of_card_le_11_proof G pts hUDG hcard with ⟨col, hcol⟩
  exact exists_fractionalColoring_seven_halves_of_hasSevenTwoColoring col hcol

/-- Induced planar unit-distance graph specialization of
`planar_udg_chi_f_le_seven_halves_of_card_le_11`. -/
theorem induced_planar_udg_chi_f_le_seven_halves_of_card_le_11_proof
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (pts : V → ℝ × ℝ)
    (hUDG : IsInducedUnitDistanceEmbedding G pts) (hcard : Fintype.card V ≤ 11) :
    ∃ fc : FractionalColoring G, fc.totalWeight = 7 / 2 :=
  planar_udg_chi_f_le_seven_halves_of_card_le_11_proof G pts hUDG.toUnitDistanceEmbedding hcard

end TruthMines.Results.PlanarUnitDistanceFractionalBound
