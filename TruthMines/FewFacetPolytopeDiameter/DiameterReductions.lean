import TruthMines.FewFacetPolytopeDiameter.FewFacetLinkCertificates
import TruthMines.FewFacetPolytopeDiameter.ChirotopeLinksAndConnectivity

/-!
# Facet-Graph Diameter Reductions and Unconditional Hirsch Bounds for Few-Facet Polytopes

This module formalizes the combinatorial reduction from facet-graph diameter bounds to the absence
of end-disjoint facet geodesics and discharges **both** the vertex-figure link hypothesis and the
facet-ridge connectivity hypothesis on every general-position point configuration in `ℝ^d`:

1. **`bremner_deza_hua_schewe_diameter_reduction`**: In any uniform chirotope `C`, if every pair of
   facets sharing a vertex lies at facet-ridge distance at most `k - 1` (`1 ≤ k`) and `C` admits no
   end-disjoint facet geodesic of length `k`, then every connected pair of facets in `C` lies at
   facet-ridge distance at most `k - 1`.
2. **`few_facet_hirsch_points_le_five` and `klee_walkup_five_step_points_unconditional`
   (Classical `n - d ≤ 5` and `d ≤ 5`, Klee–Walkup 1967 — proved unconditionally in Lean 4)**:
   Combining `chirotopeOfPoints_facet_connected` (barycentric polar simplex-pivot connectivity),
   `exists_generalPosition_link_points` (central-projection link realizability), and
   `no_disjoint_geodesic_few_facets_le_five` (pure-kernel RUP refutations across the entire
   classical triangle `1 ≤ n - d ≤ 5`) proves unconditionally — with **zero** external link or
   connectivity assumptions — that every general-position configuration of `n ≤ d + 5` points in
   `ℝ^d` (`d = m + 1 ≥ 1`) has facet-ridge diameter at most `n - d` (and at most `d` when
   `n = 2d, d ≤ 5`).
3. **Boundary between known literature bounds and open frontiers**:
   - **Known `n - d = 6` (`Δ(6, 12) = 6`)**: Bremner–Schewe (`https://arxiv.org/abs/0809.0915`,
     *Exp. Math.* 20, 2011) proved the Hirsch bound for all `n - d ≤ 6` (including `Δ(6, 12) = 6`,
     `10` canonical `(6, 12, 7)` path types; formalized conditionally on chirotopes in
     `bremner_schewe_six_twelve_conditional`).
   - **Open `Δ(6, 13) = 7` vs. known `Δ(5, 12) = 7`**: Bremner–Deza–Hua–Schewe
     (`https://arxiv.org/abs/0911.4982`, *Optim. Methods Softw.* 28, 2013) settled `Δ(5, 12) = 7`
     and `Δ(4, 12) = 7`, leaving `Δ(6, 13) ∈ {7, 8}` (`486` canonical `(6, 13, 8)` path types) as
     the smallest open Hirsch case and `Δ(7, 14) ∈ {7, 8, 9}` (`20` canonical `(7, 14, 8)` path
     types) as the smallest open `d`-step case. Theorem `six_dim_thirteen_facets_points_reduction`
     discharges connectivity and link projection on `(6, 13)` in Lean 4 so that given `Δ(5, 12) ≤ 7`,
     refuting `(6, 13, 8)` end-disjoint geodesics directly yields `Δ(6, 13) ≤ 7` on realizable
     configurations.
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

namespace UniformChirotope

/-- Concrete facet-ridge walk of length `L` in `C`. -/
def IsFacetWalk {m n L : ℕ} (C : UniformChirotope m n)
    (W : Fin (L + 1) → Finset (Fin n)) : Prop :=
  (∀ i : Fin (L + 1), C.IsFacet (W i)) ∧
    ∀ s : Fin L, (W s.castSucc ∩ W s.succ).card = m

lemma reachWithin_of_isFacetWalk {m n : ℕ} {C : UniformChirotope m n} :
    ∀ {L : ℕ} {W : Fin (L + 1) → Finset (Fin n)},
      C.IsFacetWalk W → C.ReachWithin (W 0) L (W (Fin.last L))
  | 0, _, _ => rfl
  | L + 1, W, ⟨hfac, hadj⟩ => by
      let Wpre : Fin (L + 1) → Finset (Fin n) := fun i => W i.castSucc
      have hpre : C.IsFacetWalk Wpre := ⟨fun i => hfac i.castSucc, fun s => hadj s.castSucc⟩
      have hreach := reachWithin_of_isFacetWalk hpre
      exact Or.inr ⟨Wpre (Fin.last L), hreach, hfac (Fin.last (L + 1)), hadj (Fin.last L)⟩

lemma exists_isFacetWalk_of_reachWithin {m n : ℕ} {C : UniformChirotope m n}
    {F : Finset (Fin n)} (hF : C.IsFacet F) :
    ∀ {L : ℕ} {G : Finset (Fin n)},
      C.ReachWithin F L G →
      ∃ (L' : ℕ), L' ≤ L ∧ ∃ W : Fin (L' + 1) → Finset (Fin n),
        C.IsFacetWalk W ∧ W 0 = F ∧ W (Fin.last L') = G
  | 0, _, rfl =>
      ⟨0, le_refl 0, fun _ => F, ⟨fun _ => hF, fun s => Fin.elim0 s⟩, rfl, rfl⟩
  | L + 1, _, Or.inl h => by
      obtain ⟨L', hle, W, hW, h0, hlast⟩ := exists_isFacetWalk_of_reachWithin hF h
      exact ⟨L', Nat.le_succ_of_le hle, W, hW, h0, hlast⟩
  | L + 1, G, Or.inr ⟨U, hU, hG, hcard⟩ => by
      obtain ⟨L', hle, W, ⟨hWfac, hWadj⟩, h0, hlast⟩ := exists_isFacetWalk_of_reachWithin hF hU
      let W' : Fin (L' + 2) → Finset (Fin n) :=
        fun i => if h : i.val < L' + 1 then W ⟨i.val, h⟩ else G
      refine ⟨L' + 1, Nat.succ_le_succ hle, W', ⟨?_, ?_⟩, ?_, ?_⟩
      · intro i
        dsimp only [W']
        by_cases hi : i.val < L' + 1
        · simp only [hi, ↓reduceDIte]; exact hWfac ⟨i.val, hi⟩
        · simp only [hi, ↓reduceDIte]; exact hG
      · intro s
        dsimp only [W']
        by_cases hs : s.val < L'
        · have h1 : s.castSucc.val < L' + 1 := by simp; omega
          have h2 : s.succ.val < L' + 1 := by simp; omega
          simp only [h1, h2, ↓reduceDIte]
          have he1 : (⟨s.castSucc.val, h1⟩ : Fin (L' + 1)) = (⟨s.val, hs⟩ : Fin L').castSucc :=
            Fin.ext rfl
          have he2 : (⟨s.succ.val, h2⟩ : Fin (L' + 1)) = (⟨s.val, hs⟩ : Fin L').succ :=
            Fin.ext rfl
          rw [he1, he2]
          exact hWadj ⟨s.val, hs⟩
        · have hs_eq : s.val = L' := by omega
          have h1 : s.castSucc.val < L' + 1 := by simp; omega
          have h2 : ¬ (s.succ.val < L' + 1) := by simp; omega
          simp only [h1, h2, ↓reduceDIte]
          have he1 : (⟨s.castSucc.val, h1⟩ : Fin (L' + 1)) = Fin.last L' :=
            Fin.ext (by simp [hs_eq])
          rw [he1, hlast]
          exact hcard
      · dsimp only [W']
        have h0lt : (0 : Fin (L' + 2)).val < L' + 1 := by simp
        simp only [h0lt, ↓reduceDIte]
        exact h0
      · dsimp only [W']
        have hnot : ¬ ((Fin.last (L' + 1)).val < L' + 1) := by simp
        simp only [hnot, ↓reduceDIte]

end UniformChirotope

/-- **Bremner–Deza–Hua–Schewe Common-Vertex / Geodesic Diameter Reduction**:
If every pair of facets of `C` sharing a vertex has facet-ridge distance at most `k - 1` (`1 ≤ k`)
and `C` admits no end-disjoint facet geodesic of length `k`, then every pair of facets connected by
any facet-ridge walk of arbitrary length `L` has distance at most `k - 1`. -/
theorem bremner_deza_hua_schewe_diameter_reduction {m n k : ℕ} (hk : 1 ≤ k)
    (C : UniformChirotope m n)
    (hshare : ∀ F G : Finset (Fin n),
      C.IsFacet F → C.IsFacet G → (F ∩ G).Nonempty → C.ReachWithin F (k - 1) G)
    (hnodisj : ∀ P : Fin (k + 1) → Finset (Fin n), ¬ C.IsDisjointFacetGeodesic P)
    {F : Finset (Fin n)} (hF : C.IsFacet F) :
    ∀ (L : ℕ) {G : Finset (Fin n)}, C.ReachWithin F L G → C.ReachWithin F (k - 1) G := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro G hFG
      by_cases hle : L ≤ k - 1
      · exact C.reachWithin_mono hle hFG
      · have hkL : k ≤ L := by omega
        obtain ⟨L', hL'L, W, hW, hW0, hWlast⟩ := C.exists_isFacetWalk_of_reachWithin hF hFG
        rcases Nat.lt_or_eq_of_le hL'L with hlt | rfl
        · have hreach' : C.ReachWithin F L' G := by
            have h := C.reachWithin_of_isFacetWalk hW
            rwa [hW0, hWlast] at h
          exact ih L' hlt hreach'
        · let P : Fin (k + 1) → Finset (Fin n) := fun i => W ⟨i.val, by omega⟩
          let Suf : Fin (L' - k + 1) → Finset (Fin n) := fun j => W ⟨k + j.val, by omega⟩
          have hSuf_walk : C.IsFacetWalk Suf := by
            refine ⟨fun j => hW.1 ⟨k + j.val, by omega⟩, fun s => ?_⟩
            dsimp only [Suf]
            have h1 : (⟨k + s.castSucc.val, by omega⟩ : Fin (L' + 1)) =
                (⟨k + s.val, by omega⟩ : Fin L').castSucc := Fin.ext rfl
            have h2 : (⟨k + s.succ.val, by omega⟩ : Fin (L' + 1)) =
                (⟨k + s.val, by omega⟩ : Fin L').succ := Fin.ext (by simp; omega)
            rw [h1, h2]
            exact hW.2 ⟨k + s.val, by omega⟩
          have hsuf_reach : C.ReachWithin (P (Fin.last k)) (L' - k) G := by
            have h := C.reachWithin_of_isFacetWalk hSuf_walk
            have h0s : Suf 0 = P (Fin.last k) := rfl
            have hls : Suf (Fin.last (L' - k)) = G := by
              rw [← hWlast]; dsimp only [Suf]; congr 1; exact Fin.ext (by simp; omega)
            rwa [h0s, hls] at h
          by_cases hshort : C.ReachWithin (P 0) (k - 1) (P (Fin.last k))
          · have hP0 : P 0 = F := hW0
            rw [hP0] at hshort
            have hcomb := C.reachWithin_trans hshort hsuf_reach
            have hlen_lt : (k - 1) + (L' - k) < L' := by omega
            exact ih ((k - 1) + (L' - k)) hlen_lt hcomb
          · have hdisj : Disjoint (P 0) (P (Fin.last k)) := by
              rw [Finset.disjoint_iff_inter_eq_empty]
              by_contra hne
              have hnonemp : (P 0 ∩ P (Fin.last k)).Nonempty :=
                Finset.nonempty_iff_ne_empty.mpr hne
              exact hshort (hshare (P 0) (P (Fin.last k))
                (hW.1 ⟨0, by omega⟩) (hW.1 ⟨k, by omega⟩) hnonemp)
            have hgeo : C.IsDisjointFacetGeodesic P := {
              isFacet := fun i => hW.1 ⟨i.val, by omega⟩
              adj_ridge := fun s => hW.2 ⟨s.val, by omega⟩
              shortest := fun _ => hshort
              disjoint_ends := hdisj }
            exact False.elim (hnodisj P hgeo)

/-- **Unconditional Realizable Few-Facet Hirsch Theorem (`n - d ≤ 5`, all dimensions `d ≥ 1`)**:
For every dimension `d = m + 1 ≥ 1`, every point count `n ≤ d + 5`, every general-position point
configuration `p : Fin n → (Fin (m + 1) → ℝ)`, and **every** pair of facets `F, G` of
`chirotopeOfPoints hgp`, `G` is reachable from `F` in at most `n - d` facet-ridge pivots. Both
vertex-sharing link reduction and facet-ridge connectivity are discharged unconditionally. -/
theorem few_facet_hirsch_points_le_five {m : ℕ} :
    ∀ {n : ℕ}, n ≤ (m + 1) + 5 →
      ∀ {p : Fin n → Fin (m + 1) → ℝ} (hgp : InGeneralPosition p)
        {F G : Finset (Fin n)},
        (chirotopeOfPoints hgp).IsFacet F →
        (chirotopeOfPoints hgp).IsFacet G →
        (chirotopeOfPoints hgp).ReachWithin F (n - (m + 1)) G := by
  induction m with
  | zero =>
      intro n _ p hgp F G hF hG
      exact (chirotopeOfPoints hgp).dim_one_reachWithin hF hG
  | succ m ih =>
      intro n hhi p hgp F G hF hG
      by_cases hle : n ≤ (m + 1) + 1
      · exact (chirotopeOfPoints hgp).reachWithin_of_le hle hF hG (n - (m + 2))
      · rcases n with _ | n'
        · omega
        · have hn' : m + 2 ≤ n' := by omega
          have hhi' : n' ≤ (m + 1) + 5 := by omega
          let C := chirotopeOfPoints hgp
          obtain ⟨L, hFLG⟩ := chirotopeOfPoints_facet_connected hgp hF hG
          have hshare : ∀ F' G' : Finset (Fin (n' + 1)),
              C.IsFacet F' → C.IsFacet G' → (F' ∩ G').Nonempty →
              C.ReachWithin F' (((n' + 1) - (m + 1)) - 1) G' := by
            intro F' G' hF' hG' ⟨v, hv⟩
            have hvF' : v ∈ F' := (Finset.mem_inter.mp hv).1
            have hvG' : v ∈ G' := (Finset.mem_inter.mp hv).2
            obtain ⟨p', hgp', hfac_eq, hreach_eq⟩ :=
              exists_generalPosition_link_points hgp hn' v hF' hvF'
            let F₀ := UniformChirotope.projLinkSet v F'
            let G₀ := UniformChirotope.projLinkSet v G'
            have hF₀_lift : UniformChirotope.liftLinkSet v F₀ = F' :=
              UniformChirotope.liftLinkSet_projLinkSet hvF'
            have hG₀_lift : UniformChirotope.liftLinkSet v G₀ = G' :=
              UniformChirotope.liftLinkSet_projLinkSet hvG'
            have hF₀_c : (C.contract v).IsFacet F₀ := by
              rw [C.isFacet_contract_iff, hF₀_lift]; exact hF'
            have hG₀_c : (C.contract v).IsFacet G₀ := by
              rw [C.isFacet_contract_iff, hG₀_lift]; exact hG'
            have hlink : (chirotopeOfPoints hgp').ReachWithin F₀ (n' - (m + 1)) G₀ :=
              ih hhi' hgp' ((hfac_eq F₀).mp hF₀_c) ((hfac_eq G₀).mp hG₀_c)
            have hc_reach : (C.contract v).ReachWithin F₀ (n' - (m + 1)) G₀ :=
              (hreach_eq F₀ G₀ (n' - (m + 1))).mpr hlink
            have hlift := UniformChirotope.reachWithin_liftLinkSet v hc_reach
            rw [hF₀_lift, hG₀_lift] at hlift
            have hlen_eq : ((n' + 1) - (m + 1)) - 1 = n' - (m + 1) := by omega
            rwa [hlen_eq]
          have hnodisj : ∀ P : Fin ((n' + 1) - (m + 1) + 1) → Finset (Fin (n' + 1)),
              ¬ C.IsDisjointFacetGeodesic P :=
            no_disjoint_geodesic_few_facets_le_five (m := m + 1) (n := n' + 1)
              (by omega) (by omega) C
          have hred := bremner_deza_hua_schewe_diameter_reduction
            (k := (n' + 1) - (m + 1)) (by omega) C hshare hnodisj hF L hFLG
          have hgoal_eq : ((n' + 1) - (m + 1)) - 1 = (n' + 1) - (m + 2) := by omega
          rwa [← hgoal_eq]

/-- **Unconditional Realizable Klee–Walkup `d`-Step Theorem (`d ≤ 5`, Klee–Walkup 1967)**:
For every dimension `d = m + 1 ≤ 5` (`m ≤ 4`), every general-position configuration of `2d` points
in `ℝ^d`, and **every** pair of facets `F, G` of `chirotopeOfPoints hgp`, `G` is reachable from `F`
in at most `d = m + 1` facet-ridge pivots (with zero link or connectivity assumptions). -/
theorem klee_walkup_five_step_points_unconditional {m : ℕ} (hm : m ≤ 4)
    {p : Fin (2 * (m + 1)) → Fin (m + 1) → ℝ} (hgp : InGeneralPosition p)
    {F G : Finset (Fin (2 * (m + 1)))}
    (hF : (chirotopeOfPoints hgp).IsFacet F)
    (hG : (chirotopeOfPoints hgp).IsFacet G) :
    (chirotopeOfPoints hgp).ReachWithin F (m + 1) G := by
  have h := few_facet_hirsch_points_le_five (n := 2 * (m + 1)) (by omega) hgp hF hG
  have hsub : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  rwa [hsub] at h

/-- **Abstract Uniform-Chirotope `d`-Step Reduction (`d ≤ 5`)**: on a general (not necessarily
realizable) uniform chirotope `C : UniformChirotope m (2 * (m + 1))` (`m ≤ 4`), assuming the
vertex-sharing link bound `≤ m + 1` bounds every connected facet pair by `m + 1`. -/
theorem five_step_diameter_bound {m : ℕ} (hm : m ≤ 4)
    (C : UniformChirotope m (2 * (m + 1)))
    (hshare : ∀ F G : Finset (Fin (2 * (m + 1))),
      C.IsFacet F → C.IsFacet G → (F ∩ G).Nonempty → C.ReachWithin F (m + 1) G)
    {F G : Finset (Fin (2 * (m + 1)))} (hF : C.IsFacet F) {L : ℕ}
    (hFG : C.ReachWithin F L G) :
    C.ReachWithin F (m + 1) G :=
  bremner_deza_hua_schewe_diameter_reduction (k := m + 2) (by omega) C hshare
    (klee_walkup_d_step_no_disjoint_geodesic hm C) hF L hFG

/-- **Conditional Chirotope Reduction for the Known `(6, 12)` Six-Step Theorem
(Bremner–Schewe 2011, `https://arxiv.org/abs/0809.0915`, `10` canonical path types)**:
given kernel-verified RUP certificates `verifyAllPathRefutations 5 12 7 certs = true`, every
`C : UniformChirotope 5 12` satisfying the `(5, 11)` vertex-link bound (`≤ 6`) has connected
facet-ridge distances at most `6`. -/
theorem bremner_schewe_six_twelve_conditional
    {certs : List (List ClauseRule × List (Clause × List ℕ))}
    (hcerts : verifyAllPathRefutations 5 12 7 certs = true)
    (C : UniformChirotope 5 12)
    (hshare : ∀ F G : Finset (Fin 12),
      C.IsFacet F → C.IsFacet G → (F ∩ G).Nonempty → C.ReachWithin F 6 G)
    {F G : Finset (Fin 12)} (hF : C.IsFacet F) {L : ℕ}
    (hFG : C.ReachWithin F L G) :
    C.ReachWithin F 6 G :=
  bremner_deza_hua_schewe_diameter_reduction (k := 7) (by omega) C hshare
    (no_disjoint_geodesic_of_all_types_refuted (by omega) hcerts C) hF L hFG

/-- **Realizable Reduction for the Open `(6, 13)` Hirsch Frontier (`Δ(6, 13) ≤ 7`)**:
Discharges both facet-ridge connectivity and `(6, 13) → (5, 12)` link projection on general-position
point sets in `ℝ^6`: given the `(5, 12)` diameter bound `≤ 7` (settled in the literature by
Bremner–Deza–Hua–Schewe 2013, `https://arxiv.org/abs/0911.4982`) and exclusion of end-disjoint
`(6, 13, 8)` facet geodesics, **every** general-position configuration of `13` points in `ℝ^6` has
facet-ridge diameter at most `7`. -/
theorem six_dim_thirteen_facets_points_reduction
    (hlink_five_twelve : ∀ {p' : Fin 12 → Fin 5 → ℝ} (hgp' : InGeneralPosition p')
      {F₀ G₀ : Finset (Fin 12)},
      (chirotopeOfPoints hgp').IsFacet F₀ →
      (chirotopeOfPoints hgp').IsFacet G₀ →
      (chirotopeOfPoints hgp').ReachWithin F₀ 7 G₀)
    (hnodisj_six_thirteen : ∀ {p : Fin 13 → Fin 6 → ℝ} (hgp : InGeneralPosition p)
      (P : Fin 9 → Finset (Fin 13)),
      ¬ (chirotopeOfPoints hgp).IsDisjointFacetGeodesic P)
    {p : Fin 13 → Fin 6 → ℝ} (hgp : InGeneralPosition p)
    {F G : Finset (Fin 13)}
    (hF : (chirotopeOfPoints hgp).IsFacet F)
    (hG : (chirotopeOfPoints hgp).IsFacet G) :
    (chirotopeOfPoints hgp).ReachWithin F 7 G := by
  let C := chirotopeOfPoints hgp
  obtain ⟨L, hFLG⟩ := chirotopeOfPoints_facet_connected hgp hF hG
  have hshare : ∀ F' G' : Finset (Fin 13),
      C.IsFacet F' → C.IsFacet G' → (F' ∩ G').Nonempty → C.ReachWithin F' 7 G' := by
    intro F' G' hF' hG' ⟨v, hv⟩
    have hvF' : v ∈ F' := (Finset.mem_inter.mp hv).1
    have hvG' : v ∈ G' := (Finset.mem_inter.mp hv).2
    obtain ⟨p', hgp', hfac_eq, hreach_eq⟩ :=
      exists_generalPosition_link_points (m := 4) (n := 12) hgp (by omega) v hF' hvF'
    let F₀ := UniformChirotope.projLinkSet v F'
    let G₀ := UniformChirotope.projLinkSet v G'
    have hF₀_lift : UniformChirotope.liftLinkSet v F₀ = F' :=
      UniformChirotope.liftLinkSet_projLinkSet hvF'
    have hG₀_lift : UniformChirotope.liftLinkSet v G₀ = G' :=
      UniformChirotope.liftLinkSet_projLinkSet hvG'
    have hF₀_c : (C.contract v).IsFacet F₀ := by
      rw [C.isFacet_contract_iff, hF₀_lift]; exact hF'
    have hG₀_c : (C.contract v).IsFacet G₀ := by
      rw [C.isFacet_contract_iff, hG₀_lift]; exact hG'
    have hlink := hlink_five_twelve hgp' ((hfac_eq F₀).mp hF₀_c) ((hfac_eq G₀).mp hG₀_c)
    have hc_reach : (C.contract v).ReachWithin F₀ 7 G₀ := (hreach_eq F₀ G₀ 7).mpr hlink
    have hlift := UniformChirotope.reachWithin_liftLinkSet v hc_reach
    rwa [hF₀_lift, hG₀_lift] at hlift
  exact bremner_deza_hua_schewe_diameter_reduction (k := 8) (by omega) C hshare
    (hnodisj_six_thirteen hgp) hF L hFLG

/-- **Conditional Chirotope Reduction for the Open `d`-Step Frontier `Δ(7, 14) ≤ 7` (`20` canonical
path types)**: given kernel-verified RUP certificates `verifyAllPathRefutations 6 14 8 certs = true`,
every `C : UniformChirotope 6 14` satisfying the `(6, 13)` vertex-link bound (`≤ 7`) has connected
facet-ridge distances at most `7`. -/
theorem seven_step_fourteen_facets_conditional
    {certs : List (List ClauseRule × List (Clause × List ℕ))}
    (hcerts : verifyAllPathRefutations 6 14 8 certs = true)
    (C : UniformChirotope 6 14)
    (hshare : ∀ F G : Finset (Fin 14),
      C.IsFacet F → C.IsFacet G → (F ∩ G).Nonempty → C.ReachWithin F 7 G)
    {F G : Finset (Fin 14)} (hF : C.IsFacet F) {L : ℕ}
    (hFG : C.ReachWithin F L G) :
    C.ReachWithin F 7 G :=
  bremner_deza_hua_schewe_diameter_reduction (k := 8) (by omega) C hshare
    (no_disjoint_geodesic_of_all_types_refuted (by omega) hcerts C) hF L hFG

end TruthMines.FewFacetPolytopeDiameter
