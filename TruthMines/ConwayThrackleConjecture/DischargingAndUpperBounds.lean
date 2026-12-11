import TruthMines.ConwayThrackleConjecture.Defs

/-!
# Discharging and Topological Upper Bounds for Thrackles

This module formalizes the topological upper-bound machinery for Conway's thrackle conjecture:
1. `cairns_nikolayevsky_three_halves_bound`: Cairns–Nikolayevsky (2000) bound
   `2 * m ≤ 3 * (n - chi)` when all faces have degree at least `6`.
2. `decagon_at_most_six_covered`: Simon's Lemma 6 (`arXiv:2610.31589v2`), proving that on any
   10-cycle with no three consecutive covered edges, at most `6` edges are covered.
3. `simon_discharging_core_bound`: Simon's Lemma 4 (`arXiv:2610.31589v2`), proving
   `3 * m ≤ 4 * (n - chi)` (and `3 * m ≤ 4 * (n - 1)` when `1 ≤ chi`) via scaled
   face discharging (`3 * d(F)` initial charge, `+1` across each hexagonal boundary edge).
4. `simon_leaf_restoration` and `simon_disconnected_bound`: Simon's Section 4 reduction from
   2-cores and across disconnected components, yielding `m ≤ ⌊4(n - 1)/3⌋` for all `n ≥ 4`.
-/

namespace TruthMines.ConwayThrackleConjecture

section CairnsNikolayevsky

/-- **Cairns–Nikolayevsky (2000) Three-Halves Bound**:
for any cellular map whose faces all have degree at least `6`, `2 * m ≤ 3 * (n - chi)`. -/
theorem cairns_nikolayevsky_three_halves_bound (M : CellularMap)
    (hdeg : ∀ i : Fin M.numFaces, 6 ≤ M.faceDeg i) :
    2 * (M.numEdges : ℤ) ≤ 3 * ((M.numVertices : ℤ) - M.chi) := by
  have hsum : 6 * M.numFaces ≤ ∑ i : Fin M.numFaces, M.faceDeg i := by
    calc
      6 * M.numFaces = ∑ _i : Fin M.numFaces, 6 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin M.numFaces, M.faceDeg i := Finset.sum_le_sum fun i _ => hdeg i
  have hhand : 3 * M.numFaces ≤ M.numEdges := by
    have := M.handshaking
    omega
  have heuler := M.euler_formula
  omega

end CairnsNikolayevsky

section SimonDischarging

/-- **Simon's Lemma 6 (Decagonal Triple-Covering Bound, arXiv:2610.31589v2)**:
if no three cyclically consecutive edges of a 10-cycle are all covered, then at most `6`
edges are covered (`3 * c ≤ 20`, so `c ≤ 6`). -/
theorem decagon_at_most_six_covered (covered : Fin 10 → Bool)
    (hno : ∀ i : Fin 10, ¬ (covered i = true ∧ covered (i + 1) = true ∧ covered (i + 2) = true)) :
    (Finset.univ.filter fun i : Fin 10 => covered i = true).card ≤ 6 := by
  let w : Fin 10 → ℕ := fun i => if covered i = true then 1 else 0
  have htriple : ∀ i : Fin 10, w i + w (i + 1) + w (i + 2) ≤ 2 := by
    intro i
    have hi := hno i
    dsimp [w]
    cases h0 : covered i <;> cases h1 : covered (i + 1) <;> cases h2 : covered (i + 2) <;>
      simp_all
  have hsum_triples :
      (∑ i : Fin 10, (w i + w (i + 1) + w (i + 2))) ≤ 20 := by
    calc
      (∑ i : Fin 10, (w i + w (i + 1) + w (i + 2))) ≤ ∑ _i : Fin 10, 2 :=
        Finset.sum_le_sum fun i _ => htriple i
      _ = 20 := by simp
  have hshift1 : (∑ i : Fin 10, w (i + 1)) = ∑ i : Fin 10, w i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 10)) w
  have hshift2 : (∑ i : Fin 10, w (i + 2)) = ∑ i : Fin 10, w i :=
    Equiv.sum_comp (Equiv.addRight (2 : Fin 10)) w
  have hsplit : (∑ i : Fin 10, (w i + w (i + 1) + w (i + 2))) = 3 * ∑ i : Fin 10, w i := by
    simp only [Finset.sum_add_distrib, hshift1, hshift2]
    ring
  have hcard : (Finset.univ.filter fun i : Fin 10 => covered i = true).card =
      ∑ i : Fin 10, w i := by
    rw [Finset.card_filter]
  omega

/-- Per-face discharging inequality (scaled by 3): every face retains final charge at least `24`. -/
lemma face_final_charge_ge_twenty_four (M : CellularMap)
    (H : ThrackleDischargingHypotheses M) (i : Fin M.numFaces) :
    24 + H.hexCount i ≤ 3 * M.faceDeg i + (if M.faceDeg i = 6 then 6 else 0) := by
  have heven := H.face_deg_even i
  have hge6 := H.face_deg_ge_six i
  by_cases h6 : M.faceDeg i = 6
  · have hh := H.hex_receives_all i h6
    simp [h6, hh]
  · by_cases h8 : M.faceDeg i = 8
    · have ho := H.oct_no_hex_neighbor i h8
      simp [h8, ho]
    · by_cases h10 : M.faceDeg i = 10
      · have hd := H.dec_at_most_six_hex i h10
        simp [h10]
        omega
      · have hge12 : 12 ≤ M.faceDeg i := by
          rcases heven with ⟨k, hk⟩
          omega
        have hgen := H.general_bounded_by_deg i
        simp [h6]
        omega

/-- **Simon's Core Discharging Bound (Lemma 4, arXiv:2610.31589v2)**:
under the local thrackle discharging hypotheses, `4 * f ≤ m` and hence `3 * m ≤ 4 * (n - chi)`. -/
theorem simon_discharging_core_bound (M : CellularMap)
    (H : ThrackleDischargingHypotheses M) :
    3 * (M.numEdges : ℤ) ≤ 4 * ((M.numVertices : ℤ) - M.chi) := by
  have hface_sum :
      (∑ i : Fin M.numFaces, (24 + H.hexCount i)) ≤
        ∑ i : Fin M.numFaces, (3 * M.faceDeg i + (if M.faceDeg i = 6 then 6 else 0)) :=
    Finset.sum_le_sum fun i _ => face_final_charge_ge_twenty_four M H i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum] at hface_sum
  have hcons := H.charge_conservation
  have hhand := M.handshaking
  have h4f : 4 * M.numFaces ≤ M.numEdges := by omega
  have heuler := M.euler_formula
  omega

/-- When `1 ≤ chi` (covering both plane `chi = 2` and projective-plane `chi = 1`),
Simon's discharging bound gives `3 * m ≤ 4 * (n - 1)` and `m ≤ (4 * (n - 1)) / 3`. -/
theorem simon_discharging_chi_ge_one (M : CellularMap)
    (H : ThrackleDischargingHypotheses M) (hchi : 1 ≤ M.chi) :
    (M.numEdges : ℤ) ≤ 4 * ((M.numVertices : ℤ) - 1) / 3 := by
  have hcore := simon_discharging_core_bound M H
  omega

end SimonDischarging

section LeavesAndComponents

/-- **Leaf Restoration (Simon, Section 4)**:
if a 2-core on `h ≥ 4` vertices satisfies `3 * e ≤ 4 * (h - 1)` and we attach `n - h` leaves
to obtain `n` vertices and `m = e + (n - h)` edges, then `3 * m ≤ 4 * (n - 1)`. -/
theorem simon_leaf_restoration {n m h e : ℕ} (hh : 4 ≤ h) (hle : h ≤ n)
    (hm : m = e + (n - h)) (hcore : 3 * e ≤ 4 * (h - 1)) :
    3 * m ≤ 4 * (n - 1) := by
  omega

/-- Small-component base case: any simple graph component on `n ∈ {1, 2, 3}` vertices
satisfies `3 * m ≤ 4 * n - 3`. -/
theorem small_component_slack {n m : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3)
    (hm : 2 * m ≤ n * (n - 1)) :
    3 * m ≤ 4 * n - 3 := by
  interval_cases n <;> omega

/-- **Disconnected Component Aggregation (Simon, Section 4)**:
if a graph decomposes into `r ≥ 2` components `(n_i, m_i)` each satisfying `3 * m_i ≤ 4 * n_i - 3`
(which holds for every connected thrackleable component, since `n_i ≤ 3` gives `3 * m_i ≤ 4 * n_i - 3`
and `n_i ≥ 4` gives `3 * m_i ≤ 4 * (n_i - 1) ≤ 4 * n_i - 3`), then the whole graph satisfies
`3 * (∑ m_i) ≤ 4 * ((∑ n_i) - 1)`. -/
theorem simon_disconnected_bound {ι : Type*} (s : Finset ι) (hs : 2 ≤ s.card)
    (n m : ι → ℕ) (hcomp : ∀ i ∈ s, 3 * m i ≤ 4 * n i - 3) (hn_pos : ∀ i ∈ s, 1 ≤ n i) :
    3 * (∑ i ∈ s, m i) ≤ 4 * ((∑ i ∈ s, n i) - 1) := by
  have hsum : ∑ i ∈ s, (3 * m i + 3) ≤ ∑ i ∈ s, 4 * n i := by
    apply Finset.sum_le_sum
    intro i hi
    have hc := hcomp i hi
    have hp := hn_pos i hi
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum
  have hnsum : s.card ≤ ∑ i ∈ s, n i := by
    calc
      s.card = ∑ _i ∈ s, 1 := by simp
      _ ≤ ∑ i ∈ s, n i := Finset.sum_le_sum hn_pos
  omega

end LeavesAndComponents

end TruthMines.ConwayThrackleConjecture
