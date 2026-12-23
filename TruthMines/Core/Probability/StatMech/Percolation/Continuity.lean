module

public import TruthMines.Core.Probability.StatMech.Coupling
public import TruthMines.Core.Probability.StatMech.Percolation.HarrisKesten

/-!
# Continuity of the percolation probability

Let `G` be a connected, locally finite, vertex-transitive and amenable graph. The percolation
probability `θ` is continuous at every `p ≠ p_c`, and it is continuous at `p_c` if `θ(p_c) = 0`
(`continuousAt_theta`). This is the theorem of van den Berg and Keane. On `ℤ²`, where
`θ(p_c) = 0` by Harris' theorem, `θ` is continuous on `[0, 1]` (`continuous_theta_integerLattice_two`).

The function `θ` is the infimum of the continuous functions `P_p(x reaches distance n)`, so only the
continuity from the left is a problem. In the standard coupling, let `p_c < p' < p`. There is an
infinite cluster at the level `p'`, and by uniqueness it is contained in the infinite cluster at the
level `p`. If `x` belongs to the latter, a finite open path joins it to the former. All labels on
this path are less than `p`, so the path is open at some level less than `p`.

References: J. van den Berg and M. Keane, *Contemp. Math.* 26 (1984) 61–65; G. Grimmett,
*Percolation*, 2nd ed., Section 8.3.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

/-- The percolation probability is monotone in `p`. -/
theorem theta_mono (x : V) : Monotone (theta G x) :=
  measureReal_mono_of_isUpperSet (measurableSet_infinite_cluster x) (isUpperSet_infinite_cluster x)

/-- The percolation probability is upper semicontinuous. -/
theorem eventually_theta_lt (x : V) {p : I} {c : ℝ} (h : theta G x p < c) :
    ∀ᶠ q in 𝓝 p, theta G x q < c := by
  obtain ⟨n, hn⟩ : ∃ n, setBer(G.edgeSet, p).real (far G x n) < c := by
    by_contra! hn
    exact absurd h (not_lt.2 (le_theta x p hn))
  have hcont : Continuous fun q : I ↦ setBer(G.edgeSet, q).real (far G x n) := by
    simp only [measureReal_eq_localPoly (dependsOn_far (G := G) x n) (edgesMeeting_subset _)]
    exact (continuous_localPoly _ _).comp continuous_subtype_val
  exact (hcont.continuousAt.eventually_lt_const hn).mono fun q hq ↦ (theta_le_far x q n).trans_lt hq

omit [G.LocallyFinite] in
/-- An open path at the level `p` is open at some level less than `p`. -/
private theorem exists_lt_mem_cluster {U : Sym2 V → I} {p : I} (hp : 0 < p) {x y : V}
    (hy : y ∈ cluster G (levelSet G.edgeSet U p) x) :
    ∃ q < p, y ∈ cluster G (levelSet G.edgeSet U q) x := by
  refine cluster_subset (S := {y | ∃ q < p, y ∈ cluster G (levelSet G.edgeSet U q) x})
    ⟨0, hp, self_mem_cluster _ x⟩ (fun a _ ⟨q, hq, ha⟩ b hab ho ↦ ?_) hy
  obtain ⟨r, hr, hrp⟩ := exists_between ho.2
  exact ⟨max q r, max_lt hq hrp, mem_cluster_of_adj
    (cluster_mono (levelSet_mono _ U (le_max_left q r)) x ha) hab
    ⟨hab, hr.trans_le (le_max_right q r)⟩⟩

/-- Continuity of `θ` from the left above a parameter at which there is percolation. -/
private theorem exists_lt_lt_theta (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    {x : V} {p' p : I} (hp : p' < p) (hθ : 0 < theta G x p') {c : ℝ} (hc : c < theta G x p) :
    ∃ q < p, c < theta G x q := by
  have := countable_of_connected hconn
  let A (q : I) : Set (Sym2 V → I) := {U | (cluster G (levelSet G.edgeSet U q) x).Infinite}
  have hA (q : I) : (uniformLabels (Sym2 V)).real (A q) = theta G x q :=
    congrArg ENNReal.toReal (measure_levelSet_mem (measurableSet_infinite_cluster x) q)
  have hAmono : Monotone A := fun q r hqr U hU ↦ Set.Infinite.mono
    (cluster_mono (levelSet_mono _ U hqr) x) hU
  have hae {q : I} {Q : Set (Sym2 V) → Prop} (h : ∀ᵐ ω ∂setBer(G.edgeSet, q), Q ω) :
      ∀ᵐ U ∂uniformLabels (Sym2 V), Q (levelSet G.edgeSet U q) := by
    rw [← map_levelSet G.edgeSet q] at h
    exact ae_of_ae_map (measurable_levelSet _ q).aemeasurable h
  -- The levels less than `p` exhaust the event at the level `p`.
  obtain ⟨s, hs, hsp, hslim⟩ := exists_seq_strictMono_tendsto' hp
  have hsub : A p ≤ᵐ[uniformLabels (Sym2 V)] ⋃ n, A (s n) := by
    filter_upwards [hae (ae_exists_infinite_cluster hθ),
      hae (ae_cluster_eq_of_infinite hconn htrans hG p)] with U ⟨y, hy⟩ huniq hx
    have hyp := hy.mono (cluster_mono (levelSet_mono G.edgeSet U hp.le) y)
    obtain ⟨q, hq, hyq⟩ := exists_lt_mem_cluster (p'.2.1.trans_lt hp)
      (huniq x y hx hyp ▸ self_mem_cluster _ y)
    obtain ⟨n, hn⟩ := (hslim.eventually_const_lt hq).exists
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    have hyn := cluster_mono (levelSet_mono G.edgeSet U hn.le) x hyq
    change (cluster G (levelSet G.edgeSet U (s n)) x).Infinite
    rw [← cluster_eq_of_mem hyn]
    exact hy.mono (cluster_mono (levelSet_mono G.edgeSet U (hsp n).1.le) y)
  have hlim := tendsto_measure_iUnion_atTop (μ := uniformLabels (Sym2 V)) (hAmono.comp hs.monotone)
  have hlim' : Tendsto (fun n ↦ theta G x (s n)) atTop
      (𝓝 ((uniformLabels (Sym2 V)).real (⋃ n, A (s n)))) := by
    simp only [← hA]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
  have hle : theta G x p ≤ (uniformLabels (Sym2 V)).real (⋃ n, A (s n)) := by
    rw [← hA]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  obtain ⟨n, hn⟩ := (hlim'.eventually_const_lt (hc.trans_le hle)).exists
  exact ⟨s n, (hsp n).2, hn⟩

/-- **Continuity of the percolation probability** (van den Berg–Keane). On a connected, locally
finite, vertex-transitive and amenable graph, `θ` is continuous at every `p ≠ p_c`, and at `p_c` if
`θ(p_c) = 0`. -/
theorem continuousAt_theta (hconn : G.Connected) (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (x : V) {p : I} (hp : (p : ℝ) ≠ criticalProbability G x ∨ theta G x p = 0) :
    ContinuousAt (theta G x) p := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c ↦ eventually_theta_lt x⟩
  have h0 : 0 ≤ theta G x p := measureReal_nonneg
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0] at hc
    exact .of_forall fun q ↦ hc.trans_le measureReal_nonneg
  · have hbdd : BddAbove ((↑) '' {q : I | theta G x q = 0} : Set ℝ) :=
      ⟨1, by rintro _ ⟨q, -, rfl⟩; exact q.2.2⟩
    have hpc : criticalProbability G x < p := by
      refine lt_of_le_of_ne (Real.sSup_le ?_ p.2.1) (Ne.symm (hp.resolve_right h0.ne'))
      rintro _ ⟨q, hq, rfl⟩
      by_contra hqp
      exact h0.not_ge ((theta_mono x (not_le.1 hqp).le).trans_eq hq)
    obtain ⟨r, hr, hrp⟩ := exists_between hpc
    have hr0 : 0 ≤ criticalProbability G x :=
      Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact q.2.1)
    let p' : I := ⟨r, hr0.trans hr.le, hrp.le.trans p.2.2⟩
    have hθ : 0 < theta G x p' := lt_of_le_of_ne measureReal_nonneg fun h ↦
      hr.not_ge (le_csSup hbdd ⟨p', h.symm, rfl⟩)
    obtain ⟨q, hq, hcq⟩ := exists_lt_lt_theta hconn htrans hG (p' := p') hrp hθ hc
    exact (eventually_gt_nhds hq).mono fun r hr ↦ hcq.trans_le (theta_mono x hr.le)

/-- On `ℤ^d`, the percolation probability is continuous at every `p ≠ p_c`. -/
theorem continuousAt_theta_integerLattice {ι : Type*} [Fintype ι] {p : I}
    (hp : (p : ℝ) ≠ latticeCriticalProbability ι) : ContinuousAt (theta (integerLattice ι) 0) p :=
  continuousAt_theta integerLattice_connected integerLattice_transitive
    (fun _ ↦ integerLattice_exists_outerBoundary_le) 0 (.inl hp)

/-- On `ℤ²`, the percolation probability is a continuous function of `p ∈ [0, 1]`. -/
theorem continuous_theta_integerLattice_two : Continuous (theta (integerLattice (Fin 2)) 0) := by
  refine continuous_iff_continuousAt.2 fun p ↦ continuousAt_theta integerLattice_connected
    integerLattice_transitive (fun _ ↦ integerLattice_exists_outerBoundary_le) 0 ?_
  by_cases h : (p : ℝ) = 1 / 2
  · exact .inr (theta_integerLattice_two_eq_zero h.le)
  · exact .inl fun h' ↦ h (h'.trans latticeCriticalProbability_two)

end TruthMines.Core.Probability.StatMech
