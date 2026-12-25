module

public import TruthMines.Core.Probability.StatMech.Percolation.Supercritical

/-!
# Sharpness of the phase transition for Bernoulli percolation

Let `G` be a connected, locally finite, vertex-transitive graph, and let `p_c` be the critical
probability of Bernoulli bond percolation on `G`. Then

* for `p < p_c` the probability that the open cluster of `o` reaches distance `n` decays
  exponentially in `n`;
* for `p > p_c` the percolation probability satisfies `θ(p) ≥ (p - p_c) / (p (1 - p_c))`.

This is the theorem of Menshikov and of Aizenman–Barsky, in the form and with the proof of
Duminil-Copin and Tassion. The proof also gives the finite-size criterion
`p_c = sup {p | φ_p(S) < 1 for some finite S ∋ o}`.

References: H. Duminil-Copin and V. Tassion, *Comm. Math. Phys.* 343 (2016) 725–745, Theorem 1.1
and Section 1.2 (the bound `(p - p_c) / (p (1 - p_c))` for nearest-neighbour percolation);
M. V. Menshikov, *Dokl. Akad. Nauk SSSR* 288 (1986) 1308–1311;
M. Aizenman and D. J. Barsky, *Comm. Math. Phys.* 108 (1987) 489–526.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval

variable {V : Type*} {G : SimpleGraph V}

section LocallyFinite

variable [G.LocallyFinite]

/-- The open cluster is infinite exactly if it reaches every distance. -/
theorem infinite_cluster_eq_iInter_far (o : V) :
    {ω | (cluster G ω o).Infinite} = ⋂ n, far G o n := by
  ext ω
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro h n
    obtain ⟨y, hy, hyn⟩ := h.exists_notMem_finset (graphBall G o n)
    rw [far_eq]
    exact ⟨y, by simpa using hyn, mem_cluster_iff.1 hy⟩
  · intro h hfin
    obtain ⟨y, hy, hn⟩ := h (hfin.toFinset.sup (G.dist o) + 1)
    have := Finset.le_sup (f := G.dist o) (hfin.mem_toFinset.2 hy)
    omega

theorem measurableSet_infinite_cluster (o : V) :
    MeasurableSet {ω | (cluster G ω o).Infinite} := by
  rw [infinite_cluster_eq_iInter_far]
  exact .iInter fun n ↦ measurableSet_of_dependsOn (dependsOn_far o n)

theorem theta_le_far (o : V) (p : I) (n : ℕ) :
    theta G o p ≤ setBer(G.edgeSet, p).real (far G o n) := by
  rw [theta, infinite_cluster_eq_iInter_far]
  exact measureReal_mono (Set.iInter_subset _ n)

theorem le_theta (o : V) (p : I) {c : ℝ}
    (h : ∀ n, c ≤ setBer(G.edgeSet, p).real (far G o n)) : c ≤ theta G o p := by
  rw [theta, infinite_cluster_eq_iInter_far]
  have hlim := tendsto_measure_iInter_atTop (μ := setBer(G.edgeSet, p))
    (fun n ↦ (measurableSet_of_dependsOn (dependsOn_far (G := G) o n)).nullMeasurableSet) (far_antitone o)
    ⟨0, measure_ne_top _ _⟩
  exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim) h

theorem phi_mono (o : V) (S : Finset V) {p q : I} (hpq : p ≤ q) : phi G o S p ≤ phi G o S q := by
  classical
  refine mul_le_mul hpq (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) q.2.1
  exact measureReal_mono_parameter (F := edgesMeeting G S)
    ((dependsOn_connectedIn (G := G) S o x).mono fun _ h ↦ h.1) (edgesMeeting_subset S)
    isUpperSet_connectedIn hpq

/-- If `φ_p(S) < 1` for some finite `S` containing `o`, there is no percolation at `p`. -/
theorem theta_eq_zero_of_phi_lt_one (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) {o : V} {S : Finset V} (ho : o ∈ S) {p : I}
    (hφ : phi G o S p < 1) : theta G o p = 0 := by
  obtain ⟨L, hL⟩ := exists_edist_lt hconn o S
  refine le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (phi_nonneg o S p) hφ) fun k ↦ ?_) measureReal_nonneg
  exact (theta_le_far o p _).trans (measureReal_far_le_pow htrans ho hL p k)

private theorem bddAbove_coe_image (D : Set I) : BddAbove ((↑) '' D : Set ℝ) :=
  ⟨1, by rintro _ ⟨p, -, rfl⟩; exact p.2.2⟩

variable (G) in
/-- The Duminil-Copin–Tassion threshold `sup {p | φ_p(S) < 1 for some finite S ∋ o}`. -/
private noncomputable def phiThreshold (o : V) : ℝ :=
  sSup ((↑) '' {p : I | ∃ S : Finset V, o ∈ S ∧ phi G o S p < 1})

private theorem zero_mem_phi_lt_one (o : V) :
    (0 : I) ∈ {p : I | ∃ S : Finset V, o ∈ S ∧ phi G o S p < 1} :=
  ⟨{o}, by simp, by simp [phi]⟩

private theorem phiThreshold_nonneg (o : V) : 0 ≤ phiThreshold G o :=
  le_csSup (bddAbove_coe_image _) ⟨0, zero_mem_phi_lt_one o, rfl⟩

private theorem exists_phi_lt_one {o : V} {p : I} (hp : (p : ℝ) < phiThreshold G o) :
    ∃ S : Finset V, o ∈ S ∧ phi G o S p < 1 := by
  obtain ⟨_, ⟨q, ⟨S, ho, hS⟩, rfl⟩, hpq⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image _ ⟨0, zero_mem_phi_lt_one o⟩) hp
  exact ⟨S, ho, (phi_mono o S (Subtype.coe_le_coe.1 hpq.le)).trans_lt hS⟩

private theorem le_theta_of_phiThreshold_lt {o : V} {p : I} (hp : phiThreshold G o < p) :
    (p - phiThreshold G o) / (p * (1 - phiThreshold G o)) ≤ theta G o p := by
  refine le_theta o p fun n ↦ ?_
  have hmono : (p - phiThreshold G o) / (p * (1 - phiThreshold G o)) ≤
      setBer(G.edgeSet, p).real (far G o (n + 1)) := by
    rw [far_eq]
    refine le_measureReal_escapes (mem_graphBall.2 (by simp))
      ⟨phiThreshold_nonneg o, hp.trans_le p.2.2⟩ (fun t ht _ S ho ↦ ?_) hp
    by_contra! hlt
    exact ht.not_ge (le_csSup (bddAbove_coe_image _) ⟨t, ⟨S, ho, hlt⟩, rfl⟩)
  exact hmono.trans (measureReal_mono (far_antitone o n.le_succ))

/-- **Finite-size criterion.** The critical probability is the supremum of the parameters `p`
for which `φ_p(S) < 1` for some finite set `S` containing `o`. -/
theorem criticalProbability_eq_sSup_phi (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (o : V) :
    criticalProbability G o =
      sSup ((↑) '' {p : I | ∃ S : Finset V, o ∈ S ∧ phi G o S p < 1}) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, ?_, rfl⟩ ?_
    · exact theta_eq_zero_of_phi_lt_one hconn htrans (S := {o}) (by simp) (by simp [phi])
    · rintro _ ⟨p, hp, rfl⟩
      by_contra! hlt
      change phiThreshold G o < p at hlt
      have h := le_theta_of_phiThreshold_lt hlt
      have hp0 : (0 : ℝ) < p := (phiThreshold_nonneg o).trans_lt hlt
      have h1 : 0 < 1 - phiThreshold G o := by linarith [hlt.trans_le p.2.2]
      have h2 : 0 < (p - phiThreshold G o) / (p * (1 - phiThreshold G o)) :=
        div_pos (sub_pos.2 hlt) (mul_pos hp0 h1)
      exact (h2.trans_le h).ne' hp
  · refine csSup_le ⟨0, 0, zero_mem_phi_lt_one o, rfl⟩ ?_
    rintro _ ⟨p, ⟨S, ho, hS⟩, rfl⟩
    exact le_csSup (bddAbove_coe_image _)
      ⟨p, theta_eq_zero_of_phi_lt_one hconn htrans ho hS, rfl⟩

/-- The critical probability is at least the inverse of the degree. In particular the subcritical
phase is not empty if the degree is positive. -/
theorem inv_degree_le_criticalProbability (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (o : V) :
    (G.degree o : ℝ)⁻¹ ≤ criticalProbability G o := by
  classical
  rw [criticalProbability_eq_sSup_phi hconn htrans o]
  rcases Nat.eq_zero_or_pos (G.degree o) with h | h
  · rw [h, Nat.cast_zero, inv_zero]
    exact phiThreshold_nonneg o
  have hd : (1 : ℝ) ≤ G.degree o := by exact_mod_cast h
  have hd0 : (0 : ℝ) < G.degree o := by linarith
  refine le_of_forall_lt fun t ht ↦ ?_
  obtain ⟨q, htq, hq⟩ := exists_between (max_lt ht (inv_pos.2 hd0))
  have hq0 : 0 < q := (le_max_right _ _).trans_lt htq
  have hqd : q * G.degree o < 1 := by
    calc q * G.degree o < (G.degree o : ℝ)⁻¹ * G.degree o := mul_lt_mul_of_pos_right hq hd0
      _ = 1 := inv_mul_cancel₀ hd0.ne'
  let p : I := ⟨q, hq0.le, by nlinarith⟩
  refine ((le_max_left _ _).trans_lt htq).trans_le
    (le_csSup (bddAbove_coe_image _) ⟨p, ⟨{o}, by simp, lt_of_le_of_lt ?_ hqd⟩, rfl⟩)
  refine mul_le_mul_of_nonneg_left ?_ hq0.le
  rw [Finset.sum_singleton]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ measureReal_le_one).trans ?_
  rw [nsmul_eq_mul, mul_one, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact_mod_cast Finset.card_filter_le _ _

end LocallyFinite

/-- **Exponential decay in the subcritical phase** (Menshikov, Aizenman–Barsky; proof of
Duminil-Copin–Tassion). -/
theorem exp_decay_of_lt_criticalProbability [G.LocallyFinite] (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (o : V) {p : I}
    (hp : (p : ℝ) < criticalProbability G o) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → setBer(G.edgeSet, p).real (far G o n) ≤ Real.exp (-c * n) := by
  have hle : criticalProbability G o ≤ 1 :=
    Real.sSup_le (by rintro _ ⟨q, -, rfl⟩; exact q.2.2) zero_le_one
  obtain ⟨S, ho, hS⟩ := exists_phi_lt_one
    (hp.trans_eq (criticalProbability_eq_sSup_phi hconn htrans o))
  exact exists_exp_decay hconn htrans ho (hp.trans_le hle) hS

/-- **Mean-field lower bound in the supercritical phase** (Chayes–Chayes, Aizenman–Barsky; proof
of Duminil-Copin–Tassion). -/
theorem le_theta_of_criticalProbability_lt [G.LocallyFinite] (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (o : V) {p : I}
    (hp : criticalProbability G o < p) :
    (p - criticalProbability G o) / (p * (1 - criticalProbability G o)) ≤ theta G o p := by
  have h := criticalProbability_eq_sSup_phi hconn htrans o
  rw [h] at hp ⊢
  exact le_theta_of_phiThreshold_lt hp

end TruthMines.Core.Probability.StatMech
