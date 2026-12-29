module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DobrushinComparison
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.LocalResampling

/-!
# Single-link equations for infinite-volume Wilson laws

On `ℤ⁴` a link lies on six plaquettes, which contain eighteen other links counted with
multiplicity. `linkEnergy β l` is minus `β` times the sum of the six incident costs, that is,
the logarithm of `Incident.weight l β`. This file proves that it is a finite-range interaction
of strength `β` (`finiteRangeInteraction_linkEnergy`) and that every weak limit of periodic
Wilson laws, along any tori growing in all four directions, satisfies all single-link
Dobrushin–Lanford–Ruelle equations (`isSingleSiteGibbs_of_tendsto`). The second statement
averages the rotation identity `Incident.rotate_of_tendsto` over Haar measure.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Filter
open scoped Topology

variable {N : ℕ}

/-! ## The six incident plaquettes as a finite-range interaction -/

/-- The log-density of the link `l` given all the others: the six incident Wilson costs. -/
def linkEnergy (β : ℝ) (l : LinkZ4) (ω : InfiniteGaugeConfig N) : ℝ :=
  -β * ∑ a : Incident.Face l, Incident.cost l a ω

/-- The three links other than `l` on the incident plaquette `a`. -/
def faceNeighbour (l : LinkZ4) (a : Incident.Face l) : Fin 3 → LinkZ4 :=
  ![(shiftSiteZ4 (Incident.anchor l a) l.2, a.1.val),
    (if a.2 then Incident.anchor l a else shiftSiteZ4 l.1 a.1.val, l.2),
    (Incident.anchor l a, a.1.val)]

/-- The eighteen links sharing a plaquette with `l`, listed plaquette by plaquette. -/
def linkNeighbour (l : LinkZ4) (k : (Fin 3 × Bool) × Fin 3) : LinkZ4 :=
  faceNeighbour l (finSuccAboveEquiv l.2 k.1.1, k.1.2) k.2

/-- Every coordinate changes by at most one between links of a common plaquette. -/
theorem abs_coord_linkNeighbour_sub_le (l : LinkZ4) (k : (Fin 3 × Bool) × Fin 3) (κ : Fin 4) :
    |(linkNeighbour l k).1 κ - l.1 κ| ≤ 1 := by
  have hs (x : SiteZ4) (ν : Fin 4) :
      shiftSiteZ4 x ν κ = x κ + if ν = κ then 1 else 0 := by
    by_cases h : ν = κ
    · subst h; simp [shiftSiteZ4]
    · simp [shiftSiteZ4, h, Function.update_of_ne (Ne.symm h)]
  have hb (x : SiteZ4) (ν : Fin 4) :
      Function.update x ν (x ν - 1) κ = x κ - if ν = κ then 1 else 0 := by
    by_cases h : ν = κ
    · subst h; simp
    · simp [h, Function.update_of_ne (Ne.symm h)]
  obtain ⟨⟨k, b⟩, i⟩ := k
  have hne : l.2.succAbove k ≠ l.2 := Fin.succAbove_ne _ _
  rw [abs_le]
  fin_cases i <;> cases b <;>
    simp only [linkNeighbour, faceNeighbour, Incident.anchor, finSuccAboveEquiv_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Bool.false_eq_true,
      ite_true, ite_false, hs, hb] <;>
    omega

theorem card_linkNeighbour_index : Fintype.card ((Fin 3 × Bool) × Fin 3) = 18 := by decide

private theorem re_trace_holonomy_swap (ω : InfiniteGaugeConfig N) (x : SiteZ4) (i j : Fin 4) :
    (infinitePlaquetteHolonomy ω x i j).1.trace.re =
      (infinitePlaquetteHolonomy ω x j i).1.trace.re := by
  rw [← re_trace_sun_inv (infinitePlaquetteHolonomy ω x j i)]
  congr 3
  unfold infinitePlaquetteHolonomy
  group

private theorem cost_eq (l : LinkZ4) (a : Incident.Face l) (ω : InfiniteGaugeConfig N) :
    Incident.cost l a ω =
      1 - (infinitePlaquetteHolonomy ω (Incident.anchor l a) l.2 a.1.val).1.trace.re / N := by
  unfold Incident.cost Incident.lo Incident.hi
  rcases le_total l.2 a.1.val with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, re_trace_holonomy_swap]

private theorem cost_congr {l : LinkZ4} (a : Incident.Face l) {ω η : InfiniteGaugeConfig N}
    (hl : ω l = η l) (h : ∀ i, ω (faceNeighbour l a i) = η (faceNeighbour l a i)) :
    Incident.cost l a ω = Incident.cost l a η := by
  have hl' : ω (l.1, l.2) = η (l.1, l.2) := hl
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [cost_eq, cost_eq]
  unfold infinitePlaquetteHolonomy
  obtain ⟨j, b⟩ := a
  cases b
  · change ω (shiftSiteZ4 l.1 l.2, j.val) = _ at h0
    change ω (shiftSiteZ4 l.1 j.val, l.2) = _ at h1
    change ω (l.1, j.val) = _ at h2
    change 1 - (ω (l.1, l.2) * ω (shiftSiteZ4 l.1 l.2, j.val) *
      (ω (shiftSiteZ4 l.1 j.val, l.2))⁻¹ * (ω (l.1, j.val))⁻¹).1.trace.re / N = _
    rw [hl', h0, h1, h2]
    rfl
  · change ω (shiftSiteZ4 (Incident.anchor l (j, true)) l.2, j.val) = _ at h0
    change ω (Incident.anchor l (j, true), l.2) = _ at h1
    change ω (Incident.anchor l (j, true), j.val) = _ at h2
    rw [Incident.anchor_back, hl', h0, h1, h2]
    rfl

private theorem abs_cost_sub_le (l : LinkZ4) (a : Incident.Face l)
    (ω η : InfiniteGaugeConfig N) : |Incident.cost l a ω - Incident.cost l a η| ≤ 2 := by
  have h (ζ : InfiniteGaugeConfig N) :
      |(infinitePlaquetteHolonomy ζ (Incident.anchor l a) l.2 a.1.val).1.trace.re / N| ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [abs_div, abs_of_pos hNr, div_le_one hNr]
      exact abs_re_trace_le_dim_of_mem_unitaryGroup
        (Matrix.mem_specialUnitaryGroup_iff.mp (infinitePlaquetteHolonomy ζ _ _ _).2).1
  have h1 := abs_le.mp (h ω)
  have h2 := abs_le.mp (h η)
  rw [cost_eq, cost_eq]
  exact abs_le.mpr ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩

private theorem continuous_linkEnergy (β : ℝ) (l : LinkZ4) :
    Continuous (linkEnergy (N := N) β l) :=
  continuous_const.mul (continuous_finsetSum _ fun a _ => Incident.continuous_cost l a)

private theorem sum_face (l : LinkZ4) (f : Incident.Face l → ℝ) :
    ∑ a, f a = ∑ p : Fin 3 × Bool, f (finSuccAboveEquiv l.2 p.1, p.2) :=
  (Equiv.sum_comp ((finSuccAboveEquiv l.2).prodCongr (Equiv.refl Bool)) f).symm

/-- The Wilson plaquette energies form a finite-range interaction: each link has eighteen
neighbours with multiplicity, and each occurrence changes the energy by at most `2 β`. -/
theorem finiteRangeInteraction_linkEnergy {β : ℝ} (hβ : 0 ≤ β) :
    FiniteRangeInteraction (X := SUN N) (linkEnergy β) linkNeighbour β where
  continuous := continuous_linkEnergy β
  nonneg := hβ
  dependsOn l ω η h := by
    unfold linkEnergy
    rw [sum_face, sum_face]
    congr 1
    exact Finset.sum_congr rfl fun p _ => cost_congr _ (h l (Set.mem_insert _ _))
      fun i => h _ (Set.mem_insert_of_mem _ ⟨(p, i), rfl⟩)
  abs_update_sub_le l j ω t hj := by
    unfold linkEnergy
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_neg, abs_of_nonneg hβ, sum_face]
    have hp (p : Fin 3 × Bool) :
        |Incident.cost l (finSuccAboveEquiv l.2 p.1, p.2) (Function.update ω j t) -
          Incident.cost l (finSuccAboveEquiv l.2 p.1, p.2) ω| ≤
        ∑ i : Fin 3, if linkNeighbour l (p, i) = j then (2 : ℝ) else 0 := by
      by_cases h : ∃ i, linkNeighbour l (p, i) = j
      · obtain ⟨i, hi⟩ := h
        calc
          _ ≤ (2 : ℝ) := abs_cost_sub_le _ _ _ _
          _ = if linkNeighbour l (p, i) = j then (2 : ℝ) else 0 := by simp [hi]
          _ ≤ _ := Finset.single_le_sum (f := fun i => if linkNeighbour l (p, i) = j
              then (2 : ℝ) else 0) (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
      · push Not at h
        rw [cost_congr _ (Function.update_of_ne hj.symm _ _)
          (fun i => Function.update_of_ne (h i) _ _), sub_self, abs_zero]
        exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    calc
      _ ≤ β * ∑ p : Fin 3 × Bool, ∑ i : Fin 3,
          if linkNeighbour l (p, i) = j then (2 : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hp p)) hβ
      _ = _ := by
        rw [← Fintype.sum_prod_type'
          (f := fun p i => if linkNeighbour l (p, i) = j then (2 : ℝ) else 0),
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring

/-! ## Layers of parallel links -/

/-- The links in direction `μ` between the hyperplanes `x μ = c` and `x μ = c + 1`. -/
def linkLayer (μ : Fin 4) (c : ℤ) : Set LinkZ4 := {l | l.2 = μ ∧ l.1 μ = c}

instance (μ : Fin 4) (c : ℤ) : DecidablePred (· ∈ linkLayer μ c) := fun l =>
  inferInstanceAs (Decidable (l.2 = μ ∧ l.1 μ = c))

/-- A neighbour of a link in the same direction is the opposite side of a common plaquette,
and lies in the same layer. -/
theorem linkNeighbour_parallel {l : LinkZ4} {k : (Fin 3 × Bool) × Fin 3}
    (h : (linkNeighbour l k).2 = l.2) : k.2 = 1 ∧ (linkNeighbour l k).1 l.2 = l.1 l.2 := by
  obtain ⟨⟨k, b⟩, i⟩ := k
  have hne : l.2.succAbove k ≠ l.2 := Fin.succAbove_ne _ _
  fin_cases i
  · exact absurd h hne
  · refine ⟨rfl, ?_⟩
    cases b
    · exact Function.update_of_ne hne.symm _ _
    · exact Function.update_of_ne hne.symm _ _
  · exact absurd h hne

/-- A link has at most six neighbours in its own layer, counted with multiplicity. -/
theorem card_linkNeighbour_linkLayer_le {μ : Fin 4} {c : ℤ} {l : LinkZ4}
    (hl : l ∈ linkLayer μ c) :
    (Finset.univ.filter fun k => linkNeighbour l k ∈ linkLayer μ c).card ≤ 6 := by
  calc
    _ ≤ (Finset.univ.image fun p : Fin 3 × Bool => (p, (1 : Fin 3))).card := by
      refine Finset.card_le_card fun k hk => ?_
      have h := (linkNeighbour_parallel ((Finset.mem_filter.mp hk).2.1.trans hl.1.symm)).1
      exact Finset.mem_image.mpr ⟨k.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩
    _ ≤ _ := Finset.card_image_le.trans (by simp)

/-- Multiplication of all links of a layer by one group element. -/
def rotateLayer (μ : Fin 4) (c : ℤ) (ζ : SUN N) (ω : InfiniteGaugeConfig N) :
    InfiniteGaugeConfig N :=
  fun l => if l ∈ linkLayer μ c then ζ * ω l else ω l

/-- A central rotation of a layer does not change the energy of its links. -/
theorem linkEnergy_rotateLayer (β : ℝ) {μ : Fin 4} {c : ℤ} {ζ : SUN N}
    (hζ : ∀ g, ζ * g = g * ζ) {l : LinkZ4} (hl : l ∈ linkLayer μ c)
    (ω : InfiniteGaugeConfig N) : linkEnergy β l (rotateLayer μ c ζ ω) = linkEnergy β l ω := by
  unfold linkEnergy
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cost_eq, cost_eq]
  congr 5
  obtain ⟨rfl, hc⟩ := hl
  have hanchor : Incident.anchor l a l.2 = c := by
    unfold Incident.anchor
    split_ifs
    · rw [Function.update_of_ne a.1.property.symm, hc]
    · exact hc
  have h1 : (Incident.anchor l a, l.2) ∈ linkLayer l.2 c := ⟨rfl, hanchor⟩
  have h2 : (shiftSiteZ4 (Incident.anchor l a) a.1.val, l.2) ∈ linkLayer l.2 c :=
    ⟨rfl, (Function.update_of_ne a.1.property.symm _ _).trans hanchor⟩
  have h3 (x : SiteZ4) : (x, a.1.val) ∉ linkLayer l.2 c := fun h => a.1.property h.1
  simp only [infinitePlaquetteHolonomy, rotateLayer, h1, h2, h3, ite_true, ite_false,
    mul_inv_rev]
  rw [show ∀ g₁ g₂ g₃ g₄ : SUN N, ζ * g₁ * g₂ * (g₃⁻¹ * ζ⁻¹) * g₄⁻¹ =
    g₁ * g₂ * g₃⁻¹ * g₄⁻¹ from fun g₁ g₂ g₃ g₄ => by
      rw [mul_assoc ζ, hζ, mul_assoc (g₁ * g₂), ← mul_assoc ζ, hζ, mul_assoc g₃⁻¹,
        mul_inv_cancel, mul_one]]

/-! ## The equations for weak limits -/

/-- Every weak limit of periodic Wilson laws along tori growing in all four directions
satisfies the single-link Dobrushin–Lanford–Ruelle equations on `ℤ⁴`. -/
theorem isSingleSiteGibbs_of_tendsto {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    {L : ℕ → Fin 4 → ℕ} (hpos : ∀ k ν, NeZero (L k ν))
    (hL : ∀ ν, Tendsto (fun k => L k ν) atTop atTop)
    (hlim : Tendsto (fun k => @wilsonPeriodicProbMeasure N (L k) (hpos k) β) atTop (𝓝 μ)) :
    IsSingleSiteGibbs (sunHaar N) (linkEnergy β) (μ : Measure (InfiniteGaugeConfig N)) := by
  intro l F hF _
  refine integral_siteAverage_of_rotate (continuous_linkEnergy β l) (fun r Φ hΦ => ?_) hF
  have h := Incident.rotate_of_tendsto l hpos hL hlim r
    ⟨fun ω => (Φ ω : ℂ), Complex.continuous_ofReal.comp hΦ⟩
  simp only [Incident.weight, ContinuousMap.coe_mk, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Real.exp_neg, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
