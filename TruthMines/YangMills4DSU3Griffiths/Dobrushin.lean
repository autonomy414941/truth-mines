module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TruthMines.YangMills4DSU3Griffiths.TraceReduction

/-!
# Dobrushin Weighted-Oscillation Contraction and Unwrapped Box Equivalence for 4D `SU(3)` Lattice Gauge Theory

Establishes volume-uniform exponential correlation decay and finite-box truncation bounds at strong
coupling on 4D periodic hypercubic tori `(ℤ / M ℤ)⁴`, together with `M`-independence of unwrapped
coordinate-cube expectations for `M ≥ 2 R + 10`:

1. **4D Link–Plaquette Incidence Bounds**: Every plaquette has at most `4` boundary links, every
   link belongs to at most `6` plaquettes, and summing shared-plaquette multiplicities across
   distinct links incident to `e` gives at most `6 × 3 = 18`.
2. **Single-Link Conditional Gibbs Operator & Dobrushin Weighted Potential**: For inhomogeneous
   shifted plaquette couplings `w : Plaquette4D M → ℝ` with `∀ p, |w p| ≤ β_max ≤ 1 / 16416`, the
   single-link conditional expectation operator preserves `inhomExpectation3 M w` and strictly
   contracts the exponentially weighted link-oscillation potential
   `Φ(F) = ∑_e A^{boundedDist S₀ K e} linkOsc e F` (`A = 1 / (432 β_max) ≥ 38`).
3. **Volume-Uniform Shell Truncation & Exponential Covariance Decay**: Comparing full-torus
   expectations and plaquette covariances against local subsets `S ⊇ activePlaquettes S₀ R` yields
   `O(β^{R+1})` truncation bounds with constants completely independent of `M`.
4. **Unwrapped Coordinate-Cube Equivalence**: For `M ≥ 2 R + 10`, expectations under couplings
   supported on `cubePlaquettes M R` equal a fixed `M`-independent finite-product `SU(3)` integral.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DSU3Griffiths

open MeasureTheory Finset Filter
open scoped BigOperators Topology

/-! ## Section 1: 4D Link–Plaquette Incidence Graph and Bounded Shell Distance -/

/-- Unit backward shift `x - e_μ` along spacetime axis `μ ∈ Fin 4`. -/
def unShiftSite {M : ℕ} (x : Site4D M) (μ : Fin 4) : Site4D M :=
  Function.update x μ (x μ - 1)

theorem shiftSite_unShiftSite {M : ℕ} (x : Site4D M) (μ : Fin 4) :
    shiftSite (unShiftSite x μ) μ = x := by
  unfold shiftSite unShiftSite
  funext i
  by_cases h : i = μ
  · subst h; simp
  · simp [h]

theorem unShiftSite_shiftSite {M : ℕ} (x : Site4D M) (μ : Fin 4) :
    unShiftSite (shiftSite x μ) μ = x := by
  unfold shiftSite unShiftSite
  funext i
  by_cases h : i = μ
  · subst h; simp
  · simp [h]

/-- The `≤ 4` undirected lattice links forming the boundary of elementary plaquette `p`. -/
def plaquetteLinks {M : ℕ} (p : Plaquette4D M) : Finset (Link4D M) :=
  {(p.1.1, p.1.2.1),
   (shiftSite p.1.1 p.1.2.1, p.1.2.2),
   (shiftSite p.1.1 p.1.2.2, p.1.2.1),
   (p.1.1, p.1.2.2)}

theorem card_plaquetteLinks_le_four {M : ℕ} (p : Plaquette4D M) :
    (plaquetteLinks p).card ≤ 4 := by
  unfold plaquetteLinks
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)) 1)

theorem card_plaquetteLinks_erase_le_three {M : ℕ} (p : Plaquette4D M) {e : Link4D M}
    (he : e ∈ plaquetteLinks p) :
    ((plaquetteLinks p).erase e).card ≤ 3 := by
  rw [Finset.card_erase_of_mem he]
  have h4 := card_plaquetteLinks_le_four p
  omega

theorem plaquetteHolonomy_update_of_not_mem {M : ℕ} (U : GaugeConfig3 M)
    (p : Plaquette4D M) {e : Link4D M} (he : e ∉ plaquetteLinks p) (g : SU3) :
    plaquetteHolonomy (Function.update U e g) p = plaquetteHolonomy U p := by
  unfold plaquetteLinks at he
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  rcases he with ⟨h1, h2, h3, h4⟩
  unfold plaquetteHolonomy
  rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
    Function.update_of_ne (Ne.symm h3), Function.update_of_ne (Ne.symm h4)]

theorem plaquetteRealTrace_update_of_not_mem {M : ℕ} (U : GaugeConfig3 M)
    (p : Plaquette4D M) {e : Link4D M} (he : e ∉ plaquetteLinks p) (g : SU3) :
    plaquetteRealTrace (Function.update U e g) p = plaquetteRealTrace U p := by
  unfold plaquetteRealTrace
  rw [plaquetteHolonomy_update_of_not_mem U p he g]

/-- The `≤ 6` elementary plaquettes incident to link `e`. -/
def incidentPlaquettes {M : ℕ} [NeZero M] (e : Link4D M) : Finset (Plaquette4D M) :=
  Finset.univ.filter fun p => e ∈ plaquetteLinks p

theorem mem_incidentPlaquettes_iff {M : ℕ} [NeZero M] (e : Link4D M) (p : Plaquette4D M) :
    p ∈ incidentPlaquettes e ↔ e ∈ plaquetteLinks p := by
  simp [incidentPlaquettes]

theorem card_incidentPlaquettes_le_six {M : ℕ} [NeZero M] (e : Link4D M) :
    (incidentPlaquettes e).card ≤ 6 := by
  rcases e with ⟨x, μ⟩
  let cand : Finset (Fin 4 × Bool) := (Finset.univ.erase μ) ×ˢ (Finset.univ : Finset Bool)
  let mkRaw : Fin 4 × Bool → Site4D M × Fin 4 × Fin 4 := fun nb =>
    (if nb.2 then x else unShiftSite x nb.1, min μ nb.1, max μ nb.1)
  have hinj_val : Function.Injective (Subtype.val : Plaquette4D M → Site4D M × Fin 4 × Fin 4) :=
    Subtype.val_injective
  have hsub : (incidentPlaquettes (x, μ)).image Subtype.val ⊆ cand.image mkRaw := by
    intro raw hraw
    rcases Finset.mem_image.mp hraw with ⟨p, hp, rfl⟩
    have hmem : (x, μ) ∈ plaquetteLinks p := (mem_incidentPlaquettes_iff _ _).mp hp
    rcases p with ⟨⟨y, α₁, α₂⟩, hlt⟩
    unfold plaquetteLinks at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [Finset.mem_image]
    rcases hmem with h1 | h2 | h3 | h4
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      refine ⟨(α₂, true), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩,
        Finset.mem_univ _⟩, ?_⟩
      simp [mkRaw, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    · rcases Prod.mk.inj h2 with ⟨hy, rfl⟩
      have hy' : unShiftSite x α₁ = y := by rw [hy, unShiftSite_shiftSite]
      refine ⟨(α₁, false), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ _⟩,
        Finset.mem_univ _⟩, ?_⟩
      simp [mkRaw, hy', min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
    · rcases Prod.mk.inj h3 with ⟨hy, rfl⟩
      have hy' : unShiftSite x α₂ = y := by rw [hy, unShiftSite_shiftSite]
      refine ⟨(α₂, false), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩,
        Finset.mem_univ _⟩, ?_⟩
      simp [mkRaw, hy', min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    · rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
      refine ⟨(α₁, true), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ _⟩,
        Finset.mem_univ _⟩, ?_⟩
      simp [mkRaw, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
  have hcard_cand : cand.card = 6 := by
    dsimp [cand]
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ μ)]
    simp
  calc
    (incidentPlaquettes (x, μ)).card
        = ((incidentPlaquettes (x, μ)).image Subtype.val).card :=
          (Finset.card_image_of_injective _ hinj_val).symm
    _ ≤ (cand.image mkRaw).card := Finset.card_le_card hsub
    _ ≤ cand.card := Finset.card_image_le
    _ = 6 := hcard_cand

/-- Neighbor links `e' ≠ e` sharing at least one elementary plaquette with `e`. -/
def neighborLinks {M : ℕ} [NeZero M] (e : Link4D M) : Finset (Link4D M) :=
  (incidentPlaquettes e).biUnion fun p => (plaquetteLinks p).erase e

theorem card_neighborLinks_le_eighteen {M : ℕ} [NeZero M] (e : Link4D M) :
    (neighborLinks e).card ≤ 18 := by
  unfold neighborLinks
  calc
    ((incidentPlaquettes e).biUnion fun p => (plaquetteLinks p).erase e).card
        ≤ ∑ p ∈ incidentPlaquettes e, ((plaquetteLinks p).erase e).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ incidentPlaquettes e, 3 :=
        Finset.sum_le_sum fun p hp =>
          card_plaquetteLinks_erase_le_three p ((mem_incidentPlaquettes_iff e p).mp hp)
    _ = (incidentPlaquettes e).card * 3 := by simp
    _ ≤ 6 * 3 := Nat.mul_le_mul_right 3 (card_incidentPlaquettes_le_six e)
    _ = 18 := by norm_num

/-- Number of elementary plaquettes containing both `e` and `e'`. -/
def sharedIncidentCard {M : ℕ} [NeZero M] (e e' : Link4D M) : ℕ :=
  ((incidentPlaquettes e).filter fun p => e' ∈ plaquetteLinks p).card

theorem sharedIncidentCard_le_six {M : ℕ} [NeZero M] (e e' : Link4D M) :
    sharedIncidentCard e e' ≤ 6 :=
  (Finset.card_filter_le _ _).trans (card_incidentPlaquettes_le_six e)

theorem mem_neighborLinks_of_sharedIncidentCard_pos {M : ℕ} [NeZero M] {e e' : Link4D M}
    (hne : e' ≠ e) (hpos : 0 < sharedIncidentCard e e') :
    e' ∈ neighborLinks e := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hp
  unfold neighborLinks
  rw [Finset.mem_biUnion]
  exact ⟨p, hp.1, Finset.mem_erase.mpr ⟨hne, hp.2⟩⟩

theorem sum_sharedIncidentCard_le_eighteen {M : ℕ} [NeZero M] (e : Link4D M) :
    (∑ e' ∈ Finset.univ.erase e, sharedIncidentCard e e') ≤ 18 := by
  unfold sharedIncidentCard
  have hswap : (∑ e' ∈ Finset.univ.erase e,
      ((incidentPlaquettes e).filter fun p => e' ∈ plaquetteLinks p).card) =
      ∑ p ∈ incidentPlaquettes e, ((plaquetteLinks p).erase e).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext e'
    simp [Finset.mem_erase, and_comm]
  rw [hswap]
  calc
    (∑ p ∈ incidentPlaquettes e, ((plaquetteLinks p).erase e).card)
        ≤ ∑ _p ∈ incidentPlaquettes e, 3 :=
          Finset.sum_le_sum fun p hp =>
            card_plaquetteLinks_erase_le_three p ((mem_incidentPlaquettes_iff e p).mp hp)
    _ = (incidentPlaquettes e).card * 3 := by simp
    _ ≤ 6 * 3 := Nat.mul_le_mul_right 3 (card_incidentPlaquettes_le_six e)
    _ = 18 := by norm_num

/-- `r`-step ball around a seed link set `S₀` in the link-adjacency graph. -/
def linkBall {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) : ℕ → Finset (Link4D M)
  | 0 => S₀
  | r + 1 => linkBall S₀ r ∪ (linkBall S₀ r).biUnion neighborLinks

theorem subset_linkBall_succ {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) (r : ℕ) :
    linkBall S₀ r ⊆ linkBall S₀ (r + 1) :=
  Finset.subset_union_left

theorem linkBall_mono {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    linkBall S₀ r₁ ⊆ linkBall S₀ r₂ := by
  induction h with
  | refl => exact Subset.rfl
  | @step m _ ih => exact ih.trans (subset_linkBall_succ S₀ m)

theorem mem_linkBall_succ_of_neighbor {M : ℕ} [NeZero M] {S₀ : Finset (Link4D M)} {r : ℕ}
    {e e' : Link4D M} (he : e ∈ linkBall S₀ r) (he' : e' ∈ neighborLinks e) :
    e' ∈ linkBall S₀ (r + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, he'⟩)

theorem card_linkBall_le {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) :
    ∀ r : ℕ, (linkBall S₀ r).card ≤ S₀.card * 19 ^ r
  | 0 => by simp [linkBall]
  | r + 1 => by
    unfold linkBall
    calc
      (linkBall S₀ r ∪ (linkBall S₀ r).biUnion neighborLinks).card
          ≤ (linkBall S₀ r).card + ((linkBall S₀ r).biUnion neighborLinks).card :=
            Finset.card_union_le _ _
      _ ≤ (linkBall S₀ r).card + ∑ e ∈ linkBall S₀ r, (neighborLinks e).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (linkBall S₀ r).card + ∑ _e ∈ linkBall S₀ r, 18 :=
            Nat.add_le_add_left
              (Finset.sum_le_sum fun e _ => card_neighborLinks_le_eighteen e) _
      _ = (linkBall S₀ r).card * 19 := by simp; omega
      _ ≤ (S₀.card * 19 ^ r) * 19 := Nat.mul_le_mul_right 19 (card_linkBall_le S₀ r)
      _ = S₀.card * 19 ^ (r + 1) := by rw [pow_succ, Nat.mul_assoc]

/-- Plaquettes incident to at least one link in `linkBall S₀ r`. -/
def activePlaquettes {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) (r : ℕ) : Finset (Plaquette4D M) :=
  (linkBall S₀ r).biUnion incidentPlaquettes

theorem activePlaquettes_mono {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    activePlaquettes S₀ r₁ ⊆ activePlaquettes S₀ r₂ := by
  intro p hp
  rw [activePlaquettes, Finset.mem_biUnion] at hp ⊢
  rcases hp with ⟨e, he, hep⟩
  exact ⟨e, linkBall_mono S₀ h he, hep⟩

theorem card_activePlaquettes_le {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) (r : ℕ) :
    (activePlaquettes S₀ r).card ≤ 6 * S₀.card * 19 ^ r := by
  unfold activePlaquettes
  calc
    ((linkBall S₀ r).biUnion incidentPlaquettes).card
        ≤ ∑ e ∈ linkBall S₀ r, (incidentPlaquettes e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ linkBall S₀ r, 6 :=
        Finset.sum_le_sum fun e _ => card_incidentPlaquettes_le_six e
    _ = 6 * (linkBall S₀ r).card := by simp [Nat.mul_comm]
    _ ≤ 6 * (S₀.card * 19 ^ r) := Nat.mul_le_mul_left 6 (card_linkBall_le S₀ r)
    _ = 6 * S₀.card * 19 ^ r := by rw [Nat.mul_assoc]

/-- Computable `K`-capped shell distance from `S₀` (taking values in `0, …, K + 1`). -/
def boundedDist {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) : ℕ → Link4D M → ℕ
  | 0, e => if e ∈ S₀ then 0 else 1
  | K + 1, e => if e ∈ linkBall S₀ (K + 1) then boundedDist S₀ K e else K + 2

theorem boundedDist_le_succ {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) :
    ∀ (K : ℕ) (e : Link4D M), boundedDist S₀ K e ≤ K + 1
  | 0, e => by unfold boundedDist; split_ifs <;> omega
  | K + 1, e => by
    unfold boundedDist
    split_ifs
    · exact (boundedDist_le_succ S₀ K e).trans (Nat.le_succ _)
    · omega

theorem boundedDist_le_iff_mem_linkBall {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) :
    ∀ (K r : ℕ), r ≤ K → ∀ (e : Link4D M), boundedDist S₀ K e ≤ r ↔ e ∈ linkBall S₀ r
  | 0, r, hr, e => by
    have hr0 : r = 0 := by omega
    subst hr0
    unfold boundedDist linkBall
    split_ifs with h <;> simp [h]
  | K + 1, r, hr, e => by
    unfold boundedDist
    by_cases hrK : r ≤ K
    · split_ifs with hmem
      · exact boundedDist_le_iff_mem_linkBall S₀ K r hrK e
      · constructor
        · intro hle; omega
        · intro hmr; exact absurd (linkBall_mono S₀ (by omega) hmr) hmem
    · have hreq : r = K + 1 := by omega
      subst hreq
      split_ifs with hmem
      · simp [hmem, boundedDist_le_succ S₀ K e]
      · simp [hmem]

theorem boundedDist_eq_zero_of_mem {M : ℕ} [NeZero M] {S₀ : Finset (Link4D M)} (K : ℕ)
    {e : Link4D M} (he : e ∈ S₀) :
    boundedDist S₀ K e = 0 := by
  have hle : boundedDist S₀ K e ≤ 0 :=
    (boundedDist_le_iff_mem_linkBall S₀ K 0 (Nat.zero_le K) e).mpr he
  omega

theorem boundedDist_neighbor_le_succ {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) (K : ℕ)
    {e e' : Link4D M} (h : e' ∈ neighborLinks e) :
    boundedDist S₀ K e' ≤ boundedDist S₀ K e + 1 := by
  by_cases hlt : boundedDist S₀ K e < K
  · set r := boundedDist S₀ K e
    have he_mem : e ∈ linkBall S₀ r :=
      (boundedDist_le_iff_mem_linkBall S₀ K r (le_of_lt hlt) e).mp (le_refl r)
    have he'_mem : e' ∈ linkBall S₀ (r + 1) := mem_linkBall_succ_of_neighbor he_mem h
    exact (boundedDist_le_iff_mem_linkBall S₀ K (r + 1) hlt e').mpr he'_mem
  · have hbound := boundedDist_le_succ S₀ K e'
    omega

theorem le_boundedDist_of_not_mem_activePlaquettes {M : ℕ} [NeZero M] {S₀ : Finset (Link4D M)}
    {K r : ℕ} (hr : r ≤ K) {p : Plaquette4D M} (hp : p ∉ activePlaquettes S₀ r)
    {e : Link4D M} (he : e ∈ plaquetteLinks p) :
    r + 1 ≤ boundedDist S₀ K e := by
  by_contra hlt
  have hle : boundedDist S₀ K e ≤ r := by omega
  have he_ball : e ∈ linkBall S₀ r :=
    (boundedDist_le_iff_mem_linkBall S₀ K r hr e).mp hle
  apply hp
  rw [activePlaquettes, Finset.mem_biUnion]
  exact ⟨e, he_ball, (mem_incidentPlaquettes_iff e p).mpr he⟩

/-! ## Section 2: Inhomogeneous Shifted Gibbs Measure, Link Oscillation, and Conditional Operator -/

/-- Elementary exponential bound `e^x - 1 ≤ 3 x` for `0 ≤ x ≤ 1`. -/
theorem exp_sub_one_le_three_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 3 * x := by
  by_cases h0 : x = 0
  · subst h0; simp
  · have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hpos
      Real.continuous_exp.continuousOn (fun t _ => Real.hasDerivAt_exp t)
    rw [Real.exp_zero, sub_zero] at hc_eq
    have hc_mul : Real.exp c * x = Real.exp x - 1 :=
      (eq_div_iff (ne_of_gt hpos)).mp hc_eq
    have hexp1 : Real.exp 1 ≤ 3 := by
      have h56 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
        linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
      have hpow : ((5 / 6 : ℝ) ^ 6) ≤ Real.exp (-1 / 6) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) h56 6
      rw [← Real.exp_nat_mul] at hpow
      have hmul : (6 : ℕ) * (-1 / 6 : ℝ) = -1 := by norm_num
      rw [hmul, Real.exp_neg] at hpow
      have hpos_e : 0 < Real.exp 1 := Real.exp_pos 1
      have hmul2 := mul_le_mul_of_nonneg_right hpow (le_of_lt hpos_e)
      rw [inv_mul_cancel₀ (ne_of_gt hpos_e)] at hmul2
      linarith
    have hcle : Real.exp c ≤ 3 :=
      (Real.exp_le_exp.mpr ((le_of_lt hc_mem.2).trans hx1)).trans hexp1
    nlinarith

/-- Real-valued single-link Fubini decomposition on `configHaar3 M`. -/
theorem integral_configHaar3_real_eq_integral_update (M : ℕ) [NeZero M] (e₀ : Link4D M)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) :
    (∫ U : GaugeConfig3 M, F U ∂(configHaar3 M)) =
      ∫ U : GaugeConfig3 M,
        (∫ g : SU3, F (Function.update U e₀ g) ∂su3Haar) ∂(configHaar3 M) := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  have hFc : Continuous (fun U : GaugeConfig3 M => ((F U : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hF
  have hceq := integral_configHaar3_eq_integral_update M e₀ hFc
  have h1 : (∫ U : GaugeConfig3 M, ((F U : ℝ) : ℂ) ∂(configHaar3 M)).re =
      ∫ U : GaugeConfig3 M, F U ∂(configHaar3 M) := by
    have hint : Integrable (fun U : GaugeConfig3 M => ((F U : ℝ) : ℂ)) (configHaar3 M) :=
      hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa using (Complex.reCLM.integral_comp_comm hint).symm
  rw [← h1, hceq]
  have hinner_eq : ∀ U : GaugeConfig3 M,
      (∫ g : SU3, ((F (Function.update U e₀ g) : ℝ) : ℂ) ∂su3Haar) =
        (((∫ g : SU3, F (Function.update U e₀ g) ∂su3Haar : ℝ) : ℂ)) := fun _ =>
    integral_ofReal
  simp_rw [hinner_eq]
  have houter : (∫ U : GaugeConfig3 M,
      (((∫ g : SU3, F (Function.update U e₀ g) ∂su3Haar : ℝ) : ℂ)) ∂(configHaar3 M)) =
      (((∫ U : GaugeConfig3 M,
        (∫ g : SU3, F (Function.update U e₀ g) ∂su3Haar) ∂(configHaar3 M) : ℝ) : ℂ)) :=
    integral_ofReal
  rw [houter, Complex.ofReal_re]

/-- Continuity of parametric `su3Haar` integral `U ↦ ∫ g, Φ U g ∂su3Haar` for jointly continuous `Φ`. -/
theorem continuous_integral_su3Haar {M : ℕ} [NeZero M]
    {Φ : GaugeConfig3 M → SU3 → ℝ} (hΦ : Continuous (Function.uncurry Φ)) :
    Continuous (fun U : GaugeConfig3 M => ∫ g : SU3, Φ U g ∂su3Haar) := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  obtain ⟨p_max, _, hmax⟩ := (isCompact_univ : IsCompact (Set.univ : Set (GaugeConfig3 M × SU3))).exists_isMaxOn
    Set.univ_nonempty hΦ.abs.continuousOn
  set B : ℝ := |Function.uncurry Φ p_max|
  rw [continuous_iff_continuousAt]
  intro U₀
  refine continuousAt_of_dominated (bound := fun _ : SU3 => B) ?_ ?_ (integrable_const B) ?_
  · exact Filter.Eventually.of_forall fun U =>
      (hΦ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun U =>
      Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs]
        exact hmax (Set.mem_univ (U, g))
  · exact Filter.Eventually.of_forall fun g =>
      (hΦ.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Inhomogeneous shifted Boltzmann weight `exp(∑_p w(p) u(U_p))`. -/
noncomputable def inhomShiftedWeight {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ)
    (U : GaugeConfig3 M) : ℝ :=
  Real.exp (∑ p : Plaquette4D M, w p * plaquetteRealTrace U p)

theorem continuous_inhomShiftedWeight {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ) :
    Continuous (inhomShiftedWeight w) := by
  unfold inhomShiftedWeight
  exact Real.continuous_exp.comp
    (continuous_finsetSum Finset.univ fun p _ =>
      continuous_const.mul (continuous_plaquetteRealTrace p))

noncomputable def inhomPartition3 (M : ℕ) [NeZero M] (w : Plaquette4D M → ℝ) : ℝ :=
  ∫ U : GaugeConfig3 M, inhomShiftedWeight w U ∂(configHaar3 M)

theorem inhomPartition3_pos (M : ℕ) [NeZero M] (w : Plaquette4D M → ℝ) :
    0 < inhomPartition3 M w := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  set c : ℝ := Real.exp (-(∑ p : Plaquette4D M, |w p|))
  have hc_pos : 0 < c := Real.exp_pos _
  have hint : Integrable (inhomShiftedWeight w) (configHaar3 M) :=
    (continuous_inhomShiftedWeight w).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc_int : (∫ _U : GaugeConfig3 M, c ∂(configHaar3 M)) = c := by
    simp [Measure.real, measure_univ]
  have hle : c ≤ inhomPartition3 M w := by
    rw [← hc_int]
    refine integral_mono (integrable_const c) hint fun U => ?_
    unfold inhomShiftedWeight
    apply Real.exp_le_exp.mpr
    have habs : |∑ p : Plaquette4D M, w p * plaquetteRealTrace U p| ≤
        ∑ p : Plaquette4D M, |w p| := by
      calc
        |∑ p : Plaquette4D M, w p * plaquetteRealTrace U p|
            ≤ ∑ p : Plaquette4D M, |w p * plaquetteRealTrace U p| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Plaquette4D M, |w p| * 1 :=
              Finset.sum_le_sum fun p _ => by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (abs_plaquetteRealTrace_le_one U p) (abs_nonneg _)
        _ = ∑ p : Plaquette4D M, |w p| := by simp
    linarith [neg_abs_le (∑ p : Plaquette4D M, w p * plaquetteRealTrace U p)]
  exact lt_of_lt_of_le hc_pos hle

/-- Inhomogeneous shifted Gibbs expectation `⟨F⟩_{M, w}`. -/
noncomputable def inhomExpectation3 (M : ℕ) [NeZero M] (w : Plaquette4D M → ℝ)
    (F : GaugeConfig3 M → ℝ) : ℝ :=
  (∫ U : GaugeConfig3 M, F U * inhomShiftedWeight w U ∂(configHaar3 M)) /
    inhomPartition3 M w

theorem inhomExpectation3_const_coupling (M : ℕ) [NeZero M] (β : ℝ) (F : GaugeConfig3 M → ℝ) :
    inhomExpectation3 M (fun _ => β) F = wilsonExpectation3 M β F := by
  rw [wilsonExpectation3_eq_shifted]
  unfold inhomExpectation3 inhomPartition3 inhomShiftedWeight totalPlaquetteRealTrace
  have hpt : ∀ U : GaugeConfig3 M,
      (∑ p : Plaquette4D M, β * plaquetteRealTrace U p) =
        β * ∑ p : Plaquette4D M, plaquetteRealTrace U p := fun U =>
    (Finset.mul_sum Finset.univ (fun p => plaquetteRealTrace U p) β).symm
  simp_rw [hpt]

/-- Subset coupling profile `w(p) = β` for `p ∈ S` and `0` outside `S`. -/
def subsetCoupling {M : ℕ} (S : Finset (Plaquette4D M)) (β : ℝ) (p : Plaquette4D M) : ℝ :=
  if p ∈ S then β else 0

theorem inhomShiftedWeight_subsetCoupling {M : ℕ} [NeZero M] (S : Finset (Plaquette4D M)) (β : ℝ)
    (U : GaugeConfig3 M) :
    inhomShiftedWeight (subsetCoupling S β) U =
      Real.exp (β * subsetPlaquetteRealTrace S U) := by
  unfold inhomShiftedWeight subsetCoupling subsetPlaquetteRealTrace
  congr 1
  rw [Finset.mul_sum]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp

theorem inhomExpectation3_const_val (M : ℕ) [NeZero M] (w : Plaquette4D M → ℝ) (c : ℝ) :
    inhomExpectation3 M w (fun _ => c) = c := by
  unfold inhomExpectation3
  have hZ : (∫ U : GaugeConfig3 M, inhomShiftedWeight w U ∂(configHaar3 M)) =
      inhomPartition3 M w := rfl
  rw [integral_const_mul, hZ, mul_div_assoc, div_self (ne_of_gt (inhomPartition3_pos M w)),
    mul_one]

theorem abs_inhomExpectation3_le_of_forall {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) {B : ℝ}
    (hB : ∀ U : GaugeConfig3 M, |F U| ≤ B) :
    |inhomExpectation3 M w F| ≤ B := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  unfold inhomExpectation3
  have hZ_pos := inhomPartition3_pos M w
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  have hint_Fw : Integrable (fun U => |F U * inhomShiftedWeight w U|) (configHaar3 M) :=
    ((hF.mul (continuous_inhomShiftedWeight w)).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_Bw : Integrable (fun U => B * inhomShiftedWeight w U) (configHaar3 M) :=
    (continuous_const.mul (continuous_inhomShiftedWeight w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    |∫ U : GaugeConfig3 M, F U * inhomShiftedWeight w U ∂(configHaar3 M)|
        ≤ ∫ U : GaugeConfig3 M, |F U * inhomShiftedWeight w U| ∂(configHaar3 M) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ U : GaugeConfig3 M, B * inhomShiftedWeight w U ∂(configHaar3 M) := by
          refine integral_mono hint_Fw hint_Bw fun U => ?_
          have hw_pos : 0 < inhomShiftedWeight w U := Real.exp_pos _
          rw [abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_right (hB U) (le_of_lt hw_pos)
    _ = B * inhomPartition3 M w := integral_const_mul B _

theorem abs_inhomExpectation3_sub_same_le {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ)
    {F G : GaugeConfig3 M → ℝ} (hF : Continuous F) (hG : Continuous G) {B : ℝ}
    (hB : ∀ U : GaugeConfig3 M, |F U - G U| ≤ B) :
    |inhomExpectation3 M w F - inhomExpectation3 M w G| ≤ B := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  have hsub : inhomExpectation3 M w F - inhomExpectation3 M w G =
      inhomExpectation3 M w (fun U => F U - G U) := by
    unfold inhomExpectation3
    rw [← sub_div]
    congr 1
    have hiF : Integrable (fun U => F U * inhomShiftedWeight w U) (configHaar3 M) :=
      (hF.mul (continuous_inhomShiftedWeight w)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hiG : Integrable (fun U => G U * inhomShiftedWeight w U) (configHaar3 M) :=
      (hG.mul (continuous_inhomShiftedWeight w)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hiF hiG]
    congr 1; funext U; ring
  rw [hsub]
  exact abs_inhomExpectation3_le_of_forall w (hF.sub hG) hB

/-- Single-link oscillation `δ_e(F) = sup_{U, g₁, g₂} |F(U[e ↦ g₁]) - F(U[e ↦ g₂])|`. -/
noncomputable def linkOsc {M : ℕ} (e : Link4D M) (F : GaugeConfig3 M → ℝ) : ℝ :=
  sSup (Set.range fun p : GaugeConfig3 M × SU3 × SU3 =>
    |F (Function.update p.1 e p.2.1) - F (Function.update p.1 e p.2.2)|)

private theorem bddAbove_linkOsc_range {M : ℕ} (e : Link4D M)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) :
    BddAbove (Set.range fun p : GaugeConfig3 M × SU3 × SU3 =>
      |F (Function.update p.1 e p.2.1) - F (Function.update p.1 e p.2.2)|) := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  have hupd1 : Continuous (fun p : GaugeConfig3 M × SU3 × SU3 =>
      Function.update p.1 e p.2.1) := by
    rw [continuous_pi_iff]
    intro e'
    by_cases h : e' = e
    · subst h
      have : (fun p : GaugeConfig3 M × SU3 × SU3 => Function.update p.1 e' p.2.1 e') =
          fun p => p.2.1 := by funext p; simp
      rw [this]; exact continuous_fst.comp continuous_snd
    · have : (fun p : GaugeConfig3 M × SU3 × SU3 => Function.update p.1 e p.2.1 e') =
          fun p => p.1 e' := by funext p; simp [h]
      rw [this]; exact (continuous_apply e').comp continuous_fst
  have hupd2 : Continuous (fun p : GaugeConfig3 M × SU3 × SU3 =>
      Function.update p.1 e p.2.2) := by
    rw [continuous_pi_iff]
    intro e'
    by_cases h : e' = e
    · subst h
      have : (fun p : GaugeConfig3 M × SU3 × SU3 => Function.update p.1 e' p.2.2 e') =
          fun p => p.2.2 := by funext p; simp
      rw [this]; exact continuous_snd.comp continuous_snd
    · have : (fun p : GaugeConfig3 M × SU3 × SU3 => Function.update p.1 e p.2.2 e') =
          fun p => p.1 e' := by funext p; simp [h]
      rw [this]; exact (continuous_apply e').comp continuous_fst
  have hcont : Continuous (fun p : GaugeConfig3 M × SU3 × SU3 =>
      |F (Function.update p.1 e p.2.1) - F (Function.update p.1 e p.2.2)|) :=
    ((hF.comp hupd1).sub (hF.comp hupd2)).abs
  exact (isCompact_range hcont).bddAbove

theorem linkOsc_nonneg {M : ℕ} (e : Link4D M) {F : GaugeConfig3 M → ℝ} (hF : Continuous F) :
    0 ≤ linkOsc e F := by
  unfold linkOsc
  have h0 : (0 : ℝ) ∈ Set.range (fun p : GaugeConfig3 M × SU3 × SU3 =>
      |F (Function.update p.1 e p.2.1) - F (Function.update p.1 e p.2.2)|) :=
    ⟨(1, 1, 1), by simp⟩
  exact le_csSup (bddAbove_linkOsc_range e hF) h0

theorem abs_update_sub_le_linkOsc {M : ℕ} (e : Link4D M)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F)
    (U : GaugeConfig3 M) (g₁ g₂ : SU3) :
    |F (Function.update U e g₁) - F (Function.update U e g₂)| ≤ linkOsc e F :=
  le_csSup (bddAbove_linkOsc_range e hF) ⟨(U, g₁, g₂), rfl⟩

theorem linkOsc_le_of_forall {M : ℕ} (e : Link4D M) (F : GaugeConfig3 M → ℝ)
    {B : ℝ} (h : ∀ (U : GaugeConfig3 M) (g₁ g₂ : SU3),
      |F (Function.update U e g₁) - F (Function.update U e g₂)| ≤ B) :
    linkOsc e F ≤ B := by
  unfold linkOsc
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨U, g₁, g₂⟩, rfl⟩
  exact h U g₁ g₂

/-- Pointwise global variation bound `|F U - F V| ≤ ∑_e δ_e(F)`. -/
theorem abs_sub_le_sum_linkOsc {M : ℕ} [NeZero M] {F : GaugeConfig3 M → ℝ} (hF : Continuous F)
    (U V : GaugeConfig3 M) :
    |F U - F V| ≤ ∑ e : Link4D M, linkOsc e F := by
  have hfin : ∀ (S : Finset (Link4D M)) (W : GaugeConfig3 M),
      (∀ e ∉ S, U e = W e) →
      |F U - F W| ≤ ∑ e ∈ S, linkOsc e F := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro W hUW
      have hEq : U = W := funext fun e => hUW e (by simp)
      simp [hEq]
    | insert e₀ S he₀ ih =>
      intro W hUW
      let W' : GaugeConfig3 M := Function.update W e₀ (U e₀)
      have hUW' : ∀ e ∉ S, U e = W' e := by
        intro e heS
        by_cases he : e = e₀
        · subst he; simp [W']
        · simp [W', he, hUW e (by simp [he, heS])]
      have hstep : |F W' - F W| ≤ linkOsc e₀ F := by
        have hdiff : F W' - F W =
            F (Function.update W e₀ (U e₀)) - F (Function.update W e₀ (W e₀)) := by
          simp [W']
        rw [hdiff]
        exact abs_update_sub_le_linkOsc e₀ hF W (U e₀) (W e₀)
      rw [Finset.sum_insert he₀]
      calc
        |F U - F W| = |(F U - F W') + (F W' - F W)| := by ring_nf
        _ ≤ |F U - F W'| + |F W' - F W| := abs_add_le _ _
        _ ≤ (∑ e ∈ S, linkOsc e F) + linkOsc e₀ F := add_le_add (ih W' hUW') hstep
        _ = linkOsc e₀ F + ∑ e ∈ S, linkOsc e F := add_comm _ _
  exact hfin Finset.univ V (fun e he => absurd (Finset.mem_univ e) he)

theorem abs_sub_inhomExpectation3_le_sum_linkOsc {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) (U : GaugeConfig3 M) :
    |F U - inhomExpectation3 M w F| ≤ ∑ e : Link4D M, linkOsc e F := by
  have hconst := inhomExpectation3_const_val M w (F U)
  rw [← hconst]
  exact abs_inhomExpectation3_sub_same_le w continuous_const hF
    (fun V => abs_sub_le_sum_linkOsc hF U V)

/-- Local Boltzmann factor on link `e` keeping only `incidentPlaquettes e`. -/
noncomputable def localLinkWeight {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ) (e : Link4D M)
    (U : GaugeConfig3 M) (g : SU3) : ℝ :=
  Real.exp (∑ p ∈ incidentPlaquettes e, w p * plaquetteRealTrace (Function.update U e g) p)

theorem localLinkWeight_pos {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ) (e : Link4D M)
    (U : GaugeConfig3 M) (g : SU3) :
    0 < localLinkWeight w e U g :=
  Real.exp_pos _

theorem inhomShiftedWeight_update_eq_mul_local {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ)
    (e : Link4D M) (U : GaugeConfig3 M) (g : SU3) :
    inhomShiftedWeight w (Function.update U e g) =
      Real.exp (∑ p ∈ Finset.univ \ incidentPlaquettes e,
        w p * plaquetteRealTrace U p) * localLinkWeight w e U g := by
  unfold inhomShiftedWeight localLinkWeight
  rw [← Real.exp_add]
  congr 1
  rw [← Finset.sum_sdiff (Finset.subset_univ (incidentPlaquettes e))]
  refine congrArg (· + ∑ p ∈ incidentPlaquettes e,
    w p * plaquetteRealTrace (Function.update U e g) p) ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  have hnot : e ∉ plaquetteLinks p := by
    rw [Finset.mem_sdiff, mem_incidentPlaquettes_iff] at hp
    exact hp.2
  rw [plaquetteRealTrace_update_of_not_mem U p hnot g]

/-- Single-link conditional Gibbs expectation operator `𝔼_{w, e} F`. -/
noncomputable def condLinkOp {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ) (e : Link4D M)
    (F : GaugeConfig3 M → ℝ) (U : GaugeConfig3 M) : ℝ :=
  (∫ g : SU3, F (Function.update U e g) * localLinkWeight w e U g ∂su3Haar) /
    (∫ g : SU3, localLinkWeight w e U g ∂su3Haar)

private theorem continuous_uncurry_update {M : ℕ} (e : Link4D M) :
    Continuous (fun p : GaugeConfig3 M × SU3 => Function.update p.1 e p.2) := by
  rw [continuous_pi_iff]
  intro e'
  by_cases h : e' = e
  · subst h
    have : (fun p : GaugeConfig3 M × SU3 => Function.update p.1 e' p.2 e') = Prod.snd := by
      funext p; simp
    rw [this]; exact continuous_snd
  · have : (fun p : GaugeConfig3 M × SU3 => Function.update p.1 e p.2 e') =
        fun p => p.1 e' := by funext p; simp [h]
    rw [this]; exact (continuous_apply e').comp continuous_fst

theorem localLinkWeight_den_pos {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ) (e : Link4D M)
    (U : GaugeConfig3 M) :
    0 < ∫ g : SU3, localLinkWeight w e U g ∂su3Haar := by
  set c : ℝ := Real.exp (-(∑ p ∈ incidentPlaquettes e, |w p|))
  have hc_pos : 0 < c := Real.exp_pos _
  have hcont : Continuous (fun g : SU3 => localLinkWeight w e U g) := by
    unfold localLinkWeight
    exact Real.continuous_exp.comp
      (continuous_finsetSum (incidentPlaquettes e) fun p _ =>
        continuous_const.mul
          ((continuous_plaquetteRealTrace p).comp (continuous_const.update e continuous_id)))
  have hint : Integrable (fun g : SU3 => localLinkWeight w e U g) su3Haar :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc_int : (∫ _g : SU3, c ∂su3Haar) = c := by simp [Measure.real, measure_univ]
  have hle : c ≤ ∫ g : SU3, localLinkWeight w e U g ∂su3Haar := by
    rw [← hc_int]
    refine integral_mono (integrable_const c) hint fun g => ?_
    unfold localLinkWeight
    apply Real.exp_le_exp.mpr
    have habs : |∑ p ∈ incidentPlaquettes e,
        w p * plaquetteRealTrace (Function.update U e g) p| ≤
        ∑ p ∈ incidentPlaquettes e, |w p| := by
      calc
        |∑ p ∈ incidentPlaquettes e, w p * plaquetteRealTrace (Function.update U e g) p|
            ≤ ∑ p ∈ incidentPlaquettes e, |w p * plaquetteRealTrace (Function.update U e g) p| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ incidentPlaquettes e, |w p| * 1 :=
              Finset.sum_le_sum fun p _ => by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (abs_plaquetteRealTrace_le_one _ p) (abs_nonneg _)
        _ = ∑ p ∈ incidentPlaquettes e, |w p| := by simp
    linarith [neg_abs_le (∑ p ∈ incidentPlaquettes e,
      w p * plaquetteRealTrace (Function.update U e g) p)]
  exact lt_of_lt_of_le hc_pos hle

theorem continuous_condLinkOp {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ) (e : Link4D M)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) :
    Continuous (condLinkOp w e F) := by
  unfold condLinkOp
  have hupd := continuous_uncurry_update (M := M) e
  have hw : Continuous (Function.uncurry (localLinkWeight w e)) := by
    change Continuous (fun p : GaugeConfig3 M × SU3 => localLinkWeight w e p.1 p.2)
    unfold localLinkWeight
    exact Real.continuous_exp.comp
      (continuous_finsetSum (incidentPlaquettes e) fun p _ =>
        continuous_const.mul ((continuous_plaquetteRealTrace p).comp hupd))
  have hnum_u : Continuous (Function.uncurry fun U g =>
      F (Function.update U e g) * localLinkWeight w e U g) :=
    (hF.comp hupd).mul hw
  exact (continuous_integral_su3Haar hnum_u).div
    (continuous_integral_su3Haar hw)
    (fun U => ne_of_gt (localLinkWeight_den_pos w e U))

theorem condLinkOp_update_self {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ) (e : Link4D M)
    (F : GaugeConfig3 M → ℝ) (U : GaugeConfig3 M) (h : SU3) :
    condLinkOp w e F (Function.update U e h) = condLinkOp w e F U := by
  unfold condLinkOp localLinkWeight
  simp only [Function.update_idem]

theorem linkOsc_self_condLinkOp {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ) (e : Link4D M)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) :
    linkOsc e (condLinkOp w e F) = 0 := by
  apply le_antisymm
  · refine linkOsc_le_of_forall e (condLinkOp w e F) fun U g₁ g₂ => ?_
    rw [condLinkOp_update_self, condLinkOp_update_self, sub_self, abs_zero]
  · exact linkOsc_nonneg e (continuous_condLinkOp w e hF)

/-- Gibbs invariance of `condLinkOp`: `⟨𝔼_{w, e} F⟩_{M, w} = ⟨F⟩_{M, w}`. -/
theorem inhomExpectation3_condLinkOp {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ) (e : Link4D M)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) :
    inhomExpectation3 M w (condLinkOp w e F) = inhomExpectation3 M w F := by
  unfold inhomExpectation3
  congr 1
  have hF_int := integral_configHaar3_real_eq_integral_update M e
    (F := fun U => F U * inhomShiftedWeight w U)
    (hF.mul (continuous_inhomShiftedWeight w))
  have hC_int := integral_configHaar3_real_eq_integral_update M e
    (F := fun U => condLinkOp w e F U * inhomShiftedWeight w U)
    ((continuous_condLinkOp w e hF).mul (continuous_inhomShiftedWeight w))
  rw [hC_int, hF_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp_rw [condLinkOp_update_self, inhomShiftedWeight_update_eq_mul_local w e U]
  set R_rest : ℝ := Real.exp (∑ p ∈ Finset.univ \ incidentPlaquettes e,
    w p * plaquetteRealTrace U p)
  have hden_ne : (∫ g : SU3, localLinkWeight w e U g ∂su3Haar) ≠ 0 :=
    ne_of_gt (localLinkWeight_den_pos w e U)
  have hlhs : (∫ g : SU3, condLinkOp w e F U * (R_rest * localLinkWeight w e U g) ∂su3Haar) =
      (condLinkOp w e F U * R_rest) * ∫ g : SU3, localLinkWeight w e U g ∂su3Haar := by
    have : (fun g : SU3 => condLinkOp w e F U * (R_rest * localLinkWeight w e U g)) =
        fun g => (condLinkOp w e F U * R_rest) * localLinkWeight w e U g := by
      funext g; ring
    rw [this, integral_const_mul]
  have hrhs : (∫ g : SU3, F (Function.update U e g) * (R_rest * localLinkWeight w e U g) ∂su3Haar) =
      R_rest * ∫ g : SU3, F (Function.update U e g) * localLinkWeight w e U g ∂su3Haar := by
    have : (fun g : SU3 => F (Function.update U e g) * (R_rest * localLinkWeight w e U g)) =
        fun g => R_rest * (F (Function.update U e g) * localLinkWeight w e U g) := by
      funext g; ring
    rw [this, integral_const_mul]
  rw [hlhs, hrhs]
  unfold condLinkOp
  field_simp [hden_ne]

/-- Elementary ratio-perturbation bound on `su3Haar` for two positive continuous densities
satisfying `e^{-η} W₂(g) ≤ W₁(g) ≤ e^η W₂(g)`. -/
private theorem abs_weighted_su3_ratio_sub_le {h W₁ W₂ : SU3 → ℝ}
    (hh : Continuous h) (hW₁ : Continuous W₁) (hW₂ : Continuous W₂)
    (hW₁_pos : ∀ g, 0 < W₁ g) (hW₂_pos : ∀ g, 0 < W₂ g)
    {η oscB : ℝ}
    (hosc : ∀ g₁ g₂ : SU3, |h g₁ - h g₂| ≤ oscB)
    (hratio₁ : ∀ g, W₁ g ≤ Real.exp η * W₂ g)
    (hratio₂ : ∀ g, W₂ g ≤ Real.exp η * W₁ g) :
    |(∫ g, h g * W₁ g ∂su3Haar) / (∫ g, W₁ g ∂su3Haar) -
     (∫ g, h g * W₂ g ∂su3Haar) / (∫ g, W₂ g ∂su3Haar)| ≤
      (Real.exp (2 * η) - 1) * oscB := by
  obtain ⟨g₀, _, hg₀_min⟩ := (isCompact_univ : IsCompact (Set.univ : Set SU3)).exists_isMinOn
    Set.univ_nonempty hh.continuousOn
  set m : ℝ := h g₀
  have hm_le : ∀ g : SU3, 0 ≤ h g - m := fun g => sub_nonneg.mpr (hg₀_min (Set.mem_univ g))
  have hm_ub : ∀ g : SU3, h g - m ≤ oscB := fun g =>
    (le_abs_self _).trans (hosc g g₀)
  have hint : ∀ {f : SU3 → ℝ}, Continuous f → Integrable f su3Haar := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hden_pos : ∀ {W : SU3 → ℝ}, Continuous W → (∀ g, 0 < W g) →
      0 < ∫ g, W g ∂su3Haar := by
    intro W hWc hWp
    obtain ⟨gm, _, hgm⟩ := (isCompact_univ : IsCompact (Set.univ : Set SU3)).exists_isMinOn
      Set.univ_nonempty hWc.continuousOn
    have hc_pos : 0 < W gm := hWp gm
    have hc_int : (∫ _g : SU3, W gm ∂su3Haar) = W gm := by simp [Measure.real, measure_univ]
    refine lt_of_lt_of_le hc_pos ?_
    rw [← hc_int]
    exact integral_mono (integrable_const _) (hint hWc) fun g => hgm (Set.mem_univ g)
  have hd1 := hden_pos hW₁ hW₁_pos
  have hd2 := hden_pos hW₂ hW₂_pos
  have hshift : ∀ {W : SU3 → ℝ} (hWc : Continuous W) (hd : 0 < ∫ g, W g ∂su3Haar),
      (∫ g, h g * W g ∂su3Haar) / (∫ g, W g ∂su3Haar) =
        m + (∫ g, (h g - m) * W g ∂su3Haar) / (∫ g, W g ∂su3Haar) := by
    intro W hWc hd
    have hpt : (fun g : SU3 => h g * W g) = fun g => m * W g + (h g - m) * W g := by
      funext g; ring
    rw [hpt, integral_add (f := fun g => m * W g) (g := fun g => (h g - m) * W g)
      (hint (continuous_const.mul hWc)) (hint ((hh.sub continuous_const).mul hWc)),
      integral_const_mul, add_div, mul_div_assoc, div_self (ne_of_gt hd), mul_one]
  -- One-sided bound parameterized symmetrically in `(A, B)`:
  have hone : ∀ {A B : SU3 → ℝ} (hAc : Continuous A) (hBc : Continuous B)
      (hAp : ∀ g, 0 < A g) (hBp : ∀ g, 0 < B g)
      (hdA : 0 < ∫ g, A g ∂su3Haar) (hdB : 0 < ∫ g, B g ∂su3Haar)
      (hAB : ∀ g, A g ≤ Real.exp η * B g) (hBA : ∀ g, B g ≤ Real.exp η * A g),
      (∫ g, (h g - m) * A g ∂su3Haar) / (∫ g, A g ∂su3Haar) -
        (∫ g, (h g - m) * B g ∂su3Haar) / (∫ g, B g ∂su3Haar) ≤
        (Real.exp (2 * η) - 1) * oscB := by
    intro A B hAc hBc hAp hBp hdA hdB hAB hBA
    have hnum_le : (∫ g, (h g - m) * A g ∂su3Haar) ≤
        Real.exp η * ∫ g, (h g - m) * B g ∂su3Haar := by
      rw [← integral_const_mul]
      refine integral_mono (hint ((hh.sub continuous_const).mul hAc))
        (hint (continuous_const.mul ((hh.sub continuous_const).mul hBc))) fun g => ?_
      calc
        (h g - m) * A g ≤ (h g - m) * (Real.exp η * B g) :=
          mul_le_mul_of_nonneg_left (hAB g) (hm_le g)
        _ = Real.exp η * ((h g - m) * B g) := by ring
    have hden_ge : Real.exp (-η) * (∫ g, B g ∂su3Haar) ≤ ∫ g, A g ∂su3Haar := by
      rw [← integral_const_mul]
      refine integral_mono (hint (continuous_const.mul hBc)) (hint hAc) fun g => ?_
      have h1 := mul_le_mul_of_nonneg_left (hBA g) (le_of_lt (Real.exp_pos (-η)))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
      exact h1
    have hnumB_nn : 0 ≤ ∫ g, (h g - m) * B g ∂su3Haar :=
      integral_nonneg fun g => mul_nonneg (hm_le g) (le_of_lt (hBp g))
    have hnumB_ub : (∫ g, (h g - m) * B g ∂su3Haar) / (∫ g, B g ∂su3Haar) ≤ oscB := by
      rw [div_le_iff₀ hdB, ← integral_const_mul]
      exact integral_mono (hint ((hh.sub continuous_const).mul hBc))
        (hint (continuous_const.mul hBc)) fun g =>
          mul_le_mul_of_nonneg_right (hm_ub g) (le_of_lt (hBp g))
    have hquot : (∫ g, (h g - m) * A g ∂su3Haar) / (∫ g, A g ∂su3Haar) ≤
        Real.exp (2 * η) * ((∫ g, (h g - m) * B g ∂su3Haar) / (∫ g, B g ∂su3Haar)) := by
      have hd_pos : 0 < Real.exp (-η) * ∫ g, B g ∂su3Haar :=
        mul_pos (Real.exp_pos _) hdB
      calc
        (∫ g, (h g - m) * A g ∂su3Haar) / (∫ g, A g ∂su3Haar)
            ≤ (Real.exp η * ∫ g, (h g - m) * B g ∂su3Haar) /
                (Real.exp (-η) * ∫ g, B g ∂su3Haar) :=
              div_le_div₀ (mul_nonneg (le_of_lt (Real.exp_pos η)) hnumB_nn)
                hnum_le hd_pos hden_ge
        _ = (Real.exp η / Real.exp (-η)) *
              ((∫ g, (h g - m) * B g ∂su3Haar) / (∫ g, B g ∂su3Haar)) :=
              (div_mul_div_comm _ _ _ _).symm
        _ = Real.exp (2 * η) *
              ((∫ g, (h g - m) * B g ∂su3Haar) / (∫ g, B g ∂su3Haar)) := by
              have hexp_div : Real.exp η / Real.exp (-η) = Real.exp (2 * η) := by
                rw [← Real.exp_sub]; congr 1; ring
              rw [hexp_div]
    have h2η_nn : 0 ≤ Real.exp (2 * η) - 1 := by
      by_cases hη0 : 0 ≤ 2 * η
      · linarith [Real.one_le_exp hη0]
      · exfalso
        have hlt1 : Real.exp η < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hpos1 := hW₁_pos 1
        have hle1 := (hratio₁ 1).trans
          (mul_le_mul_of_nonneg_left (hratio₂ 1) (le_of_lt (Real.exp_pos η)))
        have hexp2 : Real.exp η * (Real.exp η * W₁ 1) < 1 * (1 * W₁ 1) :=
          mul_lt_mul hlt1 (le_of_lt (mul_lt_mul_of_pos_right hlt1 hpos1))
            (mul_pos (Real.exp_pos η) hpos1) zero_le_one
        linarith
    calc
      (∫ g, (h g - m) * A g ∂su3Haar) / (∫ g, A g ∂su3Haar) -
          (∫ g, (h g - m) * B g ∂su3Haar) / (∫ g, B g ∂su3Haar)
          ≤ (Real.exp (2 * η) - 1) *
              ((∫ g, (h g - m) * B g ∂su3Haar) / (∫ g, B g ∂su3Haar)) := by linarith
      _ ≤ (Real.exp (2 * η) - 1) * oscB :=
          mul_le_mul_of_nonneg_left hnumB_ub h2η_nn
  rw [hshift hW₁ hd1, hshift hW₂ hd2, add_sub_add_left_eq_sub, abs_le]
  refine ⟨?_, hone hW₁ hW₂ hW₁_pos hW₂_pos hd1 hd2 hratio₁ hratio₂⟩
  linarith [hone hW₂ hW₁ hW₂_pos hW₁_pos hd2 hd1 hratio₂ hratio₁]

/-- Off-diagonal oscillation bound for `condLinkOp`:
for `e' ≠ e` and `∀ p, |w p| ≤ β_max` with `0 ≤ β_max ≤ 1 / 24`,
`linkOsc e' (condLinkOp w e F) ≤ linkOsc e' F + 12 * (sharedIncidentCard e e' : ℝ) * β_max * linkOsc e F`. -/
theorem linkOsc_ne_condLinkOp_le {M : ℕ} [NeZero M] (w : Plaquette4D M → ℝ)
    {β_max : ℝ} (hβ_nn : 0 ≤ β_max) (hβ_ub : β_max ≤ 1 / 24)
    (hw : ∀ p : Plaquette4D M, |w p| ≤ β_max)
    {e e' : Link4D M} (hne : e' ≠ e)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) :
    linkOsc e' (condLinkOp w e F) ≤
      linkOsc e' F + 12 * (sharedIncidentCard e e' : ℝ) * β_max * linkOsc e F := by
  refine linkOsc_le_of_forall e' (condLinkOp w e F) fun U h₁ h₂ => ?_
  set U₁ : GaugeConfig3 M := Function.update U e' h₁
  set U₂ : GaugeConfig3 M := Function.update U e' h₂
  set f₁ : SU3 → ℝ := fun g => F (Function.update U₁ e g)
  set f₂ : SU3 → ℝ := fun g => F (Function.update U₂ e g)
  set W₁ : SU3 → ℝ := fun g => localLinkWeight w e U₁ g
  set W₂ : SU3 → ℝ := fun g => localLinkWeight w e U₂ g
  have hf₁c : Continuous f₁ := hF.comp (continuous_const.update e continuous_id)
  have hf₂c : Continuous f₂ := hF.comp (continuous_const.update e continuous_id)
  have hW₁c : Continuous W₁ := by
    unfold W₁ localLinkWeight
    exact Real.continuous_exp.comp
      (continuous_finsetSum (incidentPlaquettes e) fun p _ =>
        continuous_const.mul ((continuous_plaquetteRealTrace p).comp
          (continuous_const.update e continuous_id)))
  have hW₂c : Continuous W₂ := by
    unfold W₂ localLinkWeight
    exact Real.continuous_exp.comp
      (continuous_finsetSum (incidentPlaquettes e) fun p _ =>
        continuous_const.mul ((continuous_plaquetteRealTrace p).comp
          (continuous_const.update e continuous_id)))
  have hint : ∀ {q : SU3 → ℝ}, Continuous q → Integrable q su3Haar := fun hq =>
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- First triangle piece: `|(∫ (f₁ - f₂) W₁) / (∫ W₁)| ≤ linkOsc e' F`
  have hdiff_f : ∀ g : SU3, |f₁ g - f₂ g| ≤ linkOsc e' F := by
    intro g
    have hc1 : Function.update U₁ e g = Function.update (Function.update U e g) e' h₁ :=
      Function.update_comm hne h₁ g U
    have hc2 : Function.update U₂ e g = Function.update (Function.update U e g) e' h₂ :=
      Function.update_comm hne h₂ g U
    dsimp [f₁, f₂]
    rw [hc1, hc2]
    exact abs_update_sub_le_linkOsc e' hF (Function.update U e g) h₁ h₂
  have hd1_pos : 0 < ∫ g, W₁ g ∂su3Haar := localLinkWeight_den_pos w e U₁
  have hpiece1 : |(∫ g, f₁ g * W₁ g ∂su3Haar) / (∫ g, W₁ g ∂su3Haar) -
      (∫ g, f₂ g * W₁ g ∂su3Haar) / (∫ g, W₁ g ∂su3Haar)| ≤ linkOsc e' F := by
    rw [← sub_div, abs_div, abs_of_pos hd1_pos, div_le_iff₀ hd1_pos]
    have hsub : (∫ g, f₁ g * W₁ g ∂su3Haar) - (∫ g, f₂ g * W₁ g ∂su3Haar) =
        ∫ g, (f₁ g - f₂ g) * W₁ g ∂su3Haar := by
      rw [← integral_sub (f := fun g => f₁ g * W₁ g) (g := fun g => f₂ g * W₁ g)
        (hint (hf₁c.mul hW₁c)) (hint (hf₂c.mul hW₁c))]
      congr 1; funext g; ring
    rw [hsub]
    calc
      |∫ g, (f₁ g - f₂ g) * W₁ g ∂su3Haar|
          ≤ ∫ g, |(f₁ g - f₂ g) * W₁ g| ∂su3Haar := abs_integral_le_integral_abs
      _ ≤ ∫ g, linkOsc e' F * W₁ g ∂su3Haar := by
            refine integral_mono (hint ((hf₁c.sub hf₂c).mul hW₁c).abs)
              (hint (continuous_const.mul hW₁c)) fun g => ?_
            rw [abs_mul, abs_of_pos (localLinkWeight_pos w e U₁ g)]
            exact mul_le_mul_of_nonneg_right (hdiff_f g)
              (le_of_lt (localLinkWeight_pos w e U₁ g))
      _ = linkOsc e' F * ∫ g, W₁ g ∂su3Haar := integral_const_mul _ _
  -- Second triangle piece: weight perturbation `W₁` vs `W₂` controlled by `sharedIncidentCard e e'`
  set η : ℝ := 2 * (sharedIncidentCard e e' : ℝ) * β_max
  have hexp_diff : ∀ g : SU3,
      |(∑ p ∈ incidentPlaquettes e, w p * plaquetteRealTrace (Function.update U₁ e g) p) -
       (∑ p ∈ incidentPlaquettes e, w p * plaquetteRealTrace (Function.update U₂ e g) p)| ≤ η := by
    intro g
    rw [← Finset.sum_sub_distrib]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := incidentPlaquettes e)
      (p := fun p : Plaquette4D M => e' ∈ plaquetteLinks p)
      (f := fun p => w p * plaquetteRealTrace (Function.update U₁ e g) p -
        w p * plaquetteRealTrace (Function.update U₂ e g) p)).symm
    rw [hsplit]
    have hrest0 : (∑ p ∈ (incidentPlaquettes e).filter (fun p => e' ∉ plaquetteLinks p),
        (w p * plaquetteRealTrace (Function.update U₁ e g) p -
         w p * plaquetteRealTrace (Function.update U₂ e g) p)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : e' ∉ plaquetteLinks p := (Finset.mem_filter.mp hp).2
      have hc1 : Function.update U₁ e g = Function.update (Function.update U e g) e' h₁ :=
        Function.update_comm hne h₁ g U
      have hc2 : Function.update U₂ e g = Function.update (Function.update U e g) e' h₂ :=
        Function.update_comm hne h₂ g U
      rw [hc1, hc2, plaquetteRealTrace_update_of_not_mem _ p hnot h₁,
        plaquetteRealTrace_update_of_not_mem _ p hnot h₂, sub_self]
    rw [hrest0, add_zero]
    calc
      |∑ p ∈ (incidentPlaquettes e).filter (fun p => e' ∈ plaquetteLinks p),
          (w p * plaquetteRealTrace (Function.update U₁ e g) p -
           w p * plaquetteRealTrace (Function.update U₂ e g) p)|
          ≤ ∑ p ∈ (incidentPlaquettes e).filter (fun p => e' ∈ plaquetteLinks p),
              |w p * (plaquetteRealTrace (Function.update U₁ e g) p -
                plaquetteRealTrace (Function.update U₂ e g) p)| := by
            simp_rw [← mul_sub]
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ (incidentPlaquettes e).filter (fun p => e' ∈ plaquetteLinks p), (2 * β_max) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul]
            have htr2 : |plaquetteRealTrace (Function.update U₁ e g) p -
                plaquetteRealTrace (Function.update U₂ e g) p| ≤ 2 := by
              calc
                |plaquetteRealTrace (Function.update U₁ e g) p -
                    plaquetteRealTrace (Function.update U₂ e g) p|
                    ≤ |plaquetteRealTrace (Function.update U₁ e g) p| +
                        |plaquetteRealTrace (Function.update U₂ e g) p| := abs_sub _ _
                _ ≤ 1 + 1 := add_le_add (abs_plaquetteRealTrace_le_one _ p)
                      (abs_plaquetteRealTrace_le_one _ p)
                _ = 2 := by norm_num
            calc
              |w p| * |plaquetteRealTrace (Function.update U₁ e g) p -
                  plaquetteRealTrace (Function.update U₂ e g) p|
                  ≤ β_max * 2 := mul_le_mul (hw p) htr2 (abs_nonneg _) hβ_nn
              _ = 2 * β_max := by ring
      _ = η := by simp [sharedIncidentCard, η]; ring
  have hW_rat1 : ∀ g : SU3, W₁ g ≤ Real.exp η * W₂ g := by
    intro g
    dsimp [W₁, W₂, localLinkWeight]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (hexp_diff g)).2]
  have hW_rat2 : ∀ g : SU3, W₂ g ≤ Real.exp η * W₁ g := by
    intro g
    dsimp [W₁, W₂, localLinkWeight]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (hexp_diff g)).1]
  have hpiece2 := abs_weighted_su3_ratio_sub_le hf₂c hW₁c hW₂c
    (localLinkWeight_pos w e U₁) (localLinkWeight_pos w e U₂)
    (fun g₁ g₂ => abs_update_sub_le_linkOsc e hF U₂ g₁ g₂)
    hW_rat1 hW_rat2
  have h2η_nn : 0 ≤ 2 * η := by dsimp [η]; positivity
  have h2η_le1 : 2 * η ≤ 1 := by
    have h6 : (sharedIncidentCard e e' : ℝ) ≤ 6 := by
      exact_mod_cast sharedIncidentCard_le_six e e'
    dsimp [η]; nlinarith
  have hexp_bound : Real.exp (2 * η) - 1 ≤ 12 * (sharedIncidentCard e e' : ℝ) * β_max := by
    have h3 := exp_sub_one_le_three_mul h2η_nn h2η_le1
    dsimp [η] at h3
    linarith
  have hpiece2' : |(∫ g, f₂ g * W₁ g ∂su3Haar) / (∫ g, W₁ g ∂su3Haar) -
      (∫ g, f₂ g * W₂ g ∂su3Haar) / (∫ g, W₂ g ∂su3Haar)| ≤
      12 * (sharedIncidentCard e e' : ℝ) * β_max * linkOsc e F :=
    hpiece2.trans (mul_le_mul_of_nonneg_right hexp_bound (linkOsc_nonneg e hF))
  unfold condLinkOp
  change |(∫ g, f₁ g * W₁ g ∂su3Haar) / (∫ g, W₁ g ∂su3Haar) -
      (∫ g, f₂ g * W₂ g ∂su3Haar) / (∫ g, W₂ g ∂su3Haar)| ≤ _
  calc
    |(∫ g, f₁ g * W₁ g ∂su3Haar) / (∫ g, W₁ g ∂su3Haar) -
        (∫ g, f₂ g * W₂ g ∂su3Haar) / (∫ g, W₂ g ∂su3Haar)|
        ≤ |(∫ g, f₁ g * W₁ g ∂su3Haar) / (∫ g, W₁ g ∂su3Haar) -
            (∫ g, f₂ g * W₁ g ∂su3Haar) / (∫ g, W₁ g ∂su3Haar)| +
          |(∫ g, f₂ g * W₁ g ∂su3Haar) / (∫ g, W₁ g ∂su3Haar) -
            (∫ g, f₂ g * W₂ g ∂su3Haar) / (∫ g, W₂ g ∂su3Haar)| :=
          abs_sub_le _ _ _
    _ ≤ linkOsc e' F + 12 * (sharedIncidentCard e e' : ℝ) * β_max * linkOsc e F :=
          add_le_add hpiece1 hpiece2'

theorem condLinkOp_eq_of_not_mem_plaquetteLinks {M : ℕ} [NeZero M]
    {w₁ w₂ : Plaquette4D M → ℝ} {p₀ : Plaquette4D M}
    (hdiff : ∀ p ≠ p₀, w₁ p = w₂ p) {e : Link4D M} (he : e ∉ plaquetteLinks p₀)
    (F : GaugeConfig3 M → ℝ) (U : GaugeConfig3 M) :
    condLinkOp w₁ e F U = condLinkOp w₂ e F U := by
  have hloc : ∀ g : SU3, localLinkWeight w₁ e U g = localLinkWeight w₂ e U g := by
    intro g
    unfold localLinkWeight
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_ne : p ≠ p₀ := fun h => by
      subst h
      exact he ((mem_incidentPlaquettes_iff e p).mp hp)
    rw [hdiff p hp_ne]
  unfold condLinkOp
  simp_rw [hloc]

theorem abs_condLinkOp_sub_single_plaquette_le {M : ℕ} [NeZero M]
    {w₁ w₂ : Plaquette4D M → ℝ} {p₀ : Plaquette4D M}
    (hdiff : ∀ p ≠ p₀, w₁ p = w₂ p)
    (hΔ : |w₁ p₀ - w₂ p₀| ≤ 1 / 4)
    (e : Link4D M) {F : GaugeConfig3 M → ℝ} (hF : Continuous F) (U : GaugeConfig3 M) :
    |condLinkOp w₁ e F U - condLinkOp w₂ e F U| ≤
      12 * |w₁ p₀ - w₂ p₀| * linkOsc e F := by
  set η : ℝ := 2 * |w₁ p₀ - w₂ p₀|
  set h : SU3 → ℝ := fun g => F (Function.update U e g)
  set W₁ : SU3 → ℝ := fun g => localLinkWeight w₁ e U g
  set W₂ : SU3 → ℝ := fun g => localLinkWeight w₂ e U g
  have hhc : Continuous h := hF.comp (continuous_const.update e continuous_id)
  have hW₁c : Continuous W₁ := by
    unfold W₁ localLinkWeight
    exact Real.continuous_exp.comp
      (continuous_finsetSum (incidentPlaquettes e) fun p _ =>
        continuous_const.mul ((continuous_plaquetteRealTrace p).comp
          (continuous_const.update e continuous_id)))
  have hW₂c : Continuous W₂ := by
    unfold W₂ localLinkWeight
    exact Real.continuous_exp.comp
      (continuous_finsetSum (incidentPlaquettes e) fun p _ =>
        continuous_const.mul ((continuous_plaquetteRealTrace p).comp
          (continuous_const.update e continuous_id)))
  have hexp_diff : ∀ g : SU3,
      |(∑ p ∈ incidentPlaquettes e, w₁ p * plaquetteRealTrace (Function.update U e g) p) -
       (∑ p ∈ incidentPlaquettes e, w₂ p * plaquetteRealTrace (Function.update U e g) p)| ≤ η := by
    intro g
    rw [← Finset.sum_sub_distrib]
    by_cases hp₀ : p₀ ∈ incidentPlaquettes e
    · rw [Finset.sum_eq_single p₀]
      · rw [← sub_mul, abs_mul]
        calc
          |w₁ p₀ - w₂ p₀| * |plaquetteRealTrace (Function.update U e g) p₀|
              ≤ |w₁ p₀ - w₂ p₀| * 1 :=
                mul_le_mul_of_nonneg_left (abs_plaquetteRealTrace_le_one _ p₀) (abs_nonneg _)
          _ ≤ η := by dsimp [η]; linarith [abs_nonneg (w₁ p₀ - w₂ p₀)]
      · intro p _ hp_ne
        rw [hdiff p hp_ne, sub_self]
      · intro hnot; exact absurd hp₀ hnot
    · have h0 : (∑ p ∈ incidentPlaquettes e,
          (w₁ p * plaquetteRealTrace (Function.update U e g) p -
           w₂ p * plaquetteRealTrace (Function.update U e g) p)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_ne : p ≠ p₀ := fun h => by subst h; exact hp₀ hp
        rw [hdiff p hp_ne, sub_self]
      rw [h0, abs_zero]
      dsimp [η]; positivity
  have hrat1 : ∀ g : SU3, W₁ g ≤ Real.exp η * W₂ g := by
    intro g; dsimp [W₁, W₂, localLinkWeight]; rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr; linarith [(abs_le.mp (hexp_diff g)).2]
  have hrat2 : ∀ g : SU3, W₂ g ≤ Real.exp η * W₁ g := by
    intro g; dsimp [W₁, W₂, localLinkWeight]; rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr; linarith [(abs_le.mp (hexp_diff g)).1]
  have hbound := abs_weighted_su3_ratio_sub_le hhc hW₁c hW₂c
    (localLinkWeight_pos w₁ e U) (localLinkWeight_pos w₂ e U)
    (fun g₁ g₂ => abs_update_sub_le_linkOsc e hF U g₁ g₂)
    hrat1 hrat2
  have h2η_nn : 0 ≤ 2 * η := by dsimp [η]; positivity
  have h2η_le1 : 2 * η ≤ 1 := by dsimp [η]; linarith
  have hexp_le : Real.exp (2 * η) - 1 ≤ 12 * |w₁ p₀ - w₂ p₀| := by
    have h3 := exp_sub_one_le_three_mul h2η_nn h2η_le1
    dsimp [η] at h3; linarith
  exact hbound.trans (mul_le_mul_of_nonneg_right hexp_le (linkOsc_nonneg e hF))

/-! ## Section 3: Dobrushin Weighted Potential Contraction, Shell Truncation, and Covariance Decay -/


/-- Exponentially distance-weighted link-oscillation potential
`Φ(F) = ∑_e A^{boundedDist S₀ K e} δ_e(F)`. -/
noncomputable def weightedOsc {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) (K : ℕ)
    (A : ℝ) (F : GaugeConfig3 M → ℝ) : ℝ :=
  ∑ e : Link4D M, A ^ (boundedDist S₀ K e) * linkOsc e F

theorem weightedOsc_nonneg {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) (K : ℕ)
    {A : ℝ} (hA : 0 ≤ A) {F : GaugeConfig3 M → ℝ} (hF : Continuous F) :
    0 ≤ weightedOsc S₀ K A F :=
  Finset.sum_nonneg fun e _ => mul_nonneg (pow_nonneg hA _) (linkOsc_nonneg e hF)

theorem weightedOsc_le_of_supported {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) (K : ℕ)
    (A : ℝ) {F : GaugeConfig3 M → ℝ} {B : ℝ}
    (hsupp : ∀ e ∉ S₀, linkOsc e F = 0)
    (hB : ∀ e ∈ S₀, linkOsc e F ≤ B) :
    weightedOsc S₀ K A F ≤ (S₀.card : ℝ) * B := by
  unfold weightedOsc
  have hsub : (∑ e : Link4D M, A ^ (boundedDist S₀ K e) * linkOsc e F) =
      ∑ e ∈ S₀, A ^ (boundedDist S₀ K e) * linkOsc e F := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S₀) fun e _ he => ?_
    rw [hsupp e he, mul_zero]
  rw [hsub]
  calc
    (∑ e ∈ S₀, A ^ (boundedDist S₀ K e) * linkOsc e F)
        = ∑ e ∈ S₀, linkOsc e F := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [boundedDist_eq_zero_of_mem K he, pow_zero, one_mul]
    _ ≤ ∑ _e ∈ S₀, B := Finset.sum_le_sum fun e he => hB e he
    _ = (S₀.card : ℝ) * B := by simp

/-- Single-step Dobrushin potential contraction:
when `0 < β_max ≤ 1 / 432` and `A = 1 / (432 * β_max)`, applying `condLinkOp w e₀` drops
`weightedOsc S₀ K A` by at least `(1 / 2) * A^{boundedDist S₀ K e₀} * linkOsc e₀ F`. -/
theorem weightedOsc_condLinkOp_le {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) (K : ℕ)
    (w : Plaquette4D M → ℝ) {β_max : ℝ} (hβ_pos : 0 < β_max) (hβ_ub : β_max ≤ 1 / 432)
    (hw : ∀ p : Plaquette4D M, |w p| ≤ β_max)
    (e₀ : Link4D M) {F : GaugeConfig3 M → ℝ} (hF : Continuous F) :
    let A := 1 / (432 * β_max)
    weightedOsc S₀ K A (condLinkOp w e₀ F) ≤
      weightedOsc S₀ K A F - (1 / 2 : ℝ) * A ^ (boundedDist S₀ K e₀) * linkOsc e₀ F := by
  intro A
  have hA_ge1 : 1 ≤ A := by
    dsimp [A]
    rw [one_le_div (by positivity)]
    linarith
  have hA_nn : 0 ≤ A := zero_le_one.trans hA_ge1
  have hβ_24 : β_max ≤ 1 / 24 := by linarith
  have hlhs : weightedOsc S₀ K A (condLinkOp w e₀ F) =
      ∑ e ∈ Finset.univ.erase e₀,
        A ^ (boundedDist S₀ K e) * linkOsc e (condLinkOp w e₀ F) := by
    unfold weightedOsc
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀),
      linkOsc_self_condLinkOp w e₀ hF, mul_zero, zero_add]
  have hrhs_split : weightedOsc S₀ K A F =
      A ^ (boundedDist S₀ K e₀) * linkOsc e₀ F +
        ∑ e ∈ Finset.univ.erase e₀, A ^ (boundedDist S₀ K e) * linkOsc e F := by
    unfold weightedOsc
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)).symm
  rw [hlhs]
  have hterm : ∀ e ∈ Finset.univ.erase e₀,
      A ^ (boundedDist S₀ K e) * linkOsc e (condLinkOp w e₀ F) ≤
        A ^ (boundedDist S₀ K e) * linkOsc e F +
          (sharedIncidentCard e₀ e : ℝ) *
            (12 * A * β_max * A ^ (boundedDist S₀ K e₀) * linkOsc e₀ F) := by
    intro e he
    have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
    have hosc := linkOsc_ne_condLinkOp_le w (le_of_lt hβ_pos) hβ_24 hw hne hF
    have hmul1 := mul_le_mul_of_nonneg_left hosc (pow_nonneg hA_nn (boundedDist S₀ K e))
    rw [mul_add] at hmul1
    refine hmul1.trans (add_le_add (le_refl _) ?_)
    by_cases hsh : sharedIncidentCard e₀ e = 0
    · simp [hsh]
    · have hpos : 0 < sharedIncidentCard e₀ e := Nat.pos_of_ne_zero hsh
      have hnb : e ∈ neighborLinks e₀ := mem_neighborLinks_of_sharedIncidentCard_pos hne hpos
      have hd_le : boundedDist S₀ K e ≤ boundedDist S₀ K e₀ + 1 :=
        boundedDist_neighbor_le_succ S₀ K hnb
      have hpow_le : A ^ (boundedDist S₀ K e) ≤ A * A ^ (boundedDist S₀ K e₀) := by
        calc
          A ^ (boundedDist S₀ K e) ≤ A ^ (boundedDist S₀ K e₀ + 1) :=
              pow_le_pow_right₀ hA_ge1 hd_le
          _ = A * A ^ (boundedDist S₀ K e₀) := pow_succ' A _
      have hfac_nn : 0 ≤ 12 * (sharedIncidentCard e₀ e : ℝ) * β_max * linkOsc e₀ F :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_of_lt hβ_pos))
          (linkOsc_nonneg e₀ hF)
      calc
        A ^ (boundedDist S₀ K e) * (12 * (sharedIncidentCard e₀ e : ℝ) * β_max * linkOsc e₀ F)
            ≤ (A * A ^ (boundedDist S₀ K e₀)) *
                (12 * (sharedIncidentCard e₀ e : ℝ) * β_max * linkOsc e₀ F) :=
              mul_le_mul_of_nonneg_right hpow_le hfac_nn
        _ = (sharedIncidentCard e₀ e : ℝ) *
              (12 * A * β_max * A ^ (boundedDist S₀ K e₀) * linkOsc e₀ F) := by ring
  calc
    (∑ e ∈ Finset.univ.erase e₀, A ^ (boundedDist S₀ K e) * linkOsc e (condLinkOp w e₀ F))
        ≤ ∑ e ∈ Finset.univ.erase e₀,
            (A ^ (boundedDist S₀ K e) * linkOsc e F +
              (sharedIncidentCard e₀ e : ℝ) *
                (12 * A * β_max * A ^ (boundedDist S₀ K e₀) * linkOsc e₀ F)) :=
          Finset.sum_le_sum hterm
    _ = (∑ e ∈ Finset.univ.erase e₀, A ^ (boundedDist S₀ K e) * linkOsc e F) +
          (∑ e ∈ Finset.univ.erase e₀, (sharedIncidentCard e₀ e : ℝ)) *
            (12 * A * β_max * A ^ (boundedDist S₀ K e₀) * linkOsc e₀ F) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (∑ e ∈ Finset.univ.erase e₀, A ^ (boundedDist S₀ K e) * linkOsc e F) +
          18 * (12 * A * β_max * A ^ (boundedDist S₀ K e₀) * linkOsc e₀ F) := by
          refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_right ?_ ?_)
          · exact_mod_cast sum_sharedIncidentCard_le_eighteen e₀
          · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA_nn)
              (le_of_lt hβ_pos)) (pow_nonneg hA_nn _)) (linkOsc_nonneg e₀ hF)
    _ = weightedOsc S₀ K A F - (1 / 2 : ℝ) * A ^ (boundedDist S₀ K e₀) * linkOsc e₀ F := by
          rw [hrhs_split]
          have hAβ : A * β_max = 1 / 432 := by
            dsimp [A]
            have hne : β_max ≠ 0 := ne_of_gt hβ_pos
            field_simp [hne]
          calc
            (∑ e ∈ Finset.univ.erase e₀, A ^ boundedDist S₀ K e * linkOsc e F) +
                18 * (12 * A * β_max * A ^ boundedDist S₀ K e₀ * linkOsc e₀ F)
                = (∑ e ∈ Finset.univ.erase e₀, A ^ boundedDist S₀ K e * linkOsc e F) +
                    216 * (A * β_max) * A ^ boundedDist S₀ K e₀ * linkOsc e₀ F := by ring
            _ = (∑ e ∈ Finset.univ.erase e₀, A ^ boundedDist S₀ K e * linkOsc e F) +
                    (1 / 2 : ℝ) * A ^ boundedDist S₀ K e₀ * linkOsc e₀ F := by
                  rw [hAβ]; ring
            _ = A ^ boundedDist S₀ K e₀ * linkOsc e₀ F +
                  (∑ e ∈ Finset.univ.erase e₀, A ^ boundedDist S₀ K e * linkOsc e F) -
                  (1 / 2 : ℝ) * A ^ boundedDist S₀ K e₀ * linkOsc e₀ F := by ring


private noncomputable def sweepStepLink {M N : ℕ} (hN : 0 < N)
    (enumL : Fin N ≃ Link4D M) (s : ℕ) : Link4D M :=
  enumL ⟨s % N, Nat.mod_lt s hN⟩

private noncomputable def sweepSeq {M N : ℕ} [NeZero M] (w : Plaquette4D M → ℝ)
    (hN : 0 < N) (enumL : Fin N ≃ Link4D M) (F : GaugeConfig3 M → ℝ) :
    ℕ → GaugeConfig3 M → ℝ
  | 0 => F
  | s + 1 => condLinkOp w (sweepStepLink hN enumL s) (sweepSeq w hN enumL F s)

/-- **Single-Plaquette Dobrushin Perturbation Theorem**:
If `w₁` and `w₂` differ only on plaquette `p₀`, with `|w_i p| ≤ β_max ≤ 1 / 432` (`0 < β_max`)
and every link of `p₀` at `K`-capped distance `≥ r` from `S₀`, then
`|⟨F⟩_{M, w₁} - ⟨F⟩_{M, w₂}| ≤ 24 * |w₁ p₀ - w₂ p₀| * Φ(F) * (432 * β_max)^r`. -/
theorem abs_inhomExpectation3_sub_single_plaquette_le {M : ℕ} [NeZero M]
    (S₀ : Finset (Link4D M)) (K : ℕ)
    {w₁ w₂ : Plaquette4D M → ℝ} {p₀ : Plaquette4D M}
    (hdiff : ∀ p ≠ p₀, w₁ p = w₂ p)
    {β_max : ℝ} (hβ_pos : 0 < β_max) (hβ_ub : β_max ≤ 1 / 432)
    (hw₁ : ∀ p : Plaquette4D M, |w₁ p| ≤ β_max)
    (hw₂ : ∀ p : Plaquette4D M, |w₂ p| ≤ β_max)
    {r : ℕ} (hr : ∀ e ∈ plaquetteLinks p₀, r ≤ boundedDist S₀ K e)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) :
    let A := 1 / (432 * β_max)
    |inhomExpectation3 M w₁ F - inhomExpectation3 M w₂ F| ≤
      24 * |w₁ p₀ - w₂ p₀| * weightedOsc S₀ K A F * (432 * β_max) ^ r := by
  intro A
  have hA_ge1 : 1 ≤ A := by
    dsimp [A]; rw [one_le_div (by positivity)]; linarith
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  set Φ₀ : ℝ := weightedOsc S₀ K A F
  have hΦ₀_nn : 0 ≤ Φ₀ := weightedOsc_nonneg S₀ K (le_of_lt hA_pos) hF
  obtain ⟨N, hN_def⟩ : ∃ n : ℕ, n = Fintype.card (Link4D M) := ⟨_, rfl⟩
  have hN_pos : 0 < N := by
    rw [hN_def]; exact Fintype.card_pos_iff.mpr ⟨((0 : Site4D M), (0 : Fin 4))⟩
  obtain ⟨enumL⟩ : Nonempty (Fin N ≃ Link4D M) :=
    ⟨hN_def ▸ (Fintype.equivFin (Link4D M)).symm⟩
  have hseq_cont : ∀ s : ℕ, Continuous (sweepSeq w₁ hN_pos enumL F s) := by
    intro s; induction s with
    | zero => exact hF
    | succ k ih =>
      unfold sweepSeq
      exact continuous_condLinkOp w₁ (sweepStepLink hN_pos enumL k) ih
  have hseq_inv : ∀ s : ℕ,
      inhomExpectation3 M w₁ (sweepSeq w₁ hN_pos enumL F s) = inhomExpectation3 M w₁ F := by
    intro s; induction s with
    | zero => rfl
    | succ k ih =>
      unfold sweepSeq
      rw [inhomExpectation3_condLinkOp w₁ (sweepStepLink hN_pos enumL k) (hseq_cont k), ih]
  have hseq_drop : ∀ s : ℕ,
      (1 / 2 : ℝ) * A ^ (boundedDist S₀ K (sweepStepLink hN_pos enumL s)) *
        linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s) ≤
        weightedOsc S₀ K A (sweepSeq w₁ hN_pos enumL F s) -
          weightedOsc S₀ K A (sweepSeq w₁ hN_pos enumL F (s + 1)) := by
    intro s
    have hd := weightedOsc_condLinkOp_le S₀ K w₁ hβ_pos hβ_ub hw₁
      (sweepStepLink hN_pos enumL s) (hseq_cont s)
    dsimp [A] at hd ⊢
    have hsucc : sweepSeq w₁ hN_pos enumL F (s + 1) =
        condLinkOp w₁ (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s) := rfl
    rw [hsucc]
    linarith
  have hsum_weighted : ∀ S : ℕ,
      (∑ s ∈ Finset.range S,
        A ^ (boundedDist S₀ K (sweepStepLink hN_pos enumL s)) *
          linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s)) ≤ 2 * Φ₀ := by
    intro S
    have htel : (∑ s ∈ Finset.range S,
        (weightedOsc S₀ K A (sweepSeq w₁ hN_pos enumL F s) -
          weightedOsc S₀ K A (sweepSeq w₁ hN_pos enumL F (s + 1)))) =
        Φ₀ - weightedOsc S₀ K A (sweepSeq w₁ hN_pos enumL F S) := by
      induction S with
      | zero => simp [Φ₀, sweepSeq]
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have hle : (∑ s ∈ Finset.range S,
        (1 / 2 : ℝ) * (A ^ (boundedDist S₀ K (sweepStepLink hN_pos enumL s)) *
          linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s))) ≤
        Φ₀ - weightedOsc S₀ K A (sweepSeq w₁ hN_pos enumL F S) := by
      rw [← htel]
      refine Finset.sum_le_sum fun s _ => ?_
      linarith [hseq_drop s]
    rw [← Finset.mul_sum] at hle
    have hΦS_nn : 0 ≤ weightedOsc S₀ K A (sweepSeq w₁ hN_pos enumL F S) :=
      weightedOsc_nonneg S₀ K (le_of_lt hA_pos) (hseq_cont S)
    linarith
  have hsum_unweighted : ∀ S : ℕ,
      (∑ s ∈ Finset.range S,
        linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s)) ≤ 2 * Φ₀ := by
    intro S
    refine le_trans (Finset.sum_le_sum fun s _ => ?_) (hsum_weighted S)
    have h1 : (1 : ℝ) ≤ A ^ (boundedDist S₀ K (sweepStepLink hN_pos enumL s)) :=
      one_le_pow₀ hA_ge1
    simpa using mul_le_mul_of_nonneg_right h1
      (linkOsc_nonneg (sweepStepLink hN_pos enumL s) (hseq_cont s))
  have hΔ_le : |w₁ p₀ - w₂ p₀| ≤ 1 / 4 := by
    have h1 := abs_sub (w₁ p₀) (w₂ p₀)
    have h1p := hw₁ p₀; have h2p := hw₂ p₀
    linarith
  have hw2_tel : ∀ S : ℕ,
      |inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F S) - inhomExpectation3 M w₂ F| ≤
        24 * |w₁ p₀ - w₂ p₀| * Φ₀ * (432 * β_max) ^ r := by
    intro S
    have hone_step : ∀ s : ℕ,
        |inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F (s + 1)) -
          inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F s)| ≤
          12 * |w₁ p₀ - w₂ p₀| * (432 * β_max) ^ r *
            (A ^ (boundedDist S₀ K (sweepStepLink hN_pos enumL s)) *
              linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s)) := by
      intro s
      set es := sweepStepLink hN_pos enumL s
      set gs := sweepSeq w₁ hN_pos enumL F s
      have hsucc : sweepSeq w₁ hN_pos enumL F (s + 1) = condLinkOp w₁ es gs := rfl
      rw [hsucc, ← inhomExpectation3_condLinkOp w₂ es (hseq_cont s)]
      by_cases hmem : es ∈ plaquetteLinks p₀
      · have hpt : ∀ U : GaugeConfig3 M,
            |condLinkOp w₁ es gs U - condLinkOp w₂ es gs U| ≤
              12 * |w₁ p₀ - w₂ p₀| * linkOsc es gs :=
          abs_condLinkOp_sub_single_plaquette_le hdiff hΔ_le es (hseq_cont s)
        have hexp_diff := abs_inhomExpectation3_sub_same_le w₂
          (continuous_condLinkOp w₁ es (hseq_cont s))
          (continuous_condLinkOp w₂ es (hseq_cont s)) hpt
        refine hexp_diff.trans ?_
        have hr_le : r ≤ boundedDist S₀ K es := hr es hmem
        have hpow_ge : A ^ r ≤ A ^ (boundedDist S₀ K es) :=
          pow_le_pow_right₀ hA_ge1 hr_le
        have hinv_eq : (432 * β_max) ^ r * A ^ r = 1 := by
          rw [← mul_pow]
          have h1 : (432 * β_max) * A = 1 := by
            dsimp [A]
            have hne : β_max ≠ 0 := ne_of_gt hβ_pos
            field_simp [hne]
          rw [h1, one_pow]
        have hprod_ge : 1 ≤ (432 * β_max) ^ r * A ^ (boundedDist S₀ K es) := by
          rw [← hinv_eq]
          exact mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg (by positivity) r)
        have hcoef_nn : 0 ≤ 12 * |w₁ p₀ - w₂ p₀| * linkOsc es gs :=
          mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
            (linkOsc_nonneg es (hseq_cont s))
        calc
          12 * |w₁ p₀ - w₂ p₀| * linkOsc es gs
              = (12 * |w₁ p₀ - w₂ p₀| * linkOsc es gs) * 1 := (mul_one _).symm
          _ ≤ (12 * |w₁ p₀ - w₂ p₀| * linkOsc es gs) *
                ((432 * β_max) ^ r * A ^ (boundedDist S₀ K es)) :=
              mul_le_mul_of_nonneg_left hprod_ge hcoef_nn
          _ = 12 * |w₁ p₀ - w₂ p₀| * (432 * β_max) ^ r *
                (A ^ (boundedDist S₀ K es) * linkOsc es gs) := by ring
      · have heq : condLinkOp w₁ es gs = condLinkOp w₂ es gs := by
          funext U
          exact condLinkOp_eq_of_not_mem_plaquetteLinks hdiff hmem gs U
        rw [heq, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
          (pow_nonneg (by positivity) r))
          (mul_nonneg (pow_nonneg (le_of_lt hA_pos) _)
            (linkOsc_nonneg es (hseq_cont s)))
    have htel_abs : |inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F S) -
        inhomExpectation3 M w₂ F| ≤
        ∑ s ∈ Finset.range S,
          |inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F (s + 1)) -
            inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F s)| := by
      induction S with
      | zero => simp [sweepSeq]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        calc
          |inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F (k + 1)) -
              inhomExpectation3 M w₂ F|
              = |(inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F k) -
                  inhomExpectation3 M w₂ F) +
                  (inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F (k + 1)) -
                    inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F k))| := by ring_nf
          _ ≤ |inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F k) -
                inhomExpectation3 M w₂ F| +
                |inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F (k + 1)) -
                  inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F k)| :=
                abs_add_le _ _
          _ ≤ _ := add_le_add ih (le_refl _)
    calc
      |inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F S) - inhomExpectation3 M w₂ F|
          ≤ ∑ s ∈ Finset.range S,
              (12 * |w₁ p₀ - w₂ p₀| * (432 * β_max) ^ r *
                (A ^ (boundedDist S₀ K (sweepStepLink hN_pos enumL s)) *
                  linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s))) :=
            htel_abs.trans (Finset.sum_le_sum fun s _ => hone_step s)
      _ = (12 * |w₁ p₀ - w₂ p₀| * (432 * β_max) ^ r) *
            ∑ s ∈ Finset.range S,
              A ^ (boundedDist S₀ K (sweepStepLink hN_pos enumL s)) *
                linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s) := by
            rw [← Finset.mul_sum]
      _ ≤ (12 * |w₁ p₀ - w₂ p₀| * (432 * β_max) ^ r) * (2 * Φ₀) :=
            mul_le_mul_of_nonneg_left (hsum_weighted S)
              (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
                (pow_nonneg (by positivity) r))
      _ = 24 * |w₁ p₀ - w₂ p₀| * Φ₀ * (432 * β_max) ^ r := by ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hosc_grow : ∀ (e : Link4D M) (s : ℕ),
      linkOsc e (sweepSeq w₁ hN_pos enumL F (s + 1)) ≤
        linkOsc e (sweepSeq w₁ hN_pos enumL F s) +
          linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s) := by
    intro e s
    set es := sweepStepLink hN_pos enumL s
    set gs := sweepSeq w₁ hN_pos enumL F s
    have hsucc : sweepSeq w₁ hN_pos enumL F (s + 1) = condLinkOp w₁ es gs := rfl
    rw [hsucc]
    by_cases he : e = es
    · subst he
      rw [linkOsc_self_condLinkOp w₁ es (hseq_cont s)]
      linarith [linkOsc_nonneg es (hseq_cont s)]
    · have hne_bound := linkOsc_ne_condLinkOp_le w₁ (le_of_lt hβ_pos) (by linarith) hw₁ he (hseq_cont s)
      have h6 : (sharedIncidentCard es e : ℝ) ≤ 6 := by
        exact_mod_cast sharedIncidentCard_le_six es e
      have hcoef_le1 : 12 * (sharedIncidentCard es e : ℝ) * β_max ≤ 1 := by nlinarith
      calc
        linkOsc e (condLinkOp w₁ es gs)
            ≤ linkOsc e gs +
                (12 * (sharedIncidentCard es e : ℝ) * β_max) * linkOsc es gs := by linarith
        _ ≤ linkOsc e gs + 1 * linkOsc es gs :=
              add_le_add (le_refl _)
                (mul_le_mul_of_nonneg_right hcoef_le1 (linkOsc_nonneg es (hseq_cont s)))
        _ = linkOsc e gs + linkOsc es gs := by ring
  let blockSum : ℕ → ℝ := fun t =>
    ∑ s ∈ Finset.Ico (t * N) ((t + 1) * N),
      linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s)
  have hblock_osc : ∀ t : ℕ,
      (∑ e : Link4D M, linkOsc e (sweepSeq w₁ hN_pos enumL F ((t + 1) * N))) ≤
        (N : ℝ) * blockSum t := by
    intro t
    have hper_link : ∀ e : Link4D M,
        linkOsc e (sweepSeq w₁ hN_pos enumL F ((t + 1) * N)) ≤ blockSum t := by
      intro e
      set i : Fin N := enumL.symm e
      have hei : enumL i = e := enumL.apply_symm_apply e
      set s₀ : ℕ := t * N + i.val
      have hs₀_lt : s₀ < (t + 1) * N := by
        have := i.isLt; dsimp [s₀]; nlinarith
      have hstep_s₀ : sweepStepLink hN_pos enumL s₀ = e := by
        unfold sweepStepLink
        have hmod : s₀ % N = i.val := by
          dsimp [s₀]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        have hfin_eq : (⟨s₀ % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = i :=
          Fin.ext hmod
        rw [hfin_eq, hei]
      have hzero_at : linkOsc e (sweepSeq w₁ hN_pos enumL F (s₀ + 1)) = 0 := by
        have hsucc : sweepSeq w₁ hN_pos enumL F (s₀ + 1) =
            condLinkOp w₁ (sweepStepLink hN_pos enumL s₀)
              (sweepSeq w₁ hN_pos enumL F s₀) := rfl
        rw [hsucc, hstep_s₀]
        exact linkOsc_self_condLinkOp w₁ e (hseq_cont s₀)
      have hind_tail : ∀ d : ℕ,
          linkOsc e (sweepSeq w₁ hN_pos enumL F (s₀ + 1 + d)) ≤
            ∑ s ∈ Finset.Ico (s₀ + 1) (s₀ + 1 + d),
              linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s) := by
        intro d
        induction d with
        | zero => simp [hzero_at]
        | succ d ih =>
          rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega)]
          exact (hosc_grow e (s₀ + 1 + d)).trans (add_le_add ih (le_refl _))
      have hsplit_end : (t + 1) * N = s₀ + 1 + ((t + 1) * N - (s₀ + 1)) := by omega
      calc
        linkOsc e (sweepSeq w₁ hN_pos enumL F ((t + 1) * N))
            ≤ ∑ s ∈ Finset.Ico (s₀ + 1) ((t + 1) * N),
                linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s) := by
              have h1 := hind_tail ((t + 1) * N - (s₀ + 1))
              rwa [← hsplit_end] at h1
        _ ≤ blockSum t := by
              dsimp [blockSum]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ =>
                linkOsc_nonneg (sweepStepLink hN_pos enumL s) (hseq_cont s))
              intro s hs
              rw [Finset.mem_Ico] at hs ⊢
              have : t * N ≤ s₀ := Nat.le_add_right _ _
              omega
    calc
      (∑ e : Link4D M, linkOsc e (sweepSeq w₁ hN_pos enumL F ((t + 1) * N)))
          ≤ ∑ _e : Link4D M, blockSum t := Finset.sum_le_sum fun e _ => hper_link e
      _ = (N : ℝ) * blockSum t := by simp [← hN_def]
  set T : ℕ := Nat.ceil ((2 * (N : ℝ) * Φ₀ + 1) / ε) + 1
  have hT_pos : 0 < T := Nat.succ_pos _
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hsum_blocks : (∑ t ∈ Finset.range T, blockSum t) ≤ 2 * Φ₀ := by
    have heq_range : ∀ m : ℕ, (∑ t ∈ Finset.range m, blockSum t) =
        ∑ s ∈ Finset.range (m * N),
          linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [blockSum]
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
        exact Finset.sum_Ico_consecutive
          (fun s => linkOsc (sweepStepLink hN_pos enumL s) (sweepSeq w₁ hN_pos enumL F s))
          (Nat.zero_le (k * N))
          (Nat.mul_le_mul_right N (Nat.le_succ k))
    rw [heq_range T]
    exact hsum_unweighted (T * N)
  obtain ⟨t_min, _, ht_le⟩ : ∃ t ∈ Finset.range T, blockSum t ≤ (2 * Φ₀) / (T : ℝ) := by
    by_contra hnone
    simp only [not_exists, not_and, not_le] at hnone
    have hgt : (∑ _t ∈ Finset.range T, (2 * Φ₀) / (T : ℝ)) <
        ∑ t ∈ Finset.range T, blockSum t :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hT_pos⟩ hnone
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (ne_of_gt hT_posR)] at hgt
    linarith
  set S_end : ℕ := (t_min + 1) * N
  have htail_close :
      |inhomExpectation3 M w₁ F - inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F S_end)| ≤ ε := by
    rw [← hseq_inv S_end, abs_sub_comm]
    have hpt_U : ∀ U : GaugeConfig3 M,
        |sweepSeq w₁ hN_pos enumL F S_end U -
          inhomExpectation3 M w₁ (sweepSeq w₁ hN_pos enumL F S_end)| ≤
          (N : ℝ) * ((2 * Φ₀) / (T : ℝ)) := by
      intro U
      calc
        |sweepSeq w₁ hN_pos enumL F S_end U -
            inhomExpectation3 M w₁ (sweepSeq w₁ hN_pos enumL F S_end)|
            ≤ ∑ e : Link4D M, linkOsc e (sweepSeq w₁ hN_pos enumL F S_end) :=
              abs_sub_inhomExpectation3_le_sum_linkOsc w₁ (hseq_cont S_end) U
        _ ≤ (N : ℝ) * blockSum t_min := hblock_osc t_min
        _ ≤ (N : ℝ) * ((2 * Φ₀) / (T : ℝ)) :=
              mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg N)
    have hint_diff :
        |inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F S_end) -
          inhomExpectation3 M w₁ (sweepSeq w₁ hN_pos enumL F S_end)| ≤
        (N : ℝ) * ((2 * Φ₀) / (T : ℝ)) := by
      have hc := inhomExpectation3_const_val M w₂
        (inhomExpectation3 M w₁ (sweepSeq w₁ hN_pos enumL F S_end))
      rw [← hc]
      exact abs_inhomExpectation3_sub_same_le w₂ (hseq_cont S_end) continuous_const hpt_U
    refine hint_diff.trans ?_
    have hT_ge : (2 * (N : ℝ) * Φ₀ + 1) / ε ≤ (T : ℝ) := by
      dsimp [T]
      have h1 : (2 * (N : ℝ) * Φ₀ + 1) / ε ≤ (Nat.ceil ((2 * (N : ℝ) * Φ₀ + 1) / ε) : ℝ) :=
        Nat.le_ceil _
      push_cast; linarith
    have hmul_ε : 2 * (N : ℝ) * Φ₀ + 1 ≤ (T : ℝ) * ε :=
      (div_le_iff₀ hε).mp hT_ge
    rw [mul_div_assoc', div_le_iff₀ hT_posR]
    linarith
  calc
    |inhomExpectation3 M w₁ F - inhomExpectation3 M w₂ F|
        ≤ |inhomExpectation3 M w₁ F -
            inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F S_end)| +
          |inhomExpectation3 M w₂ (sweepSeq w₁ hN_pos enumL F S_end) -
            inhomExpectation3 M w₂ F| :=
          abs_sub_le _ _ _
    _ ≤ 24 * |w₁ p₀ - w₂ p₀| * Φ₀ * (432 * β_max) ^ r + ε := by
          linarith [htail_close, hw2_tel S_end]


/-- Reusable geometric shell summation bound outside any `S ⊇ activePlaquettes S₀ R`
whenever `19 * c ≤ 1 / 2` and `f_err p ≤ C₀ * c ^ (r + 1)` outside `activePlaquettes S₀ r`. -/
theorem sum_outside_subset_le {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M))
    {R : ℕ} {S : Finset (Plaquette4D M)} (hRS : activePlaquettes S₀ R ⊆ S)
    {f_err : Plaquette4D M → ℝ} (hf_nn : ∀ p, 0 ≤ f_err p)
    {C₀ c : ℝ} (hC₀ : 0 ≤ C₀) (hc0 : 0 ≤ c) (hc1 : 19 * c ≤ 1 / 2)
    (hdecay : ∀ r : ℕ, ∀ p ∉ activePlaquettes S₀ r, f_err p ≤ C₀ * c ^ (r + 1)) :
    (∑ p ∈ Finset.univ \ S, f_err p) ≤
      12 * (S₀.card : ℝ) * C₀ * (19 * c) ^ (R + 1) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set Pcard : ℕ := Fintype.card (Plaquette4D M)
  set K : ℕ := max R (Nat.ceil (((Pcard : ℝ) * C₀ + 1) / ε) + 1)
  have hRK : R ≤ K := le_max_left _ _
  -- Decompose `activePlaquettes S₀ K \ activePlaquettes S₀ R` into shells `R ≤ r < K`
  have hshell_union : activePlaquettes S₀ K \ activePlaquettes S₀ R ⊆
      (Finset.Ico R K).biUnion (fun r => activePlaquettes S₀ (r + 1) \ activePlaquettes S₀ r) := by
    have hind : ∀ d : ℕ,
        activePlaquettes S₀ (R + d) \ activePlaquettes S₀ R ⊆
          (Finset.Ico R (R + d)).biUnion
            (fun r => activePlaquettes S₀ (r + 1) \ activePlaquettes S₀ r) := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        intro p hp
        rw [Finset.mem_sdiff] at hp
        rw [Finset.mem_biUnion]
        by_cases hprev : p ∈ activePlaquettes S₀ (R + d)
        · obtain ⟨r, hr_mem, hr_p⟩ := Finset.mem_biUnion.mp (ih (Finset.mem_sdiff.mpr ⟨hprev, hp.2⟩))
          rw [Finset.mem_Ico] at hr_mem
          exact ⟨r, Finset.mem_Ico.mpr ⟨hr_mem.1, by omega⟩, hr_p⟩
        · exact ⟨R + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
            Finset.mem_sdiff.mpr ⟨by simpa [Nat.add_assoc] using hp.1, hprev⟩⟩
    have hK_eq : K = R + (K - R) := by omega
    rw [hK_eq]
    exact hind (K - R)
  -- Geometric sum `∑ r ∈ Ico R K, q ^ (r + 1) ≤ 2 * q ^ (R + 1)` for `0 ≤ q ≤ 1 / 2`
  have hgeom : ∀ (q : ℝ), 0 ≤ q → q ≤ 1 / 2 →
      (∑ r ∈ Finset.Ico R K, q ^ (r + 1)) ≤ 2 * q ^ (R + 1) := by
    intro q hq0 hq1
    have htel_q : ∀ d : ℕ,
        (1 - q) * (∑ r ∈ Finset.Ico R (R + d), q ^ (r + 1)) =
          q ^ (R + 1) - q ^ (R + 1 + d) := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), mul_add, ih]
        have hpow : q ^ (R + d + 1) = q ^ (R + 1 + d) := by congr 1; omega
        have hpow2 : q * q ^ (R + 1 + d) = q ^ (R + 1 + (d + 1)) := by
          rw [← Nat.add_assoc, pow_succ']
        rw [hpow]
        linarith [hpow2]
    have hK_eq : K = R + (K - R) := by omega
    have h1 := htel_q (K - R)
    rw [← hK_eq] at h1
    have hq_pos : 0 ≤ q ^ (R + 1 + (K - R)) := pow_nonneg hq0 _
    have h12 : (1 / 2 : ℝ) ≤ 1 - q := by linarith
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Ico R K, q ^ (r + 1) :=
      Finset.sum_nonneg fun r _ => pow_nonneg hq0 _
    have hmul : (1 / 2 : ℝ) * (∑ r ∈ Finset.Ico R K, q ^ (r + 1)) ≤ q ^ (R + 1) := by
      calc
        (1 / 2 : ℝ) * (∑ r ∈ Finset.Ico R K, q ^ (r + 1))
            ≤ (1 - q) * (∑ r ∈ Finset.Ico R K, q ^ (r + 1)) :=
              mul_le_mul_of_nonneg_right h12 hsum_nn
        _ = q ^ (R + 1) - q ^ (R + 1 + (K - R)) := h1
        _ ≤ q ^ (R + 1) := by linarith
    linarith
  -- Split `Finset.univ \ S ⊆ (activePlaquettes S₀ K \ activePlaquettes S₀ R) ∪ (Finset.univ \ activePlaquettes S₀ K)`
  have hcov : Finset.univ \ S ⊆
      (activePlaquettes S₀ K \ activePlaquettes S₀ R) ∪ (Finset.univ \ activePlaquettes S₀ K) := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases hpK : p ∈ activePlaquettes S₀ K
    · left; exact ⟨hpK, fun hpR => hp.2 (hRS hpR)⟩
    · right; exact ⟨Finset.mem_univ p, hpK⟩
  have hsum_union_le : ∀ (A B : Finset (Plaquette4D M)),
      (∑ p ∈ A ∪ B, f_err p) ≤ (∑ p ∈ A, f_err p) + (∑ p ∈ B, f_err p) := by
    intro A B
    have hui := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f_err)
    have hinn : 0 ≤ ∑ p ∈ A ∩ B, f_err p := Finset.sum_nonneg fun p _ => hf_nn p
    linarith
  have hsum_biUnion_le : ∀ (I : Finset ℕ) (g : ℕ → Finset (Plaquette4D M)),
      (∑ p ∈ I.biUnion g, f_err p) ≤ ∑ r ∈ I, ∑ p ∈ g r, f_err p := by
    intro I g
    induction I using Finset.induction_on with
    | empty => simp
    | insert a I ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (hsum_union_le (g a) (I.biUnion g)).trans (add_le_add (le_refl _) ih)
  have hpartA : (∑ p ∈ activePlaquettes S₀ K \ activePlaquettes S₀ R, f_err p) ≤
      12 * (S₀.card : ℝ) * C₀ * (19 * c) ^ (R + 1) := by
    calc
      (∑ p ∈ activePlaquettes S₀ K \ activePlaquettes S₀ R, f_err p)
          ≤ ∑ p ∈ (Finset.Ico R K).biUnion
              (fun r => activePlaquettes S₀ (r + 1) \ activePlaquettes S₀ r), f_err p :=
            Finset.sum_le_sum_of_subset_of_nonneg hshell_union (fun p _ _ => hf_nn p)
      _ ≤ ∑ r ∈ Finset.Ico R K,
            ∑ p ∈ activePlaquettes S₀ (r + 1) \ activePlaquettes S₀ r, f_err p :=
            hsum_biUnion_le _ _
      _ ≤ ∑ r ∈ Finset.Ico R K,
            6 * (S₀.card : ℝ) * C₀ * (19 * c) ^ (r + 1) := by
            refine Finset.sum_le_sum fun r _ => ?_
            calc
              (∑ p ∈ activePlaquettes S₀ (r + 1) \ activePlaquettes S₀ r, f_err p)
                  ≤ ∑ _p ∈ activePlaquettes S₀ (r + 1) \ activePlaquettes S₀ r,
                      (C₀ * c ^ (r + 1)) :=
                    Finset.sum_le_sum fun p hp => hdecay r p (Finset.mem_sdiff.mp hp).2
              _ = ((activePlaquettes S₀ (r + 1) \ activePlaquettes S₀ r).card : ℝ) *
                    (C₀ * c ^ (r + 1)) := by simp
              _ ≤ ((6 * S₀.card * 19 ^ (r + 1) : ℕ) : ℝ) * (C₀ * c ^ (r + 1)) := by
                    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC₀ (pow_nonneg hc0 _))
                    exact_mod_cast ((Finset.card_le_card Finset.sdiff_subset).trans
                      (card_activePlaquettes_le S₀ (r + 1)))
              _ = 6 * (S₀.card : ℝ) * C₀ * (19 * c) ^ (r + 1) := by
                    push_cast; rw [mul_pow]; ring
      _ = (6 * (S₀.card : ℝ) * C₀) * ∑ r ∈ Finset.Ico R K, (19 * c) ^ (r + 1) := by
            rw [← Finset.mul_sum]
      _ ≤ (6 * (S₀.card : ℝ) * C₀) * (2 * (19 * c) ^ (R + 1)) :=
            mul_le_mul_of_nonneg_left (hgeom (19 * c) (by positivity) hc1)
              (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hC₀)
      _ = 12 * (S₀.card : ℝ) * C₀ * (19 * c) ^ (R + 1) := by ring
  have hpartB : (∑ p ∈ Finset.univ \ activePlaquettes S₀ K, f_err p) ≤ ε := by
    have hc_half : c ≤ 1 / 2 := by linarith
    have hpow_le : c ^ (K + 1) ≤ (1 / (K + 1 : ℝ)) := by
      have h2pow : K + 1 < 2 ^ (K + 1) := Nat.lt_two_pow_self
      have h2powR : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by
        exact_mod_cast le_of_lt h2pow
      have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      calc
        c ^ (K + 1) ≤ (1 / 2 : ℝ) ^ (K + 1) := pow_le_pow_left₀ hc0 hc_half (K + 1)
        _ = 1 / ((2 : ℝ) ^ (K + 1)) := one_div_pow 2 (K + 1)
        _ ≤ 1 / ((K + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hK1_pos h2powR
        _ = 1 / (K + 1 : ℝ) := by push_cast; rfl
    calc
      (∑ p ∈ Finset.univ \ activePlaquettes S₀ K, f_err p)
          ≤ ∑ _p ∈ Finset.univ \ activePlaquettes S₀ K, (C₀ * c ^ (K + 1)) :=
            Finset.sum_le_sum fun p hp => hdecay K p (Finset.mem_sdiff.mp hp).2
      _ = ((Finset.univ \ activePlaquettes S₀ K).card : ℝ) * (C₀ * c ^ (K + 1)) := by simp
      _ ≤ (Pcard : ℝ) * (C₀ * (1 / (K + 1 : ℝ))) := by
            have hcard_le : ((Finset.univ \ activePlaquettes S₀ K).card : ℝ) ≤ (Pcard : ℝ) := by
              exact_mod_cast Finset.card_le_univ _
            exact mul_le_mul hcard_le (mul_le_mul_of_nonneg_left hpow_le hC₀)
              (mul_nonneg hC₀ (pow_nonneg hc0 _)) (Nat.cast_nonneg _)
      _ ≤ ε := by
            have hK_ge : ((Pcard : ℝ) * C₀ + 1) / ε ≤ (K + 1 : ℝ) := by
              have hmax_r : Nat.ceil (((Pcard : ℝ) * C₀ + 1) / ε) + 1 ≤ K := le_max_right _ _
              have hceil : ((Pcard : ℝ) * C₀ + 1) / ε ≤
                  (Nat.ceil (((Pcard : ℝ) * C₀ + 1) / ε) : ℝ) := Nat.le_ceil _
              have hmaxR : (Nat.ceil (((Pcard : ℝ) * C₀ + 1) / ε) : ℝ) + 1 ≤ (K : ℝ) := by
                exact_mod_cast hmax_r
              linarith
            have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
            have hmul_ε : (Pcard : ℝ) * C₀ + 1 ≤ (K + 1 : ℝ) * ε := (div_le_iff₀ hε).mp hK_ge
            have hrew : (Pcard : ℝ) * (C₀ * (1 / (K + 1 : ℝ))) =
                ((Pcard : ℝ) * C₀) / (K + 1 : ℝ) := by ring
            rw [hrew, div_le_iff₀ hK1_pos]
            linarith
  calc
    (∑ p ∈ Finset.univ \ S, f_err p)
        ≤ ∑ p ∈ (activePlaquettes S₀ K \ activePlaquettes S₀ R) ∪
            (Finset.univ \ activePlaquettes S₀ K), f_err p :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p _ _ => hf_nn p)
    _ ≤ (∑ p ∈ activePlaquettes S₀ K \ activePlaquettes S₀ R, f_err p) +
          (∑ p ∈ Finset.univ \ activePlaquettes S₀ K, f_err p) :=
          hsum_union_le _ _
    _ ≤ 12 * (S₀.card : ℝ) * C₀ * (19 * c) ^ (R + 1) + ε := add_le_add hpartA hpartB

/-- **Volume-Uniform Multi-Plaquette Truncation Theorem**:
For `0 < β ≤ 1 / 16416`, any `w` with `|w p| ≤ β`, any `S ⊇ activePlaquettes S₀ R`, and any
continuous observable `F` supported on `S₀` with link oscillations `≤ B`, restricting `w` to `S`
changes `⟨F⟩` by at most `288 * |S₀|² * B * β * (8208 * β)^{R+1}` (completely independent of `M`). -/
theorem abs_inhomExpectation3_sub_restrict_le {M : ℕ} [NeZero M]
    (S₀ : Finset (Link4D M)) {R : ℕ} {S : Finset (Plaquette4D M)}
    (hRS : activePlaquettes S₀ R ⊆ S)
    (w : Plaquette4D M → ℝ) {β : ℝ} (hβ_pos : 0 < β) (hβ_ub : β ≤ 1 / 16416)
    (hw : ∀ p : Plaquette4D M, |w p| ≤ β)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hsupp : ∀ e ∉ S₀, linkOsc e F = 0)
    (hB : ∀ e ∈ S₀, linkOsc e F ≤ B) :
    |inhomExpectation3 M w F -
      inhomExpectation3 M (fun p => if p ∈ S then w p else 0) F| ≤
      288 * (S₀.card : ℝ) ^ 2 * B * β * (8208 * β) ^ (R + 1) := by
  -- Turn off any finite subset `D ⊆ Finset.univ \ S` one plaquette at a time
  let zeroOn : Finset (Plaquette4D M) → Plaquette4D M → ℝ :=
    fun D p => if p ∈ D then 0 else w p
  have hzero_ub : ∀ (D : Finset (Plaquette4D M)) (p : Plaquette4D M), |zeroOn D p| ≤ β := by
    intro D p; dsimp [zeroOn]; split_ifs
    · rw [abs_zero]; exact le_of_lt hβ_pos
    · exact hw p
  let maxOverD : Plaquette4D M → ℝ := fun p₀ =>
    (Finset.univ : Finset (Finset (Plaquette4D M))).sup' ⟨∅, Finset.mem_univ ∅⟩ fun D =>
      |inhomExpectation3 M (zeroOn (D.erase p₀)) F -
        inhomExpectation3 M (zeroOn (insert p₀ D)) F|
  have hmax_nn : ∀ p₀ : Plaquette4D M, 0 ≤ maxOverD p₀ := fun p₀ =>
    le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun D : Finset (Plaquette4D M) =>
        |inhomExpectation3 M (zeroOn (D.erase p₀)) F -
          inhomExpectation3 M (zeroOn (insert p₀ D)) F|) (Finset.mem_univ ∅))
  have hind_D : ∀ D : Finset (Plaquette4D M),
      |inhomExpectation3 M w F - inhomExpectation3 M (zeroOn D) F| ≤
        ∑ p₀ ∈ D, maxOverD p₀ := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      have hw0 : zeroOn ∅ = w := by funext p; simp [zeroOn]
      simp [hw0]
    | insert p₀ D hp₀ ih =>
      rw [Finset.sum_insert hp₀]
      have herase : zeroOn D = zeroOn (D.erase p₀) := by
        rw [Finset.erase_eq_of_notMem hp₀]
      have hstep : |inhomExpectation3 M (zeroOn D) F -
          inhomExpectation3 M (zeroOn (insert p₀ D)) F| ≤ maxOverD p₀ := by
        rw [herase]
        exact Finset.le_sup' (f := fun E : Finset (Plaquette4D M) =>
          |inhomExpectation3 M (zeroOn (E.erase p₀)) F -
            inhomExpectation3 M (zeroOn (insert p₀ E)) F|) (Finset.mem_univ D)
      calc
        |inhomExpectation3 M w F - inhomExpectation3 M (zeroOn (insert p₀ D)) F|
            ≤ |inhomExpectation3 M w F - inhomExpectation3 M (zeroOn D) F| +
              |inhomExpectation3 M (zeroOn D) F -
                inhomExpectation3 M (zeroOn (insert p₀ D)) F| :=
              abs_sub_le _ _ _
        _ ≤ (∑ p ∈ D, maxOverD p) + maxOverD p₀ := add_le_add ih hstep
        _ = maxOverD p₀ + ∑ p ∈ D, maxOverD p := add_comm _ _
  have hdecay_max : ∀ r : ℕ, ∀ p₀ ∉ activePlaquettes S₀ r,
      maxOverD p₀ ≤ (24 * (S₀.card : ℝ) * B * β) * (432 * β) ^ (r + 1) := by
    intro r p₀ hp₀
    dsimp [maxOverD]
    refine Finset.sup'_le _ _ fun D _ => ?_
    have hdiff : ∀ p ≠ p₀, zeroOn (D.erase p₀) p = zeroOn (insert p₀ D) p := by
      intro p hp
      simp [zeroOn, hp]
    have hr_links : ∀ e ∈ plaquetteLinks p₀, r + 1 ≤ boundedDist S₀ r e :=
      fun e he => le_boundedDist_of_not_mem_activePlaquettes (le_refl r) hp₀ he
    have hsingle := abs_inhomExpectation3_sub_single_plaquette_le S₀ r hdiff
      hβ_pos (by linarith) (hzero_ub (D.erase p₀)) (hzero_ub (insert p₀ D)) hr_links hF
    dsimp only at hsingle
    have hΔ_le : |zeroOn (D.erase p₀) p₀ - zeroOn (insert p₀ D) p₀| ≤ β := by
      have h1 : zeroOn (D.erase p₀) p₀ = w p₀ := by simp [zeroOn]
      have h2 : zeroOn (insert p₀ D) p₀ = 0 := by simp [zeroOn]
      rw [h1, h2, sub_zero]
      exact hw p₀
    have hΦ_le : weightedOsc S₀ r (1 / (432 * β)) F ≤ (S₀.card : ℝ) * B :=
      weightedOsc_le_of_supported S₀ r (1 / (432 * β)) hsupp hB
    have hΦ_nn : 0 ≤ weightedOsc S₀ r (1 / (432 * β)) F :=
      weightedOsc_nonneg S₀ r (by positivity) hF
    calc
      |inhomExpectation3 M (zeroOn (D.erase p₀)) F -
          inhomExpectation3 M (zeroOn (insert p₀ D)) F|
          ≤ 24 * |zeroOn (D.erase p₀) p₀ - zeroOn (insert p₀ D) p₀| *
              weightedOsc S₀ r (1 / (432 * β)) F * (432 * β) ^ (r + 1) := hsingle
      _ ≤ 24 * β * ((S₀.card : ℝ) * B) * (432 * β) ^ (r + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
            have h24Δ : 24 * |zeroOn (D.erase p₀) p₀ - zeroOn (insert p₀ D) p₀| ≤ 24 * β :=
              mul_le_mul_of_nonneg_left hΔ_le (by norm_num)
            exact mul_le_mul h24Δ hΦ_le hΦ_nn (by positivity)
      _ = (24 * (S₀.card : ℝ) * B * β) * (432 * β) ^ (r + 1) := by ring
  have hw_eq : (fun p => if p ∈ S then w p else 0) = zeroOn (Finset.univ \ S) := by
    funext p
    dsimp [zeroOn]
    by_cases hp : p ∈ S <;> simp [hp]
  rw [hw_eq]
  calc
    |inhomExpectation3 M w F - inhomExpectation3 M (zeroOn (Finset.univ \ S)) F|
        ≤ ∑ p₀ ∈ Finset.univ \ S, maxOverD p₀ := hind_D (Finset.univ \ S)
    _ ≤ 12 * (S₀.card : ℝ) * (24 * (S₀.card : ℝ) * B * β) * (19 * (432 * β)) ^ (R + 1) :=
          sum_outside_subset_le S₀ hRS hmax_nn
            (by positivity) (by positivity) (by linarith) hdecay_max
    _ = 288 * (S₀.card : ℝ) ^ 2 * B * β * (8208 * β) ^ (R + 1) := by ring


/-- Single-plaquette coupling derivative of `inhomExpectation3` at homogeneous coupling `β`
equals `wilsonCovariance3 M β F (fun U => plaquetteRealTrace U Q)`. -/
theorem hasDerivAt_inhomExpectation3_single_plaquette (M : ℕ) [NeZero M]
    (β : ℝ) (Q : Plaquette4D M) {F : GaugeConfig3 M → ℝ} (hF : Continuous F) :
    HasDerivAt
      (fun t : ℝ => inhomExpectation3 M (Function.update (fun _ => β) Q t) F)
      (wilsonCovariance3 M β F (fun U => plaquetteRealTrace U Q))
      β := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  -- Parametric integral derivative helper for `t ↦ ∫ G U * inhomShiftedWeight (update (const β) Q t) U`
  have hparam : ∀ {G : GaugeConfig3 M → ℝ} (hG : Continuous G),
      HasDerivAt
        (fun t : ℝ => ∫ U : GaugeConfig3 M,
          G U * inhomShiftedWeight (Function.update (fun _ => β) Q t) U ∂(configHaar3 M))
        (∫ U : GaugeConfig3 M,
          G U * plaquetteRealTrace U Q *
            inhomShiftedWeight (fun _ => β) U ∂(configHaar3 M))
        β := by
    intro G hG
    obtain ⟨CG, hCG⟩ : ∃ C : ℝ, ∀ U : GaugeConfig3 M, |G U| ≤ C := by
      obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG.abs.continuousOn
      exact ⟨|G U₀|, fun U => hmax (Set.mem_univ U)⟩
    let R_other : GaugeConfig3 M → ℝ := fun U =>
      ∑ p ∈ Finset.univ.erase Q, β * plaquetteRealTrace U p
    have hR_cont : Continuous R_other :=
      continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_plaquetteRealTrace p)
    have hw_decomp : ∀ (t : ℝ) (U : GaugeConfig3 M),
        inhomShiftedWeight (Function.update (fun _ => β) Q t) U =
          Real.exp (t * plaquetteRealTrace U Q + R_other U) := by
      intro t U
      unfold inhomShiftedWeight
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Q)]
      simp only [Function.update_self]
      refine congrArg (t * plaquetteRealTrace U Q + ·) ?_
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
    have hw_at_β : ∀ U : GaugeConfig3 M,
        Real.exp (β * plaquetteRealTrace U Q + R_other U) =
          inhomShiftedWeight (fun _ => β) U := fun U => by
      have h1 := hw_decomp β U
      have h2 : Function.update (fun _ : Plaquette4D M => β) Q β = fun _ => β := by
        funext p; by_cases hp : p = Q <;> simp [hp]
      rw [h2] at h1
      exact h1.symm
    let Pcard : ℝ := (Fintype.card (Plaquette4D M) : ℝ)
    let bound : GaugeConfig3 M → ℝ :=
      fun _ => (max CG 0) * Real.exp ((|β| + 1) * (Pcard + 1))
    have hmeas : ∀ᶠ t in 𝓝 β,
        AEStronglyMeasurable
          (fun U : GaugeConfig3 M =>
            G U * inhomShiftedWeight (Function.update (fun _ => β) Q t) U)
          (configHaar3 M) :=
      Filter.Eventually.of_forall fun t =>
        (hG.mul (continuous_inhomShiftedWeight _)).aestronglyMeasurable
    have hint0 : Integrable
        (fun U : GaugeConfig3 M =>
          G U * inhomShiftedWeight (Function.update (fun _ => β) Q β) U)
        (configHaar3 M) :=
      (hG.mul (continuous_inhomShiftedWeight _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmeas' : AEStronglyMeasurable
        (fun U : GaugeConfig3 M =>
          G U * plaquetteRealTrace U Q * inhomShiftedWeight (fun _ => β) U)
        (configHaar3 M) :=
      ((hG.mul (continuous_plaquetteRealTrace Q)).mul
        (continuous_inhomShiftedWeight _)).aestronglyMeasurable
    have hderiv_pt : ∀ U : GaugeConfig3 M, ∀ t ∈ Metric.ball β 1,
        HasDerivAt
          (fun s : ℝ => G U * inhomShiftedWeight (Function.update (fun _ => β) Q s) U)
          (G U * plaquetteRealTrace U Q *
            inhomShiftedWeight (Function.update (fun _ => β) Q t) U) t := by
      intro U t _
      simp_rw [hw_decomp]
      have hlin : HasDerivAt (fun s : ℝ => s * plaquetteRealTrace U Q + R_other U)
          (plaquetteRealTrace U Q) t := by
        simpa [one_mul, add_zero] using
          ((hasDerivAt_id t).mul_const (plaquetteRealTrace U Q)).add_const (R_other U)
      convert (hlin.exp).const_mul (G U) using 1
      ring
    have hle : ∀ᵐ U ∂(configHaar3 M), ∀ t ∈ Metric.ball β 1,
        ‖G U * plaquetteRealTrace U Q *
          inhomShiftedWeight (Function.update (fun _ => β) Q t) U‖ ≤ bound U := by
      refine Filter.Eventually.of_forall fun U t ht => ?_
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht_abs : |t| ≤ |β| + 1 := by
        have := abs_sub_abs_le_abs_sub t β; linarith
      have hexp_ub : inhomShiftedWeight (Function.update (fun _ => β) Q t) U ≤
          Real.exp ((|β| + 1) * (Pcard + 1)) := by
        unfold inhomShiftedWeight
        apply Real.exp_le_exp.mpr
        calc
          (∑ p : Plaquette4D M,
              Function.update (fun _ => β) Q t p * plaquetteRealTrace U p)
              ≤ ∑ p : Plaquette4D M,
                  |Function.update (fun _ => β) Q t p * plaquetteRealTrace U p| :=
                (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _p : Plaquette4D M, (|β| + 1) := by
                refine Finset.sum_le_sum fun p _ => ?_
                rw [abs_mul]
                have hwp : |Function.update (fun _ => β) Q t p| ≤ |β| + 1 := by
                  by_cases hp : p = Q
                  · subst hp; simp [ht_abs]
                  · simp [hp]
                calc
                  |Function.update (fun _ => β) Q t p| * |plaquetteRealTrace U p|
                      ≤ (|β| + 1) * 1 :=
                        mul_le_mul hwp (abs_plaquetteRealTrace_le_one U p)
                          (abs_nonneg _) (by positivity)
                  _ = |β| + 1 := mul_one _
          _ = Pcard * (|β| + 1) := by simp [Pcard]; ring
          _ ≤ (|β| + 1) * (Pcard + 1) := by
                have hP_nn : 0 ≤ Pcard := Nat.cast_nonneg _
                nlinarith [abs_nonneg β]
      have hCG_le : |G U| ≤ max CG 0 := (hCG U).trans (le_max_left _ _)
      have hCG_nn : 0 ≤ max CG 0 := le_max_right _ _
      have hw_pos : 0 < inhomShiftedWeight (Function.update (fun _ => β) Q t) U := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw_pos]
      dsimp [bound]
      have hprod1 : |G U| * |plaquetteRealTrace U Q| ≤ max CG 0 := by
        calc
          |G U| * |plaquetteRealTrace U Q| ≤ max CG 0 * 1 :=
              mul_le_mul hCG_le (abs_plaquetteRealTrace_le_one U Q) (abs_nonneg _) hCG_nn
          _ = max CG 0 := mul_one _
      exact mul_le_mul hprod1 hexp_ub (le_of_lt hw_pos) hCG_nn
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds β zero_lt_one) hmeas hint0
      (by
        have h2 : Function.update (fun _ : Plaquette4D M => β) Q β = fun _ => β := by
          funext p; by_cases hp : p = Q <;> simp [hp]
        simpa [h2] using hmeas')
      hle (integrable_const _) (Filter.Eventually.of_forall hderiv_pt)).2
    have h2 : Function.update (fun _ : Plaquette4D M => β) Q β = fun _ => β := by
      funext p; by_cases hp : p = Q <;> simp [hp]
    simpa [h2] using hdom
  have hnum := hparam hF
  have hden := hparam (continuous_const (y := (1 : ℝ)))
  simp_rw [one_mul] at hden
  have h2 : Function.update (fun _ : Plaquette4D M => β) Q β = fun _ => β := by
    funext p; by_cases hp : p = Q <;> simp [hp]
  have hZ_ne : inhomPartition3 M (Function.update (fun _ => β) Q β) ≠ 0 :=
    ne_of_gt (inhomPartition3_pos M _)
  have hquot := hnum.div hden hZ_ne
  unfold inhomExpectation3 inhomPartition3
  convert hquot using 1
  rw [h2, wilsonCovariance3_eq_expectation_mul_sub M β hF (continuous_plaquetteRealTrace Q),
    ← inhomExpectation3_const_coupling M β (fun U => F U * plaquetteRealTrace U Q),
    ← inhomExpectation3_const_coupling M β F,
    ← inhomExpectation3_const_coupling M β (fun U => plaquetteRealTrace U Q)]
  unfold inhomExpectation3 inhomPartition3
  have hZ0_ne : (∫ U : GaugeConfig3 M, inhomShiftedWeight (fun _ => β) U ∂(configHaar3 M)) ≠ 0 :=
    ne_of_gt (inhomPartition3_pos M (fun _ => β))
  field_simp [hZ0_ne]

/-- **Exponential Single-Plaquette Covariance Decay**:
For `0 < β ≤ 1 / 24624` and `Q ∉ activePlaquettes S₀ r`,
`|Cov_{M, β}(F, u_Q)| ≤ 24 * |S₀| * B * (648 * β)^{r+1}`. -/
theorem abs_wilsonCovariance3_plaquette_le {M : ℕ} [NeZero M]
    (S₀ : Finset (Link4D M)) {r : ℕ} {Q : Plaquette4D M}
    (hQ : Q ∉ activePlaquettes S₀ r)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_ub : β ≤ 1 / 24624)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F)
    {B : ℝ} (hsupp : ∀ e ∉ S₀, linkOsc e F = 0)
    (hB : ∀ e ∈ S₀, linkOsc e F ≤ B) :
    |wilsonCovariance3 M β F (fun U => plaquetteRealTrace U Q)| ≤
      24 * (S₀.card : ℝ) * B * (648 * β) ^ (r + 1) := by
  let g : ℝ → ℝ := fun t => inhomExpectation3 M (Function.update (fun _ => β) Q t) F
  have hderiv : HasDerivAt g (wilsonCovariance3 M β F (fun U => plaquetteRealTrace U Q)) β :=
    hasDerivAt_inhomExpectation3_single_plaquette M β Q hF
  set β_max : ℝ := (3 / 2 : ℝ) * β
  have hβmax_pos : 0 < β_max := by dsimp [β_max]; positivity
  have hβmax_ub : β_max ≤ 1 / 432 := by dsimp [β_max]; linarith
  -- Lipschitz bound on `|g (β + h) - g β|` for `|h| ≤ β / 2`
  have hlip : ∀ h : ℝ, |h| ≤ β / 2 →
      |g (β + h) - g β| ≤ (24 * (S₀.card : ℝ) * B * (648 * β) ^ (r + 1)) * |h| := by
    intro h hh
    have hw1 : ∀ p : Plaquette4D M, |Function.update (fun _ => β) Q (β + h) p| ≤ β_max := by
      intro p
      by_cases hp : p = Q
      · subst hp; simp only [Function.update_self]
        have := abs_add_le β h
        rw [abs_of_pos hβ_pos] at this
        dsimp [β_max]; linarith
      · simp only [Function.update_of_ne hp, abs_of_pos hβ_pos]
        dsimp [β_max]; linarith
    have hw2 : ∀ p : Plaquette4D M, |Function.update (fun _ => β) Q β p| ≤ β_max := by
      intro p
      by_cases hp : p = Q <;> simp [hp, abs_of_pos hβ_pos, β_max] <;> linarith
    have hdiff : ∀ p ≠ Q,
        Function.update (fun _ : Plaquette4D M => β) Q (β + h) p =
          Function.update (fun _ : Plaquette4D M => β) Q β p := by
      intro p hp; simp [hp]
    have hr_links : ∀ e ∈ plaquetteLinks Q, r + 1 ≤ boundedDist S₀ r e :=
      fun e he => le_boundedDist_of_not_mem_activePlaquettes (le_refl r) hQ he
    have hsingle := abs_inhomExpectation3_sub_single_plaquette_le S₀ r hdiff
      hβmax_pos hβmax_ub hw1 hw2 hr_links hF
    dsimp only at hsingle
    have hΦ_le : weightedOsc S₀ r (1 / (432 * β_max)) F ≤ (S₀.card : ℝ) * B :=
      weightedOsc_le_of_supported S₀ r _ hsupp hB
    have hΔ : |Function.update (fun _ : Plaquette4D M => β) Q (β + h) Q -
        Function.update (fun _ : Plaquette4D M => β) Q β Q| = |h| := by
      simp
    rw [hΔ] at hsingle
    have h432 : 432 * β_max = 648 * β := by dsimp [β_max]; ring
    rw [h432] at hsingle
    have hΦ_le' : weightedOsc S₀ r (1 / (648 * β)) F ≤ (S₀.card : ℝ) * B :=
      weightedOsc_le_of_supported S₀ r _ hsupp hB
    calc
      |g (β + h) - g β|
          ≤ 24 * |h| * weightedOsc S₀ r (1 / (648 * β)) F * (648 * β) ^ (r + 1) := hsingle
      _ ≤ 24 * |h| * ((S₀.card : ℝ) * B) * (648 * β) ^ (r + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
            exact mul_le_mul_of_nonneg_left hΦ_le' (mul_nonneg (by norm_num) (abs_nonneg h))
      _ = (24 * (S₀.card : ℝ) * B * (648 * β) ^ (r + 1)) * |h| := by ring
  -- Evaluate along `h_n = (β / 2) / (n + 1 : ℝ) → 0` in `𝓝[≠] 0`
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).abs
  let hseq : ℕ → ℝ := fun n => (β / 2) / ((n : ℝ) + 1)
  have hhseq_pos : ∀ n : ℕ, 0 < hseq n := fun n => div_pos (by positivity) (by positivity)
  have hhseq_le : ∀ n : ℕ, |hseq n| ≤ β / 2 := by
    intro n
    rw [abs_of_pos (hhseq_pos n)]
    dsimp [hseq]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hhseq_tendsto : Tendsto hseq atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => ne_of_gt (hhseq_pos n)⟩
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [hseq, div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul h1
  have hcomp := hslope.comp hhseq_tendsto
  refine le_of_tendsto hcomp (Filter.Eventually.of_forall fun n => ?_)
  dsimp [Function.comp]
  rw [abs_mul, abs_inv, abs_of_pos (hhseq_pos n), inv_mul_le_iff₀ (hhseq_pos n), mul_comm]
  simpa [abs_of_pos (hhseq_pos n)] using hlip (hseq n) (hhseq_le n)

/-- **Volume-Uniform Covariance Tail Sum Bound**:
For `0 < β ≤ 1 / 24624` and `S ⊇ activePlaquettes S₀ R`,
`∑_{Q ∉ S} |Cov_{M, β}(F, u_Q)| ≤ 288 * |S₀|² * B * (12312 * β)^{R+1}`. -/
theorem sum_abs_wilsonCovariance3_outside_le {M : ℕ} [NeZero M]
    (S₀ : Finset (Link4D M)) {R : ℕ} {S : Finset (Plaquette4D M)}
    (hRS : activePlaquettes S₀ R ⊆ S)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_ub : β ≤ 1 / 24624)
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hsupp : ∀ e ∉ S₀, linkOsc e F = 0)
    (hB : ∀ e ∈ S₀, linkOsc e F ≤ B) :
    (∑ Q ∈ Finset.univ \ S,
      |wilsonCovariance3 M β F (fun U => plaquetteRealTrace U Q)|) ≤
      288 * (S₀.card : ℝ) ^ 2 * B * (12312 * β) ^ (R + 1) := by
  have h1 := sum_outside_subset_le S₀ hRS
    (f_err := fun Q => |wilsonCovariance3 M β F (fun U => plaquetteRealTrace U Q)|)
    (fun _ => abs_nonneg _)
    (C₀ := 24 * (S₀.card : ℝ) * B) (c := 648 * β)
    (by positivity) (by positivity) (by linarith)
    (fun r Q hQ => abs_wilsonCovariance3_plaquette_le S₀ hQ hβ_pos hβ_ub hF hsupp hB)
  calc
    (∑ Q ∈ Finset.univ \ S,
        |wilsonCovariance3 M β F (fun U => plaquetteRealTrace U Q)|)
        ≤ 12 * (S₀.card : ℝ) * (24 * (S₀.card : ℝ) * B) * (19 * (648 * β)) ^ (R + 1) := h1
    _ = 288 * (S₀.card : ℝ) ^ 2 * B * (12312 * β) ^ (R + 1) := by ring

/-! ## Section 4: Witness Support Reachability and Unwrapped Coordinate-Cube `M`-Independence -/

/-- Undirected link support of `witnessLoop M`. -/
def witnessLinks (M : ℕ) [NeZero M] : Finset (Link4D M) :=
  ((witnessLoop M).map Prod.fst).toFinset

theorem card_witnessLinks_le (M : ℕ) [NeZero M] : (witnessLinks M).card ≤ 62 := by
  unfold witnessLinks witnessLoop
  calc
    (((witnessLoopBoxIds.map (embedBoxStep M)).map Prod.fst).toFinset).card
        ≤ ((witnessLoopBoxIds.map (embedBoxStep M)).map Prod.fst).length := List.toFinset_card_le _
    _ = witnessLoopBoxIds.length := by simp
    _ = 62 := by decide

theorem wilsonLoopReal_witness_update_of_not_mem {M : ℕ} [NeZero M]
    (U : GaugeConfig3 M) {e : Link4D M} (he : e ∉ witnessLinks M) (g : SU3) :
    wilsonLoopReal (witnessLoop M) (Function.update U e g) =
      wilsonLoopReal (witnessLoop M) U := by
  have hnot : e ∉ (witnessLoop M).map Prod.fst := fun hm =>
    he (List.mem_toFinset.mpr hm)
  unfold wilsonLoopReal
  rw [loopHolonomy_update_of_not_mem U e g hnot]

theorem subsetPlaquetteRealTrace_update_of_not_mem {M : ℕ}
    (S : Finset (Plaquette4D M)) (U : GaugeConfig3 M) {e : Link4D M}
    (he : ∀ p ∈ S, e ∉ plaquetteLinks p) (g : SU3) :
    subsetPlaquetteRealTrace S (Function.update U e g) =
      subsetPlaquetteRealTrace S U := by
  unfold subsetPlaquetteRealTrace
  exact Finset.sum_congr rfl fun p hp => plaquetteRealTrace_update_of_not_mem U p (he p hp) g

theorem linkOsc_eq_zero_of_update_eq {M : ℕ} {e : Link4D M}
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F)
    (hinv : ∀ (U : GaugeConfig3 M) (g : SU3), F (Function.update U e g) = F U) :
    linkOsc e F = 0 := by
  apply le_antisymm
  · refine linkOsc_le_of_forall e F fun U g₁ g₂ => ?_
    rw [hinv U g₁, hinv U g₂, sub_self, abs_zero]
  · exact linkOsc_nonneg e hF

theorem linkOsc_le_two_mul_of_abs_le {M : ℕ} (e : Link4D M)
    {F : GaugeConfig3 M → ℝ} {C : ℝ} (hC : ∀ U : GaugeConfig3 M, |F U| ≤ C) :
    linkOsc e F ≤ 2 * C := by
  refine linkOsc_le_of_forall e F fun U g₁ g₂ => ?_
  calc
    |F (Function.update U e g₁) - F (Function.update U e g₂)|
        ≤ |F (Function.update U e g₁)| + |F (Function.update U e g₂)| := abs_sub _ _
    _ ≤ C + C := add_le_add (hC _) (hC _)
    _ = 2 * C := by ring

theorem linkOsc_wilsonLoopReal_witness_eq_zero_of_not_mem {M : ℕ} [NeZero M]
    {e : Link4D M} (he : e ∉ witnessLinks M) :
    linkOsc e (wilsonLoopReal (witnessLoop M)) = 0 :=
  linkOsc_eq_zero_of_update_eq (continuous_wilsonLoopReal (witnessLoop M))
    fun U g => wilsonLoopReal_witness_update_of_not_mem U he g

theorem linkOsc_wilsonLoopReal_le_two {M : ℕ} (w : List (OrientedLink4D M)) (e : Link4D M) :
    linkOsc e (wilsonLoopReal w) ≤ 2 := by
  simpa using linkOsc_le_two_mul_of_abs_le e (abs_wilsonLoopReal_le_one w)

/-- Combined support of `witnessLoop M` and `witnessPlaquette M` (`≤ 66` links). -/
def witnessAndPlaqLinks (M : ℕ) [NeZero M] : Finset (Link4D M) :=
  witnessLinks M ∪ plaquetteLinks (witnessPlaquette M)

theorem card_witnessAndPlaqLinks_le (M : ℕ) [NeZero M] :
    (witnessAndPlaqLinks M).card ≤ 66 := by
  unfold witnessAndPlaqLinks
  calc
    (witnessLinks M ∪ plaquetteLinks (witnessPlaquette M)).card
        ≤ (witnessLinks M).card + (plaquetteLinks (witnessPlaquette M)).card :=
          Finset.card_union_le _ _
    _ ≤ 62 + 4 := Nat.add_le_add (card_witnessLinks_le M) (card_plaquetteLinks_le_four _)
    _ = 66 := by norm_num

private theorem mem_linkBall_switch_dir {M : ℕ} [NeZero M] {S₀ : Finset (Link4D M)} {r : ℕ}
    {x : Site4D M} {μ : Fin 4} (h : (x, μ) ∈ linkBall S₀ r) (ν : Fin 4) :
    (x, ν) ∈ linkBall S₀ (r + 1) := by
  by_cases hne : ν = μ
  · subst hne; exact subset_linkBall_succ S₀ r h
  · refine mem_linkBall_succ_of_neighbor h ?_
    let p : Plaquette4D M := ⟨(x, min μ ν, max μ ν), min_lt_max.mpr (Ne.symm hne)⟩
    unfold neighborLinks
    rw [Finset.mem_biUnion]
    refine ⟨p, (mem_incidentPlaquettes_iff (x, μ) p).mpr ?_, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
    · unfold plaquetteLinks
      rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
      · simp [p, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      · simp [p, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
    · intro heq; exact hne (Prod.mk.inj heq).2
    · unfold plaquetteLinks
      rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
      · simp [p, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      · simp [p, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]

private theorem mem_linkBall_shiftSite {M : ℕ} [NeZero M] {S₀ : Finset (Link4D M)} {r : ℕ}
    {x : Site4D M} {μ : Fin 4} (h : (x, μ) ∈ linkBall S₀ r) (k : Fin 4) :
    (shiftSite x k, μ) ∈ linkBall S₀ (r + 3) := by
  let α : Fin 4 := if k = 0 then 1 else 0
  have hα_ne : α ≠ k := by dsimp [α]; split_ifs with hk <;> omega
  have h1 : (x, α) ∈ linkBall S₀ (r + 1) := mem_linkBall_switch_dir h α
  have h2 : (shiftSite x k, α) ∈ linkBall S₀ (r + 2) := by
    by_cases heq : (shiftSite x k, α) = (x, α)
    · rw [heq]; exact subset_linkBall_succ S₀ (r + 1) h1
    · refine mem_linkBall_succ_of_neighbor h1 ?_
      let p : Plaquette4D M := ⟨(x, min α k, max α k), min_lt_max.mpr hα_ne⟩
      unfold neighborLinks
      rw [Finset.mem_biUnion]
      refine ⟨p, (mem_incidentPlaquettes_iff (x, α) p).mpr ?_, Finset.mem_erase.mpr ⟨heq, ?_⟩⟩
      · unfold plaquetteLinks
        rcases lt_or_gt_of_ne hα_ne with hlt | hgt
        · simp [p, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        · simp [p, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      · unfold plaquetteLinks
        rcases lt_or_gt_of_ne hα_ne with hlt | hgt
        · simp [p, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        · simp [p, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
  exact mem_linkBall_switch_dir h2 μ

private theorem mem_linkBall_unShiftSite {M : ℕ} [NeZero M] {S₀ : Finset (Link4D M)} {r : ℕ}
    {x : Site4D M} {μ : Fin 4} (h : (x, μ) ∈ linkBall S₀ r) (k : Fin 4) :
    (unShiftSite x k, μ) ∈ linkBall S₀ (r + 3) := by
  let α : Fin 4 := if k = 0 then 1 else 0
  have hα_ne : α ≠ k := by dsimp [α]; split_ifs with hk <;> omega
  have h1 : (x, α) ∈ linkBall S₀ (r + 1) := mem_linkBall_switch_dir h α
  have h2 : (unShiftSite x k, α) ∈ linkBall S₀ (r + 2) := by
    set y : Site4D M := unShiftSite x k
    by_cases heq : (y, α) = (x, α)
    · rw [heq]; exact subset_linkBall_succ S₀ (r + 1) h1
    · refine mem_linkBall_succ_of_neighbor h1 ?_
      have hsy : shiftSite y k = x := shiftSite_unShiftSite x k
      let p : Plaquette4D M := ⟨(y, min α k, max α k), min_lt_max.mpr hα_ne⟩
      unfold neighborLinks
      rw [Finset.mem_biUnion]
      refine ⟨p, (mem_incidentPlaquettes_iff (x, α) p).mpr ?_, Finset.mem_erase.mpr ⟨heq, ?_⟩⟩
      · unfold plaquetteLinks
        rcases lt_or_gt_of_ne hα_ne with hlt | hgt
        · simp [p, hsy, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        · simp [p, hsy, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      · unfold plaquetteLinks
        rcases lt_or_gt_of_ne hα_ne with hlt | hgt
        · simp [p, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        · simp [p, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
  exact mem_linkBall_switch_dir h2 μ

private theorem mem_linkBall_add_coord {M : ℕ} [NeZero M] {S₀ : Finset (Link4D M)}
    (k : Fin 4) {μ : Fin 4} :
    ∀ (n r : ℕ) {x : Site4D M}, (x, μ) ∈ linkBall S₀ r →
      (Function.update x k (x k + (n : ZMod M)), μ) ∈ linkBall S₀ (r + 3 * n)
  | 0, r, x, hx => by
    have hEq : Function.update x k (x k + 0) = x := by simp
    simpa [hEq] using hx
  | n + 1, r, x, hx => by
    have ih := mem_linkBall_add_coord k n r hx
    have hstep := mem_linkBall_shiftSite ih k
    have hupd : shiftSite (Function.update x k (x k + (n : ZMod M))) k =
        Function.update x k (x k + ((n + 1 : ℕ) : ZMod M)) := by
      unfold shiftSite
      funext i
      by_cases hi : i = k
      · subst hi; simp [add_assoc]
      · simp [hi]
    rw [hupd] at hstep
    have hr : r + 3 * n + 3 = r + 3 * (n + 1) := by omega
    rwa [hr] at hstep

private theorem mem_of_site_eq {M : ℕ} {B : Finset (Link4D M)}
    {x₁ x₂ : Site4D M} {μ : Fin 4} (hx : x₁ = x₂) (hm : (x₁, μ) ∈ B) :
    (x₂, μ) ∈ B :=
  hx ▸ hm

private theorem unShiftSite_seed_eq_zero (M : ℕ) :
    unShiftSite (embedBoxSite M ⟨0, 1, 0, 0, 2⟩) 1 = fun _ => (0 : ZMod M) := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  funext i
  fin_cases i <;> dsimp only
  · change Function.update (embedBoxSite M ⟨0, 1, 0, 0, 2⟩) 1 _ 0 = 0
    rw [Function.update_of_ne h01]; exact Nat.cast_zero
  · change ((1 : ℕ) : ZMod M) - 1 = 0
    rw [Nat.cast_one, sub_self]
  · change Function.update (embedBoxSite M ⟨0, 1, 0, 0, 2⟩) 1 _ 2 = 0
    rw [Function.update_of_ne h21]; exact Nat.cast_zero
  · change Function.update (embedBoxSite M ⟨0, 1, 0, 0, 2⟩) 1 _ 3 = 0
    rw [Function.update_of_ne h31]; exact Nat.cast_zero

private theorem update_four_coords_eq_embedBoxSite (M : ℕ) (pa : BoxAddr) :
    let orig : Site4D M := fun _ => (0 : ZMod M)
    let s1 : Site4D M := Function.update orig 0 (orig 0 + (pa.x0 : ZMod M))
    let s2 : Site4D M := Function.update s1 1 (s1 1 + (pa.x1 : ZMod M))
    let s3 : Site4D M := Function.update s2 2 (s2 2 + (pa.x2 : ZMod M))
    Function.update s3 3 (s3 3 + (pa.x3 : ZMod M)) = embedBoxSite M pa := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  intro orig s1 s2 s3
  funext i
  fin_cases i <;> dsimp only
  · change Function.update s3 3 _ 0 = (pa.x0 : ZMod M)
    rw [Function.update_of_ne h03]
    change Function.update s2 2 _ 0 = _
    rw [Function.update_of_ne h02]
    change Function.update s1 1 _ 0 = _
    rw [Function.update_of_ne h01]
    change Function.update orig 0 _ 0 = _
    rw [Function.update_self]
    exact zero_add (pa.x0 : ZMod M)
  · change Function.update s3 3 _ 1 = (pa.x1 : ZMod M)
    rw [Function.update_of_ne h13]
    change Function.update s2 2 _ 1 = _
    rw [Function.update_of_ne h12]
    change Function.update s1 1 _ 1 = _
    rw [Function.update_self]
    change Function.update orig 0 _ 1 + _ = _
    rw [Function.update_of_ne h01.symm]
    exact zero_add (pa.x1 : ZMod M)
  · change Function.update s3 3 _ 2 = (pa.x2 : ZMod M)
    rw [Function.update_of_ne h23]
    change Function.update s2 2 _ 2 = _
    rw [Function.update_self]
    change Function.update s1 1 _ 2 + _ = _
    rw [Function.update_of_ne h12.symm]
    change Function.update orig 0 _ 2 + _ = _
    rw [Function.update_of_ne h02.symm]
    exact zero_add (pa.x2 : ZMod M)
  · change Function.update s3 3 _ 3 = (pa.x3 : ZMod M)
    rw [Function.update_self]
    change Function.update s2 2 _ 3 + _ = _
    rw [Function.update_of_ne h23.symm]
    change Function.update s1 1 _ 3 + _ = _
    rw [Function.update_of_ne h13.symm]
    change Function.update orig 0 _ 3 + _ = _
    rw [Function.update_of_ne h03.symm]
    exact zero_add (pa.x3 : ZMod M)

private theorem mem_activePlaquettes_of_mem_linkBall {M : ℕ} [NeZero M]
    {S₀ : Finset (Link4D M)} {r : ℕ} {e : Link4D M} {p : Plaquette4D M}
    (he : e ∈ linkBall S₀ r) (hp : e ∈ plaquetteLinks p) :
    p ∈ activePlaquettes S₀ r := by
  rw [activePlaquettes, Finset.mem_biUnion]
  exact ⟨e, he, (mem_incidentPlaquettes_iff e p).mpr hp⟩

private theorem embedBoxPlaq_mem_activePlaquettes {M : ℕ} [NeZero M]
    (Sw : Finset (Link4D M)) {R : ℕ}
    (hseed : (embedBoxSite M ⟨0, 1, 0, 0, 2⟩, ⟨2 % 4, Nat.mod_lt _ (by decide)⟩) ∈ linkBall Sw 0)
    (pa : BoxAddr)
    (hR : 0 + 3 + 1 + 3 * pa.x0 + 3 * pa.x1 + 3 * pa.x2 + 3 * pa.x3 + 1 ≤ R) :
    embedBoxPlaq M pa ∈ activePlaquettes Sw R := by
  have hstep2 := mem_linkBall_switch_dir (mem_linkBall_unShiftSite hseed 1) 0
  have horig_link := mem_of_site_eq (B := linkBall Sw (0 + 3 + 1))
    (unShiftSite_seed_eq_zero M) hstep2
  have hw0 := mem_linkBall_add_coord (0 : Fin 4) pa.x0 (0 + 3 + 1) horig_link
  have hw1 := mem_linkBall_add_coord (1 : Fin 4) pa.x1 (0 + 3 + 1 + 3 * pa.x0) hw0
  have hw2 := mem_linkBall_add_coord (2 : Fin 4) pa.x2 (0 + 3 + 1 + 3 * pa.x0 + 3 * pa.x1) hw1
  have hw3 := mem_linkBall_add_coord (3 : Fin 4) pa.x3
    (0 + 3 + 1 + 3 * pa.x0 + 3 * pa.x1 + 3 * pa.x2) hw2
  have hw4 := mem_of_site_eq
    (B := linkBall Sw (0 + 3 + 1 + 3 * pa.x0 + 3 * pa.x1 + 3 * pa.x2 + 3 * pa.x3))
    (update_four_coords_eq_embedBoxSite M pa) hw3
  let μ₁ : Fin 4 := ⟨(planeDirs pa.s).1, lt_trans (planeDirs_lt pa.s).1 (planeDirs_lt pa.s).2⟩
  have hw_dir := mem_linkBall_switch_dir hw4 μ₁
  have hmemR : (embedBoxSite M pa, μ₁) ∈ linkBall Sw R :=
    linkBall_mono Sw hR hw_dir
  exact mem_activePlaquettes_of_mem_linkBall hmemR (Finset.mem_insert_self _ _)

private theorem seed_mem_witnessLinks (M : ℕ) [NeZero M] :
    (embedBoxSite M ⟨0, 1, 0, 0, 2⟩, ⟨2 % 4, Nat.mod_lt _ (by decide)⟩) ∈
      linkBall (witnessLinks M) 0 := by
  have hmem_box : (⟨0, 1, 0, 0, 2⟩, true) ∈ witnessLoopBoxIds := by decide
  change embedBoxLink M ⟨0, 1, 0, 0, 2⟩ ∈ witnessLinks M
  unfold witnessLinks witnessLoop
  exact List.mem_toFinset.mpr
    (List.mem_map_of_mem (f := Prod.fst)
      (List.mem_map_of_mem (f := embedBoxStep M) hmem_box))

private theorem sigmaEntryFin_radius_le_sixty (j : Fin 56) :
    0 + 3 + 1 + 3 * (sigmaEntryFin j).1.x0 + 3 * (sigmaEntryFin j).1.x1 +
      3 * (sigmaEntryFin j).1.x2 + 3 * (sigmaEntryFin j).1.x3 + 1 ≤ 60 := by
  obtain ⟨h0, h1, h2, h3, _, _, _⟩ := isValidPlaqAddr_bounds (sigmaEntryFin_valid j).1
  omega

/-- Every plaquette of the 56-plaquette minimal surface `Σ_4^(3)` lies inside
`activePlaquettes (witnessLinks M) R` for every `R ≥ 60`. -/
theorem sigmaTuple56_mem_activePlaquettes_of_le {M : ℕ} [NeZero M] {R : ℕ} (hR : 60 ≤ R)
    (j : Fin 56) :
    (sigmaTuple56 M j).1 ∈ activePlaquettes (witnessLinks M) R := by
  have h1 : embedBoxPlaq M (sigmaEntryFin j).1 ∈ activePlaquettes (witnessLinks M) R :=
    embedBoxPlaq_mem_activePlaquettes (witnessLinks M) (seed_mem_witnessLinks M)
      (sigmaEntryFin j).1 ((sigmaEntryFin_radius_le_sixty j).trans hR)
  exact h1

/-- Shifted coordinate map `n ↦ (n : ZMod M) - (L + 1 : ZMod M)` centering `[0, 7]⁴` at `L + 1`. -/
def boxCoordToZMod (M L n : ℕ) : ZMod M :=
  (n : ZMod M) - ((L + 1 : ℕ) : ZMod M)

theorem boxCoordToZMod_succ (M L n : ℕ) :
    boxCoordToZMod M L (n + 1) = boxCoordToZMod M L n + 1 := by
  unfold boxCoordToZMod; push_cast; ring

/-- Coordinate-interval predicate `∀ k, ∃ n ∈ [lo, hi], boxCoordToZMod M L n = x k`. -/
def inCubeRange (M L lo hi : ℕ) (x : Site4D M) : Prop :=
  ∀ k : Fin 4, ∃ n : ℕ, lo ≤ n ∧ n ≤ hi ∧ boxCoordToZMod M L n = x k

theorem inCubeRange_mono {M L lo₁ hi₁ lo₂ hi₂ : ℕ} (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂)
    {x : Site4D M} (hx : inCubeRange M L lo₁ hi₁ x) :
    inCubeRange M L lo₂ hi₂ x := by
  intro k
  obtain ⟨n, h1, h2, h3⟩ := hx k
  exact ⟨n, hlo.trans h1, h2.trans hhi, h3⟩

theorem inCubeRange_shiftSite {M L lo hi : ℕ} {x : Site4D M}
    (hx : inCubeRange M L lo hi x) (μ : Fin 4) :
    inCubeRange M L lo (hi + 1) (shiftSite x μ) := by
  intro k
  obtain ⟨n, h1, h2, h3⟩ := hx k
  by_cases hk : k = μ
  · subst hk
    refine ⟨n + 1, by omega, by omega, ?_⟩
    simp [shiftSite, boxCoordToZMod_succ, h3]
  · refine ⟨n, h1, by omega, ?_⟩
    simp [shiftSite, hk, h3]

theorem inCubeRange_unShiftSite {M L lo hi : ℕ} (hlo : 1 ≤ lo) {x : Site4D M}
    (hx : inCubeRange M L lo hi x) (μ : Fin 4) :
    inCubeRange M L (lo - 1) hi (unShiftSite x μ) := by
  intro k
  obtain ⟨n, h1, h2, h3⟩ := hx k
  by_cases hk : k = μ
  · subst hk
    refine ⟨n - 1, by omega, by omega, ?_⟩
    have hn1 : 1 ≤ n := hlo.trans h1
    have hpred : boxCoordToZMod M L (n - 1) + 1 = boxCoordToZMod M L n := by
      have hs := boxCoordToZMod_succ M L (n - 1)
      have h2' : n - 1 + 1 = n := by omega
      rw [h2'] at hs
      exact hs.symm
    simp only [unShiftSite, Function.update_self, ← h3, ← hpred, add_sub_cancel_right]
  · refine ⟨n, by omega, h2, ?_⟩
    simp [unShiftSite, hk, h3]

private theorem inCubeRange_incidentPlaquette {M L lo hi : ℕ} [NeZero M] (hlo : 1 ≤ lo)
    {e : Link4D M} (he : inCubeRange M L lo hi e.1)
    {p : Plaquette4D M} (hp : p ∈ incidentPlaquettes e) :
    inCubeRange M L (lo - 1) hi p.1.1 := by
  have hm : e ∈ plaquetteLinks p := (mem_incidentPlaquettes_iff e p).mp hp
  unfold plaquetteLinks at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h1 | h2 | h3 | h4
  · rw [← (Prod.mk.inj h1).1]
    exact inCubeRange_mono (by omega) (le_refl _) he
  · have hy : p.1.1 = unShiftSite e.1 p.1.2.1 := by
      rw [(Prod.mk.inj h2).1, unShiftSite_shiftSite]
    rw [hy]; exact inCubeRange_unShiftSite hlo he _
  · have hy : p.1.1 = unShiftSite e.1 p.1.2.2 := by
      rw [(Prod.mk.inj h3).1, unShiftSite_shiftSite]
    rw [hy]; exact inCubeRange_unShiftSite hlo he _
  · rw [← (Prod.mk.inj h4).1]
    exact inCubeRange_mono (by omega) (le_refl _) he

private theorem inCubeRange_plaquetteLink {M L lo hi : ℕ}
    {p : Plaquette4D M} (hp : inCubeRange M L lo hi p.1.1)
    {e : Link4D M} (he : e ∈ plaquetteLinks p) :
    inCubeRange M L lo (hi + 1) e.1 := by
  unfold plaquetteLinks at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with h1 | h2 | h3 | h4
  · rw [(Prod.mk.inj h1).1]; exact inCubeRange_mono (le_refl _) (by omega) hp
  · rw [(Prod.mk.inj h2).1]; exact inCubeRange_shiftSite hp _
  · rw [(Prod.mk.inj h3).1]; exact inCubeRange_shiftSite hp _
  · rw [(Prod.mk.inj h4).1]; exact inCubeRange_mono (le_refl _) (by omega) hp

theorem inCubeRange_linkBall {M L lo hi : ℕ} [NeZero M] {S₀ : Finset (Link4D M)}
    (hS₀ : ∀ e ∈ S₀, inCubeRange M L lo hi e.1) :
    ∀ (r : ℕ), r ≤ lo → ∀ e ∈ linkBall S₀ r, inCubeRange M L (lo - r) (hi + r) e.1
  | 0, _, e, he => by simpa using hS₀ e he
  | r + 1, hr, e', he' => by
    unfold linkBall at he'
    rw [Finset.mem_union] at he'
    rcases he' with hprev | hnb
    · exact inCubeRange_mono (by omega) (by omega)
        (inCubeRange_linkBall hS₀ r (by omega) e' hprev)
    · rw [Finset.mem_biUnion] at hnb
      rcases hnb with ⟨e, he_ball, he'_nb⟩
      have he_rng := inCubeRange_linkBall hS₀ r (by omega) e he_ball
      unfold neighborLinks at he'_nb
      rw [Finset.mem_biUnion] at he'_nb
      rcases he'_nb with ⟨p, hp_inc, he'_pl⟩
      have hp_rng := inCubeRange_incidentPlaquette (by omega) he_rng hp_inc
      have he'_rng := inCubeRange_plaquetteLink hp_rng (Finset.mem_erase.mp he'_pl).2
      have hlo_eq : lo - r - 1 = lo - (r + 1) := by omega
      have hhi_eq : hi + r + 1 = hi + (r + 1) := by omega
      rwa [hlo_eq, hhi_eq] at he'_rng

/-- Unwrapped finite link index set `[0, 2 L + 9]⁴ × Fin 4` independent of `M`. -/
abbrev BoxLinkIdx (L : ℕ) := (Fin 4 → Fin (2 * L + 10)) × Fin 4

/-- Unwrapped finite plaquette index set `[0, 2 L + 8]⁴ × {(μ, ν) : μ < ν}` independent of `M`. -/
abbrev BoxPlaqIdx (L : ℕ) :=
  { p : (Fin 4 → Fin (2 * L + 9)) × Fin 4 × Fin 4 // p.2.1 < p.2.2 }

def embedCubeLink (M L : ℕ) (idx : BoxLinkIdx L) : Link4D M :=
  ((fun k => boxCoordToZMod M L (idx.1 k).val), idx.2)

def embedCubePlaq (M L : ℕ) (q : BoxPlaqIdx L) : Plaquette4D M :=
  ⟨((fun k => boxCoordToZMod M L (q.1.1 k).val), q.1.2.1, q.1.2.2), q.2⟩

def cubeLinks (M L : ℕ) : Finset (Link4D M) :=
  Finset.univ.image (embedCubeLink M L)

def cubePlaquettes (M L : ℕ) : Finset (Plaquette4D M) :=
  Finset.univ.image (embedCubePlaq M L)

theorem boxCoordToZMod_inj {M L : ℕ} (hM : 2 * L + 10 ≤ M)
    {n₁ n₂ : ℕ} (h1 : n₁ < 2 * L + 10) (h2 : n₂ < 2 * L + 10)
    (heq : boxCoordToZMod M L n₁ = boxCoordToZMod M L n₂) :
    n₁ = n₂ := by
  have : NeZero M := ⟨by omega⟩
  unfold boxCoordToZMod at heq
  have hcast : (n₁ : ZMod M) = (n₂ : ZMod M) := sub_left_inj.mp heq
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le h1 hM),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le h2 hM)] at hval
  exact hval

theorem embedCubeLink_inj {M L : ℕ} (hM : 2 * L + 10 ≤ M) :
    Function.Injective (embedCubeLink M L) := by
  intro a b h
  rcases Prod.mk.inj h with ⟨hsite, hdir⟩
  refine Prod.ext (funext fun k => Fin.ext ?_) hdir
  exact boxCoordToZMod_inj hM (a.1 k).isLt (b.1 k).isLt (congrFun hsite k)

theorem embedCubePlaq_inj {M L : ℕ} (hM : 2 * L + 10 ≤ M) :
    Function.Injective (embedCubePlaq M L) := by
  intro a b h
  have hval := congrArg Subtype.val h
  rcases Prod.mk.inj hval with ⟨hsite, hdirs⟩
  apply Subtype.ext
  refine Prod.ext (funext fun k => Fin.ext ?_) hdirs
  exact boxCoordToZMod_inj hM (by have := (a.1.1 k).isLt; omega)
    (by have := (b.1.1 k).isLt; omega) (congrFun hsite k)

theorem activePlaquettes_subset_cubePlaquettes {M L lo hi r : ℕ} [NeZero M]
    {S₀ : Finset (Link4D M)}
    (hS₀ : ∀ e ∈ S₀, inCubeRange M L lo hi e.1)
    (hlo : r + 1 ≤ lo) (hhi : hi + r ≤ 2 * L + 8) :
    activePlaquettes S₀ r ⊆ cubePlaquettes M L := by
  intro p hp
  rw [activePlaquettes, Finset.mem_biUnion] at hp
  rcases hp with ⟨e, he_ball, hp_inc⟩
  have he_rng := inCubeRange_linkBall hS₀ r (by omega) e he_ball
  have hp_rng := inCubeRange_incidentPlaquette (by omega) he_rng hp_inc
  have hp_rng' : inCubeRange M L 0 (2 * L + 8) p.1.1 :=
    inCubeRange_mono (Nat.zero_le _) hhi hp_rng
  rw [cubePlaquettes, Finset.mem_image]
  let coords : Fin 4 → Fin (2 * L + 9) := fun k =>
    ⟨Classical.choose (hp_rng' k), by
      have := (Classical.choose_spec (hp_rng' k)).2.1; omega⟩
  refine ⟨⟨(coords, p.1.2.1, p.1.2.2), p.2⟩, Finset.mem_univ _, Subtype.ext ?_⟩
  refine Prod.ext (funext fun k => ?_) rfl
  exact (Classical.choose_spec (hp_rng' k)).2.2

theorem inCubeRange_embedBoxSite (M L : ℕ) {pa : BoxAddr}
    (h0 : pa.x0 ≤ 7) (h1 : pa.x1 ≤ 7) (h2 : pa.x2 ≤ 7) (h3 : pa.x3 ≤ 7) :
    inCubeRange M L (L + 1) (L + 8) (embedBoxSite M pa) := by
  intro k
  refine ⟨L + 1 + pa.coord k.val, by omega, ?_, ?_⟩
  · rcases k with ⟨kv, hk⟩; interval_cases kv <;> simp [BoxAddr.coord] <;> omega
  · unfold boxCoordToZMod embedBoxSite; push_cast; ring

theorem inCubeRange_witnessAndPlaqLinks (M L : ℕ) [NeZero M] :
    ∀ e ∈ witnessAndPlaqLinks M, inCubeRange M L (L + 1) (L + 8) e.1 := by
  have hloop_b : ∀ st ∈ witnessLoopBoxIds,
      st.1.x0 ≤ 7 ∧ st.1.x1 ≤ 7 ∧ st.1.x2 ≤ 7 ∧ st.1.x3 ≤ 7 := by decide
  intro e he
  rw [witnessAndPlaqLinks, Finset.mem_union] at he
  rcases he with hw | hq
  · unfold witnessLinks witnessLoop at hw
    rw [List.mem_toFinset, List.mem_map] at hw
    rcases hw with ⟨oe, hoe, rfl⟩
    rw [List.mem_map] at hoe
    rcases hoe with ⟨st, hst, rfl⟩
    rcases hloop_b st hst with ⟨b0, b1, b2, b3⟩
    exact inCubeRange_embedBoxSite M L b0 b1 b2 b3
  · have hv := (sigmaEntryFin_valid 0).1
    rcases isValidPlaqAddr_bounds hv with ⟨b0, b1, b2, b3, _, _, _⟩
    have hbase : inCubeRange M L (L + 1) (L + 7)
        (embedBoxSite M (sigmaEntryFin 0).1) := by
      intro k
      refine ⟨L + 1 + (sigmaEntryFin 0).1.coord k.val, by omega, ?_, ?_⟩
      · rcases k with ⟨kv, hk⟩; interval_cases kv <;> simp [BoxAddr.coord] <;> omega
      · unfold boxCoordToZMod embedBoxSite; push_cast; ring
    exact inCubeRange_plaquetteLink hbase hq

theorem inCubeRange_witnessLinks (M L : ℕ) [NeZero M] :
    ∀ e ∈ witnessLinks M, inCubeRange M L (L + 1) (L + 8) e.1 := fun e he =>
  inCubeRange_witnessAndPlaqLinks M L e (Finset.mem_union_left _ he)

/-- Unwrapped finite-box `SU(3)` configuration space `BoxLinkIdx L → SU3` and product Haar measure. -/
abbrev BoxConfig3 (L : ℕ) := BoxLinkIdx L → SU3

noncomputable def boxHaar3 (L : ℕ) : Measure (BoxConfig3 L) :=
  Measure.pi fun _ : BoxLinkIdx L => su3Haar

/-- Restriction map `GaugeConfig3 M → BoxConfig3 L` pulling back along `embedCubeLink M L`. -/
def restrictToBox (M L : ℕ) (U : GaugeConfig3 M) : BoxConfig3 L :=
  fun idx => U (embedCubeLink M L idx)

/-- For `2 * L + 10 ≤ M`, integrating `Φ (restrictToBox M L U)` over `configHaar3 M` equals
the `M`-independent finite-box integral `∫ V, Φ V ∂(boxHaar3 L)`. -/
theorem integral_comp_restrictToBox {M L : ℕ} [NeZero M] (hM : 2 * L + 10 ≤ M)
    {Φ : BoxConfig3 L → ℝ} (hΦ : Continuous Φ) :
    (∫ U : GaugeConfig3 M, Φ (restrictToBox M L U) ∂(configHaar3 M)) =
      ∫ V : BoxConfig3 L, Φ V ∂(boxHaar3 L) := by
  classical
  have : CompactSpace (BoxConfig3 L) := Pi.compactSpace
  have hinj : Function.Injective (embedCubeLink M L) := embedCubeLink_inj hM
  let p : Link4D M → Prop := fun e => e ∈ Set.range (embedCubeLink M L)
  let SubIn := { e : Link4D M // p e }
  let SubOut := { e : Link4D M // ¬p e }
  have : CompactSpace (SubIn → SU3) := Pi.compactSpace
  have : CompactSpace (SubOut → SU3) := Pi.compactSpace
  let μIn : Measure (SubIn → SU3) := Measure.pi fun _ => su3Haar
  let μOut : Measure (SubOut → SU3) := Measure.pi fun _ => su3Haar
  have : IsProbabilityMeasure μIn := by dsimp [μIn]; infer_instance
  have : IsProbabilityMeasure μOut := by dsimp [μOut]; infer_instance
  let eSplit : GaugeConfig3 M ≃ᵐ ((SubIn → SU3) × (SubOut → SU3)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D M => SU3) p
  have hmp1 : MeasurePreserving eSplit (configHaar3 M) (μIn.prod μOut) := by
    dsimp [configHaar3, eSplit, μIn, μOut]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D M => su3Haar) p
  let eqIdx : BoxLinkIdx L ≃ SubIn := Equiv.ofInjective (embedCubeLink M L) hinj
  let mEq : (SubIn → SU3) ≃ᵐ BoxConfig3 L :=
    MeasurableEquiv.piCongrLeft (fun _ : BoxLinkIdx L => SU3) eqIdx.symm
  have hmEq_cont : Continuous mEq := by
    refine continuous_pi fun idx => ?_
    have hfun : (fun a : SubIn → SU3 => mEq a idx) = fun a => a (eqIdx idx) := by
      funext a; simp [mEq, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hfun]
    exact continuous_apply (eqIdx idx)
  have hmp3 : MeasurePreserving mEq μIn (boxHaar3 L) := by
    dsimp [mEq, μIn, boxHaar3]
    convert measurePreserving_piCongrLeft (fun _ : BoxLinkIdx L => su3Haar) eqIdx.symm
  have hfactor : ∀ U : GaugeConfig3 M,
      restrictToBox M L U = mEq (eSplit U).1 := by
    intro U; funext idx
    have h1 : mEq (eSplit U).1 idx = (eSplit U).1 (eqIdx idx) := by
      simp [mEq, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [h1]; rfl
  simp_rw [hfactor]
  have step1 := hmp1.integral_comp eSplit.measurableEmbedding (g := fun q => Φ (mEq q.1))
  rw [step1]
  have hint_prod : Integrable (fun q : (SubIn → SU3) × (SubOut → SU3) => Φ (mEq q.1))
      (μIn.prod μOut) :=
    ((hΦ.comp hmEq_cont).comp continuous_fst).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint_prod]
  have hconst_out : ∀ uIn : SubIn → SU3,
      (∫ _uOut : SubOut → SU3, Φ (mEq uIn) ∂μOut) = Φ (mEq uIn) := fun uIn => by
    simp [Measure.real, measure_univ]
  simp_rw [hconst_out]
  exact hmp3.integral_comp mEq.measurableEmbedding Φ

theorem linkBall_subset_of_subset {M : ℕ} [NeZero M]
    {S₁ S₂ : Finset (Link4D M)} (h : S₁ ⊆ S₂) :
    ∀ r : ℕ, linkBall S₁ r ⊆ linkBall S₂ r
  | 0 => by simpa [linkBall] using h
  | r + 1 => by
    intro e' he'
    unfold linkBall at he'
    rw [Finset.mem_union] at he'
    rcases he' with h1 | h2
    · exact subset_linkBall_succ S₂ r (linkBall_subset_of_subset h r h1)
    · rw [Finset.mem_biUnion] at h2
      rcases h2 with ⟨e, he, hnb⟩
      exact mem_linkBall_succ_of_neighbor (linkBall_subset_of_subset h r he) hnb

theorem activePlaquettes_subset_of_subset {M : ℕ} [NeZero M]
    {S₁ S₂ : Finset (Link4D M)} (h : S₁ ⊆ S₂) (r : ℕ) :
    activePlaquettes S₁ r ⊆ activePlaquettes S₂ r := by
  intro p hp
  rw [activePlaquettes, Finset.mem_biUnion] at hp ⊢
  rcases hp with ⟨e, he, hp_inc⟩
  exact ⟨e, linkBall_subset_of_subset h r he, hp_inc⟩

theorem plaquetteLinks_subset_linkBall_succ {M : ℕ} [NeZero M]
    {S₀ : Finset (Link4D M)} {r : ℕ} {p : Plaquette4D M}
    (hp : p ∈ activePlaquettes S₀ r) :
    plaquetteLinks p ⊆ linkBall S₀ (r + 1) := by
  intro e' he'
  rw [activePlaquettes, Finset.mem_biUnion] at hp
  rcases hp with ⟨e, he_ball, hp_inc⟩
  by_cases heq : e' = e
  · subst heq; exact subset_linkBall_succ S₀ r he_ball
  · refine mem_linkBall_succ_of_neighbor he_ball ?_
    rw [neighborLinks, Finset.mem_biUnion]
    exact ⟨p, hp_inc, Finset.mem_erase.mpr ⟨heq, he'⟩⟩

theorem linkBall_add_subset {M : ℕ} [NeZero M] (S₀ : Finset (Link4D M)) (a : ℕ) :
    ∀ b : ℕ, linkBall (linkBall S₀ a) b ⊆ linkBall S₀ (a + b)
  | 0 => by simp [linkBall]
  | b + 1 => by
    intro e' he'
    unfold linkBall at he'
    rw [Finset.mem_union] at he'
    rcases he' with h1 | h2
    · exact subset_linkBall_succ S₀ (a + b) (linkBall_add_subset S₀ a b h1)
    · rw [Finset.mem_biUnion] at h2
      rcases h2 with ⟨e, he, hnb⟩
      exact mem_linkBall_succ_of_neighbor (linkBall_add_subset S₀ a b he) hnb

theorem activePlaquettes_linkBall_subset {M : ℕ} [NeZero M]
    (S₀ : Finset (Link4D M)) (a b : ℕ) :
    activePlaquettes (linkBall S₀ a) b ⊆ activePlaquettes S₀ (a + b) := by
  intro p hp
  rw [activePlaquettes, Finset.mem_biUnion] at hp ⊢
  rcases hp with ⟨e, he, hp_inc⟩
  exact ⟨e, linkBall_add_subset S₀ a b he, hp_inc⟩

theorem card_cubeLinks_le (M L : ℕ) :
    (cubeLinks M L).card ≤ 4 * (2 * L + 10) ^ 4 := by
  calc
    (cubeLinks M L).card ≤ (Finset.univ : Finset (BoxLinkIdx L)).card := Finset.card_image_le
    _ = 4 * (2 * L + 10) ^ 4 := by
      simp [BoxLinkIdx, Fintype.card_prod, Fintype.card_pi, Finset.prod_const]
      ring

theorem card_cubePlaquettes_le (M L : ℕ) :
    (cubePlaquettes M L).card ≤ 16 * (2 * L + 9) ^ 4 := by
  calc
    (cubePlaquettes M L).card ≤ Fintype.card (BoxPlaqIdx L) := Finset.card_image_le
    _ ≤ Fintype.card ((Fin 4 → Fin (2 * L + 9)) × Fin 4 × Fin 4) := Fintype.card_subtype_le _
    _ = 16 * (2 * L + 9) ^ 4 := by
      simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const]
      ring

private theorem embedCubeSite_shift (M L : ℕ) (c : Fin 4 → Fin (2 * L + 9)) (α : Fin 4) :
    (fun k : Fin 4 => boxCoordToZMod M L ((c k).val + if k = α then 1 else 0)) =
      shiftSite (fun k : Fin 4 => boxCoordToZMod M L (c k).val) α := by
  funext k
  by_cases hk : k = α
  · subst hk
    simp [shiftSite, boxCoordToZMod_succ]
  · simp [shiftSite, hk]

theorem plaquetteLinks_subset_cubeLinks {M L : ℕ} {p : Plaquette4D M}
    (hp : p ∈ cubePlaquettes M L) :
    plaquetteLinks p ⊆ cubeLinks M L := by
  rw [cubePlaquettes, Finset.mem_image] at hp
  rcases hp with ⟨q, _, rfl⟩
  let cBase : Fin 4 → Fin (2 * L + 10) :=
    fun k => ⟨(q.1.1 k).val, by have := (q.1.1 k).isLt; omega⟩
  let cShift (α : Fin 4) : Fin 4 → Fin (2 * L + 10) :=
    fun k => ⟨(q.1.1 k).val + if k = α then 1 else 0, by
      have := (q.1.1 k).isLt; split_ifs <;> omega⟩
  intro e he
  unfold plaquetteLinks at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rw [cubeLinks, Finset.mem_image]
  rcases he with h1 | h2 | h3 | h4
  · refine ⟨(cBase, q.1.2.1), Finset.mem_univ _, ?_⟩
    rw [h1]; rfl
  · refine ⟨(cShift q.1.2.1, q.1.2.2), Finset.mem_univ _, ?_⟩
    rw [h2]; unfold embedCubeLink embedCubePlaq
    exact Prod.ext (embedCubeSite_shift M L q.1.1 q.1.2.1) rfl
  · refine ⟨(cShift q.1.2.2, q.1.2.1), Finset.mem_univ _, ?_⟩
    rw [h3]; unfold embedCubeLink embedCubePlaq
    exact Prod.ext (embedCubeSite_shift M L q.1.1 q.1.2.2) rfl
  · refine ⟨(cBase, q.1.2.2), Finset.mem_univ _, ?_⟩
    rw [h4]; rfl

theorem witnessLinks_subset_cubeLinks (M L : ℕ) [NeZero M] :
    witnessLinks M ⊆ cubeLinks M L := by
  intro e he
  have hrng := inCubeRange_witnessLinks M L e he
  rw [cubeLinks, Finset.mem_image]
  let coords : Fin 4 → Fin (2 * L + 10) := fun k =>
    ⟨Classical.choose (hrng k), by
      have := (Classical.choose_spec (hrng k)).2.1; omega⟩
  refine ⟨(coords, e.2), Finset.mem_univ _, ?_⟩
  refine Prod.ext (funext fun k => ?_) rfl
  exact (Classical.choose_spec (hrng k)).2.2

theorem inCubeRange_cubeLinks_in_double (M L : ℕ) :
    ∀ e ∈ cubeLinks M L, inCubeRange M (2 * L + 5) (L + 5) (3 * L + 14) e.1 := by
  intro e he
  rw [cubeLinks, Finset.mem_image] at he
  rcases he with ⟨idx, _, rfl⟩
  intro k
  refine ⟨(idx.1 k).val + (L + 5), by omega, by have := (idx.1 k).isLt; omega, ?_⟩
  unfold embedCubeLink boxCoordToZMod
  push_cast
  ring

theorem activePlaquettes_cubeLinks_subset_double (M L : ℕ) [NeZero M] :
    activePlaquettes (cubeLinks M L) (L + 4) ⊆ cubePlaquettes M (2 * L + 5) :=
  activePlaquettes_subset_cubePlaquettes (inCubeRange_cubeLinks_in_double M L) (by omega) (by omega)

/-- Box link index corresponding to a `BoxAddr` inside `[0, 7]⁴`. -/
def boxAddrToCubeLink (L : ℕ) (ea : BoxAddr) : BoxLinkIdx L :=
  ((fun k => ⟨L + 1 + ea.coord k.val % 8, by omega⟩), ⟨ea.s % 4, Nat.mod_lt _ (by decide)⟩)

private theorem embedCubeLink_boxAddrToCubeLink (M L : ℕ) {ea : BoxAddr}
    (h0 : ea.x0 ≤ 7) (h1 : ea.x1 ≤ 7) (h2 : ea.x2 ≤ 7) (h3 : ea.x3 ≤ 7) :
    embedCubeLink M L (boxAddrToCubeLink L ea) = embedBoxLink M ea := by
  refine Prod.ext (funext fun k => ?_) rfl
  have hle : ea.coord k.val ≤ 7 := by
    fin_cases k <;> simp [BoxAddr.coord] <;> omega
  have hmod : ea.coord k.val % 8 = ea.coord k.val := Nat.mod_eq_of_lt (by omega)
  dsimp [embedCubeLink, boxAddrToCubeLink, embedBoxLink, embedBoxSite]
  rw [hmod]
  unfold boxCoordToZMod
  push_cast
  ring

def boxStepHolonomy {L : ℕ} (V : BoxConfig3 L) (st : BoxStep) : SU3 :=
  if st.2 then V (boxAddrToCubeLink L st.1) else (V (boxAddrToCubeLink L st.1))⁻¹

/-- `M`-independent Wilson-loop observable `u(U_γ)` on `BoxConfig3 L`. -/
noncomputable def boxWilsonLoop (L : ℕ) (V : BoxConfig3 L) : ℝ :=
  ((witnessLoopBoxIds.map (boxStepHolonomy V)).prod).1.trace.re / 3

theorem continuous_boxWilsonLoop (L : ℕ) : Continuous (boxWilsonLoop L) := by
  have hstep : ∀ st : BoxStep, Continuous (fun V : BoxConfig3 L => boxStepHolonomy V st) := by
    intro st; unfold boxStepHolonomy
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).inv
  have hprod : ∀ xs : List BoxStep,
      Continuous (fun V : BoxConfig3 L => (xs.map (boxStepHolonomy V)).prod) := by
    intro xs
    induction xs with
    | nil => simpa using (continuous_const : Continuous (fun _ : BoxConfig3 L => (1 : SU3)))
    | cons st rest ih =>
      have hcons : (fun V : BoxConfig3 L => ((st :: rest).map (boxStepHolonomy V)).prod) =
          fun V => boxStepHolonomy V st * (rest.map (boxStepHolonomy V)).prod := by
        funext V; simp
      rw [hcons]
      exact (hstep st).mul ih
  unfold boxWilsonLoop
  exact (Complex.continuous_re.comp
    ((hprod witnessLoopBoxIds).subtype_val.matrix_trace)).div_const 3

theorem boxWilsonLoop_restrictToBox (M L : ℕ) (U : GaugeConfig3 M) :
    boxWilsonLoop L (restrictToBox M L U) = wilsonLoopReal (witnessLoop M) U := by
  have hloop_b : ∀ st ∈ witnessLoopBoxIds,
      st.1.x0 ≤ 7 ∧ st.1.x1 ≤ 7 ∧ st.1.x2 ≤ 7 ∧ st.1.x3 ≤ 7 := by decide
  unfold boxWilsonLoop wilsonLoopReal loopHolonomy witnessLoop
  rw [List.map_map]
  have hmap : witnessLoopBoxIds.map (boxStepHolonomy (restrictToBox M L U)) =
      witnessLoopBoxIds.map (stepHolonomy U ∘ embedBoxStep M) := by
    refine List.map_congr_left fun st hst => ?_
    rcases hloop_b st hst with ⟨b0, b1, b2, b3⟩
    have hlink := embedCubeLink_boxAddrToCubeLink M L b0 b1 b2 b3
    unfold boxStepHolonomy stepHolonomy embedBoxStep restrictToBox
    dsimp only [Function.comp_apply]
    rw [hlink]
  rw [hmap]

/-- Oriented plaquette holonomy on `BoxConfig3 L`. -/
def boxPlaqHolonomy {L : ℕ} (V : BoxConfig3 L) (q : BoxPlaqIdx L) : SU3 :=
  let cBase : Fin 4 → Fin (2 * L + 10) :=
    fun k => ⟨(q.1.1 k).val, by have := (q.1.1 k).isLt; omega⟩
  let cShift (α : Fin 4) : Fin 4 → Fin (2 * L + 10) :=
    fun k => ⟨(q.1.1 k).val + if k = α then 1 else 0, by
      have := (q.1.1 k).isLt; split_ifs <;> omega⟩
  let μ := q.1.2.1
  let ν := q.1.2.2
  V (cBase, μ) * V (cShift μ, ν) * (V (cShift ν, μ))⁻¹ * (V (cBase, ν))⁻¹

/-- Normalized real plaquette trace `(1 / 3) Re Tr(V_q)` on `BoxConfig3 L`. -/
noncomputable def boxPlaqRealTrace {L : ℕ} (V : BoxConfig3 L) (q : BoxPlaqIdx L) : ℝ :=
  (boxPlaqHolonomy V q).1.trace.re / 3

theorem continuous_boxPlaqHolonomy {L : ℕ} (q : BoxPlaqIdx L) :
    Continuous (fun V : BoxConfig3 L => boxPlaqHolonomy V q) := by
  let i1 : BoxLinkIdx L :=
    ((fun k => ⟨(q.1.1 k).val, by have := (q.1.1 k).isLt; omega⟩), q.1.2.1)
  let i2 : BoxLinkIdx L :=
    ((fun k => ⟨(q.1.1 k).val + if k = q.1.2.1 then 1 else 0, by
      have := (q.1.1 k).isLt; split_ifs <;> omega⟩), q.1.2.2)
  let i3 : BoxLinkIdx L :=
    ((fun k => ⟨(q.1.1 k).val + if k = q.1.2.2 then 1 else 0, by
      have := (q.1.1 k).isLt; split_ifs <;> omega⟩), q.1.2.1)
  let i4 : BoxLinkIdx L :=
    ((fun k => ⟨(q.1.1 k).val, by have := (q.1.1 k).isLt; omega⟩), q.1.2.2)
  change Continuous (fun V : BoxConfig3 L => V i1 * V i2 * (V i3)⁻¹ * (V i4)⁻¹)
  exact (((continuous_apply i1).mul (continuous_apply i2)).mul
    (continuous_apply i3).inv).mul (continuous_apply i4).inv

theorem continuous_boxPlaqRealTrace {L : ℕ} (q : BoxPlaqIdx L) :
    Continuous (fun V : BoxConfig3 L => boxPlaqRealTrace V q) := by
  unfold boxPlaqRealTrace
  exact (Complex.continuous_re.comp
    ((continuous_boxPlaqHolonomy q).subtype_val.matrix_trace)).div_const 3

theorem boxPlaqRealTrace_restrictToBox (M L : ℕ) (U : GaugeConfig3 M) (q : BoxPlaqIdx L) :
    boxPlaqRealTrace (restrictToBox M L U) q =
      plaquetteRealTrace U (embedCubePlaq M L q) := by
  unfold boxPlaqRealTrace plaquetteRealTrace boxPlaqHolonomy plaquetteHolonomy
    restrictToBox
  have hbase : (fun k : Fin 4 => boxCoordToZMod M L (q.1.1 k).val) =
      (embedCubePlaq M L q).1.1 := rfl
  have hsh1 : embedCubeLink M L
      ((fun k => ⟨(q.1.1 k).val + if k = q.1.2.1 then 1 else 0, by
        have := (q.1.1 k).isLt; split_ifs <;> omega⟩), q.1.2.2) =
      (shiftSite (embedCubePlaq M L q).1.1 q.1.2.1, q.1.2.2) :=
    Prod.ext (embedCubeSite_shift M L q.1.1 q.1.2.1) rfl
  have hsh2 : embedCubeLink M L
      ((fun k => ⟨(q.1.1 k).val + if k = q.1.2.2 then 1 else 0, by
        have := (q.1.1 k).isLt; split_ifs <;> omega⟩), q.1.2.1) =
      (shiftSite (embedCubePlaq M L q).1.1 q.1.2.2, q.1.2.1) :=
    Prod.ext (embedCubeSite_shift M L q.1.1 q.1.2.2) rfl
  have hb1 : embedCubeLink M L
      ((fun k => ⟨(q.1.1 k).val, by have := (q.1.1 k).isLt; omega⟩), q.1.2.1) =
      ((embedCubePlaq M L q).1.1, q.1.2.1) := rfl
  have hb2 : embedCubeLink M L
      ((fun k => ⟨(q.1.1 k).val, by have := (q.1.1 k).isLt; omega⟩), q.1.2.2) =
      ((embedCubePlaq M L q).1.1, q.1.2.2) := rfl
  dsimp only
  rw [hb1, hsh1, hsh2, hb2]
  rfl

/-- `BoxPlaqIdx L` address of `witnessPlaquette M = (sigmaTuple56 M 0).1`. -/
def witnessBoxPlaqIdx (L : ℕ) : BoxPlaqIdx L :=
  let pa := (sigmaEntryFin 0).1
  ⟨((fun k => ⟨L + 1 + pa.coord k.val % 8, by omega⟩),
    ⟨(planeDirs pa.s).1, lt_trans (planeDirs_lt pa.s).1 (planeDirs_lt pa.s).2⟩,
    ⟨(planeDirs pa.s).2, (planeDirs_lt pa.s).2⟩),
   (planeDirs_lt pa.s).1⟩

/-- `M`-independent witness-plaquette observable `u(U_{witnessPlaquette})` on `BoxConfig3 L`. -/
noncomputable def boxWitnessPlaq (L : ℕ) (V : BoxConfig3 L) : ℝ :=
  boxPlaqRealTrace V (witnessBoxPlaqIdx L)

theorem continuous_boxWitnessPlaq (L : ℕ) : Continuous (boxWitnessPlaq L) :=
  continuous_boxPlaqRealTrace (witnessBoxPlaqIdx L)

theorem boxWitnessPlaq_restrictToBox (M L : ℕ) (U : GaugeConfig3 M) :
    boxWitnessPlaq L (restrictToBox M L U) = plaquetteRealTrace U (witnessPlaquette M) := by
  unfold boxWitnessPlaq
  rw [boxPlaqRealTrace_restrictToBox]
  congr 1
  rcases isValidPlaqAddr_bounds (sigmaEntryFin_valid 0).1 with ⟨b0, b1, b2, b3, _, _, _⟩
  apply Subtype.ext
  refine Prod.ext (funext fun k => ?_) rfl
  have hle : (sigmaEntryFin 0).1.coord k.val ≤ 7 := by
    fin_cases k <;> simp [BoxAddr.coord] <;> omega
  have hmod : (sigmaEntryFin 0).1.coord k.val % 8 = (sigmaEntryFin 0).1.coord k.val :=
    Nat.mod_eq_of_lt (by omega)
  dsimp [embedCubePlaq, witnessBoxPlaqIdx, witnessPlaquette, sigmaTuple56, embedBoxPlaq,
    embedBoxSite]
  rw [hmod]
  unfold boxCoordToZMod
  push_cast
  ring

/-- `M`-independent total plaquette trace sum on `BoxConfig3 L`. -/
noncomputable def boxPlaqSum (L : ℕ) (V : BoxConfig3 L) : ℝ :=
  ∑ q : BoxPlaqIdx L, boxPlaqRealTrace V q

theorem continuous_boxPlaqSum (L : ℕ) : Continuous (boxPlaqSum L) := by
  unfold boxPlaqSum
  exact continuous_finsetSum _ fun q _ => continuous_boxPlaqRealTrace q

theorem boxPlaqSum_restrictToBox {M L : ℕ} (hM : 2 * L + 10 ≤ M) (U : GaugeConfig3 M) :
    boxPlaqSum L (restrictToBox M L U) =
      subsetPlaquetteRealTrace (cubePlaquettes M L) U := by
  unfold subsetPlaquetteRealTrace cubePlaquettes boxPlaqSum
  rw [Finset.sum_image (fun a _ b _ hab => embedCubePlaq_inj hM hab)]
  exact Finset.sum_congr rfl fun q _ => boxPlaqRealTrace_restrictToBox M L U q

/-- Sub-box restriction `BoxConfig3 (2 * L + 5) → BoxConfig3 L`. -/
def subBoxRestrict (L : ℕ) (V : BoxConfig3 (2 * L + 5)) : BoxConfig3 L :=
  fun idx => V ((fun k => ⟨(idx.1 k).val + (L + 5), by have := (idx.1 k).isLt; omega⟩), idx.2)

theorem continuous_subBoxRestrict (L : ℕ) : Continuous (subBoxRestrict L) :=
  continuous_pi fun _ => continuous_apply _

theorem subBoxRestrict_restrictToBox (M L : ℕ) (U : GaugeConfig3 M) :
    subBoxRestrict L (restrictToBox M (2 * L + 5) U) = restrictToBox M L U := by
  funext idx
  unfold subBoxRestrict restrictToBox embedCubeLink boxCoordToZMod
  congr 1
  refine Prod.ext (funext fun k => ?_) rfl
  dsimp only
  push_cast
  ring

/-- `M`-independent finite-box shifted Gibbs expectation on `BoxConfig3 L`. -/
noncomputable def boxExpectation3 (L : ℕ) (β : ℝ) (Φ : BoxConfig3 L → ℝ) : ℝ :=
  (∫ V : BoxConfig3 L, Φ V * Real.exp (β * boxPlaqSum L V) ∂(boxHaar3 L)) /
    (∫ V : BoxConfig3 L, Real.exp (β * boxPlaqSum L V) ∂(boxHaar3 L))

/-- For `2 * L + 10 ≤ M`, the torus expectation truncated to `cubePlaquettes M L` equals the
`M`-independent finite-box expectation `boxExpectation3 L β Φ`. -/
theorem inhomExpectation3_subsetCoupling_cubePlaquettes_eq_boxExpectation3
    {M L : ℕ} [NeZero M] (hM : 2 * L + 10 ≤ M) (β : ℝ)
    {F : GaugeConfig3 M → ℝ} {Φ : BoxConfig3 L → ℝ} (hΦ : Continuous Φ)
    (hpull : ∀ U : GaugeConfig3 M, F U = Φ (restrictToBox M L U)) :
    inhomExpectation3 M (subsetCoupling (cubePlaquettes M L) β) F =
      boxExpectation3 L β Φ := by
  unfold inhomExpectation3 inhomPartition3 boxExpectation3
  have hw : ∀ U : GaugeConfig3 M,
      inhomShiftedWeight (subsetCoupling (cubePlaquettes M L) β) U =
        Real.exp (β * boxPlaqSum L (restrictToBox M L U)) := by
    intro U
    rw [inhomShiftedWeight_subsetCoupling, boxPlaqSum_restrictToBox hM U]
  simp_rw [hpull, hw]
  have hcont_exp : Continuous (fun V : BoxConfig3 L => Real.exp (β * boxPlaqSum L V)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_boxPlaqSum L))
  have hnum := integral_comp_restrictToBox hM
    (Φ := fun V : BoxConfig3 L => Φ V * Real.exp (β * boxPlaqSum L V)) (hΦ.mul hcont_exp)
  have hden := integral_comp_restrictToBox hM hcont_exp
  rw [hnum, hden]

end TruthMines.YangMills4DSU3Griffiths
