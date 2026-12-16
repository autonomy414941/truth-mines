module

public import Mathlib.Topology.MetricSpace.Cauchy
public import TruthMines.YangMills4DMassGap.VolumeUniformClusterGap

/-!
# Uniqueness and Universal Aspect-Ratio-Independent Convergence of the Infinite-Volume 4D `SU(N)` `ℤ⁴` Connected Spatial-Plaquette Correlator (`0 < β < 1 / 72`)

Eliminates Tychonoff subsequential compactness from the 4D `SU(N)` thermodynamic limit in the
strong-coupling Dobrushin regime `0 < β < 1 / 72` by coupling finite boxes `Lbox M` directly into
arbitrary 4D periodic tori `L` (`∀ μ, M ≤ L μ`), proving:

1. **Box-to-Torus Interior Heat-Bath Intertwining**
   (`Lbox`, `embedBoxSite`, `embedBoxLink`, `restrictToBox`, `IsInteriorBoxLink`,
   `linkGibbsUpdate_restrictToBox`):
   For every interior box link `e₀ : Link4D (Lbox M)` (`1 ≤ (e₀.1 μ).val` and `(e₀.1 μ).val + 1 < M`
   in all four directions) and every 4D periodic torus `L` with `∀ μ, M ≤ L μ`, all six incident 4D
   plaquettes of `embedBoxLink L x₀ e₀` lie strictly inside the embedded box without periodic
   wrap-around, so the torus single-link heat-bath operator intertwines identically with the box
   operator:
   `linkGibbsUpdate (embedBoxLink L x₀ e₀) β (F ∘ restrictToBox x₀) U =
     linkGibbsUpdate e₀ β F (restrictToBox x₀ U)`.
2. **4D Dobrushin Finite-Volume Comparison for Arbitrary Continuous Local Box Observables**
   (`boxBoundaryDist`, `abs_wilsonExpectation_restrictToBox_sub_le`):
   Weighting box links by `exp(-γ * boxBoundaryDist e.1)` and sweeping `linkGibbsUpdate` across
   all interior box links proves that for **every** continuous (`C⁰`) box observable `F` and
   **every** pair of 4D periodic tori `L₁, L₂` (`∀ μ, M ≤ L₁ μ, L₂ μ`) and anchors `x₁, x₂`
   (`72 β e^γ < 1`), `|⟨F ∘ restrict_{x₁}⟩_{N, L₁, β} - ⟨F ∘ restrict_{x₂}⟩_{N, L₂, β}|` is bounded
   exponentially in the distance from the support of `F` to the box boundary, completely independent
   of the sizes or aspect ratios of `L₁` and `L₂`.
3. **Exponential Finite-Volume Cauchy Bound and Unique Canonical Infinite-Volume `ℤ⁴` Spatial-Plaquette Correlator**
   (`abs_sliceConnectedCorrelator_zeroSliceSpatialPlaquette_sub_le`,
   `infiniteVolumePlaquetteCorrelator`,
   `abs_sliceConnectedCorrelator_sub_infiniteVolume_le`,
   `tendsto_infiniteVolumePlaquetteCorrelator_of_exhausting`,
   `unique_infiniteVolume_zeroSlicePlaquette_massGap`):
   Proves `|C_{P_{12}}^{(L₁, x₁)}(τ) - C_{P_{12}}^{(L₂, x₂)}(τ)| ≤ (64 √(72β) / (1 - √(72β))) e^{-m_Dob(β) R}`
   whenever `∀ μ, 2 R + τ + 3 ≤ L₁ μ, L₂ μ`, constructs the **unique canonical** infinite-volume
   4D `SU(N)` (`N ≥ 2`) connected spatial-plaquette two-point correlator
   `infiniteVolumePlaquetteCorrelator N β : ℕ → ℝ` without passing to any subsequence, proves
   convergence along **every** exhausting 4D torus sequence `Lseq` (`∀ μ, Lseq k μ → ∞`, arbitrary
   anisotropic aspect ratios, even or odd extents!), and establishes
   `0 < e^{-12β} v_Haar(N) ≤ G_∞(0) ≤ 1`, **full all-order Osterwalder–Schrader Hankel reflection
   positivity** `IsHankelPositiveCorrelator G_∞` and `IsHankelPositiveCorrelator (fun t => G_∞ (2 * t))`,
   monotone even-time descent, three-point log-convexity, and exponential clustering at explicit
   `N`-independent rate `dobrushinMassGap β = -(1/2) ln(72β) > 0` (self-improved to the sharp
   unit-prefactor `L²(ℋ_OS)` rate `-ln(72β) > 0`, strict all-time positive-time non-vanishing
   `0 < G_∞(τ)` for all `τ : ℕ`, explicit two-sided exponential bounds, and finite positive `ℤ⁴`
   effective-mass convergence in
   `unique_infiniteVolume_zeroSlicePlaquette_twoSided_and_effectiveMass` and
   `unique_infiniteVolume_zeroSliceCubicPlaquette_twoSided_and_effectiveMass`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Finite 4D Box `Lbox M` and Interior Single-Link Heat-Bath Intertwining -/

/-- Canonical 4D cubic index carrier of side length `M` for local box observables. -/
abbrev Lbox (M : ℕ) : Fin 4 → ℕ := fun _ => M

instance instNeZeroLbox (M : ℕ) [NeZero M] (μ : Fin 4) : NeZero (Lbox M μ) :=
  ‹NeZero M›

/-- Anchor-shifted embedding of a box site `y : Site4D (Lbox M)` into an ambient 4D torus `Site4D L`. -/
def embedBoxSite {M : ℕ} (L : Fin 4 → ℕ) (x₀ : Site4D L) (y : Site4D (Lbox M)) : Site4D L :=
  fun μ => x₀ μ + ((y μ).val : ZMod (L μ))

/-- Anchor-shifted embedding of a directed box link `e : Link4D (Lbox M)` into `Link4D L`. -/
def embedBoxLink {M : ℕ} (L : Fin 4 → ℕ) (x₀ : Site4D L) (e : Link4D (Lbox M)) : Link4D L :=
  (embedBoxSite L x₀ e.1, e.2)

/-- Restriction of an ambient 4D torus gauge configuration `U : GaugeConfig N L` to a box of side
length `M` anchored at `x₀ : Site4D L`. -/
def restrictToBox {N M : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (U : GaugeConfig N L) : GaugeConfig N (Lbox M) :=
  fun e => U (embedBoxLink L x₀ e)

theorem continuous_restrictToBox {N M : ℕ} {L : Fin 4 → ℕ} (x₀ : Site4D L) :
    Continuous (restrictToBox (N := N) (M := M) x₀) :=
  continuous_pi fun e => continuous_apply (embedBoxLink L x₀ e)

private theorem embedBoxSite_injective {M : ℕ} [NeZero M]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x₀ : Site4D L) (hML : ∀ μ, M ≤ L μ) :
    Function.Injective (embedBoxSite (M := M) L x₀) := by
  intro y₁ y₂ heq
  ext μ
  have hcoord : x₀ μ + ((y₁ μ).val : ZMod (L μ)) = x₀ μ + ((y₂ μ).val : ZMod (L μ)) :=
    congrFun heq μ
  have hcast : ((y₁ μ).val : ZMod (L μ)) = ((y₂ μ).val : ZMod (L μ)) :=
    add_left_cancel hcoord
  have hlt1 : (y₁ μ).val < L μ := lt_of_lt_of_le (ZMod.val_lt (y₁ μ)) (hML μ)
  have hlt2 : (y₂ μ).val < L μ := lt_of_lt_of_le (ZMod.val_lt (y₂ μ)) (hML μ)
  have hval : (y₁ μ).val = (y₂ μ).val := by
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  exact ZMod.val_injective M hval

private theorem embedBoxLink_injective {M : ℕ} [NeZero M]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x₀ : Site4D L) (hML : ∀ μ, M ≤ L μ) :
    Function.Injective (embedBoxLink (M := M) L x₀) := by
  intro ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ heq
  rcases Prod.mk.inj heq with ⟨hy, hμ⟩
  exact Prod.ext (embedBoxSite_injective x₀ hML hy) hμ

private theorem restrictToBox_update {N M : ℕ} [NeZero M]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x₀ : Site4D L) (hML : ∀ μ, M ≤ L μ)
    (U : GaugeConfig N L) (e₀ : Link4D (Lbox M)) (V : SUN N) :
    restrictToBox x₀ (Function.update U (embedBoxLink L x₀ e₀) V) =
      Function.update (restrictToBox x₀ U) e₀ V := by
  funext e
  by_cases h : e = e₀
  · rw [h]
    simp [restrictToBox]
  · have hne : embedBoxLink L x₀ e ≠ embedBoxLink L x₀ e₀ :=
      (embedBoxLink_injective x₀ hML).ne h
    simp [restrictToBox, h, hne]

/-- An interior link of `Lbox M` has site coordinates strictly away from `{0, M - 1}` along every
Euclidean axis (`1 ≤ (e.1 μ).val` and `(e.1 μ).val + 1 < M`). -/
def IsInteriorBoxLink {M : ℕ} (e : Link4D (Lbox M)) : Prop :=
  ∀ μ : Fin 4, 1 ≤ (e.1 μ).val ∧ (e.1 μ).val + 1 < M

instance instDecidablePredIsInteriorBoxLink {M : ℕ} :
    DecidablePred (IsInteriorBoxLink (M := M)) := by
  intro e
  unfold IsInteriorBoxLink
  infer_instance

private theorem embedBoxSite_shiftSite {M : ℕ} [NeZero M]
    {L : Fin 4 → ℕ} (x₀ : Site4D L) {y : Site4D (Lbox M)}
    (hy : ∀ ρ : Fin 4, (y ρ).val + 1 < M) (μ : Fin 4) :
    embedBoxSite L x₀ (shiftSite y μ) = shiftSite (embedBoxSite L x₀ y) μ := by
  ext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [embedBoxSite, shiftSite, Function.update_self]
    have hval : (y ρ + 1).val = (y ρ).val + 1 := by
      have hcast : y ρ + 1 = (((y ρ).val + 1 : ℕ) : ZMod M) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (hy ρ)]
    rw [hval, Nat.cast_add, Nat.cast_one, add_assoc]
  · simp [embedBoxSite, shiftSite, Function.update_of_ne h]

private theorem shiftSite_injective {L : Fin 4 → ℕ} (μ : Fin 4) :
    Function.Injective (fun z : Site4D L => shiftSite z μ) := by
  intro z₁ z₂ heq
  ext ρ
  have hρ := congrFun heq ρ
  by_cases h : ρ = μ
  · subst h
    simp only [shiftSite, Function.update_self] at hρ
    exact add_right_cancel hρ
  · simpa only [shiftSite, Function.update_of_ne h] using hρ

private theorem incidentPlaquette_base_lt_of_isInteriorBoxLink {M : ℕ} [NeZero M]
    {e₀ : Link4D (Lbox M)} (he₀ : IsInteriorBoxLink e₀)
    {p : Plaquette4D (Lbox M)} (hp : p ∈ incidentPlaquettes e₀) :
    ∀ ρ : Fin 4,
      (p.1.1 ρ).val + 1 < M ∧
        ((e₀.1 ρ).val = (p.1.1 ρ).val ∨ (e₀.1 ρ).val = (p.1.1 ρ).val + 1) := by
  have hbd : e₀ ∈ boundaryFinset p := (Finset.mem_filter.mp hp).2
  rcases Finset.mem_image.mp hbd with ⟨i, _, hi⟩
  rcases p with ⟨⟨y, α, ν⟩, hlt⟩
  dsimp only at hi ⊢
  have hshift_case : ∀ (κ : Fin 4), shiftSite y κ = e₀.1 →
      ∀ ρ : Fin 4, (y ρ).val + 1 < M ∧ ((e₀.1 ρ).val = (y ρ).val ∨ (e₀.1 ρ).val = (y ρ).val + 1) := by
    intro κ hsh ρ
    have hcoord := congrFun hsh ρ
    by_cases hρκ : ρ = κ
    · subst hρκ
      simp only [shiftSite, Function.update_self] at hcoord
      set k : ℕ := (e₀.1 ρ).val - 1
      have hk1 : k + 1 = (e₀.1 ρ).val := Nat.sub_add_cancel (he₀ ρ).1
      have hk_lt : k < M := lt_of_lt_of_le (by omega : k < k + 1) (le_of_lt (lt_trans (by omega) (he₀ ρ).2))
      have hy_eq : y ρ = (k : ZMod M) := by
        apply add_right_cancel (b := (1 : ZMod M))
        rw [hcoord, ← Nat.cast_one, ← Nat.cast_add, hk1, ZMod.natCast_zmod_val]
      rw [hy_eq, ZMod.val_natCast_of_lt hk_lt]
      exact ⟨by have := (he₀ ρ).2; omega, Or.inr hk1.symm⟩
    · simp only [shiftSite, Function.update_of_ne hρκ] at hcoord
      rw [hcoord]
      exact ⟨(he₀ ρ).2, Or.inl rfl⟩
  fin_cases i
  · have hy : y = e₀.1 := (Prod.mk.inj hi).1
    subst hy
    exact fun ρ => ⟨(he₀ ρ).2, Or.inl rfl⟩
  · exact hshift_case α (Prod.mk.inj hi).1
  · exact hshift_case ν (Prod.mk.inj hi).1
  · have hy : y = e₀.1 := (Prod.mk.inj hi).1
    subst hy
    exact fun ρ => ⟨(he₀ ρ).2, Or.inl rfl⟩

/-- **Box-to-Torus Interior Single-Link Heat-Bath Intertwining**:
Whenever `∀ μ, M ≤ L μ` and `e₀ : Link4D (Lbox M)` is an interior box link (`IsInteriorBoxLink e₀`),
applying the ambient torus heat-bath update `linkGibbsUpdate (embedBoxLink L x₀ e₀) β` to
`F ∘ restrictToBox x₀` coincides identically with `linkGibbsUpdate e₀ β F ∘ restrictToBox x₀`. -/
theorem linkGibbsUpdate_restrictToBox {N M : ℕ} [NeZero M]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x₀ : Site4D L) (hML : ∀ μ, M ≤ L μ)
    {e₀ : Link4D (Lbox M)} (he₀ : IsInteriorBoxLink e₀)
    (β : ℝ) (F : GaugeConfig N (Lbox M) → ℝ) (U : GaugeConfig N L) :
    linkGibbsUpdate (embedBoxLink L x₀ e₀) β (fun W => F (restrictToBox x₀ W)) U =
      linkGibbsUpdate e₀ β F (restrictToBox x₀ U) := by
  let embP : Plaquette4D (Lbox M) → Plaquette4D L :=
    fun p => ⟨(embedBoxSite L x₀ p.1.1, p.1.2.1, p.1.2.2), p.2⟩
  have hbd_comm : ∀ {p : Plaquette4D (Lbox M)},
      (∀ ρ : Fin 4, (p.1.1 ρ).val + 1 < M) →
      ∀ i : Fin 4, plaquetteBoundaryLinks (embP p) i = embedBoxLink L x₀ (plaquetteBoundaryLinks p i) := by
    intro p hp_lt i
    rcases p with ⟨⟨y, α, ν⟩, hlt⟩
    fin_cases i <;>
      simp [plaquetteBoundaryLinks, embP, embedBoxLink, embedBoxSite_shiftSite x₀ hp_lt]
  have hact_eq : ∀ V : SUN N,
      linkLocalAction (embedBoxLink L x₀ e₀) β U V =
        linkLocalAction e₀ β (restrictToBox x₀ U) V := by
    intro V
    unfold linkLocalAction
    apply congrArg (β * ·)
    symm
    refine Finset.sum_nbij embP ?_ ?_ ?_ ?_
    · intro p hp
      have hp_lt : ∀ ρ : Fin 4, (p.1.1 ρ).val + 1 < M :=
        fun ρ => (incidentPlaquette_base_lt_of_isInteriorBoxLink he₀ hp ρ).1
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hp).2 with ⟨i, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩⟩
      exact hbd_comm hp_lt i
    · intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨⟨y₁, α₁, ν₁⟩, h₁⟩
      rcases p₂ with ⟨⟨y₂, α₂, ν₂⟩, h₂⟩
      dsimp only [embP] at heq
      have hval := Subtype.mk.inj heq
      rcases Prod.mk.inj hval with ⟨hy, hdirs⟩
      have hy_eq := embedBoxSite_injective x₀ hML hy
      subst hy_eq
      rcases Prod.mk.inj hdirs with ⟨rfl, rfl⟩
      rfl
    · intro q hq
      rcases q with ⟨⟨z, α, ν⟩, hlt⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hq).2 with ⟨i, _, hi⟩
      have hmk_back : ∀ (κ : Fin 4), shiftSite z κ = embedBoxSite L x₀ e₀.1 →
          ∃ y : Site4D (Lbox M), (∀ ρ : Fin 4, (y ρ).val + 1 < M) ∧
            shiftSite y κ = e₀.1 ∧ embedBoxSite L x₀ y = z := by
        intro κ hsh
        let y : Site4D (Lbox M) := Function.update e₀.1 κ ((((e₀.1 κ).val - 1 : ℕ)) : ZMod M)
        have hy_lt : ∀ ρ : Fin 4, (y ρ).val + 1 < M := by
          intro ρ
          by_cases hρκ : ρ = κ
          · subst hρκ
            simp only [y, Function.update_self]
            have hk_lt : (e₀.1 ρ).val - 1 < M := by have := (he₀ ρ).2; omega
            rw [ZMod.val_natCast_of_lt hk_lt]
            have := (he₀ ρ).1; have := (he₀ ρ).2; omega
          · simp only [y, Function.update_of_ne hρκ]
            exact (he₀ ρ).2
        have hsh_y : shiftSite y κ = e₀.1 := by
          ext ρ
          by_cases hρκ : ρ = κ
          · subst hρκ
            dsimp only [shiftSite, y]
            rw [Function.update_self, Function.update_self]
            have h1 : (((e₀.1 ρ).val - 1 : ℕ) : ZMod M) + 1 =
                ((((e₀.1 ρ).val - 1 + 1 : ℕ)) : ZMod M) := by
              push_cast; ring
            rw [h1, Nat.sub_add_cancel (he₀ ρ).1, ZMod.natCast_zmod_val]
          · simp [shiftSite, y, Function.update_of_ne hρκ]
        have hemb_y : embedBoxSite L x₀ y = z := by
          apply shiftSite_injective κ
          dsimp only
          rw [← embedBoxSite_shiftSite x₀ hy_lt κ, hsh_y, hsh]
        exact ⟨y, hy_lt, hsh_y, hemb_y⟩
      have hex_y : ∃ y : Site4D (Lbox M), (∀ ρ : Fin 4, (y ρ).val + 1 < M) ∧
          embedBoxSite L x₀ y = z := by
        fin_cases i
        · exact ⟨e₀.1, fun ρ => (he₀ ρ).2, (Prod.mk.inj hi).1.symm⟩
        · rcases hmk_back α (Prod.mk.inj hi).1 with ⟨y, hy_lt, _, hemb⟩
          exact ⟨y, hy_lt, hemb⟩
        · rcases hmk_back ν (Prod.mk.inj hi).1 with ⟨y, hy_lt, _, hemb⟩
          exact ⟨y, hy_lt, hemb⟩
        · exact ⟨e₀.1, fun ρ => (he₀ ρ).2, (Prod.mk.inj hi).1.symm⟩
      rcases hex_y with ⟨y, hy_lt, hemb_y⟩
      let p : Plaquette4D (Lbox M) := ⟨(y, α, ν), hlt⟩
      have hemb_p : embP p = ⟨(z, α, ν), hlt⟩ := by
        dsimp only [embP, p]
        congr 2
      have hp_inc : p ∈ incidentPlaquettes e₀ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩⟩
        apply embedBoxLink_injective x₀ hML
        rw [← hbd_comm hy_lt i, hemb_p, hi]
      exact ⟨p, hp_inc, hemb_p⟩
    · intro p hp
      have hp_lt : ∀ ρ : Fin 4, (p.1.1 ρ).val + 1 < M :=
        fun ρ => (incidentPlaquette_base_lt_of_isInteriorBoxLink he₀ hp ρ).1
      have hhol :
          plaquetteHolonomy (Function.update (restrictToBox x₀ U) e₀ V) p =
            plaquetteHolonomy (Function.update U (embedBoxLink L x₀ e₀) V) (embP p) := by
        rw [← restrictToBox_update x₀ hML U e₀ V]
        let W := Function.update U (embedBoxLink L x₀ e₀) V
        change W (embedBoxLink L x₀ (plaquetteBoundaryLinks p 0)) *
            W (embedBoxLink L x₀ (plaquetteBoundaryLinks p 1)) *
            (W (embedBoxLink L x₀ (plaquetteBoundaryLinks p 2)))⁻¹ *
            (W (embedBoxLink L x₀ (plaquetteBoundaryLinks p 3)))⁻¹ =
          W (plaquetteBoundaryLinks (embP p) 0) *
            W (plaquetteBoundaryLinks (embP p) 1) *
            (W (plaquetteBoundaryLinks (embP p) 2))⁻¹ *
            (W (plaquetteBoundaryLinks (embP p) 3))⁻¹
        rw [hbd_comm hp_lt 0, hbd_comm hp_lt 1, hbd_comm hp_lt 2, hbd_comm hp_lt 3]
      rw [hhol]
  have hker_eq : ∀ V : SUN N,
      linkLocalKernel (embedBoxLink L x₀ e₀) β U V =
        linkLocalKernel e₀ β (restrictToBox x₀ U) V := fun V => by
    unfold linkLocalKernel
    rw [hact_eq V]
  have hden_eq :
      linkLocalDenom (embedBoxLink L x₀ e₀) β U =
        linkLocalDenom e₀ β (restrictToBox x₀ U) := by
    unfold linkLocalDenom
    simp_rw [hker_eq]
  unfold linkGibbsUpdate
  rw [hden_eq]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  rw [restrictToBox_update x₀ hML U e₀ V, hker_eq V]

/-! ## Section 2: 4D Box Boundary Distance and Dobrushin Finite-Volume Comparison for Local Observables -/

/-- Minimum coordinate distance from `y : Site4D (Lbox M)` to the box boundary `{0, M - 1}` across
all four Euclidean axes. -/
def boxBoundaryDist {M : ℕ} (y : Site4D (Lbox M)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun ρ : Fin 4 =>
    min (y ρ).val ((M - 1) - (y ρ).val)

theorem isInteriorBoxLink_iff_pos_boxBoundaryDist {M : ℕ} [NeZero M]
    (e : Link4D (Lbox M)) :
    IsInteriorBoxLink e ↔ 1 ≤ boxBoundaryDist e.1 := by
  unfold IsInteriorBoxLink boxBoundaryDist
  rw [Finset.le_inf'_iff]
  constructor
  · intro h ρ _
    have hlt : (e.1 ρ).val < M := ZMod.val_lt (e.1 ρ)
    have h1 := (h ρ).1
    have h2 := (h ρ).2
    omega
  · intro h ρ
    have hρ := h ρ (Finset.mem_univ ρ)
    have hlt : (e.1 ρ).val < M := ZMod.val_lt (e.1 ρ)
    omega

private theorem boxBoundaryDist_eq_zero_of_not_isInteriorBoxLink {M : ℕ} [NeZero M]
    {e : Link4D (Lbox M)} (hnot : ¬IsInteriorBoxLink e) :
    boxBoundaryDist e.1 = 0 := by
  have h := mt (isInteriorBoxLink_iff_pos_boxBoundaryDist e).mpr hnot
  omega

private theorem boxBoundaryDist_le_add_one_of_incident {M : ℕ} [NeZero M]
    {e₀ e' : Link4D (Lbox M)} (he₀ : IsInteriorBoxLink e₀)
    {p : Plaquette4D (Lbox M)} (hp : p ∈ incidentPlaquettes e₀)
    (he' : e' ∈ boundaryFinset p) :
    boxBoundaryDist e₀.1 ≤ boxBoundaryDist e'.1 + 1 := by
  have hbase := incidentPlaquette_base_lt_of_isInteriorBoxLink he₀ hp
  have he'_coord : ∀ ρ : Fin 4,
      (e'.1 ρ).val = (p.1.1 ρ).val ∨ (e'.1 ρ).val = (p.1.1 ρ).val + 1 := by
    rcases Finset.mem_image.mp he' with ⟨j, _, rfl⟩
    rcases p with ⟨⟨y, α, ν⟩, hlt⟩
    intro ρ
    have hy_lt : ∀ κ : Fin 4, (y κ).val + 1 < M := fun κ => (hbase κ).1
    have hsh_val : ∀ κ : Fin 4,
        ((shiftSite y κ) ρ).val = (y ρ).val ∨ ((shiftSite y κ) ρ).val = (y ρ).val + 1 := by
      intro κ
      by_cases hρκ : ρ = κ
      · subst hρκ
        simp only [shiftSite, Function.update_self]
        have hcast : y ρ + 1 = (((y ρ).val + 1 : ℕ) : ZMod M) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast_of_lt (hy_lt ρ)]
        exact Or.inr rfl
      · simp [shiftSite, Function.update_of_ne hρκ]
    fin_cases j
    · exact Or.inl rfl
    · exact hsh_val α
    · exact hsh_val ν
    · exact Or.inl rfl
  have hsub_le : boxBoundaryDist e₀.1 - 1 ≤ boxBoundaryDist e'.1 := by
    unfold boxBoundaryDist
    rw [Finset.le_inf'_iff]
    intro ρ _
    have hinf_le :
        (Finset.univ.inf' Finset.univ_nonempty fun κ : Fin 4 =>
          min (e₀.1 κ).val ((M - 1) - (e₀.1 κ).val)) ≤
        min (e₀.1 ρ).val ((M - 1) - (e₀.1 ρ).val) :=
      Finset.inf'_le _ (Finset.mem_univ ρ)
    rcases (hbase ρ).2 with h1 | h1 <;> rcases he'_coord ρ with h2 | h2 <;> omega
  omega

private noncomputable def boxLinkWeight {M : ℕ} (γ : ℝ) (e : Link4D (Lbox M)) : ℝ :=
  Real.exp (-γ * (boxBoundaryDist e.1 : ℝ))

private noncomputable def boxWeightedOscSum {N M : ℕ}
    (γ : ℝ) (S : Finset (Link4D (Lbox M))) (F : GaugeConfig N (Lbox M) → ℝ) : ℝ :=
  ∑ e ∈ S, boxLinkWeight γ e * linkOsc e F

private noncomputable def boxListStepSum {N M : ℕ} [NeZero M]
    (l : List (Link4D (Lbox M))) (β γ : ℝ) (F : GaugeConfig N (Lbox M) → ℝ) : ℝ :=
  match l with
  | [] => 0
  | e :: es =>
      boxLinkWeight γ e * linkOsc e F +
        boxListStepSum es β γ (linkGibbsUpdate e β F)

private theorem weighted_box_dobrushin_row_sum_le {M : ℕ} [NeZero M]
    {e₀ : Link4D (Lbox M)} (he₀ : IsInteriorBoxLink e₀)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ∑ e' ∈ (Finset.univ : Finset (Link4D (Lbox M))).erase e₀,
      (boxLinkWeight γ e' / boxLinkWeight γ e₀) *
      (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ))) ≤
      72 * β * Real.exp γ := by
  calc
    ∑ e' ∈ (Finset.univ : Finset (Link4D (Lbox M))).erase e₀,
        (boxLinkWeight γ e' / boxLinkWeight γ e₀) *
        (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ)))
        ≤ ∑ e' ∈ (Finset.univ : Finset (Link4D (Lbox M))).erase e₀,
            Real.exp γ * (4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ)) := by
          refine Finset.sum_le_sum fun e' _ => ?_
          by_cases hzero : (sharedIncidentPlaquettes e₀ e').card = 0
          · simp [hzero]
          · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
            rcases Finset.mem_filter.mp hp with ⟨hp_inc, he'_bd⟩
            have hdist := boxBoundaryDist_le_add_one_of_incident he₀ hp_inc he'_bd
            have hdist_r : (boxBoundaryDist e₀.1 : ℝ) ≤ (boxBoundaryDist e'.1 : ℝ) + 1 := by
              exact_mod_cast hdist
            have hratio : boxLinkWeight γ e' / boxLinkWeight γ e₀ ≤ Real.exp γ := by
              unfold boxLinkWeight
              rw [← Real.exp_sub]
              exact Real.exp_le_exp.mpr (by nlinarith)
            have h1m_nn :
                0 ≤ 1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ)) := by
              have hcard_nn : (0 : ℝ) ≤ ((sharedIncidentPlaquettes e₀ e').card : ℝ) :=
                Nat.cast_nonneg _
              linarith [Real.exp_le_one_iff.mpr (by nlinarith :
                -4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ) ≤ 0)]
            have h1m_le :
                1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ)) ≤
                  4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ) := by
              linarith [Real.add_one_le_exp
                (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ))]
            exact mul_le_mul hratio h1m_le h1m_nn (le_of_lt (Real.exp_pos γ))
    _ = (4 * β * Real.exp γ) *
          ((∑ e' ∈ (Finset.univ : Finset (Link4D (Lbox M))).erase e₀,
            (sharedIncidentPlaquettes e₀ e').card : ℕ) : ℝ) := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_
          ring
    _ ≤ (4 * β * Real.exp γ) * 18 := by
          have h18 : ((∑ e' ∈ (Finset.univ : Finset (Link4D (Lbox M))).erase e₀,
              (sharedIncidentPlaquettes e₀ e').card : ℕ) : ℝ) ≤ 18 := by
            exact_mod_cast sum_sharedIncidentPlaquettes_le_eighteen e₀
          have hfac_nn : 0 ≤ 4 * β * Real.exp γ :=
            mul_nonneg (by linarith) (le_of_lt (Real.exp_pos γ))
          exact mul_le_mul_of_nonneg_left h18 hfac_nn
    _ = 72 * β * Real.exp γ := by ring

private theorem boxWeightedOscSum_linkGibbsUpdate_of_notMem {N M : ℕ} [NeZero M] (hN : 1 ≤ N)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    {e₀ : Link4D (Lbox M)} (he₀_int : IsInteriorBoxLink e₀)
    {S : Finset (Link4D (Lbox M))} (he₀S : e₀ ∉ S)
    {F : GaugeConfig N (Lbox M) → ℝ} (hF : Continuous F) :
    boxWeightedOscSum γ S (linkGibbsUpdate e₀ β F) ≤
      boxWeightedOscSum γ S F +
        (72 * β * Real.exp γ) * (boxLinkWeight γ e₀ * linkOsc e₀ F) := by
  have hw₀_pos : 0 < boxLinkWeight γ e₀ := Real.exp_pos _
  have hw₀_ne : boxLinkWeight γ e₀ ≠ 0 := ne_of_gt hw₀_pos
  have hsub : S ⊆ (Finset.univ : Finset (Link4D (Lbox M))).erase e₀ := fun e he =>
    Finset.mem_erase.mpr ⟨fun h => he₀S (h ▸ he), Finset.mem_univ e⟩
  calc
    boxWeightedOscSum γ S (linkGibbsUpdate e₀ β F)
        ≤ ∑ e ∈ S,
            (boxLinkWeight γ e * linkOsc e F +
              ((boxLinkWeight γ e / boxLinkWeight γ e₀) *
                (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ)))) *
                (boxLinkWeight γ e₀ * linkOsc e₀ F)) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hne : e ≠ e₀ := fun h => he₀S (h ▸ he)
          have hosc := linkOsc_linkGibbsUpdate_ne_le hN e₀ hne hβ hF
          have hw_nn : 0 ≤ boxLinkWeight γ e := le_of_lt (Real.exp_pos _)
          have hrew :
              boxLinkWeight γ e *
                (linkOsc e F +
                  (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ))) *
                    linkOsc e₀ F) =
              boxLinkWeight γ e * linkOsc e F +
                ((boxLinkWeight γ e / boxLinkWeight γ e₀) *
                  (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ)))) *
                  (boxLinkWeight γ e₀ * linkOsc e₀ F) := by
            field_simp [hw₀_ne]
          rw [← hrew]
          exact mul_le_mul_of_nonneg_left hosc hw_nn
    _ = boxWeightedOscSum γ S F +
          (∑ e ∈ S,
            (boxLinkWeight γ e / boxLinkWeight γ e₀) *
              (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ)))) *
            (boxLinkWeight γ e₀ * linkOsc e₀ F) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          rfl
    _ ≤ boxWeightedOscSum γ S F +
          (72 * β * Real.exp γ) * (boxLinkWeight γ e₀ * linkOsc e₀ F) := by
          have hrow_sub :
              ∑ e ∈ S,
                (boxLinkWeight γ e / boxLinkWeight γ e₀) *
                  (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ))) ≤
              ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).erase e₀,
                (boxLinkWeight γ e / boxLinkWeight γ e₀) *
                  (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => ?_
            refine mul_nonneg (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hw₀_pos)) ?_
            have hcard_nn : (0 : ℝ) ≤ ((sharedIncidentPlaquettes e₀ e).card : ℝ) :=
              Nat.cast_nonneg _
            linarith [Real.exp_le_one_iff.mpr (by nlinarith :
              -4 * β * ((sharedIncidentPlaquettes e₀ e).card : ℝ) ≤ 0)]
          have hrow := le_trans hrow_sub (weighted_box_dobrushin_row_sum_le he₀_int hβ hγ)
          have hfac_nn : 0 ≤ boxLinkWeight γ e₀ * linkOsc e₀ F :=
            mul_nonneg (le_of_lt hw₀_pos) (linkOsc_nonneg e₀ hF)
          exact add_le_add_right (mul_le_mul_of_nonneg_right hrow hfac_nn) _

private theorem boxListSweep_weighted_balance {N M : ℕ} [NeZero M] (hN : 1 ≤ N)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (A B : Finset (Link4D (Lbox M)))
    (hA_int : ∀ e ∈ A, IsInteriorBoxLink e)
    (l : List (Link4D (Lbox M))) (hl_nodup : l.Nodup)
    (hl_in_A : ∀ e ∈ l, e ∈ A) (hl_disj_B : ∀ e ∈ l, e ∉ B) :
    ∀ (Q : Finset (Link4D (Lbox M))), (∀ e ∈ l, e ∉ Q) →
      ∀ {F : GaugeConfig N (Lbox M) → ℝ}, Continuous F →
        boxWeightedOscSum γ A (gibbsListSweep l β F) +
            (1 - 72 * β * Real.exp γ) * boxListStepSum l β γ F ≤
          boxWeightedOscSum γ A F ∧
        boxWeightedOscSum γ (Q ∪ l.toFinset) (gibbsListSweep l β F) ≤
          boxWeightedOscSum γ Q F +
            (72 * β * Real.exp γ) * boxListStepSum l β γ F ∧
        boxWeightedOscSum γ B (gibbsListSweep l β F) ≤
          boxWeightedOscSum γ B F +
            (72 * β * Real.exp γ) * boxListStepSum l β γ F := by
  induction l with
  | nil =>
    intro Q _ F _
    simp [gibbsListSweep, boxListStepSum]
  | cons e₀ es ih =>
    intro Q hQ F hF
    rcases List.nodup_cons.mp hl_nodup with ⟨he₀_not_es, hes_nodup⟩
    have he₀A : e₀ ∈ A := hl_in_A e₀ List.mem_cons_self
    have he₀_int : IsInteriorBoxLink e₀ := hA_int e₀ he₀A
    have he₀B : e₀ ∉ B := hl_disj_B e₀ List.mem_cons_self
    have he₀Q : e₀ ∉ Q := hQ e₀ List.mem_cons_self
    let F' : GaugeConfig N (Lbox M) → ℝ := linkGibbsUpdate e₀ β F
    have hF' : Continuous F' := continuous_linkGibbsUpdate e₀ β hF
    have hself : linkOsc e₀ F' = 0 := linkOsc_linkGibbsUpdate_self e₀ β hF
    have hQ' : ∀ e ∈ es, e ∉ insert e₀ Q := by
      intro e he hmem
      rcases Finset.mem_insert.mp hmem with rfl | heQ
      · exact he₀_not_es he
      · exact hQ e (List.mem_cons_of_mem e₀ he) heQ
    rcases ih hes_nodup
      (fun e he => hl_in_A e (List.mem_cons_of_mem e₀ he))
      (fun e he => hl_disj_B e (List.mem_cons_of_mem e₀ he))
      (insert e₀ Q) hQ' hF' with ⟨ihA, ihQ, ihB⟩
    set ρ : ℝ := 72 * β * Real.exp γ
    set d₀ : ℝ := boxLinkWeight γ e₀ * linkOsc e₀ F
    have hstepA : boxWeightedOscSum γ A F' + (1 - ρ) * d₀ ≤ boxWeightedOscSum γ A F := by
      have hsplitF : boxWeightedOscSum γ A F =
          d₀ + boxWeightedOscSum γ (A.erase e₀) F := by
        unfold boxWeightedOscSum
        conv_lhs => rw [← Finset.insert_erase he₀A]
        rw [Finset.sum_insert (Finset.notMem_erase e₀ A)]
      have hsplitF' : boxWeightedOscSum γ A F' =
          boxWeightedOscSum γ (A.erase e₀) F' := by
        unfold boxWeightedOscSum
        conv_lhs => rw [← Finset.insert_erase he₀A]
        rw [Finset.sum_insert (Finset.notMem_erase e₀ A), hself, mul_zero, zero_add]
      have her := boxWeightedOscSum_linkGibbsUpdate_of_notMem hN hβ hγ he₀_int
        (Finset.notMem_erase e₀ A) hF
      change boxWeightedOscSum γ (A.erase e₀) F' ≤
        boxWeightedOscSum γ (A.erase e₀) F + ρ * d₀ at her
      linarith
    have hstepQ : boxWeightedOscSum γ (insert e₀ Q) F' ≤ boxWeightedOscSum γ Q F + ρ * d₀ := by
      have hins : boxWeightedOscSum γ (insert e₀ Q) F' = boxWeightedOscSum γ Q F' := by
        unfold boxWeightedOscSum
        rw [Finset.sum_insert he₀Q, hself, mul_zero, zero_add]
      rw [hins]
      exact boxWeightedOscSum_linkGibbsUpdate_of_notMem hN hβ hγ he₀_int he₀Q hF
    have hstepB : boxWeightedOscSum γ B F' ≤ boxWeightedOscSum γ B F + ρ * d₀ :=
      boxWeightedOscSum_linkGibbsUpdate_of_notMem hN hβ hγ he₀_int he₀B hF
    have hunion : insert e₀ Q ∪ es.toFinset = Q ∪ (e₀ :: es).toFinset := by
      ext x; simp
    rw [hunion] at ihQ
    simp only [gibbsListSweep, boxListStepSum]
    refine ⟨by linarith, by linarith, by linarith⟩

private theorem continuous_boxListSweep {N M : ℕ} [NeZero M]
    (l : List (Link4D (Lbox M))) (β : ℝ) {F : GaugeConfig N (Lbox M) → ℝ} (hF : Continuous F) :
    Continuous (gibbsListSweep l β F) := by
  induction l generalizing F with
  | nil => exact hF
  | cons e es ih => exact ih (continuous_linkGibbsUpdate e β hF)

private theorem wilsonExpectation_gibbsListSweep_restrictToBox {N M : ℕ} [NeZero M]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x₀ : Site4D L) (hML : ∀ μ, M ≤ L μ)
    (l : List (Link4D (Lbox M))) (hl_int : ∀ e ∈ l, IsInteriorBoxLink e)
    (β : ℝ) {F : GaugeConfig N (Lbox M) → ℝ} (hF : Continuous F) :
    wilsonExpectation N L β (fun U => gibbsListSweep l β F (restrictToBox x₀ U)) =
      wilsonExpectation N L β (fun U => F (restrictToBox x₀ U)) := by
  induction l generalizing F with
  | nil => rfl
  | cons e₀ es ih =>
    have he₀_int : IsInteriorBoxLink e₀ := hl_int e₀ List.mem_cons_self
    have hF' : Continuous (linkGibbsUpdate e₀ β F) := continuous_linkGibbsUpdate e₀ β hF
    rw [gibbsListSweep,
      ih (fun e he => hl_int e (List.mem_cons_of_mem e₀ he)) hF']
    have hpt : (fun U : GaugeConfig N L => linkGibbsUpdate e₀ β F (restrictToBox x₀ U)) =
        linkGibbsUpdate (embedBoxLink L x₀ e₀) β (fun W => F (restrictToBox x₀ W)) := by
      funext U
      exact (linkGibbsUpdate_restrictToBox x₀ hML he₀_int β F U).symm
    rw [hpt]
    exact wilsonExpectation_linkGibbsUpdate (embedBoxLink L x₀ e₀) β
      (hF.comp (continuous_restrictToBox x₀))

private theorem abs_wilsonExpectation_restrictToBox_sub_base_le {N M : ℕ} [NeZero M]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x₀ : Site4D L) (β : ℝ)
    {H : GaugeConfig N (Lbox M) → ℝ} (hH : Continuous H) :
    |wilsonExpectation N L β (fun U => H (restrictToBox x₀ U)) - H (fun _ => 1)| ≤
      ∑ e : Link4D (Lbox M), linkOsc e H := by
  let U₀ : GaugeConfig N (Lbox M) := fun _ => 1
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hdiff :
      wilsonExpectation N L β (fun U => H (restrictToBox x₀ U)) - H U₀ =
        wilsonExpectation N L β (fun U => H (restrictToBox x₀ U) - H U₀) := by
    have hpt : (fun U : GaugeConfig N L => H (restrictToBox x₀ U) - H U₀) =
        fun U => H (restrictToBox x₀ U) + (-H U₀) := by funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => H (restrictToBox x₀ U)) (g := fun _ => -H U₀)
        (hH.comp (continuous_restrictToBox x₀)) continuous_const,
      wilsonExpectation_const]
    ring
  rw [hdiff]
  unfold wilsonExpectation
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  calc
    |∫ U : GaugeConfig N L,
        (H (restrictToBox x₀ U) - H U₀) * boltzmannWeight β U ∂(configHaar N L)|
        ≤ ∫ U : GaugeConfig N L,
            |(H (restrictToBox x₀ U) - H U₀) * boltzmannWeight β U| ∂(configHaar N L) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := configHaar N L)
              (fun U => (H (restrictToBox x₀ U) - H U₀) * boltzmannWeight β U)
    _ ≤ ∫ U : GaugeConfig N L,
          (∑ e : Link4D (Lbox M), linkOsc e H) * boltzmannWeight β U ∂(configHaar N L) := by
          refine integral_mono
            (((((hH.comp (continuous_restrictToBox x₀)).sub continuous_const).mul
              (continuous_boltzmannWeight β)).abs).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun U => ?_
          rw [abs_mul, abs_of_pos (boltzmannWeight_pos β U)]
          exact mul_le_mul_of_nonneg_right
            (abs_sub_le_sum_linkOsc hH (restrictToBox x₀ U) U₀)
            (le_of_lt (boltzmannWeight_pos β U))
    _ = (∑ e : Link4D (Lbox M), linkOsc e H) * partitionFunction N L β := by
          rw [integral_const_mul]; rfl

/-- **4D `SU(N)` Dobrushin Finite-Volume Comparison Inequality for Arbitrary Local Box Observables**:
For every `N ≥ 1`, box size `M ≥ 1` (`[NeZero M]`), two arbitrary 4D periodic tori `L₁, L₂` with
`∀ μ, M ≤ L₁ μ` and `∀ μ, M ≤ L₂ μ`, anchor sites `x₁ : Site4D L₁`, `x₂ : Site4D L₂`,
parameters `β ≥ 0, γ ≥ 0` with `72 * β * Real.exp γ < 1`, and continuous observable
`F : GaugeConfig N (Lbox M) → ℝ`,
`|⟨F ∘ restrict_{x₁}⟩_{N, L₁, β} - ⟨F ∘ restrict_{x₂}⟩_{N, L₂, β}| ≤
  2 * ((∑_{b ∉ Interior} δ_b(F)) + (72 β e^γ / (1 - 72 β e^γ)) * ∑_{e ∈ Interior} e^{-γ d(e)} δ_e(F))`. -/
theorem abs_wilsonExpectation_restrictToBox_sub_le
    {N M : ℕ} [NeZero M] (hN : 1 ≤ N)
    {L₁ L₂ : Fin 4 → ℕ} [∀ μ, NeZero (L₁ μ)] [∀ μ, NeZero (L₂ μ)]
    (x₁ : Site4D L₁) (x₂ : Site4D L₂)
    (hML₁ : ∀ μ, M ≤ L₁ μ) (hML₂ : ∀ μ, M ≤ L₂ μ)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hρ : 72 * β * Real.exp γ < 1)
    {F : GaugeConfig N (Lbox M) → ℝ} (hF : Continuous F) :
    |wilsonExpectation N L₁ β (fun U => F (restrictToBox x₁ U)) -
        wilsonExpectation N L₂ β (fun U => F (restrictToBox x₂ U))| ≤
      2 * ((∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter
              (fun e => ¬IsInteriorBoxLink e), linkOsc b F) +
            ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
              ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter
                (fun e => IsInteriorBoxLink e),
                Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e F) := by
  set B : Finset (Link4D (Lbox M)) :=
    (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => ¬IsInteriorBoxLink e)
  set A : Finset (Link4D (Lbox M)) :=
    (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e)
  set ρ : ℝ := 72 * β * Real.exp γ
  have hρ_nn : 0 ≤ ρ := mul_nonneg (mul_nonneg (by norm_num) hβ) (le_of_lt (Real.exp_pos _))
  have hρ_le : ρ ≤ 1 := le_of_lt hρ
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  have hA_int : ∀ e ∈ A, IsInteriorBoxLink e := fun e he => (Finset.mem_filter.mp he).2
  have hl_int : ∀ e ∈ A.toList, IsInteriorBoxLink e := fun e he =>
    hA_int e (Finset.mem_toList.mp he)
  have hl_disj_B : ∀ e ∈ A.toList, e ∉ B := fun e he heB =>
    (Finset.mem_filter.mp heB).2 (hl_int e he)
  let sweep : (GaugeConfig N (Lbox M) → ℝ) → (GaugeConfig N (Lbox M) → ℝ) :=
    gibbsListSweep A.toList β
  let Fseq : ℕ → GaugeConfig N (Lbox M) → ℝ := fun K => sweep^[K] F
  have hiter : ∀ K : ℕ,
      Continuous (Fseq K) ∧
      wilsonExpectation N L₁ β (fun U => Fseq K (restrictToBox x₁ U)) =
        wilsonExpectation N L₁ β (fun U => F (restrictToBox x₁ U)) ∧
      wilsonExpectation N L₂ β (fun U => Fseq K (restrictToBox x₂ U)) =
        wilsonExpectation N L₂ β (fun U => F (restrictToBox x₂ U)) ∧
      boxWeightedOscSum γ A (Fseq K) ≤ ρ ^ K * boxWeightedOscSum γ A F ∧
      (1 - ρ) * boxWeightedOscSum γ B (Fseq K) +
          ρ * boxWeightedOscSum γ A (Fseq K) ≤
        (1 - ρ) * boxWeightedOscSum γ B F + ρ * boxWeightedOscSum γ A F := by
    intro K
    induction K with
    | zero =>
      dsimp only [Fseq, Function.iterate_zero, id_eq]
      rw [pow_zero, one_mul]
      exact ⟨hF, rfl, rfl, le_rfl, le_rfl⟩
    | succ K ih =>
      rcases ih with ⟨hcK, hE1, hE2, hEAK, hlyapK⟩
      have hnext : Fseq (K + 1) = sweep (Fseq K) :=
        Function.iterate_succ_apply' sweep K F
      rw [hnext]
      have hc_next : Continuous (sweep (Fseq K)) :=
        continuous_boxListSweep A.toList β hcK
      have hE1_next :
          wilsonExpectation N L₁ β (fun U => sweep (Fseq K) (restrictToBox x₁ U)) =
            wilsonExpectation N L₁ β (fun U => F (restrictToBox x₁ U)) :=
        (wilsonExpectation_gibbsListSweep_restrictToBox x₁ hML₁ A.toList hl_int β hcK).trans hE1
      have hE2_next :
          wilsonExpectation N L₂ β (fun U => sweep (Fseq K) (restrictToBox x₂ U)) =
            wilsonExpectation N L₂ β (fun U => F (restrictToBox x₂ U)) :=
        (wilsonExpectation_gibbsListSweep_restrictToBox x₂ hML₂ A.toList hl_int β hcK).trans hE2
      rcases boxListSweep_weighted_balance hN hβ hγ A B hA_int A.toList
        (Finset.nodup_toList A) (fun e he => Finset.mem_toList.mp he) hl_disj_B
        ∅ (fun _ _ => Finset.notMem_empty _) hcK with ⟨hbA, hbQ, hbB⟩
      have htoFin : (∅ : Finset (Link4D (Lbox M))) ∪ A.toList.toFinset = A := by simp
      have hempty : boxWeightedOscSum γ (∅ : Finset (Link4D (Lbox M))) (Fseq K) = 0 := by
        simp [boxWeightedOscSum]
      rw [htoFin, hempty, zero_add] at hbQ
      change boxWeightedOscSum γ A (sweep (Fseq K)) +
          (1 - ρ) * boxListStepSum A.toList β γ (Fseq K) ≤
        boxWeightedOscSum γ A (Fseq K) at hbA
      change boxWeightedOscSum γ A (sweep (Fseq K)) ≤
        ρ * boxListStepSum A.toList β γ (Fseq K) at hbQ
      change boxWeightedOscSum γ B (sweep (Fseq K)) ≤
        boxWeightedOscSum γ B (Fseq K) + ρ * boxListStepSum A.toList β γ (Fseq K) at hbB
      have hstepA : boxWeightedOscSum γ A (sweep (Fseq K)) ≤
          ρ * boxWeightedOscSum γ A (Fseq K) := by nlinarith
      have hstepL :
          (1 - ρ) * boxWeightedOscSum γ B (sweep (Fseq K)) +
              ρ * boxWeightedOscSum γ A (sweep (Fseq K)) ≤
            (1 - ρ) * boxWeightedOscSum γ B (Fseq K) +
              ρ * boxWeightedOscSum γ A (Fseq K) := by nlinarith
      have hEA_next : boxWeightedOscSum γ A (sweep (Fseq K)) ≤
          ρ ^ (K + 1) * boxWeightedOscSum γ A F := by
        calc
          boxWeightedOscSum γ A (sweep (Fseq K))
              ≤ ρ * boxWeightedOscSum γ A (Fseq K) := hstepA
          _ ≤ ρ * (ρ ^ K * boxWeightedOscSum γ A F) :=
              mul_le_mul_of_nonneg_left hEAK hρ_nn
          _ = ρ ^ (K + 1) * boxWeightedOscSum γ A F := by rw [pow_succ']; ring
      exact ⟨hc_next, hE1_next, hE2_next, hEA_next, le_trans hstepL hlyapK⟩
  have hB_eq_unweighted : ∀ {H : GaugeConfig N (Lbox M) → ℝ},
      ∑ b ∈ B, linkOsc b H = boxWeightedOscSum γ B H := by
    intro H
    unfold boxWeightedOscSum boxLinkWeight
    refine Finset.sum_congr rfl fun b hb => ?_
    have hd0 : boxBoundaryDist b.1 = 0 :=
      boxBoundaryDist_eq_zero_of_not_isInteriorBoxLink (Finset.mem_filter.mp hb).2
    rw [hd0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
  have hbd_K : ∀ K : ℕ,
      |wilsonExpectation N L₁ β (fun U => F (restrictToBox x₁ U)) -
          wilsonExpectation N L₂ β (fun U => F (restrictToBox x₂ U))| ≤
        2 * ((∑ b ∈ B, linkOsc b F) + (ρ / (1 - ρ)) * boxWeightedOscSum γ A F +
          (Real.exp (γ * (M : ℝ)) * boxWeightedOscSum γ A F) * ρ ^ K) := by
    intro K
    rcases hiter K with ⟨hcK, hE1, hE2, hEAK, hlyapK⟩
    rw [← hE1, ← hE2]
    have h1 := abs_wilsonExpectation_restrictToBox_sub_base_le x₁ β hcK
    have h2 := abs_wilsonExpectation_restrictToBox_sub_base_le x₂ β hcK
    have htri :
        |wilsonExpectation N L₁ β (fun U => Fseq K (restrictToBox x₁ U)) -
            wilsonExpectation N L₂ β (fun U => Fseq K (restrictToBox x₂ U))| ≤
          2 * ∑ e : Link4D (Lbox M), linkOsc e (Fseq K) := by
      have hsub := abs_sub_le
        (wilsonExpectation N L₁ β (fun U => Fseq K (restrictToBox x₁ U)))
        (Fseq K (fun _ => 1))
        (wilsonExpectation N L₂ β (fun U => Fseq K (restrictToBox x₂ U)))
      rw [abs_sub_comm (Fseq K (fun _ => 1))] at hsub
      linarith
    have hsplit :
        ∑ e : Link4D (Lbox M), linkOsc e (Fseq K) =
          (∑ e ∈ A, linkOsc e (Fseq K)) + (∑ b ∈ B, linkOsc b (Fseq K)) := by
      exact (Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Link4D (Lbox M))))
        (p := fun e => IsInteriorBoxLink e)
        (f := fun e => linkOsc e (Fseq K))).symm
    have hB_le :
        ∑ b ∈ B, linkOsc b (Fseq K) ≤
          (∑ b ∈ B, linkOsc b F) + (ρ / (1 - ρ)) * boxWeightedOscSum γ A F := by
      rw [hB_eq_unweighted, hB_eq_unweighted]
      have hEAK_nn : 0 ≤ ρ * boxWeightedOscSum γ A (Fseq K) :=
        mul_nonneg hρ_nn (Finset.sum_nonneg fun e _ =>
          mul_nonneg (le_of_lt (Real.exp_pos _)) (linkOsc_nonneg e hcK))
      have h1_lyap :
          (1 - ρ) * boxWeightedOscSum γ B (Fseq K) ≤
            (1 - ρ) * boxWeightedOscSum γ B F + ρ * boxWeightedOscSum γ A F := by
        linarith
      have hdiv :
          boxWeightedOscSum γ B (Fseq K) ≤
            ((1 - ρ) * boxWeightedOscSum γ B F + ρ * boxWeightedOscSum γ A F) / (1 - ρ) :=
        (le_div_iff₀ h1mρ_pos).mpr (by linarith)
      have hrew :
          ((1 - ρ) * boxWeightedOscSum γ B F + ρ * boxWeightedOscSum γ A F) / (1 - ρ) =
            boxWeightedOscSum γ B F + (ρ / (1 - ρ)) * boxWeightedOscSum γ A F := by
        field_simp [ne_of_gt h1mρ_pos]
      linarith
    have hA_le :
        ∑ e ∈ A, linkOsc e (Fseq K) ≤
          (Real.exp (γ * (M : ℝ)) * boxWeightedOscSum γ A F) * ρ ^ K := by
      calc
        ∑ e ∈ A, linkOsc e (Fseq K)
            ≤ ∑ e ∈ A, Real.exp (γ * (M : ℝ)) *
                (boxLinkWeight γ e * linkOsc e (Fseq K)) := by
              refine Finset.sum_le_sum fun e _ => ?_
              have hdist_le : (boxBoundaryDist e.1 : ℝ) ≤ (M : ℝ) := by
                have hnat : boxBoundaryDist e.1 ≤ M := by
                  have h0 : boxBoundaryDist e.1 ≤
                      min (e.1 0).val ((M - 1) - (e.1 0).val) :=
                    Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))
                  have hlt : (e.1 0).val < M := ZMod.val_lt (e.1 0)
                  omega
                exact_mod_cast hnat
              have hexp_ge : (1 : ℝ) ≤ Real.exp (γ * (M : ℝ)) * boxLinkWeight γ e := by
                unfold boxLinkWeight
                rw [← Real.exp_add]
                exact Real.one_le_exp (by nlinarith)
              calc
                linkOsc e (Fseq K) = 1 * linkOsc e (Fseq K) := (one_mul _).symm
                _ ≤ (Real.exp (γ * (M : ℝ)) * boxLinkWeight γ e) * linkOsc e (Fseq K) :=
                    mul_le_mul_of_nonneg_right hexp_ge (linkOsc_nonneg e hcK)
                _ = Real.exp (γ * (M : ℝ)) * (boxLinkWeight γ e * linkOsc e (Fseq K)) :=
                    mul_assoc _ _ _
        _ = Real.exp (γ * (M : ℝ)) * boxWeightedOscSum γ A (Fseq K) := by
              rw [← Finset.mul_sum]; rfl
        _ ≤ Real.exp (γ * (M : ℝ)) * (ρ ^ K * boxWeightedOscSum γ A F) :=
              mul_le_mul_of_nonneg_left hEAK (le_of_lt (Real.exp_pos _))
        _ = (Real.exp (γ * (M : ℝ)) * boxWeightedOscSum γ A F) * ρ ^ K := by ring
    linarith
  have hpow_zero : Tendsto (fun K : ℕ => ρ ^ K) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ
  have hrhs_lim :
      Tendsto
        (fun K : ℕ =>
          2 * ((∑ b ∈ B, linkOsc b F) + (ρ / (1 - ρ)) * boxWeightedOscSum γ A F +
            (Real.exp (γ * (M : ℝ)) * boxWeightedOscSum γ A F) * ρ ^ K))
        atTop
        (nhds (2 * ((∑ b ∈ B, linkOsc b F) + (ρ / (1 - ρ)) * boxWeightedOscSum γ A F +
          (Real.exp (γ * (M : ℝ)) * boxWeightedOscSum γ A F) * 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hpow_zero))
  have hlim_le := ge_of_tendsto hrhs_lim (Filter.Eventually.of_forall hbd_K)
  rw [mul_zero, add_zero] at hlim_le
  exact hlim_le

/-! ## Section 3: Exponential Finite-Volume Cauchy Bound for 4D `SU(N)` Spatial-Plaquette Correlators -/

private def yCenter (R τ : ℕ) : Site4D (Lbox (2 * R + τ + 3)) :=
  fun _ => ((R + 1 : ℕ) : ZMod (2 * R + τ + 3))

private def yShifted (R τ : ℕ) : Site4D (Lbox (2 * R + τ + 3)) :=
  Function.update (yCenter R τ) 0 (((R + 1 + τ : ℕ)) : ZMod (2 * R + τ + 3))

private def boxPlaq0 (R τ : ℕ) : Plaquette4D (Lbox (2 * R + τ + 3)) :=
  ⟨(yCenter R τ, ((1 : Fin 4), (2 : Fin 4))), show (1 : Fin 4) < 2 by decide⟩

private def boxPlaqTau (R τ : ℕ) : Plaquette4D (Lbox (2 * R + τ + 3)) :=
  ⟨(yShifted R τ, ((1 : Fin 4), (2 : Fin 4))), show (1 : Fin 4) < 2 by decide⟩

private noncomputable def boxPlaqTrace {N M : ℕ}
    (p : Plaquette4D (Lbox M)) (U : GaugeConfig N (Lbox M)) : ℝ :=
  (plaquetteHolonomy U p).1.trace.re / (N : ℝ)

private theorem continuous_boxPlaqTrace {N M : ℕ} (p : Plaquette4D (Lbox M)) :
    Continuous (boxPlaqTrace (N := N) p) :=
  (Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _

private theorem abs_boxPlaqTrace_le_one {N M : ℕ} (hN : 1 ≤ N)
    (p : Plaquette4D (Lbox M)) (U : GaugeConfig N (Lbox M)) :
    |boxPlaqTrace p U| ≤ 1 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold boxPlaqTrace
  rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
  exact abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)

private theorem boxPlaqTrace_osc_bounds {N M : ℕ} [NeZero M] (hN : 1 ≤ N)
    (p : Plaquette4D (Lbox M)) {R : ℕ} (hR : 1 ≤ R)
    (hdist : ∀ e ∈ boundaryFinset p, R ≤ boxBoundaryDist e.1)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => ¬IsInteriorBoxLink e),
        linkOsc b (boxPlaqTrace (N := N) p)) = 0 ∧
      ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
        Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e (boxPlaqTrace (N := N) p) ≤
        8 * Real.exp (-γ * (R : ℝ)) := by
  have hc : Continuous (boxPlaqTrace (N := N) p) := continuous_boxPlaqTrace p
  have hzero_out : ∀ e : Link4D (Lbox M), e ∉ boundaryFinset p →
      linkOsc e (boxPlaqTrace (N := N) p) = 0 := by
    intro e he
    refine linkOsc_eq_zero_of_indep e hc fun U V₁ V₂ => ?_
    unfold boxPlaqTrace
    rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset he,
      plaquetteHolonomy_update_of_not_mem_boundaryFinset he]
  have hle_two : ∀ e : Link4D (Lbox M), linkOsc e (boxPlaqTrace (N := N) p) ≤ 2 := by
    intro e
    rw [linkOsc_le_iff e hc (by norm_num)]
    intro U V₁ V₂
    have h1 := abs_boxPlaqTrace_le_one hN p (Function.update U e V₁)
    have h2 := abs_boxPlaqTrace_le_one hN p (Function.update U e V₂)
    calc
      |boxPlaqTrace p (Function.update U e V₁) - boxPlaqTrace p (Function.update U e V₂)|
          ≤ |boxPlaqTrace p (Function.update U e V₁)| +
              |boxPlaqTrace p (Function.update U e V₂)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have hbd_int : ∀ e ∈ boundaryFinset p, IsInteriorBoxLink e := fun e he =>
    (isInteriorBoxLink_iff_pos_boxBoundaryDist e).mpr (le_trans hR (hdist e he))
  refine ⟨?_, ?_⟩
  · refine Finset.sum_eq_zero fun b hb => hzero_out b fun hbd => ?_
    exact (Finset.mem_filter.mp hb).2 (hbd_int b hbd)
  · have hsub : boundaryFinset p ⊆
        (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e) :=
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ e, hbd_int e he⟩
    rw [← Finset.sum_subset hsub]
    · calc
        ∑ e ∈ boundaryFinset p,
            Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e (boxPlaqTrace (N := N) p)
            ≤ ∑ _e ∈ boundaryFinset p, Real.exp (-γ * (R : ℝ)) * 2 := by
              refine Finset.sum_le_sum fun e he => ?_
              have hdr : (R : ℝ) ≤ (boxBoundaryDist e.1 : ℝ) := by exact_mod_cast hdist e he
              have hexp_le : Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) ≤
                  Real.exp (-γ * (R : ℝ)) :=
                Real.exp_le_exp.mpr (by nlinarith)
              exact mul_le_mul hexp_le (hle_two e)
                (linkOsc_nonneg e hc) (le_of_lt (Real.exp_pos _))
        _ = ((boundaryFinset p).card : ℝ) * (Real.exp (-γ * (R : ℝ)) * 2) := by simp
        _ ≤ 4 * (Real.exp (-γ * (R : ℝ)) * 2) := by
            have hcard4 : (boundaryFinset p).card ≤ 4 := by
              unfold boundaryFinset
              exact le_trans Finset.card_image_le (by simp)
            have hcard4r : ((boundaryFinset p).card : ℝ) ≤ 4 := by exact_mod_cast hcard4
            exact mul_le_mul_of_nonneg_right hcard4r (by positivity)
        _ = 8 * Real.exp (-γ * (R : ℝ)) := by ring
    · intro e _ he_not_bd
      rw [hzero_out e he_not_bd, mul_zero]

private theorem linkOsc_mul_le_add_of_abs_le_one {N M : ℕ} [NeZero M]
    (e : Link4D (Lbox M)) {f g : GaugeConfig N (Lbox M) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf1 : ∀ U, |f U| ≤ 1) (hg1 : ∀ U, |g U| ≤ 1) :
    linkOsc e (fun U => f U * g U) ≤ linkOsc e f + linkOsc e g := by
  rw [linkOsc_le_iff e (F := fun U => f U * g U) (hf.mul hg)
    (add_nonneg (linkOsc_nonneg e hf) (linkOsc_nonneg e hg))]
  intro U V₁ V₂
  let U₁ := Function.update U e V₁
  let U₂ := Function.update U e V₂
  calc
    |f U₁ * g U₁ - f U₂ * g U₂|
        = |(f U₁ - f U₂) * g U₁ + f U₂ * (g U₁ - g U₂)| := by ring_nf
    _ ≤ |(f U₁ - f U₂) * g U₁| + |f U₂ * (g U₁ - g U₂)| := abs_add_le _ _
    _ = |f U₁ - f U₂| * |g U₁| + |f U₂| * |g U₁ - g U₂| := by rw [abs_mul, abs_mul]
    _ ≤ |f U₁ - f U₂| * 1 + 1 * |g U₁ - g U₂| :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hg1 U₁) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hf1 U₂) (abs_nonneg _))
    _ = |f U₁ - f U₂| + |g U₁ - g U₂| := by ring
    _ ≤ linkOsc e f + linkOsc e g :=
        add_le_add (abs_sub_update_le_linkOsc e hf U V₁ V₂)
          (abs_sub_update_le_linkOsc e hg U V₁ V₂)

private theorem boxPlaq0_boundaryDist_ge (R τ : ℕ) :
    have : NeZero (2 * R + τ + 3) := ⟨by omega⟩
    ∀ e ∈ boundaryFinset (boxPlaq0 R τ), R ≤ boxBoundaryDist e.1 := by
  intro _ e he
  have : NeZero (2 * R + τ + 3) := ⟨by omega⟩
  unfold boxBoundaryDist
  rw [Finset.le_inf'_iff]
  intro ρ _
  have hy_val : ∀ κ : Fin 4, (yCenter R τ κ).val = R + 1 := fun _ =>
    ZMod.val_natCast_of_lt (by omega : R + 1 < 2 * R + τ + 3)
  have hy_lt : ∀ κ : Fin 4, (yCenter R τ κ).val + 1 < 2 * R + τ + 3 := fun κ => by
    rw [hy_val κ]; omega
  have hsh_val : ∀ (κ : Fin 4),
      ((shiftSite (yCenter R τ) κ) ρ).val = R + 1 ∨
        ((shiftSite (yCenter R τ) κ) ρ).val = R + 2 := by
    intro κ
    by_cases hρκ : ρ = κ
    · subst hρκ
      simp only [shiftSite, Function.update_self]
      have hcast : yCenter R τ ρ + 1 = (((yCenter R τ ρ).val + 1 : ℕ) : ZMod (2 * R + τ + 3)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt (hy_lt ρ), hy_val ρ]
      exact Or.inr rfl
    · simp [shiftSite, Function.update_of_ne hρκ, hy_val ρ]
  rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
  have hcoord : ((plaquetteBoundaryLinks (boxPlaq0 R τ) j).1 ρ).val = R + 1 ∨
      ((plaquetteBoundaryLinks (boxPlaq0 R τ) j).1 ρ).val = R + 2 := by
    fin_cases j
    · exact Or.inl (hy_val ρ)
    · exact hsh_val 1
    · exact hsh_val 2
    · exact Or.inl (hy_val ρ)
  rcases hcoord with h | h <;> omega

private theorem boxPlaqTau_boundaryDist_ge (R τ : ℕ) :
    have : NeZero (2 * R + τ + 3) := ⟨by omega⟩
    ∀ e ∈ boundaryFinset (boxPlaqTau R τ), R ≤ boxBoundaryDist e.1 := by
  intro _ e he
  have : NeZero (2 * R + τ + 3) := ⟨by omega⟩
  unfold boxBoundaryDist
  rw [Finset.le_inf'_iff]
  intro ρ _
  have hy0 : (yShifted R τ 0).val = R + 1 + τ := by
    simp only [yShifted, Function.update_self]
    exact ZMod.val_natCast_of_lt (by omega : R + 1 + τ < 2 * R + τ + 3)
  have hy_ne : ∀ {κ : Fin 4}, κ ≠ 0 → (yShifted R τ κ).val = R + 1 := by
    intro κ hκ
    simp only [yShifted, Function.update_of_ne hκ, yCenter]
    exact ZMod.val_natCast_of_lt (by omega : R + 1 < 2 * R + τ + 3)
  have hy_lt : ∀ κ : Fin 4, (yShifted R τ κ).val + 1 < 2 * R + τ + 3 := by
    intro κ
    by_cases hκ : κ = 0
    · subst hκ; rw [hy0]; omega
    · rw [hy_ne hκ]; omega
  rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have h0_eq : ((plaquetteBoundaryLinks (boxPlaqTau R τ) j).1 0).val = R + 1 + τ := by
      fin_cases j
      · exact hy0
      · dsimp only [plaquetteBoundaryLinks, boxPlaqTau, shiftSite]
        rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)]
        exact hy0
      · dsimp only [plaquetteBoundaryLinks, boxPlaqTau, shiftSite]
        rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2)]
        exact hy0
      · exact hy0
    rw [h0_eq]; omega
  · have hsh_val : ∀ (κ : Fin 4),
        ((shiftSite (yShifted R τ) κ) ρ).val = R + 1 ∨
          ((shiftSite (yShifted R τ) κ) ρ).val = R + 2 := by
      intro κ
      by_cases hρκ : ρ = κ
      · subst hρκ
        simp only [shiftSite, Function.update_self]
        have hcast : yShifted R τ ρ + 1 =
            (((yShifted R τ ρ).val + 1 : ℕ) : ZMod (2 * R + τ + 3)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast_of_lt (hy_lt ρ), hy_ne hρ0]
        exact Or.inr rfl
      · simp [shiftSite, Function.update_of_ne hρκ, hy_ne hρ0]
    have hcoord : ((plaquetteBoundaryLinks (boxPlaqTau R τ) j).1 ρ).val = R + 1 ∨
        ((plaquetteBoundaryLinks (boxPlaqTau R τ) j).1 ρ).val = R + 2 := by
      fin_cases j
      · exact Or.inl (hy_ne hρ0)
      · exact hsh_val 1
      · exact hsh_val 2
      · exact Or.inl (hy_ne hρ0)
    rcases hcoord with h | h <;> omega

private def boxAnchor (R : ℕ) {L : Fin 4 → ℕ} (x : Site4D L) : Site4D L :=
  fun μ => Function.update x 0 0 μ - ((R + 1 : ℕ) : ZMod (L μ))

private theorem boxPlaqTrace_restrict_eq {N : ℕ} (R τ : ℕ)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hML : ∀ μ, 2 * R + τ + 3 ≤ L μ) (x : Site4D L) (U : GaugeConfig N L) :
    haveI : NeZero (2 * R + τ + 3) := ⟨by omega⟩
    boxPlaqTrace (boxPlaq0 R τ) (restrictToBox (boxAnchor R x) U) =
      zeroSliceSpatialPlaquette x U ∧
    boxPlaqTrace (boxPlaqTau R τ) (restrictToBox (boxAnchor R x) U) =
      zeroSliceSpatialPlaquette x (timeShiftConfig (τ : ZMod (L 0)) U) := by
  have : NeZero (2 * R + τ + 3) := ⟨by omega⟩
  have _ := hML
  have hyC_lt : ∀ ρ : Fin 4, (yCenter R τ ρ).val + 1 < 2 * R + τ + 3 := fun ρ => by
    have hv : (yCenter R τ ρ).val = R + 1 :=
      ZMod.val_natCast_of_lt (by omega : R + 1 < 2 * R + τ + 3)
    omega
  have hyS_lt : ∀ ρ : Fin 4, (yShifted R τ ρ).val + 1 < 2 * R + τ + 3 := fun ρ => by
    by_cases hρ : ρ = 0
    · subst hρ
      have hv : (yShifted R τ 0).val = R + 1 + τ := by
        simp only [yShifted, Function.update_self]
        exact ZMod.val_natCast_of_lt (by omega : R + 1 + τ < 2 * R + τ + 3)
      omega
    · have hv : (yShifted R τ ρ).val = R + 1 := by
        simp only [yShifted, Function.update_of_ne hρ, yCenter]
        exact ZMod.val_natCast_of_lt (by omega : R + 1 < 2 * R + τ + 3)
      omega
  have hemb0 : embedBoxSite L (boxAnchor R x) (yCenter R τ) = Function.update x 0 0 := by
    ext μ
    dsimp only [embedBoxSite, boxAnchor, yCenter]
    rw [ZMod.val_natCast_of_lt (by omega : R + 1 < 2 * R + τ + 3)]
    ring
  have hembT : embedBoxSite L (boxAnchor R x) (yShifted R τ) =
      timeShiftSite (τ : ZMod (L 0)) (Function.update x 0 0) := by
    ext μ
    by_cases hμ : μ = 0
    · subst hμ
      simp only [embedBoxSite, boxAnchor, yShifted, timeShiftSite, Function.update_self]
      rw [ZMod.val_natCast_of_lt (by omega : R + 1 + τ < 2 * R + τ + 3)]
      push_cast; ring
    · dsimp only [embedBoxSite, boxAnchor, yShifted, timeShiftSite]
      rw [Function.update_of_ne hμ, Function.update_of_ne hμ,
        Function.update_of_ne hμ, Function.update_of_ne hμ]
      dsimp only [yCenter]
      rw [ZMod.val_natCast_of_lt (by omega : R + 1 < 2 * R + τ + 3)]
      ring
  refine ⟨?_, ?_⟩
  · unfold boxPlaqTrace zeroSliceSpatialPlaquette plaquetteHolonomy boxPlaq0 zeroSlicePlaquette12
      restrictToBox embedBoxLink
    dsimp only
    rw [embedBoxSite_shiftSite (boxAnchor R x) hyC_lt 1,
      embedBoxSite_shiftSite (boxAnchor R x) hyC_lt 2, hemb0]
  · unfold boxPlaqTrace zeroSliceSpatialPlaquette plaquetteHolonomy boxPlaqTau zeroSlicePlaquette12
      restrictToBox embedBoxLink
    dsimp only
    rw [embedBoxSite_shiftSite (boxAnchor R x) hyS_lt 1,
      embedBoxSite_shiftSite (boxAnchor R x) hyS_lt 2, hembT,
      timeShiftConfig_apply, timeShiftConfig_apply,
      timeShiftConfig_apply, timeShiftConfig_apply,
      timeShiftSite_shiftSite, timeShiftSite_shiftSite]

/-- **Exponential Finite-Volume Cauchy Bound for 4D `SU(N)` Spatial-Plaquette Correlators**:
For **every** `N ≥ 1`, `0 < β < 1 / 72`, Euclidean separation `τ : ℕ`, margin `R ≥ 1`, and **any
two** 4D periodic tori `L₁, L₂` (arbitrary anisotropic aspect ratios, even or odd!) satisfying
`∀ μ, 2 * R + τ + 3 ≤ L₁ μ` and `∀ μ, 2 * R + τ + 3 ≤ L₂ μ`, and any sites `x₁ : Site4D L₁`,
`x₂ : Site4D L₂`,
`|C_{P_{12}}^{(L₁, x₁)}(τ) - C_{P_{12}}^{(L₂, x₂)}(τ)| ≤
  (64 * √(72β) / (1 - √(72β))) * exp(-dobrushinMassGap β * R)`. -/
theorem abs_sliceConnectedCorrelator_zeroSliceSpatialPlaquette_sub_le
    {N : ℕ} (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (τ : ℕ) {R : ℕ} (hR : 1 ≤ R)
    {L₁ L₂ : Fin 4 → ℕ} [∀ μ, NeZero (L₁ μ)] [∀ μ, NeZero (L₂ μ)]
    (hML₁ : ∀ μ, 2 * R + τ + 3 ≤ L₁ μ) (hML₂ : ∀ μ, 2 * R + τ + 3 ≤ L₂ μ)
    (x₁ : Site4D L₁) (x₂ : Site4D L₂) :
    |sliceConnectedCorrelator N L₁ β (zeroSliceSpatialPlaquette x₁) τ -
        sliceConnectedCorrelator N L₂ β (zeroSliceSpatialPlaquette x₂) τ| ≤
      (64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
        Real.exp (-dobrushinMassGap β * (R : ℝ)) := by
  set M : ℕ := 2 * R + τ + 3
  have : NeZero M := ⟨by dsimp [M]; omega⟩
  set γ : ℝ := dobrushinMassGap β
  have hγ_pos : 0 < γ := dobrushinMassGap_pos hβ_pos hβ_lt
  have hρ_eq : 72 * β * Real.exp γ = Real.sqrt (72 * β) := by
    dsimp only [γ]
    -- Re-derive `72 * β * exp(dobrushinMassGap β) = √(72 * β)` inline
    set u : ℝ := 72 * β
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
    have hlog_sqrt : Real.log (Real.sqrt u) = (1 / 2 : ℝ) * Real.log u := by
      have h2 : Real.log ((Real.sqrt u) ^ 2) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt u) :=
        Real.log_pow (Real.sqrt u) 2
      rw [hsq] at h2; push_cast at h2; linarith
    have hd : dobrushinMassGap β = -Real.log (Real.sqrt u) := by
      unfold dobrushinMassGap; change -(1 / 2 : ℝ) * Real.log u = _; linarith
    rw [hd, Real.exp_neg, Real.exp_log hsqrt_pos]
    calc u * (Real.sqrt u)⁻¹ = (Real.sqrt u) ^ 2 * (Real.sqrt u)⁻¹ := by rw [hsq]
      _ = Real.sqrt u := by field_simp [ne_of_gt hsqrt_pos]
  have hsqrt_pos : 0 < Real.sqrt (72 * β) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt1 : Real.sqrt (72 * β) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hρ_lt1 : 72 * β * Real.exp γ < 1 := by rw [hρ_eq]; exact hsqrt_lt1
  have hratio_nn : 0 ≤ (72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ) := by
    rw [hρ_eq]; exact div_nonneg (le_of_lt hsqrt_pos) (by linarith)
  let f₀ : GaugeConfig N (Lbox M) → ℝ := boxPlaqTrace (boxPlaq0 R τ)
  let fτ : GaugeConfig N (Lbox M) → ℝ := boxPlaqTrace (boxPlaqTau R τ)
  have hf₀_cont : Continuous f₀ := continuous_boxPlaqTrace (boxPlaq0 R τ)
  have hfτ_cont : Continuous fτ := continuous_boxPlaqTrace (boxPlaqTau R τ)
  rcases boxPlaqTrace_osc_bounds (N := N) hN (boxPlaq0 R τ) hR
    (boxPlaq0_boundaryDist_ge R τ) (le_of_lt hγ_pos) with ⟨hf₀_B, hf₀_A⟩
  rcases boxPlaqTrace_osc_bounds (N := N) hN (boxPlaqTau R τ) hR
    (boxPlaqTau_boundaryDist_ge R τ) (le_of_lt hγ_pos) with ⟨hfτ_B, hfτ_A⟩
  -- 1. Single-plaquette expectation difference `|μ₁ - μ₂|`
  have hμ_diff :
      |wilsonExpectation N L₁ β (zeroSliceSpatialPlaquette x₁) -
          wilsonExpectation N L₂ β (zeroSliceSpatialPlaquette x₂)| ≤
        (16 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-γ * (R : ℝ)) := by
    have heq1 : (fun U : GaugeConfig N L₁ => f₀ (restrictToBox (boxAnchor R x₁) U)) =
        zeroSliceSpatialPlaquette x₁ :=
      funext fun U => (boxPlaqTrace_restrict_eq R τ hML₁ x₁ U).1
    have heq2 : (fun U : GaugeConfig N L₂ => f₀ (restrictToBox (boxAnchor R x₂) U)) =
        zeroSliceSpatialPlaquette x₂ :=
      funext fun U => (boxPlaqTrace_restrict_eq R τ hML₂ x₂ U).1
    rw [← heq1, ← heq2]
    have hcmp := abs_wilsonExpectation_restrictToBox_sub_le (N := N) (M := M) hN
      (boxAnchor R x₁) (boxAnchor R x₂) hML₁ hML₂
      (le_of_lt hβ_pos) (le_of_lt hγ_pos) hρ_lt1 hf₀_cont
    calc
      |wilsonExpectation N L₁ β (fun U => f₀ (restrictToBox (boxAnchor R x₁) U)) -
          wilsonExpectation N L₂ β (fun U => f₀ (restrictToBox (boxAnchor R x₂) U))|
          ≤ 2 * (0 + ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
              (8 * Real.exp (-γ * (R : ℝ)))) := by
            refine le_trans hcmp ?_
            rw [hf₀_B]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf₀_A hratio_nn))
              (by norm_num)
      _ = (16 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
            Real.exp (-γ * (R : ℝ)) := by
            rw [hρ_eq]; ring
  -- 2. Two-point product expectation difference
  have hprod_diff :
      |wilsonExpectation N L₁ β
          (fun U => zeroSliceSpatialPlaquette x₁ U *
            zeroSliceSpatialPlaquette x₁ (timeShiftConfig (τ : ZMod (L₁ 0)) U)) -
        wilsonExpectation N L₂ β
          (fun U => zeroSliceSpatialPlaquette x₂ U *
            zeroSliceSpatialPlaquette x₂ (timeShiftConfig (τ : ZMod (L₂ 0)) U))| ≤
        (32 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-γ * (R : ℝ)) := by
    let fp : GaugeConfig N (Lbox M) → ℝ := fun U => f₀ U * fτ U
    have hfp_cont : Continuous fp := hf₀_cont.mul hfτ_cont
    have heq1 : (fun U : GaugeConfig N L₁ => fp (restrictToBox (boxAnchor R x₁) U)) =
        fun U => zeroSliceSpatialPlaquette x₁ U *
          zeroSliceSpatialPlaquette x₁ (timeShiftConfig (τ : ZMod (L₁ 0)) U) := by
      funext U
      rcases boxPlaqTrace_restrict_eq R τ hML₁ x₁ U with ⟨h1, h2⟩
      dsimp only [fp, f₀, fτ]
      rw [h1, h2]
    have heq2 : (fun U : GaugeConfig N L₂ => fp (restrictToBox (boxAnchor R x₂) U)) =
        fun U => zeroSliceSpatialPlaquette x₂ U *
          zeroSliceSpatialPlaquette x₂ (timeShiftConfig (τ : ZMod (L₂ 0)) U) := by
      funext U
      rcases boxPlaqTrace_restrict_eq R τ hML₂ x₂ U with ⟨h1, h2⟩
      dsimp only [fp, f₀, fτ]
      rw [h1, h2]
    rw [← heq1, ← heq2]
    have hfp_osc : ∀ e : Link4D (Lbox M), linkOsc e fp ≤ linkOsc e f₀ + linkOsc e fτ :=
      fun e => linkOsc_mul_le_add_of_abs_le_one e hf₀_cont hfτ_cont
        (abs_boxPlaqTrace_le_one hN _) (abs_boxPlaqTrace_le_one hN _)
    have hfp_B :
        ∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => ¬IsInteriorBoxLink e),
          linkOsc b fp ≤ 0 := by
      calc
        ∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => ¬IsInteriorBoxLink e),
            linkOsc b fp
            ≤ ∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => ¬IsInteriorBoxLink e),
                (linkOsc b f₀ + linkOsc b fτ) :=
              Finset.sum_le_sum fun b _ => hfp_osc b
        _ = 0 := by rw [Finset.sum_add_distrib, hf₀_B, hfτ_B, add_zero]
    have hfp_A :
        ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
          Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e fp ≤
          16 * Real.exp (-γ * (R : ℝ)) := by
      calc
        ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
            Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e fp
            ≤ ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
                (Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e f₀ +
                  Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e fτ) := by
              refine Finset.sum_le_sum fun e _ => ?_
              have hmul := mul_le_mul_of_nonneg_left (hfp_osc e)
                (le_of_lt (Real.exp_pos (-γ * (boxBoundaryDist e.1 : ℝ))))
              linarith
        _ ≤ 8 * Real.exp (-γ * (R : ℝ)) + 8 * Real.exp (-γ * (R : ℝ)) := by
            rw [Finset.sum_add_distrib]
            exact add_le_add hf₀_A hfτ_A
        _ = 16 * Real.exp (-γ * (R : ℝ)) := by ring
    have hcmp := abs_wilsonExpectation_restrictToBox_sub_le (N := N) (M := M) hN
      (boxAnchor R x₁) (boxAnchor R x₂) hML₁ hML₂
      (le_of_lt hβ_pos) (le_of_lt hγ_pos) hρ_lt1 hfp_cont
    calc
      |wilsonExpectation N L₁ β (fun U => fp (restrictToBox (boxAnchor R x₁) U)) -
          wilsonExpectation N L₂ β (fun U => fp (restrictToBox (boxAnchor R x₂) U))|
          ≤ 2 * (0 + ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
              (16 * Real.exp (-γ * (R : ℝ)))) := by
            refine le_trans hcmp ?_
            exact mul_le_mul_of_nonneg_left
              (add_le_add hfp_B (mul_le_mul_of_nonneg_left hfp_A hratio_nn))
              (by norm_num)
      _ = (32 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
            Real.exp (-γ * (R : ℝ)) := by
            rw [hρ_eq]; ring
  -- 3. Combine via `sliceConnectedCorrelator_eq_sub_sq` and `|μ₁² - μ₂²| ≤ 2 |μ₁ - μ₂|`
  have hmean_abs : ∀ {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x : Site4D L),
      |wilsonExpectation N L β (zeroSliceSpatialPlaquette x)| ≤ 1 := by
    intro L _ x
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold wilsonExpectation
    rw [abs_div, abs_of_pos hZ_pos, div_le_one hZ_pos]
    calc
      |∫ U : GaugeConfig N L,
          zeroSliceSpatialPlaquette x U * boltzmannWeight β U ∂(configHaar N L)|
          ≤ ∫ U : GaugeConfig N L,
              |zeroSliceSpatialPlaquette x U * boltzmannWeight β U| ∂(configHaar N L) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := configHaar N L)
                (fun U => zeroSliceSpatialPlaquette x U * boltzmannWeight β U)
      _ ≤ ∫ U : GaugeConfig N L, 1 * boltzmannWeight β U ∂(configHaar N L) := by
            refine integral_mono
              ((((continuous_zeroSliceSpatialPlaquette x).mul
                (continuous_boltzmannWeight β)).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) fun U => ?_
            rw [abs_mul, abs_of_pos (boltzmannWeight_pos β U)]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (boltzmannWeight_pos β U))
            unfold zeroSliceSpatialPlaquette
            rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
            exact abs_re_trace_le_dim_of_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp
                (plaquetteHolonomy U (zeroSlicePlaquette12 x)).2).1)
      _ = partitionFunction N L β := by simp [one_mul]; rfl
  rw [sliceConnectedCorrelator_eq_sub_sq β (continuous_zeroSliceSpatialPlaquette x₁) τ,
    sliceConnectedCorrelator_eq_sub_sq β (continuous_zeroSliceSpatialPlaquette x₂) τ]
  set μ₁ : ℝ := wilsonExpectation N L₁ β (zeroSliceSpatialPlaquette x₁)
  set μ₂ : ℝ := wilsonExpectation N L₂ β (zeroSliceSpatialPlaquette x₂)
  set E₁ : ℝ := wilsonExpectation N L₁ β
    (fun U => zeroSliceSpatialPlaquette x₁ U *
      zeroSliceSpatialPlaquette x₁ (timeShiftConfig (τ : ZMod (L₁ 0)) U))
  set E₂ : ℝ := wilsonExpectation N L₂ β
    (fun U => zeroSliceSpatialPlaquette x₂ U *
      zeroSliceSpatialPlaquette x₂ (timeShiftConfig (τ : ZMod (L₂ 0)) U))
  have hμ_sq : |μ₂ ^ 2 - μ₁ ^ 2| ≤ 2 * |μ₁ - μ₂| := by
    have hfac : μ₂ ^ 2 - μ₁ ^ 2 = (μ₁ + μ₂) * (μ₂ - μ₁) := by ring
    rw [hfac, abs_mul, abs_sub_comm μ₂ μ₁]
    have hsum_le : |μ₁ + μ₂| ≤ 2 :=
      le_trans (abs_add_le μ₁ μ₂) (by linarith [hmean_abs x₁, hmean_abs x₂])
    exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
  calc
    |(E₁ - μ₁ ^ 2) - (E₂ - μ₂ ^ 2)|
        = |(E₁ - E₂) + (μ₂ ^ 2 - μ₁ ^ 2)| := by ring_nf
    _ ≤ |E₁ - E₂| + |μ₂ ^ 2 - μ₁ ^ 2| := abs_add_le _ _
    _ ≤ |E₁ - E₂| + 2 * |μ₁ - μ₂| := add_le_add le_rfl hμ_sq
    _ ≤ (32 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) * Real.exp (-γ * (R : ℝ)) +
          2 * ((16 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) * Real.exp (-γ * (R : ℝ))) :=
        add_le_add hprod_diff (mul_le_mul_of_nonneg_left hμ_diff (by norm_num))
    _ = (64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-dobrushinMassGap β * (R : ℝ)) := by
        dsimp only [γ]; ring

/-! ## Section 4: Unique Canonical Infinite-Volume 4D `SU(N)` `ℤ⁴` Connected Spatial-Plaquette Two-Point Correlator -/

/-- **Canonical Infinite-Volume 4D `SU(N)` `ℤ⁴` Connected Spatial-Plaquette Two-Point Correlator**:
Defined directly (with zero choice of subsequence) as the Cauchy limit of `sliceConnectedCorrelator`
along `evenHypercubicTorus k = (2(k + 1))⁴`. -/
noncomputable def infiniteVolumePlaquetteCorrelator (N : ℕ) (β : ℝ) (τ : ℕ) : ℝ :=
  limUnder atTop fun k : ℕ =>
    sliceConnectedCorrelator N (evenHypercubicTorus k) β
      (zeroSliceSpatialPlaquette (fun _ => 0)) τ

theorem tendsto_evenHypercubicTorus_infiniteVolumePlaquetteCorrelator
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) (τ : ℕ) :
    Tendsto
      (fun k : ℕ =>
        sliceConnectedCorrelator N (evenHypercubicTorus k) β
          (zeroSliceSpatialPlaquette (fun _ => 0)) τ)
      atTop
      (nhds (infiniteVolumePlaquetteCorrelator N β τ)) := by
  let u : ℕ → ℝ := fun k =>
    sliceConnectedCorrelator N (evenHypercubicTorus k) β
      (zeroSliceSpatialPlaquette (fun _ => 0)) τ
  set C : ℝ := 64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))
  set m : ℝ := dobrushinMassGap β
  have hm_pos : 0 < m := dobrushinMassGap_pos hβ_pos hβ_lt
  have hexp0 : Tendsto (fun R : ℕ => Real.exp (-m * (R : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
  have hCexp0 : Tendsto (fun R : ℕ => C * Real.exp (-m * (R : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp0
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hCexp0) ε hε
    let R : ℕ := max R₀ 1
    have hR1 : 1 ≤ R := Nat.le_max_right R₀ 1
    have hR_lt : C * Real.exp (-m * (R : ℝ)) < ε := by
      have hdist := hR₀ R (Nat.le_max_left R₀ 1)
      rw [Real.dist_eq, sub_zero] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    refine ⟨R + τ + 1, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    rw [Real.dist_eq]
    have hML₁ : ∀ μ : Fin 4, 2 * R + τ + 3 ≤ evenHypercubicTorus k₁ μ := fun _ => by
      dsimp [evenHypercubicTorus]; omega
    have hML₂ : ∀ μ : Fin 4, 2 * R + τ + 3 ≤ evenHypercubicTorus k₂ μ := fun _ => by
      dsimp [evenHypercubicTorus]; omega
    exact lt_of_le_of_lt
      (abs_sliceConnectedCorrelator_zeroSliceSpatialPlaquette_sub_le
        hN hβ_pos hβ_lt τ hR1 hML₁ hML₂ (fun _ => 0) (fun _ => 0))
      hR_lt
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  unfold infiniteVolumePlaquetteCorrelator
  change Tendsto u atTop (nhds (limUnder atTop u))
  rwa [hg.limUnder_eq]

/-- **Exponential Finite-Volume Error Bound to the Infinite-Volume `ℤ⁴` Spatial-Plaquette Correlator**:
On every finite 4D periodic torus `L` satisfying `∀ μ, 2 * R + τ + 3 ≤ L μ` (`R ≥ 1`,
`0 < β < 1 / 72`, `N ≥ 1`) and at every site `x : Site4D L`,
`|C_{P_{12}}^{(L, x)}(τ) - infiniteVolumePlaquetteCorrelator N β τ| ≤
  (64 * √(72β) / (1 - √(72β))) * exp(-dobrushinMassGap β * R)`. -/
theorem abs_sliceConnectedCorrelator_sub_infiniteVolume_le
    {N : ℕ} (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (τ : ℕ) {R : ℕ} (hR : 1 ≤ R)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hML : ∀ μ, 2 * R + τ + 3 ≤ L μ) (x : Site4D L) :
    |sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) τ -
        infiniteVolumePlaquetteCorrelator N β τ| ≤
      (64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
        Real.exp (-dobrushinMassGap β * (R : ℝ)) := by
  have hlim := tendsto_evenHypercubicTorus_infiniteVolumePlaquetteCorrelator hN hβ_pos hβ_lt τ
  have hdiff_lim :
      Tendsto
        (fun k : ℕ =>
          |sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) τ -
            sliceConnectedCorrelator N (evenHypercubicTorus k) β
              (zeroSliceSpatialPlaquette (fun _ => 0)) τ|)
        atTop
        (nhds |sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) τ -
          infiniteVolumePlaquetteCorrelator N β τ|) :=
    (tendsto_const_nhds.sub hlim).abs
  refine le_of_tendsto hdiff_lim ?_
  filter_upwards [eventually_ge_atTop (R + τ + 1)] with k hk
  have hML₂ : ∀ μ : Fin 4, 2 * R + τ + 3 ≤ evenHypercubicTorus k μ := fun _ => by
    dsimp [evenHypercubicTorus]; omega
  exact abs_sliceConnectedCorrelator_zeroSliceSpatialPlaquette_sub_le
    hN hβ_pos hβ_lt τ hR hML hML₂ x (fun _ => 0)

/-- **Universal Torus-Geometry-Independent Thermodynamic Convergence on `ℤ⁴`**:
Along **every** sequence of 4D periodic tori `Lseq : ℕ → Fin 4 → ℕ` whose four extents diverge
(`∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop` — regardless of anisotropic aspect ratios
or even/odd parity!) and **every** site sequence `xseq : ∀ k, Site4D (Lseq k)`, the finite-volume
connected spatial-plaquette correlators converge (with no subsequence needed) to the unique canonical limit
`infiniteVolumePlaquetteCorrelator N β τ`. -/
theorem tendsto_infiniteVolumePlaquetteCorrelator_of_exhausting
    {N : ℕ} (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k)) (τ : ℕ) :
    Tendsto
      (fun k => sliceConnectedCorrelator N (Lseq k) β (zeroSliceSpatialPlaquette (xseq k)) τ)
      atTop
      (nhds (infiniteVolumePlaquetteCorrelator N β τ)) := by
  set C : ℝ := 64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))
  set m : ℝ := dobrushinMassGap β
  have hm_pos : 0 < m := dobrushinMassGap_pos hβ_pos hβ_lt
  have hexp0 : Tendsto (fun R : ℕ => Real.exp (-m * (R : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
  have hCexp0 : Tendsto (fun R : ℕ => C * Real.exp (-m * (R : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hCexp0) ε hε
  let R : ℕ := max R₀ 1
  have hR1 : 1 ≤ R := Nat.le_max_right R₀ 1
  have hR_lt : C * Real.exp (-m * (R : ℝ)) < ε := by
    have hdist := hR₀ R (Nat.le_max_left R₀ 1)
    rw [Real.dist_eq, sub_zero] at hdist
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hev : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 * R + τ + 3 ≤ Lseq k μ :=
    Filter.eventually_all.mpr fun μ => (hL_top μ).eventually_ge_atTop (2 * R + τ + 3)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K₀, fun k hk => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt
    (abs_sliceConnectedCorrelator_sub_infiniteVolume_le
      hN hβ_pos hβ_lt τ hR1 (hK₀ k hk) (xseq k))
    hR_lt

/-- **Unique Infinite-Volume 4D `SU(N)` (`N ≥ 2`) `ℤ⁴` Connected Spatial-Plaquette Correlator,
All-Order OS Hankel Reflection Positivity, and Exponential Decay (`0 < β < 1 / 72`)**:
For every non-Abelian gauge rank `N ≥ 2` and inverse coupling `0 < β < 1 / 72`, the canonical
infinite-volume 4D `SU(N)` connected spatial-plaquette two-point correlator
`G := infiniteVolumePlaquetteCorrelator N β` on `ℤ⁴` satisfies:
1. **Universal aspect-ratio-independent thermodynamic convergence (uniqueness)**: along **every**
   exhausting 4D torus sequence `Lseq` (`∀ μ, Lseq k μ → ∞`) and site sequence `xseq`,
   `C_{P_{12}}^{(Lseq k, xseq k)}(τ) → G(τ)` without passing to any subsequence;
2. **Strictly positive volume- and `N`-independent decay rate**: `0 < dobrushinMassGap β`;
3. **Non-degenerate infinite-volume zero-time variance**:
   `0 < e^{-12β} * haarTraceVariance N ≤ G(0) ≤ 1`;
4. **Full all-order Osterwalder–Schrader Hankel reflection positivity, monotone even-time decay,
   and three-point log-convexity**: `IsHankelPositiveCorrelator G`,
   `IsHankelPositiveCorrelator (fun t => G (2 * t))`, `IsContinuumOSCorrelator (fun t => G (2 * t))`,
   and `Antitone (fun t => G (2 * t))`;
5. **Exponential clustering across all Euclidean separations `τ ≥ 1`**:
   `∀ τ ≥ 1, |G(τ)| ≤ (64 √(72β) / (1 - √(72β))) * exp(-dobrushinMassGap β * τ)`, and
   `Tendsto G atTop (nhds 0)`. -/
theorem unique_infiniteVolume_zeroSlicePlaquette_massGap
    {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) :
    (∀ (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)],
      (∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop) →
      ∀ (xseq : ∀ k, Site4D (Lseq k)) (τ : ℕ),
        Tendsto
          (fun k => sliceConnectedCorrelator N (Lseq k) β (zeroSliceSpatialPlaquette (xseq k)) τ)
          atTop
          (nhds (infiniteVolumePlaquetteCorrelator N β τ))) ∧
    0 < dobrushinMassGap β ∧
    0 < Real.exp (-12 * β) * haarTraceVariance N ∧
    Real.exp (-12 * β) * haarTraceVariance N ≤ infiniteVolumePlaquetteCorrelator N β 0 ∧
    infiniteVolumePlaquetteCorrelator N β 0 ≤ 1 ∧
    IsHankelPositiveCorrelator (infiniteVolumePlaquetteCorrelator N β) ∧
    IsHankelPositiveCorrelator (fun t => infiniteVolumePlaquetteCorrelator N β (2 * t)) ∧
    IsContinuumOSCorrelator (fun t => infiniteVolumePlaquetteCorrelator N β (2 * t)) ∧
    Antitone (fun t => infiniteVolumePlaquetteCorrelator N β (2 * t)) ∧
    (∀ τ : ℕ, 1 ≤ τ →
      |infiniteVolumePlaquetteCorrelator N β τ| ≤
        (64 * Real.sqrt (72 * β) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-dobrushinMassGap β * (τ : ℝ))) ∧
    Tendsto (infiniteVolumePlaquetteCorrelator N β) atTop (nhds 0) := by
  have hN1 : 1 ≤ N := by omega
  have hM_top : Tendsto (fun k : ℕ => k + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  have hprops := infiniteVolume_zeroSlicePlaquette_massGap_of_tendsto
    hN hβ_pos hβ_lt
    evenHypercubicTorus
    (fun k _ => by dsimp [evenHypercubicTorus]; omega)
    (fun k => k + 1)
    (fun _ => rfl)
    hM_top
    (fun _ _ => 0)
    (tendsto_evenHypercubicTorus_infiniteVolumePlaquetteCorrelator hN1 hβ_pos hβ_lt)
  exact ⟨fun Lseq _ hL_top xseq τ =>
    tendsto_infiniteVolumePlaquetteCorrelator_of_exhausting hN1 hβ_pos hβ_lt Lseq hL_top xseq τ,
    hprops⟩

/-! ## Section 5: Universal `C⁰` Local Zero-Slice Observables on `ℤ⁴` and Self-Improved Unit-Prefactor `L²(ℋ_OS)` Spectral-Gap Contraction (`m(β) = -ln(72β)`) -/

/-- **Continuous Gauge-Invariant Local Zero-Slice Spatial Box Observable on `Lbox S`**:
Captures any `C⁰` continuous `SU(N)` gauge-invariant zero-slice (`t = 0`) spatial observable
supported strictly inside a finite spatial box of side `S` without periodic boundary wrap-around
(`(e.1 e.2).val + 1 < S`). Requires **zero differentiability**, accommodating arbitrary continuous
class functions, multi-plaquette spatial Wilson loops, and finite-box spatial-plaquette
wavepackets of arbitrary spatial extent `S`. -/
structure IsLocalZeroSliceBoxObservable {N S : ℕ} [NeZero S]
    (Φ : GaugeConfig N (Lbox S) → ℝ) : Prop where
  continuous : Continuous Φ
  gaugeInvariant : ∀ (g : Site4D (Lbox S) → SUN N) (W : GaugeConfig N (Lbox S)),
    Φ (gaugeTransform g W) = Φ W
  zeroSliceNonWrap : ∀ W₁ W₂ : GaugeConfig N (Lbox S),
    (∀ e : Link4D (Lbox S), e.1 0 = 0 → e.2 ≠ 0 → (e.1 e.2).val + 1 < S → W₁ e = W₂ e) →
      Φ W₁ = Φ W₂

theorem IsLocalZeroSliceBoxObservable.add {N S : ℕ} [NeZero S]
    {Φ Ψ : GaugeConfig N (Lbox S) → ℝ}
    (hΦ : IsLocalZeroSliceBoxObservable Φ) (hΨ : IsLocalZeroSliceBoxObservable Ψ) :
    IsLocalZeroSliceBoxObservable (fun W => Φ W + Ψ W) where
  continuous := hΦ.continuous.add hΨ.continuous
  gaugeInvariant g W := by rw [hΦ.gaugeInvariant g W, hΨ.gaugeInvariant g W]
  zeroSliceNonWrap W₁ W₂ h := by
    rw [hΦ.zeroSliceNonWrap W₁ W₂ h, hΨ.zeroSliceNonWrap W₁ W₂ h]

theorem IsLocalZeroSliceBoxObservable.const_mul {N S : ℕ} [NeZero S]
    (c : ℝ) {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : IsLocalZeroSliceBoxObservable Φ) :
    IsLocalZeroSliceBoxObservable (fun W => c * Φ W) where
  continuous := continuous_const.mul hΦ.continuous
  gaugeInvariant g W := by rw [hΦ.gaugeInvariant g W]
  zeroSliceNonWrap W₁ W₂ h := by rw [hΦ.zeroSliceNonWrap W₁ W₂ h]

/-- Canonical lift of a finite-box zero-slice observable `Φ : GaugeConfig N (Lbox S) → ℝ` to an
ambient 4D periodic torus `L` anchored at `(0, x₁, x₂, x₃)`. -/
def liftLocalZeroSliceObservable {N S : ℕ} {L : Fin 4 → ℕ}
    (Φ : GaugeConfig N (Lbox S) → ℝ) (x : Site4D L) (U : GaugeConfig N L) : ℝ :=
  Φ (restrictToBox (Function.update x 0 0) U)

theorem continuous_liftLocalZeroSliceObservable {N S : ℕ} [NeZero S]
    {L : Fin 4 → ℕ} {Φ : GaugeConfig N (Lbox S) → ℝ}
    (hΦ : IsLocalZeroSliceBoxObservable Φ) (x : Site4D L) :
    Continuous (liftLocalZeroSliceObservable Φ x) :=
  hΦ.continuous.comp (continuous_restrictToBox (Function.update x 0 0))

private theorem embedBoxSite_shiftSite_dir {S : ℕ} [NeZero S]
    {L : Fin 4 → ℕ} (x₀ : Site4D L) {y : Site4D (Lbox S)} {μ : Fin 4}
    (hyμ : (y μ).val + 1 < S) :
    embedBoxSite L x₀ (shiftSite y μ) = shiftSite (embedBoxSite L x₀ y) μ := by
  ext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [embedBoxSite, shiftSite, Function.update_self]
    have hval : (y ρ + 1).val = (y ρ).val + 1 := by
      have hcast : y ρ + 1 = (((y ρ).val + 1 : ℕ) : ZMod S) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hcast]
      exact ZMod.val_natCast_of_lt hyμ
    rw [hval, Nat.cast_add, Nat.cast_one, add_assoc]
  · simp [embedBoxSite, shiftSite, h]

theorem isZeroSliceSpatialObservable_liftLocalZeroSliceObservable {N S : ℕ} [NeZero S]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {Φ : GaugeConfig N (Lbox S) → ℝ}
    (hΦ : IsLocalZeroSliceBoxObservable Φ) (x : Site4D L) :
    IsZeroSliceSpatialObservable (liftLocalZeroSliceObservable Φ x) := by
  intro U₁ U₂ heq
  unfold liftLocalZeroSliceObservable
  refine hΦ.zeroSliceNonWrap _ _ fun e he0 heμ _ => ?_
  dsimp only [restrictToBox, embedBoxLink]
  refine heq _ heμ ?_
  simp only [embedBoxSite, he0, ZMod.val_zero, Nat.cast_zero, Function.update_self, add_zero]

theorem liftLocalZeroSliceObservable_gaugeTransform {N S : ℕ} [NeZero S]
    {L : Fin 4 → ℕ} {Φ : GaugeConfig N (Lbox S) → ℝ}
    (hΦ : IsLocalZeroSliceBoxObservable Φ) (x : Site4D L)
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    liftLocalZeroSliceObservable Φ x (gaugeTransform g U) =
      liftLocalZeroSliceObservable Φ x U := by
  unfold liftLocalZeroSliceObservable
  let x₀ : Site4D L := Function.update x 0 0
  let gBox : Site4D (Lbox S) → SUN N := fun y => g (embedBoxSite L x₀ y)
  rw [← hΦ.gaugeInvariant gBox (restrictToBox x₀ U)]
  refine hΦ.zeroSliceNonWrap _ _ fun ⟨y, μ⟩ _ _ hyμ => ?_
  dsimp only [restrictToBox, embedBoxLink, gaugeTransform, gBox]
  rw [embedBoxSite_shiftSite_dir x₀ hyμ]

/-- Concrete witness 1: single-plane `(1, 2)` zero-slice spatial plaquette on `Lbox 2`. -/
theorem isLocalZeroSliceBoxObservable_spatialPlaquette (N : ℕ) :
    IsLocalZeroSliceBoxObservable
      (zeroSliceSpatialPlaquette (N := N) (0 : Site4D (Lbox 2))) where
  continuous := continuous_zeroSliceSpatialPlaquette 0
  gaugeInvariant g W := zeroSliceSpatialPlaquette_gaugeTransform 0 g W
  zeroSliceNonWrap W₁ W₂ h := by
    unfold zeroSliceSpatialPlaquette zeroSlicePlaquette12 plaquetteHolonomy
    dsimp only
    have h0 : Function.update (0 : Site4D (Lbox 2)) 0 0 = 0 := by
      ext ρ; by_cases hρ : ρ = 0 <;> simp [hρ]
    rw [h0]
    have hl1 : W₁ (0, 1) = W₂ (0, 1) :=
      h (0, 1) rfl (by decide) (by change (0 : ZMod 2).val + 1 < 2; decide)
    have hl2 : W₁ (shiftSite 0 1, 2) = W₂ (shiftSite 0 1, 2) :=
      h (shiftSite 0 1, 2) (by simp [shiftSite]) (by decide)
        (by change (0 : ZMod 2).val + 1 < 2; decide)
    have hl3 : W₁ (shiftSite 0 2, 1) = W₂ (shiftSite 0 2, 1) :=
      h (shiftSite 0 2, 1) (by simp [shiftSite]) (by decide)
        (by change (0 : ZMod 2).val + 1 < 2; decide)
    have hl4 : W₁ (0, 2) = W₂ (0, 2) :=
      h (0, 2) rfl (by decide) (by change (0 : ZMod 2).val + 1 < 2; decide)
    rw [hl1, hl2, hl3, hl4]

theorem liftLocalZeroSliceObservable_spatialPlaquette_eq {N : ℕ}
    {L : Fin 4 → ℕ} (x : Site4D L) :
    liftLocalZeroSliceObservable
      (zeroSliceSpatialPlaquette (N := N) (0 : Site4D (Lbox 2))) x =
      zeroSliceSpatialPlaquette x := by
  funext U
  unfold liftLocalZeroSliceObservable zeroSliceSpatialPlaquette zeroSlicePlaquette12
    plaquetteHolonomy restrictToBox embedBoxLink
  dsimp only
  have h0 : Function.update (0 : Site4D (Lbox 2)) 0 0 = 0 := by
    ext ρ; by_cases hρ : ρ = 0 <;> simp [hρ]
  rw [h0]
  have hemb0 : embedBoxSite L (Function.update x 0 0) (0 : Site4D (Lbox 2)) =
      Function.update x 0 0 := by
    ext ρ; simp [embedBoxSite]
  have hy_lt : ∀ ρ : Fin 4, ((0 : Site4D (Lbox 2)) ρ).val + 1 < 2 := fun _ => by
    change (0 : ZMod 2).val + 1 < 2; decide
  rw [embedBoxSite_shiftSite (Function.update x 0 0) hy_lt 1,
    embedBoxSite_shiftSite (Function.update x 0 0) hy_lt 2, hemb0]

/-- Concrete witness 2: `S₃`-symmetric spatial plaquette on `Lbox 2`. -/
theorem isLocalZeroSliceBoxObservable_cubicScalarPlaquette (N : ℕ) :
    IsLocalZeroSliceBoxObservable
      (zeroSliceCubicScalarPlaquette (N := N) (0 : Site4D (Lbox 2))) where
  continuous := continuous_zeroSliceCubicScalarPlaquette 0
  gaugeInvariant g W := zeroSliceCubicScalarPlaquette_gaugeTransform 0 g W
  zeroSliceNonWrap W₁ W₂ h := by
    unfold zeroSliceCubicScalarPlaquette
    congr 1
    refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ => ?_
    unfold zeroSliceSpatialPlanePlaquette plaquetteHolonomy
    dsimp only
    have h0 : Function.update (0 : Site4D (Lbox 2)) 0 0 = 0 := by
      ext ρ; by_cases hρ : ρ = 0 <;> simp [hρ]
    rw [h0]
    have hne_ab : a.succ ≠ b.succ := ne_of_lt (Fin.succ_lt_succ_iff.mpr hab)
    have hl1 : W₁ (0, a.succ) = W₂ (0, a.succ) :=
      h (0, a.succ) rfl (Fin.succ_ne_zero a) (by change (0 : ZMod 2).val + 1 < 2; decide)
    have hl2 : W₁ (shiftSite 0 a.succ, b.succ) = W₂ (shiftSite 0 a.succ, b.succ) :=
      h (shiftSite 0 a.succ, b.succ)
        (by simp [shiftSite, Function.update_of_ne (Fin.succ_ne_zero a).symm])
        (Fin.succ_ne_zero b)
        (by
          simp only [shiftSite, Function.update_of_ne hne_ab.symm]
          change (0 : ZMod 2).val + 1 < 2; decide)
    have hl3 : W₁ (shiftSite 0 b.succ, a.succ) = W₂ (shiftSite 0 b.succ, a.succ) :=
      h (shiftSite 0 b.succ, a.succ)
        (by simp [shiftSite, Function.update_of_ne (Fin.succ_ne_zero b).symm])
        (Fin.succ_ne_zero a)
        (by
          simp only [shiftSite, Function.update_of_ne hne_ab]
          change (0 : ZMod 2).val + 1 < 2; decide)
    have hl4 : W₁ (0, b.succ) = W₂ (0, b.succ) :=
      h (0, b.succ) rfl (Fin.succ_ne_zero b) (by change (0 : ZMod 2).val + 1 < 2; decide)
    rw [hl1, hl2, hl3, hl4]

theorem liftLocalZeroSliceObservable_cubicScalarPlaquette_eq {N : ℕ}
    {L : Fin 4 → ℕ} (x : Site4D L) :
    liftLocalZeroSliceObservable
      (zeroSliceCubicScalarPlaquette (N := N) (0 : Site4D (Lbox 2))) x =
      zeroSliceCubicScalarPlaquette x := by
  funext U
  unfold liftLocalZeroSliceObservable zeroSliceCubicScalarPlaquette
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold zeroSliceSpatialPlanePlaquette plaquetteHolonomy restrictToBox embedBoxLink
  dsimp only
  have h0 : Function.update (0 : Site4D (Lbox 2)) 0 0 = 0 := by
    ext ρ; by_cases hρ : ρ = 0 <;> simp [hρ]
  rw [h0]
  have hemb0 : embedBoxSite L (Function.update x 0 0) (0 : Site4D (Lbox 2)) =
      Function.update x 0 0 := by
    ext ρ; simp [embedBoxSite]
  have hy_lt : ∀ ρ : Fin 4, ((0 : Site4D (Lbox 2)) ρ).val + 1 < 2 := fun _ => by
    change (0 : ZMod 2).val + 1 < 2; decide
  rw [embedBoxSite_shiftSite (Function.update x 0 0) hy_lt q.1.1.succ,
    embedBoxSite_shiftSite (Function.update x 0 0) hy_lt q.1.2.succ, hemb0]

/-- Supremum norm `sup_W |Φ W|` and total link oscillation sum `∑_{e₀} linkOsc e₀ Φ` on `Lbox S`. -/
noncomputable def localBoxSupNorm {N S : ℕ} (Φ : GaugeConfig N (Lbox S) → ℝ) : ℝ :=
  sSup (Set.range fun W => |Φ W|)

noncomputable def localBoxOscSum {N S : ℕ} [NeZero S] (Φ : GaugeConfig N (Lbox S) → ℝ) : ℝ :=
  ∑ e₀ : Link4D (Lbox S), linkOsc e₀ Φ

private theorem abs_le_localBoxSupNorm {N S : ℕ}
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : Continuous Φ) (W : GaugeConfig N (Lbox S)) :
    |Φ W| ≤ localBoxSupNorm Φ :=
  le_csSup (isCompact_range hΦ.abs).bddAbove ⟨W, rfl⟩

private theorem localBoxSupNorm_nonneg {N S : ℕ}
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : Continuous Φ) :
    0 ≤ localBoxSupNorm Φ :=
  le_trans (abs_nonneg (Φ (fun _ => 1))) (abs_le_localBoxSupNorm hΦ (fun _ => 1))

private theorem localBoxOscSum_nonneg {N S : ℕ} [NeZero S]
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : Continuous Φ) :
    0 ≤ localBoxOscSum Φ :=
  Finset.sum_nonneg fun e₀ _ => linkOsc_nonneg e₀ hΦ

private theorem sum_linkOsc_liftLocalZeroSliceObservable_le {N S : ℕ} [NeZero S]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hSL : ∀ μ, S ≤ L μ)
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : IsLocalZeroSliceBoxObservable Φ) (x : Site4D L) :
    ∑ e ∈ sliceSpatialLinks L 0, linkOsc e (liftLocalZeroSliceObservable Φ x) ≤
      localBoxOscSum Φ := by
  let x₀ : Site4D L := Function.update x 0 0
  have hc_lift : Continuous (liftLocalZeroSliceObservable Φ x) :=
    continuous_liftLocalZeroSliceObservable hΦ x
  have hinj : Function.Injective (embedBoxLink (M := S) L x₀) :=
    embedBoxLink_injective x₀ hSL
  let Im : Finset (Link4D L) := Finset.univ.image (embedBoxLink (M := S) L x₀)
  have hzero_out : ∀ e : Link4D L, e ∉ Im → linkOsc e (liftLocalZeroSliceObservable Φ x) = 0 := by
    intro e he_not
    refine linkOsc_eq_zero_of_indep e hc_lift fun U V₁ V₂ => ?_
    unfold liftLocalZeroSliceObservable
    congr 1
    funext e₀
    have hne : embedBoxLink L x₀ e₀ ≠ e := fun h =>
      he_not (Finset.mem_image.mpr ⟨e₀, Finset.mem_univ e₀, h⟩)
    simp [restrictToBox, x₀, hne]
  have hle_im : ∀ e₀ : Link4D (Lbox S),
      linkOsc (embedBoxLink L x₀ e₀) (liftLocalZeroSliceObservable Φ x) ≤ linkOsc e₀ Φ := by
    intro e₀
    rw [linkOsc_le_iff _ hc_lift (linkOsc_nonneg e₀ hΦ.continuous)]
    intro U V₁ V₂
    unfold liftLocalZeroSliceObservable
    change |Φ (restrictToBox x₀ (Function.update U (embedBoxLink L x₀ e₀) V₁)) -
        Φ (restrictToBox x₀ (Function.update U (embedBoxLink L x₀ e₀) V₂))| ≤ _
    rw [restrictToBox_update x₀ hSL U e₀ V₁, restrictToBox_update x₀ hSL U e₀ V₂]
    exact abs_sub_update_le_linkOsc e₀ hΦ.continuous (restrictToBox x₀ U) V₁ V₂
  calc
    ∑ e ∈ sliceSpatialLinks L 0, linkOsc e (liftLocalZeroSliceObservable Φ x)
        ≤ ∑ e : Link4D L, linkOsc e (liftLocalZeroSliceObservable Φ x) :=
          Finset.sum_le_univ_sum_of_nonneg fun e => linkOsc_nonneg e hc_lift
    _ = ∑ e ∈ Im, linkOsc e (liftLocalZeroSliceObservable Φ x) := by
          refine (Finset.sum_subset (Finset.subset_univ Im) fun e _ he => ?_).symm
          exact hzero_out e he
    _ = ∑ e₀ : Link4D (Lbox S),
          linkOsc (embedBoxLink L x₀ e₀) (liftLocalZeroSliceObservable Φ x) :=
          Finset.sum_image fun a _ b _ hab => hinj hab
    _ ≤ ∑ e₀ : Link4D (Lbox S), linkOsc e₀ Φ :=
          Finset.sum_le_sum fun e₀ _ => hle_im e₀

/-- Connected two-point slice cross-correlator `Cov_{N, L, β}(O₁, O₂ ∘ θ_τ)`. -/
noncomputable def sliceConnectedCrossCorrelator (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (O₁ O₂ : GaugeConfig N L → ℝ) (τ : ℕ) : ℝ :=
  wilsonExpectation N L β (fun U =>
    (O₁ U - wilsonExpectation N L β O₁) *
      (O₂ (timeShiftConfig (τ : ZMod (L 0)) U) - wilsonExpectation N L β O₂))

theorem sliceConnectedCrossCorrelator_self (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (O : GaugeConfig N L → ℝ) (τ : ℕ) :
    sliceConnectedCrossCorrelator N L β O O τ = sliceConnectedCorrelator N L β O τ :=
  rfl

private theorem sliceConnectedCrossCorrelator_eq_sub_mul {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {O₁ O₂ : GaugeConfig N L → ℝ} (hO₁ : Continuous O₁) (hO₂ : Continuous O₂) (τ : ℕ) :
    sliceConnectedCrossCorrelator N L β O₁ O₂ τ =
      wilsonExpectation N L β (fun U => O₁ U * O₂ (timeShiftConfig (τ : ZMod (L 0)) U)) -
        wilsonExpectation N L β O₁ * wilsonExpectation N L β O₂ := by
  set μ₁ := wilsonExpectation N L β O₁
  set μ₂ := wilsonExpectation N L β O₂
  have hO₂t : Continuous (fun U : GaugeConfig N L => O₂ (timeShiftConfig (τ : ZMod (L 0)) U)) :=
    hO₂.comp (continuous_timeShiftConfig _)
  have hexp :
      (fun U : GaugeConfig N L =>
        (O₁ U - μ₁) * (O₂ (timeShiftConfig (τ : ZMod (L 0)) U) - μ₂)) =
      fun U =>
        (O₁ U * O₂ (timeShiftConfig (τ : ZMod (L 0)) U) + (-μ₂) * O₁ U) +
          ((-μ₁) * O₂ (timeShiftConfig (τ : ZMod (L 0)) U) + μ₁ * μ₂) := by
    funext U; ring
  unfold sliceConnectedCrossCorrelator
  change wilsonExpectation N L β
    (fun U => (O₁ U - μ₁) * (O₂ (timeShiftConfig (τ : ZMod (L 0)) U) - μ₂)) = _
  rw [hexp,
    wilsonExpectation_add β
      (f := fun U => O₁ U * O₂ (timeShiftConfig (τ : ZMod (L 0)) U) + (-μ₂) * O₁ U)
      (g := fun U => (-μ₁) * O₂ (timeShiftConfig (τ : ZMod (L 0)) U) + μ₁ * μ₂)
      ((hO₁.mul hO₂t).add (continuous_const.mul hO₁))
      ((continuous_const.mul hO₂t).add continuous_const),
    wilsonExpectation_add β
      (f := fun U => O₁ U * O₂ (timeShiftConfig (τ : ZMod (L 0)) U))
      (g := fun U => (-μ₂) * O₁ U)
      (hO₁.mul hO₂t) (continuous_const.mul hO₁),
    wilsonExpectation_add β
      (f := fun U => (-μ₁) * O₂ (timeShiftConfig (τ : ZMod (L 0)) U))
      (g := fun _ => μ₁ * μ₂)
      (continuous_const.mul hO₂t) continuous_const,
    wilsonExpectation_const_mul, wilsonExpectation_const_mul,
    wilsonExpectation_const, wilsonExpectation_timeShiftConfig]
  ring

private theorem sliceConnectedCrossCorrelator_even_symm {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    {O₁ O₂ : GaugeConfig N L → ℝ}
    (hO₁ : IsZeroSliceSpatialObservable O₁) (hO₂ : IsZeroSliceSpatialObservable O₂) (τ : ℕ) :
    sliceConnectedCrossCorrelator N L β O₁ O₂ τ =
      sliceConnectedCrossCorrelator N L β O₂ O₁ τ := by
  set μ₁ := wilsonExpectation N L β O₁
  set μ₂ := wilsonExpectation N L β O₂
  let f : GaugeConfig N L → ℝ := fun U =>
    (O₁ U - μ₁) * (O₂ (timeShiftConfig (τ : ZMod (L 0)) U) - μ₂)
  have hrefl_int :
      wilsonExpectation N L β f = wilsonExpectation N L β (fun U => f (siteReflectConfig U)) := by
    unfold wilsonExpectation
    congr 1
    have hmp := measurePreserving_siteReflectConfig N L
    rw [← hmp.integral_comp' (fun U => f U * boltzmannWeight β U)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    change f (siteReflectConfig U) * Real.exp (-wilsonAction β (siteReflectConfig U)) =
      f (siteReflectConfig U) * Real.exp (-wilsonAction β U)
    rw [wilsonAction_siteReflectConfig]
  have hrefl_pt :
      (fun U : GaugeConfig N L => f (siteReflectConfig U)) =
        fun U => (O₁ U - μ₁) * (O₂ (timeShiftConfig (-(τ : ZMod (L 0))) U) - μ₂) := by
    funext U
    dsimp only [f]
    have hshift :
        timeShiftConfig (τ : ZMod (L 0)) (siteReflectConfig U) =
          siteReflectConfig (timeShiftConfig (-(τ : ZMod (L 0))) U) := by
      rw [siteReflectConfig_timeShiftConfig, neg_neg]
    rw [hO₁.siteReflectConfig_eq heven U, hshift,
      hO₂.siteReflectConfig_eq heven (timeShiftConfig (-(τ : ZMod (L 0))) U)]
  unfold sliceConnectedCrossCorrelator
  change wilsonExpectation N L β f = _
  rw [hrefl_int, hrefl_pt,
    ← wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0))
      (fun U => (O₁ U - μ₁) * (O₂ (timeShiftConfig (-(τ : ZMod (L 0))) U) - μ₂))]
  congr 1
  funext U
  rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero, mul_comm]

private theorem linkOsc_mul_le_weighted {N M : ℕ} [NeZero M]
    (e : Link4D (Lbox M)) {f g : GaugeConfig N (Lbox M) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    {Bf Bg : ℝ} (hBf : ∀ W, |f W| ≤ Bf) (hBg : ∀ W, |g W| ≤ Bg) :
    linkOsc e (fun W => f W * g W) ≤ Bg * linkOsc e f + Bf * linkOsc e g := by
  have hBf_nn : 0 ≤ Bf := le_trans (abs_nonneg (f (fun _ => 1))) (hBf _)
  have hBg_nn : 0 ≤ Bg := le_trans (abs_nonneg (g (fun _ => 1))) (hBg _)
  rw [linkOsc_le_iff e (F := fun W => f W * g W) (hf.mul hg)
    (add_nonneg (mul_nonneg hBg_nn (linkOsc_nonneg e hf))
      (mul_nonneg hBf_nn (linkOsc_nonneg e hg)))]
  intro W V₁ V₂
  let W₁ := Function.update W e V₁
  let W₂ := Function.update W e V₂
  calc
    |f W₁ * g W₁ - f W₂ * g W₂|
        = |(f W₁ - f W₂) * g W₁ + f W₂ * (g W₁ - g W₂)| := by ring_nf
    _ ≤ |(f W₁ - f W₂) * g W₁| + |f W₂ * (g W₁ - g W₂)| := abs_add_le _ _
    _ = |g W₁| * |f W₁ - f W₂| + |f W₂| * |g W₁ - g W₂| := by
        rw [abs_mul, abs_mul, mul_comm |f W₁ - f W₂|]
    _ ≤ Bg * linkOsc e f + Bf * linkOsc e g :=
        add_le_add
          (mul_le_mul (hBg W₁) (abs_sub_update_le_linkOsc e hf W V₁ V₂) (abs_nonneg _) hBg_nn)
          (mul_le_mul (hBf W₂) (abs_sub_update_le_linkOsc e hg W V₁ V₂) (abs_nonneg _) hBf_nn)

private def yLocalAnchor (R S τ δt : ℕ) : Site4D (Lbox (2 * R + S + τ + 2)) :=
  Function.update (fun _ : Fin 4 => ((R + 1 : ℕ) : ZMod (2 * R + S + τ + 2)))
    0 (((R + 1 + δt : ℕ) : ZMod (2 * R + S + τ + 2)))

private theorem localBoxEmbed_osc_bounds {N S : ℕ} [NeZero S]
    (R τ δt : ℕ) (hR : 1 ≤ R) (hδt : δt ≤ τ)
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : IsLocalZeroSliceBoxObservable Φ)
    {γ : ℝ} (hγ_nn : 0 ≤ γ) :
    haveI : NeZero (2 * R + S + τ + 2) := ⟨by omega⟩
    let f : GaugeConfig N (Lbox (2 * R + S + τ + 2)) → ℝ :=
      fun W => Φ (restrictToBox (yLocalAnchor R S τ δt) W)
    (∑ b ∈ (Finset.univ : Finset (Link4D (Lbox (2 * R + S + τ + 2)))).filter
        (fun e => ¬IsInteriorBoxLink e), linkOsc b f = 0) ∧
    (∑ e ∈ (Finset.univ : Finset (Link4D (Lbox (2 * R + S + τ + 2)))).filter
        (fun e => IsInteriorBoxLink e),
        Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e f ≤
      localBoxOscSum Φ * Real.exp (-γ * (R : ℝ))) := by
  have : NeZero (2 * R + S + τ + 2) := ⟨by omega⟩
  have hS1 : 1 ≤ S := Nat.pos_of_ne_zero (NeZero.ne S)
  set M : ℕ := 2 * R + S + τ + 2
  let yA : Site4D (Lbox M) := yLocalAnchor R S τ δt
  let f : GaugeConfig N (Lbox M) → ℝ := fun W => Φ (restrictToBox yA W)
  have hf_cont : Continuous f := hΦ.continuous.comp (continuous_restrictToBox yA)
  have hSM : ∀ μ : Fin 4, S ≤ Lbox M μ := fun _ => by dsimp [Lbox, M]; omega
  have hinj : Function.Injective (embedBoxLink (M := S) (Lbox M) yA) :=
    embedBoxLink_injective yA hSM
  let S0 : Finset (Link4D (Lbox S)) :=
    Finset.univ.filter fun e₀ : Link4D (Lbox S) => e₀.1 0 = 0 ∧ e₀.2 ≠ 0
  let Im : Finset (Link4D (Lbox M)) := S0.image (embedBoxLink (M := S) (Lbox M) yA)
  have hzero_out : ∀ e : Link4D (Lbox M), e ∉ Im → linkOsc e f = 0 := by
    intro e he_not
    refine linkOsc_eq_zero_of_indep e hf_cont fun W V₁ V₂ => ?_
    dsimp only [f]
    refine hΦ.zeroSliceNonWrap _ _ fun e₀ he₀0 he₀μ _ => ?_
    have hmem : e₀ ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀0, he₀μ⟩
    have hne : embedBoxLink (Lbox M) yA e₀ ≠ e := fun h =>
      he_not (Finset.mem_image.mpr ⟨e₀, hmem, h⟩)
    simp [restrictToBox, hne]
  have hdist : ∀ e ∈ Im, R ≤ boxBoundaryDist e.1 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rcases (Finset.mem_filter.mp he₀).2 with ⟨he₀0, _⟩
    unfold boxBoundaryDist
    rw [Finset.le_inf'_iff]
    intro ρ _
    by_cases hρ : ρ = 0
    · subst hρ
      have hv : (embedBoxSite (Lbox M) yA e₀.1 0).val = R + 1 + δt := by
        simp only [embedBoxSite, yA, yLocalAnchor, Function.update_self, he₀0, ZMod.val_zero,
          Nat.cast_zero, add_zero]
        exact ZMod.val_natCast_of_lt (by omega : R + 1 + δt < M)
      dsimp only [embedBoxLink]; rw [hv]; dsimp [M]; omega
    · have he₀_lt : (e₀.1 ρ).val < S := ZMod.val_lt (e₀.1 ρ)
      have hv : (embedBoxSite (Lbox M) yA e₀.1 ρ).val = R + 1 + (e₀.1 ρ).val := by
        simp only [embedBoxSite, yA, yLocalAnchor, Function.update_of_ne hρ, ← Nat.cast_add]
        exact ZMod.val_natCast_of_lt (by omega : R + 1 + (e₀.1 ρ).val < M)
      dsimp only [embedBoxLink]; rw [hv]; dsimp [M]; omega
  have hIm_int : ∀ e ∈ Im, IsInteriorBoxLink e := fun e he =>
    (isInteriorBoxLink_iff_pos_boxBoundaryDist e).mpr (le_trans hR (hdist e he))
  have hle_im : ∀ e₀ : Link4D (Lbox S),
      linkOsc (embedBoxLink (Lbox M) yA e₀) f ≤ linkOsc e₀ Φ := by
    intro e₀
    rw [linkOsc_le_iff _ hf_cont (linkOsc_nonneg e₀ hΦ.continuous)]
    intro W V₁ V₂
    dsimp only [f]
    rw [restrictToBox_update yA hSM W e₀ V₁, restrictToBox_update yA hSM W e₀ V₂]
    exact abs_sub_update_le_linkOsc e₀ hΦ.continuous (restrictToBox yA W) V₁ V₂
  refine ⟨?_, ?_⟩
  · refine Finset.sum_eq_zero fun b hb => hzero_out b fun hmem => ?_
    exact (Finset.mem_filter.mp hb).2 (hIm_int b hmem)
  · have hsub : Im ⊆
        (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e) :=
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ e, hIm_int e he⟩
    rw [← Finset.sum_subset hsub]
    · calc
        ∑ e ∈ Im, Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e f
            ≤ ∑ e ∈ Im, Real.exp (-γ * (R : ℝ)) * linkOsc e f := by
              refine Finset.sum_le_sum fun e he => ?_
              have hdr : (R : ℝ) ≤ (boxBoundaryDist e.1 : ℝ) := by exact_mod_cast hdist e he
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (by nlinarith))
                (linkOsc_nonneg e hf_cont)
        _ = Real.exp (-γ * (R : ℝ)) * ∑ e ∈ Im, linkOsc e f := (Finset.mul_sum _ _ _).symm
        _ = Real.exp (-γ * (R : ℝ)) *
              ∑ e₀ ∈ S0, linkOsc (embedBoxLink (Lbox M) yA e₀) f := by
            rw [Finset.sum_image fun a _ b _ hab => hinj hab]
        _ ≤ Real.exp (-γ * (R : ℝ)) * ∑ e₀ ∈ S0, linkOsc e₀ Φ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun e₀ _ => hle_im e₀)
              (le_of_lt (Real.exp_pos _))
        _ ≤ Real.exp (-γ * (R : ℝ)) * localBoxOscSum Φ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun e₀ => linkOsc_nonneg e₀ hΦ.continuous)
              (le_of_lt (Real.exp_pos _))
        _ = localBoxOscSum Φ * Real.exp (-γ * (R : ℝ)) := mul_comm _ _
    · intro e _ he_not
      rw [hzero_out e he_not, mul_zero]

private theorem localBoxEmbed_restrict_eq {N S : ℕ} [NeZero S]
    (R τ : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : IsLocalZeroSliceBoxObservable Φ)
    (x : Site4D L) (U : GaugeConfig N L) :
    haveI : NeZero (2 * R + S + τ + 2) := ⟨by have := Nat.pos_of_ne_zero (NeZero.ne S); omega⟩
    Φ (restrictToBox (yLocalAnchor R S τ 0) (restrictToBox (boxAnchor R x) U)) =
      liftLocalZeroSliceObservable Φ x U ∧
    Φ (restrictToBox (yLocalAnchor R S τ τ) (restrictToBox (boxAnchor R x) U)) =
      liftLocalZeroSliceObservable Φ x (timeShiftConfig (τ : ZMod (L 0)) U) := by
  have hS1 : 1 ≤ S := Nat.pos_of_ne_zero (NeZero.ne S)
  have : NeZero (2 * R + S + τ + 2) := ⟨by omega⟩
  set M : ℕ := 2 * R + S + τ + 2
  refine ⟨?_, ?_⟩
  · unfold liftLocalZeroSliceObservable
    refine hΦ.zeroSliceNonWrap _ _ fun ⟨z, μ⟩ hz0 _ _ => ?_
    dsimp only at hz0
    dsimp only [restrictToBox, embedBoxLink]
    congr 1; refine Prod.ext ?_ rfl; ext ρ
    by_cases hρ : ρ = 0
    · subst hρ
      simp only [embedBoxSite, boxAnchor, yLocalAnchor, Function.update_self, hz0,
        ZMod.val_zero, Nat.cast_zero, add_zero]
      rw [ZMod.val_natCast_of_lt (by omega : R + 1 < M)]
      ring
    · have hz_lt : (z ρ).val < S := ZMod.val_lt (z ρ)
      simp only [embedBoxSite, boxAnchor, yLocalAnchor, Function.update_of_ne hρ]
      have hv : (((R + 1 : ℕ) : ZMod M) + ((z ρ).val : ZMod M)).val = R + 1 + (z ρ).val := by
        rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega : R + 1 + (z ρ).val < M)]
      rw [hv]
      push_cast; ring
  · unfold liftLocalZeroSliceObservable
    refine hΦ.zeroSliceNonWrap _ _ fun ⟨z, μ⟩ hz0 _ _ => ?_
    dsimp only at hz0
    dsimp only [restrictToBox, embedBoxLink]
    rw [timeShiftConfig_apply]
    congr 1; refine Prod.ext ?_ rfl; ext ρ
    by_cases hρ : ρ = 0
    · subst hρ
      simp only [embedBoxSite, boxAnchor, yLocalAnchor, timeShiftSite, Function.update_self, hz0,
        ZMod.val_zero, Nat.cast_zero, add_zero]
      rw [ZMod.val_natCast_of_lt (by omega : R + 1 + τ < M)]
      push_cast; ring
    · have hz_lt : (z ρ).val < S := ZMod.val_lt (z ρ)
      simp only [embedBoxSite, boxAnchor, yLocalAnchor, timeShiftSite, Function.update_of_ne hρ]
      have hv : (((R + 1 : ℕ) : ZMod M) + ((z ρ).val : ZMod M)).val = R + 1 + (z ρ).val := by
        rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega : R + 1 + (z ρ).val < M)]
      rw [hv]
      push_cast; ring

/-- Explicit finite-volume Cauchy prefactor for a pair of `C⁰` local zero-slice observables `Φ, Ψ`. -/
noncomputable def localCrossCauchyConst {N S : ℕ} [NeZero S] (β : ℝ)
    (Φ Ψ : GaugeConfig N (Lbox S) → ℝ) : ℝ :=
  (4 * (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
    Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))

/-- **Universal Finite-Volume Dobrushin Cauchy Bound for Arbitrary `C⁰` Local Zero-Slice Cross-Correlators**:
For every `N ≥ 1`, `0 < β < 1 / 72`, `S ≥ 1`, `τ : ℕ`, `R ≥ 1`, continuous local zero-slice
observables `Φ, Ψ` on `Lbox S`, and **any two** 4D periodic tori `L₁, L₂` with
`∀ μ, 2 * R + S + τ + 2 ≤ L₁ μ, L₂ μ` and sites `x₁, x₂`,
`|Cov_{L₁}(Φ_{x₁}, θ_τ Ψ_{x₁}) - Cov_{L₂}(Φ_{x₂}, θ_τ Ψ_{x₂})| ≤
  localCrossCauchyConst β Φ Ψ * exp(-dobrushinMassGap β * R)`. -/
theorem abs_sliceConnectedCrossCorrelator_liftLocal_sub_le
    {N S : ℕ} [NeZero S] (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {Φ Ψ : GaugeConfig N (Lbox S) → ℝ}
    (hΦ : IsLocalZeroSliceBoxObservable Φ) (hΨ : IsLocalZeroSliceBoxObservable Ψ)
    (τ : ℕ) {R : ℕ} (hR : 1 ≤ R)
    {L₁ L₂ : Fin 4 → ℕ} [∀ μ, NeZero (L₁ μ)] [∀ μ, NeZero (L₂ μ)]
    (hML₁ : ∀ μ, 2 * R + S + τ + 2 ≤ L₁ μ) (hML₂ : ∀ μ, 2 * R + S + τ + 2 ≤ L₂ μ)
    (x₁ : Site4D L₁) (x₂ : Site4D L₂) :
    |sliceConnectedCrossCorrelator N L₁ β
        (liftLocalZeroSliceObservable Φ x₁) (liftLocalZeroSliceObservable Ψ x₁) τ -
      sliceConnectedCrossCorrelator N L₂ β
        (liftLocalZeroSliceObservable Φ x₂) (liftLocalZeroSliceObservable Ψ x₂) τ| ≤
      localCrossCauchyConst β Φ Ψ * Real.exp (-dobrushinMassGap β * (R : ℝ)) := by
  have hS1 : 1 ≤ S := Nat.pos_of_ne_zero (NeZero.ne S)
  set M : ℕ := 2 * R + S + τ + 2
  have : NeZero M := ⟨by dsimp [M]; omega⟩
  set γ : ℝ := dobrushinMassGap β
  have hγ_pos : 0 < γ := dobrushinMassGap_pos hβ_pos hβ_lt
  have hρ_eq : 72 * β * Real.exp γ = Real.sqrt (72 * β) := by
    dsimp only [γ]
    set u : ℝ := 72 * β
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
    have hlog_sqrt : Real.log (Real.sqrt u) = (1 / 2 : ℝ) * Real.log u := by
      have h2 := Real.log_pow (Real.sqrt u) 2
      rw [hsq] at h2; push_cast at h2; linarith
    have hd : dobrushinMassGap β = -Real.log (Real.sqrt u) := by
      unfold dobrushinMassGap; change -(1 / 2 : ℝ) * Real.log u = _; linarith
    rw [hd, Real.exp_neg, Real.exp_log hsqrt_pos]
    calc u * (Real.sqrt u)⁻¹ = (Real.sqrt u) ^ 2 * (Real.sqrt u)⁻¹ := by rw [hsq]
      _ = Real.sqrt u := by field_simp [ne_of_gt hsqrt_pos]
  have hsqrt_pos : 0 < Real.sqrt (72 * β) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt1 : Real.sqrt (72 * β) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hρ_lt1 : 72 * β * Real.exp γ < 1 := by rw [hρ_eq]; exact hsqrt_lt1
  have hratio_nn : 0 ≤ (72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ) := by
    rw [hρ_eq]; exact div_nonneg (le_of_lt hsqrt_pos) (by linarith)
  let f₀ : GaugeConfig N (Lbox M) → ℝ := fun W => Φ (restrictToBox (yLocalAnchor R S τ 0) W)
  let gτ : GaugeConfig N (Lbox M) → ℝ := fun W => Ψ (restrictToBox (yLocalAnchor R S τ τ) W)
  have hf₀_cont : Continuous f₀ := hΦ.continuous.comp (continuous_restrictToBox _)
  have hgτ_cont : Continuous gτ := hΨ.continuous.comp (continuous_restrictToBox _)
  rcases localBoxEmbed_osc_bounds R τ 0 hR (Nat.zero_le τ) hΦ (le_of_lt hγ_pos) with ⟨hf₀_B, hf₀_A⟩
  rcases localBoxEmbed_osc_bounds R τ τ hR le_rfl hΨ (le_of_lt hγ_pos) with ⟨hgτ_B, hgτ_A⟩
  have hμΦ_diff :
      |wilsonExpectation N L₁ β (liftLocalZeroSliceObservable Φ x₁) -
          wilsonExpectation N L₂ β (liftLocalZeroSliceObservable Φ x₂)| ≤
        ((2 * localBoxOscSum Φ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-γ * (R : ℝ)) := by
    have heq1 : (fun U : GaugeConfig N L₁ => f₀ (restrictToBox (boxAnchor R x₁) U)) =
        liftLocalZeroSliceObservable Φ x₁ :=
      funext fun U => (localBoxEmbed_restrict_eq R τ hΦ x₁ U).1
    have heq2 : (fun U : GaugeConfig N L₂ => f₀ (restrictToBox (boxAnchor R x₂) U)) =
        liftLocalZeroSliceObservable Φ x₂ :=
      funext fun U => (localBoxEmbed_restrict_eq R τ hΦ x₂ U).1
    rw [← heq1, ← heq2]
    have hcmp := abs_wilsonExpectation_restrictToBox_sub_le (N := N) (M := M) hN
      (boxAnchor R x₁) (boxAnchor R x₂) hML₁ hML₂
      (le_of_lt hβ_pos) (le_of_lt hγ_pos) hρ_lt1 hf₀_cont
    calc
      |wilsonExpectation N L₁ β (fun U => f₀ (restrictToBox (boxAnchor R x₁) U)) -
          wilsonExpectation N L₂ β (fun U => f₀ (restrictToBox (boxAnchor R x₂) U))|
          ≤ 2 * (0 + ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
              (localBoxOscSum Φ * Real.exp (-γ * (R : ℝ)))) := by
            refine le_trans hcmp ?_
            rw [hf₀_B]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf₀_A hratio_nn)) (by norm_num)
      _ = ((2 * localBoxOscSum Φ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
            Real.exp (-γ * (R : ℝ)) := by rw [hρ_eq]; ring
  have hμΨ_diff :
      |wilsonExpectation N L₁ β (liftLocalZeroSliceObservable Ψ x₁) -
          wilsonExpectation N L₂ β (liftLocalZeroSliceObservable Ψ x₂)| ≤
        ((2 * localBoxOscSum Ψ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-γ * (R : ℝ)) := by
    have heq1 : (fun U : GaugeConfig N L₁ => gτ (restrictToBox (boxAnchor R x₁) U)) =
        fun U => liftLocalZeroSliceObservable Ψ x₁ (timeShiftConfig (τ : ZMod (L₁ 0)) U) :=
      funext fun U => (localBoxEmbed_restrict_eq R τ hΨ x₁ U).2
    have heq2 : (fun U : GaugeConfig N L₂ => gτ (restrictToBox (boxAnchor R x₂) U)) =
        fun U => liftLocalZeroSliceObservable Ψ x₂ (timeShiftConfig (τ : ZMod (L₂ 0)) U) :=
      funext fun U => (localBoxEmbed_restrict_eq R τ hΨ x₂ U).2
    rw [← wilsonExpectation_timeShiftConfig β (τ : ZMod (L₁ 0)) (liftLocalZeroSliceObservable Ψ x₁),
      ← wilsonExpectation_timeShiftConfig β (τ : ZMod (L₂ 0)) (liftLocalZeroSliceObservable Ψ x₂),
      ← heq1, ← heq2]
    have hcmp := abs_wilsonExpectation_restrictToBox_sub_le (N := N) (M := M) hN
      (boxAnchor R x₁) (boxAnchor R x₂) hML₁ hML₂
      (le_of_lt hβ_pos) (le_of_lt hγ_pos) hρ_lt1 hgτ_cont
    calc
      |wilsonExpectation N L₁ β (fun U => gτ (restrictToBox (boxAnchor R x₁) U)) -
          wilsonExpectation N L₂ β (fun U => gτ (restrictToBox (boxAnchor R x₂) U))|
          ≤ 2 * (0 + ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
              (localBoxOscSum Ψ * Real.exp (-γ * (R : ℝ)))) := by
            refine le_trans hcmp ?_
            rw [hgτ_B]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgτ_A hratio_nn)) (by norm_num)
      _ = ((2 * localBoxOscSum Ψ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
            Real.exp (-γ * (R : ℝ)) := by rw [hρ_eq]; ring
  have hprod_diff :
      |wilsonExpectation N L₁ β
          (fun U => liftLocalZeroSliceObservable Φ x₁ U *
            liftLocalZeroSliceObservable Ψ x₁ (timeShiftConfig (τ : ZMod (L₁ 0)) U)) -
        wilsonExpectation N L₂ β
          (fun U => liftLocalZeroSliceObservable Φ x₂ U *
            liftLocalZeroSliceObservable Ψ x₂ (timeShiftConfig (τ : ZMod (L₂ 0)) U))| ≤
        ((2 * (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
          Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) * Real.exp (-γ * (R : ℝ)) := by
    let fp : GaugeConfig N (Lbox M) → ℝ := fun W => f₀ W * gτ W
    have hfp_cont : Continuous fp := hf₀_cont.mul hgτ_cont
    have heq1 : (fun U : GaugeConfig N L₁ => fp (restrictToBox (boxAnchor R x₁) U)) =
        fun U => liftLocalZeroSliceObservable Φ x₁ U *
          liftLocalZeroSliceObservable Ψ x₁ (timeShiftConfig (τ : ZMod (L₁ 0)) U) := by
      funext U
      dsimp only [fp, f₀, gτ]
      rw [(localBoxEmbed_restrict_eq R τ hΦ x₁ U).1, (localBoxEmbed_restrict_eq R τ hΨ x₁ U).2]
    have heq2 : (fun U : GaugeConfig N L₂ => fp (restrictToBox (boxAnchor R x₂) U)) =
        fun U => liftLocalZeroSliceObservable Φ x₂ U *
          liftLocalZeroSliceObservable Ψ x₂ (timeShiftConfig (τ : ZMod (L₂ 0)) U) := by
      funext U
      dsimp only [fp, f₀, gτ]
      rw [(localBoxEmbed_restrict_eq R τ hΦ x₂ U).1, (localBoxEmbed_restrict_eq R τ hΨ x₂ U).2]
    rw [← heq1, ← heq2]
    have hfp_osc : ∀ e : Link4D (Lbox M),
        linkOsc e fp ≤ localBoxSupNorm Ψ * linkOsc e f₀ + localBoxSupNorm Φ * linkOsc e gτ :=
      fun e => linkOsc_mul_le_weighted e hf₀_cont hgτ_cont
        (fun W => abs_le_localBoxSupNorm hΦ.continuous _)
        (fun W => abs_le_localBoxSupNorm hΨ.continuous _)
    have hfp_B :
        ∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => ¬IsInteriorBoxLink e),
          linkOsc b fp ≤ 0 := by
      calc
        ∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => ¬IsInteriorBoxLink e),
            linkOsc b fp
            ≤ ∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => ¬IsInteriorBoxLink e),
                (localBoxSupNorm Ψ * linkOsc b f₀ + localBoxSupNorm Φ * linkOsc b gτ) :=
              Finset.sum_le_sum fun b _ => hfp_osc b
        _ = 0 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf₀_B, hgτ_B]
            ring
    have hfp_A :
        ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
          Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e fp ≤
          (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
            Real.exp (-γ * (R : ℝ)) := by
      calc
        ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
            Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e fp
            ≤ ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
                (localBoxSupNorm Ψ * (Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e f₀) +
                  localBoxSupNorm Φ * (Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e gτ)) := by
              refine Finset.sum_le_sum fun e _ => ?_
              have hmul := mul_le_mul_of_nonneg_left (hfp_osc e)
                (le_of_lt (Real.exp_pos (-γ * (boxBoundaryDist e.1 : ℝ))))
              linarith
        _ ≤ localBoxSupNorm Ψ * (localBoxOscSum Φ * Real.exp (-γ * (R : ℝ))) +
              localBoxSupNorm Φ * (localBoxOscSum Ψ * Real.exp (-γ * (R : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            exact add_le_add
              (mul_le_mul_of_nonneg_left hf₀_A (localBoxSupNorm_nonneg hΨ.continuous))
              (mul_le_mul_of_nonneg_left hgτ_A (localBoxSupNorm_nonneg hΦ.continuous))
        _ = (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
              Real.exp (-γ * (R : ℝ)) := by ring
    have hcmp := abs_wilsonExpectation_restrictToBox_sub_le (N := N) (M := M) hN
      (boxAnchor R x₁) (boxAnchor R x₂) hML₁ hML₂
      (le_of_lt hβ_pos) (le_of_lt hγ_pos) hρ_lt1 hfp_cont
    calc
      |wilsonExpectation N L₁ β (fun U => fp (restrictToBox (boxAnchor R x₁) U)) -
          wilsonExpectation N L₂ β (fun U => fp (restrictToBox (boxAnchor R x₂) U))|
          ≤ 2 * (0 + ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
              ((localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
                Real.exp (-γ * (R : ℝ)))) := by
            refine le_trans hcmp ?_
            exact mul_le_mul_of_nonneg_left
              (add_le_add hfp_B (mul_le_mul_of_nonneg_left hfp_A hratio_nn)) (by norm_num)
      _ = ((2 * (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
            Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) * Real.exp (-γ * (R : ℝ)) := by
            rw [hρ_eq]; ring
  have hmean_le : ∀ {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
      {Θ : GaugeConfig N (Lbox S) → ℝ} (hΘ : IsLocalZeroSliceBoxObservable Θ) (x : Site4D L),
      |wilsonExpectation N L β (liftLocalZeroSliceObservable Θ x)| ≤ localBoxSupNorm Θ := by
    intro L _ Θ hΘ x
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    unfold wilsonExpectation
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc
      |∫ U : GaugeConfig N L,
          liftLocalZeroSliceObservable Θ x U * boltzmannWeight β U ∂(configHaar N L)|
          ≤ ∫ U : GaugeConfig N L,
              |liftLocalZeroSliceObservable Θ x U * boltzmannWeight β U| ∂(configHaar N L) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := configHaar N L)
                (fun U => liftLocalZeroSliceObservable Θ x U * boltzmannWeight β U)
      _ ≤ ∫ U : GaugeConfig N L, localBoxSupNorm Θ * boltzmannWeight β U ∂(configHaar N L) := by
            refine integral_mono
              ((((continuous_liftLocalZeroSliceObservable hΘ x).mul
                (continuous_boltzmannWeight β)).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) fun U => ?_
            rw [abs_mul, abs_of_pos (boltzmannWeight_pos β U)]
            exact mul_le_mul_of_nonneg_right
              (abs_le_localBoxSupNorm hΘ.continuous _)
              (le_of_lt (boltzmannWeight_pos β U))
      _ = localBoxSupNorm Θ * partitionFunction N L β := by
            rw [integral_const_mul]; rfl
  rw [sliceConnectedCrossCorrelator_eq_sub_mul β
      (continuous_liftLocalZeroSliceObservable hΦ x₁)
      (continuous_liftLocalZeroSliceObservable hΨ x₁) τ,
    sliceConnectedCrossCorrelator_eq_sub_mul β
      (continuous_liftLocalZeroSliceObservable hΦ x₂)
      (continuous_liftLocalZeroSliceObservable hΨ x₂) τ]
  set μΦ₁ := wilsonExpectation N L₁ β (liftLocalZeroSliceObservable Φ x₁)
  set μΦ₂ := wilsonExpectation N L₂ β (liftLocalZeroSliceObservable Φ x₂)
  set μΨ₁ := wilsonExpectation N L₁ β (liftLocalZeroSliceObservable Ψ x₁)
  set μΨ₂ := wilsonExpectation N L₂ β (liftLocalZeroSliceObservable Ψ x₂)
  set E₁ := wilsonExpectation N L₁ β
    (fun U => liftLocalZeroSliceObservable Φ x₁ U *
      liftLocalZeroSliceObservable Ψ x₁ (timeShiftConfig (τ : ZMod (L₁ 0)) U))
  set E₂ := wilsonExpectation N L₂ β
    (fun U => liftLocalZeroSliceObservable Φ x₂ U *
      liftLocalZeroSliceObservable Ψ x₂ (timeShiftConfig (τ : ZMod (L₂ 0)) U))
  have hμ_prod : |μΦ₂ * μΨ₂ - μΦ₁ * μΨ₁| ≤
      localBoxSupNorm Ψ * |μΦ₁ - μΦ₂| + localBoxSupNorm Φ * |μΨ₁ - μΨ₂| := by
    have hsplit : μΦ₂ * μΨ₂ - μΦ₁ * μΨ₁ =
        μΨ₂ * (μΦ₂ - μΦ₁) + μΦ₁ * (μΨ₂ - μΨ₁) := by ring
    rw [hsplit]
    calc
      |μΨ₂ * (μΦ₂ - μΦ₁) + μΦ₁ * (μΨ₂ - μΨ₁)|
          ≤ |μΨ₂ * (μΦ₂ - μΦ₁)| + |μΦ₁ * (μΨ₂ - μΨ₁)| := abs_add_le _ _
      _ = |μΨ₂| * |μΦ₁ - μΦ₂| + |μΦ₁| * |μΨ₁ - μΨ₂| := by
          rw [abs_mul, abs_mul, abs_sub_comm μΦ₂ μΦ₁, abs_sub_comm μΨ₂ μΨ₁]
      _ ≤ localBoxSupNorm Ψ * |μΦ₁ - μΦ₂| + localBoxSupNorm Φ * |μΨ₁ - μΨ₂| :=
          add_le_add
            (mul_le_mul_of_nonneg_right (hmean_le hΨ x₂) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hmean_le hΦ x₁) (abs_nonneg _))
  calc
    |(E₁ - μΦ₁ * μΨ₁) - (E₂ - μΦ₂ * μΨ₂)|
        = |(E₁ - E₂) + (μΦ₂ * μΨ₂ - μΦ₁ * μΨ₁)| := by ring_nf
    _ ≤ |E₁ - E₂| + |μΦ₂ * μΨ₂ - μΦ₁ * μΨ₁| := abs_add_le _ _
    _ ≤ |E₁ - E₂| + (localBoxSupNorm Ψ * |μΦ₁ - μΦ₂| + localBoxSupNorm Φ * |μΨ₁ - μΨ₂|) :=
        add_le_add le_rfl hμ_prod
    _ ≤ ((2 * (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
          Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) * Real.exp (-γ * (R : ℝ)) +
        (localBoxSupNorm Ψ *
          (((2 * localBoxOscSum Φ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
            Real.exp (-γ * (R : ℝ))) +
        localBoxSupNorm Φ *
          (((2 * localBoxOscSum Ψ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
            Real.exp (-γ * (R : ℝ)))) :=
        add_le_add hprod_diff
          (add_le_add
            (mul_le_mul_of_nonneg_left hμΦ_diff (localBoxSupNorm_nonneg hΨ.continuous))
            (mul_le_mul_of_nonneg_left hμΨ_diff (localBoxSupNorm_nonneg hΦ.continuous)))
    _ = localCrossCauchyConst β Φ Ψ * Real.exp (-dobrushinMassGap β * (R : ℝ)) := by
        unfold localCrossCauchyConst
        dsimp only [γ]
        ring

/-- **Canonical Infinite-Volume 4D `SU(N)` `ℤ⁴` Connected Local Cross-Correlator and Auto-Correlator**:
Defined directly (with zero choice of subsequence) as the Cauchy limit of
`sliceConnectedCrossCorrelator` along `evenHypercubicTorus k = (2(k + 1))⁴`. -/
noncomputable def infiniteVolumeLocalCrossCorrelator (N : ℕ) {S : ℕ} [NeZero S]
    (β : ℝ) (Φ Ψ : GaugeConfig N (Lbox S) → ℝ) (τ : ℕ) : ℝ :=
  limUnder atTop fun k : ℕ =>
    sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β
      (liftLocalZeroSliceObservable Φ (fun _ => 0))
      (liftLocalZeroSliceObservable Ψ (fun _ => 0)) τ

noncomputable def infiniteVolumeLocalCorrelator (N : ℕ) {S : ℕ} [NeZero S]
    (β : ℝ) (Φ : GaugeConfig N (Lbox S) → ℝ) (τ : ℕ) : ℝ :=
  infiniteVolumeLocalCrossCorrelator N β Φ Φ τ

theorem tendsto_evenHypercubicTorus_infiniteVolumeLocalCrossCorrelator
    {N S : ℕ} [NeZero S] (hN : 1 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {Φ Ψ : GaugeConfig N (Lbox S) → ℝ}
    (hΦ : IsLocalZeroSliceBoxObservable Φ) (hΨ : IsLocalZeroSliceBoxObservable Ψ) (τ : ℕ) :
    Tendsto
      (fun k : ℕ =>
        sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β
          (liftLocalZeroSliceObservable Φ (fun _ => 0))
          (liftLocalZeroSliceObservable Ψ (fun _ => 0)) τ)
      atTop
      (nhds (infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ)) := by
  let u : ℕ → ℝ := fun k =>
    sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β
      (liftLocalZeroSliceObservable Φ (fun _ => 0))
      (liftLocalZeroSliceObservable Ψ (fun _ => 0)) τ
  set C : ℝ := localCrossCauchyConst β Φ Ψ
  set m : ℝ := dobrushinMassGap β
  have hm_pos : 0 < m := dobrushinMassGap_pos hβ_pos hβ_lt
  have hexp0 : Tendsto (fun R : ℕ => Real.exp (-m * (R : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
  have hCexp0 : Tendsto (fun R : ℕ => C * Real.exp (-m * (R : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp0
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hCexp0) ε hε
    let R : ℕ := max R₀ 1
    have hR1 : 1 ≤ R := Nat.le_max_right R₀ 1
    have hR_lt : C * Real.exp (-m * (R : ℝ)) < ε := by
      have hdist := hR₀ R (Nat.le_max_left R₀ 1)
      rw [Real.dist_eq, sub_zero] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    refine ⟨R + S + τ + 1, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    rw [Real.dist_eq]
    have hML₁ : ∀ μ : Fin 4, 2 * R + S + τ + 2 ≤ evenHypercubicTorus k₁ μ := fun _ => by
      dsimp [evenHypercubicTorus]; omega
    have hML₂ : ∀ μ : Fin 4, 2 * R + S + τ + 2 ≤ evenHypercubicTorus k₂ μ := fun _ => by
      dsimp [evenHypercubicTorus]; omega
    exact lt_of_le_of_lt
      (abs_sliceConnectedCrossCorrelator_liftLocal_sub_le
        hN hβ_pos hβ_lt hΦ hΨ τ hR1 hML₁ hML₂ (fun _ => 0) (fun _ => 0))
      hR_lt
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  unfold infiniteVolumeLocalCrossCorrelator
  change Tendsto u atTop (nhds (limUnder atTop u))
  rwa [hg.limUnder_eq]

/-- **Universal Torus-Geometry-Independent Thermodynamic Convergence for Arbitrary `C⁰` Local Zero-Slice Cross-Correlators on `ℤ⁴`**: -/
theorem tendsto_infiniteVolumeLocalCrossCorrelator_of_exhausting
    {N S : ℕ} [NeZero S] (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {Φ Ψ : GaugeConfig N (Lbox S) → ℝ}
    (hΦ : IsLocalZeroSliceBoxObservable Φ) (hΨ : IsLocalZeroSliceBoxObservable Ψ)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k)) (τ : ℕ) :
    Tendsto
      (fun k =>
        sliceConnectedCrossCorrelator N (Lseq k) β
          (liftLocalZeroSliceObservable Φ (xseq k))
          (liftLocalZeroSliceObservable Ψ (xseq k)) τ)
      atTop
      (nhds (infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ)) := by
  set C : ℝ := localCrossCauchyConst β Φ Ψ
  set m : ℝ := dobrushinMassGap β
  have hm_pos : 0 < m := dobrushinMassGap_pos hβ_pos hβ_lt
  have hexp0 : Tendsto (fun R : ℕ => Real.exp (-m * (R : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
  have hCexp0 : Tendsto (fun R : ℕ => C * Real.exp (-m * (R : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hCexp0) ε hε
  let R : ℕ := max R₀ 1
  have hR1 : 1 ≤ R := Nat.le_max_right R₀ 1
  have hR_lt : C * Real.exp (-m * (R : ℝ)) < ε := by
    have hdist := hR₀ R (Nat.le_max_left R₀ 1)
    rw [Real.dist_eq, sub_zero] at hdist
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hev : ∀ᶠ k in atTop, ∀ μ : Fin 4, 2 * R + S + τ + 2 ≤ Lseq k μ :=
    Filter.eventually_all.mpr fun μ => (hL_top μ).eventually_ge_atTop (2 * R + S + τ + 2)
  have hlim_ref :=
    tendsto_evenHypercubicTorus_infiniteVolumeLocalCrossCorrelator hN hβ_pos hβ_lt hΦ hΨ τ
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K₀, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have hdiff_le :
      |sliceConnectedCrossCorrelator N (Lseq k) β
          (liftLocalZeroSliceObservable Φ (xseq k))
          (liftLocalZeroSliceObservable Ψ (xseq k)) τ -
        infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ| ≤
        C * Real.exp (-m * (R : ℝ)) := by
    refine le_of_tendsto ((tendsto_const_nhds.sub hlim_ref).abs) ?_
    filter_upwards [eventually_ge_atTop (R + S + τ + 1)] with j hj
    have hML₂ : ∀ μ : Fin 4, 2 * R + S + τ + 2 ≤ evenHypercubicTorus j μ := fun _ => by
      dsimp [evenHypercubicTorus]; omega
    exact abs_sliceConnectedCrossCorrelator_liftLocal_sub_le
      hN hβ_pos hβ_lt hΦ hΨ τ hR1 (hK₀ k hk) hML₂ (xseq k) (fun _ => 0)
  exact lt_of_le_of_lt hdiff_le hR_lt

/-- **Self-Improved Unit-Prefactor Infinite-Volume `L²(ℋ_OS)` Spectral-Gap Theorem on `ℤ⁴` (`0 < β < 1 / 72`)**:
Combining `C⁰` Dobrushin single-link clustering (`VolumeUniformClusterGap`) with 4D `SU(N)` site-
and link-hyperplane Osterwalder–Seiler reflection positivity (`LinkReflectionPositivity`) and
log-convex endpoint self-improvement (`IsContinuumOSCorrelator.le_mul_pow_of_forall_lt`) eliminates
both the observable-dependent Lipschitz/oscillation prefactor `(∑_e osc_e(Φ))²` and the spatial
box-volume factor `S³`, proving that **every** `C⁰` continuous gauge-invariant finite-box zero-slice
spatial observable `Φ` on `ℤ⁴` satisfies:
1. Universal subsequence-free convergence along every exhausting 4D torus sequence `Lseq → ∞⁴`;
2. Full all-order Stieltjes double-Hankel positivity `IsStieltjesHankelPositiveCorrelator`,
   unit-step `IsContinuumOSCorrelator`, and unit-step `Antitone`;
3. **Exact unit-prefactor `L²(ℋ_OS)` contraction at the full doubled rate `m(β) = -ln(72β) > 0`**:
   `∀ τ : ℕ, 0 ≤ G_Φ(τ) ∧ G_Φ(τ) ≤ G_Φ(0) * (72 * β) ^ τ`, completely independent of `N`, `S`, and
   `localBoxOscSum Φ / G_Φ(0)`. -/
theorem infiniteVolumeLocalCorrelator_stieltjes_and_sharp_l2_massGap
    {N S : ℕ} [NeZero S] (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : IsLocalZeroSliceBoxObservable Φ) :
    (∀ (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)],
      (∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop) →
      ∀ (xseq : ∀ k, Site4D (Lseq k)) (τ : ℕ),
        Tendsto
          (fun k =>
            sliceConnectedCorrelator N (Lseq k) β (liftLocalZeroSliceObservable Φ (xseq k)) τ)
          atTop
          (nhds (infiniteVolumeLocalCorrelator N β Φ τ))) ∧
    0 < -Real.log (72 * β) ∧
    IsStieltjesHankelPositiveCorrelator (infiniteVolumeLocalCorrelator N β Φ) ∧
    IsContinuumOSCorrelator (infiniteVolumeLocalCorrelator N β Φ) ∧
    Antitone (infiniteVolumeLocalCorrelator N β Φ) ∧
    (∀ τ : ℕ,
      0 ≤ infiniteVolumeLocalCorrelator N β Φ τ ∧
        infiniteVolumeLocalCorrelator N β Φ τ ≤
          infiniteVolumeLocalCorrelator N β Φ 0 * (72 * β) ^ τ) := by
  have hconv :
      ∀ (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)],
        (∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop) →
        ∀ (xseq : ∀ k, Site4D (Lseq k)) (τ : ℕ),
          Tendsto
            (fun k =>
              sliceConnectedCorrelator N (Lseq k) β (liftLocalZeroSliceObservable Φ (xseq k)) τ)
            atTop
            (nhds (infiniteVolumeLocalCorrelator N β Φ τ)) :=
    fun Lseq _ hL_top xseq τ =>
      tendsto_infiniteVolumeLocalCrossCorrelator_of_exhausting hN hβ_pos hβ_lt hΦ hΦ Lseq hL_top xseq τ
  have h72_pos : 0 < 72 * β := by linarith
  have h72_lt1 : 72 * β < 1 := by linarith
  have hm_full_pos : 0 < -Real.log (72 * β) := neg_pos.mpr (Real.log_neg h72_pos h72_lt1)
  let Lref : ℕ → Fin 4 → ℕ := fun k => evenHypercubicTorus (k + 1)
  have hLref_top : ∀ μ : Fin 4, Tendsto (fun k => Lref k μ) atTop atTop := fun _ => by
    rw [Filter.tendsto_atTop_atTop]
    intro B; refine ⟨B, fun k hk => ?_⟩; dsimp [Lref, evenHypercubicTorus]; omega
  have hlim_ref : ∀ n : ℕ,
      Tendsto
        (fun k =>
          (1 : ℝ) * sliceConnectedCorrelator N (Lref k) β
            (liftLocalZeroSliceObservable Φ (fun _ => 0)) (n * 1))
        atTop
        (nhds (infiniteVolumeLocalCorrelator N β Φ n)) := fun n => by
    simpa only [one_mul, mul_one] using hconv Lref hLref_top (fun _ _ => 0) n
  rcases continuum_sliceCorrelator_stieltjesHankelPositive N Lref
    (fun k => k + 2)
    (fun _ => rfl)
    (Filter.Eventually.of_forall fun k => by omega)
    (fun _ => β) (fun _ => 1)
    (Filter.Eventually.of_forall fun _ => le_of_lt hβ_pos)
    (fun _ => zero_le_one)
    (fun _ => 1)
    (fun K => by
      filter_upwards [eventually_ge_atTop K] with k hk
      omega)
    (fun k => liftLocalZeroSliceObservable Φ (fun _ => 0))
    (fun k => isZeroSliceSpatialObservable_liftLocalZeroSliceObservable hΦ (fun _ => 0))
    (fun k g U => liftLocalZeroSliceObservable_gaugeTransform hΦ (fun _ => 0) g U)
    (fun k => continuous_liftLocalZeroSliceObservable hΦ (fun _ => 0))
    hlim_ref with ⟨hst, hOS, hanti⟩
  have hsharp : ∀ τ : ℕ,
      infiniteVolumeLocalCorrelator N β Φ τ ≤
        infiniteVolumeLocalCorrelator N β Φ 0 * (72 * β) ^ τ := by
    refine hOS.le_mul_pow_of_forall_lt h72_pos h72_lt1 ?_
    intro γ hγ_pos hγ_lt
    have hρ_lt1 : 72 * β * Real.exp γ < 1 := by
      have hexp_lt : Real.exp γ < (72 * β)⁻¹ := by
        rw [← Real.exp_log h72_pos, ← Real.exp_neg]
        exact Real.exp_lt_exp.mpr hγ_lt
      calc 72 * β * Real.exp γ < 72 * β * (72 * β)⁻¹ :=
          mul_lt_mul_of_pos_left hexp_lt h72_pos
        _ = 1 := mul_inv_cancel₀ (ne_of_gt h72_pos)
    have hratio_nn : 0 ≤ (72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ) :=
      div_nonneg (by positivity) (by linarith)
    refine ⟨((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) * (localBoxOscSum Φ) ^ 2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with K hK1
    have hlimK := hconv Lref hLref_top (fun _ _ => 0) K
    refine le_of_tendsto hlimK ?_
    filter_upwards [eventually_ge_atTop (max S K)] with k hk
    have hSK : S ≤ k ∧ K ≤ k := max_le_iff.mp hk
    have hSL : ∀ μ : Fin 4, S ≤ Lref k μ := fun _ => by
      dsimp [Lref, evenHypercubicTorus]; omega
    have hKL : K < Lref k 0 := by dsimp [Lref, evenHypercubicTorus]; omega
    have hmin_eq : min K (Lref k 0 - K) = K :=
      Nat.min_eq_left (by dsimp [Lref, evenHypercubicTorus]; omega)
    have hbd := abs_sliceConnectedCorrelator_le_volumeUniformDecay hN
      (le_of_lt hβ_pos) (le_of_lt hγ_pos) hρ_lt1
      (isZeroSliceSpatialObservable_liftLocalZeroSliceObservable hΦ (fun _ => 0))
      (continuous_liftLocalZeroSliceObservable hΦ (fun _ => 0))
      hK1 hKL
    rw [hmin_eq] at hbd
    have hosc_le := sum_linkOsc_liftLocalZeroSliceObservable_le hSL hΦ (fun _ : Fin 4 => 0)
    have hosc_sq :
        (∑ e ∈ sliceSpatialLinks (Lref k) 0,
          linkOsc e (liftLocalZeroSliceObservable Φ (fun _ => 0))) ^ 2 ≤
          (localBoxOscSum Φ) ^ 2 :=
      pow_le_pow_left₀
        (Finset.sum_nonneg fun e _ =>
          linkOsc_nonneg e (continuous_liftLocalZeroSliceObservable hΦ (fun _ => 0)))
        hosc_le 2
    exact le_trans (le_abs_self _)
      (le_trans hbd
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hosc_sq hratio_nn)
          (le_of_lt (Real.exp_pos _))))
  exact ⟨hconv, hm_full_pos, hst, hOS, hanti, fun τ => ⟨hOS.nonneg τ, hsharp τ⟩⟩

/-- **Bilinear Infinite-Volume `L²(ℋ_OS)` Cross-Correlator Contraction on `ℤ⁴` (`0 < β < 1 / 72`)**:
For **any two** `C⁰` continuous gauge-invariant local zero-slice spatial observables `Φ, Ψ` on
`Lbox S` and every Euclidean separation `τ : ℕ` (odd or even),
`|infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ| ≤
  (72 * β) ^ τ * Real.sqrt (G_Φ(0) * G_Ψ(0))`! -/
theorem abs_infiniteVolumeLocalCrossCorrelator_le_sharp_l2
    {N S : ℕ} [NeZero S] (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {Φ Ψ : GaugeConfig N (Lbox S) → ℝ}
    (hΦ : IsLocalZeroSliceBoxObservable Φ) (hΨ : IsLocalZeroSliceBoxObservable Ψ) (τ : ℕ) :
    |infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ| ≤
      (72 * β) ^ τ *
        Real.sqrt (infiniteVolumeLocalCorrelator N β Φ 0 *
          infiniteVolumeLocalCorrelator N β Ψ 0) := by
  have h72_nn : 0 ≤ (72 * β) ^ τ := pow_nonneg (by linarith) τ
  rcases (infiniteVolumeLocalCorrelator_stieltjes_and_sharp_l2_massGap
    hN hβ_pos hβ_lt hΦ).2.2.2.2.2 τ with ⟨hΦτ_nn, hΦτ_le⟩
  rcases (infiniteVolumeLocalCorrelator_stieltjes_and_sharp_l2_massGap
    hN hβ_pos hβ_lt hΨ).2.2.2.2.2 τ with ⟨hΨτ_nn, hΨτ_le⟩
  have hΦ0_nn := ((infiniteVolumeLocalCorrelator_stieltjes_and_sharp_l2_massGap
    hN hβ_pos hβ_lt hΦ).2.2.2.2.2 0).1
  have hΨ0_nn := ((infiniteVolumeLocalCorrelator_stieltjes_and_sharp_l2_massGap
    hN hβ_pos hβ_lt hΨ).2.2.2.2.2 0).1
  -- Quadratic non-negativity `0 ≤ G_{Φ + t Ψ}(τ) = G_Φ(τ) + 2 t G_{Φ, Ψ}(τ) + t² G_Ψ(τ)` for all `t ∈ ℝ`
  have hquad : ∀ t : ℝ,
      0 ≤ infiniteVolumeLocalCorrelator N β Φ τ +
        2 * t * infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ +
        t ^ 2 * infiniteVolumeLocalCorrelator N β Ψ τ := by
    intro t
    have hcomb : IsLocalZeroSliceBoxObservable (fun W => Φ W + t * Ψ W) :=
      hΦ.add (hΨ.const_mul t)
    have hnn := ((infiniteVolumeLocalCorrelator_stieltjes_and_sharp_l2_massGap
      hN hβ_pos hβ_lt hcomb).2.2.2.2.2 τ).1
    have hlim_comb := tendsto_evenHypercubicTorus_infiniteVolumeLocalCrossCorrelator
      hN hβ_pos hβ_lt hcomb hcomb τ
    have hlim_Φ := tendsto_evenHypercubicTorus_infiniteVolumeLocalCrossCorrelator
      hN hβ_pos hβ_lt hΦ hΦ τ
    have hlim_Ψ := tendsto_evenHypercubicTorus_infiniteVolumeLocalCrossCorrelator
      hN hβ_pos hβ_lt hΨ hΨ τ
    have hlim_ΦΨ := tendsto_evenHypercubicTorus_infiniteVolumeLocalCrossCorrelator
      hN hβ_pos hβ_lt hΦ hΨ τ
    have hlim_rhs :
        Tendsto
          (fun k =>
            sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β
              (liftLocalZeroSliceObservable Φ (fun _ => 0))
              (liftLocalZeroSliceObservable Φ (fun _ => 0)) τ +
            2 * t * sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β
              (liftLocalZeroSliceObservable Φ (fun _ => 0))
              (liftLocalZeroSliceObservable Ψ (fun _ => 0)) τ +
            t ^ 2 * sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β
              (liftLocalZeroSliceObservable Ψ (fun _ => 0))
              (liftLocalZeroSliceObservable Ψ (fun _ => 0)) τ)
          atTop
          (nhds (infiniteVolumeLocalCorrelator N β Φ τ +
            2 * t * infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ +
            t ^ 2 * infiniteVolumeLocalCorrelator N β Ψ τ)) :=
      (hlim_Φ.add (hlim_ΦΨ.const_mul (2 * t))).add (hlim_Ψ.const_mul (t ^ 2))
    have hpt_eq :
        ∀ k : ℕ,
          sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β
            (liftLocalZeroSliceObservable (fun W => Φ W + t * Ψ W) (fun _ => 0))
            (liftLocalZeroSliceObservable (fun W => Φ W + t * Ψ W) (fun _ => 0)) τ =
          sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β
            (liftLocalZeroSliceObservable Φ (fun _ => 0))
            (liftLocalZeroSliceObservable Φ (fun _ => 0)) τ +
          2 * t * sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β
            (liftLocalZeroSliceObservable Φ (fun _ => 0))
            (liftLocalZeroSliceObservable Ψ (fun _ => 0)) τ +
          t ^ 2 * sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β
            (liftLocalZeroSliceObservable Ψ (fun _ => 0))
            (liftLocalZeroSliceObservable Ψ (fun _ => 0)) τ := by
      intro k
      -- Keep uniform Site4D typing:
      let x0 : Site4D (evenHypercubicTorus k) := fun _ => 0
      let O₁ := liftLocalZeroSliceObservable Φ x0
      let O₂ := liftLocalZeroSliceObservable Ψ x0
      have hO₁_cont := continuous_liftLocalZeroSliceObservable hΦ x0
      have hO₂_cont := continuous_liftLocalZeroSliceObservable hΨ x0
      have hlift_lin : liftLocalZeroSliceObservable (fun W => Φ W + t * Ψ W) x0 =
          fun U => O₁ U + t * O₂ U := rfl
      have hmean_lin :
          wilsonExpectation N (evenHypercubicTorus k) β (fun U => O₁ U + t * O₂ U) =
            wilsonExpectation N (evenHypercubicTorus k) β O₁ +
              t * wilsonExpectation N (evenHypercubicTorus k) β O₂ := by
        rw [wilsonExpectation_add β (f := O₁) (g := fun U => t * O₂ U)
            hO₁_cont (continuous_const.mul hO₂_cont),
          wilsonExpectation_const_mul]
      have hsymm :
          sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β O₂ O₁ τ =
            sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β O₁ O₂ τ :=
        (sliceConnectedCrossCorrelator_even_symm (M := k + 1) rfl β
          (isZeroSliceSpatialObservable_liftLocalZeroSliceObservable hΦ x0)
          (isZeroSliceSpatialObservable_liftLocalZeroSliceObservable hΨ x0) τ).symm
      change sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β
          (liftLocalZeroSliceObservable (fun W => Φ W + t * Ψ W) x0)
          (liftLocalZeroSliceObservable (fun W => Φ W + t * Ψ W) x0) τ =
        sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β O₁ O₁ τ +
          2 * t * sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β O₁ O₂ τ +
          t ^ 2 * sliceConnectedCrossCorrelator N (evenHypercubicTorus k) β O₂ O₂ τ
      rw [hlift_lin]
      unfold sliceConnectedCrossCorrelator at hsymm ⊢
      rw [hmean_lin]
      set m1 := wilsonExpectation N (evenHypercubicTorus k) β O₁
      set m2 := wilsonExpectation N (evenHypercubicTorus k) β O₂
      let d1 : GaugeConfig N (evenHypercubicTorus k) → ℝ := fun U => O₁ U - m1
      let d2 : GaugeConfig N (evenHypercubicTorus k) → ℝ := fun U => O₂ U - m2
      let d1t : GaugeConfig N (evenHypercubicTorus k) → ℝ :=
        fun U => O₁ (timeShiftConfig (τ : ZMod (evenHypercubicTorus k 0)) U) - m1
      let d2t : GaugeConfig N (evenHypercubicTorus k) → ℝ :=
        fun U => O₂ (timeShiftConfig (τ : ZMod (evenHypercubicTorus k 0)) U) - m2
      have hd1 : Continuous d1 := hO₁_cont.sub continuous_const
      have hd2 : Continuous d2 := hO₂_cont.sub continuous_const
      have hd1t : Continuous d1t := (hO₁_cont.comp (continuous_timeShiftConfig _)).sub continuous_const
      have hd2t : Continuous d2t := (hO₂_cont.comp (continuous_timeShiftConfig _)).sub continuous_const
      have hexp_quad :
          (fun U => ((O₁ U + t * O₂ U) - (m1 + t * m2)) *
            ((O₁ (timeShiftConfig (τ : ZMod (evenHypercubicTorus k 0)) U) +
              t * O₂ (timeShiftConfig (τ : ZMod (evenHypercubicTorus k 0)) U)) - (m1 + t * m2))) =
          fun U =>
            ((d1 U * d1t U + t * (d1 U * d2t U)) + t * (d2 U * d1t U)) +
              t ^ 2 * (d2 U * d2t U) := by
        funext U; dsimp only [d1, d2, d1t, d2t]; ring
      rw [hexp_quad,
        wilsonExpectation_add β
          (f := fun U => (d1 U * d1t U + t * (d1 U * d2t U)) + t * (d2 U * d1t U))
          (g := fun U => t ^ 2 * (d2 U * d2t U))
          (((hd1.mul hd1t).add (continuous_const.mul (hd1.mul hd2t))).add
            (continuous_const.mul (hd2.mul hd1t)))
          (continuous_const.mul (hd2.mul hd2t)),
        wilsonExpectation_add β
          (f := fun U => d1 U * d1t U + t * (d1 U * d2t U))
          (g := fun U => t * (d2 U * d1t U))
          ((hd1.mul hd1t).add (continuous_const.mul (hd1.mul hd2t)))
          (continuous_const.mul (hd2.mul hd1t)),
        wilsonExpectation_add β
          (f := fun U => d1 U * d1t U)
          (g := fun U => t * (d1 U * d2t U))
          (hd1.mul hd1t) (continuous_const.mul (hd1.mul hd2t)),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul, wilsonExpectation_const_mul]
      change (wilsonExpectation N (evenHypercubicTorus k) β (fun U => d1 U * d1t U) +
          t * wilsonExpectation N (evenHypercubicTorus k) β (fun U => d1 U * d2t U) +
          t * wilsonExpectation N (evenHypercubicTorus k) β (fun U => d2 U * d1t U)) +
          t ^ 2 * wilsonExpectation N (evenHypercubicTorus k) β (fun U => d2 U * d2t U) = _
      rw [hsymm]
      ring
    have heq_lim :
        infiniteVolumeLocalCorrelator N β (fun W => Φ W + t * Ψ W) τ =
          infiniteVolumeLocalCorrelator N β Φ τ +
            2 * t * infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ +
            t ^ 2 * infiniteVolumeLocalCorrelator N β Ψ τ :=
      tendsto_nhds_unique hlim_comb (hlim_rhs.congr fun k => (hpt_eq k).symm)
    rwa [heq_lim] at hnn
  have hcs_sq :
      (infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ) ^ 2 ≤
        infiniteVolumeLocalCorrelator N β Φ τ * infiniteVolumeLocalCorrelator N β Ψ τ := by
    set a := infiniteVolumeLocalCorrelator N β Ψ τ
    set b := infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ
    set c := infiniteVolumeLocalCorrelator N β Φ τ
    by_cases ha0 : a = 0
    · by_cases hb0 : b = 0
      · simp [ha0, hb0]
      · have hq := hquad (-((c + 1) / (2 * b)))
        rw [ha0] at hq
        have hlin : 2 * (-((c + 1) / (2 * b))) * b = -(c + 1) := by field_simp [hb0]
        linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne hΨτ_nn (Ne.symm ha0)
      have hq := hquad (-b / a)
      have hmul : 0 ≤ a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) :=
        mul_nonneg (le_of_lt ha_pos) hq
      have hsimp : a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) = a * c - b ^ 2 := by
        field_simp [ha0]; ring
      linarith
  have hprod_le :
      (infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ) ^ 2 ≤
        ((72 * β) ^ τ *
          Real.sqrt (infiniteVolumeLocalCorrelator N β Φ 0 *
            infiniteVolumeLocalCorrelator N β Ψ 0)) ^ 2 := by
    calc
      (infiniteVolumeLocalCrossCorrelator N β Φ Ψ τ) ^ 2
          ≤ infiniteVolumeLocalCorrelator N β Φ τ * infiniteVolumeLocalCorrelator N β Ψ τ := hcs_sq
      _ ≤ (infiniteVolumeLocalCorrelator N β Φ 0 * (72 * β) ^ τ) *
            (infiniteVolumeLocalCorrelator N β Ψ 0 * (72 * β) ^ τ) :=
          mul_le_mul hΦτ_le hΨτ_le hΨτ_nn (mul_nonneg hΦ0_nn h72_nn)
      _ = ((72 * β) ^ τ) ^ 2 *
            (infiniteVolumeLocalCorrelator N β Φ 0 *
              infiniteVolumeLocalCorrelator N β Ψ 0) := by ring
      _ = ((72 * β) ^ τ *
            Real.sqrt (infiniteVolumeLocalCorrelator N β Φ 0 *
              infiniteVolumeLocalCorrelator N β Ψ 0)) ^ 2 := by
          rw [mul_pow ((72 * β) ^ τ), Real.sq_sqrt (mul_nonneg hΦ0_nn hΨ0_nn)]
  have hrhs_nn :
      0 ≤ (72 * β) ^ τ *
        Real.sqrt (infiniteVolumeLocalCorrelator N β Φ 0 *
          infiniteVolumeLocalCorrelator N β Ψ 0) :=
    mul_nonneg h72_nn (Real.sqrt_nonneg _)
  have hsqrt_le := Real.sqrt_le_sqrt hprod_le
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hrhs_nn] at hsqrt_le

/-- Identification of `infiniteVolumePlaquetteCorrelator N β` with `infiniteVolumeLocalCorrelator`
on `zeroSliceSpatialPlaquette (0 : Site4D (Lbox 2))`. -/
theorem infiniteVolumePlaquetteCorrelator_eq_local
    {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) (τ : ℕ) :
    infiniteVolumePlaquetteCorrelator N β τ =
      infiniteVolumeLocalCorrelator N β
        (zeroSliceSpatialPlaquette (N := N) (0 : Site4D (Lbox 2))) τ := by
  have h1 := tendsto_evenHypercubicTorus_infiniteVolumePlaquetteCorrelator hN hβ_pos hβ_lt τ
  have h2 := tendsto_evenHypercubicTorus_infiniteVolumeLocalCrossCorrelator hN hβ_pos hβ_lt
    (isLocalZeroSliceBoxObservable_spatialPlaquette N)
    (isLocalZeroSliceBoxObservable_spatialPlaquette N) τ
  refine tendsto_nhds_unique h1 (h2.congr fun k => ?_)
  rw [sliceConnectedCrossCorrelator_self, liftLocalZeroSliceObservable_spatialPlaquette_eq]

/-- **Sharp Unit-Prefactor Infinite-Volume 4D `SU(N)` (`N ≥ 2`) `ℤ⁴` Spatial-Plaquette Spectral-Gap Bound**:
Upgrades `unique_infiniteVolume_zeroSlicePlaquette_massGap` to full Stieltjes double-Hankel
reflection positivity, full unit-step three-point log-convexity & monotonicity across all odd and
even times, and the prefactor-free doubled-rate bound `0 ≤ G(τ) ≤ G(0) * (72 * β) ^ τ` for all `τ : ℕ`. -/
theorem unique_infiniteVolume_zeroSlicePlaquette_sharp_massGap
    {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) :
    0 < -Real.log (72 * β) ∧
    Real.exp (-12 * β) * haarTraceVariance N ≤ infiniteVolumePlaquetteCorrelator N β 0 ∧
    IsStieltjesHankelPositiveCorrelator (infiniteVolumePlaquetteCorrelator N β) ∧
    IsContinuumOSCorrelator (infiniteVolumePlaquetteCorrelator N β) ∧
    Antitone (infiniteVolumePlaquetteCorrelator N β) ∧
    (∀ τ : ℕ,
      0 ≤ infiniteVolumePlaquetteCorrelator N β τ ∧
        infiniteVolumePlaquetteCorrelator N β τ ≤
          infiniteVolumePlaquetteCorrelator N β 0 * (72 * β) ^ τ) := by
  have hN1 : 1 ≤ N := by omega
  have heq_fn :
      infiniteVolumePlaquetteCorrelator N β =
        infiniteVolumeLocalCorrelator N β
          (zeroSliceSpatialPlaquette (N := N) (0 : Site4D (Lbox 2))) :=
    funext (infiniteVolumePlaquetteCorrelator_eq_local hN1 hβ_pos hβ_lt)
  rcases infiniteVolumeLocalCorrelator_stieltjes_and_sharp_l2_massGap hN1 hβ_pos hβ_lt
    (isLocalZeroSliceBoxObservable_spatialPlaquette N) with ⟨_, hm_pos, hst, hOS, hanti, hsharp⟩
  have h0_lb := (unique_infiniteVolume_zeroSlicePlaquette_massGap hN hβ_pos hβ_lt).2.2.2.1
  rw [heq_fn] at h0_lb ⊢
  exact ⟨hm_pos, h0_lb, hst, hOS, hanti, hsharp⟩

/-- **Canonical Infinite-Volume 4D `SU(N)` `ℤ⁴` `S₃`-Symmetric Spatial Plaquette Correlator**: -/
noncomputable def infiniteVolumeCubicPlaquetteCorrelator (N : ℕ) (β : ℝ) (τ : ℕ) : ℝ :=
  infiniteVolumeLocalCorrelator N β
    (zeroSliceCubicScalarPlaquette (N := N) (0 : Site4D (Lbox 2))) τ

/-- **Unique Infinite-Volume 4D `SU(N)` (`N ≥ 2`) `ℤ⁴` `S₃`-Symmetric Spatial Plaquette Correlator,
Full Stieltjes Double-Hankel Reflection Positivity, and Sharp Unit-Prefactor `L²(ℋ_OS)` Decay (`0 < β < 1 / 72`)**: -/
theorem unique_infiniteVolume_zeroSliceCubicPlaquette_sharp_massGap
    {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) :
    (∀ (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)],
      (∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop) →
      ∀ (xseq : ∀ k, Site4D (Lseq k)) (τ : ℕ),
        Tendsto
          (fun k =>
            sliceConnectedCorrelator N (Lseq k) β (zeroSliceCubicScalarPlaquette (xseq k)) τ)
          atTop
          (nhds (infiniteVolumeCubicPlaquetteCorrelator N β τ))) ∧
    0 < -Real.log (72 * β) ∧
    0 < (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ∧
    (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤
      infiniteVolumeCubicPlaquetteCorrelator N β 0 ∧
    infiniteVolumeCubicPlaquetteCorrelator N β 0 ≤ 1 ∧
    IsStieltjesHankelPositiveCorrelator (infiniteVolumeCubicPlaquetteCorrelator N β) ∧
    IsContinuumOSCorrelator (infiniteVolumeCubicPlaquetteCorrelator N β) ∧
    Antitone (infiniteVolumeCubicPlaquetteCorrelator N β) ∧
    (∀ τ : ℕ,
      0 ≤ infiniteVolumeCubicPlaquetteCorrelator N β τ ∧
        infiniteVolumeCubicPlaquetteCorrelator N β τ ≤
          infiniteVolumeCubicPlaquetteCorrelator N β 0 * (72 * β) ^ τ) := by
  have hN1 : 1 ≤ N := by omega
  rcases infiniteVolumeLocalCorrelator_stieltjes_and_sharp_l2_massGap hN1 hβ_pos hβ_lt
    (isLocalZeroSliceBoxObservable_cubicScalarPlaquette N)
    with ⟨hconv_lift, hm_pos, hst, hOS, hanti, hsharp⟩
  have hconv :
      ∀ (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)],
        (∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop) →
        ∀ (xseq : ∀ k, Site4D (Lseq k)) (τ : ℕ),
          Tendsto
            (fun k =>
              sliceConnectedCorrelator N (Lseq k) β (zeroSliceCubicScalarPlaquette (xseq k)) τ)
            atTop
            (nhds (infiniteVolumeCubicPlaquetteCorrelator N β τ)) := by
    intro Lseq _ hL_top xseq τ
    unfold infiniteVolumeCubicPlaquetteCorrelator
    have hl := hconv_lift Lseq hL_top xseq τ
    simpa only [liftLocalZeroSliceObservable_cubicScalarPlaquette_eq] using hl
  have hL_ev_top : ∀ μ : Fin 4, Tendsto (fun k => evenHypercubicTorus k μ) atTop atTop :=
    fun _ => by
      rw [Filter.tendsto_atTop_atTop]
      intro B; refine ⟨B, fun k hk => ?_⟩; dsimp [evenHypercubicTorus]; omega
  have hlim0 := hconv evenHypercubicTorus hL_ev_top (fun _ _ => 0) 0
  have hvar_pos : 0 < (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N :=
    mul_pos (by positivity) (haarTraceVariance_pos hN)
  have h0_lb :
      (1 / 9 : ℝ) * Real.exp (-12 * β) * haarTraceVariance N ≤
        infiniteVolumeCubicPlaquetteCorrelator N β 0 :=
    ge_of_tendsto hlim0 (Filter.Eventually.of_forall fun k =>
      (zeroSliceCubicScalarPlaquette_correlator_zero_ge_volumeUniform
        hN (fun _ => by dsimp [evenHypercubicTorus]; omega)
        (le_of_lt hβ_pos) (fun _ => 0)).1)
  have h0_ub : infiniteVolumeCubicPlaquetteCorrelator N β 0 ≤ 1 :=
    le_of_tendsto hlim0 (Filter.Eventually.of_forall fun k =>
      (zeroSliceCubicScalarPlaquette_correlator_zero_ge_volumeUniform
        hN (fun _ => by dsimp [evenHypercubicTorus]; omega)
        (le_of_lt hβ_pos) (fun _ => 0)).2)
  exact ⟨hconv, hm_pos, hvar_pos, h0_lb, h0_ub, hst, hOS, hanti, hsharp⟩

/-- **Strict All-Time Positivity, Explicit Two-Sided Exponential Sandwich, and Effective-Mass
Convergence on Infinite Volume `ℤ⁴` for `infiniteVolumePlaquetteCorrelator` (`0 < β < 1 / 72`)**:
Passes `zeroSliceSpatialPlaquette_correlator_ratio_ge_volumeUniform` to the unique `ℤ⁴`
thermodynamic limit, proving `0 < G_∞(τ)` for **all** `τ : ℕ`, two-sided exponential bounds
`G_∞(0) * r_P(N, β)^τ ≤ G_∞(τ) ≤ G_∞(0) * (72β)^τ`, and convergence of the `ℤ⁴` effective mass
`continuumEffectiveMass 1 G_∞ τ = -log(G_∞(τ + 1) / G_∞(τ))` to a finite positive `ℤ⁴` spectral gap
`-log(72β) ≤ m_Z4 ≤ -log r_P(N, β)`. -/
theorem unique_infiniteVolume_zeroSlicePlaquette_twoSided_and_effectiveMass
    {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) :
    let r_P : ℝ :=
      haarTraceVariance N / (Real.exp (24 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))
    0 < r_P ∧
    (∀ τ : ℕ, 0 < infiniteVolumePlaquetteCorrelator N β τ) ∧
    (∀ τ : ℕ,
      infiniteVolumePlaquetteCorrelator N β 0 * r_P ^ τ ≤
          infiniteVolumePlaquetteCorrelator N β τ ∧
        infiniteVolumePlaquetteCorrelator N β τ ≤
          infiniteVolumePlaquetteCorrelator N β 0 * (72 * β) ^ τ) ∧
    (∃ m_Z4 : ℝ,
      0 < -Real.log (72 * β) ∧
        -Real.log (72 * β) ≤ m_Z4 ∧
        m_Z4 ≤ -Real.log r_P ∧
        Tendsto (continuumEffectiveMass 1 (infiniteVolumePlaquetteCorrelator N β))
          atTop (nhds m_Z4)) := by
  have hN1 : 1 ≤ N := by omega
  let r_P : ℝ :=
    haarTraceVariance N / (Real.exp (24 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))
  have hr_pos : 0 < r_P :=
    div_pos (haarTraceVariance_pos hN) (by positivity)
  rcases unique_infiniteVolume_zeroSlicePlaquette_sharp_massGap hN hβ_pos hβ_lt with
    ⟨hm_pos, h0_lb, _, hOS, _, hsharp⟩
  have h0_pos : 0 < infiniteVolumePlaquetteCorrelator N β 0 :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (haarTraceVariance_pos hN)) h0_lb
  have hlow_all : ∀ τ : ℕ,
      infiniteVolumePlaquetteCorrelator N β 0 * r_P ^ τ ≤
        infiniteVolumePlaquetteCorrelator N β τ := by
    intro τ
    have hlim0 := tendsto_evenHypercubicTorus_infiniteVolumePlaquetteCorrelator hN1 hβ_pos hβ_lt 0
    have hlimτ := tendsto_evenHypercubicTorus_infiniteVolumePlaquetteCorrelator hN1 hβ_pos hβ_lt τ
    have hlim_lhs :
        Tendsto
          (fun k =>
            sliceConnectedCorrelator N (evenHypercubicTorus k) β
              (zeroSliceSpatialPlaquette (fun _ => 0)) 0 * r_P ^ τ)
          atTop
          (nhds (infiniteVolumePlaquetteCorrelator N β 0 * r_P ^ τ)) :=
      hlim0.mul_const (r_P ^ τ)
    refine le_of_tendsto_of_tendsto hlim_lhs hlimτ ?_
    filter_upwards [eventually_ge_atTop (max 1 τ)] with k hk
    have hM2 : 2 ≤ k + 1 := by omega
    have hτ_le : τ ≤ k + 1 := by omega
    have hL2 : ∀ μ : Fin 4, 2 ≤ evenHypercubicTorus k μ := fun _ => by
      dsimp [evenHypercubicTorus]; omega
    exact (zeroSliceSpatialPlaquette_correlator_ratio_ge_volumeUniform
      hN (rfl : evenHypercubicTorus k 0 = 2 * (k + 1)) hM2 hL2 hβ_pos
      (fun _ => 0) hτ_le).2
  have hpos_all : ∀ τ : ℕ, 0 < infiniteVolumePlaquetteCorrelator N β τ := fun τ =>
    lt_of_lt_of_le (mul_pos h0_pos (pow_pos hr_pos τ)) (hlow_all τ)
  have h72_pos : 0 < 72 * β := by linarith
  have hupper_exp : ∀ τ : ℕ,
      infiniteVolumePlaquetteCorrelator N β τ ≤
        infiniteVolumePlaquetteCorrelator N β 0 *
          Real.exp (-(-Real.log (72 * β)) * ((τ : ℝ) * 1)) := by
    intro τ
    have hpow_eq : (72 * β) ^ τ = Real.exp (-(-Real.log (72 * β)) * ((τ : ℝ) * 1)) := by
      conv_lhs => rw [← Real.exp_log h72_pos]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [← hpow_eq]
    exact (hsharp τ).2
  rcases continuumOSCorrelator_pos_and_twoSided_of_pos_one hOS zero_lt_one hupper_exp (hpos_all 1)
    with ⟨_, _, _, ⟨m_Z4, hm_lb, hm_ub0, hm_lim⟩⟩
  have hmeff0_le :
      continuumEffectiveMass 1 (infiniteVolumePlaquetteCorrelator N β) 0 ≤ -Real.log r_P := by
    unfold continuumEffectiveMass
    rw [Nat.zero_add, div_one]
    have h1 := hlow_all 1
    rw [pow_one] at h1
    have hdiv : r_P ≤
        infiniteVolumePlaquetteCorrelator N β 1 / infiniteVolumePlaquetteCorrelator N β 0 := by
      rw [le_div_iff₀ h0_pos]; linarith
    have hlog := Real.log_le_log hr_pos hdiv
    linarith
  exact ⟨hr_pos, hpos_all, fun τ => ⟨hlow_all τ, (hsharp τ).2⟩,
    ⟨m_Z4, hm_pos, hm_lb, le_trans hm_ub0 hmeff0_le, hm_lim⟩⟩

/-- **Strict All-Time Positivity, Explicit Two-Sided Exponential Sandwich, and Effective-Mass
Convergence on Infinite Volume `ℤ⁴` for `infiniteVolumeCubicPlaquetteCorrelator` (`0 < β < 1 / 72`)**:
Passes `zeroSliceCubicScalarPlaquette_correlator_ratio_ge_volumeUniform` to the unique `ℤ⁴`
thermodynamic limit, proving `0 < G_{cubic, ∞}(τ)` for **all** `τ : ℕ`, two-sided exponential
bounds `G_{cubic, ∞}(0) * r_C(N, β)^τ ≤ G_{cubic, ∞}(τ) ≤ G_{cubic, ∞}(0) * (72β)^τ`, and
convergence of the `ℤ⁴` cubic scalar-plaquette effective mass to a finite positive `ℤ⁴` spectral
gap `-log(72β) ≤ m_Z4 ≤ -log r_C(N, β)`. -/
theorem unique_infiniteVolume_zeroSliceCubicPlaquette_twoSided_and_effectiveMass
    {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) :
    let r_C : ℝ :=
      haarTraceVariance N / (9 * Real.exp (48 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))
    0 < r_C ∧
    (∀ τ : ℕ, 0 < infiniteVolumeCubicPlaquetteCorrelator N β τ) ∧
    (∀ τ : ℕ,
      infiniteVolumeCubicPlaquetteCorrelator N β 0 * r_C ^ τ ≤
          infiniteVolumeCubicPlaquetteCorrelator N β τ ∧
        infiniteVolumeCubicPlaquetteCorrelator N β τ ≤
          infiniteVolumeCubicPlaquetteCorrelator N β 0 * (72 * β) ^ τ) ∧
    (∃ m_Z4 : ℝ,
      0 < -Real.log (72 * β) ∧
        -Real.log (72 * β) ≤ m_Z4 ∧
        m_Z4 ≤ -Real.log r_C ∧
        Tendsto (continuumEffectiveMass 1 (infiniteVolumeCubicPlaquetteCorrelator N β))
          atTop (nhds m_Z4)) := by
  let r_C : ℝ :=
    haarTraceVariance N / (9 * Real.exp (48 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4))
  have hr_pos : 0 < r_C :=
    div_pos (haarTraceVariance_pos hN) (by positivity)
  rcases unique_infiniteVolume_zeroSliceCubicPlaquette_sharp_massGap hN hβ_pos hβ_lt with
    ⟨hconv, hm_pos, hvar_pos, h0_lb, _, _, hOS, _, hsharp⟩
  have h0_pos : 0 < infiniteVolumeCubicPlaquetteCorrelator N β 0 :=
    lt_of_lt_of_le hvar_pos h0_lb
  have hL_ev_top : ∀ μ : Fin 4, Tendsto (fun k => evenHypercubicTorus k μ) atTop atTop :=
    fun _ => by
      rw [Filter.tendsto_atTop_atTop]
      intro B; refine ⟨B, fun k hk => ?_⟩; dsimp [evenHypercubicTorus]; omega
  have hlow_all : ∀ τ : ℕ,
      infiniteVolumeCubicPlaquetteCorrelator N β 0 * r_C ^ τ ≤
        infiniteVolumeCubicPlaquetteCorrelator N β τ := by
    intro τ
    have hlim0 := hconv evenHypercubicTorus hL_ev_top (fun _ _ => 0) 0
    have hlimτ := hconv evenHypercubicTorus hL_ev_top (fun _ _ => 0) τ
    have hlim_lhs :
        Tendsto
          (fun k =>
            sliceConnectedCorrelator N (evenHypercubicTorus k) β
              (zeroSliceCubicScalarPlaquette (fun _ => 0)) 0 * r_C ^ τ)
          atTop
          (nhds (infiniteVolumeCubicPlaquetteCorrelator N β 0 * r_C ^ τ)) :=
      hlim0.mul_const (r_C ^ τ)
    refine le_of_tendsto_of_tendsto hlim_lhs hlimτ ?_
    filter_upwards [eventually_ge_atTop (max 1 τ)] with k hk
    have hM2 : 2 ≤ k + 1 := by omega
    have hτ_le : τ ≤ k + 1 := by omega
    have hL2 : ∀ μ : Fin 4, 2 ≤ evenHypercubicTorus k μ := fun _ => by
      dsimp [evenHypercubicTorus]; omega
    exact (zeroSliceCubicScalarPlaquette_correlator_ratio_ge_volumeUniform
      hN (rfl : evenHypercubicTorus k 0 = 2 * (k + 1)) hM2 hL2 hβ_pos
      (fun _ => 0) hτ_le).2
  have hpos_all : ∀ τ : ℕ, 0 < infiniteVolumeCubicPlaquetteCorrelator N β τ := fun τ =>
    lt_of_lt_of_le (mul_pos h0_pos (pow_pos hr_pos τ)) (hlow_all τ)
  have h72_pos : 0 < 72 * β := by linarith
  have hupper_exp : ∀ τ : ℕ,
      infiniteVolumeCubicPlaquetteCorrelator N β τ ≤
        infiniteVolumeCubicPlaquetteCorrelator N β 0 *
          Real.exp (-(-Real.log (72 * β)) * ((τ : ℝ) * 1)) := by
    intro τ
    have hpow_eq : (72 * β) ^ τ = Real.exp (-(-Real.log (72 * β)) * ((τ : ℝ) * 1)) := by
      conv_lhs => rw [← Real.exp_log h72_pos]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [← hpow_eq]
    exact (hsharp τ).2
  rcases continuumOSCorrelator_pos_and_twoSided_of_pos_one hOS zero_lt_one hupper_exp (hpos_all 1)
    with ⟨_, _, _, ⟨m_Z4, hm_lb, hm_ub0, hm_lim⟩⟩
  have hmeff0_le :
      continuumEffectiveMass 1 (infiniteVolumeCubicPlaquetteCorrelator N β) 0 ≤ -Real.log r_C := by
    unfold continuumEffectiveMass
    rw [Nat.zero_add, div_one]
    have h1 := hlow_all 1
    rw [pow_one] at h1
    have hdiv : r_C ≤
        infiniteVolumeCubicPlaquetteCorrelator N β 1 /
          infiniteVolumeCubicPlaquetteCorrelator N β 0 := by
      rw [le_div_iff₀ h0_pos]; linarith
    have hlog := Real.log_le_log hr_pos hdiv
    linarith
  exact ⟨hr_pos, hpos_all, fun τ => ⟨hlow_all τ, (hsharp τ).2⟩,
    ⟨m_Z4, hm_pos, hm_lb, le_trans hm_ub0 hmeff0_le, hm_lim⟩⟩

end TruthMines.YangMills4DMassGap
