module

public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionGeometry

/-!
# Maximal-Tree and Acyclic-Forest Gauge Fixing on Finite 4D `SU(N)` Wilson Lattices

Classical tree and forest gauge-fixing equivalence on finite periodic 4D `SU(N)` lattice gauge
theories (Creutz, *Phys. Rev. D* 15 (1977), 1128–1136; Seiler, *Gauge Theories as a Problem
of Constructive Quantum Field Theory and Statistical Mechanics*, Lecture Notes in Physics 159,
Springer, 1982, Section 2.a, Lemma 2.1):

1. **General Ranked Acyclic Forest Gauge Fixing (`IsRankedForest`)**:
   - Any subset `T : Finset (Link4D L)` equipped with a site ranking `rank : Site4D L → ℕ` that
     strictly increases along every link in `T` (`rank e.1 < rank (shiftSite e.1 e.2)`) and enters
     each target site at most once (`target_inj`) admits an explicit path-ordered site gauge
     transformation `forestGauge T rank uT : Site4D L → SUN N` depending solely on the tree links
     `uT : { e // e ∈ T } → SUN N` and pinning every link in `T` identically to `1 : SUN N`.
   - For every integrable (in particular, every continuous) gauge-invariant observable `G`, the
     4D product-Haar integral `∫ U, G U ∂(configHaar N L)`, partition function
     `partitionFunction N L β`, and normalized Gibbs expectations `wilsonExpectation N L β F`,
     `wilsonExpectationC N L β F`, and `∫ U, F U ∂(wilsonMeasure N L β)` reduce identically to the
     chord space `{ e : Link4D L // e ∉ T } → SUN N` with all links in `T` set to `1`.
2. **Canonical Maximal Axial Spanning Comb Tree (`maximalAxialCombTree L`)**:
   - Explicit coordinate-ordered acyclic spanning tree on `Site4D L` of exact cardinality
     `Fintype.card (Site4D L) - 1 = L 0 * L 1 * L 2 * L 3 - 1`, realizing maximal-tree gauge
     fixing and reducing the `4 |Λ|` link degrees of freedom to `3 |Λ| + 1` chords.
3. **Canonical Periodic Even-Slice Intra-Pair Dimer Forest (`evenIntraPairForest L μ₀`)**:
   - Explicit acyclic matching forest along any even-length axis `μ₀` (`L μ₀ = 2 * M`), pinning all
     intra-pair longitudinal links `2 y → 2 y + 1` to `1` for 1-axis periodic coarsening.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Ranked Acyclic Forests and Constructive Path-Ordered Tree Gauge -/

/-- A subset of directed 4D links `T : Finset (Link4D L)` is a ranked acyclic forest with respect
to `rank : Site4D L → ℕ` if every link in `T` strictly increases `rank` and distinct links in `T`
have distinct target sites `shiftSite e.1 e.2` (in-degree at most `1` at every site). -/
structure IsRankedForest {L : Fin 4 → ℕ}
    (T : Finset (Link4D L)) (rank : Site4D L → ℕ) : Prop where
  rank_lt : ∀ e ∈ T, rank e.1 < rank (shiftSite e.1 e.2)
  target_inj : ∀ e₁ ∈ T, ∀ e₂ ∈ T,
    shiftSite e₁.1 e₁.2 = shiftSite e₂.1 e₂.2 → e₁ = e₂

/-- Membership predicate `e ∈ T` packaged as a `Link4D L → Prop` so `Subtype.fintype` unifies
definitionally with `MeasurableEquiv.piEquivPiSubtypeProd`. -/
def InForest {L : Fin 4 → ℕ} (T : Finset (Link4D L)) (e : Link4D L) : Prop :=
  e ∈ T

instance instDecidablePredInForest {L : Fin 4 → ℕ} (T : Finset (Link4D L)) :
    DecidablePred (InForest T) := by
  intro e; unfold InForest; infer_instance

/-- Subtype of links belonging to the gauge-fixed forest `T`. -/
abbrev ForestLinkSub {L : Fin 4 → ℕ} (T : Finset (Link4D L)) :=
  { e : Link4D L // InForest T e }

/-- Subtype of surviving chord links outside the gauge-fixed forest `T`. -/
abbrev ChordLinkSub {L : Fin 4 → ℕ} (T : Finset (Link4D L)) :=
  { e : Link4D L // ¬InForest T e }

/-- Product Haar probability measure on forest link configurations. -/
noncomputable def forestHaar (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L)) :
    Measure (ForestLinkSub T → SUN N) :=
  Measure.pi fun _ : ForestLinkSub T => sunHaar N

/-- Product Haar probability measure on surviving chord link configurations. -/
noncomputable def chordHaar (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L)) :
    Measure (ChordLinkSub T → SUN N) :=
  Measure.pi fun _ : ChordLinkSub T => sunHaar N

instance instIsProbabilityMeasureForestHaar (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L)) :
    IsProbabilityMeasure (forestHaar N T) := by
  unfold forestHaar; infer_instance

instance instIsProbabilityMeasureChordHaar (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L)) :
    IsProbabilityMeasure (chordHaar N T) := by
  unfold chordHaar; infer_instance

/-- Assemble a full 4D gauge configuration from forest links `uT` and chord links `uC`. -/
def assembleForestChordCfg {N : ℕ} {L : Fin 4 → ℕ} (T : Finset (Link4D L))
    (uT : ForestLinkSub T → SUN N) (uC : ChordLinkSub T → SUN N) : GaugeConfig N L :=
  fun e => if h : e ∈ T then uT ⟨e, h⟩ else uC ⟨e, h⟩

/-- Embed a chord configuration into `GaugeConfig N L` by pinning all forest links in `T` to `1`. -/
def forestChordEmbed {N : ℕ} {L : Fin 4 → ℕ} (T : Finset (Link4D L))
    (uC : ChordLinkSub T → SUN N) : GaugeConfig N L :=
  assembleForestChordCfg T (fun _ => 1) uC

@[simp]
theorem assembleForestChordCfg_mem {N : ℕ} {L : Fin 4 → ℕ} (T : Finset (Link4D L))
    (uT : ForestLinkSub T → SUN N) (uC : ChordLinkSub T → SUN N)
    {e : Link4D L} (h : e ∈ T) :
    assembleForestChordCfg T uT uC e = uT ⟨e, h⟩ := by
  simp [assembleForestChordCfg, h]

@[simp]
theorem assembleForestChordCfg_notMem {N : ℕ} {L : Fin 4 → ℕ} (T : Finset (Link4D L))
    (uT : ForestLinkSub T → SUN N) (uC : ChordLinkSub T → SUN N)
    {e : Link4D L} (h : e ∉ T) :
    assembleForestChordCfg T uT uC e = uC ⟨e, h⟩ := by
  simp [assembleForestChordCfg, h]

@[simp]
theorem forestChordEmbed_mem {N : ℕ} {L : Fin 4 → ℕ} (T : Finset (Link4D L))
    (uC : ChordLinkSub T → SUN N) {e : Link4D L} (h : e ∈ T) :
    forestChordEmbed T uC e = 1 := by
  simp [forestChordEmbed, h]

@[simp]
theorem forestChordEmbed_notMem {N : ℕ} {L : Fin 4 → ℕ} (T : Finset (Link4D L))
    (uC : ChordLinkSub T → SUN N) {e : Link4D L} (h : e ∉ T) :
    forestChordEmbed T uC e = uC ⟨e, h⟩ := by
  simp [forestChordEmbed, h]

theorem continuous_forestChordEmbed {N : ℕ} {L : Fin 4 → ℕ} (T : Finset (Link4D L)) :
    Continuous (forestChordEmbed (N := N) T) := by
  refine continuous_pi fun e => ?_
  by_cases h : e ∈ T
  · have hfn : (fun uC : ChordLinkSub T → SUN N => forestChordEmbed T uC e) = fun _ => 1 :=
      funext fun uC => forestChordEmbed_mem T uC h
    rw [hfn]
    exact continuous_const
  · have hfn : (fun uC : ChordLinkSub T → SUN N => forestChordEmbed T uC e) =
        fun uC => uC ⟨e, h⟩ :=
      funext fun uC => forestChordEmbed_notMem T uC h
    rw [hfn]
    exact continuous_apply (⟨e, h⟩ : ChordLinkSub T)
/-- Incoming forest links of `T` terminating at site `y : Site4D L`. -/
def incomingForestLinks {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L)) (y : Site4D L) :
    Finset (ForestLinkSub T) :=
  Finset.univ.filter fun e => shiftSite e.1.1 e.1.2 = y

theorem incomingForestLinks_subsingleton {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) (y : Site4D L) :
    ∀ e₁ ∈ incomingForestLinks T y, ∀ e₂ ∈ incomingForestLinks T y, e₁ = e₂ := by
  intro e₁ h₁ e₂ h₂
  simp only [incomingForestLinks, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  ext1
  exact hT.target_inj e₁.1 e₁.2 e₂.1 e₂.2 (h₁.trans h₂.symm)

/-- Finite-depth iterative path-product tree gauge solver along `T`:
`g_{k+1}(y) = g_k(x) * uT(x, μ)` if `(x, μ) ∈ T` enters `y`, and `1` at roots. -/
noncomputable def forestGaugeAux {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L))
    (uT : ForestLinkSub T → SUN N) : ℕ → Site4D L → SUN N
  | 0, _ => 1
  | k + 1, y =>
      if h : (incomingForestLinks T y).Nonempty then
        let e := h.choose
        forestGaugeAux T uT k e.1.1 * uT e
      else 1

private theorem forestGaugeAux_stabilize {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank)
    (uT : ForestLinkSub T → SUN N) :
    ∀ (r : ℕ) (y : Site4D L), rank y ≤ r → ∀ k : ℕ, rank y ≤ k →
      forestGaugeAux T uT k y = forestGaugeAux T uT (rank y) y
  | 0, y, hy0, k, _ => by
      have hry : rank y = 0 := Nat.eq_zero_of_le_zero hy0
      rw [hry]
      cases k with
      | zero => rfl
      | succ m =>
          have hempty : ¬(incomingForestLinks T y).Nonempty := by
            intro hne
            let e := hne.choose
            have he_mem : e ∈ incomingForestLinks T y := hne.choose_spec
            simp only [incomingForestLinks, Finset.mem_filter, Finset.mem_univ, true_and]
              at he_mem
            have hlt := hT.rank_lt e.1 e.2
            rw [he_mem, hry] at hlt
            exact Nat.not_lt_zero _ hlt
          simp [forestGaugeAux, hempty]
  | r + 1, y, hyr, k, hyk => by
      by_cases hle : rank y ≤ r
      · exact forestGaugeAux_stabilize hT uT r y hle k hyk
      · have hry : rank y = r + 1 := by omega
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
        by_cases hne : (incomingForestLinks T y).Nonempty
        · let e := hne.choose
          have he_mem : e ∈ incomingForestLinks T y := hne.choose_spec
          simp only [incomingForestLinks, Finset.mem_filter, Finset.mem_univ, true_and]
            at he_mem
          have hlt : rank e.1.1 < rank y := by
            simpa [he_mem] using hT.rank_lt e.1 e.2
          have hle_r : rank e.1.1 ≤ r := by omega
          have hle_m : rank e.1.1 ≤ m := by omega
          have ih_m := forestGaugeAux_stabilize hT uT r e.1.1 hle_r m hle_m
          have ih_r := forestGaugeAux_stabilize hT uT r e.1.1 hle_r r hle_r
          rw [hry]
          simp only [forestGaugeAux, hne, ↓reduceDIte]
          change forestGaugeAux T uT m e.1.1 * uT e = forestGaugeAux T uT r e.1.1 * uT e
          rw [ih_m, ih_r]
        · rw [hry]
          simp [forestGaugeAux, hne]

/-- Upper bound `1 + max_{x ∈ Λ} rank(x)` beyond which `forestGaugeAux` has stabilized everywhere. -/
def forestMaxDepth {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (rank : Site4D L → ℕ) : ℕ :=
  (Finset.univ.sup rank) + 1

/-- Constructive path-ordered site gauge field `g_T : Site4D L → SUN N` depending solely on the
forest links `uT` and pinning every link in `T` identically to `1`. -/
noncomputable def forestGauge {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (T : Finset (Link4D L)) (rank : Site4D L → ℕ)
    (uT : ForestLinkSub T → SUN N) : Site4D L → SUN N :=
  forestGaugeAux T uT (forestMaxDepth rank)

theorem forestGauge_target_eq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank)
    (uT : ForestLinkSub T → SUN N) (e : ForestLinkSub T) :
    forestGauge T rank uT (shiftSite e.1.1 e.1.2) =
      forestGauge T rank uT e.1.1 * uT e := by
  let y := shiftSite e.1.1 e.1.2
  have he_in : e ∈ incomingForestLinks T y := by
    simp [incomingForestLinks, y]
  have hne : (incomingForestLinks T y).Nonempty := ⟨e, he_in⟩
  have hchoose : hne.choose = e :=
    incomingForestLinks_subsingleton hT y _ hne.choose_spec e he_in
  have hy_le : rank y ≤ Finset.univ.sup rank := Finset.le_sup (Finset.mem_univ y)
  have hx_lt : rank e.1.1 < rank y := hT.rank_lt e.1 e.2
  unfold forestGauge forestMaxDepth
  set K := Finset.univ.sup rank
  have hstep : forestGaugeAux T uT (K + 1) y =
      forestGaugeAux T uT K hne.choose.1.1 * uT hne.choose := by
    simp [forestGaugeAux, hne]
  rw [hstep, hchoose]
  have h1 := forestGaugeAux_stabilize hT uT (rank e.1.1) e.1.1 le_rfl K (by omega)
  have h2 := forestGaugeAux_stabilize hT uT (rank e.1.1) e.1.1 le_rfl (K + 1) (by omega)
  rw [h1, h2]

theorem gaugeTransform_forestGauge_eq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank)
    (uT : ForestLinkSub T → SUN N) (uC : ChordLinkSub T → SUN N) :
    gaugeTransform (forestGauge T rank uT) (assembleForestChordCfg T uT uC) =
      forestChordEmbed T (fun ec =>
        forestGauge T rank uT ec.1.1 * uC ec *
          (forestGauge T rank uT (shiftSite ec.1.1 ec.1.2))⁻¹) := by
  let g := forestGauge T rank uT
  funext e
  by_cases h : e ∈ T
  · rw [forestChordEmbed_mem T _ h]
    unfold gaugeTransform
    rw [assembleForestChordCfg_mem T uT uC h]
    have hgt : g (shiftSite e.1 e.2) = g e.1 * uT ⟨e, h⟩ :=
      forestGauge_target_eq hT uT ⟨e, h⟩
    change g e.1 * uT ⟨e, h⟩ * (g (shiftSite e.1 e.2))⁻¹ = 1
    rw [hgt]
    group
  · rw [forestChordEmbed_notMem T _ h]
    unfold gaugeTransform
    rw [assembleForestChordCfg_notMem T uT uC h]

/-! ## Section 2: Product-Haar and 4D Wilson Gibbs Reduction to the Chord Space -/

/-- The chord reduction needs invariance only under the chosen forest
normalization on each original forest/chord configuration. -/
theorem integral_configHaar_eq_chordHaar_of_forestInvariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank)
    {G : GaugeConfig N L → E} (hG_int : Integrable G (configHaar N L))
    (hG_gauge : ∀ (uT : ForestLinkSub T → SUN N) (uC : ChordLinkSub T → SUN N),
      G (gaugeTransform (forestGauge T rank uT) (assembleForestChordCfg T uT uC)) =
        G (assembleForestChordCfg T uT uC)) :
    (∫ U : GaugeConfig N L, G U ∂(configHaar N L)) =
      ∫ uC : ChordLinkSub T → SUN N, G (forestChordEmbed T uC) ∂(chordHaar N T) := by
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN N) (InForest T)
  have hmp : MeasurePreserving eSplit (configHaar N L) ((forestHaar N T).prod (chordHaar N T)) := by
    unfold configHaar forestHaar chordHaar
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => sunHaar N) (InForest T)
  have hsymm_eq : ∀ p : (ForestLinkSub T → SUN N) × (ChordLinkSub T → SUN N),
      eSplit.symm p = assembleForestChordCfg T p.1 p.2 := by
    intro p
    funext e
    by_cases h : e ∈ T
    · rw [assembleForestChordCfg_mem T p.1 p.2 h]
      exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos
        (fun _ : Link4D L => SUN N) (InForest T) p h
    · rw [assembleForestChordCfg_notMem T p.1 p.2 h]
      exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg
        (fun _ : Link4D L => SUN N) (InForest T) p h
  have hG_prod_int : Integrable (fun p => G (eSplit.symm p))
      ((forestHaar N T).prod (chordHaar N T)) :=
    hmp.symm.integrable_comp_of_integrable hG_int
  rw [← hmp.symm.integral_comp' G, integral_prod _ hG_prod_int]
  have hfiber : ∀ uT : ForestLinkSub T → SUN N,
      (∫ uC : ChordLinkSub T → SUN N, G (eSplit.symm (uT, uC)) ∂(chordHaar N T)) =
        ∫ uC : ChordLinkSub T → SUN N, G (forestChordEmbed T uC) ∂(chordHaar N T) := by
    intro uT
    let gT := forestGauge T rank uT
    let eqC := leftRightMulPiEquiv
      (fun ec : ChordLinkSub T => gT ec.1.1)
      (fun ec : ChordLinkSub T => (gT (shiftSite ec.1.1 ec.1.2))⁻¹)
    have hmpC : MeasurePreserving eqC (chordHaar N T) (chordHaar N T) := by
      unfold chordHaar
      exact measurePreserving_leftRightMulPiEquiv _ _
    have hpt : ∀ uC : ChordLinkSub T → SUN N,
        G (eSplit.symm (uT, uC)) = G (forestChordEmbed T (eqC uC)) := by
      intro uC
      rw [hsymm_eq (uT, uC), ← hG_gauge uT uC,
        gaugeTransform_forestGauge_eq hT uT uC]
      rfl
    simp_rw [hpt]
    exact hmpC.integral_comp' (fun uC => G (forestChordEmbed T uC))
  simp_rw [hfiber]
  rw [integral_const]
  have huniv : (forestHaar N T).real Set.univ = 1 := by simp [Measure.real, measure_univ]
  rw [huniv, one_smul]

/-- **Ranked-Forest Gauge-Fixing Theorem for Banach-Valued Product-Haar Integrals**:
For any ranked acyclic forest `T` on `Site4D L` and any integrable gauge-invariant observable
`G : GaugeConfig N L → E`, integrating `G` against `configHaar N L` equals integrating
`G (forestChordEmbed T uC)` against `chordHaar N T` (with all links in `T` pinned to `1`). -/
theorem integral_configHaar_eq_chordHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank)
    {G : GaugeConfig N L → E} (hG_int : Integrable G (configHaar N L))
    (hG_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), G (gaugeTransform g U) = G U) :
    (∫ U : GaugeConfig N L, G U ∂(configHaar N L)) =
      ∫ uC : ChordLinkSub T → SUN N, G (forestChordEmbed T uC) ∂(chordHaar N T) :=
  integral_configHaar_eq_chordHaar_of_forestInvariant hT hG_int fun uT uC =>
    hG_gauge (forestGauge T rank uT) (assembleForestChordCfg T uT uC)

/-- **Exact Partition-Function Invariance Under Ranked-Forest Gauge Fixing**:
Pinning all links in a ranked acyclic forest `T` to `1 : SUN N` leaves the 4D `SU(N)` Wilson
partition function `partitionFunction N L β` identically unchanged for every `β : ℝ`. -/
theorem partitionFunction_eq_chordHaar_integral
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) (β : ℝ) :
    partitionFunction N L β =
      ∫ uC : ChordLinkSub T → SUN N,
        boltzmannWeight β (forestChordEmbed T uC) ∂(chordHaar N T) := by
  unfold partitionFunction
  refine integral_configHaar_eq_chordHaar hT ?_ ?_
  · exact (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro g U
    unfold boltzmannWeight
    rw [wilsonAction_gaugeTransform]

/-- **Real 4D Wilson Gibbs Expectation Equivalence Under Ranked-Forest Gauge Fixing**. -/
theorem wilsonExpectation_eq_chordHaar
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) (β : ℝ)
    {F : GaugeConfig N L → ℝ} (hF_int : Integrable F (configHaar N L))
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U) :
    wilsonExpectation N L β F =
      (∫ uC : ChordLinkSub T → SUN N,
        F (forestChordEmbed T uC) * boltzmannWeight β (forestChordEmbed T uC)
        ∂(chordHaar N T)) /
      (∫ uC : ChordLinkSub T → SUN N,
        boltzmannWeight β (forestChordEmbed T uC) ∂(chordHaar N T)) := by
  unfold wilsonExpectation
  rw [partitionFunction_eq_chordHaar_integral N L hT β]
  refine congrArg (· / _) ?_
  have hFB_int : Integrable (fun U => F U * boltzmannWeight β U) (configHaar N L) := by
    have hB_bdd : ∃ C, ∀ U : GaugeConfig N L, ‖boltzmannWeight β U‖ ≤ C :=
      isCompact_univ.exists_bound_of_continuousOn (continuous_boltzmannWeight β).continuousOn
        |> fun ⟨C, hC⟩ => ⟨C, fun U => hC U (Set.mem_univ U)⟩
    rcases hB_bdd with ⟨C, hC⟩
    simpa only [mul_comm (F _)] using
      hF_int.bdd_mul (continuous_boltzmannWeight β).aestronglyMeasurable
        (Filter.Eventually.of_forall hC)
  refine integral_configHaar_eq_chordHaar hT hFB_int fun g U => ?_
  rw [hF_gauge g U]
  unfold boltzmannWeight
  rw [wilsonAction_gaugeTransform]

/-- **Complex 4D Wilson Gibbs Expectation Equivalence Under Ranked-Forest Gauge Fixing**. -/
theorem wilsonExpectationC_eq_chordHaar
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) (β : ℝ)
    {F : GaugeConfig N L → ℂ} (hF_int : Integrable F (configHaar N L))
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U) :
    wilsonExpectationC N L β F =
      (∫ uC : ChordLinkSub T → SUN N,
        (boltzmannWeight β (forestChordEmbed T uC) : ℂ) * F (forestChordEmbed T uC)
        ∂(chordHaar N T)) /
      Complex.ofReal (∫ uC : ChordLinkSub T → SUN N,
        boltzmannWeight β (forestChordEmbed T uC) ∂(chordHaar N T)) := by
  unfold wilsonExpectationC
  rw [partitionFunction_eq_chordHaar_integral N L hT β]
  congr 1
  have hB_cont : Continuous (fun U : GaugeConfig N L => (boltzmannWeight β U : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)
  have hB_bdd : ∃ C, ∀ U : GaugeConfig N L, ‖(boltzmannWeight β U : ℂ)‖ ≤ C :=
    isCompact_univ.exists_bound_of_continuousOn hB_cont.continuousOn
      |> fun ⟨C, hC⟩ => ⟨C, fun U => hC U (Set.mem_univ U)⟩
  rcases hB_bdd with ⟨C, hC⟩
  have hBF_int : Integrable (fun U => (boltzmannWeight β U : ℂ) * F U) (configHaar N L) :=
    hF_int.bdd_mul hB_cont.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  refine integral_configHaar_eq_chordHaar hT hBF_int fun g U => ?_
  rw [hF_gauge g U]
  unfold boltzmannWeight
  rw [wilsonAction_gaugeTransform]

/-- **`wilsonMeasure` Expectation Equivalence Under Ranked-Forest Gauge Fixing**. -/
theorem integral_wilsonMeasure_eq_chordHaar
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {T : Finset (Link4D L)} {rank : Site4D L → ℕ} (hT : IsRankedForest T rank) (β : ℝ)
    {F : GaugeConfig N L → ℝ} (hF_int : Integrable F (configHaar N L))
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U) :
    (∫ U, F U ∂(wilsonMeasure N L β)) =
      (∫ uC : ChordLinkSub T → SUN N,
        F (forestChordEmbed T uC) * boltzmannWeight β (forestChordEmbed T uC)
        ∂(chordHaar N T)) /
      (∫ uC : ChordLinkSub T → SUN N,
        boltzmannWeight β (forestChordEmbed T uC) ∂(chordHaar N T)) := by
  rw [integral_wilsonMeasure, wilsonExpectation_eq_chordHaar N L hT β hF_int hF_gauge]
/-! ## Section 3: Canonical Maximal Axial Spanning Comb Tree (`|Λ| - 1` Links) -/

/-- Total coordinate depth `(x 0).val + (x 1).val + (x 2).val + (x 3).val` on `Site4D L`. -/
def axialSiteRank {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (x : Site4D L) : ℕ :=
  ∑ μ : Fin 4, (x μ).val

/-- Explicit coordinate-ordered maximal axial spanning comb tree on `Site4D L` realizing
maximal-tree gauge fixing (cf. Creutz, *Phys. Rev. D* 15 (1977), 1128–1136, Section II; Seiler,
*Lecture Notes in Physics* 159, Springer, 1982, Section 2.a, Lemma 2.1):
link `(x, μ)` belongs to `maximalAxialCombTree L` iff stepping along `μ` does not wrap around
`L μ` (`(x μ).val + 1 < L μ`) and all higher-index coordinates vanish (`∀ ν > μ, x ν = 0`). -/
def maximalAxialCombTree (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Finset (Link4D L) :=
  Finset.univ.filter fun e =>
    (e.1 e.2).val + 1 < L e.2 ∧ ∀ ν : Fin 4, e.2 < ν → e.1 ν = 0

theorem isRankedForest_maximalAxialCombTree (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    IsRankedForest (maximalAxialCombTree L) axialSiteRank where
  rank_lt := by
    intro ⟨x, μ⟩ he
    simp only [maximalAxialCombTree, Finset.mem_filter, Finset.mem_univ, true_and] at he
    dsimp only at he ⊢
    unfold axialSiteRank
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ),
      ← Finset.add_sum_erase Finset.univ (fun ν => ((shiftSite x μ) ν).val) (Finset.mem_univ μ)]
    have hrest : ∑ ν ∈ Finset.univ.erase μ, ((shiftSite x μ) ν).val =
        ∑ ν ∈ Finset.univ.erase μ, (x ν).val := by
      refine Finset.sum_congr rfl fun ν hν => ?_
      have hne : ν ≠ μ := Finset.ne_of_mem_erase hν
      simp [shiftSite, Function.update_of_ne hne]
    rw [hrest, val_shiftSite_self_of_lt he.1]
    omega
  target_inj := by
    intro ⟨x₁, μ₁⟩ h₁ ⟨x₂, μ₂⟩ h₂ hshift
    simp only [maximalAxialCombTree, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hμ_eq : μ₁ = μ₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hz : (shiftSite x₁ μ₁) μ₂ = 0 := by
          simp [shiftSite, Function.update_of_ne (ne_of_gt hlt), h₁.2 μ₂ hlt]
        have hnz : ((shiftSite x₂ μ₂) μ₂).val = (x₂ μ₂).val + 1 := val_shiftSite_self_of_lt h₂.1
        rw [hshift] at hz
        have hv0 : ((0 : ZMod (L μ₂))).val = 0 := ZMod.val_zero
        rw [hz, hv0] at hnz
        omega
      · have hz : (shiftSite x₂ μ₂) μ₁ = 0 := by
          simp [shiftSite, Function.update_of_ne (ne_of_gt hgt), h₂.2 μ₁ hgt]
        have hnz : ((shiftSite x₁ μ₁) μ₁).val = (x₁ μ₁).val + 1 := val_shiftSite_self_of_lt h₁.1
        rw [← hshift] at hz
        have hv0 : ((0 : ZMod (L μ₁))).val = 0 := ZMod.val_zero
        rw [hz, hv0] at hnz
        omega
    subst hμ_eq
    congr 1
    ext ν
    by_cases hν : ν = μ₁
    · subst hν
      have hs := congrFun hshift ν
      simp only [shiftSite, Function.update_self] at hs
      exact add_right_cancel hs
    · have hs := congrFun hshift ν
      simpa [shiftSite, Function.update_of_ne hν] using hs

/-- Exact cardinality `|Λ| - 1` of the coordinate-ordered maximal axial spanning comb tree on
`Site4D L`. -/
theorem card_maximalAxialCombTree (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    (maximalAxialCombTree L).card = Fintype.card (Site4D L) - 1 := by
  have hbij : (maximalAxialCombTree L).card = (Finset.univ.erase (0 : Site4D L)).card := by
    refine Finset.card_bij (fun e _ => shiftSite e.1 e.2) ?_ ?_ ?_
    · intro ⟨x, μ⟩ he
      simp only [maximalAxialCombTree, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hzero
      have hval := val_shiftSite_self_of_lt he.1
      rw [hzero] at hval
      change ((0 : ZMod (L μ))).val = (x μ).val + 1 at hval
      rw [ZMod.val_zero] at hval
      omega
    · intro e₁ h₁ e₂ h₂ hsh
      exact (isRankedForest_maximalAxialCombTree L).target_inj e₁ h₁ e₂ h₂ hsh
    · intro y hy
      rw [Finset.mem_erase] at hy
      let nz : Finset (Fin 4) := Finset.univ.filter fun ν => y ν ≠ 0
      have hnz_ne : nz.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hy.1
        ext ν
        change y ν = 0
        by_contra hν
        have hmem : ν ∈ nz := by simp [nz, hν]
        rw [hempty] at hmem
        exact Finset.notMem_empty ν hmem
      let μ := nz.max' hnz_ne
      have hμ_mem : μ ∈ nz := Finset.max'_mem nz hnz_ne
      have hyμ_ne : y μ ≠ 0 := (Finset.mem_filter.mp hμ_mem).2
      have hy_gt : ∀ ν : Fin 4, μ < ν → y ν = 0 := by
        intro ν hlt
        by_contra hν_ne
        have hν_in : ν ∈ nz := by simp [nz, hν_ne]
        exact not_le_of_gt hlt (Finset.le_max' nz ν hν_in)
      let x : Site4D L := Function.update y μ (y μ - 1)
      refine ⟨(x, μ), ?_, ?_⟩
      · simp only [maximalAxialCombTree, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · have hyμ_pos : 0 < (y μ).val := Nat.pos_of_ne_zero fun h0 =>
            hyμ_ne (by rw [← ZMod.natCast_zmod_val (y μ), h0, Nat.cast_zero])
          have hxμ_eq : x μ = (((y μ).val - 1 : ℕ) : ZMod (L μ)) := by
            simp only [x, Function.update_self]
            have hadd : ((((y μ).val - 1 : ℕ) : ZMod (L μ)) + 1) = y μ := by
              rw [Nat.cast_sub hyμ_pos, Nat.cast_one, sub_add_cancel, ZMod.natCast_zmod_val]
            exact (eq_sub_of_add_eq hadd).symm
          have hlt_L : (y μ).val < L μ := ZMod.val_lt (y μ)
          rw [hxμ_eq, ZMod.val_natCast_of_lt (by omega)]
          omega
        · intro ν hlt
          simp [x, Function.update_of_ne (ne_of_gt hlt), hy_gt ν hlt]
      · ext ν
        by_cases hν : ν = μ
        · subst hν
          simp [shiftSite, x]
        · simp [shiftSite, x, Function.update_of_ne hν]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ (0 : Site4D L)), Finset.card_univ]

/-! ## Section 4: Canonical Periodic Even-Slice Intra-Pair Dimer Forest -/

/-- Binary parity rank `(x μ₀).val % 2 ∈ {0, 1}` along spacetime axis `μ₀`. -/
def evenOddSiteRank {L : Fin 4 → ℕ} (μ₀ : Fin 4) (x : Site4D L) : ℕ :=
  (x μ₀).val % 2

/-- Periodic even-slice intra-pair matching forest along axis `μ₀`: consists of all longitudinal
links `(x, μ₀)` starting on an even slice `(x μ₀).val % 2 = 0` (`2 y → 2 y + 1`). -/
def evenIntraPairForest (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (μ₀ : Fin 4) :
    Finset (Link4D L) :=
  Finset.univ.filter fun e => e.2 = μ₀ ∧ (e.1 μ₀).val % 2 = 0

theorem isRankedForest_evenIntraPairForest {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {μ₀ : Fin 4} {M : ℕ} (heven : L μ₀ = 2 * M) :
    IsRankedForest (evenIntraPairForest L μ₀) (evenOddSiteRank μ₀) where
  rank_lt := by
    intro ⟨x, μ⟩ he
    simp only [evenIntraPairForest, Finset.mem_filter, Finset.mem_univ, true_and] at he
    dsimp only at he ⊢
    rcases he with ⟨rfl, hpar⟩
    have hlt_L : (x μ).val < L μ := ZMod.val_lt (x μ)
    have hlt1 : (x μ).val + 1 < L μ := by omega
    unfold evenOddSiteRank
    rw [val_shiftSite_self_of_lt hlt1]
    omega
  target_inj := by
    intro ⟨x₁, μ₁⟩ h₁ ⟨x₂, μ₂⟩ h₂ hshift
    simp only [evenIntraPairForest, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    dsimp only at h₁ h₂ hshift
    have hμ₂ : μ₁ = μ₂ := h₁.1.trans h₂.1.symm
    subst hμ₂
    congr 1
    ext ν
    by_cases hν : ν = μ₁
    · subst hν
      have hs := congrFun hshift ν
      simp only [shiftSite, Function.update_self] at hs
      exact add_right_cancel hs
    · have hs := congrFun hshift ν
      simpa [shiftSite, Function.update_of_ne hν] using hs

end TruthMines.Core.MeasureTheory.GaugeTheory
