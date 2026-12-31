module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorCurveEstimate
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compactness from true weighted curvilinear interface covers

A clipped arc contributes the integral of its actual speed on the
parameter subset. Integrating the pointwise mesh multiplicity against
the weighted speed controls all cells at once. This does not require
the curve to cross a grid line only finitely often. It gives the same
compactness conclusion for finite C¹ frontier-arc covers rather than
straight segments.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Set Filter Classical
open scoped ENNReal BigOperators Topology
noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

variable {κ ι : Type*}

/-- Clipped lengths over the cells are controlled by a single integral
of the original weighted Euclidean speed. Closed cell overlaps are
accounted for by the literal multiplicity K. -/
theorem weighted_arc_clip_sum_le (s : Finset κ) (cells : κ → Set (ℝ × ℝ))
    (hClosed : ∀ j ∈ s, IsClosed (cells j)) (K m : ℝ)
    (hCount : ∀ z, (∑ j ∈ s, (cells j).indicator (fun _ ↦ (1:ℝ)) z) ≤ K)
    (γ : SeparatorArc) (w : ℝ × ℝ → ℝ)
    (hw : IntegrableOn (fun t ↦ w (γ.point t) * γ.speed t) (Icc (0:ℝ) 1))
    (hnonneg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w (γ.point t))
    (hmin : ∀ j ∈ s, ∀ t ∈ Icc (0:ℝ) 1, γ.point t ∈ cells j → m ≤ w (γ.point t)) :
    m * (∑ j ∈ s, γ.clippedArcLength (cells j)) ≤ K * γ.weightedArcLength w := by
  classical
  let I := Icc (0:ℝ) 1
  let μ := (volume : Measure ℝ).restrict I
  let H (t : ℝ) := w (γ.point t)*γ.speed t
  let D (j : κ) := γ.clip (cells j)
  have hH : Integrable H μ := hw
  have hSpeed : Integrable γ.speed μ := γ.continuousOn_speed.integrableOn_compact isCompact_Icc
  have hDm (j : κ) (hj : j ∈ s) : MeasurableSet (D j) := (γ.clip_compact (hClosed j hj)).measurableSet
  have hDsub (j : κ) : D j ⊆ I := γ.clip_subset _
  have hLower (j : κ) (hj : j ∈ s) :
      m * γ.clippedArcLength (cells j) ≤ ∫ t, (D j).indicator H t ∂μ := by
    have he : m * γ.clippedArcLength (cells j) = ∫ t, (D j).indicator (fun t ↦ m * γ.speed t) t ∂μ := by
      rw [integral_indicator (hDm j hj), integral_const_mul]
      congr 1
      change (∫ t in D j, γ.speed t) = ∫ t, γ.speed t ∂μ.restrict (D j)
      rw [show μ = (volume : Measure ℝ).restrict I by rfl,
        Measure.restrict_restrict (hDm j hj), inter_eq_left.mpr (hDsub j)]
    rw [he]
    apply integral_mono_ae ((hSpeed.const_mul m).indicator (hDm j hj)) (hH.indicator (hDm j hj))
    filter_upwards with t
    by_cases ht : t ∈ D j
    · have ht' : t ∈ I ∧ γ.point t ∈ cells j := ht
      simpa [ht,H] using mul_le_mul_of_nonneg_right (hmin j hj t ht'.1 ht'.2) (γ.speed_nonneg t)
    · simp [ht]
  have hInt (j : κ) (hj : j ∈ s) : Integrable ((D j).indicator H) μ :=
    hH.indicator (hDm j hj)
  have hsum : (∑ j ∈ s, ∫ t, (D j).indicator H t ∂μ) ≤ K * ∫ t, H t ∂μ := by
    rw [← integral_finsetSum s hInt, ← integral_const_mul]
    apply integral_mono_ae (integrable_finsetSum s hInt) (hH.const_mul K)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := I) measurableSet_Icc] with t ht
    have hH0 : 0 ≤ H t := mul_nonneg (hnonneg t ht) (γ.speed_nonneg t)
    have heq : (∑ j ∈ s, (D j).indicator H t) =
        (∑ j ∈ s, (cells j).indicator (fun _ ↦ (1:ℝ)) (γ.point t)) * H t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hmem : γ.point t ∈ cells j
      · have hD : t ∈ D j := ⟨ht,hmem⟩
        simp [hD,hmem]
      · have hD : t ∉ D j := fun h ↦ hmem h.2
        simp [hD,hmem]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hCount _) hH0
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum hLower).trans hsum

/-- Summed majority error for arbitrary genuine square cells with a
finite C¹ frontier-arc cover. Each original weighted arc is charged
once with the pointwise grid multiplicity, even if its clipped
parameter set has infinitely many components. -/
theorem squareGrid_majority_sum_le_weightedArcCover (s : Finset κ) (a b : κ → ℝ)
    (h K m : ℝ) (hh : 0 < h) (hm : 0 < m)
    (hCount : ∀ z, (∑ j ∈ s, (Icc (a j) (a j+h) ×ˢ Icc (b j) (b j+h)).indicator
        (fun _ ↦ (1:ℝ)) z) ≤ K)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) (edges : Finset ι) (arcs : ι → SeparatorArc)
    (hcover : frontier E ∩ (⋃ j ∈ s, Icc (a j) (a j+h) ×ˢ Icc (b j) (b j+h)) ⊆
      ⋃ i ∈ edges, (arcs i).point '' Icc (0:ℝ) 1)
    (w : ℝ × ℝ → ℝ)
    (hw : ∀ i ∈ edges, IntegrableOn (fun t ↦ w ((arcs i).point t) * (arcs i).speed t) (Icc (0:ℝ) 1))
    (hnonneg : ∀ i ∈ edges, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w ((arcs i).point t))
    (hmin : ∀ i ∈ edges, ∀ j ∈ s, ∀ t ∈ Icc (0:ℝ) 1,
      (arcs i).point t ∈ Icc (a j) (a j+h) ×ˢ Icc (b j) (b j+h) → m ≤ w ((arcs i).point t)) :
    m * ∑ j ∈ s, squareMajorityError (a j) (b j) h (E.indicator (fun _ ↦ (1:ℝ))) ≤
      2*h*K * ∑ i ∈ edges, (arcs i).weightedArcLength w := by
  classical
  let cells (j : κ) := Icc (a j) (a j+h) ×ˢ Icc (b j) (b j+h)
  have hClosed (j : κ) (_ : j ∈ s) : IsClosed (cells j) := isClosed_Icc.prod isClosed_Icc
  have hlocal (j : κ) (hj : j ∈ s) :
      squareMajorityError (a j) (b j) h (E.indicator (fun _ ↦ (1:ℝ))) ≤
        2*h * ∑ i ∈ edges, (arcs i).clippedArcLength (cells j) := by
    have hcov : frontier E ∩ cells j ⊆ ⋃ i ∈ edges, (arcs i).point '' Icc (0:ℝ) 1 := by
      intro z hz
      exact hcover ⟨hz.1,Set.mem_iUnion₂.mpr ⟨j,hj,hz.2⟩⟩
    exact squareMajorityError_le_arcCover (a j) (b j) h hh E hE edges arcs hcov
  have hedge (i : ι) (hi : i ∈ edges) :
      m * ∑ j ∈ s, (arcs i).clippedArcLength (cells j) ≤ K * (arcs i).weightedArcLength w :=
    weighted_arc_clip_sum_le s cells hClosed K m hCount (arcs i) w
      (hw i hi) (hnonneg i hi) (hmin i hi)
  calc
    _ ≤ m * ∑ j ∈ s, (2*h * ∑ i ∈ edges, (arcs i).clippedArcLength (cells j)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hlocal) hm.le
    _ = 2*h * ∑ i ∈ edges, m * ∑ j ∈ s, (arcs i).clippedArcLength (cells j) := by
      simp_rw [← Finset.mul_sum, Finset.sum_comm (s := s) (t := edges)]
      ring
    _ ≤ 2*h * ∑ i ∈ edges, K * (arcs i).weightedArcLength w :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hedge) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Quantitative fixed-mesh area bound using actual curvilinear
frontier arc lengths, including both polar and residual strips. -/

theorem meshSquare_gridError_le_arcCover {ι : Type*} (L δ h m : ℝ)
    (hL : 0 < L) (hδ : 0 ≤ δ) (hh : 0 < h) (hx : h < 2*L)
    (hy : h < Real.pi-2*δ) (hm : 0 < m)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E)
    (edges : Finset ι) (arcs : ι → SeparatorArc) (w : ℝ × ℝ → ℝ)
    (hcover : frontier E ∩ (Icc (-L) L ×ˢ Icc δ (Real.pi-δ)) ⊆
      ⋃ i ∈ edges, (arcs i).point '' Icc (0:ℝ) 1)
    (hw : ∀ i ∈ edges, IntegrableOn (fun t : ℝ ↦ w ((arcs i).point t) * (arcs i).speed t) (Icc (0:ℝ) 1))
    (hnonneg : ∀ i ∈ edges, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w ((arcs i).point t))
    (hmin : ∀ z ∈ Icc (-L) L ×ˢ Icc δ (Real.pi-δ), m ≤ w z) :
    gridError (rectangleMeasure L)
      (meshIndices (meshCount (2*L) h) (meshCount (Real.pi-2*δ) h))
      (meshSquare L δ h) E ≤
      4*L*δ + h*(Real.pi+2*L) + (8*h/m) * ∑ i ∈ edges, (arcs i).weightedArcLength w := by
  let nx := meshCount (2*L) h
  let ny := meshCount (Real.pi-2*δ) h
  let s := meshIndices nx ny
  let a (i : ℕ × ℕ) := -L+(i.1:ℝ)*h
  let b (i : ℕ × ℕ) := δ+(i.2:ℝ)*h
  have hx1 : (nx:ℝ)*h ≤ 2*L := (meshCount_bounds (2*L) h hh hx).2.1
  have hy1 : (ny:ℝ)*h ≤ Real.pi-2*δ := (meshCount_bounds (Real.pi-2*δ) h hh hy).2.1
  have hCell (i : ℕ × ℕ) (hi : i ∈ s) :
      Icc (a i) (a i+h) ×ˢ Icc (b i) (b i+h) ⊆ Icc (-L) L ×ˢ Icc δ (Real.pi-δ) :=
    meshSquare_subset L δ h hh.le nx ny hx1 hy1 hi
  have hRect (i : ℕ × ℕ) (hi : i ∈ s) :
      Icc (a i) (a i+h) ×ˢ Icc (b i) (b i+h) ⊆ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi := by
    intro z hz
    have hz' := hCell i hi hz
    exact ⟨hz'.1,hδ.trans hz'.2.1,hz'.2.2.trans (by linarith)⟩
  have hcov : frontier E ∩ (⋃ j ∈ s, Icc (a j) (a j+h) ×ˢ Icc (b j) (b j+h)) ⊆
      ⋃ i ∈ edges, (arcs i).point '' Icc (0:ℝ) 1 := by
    intro z hz
    obtain ⟨j,hj,hzj⟩ := Set.mem_iUnion₂.mp hz.2
    exact hcover ⟨hz.1,hCell j hj hzj⟩
  have hbound := squareGrid_majority_sum_le_weightedArcCover s a b h 4 m hh hm
      (meshSquare_multiplicity L δ h hh nx ny) E hE edges arcs hcov w hw hnonneg
      (fun i _ j hj t _ ht ↦ hmin ((arcs i).point t) (hCell j hj ht))
  have heq : (∑ j ∈ s, cellMinorityArea (rectangleMeasure L) E (meshSquare L δ h j))
      = ∑ j ∈ s, squareMajorityError (a j) (b j) h (E.indicator (fun _ ↦ (1:ℝ))) :=
    Finset.sum_congr rfl fun j hj ↦ cellMinorityArea_eq_square L (a j) (b j) h E hE (hRect j hj)
  have hsum : (∑ j ∈ s, squareMajorityError (a j) (b j) h (E.indicator (fun _ ↦ (1:ℝ))))
      ≤ (8*h/m)*∑ i ∈ edges, (arcs i).weightedArcLength w := by
    have h' : m * (∑ j ∈ s, squareMajorityError (a j) (b j) h
        (E.indicator (fun _ ↦ (1:ℝ)))) ≤
        m * ((8*h/m) * ∑ i ∈ edges, (arcs i).weightedArcLength w) := by
      calc
        _ ≤ 2*h*4 * ∑ i ∈ edges, (arcs i).weightedArcLength w := hbound
        _ = _ := by field_simp; ring
    exact le_of_mul_le_mul_left h' hm
  change gridError (rectangleMeasure L) s (meshSquare L δ h) E ≤ _
  unfold gridError
  rw [heq]
  exact add_le_add (meshSquare_omitted_area L δ h hL hδ hh hx hy) hsum

/-- Compactness of the native relaxed region space for regular
representatives with actual finite C¹ frontier-arc covers. The
original weighted length sum must be bounded by the actual cost.
Curved arcs and their clipping are handled by the non-injective
one-dimensional Jacobian inequality; no straight approximation is
assumed. The existential representative is needed since null-set
modifications can change the topological frontier. -/

theorem rectangle_relaxedCost_sublevel_compact_of_weightedArcCovers
    (L : ℝ) (hL : 0 < L) (A : Set (Coloring (rectangleMeasure L)))
    (P : Coloring (rectangleMeasure L) → ℝ≥0∞) {c C : ℝ≥0∞} (hc : c < C) (hC : C < ⊤)
    (w : ℝ × ℝ → ℝ)
    (hweight : ∀ δ : ℝ, 0 < δ → 2*δ < Real.pi →
      ∃ m : ℝ, 0 < m ∧ ∀ z ∈ Icc (-L) L ×ˢ Icc δ (Real.pi-δ), m ≤ w z)
    (hgeom : ∀ δ : ℝ, 0 < δ → 2*δ < Real.pi → ∀ x ∈ A, P x ≤ C →
      ∃ (E : Set (ℝ × ℝ)) (hE : MeasurableSet E), ofRegion (rectangleMeasure L) E hE = x ∧
        ∃ (edges : Finset ℕ) (arcs : ℕ → SeparatorArc),
          frontier E ∩ (Icc (-L) L ×ˢ Icc δ (Real.pi-δ)) ⊆
            (⋃ i ∈ edges, (arcs i).point '' Icc (0:ℝ) 1) ∧
          (∀ i ∈ edges, IntegrableOn (fun t : ℝ ↦ w ((arcs i).point t) * (arcs i).speed t) (Icc (0:ℝ) 1)) ∧
          (∀ i ∈ edges, ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w ((arcs i).point t)) ∧
          ∑ i ∈ edges, (arcs i).weightedArcLength w ≤ (P x).toReal) :
    IsCompact {x | relaxedCost A P x ≤ c} := by
  apply relaxedCost_sublevel_compact A P hc
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let δ := min (Real.pi/4) (ε/(16*L))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδπ : 2*δ < Real.pi := by
    have hle : δ ≤ Real.pi/4 := min_le_left _ _
    linarith [Real.pi_pos]
  have hδε : 4*L*δ ≤ ε/4 := by
    have hle : δ ≤ ε/(16*L) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0 < 16*L)).mp hle
    linarith
  obtain ⟨m,hm,hmin⟩ := hweight δ hδ hδπ
  let B := Real.pi+2*L+8*C.toReal/m
  have hB : 0 < B := by
    unfold B
    positivity
  let h := min (min L ((Real.pi-2*δ)/2)) (ε/(4*B))
  have hh : 0 < h := lt_min (lt_min hL (by linarith)) (by positivity)
  have hh0 : h ≤ L := (min_le_left _ _).trans (min_le_left _ _)
  have hh1 : h ≤ (Real.pi-2*δ)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hx : h < 2*L := by linarith
  have hy : h < Real.pi-2*δ := by linarith
  have hhε : h*B ≤ ε/4 := by
    have hle : h ≤ ε/(4*B) := min_le_right _ _
    have h' := (le_div_iff₀ (by positivity : 0 < 4*B)).mp hle
    linarith
  let s := meshIndices (meshCount (2*L) h) (meshCount (Real.pi-2*δ) h)
  let center (F : Finset (ℕ × ℕ)) :=
    ofRegion (rectangleMeasure L) (gridUnion F (meshSquare L δ h))
      (measurableSet_gridUnion F (meshSquare L δ h) (measurableSet_meshSquare L δ h))
  refine ⟨center '' (↑(s.powerset) : Set (Finset (ℕ × ℕ))), s.powerset.finite_toSet.image _, ?_⟩
  intro x hx'
  obtain ⟨E,hE,he,edges,arcs,hcov,hw,hnonneg,hcost⟩ := hgeom δ hδ hδπ x hx'.1 hx'.2
  obtain ⟨F,hF,hdist⟩ := exists_grid_majority (rectangleMeasure L) s (meshSquare L δ h)
    (measurableSet_meshSquare L δ h) E hE
  refine Set.mem_iUnion₂.mpr ⟨center F, ⟨F,Finset.mem_powerset.mpr hF,rfl⟩, ?_⟩
  change dist x (center F) < ε
  rw [← he]
  apply hdist.trans_lt
  have hcostC : (∑ i ∈ edges, (arcs i).weightedArcLength w) ≤ C.toReal :=
    hcost.trans (ENNReal.toReal_mono hC.ne hx'.2)
  calc
    gridError (rectangleMeasure L) s (meshSquare L δ h) E
      ≤ 4*L*δ + h*(Real.pi+2*L) +
          (8*h/m)*∑ i ∈ edges, (arcs i).weightedArcLength w :=
        meshSquare_gridError_le_arcCover L δ h m hL hδ.le hh hx hy hm E hE edges arcs w hcov hw hnonneg hmin
    _ ≤ 4*L*δ + h*(Real.pi+2*L) + (8*h/m)*C.toReal :=
        add_le_add_right (mul_le_mul_of_nonneg_left hcostC (by positivity)) _
    _ = 4*L*δ + h*B := by unfold B; ring
    _ ≤ ε/4 + ε/4 := add_le_add hδε hhε
    _ < ε := by linarith

/-- The paper's smooth weight has a positive minimum on every
strictly interior compact strip. -/
theorem sin_exp_weight_positive_on_strip (L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ)
    (hδπ : 2*δ < Real.pi) (Q : ℝ × ℝ → ℝ) (hQ : Continuous Q) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ Icc (-L) L ×ˢ Icc δ (Real.pi-δ),
       m ≤ Real.sin z.2 * Real.exp (Q z) := by
  let C : Set (ℝ × ℝ) := Icc (-L) L ×ˢ Icc δ (Real.pi-δ)
  let w (z : ℝ × ℝ) := Real.sin z.2 * Real.exp (Q z)
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hne : C.Nonempty := ⟨(0,Real.pi/2),⟨by constructor <;> linarith,by constructor <;> linarith⟩⟩
  have hw : Continuous w :=
    (Real.continuous_sin.comp continuous_snd).mul (Real.continuous_exp.comp hQ)
  obtain ⟨z,hz,hmin⟩ := hC.exists_isMinOn hne hw.continuousOn
  refine ⟨w z, ?_, fun x hx ↦ hmin hx⟩
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (hδ.trans_le hz.2.1) (by linarith [hz.2.2]))
    (Real.exp_pos _)

/-- The concrete paper weight sin(y) exp(Q) and a finite family of
actual interface arcs contained in the rectangle give compactness for
every finite relaxed sublevel. The original weighted interface cost
may additionally charge nonnegative exterior jumps; only its upper
bound on the sum of the covering interface integrals is used.

The representative of each regular region and its finite geometric
frontier decomposition are explicit inputs. In particular the result
does not replace an existing perimeter by an artificial arc-cover
infimum. -/
theorem rectangle_relaxedCost_sublevel_compact_sinExp
    (L : ℝ) (hL : 0 < L) (Q : ℝ × ℝ → ℝ) (hQ : Continuous Q)
    (A : Set (Coloring (rectangleMeasure L))) (P : Coloring (rectangleMeasure L) → ℝ≥0∞)
    {c : ℝ≥0∞} (hc : c < ⊤)
    (hinterfaces : ∀ x ∈ A, P x < ⊤ →
      ∃ (E : Set (ℝ × ℝ)) (hE : MeasurableSet E), ofRegion (rectangleMeasure L) E hE = x ∧
        ∃ (edges : Finset ℕ) (arcs : ℕ → SeparatorArc),
          frontier E ∩ (Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi) ⊆
            (⋃ i ∈ edges, (arcs i).point '' Icc (0:ℝ) 1) ∧
          (∀ i ∈ edges, ∀ t ∈ Icc (0:ℝ) 1,
            (arcs i).point t ∈ Icc (-L) L ×ˢ Icc (0:ℝ) Real.pi) ∧
          ∑ i ∈ edges, (arcs i).weightedArcLength (fun z ↦ Real.sin z.2 * Real.exp (Q z)) ≤
            (P x).toReal) :
    IsCompact {x | relaxedCost A P x ≤ c} := by
  obtain ⟨C,hcC,hCt⟩ := exists_between hc
  let w (z : ℝ × ℝ) := Real.sin z.2 * Real.exp (Q z)
  have hw : Continuous w :=
    (Real.continuous_sin.comp continuous_snd).mul (Real.continuous_exp.comp hQ)
  apply rectangle_relaxedCost_sublevel_compact_of_weightedArcCovers L hL A P hcC hCt w
  · intro δ hδ hδπ
    exact sin_exp_weight_positive_on_strip L δ hL hδ hδπ Q hQ
  · intro δ hδ hδπ x hx hP
    obtain ⟨E,hE,he,edges,arcs,hcov,hinside,hcost⟩ := hinterfaces x hx (hP.trans_lt hCt)
    refine ⟨E,hE,he,edges,arcs,?_,?_,?_,hcost⟩
    · intro z hz
      exact hcov ⟨hz.1,hz.2.1,hδ.le.trans hz.2.2.1,hz.2.2.2.trans (by linarith)⟩
    · intro i hi
      exact (((hw.comp (arcs i).continuous_point).continuousOn).mul
        (arcs i).continuousOn_speed).integrableOn_compact isCompact_Icc
    · intro i hi t ht
      have hyt := (hinside i hi t ht).2
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hyt.1 hyt.2) (Real.exp_pos _).le

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator
