module

public import TruthMines.Core.Probability.StatMech.Ising.Magnetization
public import TruthMines.Core.Probability.StatMech.Percolation.Uniqueness
public import TruthMines.Core.Probability.StatMech.Potts.Decomposition

/-!
# Uniqueness of the Gibbs measure of the Ising model in a magnetic field

**In a magnetic field `h ≠ 0` the ferromagnetic Ising model has exactly one Gibbs measure**, at
every temperature, on every countable graph which is vertex-transitive and amenable
(`existsUnique_isGibbsMeasure_ising`), and in particular on `ℤ^d` for every `d`
(`integerLattice_existsUnique_isGibbsMeasure_ising`). Amenable means that there are finite sets
whose outer boundary is arbitrarily small compared with their size.

By `existsUnique_isGibbsMeasure_ising_iff` it is enough that the magnetizations for the boundary
conditions `true` and `false` agree. Let `Z⁺ h` and `Z⁻ h` be the partition functions in a volume
`Λ` with these boundary conditions, and let `N` be the number of sites in `Λ`.

1. The logarithm of the partition function is convex in `h`, and its derivative is the sum of the
   mean spins (`mul_sum_integral_isingSpin_le`). So, for `t > 0`, `t` times the difference of these
   sums for the two boundary conditions is at most
   `log Z⁺ (h + t) - log Z⁺ h + log Z⁻ (h - t) - log Z⁻ h`.
2. Without the interactions across the boundary, `Z⁺` and `Z⁻` have the same value. These
   interactions change each logarithm by at most `β` times the number of the boundary edges
   (`abs_log_sum_isingWeight_sub_le`).
3. For `h ≠ 0`, the theorem of Lee and Yang bounds the remaining second difference by `N` times a
   function of the order `t ^ 2` (`log_freePartition_add_log_freePartition_le`).
4. By monotonicity in the volume and transitivity, the difference of the sums is at least `N` times
   the difference of the magnetizations. Divide by `N t`, let the volume increase, and then let `t`
   tend to `0`.

So the differentiability of the pressure is used only in the form of bounds in finite volume, and
the existence of the pressure is not needed.

Lebowitz and Martin-Löf proved uniqueness for `h ≠ 0` on `ℤ^d` from the theorem of Lee and Yang.
Jonasson and Steif treated amenable quasi-transitive graphs, and showed that uniqueness can fail for
some `h ≠ 0` on graphs which are not amenable.

References: J. L. Lebowitz and A. Martin-Löf, *On the uniqueness of the equilibrium state for Ising
spin systems*, Comm. Math. Phys. 25 (1972) 276–282; J. Jonasson and J. E. Steif, *Amenability and
phase transition in the Ising model*, J. Theoret. Probab. 12 (1999) 549–559.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Filter Topology

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V} {β h : ℝ}

/-! ## Invariance under automorphisms -/

/-- The magnetization does not change under an automorphism of the graph. -/
theorem isingMagnetization_map (hβ : 0 ≤ β) (φ : G ≃g G) (h : ℝ) (b : Bool) (x : V) :
    isingMagnetization G β h b (φ x) = isingMagnetization G β h b x := by
  have h₁ (Λ : Finset V) :
      ∫ σ, isingSpin (σ (φ x)) ∂isingMeasure G (Λ.map φ.toEquiv.toEmbedding) β h (fun _ ↦ b) =
        ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ b := by
    rw [isingMeasure, integral_weightMeasure_map (isingWeight_pos _ β h) φ.toEquiv Λ _
      (measurable_isingSpin_apply (φ x))]
    simp only [isingWeight_map]
    refine integral_congr_ae (.of_forall fun σ ↦ ?_)
    exact congrArg (fun y ↦ isingSpin (σ y)) (φ.toEquiv.symm_apply_apply x)
  have h₂ : Tendsto (fun Λ : Finset V ↦ Λ.map φ.toEquiv.toEmbedding) atTop atTop :=
    tendsto_atTop_atTop.2 fun Λ ↦ ⟨Λ.map φ.toEquiv.symm.toEmbedding, fun Λ' hΛ' y hy ↦ by
      refine Finset.mem_map.2 ⟨φ.toEquiv.symm y, hΛ' (Finset.mem_map_of_mem _ hy), ?_⟩
      exact φ.toEquiv.apply_symm_apply y⟩
  refine tendsto_nhds_unique ((tendsto_isingMagnetization hβ h b (φ x)).comp h₂) ?_
  simp only [Function.comp_def, h₁]
  exact tendsto_isingMagnetization hβ h b x

/-! ## Comparison with the free boundary condition -/

variable (G) in
/-- The edges of `G` inside `Λ`, as edges on the type of the sites in `Λ`. -/
noncomputable def innerEdges (Λ : Finset V) : Finset (Sym2 Λ) :=
  (edgesWithin G Λ).preimage (Sym2.map (↑)) (Sym2.map.injective Subtype.val_injective).injOn

open Classical in
/-- The weight of a configuration in `Λ`, up to a factor `exp u` which comes from the interactions
across the boundary. -/
private theorem exists_isingWeight_extendSpin_eq (hβ : 0 ≤ β) (Λ : Finset V) (h : ℝ) (η : V → Bool)
    (τ : Λ → Bool) : ∃ u : ℝ, |u| ≤ β * (edgesMeeting G Λ \ edgesWithin G Λ).card ∧
      isingWeight G Λ β h (extendSpin Λ η τ) = Real.exp u *
        (Real.exp (β * (innerEdges G Λ).card) *
          (edgeWeight (innerEdges G Λ) (fun _ ↦ Real.exp (-2 * β)) τ *
            Real.exp (h * ∑ x, isingSpin (τ x)))) := by
  refine ⟨β * ∑ e ∈ edgesMeeting G Λ \ edgesWithin G Λ,
    (e.map fun x ↦ isingSpin (extendSpin Λ η τ x)).mul, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hβ]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hβ
    rw [Finset.cast_card]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    induction e with | _ x y
    simp [abs_mul, abs_isingSpin]
  · have h₁ : ∑ x ∈ Λ, isingSpin (extendSpin Λ η τ x) = ∑ x, isingSpin (τ x) := by
      rw [← Finset.sum_coe_sort Λ]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [extendSpin_of_mem x.2]
    have h₂ : ∑ e ∈ edgesWithin G Λ, (e.map fun x ↦ isingSpin (extendSpin Λ η τ x)).mul =
        ∑ e ∈ innerEdges G Λ, (e.map fun x ↦ isingSpin (τ x)).mul := by
      rw [innerEdges, ← Finset.sum_preimage (Sym2.map ((↑) : Λ → V)) (edgesWithin G Λ)
        (Sym2.map.injective Subtype.val_injective).injOn]
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e with | _ x y
        simp only [Sym2.map_mk, Sym2.mul_mk, extendSpin_of_mem x.2, extendSpin_of_mem y.2]
      · intro e he hne
        refine absurd ?_ hne
        induction e with | _ x y
        have h₃ := (mem_edgesWithin.1 he).2
        exact ⟨s(⟨x, h₃ x (by simp)⟩, ⟨y, h₃ y (by simp)⟩), rfl⟩
    have h₃ := exp_sum_mul_isingSpin (innerEdges G Λ) (fun _ ↦ β) τ
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm _ β] at h₃
    rw [isingWeight, h₁, ← Finset.sum_sdiff (edgesWithin_subset_edgesMeeting subset_rfl), h₂,
      ← mul_assoc (Real.exp (β * (innerEdges G Λ).card)), ← h₃, mul_add, Real.exp_add, Real.exp_add,
      mul_assoc]

open Classical in
/-- The partition function with any boundary condition agrees with the one without interactions
across the boundary, up to a factor which depends on the boundary edges. -/
theorem abs_log_sum_isingWeight_sub_le (hβ : 0 ≤ β) (Λ : Finset V) (h : ℝ) (η : V → Bool) :
    |Real.log (∑ τ : Λ → Bool, isingWeight G Λ β h (extendSpin Λ η τ)) -
      (β * (innerEdges G Λ).card +
        Real.log (freePartition (innerEdges G Λ) (fun _ ↦ Real.exp (-2 * β)) h))| ≤
          β * (edgesMeeting G Λ \ edgesWithin G Λ).card := by
  have key := exists_isingWeight_extendSpin_eq (G := G) hβ Λ h η
  have hF : 0 < freePartition (innerEdges G Λ) (fun _ ↦ Real.exp (-2 * β)) h :=
    freePartition_pos (fun _ _ ↦ (Real.exp_pos _).le) h
  have hZ := sum_weight_pos (isingWeight_pos (G := G) Λ β h) Λ η
  have hnn (τ : Λ → Bool) : 0 ≤ Real.exp (β * (innerEdges G Λ).card) *
      (edgeWeight (innerEdges G Λ) (fun _ ↦ Real.exp (-2 * β)) τ *
        Real.exp (h * ∑ x, isingSpin (τ x))) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg
      (edgeWeight_nonneg (fun _ _ ↦ (Real.exp_pos _).le) τ) (Real.exp_pos _).le)
  have hsum : ∑ τ : Λ → Bool, Real.exp (β * (innerEdges G Λ).card) *
      (edgeWeight (innerEdges G Λ) (fun _ ↦ Real.exp (-2 * β)) τ *
        Real.exp (h * ∑ x, isingSpin (τ x))) = Real.exp (β * (innerEdges G Λ).card) *
          freePartition (innerEdges G Λ) (fun _ ↦ Real.exp (-2 * β)) h := by
    rw [freePartition, Finset.mul_sum]
  generalize freePartition (innerEdges G Λ) (fun _ ↦ Real.exp (-2 * β)) h = F at hF hsum
  generalize β * ((edgesMeeting G Λ \ edgesWithin G Λ).card : ℝ) = b at key
  generalize β * ((innerEdges G Λ).card : ℝ) = c at key hnn hsum
  have h₁ : ∑ τ : Λ → Bool, isingWeight G Λ β h (extendSpin Λ η τ) ≤
      Real.exp b * (Real.exp c * F) := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    obtain ⟨u, hu, h₁⟩ := key τ
    rw [h₁]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (abs_le.1 hu).2) (hnn τ)
  have h₂ : Real.exp (-b) * (Real.exp c * F) ≤
      ∑ τ : Λ → Bool, isingWeight G Λ β h (extendSpin Λ η τ) := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    obtain ⟨u, hu, h₁⟩ := key τ
    rw [h₁]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (abs_le.1 hu).1) (hnn τ)
  have h₃ (u : ℝ) : Real.log (Real.exp u * (Real.exp c * F)) = u + (c + Real.log F) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_mul (Real.exp_pos _).ne' hF.ne',
      Real.log_exp, Real.log_exp]
  have h₄ := Real.log_le_log (by positivity) h₂
  have h₅ := Real.log_le_log hZ h₁
  rw [h₃] at h₄ h₅
  rw [abs_le]
  constructor <;> linarith

/-- Every boundary edge has an endpoint in the outer boundary. -/
theorem card_edgesMeeting_sdiff_le [DecidableEq V] {D : ℕ} (hD : ∀ x, G.degree x ≤ D)
    (Λ : Finset V) :
    (edgesMeeting G Λ \ edgesWithin G Λ).card ≤ (outerBoundary G Λ).card * D := by
  have h₁ : edgesMeeting G Λ \ edgesWithin G Λ ⊆
      (outerBoundary G Λ).biUnion fun x ↦ G.incidenceFinset x := by
    intro e he
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.1 he
    obtain ⟨h₃, x, hx, hxe⟩ := mem_edgesMeeting.1 h₁
    obtain ⟨y, rfl⟩ := hxe
    have hy : y ∉ Λ := fun hy ↦ h₂ (mem_edgesWithin.2 ⟨h₃, fun z hz ↦ by
      rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption⟩)
    refine Finset.mem_biUnion.2 ⟨y, mem_outerBoundary.2 ⟨hy, x, hx, h₃⟩, ?_⟩
    simpa [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet] using h₃
  refine (Finset.card_le_card h₁).trans (Finset.card_biUnion_le_card_mul _ _ _ fun x _ ↦ ?_)
  rw [SimpleGraph.card_incidenceFinset_eq_degree]
  exact hD x

/-! ## The magnetization as a derivative -/

open Classical in
/-- The logarithm of the partition function is convex in the magnetic field, and its derivative is
the total magnetization. -/
theorem mul_sum_integral_isingSpin_le (Λ : Finset V) (β h t : ℝ) (η : V → Bool) :
    t * ∑ x ∈ Λ, ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h η ≤
      Real.log (∑ τ : Λ → Bool, isingWeight G Λ β (h + t) (extendSpin Λ η τ)) -
        Real.log (∑ τ : Λ → Bool, isingWeight G Λ β h (extendSpin Λ η τ)) := by
  have hZ := sum_weight_pos (isingWeight_pos (G := G) Λ β h) Λ η
  have hZ' := sum_weight_pos (isingWeight_pos (G := G) Λ β (h + t)) Λ η
  set Z := ∑ τ : Λ → Bool, isingWeight G Λ β h (extendSpin Λ η τ) with hZdef
  set M : (Λ → Bool) → ℝ := fun τ ↦ ∑ x ∈ Λ, isingSpin (extendSpin Λ η τ x) with hM
  have h₁ : ∑ x ∈ Λ, ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h η =
      (∑ τ : Λ → Bool, isingWeight G Λ β h (extendSpin Λ η τ) * M τ) / Z := by
    simp only [isingMeasure, integral_weightMeasure (isingWeight_pos Λ β h) Λ η
      (measurable_isingSpin_apply _), hM, Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [h₁]
  set m := (∑ τ : Λ → Bool, isingWeight G Λ β h (extendSpin Λ η τ) * M τ) / Z with hm
  have h₂ : ∑ τ : Λ → Bool, isingWeight G Λ β h (extendSpin Λ η τ) * M τ = m * Z := by
    rw [hm, div_mul_cancel₀ _ hZ.ne']
  have h₃ : Real.exp (t * m) * Z ≤
      ∑ τ : Λ → Bool, isingWeight G Λ β (h + t) (extendSpin Λ η τ) := by
    calc Real.exp (t * m) * Z = ∑ τ : Λ → Bool, isingWeight G Λ β h (extendSpin Λ η τ) *
          (Real.exp (t * m) * (t * (M τ - m) + 1)) := by
          have h₄ (τ : Λ → Bool) : isingWeight G Λ β h (extendSpin Λ η τ) *
              (Real.exp (t * m) * (t * (M τ - m) + 1)) =
              Real.exp (t * m) * t * (isingWeight G Λ β h (extendSpin Λ η τ) * M τ) +
                Real.exp (t * m) * (1 - t * m) * isingWeight G Λ β h (extendSpin Λ η τ) := by ring
          simp only [h₄, Finset.sum_add_distrib, ← Finset.mul_sum, h₂, ← hZdef]
          ring
      _ ≤ _ := Finset.sum_le_sum fun τ _ ↦ by
          have h₄ : isingWeight G Λ β (h + t) (extendSpin Λ η τ) =
              isingWeight G Λ β h (extendSpin Λ η τ) *
                (Real.exp (t * m) * Real.exp (t * (M τ - m))) := by
            rw [isingWeight, isingWeight, ← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          rw [h₄]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
            (Real.exp_pos _).le) (isingWeight_pos Λ β h _).le
  have h₅ := Real.log_le_log (by positivity) h₃
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at h₅
  linarith

open Classical in
/-- **The bound from the Lee–Yang theorem in finite volume.** -/
theorem mul_sum_integral_sub_le (hβ : 0 ≤ β) (hh : h ≠ 0) (Λ : Finset V) (t : ℝ) :
    t * ∑ x ∈ Λ, (∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h (fun _ ↦ true) -
      ∫ σ, isingSpin (σ x) ∂isingMeasure G Λ β h fun _ ↦ false) ≤
        Λ.card * secondDifferenceBound h t +
          4 * (β * (edgesMeeting G Λ \ edgesWithin G Λ).card) := by
  have h₁ := mul_sum_integral_isingSpin_le (G := G) Λ β h t fun _ ↦ true
  have h₂ := mul_sum_integral_isingSpin_le (G := G) Λ β h (-t) fun _ ↦ false
  have h₃ := (abs_le.1 (abs_log_sum_isingWeight_sub_le (G := G) hβ Λ (h + t) fun _ ↦ true)).2
  have h₄ := (abs_le.1 (abs_log_sum_isingWeight_sub_le (G := G) hβ Λ h fun _ ↦ true)).1
  have h₅ := (abs_le.1 (abs_log_sum_isingWeight_sub_le (G := G) hβ Λ (h - t) fun _ ↦ false)).2
  have h₆ := (abs_le.1 (abs_log_sum_isingWeight_sub_le (G := G) hβ Λ h fun _ ↦ false)).1
  have h₇ := log_freePartition_add_log_freePartition_le (s := innerEdges G Λ)
    (a := fun _ ↦ Real.exp (-2 * β)) (fun _ _ ↦ (Real.exp_pos _).le)
    (fun _ _ ↦ Real.exp_le_one_iff.2 (by linarith)) hh t
  rw [Fintype.card_coe] at h₇
  rw [← sub_eq_add_neg] at h₂
  rw [Finset.sum_sub_distrib]
  linarith

/-! ## Uniqueness -/

/-- **In a magnetic field `h ≠ 0` the magnetization does not depend on the boundary condition**, on
amenable graphs which are vertex-transitive. -/
theorem isingMagnetization_true_eq_false (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (hβ : 0 ≤ β) (hh : h ≠ 0) (x : V) :
    isingMagnetization G β h true x = isingMagnetization G β h false x := by
  classical
  have hle : isingMagnetization G β h false x ≤ isingMagnetization G β h true x :=
    le_of_tendsto_of_tendsto' (tendsto_isingMagnetization hβ h false x)
      (tendsto_isingMagnetization hβ h true x) fun Λ ↦ integral_isingSpin_le_true hβ Λ h _ x
  refine le_antisymm (sub_nonpos.1 ?_) hle
  set δ := isingMagnetization G β h true x - isingMagnetization G β h false x with hδ
  set D := G.degree x
  have hD (y : V) : G.degree y ≤ D := by
    obtain ⟨φ, rfl⟩ := htrans x y
    exact (φ.degree_eq x).le
  have h₁ {t : ℝ} (ht : 0 < t) : t * δ ≤ secondDifferenceBound h t := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hc : 0 < 4 * β * D + 1 := by positivity
    obtain ⟨Λ, hΛ, hΛ'⟩ := hG (ε / (4 * β * D + 1)) (by positivity)
    have hN : (0 : ℝ) < Λ.card := by exact_mod_cast hΛ.card_pos
    have h₂ : Λ.card * δ ≤ ∑ y ∈ Λ, (∫ σ, isingSpin (σ y) ∂isingMeasure G Λ β h (fun _ ↦ true) -
        ∫ σ, isingSpin (σ y) ∂isingMeasure G Λ β h fun _ ↦ false) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      obtain ⟨φ, rfl⟩ := htrans x y
      have h₃ := (antitone_integral_isingSpin (G := G) hβ h (φ x)).le_of_tendsto
        (tendsto_isingMagnetization hβ h true (φ x)) Λ
      have h₄ := (monotone_integral_isingSpin (G := G) hβ h (φ x)).ge_of_tendsto
        (tendsto_isingMagnetization hβ h false (φ x)) Λ
      rw [isingMagnetization_map hβ] at h₃ h₄
      exact sub_le_sub h₃ h₄
    have h₃ := (mul_le_mul_of_nonneg_left h₂ ht.le).trans (mul_sum_integral_sub_le hβ hh Λ t)
    have h₄ : ((edgesMeeting G Λ \ edgesWithin G Λ).card : ℝ) ≤ (outerBoundary G Λ).card * D := by
      exact_mod_cast card_edgesMeeting_sdiff_le hD Λ
    have h₅ : 4 * (β * (edgesMeeting G Λ \ edgesWithin G Λ).card) ≤ ε * Λ.card := by
      calc 4 * (β * ((edgesMeeting G Λ \ edgesWithin G Λ).card : ℝ))
          ≤ 4 * (β * ((outerBoundary G Λ).card * D)) := by gcongr
        _ = 4 * β * D * (outerBoundary G Λ).card := by ring
        _ ≤ (4 * β * D + 1) * (ε / (4 * β * D + 1) * Λ.card) := by gcongr; linarith
        _ = ε * Λ.card := by field_simp
    refine le_of_mul_le_mul_left ?_ hN
    linarith
  have h₂ : Tendsto (fun t ↦ secondDifferenceBound h t / t) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_secondDifferenceBound_div h).mono_left
      (nhdsWithin_mono _ fun _ ht ↦ (ne_of_gt ht : _))
  refine ge_of_tendsto h₂ (eventually_mem_nhdsWithin.mono fun t ht ↦ ?_)
  rw [le_div_iff₀ ht, mul_comm]
  exact h₁ ht

/-- **Uniqueness of the Gibbs measure in a magnetic field** (Lebowitz and Martin-Löf). On a
countable, amenable and vertex-transitive graph the ferromagnetic Ising model has exactly one Gibbs
measure for every magnetic field `h ≠ 0`, at every temperature. -/
theorem existsUnique_isGibbsMeasure_ising [Countable V]
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (hβ : 0 ≤ β) (hh : h ≠ 0) :
    ∃! μ : Measure (V → Bool), IsGibbsMeasure (fun Λ η ↦ isingMeasure G Λ β h η) μ :=
  (existsUnique_isGibbsMeasure_ising_iff hβ h).2
    (isingMagnetization_true_eq_false htrans hG hβ hh)

variable {ι : Type*} [Fintype ι]

/-- **Uniqueness on `ℤ^d`** in a magnetic field `h ≠ 0`, for every `d`. -/
theorem integerLattice_existsUnique_isGibbsMeasure_ising (hβ : 0 ≤ β) (hh : h ≠ 0) :
    ∃! μ : Measure ((ι → ℤ) → Bool),
      IsGibbsMeasure (fun Λ η ↦ isingMeasure (integerLattice ι) Λ β h η) μ :=
  existsUnique_isGibbsMeasure_ising integerLattice_transitive
    (fun _ ↦ integerLattice_exists_outerBoundary_le) hβ hh

end TruthMines.Core.Probability.StatMech
