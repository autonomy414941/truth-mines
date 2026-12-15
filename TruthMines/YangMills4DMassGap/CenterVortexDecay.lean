module

public import TruthMines.YangMills4DMassGap.WilsonLoopDefs

/-!
# Conditional `ℤ_N^R` Center-Vortex Orbit Factorization and All-`β` Exponential Wilson-Loop Bound

Averages the 4D `SU(N)` Gibbs weight over the `N^R` independent bottom-leg `ℤ_N^R` center twists
to prove across **all couplings `β ≥ 0`**, all `N ≥ 2`, and all non-degenerate 4D periodic tori
(`∀ μ, 2 ≤ L μ`, `1 ≤ R ≤ L 0`, `1 ≤ T < L 1`):
- Exact conditional `ℤ_N^R` factorization `wilsonExpectationC_rectWilsonLoop_centerFactorization`;
- Volume-uniform all-`β` exponential perimeter decay
  `‖wilsonExpectationC N L β (rectWilsonLoop x₀ R T)‖ ≤ (1 - Real.exp (-12 * β)) ^ R`
  (`norm_wilsonExpectationC_rectWilsonLoop_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 3: Exact Action Additive Decomposition and `ℤ_N^R` Orbit Factorization -/

/-- Local action contribution of the `≤ 6` plaquettes incident to `bottomLegLink x₀ u`. -/
noncomputable def slabIncidentAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) {R : ℕ} (u : Fin R) (U : GaugeConfig N L) : ℝ :=
  β * ∑ p ∈ incidentPlaquettes (bottomLegLink x₀ u),
    (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

theorem slabIncidentAction_bounds {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ : Site4D L) {R : ℕ} (u : Fin R) (U : GaugeConfig N L) :
    0 ≤ slabIncidentAction β x₀ u U ∧ slabIncidentAction β x₀ u U ≤ 12 * β := by
  refine ⟨mul_nonneg hβ (Finset.sum_nonneg fun p _ => plaquetteDefect_nonneg hN U p), ?_⟩
  unfold slabIncidentAction
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle2 : ∀ p ∈ incidentPlaquettes (bottomLegLink x₀ u),
      1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) ≤ 2 := by
    intro p _
    have habs : |((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hNr, div_le_one hNr]
      exact abs_re_trace_le_dim_of_mem_unitaryGroup
        ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
    linarith [(abs_le.mp habs).1]
  calc
    β * ∑ p ∈ incidentPlaquettes (bottomLegLink x₀ u),
        (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
        ≤ β * ∑ _p ∈ incidentPlaquettes (bottomLegLink x₀ u), (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle2) hβ
    _ = β * (((incidentPlaquettes (bottomLegLink x₀ u)).card : ℝ) * 2) := by
          simp [nsmul_eq_mul]
    _ ≤ β * (6 * 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hβ
          have hc : ((incidentPlaquettes (bottomLegLink x₀ u)).card : ℝ) ≤ 6 := by
            exact_mod_cast card_incidentPlaquettes_le_six (bottomLegLink x₀ u)
          linarith
    _ = 12 * β := by ring

theorem slabIncidentAction_bottomLegCenterTwist {N : ℕ} [NeZero N]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) {R : ℕ} (hR : R ≤ L 0)
    (k : Fin R → ZMod N) (u : Fin R) (U : GaugeConfig N L) :
    slabIncidentAction β x₀ u (bottomLegCenterMultiplier N x₀ k * U) =
      slabIncidentAction β x₀ u
        (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N (k u)) * U) := by
  unfold slabIncidentAction
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_eq : plaquetteHolonomy (bottomLegCenterMultiplier N x₀ k * U) p =
      plaquetteHolonomy
        (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N (k u)) * U) p := by
    have hlink_eq : ∀ e ∈ boundaryFinset p,
        (bottomLegCenterMultiplier N x₀ k * U) e =
          (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N (k u)) * U) e := by
      intro e he
      have hmem_p : p ∈ incidentPlaquettes e :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, he⟩
      change bottomLegCenterMultiplier N x₀ k e * U e =
        singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N (k u)) e * U e
      apply congrArg (· * U e)
      by_cases heu : e = bottomLegLink x₀ u
      · subst heu
        rw [bottomLegCenterMultiplier_apply_bottom x₀ hR k u]
        unfold singleLinkMultiplier
        simp only [↓reduceIte]
      · have hother : ∀ v : Fin R, e ≠ bottomLegLink x₀ v := by
          intro v hv
          subst hv
          have hvu : v ≠ u := fun h => heu (congrArg (bottomLegLink x₀) h)
          exact Finset.disjoint_left.mp
            (disjoint_incidentPlaquettes_bottomLegLink x₀ hR hvu) hmem_p hp
        rw [bottomLegCenterMultiplier_apply_other x₀ k hother]
        unfold singleLinkMultiplier
        simp only [heu, ↓reduceIte]
    have hl0 : (p.1.1, p.1.2.1) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hl1 : (shiftSite p.1.1 p.1.2.1, p.1.2.2) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    have hl2 : (shiftSite p.1.1 p.1.2.2, p.1.2.1) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    have hl3 : (p.1.1, p.1.2.2) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
    unfold plaquetteHolonomy
    rw [hlink_eq _ hl0, hlink_eq _ hl1, hlink_eq _ hl2, hlink_eq _ hl3]
  rw [hp_eq]

/-- Normalized conditional `ℤ_N`-orbit probability weight `p_{u, m}(U) ∈ (0, 1]` on slab `u`. -/
noncomputable def slabCenterProb (N : ℕ) [NeZero N]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) {R : ℕ} (u : Fin R) (m : ZMod N) (U : GaugeConfig N L) : ℝ :=
  Real.exp (-slabIncidentAction β x₀ u
    (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N m) * U)) /
    ∑ j : ZMod N, Real.exp (-slabIncidentAction β x₀ u
      (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N j) * U))

theorem sum_slabCenterProb_eq_one {N : ℕ} [NeZero N] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) {R : ℕ} (u : Fin R) (U : GaugeConfig N L) :
    (∑ m : ZMod N, slabCenterProb N β x₀ u m U) = 1 := by
  unfold slabCenterProb
  rw [← Finset.sum_div]
  have hden_pos : 0 < ∑ j : ZMod N, Real.exp (-slabIncidentAction β x₀ u
      (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N j) * U)) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  exact div_self (ne_of_gt hden_pos)

/-- Local conditional `ℤ_N` Fourier factor `ℛ_u(U) = ∑_{m ∈ ℤ_N} ω^m p_{u, m}(U) ∈ ℂ`. -/
noncomputable def slabCenterFactor (N : ℕ) [NeZero N]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) {R : ℕ} (u : Fin R) (U : GaugeConfig N L) : ℂ :=
  ∑ m : ZMod N, centerScalar N m * (slabCenterProb N β x₀ u m U : ℂ)

theorem norm_slabCenterFactor_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ : Site4D L) {R : ℕ} (u : Fin R) (U : GaugeConfig N L) :
    ‖slabCenterFactor N β x₀ u U‖ ≤ 1 - Real.exp (-12 * β) := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprob_ge : ∀ m : ZMod N,
      Real.exp (-12 * β) / (N : ℝ) ≤ slabCenterProb N β x₀ u m U := by
    intro m
    unfold slabCenterProb
    have hb_m := slabIncidentAction_bounds hN1 hβ x₀ u
      (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N m) * U)
    have hnum : Real.exp (-12 * β) ≤ Real.exp (-slabIncidentAction β x₀ u
        (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N m) * U)) :=
      Real.exp_le_exp.mpr (by linarith [hb_m.2])
    have hden_pos : 0 < ∑ j : ZMod N, Real.exp (-slabIncidentAction β x₀ u
        (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N j) * U)) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hden_le : (∑ j : ZMod N, Real.exp (-slabIncidentAction β x₀ u
        (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N j) * U))) ≤ (N : ℝ) := by
      calc
        (∑ j : ZMod N, Real.exp (-slabIncidentAction β x₀ u
            (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N j) * U)))
            ≤ ∑ _j : ZMod N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← Real.exp_zero]
              exact Real.exp_le_exp.mpr (by
                linarith [(slabIncidentAction_bounds hN1 hβ x₀ u
                  (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N j) * U)).1])
        _ = (N : ℝ) := by simp [ZMod.card]
    calc
      Real.exp (-12 * β) / (N : ℝ)
          ≤ Real.exp (-12 * β) /
              (∑ j : ZMod N, Real.exp (-slabIncidentAction β x₀ u
                (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N j) * U))) :=
            div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hden_pos hden_le
      _ ≤ _ := div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
  set c : ℝ := Real.exp (-12 * β) / (N : ℝ)
  have hsub_zero : slabCenterFactor N β x₀ u U =
      ∑ m : ZMod N, centerScalar N m * ((slabCenterProb N β x₀ u m U - c : ℝ) : ℂ) := by
    unfold slabCenterFactor
    have h0 : (∑ m : ZMod N, centerScalar N m * (c : ℂ)) = 0 := by
      rw [← Finset.sum_mul, sum_centerScalar_eq_zero hN, zero_mul]
    rw [← sub_zero (∑ m : ZMod N, centerScalar N m * (slabCenterProb N β x₀ u m U : ℂ)),
      ← h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  rw [hsub_zero]
  calc
    ‖∑ m : ZMod N, centerScalar N m * ((slabCenterProb N β x₀ u m U - c : ℝ) : ℂ)‖
        ≤ ∑ m : ZMod N, ‖centerScalar N m * ((slabCenterProb N β x₀ u m U - c : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
    _ = ∑ m : ZMod N, (slabCenterProb N β x₀ u m U - c) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [norm_mul, norm_centerScalar, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hprob_ge m))]
    _ = (∑ m : ZMod N, slabCenterProb N β x₀ u m U) - (N : ℝ) * c := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    _ = 1 - Real.exp (-12 * β) := by
          rw [sum_slabCenterProb_eq_one]
          dsimp only [c]
          field_simp [ne_of_gt hNr_pos]

private noncomputable def slabUnionPlaquettes {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) (R : ℕ) : Finset (Plaquette4D L) :=
  Finset.univ.biUnion (fun u : Fin R => incidentPlaquettes (bottomLegLink x₀ u))

private noncomputable def slabRestAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) (R : ℕ) (V : GaugeConfig N L) : ℝ :=
  β * ∑ p ∈ (Finset.univ \ slabUnionPlaquettes x₀ R),
    (1 - ((plaquetteHolonomy V p).1.trace.re) / (N : ℝ))

private theorem boltzmann_mul_prod_slabCenterProb_twist {N : ℕ} [NeZero N]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) {R : ℕ} (hR : R ≤ L 0)
    (k : Fin R → ZMod N) (U : GaugeConfig N L) :
    boltzmannWeight β (bottomLegCenterMultiplier N x₀ k * U) *
        (∏ u : Fin R, slabCenterProb N β x₀ u (-k u)
          (bottomLegCenterMultiplier N x₀ k * U)) =
      boltzmannWeight β U * (∏ u : Fin R, slabCenterProb N β x₀ u (k u) U) := by
  have hdecomp : ∀ V : GaugeConfig N L,
      wilsonAction β V = slabRestAction β x₀ R V + ∑ u : Fin R, slabIncidentAction β x₀ u V := by
    intro V
    unfold wilsonAction slabRestAction slabIncidentAction
    rw [← Finset.sum_sdiff (Finset.subset_univ (slabUnionPlaquettes x₀ R)), mul_add]
    apply congrArg (fun X =>
      β * (∑ x ∈ Finset.univ \ slabUnionPlaquettes x₀ R,
        (1 - (plaquetteHolonomy V x).1.trace.re / (N : ℝ))) + X)
    rw [Finset.mul_sum]
    unfold slabUnionPlaquettes
    rw [Finset.sum_biUnion]
    · simp_rw [← Finset.mul_sum]
    · intro u _ v _ huv
      exact disjoint_incidentPlaquettes_bottomLegLink x₀ hR huv
  -- `slabRestAction` is strictly invariant under `bottomLegCenterMultiplier`
  have hrest_inv :
      slabRestAction β x₀ R (bottomLegCenterMultiplier N x₀ k * U) =
        slabRestAction β x₀ R U := by
    unfold slabRestAction
    apply congrArg (β * ·)
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_sdiff] at hp
    have hlink_eq : ∀ e ∈ boundaryFinset p,
        (bottomLegCenterMultiplier N x₀ k * U) e = U e := by
      intro e he
      have hother : ∀ u : Fin R, e ≠ bottomLegLink x₀ u := by
        intro u hu
        subst hu
        exact hp.2 (Finset.mem_biUnion.mpr
          ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr ⟨Finset.mem_univ p, he⟩⟩)
      change bottomLegCenterMultiplier N x₀ k e * U e = U e
      rw [bottomLegCenterMultiplier_apply_other x₀ k hother, one_mul]
    have hl0 : (p.1.1, p.1.2.1) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hl1 : (shiftSite p.1.1 p.1.2.1, p.1.2.2) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    have hl2 : (shiftSite p.1.1 p.1.2.2, p.1.2.1) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    have hl3 : (p.1.1, p.1.2.2) ∈ boundaryFinset p :=
      Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
    have hp_eq : plaquetteHolonomy (bottomLegCenterMultiplier N x₀ k * U) p =
        plaquetteHolonomy U p := by
      unfold plaquetteHolonomy
      rw [hlink_eq _ hl0, hlink_eq _ hl1, hlink_eq _ hl2, hlink_eq _ hl3]
    rw [hp_eq]
  -- On each slab `u`, check `exp(-S_u(Z_k * U)) * p_{u, -k_u}(Z_k * U) = exp(-S_u(U)) * p_{u, k_u}(U)`
  have hslab_eq : ∀ u : Fin R,
      Real.exp (-slabIncidentAction β x₀ u (bottomLegCenterMultiplier N x₀ k * U)) *
        slabCenterProb N β x₀ u (-k u) (bottomLegCenterMultiplier N x₀ k * U) =
      Real.exp (-slabIncidentAction β x₀ u U) * slabCenterProb N β x₀ u (k u) U := by
    intro u
    unfold slabCenterProb
    have hshift : ∀ m : ZMod N,
        slabIncidentAction β x₀ u
          (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N m) *
            (bottomLegCenterMultiplier N x₀ k * U)) =
        slabIncidentAction β x₀ u
          (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N (m + k u)) * U) := by
      intro m
      have hmul_eq : singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N m) *
          (bottomLegCenterMultiplier N x₀ k * U) =
          bottomLegCenterMultiplier N x₀ (Function.update k u (m + k u)) * U := by
        funext e
        change (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N m) e *
          (bottomLegCenterMultiplier N x₀ k e * U e)) =
          bottomLegCenterMultiplier N x₀ (Function.update k u (m + k u)) e * U e
        rw [← mul_assoc]
        apply congrArg (· * U e)
        by_cases heu : e = bottomLegLink x₀ u
        · subst heu
          rw [bottomLegCenterMultiplier_apply_bottom x₀ hR k u,
            bottomLegCenterMultiplier_apply_bottom x₀ hR (Function.update k u (m + k u)) u,
            Function.update_self]
          unfold singleLinkMultiplier
          simp only [↓reduceIte, centerPhase_mul]
        · unfold singleLinkMultiplier
          simp only [heu, ↓reduceIte, one_mul]
          unfold bottomLegCenterMultiplier
          apply congrArg (centerPhase N)
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hvu : v = u
          · subst hvu; simp only [heu, ↓reduceIte]
          · simp only [Function.update_of_ne hvu]
      rw [hmul_eq, slabIncidentAction_bottomLegCenterTwist β x₀ hR, Function.update_self]
    have hden_eq : (∑ j : ZMod N, Real.exp (-slabIncidentAction β x₀ u
        (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N j) *
          (bottomLegCenterMultiplier N x₀ k * U)))) =
        ∑ j : ZMod N, Real.exp (-slabIncidentAction β x₀ u
          (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N j) * U)) := by
      simp_rw [hshift]
      exact Fintype.sum_equiv (Equiv.addRight (k u)) _ _ (fun _ => rfl)
    have hzero_mult : singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N 0) * U = U := by
      funext e
      dsimp only [Pi.mul_apply, singleLinkMultiplier]
      rw [centerPhase_zero]
      split_ifs <;> exact one_mul _
    rw [hden_eq, hshift (-k u), neg_add_cancel, hzero_mult,
      slabIncidentAction_bottomLegCenterTwist β x₀ hR k u U,
      ← mul_div_assoc, ← mul_div_assoc, mul_comm (Real.exp _) (Real.exp _)]
  unfold boltzmannWeight
  rw [hdecomp (bottomLegCenterMultiplier N x₀ k * U), hdecomp U, hrest_inv,
    neg_add_rev, neg_add_rev, Real.exp_add, Real.exp_add]
  have hexp_sum : ∀ V : GaugeConfig N L,
      Real.exp (-∑ u : Fin R, slabIncidentAction β x₀ u V) =
        ∏ u : Fin R, Real.exp (-slabIncidentAction β x₀ u V) := by
    intro V
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hexp_sum, hexp_sum]
  have hrearr : ∀ (A B C : ℝ), A * B * C = B * (A * C) := fun A B C => by ring
  rw [hrearr, hrearr, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply congrArg (Real.exp (-slabRestAction β x₀ R U) * ·)
  exact Finset.prod_congr rfl fun u _ => hslab_eq u

private theorem continuous_slabCenterProb {N : ℕ} [NeZero N]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) {R : ℕ} (u : Fin R) (m : ZMod N) :
    Continuous (fun U : GaugeConfig N L => slabCenterProb N β x₀ u m U) := by
  have hslab_cont : ∀ j : ZMod N, Continuous (fun U : GaugeConfig N L =>
      Real.exp (-slabIncidentAction β x₀ u
        (singleLinkMultiplier (bottomLegLink x₀ u) (centerPhase N j) * U))) := by
    intro j
    refine Real.continuous_exp.comp ((continuous_const.mul
      (continuous_finsetSum _ fun p _ => ?_)).neg)
    unfold Matrix.trace Matrix.diag
    refine continuous_const.sub ((Complex.continuous_re.comp
      (continuous_finsetSum _ fun i _ => ?_)).div_const _)
    have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
      exact (continuous_apply i).comp (continuous_apply i)
    exact hentry.comp (continuous_subtype_val.comp
      ((continuous_plaquetteHolonomy p).comp (continuous_const.mul continuous_id)))
  unfold slabCenterProb
  refine (hslab_cont m).div (continuous_finsetSum _ fun j _ => hslab_cont j) fun U => ?_
  exact ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

private theorem prod_le_const_pow {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (c : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ c) :
    (∏ i ∈ s, f i) ≤ c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ha_le : f a ≤ c := hle a (Finset.mem_insert_self a t)
    have hc_nn : 0 ≤ c := le_trans ha_nn ha_le
    have ht_nn : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ht_le : (∏ i ∈ t, f i) ≤ c ^ t.card :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha_le ht_le ht_nn hc_nn

/-- **Exact All-`β` Multi-Slab `ℤ_N^R` Center-Vortex Factorization Identity**:
For every `N ≥ 2`, 4D periodic torus `L`, `1 ≤ R ≤ L 0`, `1 ≤ T < L 1`, and `β ∈ ℝ`,
`⟨W_{R×T}⟩_{N, L, β} = ⟨W_{R×T}(U) ∏_{u : Fin R} ℛ_u(U)⟩_{N, L, β}`. -/
theorem wilsonExpectationC_rectWilsonLoop_centerFactorization {N : ℕ} [NeZero N]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x₀ : Site4D L) {R T : ℕ} (hR : R ≤ L 0) (hT1 : 1 ≤ T) (hTL : T < L 1) :
    wilsonExpectationC N L β (rectWilsonLoop x₀ R T) =
      wilsonExpectationC N L β (fun U =>
        rectWilsonLoop x₀ R T U * ∏ u : Fin R, slabCenterFactor N β x₀ u U) := by
  unfold wilsonExpectationC
  congr 1
  let gk : (Fin R → ZMod N) → GaugeConfig N L → ℂ := fun k V =>
    ((boltzmannWeight β V * ∏ u : Fin R, slabCenterProb N β x₀ u (-k u) V : ℝ) : ℂ) *
      rectWilsonLoop x₀ R T V
  have hgk_int : ∀ k : Fin R → ZMod N, Integrable (gk k) (configHaar N L) := by
    intro k
    refine (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _))
    dsimp only [gk]
    exact (Complex.continuous_ofReal.comp ((continuous_boltzmannWeight β).mul
      (continuous_finsetProd _ fun u _ => continuous_slabCenterProb β x₀ u (-k u)))).mul
      (continuous_rectWilsonLoop x₀ R T)
  -- Sum of `gk k` over `k : Fin R → ZMod N` equals `(boltzmannWeight β V : ℂ) * rectWilsonLoop`
  have hsum_lhs : (∫ V : GaugeConfig N L,
      (boltzmannWeight β V : ℂ) * rectWilsonLoop x₀ R T V ∂(configHaar N L)) =
      ∑ k : Fin R → ZMod N, ∫ V : GaugeConfig N L, gk k V ∂(configHaar N L) := by
    rw [← integral_finsetSum _ (fun k _ => hgk_int k)]
    congr 1
    funext V
    dsimp only [gk]
    rw [← Finset.sum_mul]
    congr 1
    have hprod_sum : (∑ k : Fin R → ZMod N,
        ∏ u : Fin R, slabCenterProb N β x₀ u (-k u) V) = 1 := by
      have hneg_equiv : (∑ k : Fin R → ZMod N,
          ∏ u : Fin R, slabCenterProb N β x₀ u (-k u) V) =
          ∑ k : Fin R → ZMod N, ∏ u : Fin R, slabCenterProb N β x₀ u (k u) V :=
        Fintype.sum_equiv (Equiv.neg (Fin R → ZMod N)) _ _ (fun _ => rfl)
      have hps := (Fintype.prod_sum (fun (u : Fin R) (m : ZMod N) =>
        slabCenterProb N β x₀ u m V)).symm
      rw [hneg_equiv, hps]
      exact Finset.prod_eq_one fun u _ => sum_slabCenterProb_eq_one β x₀ u V
    have hcast : (∑ k : Fin R → ZMod N,
        ((boltzmannWeight β V * ∏ u : Fin R, slabCenterProb N β x₀ u (-k u) V : ℝ) : ℂ)) =
        (((boltzmannWeight β V *
          ∑ k : Fin R → ZMod N, ∏ u : Fin R, slabCenterProb N β x₀ u (-k u) V) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      push_cast
      rfl
    rw [hcast, hprod_sum, mul_one]
  rw [hsum_lhs]
  -- Shift each `k`-term by `V = Z_k * U` using product Haar left-invariance
  have hshift_each : ∀ k : Fin R → ZMod N,
      (∫ V : GaugeConfig N L, gk k V ∂(configHaar N L)) =
        ∫ U : GaugeConfig N L,
          ((boltzmannWeight β U : ℂ) * rectWilsonLoop x₀ R T U) *
            (∏ u : Fin R, centerScalar N (k u) * (slabCenterProb N β x₀ u (k u) U : ℂ))
              ∂(configHaar N L) := by
    intro k
    rw [← integral_mul_left_eq_self (μ := configHaar N L) (gk k)
      (bottomLegCenterMultiplier N x₀ k)]
    congr 1
    funext U
    dsimp only [gk]
    rw [boltzmann_mul_prod_slabCenterProb_twist β x₀ hR k U,
      rectWilsonLoop_bottomLegCenterTwist x₀ hR hT1 hTL k U]
    push_cast
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hshift_each]
  have hrhs_int : ∀ k : Fin R → ZMod N,
      Integrable (fun U : GaugeConfig N L =>
        ((boltzmannWeight β U : ℂ) * rectWilsonLoop x₀ R T U) *
          (∏ u : Fin R, centerScalar N (k u) * (slabCenterProb N β x₀ u (k u) U : ℂ)))
        (configHaar N L) := by
    intro k
    refine (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _))
    exact ((Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul
      (continuous_rectWilsonLoop x₀ R T)).mul
      (continuous_finsetProd _ fun u _ =>
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_slabCenterProb β x₀ u (k u))))
  rw [← integral_finsetSum _ (fun k _ => hrhs_int k)]
  congr 1
  funext U
  rw [← Finset.mul_sum, mul_assoc]
  congr 1
  have hps2 := (Fintype.prod_sum (fun (u : Fin R) (m : ZMod N) =>
    centerScalar N m * (slabCenterProb N β x₀ u m U : ℂ))).symm
  rw [hps2]
  rfl

/-- **Volume-Uniform All-`β` Exponential Rectangular Wilson-Loop Decay Bound**:
For every `N ≥ 2`, 4D periodic torus `L`, `R ≤ L 0`, `1 ≤ T < L 1`, and `β ≥ 0`,
`‖wilsonExpectationC N L β (rectWilsonLoop x₀ R T)‖ ≤ (1 - Real.exp (-12 * β)) ^ R`. -/
theorem norm_wilsonExpectationC_rectWilsonLoop_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 ≤ β) (x₀ : Site4D L) {R T : ℕ}
    (hR : R ≤ L 0) (hT1 : 1 ≤ T) (hTL : T < L 1) :
    ‖wilsonExpectationC N L β (rectWilsonLoop x₀ R T)‖ ≤
      (1 - Real.exp (-12 * β)) ^ R := by
  have : NeZero N := ⟨by omega⟩
  have hN1 : 1 ≤ N := by omega
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  rw [wilsonExpectationC_rectWilsonLoop_centerFactorization β x₀ hR hT1 hTL]
  unfold wilsonExpectationC
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ_pos,
    div_le_iff₀ hZ_pos]
  have hpt : ∀ U : GaugeConfig N L,
      ‖(boltzmannWeight β U : ℂ) *
        (rectWilsonLoop x₀ R T U * ∏ u : Fin R, slabCenterFactor N β x₀ u U)‖ ≤
        ((1 - Real.exp (-12 * β)) ^ R) * boltzmannWeight β U := by
    intro U
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (boltzmannWeight_pos β U), mul_comm (boltzmannWeight β U)]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (boltzmannWeight_pos β U))
    calc
      ‖rectWilsonLoop x₀ R T U‖ * ‖∏ u : Fin R, slabCenterFactor N β x₀ u U‖
          ≤ 1 * ‖∏ u : Fin R, slabCenterFactor N β x₀ u U‖ :=
            mul_le_mul_of_nonneg_right
              (norm_rectWilsonLoop_le_one hN1 x₀ R T U) (norm_nonneg _)
      _ = ∏ u : Fin R, ‖slabCenterFactor N β x₀ u U‖ := by
            rw [one_mul, norm_prod]
      _ ≤ (1 - Real.exp (-12 * β)) ^ (Finset.univ : Finset (Fin R)).card :=
            prod_le_const_pow Finset.univ _ _
              (fun _ _ => norm_nonneg _)
              (fun u _ => norm_slabCenterFactor_le hN hβ x₀ u U)
      _ = (1 - Real.exp (-12 * β)) ^ R := by simp
  have hint_rhs : Integrable (fun U : GaugeConfig N L =>
      ((1 - Real.exp (-12 * β)) ^ R) * boltzmannWeight β U) (configHaar N L) :=
    ((continuous_boltzmannWeight β).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    ‖∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) *
          (rectWilsonLoop x₀ R T U * ∏ u : Fin R, slabCenterFactor N β x₀ u U)
            ∂(configHaar N L)‖
        ≤ ∫ U : GaugeConfig N L,
            ‖(boltzmannWeight β U : ℂ) *
              (rectWilsonLoop x₀ R T U * ∏ u : Fin R, slabCenterFactor N β x₀ u U)‖
                ∂(configHaar N L) :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ U : GaugeConfig N L,
          ((1 - Real.exp (-12 * β)) ^ R) * boltzmannWeight β U ∂(configHaar N L) := by
          refine integral_mono ?_ hint_rhs hpt
          refine (Continuous.integrable_of_hasCompactSupport ?_
            (HasCompactSupport.of_compactSpace _)).norm
          exact (Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul
            ((continuous_rectWilsonLoop x₀ R T).mul
              (continuous_finsetProd _ fun u _ =>
                continuous_finsetSum _ fun m _ =>
                  continuous_const.mul (Complex.continuous_ofReal.comp
                    (continuous_slabCenterProb β x₀ u m))))
    _ = ((1 - Real.exp (-12 * β)) ^ R) * partitionFunction N L β := by
          rw [integral_const_mul]; rfl

end TruthMines.YangMills4DMassGap
