module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.YangMills4DMassGap.PlaquetteIncidence
public import TruthMines.YangMills4DMassGap.TimeReflectionAction
public import TruthMines.YangMills4DMassGap.TimeShiftAndZeroSlice

/-!
# 4D `SU(N)` Single-Link Heat-Bath Operator, Linkwise Oscillation Semi-Norms, and Dobrushin Row Contraction

Develops the link-local Dobrushin–Glauber Gibbs sampling calculus on 4D periodic `SU(N)` tori
`GaugeConfig N L = Link4D L → SUN N`:

1. **Periodic Euclidean Time-Circle Metric `circleDist`** (`circleDist_zero_natCast`,
   `circleDist_le_add_one_of_mem_boundaryFinset`):
   Measures shortest periodic distance `min((a - b).val, (b - a).val)` on `ℤ / L_0 ℤ`, proving that
   any two links sharing a 4D plaquette differ in `circleDist` by at most `1`.
2. **Linkwise Oscillation Semi-Norm `linkOsc` and Covariance Oscillation Inequality**
   (`abs_sub_le_sum_linkOsc`, `abs_wilsonCovariance_le_mul_sum_linkOsc`):
   Defines `δ_e(F) = sup_{U, V₁, V₂} |F(update U e V₁) - F(update U e V₂)|` on compact `SU(N)`
   configuration space, proves telescoping total-oscillation domination `|F(U) - F(W)| ≤ ∑_e δ_e(F)`,
   and bounds Gibbs covariances by `(∑_{b ∈ B} δ_b(G)) * (∑_e δ_e(H))`.
3. **Single-Link `SU(N)` Heat-Bath Operator & Dobrushin Interaction Matrix**
   (`linkGibbsUpdate`, `continuous_linkGibbsUpdate`, `wilsonExpectation_linkGibbsUpdate_mul`,
   `linkOsc_linkGibbsUpdate_self`, `linkOsc_linkGibbsUpdate_ne_le`,
   `sum_sharedIncidentPlaquettes_le_eighteen`, `weighted_dobrushin_row_sum_le`):
   Proves Gibbs stationarity, exact self-oscillation annihilation `δ_e(Γ_e F) = 0`, neighbor
   oscillation bound `δ_{e'}(Γ_e F) ≤ δ_{e'}(F) + (1 - e^{-4 β m(e, e')}) δ_e(F)`, 4D hypercubic
   shared-plaquette degree `∑_{e' ≠ e} m(e, e') ≤ 18` (completely independent of `L` and `N`), and
   exponentially weighted Dobrushin row contraction `≤ 72 * β * exp γ`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Periodic Euclidean Time-Circle Distance on `ZMod n` -/

/-- Shortest periodic circle distance `min((a - b).val, (b - a).val)` on `ZMod n`. -/
def circleDist {n : ℕ} (a b : ZMod n) : ℕ :=
  min (a - b).val (b - a).val

theorem circleDist_self {n : ℕ} [NeZero n] (a : ZMod n) : circleDist a a = 0 := by
  simp [circleDist]

private theorem circleDist_neg {n : ℕ} (a b : ZMod n) : circleDist (-a) (-b) = circleDist a b := by
  unfold circleDist
  rw [min_comm]
  congr 2 <;> ring

theorem circleDist_zero_natCast {n : ℕ} [NeZero n] {τ : ℕ} (hτ : τ < n) :
    circleDist (0 : ZMod n) (τ : ZMod n) = min τ (n - τ) := by
  by_cases h0 : τ = 0
  · subst h0; simp [circleDist]
  · unfold circleDist
    have h1 : ((τ : ZMod n) - 0).val = τ := by
      rw [sub_zero, ZMod.val_natCast_of_lt hτ]
    have hpos : 1 ≤ (τ : ZMod n).val := by
      rw [ZMod.val_natCast_of_lt hτ]; omega
    have h2 : ((0 : ZMod n) - (τ : ZMod n)).val = n - τ := by
      rw [zero_sub, zmod_val_neg_of_pos hpos, ZMod.val_natCast_of_lt hτ]
    rw [h1, h2, min_comm]

private theorem circleDist_add_one_le {n : ℕ} [NeZero n] (a b : ZMod n) :
    circleDist (a + 1) b ≤ circleDist a b + 1 := by
  unfold circleDist
  set u : ZMod n := a - b
  have hu1 : a + 1 - b = u + 1 := by dsimp only [u]; ring
  have hub1 : b - (a + 1) = -u - 1 := by dsimp only [u]; ring
  have hba : b - a = -u := by dsimp only [u]; ring
  rw [hu1, hub1, hba]
  have hleft : (u + 1).val ≤ u.val + 1 := by
    have hlt : u.val < n := ZMod.val_lt u
    have hcast : u + 1 = ((u.val + 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hcast]
    by_cases h : u.val + 1 < n
    · rw [ZMod.val_natCast_of_lt h]
    · have heq : u.val + 1 = n := by omega
      rw [heq, ZMod.natCast_self, ZMod.val_zero]; omega
  by_cases hu0 : u = 0
  · rw [hu0] at hleft ⊢
    simp only [ZMod.val_zero, neg_zero, Nat.min_self, zero_add] at hleft ⊢
    exact le_trans (Nat.min_le_left _ _) hleft
  · have hnu_ne : (-u) ≠ 0 := neg_ne_zero.mpr hu0
    have hnu_pos : 1 ≤ (-u).val :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hv =>
        hnu_ne (ZMod.val_injective n (by simpa [ZMod.val_zero] using hv)))
    have hright : (-u - 1).val ≤ (-u).val + 1 := by
      have hnu_lt : (-u).val < n := ZMod.val_lt (-u)
      have hcast : -u - 1 = (((-u).val - 1 : ℕ) : ZMod n) := by
        have h1 : (((-u).val - 1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n) = -u := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hnu_pos, ZMod.natCast_zmod_val]
        rw [Nat.cast_one] at h1
        linear_combination -h1
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
      omega
    omega

private theorem circleDist_le_add_one {n : ℕ} [NeZero n] (a b : ZMod n) :
    circleDist a b ≤ circleDist (a + 1) b + 1 := by
  have h := circleDist_add_one_le (-(a + 1)) (-b)
  have h1 : -(a + 1) + 1 = -a := by ring
  rw [h1, circleDist_neg, circleDist_neg] at h
  exact h

/-- Any two links belonging to a common 4D plaquette `p` have periodic Euclidean time distances to
`τ₀` differing by at most `1`. -/
theorem circleDist_le_add_one_of_mem_boundaryFinset {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {p : Plaquette4D L} {e₁ e₂ : Link4D L}
    (he₁ : e₁ ∈ boundaryFinset p) (he₂ : e₂ ∈ boundaryFinset p) (τ₀ : ZMod (L 0)) :
    circleDist (e₁.1 0) τ₀ ≤ circleDist (e₂.1 0) τ₀ + 1 := by
  have hcoord : ∀ e ∈ boundaryFinset p, e.1 0 = p.1.1 0 ∨ e.1 0 = p.1.1 0 + 1 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rcases p with ⟨⟨y, μ, ν⟩, hlt⟩
    dsimp only at hlt ⊢
    have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
    fin_cases i
    · left; rfl
    · dsimp only [plaquetteBoundaryLinks, shiftSite]
      by_cases hμ0 : μ = 0
      · subst hμ0; right; simp
      · left; exact Function.update_of_ne (Ne.symm hμ0) _ y
    · dsimp only [plaquetteBoundaryLinks, shiftSite]
      left; exact Function.update_of_ne hν0.symm _ y
    · left; rfl
  rcases hcoord e₁ he₁ with h1 | h1 <;> rcases hcoord e₂ he₂ with h2 | h2
  · rw [h1, h2]; omega
  · rw [h1, h2]; exact circleDist_le_add_one _ _
  · rw [h1, h2]; exact circleDist_add_one_le _ _
  · rw [h1, h2]; omega

/-! ## Section 2: Linkwise Oscillation Semi-Norms and Gibbs Covariance Domination -/

private theorem continuous_update_triple {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Continuous (fun q : GaugeConfig N L × SUN N × SUN N =>
      |F (Function.update q.1 e q.2.1) - F (Function.update q.1 e q.2.2)|) := by
  have hc1 : Continuous (fun q : GaugeConfig N L × SUN N × SUN N =>
      Function.update q.1 e q.2.1) := by
    refine continuous_pi fun e' => ?_
    by_cases h : e' = e
    · subst h
      have hfn : (fun q : GaugeConfig N L × SUN N × SUN N => Function.update q.1 e' q.2.1 e') =
          fun q => q.2.1 := funext fun q => Function.update_self e' q.2.1 q.1
      rw [hfn]; exact continuous_fst.comp continuous_snd
    · have hfn : (fun q : GaugeConfig N L × SUN N × SUN N => Function.update q.1 e q.2.1 e') =
          fun q => q.1 e' := funext fun q => Function.update_of_ne h q.2.1 q.1
      rw [hfn]; exact (continuous_apply e').comp continuous_fst
  have hc2 : Continuous (fun q : GaugeConfig N L × SUN N × SUN N =>
      Function.update q.1 e q.2.2) := by
    refine continuous_pi fun e' => ?_
    by_cases h : e' = e
    · subst h
      have hfn : (fun q : GaugeConfig N L × SUN N × SUN N => Function.update q.1 e' q.2.2 e') =
          fun q => q.2.2 := funext fun q => Function.update_self e' q.2.2 q.1
      rw [hfn]; exact continuous_snd.comp continuous_snd
    · have hfn : (fun q : GaugeConfig N L × SUN N × SUN N => Function.update q.1 e q.2.2 e') =
          fun q => q.1 e' := funext fun q => Function.update_of_ne h q.2.2 q.1
      rw [hfn]; exact (continuous_apply e').comp continuous_fst
  exact ((hF.comp hc1).sub (hF.comp hc2)).abs

private theorem bddAbove_linkOsc_range {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    BddAbove (Set.range (fun q : GaugeConfig N L × SUN N × SUN N =>
      |F (Function.update q.1 e q.2.1) - F (Function.update q.1 e q.2.2)|)) := by
  rw [← Set.image_univ]
  exact (isCompact_univ.image (continuous_update_triple e hF)).bddAbove

/-- Linkwise oscillation semi-norm `δ_e(F) := sup_{U, V₁, V₂} |F(update U e V₁) - F(update U e V₂)|`. -/
noncomputable def linkOsc {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) (F : GaugeConfig N L → ℝ) : ℝ :=
  ⨆ q : GaugeConfig N L × SUN N × SUN N,
    |F (Function.update q.1 e q.2.1) - F (Function.update q.1 e q.2.2)|

theorem abs_sub_update_le_linkOsc {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) {F : GaugeConfig N L → ℝ} (hF : Continuous F)
    (U : GaugeConfig N L) (V₁ V₂ : SUN N) :
    |F (Function.update U e V₁) - F (Function.update U e V₂)| ≤ linkOsc e F :=
  le_ciSup (bddAbove_linkOsc_range e hF) (U, V₁, V₂)

theorem linkOsc_le_iff {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) {F : GaugeConfig N L → ℝ} (hF : Continuous F) {C : ℝ} (hC : 0 ≤ C) :
    linkOsc e F ≤ C ↔
      ∀ (U : GaugeConfig N L) (V₁ V₂ : SUN N),
        |F (Function.update U e V₁) - F (Function.update U e V₂)| ≤ C := by
  have : Nonempty (GaugeConfig N L × SUN N × SUN N) := ⟨(fun _ => 1, 1, 1)⟩
  unfold linkOsc
  constructor
  · intro hle U V₁ V₂
    exact le_trans (le_ciSup (bddAbove_linkOsc_range e hF) (U, V₁, V₂)) hle
  · intro hall
    have _ := hC
    exact ciSup_le fun q => hall q.1 q.2.1 q.2.2

theorem linkOsc_nonneg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    0 ≤ linkOsc e F :=
  le_trans (abs_nonneg _) (abs_sub_update_le_linkOsc e hF (fun _ => 1) 1 1)

theorem linkOsc_eq_zero_of_indep {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e : Link4D L) {F : GaugeConfig N L → ℝ} (hF : Continuous F)
    (hind : ∀ (U : GaugeConfig N L) (V₁ V₂ : SUN N),
      F (Function.update U e V₁) = F (Function.update U e V₂)) :
    linkOsc e F = 0 := by
  apply le_antisymm
  · rw [linkOsc_le_iff e hF le_rfl]
    intro U V₁ V₂
    rw [hind U V₁ V₂, sub_self, abs_zero]
  · exact linkOsc_nonneg e hF

/-- **Telescoping Total-Oscillation Inequality**:
`|F U - F W| ≤ ∑ e : Link4D L, linkOsc e F` for every continuous `F : GaugeConfig N L → ℝ` and
every pair of gauge configurations `U, W`. -/
theorem abs_sub_le_sum_linkOsc {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (U W : GaugeConfig N L) :
    |F U - F W| ≤ ∑ e : Link4D L, linkOsc e F := by
  let patch : Finset (Link4D L) → GaugeConfig N L :=
    fun s e => if e ∈ s then U e else W e
  have hstep : ∀ s : Finset (Link4D L),
      |F (patch s) - F W| ≤ ∑ e ∈ s, linkOsc e F := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hp0 : patch ∅ = W := by funext e; simp [patch]
      rw [hp0, sub_self, abs_zero, Finset.sum_empty]
    | @insert a t hat ih =>
      have hp_ins : patch (insert a t) = Function.update (patch t) a (U a) := by
        funext e
        by_cases he : e = a
        · subst he; simp [patch]
        · simp [patch, he]
      have hp_t : patch t = Function.update (patch t) a (W a) := by
        funext e
        by_cases he : e = a
        · subst he; simp [patch, hat]
        · simp [patch, he]
      have hdiff : |F (patch (insert a t)) - F (patch t)| ≤ linkOsc a F := by
        have h1 : F (patch (insert a t)) = F (Function.update (patch t) a (U a)) :=
          congrArg F hp_ins
        have h2 : F (patch t) = F (Function.update (patch t) a (W a)) :=
          congrArg F hp_t
        rw [h1, h2]
        exact abs_sub_update_le_linkOsc a hF (patch t) (U a) (W a)
      calc
        |F (patch (insert a t)) - F W|
            = |(F (patch (insert a t)) - F (patch t)) + (F (patch t) - F W)| := by ring_nf
        _ ≤ |F (patch (insert a t)) - F (patch t)| + |F (patch t) - F W| := abs_add_le _ _
        _ ≤ linkOsc a F + ∑ e ∈ t, linkOsc e F := add_le_add hdiff ih
        _ = ∑ e ∈ insert a t, linkOsc e F :=
            (Finset.sum_insert (f := fun e => linkOsc e F) hat).symm
  have huniv : patch Finset.univ = U := by funext e; simp [patch]
  simpa only [huniv] using hstep Finset.univ

/-- **Gibbs Covariance Oscillation Inequality**:
For any continuous `H, G : GaugeConfig N L → ℝ` where `G` has zero oscillation outside `B`,
`|(⟨(H - ⟨H⟩) * (G - ⟨G⟩)⟩_{N, L, β})| ≤ (∑ b ∈ B, linkOsc b G) * (∑ e, linkOsc e H)`. -/
theorem abs_wilsonCovariance_le_mul_sum_linkOsc {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {H G : GaugeConfig N L → ℝ} (hH : Continuous H) (hG : Continuous G)
    (B : Finset (Link4D L)) (hG_supp : ∀ e : Link4D L, e ∉ B → linkOsc e G = 0) :
    |wilsonExpectation N L β
        (fun U => (H U - wilsonExpectation N L β H) *
          (G U - wilsonExpectation N L β G))| ≤
      (∑ b ∈ B, linkOsc b G) * (∑ e : Link4D L, linkOsc e H) := by
  set μH : ℝ := wilsonExpectation N L β H
  set μG : ℝ := wilsonExpectation N L β G
  let U₀ : GaugeConfig N L := fun _ => 1
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hZ_ne : partitionFunction N L β ≠ 0 := ne_of_gt hZ_pos
  -- Replace `G U - μG` with `G U - G U₀` using `⟨H - μH⟩_β = 0`
  have hH_mean : wilsonExpectation N L β (fun U => H U - μH) = 0 := by
    have hpt : (fun U => H U - μH) = fun U => H U + (-μH) := by funext U; ring
    rw [hpt, wilsonExpectation_add β hH continuous_const, wilsonExpectation_const]
    dsimp only [μH]; ring
  have hcov_eq :
      wilsonExpectation N L β (fun U => (H U - μH) * (G U - μG)) =
        wilsonExpectation N L β (fun U => (H U - μH) * (G U - G U₀)) := by
    have hpt : (fun U => (H U - μH) * (G U - μG)) =
        fun U => (H U - μH) * (G U - G U₀) + (G U₀ - μG) * (H U - μH) := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => (H U - μH) * (G U - G U₀))
        (g := fun U => (G U₀ - μG) * (H U - μH))
        ((hH.sub continuous_const).mul (hG.sub continuous_const))
        (continuous_const.mul (hH.sub continuous_const)),
      wilsonExpectation_const_mul, hH_mean, mul_zero, add_zero]
  rw [hcov_eq]
  have hG_sum : ∑ e : Link4D L, linkOsc e G = ∑ b ∈ B, linkOsc b G := by
    rw [← Finset.sum_subset (Finset.subset_univ B)]
    intro e _ heB
    exact hG_supp e heB
  have hG_bd : ∀ U : GaugeConfig N L, |G U - G U₀| ≤ ∑ b ∈ B, linkOsc b G := by
    intro U
    rw [← hG_sum]
    exact abs_sub_le_sum_linkOsc hG U U₀
  have hH_bd : ∀ U : GaugeConfig N L, |H U - μH| ≤ ∑ e : Link4D L, linkOsc e H := by
    intro U
    have hrepr : H U - μH =
        (∫ W : GaugeConfig N L, (H U - H W) * boltzmannWeight β W ∂(configHaar N L)) /
          partitionFunction N L β := by
      have hH_int : Integrable (fun W => H W * boltzmannWeight β W) (configHaar N L) :=
        (hH.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hbw_int : Integrable (boltzmannWeight β (N := N) (L := L)) (configHaar N L) :=
        (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpt : (fun W => (H U - H W) * boltzmannWeight β W) =
          fun W => H U * boltzmannWeight β W + (-1) * (H W * boltzmannWeight β W) := by
        funext W; ring
      rw [hpt,
        integral_add (f := fun W => H U * boltzmannWeight β W)
          (g := fun W => (-1) * (H W * boltzmannWeight β W))
          (hbw_int.const_mul _) (hH_int.const_mul _),
        integral_const_mul, integral_const_mul]
      dsimp only [μH, wilsonExpectation, partitionFunction] at hZ_ne ⊢
      field_simp [hZ_ne]
      ring
    rw [hrepr, abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc
      |∫ W : GaugeConfig N L, (H U - H W) * boltzmannWeight β W ∂(configHaar N L)|
          ≤ ∫ W : GaugeConfig N L, |(H U - H W) * boltzmannWeight β W| ∂(configHaar N L) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := configHaar N L)
                (fun W => (H U - H W) * boltzmannWeight β W)
      _ ≤ ∫ W : GaugeConfig N L,
            (∑ e : Link4D L, linkOsc e H) * boltzmannWeight β W ∂(configHaar N L) := by
            refine integral_mono
              ((((continuous_const.sub hH).mul (continuous_boltzmannWeight β)).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) fun W => ?_
            rw [abs_mul, abs_of_pos (boltzmannWeight_pos β W)]
            exact mul_le_mul_of_nonneg_right (abs_sub_le_sum_linkOsc hH U W)
              (le_of_lt (boltzmannWeight_pos β W))
      _ = (∑ e : Link4D L, linkOsc e H) * partitionFunction N L β := by
            rw [integral_const_mul]; rfl
  unfold wilsonExpectation
  rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
  have hGB_nn : 0 ≤ ∑ b ∈ B, linkOsc b G :=
    Finset.sum_nonneg fun b _ => linkOsc_nonneg b hG
  calc
    |∫ U : GaugeConfig N L,
        ((H U - μH) * (G U - G U₀)) * boltzmannWeight β U ∂(configHaar N L)|
        ≤ ∫ U : GaugeConfig N L,
            |((H U - μH) * (G U - G U₀)) * boltzmannWeight β U| ∂(configHaar N L) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := configHaar N L)
              (fun U => ((H U - μH) * (G U - G U₀)) * boltzmannWeight β U)
    _ ≤ ∫ U : GaugeConfig N L,
          ((∑ b ∈ B, linkOsc b G) * (∑ e : Link4D L, linkOsc e H)) *
            boltzmannWeight β U ∂(configHaar N L) := by
          refine integral_mono
            (((((hH.sub continuous_const).mul (hG.sub continuous_const)).mul
              (continuous_boltzmannWeight β)).abs).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun U => ?_
          rw [abs_mul, abs_mul, abs_of_pos (boltzmannWeight_pos β U)]
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (boltzmannWeight_pos β U))
          rw [mul_comm |H U - μH|]
          exact mul_le_mul (hG_bd U) (hH_bd U) (abs_nonneg _) hGB_nn
    _ = ((∑ b ∈ B, linkOsc b G) * (∑ e : Link4D L, linkOsc e H)) *
          partitionFunction N L β := by
          rw [integral_const_mul]; rfl

/-! ## Section 3: Single-Link `SU(N)` Heat-Bath Operator and Dobrushin Contraction -/

/-- Local Wilson action of the `≤ 6` plaquettes incident to link `e₀` when `U e₀` is set to `V`. -/
noncomputable def linkLocalAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) (U : GaugeConfig N L) (V : SUN N) : ℝ :=
  β * ∑ p ∈ incidentPlaquettes e₀,
    (1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ))

/-- Residual Wilson action of plaquettes not incident to link `e₀`. -/
noncomputable def linkRestAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  β * ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => p ∉ incidentPlaquettes e₀),
    (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

theorem plaquetteHolonomy_update_of_not_mem_boundaryFinset {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {e₀ : Link4D L} {p : Plaquette4D L}
    (hp : e₀ ∉ boundaryFinset p) (U : GaugeConfig N L) (V : SUN N) :
    plaquetteHolonomy (Function.update U e₀ V) p = plaquetteHolonomy U p := by
  have hne : ∀ i : Fin 4, plaquetteBoundaryLinks p i ≠ e₀ := fun i h =>
    hp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
  have h0 : plaquetteBoundaryLinks p 0 ≠ e₀ := hne 0
  have h1 : plaquetteBoundaryLinks p 1 ≠ e₀ := hne 1
  have h2 : plaquetteBoundaryLinks p 2 ≠ e₀ := hne 2
  have h3 : plaquetteBoundaryLinks p 3 ≠ e₀ := hne 3
  dsimp only [plaquetteBoundaryLinks] at h0 h1 h2 h3
  unfold plaquetteHolonomy
  rw [Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3]

private theorem linkRestAction_update {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) (U : GaugeConfig N L) (V : SUN N) :
    linkRestAction e₀ β (Function.update U e₀ V) = linkRestAction e₀ β U := by
  unfold linkRestAction
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  have hnot_inc : p ∉ incidentPlaquettes e₀ := (Finset.mem_filter.mp hp).2
  have hnot_bd : e₀ ∉ boundaryFinset p := fun h =>
    hnot_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
  rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset hnot_bd]

private theorem wilsonAction_update_eq_local_add_rest {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) (U : GaugeConfig N L) (V : SUN N) :
    wilsonAction β (Function.update U e₀ V) =
      linkLocalAction e₀ β U V + linkRestAction e₀ β U := by
  rw [← linkRestAction_update e₀ β U V]
  unfold wilsonAction linkLocalAction linkRestAction
  set f : Plaquette4D L → ℝ :=
    fun p => 1 - ((plaquetteHolonomy (Function.update U e₀ V) p).1.trace.re) / (N : ℝ)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Plaquette4D L)))
    (p := fun p => p ∈ incidentPlaquettes e₀) (f := f)
  have hinc : (Finset.univ : Finset (Plaquette4D L)).filter (fun p => p ∈ incidentPlaquettes e₀) =
      incidentPlaquettes e₀ := by
    ext p; simp
  rw [hinc] at hsplit
  rw [← hsplit]
  ring

noncomputable def linkLocalKernel {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) (U : GaugeConfig N L) (V : SUN N) : ℝ :=
  Real.exp (-linkLocalAction e₀ β U V)

noncomputable def linkLocalDenom {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  ∫ V : SUN N, linkLocalKernel e₀ β U V ∂(sunHaar N)

private theorem continuous_update_pair {N : ℕ} {L : Fin 4 → ℕ} (e₀ : Link4D L) :
    Continuous (fun q : GaugeConfig N L × SUN N => Function.update q.1 e₀ q.2) := by
  refine continuous_pi fun e => ?_
  by_cases h : e = e₀
  · subst h
    have hfn : (fun q : GaugeConfig N L × SUN N => Function.update q.1 e q.2 e) =
        fun q => q.2 := funext fun q => Function.update_self e q.2 q.1
    rw [hfn]; exact continuous_snd
  · have hfn : (fun q : GaugeConfig N L × SUN N => Function.update q.1 e₀ q.2 e) =
        fun q => q.1 e := funext fun q => Function.update_of_ne h q.2 q.1
    rw [hfn]; exact (continuous_apply e).comp continuous_fst

private theorem continuous_linkLocalKernel_uncurry {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) :
    Continuous (fun q : GaugeConfig N L × SUN N => linkLocalKernel e₀ β q.1 q.2) := by
  unfold linkLocalKernel linkLocalAction
  refine Real.continuous_exp.comp ((continuous_const.mul ?_).neg)
  refine continuous_finsetSum _ fun p _ => continuous_const.sub ?_
  exact (Complex.continuous_re.comp
    (((continuous_plaquetteHolonomy p).comp
      (continuous_update_pair e₀)).subtype_val.matrix_trace)).div_const _

theorem continuous_linkLocalKernel_right {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) (U : GaugeConfig N L) :
    Continuous (fun V : SUN N => linkLocalKernel e₀ β U V) := by
  have hcU : Continuous (fun V : SUN N => Function.update U e₀ V) := by
    refine continuous_pi fun e => ?_
    by_cases h : e = e₀
    · subst h
      have hfn : (fun V : SUN N => Function.update U e V e) = id :=
        funext fun V => Function.update_self e V U
      rw [hfn]; exact continuous_id
    · have hfn : (fun V : SUN N => Function.update U e₀ V e) = fun _ => U e :=
        funext fun V => Function.update_of_ne h V U
      rw [hfn]; exact continuous_const
  unfold linkLocalKernel linkLocalAction
  refine Real.continuous_exp.comp ((continuous_const.mul ?_).neg)
  refine continuous_finsetSum _ fun p _ => continuous_const.sub ?_
  exact (Complex.continuous_re.comp
    (((continuous_plaquetteHolonomy p).comp hcU).subtype_val.matrix_trace)).div_const _

theorem linkLocalDenom_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) (U : GaugeConfig N L) :
    0 < linkLocalDenom e₀ β U := by
  unfold linkLocalDenom
  let g : SUN N → ℝ := fun V => linkLocalKernel e₀ β U V
  have hg_cont : Continuous g := continuous_linkLocalKernel_right e₀ β U
  have hg_nn : 0 ≤ g := fun _ => le_of_lt (Real.exp_pos _)
  have hg_ne : g 1 ≠ 0 := ne_of_gt (Real.exp_pos _)
  exact hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) hg_nn hg_ne

/-- Single-link conditional Wilson Gibbs heat-bath operator
`(Γ_{e₀} F)(U) := (∫_{SU(N)} F(update U e₀ V) e^{-S_{e₀}(β, U, V)} dμ_Haar(V)) / Z_{e₀}(β, U)`. -/
noncomputable def linkGibbsUpdate {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  (∫ V : SUN N, F (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N)) /
    linkLocalDenom e₀ β U

theorem continuous_linkGibbsUpdate {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    Continuous (linkGibbsUpdate e₀ β F) := by
  have hnum : Continuous (fun U : GaugeConfig N L =>
      ∫ V : SUN N, F (Function.update U e₀ V) * linkLocalKernel e₀ β U V ∂(sunHaar N)) := by
    have hunc : Continuous (fun q : GaugeConfig N L × SUN N =>
        F (Function.update q.1 e₀ q.2) * linkLocalKernel e₀ β q.1 q.2) :=
      (hF.comp (continuous_update_pair e₀)).mul (continuous_linkLocalKernel_uncurry e₀ β)
    have hc := continuous_parametric_integral_of_continuous
      (μ := sunHaar N)
      (f := fun (U : GaugeConfig N L) (V : SUN N) =>
        F (Function.update U e₀ V) * linkLocalKernel e₀ β U V)
      hunc (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hden : Continuous (linkLocalDenom (N := N) (L := L) e₀ β) := by
    have hc := continuous_parametric_integral_of_continuous
      (μ := sunHaar N)
      (f := fun (U : GaugeConfig N L) (V : SUN N) => linkLocalKernel e₀ β U V)
      (continuous_linkLocalKernel_uncurry e₀ β) (s := Set.univ) isCompact_univ
    unfold linkLocalDenom
    simpa only [Measure.restrict_univ] using hc
  unfold linkGibbsUpdate
  exact hnum.div hden fun U => ne_of_gt (linkLocalDenom_pos e₀ β U)

theorem linkGibbsUpdate_update_self {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) (F : GaugeConfig N L → ℝ)
    (U : GaugeConfig N L) (W : SUN N) :
    linkGibbsUpdate e₀ β F (Function.update U e₀ W) = linkGibbsUpdate e₀ β F U := by
  have hker : ∀ V : SUN N,
      linkLocalKernel e₀ β (Function.update U e₀ W) V = linkLocalKernel e₀ β U V := by
    intro V
    unfold linkLocalKernel linkLocalAction
    simp [Function.update_idem]
  have hF_eq : ∀ V : SUN N,
      F (Function.update (Function.update U e₀ W) e₀ V) = F (Function.update U e₀ V) := by
    intro V; simp [Function.update_idem]
  unfold linkGibbsUpdate linkLocalDenom
  simp_rw [hker, hF_eq]

/-- Self-oscillation annihilation: `linkOsc e₀ (linkGibbsUpdate e₀ β F) = 0`. -/
theorem linkOsc_linkGibbsUpdate_self {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    linkOsc e₀ (linkGibbsUpdate e₀ β F) = 0 :=
  linkOsc_eq_zero_of_indep e₀ (continuous_linkGibbsUpdate e₀ β hF) fun U V₁ V₂ => by
    rw [linkGibbsUpdate_update_self, linkGibbsUpdate_update_self]

private instance instUniqueEqLink {L : Fin 4 → ℕ} (e₀ : Link4D L) :
    Unique { e : Link4D L // e = e₀ } where
  default := ⟨e₀, rfl⟩
  uniq := fun ⟨_, h⟩ => Subtype.ext h

/-- **Single-Link Conditional Gibbs Tower Identity**:
For every continuous `F, G : GaugeConfig N L → ℝ` where `G` does not depend on link `e₀`,
`⟨linkGibbsUpdate e₀ β F * G⟩_{N, L, β} = ⟨F * G⟩_{N, L, β}`. -/
theorem wilsonExpectation_linkGibbsUpdate_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) {F G : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hG_indep : ∀ (U : GaugeConfig N L) (V : SUN N), G (Function.update U e₀ V) = G U) :
    wilsonExpectation N L β (fun U => linkGibbsUpdate e₀ β F U * G U) =
      wilsonExpectation N L β (fun U => F U * G U) := by
  unfold wilsonExpectation
  congr 1
  let SingleSub := { e : Link4D L // e = e₀ }
  let RestSub := { e : Link4D L // ¬(e = e₀) }
  let μS : Measure (SingleSub → SUN N) := Measure.pi fun _ => sunHaar N
  let μR : Measure (RestSub → SUN N) := Measure.pi fun _ => sunHaar N
  have : IsProbabilityMeasure μS := by dsimp only [μS]; infer_instance
  have : IsProbabilityMeasure μR := by dsimp only [μR]; infer_instance
  let eSplit : GaugeConfig N L ≃ᵐ ((SingleSub → SUN N) × (RestSub → SUN N)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN N) (· = e₀)
  have hmp : MeasurePreserving eSplit (configHaar N L) (μS.prod μR) := by
    dsimp only [configHaar, eSplit, μS, μR]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => sunHaar N) (· = e₀)
  have hmp_uniq : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : SingleSub => SUN N))
      μS (sunHaar N) :=
    measurePreserving_piUnique (fun _ : SingleSub => sunHaar N)
  have hsymm_eq : ∀ (uS : SingleSub → SUN N) (uR : RestSub → SUN N),
      eSplit.symm (uS, uR) =
        Function.update (eSplit.symm (fun _ => 1, uR)) e₀ (uS ⟨e₀, rfl⟩) := by
    intro uS uR
    funext e
    by_cases he : e = e₀
    · subst he
      rw [Function.update_self]
      change (Equiv.piEquivPiSubtypeProd (· = e) (fun _ : Link4D L => SUN N)).symm (uS, uR) e =
        uS ⟨e, rfl⟩
      simp [Equiv.piEquivPiSubtypeProd_symm_apply]
    · rw [Function.update_of_ne he]
      change (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link4D L => SUN N)).symm (uS, uR) e =
        (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link4D L => SUN N)).symm (fun _ => 1, uR) e
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, he]
  have hsymm_cont : Continuous eSplit.symm := by
    refine continuous_pi fun e => ?_
    by_cases he : e = e₀
    · let es : SingleSub := ⟨e, he⟩
      have hfn : (fun q : (SingleSub → SUN N) × (RestSub → SUN N) => eSplit.symm q e) =
          fun q => q.1 es := by
        funext q
        change (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link4D L => SUN N)).symm q e = q.1 es
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, he, es]
      rw [hfn]; exact (continuous_apply es).comp continuous_fst
    · let er : RestSub := ⟨e, he⟩
      have hfn : (fun q : (SingleSub → SUN N) × (RestSub → SUN N) => eSplit.symm q e) =
          fun q => q.2 er := by
        funext q
        change (Equiv.piEquivPiSubtypeProd (· = e₀) (fun _ : Link4D L => SUN N)).symm q e = q.2 er
        simp [Equiv.piEquivPiSubtypeProd_symm_apply, he, er]
      rw [hfn]; exact (continuous_apply er).comp continuous_snd
  have hΓ_cont : Continuous (linkGibbsUpdate e₀ β F) := continuous_linkGibbsUpdate e₀ β hF
  rw [← hmp.symm.integral_comp' (fun U => linkGibbsUpdate e₀ β F U * G U * boltzmannWeight β U),
    ← hmp.symm.integral_comp' (fun U => F U * G U * boltzmannWeight β U)]
  have hintL : Integrable
      (fun q : (SingleSub → SUN N) × (RestSub → SUN N) =>
        linkGibbsUpdate e₀ β F (eSplit.symm q) * G (eSplit.symm q) *
          boltzmannWeight β (eSplit.symm q))
      (μS.prod μR) :=
    (((hΓ_cont.mul hG).mul (continuous_boltzmannWeight β)).comp hsymm_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintR : Integrable
      (fun q : (SingleSub → SUN N) × (RestSub → SUN N) =>
        F (eSplit.symm q) * G (eSplit.symm q) * boltzmannWeight β (eSplit.symm q))
      (μS.prod μR) :=
    (((hF.mul hG).mul (continuous_boltzmannWeight β)).comp hsymm_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ q, linkGibbsUpdate e₀ β F (eSplit.symm q) * G (eSplit.symm q) *
      boltzmannWeight β (eSplit.symm q) ∂(μS.prod μR)) =
    ∫ q, F (eSplit.symm q) * G (eSplit.symm q) *
      boltzmannWeight β (eSplit.symm q) ∂(μS.prod μR)
  rw [integral_prod_symm _ hintL, integral_prod_symm _ hintR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun uR => ?_)
  dsimp only
  let Ubase : GaugeConfig N L := eSplit.symm (fun _ => 1, uR)
  have huS_eq : ∀ uS : SingleSub → SUN N,
      eSplit.symm (uS, uR) = Function.update Ubase e₀ (uS default) :=
    fun uS => hsymm_eq uS uR
  have hG_eq : ∀ uS : SingleSub → SUN N, G (eSplit.symm (uS, uR)) = G Ubase :=
    fun uS => by rw [huS_eq uS, hG_indep]
  have hΓ_eq : ∀ uS : SingleSub → SUN N, linkGibbsUpdate e₀ β F (eSplit.symm (uS, uR)) =
      linkGibbsUpdate e₀ β F Ubase :=
    fun uS => by rw [huS_eq uS, linkGibbsUpdate_update_self]
  have hbw_eq : ∀ uS : SingleSub → SUN N, boltzmannWeight β (eSplit.symm (uS, uR)) =
      linkLocalKernel e₀ β Ubase (uS default) * Real.exp (-linkRestAction e₀ β Ubase) := by
    intro uS
    rw [huS_eq uS]
    unfold boltzmannWeight linkLocalKernel
    rw [wilsonAction_update_eq_local_add_rest e₀ β Ubase (uS default), neg_add_rev, Real.exp_add]
    ring
  simp_rw [hG_eq, hΓ_eq, hbw_eq]
  set wRest : ℝ := Real.exp (-linkRestAction e₀ β Ubase)
  have hL_pt : (fun uS : SingleSub → SUN N =>
      linkGibbsUpdate e₀ β F Ubase * G Ubase * (linkLocalKernel e₀ β Ubase (uS default) * wRest)) =
      fun uS => (linkGibbsUpdate e₀ β F Ubase * G Ubase * wRest) *
        linkLocalKernel e₀ β Ubase (MeasurableEquiv.piUnique (fun _ : SingleSub => SUN N) uS) := by
    funext uS
    change linkGibbsUpdate e₀ β F Ubase * G Ubase *
        (linkLocalKernel e₀ β Ubase (uS default) * wRest) =
      (linkGibbsUpdate e₀ β F Ubase * G Ubase * wRest) *
        linkLocalKernel e₀ β Ubase (uS default)
    ring
  have hR_pt : (fun uS : SingleSub → SUN N =>
      F (eSplit.symm (uS, uR)) * G Ubase * (linkLocalKernel e₀ β Ubase (uS default) * wRest)) =
      fun uS => (G Ubase * wRest) *
        (F (Function.update Ubase e₀ (MeasurableEquiv.piUnique (fun _ : SingleSub => SUN N) uS)) *
          linkLocalKernel e₀ β Ubase (MeasurableEquiv.piUnique (fun _ : SingleSub => SUN N) uS)) := by
    funext uS
    rw [huS_eq uS]
    change F (Function.update Ubase e₀ (uS default)) * G Ubase *
        (linkLocalKernel e₀ β Ubase (uS default) * wRest) =
      (G Ubase * wRest) *
        (F (Function.update Ubase e₀ (uS default)) * linkLocalKernel e₀ β Ubase (uS default))
    ring
  rw [hL_pt, integral_const_mul,
    hmp_uniq.integral_comp' (fun V => linkLocalKernel e₀ β Ubase V),
    hR_pt, integral_const_mul,
    hmp_uniq.integral_comp' (fun V => F (Function.update Ubase e₀ V) * linkLocalKernel e₀ β Ubase V)]
  change (linkGibbsUpdate e₀ β F Ubase * G Ubase * wRest) * linkLocalDenom e₀ β Ubase = _
  unfold linkGibbsUpdate
  have hden_ne : linkLocalDenom e₀ β Ubase ≠ 0 := ne_of_gt (linkLocalDenom_pos e₀ β Ubase)
  field_simp [hden_ne]

theorem wilsonExpectation_linkGibbsUpdate {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    wilsonExpectation N L β (linkGibbsUpdate e₀ β F) = wilsonExpectation N L β F := by
  have h := wilsonExpectation_linkGibbsUpdate_mul e₀ β hF
    (G := fun _ => 1) continuous_const (fun _ _ => rfl)
  simpa only [mul_one] using h

/-! ## Section 4: Shared-Plaquette Multiplicity, Neighbor Oscillation, and Dobrushin Row Sum -/

/-- Plaquettes incident to `e₀` that also contain `e'` on their boundary. -/
def sharedIncidentPlaquettes {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ e' : Link4D L) : Finset (Plaquette4D L) :=
  (incidentPlaquettes e₀).filter (fun p => e' ∈ boundaryFinset p)

/-- **Dobrushin Neighbor Oscillation Bound for Single-Link `SU(N)` Heat-Bath Updates**:
For every `N ≥ 1`, `β ≥ 0`, and `e' ≠ e₀`,
`δ_{e'}(Γ_{e₀} F) ≤ δ_{e'}(F) + (1 - exp (-4 * β * (sharedIncidentPlaquettes e₀ e').card)) * δ_{e₀}(F)`. -/
theorem linkOsc_linkGibbsUpdate_ne_le {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) {e' : Link4D L} (hne : e' ≠ e₀)
    {β : ℝ} (hβ : 0 ≤ β) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    linkOsc e' (linkGibbsUpdate e₀ β F) ≤
      linkOsc e' F +
        (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ))) *
          linkOsc e₀ F := by
  set m : ℕ := (sharedIncidentPlaquettes e₀ e').card
  set a : ℝ := 2 * β * (m : ℝ)
  have ha_nn : 0 ≤ a := by positivity
  have h1m_nn : 0 ≤ 1 - Real.exp (-4 * β * (m : ℝ)) := by
    have : Real.exp (-4 * β * (m : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hrhs_nn : 0 ≤ linkOsc e' F +
      (1 - Real.exp (-4 * β * (m : ℝ))) * linkOsc e₀ F :=
    add_nonneg (linkOsc_nonneg e' hF) (mul_nonneg h1m_nn (linkOsc_nonneg e₀ hF))
  rw [linkOsc_le_iff e' (continuous_linkGibbsUpdate e₀ β hF) hrhs_nn]
  intro U W₁ W₂
  let U₁ : GaugeConfig N L := Function.update U e' W₁
  let U₂ : GaugeConfig N L := Function.update U e' W₂
  -- Local action difference `|S_{e₀}(β, U₁, V) - S_{e₀}(β, U₂, V)| ≤ a` for all `V ∈ SUN N`
  have hact_diff : ∀ V : SUN N,
      |linkLocalAction e₀ β U₁ V - linkLocalAction e₀ β U₂ V| ≤ a := by
    intro V
    unfold linkLocalAction
    rw [← mul_sub, abs_mul, abs_of_nonneg hβ]
    set d : Plaquette4D L → ℝ := fun p =>
      (1 - ((plaquetteHolonomy (Function.update U₁ e₀ V) p).1.trace.re) / (N : ℝ)) -
        (1 - ((plaquetteHolonomy (Function.update U₂ e₀ V) p).1.trace.re) / (N : ℝ))
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := incidentPlaquettes e₀) (p := fun p => e' ∈ boundaryFinset p) (f := d)
    have hzero_not :
        ∑ p ∈ (incidentPlaquettes e₀).filter (fun p => e' ∉ boundaryFinset p), d p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : e' ∉ boundaryFinset p := (Finset.mem_filter.mp hp).2
      have hcomm1 : Function.update U₁ e₀ V =
          Function.update (Function.update U e₀ V) e' W₁ :=
        Function.update_comm hne W₁ V U
      have hcomm2 : Function.update U₂ e₀ V =
          Function.update (Function.update U e₀ V) e' W₂ :=
        Function.update_comm hne W₂ V U
      dsimp only [d]
      rw [hcomm1, hcomm2,
        plaquetteHolonomy_update_of_not_mem_boundaryFinset hnot,
        plaquetteHolonomy_update_of_not_mem_boundaryFinset hnot, sub_self]
    have hsum_eq : ∑ p ∈ incidentPlaquettes e₀, d p =
        ∑ p ∈ sharedIncidentPlaquettes e₀ e', d p := by
      unfold sharedIncidentPlaquettes
      linarith [hsplit, hzero_not]
    rw [← Finset.sum_sub_distrib]
    change β * |∑ p ∈ incidentPlaquettes e₀, d p| ≤ a
    rw [hsum_eq]
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_le : ∀ p ∈ sharedIncidentPlaquettes e₀ e', |d p| ≤ 2 := by
      intro p _
      have hb1 : 0 ≤ 1 - ((plaquetteHolonomy (Function.update U₁ e₀ V) p).1.trace.re) / (N : ℝ) ∧
          1 - ((plaquetteHolonomy (Function.update U₁ e₀ V) p).1.trace.re) / (N : ℝ) ≤ 2 := by
        refine ⟨plaquetteDefect_nonneg hN _ p, ?_⟩
        have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
          ((Matrix.mem_specialUnitaryGroup_iff.mp
            (plaquetteHolonomy (Function.update U₁ e₀ V) p).2).1)
        have hdiv : (-1 : ℝ) ≤ ((plaquetteHolonomy (Function.update U₁ e₀ V) p).1.trace.re) / (N : ℝ) := by
          rw [le_div_iff₀ hNr]; linarith [(abs_le.mp habs).1]
        linarith
      have hb2 : 0 ≤ 1 - ((plaquetteHolonomy (Function.update U₂ e₀ V) p).1.trace.re) / (N : ℝ) ∧
          1 - ((plaquetteHolonomy (Function.update U₂ e₀ V) p).1.trace.re) / (N : ℝ) ≤ 2 := by
        refine ⟨plaquetteDefect_nonneg hN _ p, ?_⟩
        have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
          ((Matrix.mem_specialUnitaryGroup_iff.mp
            (plaquetteHolonomy (Function.update U₂ e₀ V) p).2).1)
        have hdiv : (-1 : ℝ) ≤ ((plaquetteHolonomy (Function.update U₂ e₀ V) p).1.trace.re) / (N : ℝ) := by
          rw [le_div_iff₀ hNr]; linarith [(abs_le.mp habs).1]
        linarith
      dsimp only [d]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hsum_abs : |∑ p ∈ sharedIncidentPlaquettes e₀ e', d p| ≤ 2 * (m : ℝ) := by
      calc
        |∑ p ∈ sharedIncidentPlaquettes e₀ e', d p|
            ≤ ∑ p ∈ sharedIncidentPlaquettes e₀ e', |d p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ sharedIncidentPlaquettes e₀ e', (2 : ℝ) := Finset.sum_le_sum hd_le
        _ = 2 * (m : ℝ) := by simp [m, mul_comm (2 : ℝ)]
    dsimp only [a]
    nlinarith [mul_le_mul_of_nonneg_left hsum_abs hβ]
  -- Ratio bounds between `k₁(V)` and `k₂(V)` and conditional densities `p₁(V), p₂(V)`
  set Z₁ : ℝ := linkLocalDenom e₀ β U₁
  set Z₂ : ℝ := linkLocalDenom e₀ β U₂
  have hZ₁_pos : 0 < Z₁ := linkLocalDenom_pos e₀ β U₁
  have hZ₂_pos : 0 < Z₂ := linkLocalDenom_pos e₀ β U₂
  have hZ₁_ne : Z₁ ≠ 0 := ne_of_gt hZ₁_pos
  have hZ₂_ne : Z₂ ≠ 0 := ne_of_gt hZ₂_pos
  have hker_bds : ∀ V : SUN N,
      Real.exp (-a) * linkLocalKernel e₀ β U₂ V ≤ linkLocalKernel e₀ β U₁ V ∧
        linkLocalKernel e₀ β U₁ V ≤ Real.exp a * linkLocalKernel e₀ β U₂ V := by
    intro V
    have hab := abs_le.mp (hact_diff V)
    unfold linkLocalKernel
    rw [← Real.exp_add, ← Real.exp_add]
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  have hZ₁_le : Z₁ ≤ Real.exp a * Z₂ := by
    dsimp only [Z₁, Z₂, linkLocalDenom]
    rw [← integral_const_mul]
    exact integral_mono
      ((continuous_linkLocalKernel_right e₀ β U₁).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (continuous_linkLocalKernel_right e₀ β U₂)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun V => (hker_bds V).2
  let p₁ : SUN N → ℝ := fun V => linkLocalKernel e₀ β U₁ V / Z₁
  let p₂ : SUN N → ℝ := fun V => linkLocalKernel e₀ β U₂ V / Z₂
  have hp₁_cont : Continuous p₁ := (continuous_linkLocalKernel_right e₀ β U₁).div_const Z₁
  have hp₂_cont : Continuous p₂ := (continuous_linkLocalKernel_right e₀ β U₂).div_const Z₂
  have hp₁_nn : ∀ V, 0 ≤ p₁ V := fun V => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ₁_pos)
  have hp₂_nn : ∀ V, 0 ≤ p₂ V := fun V => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ₂_pos)
  have hp₁_int1 : ∫ V : SUN N, p₁ V ∂(sunHaar N) = 1 := by
    dsimp only [p₁]; rw [integral_div]; exact div_self hZ₁_ne
  have hp₂_int1 : ∫ V : SUN N, p₂ V ∂(sunHaar N) = 1 := by
    dsimp only [p₂]; rw [integral_div]; exact div_self hZ₂_ne
  set θ : ℝ := Real.exp (-4 * β * (m : ℝ))
  have hp₁_ge : ∀ V : SUN N, θ * p₂ V ≤ p₁ V := by
    intro V
    dsimp only [p₁, p₂]
    have hθ_eq : θ = Real.exp (-a) / Real.exp a := by
      rw [← Real.exp_sub]; dsimp only [θ, a]; congr 1; ring
    have h1 : (Real.exp (-a) * linkLocalKernel e₀ β U₂ V) / (Real.exp a * Z₂) ≤
        linkLocalKernel e₀ β U₁ V / Z₁ := by
      calc
        (Real.exp (-a) * linkLocalKernel e₀ β U₂ V) / (Real.exp a * Z₂)
            ≤ (Real.exp (-a) * linkLocalKernel e₀ β U₂ V) / Z₁ :=
              div_le_div_of_nonneg_left
                (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
                hZ₁_pos hZ₁_le
        _ ≤ linkLocalKernel e₀ β U₁ V / Z₁ :=
              div_le_div_of_nonneg_right (hker_bds V).1 (le_of_lt hZ₁_pos)
    rwa [mul_div_mul_comm, ← hθ_eq] at h1
  let f₁ : SUN N → ℝ := fun V => F (Function.update U₁ e₀ V)
  let f₂ : SUN N → ℝ := fun V => F (Function.update U₂ e₀ V)
  have hf₁_cont : Continuous f₁ :=
    hF.comp ((continuous_update_pair e₀).comp (Continuous.prodMk_right U₁))
  have hf₂_cont : Continuous f₂ :=
    hF.comp ((continuous_update_pair e₀).comp (Continuous.prodMk_right U₂))
  -- Split `|∫ f₁ p₁ - ∫ f₂ p₂| ≤ |∫ (f₁ - f₂) p₁| + |∫ f₂ (p₁ - p₂)|`
  have hSplit :
      linkGibbsUpdate e₀ β F U₁ - linkGibbsUpdate e₀ β F U₂ =
        (∫ V : SUN N, (f₁ V - f₂ V) * p₁ V ∂(sunHaar N)) +
          (∫ V : SUN N, f₂ V * (p₁ V - p₂ V) ∂(sunHaar N)) := by
    have hi1 : Integrable (fun V => f₁ V * p₁ V) (sunHaar N) :=
      (hf₁_cont.mul hp₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun V => f₂ V * p₁ V) (sunHaar N) :=
      (hf₂_cont.mul hp₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi3 : Integrable (fun V => f₂ V * p₂ V) (sunHaar N) :=
      (hf₂_cont.mul hp₂_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hL1 : ∫ V : SUN N, f₁ V * p₁ V ∂(sunHaar N) = linkGibbsUpdate e₀ β F U₁ := by
      dsimp only [f₁, p₁, linkGibbsUpdate]; simp_rw [← mul_div_assoc]; rw [integral_div]
    have hL2 : ∫ V : SUN N, f₂ V * p₂ V ∂(sunHaar N) = linkGibbsUpdate e₀ β F U₂ := by
      dsimp only [f₂, p₂, linkGibbsUpdate]; simp_rw [← mul_div_assoc]; rw [integral_div]
    have hpt1 : (fun V => (f₁ V - f₂ V) * p₁ V) = fun V => f₁ V * p₁ V - f₂ V * p₁ V := by
      funext V; ring
    have hpt2 : (fun V => f₂ V * (p₁ V - p₂ V)) = fun V => f₂ V * p₁ V - f₂ V * p₂ V := by
      funext V; ring
    rw [hpt1, integral_sub hi1 hi2, hpt2, integral_sub hi2 hi3, hL1, hL2]
    ring
  have hTerm1 : |∫ V : SUN N, (f₁ V - f₂ V) * p₁ V ∂(sunHaar N)| ≤ linkOsc e' F := by
    calc
      |∫ V : SUN N, (f₁ V - f₂ V) * p₁ V ∂(sunHaar N)|
          ≤ ∫ V : SUN N, |(f₁ V - f₂ V) * p₁ V| ∂(sunHaar N) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := sunHaar N) (fun V => (f₁ V - f₂ V) * p₁ V)
      _ ≤ ∫ V : SUN N, linkOsc e' F * p₁ V ∂(sunHaar N) := by
            refine integral_mono
              ((((hf₁_cont.sub hf₂_cont).mul hp₁_cont).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul hp₁_cont).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) fun V => ?_
            rw [abs_mul, abs_of_nonneg (hp₁_nn V)]
            refine mul_le_mul_of_nonneg_right ?_ (hp₁_nn V)
            dsimp only [f₁, f₂, U₁, U₂]
            rw [Function.update_comm hne W₁ V U, Function.update_comm hne W₂ V U]
            exact abs_sub_update_le_linkOsc e' hF (Function.update U e₀ V) W₁ W₂
      _ = linkOsc e' F := by rw [integral_const_mul, hp₁_int1, mul_one]
  set μ₂ : ℝ := ∫ V' : SUN N, f₂ V' * p₂ V' ∂(sunHaar N)
  have hf₂_dev : ∀ V : SUN N, |f₂ V - μ₂| ≤ linkOsc e₀ F := by
    intro V
    have hrepr : f₂ V - μ₂ = ∫ V' : SUN N, (f₂ V - f₂ V') * p₂ V' ∂(sunHaar N) := by
      have hi_f2p2 : Integrable (fun V' => f₂ V' * p₂ V') (sunHaar N) :=
        (hf₂_cont.mul hp₂_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi_p2 : Integrable p₂ (sunHaar N) :=
        hp₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpt : (fun V' => (f₂ V - f₂ V') * p₂ V') =
          fun V' => f₂ V * p₂ V' - f₂ V' * p₂ V' := by funext V'; ring
      rw [hpt, integral_sub (hi_p2.const_mul _) hi_f2p2, integral_const_mul, hp₂_int1, mul_one]
    rw [hrepr]
    calc
      |∫ V' : SUN N, (f₂ V - f₂ V') * p₂ V' ∂(sunHaar N)|
          ≤ ∫ V' : SUN N, |(f₂ V - f₂ V') * p₂ V'| ∂(sunHaar N) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := sunHaar N) (fun V' => (f₂ V - f₂ V') * p₂ V')
      _ ≤ ∫ V' : SUN N, linkOsc e₀ F * p₂ V' ∂(sunHaar N) := by
            refine integral_mono
              (((((continuous_const.sub hf₂_cont).mul hp₂_cont).abs)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul hp₂_cont).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) fun V' => ?_
            rw [abs_mul, abs_of_nonneg (hp₂_nn V')]
            exact mul_le_mul_of_nonneg_right (abs_sub_update_le_linkOsc e₀ hF U₂ V V') (hp₂_nn V')
      _ = linkOsc e₀ F := by rw [integral_const_mul, hp₂_int1, mul_one]
  have hTerm2 : |∫ V : SUN N, f₂ V * (p₁ V - p₂ V) ∂(sunHaar N)| ≤
      (1 - θ) * linkOsc e₀ F := by
    let r : SUN N → ℝ := fun V => p₁ V - θ * p₂ V
    have hr_cont : Continuous r := hp₁_cont.sub (continuous_const.mul hp₂_cont)
    have hr_nn : ∀ V, 0 ≤ r V := fun V => sub_nonneg.mpr (hp₁_ge V)
    have hr_int : ∫ V : SUN N, r V ∂(sunHaar N) = 1 - θ := by
      have hi1 : Integrable p₁ (sunHaar N) :=
        hp₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable p₂ (sunHaar N) :=
        hp₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      dsimp only [r]
      rw [integral_sub hi1 (hi2.const_mul θ), integral_const_mul, hp₁_int1, hp₂_int1, mul_one]
    have hrew : ∫ V : SUN N, f₂ V * (p₁ V - p₂ V) ∂(sunHaar N) =
        ∫ V : SUN N, (f₂ V - μ₂) * r V ∂(sunHaar N) := by
      have hi_f2p1 : Integrable (fun V => f₂ V * p₁ V) (sunHaar N) :=
        (hf₂_cont.mul hp₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi_f2p2 : Integrable (fun V => f₂ V * p₂ V) (sunHaar N) :=
        (hf₂_cont.mul hp₂_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi_p1 : Integrable p₁ (sunHaar N) :=
        hp₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi_p2 : Integrable p₂ (sunHaar N) :=
        hp₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hptR : (fun V => (f₂ V - μ₂) * r V) =
          fun V => ((f₂ V * p₁ V - θ * (f₂ V * p₂ V)) - μ₂ * p₁ V) + (μ₂ * θ) * p₂ V := by
        funext V; dsimp only [r]; ring
      have hptL : (fun V => f₂ V * (p₁ V - p₂ V)) = fun V => f₂ V * p₁ V - f₂ V * p₂ V := by
        funext V; ring
      rw [hptL, integral_sub hi_f2p1 hi_f2p2, hptR,
        integral_add
          (f := fun V => (f₂ V * p₁ V - θ * (f₂ V * p₂ V)) - μ₂ * p₁ V)
          (g := fun V => (μ₂ * θ) * p₂ V)
          (((hi_f2p1.sub (hi_f2p2.const_mul θ)).sub (hi_p1.const_mul μ₂)))
          (hi_p2.const_mul (μ₂ * θ)),
        integral_sub
          (f := fun V => f₂ V * p₁ V - θ * (f₂ V * p₂ V))
          (g := fun V => μ₂ * p₁ V)
          (hi_f2p1.sub (hi_f2p2.const_mul θ)) (hi_p1.const_mul μ₂),
        integral_sub
          (f := fun V => f₂ V * p₁ V)
          (g := fun V => θ * (f₂ V * p₂ V))
          hi_f2p1 (hi_f2p2.const_mul θ),
        integral_const_mul, integral_const_mul, integral_const_mul,
        hp₁_int1, hp₂_int1, mul_one, mul_one]
      dsimp only [μ₂]
      ring
    rw [hrew]
    calc
      |∫ V : SUN N, (f₂ V - μ₂) * r V ∂(sunHaar N)|
          ≤ ∫ V : SUN N, |(f₂ V - μ₂) * r V| ∂(sunHaar N) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := sunHaar N) (fun V => (f₂ V - μ₂) * r V)
      _ ≤ ∫ V : SUN N, linkOsc e₀ F * r V ∂(sunHaar N) := by
            refine integral_mono
              (((((hf₂_cont.sub continuous_const).mul hr_cont).abs)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul hr_cont).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) fun V => ?_
            rw [abs_mul, abs_of_nonneg (hr_nn V)]
            exact mul_le_mul_of_nonneg_right (hf₂_dev V) (hr_nn V)
      _ = (1 - θ) * linkOsc e₀ F := by rw [integral_const_mul, hr_int, mul_comm]
  calc
    |linkGibbsUpdate e₀ β F U₁ - linkGibbsUpdate e₀ β F U₂|
        ≤ |∫ V : SUN N, (f₁ V - f₂ V) * p₁ V ∂(sunHaar N)| +
            |∫ V : SUN N, f₂ V * (p₁ V - p₂ V) ∂(sunHaar N)| := by
          rw [hSplit]; exact abs_add_le _ _
    _ ≤ linkOsc e' F + (1 - θ) * linkOsc e₀ F := add_le_add hTerm1 hTerm2

/-- **Volume- and Rank-Independent 4D Hypercubic Shared-Plaquette Degree (`≤ 18`)**:
Every link `e₀` on any 4D periodic torus `L` shares at most `18` incident plaquette-neighbor pairs
(`≤ 6` incident plaquettes `× ≤ 3` other boundary links per plaquette). -/
theorem sum_sharedIncidentPlaquettes_le_eighteen {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) :
    ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e₀,
      (sharedIncidentPlaquettes e₀ e').card ≤ 18 := by
  have hswap :
      ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e₀,
          (sharedIncidentPlaquettes e₀ e').card =
        ∑ p ∈ incidentPlaquettes e₀, ((boundaryFinset p).erase e₀).card := by
    unfold sharedIncidentPlaquettes
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsub : (boundaryFinset p).erase e₀ ⊆ (Finset.univ : Finset (Link4D L)).erase e₀ :=
      Finset.erase_subset_erase e₀ (Finset.subset_univ _)
    rw [← Finset.sum_subset hsub]
    · have hones : ∑ x ∈ (boundaryFinset p).erase e₀,
          (if x ∈ boundaryFinset p then (1 : ℕ) else 0) =
          ∑ _x ∈ (boundaryFinset p).erase e₀, (1 : ℕ) :=
        Finset.sum_congr rfl fun e' he' => by simp [(Finset.mem_erase.mp he').2]
      rw [hones, Finset.sum_const, smul_eq_mul, mul_one]
    · intro e' he'_univ he'_not
      have hne : e' ≠ e₀ := (Finset.mem_erase.mp he'_univ).1
      have hnot_bd : e' ∉ boundaryFinset p := fun h =>
        he'_not (Finset.mem_erase.mpr ⟨hne, h⟩)
      simp [hnot_bd]
  rw [hswap]
  calc
    ∑ p ∈ incidentPlaquettes e₀, ((boundaryFinset p).erase e₀).card
        ≤ ∑ _p ∈ incidentPlaquettes e₀, 3 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have he₀_mem : e₀ ∈ boundaryFinset p := (Finset.mem_filter.mp hp).2
          have hcard_le4 : (boundaryFinset p).card ≤ 4 := by
            unfold boundaryFinset
            exact le_trans Finset.card_image_le (by simp)
          rw [Finset.card_erase_of_mem he₀_mem]
          omega
    _ = (incidentPlaquettes e₀).card * 3 := by simp
    _ ≤ 6 * 3 := Nat.mul_le_mul_right 3 (card_incidentPlaquettes_le_six e₀)

/-- **Exponentially Weighted 4D `SU(N)` Dobrushin Row-Sum Bound (`≤ 72 * β * exp γ`)**:
With temporal circle weights `w(e) = exp (-γ * circleDist (e.1 0) τ₀)` (`β ≥ 0`, `γ ≥ 0`),
`∑_{e' ≠ e₀} (w(e') / w(e₀)) * (1 - exp (-4 * β * m(e₀, e'))) ≤ 72 * β * exp γ`. -/
theorem weighted_dobrushin_row_sum_le {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (τ₀ : ZMod (L 0)) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e₀,
      (Real.exp (-γ * (circleDist (e'.1 0) τ₀ : ℝ)) /
        Real.exp (-γ * (circleDist (e₀.1 0) τ₀ : ℝ))) *
      (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ))) ≤
      72 * β * Real.exp γ := by
  calc
    ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e₀,
        (Real.exp (-γ * (circleDist (e'.1 0) τ₀ : ℝ)) /
          Real.exp (-γ * (circleDist (e₀.1 0) τ₀ : ℝ))) *
        (1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ)))
        ≤ ∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e₀,
            Real.exp γ * (4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ)) := by
          refine Finset.sum_le_sum fun e' _ => ?_
          by_cases h0 : sharedIncidentPlaquettes e₀ e' = ∅
          · rw [h0]; simp
          · obtain ⟨p, hp⟩ := Finset.nonempty_of_ne_empty h0
            have hp_inc : p ∈ incidentPlaquettes e₀ := (Finset.mem_filter.mp hp).1
            have he₀_bd : e₀ ∈ boundaryFinset p := (Finset.mem_filter.mp hp_inc).2
            have he'_bd : e' ∈ boundaryFinset p := (Finset.mem_filter.mp hp).2
            have hdist := circleDist_le_add_one_of_mem_boundaryFinset he₀_bd he'_bd τ₀
            have hdist_r : (circleDist (e₀.1 0) τ₀ : ℝ) ≤ (circleDist (e'.1 0) τ₀ : ℝ) + 1 := by
              exact_mod_cast hdist
            have hratio :
                Real.exp (-γ * (circleDist (e'.1 0) τ₀ : ℝ)) /
                  Real.exp (-γ * (circleDist (e₀.1 0) τ₀ : ℝ)) ≤ Real.exp γ := by
              rw [← Real.exp_sub]
              exact Real.exp_le_exp.mpr (by nlinarith)
            have h1m_nn : 0 ≤ 1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ)) := by
              have : Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by
                  have : 0 ≤ 4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ) := by positivity
                  linarith)
              linarith
            have h1m_le :
                1 - Real.exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ)) ≤
                  4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ) := by
              have := Real.add_one_le_exp (-4 * β * ((sharedIncidentPlaquettes e₀ e').card : ℝ))
              linarith
            exact mul_le_mul hratio h1m_le h1m_nn (le_of_lt (Real.exp_pos γ))
    _ = (4 * β * Real.exp γ) *
          ((∑ e' ∈ (Finset.univ : Finset (Link4D L)).erase e₀,
            (sharedIncidentPlaquettes e₀ e').card : ℕ) : ℝ) := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_
          ring
    _ ≤ (4 * β * Real.exp γ) * 18 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast sum_sharedIncidentPlaquettes_le_eighteen e₀
    _ = 72 * β * Real.exp γ := by ring

end TruthMines.YangMills4DMassGap
