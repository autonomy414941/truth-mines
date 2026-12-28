module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteWilsonLoop
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.MatrixTrace
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.Holonomy
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.LimitLaw
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SingleLinkGibbs

/-!
# The Wilson area law of 4D `SU(N)` lattice Yang–Mills at strong coupling

Let `N ≥ 2`, `0 ≤ β` and `6 tanh β ≤ 1`, with the Wilson weight `exp (β ∑ Re tr U_p / N)`. For
every probability law on `ℤ⁴` which satisfies the single-link equations, and every rectangle of
side lengths `R` and `T`,

* `|⟨tr U_{R × T} / N⟩| ≤ (2 / √3 * (6 tanh β) ^ T) ^ R` (`norm_integral_wilsonLoop_le`);
* `|⟨tr U_{R × T} / N⟩| ≤ (6 tanh β) ^ (R * T)` if `N` is even
  (`norm_integral_wilsonLoop_le_of_even`);
* if `0 < β` and `σ < -log (6 tanh β)`, then `|⟨tr U_{R × T} / N⟩| ≤ exp (-σ R T)` for every `R`
  and all `T ≥ T₀`, where `T₀` depends only on `β` and `σ`
  (`exists_forall_norm_integral_wilsonLoop_le_exp`).

This applies to every weak limit of periodic Wilson laws, along any tori growing in all four
directions (`norm_integral_wilsonLoop_le_of_tendsto`). For the finite periodic Wilson laws
themselves the bound holds up to an arbitrarily small error on all large tori
(`eventually_norm_wilsonExpectationC_loop_lt`). If `0 < β` and `6 tanh β < 1`, every lower limit
of `-log |⟨tr U_{R × T} / N⟩| / (R T)` as `T → ∞` is therefore at least `-log (6 tanh β) > 0`.

The proof follows the idea of Durhuus and Fröhlich. The links in direction `μ` between two
neighbouring hyperplanes form a layer. Given all other links, a layer is a three-dimensional
nonlinear `σ`-model with six neighbours per site, and it is invariant under multiplication by
the center of `SU(N)`. Resampling the links above the bottom side of the rectangle therefore
replaces the link of the top side by a matrix of norm `O((6 tanh β) ^ T)`, for all values of the
other links. The `R` layers contribute one such factor each.

Nothing is claimed for larger `β` or about a continuum limit.

Reference: B. Durhuus and J. Fröhlich, *Commun. Math. Phys.* 75 (1980) 103–151.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator

variable {N : ℕ}

/-! ## Loops of periodic configurations -/

private theorem straightHolonomyZ4_periodicLiftConfig {L : Fin 4 → ℕ} (U : GaugeConfig N L)
    (μ : Fin 4) (n : ℕ) (x : SiteZ4) :
    straightHolonomyZ4 (periodicLiftConfig U) μ n x =
      straightHolonomy U μ n (periodicLiftSite L x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [straightHolonomyZ4, straightHolonomy, ih, periodicLiftSite_shiftSiteZ4]
    rfl

/-- The rectangular holonomy of the periodic extension of a torus configuration is the
rectangular holonomy on the torus. -/
theorem rectangleHolonomyZ4_periodicLiftConfig {L : Fin 4 → ℕ} (U : GaugeConfig N L)
    (x : SiteZ4) (μ ν : Fin 4) (a b : ℕ) :
    rectangleHolonomyZ4 (periodicLiftConfig U) x μ ν a b =
      rectangleHolonomy U (periodicLiftSite L x) μ ν a b := by
  have h (κ : Fin 4) (n : ℕ) : periodicLiftSite L (Function.update x κ (x κ + n)) =
      shiftSiteN (periodicLiftSite L x) κ n := by
    funext i
    rw [shiftSiteN_coord]
    by_cases hi : i = κ
    · subst hi; simp [periodicLiftSite]
    · simp [periodicLiftSite, hi]
  simp only [rectangleHolonomyZ4, rectangleHolonomy, straightHolonomyZ4_periodicLiftConfig, h]

theorem continuous_trace_rectangleHolonomyZ4 (x : SiteZ4) (μ ν : Fin 4) (a b : ℕ) :
    Continuous fun ω : InfiniteGaugeConfig N => (rectangleHolonomyZ4 ω x μ ν a b).1.trace := by
  refine (continuous_subtype_val.comp (g := Subtype.val) (?_ : Continuous fun ω =>
    rectangleHolonomyZ4 ω x μ ν a b)).matrix_trace
  exact (((continuous_straightHolonomyZ4 μ a x).mul (continuous_straightHolonomyZ4 ν b _)).mul
    (continuous_straightHolonomyZ4 μ a _).inv).mul (continuous_straightHolonomyZ4 ν b x).inv

/-! ## Center elements far from the identity -/

private theorem norm_one_sub_stdAddChar [NeZero N] (m : ℕ) :
    ‖1 - (ZMod.stdAddChar (m : ZMod N) : ℂ)‖ = |2 * Real.sin (Real.pi * m / N)| := by
  have h := ZMod.stdAddChar_coe (N := N) m
  rw [Int.cast_natCast] at h
  rw [h, norm_sub_rev, show (2 * Real.pi * Complex.I * (m : ℤ) / N : ℂ) =
    Complex.I * ((2 * (Real.pi * m / N) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero, Real.norm_eq_abs]

private theorem exists_two_le_norm_one_sub [NeZero N] (hN : Even N) :
    ∃ k : ZMod N, 2 ≤ ‖1 - (ZMod.stdAddChar k : ℂ)‖ := by
  obtain ⟨m, rfl⟩ := hN
  have hm : (m : ℝ) ≠ 0 := fun h => NeZero.ne (m + m) (by simp [Nat.cast_eq_zero.mp h])
  refine ⟨(m : ℕ), ?_⟩
  rw [norm_one_sub_stdAddChar, show Real.pi * m / ((m + m : ℕ) : ℝ) = Real.pi / 2 by
    push_cast; field_simp; ring]
  simp

private theorem exists_sqrt_three_le_norm_one_sub [NeZero N] (hN : 2 ≤ N) :
    ∃ k : ZMod N, √3 ≤ ‖1 - (ZMod.stdAddChar k : ℂ)‖ := by
  rcases Nat.even_or_odd N with h | ⟨m, rfl⟩
  · obtain ⟨k, hk⟩ := exists_two_le_norm_one_sub h
    exact ⟨k, (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans hk⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  refine ⟨(m : ℕ), ?_⟩
  rw [norm_one_sub_stdAddChar]
  have hpi := Real.pi_pos
  have h1 : Real.pi / 3 ≤ Real.pi * m / ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h2 : Real.pi * m / ((2 * m + 1 : ℕ) : ℝ) ≤ Real.pi / 2 := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 h1
  rw [Real.sin_pi_div_three] at h
  exact le_trans (by linarith) (le_abs_self _)

/-! ## One layer -/

/-- The real trace pairing as a continuous functional of the second matrix. -/
private def tracePairing (K : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => (K * Y).trace.re
      map_add' := fun Y Z => by simp [mul_add]
      map_smul' := fun c Y => by simp }

private theorem norm_coe_sun_le (g : SUN N) : ‖g.1‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Subsingleton.elim g.1 0]
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact (CStarRing.norm_of_mem_unitary (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1).le

private theorem exists_dependsOn_map₂ {A B C : Type*} {f : InfiniteGaugeConfig N → A}
    {g : InfiniteGaugeConfig N → B} (φ : A → B → C) (hf : ∃ S : Finset LinkZ4, DependsOn f S)
    (hg : ∃ S : Finset LinkZ4, DependsOn g S) :
    ∃ S : Finset LinkZ4, DependsOn (fun ω => φ (f ω) (g ω)) S := by
  classical
  obtain ⟨S, hS⟩ := hf
  obtain ⟨T, hT⟩ := hg
  refine ⟨S ∪ T, fun ω η h => ?_⟩
  dsimp only
  rw [hS fun l hl => h l (by simp [Finset.mem_coe.mp hl]),
    hT fun l hl => h l (by simp [Finset.mem_coe.mp hl])]

/-- **One layer of the rectangle.** Let `f` be a link at height `lo + T` in direction `ν`. Inside
every trace which does not involve the links of the layer of `f` above the height `lo`, the
inverse of the link `f` may be replaced by a local function `G` of norm `O((6 tanh β) ^ T)`,
which does not depend on the other layers. -/
private theorem exists_layer_average [NeZero N] {β : ℝ} (hβ : 0 ≤ β)
    (hq : 6 * Real.tanh β ≤ 1) (k : ZMod N) {f : LinkZ4} {ν : Fin 4} {lo : ℤ} {T : ℕ}
    (hf : f.1 ν = lo + T) :
    ∃ G : InfiniteGaugeConfig N → Matrix (Fin N) (Fin N) ℂ, Continuous G ∧
      (∃ S : Finset LinkZ4, DependsOn G S) ∧
      (∀ ω, ‖1 - (ZMod.stdAddChar k : ℂ)‖ * ‖G ω‖ ≤ 2 * (6 * Real.tanh β) ^ T) ∧
      (∀ l : LinkZ4, l.2 = f.2 → l.1 f.2 ≠ f.1 f.2 →
        ∀ ω g, G (Function.update ω l g) = G ω) ∧
      ∀ P : Measure (InfiniteGaugeConfig N), IsSingleSiteGibbs (sunHaar N) (linkEnergy β) P →
        ∀ K : InfiniteGaugeConfig N → Matrix (Fin N) (Fin N) ℂ, Continuous K →
          (∃ S : Finset LinkZ4, DependsOn K S) →
          (∀ l : LinkZ4, l.2 = f.2 → l.1 f.2 = f.1 f.2 → lo < l.1 ν →
            ∀ ω g, K (Function.update ω l g) = K ω) →
          ∫ ω, (K ω * ((ω f)⁻¹ : SUN N).1).trace.re ∂P = ∫ ω, (K ω * G ω).trace.re ∂P := by
  classical
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.complete ℂ _
  set c := f.1 f.2
  have hH := finiteRangeInteraction_linkEnergy (N := N) hβ
  let F : InfiniteGaugeConfig N → Matrix (Fin N) (Fin N) ℂ := fun ω => ((ω f)⁻¹ : SUN N).1
  let D : LinkZ4 → ℕ := fun l => (l.1 ν - lo).toNat
  have hF : Continuous F := continuous_subtype_val.comp (continuous_apply f).inv
  have hS : DependsOn F ({f} : Finset LinkZ4) := fun ω η h => by
    simp only [F, h f (by simp)]
  have hosc : OscillationBound F fun l => if l = f then 2 else 0 := by
    intro l ω g
    by_cases hl : l = f
    · refine le_of_le_of_eq ?_ (ite_eq_left hl).symm
      exact (norm_sub_le _ _).trans
        ((add_le_add (norm_coe_sun_le _) (norm_coe_sun_le _)).trans (by norm_num))
    · simp [F, hl, Function.update_of_ne (Ne.symm hl)]
  obtain ⟨G, hG, S', d', hS', hd', hle⟩ := hH.exists_resampling (ν := sunHaar N)
    (V := linkLayer f.2 c) (m := 6) (fun _ => card_linkNeighbour_linkLayer_le)
    (by exact_mod_cast hq) (D := D)
    (fun l _ k _ => by
      have := abs_le.mp (abs_coord_linkNeighbour_sub_le l k ν)
      simp only [D]
      omega) hF hS hosc
  have hfV : f ∈ linkLayer f.2 c := ⟨rfl, rfl⟩
  have hDf : D f = T := by simp only [D]; omega
  rw [Finset.sum_filter (s := {f}), Finset.sum_singleton, ite_eq_left hfV, hDf, ite_eq_left rfl,
    mul_comm] at hle
  refine ⟨G, hG.continuous hH hF, hG.exists_dependsOn hH ⟨_, hS⟩, fun ω => ?_,
    fun l hl hlc => ?_, fun P hP K hK hKS hKu => ?_⟩
  · -- the center rotation of the layer multiplies `G` by a phase
    set z : ℂ := ZMod.stdAddChar k
    have hcoe (j : ZMod N) (g : SUN N) :
        (centerPhase N j * g).1 = (ZMod.stdAddChar j : ℂ) • g.1 ∧
          (g * centerPhase N j).1 = (ZMod.stdAddChar j : ℂ) • g.1 :=
      ⟨(Matrix.smul_mul _ _ _).trans (by rw [Matrix.one_mul]),
        (Matrix.mul_smul _ _ _).trans (by rw [Matrix.mul_one])⟩
    have hcomm (g : SUN N) : centerPhase N (-k) * g = g * centerPhase N (-k) :=
      Subtype.ext ((hcoe _ g).1.trans (hcoe _ g).2.symm)
    have hrot := hG.equivariant hH hF (θ := rotateLayer f.2 c (centerPhase N (-k)))
      (c := centerPhase N (-k)) (A := z • ContinuousLinearMap.id ℝ _)
      (fun l hl ω g => by
        funext j
        by_cases hj : j = l
        · subst hj; simp [rotateLayer, hl.1]
        · simp [rotateLayer, hj])
      (fun l hl ω => linkEnergy_rotateLayer β hcomm hl.1 ω)
      (fun ω => by
        simp only [F, rotateLayer, hfV, ite_true, mul_inv_rev, centerPhase_inv, neg_neg]
        exact (hcoe k _).2) ω
    have h := hd'.norm_sub_le_sum hS' (V := linkLayer f.2 c) (x := ω)
      (y := rotateLayer f.2 c (centerPhase N (-k)) ω) fun l hl => by simp [rotateLayer, hl]
    rw [hrot] at h
    calc
      ‖1 - z‖ * ‖G ω‖ = ‖G ω - z • G ω‖ := by rw [← norm_smul, sub_smul, one_smul]
      _ ≤ _ := h.trans (by simpa using hle)
  · refine hG.update_eq hH (fun i hi => ⟨?_, fun k hk => ?_⟩) fun ω g => ?_
    · rintro rfl
      exact hlc hi.1.2
    · have h := (linkNeighbour_parallel (l := i) (k := k) (by rw [hk, hl, hi.1.1])).2
      rw [hk, hi.1.1, hi.1.2] at h
      exact hlc h
    · have : f ≠ l := by rintro rfl; exact hlc rfl
      simp only [F, Function.update_of_ne this]
  · refine (hP.integral_resampling hH hG hF ⟨_, hS⟩ (Λ := fun ω => tracePairing (K ω))
      (fun G' hG' => Complex.continuous_re.comp (hK.matrix_mul hG').matrix_trace) ?_
      fun l hl ω g => ?_).symm
    · obtain ⟨S, hS⟩ := hKS
      exact ⟨S, fun ω η h => congrArg tracePairing (hS h)⟩
    · have hlo : 1 ≤ (l.1 ν - lo).toNat := hl.2
      exact congrArg tracePairing (hKu l hl.1.1 hl.1.2 (by omega) ω g)

/-! ## All layers -/

private theorem abs_integral_trace_mul_inv_straight_le [NeZero N] {β : ℝ} (hβ : 0 ≤ β)
    (hq : 6 * Real.tanh β ≤ 1) {P : Measure (InfiniteGaugeConfig N)} [IsProbabilityMeasure P]
    (hP : IsSingleSiteGibbs (sunHaar N) (linkEnergy β) P) {k : ZMod N} {δ : ℝ} (hδ : 0 < δ)
    (hk : δ ≤ ‖1 - (ZMod.stdAddChar k : ℂ)‖) {μ ν : Fin 4} (hμν : μ ≠ ν) {lo : ℤ} {T : ℕ}
    (n : ℕ) :
    ∀ (x : SiteZ4) (K : InfiniteGaugeConfig N → Matrix (Fin N) (Fin N) ℂ) (C : ℝ),
      x ν = lo + T → Continuous K → (∃ S : Finset LinkZ4, DependsOn K S) →
      (∀ ω, ‖K ω‖ ≤ C) →
      (∀ l : LinkZ4, l.2 = μ → x μ ≤ l.1 μ → lo < l.1 ν →
        ∀ ω g, K (Function.update ω l g) = K ω) →
      |∫ ω, (K ω * ((straightHolonomyZ4 ω μ n x)⁻¹ : SUN N).1).trace.re ∂P| ≤
        N * ((2 * (6 * Real.tanh β) ^ T / δ) ^ n * C) := by
  induction n with
  | zero =>
    intro x K C _ _ _ hC _
    have h := norm_integral_le_of_norm_le_const (μ := P) (C := N * C)
      (f := fun ω => (K ω * ((straightHolonomyZ4 ω μ 0 x)⁻¹ : SUN N).1).trace.re)
      (.of_forall fun ω => by
        rw [show ((straightHolonomyZ4 ω μ 0 x)⁻¹ : SUN N).1 = 1 by
          rw [straightHolonomyZ4, inv_one]; rfl, mul_one]
        exact (abs_re_trace_le_dim_mul_l2_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hC ω) (Nat.cast_nonneg _)))
    simpa using h
  | succ n ih =>
    intro x K C hx hK hKS hC hKu
    set y := shiftSiteZ4 x μ with hy
    have hyμ : y μ = x μ + 1 := by simp [hy, shiftSiteZ4]
    have hyν : y ν = x ν := Function.update_of_ne hμν.symm _ _
    obtain ⟨G, hG, hGS, hGn, hGu, hGi⟩ :=
      exists_layer_average hβ hq k (f := (x, μ)) hx
    let S : InfiniteGaugeConfig N → Matrix (Fin N) (Fin N) ℂ := fun ω =>
      ((straightHolonomyZ4 ω μ n y)⁻¹ : SUN N).1
    have hSc : Continuous S :=
      continuous_subtype_val.comp (continuous_straightHolonomyZ4 μ n y).inv
    have hSd : ∃ S' : Finset LinkZ4, DependsOn S S' := by
      obtain ⟨S', hS'⟩ := exists_dependsOn_straightHolonomyZ4 (G := SUN N) μ n y
      exact ⟨S', fun ω η h => congrArg (fun g : SUN N => (g⁻¹).1) (hS' h)⟩
    have hstep : ∫ ω, (K ω * ((straightHolonomyZ4 ω μ (n + 1) x)⁻¹ : SUN N).1).trace.re ∂P =
        ∫ ω, (G ω * K ω * S ω).trace.re ∂P := by
      calc
        _ = ∫ ω, (K ω * S ω * ((ω (x, μ))⁻¹ : SUN N).1).trace.re ∂P := by
          refine integral_congr_ae (.of_forall fun ω => ?_)
          change (K ω * ((ω (x, μ) * straightHolonomyZ4 ω μ n y)⁻¹ : SUN N).1).trace.re = _
          rw [mul_inv_rev]
          change (K ω * (S ω * ((ω (x, μ))⁻¹ : SUN N).1)).trace.re = _
          rw [← mul_assoc]
        _ = ∫ ω, (K ω * S ω * G ω).trace.re ∂P := by
          refine hGi P hP _ (hK.matrix_mul hSc) (exists_dependsOn_map₂ (· * ·) hKS hSd)
            fun l hl hlx hlo ω g => ?_
          simp only [S]
          rw [hKu l hl hlx.ge hlo, straightHolonomyZ4_update fun _ _ => by
            rw [hyμ, hlx]; exact lt_add_one _]
        _ = _ := by
          refine integral_congr_ae (.of_forall fun ω => ?_)
          dsimp only
          rw [Matrix.trace_mul_comm, mul_assoc]
    have hGle (ω : InfiniteGaugeConfig N) : ‖G ω‖ ≤ 2 * (6 * Real.tanh β) ^ T / δ := by
      rw [le_div_iff₀ hδ, mul_comm]
      exact (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans (hGn ω)
    rw [hstep, pow_succ, mul_assoc]
    refine ih y (fun ω => G ω * K ω) _ (hyν.trans hx) (hG.matrix_mul hK)
      (exists_dependsOn_map₂ (· * ·) hGS hKS) (fun ω => (norm_mul_le _ _).trans ?_)
      fun l hl hly hlo ω g => ?_
    · exact mul_le_mul (hGle ω) (hC ω) (norm_nonneg _) ((norm_nonneg _).trans (hGle ω))
    · rw [hGu l hl (by change l.1 μ ≠ x μ; omega), hKu l hl (by omega) hlo]

private theorem norm_integral_wilsonLoop_le_of_center [NeZero N] {β : ℝ} (hβ : 0 ≤ β)
    (hq : 6 * Real.tanh β ≤ 1) {P : Measure (InfiniteGaugeConfig N)} [IsProbabilityMeasure P]
    (hP : IsSingleSiteGibbs (sunHaar N) (linkEnergy β) P) {k : ZMod N} {δ : ℝ} (hδ : 0 < δ)
    (hk : δ ≤ ‖1 - (ZMod.stdAddChar k : ℂ)‖) (x : SiteZ4) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (R T : ℕ) :
    ‖∫ ω, (rectangleHolonomyZ4 ω x μ ν R T).1.trace / (N : ℂ) ∂P‖ ≤
      (2 * (6 * Real.tanh β) ^ T / δ) ^ R := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨c, hc, hnorm⟩ := Complex.exists_norm_eq_mul_self
    (∫ ω, (rectangleHolonomyZ4 ω x μ ν R T).1.trace ∂P)
  let A : InfiniteGaugeConfig N → SUN N := fun ω => (straightHolonomyZ4 ω ν T x)⁻¹ *
    straightHolonomyZ4 ω μ R x * straightHolonomyZ4 ω ν T (Function.update x μ (x μ + R))
  let K : InfiniteGaugeConfig N → Matrix (Fin N) (Fin N) ℂ := fun ω => c • (A ω).1
  have hAc : Continuous A := ((continuous_straightHolonomyZ4 ν T x).inv.mul
    (continuous_straightHolonomyZ4 μ R x)).mul (continuous_straightHolonomyZ4 ν T _)
  have hKc : Continuous K := (continuous_subtype_val.comp hAc).const_smul c
  have htrace (ω : InfiniteGaugeConfig N) : c * (rectangleHolonomyZ4 ω x μ ν R T).1.trace =
      (K ω * ((straightHolonomyZ4 ω μ R (Function.update x ν (x ν + T)))⁻¹ : SUN N).1).trace := by
    simp only [K, A, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    change (((straightHolonomyZ4 ω μ R x).1 * _ * _) * ((straightHolonomyZ4 ω ν T x)⁻¹).1).trace =
      ((((straightHolonomyZ4 ω ν T x)⁻¹).1 * _ * _) * _).trace
    rw [Matrix.trace_mul_comm]
    simp only [mul_assoc]
  have hbound := abs_integral_trace_mul_inv_straight_le hβ hq hP hδ hk hμν (lo := x ν) (T := T)
    R (Function.update x ν (x ν + T)) K 1 (by simp) hKc
    (by
      obtain ⟨S, hS⟩ := exists_dependsOn_map₂ (fun a b : SUN N => a * b)
        (exists_dependsOn_map₂ (fun a b : SUN N => a⁻¹ * b)
          (exists_dependsOn_straightHolonomyZ4 ν T x) (exists_dependsOn_straightHolonomyZ4 μ R x))
        (exists_dependsOn_straightHolonomyZ4 ν T (Function.update x μ (x μ + R)))
      exact ⟨S, fun ω η h => congrArg (fun g : SUN N => c • g.1) (hS h)⟩)
    (fun ω => by
      rw [norm_smul, hc, one_mul]
      exact norm_coe_sun_le _)
    (fun l hl _ hlo ω g => by
      have hne : l.2 ≠ ν := hl ▸ hμν
      simp only [K, A]
      rw [straightHolonomyZ4_update fun h => absurd h hne,
        straightHolonomyZ4_update fun h => absurd h hne,
        straightHolonomyZ4_update fun _ h => absurd (h ν hμν.symm) hlo.ne'])
  have hreal : ‖∫ ω, (rectangleHolonomyZ4 ω x μ ν R T).1.trace ∂P‖ =
      ∫ ω, (K ω * ((straightHolonomyZ4 ω μ R
        (Function.update x ν (x ν + T)))⁻¹ : SUN N).1).trace.re ∂P := by
    have h := congrArg Complex.re hnorm
    rw [Complex.ofReal_re, ← integral_const_mul] at h
    have hint : Integrable (fun ω => c * (rectangleHolonomyZ4 ω x μ ν R T).1.trace) P :=
      (continuous_const.mul (continuous_trace_rectangleHolonomyZ4 x μ ν R T))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [h, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (.of_forall fun ω => congrArg Complex.re (htrace ω))
  rw [integral_div, norm_div, Complex.norm_natCast, div_le_iff₀ hN, hreal]
  exact (le_abs_self _).trans (hbound.trans (by rw [mul_one, mul_comm]))

/-! ## The area law -/

/-- **Wilson area law at strong coupling.** Let `N ≥ 2`, `0 ≤ β` and `6 tanh β ≤ 1`. For every
probability law on `ℤ⁴` satisfying the single-link Wilson equations, the normalized Wilson loop
of an `R × T` rectangle is at most `(2 / √3 * (6 tanh β) ^ T) ^ R` in absolute value. -/
theorem norm_integral_wilsonLoop_le (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (hq : 6 * Real.tanh β ≤ 1) {P : Measure (InfiniteGaugeConfig N)} [IsProbabilityMeasure P]
    (hP : IsSingleSiteGibbs (sunHaar N) (linkEnergy β) P) (x : SiteZ4) {μ ν : Fin 4}
    (hμν : μ ≠ ν) (R T : ℕ) :
    ‖∫ ω, (rectangleHolonomyZ4 ω x μ ν R T).1.trace / (N : ℂ) ∂P‖ ≤
      (2 / √3 * (6 * Real.tanh β) ^ T) ^ R := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨k, hk⟩ := exists_sqrt_three_le_norm_one_sub hN
  rw [div_mul_eq_mul_div]
  exact norm_integral_wilsonLoop_le_of_center hβ hq hP (by positivity) hk x hμν R T

/-- For even rank the area law holds with constant one: the normalized Wilson loop of an
`R × T` rectangle is at most `(6 tanh β) ^ (R * T)` in absolute value. -/
theorem norm_integral_wilsonLoop_le_of_even [NeZero N] (hN : Even N) {β : ℝ} (hβ : 0 ≤ β)
    (hq : 6 * Real.tanh β ≤ 1) {P : Measure (InfiniteGaugeConfig N)} [IsProbabilityMeasure P]
    (hP : IsSingleSiteGibbs (sunHaar N) (linkEnergy β) P) (x : SiteZ4) {μ ν : Fin 4}
    (hμν : μ ≠ ν) (R T : ℕ) :
    ‖∫ ω, (rectangleHolonomyZ4 ω x μ ν R T).1.trace / (N : ℂ) ∂P‖ ≤
      (6 * Real.tanh β) ^ (R * T) := by
  obtain ⟨k, hk⟩ := exists_two_le_norm_one_sub hN
  have h := norm_integral_wilsonLoop_le_of_center hβ hq hP two_pos hk x hμν R T
  rwa [mul_div_cancel_left₀ _ two_ne_zero, ← pow_mul, mul_comm T R] at h

/-- **Lower bound on the string tension.** Let `N ≥ 2`, `0 < β` and `6 tanh β ≤ 1`. For every
`σ < -log (6 tanh β)`, rectangles of any width `R` and sufficiently large height `T` satisfy the
area law with string tension `σ`, uniformly in `R`, in the position and orientation of the
rectangle, and in the law. -/
theorem exists_forall_norm_integral_wilsonLoop_le_exp (hN : 2 ≤ N) {β σ : ℝ} (hβ : 0 < β)
    (hq : 6 * Real.tanh β ≤ 1) (hσ : σ < -Real.log (6 * Real.tanh β)) :
    ∃ T₀ : ℕ, ∀ (P : Measure (InfiniteGaugeConfig N)) [IsProbabilityMeasure P],
      IsSingleSiteGibbs (sunHaar N) (linkEnergy β) P →
      ∀ (x : SiteZ4) {μ ν : Fin 4}, μ ≠ ν → ∀ R T : ℕ, T₀ ≤ T →
        ‖∫ ω, (rectangleHolonomyZ4 ω x μ ν R T).1.trace / (N : ℂ) ∂P‖ ≤
          Real.exp (-σ * (R * T)) := by
  have hq0 : 0 < 6 * Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have := div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)
    linarith
  have hgap : 0 < -Real.log (6 * Real.tanh β) - σ := sub_pos.mpr hσ
  refine ⟨⌈Real.log (2 / √3) / (-Real.log (6 * Real.tanh β) - σ)⌉₊,
    fun P _ hP x μ ν hμν R T hT => ?_⟩
  refine (norm_integral_wilsonLoop_le hN hβ.le hq hP x hμν R T).trans ?_
  have hlog := (div_le_iff₀ hgap).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hT))
  have hle : 2 / √3 * (6 * Real.tanh β) ^ T ≤ Real.exp (-σ * T) := by
    rw [← Real.exp_log (by positivity : 0 < 2 / √3), ← Real.exp_log (pow_pos hq0 T),
      ← Real.exp_add, Real.exp_le_exp, Real.log_pow]
    linarith
  calc
    _ ≤ Real.exp (-σ * T) ^ R := pow_le_pow_left₀ (by positivity) hle R
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

/-- The area law for every weak limit of periodic Wilson laws, along any sequence of tori
growing in all four directions. No uniqueness of the limit is needed. -/
theorem norm_integral_wilsonLoop_le_of_tendsto (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (hq : 6 * Real.tanh β ≤ 1) {P : ProbabilityMeasure (InfiniteGaugeConfig N)}
    {L : ℕ → Fin 4 → ℕ} (hpos : ∀ k ν, NeZero (L k ν))
    (hL : ∀ ν, Tendsto (fun k => L k ν) atTop atTop)
    (hlim : Tendsto (fun k => @wilsonPeriodicProbMeasure N (L k) (hpos k) β) atTop (𝓝 P))
    (x : SiteZ4) {μ ν : Fin 4} (hμν : μ ≠ ν) (R T : ℕ) :
    ‖∫ ω, (rectangleHolonomyZ4 ω x μ ν R T).1.trace / (N : ℂ)
      ∂(P : Measure (InfiniteGaugeConfig N))‖ ≤
      (2 / √3 * (6 * Real.tanh β) ^ T) ^ R :=
  norm_integral_wilsonLoop_le hN hβ hq (isSingleSiteGibbs_of_tendsto hpos hL hlim) x hμν R T

/-- **The area law on large tori.** Fix a rectangle and `ε > 0`. Along every sequence of tori
growing in all four directions, the normalized Wilson loop under the periodic Wilson law is
eventually smaller than the bound of `norm_integral_wilsonLoop_le` plus `ε`. -/
theorem eventually_norm_wilsonExpectationC_loop_lt (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (hq : 6 * Real.tanh β ≤ 1) {L : ℕ → Fin 4 → ℕ} (hpos : ∀ k ν, NeZero (L k ν))
    (hL : ∀ ν, Tendsto (fun k => L k ν) atTop atTop) (x : SiteZ4) {μ ν : Fin 4}
    (hμν : μ ≠ ν) (R T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ‖@wilsonExpectationC N (L k) (hpos k) β fun U =>
        (rectangleHolonomy U (periodicLiftSite (L k) x) μ ν R T).1.trace / (N : ℂ)‖ <
      (2 / √3 * (6 * Real.tanh β) ^ T) ^ R + ε := by
  by_contra h
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨P, -, ψ, hψ, hlim⟩ := isCompact_univ.isSeqCompact fun k => Set.mem_univ
    (@wilsonPeriodicProbMeasure N (L (φ k)) (hpos (φ k)) β)
  have hle := norm_integral_wilsonLoop_le_of_tendsto hN hβ hq (fun k => hpos (φ (ψ k)))
    (fun κ => (hL κ).comp (hφ.comp hψ).tendsto_atTop) hlim x hμν R T
  have hW : Continuous fun ω : InfiniteGaugeConfig N =>
      (rectangleHolonomyZ4 ω x μ ν R T).1.trace / (N : ℂ) :=
    (continuous_trace_rectangleHolonomyZ4 x μ ν R T).div_const _
  have ht := ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim
    (BoundedContinuousFunction.mkOfCompact ⟨_, hW⟩)).norm
  have hge := ge_of_tendsto' ht (b := (2 / √3 * (6 * Real.tanh β) ^ T) ^ R + ε) fun k => by
    have := hpos (φ (ψ k))
    have hk := not_lt.mp (hbad (ψ k))
    simp only [← rectangleHolonomyZ4_periodicLiftConfig] at hk
    rwa [← integral_periodic_complex β hW] at hk
  exact absurd (hge.trans hle) (by linarith)

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
