module

public import TruthMines.NonGeometricConfigSplitting.WalkAndPairCriterion

/-!
# General-`h` Multi-Color One-Mark Seed and 3-Step Capped Neighbor Averaging

Generalizes the one-mark neighborhood-intersection seed and capped neighbor-averaging contraction
(Novotný, `arXiv:2612.29404`, §7) from rank-3 strongly regular graphs to **arbitrary-rank
homogeneous coherent configurations** (`HomogeneousCoherentConfig V C`) across arbitrary tuple
arity `h ≥ 2` and unbounded multi-color correlation `r_k = (max_{ℓ ∈ J} p^ℓ_{k, k}) / μ_k → ∞`:

1. **Valency-Weighted Multi-Color `(h - 1)`-Correlation (`multiColorWeightedCorr`)**:
   In rank `≥ 4`, distinct nondominant colors `b ∈ J` can have wildly different valencies `n_b` and
   different `k`-common-neighborhood overlaps `p^b_{k, k}` (as in the rank-4 bilinear forms scheme
   `H_p(3, 4)` on `3 × 4` matrices over `𝔽_p`, where `n_1 ~ p^6 ≪ p^{10} ~ d_2` while
   `p^1_{2, 2} ~ p^9 ≫ p^8 ~ μ_2`). Weighting each color `b ∈ J` by `(n_b / d_k) (p^b_{k, k} / μ_k)^{h - 1}`
   eliminates the naive `r_k^{h - 2} ν^2` variance blowup in the `h`-tuple seed (`one_mark_seed_h`),
   yielding bounded relative second moment `𝔼[s^2] ≤ U₀ ν^2`.
2. **Multi-Color `(h - 1)`-Weighted Walk Operator (`multiColorWeightedWalk`)**:
   Replaces `r^{h - 1} (P A P)_{x, y}` in capped neighbor averaging (`capped_averaging_step_h`) by
   `𝒦_h(x, y) = (1 / d_k^2) ∑_{z ∈ 𝔛_k(x)} ∑_{w ∈ 𝔛_k(y)} 1_{c(z, w) ∈ J} (p^{c(z, w)}_{k, k} / μ_k)^{h - 1}`.
   Under the full theorem hypotheses (`hDom`, `hBalK`, `hSep`, `hμk_lb`, `hWinLB`, `hWinUB`,
   `hPhi`, `hPR2`, and `hWalkOff`), the bounded-correlation regime `r_k < U^{40}`
   (`U = (A₀ + 2) * 2^h`) is routed directly to `coherentConfig_directed_overlap_splitting`, while
   in the complementary large-correlation branch `r_k ≥ U^{40}`, combining `p_k r_k^2 ≤ A₀` with
   `r_k ≥ U^{40}` yields `p_k r_k ≤ A₀ / U^{40}`, so the one-mark seed (`h` pins) followed by
   three capped averaging steps (`h - 1` pins each, totaling `h + 3(h - 1) = 4h - 3` pins per
   progress trial) contracts `Q_1 ≤ 2 / p_k` via
   `(p_k r_k)^3 / p_k = (p_k r_k^2)(p_k r_k) ≤ A₀^2 / U^{40} ≤ 1` to `O_{h, A₀}(1)` uniformly for
   every `h ≥ 2`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.NonGeometricConfigSplitting

open TruthMines.CliqueGeometrySplitting
open scoped BigOperators

/-- Explicit `O_{h, A₀}(log n)` individualization budget for general-`h` multi-color capped
neighbor-averaging splitting (`(((A₀ + 2) * 2^h) ^ 250) * (⌊log n⌋ + 1)`). -/
noncomputable def averagingPinBound (h A₀ n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else (((A₀ + 2) * (2 ^ h)) ^ 250) * (Nat.floor (Real.log (n : ℝ)) + 1)

/-- Maximum common `k`-neighbor count `Λ_k = max_{ℓ ∈ J} p^ℓ_{k, k}` across nondominant colors. -/
def nondomMaxOverlap {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (domColor k : C) : ℕ :=
  (cfg.nondomColors domColor).sup (fun ℓ => cfg.p ℓ k k)

/-- Valency-weighted multi-color `(h - 1)`-correlation
`Φ_h = ∑_{b ∈ J} (n_b / d_k) * (p^b_{k, k} / μ_k)^{h - 1}`. -/
noncomputable def multiColorWeightedCorr {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (domColor k : C) (h : ℕ) : ℝ :=
  ∑ b ∈ cfg.nondomColors domColor,
    ((cfg.valency b : ℝ) / (cfg.valency k : ℝ)) *
      (((cfg.p b k k : ℝ) / (cfg.p domColor k k : ℝ)) ^ (h - 1))

/-- Multi-color `(h - 1)`-weighted walk kernel
`𝒦_h(x, y) = (1 / d_k^2) ∑_{(z, w) ∈ 𝔛_k(x) × 𝔛_k(y), c(z, w) ∈ J} (p^{c(z, w)}_{k, k} / μ_k)^{h - 1}`. -/
noncomputable def multiColorWeightedWalk {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (domColor k : C) (h : ℕ) (x y : V) : ℝ :=
  (∑ p ∈ (cfg.fiber x k ×ˢ cfg.fiber y k).filter
      (fun p => cfg.color p.1 p.2 ∈ cfg.nondomColors domColor),
    (((cfg.p (cfg.color p.1 p.2) k k : ℝ) / (cfg.p domColor k k : ℝ)) ^ (h - 1))) /
    ((cfg.valency k : ℝ) ^ 2)

/-! ## Finite Probability Combinators (`finProbUniform`, `finProbProd`, `finProbReweightOn`) -/

section FinProbCombinators

/-- Uniform probability distribution on a nonempty finite type `α`. -/
private noncomputable def finProbUniform (α : Type*) [Fintype α] [Nonempty α] : FinProb α where
  prob _ := 1 / (Fintype.card α : ℝ)
  prob_nonneg _ := by
    have : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast (Fintype.card_pos (α := α))
    positivity
  sum_prob := by
    have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast (Fintype.card_pos (α := α))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hpos)

private lemma finProbUniform_expect {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    (finProbUniform α).expect g = (∑ a : α, g a) / (Fintype.card α : ℝ) := by
  dsimp [FinProb.expect, finProbUniform]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Independent product of two finite probability distributions. -/
private noncomputable def finProbProd {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) : FinProb (Ω₁ × Ω₂) where
  prob p := μ₁.prob p.1 * μ₂.prob p.2
  prob_nonneg p := mul_nonneg (μ₁.prob_nonneg p.1) (μ₂.prob_nonneg p.2)
  sum_prob := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : Ω₁, ∑ b : Ω₂, μ₁.prob a * μ₂.prob b = μ₁.prob a := by
      intro a
      rw [← Finset.mul_sum, μ₂.sum_prob, mul_one]
    simp_rw [h1]
    exact μ₁.sum_prob

private lemma finProbProd_expect {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (g : Ω₁ × Ω₂ → ℝ) :
    (finProbProd μ₁ μ₂).expect g =
      μ₁.expect (fun a => μ₂.expect (fun b => g (a, b))) := by
  dsimp [FinProb.expect, finProbProd]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

private lemma finProbProd_expect_mul {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (μ₁ : FinProb Ω₁) (μ₂ : FinProb Ω₂) (f₁ : Ω₁ → ℝ) (f₂ : Ω₂ → ℝ) :
    (finProbProd μ₁ μ₂).expect (fun p => f₁ p.1 * f₂ p.2) =
      μ₁.expect f₁ * μ₂.expect f₂ := by
  rw [finProbProd_expect]
  have h1 : ∀ a : Ω₁, μ₂.expect (fun b => f₁ a * f₂ b) = f₁ a * μ₂.expect f₂ :=
    fun a => μ₂.expect_const_mul (f₁ a) f₂
  simp_rw [h1]
  have h2 : (fun a : Ω₁ => f₁ a * μ₂.expect f₂) = fun a => μ₂.expect f₂ * f₁ a := by
    ext a; ring
  rw [h2, μ₁.expect_const_mul, mul_comm]

/-- Simultaneous conditioning onto `{ω : Ω // P ω}` and nonnegative reweighting by `w : Ω → ℝ`. -/
private noncomputable def finProbReweightOn {Ω : Type*} [Fintype Ω]
    (μ : FinProb Ω) (P : Ω → Prop) [DecidablePred P] (w : Ω → ℝ)
    (hw : ∀ ω : Ω, P ω → 0 ≤ w ω)
    (hpos : 0 < μ.expect (fun ω => if P ω then w ω else 0)) :
    FinProb { ω : Ω // P ω } where
  prob ω' := (μ.prob ω'.1 * w ω'.1) / μ.expect (fun ω => if P ω then w ω else 0)
  prob_nonneg ω' := div_nonneg (mul_nonneg (μ.prob_nonneg ω'.1) (hw ω'.1 ω'.2)) (le_of_lt hpos)
  sum_prob := by
    rw [← Finset.sum_div]
    have hSub : (∑ ω' : { ω : Ω // P ω }, μ.prob ω'.1 * w ω'.1) =
        μ.expect (fun ω => if P ω then w ω else 0) := by
      dsimp [FinProb.expect]
      rw [← Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp) (fun ω => μ.prob ω * w ω)]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P))]
      · refine Finset.sum_congr rfl fun ω hω => by
          have hP : P ω := (Finset.mem_filter.1 hω).2
          simp [hP]
      · intro ω _ hNot
        have hNP : ¬ P ω := fun h => hNot (Finset.mem_filter.2 ⟨Finset.mem_univ ω, h⟩)
        simp [hNP]
    rw [hSub]
    exact div_self (ne_of_gt hpos)

private lemma finProbReweightOn_expect_lift {Ω : Type*} [Fintype Ω]
    (μ : FinProb Ω) (P : Ω → Prop) [DecidablePred P] (w : Ω → ℝ)
    (hw : ∀ ω : Ω, P ω → 0 ≤ w ω)
    (hpos : 0 < μ.expect (fun ω => if P ω then w ω else 0))
    (g : Ω → ℝ) :
    (finProbReweightOn μ P w hw hpos).expect (fun ω' => g ω'.1) =
      μ.expect (fun ω => if P ω then w ω * g ω else 0) /
        μ.expect (fun ω => if P ω then w ω else 0) := by
  dsimp [FinProb.expect, finProbReweightOn]
  have hPull : ∀ ω' : { ω : Ω // P ω },
      μ.prob ω'.1 * w ω'.1 / (∑ x : Ω, μ.prob x * if P x then w x else 0) * g ω'.1 =
      (μ.prob ω'.1 * (w ω'.1 * g ω'.1)) / (∑ x : Ω, μ.prob x * if P x then w x else 0) :=
    fun _ => by ring
  simp_rw [hPull]
  rw [← Finset.sum_div]
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp) (fun ω => μ.prob ω * (w ω * g ω))]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P))]
  · refine Finset.sum_congr rfl fun ω hω => by
      have hP : P ω := (Finset.mem_filter.1 hω).2
      simp [hP]
  · intro ω _ hNot
    have hNP : ¬ P ω := fun h => hNot (Finset.mem_filter.2 ⟨Finset.mem_univ ω, h⟩)
    simp [hNP]

end FinProbCombinators

/-! ## Set Densities, Tuple-Fiber Intersections, and 4-Step Walk Diagonal Bound -/

section AveragingHelpers

universe u
variable {V : Type u} {C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

private lemma maxInOverlap_eq_max_dom_nondom [DecidableEq C] (cfg : HomogeneousCoherentConfig V C)
    {domColor : C} (hDomNe : domColor ≠ cfg.diagColor)
    {k : C} (hkSymm : cfg.transpose k = k) :
    maxInOverlap cfg k = max (cfg.p domColor k k) (nondomMaxOverlap cfg domColor k) := by
  have hDomMem : domColor ∈ (Finset.univ : Finset C).erase cfg.diagColor :=
    Finset.mem_erase.2 ⟨hDomNe, Finset.mem_univ domColor⟩
  have hIns : insert domColor (cfg.nondomColors domColor) =
      (Finset.univ : Finset C).erase cfg.diagColor := by
    dsimp [HomogeneousCoherentConfig.nondomColors]
    exact Finset.insert_erase hDomMem
  unfold maxInOverlap nondomMaxOverlap
  rw [← hIns, Finset.sup_insert, hkSymm]

/-- Normalized density `(f_S)_x = |V| / |S|` on a nonempty subset `S : Finset V` (`0` outside `S`). -/
private noncomputable def cfgSetDensity (S : Finset V) (x : V) : ℝ :=
  if x ∈ S then (Fintype.card V : ℝ) / (S.card : ℝ) else 0

private lemma isRandomCfgDensity_cfgSetDensity [LinearOrder C] {Ω : Type*}
    (cfg : HomogeneousCoherentConfig V C) (stepPins : Ω → List V) (S : Ω → Finset V)
    (hNe : ∀ ω : Ω, (S ω).Nonempty)
    (hVis : ∀ (ω : Ω) (pins : List V),
      IsVisible (cfgWlColor cfg.toEdgeConfig (pins ++ stepPins ω)) (S ω)) :
    IsRandomCfgDensity cfg stepPins (fun ω => cfgSetDensity (S ω)) where
  nonneg ω x := by
    unfold cfgSetDensity
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq ω := by
    unfold cfgSetDensity
    rw [← Finset.sum_filter]
    have hF : Finset.univ.filter (fun x => x ∈ S ω) = S ω := by ext x; simp
    rw [hF, Finset.sum_const, nsmul_eq_mul]
    have hPos : (0 : ℝ) < ((S ω).card : ℝ) := by exact_mod_cast (Finset.card_pos.2 (hNe ω))
    exact mul_div_cancel₀ _ (ne_of_gt hPos)
  visible ω pins u v huv := by
    unfold cfgSetDensity
    have hiff : u ∈ S ω ↔ v ∈ S ω := hVis ω pins u v huv
    by_cases hu : u ∈ S ω
    · have hv : v ∈ S ω := hiff.1 hu
      simp [hu, hv]
    · have hv : v ∉ S ω := fun h => hu (hiff.2 h)
      simp [hu, hv]

/-- Common `k`-neighborhood `{x : V | ∀ i : Fin m, x ∈ 𝔛_k(w i)}` of an `m`-tuple `w : Fin m → V`. -/
private def tupleFiberInter [DecidableEq C] (cfg : HomogeneousCoherentConfig V C) (k : C)
    {m : ℕ} (w : Fin m → V) : Finset V :=
  Finset.univ.filter (fun x : V => ∀ i : Fin m, x ∈ cfg.fiber (w i) k)

private lemma isVisible_tupleFiberInter [LinearOrder C] (cfg : HomogeneousCoherentConfig V C) (k : C)
    {m : ℕ} (w : Fin m → V) {pins : List V}
    (hSub : ∀ i : Fin m, w i ∈ pins) :
    IsVisible (cfgWlColor cfg.toEdgeConfig pins) (tupleFiberInter cfg k w) := by
  intro u v huv
  simp only [tupleFiberInter, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall_congr' fun i => isVisible_fiber_of_mem_pins cfg (hSub i) k u v huv

/-- Exact uniform probability `((F.card : ℝ) / |V|) ^ m` that all `m` coordinates of `w : Fin m → V`
fall into a target fiber/intersection `F : Finset V`. -/
private lemma uniform_tuple_mem_prob [Nonempty V] (m : ℕ) (F : Finset V) :
    (finProbUniform (Fin m → V)).expect
      (fun w : Fin m → V => if (∀ i : Fin m, w i ∈ F) then (1 : ℝ) else 0) =
    (((F.card : ℝ) / (Fintype.card V : ℝ)) ^ m) := by
  rw [finProbUniform_expect]
  rw [← Finset.sum_filter]
  have hEq : (Finset.univ : Finset (Fin m → V)).filter (fun w => ∀ i : Fin m, w i ∈ F) =
      Fintype.piFinset (fun _ : Fin m => F) := by
    ext w
    simp [Fintype.mem_piFinset]
  rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun]
  push_cast
  rw [div_pow]

private lemma color_eq_of_transpose_eq [DecidableEq C] (cfg : HomogeneousCoherentConfig V C) {k : C}
    (hkSymm : cfg.transpose k = k) {a b : V} (h : cfg.color a b = k) :
    cfg.color b a = k := by
  rw [cfg.color_symm a b, h, hkSymm]

/-- Symmetric fiber membership swap: when `transpose k = k`, `x ∈ tupleFiberInter cfg k w` iff
`∀ i, w i ∈ cfg.fiber x k`. -/
private lemma mem_tupleFiberInter_iff [DecidableEq C] (cfg : HomogeneousCoherentConfig V C) {k : C}
    (hkSymm : cfg.transpose k = k) {m : ℕ} (w : Fin m → V) (x : V) :
    x ∈ tupleFiberInter cfg k w ↔ ∀ i : Fin m, w i ∈ cfg.fiber x k := by
  simp only [tupleFiberInter, Finset.mem_filter, Finset.mem_univ, true_and,
    HomogeneousCoherentConfig.fiber]
  refine forall_congr' fun i => ?_
  exact ⟨fun h => color_eq_of_transpose_eq cfg hkSymm h,
         fun h => color_eq_of_transpose_eq cfg hkSymm h⟩

/-- Diagonal bound `𝒦_h(x, x) ≤ (9 / 8) * A₀^2` on the `(h - 1)`-weighted walk kernel whenever
`μ_k ≤ (9 / 8) * d_k * p_k`, `Φ_h ≤ A₀ * r_k`, and `p_k * r_k^2 ≤ A₀`. -/
private lemma multiColorWeightedWalk_diag_le [DecidableEq C] [Nonempty V]
    (cfg : HomogeneousCoherentConfig V C) {domColor k : C}
    (hkSymm : cfg.transpose k = k)
    (h : ℕ) {A₀ : ℕ} (hA₀ : 1 ≤ A₀)
    (hμk_pos : 1 ≤ cfg.p domColor k k)
    (hμk_ub : (cfg.p domColor k k : ℝ) ≤
      (9 : ℝ) / 8 * ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))))
    (hPhi : multiColorWeightedCorr cfg domColor k h ≤
      (A₀ : ℝ) * ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)))
    (hPR2 : ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
      (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) ≤ (A₀ : ℝ))
    (x : V) :
    multiColorWeightedWalk cfg domColor k h x x ≤ (9 : ℝ) / 8 * ((A₀ : ℝ) ^ 2) := by
  let J := cfg.nondomColors domColor
  let dk_nat := cfg.valency k
  let dk : ℝ := (dk_nat : ℝ)
  let n : ℝ := (Fintype.card V : ℝ)
  let pk : ℝ := dk / n
  let μk : ℝ := (cfg.p domColor k k : ℝ)
  let rk : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) / μk
  have hdk_pos : 0 < dk := by dsimp [dk, dk_nat]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfg.valency_pos k))
  have hμk_pos_R : 0 < μk := by dsimp [μk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hμk_pos)
  -- Partition `(cfg.fiber x k ×ˢ cfg.fiber x k).filter (c ∈ J)` by color `b ∈ J`.
  have hCountByColor : ∀ b ∈ J,
      ((cfg.fiber x k ×ˢ cfg.fiber x k).filter (fun p => cfg.color p.1 p.2 = b)).card =
      dk_nat * cfg.p k b k := by
    intro b _
    have hEach : ∀ z ∈ cfg.fiber x k,
        ((cfg.fiber x k).filter (fun w => cfg.color z w = b)).card = cfg.p k b k := by
      intro z hz
      have hzx : cfg.color z x = k :=
        color_eq_of_transpose_eq cfg hkSymm (Finset.mem_filter.1 hz).2
      have hEq : (cfg.fiber x k).filter (fun w => cfg.color z w = b) =
          Finset.univ.filter (fun w => cfg.color z w = b ∧ cfg.color w x = k) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, HomogeneousCoherentConfig.fiber]
        exact ⟨fun ⟨hxw, hzw⟩ => ⟨hzw, color_eq_of_transpose_eq cfg hkSymm hxw⟩,
               fun ⟨hzw, hwx⟩ => ⟨color_eq_of_transpose_eq cfg hkSymm hwx, hzw⟩⟩
      rw [hEq, cfg.coherent b k hzx]
    rw [Finset.card_filter, Finset.sum_product]
    have hInner : ∀ z ∈ cfg.fiber x k,
        (∑ w ∈ cfg.fiber x k, if cfg.color z w = b then 1 else 0) = cfg.p k b k := by
      intro z hz
      rw [← Finset.card_filter]
      exact hEach z hz
    rw [Finset.sum_congr rfl hInner, Finset.sum_const, cfg.card_fiber x k, smul_eq_mul]
  -- Also `dk_nat * cfg.p k b k = cfg.valency b * cfg.p b k k` by triple counting.
  have hOrient : ∀ b : C, dk_nat * cfg.p k b k = cfg.valency b * cfg.p b k k := by
    intro b
    let ind : V → V → V → ℕ := fun u z w =>
      if cfg.color u z = k ∧ cfg.color u w = k ∧ cfg.color z w = b then 1 else 0
    have h1 : (∑ u : V, ∑ z : V, ∑ w : V, ind u z w) =
        Fintype.card V * (dk_nat * cfg.p k b k) := by
      have hU : ∀ u : V, (∑ z : V, ∑ w : V, ind u z w) = dk_nat * cfg.p k b k := by
        intro u
        rw [← Finset.sum_subset (Finset.subset_univ (cfg.fiber u k))]
        · have hZ : ∀ z ∈ cfg.fiber u k, (∑ w : V, ind u z w) = cfg.p k b k := by
            intro z hz
            have hzu : cfg.color z u = k :=
              color_eq_of_transpose_eq cfg hkSymm (Finset.mem_filter.1 hz).2
            rw [← cfg.coherent b k hzu, Finset.card_filter]
            refine Finset.sum_congr rfl fun w _ => by
              dsimp [ind]
              have huz : cfg.color u z = k := (Finset.mem_filter.1 hz).2
              have hiff : cfg.color u w = k ↔ cfg.color w u = k :=
                ⟨color_eq_of_transpose_eq cfg hkSymm, color_eq_of_transpose_eq cfg hkSymm⟩
              by_cases hzw : cfg.color z w = b <;> simp [huz, hzw, hiff]
          rw [Finset.sum_congr rfl hZ, Finset.sum_const, cfg.card_fiber u k, smul_eq_mul]
        · intro z _ hzNot
          have hne : cfg.color u z ≠ k :=
            fun h => hzNot (Finset.mem_filter.2 ⟨Finset.mem_univ z, h⟩)
          dsimp [ind]; simp [hne]
      simp [hU]
    have h2 : (∑ u : V, ∑ z : V, ∑ w : V, ind u z w) =
        Fintype.card V * (cfg.valency b * cfg.p b k k) := by
      rw [Finset.sum_comm]
      have hZ : ∀ z : V, (∑ u : V, ∑ w : V, ind u z w) = cfg.valency b * cfg.p b k k := by
        intro z
        rw [Finset.sum_comm]
        rw [← Finset.sum_subset (Finset.subset_univ (cfg.fiber z b))]
        · have hW : ∀ w ∈ cfg.fiber z b, (∑ u : V, ind u z w) = cfg.p b k k := by
            intro w hw
            have hzw : cfg.color z w = b := (Finset.mem_filter.1 hw).2
            rw [← cfg.coherent k k hzw, Finset.card_filter]
            refine Finset.sum_congr rfl fun u _ => by
              dsimp [ind]
              have hiff1 : cfg.color u w = k ↔ cfg.color w u = k :=
                ⟨color_eq_of_transpose_eq cfg hkSymm, color_eq_of_transpose_eq cfg hkSymm⟩
              have hiff2 : cfg.color u z = k ↔ cfg.color z u = k :=
                ⟨color_eq_of_transpose_eq cfg hkSymm, color_eq_of_transpose_eq cfg hkSymm⟩
              simp [hzw, hiff1, hiff2, and_comm]
          rw [Finset.sum_congr rfl hW, Finset.sum_const, cfg.card_fiber z b, smul_eq_mul]
        · intro w _ hwNot
          have hne : cfg.color z w ≠ b :=
            fun h => hwNot (Finset.mem_filter.2 ⟨Finset.mem_univ w, h⟩)
          dsimp [ind]; simp [hne]
      simp [hZ]
    exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := V)) (h1.symm.trans h2)
  unfold multiColorWeightedWalk
  have hDecomp :
      (∑ p ∈ (cfg.fiber x k ×ˢ cfg.fiber x k).filter (fun p => cfg.color p.1 p.2 ∈ J),
        (((cfg.p (cfg.color p.1 p.2) k k : ℝ) / μk) ^ (h - 1))) =
      ∑ b ∈ J, ((cfg.valency b : ℝ) * (cfg.p b k k : ℝ)) *
        (((cfg.p b k k : ℝ) / μk) ^ (h - 1)) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (cfg.fiber x k ×ˢ cfg.fiber x k).filter (fun p => cfg.color p.1 p.2 ∈ J))
      (g := fun p : V × V => cfg.color p.1 p.2) (t := J)
      (fun p hp => (Finset.mem_filter.1 hp).2)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hEqF : ((cfg.fiber x k ×ˢ cfg.fiber x k).filter (fun p => cfg.color p.1 p.2 ∈ J)).filter
        (fun p => cfg.color p.1 p.2 = b) =
        (cfg.fiber x k ×ˢ cfg.fiber x k).filter (fun p => cfg.color p.1 p.2 = b) := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨hp, _⟩, he⟩ => ⟨hp, he⟩,
        fun ⟨hp, he⟩ => ⟨⟨hp, he.symm ▸ hb⟩, he⟩⟩
    rw [hEqF]
    have hConst : ∀ p ∈ (cfg.fiber x k ×ˢ cfg.fiber x k).filter (fun p => cfg.color p.1 p.2 = b),
        (((cfg.p (cfg.color p.1 p.2) k k : ℝ) / μk) ^ (h - 1)) =
        (((cfg.p b k k : ℝ) / μk) ^ (h - 1)) :=
      fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    rw [Finset.sum_congr rfl hConst, Finset.sum_const, hCountByColor b hb, hOrient b, nsmul_eq_mul]
    push_cast; ring
  change (∑ p ∈ (cfg.fiber x k ×ˢ cfg.fiber x k).filter (fun p => cfg.color p.1 p.2 ∈ J),
      (((cfg.p (cfg.color p.1 p.2) k k : ℝ) / μk) ^ (h - 1))) / (dk ^ 2) ≤ _
  rw [hDecomp]
  have hEachLe : ∀ b ∈ J,
      ((cfg.valency b : ℝ) * (cfg.p b k k : ℝ)) * (((cfg.p b k k : ℝ) / μk) ^ (h - 1)) ≤
      (dk * μk * rk) * (((cfg.valency b : ℝ) / dk) * (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) := by
    intro b hb
    have hSup : cfg.p b k k ≤ nondomMaxOverlap cfg domColor k :=
      Finset.le_sup (f := fun ℓ => cfg.p ℓ k k) hb
    have hpb_le : (cfg.p b k k : ℝ) ≤ μk * rk := by
      dsimp [rk]
      rw [mul_div_cancel₀ _ (ne_of_gt hμk_pos_R)]
      exact_mod_cast hSup
    have hFactor : (dk * μk * rk) *
        (((cfg.valency b : ℝ) / dk) * (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) =
        ((cfg.valency b : ℝ) * (μk * rk)) * (((cfg.p b k k : ℝ) / μk) ^ (h - 1)) := by
      field_simp [ne_of_gt hdk_pos]
    rw [hFactor]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpb_le (Nat.cast_nonneg _))
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)) _)
  have hSumLe : (∑ b ∈ J, ((cfg.valency b : ℝ) * (cfg.p b k k : ℝ)) *
      (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) ≤
      (dk * μk * rk) * multiColorWeightedCorr cfg domColor k h := by
    unfold multiColorWeightedCorr
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hEachLe
  have hrk_nn : 0 ≤ rk := div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)
  have hDivLe : ((∑ b ∈ J, ((cfg.valency b : ℝ) * (cfg.p b k k : ℝ)) *
      (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) / (dk ^ 2)) ≤
      (μk / dk) * rk * multiColorWeightedCorr cfg domColor k h := by
    rw [div_le_iff₀ (pow_pos hdk_pos 2)]
    have hEq : (μk / dk) * rk * multiColorWeightedCorr cfg domColor k h * (dk ^ 2) =
        (dk * μk * rk) * multiColorWeightedCorr cfg domColor k h := by
      field_simp [ne_of_gt hdk_pos]
    rw [hEq]
    exact hSumLe
  have hμ_div_dk : μk / dk ≤ (9 : ℝ) / 8 * pk := by
    rw [div_le_iff₀ hdk_pos]
    have : (9 : ℝ) / 8 * pk * dk = (9 : ℝ) / 8 * (dk * pk) := by ring
    rw [this]; exact hμk_ub
  have hPhi_nn : 0 ≤ multiColorWeightedCorr cfg domColor k h :=
    Finset.sum_nonneg fun b _ => mul_nonneg (by positivity)
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)) _)
  have hA₀_ge1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀
  calc
    (∑ b ∈ J, ((cfg.valency b : ℝ) * (cfg.p b k k : ℝ)) *
        (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) / (dk ^ 2)
      ≤ (μk / dk) * rk * multiColorWeightedCorr cfg domColor k h := hDivLe
    _ ≤ ((9 : ℝ) / 8 * pk) * rk * ((A₀ : ℝ) * rk) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hμ_div_dk hrk_nn) hPhi hPhi_nn ?_
        positivity
    _ = (9 : ℝ) / 8 * (A₀ : ℝ) * (pk * (rk ^ 2)) := by ring
    _ ≤ (9 : ℝ) / 8 * (A₀ : ℝ) * (A₀ : ℝ) :=
        mul_le_mul_of_nonneg_left hPR2 (by positivity)
    _ = (9 : ℝ) / 8 * ((A₀ : ℝ) ^ 2) := by ring

/-- Direct 4-step walk correlation bound `𝔼[(P_k^2 f)_x (P_k^2 f)_y] ≤ (8 * A₀^2) * κ` valid for
every `h ≥ 2` without requiring a uniform `(P_k A_J P_k)` bound. -/
private lemma fourth_walk_diag_expect_le {Ω : Type*} [Fintype Ω] [LinearOrder C] [Nonempty V]
    (μ : FinProb Ω)
    (cfg : HomogeneousCoherentConfig V C) {domColor k : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hkSymm : cfg.transpose k = k)
    {h A₀ : ℕ} (hh : 2 ≤ h) (hA₀ : 1 ≤ A₀)
    (hValSq : (Fintype.card V : ℝ) ≤ 2 * ((cfg.valency k : ℝ) ^ 2))
    (hBalK : cfg.nondomDeg domColor ≤ A₀ * cfg.valency k)
    (hμk_pos : 1 ≤ cfg.p domColor k k)
    (hμk_ub : (cfg.p domColor k k : ℝ) ≤
      (9 : ℝ) / 8 * ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))))
    (hPhi : multiColorWeightedCorr cfg domColor k h ≤
      (A₀ : ℝ) * ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)))
    (hPR2 : ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
      (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) ≤ (A₀ : ℝ))
    {stepPins : Ω → List V} {f : Ω → V → ℝ}
    (hf : IsRandomCfgDensity cfg stepPins f)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hMean : ∀ z : V, μ.expect (fun ω => f ω z) ≤ κ)
    (x y : V) :
    μ.expect (fun ω =>
      cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) x *
        cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) y) ≤
      (8 * ((A₀ : ℝ) ^ 2)) * κ := by
  let n : ℝ := (Fintype.card V : ℝ)
  let dk : ℝ := (cfg.valency k : ℝ)
  let pk : ℝ := dk / n
  let μk : ℝ := (cfg.p domColor k k : ℝ)
  let rk : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) / μk
  let J := cfg.nondomColors domColor
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_pos : 0 < dk := by dsimp [dk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfg.valency_pos k))
  have hμk_pos_R : 0 < μk := by dsimp [μk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hμk_pos)
  have hA₀_ge1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀
  let K2 : V → V → ℝ := fun a z =>
    (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) / (dk ^ 2)
  have hP2Eq : ∀ (g : V → ℝ) (a : V),
      cfgWalkAvg cfg k (cfgWalkAvg cfg k g) a = ∑ z : V, K2 a z * g z := by
    intro g a
    unfold cfgWalkAvg
    rw [Finset.sum_div]
    have h1 : ∀ u : V, (∑ z ∈ cfg.fiber u k, g z) / dk / dk =
        ∑ z : V, (if z ∈ cfg.fiber u k then g z / (dk ^ 2) else 0) := by
      intro u
      rw [div_div, ← sq, Finset.sum_div, ← Finset.sum_filter]
      have hF : Finset.univ.filter (fun z => z ∈ cfg.fiber u k) = cfg.fiber u k := by
        ext z; simp
      rw [hF]
    calc
      ∑ u ∈ cfg.fiber a k, (∑ z ∈ cfg.fiber u k, g z) / dk / dk
        = ∑ u ∈ cfg.fiber a k, ∑ z : V,
            (if z ∈ cfg.fiber u k then g z / (dk ^ 2) else 0) :=
          Finset.sum_congr rfl fun u _ => h1 u
      _ = ∑ z : V, ∑ u ∈ cfg.fiber a k,
            (if z ∈ cfg.fiber u k then g z / (dk ^ 2) else 0) := Finset.sum_comm
      _ = ∑ z : V, K2 a z * g z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_filter]
          have hEq : (cfg.fiber a k).filter (fun u => z ∈ cfg.fiber u k) =
              cfg.fiber a k ∩ cfg.fiber z k := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_inter, HomogeneousCoherentConfig.fiber,
              Finset.mem_univ, true_and]
            exact and_congr_right fun _ =>
              ⟨color_eq_of_transpose_eq cfg hkSymm, color_eq_of_transpose_eq cfg hkSymm⟩
          rw [hEq, Finset.sum_const, nsmul_eq_mul]
          dsimp [K2]; ring
  -- Bound `∑ z : V, (K2 a z)^2 ≤ (8 * A₀^2) / n` for every `a : V`.
  have hP4Diag : ∀ a : V, ∑ z : V, (K2 a z) ^ 2 ≤ (8 * ((A₀ : ℝ) ^ 2)) / n := by
    intro a
    have hK2Sq : ∀ z : V, (K2 a z) ^ 2 =
        ((((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) / (dk ^ 4) := by
      intro z; dsimp [K2]; rw [div_pow]; ring_nf
    simp_rw [hK2Sq, ← Finset.sum_div]
    -- Partition `V` into `{a}`, `cfg.fiber a domColor`, and `⋃ b ∈ J, cfg.fiber a b`.
    let S0 : Finset V := {a}
    let S1 : Finset V := cfg.fiber a domColor
    let SJ : Finset V := Finset.univ.filter (fun z => cfg.color a z ∈ J)
    have hPart : (Finset.univ : Finset V) = (S0 ∪ S1) ∪ SJ ∧
        Disjoint S0 S1 ∧ Disjoint (S0 ∪ S1) SJ := by
      refine ⟨?_, ?_, ?_⟩
      · ext z
        simp only [Finset.mem_univ, Finset.mem_union, S0, S1, SJ, Finset.mem_singleton,
          HomogeneousCoherentConfig.fiber, Finset.mem_filter, true_and, true_iff]
        by_cases hza : z = a
        · exact Or.inl (Or.inl hza)
        · by_cases hdom : cfg.color a z = domColor
          · exact Or.inl (Or.inr hdom)
          · have hnd : cfg.color a z ≠ cfg.diagColor :=
              fun h => hza ((cfg.color_diag_iff a z).1 h).symm
            exact Or.inr ((cfg.mem_nondomColors_iff domColor _).2 ⟨hdom, hnd⟩)
      · rw [Finset.disjoint_left]
        intro z hz0 hz1
        have hza : z = a := Finset.mem_singleton.1 hz0
        subst hza
        have hdom : cfg.color z z = domColor := (Finset.mem_filter.1 hz1).2
        rw [(cfg.color_diag_iff z z).2 rfl] at hdom
        exact hDomNe hdom.symm
      · rw [Finset.disjoint_left]
        intro z hz01 hzJ
        have hJ : cfg.color a z ∈ J := (Finset.mem_filter.1 hzJ).2
        rcases Finset.mem_union.1 hz01 with hz0 | hz1
        · have hza : z = a := Finset.mem_singleton.1 hz0
          subst hza
          rw [(cfg.color_diag_iff z z).2 rfl] at hJ
          exact cfg.diagColor_not_mem_nondomColors domColor hJ
        · exact ((cfg.mem_nondomColors_iff domColor _).1 hJ).1 (Finset.mem_filter.1 hz1).2
    have hSplitSum : (∑ z : V, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) =
        (∑ z ∈ S0, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) +
        (∑ z ∈ S1, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) +
        (∑ z ∈ SJ, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) := by
      conv_lhs => rw [hPart.1]
      rw [Finset.sum_union hPart.2.2, Finset.sum_union hPart.2.1]
    rw [hSplitSum]
    have hB0 : (∑ z ∈ S0, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) ≤
        2 * (dk ^ 4) / n := by
      dsimp [S0]
      rw [Finset.sum_singleton, Finset.inter_self, cfg.card_fiber a k]
      rw [le_div_iff₀ hn_pos]
      have : (dk ^ 2) * n ≤ (dk ^ 2) * (2 * (dk ^ 2)) :=
        mul_le_mul_of_nonneg_left hValSq (by positivity)
      linarith
    have hB1 : (∑ z ∈ S1, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) ≤
        2 * (dk ^ 4) / n := by
      have hEach : ∀ z ∈ S1, (cfg.fiber a k ∩ cfg.fiber z k).card = cfg.p domColor k k := by
        intro z hz
        have h := card_fiber_transpose_inter_eq cfg k a z
        rwa [hkSymm, (Finset.mem_filter.1 hz).2] at h
      have hR : ∀ z ∈ S1, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2 = μk ^ 2 :=
        fun z hz => by rw [hEach z hz]
      rw [Finset.sum_congr rfl hR, Finset.sum_const, cfg.card_fiber a domColor, nsmul_eq_mul]
      have hValDomLe : (cfg.valency domColor : ℝ) ≤ n := by
        have hEq := cfg.card_V_eq_one_add_dom_add_nondom hDomNe
        dsimp [n]; exact_mod_cast (show cfg.valency domColor ≤ Fintype.card V by omega)
      have hμSq : μk ^ 2 ≤ ((9 : ℝ) / 8) ^ 2 * ((dk ^ 4) / (n ^ 2)) := by
        have h1 : 0 ≤ μk := le_of_lt hμk_pos_R
        have h2 : μk ^ 2 ≤ ((9 : ℝ) / 8 * (dk * pk)) ^ 2 :=
          pow_le_pow_left₀ h1 hμk_ub 2
        have h3 : ((9 : ℝ) / 8 * (dk * pk)) ^ 2 = ((9 : ℝ) / 8) ^ 2 * ((dk ^ 4) / (n ^ 2)) := by
          dsimp [pk]; ring
        rwa [h3] at h2
      calc
        (cfg.valency domColor : ℝ) * (μk ^ 2)
          ≤ n * (((9 : ℝ) / 8) ^ 2 * ((dk ^ 4) / (n ^ 2))) :=
            mul_le_mul hValDomLe hμSq (by positivity) (le_of_lt hn_pos)
        _ = ((9 : ℝ) / 8) ^ 2 * ((dk ^ 4) / n) := by field_simp [ne_of_gt hn_pos]
        _ ≤ 2 * ((dk ^ 4) / n) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 2 * (dk ^ 4) / n := by ring
    have hBJ : (∑ z ∈ SJ, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) ≤
        4 * ((A₀ : ℝ) ^ 2) * (dk ^ 4) / n := by
      have hFib : (∑ z ∈ SJ, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) =
          ∑ b ∈ J, (cfg.valency b : ℝ) * ((cfg.p b k k : ℝ) ^ 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := SJ) (g := fun z : V => cfg.color a z) (t := J)
          (fun z hz => (Finset.mem_filter.1 hz).2)]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hEqF : SJ.filter (fun z => cfg.color a z = b) = cfg.fiber a b := by
          ext z
          simp only [SJ, Finset.mem_filter, Finset.mem_univ, true_and, HomogeneousCoherentConfig.fiber]
          exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨he.symm ▸ hb, he⟩⟩
        rw [hEqF]
        have hEach : ∀ z ∈ cfg.fiber a b,
            (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2 = (cfg.p b k k : ℝ) ^ 2 := by
          intro z hz
          have h1 := card_fiber_transpose_inter_eq cfg k a z
          rw [hkSymm, (Finset.mem_filter.1 hz).2] at h1
          rw [h1]
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, cfg.card_fiber a b, nsmul_eq_mul]
      rw [hFib]
      -- For every `b ∈ J`, `(p b k k)^2 ≤ μk^2 * (1 + rk * (p b k k / μk)^(h - 1))`.
      have hEachB : ∀ b ∈ J,
          (cfg.valency b : ℝ) * ((cfg.p b k k : ℝ) ^ 2) ≤
          (cfg.valency b : ℝ) * (μk ^ 2) +
            (dk * (μk ^ 2) * rk) *
              (((cfg.valency b : ℝ) / dk) * (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) := by
        intro b hb
        by_cases hle : (cfg.p b k k : ℝ) ≤ μk
        · have h1 : (cfg.p b k k : ℝ) ^ 2 ≤ μk ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
          have h2 : (cfg.valency b : ℝ) * ((cfg.p b k k : ℝ) ^ 2) ≤
              (cfg.valency b : ℝ) * (μk ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          have h3 : 0 ≤ (dk * (μk ^ 2) * rk) *
              (((cfg.valency b : ℝ) / dk) * (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) := by
            have hrk_nn : 0 ≤ rk := div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)
            positivity
          linarith
        · have hgt : μk < (cfg.p b k k : ℝ) := not_le.1 hle
          have hRatioGe1 : 1 ≤ (cfg.p b k k : ℝ) / μk := (le_div_iff₀ hμk_pos_R).2 (by linarith)
          have hPowGe : (cfg.p b k k : ℝ) / μk ≤ ((cfg.p b k k : ℝ) / μk) ^ (h - 1) := by
            have hm1 : 1 ≤ h - 1 := by omega
            simpa using pow_le_pow_right₀ hRatioGe1 hm1
          have hSup : (cfg.p b k k : ℝ) / μk ≤ rk := by
            dsimp [rk]
            exact div_le_div_of_nonneg_right
              (by exact_mod_cast (Finset.le_sup (f := fun ℓ => cfg.p ℓ k k) hb))
              (le_of_lt hμk_pos_R)
          have hSqRatio : ((cfg.p b k k : ℝ) / μk) ^ 2 ≤
              rk * (((cfg.p b k k : ℝ) / μk) ^ (h - 1)) := by
            calc
              ((cfg.p b k k : ℝ) / μk) ^ 2
                = ((cfg.p b k k : ℝ) / μk) * ((cfg.p b k k : ℝ) / μk) := sq _
              _ ≤ rk * (((cfg.p b k k : ℝ) / μk) ^ (h - 1)) :=
                  mul_le_mul hSup hPowGe (by positivity) (by positivity)
          have hMulμ : (cfg.p b k k : ℝ) ^ 2 ≤
              (μk ^ 2) * (rk * (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) := by
            have hEq : (μk ^ 2) * (((cfg.p b k k : ℝ) / μk) ^ 2) = (cfg.p b k k : ℝ) ^ 2 := by
              rw [div_pow, mul_div_cancel₀ _ (ne_of_gt (pow_pos hμk_pos_R 2))]
            rw [← hEq]
            exact mul_le_mul_of_nonneg_left hSqRatio (by positivity)
          have hTerm2 : (cfg.valency b : ℝ) * ((cfg.p b k k : ℝ) ^ 2) ≤
              (dk * (μk ^ 2) * rk) *
                (((cfg.valency b : ℝ) / dk) * (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) := by
            have hEq : (dk * (μk ^ 2) * rk) *
                (((cfg.valency b : ℝ) / dk) * (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) =
                (cfg.valency b : ℝ) * ((μk ^ 2) * (rk * (((cfg.p b k k : ℝ) / μk) ^ (h - 1)))) := by
              field_simp [ne_of_gt hdk_pos]
            rw [hEq]
            exact mul_le_mul_of_nonneg_left hMulμ (Nat.cast_nonneg _)
          have hTerm1_nn : 0 ≤ (cfg.valency b : ℝ) * (μk ^ 2) := by positivity
          linarith
      have hSumB : (∑ b ∈ J, (cfg.valency b : ℝ) * ((cfg.p b k k : ℝ) ^ 2)) ≤
          (cfg.nondomDeg domColor : ℝ) * (μk ^ 2) +
            (dk * (μk ^ 2) * rk) * multiColorWeightedCorr cfg domColor k h := by
        calc
          (∑ b ∈ J, (cfg.valency b : ℝ) * ((cfg.p b k k : ℝ) ^ 2))
            ≤ ∑ b ∈ J, ((cfg.valency b : ℝ) * (μk ^ 2) +
                (dk * (μk ^ 2) * rk) *
                  (((cfg.valency b : ℝ) / dk) * (((cfg.p b k k : ℝ) / μk) ^ (h - 1)))) :=
              Finset.sum_le_sum hEachB
          _ = (∑ b ∈ J, (cfg.valency b : ℝ)) * (μk ^ 2) +
              (dk * (μk ^ 2) * rk) * multiColorWeightedCorr cfg domColor k h := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
              rfl
          _ = (cfg.nondomDeg domColor : ℝ) * (μk ^ 2) +
              (dk * (μk ^ 2) * rk) * multiColorWeightedCorr cfg domColor k h := by
              unfold HomogeneousCoherentConfig.nondomDeg; push_cast; rfl
      have hBalR : (cfg.nondomDeg domColor : ℝ) ≤ (A₀ : ℝ) * dk := by dsimp [dk]; exact_mod_cast hBalK
      have hpk_le1 : pk ≤ 1 := by
        dsimp [pk]
        rw [div_le_one hn_pos]
        have hEq := cfg.card_V_eq_one_add_dom_add_nondom hDomNe
        have hdk_le : cfg.valency k ≤ Fintype.card V := by
          have : cfg.valency k = (cfg.fiber a k).card := (cfg.card_fiber a k).symm
          rw [this]
          exact Finset.card_le_card (Finset.subset_univ _)
        dsimp [dk, n]; exact_mod_cast hdk_le
      have hμSq : μk ^ 2 ≤ 2 * ((dk ^ 4) / (n ^ 2)) := by
        have h2 : μk ^ 2 ≤ ((9 : ℝ) / 8 * (dk * pk)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hμk_pos_R) hμk_ub 2
        have h3 : ((9 : ℝ) / 8 * (dk * pk)) ^ 2 = ((9 : ℝ) / 8) ^ 2 * ((dk ^ 4) / (n ^ 2)) := by
          dsimp [pk]; ring
        rw [h3] at h2
        have : (0 : ℝ) ≤ (dk ^ 4) / (n ^ 2) := by positivity
        nlinarith
      have hPart1 : (cfg.nondomDeg domColor : ℝ) * (μk ^ 2) ≤
          2 * (A₀ : ℝ) * (dk ^ 4) / n := by
        calc
          (cfg.nondomDeg domColor : ℝ) * (μk ^ 2)
            ≤ ((A₀ : ℝ) * dk) * (2 * ((dk ^ 4) / (n ^ 2))) :=
              mul_le_mul hBalR hμSq (by positivity) (by positivity)
          _ = (2 * (A₀ : ℝ) * (dk ^ 4) / n) * pk := by dsimp [pk]; field_simp [ne_of_gt hn_pos]
          _ ≤ (2 * (A₀ : ℝ) * (dk ^ 4) / n) * 1 :=
              mul_le_mul_of_nonneg_left hpk_le1 (by positivity)
          _ = 2 * (A₀ : ℝ) * (dk ^ 4) / n := mul_one _
      have hPart2 : (dk * (μk ^ 2) * rk) * multiColorWeightedCorr cfg domColor k h ≤
          2 * ((A₀ : ℝ) ^ 2) * (dk ^ 4) / n := by
        have hrk_nn : 0 ≤ rk := div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)
        have hPhi_nn : 0 ≤ multiColorWeightedCorr cfg domColor k h :=
          Finset.sum_nonneg fun b _ => mul_nonneg (by positivity)
            (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)) _)
        calc
          (dk * (μk ^ 2) * rk) * multiColorWeightedCorr cfg domColor k h
            ≤ (dk * (2 * ((dk ^ 4) / (n ^ 2))) * rk) * ((A₀ : ℝ) * rk) := by
              refine mul_le_mul ?_ hPhi hPhi_nn (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hμSq (le_of_lt hdk_pos)) hrk_nn
          _ = (2 * (A₀ : ℝ) * (dk ^ 4) / n) * (pk * (rk ^ 2)) := by
              dsimp [pk]; field_simp [ne_of_gt hn_pos]
          _ ≤ (2 * (A₀ : ℝ) * (dk ^ 4) / n) * (A₀ : ℝ) :=
              mul_le_mul_of_nonneg_left hPR2 (by positivity)
          _ = 2 * ((A₀ : ℝ) ^ 2) * (dk ^ 4) / n := by ring
      have hA_le_Asq : (A₀ : ℝ) ≤ (A₀ : ℝ) ^ 2 := by nlinarith
      have hA_term : 2 * (A₀ : ℝ) * (dk ^ 4) / n ≤ 2 * ((A₀ : ℝ) ^ 2) * (dk ^ 4) / n := by
        rw [div_le_div_iff_of_pos_right hn_pos]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hAdd : 2 * ((A₀ : ℝ) ^ 2) * (dk ^ 4) / n + 2 * ((A₀ : ℝ) ^ 2) * (dk ^ 4) / n =
          4 * ((A₀ : ℝ) ^ 2) * (dk ^ 4) / n := by ring
      linarith [hSumB, hPart1, hPart2, hA_term, hAdd]
    rw [div_le_div_iff₀ (pow_pos hdk_pos 4) hn_pos]
    have hSum3 :
        (∑ z ∈ S0, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) +
        (∑ z ∈ S1, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) +
        (∑ z ∈ SJ, (((cfg.fiber a k ∩ cfg.fiber z k).card : ℕ) : ℝ) ^ 2) ≤
        (4 + 4 * ((A₀ : ℝ) ^ 2)) * (dk ^ 4) / n := by
      have hEqR : 2 * (dk ^ 4) / n + 2 * (dk ^ 4) / n + 4 * ((A₀ : ℝ) ^ 2) * (dk ^ 4) / n =
          (4 + 4 * ((A₀ : ℝ) ^ 2)) * (dk ^ 4) / n := by ring
      linarith
    have hMulN := mul_le_mul_of_nonneg_right hSum3 (le_of_lt hn_pos)
    have hCancel : (4 + 4 * ((A₀ : ℝ) ^ 2)) * (dk ^ 4) / n * n =
        (4 + 4 * ((A₀ : ℝ) ^ 2)) * (dk ^ 4) := div_mul_cancel₀ _ (ne_of_gt hn_pos)
    rw [hCancel] at hMulN
    have h4_le : 4 + 4 * ((A₀ : ℝ) ^ 2) ≤ 8 * ((A₀ : ℝ) ^ 2) := by nlinarith
    exact hMulN.trans (mul_le_mul_of_nonneg_right h4_le (by positivity))
  -- Cauchy-Schwarz `(P_k^2 f)_a^2 ≤ n * ∑ z, (K2 a z)^2 * f_z`, then AM-GM on `(x, y)`.
  have hCS_each : ∀ (ω : Ω) (a : V),
      (cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) a) ^ 2 ≤
        n * ∑ z : V, (K2 a z) ^ 2 * f ω z := by
    intro ω a
    rw [hP2Eq (f ω) a]
    have hRewrite : ∀ z : V, K2 a z * f ω z =
        (K2 a z * Real.sqrt (f ω z)) * Real.sqrt (f ω z) := by
      intro z
      rw [mul_assoc, Real.mul_self_sqrt (hf.nonneg ω z)]
    simp_rw [hRewrite]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun z => K2 a z * Real.sqrt (f ω z)) (fun z => Real.sqrt (f ω z))
    have hSq1 : ∀ z : V, (K2 a z * Real.sqrt (f ω z)) ^ 2 = (K2 a z) ^ 2 * f ω z := by
      intro z; rw [mul_pow, Real.sq_sqrt (hf.nonneg ω z)]
    have hSq2 : ∀ z : V, (Real.sqrt (f ω z)) ^ 2 = f ω z :=
      fun z => Real.sq_sqrt (hf.nonneg ω z)
    simp_rw [hSq1, hSq2] at hCS
    rw [hf.sum_eq ω, mul_comm _ n] at hCS
    exact hCS
  have hExpSq : ∀ a : V,
      μ.expect (fun ω => (cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) a) ^ 2) ≤
        (8 * ((A₀ : ℝ) ^ 2)) * κ := by
    intro a
    calc
      μ.expect (fun ω => (cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) a) ^ 2)
        ≤ μ.expect (fun ω => n * ∑ z : V, (K2 a z) ^ 2 * f ω z) :=
          μ.expect_mono fun ω => hCS_each ω a
      _ = n * ∑ z : V, (K2 a z) ^ 2 * μ.expect (fun ω => f ω z) := by
          rw [μ.expect_const_mul, μ.expect_sum]
          refine congrArg (n * ·) (Finset.sum_congr rfl fun z _ => μ.expect_const_mul _ _)
      _ ≤ n * ∑ z : V, (K2 a z) ^ 2 * κ := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hn_pos)
          exact Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (hMean z) (sq_nonneg _)
      _ = n * ((∑ z : V, (K2 a z) ^ 2) * κ) := by rw [← Finset.sum_mul]
      _ ≤ n * (((8 * ((A₀ : ℝ) ^ 2)) / n) * κ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hP4Diag a) hκ) (le_of_lt hn_pos)
      _ = (8 * ((A₀ : ℝ) ^ 2)) * κ := by field_simp [ne_of_gt hn_pos]
  have hAMGM : ∀ ω : Ω,
      cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) x *
        cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) y ≤
      ((cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) x) ^ 2 +
        (cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) y) ^ 2) / 2 :=
    fun ω => by nlinarith [sq_nonneg (cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) x -
      cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) y)]
  calc
    μ.expect (fun ω =>
        cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) x *
          cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) y)
      ≤ μ.expect (fun ω =>
          ((cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) x) ^ 2 +
            (cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) y) ^ 2) / 2) :=
        μ.expect_mono hAMGM
    _ = (1 / 2) *
        (μ.expect (fun ω => (cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) x) ^ 2) +
          μ.expect (fun ω => (cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) y) ^ 2)) := by
        have h1 : (fun ω : Ω =>
            ((cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) x) ^ 2 +
              (cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) y) ^ 2) / 2) =
          fun ω => (1 / 2) *
            ((cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) x) ^ 2 +
              (cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) y) ^ 2) := by ext ω; ring
        rw [h1, μ.expect_const_mul, μ.expect_add]
    _ ≤ (1 / 2) * ((8 * ((A₀ : ℝ) ^ 2)) * κ + (8 * ((A₀ : ℝ) ^ 2)) * κ) := by
        linarith [hExpSq x, hExpSq y]
    _ = (8 * ((A₀ : ℝ) ^ 2)) * κ := by ring

/-- Triple-count symmetry `n_k * p^k_{b, k} = n_b * p^b_{k, k}` for symmetric `k`. -/
private lemma valency_mul_p_symm_eq [DecidableEq C] [Nonempty V]
    (cfg : HomogeneousCoherentConfig V C) {k : C} (hkSymm : cfg.transpose k = k) (b : C) :
    cfg.valency k * cfg.p k b k = cfg.valency b * cfg.p b k k := by
  let ind : V → V → V → ℕ := fun u z w =>
    if cfg.color u z = k ∧ cfg.color u w = k ∧ cfg.color z w = b then 1 else 0
  have h1 : (∑ u : V, ∑ z : V, ∑ w : V, ind u z w) =
      Fintype.card V * (cfg.valency k * cfg.p k b k) := by
    have hU : ∀ u : V, (∑ z : V, ∑ w : V, ind u z w) = cfg.valency k * cfg.p k b k := by
      intro u
      rw [← Finset.sum_subset (Finset.subset_univ (cfg.fiber u k))]
      · have hZ : ∀ z ∈ cfg.fiber u k, (∑ w : V, ind u z w) = cfg.p k b k := by
          intro z hz
          have hzu : cfg.color z u = k :=
            color_eq_of_transpose_eq cfg hkSymm (Finset.mem_filter.1 hz).2
          rw [← cfg.coherent b k hzu, Finset.card_filter]
          refine Finset.sum_congr rfl fun w _ => by
            dsimp [ind]
            have huz : cfg.color u z = k := (Finset.mem_filter.1 hz).2
            have hiff : cfg.color u w = k ↔ cfg.color w u = k :=
              ⟨color_eq_of_transpose_eq cfg hkSymm, color_eq_of_transpose_eq cfg hkSymm⟩
            by_cases hzw : cfg.color z w = b <;> simp [huz, hzw, hiff]
        rw [Finset.sum_congr rfl hZ, Finset.sum_const, cfg.card_fiber u k, smul_eq_mul]
      · intro z _ hzNot
        have hne : cfg.color u z ≠ k :=
          fun h => hzNot (Finset.mem_filter.2 ⟨Finset.mem_univ z, h⟩)
        dsimp [ind]; simp [hne]
    simp [hU]
  have h2 : (∑ u : V, ∑ z : V, ∑ w : V, ind u z w) =
      Fintype.card V * (cfg.valency b * cfg.p b k k) := by
    rw [Finset.sum_comm]
    have hZ : ∀ z : V, (∑ u : V, ∑ w : V, ind u z w) = cfg.valency b * cfg.p b k k := by
      intro z
      rw [Finset.sum_comm]
      rw [← Finset.sum_subset (Finset.subset_univ (cfg.fiber z b))]
      · have hW : ∀ w ∈ cfg.fiber z b, (∑ u : V, ind u z w) = cfg.p b k k := by
          intro w hw
          have hzw : cfg.color z w = b := (Finset.mem_filter.1 hw).2
          rw [← cfg.coherent k k hzw, Finset.card_filter]
          refine Finset.sum_congr rfl fun u _ => by
            dsimp [ind]
            have hiff1 : cfg.color u w = k ↔ cfg.color w u = k :=
              ⟨color_eq_of_transpose_eq cfg hkSymm, color_eq_of_transpose_eq cfg hkSymm⟩
            have hiff2 : cfg.color u z = k ↔ cfg.color z u = k :=
              ⟨color_eq_of_transpose_eq cfg hkSymm, color_eq_of_transpose_eq cfg hkSymm⟩
            simp [hzw, hiff1, hiff2, and_comm]
        rw [Finset.sum_congr rfl hW, Finset.sum_const, cfg.card_fiber z b, smul_eq_mul]
      · intro w _ hwNot
        have hne : cfg.color z w ≠ b :=
          fun h => hwNot (Finset.mem_filter.2 ⟨Finset.mem_univ w, h⟩)
        dsimp [ind]; simp [hne]
    simp [hZ]
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := V)) (h1.symm.trans h2)

/-- Pre-conditioning `h`-tuple seed distribution `μ₀` on `(u₁, u₂) ∈ R_{ℓ_*}` and
`w : Fin (h - 2) → V`, establishing exact first moment `ν`, vertex symmetry `ν / |V|`, and
valency-weighted second moment `𝔼[|S₀|^2] ≤ U₀ * ν^2`. -/
private lemma seed_moments_h [LinearOrder C] [Nonempty V]
    (cfg : HomogeneousCoherentConfig V C) {domColor k : C}
    (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    {h A₀ : ℕ} (hh : 2 ≤ h) (hA₀ : 1 ≤ A₀)
    (hμk_pos : 1 ≤ cfg.p domColor k k)
    (hμk_lb : (7 : ℝ) / 8 * ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))) ≤
      (cfg.p domColor k k : ℝ))
    (hμk_ub : (cfg.p domColor k k : ℝ) ≤
      (9 : ℝ) / 8 * ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))))
    (hWinLB : 1 / (A₀ : ℝ) ≤
      (Fintype.card V : ℝ) * (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) ^ h))
    (hPhi : multiColorWeightedCorr cfg domColor k h ≤
      (A₀ : ℝ) * ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)))
    (hrk_large : 16 * (((A₀ + 2) * (2 ^ h) : ℕ) : ℝ) * (A₀ : ℝ) ≤
      (nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) :
    let n : ℝ := (Fintype.card V : ℝ)
    let dk : ℝ := (cfg.valency k : ℝ)
    let pk : ℝ := dk / n
    let ν : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) * (pk ^ (h - 2))
    let U₀ : ℝ := (((A₀ + 2) * (2 ^ h) : ℕ) : ℝ)
    ∃ (Ω₀ : Type u) (_ : Fintype Ω₀) (μ₀ : FinProb Ω₀)
      (stepPins₀ : Ω₀ → List V) (S₀ : Ω₀ → Finset V),
      16 ≤ ν ∧
      (∀ ω : Ω₀, (stepPins₀ ω).length ≤ h) ∧
      (∀ (ω : Ω₀) (pins : List V),
        IsVisible (cfgWlColor cfg.toEdgeConfig (pins ++ stepPins₀ ω)) (S₀ ω)) ∧
      μ₀.expect (fun ω => ((S₀ ω).card : ℝ)) = ν ∧
      (∀ x : V, μ₀.expect (fun ω => if x ∈ S₀ ω then (1 : ℝ) else 0) = ν / n) ∧
      μ₀.expect (fun ω => (((S₀ ω).card : ℝ) ^ 2)) ≤ U₀ * (ν ^ 2) := by
  intro n dk pk ν U₀
  let J := cfg.nondomColors domColor
  let μk : ℝ := (cfg.p domColor k k : ℝ)
  let rk : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) / μk
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_pos : 0 < dk := by dsimp [dk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfg.valency_pos k))
  have hμk_pos_R : 0 < μk := by dsimp [μk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hμk_pos)
  have hA₀_ge1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀
  have hU₀_ge12 : (12 : ℝ) ≤ U₀ := by
    dsimp [U₀]
    have h1 : 3 ≤ A₀ + 2 := by omega
    have h2 : 4 ≤ 2 ^ h := by
      have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
      omega
    exact_mod_cast (Nat.mul_le_mul h1 h2)
  have hrk_pos : 0 < rk := lt_of_lt_of_le (by positivity) hrk_large
  rcases Finset.exists_mem_eq_sup J ⟨k, hk⟩ (fun ℓ => cfg.p ℓ k k) with ⟨ℓstar, _hℓstarJ, hSupEq⟩
  change nondomMaxOverlap cfg domColor k = cfg.p ℓstar k k at hSupEq
  let Λk_nat := nondomMaxOverlap cfg domColor k
  let Λk : ℝ := (Λk_nat : ℝ)
  have hΛk_eq_μrk : Λk = μk * rk := by
    dsimp [rk, Λk]; rw [mul_div_cancel₀ _ (ne_of_gt hμk_pos_R)]
  let PairSet := (Finset.univ ×ˢ (Finset.univ : Finset V)).filter
    (fun p => cfg.color p.1 p.2 = ℓstar)
  have hCardPairSet : PairSet.card = Fintype.card V * cfg.valency ℓstar := by
    rw [Finset.card_filter, Finset.sum_product]
    have hEach : ∀ a : V, (∑ b : V, if cfg.color a b = ℓstar then 1 else 0) = cfg.valency ℓstar := by
      intro a; rw [← Finset.card_filter]; exact cfg.card_fiber a ℓstar
    simp [hEach]
  have hPairPos : 0 < PairSet.card := by
    rw [hCardPairSet]
    exact Nat.mul_pos (Fintype.card_pos (α := V))
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfg.valency_pos ℓstar))
  rcases Finset.card_pos.1 hPairPos with ⟨p₀, hp₀⟩
  let PairSub := { p : V × V // cfg.color p.1 p.2 = ℓstar }
  have hPairNe : Nonempty PairSub := ⟨⟨p₀, (Finset.mem_filter.1 hp₀).2⟩⟩
  let Ω₀ := PairSub × (Fin (h - 2) → V)
  let μ_pair := @finProbUniform PairSub _ hPairNe
  let μ_tup := finProbUniform (Fin (h - 2) → V)
  let μ₀ : FinProb Ω₀ := finProbProd μ_pair μ_tup
  let S₀ : Ω₀ → Finset V := fun ω =>
    (cfg.fiber ω.1.val.1 k ∩ cfg.fiber ω.1.val.2 k) ∩ tupleFiberInter cfg k ω.2
  let stepPins₀ : Ω₀ → List V := fun ω => [ω.1.val.1, ω.1.val.2] ++ List.ofFn ω.2
  have hν_lb_rk : (7 : ℝ) / 8 * rk * (n * (pk ^ h)) ≤ ν := by
    have hPowSplit : n * (pk ^ h) = (dk * pk) * (pk ^ (h - 2)) := by
      have hhEq : h = (h - 2) + 2 := by omega
      conv_lhs => rw [hhEq, pow_add, sq]
      dsimp [pk]; field_simp [ne_of_gt hn_pos]
    rw [hPowSplit]
    change (7 : ℝ) / 8 * rk * ((dk * pk) * (pk ^ (h - 2))) ≤ Λk * (pk ^ (h - 2))
    rw [hΛk_eq_μrk]
    have h1 : (7 : ℝ) / 8 * rk * ((dk * pk) * (pk ^ (h - 2))) =
        (((7 : ℝ) / 8 * (dk * pk)) * rk) * (pk ^ (h - 2)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hμk_lb (le_of_lt hrk_pos)) (by positivity)
  have hν_ge16 : 16 ≤ ν := by
    have h1 : (7 : ℝ) / 8 * (16 * U₀ * (A₀ : ℝ)) * (1 / (A₀ : ℝ)) ≤
        (7 : ℝ) / 8 * rk * (n * (pk ^ h)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrk_large (by norm_num))
        hWinLB (by positivity) (by positivity)
    have hne : (A₀ : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hA₀_ge1)
    have h2 : (7 : ℝ) / 8 * (16 * U₀ * (A₀ : ℝ)) * (1 / (A₀ : ℝ)) = 14 * U₀ := by
      calc
        (7 : ℝ) / 8 * (16 * U₀ * (A₀ : ℝ)) * (1 / (A₀ : ℝ))
          = 14 * U₀ * ((A₀ : ℝ) * (1 / (A₀ : ℝ))) := by ring
        _ = 14 * U₀ * 1 := by rw [mul_one_div_cancel hne]
        _ = 14 * U₀ := mul_one _
    rw [h2] at h1
    linarith only [hU₀_ge12, h1, hν_lb_rk]
  have hBaseCard : ∀ p : PairSub,
      (cfg.fiber p.val.1 k ∩ cfg.fiber p.val.2 k).card = Λk_nat := by
    intro p
    have h1 := card_fiber_transpose_inter_eq cfg k p.val.1 p.val.2
    rw [hkSymm, p.property, ← hSupEq] at h1
    exact h1
  have hFirstCond : ∀ p : PairSub,
      μ_tup.expect (fun w => ((S₀ (p, w)).card : ℝ)) = ν := by
    intro p
    let X := cfg.fiber p.val.1 k ∩ cfg.fiber p.val.2 k
    have hCardSum : ∀ w : Fin (h - 2) → V,
        ((S₀ (p, w)).card : ℝ) =
          ∑ z ∈ X, (if z ∈ tupleFiberInter cfg k w then (1 : ℝ) else 0) := by
      intro w
      dsimp [S₀, X]
      rw [← Finset.sum_filter]
      have hEq : X.filter (fun z => z ∈ tupleFiberInter cfg k w) =
          X ∩ tupleFiberInter cfg k w := by ext z; simp
      rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hCardSum]
    rw [μ_tup.expect_sum]
    have hEachZ : ∀ z ∈ X,
        μ_tup.expect (fun w => if z ∈ tupleFiberInter cfg k w then (1 : ℝ) else 0) =
        pk ^ (h - 2) := by
      intro z _
      have hIff : (fun w : Fin (h - 2) → V =>
          if z ∈ tupleFiberInter cfg k w then (1 : ℝ) else 0) =
          (fun w => if (∀ i : Fin (h - 2), w i ∈ cfg.fiber z k) then (1 : ℝ) else 0) := by
        ext w; simp [mem_tupleFiberInter_iff cfg hkSymm w z]
      rw [hIff, uniform_tuple_mem_prob (h - 2) (cfg.fiber z k), cfg.card_fiber z k]
    rw [Finset.sum_congr rfl hEachZ, Finset.sum_const, hBaseCard p, nsmul_eq_mul]
  have hFirst : μ₀.expect (fun ω => ((S₀ ω).card : ℝ)) = ν := by
    dsimp [μ₀]
    rw [finProbProd_expect]
    simp_rw [hFirstCond]
    exact μ_pair.expect_const ν
  have hVertexProb : ∀ x : V,
      μ₀.expect (fun ω => if x ∈ S₀ ω then (1 : ℝ) else 0) = ν / n := by
    have hFactor : ∀ x : V,
        μ₀.expect (fun ω => if x ∈ S₀ ω then (1 : ℝ) else 0) =
        μ_pair.expect (fun p =>
          if x ∈ cfg.fiber p.val.1 k ∩ cfg.fiber p.val.2 k then (1 : ℝ) else 0) *
          (pk ^ (h - 2)) := by
      intro x
      let fA : PairSub → ℝ := fun p =>
        if x ∈ cfg.fiber p.val.1 k ∩ cfg.fiber p.val.2 k then (1 : ℝ) else 0
      let fB : (Fin (h - 2) → V) → ℝ := fun w =>
        if x ∈ tupleFiberInter cfg k w then (1 : ℝ) else 0
      have hSplit : (fun ω : Ω₀ => if x ∈ S₀ ω then (1 : ℝ) else 0) =
          fun ω => fA ω.1 * fB ω.2 := by
        ext ω
        dsimp [fA, fB]
        have hMemS : x ∈ S₀ ω ↔
            x ∈ cfg.fiber ω.1.val.1 k ∩ cfg.fiber ω.1.val.2 k ∧ x ∈ tupleFiberInter cfg k ω.2 :=
          Finset.mem_inter
        by_cases h1 : x ∈ cfg.fiber ω.1.val.1 k ∩ cfg.fiber ω.1.val.2 k <;>
          by_cases h2 : x ∈ tupleFiberInter cfg k ω.2 <;>
          simp only [hMemS, h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
      rw [hSplit]
      dsimp [μ₀]
      rw [finProbProd_expect_mul]
      congr 1
      have hIff : fB =
          (fun w : Fin (h - 2) → V =>
            if (∀ i : Fin (h - 2), w i ∈ cfg.fiber x k) then (1 : ℝ) else 0) := by
        ext w; dsimp [fB]; simp [mem_tupleFiberInter_iff cfg hkSymm w x]
      rw [hIff, uniform_tuple_mem_prob (h - 2) (cfg.fiber x k), cfg.card_fiber x k]
    have hPairCountEq : ∀ x : V,
        (∑ p : PairSub,
          if x ∈ cfg.fiber p.val.1 k ∩ cfg.fiber p.val.2 k then (1 : ℝ) else 0) =
        ((cfg.valency k * cfg.p k ℓstar k : ℕ) : ℝ) := by
      intro x
      rw [← Finset.sum_subtype PairSet (fun _ => by simp [PairSet])
        (fun q => if x ∈ cfg.fiber q.1 k ∩ cfg.fiber q.2 k then (1 : ℝ) else 0)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hEqSet : PairSet.filter (fun q => x ∈ cfg.fiber q.1 k ∩ cfg.fiber q.2 k) =
          (cfg.fiber x k ×ˢ cfg.fiber x k).filter (fun q => cfg.color q.1 q.2 = ℓstar) := by
        ext ⟨u₁, u₂⟩
        simp only [PairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_inter, HomogeneousCoherentConfig.fiber]
        have h1 : cfg.color u₁ x = k ↔ cfg.color x u₁ = k :=
          ⟨color_eq_of_transpose_eq cfg hkSymm, color_eq_of_transpose_eq cfg hkSymm⟩
        have h2 : cfg.color u₂ x = k ↔ cfg.color x u₂ = k :=
          ⟨color_eq_of_transpose_eq cfg hkSymm, color_eq_of_transpose_eq cfg hkSymm⟩
        tauto
      rw [hEqSet, Finset.card_filter, Finset.sum_product]
      have hInner : ∀ u₁ ∈ cfg.fiber x k,
          (∑ u₂ ∈ cfg.fiber x k, if cfg.color u₁ u₂ = ℓstar then 1 else 0) =
          cfg.p k ℓstar k := by
        intro u₁ hu₁
        rw [← Finset.card_filter]
        have hu₁x : cfg.color u₁ x = k :=
          color_eq_of_transpose_eq cfg hkSymm (Finset.mem_filter.1 hu₁).2
        have hEqF : (cfg.fiber x k).filter (fun u₂ => cfg.color u₁ u₂ = ℓstar) =
            Finset.univ.filter (fun u₂ => cfg.color u₁ u₂ = ℓstar ∧ cfg.color u₂ x = k) := by
          ext u₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, HomogeneousCoherentConfig.fiber]
          exact ⟨fun ⟨hxu₂, h12⟩ => ⟨h12, color_eq_of_transpose_eq cfg hkSymm hxu₂⟩,
                 fun ⟨h12, hu₂x⟩ => ⟨color_eq_of_transpose_eq cfg hkSymm hu₂x, h12⟩⟩
        rw [hEqF, cfg.coherent ℓstar k hu₁x]
      rw [Finset.sum_congr rfl hInner, Finset.sum_const, cfg.card_fiber x k, smul_eq_mul]
    let c₀ : ℝ := (((cfg.valency k * cfg.p k ℓstar k : ℕ) : ℝ) / (Fintype.card PairSub : ℝ)) *
      (pk ^ (h - 2))
    have hAllEq : ∀ x : V, μ₀.expect (fun ω => if x ∈ S₀ ω then (1 : ℝ) else 0) = c₀ := by
      intro x
      rw [hFactor x]
      dsimp [μ_pair]
      rw [@finProbUniform_expect PairSub _ hPairNe, hPairCountEq x]
    have hSumAll : ∑ x : V, μ₀.expect (fun ω => if x ∈ S₀ ω then (1 : ℝ) else 0) = ν := by
      rw [← μ₀.expect_sum]
      have hCardEq : ∀ ω : Ω₀,
          (∑ x : V, if x ∈ S₀ ω then (1 : ℝ) else 0) = ((S₀ ω).card : ℝ) := by
        intro ω
        rw [← Finset.sum_filter]
        have : Finset.univ.filter (fun x => x ∈ S₀ ω) = S₀ ω := by ext x; simp
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [hCardEq]
      exact hFirst
    intro x
    rw [hAllEq x]
    simp_rw [hAllEq] at hSumAll
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSumAll
    dsimp [n]
    rw [eq_div_iff (ne_of_gt hn_pos), mul_comm]
    exact hSumAll
  have hSecondCond : ∀ p : PairSub,
      μ_tup.expect (fun w => (((S₀ (p, w)).card : ℝ) ^ 2)) ≤ U₀ * (ν ^ 2) := by
    intro p
    let X := cfg.fiber p.val.1 k ∩ cfg.fiber p.val.2 k
    let XPairs := (X ×ˢ X).filter (fun q => q.1 ≠ q.2)
    have hSqDecomp : ∀ w : Fin (h - 2) → V,
        (((S₀ (p, w)).card : ℝ) ^ 2) =
        ((S₀ (p, w)).card : ℝ) +
          ∑ q ∈ XPairs,
            (if q.1 ∈ tupleFiberInter cfg k w ∧ q.2 ∈ tupleFiberInter cfg k w
             then (1 : ℝ) else 0) := by
      intro w
      let S := S₀ (p, w)
      have hPart : ((S ×ˢ S).filter (fun q => q.1 ≠ q.2)).card +
          ((S ×ˢ S).filter (fun q => ¬ (q.1 ≠ q.2))).card = (S ×ˢ S).card :=
        Finset.card_filter_add_card_filter_not _
      have hDiag : ((S ×ˢ S).filter (fun q => ¬ (q.1 ≠ q.2))).card = S.card := by
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq; exact (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
        · intro q₁ hq₁ q₂ hq₂ hEq
          have h1 : q₁.1 = q₁.2 := Classical.not_not.1 (Finset.mem_filter.1 hq₁).2
          have h2 : q₂.1 = q₂.2 := Classical.not_not.1 (Finset.mem_filter.1 hq₂).2
          exact Prod.ext hEq (h1.symm.trans (hEq.trans h2))
        · intro x hx
          exact ⟨(x, x), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hx⟩,
            Classical.not_not.2 rfl⟩, rfl⟩
      rw [hDiag, Finset.card_product] at hPart
      have hPairR : (((S ×ˢ S).filter (fun q => q.1 ≠ q.2)).card : ℝ) + (S.card : ℝ) =
          (S.card : ℝ) ^ 2 := by
        have h1 : (((S ×ˢ S).filter (fun q => q.1 ≠ q.2)).card : ℝ) + (S.card : ℝ) =
            (S.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hPart
        linarith only [h1, sq (S.card : ℝ)]
      rw [← hPairR, add_comm]
      congr 1
      rw [← Finset.sum_filter]
      have hEqF : XPairs.filter
          (fun q => q.1 ∈ tupleFiberInter cfg k w ∧ q.2 ∈ tupleFiberInter cfg k w) =
          (S ×ˢ S).filter (fun q => q.1 ≠ q.2) := by
        ext ⟨z₁, z₂⟩
        simp only [XPairs, S, S₀, X, Finset.mem_filter, Finset.mem_product, Finset.mem_inter]
        tauto
      rw [hEqF, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hSqDecomp]
    rw [μ_tup.expect_add, hFirstCond p, μ_tup.expect_sum]
    have hPairProb : ∀ q ∈ XPairs,
        μ_tup.expect (fun w =>
          if q.1 ∈ tupleFiberInter cfg k w ∧ q.2 ∈ tupleFiberInter cfg k w
          then (1 : ℝ) else 0) =
        (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / n) ^ (h - 2)) := by
      intro q _
      have hIff : (fun w : Fin (h - 2) → V =>
          if q.1 ∈ tupleFiberInter cfg k w ∧ q.2 ∈ tupleFiberInter cfg k w
          then (1 : ℝ) else 0) =
          (fun w => if (∀ i : Fin (h - 2), w i ∈ cfg.fiber q.1 k ∩ cfg.fiber q.2 k)
            then (1 : ℝ) else 0) := by
        ext w
        have hEquiv : (q.1 ∈ tupleFiberInter cfg k w ∧ q.2 ∈ tupleFiberInter cfg k w) ↔
            (∀ i : Fin (h - 2), w i ∈ cfg.fiber q.1 k ∩ cfg.fiber q.2 k) := by
          simp only [mem_tupleFiberInter_iff cfg hkSymm, Finset.mem_inter]
          exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun hall => ⟨fun i => (hall i).1, fun i => (hall i).2⟩⟩
        exact ite_congr (propext hEquiv) (fun _ => rfl) (fun _ => rfl)
      rw [hIff, uniform_tuple_mem_prob (h - 2) (cfg.fiber q.1 k ∩ cfg.fiber q.2 k)]
      have hCardInter := card_fiber_transpose_inter_eq cfg k q.1 q.2
      rw [hkSymm] at hCardInter
      rw [hCardInter]
    rw [Finset.sum_congr rfl hPairProb]
    let XDom := XPairs.filter (fun q => cfg.color q.1 q.2 = domColor)
    let XJ := XPairs.filter (fun q => cfg.color q.1 q.2 ∈ J)
    have hXSplit : XPairs = XDom ∪ XJ ∧ Disjoint XDom XJ := by
      refine ⟨?_, ?_⟩
      · ext q
        simp only [XDom, XJ, XPairs, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hqX, hne⟩
          by_cases hdom : cfg.color q.1 q.2 = domColor
          · exact Or.inl ⟨⟨hqX, hne⟩, hdom⟩
          · have hnd : cfg.color q.1 q.2 ≠ cfg.diagColor :=
              fun h => hne ((cfg.color_diag_iff q.1 q.2).1 h)
            exact Or.inr ⟨⟨hqX, hne⟩, (cfg.mem_nondomColors_iff domColor _).2 ⟨hdom, hnd⟩⟩
        · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      · rw [Finset.disjoint_left]
        intro q hq1 hq2
        exact ((cfg.mem_nondomColors_iff domColor _).1 (Finset.mem_filter.1 hq2).2).1
          (Finset.mem_filter.1 hq1).2
    rw [hXSplit.1, Finset.sum_union hXSplit.2]
    have hμ_div_n : μk / n ≤ 2 * (pk ^ 2) := by
      rw [div_le_iff₀ hn_pos]
      have hEq : 2 * (pk ^ 2) * n = 2 * (dk * pk) := by
        dsimp [pk]; field_simp [ne_of_gt hn_pos]
      rw [hEq]
      have hnn : 0 ≤ dk * pk := by positivity
      linarith only [hμk_ub, hnn]
    have hPowμ : (μk / n) ^ (h - 2) ≤ ((2 : ℝ) ^ (h - 2)) * (pk ^ (2 * (h - 2))) := by
      calc
        (μk / n) ^ (h - 2) ≤ (2 * (pk ^ 2)) ^ (h - 2) :=
          pow_le_pow_left₀ (by positivity) hμ_div_n (h - 2)
        _ = ((2 : ℝ) ^ (h - 2)) * (pk ^ (2 * (h - 2))) := by rw [mul_pow, ← pow_mul]
    have hDomBound : (∑ q ∈ XDom, (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / n) ^ (h - 2))) ≤
        ((2 : ℝ) ^ (h - 2)) * (ν ^ 2) := by
      have hConst : ∀ q ∈ XDom,
          (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / n) ^ (h - 2)) = (μk / n) ^ (h - 2) :=
        fun q hq => by rw [(Finset.mem_filter.1 hq).2]
      rw [Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul]
      have hCardLe : (XDom.card : ℝ) ≤ Λk ^ 2 := by
        have hSub : XDom ⊆ X ×ˢ X :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have h1 : XDom.card ≤ (X ×ˢ X).card := Finset.card_le_card hSub
        rw [Finset.card_product, hBaseCard p] at h1
        dsimp [Λk]; rw [sq]; exact_mod_cast h1
      calc
        (XDom.card : ℝ) * ((μk / n) ^ (h - 2))
          ≤ (Λk ^ 2) * (((2 : ℝ) ^ (h - 2)) * (pk ^ (2 * (h - 2)))) :=
            mul_le_mul hCardLe hPowμ (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (h - 2)) * (ν ^ 2) := by
            change (Λk ^ 2) * (((2 : ℝ) ^ (h - 2)) * (pk ^ (2 * (h - 2)))) =
              ((2 : ℝ) ^ (h - 2)) * ((Λk * (pk ^ (h - 2))) ^ 2)
            rw [mul_pow, ← pow_mul]; ring
    have hJBound : (∑ q ∈ XJ, (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / n) ^ (h - 2))) ≤
        (A₀ : ℝ) * ((2 : ℝ) ^ (h - 2)) * (ν ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := XJ) (g := fun q : V × V => cfg.color q.1 q.2)
        (t := J) (fun q hq => (Finset.mem_filter.1 hq).2)]
      have hEachB : ∀ b ∈ J,
          (∑ q ∈ XJ.filter (fun q => cfg.color q.1 q.2 = b),
            (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / n) ^ (h - 2))) ≤
          (Λk * μk * ((μk / n) ^ (h - 2))) *
            (((cfg.valency b : ℝ) / dk) * (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) := by
        intro b _
        have hConst : ∀ q ∈ XJ.filter (fun q => cfg.color q.1 q.2 = b),
            (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / n) ^ (h - 2)) =
            (((cfg.p b k k : ℝ) / n) ^ (h - 2)) :=
          fun q hq => by rw [(Finset.mem_filter.1 hq).2]
        rw [Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul]
        have hCardB_nat : (XJ.filter (fun q => cfg.color q.1 q.2 = b)).card ≤
            Λk_nat * cfg.p k b k := by
          have hSub : XJ.filter (fun q => cfg.color q.1 q.2 = b) ⊆
              (X ×ˢ cfg.fiber p.val.1 k).filter (fun q => cfg.color q.1 q.2 = b) := by
            intro ⟨z₁, z₂⟩ hq
            have h1 := Finset.mem_filter.1 hq
            have h2 := Finset.mem_filter.1 (Finset.mem_filter.1 h1.1).1
            rcases Finset.mem_product.1 h2.1 with ⟨hz₁X, hz₂X⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2
              ⟨hz₁X, (Finset.mem_inter.1 hz₂X).1⟩, h1.2⟩
          calc
            (XJ.filter (fun q => cfg.color q.1 q.2 = b)).card
              ≤ ((X ×ˢ cfg.fiber p.val.1 k).filter (fun q => cfg.color q.1 q.2 = b)).card :=
                Finset.card_le_card hSub
            _ = ∑ z₁ ∈ X, ((cfg.fiber p.val.1 k).filter (fun z₂ => cfg.color z₁ z₂ = b)).card := by
                rw [Finset.card_filter, Finset.sum_product]
                refine Finset.sum_congr rfl fun z₁ _ => by rw [Finset.card_filter]
            _ = ∑ _z₁ ∈ X, cfg.p k b k := by
                refine Finset.sum_congr rfl fun z₁ hz₁ => ?_
                have hz₁p : cfg.color z₁ p.val.1 = k :=
                  color_eq_of_transpose_eq cfg hkSymm
                    (Finset.mem_filter.1 (Finset.mem_inter.1 hz₁).1).2
                have hEqF : (cfg.fiber p.val.1 k).filter (fun z₂ => cfg.color z₁ z₂ = b) =
                    Finset.univ.filter (fun z₂ => cfg.color z₁ z₂ = b ∧ cfg.color z₂ p.val.1 = k) := by
                  ext z₂
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    HomogeneousCoherentConfig.fiber]
                  exact ⟨fun ⟨hpz₂, h12⟩ => ⟨h12, color_eq_of_transpose_eq cfg hkSymm hpz₂⟩,
                         fun ⟨h12, hz₂p⟩ => ⟨color_eq_of_transpose_eq cfg hkSymm hz₂p, h12⟩⟩
                rw [hEqF, cfg.coherent b k hz₁p]
            _ = Λk_nat * cfg.p k b k := by
                rw [Finset.sum_const, hBaseCard p, smul_eq_mul]
        have hCardB_R : ((XJ.filter (fun q => cfg.color q.1 q.2 = b)).card : ℝ) ≤
            Λk * ((cfg.valency b : ℝ) * (cfg.p b k k : ℝ) / dk) := by
          have hSymmR : dk * (cfg.p k b k : ℝ) =
              (cfg.valency b : ℝ) * (cfg.p b k k : ℝ) := by
            dsimp [dk]; exact_mod_cast valency_mul_p_symm_eq cfg hkSymm b
          have h1 : ((XJ.filter (fun q => cfg.color q.1 q.2 = b)).card : ℝ) ≤
              Λk * (cfg.p k b k : ℝ) := by
            dsimp [Λk]; exact_mod_cast hCardB_nat
          have h2 : (cfg.p k b k : ℝ) = (cfg.valency b : ℝ) * (cfg.p b k k : ℝ) / dk := by
            rw [eq_div_iff (ne_of_gt hdk_pos), mul_comm]; exact hSymmR
          rwa [h2] at h1
        have hAlg : (Λk * ((cfg.valency b : ℝ) * (cfg.p b k k : ℝ) / dk)) *
            (((cfg.p b k k : ℝ) / n) ^ (h - 2)) =
            (Λk * μk * ((μk / n) ^ (h - 2))) *
              (((cfg.valency b : ℝ) / dk) * (((cfg.p b k k : ℝ) / μk) ^ (h - 1))) := by
          have hh1 : h - 1 = (h - 2) + 1 := by omega
          rw [hh1, pow_succ, div_pow, div_pow, div_pow]
          have hμ_ne : μk ≠ 0 := ne_of_gt hμk_pos_R
          have hn_ne : n ≠ 0 := ne_of_gt hn_pos
          have hdk_ne : dk ≠ 0 := ne_of_gt hdk_pos
          field_simp [hμ_ne, hn_ne, hdk_ne]
        rw [← hAlg]
        exact mul_le_mul_of_nonneg_right hCardB_R (by positivity)
      have hSumJ : (∑ b ∈ J, ∑ q ∈ XJ.filter (fun q => cfg.color q.1 q.2 = b),
          (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / n) ^ (h - 2))) ≤
          (Λk * μk * ((μk / n) ^ (h - 2))) * multiColorWeightedCorr cfg domColor k h := by
        unfold multiColorWeightedCorr
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hEachB
      have hPhi_nn : 0 ≤ multiColorWeightedCorr cfg domColor k h :=
        Finset.sum_nonneg fun b _ => mul_nonneg (by positivity)
          (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)) _)
      calc
        (∑ b ∈ J, ∑ q ∈ XJ.filter (fun q => cfg.color q.1 q.2 = b),
            (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / n) ^ (h - 2)))
          ≤ (Λk * μk * ((μk / n) ^ (h - 2))) * multiColorWeightedCorr cfg domColor k h := hSumJ
        _ ≤ (Λk * μk * (((2 : ℝ) ^ (h - 2)) * (pk ^ (2 * (h - 2))))) *
              ((A₀ : ℝ) * rk) := by
            refine mul_le_mul ?_ hPhi hPhi_nn (by positivity)
            exact mul_le_mul_of_nonneg_left hPowμ (by positivity)
        _ = (A₀ : ℝ) * ((2 : ℝ) ^ (h - 2)) * ((Λk * (μk * rk)) * (pk ^ (2 * (h - 2)))) := by
            ring
        _ = (A₀ : ℝ) * ((2 : ℝ) ^ (h - 2)) * (ν ^ 2) := by
            rw [← hΛk_eq_μrk]
            change (A₀ : ℝ) * ((2 : ℝ) ^ (h - 2)) * ((Λk * Λk) * (pk ^ (2 * (h - 2)))) =
              (A₀ : ℝ) * ((2 : ℝ) ^ (h - 2)) * ((Λk * (pk ^ (h - 2))) ^ 2)
            rw [mul_pow, ← pow_mul]; ring
    have hν_le_sq : ν ≤ ν ^ 2 := by
      have h1 : 1 * ν ≤ ν * ν := mul_le_mul_of_nonneg_right (by linarith only [hν_ge16]) (by linarith only [hν_ge16])
      linarith only [h1, sq ν]
    have hCoeffU : 1 + ((2 : ℝ) ^ (h - 2)) + (A₀ : ℝ) * ((2 : ℝ) ^ (h - 2)) ≤ U₀ := by
      have hNat : 1 + 2 ^ (h - 2) + A₀ * 2 ^ (h - 2) ≤ (A₀ + 2) * 2 ^ h := by
        have hPowLe : 2 ^ (h - 2) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : 1 ≤ 2 ^ (h - 2) := Nat.one_le_pow _ 2 (by decide)
        calc
          1 + 2 ^ (h - 2) + A₀ * 2 ^ (h - 2)
            ≤ 2 ^ (h - 2) + 2 ^ (h - 2) + A₀ * 2 ^ (h - 2) := by omega
          _ = (A₀ + 2) * 2 ^ (h - 2) := by ring
          _ ≤ (A₀ + 2) * 2 ^ h := Nat.mul_le_mul_left _ hPowLe
      dsimp [U₀]; exact_mod_cast hNat
    calc
      ν + ((∑ q ∈ XDom, (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / n) ^ (h - 2))) +
          (∑ q ∈ XJ, (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / n) ^ (h - 2))))
        ≤ (ν ^ 2) + (((2 : ℝ) ^ (h - 2)) * (ν ^ 2) +
            (A₀ : ℝ) * ((2 : ℝ) ^ (h - 2)) * (ν ^ 2)) := by
          linarith only [hν_le_sq, hDomBound, hJBound]
      _ = (1 + ((2 : ℝ) ^ (h - 2)) + (A₀ : ℝ) * ((2 : ℝ) ^ (h - 2))) * (ν ^ 2) := by ring
      _ ≤ U₀ * (ν ^ 2) := mul_le_mul_of_nonneg_right hCoeffU (by positivity)
  have hSecond : μ₀.expect (fun ω => (((S₀ ω).card : ℝ) ^ 2)) ≤ U₀ * (ν ^ 2) := by
    dsimp [μ₀]
    rw [finProbProd_expect]
    calc
      μ_pair.expect (fun p => μ_tup.expect (fun w => (((S₀ (p, w)).card : ℝ) ^ 2)))
        ≤ μ_pair.expect (fun _ => U₀ * (ν ^ 2)) := μ_pair.expect_mono hSecondCond
      _ = U₀ * (ν ^ 2) := μ_pair.expect_const _
  refine ⟨Ω₀, inferInstance, μ₀, stepPins₀, S₀, hν_ge16, ?_, ?_, hFirst, hVertexProb, hSecond⟩
  · intro ω
    dsimp [stepPins₀]
    simp; omega
  · intro ω pins u v huv
    dsimp [S₀, stepPins₀] at huv ⊢
    have hMem1 : ω.1.val.1 ∈ pins ++ ([ω.1.val.1, ω.1.val.2] ++ List.ofFn ω.2) :=
      List.mem_append_right _ (List.mem_append_left _ (by simp))
    have hMem2 : ω.1.val.2 ∈ pins ++ ([ω.1.val.1, ω.1.val.2] ++ List.ofFn ω.2) :=
      List.mem_append_right _ (List.mem_append_left _ (by simp))
    have hMemW : ∀ i : Fin (h - 2),
        ω.2 i ∈ pins ++ ([ω.1.val.1, ω.1.val.2] ++ List.ofFn ω.2) :=
      fun i => List.mem_append_right _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩))
    have hV1 := isVisible_fiber_of_mem_pins cfg hMem1 k u v huv
    have hV2 := isVisible_fiber_of_mem_pins cfg hMem2 k u v huv
    have hVW := isVisible_tupleFiberInter cfg k ω.2 hMemW u v huv
    simp only [Finset.mem_inter]
    tauto

/-- General-`h` multi-color one-mark seed (generalizing Novotný, `arXiv:2612.29404`, Lemma 7.1):
reweights `seed_moments_h` by `s = |S|` on `ν / 4 ≤ s ≤ 4 U₀ ν`, yielding an `h`-pin visible
density `f₁` with `𝔼[(f₁)_x] ≤ 2`, `max f₁ ≤ 8 A₀ |V| / r_k`, large positive values, and initial
pair correlation `𝔼[(P_k f₁)_x (P_k f₁)_y] ≤ 2 / p_k`. -/
private lemma one_mark_seed_h [LinearOrder C] [Nonempty V]
    (cfg : HomogeneousCoherentConfig V C) {domColor k : C}
    (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    {h A₀ : ℕ} (hh : 2 ≤ h) (hA₀ : 1 ≤ A₀)
    (hμk_pos : 1 ≤ cfg.p domColor k k)
    (hμk_lb : (7 : ℝ) / 8 * ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))) ≤
      (cfg.p domColor k k : ℝ))
    (hμk_ub : (cfg.p domColor k k : ℝ) ≤
      (9 : ℝ) / 8 * ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))))
    (hWinLB : 1 / (A₀ : ℝ) ≤
      (Fintype.card V : ℝ) * (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) ^ h))
    (hPhi : multiColorWeightedCorr cfg domColor k h ≤
      (A₀ : ℝ) * ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)))
    (hrk_large : 16 * (((A₀ + 2) * (2 ^ h) : ℕ) : ℝ) * (A₀ : ℝ) ≤
      (nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) :
    let n : ℝ := (Fintype.card V : ℝ)
    let dk : ℝ := (cfg.valency k : ℝ)
    let pk : ℝ := dk / n
    let μk : ℝ := (cfg.p domColor k k : ℝ)
    let rk : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) / μk
    let U₀ : ℝ := (((A₀ + 2) * (2 ^ h) : ℕ) : ℝ)
    let φ₁ : ℝ := min rk (1 / (8 * U₀ * (pk * rk) * (n * (pk ^ h))))
    ∃ (Ω₁ : Type u) (_ : Fintype Ω₁) (μ₁ : FinProb Ω₁)
      (stepPins₁ : Ω₁ → List V) (f₁ : Ω₁ → V → ℝ),
      (∀ ω : Ω₁, (stepPins₁ ω).length ≤ h) ∧
      IsRandomCfgDensity cfg stepPins₁ f₁ ∧
      (∀ x : V, μ₁.expect (fun ω => f₁ ω x) ≤ 2) ∧
      (∀ (ω : Ω₁) (x : V), f₁ ω x ≤ (8 * (A₀ : ℝ) * n) / rk) ∧
      (∀ (ω : Ω₁) (x : V), 0 < f₁ ω x → φ₁ * dk ≤ f₁ ω x) ∧
      (∀ x y : V, x ≠ y →
        μ₁.expect (fun ω => cfgWalkAvg cfg k (f₁ ω) x * cfgWalkAvg cfg k (f₁ ω) y) ≤ 2 / pk) := by
  intro n dk pk μk rk U₀ φ₁
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_pos : 0 < dk := by dsimp [dk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfg.valency_pos k))
  have hpk_pos : 0 < pk := div_pos hdk_pos hn_pos
  have hμk_pos_R : 0 < μk := by dsimp [μk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hμk_pos)
  have hA₀_ge1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀
  have hU₀_ge12 : (12 : ℝ) ≤ U₀ := by
    dsimp [U₀]
    have h1 : 3 ≤ A₀ + 2 := by omega
    have h2 : 4 ≤ 2 ^ h := by
      have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
      omega
    exact_mod_cast (Nat.mul_le_mul h1 h2)
  have hrk_pos : 0 < rk := lt_of_lt_of_le (by positivity) hrk_large
  let ν : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) * (pk ^ (h - 2))
  rcases seed_moments_h cfg hk hkSymm hh hA₀ hμk_pos hμk_lb hμk_ub hWinLB hPhi hrk_large with
    ⟨Ω₀, hFin₀, μ₀, stepPins₀, S₀, hν_ge16, hPins₀, hVis₀, hFirst, hVertexProb, hSecond⟩
  let _ : Fintype Ω₀ := hFin₀
  have hν_pos : 0 < ν := by linarith only [hν_ge16]
  have hΛ_eq : (nondomMaxOverlap cfg domColor k : ℝ) = μk * rk := by
    dsimp [rk]; rw [mul_div_cancel₀ _ (ne_of_gt hμk_pos_R)]
  have hν_lb_rk : (7 : ℝ) / 8 * rk * (n * (pk ^ h)) ≤ ν := by
    have hPowSplit : n * (pk ^ h) = (dk * pk) * (pk ^ (h - 2)) := by
      have hhEq : h = (h - 2) + 2 := by omega
      conv_lhs => rw [hhEq, pow_add, sq]
      dsimp [pk]; field_simp [ne_of_gt hn_pos]
    rw [hPowSplit]
    dsimp [ν]; rw [hΛ_eq]
    have h1 : (7 : ℝ) / 8 * rk * ((dk * pk) * (pk ^ (h - 2))) =
        (((7 : ℝ) / 8 * (dk * pk)) * rk) * (pk ^ (h - 2)) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hμk_lb (le_of_lt hrk_pos)) (by positivity)
  let Good : Ω₀ → Prop := fun ω =>
    ν / 4 ≤ ((S₀ ω).card : ℝ) ∧ ((S₀ ω).card : ℝ) ≤ 4 * U₀ * ν
  have hGoodMass : ν / 2 ≤ μ₀.expect (fun ω => if Good ω then ((S₀ ω).card : ℝ) else 0) := by
    have h4Uν_pos : 0 < 4 * U₀ * ν := by positivity
    have hPt : ∀ ω : Ω₀,
        ((S₀ ω).card : ℝ) ≤
        (if Good ω then ((S₀ ω).card : ℝ) else 0) +
          (ν / 4) + (((S₀ ω).card : ℝ) ^ 2) / (4 * U₀ * ν) := by
      intro ω
      have hSqNN : 0 ≤ (((S₀ ω).card : ℝ) ^ 2) / (4 * U₀ * ν) := div_nonneg (sq_nonneg _) (le_of_lt h4Uν_pos)
      by_cases hG : Good ω
      · have hIte : (if Good ω then ((S₀ ω).card : ℝ) else 0) = ((S₀ ω).card : ℝ) :=
          ite_eq_left_of_eq_true _ _ (eq_true hG)
        rw [hIte]; linarith only [hν_pos, hSqNN]
      · have hIte : (if Good ω then ((S₀ ω).card : ℝ) else 0) = 0 :=
          ite_eq_right_of_eq_false _ _ (eq_false hG)
        rw [hIte]
        by_cases hLow : ((S₀ ω).card : ℝ) < ν / 4
        · linarith only [hLow, hSqNN]
        · have hHigh : 4 * U₀ * ν < ((S₀ ω).card : ℝ) := by
            by_contra hNotGt
            exact hG ⟨not_lt.1 hLow, not_lt.1 hNotGt⟩
          have hDivGe : ((S₀ ω).card : ℝ) ≤ (((S₀ ω).card : ℝ) ^ 2) / (4 * U₀ * ν) := by
            rw [le_div_iff₀ h4Uν_pos]
            have hs_nn : 0 ≤ ((S₀ ω).card : ℝ) := Nat.cast_nonneg _
            have hMul := mul_le_mul_of_nonneg_left (le_of_lt hHigh) hs_nn
            linarith only [hMul, sq ((S₀ ω).card : ℝ)]
          linarith only [hν_pos, hDivGe]
    have hExpLe := μ₀.expect_mono hPt
    rw [hFirst, μ₀.expect_add, μ₀.expect_add, μ₀.expect_const] at hExpLe
    have hDivExpect : μ₀.expect (fun ω => (((S₀ ω).card : ℝ) ^ 2) / (4 * U₀ * ν)) ≤ ν / 4 := by
      have hRewrite : (fun ω : Ω₀ => (((S₀ ω).card : ℝ) ^ 2) / (4 * U₀ * ν)) =
          fun ω => (1 / (4 * U₀ * ν)) * (((S₀ ω).card : ℝ) ^ 2) := by ext ω; ring
      rw [hRewrite, μ₀.expect_const_mul]
      calc
        (1 / (4 * U₀ * ν)) * μ₀.expect (fun ω => (((S₀ ω).card : ℝ) ^ 2))
          ≤ (1 / (4 * U₀ * ν)) * (U₀ * (ν ^ 2)) :=
            mul_le_mul_of_nonneg_left hSecond (by positivity)
        _ = ν / 4 := by
            have hU_ne : U₀ ≠ 0 := ne_of_gt (by linarith only [hU₀_ge12])
            have hν_ne : ν ≠ 0 := ne_of_gt hν_pos
            field_simp [hU_ne, hν_ne]
    linarith only [hExpLe, hDivExpect]
  have hGoodPos : 0 < μ₀.expect (fun ω => if Good ω then ((S₀ ω).card : ℝ) else 0) :=
    lt_of_lt_of_le (by linarith only [hν_pos]) hGoodMass
  let Ω₁ := { ω : Ω₀ // Good ω }
  let μ₁ : FinProb Ω₁ := finProbReweightOn μ₀ Good (fun ω => ((S₀ ω).card : ℝ))
    (fun ω _ => Nat.cast_nonneg _) hGoodPos
  let stepPins₁ : Ω₁ → List V := fun ω' => stepPins₀ ω'.val
  let f₁ : Ω₁ → V → ℝ := fun ω' => cfgSetDensity (S₀ ω'.val)
  have hMeanF1 : ∀ x : V, μ₁.expect (fun ω' => f₁ ω' x) ≤ 2 := by
    intro x
    have hLift := finProbReweightOn_expect_lift μ₀ Good (fun ω => ((S₀ ω).card : ℝ))
      (fun ω _ => Nat.cast_nonneg _) hGoodPos (fun ω => cfgSetDensity (S₀ ω) x)
    change (finProbReweightOn μ₀ Good (fun ω => ((S₀ ω).card : ℝ))
      (fun ω _ => Nat.cast_nonneg _) hGoodPos).expect
      (fun ω' => cfgSetDensity (S₀ ω'.val) x) ≤ 2
    rw [hLift]
    have hPt : ∀ ω : Ω₀,
        (if Good ω then ((S₀ ω).card : ℝ) * cfgSetDensity (S₀ ω) x else 0) ≤
        n * (if x ∈ S₀ ω then (1 : ℝ) else 0) := by
      intro ω
      by_cases hG : Good ω
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hG)]
        have hCardPos : (0 : ℝ) < ((S₀ ω).card : ℝ) :=
          lt_of_lt_of_le (by linarith only [hν_pos]) hG.1
        unfold cfgSetDensity
        by_cases hx : x ∈ S₀ ω
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hx)]
          dsimp [n]; rw [mul_div_cancel₀ _ (ne_of_gt hCardPos), mul_one]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hx), mul_zero, mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hG)]
        by_cases hx : x ∈ S₀ ω
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hx), mul_one]; exact le_of_lt hn_pos
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), mul_zero]
    have hNumLe : μ₀.expect (fun ω =>
        if Good ω then ((S₀ ω).card : ℝ) * cfgSetDensity (S₀ ω) x else 0) ≤ ν := by
      calc
        μ₀.expect (fun ω =>
            if Good ω then ((S₀ ω).card : ℝ) * cfgSetDensity (S₀ ω) x else 0)
          ≤ μ₀.expect (fun ω => n * (if x ∈ S₀ ω then (1 : ℝ) else 0)) := μ₀.expect_mono hPt
        _ = n * μ₀.expect (fun ω => if x ∈ S₀ ω then (1 : ℝ) else 0) :=
            μ₀.expect_const_mul _ _
        _ = n * (ν / n) := by rw [hVertexProb x]
        _ = ν := mul_div_cancel₀ _ (ne_of_gt hn_pos)
    rw [div_le_iff₀ hGoodPos]
    linarith only [hGoodMass, hNumLe]
  have hDens : IsRandomCfgDensity cfg stepPins₁ f₁ := by
    refine isRandomCfgDensity_cfgSetDensity cfg stepPins₁ (fun ω' => S₀ ω'.val) ?_ ?_
    · intro ω'
      have hCardPos : (0 : ℝ) < ((S₀ ω'.val).card : ℝ) :=
        lt_of_lt_of_le (by linarith only [hν_pos]) ω'.property.1
      exact Finset.card_pos.1 (by exact_mod_cast hCardPos)
    · intro ω' pins
      exact hVis₀ ω'.val pins
  refine ⟨Ω₁, inferInstance, μ₁, stepPins₁, f₁, fun ω' => hPins₀ ω'.val, hDens, hMeanF1, ?_, ?_, ?_⟩
  · -- Pointwise maximum `f₁ ω' x ≤ 8 * A₀ * n / rk`.
    intro ω' x
    have hCardGe : ν / 4 ≤ ((S₀ ω'.val).card : ℝ) := ω'.property.1
    have hCardPos : (0 : ℝ) < ((S₀ ω'.val).card : ℝ) :=
      lt_of_lt_of_le (by linarith only [hν_pos]) hCardGe
    have hrk_le_2Aν : rk ≤ 2 * (A₀ : ℝ) * ν := by
      have hA_pos : (0 : ℝ) < (A₀ : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hA₀_ge1
      have h1 := mul_le_mul_of_nonneg_left hWinLB (le_of_lt hrk_pos)
      have h2 : rk / (A₀ : ℝ) ≤ (8 : ℝ) / 7 * ν := by
        have : rk * (1 / (A₀ : ℝ)) = rk / (A₀ : ℝ) := by ring
        rw [← this]
        exact h1.trans (by linarith only [hν_lb_rk])
      rw [div_le_iff₀ hA_pos] at h2
      have h3 : (8 : ℝ) / 7 * ν * (A₀ : ℝ) ≤ 2 * (A₀ : ℝ) * ν := by
        have hAN : 0 ≤ (A₀ : ℝ) * ν := by positivity
        linarith only [hAN]
      exact h2.trans h3
    have hrk_le_card : rk ≤ 8 * (A₀ : ℝ) * ((S₀ ω'.val).card : ℝ) := by
      have h4 := mul_le_mul_of_nonneg_left hCardGe (show (0 : ℝ) ≤ 8 * (A₀ : ℝ) by positivity)
      linarith only [hrk_le_2Aν, h4]
    dsimp [f₁]; unfold cfgSetDensity
    by_cases hx : x ∈ S₀ ω'.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
      dsimp [n]
      rw [div_le_div_iff₀ hCardPos hrk_pos]
      have hMul := mul_le_mul_of_nonneg_left hrk_le_card (le_of_lt hn_pos)
      linarith only [hMul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]; positivity
  · -- Positive values lower bound `φ₁ * dk ≤ f₁ ω' x`.
    intro ω' x hpos
    have hCardGe : ν / 4 ≤ ((S₀ ω'.val).card : ℝ) := ω'.property.1
    have hCardLe : ((S₀ ω'.val).card : ℝ) ≤ 4 * U₀ * ν := ω'.property.2
    have hCardPos : (0 : ℝ) < ((S₀ ω'.val).card : ℝ) :=
      lt_of_lt_of_le (by linarith only [hν_pos]) hCardGe
    dsimp [f₁] at hpos ⊢
    unfold cfgSetDensity at hpos ⊢
    by_cases hx : x ∈ S₀ ω'.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
      rw [le_div_iff₀ hCardPos]
      have hpν_ub : pk * ν ≤ 2 * (pk * rk) * (n * (pk ^ h)) := by
        have hPowSplit : n * (pk ^ h) = (dk * pk) * (pk ^ (h - 2)) := by
          have hhEq : h = (h - 2) + 2 := by omega
          conv_lhs => rw [hhEq, pow_add, sq]
          dsimp [pk]; field_simp [ne_of_gt hn_pos]
        rw [hPowSplit]
        dsimp [ν]; rw [hΛ_eq]
        have hμ2 : μk ≤ 2 * (dk * pk) := by
          have hnn : 0 ≤ dk * pk := by positivity
          linarith only [hμk_ub, hnn]
        calc
          pk * ((μk * rk) * (pk ^ (h - 2)))
            = (pk * rk) * (μk * (pk ^ (h - 2))) := by ring
          _ ≤ (pk * rk) * ((2 * (dk * pk)) * (pk ^ (h - 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hμ2 (by positivity)) (by positivity)
          _ = 2 * (pk * rk) * ((dk * pk) * (pk ^ (h - 2))) := by ring
      have hCardUB : dk * ((S₀ ω'.val).card : ℝ) ≤
          (8 * U₀ * (pk * rk) * (n * (pk ^ h))) * n := by
        have h1 : pk * ((S₀ ω'.val).card : ℝ) ≤ 8 * U₀ * (pk * rk) * (n * (pk ^ h)) := by
          calc
            pk * ((S₀ ω'.val).card : ℝ) ≤ pk * (4 * U₀ * ν) :=
              mul_le_mul_of_nonneg_left hCardLe (le_of_lt hpk_pos)
            _ = 4 * U₀ * (pk * ν) := by ring
            _ ≤ 4 * U₀ * (2 * (pk * rk) * (n * (pk ^ h))) :=
                mul_le_mul_of_nonneg_left hpν_ub (by positivity)
            _ = 8 * U₀ * (pk * rk) * (n * (pk ^ h)) := by ring
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
        have hEq : pk * ((S₀ ω'.val).card : ℝ) * n = dk * ((S₀ ω'.val).card : ℝ) := by
          dsimp [pk]; rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hn_pos)]
        rwa [hEq] at h2
      have hφ_le : φ₁ ≤ 1 / (8 * U₀ * (pk * rk) * (n * (pk ^ h))) := min_le_right _ _
      have hA_pos : (0 : ℝ) < (A₀ : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hA₀_ge1
      have hU_pos : 0 < U₀ := by linarith only [hU₀_ge12]
      have hWinPos : 0 < n * (pk ^ h) := lt_of_lt_of_le (one_div_pos.2 hA_pos) hWinLB
      have hDenPos : 0 < 8 * U₀ * (pk * rk) * (n * (pk ^ h)) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hU_pos) (mul_pos hpk_pos hrk_pos)) hWinPos
      calc
        φ₁ * dk * ((S₀ ω'.val).card : ℝ)
          = φ₁ * (dk * ((S₀ ω'.val).card : ℝ)) := by ring
        _ ≤ (1 / (8 * U₀ * (pk * rk) * (n * (pk ^ h)))) *
              ((8 * U₀ * (pk * rk) * (n * (pk ^ h))) * n) :=
            mul_le_mul hφ_le hCardUB (mul_nonneg (le_of_lt hdk_pos) (Nat.cast_nonneg _))
              (le_of_lt (one_div_pos.2 hDenPos))
        _ = n := by rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hDenPos), one_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)] at hpos
      exact False.elim (lt_irrefl 0 hpos)
  · -- Initial pair correlation `𝔼[(P_k f₁)_x (P_k f₁)_y] ≤ 2 / pk`.
    intro x y _hne
    have hPt : ∀ ω' : Ω₁,
        cfgWalkAvg cfg k (f₁ ω') x * cfgWalkAvg cfg k (f₁ ω') y ≤
        (1 / pk) * cfgWalkAvg cfg k (f₁ ω') x := by
      intro ω'
      have hgx_nn : 0 ≤ cfgWalkAvg cfg k (f₁ ω') x := cfgWalkAvg_nonneg cfg k (hDens.nonneg ω') x
      have hgy_ub : cfgWalkAvg cfg k (f₁ ω') y ≤ 1 / pk := by
        have h1 := cfgWalkAvg_le_sum_div cfg k (hDens.nonneg ω') y
        rw [hDens.sum_eq ω'] at h1
        have hEq : (Fintype.card V : ℝ) / dk = 1 / pk := by
          dsimp [pk, n]; field_simp [ne_of_gt hn_pos, ne_of_gt hdk_pos]
        rwa [hEq] at h1
      calc
        cfgWalkAvg cfg k (f₁ ω') x * cfgWalkAvg cfg k (f₁ ω') y
          ≤ cfgWalkAvg cfg k (f₁ ω') x * (1 / pk) :=
            mul_le_mul_of_nonneg_left hgy_ub hgx_nn
        _ = (1 / pk) * cfgWalkAvg cfg k (f₁ ω') x := mul_comm _ _
    have hEg_le2 : μ₁.expect (fun ω' => cfgWalkAvg cfg k (f₁ ω') x) ≤ 2 := by
      unfold cfgWalkAvg
      have hDiv : (fun ω' : Ω₁ => (∑ z ∈ cfg.fiber x k, f₁ ω' z) / dk) =
          fun ω' => (1 / dk) * ∑ z ∈ cfg.fiber x k, f₁ ω' z := by ext ω'; ring
      rw [hDiv, μ₁.expect_const_mul, μ₁.expect_sum]
      calc
        (1 / dk) * ∑ z ∈ cfg.fiber x k, μ₁.expect (fun ω' => f₁ ω' z)
          ≤ (1 / dk) * ∑ _z ∈ cfg.fiber x k, (2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hMeanF1 z) (by positivity)
        _ = (1 / dk) * (dk * 2) := by
            rw [Finset.sum_const, cfg.card_fiber x k, nsmul_eq_mul]
        _ = 2 := by field_simp [ne_of_gt hdk_pos]
    calc
      μ₁.expect (fun ω' => cfgWalkAvg cfg k (f₁ ω') x * cfgWalkAvg cfg k (f₁ ω') y)
        ≤ μ₁.expect (fun ω' => (1 / pk) * cfgWalkAvg cfg k (f₁ ω') x) := μ₁.expect_mono hPt
      _ = (1 / pk) * μ₁.expect (fun ω' => cfgWalkAvg cfg k (f₁ ω') x) :=
          μ₁.expect_const_mul _ _
      _ ≤ (1 / pk) * 2 := mul_le_mul_of_nonneg_left hEg_le2 (by positivity)
      _ = 2 / pk := by ring

/-- Elementary exponential linear bound: `(1 + ε)^m ≤ 1 + 2^m * ε` for all `m : ℕ` and
`0 ≤ ε ≤ 1 / 2`. -/
private lemma one_add_pow_le_one_add_two_pow_mul {ε : ℝ} (h0 : 0 ≤ ε) (hHalf : ε ≤ 1 / 2) :
    ∀ m : ℕ, (1 + ε) ^ m ≤ 1 + ((2 : ℝ) ^ m) * ε
  | 0 => by simp; exact h0
  | 1 => by simp; linarith only [h0]
  | m + 2 => by
      have ih := one_add_pow_le_one_add_two_pow_mul h0 hHalf (m + 1)
      have h1_pos : 0 ≤ 1 + ε := by linarith only [h0]
      have hPowGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      calc
        (1 + ε) ^ (m + 2) = ((1 + ε) ^ (m + 1)) * (1 + ε) := pow_succ _ _
        _ ≤ (1 + ((2 : ℝ) ^ (m + 1)) * ε) * (1 + ε) :=
            mul_le_mul_of_nonneg_right ih h1_pos
        _ = 1 + (((2 : ℝ) ^ (m + 1)) + 1 + ((2 : ℝ) ^ (m + 1)) * ε) * ε := by ring
        _ ≤ 1 + ((2 : ℝ) ^ (m + 2)) * ε := by
            have hCoeff : ((2 : ℝ) ^ (m + 1)) + 1 + ((2 : ℝ) ^ (m + 1)) * ε ≤
                (2 : ℝ) ^ (m + 2) := by
              have hEpsMul : ((2 : ℝ) ^ (m + 1)) * ε ≤ ((2 : ℝ) ^ (m + 1)) * (1 / 2) :=
                mul_le_mul_of_nonneg_left hHalf (by positivity)
              have hPow1 : (2 : ℝ) ^ (m + 1) = 2 * ((2 : ℝ) ^ m) := by rw [pow_succ]; ring
              have hPow2 : (2 : ℝ) ^ (m + 2) = 4 * ((2 : ℝ) ^ m) := by
                rw [pow_succ, pow_succ]; ring
              linarith only [hPowGe1, hEpsMul, hPow1, hPow2]
            have hMul := mul_le_mul_of_nonneg_right hCoeff h0
            linarith only [hMul]

/-- Dominant intersection upper bound `μ_k / (|V| * p_k^2) ≤ 1 + 2 * (1 + ρ) / |V|`, hence
`((μ_k / |V|) / p_k^2)^(h - 1) ≤ 1 + 1 / 256` whenever `512 * 2^h * (1 + ρ) ≤ |V|`. -/
private lemma dom_prob_ratio_pow_le [DecidableEq C] [Nonempty V]
    (cfg : HomogeneousCoherentConfig V C) {domColor k : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (h : ℕ)
    (hMargin : (512 * (2 ^ h) : ℝ) * ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ)) :
    ((((cfg.p domColor k k : ℝ) / (Fintype.card V : ℝ)) /
      (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) ^ 2)) ^ (h - 1)) ≤
    1 + (1 : ℝ) / 256 := by
  let n : ℝ := (Fintype.card V : ℝ)
  let n₁ : ℝ := (cfg.valency domColor : ℝ)
  let ρ1 : ℝ := ((1 + cfg.nondomDeg domColor : ℕ) : ℝ)
  let dk : ℝ := (cfg.valency k : ℝ)
  let pk : ℝ := dk / n
  let μk : ℝ := (cfg.p domColor k k : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_pos : 0 < dk := by dsimp [dk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfg.valency_pos k))
  have hpk_pos : 0 < pk := div_pos hdk_pos hn_pos
  have hn_eq_nat : Fintype.card V = 1 + cfg.valency domColor + cfg.nondomDeg domColor :=
    cfg.card_V_eq_one_add_dom_add_nondom hDomNe
  have hPowGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
  have h512_ρ1 : 512 * ρ1 ≤ n := by
    have h1 : 512 * ρ1 ≤ (512 * ((2 : ℝ) ^ h)) * ρ1 :=
      mul_le_mul_of_nonneg_right (by linarith only [hPowGe1]) (Nat.cast_nonneg _)
    exact h1.trans (by simpa [n, ρ1] using hMargin)
  have hn_eq_R : n = n₁ + ρ1 := by
    dsimp [n, n₁, ρ1]; push_cast; exact_mod_cast (by omega : Fintype.card V = cfg.valency domColor + (1 + cfg.nondomDeg domColor))
  have hρ1_nn : 0 ≤ ρ1 := Nat.cast_nonneg _
  have hn_le_2n₁ : n ≤ 2 * n₁ := by linarith only [h512_ρ1, hn_eq_R, hρ1_nn]
  have hn₁_pos : 0 < n₁ := by linarith only [hn_pos, hn_le_2n₁]
  -- `n₁ * μk ≤ dk^2` from `n₁ * μk = dk * p k k domColor` and `p k k domColor ≤ dk`.
  have hn₁_μk : n₁ * μk ≤ dk ^ 2 := by
    have hTri := valency_mul_p_transpose_eq cfg domColor k
    rw [hkSymm, hDomSymm] at hTri
    have hk_ne_diag : k ≠ cfg.diagColor := (cfg.mem_nondomColors_iff domColor k).1 hk |>.2
    have hRow := one_add_p_dom_add_nondomLambda_eq_valency cfg hDomNe hk_ne_diag
    have hp_le : cfg.p k k domColor ≤ cfg.valency k := by omega
    have hNat : cfg.valency domColor * cfg.p domColor k k ≤ (cfg.valency k) ^ 2 := by
      calc
        cfg.valency domColor * cfg.p domColor k k
          = cfg.valency k * cfg.p k k domColor := hTri
        _ ≤ cfg.valency k * cfg.valency k := Nat.mul_le_mul_left _ hp_le
        _ = (cfg.valency k) ^ 2 := (sq _).symm
    dsimp [n₁, μk, dk]; exact_mod_cast hNat
  have hRatioLe : (μk / n) / (pk ^ 2) ≤ 1 + (2 * ρ1) / n := by
    have hEq : (μk / n) / (pk ^ 2) = (n * μk) / (dk ^ 2) := by
      dsimp [pk]; field_simp [ne_of_gt hn_pos, ne_of_gt hdk_pos]
    rw [hEq, div_le_iff₀ (pow_pos hdk_pos 2)]
    have h1 : n * μk ≤ (n / n₁) * (dk ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn₁_pos]
      have : n * μk * n₁ = n * (n₁ * μk) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hn₁_μk (le_of_lt hn_pos)
    have h2 : n / n₁ ≤ 1 + (2 * ρ1) / n := by
      rw [div_le_iff₀ hn₁_pos]
      -- Need `n ≤ n₁ + (2 * ρ1 / n) * n₁`; since `n = n₁ + ρ1` and `n ≤ 2 * n₁`, `(2 * ρ1 * n₁) / n ≥ ρ1`!
      have hρ_le : ρ1 ≤ ((2 * ρ1) / n) * n₁ := by
        have hEq2 : ((2 * ρ1) / n) * n₁ = (ρ1 * (2 * n₁)) / n := by ring
        rw [hEq2, le_div_iff₀ hn_pos]
        exact mul_le_mul_of_nonneg_left hn_le_2n₁ (Nat.cast_nonneg _)
      linarith only [hn_eq_R, hρ_le]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  let ε : ℝ := (2 * ρ1) / n
  have hε0 : 0 ≤ ε := by dsimp [ε]; positivity
  have hε_ub : ε ≤ 1 / (256 * ((2 : ℝ) ^ h)) := by
    dsimp [ε]
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have hEq : 2 * ρ1 * (256 * ((2 : ℝ) ^ h)) = (512 * ((2 : ℝ) ^ h)) * ρ1 := by ring
    rw [hEq, one_mul]
    simpa [n, ρ1] using hMargin
  have hε_half : ε ≤ 1 / 2 := by
    have : (1 : ℝ) / (256 * ((2 : ℝ) ^ h)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hPowGe1]
    exact hε_ub.trans this
  have hPow1 := pow_le_pow_left₀ (by positivity) hRatioLe (h - 1)
  have hPow2 := one_add_pow_le_one_add_two_pow_mul hε0 hε_half (h - 1)
  have hPowLeH : (2 : ℝ) ^ (h - 1) ≤ (2 : ℝ) ^ h :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le h 1)
  have hProdLe : ((2 : ℝ) ^ (h - 1)) * ε ≤ (1 : ℝ) / 256 := by
    calc
      ((2 : ℝ) ^ (h - 1)) * ε
        ≤ ((2 : ℝ) ^ h) * (1 / (256 * ((2 : ℝ) ^ h))) :=
          mul_le_mul hPowLeH hε_ub hε0 (by positivity)
      _ = (1 : ℝ) / 256 := by
          have hne : (2 : ℝ) ^ h ≠ 0 := ne_of_gt (by positivity)
          field_simp [hne]
  exact hPow1.trans (hPow2.trans (by linarith only [hProdLe]))

/-- Product expansion `(P_k u)_x * (P_k u)_y = (1 / d_k^2) * ∑ q ∈ fiber x k ×ˢ fiber y k, u q.1 * u q.2`. -/
private lemma cfgWalkAvg_mul_eq_sum_product [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (k : C) (u : V → ℝ) (x y : V) :
    cfgWalkAvg cfg k u x * cfgWalkAvg cfg k u y =
      (1 / ((cfg.valency k : ℝ) ^ 2)) *
        ∑ q ∈ cfg.fiber x k ×ˢ cfg.fiber y k, u q.1 * u q.2 := by
  unfold cfgWalkAvg
  rw [div_mul_div_comm, ← sq, one_div, inv_mul_eq_div]
  congr 1
  rw [Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  exact Finset.mul_sum (cfg.fiber y k) (fun w => u w) (u z)

/-- Exact quadratic-form adjoint identity for `cfgWalkAvg` and `multiColorWeightedWalk`. -/
private lemma quad_walk_swap_eq [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (domColor k : C)
    (hkSymm : cfg.transpose k = k) (h : ℕ) (u : V → ℝ) :
    (∑ x : V, ∑ y : V, cfgWalkAvg cfg k u x * cfgWalkAvg cfg k u y *
      (if cfg.color x y ∈ cfg.nondomColors domColor then
        (((cfg.p (cfg.color x y) k k : ℝ) / (cfg.p domColor k k : ℝ)) ^ (h - 1)) else 0)) =
    ∑ z : V, ∑ w : V, u z * u w * multiColorWeightedWalk cfg domColor k h z w := by
  let J := cfg.nondomColors domColor
  let μk : ℝ := (cfg.p domColor k k : ℝ)
  let dk2 : ℝ := (cfg.valency k : ℝ) ^ 2
  have hLHS : ∀ p : V × V,
      cfgWalkAvg cfg k u p.1 * cfgWalkAvg cfg k u p.2 *
        (if cfg.color p.1 p.2 ∈ J then
          (((cfg.p (cfg.color p.1 p.2) k k : ℝ) / μk) ^ (h - 1)) else 0) =
      ∑ q : V × V, u q.1 * u q.2 *
        ((if p.1 ∈ cfg.fiber q.1 k ∧ p.2 ∈ cfg.fiber q.2 k ∧ cfg.color p.1 p.2 ∈ J then
          (((cfg.p (cfg.color p.1 p.2) k k : ℝ) / μk) ^ (h - 1)) else 0) / dk2) := by
    intro p
    unfold cfgWalkAvg
    have hSubZ : (∑ z ∈ cfg.fiber p.1 k, u z) =
        ∑ z : V, (if p.1 ∈ cfg.fiber z k then u z else 0) := by
      rw [← Finset.sum_filter]
      congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, HomogeneousCoherentConfig.fiber]
      exact ⟨color_eq_of_transpose_eq cfg hkSymm, color_eq_of_transpose_eq cfg hkSymm⟩
    have hSubW : (∑ w ∈ cfg.fiber p.2 k, u w) =
        ∑ w : V, (if p.2 ∈ cfg.fiber w k then u w else 0) := by
      rw [← Finset.sum_filter]
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, HomogeneousCoherentConfig.fiber]
      exact ⟨color_eq_of_transpose_eq cfg hkSymm, color_eq_of_transpose_eq cfg hkSymm⟩
    rw [Fintype.sum_prod_type, hSubZ, hSubW, div_mul_div_comm, ← sq]
    change (((∑ z : V, if p.1 ∈ cfg.fiber z k then u z else 0) *
      (∑ w : V, if p.2 ∈ cfg.fiber w k then u w else 0)) / dk2) * _ = _
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    by_cases hz : p.1 ∈ cfg.fiber z k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
      by_cases hw : p.2 ∈ cfg.fiber w k
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
        by_cases hJ : cfg.color p.1 p.2 ∈ J
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hJ),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hz, hw, hJ⟩)]
          ring
        · have hNot : ¬ (p.1 ∈ cfg.fiber z k ∧ p.2 ∈ cfg.fiber w k ∧ cfg.color p.1 p.2 ∈ J) :=
            fun hAnd => hJ hAnd.2.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hJ),
            ite_eq_right_of_eq_false _ _ (eq_false hNot)]
          ring
      · have hNot : ¬ (p.1 ∈ cfg.fiber z k ∧ p.2 ∈ cfg.fiber w k ∧ cfg.color p.1 p.2 ∈ J) :=
          fun hAnd => hw hAnd.2.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hw),
          ite_eq_right_of_eq_false _ _ (eq_false hNot)]
        ring
    · have hNot : ¬ (p.1 ∈ cfg.fiber z k ∧ p.2 ∈ cfg.fiber w k ∧ cfg.color p.1 p.2 ∈ J) :=
        fun hAnd => hz hAnd.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
        ite_eq_right_of_eq_false _ _ (eq_false hNot)]
      ring
  have hProd1 : (∑ x : V, ∑ y : V, cfgWalkAvg cfg k u x * cfgWalkAvg cfg k u y *
      (if cfg.color x y ∈ cfg.nondomColors domColor then
        (((cfg.p (cfg.color x y) k k : ℝ) / (cfg.p domColor k k : ℝ)) ^ (h - 1)) else 0)) =
      ∑ p : V × V, cfgWalkAvg cfg k u p.1 * cfgWalkAvg cfg k u p.2 *
        (if cfg.color p.1 p.2 ∈ J then
          (((cfg.p (cfg.color p.1 p.2) k k : ℝ) / μk) ^ (h - 1)) else 0) :=
    (Fintype.sum_prod_type (fun p : V × V => cfgWalkAvg cfg k u p.1 * cfgWalkAvg cfg k u p.2 *
      (if cfg.color p.1 p.2 ∈ J then
        (((cfg.p (cfg.color p.1 p.2) k k : ℝ) / μk) ^ (h - 1)) else 0))).symm
  have hProd2 : (∑ z : V, ∑ w : V, u z * u w * multiColorWeightedWalk cfg domColor k h z w) =
      ∑ q : V × V, u q.1 * u q.2 * multiColorWeightedWalk cfg domColor k h q.1 q.2 :=
    (Fintype.sum_prod_type (fun q : V × V =>
      u q.1 * u q.2 * multiColorWeightedWalk cfg domColor k h q.1 q.2)).symm
  rw [hProd1]
  simp_rw [hLHS]
  rw [Finset.sum_comm, hProd2]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_div]
  dsimp only [multiColorWeightedWalk, J, μk, dk2]
  congr 2
  rw [← Finset.sum_subset (Finset.subset_univ
    ((cfg.fiber q.1 k ×ˢ cfg.fiber q.2 k).filter (fun p => cfg.color p.1 p.2 ∈ cfg.nondomColors domColor)))]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have h1 := Finset.mem_filter.1 hp
    have h2 := Finset.mem_product.1 h1.1
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h2.1, h2.2, h1.2⟩)]
  · intro p _ hpNot
    have hNot : ¬ (p.1 ∈ cfg.fiber q.1 k ∧ p.2 ∈ cfg.fiber q.2 k ∧
        cfg.color p.1 p.2 ∈ cfg.nondomColors domColor) := by
      rintro ⟨h1, h2, h3⟩
      exact hpNot (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, h3⟩)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hNot)]

/-- Pointwise capped walk mass lower bound `|V| / 2 ≤ ∑_x min((P_k u)_x, γ)` for any normalized
density `u : V → ℝ` (`∑ u = |V|`, `0 ≤ u ≤ κ |V| / r_k`) with cap `γ = 4 r_k + 2 κ / (p_k r_k)`. -/
private lemma capped_walk_sum_lb [DecidableEq C] [Nonempty V]
    (cfg : HomogeneousCoherentConfig V C) {domColor k : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hkSymm : cfg.transpose k = k)
    (hμk_pos : 1 ≤ cfg.p domColor k k)
    (hμk_ub : (cfg.p domColor k k : ℝ) ≤
      (9 : ℝ) / 8 * ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))))
    (hrk_ge1 : 1 ≤ (nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ))
    {κ : ℝ} (hκ : 1 ≤ κ)
    {u : V → ℝ} (hu_nn : ∀ x : V, 0 ≤ u x)
    (hu_sum : ∑ x : V, u x = (Fintype.card V : ℝ))
    (hu_max : ∀ x : V, u x ≤
      (κ * (Fintype.card V : ℝ)) /
        ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ))) :
    let n : ℝ := (Fintype.card V : ℝ)
    let dk : ℝ := (cfg.valency k : ℝ)
    let pk : ℝ := dk / n
    let rk : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)
    let γ : ℝ := 4 * rk + (2 * κ) / (pk * rk)
    n / 2 ≤ ∑ x : V, min (cfgWalkAvg cfg k u x) γ := by
  intro n dk pk rk γ
  let μk : ℝ := (cfg.p domColor k k : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_pos : 0 < dk := by dsimp [dk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfg.valency_pos k))
  have hpk_pos : 0 < pk := div_pos hdk_pos hn_pos
  have hμk_pos_R : 0 < μk := by dsimp [μk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hμk_pos)
  have hrk_pos : 0 < rk := lt_of_lt_of_le (by norm_num) hrk_ge1
  have hγ_pos : 0 < γ := by
    have : 0 < (2 * κ) / (pk * rk) := div_pos (by linarith only [hκ]) (mul_pos hpk_pos hrk_pos)
    dsimp [γ]; linarith only [hrk_pos, this]
  let g : V → ℝ := fun x => cfgWalkAvg cfg k u x
  let ghat : V → ℝ := fun x => min (g x) γ
  have hSumG : ∑ x : V, g x = n := by
    dsimp [g]; rw [sum_cfgWalkAvg_eq cfg hkSymm u, hu_sum]
  have hGSqSum : ∑ x : V, (g x) ^ 2 ≤ (γ / 2) * n := by
    have hExpand : ∑ x : V, (g x) ^ 2 =
        (∑ p : V × V,
          (((cfg.fiber p.1 k ∩ cfg.fiber p.2 k).card : ℕ) : ℝ) * (u p.1 * u p.2)) /
          (dk ^ 2) := by
      have hEachX : ∀ x : V, (g x) ^ 2 =
          (∑ p : V × V,
            if x ∈ cfg.fiber p.1 k ∧ x ∈ cfg.fiber p.2 k then u p.1 * u p.2 else 0) /
            (dk ^ 2) := by
        intro x
        dsimp [g, cfgWalkAvg]
        rw [div_pow]
        congr 1
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        rw [← Finset.sum_subset (Finset.subset_univ (cfg.fiber x k))]
        · refine Finset.sum_congr rfl fun z hz => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (cfg.fiber x k))]
          · refine Finset.sum_congr rfl fun w hw => ?_
            have hzx : x ∈ cfg.fiber z k := Finset.mem_filter.2 ⟨Finset.mem_univ x,
              color_eq_of_transpose_eq cfg hkSymm (Finset.mem_filter.1 hz).2⟩
            have hwx : x ∈ cfg.fiber w k := Finset.mem_filter.2 ⟨Finset.mem_univ x,
              color_eq_of_transpose_eq cfg hkSymm (Finset.mem_filter.1 hw).2⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hzx, hwx⟩)]
          · intro w _ hwNot
            have hNot : ¬ (x ∈ cfg.fiber z k ∧ x ∈ cfg.fiber w k) := by
              rintro ⟨_, hwx⟩
              exact hwNot (Finset.mem_filter.2 ⟨Finset.mem_univ w,
                color_eq_of_transpose_eq cfg hkSymm (Finset.mem_filter.1 hwx).2⟩)
            rw [ite_eq_right_of_eq_false _ _ (eq_false hNot)]
        · intro z _ hzNot
          refine Finset.sum_eq_zero fun w _ => ?_
          have hNot : ¬ (x ∈ cfg.fiber z k ∧ x ∈ cfg.fiber w k) := by
            rintro ⟨hzx, _⟩
            exact hzNot (Finset.mem_filter.2 ⟨Finset.mem_univ z,
              color_eq_of_transpose_eq cfg hkSymm (Finset.mem_filter.1 hzx).2⟩)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hNot)]
      simp_rw [hEachX, ← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
      have hEqF : Finset.univ.filter (fun x => x ∈ cfg.fiber p.1 k ∧ x ∈ cfg.fiber p.2 k) =
          cfg.fiber p.1 k ∩ cfg.fiber p.2 k := by ext x; simp
      rw [hEqF, Finset.sum_const, nsmul_eq_mul]
    rw [hExpand, div_le_iff₀ (pow_pos hdk_pos 2)]
    have hMaxOvLe : (maxInOverlap cfg k : ℝ) ≤ (2 * rk * (dk ^ 2)) / n := by
      rw [maxInOverlap_eq_max_dom_nondom cfg hDomNe hkSymm]
      have hΛ_eq : (nondomMaxOverlap cfg domColor k : ℝ) = μk * rk := by
        dsimp [rk, μk]; rw [mul_div_cancel₀ _ (ne_of_gt hμk_pos_R)]
      have hMaxR : ((max (cfg.p domColor k k) (nondomMaxOverlap cfg domColor k) : ℕ) : ℝ) ≤
          μk * rk := by
        rw [Nat.cast_max, hΛ_eq]
        refine max_le ?_ le_rfl
        have : 1 * μk ≤ rk * μk := mul_le_mul_of_nonneg_right hrk_ge1 (le_of_lt hμk_pos_R)
        linarith only [this]
      have hμ2 : μk ≤ 2 * ((dk ^ 2) / n) := by
        have hEq : dk * pk = (dk ^ 2) / n := by dsimp [pk]; ring
        rw [hEq] at hμk_ub
        have hnn : 0 ≤ (dk ^ 2) / n := by positivity
        linarith only [hμk_ub, hnn]
      calc
        ((max (cfg.p domColor k k) (nondomMaxOverlap cfg domColor k) : ℕ) : ℝ)
          ≤ μk * rk := hMaxR
        _ ≤ (2 * ((dk ^ 2) / n)) * rk := mul_le_mul_of_nonneg_right hμ2 (le_of_lt hrk_pos)
        _ = (2 * rk * (dk ^ 2)) / n := by ring
    have hEachPair : ∀ p : V × V,
        (((cfg.fiber p.1 k ∩ cfg.fiber p.2 k).card : ℕ) : ℝ) * (u p.1 * u p.2) ≤
        (if p.1 = p.2 then dk * (u p.1 * u p.2) else 0) +
          ((2 * rk * (dk ^ 2)) / n) * (u p.1 * u p.2) := by
      intro p
      have hff_nn : 0 ≤ u p.1 * u p.2 := mul_nonneg (hu_nn p.1) (hu_nn p.2)
      by_cases hEqP : p.1 = p.2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hEqP)]
        have hCardEq : (cfg.fiber p.1 k ∩ cfg.fiber p.2 k).card = cfg.valency k := by
          rw [hEqP, Finset.inter_self, cfg.card_fiber p.2 k]
        rw [hCardEq]
        have hExtra : 0 ≤ ((2 * rk * (dk ^ 2)) / n) * (u p.1 * u p.2) := by positivity
        dsimp [dk]; linarith only [hExtra]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hEqP), zero_add]
        have hOv : (cfg.fiber p.1 k ∩ cfg.fiber p.2 k).card ≤ maxInOverlap cfg k := by
          have h1 := card_fiber_transpose_inter_le_maxInOverlap cfg k hEqP
          rwa [hkSymm] at h1
        have hOvR : (((cfg.fiber p.1 k ∩ cfg.fiber p.2 k).card : ℕ) : ℝ) ≤
            (2 * rk * (dk ^ 2)) / n := (by exact_mod_cast hOv : _ ≤ (maxInOverlap cfg k : ℝ)).trans hMaxOvLe
        exact mul_le_mul_of_nonneg_right hOvR hff_nn
    have hDiagPart : (∑ p : V × V, if p.1 = p.2 then dk * (u p.1 * u p.2) else 0) ≤
        ((κ / (pk * rk)) * n) * (dk ^ 2) := by
      rw [Fintype.sum_prod_type]
      have hRow : ∀ z : V, (∑ w : V, if z = w then dk * (u z * u w) else 0) =
          dk * (u z * u z) := fun z => by simp
      simp_rw [hRow, ← Finset.mul_sum]
      have hEachZ : ∀ z : V, u z * u z ≤ ((κ * n) / rk) * u z :=
        fun z => mul_le_mul_of_nonneg_right (hu_max z) (hu_nn z)
      calc
        dk * ∑ z : V, u z * u z
          ≤ dk * ∑ z : V, ((κ * n) / rk) * u z :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hEachZ z) (le_of_lt hdk_pos)
        _ = dk * (((κ * n) / rk) * ∑ z : V, u z) := by rw [← Finset.mul_sum]
        _ = dk * (((κ * n) / rk) * n) := by rw [hu_sum]
        _ = ((κ / (pk * rk)) * n) * (dk ^ 2) := by
            dsimp [pk, n]
            have hne1 : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hn_pos
            have hne2 : dk ≠ 0 := ne_of_gt hdk_pos
            have hne3 : rk ≠ 0 := ne_of_gt hrk_pos
            field_simp [hne1, hne2, hne3]
    have hOffPart : (∑ p : V × V, ((2 * rk * (dk ^ 2)) / n) * (u p.1 * u p.2)) =
        (2 * rk * n) * (dk ^ 2) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      have hFactorSum : (∑ z : V, ∑ w : V, u z * u w) =
          (∑ z : V, u z) * (∑ w : V, u w) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
      rw [hFactorSum, hu_sum]
      dsimp [n]
      have hne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hne]
    calc
      (∑ p : V × V, (((cfg.fiber p.1 k ∩ cfg.fiber p.2 k).card : ℕ) : ℝ) * (u p.1 * u p.2))
        ≤ (∑ p : V × V, if p.1 = p.2 then dk * (u p.1 * u p.2) else 0) +
            (∑ p : V × V, ((2 * rk * (dk ^ 2)) / n) * (u p.1 * u p.2)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun p _ => hEachPair p
      _ ≤ ((κ / (pk * rk)) * n) * (dk ^ 2) + (2 * rk * n) * (dk ^ 2) := by
          linarith only [hDiagPart, hOffPart]
      _ = (γ / 2) * n * (dk ^ 2) := by dsimp [γ]; ring
  have hDiffPt : ∀ x : V, g x - ghat x ≤ ((g x) ^ 2) / γ := by
    intro x
    dsimp [ghat]
    by_cases hle : g x ≤ γ
    · rw [min_eq_left hle, sub_self]
      exact div_nonneg (sq_nonneg _) (le_of_lt hγ_pos)
    · have hgt : γ < g x := not_le.1 hle
      rw [min_eq_right (le_of_lt hgt), le_div_iff₀ hγ_pos]
      nlinarith only [hgt, hγ_pos, sq (g x)]
  have hSumDiff : n - ∑ x : V, ghat x ≤ n / 2 := by
    calc
      n - ∑ x : V, ghat x
        = ∑ x : V, (g x - ghat x) := by rw [Finset.sum_sub_distrib, hSumG]
      _ ≤ ∑ x : V, ((g x) ^ 2) / γ := Finset.sum_le_sum fun x _ => hDiffPt x
      _ = (∑ x : V, (g x) ^ 2) / γ := (Finset.sum_div _ _ _).symm
      _ ≤ ((γ / 2) * n) / γ := div_le_div_of_nonneg_right hGSqSum (le_of_lt hγ_pos)
      _ = n / 2 := by
          have hne : γ ≠ 0 := ne_of_gt hγ_pos
          field_simp [hne]
  dsimp [ghat, g] at hSumDiff
  linarith only [hSumDiff]

/-- Pair inclusion probability ratio bound for a uniform `(h - 1)`-tuple `w : Fin (h - 1) → V`. -/
private lemma tuple_pair_inclusion_ratio_le [DecidableEq C] [Nonempty V]
    (cfg : HomogeneousCoherentConfig V C) {domColor k : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (h : ℕ)
    (hμk_pos : 1 ≤ cfg.p domColor k k)
    (hDomMargin : (512 * (2 ^ h) : ℝ) * ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ))
    {x y : V} (hne : x ≠ y) :
    let pk : ℝ := (cfg.valency k : ℝ) / (Fintype.card V : ℝ)
    let μk : ℝ := (cfg.p domColor k k : ℝ)
    (finProbUniform (Fin (h - 1) → V)).expect (fun w =>
      if x ∈ tupleFiberInter cfg k w ∧ y ∈ tupleFiberInter cfg k w
      then (1 : ℝ) else 0) / (pk ^ (2 * (h - 1))) ≤
    (1 + (1 : ℝ) / 256) +
      (if cfg.color x y ∈ cfg.nondomColors domColor then
        2 * (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0) := by
  intro pk μk
  let n : ℝ := (Fintype.card V : ℝ)
  let J := cfg.nondomColors domColor
  let μ_tup := finProbUniform (Fin (h - 1) → V)
  have hμk_pos_R : 0 < μk := by dsimp [μk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hμk_pos)
  have hDomRatioPow := dom_prob_ratio_pow_le cfg hDomNe hDomSymm hk hkSymm h hDomMargin
  have hProbEq : μ_tup.expect (fun w =>
      if x ∈ tupleFiberInter cfg k w ∧ y ∈ tupleFiberInter cfg k w
      then (1 : ℝ) else 0) =
      (((cfg.p (cfg.color x y) k k : ℝ) / n) ^ (h - 1)) := by
    have hIff : (fun w : Fin (h - 1) → V =>
        if x ∈ tupleFiberInter cfg k w ∧ y ∈ tupleFiberInter cfg k w
        then (1 : ℝ) else 0) =
        (fun w => if (∀ i : Fin (h - 1), w i ∈ cfg.fiber x k ∩ cfg.fiber y k)
          then (1 : ℝ) else 0) := by
      ext w
      have hEquiv : (x ∈ tupleFiberInter cfg k w ∧ y ∈ tupleFiberInter cfg k w) ↔
          (∀ i : Fin (h - 1), w i ∈ cfg.fiber x k ∩ cfg.fiber y k) := by
        simp only [mem_tupleFiberInter_iff cfg hkSymm, Finset.mem_inter]
        exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun hall => ⟨fun i => (hall i).1, fun i => (hall i).2⟩⟩
      exact ite_congr (propext hEquiv) (fun _ => rfl) (fun _ => rfl)
    rw [hIff, uniform_tuple_mem_prob (h - 1) (cfg.fiber x k ∩ cfg.fiber y k)]
    have hCardInter := card_fiber_transpose_inter_eq cfg k x y
    rw [hkSymm] at hCardInter
    rw [hCardInter]
  change μ_tup.expect _ / _ ≤ _
  rw [hProbEq]
  have hPowRewrite : (((cfg.p (cfg.color x y) k k : ℝ) / n) ^ (h - 1)) / (pk ^ (2 * (h - 1))) =
      ((((cfg.p (cfg.color x y) k k : ℝ) / n) / (pk ^ 2)) ^ (h - 1)) := by
    rw [pow_mul, ← div_pow]
  rw [hPowRewrite]
  by_cases hdom : cfg.color x y = domColor
  · have hNotJ : cfg.color x y ∉ J := fun hJ =>
      ((cfg.mem_nondomColors_iff domColor _).1 hJ).1 hdom
    change _ ≤ _ + (if cfg.color x y ∈ J then _ else 0)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hNotJ), add_zero, hdom]
    exact hDomRatioPow
  · have hnd : cfg.color x y ≠ cfg.diagColor :=
      fun h => hne ((cfg.color_diag_iff x y).1 h)
    have hInJ : cfg.color x y ∈ J := (cfg.mem_nondomColors_iff domColor _).2 ⟨hdom, hnd⟩
    change _ ≤ _ + (if cfg.color x y ∈ J then _ else 0)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hInJ)]
    have hSplit : (((cfg.p (cfg.color x y) k k : ℝ) / n) / (pk ^ 2)) ^ (h - 1) =
        (((μk / n) / (pk ^ 2)) ^ (h - 1)) *
          (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) := by
      rw [← mul_pow]
      congr 1
      have hμ_ne : μk ≠ 0 := ne_of_gt hμk_pos_R
      field_simp [hμ_ne]
    rw [hSplit]
    have hLe2 : ((μk / n) / (pk ^ 2)) ^ (h - 1) ≤ 2 :=
      hDomRatioPow.trans (by norm_num)
    have hTerm2 : (((μk / n) / (pk ^ 2)) ^ (h - 1)) *
        (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) ≤
        2 * (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) :=
      mul_le_mul_of_nonneg_right hLe2
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)) _)
    linarith only [hTerm2]

/-- One general-`h` multi-color capped neighbor-averaging step (combining Novotný,
`arXiv:2612.29404`, Lemma 7.2 and one step of the pair recurrence in Lemma 7.3):
caps `g = P_k f` at `γ = 4 r_k + 2 κ / (p_k r_k)`, intersects with `U = ⋂_{i < h - 1} 𝔛_k(w_i)`
for uniform `w : Fin (h - 1) → V`, conditions on `|V| / 4 ≤ ∑ f̃ ≤ 2 |V|` (probability `≥ 1 / 2`
pointwise in `ω`), and contracts neighbor-average correlation `Q` to
`2048 * U₀^2 * κ'^2 + (64 * A₀ * (p_k * r_k)) * Q`. -/
private lemma capped_averaging_step_h {Ω : Type u} [Fintype Ω] [LinearOrder C] [Nonempty V]
    (μ : FinProb Ω)
    (cfg : HomogeneousCoherentConfig V C) {domColor k : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    {h A₀ : ℕ} (hh : 2 ≤ h) (hA₀ : 1 ≤ A₀)
    (hValSq : (Fintype.card V : ℝ) ≤ 2 * ((cfg.valency k : ℝ) ^ 2))
    (hBalK : cfg.nondomDeg domColor ≤ A₀ * cfg.valency k)
    (hDomMargin : (512 * (2 ^ h) : ℝ) * ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ))
    (hμk_pos : 1 ≤ cfg.p domColor k k)
    (hμk_ub : (cfg.p domColor k k : ℝ) ≤
      (9 : ℝ) / 8 * ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))))
    (hWinLB : 1 / (A₀ : ℝ) ≤
      (Fintype.card V : ℝ) * (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) ^ h))
    (hPhi : multiColorWeightedCorr cfg domColor k h ≤
      (A₀ : ℝ) * ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)))
    (hPR2 : ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
      (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) ≤ (A₀ : ℝ))
    (hWalkOff : ∀ z w : V, z ≠ w →
      multiColorWeightedWalk cfg domColor k h z w ≤
        (A₀ : ℝ) * (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
          ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ))))
    {k_step : ℕ} {stepPins : Ω → List V} {f : Ω → V → ℝ}
    (hPins : ∀ ω : Ω, (stepPins ω).length ≤ k_step)
    (hf : IsRandomCfgDensity cfg stepPins f)
    {κ φ Q : ℝ} (hκ : 1 ≤ κ) (hφ_pos : 0 < φ)
    (hφ_le_rk : φ ≤ (nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ))
    (hQ : 0 ≤ Q)
    (hVarSmall1 : (10 * (((A₀ + 2) * (2 ^ h) : ℕ) : ℝ) ^ 2 * κ) /
      ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ≤ (1 : ℝ) / 128)
    (hVarSmall2 : 2 * (A₀ : ℝ) *
      (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
        ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ))) ≤ (1 : ℝ) / 128)
    (hMean : ∀ x : V, μ.expect (fun ω => f ω x) ≤ κ)
    (hMax : ∀ (ω : Ω) (x : V), f ω x ≤
      (κ * (Fintype.card V : ℝ)) /
        ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)))
    (hPos : ∀ (ω : Ω) (x : V), 0 < f ω x → φ * (cfg.valency k : ℝ) ≤ f ω x)
    (hPair : ∀ x y : V, x ≠ y →
      μ.expect (fun ω => cfgWalkAvg cfg k (f ω) x * cfgWalkAvg cfg k (f ω) y) ≤ Q) :
    let n : ℝ := (Fintype.card V : ℝ)
    let dk : ℝ := (cfg.valency k : ℝ)
    let pk : ℝ := dk / n
    let μk : ℝ := (cfg.p domColor k k : ℝ)
    let rk : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) / μk
    let U₀ : ℝ := (((A₀ + 2) * (2 ^ h) : ℕ) : ℝ)
    let κ' : ℝ := (U₀ ^ 3) * κ
    let φ' : ℝ := φ / (2 * (n * (pk ^ h)))
    let Q' : ℝ := (2048 * (U₀ ^ 2)) * (κ' ^ 2) + (64 * (A₀ : ℝ) * (pk * rk)) * Q
    ∃ (Ω' : Type u) (_ : Fintype Ω') (μ' : FinProb Ω')
      (stepPins' : Ω' → List V) (f' : Ω' → V → ℝ),
      (∀ ω' : Ω', (stepPins' ω').length ≤ k_step + (h - 1)) ∧
      IsRandomCfgDensity cfg stepPins' f' ∧
      (∀ x : V, μ'.expect (fun ω' => f' ω' x) ≤ κ') ∧
      (∀ (ω' : Ω') (x : V), f' ω' x ≤ (κ' * n) / rk) ∧
      (∀ (ω' : Ω') (x : V), 0 < f' ω' x → φ' * dk ≤ f' ω' x) ∧
      (∀ x y : V, x ≠ y →
        μ'.expect (fun ω' => cfgWalkAvg cfg k (f' ω') x * cfgWalkAvg cfg k (f' ω') y) ≤ Q') := by
  intro n dk pk μk rk U₀ κ' φ' Q'
  let J := cfg.nondomColors domColor
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_pos : 0 < dk := by dsimp [dk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfg.valency_pos k))
  have hpk_pos : 0 < pk := div_pos hdk_pos hn_pos
  have hμk_pos_R : 0 < μk := by dsimp [μk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hμk_pos)
  have hrk_pos : 0 < rk := lt_of_lt_of_le hφ_pos hφ_le_rk
  have hA₀_ge1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀
  have hU₀_ge12 : (12 : ℝ) ≤ U₀ := by
    dsimp [U₀]
    have h1 : 3 ≤ A₀ + 2 := by omega
    have h2 : 4 ≤ 2 ^ h := by
      have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
      omega
    exact_mod_cast (Nat.mul_le_mul h1 h2)
  have hA_le_U : (A₀ : ℝ) ≤ U₀ := by
    dsimp [U₀]
    have : A₀ * 1 ≤ (A₀ + 2) * (2 ^ h) :=
      Nat.mul_le_mul (by omega) (Nat.one_le_pow h 2 (by decide))
    rw [Nat.mul_one] at this
    exact_mod_cast this
  -- Require `1 ≤ rk`: if `rk < 1` then `10 * U₀^2 * κ / rk > 1440 > 1/96`, contradicting `hVarSmall1`!
  have hrk_ge1 : 1 ≤ rk := by
    have h1 : 10 * (U₀ ^ 2) * κ ≤ (1 / 128 : ℝ) * rk :=
      (div_le_iff₀ hrk_pos).1 hVarSmall1
    have h2 : (1440 : ℝ) ≤ 10 * (U₀ ^ 2) * κ := by
      have hU2 : (144 : ℝ) ≤ U₀ ^ 2 := by nlinarith only [hU₀_ge12]
      nlinarith only [hU2, hκ]
    linarith only [h1, h2]
  -- Define `g`, cap `γ = 4 * rk + 2 * κ / (pk * rk)`, and `ghat = min g γ`.
  let γ : ℝ := 4 * rk + (2 * κ) / (pk * rk)
  have hγ_pos : 0 < γ := by
    have : 0 < (2 * κ) / (pk * rk) := div_pos (by linarith only [hκ]) (mul_pos hpk_pos hrk_pos)
    dsimp [γ]; linarith only [hrk_pos, this]
  have hγ_ub : γ ≤ (6 * (A₀ : ℝ) * κ) / (pk * rk) := by
    dsimp [γ]
    have hrk_le : rk ≤ (A₀ : ℝ) / (pk * rk) := by
      rw [le_div_iff₀ (mul_pos hpk_pos hrk_pos)]
      have hEq : rk * (pk * rk) = pk * (rk ^ 2) := by ring
      rw [hEq]; exact hPR2
    calc
      4 * rk + (2 * κ) / (pk * rk)
        ≤ 4 * ((A₀ : ℝ) / (pk * rk)) + (2 * κ) / (pk * rk) := by linarith only [hrk_le]
      _ = (4 * (A₀ : ℝ) + 2 * κ) / (pk * rk) := by ring
      _ ≤ (6 * (A₀ : ℝ) * κ) / (pk * rk) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt (mul_pos hpk_pos hrk_pos))
          nlinarith only [hA₀_ge1, hκ]
  let g : Ω → V → ℝ := fun ω x => cfgWalkAvg cfg k (f ω) x
  let ghat : Ω → V → ℝ := fun ω x => min (g ω x) γ
  have hghat_nn : ∀ (ω : Ω) (x : V), 0 ≤ ghat ω x :=
    fun ω x => le_min (cfgWalkAvg_nonneg cfg k (hf.nonneg ω) x) (le_of_lt hγ_pos)
  have hghat_le_g : ∀ (ω : Ω) (x : V), ghat ω x ≤ g ω x := fun _ _ => min_le_left _ _
  have hghat_le_γ : ∀ (ω : Ω) (x : V), ghat ω x ≤ γ := fun _ _ => min_le_right _ _
  -- Show `(1 / 2) * n ≤ ∑ x, ghat ω x ≤ n` for every `ω : Ω`.
  have hSumG : ∀ ω : Ω, ∑ x : V, g ω x = n := by
    intro ω; dsimp [g]; rw [sum_cfgWalkAvg_eq cfg hkSymm (f ω), hf.sum_eq ω]
  have hSumGhatUB : ∀ ω : Ω, ∑ x : V, ghat ω x ≤ n :=
    fun ω => (Finset.sum_le_sum fun x _ => hghat_le_g ω x).trans (le_of_eq (hSumG ω))
  have hSumGhatLB : ∀ ω : Ω, n / 2 ≤ ∑ x : V, ghat ω x := fun ω =>
    capped_walk_sum_lb cfg hDomNe hkSymm hμk_pos hμk_ub hrk_ge1 hκ
      (hf.nonneg ω) (hf.sum_eq ω) (hMax ω)
  -- Now draw `w : Fin (h - 1) → V` uniformly and form `ftilde ω w x`.
  let μ_tup := finProbUniform (Fin (h - 1) → V)
  let Ω₀ := Ω × (Fin (h - 1) → V)
  let μ₀ : FinProb Ω₀ := finProbProd μ μ_tup
  let ftilde : Ω → (Fin (h - 1) → V) → V → ℝ := fun ω w x =>
    if x ∈ tupleFiberInter cfg k w then (ghat ω x) / (pk ^ (h - 1)) else 0
  let mass : Ω → (Fin (h - 1) → V) → ℝ := fun ω w => ∑ x : V, ftilde ω w x
  have hftilde_nn : ∀ (ω : Ω) (w : Fin (h - 1) → V) (x : V), 0 ≤ ftilde ω w x := by
    intro ω w x
    dsimp [ftilde]
    by_cases hx : x ∈ tupleFiberInter cfg k w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
      exact div_nonneg (hghat_nn ω x) (pow_nonneg (le_of_lt hpk_pos) _)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
  have hMassMean : ∀ ω : Ω, μ_tup.expect (fun w => mass ω w) = ∑ x : V, ghat ω x := by
    intro ω
    dsimp [mass]
    rw [μ_tup.expect_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : (fun w : Fin (h - 1) → V => ftilde ω w x) =
        fun w => ((ghat ω x) / (pk ^ (h - 1))) *
          (if (∀ i : Fin (h - 1), w i ∈ cfg.fiber x k) then (1 : ℝ) else 0) := by
      ext w
      dsimp [ftilde]
      have hiff := mem_tupleFiberInter_iff cfg hkSymm w x
      by_cases hx : x ∈ tupleFiberInter cfg k w
      · have hx' := hiff.1 hx
        rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hx'), mul_one]
      · have hx' : ¬ ∀ i : Fin (h - 1), w i ∈ cfg.fiber x k := fun h => hx (hiff.2 h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hx'), mul_zero]
    rw [h1, μ_tup.expect_const_mul, uniform_tuple_mem_prob (h - 1) (cfg.fiber x k), cfg.card_fiber x k]
    have hne : pk ^ (h - 1) ≠ 0 := ne_of_gt (pow_pos hpk_pos _)
    dsimp [pk, dk, n] at hne ⊢
    exact div_mul_cancel₀ _ hne
  have hPairTup : ∀ x y : V, x ≠ y →
      μ_tup.expect (fun w =>
        if x ∈ tupleFiberInter cfg k w ∧ y ∈ tupleFiberInter cfg k w
        then (1 : ℝ) else 0) / (pk ^ (2 * (h - 1))) ≤
      (1 + (1 : ℝ) / 256) +
        (if cfg.color x y ∈ J then
          2 * (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0) :=
    fun x y hne => tuple_pair_inclusion_ratio_le cfg hDomNe hDomSymm hk hkSymm h hμk_pos hDomMargin hne
  -- Quadratic form identity: `∑ x, ∑ y, g x * g y * 1_{c(x,y) ∈ J} * (p/μ)^(h-1) = ∑ z, ∑ w, f z * f w * 𝒦_h(z, w)`.
  have hQuadWalk : ∀ ω : Ω,
      (∑ x : V, ∑ y : V, ghat ω x * ghat ω y *
        (if cfg.color x y ∈ J then
          (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0)) ≤
      ∑ z : V, ∑ w : V, f ω z * f ω w * multiColorWeightedWalk cfg domColor k h z w := by
    intro ω
    have hStep1 : (∑ x : V, ∑ y : V, ghat ω x * ghat ω y *
        (if cfg.color x y ∈ J then
          (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0)) ≤
        ∑ x : V, ∑ y : V, g ω x * g ω y *
          (if cfg.color x y ∈ J then
            (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ ?_
      · exact mul_le_mul (hghat_le_g ω x) (hghat_le_g ω y) (hghat_nn ω y)
          (cfgWalkAvg_nonneg cfg k (hf.nonneg ω) x)
      · by_cases hJ : cfg.color x y ∈ J
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hJ)]
          exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)) _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hJ)]
    refine hStep1.trans (le_of_eq ?_)
    exact quad_walk_swap_eq cfg domColor k hkSymm h (f ω)
  -- Conditional Chebyshev variance bound `μ_tup.expect ((mass ω w - ∑ ghat ω)^2) ≤ (1 / 32) * n^2`.
  have hCondVar : ∀ ω : Ω,
      μ_tup.expect (fun w => (mass ω w - ∑ x : V, ghat ω x) ^ 2) ≤ (1 : ℝ) / 32 * (n ^ 2) := by
    intro ω
    have hVarEq : μ_tup.expect (fun w => (mass ω w - ∑ x : V, ghat ω x) ^ 2) =
        μ_tup.expect (fun w => (mass ω w) ^ 2) - ((∑ x : V, ghat ω x) ^ 2) := by
      let mbar := ∑ x : V, ghat ω x
      have h1 : (fun w : Fin (h - 1) → V => (mass ω w - mbar) ^ 2) =
          fun w => (mass ω w) ^ 2 + ((-2 * mbar) * mass ω w + mbar ^ 2) := by ext w; ring
      rw [h1, μ_tup.expect_add, μ_tup.expect_add, μ_tup.expect_const_mul, μ_tup.expect_const,
        hMassMean ω]
      ring
    rw [hVarEq]
    -- Expand `μ_tup.expect ((mass ω w)^2)`.
    have hMassSq : μ_tup.expect (fun w => (mass ω w) ^ 2) ≤
        (∑ x : V, ((ghat ω x) ^ 2) / (pk ^ (h - 1))) +
        (1 + (1 : ℝ) / 256) * ((∑ x : V, ghat ω x) ^ 2) +
        2 * (∑ x : V, ∑ y : V, ghat ω x * ghat ω y *
          (if cfg.color x y ∈ J then
            (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0)) := by
      have hSqSum : ∀ w : Fin (h - 1) → V,
          (mass ω w) ^ 2 = ∑ x : V, ∑ y : V, ftilde ω w x * ftilde ω w y := by
        intro w; dsimp [mass]; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      simp_rw [hSqSum]
      rw [μ_tup.expect_sum]
      simp_rw [μ_tup.expect_sum]
      -- Bound each `(x, y)` term!
      have hTermXY : ∀ x y : V,
          μ_tup.expect (fun w => ftilde ω w x * ftilde ω w y) ≤
          (if x = y then ((ghat ω x) ^ 2) / (pk ^ (h - 1)) else 0) +
          (1 + (1 : ℝ) / 256) * (ghat ω x * ghat ω y) +
          2 * (ghat ω x * ghat ω y *
            (if cfg.color x y ∈ J then
              (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0)) := by
        intro x y
        by_cases hxy : x = y
        · subst hxy
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          have hDiagEq : μ_tup.expect (fun w => ftilde ω w x * ftilde ω w x) =
              ((ghat ω x) ^ 2) / (pk ^ (h - 1)) := by
            have h1 : (fun w : Fin (h - 1) → V => ftilde ω w x * ftilde ω w x) =
                fun w => (((ghat ω x) ^ 2) / (pk ^ (2 * (h - 1)))) *
                  (if (∀ i : Fin (h - 1), w i ∈ cfg.fiber x k) then (1 : ℝ) else 0) := by
              ext w
              dsimp [ftilde]
              have hiff := mem_tupleFiberInter_iff cfg hkSymm w x
              by_cases hx : x ∈ tupleFiberInter cfg k w
              · have hx' := hiff.1 hx
                rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hx')]
                rw [mul_one, div_mul_div_comm, ← sq, ← pow_two, ← pow_mul, mul_comm 2 (h - 1)]
              · have hx' : ¬ ∀ i : Fin (h - 1), w i ∈ cfg.fiber x k := fun h => hx (hiff.2 h)
                rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
                  ite_eq_right_of_eq_false _ _ (eq_false hx'), mul_zero, mul_zero]
            rw [h1, μ_tup.expect_const_mul, uniform_tuple_mem_prob (h - 1) (cfg.fiber x k),
              cfg.card_fiber x k]
            change (((ghat ω x) ^ 2) / (pk ^ (2 * (h - 1)))) * (pk ^ (h - 1)) = _
            have hPow2 : pk ^ (2 * (h - 1)) = (pk ^ (h - 1)) * (pk ^ (h - 1)) := by
              rw [two_mul, pow_add]
            rw [hPow2]
            have hne : pk ^ (h - 1) ≠ 0 := ne_of_gt (pow_pos hpk_pos _)
            field_simp [hne]
          rw [hDiagEq]
          have hgg_nn : 0 ≤ ghat ω x * ghat ω x := mul_nonneg (hghat_nn ω x) (hghat_nn ω x)
          have hNotJ : cfg.color x x ∉ J := by
            rw [(cfg.color_diag_iff x x).2 rfl]
            exact cfg.diagColor_not_mem_nondomColors domColor
          rw [ite_eq_right_of_eq_false _ _ (eq_false hNotJ), mul_zero, mul_zero, add_zero]
          linarith only [hgg_nn]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy), zero_add]
          have hOffEq : μ_tup.expect (fun w => ftilde ω w x * ftilde ω w y) =
              (ghat ω x * ghat ω y) *
                (μ_tup.expect (fun w =>
                  if x ∈ tupleFiberInter cfg k w ∧ y ∈ tupleFiberInter cfg k w
                  then (1 : ℝ) else 0) / (pk ^ (2 * (h - 1)))) := by
            have h1 : (fun w : Fin (h - 1) → V => ftilde ω w x * ftilde ω w y) =
                fun w => ((ghat ω x * ghat ω y) / (pk ^ (2 * (h - 1)))) *
                  (if x ∈ tupleFiberInter cfg k w ∧ y ∈ tupleFiberInter cfg k w
                   then (1 : ℝ) else 0) := by
              ext w
              dsimp [ftilde]
              by_cases hx : x ∈ tupleFiberInter cfg k w <;>
                by_cases hy : y ∈ tupleFiberInter cfg k w
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hx),
                  ite_eq_left_of_eq_true _ _ (eq_true hy),
                  ite_eq_left_of_eq_true _ _ (eq_true ⟨hx, hy⟩),
                  mul_one, div_mul_div_comm, ← pow_add, ← two_mul]
              · have hNot : ¬ (x ∈ tupleFiberInter cfg k w ∧ y ∈ tupleFiberInter cfg k w) :=
                  fun hAnd => hy hAnd.2
                rw [ite_eq_left_of_eq_true _ _ (eq_true hx),
                  ite_eq_right_of_eq_false _ _ (eq_false hy),
                  ite_eq_right_of_eq_false _ _ (eq_false hNot)]
                ring
              · have hNot : ¬ (x ∈ tupleFiberInter cfg k w ∧ y ∈ tupleFiberInter cfg k w) :=
                  fun hAnd => hx hAnd.1
                rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
                  ite_eq_right_of_eq_false _ _ (eq_false hNot)]
                ring
              · have hNot : ¬ (x ∈ tupleFiberInter cfg k w ∧ y ∈ tupleFiberInter cfg k w) :=
                  fun hAnd => hx hAnd.1
                rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
                  ite_eq_right_of_eq_false _ _ (eq_false hNot)]
                ring
            rw [h1, μ_tup.expect_const_mul]
            ring
          rw [hOffEq]
          have hgg_nn : 0 ≤ ghat ω x * ghat ω y := mul_nonneg (hghat_nn ω x) (hghat_nn ω y)
          have hMul := mul_le_mul_of_nonneg_left (hPairTup x y hxy) hgg_nn
          have hRing : (ghat ω x * ghat ω y) *
              ((1 + (1 : ℝ) / 256) +
                (if cfg.color x y ∈ J then
                  2 * (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0)) =
              (1 + (1 : ℝ) / 256) * (ghat ω x * ghat ω y) +
                2 * (ghat ω x * ghat ω y *
                  (if cfg.color x y ∈ J then
                    (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0)) := by
            by_cases hJ : cfg.color x y ∈ J
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hJ),
                ite_eq_left_of_eq_true _ _ (eq_true hJ)]; ring
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hJ),
                ite_eq_right_of_eq_false _ _ (eq_false hJ)]; ring
          exact hMul.trans (le_of_eq hRing)
      calc
        (∑ x : V, ∑ y : V, μ_tup.expect (fun w => ftilde ω w x * ftilde ω w y))
          ≤ ∑ x : V, ∑ y : V,
              ((if x = y then ((ghat ω x) ^ 2) / (pk ^ (h - 1)) else 0) +
                (1 + (1 : ℝ) / 256) * (ghat ω x * ghat ω y) +
                2 * (ghat ω x * ghat ω y *
                  (if cfg.color x y ∈ J then
                    (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0))) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hTermXY x y
        _ = (∑ x : V, ((ghat ω x) ^ 2) / (pk ^ (h - 1))) +
            (1 + (1 : ℝ) / 256) * ((∑ x : V, ghat ω x) ^ 2) +
            2 * (∑ x : V, ∑ y : V, ghat ω x * ghat ω y *
              (if cfg.color x y ∈ J then
                (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0)) := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · congr 1
              · refine Finset.sum_congr rfl fun x _ => by simp
              · simp_rw [← Finset.mul_sum]
                congr 1
                rw [sq, ← Finset.sum_mul]
            · simp_rw [← Finset.mul_sum]
    -- Bound the 3 excess variance pieces!
    have hV1 : (∑ x : V, ((ghat ω x) ^ 2) / (pk ^ (h - 1))) ≤ (1 : ℝ) / 128 * (n ^ 2) := by
      have h1 : (∑ x : V, ((ghat ω x) ^ 2) / (pk ^ (h - 1))) ≤ (γ * n) / (pk ^ (h - 1)) := by
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg (le_of_lt hpk_pos) _)
        calc
          (∑ x : V, (ghat ω x) ^ 2)
            ≤ ∑ x : V, γ * ghat ω x :=
              Finset.sum_le_sum fun x _ => by
                rw [sq]; exact mul_le_mul_of_nonneg_right (hghat_le_γ ω x) (hghat_nn ω x)
          _ = γ * ∑ x : V, ghat ω x := (Finset.mul_sum _ _ _).symm
          _ ≤ γ * n := mul_le_mul_of_nonneg_left (hSumGhatUB ω) (le_of_lt hγ_pos)
      have h2 : (γ * n) / (pk ^ (h - 1)) ≤ ((6 * ((A₀ : ℝ) ^ 2) * κ) / rk) * (n ^ 2) := by
        have hWinPos : 0 < n * (pk ^ h) := lt_of_lt_of_le (by positivity) hWinLB
        have hPowEq : (pk * rk) * (pk ^ (h - 1)) = (rk * (n * (pk ^ h))) / n := by
          have hhEq : h = (h - 1) + 1 := by omega
          conv_rhs => rw [hhEq, pow_succ]
          field_simp [ne_of_gt hn_pos]
        calc
          (γ * n) / (pk ^ (h - 1))
            ≤ (((6 * (A₀ : ℝ) * κ) / (pk * rk)) * n) / (pk ^ (h - 1)) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hγ_ub (le_of_lt hn_pos)) (by positivity)
          _ = (6 * (A₀ : ℝ) * κ * n) / ((pk * rk) * (pk ^ (h - 1))) := by ring
          _ = (6 * (A₀ : ℝ) * κ * (n ^ 2)) / (rk * (n * (pk ^ h))) := by
              rw [hPowEq]; field_simp [ne_of_gt hn_pos]
          _ ≤ (6 * (A₀ : ℝ) * κ * (n ^ 2)) / (rk * (1 / (A₀ : ℝ))) := by
              refine div_le_div_of_nonneg_left (by positivity)
                (mul_pos hrk_pos (by positivity))
                (mul_le_mul_of_nonneg_left hWinLB (le_of_lt hrk_pos))
          _ = ((6 * ((A₀ : ℝ) ^ 2) * κ) / rk) * (n ^ 2) := by
              have hneA : (A₀ : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hA₀_ge1)
              have hneR : rk ≠ 0 := ne_of_gt hrk_pos
              field_simp [hneA, hneR]
      have h3 : (6 * ((A₀ : ℝ) ^ 2) * κ) / rk ≤ (10 * (U₀ ^ 2) * κ) / rk := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hrk_pos)
        have hAU2 : (A₀ : ℝ) ^ 2 ≤ U₀ ^ 2 := pow_le_pow_left₀ (by positivity) hA_le_U 2
        nlinarith only [hAU2, hκ]
      exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_right (h3.trans hVarSmall1) (by positivity))))
    have hV2 : ((1 : ℝ) / 256) * ((∑ x : V, ghat ω x) ^ 2) ≤ (1 : ℝ) / 256 * (n ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hghat_nn ω x) (hSumGhatUB ω) 2
    have hV3 : 2 * (∑ z : V, ∑ w : V, f ω z * f ω w * multiColorWeightedWalk cfg domColor k h z w) ≤
        ((4 * ((A₀ : ℝ) ^ 2) * κ) / rk + 2 * (A₀ : ℝ) * (pk * rk)) * (n ^ 2) := by
      have hEachZW : ∀ z w : V,
          f ω z * f ω w * multiColorWeightedWalk cfg domColor k h z w ≤
          (if z = w then (2 * ((A₀ : ℝ) ^ 2)) * (f ω z * f ω w) else 0) +
            ((A₀ : ℝ) * (pk * rk)) * (f ω z * f ω w) := by
        intro z w
        have hff_nn : 0 ≤ f ω z * f ω w := mul_nonneg (hf.nonneg ω z) (hf.nonneg ω w)
        by_cases hzw : z = w
        · subst hzw
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
          have hDiagK := multiColorWeightedWalk_diag_le cfg hkSymm h hA₀ hμk_pos hμk_ub hPhi hPR2 z
          have hDiag2 : multiColorWeightedWalk cfg domColor k h z z ≤ 2 * ((A₀ : ℝ) ^ 2) :=
            hDiagK.trans (by nlinarith only [hA₀_ge1])
          have h1 := mul_le_mul_of_nonneg_left hDiag2 hff_nn
          have h2 : 0 ≤ ((A₀ : ℝ) * (pk * rk)) * (f ω z * f ω z) := by positivity
          linarith only [h1, h2]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hzw), zero_add]
          have h1 := mul_le_mul_of_nonneg_left (hWalkOff z w hzw) hff_nn
          linarith only [h1]
      have hDiagZW : (∑ z : V, ∑ w : V, if z = w then (2 * ((A₀ : ℝ) ^ 2)) * (f ω z * f ω w) else 0) ≤
          ((2 * ((A₀ : ℝ) ^ 2) * κ) / rk) * (n ^ 2) := by
        have hRow : ∀ z : V, (∑ w : V, if z = w then (2 * ((A₀ : ℝ) ^ 2)) * (f ω z * f ω w) else 0) =
            (2 * ((A₀ : ℝ) ^ 2)) * (f ω z * f ω z) := fun z => by simp
        simp_rw [hRow, ← Finset.mul_sum]
        have hSqZ : ∑ z : V, f ω z * f ω z ≤ ((κ * n) / rk) * n := by
          calc
            ∑ z : V, f ω z * f ω z
              ≤ ∑ z : V, ((κ * n) / rk) * f ω z :=
                Finset.sum_le_sum fun z _ =>
                  mul_le_mul_of_nonneg_right (hMax ω z) (hf.nonneg ω z)
            _ = ((κ * n) / rk) * ∑ z : V, f ω z := (Finset.mul_sum _ _ _).symm
            _ = ((κ * n) / rk) * n := by rw [hf.sum_eq ω]
        calc
          (2 * ((A₀ : ℝ) ^ 2)) * ∑ z : V, f ω z * f ω z
            ≤ (2 * ((A₀ : ℝ) ^ 2)) * (((κ * n) / rk) * n) :=
              mul_le_mul_of_nonneg_left hSqZ (by positivity)
          _ = ((2 * ((A₀ : ℝ) ^ 2) * κ) / rk) * (n ^ 2) := by ring
      have hOffZW : (∑ z : V, ∑ w : V, ((A₀ : ℝ) * (pk * rk)) * (f ω z * f ω w)) =
          ((A₀ : ℝ) * (pk * rk)) * (n ^ 2) := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, hf.sum_eq ω]
        dsimp [n]; ring
      have hSumZW : (∑ z : V, ∑ w : V, f ω z * f ω w * multiColorWeightedWalk cfg domColor k h z w) ≤
          ((2 * ((A₀ : ℝ) ^ 2) * κ) / rk) * (n ^ 2) + ((A₀ : ℝ) * (pk * rk)) * (n ^ 2) := by
        calc
          (∑ z : V, ∑ w : V, f ω z * f ω w * multiColorWeightedWalk cfg domColor k h z w)
            ≤ ∑ z : V, ∑ w : V,
                ((if z = w then (2 * ((A₀ : ℝ) ^ 2)) * (f ω z * f ω w) else 0) +
                  ((A₀ : ℝ) * (pk * rk)) * (f ω z * f ω w)) :=
              Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => hEachZW z w
          _ = (∑ z : V, ∑ w : V, if z = w then (2 * ((A₀ : ℝ) ^ 2)) * (f ω z * f ω w) else 0) +
              (∑ z : V, ∑ w : V, ((A₀ : ℝ) * (pk * rk)) * (f ω z * f ω w)) := by
              simp_rw [Finset.sum_add_distrib]
          _ ≤ ((2 * ((A₀ : ℝ) ^ 2) * κ) / rk) * (n ^ 2) + ((A₀ : ℝ) * (pk * rk)) * (n ^ 2) := by
              linarith only [hDiagZW, hOffZW]
      exact (mul_le_mul_of_nonneg_left hSumZW (by norm_num : (0 : ℝ) ≤ 2)).trans
        (le_of_eq (by ring))
    have hV3_small : ((4 * ((A₀ : ℝ) ^ 2) * κ) / rk + 2 * (A₀ : ℝ) * (pk * rk)) ≤
        (1 : ℝ) / 128 + (1 : ℝ) / 128 := by
      have h4le : (4 * ((A₀ : ℝ) ^ 2) * κ) / rk ≤ (10 * (U₀ ^ 2) * κ) / rk := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hrk_pos)
        have hAU2 : (A₀ : ℝ) ^ 2 ≤ U₀ ^ 2 := pow_le_pow_left₀ (by positivity) hA_le_U 2
        nlinarith only [hAU2, hκ]
      have hVS1 : (10 * (U₀ ^ 2) * κ) / rk ≤ (1 : ℝ) / 128 := hVarSmall1
      have hVS2 : 2 * (A₀ : ℝ) * (pk * rk) ≤ (1 : ℝ) / 128 := hVarSmall2
      linarith only [h4le, hVS1, hVS2]
    have hV3' : 2 * (∑ x : V, ∑ y : V, ghat ω x * ghat ω y *
        (if cfg.color x y ∈ J then
          (((cfg.p (cfg.color x y) k k : ℝ) / μk) ^ (h - 1)) else 0)) ≤
        ((1 : ℝ) / 128 + (1 : ℝ) / 128) * (n ^ 2) :=
      (mul_le_mul_of_nonneg_left (hQuadWalk ω) (by norm_num)).trans
        (hV3.trans (mul_le_mul_of_nonneg_right hV3_small (by positivity)))
    have hArith : (1 : ℝ) / 128 * (n ^ 2) + (1 : ℝ) / 256 * (n ^ 2) +
        ((1 : ℝ) / 128 + (1 : ℝ) / 128) * (n ^ 2) ≤ (1 : ℝ) / 32 * (n ^ 2) := by
      have hnn : 0 ≤ n ^ 2 := sq_nonneg n
      nlinarith only [hnn]
    linarith only [hMassSq, hV1, hV2, hV3', hArith]
  -- Condition on `Good (ω, w) : n / 4 ≤ mass ω w ∧ mass ω w ≤ 2 * n`.
  let Good : Ω₀ → Prop := fun p => n / 4 ≤ mass p.1 p.2 ∧ mass p.1 p.2 ≤ 2 * n
  have hCondGoodProb : ∀ ω : Ω,
      (1 : ℝ) / 2 ≤ μ_tup.expect (fun w => if Good (ω, w) then (1 : ℝ) else 0) := by
    intro ω
    have hChebPt : ∀ w : Fin (h - 1) → V,
        (1 : ℝ) - (if Good (ω, w) then (1 : ℝ) else 0) ≤
        16 * ((mass ω w - ∑ x : V, ghat ω x) ^ 2) / (n ^ 2) := by
      intro w
      by_cases hG : Good (ω, w)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hG), sub_self]
        exact div_nonneg (by positivity) (sq_nonneg n)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hG), sub_zero, le_div_iff₀ (pow_pos hn_pos 2)]
        have hLB := hSumGhatLB ω
        have hUB := hSumGhatUB ω
        by_cases hLow : mass ω w < n / 4
        · have hDiff : n / 4 ≤ (∑ x : V, ghat ω x) - mass ω w := by linarith only [hLB, hLow]
          nlinarith only [hDiff, hn_pos]
        · have hHigh : 2 * n < mass ω w := by
            by_contra hNotGt
            exact hG ⟨not_lt.1 hLow, not_lt.1 hNotGt⟩
          have hDiff : n ≤ mass ω w - (∑ x : V, ghat ω x) := by linarith only [hUB, hHigh]
          nlinarith only [hDiff, hn_pos]
    have hExpBad := μ_tup.expect_mono hChebPt
    have hLHS : μ_tup.expect (fun w => (1 : ℝ) - (if Good (ω, w) then (1 : ℝ) else 0)) =
        1 - μ_tup.expect (fun w => if Good (ω, w) then (1 : ℝ) else 0) := by
      have h1 : (fun w : Fin (h - 1) → V => (1 : ℝ) - (if Good (ω, w) then (1 : ℝ) else 0)) =
          fun w => (1 : ℝ) + (-1 : ℝ) * (if Good (ω, w) then (1 : ℝ) else 0) := by ext w; ring
      rw [h1, μ_tup.expect_add, μ_tup.expect_const, μ_tup.expect_const_mul]; ring
    have hRHS : μ_tup.expect (fun w =>
        16 * ((mass ω w - ∑ x : V, ghat ω x) ^ 2) / (n ^ 2)) ≤ (1 : ℝ) / 2 := by
      have h1 : (fun w : Fin (h - 1) → V =>
          16 * ((mass ω w - ∑ x : V, ghat ω x) ^ 2) / (n ^ 2)) =
          fun w => (16 / (n ^ 2)) * ((mass ω w - ∑ x : V, ghat ω x) ^ 2) := by ext w; ring
      rw [h1, μ_tup.expect_const_mul]
      calc
        (16 / (n ^ 2)) * μ_tup.expect (fun w => (mass ω w - ∑ x : V, ghat ω x) ^ 2)
          ≤ (16 / (n ^ 2)) * ((1 : ℝ) / 32 * (n ^ 2)) :=
            mul_le_mul_of_nonneg_left (hCondVar ω) (by positivity)
        _ = (1 : ℝ) / 2 := by
            have hne : n ≠ 0 := ne_of_gt hn_pos
            field_simp [hne]; norm_num
    linarith only [hExpBad, hLHS, hRHS]
  have hGoodProb : (1 : ℝ) / 2 ≤ μ₀.expect (fun p => if Good p then (1 : ℝ) else 0) := by
    dsimp [μ₀]
    rw [finProbProd_expect]
    calc
      (1 : ℝ) / 2 = μ.expect (fun _ => (1 : ℝ) / 2) := (μ.expect_const _).symm
      _ ≤ μ.expect (fun ω => μ_tup.expect (fun w => if Good (ω, w) then (1 : ℝ) else 0)) :=
          μ.expect_mono hCondGoodProb
  have hGoodPos : 0 < μ₀.expect (fun p => if Good p then (1 : ℝ) else 0) :=
    lt_of_lt_of_le (by norm_num) hGoodProb
  let Ω' := { p : Ω₀ // Good p }
  let μ' : FinProb Ω' := finProbReweightOn μ₀ Good (fun _ => (1 : ℝ))
    (fun _ _ => by norm_num) hGoodPos
  let stepPins' : Ω' → List V := fun p' => stepPins p'.val.1 ++ List.ofFn p'.val.2
  let f' : Ω' → V → ℝ := fun p' x => (n * ftilde p'.val.1 p'.val.2 x) / (mass p'.val.1 p'.val.2)
  have hf'_nn : ∀ (p' : Ω') (x : V), 0 ≤ f' p' x := by
    intro p' x
    have hMassPos : 0 < mass p'.val.1 p'.val.2 :=
      lt_of_lt_of_le (by linarith only [hn_pos]) p'.property.1
    exact div_nonneg (mul_nonneg (le_of_lt hn_pos) (hftilde_nn p'.val.1 p'.val.2 x))
      (le_of_lt hMassPos)
  have hf'_le_4ftilde : ∀ (p' : Ω') (x : V), f' p' x ≤ 4 * ftilde p'.val.1 p'.val.2 x := by
    intro p' x
    have hMassGe : n / 4 ≤ mass p'.val.1 p'.val.2 := p'.property.1
    have hMassPos : 0 < mass p'.val.1 p'.val.2 :=
      lt_of_lt_of_le (by linarith only [hn_pos]) hMassGe
    dsimp [f']
    rw [div_le_iff₀ hMassPos]
    have hft_nn := hftilde_nn p'.val.1 p'.val.2 x
    have hMul := mul_le_mul_of_nonneg_left hMassGe (show 0 ≤ 4 * ftilde p'.val.1 p'.val.2 x by positivity)
    linarith only [hMul]
  have hDens' : IsRandomCfgDensity cfg stepPins' f' := by
    refine ⟨hf'_nn, ?_, ?_⟩
    · intro p'
      have hMassPos : 0 < mass p'.val.1 p'.val.2 :=
        lt_of_lt_of_le (by linarith only [hn_pos]) p'.property.1
      dsimp [f', mass]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      exact mul_div_cancel_right₀ n (ne_of_gt hMassPos)
    · intro p' pins u v huv
      dsimp [f', mass]
      -- First show `ghat p'.val.1 u = ghat p'.val.1 v` and `u ∈ tupleFiberInter ↔ v ∈ tupleFiberInter`.
      have hAppendEq : (pins ++ stepPins p'.val.1) ++ List.ofFn p'.val.2 =
          pins ++ stepPins' p' := by
        dsimp [stepPins']; rw [List.append_assoc]
      have huv1 : cfgWlColor cfg.toEdgeConfig (pins ++ stepPins p'.val.1) u =
          cfgWlColor cfg.toEdgeConfig (pins ++ stepPins p'.val.1) v := by
        have huv' : cfgWlColor cfg.toEdgeConfig ((pins ++ stepPins p'.val.1) ++ List.ofFn p'.val.2) u =
            cfgWlColor cfg.toEdgeConfig ((pins ++ stepPins p'.val.1) ++ List.ofFn p'.val.2) v := by
          rwa [hAppendEq]
        exact cfgWlColor_append_refines cfg.toEdgeConfig (pins ++ stepPins p'.val.1)
          (List.ofFn p'.val.2) u v huv'
      have hg_eq : g p'.val.1 u = g p'.val.1 v :=
        cfgWalkAvg_eq_of_isConfigStable cfg k
          (cfgWlColor_stable cfg.toEdgeConfig (pins ++ stepPins p'.val.1))
          (hf.visible p'.val.1 pins) huv1
      have hghat_eq : ghat p'.val.1 u = ghat p'.val.1 v := by dsimp [ghat]; rw [hg_eq]
      have hMemW : ∀ i : Fin (h - 1), p'.val.2 i ∈ pins ++ stepPins' p' :=
        fun i => List.mem_append_right _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      have hU_iff := isVisible_tupleFiberInter cfg k p'.val.2 hMemW u v huv
      have hft_eq : ftilde p'.val.1 p'.val.2 u = ftilde p'.val.1 p'.val.2 v := by
        dsimp [ftilde]
        rw [hghat_eq]
        exact ite_congr (propext hU_iff) (fun _ => rfl) (fun _ => rfl)
      rw [hft_eq]
  have hMean' : ∀ x : V, μ'.expect (fun p' => f' p' x) ≤ κ' := by
    intro x
    have hLift := finProbReweightOn_expect_lift μ₀ Good (fun _ => (1 : ℝ))
      (fun _ _ => by norm_num) hGoodPos
      (fun p => (n * ftilde p.1 p.2 x) / (mass p.1 p.2))
    change (finProbReweightOn μ₀ Good (fun _ => (1 : ℝ))
      (fun _ _ => by norm_num) hGoodPos).expect
      (fun p' => (n * ftilde p'.val.1 p'.val.2 x) / (mass p'.val.1 p'.val.2)) ≤ κ'
    rw [hLift]
    have hPt : ∀ p : Ω₀,
        (if Good p then (1 : ℝ) * ((n * ftilde p.1 p.2 x) / (mass p.1 p.2)) else 0) ≤
        4 * ftilde p.1 p.2 x := by
      intro p
      by_cases hG : Good p
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hG), one_mul]
        exact hf'_le_4ftilde ⟨p, hG⟩ x
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hG)]
        have := hftilde_nn p.1 p.2 x
        linarith only [this]
    have hTupMean : ∀ ω : Ω, μ_tup.expect (fun w => 4 * ftilde ω w x) = 4 * ghat ω x := by
      intro ω
      have h1 : (fun w : Fin (h - 1) → V => 4 * ftilde ω w x) =
          fun w => ((4 * ghat ω x) / (pk ^ (h - 1))) *
            (if (∀ i : Fin (h - 1), w i ∈ cfg.fiber x k) then (1 : ℝ) else 0) := by
        ext w
        dsimp [ftilde]
        have hiff := mem_tupleFiberInter_iff cfg hkSymm w x
        by_cases hx : x ∈ tupleFiberInter cfg k w
        · have hx' := hiff.1 hx
          rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hx'),
            mul_one, mul_div_assoc]
        · have hx' : ¬ ∀ i : Fin (h - 1), w i ∈ cfg.fiber x k := fun h => hx (hiff.2 h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hx),
            ite_eq_right_of_eq_false _ _ (eq_false hx'), mul_zero, mul_zero]
      rw [h1, μ_tup.expect_const_mul, uniform_tuple_mem_prob (h - 1) (cfg.fiber x k), cfg.card_fiber x k]
      have hne : pk ^ (h - 1) ≠ 0 := ne_of_gt (pow_pos hpk_pos _)
      dsimp [pk, dk, n] at hne ⊢
      exact div_mul_cancel₀ _ hne
    have hEg_le_κ : μ.expect (fun ω => g ω x) ≤ κ := by
      dsimp [g, cfgWalkAvg]
      have hDiv : (fun ω : Ω => (∑ z ∈ cfg.fiber x k, f ω z) / dk) =
          fun ω => (1 / dk) * ∑ z ∈ cfg.fiber x k, f ω z := by ext ω; ring
      rw [hDiv, μ.expect_const_mul, μ.expect_sum]
      calc
        (1 / dk) * ∑ z ∈ cfg.fiber x k, μ.expect (fun ω => f ω z)
          ≤ (1 / dk) * ∑ _z ∈ cfg.fiber x k, κ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hMean z) (by positivity)
        _ = (1 / dk) * (dk * κ) := by rw [Finset.sum_const, cfg.card_fiber x k, nsmul_eq_mul]
        _ = κ := by field_simp [ne_of_gt hdk_pos]
    have hNumLe : μ₀.expect (fun p =>
        if Good p then (1 : ℝ) * ((n * ftilde p.1 p.2 x) / (mass p.1 p.2)) else 0) ≤ 4 * κ := by
      calc
        μ₀.expect (fun p =>
            if Good p then (1 : ℝ) * ((n * ftilde p.1 p.2 x) / (mass p.1 p.2)) else 0)
          ≤ μ₀.expect (fun p => 4 * ftilde p.1 p.2 x) := μ₀.expect_mono hPt
        _ = μ.expect (fun ω => μ_tup.expect (fun w => 4 * ftilde ω w x)) := by
            dsimp [μ₀]; exact finProbProd_expect μ μ_tup _
        _ = μ.expect (fun ω => 4 * ghat ω x) := by simp_rw [hTupMean]
        _ ≤ μ.expect (fun ω => 4 * g ω x) :=
            μ.expect_mono fun ω => mul_le_mul_of_nonneg_left (hghat_le_g ω x) (by norm_num)
        _ = 4 * μ.expect (fun ω => g ω x) := μ.expect_const_mul _ _
        _ ≤ 4 * κ := mul_le_mul_of_nonneg_left hEg_le_κ (by norm_num)
    have h8_le_U3 : (8 : ℝ) ≤ U₀ ^ 3 := by
      have : (12 : ℝ) ^ 3 ≤ U₀ ^ 3 := pow_le_pow_left₀ (by norm_num) hU₀_ge12 3
      linarith only [this]
    have h8κ_le : 8 * κ ≤ κ' := by
      dsimp [κ']
      exact mul_le_mul_of_nonneg_right h8_le_U3 (by linarith only [hκ])
    rw [div_le_iff₀ hGoodPos]
    have hDenLB := mul_le_mul_of_nonneg_left hGoodProb (by linarith only [h8κ_le, hκ] : 0 ≤ κ')
    linarith only [hNumLe, h8κ_le, hDenLB]
  have hMax' : ∀ (p' : Ω') (x : V), f' p' x ≤ (κ' * n) / rk := by
    intro p' x
    have hft_ub : ftilde p'.val.1 p'.val.2 x ≤ γ / (pk ^ (h - 1)) := by
      dsimp [ftilde]
      by_cases hx : p'.val.2 ∈ Finset.univ ∧ x ∈ tupleFiberInter cfg k p'.val.2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hx.2)]
        exact div_le_div_of_nonneg_right (hghat_le_γ p'.val.1 x) (by positivity)
      · have hnx : x ∉ tupleFiberInter cfg k p'.val.2 := fun h => hx ⟨Finset.mem_univ _, h⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnx)]
        exact div_nonneg (le_of_lt hγ_pos) (by positivity)
    have hPowEq : (pk * rk) * (pk ^ (h - 1)) = (rk * (n * (pk ^ h))) / n := by
      have hhEq : h = (h - 1) + 1 := by omega
      conv_rhs => rw [hhEq, pow_succ]
      field_simp [ne_of_gt hn_pos]
    have hWinPos : 0 < n * (pk ^ h) := lt_of_lt_of_le (by positivity) hWinLB
    have h4γ_le : 4 * (γ / (pk ^ (h - 1))) ≤ ((24 * ((A₀ : ℝ) ^ 2) * κ) * n) / rk := by
      calc
        4 * (γ / (pk ^ (h - 1)))
          ≤ 4 * (((6 * (A₀ : ℝ) * κ) / (pk * rk)) / (pk ^ (h - 1))) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hγ_ub (by positivity)) (by norm_num)
        _ = (24 * (A₀ : ℝ) * κ) / ((pk * rk) * (pk ^ (h - 1))) := by ring
        _ = (24 * (A₀ : ℝ) * κ * n) / (rk * (n * (pk ^ h))) := by
            rw [hPowEq]; field_simp [ne_of_gt hn_pos]
        _ ≤ (24 * (A₀ : ℝ) * κ * n) / (rk * (1 / (A₀ : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hrk_pos (by positivity))
              (mul_le_mul_of_nonneg_left hWinLB (le_of_lt hrk_pos))
        _ = ((24 * ((A₀ : ℝ) ^ 2) * κ) * n) / rk := by
            have hneA : (A₀ : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hA₀_ge1)
            have hneR : rk ≠ 0 := ne_of_gt hrk_pos
            field_simp [hneA, hneR]
    have h24_le_U3 : 24 * ((A₀ : ℝ) ^ 2) ≤ U₀ ^ 3 := by
      have hNat : 24 * (A₀ ^ 2) ≤ ((A₀ + 2) * (2 ^ h)) ^ 3 := by
        have h2h : 4 ≤ 2 ^ h := by
          have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
          omega
        have h1 : 24 ≤ 4 ^ 3 := by decide
        have h2 : 4 ^ 3 ≤ (2 ^ h) ^ 3 := Nat.pow_le_pow_left h2h 3
        have h3 : A₀ ^ 2 ≤ (A₀ + 2) ^ 3 := by
          calc
            A₀ ^ 2 ≤ (A₀ + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ = (A₀ + 2) ^ 2 * 1 := (Nat.mul_one _).symm
            _ ≤ (A₀ + 2) ^ 2 * (A₀ + 2) := Nat.mul_le_mul_left _ (by omega)
            _ = (A₀ + 2) ^ 3 := by ring
        calc
          24 * (A₀ ^ 2) ≤ ((2 ^ h) ^ 3) * ((A₀ + 2) ^ 3) :=
            Nat.mul_le_mul (h1.trans h2) h3
          _ = ((A₀ + 2) * (2 ^ h)) ^ 3 := by ring
      dsimp [U₀]; exact_mod_cast hNat
    have hCoeffLe : ((24 * ((A₀ : ℝ) ^ 2) * κ) * n) / rk ≤ (κ' * n) / rk := by
      dsimp [κ']
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hrk_pos)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h24_le_U3 (by linarith only [hκ])) (le_of_lt hn_pos)
    exact (hf'_le_4ftilde p' x).trans
      ((mul_le_mul_of_nonneg_left hft_ub (by norm_num)).trans (h4γ_le.trans hCoeffLe))
  refine ⟨Ω', inferInstance, μ', stepPins', f', ?_, hDens', hMean', hMax', ?_, ?_⟩
  · -- Pin length `≤ k_step + (h - 1)`.
    intro p'
    dsimp [stepPins']
    rw [List.length_append, List.length_ofFn]
    exact Nat.add_le_add_right (hPins p'.val.1) (h - 1)
  · -- Positive values lower bound `φ' * dk ≤ f' p' x`.
    intro p' x hpos
    have hMassPos : 0 < mass p'.val.1 p'.val.2 :=
      lt_of_lt_of_le (by linarith only [hn_pos]) p'.property.1
    have hMassUB : mass p'.val.1 p'.val.2 ≤ 2 * n := p'.property.2
    dsimp [f'] at hpos
    have hft_pos : 0 < ftilde p'.val.1 p'.val.2 x := by
      rw [div_pos_iff_of_pos_right hMassPos] at hpos
      exact pos_of_mul_pos_right hpos (le_of_lt hn_pos)
    dsimp [ftilde] at hft_pos
    by_cases hx : x ∈ tupleFiberInter cfg k p'.val.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)] at hft_pos
      have hghat_pos : 0 < ghat p'.val.1 x := by
        rw [div_pos_iff_of_pos_right (pow_pos hpk_pos _)] at hft_pos
        exact hft_pos
      have hg_pos : 0 < g p'.val.1 x := lt_of_lt_of_le hghat_pos (hghat_le_g p'.val.1 x)
      -- Since `g p'.val.1 x > 0`, some `w₀ ∈ cfg.fiber x k` has `f p'.val.1 w₀ > 0`, so `g ≥ φ`.
      have hg_ge_φ : φ ≤ g p'.val.1 x := by
        dsimp [g, cfgWalkAvg] at hg_pos ⊢
        rw [div_pos_iff_of_pos_right hdk_pos] at hg_pos
        have hex : ∃ w₀ ∈ cfg.fiber x k, 0 < f p'.val.1 w₀ := by
          by_contra hAll
          have hle0 : ∑ w₀ ∈ cfg.fiber x k, f p'.val.1 w₀ ≤ 0 :=
            Finset.sum_nonpos fun w₀ hw₀ => not_lt.1 fun hgt => hAll ⟨w₀, hw₀, hgt⟩
          linarith only [hg_pos, hle0]
        rcases hex with ⟨w₀, hw₀, hfw₀⟩
        rw [le_div_iff₀ hdk_pos]
        exact (hPos p'.val.1 w₀ hfw₀).trans
          (Finset.single_le_sum (fun z _ => hf.nonneg p'.val.1 z) hw₀)
      have hghat_ge_φ : φ ≤ ghat p'.val.1 x := by
        dsimp [ghat]
        refine le_min hg_ge_φ ?_
        have : 0 < (2 * κ) / (pk * rk) := div_pos (by linarith only [hκ]) (mul_pos hpk_pos hrk_pos)
        dsimp [γ]; linarith only [hφ_le_rk, hrk_pos, this]
      dsimp [f', ftilde]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
      rw [le_div_iff₀ hMassPos]
      have hPowSplit : 2 * (n * (pk ^ h)) = (2 * n) * pk * (pk ^ (h - 1)) := by
        have hhEq : h = (h - 1) + 1 := by omega
        calc
          2 * (n * (pk ^ h)) = 2 * (n * (pk ^ ((h - 1) + 1))) := by rw [← hhEq]
          _ = 2 * (n * (pk ^ (h - 1) * pk)) := by rw [pow_succ]
          _ = (2 * n) * pk * (pk ^ (h - 1)) := by ring
      have hAlg : φ' * dk * (2 * n) = (n * φ) / (pk ^ (h - 1)) := by
        dsimp [φ', pk]
        rw [hPowSplit]
        dsimp [pk]
        have hn_ne : n ≠ 0 := ne_of_gt hn_pos
        have hdk_ne : dk ≠ 0 := ne_of_gt hdk_pos
        field_simp [hn_ne, hdk_ne]
      have hφ'_nn : 0 ≤ φ' := by
        dsimp [φ']
        have hWinPos : 0 < n * (pk ^ h) := lt_of_lt_of_le (by positivity) hWinLB
        exact div_nonneg (le_of_lt hφ_pos) (by linarith only [hWinPos])
      calc
        φ' * dk * mass p'.val.1 p'.val.2
          ≤ φ' * dk * (2 * n) :=
            mul_le_mul_of_nonneg_left hMassUB (mul_nonneg hφ'_nn (le_of_lt hdk_pos))
        _ = (n * φ) / (pk ^ (h - 1)) := hAlg
        _ ≤ n * (ghat p'.val.1 x / (pk ^ (h - 1))) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hghat_ge_φ (le_of_lt hn_pos))
              (pow_nonneg (le_of_lt hpk_pos) _)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)] at hft_pos
      exact False.elim (lt_irrefl 0 hft_pos)
  · -- Pair correlation recurrence `𝔼[(P_k f')_x (P_k f')_y] ≤ Q'` for `x ≠ y`!
    intro x y hxy
    -- First bound `𝔼[f' z * f' w]` for `z ≠ w`!
    have hPairF' : ∀ z w : V, z ≠ w →
        μ'.expect (fun p' => f' p' z * f' p' w) ≤
        (64 + 64 * (if cfg.color z w ∈ J then
          (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0)) *
          μ.expect (fun ω => g ω z * g ω w) := by
      intro z w hzw
      have hLift := finProbReweightOn_expect_lift μ₀ Good (fun _ => (1 : ℝ))
        (fun _ _ => by norm_num) hGoodPos
        (fun p => ((n * ftilde p.1 p.2 z) / (mass p.1 p.2)) *
          ((n * ftilde p.1 p.2 w) / (mass p.1 p.2)))
      change (finProbReweightOn μ₀ Good (fun _ => (1 : ℝ))
        (fun _ _ => by norm_num) hGoodPos).expect
        (fun p' => ((n * ftilde p'.val.1 p'.val.2 z) / (mass p'.val.1 p'.val.2)) *
          ((n * ftilde p'.val.1 p'.val.2 w) / (mass p'.val.1 p'.val.2))) ≤ _
      rw [hLift]
      have hPt : ∀ p : Ω₀,
          (if Good p then (1 : ℝ) * (((n * ftilde p.1 p.2 z) / (mass p.1 p.2)) *
            ((n * ftilde p.1 p.2 w) / (mass p.1 p.2))) else 0) ≤
          16 * (ftilde p.1 p.2 z * ftilde p.1 p.2 w) := by
        intro p
        by_cases hG : Good p
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hG), one_mul]
          have h1 := hf'_le_4ftilde ⟨p, hG⟩ z
          have h2 := hf'_le_4ftilde ⟨p, hG⟩ w
          have hMul := mul_le_mul h1 h2 (hf'_nn ⟨p, hG⟩ w)
            (mul_nonneg (by norm_num) (hftilde_nn p.1 p.2 z))
          dsimp [f'] at hMul
          linarith only [hMul]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hG)]
          exact mul_nonneg (by norm_num)
            (mul_nonneg (hftilde_nn p.1 p.2 z) (hftilde_nn p.1 p.2 w))
      have hTupZW : ∀ ω : Ω,
          μ_tup.expect (fun u => 16 * (ftilde ω u z * ftilde ω u w)) ≤
          (32 + 32 * (if cfg.color z w ∈ J then
            (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0)) * (g ω z * g ω w) := by
        intro ω
        have hEq1 : (fun u : Fin (h - 1) → V => 16 * (ftilde ω u z * ftilde ω u w)) =
            fun u => ((16 * (ghat ω z * ghat ω w)) / (pk ^ (2 * (h - 1)))) *
              (if z ∈ tupleFiberInter cfg k u ∧ w ∈ tupleFiberInter cfg k u
               then (1 : ℝ) else 0) := by
          ext u
          dsimp [ftilde]
          by_cases hz : z ∈ tupleFiberInter cfg k u <;>
            by_cases hw : w ∈ tupleFiberInter cfg k u
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hz),
              ite_eq_left_of_eq_true _ _ (eq_true hw),
              ite_eq_left_of_eq_true _ _ (eq_true ⟨hz, hw⟩),
              mul_one, div_mul_div_comm, ← pow_add, ← two_mul]
            ring
          · have hNot : ¬ (z ∈ tupleFiberInter cfg k u ∧ w ∈ tupleFiberInter cfg k u) :=
              fun hAnd => hw hAnd.2
            rw [ite_eq_left_of_eq_true _ _ (eq_true hz),
              ite_eq_right_of_eq_false _ _ (eq_false hw),
              ite_eq_right_of_eq_false _ _ (eq_false hNot)]
            ring
          · have hNot : ¬ (z ∈ tupleFiberInter cfg k u ∧ w ∈ tupleFiberInter cfg k u) :=
              fun hAnd => hz hAnd.1
            rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
              ite_eq_right_of_eq_false _ _ (eq_false hNot)]
            ring
          · have hNot : ¬ (z ∈ tupleFiberInter cfg k u ∧ w ∈ tupleFiberInter cfg k u) :=
              fun hAnd => hz hAnd.1
            rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
              ite_eq_right_of_eq_false _ _ (eq_false hNot)]
            ring
        rw [hEq1, μ_tup.expect_const_mul]
        have hRew : ((16 * (ghat ω z * ghat ω w)) / (pk ^ (2 * (h - 1)))) *
            μ_tup.expect (fun u =>
              if z ∈ tupleFiberInter cfg k u ∧ w ∈ tupleFiberInter cfg k u
              then (1 : ℝ) else 0) =
            (16 * (ghat ω z * ghat ω w)) *
              (μ_tup.expect (fun u =>
                if z ∈ tupleFiberInter cfg k u ∧ w ∈ tupleFiberInter cfg k u
                then (1 : ℝ) else 0) / (pk ^ (2 * (h - 1)))) := by ring
        rw [hRew]
        have hPT := hPairTup z w hzw
        have hPT2 : μ_tup.expect (fun u =>
            if z ∈ tupleFiberInter cfg k u ∧ w ∈ tupleFiberInter cfg k u
            then (1 : ℝ) else 0) / (pk ^ (2 * (h - 1))) ≤
            2 + 2 * (if cfg.color z w ∈ J then
              (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0) := by
          have hIte2 : (if cfg.color z w ∈ J then
              2 * (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0) =
              2 * (if cfg.color z w ∈ J then
                (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0) := by
            by_cases hJ : cfg.color z w ∈ J
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hJ),
                ite_eq_left_of_eq_true _ _ (eq_true hJ)]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hJ),
                ite_eq_right_of_eq_false _ _ (eq_false hJ)]; ring
          linarith only [hPT, hIte2]
        have hgg_le : ghat ω z * ghat ω w ≤ g ω z * g ω w :=
          mul_le_mul (hghat_le_g ω z) (hghat_le_g ω w) (hghat_nn ω w)
            (cfgWalkAvg_nonneg cfg k (hf.nonneg ω) z)
        have hCoeffNN : 0 ≤ 2 + 2 * (if cfg.color z w ∈ J then
            (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0) := by
          by_cases hJ : cfg.color z w ∈ J
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hJ)]
            have := pow_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) (cfg.p (cfg.color z w) k k))
              (le_of_lt hμk_pos_R)) (h - 1)
            linarith only [this]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hJ)]; norm_num
        calc
          (16 * (ghat ω z * ghat ω w)) *
              (μ_tup.expect (fun u =>
                if z ∈ tupleFiberInter cfg k u ∧ w ∈ tupleFiberInter cfg k u
                then (1 : ℝ) else 0) / (pk ^ (2 * (h - 1))))
            ≤ (16 * (g ω z * g ω w)) *
                (2 + 2 * (if cfg.color z w ∈ J then
                  (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hgg_le (by norm_num)) hPT2
                (div_nonneg (μ_tup.expect_nonneg fun _ => by split_ifs <;> norm_num) (by positivity))
                (mul_nonneg (by norm_num)
                  (mul_nonneg (cfgWalkAvg_nonneg cfg k (hf.nonneg ω) z)
                    (cfgWalkAvg_nonneg cfg k (hf.nonneg ω) w)))
          _ = (32 + 32 * (if cfg.color z w ∈ J then
                (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0)) *
                (g ω z * g ω w) := by ring
      have hNumLe : μ₀.expect (fun p =>
          if Good p then (1 : ℝ) * (((n * ftilde p.1 p.2 z) / (mass p.1 p.2)) *
            ((n * ftilde p.1 p.2 w) / (mass p.1 p.2))) else 0) ≤
          (32 + 32 * (if cfg.color z w ∈ J then
            (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0)) *
            μ.expect (fun ω => g ω z * g ω w) := by
        calc
          μ₀.expect (fun p =>
              if Good p then (1 : ℝ) * (((n * ftilde p.1 p.2 z) / (mass p.1 p.2)) *
                ((n * ftilde p.1 p.2 w) / (mass p.1 p.2))) else 0)
            ≤ μ₀.expect (fun p => 16 * (ftilde p.1 p.2 z * ftilde p.1 p.2 w)) :=
              μ₀.expect_mono hPt
          _ = μ.expect (fun ω => μ_tup.expect (fun u => 16 * (ftilde ω u z * ftilde ω u w))) := by
              dsimp [μ₀]; exact finProbProd_expect μ μ_tup _
          _ ≤ μ.expect (fun ω =>
              (32 + 32 * (if cfg.color z w ∈ J then
                (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0)) *
                (g ω z * g ω w)) := μ.expect_mono hTupZW
          _ = (32 + 32 * (if cfg.color z w ∈ J then
                (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0)) *
                μ.expect (fun ω => g ω z * g ω w) := μ.expect_const_mul _ _
      rw [div_le_iff₀ hGoodPos]
      have hEgg_nn : 0 ≤ μ.expect (fun ω => g ω z * g ω w) :=
        μ.expect_nonneg fun ω => mul_nonneg (cfgWalkAvg_nonneg cfg k (hf.nonneg ω) z)
          (cfgWalkAvg_nonneg cfg k (hf.nonneg ω) w)
      have hCoeffNN : 0 ≤ 64 + 64 * (if cfg.color z w ∈ J then
          (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0) := by
        by_cases hJ : cfg.color z w ∈ J
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hJ)]
          have := pow_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) (cfg.p (cfg.color z w) k k))
            (le_of_lt hμk_pos_R)) (h - 1)
          linarith only [this]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hJ)]; norm_num
      have hDenMul := mul_le_mul_of_nonneg_left hGoodProb (mul_nonneg hCoeffNN hEgg_nn)
      have hHalfEq : (1 : ℝ) / 2 * ((64 + 64 * (if cfg.color z w ∈ J then
          (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0)) *
          μ.expect (fun ω => g ω z * g ω w)) =
          (32 + 32 * (if cfg.color z w ∈ J then
            (((cfg.p (cfg.color z w) k k : ℝ) / μk) ^ (h - 1)) else 0)) *
            μ.expect (fun ω => g ω z * g ω w) := by ring
      linarith only [hNumLe, hDenMul, hHalfEq]
    -- Now expand `𝔼[(P_k f')_x (P_k f')_y] = (1 / dk^2) * ∑ (z, w) ∈ fiber x k ×ˢ fiber y k, 𝔼[f' z * f' w]`.
    let Fxy := cfg.fiber x k ×ˢ cfg.fiber y k
    have hExpandG' : μ'.expect (fun p' => cfgWalkAvg cfg k (f' p') x * cfgWalkAvg cfg k (f' p') y) =
        (1 / (dk ^ 2)) * ∑ q ∈ Fxy, μ'.expect (fun p' => f' p' q.1 * f' p' q.2) := by
      have h1 : (fun p' : Ω' => cfgWalkAvg cfg k (f' p') x * cfgWalkAvg cfg k (f' p') y) =
          fun p' => (1 / (dk ^ 2)) * ∑ q ∈ Fxy, f' p' q.1 * f' p' q.2 := by
        ext p'; exact cfgWalkAvg_mul_eq_sum_product cfg k (f' p') x y
      rw [h1, μ'.expect_const_mul, μ'.expect_sum]
    rw [hExpandG']
    let Fdiag := Fxy.filter (fun q => q.1 = q.2)
    let Foff := Fxy.filter (fun q => q.1 ≠ q.2)
    have hFSplit : Fxy = Fdiag ∪ Foff ∧ Disjoint Fdiag Foff := by
      refine ⟨?_, ?_⟩
      · ext q
        simp only [Fdiag, Foff, Finset.mem_union, Finset.mem_filter]
        by_cases hEqQ : q.1 = q.2 <;> simp [hEqQ]
      · rw [Finset.disjoint_left]
        intro q h1 h2
        exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    rw [hFSplit.1, Finset.sum_union hFSplit.2, mul_add]
    -- 1. Diagonal `z = w` part `≤ 2 * κ'^2`.
    have hDiagBound : (1 / (dk ^ 2)) * ∑ q ∈ Fdiag, μ'.expect (fun p' => f' p' q.1 * f' p' q.2) ≤
        2 * (κ' ^ 2) := by
      have hCardDiag : (Fdiag.card : ℝ) ≤ (2 * rk * (dk ^ 2)) / n := by
        have hBij : Fdiag.card = (cfg.fiber x k ∩ cfg.fiber y k).card := by
          refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
          · intro q hq
            have h1 := Finset.mem_filter.1 hq
            have h2 := Finset.mem_product.1 h1.1
            exact Finset.mem_inter.2 ⟨h2.1, h1.2 ▸ h2.2⟩
          · intro q₁ hq₁ q₂ hq₂ hEq
            exact Prod.ext hEq ((Finset.mem_filter.1 hq₁).2.symm.trans
              (hEq.trans (Finset.mem_filter.1 hq₂).2))
          · intro z hz
            rcases Finset.mem_inter.1 hz with ⟨hz1, hz2⟩
            exact ⟨(z, z), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hz1, hz2⟩, rfl⟩, rfl⟩
        rw [hBij]
        have hOv := card_fiber_transpose_inter_le_maxInOverlap cfg k hxy
        rw [hkSymm] at hOv
        have hOvR : (((cfg.fiber x k ∩ cfg.fiber y k).card : ℕ) : ℝ) ≤ (maxInOverlap cfg k : ℝ) := by
          exact_mod_cast hOv
        rw [maxInOverlap_eq_max_dom_nondom cfg hDomNe hkSymm] at hOvR
        have hΛ_eq : (nondomMaxOverlap cfg domColor k : ℝ) = μk * rk := by
          dsimp [rk]; rw [mul_div_cancel₀ _ (ne_of_gt hμk_pos_R)]
        have hMaxR : ((max (cfg.p domColor k k) (nondomMaxOverlap cfg domColor k) : ℕ) : ℝ) ≤
            μk * rk := by
          rw [Nat.cast_max, hΛ_eq]
          refine max_le ?_ le_rfl
          have : 1 * μk ≤ rk * μk := mul_le_mul_of_nonneg_right hrk_ge1 (le_of_lt hμk_pos_R)
          linarith only [this]
        have hμ2 : μk ≤ 2 * ((dk ^ 2) / n) := by
          have hEq : dk * pk = (dk ^ 2) / n := by dsimp [pk]; ring
          rw [hEq] at hμk_ub
          have hnn : 0 ≤ (dk ^ 2) / n := by positivity
          linarith only [hμk_ub, hnn]
        calc
          (((cfg.fiber x k ∩ cfg.fiber y k).card : ℕ) : ℝ)
            ≤ μk * rk := hOvR.trans hMaxR
          _ ≤ (2 * ((dk ^ 2) / n)) * rk := mul_le_mul_of_nonneg_right hμ2 (le_of_lt hrk_pos)
          _ = (2 * rk * (dk ^ 2)) / n := by ring
      have hEachD : ∀ q ∈ Fdiag,
          μ'.expect (fun p' => f' p' q.1 * f' p' q.2) ≤ ((κ' * n) / rk) * κ' := by
        intro q hq
        have hEqQ : q.1 = q.2 := (Finset.mem_filter.1 hq).2
        have hPtD : ∀ p' : Ω', f' p' q.1 * f' p' q.2 ≤ ((κ' * n) / rk) * f' p' q.1 := by
          intro p'; rw [← hEqQ]
          exact mul_le_mul_of_nonneg_right (hMax' p' q.1) (hf'_nn p' q.1)
        have hκ'_nn : 0 ≤ (κ' * n) / rk := by
          have : 0 ≤ κ' := by dsimp [κ']; positivity
          positivity
        calc
          μ'.expect (fun p' => f' p' q.1 * f' p' q.2)
            ≤ μ'.expect (fun p' => ((κ' * n) / rk) * f' p' q.1) := μ'.expect_mono hPtD
          _ = ((κ' * n) / rk) * μ'.expect (fun p' => f' p' q.1) := μ'.expect_const_mul _ _
          _ ≤ ((κ' * n) / rk) * κ' := mul_le_mul_of_nonneg_left (hMean' q.1) hκ'_nn
      have hκ'_nn : 0 ≤ κ' := by dsimp [κ']; positivity
      calc
        (1 / (dk ^ 2)) * ∑ q ∈ Fdiag, μ'.expect (fun p' => f' p' q.1 * f' p' q.2)
          ≤ (1 / (dk ^ 2)) * ∑ _q ∈ Fdiag, (((κ' * n) / rk) * κ') :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hEachD) (by positivity)
        _ = (1 / (dk ^ 2)) * ((Fdiag.card : ℝ) * (((κ' * n) / rk) * κ')) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / (dk ^ 2)) * (((2 * rk * (dk ^ 2)) / n) * (((κ' * n) / rk) * κ')) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hCardDiag (by positivity)) (by positivity)
        _ = 2 * (κ' ^ 2) := by
            have hn_ne : n ≠ 0 := ne_of_gt hn_pos
            have hdk_ne : dk ≠ 0 := ne_of_gt hdk_pos
            have hrk_ne : rk ≠ 0 := ne_of_gt hrk_pos
            field_simp [hn_ne, hdk_ne, hrk_ne]
    -- 2. Off-diagonal `z ≠ w` part `≤ 64 * (8 * A₀^2 * κ) + (64 * A₀ * (pk * rk)) * Q`.
    have hOffBound : (1 / (dk ^ 2)) * ∑ q ∈ Foff, μ'.expect (fun p' => f' p' q.1 * f' p' q.2) ≤
        (512 * ((A₀ : ℝ) ^ 2)) * κ + (64 * (A₀ : ℝ) * (pk * rk)) * Q := by
      have hStepA : ∑ q ∈ Foff, μ'.expect (fun p' => f' p' q.1 * f' p' q.2) ≤
          64 * (∑ q ∈ Fxy, μ.expect (fun ω => g ω q.1 * g ω q.2)) +
          (64 * Q) *
            (∑ q ∈ Fxy.filter (fun q => cfg.color q.1 q.2 ∈ J),
              (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / μk) ^ (h - 1))) := by
        have hEachOff : ∀ q ∈ Foff,
            μ'.expect (fun p' => f' p' q.1 * f' p' q.2) ≤
            64 * μ.expect (fun ω => g ω q.1 * g ω q.2) +
            (64 * Q) * (if cfg.color q.1 q.2 ∈ J then
              (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / μk) ^ (h - 1)) else 0) := by
          intro q hq
          have hneQ : q.1 ≠ q.2 := (Finset.mem_filter.1 hq).2
          have h1 := hPairF' q.1 q.2 hneQ
          have h2 : (if cfg.color q.1 q.2 ∈ J then
              (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / μk) ^ (h - 1)) else 0) *
              μ.expect (fun ω => g ω q.1 * g ω q.2) ≤
              (if cfg.color q.1 q.2 ∈ J then
                (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / μk) ^ (h - 1)) else 0) * Q := by
            refine mul_le_mul_of_nonneg_left (hPair q.1 q.2 hneQ) ?_
            by_cases hJ : cfg.color q.1 q.2 ∈ J
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hJ)]
              exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)) _
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hJ)]
          linarith only [h1, h2]
        calc
          ∑ q ∈ Foff, μ'.expect (fun p' => f' p' q.1 * f' p' q.2)
            ≤ ∑ q ∈ Foff, (64 * μ.expect (fun ω => g ω q.1 * g ω q.2) +
                (64 * Q) * (if cfg.color q.1 q.2 ∈ J then
                  (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / μk) ^ (h - 1)) else 0)) :=
              Finset.sum_le_sum hEachOff
          _ = 64 * (∑ q ∈ Foff, μ.expect (fun ω => g ω q.1 * g ω q.2)) +
              (64 * Q) * (∑ q ∈ Foff, if cfg.color q.1 q.2 ∈ J then
                (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / μk) ^ (h - 1)) else 0) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ 64 * (∑ q ∈ Fxy, μ.expect (fun ω => g ω q.1 * g ω q.2)) +
              (64 * Q) *
                (∑ q ∈ Fxy.filter (fun q => cfg.color q.1 q.2 ∈ J),
                  (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / μk) ^ (h - 1))) := by
              refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
                (mul_le_mul_of_nonneg_left ?_ (by positivity))
              · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun q _ _ => μ.expect_nonneg fun ω =>
                    mul_nonneg (cfgWalkAvg_nonneg cfg k (hf.nonneg ω) q.1)
                      (cfgWalkAvg_nonneg cfg k (hf.nonneg ω) q.2)
              · rw [← Finset.sum_filter]
                have hSubF : Foff.filter (fun q => cfg.color q.1 q.2 ∈ J) ⊆
                    Fxy.filter (fun q => cfg.color q.1 q.2 ∈ J) :=
                  Finset.filter_subset_filter _ (Finset.filter_subset _ _)
                exact Finset.sum_le_sum_of_subset_of_nonneg hSubF fun q _ _ =>
                  pow_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hμk_pos_R)) _
      have hP2Term : (1 / (dk ^ 2)) * (∑ q ∈ Fxy, μ.expect (fun ω => g ω q.1 * g ω q.2)) ≤
          (8 * ((A₀ : ℝ) ^ 2)) * κ := by
        have hEqP2 : (1 / (dk ^ 2)) * (∑ q ∈ Fxy, μ.expect (fun ω => g ω q.1 * g ω q.2)) =
            μ.expect (fun ω =>
              cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) x *
                cfgWalkAvg cfg k (cfgWalkAvg cfg k (f ω)) y) := by
          rw [← μ.expect_sum, ← μ.expect_const_mul]
          congr 1; ext ω
          exact (cfgWalkAvg_mul_eq_sum_product cfg k (g ω) x y).symm
        rw [hEqP2]
        exact fourth_walk_diag_expect_le μ cfg hDomNe hkSymm hh hA₀ hValSq hBalK hμk_pos hμk_ub
          hPhi hPR2 hf (by linarith only [hκ]) hMean x y
      have hWalkTerm : (1 / (dk ^ 2)) *
          (∑ q ∈ Fxy.filter (fun q => cfg.color q.1 q.2 ∈ J),
            (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / μk) ^ (h - 1))) ≤
          (A₀ : ℝ) * (pk * rk) := by
        have hEqW : (1 / (dk ^ 2)) *
            (∑ q ∈ Fxy.filter (fun q => cfg.color q.1 q.2 ∈ J),
              (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / μk) ^ (h - 1))) =
            multiColorWeightedWalk cfg domColor k h x y := by
          dsimp [multiColorWeightedWalk, Fxy, dk]; ring
        rw [hEqW]
        exact hWalkOff x y hxy
      calc
        (1 / (dk ^ 2)) * ∑ q ∈ Foff, μ'.expect (fun p' => f' p' q.1 * f' p' q.2)
          ≤ (1 / (dk ^ 2)) * (64 * (∑ q ∈ Fxy, μ.expect (fun ω => g ω q.1 * g ω q.2)) +
              (64 * Q) *
                (∑ q ∈ Fxy.filter (fun q => cfg.color q.1 q.2 ∈ J),
                  (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / μk) ^ (h - 1)))) :=
            mul_le_mul_of_nonneg_left hStepA (by positivity)
        _ = 64 * ((1 / (dk ^ 2)) * (∑ q ∈ Fxy, μ.expect (fun ω => g ω q.1 * g ω q.2))) +
            (64 * Q) *
              ((1 / (dk ^ 2)) *
                (∑ q ∈ Fxy.filter (fun q => cfg.color q.1 q.2 ∈ J),
                  (((cfg.p (cfg.color q.1 q.2) k k : ℝ) / μk) ^ (h - 1)))) := by ring
        _ ≤ 64 * ((8 * ((A₀ : ℝ) ^ 2)) * κ) + (64 * Q) * ((A₀ : ℝ) * (pk * rk)) :=
            add_le_add (mul_le_mul_of_nonneg_left hP2Term (by norm_num))
              (mul_le_mul_of_nonneg_left hWalkTerm (by positivity))
        _ = (512 * ((A₀ : ℝ) ^ 2)) * κ + (64 * (A₀ : ℝ) * (pk * rk)) * Q := by ring
    -- Combine `2 * κ'^2 + 512 * A₀^2 * κ ≤ 2048 * U₀^2 * κ'^2`.
    have hκ'_ge1 : 1 ≤ κ' := by
      dsimp [κ']
      have : (1 : ℝ) ≤ U₀ ^ 3 := one_le_pow₀ (by linarith only [hU₀_ge12])
      nlinarith only [this, hκ]
    have hκ_le_κ'2 : κ ≤ κ' ^ 2 := by
      have hκ_le_κ' : κ ≤ κ' := by
        dsimp [κ']
        have : (1 : ℝ) ≤ U₀ ^ 3 := one_le_pow₀ (by linarith only [hU₀_ge12])
        nlinarith only [this, hκ]
      nlinarith only [hκ_le_κ', hκ'_ge1]
    have hCombine : 2 * (κ' ^ 2) + (512 * ((A₀ : ℝ) ^ 2)) * κ ≤
        (2048 * (U₀ ^ 2)) * (κ' ^ 2) := by
      have hAU2 : (A₀ : ℝ) ^ 2 ≤ U₀ ^ 2 := pow_le_pow_left₀ (by positivity) hA_le_U 2
      have hU2_ge1 : (1 : ℝ) ≤ U₀ ^ 2 := one_le_pow₀ (by linarith only [hU₀_ge12])
      have h1 : (512 * ((A₀ : ℝ) ^ 2)) * κ ≤ (512 * (U₀ ^ 2)) * (κ' ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAU2 (by norm_num)) hκ_le_κ'2
          (by linarith only [hκ]) (by positivity)
      have h2 : 2 * (κ' ^ 2) ≤ (2 * (U₀ ^ 2)) * (κ' ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hU2_ge1]) (sq_nonneg κ')
      have hNN : 0 ≤ (U₀ ^ 2) * (κ' ^ 2) := mul_nonneg (sq_nonneg U₀) (sq_nonneg κ')
      linarith only [h1, h2, hNN]
    dsimp [Q']
    linarith only [hDiagBound, hOffBound, hCombine]

end AveragingHelpers

/-! ## 3-Step Contraction and Master Multi-Color Capped Averaging Theorem -/

section MasterAveragingTheorem

/-- Arithmetic and logarithmic budget conversion: for `12 ≤ U`, `2 ≤ n`, `k_step ≤ U^2`, and
`1 ≤ B ≤ U^{43}`, we have
`k_step * (⌊64 * B^4 * log(2 * B * n^3)⌋ + 1) ≤ U^{250} * (⌊log n⌋ + 1)`. -/
private lemma pin_bound_le_averagingPinBound {U n k_step : ℕ} {B : ℝ}
    (hU : 12 ≤ U) (hn : 2 ≤ n) (hk : k_step ≤ U ^ 2)
    (hB_ge1 : (1 : ℝ) ≤ B) (hB_ub : B ≤ (U : ℝ) ^ 43) :
    k_step * (Nat.floor (64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1) ≤
      (U ^ 250) * (Nat.floor (Real.log (n : ℝ)) + 1) := by
  let L : ℕ := Nat.floor (Real.log (n : ℝ)) + 1
  have hL_pos : 1 ≤ L := Nat.le_add_left 1 _
  have hL_R1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hn_R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_R]
  have hU_R : (12 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by linarith only [hU_R]
  have hlog_n_le : Real.log (n : ℝ) ≤ (L : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log (n : ℝ))
    dsimp [L]
    exact_mod_cast (le_of_lt hlt)
  have hlog_2B : Real.log (2 * B) ≤ 2 * ((U : ℝ) ^ 43) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * B by linarith only [hB_ge1])
    linarith only [h1, hB_ub]
  have hlog_tot : Real.log (2 * B * ((n : ℝ) ^ 3)) ≤ ((U : ℝ) ^ 44) * (L : ℝ) := by
    have h2B_ne : 2 * B ≠ 0 := ne_of_gt (by linarith only [hB_ge1])
    have hn3_ne : ((n : ℝ) ^ 3) ≠ 0 := ne_of_gt (pow_pos hn_pos 3)
    rw [Real.log_mul h2B_ne hn3_ne, Real.log_pow]
    have hU43_ge1 : (1 : ℝ) ≤ (U : ℝ) ^ 43 := one_le_pow₀ hU_ge1
    have h1 : Real.log (2 * B) + 3 * Real.log (n : ℝ) ≤
        (2 * ((U : ℝ) ^ 43) + 3) * (L : ℝ) := by
      have hMulL : 2 * ((U : ℝ) ^ 43) * 1 ≤ 2 * ((U : ℝ) ^ 43) * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hL_R1 (by positivity)
      linarith only [hlog_2B, hlog_n_le, hMulL]
    have h2 : 2 * ((U : ℝ) ^ 43) + 3 ≤ (U : ℝ) ^ 44 := by
      have hEq : (U : ℝ) ^ 44 = (U : ℝ) * ((U : ℝ) ^ 43) := by rw [pow_succ]; ring
      rw [hEq]
      nlinarith only [hU_R, hU43_ge1]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hInside : 64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3)) ≤
      (((U ^ 218) * L : ℕ) : ℝ) := by
    have hB4 : B ^ 4 ≤ (U : ℝ) ^ 172 := by
      calc
        B ^ 4 ≤ ((U : ℝ) ^ 43) ^ 4 := pow_le_pow_left₀ (by linarith only [hB_ge1]) hB_ub 4
        _ = (U : ℝ) ^ 172 := by rw [← pow_mul]
    have h64 : (64 : ℝ) ≤ (U : ℝ) ^ 2 := by nlinarith only [hU_R]
    have hlog_nn : 0 ≤ Real.log (2 * B * ((n : ℝ) ^ 3)) := by
      refine Real.log_nonneg ?_
      have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hn_R 3
        linarith only [this]
      nlinarith only [hB_ge1, hn3]
    calc
      64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))
        ≤ (((U : ℝ) ^ 2) * ((U : ℝ) ^ 172)) * (((U : ℝ) ^ 44) * (L : ℝ)) :=
          mul_le_mul (mul_le_mul h64 hB4 (by positivity) (by positivity))
            hlog_tot hlog_nn (by positivity)
      _ = ((U : ℝ) ^ 218) * (L : ℝ) := by
          have : ((U : ℝ) ^ 2) * ((U : ℝ) ^ 172) * ((U : ℝ) ^ 44) = (U : ℝ) ^ 218 := by
            rw [← pow_add, ← pow_add]
          linarith only [this]
      _ = (((U ^ 218) * L : ℕ) : ℝ) := by push_cast; rfl
  have hFloor : Nat.floor (64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))) ≤ (U ^ 218) * L :=
    Nat.floor_le_of_le hInside
  have hPlus1 : Nat.floor (64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1 ≤
      (U ^ 219) * L := by
    have hU218_pos : 1 ≤ U ^ 218 := Nat.one_le_pow 218 U (by omega)
    have h1 : (U ^ 218) * L + 1 ≤ (U ^ 218) * L + L := Nat.add_le_add_left hL_pos _
    have h2 : (U ^ 218) * L + L = (U ^ 218 + 1) * L := by ring
    have h3 : U ^ 218 + 1 ≤ U ^ 219 := by
      calc
        U ^ 218 + 1 ≤ U ^ 218 + U ^ 218 := Nat.add_le_add_left hU218_pos _
        _ = 2 * (U ^ 218) := (two_mul _).symm
        _ ≤ U * (U ^ 218) := Nat.mul_le_mul_right _ (by omega)
        _ = U ^ 219 := by rw [pow_succ]; ring
    exact (Nat.add_le_add_right hFloor 1).trans (h1.trans (h2 ▸ Nat.mul_le_mul_right L h3))
  calc
    k_step * (Nat.floor (64 * (B ^ 4) * Real.log (2 * B * ((n : ℝ) ^ 3))) + 1)
      ≤ (U ^ 2) * ((U ^ 219) * L) := Nat.mul_le_mul hk hPlus1
    _ = (U ^ 221) * L := by
        have : (U ^ 2) * (U ^ 219) = U ^ 221 := by rw [← pow_add]
        rw [← mul_assoc, this]
    _ ≤ (U ^ 250) * L :=
        Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by omega) (by omega))

/-- Large-correlation (`U^{40} ≤ r_k`) 3-step capped neighbor-averaging core: chains
`one_mark_seed_h` (`f₁`), three iterations of `capped_averaging_step_h` (`f₂, f₃, f₄`), and
`config_pair_criterion` to produce a discrete `cfgWlColor` refinement within `averagingPinBound`. -/
private lemma averaging_large_rk_splitting
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C] [Nonempty V]
    (cfg : HomogeneousCoherentConfig V C)
    (hn_ge2 : 2 ≤ Fintype.card V)
    {domColor k : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    {h A₀ : ℕ} (hh : 2 ≤ h) (hA₀ : 1 ≤ A₀)
    (hBalK : cfg.nondomDeg domColor ≤ A₀ * cfg.valency k)
    (hμk_pos : 1 ≤ cfg.p domColor k k)
    (hValSq : (Fintype.card V : ℝ) ≤ 2 * ((cfg.valency k : ℝ) ^ 2))
    (hμk_lb : (7 : ℝ) / 8 *
      ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))) ≤
      (cfg.p domColor k k : ℝ))
    (hWinLB : 1 / (A₀ : ℝ) ≤
      (Fintype.card V : ℝ) * (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) ^ h))
    (hWinUB : (((Fintype.card V : ℝ) *
      (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) ^ h)) ^ 4) ≤
      ((A₀ : ℝ) ^ 2) +
        ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) /
          ((((A₀ + 2) * (2 ^ h) : ℕ) : ℝ) ^ 37))
    (hPhi : multiColorWeightedCorr cfg domColor k h ≤
      (A₀ : ℝ) * ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)))
    (hPR2 : ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
      (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) ≤ (A₀ : ℝ))
    (hWalkOff : ∀ z w : V, z ≠ w →
      multiColorWeightedWalk cfg domColor k h z w ≤
        (A₀ : ℝ) * (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
          ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ))))
    (hrk_big : ((((A₀ + 2) * (2 ^ h) : ℕ) : ℝ) ^ 40) ≤
      (nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) :
    ∃ pins : List V,
      pins.length ≤ averagingPinBound h A₀ (Fintype.card V) ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins) := by
  let U : ℕ := (A₀ + 2) * (2 ^ h)
  let U₀ : ℝ := (U : ℝ)
  let n : ℝ := (Fintype.card V : ℝ)
  let dk : ℝ := (cfg.valency k : ℝ)
  let pk : ℝ := dk / n
  let μk : ℝ := (cfg.p domColor k k : ℝ)
  let rk : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) / μk
  let Mh : ℝ := n * (pk ^ h)
  have hU_ge12_nat : 12 ≤ U := by
    dsimp [U]
    have h1 : 3 ≤ A₀ + 2 := by omega
    have h2 : 4 ≤ 2 ^ h := by
      have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
      omega
    exact Nat.mul_le_mul h1 h2
  have hU₀_ge12 : (12 : ℝ) ≤ U₀ := by dsimp [U₀]; exact_mod_cast hU_ge12_nat
  have hU₀_ge1 : (1 : ℝ) ≤ U₀ := by linarith only [hU₀_ge12]
  have hU₀_pos : 0 < U₀ := by linarith only [hU₀_ge12]
  have hU₀_cube : (1728 : ℝ) ≤ U₀ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hU₀_ge12 3
    linarith only [this]
  have hA₀_ge1 : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀
  have hA_le_U : (A₀ : ℝ) ≤ U₀ := by
    dsimp [U₀, U]
    have : A₀ * 1 ≤ (A₀ + 2) * (2 ^ h) :=
      Nat.mul_le_mul (by omega) (Nat.one_le_pow h 2 (by decide))
    rw [Nat.mul_one] at this
    exact_mod_cast this
  have h2h_le_U : ((2 : ℝ) ^ h) ≤ U₀ := by
    dsimp [U₀, U]
    have : 1 * (2 ^ h) ≤ (A₀ + 2) * (2 ^ h) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.one_mul] at this
    exact_mod_cast this
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_pos : 0 < dk := by dsimp [dk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfg.valency_pos k))
  have hpk_pos : 0 < pk := div_pos hdk_pos hn_pos
  have hμk_pos_R : 0 < μk := by dsimp [μk]; exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hμk_pos)
  have hrk_big' : U₀ ^ 40 ≤ rk := hrk_big
  have hrk_pos : 0 < rk := lt_of_lt_of_le (pow_pos hU₀_pos 40) hrk_big'
  -- Key consequences of `U₀^40 ≤ rk` and `pk * rk^2 ≤ A₀`:
  have hpkrk_ub : pk * rk ≤ 1 / (U₀ ^ 39) := by
    rw [le_div_iff₀ (pow_pos hU₀_pos 39)]
    have h1 : (pk * rk) * (U₀ ^ 40) ≤ (pk * rk) * rk :=
      mul_le_mul_of_nonneg_left hrk_big' (le_of_lt (mul_pos hpk_pos hrk_pos))
    have h2 : (pk * rk) * rk ≤ U₀ := by
      have hEq : (pk * rk) * rk = pk * (rk ^ 2) := by ring
      rw [hEq]; exact hPR2.trans hA_le_U
    have hPow : (pk * rk) * (U₀ ^ 40) = ((pk * rk) * (U₀ ^ 39)) * U₀ := by
      rw [show (40 : ℕ) = 39 + 1 from rfl, pow_succ]; ring
    have h3 : ((pk * rk) * (U₀ ^ 39)) * U₀ ≤ 1 * U₀ := by linarith only [h1, h2, hPow]
    exact le_of_mul_le_mul_right h3 hU₀_pos
  have hpk_ub : pk ≤ 1 / (U₀ ^ 79) := by
    rw [le_div_iff₀ (pow_pos hU₀_pos 79)]
    have hrk2 : U₀ ^ 80 ≤ rk ^ 2 := by
      calc
        U₀ ^ 80 = (U₀ ^ 40) ^ 2 := by rw [← pow_mul]
        _ ≤ rk ^ 2 := pow_le_pow_left₀ (by positivity) hrk_big' 2
    have h1 : pk * (U₀ ^ 80) ≤ pk * (rk ^ 2) :=
      mul_le_mul_of_nonneg_left hrk2 (le_of_lt hpk_pos)
    have h2 : pk * (rk ^ 2) ≤ U₀ := hPR2.trans hA_le_U
    have hPow : pk * (U₀ ^ 80) = (pk * (U₀ ^ 79)) * U₀ := by
      rw [show (80 : ℕ) = 79 + 1 from rfl, pow_succ]; ring
    have h3 : (pk * (U₀ ^ 79)) * U₀ ≤ 1 * U₀ := by linarith only [h1, h2, hPow]
    exact le_of_mul_le_mul_right h3 hU₀_pos
  have hpk_le1 : pk ≤ 1 := by
    have : (1 : ℝ) / (U₀ ^ 79) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ hU₀_ge1) (by positivity)
    exact hpk_ub.trans this
  have hdk_lb : U₀ ^ 78 ≤ dk := by
    have h1 : 1 / U₀ ≤ Mh :=
      (div_le_div_of_nonneg_left (by norm_num) (by linarith only [hA₀_ge1]) hA_le_U).trans hWinLB
    have hMh_eq : Mh = dk * (pk ^ (h - 1)) := by
      dsimp [Mh]
      have hhEq : h = (h - 1) + 1 := by omega
      rw [hhEq, pow_succ]
      dsimp [pk]
      field_simp [ne_of_gt hn_pos]
    have hPowLe : pk ^ (h - 1) ≤ pk := by
      have hm1 : 1 ≤ h - 1 := by omega
      calc
        pk ^ (h - 1) ≤ pk ^ 1 := pow_le_pow_of_le_one (le_of_lt hpk_pos) hpk_le1 hm1
        _ = pk := pow_one pk
    have h2 : 1 / U₀ ≤ dk * (1 / (U₀ ^ 79)) :=
      h1.trans (hMh_eq ▸ mul_le_mul_of_nonneg_left (hPowLe.trans hpk_ub) (le_of_lt hdk_pos))
    have h3 : (1 / U₀) * (U₀ ^ 79) ≤ (dk * (1 / (U₀ ^ 79))) * (U₀ ^ 79) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have hne : U₀ ≠ 0 := ne_of_gt hU₀_pos
    have hL : (1 / U₀) * (U₀ ^ 79) = U₀ ^ 78 := by
      rw [show (79 : ℕ) = 78 + 1 from rfl, pow_succ]; field_simp [hne]
    have hR : (dk * (1 / (U₀ ^ 79))) * (U₀ ^ 79) = dk := by
      have hne79 : U₀ ^ 79 ≠ 0 := ne_of_gt (pow_pos hU₀_pos 79)
      field_simp [hne79]
    linarith only [h3, hL, hR]
  have hn_lb : U₀ ^ 157 ≤ n := by
    have h1 : dk = pk * n := by dsimp [pk]; exact (div_mul_cancel₀ dk (ne_of_gt hn_pos)).symm
    have h2 : U₀ ^ 78 ≤ (1 / (U₀ ^ 79)) * n :=
      hdk_lb.trans (h1 ▸ mul_le_mul_of_nonneg_right hpk_ub (le_of_lt hn_pos))
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt (pow_pos hU₀_pos 79))
    have hL : (U₀ ^ 79) * (U₀ ^ 78) = U₀ ^ 157 := by rw [← pow_add]
    have hR : (U₀ ^ 79) * ((1 / (U₀ ^ 79)) * n) = n := by
      have hne : U₀ ^ 79 ≠ 0 := ne_of_gt (pow_pos hU₀_pos 79)
      field_simp [hne]
    linarith only [h3, hL, hR]
  have hρ1_ub : ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) ≤ (2 * n) / (U₀ ^ 78) := by
    have hρ_le : (cfg.nondomDeg domColor : ℝ) ≤ n / (U₀ ^ 78) := by
      have hNat : (cfg.nondomDeg domColor : ℝ) ≤ (A₀ : ℝ) * dk := by dsimp [dk]; exact_mod_cast hBalK
      have hdk_eq : dk = pk * n := by dsimp [pk]; exact (div_mul_cancel₀ dk (ne_of_gt hn_pos)).symm
      calc
        (cfg.nondomDeg domColor : ℝ)
          ≤ U₀ * (pk * n) := hNat.trans (hdk_eq ▸ mul_le_mul_of_nonneg_right hA_le_U (le_of_lt hdk_pos))
        _ ≤ U₀ * ((1 / (U₀ ^ 79)) * n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpk_ub (le_of_lt hn_pos)) hU₀_pos.le
        _ = n / (U₀ ^ 78) := by
            rw [show (79 : ℕ) = 78 + 1 from rfl, pow_succ]
            have hne : U₀ ≠ 0 := ne_of_gt hU₀_pos
            field_simp [hne]
    have h1_le : (1 : ℝ) ≤ n / (U₀ ^ 78) := by
      rw [le_div_iff₀ (pow_pos hU₀_pos 78), one_mul]
      exact (pow_le_pow_right₀ hU₀_ge1 (by omega : 78 ≤ 157)).trans hn_lb
    rw [Nat.cast_add, Nat.cast_one]
    exact (add_le_add h1_le hρ_le).trans (le_of_eq (by ring))
  have hDomMargin : (512 * ((2 : ℝ) ^ h)) * ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) ≤ n := by
    have h512 : 512 * ((2 : ℝ) ^ h) ≤ U₀ ^ 4 := by
      have h1 : (512 : ℝ) ≤ U₀ ^ 3 := by linarith only [hU₀_cube]
      calc
        512 * ((2 : ℝ) ^ h) ≤ (U₀ ^ 3) * U₀ := mul_le_mul h1 h2h_le_U (by positivity) (by positivity)
        _ = U₀ ^ 4 := by rw [← pow_succ]
    calc
      (512 * ((2 : ℝ) ^ h)) * ((1 + cfg.nondomDeg domColor : ℕ) : ℝ)
        ≤ (U₀ ^ 4) * ((2 * n) / (U₀ ^ 78)) :=
          mul_le_mul h512 hρ1_ub (Nat.cast_nonneg _) (by positivity)
      _ = (2 * n) / (U₀ ^ 74) := by
          rw [show (78 : ℕ) = 74 + 4 from rfl, pow_add]
          have hne4 : U₀ ^ 4 ≠ 0 := ne_of_gt (pow_pos hU₀_pos 4)
          field_simp [hne4]
      _ ≤ n := by
          rw [div_le_iff₀ (pow_pos hU₀_pos 74)]
          have hU74 : (2 : ℝ) ≤ U₀ ^ 74 := by
            have : (12 : ℝ) ^ 1 ≤ U₀ ^ 74 :=
              (pow_le_pow_left₀ (by norm_num) hU₀_ge12 1).trans
                (pow_le_pow_right₀ hU₀_ge1 (by omega))
            linarith only [this]
          nlinarith only [hU74, hn_pos]
  have hμk_ub : μk ≤ (9 : ℝ) / 8 * (dk * pk) := by
    have hDom2 : (512 * (2 ^ 2) : ℝ) * ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) ≤ n := by
      have h22 : ((2 : ℝ) ^ 2) ≤ (2 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hh
      have h1 : (512 * ((2 : ℝ) ^ 2)) * ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) ≤
          (512 * ((2 : ℝ) ^ h)) * ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [h22]) (Nat.cast_nonneg _)
      have h1' : (512 * (2 ^ 2) : ℝ) * ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) ≤
          (512 * ((2 : ℝ) ^ h)) * ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) := by
        simpa using h1
      exact h1'.trans hDomMargin
    have hRat := dom_prob_ratio_pow_le cfg hDomNe hDomSymm hk hkSymm 2 hDom2
    simp only [show 2 - 1 = 1 from rfl, pow_one] at hRat
    have hRat98 : ((μk / n) / (pk ^ 2)) ≤ (9 : ℝ) / 8 := hRat.trans (by norm_num)
    have hEq : (μk / n) / (pk ^ 2) = μk / (dk * pk) := by
      dsimp [pk]; field_simp [ne_of_gt hn_pos, ne_of_gt hdk_pos]
    rw [hEq, div_le_iff₀ (mul_pos hdk_pos hpk_pos)] at hRat98
    linarith only [hRat98]
  have hVarSmall2 : 2 * (A₀ : ℝ) * (pk * rk) ≤ (1 : ℝ) / 128 := by
    calc
      2 * (A₀ : ℝ) * (pk * rk) ≤ (2 * U₀) * (1 / (U₀ ^ 39)) :=
        mul_le_mul (by linarith only [hA_le_U]) hpkrk_ub (le_of_lt (mul_pos hpk_pos hrk_pos)) (by positivity)
      _ = 2 / (U₀ ^ 38) := by
          rw [show (39 : ℕ) = 38 + 1 from rfl, pow_succ]
          field_simp [ne_of_gt hU₀_pos]
      _ ≤ (1 : ℝ) / 128 := by
          rw [div_le_div_iff₀ (pow_pos hU₀_pos 38) (by norm_num)]
          have h256 : (256 : ℝ) ≤ U₀ ^ 3 := by linarith only [hU₀_cube]
          have hPow : U₀ ^ 3 ≤ U₀ ^ 38 := pow_le_pow_right₀ hU₀_ge1 (by omega)
          linarith only [h256, hPow]
  have hVS1_of_le_U8 : ∀ {κ_cur : ℝ}, κ_cur ≤ U₀ ^ 8 →
      (10 * (U₀ ^ 2) * κ_cur) / rk ≤ (1 : ℝ) / 128 := by
    intro κ_cur hκ_le
    rw [div_le_iff₀ hrk_pos]
    calc
      10 * (U₀ ^ 2) * κ_cur ≤ 10 * (U₀ ^ 2) * (U₀ ^ 8) :=
        mul_le_mul_of_nonneg_left hκ_le (by positivity)
      _ = 10 * (U₀ ^ 10) := by
          have : (U₀ ^ 2) * (U₀ ^ 8) = U₀ ^ 10 := by rw [← pow_add]
          linarith only [this]
      _ ≤ (1 / 128 : ℝ) * (U₀ ^ 40) := by
          have h1280 : (1280 : ℝ) ≤ U₀ ^ 3 := by linarith only [hU₀_cube]
          have hMul : 1280 * (U₀ ^ 10) ≤ (U₀ ^ 3) * (U₀ ^ 10) :=
            mul_le_mul_of_nonneg_right h1280 (by positivity)
          have hPow : (U₀ ^ 3) * (U₀ ^ 10) ≤ U₀ ^ 40 := by
            rw [← pow_add]; exact pow_le_pow_right₀ hU₀_ge1 (by omega)
          linarith only [hMul, hPow]
      _ ≤ (1 / 128 : ℝ) * rk := mul_le_mul_of_nonneg_left hrk_big' (by norm_num)
  -- Step 0: Seed `f₁` via `one_mark_seed_h`.
  have hrk_seed : 16 * U₀ * (A₀ : ℝ) ≤ rk := by
    have h16 : (16 : ℝ) ≤ U₀ ^ 2 := by nlinarith only [hU₀_ge12]
    have h1 : 16 * U₀ * (A₀ : ℝ) ≤ U₀ ^ 4 := by
      calc
        16 * U₀ * (A₀ : ℝ) ≤ ((U₀ ^ 2) * U₀) * U₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_right h16 hU₀_pos.le) hA_le_U
            (Nat.cast_nonneg _) (by positivity)
        _ = U₀ ^ 4 := by ring
    exact (h1.trans (pow_le_pow_right₀ hU₀_ge1 (by omega))).trans hrk_big'
  rcases one_mark_seed_h cfg hk hkSymm hh hA₀ hμk_pos hμk_lb hμk_ub hWinLB hPhi hrk_seed with
    ⟨Ω₁, hFin₁, μ₁, pins₁, f₁, hLen₁, hf₁, hMean₁_raw, hMax₁_raw, hPos₁, hPair₁⟩
  let _ := hFin₁
  let κ₁ : ℝ := 8 * U₀
  let φ₁ : ℝ := min rk (1 / (8 * U₀ * (pk * rk) * Mh))
  let Q₁ : ℝ := 2 / pk
  have hMh_pos : 0 < Mh := lt_of_lt_of_le (by positivity) hWinLB
  have hφ₁_pos : 0 < φ₁ := lt_min hrk_pos (div_pos (by norm_num) (by positivity))
  have hφ₁_le_rk : φ₁ ≤ rk := min_le_left _ _
  have hκ₁_ge1 : 1 ≤ κ₁ := by dsimp [κ₁]; linarith only [hU₀_ge12]
  have hκ₁_le_U2 : κ₁ ≤ U₀ ^ 2 := by dsimp [κ₁]; nlinarith only [hU₀_ge12]
  have hMean₁ : ∀ x : V, μ₁.expect (fun ω => f₁ ω x) ≤ κ₁ :=
    fun x => (hMean₁_raw x).trans (by dsimp [κ₁]; linarith only [hU₀_ge12])
  have hMax₁ : ∀ (ω : Ω₁) (x : V), f₁ ω x ≤ (κ₁ * n) / rk := by
    intro ω x
    refine (hMax₁_raw ω x).trans (div_le_div_of_nonneg_right ?_ (le_of_lt hrk_pos))
    dsimp [κ₁]; exact mul_le_mul_of_nonneg_right (by linarith only [hA_le_U]) (le_of_lt hn_pos)
  have hQ₁_nn : 0 ≤ (2 : ℝ) / ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) :=
    div_nonneg (by norm_num) (le_of_lt hpk_pos)
  -- Step 1: `f₁ → f₂`
  rcases capped_averaging_step_h μ₁ cfg hDomNe hDomSymm hk hkSymm hh hA₀ hValSq hBalK hDomMargin
    hμk_pos hμk_ub hWinLB hPhi hPR2 hWalkOff hLen₁ hf₁ hκ₁_ge1 hφ₁_pos hφ₁_le_rk
    hQ₁_nn (hVS1_of_le_U8 (hκ₁_le_U2.trans (pow_le_pow_right₀ hU₀_ge1 (by omega))))
    hVarSmall2 hMean₁ hMax₁ hPos₁ hPair₁ with
    ⟨Ω₂, hFin₂, μ₂, pins₂, f₂, hLen₂, hf₂, hMean₂, hMax₂, hPos₂, hPair₂⟩
  let _ := hFin₂
  let κ₂ : ℝ := (U₀ ^ 3) * κ₁
  let φ₂ : ℝ := φ₁ / (2 * Mh)
  let α : ℝ := 64 * (A₀ : ℝ) * (pk * rk)
  let Q₂ : ℝ := (2048 * (U₀ ^ 2)) * (κ₂ ^ 2) + α * Q₁
  have hκ₂_ge1 : 1 ≤ κ₂ := by
    dsimp [κ₂]; have : (1 : ℝ) ≤ U₀ ^ 3 := one_le_pow₀ hU₀_ge1; nlinarith only [this, hκ₁_ge1]
  have hκ₂_le_U5 : κ₂ ≤ U₀ ^ 5 := by
    dsimp [κ₂]
    calc
      (U₀ ^ 3) * κ₁ ≤ (U₀ ^ 3) * (U₀ ^ 2) := mul_le_mul_of_nonneg_left hκ₁_le_U2 (by positivity)
      _ = U₀ ^ 5 := by rw [← pow_add]
  have hMh_ub4 : Mh ^ 4 ≤ rk / (U₀ ^ 36) := by
    have hA2 : (A₀ : ℝ) ^ 2 ≤ rk / (12 * (U₀ ^ 37)) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        ((A₀ : ℝ) ^ 2) * (12 * (U₀ ^ 37))
          ≤ (U₀ ^ 2) * (U₀ * (U₀ ^ 37)) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hA_le_U 2)
              (mul_le_mul_of_nonneg_right hU₀_ge12 (by positivity)) (by positivity) (by positivity)
        _ = U₀ ^ 40 := by
            have : (U₀ ^ 2) * (U₀ * (U₀ ^ 37)) = (U₀ ^ 2) * (U₀ ^ 38) := by
              congr 1; rw [show (38 : ℕ) = 37 + 1 from rfl, pow_succ]; ring
            rw [this, ← pow_add]
        _ ≤ rk := hrk_big'
    have hWin' : Mh ^ 4 ≤ rk / (12 * (U₀ ^ 37)) + rk / (U₀ ^ 37) := by
      have hW : Mh ^ 4 ≤ (A₀ : ℝ) ^ 2 + rk / (U₀ ^ 37) := hWinUB
      linarith only [hW, hA2]
    have hCoeff : rk / (12 * (U₀ ^ 37)) + rk / (U₀ ^ 37) ≤ rk / (U₀ ^ 36) := by
      rw [show (37 : ℕ) = 36 + 1 from rfl, pow_succ]
      have h1 : rk / (12 * (U₀ ^ 36 * U₀)) + rk / (U₀ ^ 36 * U₀) =
          (rk / (U₀ ^ 36)) * ((13 : ℝ) / (12 * U₀)) := by
        have hne36 : U₀ ^ 36 ≠ 0 := ne_of_gt (pow_pos hU₀_pos 36)
        have hneU : U₀ ≠ 0 := ne_of_gt hU₀_pos
        field_simp [hne36, hneU]; ring
      rw [h1]
      have hLe1 : (13 : ℝ) / (12 * U₀) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hU₀_ge12]
      calc
        (rk / (U₀ ^ 36)) * ((13 : ℝ) / (12 * U₀))
          ≤ (rk / (U₀ ^ 36)) * 1 := mul_le_mul_of_nonneg_left hLe1 (by positivity)
        _ = rk / (U₀ ^ 36) := mul_one _
    exact hWin'.trans hCoeff
  let ψ : ℕ → ℝ := fun m => min rk (φ₁ / ((2 * Mh) ^ m))
  have hψ_pos : ∀ m : ℕ, 0 < ψ m :=
    fun m => lt_min hrk_pos (div_pos hφ₁_pos (pow_pos (by linarith only [hMh_pos]) m))
  have hψ_le_rk : ∀ m : ℕ, ψ m ≤ rk := fun _ => min_le_left _ _
  have hψ_step : ∀ m : ℕ, ψ (m + 1) ≤ (ψ m) / (2 * Mh) := by
    intro m
    have h2M_pos : 0 < 2 * Mh := by linarith only [hMh_pos]
    dsimp [ψ]
    rw [le_div_iff₀ h2M_pos]
    by_cases hle1 : 2 * Mh ≤ 1
    · have h1 : min rk (φ₁ / ((2 * Mh) ^ (m + 1))) * (2 * Mh) ≤ rk * (2 * Mh) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt h2M_pos)
      have h1' : rk * (2 * Mh) ≤ rk := by nlinarith only [hrk_pos, hle1]
      have h2 : min rk (φ₁ / ((2 * Mh) ^ (m + 1))) * (2 * Mh) ≤ φ₁ / ((2 * Mh) ^ m) := by
        calc
          min rk (φ₁ / ((2 * Mh) ^ (m + 1))) * (2 * Mh)
            ≤ (φ₁ / ((2 * Mh) ^ (m + 1))) * (2 * Mh) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt h2M_pos)
          _ = φ₁ / ((2 * Mh) ^ m) := by
              rw [pow_succ]
              have hneM : 2 * Mh ≠ 0 := ne_of_gt h2M_pos
              have hneP : (2 * Mh) ^ m ≠ 0 := ne_of_gt (pow_pos h2M_pos m)
              field_simp [hneM, hneP]
      exact le_min (h1.trans h1') h2
    · have hgt1 : 1 ≤ 2 * Mh := le_of_lt (not_le.1 hle1)
      have hPow1 : 1 ≤ (2 * Mh) ^ m := one_le_pow₀ hgt1
      have hDivLe : φ₁ / ((2 * Mh) ^ m) ≤ rk :=
        (div_le_self (le_of_lt hφ₁_pos) hPow1).trans hφ₁_le_rk
      rw [min_eq_right hDivLe]
      calc
        min rk (φ₁ / ((2 * Mh) ^ (m + 1))) * (2 * Mh)
          ≤ (φ₁ / ((2 * Mh) ^ (m + 1))) * (2 * Mh) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt h2M_pos)
        _ = φ₁ / ((2 * Mh) ^ m) := by
            rw [pow_succ]
            have hneM : 2 * Mh ≠ 0 := ne_of_gt h2M_pos
            have hneP : (2 * Mh) ^ m ≠ 0 := ne_of_gt (pow_pos h2M_pos m)
            field_simp [hneM, hneP]
  have hPos₂' : ∀ (ω : Ω₂) (x : V), 0 < f₂ ω x → (ψ 1) * dk ≤ f₂ ω x := by
    intro ω x hpos
    have h1 := hPos₂ ω x hpos
    have hEq0 : ψ 0 = φ₁ := by dsimp [ψ]; rw [pow_zero, div_one]; exact min_eq_right hφ₁_le_rk
    have hStep0 : ψ 1 ≤ φ₂ := by dsimp [φ₂]; rw [← hEq0]; exact hψ_step 0
    exact (mul_le_mul_of_nonneg_right hStep0 (le_of_lt hdk_pos)).trans h1
  -- Step 2: `f₂ → f₃`
  have hQ₂_nn : 0 ≤ Q₂ := by dsimp [Q₂, α, Q₁]; positivity
  rcases capped_averaging_step_h μ₂ cfg hDomNe hDomSymm hk hkSymm hh hA₀ hValSq hBalK hDomMargin
    hμk_pos hμk_ub hWinLB hPhi hPR2 hWalkOff hLen₂ hf₂ hκ₂_ge1 (hψ_pos 1) (hψ_le_rk 1)
    hQ₂_nn (hVS1_of_le_U8 (hκ₂_le_U5.trans (pow_le_pow_right₀ hU₀_ge1 (by omega))))
    hVarSmall2 hMean₂ hMax₂ hPos₂' hPair₂ with
    ⟨Ω₃, hFin₃, μ₃, pins₃, f₃, hLen₃, hf₃, hMean₃, hMax₃, hPos₃, hPair₃⟩
  let _ := hFin₃
  let κ₃ : ℝ := (U₀ ^ 3) * κ₂
  let Q₃ : ℝ := (2048 * (U₀ ^ 2)) * (κ₃ ^ 2) + α * Q₂
  have hκ₃_ge1 : 1 ≤ κ₃ := by
    dsimp [κ₃]; have : (1 : ℝ) ≤ U₀ ^ 3 := one_le_pow₀ hU₀_ge1; nlinarith only [this, hκ₂_ge1]
  have hκ₃_le_U8 : κ₃ ≤ U₀ ^ 8 := by
    dsimp [κ₃]
    calc
      (U₀ ^ 3) * κ₂ ≤ (U₀ ^ 3) * (U₀ ^ 5) := mul_le_mul_of_nonneg_left hκ₂_le_U5 (by positivity)
      _ = U₀ ^ 8 := by rw [← pow_add]
  have hPos₃' : ∀ (ω : Ω₃) (x : V), 0 < f₃ ω x → (ψ 2) * dk ≤ f₃ ω x := by
    intro ω x hpos
    exact (mul_le_mul_of_nonneg_right (hψ_step 1) (le_of_lt hdk_pos)).trans (hPos₃ ω x hpos)
  -- Step 3: `f₃ → f₄`
  have hQ₃_nn : 0 ≤ Q₃ := by dsimp [Q₃, α]; positivity
  rcases capped_averaging_step_h μ₃ cfg hDomNe hDomSymm hk hkSymm hh hA₀ hValSq hBalK hDomMargin
    hμk_pos hμk_ub hWinLB hPhi hPR2 hWalkOff hLen₃ hf₃ hκ₃_ge1 (hψ_pos 2) (hψ_le_rk 2)
    hQ₃_nn (hVS1_of_le_U8 hκ₃_le_U8) hVarSmall2 hMean₃ hMax₃ hPos₃' hPair₃ with
    ⟨Ω₄, hFin₄, μ₄, pins₄, f₄, hLen₄, hf₄, hMean₄, _hMax₄, hPos₄, hPair₄⟩
  let _ := hFin₄
  let κ₄ : ℝ := (U₀ ^ 3) * κ₃
  let Q₄ : ℝ := (2048 * (U₀ ^ 2)) * (κ₄ ^ 2) + α * Q₃
  have hκ₄_ge1 : 1 ≤ κ₄ := by
    dsimp [κ₄]; have : (1 : ℝ) ≤ U₀ ^ 3 := one_le_pow₀ hU₀_ge1; nlinarith only [this, hκ₃_ge1]
  have hκ₄_le_U11 : κ₄ ≤ U₀ ^ 11 := by
    dsimp [κ₄]
    calc
      (U₀ ^ 3) * κ₃ ≤ (U₀ ^ 3) * (U₀ ^ 8) := mul_le_mul_of_nonneg_left hκ₃_le_U8 (by positivity)
      _ = U₀ ^ 11 := by rw [← pow_add]
  have hPos₄' : ∀ (ω : Ω₄) (x : V), 0 < f₄ ω x → (ψ 3) * dk ≤ f₄ ω x := by
    intro ω x hpos
    exact (mul_le_mul_of_nonneg_right (hψ_step 2) (le_of_lt hdk_pos)).trans (hPos₄ ω x hpos)
  -- Bound `Q₄ ≤ U₀ ^ 28`:
  let Q_bar : ℝ := U₀ ^ 28
  have hQ_bar_ge1 : 1 ≤ Q_bar := one_le_pow₀ hU₀_ge1
  have hα_le1 : α ≤ 1 := by
    dsimp [α]
    have h64 : 64 * (A₀ : ℝ) ≤ U₀ ^ 3 := by
      have : (64 : ℝ) ≤ U₀ ^ 2 := by nlinarith only [hU₀_ge12]
      calc
        64 * (A₀ : ℝ) ≤ (U₀ ^ 2) * U₀ := mul_le_mul this hA_le_U (by positivity) (by positivity)
        _ = U₀ ^ 3 := by rw [← pow_succ]
    calc
      64 * (A₀ : ℝ) * (pk * rk) ≤ (U₀ ^ 3) * (1 / (U₀ ^ 39)) :=
        mul_le_mul h64 hpkrk_ub (le_of_lt (mul_pos hpk_pos hrk_pos)) (by positivity)
      _ ≤ (U₀ ^ 39) * (1 / (U₀ ^ 39)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hU₀_ge1 (by omega)) (by positivity)
      _ = 1 := mul_one_div_cancel (ne_of_gt (pow_pos hU₀_pos 39))
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hα3_Q1 : (α ^ 3) * Q₁ ≤ 1 := by
    dsimp [α, Q₁]
    have hAlg : ((64 * (A₀ : ℝ) * (pk * rk)) ^ 3) * (2 / pk) =
        (524288 * ((A₀ : ℝ) ^ 3)) * ((pk * (rk ^ 2)) * (pk * rk)) := by
      have hne : pk ≠ 0 := ne_of_gt hpk_pos
      field_simp [hne]; ring
    rw [hAlg]
    have hCoeff : 524288 * ((A₀ : ℝ) ^ 3) ≤ U₀ ^ 9 := by
      have h5 : (524288 : ℝ) ≤ U₀ ^ 6 := by
        have : (12 : ℝ) ^ 6 ≤ U₀ ^ 6 := pow_le_pow_left₀ (by norm_num) hU₀_ge12 6
        linarith only [this]
      have hA3 : (A₀ : ℝ) ^ 3 ≤ U₀ ^ 3 := pow_le_pow_left₀ (by positivity) hA_le_U 3
      calc
        524288 * ((A₀ : ℝ) ^ 3) ≤ (U₀ ^ 6) * (U₀ ^ 3) :=
          mul_le_mul h5 hA3 (by positivity) (by positivity)
        _ = U₀ ^ 9 := by rw [← pow_add]
    have hProd : (pk * (rk ^ 2)) * (pk * rk) ≤ U₀ * (1 / (U₀ ^ 39)) :=
      mul_le_mul (hPR2.trans hA_le_U) hpkrk_ub (le_of_lt (mul_pos hpk_pos hrk_pos)) hU₀_pos.le
    calc
      (524288 * ((A₀ : ℝ) ^ 3)) * ((pk * (rk ^ 2)) * (pk * rk))
        ≤ (U₀ ^ 9) * (U₀ * (1 / (U₀ ^ 39))) :=
          mul_le_mul hCoeff hProd (by positivity) (by positivity)
      _ = (U₀ ^ 10) / (U₀ ^ 39) := by
          have : (U₀ ^ 9) * U₀ = U₀ ^ 10 := by rw [← pow_succ]
          rw [← mul_assoc, this, mul_one_div]
      _ ≤ 1 := div_le_one_of_le₀ (pow_le_pow_right₀ hU₀_ge1 (by omega)) (by positivity)
  have hQ₄_le : Q₄ ≤ Q_bar := by
    have hExpand : Q₄ = (2048 * (U₀ ^ 2)) * ((κ₄ ^ 2) + α * (κ₃ ^ 2) + (α ^ 2) * (κ₂ ^ 2)) +
        (α ^ 3) * Q₁ := by dsimp [Q₄, Q₃, Q₂]; ring
    rw [hExpand]
    have hκ4_2 : κ₄ ^ 2 ≤ U₀ ^ 22 := by
      calc
        κ₄ ^ 2 ≤ (U₀ ^ 11) ^ 2 := pow_le_pow_left₀ (by linarith only [hκ₄_ge1]) hκ₄_le_U11 2
        _ = U₀ ^ 22 := by rw [← pow_mul]
    have hκ3_2 : α * (κ₃ ^ 2) ≤ U₀ ^ 22 := by
      calc
        α * (κ₃ ^ 2) ≤ 1 * ((U₀ ^ 8) ^ 2) :=
          mul_le_mul hα_le1 (pow_le_pow_left₀ (by linarith only [hκ₃_ge1]) hκ₃_le_U8 2)
            (sq_nonneg _) (by norm_num)
        _ = U₀ ^ 16 := by rw [one_mul, ← pow_mul]
        _ ≤ U₀ ^ 22 := pow_le_pow_right₀ hU₀_ge1 (by omega)
    have hκ2_2 : (α ^ 2) * (κ₂ ^ 2) ≤ U₀ ^ 22 := by
      have hα2 : α ^ 2 ≤ 1 := by nlinarith only [hα_nn, hα_le1]
      calc
        (α ^ 2) * (κ₂ ^ 2) ≤ 1 * ((U₀ ^ 5) ^ 2) :=
          mul_le_mul hα2 (pow_le_pow_left₀ (by linarith only [hκ₂_ge1]) hκ₂_le_U5 2)
            (sq_nonneg _) (by norm_num)
        _ = U₀ ^ 10 := by rw [one_mul, ← pow_mul]
        _ ≤ U₀ ^ 22 := pow_le_pow_right₀ hU₀_ge1 (by omega)
    have hSumK : (2048 * (U₀ ^ 2)) * ((κ₄ ^ 2) + α * (κ₃ ^ 2) + (α ^ 2) * (κ₂ ^ 2)) + 1 ≤
        U₀ ^ 28 := by
      have h1 : (2048 * (U₀ ^ 2)) * ((κ₄ ^ 2) + α * (κ₃ ^ 2) + (α ^ 2) * (κ₂ ^ 2)) ≤
          6144 * (U₀ ^ 24) := by
        have h3 : (κ₄ ^ 2) + α * (κ₃ ^ 2) + (α ^ 2) * (κ₂ ^ 2) ≤ 3 * (U₀ ^ 22) := by
          linarith only [hκ4_2, hκ3_2, hκ2_2]
        calc
          (2048 * (U₀ ^ 2)) * ((κ₄ ^ 2) + α * (κ₃ ^ 2) + (α ^ 2) * (κ₂ ^ 2))
            ≤ (2048 * (U₀ ^ 2)) * (3 * (U₀ ^ 22)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 6144 * ((U₀ ^ 2) * (U₀ ^ 22)) := by ring
          _ = 6144 * (U₀ ^ 24) := by rw [← pow_add]
      have h6145 : (6145 : ℝ) ≤ U₀ ^ 4 := by
        have : (12 : ℝ) ^ 4 ≤ U₀ ^ 4 := pow_le_pow_left₀ (by norm_num) hU₀_ge12 4
        linarith only [this]
      have hU24_ge1 : (1 : ℝ) ≤ U₀ ^ 24 := one_le_pow₀ hU₀_ge1
      have h2 : 6144 * (U₀ ^ 24) + 1 ≤ (U₀ ^ 4) * (U₀ ^ 24) := by
        nlinarith only [h6145, hU24_ge1]
      have hEq28 : (U₀ ^ 4) * (U₀ ^ 24) = U₀ ^ 28 := by rw [← pow_add]
      linarith only [h1, h2, hEq28]
    dsimp [Q_bar]
    linarith only [hα3_Q1, hSumK]
  -- Lower bound `ψ 3 ≥ 256 * Q_bar`:
  have hψ3_ge : 256 * Q_bar ≤ ψ 3 := by
    have h256Q : 256 * Q_bar ≤ U₀ ^ 31 := by
      dsimp [Q_bar]
      have h256 : (256 : ℝ) ≤ U₀ ^ 3 := by linarith only [hU₀_cube]
      calc
        256 * (U₀ ^ 28) ≤ (U₀ ^ 3) * (U₀ ^ 28) := mul_le_mul_of_nonneg_right h256 (by positivity)
        _ = U₀ ^ 31 := by rw [← pow_add]
    refine h256Q.trans (le_min ((pow_le_pow_right₀ hU₀_ge1 (by omega)).trans hrk_big') ?_)
    have hDenEq : (2 * Mh) ^ 3 = 8 * (Mh ^ 3) := by ring
    rw [hDenEq, le_div_iff₀ (by positivity)]
    dsimp [φ₁]
    refine le_min ?_ ?_
    · by_cases hM1 : Mh ≤ 1
      · have hM3 : Mh ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hMh_pos) hM1
        have h8 : (8 : ℝ) ≤ U₀ := by linarith only [hU₀_ge12]
        calc
          (U₀ ^ 31) * (8 * (Mh ^ 3)) ≤ (U₀ ^ 31) * (U₀ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h8 hM3 (by positivity) hU₀_pos.le) (by positivity)
          _ = U₀ ^ 32 := by rw [mul_one, ← pow_succ]
          _ ≤ U₀ ^ 40 := pow_le_pow_right₀ hU₀_ge1 (by omega)
          _ ≤ rk := hrk_big'
      · have hM_gt1 : 1 ≤ Mh := le_of_lt (not_le.1 hM1)
        have hM3_le4 : Mh ^ 3 ≤ Mh ^ 4 := pow_le_pow_right₀ hM_gt1 (by omega)
        calc
          (U₀ ^ 31) * (8 * (Mh ^ 3))
            ≤ (U₀ ^ 31) * (U₀ * (rk / (U₀ ^ 36))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (by linarith only [hU₀_ge12]) (hM3_le4.trans hMh_ub4)
                  (by positivity) hU₀_pos.le)
                (by positivity)
          _ = rk * ((U₀ ^ 32) / (U₀ ^ 36)) := by
              have : (U₀ ^ 31) * U₀ = U₀ ^ 32 := by rw [← pow_succ]
              rw [← mul_assoc, this]; ring
          _ ≤ rk * 1 := mul_le_mul_of_nonneg_left
              (div_le_one_of_le₀ (pow_le_pow_right₀ hU₀_ge1 (by omega)) (by positivity))
              (le_of_lt hrk_pos)
          _ = rk := mul_one rk
    · have hProd4 : (pk * rk) * (Mh ^ 4) ≤ 1 / (U₀ ^ 35) := by
        calc
          (pk * rk) * (Mh ^ 4) ≤ (pk * rk) * (rk / (U₀ ^ 36)) :=
            mul_le_mul_of_nonneg_left hMh_ub4 (le_of_lt (mul_pos hpk_pos hrk_pos))
          _ = (pk * (rk ^ 2)) / (U₀ ^ 36) := by ring
          _ ≤ U₀ / (U₀ ^ 36) :=
              div_le_div_of_nonneg_right (hPR2.trans hA_le_U) (by positivity)
          _ = 1 / (U₀ ^ 35) := by
              rw [show (36 : ℕ) = 35 + 1 from rfl, pow_succ]
              field_simp [ne_of_gt hU₀_pos]
      rw [le_div_iff₀ (by positivity)]
      have hRew : (U₀ ^ 31) * (8 * (Mh ^ 3)) * (8 * U₀ * (pk * rk) * Mh) =
          (64 * (U₀ ^ 32)) * ((pk * rk) * (Mh ^ 4)) := by
        have : (U₀ ^ 31) * U₀ = U₀ ^ 32 := by rw [← pow_succ]
        calc
          (U₀ ^ 31) * (8 * (Mh ^ 3)) * (8 * U₀ * (pk * rk) * Mh)
            = 64 * ((U₀ ^ 31) * U₀) * ((pk * rk) * ((Mh ^ 3) * Mh)) := by ring
          _ = (64 * (U₀ ^ 32)) * ((pk * rk) * (Mh ^ 4)) := by rw [this, ← pow_succ]
      rw [hRew]
      calc
        (64 * (U₀ ^ 32)) * ((pk * rk) * (Mh ^ 4))
          ≤ ((U₀ ^ 2) * (U₀ ^ 32)) * (1 / (U₀ ^ 35)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith only [hU₀_ge12]) (by positivity))
              hProd4 (by positivity) (by positivity)
        _ = (U₀ ^ 34) / (U₀ ^ 35) := by rw [← pow_add, mul_one_div]
        _ ≤ 1 := div_le_one_of_le₀ (pow_le_pow_right₀ hU₀_ge1 (by omega)) (by positivity)
  -- Verify `hDomMass` and `hLocalCap` for `config_pair_criterion`:
  have hDomMass : ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) * κ₄ ≤ n / 16 := by
    calc
      ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) * κ₄
        ≤ ((2 * n) / (U₀ ^ 78)) * (U₀ ^ 11) :=
          mul_le_mul hρ1_ub hκ₄_le_U11 (by linarith only [hκ₄_ge1]) (by positivity)
      _ = (2 * n) / (U₀ ^ 67) := by
          rw [show (78 : ℕ) = 67 + 11 from rfl, pow_add]
          have hne11 : U₀ ^ 11 ≠ 0 := ne_of_gt (pow_pos hU₀_pos 11)
          field_simp [hne11]
      _ ≤ n / 16 := by
          rw [div_le_div_iff₀ (pow_pos hU₀_pos 67) (by norm_num)]
          have h32 : (32 : ℝ) ≤ U₀ ^ 67 := by
            have : (12 : ℝ) ^ 2 ≤ U₀ ^ 67 :=
              (pow_le_pow_left₀ (by norm_num) hU₀_ge12 2).trans
                (pow_le_pow_right₀ hU₀_ge1 (by omega))
            linarith only [this]
          nlinarith only [h32, hn_pos]
  have hLocalCap : ((maxInOverlap cfg k + 1 : ℕ) : ℝ) * κ₄ ≤ dk / 16 := by
    have hMaxOv : (maxInOverlap cfg k : ℝ) ≤ (2 * dk) / (U₀ ^ 39) := by
      rw [maxInOverlap_eq_max_dom_nondom cfg hDomNe hkSymm]
      have hΛ_eq : (nondomMaxOverlap cfg domColor k : ℝ) = μk * rk := by
        dsimp [rk]; rw [mul_div_cancel₀ _ (ne_of_gt hμk_pos_R)]
      have h1 : ((max (cfg.p domColor k k) (nondomMaxOverlap cfg domColor k) : ℕ) : ℝ) ≤
          μk * rk := by
        rw [Nat.cast_max, hΛ_eq]
        refine max_le ?_ le_rfl
        have hrk1 : 1 ≤ rk := (one_le_pow₀ hU₀_ge1).trans hrk_big'
        have : 1 * μk ≤ rk * μk := mul_le_mul_of_nonneg_right hrk1 (le_of_lt hμk_pos_R)
        linarith only [this]
      have hμ2 : μk ≤ 2 * (dk * pk) := hμk_ub.trans (by nlinarith only [hdk_pos, hpk_pos])
      calc
        ((max (cfg.p domColor k k) (nondomMaxOverlap cfg domColor k) : ℕ) : ℝ)
          ≤ (2 * (dk * pk)) * rk := h1.trans (mul_le_mul_of_nonneg_right hμ2 (le_of_lt hrk_pos))
        _ = (2 * dk) * (pk * rk) := by ring
        _ ≤ (2 * dk) * (1 / (U₀ ^ 39)) := mul_le_mul_of_nonneg_left hpkrk_ub (by positivity)
        _ = (2 * dk) / (U₀ ^ 39) := by ring
    have h1_le_dk : (1 : ℝ) ≤ dk / (U₀ ^ 39) := by
      rw [le_div_iff₀ (pow_pos hU₀_pos 39), one_mul]
      exact (pow_le_pow_right₀ hU₀_ge1 (by omega)).trans hdk_lb
    have hOv1 : ((maxInOverlap cfg k + 1 : ℕ) : ℝ) ≤ (3 * dk) / (U₀ ^ 39) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (add_le_add hMaxOv h1_le_dk).trans (le_of_eq (by ring))
    calc
      ((maxInOverlap cfg k + 1 : ℕ) : ℝ) * κ₄
        ≤ ((3 * dk) / (U₀ ^ 39)) * (U₀ ^ 11) :=
          mul_le_mul hOv1 hκ₄_le_U11 (by linarith only [hκ₄_ge1]) (by positivity)
      _ = (3 * dk) / (U₀ ^ 28) := by
          rw [show (39 : ℕ) = 28 + 11 from rfl, pow_add]
          have hne11 : U₀ ^ 11 ≠ 0 := ne_of_gt (pow_pos hU₀_pos 11)
          field_simp [hne11]
      _ ≤ dk / 16 := by
          rw [div_le_div_iff₀ (pow_pos hU₀_pos 28) (by norm_num)]
          have h48 : (48 : ℝ) ≤ U₀ ^ 28 := by
            have : (12 : ℝ) ^ 2 ≤ U₀ ^ 28 :=
              (pow_le_pow_left₀ (by norm_num) hU₀_ge12 2).trans
                (pow_le_pow_right₀ hU₀_ge1 (by omega))
            linarith only [this]
          nlinarith only [h48, hdk_pos]
  -- Apply `config_pair_criterion` to `f₄`!
  have hMuLB' : (7 : ℝ) / 8 * ((dk ^ 2) / n) ≤ μk := by
    have : dk * pk = (dk ^ 2) / n := by dsimp [pk]; ring
    rwa [← this]
  have hLen₄' : ∀ ω : Ω₄, (pins₄ ω).length ≤ 4 * h - 3 := by
    intro ω
    have h1 := hLen₄ ω
    omega
  have hPosLB₄ : ∀ (ω : Ω₄) (x : V), 0 < f₄ ω x → 256 * Q_bar * dk ≤ f₄ ω x :=
    fun ω x hpos => (mul_le_mul_of_nonneg_right hψ3_ge (le_of_lt hdk_pos)).trans (hPos₄' ω x hpos)
  have hPairUB₄ : ∀ x y : V, x ≠ y →
      μ₄.expect (fun ω => cfgWalkAvg cfg k (f₄ ω) x * cfgWalkAvg cfg k (f₄ ω) y) ≤ Q_bar :=
    fun x y hxy => (hPair₄ x y hxy).trans hQ₄_le
  rcases config_pair_criterion μ₄ cfg hn_ge2 hDomNe hDomSymm hk hkSymm hValSq hMuLB'
    hLen₄' hf₄ hQ_bar_ge1 hκ₄_ge1 hDomMass hLocalCap hMean₄ hPosLB₄ hPairUB₄ with
    ⟨pins, hPinsLen, hDisc⟩
  refine ⟨pins, ?_, hDisc⟩
  have hn_not_le1 : ¬ Fintype.card V ≤ 1 := by omega
  dsimp [averagingPinBound]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn_not_le1)]
  have hk_step_le : 4 * h - 3 ≤ U ^ 2 := by
    have hh_le : h ≤ 2 ^ h := le_of_lt (Nat.lt_two_pow_self)
    have h2h_nat : 2 ^ h ≤ U := by
      dsimp [U]
      have h1 := Nat.mul_le_mul_right (2 ^ h) (show 1 ≤ A₀ + 2 by omega)
      rw [Nat.one_mul] at h1
      exact h1
    have h4U : 4 * U ≤ U ^ 2 := by nlinarith only [hU_ge12_nat]
    omega
  have hB_ge1 : (1 : ℝ) ≤ 256 * Q_bar := by linarith only [hQ_bar_ge1]
  have hB_ub : 256 * Q_bar ≤ (U : ℝ) ^ 43 := by
    dsimp [Q_bar, U₀]
    have h256 : (256 : ℝ) ≤ (U : ℝ) ^ 3 := by dsimp [U₀] at hU₀_cube; linarith only [hU₀_cube]
    calc
      256 * ((U : ℝ) ^ 28) ≤ ((U : ℝ) ^ 3) * ((U : ℝ) ^ 28) :=
        mul_le_mul_of_nonneg_right h256 (by positivity)
      _ = (U : ℝ) ^ 31 := by rw [← pow_add]
      _ ≤ (U : ℝ) ^ 43 := pow_le_pow_right₀ hU₀_ge1 (by omega)
  exact hPinsLen.trans (pin_bound_le_averagingPinBound hU_ge12_nat hn_ge2 hk_step_le hB_ge1 hB_ub)

/-- **General-`h` Multi-Color Capped Neighbor-Averaging Splitting Theorem**:
For any arbitrary-rank homogeneous coherent configuration `cfg` with dominant symmetric color
`domColor`, symmetric nondominant constituent `k ∈ J`, tuple arity `h ≥ 2`, and parameter `A₀ ≥ 1`:
whenever `2 * (1 + ρ) ≤ |V|`, `ρ ≤ A₀ * d_k`, `2 * maxInOverlap + 2 ≤ d_k`,
`(7 / 8) * d_k * p_k ≤ μ_k`, `1 / A₀ ≤ |V| * p_k^h`, `(|V| * p_k^h)^4 ≤ A₀^2 + r_k / U₀^{37}`,
`Φ_h ≤ A₀ * r_k`, `p_k * r_k^2 ≤ A₀`, and `𝒦_h(z, w) ≤ A₀ * p_k * r_k` (`z ≠ w`), naive
1-dimensional configuration refinement `cfgWlColor` splits `cfg` completely within
`averagingPinBound h A₀ |V| = O_{h, A₀}(log |V|)` individualizations, even as the multi-color
correlation `r_k = (max_{ℓ ∈ J} p^ℓ_{k, k}) / μ_k` diverges to `∞`. -/
theorem coherentConfig_multicolor_averaging_splitting
    {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    (cfg : HomogeneousCoherentConfig V C) {domColor k : C}
    (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    {h A₀ : ℕ} (hh : 2 ≤ h) (hA₀ : 1 ≤ A₀)
    (hDom : 2 * (1 + cfg.nondomDeg domColor) ≤ Fintype.card V)
    (hBalK : cfg.nondomDeg domColor ≤ A₀ * cfg.valency k)
    (hSep : 2 * maxInOverlap cfg k + 2 ≤ cfg.valency k)
    (hμk_lb : (7 : ℝ) / 8 *
      ((cfg.valency k : ℝ) * ((cfg.valency k : ℝ) / (Fintype.card V : ℝ))) ≤
      (cfg.p domColor k k : ℝ))
    (hWinLB : 1 / (A₀ : ℝ) ≤
      (Fintype.card V : ℝ) * (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) ^ h))
    (hWinUB : (((Fintype.card V : ℝ) *
      (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) ^ h)) ^ 4) ≤
      ((A₀ : ℝ) ^ 2) +
        ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) /
          ((((A₀ + 2) * (2 ^ h) : ℕ) : ℝ) ^ 37))
    (hPhi : multiColorWeightedCorr cfg domColor k h ≤
      (A₀ : ℝ) * ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)))
    (hPR2 : ((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
      (((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)) ^ 2) ≤ (A₀ : ℝ))
    (hWalkOff : ∀ z w : V, z ≠ w →
      multiColorWeightedWalk cfg domColor k h z w ≤
        (A₀ : ℝ) * (((cfg.valency k : ℝ) / (Fintype.card V : ℝ)) *
          ((nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)))) :
    ∃ pins : List V,
      pins.length ≤ averagingPinBound h A₀ (Fintype.card V) ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins) := by
  by_cases hn1 : Fintype.card V ≤ 1
  · refine ⟨[], ?_, ?_⟩
    · simp [averagingPinBound, hn1]
    · intro u v _
      exact Fintype.card_le_one_iff.1 hn1 u v
  have hn_ge2 : 2 ≤ Fintype.card V := by omega
  have _ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let U : ℕ := (A₀ + 2) * (2 ^ h)
  have hU_ge12 : 12 ≤ U := by
    dsimp [U]
    have h1 : 3 ≤ A₀ + 2 := by omega
    have h2 : 4 ≤ 2 ^ h := by
      have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
      omega
    exact Nat.mul_le_mul h1 h2
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos (α := V))
  have hdk_pos : (0 : ℝ) < (cfg.valency k : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (cfg.valency_pos k))
  have hμk_pos : 1 ≤ cfg.p domColor k k := by
    have hposR : (0 : ℝ) < (cfg.p domColor k k : ℝ) :=
      lt_of_lt_of_le (by positivity) hμk_lb
    have hposN : 0 < cfg.p domColor k k := by exact_mod_cast hposR
    omega
  have hk_ne_diag : k ≠ cfg.diagColor := (cfg.mem_nondomColors_iff domColor k).1 hk |>.2
  have hn_eq : Fintype.card V = 1 + cfg.valency domColor + cfg.nondomDeg domColor :=
    cfg.card_V_eq_one_add_dom_add_nondom hDomNe
  have hn_le_2n₁ : Fintype.card V ≤ 2 * cfg.valency domColor := by omega
  have hn₁_μk : cfg.valency domColor * cfg.p domColor k k ≤ (cfg.valency k) ^ 2 := by
    have hTri := valency_mul_p_transpose_eq cfg domColor k
    rw [hkSymm, hDomSymm] at hTri
    have hRow := one_add_p_dom_add_nondomLambda_eq_valency cfg hDomNe hk_ne_diag
    have hp_le : cfg.p k k domColor ≤ cfg.valency k := by omega
    calc
      cfg.valency domColor * cfg.p domColor k k
        = cfg.valency k * cfg.p k k domColor := hTri
      _ ≤ cfg.valency k * cfg.valency k := Nat.mul_le_mul_left _ hp_le
      _ = (cfg.valency k) ^ 2 := (sq _).symm
  have hn_μk_le : Fintype.card V * cfg.p domColor k k ≤ 2 * ((cfg.valency k) ^ 2) := by
    calc
      Fintype.card V * cfg.p domColor k k
        ≤ (2 * cfg.valency domColor) * cfg.p domColor k k := Nat.mul_le_mul_right _ hn_le_2n₁
      _ = 2 * (cfg.valency domColor * cfg.p domColor k k) := by ring
      _ ≤ 2 * ((cfg.valency k) ^ 2) := Nat.mul_le_mul_left 2 hn₁_μk
  have hValSq_nat : Fintype.card V ≤ 2 * ((cfg.valency k) ^ 2) := by
    calc
      Fintype.card V = Fintype.card V * 1 := (Nat.mul_one _).symm
      _ ≤ Fintype.card V * cfg.p domColor k k := Nat.mul_le_mul_left _ hμk_pos
      _ ≤ 2 * ((cfg.valency k) ^ 2) := hn_μk_le
  have hValSq : (Fintype.card V : ℝ) ≤ 2 * ((cfg.valency k : ℝ) ^ 2) := by
    exact_mod_cast hValSq_nat
  let rk : ℝ := (nondomMaxOverlap cfg domColor k : ℝ) / (cfg.p domColor k k : ℝ)
  by_cases hrk_big : ((U : ℝ) ^ 40) ≤ rk
  · exact averaging_large_rk_splitting cfg hn_ge2 hDomNe hDomSymm hk hkSymm hh hA₀
      hBalK hμk_pos hValSq hμk_lb hWinLB hWinUB hPhi hPR2 hWalkOff hrk_big
  · have hrk_lt : rk < (U : ℝ) ^ 40 := not_le.1 hrk_big
    let K₀ : ℕ := 2 * (U ^ 40)
    have hK₀_pos : 1 ≤ K₀ := by
      dsimp [K₀]; have := Nat.one_le_pow 40 U (by omega); omega
    have hOverlap : Fintype.card V * max 1 (maxInOverlap cfg k) ≤ K₀ * (cfg.valency k) ^ 2 := by
      have hU40_pos : 1 ≤ U ^ 40 := Nat.one_le_pow 40 U (by omega)
      rw [maxInOverlap_eq_max_dom_nondom cfg hDomNe hkSymm]
      rcases max_cases 1 (max (cfg.p domColor k k) (nondomMaxOverlap cfg domColor k)) with
        ⟨hEq1, _⟩ | ⟨hEq2, _⟩
      · rw [hEq1, Nat.mul_one]
        calc
          Fintype.card V ≤ 2 * ((cfg.valency k) ^ 2) := hValSq_nat
          _ = (2 * 1) * ((cfg.valency k) ^ 2) := by ring
          _ ≤ (2 * (U ^ 40)) * ((cfg.valency k) ^ 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hU40_pos)
      · rw [hEq2]
        rcases max_cases (cfg.p domColor k k) (nondomMaxOverlap cfg domColor k) with
          ⟨hEqD, _⟩ | ⟨hEqN, _⟩
        · rw [hEqD]
          calc
            Fintype.card V * cfg.p domColor k k ≤ 2 * ((cfg.valency k) ^ 2) := hn_μk_le
            _ = (2 * 1) * ((cfg.valency k) ^ 2) := by ring
            _ ≤ (2 * (U ^ 40)) * ((cfg.valency k) ^ 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hU40_pos)
        · rw [hEqN]
          have hμ_pos_R : (0 : ℝ) < (cfg.p domColor k k : ℝ) := by exact_mod_cast hμk_pos
          have hΛ_le_R : (nondomMaxOverlap cfg domColor k : ℝ) ≤
              (cfg.p domColor k k : ℝ) * ((U : ℝ) ^ 40) := by
            have h1 := (div_lt_iff₀ hμ_pos_R).1 hrk_lt
            linarith only [h1]
          have hMulR : (Fintype.card V : ℝ) * (nondomMaxOverlap cfg domColor k : ℝ) ≤
              (K₀ : ℝ) * ((cfg.valency k : ℝ) ^ 2) := by
            have hnμR : (Fintype.card V : ℝ) * (cfg.p domColor k k : ℝ) ≤
                2 * ((cfg.valency k : ℝ) ^ 2) := by exact_mod_cast hn_μk_le
            calc
              (Fintype.card V : ℝ) * (nondomMaxOverlap cfg domColor k : ℝ)
                ≤ (Fintype.card V : ℝ) * ((cfg.p domColor k k : ℝ) * ((U : ℝ) ^ 40)) :=
                  mul_le_mul_of_nonneg_left hΛ_le_R (le_of_lt hn_pos)
              _ = ((Fintype.card V : ℝ) * (cfg.p domColor k k : ℝ)) * ((U : ℝ) ^ 40) := by ring
              _ ≤ (2 * ((cfg.valency k : ℝ) ^ 2)) * ((U : ℝ) ^ 40) :=
                  mul_le_mul_of_nonneg_right hnμR (by positivity)
              _ = (K₀ : ℝ) * ((cfg.valency k : ℝ) ^ 2) := by dsimp [K₀]; push_cast; ring
          exact_mod_cast hMulR
    rcases coherentConfig_directed_overlap_splitting cfg hk_ne_diag hK₀_pos hOverlap hSep with
      ⟨pins, hPinsLen, hDisc⟩
    refine ⟨pins, ?_, hDisc⟩
    dsimp [directedOverlapPinBound] at hPinsLen
    dsimp [averagingPinBound]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn1)] at hPinsLen ⊢
    let B_dir : ℝ := 64 * (((min K₀ (Fintype.card V) : ℕ) : ℝ) + 1)
    have hB_ge1 : (1 : ℝ) ≤ B_dir := by
      dsimp [B_dir]
      have hnn : (0 : ℝ) ≤ ((min K₀ (Fintype.card V) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith only [hnn]
    have hB_ub : B_dir ≤ (U : ℝ) ^ 43 := by
      have hMinLe : ((min K₀ (Fintype.card V) : ℕ) : ℝ) ≤ 2 * ((U : ℝ) ^ 40) := by
        have : min K₀ (Fintype.card V) ≤ K₀ := Nat.min_le_left _ _
        have hR : ((min K₀ (Fintype.card V) : ℕ) : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast this
        have hKeq : (K₀ : ℝ) = 2 * ((U : ℝ) ^ 40) := by dsimp [K₀]; push_cast; rfl
        rwa [hKeq] at hR
      have hU_R : (12 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_ge12
      have hU1 : (1 : ℝ) ≤ (U : ℝ) := by linarith only [hU_R]
      have hU40_ge1 : (1 : ℝ) ≤ (U : ℝ) ^ 40 := one_le_pow₀ hU1
      have h1 : B_dir ≤ 192 * ((U : ℝ) ^ 40) := by dsimp [B_dir]; linarith only [hMinLe, hU40_ge1]
      have h192 : (192 : ℝ) ≤ (U : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hU_R 3
        linarith only [this]
      calc
        B_dir ≤ ((U : ℝ) ^ 3) * ((U : ℝ) ^ 40) :=
          h1.trans (mul_le_mul_of_nonneg_right h192 (by positivity))
        _ = (U : ℝ) ^ 43 := by rw [← pow_add]
    have h1Step : 1 ≤ U ^ 2 := Nat.one_le_pow 2 U (by omega)
    have hBound := pin_bound_le_averagingPinBound hU_ge12 hn_ge2 h1Step hB_ge1 hB_ub
    rw [Nat.one_mul] at hBound
    exact hPinsLen.trans hBound

end MasterAveragingTheorem

end TruthMines.NonGeometricConfigSplitting
