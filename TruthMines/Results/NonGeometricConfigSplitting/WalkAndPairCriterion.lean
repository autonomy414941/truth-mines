module

public import TruthMines.Results.NonGeometricConfigSplitting.DirectedProgress

/-!
# Constituent Walk Operator and Arbitrary-Rank Configuration Pair Criterion

Develops the normalized constituent walk operator `cfgWalkAvg` (`P_k`), `cfgWlColor`-visible random
densities (`IsRandomCfgDensity`), and the eigenvalue-free configuration pair criterion
(`config_pair_criterion`) driving `coherentConfig_multicolor_averaging_splitting`:

* **Walk Operator Stability (`cfgWalkAvg_eq_of_isConfigStable`)**:
  Preserves invariance of vertex functions under every configuration-stable coloring `χ`.
* **Arbitrary-Rank Configuration Pair Criterion (`config_pair_criterion`)**:
  Generalizes Novotný's SRG pair criterion (`arXiv:2612.29404`, Proposition 5.2) from rank-3
  strongly regular graphs to arbitrary-rank homogeneous coherent configurations via multi-color
  coherence cancellation across all `ℓ ≠ diagColor` (`(p^ℓ_{k, k} / d_k) 𝔼[g_u^2] ≤ Q`) and a
  dominant-fiber expected-mass bound.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.NonGeometricConfigSplitting

open TruthMines.Results.CliqueGeometrySplitting
open scoped BigOperators

/-! ## Normalized Constituent Walk Operator `P_k` and `cfgWlColor`-Visible Densities -/

/-- Normalized constituent walk average `(P_k f)_x = (1 / n_k) ∑_{z ∈ 𝔛_k(x)} f_z`. -/
noncomputable def cfgWalkAvg {V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C]
    (cfg : HomogeneousCoherentConfig V C) (k : C) (f : V → ℝ) (x : V) : ℝ :=
  (∑ z ∈ cfg.fiber x k, f z) / (cfg.valency k : ℝ)

/-- A random density `f : Ω → V → ℝ` drawn together with `stepPins : Ω → List V`:
nonnegative, normalized so `∑_{x : V} f_ω(x) = |V|` (`⟨f_ω⟩ = 1`), and invariant under every
refinement `cfgWlColor cfg.toEdgeConfig (pins ++ stepPins ω)`. -/
structure IsRandomCfgDensity {Ω V C : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (cfg : HomogeneousCoherentConfig V C) (stepPins : Ω → List V) (f : Ω → V → ℝ) : Prop where
  nonneg : ∀ (ω : Ω) (x : V), 0 ≤ f ω x
  sum_eq : ∀ ω : Ω, ∑ x : V, f ω x = (Fintype.card V : ℝ)
  visible : ∀ (ω : Ω) (pins : List V) (u v : V),
    cfgWlColor cfg.toEdgeConfig (pins ++ stepPins ω) u =
      cfgWlColor cfg.toEdgeConfig (pins ++ stepPins ω) v →
    f ω u = f ω v

section WalkOperatorBasics

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

lemma cfgWalkAvg_nonneg (cfg : HomogeneousCoherentConfig V C) (k : C)
    {f : V → ℝ} (hf : ∀ z : V, 0 ≤ f z) (x : V) :
    0 ≤ cfgWalkAvg cfg k f x := by
  unfold cfgWalkAvg
  exact div_nonneg (Finset.sum_nonneg fun z _ => hf z) (Nat.cast_nonneg _)

lemma cfgWalkAvg_le_sum_div (cfg : HomogeneousCoherentConfig V C) (k : C)
    {f : V → ℝ} (hf : ∀ z : V, 0 ≤ f z) (x : V) :
    cfgWalkAvg cfg k f x ≤ (∑ z : V, f z) / (cfg.valency k : ℝ) := by
  unfold cfgWalkAvg
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => hf z)

lemma sum_cfgWalkAvg_eq (cfg : HomogeneousCoherentConfig V C) {k : C}
    (hkSymm : cfg.transpose k = k) (f : V → ℝ) :
    ∑ x : V, cfgWalkAvg cfg k f x = ∑ z : V, f z := by
  have hdk_pos : (0 : ℝ) < (cfg.valency k : ℝ) := by exact_mod_cast cfg.valency_pos k
  unfold cfgWalkAvg
  rw [← Finset.sum_div]
  have hSwap : (∑ x : V, ∑ z ∈ cfg.fiber x k, f z) = (cfg.valency k : ℝ) * ∑ z : V, f z := by
    have h1 : ∀ x : V, ∑ z ∈ cfg.fiber x k, f z =
        ∑ z : V, (if cfg.color x z = k then f z else 0) := by
      intro x; rw [← Finset.sum_filter]; rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ z : V, (∑ x : V, if cfg.color x z = k then f z else 0) =
        (cfg.valency k : ℝ) * f z := by
      intro z
      have hiff : ∀ x : V, cfg.color x z = k ↔ x ∈ cfg.fiber z k := by
        intro x
        simp only [HomogeneousCoherentConfig.fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rw [cfg.color_symm x z, h, hkSymm],
               fun h => by rw [cfg.color_symm z x, h, hkSymm]⟩
      simp_rw [hiff]
      rw [← Finset.sum_filter]
      have hF : Finset.univ.filter (fun x => x ∈ cfg.fiber z k) = cfg.fiber z k := by
        ext x; simp
      rw [hF, Finset.sum_const, cfg.card_fiber z k, nsmul_eq_mul]
    simp_rw [h2]
    rw [← Finset.mul_sum]
  rw [hSwap, mul_div_cancel_left₀ _ (ne_of_gt hdk_pos)]

/-- Any `col`-invariant function `f : V → ℝ` has `col`-invariant walk average `cfgWalkAvg cfg k f`
whenever `IsConfigStable cfg.toEdgeConfig col`. -/
lemma cfgWalkAvg_eq_of_isConfigStable {α : Type*}
    (cfg : HomogeneousCoherentConfig V C) (k : C) {col : V → α}
    (hSt : IsConfigStable cfg.toEdgeConfig col)
    {f : V → ℝ} (hfVis : ∀ a b : V, col a = col b → f a = f b)
    {u v : V} (huv : col u = col v) :
    cfgWalkAvg cfg k f u = cfgWalkAvg cfg k f v := by
  classical
  unfold cfgWalkAvg
  congr 1
  let vals : Finset ℝ := (Finset.univ : Finset V).image f
  have hPart : ∀ x : V,
      ∑ z ∈ cfg.fiber x k, f z =
        ∑ val ∈ vals,
          (((Finset.univ.filter (fun z => f z = val)).filter
            (fun z => cfg.color x z = k)).card : ℝ) * val := by
    intro x
    have hBi : cfg.fiber x k =
        vals.biUnion (fun val =>
          (Finset.univ.filter (fun z => f z = val)).filter (fun z => cfg.color x z = k)) := by
      ext z
      simp only [HomogeneousCoherentConfig.fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, vals, Finset.mem_image]
      exact ⟨fun h => ⟨f z, ⟨z, rfl⟩, rfl, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    have hDisj : Set.PairwiseDisjoint (vals : Set ℝ)
        (fun val =>
          (Finset.univ.filter (fun z => f z = val)).filter (fun z => cfg.color x z = k)) := by
      intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      have h1 : f z = v₁ := (Finset.mem_filter.1 (Finset.mem_filter.1 hz₁).1).2
      have h2 : f z = v₂ := (Finset.mem_filter.1 (Finset.mem_filter.1 hz₂).1).2
      exact hne (h1.symm.trans h2)
    conv_lhs => rw [hBi]
    rw [Finset.sum_biUnion hDisj]
    refine Finset.sum_congr rfl fun val _ => ?_
    have hEqVal : ∀ z ∈ (Finset.univ.filter (fun z => f z = val)).filter
        (fun z => cfg.color x z = k), f z = val :=
      fun z hz => (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).2
    rw [Finset.sum_congr rfl hEqVal, Finset.sum_const, nsmul_eq_mul]
  rw [hPart u, hPart v]
  refine Finset.sum_congr rfl fun val _ => ?_
  have hVisVal : IsVisible col (Finset.univ.filter (fun z => f z = val)) := by
    intro a b hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfVis a b hab]
  rw [hSt u v huv k _ hVisVal]

end WalkOperatorBasics

section ConfigurationPairCriterion

/-! ## Arbitrary-Rank Configuration Pair Criterion (`config_pair_criterion`) -/

/-- Arbitrary-rank configuration pair criterion (generalizing Novotný, `arXiv:2612.29404`,
Proposition 5.2 from rank-3 strongly regular graphs to arbitrary-rank homogeneous coherent
configurations): if a random `cfgWlColor`-visible density `f` drawn with `stepPins` (`|stepPins| ≤ k_step`)
has positive values `≥ 256 * Q * n_k`, vertexwise mean `𝔼[f_x] ≤ κ_max` with
`(1 + ρ) * κ_max ≤ |V| / 16` and `(maxInOverlap cfg k + 1) * κ_max ≤ n_k / 16`, and neighbor-average
pair correlation `𝔼[(P_k f)_x (P_k f)_y] ≤ Q` for all `x ≠ y`, then `cfgWlColor` splits `cfg`
completely within `k_step * (⌊64 * (256 Q)^4 * log(2 * (256 Q) * |V|^3)⌋ + 1)` individualizations. -/
theorem config_pair_criterion {Ω V C : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    [Fintype C] [LinearOrder C]
    (μ : FinProb Ω)
    (cfg : HomogeneousCoherentConfig V C)
    (hCardV : 2 ≤ Fintype.card V)
    {domColor : C} (hDomNe : domColor ≠ cfg.diagColor)
    (hDomSymm : cfg.transpose domColor = domColor)
    {k : C} (hk : k ∈ cfg.nondomColors domColor)
    (hkSymm : cfg.transpose k = k)
    (hValSq : (Fintype.card V : ℝ) ≤ 2 * ((cfg.valency k : ℝ) ^ 2))
    (hMuLB : (7 : ℝ) / 8 * (((cfg.valency k : ℝ) ^ 2) / (Fintype.card V : ℝ)) ≤
      (cfg.p domColor k k : ℝ))
    {stepPins : Ω → List V} {k_step : ℕ}
    (hLen : ∀ ω : Ω, (stepPins ω).length ≤ k_step)
    {f : Ω → V → ℝ} (hf : IsRandomCfgDensity cfg stepPins f)
    {Q κ_max : ℝ} (hQ : 1 ≤ Q) (hκ : 1 ≤ κ_max)
    (hDomMass : ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) * κ_max ≤ (Fintype.card V : ℝ) / 16)
    (hLocalCap : ((maxInOverlap cfg k + 1 : ℕ) : ℝ) * κ_max ≤ (cfg.valency k : ℝ) / 16)
    (hMeanUB : ∀ x : V, μ.expect (fun ω => f ω x) ≤ κ_max)
    (hPosLB : ∀ (ω : Ω) (x : V), 0 < f ω x → 256 * Q * (cfg.valency k : ℝ) ≤ f ω x)
    (hPairUB : ∀ x y : V, x ≠ y →
      μ.expect (fun ω => cfgWalkAvg cfg k (f ω) x * cfgWalkAvg cfg k (f ω) y) ≤ Q) :
    ∃ pins : List V,
      pins.length ≤
        k_step * (Nat.floor (64 * ((256 * Q) ^ 4) *
          Real.log (2 * (256 * Q) * ((Fintype.card V : ℝ) ^ 3))) + 1) ∧
      IsDiscrete (cfgWlColor cfg.toEdgeConfig pins) := by
  classical
  have hVne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let n : ℝ := (Fintype.card V : ℝ)
  let dk_nat : ℕ := cfg.valency k
  let dk : ℝ := (dk_nat : ℝ)
  let Λ : ℕ := maxInOverlap cfg k
  let B : ℝ := 256 * Q
  have hB_ge2 : (2 : ℝ) ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < Fintype.card V by omega)
  have hdk_ge16 : (16 : ℝ) ≤ dk := by
    have h1 : (1 : ℝ) ≤ ((Λ + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos Λ)
    have h2 : (1 : ℝ) ≤ ((Λ + 1 : ℕ) : ℝ) * κ_max := by nlinarith
    dsimp [dk, dk_nat]
    linarith [hLocalCap]
  have hdk_pos : 0 < dk := by linarith
  have hk_ne_diag : k ≠ cfg.diagColor := (cfg.mem_nondomColors_iff domColor k).1 hk |>.2
  let g : Ω → V → ℝ := fun ω u => cfgWalkAvg cfg k (f ω) u
  have hg_nonneg : ∀ (ω : Ω) (u : V), 0 ≤ g ω u :=
    fun ω u => cfgWalkAvg_nonneg cfg k (hf.nonneg ω) u
  have hg_sum : ∀ ω : Ω, ∑ u : V, g ω u = n := by
    intro ω
    dsimp [g]
    rw [sum_cfgWalkAvg_eq cfg hkSymm (f ω), hf.sum_eq ω]
  have hg_ub : ∀ (ω : Ω) (u : V), g ω u ≤ n / dk := by
    intro ω u
    have h := cfgWalkAvg_le_sum_div cfg k (hf.nonneg ω) u
    rwa [hf.sum_eq ω] at h
  have hg_le_half_n : ∀ (ω : Ω) (u : V), g ω u ≤ n / 2 := by
    intro ω u
    calc
      g ω u ≤ n / dk := hg_ub ω u
      _ ≤ n / 2 := div_le_div_of_nonneg_left (le_of_lt hn_pos) (by norm_num) (by linarith)
  have hg_pos_lb : ∀ (ω : Ω) (u : V), 0 < g ω u → B ≤ g ω u := by
    intro ω u hpos
    dsimp [g, cfgWalkAvg] at hpos ⊢
    rw [div_pos_iff_of_pos_right hdk_pos] at hpos
    have hex : ∃ z ∈ cfg.fiber u k, 0 < f ω z := by
      by_contra hAll
      have hle0 : ∑ z ∈ cfg.fiber u k, f ω z ≤ 0 :=
        Finset.sum_nonpos fun z hz => not_lt.1 fun hgt => hAll ⟨z, hz, hgt⟩
      linarith
    rcases hex with ⟨z₀, hz₀, hfz₀⟩
    have h1 : B * dk ≤ f ω z₀ := hPosLB ω z₀ hfz₀
    have h2 : f ω z₀ ≤ ∑ z ∈ cfg.fiber u k, f ω z :=
      Finset.single_le_sum (fun z _ => hf.nonneg ω z) hz₀
    rw [le_div_iff₀ hdk_pos]
    exact h1.trans h2
  -- Vertexwise bounds on `𝔼[g_u]`: `𝔼[g_u] ≤ 2 * Q` and `𝔼[g_u] ≤ κ_max`.
  have hEg_le_2Q : ∀ u : V, μ.expect (fun ω => g ω u) ≤ 2 * Q := by
    intro u
    have hPt : ∀ ω : Ω, (n / 2) * g ω u ≤ ∑ y ∈ (Finset.univ : Finset V).erase u, g ω u * g ω y := by
      intro ω
      have hEr : ∑ y ∈ (Finset.univ : Finset V).erase u, g ω y = n - g ω u := by
        have := Finset.add_sum_erase (Finset.univ : Finset V) (fun y => g ω y) (Finset.mem_univ u)
        linarith [hg_sum ω]
      rw [← Finset.mul_sum, hEr]
      have hhalf : n / 2 ≤ n - g ω u := by linarith [hg_le_half_n ω u]
      nlinarith [hg_nonneg ω u, hhalf]
    have hExp : (n / 2) * μ.expect (fun ω => g ω u) ≤ n * Q := by
      calc
        (n / 2) * μ.expect (fun ω => g ω u)
          = μ.expect (fun ω => (n / 2) * g ω u) := (μ.expect_const_mul _ _).symm
        _ ≤ μ.expect (fun ω => ∑ y ∈ (Finset.univ : Finset V).erase u, g ω u * g ω y) :=
            μ.expect_mono hPt
        _ = ∑ y ∈ (Finset.univ : Finset V).erase u, μ.expect (fun ω => g ω u * g ω y) :=
            μ.expect_sum _ _
        _ ≤ ∑ _y ∈ (Finset.univ : Finset V).erase u, Q :=
            Finset.sum_le_sum fun y hy => hPairUB u y (Finset.ne_of_mem_erase hy).symm
        _ = (((Finset.univ : Finset V).erase u).card : ℝ) * Q := by simp
        _ ≤ n * Q := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            dsimp [n]
            exact_mod_cast (Finset.card_le_card (Finset.erase_subset u Finset.univ))
    nlinarith [hn_pos, hExp]
  have hEg_le_κ : ∀ u : V, μ.expect (fun ω => g ω u) ≤ κ_max := by
    intro u
    dsimp [g, cfgWalkAvg]
    have hDiv : (fun ω => (∑ z ∈ cfg.fiber u k, f ω z) / dk) =
        fun ω => (1 / dk) * ∑ z ∈ cfg.fiber u k, f ω z := by
      ext ω; ring
    rw [hDiv, μ.expect_const_mul, μ.expect_sum]
    calc
      (1 / dk) * ∑ z ∈ cfg.fiber u k, μ.expect (fun ω => f ω z)
        ≤ (1 / dk) * ∑ _z ∈ cfg.fiber u k, κ_max :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hMeanUB z) (by positivity)
      _ = (1 / dk) * (dk * κ_max) := by
          rw [Finset.sum_const, cfg.card_fiber u k, nsmul_eq_mul]
      _ = κ_max := by field_simp [ne_of_gt hdk_pos]
  -- Multi-color coherence cancellation: for EVERY `ℓ ≠ diagColor`, `(cfg.p ℓ k k / dk) * 𝔼[g_u^2] ≤ Q`.
  have hMultiCancel : ∀ (u : V) {ℓ : C}, ℓ ≠ cfg.diagColor →
      ((cfg.p ℓ k k : ℝ) / dk) * μ.expect (fun ω => (g ω u) ^ 2) ≤ Q := by
    intro u ℓ hℓ_ne
    let ℓt := cfg.transpose ℓ
    have hTriNat := valency_mul_p_transpose_eq cfg ℓ k
    rw [hkSymm] at hTriNat
    -- Note `valency_mul_p_transpose_eq`: `valency ℓ * p ℓ k k = dk_nat * p k k ℓt`.
    -- For `v ∈ cfg.fiber u k` (`cfg.color u v = k`), `{w ∈ cfg.fiber u ℓt | v ∈ cfg.fiber w k}`
    -- has size `cfg.p k ℓt k`? Let's check orientation carefully:
    -- `w ∈ cfg.fiber u ℓt` means `cfg.color u w = ℓt` (`cfg.color w u = ℓ`), and `v ∈ cfg.fiber w k`
    -- means `cfg.color w v = k`. Count triples `(u', v', w')` with `c(u', v') = k`, `c(w', u') = ℓ`,
    -- `c(w', v') = k`:
    -- Fix `(w', u')` of color `ℓ` (`n * n_ℓ`): `v'` has `c(w', v') = k` and `c(v', u') = k` (`p ℓ k k`!).
    -- Fix `(u', v')` of color `k` (`n * dk`): `w'` has `c(u', w') = ℓt` and `c(w', v') = k` (`p k ℓt k`!).
    have hOrientNat : cfg.valency ℓ * cfg.p ℓ k k = dk_nat * cfg.p k ℓt k := by
      let ind : V → V → V → ℕ := fun a v w =>
        if cfg.color a v = k ∧ cfg.color a w = ℓt ∧ cfg.color w v = k then 1 else 0
      have hSum1 : (∑ a : V, ∑ v : V, ∑ w : V, ind a v w) =
          Fintype.card V * (dk_nat * cfg.p k ℓt k) := by
        have hA : ∀ a : V, (∑ v : V, ∑ w : V, ind a v w) = dk_nat * cfg.p k ℓt k := by
          intro a
          rw [← Finset.sum_subset (Finset.subset_univ (cfg.fiber a k))]
          · have hV : ∀ v ∈ cfg.fiber a k, (∑ w : V, ind a v w) = cfg.p k ℓt k := by
              intro v hv
              have hav : cfg.color a v = k := (Finset.mem_filter.1 hv).2
              rw [← cfg.coherent ℓt k hav, Finset.card_filter]
              refine Finset.sum_congr rfl fun w _ => by dsimp [ind]; simp [hav]
            rw [Finset.sum_congr rfl hV, Finset.sum_const, cfg.card_fiber a k, smul_eq_mul]
          · intro v _ hvNot
            have hne : cfg.color a v ≠ k :=
              fun h => hvNot (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)
            dsimp [ind]; simp [hne]
        simp [hA]
      have hSum2 : (∑ a : V, ∑ v : V, ∑ w : V, ind a v w) =
          Fintype.card V * (cfg.valency ℓ * cfg.p ℓ k k) := by
        have hSwap : (∑ a : V, ∑ v : V, ∑ w : V, ind a v w) =
            ∑ w : V, ∑ a : V, ∑ v : V, ind a v w := by
          calc
            (∑ a : V, ∑ v : V, ∑ w : V, ind a v w)
              = ∑ a : V, ∑ w : V, ∑ v : V, ind a v w :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ w : V, ∑ a : V, ∑ v : V, ind a v w := Finset.sum_comm
        rw [hSwap]
        have hW : ∀ w : V, (∑ a : V, ∑ v : V, ind a v w) = cfg.valency ℓ * cfg.p ℓ k k := by
          intro w
          rw [← Finset.sum_subset (Finset.subset_univ (cfg.fiber w ℓ))]
          · have hAw : ∀ a ∈ cfg.fiber w ℓ, (∑ v : V, ind a v w) = cfg.p ℓ k k := by
              intro a ha
              have hwa : cfg.color w a = ℓ := (Finset.mem_filter.1 ha).2
              have haw : cfg.color a w = ℓt := by dsimp [ℓt]; rw [cfg.color_symm w a, hwa]
              rw [← cfg.coherent k k hwa, Finset.card_filter]
              refine Finset.sum_congr rfl fun v _ => ?_
              have hv_iff : cfg.color a v = k ↔ cfg.color v a = k :=
                ⟨fun h => by rw [cfg.color_symm a v, h, hkSymm],
                 fun h => by rw [cfg.color_symm v a, h, hkSymm]⟩
              dsimp [ind]; simp [haw, hv_iff, and_comm]
            rw [Finset.sum_congr rfl hAw, Finset.sum_const, cfg.card_fiber w ℓ, smul_eq_mul]
          · intro a _ haNot
            have haw_ne : cfg.color a w ≠ ℓt := by
              intro haw
              apply haNot
              refine Finset.mem_filter.2 ⟨Finset.mem_univ a, ?_⟩
              rw [cfg.color_symm a w, haw, cfg.transpose_involutive]
            dsimp [ind]; simp [haw_ne]
        simp [hW]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V)
        (hSum2.symm.trans hSum1)
    -- Pointwise inequality `(n_ℓ * p ℓ k k / dk) * g ω u ≤ ∑ w ∈ cfg.fiber u ℓt, g ω w`.
    have hPtSum : ∀ ω : Ω,
        (((cfg.valency ℓ : ℝ) * (cfg.p ℓ k k : ℝ)) / dk) * g ω u ≤
          ∑ w ∈ cfg.fiber u ℓt, g ω w := by
      intro ω
      have hL : ∑ w ∈ cfg.fiber u ℓt, g ω w =
          (1 / dk) * ∑ w ∈ cfg.fiber u ℓt, ∑ v ∈ cfg.fiber w k, f ω v := by
        dsimp [g, cfgWalkAvg]
        rw [← Finset.sum_div, div_eq_inv_mul, one_div]
      rw [hL]
      have hGe : (cfg.p k ℓt k : ℝ) * ∑ v ∈ cfg.fiber u k, f ω v ≤
          ∑ w ∈ cfg.fiber u ℓt, ∑ v ∈ cfg.fiber w k, f ω v := by
        calc
          (cfg.p k ℓt k : ℝ) * ∑ v ∈ cfg.fiber u k, f ω v
            = ∑ v ∈ cfg.fiber u k,
                (((Finset.univ.filter (fun w => cfg.color u w = ℓt ∧ cfg.color w v = k)).card : ℕ) : ℝ) *
                  f ω v := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [cfg.coherent ℓt k (Finset.mem_filter.1 hv).2]
          _ = ∑ v ∈ cfg.fiber u k, ∑ w ∈ cfg.fiber u ℓt,
                (if v ∈ cfg.fiber w k then f ω v else 0) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_filter]
              have hEq : (cfg.fiber u ℓt).filter (fun w => v ∈ cfg.fiber w k) =
                  Finset.univ.filter (fun w => cfg.color u w = ℓt ∧ cfg.color w v = k) := by
                ext w; simp [HomogeneousCoherentConfig.fiber]
              rw [hEq, Finset.sum_const, nsmul_eq_mul]
          _ = ∑ w ∈ cfg.fiber u ℓt, ∑ v ∈ cfg.fiber u k,
                (if v ∈ cfg.fiber w k then f ω v else 0) := Finset.sum_comm
          _ ≤ ∑ w ∈ cfg.fiber u ℓt, ∑ v ∈ cfg.fiber w k, f ω v := by
              refine Finset.sum_le_sum fun w _ => ?_
              rw [← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun v hv => (Finset.mem_filter.1 hv).2)
                (fun v _ _ => hf.nonneg ω v)
      have hOrientR : (cfg.valency ℓ : ℝ) * (cfg.p ℓ k k : ℝ) = dk * (cfg.p k ℓt k : ℝ) := by
        dsimp [dk, dk_nat]
        exact_mod_cast hOrientNat
      have hId : (((cfg.valency ℓ : ℝ) * (cfg.p ℓ k k : ℝ)) / dk) * g ω u =
          (1 / dk) * ((cfg.p k ℓt k : ℝ) * ∑ v ∈ cfg.fiber u k, f ω v) := by
        dsimp [g, cfgWalkAvg, dk, dk_nat] at hOrientR hdk_pos ⊢
        rw [hOrientR]
        field_simp [ne_of_gt hdk_pos]
      rw [hId]
      exact mul_le_mul_of_nonneg_left hGe (by positivity)
    have hValℓ_pos : (0 : ℝ) < (cfg.valency ℓ : ℝ) := by exact_mod_cast cfg.valency_pos ℓ
    have hCardℓt : (cfg.fiber u ℓt).card = cfg.valency ℓ := by
      rw [cfg.card_fiber u ℓt, valency_transpose cfg ℓ]
    have hExpMul : (((cfg.valency ℓ : ℝ) * (cfg.p ℓ k k : ℝ)) / dk) *
        μ.expect (fun ω => (g ω u) ^ 2) ≤ (cfg.valency ℓ : ℝ) * Q := by
      calc
        (((cfg.valency ℓ : ℝ) * (cfg.p ℓ k k : ℝ)) / dk) * μ.expect (fun ω => (g ω u) ^ 2)
          = μ.expect (fun ω =>
              ((((cfg.valency ℓ : ℝ) * (cfg.p ℓ k k : ℝ)) / dk) * g ω u) * g ω u) := by
            have hEq : (fun ω => ((((cfg.valency ℓ : ℝ) * (cfg.p ℓ k k : ℝ)) / dk) * g ω u) * g ω u) =
                fun ω => (((cfg.valency ℓ : ℝ) * (cfg.p ℓ k k : ℝ)) / dk) * ((g ω u) ^ 2) := by
              ext ω; ring
            rw [hEq, μ.expect_const_mul]
        _ ≤ μ.expect (fun ω => (∑ w ∈ cfg.fiber u ℓt, g ω w) * g ω u) :=
            μ.expect_mono fun ω => mul_le_mul_of_nonneg_right (hPtSum ω) (hg_nonneg ω u)
        _ = ∑ w ∈ cfg.fiber u ℓt, μ.expect (fun ω => g ω u * g ω w) := by
            have hS : (fun ω => (∑ w ∈ cfg.fiber u ℓt, g ω w) * g ω u) =
                fun ω => ∑ w ∈ cfg.fiber u ℓt, g ω u * g ω w := by
              ext ω; rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun w _ => mul_comm _ _
            rw [hS, μ.expect_sum]
        _ ≤ ∑ _w ∈ cfg.fiber u ℓt, Q := by
            refine Finset.sum_le_sum fun w hw => hPairUB u w ?_
            intro hEq; subst hEq
            have : cfg.color u u = ℓt := (Finset.mem_filter.1 hw).2
            rw [(cfg.color_diag_iff u u).2 rfl] at this
            apply hℓ_ne
            have hℓt_eq : cfg.diagColor = cfg.transpose ℓ := this
            rw [← cfg.transpose_involutive ℓ, ← hℓt_eq, cfg.transpose_diagColor]
        _ = (cfg.valency ℓ : ℝ) * Q := by
            rw [Finset.sum_const, hCardℓt, nsmul_eq_mul]
    have hFactor : (((cfg.valency ℓ : ℝ) * (cfg.p ℓ k k : ℝ)) / dk) *
        μ.expect (fun ω => (g ω u) ^ 2) =
        (cfg.valency ℓ : ℝ) * (((cfg.p ℓ k k : ℝ) / dk) * μ.expect (fun ω => (g ω u) ^ 2)) := by
      ring
    rw [hFactor] at hExpMul
    exact le_of_mul_le_mul_left hExpMul hValℓ_pos
  have hΛ_cancel : ∀ u : V, ((Λ : ℝ) / dk) * μ.expect (fun ω => (g ω u) ^ 2) ≤ Q := by
    intro u
    by_cases hΛ0 : Λ = 0
    · rw [hΛ0]; simp; linarith
    · have hErNe : ((Finset.univ : Finset C).erase cfg.diagColor).Nonempty :=
        ⟨k, Finset.mem_erase.2 ⟨hk_ne_diag, Finset.mem_univ k⟩⟩
      rcases Finset.exists_mem_eq_sup _ hErNe (fun ℓ => cfg.p ℓ (cfg.transpose k) k) with
        ⟨ℓ₀, hℓ₀Er, hSupEq⟩
      change Λ = cfg.p ℓ₀ (cfg.transpose k) k at hSupEq
      rw [hkSymm] at hSupEq
      rw [hSupEq]
      exact hMultiCancel u (Finset.mem_erase.1 hℓ₀Er).1
  -- Set up `exists_discrete_pins_of_col_progress`!
  let tracked : Finset V := Finset.univ.filter (fun u => (1 : ℝ) / 4 ≤ μ.expect (fun ω => g ω u))
  have hTrackedPos : tracked.Nonempty := by
    by_contra hempty
    have hAllLt : ∀ u : V, μ.expect (fun ω => g ω u) < 1 / 4 := by
      intro u
      by_contra hge
      exact hempty ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, not_lt.1 hge⟩⟩
    have hSumEg : ∑ u : V, μ.expect (fun ω => g ω u) = n := by
      rw [← μ.expect_sum]
      simp_rw [hg_sum]
      exact μ.expect_const n
    have hSumLe : ∑ u : V, μ.expect (fun ω => g ω u) ≤ n * (1 / 4) := by
      calc
        ∑ u : V, μ.expect (fun ω => g ω u) ≤ ∑ _u : V, ((1 : ℝ) / 4) :=
          Finset.sum_le_sum fun u _ => le_of_lt (hAllLt u)
        _ = n * (1 / 4) := by simp [n]
    linarith
  -- Key lower bound: for every `x : V`, `3 * dk / 4 ≤ ∑ u ∈ cfg.fiber x k, 𝔼[g_u]`.
  have hNeighborMassLB : ∀ x : V, (3 : ℝ) / 4 * dk ≤
      ∑ u ∈ cfg.fiber x k, μ.expect (fun ω => g ω u) := by
    intro x
    have hPt : ∀ ω : Ω, ((cfg.p domColor k k : ℝ) / dk) * ∑ v ∈ cfg.fiber x domColor, f ω v ≤
        ∑ u ∈ cfg.fiber x k, g ω u := by
      intro ω
      dsimp [g, cfgWalkAvg, dk, dk_nat] at hdk_pos ⊢
      rw [div_mul_eq_mul_div, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hdk_pos)
      calc
        (cfg.p domColor k k : ℝ) * ∑ v ∈ cfg.fiber x domColor, f ω v
          = ∑ v ∈ cfg.fiber x domColor,
              (((cfg.fiber x k ∩ cfg.fiber v k).card : ℕ) : ℝ) * f ω v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hv => ?_
            have hxv : cfg.color x v = domColor := (Finset.mem_filter.1 hv).2
            have hCardEq := card_fiber_transpose_inter_eq cfg k x v
            rw [hkSymm, hxv] at hCardEq
            rw [hCardEq]
        _ ≤ ∑ v : V, (((cfg.fiber x k ∩ cfg.fiber v k).card : ℕ) : ℝ) * f ω v :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (hf.nonneg ω v))
        _ = ∑ u ∈ cfg.fiber x k, ∑ z ∈ cfg.fiber u k, f ω z := by
            have h1 : ∀ v : V, (((cfg.fiber x k ∩ cfg.fiber v k).card : ℕ) : ℝ) * f ω v =
                ∑ u ∈ cfg.fiber x k, (if v ∈ cfg.fiber u k then f ω v else 0) := by
              intro v
              rw [← Finset.sum_filter]
              have hEq : (cfg.fiber x k).filter (fun u => v ∈ cfg.fiber u k) =
                  cfg.fiber x k ∩ cfg.fiber v k := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_inter, HomogeneousCoherentConfig.fiber,
                  Finset.mem_univ, true_and]
                exact and_congr_right fun _ =>
                  ⟨fun h => by rw [cfg.color_symm u v, h, hkSymm],
                   fun h => by rw [cfg.color_symm v u, h, hkSymm]⟩
              rw [hEq, Finset.sum_const, nsmul_eq_mul]
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter]
            have hF : Finset.univ.filter (fun v => v ∈ cfg.fiber u k) = cfg.fiber u k := by
              ext v; simp
            rw [hF]
    -- Bound `∑ v ∈ cfg.fiber x domColor, 𝔼[f_v] ≥ (15 / 16) * n`.
    let nonDomX : Finset V := insert x ((cfg.nondominantGraph domColor hDomSymm).neighborFinset x)
    have hPartV : (Finset.univ : Finset V) = nonDomX ∪ cfg.fiber x domColor ∧
        Disjoint nonDomX (cfg.fiber x domColor) := by
      refine ⟨?_, ?_⟩
      · ext v
        simp only [Finset.mem_univ, Finset.mem_union, nonDomX, Finset.mem_insert,
          (cfg.nondominantGraph domColor hDomSymm).mem_neighborFinset,
          cfg.nondominantGraph_adj_iff, HomogeneousCoherentConfig.fiber, Finset.mem_filter,
          true_and, true_iff]
        by_cases hvx : v = x
        · exact Or.inl (Or.inl hvx)
        · by_cases hdom : cfg.color x v = domColor
          · exact Or.inr hdom
          · have hnd : cfg.color x v ≠ cfg.diagColor :=
              fun h => hvx ((cfg.color_diag_iff x v).1 h).symm
            exact Or.inl (Or.inr ((cfg.mem_nondomColors_iff domColor _).2 ⟨hdom, hnd⟩))
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hdom : cfg.color x v = domColor := (Finset.mem_filter.1 hv2).2
        rcases Finset.mem_insert.1 hv1 with rfl | hvN
        · rw [(cfg.color_diag_iff v v).2 rfl] at hdom
          exact hDomNe hdom.symm
        · rw [(cfg.nondominantGraph domColor hDomSymm).mem_neighborFinset,
            cfg.nondominantGraph_adj_iff] at hvN
          exact ((cfg.mem_nondomColors_iff domColor _).1 hvN).1 hdom
    have hCardNonDomX : nonDomX.card ≤ 1 + cfg.nondomDeg domColor := by
      dsimp [nonDomX]
      calc
        (insert x ((cfg.nondominantGraph domColor hDomSymm).neighborFinset x)).card
          ≤ ((cfg.nondominantGraph domColor hDomSymm).neighborFinset x).card + 1 :=
            Finset.card_insert_le _ _
        _ = 1 + cfg.nondomDeg domColor := by
            rw [cfg.card_nondominantGraph_neighborFinset hDomSymm x, Nat.add_comm]
    have hDomExpLB : (15 : ℝ) / 16 * n ≤ ∑ v ∈ cfg.fiber x domColor, μ.expect (fun ω => f ω v) := by
      have hTot : ∑ v : V, μ.expect (fun ω => f ω v) = n := by
        rw [← μ.expect_sum]
        simp_rw [hf.sum_eq]
        exact μ.expect_const n
      have hSplit : ∑ v : V, μ.expect (fun ω => f ω v) =
          (∑ v ∈ nonDomX, μ.expect (fun ω => f ω v)) +
          (∑ v ∈ cfg.fiber x domColor, μ.expect (fun ω => f ω v)) := by
        conv_lhs => rw [hPartV.1]
        exact Finset.sum_union hPartV.2
      have hNonDomUB : ∑ v ∈ nonDomX, μ.expect (fun ω => f ω v) ≤ n / 16 := by
        calc
          ∑ v ∈ nonDomX, μ.expect (fun ω => f ω v)
            ≤ ∑ _v ∈ nonDomX, κ_max := Finset.sum_le_sum fun v _ => hMeanUB v
          _ = (nonDomX.card : ℝ) * κ_max := by simp
          _ ≤ ((1 + cfg.nondomDeg domColor : ℕ) : ℝ) * κ_max :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hCardNonDomX) (by linarith)
          _ ≤ n / 16 := hDomMass
      linarith
    calc
      (3 : ℝ) / 4 * dk ≤ ((7 : ℝ) / 8 * (dk ^ 2 / n) / dk) * ((15 : ℝ) / 16 * n) := by
        field_simp [ne_of_gt hdk_pos, ne_of_gt hn_pos]
        linarith [hdk_pos]
      _ ≤ ((cfg.p domColor k k : ℝ) / dk) * ∑ v ∈ cfg.fiber x domColor, μ.expect (fun ω => f ω v) := by
          have h1 : (7 : ℝ) / 8 * (dk ^ 2 / n) / dk ≤ (cfg.p domColor k k : ℝ) / dk :=
            div_le_div_of_nonneg_right hMuLB (le_of_lt hdk_pos)
          exact mul_le_mul h1 hDomExpLB (by positivity) (by positivity)
      _ = μ.expect (fun ω => ((cfg.p domColor k k : ℝ) / dk) * ∑ v ∈ cfg.fiber x domColor, f ω v) := by
          rw [μ.expect_const_mul, μ.expect_sum]
      _ ≤ μ.expect (fun ω => ∑ u ∈ cfg.fiber x k, g ω u) := μ.expect_mono hPt
      _ = ∑ u ∈ cfg.fiber x k, μ.expect (fun ω => g ω u) := μ.expect_sum _ _
  have hTrackedFiberMass : ∀ x : V,
      dk / 2 ≤ ∑ u ∈ cfg.fiber x k ∩ tracked, μ.expect (fun ω => g ω u) := by
    intro x
    have hSplit : ∑ u ∈ cfg.fiber x k, μ.expect (fun ω => g ω u) =
        (∑ u ∈ cfg.fiber x k ∩ tracked, μ.expect (fun ω => g ω u)) +
        (∑ u ∈ cfg.fiber x k \ tracked, μ.expect (fun ω => g ω u)) := by
      have hDisjIS : Disjoint (cfg.fiber x k ∩ tracked) (cfg.fiber x k \ tracked) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2; exact (Finset.mem_sdiff.1 hu2).2 (Finset.mem_inter.1 hu1).2
      rw [← Finset.sum_union hDisjIS]
      congr 1
      ext u; by_cases hu : u ∈ tracked <;> simp [hu]
    have hUntracked : ∑ u ∈ cfg.fiber x k \ tracked, μ.expect (fun ω => g ω u) ≤ dk / 4 := by
      calc
        ∑ u ∈ cfg.fiber x k \ tracked, μ.expect (fun ω => g ω u)
          ≤ ∑ _u ∈ cfg.fiber x k \ tracked, ((1 : ℝ) / 4) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hnot : u ∉ tracked := (Finset.mem_sdiff.1 hu).2
            by_contra hlt
            exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ u, le_of_lt (not_le.1 hlt)⟩)
        _ = ((cfg.fiber x k \ tracked).card : ℝ) * (1 / 4) := by simp
        _ ≤ dk * (1 / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            calc
              ((cfg.fiber x k \ tracked).card : ℝ) ≤ ((cfg.fiber x k).card : ℝ) := by
                exact_mod_cast Finset.card_le_card Finset.sdiff_subset
              _ = dk := by rw [cfg.card_fiber x k]
        _ = dk / 4 := by ring
    linarith [hNeighborMassLB x]
  let Vis : (V → ℕ) → Finset V → Prop := fun χ T => IsVisible χ T
  let col : List V → V → ℕ := cfgWlColor cfg.toEdgeConfig
  let ρ_lbl : Ω → V → ℝ := fun ω u => 4 * g ω u
  let Γ : Ω → V → Finset V := fun _ u => insert u (cfg.fiber u k)
  let D : ℕ := dk_nat + 1
  let η : ℝ := ((Λ : ℝ) + 2) / dk
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hRules : ObeysColListRules Vis col stepPins ρ_lbl Γ D := by
    refine {
      D_pos := by dsimp [D]; omega
      col_append_refines := cfgWlColor_append_refines cfg.toEdgeConfig
      vis_univ := fun _ _ _ _ => by simp
      rho_nonneg := fun ω r => by dsimp [ρ_lbl]; exact mul_nonneg (by norm_num) (hg_nonneg ω r)
      gamma_recip_self := fun _ _ w _ => Finset.mem_insert_self w _
      gamma_card_le := fun _ r => by
        dsimp [Γ, D, dk_nat]
        calc
          (insert r (cfg.fiber r k)).card ≤ (cfg.fiber r k).card + 1 := Finset.card_insert_le _ _
          _ = cfg.valency k + 1 := by rw [cfg.card_fiber r k]
      restriction := ?_
      transfer := ?_
    }
    · intro ω pins x y r S _ _ hWL _
      refine ⟨fun hm => hWL.1 (Finset.mem_filter.1 hm).1, fun more hEqMore T hVisT hrT => ?_⟩
      rw [List.append_assoc] at hEqMore hVisT
      let col' := col (pins ++ (stepPins ω ++ more))
      have hgVis : ∀ a b : V, col' a = col' b → g ω a = g ω b := by
        intro a b hab

        exact cfgWalkAvg_eq_of_isConfigStable cfg k
          (cfgWlColor_stable cfg.toEdgeConfig (pins ++ (stepPins ω ++ more)))
          (fun u v huv => hf.visible ω pins u v
            (cfgWlColor_append_refines cfg.toEdgeConfig (pins ++ stepPins ω) more u v
              (by simpa [col', col, List.append_assoc] using huv)))
          hab
      let T_ρ : Finset V := T.filter (fun r' => ρ_lbl ω r' = ρ_lbl ω r)
      have hVisTρ : IsVisible col' T_ρ := by
        intro a b hab
        simp only [T_ρ, Finset.mem_filter, ρ_lbl]
        rw [hVisT a b hab, hgVis a b hab]
      have hrTρ : r ∈ T_ρ := Finset.mem_filter.2 ⟨hrT, rfl⟩
      rcases hWL.2 (stepPins ω ++ more) hEqMore T_ρ hVisTρ hrTρ with ⟨z, hz⟩
      rcases Finset.mem_inter.1 hz with ⟨hzS, hzTρ⟩
      rcases Finset.mem_filter.1 hzTρ with ⟨hzT, hzEq⟩
      exact ⟨z, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hzS, hzEq⟩, hzT⟩⟩
    · intro ω pins x y r w S _ _ hWL hw
      rcases Finset.mem_sdiff.1 hw with ⟨hwΓr, hwNotGS⟩
      refine ⟨hwNotGS, fun more hEqMore T hVisT hwT => ?_⟩
      rw [List.append_assoc] at hEqMore hVisT
      let T_back : Finset V := Finset.univ.filter (fun r' => (Γ ω r' ∩ T).Nonempty)
      have hVisBack : IsVisible (col (pins ++ (stepPins ω ++ more))) T_back := by
        have h := isVisible_preimage_directedGamma cfg k (pins ++ (stepPins ω ++ more)) hVisT
        rw [hkSymm] at h
        exact h
      have hrBack : r ∈ T_back :=
        Finset.mem_filter.2 ⟨Finset.mem_univ r, ⟨w, Finset.mem_inter.2 ⟨hwΓr, hwT⟩⟩⟩
      rcases hWL.2 (stepPins ω ++ more) hEqMore T_back hVisBack hrBack with ⟨r', hr'⟩
      rcases Finset.mem_inter.1 hr' with ⟨hr'S, hr'Back⟩
      rcases (Finset.mem_filter.1 hr'Back).2 with ⟨z, hz⟩
      rcases Finset.mem_inter.1 hz with ⟨hzΓ, hzT⟩
      exact ⟨z, Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨r', hr'S, hzΓ⟩, hzT⟩⟩
  have hWeightLB : ∀ (pins : List V) (x y : V),
      x ≠ y → col pins x = col pins y →
      1 / B ≤ colPairWeight Vis tracked col pins x y := by
    intro pins x y hne hundist
    let Fx := cfg.fiber x k
    let Fy := cfg.fiber y k
    let good := (Fx ∩ tracked) \ insert y Fy
    have hGoodSub : good ⊆ Fx \ Fy := by
      intro u hu
      rcases Finset.mem_sdiff.1 hu with ⟨huFT, huNot⟩
      exact Finset.mem_sdiff.2
        ⟨(Finset.mem_inter.1 huFT).1, fun huFy => huNot (Finset.mem_insert_of_mem huFy)⟩
    have hWL_Fx : ∀ r ∈ Fx \ Fy, IsColWitnessList Vis col pins x y r Fy := by
      intro r hr
      refine ⟨(Finset.mem_sdiff.1 hr).2, fun more hEqMore T hVisT hrT => ?_⟩
      have hSt := cfgWlColor_stable cfg.toEdgeConfig (pins ++ more) x y hEqMore k T hVisT
      have hFilt : ∀ u : V, T.filter (fun z => cfg.color u z = k) = cfg.fiber u k ∩ T := by
        intro u; ext z; simp [HomogeneousCoherentConfig.fiber, and_comm]
      rw [hFilt x, hFilt y] at hSt
      have hPosX : 1 ≤ (Fx ∩ T).card :=
        Finset.one_le_card.2 ⟨r, Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hr).1, hrT⟩⟩
      have hPosY : 1 ≤ (Fy ∩ T).card := by dsimp [Fx, Fy] at hPosX ⊢; omega
      exact Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hPosY)
    -- Bound `(good.card : ℝ) ≥ dk / (8 * Q)`.
    have hBadCard : (Fx ∩ insert y Fy).card ≤ Λ + 1 := by
      have hSub : Fx ∩ insert y Fy ⊆ insert y (Fx ∩ Fy) := by
        intro z hz
        rcases Finset.mem_inter.1 hz with ⟨hzX, hzY⟩
        rcases Finset.mem_insert.1 hzY with rfl | hY
        · exact Finset.mem_insert_self z _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨hzX, hY⟩)
      have hIntLe : (Fx ∩ Fy).card ≤ Λ := by
        have h := card_fiber_transpose_inter_le_maxInOverlap cfg k hne
        rwa [hkSymm] at h
      calc
        (Fx ∩ insert y Fy).card ≤ (insert y (Fx ∩ Fy)).card := Finset.card_le_card hSub
        _ ≤ (Fx ∩ Fy).card + 1 := Finset.card_insert_le _ _
        _ ≤ Λ + 1 := Nat.add_le_add_right hIntLe 1
    have hGoodMass : (3 : ℝ) / 8 * dk ≤ ∑ u ∈ good, μ.expect (fun ω => g ω u) := by
      let rem := (Fx ∩ tracked) ∩ insert y Fy
      have hSplit : ∑ u ∈ Fx ∩ tracked, μ.expect (fun ω => g ω u) =
          (∑ u ∈ good, μ.expect (fun ω => g ω u)) +
          (∑ u ∈ rem, μ.expect (fun ω => g ω u)) := by
        have hDisj : Disjoint good rem := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          exact (Finset.mem_sdiff.1 hu1).2 (Finset.mem_inter.1 hu2).2
        have hU : good ∪ rem = Fx ∩ tracked := Finset.sdiff_union_inter _ _
        conv_lhs => rw [← hU]
        exact Finset.sum_union hDisj
      have hRemCard : rem.card ≤ Λ + 1 := by
        have hSub : rem ⊆ Fx ∩ insert y Fy :=
          fun z hz => Finset.mem_inter.2
            ⟨(Finset.mem_inter.1 (Finset.mem_inter.1 hz).1).1, (Finset.mem_inter.1 hz).2⟩
        exact (Finset.card_le_card hSub).trans hBadCard
      have hRemUB : ∑ u ∈ rem, μ.expect (fun ω => g ω u) ≤ dk / 16 := by
        calc
          ∑ u ∈ rem, μ.expect (fun ω => g ω u)
            ≤ ∑ _u ∈ rem, κ_max := Finset.sum_le_sum fun u _ => hEg_le_κ u
          _ = (rem.card : ℝ) * κ_max := by simp
          _ ≤ ((Λ + 1 : ℕ) : ℝ) * κ_max :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hRemCard) (by linarith)
          _ ≤ dk / 16 := hLocalCap
      linarith [hTrackedFiberMass x]
    have hGoodCardLB : dk / (8 * Q) ≤ (good.card : ℝ) := by
      have hUB : ∑ u ∈ good, μ.expect (fun ω => g ω u) ≤ (good.card : ℝ) * (2 * Q) := by
        calc
          ∑ u ∈ good, μ.expect (fun ω => g ω u)
            ≤ ∑ _u ∈ good, (2 * Q) := Finset.sum_le_sum fun u _ => hEg_le_2Q u
          _ = (good.card : ℝ) * (2 * Q) := by simp
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hGoodMass, hUB, hdk_pos]
    have hUniv : ∀ p : List V, Vis (col p) Finset.univ := fun _ _ _ _ => by simp
    have hGoodTr : good ⊆ tracked :=
      fun u hu => (Finset.mem_inter.1 (Finset.mem_sdiff.1 hu).1).2
    calc
      1 / B ≤ 1 / (8 * Q) :=
        one_div_le_one_div_of_le (by positivity) (by dsimp [B]; linarith)
      _ = (dk / (8 * Q)) / dk := by field_simp [ne_of_gt hdk_pos]
      _ ≤ (good.card : ℝ) / dk := div_le_div_of_nonneg_right hGoodCardLB (le_of_lt hdk_pos)
      _ = ∑ _r ∈ good, (1 / (Fy.card : ℝ)) := by
          rw [cfg.card_fiber y k, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ r ∈ good, colElemWeight Vis col pins x y r :=
          Finset.sum_le_sum fun r hr =>
            le_colElemWeight_of_isColWitnessList hUniv hundist (hWL_Fx r (hGoodSub hr))
      _ ≤ ∑ r ∈ tracked, colElemWeight Vis col pins x y r :=
          Finset.sum_le_sum_of_subset_of_nonneg hGoodTr
            (fun r _ _ => colElemWeight_nonneg Vis col pins x y r)
      _ = colPairWeight Vis tracked col pins x y := rfl
  have hPosLabel : ∀ (ω : Ω) (r : V), 0 < ρ_lbl ω r → 4 * B ≤ ρ_lbl ω r := by
    intro ω r hpos
    dsimp [ρ_lbl] at hpos ⊢
    have hgpos : 0 < g ω r := by linarith
    linarith [hg_pos_lb ω r hgpos]
  have hExpRho : ∀ r ∈ tracked, 1 ≤ μ.expect (fun ω => ρ_lbl ω r) := by
    intro r hr
    have hge : (1 : ℝ) / 4 ≤ μ.expect (fun ω => g ω r) := (Finset.mem_filter.1 hr).2
    dsimp [ρ_lbl]
    rw [μ.expect_const_mul]
    linarith
  have hExpPair : ∀ r ∈ tracked, ∀ r' : V, r' ≠ r →
      μ.expect (fun ω => ρ_lbl ω r * ρ_lbl ω r') ≤ B := by
    intro r _ r' hne
    have hEq : (fun ω => ρ_lbl ω r * ρ_lbl ω r') = fun ω => 16 * (g ω r * g ω r') := by
      ext ω; dsimp [ρ_lbl]; ring
    rw [hEq, μ.expect_const_mul]
    have := hPairUB r r' hne.symm
    dsimp [B]
    linarith
  have hExpSq : ∀ r ∈ tracked, η * μ.expect (fun ω => (ρ_lbl ω r) ^ 2) ≤ B := by
    intro r _
    have hEq : (fun ω => (ρ_lbl ω r) ^ 2) = fun ω => 16 * ((g ω r) ^ 2) := by
      ext ω; dsimp [ρ_lbl]; ring
    rw [hEq, μ.expect_const_mul]
    have h2dk_sq : (2 / dk) * μ.expect (fun ω => (g ω r) ^ 2) ≤ 8 * Q := by
      have hPt : ∀ ω : Ω, (g ω r) ^ 2 ≤ (n / dk) * g ω r := by
        intro ω
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hg_ub ω r) (hg_nonneg ω r)
      calc
        (2 / dk) * μ.expect (fun ω => (g ω r) ^ 2)
          ≤ (2 / dk) * μ.expect (fun ω => (n / dk) * g ω r) :=
            mul_le_mul_of_nonneg_left (μ.expect_mono hPt) (by positivity)
        _ = (2 * n / (dk ^ 2)) * μ.expect (fun ω => g ω r) := by
            rw [μ.expect_const_mul]; ring
        _ ≤ 4 * (2 * Q) := by
            have h1 : 2 * n / (dk ^ 2) ≤ 4 := by
              rw [div_le_iff₀ (pow_pos hdk_pos 2)]
              linarith [hValSq]
            exact mul_le_mul h1 (hEg_le_2Q r)
              (μ.expect_nonneg fun ω => hg_nonneg ω r) (by norm_num)
        _ = 8 * Q := by ring
    have hSplitη : η * (16 * μ.expect (fun ω => (g ω r) ^ 2)) =
        16 * (((Λ : ℝ) / dk) * μ.expect (fun ω => (g ω r) ^ 2) +
              (2 / dk) * μ.expect (fun ω => (g ω r) ^ 2)) := by
      dsimp [η]; ring
    rw [hSplitη]
    dsimp [B]
    linarith [hΛ_cancel r, h2dk_sq, hQ]
  have hExpReach : ∀ r ∈ tracked,
      (D : ℝ) / B ≤ μ.expect (fun ω => (((Γ ω r ∩ tracked).erase r).card : ℝ)) := by
    intro r _
    have hrNot : r ∉ cfg.fiber r k := by
      intro hm
      have : cfg.color r r = k := (Finset.mem_filter.1 hm).2
      rw [(cfg.color_diag_iff r r).2 rfl] at this
      exact hk_ne_diag this.symm
    have hEqSet : ∀ ω : Ω, (Γ ω r ∩ tracked).erase r = cfg.fiber r k ∩ tracked := by
      intro ω
      ext z
      simp only [Γ, Finset.mem_erase, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hzr, rfl | hzF, hzT⟩
        · exact False.elim (hzr rfl)
        · exact ⟨hzF, hzT⟩
      · rintro ⟨hzF, hzT⟩
        exact ⟨fun hEq => hrNot (hEq ▸ hzF), Or.inr hzF, hzT⟩
    simp_rw [hEqSet]
    rw [μ.expect_const]
    have hCardLB : dk / (4 * Q) ≤ ((cfg.fiber r k ∩ tracked).card : ℝ) := by
      have hUB : ∑ u ∈ cfg.fiber r k ∩ tracked, μ.expect (fun ω => g ω u) ≤
          ((cfg.fiber r k ∩ tracked).card : ℝ) * (2 * Q) := by
        calc
          ∑ u ∈ cfg.fiber r k ∩ tracked, μ.expect (fun ω => g ω u)
            ≤ ∑ _u ∈ cfg.fiber r k ∩ tracked, (2 * Q) :=
              Finset.sum_le_sum fun u _ => hEg_le_2Q u
          _ = ((cfg.fiber r k ∩ tracked).card : ℝ) * (2 * Q) := by simp
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hTrackedFiberMass r, hUB]
    have hDB_le : (D : ℝ) / B ≤ dk / (4 * Q) := by
      dsimp [D, B, dk]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hdk_ge16, hQ]
    exact hDB_le.trans hCardLB
  have hExpOverlap : ∀ r ∈ tracked, ∀ r' : V, r' ≠ r →
      μ.expect (fun ω => ((Γ ω r ∩ Γ ω r').card : ℝ)) ≤ η * (D : ℝ) := by
    intro r _ r' hne
    have hPt : ∀ ω : Ω, (Γ ω r ∩ Γ ω r').card ≤ Λ + 2 := by
      intro ω
      dsimp [Γ]
      have hSub : insert r (cfg.fiber r k) ∩ insert r' (cfg.fiber r' k) ⊆
          insert r (insert r' (cfg.fiber r k ∩ cfg.fiber r' k)) := by
        intro z hz
        rcases Finset.mem_inter.1 hz with ⟨hz1, hz2⟩
        rcases Finset.mem_insert.1 hz1 with rfl | h1
        · exact Finset.mem_insert_self z _
        · rcases Finset.mem_insert.1 hz2 with rfl | h2
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self z _)
          · exact Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨h1, h2⟩))
      have hIntLe : (cfg.fiber r k ∩ cfg.fiber r' k).card ≤ Λ := by
        have h := card_fiber_transpose_inter_le_maxInOverlap cfg k hne.symm
        rwa [hkSymm] at h
      calc
        (insert r (cfg.fiber r k) ∩ insert r' (cfg.fiber r' k)).card
          ≤ (insert r (insert r' (cfg.fiber r k ∩ cfg.fiber r' k))).card :=
            Finset.card_le_card hSub
        _ ≤ (insert r' (cfg.fiber r k ∩ cfg.fiber r' k)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (cfg.fiber r k ∩ cfg.fiber r' k).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ Λ + 2 := by omega
    calc
      μ.expect (fun ω => ((Γ ω r ∩ Γ ω r').card : ℝ))
        ≤ μ.expect (fun _ => ((Λ : ℝ) + 2)) :=
          μ.expect_mono fun ω => by exact_mod_cast hPt ω
      _ = (Λ : ℝ) + 2 := μ.expect_const _
      _ = η * dk := by dsimp [η]; field_simp [ne_of_gt hdk_pos]
      _ ≤ η * (D : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hη_pos)
          dsimp [D, dk]; push_cast; linarith
  rcases exists_discrete_pins_of_col_progress μ Vis tracked col stepPins ρ_lbl Γ D k_step B η
    hCardV hTrackedPos hB_ge2 hη_pos hLen hRules hWeightLB hPosLabel hExpRho hExpPair hExpSq
    hExpReach hExpOverlap with ⟨pins, hlen, hDisc⟩
  refine ⟨pins, hlen.trans ?_, hDisc⟩
  refine Nat.mul_le_mul_left k_step (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by
    have hTrPos : (0 : ℝ) < (tracked.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.2 hTrackedPos)
    have hVPos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card V by omega)
    positivity) ?_) (by positivity)
  have hTrLe : (tracked.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _))
  have h2B_pos : 0 ≤ 2 * B * ((Fintype.card V : ℝ) ^ 2) := by positivity
  calc
    2 * B * (tracked.card : ℝ) * ((Fintype.card V : ℝ) ^ 2)
      = (2 * B * ((Fintype.card V : ℝ) ^ 2)) * (tracked.card : ℝ) := by ring
    _ ≤ (2 * B * ((Fintype.card V : ℝ) ^ 2)) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left hTrLe h2B_pos
    _ = 2 * B * ((Fintype.card V : ℝ) ^ 3) := by ring

end ConfigurationPairCriterion

end TruthMines.Results.NonGeometricConfigSplitting
