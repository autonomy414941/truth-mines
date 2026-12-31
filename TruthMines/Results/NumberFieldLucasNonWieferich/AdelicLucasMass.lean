module

public import TruthMines.Results.NumberFieldLucasNonWieferich.LucasPlaceOrder
public import TruthMines.Core.NumberTheory.NumberFieldHeightsAndSUnits.AbcRadical

/-!
# `S`-Truncated Adelic Logarithmic Norm and Homogeneous Cyclotomic Unitary Mass

For an arbitrary algebraic number field `L` (`[Field L] [NumberField L]`) and any pair of nonzero
algebraic integers `α, β : 𝓞 L` whose ratio `r = (α : L) / (β : L)` is not a root of unity (with
**no** coprimality hypothesis on `α, β` and **no** archimedean dominance `|α|_σ > |β|_σ`
hypothesis), this module establishes:

1. **`S`-Truncated Adelic Logarithmic Norm (`logNormOutside S γ`)**:
   Exact additivity on products (`logNormOutside_prod`), unitary/powerful decomposition outside `S`
   (`logNormOutside_eq_unitary_add_powerful`), and the product-formula quotient height inequality
   `logNormOutside S γ ≤ Height.logHeight₁ ((γ : L) / (δ : L))` whenever `activePlaces δ ⊆ S`
   (`logNormOutside_le_logHeight₁_div`). In particular, common prime ideal factors of `α` and `β`
   cancel in the ratio `(α ^ m - β ^ m) / β ^ m = (α / β) ^ m - 1` and do not inflate the height
   slope beyond `Height.logHeight₁ ((α : L) / (β : L))`.
2. **Siegel-Free Homogeneous Cyclotomic Unitary Mass Lower Bound (`sum_unitary_cyclotomicHomog_ge`)**:
   Under `NumberFieldAbcOn L`, for any finite set of excluded places `S : Finset (FinPlace L)`
   containing `activePlaces α ∪ activePlaces β` and every `ε > 0`, there exists `A > 0` such that
   for all `m ≥ 1`,
   `((Nat.totient m : ℝ) - 2 * ε * (sigmaOne m : ℝ)) * Height.logHeight₁ ((α : L) / (β : L)) -
      A * ((tauCount m : ℝ) + 1) ≤
    ∑ v ∈ unitaryPlaces (α ^ m - β ^ m) \ S, localLogVal v (cyclotomicHomog α β m)`.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.NumberTheory (logarithmicRadical abcFinSupport mem_abcFinSupport_iff finrank_mul_logarithmicRadical_eq)

namespace TruthMines.NumberFieldLucasNonWieferich

open NumberField
open TruthMines.NumberFieldNonWieferich
open TruthMines.Core.NumberTheory.Arith
open TruthMines.NumberFieldSubexponentialAbc
open scoped Classical BigOperators ArithmeticFunction.Moebius

section TruncatedLogNorm

variable {L : Type*} [Field L] [NumberField L]

/-- Logarithmic ideal norm of `γ : 𝓞 L` truncated outside a finite set of places `S`. -/
noncomputable def logNormOutside (S : Finset (FinPlace L)) (γ : 𝓞 L) : ℝ :=
  ∑ v ∈ activePlaces γ \ S, localLogVal v γ

lemma logNormOutside_nonneg (S : Finset (FinPlace L)) (γ : 𝓞 L) :
    0 ≤ logNormOutside S γ :=
  Finset.sum_nonneg fun v _ => localLogVal_nonneg v γ

lemma logNormOutside_eq_unitary_add_powerful (S : Finset (FinPlace L)) (γ : 𝓞 L) :
    logNormOutside S γ =
      (∑ v ∈ unitaryPlaces γ \ S, localLogVal v γ) +
        ∑ v ∈ powerfulPlaces γ \ S, localLogVal v γ := by
  unfold logNormOutside unitaryPlaces powerfulPlaces
  have h1 : (activePlaces γ).filter (fun v => γ ∉ v.asIdeal ^ 2) \ S =
      (activePlaces γ \ S).filter (fun v => γ ∉ v.asIdeal ^ 2) := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
  have h2 : (activePlaces γ).filter (fun v => γ ∈ v.asIdeal ^ 2) \ S =
      (activePlaces γ \ S).filter (fun v => γ ∈ v.asIdeal ^ 2) := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
  rw [h1, h2, add_comm, Finset.sum_filter_add_sum_filter_not]

lemma log_absNorm_le_logNormOutside_of_mem_unitaryPlaces
    {S : Finset (FinPlace L)} {γ : 𝓞 L} {v : FinPlace L}
    (hv : v ∈ unitaryPlaces γ \ S) :
    Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ logNormOutside S γ := by
  have hv_unit : v ∈ unitaryPlaces γ := (Finset.mem_sdiff.mp hv).1
  have hv_act : v ∈ activePlaces γ \ S :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv_unit).1, (Finset.mem_sdiff.mp hv).2⟩
  rw [← localLogVal_eq_log_absNorm_of_mem_unitaryPlaces hv_unit]
  exact Finset.single_le_sum (fun w _ => localLogVal_nonneg w γ) hv_act

lemma logNormOutside_eq_sum_of_subset (S U : Finset (FinPlace L)) (γ : 𝓞 L)
    (hsub : activePlaces γ \ S ⊆ U) (hdisj : ∀ v ∈ U, v ∉ S) :
    logNormOutside S γ = ∑ v ∈ U, localLogVal v γ := by
  unfold logNormOutside
  refine Finset.sum_subset hsub fun v hvU hnot => ?_
  by_contra hnz
  have hv_act : v ∈ activePlaces γ :=
    (Set.Finite.mem_toFinset _).mpr (Function.mem_support.mpr hnz)
  exact hnot (Finset.mem_sdiff.mpr ⟨hv_act, hdisj v hvU⟩)

lemma logNormOutside_mul (S : Finset (FinPlace L)) {γ₁ γ₂ : 𝓞 L}
    (h₁ : γ₁ ≠ 0) (h₂ : γ₂ ≠ 0) :
    logNormOutside S (γ₁ * γ₂) = logNormOutside S γ₁ + logNormOutside S γ₂ := by
  let U : Finset (FinPlace L) := (activePlaces (γ₁ * γ₂) ∪ activePlaces γ₁ ∪ activePlaces γ₂) \ S
  have hdisj : ∀ v ∈ U, v ∉ S := fun v hv => (Finset.mem_sdiff.mp hv).2
  have hsub12 : activePlaces (γ₁ * γ₂) \ S ⊆ U := by
    intro v hv
    simp only [U, Finset.mem_sdiff, Finset.mem_union] at hv ⊢
    exact ⟨Or.inl (Or.inl hv.1), hv.2⟩
  have hsub1 : activePlaces γ₁ \ S ⊆ U := by
    intro v hv
    simp only [U, Finset.mem_sdiff, Finset.mem_union] at hv ⊢
    exact ⟨Or.inl (Or.inr hv.1), hv.2⟩
  have hsub2 : activePlaces γ₂ \ S ⊆ U := by
    intro v hv
    simp only [U, Finset.mem_sdiff, Finset.mem_union] at hv ⊢
    exact ⟨Or.inr hv.1, hv.2⟩
  rw [logNormOutside_eq_sum_of_subset S U (γ₁ * γ₂) hsub12 hdisj,
    logNormOutside_eq_sum_of_subset S U γ₁ hsub1 hdisj,
    logNormOutside_eq_sum_of_subset S U γ₂ hsub2 hdisj,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => localLogVal_mul h₁ h₂ v

lemma logNormOutside_one (S : Finset (FinPlace L)) :
    logNormOutside S (1 : 𝓞 L) = 0 := by
  unfold logNormOutside
  refine Finset.sum_eq_zero fun v _ => ?_
  unfold localLogVal
  simp

lemma logNormOutside_prod (S : Finset (FinPlace L)) {ι : Type*} (s : Finset ι) (f : ι → 𝓞 L)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    logNormOutside S (∏ i ∈ s, f i) = ∑ i ∈ s, logNormOutside S (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [logNormOutside_one]
  | @insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_ne
    rw [Finset.prod_insert ha, logNormOutside_mul S ha_ne hprod_ne, Finset.sum_insert ha, ih hs_ne]

/-- Product-formula quotient height upper bound: for any nonzero `γ, δ : 𝓞 L` and any finite set
`S : Finset (FinPlace L)` containing `activePlaces δ`,
`logNormOutside S γ ≤ Height.logHeight₁ ((γ : L) / (δ : L))`. -/
theorem logNormOutside_le_logHeight₁_div {S : Finset (FinPlace L)} {γ δ : 𝓞 L}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hδS : activePlaces δ ⊆ S) :
    logNormOutside S γ ≤ Height.logHeight₁ ((γ : L) / (δ : L)) := by
  have hγL : (γ : L) ≠ 0 := fun h0 => hγ (Subtype.ext h0)
  have hδL : (δ : L) ≠ 0 := fun h0 => hδ (Subtype.ext h0)
  set y : L := (γ : L) / (δ : L)
  have hy0 : y ≠ 0 := div_ne_zero hγL hδL
  let tup : Fin 2 → L := ![y, 1]
  have htup_fin : (Set.range tup).Finite := Set.finite_range tup
  have hH_eq : Height.logHeight₁ y =
      ∑ᶠ v : Place L, (v.deg : ℝ) * Real.log (v.abvMax tup) := by
    rw [Height.logHeight₁_eq_logHeight, Place.logHeight_eq_finsum htup_fin]
  have hsupp_H : Function.HasFiniteSupport
      (fun v : Place L => (v.deg : ℝ) * Real.log (v.abvMax tup)) :=
    (Place.hasFiniteSupport_log_abvMax htup_fin).subset fun v hv h0 => hv (by simp [h0])
  have hsupp_neg : Function.HasFiniteSupport
      (fun v : Place L => -((v.deg : ℝ) * Real.log (v.abv y))) :=
    (Place.hasFiniteSupport_log y).subset fun v hv h0 => hv (by simp [h0])
  have hpf_deg : ∑ᶠ v : Place L, (v.deg : ℝ) * Real.log (v.abv y) = 0 := by
    have hpf_wt := Place.product_formula y
    have hmul : (Module.finrank ℚ L : ℝ) *
        (∑ᶠ v : Place L, v.weight * Real.log (v.abv y)) =
          ∑ᶠ v : Place L, (v.deg : ℝ) * Real.log (v.abv y) := by
      rw [mul_finsum]
      refine finsum_congr fun v => ?_
      unfold Place.weight
      have hfr_ne : (Module.finrank ℚ L : ℝ) ≠ 0 := (finrank_rat_cast_pos L).ne'
      field_simp [hfr_ne]
    rw [hpf_wt, mul_zero] at hmul
    exact hmul.symm
  let g : Place L → ℝ :=
    fun v => (v.deg : ℝ) * Real.log (v.abvMax tup) + -((v.deg : ℝ) * Real.log (v.abv y))
  have hH_g : Height.logHeight₁ y = ∑ᶠ v : Place L, g v := by
    dsimp only [g]
    rw [finsum_add_distrib hsupp_H hsupp_neg, finsum_neg_distrib, hpf_deg, neg_zero, add_zero, hH_eq]
  have hg_supp : Function.HasFiniteSupport g :=
    (hsupp_H.union hsupp_neg).subset fun v hv => by
      simp only [Function.mem_support, Set.mem_union] at hv ⊢
      by_contra hnot
      have h1 : (v.deg : ℝ) * Real.log (v.abvMax tup) = 0 :=
        not_not.mp fun h => hnot (Or.inl h)
      have h2 : -((v.deg : ℝ) * Real.log (v.abv y)) = 0 :=
        not_not.mp fun h => hnot (Or.inr h)
      exact hv (by dsimp only [g]; rw [h1, h2, add_zero])
  have hg_nn : ∀ v : Place L, 0 ≤ g v := by
    intro v
    have hy_pos : 0 < v.abv y := v.abv.pos hy0
    have hy_le : v.abv y ≤ v.abvMax tup := by
      simpa [tup] using Place.le_abvMax v htup_fin (0 : Fin 2)
    have hlog_le : Real.log (v.abv y) ≤ Real.log (v.abvMax tup) := Real.log_le_log hy_pos hy_le
    have hdeg_nn : (0 : ℝ) ≤ (v.deg : ℝ) := by positivity
    dsimp only [g]
    nlinarith
  have hg_fin : ∀ w ∈ activePlaces γ \ S, g (Place.fin w) = localLogVal w γ := by
    intro w hw
    have hw_notS : w ∉ S := (Finset.mem_sdiff.mp hw).2
    have hδ_not_mem : δ ∉ w.asIdeal := by
      intro hmem
      exact hw_notS (hδS (mem_activePlaces_iff.mpr ⟨hδ, hmem⟩))
    have hδ_abv : w.abv (δ : L) = 1 := (w.abv_eq_one_iff δ).mpr hδ_not_mem
    have hy_abv : (Place.fin w).abv y = w.abv (γ : L) := by
      dsimp only [y]
      rw [Place.abv_fin, map_div₀ w.abv, hδ_abv, div_one]
    have habvMax_eq : (Place.fin w).abvMax tup = 1 := by
      apply le_antisymm
      · refine Place.abvMax_le (Place.fin w) zero_le_one fun i => ?_
        fin_cases i
        · change (Place.fin w).abv y ≤ 1
          rw [hy_abv]
          exact w.abv_le_one γ
        · simp [tup]
      · simpa [tup] using Place.le_abvMax (Place.fin w) htup_fin (1 : Fin 2)
    dsimp only [g, localLogVal]
    rw [habvMax_eq, Real.log_one, mul_zero, zero_add, Place.deg_fin, hy_abv]
    ring
  let emb : FinPlace L ↪ Place L := ⟨Place.fin, fun _ _ h => Place.fin.inj h⟩
  let F_set : Finset (Place L) := (activePlaces γ \ S).map emb
  let T_set : Finset (Place L) := hg_supp.toFinset
  have hsum_F : logNormOutside S γ = ∑ v ∈ F_set, g v := by
    unfold logNormOutside
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun w hw => (hg_fin w hw).symm
  have hsum_T : ∑ᶠ v : Place L, g v = ∑ v ∈ F_set ∪ T_set, g v := by
    rw [finsum_eq_sum g hg_supp]
    refine Finset.sum_subset Finset.subset_union_right fun v _ hnot => ?_
    by_contra hnz
    exact hnot ((Set.Finite.mem_toFinset hg_supp).mpr (Function.mem_support.mpr hnz))
  rw [hH_g, hsum_T, hsum_F]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun v _ _ => hg_nn v

end TruncatedLogNorm

section HomogeneousCyclotomicMass

variable {L : Type*} [Field L] [NumberField L]

/-- Under `NumberFieldAbcOn L`, for any nonzero `α, β : 𝓞 L` whose ratio `(α : L) / (β : L)` is not
a root of unity, any finite set of places `S : Finset (FinPlace L)` containing
`activePlaces α ∪ activePlaces β`, and every `ε > 0`, there exists `A > 0` such that for all `m ≥ 1`,
`|logNormOutside S (α ^ m - β ^ m) - m * logHeight₁ ((α : L) / (β : L))| ≤ ε * m * h0 + A` and
`∑ v ∈ powerfulPlaces (α ^ m - β ^ m) \ S, localLogVal v (α ^ m - β ^ m) ≤ ε * m * h0 + A`. -/
lemma logNormOutside_pow_sub_pow_and_powerful_bounds (habc : NumberFieldAbcOn L)
    {α β : 𝓞 L} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hord : ¬ IsOfFinOrder ((α : L) / (β : L)))
    {S : Finset (FinPlace L)}
    (hαS : activePlaces α ⊆ S) (hβS : activePlaces β ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    let h0 : ℝ := Height.logHeight₁ ((α : L) / (β : L))
    ∃ A : ℝ, 0 < A ∧
      ∀ {m : ℕ}, 0 < m →
        |logNormOutside S (α ^ m - β ^ m) - (m : ℝ) * h0| ≤ ε * (m : ℝ) * h0 + A ∧
        (∑ v ∈ powerfulPlaces (α ^ m - β ^ m) \ S, localLogVal v (α ^ m - β ^ m)) ≤
          ε * (m : ℝ) * h0 + A := by
  intro h0
  have hαL : (α : L) ≠ 0 := fun h => hα0 (Subtype.ext h)
  have hβL : (β : L) ≠ 0 := fun h => hβ0 (Subtype.ext h)
  set r : L := (α : L) / (β : L)
  have hr0 : r ≠ 0 := div_ne_zero hαL hβL
  have hh0_pos : 0 < h0 := logHeight₁_pos_of_ne_zero_of_not_isOfFinOrder hr0 hord
  set d_r : ℝ := (Module.finrank ℚ L : ℝ)
  have hd_pos : 0 < d_r := finrank_rat_cast_pos L
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have h2δ_le_ε : 2 * δ ≤ ε := by
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  obtain ⟨C_δ, hC_pos, hC_δ⟩ := habc δ hδ_pos
  let C_S : ℝ := ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)
  have hCS_nn : 0 ≤ C_S := Finset.sum_nonneg fun v _ => (log_absNorm_pos v).le
  let A : ℝ := 2 * ((1 + δ) * (C_S + d_r * Real.log 2) + d_r * C_δ) + d_r * Real.log 2 + 1
  have hA_pos : 0 < A := by
    dsimp only [A]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨A, hA_pos, ?_⟩
  intro m hm
  set γ : 𝓞 L := α ^ m - β ^ m
  have hγ_ne : γ ≠ 0 := by
    intro h0_γ
    have hpow_eq : α ^ m = β ^ m := sub_eq_zero.mp h0_γ
    apply hord
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
    dsimp only [r]
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m hβL)]
    exact congrArg (algebraMap (𝓞 L) L) hpow_eq
  have hβm_ne : β ^ m ≠ 0 := pow_ne_zero m hβ0
  have hβmS : activePlaces (β ^ m) ⊆ S := by
    intro v hv
    rw [mem_activePlaces_iff] at hv
    exact hβS (mem_activePlaces_iff.mpr ⟨hβ0, v.isPrime.mem_of_pow_mem m hv.2⟩)
  -- Upper bound `logNormOutside S γ ≤ m * h0 + d_r * log 2`
  have hupper : logNormOutside S γ ≤ (m : ℝ) * h0 + d_r * Real.log 2 := by
    have h1 := logNormOutside_le_logHeight₁_div hγ_ne hβm_ne hβmS
    have hdiv_eq : ((γ : L) / ((β ^ m : 𝓞 L) : L)) = r ^ m - 1 := by
      dsimp only [γ, r]
      push_cast
      rw [div_pow]
      field_simp [hβL]
    rw [hdiv_eq] at h1
    have h2 := Height.logHeight₁_sub_le (r ^ m) 1
    rw [Height.logHeight₁_pow, Height.logHeight₁_one, add_zero,
      NumberField.totalWeight_eq_finrank] at h2
    dsimp only [h0, r, d_r] at h1 h2 ⊢
    linarith
  -- Decompose `logNormOutside S γ = u_m + w_m`
  set u_m : ℝ := ∑ v ∈ unitaryPlaces γ \ S, localLogVal v γ
  set w_m : ℝ := ∑ v ∈ powerfulPlaces γ \ S, localLogVal v γ
  have huw_eq : logNormOutside S γ = u_m + w_m := logNormOutside_eq_unitary_add_powerful S γ
  have hu_nn : 0 ≤ u_m := Finset.sum_nonneg fun v _ => localLogVal_nonneg v γ
  have hw_nn : 0 ≤ w_m := Finset.sum_nonneg fun v _ => localLogVal_nonneg v γ
  -- Bound `d_r * logarithmicRadical (r ^ m) ≤ C_S + u_m + w_m / 2`
  set x : L := r ^ m
  have hx0 : x ≠ 0 := pow_ne_zero m hr0
  have hx1 : x ≠ 1 := by
    intro h1
    exact hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, h1⟩)
  have hrad_le : d_r * logarithmicRadical x ≤ C_S + u_m + w_m / 2 := by
    dsimp only [d_r]
    rw [finrank_mul_logarithmicRadical_eq hx0 hx1]
    let S_x : Finset (FinPlace L) :=
      (abcFinSupport x hx0 hx1).map FinitePlace.equivHeightOneSpectrum.toEmbedding
    have hsum_map :
        (∑ v ∈ abcFinSupport x hx0 hx1, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) =
          ∑ v ∈ S_x, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      simp [S_x, Finset.sum_map, FinitePlace.equivHeightOneSpectrum_apply]
    rw [hsum_map]
    have hcov : S_x ⊆ S ∪ ((unitaryPlaces γ \ S) ∪ (powerfulPlaces γ \ S)) := by
      intro v hv
      simp only [Finset.mem_union]
      by_cases hvS : v ∈ S
      · exact Or.inl hvS
      · right
        have hα_not : α ∉ v.asIdeal := fun h => hvS (hαS (mem_activePlaces_iff.mpr ⟨hα0, h⟩))
        have hβ_not : β ∉ v.asIdeal := fun h => hvS (hβS (mem_activePlaces_iff.mpr ⟨hβ0, h⟩))
        have hα_abv : v.abv (α : L) = 1 := (v.abv_eq_one_iff α).mpr hα_not
        have hβ_abv : v.abv (β : L) = 1 := (v.abv_eq_one_iff β).mpr hβ_not
        have hx_abv : v.abv x = 1 := by
          dsimp only [x, r]
          rw [map_pow, map_div₀ v.abv, hα_abv, hβ_abv, div_one, one_pow]
        have hmem_abc : v.mathlib ∈ abcFinSupport x hx0 hx1 := by
          rcases Finset.mem_map.mp hv with ⟨w, hw, heq⟩
          subst heq
          change FinitePlace.equivHeightOneSpectrum.symm (FinitePlace.equivHeightOneSpectrum w) ∈ _
          rwa [Equiv.symm_apply_apply]
        rw [mem_abcFinSupport_iff hx0 hx1] at hmem_abc
        rcases hmem_abc with hvx | hv1x
        · exfalso
          apply hvx
          rw [← v.abv_pow_deg x, hx_abv, one_pow]
        · have h1x_eq : 1 - x = -((γ : L) / ((β : L) ^ m)) := by
            dsimp only [x, r, γ]
            push_cast
            rw [div_pow]
            field_simp [hβL]
            ring
          have hγ_ne1 : v.abv (γ : L) ≠ 1 := by
            intro h1
            apply hv1x
            rw [← v.abv_pow_deg (1 - x), h1x_eq, v.abv.map_neg, map_div₀ v.abv, map_pow,
              hβ_abv, one_pow, div_one, h1, one_pow]
          have hγ_mem : γ ∈ v.asIdeal := not_not.mp (mt (v.abv_eq_one_iff γ).mpr hγ_ne1)
          by_cases hsq : γ ∈ v.asIdeal ^ 2
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨(mem_powerfulPlaces_iff hγ_ne).mpr hsq, hvS⟩)
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨(mem_unitaryPlaces_iff hγ_ne).mpr ⟨hγ_mem, hsq⟩, hvS⟩)
    have h1 :
        (∑ v ∈ S_x, Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤
          ∑ v ∈ S ∪ ((unitaryPlaces γ \ S) ∪ (powerfulPlaces γ \ S)),
            Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun v _ _ => (log_absNorm_pos v).le
    have hsum_un : ∀ (s₁ s₂ : Finset (FinPlace L)),
        (∑ v ∈ s₁ ∪ s₂, Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤
          (∑ v ∈ s₁, Real.log (Ideal.absNorm v.asIdeal : ℝ)) +
            ∑ v ∈ s₂, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      intro s₁ s₂
      have hu := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂)
        (f := fun v => Real.log (Ideal.absNorm v.asIdeal : ℝ))
      have hi : 0 ≤ ∑ v ∈ s₁ ∩ s₂, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        Finset.sum_nonneg fun v _ => (log_absNorm_pos v).le
      linarith
    have h2 :
        (∑ v ∈ S ∪ ((unitaryPlaces γ \ S) ∪ (powerfulPlaces γ \ S)),
            Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤
          C_S +
            ((∑ v ∈ unitaryPlaces γ \ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) +
              ∑ v ∈ powerfulPlaces γ \ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) := by
      linarith [hsum_un S ((unitaryPlaces γ \ S) ∪ (powerfulPlaces γ \ S)),
        hsum_un (unitaryPlaces γ \ S) (powerfulPlaces γ \ S)]
    have hu_eq :
        (∑ v ∈ unitaryPlaces γ \ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) = u_m := by
      dsimp only [u_m]
      exact Finset.sum_congr rfl fun v hv =>
        (localLogVal_eq_log_absNorm_of_mem_unitaryPlaces (Finset.mem_sdiff.mp hv).1).symm
    have hw_half :
        (∑ v ∈ powerfulPlaces γ \ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤ w_m / 2 := by
      have h2w :
          2 * (∑ v ∈ powerfulPlaces γ \ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) ≤ w_m := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v hv =>
          two_mul_log_absNorm_le_localLogVal_of_mem_powerfulPlaces (Finset.mem_sdiff.mp hv).1
      linarith
    linarith
  -- Apply `NumberFieldAbcOn L` at `x = r ^ m`
  have habc_inst := hC_δ x hx0 hx1
  have habc_d : (m : ℝ) * h0 ≤ (1 + δ) * (C_S + u_m + w_m / 2) + d_r * C_δ := by
    have hmul := mul_le_mul_of_nonneg_left habc_inst hd_pos.le
    rw [← logHeight₁_eq_finrank_mul_absoluteLogHeight] at hmul
    have hpow_h : Height.logHeight₁ x = (m : ℝ) * h0 := Height.logHeight₁_pow r m
    rw [hpow_h] at hmul
    dsimp only [d_r] at hmul
    nlinarith
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdr_log2 : 0 ≤ d_r * Real.log 2 := mul_nonneg hd_pos.le hlog2_nn
  have hdr_Cδ : 0 ≤ d_r * C_δ := mul_nonneg hd_pos.le hC_pos.le
  have hw_le : w_m ≤ ε * (m : ℝ) * h0 + A := by
    have hhalf_w : (1 + δ) * (w_m / 2) ≤
        δ * (m : ℝ) * h0 + (1 + δ) * (C_S + d_r * Real.log 2) + d_r * C_δ := by
      nlinarith
    have hw_2δ : w_m ≤ 2 * δ * (m : ℝ) * h0 +
        2 * ((1 + δ) * (C_S + d_r * Real.log 2) + d_r * C_δ) := by
      nlinarith
    have h2δ_m : 2 * δ * (m : ℝ) * h0 ≤ ε * (m : ℝ) * h0 := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) * h0 := by positivity
      nlinarith
    dsimp only [A]
    linarith
  have habs_le : |logNormOutside S γ - (m : ℝ) * h0| ≤ ε * (m : ℝ) * h0 + A := by
    rw [abs_le]
    constructor
    · have h1 : (m : ℝ) * h0 ≤ (1 + δ) * logNormOutside S γ + (1 + δ) * C_S + d_r * C_δ := by
        nlinarith [logNormOutside_nonneg S γ]
      have h2 : (m : ℝ) * h0 - logNormOutside S γ ≤
          δ * ((m : ℝ) * h0 + d_r * Real.log 2) + (1 + δ) * C_S + d_r * C_δ := by
        nlinarith
      have hδ_le_ε : δ ≤ ε := by linarith
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) * h0 := by positivity
      have hδ_m : δ * ((m : ℝ) * h0) ≤ ε * (m : ℝ) * h0 := by nlinarith
      dsimp only [A]
      nlinarith
    · have hm_nn : (0 : ℝ) ≤ ε * (m : ℝ) * h0 := by positivity
      have h1δ_CS : 0 ≤ (1 + δ) * (C_S + d_r * Real.log 2) := by positivity
      dsimp only [A]
      linarith
  exact ⟨habs_le, hw_le⟩

/-- **Siegel-Free Homogeneous Cyclotomic Unitary Mass Lower Bound**:
Under `NumberFieldAbcOn L`, for every pair of nonzero `α, β : 𝓞 L` whose ratio `(α : L) / (β : L)`
is not a root of unity, every finite set `S : Finset (FinPlace L)` containing
`activePlaces α ∪ activePlaces β`, and every `ε > 0`, there exists `A > 0` such that for all `m ≥ 1`,
`((Nat.totient m : ℝ) - 2 * ε * (sigmaOne m : ℝ)) * Height.logHeight₁ ((α : L) / (β : L)) -
    A * ((tauCount m : ℝ) + 1) ≤
  ∑ v ∈ unitaryPlaces (α ^ m - β ^ m) \ S, localLogVal v (cyclotomicHomog α β m)`. -/
theorem sum_unitary_cyclotomicHomog_ge (habc : NumberFieldAbcOn L)
    {α β : 𝓞 L} (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hord : ¬ IsOfFinOrder ((α : L) / (β : L)))
    {S : Finset (FinPlace L)}
    (hαS : activePlaces α ⊆ S) (hβS : activePlaces β ⊆ S)
    {ε : ℝ} (hε : 0 < ε) :
    let h0 : ℝ := Height.logHeight₁ ((α : L) / (β : L))
    ∃ A : ℝ, 0 < A ∧
      ∀ {m : ℕ}, 0 < m →
        ((Nat.totient m : ℝ) - 2 * ε * (sigmaOne m : ℝ)) * h0 -
            A * ((tauCount m : ℝ) + 1) ≤
          ∑ v ∈ unitaryPlaces (α ^ m - β ^ m) \ S, localLogVal v (cyclotomicHomog α β m) := by
  intro h0
  obtain ⟨A, hA_pos, hbounds⟩ :=
    logNormOutside_pow_sub_pow_and_powerful_bounds habc hα0 hβ0 hord hαS hβS hε
  refine ⟨A, hA_pos, ?_⟩
  intro m hm
  let f : ℕ → ℝ := fun r => if r = 0 then 0 else logNormOutside S (cyclotomicHomog α β r)
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else logNormOutside S (α ^ n - β ^ n)
  have hsum_fg : ∀ n > 0, ∑ r ∈ n.divisors, f r = g n := by
    intro n hn
    dsimp only [f, g]
    rw [ite_eq_right hn.ne', ← prod_cyclotomicHomog_eq_pow_sub_pow hβ0 hn,
      logNormOutside_prod S n.divisors (fun r => cyclotomicHomog α β r)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
      rw [ite_eq_right hr_pos.ne']
    · intro r hr
      exact cyclotomicHomog_ne_zero_of_ratio_not_isOfFinOrder hβ0 hord (Nat.pos_of_mem_divisors hr)
  have hmoeb :
      ∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℝ) * g x.2 =
        logNormOutside S (cyclotomicHomog α β m) := by
    have h1 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).mp hsum_fg m hm
    simpa [f, hm.ne'] using h1
  let E : ℕ → ℝ := fun n => g n - (n : ℝ) * h0
  have hg_split : ∀ x ∈ m.divisorsAntidiagonal,
      (μ x.1 : ℝ) * g x.2 = (μ x.1 : ℝ) * (x.2 : ℝ) * h0 + (μ x.1 : ℝ) * E x.2 := by
    intro x _
    dsimp only [E]
    ring
  have hcyc_expand :
      logNormOutside S (cyclotomicHomog α β m) =
        (Nat.totient m : ℝ) * h0 + ∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℝ) * E x.2 := by
    rw [← hmoeb, Finset.sum_congr rfl hg_split, Finset.sum_add_distrib, ← Finset.sum_mul,
      moebius_id_eq_totient hm]
  have herr_le :
      |(∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℝ) * E x.2)| ≤
        ε * (sigmaOne m : ℝ) * h0 + A * (tauCount m : ℝ) := by
    calc
      |(∑ x ∈ m.divisorsAntidiagonal, (μ x.1 : ℝ) * E x.2)|
        ≤ ∑ x ∈ m.divisorsAntidiagonal, |(μ x.1 : ℝ) * E x.2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ m.divisorsAntidiagonal, (ε * (x.2 : ℝ) * h0 + A) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx2_mem : x.2 ∈ m.divisors := Nat.snd_mem_divisors_of_mem_antidiagonal hx
          have hx2_pos : 0 < x.2 := Nat.pos_of_mem_divisors hx2_mem
          have hE_le : |E x.2| ≤ ε * (x.2 : ℝ) * h0 + A := by
            dsimp only [E, g]
            rw [ite_eq_right hx2_pos.ne']
            exact (hbounds hx2_pos).1
          rw [abs_mul]
          have hmu_le : |(μ x.1 : ℝ)| ≤ 1 := by
            have hInt : |μ x.1| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
            exact_mod_cast hInt
          calc
            |(μ x.1 : ℝ)| * |E x.2| ≤ 1 * |E x.2| :=
              mul_le_mul_of_nonneg_right hmu_le (abs_nonneg _)
            _ = |E x.2| := one_mul _
            _ ≤ ε * (x.2 : ℝ) * h0 + A := hE_le
      _ = ∑ d ∈ m.divisors, (ε * (d : ℝ) * h0 + A) := by
          rw [Nat.sum_divisorsAntidiagonal' (f := fun _ d => ε * (d : ℝ) * h0 + A)]
      _ = ε * (sigmaOne m : ℝ) * h0 + A * (tauCount m : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h1 : (∑ d ∈ m.divisors, ε * (d : ℝ) * h0) = ε * (sigmaOne m : ℝ) * h0 := by
            unfold sigmaOne
            push_cast
            simp only [Finset.mul_sum, Finset.sum_mul]
          rw [h1, mul_comm (m.divisors.card : ℝ) A]
          rfl
  have hcyc_lower :
      ((Nat.totient m : ℝ) - ε * (sigmaOne m : ℝ)) * h0 - A * (tauCount m : ℝ) ≤
        logNormOutside S (cyclotomicHomog α β m) := by
    have hneg := neg_le_of_abs_le herr_le
    linarith [hcyc_expand]
  -- Decompose `logNormOutside S (cyclotomicHomog α β m)` across `unitaryPlaces (α ^ m - β ^ m) \ S`
  -- and `powerfulPlaces (α ^ m - β ^ m) \ S`.
  set Φ_m : 𝓞 L := cyclotomicHomog α β m
  set γ_m : 𝓞 L := α ^ m - β ^ m
  have hΦ_ne : Φ_m ≠ 0 := cyclotomicHomog_ne_zero_of_ratio_not_isOfFinOrder hβ0 hord hm
  let δ_m : 𝓞 L := ∏ r ∈ m.divisors.erase m, cyclotomicHomog α β r
  have hδ_ne : δ_m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr =>
    cyclotomicHomog_ne_zero_of_ratio_not_isOfFinOrder hβ0 hord
      (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hr))
  have hγ_fac : γ_m = Φ_m * δ_m := by
    dsimp only [γ_m, Φ_m, δ_m]
    rw [← prod_cyclotomicHomog_eq_pow_sub_pow hβ0 hm,
      ← Finset.mul_prod_erase _ _ (Nat.mem_divisors_self m hm.ne')]
  have hγ_ne : γ_m ≠ 0 := hγ_fac ▸ mul_ne_zero hΦ_ne hδ_ne
  have hsub_S : activePlaces Φ_m \ S ⊆ activePlaces γ_m \ S := by
    intro v hv
    rw [Finset.mem_sdiff, mem_activePlaces_iff] at hv ⊢
    refine ⟨⟨hγ_ne, ?_⟩, hv.2⟩
    rw [hγ_fac]
    exact Ideal.mul_mem_right δ_m _ hv.1.2
  have hΦ_on_γ :
      logNormOutside S Φ_m =
        (∑ v ∈ unitaryPlaces γ_m \ S, localLogVal v Φ_m) +
          ∑ v ∈ powerfulPlaces γ_m \ S, localLogVal v Φ_m := by
    rw [logNormOutside_eq_sum_of_subset S (activePlaces γ_m \ S) Φ_m hsub_S
      (fun v hv => (Finset.mem_sdiff.mp hv).2)]
    have h1 : unitaryPlaces γ_m \ S =
        (activePlaces γ_m \ S).filter (fun v => γ_m ∉ v.asIdeal ^ 2) := by
      unfold unitaryPlaces; ext v; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    have h2 : powerfulPlaces γ_m \ S =
        (activePlaces γ_m \ S).filter (fun v => γ_m ∈ v.asIdeal ^ 2) := by
      unfold powerfulPlaces; ext v; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
    rw [h1, h2, add_comm, Finset.sum_filter_add_sum_filter_not]
  have hpow_le :
      (∑ v ∈ powerfulPlaces γ_m \ S, localLogVal v Φ_m) ≤
        ∑ v ∈ powerfulPlaces γ_m \ S, localLogVal v γ_m := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hγ_fac, localLogVal_mul hΦ_ne hδ_ne v]
    linarith [localLogVal_nonneg v δ_m]
  have hw_m_le : (∑ v ∈ powerfulPlaces γ_m \ S, localLogVal v γ_m) ≤ ε * (m : ℝ) * h0 + A := by
    simpa only [γ_m, h0] using (hbounds hm).2
  have hm_le_sig : (m : ℝ) ≤ (sigmaOne m : ℝ) := by exact_mod_cast self_le_sigmaOne hm
  have hh0_nn : 0 ≤ h0 := Height.zero_le_logHeight₁ ((α : L) / (β : L))
  have hεm_le : ε * (m : ℝ) * h0 ≤ ε * (sigmaOne m : ℝ) * h0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le_sig hε.le) hh0_nn
  linarith

end HomogeneousCyclotomicMass

end TruthMines.NumberFieldLucasNonWieferich
