module

public import TruthMines.Topology.ContinuousExtensions.Statement
import TruthMines.Topology.ContinuousExtensions.Proof.Extension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proof of Dugundji's Infinite-Dimensional Unit Sphere Retraction and Contractibility Theorem

Proves `infinite_dim_sphere_retraction_and_contractibility_proof` (Dugundji 1951, Theorems 6.2 &
6.3, Corollary 6.4) for an arbitrary (not necessarily complete) infinite-dimensional real normed
space `E`:
1. Constructs a Riesz sequence `e : ℕ → E` of unit vectors with distance at least `3 / 4` from the
   span of earlier terms (`riesz_lemma_of_lt_one`, `Submodule.closed_of_finiteDimensional`).
2. Builds the piecewise-linear closed embedding `γ : [0, ∞) → closedBall 0 (1 / 2)` connecting
   `(1 / 2) • e n` to `(1 / 2) • e (n + 1)`.
3. Extends its continuous inverse `τ : range γ → [0, ∞)` to `τ_ext : closedBall 0 1 → [0, ∞)` via
   Dugundji's extension theorem (`dugundji_simultaneous_linear_extension_proof`).
4. Defines the fixed-point-free map `T x = γ (τ_ext x + 1)` into `closedBall 0 (1 / 2)`.
5. Projects radially from `T x` through `x` to obtain a continuous retraction
   `r : closedBall 0 1 → sphere 0 1`, and contracts `sphere 0 1` via `r ((1 - s) • x)`.
-/

set_option autoImplicit false

open scoped Topology unitInterval

namespace TruthMines.Topology.ContinuousExtensions.Proof

universe u

private lemma exists_riesz_next {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {n : ℕ} (prev : Fin n → E) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ y ∈ Submodule.span ℝ (Set.range prev), (3 / 4 : ℝ) ≤ ‖x - y‖ := by
  classical
  let F : Subspace ℝ E := Submodule.span ℝ (Set.range prev)
  have hF_fg : F.FG := ⟨Finset.univ.image prev, by simp [F]⟩
  have hF_fin : FiniteDimensional ℝ F := .of_fg hF_fg
  have hF_closed : IsClosed (F : Set E) := Submodule.closed_of_finiteDimensional F
  have hF_ne : ∃ x : E, x ∉ F := by
    by_contra hall
    push Not at hall
    have htop : (⊤ : Submodule ℝ E) = F := by
      ext x
      simp [hall x]
    rw [← htop] at hF_fg
    exact hinf (.of_fg_top hF_fg)
  obtain ⟨x, -, hx_norm, hx_dist⟩ :=
    riesz_lemma_of_lt_one hF_closed hF_ne (by norm_num : (3 / 4 : ℝ) < 1)
  exact ⟨x, hx_norm, hx_dist⟩

private noncomputable def rieszSeq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) : ℕ → E
  | n => (exists_riesz_next hinf (fun k : Fin n => rieszSeq hinf k.1)).choose

private lemma rieszSeq_norm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) (n : ℕ) :
    ‖rieszSeq hinf n‖ = 1 := by
  rw [rieszSeq]
  exact (exists_riesz_next hinf (fun k : Fin n => rieszSeq hinf k.1)).choose_spec.1

private lemma rieszSeq_dist {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) (n : ℕ) :
    ∀ y ∈ Submodule.span ℝ (Set.range (fun k : Fin n => rieszSeq hinf k.1)),
      (3 / 4 : ℝ) ≤ ‖rieszSeq hinf n - y‖ := by
  rw [rieszSeq]
  exact (exists_riesz_next hinf (fun k : Fin n => rieszSeq hinf k.1)).choose_spec.2

private lemma rieszSeq_mem_span {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {m n : ℕ} (hmn : m < n) :
    rieszSeq hinf m ∈ Submodule.span ℝ (Set.range (fun k : Fin n => rieszSeq hinf k.1)) :=
  Submodule.subset_span ⟨⟨m, hmn⟩, rfl⟩

private noncomputable def rayMap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℕ → E) (t : ℝ) : E :=
  let s := max t 0
  let n := Nat.floor s
  let u := s - (n : ℝ)
  (1 / 2 : ℝ) • ((1 - u) • e n + u • e (n + 1))

private lemma rayMap_eq_of_Icc {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℕ → E) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (n : ℝ) (n + 1 : ℝ)) :
    rayMap e t = (1 / 2 : ℝ) • ((1 - (t - (n : ℝ))) • e n + (t - (n : ℝ)) • e (n + 1)) := by
  have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg n) ht.1
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have hfl : Nat.floor t = n := (Nat.floor_eq_iff ht0).mpr ⟨ht.1, hlt⟩
    simp only [rayMap, max_eq_left ht0, hfl]
  · have hfl : Nat.floor ((n : ℝ) + 1) = n + 1 := by
      have : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [this, Nat.floor_natCast]
    have h0 : 0 ≤ (n : ℝ) + 1 := by positivity
    simp only [rayMap, max_eq_left h0, hfl, Nat.cast_add, Nat.cast_one]
    simp

private lemma rayMap_eq_of_Iic {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℕ → E) {t : ℝ} (ht : t ≤ 0) :
    rayMap e t = (1 / 2 : ℝ) • e 0 := by
  simp [rayMap, max_eq_right ht]

private lemma continuous_rayMap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℕ → E) : Continuous (rayMap e) := by
  have hIcc : ∀ n : ℕ, ContinuousOn (rayMap e) (Set.Icc (n : ℝ) (n + 1 : ℝ)) := by
    intro n
    have hlin : Continuous (fun t : ℝ =>
        (1 / 2 : ℝ) • ((1 - (t - (n : ℝ))) • e n + (t - (n : ℝ)) • e (n + 1))) := by
      fun_prop
    exact hlin.continuousOn.congr (fun t ht => rayMap_eq_of_Icc e n ht)
  have hIic : ContinuousOn (rayMap e) (Set.Iic (0 : ℝ)) :=
    continuousOn_const.congr (fun t ht => rayMap_eq_of_Iic e ht)
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with hlt | rfl | hgt
  · exact hIic.continuousAt (Iic_mem_nhds hlt)
  · have h1 : Filter.Tendsto (rayMap e) (𝓝[Set.Iic (0 : ℝ)] 0) (𝓝 (rayMap e 0)) :=
      hIic.continuousWithinAt (Set.mem_Iic.mpr le_rfl)
    have h2 : Filter.Tendsto (rayMap e) (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 (rayMap e 0)) := by
      have h0 : ContinuousOn (rayMap e) (Set.Icc (0 : ℝ) 1) := by
        simpa using hIcc 0
      exact h0.continuousWithinAt ⟨le_rfl, zero_le_one⟩
    have h12 : Filter.Tendsto (rayMap e) (𝓝[Set.Iic (0 : ℝ) ∪ Set.Icc (0 : ℝ) 1] 0)
        (𝓝 (rayMap e 0)) := by
      rw [nhdsWithin_union]
      exact h1.sup h2
    have hmem : Set.Iic (0 : ℝ) ∪ Set.Icc (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := by
      refine Filter.mem_of_superset (Iio_mem_nhds zero_lt_one) fun x hx => ?_
      by_cases hx0 : x ≤ 0
      · exact Or.inl hx0
      · exact Or.inr ⟨le_of_not_ge hx0, le_of_lt hx⟩
    rwa [ContinuousAt, ← nhdsWithin_eq_nhds.mpr hmem]
  · let k := Nat.floor t₀
    have hk_le : (k : ℝ) ≤ t₀ := Nat.floor_le (le_of_lt hgt)
    have hk_lt : t₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one t₀
    rcases lt_or_eq_of_le hk_le with hlt | heq
    · exact (hIcc k).continuousAt (Icc_mem_nhds hlt hk_lt)
    · have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk0', Nat.cast_zero] at heq
        linarith
      let m := k - 1
      have hm_add : (m : ℝ) + 1 = (k : ℝ) := by
        have : m + 1 = k := Nat.sub_add_cancel hk_pos
        exact_mod_cast this
      have h1 : Filter.Tendsto (rayMap e) (𝓝[Set.Icc (m : ℝ) (m + 1 : ℝ)] t₀)
          (𝓝 (rayMap e t₀)) :=
        (hIcc m).continuousWithinAt ⟨by linarith, by linarith⟩
      have h2 : Filter.Tendsto (rayMap e) (𝓝[Set.Icc (k : ℝ) (k + 1 : ℝ)] t₀)
          (𝓝 (rayMap e t₀)) :=
        (hIcc k).continuousWithinAt ⟨by linarith, by linarith⟩
      have h12 : Filter.Tendsto (rayMap e)
          (𝓝[Set.Icc (m : ℝ) (m + 1 : ℝ) ∪ Set.Icc (k : ℝ) (k + 1 : ℝ)] t₀)
          (𝓝 (rayMap e t₀)) := by
        rw [nhdsWithin_union]
        exact h1.sup h2
      have hmem : Set.Icc (m : ℝ) (m + 1 : ℝ) ∪ Set.Icc (k : ℝ) (k + 1 : ℝ) ∈ 𝓝 t₀ := by
        refine Filter.mem_of_superset (Ioo_mem_nhds (by linarith : (m : ℝ) < t₀) hk_lt) fun x hx => ?_
        by_cases hxk : x ≤ (k : ℝ)
        · exact Or.inl ⟨le_of_lt hx.1, by linarith⟩
        · exact Or.inr ⟨le_of_not_ge hxk, le_of_lt hx.2⟩
      rwa [ContinuousAt, ← nhdsWithin_eq_nhds.mpr hmem]

private lemma norm_rayMap_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) (t : ℝ) :
    ‖rayMap (rieszSeq hinf) t‖ ≤ 1 / 2 := by
  let s := max t 0
  have hs0 : 0 ≤ s := le_max_right t 0
  let n := Nat.floor s
  let u := s - (n : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le hs0)
  have hu1 : u ≤ 1 := by linarith [Nat.lt_floor_add_one s]
  change ‖(1 / 2 : ℝ) • ((1 - u) • rieszSeq hinf n + u • rieszSeq hinf (n + 1))‖ ≤ 1 / 2
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have htri : ‖(1 - u) • rieszSeq hinf n + u • rieszSeq hinf (n + 1)‖ ≤ 1 := by
    calc ‖(1 - u) • rieszSeq hinf n + u • rieszSeq hinf (n + 1)‖
        ≤ ‖(1 - u) • rieszSeq hinf n‖ + ‖u • rieszSeq hinf (n + 1)‖ := norm_add_le _ _
      _ = (1 - u) * ‖rieszSeq hinf n‖ + u * ‖rieszSeq hinf (n + 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hu0]
      _ = 1 := by rw [rieszSeq_norm, rieszSeq_norm]; ring
  linarith

private lemma rayMap_mem_span {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hsn : Nat.floor s + 2 ≤ n) :
    rayMap (rieszSeq hinf) s ∈
      Submodule.span ℝ (Set.range (fun k : Fin n => rieszSeq hinf k.1)) := by
  let m := Nat.floor s
  let u := s - (m : ℝ)
  have hEq : rayMap (rieszSeq hinf) s =
      (1 / 2 : ℝ) • ((1 - u) • rieszSeq hinf m + u • rieszSeq hinf (m + 1)) := by
    simp only [rayMap, max_eq_left hs, m, u]
  rw [hEq]
  have hm_lt : m < n := by omega
  have hm1_lt : m + 1 < n := by omega
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
  · exact Submodule.smul_mem _ _ (rieszSeq_mem_span hinf hm_lt)
  · exact Submodule.smul_mem _ _ (rieszSeq_mem_span hinf hm1_lt)

private lemma dist_rayMap_ge {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsep : Nat.floor s + 2 ≤ Nat.floor t) :
    (1 / 12 : ℝ) ≤ ‖rayMap (rieszSeq hinf) t - rayMap (rieszSeq hinf) s‖ := by
  let e := rieszSeq hinf
  let n := Nat.floor t
  let u := t - (n : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le ht)
  have hu1 : u ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  have hγt : rayMap e t = (1 / 2 : ℝ) • ((1 - u) • e n + u • e (n + 1)) := by
    simp only [rayMap, max_eq_left ht, n, u]
  have hγs_Fn : rayMap e s ∈ Submodule.span ℝ (Set.range (fun k : Fin n => e k.1)) :=
    rayMap_mem_span hinf hs hsep
  by_cases hu : (1 / 3 : ℝ) ≤ u
  · have hu_pos : 0 < u := by linarith
    have hγs_Fn1 : rayMap e s ∈ Submodule.span ℝ (Set.range (fun k : Fin (n + 1) => e k.1)) :=
      rayMap_mem_span hinf hs (by omega)
    let y : E := (2 / u) • rayMap e s - ((1 - u) / u) • e n
    have hy_mem : y ∈ Submodule.span ℝ (Set.range (fun k : Fin (n + 1) => e k.1)) :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hγs_Fn1)
        (Submodule.smul_mem _ _ (rieszSeq_mem_span hinf (Nat.lt_succ_self n)))
    have hdiff : rayMap e t - rayMap e s = (u / 2) • (e (n + 1) - y) := by
      rw [hγt]
      have h1 : (u / 2) * (2 / u) = 1 := by field_simp
      have h2 : (u / 2) * ((1 - u) / u) = (1 / 2) * (1 - u) := by field_simp
      simp only [y, smul_sub, smul_add, smul_smul, h1, h2, one_smul]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hd := rieszSeq_dist hinf (n + 1) y hy_mem
    nlinarith
  · push Not at hu
    have h1u_pos : 0 < 1 - u := by linarith
    let y : E := (2 / (1 - u)) • rayMap e s
    have hy_mem : y ∈ Submodule.span ℝ (Set.range (fun k : Fin n => e k.1)) :=
      Submodule.smul_mem _ _ hγs_Fn
    have hmain : (1 / 2 : ℝ) • ((1 - u) • e n) - rayMap e s = ((1 - u) / 2) • (e n - y) := by
      have h1 : ((1 - u) / 2) * (2 / (1 - u)) = 1 := by field_simp
      simp only [y, smul_sub, smul_smul, h1, one_smul]
      module
    have hlow : (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • ((1 - u) • e n) - rayMap e s‖ := by
      rw [hmain, norm_smul, Real.norm_of_nonneg (by linarith)]
      have hd := rieszSeq_dist hinf n y hy_mem
      nlinarith
    have hsmall : ‖(1 / 2 : ℝ) • (u • e (n + 1))‖ ≤ 1 / 6 := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg hu0, rieszSeq_norm]
      linarith
    have hdecomp : rayMap e t - rayMap e s =
        ((1 / 2 : ℝ) • ((1 - u) • e n) - rayMap e s) + (1 / 2 : ℝ) • (u • e (n + 1)) := by
      rw [hγt, smul_add]
      abel
    have htri : ‖(1 / 2 : ℝ) • ((1 - u) • e n) - rayMap e s‖ -
        ‖(1 / 2 : ℝ) • (u • e (n + 1))‖ ≤ ‖rayMap e t - rayMap e s‖ := by
      have := norm_sub_le (rayMap e t - rayMap e s) ((1 / 2 : ℝ) • (u • e (n + 1)))
      have hsub : rayMap e t - rayMap e s - (1 / 2 : ℝ) • (u • e (n + 1)) =
          (1 / 2 : ℝ) • ((1 - u) • e n) - rayMap e s := by
        rw [hdecomp]; abel
      rw [hsub] at this
      linarith
    linarith

private lemma rayMap_injOn {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) :
    Set.InjOn (rayMap (rieszSeq hinf)) (Set.Ici (0 : ℝ)) := by
  let e := rieszSeq hinf
  intro s hs t ht heq
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs heq.symm (le_of_not_ge hst)).symm
  let m := Nat.floor s
  let n := Nat.floor t
  have hmn : m ≤ n := Nat.floor_mono hst
  have hne2 : ¬ m + 2 ≤ n := by
    intro hsep
    have hd := dist_rayMap_ge hinf hs ht hsep
    rw [heq, sub_self, norm_zero] at hd
    norm_num at hd
  have hcases : n = m ∨ n = m + 1 := by omega
  let u := s - (m : ℝ)
  let v := t - (n : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le hs)
  have hu1 : u < 1 := by linarith [Nat.lt_floor_add_one s]
  have hv0 : 0 ≤ v := sub_nonneg.mpr (Nat.floor_le ht)
  have hv1 : v < 1 := by linarith [Nat.lt_floor_add_one t]
  have hγs : rayMap e s = (1 / 2 : ℝ) • ((1 - u) • e m + u • e (m + 1)) := by
    simp only [rayMap, max_eq_left hs, m, u]
  have hγt : rayMap e t = (1 / 2 : ℝ) • ((1 - v) • e n + v • e (n + 1)) := by
    simp only [rayMap, max_eq_left ht, n, v]
  rw [hγs, hγt] at heq
  have heq' : (1 - u) • e m + u • e (m + 1) = (1 - v) • e n + v • e (n + 1) :=
    smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0) heq
  rcases hcases with hnm | hnm
  · rw [hnm] at heq'
    have hcomb : (u - v) • (e (m + 1) - e m) = 0 := by
      have : (1 - u) • e m + u • e (m + 1) - ((1 - v) • e m + v • e (m + 1)) = 0 :=
        sub_eq_zero.mpr heq'
      rw [← this]
      module
    have hdiff_ne : e (m + 1) - e m ≠ 0 := by
      intro h0
      have hd := rieszSeq_dist hinf (m + 1) (e m) (rieszSeq_mem_span hinf (Nat.lt_succ_self m))
      rw [h0, norm_zero] at hd
      norm_num at hd
    have huv : u - v = 0 := (smul_eq_zero.mp hcomb).resolve_right hdiff_ne
    have : u = v := sub_eq_zero.mp huv
    have hmn_cast : (n : ℝ) = (m : ℝ) := by exact_mod_cast hnm
    linarith
  · rw [hnm] at heq'
    by_cases hv : v = 0
    · rw [hv, sub_zero, one_smul, zero_smul, add_zero] at heq'
      have hcomb : (1 - u) • (e (m + 1) - e m) = 0 := by
        have : e (m + 1) - ((1 - u) • e m + u • e (m + 1)) = 0 :=
          sub_eq_zero.mpr heq'.symm
        rw [← this]
        module
      have hdiff_ne : e (m + 1) - e m ≠ 0 := by
        intro h0
        have hd := rieszSeq_dist hinf (m + 1) (e m) (rieszSeq_mem_span hinf (Nat.lt_succ_self m))
        rw [h0, norm_zero] at hd
        norm_num at hd
      have : 1 - u = 0 := (smul_eq_zero.mp hcomb).resolve_right hdiff_ne
      linarith
    · exfalso
      let y : E := ((1 - u) / v) • e m + ((u - (1 - v)) / v) • e (m + 1)
      have hy_mem : y ∈ Submodule.span ℝ (Set.range (fun k : Fin (m + 2) => e k.1)) :=
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (rieszSeq_mem_span hinf (by omega)))
          (Submodule.smul_mem _ _ (rieszSeq_mem_span hinf (by omega)))
      have he_eq : e (m + 2) = y := by
        have h1 : v • e (m + 2) = (1 - u) • e m + (u - (1 - v)) • e (m + 1) := by
          have : (1 - u) • e m + u • e (m + 1) - (1 - v) • e (m + 1) = v • e (m + 2) := by
            rw [heq']; abel
          rw [← this]
          module
        have h2 : v⁻¹ • (v • e (m + 2)) = v⁻¹ • ((1 - u) • e m + (u - (1 - v)) • e (m + 1)) :=
          congrArg (v⁻¹ • ·) h1
        rw [inv_smul_smul₀ hv] at h2
        rw [h2]
        simp only [y, smul_add, smul_smul, div_eq_inv_mul]
      have hd : (3 / 4 : ℝ) ≤ ‖e (m + 2) - y‖ := rieszSeq_dist hinf (m + 2) y hy_mem
      rw [he_eq, sub_self, norm_zero] at hd
      norm_num at hd

private lemma isClosed_rayRange {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) :
    IsClosed (rayMap (rieszSeq hinf) '' Set.Ici (0 : ℝ)) := by
  let e := rieszSeq hinf
  rw [← isSeqClosed_iff_isClosed]
  intro x y hx hxy
  choose t ht0 htx using hx
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hxy (1 / 24 : ℝ) (by norm_num)
  have hbd : ∀ k ≥ N, t k ∈ Set.Icc (0 : ℝ) ((Nat.floor (t N) + 2 : ℕ) : ℝ) := by
    intro k hk
    refine ⟨ht0 k, ?_⟩
    by_contra hgt
    push Not at hgt
    have hsep : Nat.floor (t N) + 2 ≤ Nat.floor (t k) := by
      have hle : ((Nat.floor (t N) + 2 : ℕ) : ℝ) ≤ t k := le_of_lt hgt
      exact (Nat.le_floor_iff (ht0 k)).mpr hle
    have hd := dist_rayMap_ge hinf (ht0 N) (ht0 k) hsep
    have h1 := hN k hk
    have h2 := hN N le_rfl
    have htri : dist (x k) (x N) < 1 / 12 := by
      calc dist (x k) (x N) ≤ dist (x k) y + dist y (x N) := dist_triangle _ _ _
        _ = dist (x k) y + dist (x N) y := by rw [dist_comm y]
        _ < 1 / 24 + 1 / 24 := add_lt_add h1 h2
        _ = 1 / 12 := by norm_num
    rw [← htx k, ← htx N, dist_eq_norm] at htri
    linarith
  have hmem_shift : ∀ k, t (k + N) ∈ Set.Icc (0 : ℝ) ((Nat.floor (t N) + 2 : ℕ) : ℝ) :=
    fun k => hbd (k + N) (Nat.le_add_left N k)
  obtain ⟨t₀, ht₀_mem, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hmem_shift
  have hγ_tend : Filter.Tendsto (fun j => rayMap e (t (φ j + N))) Filter.atTop (𝓝 (rayMap e t₀)) :=
    ((continuous_rayMap e).tendsto t₀).comp hφ_tend
  have hx_sub : Filter.Tendsto (fun j => x (φ j + N)) Filter.atTop (𝓝 y) := by
    have hshift : Filter.Tendsto (fun j => φ j + N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun j hj => by
        have hle : j ≤ φ j := hφ_mono.id_le j
        omega⟩
    exact hxy.comp hshift
  have hEq : rayMap e t₀ = y := by
    have hγ_eq : (fun j => rayMap e (t (φ j + N))) = (fun j => x (φ j + N)) := by
      funext j; exact htx (φ j + N)
    rw [hγ_eq] at hγ_tend
    exact tendsto_nhds_unique hγ_tend hx_sub
  exact ⟨t₀, ht₀_mem.1, hEq⟩

private lemma exists_fixed_point_free_half_ball {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ T : C(Metric.closedBall (0 : E) 1, Metric.closedBall (0 : E) 1),
      (∀ x, ‖(T x).1‖ ≤ 1 / 2) ∧ (∀ x, T x ≠ x) := by
  let e := rieszSeq hinf
  let B := Metric.closedBall (0 : E) 1
  let C : Set E := rayMap e '' Set.Ici (0 : ℝ)
  let A : Set B := Subtype.val ⁻¹' C
  have hA_closed : IsClosed A := (isClosed_rayRange hinf).preimage continuous_subtype_val
  have h0_mem_B : rayMap e 0 ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_rayMap_le hinf 0]
  have hA_ne : A.Nonempty := ⟨⟨rayMap e 0, h0_mem_B⟩, ⟨0, le_rfl, rfl⟩⟩
  let τ : A → ℝ := fun a => a.2.choose
  have hτ_nonneg : ∀ a : A, 0 ≤ τ a := fun a => a.2.choose_spec.1
  have hτ_ray : ∀ a : A, rayMap e (τ a) = a.1.1 := fun a => a.2.choose_spec.2
  have hτ_cont : Continuous τ := by
    rw [continuous_iff_seqContinuous]
    intro x y hxy
    by_contra hnot
    rw [Filter.tendsto_iff_forall_eventually_mem] at hnot
    push Not at hnot
    obtain ⟨W, hW_nhds, hfreq⟩ := hnot
    have hxy_val : Filter.Tendsto (fun k => (x k).1.1) Filter.atTop (𝓝 y.1.1) :=
      (continuous_subtype_val.comp continuous_subtype_val).tendsto y |>.comp hxy
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hxy_val (1 / 12 : ℝ) (by norm_num)
    have hfreq' : ∃ᶠ k in Filter.atTop, K ≤ k ∧ τ (x k) ∉ W :=
      hfreq.and_eventually (Filter.eventually_ge_atTop K) |>.mono fun _ h => ⟨h.2, h.1⟩
    obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq'
    have hbd : ∀ j, τ (x (φ j)) ∈ Set.Icc (0 : ℝ) ((Nat.floor (τ y) + 2 : ℕ) : ℝ) := by
      intro j
      refine ⟨hτ_nonneg (x (φ j)), ?_⟩
      by_contra hgt
      push Not at hgt
      have hsep : Nat.floor (τ y) + 2 ≤ Nat.floor (τ (x (φ j))) :=
        (Nat.le_floor_iff (hτ_nonneg (x (φ j)))).mpr (le_of_lt hgt)
      have hd := dist_rayMap_ge hinf (hτ_nonneg y) (hτ_nonneg (x (φ j))) hsep
      rw [hτ_ray (x (φ j)), hτ_ray y] at hd
      have hlt := hK (φ j) (hφ_prop j).1
      rw [dist_eq_norm] at hlt
      linarith
    obtain ⟨t₀, ht₀_mem, ψ, hψ_mono, hψ_tend⟩ := isCompact_Icc.tendsto_subseq hbd
    have hγ_tend : Filter.Tendsto (fun j => rayMap e (τ (x (φ (ψ j)))))
        Filter.atTop (𝓝 (rayMap e t₀)) :=
      ((continuous_rayMap e).tendsto t₀).comp hψ_tend
    have hx_sub : Filter.Tendsto (fun j => (x (φ (ψ j))).1.1) Filter.atTop (𝓝 y.1.1) :=
      hxy_val.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hEq : rayMap e t₀ = rayMap e (τ y) := by
      have h1 : (fun j => rayMap e (τ (x (φ (ψ j))))) = (fun j => (x (φ (ψ j))).1.1) := by
        funext j; exact hτ_ray (x (φ (ψ j)))
      rw [h1] at hγ_tend
      rw [hτ_ray y]
      exact tendsto_nhds_unique hγ_tend hx_sub
    have ht₀_eq : t₀ = τ y := rayMap_injOn hinf ht₀_mem.1 (hτ_nonneg y) hEq
    rw [ht₀_eq] at hψ_tend
    obtain ⟨j, hj⟩ := (hψ_tend.eventually hW_nhds).exists
    exact (hφ_prop (ψ j)).2 hj
  obtain ⟨Φ, hΦ_ext, hΦ_hull⟩ :=
    dugundji_simultaneous_linear_extension_proof (X := B) (E := ℝ) hA_closed hA_ne
  let τ_ext : C(B, ℝ) := Φ ⟨τ, hτ_cont⟩
  have hτ_ext_nonneg : ∀ x : B, 0 ≤ τ_ext x := by
    intro x
    have hsub : Set.range (⟨τ, hτ_cont⟩ : C(A, ℝ)) ⊆ Set.Ici (0 : ℝ) := by
      rintro r ⟨a, rfl⟩
      exact hτ_nonneg a
    exact convexHull_min hsub (convex_Ici (0 : ℝ)) (hΦ_hull ⟨τ, hτ_cont⟩ ⟨x, rfl⟩)
  let T : C(B, B) :=
    ⟨fun x => ⟨rayMap e (τ_ext x + 1), by
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith [norm_rayMap_le hinf (τ_ext x + 1)]⟩,
      by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_rayMap e).comp (τ_ext.continuous.add continuous_const)⟩
  refine ⟨T, fun x => norm_rayMap_le hinf (τ_ext x + 1), ?_⟩
  intro x hTx
  have hx_val : rayMap e (τ_ext x + 1) = x.1 := congrArg Subtype.val hTx
  have hτ1_nonneg : (0 : ℝ) ≤ τ_ext x + 1 := by linarith [hτ_ext_nonneg x]
  have hxA : x ∈ A := ⟨τ_ext x + 1, hτ1_nonneg, hx_val⟩
  have h1 : τ_ext x = τ ⟨x, hxA⟩ := hΦ_ext ⟨τ, hτ_cont⟩ ⟨x, hxA⟩
  have h2 : rayMap e (τ ⟨x, hxA⟩) = rayMap e (τ_ext x + 1) := by
    rw [hτ_ray ⟨x, hxA⟩, hx_val]
  have h3 : τ ⟨x, hxA⟩ = τ_ext x + 1 :=
    rayMap_injOn hinf (hτ_nonneg ⟨x, hxA⟩) hτ1_nonneg h2
  linarith

private lemma rayVal_strict_above_one {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (hu : ‖u‖ ≤ 1 / 2) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hge : 1 ≤ ‖u + s • v‖) :
    1 < ‖u + t • v‖ := by
  have ht : 0 < t := lt_trans hs hst
  have hθ0 : 0 < s / t := div_pos hs ht
  have hθ1 : s / t < 1 := (div_lt_one ht).mpr hst
  have hcomb : u + s • v = (1 - s / t) • u + (s / t) • (u + t • v) := by
    have hmul : (s / t) * t = s := div_mul_cancel₀ s (ne_of_gt ht)
    rw [smul_add, smul_smul, hmul]
    module
  have htri : ‖u + s • v‖ ≤ (1 - s / t) * ‖u‖ + (s / t) * ‖u + t • v‖ := by
    rw [hcomb]
    calc ‖(1 - s / t) • u + (s / t) • (u + t • v)‖
        ≤ ‖(1 - s / t) • u‖ + ‖(s / t) • (u + t • v)‖ := norm_add_le _ _
      _ = (1 - s / t) * ‖u‖ + (s / t) * ‖u + t • v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (le_of_lt hθ0)]
  nlinarith

public theorem infinite_dim_sphere_retraction_and_contractibility_proof :
    Claim.infinite_dim_sphere_retraction_and_contractibility := by
  intro E _ _ hinf
  obtain ⟨T, hT_norm, hT_fpf⟩ := exists_fixed_point_free_half_ball hinf
  let B := Metric.closedBall (0 : E) 1
  let S := Metric.sphere (0 : E) 1
  let rayVal : B → ℝ → ℝ := fun x t => ‖(T x).1 + t • (x.1 - (T x).1)‖
  have hrayVal_cont : Continuous (fun p : B × ℝ => rayVal p.1 p.2) := by
    change Continuous (fun p : B × ℝ => ‖(T p.1).1 + p.2 • (p.1.1 - (T p.1).1)‖)
    fun_prop
  have hex_uniq : ∀ x : B, ∃! t : ℝ, 1 ≤ t ∧ rayVal x t = 1 := by
    intro x
    have hv_ne : x.1 - (T x).1 ≠ 0 := by
      intro h0
      exact hT_fpf x (Subtype.ext (sub_eq_zero.mp h0).symm)
    have hv_pos : 0 < ‖x.1 - (T x).1‖ := norm_pos_iff.mpr hv_ne
    let t_hi : ℝ := 1 + 2 / ‖x.1 - (T x).1‖
    have ht_hi_ge : 1 ≤ t_hi := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hv_pos]
    have h1_le : rayVal x 1 ≤ 1 := by
      have : (T x).1 + (1 : ℝ) • (x.1 - (T x).1) = x.1 := by simp
      simp only [rayVal, this]
      have hxB := x.2
      rwa [Metric.mem_closedBall, dist_zero_right] at hxB
    have hhi_ge : 1 ≤ rayVal x t_hi := by
      have hsub : ‖t_hi • (x.1 - (T x).1)‖ - ‖(T x).1‖ ≤ rayVal x t_hi := by
        have := norm_sub_le ((T x).1 + t_hi • (x.1 - (T x).1)) (T x).1
        rw [add_sub_cancel_left] at this
        linarith
      have hnorm : ‖t_hi • (x.1 - (T x).1)‖ = t_hi * ‖x.1 - (T x).1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      have hmul : t_hi * ‖x.1 - (T x).1‖ = ‖x.1 - (T x).1‖ + 2 := by
        simp only [t_hi]
        field_simp
      linarith [hT_norm x]
    have hcont_t : ContinuousOn (rayVal x) (Set.Icc 1 t_hi) :=
      (hrayVal_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc ht_hi_ge hcont_t ⟨h1_le, hhi_ge⟩
    refine ⟨t, ⟨ht_Icc.1, ht_eq⟩, ?_⟩
    intro t' ⟨ht'_ge, ht'_eq⟩
    rcases lt_trichotomy t' t with hlt | rfl | hgt
    · exfalso
      have := rayVal_strict_above_one (hT_norm x) (by linarith) hlt (le_of_eq ht'_eq.symm)
      linarith
    · rfl
    · exfalso
      have := rayVal_strict_above_one (hT_norm x) (by linarith [ht_Icc.1]) hgt (le_of_eq ht_eq.symm)
      linarith
  let tParam : B → ℝ := fun x => (hex_uniq x).choose
  have htParam_ge : ∀ x : B, 1 ≤ tParam x := fun x => (hex_uniq x).choose_spec.1.1
  have htParam_eq : ∀ x : B, rayVal x (tParam x) = 1 := fun x => (hex_uniq x).choose_spec.1.2
  have htParam_uniq : ∀ (x : B) (t : ℝ), 1 ≤ t → rayVal x t = 1 → t = tParam x :=
    fun x t ht1 hteq => (hex_uniq x).choose_spec.2 t ⟨ht1, hteq⟩
  have htParam_cont : Continuous tParam := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hgt : 1 < rayVal x₀ (tParam x₀ + ε) :=
      rayVal_strict_above_one (hT_norm x₀) (by linarith [htParam_ge x₀]) (by linarith)
        (le_of_eq (htParam_eq x₀).symm)
    have hopen_hi : {x : B | 1 < rayVal x (tParam x₀ + ε)} ∈ 𝓝 x₀ :=
      (isOpen_lt continuous_const
        (hrayVal_cont.comp (continuous_id.prodMk continuous_const))).mem_nhds hgt
    have hopen_lo : {x : B | tParam x₀ - ε < tParam x} ∈ 𝓝 x₀ := by
      by_cases h1 : tParam x₀ = 1
      · refine Filter.mem_of_superset Filter.univ_mem fun x _ => ?_
        show tParam x₀ - ε < tParam x
        linarith [htParam_ge x]
      · have hgt1 : 1 < tParam x₀ := lt_of_le_of_ne (htParam_ge x₀) (Ne.symm h1)
        let t_lo := max 1 (tParam x₀ - ε / 2)
        have ht_lo_lt : t_lo < tParam x₀ := max_lt hgt1 (by linarith)
        have ht_lo_pos : 0 < t_lo := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hlt : rayVal x₀ t_lo < 1 := by
          by_contra hge
          push Not at hge
          have := rayVal_strict_above_one (hT_norm x₀) ht_lo_pos ht_lo_lt hge
          linarith [htParam_eq x₀]
        have hnhds : {x : B | rayVal x t_lo < 1} ∈ 𝓝 x₀ :=
          (isOpen_lt (hrayVal_cont.comp (continuous_id.prodMk continuous_const))
            continuous_const).mem_nhds hlt
        refine Filter.mem_of_superset hnhds fun x hx => ?_
        have hx' : rayVal x t_lo < 1 := hx
        have htx_gt : t_lo < tParam x := by
          by_contra hle
          push Not at hle
          rcases lt_or_eq_of_le hle with hlt' | heq'
          · have := rayVal_strict_above_one (hT_norm x) (by linarith [htParam_ge x]) hlt'
              (le_of_eq (htParam_eq x).symm)
            linarith
          · rw [← heq', htParam_eq x] at hx'
            linarith
        show tParam x₀ - ε < tParam x
        have : tParam x₀ - ε / 2 ≤ t_lo := le_max_right _ _
        linarith
    have hboth : {x : B | 1 < rayVal x (tParam x₀ + ε)} ∩
        {x : B | tParam x₀ - ε < tParam x} ∈ 𝓝 x₀ :=
      Filter.inter_mem hopen_hi hopen_lo
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hboth
    refine ⟨δ, hδ_pos, fun x hx => ?_⟩
    have ⟨hhi_raw, hlo_raw⟩ := hδ hx
    have hhi : 1 < rayVal x (tParam x₀ + ε) := hhi_raw
    have hlo : tParam x₀ - ε < tParam x := hlo_raw
    have htx_lt : tParam x < tParam x₀ + ε := by
      by_contra hge
      push Not at hge
      rcases lt_or_eq_of_le hge with hlt' | heq'
      · have := rayVal_strict_above_one (hT_norm x) (by linarith [htParam_ge x₀]) hlt'
          (le_of_lt hhi)
        linarith [htParam_eq x]
      · rw [heq', htParam_eq x] at hhi
        linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  let rFun : B → S := fun x =>
    ⟨(T x).1 + tParam x • (x.1 - (T x).1), by
      rw [Metric.mem_sphere, dist_zero_right]
      exact htParam_eq x⟩
  have hr_cont : Continuous rFun :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp T.continuous).add
        (htParam_cont.smul (continuous_subtype_val.sub (continuous_subtype_val.comp T.continuous))))
      _
  let r : C(B, S) := ⟨rFun, hr_cont⟩
  have hr_retract : ∀ x : S, r ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = x := by
    intro x
    let xB : B := ⟨x.1, Metric.sphere_subset_closedBall x.2⟩
    have hray1 : rayVal xB 1 = 1 := by
      have : (T xB).1 + (1 : ℝ) • (xB.1 - (T xB).1) = x.1 := by simp [xB]
      simp only [rayVal, this]
      have hxS := x.2
      rwa [Metric.mem_sphere, dist_zero_right] at hxS
    have ht1 : tParam xB = 1 := (htParam_uniq xB 1 le_rfl hray1).symm
    apply Subtype.ext
    change (T xB).1 + tParam xB • (xB.1 - (T xB).1) = x.1
    rw [ht1, one_smul, add_sub_cancel]
  have hcontract : ContractibleSpace S := by
    rw [contractible_iff_id_nullhomotopic]
    let p0 : S := r ⟨0, by simp [B]⟩
    refine ⟨p0, ⟨{
      toFun := fun p => r ⟨(1 - (p.1 : ℝ)) • p.2.1, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2)]
        have hxS : ‖p.2.1‖ = 1 := by
          have := p.2.2
          rwa [Metric.mem_sphere, dist_zero_right] at this
        rw [hxS, mul_one]
        linarith [p.1.2.1]⟩
      continuous_toFun := by
        refine r.continuous.comp (Continuous.subtype_mk ?_ _)
        fun_prop
      map_zero_left := fun x => by
        show r _ = x
        convert hr_retract x using 1
        apply Subtype.ext
        simp
      map_one_left := fun x => by
        show r _ = p0
        congr 1
        apply Subtype.ext
        simp }⟩⟩
  exact ⟨⟨r, hr_retract⟩, hcontract, ⟨T, hT_fpf⟩⟩

end TruthMines.Topology.ContinuousExtensions.Proof
