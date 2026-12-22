import TruthMines.NeumannSlicing.Level
import TruthMines.NeumannSlicing.Lattice
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A Neumann counting bound by slicing

For every bounded measurable set in dimension `d ≥ 2` and every positive energy, the
variational Neumann count is at least `4 ω_{d-1} / ((d+1) ω_d)` times the Weyl term, where
`ω_d` is the volume of the unit ball. In the plane the fraction is `8/(3π) = 0.848…`, in
dimension three it is `3/4`. Kröger's bound (J. Funct. Anal. 106 (1992), 353–357) gives
`2/(d+2)`. For bounded open sets with discrete Neumann spectrum Pólya conjectured the
fraction one.
-/

open MeasureTheory Finset Module Filter Topology
open scoped Real ContDiff Pointwise

noncomputable section
namespace TruthMines.NeumannSlicing

open NeumannCount

/-- There are `k+1` smooth functions on `Ω` such that every nonzero combination has
positive mass and Dirichlet energy strictly below `Λ` times its mass. For an open set with
discrete Neumann spectrum this says that at least `k+1` eigenvalues, with multiplicity,
lie strictly below `Λ`. -/
def ManyBelow {d : ℕ} (Ω : Set (Space d)) (Λ : ℝ) (k : ℕ) : Prop :=
  ∃ f : Fin (k+1) → Space d → ℂ, (∀ i, ContDiff ℝ ∞ (f i)) ∧
    ∀ c : Fin (k+1) → ℂ, c ≠ 0 →
      let u := fun x => ∑ i, c i * f i x
      IntegrableOn (fun x => ‖u x‖^2) Ω ∧
      (∀ j : Fin d, IntegrableOn
        (fun x => ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) Ω) ∧
      0 < (∫ x in Ω, ‖u x‖^2) ∧
      (∫ x in Ω, ∑ j : Fin d, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) <
        Λ * ∫ x in Ω, ‖u x‖^2

variable {n k : ℕ}

private lemma energy_of_negative {ι : Type*} [Fintype ι] {Ω : Set (Space (n+1))} {M : Mesh}
    {N : ℝ} {m : ℕ} {q : ι → Fin n → ℝ} (hΩ : M.Covers N m Ω)
    (a : ℕ → EuclideanSpace ℂ ι) (hneg : (Mesh.form hΩ q a a).re < 0) :
    let u := M.trial q m a
    IntegrableOn (fun x => ‖u x‖^2) Ω ∧
      (∀ j : Fin (n+1), IntegrableOn
        (fun x => ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) Ω) ∧
      0 < (∫ x in Ω, ‖u x‖^2) ∧
      (∫ x in Ω, ∑ j : Fin (n+1), ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2) <
        1 * ∫ x in Ω, ‖u x‖^2 := by
  have c2 := (M.trial_smooth q m a).continuous
  have c3 (i : Fin n) := (M.trial_smooth q m fun l => diffCoef q i (a l)).continuous
  have i1 : IntegrableOn (fun x => ‖M.trialSlope q m a x‖^2) Ω :=
    Mesh.domain_integrable hΩ ((M.trialSlope_cont q m a).norm.pow 2)
  have i3 (i : Fin n) : IntegrableOn
      (fun x => ‖M.trial q m (fun l => diffCoef q i (a l)) x‖^2) Ω :=
    Mesh.domain_integrable hΩ ((c3 i).norm.pow 2)
  have he : ∫ x in Ω, ∑ j : Fin (n+1),
      ‖fderiv ℝ (M.trial q m a) x (EuclideanSpace.single j 1)‖^2 =
      (∫ x in Ω, ‖M.trialSlope q m a x‖^2) +
      ∑ i, ∫ x in Ω, ‖M.trial q m (fun l => diffCoef q i (a l)) x‖^2 := by
    simp_rw [Fin.sum_univ_succ, M.trial_fderiv_zero, M.trial_fderiv_succ]
    rw [integral_add i1 (integrable_finsetSum _ fun i _ => i3 i),
      integral_finsetSum _ fun i _ => i3 i]
  rw [Mesh.form_self] at hneg
  have hp : 0 ≤ ∫ x in Ω, ‖M.trialSlope q m a x‖^2 := integral_nonneg fun x => sq_nonneg _
  have hp' : 0 ≤ ∑ i, ∫ x in Ω, ‖M.trial q m (fun l => diffCoef q i (a l)) x‖^2 :=
    sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  refine ⟨Mesh.domain_integrable hΩ (c2.norm.pow 2), fun j => ?_,
    (add_nonneg hp hp').trans_lt (sub_neg.mp hneg), ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp_rw [M.trial_fderiv_zero]
      exact i1
    · simp_rw [M.trial_fderiv_succ]
      exact i3 i
  · rw [he, one_mul]
    exact sub_neg.mp hneg

theorem many_of_negative {ι : Type*} [Fintype ι] {Ω : Set (Space (n+1))} {M : Mesh}
    {N : ℝ} {m : ℕ} {q : ι → Fin n → ℝ} (hΩ : M.Covers N m Ω)
    {S : Submodule ℂ (ℕ → EuclideanSpace ℂ ι)}
    (hS : Negative (fun a => (Mesh.form hΩ q a a).re) S) (hk : k < finrank ℂ S) :
    ManyBelow Ω 1 k := by
  have := hS.1
  let b := finBasis ℂ S
  let e : Fin (k+1) → Fin (finrank ℂ S) := Fin.castLE hk
  refine ⟨fun i => M.trial q m (b (e i) : ℕ → EuclideanSpace ℂ ι),
    fun i => M.trial_smooth q m _, fun c hc => ?_⟩
  let s : S := ∑ i, c i • b (e i)
  have hs : s ≠ 0 := by
    intro h
    have hl := b.linearIndependent.comp e (Fin.castLE_injective hk)
    exact hc (funext (Fintype.linearIndependent_iff.mp hl c h))
  have hu : (fun x => ∑ i, c i * M.trial q m (b (e i) : ℕ → EuclideanSpace ℂ ι) x) =
      M.trial q m s.1 := by
    have h1 : s.1 = ∑ i, c i • (b (e i) : ℕ → EuclideanSpace ℂ ι) := by simp [s]
    rw [h1, map_sum]
    funext x
    simp
  have h := energy_of_negative hΩ s.1 (hS.2 s.1 s.2 fun h => hs (Subtype.ext h))
  rw [← hu] at h
  exact h

/-- Errors from the number of copies and from the mesh disappear in the limit. -/
theorem le_of_errors {A a r D m₀ : ℝ}
    (key : ∀ m J : ℕ, m₀ ≤ m → 0 < J → A ≤ a + r / J + D / m) : A ≤ a := by
  have hlim (m : ℕ) (hm : m₀ ≤ m) : A ≤ a + D / m := by
    have ht : Tendsto (fun J : ℕ => a + r / J + D / m) atTop (𝓝 (a + 0 + D / m)) :=
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).add tendsto_const_nhds
    rw [add_zero] at ht
    exact ge_of_tendsto ht (eventually_atTop.mpr ⟨1, fun J hJ => key m J hm hJ⟩)
  have ht : Tendsto (fun m : ℕ => a + D / m) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop m₀] with m hm
  exact hlim m hm

/-- A mesh with `m` cells for a set in a box of length `T`. -/
theorem exists_mesh {Ω : Set (Space (n+1))} {N o T : ℝ} (hT : 0 < T)
    (hbox : ∀ x ∈ Ω, (o < x 0 ∧ x 0 ≤ o + T) ∧
      ∀ i : Fin n, -(π * N) < x i.succ ∧ x i.succ ≤ π * N) {m : ℕ} (hm : (0:ℝ) < m) :
    ∃ M : Mesh, M.step = T / m ∧ (∫ t in (0:ℝ)..1, M.θ.slope t ^ 2 ≤ 1 + M.step) ∧
      M.Covers N m Ω := by
  have hstep : 0 < T / m := by positivity
  obtain ⟨θ, hθ⟩ := exists_transition hstep
  refine ⟨⟨θ, o, T / m, hstep⟩, rfl, hθ, fun x hx => ?_⟩
  have h := hbox x hx
  have h' : (m:ℝ) * (T / m) = T := by field_simp
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  change x 0 ≤ o + m * (T / m)
  rw [h']
  exact h.1.2

/-- The bound for a fixed set of frequencies, after removing copies and mesh. -/
private lemma fixed_frequencies {ι : Type*} [Fintype ι] {Ω : Set (Space (n+1))}
    (hm : MeasurableSet Ω) {N : ℝ} (hN : 0 < N) {q : ι → Fin n → ℝ} (hq : OnLattice N q)
    (hb : ∀ c, ∑ i, q c i ^ 2 ≤ 1) {o T : ℝ} (hT : 0 < T)
    (hbox : ∀ x ∈ Ω, (o < x 0 ∧ x 0 ≤ o + T) ∧
      ∀ i : Fin n, -(π * N) < x i.succ ∧ x i.succ ≤ π * N) (hk : ¬ ManyBelow Ω 1 k) :
    ((2 * π * N)^n)⁻¹ * (volume.real Ω * ∑ c, (1 - ∑ i, q c i ^ 2)) ≤ π * k := by
  set A := ((2 * π * N)^n)⁻¹ * (volume.real Ω * ∑ c, (1 - ∑ i, q c i ^ 2))
  set r : ℝ := (Fintype.card ι : ℝ)
  refine le_of_errors (r := π * r) (D := 21 * T^2 * r) (m₀ := 12 * T) fun m J hm1 hJ => ?_
  have hm0 : (0:ℝ) < m := by linarith
  have hJ0 : (0:ℝ) < J := by exact_mod_cast hJ
  obtain ⟨M, hs, hθ, hc⟩ := exists_mesh hT hbox hm0
  have h := copies_level (k := k) hN hq hb hm hc hθ
    (by rw [hs, div_le_iff₀ hm0]; linarith)
    (fun S hS => by
      by_contra hcon
      exact hk (many_of_negative hc hS (not_le.mp hcon))) J
  rw [hs] at h
  change J * A ≤ π * (J * k + r) + 21 * (T / m)^2 * r * (J * m) at h
  have h2 : J * (π * k + π * r / J + 21 * T^2 * r / m) =
      π * (J * k + r) + 21 * (T / m)^2 * r * (J * m) := by
    field_simp
  exact le_of_mul_le_mul_left (h.trans_eq h2.symm) hJ0

private lemma unit_energy [NeZero n] {Ω : Set (Space (n+1))} (hm : MeasurableSet Ω)
    (hΩ : Bornology.IsBounded Ω)
    (hk : π * k < volume.real Ω * (ballMass n 1 * (2 / ((n:ℝ)+2))) / (2 * π)^n) :
    ManyBelow Ω 1 k := by
  by_contra hcon
  obtain ⟨ρ, hρ0, hρ⟩ := hΩ.exists_pos_norm_lt
  have hlim := (lattice_limit (n := n)).const_mul (volume.real Ω / (2 * π)^n)
  have hk' : π * k < volume.real Ω / (2 * π)^n * (ballMass n 1 * (2 / ((n:ℝ)+2))) := by
    convert hk using 1
    ring
  obtain ⟨N, hN1, hN2, hN3⟩ := ((hlim.eventually (lt_mem_nhds hk')).and
    ((eventually_gt_atTop 0).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop ρ))).exists
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN2
  have := (frequencies_finite (n := n) hN2).fintype
  let q : ↑(frequencies n N) → Fin n → ℝ := Subtype.val
  have hq : OnLattice (N:ℝ) q := ⟨Subtype.val_injective, fun c => frequencies_coord c.2⟩
  have hπN : ρ ≤ π * N := by nlinarith [Real.pi_gt_three]
  have habs (x : Space (n+1)) (hx : x ∈ Ω) (i : Fin (n+1)) : |x i| < ρ := by
    have h := (PiLp.norm_apply_le x i).trans_lt (hρ x hx)
    rwa [Real.norm_eq_abs] at h
  have h := fixed_frequencies (k := k) hm hN0 hq (fun c => (frequencies_lt c.2).le)
    (o := -ρ) (T := 2 * ρ) (by linarith) (fun x hx => by
      refine ⟨⟨(abs_lt.mp (habs x hx 0)).1, by linarith [(abs_lt.mp (habs x hx 0)).2]⟩,
        fun i => ?_⟩
      have := abs_lt.mp (habs x hx i.succ)
      constructor <;> linarith) hcon
  rw [tsum_fintype] at hN1
  refine absurd (hN1.trans_le (le_trans (le_of_eq ?_) h)) (lt_irrefl _)
  change _ = ((2 * π * N)^n)⁻¹ * (volume.real Ω * ∑ c : ↑(frequencies n N), (1 - freqSq c.1))
  rw [mul_pow (2 * π) (N:ℝ) n]
  field_simp

theorem many_scale {d : ℕ} {Ω : Set (Space d)} (hΩ : Bornology.IsBounded Ω) {s : ℝ} (hs : 0 < s)
    (h : ManyBelow (s • Ω) 1 k) : ManyBelow Ω (s^2) k := by
  obtain ⟨f, hf, hc⟩ := h
  refine ⟨fun i x => f i (s • x), fun i => (hf i).comp (contDiff_const_smul s), fun c h0 => ?_⟩
  obtain ⟨-, -, hpos, hlt⟩ := hc c h0
  set v : Space d → ℂ := fun x => ∑ i, c i * f i x with hv
  have hvs : ContDiff ℝ ∞ v := by
    rw [hv]
    fun_prop
  have hu : (fun x => ∑ i, c i * f i (s • x)) = fun x => v (s • x) := rfl
  have hD (x : Space d) (j : Fin d) : fderiv ℝ (fun x => v (s • x)) x (EuclideanSpace.single j 1) =
      s • fderiv ℝ v (s • x) (EuclideanSpace.single j 1) := by
    have h1 : HasFDerivAt (fun x : Space d => s • x) (s • ContinuousLinearMap.id ℝ (Space d)) x :=
      (hasFDerivAt_id x).const_smul s
    have h2 := ((hvs.differentiable (by simp)) (s • x)).hasFDerivAt.comp x h1
    rw [show (fun x => v (s • x)) = v ∘ fun x => s • x from rfl, h2.fderiv]
    simp
  have hcd (j : Fin d) : Continuous fun x => fderiv ℝ v x (EuclideanSpace.single j 1) :=
    (hvs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint {g : Space d → ℝ} (hg : Continuous g) : IntegrableOn g Ω :=
    (hg.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hsc (g : Space d → ℝ) : ∫ x in Ω, g (s • x) = (s^d)⁻¹ * ∫ x in s • Ω, g x := by
    have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Space d)) g Ω hs
    rwa [finrank_euclideanSpace_fin, smul_eq_mul] at h
  have hnorm (x : Space d) (j : Fin d) :
      ‖s • fderiv ℝ v (s • x) (EuclideanSpace.single j 1)‖^2 =
        s^2 * ‖fderiv ℝ v (s • x) (EuclideanSpace.single j 1)‖^2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hvc := hvs.continuous
  have hsd : 0 < (s^d)⁻¹ := by positivity
  simp only [hu, hD, hnorm]
  refine ⟨hint (by fun_prop), fun j => hint ?_, ?_, ?_⟩
  · have := hcd j
    fun_prop
  · rw [hsc fun x => ‖v x‖^2]
    exact mul_pos hsd hpos
  · simp_rw [← mul_sum]
    rw [integral_const_mul, hsc fun x => ‖v x‖^2,
      hsc fun x => ∑ j, ‖fderiv ℝ v x (EuclideanSpace.single j 1)‖^2]
    rw [one_mul] at hlt
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hsd) (by positivity)

/-- Fraction of the Weyl term in dimension `d`: `4 ω_{d-1} / ((d+1) ω_d)`. -/
def slicingFraction (d : ℕ) : ℝ := 4 * ballMass (d-1) 1 / ((d+1) * ballMass d 1)

/-- **Neumann counting bound by slicing.** Let `Ω` be a bounded measurable set in
dimension `d ≥ 2` and `Λ > 0`. Every integer `k` strictly below `slicingFraction d` times
the Weyl term admits `k+1` smooth functions on `Ω` spanning a space of energy below `Λ`. -/
theorem neumann_slicing {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Space d)} (hm : MeasurableSet Ω)
    (hΩ : Bornology.IsBounded Ω) {Λ : ℝ} (hΛ : 0 < Λ)
    (hk : (k : ℝ) < slicingFraction d *
      (volume.real Ω * volume.real (Metric.ball (0 : Space d) 1) * (√Λ / (2*π))^d)) :
    ManyBelow Ω Λ k := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hs : 0 < √Λ := Real.sqrt_pos.mpr hΛ
  rw [← Real.sq_sqrt hΛ.le]
  refine many_scale hΩ hs (unit_energy (hm.const_smul₀ _) (hΩ.smul₀ _) ?_)
  have hvol : volume.real (√Λ • Ω) = √Λ^(n+1) * volume.real Ω := by
    rw [Measure.real, Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]
    rfl
  have hb : 0 < ballMass (n+1) 1 := mass_pos (n+1) one_pos
  rw [hvol]
  have h := mul_lt_mul_of_pos_left hk Real.pi_pos
  convert h using 1
  change _ = π * (4 * ballMass n 1 / (((n+1 : ℕ) + 1) * ballMass (n+1) 1) *
    (volume.real Ω * ballMass (n+1) 1 * (√Λ / (2*π))^(n+1)))
  rw [div_pow, pow_succ (2 * π)]
  push_cast
  field_simp
  ring

end TruthMines.NeumannSlicing
