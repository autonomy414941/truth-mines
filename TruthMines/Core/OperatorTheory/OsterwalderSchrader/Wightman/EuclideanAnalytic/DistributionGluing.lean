module
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutCauchy
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.Absolute
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators SchwartzMap Manifold
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

-- No Haar normalization constant: flatten the true product Lebesgue measure.
theorem flat_measurePreserving (n : ℕ) : MeasurePreserving (flat n) := by
  let u : (Fin n → Fin 4 → ℝ) → (Fin n × Fin 4 → ℝ) := fun x ij => x ij.1 ij.2
  have hu : Measurable u := measurable_pi_iff.mpr fun ij =>
    (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
  have hm : MeasurePreserving u := by
    refine ⟨hu,?_⟩
    change Measure.map u (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin 4 => volume) =
      Measure.pi fun _ : Fin n × Fin 4 => volume
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply hu (MeasurableSet.univ_pi hs)]
    have e : u ⁻¹' univ.pi s = univ.pi (fun i => univ.pi (fun j => s (i,j))) := by
      ext x
      simp only [u, mem_preimage, Set.mem_univ_pi, Prod.forall]
    rw [e,Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun ij => volume (s ij)).symm
  have h1 := volume_preserving_pi (fun _ : Fin n => PiLp.volume_preserving_ofLp (Fin 4))
  have h2 := PiLp.volume_preserving_toLp (Fin n × Fin 4)
  exact h2.comp (hm.comp h1)

theorem canonicalCoords_measurePreserving (n : ℕ) :
    MeasurePreserving ((flat n).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv).toContinuousLinearEquiv) := by
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv).measurePreserving.comp
    (flat_measurePreserving n)

section General
variable {d : ℕ}
local notation "E" => Eucl d

private theorem compact_test_integrable {O : Set E} (hO : IsOpen O) {g : E → ℂ}
    (hg : ContinuousOn g O) {f : E → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ O) :
    Integrable (fun x => g x * f x) := by
  have hs' : tsupport (fun x => g x * f x) ⊆ O := by
    exact tsupport_mul_subset_right.trans hs
  exact ((hg.mul hf.continuousOn).continuous_of_tsupport_subset hO hs').integrable_of_hasCompactSupport
    hc.mul_left

-- Finite smooth partition of unity turns local representations into all compact tests.
set_option maxHeartbeats 200000 in
theorem compact_representation_of_local {O : Set E} (hO : IsOpen O)
    (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (g : E → ℂ) (hg : ContinuousOn g O)
    (hlocal : ∀ x ∈ O, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
      ∀ f : 𝓢(E,ℂ), tsupport (f : E → ℂ) ⊆ U → T f = ∫ y, g y * f y)
    (f : 𝓢(E,ℂ)) (hc : HasCompactSupport (f : E → ℂ))
    (hs : tsupport (f : E → ℂ) ⊆ O) :
    T f = ∫ x, g x * f x := by
  classical
  choose U hU hxU hUO H using fun x : O => hlocal x.val x.property
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U hU
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hs hx⟩,hxU ⟨x,hs hx⟩⟩)
  let V : t → Set E := fun i => U i.val
  have hV : ∀ i : t, IsOpen (V i) := fun i => hU i.val
  have hcov : tsupport (f : E → ℂ) ⊆ ⋃ i : t, V i := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,E) (isClosed_tsupport (f : E → ℂ)) V hV hcov
  let k : t → E → ℂ := fun i x => ρ i x • f x
  have hkc (i : t) : HasCompactSupport (k i) := by
    change HasCompactSupport ((ρ i : E → ℝ) • (f : E → ℂ))
    exact hc.smul_left
  have hkd (i : t) : ContDiff ℝ ∞ (k i) :=
    (ρ i).contMDiff.contDiff.smul f.smooth'
  let a : t → 𝓢(E,ℂ) := fun i => (hkc i).toSchwartzMap (hkd i)
  have ha (i : t) : tsupport (a i : E → ℂ) ⊆ V i :=
    (tsupport_smul_subset_left (ρ i : E → ℝ) (f : E → ℂ)).trans (hρ i)
  have hsum : ∑ i, a i = f := by
    ext x
    simp only [sum_apply]
    change (∑ i : t, ρ i x • f x) = f x
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ tsupport (f : E → ℂ)
    · rw [← finsum_eq_sum_of_fintype,ρ.sum_eq_one hx,one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx,smul_zero]
  have hi (i : t) : Integrable (fun x => g x * a i x) :=
    compact_test_integrable hO hg (a i).continuous (hkc i) ((ha i).trans (hUO i.val))
  calc
    T f = ∑ i, T (a i) := by rw [← map_sum,hsum]
    _ = ∑ i : t, ∫ x, g x * a i x := Finset.sum_congr rfl fun i _ => H i.val (a i) (ha i)
    _ = ∫ x, ∑ i : t, g x * a i x := (integral_finsetSum _ fun i _ => hi i).symm
    _ = ∫ x, g x * f x := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Finset.mul_sum]
      congr 1
      simpa only [sum_apply] using congrArg (fun φ : 𝓢(E,ℂ) => φ x) hsum

theorem continuous_representatives_eqOn {O : Set E} (hO : IsOpen O)
    {g h : E → ℂ} (hg : ContinuousOn g O) (hh : ContinuousOn h O)
    (he : ∀ φ : 𝓢(E,ℂ), HasCompactSupport (φ : E → ℂ) →
      tsupport (φ : E → ℂ) ⊆ O → (∫ x, g x * φ x) = ∫ x, h x * φ x) :
    EqOn g h O := by
  have loc : LocallyIntegrableOn (fun x => g x - h x) O (volume : Measure E) :=
    (hg.sub hh).locallyIntegrableOn hO.measurableSet
  have hae := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero loc (fun φ hφ hc hs => by
    let c : E → ℂ := Complex.ofRealCLM ∘ φ
    have c0 : HasCompactSupport c := hc.comp_left rfl
    have cs : tsupport c ⊆ O := (tsupport_comp_subset rfl φ).trans hs
    have cd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp hφ
    let a : 𝓢(E,ℂ) := c0.toSchwartzMap cd
    have hi : (∫ x, g x * c x) = ∫ x, h x * c x := he a c0 cs
    have hg' : Integrable (fun x => g x * c x) :=
      compact_test_integrable hO hg cd.continuous c0 cs
    have hh' : Integrable (fun x => h x * c x) :=
      compact_test_integrable hO hh cd.continuous c0 cs
    have hrewrite : (fun x => φ x • (g x - h x)) = fun x => g x * c x - h x * c x := by
      funext x
      change c x * (g x - h x) = _
      ring
    rw [hrewrite, integral_sub hg' hh', hi, sub_self])
  apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure E)) _ hO hg hh
  apply (ae_restrict_iff' hO.measurableSet).2
  filter_upwards [hae] with x hx hxu
  exact sub_eq_zero.mp (hx hxu)

end General
end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
