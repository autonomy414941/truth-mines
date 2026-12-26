/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Boundary
public import TruthMines.Results.TripleProductFiberObstruction.ChartMatrices

/-!
# Continuity of a shell integral, including at singular labels

The measure on the integration variables is not finite. Localize the
integral by the two rank tests before using compact convergence.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix MeasureTheory Topology Filter
open TruthMines.Results.SelfDualConverseSharpness

private lemma ord_locally_constant : IsLocallyConstant
    (fun z : Lift => ordInt ground (GeneralLinearGroup.det z.2)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  let d (z : Lift) := (GeneralLinearGroup.det z.2 : K)
  have hn (z : Lift) : d z ≠ 0 := Units.ne_zero _
  have hc : Continuous d := (Units.continuous_val.comp continuous_snd).matrix_det
  have h := ((hc.div_const (d z)).sub (continuous_const (y := (1 : K)))).norm.tendsto z
  change Tendsto (fun w => ‖d w / d z - 1‖) (𝓝 z) (𝓝 ‖d z / d z - 1‖) at h
  rw [div_self (hn _),sub_self,norm_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with w hw
  have he := norm_one_of_norm_sub_one_lt (show ‖d w / d z - 1‖ < 1 from hw)
  rw [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hn _))] at he
  apply zpow_unifNorm_inj ground
  rw [← norm_eq_unifNorm_zpow,← norm_eq_unifNorm_zpow]
  exact he

variable {U : Type} [TopologicalSpace U] {D : InducingData}
  (A : Whittaker D 1 4) (B : Whittaker D (-1) 2) (h : SectionLift U) (L : ℤ)

private abbrev Point (U : Type) := Label × Kˣ × U

private def integrand (x : Point U) (z : Lift) : ℂ :=
  if ordInt ground (GeneralLinearGroup.det z.2) = L then
    h.val (z,x.2.2) * A.val (x.1,argument z.2 x.2.1 * z.1) * B.val (x.1,z.2) /
      ((‖(x.2.1 : K)‖ * Real.sqrt ‖(GeneralLinearGroup.det z.2 : K)‖ : ℝ) : ℂ)
  else 0

private lemma integrand_continuous :
    Continuous (Function.uncurry (integrand A B h L)) := by
  let X := Point U × Lift
  let r (x : X) := ((‖(x.1.2.1 : K)‖ * Real.sqrt ‖(GeneralLinearGroup.det x.2.2 : K)‖ : ℝ) : ℂ)
  have hc : Continuous r := by
    have ht : Continuous (fun x : X => (x.1.2.1 : K)) := by fun_prop
    have hd : Continuous (fun x : X => (GeneralLinearGroup.det x.2.2 : K)) :=
      (Units.continuous_val.comp (continuous_snd.comp continuous_snd)).matrix_det
    exact Complex.continuous_ofReal.comp (ht.norm.mul hd.norm.sqrt)
  have hn (x : X) : r x ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (norm_ne_zero_iff.mpr (Units.ne_zero _))
      (Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr (Units.ne_zero _))))
  let f (x : X) := h.val (x.2,x.1.2.2) *
    A.val (x.1.1,argument x.2.2 x.1.2.1 * x.2.1) * B.val (x.1.1,x.2.2) / r x
  have hf : Continuous f := by
    have hg : Continuous (fun x : X => argument x.2.2 x.1.2.1) :=
      argument_continuous.comp (by fun_prop : Continuous (fun x : X => (x.2.2,x.1.2.1)))
    unfold f
    apply Continuous.div _ hc hn
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x
  have he := (continuous_snd.tendsto x).eventually
    ((IsLocallyConstant.iff_eventually_eq _).mp ord_locally_constant x.2)
  by_cases hx : ordInt ground (GeneralLinearGroup.det x.2.2) = L
  · apply (hf.continuousAt (x := x)).congr
    filter_upwards [he] with a ha
    change f a = integrand A B h L a.1 a.2
    rw [integrand,ite_eq_left (ha.trans hx)]
  · apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [he] with a ha
    change (0 : ℂ) = integrand A B h L a.1 a.2
    rw [integrand,ite_eq_right (fun h' => hx (ha.symm.trans h'))]

private lemma local_range {C : Set (Kˣ × U)} (hC : IsCompact C) :
    ∃ V : Set Lift, IsCompact V ∧ ∀ (x : Point U) z,
      x.2 ∈ C → z ∉ V → integrand A B h L x z = 0 := by
  obtain ⟨δ,hδ,ha⟩ := detect norm_one A
  obtain ⟨e,he,hb⟩ := detect (by simp) B
  obtain ⟨V,hV,hv⟩ := h.support C hC L (min e (δ^3)) (lt_min he (by positivity))
  refine ⟨V,hV,?_⟩
  intro x z hx hz
  unfold integrand
  split_ifs with hh
  · by_cases hf : h.val (z,x.2.2) = 0
    · rw [hf,zero_mul,zero_mul,zero_div]
    by_cases h₁ : A.val (x.1,argument z.2 x.2.1 * z.1) = 0
    · rw [h₁,mul_zero,zero_mul,zero_div]
    by_cases h₂ : B.val (x.1,z.2) = 0
    · rw [h₂,mul_zero,zero_div]
    apply (hz (hv z x.2.1 x.2.2 hx hh hf ?_ ?_)).elim
    · obtain ⟨i,j,hij⟩ := rank_two (hb _ _ h₂)
      exact ⟨i,j,(min_le_left _ _).trans hij⟩
    · obtain ⟨i,j,k,hijk⟩ := rank_four hδ (ha _ _ h₁)
      exact ⟨i,j,k,(min_le_right _ _).trans hijk⟩
  · rfl

public theorem shell_continuous [LocallyCompactSpace U] :
    Continuous (fun a : Label × Kˣ × U => shell D A B h a.1 L a.2.1 a.2.2) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C,hc,hC⟩ := exists_compact_mem_nhds x.2
  obtain ⟨V,hV,hv⟩ := local_range A B h L hc
  have he : ContinuousOn (fun x => ∫ z, integrand A B h L x z ∂Measure.haar)
      (Prod.snd ⁻¹' C) :=
    continuousOn_integral_of_compact_support (f := integrand A B h L)
      hV (integrand_continuous A B h L).continuousOn hv
  exact he.continuousAt ((continuous_snd.tendsto x) hC)

public lemma shell_eventually {C : Set (Kˣ × U)} (hC : IsCompact C)
    (r : ℕ → SectionLift U)
    (sub : ∀ n x, (r n).val x = 0 ∨ (r n).val x = h.val x)
    (exh : ∀ V : Set (Lift × U), IsCompact V → ∀ᶠ n in atTop, ∀ x ∈ V, (r n).val x = h.val x) :
    ∀ᶠ n in atTop, ∀ p t u, (t,u) ∈ C → shell D A B (r n) p L t u = shell D A B h p L t u := by
  obtain ⟨V,hV,hv⟩ := local_range A B h L hC
  filter_upwards [exh _ (hV.prod (hC.image continuous_snd))] with n hn
  intro p t u hx
  change (∫ z, integrand A B (r n) L (p,t,u) z ∂Measure.haar) =
    ∫ z, integrand A B h L (p,t,u) z ∂Measure.haar
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ V
  · have he := hn (z,u) ⟨hz,⟨(t,u),hx,rfl⟩⟩
    unfold integrand
    simp only [he]
  rcases sub n (z,u) with he|he
  · rw [hv _ _ hx hz]
    simp [integrand,he]
  · simp only [integrand,he]

end TruthMines.Results.TripleProductFiberObstruction.Chart
