module

public import TruthMines.Results.FiveBody.CollisionPass
public import TruthMines.Results.FiveBody.Vanishing

/-!
# Nullity of arbitrarily close approaches below a fixed stopping scale

Even the different regular segments witnessing proximity at different
radii can be chosen independently.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B U D K r T : ℝ} {q u : ℝ → Config ι} {i j : ι}

def collisionCost (hm : ∀ i, 0 < m i) (K r : ℝ) (z : FullPhase ι) :=
  ENNReal.ofReal (K/r^3) * dwell hm K r z

lemma measurable_cost (hm : ∀ i, 0 < m i) (K r : ℝ) : Measurable (collisionCost hm K r) :=
  measurable_const.mul (measurable_const.indicator (measurable_cover hm K (2*r^2)))

lemma collision_cost_bound (hm : ∀ i, 0 < m i) (hk : 0 < K) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ ∀ r : ℝ, 0 < r →
      (∫⁻ z, collisionCost hm K r z) ≤ c * ENNReal.ofReal r := by
  obtain ⟨c,hc,he⟩ := cover_volume hm hk
  refine ⟨c * ENNReal.ofReal (4*K),by finiteness,fun r hr => ?_⟩
  unfold collisionCost dwell
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator (measurable_cover _ _ _),
    setLIntegral_const,one_mul]
  apply (mul_le_mul_right (he (2*r^2) (by positivity)) _).trans
  rw [mul_left_comm,mul_assoc c,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),show K/r^3*(2*r^2)^2 = 4*K*r by field_simp; ring]

lemma Regular.collision_payment (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T)
    (hg : ∀ t ∈ Icc 0 T, Guard hm d B (q t) (u t)) (hu : SpeedCap m B U)
    (hD : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ D) (hf : Fit hm d B U D K) (e : Fin 5 ≃ ι)
    (hij : i ≠ j) (hr : 0 < r) (hd : 2*r^2 ≤ d) (h₀ : 2*r^2 ≤ ‖q 0 j-q 0 i‖)
    (ht : ‖q T j-q T i‖ ≤ r^2) :
    1 ≤ ∫⁻ t in Icc 0 T, collisionCost hm K r (q t,u t) := by
  have hk : 0 < K := by linarith [hf.size]
  unfold collisionCost
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans _ (mul_le_mul_right (h.collision_pass hT hg hu hD hf e hij hr hd h₀ ht) _)
  rw [← ENNReal.ofReal_mul (by positivity),show K/r^3*(r^3/K) = 1 by field_simp,ENNReal.ofReal_one]

def Confined (hm : ∀ i, 0 < m i) (d B D T : ℝ) (z : FullPhase ι) : Prop :=
  ∀ ε > (0:ℝ), ∃ (τ : ℝ) (q u : ℝ → Config ι), τ ∈ Icc 0 T ∧ (q 0,u 0) = z ∧
    Regular m q u (Icc 0 τ) ∧ (∀ t ∈ Icc 0 τ, Guard hm d B (q t) (u t)) ∧
    (∀ t ∈ Icc 0 τ, ‖q t‖ ≤ D) ∧ ∃ i j, i ≠ j ∧ ‖q τ j-q τ i‖ ≤ ε

theorem confined_null (hm : ∀ i, 0 < m i) (e : Fin 5 ≃ ι) (hd : 0 < d)
    (hu : SpeedCap m B U) (D T : ℝ) : volume {z | Confined hm d B D T z} = 0 := by
  obtain ⟨K,hf⟩ := fit_exists hm d B U D
  obtain ⟨c,hc,hb⟩ := collision_cost_bound hm (show 0 < K by linarith [hf.size])
  let r (n : ℕ) : ℝ := 1/(n+1 : ℝ)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => c * ENNReal.ofReal (r n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hr₀) (Or.inr hc)
  apply null_by_occupation (T := T) hm (fun n => collisionCost hm K (r n))
    (fun _ => measurable_cost _ _ _) hlim (fun n => hb _ (hr n))
  intro z hz
  change Confined hm d B D T z at hz
  obtain ⟨τ,q,u,hτ,rfl,hu',_⟩ := hz 1 one_pos
  have h₀ := hu'.free 0 (left_mem_Icc.mpr hτ.1)
  have he : Tendsto (fun n => 2*r n^2) atTop (𝓝 0) := by
    simpa using (hr₀.pow 2).const_mul 2
  have hs : ∀ᶠ n in atTop, ∀ i j, i ≠ j → 2*r n^2 ≤ ‖q 0 j-q 0 i‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hh := norm_pos_iff.mpr (sub_ne_zero.mpr (h₀.ne (Ne.symm hij)))
    exact (he.eventually_lt_const hh).mono fun _ h _ => h.le
  filter_upwards [hs,he.eventually_lt_const hd] with n hn hn'
  obtain ⟨b,x,y,ht,heq,hreg,hg,hD,i,j,hij,hj⟩ := hz (r n^2) (pow_pos (hr n) 2)
  refine ⟨b,x,y,ht,heq,hreg,hreg.collision_payment ht.1 hg hu hD hf e hij (hr n) hn'.le ?_ hj⟩
  rw [(Prod.mk.inj heq).1]
  exact hn i j hij

end TruthMines.FiveBody
