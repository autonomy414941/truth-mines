module

public import TruthMines.Results.FiveBody.Lifetime
public import TruthMines.Results.FiveBody.CollisionNull
public import TruthMines.Results.FiveBody.Payment

/-!
# Reduction of almost-everywhere global motion to the stopped sets

The input still required is decay in phase volume for initial conditions
paying the binary or triple costs. The sequence of speed scales may be
chosen separately for each bounded box.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {M A B C v : ℝ} {z : FullPhase ι}

structure Box (m : ι → ℝ) (M : ℝ) (z : FullPhase ι) : Prop where
  size : ‖z‖ ≤ M
  energy : |totalEnergy m z.1 z.2| ≤ M
  angular : ‖totalSpin m z.1 z.2‖ ≤ M
  radius : inertia m z.1 ≤ M

def Failure (m : ι → ℝ) := {z : FullPhase ι | Function.Injective z.1 ∧ ¬Forward m z}

def BoundedApproach (m : ι → ℝ) (M : ℝ) :=
  {z : FullPhase ι | Function.Injective z.1 ∧ Box m M z ∧ Approaches m M z}

lemma exhaust (hm : ∀ i, 0 < m i) :
    Failure m ⊆ ⋃ n : ℕ, BoundedApproach m (n+1) := by
  intro z hz
  obtain ⟨n,hn⟩ := approaches_of_failure hm hz.1 hz.2
  obtain ⟨k,hk⟩ := exists_nat_gt (max (n:ℝ) (max ‖z‖ (max |totalEnergy m z.1 z.2|
    (max ‖totalSpin m z.1 z.2‖ (inertia m z.1)))))
  simp only [max_lt_iff] at hk
  obtain ⟨ht,h₁,h₂,h₃,h₄⟩ := hk
  refine mem_iUnion.mpr ⟨k,hz.1,⟨by linarith,by linarith,by linarith,by linarith⟩,?_⟩
  intro ε he
  obtain ⟨t,q,u,htt,hq⟩ := hn ε he
  exact ⟨t,q,u,⟨htt.1,by linarith [htt.2]⟩,hq⟩

variable [DecidableEq ι]

def Paying (hm : ∀ i, 0 < m i) (A B C M v : ℝ) :=
  {z : FullPhase ι | Box m M z ∧ ∃ (T : ℝ) (q u : ℝ → Config ι), T ∈ Icc 0 M ∧ (q 0,u 0) = z ∧
    Stopped hm A B v T q u ∧ Payment hm A C v T q u}

def positionLimit (C M v : ℝ) := M+3*(1/v^2+M*(C*v))

def residualSet (hm : ∀ i, 0 < m i) (B C M v : ℝ) :=
  {z : FullPhase ι | Confined hm (1/v^2) (B*v^2) (positionLimit C M v) M z}

theorem pay_or_confined (hp : Parameters hm A B C) (hv : 0 < v)
    (hz : z ∈ BoundedApproach m M) (h₀ : Prepared hm A B v z.1 z.2) :
    z ∈ Paying hm A B C M v ∪ residualSet hm B C M v := by
  by_cases hh : z ∈ Paying hm A B C M v
  · exact Or.inl hh
  right
  intro ε hε
  obtain ⟨T,q,u,ht,he,hr,hu⟩ := hz.2.2 ε hε
  subst z
  have hs : ∀ t ∈ Icc 0 T, Safe hm A v (q t) (u t) := by
    intro t htt p
    by_contra! h
    obtain ⟨b,hb,hst,hpay⟩ := hr.payment hp hv h₀ ⟨t,htt,p,h.le⟩
    exact hh ⟨hz.2.1,b,q,u,⟨hb.1.le,hb.2.trans ht.2⟩,rfl,hst,hpay⟩
  have hst : Stopped hm A B v T q u := ⟨ht.1,hr,h₀,hs⟩
  refine ⟨T,q,u,ht,rfl,hr,hst.guard hp hv,?_,hu⟩
  intro t htt
  apply (hst.positions hp hv htt).trans
  have hq : ‖q 0‖ ≤ M := (norm_prod_le_iff.mp hz.2.1.size).1
  unfold positionLimit
  have hc := hp.speed
  gcongr
  exact htt.2.trans ht.2

theorem bounded_null (e : Fin 5 ≃ ι) (hp : Parameters hm A B C)
    (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (hl : Tendsto w atTop atTop)
    (h : Tendsto (fun n => volume (Paying hm A B C M (w n))) atTop (𝓝 0)) :
    volume (BoundedApproach m M) = 0 := by
  apply null_by_tails (fun n z => z ∈ Paying hm A B C M (w n) ∪ residualSet hm B C M (w n))
    _ h
  · intro n
    refine (measure_union_le _ _).trans ?_
    have he : volume (residualSet hm B C M (w n)) = 0 :=
      confined_null hm e (div_pos one_pos (pow_pos (hw n) 2)) (hp.speed_cap (hw n)) _ _
    rw [he,add_zero]
  · intro z hz
    filter_upwards [hl.eventually (eventually_prepared hm hp.energy hz.1 z.2 A)] with n hn
    exact pay_or_confined hp (hw n) hz hn

theorem global_of_stop_decay (e : Fin 5 ≃ ι) (hp : Parameters hm A B C)
    (h : ∀ M : ℝ, 1 ≤ M → ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ Tendsto w atTop atTop ∧
      Tendsto (fun n => volume (Paying hm A B C M (w n))) atTop (𝓝 0)) :
    volume (Failure m) = 0 := by
  apply measure_mono_null (exhaust hm)
  apply measure_iUnion_null
  intro n
  obtain ⟨w,hw,hl,he⟩ := h (n+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact bounded_null e hp w hw hl he

/-- The outstanding estimate can be supplied solely as a sequence of
measurable phase costs, with the pointwise inequality required only
along stopped regular trajectories that pass one of the two tests. -/
theorem global_of_costs (e : Fin 5 ≃ ι) (hp : Parameters hm A B C)
    (h : ∀ M : ℝ, 1 ≤ M → ∃ (w : ℕ → ℝ) (G : ℕ → FullPhase ι → ENNReal),
      (∀ n, 0 < w n) ∧ Tendsto w atTop atTop ∧ (∀ n, Measurable (G n)) ∧
      Tendsto (fun n => ∫⁻ z, G n z) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ T (q u : ℝ → Config ι), T ∈ Icc 0 M → Box m M (q 0,u 0) →
        Stopped hm A B (w n) T q u → Payment hm A C (w n) T q u →
          1 ≤ ∫⁻ t in Icc 0 T, G n (q t,u t)) :
    volume (Failure m) = 0 := by
  apply global_of_stop_decay e hp
  intro M hM
  obtain ⟨w,G,hw,hl,hg,hvol,ht⟩ := h M hM
  refine ⟨w,hw,hl,?_⟩
  have he : Tendsto (fun n => ENNReal.ofReal M * ∫⁻ z, G n z) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hvol
      (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [ht] with n hn
  rw [mul_comm,← one_mul (volume _)]
  apply newton_occupation hm (hg n)
  rintro _ ⟨hz,T,q,u,hT,rfl,hs,hu⟩
  exact ⟨T,q,u,hT,rfl,hs.regular,hn T q u hT hz hs hu⟩

end TruthMines.FiveBody
