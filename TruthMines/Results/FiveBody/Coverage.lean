module

public import TruthMines.Results.FiveBody.CostSplit
public import TruthMines.Results.FiveBody.Orders

/-!
# Pointwise coverage implies a uniform lower bound for occupation
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

variable {C K H L : ℝ} {f g : ℝ → ENNReal}

variable [DecidableEq ι] {A B : ℝ}

def workMax (hm : ∀ i, 0 < M i) :=
  1 + ∑ i, ∑ j, ENNReal.ofReal (workFactor hm i j)

def multiplier (hm : ∀ i, 0 < M i) (K C : ℝ) :=
  ENNReal.ofReal (1+2*K)^3 + workMax hm*(1+ENNReal.ofReal (512000*π*C^6))

lemma multiplier_finite (hm : ∀ i, 0 < M i) (K C : ℝ) : multiplier hm K C ≠ ⊤ := by
  have hw : workMax hm ≠ ⊤ := by
    unfold workMax
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.sum_ne_top.mpr fun _ _ =>
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top⟩
  unfold multiplier
  exact ENNReal.add_ne_top.mpr ⟨by finiteness,ENNReal.mul_ne_top hw (by finiteness)⟩

lemma workFactor_le (hm : ∀ i, 0 < M i) (i j : ι) :
    ENNReal.ofReal (workFactor hm i j) ≤ workMax hm := by
  apply le_trans _ le_add_self
  exact (Finset.single_le_sum (f := fun b => ENNReal.ofReal (workFactor hm i b))
    (fun _ _ => bot_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ENNReal.ofReal (workFactor hm a b))
        (fun _ _ => bot_le) (Finset.mem_univ i))

lemma multiply_cost {w P G : ENNReal} (hK : 4 ≤ K) (hw : w ≤ workMax hm) (hp : 1 ≤ w*P)
    (h : ENNReal.ofReal (1/(1+2*K)^3) ≤ G ∨
      P ≤ (1+ENNReal.ofReal (512000*π*C^6))*G) :
    1 ≤ multiplier hm K C * G := by
  rw [multiplier,add_mul]
  rcases h with hl|hu
  · have hh : 0 < 1+2*K := by linarith
    have he : ENNReal.ofReal (1+2*K)^3 * ENNReal.ofReal (1/(1+2*K)^3) = 1 := by
      rw [← ENNReal.ofReal_pow hh.le,← ENNReal.ofReal_mul (by positivity),
        mul_one_div_cancel (by positivity),ENNReal.ofReal_one]
    exact (he.symm.le.trans (mul_le_mul_right hl _)).trans le_self_add
  · rw [mul_assoc]
    exact (hp.trans (mul_le_mul' hw hu)).trans le_add_self

structure Covers (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι)
    (A Q C K H L v U t : ℝ) (cost : ENNReal) : Prop where
  slabs : Slabs (labeled q u p) (labelMasses M hm p) Q K H L t cost
  hard : binding hm (q t) (u t) (p 0) (p 1) ≤ -(v^2/2) →
    Covered hm p q u Q C K H L v t
      (ENNReal.ofReal (workTerm hm (p 0) (p 1) (p 2) v (q t) (u t))) cost
  triple : diameter (q t) (p 0) (p 1) (p 2) ≤ enlarged A v →
    Covered hm p q u Q C K H L v t (ENNReal.ofReal (1/duration U v)) cost

omit [DecidableEq ι] in
lemma start_clearance (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (hz : Box M E (q 0,u 0))
    (hQ : 2*E < Q) : (labeled q u p).clearance₃ (labelMasses M hm p) 0 < Q := by
  have he : ‖q 0‖ ≤ E := (norm_prod_le_iff.mp hz.size).1
  exact (min_le_left _ _).trans_lt ((positions_separation he (p 3) (p 4)).trans_lt hQ)

omit [Fintype ι] [DecidableEq ι] in
lemma interval_charge (hu : 0 < U) (hv : 0 < v) (T : ℝ) :
    1 ≤ 1 * ∫⁻ _t in Icc (T-duration U v) T, ENNReal.ofReal (1/duration U v) := by
  have hd : 0 < duration U v := by unfold duration; positivity
  rw [one_mul,setLIntegral_const,Real.volume_Icc,sub_sub_cancel,
    ← ENNReal.ofReal_mul (by positivity),one_div,inv_mul_cancel₀ hd.ne',ENNReal.ofReal_one]

theorem Payment.charge (e : Fin 5 ≃ ι) (h : Payment hm A U v T q u)
    (hs : Stopped hm A B v T q u) (hp : Parameters hm A B U)
    (hz : Box M E (q 0,u 0)) (hT : T ≤ E) (hw : VisitConstants hm E v U Q C K H L)
    (hQ : 2*E < Q) (hg : AEMeasurable g (volume.restrict (Icc 0 T)))
    (hc : ∀ p t, t ∈ Icc 0 T → Covers hm p q u A Q C K H L v U t (g t)) :
    1 ≤ multiplier hm K C * ∫⁻ t in Icc 0 T, g t := by
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := h
  obtain ⟨p,rfl,rfl,rfl⟩ := order_triple e hij hik hjk
  have hh t (ht : t ∈ Icc 0 T) : MeetsSlabs hm p q u Q K H L t (g t) :=
    fun r => (hc (reorder p r) t ht).slabs
  have h₀ := start_clearance hm p hz hQ
  rcases he with ⟨a,ha,ht,hu⟩|⟨ha,ht⟩
  · apply multiply_cost hw.impact (workFactor_le hm _ _) hu
    exact hs.compare_cost hp hz hT hw h₀ hh hg ha fun t h' =>
      (hc p t (Icc_subset_Icc_left ha.1 h')).hard (ht t h')
  · have hh' : T-duration U v ∈ Icc 0 T :=
      ⟨sub_nonneg.mpr ha,sub_le_self _ (hp.duration_pos hw.speed).le⟩
    apply multiply_cost hw.impact (show 1 ≤ workMax hm from le_self_add)
      (interval_charge hw.base hw.speed T)
    exact hs.compare_cost hp hz hT hw h₀ hh hg hh' fun t h' =>
      (hc p t (Icc_subset_Icc_left hh'.1 h')).triple (ht t h')

end TruthMines.FiveBody
